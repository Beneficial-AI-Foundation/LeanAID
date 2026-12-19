/-
  App.Main — `aid-lean`, the command-line shell around the verified core.

    aid-lean determine-basal <iob.json> <currenttemp.json> <glucose.json> <profile.json>
                             [<autosens.json>] [<meal.json>]
                             [--auto-sens F] [--meal F] [--reservoir F] [--currentTime T]
                             [--microbolus] [--safe] [--fixed]
    aid-lean selftest
    aid-lean serve [--fixed]  (JSON lines on stdin: IOB and determine-basal; see App/Serve.lean)
    aid-lean batch <cases.jsonl> [--fixed | --fixed-triggers]
    aid-lean iob-batch <cases.jsonl> [--fixed]  (IOB, meal history, basal lookups; see App/IobBatch.lean)
    aid-lean --help | -h | help,  aid-lean determine-basal --help,  aid-lean --version

  `--fixed` (not in oref0) runs the corrected version of `LeanAID/Fixed` instead of the
  faithful translation: `determineBasalFixed` (fixes of F-04, F-11, F-12, F-23) and
  `generateFixed` (F-24); see docs/FIXED.md. Without `--fixed` nothing changes.
  `batch --fixed-triggers` prints `{"triggers":[...],"result":<line>}` for each case, with
  the findings whose trigger holds (`LeanAID.Fixed.triggers`).

  `determine-basal` mirrors `bin/oref0-determine-basal.js`: the suggestion as JSON on
  stdout, or the error on stderr. `--safe` (not in oref0) first checks that the input
  has no `null` or wrongly typed value in a field the model reads (docs/DESIGN.md, D4), that
  it is valid in the sense of the safety theorems (`LeanAID.validInputB`) and that meal
  data with carbs has a `lastCarbTime` (FINDINGS F-06) and that meal data with COB has
  positive carbs (F-23; this check is not in oref0), among the other checks listed in
  docs/DESIGN.md ("What `aid-lean --safe` rejects"), and refuses otherwise (exit code 2).
  Input files are read by `App.JsonParse` as `JSON.parse` reads them. This shell is not
  verified.

  determine-basal, batch, serve and iob-batch first print one line on standard error saying
  that this is a research artifact, not for dosing insulin (`notForDosing`); if standard error
  cannot be written, the line is left out and the command goes on. Standard output is
  unchanged and keeps oref0's JSON format (oref0 itself writes diagnostics to standard error).
  An option that takes a value (`--meal F`, ...) refuses another option as its value, so that
  a forgotten file name cannot swallow `--safe`. A failure to write standard output gives
  exit code 1.

  RESEARCH ARTIFACT. NOT FOR DOSING INSULIN.
-/
import App.Json
import App.Serve
import App.IobBatch
import LeanAID.Core.JsonOut
import LeanAID.Spec.ValidCheck
import LeanAID.Fixed.Combined
import LeanAID.Conformance.Case
import LeanAID.Conformance.Data.DetermineBasalData
import LeanAID.Conformance.Data.IobData
import LeanAID.Conformance.Data.SmallData
import Std.Time

open Lean LeanAID LeanAID.Conformance

namespace App

/-- A JSON file, read as `JSON.parse` reads it (App/JsonParse.lean), with the keys that
    appear twice in one of its objects. With `bom`, a leading byte-order mark is skipped, as
    Node's `require` does for the four files oref0-determine-basal loads with it (issue #19);
    the meal and autosens files are read with `JSON.parse`, which refuses the mark. -/
def readJsonD (path : String) (bom : Bool := false) : IO (Json × Array String) := do
  let s ← IO.FS.readFile path
  match JsonParse.parse s bom with
  | .ok r => pure r
  | .error e => throw (IO.userError s!"Could not parse input data: {path}: {e}")

def readJson (path : String) (bom : Bool := false) : IO Json :=
  return (← readJsonD path bom).1

/-- Local time zone: offset in minutes and the name JavaScript prints. -/
def localZone (nowMs : Int) : IO (Int × String) := do
  let tzEnv ← IO.getEnv "TZ"
  -- `TZ=UTC` directly: on Windows the zone database asks Windows and ignores `TZ`.
  if tzEnv == some "UTC" || tzEnv == some "Etc/UTC" then
    return (0, "Coordinated Universal Time")
  try
    let rules ← Std.Time.Database.defaultGetLocalZoneRules
    let ts := Std.Time.Timestamp.ofMillisecondsSinceUnixEpoch (.ofInt nowMs)
    let ltt := rules.findLocalTimeTypeForTimestamp ts
    let offSec : Int := ltt.getTimeZone.offset.second.val
    let name := if offSec == 0 && (tzEnv == some "UTC" || tzEnv == some "Etc/UTC" || tzEnv == none)
      then "Coordinated Universal Time" else ltt.getTimeZone.name
    pure (offSec / 60, name)
  catch _ => pure (0, "Coordinated Universal Time")

/-- One line on standard error before every command that prints a dose. Standard output keeps
    oref0's format, so the difference tests are unchanged. -/
def notForDosing : String :=
  "aid-lean: research artifact, not a medical device: do not use its output to dose insulin."

/-- A line on standard error that must not stop the command. If standard error cannot be
    written (closed, a full disk), the decision on standard output still comes, as it did
    before these lines were added. -/
def note (line : String) : IO Unit :=
  try IO.eprintln line catch _ => pure ()

/-- `aid-lean --version`. The repository has no release version yet. -/
def versionLine : String :=
  "aid-lean (LeanAID), a Lean translation of oref0 0.7.1 (commit 88cf032), no release version yet. Research artifact, not for dosing insulin."

def dbUsage : String :=
  "usage: aid-lean determine-basal <iob.json> <currenttemp.json> <glucose.json> <profile.json> [<autosens.json>] [<meal.json>] [--auto-sens F] [--meal F] [--reservoir F] [--currentTime T] [--microbolus] [--safe] [--fixed]\n" ++
  "  -a, -m, -r, -c: short forms of --auto-sens, --meal, --reservoir, --currentTime\n" ++
  "  --microbolus: only if something named autotune (a folder or a file) exists in the current folder, as in oref0\n" ++
  "  --safe: refuse input outside the validity checks (exit 2); --fixed: the corrected version, docs/FIXED.md\n" ++
  "Research artifact. Not for dosing insulin."

def usage : String :=
  "usage: aid-lean determine-basal <iob.json> <currenttemp.json> <glucose.json> <profile.json> [<autosens.json>] [<meal.json>] [options]\n" ++
  "       aid-lean selftest\n       aid-lean serve [--fixed]\n       aid-lean batch <cases.jsonl> [--fixed | --fixed-triggers]\n" ++
  "       aid-lean iob-batch <cases.jsonl> [--fixed]\n       aid-lean --help | --version | determine-basal --help\n" ++
  "(--fixed: the corrected version, docs/FIXED.md)\nResearch artifact. Not for dosing insulin."

/-- Flush standard output. Lean flushes it at exit and ignores a failure there, so a full disk
    or a closed output would leave an empty or cut file and exit code 0. -/
def flushStdout : IO Bool := do
  try
    (← IO.getStdout).flush
    pure true
  catch e =>
    IO.eprintln s!"aid-lean: could not write the output: {e}"
    pure false

structure Opts where
  positional : Array String := #[]
  autosens : Option String := none
  meal : Option String := none
  reservoir : Option String := none
  currentTime : Option String := none
  microbolus : Bool := false
  safe : Bool := false
  fixed : Bool := false
  help : Bool := false

/-- The options of `determine-basal`. -/
def optionNames : List String :=
  ["--auto-sens", "-a", "--meal", "-m", "--reservoir", "-r", "--currentTime", "-c",
   "--microbolus", "--safe", "--fixed", "--help", "-h"]

/-- The value of an option that takes one: the next argument, unless there is none or it is
    itself an option. Without this check `--meal --safe` read "--safe" as the meal file, which
    then could not be read and was ignored, so the input was not checked. -/
def optValue (opt : String) : List String → Except String (String × List String)
  | v :: rest =>
    if optionNames.contains v then .error s!"{opt} needs a value, but the next argument is the option {v}"
    else .ok (v, rest)
  | [] => .error s!"{opt} needs a value"

partial def parseOpts (args : List String) (o : Opts := {}) : Except String Opts :=
  match args with
  | [] => .ok o
  | a :: rest =>
    if a == "--auto-sens" || a == "-a" then do
      let (f, rest) ← optValue a rest
      parseOpts rest { o with autosens := some f }
    else if a == "--meal" || a == "-m" then do
      let (f, rest) ← optValue a rest
      parseOpts rest { o with meal := some f }
    else if a == "--reservoir" || a == "-r" then do
      let (f, rest) ← optValue a rest
      parseOpts rest { o with reservoir := some f }
    else if a == "--currentTime" || a == "-c" then do
      let (t, rest) ← optValue a rest
      parseOpts rest { o with currentTime := some t }
    else if a == "--microbolus" then parseOpts rest { o with microbolus := true }
    else if a == "--safe" then parseOpts rest { o with safe := true }
    else if a == "--fixed" then parseOpts rest { o with fixed := true }
    else if a == "--help" || a == "-h" then parseOpts rest { o with help := true }
    else if a.startsWith "-" then .error s!"Unknown argument: {a}"
    else parseOpts rest { o with positional := o.positional.push a }

/-- The value of `--currentTime` as `oref0-determine-basal` reads it (yargs, then
    `new Date(x)`), for the forms supported here. `tz` is the offset in minutes used for a
    date and time without a zone (`determineBasalCmd` finds the right offset with
    `localToUtc`).
    - `some (some ms)`: the time, in milliseconds after the epoch.
    - `some none`: oref0 uses the system clock. An empty value and the number 0 are
      falsy in JavaScript, so oref0 reads them as "not given".
    - `none`: not supported.

    A decimal whole number without a leading zero is a number for yargs. With a leading
    zero, a `+` sign or a space, yargs passes a string, and `new Date` reads it as a date
    text: an invalid date for a long number, a year for a short one (`00` is the year 2000).
    Those values are not supported here, and neither are numbers with a fraction, an
    exponent or a `0x` prefix, which are numbers for oref0. -/
def currentTimeOf (t : String) (tz : Int) : Option (Option Int) :=
  let cs := t.toList
  let ds := match cs with
    | '-' :: r => r
    | r => r
  if cs.isEmpty then some none
  else match digits ds with
    | some n =>
      if cs.length > 1 && cs.head? == some '0' then none
      else if n == 0 then some none
      else some (some (if cs.head? == some '-' then -(n : Int) else (n : Int)))
    | none => (dateParse t tz).map some

/-- UTC offset of the local zone at an instant, in seconds. Some zones had offsets that
    are not whole minutes (Africa/Monrovia before 1972, local mean time before about 1900). -/
def localOffsetSec (ms : Int) : IO Int := do
  let tzEnv ← IO.getEnv "TZ"
  if tzEnv == some "UTC" || tzEnv == some "Etc/UTC" then return 0
  try
    let rules ← Std.Time.Database.defaultGetLocalZoneRules
    let ts := Std.Time.Timestamp.ofMillisecondsSinceUnixEpoch (.ofInt ms)
    pure (rules.findLocalTimeTypeForTimestamp ts).getTimeZone.offset.second.val
  catch _ => pure 0

/-- The instant of a local date and time, as ECMAScript picks it. `l` holds the fields of
    the local time, read as if they were UTC. The offset used must be the one in force at
    the result. When the clocks are set back, two instants qualify and the earlier one is
    taken. When the clocks are set forward, none qualifies for the skipped hour and the
    offset from before the change is used. Assumes at most one change within a day of `l`. -/
def localToUtc (l : Int) : IO Int := do
  let day : Int := 86400000
  let a ← localOffsetSec (l - day)
  let b ← localOffsetSec (l + day)
  let ua := l - a * 1000
  let ub := l - b * 1000
  let va := (← localOffsetSec ua) == a
  let vb := (← localOffsetSec ub) == b
  pure (if va && vb then min ua ub else if vb && !va then ub else ua)

def determineBasalCmd (args : List String) : IO UInt32 := do
  let o ← match parseOpts args with
    | .ok o => pure o
    | .error e => IO.eprintln e; return 1
  if o.help then
    IO.println dbUsage
    return 0
  if o.positional.size < 4 || o.positional.size > 6 then
    IO.eprintln dbUsage
    return 1
  note notForDosing
  let autosensFile := o.autosens <|> o.positional[4]?
  let mealFile := o.meal <|> o.positional[5]?
  -- the clock
  let wallNow : Int := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val
  -- `--currentTime` as oref0 reads it (`currentTimeOf`, `localToUtc`). A time that cannot
  -- be read, or lies outside JavaScript's date range, is an error: we never fall back to
  -- the clock, except for an empty value and 0, which oref0 reads as "not given".
  let now : Int ← match o.currentTime with
    | some t => match currentTimeOf t 0, currentTimeOf t 1 with
      | some none, _ => pure wallNow
      | some (some l), some (some l1) =>
        -- the same result with two offsets: the value does not depend on the local zone
        let ms ← if l == l1 then pure l else localToUtc l
        if ms.natAbs ≤ 8640000000000000 then pure ms
        else throw (IO.userError s!"--currentTime {t} is outside JavaScript's date range")
      | _, _ => throw (IO.userError s!"Could not parse --currentTime {t}: give epoch milliseconds or an ISO date such as 2018-06-02T07:25:00Z")
    | none => pure wallNow
  let (tz, tzName) ← localZone now
  let (ioj, iobDups) ← readJsonD o.positional[0]! true
  let (ctj, ctDups) ← readJsonD o.positional[1]! true
  let (glj, glDups) ← readJsonD o.positional[2]! true
  let (prj, prDups) ← readJsonD o.positional[3]! true
  let entries := match glj with
    | .arr a => a.toList.map (entryOf · tz)
    | _ => []
  let some gs := Glucose.getLastGlucose entries
    | IO.eprintln "Could not parse input data: no glucose readings"; return 1
  let autosens : Option Autosens ← match autosensFile with
    | none => pure none
    | some f => do
      try
        let j ← readJson f
        pure (some { ratio := num j "ratio" })
      catch _ => pure (some { ratio := some 1 })
  let meal : MealData ← match mealFile with
    | none => pure {}
    | some f => do
      try pure (mealOf (← readJson f))
      catch _ => pure {}
  let reservoir : Reservoir ← match o.reservoir with
    | none => pure .null
    | some f => do
      try pure (.str (← IO.FS.readFile f))
      catch _ => pure .null
  -- as oref0-determine-basal: `fs.existsSync("autotune")`, a file or folder of that name; it
  -- also warns on standard error when there is none
  let microbolus ← if o.microbolus then System.FilePath.pathExists "autotune" else pure false
  if o.microbolus && !microbolus then
    note "aid-lean: --microbolus has no effect: nothing named autotune in the current folder (as in oref0: microboluses need autotune to have run)"
  let inp : DBInputs :=
    { glucose_status := some gs, currenttemp := some (currentTempOf ctj), iob_data := some (iobInputOf ioj tz),
      profile := some (profileOf prj), autosens_data := autosens, meal_data := some meal,
      microBolusAllowed := microbolus, reservoir_data := reservoir,
      clock := { now, tzOffsetMin := tz, tzName } }
  if o.safe then
    -- docs/DESIGN.md, "What `--safe` rejects": (0) a field the model reads that is `null` or
    -- of an unexpected JSON type (D4), (1) profile/autosens outside V0-V10,
    -- (2) carbs without lastCarbTime (F-06), (3) a glucose reading without a finite date (F-11),
    -- (4) COB without positive carbs (F-23), (5) a profile without a numeric dia (F-31),
    -- (6) a named autosens or meal file that cannot be read or parsed, (7) a key that
    -- appears twice in an object (issue #20), (8) a number too large for a double (#21)
    let optJson (f : Option String) : IO (Option (Json × Array String)) := match f with
      | none => pure none
      | some f => do try pure (some (← readJsonD f)) catch _ => pure none
    let asj ← optJson autosensFile
    let mlj ← optJson mealFile
    let typeBad := typeIssues ioj ctj glj prj (asj.map (·.1)) (mlj.map (·.1))
    let named : List (String × Json × Array String) :=
      [("iob", ioj, iobDups), ("currenttemp", ctj, ctDups), ("glucose", glj, glDups), ("profile", prj, prDups)] ++
      (match asj with | some (j, d) => [("autosens", j, d)] | none => []) ++
      (match mlj with | some (j, d) => [("meal", j, d)] | none => [])
    let dupBad := named.filterMap fun (w, _, d) =>
      if d.isEmpty then none else some s!"{w} ({", ".intercalate (d.toList.map (·.quote))})"
    let bigBad := named.filterMap fun (w, j, _) => if JsonParse.outOfRange j then some w else none
    -- (6) an autosens or meal file that was named but cannot be read or parsed. oref0 then
    -- carries on without it (autosens ratio 1, no meal data), and so does aid-lean without
    -- --safe; with --safe a file the user named must be usable.
    let unreadable (what : String) (f : Option String) : IO (List String) := match f with
      | none => pure []
      | some f => do
        try let _ ← readJson f; pure []
        catch _ => pure [s!"{what} file {f} cannot be read or parsed (oref0 would carry on without it)"]
    let fileBad := (← unreadable "autosens" autosensFile) ++ (← unreadable "meal" mealFile)
    let reasons : List String := fileBad ++
      (if dupBad.isEmpty then [] else
        [s!"a key appears twice in an object, and JavaScript keeps the last value: {"; ".intercalate dupBad}"]) ++
      (if bigBad.isEmpty then [] else
        [s!"a number too large for a double, which JavaScript reads as Infinity (D2): {", ".intercalate bigBad}"]) ++
      (if typeBad.isEmpty then [] else
        [s!"null or wrongly typed values, which JavaScript reads differently (D4): {", ".intercalate typeBad}"]) ++
      (if validInputB inp then [] else ["profile or autosens outside the valid domain (V0-V10)"]) ++
      (if !meal.carbs.truthyN || (match meal.lastCarbTime with | some (.fin _) => true | _ => false) then []
       else ["meal data has carbs but no numeric lastCarbTime (F-06)"]) ++
      -- the same date interpretation as the controller (DetermineBasal: timeClip gs.date.js):
      -- a date beyond JavaScript's range (±8.64e15 ms) is invalid there too
      (match DateFmt.timeClip gs.date.js with | .fin _ => [] | .nan => ["glucose reading has no valid date (F-11)"]) ++
      -- determine-basal does not read `dia`, but insulin on board is computed from the same
      -- profile; without a numeric `dia` oref0's IOB is 0 whatever was given (F-31).
      (match (profileOf prj).dia with | some (.fin _) => [] | _ => ["profile has no numeric dia, so insulin on board computed from it is 0 (F-31)"]) ++
      -- Not in oref0: oref0 computes `fractionCarbsLeft = mealCOB / carbs` without a check
      -- (determine-basal.js:709). With COB and no positive carbs it is NaN or infinite, and at
      -- low BG oref0 then issues rate 0 with a NaN duration (F-23).
      (if !meal.mealCOB.truthyN || (match meal.carbs with | some (.fin c) => decide (0 < c) | _ => false) then []
       else ["meal data has mealCOB but no positive carbs (F-23)"])
    if !reasons.isEmpty then
      IO.eprintln s!"aid-lean --safe: refusing input: {"; ".intercalate reasons}; no suggestion"
      return 2
  let r := if o.fixed then LeanAID.Fixed.determineBasalFixed inp else determineBasal inp
  match r.error with
  | some e => IO.eprintln e
  | none => IO.println (JsonOut.result r)
  return 0

/-- One case of `aid-lean batch`: a JSON object with the contents of the CLI's input
    files (`iob`, `currenttemp`, `glucose`, `profile`, optional `autosens`, `meal`),
    `microBolusAllowed` and `currentTime` (epoch ms). -/
def batchInput (j : Json) : Option DBInputs :=
  let tz : Int := 0
  let get := fun k => (field j k).getD .null
  let entries := match get "glucose" with
    | .arr a => a.toList.map (entryOf · tz)
    | _ => []
  match Glucose.getLastGlucose entries with
  | none => none
  | some gs =>
    let now : Int := match num j "currentTime" with
      | some (.fin q) => q.floor
      | _ => 0
    let inp : DBInputs :=
      { glucose_status := some gs, currenttemp := some (currentTempOf (get "currenttemp")),
        iob_data := some (iobInputOf (get "iob") tz), profile := some (profileOf (get "profile")),
        autosens_data := (field j "autosens").bind fun a => match a with
          | .obj _ => some { ratio := num a "ratio" } | _ => none,
        meal_data := some (match field j "meal" with | some m => mealOf m | none => {}),
        microBolusAllowed := (bool j "microBolusAllowed").getD false, reservoir_data := .null,
        clock := { now, tzOffsetMin := tz } }
    some inp

/-- How `aid-lean batch` prints a result. -/
def resultLine (r : Result) : String :=
  match r.error with
  | some e => JsonOut.obj [("error", some (JsonOut.str e))]
  | none => JsonOut.result r

/-- `aid-lean batch`'s output for one case: oref0's result, or with `mode` `fixed` the
    corrected result, or with `fixedTriggers` the corrected result and the triggers. -/
inductive BatchMode | oref0 | fixed | fixedTriggers

def batchCase (j : Json) (mode : BatchMode := .oref0) : String :=
  match batchInput j with
  | none => "{\"error\":\"no glucose\"}"
  | some inp =>
    match mode with
    | .oref0 => resultLine (determineBasal inp)
    | .fixed => resultLine (LeanAID.Fixed.determineBasalFixed inp)
    | .fixedTriggers =>
      "{\"triggers\":[" ++ ",".intercalate ((LeanAID.Fixed.triggers inp).map JsonOut.str) ++ "],\"result\":" ++
        resultLine (LeanAID.Fixed.determineBasalFixed inp) ++ "}"

/-- `aid-lean batch <cases.jsonl>`: one output line per input line (time zone UTC). -/
def batch (path : String) (mode : BatchMode := .oref0) : IO UInt32 := do
  let h ← IO.FS.Handle.mk path .read
  let out ← IO.getStdout
  let rec loop (fuel : Nat) : IO Unit := do
    match fuel with
    | 0 => pure ()
    | fuel + 1 =>
      let line ← h.getLine
      if line.isEmpty then pure () else
      match JsonParse.parseLine line with
      | .ok j => out.putStrLn (batchCase j mode)
      | .error e => out.putStrLn s!"{JsonOut.obj [("parseError", some (JsonOut.str e))]}"
      loop fuel
  loop 100000000
  return 0

def selftest : IO UInt32 := do
  let db := DetermineBasalData.all
  let dis := DetermineBasalData.disabled
  let rb := SmallData.roundBasal
  let st := SmallData.setTempBasal
  let bl := SmallData.basalLookup
  let md := SmallData.maxDailyBasal
  let gl := SmallData.getLastGlucose
  let ch := SmallData.cobHistory
  let iob := IobData.all
  let dbOk := (db.filter DBCase.ok).length
  let disOk := (dis.filter DBCase.ok).length
  let rbOk := (rb.filter RBCase.ok).length
  let stOk := (st.filter STBCase.ok).length
  let blOk := (bl.filter BasalLookupCase.ok).length + (md.filter MaxDailyCase.ok).length
  let glOk := (gl.filter GLGCase.ok).length
  let chOk := (ch.filter COBHCase.ok).length
  let iobExact := (iob.filter IobCase.ok).length
  let iobTies := (iob.filter IobCase.okUpToTies).length
  IO.println s!"determine_basal (oref0 tests)        {dbOk}/{db.length}"
  IO.println s!"determine_basal (disabled tests)     {disOk}/{dis.length}"
  IO.println s!"round_basal                          {rbOk}/{rb.length}"
  IO.println s!"setTempBasal                         {stOk}/{st.length}"
  IO.println s!"basal lookup / max daily basal       {blOk}/{bl.length + md.length}"
  IO.println s!"getLastGlucose                       {glOk}/{gl.length}"
  IO.println s!"meal history                         {chOk}/{ch.length}"
  IO.println s!"iob (exact)                          {iobExact}/{iob.length}"
  IO.println s!"iob (up to rounding ties)            {iobTies}/{iob.length}"
  let total := db.length + dis.length + rb.length + st.length + bl.length + md.length + gl.length + ch.length + iob.length
  let passed := dbOk + disOk + rbOk + stOk + blOk + glOk + chOk + iobTies
  IO.println s!"selftest: {passed}/{total} conformance cases ({iobTies - iobExact} at rounding ties)"
  return (if passed == total then 0 else 1)

end App

/-- The commands that print doses first print `App.notForDosing` on standard error. -/
def doses (cmd : IO UInt32) : IO UInt32 := do
  App.note App.notForDosing
  cmd

def main (args : List String) : IO UInt32 := do
  -- an error (a file that cannot be read, input that cannot be parsed) is reported as
  -- "aid-lean: ..." with exit code 1, not as Lean's "uncaught exception: ..." (issue #16)
  let rc ← try (match args with
    | "determine-basal" :: rest => App.determineBasalCmd rest
    | ["selftest"] => App.selftest
    | ["batch", f] => doses (App.batch f)
    | ["batch", f, "--fixed"] => doses (App.batch f .fixed)
    | ["batch", f, "--fixed-triggers"] => doses (App.batch f .fixedTriggers)
    | ["serve"] => doses App.Serve.serve
    | ["serve", "--fixed"] => doses (App.Serve.serve true)
    | ["iob-batch", f] => doses (App.IobBatch.batch f)
    | ["iob-batch", f, "--fixed"] => doses (App.IobBatch.batch f true)
    | ["--help"] | ["-h"] | ["help"] => do IO.println App.usage; pure 0
    | ["--version"] => do IO.println App.versionLine; pure 0
    | _ => do IO.eprintln App.usage; pure 1)
    catch e => do App.note s!"aid-lean: {e}"; pure 1
  -- a decision or a count that could not be written must not look like success
  if !(← App.flushStdout) && rc == 0 then return 1
  return rc
