/-
  App.JsonParse — the JSON reader of the unverified input shell.

  It reads JSON as JavaScript's `JSON.parse` does in the three points where Lean's own
  `Json.parse` differs (issues #19 to #21):
  * a repeated key in an object keeps its last value (Lean's parser refuses the file);
  * a number with a huge exponent or a very long digit string is read quickly: only its first
    800 significant digits are kept (plus one digit that records whether any later digit is
    non-zero, which keeps the rounding to a double exact), and a number of more than 400
    decimal digits before the point is clamped to ±10^400, which is beyond the largest double
    (about 1.8e308) and is refused by `--safe` (`outOfRange`). JavaScript reads such a number
    as ±Infinity, which the model does not have (docs/DESIGN.md, D2);
  * `parse (bom := true)` skips a leading byte-order mark, as Node's `require` does for the
    four files that `oref0-determine-basal` loads with it. The meal and autosens files are read
    with `JSON.parse`, which refuses the mark, so they are parsed without it.
  The repeated keys found are returned, so that `--safe` can refuse them.

  RESEARCH ARTIFACT. NOT FOR DOSING INSULIN.
-/
import Lean.Data.Json

namespace App.JsonParse

open Lean Std.Internal.Parsec Std.Internal.Parsec.String

/-- Significant digits kept from a number. A decimal number that lies exactly halfway between
    two doubles has at most 767 significant digits, so 800 digits plus a sticky digit round
    to the same double as the full number. -/
def keepDigits : Nat := 800

/-- Digits of a number: `kept` holds the first `keepDigits` significant digits (leading zeros
    skipped), `dropped` counts the significant digits after them and `sticky` says whether one
    of those was not 0. -/
structure Digits where
  kept : Nat := 0
  nKept : Nat := 0
  dropped : Nat := 0
  sticky : Bool := false

def Digits.push (d : Digits) (c : Char) : Digits :=
  let v := c.toNat - '0'.toNat
  if d.nKept == 0 && v == 0 then d
  else if d.nKept < keepDigits then { d with kept := d.kept * 10 + v, nKept := d.nKept + 1 }
  else { d with dropped := d.dropped + 1, sticky := d.sticky || v != 0 }

/-- Reads digits into `d`; returns the new state and how many digits were read. -/
partial def digitsCore (d : Digits) (n : Nat) : Parser (Digits × Nat) := do
  if ← isEof then return (d, n)
  let c ← peek!
  if '0' ≤ c && c ≤ '9' then
    skip
    digitsCore (d.push c) (n + 1)
  else return (d, n)

/-- An exponent, saturated at 10^9 (any larger exponent gives 0 or the clamped value). -/
partial def expCore (acc : Nat) (n : Nat) : Parser (Nat × Nat) := do
  if ← isEof then return (acc, n)
  let c ← peek!
  if '0' ≤ c && c ≤ '9' then
    skip
    expCore (min (acc * 10 + (c.toNat - '0'.toNat)) 1000000000) (n + 1)
  else return (acc, n)

def expectDigit : Parser Unit := do
  let c ← peek!
  if '0' ≤ c && c ≤ '9' then pure () else fail "expected a digit"

/-- A JSON number. -/
def num : Parser JsonNumber := do
  let neg ← (do let c ← peek!; if c == '-' then skip; pure true else pure false)
  expectDigit
  -- the integer part: `0` or a digit 1-9 followed by digits
  let (d, _) ← (do
    let c ← peek!
    if c == '0' then skip; pure (({} : Digits), 1) else digitsCore {} 0)
  -- the fraction
  let (d, nFrac) ← (do
    if ← isEof then return (d, 0)
    if (← peek!) == '.' then
      skip; expectDigit; digitsCore d 0
    else return (d, 0))
  -- the exponent
  let e : Int ← (do
    if ← isEof then return 0
    let c ← peek!
    if c == 'e' || c == 'E' then
      skip
      let s ← (do
        if ← isEof then return (1 : Int)
        let c ← peek!
        if c == '-' then skip; pure (-1 : Int)
        else if c == '+' then skip; pure 1 else pure 1)
      expectDigit
      let (x, _) ← expCore 0 0
      pure (s * x)
    else return 0)
  if d.nKept == 0 then return JsonNumber.fromInt 0
  -- value = kept · 10^scale, plus a sticky digit when a dropped digit was not 0
  let (m, scale) : Nat × Int :=
    if d.sticky then (d.kept * 10 + 1, (d.dropped : Int) - 1 + e - nFrac)
    else (d.kept, (d.dropped : Int) + e - nFrac)
  let digitsOfM : Int := (toString m).length
  let sign : Int := if neg then -1 else 1
  -- decimal position of the leading digit: the number is about 10^(magnitude - 1)
  let magnitude := digitsOfM + scale
  if magnitude > 400 then return ⟨sign * (10 ^ 400 : Nat), 0⟩
  if magnitude < -400 then return JsonNumber.fromInt 0
  if scale ≥ 0 then return ⟨sign * (m * 10 ^ scale.toNat), 0⟩
  else return ⟨sign * m, (-scale).toNat⟩

mutual

  partial def arrayCore (acc : Array Json) (dups : Array String) : Parser (Array Json × Array String) := do
    let (hd, dups) ← anyCore dups
    let acc := acc.push hd
    let c ← any
    if c == ']' then ws; return (acc, dups)
    else if c == ',' then ws; arrayCore acc dups
    else fail "unexpected character in array"

  /-- Like Lean's `objectCore`, but a repeated key replaces the earlier value, as in
      `JSON.parse`, and is recorded. -/
  partial def objectCore (kvs : Std.TreeMap.Raw String Json) (dups : Array String) :
      Parser (Std.TreeMap.Raw String Json × Array String) := do
    let c ← peek!
    if c != '"' then fail "expected \""
    skip
    let k ← Lean.Json.Parser.str
    ws
    let dups := if kvs.contains k then dups.push k else dups
    let c ← peek!
    if c != ':' then fail "expected :"
    skip; ws
    let (v, dups) ← anyCore dups
    let c ← any
    if c == '}' then ws; return (kvs.insert k v, dups)
    else if c == ',' then ws; objectCore (kvs.insert k v) dups
    else fail "unexpected character in object"

  partial def anyCore (dups : Array String) : Parser (Json × Array String) := do
    let c ← peek!
    if c == '[' then
      skip; ws
      if (← peek!) == ']' then skip; ws; return (Json.arr #[], dups)
      let (a, dups) ← arrayCore #[] dups
      return (Json.arr a, dups)
    else if c == '{' then
      skip; ws
      if (← peek!) == '}' then skip; ws; return (Json.obj ∅, dups)
      let (kvs, dups) ← objectCore ∅ dups
      return (Json.obj kvs, dups)
    else if c == '"' then
      skip
      let s ← Lean.Json.Parser.str
      ws
      return (Json.str s, dups)
    else if c == 'f' then skipString "false"; ws; return (Json.bool false, dups)
    else if c == 't' then skipString "true"; ws; return (Json.bool true, dups)
    else if c == 'n' then skipString "null"; ws; return (Json.null, dups)
    else if c == '-' || ('0' ≤ c && c ≤ '9') then
      let n ← num
      ws
      return (Json.num n, dups)
    else fail "unexpected input"

end

/-- A whole JSON text, with the repeated keys found in it. -/
def top : Parser (Json × Array String) := do
  ws
  let r ← anyCore #[]
  eof
  return r

/-- Parses a JSON text as `JSON.parse` does (see the header); with `bom`, a leading
    byte-order mark is skipped first, as Node's `require` does. -/
def parse (s : String) (bom : Bool := false) : Except String (Json × Array String) :=
  let s := if bom && s.startsWith "\uFEFF" then s.drop 1 |>.toString else s
  Parser.run top s

/-- One line of `serve`, `batch` or `iob-batch`: a JSON object (issue #22). -/
def parseLine (s : String) : Except String Json :=
  match parse s with
  | .ok (j@(.obj _), _) => .ok j
  | .ok _ => .error "expected a JSON object"
  | .error e => .error e

/-- The largest finite double rounds up to infinity from 2^1024 - 2^970 on (round half to
    even), so `JSON.parse` gives ±Infinity for a number of at least this size. -/
def overflowBound : Rat := (2 : Rat) ^ 1024 - (2 : Rat) ^ 970

/-- Whether some number in `j` is too large for a double, so that `JSON.parse` would read it
    as ±Infinity (D2). -/
partial def outOfRange : Json → Bool
  | .num n =>
    let q : Rat := (n.mantissa.natAbs : Rat) / ((10 : Rat) ^ n.exponent)
    decide (q ≥ overflowBound)
  | .arr a => a.any outOfRange
  | .obj kvs => kvs.foldl (fun b _ v => b || outOfRange v) false
  | _ => false

end App.JsonParse
