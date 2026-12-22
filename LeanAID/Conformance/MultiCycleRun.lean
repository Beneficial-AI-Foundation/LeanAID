import LeanAID.Conformance.TimeRuns
import LeanAID.Time.Boluses
import LeanAID.Time.Fresh

/-!
# A run with many dosing cycles that meets every hypothesis of the run theorems

The theorems of `LeanAID/Time` assume configuration and run hypotheses: `Legal`,
`ValidSchedule`, `SmbMinutesOk`, `AutosensOk` (here from `AutosensClamped`), `InvRate`,
`InitRemaining`, `InitDouble`, a finite `SMBInterval`, `DoubleDates`, `RecordedNear` and
`SpacedReadings`. If no run that doses met all of them at once, the theorems would hold
vacuously. `mcRun` is a concrete run that meets all of them and doses in many cycles.

**The run.** `envMC` has a schedule of 1 U/h from 0:00 and 0.85 U/h from 6:00, `max_basal`
3 U/h, `max_iob` 2 U, ISF 50 mg/dL/U, target 100 mg/dL, `autosens_max` 1.2, the exponential
curve `rapid-acting` with DIA 5 h, and SMB always enabled. A 0.5 U/h temp runs from
`t0 − 10 min` to `t0 + 20 min`, and the initial pump history holds it. `t0` is 12:00 UTC.
`mcRun` has 24 steps five minutes apart. Each step holds one dated reading and one accepted
cycle with microboluses allowed and autosens ratio 1.1. Glucose rises from 120 to 205 mg/dL,
falls to 60 mg/dL and rises again to 90 mg/dL (`bgs`).

**Checks.**
- `mcRun_table`: the rate, duration and units of all 24 cycles. Seven cycles set a
  positive temp (3, 1.2, 1.3, 0.95, 0.95, 0.41 and 2.25 U/h), six cycles issue a microbolus,
  and six set a zero temp.
- `mcRun_smbs`: the six accepted microboluses, at minutes 5, 10, 15, 20, 110 and 115.
- `mcRun_low`: the cycles at minutes 50 to 100 meet `LowCycle`.
- `mcRun_window`: four microboluses fall in the window `[t0, t0 + 30 min)`.
- `mcRun_hyps`: the run meets every hypothesis listed above, with `δ = 0` and a reading
  spacing of 5 minutes.

**Theorems applied to the run.** `mcRun_envelope` (`rate_envelope`), `mcRun_fail_safe`
(`p4b_fail_safe`), `mcRun_R20` (`p6_delivered_sched`), `mcRun_bolus` (`p6_bolus`),
`mcRun_gap` (`p5_gap`), `mcRun_fresh` (`p1_true_age_head`) and `mcRun_low_pump`
(`low_glucose_pump`). Each is the theorem with every hypothesis discharged for `mcRun`.
`mcRun_R20_window` combines `mcRun_R20` with `mcRun_window`.

The cycle checks use `native_decide`, which trusts compiled evaluation (`Lean.ofReduceBool`),
as the `i2Run` checks of `LeanAID.Conformance.TimeRuns` do. The configuration checks and the
reading checks use `decide +kernel`. The run was not replayed against oref0 in JavaScript:
its pump history is encoded by `encodeAction`.

Research artifact. Not for dosing insulin.
-/

namespace LeanAID.Time.MultiRun

open LeanAID LeanAID.Time LeanAID.Iob LeanAID.Proofs

export LeanAID.Time.Examples (t0 mn)

open LeanAID.Time.Runs (rdAt results smbs)

/-! ### Readings of a run built from a script -/

/-- The reading of an environment event, `none` for a user bolus. -/
def EnvEvent.reading? : EnvEvent → Option Reading
  | .reading r => some r
  | .userBolus _ => none

/-- The readings of a script, in order. -/
def scriptReadings (sc : List ScriptStep) : List Reading :=
  sc.flatMap fun ss => ss.env.filterMap EnvEvent.reading?

theorem envEvents_readings : ∀ es : List EnvEvent,
    (es.map EnvEvent.toEvent).filterMap Event.reading? = es.filterMap EnvEvent.reading?
  | [] => rfl
  | e :: es => by
    have ih := envEvents_readings es
    cases e <;> simp only [List.map_cons, List.filterMap_cons, EnvEvent.toEvent, Event.reading?,
      EnvEvent.reading?, ih]

theorem stepEvents_readings (env : Env) (s : PState) (ss : ScriptStep) :
    (stepEvents env s ss).filterMap Event.reading? = ss.env.filterMap EnvEvent.reading? := by
  unfold stepEvents
  cases ss.cycle with
  | none => exact envEvents_readings ss.env
  | some fo =>
    obtain ⟨f, o⟩ := fo
    simp only [List.filterMap_append, envEvents_readings]
    simp [cycleEvent, Event.reading?]

/-- The readings of `build env s sc` are the readings of the script `sc`, in order. -/
theorem readingsOf_build (env : Env) : ∀ (s : PState) (sc : List ScriptStep),
    readingsOf (build env s sc) = scriptReadings sc
  | _, [] => by simp [build, readingsOf, scriptReadings]
  | s, ss :: rest => by
    simp only [build]
    split
    · rename_i h
      have h0 : (stepEvents env s ss).filterMap Event.reading? = [] := by
        simp only [List.isEmpty_iff] at h; rw [h]; rfl
      rw [stepEvents_readings] at h0
      rw [readingsOf_build env s rest]
      simp [scriptReadings, h0]
    · have ih := readingsOf_build env (applyStep s { time := ss.time, events := stepEvents env s ss }) rest
      simp only [readingsOf, List.flatMap_cons] at ih ⊢
      rw [ih, stepEvents_readings]
      simp [scriptReadings]

theorem mem_readingsOf {r : Run Event} {st : Step Event} {rd : Reading} (hst : st ∈ r)
    (hrd : Event.reading rd ∈ st.events) : rd ∈ readingsOf r := by
  simp only [readingsOf, List.mem_flatMap, List.mem_filterMap]
  exact ⟨st, hst, _, hrd, rfl⟩

/-! ### Decision procedures for the reading hypotheses -/

/-- Every reading is recorded at its true time `x`, an integer with `0 < x ≤ DateFmt.maxTime`
    and `|x| ≤ 2⁵³`. -/
def exactDatesB (l : List Reading) : Bool :=
  l.all fun rd => rd.recorded == some (.fin (rd.trueTime : Rat)) && decide (0 < (rd.trueTime : Rat)) &&
    decide ((rd.trueTime : Rat) ≤ DateFmt.maxTime) && decide (rd.trueTime.natAbs ≤ 2 ^ 53)

/-- If `exactDatesB` holds for the readings of `r`, then `DoubleDates r` and
    `RecordedNear 0 r`. -/
theorem dates_of_b {r : Run Event} (h : exactDatesB (readingsOf r) = true) :
    DoubleDates r ∧ RecordedNear 0 r := by
  have key : ∀ st ∈ r, ∀ rd : Reading, Event.reading rd ∈ st.events →
      ((rd.recorded = some (.fin (rd.trueTime : Rat)) ∧ 0 < (rd.trueTime : Rat)) ∧
        (rd.trueTime : Rat) ≤ DateFmt.maxTime) ∧ rd.trueTime.natAbs ≤ 2 ^ 53 := by
    intro st hst rd hrd
    have := List.all_eq_true.mp h rd (mem_readingsOf hst hrd)
    simpa only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using this
  constructor
  · intro st hst rd hrd
    obtain ⟨⟨⟨hrec, hpos⟩, hle⟩, hab⟩ := key st hst rd hrd
    exact ⟨rd.trueTime, hrec, hpos, hle, Binary64.rd_intCast hab⟩
  · intro st hst rd hrd x hx
    obtain ⟨⟨⟨hrec, -⟩, -⟩, -⟩ := key st hst rd hrd
    rw [hrec, Option.some.injEq, JsNum.fin.injEq] at hx
    subst hx
    constructor <;> grind

/-- The recorded dates of `l` increase by at least `g` from each reading to every later
    one; an undated reading is not compared. -/
def spacedB (g : Rat) : List Reading → Bool
  | [] => true
  | a :: l => l.all (fun b => match a.recorded, b.recorded with
      | some (.fin xa), some (.fin xb) => decide (xa + g ≤ xb)
      | _, _ => true) && spacedB g l

theorem spaced_of_b {g : Rat} : ∀ {l : List Reading}, spacedB g l = true →
    l.Pairwise fun a b => ∀ xa xb : Rat, a.recorded = some (.fin xa) → b.recorded = some (.fin xb) → xa + g ≤ xb
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    simp only [spacedB, Bool.and_eq_true, List.all_eq_true] at h
    refine List.Pairwise.cons (fun b hb xa xb ha hb' => ?_) (spaced_of_b h.2)
    have := h.1 b hb
    rw [ha, hb'] at this
    simpa using this

/-! ### The environment and the run -/

/-- The profile of `envS` (`LeanAID.Time.Config`) with `max_iob` 2 U, the exponential curve
    `rapid-acting` with DIA 5 h, and SMB always enabled. -/
def profMC : Profile :=
  { max_basal := some 3, max_daily_basal := some 1, max_iob := some 2, sens := some 50,
    carb_ratio := some 10, min_bg := some 100, max_bg := some 100, autosens_max := some 1.2,
    dia := some 5, curve := some "rapid-acting", enableSMB_always := some true,
    basalprofile := [{ i := some 0, minutes := 0, rate := 1 }, { i := some 1, minutes := 360, rate := 0.85 }] }

/-- The environment with profile `profMC` and a 0.5 U/h temp from `t0 − 10 min` to
    `t0 + 20 min`, which is also in the initial pump history. -/
def envMC : Env :=
  { profile := profMC, initTemp := some { rate := 1 / 2, start := t0 - 10 * mn, deadline := t0 + 20 * mn },
    initHistory := encodeAction (.temp (t0 - 10 * mn) (1 / 2) 30) }

/-- Free inputs with microboluses allowed and autosens ratio 1.1. -/
def freeMC : Free := { microBolusAllowed := true, autosens_data := some { ratio := some 1.1 } }

/-- The glucose values, mg/dL, five minutes apart. -/
def bgs : List Nat :=
  [120, 130, 145, 160, 175, 190, 200, 205, 205, 200, 190, 175, 160, 140, 120, 100, 85, 72, 65, 60, 62, 70, 80, 90]

/-- At minute `5k`, a dated reading of `bgs[k]` and an accepted cycle with `freeMC`. -/
def mcScript : List ScriptStep :=
  bgs.zipIdx.map fun (v, k) =>
    { time := t0 + (5 * k : Nat) * mn, env := [rdAt (t0 + (5 * k : Nat) * mn) (.fin v)],
      cycle := some (freeMC, .accepted) }

/-- The run of `mcScript`. -/
def mcRun : Run Event := build envMC envMC.init mcScript

theorem mcRun_legal : Legal envMC mcRun := build_legal envMC mcScript (by decide)

/-! ### What the run does -/

/-- The rate, duration and units of each cycle, by minute after `t0`. -/
def mcTable : List (Int × Option JsNum × Option JsNum × Option JsNum) :=
  let r (q : Rat) : Option JsNum := some (.fin (Binary64.rd q))
  [ (0, none, none, none), (5, some 3, some 30, r (4/10)), (10, none, none, r (4/10)),
    (15, none, none, r (4/10)), (20, none, none, r (1/10)), (25, r (12/10), some 30, none),
    (30, none, none, none), (35, none, none, none), (40, r (13/10), some 30, none),
    (45, r (95/100), some 30, none), (50, some 0, some 60, none), (55, some 0, some 120, none),
    (60, none, none, none), (65, some 0, some 120, none), (70, none, none, none),
    (75, some 0, some 120, none), (80, none, none, none), (85, some 0, some 120, none),
    (90, none, none, none), (95, some 0, some 120, none), (100, none, none, none),
    (105, r (95/100), some 30, none), (110, r (41/100), some 30, r (2/10)),
    (115, some 2.25, some 30, r (3/10)) ]

/-- The facts about the cycles of `mcRun`, evaluated once. -/
theorem mcRun_checks :
    (results envMC mcRun).map (fun (t, r, _) => ((t - t0) / mn, r.rate, r.duration, r.units)) = mcTable ∧
    (cycles envMC mcRun).all (fun c => c.inp.autosens_data.map (·.ratio) == some (some 1.1)) = true ∧
    (smbs envMC mcRun).map (fun (t, _) => (t - t0) / mn) = [5, 10, 15, 20, 110, 115] ∧
    (cycles envMC mcRun).filterMap (fun c => if lowCycleB c then some ((c.time - t0) / mn) else none) =
      [50, 55, 60, 65, 70, 75, 80, 85, 90, 95, 100] ∧
    (smbsIn (finalState envMC mcRun).log t0 (30 * 60000)).length = 4 := by
  native_decide

/-- **The cycles of `mcRun`.** Minute, rate, duration and units of each of the 24 cycles. -/
theorem mcRun_table :
    (results envMC mcRun).map (fun (t, r, _) => ((t - t0) / mn, r.rate, r.duration, r.units)) = mcTable :=
  mcRun_checks.1

/-- The accepted microboluses of `mcRun` are at minutes 5, 10, 15, 20, 110 and 115. -/
theorem mcRun_smbs : (smbs envMC mcRun).map (fun (t, _) => (t - t0) / mn) = [5, 10, 15, 20, 110, 115] :=
  mcRun_checks.2.2.1

/-- The cycles at minutes 50 to 100 meet `LowCycle`, the hypothesis of `low_glucose_pump`. -/
theorem mcRun_low :
    (cycles envMC mcRun).filterMap (fun c => if lowCycleB c then some ((c.time - t0) / mn) else none) =
      [50, 55, 60, 65, 70, 75, 80, 85, 90, 95, 100] :=
  mcRun_checks.2.2.2.1

/-- Four accepted microboluses fall in `[t0, t0 + 30 min)`. -/
theorem mcRun_window : (smbsIn (finalState envMC mcRun).log t0 (30 * 60000)).length = 4 :=
  mcRun_checks.2.2.2.2

/-! ### The hypotheses -/

theorem envMC_config :
    ValidSchedule envMC ∧ SmbMinutesOk envMC ∧ smbInterval envMC.profile = .fin 3 ∧
    scheduleCap envMC = 3 ∧ smbCapOf envMC = 1 / 2 := by
  decide +kernel

theorem mcRun_readings :
    exactDatesB (scriptReadings mcScript) = true ∧ spacedB 300000 (scriptReadings mcScript) = true := by
  decide +kernel

theorem mcRun_autosens : AutosensClamped envMC mcRun := by
  intro c hc a ha
  have h := List.all_eq_true.mp mcRun_checks.2.1 c hc
  rw [ha] at h
  simp only [Option.map_some, beq_iff_eq, Option.some.injEq] at h
  exact ⟨Binary64.rd (11 / 10), Binary64.rd (12 / 10), by rw [h]; decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- **`mcRun` meets every hypothesis of the run theorems.** It is legal; `envMC` passes
    `ValidSchedule` and `SmbMinutesOk` and has `SMBInterval` 3; every autosens ratio is at
    most `autosens_max` (`AutosensClamped`, hence `AutosensOk`); the initial temp has rate
    at most `scheduleCap envMC` (`InvRate`), ends within 30 minutes of `t0`
    (`InitRemaining`) and has a double rate (`InitDouble`); every reading is dated by a
    double equal to its true time (`DoubleDates`, `RecordedNear 0`); and the readings are
    5 minutes apart (`SpacedReadings 300000`). -/
theorem mcRun_hyps :
    Legal envMC mcRun ∧ ValidSchedule envMC ∧ SmbMinutesOk envMC ∧ smbInterval envMC.profile = .fin 3 ∧
    AutosensClamped envMC mcRun ∧ AutosensOk envMC mcRun ∧
    InvRate (scheduleCap envMC) envMC.init ∧ InitRemaining envMC t0 ∧ InitDouble envMC ∧
    DoubleDates mcRun ∧ RecordedNear 0 mcRun ∧ SpacedReadings 300000 mcRun := by
  obtain ⟨hs, hm, hI, hcap, -⟩ := envMC_config
  obtain ⟨hd, hsp⟩ := mcRun_readings
  rw [← readingsOf_build envMC envMC.init] at hd hsp
  have hdates := dates_of_b hd
  refine ⟨mcRun_legal, hs, hm, hI, mcRun_autosens,
    autosensOk_of_clamped (validEnv_of_schedule hs) mcRun_autosens, ?_, ?_, ?_, hdates.1, hdates.2,
    spaced_of_b hsp⟩
  · intro tp h
    simp only [Env.init, envMC, Option.some.injEq] at h
    subst h
    rw [hcap]; decide +kernel
  · intro tp h
    simp only [envMC, Option.some.injEq] at h
    subst h
    decide +kernel
  · intro tp h
    simp only [envMC, Option.some.injEq] at h
    subst h
    decide +kernel

/-! ### The run theorems applied to `mcRun` -/

theorem mcRun_validEnv : ValidEnv envMC := validEnv_of_schedule mcRun_hyps.2.1

/-- `rate_envelope` on `mcRun`: the modeled pump rate never exceeds 3 U/h. -/
theorem mcRun_envelope (k : Int) : rateAt envMC mcRun k ≤ scheduleCap envMC :=
  rate_envelope mcRun_legal mcRun_validEnv mcRun_hyps.2.2.2.2.2.1 (rateCap_of_schedule mcRun_hyps.2.1)
    (sched_le_of_schedule mcRun_hyps.2.1) mcRun_hyps.2.2.2.2.2.2.1 k

/-- `p4b_fail_safe` on `mcRun` with `t0` the time of its first step. -/
theorem mcRun_fail_safe (k : Int) (tp : Temp) (htp : (pumpAt envMC mcRun k).temp = some tp) :
    (0 < tp.rate → max tp.start t0 + 30 * 60000 ≤ k → rateAt envMC mcRun k = envMC.sched k) ∧
    (max tp.start t0 + 120 * 60000 ≤ k → rateAt envMC mcRun k = envMC.sched k) :=
  p4b_fail_safe mcRun_legal mcRun_validEnv mcRun_hyps.2.2.2.2.2.1 mcRun_hyps.2.2.2.2.2.2.2.1 k tp htp

/-- **R20 on `mcRun`.** `p6_delivered_sched` with every hypothesis discharged. -/
theorem mcRun_R20 (t : Int) (n : Nat) :
    integral (rateAt envMC mcRun) t n + ((smbsIn (finalState envMC mcRun).log t n).map Action.units).sum ≤
      scheduleCap envMC * n / msPerHour + (smbsIn (finalState envMC mcRun).log t n).length *
        (smbCapOf envMC + smbCapOf envMC / 2 ^ 50 + 1 / 2 ^ 90) :=
  p6_delivered_sched mcRun_legal mcRun_hyps.2.1 mcRun_hyps.2.2.1 mcRun_hyps.2.2.2.2.2.1
    mcRun_hyps.2.2.2.2.2.2.1 mcRun_hyps.2.2.2.1 t n

/-- R20 on the window `[t0, t0 + 30 min)` of `mcRun`, which holds four microboluses: the
    delivered insulin is at most `3 · 0.5 + 4 · (0.5 + 0.5·2⁻⁵⁰ + 2⁻⁹⁰)` U. -/
theorem mcRun_R20_window :
    integral (rateAt envMC mcRun) t0 (30 * 60000) +
        ((smbsIn (finalState envMC mcRun).log t0 (30 * 60000)).map Action.units).sum ≤
      3 * (30 * 60000 : Nat) / msPerHour + 4 * (1 / 2 + (1 / 2) / 2 ^ 50 + 1 / 2 ^ 90) := by
  have h := mcRun_R20 t0 (30 * 60000)
  rw [mcRun_window, envMC_config.2.2.2.1, envMC_config.2.2.2.2] at h
  exact_mod_cast h

/-- `p6_bolus` on `mcRun` with the cap `smbCapOf envMC = 0.5` U. -/
theorem mcRun_bolus (t : Int) (n : Nat) :
    (smbsIn (finalState envMC mcRun).log t n = [] ∨
      (((smbsIn (finalState envMC mcRun).log t n).length : Rat) - 1) * (60000 * 3 - 3000 - 1 / 2 ^ 30) <
        n * (1 + 1 / 2 ^ 50)) ∧
    ((smbsIn (finalState envMC mcRun).log t n).map Action.units).sum ≤
      (smbsIn (finalState envMC mcRun).log t n).length * (smbCapOf envMC + smbCapOf envMC / 2 ^ 50 + 1 / 2 ^ 90) :=
  p6_bolus mcRun_legal mcRun_validEnv mcRun_hyps.2.2.2.2.2.1 mcRun_hyps.2.2.2.1
    (smbCap_of_schedule mcRun_legal mcRun_hyps.2.1 mcRun_hyps.2.2.1) t n

/-- `p5_gap` on `mcRun`: a cycle that issues units is more than 3 minutes, up to the
    rounding slack, after every earlier nonzero bolus. -/
theorem mcRun_gap {c : CycleAt} (hc : c ∈ cycles envMC mcRun) {u : Rat} (hu : c.res.units = some (.fin u))
    {t1 : Int} {u1 : Rat} {smb : Bool} (hb : Action.bolus t1 u1 smb ∈ c.pre.log) (hu1 : u1 ≠ 0) :
    3 < ageOf (c.time - t1) ∧
      60000 * 3 - 3000 - 1 / 2 ^ 30 < ((c.time - t1 : Int) : Rat) * (1 + 1 / 2 ^ 50) :=
  p5_gap mcRun_legal mcRun_validEnv mcRun_hyps.2.2.2.2.2.1 hc hu hb hu1 mcRun_hyps.2.2.2.1

/-- `p1_true_age_head` on `mcRun` with `δ = 0`: before every increase, the newest reading
    with a truthy value is at most 12.05 minutes old and at most 5.05 minutes in the future
    by its true time. -/
theorem mcRun_fresh : ∀ c ∈ cycles envMC mcRun, Increases envMC c →
    ∃ rd, c.pre.readings.find? (fun rd => rd.value.truthy) = some rd ∧
      -303000 - 1 - 0 < (c.time : Rat) - rd.trueTime ∧ (c.time : Rat) - rd.trueTime < 723000 + 0 := by
  intro c hc hi
  have h := mcRun_hyps
  exact p1_true_age_head mcRun_legal mcRun_validEnv h.2.2.2.2.2.2.2.2.2.1.dated h.2.2.2.2.2.2.2.2.2.2.1 c hc hi
    (SpacedReadings.headSpaced (by decide) h.2.2.2.2.2.2.2.2.2.2.2 c hc)

/-- `low_glucose_pump` on `mcRun`: every accepted cycle of `mcRun` that meets `LowCycle`
    leaves a zero temp running or requests rate 0 with a NaN duration. -/
theorem mcRun_low_pump {c : CycleAt} (hc : c ∈ cycles envMC mcRun) (hacc : c.out = .accepted)
    (hlow : LowCycle c) :
    ZeroFrom envMC mcRun c.time ∨
    (c.res.rate = some 0 ∧ c.res.duration = some .nan ∧ (pumpAt envMC mcRun c.time).temp = c.pre.temp) :=
  low_glucose_pump mcRun_legal mcRun_validEnv mcRun_hyps.2.2.2.2.2.1 mcRun_hyps.2.2.2.2.2.2.2.2.1 hc hacc hlow

end LeanAID.Time.MultiRun
