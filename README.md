# LeanAID: oref0 in Lean 4

**Research artifact. Not a medical device. Nothing here may be used to dose insulin.**

**What the proofs are about.** The decisions of the Lean translation, one call at a time, for
input that passes our validity checks, each with the exceptions listed in
[docs/REQUIREMENTS.md](docs/REQUIREMENTS.md): the rate and boluses the program asks for, not
the insulin a pump delivers (apart from one bound in a simplified pump model, R20) or a
patient's glucose. They take insulin on board and the
glucose predictions as the program computes them; those calculations are tested, not proved.
If they are wrong, the program can give more insulin than the correct values would allow,
and every safety theorem still holds, because the theorems relate the dose to the program's
own values (the maximum rate depends on the profile only).
The validity checks (V0-V10) make the settings consistent (for example a maximum rate at
least the scheduled rate); they do not bound them clinically (see "Limits").
That the translation decides as oref0 does is tested, not proved. Of 23 rules adapted from
FDA research on insulin pumps, 10 are proved, 6 in part, and 3 do not hold for oref0
(findings); the findings are the main result.

[oref0](https://github.com/openaps/oref0) is the open-source algorithm that decides insulin
doses in do-it-yourself automated insulin delivery systems (OpenAPS, and the dosing logic of
AndroidAPS, Trio and iAPS). It is written in JavaScript and has never been reviewed by a
regulator.

This repository contains:

1. **A translation of oref0 0.7.1 into Lean 4**, function by function: the dose decision
   (`determine-basal`), the temp-basal cap and rounding, insulin on board, the basal schedule,
   the glucose status and the meal history. That is the part of oref0 that decides each dose:
   10 of the 31 files of its algorithm library (`lib/`), 2,483 of 5,595 lines of JavaScript
   (44%), translated into 3,206 lines of Lean (`docs/numbers.json`, `linesOfLean.core`). Arithmetic follows JavaScript: every
   operation is computed on rationals and rounded to the nearest IEEE-754 double, with
   JavaScript's NaN behaviour. Three edge cases differ: division by zero gives NaN instead of
   ±Infinity, overflow beyond about 1.8·10³⁰⁸ and `-0` are not modelled
   ([docs/DESIGN.md](docs/DESIGN.md), D1-D3). The core uses no `Float`.
2. **A native executable, `aid-lean`**, compiled from the same Lean code through Lean's C
   backend. `aid-lean determine-basal` takes the same input files (oref0's
   `--missing-auto-sens-ok` and `--missing-meal-ok` options are not supported) and prints JSON in the same format as
   `oref0-determine-basal`, so the two can be run side by side. The output was identical on
   every tested case (item 3), but it is not identical on all inputs. Values of an unexpected JSON
   type, such as `null` or a number written as a string, are read as missing, unlike in
   JavaScript, so on those inputs the two can differ ([docs/DESIGN.md](docs/DESIGN.md), D4).
   Division by zero (D1) is reached by one valid input found so far, a meal dated two hours
   ahead (F-17): the rate is the same, but two prediction curves are missing from the JSON.
3. **Tests against the original**, on the same inputs:
   - oref0's own test cases: 148 of 148 identical;
   - 100,000 random dose decisions: 100,000 identical, output byte for byte;
   - 100,000 random pump histories through insulin on board, meal history and the basal
     schedule: 100,000 identical;
   - **branch coverage** of the translated oref0 JavaScript (not of the Lean code): of 877
     branches, the random and targeted comparisons take 850 and oref0's own tests 16 more
     (866 in all); 10 others are argued unreachable by hand (with the lines), and one is used
     only by code that is not translated ([docs/COVERAGE.md](docs/COVERAGE.md));
   - **virtual patients**: 30 simulated patients (simglucose), 512 closed-loop runs of 2 to 7
     days; in the runs driven by `aid-lean`, all 220,608 decisions are identical to oref0's
     ([docs/SIM.md](docs/SIM.md)).
4. **Machine-checked proofs** about the decisions of the Lean translation: 402 theorems and
   lemmas (`LeanAID/Proofs`), no `sorry`; `scripts/check.sh` rejects `sorry`, `axiom`,
   `native_decide` and `decide +native` in every proof file, checks that every theorem in
   `LeanAID/Proofs`, `LeanAID/Fixed` and `LeanAID/Time` uses only Lean's three standard
   axioms, and prints the axioms of the 127 headline theorems. For input that passes our validity checks they include
   rules adapted from FDA research on insulin pumps (every rate the algorithm sets that is a
   number stays within the maximum rate, up to half a pump step from rounding; when glucose is
   below oref0's low threshold and not rising and oref0's own input checks pass, it sets a zero
   temporary rate (whose duration can be NaN, F-23, which a pump rejects) or keeps one
   running, and gives no microbolus; at the insulin-on-board limit,
   as oref0 computes it, no microbolus and no rate set above the sensitivity-adjusted normal
   rate; for error-coded, noisy, flat or out-of-date sensor data, no microbolus and no rate set
   above the scheduled basal rounded to the pump's step),
   each with the conditions and exceptions listed in [docs/REQUIREMENTS.md](docs/REQUIREMENTS.md), and 52 of oref0's
   unit tests generalized: 40 to a general rule, 12 to the action oref0 takes.
5. **Ways to make oref0 even more robust**, each reproduced by running the original
   ([docs/FINDINGS.md](docs/FINDINGS.md)). Most are edge cases that need unusual input, which
   the apps around oref0 normally supply correctly, so they may have no effect in practice.
   The main ones: a glucose reading with no date is not checked for age (F-11); without a
   maximum-basal setting the rate cap does not apply (F-12); rounding after capping can go
   over the cap by at most half a pump step (F-04); a long temp basal crossing a schedule
   change or midnight can be partly left out of the insulin-on-board calculation (F-24).

The work was carried out by an AI agent and checked by Lean: a proof counts only if `lake
build` accepts it. How the agents were set up, what people did, and how the results were
checked: [docs/METHOD.md](docs/METHOD.md).

Project page: <https://beneficial-ai-foundation.github.io/LeanAID/>

## Layout

| path | contents |
|---|---|
| `LeanAID/Core/` | the translation of oref0 (JavaScript numbers, determine-basal, IOB, meal history, basal schedule) |
| `LeanAID/Proofs/` | safety theorems and oref0's tests as general theorems |
| `LeanAID/Conformance/` | oref0's test cases replayed in Lean |
| `LeanAID/Time/` | a model of the loop over many cycles, and theorems about runs |
| `LeanAID/Fixed/` | the corrected version: fixes for F-04, F-11, F-12, F-23, F-24, with proofs that nothing else changed compared with the unchanged translation ([docs/FIXED.md](docs/FIXED.md)) |
| `App/` | the `aid-lean` executable |
| `scripts/difftest/` | differential tests against oref0 |
| `scripts/coverage/` | branch coverage of oref0 |
| `scripts/findings/` | one reproduction script per main finding |
| `scripts/fixes/` | the fixes of `LeanAID/Fixed` as patches to oref0, and their tests |
| `sim/` | virtual-patient harness (simglucose) |
| `docs/` | design, requirements and traceability, findings, coverage, simulation results |
| `site/` | the project page |

## Build and check

Prerequisites: [elan](https://github.com/leanprover/elan) (the Lean version is in
`lean-toolchain`). Supported platforms: Linux and macOS. On Windows, `lake build` and
`aid-lean` work, but `lake test` and the scripts need bash and python3 on PATH (Git Bash
or WSL), and only `TZ=UTC` is honoured: any other zone comes from Windows' own setting,
so `scripts/current-time-test.sh` skips its 13 cases in other zones there. No one has run
`lake test` on Windows since these changes.

```bash
lake build                         # the translation, all proofs, the conformance checks
lake test                          # build + aid-lean selftest + scripts/check.sh
.lake/build/bin/aid-lean selftest  # replays oref0's test cases
```

Without oref0 in `vendor/oref0` (next section), `scripts/check.sh` skips its comparisons
with oref0 and the `--safe` and `--currentTime` regression cases, and, until
`bash scripts/fixes/apply.sh` has run, the `--fixed` cases; its last line then says "OK for
the checks that ran" and names each skipped check.

## Compare with oref0

Needs Node 24 and oref0 at the pinned commit in `vendor/oref0`:

```bash
git clone https://github.com/openaps/oref0 vendor/oref0
git -C vendor/oref0 checkout 88cf032aa74ff25f69464a7d9cd601ee3940c0b3
(cd vendor/oref0 && npm install --no-save)

bash scripts/check.sh                             # forbidden constructs, axioms, findings, targeted cases
TZ=UTC node scripts/difftest/run.js 100000 7      # random dose decisions
TZ=UTC node scripts/difftest/iob.js 100000 1      # random pump histories (hours of CPU time)
bash scripts/coverage/run.sh                      # branch coverage (about 50 minutes)
node scripts/findings/run.js                      # reproduce F-04, F-11, F-12 on oref0
python3 scripts/mutate.py                         # mutation testing
node scripts/report.js                            # docs/numbers.json
```

One decision, as `oref0-determine-basal`:

```bash
.lake/build/bin/aid-lean determine-basal iob.json currenttemp.json glucose.json profile.json \
  --auto-sens autosens.json --meal meal.json [--microbolus] [--currentTime T] [--safe]
```

`T` is epoch milliseconds (as in oref0's `examples/example.sh`) or an ISO date; a time
that cannot be read is an error, never replaced by the clock. As in oref0, a date and time
without a zone is local time, and an empty value or `0` means "not given". The forms that
are read, and the cases where `aid-lean` and oref0 still differ, are in
[docs/DESIGN.md](docs/DESIGN.md), "Time".

`--safe` refuses inputs whose newest glucose reading, the one the glucose status is built
from, has no date, a missing maximum-basal setting or other settings outside the validity
checks (V0-V10, [docs/DESIGN.md](docs/DESIGN.md)), carbs without a meal time, COB without positive
carbs (F-23), a profile without a numeric `dia` (F-31), a noisy reading (noise 2 or more, below 3) with
no `noisyCGMTargetMultiplier` in the profile (F-29), an `--auto-sens` or
`--meal` file it cannot read or parse, a `null` or wrongly typed value in a field the model reads,
a key that appears twice in an object, or a number too large for a double (also with `--fixed`, although the corrected version handles the
first two). Without it, `aid-lean` decides as oref0 does, findings included, except on `null` or
wrongly typed values (D4), numbers too large for a double (D2) and where a division by zero is reached (D1, F-17: same rate,
different prediction curves).

## The corrected version (`--fixed`)

`LeanAID/Fixed/` is a corrected oref0 next to the unchanged translation: the smallest fixes
of F-04 (a rate rounded above `maxSafeBasal`), F-11 (undated glucose, and readings 5 to 5.05
minutes in the future), F-12 (missing
`max_basal`), F-23 (low-glucose suspend with a NaN duration) and F-24 (`splitTimespan` drops
insulin), each calling `LeanAID/Core` for everything it does not fix. For each fix Lean
proves when it changes anything (a trigger), that nothing else changes compared with the
unchanged Lean translation (which is tested, not proved, to agree with oref0; agreement with
oref0 patched the same way is also tested), and that it works (with two limits: for
F-04, F-12 and F-23 the trigger is the fix's own condition, so "nothing else changes" says
that the change is confined to that branch, not that it is minimal; and the F-24 theorem
would also hold for a split that changes nothing, docs/FIXED.md);
for the combined version it proves the safety rules without the rounding and undated-reading
exceptions (for example, every rate it sets at most `maxSafeBasal`, with no rounding
allowance); other exceptions remain and are listed in docs/FIXED.md. The same fixes
are JavaScript patches to oref0 (`scripts/fixes/`), applied to a copy, never to `vendor/`.
Details, results and what is not proved: [docs/FIXED.md](docs/FIXED.md).

```bash
.lake/build/bin/aid-lean determine-basal … --fixed   # the corrected decision
.lake/build/bin/aid-lean batch cases.jsonl --fixed    # also --fixed-triggers, iob-batch --fixed, serve --fixed
bash scripts/fixes/apply.sh                          # patched copy of oref0 in scripts/fixes/out/
TZ=UTC node scripts/difftest/run.js 100000 7 --fixed # against oref0 and the patched oref0
TZ=UTC node scripts/difftest/iob.js 100000 1 --fixed
TZ=UTC node scripts/fixes/test.js                    # oref0's tests and the findings on the patched copy
```

Without `--fixed`, `aid-lean` is the faithful translation and nothing changes.

## Commands

The commands that print doses (`determine-basal`, `batch`, `serve`, `iob-batch`) first print
one line on standard error: `aid-lean: research artifact, not a medical device: do not use
its output to dose insulin.` If standard error cannot be written, the line is left out and
the command goes on. Standard output keeps oref0's JSON format (item 2 at the top of this
file says where the two can still differ); oref0 itself writes diagnostics to standard error.

| command | what it does |
|---|---|
| `determine-basal <iob> <currenttemp> <glucose> <profile> [<autosens>] [<meal>] [options]` | one decision, as `oref0-determine-basal` |
| `selftest` | replays oref0's test cases (148) |
| `batch <cases.jsonl> [--fixed \| --fixed-triggers]` | one decision per input line, a JSON object with `iob`, `currenttemp`, `glucose`, `profile`, optional `autosens` and `meal`, `microBolusAllowed` and `currentTime` (epoch ms); time zone UTC; used by `scripts/difftest/` |
| `serve [--fixed]` | one JSON line in and one out per 5-minute step, insulin on board from pump history and the decision; used by `sim/`; the fields are listed in `App/Serve.lean` |
| `iob-batch <cases.jsonl> [--fixed]` | insulin on board, meal history and basal lookups per input line; used by `scripts/difftest/iob.js`; the fields are listed in `App/IobBatch.lean` |
| `--help`, `-h`, `help`, `determine-basal --help`, `--version` | the usage or the version, on standard output |

Options of `determine-basal`: `--auto-sens F` (`-a`), `--meal F` (`-m`), `--reservoir F`
(`-r`) and `--currentTime T` (`-c`); the autosens and meal files can also be given as the
fifth and sixth file. An option that takes a value refuses another option in its place:
`--meal --safe` is an error, not a meal file named `--safe` (a file with such a name can be
given as `./--safe`). `--microbolus` allows microboluses only if something named `autotune`
(a folder or a file) exists in the current folder, as `oref0-determine-basal` checks
(`bin/oref0-determine-basal.js`); otherwise `aid-lean` says so on standard error and gives none. `--safe` and `--fixed` are described above.

Exit codes of `determine-basal`: 0 when it prints a decision, and also when the algorithm
itself returns an error (the message goes to standard error and nothing to standard output,
as with `oref0-determine-basal`); 0 for `--help`; 1 for a wrong command line, one of the four
required files that cannot be read or parsed, a `--currentTime` that cannot be read or lies
outside JavaScript's date range, no glucose reading, or output that cannot be written (the
message then starts with `aid-lean:`); 2 when `--safe` refuses the input. Input files are read as
`JSON.parse` reads them: a repeated key keeps its last value, and the four required files may
start with a byte-order mark ([docs/DESIGN.md](docs/DESIGN.md), after the table of differences).

## Limits

- The proofs are about what the algorithm decides, not about a patient's glucose.
- The limits on microboluses, on insulin on board and at low predicted glucose (R5, R6,
  R9, R10, R11) compare the dose with insulin on board and the glucose predictions that the
  program computes. Nothing proves those values right. If the program counts insulin on
  board too low, or predicts glucose too high, it can give more insulin than the correct
  values would allow, and every safety theorem still holds, because the theorems only relate
  the dose to the program's own values. For example, R10 limits the rate when the computed
  `eventualBG` is low; if a wrong prediction makes it high, R10 asks for nothing. The
  maximum rate (R1) depends on the profile only. A review found that setting the
  exponential insulin curve to 0, or raising `eventualBG` or `minGuardBG` by 100 mg/dL,
  leaves every safety theorem building. Only concrete checks catch such a change: the
  comparisons with oref0, which show agreement with oref0 and not correctness, and the
  checks that evaluate those values on one input (such as `r10_profile_min_bg_cex`). oref0 itself computes insulin on board 0 when the profile has no `dia`
  (F-31). Details: [docs/REQUIREMENTS.md](docs/REQUIREMENTS.md), section D.
- The proofs assume input that passes the validity checks V0-V10
  ([docs/DESIGN.md](docs/DESIGN.md)). These checks make the settings consistent (for example
  a maximum rate at least the scheduled rate), but they do not bound them clinically. There
  is no lower limit on the target `min_bg`, and no upper limit on `max_iob` or the
  microbolus minutes. There is no check on `dia`, `carb_ratio` or `curve`. With `min_bg` 30,
  oref0 sets 1.65 U/h at a glucose of 45 mg/dL on valid input (F-28). Clinical limits would
  have to be chosen by a clinician.
- `--safe` is verified only in part. Its checks on the input it decides (the validity
  checks, a dated newest reading, a numeric `dia`, carbs with a carb time, COB with carbs, a
  noise multiplier for a noisy reading)
  are one Lean function, and `safe_accepts_valid` proves that an input it accepts meets
  them all, including the hypothesis of the safety theorems. Its checks on the JSON files
  (`null` or wrongly typed values, repeated keys, numbers too large for a double, unreadable
  autosens or meal files) and the JSON reader itself are not proved, and an accepted input can
  still give a NaN command; that the reader reads files as JavaScript's
  `JSON.parse` does is tested only.
- The rest of `lib/` is not translated. Sensitivity detection (`determine-basal/autosens.js`),
  carbs on board (`meal/total.js`, `determine-basal/cob.js`) and autotune compute inputs to
  the dose decision; the Lean version takes their results as given, as oref0's command-line
  tool does. Profile building, the bolus calculator, and oref0's command-line and setup
  scripts (`bin/`) are not translated either.
- The conformance checks use `native_decide` and so trust Lean's compiler; the safety
  theorems are checked by the kernel. The executable also trusts the C compiler.
- The virtual patients are simglucose's (an open reimplementation of the 2008 UVA/Padova
  simulator), which is not FDA-accepted evidence.

## Licence

MIT, Copyright (c) 2026 Beneficial AI Foundation (`LICENSE`). The translation and the
captured test data are derived from oref0, Copyright (c) 2015-2019 OpenAPS Contributors,
also under the MIT licence; see `NOTICE.md`.
