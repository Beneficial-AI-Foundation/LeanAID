#!/usr/bin/env node
// Collects the project's headline numbers from the build and writes docs/numbers.json.
// Run after `lake build`: node scripts/report.js
// Every number on site/index.html must come from this file. `theorems.total` counts
// LeanAID/Proofs only; `theorems.fixed` counts LeanAID/Fixed (docs/FIXED.md).
'use strict';
var fs = require('fs');
var path = require('path');
var cp = require('child_process');
var ROOT = path.resolve(__dirname, '..');
function sh(c) { return cp.execSync(c, { cwd: ROOT, encoding: 'utf8', stdio: ['ignore', 'pipe', 'pipe'] }); }

var inv = JSON.parse(fs.readFileSync(path.join(ROOT, 'docs/tests-inventory.json'), 'utf8'));
var cls = JSON.parse(fs.readFileSync(path.join(__dirname, 'test-classes.json'), 'utf8'));
var thm = JSON.parse(fs.readFileSync(path.join(__dirname, 'test-theorems.json'), 'utf8'));

var tests = { blocks: inv.length, byFile: {}, byClass: {} };
inv.forEach(function (t) {
  tests.byFile[t.file] = (tests.byFile[t.file] || 0) + 1;
  var c = (cls[t.id] || {}).class; tests.byClass[c] = (tests.byClass[c] || 0) + 1;
});
var ab = inv.filter(function (t) { var c = (cls[t.id] || {}).class; return c === 'A' || c === 'B'; });
var lifted = ab.filter(function (t) { return /^proved|general theorem proved|general lemma proved/.test((thm[t.id] || {}).status || ''); });
tests.classAB = ab.length;
tests.liftedToGeneralTheorems = lifted.length;
// lifted tests whose general theorem only says which of oref0's actions is taken
// (dbDose_neutral, setTempBasal_rate_cases); the exact numbers are checked by evaluation
tests.liftedActionOnly = lifted.filter(function (t) { return /^(dbDose_neutral|setTempBasal_rate_cases)\b/.test((thm[t.id] || {}).theorem || ''); }).length;
tests.liftedRule = tests.liftedToGeneralTheorems - tests.liftedActionOnly;
tests.notLifted = ab.filter(function (t) { return lifted.indexOf(t) < 0; }).map(function (t) { return t.id; });

// safety rules by status, from the "Status summary" of docs/REQUIREMENTS.md
var reqText = fs.readFileSync(path.join(ROOT, 'docs/REQUIREMENTS.md'), 'utf8');
var summary = reqText.slice(reqText.indexOf('## Status summary'));
function ruleGroup(label) {
  var m = summary.match(new RegExp('- \\*\\*' + label + '\\*\\*[^:]*: ([R0-9, ]+)'));
  return m ? m[1].split(',').map(function (x) { return x.trim(); }) : [];
}
var rules = { proved: ruleGroup('Proved'), inPart: ruleGroup('Proved in part'), doesNotHold: ruleGroup('Does not hold'),
  toProve: ruleGroup('To prove or to test'), byConstructionOrTesting: ruleGroup('By construction or by testing') };
var ruleCounts = {}; Object.keys(rules).forEach(function (k) { ruleCounts[k] = rules[k].length; });
ruleCounts.total = Object.keys(rules).reduce(function (n, k) { return n + rules[k].length; }, 0);

// theorems in LeanAID/Proofs
var proofFiles = sh("find LeanAID/Proofs -name '*.lean'").trim().split('\n');
var nThm = 0;
proofFiles.forEach(function (f) { nThm += (fs.readFileSync(path.join(ROOT, f), 'utf8').match(/^theorem /gm) || []).length; });
// theorems in LeanAID/Fixed (the corrected version, docs/FIXED.md), counted separately
var fixedFiles = sh("find LeanAID/Fixed -name '*.lean'").trim().split('\n').filter(Boolean);
var nFixed = 0;
fixedFiles.forEach(function (f) { nFixed += (fs.readFileSync(path.join(ROOT, f), 'utf8').match(/^theorem /gm) || []).length; });
var headline = fs.readFileSync(path.join(__dirname, 'headline.txt'), 'utf8').split('\n')
  .filter(function (l) { return l.trim() && !/^\s*#/.test(l); });

// check.sh (forbidden constructs + axioms)
var check = sh('bash scripts/check.sh');
var axioms = {};
(check.match(/depends on axioms: \[[^\]]*\]/g) || []).forEach(function (m) {
  m.replace(/.*\[|\]/g, '').split(',').forEach(function (a) { a = a.trim(); if (a) axioms[a] = true; });
});
var sorries = (sh("grep -rnw sorry LeanAID App --include=*.lean | grep -v -- '--' || true").trim().split('\n').filter(Boolean)).length;

// conformance (selftest)
var self = sh('.lake/build/bin/aid-lean selftest');
var m = self.match(/selftest: (\d+)\/(\d+) conformance cases \((\d+) at rounding ties\)/);

var lines = function (dir) { return parseInt(sh("cat $(find " + dir + " -name '*.lean') | wc -l").trim(), 10); };

// How much of oref0's lib/ is translated: the files modelled in LeanAID/Core (the same list
// as "Files modelled in Lean" in docs/COVERAGE.md), against every .js file in lib/.
var TRANSLATED = ['basal-set-temp.js', 'determine-basal/determine-basal.js', 'glucose-get-last.js',
  'iob/calculate.js', 'iob/history.js', 'iob/index.js', 'iob/total.js', 'meal/history.js',
  'profile/basal.js', 'round-basal.js'];
var LIB = path.join(ROOT, 'vendor/oref0/lib');
var translated = null;
if (fs.existsSync(LIB)) {
  var countLines = function (f) {
    var s = fs.readFileSync(f, 'utf8'); var all = s.split('\n'); if (all[all.length - 1] === '') all.pop();
    var code = all.filter(function (l) { return l.trim() !== '' && !/^\s*\/\//.test(l); });
    return { lines: all.length, code: code.length };
  };
  var libFiles = sh("cd vendor/oref0/lib && find . -name '*.js' | sed 's|^./||' | sort").trim().split('\n');
  var sum = function (fs_) { return fs_.reduce(function (a, f) { var c = countLines(path.join(LIB, f));
    return { lines: a.lines + c.lines, code: a.code + c.code }; }, { lines: 0, code: 0 }); };
  var tr = sum(TRANSLATED), lib = sum(libFiles);
  translated = { files: TRANSLATED.length, libFiles: libFiles.length, lines: tr.lines, libLines: lib.lines,
    codeLines: tr.code, libCodeLines: lib.code, percentOfLines: Math.round(100 * tr.lines / lib.lines),
    note: 'lines of vendor/oref0/lib/*.js; codeLines leaves out blank lines and // comment lines',
    fileList: TRANSLATED };
}

var out = {
  generated: new Date().toISOString(),
  oref0: '88cf032aa74ff25f69464a7d9cd601ee3940c0b3 (0.7.1)',
  tests: tests,
  rules: ruleCounts,
  theorems: { total: nThm, headline: headline.length, headlineNames: headline, fixed: nFixed },
  axioms: Object.keys(axioms).sort(),
  sorry: sorries,
  checkShOk: /check\.sh: OK/.test(check),
  conformance: m ? { passed: +m[1], total: +m[2], atRoundingTies: +m[3] } : null,
  translated: translated,
  linesOfLean: { core: lines('LeanAID/Core'), proofs: lines('LeanAID/Proofs'), spec: lines('LeanAID/Spec'),
    fixed: lines('LeanAID/Fixed') }
};
fs.writeFileSync(path.join(ROOT, 'docs/numbers.json'), JSON.stringify(out, null, 1) + '\n');
console.log(JSON.stringify(out, null, 1));
