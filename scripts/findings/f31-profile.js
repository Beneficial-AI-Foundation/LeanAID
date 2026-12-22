'use strict';
// F-31, how likely it is: does oref0's own profile builder (bin/oref0-get-profile.js, which
// calls lib/profile) ever write a profile without `dia`? Runs the command on pump
// settings with different values of `insulin_action_curve` and prints what it writes.
// Exit 0 if no run writes a profile whose dia is missing or null, 1 otherwise. A setting given
// as a string ("5") is copied as a string; `aid-lean --safe` refuses that type (DESIGN D4).
var cp = require('child_process'), fs = require('fs'), os = require('os'), path = require('path');
var ROOT = path.resolve(__dirname, '..', '..');
var dir = fs.mkdtempSync(path.join(os.tmpdir(), 'leanaid-f31-'));
function save(n, v) { fs.writeFileSync(path.join(dir, n), JSON.stringify(v)); }
save('targets.json', { units: 'mg/dL', user_preferred_units: 'mg/dL',
  targets: [{ offset: 0, high: 120, start: '00:00:00', low: 100 }] });
save('isf.json', { units: 'mg/dL', user_preferred_units: 'mg/dL',
  sensitivities: [{ offset: 0, sensitivity: 50, start: '00:00:00', x: 0 }] });
save('basals.json', [{ minutes: 0, rate: 0.9, start: '00:00:00', i: 0 }]);
save('prefs.json', { max_iob: 3 });
save('carbs.json', { units: 'grams', schedule: [{ offset: 0, ratio: 10, start: '00:00:00', x: 0, r: 0 }] });
var cases = [['5', 5], ['missing', undefined], ['null', null], ['0', 0], ['1', 1], ['"abc"', 'abc'], ['"5"', '5']];
var bad = 0;
cases.forEach(function (c) {
  var s = { maxBasal: 3.5 };
  if (c[1] !== undefined) s.insulin_action_curve = c[1];
  save('settings.json', s);
  var r = cp.spawnSync(process.execPath, [path.join(ROOT, 'vendor/oref0/bin/oref0-get-profile.js'),
    'settings.json', 'targets.json', 'isf.json', 'basals.json', 'prefs.json', 'carbs.json'], { cwd: dir, encoding: 'utf8' });
  var out; try { out = JSON.parse(r.stdout); } catch (e) { out = null; }
  var isProfile = out !== null && typeof out === 'object';
  var ok = !isProfile || (out.dia !== undefined && out.dia !== null);
  if (!ok) bad++;
  console.log('insulin_action_curve ' + c[0] + ': ' + (isProfile ? 'profile with dia ' + JSON.stringify(out.dia)
    : 'no profile (output ' + JSON.stringify(r.stdout.trim().slice(0, 60)) + ', exit ' + r.status + ')'));
});
fs.rmSync(dir, { recursive: true, force: true });
console.log(bad ? 'f31-profile: ' + bad + ' profile(s) without dia' : 'f31-profile: no profile without dia');
process.exit(bad ? 1 : 0);
