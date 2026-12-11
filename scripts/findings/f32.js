'use strict';
// The basal schedule is in local time: run in UTC so the schedule change is at 06:00Z.
process.env.TZ = 'UTC';
// F-32: a pump suspension that is still going on does not cut a temp's later pieces.
// suspend_zeros_iob on, bilinear DIA 3 h, schedule 0.8 U/h, 1 U/h from 06:00 (UTC).
// A 3 U/h temp starts at 05:45 for 30 minutes, the pump is suspended at 05:50 and not
// resumed; clock 06:15. oref0 splits the temp at 06:00 (schedule change). The overlap loop
// (lib/iob/history.js lines 120-150) cuts the 05:45 piece at 05:50, but the suspend has no
// duration, so its end is NaN and the 06:00-06:15 piece is kept: 15 minutes at 3 U/h are
// counted although the pump delivered nothing. With the temp ending at 05:50, or with one
// schedule entry, oref0 counts no insulin from the temp after 05:50.
// PRESENT: IOB with the 30-minute temp is above IOB with a temp that ends at the suspend.
var c = require('./common');
var lib = c.libDir();
var iob = c.load(lib, 'iob');
function run(dur, schedule) {
  var p = {dia: 3, curve: 'bilinear', current_basal: 0.8, max_daily_basal: 1, suspend_zeros_iob: true,
           basalprofile: schedule};
  var hist = [
    {_type: 'PumpSuspend', timestamp: '2026-11-18T05:50:00.000Z'},
    {_type: 'TempBasalDuration', 'duration (min)': dur, timestamp: '2026-11-18T05:45:00.000Z'},
    {_type: 'TempBasal', temp: 'absolute', rate: 3, timestamp: '2026-11-18T05:45:00.000Z'}];
  return c.quiet(function () {
    return iob({history: hist, profile: p, clock: '2026-11-18T06:15:00.000Z'}, false)[0].iob;
  });
}
var two = [{i: 0, start: '00:00:00', minutes: 0, rate: 0.8}, {i: 1, start: '06:00:00', minutes: 360, rate: 1}];
var one = [{i: 0, start: '00:00:00', minutes: 0, rate: 0.8}];
var a = run(30, two), b = run(5, two), a1 = run(30, one), b1 = run(5, one);
c.verdict('F-32', a > b && a1 === b1 ? 'PRESENT' : 'ABSENT',
  'schedule change at 06:00: IOB ' + a + ' (temp 30 min) vs ' + b + ' (temp ends at suspend); ' +
  'one schedule entry: ' + a1 + ' vs ' + b1);
