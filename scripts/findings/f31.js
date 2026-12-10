'use strict';
// F-31: a profile without `dia` makes insulin on board 0. Test profile, one 5 U bolus given
// 60 minutes before the clock. oref0's iob/total.js takes the duration of insulin action
// from profile.dia; without it the duration is NaN, the window check
// `treatment.date > now - dia * 3600000` is false for every dose, and every sum stays 0.
// PRESENT: IOB > 0 with dia set, and exactly 0 without it.
var c = require('./common');
var lib = c.libDir();
var iob = c.load(lib, 'iob');
var NOW = c.NOW.getTime();
function run(profile) {
  return c.quiet(function () {
    return iob({history: [{_type: 'Bolus', amount: 5, duration: 0,
                           timestamp: new Date(NOW - 3600000).toISOString()}],
                profile: profile, clock: c.NOW.toISOString()}, false)[0].iob;
  });
}
var withDia = c.testProfile(); withDia.dia = 5;
var noDia = c.testProfile(); delete noDia.dia;
var a = run(withDia), b = run(noDia);
c.verdict('F-31', a > 0 && b === 0 ? 'PRESENT' : 'ABSENT',
  '5 U bolus 1 h ago: IOB ' + a + ' with dia 5, ' + b + ' without dia');
