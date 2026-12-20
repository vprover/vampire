% Lambda-equations as Sledgehammer's TH0 exports write them: eta-reduced commutativity (mult.commute),
% a definition with the lambda on the left and a nested lambda (two variables). With -hol_fo_definitions
% they become ![A,B]: times @ A @ B = times @ B @ A etc., as in the first-order exports; the refutation then
% needs 5 activations (12 without the option, where the applied forms come only from argument congruence).
thf(a_t, type, a: $tType).
thf(times_t, type, times: a > a > a).
thf(p_t, type, p: a > $o).
thf(q_t, type, q: a > a > $o).
thf(c_t, type, c: a).
thf(d_t, type, d: a).
thf(comm, axiom, times = (^[A: a, B: a]: (times @ B @ A))).
thf(pdef, axiom, (^[X: a]: (?[Y: a]: ((q @ X @ Y) & (p @ Y)))) = p).
thf(qdef, axiom, q = (^[X: a]: ^[Y: a]: (X = Y))).
thf(pc, axiom, p @ (times @ c @ d)).
thf(goal, conjecture, p @ (times @ d @ c)).
