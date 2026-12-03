% Superposition into a lambda body (-superposition_into_lambdas). The demodulator p @ c = d is derived only
% after the clause f @ (^[X]: g @ X @ (p @ c)) has been created, and backward demodulation is off by default,
% so without the option the closed subterm p @ c inside the lambda is never rewritten (-uwa off removes the
% extensionality route); with it, superposition rewrites it and the goal is refuted.
thf(nat_t, type, nat: $tType).
thf(c_t, type, c: nat).
thf(d_t, type, d: nat).
thf(p_t, type, p: nat > nat).
thf(q_t, type, q: $o).
thf(g_t, type, g: nat > nat > nat).
thf(f_t, type, f: (nat > nat) > $o).
thf(h_t, type, h: nat > $o).
thf(ax1, axiom, f @ (^[X: nat]: (g @ X @ (p @ c)))).
thf(ax1b, axiom, h @ (g @ c @ (p @ c))).
thf(ax2, axiom, q | ((p @ c) = d)).
thf(ax3, axiom, ~ q).
thf(goal, conjecture, (f @ (^[X: nat]: (g @ X @ d))) & (h @ (g @ c @ d))).
