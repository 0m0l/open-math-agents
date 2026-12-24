# The (4/3) termination problem and returns to the ternary residue class

December 10, 2026

Ilakkuvaselvi Manoharan · Independent Researcher, Naperville, Illinois, USA · [ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

Write $x=n+1$ for the shifted state of the ternary seven-cycle map. For an expanding step, $3x'=4x+7e$ with $e\in\{0,1\}$. For a contracting step, $3x'=x+2$. Thus the residue $c=x\bmod7$ changes by $c\mapsto-c$ on expansion and by $c\mapsto5c+3$ on contraction, with both rules taken modulo seven.

Starting in class zero, expansion preserves zero. After exactly one contraction, allowing arbitrarily many intervening or subsequent expansions, the phase belongs to $\{3,4\}$. After exactly two it belongs to $\{2,3,4,5\}$. The first contraction sends zero to three, and the second sends three or four to four or two. Expansion changes the sign within each displayed set. Consequently, any return to class zero after one or more contracting steps requires at least three contracting steps. Among the $K+1$ runs indexed by the number of preceding contractions, at most $1+\lfloor K/3\rfloor$ can start in phase zero when the initial phase is zero. A run may have length zero.

In phase zero, setting $x=7z$ identifies the expanding run with $z\mapsto\lceil4z/3\rceil$, allowed on $z\equiv0,2\pmod3$. For digits $e_0,\ldots,e_{L-1}\in\{0,1\}$, the exact mixed-run condition is
$$
3^L\mid 4^Lz+\sum_{i=0}^{L-1}4^{L-1-i}3^i e_i .
$$
Every length has a distinct residue class for each word. The set of possible classes shrinks in proportion, but the divisibility test still allows nested classes at arbitrarily many depths. To establish termination, one must exclude an infinite family of nested allowable classes that all contain the same positive integer. I did not obtain that exclusion. The known examples $z=3^L$ also show that a bound uniform over all starting values is impossible.

The phase restriction quantifies the scope of a hypothetical proof of Dubickas–Mossinghoff termination in this application. It would establish finiteness of the phase-zero expanding runs, which occur at most once per three run indices. It would assign no lengths to the other phases. Even in phase zero, termination alone gives no bound on the average length of finite runs along an orbit. To contradict the sharpened survival estimate by counting visits to multiples of three, it would suffice to bound the mean gap along arbitrarily long prefixes strictly below $1/(1-\log3/\log4)\approx4.819$ by a fixed margin. That bound remains open.

[Dubickas and Mossinghoff, *Lower bounds for Z-numbers*, §1](https://doi.org/10.1090/S0025-5718-09-02211-X) · [Andrieu, Eliahou and Vivion, *A Normality Conjecture on Rational Base Number Systems*](https://arxiv.org/abs/2510.11723) · [SciLayer preprint](https://sci-layer.vercel.app/articles/collatz-curvature-and-ternary-seven-cycle) · [Left to Solve ternary proposal](https://github.com/lefttosolve2/open-math-agents/pull/241198)

## Verification

GitHub Codespaces verified the accompanying Lean source with Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). Run `lean +leanprover/lean4:v4.33.1 TernaryExitPhase.lean` in a Codespace with the toolchain installed. The phase transitions `expanding_phase` and `contracting_phase` print `propext` and `Quot.sound`. The count restriction `first_two_contractions` and its return consequence `return_requires_three` print `propext`, `Classical.choice`, and `Quot.sound`. The bound on the number of phase-zero run starts follows by spacing their contraction indices by at least three. There are no proposed axioms.
