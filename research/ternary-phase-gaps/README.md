# Five-step contraction gaps in every ternary residue class

December 10, 2026

Ilakkuvaselvi Manoharan · Independent Researcher, Naperville, Illinois, USA · [ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

For the ternary seven-cycle map, set $x=n+1$ and record $c=x\bmod7$ at the start of each expanding run. A zero-length run is allowed. Each expanding step sends $c$ to $-c$, and the contraction at the end of the run sends the resulting class to $5c+3$. Thus an even number of preceding expansions induces $E(c)=5c+3$, and an odd number induces $O(c)=2c+3$, modulo seven.

| Number of expanding steps | Cycles on the seven classes of $n+1$ modulo seven |
| --- | --- |
| Even | $0\to3\to4\to2\to6\to5\to0$ and fixed class $1$ |
| Odd | $0\to3\to2\to0$, $1\to5\to6\to1$, and fixed class $4$ |

This recovers the three-contraction obstruction. It also exhibits phase paths outside class zero, including class $1$ when every run has even length. The table captures the parity of the length of an expanding run. To test whether actual positive orbits can stay on a path while exceeding the required gap threshold, use the explicit residue block $22220$.

In shifted coordinates the block is $243y=256x+162$. The equation is equivalent to $x=81u$ and $3y=256u+2$ for an integer $u$. With $x\ge2$, the states before the final contraction are $81u,108u,144u,192u,256u$. The first four shifted states are divisible by three, while the last is $1$ modulo three, as required by $3y=256u+2$. The endpoint satisfies $y>x$. The block therefore realizes four residue-2 steps and one residue-0 step of the original map, with the endpoint and all intermediate states staying above the block start.

For every number $m$ of blocks, every starting class modulo seven, and every lower bound on the seed, there is a positive seed in that class that realizes $m$ copies of the block. To extend a realization of $m$ blocks, adding $7\cdot243^m t$ to the initial shifted state changes the endpoint by $7\cdot256^m t$. The multiplier $7\cdot256^m$ is invertible modulo $243$, so the new endpoint can be made $81$ modulo $243$, which is exactly the condition for one more block. A further shift by a large positive multiple of $7\cdot243^{m+1}$ meets any lower bound without altering the blocks. This is an explicit residue lift within the classical residue-affine framework. Choose the original seed above 15 to avoid the designated cycle throughout.

For $m\ge2$ the $m-1$ completed distances between successive multiples of three all equal five. This rules out a uniform finite-window bound below $4.819$ across all seeds, even if one fixes the initial class modulo seven and requires every observed state to stay above the designated cycle. In class $1$, the entire constructed prefix stays in phase $1$ at run boundaries. The construction may use a different seed for each window length. It leaves the mean-gap bound on a single aperiodic orbit open.

[Previous return lemma](https://github.com/lefttosolve2/open-math-agents/pull/250974) · [Matthews on generalized Collatz mappings](https://matwbn.icm.edu.pl/ksiazki/cm/cm63/cm6327.pdf) · [Ternary map preprint](https://sci-layer.vercel.app/articles/collatz-curvature-and-ternary-seven-cycle) · [Ternary proposal](https://github.com/lefttosolve2/open-math-agents/pull/241198)

## Verification

Run `lean +leanprover/lean4:v4.33.1 TernaryPhaseGaps.lean` in GitHub Codespaces. The source prints the axiom dependencies for the transition table, the block identities and growth, and the arbitrary-repeat construction. No new axioms are proposed.

The Codespaces run used Lean commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. The declarations `phase_cycles` and `append` have no axiom dependencies. The declarations `block_exact`, `block_phase`, `block_growth`, `shift`, `power_inverse`, and `arbitrary_five_step_blocks` depend on `propext` and `Quot.sound`. The declaration `block_itinerary` also depends on `Classical.choice`.
