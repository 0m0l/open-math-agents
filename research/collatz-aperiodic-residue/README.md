# Exact finite exclusions for aperiodic Collatz parity strings

Ilakkuvaselvi Manoharan  
Independent Researcher, Naperville, Illinois, USA  
[ORCID 0009-0008-8073-5416](https://orcid.org/0009-0008-8073-5416)

December 10, 2026

Let \(T\) be the shortcut Collatz map. For a fixed infinite parity word and depth \(k\), let \(S_k\) consist of positive integers \(n>1\) realizing its first \(k\) parities and satisfying \(T^j(n)\ge n\) for \(0\le j\le k\). With \(\min\varnothing=+\infty\), the minima are nondecreasing. A bounded sequence of minima must stabilize at a single positive start in every \(S_k\). If the word is aperiodic here in the sense of *not eventually periodic*, such a start has a divergent orbit: a repeated state would force eventual periodicity, and a sequence of distinct positive integers tends to infinity. Conversely, the forward orbit of any divergent positive integer has a least value; the tail starting there supplies a bounded sequence of minima for an aperiodic word. Thus proving divergence of these minima for every such word is equivalent to excluding divergent positive Collatz orbits. For mixed words with eventual periodicity, nontrivial positive cycles are an additional case.

## Finite exclusion from repeated factors

Suppose a prefix has identical length-\(L\) factors beginning at \(i<j\), with \(j+L\le k\). A realizing start \(n\) has states \(x_i=T^i(n)\), \(x_j=T^j(n)\) with \(2^L\mid x_j-x_i\) by the classical parity-class identity. If \(|x_j-x_i|<2^L\), then \(x_i=x_j\), forcing a periodic tail. The entire interval of starts for which this affine inequality holds is therefore excluded from any aperiodic extension. This uses a single finite prefix and applies even if its least representative satisfies every no-descent test through depth \(k\).

Specifically write \(2^t x_t=3^{o_t}n+C_t\) for each prefix position. Each repeated factor then excludes the integer starts satisfying

\[
-2^{j+L}<
 (3^{o_j}-2^{j-i}3^{o_i})n+C_j-2^{j-i}C_i
<2^{j+L}.
\]

For a fixed word, the no-descent conditions are also affine inequalities. Intersect their interval with the prefix residue class, then remove the excluded intervals above. For any proposed upper bound \(N\), if no starts remain through \(N\), the minimum for every aperiodic extension exceeds \(N\). Conversely, these finite exclusions describe precisely the realizers with no state collision *detected by these repeated factors*. A state collision near the right edge of the known prefix can also be detected by comparing affine states directly, without waiting for a complete repeated factor.

## Consequence and remaining step

On a positive orbit \(x_t+1\le(3/2)^t(n+1)\). For odd states this follows by equality in the single-step bound, and for even states by inequality. If \((3/2)^J(n+1)\le2^L\), then the states at the first \(J+1\) starting positions are positive and below \(2^L\). Their length-\(L\) factors must be pairwise distinct on an aperiodic orbit. For fixed \(n\), this recovers the classical lower complexity slope \(\log 2/\log(3/2)\). The affine exclusion above can exploit the actual two prefix maps instead of this worst-case bound.

An aperiodic word can have high factor complexity. This argument leaves open whether every aperiodic no-descent word eventually has a prefix excluding each proposed cap \(N\).

Prior work: [Terras, stopping times and parity classes](https://doi.org/10.4064/aa-30-3-241-252) and [Dubickas, factor complexity in integer orbits](https://doi.org/10.1017/S0017089508004655). The finite interval formulation is a consequence of the classical affine and residue identities. No novelty claim is made.

Lean 4.33.1 in GitHub Codespaces checked the integer separation lemma. Run `lake env lean /path/to/CollatzAperiodicResidue.lean` from a Lean 4.33.1 mathlib project. The printed axioms for `states_eq_of_close_congruent` are `propext`, `Classical.choice`, and `Quot.sound`. The parity-class reduction, affine exclusion intervals, and equivalence with absence of divergent orbits are paper proofs.
