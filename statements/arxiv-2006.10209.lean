import Mathlib

/-!
# Inclusion–exclusion simplification lemma for sparse paving Kazhdan–Lusztig coefficients

Source: https://arxiv.org/abs/2006.10209 (Kyungyong Lee, George D. Nasr, Jamie Radcliffe,
*A Combinatorial Formula for Kazhdan-Lusztig Polynomials of Sparse Paving Matroids*, Lemma 4.1,
label lem:simplification)

> Let $c,i\in \mathbb{N}\cup\{0\}$. For $I\subseteq [c]$, let $x_I$ be a variable. Let $g(k)$ and
> $h(k)$ are functions varying in $k$. Then
> $$-\sum_{J\subseteq [c],\ |J|\geq 2} (-1)^{|J|} x_J\sum_{k=0}^i g(k)
>   =\sum_{\emptyset\subsetneq I\subseteq [c]}\ \sum_{I\subseteq J\subseteq [c],\ |J|\geq 2}
>    (-1)^{|J|-|I|} x_J\sum_{k=0}^i ( g(k)-|I|h(k) ).$$

What is stated: the lemma exactly as in the paper (the technical identity used to show that the
Kazhdan–Lusztig coefficients of a sparse paving matroid depend only on the number of removed
circuit-hyperplanes). The main theorem of the paper (the skew Young tableaux formula) is not
stated here.

Conventions: the ground set `[c]` is `Fin c`; subsets are `Finset (Fin c)`. The variables
`x_I` are arbitrary elements `x I` of an arbitrary commutative ring `R` (this is equivalent to
the identity in the polynomial ring in the variables `x_I`). The functions `g, h` are arbitrary
maps `ℕ → R`. `|J|` is `Finset.card`; since `I ⊆ J`, the natural-number difference
`J.card - I.card` is the true difference. `∑_{k=0}^i` is `∑ k ∈ Finset.range (i + 1)`.
-/

namespace OMA.S_arxiv_2006_10209

theorem main : ∀ {R : Type} [CommRing R] (c i : ℕ) (x : Finset (Fin c) → R) (g h : ℕ → R),
    -(∑ J ∈ (Finset.univ : Finset (Finset (Fin c))).filter (fun J => 2 ≤ J.card),
        (-1 : R) ^ J.card * x J * ∑ k ∈ Finset.range (i + 1), g k) =
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin c))).filter (fun I => I.Nonempty),
        ∑ J ∈ (Finset.univ : Finset (Finset (Fin c))).filter (fun J => I ⊆ J ∧ 2 ≤ J.card),
          (-1 : R) ^ (J.card - I.card) * x J *
            ∑ k ∈ Finset.range (i + 1), (g k - (I.card : R) * h k) := by
  sorry

end OMA.S_arxiv_2006_10209
