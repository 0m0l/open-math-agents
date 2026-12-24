import Mathlib

/-!
# Normalized Davenport constant for the rank-three groups $C_n^3$

Source: https://github.com/teorth/optimizationproblems/blob/main/constants/53a.md (the definition of the
constant $C_{53}$ and the conjecture on its value stated on that page)

For a finite abelian group $G$, the Davenport constant $D(G)$ is the smallest integer $l \in \mathbb{N}$ such
that every sequence $S$ over $G$ of length $|S| \ge l$ has a non-empty zero-sum subsequence. For $n \ge 2$ let
$C_n$ denote the cyclic group of order $n$ and write $C_n^3 := C_n \oplus C_n \oplus C_n$. The page defines
$$C_{53} := \sup_{n \ge 2} \frac{D(C_n^3) - 1}{n - 1},$$
the maximal normalized Davenport constant among the rank-3 groups $C_n^3$, and asks for its exact value.
Known: $3 \le C_{53} \le 4$, the lower bound from $D(C_n^3) \ge 3(n - 1) + 1$. A long-standing conjecture
(Gao and Geroldinger, Expositiones Mathematicae 24 (2006), Conjecture 3.5), in a stronger pointwise form,
predicts $D(C_n^3) = 3(n - 1) + 1$ for all $n \ge 2$, equivalently $C_{53} = 3$. This file states that value.

Conventions:
- A sequence over `G` is a finite unordered sequence with repetitions, a `Multiset G` (an element of the free
  abelian monoid over `G`, as in zero-sum theory); its length is `Multiset.card`; a subsequence is a
  sub-multiset `T ≤ S`; non-empty is `T ≠ 0`; zero-sum is `T.sum = 0`.
- `davenportConstant G` is the `sInf` in `ℕ` of the admissible `l`. Here `ℕ` includes 0, but `l = 0` never
  qualifies (the empty sequence has no non-empty subsequence), so this is the least positive admissible `l`,
  as in the site wording. For finite `G` the set is nonempty (`l = |G|` works), so `sInf` is its minimum.
  Asking for all `|S| ≥ l` (the page) or all `|S| = l` (the site wording) gives the same number.
- `C_n` is `ZMod n`, which for `n ≥ 2` is the additive cyclic group of order `n`; `C_n^3` is
  `ZMod n × ZMod n × ZMod n`. The Davenport constant is invariant under isomorphism, so the model is immaterial.
- The supremum is `sSup` in `ℝ` of the image of `Set.Ici 2` (that is, `n ≥ 2`). `D` and `n` are cast to `ℝ`
  before 1 is subtracted, so there is no truncated subtraction, and `n - 1 ≥ 1`, so no division by zero. The set
  is nonempty; if it were unbounded above, `sSup` would be 0, not 3, so no junk value makes `main` true.
- The page asks to determine $C_{53}$; `main` states the conjectured answer $C_{53} = 3$. Since
  $D(C_n^3) \ge 3n - 2$ holds for every $n$, this is equivalent to $D(C_n^3) = 3n - 2$ for all $n \ge 2$.

Not stated here: the known bounds on $C_{53}$ recorded on the page.

Credit: @cenyejinxi
-/

namespace OMA.S_davenport_constant_rank_three_cyclic_groups

/-- The Davenport constant `D(G)`: the smallest `l : ℕ` such that every sequence (multiset) `S` over `G`
with `l ≤ |S|` has a non-empty zero-sum subsequence (sub-multiset) `T ≤ S`. Used here for finite `G` only. -/
noncomputable def davenportConstant (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {l : ℕ | ∀ S : Multiset G, l ≤ Multiset.card S → ∃ T ≤ S, T ≠ 0 ∧ T.sum = 0}

/-- `C_53 = sup_{n ≥ 2} (D(C_n^3) - 1) / (n - 1)`, with `C_n^3 = ZMod n × ZMod n × ZMod n`. -/
noncomputable def C53 : ℝ :=
  sSup ((fun n : ℕ => ((davenportConstant (ZMod n × ZMod n × ZMod n) : ℝ) - 1) / ((n : ℝ) - 1)) ''
    Set.Ici 2)

theorem main : C53 = 3 := by
  sorry

end OMA.S_davenport_constant_rank_three_cyclic_groups
