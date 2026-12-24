import Mathlib

/-!
# Uniform expansion for all bounded-size generating sets of SL₂ over prime fields

Source: https://library.slmath.org/books/Book61/files/10bourg.pdf#page=4
Credit: @SkylerIreland

For a prime `p`, let `G = SL₂(𝔽_p)` be the group of two-by-two matrices over the prime field with
determinant one. For a generating subset `S ⊆ G`, join distinct `x, y ∈ G` by an undirected edge
when `x y⁻¹ ∈ S ∪ S⁻¹`; count each edge only once. Write `∂_S A` for the edges having exactly one
endpoint in `A ⊆ G`.

Is it true that for every integer `k ≥ 2` there is a constant `c_k > 0` such that, for every prime
`p` and every generating set `S` of size `k`, `min_{0 < |A| ≤ |G|/2} |∂_S A| / |A| > c_k`? The
constant must work for all such `S`, including generating sets that vary with `p`.

The relation is symmetric, so an edge with exactly one endpoint in `A` is the same as an ordered
pair `(x, y)` with `x ∈ A`, `y ∉ A` and `x y⁻¹ ∈ S ∪ S⁻¹`; `|∂_S A|` counts these pairs. The minimum
over the finitely many `A` exceeds `c_k` exactly when every ratio does.
-/

namespace OMA.S_uniform_expansion_for_all_bounded_size_generating_sets_of_sl_p_0086

open Matrix

/-- `|∂_S A|`: the edges of the Cayley graph of `S` with exactly one endpoint in `A`. -/
noncomputable def boundary (p : ℕ) (S A : Finset (SpecialLinearGroup (Fin 2) (ZMod p))) : ℕ :=
  Set.ncard {xy : SpecialLinearGroup (Fin 2) (ZMod p) × SpecialLinearGroup (Fin 2) (ZMod p) |
    xy.1 ∈ A ∧ xy.2 ∉ A ∧ xy.1 * xy.2⁻¹ ∈ (S : Set _) ∪ (S : Set _)⁻¹}

theorem main : ∀ k : ℕ, 2 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime →
    ∀ S : Finset (SpecialLinearGroup (Fin 2) (ZMod p)), S.card = k →
      Subgroup.closure (S : Set (SpecialLinearGroup (Fin 2) (ZMod p))) = ⊤ →
        ∀ A : Finset (SpecialLinearGroup (Fin 2) (ZMod p)), 0 < A.card →
          2 * A.card ≤ Nat.card (SpecialLinearGroup (Fin 2) (ZMod p)) →
            c < (boundary p S A : ℝ) / A.card := by
  sorry

end OMA.S_uniform_expansion_for_all_bounded_size_generating_sets_of_sl_p_0086
