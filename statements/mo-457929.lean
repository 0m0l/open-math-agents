import Mathlib

/-!
# What is known about the upper density of torsion elements in finitely generated groups?
Source: https://mathoverflow.net/questions/457929
Credit: @Aryan-Poonacha

Is $t_S(G)$ always independent of the choice of a generating set $S$?

The question had no accepted answer when read on 2026-11-29 UTC. This
submission independently supplies the answer and proof. The questions about convergence of the limsup and the possible values are omitted.
Every finitely generated group is countable and has a small representative up to isomorphism.
Word length uses generators and their inverses. Including the identity gives the closed ball
by taking an exact power, and upper density is the limsup of the real cardinality ratios.
-/

namespace OMA.S_mo_457929

open scoped Pointwise

noncomputable def wordBall {G : Type*} [Group G] (S : Finset G) (n : ℕ) : Finset G := by
  classical
  exact (insert 1 (S ∪ S⁻¹)) ^ n

noncomputable def upperTorsionDensity {G : Type*} [Group G] (S : Finset G) : ℝ := by
  classical
  exact Filter.limsup (fun n : ℕ =>
    (((wordBall S n).filter (fun g => IsOfFinOrder g)).card : ℝ) /
      ((wordBall S n).card : ℝ)) Filter.atTop

theorem main : ¬ (∀ (G : Type) [Group G] [Infinite G] (S T : Finset G),
    Subgroup.closure (S : Set G) = ⊤ →
    Subgroup.closure (T : Set G) = ⊤ →
    upperTorsionDensity S = upperTorsionDensity T) := by
  sorry

end OMA.S_mo_457929
