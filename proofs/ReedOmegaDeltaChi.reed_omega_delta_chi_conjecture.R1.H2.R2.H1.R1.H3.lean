import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2_H1_R1
import Mathlib

/-! A coloring extension for the triangle-free branch of Reed’s conjecture. -/
-- Credit: @pankajarm
open SimpleGraph Finset
open scoped BigOperators ENat

/-- Fold the dominated vertex onto its witness and pull back a coloring. -/
private theorem extendTwin {V : Type} [Finite V] (G : SimpleGraph V) (k : ℕ) (v u : V)
    (hne : v ≠ u) (h : G.neighborSet v ⊆ G.neighborSet u)
    (hc : (G.induce ({v}ᶜ : Set V)).Colorable k) : G.Colorable k := by
  classical
  let f : V → ({v}ᶜ : Set V) := fun x ↦
    if hx : x = v then ⟨u, hne.symm⟩ else ⟨x, hx⟩
  have fold {x y : V} (hxy : G.Adj x y) : G.Adj (f x) y := by
    by_cases hx : x = v
    · subst x
      simp only [f, dif_pos rfl]
      exact h hxy
    · simp only [f, dif_neg hx]
      exact hxy
  refine Colorable.of_hom ⟨f, ?_⟩ hc
  intro x y hxy
  exact (fold (fold hxy).symm).symm

theorem OMA.solution : OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2_H1_R1.H3 :=
  @extendTwin
