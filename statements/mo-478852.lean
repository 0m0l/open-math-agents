import Mathlib
/-! # Is this family of varieties well known?
https://mathoverflow.net/questions/478852

For (k,n)=(1,3) the incidence locus fails even the necessary local-closedness test on a regular affine-plane slice of the product of projective planes. -/
namespace OMA.S_mo_478852
abbrev V := Fin 3 → ℂ
noncomputable def proj (r : ℕ) : V →ₗ[ℂ] V where
  toFun v i := if i.val < r then v i else 0
  map_add' v w := by ext i; by_cases h : i.val < r <;> simp [h]
  map_smul' c v := by ext i; by_cases h : i.val < r <;> simp [h]
noncomputable def line (v : V) := Submodule.span ℂ ({v} : Set V)
def incidence (P Q R : Submodule ℂ V) : Prop :=
  P.map (proj 1) ≤ Q.map (proj 2) ∧ Q.map (proj 2) ≤ R
noncomputable def slice : Set (ℂ × ℂ) := {p | incidence (line ![p.1,1,0]) (line ![p.2,0,1]) (line ![1,0,0])}
theorem main : ¬ ∃ U F : Set (ℂ × ℂ), IsOpen U ∧ IsClosed F ∧ slice = U ∩ F := by sorry
end OMA.S_mo_478852
