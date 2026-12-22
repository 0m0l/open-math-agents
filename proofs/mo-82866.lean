import OMAStatements.S_mo_82866
import Mathlib

namespace OMA.S_mo_82866.Disproof
open OMA.S_mo_82866

/-- The constant form `1` on `ℝ¹` (degree 0). -/
def θ : Finset (Fin 1) → ℝ := fun I => if I = ∅ then 1 else 0
/-- The volume form `e₀` on `ℝ¹` (degree 1). -/
def ω : Finset (Fin 1) → ℝ := fun I => if I = Finset.univ then 1 else 0
def σ : Fin 1 → ℝ := fun _ => 1

lemma append_one (i : Fin (1 + 1)) : Fin.append σ σ i = 1 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]; rfl
  · rw [Fin.append_right]; rfl

lemma compl0 : ({0} : Finset (Fin (1 + 1)))ᶜ = {1} := by decide
lemma inv10 : invCount ({1} : Finset (Fin (1 + 1))) {0} = 1 := by decide
lemma left1 : leftPart (m := 1) (n := 1) ({1} : Finset (Fin (1 + 1))) = ∅ := by decide
lemma right1 : rightPart (m := 1) (n := 1) ({1} : Finset (Fin (1 + 1))) = Finset.univ := by decide
lemma left0 : leftPart (m := 1) (n := 1) ({0} : Finset (Fin (1 + 1))) = Finset.univ := by decide
lemma right0 : rightPart (m := 1) (n := 1) ({0} : Finset (Fin (1 + 1))) = ∅ := by decide
lemma complU : (Finset.univ : Finset (Fin 1))ᶜ = ∅ := by decide
lemma complE : (∅ : Finset (Fin 1))ᶜ = Finset.univ := by decide
lemma invE : invCount (∅ : Finset (Fin 1)) Finset.univ = 0 := by decide
lemma invU : invCount (Finset.univ : Finset (Fin 1)) ∅ = 0 := by decide

end OMA.S_mo_82866.Disproof

open OMA.S_mo_82866 OMA.S_mo_82866.Disproof in
/-- For `m = n = 1`, `θ = 1`, `ω = e₀`: at `K = {0}` the left side is `-1` (one inversion)
while the right side is `1`. The product formula needs the sign `(-1) ^ (q * (m - p))`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82866.main) := by
  intro h
  have hsig : IsSignature σ := fun _ => Or.inl rfl
  have hθ : IsHomogeneous 0 θ := by
    intro I hI
    have : I ≠ ∅ := by rintro rfl; exact hI rfl
    simp [θ, this]
  have hω : IsHomogeneous 1 ω := by
    intro I hI
    have : I ≠ Finset.univ := by rintro rfl; exact hI rfl
    simp only [ω, this, if_false]
  have e := congrFun (h 1 1 0 1 σ σ θ ω hsig hsig hθ hω) {0}
  simp only [hodgeStar, prodWedge, compl0, inv10, left1, right1, left0, right0, complU, complE,
    invE, invU, append_one, σ, θ, ω, Finset.prod_const_one, if_true] at e
  norm_num at e
