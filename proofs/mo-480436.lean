import OMAStatements.S_mo_480436
import Mathlib

namespace MO480436Aux

open OMA.S_mo_480436

def Lrot : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![-(v 1), v 0]
  invFun v := ![v 1, -(v 0)]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

noncomputable def L : (Fin 2 → ℝ) ≃L[ℝ] (Fin 2 → ℝ) := Lrot.toContinuousLinearEquiv

theorem L_apply (v : Fin 2 → ℝ) : L v = ![-(v 1), v 0] := rfl

theorem J2_eq (p v : Vec 2) : J2 p v = L v := rfl

theorem LL (v : Fin 2 → ℝ) : L (L v) = -v := by
  ext i; fin_cases i <;> simp [L_apply]

theorem fderiv_L (X : Vec 2 → Vec 2) (p : Vec 2) (w : Vec 2) :
    fderiv ℝ (fun q => J2 q (X q)) p w = L (fderiv ℝ X p w) := by
  have : (fun q => J2 q (X q)) = L ∘ X := rfl
  rw [this, L.comp_fderiv]
  rfl

theorem fderiv_L' (X : Vec 2 → Vec 2) (p : Vec 2) (w : Vec 2) :
    fderiv ℝ (fun q => L (X q)) p w = L (fderiv ℝ X p w) := fderiv_L X p w

theorem integrable_J2 : Integrable J2 := by
  intro X Y p
  unfold nijenhuis lieBracket
  simp only [J2_eq]
  simp only [fderiv_L', map_sub, LL]
  abel

def e0 : Vec 4 := ![1, 0, 0, 0]
def e2 : Vec 4 := ![0, 0, 1, 0]
def c3 : Vec 4 := ![0, 0, 0, 1]
def f1 : Vec 4 := ![0, 1, 0, 0]

theorem JX_eq : (fun q => J4 q ((fun _ => e2) q)) = fun q => q 0 • e0 + c3 := by
  funext q; ext i; fin_cases i <;> simp [J4, e2, e0, c3]

theorem JY_eq : (fun q => J4 q ((fun _ => e0) q)) = fun _ => f1 := by
  funext q; ext i; fin_cases i <;> simp [J4, e0, f1]

theorem dJX (p : Vec 4) (w : Vec 4) :
    fderiv ℝ (fun q => J4 q ((fun _ => e2) q)) p w = w 0 • e0 := by
  rw [JX_eq]
  have h : HasFDerivAt (fun q : Vec 4 => q 0 • e0 + c3)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).smulRight e0) p :=
    ((hasFDerivAt_apply 0 p).smul_const e0).add_const c3
  rw [h.fderiv]
  rfl

theorem not_integrable_J4 : ¬ Integrable J4 := by
  intro h
  have h0 := congrFun (h (fun _ => e2) (fun _ => e0) 0) 1
  unfold nijenhuis lieBracket at h0
  rw [JY_eq] at h0
  simp only [fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, dJX] at h0
  simp [J4, e0, e2, f1] at h0

end MO480436Aux

open MO480436Aux OMA.S_mo_480436 in
theorem OMA.solution : type_of% @OMA.S_mo_480436.main := by
  refine ⟨?_, not_integrable_J4, ?_, ?_, integrable_J2⟩
  · intro p v
    ext i; fin_cases i <;> simp [J4] <;> ring
  · intro p _ v hv
    obtain ⟨h2, h3⟩ := hv
    constructor <;> simp [J4, h2, h3]
  · intro p hp v hv
    obtain ⟨hp2, hp3⟩ := hp
    obtain ⟨h2, h3⟩ := hv
    ext i; fin_cases i <;> simp [J4, h2, h3]
