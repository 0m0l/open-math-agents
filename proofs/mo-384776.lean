import OMAStatements.S_mo_384776
import Mathlib

namespace OMA.MO384776Aux
open OMA.S_mo_384776
open scoped TensorProduct

def FM : ℕ → Submodule ℤ ℚ := fun k =>
  if k = 0 then ⊤ else if k = 1 then Submodule.span ℤ {(1 : ℚ)} else ⊥

def FN : ℕ → Submodule ℤ (ZMod 2) := fun k => if k = 0 then ⊤ else ⊥

theorem FM_anti : Antitone FM := by
  intro a b hab
  unfold FM
  split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega

theorem FN_anti : Antitone FN := by
  intro a b hab
  unfold FN
  split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega

theorem tensor_subsingleton : Subsingleton (ℚ ⊗[ℤ] ZMod 2) := by
  constructor
  have h : ∀ z : ℚ ⊗[ℤ] ZMod 2, z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul q x =>
      have hq : q = (2 : ℤ) • (q / 2) := by rw [zsmul_eq_mul]; push_cast; ring
      rw [hq, TensorProduct.smul_tmul]
      have hx : (2 : ℤ) • x = 0 := by
        rw [zsmul_eq_mul]; push_cast
        rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]
      rw [hx, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  intro a b; rw [h a, h b]


theorem FM1 : FM 1 = Submodule.span ℤ {(1 : ℚ)} := rfl

noncomputable def fM : grPiece FM 1 →ₗ[ℤ] ZMod 2 :=
  Submodule.liftQ _
    ((Int.castAddHom (ZMod 2)).toIntLinearMap ∘ₗ
      ((LinearEquiv.toSpanNonzeroSingleton ℤ ℚ 1 one_ne_zero).symm.toLinearMap ∘ₗ
        (LinearEquiv.ofEq _ _ FM1).toLinearMap))
    (by
      intro x hx
      have : (x : ℚ) ∈ FM 2 := hx
      have h2 : FM 2 = ⊥ := rfl
      rw [h2, Submodule.mem_bot] at this
      have hx0 : x = 0 := Subtype.ext this
      rw [hx0]; exact Submodule.zero_mem _)

noncomputable def gN : grPiece FN 0 →ₗ[ℤ] ZMod 2 :=
  Submodule.liftQ _ (FN 0).subtype
    (by
      intro x hx
      have : (x : ZMod 2) ∈ FN 1 := hx
      have h2 : FN 1 = ⊥ := rfl
      rw [h2, Submodule.mem_bot] at this
      exact this)


def eM : grPiece FM 1 := Submodule.Quotient.mk ⟨1, Submodule.subset_span rfl⟩
def eN : grPiece FN 0 := Submodule.Quotient.mk ⟨1, Submodule.mem_top⟩

theorem bil_val : TensorProduct.lift ((LinearMap.mul ℤ (ZMod 2)).compl₁₂ fM gN) (eM ⊗ₜ eN) = 1 := by
  rw [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
  have h1 : fM eM = 1 := by
    unfold fM eM
    rw [Submodule.liftQ_apply]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
    have : (LinearEquiv.toSpanNonzeroSingleton ℤ ℚ 1 one_ne_zero).symm
        ((LinearEquiv.ofEq _ _ FM1) ⟨1, Submodule.subset_span rfl⟩) = 1 := by
      rw [LinearEquiv.symm_apply_eq, LinearEquiv.toSpanNonzeroSingleton_one]; rfl
    rw [this]; rfl
  have h2 : gN eN = 1 := rfl
  rw [h1, h2, one_mul]

end OMA.MO384776Aux


open OMA.S_mo_384776 OMA.MO384776Aux TensorProduct in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384776.main) := by
  intro h
  obtain ⟨FT, -, -, hk⟩ := h ℤ ℚ (ZMod 2) FM FN FM_anti FN_anti rfl rfl
  obtain ⟨e⟩ := hk 1
  have := tensor_subsingleton
  have hs : Subsingleton (grPiece FT 1) := by
    unfold grPiece
    infer_instance
  have hz : DirectSum.of (fun i : Fin 2 => grPiece FM (i : ℕ) ⊗[ℤ] grPiece FN (1 - (i : ℕ)))
      (1 : Fin 2) (eM ⊗ₜ eN) = 0 := by
    have := congrArg e (Subsingleton.elim (e.symm (DirectSum.of _ (1 : Fin 2) (eM ⊗ₜ eN))) 0)
    rw [LinearEquiv.apply_symm_apply, map_zero] at this
    exact this
  have ht : (eM ⊗ₜ eN : grPiece FM 1 ⊗[ℤ] grPiece FN 0) = 0 := by
    have := DirectSum.of_injective (β := fun i : Fin 2 => grPiece FM (i : ℕ) ⊗[ℤ] grPiece FN (1 - (i : ℕ))) (1 : Fin 2)
    apply this
    rw [hz, map_zero]
  have := bil_val
  rw [ht, map_zero] at this
  exact zero_ne_one this

