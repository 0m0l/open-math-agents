import OMAStatements.S_mo_486469
import Mathlib

-- Problem: mo-486469
-- Upstream: https://mathoverflow.net/questions/486469
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_486469.main := by
  have shift (J : OMA.S_mo_486469.RankinSelbergJPSS) {n m : Nat} (s : J.Complex)
      (π : J.Rep n) (σ : J.Rep m) (χ : J.Char) (ψ : J.AddChar) :
      J.gamma s (J.twist π χ) σ ψ = J.gamma s π (J.twist σ χ) ψ := by
    obtain ⟨U, V, h⟩ := J.exists_nonzero_zeta s (J.twist π χ) σ
    obtain ⟨W, rfl⟩ := J.twistWhit_surj χ U
    apply J.mul_right_cancel _ _ _ h
    rw [← J.func_eq, J.dualZeta_twist_shift, J.zeta_twist_shift, J.func_eq _ _ _ ψ]
  refine ⟨fun J {_ _} => shift J, ?_, ?_⟩
  · intro L n m s π σ χ ψ
    have move (a b c : L.WDRep) :
        L.WDIso (L.tensor (L.tensor a c) b) (L.tensor a (L.tensor b c)) :=
      L.iso_trans (L.tensor_assoc a c b)
        (L.tensor_congr (L.iso_refl a) (L.tensor_comm c b))
    have ht := L.iso_trans (L.tensor_congr (L.llc_twist π χ) (L.iso_refl (L.llc σ)))
      (L.iso_trans (move _ _ _) (L.tensor_congr (L.iso_refl _) (L.iso_symm (L.llc_twist σ χ))))
    have hd := L.iso_trans (L.tensor_congr (L.llc_dual_twist π χ) (L.llc_dual σ))
      (L.iso_trans (move _ _ _) (L.iso_symm (L.tensor_congr (L.llc_dual π) (L.llc_dual_twist σ χ))))
    simp only [L.gamma_def, L.L_eq, L.eps_eq, L.L_wd_iso s ht,
      L.eps_wd_iso s ψ ht, L.L_wd_iso (L.oneMinus s) hd, and_self]
  · intro J n m s π σ χ₁ χ₂ ψ
    constructor
    · rw [← shift J s (J.twist π χ₁) σ χ₂ ψ, J.twist_mul]
    · rw [← shift J s (J.twist π χ₁) σ (J.charInv χ₁) ψ, J.twist_mul,
        J.charMul_inv_right, J.twist_one]
