import OMAStatements.S_mo_284846
import Mathlib

/-!
Part 1: the sets {g | f ^ m * g = 0} become, through `op`, an increasing chain of left ideals
of the opposite ring, which stabilises because that ring is Noetherian.
Part 2: the right annihilator of f ^ m is the kernel of the m-th power of the real linear map
of left multiplication by f on a space of dimension |G|, and kernels of powers of an
endomorphism are constant from the dimension on.
-/

theorem OMA.solution : type_of% @OMA.S_mo_284846.main := by
  intro G _ f
  refine ⟨fun hN => ?_, fun m hm => ?_⟩
  · let I : ℕ → Submodule (MonoidAlgebra ℝ G)ᵐᵒᵖ (MonoidAlgebra ℝ G)ᵐᵒᵖ := fun m =>
      { carrier := {x | f ^ m * x.unop = 0}
        add_mem' := fun {a b} (ha : f ^ m * a.unop = 0) (hb : f ^ m * b.unop = 0) =>
          show f ^ m * (a + b).unop = 0 by rw [MulOpposite.unop_add, mul_add, ha, hb, add_zero]
        zero_mem' := show f ^ m * (0 : (MonoidAlgebra ℝ G)ᵐᵒᵖ).unop = 0 by
          rw [MulOpposite.unop_zero, mul_zero]
        smul_mem' := fun c x (hx : f ^ m * x.unop = 0) =>
          show f ^ m * (c • x).unop = 0 by
            rw [smul_eq_mul, MulOpposite.unop_mul, ← mul_assoc, hx, zero_mul] }
    have hmono : Monotone I := by
      intro m k hmk x (hx : f ^ m * x.unop = 0)
      show f ^ k * x.unop = 0
      rw [← pow_sub_mul_pow f hmk, mul_assoc, hx, mul_zero]
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 hN ⟨I, hmono⟩
    refine ⟨n, fun m hm => ?_⟩
    ext g
    exact (SetLike.ext_iff.1 (hn m hm) (MulOpposite.op g)).symm
  · have hfr : Module.finrank ℝ (MonoidAlgebra ℝ G) = Fintype.card G :=
      Module.finrank_eq_card_basis (MonoidAlgebra.basis G ℝ)
    have hk := Module.End.ker_pow_eq_ker_pow_finrank_of_le
      (f := LinearMap.mulLeft ℝ f) (hfr.symm ▸ hm : Module.finrank ℝ (MonoidAlgebra ℝ G) ≤ m)
    rw [hfr, LinearMap.pow_mulLeft, LinearMap.pow_mulLeft] at hk
    ext g
    have hg := SetLike.ext_iff.1 hk g
    rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.mulLeft_apply,
      LinearMap.mulLeft_apply] at hg
    exact hg
