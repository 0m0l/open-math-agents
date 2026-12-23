import OMAStatements.S_mo_510737
import Mathlib

open OMA.S_mo_510737 ZMod

lemma mo510737_tr {n : ℕ} [NeZero n] (u : ZMod n → ℂ) (r : ZMod n) :
    transform u r = ∑ j, (ZMod.stdAddChar (j * r) : ℂ) * u j := by
  simp only [transform, ZMod.dft_apply, smul_eq_mul, mul_neg, neg_neg]

lemma mo510737_conv {n : ℕ} [NeZero n] (c a l : ZMod n) (X Y : Matrix (ZMod n) (ZMod n) ℂ) :
    transform (twisted c X Y a) l =
      ∑ i, transform (X i) (c * a + l) * transform (Y (a - i)) l := by
  simp only [mo510737_tr, twisted]
  simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  refine (Fintype.sum_equiv (Equiv.addRight j) _ _ (fun m => ?_)).symm
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [show (m + j) * l = m * l + j * l by ring, AddChar.map_add_eq_mul,
    show j * (c * a + l) = j * (c * a) + j * l by ring, AddChar.map_add_eq_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_510737.main := by
  intro n _
  refine ⟨?_, fun c a l X Y => mo510737_conv c a l X Y, ?_, ?_, ?_⟩
  · intro ω hω
    have hn : n ≠ 0 := NeZero.ne n
    have hζ := Complex.isPrimitiveRoot_exp n hn
    obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one hω
    refine ⟨(k : ZMod n), fun a j => ?_⟩
    have hcast : j * ((k : ZMod n) * a) = ((j.val * (k * a.val) : ℕ) : ZMod n) := by
      push_cast; simp only [ZMod.natCast_zmod_val]
    rw [hcast, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ← hk, ← pow_mul,
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  · rw [Function.bijective_iff_has_inverse]
    refine ⟨fun Y i => (ZMod.dft).symm (fun k => Y (-k) (-k - i)), ?_, ?_⟩
    · intro X
      funext i
      simp only [leftTransform, transform, neg_neg, sub_sub_cancel_left, neg_neg]
      have : (fun k => ZMod.dft (X (-k - (-k - i))) k) = ZMod.dft (X i) := by
        funext k; congr 2; abel
      rw [this, LinearEquiv.symm_apply_apply]
    · intro Y
      funext r s
      simp only [leftTransform, transform, LinearEquiv.apply_symm_apply, neg_neg]
      congr 1
      abel
  · rw [Function.bijective_iff_has_inverse]
    refine ⟨fun Y i => (ZMod.dft).symm (fun k => Y (-k + i) (-k)), ?_, ?_⟩
    · intro X
      funext i
      simp only [rightTransform, transform, neg_neg]
      have : (fun k => ZMod.dft (X (-k + i - -k)) k) = ZMod.dft (X i) := by
        funext k; congr 2; abel
      rw [this, LinearEquiv.symm_apply_apply]
    · intro Y
      funext r s
      simp only [rightTransform, transform, LinearEquiv.apply_symm_apply, neg_neg]
      congr 1
      abel
  · intro X Y
    funext r s
    simp only [rightTransform, Matrix.mul_apply, leftTransform]
    rw [mo510737_conv]
    rw [← (Equiv.subLeft r).sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Equiv.subLeft_apply, sub_sub_cancel, one_mul]
    congr 2
    · ring
    · congr 1; ring
