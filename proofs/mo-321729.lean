import OMAStatements.S_mo_321729
import Mathlib

namespace OMA.S_mo_321729.Aux

open OMA.S_mo_321729

private lemma rot_inj (m : ℕ) (hm : 1 ≤ m) (a b : ZMod m)
    (hc : Real.cos (2 * (a.val : ℝ) * Real.pi / m) = Real.cos (2 * (b.val : ℝ) * Real.pi / m))
    (hs : Real.sin (2 * (a.val : ℝ) * Real.pi / m) = Real.sin (2 * (b.val : ℝ) * Real.pi / m)) :
    a = b := by
  haveI : NeZero m := ⟨by omega⟩
  have hlt_a : a.val < m := ZMod.val_lt a
  have hlt_b : b.val < m := ZMod.val_lt b
  have hmp : (0 : ℝ) < m := by positivity
  have hz : Complex.exp (Complex.I * ((2 * (a.val : ℝ) * Real.pi / m : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * (b.val : ℝ) * Real.pi / m : ℝ) : ℂ)) := by
    rw [mul_comm Complex.I, mul_comm Complex.I, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  rw [Complex.exp_eq_exp_iff_exists_int] at hz
  obtain ⟨k, hk⟩ := hz
  have him : 2 * (a.val : ℝ) * Real.pi / m = 2 * (b.val : ℝ) * Real.pi / m + k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.intCast_re, Complex.intCast_im, zero_mul, one_mul, add_zero,
      zero_add, mul_zero, Complex.ofReal_ofNat, Complex.mul_re, Complex.re_ofNat] at this
    push_cast at this; linarith
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hreal : (a.val : ℝ) = (b.val : ℝ) + (k : ℝ) * (m : ℝ) := by
    have hmul := congrArg (fun t => t * (m : ℝ) / (2 * Real.pi)) him
    field_simp [hmp.ne', hpi] at hmul
    linarith
  have hk0 : k = 0 := by
    have h1 : (-(m : ℝ)) < (k : ℝ) * (m : ℝ) := by
      have : (0 : ℝ) ≤ a.val := Nat.cast_nonneg _
      have : (b.val : ℝ) < m := by exact_mod_cast hlt_b
      linarith
    have h2 : (k : ℝ) * (m : ℝ) < (m : ℝ) := by
      have : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
      have : (a.val : ℝ) < m := by exact_mod_cast hlt_a
      linarith
    have : (-1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1 := ⟨by nlinarith, by nlinarith⟩
    have : (-1 : ℤ) < k ∧ k < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    omega
  rw [hk0] at hreal; simp only [Int.cast_zero, zero_mul, add_zero] at hreal
  have hval : a.val = b.val := by exact_mod_cast hreal
  exact ZMod.val_injective m hval

private lemma bd_part (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (BDElem n) = 4 * n ∧
    (∀ x : BDElem n, inSU2 (bdEmbed n x)) ∧
    Function.Injective (bdEmbed n) ∧
    (∀ x y : BDElem n,
      bdEmbed n (bdMul n x y) = bdEmbed n x * bdEmbed n y ∧
      bdEmbed n (bdInv n x) = star (bdEmbed n x)) ∧
    (∃ cl : BDElem n → Fin (n + 3), Function.Surjective cl ∧
      ∀ x y : BDElem n, bdConj n x y ↔ cl x = cl y) := by
  haveI : NeZero (2 * n) := ⟨by omega⟩
  have h2n_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hcos_mod : ∀ (k : ℕ),
      Real.cos (((k % (2 * n) : ℕ) : ℝ) * Real.pi / n) = Real.cos ((k : ℝ) * Real.pi / n) := by
    intro k
    have hdiv : 2 * n * (k / (2 * n)) + k % (2 * n) = k := Nat.div_add_mod k (2 * n)
    have harg : (k : ℝ) * Real.pi / n =
        ((k % (2 * n) : ℕ) : ℝ) * Real.pi / n + ((k / (2 * n) : ℕ) : ℝ) * (2 * Real.pi) := by
      have hcast : (k : ℝ) = (2 * (n : ℝ)) * ((k / (2 * n) : ℕ) : ℝ) + ((k % (2 * n) : ℕ) : ℝ) := by
        exact_mod_cast hdiv.symm
      rw [hcast]; field_simp [h2n_pos.ne']; try ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
  have hsin_mod : ∀ (k : ℕ),
      Real.sin (((k % (2 * n) : ℕ) : ℝ) * Real.pi / n) = Real.sin ((k : ℝ) * Real.pi / n) := by
    intro k
    have hdiv : 2 * n * (k / (2 * n)) + k % (2 * n) = k := Nat.div_add_mod k (2 * n)
    have harg : (k : ℝ) * Real.pi / n =
        ((k % (2 * n) : ℕ) : ℝ) * Real.pi / n + ((k / (2 * n) : ℕ) : ℝ) * (2 * Real.pi) := by
      have hcast : (k : ℝ) = (2 * (n : ℝ)) * ((k / (2 * n) : ℕ) : ℝ) + ((k % (2 * n) : ℕ) : ℝ) := by
        exact_mod_cast hdiv.symm
      rw [hcast]; field_simp [h2n_pos.ne']; try ring
    rw [harg, Real.sin_add_nat_mul_two_pi]
  have hcos_sub : ∀ (a b : ZMod (2 * n)),
      Real.cos (((a - b).val : ℝ) * Real.pi / n) =
        Real.cos (((a.val : ℝ) - (b.val : ℝ)) * Real.pi / n) := by
    intro a b
    have harg : (((a - b).val : ℝ) * Real.pi / n) =
        (((a.val + (2 * n - b.val) : ℕ) % (2 * n) : ℕ) : ℝ) * Real.pi / n := by
      have hv : (a - b).val = (a.val + (2 * n - b.val)) % (2 * n) := by
        have h1 : a - b = ((a.val + (2 * n - b.val) : ℕ) : ZMod (2 * n)) := by
          push_cast; simp only [ZMod.natCast_zmod_val, ZMod.natCast_self, zero_sub]
          have hbl : b.val ≤ 2 * n := (ZMod.val_lt b).le
          rw [Nat.cast_sub hbl]; simp [ZMod.natCast_zmod_val, sub_eq_add_neg]
        rw [h1, ZMod.val_natCast]
      rw [hv]
    rw [harg, hcos_mod]
    have hbl : b.val ≤ 2 * n := (ZMod.val_lt b).le
    have hcast : ((a.val + (2 * n - b.val) : ℕ) : ℝ) * Real.pi / n =
        ((a.val : ℝ) - (b.val : ℝ)) * Real.pi / n + 2 * Real.pi := by
      rw [Nat.cast_add, Nat.cast_sub hbl]; push_cast; field_simp [h2n_pos.ne']; ring
    rw [hcast, Real.cos_add_two_pi]
  have hsin_sub : ∀ (a b : ZMod (2 * n)),
      Real.sin (((a - b).val : ℝ) * Real.pi / n) =
        Real.sin (((a.val : ℝ) - (b.val : ℝ)) * Real.pi / n) := by
    intro a b
    have hv : (a - b).val = (a.val + (2 * n - b.val)) % (2 * n) := by
      have h1 : a - b = ((a.val + (2 * n - b.val) : ℕ) : ZMod (2 * n)) := by
        have hbl : b.val ≤ 2 * n := (ZMod.val_lt b).le
        rw [Nat.cast_add, Nat.cast_sub hbl, ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; simp [sub_eq_add_neg]
      rw [h1, ZMod.val_natCast]
    rw [hv, hsin_mod]
    have hbl : b.val ≤ 2 * n := (ZMod.val_lt b).le
    have hcast : ((a.val + (2 * n - b.val) : ℕ) : ℝ) * Real.pi / n =
        ((a.val : ℝ) - (b.val : ℝ)) * Real.pi / n + 2 * Real.pi := by
      rw [Nat.cast_add, Nat.cast_sub hbl]; push_cast; field_simp [h2n_pos.ne']; ring
    rw [hcast, Real.sin_add_two_pi]
  have hcos_add : ∀ (a b : ZMod (2 * n)),
      Real.cos (((a + b).val : ℝ) * Real.pi / n) =
        Real.cos (((a.val : ℝ) + (b.val : ℝ)) * Real.pi / n) := by
    intro a b
    rw [ZMod.val_add, hcos_mod]; push_cast; rfl
  have hsin_add : ∀ (a b : ZMod (2 * n)),
      Real.sin (((a + b).val : ℝ) * Real.pi / n) =
        Real.sin (((a.val : ℝ) + (b.val : ℝ)) * Real.pi / n) := by
    intro a b
    rw [ZMod.val_add, hsin_mod]; push_cast; rfl
  have hn_val : ((n : ZMod (2 * n)).val) = n := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; simp [BDElem, Fintype.card_sum, ZMod.card]; ring
  · rintro (k | k) <;> (unfold inSU2 bdEmbed; rw [Quaternion.normSq_def']; simp [← sq, Real.cos_sq_add_sin_sq])
  · rintro (k | k) (l | l) h
    · have h1 := congrArg QuaternionAlgebra.re h
      have h2 := congrArg QuaternionAlgebra.imI h
      simp only [bdEmbed] at h1 h2
      have hk := rot_inj (2 * n) (by omega) k l
        (by rw [show (2 : ℝ) * ↑k.val * Real.pi / ↑(2 * n) = (k.val : ℝ) * Real.pi / n by push_cast; field_simp [h2n_pos.ne'],
                show (2 : ℝ) * ↑l.val * Real.pi / ↑(2 * n) = (l.val : ℝ) * Real.pi / n by push_cast; field_simp [h2n_pos.ne']]; exact h1)
        (by rw [show (2 : ℝ) * ↑k.val * Real.pi / ↑(2 * n) = (k.val : ℝ) * Real.pi / n by push_cast; field_simp [h2n_pos.ne'],
                show (2 : ℝ) * ↑l.val * Real.pi / ↑(2 * n) = (l.val : ℝ) * Real.pi / n by push_cast; field_simp [h2n_pos.ne']]; exact h2)
      exact congrArg Sum.inl hk
    · have h1 := congrArg QuaternionAlgebra.re h
      have h2 := congrArg QuaternionAlgebra.imI h
      simp only [bdEmbed] at h1 h2
      have := Real.cos_sq_add_sin_sq ((k.val : ℝ) * Real.pi / n)
      rw [h1, h2] at this; norm_num at this
    · have h1 := congrArg QuaternionAlgebra.re h
      have h2 := congrArg QuaternionAlgebra.imI h
      simp only [bdEmbed] at h1 h2
      have := Real.cos_sq_add_sin_sq ((l.val : ℝ) * Real.pi / n)
      rw [← h1, ← h2] at this; norm_num at this
    · have h1 := congrArg QuaternionAlgebra.imJ h
      have h2 := congrArg QuaternionAlgebra.imK h
      simp only [bdEmbed] at h1 h2
      have hk := rot_inj (2 * n) (by omega) k l
        (by rw [show (2 : ℝ) * ↑k.val * Real.pi / ↑(2 * n) = (k.val : ℝ) * Real.pi / n by push_cast; field_simp [h2n_pos.ne'],
                show (2 : ℝ) * ↑l.val * Real.pi / ↑(2 * n) = (l.val : ℝ) * Real.pi / n by push_cast; field_simp [h2n_pos.ne']]; exact h1)
        (by rw [show (2 : ℝ) * ↑k.val * Real.pi / ↑(2 * n) = (k.val : ℝ) * Real.pi / n by push_cast; field_simp [h2n_pos.ne'],
                show (2 : ℝ) * ↑l.val * Real.pi / ↑(2 * n) = (l.val : ℝ) * Real.pi / n by push_cast; field_simp [h2n_pos.ne']]; exact h2)
      exact congrArg Sum.inr hk
  · intro x y
    constructor
    · rcases x with k | k <;> rcases y with l | l
      · apply Quaternion.ext
        · rw [Quaternion.re_mul]; simp only [bdMul, bdEmbed, hcos_add, add_mul, add_div, Real.cos_add]; ring
        · rw [Quaternion.imI_mul]; simp only [bdMul, bdEmbed, hsin_add, add_mul, add_div, Real.sin_add]; ring
        · rw [Quaternion.imJ_mul]; simp only [bdMul, bdEmbed]; ring
        · rw [Quaternion.imK_mul]; simp only [bdMul, bdEmbed]; ring
      · apply Quaternion.ext
        · rw [Quaternion.re_mul]; simp only [bdMul, bdEmbed]; ring
        · rw [Quaternion.imI_mul]; simp only [bdMul, bdEmbed]; ring
        · rw [Quaternion.imJ_mul]; simp only [bdMul, bdEmbed, hcos_add, add_mul, add_div, Real.cos_add]; ring
        · rw [Quaternion.imK_mul]; simp only [bdMul, bdEmbed, hsin_add, add_mul, add_div, Real.sin_add]; ring
      · apply Quaternion.ext
        · rw [Quaternion.re_mul]; simp only [bdMul, bdEmbed]; ring
        · rw [Quaternion.imI_mul]; simp only [bdMul, bdEmbed]; ring
        · rw [Quaternion.imJ_mul]; simp only [bdMul, bdEmbed, hcos_sub, sub_mul, sub_div, Real.cos_sub]; ring
        · rw [Quaternion.imK_mul]; simp only [bdMul, bdEmbed, hsin_sub, sub_mul, sub_div, Real.sin_sub]; ring
      · apply Quaternion.ext
        · rw [Quaternion.re_mul]; simp only [bdMul, bdEmbed, hcos_add, hcos_sub, hn_val,
            add_mul, sub_mul, add_div, sub_div, mul_div_cancel_right₀ _ h2n_pos.ne',
            show Real.pi * (n : ℝ) * (n : ℝ)⁻¹ = Real.pi by field_simp [h2n_pos.ne'],
            show (n : ℝ) * Real.pi / (n : ℝ) = Real.pi by field_simp [h2n_pos.ne'],
            Real.cos_add_pi, Real.cos_sub]
          ring
        · rw [Quaternion.imI_mul]; simp only [bdMul, bdEmbed, hsin_add, hsin_sub, hn_val,
            add_mul, sub_mul, add_div, sub_div, mul_div_cancel_right₀ _ h2n_pos.ne',
            show Real.pi * (n : ℝ) * (n : ℝ)⁻¹ = Real.pi by field_simp [h2n_pos.ne'],
            show (n : ℝ) * Real.pi / (n : ℝ) = Real.pi by field_simp [h2n_pos.ne'],
            Real.sin_add_pi, Real.sin_sub]
          ring
        · rw [Quaternion.imJ_mul]; simp only [bdMul, bdEmbed]; ring
        · rw [Quaternion.imK_mul]; simp only [bdMul, bdEmbed]; ring
    · rcases x with k | k
      · apply Quaternion.ext
        · rw [Quaternion.re_star]; simp only [bdInv, bdEmbed]
          rw [show -k = (0 : ZMod (2 * n)) - k by ring, hcos_sub]; simp [neg_div, Real.cos_neg]
        · rw [Quaternion.imI_star]; simp only [bdInv, bdEmbed]
          rw [show -k = (0 : ZMod (2 * n)) - k by ring, hsin_sub]; simp [neg_div, Real.sin_neg]
        · rw [Quaternion.imJ_star]; simp [bdInv, bdEmbed]
        · rw [Quaternion.imK_star]; simp [bdInv, bdEmbed]
      · apply Quaternion.ext
        · rw [Quaternion.re_star]; simp [bdInv, bdEmbed]
        · rw [Quaternion.imI_star]; simp [bdInv, bdEmbed]
        · rw [Quaternion.imJ_star]; simp only [bdInv, bdEmbed, hcos_add, hn_val, add_mul, add_div,
            show (n : ℝ) * Real.pi / (n : ℝ) = Real.pi by field_simp [h2n_pos.ne'], Real.cos_add_pi, neg_neg]
        · rw [Quaternion.imK_star]; simp only [bdInv, bdEmbed, hsin_add, hn_val, add_mul, add_div,
            show (n : ℝ) * Real.pi / (n : ℝ) = Real.pi by field_simp [h2n_pos.ne'], Real.sin_add_pi, neg_neg]
  · let cl : BDElem n → Fin (n + 3) := fun x =>
      match x with
      | Sum.inl k =>
        let m := min k.val (2 * n - k.val)
        if m = 0 then ⟨0, by omega⟩
        else if m = n then ⟨1, by omega⟩
        else ⟨m + 1, by
          have hk : k.val < 2 * n := ZMod.val_lt k
          omega⟩
      | Sum.inr k =>
        if k.val % 2 = 0 then ⟨n + 1, by omega⟩
        else ⟨n + 2, by omega⟩
    refine ⟨cl, ?_, ?_⟩
    · intro c
      by_cases hc0 : c.val = 0
      · exact ⟨Sum.inl 0, by ext; simp [cl, hc0]⟩
      by_cases hc1 : c.val = 1
      · exact ⟨Sum.inl (n : ZMod (2 * n)), by ext; simp only [cl, hn_val, hc1, show 2 * n - n = n by omega, min_self, show n ≠ 0 by omega, ↓reduceIte]⟩
      by_cases hcn : c.val ≤ n
      · refine ⟨Sum.inl ((c.val - 1 : ℕ) : ZMod (2 * n)), ?_⟩
        ext
        have hv : ((c.val - 1 : ℕ) : ZMod (2 * n)).val = c.val - 1 := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        simp only [cl, hv, min_eq_left (by omega : c.val - 1 ≤ 2 * n - (c.val - 1))]
        split_ifs with h0 h1 <;> (dsimp only; omega)
      by_cases hc_e : c.val = n + 1
      · exact ⟨Sum.inr 0, by ext; simp [cl, hc_e]⟩
      · have hc_o : c.val = n + 2 := by omega
        exact ⟨Sum.inr 1, by
          ext; have hv : (1 : ZMod (2 * n)).val = 1 := by
            rw [show (1 : ZMod (2 * n)) = ((1 : ℕ) : ZMod (2 * n)) by simp, ZMod.val_natCast,
              Nat.mod_eq_of_lt (by omega)]
          simp [cl, hv, hc_o]⟩
    · intro x y
      have hconj_inl_inl : ∀ r k : ZMod (2 * n), bdMul n (bdMul n (Sum.inl r) (Sum.inl k)) (bdInv n (Sum.inl r)) = Sum.inl k := by
        intro r k; simp [bdMul, bdInv]
      have hconj_inr_inl : ∀ r k : ZMod (2 * n), bdMul n (bdMul n (Sum.inr r) (Sum.inl k)) (bdInv n (Sum.inr r)) = Sum.inl (-k) := by
        intro r k; simp only [bdMul, bdInv]; congr 1
        ring
      have hconj_inl_inr : ∀ r k : ZMod (2 * n), bdMul n (bdMul n (Sum.inl r) (Sum.inr k)) (bdInv n (Sum.inl r)) = Sum.inr (k + 2 * r) := by
        intro r k; simp only [bdMul, bdInv]; congr 1; ring
      have hconj_inr_inr : ∀ r k : ZMod (2 * n), bdMul n (bdMul n (Sum.inr r) (Sum.inr k)) (bdInv n (Sum.inr r)) = Sum.inr (2 * r - k) := by
        intro r k; simp only [bdMul, bdInv]; congr 1
        have h2n : (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
          rw [← Nat.cast_add, show n + n = 2 * n by omega, ZMod.natCast_self]
        linear_combination h2n
      have hneg_val : ∀ k : ZMod (2 * n), (-k).val = if k.val = 0 then 0 else 2 * n - k.val := by
        intro k
        by_cases hk0 : k.val = 0
        · have : k = 0 := (ZMod.val_eq_zero k).mp hk0
          simp [this]
        · have hklt : k.val < 2 * n := ZMod.val_lt k
          have h1 : -k = ((2 * n - k.val : ℕ) : ZMod (2 * n)) := by
            rw [Nat.cast_sub hklt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
          rw [if_neg hk0, h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hpar_add2 : ∀ k r : ZMod (2 * n), (k + 2 * r).val % 2 = k.val % 2 := by
        intro k r
        rw [ZMod.val_add, ZMod.val_mul, show (2 : ZMod (2 * n)).val = 2 by
          rw [show (2 : ZMod (2 * n)) = ((2 : ℕ) : ZMod (2 * n)) by simp, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by omega)]]
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n), Nat.add_mod,
            Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)]
        simp [Nat.mul_mod]
      have hpar_sub2 : ∀ r k : ZMod (2 * n), (2 * r - k).val % 2 = k.val % 2 := by
        intro r k
        have : 2 * r - k = (-k) + 2 * r := by ring
        rw [this, hpar_add2, hneg_val]
        split_ifs with h0
        · omega
        · have hklt := ZMod.val_lt k; omega
      constructor
      · rintro ⟨g, rfl⟩
        rcases g with r | r <;> rcases x with k | k
        · rw [hconj_inl_inl]
        · rw [hconj_inl_inr]; simp [cl, hpar_add2]
        · rw [hconj_inr_inl]
          have hmin : min (-k).val (2 * n - (-k).val) = min k.val (2 * n - k.val) := by
            rw [hneg_val]; split_ifs with h0
            · simp [h0]
            · have hklt := ZMod.val_lt k; rw [show 2 * n - (2 * n - k.val) = k.val by omega, min_comm]
          have hmin' : min (-k).val (2 * n - (-k).val) = min k.val (2 * n - k.val) := hmin
          simp only [cl, hmin']
        · rw [hconj_inr_inr]; simp [cl, hpar_sub2]
      · intro hcl
        rcases x with k | k <;> rcases y with l | l
        · have hklt := ZMod.val_lt k; have hllt := ZMod.val_lt l
          have hmin_eq : min k.val (2 * n - k.val) = min l.val (2 * n - l.val) := by
            have hv := congrArg Fin.val hcl
            simp only [cl] at hv
            split_ifs at hv <;> (dsimp only at hv; omega)
          have hkl : l = k ∨ l = -k := by
            by_cases h1 : l.val = k.val
            · left; exact ZMod.val_injective (2 * n) h1
            · right
              have h2 : l.val = 2 * n - k.val := by omega
              have hk0 : k.val ≠ 0 := by omega
              exact ZMod.val_injective (2 * n) (by rw [h2, hneg_val, if_neg hk0])
          rcases hkl with rfl | rfl
          · exact ⟨Sum.inl 0, hconj_inl_inl 0 _⟩
          · exact ⟨Sum.inr 0, hconj_inr_inl 0 _⟩
        · exfalso; have hv := congrArg Fin.val hcl; have hklt := ZMod.val_lt k; simp only [cl] at hv; split_ifs at hv <;> (dsimp only at hv; omega)
        · exfalso; have hv := congrArg Fin.val hcl; have hllt := ZMod.val_lt l; simp only [cl] at hv; split_ifs at hv <;> (dsimp only at hv; omega)
        · have hpar : k.val % 2 = l.val % 2 := by
            have hv := congrArg Fin.val hcl; simp only [cl] at hv; split_ifs at hv <;> (dsimp only at hv; omega)
          have hklt := ZMod.val_lt k; have hllt := ZMod.val_lt l
          let rNat : ℕ := if k.val ≤ l.val then (l.val - k.val) / 2 else (l.val + 2 * n - k.val) / 2
          refine ⟨Sum.inl (rNat : ZMod (2 * n)), ?_⟩
          rw [hconj_inl_inr]
          congr 1
          have h2r : 2 * rNat = (if k.val ≤ l.val then l.val - k.val else l.val + 2 * n - k.val) := by
            dsimp only [rNat]; split_ifs <;> omega
          have heq_nat : k.val + 2 * rNat = if k.val ≤ l.val then l.val else l.val + 2 * n := by
            rw [h2r]; split_ifs <;> omega
          have : k + 2 * (rNat : ZMod (2 * n)) = ((k.val + 2 * rNat : ℕ) : ZMod (2 * n)) := by
            push_cast; simp [ZMod.natCast_zmod_val]
          rw [this, heq_nat]
          split_ifs
          · exact ZMod.natCast_zmod_val l
          · push_cast; rw [show (2 : ZMod (2 * n)) * (n : ZMod (2 * n)) = ((2 * n : ℕ) : ZMod (2 * n)) by push_cast; ring, ZMod.natCast_self, ZMod.natCast_zmod_val, add_zero]

private def hClass (t : ℤ × ℤ × ℤ × ℤ) : Fin 7 :=
  if t.1 = 2 then 0
  else if t.1 = -2 then 1
  else if t.1 = 0 then 2
  else if t.1 = 1 then
    if t.2.1 * t.2.2.1 * t.2.2.2 = 1 then 3 else 4
  else
    if t.2.1 * t.2.2.1 * t.2.2.2 = 1 then 5 else 6

private lemma hurwitz_part :
    hurwitz24Int.length = 24 ∧ hurwitz24Int.Nodup ∧
    (∀ x ∈ hurwitz24Int, inSU2 (hurwitzToQ x)) ∧
    (∀ x ∈ hurwitz24Int, ∀ y ∈ hurwitz24Int,
      hMul x y ∈ hurwitz24Int ∧ hurwitzToQ (hMul x y) = hurwitzToQ x * hurwitzToQ y) ∧
    (∀ x ∈ hurwitz24Int, hInv x ∈ hurwitz24Int ∧ hurwitzToQ (hInv x) = star (hurwitzToQ x)) ∧
    (∃ cl : (ℤ × ℤ × ℤ × ℤ) → Fin 7,
      (∀ c : Fin 7, ∃ x ∈ hurwitz24Int, cl x = c) ∧
      ∀ x ∈ hurwitz24Int, ∀ y ∈ hurwitz24Int, hConj x y ↔ cl x = cl y) := by
  have hlen : hurwitz24Int.length = 24 := by decide
  have hnd : hurwitz24Int.Nodup := by decide
  have hns : ∀ x ∈ hurwitz24Int, x.1 ^ 2 + x.2.1 ^ 2 + x.2.2.1 ^ 2 + x.2.2.2 ^ 2 = 4 := by decide
  have hmul_mem : ∀ x ∈ hurwitz24Int, ∀ y ∈ hurwitz24Int, hMul x y ∈ hurwitz24Int := by decide
  have hmul_even : ∀ x ∈ hurwitz24Int, ∀ y ∈ hurwitz24Int,
      (x.1 * y.1 - x.2.1 * y.2.1 - x.2.2.1 * y.2.2.1 - x.2.2.2 * y.2.2.2) % 2 = 0 ∧
      (x.1 * y.2.1 + x.2.1 * y.1 + x.2.2.1 * y.2.2.2 - x.2.2.2 * y.2.2.1) % 2 = 0 ∧
      (x.1 * y.2.2.1 - x.2.1 * y.2.2.2 + x.2.2.1 * y.1 + x.2.2.2 * y.2.1) % 2 = 0 ∧
      (x.1 * y.2.2.2 + x.2.1 * y.2.2.1 - x.2.2.1 * y.2.1 + x.2.2.2 * y.1) % 2 = 0 := by decide
  have hinv_mem : ∀ x ∈ hurwitz24Int, hInv x ∈ hurwitz24Int := by decide
  have hcl_surj : ∀ c : Fin 7, ∃ x ∈ hurwitz24Int, hClass x = c := by decide
  have hcl_inv : ∀ g ∈ hurwitz24Int, ∀ x ∈ hurwitz24Int,
      hClass (hMul (hMul g x) (hInv g)) = hClass x := by decide
  have hcl_rep : ∀ x ∈ hurwitz24Int, ∀ y ∈ hurwitz24Int,
      hClass x = hClass y → ∃ g ∈ hurwitz24Int, hMul (hMul g x) (hInv g) = y := by decide
  refine ⟨hlen, hnd, ?_, ?_, ?_, hClass, hcl_surj, ?_⟩
  · intro x hx
    unfold inSU2
    rw [Quaternion.normSq_def']
    unfold hurwitzToQ
    have hq : (x.1 : ℝ) ^ 2 + (x.2.1 : ℝ) ^ 2 + (x.2.2.1 : ℝ) ^ 2 + (x.2.2.2 : ℝ) ^ 2 = 4 := by
      exact_mod_cast hns x hx
    dsimp only; linarith
  · intro x hx y hy
    refine ⟨hmul_mem x hx y hy, ?_⟩
    obtain ⟨h0, h1, h2, h3⟩ := hmul_even x hx y hy
    have hev : ∀ z : ℤ, z % 2 = 0 → ((z / 2 : ℤ) : ℝ) / 2 = (z : ℝ) / 4 := by
      intro z hz
      have : z = 2 * (z / 2) := by omega
      have hr : (z : ℝ) = 2 * ((z / 2 : ℤ) : ℝ) := by exact_mod_cast this
      linarith
    apply Quaternion.ext
    · rw [Quaternion.re_mul]; simp only [hurwitzToQ, hMul, hev _ h0]; push_cast; ring
    · rw [Quaternion.imI_mul]; simp only [hurwitzToQ, hMul, hev _ h1]; push_cast; ring
    · rw [Quaternion.imJ_mul]; simp only [hurwitzToQ, hMul, hev _ h2]; push_cast; ring
    · rw [Quaternion.imK_mul]; simp only [hurwitzToQ, hMul, hev _ h3]; push_cast; ring
  · intro x hx
    refine ⟨hinv_mem x hx, ?_⟩
    apply Quaternion.ext
    · rw [Quaternion.re_star]; simp [hurwitzToQ, hInv]
    · rw [Quaternion.imI_star]; simp [hurwitzToQ, hInv]; ring
    · rw [Quaternion.imJ_star]; simp [hurwitzToQ, hInv]; ring
    · rw [Quaternion.imK_star]; simp [hurwitzToQ, hInv]; ring
  · intro x hx y hy
    exact ⟨fun ⟨g, hg, heq⟩ => by rw [← heq, hcl_inv g hg x hx], hcl_rep x hx y hy⟩

end OMA.S_mo_321729.Aux

private lemma qnorm_mk (a b c d : ℝ) :
    Quaternion.normSq (⟨a, b, c, d⟩ : Quaternion ℝ) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
  let q : Quaternion ℝ := ⟨a, b, c, d⟩
  change Quaternion.normSq q = _
  rw [Quaternion.normSq_def']
private lemma qmul_imK (a b : Quaternion ℝ) :
    (a * b).imK = a.re * b.imK + a.imI * b.imJ - a.imJ * b.imI + a.imK * b.re :=
  Quaternion.imK_mul a b
private lemma qi_mul_qj_ne :
    ∀ (a b : Quaternion ℝ), a = ⟨0, 1, 0, 0⟩ → b = ⟨0, 0, 1, 0⟩ → a * b ≠ b * a := by
  intro a b ha hb h
  have hk := congrArg QuaternionAlgebra.imK h
  change (a * b).imK = (b * a).imK at hk
  rw [qmul_imK, qmul_imK, ha, hb] at hk
  norm_num at hk

open OMA.S_mo_321729 OMA.S_mo_321729.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_321729.main := by
  refine ⟨?_, ?_, ?_, ?_, bd_part, hurwitz_part⟩
  · intro q hq
    unfold inSU2 at hq; rw [Quaternion.normSq_def'] at hq
    refine ⟨?_, ?_, ?_⟩
    · intro a; fin_cases a <;>
        (simp only [qDot, frameR, frameL]; rw [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]; simp only [basisIm]; constructor <;> ring)
    · intro a b
      have hb0 : basisIm 0 = ⟨0, 1, 0, 0⟩ := rfl
      have hb1 : basisIm 1 = ⟨0, 0, 1, 0⟩ := rfl
      have hb2 : basisIm 2 = ⟨0, 0, 0, 1⟩ := rfl
      fin_cases a <;> fin_cases b <;>
        (simp only [qDot, frameR]; repeat rw [Quaternion.re_mul]; repeat rw [Quaternion.imI_mul]; repeat rw [Quaternion.imJ_mul]; repeat rw [Quaternion.imK_mul];
         simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hb0, hb1, hb2, ↓reduceIte, Fin.reduceEq]; nlinarith)
    · intro a b
      have hb0 : basisIm 0 = ⟨0, 1, 0, 0⟩ := rfl
      have hb1 : basisIm 1 = ⟨0, 0, 1, 0⟩ := rfl
      have hb2 : basisIm 2 = ⟨0, 0, 0, 1⟩ := rfl
      fin_cases a <;> fin_cases b <;>
        (simp only [qDot, frameL]; repeat rw [Quaternion.re_mul]; repeat rw [Quaternion.imI_mul]; repeat rw [Quaternion.imJ_mul]; repeat rw [Quaternion.imK_mul];
         simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hb0, hb1, hb2, ↓reduceIte, Fin.reduceEq]; nlinarith)
  · intro ξ q g; exact ⟨by simp [frameR, mul_assoc], by simp [frameL, mul_assoc]⟩
  · refine ⟨⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, 1, ?_, ?_, ?_, ?_⟩
    · unfold inSU2; exact (qnorm_mk 0 0 1 0).trans (by norm_num)
    · unfold inSU2; exact (qnorm_mk 1 0 0 0).trans (by norm_num)
    · intro h
      have h' : (⟨0, 1, 0, 0⟩ : Quaternion ℝ) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩ := by
        change (⟨0, 1, 0, 0⟩ : Quaternion ℝ) * (⟨0, 0, 1, 0⟩ * 1) = ⟨0, 0, 1, 0⟩ * (⟨0, 1, 0, 0⟩ * 1) at h
        rw [mul_one, mul_one] at h
        exact h
      exact qi_mul_qj_ne _ _ rfl rfl h'
    · intro h
      have h' : (⟨0, 1, 0, 0⟩ : Quaternion ℝ) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 1, 0⟩ * ⟨0, 1, 0, 0⟩ := by
        let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
        let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
        have h2 : (1 * qj) * qi = (1 * qi) * qj := h
        rw [one_mul, one_mul] at h2
        exact h2.symm
      exact qi_mul_qj_ne _ _ rfl rfl h'
  · intro n hn
    haveI : NeZero n := ⟨by omega⟩
    let cyc : ZMod n → Quaternion ℝ := fun k =>
      ⟨Real.cos (2 * (k.val : ℝ) * Real.pi / n), Real.sin (2 * (k.val : ℝ) * Real.pi / n), 0, 0⟩
    have hn_pos : (0 : ℝ) < n := by positivity
    refine ⟨by rw [Nat.card_eq_fintype_card, ZMod.card], ?_, ?_, ?_⟩
    · intro a b hab
      have h1 := congrArg QuaternionAlgebra.re hab
      have h2 := congrArg QuaternionAlgebra.imI hab
      exact rot_inj n hn a b h1 h2
    · intro k; unfold inSU2; change Quaternion.normSq (cyc k) = 1; rw [Quaternion.normSq_def']; simp [cyc, ← sq, Real.cos_sq_add_sin_sq]
    · have hmul : ∀ k l : ZMod n, cyc (k + l) = cyc k * cyc l := fun k l => by
        have hdiv : n * ((k.val + l.val) / n) + (k.val + l.val) % n = k.val + l.val :=
          Nat.div_add_mod (k.val + l.val) n
        have harg : 2 * ((k + l).val : ℝ) * Real.pi / n =
            2 * (k.val : ℝ) * Real.pi / n + 2 * (l.val : ℝ) * Real.pi / n -
            (((k.val + l.val) / n : ℕ) : ℝ) * (2 * Real.pi) := by
          rw [ZMod.val_add]
          have hcast : ((k.val + l.val : ℕ) : ℝ) = (n : ℝ) * (((k.val + l.val) / n : ℕ) : ℝ) +
              (((k.val + l.val) % n : ℕ) : ℝ) := by exact_mod_cast hdiv.symm
          rw [Nat.cast_add] at hcast
          field_simp [hn_pos.ne']; linarith
        apply Quaternion.ext
        · rw [Quaternion.re_mul]; simp only [cyc, harg, Real.cos_sub_nat_mul_two_pi, Real.cos_add]; ring
        · rw [Quaternion.imI_mul]; simp only [cyc, harg, Real.sin_sub_nat_mul_two_pi, Real.sin_add]; ring
        · rw [Quaternion.imJ_mul]; simp [cyc]
        · rw [Quaternion.imK_mul]; simp [cyc]
      intro k l
      refine ⟨hmul k l, ?_⟩
      have hcomm : cyc k * cyc l = cyc l * cyc k := by
        rw [← hmul k l, add_comm, hmul l k]
      have hns1 : Quaternion.normSq (cyc k) = 1 := by
        change Quaternion.normSq (cyc k) = 1; rw [Quaternion.normSq_def']; simp [cyc, ← sq, Real.cos_sq_add_sin_sq]
      rw [hcomm, mul_assoc, Quaternion.self_mul_star, hns1, Quaternion.coe_one, mul_one]
