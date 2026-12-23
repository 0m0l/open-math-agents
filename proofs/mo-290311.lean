import OMAStatements.S_mo_290311
import Mathlib
-- ID: mo-290311
-- UTC: 2026-12-23T17:27:07Z
-- SHA: eb2ba4060ae7f6c7b47cad43055978e2a972a225
-- Model: GPT-6

open scoped ComplexConjugate
open OMA.S_mo_290311
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290311.main) := by
  intro h
  obtain ⟨C,hC⟩ := h 1 1 one_ne_zero
  simp at hC
  obtain ⟨N,hN⟩ := exists_nat_gt ((|C| + 1)^2)
  obtain ⟨p,hpN,hp⟩ := Nat.exists_infinite_primes N
  let : Fact p.Prime := ⟨hp⟩
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hlarge : (|C| + 1)^2 < (p : ℝ) := hN.trans_le (by exact_mod_cast hpN)
  let χ : AddChar (ZMod p) ℂ := ZMod.stdAddChar
  let S := fun b : ZMod p => ∑ r : ZMod p, χ (r + b * r⁻¹)
  have orth (t : ZMod p) : ∑ i, χ (t * i) = if t = 0 then (p : ℂ) else 0 := by
    split_ifs with h
    · simp [h, ZMod.card]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)
  have hpair (r s : ZMod p) :
      ∑ b : ZMod p, χ (r + b*r⁻¹) * conj (χ (s + b*s⁻¹)) =
        if s = r then (p : ℂ) else 0 := by
    calc
      _ = ∑ b : ZMod p, χ (r - s) * χ ((r⁻¹ - s⁻¹) * b) := by
        apply Finset.sum_congr rfl
        intro b _
        rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      _ = _ := by
        rw [← Finset.mul_sum, orth]
        by_cases e : s = r
        · simp [e]
        · simp [e, sub_ne_zero.mpr (inv_injective.ne (Ne.symm e))]
  have moment : ∑ b, ‖S b‖ ^ 2 = (p : ℝ)^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast,
      ← Complex.mul_conj', S, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ r : ZMod p, ∑ s : ZMod p, if s = r then (p : ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => by simpa only [eq_comm] using hpair s r
      _ = _ := by simp [ZMod.card, sq]
  have bound (b : ZMod p) : ‖S b‖ ≤ |C| + 1 := by
    by_cases hb : b = 0
    · have hzero : S b = 0 := by simpa [S, hb] using orth 1
      rw [hzero, norm_zero]
      positivity
    have hk : ‖kloosterman p 1 b‖ ≤ C := by
      apply le_of_mul_le_mul_right _ hp0
      simpa [ZMod.card, nsmul_eq_mul, norm_mul, mul_comm] using hC p b hb
    have exp_eq (x : ZMod p) :
        Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (p : ℂ)) = χ x := by
      simpa [χ] using (ZMod.stdAddChar_coe (N := p) (x.val : ℤ)).symm
    have hs : S b = kloosterman p 1 b + 1 := by
      unfold S kloosterman
      simp only [one_mul, exp_eq]
      have h1 : (1 : ℂ) = ∑ r : ZMod p, if r = 0 then (1 : ℂ) else 0 := by simp
      conv_rhs => rhs; rw [h1]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r = 0 <;> simp [hr]
    rw [hs]
    exact (norm_add_le _ _).trans (add_le_add (hk.trans (le_abs_self C)) (by simp))
  have small : ∑ b, ‖S b‖ ^ 2 < ∑ _ : ZMod p, (p : ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro b _
    exact (pow_le_pow_left₀ (norm_nonneg _) (bound b) 2).trans_lt hlarge
  rw [moment] at small
  simpa [ZMod.card, sq] using small

