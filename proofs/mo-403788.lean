import OMAStatements.S_mo_403788
import Mathlib
open OMA.S_mo_403788
private lemma singleN (i : Idx) (a : ℝ) : hs (Finsupp.single i a) = |weight i * a| := by
  simp [hs, Finsupp.sum_single_index, Real.sqrt_sq_eq_abs]
private lemma singleS (i : Idx) (a x : ℝ) : synth (Finsupp.single i a) x = a * basis i x := by
  simp [synth, Finsupp.sum_single_index]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_403788.main) := by
  rintro ⟨C,hC,H⟩
  let b := Real.sqrt (Real.sqrt 2)
  have hb : 1 < b := by
    have h₂ : (1:ℝ) < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    dsimp [b]
    nlinarith [Real.sq_sqrt (Real.sqrt_nonneg 2), Real.sqrt_nonneg (Real.sqrt 2)]
  have hroot (k : ℕ) : Real.sqrt ((Real.sqrt 2)^k) = b^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ] 
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C^2) hb
  let i : Idx := .inr (n,0)
  have hpos : 0 < b^n := by positivity
  have h := H (Finsupp.single i 1) 0 (Finsupp.single i (b^n)) (by
    intro x
    simp [singleS, synth, F, i, basis]
    split_ifs <;> simp [abs_of_nonneg (Real.sqrt_nonneg _), hroot])
  have hw : weight i = b^n := rfl
  have hz : hs 0 = 0 := by simp [hs]
  simp only [sub_zero, singleN, hw, mul_one, hz, add_zero, abs_of_pos hpos, abs_of_pos (mul_pos hpos hpos)] at h
  have hh := (le_of_mul_le_mul_right h hpos)
  have hgt : C < Real.sqrt (b^n) := by nlinarith [Real.sq_sqrt hpos.le, Real.sqrt_nonneg (b^n)]
  nlinarith [mul_lt_mul_of_pos_right hgt (Real.sqrt_pos.2 hpos), Real.sq_sqrt hpos.le]
