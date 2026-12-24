import OMAStatements.S_mo_352492
import Mathlib

-- Problem: mo-352492
-- Upstream: https://mathoverflow.net/questions/352492
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_352492
namespace OMA.Aux_mo_352492

lemma sep (x y : O5) (a : |emb1 x - emb1 y| < 1) (b : |emb2 x - emb2 y| < 1) :
    x = y := by
  rw [← map_sub, abs_lt] at a b
  let z := x - y
  change -1 < (z.re : ℝ) + z.im * ((1 + Real.sqrt 5) / 2) ∧
    (z.re : ℝ) + z.im * ((1 + Real.sqrt 5) / 2) < 1 at a
  change -1 < (z.re : ℝ) + z.im * ((1 - Real.sqrt 5) / 2) ∧
    (z.re : ℝ) + z.im * ((1 - Real.sqrt 5) / 2) < 1 at b
  have hs : 2 < Real.sqrt 5 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
  have hi : z.im = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have t : (z.im : ℝ) ≤ -1 := by exact_mod_cast (show z.im ≤ -1 by omega)
      nlinarith [mul_le_mul_of_nonneg_right t (le_of_lt (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 5)))]
    · have t : (1 : ℝ) ≤ z.im := by exact_mod_cast (show 1 ≤ z.im by omega)
      nlinarith [mul_le_mul_of_nonneg_right t (Real.sqrt_nonneg 5)]
  simp only [hi, Int.cast_zero, zero_mul, add_zero] at a
  have hr : -1 < z.re ∧ z.re < 1 := by exact_mod_cast a
  apply sub_eq_zero.mp
  exact QuadraticAlgebra.ext (show z.re = 0 by omega) hi

def shear (x : O5) : Matrix.SpecialLinearGroup (Fin 2) O5 :=
  ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩

lemma ne (x : O5) (hx : emb1 x ≠ 0) : shear x ≠ 1 := by
  intro h
  have t := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) O5 => A.val 0 1) h
  apply hx
  change x = (1 : Matrix (Fin 2) (Fin 2) O5) 0 1 at t
  simp [t]

lemma entry (x : O5) (i j : Fin 2) :
    (hilbertModularEmb (shear x)).1.val i j = emb1 (!![1, x; 0, 1] i j) := rfl

end OMA.Aux_mo_352492

open OMA.Aux_mo_352492

theorem OMA.solution : type_of% @OMA.S_mo_352492.main := by
  have close (A B : Matrix.SpecialLinearGroup (Fin 2) O5)
      (a : ∀ i j, |(hilbertModularEmb A).1.val i j - (hilbertModularEmb B).1.val i j| < 1)
      (b : ∀ i j, |(hilbertModularEmb A).2.val i j - (hilbertModularEmb B).2.val i j| < 1) :
      A = B := by
    exact Matrix.SpecialLinearGroup.ext A B fun i j => sep (A.val i j) (B.val i j) (a i j) (b i j)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B h
    apply close A B <;> simp [h]
  · intro A a b
    apply close A 1 <;> rw [map_one]
    · exact a
    · exact b
  · intro ε hε
    let u : O5 := ⟨-1, 1⟩
    have hu : emb1 u = (Real.sqrt 5 - 1) / 2 := by
      change ((-1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * ((1 + Real.sqrt 5) / 2) = _
      push_cast
      ring
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
    have hp : 0 < emb1 u := by rw [hu]; nlinarith [Real.sqrt_nonneg 5]
    have hl : emb1 u < 1 := by rw [hu]; nlinarith
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hl
    refine ⟨shear (u ^ n), OMA.Aux_mo_352492.ne _ (by rw [map_pow]; positivity), ?_⟩
    intro i j
    rw [entry]
    fin_cases i <;> fin_cases j <;> simp [hε, abs_of_pos hp, hn]
  · refine ⟨shear 1, OMA.Aux_mo_352492.ne _ (by simp), ?_, ?_⟩
    · have h : (hilbertModularEmb (shear 1)).1.val = !![(1:ℝ), 1; 0, 1] := by
        ext i j
        rw [entry]
        fin_cases i <;> fin_cases j <;> simp
      rw [h]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [sq, Matrix.mul_apply, Fin.sum_univ_two]
    · have h : (hilbertModularEmb (shear 1)).2.val = !![(1:ℝ), 1; 0, 1] := by
        ext i j
        change emb2 (!![(1:O5), 1; 0, 1] i j) = _
        fin_cases i <;> fin_cases j <;> simp
      rw [h]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [sq, Matrix.mul_apply, Fin.sum_univ_two]
  · unfold prasadEPVol
    field_simp
    ring
  · unfold prasadEPVol
    field_simp
    ring
  · intro D z p hd hz hpr
    unfold prasadEPVol
    have hs : 2 ≤ Real.sqrt D := by
      nlinarith [Real.sq_sqrt (show 0 ≤ D by linarith), Real.sqrt_nonneg D]
    have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have hden : (2 * Real.pi ^ 2) ^ 2 < 400 := by nlinarith [sq_nonneg Real.pi]
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    have hb : 2 * (8 * 2) * 1 * 1 ≤ 2 * (D * Real.sqrt D) * z * p := by gcongr
    linarith
