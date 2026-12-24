import OMAStatements.S_oeis_a236401
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a236401
open OMA.S_oeis_a236401

open Finset Filter Matrix
noncomputable section

private def q (r : ℕ) : ℝ := ∑ j ∈ range (r + 3), (-1 : ℝ) ^ j / j.factorial

private lemma bal (r : ℕ) : ((r : ℝ) + 2) * q r = 1 + ∑ j ∈ range (r - 1), q j := by
  induction r using Nat.twoStepInduction with
  | zero => norm_num [q, sum_range_succ, Nat.factorial]
  | one => norm_num [q, sum_range_succ, Nat.factorial]
  | more r _ ih =>
    have ha : ((r : ℝ) + 4) * ((-1 : ℝ) ^ (r + 4) / (r + 4).factorial) = -((-1 : ℝ) ^ (r + 3) / (r + 3).factorial) := by
      rw [show r + 4 = r + 3 + 1 by omega, pow_succ, Nat.factorial_succ]; push_cast
      have : (r : ℝ) + 3 + 1 ≠ 0 := by positivity
      field_simp; ring
    have he : ((r : ℝ) + 4) * (q (r + 2) - q (r + 1)) = q r - q (r + 1) := by
      simp only [q, show r + 2 + 3 = r + 4 + 1 by omega, show r + 1 + 3 = r + 3 + 1 by omega, sum_range_succ]
      ring_nf at ha ⊢; exact ha
    rw [show r + 2 - 1 = r + 1 by omega, sum_range_succ]
    simp only [Nat.add_sub_cancel] at ih; push_cast at ih ⊢; linear_combination he + ih

private lemma hps : ∀ m : ℕ, (∏ j : Fin m, ((j.val : ℝ) + 2)) = (m + 1).factorial
  | 0 => by simp
  | m + 1 => by rw [Fin.prod_univ_castSucc, Nat.factorial_succ (m + 1)]; simp only [Fin.val_castSucc, Fin.val_last, hps m, Nat.cast_mul, Nat.cast_succ]; ring

private lemma ev (k : ℕ) : (kurepa (k + 6) : ℝ) = (-1 : ℝ) ^ (k + 1) * (k + 1).factorial * (6 + ((k : ℝ) + 3) * q (k + 1)) := by
  let fl (i : Fin (k + 2)) : ℝ := if 0 < i.val ∧ i.val < k + 1 then 1 else 0
  let R : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := fun i j => ((original (k + 2) i j : ℤ) : ℝ) - fl i * original (k + 2) 0 j
  let w (j : Fin (k + 2)) : ℝ := if j.val < k then q j.val else if j.val = k then 4 else 1
  let c (i : Fin (k + 2)) : ℝ := ∑ j, w j * R i j
  have rt j : R 0 j = if j.val = k + 1 then 3 else 1 := by
    simp [R, fl, original, entry, show j.val + 1 = k + 2 ↔ j.val = k + 1 by omega]
  have rb j : R (Fin.last (k + 1)) j = if j.val = k + 1 then -4 else if j.val = k then 1 else 0 := by simp [R, fl, original, entry]
  have rm (i : Fin k) (j : Fin (k + 2)) : R i.succ.castSucc j =
      if j.val = k + 1 then -1 else if j.val = i.val then (i.val : ℝ) + 2 else if j.val + 1 < i.val then -1 else 0 := by
    have := i.isLt
    simp [R, fl, original, entry, Fin.val_succ, show i.val + 1 < k + 1 by omega, show j.val + 2 < i.val + 1 ↔ j.val + 1 < i.val by omega]
    split_ifs <;> first | omega | ring
  have hrd : R.det = kurepa (k + 6) := by
    let L : Matrix (Fin (k + 2)) (Fin (k + 2)) ℝ := fun i j => (if j = i then 1 else 0) - if j = 0 then fl i else 0
    have hL : L.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular]
      · exact prod_eq_one fun i _ => if h : i = 0 then by subst i; simp [L, fl] else by simp [L, h]
      · intro i j h; simp [L, show j ≠ i from fun e => lt_irrefl _ (e ▸ h), show j ≠ 0 from fun e => not_lt_of_ge (Fin.zero_le i) (e ▸ h)]
    have hm : R = L * (original (k + 2)).map (Int.castRingHom ℝ) := by
      ext i j; rw [Matrix.mul_apply]; simp [R, L, sub_mul, sum_sub_distrib, ite_mul]
    rw [hm, Matrix.det_mul, hL, one_mul, kurepa, show k + 6 - 4 = k + 2 by omega]; exact ((Int.castRingHom ℝ).map_det _).symm
  let E := R.updateCol (Fin.last (k + 1)) c
  have hEd : E.det = kurepa (k + 6) := by
    dsimp [E, c]; rw [show (fun i => ∑ j, w j * R i j) = (fun i => ∑ j, w j • R i j) from rfl, Matrix.det_updateCol_sum]
    simpa [w] using hrd
  have hsp i : c i = (∑ j : Fin k, q j.val * R i j.castSucc.castSucc) + 4 * R i (Fin.last k).castSucc + R i (Fin.last (k + 1)) := by
    dsimp [c]; rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; simp [w, Fin.is_lt]
  have hct : c 0 = 6 + ((k : ℝ) + 3) * q (k + 1) := by
    rw [hsp]; simp only [rt, Fin.val_castSucc, Fin.val_last, show k ≠ k + 1 by omega, if_false, if_true, mul_one]
    have hs : (∑ j : Fin k, q j.val * (if j.val = k + 1 then (3 : ℝ) else 1)) = ∑ j ∈ range k, q j := by
      rw [← Fin.sum_univ_eq_sum_range]; exact sum_congr rfl fun j _ => by simp [show j.val ≠ k + 1 by have := j.isLt; omega]
    have hb := bal (k + 1); simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hb; rw [hs]; linarith
  have hcnz i (hi : i ≠ 0) : c i = 0 := Fin.cases (by simp) (fun j _ => Fin.lastCases (by
      rw [Fin.succ_last, hsp]; simp only [rb, Fin.val_castSucc, Fin.val_last]
      have h (j : Fin k) : j.val ≠ k ∧ j.val ≠ k + 1 := by have := j.isLt; omega
      simp [h, show k ≠ k + 1 by omega]) (fun a => by
      have ha := a.isLt; rw [Fin.succ_castSucc, hsp]
      simp only [rm, Fin.val_castSucc, Fin.val_last, show k ≠ k + 1 by omega, show k ≠ a.val by omega,
        show ¬ k + 1 < a.val by omega, if_false, if_true, mul_zero, add_zero]
      have he (j : Fin k) : q j.val * (if j.val = k + 1 then -1 else if j.val = a.val then (a.val : ℝ) + 2 else
          if j.val + 1 < a.val then -1 else 0) =
          (if j = a then q a.val * (a.val + 2) else 0) - if j.val + 1 < a.val then q j.val else 0 := by
        have := j.isLt; by_cases hja : j = a
        · subst j; simp [show a.val ≠ k + 1 by omega]
        · simp [hja, show j.val ≠ a.val from fun e => hja (Fin.ext e), show j.val ≠ k + 1 by omega]; split_ifs <;> ring
      have htr : (∑ j : Fin k, if j.val + 1 < a.val then q j.val else 0) = ∑ j ∈ range (a.val - 1), q j := by
        rw [Fin.sum_univ_eq_sum_range fun j => if j + 1 < a.val then q j else 0, ← sum_filter]
        congr 1; ext j; simp only [mem_filter, mem_range]; omega
      simp_rw [he]; rw [sum_sub_distrib, htr, sum_ite_eq']; simp only [mem_univ, if_true]; linarith [bal a.val]) j) i hi
  let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := E.submatrix Fin.succ Fin.castSucc
  have hMe (i j : Fin (k + 1)) : M i j = R i.succ j.castSucc := by dsimp [M, E]; exact Matrix.updateCol_ne (Fin.castSucc_ne_last j)
  have hMd : M.det = (k + 1).factorial := by
    rw [Matrix.det_of_isLowerTriangular M fun i j h => by
        rw [hMe]; have := j.isLt
        refine Fin.lastCases (fun ha => by change k < j.val at ha; omega) (fun a ha => ?_) i h
        change a.val < j.val at ha; rw [Fin.succ_castSucc, rm]
        simp [show j.val ≠ k + 1 by omega, show j.val ≠ a.val by omega, show ¬ j.val + 1 < a.val by omega],
      Fin.prod_univ_castSucc]
    have ha (j : Fin k) : M j.castSucc j.castSucc = (j.val : ℝ) + 2 := by
      rw [hMe, Fin.succ_castSucc, rm]; simp [show j.val ≠ k + 1 by have := j.isLt; omega]
    have hb : M (Fin.last k) (Fin.last k) = 1 := by rw [hMe]; change R (Fin.last (k + 1)) (Fin.last k).castSucc = 1; simp [rb]
    simp only [ha, hb, mul_one, hps]
  rw [← hEd, Matrix.det_succ_column _ (Fin.last (k + 1)), sum_eq_single (0 : Fin (k + 2))
    (fun i _ hi => by simp [E, Matrix.updateCol_self, hcnz i hi]) (by simp)]
  simp only [Fin.val_zero, Fin.val_last, zero_add, Fin.succAbove_last]
  change (-1 : ℝ) ^ (k + 1) * E 0 (Fin.last (k + 1)) * M.det = _
  rw [hMd]; dsimp [E]; rw [Matrix.updateCol_self, hct]; ring

private lemma sol : type_of% @main := by
  have hs (a : ℝ) (b : ℕ) : Tendsto (fun k : ℕ => a / (k + b)) atTop (nhds 0) := by
    simpa only [Function.comp_def, Nat.cast_add] using (tendsto_const_div_atTop_nhds_zero_nat a).comp (tendsto_add_atTop_nat b)
  let rt (a b k : ℕ) : ℝ := ((k : ℝ) + a) / (k + b)
  have hrt a b (hb : 0 < b) : Tendsto (rt a b) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))).add (hs ((a : ℝ) - b) b)
    simp only [add_zero] at h; exact h.congr fun k => by
      dsimp [rt]; have : (k : ℝ) + b ≠ 0 := by positivity
      field_simp [this]; ring
  have hq : Tendsto (fun k => q (k + 1)) atTop (nhds (Real.exp (-1))) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (((NormedSpace.expSeries_div_summable (-1 : ℝ)).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 3)).comp (tendsto_add_atTop_nat 1))
  refine (tendsto_add_atTop_iff_nat 6).1 ?_
  have hn (k : ℕ) : (kurepa (k + 6) : ℝ) / equivalent (k + 6) =
      rt 6 2 k * rt 6 3 k * rt 6 4 k * rt 6 5 k * (6 / (k + 6) + rt 3 6 k * q (k + 1)) / Real.exp (-1) := by
    rw [ev]; unfold equivalent; dsimp [rt]
    have hf : ((k + 6).factorial : ℝ) = ((k + 1).factorial : ℝ) * (k + 2) * (k + 3) * (k + 4) * (k + 5) * (k + 6) := by
      simp only [Nat.factorial_succ (k + 5), Nat.factorial_succ (k + 4), Nat.factorial_succ (k + 3),
        Nat.factorial_succ (k + 2), Nat.factorial_succ (k + 1), Nat.cast_mul, Nat.cast_succ]; ring
    rw [hf, pow_add (-1 : ℝ) k 6, pow_succ]; push_cast
    have : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num); have : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have := Real.exp_ne_zero (-1); field_simp
  simp_rw [hn]
  simpa [Function.comp_def, Real.exp_ne_zero] using
    (((((hrt 6 2 (by decide)).mul (hrt 6 3 (by decide))).mul (hrt 6 4 (by decide))).mul (hrt 6 5 (by decide))).mul
      ((hs 6 6).add ((hrt 3 6 (by decide)).mul hq))).div_const (Real.exp (-1))

end
end OMA.P_oeis_a236401

theorem OMA.solution : type_of% @OMA.S_oeis_a236401.main := OMA.P_oeis_a236401.sol
