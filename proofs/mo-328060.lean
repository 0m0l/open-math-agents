import OMAStatements.S_mo_328060
import Mathlib

namespace OMA_H_S
open Real Complex OMA.S_mo_328060

lemma mode (m : ℤ) (hm : m ≠ 0) :
    (∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ))) = 0 := by
  have hc : (2 * Real.pi * Complex.I * (m : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero, hm]
  rw [integral_exp_mul_complex hc]
  have : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((1:ℝ) : ℂ)) = 1 := by
    rw [Complex.ofReal_one, mul_one, mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [this]
  simp

lemma cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ heisTwist p.1 p.2.1 p.2.2) := by
  let f : ℤ → ℝ × ℝ × ℝ → ℂ := fun n p => ((Real.sin (Real.pi * p.1)) ^ 2 : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ((p.2.2 - (n : ℝ) * p.2.1 : ℝ) : ℂ)) + 1
  let s : ℤ → Set (ℝ × ℝ × ℝ) := fun n => Prod.fst ⁻¹' Set.Icc (n:ℝ) (n+1)
  have lf : LocallyFinite s := by
    intro p
    refine ⟨Prod.fst ⁻¹' Set.Ioo (p.1 - 1) (p.1 + 1),
      (isOpen_Ioo.preimage continuous_fst).mem_nhds ⟨by linarith, by linarith⟩, ?_⟩
    apply (Set.finite_Icc (⌊p.1⌋ - 3) (⌊p.1⌋ + 3)).subset
    rintro n ⟨q, ⟨h1, h2⟩, h3, h4⟩
    have a := Int.floor_le p.1
    have b := Int.lt_floor_add_one p.1
    constructor
    · have : ((⌊p.1⌋ - 3 : ℤ) : ℝ) ≤ (n:ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : (n:ℝ) ≤ ((⌊p.1⌋ + 3 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  refine lf.continuous ?_ (fun n => isClosed_Icc.preimage continuous_fst) (fun n => ?_)
  · apply Set.eq_univ_of_forall
    intro p
    exact Set.mem_iUnion.2 ⟨⌊p.1⌋, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  · have hf : Continuous (f n) := by
      simp only [f]
      fun_prop
    refine hf.continuousOn.congr ?_
    rintro p ⟨h1, h2⟩
    rcases lt_or_eq_of_le h2 with h | h
    · have : ⌊p.1⌋ = n := Int.floor_eq_iff.2 ⟨h1, h⟩
      simp only [heisTwist, f, this]
    · have : Real.sin (Real.pi * p.1) = 0 := by
        rw [h, mul_comm]
        exact_mod_cast Real.sin_int_mul_pi (n+1)
      simp only [heisTwist, f, this]
      simp

end OMA_H_S

open Real Complex OMA.S_mo_328060 in
theorem OMA.solution : type_of% @OMA.S_mo_328060.main := by
  refine ⟨?_, OMA_H_S.mode, ?_, ?_, ?_, ?_, OMA_H_S.cont, ?_, ?_, ?_⟩
  · intro f
    simp
  · rintro d m ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (OMA_H_S.mode _ hj)
  · intro x₁ y₁ z₁ x₂ y₂ z₂
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [heis, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    · simp [heis, Matrix.det_fin_three]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [heis, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · intro h
    have := congrFun (congrFun h 0) 2
    simp [heis, Matrix.mul_apply, Fin.sum_univ_three] at this
  · intro F _ hF F₁
    have hz : ∀ x y z : ℝ, F (x, y, z + 1) = F (x, y, z) := by
      intro x y z
      simpa [heisAct] using hF 0 0 1 (x, y, z)
    refine ⟨hz, ?_, ?_⟩
    · intro x y
      have per : Function.Periodic (fun z => F (x+1, y, z)) 1 := fun z => hz _ _ _
      have h1 : ∀ z, F (x+1, y, z + y) = F (x, y, z) := by
        intro z
        simpa [heisAct] using hF 1 0 0 (x, y, z)
      have h2 := per.intervalIntegral_add_eq 0 y
      simp only [zero_add] at h2
      show (∫ z in (0:ℝ)..1, F (x+1, y, z)) = ∫ z in (0:ℝ)..1, F (x, y, z)
      rw [h2]
      simp only [← h1]
      rw [intervalIntegral.integral_comp_add_right (fun z => F (x+1, y, z)) y, zero_add, add_comm 1 y]
    · intro x y
      have h1 : ∀ z, F (x, y+1, z) = F (x, y, z) := by
        intro z
        simpa [heisAct] using hF 0 1 0 (x, y, z)
      simp only [F₁, h1]
  · rintro a b c ⟨x, y, z⟩
    simp only [heisAct, heisTwist]
    have hs : ((Real.sin (Real.pi * (x + a))) ^ 2 : ℂ) = ((Real.sin (Real.pi * x)) ^ 2 : ℂ) := by
      have : Real.sin (Real.pi * (x + a)) ^ 2 = Real.sin (Real.pi * x) ^ 2 := by
        rw [mul_add, mul_comm Real.pi (a:ℝ), Real.sin_add_int_mul_pi, mul_pow, ← zpow_natCast,
          ← zpow_mul, mul_comm (a:ℤ), zpow_mul]
        norm_num
      exact_mod_cast this
    rw [hs, Int.floor_add_intCast]
    congr 2
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨c - ⌊x⌋ * b - a * b, ?_⟩
    push_cast
    ring
  · have a : ⌊(3/2 : ℝ)⌋ = 1 := by norm_num [Int.floor_eq_iff]
    have b : ⌊(1/2 : ℝ)⌋ = 0 := by norm_num [Int.floor_eq_iff]
    have s1 : Real.sin (Real.pi * (3/2)) = -1 := by
      rw [show Real.pi * (3/2) = Real.pi/2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    have s2 : Real.sin (Real.pi * (1/2)) = 1 := by
      rw [show Real.pi * (1/2) = Real.pi/2 by ring, Real.sin_pi_div_two]
    have e : Complex.exp (2 * Real.pi * Complex.I * ((0 - ((1:ℤ):ℝ) * (1/2) : ℝ) : ℂ)) = -1 := by
      rw [show 2 * (Real.pi:ℂ) * Complex.I * ((0 - ((1:ℤ):ℝ) * (1/2) : ℝ) : ℂ) = -(Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    simp only [heisTwist, a, b, s1, s2, e]
    norm_num
  · intro x y
    have h : ∀ z : ℝ, heisTwist x y z = (((Real.sin (Real.pi * x)) ^ 2 : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((-(⌊x⌋ : ℝ) * y : ℝ) : ℂ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((1:ℤ):ℂ) * (z:ℂ)) + 1 := by
      intro z
      rw [heisTwist, mul_assoc _ (Complex.exp _), ← Complex.exp_add]
      congr 3
      push_cast
      ring
    simp only [h]
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      OMA_H_S.mode 1 one_ne_zero]
    simp
