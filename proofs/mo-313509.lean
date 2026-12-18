import OMAStatements.S_mo_313509
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Matrix
open scoped BigOperators

namespace OMA.S_mo_313509

private lemma phase_symm {n : ℕ} (x y : Register n → ℝ) :
    (phased x y)ᵀ = phased x y := by simp [phased]

private lemma phase_sq {n : ℕ} {x y : Register n → ℝ}
    (hx : ∀ a, (x a)^2 = 1) (hy : ∀ a, (y a)^2 = 1) :
    phased x y * phased x y = 1 := by
  rw [phased, diagonal_mul_diagonal]
  have h (a : Register n) : (x a * y a) * (x a * y a) = 1 := by
    rw [← pow_two, mul_pow, hx, hy, one_mul]
  simp [h]

private lemma message_marginals {n : ℕ} {x y : Register n → ℝ}
    (hx : ∀ a, (x a)^2 = 1) (hy : ∀ a, (y a)^2 = 1) :
    message x y * (message x y)ᵀ = (1 / (2 * (n+1 : ℝ))) • 1 ∧
    (message x y)ᵀ * message x y = (1 / (2 * (n+1 : ℝ))) • 1 := by
  have hp : (0 : ℝ) ≤ 2*(n+1 : ℝ) := by positivity
  have hs : (1 / Real.sqrt (2*(n+1 : ℝ))) * (1 / Real.sqrt (2*(n+1 : ℝ))) =
      1 / (2 * (n+1 : ℝ)) := by
    rw [← pow_two, div_pow, Real.sq_sqrt hp, one_pow]
  have ht : (message x y)ᵀ = message x y := by
    rw [message, transpose_smul, phase_symm]
  rw [ht]
  have h : message x y * message x y = (1 / (2*(n+1 : ℝ))) • 1 := by
    rw [message, smul_mul_assoc, mul_smul_comm, smul_smul, phase_sq hx hy, hs]
  exact ⟨h,h⟩

private lemma erased {n : ℕ} (x y : Register n → ℝ) (a b : Register n) :
    let p := (erase n).symm (a,b)
    phased x y p.1 p.2 = if b = 0 then x a*y a else 0 := by
  change phased x y a (b+a) = _
  rw [phased, diagonal_apply]
  have h : a = b+a ↔ b = 0 := by
    constructor
    · intro hEq
      exact add_right_cancel (show b+a = 0+a by simpa using hEq.symm)
    · intro hb
      simp [hb]
  simp only [h]

private lemma orthogonal_norm {n : ℕ} (H : Matrix (Index n) (Index n) ℝ)
    (hH : Hᵀ * H = 1) (v : Index n → ℝ) :
    (∑ i, ((H *ᵥ v) i)^2) = ∑ i, (v i)^2 := by
  calc
    _ = (H *ᵥ v) ⬝ᵥ (H *ᵥ v) := by simp only [dotProduct, pow_two]
    _ = (v ᵥ* Hᵀ) ⬝ᵥ (H *ᵥ v) := by rw [vecMul_transpose]
    _ = v ⬝ᵥ (Hᵀ *ᵥ (H *ᵥ v)) := (dotProduct_mulVec v Hᵀ (H *ᵥ v)).symm
    _ = v ⬝ᵥ v := by rw [mulVec_mulVec, hH, one_mulVec]
    _ = _ := by simp only [dotProduct, pow_two]

private lemma branch_norm {n : ℕ} {x y : Register n → ℝ}
    (hx : ∀ a, (x a)^2 = 1) (hy : ∀ a, (y a)^2 = 1) (b : ZMod 2) :
    (∑ i, (branch x y b i)^2) = (n+1 : ℝ) := by
  simp [branch, mul_pow, hx, hy, ZMod.card]

private lemma weight_nonnegative {n : ℕ} (H : Matrix (Index n) (Index n) ℝ)
    (x y : Register n → ℝ) (sign : ℝ) : 0 ≤ weight H x y sign := by
  exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)

private lemma weight_formula {n : ℕ} (H : Matrix (Index n) (Index n) ℝ)
    (x y : Register n → ℝ) (hH : Hᵀ * H = 1)
    (hx : ∀ a, (x a)^2 = 1) (hy : ∀ a, (y a)^2 = 1)
    (sign : ℝ) (hs : sign^2 = 1) :
    weight H x y sign = (1 + sign * correlation H x y) / 2 := by
  let u := branch x y 0
  let w := H *ᵥ branch x y 1
  let d := (n+1 : ℝ)
  let c := ∑ i, u i * w i
  have ha : (∑ i, (u i)^2) = d := branch_norm hx hy 0
  have hb : (∑ i, (w i)^2) = d := by
    dsimp only [w]
    rw [orthogonal_norm H hH, branch_norm hx hy 1]
  have hpoint (i : Index n) :
      (u i + sign*w i)^2 = (u i)^2 + (2*sign)*(u i*w i) + (w i)^2 := by
    calc
      _ = (u i)^2 + (2*sign)*(u i*w i) + sign^2*(w i)^2 := by ring
      _ = _ := by rw [hs, one_mul]
  have hsum : (∑ i, (u i+sign*w i)^2) = d + (2*sign)*c + d := by
    simp only [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, ha, hb, c]
  change (∑ i, (u i+sign*w i)^2) / (4*d) = (1+sign*(c/d))/2
  have hd : d ≠ 0 := by dsimp only [d]; positivity
  rw [hsum]
  field_simp
  ring

private lemma bare_formula (n : ℕ) (x y mask : Index n → ZMod 2) (σ : Index n ≃ Index n) :
    bareWeight x y mask σ =
      ((n+1 : ℝ) - 2 * (maskedDistance x y mask σ : ℝ))^2 / (n+1 : ℝ)^3 ∧
    bareWeight x y mask σ ≤ 1 / (n+1 : ℝ) := by
  let N := (n+1 : ℝ)
  let d : ℝ := maskedDistance x y mask σ
  have hcount : (∑ i, if x i + mask i ≠ y (σ i) then (1 : ℝ) else 0) = d := by
    rw [← Finset.sum_filter]
    simp [d, maskedDistance]
  have hsum : (∑ i, if x i + mask i = y (σ i) then (1 : ℝ) else -1) = N-2*d := by
    calc
      _ = ∑ i, (1 - 2 * (if x i + mask i ≠ y (σ i) then (1 : ℝ) else 0)) := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases he : x i + mask i = y (σ i) <;> norm_num [he]
      _ = _ := by simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hcount,
        Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, ZMod.card, Nat.cast_add,
        Nat.cast_one, N]
  have hform : bareWeight x y mask σ = (N-2*d)^2 / N^3 := by
    rw [bareWeight, hsum]
  refine ⟨hform, ?_⟩
  have hd0 : 0 ≤ d := by
    change 0 ≤ (maskedDistance x y mask σ : ℝ)
    exact_mod_cast Nat.zero_le (maskedDistance x y mask σ)
  have hdN : d ≤ N := by
    have hc : maskedDistance x y mask σ ≤ n+1 := by
      unfold maskedDistance
      simpa only [Finset.card_univ, ZMod.card] using Finset.card_filter_le
        (Finset.univ : Finset (Index n)) (fun i => x i + mask i ≠ y (σ i))
    change (maskedDistance x y mask σ : ℝ) ≤ (n : ℝ) + 1
    exact_mod_cast hc
  have hN : 0 < N := by dsimp [N]; positivity
  have hquad : (N-2*d)^2 ≤ N^2 := by
    nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hdN)]
  calc
    _ = (N-2*d)^2 / N^3 := hform
    _ ≤ N^2 / N^3 := div_le_div_of_nonneg_right hquad (by positivity)
    _ = 1 / N := by field_simp

end OMA.S_mo_313509

open OMA.S_mo_313509 in
theorem OMA.solution : type_of% @OMA.S_mo_313509.main := by
  refine ⟨?_, bare_formula⟩
  intro n H x y hH hx hy
  have hplus := weight_formula H x y hH hx hy 1 (by norm_num)
  have hminus := weight_formula H x y hH hx hy (-1) (by norm_num)
  refine ⟨message_marginals hx hy, erased x y,
    weight_nonnegative H x y 1, weight_nonnegative H x y (-1), ?_, ?_⟩
  · rw [hplus, hminus]
    ring
  · rw [hplus, hminus]
    ring
