import OMAStatements.S_mo_273830
open OMA.S_mo_273830
open Polynomial MeasureTheory Filter Set

namespace OMA.GaussianPolynomial

lemma integrable_moment {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-b * x ^ 2)) := by
  have hn : (-1 : ℝ) < (n : ℝ) := by
    have : 0 ≤ (n : ℝ) := by positivity
    linarith
  simpa only [Real.rpow_natCast] using integrable_rpow_mul_exp_neg_mul_sq hb hn

lemma moment_odd (b : ℝ) {n : ℕ} (hn : Odd n) :
    (∫ x : ℝ, x ^ n * Real.exp (-b * x ^ 2)) = 0 := by
  let f : ℝ → ℝ := fun x => x ^ n * Real.exp (-b * x ^ 2)
  have he := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (MeasurableEquiv.neg ℝ).measurableEmbedding f
  have hf (x : ℝ) : f (-x) = -f x := by
    simp [f, hn.neg_pow]
  simp only [hf, integral_neg] at he
  change -(∫ x : ℝ, x ^ n * Real.exp (-b * x ^ 2)) =
    ∫ x : ℝ, x ^ n * Real.exp (-b * x ^ 2) at he
  linarith

lemma moment_even_half {b : ℝ} (hb : 0 < b) (k : ℕ) :
    (∫ x : ℝ, x ^ (2 * k) * Real.exp (-b * x ^ 2)) =
      2 * ∫ x : ℝ in Ioi 0, x ^ (2 * k) * Real.exp (-b * x ^ 2) := by
  let f : ℝ → ℝ := fun x => x ^ (2 * k) * Real.exp (-b * x ^ 2)
  have hEven : Even (2 * k) := ⟨k, by omega⟩
  have hf (x : ℝ) : f (-x) = f x := by
    simp [f, hEven.neg_pow]
  have he := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding f (Ioi 0)
  have hset : Neg.neg ⁻¹' (Ioi 0 : Set ℝ) = Iio 0 := by
    ext x
    simp
  rw [hset] at he
  simp only [hf] at he
  have hadd := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (integrable_moment hb (2 * k))
  change (∫ x in Ioi (0 : ℝ), f x) + (∫ x in (Ioi (0 : ℝ))ᶜ, f x) =
    (∫ x : ℝ, x ^ (2 * k) * Real.exp (-b * x ^ 2)) at hadd
  rw [compl_Ioi, integral_Iic_eq_integral_Iio, he] at hadd
  rw [← hadd, two_mul]

lemma factorial_split (k : ℕ) :
    (2 * k).factorial = 2 ^ k * k.factorial * (2 * k - 1).doubleFactorial := by
  cases k with
  | zero => rfl
  | succ k =>
    have h := Nat.factorial_eq_mul_doubleFactorial (2 * (k + 1) - 1)
    rw [show 2 * (k + 1) - 1 + 1 = 2 * (k + 1) by omega,
      Nat.doubleFactorial_two_mul] at h
    exact h

lemma moment_even {b : ℝ} (hb : 0 < b) (k : ℕ) :
    (∫ x : ℝ, x ^ (2 * k) * Real.exp (-b * x ^ 2)) =
      Real.sqrt (Real.pi / b) *
        ((1 / (2 * (2 * b))) ^ k / (k.factorial : ℝ) * ((2 * k).factorial : ℝ)) := by
  have hn : (-1 : ℝ) < ((2 * k : ℕ) : ℝ) := by
    have : 0 ≤ ((2 * k : ℕ) : ℝ) := by positivity
    linarith
  have hh := integral_rpow_mul_exp_neg_mul_rpow
    (p := (2 : ℝ)) (by norm_num) hn hb
  simp only [Real.rpow_natCast, Real.rpow_two] at hh
  rw [moment_even_half hb, hh]
  have hs : (((2 * k : ℕ) : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 := by
    push_cast
    ring
  have hp : -(((2 * k : ℕ) : ℝ) + 1) / 2 = -((k : ℝ) + 1 / 2) := by
    rw [neg_div, hs]
  have hfac : ((2 * k).factorial : ℝ) =
      (2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k - 1).doubleFactorial : ℝ) := by
    exact_mod_cast factorial_split k
  rw [hp, hs, Real.rpow_neg hb.le, Real.rpow_add hb, Real.rpow_natCast,
    ← Real.sqrt_eq_rpow, Real.Gamma_nat_add_half, Real.sqrt_div Real.pi_pos.le, hfac]
  simp only [div_pow, mul_pow, one_pow]
  have hsqrt : Real.sqrt b ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

end OMA.GaussianPolynomial

open OMA.GaussianPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_273830.main := by
  classical
  intro a ha f
  let b : ℝ := a / 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hscale : 2 * b = a := by dsimp [b]; ring
  have harg (x : ℝ) : -(1 / 2) * a * x ^ 2 = -b * x ^ 2 := by dsimp [b]; ring
  have hroot : Real.pi / b = 2 * Real.pi / a := by dsimp [b]; ring
  simp only [harg, ← hroot]
  rw [← hscale]
  let s := Finset.range (f.natDegree + 1)
  let t := Finset.range (2 * f.natDegree + 1)
  let u := s.image (fun k : ℕ => 2 * k)
  let g : ℕ → ℝ := fun n => f.coeff n * ∫ x : ℝ, x ^ n * Real.exp (-b * x ^ 2)
  change (∫ x : ℝ, f.eval x * Real.exp (-b * x ^ 2)) =
    Real.sqrt (Real.pi / b) *
      ∑ k ∈ s, (1 / (2 * (2 * b))) ^ k / (k.factorial : ℝ) * (derivative^[2 * k] f).eval 0
  have hint : (∫ x : ℝ, f.eval x * Real.exp (-b * x ^ 2)) = ∑ n ∈ s, g n := by
    simp only [Polynomial.eval_eq_sum_range, ← show s = Finset.range (f.natDegree + 1) from rfl,
      Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum s (fun n _ => (integrable_moment hb n).const_mul (f.coeff n))]
    simp only [g, integral_const_mul]
  have hst : ∑ n ∈ s, g n = ∑ n ∈ t, g n := by
    apply Finset.sum_subset
    · intro n hn
      simp only [s, t, Finset.mem_range] at *
      omega
    · intro n _ hn
      have hd : f.natDegree < n := by
        simpa only [s, Finset.mem_range, not_lt, Nat.succ_le_iff] using hn
      simp [g, coeff_eq_zero_of_natDegree_lt hd]
  have hut : ∑ n ∈ u, g n = ∑ n ∈ t, g n := by
    apply Finset.sum_subset
    · intro n hn
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
      simp only [s, t, Finset.mem_range] at *
      omega
    · intro n hn hnu
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
      · exfalso
        apply hnu
        apply Finset.mem_image.mpr
        refine ⟨k, ?_, rfl⟩
        simp only [s, t, Finset.mem_range] at *
        omega
      · dsimp only [g]
        rw [moment_odd b (show Odd (2 * k + 1) from ⟨k, rfl⟩), mul_zero]
  have hu : ∑ n ∈ u, g n = ∑ k ∈ s, g (2 * k) := by
    apply Finset.sum_image
    intro i _ j _ hij
    change 2 * i = 2 * j at hij
    omega
  rw [hint, hst, ← hut, hu, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [g]
  rw [moment_even hb, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative]
  simp only [zero_add, Nat.descFactorial_self, nsmul_eq_mul]
  ring
