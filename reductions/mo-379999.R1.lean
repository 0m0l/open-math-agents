import OMAStatements.S_mo_379999

-- Credit: @bigdegenenergy
namespace OMA.R_mo_379999_R1

open Complex
open UpperHalfPlane hiding I
open OMA.S_mo_379999 (fk shift sigmaOdd gExp thetaSeries)
open scoped Nat ArithmeticFunction.sigma

/-- Regroup the odd part of a Lambert series by the product of its indices. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℂ) (q : ℂ), (∀ n : ℕ+, ‖a n‖ ≤ 1) → ‖q‖ < 1 →
    (∑' n : ℕ+, a n * (q ^ (n : ℕ) / (1 - q ^ (2 * (n : ℕ))))) =
      ∑' m : ℕ+, (∑ d ∈ (m : ℕ).divisors.filter Odd, a ((m : ℕ) / d)) * q ^ (m : ℕ)

/-- Termwise differentiation for exponential series of polynomial growth. -/
def H2 : Prop :=
  ∀ (a : ℕ+ → ℂ) (p j : ℕ), (∀ n, ‖a n‖ ≤ (n : ℝ) ^ p) → ∀ z : ℍ,
    iteratedDerivWithin j (fun w : ℂ ↦ ∑' n : ℕ+, a n * exp (2 * Real.pi * I * w) ^ (n : ℕ))
      upperHalfPlaneSet (z : ℂ) =
    (2 * Real.pi * I) ^ j * ∑' n : ℕ+, (a n * (n : ℂ) ^ j) *
      exp (2 * Real.pi * I * (z : ℂ)) ^ (n : ℕ)

/-- Removing even divisors by subtracting the series supported on twice the indices. -/
def H3 : Prop :=
  ∀ (k : ℕ) (q : ℂ), ‖q‖ < 1 →
    (∑' n : ℕ+, (sigmaOdd k (n : ℕ) : ℂ) * q ^ (n : ℕ)) =
      (∑' n : ℕ+, (σ k (n : ℕ) : ℂ) * q ^ (n : ℕ)) -
        (2 : ℂ) ^ k * ∑' n : ℕ+, (σ k (n : ℕ) : ℂ) * (q ^ 2) ^ (n : ℕ)

/-- The level-two Eisenstein difference; the low-weight case uses the cancellation of the
weight-two anomaly. This step concerns modularity, not Fourier coefficients. -/
def H4 : Prop :=
  ∀ (k : ℕ), Odd k →
    let E : ℍ → ℂ := fun z ↦
      if h : 3 ≤ k + 1 then ModularForm.E h z else EisensteinSeries.E2 z
    ∃ F : ModularForm (CongruenceSubgroup.Gamma0 2 : Subgroup (GL (Fin 2) ℝ)) ((k : ℤ) + 1),
      ∀ y z : ℍ, (y : ℂ) = 2 * (z : ℂ) → F z = E z - (2 : ℂ) ^ k * E y

lemma odd_bound (k n : ℕ) : sigmaOdd k n ≤ n * n ^ k := by
  unfold sigmaOdd
  calc
    _ ≤ ∑ _d ∈ n.divisors.filter Odd, n ^ k := by
      apply Finset.sum_le_sum
      intro d hd
      exact Nat.pow_le_pow_left (Nat.le_of_dvd
        (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors (Finset.mem_filter.mp hd).1))
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)) _
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (Nat.card_divisors_le_self n))

private lemma shift_sine (k : ℕ) (z : ℍ) (n : ℕ+) :
    ((-1 : ℂ) ^ ((n : ℕ) + 1) /
      ((n : ℂ) ^ k * sin (Real.pi * (shift z : ℂ) * (n : ℂ)))) / (2 * I) =
      ((n : ℂ) ^ k)⁻¹ * (exp (2 * Real.pi * I * (z : ℂ)) ^ (n : ℕ) /
        (1 - exp (2 * Real.pi * I * (z : ℂ)) ^ (2 * (n : ℕ)))) := by
  let w : ℂ := Real.pi * (shift z : ℂ) * (n : ℂ)
  let q : ℂ := exp (2 * Real.pi * I * (z : ℂ))
  let t : ℂ := exp (w * I)
  have ht : t = (-1) ^ (n : ℕ) * q ^ (n : ℕ) := by
    dsimp [t, w, q, shift]
    rw [show (Real.pi : ℂ) * (2 * (z : ℂ) + 1) * (n : ℂ) * I =
      (n : ℂ) * (Real.pi * I + 2 * Real.pi * I * (z : ℂ)) by ring,
      Complex.exp_nat_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_pow]
  have ht0 : t ≠ 0 := Complex.exp_ne_zero _
  have ht2 : t ^ 2 = q ^ (2 * (n : ℕ)) := by
    rw [ht, mul_pow, ← pow_mul, mul_comm (n : ℕ) 2, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num,
      one_pow, one_mul, ← pow_mul, mul_comm]
  have hq : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one z
  have hden : 1 - q ^ (2 * (n : ℕ)) ≠ 0 := by
    intro h
    have hh : ‖q ^ (2 * (n : ℕ))‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq (by have := n.pos; omega)
    rw [← sub_eq_zero.mp h, norm_one] at hh
    exact (lt_irrefl _ hh)
  have hsin : 2 * I * sin w = (t ^ 2 - 1) / t := by
    unfold Complex.sin
    rw [show -w * I = -(w * I) by ring, Complex.exp_neg]
    change 2 * I * ((t⁻¹ - t) * I / 2) = _
    field_simp [ht0]
    linear_combination (1 - t ^ 2) * Complex.I_sq
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  change (-1) ^ ((n : ℕ) + 1) / ((n : ℂ) ^ k * sin w) / (2 * I) =
    ((n : ℂ) ^ k)⁻¹ * (q ^ (n : ℕ) / (1 - q ^ (2 * (n : ℕ))))
  rw [div_div, mul_assoc, mul_comm (sin w), hsin, ht2, ht, pow_succ]
  have hneg : q ^ (2 * (n : ℕ)) - 1 ≠ 0 := by
    intro h
    exact hden (sub_eq_zero.mpr (sub_eq_zero.mp h).symm)
  have hpow : (-1 : ℂ) ^ ((n : ℕ) * 2) = 1 := by
    rw [mul_comm, pow_mul]
    norm_num
  field_simp [hn, hden, hneg, show q ^ (n : ℕ) ≠ 0 from pow_ne_zero _ (Complex.exp_ne_zero _)]
  ring_nf
  simp [hpow] <;> ring

private lemma eisenstein_expansion (k : ℕ) (hk : Odd k) (z : ℍ) :
    (if h : 3 ≤ k + 1 then ModularForm.E h z else EisensteinSeries.E2 z) =
      1 - (2 * ((k : ℂ) + 1) / (bernoulli (k + 1) : ℂ)) *
        ∑' n : ℕ+, (σ k (n : ℕ) : ℂ) * exp (2 * Real.pi * I * (z : ℂ)) ^ (n : ℕ) := by
  split_ifs with h
  · have he : Even (k + 1) := hk.add_odd odd_one
    simpa [Nat.cast_add, zpow_natCast] using EisensteinSeries.q_expansion_bernoulli h he z
  · obtain rfl : k = 1 := by obtain ⟨j, hj⟩ := hk; omega
    convert EisensteinSeries.E2_eq_tsum_cexp z using 1 <;>
      norm_num [Function.Periodic.qParam, bernoulli, bernoulli', Finset.sum_range_succ]

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_379999.main := by
  intro h1 h2 h3 h4 k hk
  obtain ⟨F, hF⟩ := h4 k hk
  refine ⟨F, ?_, ?_, ?_⟩
  · intro z
    let q := exp (2 * Real.pi * I * (z : ℂ))
    unfold fk
    rw [← tsum_div_const]
    simp_rw [shift_sine]
    have ha (n : ℕ+) : ‖((n : ℂ) ^ k)⁻¹‖ ≤ 1 := by
      rw [norm_inv, norm_pow]
      apply inv_le_one_of_one_le₀
      have hn : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
      have hnorm : ‖(n : ℂ)‖ = (n : ℝ) := by simp
      rw [hnorm]
      exact one_le_pow₀ hn
    rw [h1 (fun n ↦ ((n : ℂ) ^ k)⁻¹) q ha (norm_exp_two_pi_I_lt_one z)]
    apply tsum_congr
    intro m
    congr 1
    unfold sigmaOdd
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    have hdvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hm : (m : ℂ) ≠ 0 := by exact_mod_cast m.ne_zero
    have hm' : (((m : ℕ) / d : ℕ) : ℂ) * (d : ℂ) = (m : ℂ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hn : (((m : ℕ) / d : ℕ) : ℂ) ≠ 0 := by
      intro h
      rw [h, zero_mul] at hm'
      exact hm hm'.symm
    apply (eq_div_iff (pow_ne_zero k hm)).2
    rw [← hm', mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hn), one_mul]
  · intro z
    unfold gExp thetaSeries
    rw [h2 _ 1 k ?_ z]
    · congr 1
      apply tsum_congr
      intro n
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by exact_mod_cast n.ne_zero : (n : ℂ) ≠ 0))]
    · intro n
      simp only [pow_one, Complex.norm_div, norm_pow]
      have hnorm : ‖(n : ℂ)‖ = (n : ℝ) := by simp
      rw [hnorm, Complex.norm_natCast, div_le_iff₀ (by positivity)]
      exact_mod_cast odd_bound k (n : ℕ)
  · intro z
    let y : ℍ := ⟨2 * (z : ℂ), by simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 2) z.im_pos⟩
    have hy : (y : ℂ) = 2 * (z : ℂ) := rfl
    have hq : exp (2 * Real.pi * I * (y : ℂ)) = exp (2 * Real.pi * I * (z : ℂ)) ^ 2 := by
      rw [← Complex.exp_nat_mul]
      congr 1
      rw [hy]
      push_cast
      ring
    rw [hF y z hy]
    dsimp only
    rw [eisenstein_expansion k hk z, eisenstein_expansion k hk y, hq]
    unfold thetaSeries
    rw [h3 k _ (norm_exp_two_pi_I_lt_one z)]
    ring

end OMA.R_mo_379999_R1
