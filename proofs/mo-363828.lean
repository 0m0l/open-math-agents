import OMAStatements.S_mo_363828
import Mathlib

private lemma isUnit_one_sub_of_mem_jacobson {A : Type*} [Ring A] {r : A}
    (hr : r ∈ Ring.jacobson A) : IsUnit (1 - r) := by
  have hr' : -r ∈ Ideal.jacobson (⊥ : Ideal A) := by
    rw [Ideal.jacobson_bot]
    exact (Ring.jacobson A).neg_mem hr
  obtain ⟨s, hs⟩ := Ideal.exists_mul_add_sub_mem_of_mem_jacobson (-r) hr'
  rw [Ideal.mem_bot, sub_eq_zero, neg_add_eq_sub] at hs
  have hs1 : s - 1 ∈ Ideal.jacobson (⊥ : Ideal A) := by
    rw [Ideal.jacobson_bot]
    have hsr : s - 1 = s * r := by
      have hs' : s - s * r = 1 := by
        simpa only [mul_sub, mul_one] using hs
      rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add]
      exact hs'
    rw [hsr]
    exact (Ring.jacobson A).mul_mem_left s hr
  obtain ⟨t, ht⟩ := Ideal.exists_mul_sub_mem_of_sub_one_mem_jacobson s hs1
  rw [Ideal.mem_bot, sub_eq_zero] at ht
  have hts : t = 1 - r := by
    calc t = t * 1 := (mul_one t).symm
      _ = t * (s * (1 - r)) := by rw [hs]
      _ = (t * s) * (1 - r) := (mul_assoc t s (1 - r)).symm
      _ = 1 - r := by rw [ht, one_mul]
  rw [hts] at ht
  exact ⟨⟨1 - r, s, ht, hs⟩, rfl⟩

private lemma abs_choose_half_le_one (k : ℕ) : |Ring.choose (1 / 2 : ℝ) k| ≤ 1 := by
  induction k with
  | zero =>
    rw [Ring.choose_zero_right]
    norm_num
  | succ k ih =>
    have hrec := Ring.choose_smul_choose (1 / 2 : ℝ) (Nat.le_add_right k 1)
    rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hrec
    have habs : ((k : ℝ) + 1) * |Ring.choose (1 / 2 : ℝ) (k + 1)| =
        |Ring.choose (1 / 2 : ℝ) k| * |(1 / 2 : ℝ) - k| := by
      have hkpos : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      calc ((k : ℝ) + 1) * |Ring.choose (1 / 2 : ℝ) (k + 1)|
          = |(k : ℝ) + 1| * |Ring.choose (1 / 2 : ℝ) (k + 1)| := by rw [abs_of_nonneg hkpos]
        _ = |((k : ℝ) + 1) * Ring.choose (1 / 2 : ℝ) (k + 1)| := (abs_mul _ _).symm
        _ = |Ring.choose (1 / 2 : ℝ) k * ((1 / 2 : ℝ) - k)| := by rw [hrec]
        _ = |Ring.choose (1 / 2 : ℝ) k| * |(1 / 2 : ℝ) - k| := abs_mul _ _
    have hbound : |(1 / 2 : ℝ) - k| ≤ (k : ℝ) + 1 := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    have hmul : ((k : ℝ) + 1) * |Ring.choose (1 / 2 : ℝ) (k + 1)| ≤ ((k : ℝ) + 1) * 1 := by
      rw [habs, mul_one]
      calc |Ring.choose (1 / 2 : ℝ) k| * |(1 / 2 : ℝ) - k|
          ≤ 1 * ((k : ℝ) + 1) := mul_le_mul ih hbound (abs_nonneg _) zero_le_one
        _ = (k : ℝ) + 1 := one_mul _
    exact le_of_mul_le_mul_left hmul (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_363828.main := by
  intro A _ _ _ _ _ _ hJ
  obtain ⟨x, hxJ, hx0⟩ := (Submodule.ne_bot_iff (Ring.jacobson A)).mp hJ
  refine ⟨x, hx0, fun n => ?_⟩
  let w : A := -((n : A) * (star x * x))
  have hw_mem : w ∈ Ring.jacobson A := by
    exact (Ring.jacobson A).neg_mem
      ((Ring.jacobson A).mul_mem_left (n : A) ((Ring.jacobson A).mul_mem_left (star x) hxJ))
  have hw_sa : star w = w := by
    simp only [w, star_neg, star_mul, star_star, star_natCast]
    rw [← Nat.cast_comm]
  have hsr : spectralRadius ℂ w = 0 := by
    rw [spectralRadius, ← le_zero_iff]
    refine iSup₂_le fun μ hμ => ?_
    have hμ0 : μ = 0 := by
      by_contra hne
      have hunit : IsUnit (algebraMap ℂ A μ - w) := by
        have heq : algebraMap ℂ A μ - w = algebraMap ℂ A μ * (1 - algebraMap ℂ A μ⁻¹ * w) := by
          rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul]
        rw [heq]
        exact ((isUnit_iff_ne_zero.mpr hne).map (algebraMap ℂ A)).mul
          (isUnit_one_sub_of_mem_jacobson ((Ring.jacobson A).mul_mem_left _ hw_mem))
      exact (spectrum.mem_iff.mp hμ) hunit
    simp [hμ0]
  let c : ℕ → ℝ := fun k => Ring.choose (1 / 2 : ℝ) k
  have hsum_norm : Summable (fun k : ℕ => ‖(c k : ℂ) • w ^ k‖) := by
    have htend := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius w
    rw [hsr] at htend
    have hev : ∀ᶠ k : ℕ in Filter.atTop,
        1 ≤ k ∧ ENNReal.ofReal (‖w ^ k‖ ^ (1 / (k : ℝ))) < ENNReal.ofReal (1 / 2) :=
      (Filter.eventually_ge_atTop 1).and
        (htend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2))))
    refine Summable.of_norm_bounded_eventually_nat
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)) ?_
    filter_upwards [hev] with k ⟨hk1, hlt⟩
    rw [norm_norm]
    have hlt' : ‖w ^ k‖ ^ (1 / (k : ℝ)) < 1 / 2 :=
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp hlt
    have hpow : ‖w ^ k‖ ≤ (1 / 2 : ℝ) ^ k := by
      have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 : (‖w ^ k‖ ^ (1 / (k : ℝ))) ^ k = ‖w ^ k‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hkpos,
          Real.rpow_one]
      rw [← h1]
      exact pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hlt'.le k
    calc ‖(c k : ℂ) • w ^ k‖
        ≤ ‖(c k : ℂ)‖ * ‖w ^ k‖ := NormedAlgebra.norm_smul_le _ _
      _ = |c k| * ‖w ^ k‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 1 * (1 / 2 : ℝ) ^ k :=
        mul_le_mul (abs_choose_half_le_one k) hpow (norm_nonneg _) zero_le_one
      _ = (1 / 2 : ℝ) ^ k := one_mul _
  let b : A := ∑' k : ℕ, (c k : ℂ) • w ^ k
  have hb_sa : star b = b := by
    change star (∑' k : ℕ, (c k : ℂ) • w ^ k) = ∑' k : ℕ, (c k : ℂ) • w ^ k
    rw [tsum_star]
    congr 1
    ext k
    simp only [star_smul, star_pow, Complex.star_def, Complex.conj_ofReal, hw_sa]
  have hbb : b * b = 1 + w := by
    change (∑' k : ℕ, (c k : ℂ) • w ^ k) * (∑' k : ℕ, (c k : ℂ) • w ^ k) = 1 + w
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsum_norm hsum_norm]
    have hterm : ∀ m : ℕ,
        ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m,
          ((c kl.1 : ℂ) • w ^ kl.1) * ((c kl.2 : ℂ) • w ^ kl.2) =
        ((Nat.choose 1 m : ℝ) : ℂ) • w ^ m := by
      intro m
      have h1 :
          ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m,
            ((c kl.1 : ℂ) • w ^ kl.1) * ((c kl.2 : ℂ) • w ^ kl.2) =
          ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m, ((c kl.1 * c kl.2 : ℝ) : ℂ) • w ^ m := by
        refine Finset.sum_congr rfl fun kl hkl => ?_
        rw [smul_mul_smul_comm, ← Complex.ofReal_mul, ← pow_add,
          Finset.HasAntidiagonal.mem_antidiagonal.mp hkl]
      rw [h1, ← Finset.sum_smul, ← Complex.ofReal_sum]
      have h2 : ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m, c kl.1 * c kl.2 =
          (Nat.choose 1 m : ℝ) := by
        have hv := Ring.add_choose_eq (r := (1 / 2 : ℝ)) (s := (1 / 2 : ℝ)) m (Commute.refl _)
        rw [add_halves] at hv
        dsimp only [c]
        rw [← hv]
        simpa only [Nat.cast_one] using Ring.choose_natCast (R := ℝ) 1 m
      rw [h2]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := Finset.range 2)]
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, Complex.ofReal_one,
        one_smul, pow_zero, pow_one]
    · intro m hm
      rw [Finset.mem_range, not_lt] at hm
      rw [Nat.choose_eq_zero_of_lt (by omega : 1 < m)]
      simp
  refine ⟨1, fun _ => b, ?_⟩
  simp only [Fin.sum_univ_one, hb_sa, hbb, w, sub_eq_add_neg]
