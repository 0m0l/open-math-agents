import OMAStatements.S_mo_335398
import Mathlib

open PowerSeries

namespace T335
open OMA.S_mo_335398

variable {K : Type*} [Field K] [CharZero K]

lemma schurLog_c0 (q : ℕ → K) : constantCoeff (schurLog q) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, schurLog, coeff_mk]
  simp

lemma exp_subst_c0 {g : PowerSeries K} (hg : constantCoeff g = 0) :
    coeff 0 ((exp K).subst g) = 1 := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hg), finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, hg, zero_pow hd, smul_zero]

lemma oneRow_c0 (q : ℕ → K) : coeff 0 (oneRow q) = 1 := exp_subst_c0 (schurLog_c0 q)

lemma oneRow_deriv (q : ℕ → K) :
    d⁄dX K (oneRow q) = d⁄dX K (schurLog q) * oneRow q := by
  rw [oneRow, derivative_subst (HasSubst.of_constantCoeff_zero' (schurLog_c0 q)),
    derivative_exp, mul_comm]

lemma coeff_dlog (q : ℕ → K) (b : ℕ) : coeff b (d⁄dX K (schurLog q)) = q (b + 1) := by
  rw [coeff_derivative, schurLog, coeff_mk, if_neg (Nat.succ_ne_zero b)]
  have : ((b + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero b)
  push_cast at this ⊢
  field_simp

lemma rec (q : ℕ → K) (k : ℕ) :
    coeff (k + 1) (oneRow q) * (k + 1)
      = ∑ j ∈ Finset.range (k + 1), q (j + 1) * coeff (k - j) (oneRow q) := by
  have h := congrArg (coeff k) (oneRow_deriv q)
  rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  rw [h]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [coeff_dlog]

lemma raise_iter (W : ℕ → K) (hW : ∀ m, W m ≠ 0) (f : PowerSeries K) :
    ∀ i n : ℕ, i ≤ n → coeff n ((raise W)^[i] f) = W n / W (n - i) * coeff (n - i) f := by
  intro i
  induction i with
  | zero =>
    intro n _
    simp [hW n]
  | succ i ih =>
    intro n hin
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply']
    have e : coeff (d + 1) (raise W ((raise W)^[i] f))
        = W (d + 1) / W d * coeff d ((raise W)^[i] f) := by
      simp [raise, coeff_mk]
    rw [e, ih d (by omega), show d + 1 - (i + 1) = d - i by omega]
    have := hW d
    have := hW (d - i)
    field_simp

lemma main_gen (q W : ℕ → K) (h : K) (hW : ∀ m, W m ≠ 0) (hh : h ≠ 0) :
    hEuler h (wave q W h) = raisedSum q W h (wave q W h) := by
  ext n
  rcases n with _ | k
  · simp [hEuler, raisedSum, coeff_mk]
  · rw [hEuler, coeff_C_mul, coeff_succ_X_mul, coeff_derivative, raisedSum, coeff_mk]
    have hr : ∀ j ∈ Finset.range (k + 1),
        (h * h⁻¹ ^ (j + 1)) * q (j + 1) * coeff (k + 1) ((raise W)^[j + 1] (wave q W h))
          = W (k + 1) * h * h⁻¹ ^ (k + 1) * (q (j + 1) * coeff (k - j) (oneRow q)) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [raise_iter W hW _ (j + 1) (k + 1) (by omega), show k + 1 - (j + 1) = k - j by omega,
        wave, coeff_mk]
      have hp : h⁻¹ ^ (k + 1) = h⁻¹ ^ (j + 1) * h⁻¹ ^ (k - j) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hp]
      have := hW (k - j)
      field_simp
    rw [Finset.sum_congr rfl hr, ← Finset.mul_sum, ← rec q k, wave, coeff_mk]
    ring

end T335

open OMA.S_mo_335398 in
theorem OMA.solution : type_of% @OMA.S_mo_335398.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hd : d⁄dX ℚ (schurLog (fun j : ℕ => if j = 1 then (1:ℚ) else 0)) = 1 := by
      ext b
      rw [T335.coeff_dlog, coeff_one]
      rcases b with _ | b <;> simp
    have ho : oneRow (fun j : ℕ => if j = 1 then (1:ℚ) else 0) = exp ℚ := by
      apply exp_unique_of_derivative_eq_self
      · rw [T335.oneRow_deriv, hd, one_mul]
      · rw [← coeff_zero_eq_constantCoeff_apply, T335.oneRow_c0]
    ext n
    rw [wave, coeff_mk, ho]
    simp
  · intro h
    have h1 := congrArg (coeff 1) h
    rw [hEuler, map_one, one_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_zero_X_mul,
      coeff_derivative, coeff_exp] at h1
    norm_num at h1
  · intro p f h
    have h2 := congrArg (coeff 2) h
    have e0 := T335.oneRow_c0 p
    have e1 : coeff 1 (oneRow p) = 0 := by
      have := T335.rec p 0
      simpa [p] using this
    have e2 : coeff 2 (oneRow p) * 2 = 1 := by
      have := T335.rec p 1
      simp [p, Finset.sum_range_succ, e0, e1] at this
      norm_num at this
      linarith
    simp only [f, hEuler, wave, coeff_C_mul, coeff_succ_X_mul, coeff_derivative, coeff_mk] at h2
    norm_num at h2
    rw [← coeff_zero_eq_constantCoeff_apply, e0] at h2
    linarith
  · intro h
    rw [hvar, ← map_zero (algebraMap (PowerSeries ℂ) FormalField)] at h
    exact X_ne_zero (IsFractionRing.injective (PowerSeries ℂ) FormalField h)
  · intro q w p W
    apply T335.main_gen
    · intro m h0
      rw [show W m = algebraMap (PowerSeries ℂ) FormalField
          ((PowerSeries.exp ℂ).subst (potential w m)) from rfl,
        ← map_zero (algebraMap (PowerSeries ℂ) FormalField)] at h0
      have h1 := congrArg (coeff 0) (IsFractionRing.injective (PowerSeries ℂ) FormalField h0)
      rw [T335.exp_subst_c0, map_zero] at h1
      · exact one_ne_zero h1
      · rw [← coeff_zero_eq_constantCoeff_apply, potential, coeff_mk]
        simp
    · intro h
      rw [hvar, ← map_zero (algebraMap (PowerSeries ℂ) FormalField)] at h
      exact X_ne_zero (IsFractionRing.injective (PowerSeries ℂ) FormalField h)
