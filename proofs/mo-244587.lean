import OMAStatements.S_mo_244587
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_244587.main := by
  refine ⟨?_, ?_⟩
  · -- 1. Char 0: H^1 = 0 (surjective) and H^0 = k (constants)
    intro k _ _
    constructor
    · intro g
      refine ⟨∑ i ∈ g.support, Polynomial.C (g.coeff i / ((i + 1 : ℕ) : k)) * Polynomial.X ^ (i + 1), ?_⟩
      rw [map_sum]
      conv_rhs => rw [g.as_sum_support_C_mul_X_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : ((i + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel, div_mul_cancel₀ _ hi]
    · intro f
      constructor
      · intro h0
        refine ⟨f.coeff 0, ?_⟩
        ext n
        cases n with
        | zero => simp
        | succ m =>
          have hc := congrArg (fun q : Polynomial k ↦ q.coeff m) h0
          simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
          have hne : ((m : k) + 1) ≠ 0 := by
            simpa [Nat.cast_succ] using (Nat.cast_ne_zero.mpr (by omega : m + 1 ≠ 0) : ((m + 1 : ℕ) : k) ≠ 0)
          rw [Polynomial.coeff_C_succ]
          exact (mul_eq_zero.mp hc).resolve_right hne
      · rintro ⟨c, rfl⟩; simp
  · -- 2. Char p > 0: ker d = k[X^p] and coker d both infinite-dimensional
    intro k _ p _ hp
    have hker : ∀ f : Polynomial k, f.derivative = 0 ↔ ∀ m : ℕ, ¬ (p ∣ m) → f.coeff m = 0 := by
      intro f
      constructor
      · intro h0 m hnd
        cases m with
        | zero => exact absurd (dvd_zero p) hnd
        | succ r =>
          have hc := congrArg (fun q : Polynomial k ↦ q.coeff r) h0
          simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
          have hne : ((r : k) + 1) ≠ 0 := by
            intro hz
            have hcast : ((r + 1 : ℕ) : k) = 0 := by simpa [Nat.cast_succ] using hz
            exact hnd ((CharP.cast_eq_zero_iff k p (r + 1)).mp hcast)
          exact (mul_eq_zero.mp hc).resolve_right hne
      · intro hcoeff
        ext r
        simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero]
        by_cases hd : p ∣ r + 1
        · have h0 : ((r : k) + 1) = 0 := by
            simpa [Nat.cast_succ] using (CharP.cast_eq_zero_iff k p (r + 1)).mpr hd
          rw [h0, mul_zero]
        · rw [hcoeff (r + 1) hd, zero_mul]
    have hcoker : ∀ f : Polynomial k, ∀ n : ℕ, f.derivative.coeff (p * n + (p - 1)) = 0 := by
      intro f n
      rw [Polynomial.coeff_derivative]
      have hsucc : p * n + (p - 1) + 1 = p * (n + 1) := by rw [mul_add, mul_one]; have := hp.pos; omega
      have h0 : (((p * n + (p - 1) : ℕ) : k) + 1) = 0 := by
        have : ((p * n + (p - 1) + 1 : ℕ) : k) = 0 := by
          rw [hsucc, Nat.cast_mul, CharP.cast_eq_zero k p, zero_mul]
        simpa [Nat.cast_add, Nat.cast_one] using this
      rw [h0, mul_zero]
    refine ⟨hker, hcoker, ?_, ?_⟩
    · -- H^0 basis {X^{pn}} is linearly independent
      rw [linearIndependent_iff']
      intro s g hsum i hi
      have hpoly : ∑ j ∈ s, g j • (Polynomial.X ^ (p * j) : Polynomial k) = 0 := by
        have hv := congrArg Subtype.val hsum
        simpa [AddSubmonoidClass.coe_finsetSum] using hv
      have hc := congrArg (fun q : Polynomial k ↦ q.coeff (p * i)) hpoly
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff] at hc
      have hpick : ∀ j ∈ s,
          (g j • (Polynomial.X ^ (p * j) : Polynomial k)).coeff (p * i) =
          if j = i then g i else 0 := fun j _ ↦ by
        rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow, smul_eq_mul]
        by_cases hji : j = i
        · subst hji; simp
        · have hne : p * i ≠ p * j := by
            have := hp.pos; intro h; exact hji (Nat.eq_of_mul_eq_mul_left this h).symm
          simp [hji, Ne.symm hji, hp.ne_zero]
      rw [Finset.sum_congr rfl hpick, Finset.sum_ite_eq' s i] at hc
      simpa [hi] using hc
    · -- H^1 family {[X^{pn + p - 1}]} is linearly independent
      rw [linearIndependent_iff']
      intro s g hsum i hi
      have hmem : ∑ j ∈ s, g j • (Polynomial.X ^ (p * j + (p - 1)) : Polynomial k) ∈
          LinearMap.range (Polynomial.derivative : Polynomial k →ₗ[k] Polynomial k) := by
        have hq : Submodule.Quotient.mk (p := LinearMap.range (Polynomial.derivative : Polynomial k →ₗ[k] Polynomial k))
            (∑ j ∈ s, g j • (Polynomial.X ^ (p * j + (p - 1)) : Polynomial k)) = 0 := by
          change (LinearMap.range (Polynomial.derivative : Polynomial k →ₗ[k] Polynomial k)).mkQ _ = 0
          rw [map_sum]
          simpa [map_smul] using hsum
        exact (Submodule.Quotient.mk_eq_zero _).mp hq
      obtain ⟨f, hf⟩ := hmem
      have hc := congrArg (fun q : Polynomial k ↦ q.coeff (p * i + (p - 1))) hf
      rw [hcoker f i, Polynomial.finsetSum_coeff] at hc
      have hpick : ∀ j ∈ s,
          (g j • (Polynomial.X ^ (p * j + (p - 1)) : Polynomial k)).coeff (p * i + (p - 1)) =
          if j = i then g i else 0 := fun j _ ↦ by
        rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow, smul_eq_mul]
        by_cases hji : j = i
        · subst hji; simp
        · have hne : p * i + (p - 1) ≠ p * j + (p - 1) := by
            have := hp.pos; intro h; exact hji (Nat.eq_of_mul_eq_mul_left this (by omega)).symm
          simp [hji, Ne.symm hji, hp.ne_zero]
      rw [Finset.sum_congr rfl hpick, Finset.sum_ite_eq' s i] at hc
      simpa [hi] using hc.symm
