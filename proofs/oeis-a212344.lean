import OMAStatements.S_oeis_a212344
namespace OMA.P_oeis_a212344

open OMA.S_oeis_a212344

open PowerSeries

/-- Hypergeometric coefficients `c(k, n) = ((k + 1/2)_n / (k + 2)_n) * 4^n`
of `2F1(k + 1/2, 1; k + 2; 4*x)`. -/
private def hcoeff (k : ℕ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => hcoeff k n * (2 * ((2 * k + 2 * n + 1 : ℕ) : ℚ) / ((k + n + 2 : ℕ) : ℚ))

/-- The formal power series `F(k) = 2F1(k + 1/2, 1; k + 2; 4*x)`. -/
private def F21 (k : ℕ) : PowerSeries ℚ :=
  mk (hcoeff k)

private lemma F21_coeff0 (k : ℕ) : coeff 0 (F21 k) = 1 := by
  simp [F21, hcoeff]

private lemma F21_isUnit (k : ℕ) : IsUnit (F21 k) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff, F21_coeff0]
  exact isUnit_one

private noncomputable def invF21 (k : ℕ) : PowerSeries ℚ :=
  (((F21_isUnit k).unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)

private lemma F21_mul_invF21 (k : ℕ) : F21 k * invF21 k = 1 := by
  change ((F21_isUnit k).unit : PowerSeries ℚ) *
    (((F21_isUnit k).unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) = 1
  exact Units.mul_inv (F21_isUnit k).unit

/-- Shift relation between `hcoeff (k+1) n` and `hcoeff k (n+1)`. -/
private lemma hcoeff_shift (k n : ℕ) :
    hcoeff k (n + 1) =
      (2 * (2 * (k : ℚ) + 1) / ((k : ℚ) + 2)) * hcoeff (k + 1) n := by
  induction n with
  | zero =>
      simp only [hcoeff, one_mul, mul_one]
      push_cast; ring
  | succ n ih =>
      change hcoeff k (n + 1) * (2 * ((2 * k + 2 * (n + 1) + 1 : ℕ) : ℚ) / ((k + (n + 1) + 2 : ℕ) : ℚ)) =
        (2 * (2 * (k : ℚ) + 1) / ((k : ℚ) + 2)) *
          (hcoeff (k + 1) n * (2 * ((2 * (k + 1) + 2 * n + 1 : ℕ) : ℚ) / ((k + 1 + n + 2 : ℕ) : ℚ)))
      rw [ih]
      have h1 : ((2 * (k + 1) + 2 * n + 1 : ℕ) : ℚ) = ((2 * k + 2 * (n + 1) + 1 : ℕ) : ℚ) := by
        congr 1; omega
      have h2 : ((k + 1 + n + 2 : ℕ) : ℚ) = ((k + (n + 1) + 2 : ℕ) : ℚ) := by
        congr 1; omega
      rw [h1, h2]; ring

/-- Contiguous relation on `hcoeff`. -/
private lemma hcoeff_contiguous (k n : ℕ) :
    ((k : ℚ) + 2) * ((k : ℚ) + 3) * hcoeff k (n + 1) =
      ((k : ℚ) + 2) * ((k : ℚ) + 3) * hcoeff (k + 1) (n + 1) +
      2 * (2 * (k : ℚ) + 1) * ((k : ℚ) + 3) * hcoeff (k + 1) n -
      2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3) * hcoeff (k + 2) n := by
  have h1 := hcoeff_shift k n
  have h2 := hcoeff_shift (k + 1) n
  have hk2 : ((k : ℚ) + 2) ≠ 0 := by positivity
  have hk3 : ((k : ℚ) + 3) ≠ 0 := by positivity
  have h1' : ((k : ℚ) + 2) * hcoeff k (n + 1) = 2 * (2 * (k : ℚ) + 1) * hcoeff (k + 1) n := by
    rw [h1]; field_simp [hk2]
  have h2' : ((k : ℚ) + 3) * hcoeff (k + 1) (n + 1) =
      2 * (2 * (k : ℚ) + 3) * hcoeff (k + 2) n := by
    rw [h2]
    have hc1 : (2 * ((k + 1 : ℕ) : ℚ) + 1) = 2 * (k : ℚ) + 3 := by push_cast; ring
    have hc2 : (((k + 1 : ℕ) : ℚ) + 2) = (k : ℚ) + 3 := by push_cast; ring
    rw [hc1, hc2]; field_simp [hk3]
  calc ((k : ℚ) + 2) * ((k : ℚ) + 3) * hcoeff k (n + 1)
      = ((k : ℚ) + 3) * (((k : ℚ) + 2) * hcoeff k (n + 1)) := by ring
    _ = ((k : ℚ) + 3) * (2 * (2 * (k : ℚ) + 1) * hcoeff (k + 1) n) := by rw [h1']
    _ = ((k : ℚ) + 2) * (2 * (2 * (k : ℚ) + 3) * hcoeff (k + 2) n) +
        2 * (2 * (k : ℚ) + 1) * ((k : ℚ) + 3) * hcoeff (k + 1) n -
        2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3) * hcoeff (k + 2) n := by ring
    _ = ((k : ℚ) + 2) * (((k : ℚ) + 3) * hcoeff (k + 1) (n + 1)) +
        2 * (2 * (k : ℚ) + 1) * ((k : ℚ) + 3) * hcoeff (k + 1) n -
        2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3) * hcoeff (k + 2) n := by rw [← h2']
    _ = ((k : ℚ) + 2) * ((k : ℚ) + 3) * hcoeff (k + 1) (n + 1) +
        2 * (2 * (k : ℚ) + 1) * ((k : ℚ) + 3) * hcoeff (k + 1) n -
        2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3) * hcoeff (k + 2) n := by ring

/-- Power series contiguous identity for `F21`. -/
private lemma F21_contiguous (k : ℕ) :
    C (((k : ℚ) + 2) * ((k : ℚ) + 3)) * F21 k =
      (C ((k : ℚ) + 2) + C (2 * (2 * (k : ℚ) + 1)) * X) *
        (C ((k : ℚ) + 3) * F21 (k + 1)) -
      C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X * F21 (k + 2) := by
  apply ext; intro n
  cases n with
  | zero =>
      conv_rhs => rw [add_mul]
      rw [map_sub, map_add]
      simp only [mul_assoc, coeff_C_mul, coeff_zero_X_mul, F21_coeff0]
      ring
  | succ n =>
      have hL : coeff (n + 1)
          (C (((k : ℚ) + 2) * ((k : ℚ) + 3)) * F21 k) =
          ((k : ℚ) + 2) * ((k : ℚ) + 3) * hcoeff k (n + 1) := by
        rw [coeff_C_mul]; simp [F21]
      have hR1 : coeff (n + 1)
          (C ((k : ℚ) + 2) * (C ((k : ℚ) + 3) * F21 (k + 1))) =
          ((k : ℚ) + 2) * ((k : ℚ) + 3) * hcoeff (k + 1) (n + 1) := by
        rw [coeff_C_mul, coeff_C_mul]; simp [F21]; ring
      have hR2 : coeff (n + 1)
          (C (2 * (2 * (k : ℚ) + 1)) * X *
            (C ((k : ℚ) + 3) * F21 (k + 1))) =
          2 * (2 * (k : ℚ) + 1) * ((k : ℚ) + 3) * hcoeff (k + 1) n := by
        rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul,
            coeff_C_mul]
        simp [F21]; ring
      have hR3 : coeff (n + 1)
          (C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X * F21 (k + 2)) =
          2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3) * hcoeff (k + 2) n := by
        rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul]
        simp [F21]
      conv_rhs => rw [add_mul]
      rw [map_sub, map_add, hL, hR1, hR2, hR3]
      exact hcoeff_contiguous k n

/-- Explicit solution `T_sol k = (k + 2) * F21 k / F21 (k + 1)`. -/
private noncomputable def T_sol (k : ℕ) : PowerSeries ℚ :=
  C ((k : ℚ) + 2) * F21 k * invF21 (k + 1)

private lemma T_sol_coeff0 (k : ℕ) : coeff 0 (T_sol k) = (k : ℚ) + 2 := by
  have hinv0 : coeff 0 (invF21 (k + 1)) = 1 := by
    have h0 := congrArg (coeff 0) (F21_mul_invF21 (k + 1))
    rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
        F21_coeff0, one_mul, coeff_one, if_pos rfl] at h0
    exact h0
  rw [T_sol, coeff_zero_eq_constantCoeff, map_mul, map_mul,
      constantCoeff_C, ← coeff_zero_eq_constantCoeff,
      F21_coeff0, hinv0]
  ring

private lemma T_sol_isCF : IsCF212344 T_sol := by
  intro k
  refine ⟨T_sol_coeff0 k, ?_⟩
  have hcontig := F21_contiguous k
  have hmul := congrArg (· * invF21 (k + 2)) hcontig
  have hL : T_sol k * T_sol (k + 1) =
      C (((k : ℚ) + 2) * ((k : ℚ) + 3)) * F21 k * invF21 (k + 2) := by
    rw [T_sol, T_sol]
    have hc : (((k + 1 : ℕ) : ℚ) + 2) = (k : ℚ) + 3 := by push_cast; ring
    rw [hc]
    calc C ((k : ℚ) + 2) * F21 k * invF21 (k + 1) *
          (C ((k : ℚ) + 3) * F21 (k + 1) * invF21 (k + 2))
        = (C ((k : ℚ) + 2) * C ((k : ℚ) + 3)) * F21 k *
            (F21 (k + 1) * invF21 (k + 1)) * invF21 (k + 2) := by ring
      _ = C (((k : ℚ) + 2) * ((k : ℚ) + 3)) * F21 k * 1 * invF21 (k + 2) := by
            rw [← map_mul, F21_mul_invF21]
      _ = C (((k : ℚ) + 2) * ((k : ℚ) + 3)) * F21 k * invF21 (k + 2) := by ring
  rw [hL, hmul]
  have hR1 : C ((k : ℚ) + 3) * F21 (k + 1) * invF21 (k + 2) = T_sol (k + 1) := by
    rw [T_sol]
    have hc : (((k + 1 : ℕ) : ℚ) + 2) = (k : ℚ) + 3 := by push_cast; ring
    rw [hc]
  calc ((C ((k : ℚ) + 2) + C (2 * (2 * (k : ℚ) + 1)) * X) *
          (C ((k : ℚ) + 3) * F21 (k + 1)) -
        C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X * F21 (k + 2)) *
          invF21 (k + 2)
      = (C ((k : ℚ) + 2) + C (2 * (2 * (k : ℚ) + 1)) * X) *
          (C ((k : ℚ) + 3) * F21 (k + 1) * invF21 (k + 2)) -
        C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X *
          (F21 (k + 2) * invF21 (k + 2)) := by ring
    _ = (C ((k : ℚ) + 2) + C (2 * (2 * (k : ℚ) + 1)) * X) *
          T_sol (k + 1) -
        C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X := by
          rw [hR1, F21_mul_invF21, mul_one]

/-- Uniqueness of `IsCF212344`. -/
private lemma cf_unique {T1 T2 : ℕ → PowerSeries ℚ}
    (h1 : IsCF212344 T1) (h2 : IsCF212344 T2) :
    ∀ n k, coeff n (T1 k) = coeff n (T2 k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro k
      cases n with
      | zero =>
          rw [(h1 k).1, (h2 k).1]
      | succ n =>
          have hdiff : ∀ T : ℕ → PowerSeries ℚ, IsCF212344 T →
              (T k - C ((k : ℚ) + 2)) * T (k + 1) =
                X * (C (2 * (2 * (k : ℚ) + 1)) * T (k + 1) -
                  C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3))) := by
            intro T hT
            have h := (hT k).2
            calc (T k - C ((k : ℚ) + 2)) * T (k + 1)
                = T k * T (k + 1) - C ((k : ℚ) + 2) * T (k + 1) := by ring
              _ = (C ((k : ℚ) + 2) + C (2 * (2 * (k : ℚ) + 1)) * X) *
                    T (k + 1) -
                  C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3)) * X -
                  C ((k : ℚ) + 2) * T (k + 1) := by rw [h]
              _ = X * (C (2 * (2 * (k : ℚ) + 1)) * T (k + 1) -
                    C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3))) := by ring
          have hc1 := congrArg (coeff (n + 1)) (hdiff T1 h1)
          have hc2 := congrArg (coeff (n + 1)) (hdiff T2 h2)
          rw [coeff_succ_X_mul, map_sub, coeff_C_mul] at hc1 hc2
          have hrhs : 2 * (2 * (k : ℚ) + 1) * coeff n (T1 (k + 1)) -
                coeff n (C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3))) =
              2 * (2 * (k : ℚ) + 1) * coeff n (T2 (k + 1)) -
                coeff n (C (2 * ((k : ℚ) + 2) * (2 * (k : ℚ) + 3))) := by
            rw [ih n (Nat.lt_succ_self n) (k + 1)]
          have hlhs : coeff (n + 1) ((T1 k - C ((k : ℚ) + 2)) * T1 (k + 1)) =
              coeff (n + 1) ((T2 k - C ((k : ℚ) + 2)) * T2 (k + 1)) := by
            rw [hc1, hc2, hrhs]
          have hsplit : ∀ T : ℕ → PowerSeries ℚ, IsCF212344 T →
              coeff (n + 1) ((T k - C ((k : ℚ) + 2)) * T (k + 1)) =
                coeff (n + 1) (T k) * ((k : ℚ) + 3) +
                ∑ i ∈ Finset.range n,
                  coeff (i + 1) (T k) * coeff (n - i) (T (k + 1)) := by
            intro T hT
            rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                  (fun i j => coeff i (T k - C ((k : ℚ) + 2)) *
                    coeff j (T (k + 1))) (n + 1),
                Finset.sum_range_succ, Finset.sum_range_succ', Nat.sub_self]
            have h0 : coeff 0 (T k - C ((k : ℚ) + 2)) = 0 := by
              rw [map_sub, (hT k).1, coeff_zero_C, sub_self]
            have hlast : coeff (n + 1) (T k - C ((k : ℚ) + 2)) *
                coeff 0 (T (k + 1)) = coeff (n + 1) (T k) * ((k : ℚ) + 3) := by
              rw [map_sub, coeff_C, if_neg (Nat.succ_ne_zero n), sub_zero, (hT (k + 1)).1]
              push_cast; ring
            rw [h0, zero_mul, add_zero, hlast, add_comm]
            congr 1
            apply Finset.sum_congr rfl; intro i _
            rw [map_sub, coeff_C, if_neg (Nat.succ_ne_zero i), sub_zero]
            have hsub : n + 1 - (i + 1) = n - i := by omega
            rw [hsub]
          rw [hsplit T1 h1, hsplit T2 h2] at hlhs
          have hsum_eq :
              ∑ i ∈ Finset.range n,
                coeff (i + 1) (T1 k) * coeff (n - i) (T1 (k + 1)) =
              ∑ i ∈ Finset.range n,
                coeff (i + 1) (T2 k) * coeff (n - i) (T2 (k + 1)) := by
            apply Finset.sum_congr rfl; intro i hi
            have hi' : i < n := Finset.mem_range.mp hi
            rw [ih (i + 1) (by omega) k, ih (n - i) (by omega) (k + 1)]
          rw [hsum_eq] at hlhs
          have hk3 : ((k : ℚ) + 3) ≠ 0 := by positivity
          exact mul_right_cancel₀ hk3 (add_right_cancel hlhs)

/-- `hcoeff 0 n = centralBinom n / (n + 1)`. -/
private lemma hcoeff_zero_eq_centralBinom (n : ℕ) :
    hcoeff 0 n = (Nat.centralBinom n : ℚ) / ((n : ℚ) + 1) := by
  induction n with
  | zero => simp [hcoeff, Nat.centralBinom_zero]
  | succ n ih =>
      simp only [hcoeff, ih]
      have hcb : (n + 1) * Nat.centralBinom (n + 1) = 2 * (2 * n + 1) * Nat.centralBinom n := by
        have h1 : Nat.centralBinom (n + 1) * Nat.factorial (n + 1) * Nat.factorial (n + 1) =
            Nat.factorial (2 * n + 2) := by
          have := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * (n + 1) by omega)
          rw [show 2 * (n + 1) - (n + 1) = n + 1 by omega] at this
          rw [show 2 * n + 2 = 2 * (n + 1) by omega]
          simpa [Nat.centralBinom] using this
        have h2 : Nat.centralBinom n * Nat.factorial n * Nat.factorial n = Nat.factorial (2 * n) := by
          have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
          rw [show 2 * n - n = n by omega] at this
          simpa [Nat.centralBinom] using this
        have h3 : Nat.factorial (2 * n + 2) = (2 * n + 2) * (2 * n + 1) * Nat.factorial (2 * n) := by
          rw [Nat.factorial_succ, Nat.factorial_succ]; ring
        have h4 : Nat.factorial (n + 1) = (n + 1) * Nat.factorial n := Nat.factorial_succ n
        have hpos : (n + 1) * Nat.factorial n * Nat.factorial n ≠ 0 := by
          positivity
        have hmul : ((n + 1) * Nat.centralBinom (n + 1)) * ((n + 1) * Nat.factorial n * Nat.factorial n) =
            (2 * (2 * n + 1) * Nat.centralBinom n) * ((n + 1) * Nat.factorial n * Nat.factorial n) := by
          calc ((n + 1) * Nat.centralBinom (n + 1)) * ((n + 1) * Nat.factorial n * Nat.factorial n)
              = Nat.centralBinom (n + 1) * ((n + 1) * Nat.factorial n) * ((n + 1) * Nat.factorial n) := by ring
            _ = Nat.centralBinom (n + 1) * Nat.factorial (n + 1) * Nat.factorial (n + 1) := by rw [← h4]
            _ = (2 * n + 2) * (2 * n + 1) * Nat.factorial (2 * n) := by rw [h1, h3]
            _ = (2 * n + 2) * (2 * n + 1) * (Nat.centralBinom n * Nat.factorial n * Nat.factorial n) := by rw [h2]
            _ = (2 * (2 * n + 1) * Nat.centralBinom n) * ((n + 1) * Nat.factorial n * Nat.factorial n) := by ring
        exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hpos) hmul
      have hcbQ : ((n : ℚ) + 1) * (Nat.centralBinom (n + 1) : ℚ) =
          2 * (2 * (n : ℚ) + 1) * (Nat.centralBinom n : ℚ) := by
        exact_mod_cast hcb
      have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
      have hn2 : ((n : ℚ) + 2) ≠ 0 := by positivity
      have h1 : ((2 * 0 + 2 * n + 1 : ℕ) : ℚ) = 2 * (n : ℚ) + 1 := by push_cast; ring
      have h2 : ((0 + n + 2 : ℕ) : ℚ) = (n : ℚ) + 2 := by push_cast; ring
      have h3 : (((n + 1 : ℕ) : ℚ) + 1) = (n : ℚ) + 2 := by push_cast; ring
      rw [h1, h2, h3]
      field_simp [hn1, hn2]
      linarith

/-- Catalan generating function satisfies `X * F21 0 ^ 2 - F21 0 + 1 = 0`, proved via
the first-order ODE `(1 - 4*X) * S' = -2 * S` for `S = 1 - 2*X*F21 0`. -/
private lemma F21_zero_quad :
    X * F21 0 ^ 2 - F21 0 + 1 = 0 := by
  let S : PowerSeries ℚ := 1 - C 2 * X * F21 0
  have hS0 : coeff 0 S = 1 := by
    simp [S]
  have hODE : (1 - C 4 * X) * derivative ℚ S =
      -(C 2 * S) := by
    apply ext; intro n
    have hcoeff_S : ∀ m, coeff m S =
        if m = 0 then 1 else -2 * hcoeff 0 (m - 1) := by
      intro m
      cases m with
      | zero => simp [S]
      | succ m =>
          dsimp only [S]
          rw [map_sub, coeff_one, if_neg (Nat.succ_ne_zero m), zero_sub,
              mul_assoc, coeff_C_mul, coeff_succ_X_mul]
          simp [F21]
    rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, map_neg,
        coeff_C_mul]
    cases n with
    | zero =>
        rw [coeff_zero_X_mul, coeff_derivative, hcoeff_S 1, hcoeff_S 0]
        simp [hcoeff]
    | succ n =>
        rw [coeff_succ_X_mul, coeff_derivative,
            coeff_derivative, hcoeff_S (n + 2), hcoeff_S (n + 1)]
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        rw [show n + 2 - 1 = n + 1 by omega]
        have hrec : hcoeff 0 (n + 1) = hcoeff 0 n * (2 * ((2 * n + 1 : ℕ) : ℚ) / ((n + 2 : ℕ) : ℚ)) := by
          simp [hcoeff]
        have hn2 : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [hrec]
        push_cast
        field_simp [hn2]
        ring
  -- Let D = S^2 - (1 - 4*X). Then D(0) = 0 and (1 - 4*X) * D' = -4 * D.
  let D : PowerSeries ℚ := S ^ 2 - (1 - C 4 * X)
  have hD_ode : (1 - C 4 * X) * derivative ℚ D =
      -(C 4 * D) := by
    have hd14 : derivative ℚ (1 - C 4 * X) =
        -(C 4) := by
      rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz,
          derivative_C, derivative_X]
      simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_sub]
    have hdD : derivative ℚ D =
        C 2 * S * derivative ℚ S + C 4 := by
      change derivative ℚ (S ^ 2 - (1 - C 4 * X)) = _
      rw [map_sub, Derivation.leibniz_pow, hd14]
      simp only [Nat.cast_ofNat, smul_eq_mul, nsmul_eq_mul, sub_neg_eq_add]
      have hC2 : (2 : PowerSeries ℚ) = C 2 := rfl
      rw [hC2]; ring
    rw [hdD]
    calc (1 - C 4 * X) *
          (C 2 * S * derivative ℚ S + C 4)
        = C 2 * S * ((1 - C 4 * X) * derivative ℚ S) +
            C 4 * (1 - C 4 * X) := by ring
      _ = C 2 * S * (-(C 2 * S)) +
            C 4 * (1 - C 4 * X) := by rw [hODE]
      _ = -(C 4 * (S ^ 2 - (1 - C 4 * X))) := by
            have h22 : C (2 : ℚ) * C 2 = C 4 := by
              rw [← map_mul]; norm_num
            ring_nf
            have h22' : C (2 : ℚ) ^ 2 = C 4 := by
              rw [← map_pow]; norm_num
            rw [h22']; ring
      _ = -(C 4 * D) := rfl
  have hD_zero : ∀ n, coeff n D = 0 := by
    intro n
    induction n with
    | zero =>
        dsimp only [D]
        rw [map_sub, sq, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
            hS0, map_sub, coeff_one, if_pos rfl, coeff_C_mul,
            coeff_zero_X]
        norm_num
    | succ n ih =>
        have hc := congrArg (coeff n) hD_ode
        rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, map_neg,
            coeff_C_mul, ih, mul_zero, neg_zero] at hc
        cases n with
        | zero =>
            rw [coeff_zero_X_mul, mul_zero, sub_zero, coeff_derivative] at hc
            simpa using hc
        | succ n =>
            rw [coeff_succ_X_mul, coeff_derivative,
                coeff_derivative, ih, zero_mul, mul_zero, sub_zero] at hc
            have hne : ((n + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
            exact (mul_eq_zero.mp hc).resolve_right hne
  have hD0 : D = 0 := ext hD_zero
  have h4X : C 4 * X * (X * F21 0 ^ 2 - F21 0 + 1) = 0 := by
    have h4eq : C 4 * X * (X * F21 0 ^ 2 - F21 0 + 1) = D := by
      dsimp only [D, S]
      have h4 : C (4 : ℚ) = C 2 * C 2 := by
        rw [← map_mul]; norm_num
      have h2 : (2 : PowerSeries ℚ) = C 2 := rfl
      rw [h4, ← h2]
      ring
    rw [h4eq, hD0]
  apply ext; intro n
  have hc := congrArg (coeff (n + 1)) h4X
  rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul, map_zero] at hc
  have h4ne : (4 : ℚ) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp hc).resolve_left h4ne

/-- `F21 1 = F21 0 ^ 2`. -/
private lemma F21_one_eq_sq : F21 1 = F21 0 ^ 2 := by
  have hX : X * F21 1 = F21 0 - 1 := by
    apply ext; intro n
    cases n with
    | zero =>
        rw [coeff_zero_X_mul, map_sub, F21_coeff0, coeff_one,
            if_pos rfl, sub_self]
    | succ n =>
        rw [coeff_succ_X_mul, map_sub, coeff_one,
            if_neg (Nat.succ_ne_zero n), sub_zero]
        simp only [F21, coeff_mk]
        have h := hcoeff_shift 0 n
        norm_num at h
        exact h.symm
  have hX2 : X * F21 0 ^ 2 = F21 0 - 1 := by
    have h := F21_zero_quad
    calc X * F21 0 ^ 2
        = (X * F21 0 ^ 2 - F21 0 + 1) + (F21 0 - 1) := by ring
      _ = 0 + (F21 0 - 1) := by rw [h]
      _ = F21 0 - 1 := zero_add _
  have heq : X * F21 1 = X * F21 0 ^ 2 := by rw [hX, hX2]
  apply ext; intro n
  have hc := congrArg (coeff (n + 1)) heq
  rw [coeff_succ_X_mul, coeff_succ_X_mul] at hc
  exact hc

end OMA.P_oeis_a212344

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a212344.main := by
  intro T A hT hAT
  have hT0 : T 0 = OMA.P_oeis_a212344.T_sol 0 := by
    apply ext; intro n
    exact OMA.P_oeis_a212344.cf_unique hT OMA.P_oeis_a212344.T_sol_isCF n 0
  have h5F0 : C 5 * OMA.P_oeis_a212344.F21 0 * T 0 = C 10 := by
    rw [hT0, OMA.P_oeis_a212344.T_sol]
    calc C 5 * OMA.P_oeis_a212344.F21 0 *
          (C (((0 : ℕ) : ℚ) + 2) * OMA.P_oeis_a212344.F21 0 * OMA.P_oeis_a212344.invF21 1)
        = (C (5 : ℚ) * C 2) *
            (OMA.P_oeis_a212344.F21 0 ^ 2 * OMA.P_oeis_a212344.invF21 1) := by
            push_cast; ring
      _ = C 10 * (OMA.P_oeis_a212344.F21 1 * OMA.P_oeis_a212344.invF21 1) := by
            rw [← map_mul, OMA.P_oeis_a212344.F21_one_eq_sq]; norm_num
      _ = C 10 := by rw [OMA.P_oeis_a212344.F21_mul_invF21, mul_one]
  have hT0_unit : IsUnit (T 0) := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff, (hT 0).1]
    norm_num
  have hA : A = C 5 * OMA.P_oeis_a212344.F21 0 := by
    have hsub : (A - C 5 * OMA.P_oeis_a212344.F21 0) * T 0 = 0 := by
      rw [sub_mul, hAT, h5F0, sub_self]
    exact sub_eq_zero.mp (hT0_unit.mul_left_eq_zero.mp hsub)
  refine ⟨?_, ?_⟩
  · rw [hA]
    apply ext; intro n
    rw [coeff_C_mul, coeff_mk]
    simp only [OMA.P_oeis_a212344.F21, coeff_mk,
      OMA.P_oeis_a212344.hcoeff_zero_eq_centralBinom]
    ring
  · rw [hA]
    have hq := OMA.P_oeis_a212344.F21_zero_quad
    calc X * (C 5 * OMA.P_oeis_a212344.F21 0) ^ 2 -
          C 5 * (C 5 * OMA.P_oeis_a212344.F21 0) + C 25
        = C 25 * (X * OMA.P_oeis_a212344.F21 0 ^ 2 -
            OMA.P_oeis_a212344.F21 0 + 1) := by
            have h25 : (C (5 : ℚ)) ^ 2 = C 25 := by
              rw [← map_pow]; norm_num
            ring_nf
            rw [h25]
            ring
      _ = 0 := by rw [hq, mul_zero]
