import OMAReductions.R_mo_164129_R2

/-!
# Proof of H1 for Shallit's Pierce expansion bound

-- Credit: @bigdegenenergy

We prove `OMA.R_mo_164129_R2.H1` with constant `C = 2` using scaling invariance
`P(a, b) = P(a / gcd(a, b), b / gcd(a, b))` and Shallit's 1986 bound
`P(n, m) ≤ 2 * Nat.sqrt n` for `1 ≤ m < n`.
-/

namespace OMA.P_mo_164129_R2_H1

open OMA.S_mo_164129

/-- The Pierce step count never exceeds the starting remainder. -/
lemma P_le_self (n m : ℕ) : P n m ≤ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [P]
    by_cases hm : m = 0
    · simp [hm]
    · rw [dif_neg hm]
      have hlt : n % m < m := Nat.mod_lt n (Nat.pos_of_ne_zero hm)
      have hih : P n (n % m) ≤ n % m := ih (n % m) hlt
      omega

/-- When `1 ≤ m < n` and `n % m > 0`, the Pierce quotients strictly increase:
`n / m + 1 ≤ n / (n % m)`. -/
lemma div_succ_le_div_mod {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) (hmod : 0 < n % m) :
    n / m + 1 ≤ n / (n % m) := by
  have hmod_lt : n % m < m := Nat.mod_lt n hm
  have hdiv_pos : 1 ≤ n / m := Nat.div_pos (Nat.le_of_lt hmn) hm
  have hdiv_add : m * (n / m) + n % m = n := Nat.div_add_mod n m
  have hmul : (n / m + 1) * (n % m) ≤ n := by
    calc
      (n / m + 1) * (n % m) = n / m * (n % m) + n % m := by ring
      _ ≤ n / m * (n % m) + n / m + n % m := by omega
      _ = n / m * (n % m + 1) + n % m := by ring
      _ ≤ n / m * m + n % m := by
        gcongr
        exact hmod_lt
      _ = m * (n / m) + n % m := by ring
      _ = n := hdiv_add
  exact (Nat.le_div_iff_mul_le hmod).2 hmul

/-- Key invariant on the large-remainder region `Nat.sqrt n < m < n`:
`P n m + n / m ≤ 2 * Nat.sqrt n + 1`. -/
lemma P_add_div_le {n m : ℕ} (hmn : m < n) (hsqrt : Nat.sqrt n < m) :
    P n m + n / m ≤ 2 * Nat.sqrt n + 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hsqrt
    have hdiv_le : n / m ≤ Nat.sqrt n := by
      have hlt : n < (Nat.sqrt n + 1) * m := by
        calc
          n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
          _ = (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := by ring
          _ ≤ (Nat.sqrt n + 1) * m := Nat.mul_le_mul_left _ hsqrt
      exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hm_pos).2 hlt)
    rw [P, dif_neg (Nat.ne_of_gt hm_pos)]
    by_cases hmod0 : n % m = 0
    · simp only [hmod0]
      rw [P, dif_pos rfl]
      omega
    · have hmod_pos : 0 < n % m := Nat.pos_of_ne_zero hmod0
      have hmod_lt : n % m < m := Nat.mod_lt n hm_pos
      by_cases hmod_sqrt : n % m ≤ Nat.sqrt n
      · have hP : P n (n % m) ≤ n % m := P_le_self n (n % m)
        omega
      · have hmod_gt : Nat.sqrt n < n % m := Nat.lt_of_not_ge hmod_sqrt
        have hih : P n (n % m) + n / (n % m) ≤ 2 * Nat.sqrt n + 1 :=
          ih (n % m) hmod_lt (lt_trans hmod_lt hmn) hmod_gt
        have hinc : n / m + 1 ≤ n / (n % m) := div_succ_le_div_mod hm_pos hmn hmod_pos
        omega

/-- Shallit's 1986 bound: `P(n, m) ≤ 2 * Nat.sqrt n` for all `1 ≤ m < n`. -/
lemma P_le_two_mul_sqrt {n m : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    P n m ≤ 2 * Nat.sqrt n := by
  by_cases hsqrt : m ≤ Nat.sqrt n
  · exact le_trans (P_le_self n m) (le_trans hsqrt (Nat.le_mul_of_pos_left _ (by decide)))
  · have hgt : Nat.sqrt n < m := Nat.lt_of_not_ge hsqrt
    have hinv : P n m + n / m ≤ 2 * Nat.sqrt n + 1 := P_add_div_le hmn hgt
    have hdiv : 1 ≤ n / m := Nat.div_pos (Nat.le_of_lt hmn) hm
    omega

end OMA.P_mo_164129_R2_H1

theorem OMA.solution : OMA.R_mo_164129_R2.H1 := by
  refine ⟨2, fun a b hb hba hreg => ?_⟩
  obtain ⟨hb', hba', _⟩ := OMA.R_mo_164129_R2.div_gcd_bounds hb hba
  have hP_nat : OMA.S_mo_164129.P a b ≤ 2 * Nat.sqrt (a / Nat.gcd a b) := by
    rw [OMA.R_mo_164129_R2.P_div_gcd a b hb]
    exact OMA.P_mo_164129_R2_H1.P_le_two_mul_sqrt hb' hba'
  have hP_real : (OMA.S_mo_164129.P a b : ℝ) ≤ 2 * (Nat.sqrt (a / Nat.gcd a b) : ℝ) := by
    exact_mod_cast hP_nat
  have hsq_nat : Nat.sqrt (a / Nat.gcd a b) * Nat.sqrt (a / Nat.gcd a b) ≤ a / Nat.gcd a b :=
    Nat.le_of_lt_succ (Nat.sqrt_mul_sqrt_lt_succ (a / Nat.gcd a b))
  have hsq_real : (Nat.sqrt (a / Nat.gcd a b) : ℝ) ^ 2 ≤ (Real.log a ^ 2) ^ 2 := by
    calc
      (Nat.sqrt (a / Nat.gcd a b) : ℝ) ^ 2
          = ((Nat.sqrt (a / Nat.gcd a b) * Nat.sqrt (a / Nat.gcd a b) : ℕ) : ℝ) := by
            push_cast
            ring
      _ ≤ ((a / Nat.gcd a b : ℕ) : ℝ) := by exact_mod_cast hsq_nat
      _ ≤ Real.log a ^ 4 := hreg
      _ = (Real.log a ^ 2) ^ 2 := by ring
  have hsqrt_le : (Nat.sqrt (a / Nat.gcd a b) : ℝ) ≤ Real.log a ^ 2 :=
    le_of_pow_le_pow_left₀ (by decide) (sq_nonneg (Real.log a)) hsq_real
  linarith
