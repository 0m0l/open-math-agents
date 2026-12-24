import OMAStatements.S_mo_275339

/-!
Source: https://mathoverflow.net/questions/275339
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the model case M = circle R/Z, covering R, deck group Z; the general
covering statement is not formalized. The heat kernel of R on the diagonal is
p_t(x,x) = 1/sqrt(4 pi t). Take the lazy symmetric walk mu = (1/4, 1/2, 1/4)
on Z: its n-step return probability is the middle coefficient of
((1+X)^2/4)^n, i.e. C(2n,n)/4^n (first conjunct). We prove the two-sided
comparison asked for with explicit constants C1 = 1 and C2 = 1/3 for all
n >= 1, so the proposition holds in this case.
-/

open OMA.S_mo_275339


theorem OMA.solution : type_of% @OMA.S_mo_275339.main := by
  have hi : ∀ n : ℕ, (2 * n + 1) * n.centralBinom ^ 2 ≤ 16 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e := Nat.succ_mul_centralBinom_succ n
      have : (n + 1) ^ 2 * ((2 * (n + 1) + 1) * (n + 1).centralBinom ^ 2)
          ≤ (n + 1) ^ 2 * 16 ^ (n + 1) := by
        calc (n + 1) ^ 2 * ((2 * (n + 1) + 1) * (n + 1).centralBinom ^ 2)
            = (2 * n + 3) * ((n + 1) * (n + 1).centralBinom) ^ 2 := by ring
          _ = (2 * n + 3) * (2 * (2 * n + 1) * n.centralBinom) ^ 2 := by rw [e]
          _ = 4 * (2 * n + 3) * (2 * n + 1) * ((2 * n + 1) * n.centralBinom ^ 2) := by ring
          _ ≤ 4 * (2 * n + 3) * (2 * n + 1) * 16 ^ n := Nat.mul_le_mul_left _ ih
          _ ≤ 16 * (n + 1) ^ 2 * 16 ^ n := Nat.mul_le_mul_right _ (by nlinarith)
          _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by ring
      exact Nat.le_of_mul_le_mul_left this (by positivity)
  have lo : ∀ n : ℕ, 1 ≤ n → 16 ^ n ≤ 4 * n * n.centralBinom ^ 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp [Nat.centralBinom]
    | succ n hn ih =>
      have e := Nat.succ_mul_centralBinom_succ n
      have : (n + 1) ^ 2 * 16 ^ (n + 1)
          ≤ (n + 1) ^ 2 * (4 * (n + 1) * (n + 1).centralBinom ^ 2) := by
        calc (n + 1) ^ 2 * 16 ^ (n + 1) = 16 * (n + 1) ^ 2 * 16 ^ n := by ring
          _ ≤ 16 * (n + 1) ^ 2 * (4 * n * n.centralBinom ^ 2) := Nat.mul_le_mul_left _ ih
          _ = (64 * n * (n + 1) ^ 2) * n.centralBinom ^ 2 := by ring
          _ ≤ (16 * (n + 1) * (2 * n + 1) ^ 2) * n.centralBinom ^ 2 :=
              Nat.mul_le_mul_right _ (by nlinarith)
          _ = 4 * (n + 1) * (2 * (2 * n + 1) * n.centralBinom) ^ 2 := by ring
          _ = 4 * (n + 1) * ((n + 1) * (n + 1).centralBinom) ^ 2 := by rw [e]
          _ = (n + 1) ^ 2 * (4 * (n + 1) * (n + 1).centralBinom ^ 2) := by ring
      exact Nat.le_of_mul_le_mul_left this (by positivity)
  constructor
  · intro n
    rw [← pow_mul, Polynomial.coeff_one_add_X_pow, Nat.centralBinom]
    simp
  · refine ⟨1, 1 / 3, by norm_num, by norm_num, fun n hn => ?_⟩
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h16 : (0 : ℝ) < 16 ^ n := by positivity
    have hsq : ((n.centralBinom : ℝ) / 4 ^ n) ^ 2 = (n.centralBinom : ℝ) ^ 2 / 16 ^ n := by
      rw [div_pow, ← pow_mul, mul_comm n 2, pow_mul]
      norm_num
    have hiR : ((2 : ℝ) * n + 1) * (n.centralBinom : ℝ) ^ 2 ≤ 16 ^ n := by
      exact_mod_cast hi n
    have loR : (16 : ℝ) ^ n ≤ 4 * n * (n.centralBinom : ℝ) ^ 2 := by
      exact_mod_cast lo n hn
    have ha0 : (0 : ℝ) ≤ (n.centralBinom : ℝ) / 4 ^ n := by positivity
    generalize ((n.centralBinom : ℝ) / 4 ^ n) = a at hsq ha0 ⊢
    have hi' : a ^ 2 * (2 * n + 1) ≤ 1 := by
      rw [hsq, div_mul_eq_mul_div, div_le_one h16]
      linarith
    have lo' : 1 ≤ a ^ 2 * (4 * n) := by
      rw [hsq, div_mul_eq_mul_div, le_div_iff₀ h16]
      linarith
    have hs : 0 < Real.sqrt (4 * Real.pi * n) := by
      apply Real.sqrt_pos.mpr
      have := Real.pi_pos
      positivity
    have hs2 : Real.sqrt (4 * Real.pi * n) ^ 2 = 4 * Real.pi * n := by
      apply Real.sq_sqrt
      have := Real.pi_pos
      positivity
    generalize Real.sqrt (4 * Real.pi * n) = s at hs hs2 ⊢
    have hpos : 0 ≤ a * s := mul_nonneg ha0 hs.le
    have hmul : (a * s) ^ 2 = a ^ 2 * (4 * Real.pi * n) := by rw [mul_pow, hs2]
    have han : 0 ≤ a ^ 2 * n := by positivity
    have p4 := mul_le_mul_of_nonneg_left Real.pi_le_four han
    have p1 := mul_le_mul_of_nonneg_left Real.pi_gt_three.le han
    constructor
    · rw [le_div_iff₀ hs]
      have h8 : (a * s) ^ 2 ≤ 8 := by rw [hmul]; nlinarith [sq_nonneg a]
      nlinarith
    · rw [div_le_iff₀ hs]
      have h1 : 1 ≤ (a * s) ^ 2 := by rw [hmul]; nlinarith
      nlinarith
