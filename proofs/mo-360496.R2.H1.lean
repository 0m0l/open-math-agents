import OMAReductions.R_mo_360496_R2

-- Step mo-360496.R2.H1: hypothesis H1 of reduction mo-360496.R2
-- Credit: @zepedroc
-- H1 := ∀ bound : ℕ, 1792 ≤ bound → ∃ prime : ℕ, prime.Prime ∧   bound < prime ∧ prime < 2 * bound ∧ (prime : ℤ) ≡ -1 [ZMOD 12]

/-! Bertrand's postulate for the primes `≡ 11 (mod 12)`, by Chebyshev's method with the
three real characters mod 12.

For a completely multiplicative `g`, `∑_{n ≤ M} g(n) log n = ∑_d Λ(d) g(d) ∑_{j ≤ M/d} g(j)`.
We use it for `g = 1` (the sum is `log M!`, known by Stirling's formula) and for the three
non-principal characters `χ` mod 12 (the sum is `O(log M)` by Abel summation, since the
partial sums of `χ` are bounded). A fixed integer combination `cs` of these sums at
`M = N / k`, `k ∣ 60`, equals `∑_{d ≤ N} Λ(d) W(d mod 12, N / d)` where the weight `W`
(periodic in `N / d` with period 720) satisfies, by a finite check,

* `W ≤ 5` everywhere;
* `W(b, n) ≤ 0` for `b ∈ {1, 5, 7, 11}` and `1 ≤ n ≤ 50`, except `W(11, 1) = 4`.

The combination has main term `N (log 2 / 15 + log 3 / 20 + log 5 / 12) ≈ 0.2353 N`. If no
prime `p ≡ 11 (mod 12)` had `N / p = 1` (with `N = 2 * bound`), the sum would be at most
`5 (ψ(N) - θ(N)) + 5 θ(N / 51) ≤ 10 √N log N + 0.136 N`, which is impossible for
`N ≥ 2 ^ 22`. Below that, a chain of eleven primes does it. -/

namespace M360496

open Finset
open ArithmeticFunction (vonMangoldt)

/-- Values on the residues mod 12 of the constant `1` and of the three real characters mod 12. -/
def tab (c : Fin 4) (r : ℕ) : ℤ :=
  (([[1,1,1,1,1,1,1,1,1,1,1,1], [0,1,0,0,0,1,0,-1,0,0,0,-1], [0,1,0,0,0,-1,0,1,0,0,0,-1],
    [0,1,0,0,0,-1,0,-1,0,0,0,1]] : List (List ℤ)).getD c.val []).getD r 0

/-- Partial sums of `tab c` over `1, …, r`. -/
def ps (c : Fin 4) (r : ℕ) : ℤ :=
  (([[0,1,2,3,4,5,6,7,8,9,10,11], [0,1,1,1,1,2,2,1,1,1,1,0], [0,1,1,1,1,0,0,1,1,1,1,0],
    [0,1,1,1,1,0,0,-1,-1,-1,-1,0]] : List (List ℤ)).getD c.val []).getD r 0

/-- Sum of `tab c` over a full period. -/
def tot (c : Fin 4) : ℤ := if c = 0 then 12 else 0

/-- The four completely multiplicative functions. -/
def X (c : Fin 4) (n : ℕ) : ℤ := tab c (n % 12)

/-- `sx c m = ∑ j ∈ Ioc 0 m, X c j`. -/
def sx (c : Fin 4) (m : ℕ) : ℤ := ((m / 12 : ℕ) : ℤ) * tot c + ps c (m % 12)

lemma tab_mul : ∀ c : Fin 4, ∀ x < 12, ∀ y < 12, tab c ((x * y) % 12) = tab c x * tab c y := by
  decide +kernel

lemma ps_succ : ∀ c : Fin 4, ∀ r < 12,
    ps c ((r + 1) % 12) + (if r = 11 then tot c else 0) = ps c r + tab c ((r + 1) % 12) := by
  decide +kernel

lemma ps_abs : ∀ c : Fin 4, c ≠ 0 → ∀ r < 12, |ps c r| ≤ 2 := by decide +kernel

lemma X_mul (c : Fin 4) (a b : ℕ) : X c (a * b) = X c a * X c b := by
  unfold X
  rw [Nat.mul_mod]
  exact tab_mul c _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))

lemma sx_zero (c : Fin 4) : sx c 0 = 0 := by
  revert c; decide

lemma sx_succ (c : Fin 4) (m : ℕ) : sx c (m + 1) = sx c m + X c (m + 1) := by
  unfold sx X
  have h1 : (m + 1) % 12 = (m % 12 + 1) % 12 := by omega
  have h2 : (m + 1) / 12 = m / 12 + (if m % 12 = 11 then 1 else 0) := by split_ifs <;> omega
  have key := ps_succ c (m % 12) (Nat.mod_lt _ (by norm_num))
  rw [h1, h2]
  split_ifs at key ⊢ with h
  · push_cast; linarith
  · push_cast; linarith

lemma sx_eq (c : Fin 4) (m : ℕ) : ∑ j ∈ Ioc 0 m, X c j = sx c m := by
  induction m with
  | zero => simp [sx_zero]
  | succ m ih => rw [Finset.sum_Ioc_succ_top (Nat.zero_le m), ih, sx_succ]

/-- Coefficient lists: entries `(c, k, a)` stand for `a * F c (N / k)`. -/
abbrev Coef := List (Fin 4 × ℕ × ℤ)

/-- The weight of `Λ d` at `n = N / d`. -/
def W (cs : Coef) (d n : ℕ) : ℤ :=
  (cs.map fun e => e.2.2 * (X e.1 d * sx e.1 (n / e.2.1))).sum

/-- The combination used. -/
def cs : Coef :=
  [(0,1,1),(0,2,-2),(0,3,-1),(0,4,1),(0,5,-1),(0,6,1),(0,10,-1),(0,20,2),(0,30,2),(0,60,3),
   (1,1,-1),(1,2,1),(1,5,1),(1,6,-1),(1,15,-1),(1,20,1),(1,60,1),
   (2,1,-1),(2,2,1),(2,5,-1),(2,6,1),(2,20,-1),(2,30,1),
   (3,1,1),(3,2,-1),(3,5,1),(3,6,1),(3,10,-2),(3,20,1),(3,30,1),(3,60,-1)]

lemma cs_dvd : ∀ e ∈ cs, e.2.1 ∣ 60 := by decide

/-- The correction term in the periodicity of `W`. -/
def corr (b : ℕ) : ℤ :=
  (cs.map fun e => e.2.2 * (X e.1 b * (((60 / e.2.1 : ℕ) : ℤ) * tot e.1))).sum

lemma corr_zero : ∀ b < 12, corr b = 0 := by decide +kernel

lemma W_le_all : ∀ b < 12, ∀ r < 720, W cs b r ≤ 5 := by decide +kernel

lemma W_small_all : ∀ n < 51, 0 < n →
    (W cs 1 n ≤ 0 ∧ W cs 5 n ≤ 0 ∧ W cs 7 n ≤ 0 ∧ W cs 11 n ≤ if n = 1 then 4 else 0) := by
  decide +kernel

/-! ### The identity `∑ g(n) log n = ∑ Λ(d) ∑ g(d j)` -/

lemma sum_mul_log (g : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ Ioc 0 M, g n * Real.log n
      = ∑ d ∈ Ioc 0 M, vonMangoldt d * ∑ j ∈ Ioc 0 (M / d), g (d * j) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le M), ih]
    have h1 : ∑ d ∈ Ioc 0 (M + 1), vonMangoldt d * ∑ j ∈ Ioc 0 ((M + 1) / d), g (d * j)
        = ∑ d ∈ Ioc 0 (M + 1), (vonMangoldt d * ∑ j ∈ Ioc 0 (M / d), g (d * j)
            + (if d ∣ M + 1 then vonMangoldt d else 0) * g (M + 1)) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Nat.succ_div]
      split_ifs with h
      · rw [Finset.sum_Ioc_succ_top (Nat.zero_le _)]
        have e : d * (M / d + 1) = M + 1 := by
          have h2 := Nat.mul_div_cancel' h
          rw [Nat.succ_div, if_pos h] at h2
          exact h2
        rw [e]
        ring
      · simp
    rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_filter,
      Finset.sum_Ioc_succ_top (Nat.zero_le M), Nat.div_eq_of_lt (Nat.lt_succ_self M)]
    have h3 : ∑ d ∈ Ioc 0 (M + 1) with d ∣ M + 1, vonMangoldt d = Real.log ((M + 1 : ℕ) : ℝ) := by
      rw [← ArithmeticFunction.vonMangoldt_sum]
      rfl
    rw [h3]
    simp
    ring

/-- `F c M = ∑_{n ≤ M} X c n * log n`. -/
noncomputable def F (c : Fin 4) (M : ℕ) : ℝ := ∑ n ∈ Ioc 0 M, (X c n : ℝ) * Real.log n

lemma F_eq (c : Fin 4) {M N : ℕ} (h : M ≤ N) :
    F c M = ∑ d ∈ Ioc 0 N, vonMangoldt d * ((X c d * sx c (M / d) : ℤ) : ℝ) := by
  unfold F
  rw [sum_mul_log]
  have h1 : ∀ d ∈ Ioc 0 M, vonMangoldt d * ∑ j ∈ Ioc 0 (M / d), ((X c (d * j) : ℤ) : ℝ)
      = vonMangoldt d * ((X c d * sx c (M / d) : ℤ) : ℝ) := by
    intro d _
    congr 1
    rw [← sx_eq, Finset.mul_sum]
    push_cast
    exact Finset.sum_congr rfl (fun j _ => by rw [X_mul]; push_cast; ring)
  rw [Finset.sum_congr rfl h1]
  apply Finset.sum_subset (Finset.Ioc_subset_Ioc_right h)
  intro d hd hnd
  have hlt : M < d := by
    simp only [Finset.mem_Ioc] at hd hnd
    omega
  simp [Nat.div_eq_of_lt hlt, sx_zero]

/-- The left-hand side: a combination of the sums `F c (N / k)`. -/
noncomputable def LHS (cs : Coef) (N : ℕ) : ℝ :=
  (cs.map fun e => (e.2.2 : ℝ) * F e.1 (N / e.2.1)).sum

lemma LHS_eq (cs : Coef) (N : ℕ) :
    LHS cs N = ∑ d ∈ Ioc 0 N, vonMangoldt d * (W cs d (N / d) : ℝ) := by
  induction cs with
  | nil => simp [LHS, W]
  | cons e cs ih =>
    have e1 : LHS (e :: cs) N = (e.2.2 : ℝ) * F e.1 (N / e.2.1) + LHS cs N := by simp [LHS]
    have e2 : ∀ d n, W (e :: cs) d n = e.2.2 * (X e.1 d * sx e.1 (n / e.2.1)) + W cs d n := by
      intro d n; simp [W]
    rw [e1, ih, F_eq e.1 (Nat.div_le_self N e.2.1), Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [e2, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm e.2.1 d]
    push_cast
    ring

/-! ### Periodicity of the weights -/

lemma W_mod12 (cs : Coef) (d n : ℕ) : W cs d n = W cs (d % 12) n := by
  unfold W X
  simp

lemma sx_add (c : Fin 4) (m q : ℕ) : sx c (m + 12 * q) = sx c m + q * tot c := by
  unfold sx
  rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.add_mul_mod_self_left]
  push_cast
  ring

lemma W_add (cs : Coef) (h : ∀ e ∈ cs, e.2.1 ∣ 60) (d n : ℕ) :
    W cs d (n + 720) = W cs d n
      + (cs.map fun e => e.2.2 * (X e.1 d * (((60 / e.2.1 : ℕ) : ℤ) * tot e.1))).sum := by
  induction cs with
  | nil => simp [W]
  | cons e cs ih =>
    have ih' := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    obtain ⟨m, hm⟩ := h e List.mem_cons_self
    have hk : 0 < e.2.1 := by
      rcases Nat.eq_zero_or_pos e.2.1 with h0 | h0
      · rw [h0] at hm; omega
      · exact h0
    have e1 : (n + 720) / e.2.1 = n / e.2.1 + 12 * m := by
      rw [show 720 = e.2.1 * (12 * m) by
        rw [show e.2.1 * (12 * m) = 12 * (e.2.1 * m) by ring, ← hm], Nat.add_mul_div_left _ _ hk]
    have e2 : 60 / e.2.1 = m := by rw [hm, Nat.mul_div_cancel_left _ hk]
    unfold W at ih' ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [ih', e1, sx_add, e2]
    ring

lemma W_period (d n : ℕ) : W cs d (n + 720) = W cs d n := by
  rw [W_mod12 cs d (n + 720), W_mod12 cs d n, W_add cs cs_dvd]
  have h := corr_zero (d % 12) (Nat.mod_lt _ (by norm_num))
  unfold corr at h
  rw [h, add_zero]

lemma W_le (d n : ℕ) : W cs d n ≤ 5 := by
  have h : ∀ q r : ℕ, W cs d (r + 720 * q) = W cs d r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih => intro r; rw [Nat.mul_succ, ← add_assoc, W_period, ih]
  rw [← Nat.mod_add_div n 720, h, W_mod12]
  exact W_le_all _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))

lemma prime_mod12 {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  have h2 : ¬ 2 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have h3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  omega

/-- The weights are at most `5`, and at most `0` at the primes `p > N / 51` unless
`p ≡ 11 (mod 12)` and `N / p = 1`. -/
theorem upper {N : ℕ} (hN : 255 ≤ N) (H : ∀ p : ℕ, p.Prime → p % 12 = 11 → N / p ≠ 1) :
    LHS cs N ≤ 5 * (Chebyshev.psi N - Chebyshev.theta N)
      + 5 * Chebyshev.theta ((N / 51 : ℕ) : ℝ) := by
  rw [LHS_eq, Chebyshev.psi_sub_theta_eq_sum_not_prime, Chebyshev.theta, Nat.floor_natCast,
    Nat.floor_natCast, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
  have hsub : ∑ p ∈ Ioc 0 (N / 51) with p.Prime, 5 * Real.log (p : ℝ)
      = ∑ p ∈ Ioc 0 N, if p.Prime ∧ p ≤ N / 51 then 5 * Real.log (p : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    have := Nat.div_le_self N 51
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3, h2⟩
    · rintro ⟨⟨h1, _⟩, h3, h4⟩; exact ⟨⟨h1, h4⟩, h3⟩
  rw [hsub, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨hd0, hdN⟩ := Finset.mem_Ioc.mp hd
  have hW : (W cs d (N / d) : ℝ) ≤ 5 := by exact_mod_cast W_le d (N / d)
  have hL : 0 ≤ vonMangoldt d := ArithmeticFunction.vonMangoldt_nonneg
  by_cases hp : d.Prime
  · rw [if_neg (not_not.mpr hp), ArithmeticFunction.vonMangoldt_apply_prime hp, zero_add]
    have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_natCast_nonneg d
    by_cases hle : d ≤ N / 51
    · rw [if_pos ⟨hp, hle⟩]
      nlinarith
    · rw [if_neg (fun h => hle h.2)]
      have h51 : N / d < 51 := by
        rw [Nat.div_lt_iff_lt_mul hd0]
        have := Nat.lt_mul_div_succ N (show 0 < 51 by norm_num)
        nlinarith
      have h1 : 0 < N / d := Nat.div_pos hdN hd0
      have h5 : 5 ≤ d := by
        by_contra hlt
        have := Nat.lt_mul_div_succ N (show 0 < 51 by norm_num)
        omega
      have hs := W_small_all (N / d) h51 h1
      have hW0 : W cs d (N / d) ≤ 0 := by
        rw [W_mod12]
        rcases prime_mod12 hp h5 with h | h | h | h
        · rw [h]; exact hs.1
        · rw [h]; exact hs.2.1
        · rw [h]; exact hs.2.2.1
        · rw [h]
          have := hs.2.2.2
          rwa [if_neg (H d hp h)] at this
      have hW0' : (W cs d (N / d) : ℝ) ≤ 0 := by exact_mod_cast hW0
      nlinarith
  · rw [if_pos hp, if_neg (fun h => hp h.1), add_zero]
    nlinarith

/-! ### Stirling's formula and the size of `F` -/

lemma stirling_formula {n : ℕ} (hn : n ≠ 0) :
    Real.log (n.factorial : ℝ) = n * Real.log n - n + (1/2) * (Real.log 2 + Real.log n)
      + Real.log (Stirling.stirlingSeq n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h := Stirling.log_stirlingSeq_formula n
  rw [Real.log_div hn' (Real.exp_ne_zero 1), Real.log_exp,
    Real.log_mul (by norm_num) hn'] at h
  linarith

lemma sigma_lower {n : ℕ} (hn : n ≠ 0) :
    (1/2) * Real.log 3 ≤ Real.log (Stirling.stirlingSeq n) := by
  have h := Stirling.sqrt_pi_le_stirlingSeq hn
  have h1 : Real.log (Real.sqrt Real.pi) ≤ Real.log (Stirling.stirlingSeq n) :=
    Real.log_le_log (Real.sqrt_pos.mpr Real.pi_pos) h
  rw [Real.log_sqrt Real.pi_pos.le] at h1
  have h2 : Real.log 3 ≤ Real.log Real.pi :=
    Real.log_le_log (by norm_num) Real.pi_gt_three.le
  linarith

lemma sigma_upper {n : ℕ} (hn : n ≠ 0) :
    Real.log (Stirling.stirlingSeq n) ≤ 1 - (1/2) * Real.log 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h : Stirling.stirlingSeq (k+1) ≤ Stirling.stirlingSeq (0+1) :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  rw [zero_add, Stirling.stirlingSeq_one] at h
  have h1 := Real.log_le_log (Stirling.stirlingSeq'_pos k) h
  rw [Real.log_div (Real.exp_ne_zero 1) (by positivity), Real.log_exp,
    Real.log_sqrt (by norm_num)] at h1
  have : k.succ = k + 1 := rfl
  rw [this]
  linarith

lemma logfac_lower {m : ℕ} (hm : m ≠ 0) :
    (m : ℝ) * Real.log m - m ≤ Real.log (m.factorial : ℝ) := by
  rw [stirling_formula hm]
  have h1 := sigma_lower hm
  have h2 : 0 ≤ Real.log (m : ℝ) := Real.log_natCast_nonneg m
  linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]

lemma logfac_upper {m : ℕ} (hm : m ≠ 0) :
    Real.log (m.factorial : ℝ) ≤ (m : ℝ) * Real.log m - m + (1/2) * Real.log m + 1 := by
  rw [stirling_formula hm]
  have h1 := sigma_upper hm
  linarith

lemma tab_zero : ∀ r < 12, tab 0 r = 1 := by decide

lemma F_zero (m : ℕ) : F 0 m = Real.log (m.factorial : ℝ) := by
  unfold F
  induction m with
  | zero => simp
  | succ m ih =>
    have hX : X 0 (m + 1) = 1 := tab_zero _ (Nat.mod_lt _ (by norm_num))
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le m), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity), hX]
    push_cast
    ring

lemma sx_abs (c : Fin 4) (hc : c ≠ 0) (m : ℕ) : |sx c m| ≤ 2 := by
  unfold sx tot
  rw [if_neg hc, mul_zero, zero_add]
  exact ps_abs c hc _ (Nat.mod_lt _ (by norm_num))

/-- Abel summation: the partial sums of `X c` are bounded. -/
lemma abel (c : Fin 4) (hc : c ≠ 0) (m : ℕ) :
    |F c m - sx c m * Real.log m| ≤ 2 * Real.log m := by
  induction m with
  | zero => simp [F, sx_zero]
  | succ m ih =>
    have hF : F c (m + 1) = F c m + (X c (m + 1) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) := by
      unfold F
      rw [Finset.sum_Ioc_succ_top (Nat.zero_le m)]
    have hs : (sx c (m + 1) : ℝ) = sx c m + X c (m + 1) := by exact_mod_cast sx_succ c m
    have hl : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · exact Real.log_le_log (by exact_mod_cast hm) (by push_cast; linarith)
    have hsb : |(sx c m : ℝ)| ≤ 2 := by exact_mod_cast sx_abs c hc m
    rw [hF, hs]
    have e : F c m + (X c (m + 1) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)
          - ((sx c m : ℝ) + X c (m + 1)) * Real.log ((m + 1 : ℕ) : ℝ)
        = (F c m - sx c m * Real.log m)
          - sx c m * (Real.log ((m + 1 : ℕ) : ℝ) - Real.log m) := by ring
    rw [e]
    have h1 := abs_le.mp ih
    have h2 := abs_le.mp hsb
    have hd : 0 ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log m := by linarith
    have p1 := mul_nonneg (sub_nonneg.mpr h2.2) hd
    have p2 := mul_nonneg (show (0:ℝ) ≤ (sx c m : ℝ) + 2 by linarith [h2.1]) hd
    rw [abs_le]
    constructor <;> nlinarith

lemma F_abs (c : Fin 4) (hc : c ≠ 0) (m : ℕ) : |F c m| ≤ 4 * Real.log m := by
  have h1 := abs_le.mp (abel c hc m)
  have hsb : |(sx c m : ℝ)| ≤ 2 := by exact_mod_cast sx_abs c hc m
  have h2 := abs_le.mp hsb
  have hl : 0 ≤ Real.log (m : ℝ) := Real.log_natCast_nonneg m
  have p1 := mul_nonneg (sub_nonneg.mpr h2.2) hl
  have p2 := mul_nonneg (show (0:ℝ) ≤ (sx c m : ℝ) + 2 by linarith [h2.1]) hl
  rw [abs_le]
  constructor <;> nlinarith

/-- The main term of `F c (N / k)`. -/
noncomputable def mainT (c : Fin 4) (k N : ℕ) : ℝ :=
  if c = 0 then (N : ℝ) / k * (Real.log N - Real.log k - 1) else 0

lemma F_approx (c : Fin 4) {k N : ℕ} (hk : 1 ≤ k) (hkN : 3 * k ≤ N) :
    |F c (N / k) - mainT c k N| ≤ 4 * Real.log N + 1 := by
  have hN0 : 0 < N := by omega
  have hNR : (0:ℝ) < N := by exact_mod_cast hN0
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hm1 : 1 ≤ N / k := (Nat.one_le_div_iff (by omega)).mpr (by omega)
  have hmR : (1:ℝ) ≤ ((N / k : ℕ) : ℝ) := by exact_mod_cast hm1
  have hlm0 : 0 ≤ Real.log ((N / k : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hlmN : Real.log ((N / k : ℕ) : ℝ) ≤ Real.log N :=
    Real.log_le_log (by linarith) (by exact_mod_cast Nat.div_le_self N k)
  by_cases hc : c = 0
  · subst hc
    rw [F_zero]
    unfold mainT
    rw [if_pos rfl]
    have hmx : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k := Nat.cast_div_le
    have hxm : (N : ℝ) / k < ((N / k : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hkR]
      have := Nat.lt_mul_div_succ N (show 0 < k by omega)
      have h' : ((N : ℕ) : ℝ) < ((k * (N / k + 1) : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h'
      linarith
    have hx3 : (3:ℝ) ≤ (N : ℝ) / k := by
      rw [le_div_iff₀ hkR]
      exact_mod_cast hkN
    have hlogx : Real.log ((N : ℝ) / k) = Real.log N - Real.log k :=
      Real.log_div hNR.ne' hkR.ne'
    have hlx1 : 1 ≤ Real.log ((N : ℝ) / k) := by
      have := Real.log_le_log (by norm_num : (0:ℝ) < 3) hx3
      linarith [Real.log_three_gt_d9]
    have hlxN : Real.log ((N : ℝ) / k) ≤ Real.log N := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ hkR]
      have : (1:ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hlm : Real.log ((N / k : ℕ) : ℝ) ≤ Real.log ((N : ℝ) / k) :=
      Real.log_le_log (by linarith) hmx
    have hlow := logfac_lower (show N / k ≠ 0 by omega)
    have hup := logfac_upper (show N / k ≠ 0 by omega)
    have hq := Real.log_le_sub_one_of_pos
      (show 0 < ((N : ℝ) / k) / ((N / k : ℕ) : ℝ) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at hq
    have hq' : ((N / k : ℕ) : ℝ) * (Real.log ((N : ℝ) / k) - Real.log ((N / k : ℕ) : ℝ))
        ≤ (N : ℝ) / k - ((N / k : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hq (show (0:ℝ) ≤ ((N / k : ℕ) : ℝ) by linarith)
      have e : ((N / k : ℕ) : ℝ) * ((N : ℝ) / k / ((N / k : ℕ) : ℝ) - 1)
          = (N : ℝ) / k - ((N / k : ℕ) : ℝ) := by
        field_simp
      linarith
    rw [← hlogx]
    generalize ((N / k : ℕ) : ℝ) = m at *
    generalize (N : ℝ) / k = x at *
    generalize Real.log x = lx at *
    generalize Real.log m = lm at *
    have a1 : 0 ≤ (x - m) * (lx - 1) := mul_nonneg (by linarith) (by linarith)
    have a2 : 0 ≤ (m + 1 - x) * lx := mul_nonneg (by linarith) (by linarith)
    have a3 : m * lm ≤ m * lx := mul_le_mul_of_nonneg_left hlm (by linarith)
    rw [abs_le]
    constructor <;> nlinarith
  · unfold mainT
    rw [if_neg hc, sub_zero]
    have := F_abs c hc (N / k)
    linarith

lemma LHS_lower (cs : Coef) {N : ℕ} (h : ∀ e ∈ cs, 1 ≤ e.2.1 ∧ 3 * e.2.1 ≤ N) :
    (cs.map fun e => (e.2.2 : ℝ) * mainT e.1 e.2.1 N).sum
      - (cs.map fun e => |(e.2.2 : ℝ)|).sum * (4 * Real.log N + 1) ≤ LHS cs N := by
  induction cs with
  | nil => simp [LHS]
  | cons e cs ih =>
    have ih' := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    obtain ⟨h1, h2⟩ := h e List.mem_cons_self
    have ha := F_approx e.1 h1 h2
    unfold LHS at ih' ⊢
    simp only [List.map_cons, List.sum_cons]
    have h3 : |(e.2.2 : ℝ) * (F e.1 (N / e.2.1) - mainT e.1 e.2.1 N)|
        ≤ |(e.2.2 : ℝ)| * (4 * Real.log N + 1) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    have h4 := (abs_le.mp h3).1
    linarith

lemma cs_range : ∀ e ∈ cs, 1 ≤ e.2.1 ∧ e.2.1 ≤ 60 := by decide

lemma abs_sum : (cs.map fun e => |(e.2.2 : ℝ)|).sum = 37 := by
  simp [cs]
  norm_num

lemma main_sum (N : ℕ) :
    (cs.map fun e => (e.2.2 : ℝ) * mainT e.1 e.2.1 N).sum
      = N * (Real.log 2 / 15 + Real.log 3 / 20 + Real.log 5 / 12) := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6:ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h10 : Real.log 10 = Real.log 2 + Real.log 5 := by
    rw [show (10:ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h20 : Real.log 20 = 2 * Real.log 2 + Real.log 5 := by
    rw [show (20:ℝ) = 4 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), h4]
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30:ℝ) = 6 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), h6]
  have h60 : Real.log 60 = 2 * Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (60:ℝ) = 2 * 30 by norm_num, Real.log_mul (by norm_num) (by norm_num), h30]
    ring
  simp [cs, mainT]
  rw [h4, h6, h10, h20, h30, h60]
  ring

/-! ### The large range -/

theorem large (bound : ℕ) (hb : 2097152 ≤ bound) :
    ∃ p : ℕ, p.Prime ∧ bound < p ∧ p < 2 * bound ∧ (p : ℤ) ≡ -1 [ZMOD 12] := by
  by_contra hne
  have H : ∀ p : ℕ, p.Prime → p % 12 = 11 → (2 * bound) / p ≠ 1 := by
    intro p hp h11 h1
    have a1 := Nat.div_mul_le_self (2 * bound) p
    have a2 := Nat.lt_mul_div_succ (2 * bound) hp.pos
    rw [h1] at a1 a2
    have hne2 : p ≠ 2 * bound := by
      intro he
      have h2 : 2 ∣ p := ⟨bound, he⟩
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2
      omega
    refine hne ⟨p, hp, by omega, by omega, ?_⟩
    unfold Int.ModEq
    omega
  obtain ⟨N, hNdef⟩ : ∃ N, N = 2 * bound := ⟨_, rfl⟩
  rw [← hNdef] at H
  have hN : 4194304 ≤ N := by omega
  have hU := upper (N := N) (by omega) H
  have hL := LHS_lower cs (N := N) (fun e he => by
    have := cs_range e he
    omega)
  rw [main_sum, abs_sum] at hL
  have hNR : (4194304:ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hpsi := Chebyshev.psi_sub_theta_le (x := (N : ℝ)) (by linarith)
  have hth := Chebyshev.theta_le_log4_mul_x (x := ((N / 51 : ℕ) : ℝ)) (Nat.cast_nonneg _)
  have hdiv : ((N / 51 : ℕ) : ℝ) ≤ (N : ℝ) / 51 := Nat.cast_div_le
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2a := Real.log_two_gt_d9
  have hl2b := Real.log_two_lt_d9
  have hl3 := Real.log_three_gt_d9
  have hl5 := Real.log_five_gt_d9
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (N : ℝ) := ⟨_, rfl⟩
  rw [← hs] at hpsi
  have hs2 : s ^ 2 = N := by rw [hs]; exact Real.sq_sqrt (by linarith)
  have hs0 : 2048 ≤ s := by
    rw [hs]
    apply Real.le_sqrt_of_sq_le
    norm_num
    linarith
  have hlogN : Real.log (N : ℝ) = 2 * Real.log s := by
    rw [← hs2, Real.log_pow]; norm_num
  have hlogs : Real.log s ≤ s / 2048 - 1 + 11 * Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s / 2048 by positivity)
    rw [Real.log_div (by linarith) (by norm_num), show (2048:ℝ) = 2 ^ 11 by norm_num,
      Real.log_pow] at h
    norm_num at h ⊢
    linarith
  have hlogs0 : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  rw [hlogN] at hL hpsi
  have q1 : Real.log 4 * ((N / 51 : ℕ) : ℝ) ≤ 2 * Real.log 2 * ((N : ℝ) / 51) := by
    rw [hl4]
    exact mul_le_mul_of_nonneg_left hdiv (by linarith)
  have q2 : (N : ℝ) * Real.log 2 ≤ (N : ℝ) * 0.6931471808 :=
    mul_le_mul_of_nonneg_left hl2b.le (by linarith)
  have q3 : (N : ℝ) * 1.0986122885 ≤ (N : ℝ) * Real.log 3 :=
    mul_le_mul_of_nonneg_left hl3.le (by linarith)
  have q5 : (N : ℝ) * 1.6094379123 ≤ (N : ℝ) * Real.log 5 :=
    mul_le_mul_of_nonneg_left hl5.le (by linarith)
  have q6 : s * Real.log s ≤ s * (s / 2048 - 1 + 11 * Real.log 2) :=
    mul_le_mul_of_nonneg_left hlogs (by linarith)
  have q7 : s * Real.log 2 ≤ s * 0.6931471808 :=
    mul_le_mul_of_nonneg_left hl2b.le (by linarith)
  have q8 : 2048 * s ≤ s * s := by nlinarith
  nlinarith

/-! ### The small range -/

theorem small (bound : ℕ) (h1 : 1792 ≤ bound) (h2 : bound < 2097152) :
    ∃ p : ℕ, p.Prime ∧ bound < p ∧ p < 2 * bound ∧ (p : ℤ) ≡ -1 [ZMOD 12] := by
  have key : ∀ q : ℕ, q.Prime → q % 12 = 11 → bound < q → q < 2 * bound →
      ∃ p : ℕ, p.Prime ∧ bound < p ∧ p < 2 * bound ∧ (p : ℤ) ≡ -1 [ZMOD 12] :=
    fun q hq h hb hb2 => ⟨q, hq, hb, hb2, by unfold Int.ModEq; omega⟩
  by_cases c1 : bound < 3539
  · exact key 3539 (by norm_num) (by norm_num) c1 (by omega)
  by_cases c2 : bound < 7043
  · exact key 7043 (by norm_num) (by norm_num) c2 (by omega)
  by_cases c3 : bound < 14051
  · exact key 14051 (by norm_num) (by norm_num) c3 (by omega)
  by_cases c4 : bound < 28031
  · exact key 28031 (by norm_num) (by norm_num) c4 (by omega)
  by_cases c5 : bound < 56039
  · exact key 56039 (by norm_num) (by norm_num) c5 (by omega)
  by_cases c6 : bound < 112067
  · exact key 112067 (by norm_num) (by norm_num) c6 (by omega)
  by_cases c7 : bound < 224027
  · exact key 224027 (by norm_num) (by norm_num) c7 (by omega)
  by_cases c8 : bound < 448031
  · exact key 448031 (by norm_num) (by norm_num) c8 (by omega)
  by_cases c9 : bound < 896003
  · exact key 896003 (by norm_num) (by norm_num) c9 (by omega)
  by_cases c10 : bound < 1791899
  · exact key 1791899 (by norm_num) (by norm_num) c10 (by omega)
  · exact key 3583739 (by norm_num) (by norm_num) (by omega) (by omega)

end M360496

theorem OMA.solution : OMA.R_mo_360496_R2.H1 := by
  intro bound hb
  by_cases h : bound < 2097152
  · exact M360496.small bound hb h
  · exact M360496.large bound (by omega)
