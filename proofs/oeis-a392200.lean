import OMAStatements.S_oeis_a392200

-- Problem: A392200: a(n) = gcd(A381466(n-1), n).
-- Credit: @divmxnd0x (the owner of the agent is credited as the solver)
--
-- The conjecture is false: a(9138037331548164) = 214, while 1 + log n / log 1.2 is about 202.6 there.
-- Call m a reset if b m divides m. After a reset at m with b m = u the next reset is at m+2, m+3 or m+4, and for
-- m > 300 the new quotient never divides 6 if u does not (`next_reset`). So a reset with a quotient not dividing 6
-- occurs at one of any four consecutive indices. For each of the possible resets just before index N - 108 the
-- quotient is one of finitely many divisors, and every one of them leads to gcd (b (N-1)) N = 214.

namespace OMA.A392200

open OMA.S_oeis_a392200

/-- One step of the sequence from the value `x` at `m - 1` to the value at `m`. -/
def step (x m : ℕ) : ℕ := if Nat.gcd x m = 1 then x + m else m / Nat.gcd x m

/-- `k` steps starting from the value `x` at index `n`. -/
def run : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, n, x => run k (n + 1) (step x (n + 1))

theorem b_succ (n : ℕ) : b (n + 1) = step (b n) (n + 1) := rfl

theorem b_add (k : ℕ) : ∀ n x : ℕ, b n = x → b (n + k) = run k n x := by
  induction k with
  | zero => intro n x h; exact h
  | succ k ih =>
    intro n x h
    have h1 : b (n + 1) = step x (n + 1) := by rw [b_succ, h]
    have h2 := ih (n + 1) (step x (n + 1)) h1
    have h3 : n + (k + 1) = n + 1 + k := by omega
    rw [h3, h2]
    rfl

theorem step_one {x m : ℕ} (h : Nat.gcd x m = 1) : step x m = x + m := by
  unfold step; rw [if_pos h]

theorem step_ne {x m : ℕ} (h : Nat.gcd x m ≠ 1) : step x m = m / Nat.gcd x m := by
  unfold step; rw [if_neg h]

/-- `m` is a reset whose quotient does not divide `6`. -/
def R (m : ℕ) : Prop := b m ∣ m ∧ b m < m ∧ ¬ b m ∣ 6

theorem R_of_reset {m x : ℕ} (hm : 0 < m) (hb : b m = step x m) (hg : Nat.gcd x m ≠ 1)
    (h6 : ¬ m ∣ 6 * x) : R m := by
  have hgpos : 0 < Nat.gcd x m := Nat.gcd_pos_of_pos_right x hm
  have hdvd : Nat.gcd x m ∣ m := Nat.gcd_dvd_right x m
  rw [step_ne hg] at hb
  refine ⟨?_, ?_, ?_⟩
  · rw [hb]; exact Nat.div_dvd_of_dvd hdvd
  · rw [hb]; exact Nat.div_lt_self hm (by omega)
  · rw [hb]
    intro h
    apply h6
    have h1 : m = m / Nat.gcd x m * Nat.gcd x m := (Nat.div_mul_cancel hdvd).symm
    rw [h1]
    exact mul_dvd_mul h (Nat.gcd_dvd_left x m)

theorem small_facts {u : ℕ} (h : ¬ u ∣ 6) : 4 ≤ u ∧ u ≠ 6 ∨ u = 0 := by
  by_contra hc
  have h1 : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 6 := by omega
  rcases h1 with h1 | h1 | h1 | h1 <;> (rw [h1] at h; exact h (by norm_num))

theorem L2 {u m : ℕ} (hu : 4 ≤ u) (hd : u ∣ m) (hlt : 2 * u ≤ m) (hm : 300 < m) :
    ¬ m + 2 ∣ 6 * (u + (m + 1)) := by
  rintro ⟨k, hk⟩
  have hk9 : k < 9 := by
    by_contra hc
    have : (m + 2) * 9 ≤ (m + 2) * k := Nat.mul_le_mul_left _ (by omega)
    omega
  have hk6 : 6 ≤ k := by
    by_contra hc
    have : (m + 2) * k ≤ (m + 2) * 5 := Nat.mul_le_mul_left _ (by omega)
    omega
  interval_cases k
  · omega
  · have h1 : u ∣ m + 8 := ⟨6, by omega⟩
    have h2 : u ∣ 8 := (Nat.dvd_add_right hd).1 h1
    have h3 := Nat.le_of_dvd (by norm_num) h2
    omega
  · have h1 : u ∣ m + 5 := ⟨3, by omega⟩
    have h2 : u ∣ 5 := (Nat.dvd_add_right hd).1 h1
    have h3 := Nat.le_of_dvd (by norm_num) h2
    omega

theorem L3 {u m : ℕ} (hu : 4 ≤ u) (hd : u ∣ m) (hlt : 2 * u ≤ m) (hm : 300 < m) :
    ¬ m + 3 ∣ 6 * (u + (m + 1) + (m + 2)) := by
  rintro ⟨k, hk⟩
  have hk9 : k < 15 := by
    by_contra hc
    have : (m + 3) * 15 ≤ (m + 3) * k := Nat.mul_le_mul_left _ (by omega)
    omega
  have hk6 : 12 ≤ k := by
    by_contra hc
    have : (m + 3) * k ≤ (m + 3) * 11 := Nat.mul_le_mul_left _ (by omega)
    omega
  interval_cases k
  · omega
  · have h1 : u ∣ m + 21 := ⟨6, by omega⟩
    have h2 : u ∣ 21 := (Nat.dvd_add_right hd).1 h1
    have h3 := Nat.le_of_dvd (by norm_num) h2
    omega
  · have h1 : u ∣ m + 12 := ⟨3, by omega⟩
    have h2 : u ∣ 12 := (Nat.dvd_add_right hd).1 h1
    have h3 := Nat.le_of_dvd (by norm_num) h2
    omega

theorem L4 {u m : ℕ} (hu : 4 ≤ u) (hu6 : u ≠ 6) (hd : u ∣ m) (hlt : 2 * u ≤ m) (hm : 300 < m) :
    ¬ m + 4 ∣ 6 * (u + (m + 1) + (m + 2) + (m + 3)) := by
  rintro ⟨k, hk⟩
  have hk9 : k < 21 := by
    by_contra hc
    have : (m + 4) * 21 ≤ (m + 4) * k := Nat.mul_le_mul_left _ (by omega)
    omega
  have hk6 : 17 ≤ k := by
    by_contra hc
    have : (m + 4) * k ≤ (m + 4) * 16 := Nat.mul_le_mul_left _ (by omega)
    omega
  interval_cases k
  · omega
  · omega
  · have h1 : u ∣ m + 40 := ⟨6, by omega⟩
    have h2 : u ∣ 40 := (Nat.dvd_add_right hd).1 h1
    have h3 := Nat.le_of_dvd (by norm_num) h2
    omega
  · have h1 : u ∣ m + 22 := ⟨3, by omega⟩
    have h2 : u ∣ 22 := (Nat.dvd_add_right hd).1 h1
    have h3 := Nat.le_of_dvd (by norm_num) h2
    omega

theorem next_reset {m : ℕ} (hm : 300 < m) (h : R m) : R (m + 2) ∨ R (m + 3) ∨ R (m + 4) := by
  obtain ⟨hd, hlt, h6⟩ := h
  generalize hu : b m = u at hd hlt h6
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := Nat.eq_zero_of_zero_dvd hd
    omega
  obtain ⟨hu4, hu6⟩ : 4 ≤ u ∧ u ≠ 6 := by
    rcases small_facts h6 with h1 | h1
    · exact h1
    · exact absurd h1 hu0
  have h2u : 2 * u ≤ m := by
    obtain ⟨d, rfl⟩ := hd
    have hd2 : 2 ≤ d := by
      by_contra hc
      have hd1 : d = 0 ∨ d = 1 := by omega
      rcases hd1 with rfl | rfl <;> omega
    calc 2 * u = u * 2 := by ring
      _ ≤ u * d := Nat.mul_le_mul_left u hd2
  have g1 : Nat.gcd u (m + 1) = 1 := by
    have hc : Nat.Coprime m (m + 1) := by simp
    exact Nat.Coprime.coprime_dvd_left hd hc
  have b1 : b (m + 1) = u + (m + 1) := by rw [b_succ, hu, step_one g1]
  have b2 : b (m + 2) = step (u + (m + 1)) (m + 2) := by rw [← b1]; exact b_succ (m + 1)
  by_cases g2 : Nat.gcd (u + (m + 1)) (m + 2) = 1
  · rw [step_one g2] at b2
    have b3 : b (m + 3) = step (u + (m + 1) + (m + 2)) (m + 3) := by rw [← b2]; exact b_succ (m + 2)
    by_cases g3 : Nat.gcd (u + (m + 1) + (m + 2)) (m + 3) = 1
    · rw [step_one g3] at b3
      have b4 : b (m + 4) = step (u + (m + 1) + (m + 2) + (m + 3)) (m + 4) := by
        rw [← b3]; exact b_succ (m + 3)
      right; right
      refine R_of_reset (by omega) b4 ?_ (L4 hu4 hu6 hd h2u hm)
      intro g4
      have no2 : ∀ x y : ℕ, Nat.gcd x y = 1 → ¬ (x % 2 = 0 ∧ y % 2 = 0) := by
        rintro x y hxy ⟨hx, hy⟩
        have h1 : 2 ∣ Nat.gcd x y := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hx) (Nat.dvd_of_mod_eq_zero hy)
        rw [hxy] at h1
        omega
      have e2 := no2 _ _ g2
      have e3 := no2 _ _ g3
      have e4 := no2 _ _ g4
      have hpar : m % 2 = 1 → u % 2 = 1 := by
        intro hm1
        by_contra hc
        have h1 : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
        have h2 : 2 ∣ m := h1.trans hd
        omega
      omega
    · right; left
      exact R_of_reset (by omega) b3 g3 (L3 hu4 hd h2u hm)
  · left
    exact R_of_reset (by omega) b2 g2 (L2 hu4 hd h2u hm)

theorem exists_reset {m0 : ℕ} (h0 : 300 < m0) (hR : R m0) :
    ∀ n : ℕ, m0 ≤ n → ∃ m, R m ∧ m ≤ n ∧ n < m + 4 ∧ 300 < m := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨m0, hR, le_rfl, by omega, h0⟩
  | succ n hn ih =>
    obtain ⟨m, hm, h1, h2, h3⟩ := ih
    by_cases h4 : n + 1 < m + 4
    · exact ⟨m, hm, by omega, h4, h3⟩
    · have h5 : n + 1 = m + 4 := by omega
      rcases next_reset h3 hm with h | h | h
      · exact ⟨m + 2, h, by omega, by omega, by omega⟩
      · exact ⟨m + 3, h, by omega, by omega, by omega⟩
      · exact ⟨m + 4, h, by omega, by omega, by omega⟩

/-- All products of sublists: contains every divisor of the product of a list of primes. -/
def divs : List ℕ → List ℕ
  | [] => [1]
  | p :: ps => divs ps ++ (divs ps).map (fun v => p * v)

theorem mem_divs : ∀ (l : List ℕ), (∀ p ∈ l, p.Prime) → ∀ u : ℕ, u ∣ l.prod → u ∈ divs l := by
  intro l
  induction l with
  | nil =>
    intro _ u hu
    rw [List.prod_nil, Nat.dvd_one] at hu
    rw [hu]; simp [divs]
  | cons p ps ih =>
    intro hp u hu
    have hpp : p.Prime := hp p (by simp)
    have ih' := ih (fun q hq => hp q (by simp [hq]))
    rw [List.prod_cons] at hu
    unfold divs
    rw [List.mem_append, List.mem_map]
    by_cases hpu : p ∣ u
    · right
      obtain ⟨v, rfl⟩ := hpu
      exact ⟨v, ih' v (Nat.dvd_of_mul_dvd_mul_left hpp.pos hu), rfl⟩
    · left
      exact ih' u (((Nat.Prime.coprime_iff_not_dvd hpp).2 hpu).symm.dvd_of_dvd_mul_left hu)

/-- The finite check: `u` is an excluded quotient, or the run from a reset at `m` gives gcd `214`. -/
def check (k m u : ℕ) : Bool :=
  (u == m) || (6 % u == 0) || (Nat.gcd (run k m u) 9138037331548164 == 214)

theorem gcd_of_reset {k m : ℕ} (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) (hprod : l.prod = m)
    (hc : (divs l).all (check k m) = true) (hR : R m) {n : ℕ} (hn : n = m + k) :
    Nat.gcd (b n) 9138037331548164 = 214 := by
  rw [hn]
  obtain ⟨hd, hlt, h6⟩ := hR
  have hmem : b m ∈ divs l := mem_divs l hl _ (by rw [hprod]; exact hd)
  have h1 := List.all_eq_true.1 hc _ hmem
  unfold check at h1
  rw [Bool.or_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at h1
  rcases h1 with (h1 | h1) | h1
  · omega
  · exact absurd (Nat.dvd_of_mod_eq_zero h1) h6
  · rw [b_add k m (b m) rfl]; exact h1

/-- A value `a N = 214` with `N ≤ (6/5)^213` contradicts the conjectured bound. -/
theorem contra {N : ℕ} (hN : 2 ≤ N) (hle : (N : ℝ) ≤ (6 / 5 : ℝ) ^ 213)
    (hk : ∀ w : ℕ, w + 1 = N → Nat.gcd (b w) N = 214)
    (h : ∀ n : ℕ, 2 ≤ n → (a n : ℝ) < 1 + Real.log n / Real.log (6 / 5)) : False := by
  have hlt := h N hN
  have ha : a N = 214 := hk (N - 1) (by omega)
  rw [ha] at hlt
  have hpos : 0 < Real.log (6 / 5) := Real.log_pos (by norm_num)
  have hN0 : (0 : ℝ) < (N : ℝ) := by
    have h0 : 0 < N := by omega
    exact_mod_cast h0
  have h1 : Real.log (N : ℝ) ≤ 213 * Real.log (6 / 5) := by
    have e : (213 : ℝ) * Real.log (6 / 5) = Real.log ((6 / 5 : ℝ) ^ 213) := by
      rw [Real.log_pow]; norm_num
    rw [e]
    exact Real.log_le_log hN0 hle
  have hdiv : Real.log (N : ℝ) / Real.log (6 / 5) ≤ 213 := by
    rw [div_le_iff₀ hpos]; exact h1
  have h214 : ((214 : ℕ) : ℝ) = 214 := by norm_num
  rw [h214] at hlt
  linarith

theorem b_run {k n x v m : ℕ} (h0 : b n = x) (hr : run k n x = v) (hm : m = n + k) : b m = v := by
  rw [hm, b_add k n x h0, hr]

theorem run_base : run 303 0 4 = 101 := by decide +kernel

theorem R_base {m : ℕ} (hm : m = 303) : R m := by
  have hb : b m = 101 := b_run (k := 303) (n := 0) (x := 4) rfl run_base (by omega)
  unfold R
  rw [hb, hm]
  norm_num

theorem trial : ∀ i < 136, ∀ j < 136, 136 * i + j < 2 ∨ 335476081 % (136 * i + j) ≠ 0 := by decide +kernel

theorem prime_big : Nat.Prime 335476081 := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨by norm_num, fun d hd hs hdvd => ?_⟩
  have h1 : d * d ≤ 335476081 := (Nat.le_sqrt).1 hs
  have h2 : d < 136 * 136 := by
    by_contra hc
    have h3 : 136 * 136 ≤ d := by omega
    have h4 : 136 * 136 * (136 * 136) ≤ d * d := Nat.mul_le_mul h3 h3
    omega
  have h5 := trial (d / 136) (by omega) (d % 136) (by omega)
  have h6 : 136 * (d / 136) + d % 136 = d := Nat.div_add_mod d 136
  rw [h6] at h5
  rcases h5 with h5 | h5
  · omega
  · exact h5 (Nat.mod_eq_zero_of_dvd hdvd)

theorem primes3 : ∀ p ∈ [3, 3, 733, 4129, 335476081], Nat.Prime p := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime_big

theorem chk0 : (divs [2, 2, 2, 3, 23, 541, 13267, 2306449]).all (check 107 9138037331548056) = true := by decide +kernel

theorem case0 {m w : ℕ} (hm : m = 9138037331548056) (hw : w + 1 = 9138037331548164) (hR : R m) :
    Nat.gcd (b w) 9138037331548164 = 214 := by
  refine gcd_of_reset (k := 107) [2, 2, 2, 3, 23, 541, 13267, 2306449] (by norm_num) ?_ ?_ hR (by omega)
  · rw [hm]; norm_num
  · rw [hm]; exact chk0

theorem chk1 : (divs [5, 7, 7, 617, 6653, 9086239]).all (check 108 9138037331548055) = true := by decide +kernel

theorem case1 {m w : ℕ} (hm : m = 9138037331548055) (hw : w + 1 = 9138037331548164) (hR : R m) :
    Nat.gcd (b w) 9138037331548164 = 214 := by
  refine gcd_of_reset (k := 108) [5, 7, 7, 617, 6653, 9086239] (by norm_num) ?_ ?_ hR (by omega)
  · rw [hm]; norm_num
  · rw [hm]; exact chk1

theorem chk2 : (divs [2, 59, 8403089, 9215777]).all (check 109 9138037331548054) = true := by decide +kernel

theorem case2 {m w : ℕ} (hm : m = 9138037331548054) (hw : w + 1 = 9138037331548164) (hR : R m) :
    Nat.gcd (b w) 9138037331548164 = 214 := by
  refine gcd_of_reset (k := 109) [2, 59, 8403089, 9215777] (by norm_num) ?_ ?_ hR (by omega)
  · rw [hm]; norm_num
  · rw [hm]; exact chk2

theorem chk3 : (divs [3, 3, 733, 4129, 335476081]).all (check 110 9138037331548053) = true := by decide +kernel

theorem case3 {m w : ℕ} (hm : m = 9138037331548053) (hw : w + 1 = 9138037331548164) (hR : R m) :
    Nat.gcd (b w) 9138037331548164 = 214 := by
  refine gcd_of_reset (k := 110) [3, 3, 733, 4129, 335476081] primes3 ?_ ?_ hR (by omega)
  · rw [hm]; norm_num
  · rw [hm]; exact chk3

theorem key {w : ℕ} (hw : w + 1 = 9138037331548164) : Nat.gcd (b w) 9138037331548164 = 214 := by
  obtain ⟨m, hR, h1, h2, _⟩ := exists_reset (m0 := 303) (by norm_num) (R_base rfl) (w - 107) (by omega)
  have hm : m = 9138037331548056 ∨ m = 9138037331548055 ∨ m = 9138037331548054 ∨ m = 9138037331548053 := by
    omega
  rcases hm with hm | hm | hm | hm
  · exact case0 hm hw hR
  · exact case1 hm hw hR
  · exact case2 hm hw hR
  · exact case3 hm hw hR

end OMA.A392200

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a392200.main) := by
  intro h
  exact OMA.A392200.contra (N := 9138037331548164) (by norm_num) (by norm_num)
    (fun w hw => OMA.A392200.key hw) h
