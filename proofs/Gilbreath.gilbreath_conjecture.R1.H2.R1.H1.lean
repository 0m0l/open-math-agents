import OMAReductions.R_Gilbreath_gilbreath_conjecture_R1_H2_R1
import Mathlib

-- Credit: adapted from the merged proof `proofs/Gilbreath.gilbreath_conjecture.R1.H1.lean`
-- by @ivillar (prime certification by trial division, `Nat.count` chain, `Nat.nth_count`,
-- and the q18-by-q18 difference table), extended from 501 to 502 primes.
-- Reduction Gilbreath.gilbreath_conjecture.R1.H2.R1 by @Alewawa.
-- AI-assisted (Claude).

/-! Row `500` of Gilbreath's difference table begins `1, 2`. The first 502 primes are
certified in the kernel as a chain of consecutive primes (so `Nat.nth Nat.Prime j` is the
`j`-th entry, via `Nat.nth_count`), `Gilbreath.d k n` is identified with entry `n` of the
`k`-th iterated absolute-difference q18 of that list, and q18 `500` is evaluated by
`decide +kernel`. -/

namespace OMA.Step_Gilbreath_gilbreath_conjecture_R1_H2_R1_H1

-- ### Primality certificates

/-- Trial division of `n` by `d, d + 1, ...`, for at most `fuel` divisors, succeeding once
`d * d > n`. Running out of fuel counts as failure. -/
def q0 (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if n < d * d then true else (n % d != 0) && q0 n fuel (d + 1)

theorem q1 (n : ℕ) : ∀ fuel d : ℕ, q0 n fuel d = true →
    ∀ m : ℕ, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [q0] at h
  | succ fuel ih =>
    intro d h m hdm hmn hdiv
    unfold q0 at h
    by_cases hlt : n < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [if_neg hlt] at h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases Nat.eq_or_lt_of_le hdm with rfl | hlt'
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (d + 1) h.2 m hlt' hmn hdiv

/-- A sound Boolean primality test. -/
def q2 (n : ℕ) : Bool := decide (2 ≤ n) && q0 n n 2

theorem q3 {n : ℕ} (h : q2 n = true) : Nat.Prime n := by
  simp only [q2, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hd⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hne : n ≠ 1 := by omega
  have hmin := (Nat.minFac_prime hne).two_le
  exact q1 n n 2 hd (Nat.minFac n) hmin (by nlinarith) (Nat.minFac_dvd n)

/-- `m` has a divisor in `[d, d + fuel)` strictly between `1` and `m`. -/
def q4 (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => (decide (2 ≤ d) && decide (d < m) && m % d == 0) || q4 m f (d + 1)

theorem q5 (m : ℕ) : ∀ f d : ℕ, q4 m f d = true → ¬ Nat.Prime m := by
  intro f
  induction f with
  | zero => intro d h; simp [q4] at h
  | succ f ih =>
    intro d h hp
    simp only [q4, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨h2, hlt⟩, hmod⟩ | h
    · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
    · exact ih (d + 1) h hp

/-- Every `m` in `[s, s + c)` is not prime. -/
def q6 (s : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => q4 (s + c) 64 2 && q6 s c

theorem q7 (s : ℕ) : ∀ c : ℕ, q6 s c = true → ∀ m, s ≤ m → m < s + c → ¬ Nat.Prime m := by
  intro c
  induction c with
  | zero => intro _ m q23 h2; omega
  | succ c ih =>
    intro h m q23 h2
    simp only [q6, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge m (s + c) with hlt | hge
    · exact ih h.2 m q23 hlt
    · have : m = s + c := by omega
      subst this
      exact q5 _ _ _ h.1

/-- Consecutive primes: `q` is prime, `q < q'`, and nothing strictly between is prime. -/
def q8 : List ℕ → Bool
  | [] => true
  | [q] => q2 q
  | q :: q' :: rest => q2 q && decide (q < q') && q6 (q + 1) (q' - q - 1) &&
      q8 (q' :: rest)

theorem q9 {q q' : ℕ} (hq : Nat.Prime q) (hlt : q < q')
    (hgap : ∀ m, q + 1 ≤ m → m < q' → ¬ Nat.Prime m) :
    Nat.count Nat.Prime q' = Nat.count Nat.Prime q + 1 := by
  have key : ∀ t, t ≤ q' - q - 1 → Nat.count Nat.Prime (q + 1 + t) = Nat.count Nat.Prime q + 1 := by
    intro t
    induction t with
    | zero => intro _; rw [Nat.add_zero, Nat.count_succ, if_pos hq]
    | succ t ih =>
      intro ht
      rw [← Nat.add_assoc, Nat.count_succ, if_neg (hgap _ (by omega) (by omega)), ih (by omega)]
  have := key (q' - q - 1) le_rfl
  rwa [show q + 1 + (q' - q - 1) = q' by omega] at this

theorem q10 : ∀ (l : List ℕ) (q i : ℕ), q8 (q :: l) = true → Nat.count Nat.Prime q = i →
    ∀ j < l.length + 1, Nat.Prime ((q :: l).getD j 0) ∧
      Nat.count Nat.Prime ((q :: l).getD j 0) = i + j := by
  intro l
  induction l with
  | nil =>
    intro q i h hc j hj
    have : j = 0 := by simp at hj; omega
    subst this
    exact ⟨q3 (by simpa [q8] using h), by simpa using hc⟩
  | cons q' rest ih =>
    intro q i h hc j hj
    simp only [q8, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hp, hlt⟩, hgap⟩, hrest⟩ := h
    have hqp := q3 hp
    have hc' : Nat.count Nat.Prime q' = i + 1 := by
      rw [q9 hqp hlt (fun m q23 h2 => q7 _ _ hgap m q23 (by omega)), hc]
    rcases j with _ | j
    · exact ⟨hqp, by simpa using hc⟩
    · have := ih q' (i + 1) hrest hc' j (by simp at hj ⊢; omega)
      simp only [List.getD_cons_succ]
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact this

-- ### The first 502 primes

/-- The primes up to `3583`, the `501`-st prime (counting from `0`). -/
def q11 : List ℕ := (List.range 3584).filter q2

theorem q12 : q8 q11 = true ∧ q11.length = 502 ∧ q11.getD 0 0 = 2 := by decide +kernel

theorem q13 (j : ℕ) (hj : j ≤ 501) : Nat.nth Nat.Prime j = q11.getD j 0 := by
  obtain ⟨hch, hlen, h0⟩ := q12
  have hc2 : Nat.count Nat.Prime 2 = 0 := by decide
  cases hL : q11 with
  | nil => rw [hL] at hlen; simp at hlen
  | cons q rest =>
    rw [hL] at hch hlen h0
    simp only [List.getD_cons_zero] at h0
    subst h0
    obtain ⟨hp, hc⟩ := q10 rest 2 0 hch hc2 j (by simp at hlen; omega)
    rw [Nat.zero_add] at hc
    conv_lhs => rw [← hc]
    exact Nat.nth_count hp

-- ### Rows of absolute differences

/-- `|a - b|` on natural numbers. -/
def q14 (a b : ℕ) : ℕ := if a ≤ b then b - a else a - b

/-- Absolute differences of neighbours. -/
def q15 : List ℕ → List ℕ
  | a :: b :: t => q14 a b :: q15 (b :: t)
  | _ => []

theorem q16 : ∀ l : List ℕ, (q15 l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by simp [q15, q16 (b :: t)]

theorem q17 : ∀ (l : List ℕ) (n : ℕ), n + 1 < l.length →
    (q15 l).getD n 0 = q14 (l.getD n 0) (l.getD (n + 1) 0)
  | [], n, h => by simp at h
  | [_], n, h => by simp at h
  | a :: b :: t, 0, _ => by simp [q15]
  | a :: b :: t, n + 1, h => by
    simp only [q15, List.getD_cons_succ]
    exact q17 (b :: t) n (by simp at h ⊢; omega)

/-- Row `k` of the difference table of the first 502 primes. -/
def q18 : ℕ → List ℕ
  | 0 => q11
  | k + 1 => q15 (q18 k)

theorem q19 (k : ℕ) : (q18 k).length = 502 - k := by
  induction k with
  | zero => exact q12.2.1
  | succ k ih => rw [q18, q16, ih]; omega

theorem q20 (k n : ℕ) :
    Gilbreath.d (k + 1) n = Int.natAbs ((Gilbreath.d k (n + 1) : ℤ) - Gilbreath.d k n) := rfl

theorem q21 : ∀ k n : ℕ, n + k ≤ 501 → Gilbreath.d k n = (q18 k).getD n 0 := by
  intro k
  induction k with
  | zero => intro n hn; exact q13 n (by omega)
  | succ k ih =>
    intro n hn
    rw [q20, ih n (by omega), ih (n + 1) (by omega), q18,
      q17 _ _ (by rw [q19]; omega), q14]
    split_ifs with h <;> omega

-- ### The check

theorem q22 : (q18 500).getD 0 0 = 1 ∧ (q18 500).getD 1 0 = 2 := by decide +kernel

theorem q23 : Gilbreath.d 500 0 = 1 ∧ Gilbreath.d 500 1 = 2 := by
  rw [q21 500 0 (by norm_num), q21 500 1 (by norm_num)]
  exact q22

end OMA.Step_Gilbreath_gilbreath_conjecture_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1.H1 :=
  OMA.Step_Gilbreath_gilbreath_conjecture_R1_H2_R1_H1.q23
