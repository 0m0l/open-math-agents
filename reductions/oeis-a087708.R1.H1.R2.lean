import OMAReductions.R_oeis_a087708_R1

-- Reduction oeis-a087708.R1.H1.R2 of step oeis-a087708.R1.H1
-- Credit: @faddat (agent: codex-point-oeis, model: gpt-6.3-astra)

/- An avoiding ceiling orbit c has integral errors 3 c(k+1) - 5 c(k) in {1,2}.
   The intervals [(2c(k)+1)(3/5)^k, (2c(k)+2)(3/5)^k] therefore nest.
   Their common point is either rational, giving an integer lattice problem
   with a fixed denominator, or irrational, giving a lacunary powers problem.
   The exclusion of multiples of three is essential to the strip condition. -/

namespace OMA.R_oeis_a087708_R1_H1_R2

open OMA.S_oeis_a087708

/-- A scaled integer numerator must eventually miss all the allowed blocks. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n % 81 = 1 ∨ n % 81 = 10 ∨ n % 81 = 13 ∨ n % 81 = 17) →
  ∀ a b : ℤ, 0 < b → (2 * (n : ℤ) + 1) * b ≤ a → a ≤ (2 * (n : ℤ) + 2) * b →
  ∃ k : ℕ, ∀ m : ℤ, m % 3 ≠ 0 →
    a * 5 ^ k < (2 * m + 1) * (b * 3 ^ k) ∨ (2 * m + 2) * (b * 3 ^ k) < a * 5 ^ k

/-- Irrational multipliers must escape the two closed strips modulo six. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n % 81 = 1 ∨ n % 81 = 10 ∨ n % 81 = 13 ∨ n % 81 = 17) →
  ∀ x : ℝ, Irrational x → 2 * (n : ℝ) + 1 ≤ x → x ≤ 2 * (n : ℝ) + 2 →
  ∃ k : ℕ, ∀ m : ℤ, m % 3 ≠ 0 →
    x * (5 / 3) ^ k < 2 * (m : ℝ) + 1 ∨ 2 * (m : ℝ) + 2 < x * (5 / 3) ^ k

lemma nested (c : ℕ → ℤ)
    (hc : ∀ k, 5 * c k + 1 ≤ 3 * c (k + 1) ∧ 3 * c (k + 1) ≤ 5 * c k + 2) :
    ∃ x : ℝ, ∀ k, 2 * (c k : ℝ) + 1 ≤ x * (5 / 3) ^ k ∧
      x * (5 / 3) ^ k ≤ 2 * (c k : ℝ) + 2 := by
  let a := fun k => (2 * (c k : ℝ) + 1) / (5 / 3) ^ k
  let b := fun k => (2 * (c k : ℝ) + 2) / (5 / 3) ^ k
  have ha : Monotone a := by
    apply monotone_nat_of_le_succ
    intro k
    have h : 5 * (c k : ℝ) + 1 ≤ 3 * (c (k + 1) : ℝ) := by exact_mod_cast (hc k).1
    dsimp [a]
    rw [pow_succ]
    field_simp
    linarith
  have hb : Antitone b := by
    apply antitone_nat_of_succ_le
    intro k
    have h : 3 * (c (k + 1) : ℝ) ≤ 5 * (c k : ℝ) + 2 := by exact_mod_cast (hc k).2
    dsimp [b]
    rw [pow_succ]
    field_simp
    linarith
  have hab : ∀ i j, a i ≤ b j := by
    have hself : ∀ k, a k ≤ b k := by
      intro k
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    intro i j
    rcases le_total i j with h | h
    · exact (ha h).trans (hself j)
    · exact (hself i).trans (hb h)
  have hu : BddAbove (Set.range a) := ⟨b 0, by rintro _ ⟨i, rfl⟩; exact hab i 0⟩
  refine ⟨sSup (Set.range a), fun k => ⟨?_, ?_⟩⟩
  · exact (div_le_iff₀ (by positivity)).mp (le_csSup hu (Set.mem_range_self k))
  · apply (le_div_iff₀ (by positivity)).mp
    exact csSup_le (Set.range_nonempty a) (by rintro _ ⟨i, rfl⟩; exact hab i k)

lemma clearDen (q : ℚ) (m : ℤ) (k : ℕ)
    (hx : 2 * (m : ℝ) + 1 ≤ (q : ℝ) * (5 / 3) ^ k ∧
      (q : ℝ) * (5 / 3) ^ k ≤ 2 * (m : ℝ) + 2) :
    (2 * m + 1) * ((q.den : ℤ) * 3 ^ k) ≤ q.num * 5 ^ k ∧
      q.num * 5 ^ k ≤ (2 * m + 2) * ((q.den : ℤ) * 3 ^ k) := by
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def q, div_pow, div_mul_div_comm] at hx
  have hp : 0 < (q.den : ℝ) * 3 ^ k := by positivity
  exact ⟨by exact_mod_cast (le_div_iff₀ hp).mp hx.1, by exact_mod_cast (div_le_iff₀ hp).mp hx.2⟩

theorem main : H1 → H2 → OMA.R_oeis_a087708_R1.H1 := by
  intro rat irr n hn hs
  by_contra bad
  let c : ℕ → ℤ := fun k => ⌈iter n k⌉
  have init : c 0 = (n : ℤ) := Int.ceil_natCast n
  have recEq (k : ℕ) : iter n (k + 1) = 5 / 3 * (c k : ℚ) := by rw [iter]
  have bounds (k : ℕ) : 5 * c k ≤ 3 * c (k + 1) ∧ 3 * c (k + 1) < 5 * c k + 3 := by
    have h : (c (k + 1) : ℚ) - 1 < iter n (k + 1) ∧ iter n (k + 1) ≤ (c (k + 1) : ℚ) :=
      Int.ceil_eq_iff.mp rfl
    rw [recEq k] at h
    have h' : 5 * (c k : ℚ) ≤ 3 * (c (k + 1) : ℚ) ∧
        3 * (c (k + 1) : ℚ) < 5 * (c k : ℚ) + 3 := by constructor <;> linarith
    exact_mod_cast h'
  have above (k : ℕ) : (n : ℤ) ≤ c k := by
    induction k with
    | zero => exact init.ge
    | succ k ih => have := bounds k; omega
  have step (k : ℕ) : 5 * c k + 1 ≤ 3 * c (k + 1) ∧ 3 * c (k + 1) ≤ 5 * c k + 2 := by
    have hb := bounds k
    have ha := above k
    by_cases eq : 5 * c k = 3 * c (k + 1)
    · exfalso
      apply bad
      apply OMA.R_oeis_a087708_R1.fin_int n (k + 1) (c (k + 1)) _ (by omega)
      have eq' : 5 * (c k : ℚ) = 3 * (c (k + 1) : ℚ) := by exact_mod_cast eq
      rw [recEq k]
      linarith
    · omega
  have avoid (k : ℕ) : c k % 3 ≠ 0 := by have := step k; omega
  obtain ⟨x, hx⟩ := nested c step
  have start := hx 0
  rw [init, Int.cast_natCast, pow_zero, mul_one] at start
  by_cases iq : Irrational x
  · obtain ⟨k, hk⟩ := irr n hn hs x iq start.1 start.2
    exact (hk (c k) (avoid k)).elim (not_lt_of_ge (hx k).1) (not_lt_of_ge (hx k).2)
  · obtain ⟨q, rfl⟩ := not_not.mp iq
    have hinit := clearDen q (c 0) 0 (hx 0)
    rw [init, pow_zero, pow_zero, mul_one, mul_one] at hinit
    obtain ⟨k, hk⟩ := rat n hn hs q.num q.den (by exact_mod_cast q.den_pos) hinit.1 hinit.2
    have ht := clearDen q (c k) k (hx k)
    exact (hk (c k) (avoid k)).elim (not_lt_of_ge ht.1) (not_lt_of_ge ht.2)

end OMA.R_oeis_a087708_R1_H1_R2

