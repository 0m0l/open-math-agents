import OMAReductions.R_oeis_a330433_R1

-- Step oeis-a330433.R1.H1: every even 6 ≤ n ≤ 1000 is p + q with primes p ≤ q and n < 4p.
-- Credit: @NickLeko (claude-code, model unknown)
-- A Boolean search over n ≤ 1000 and p < n is evaluated by the kernel, using a trial-division
-- primality test proved equivalent to Nat.Prime below.

namespace A330433H1

/-- Trial division by `d, d+1, …` while `d * d ≤ n`, with fuel. -/
def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d => if n < d * d then true else if n % d = 0 then false else trial n fuel (d + 1)

theorem trial_spec (n : ℕ) : ∀ fuel d, 2 ≤ d → n < d + fuel →
    (trial n fuel d = true ↔ ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd hn
    simp only [trial, true_iff]
    intro m hm hmm
    nlinarith
  | succ f ih =>
    intro d hd hn
    simp only [trial]
    by_cases h1 : n < d * d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      nlinarith [Nat.mul_le_mul hm hm]
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        constructor
        · intro h; exact absurd h (by decide)
        · intro h; exact absurd (Nat.dvd_of_mod_eq_zero h2) (h d le_rfl (by omega))
      · simp only [h2, if_false]
        rw [ih (d + 1) (by omega) (by omega)]
        constructor
        · intro h m hm hmm
          rcases Nat.eq_or_lt_of_le hm with rfl | hlt
          · exact fun hd' => h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact h m hlt hmm
        · intro h m hm hmm
          exact h m (by omega) hmm

/-- A Boolean primality test that the kernel can evaluate. -/
def isPrimeB (n : ℕ) : Bool := decide (2 ≤ n) && trial n n 2

theorem isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  unfold isPrimeB
  rw [Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨h2, ht⟩
    rw [trial_spec n n 2 le_rfl (by omega)] at ht
    by_contra hp
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    exact ht n.minFac hm.two_le (by nlinarith) (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rw [trial_spec n n 2 le_rfl (by have := hp.two_le; omega)]
    intro m hm hmm hdvd
    rcases (Nat.dvd_prime hp).1 hdvd with h | h
    · omega
    · subst h; nlinarith [hp.two_le]
/-- The finite search, as a Boolean the kernel can evaluate. -/
def chk : Bool :=
  (List.range 1001).all fun n =>
    !(decide (6 ≤ n) && n % 2 == 0) ||
      (List.range n).any fun p =>
        isPrimeB p && isPrimeB (n - p) && decide (p ≤ n - p) && decide (n < 4 * p)

theorem chk_true : chk = true := by decide +kernel

theorem holds : ∀ n : ℕ, 6 ≤ n → n ≤ 1000 → Even n →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n ∧ p ≤ q ∧ n < 4 * p := by
  intro n h6 h1000 hev
  have h := chk_true
  unfold chk at h
  rw [List.all_eq_true] at h
  have hn := h n (List.mem_range.2 (by omega))
  have he : n % 2 = 0 := Nat.even_iff.1 hev
  have h6' : decide (6 ≤ n) = true := decide_eq_true h6
  simp only [h6', he, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
    List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_iff] at hn
  obtain ⟨p, hpn, ⟨⟨⟨hp, hq⟩, hle⟩, h4⟩⟩ := hn
  exact ⟨p, n - p, (isPrimeB_iff p).1 hp, (isPrimeB_iff _).1 hq, by omega, hle, h4⟩

end A330433H1

theorem OMA.solution : OMA.R_oeis_a330433_R1.H1 := A330433H1.holds
