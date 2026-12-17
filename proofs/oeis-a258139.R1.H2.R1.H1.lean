import OMAReductions.R_oeis_a258139_R1_H2_R1

-- Step oeis-a258139.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a258139.R1.H2.R1
-- Credit: @ajghergich
-- H1 := ∀ n : ℕ, n ∉ ({0, 1, 12, 28, 102, 117, 168, 4079} : Finset ℕ) → 40 < n → n ≤ 400 →
--         ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * n + 2
-- A Boolean search over primes p < 50, checked by the kernel for every 40 < n ≤ 400 off the list.
-- The trial-division checker `pl`/`pr` is adapted from proofs/OeisA229969.conjecture_3b.R1.H2.R1.H1.lean.

namespace OMA.A258139H2H1

def pl : ℕ → ℕ → ℕ → Bool
  | 0, x, d => Nat.blt x (d * d)
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && pl f x (d + 2))

theorem pl_sound : ∀ f x d, pl f x d = true → ∀ m, d ≤ m → m * m ≤ x → m % 2 = d % 2 → x % m ≠ 0 := by
  intro f
  induction f with
  | zero =>
    intro x d h m hm hmx _
    simp only [pl, Nat.blt_eq] at h
    nlinarith [Nat.mul_le_mul hm hm]
  | succ f ih =>
    intro x d h m hm hmx hpar
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · nlinarith [Nat.mul_le_mul hm hm]
    · rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · omega
      · exact ih x (d + 2) h2 m (by omega) hmx (by omega)

def pr (x : ℕ) : Bool := Nat.beq x 2 || (Nat.blt 2 x && Nat.blt 0 (x % 2) && pl x x 3)

theorem pr_sound (x : ℕ) (h : pr x = true) : x.Prime := by
  simp only [pr, Bool.or_eq_true, Nat.beq_eq, Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with rfl | ⟨⟨h1, h2⟩, h3⟩
  · exact Nat.prime_two
  · by_contra hp
    have h4 := Nat.minFac_prime (show x ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < x by omega) hp
    have hd := Nat.minFac_dvd x
    have hodd : x.minFac % 2 = 1 := by
      rcases h4.eq_two_or_odd with h5 | h5
      · rw [h5] at hd; omega
      · exact h5
    rcases Nat.eq_or_lt_of_le h4.two_le with h5 | h5
    · omega
    · exact pl_sound _ _ _ h3 _ (by omega) (by nlinarith) (by omega) (Nat.mod_eq_zero_of_dvd hd)

/-- `n` is one of the excluded indices in the window, or some prime `p < 50` makes
`6 n + 2 - p ^ 2` a prime. -/
def ok (n : ℕ) : Bool :=
  Nat.beq n 102 || Nat.beq n 117 || Nat.beq n 168 ||
  (List.range 50).any fun p => pr p && Nat.blt (p * p) (6 * n + 2) && pr (6 * n + 2 - p * p)

theorem ok_sound (n : ℕ) (h : ok n = true) (h102 : n ≠ 102) (h117 : n ≠ 117) (h168 : n ≠ 168) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ^ 2 + q = 6 * n + 2 := by
  simp only [ok, Bool.or_eq_true, Nat.beq_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, Nat.blt_eq] at h
  rcases h with ((h | h) | h) | ⟨p, _, ⟨hp, hlt⟩, hq⟩
  · exact absurd h h102
  · exact absurd h h117
  · exact absurd h h168
  · exact ⟨p, 6 * n + 2 - p * p, pr_sound p hp, pr_sound _ hq, by rw [pow_two]; omega⟩

/-- `ok` holds at `41, …, 40 + k`. -/
def allOk : ℕ → Bool
  | 0 => true
  | k + 1 => ok (41 + k) && allOk k

theorem allOk_sound : ∀ k, allOk k = true → ∀ n, 40 < n → n ≤ 40 + k → ok n = true := by
  intro k
  induction k with
  | zero => intro _ n h1 h2; omega
  | succ k ih =>
    intro h n h1 h2
    simp only [allOk, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge n (41 + k) with hlt | hge
    · exact ih h.2 n h1 (by omega)
    · rw [show n = 41 + k by omega]; exact h.1

def hall : allOk 360 = true := by decide +kernel

end OMA.A258139H2H1

open OMA.A258139H2H1 in
theorem OMA.solution : OMA.R_oeis_a258139_R1_H2_R1.H1 := by
  intro n hex h1 h2
  have h102 : n ≠ 102 := fun h => hex (by subst h; decide)
  have h117 : n ≠ 117 := fun h => hex (by subst h; decide)
  have h168 : n ≠ 168 := fun h => hex (by subst h; decide)
  exact ok_sound n (allOk_sound 360 hall n h1 (by omega)) h102 h117 h168
