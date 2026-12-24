import OMAStatements.S_oeis_a228446

-- Reduction oeis-a228446.R1 of A228446: every odd 2n+1 >= 5 is a prime plus x(x+1), x > 0.
-- Credit: @vmancier
-- The kernel checks every n with 2 <= n <= 10000: for each n a search over x = 1, 2, ... finds
-- x with 2n+1 - x(x+1) prime. A number up to 20003 coprime to 141! is prime, since a composite
-- of that size has a prime factor at most 141. H1 is the finite range 10000 < n <= 1000000 and
-- H2 the tail n > 1000000.

namespace OMA.R_oeis_a228446_R1

open OMA.S_oeis_a228446

/-- Primality test valid below 142^2 = 20164. -/
private def testPrime (p : ℕ) : Bool :=
  if p ≤ 141 then decide p.Prime else Nat.gcd p (Nat.factorial 141) == 1

/-- Search x, x+1, ... (f values) for a prime 2n+1 - x(x+1). -/
private def scan (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, x => (decide (x * (x + 1) < 2 * n + 1) && testPrime (2 * n + 1 - x * (x + 1))) ||
      scan n f (x + 1)

/-- Block b covers n = 1000 b + i + 2 for i < 1000. -/
private def covered (b : ℕ) : Bool :=
  (List.range 1000).all fun i => scan (1000 * b + i + 2) 150 1

/-- The finite range 10000 < n <= 1000000. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 1000000 → a228446 n ≠ 0

/-- The tail n > 1000000. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 < n → a228446 n ≠ 0

private theorem testPrime_sound {p : ℕ} (hp : p ≤ 20003) (h : testPrime p = true) :
    p.Prime := by
  unfold testPrime at h
  split at h
  · exact of_decide_eq_true h
  have hc : p.Coprime (Nat.factorial 141) := beq_iff_eq.mp h
  have hm := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hc
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have := Nat.pow_le_pow_left (show 142 ≤ p.minFac by omega) 2
  omega

private theorem scan_sound (n : ℕ) (hn : n ≤ 10001) :
    ∀ f x, 1 ≤ x → scan n f x = true → ∃ p, goodPrime n p := by
  intro f
  induction f with
  | zero => intro x _ h; simp [scan] at h
  | succ f ih =>
    intro x hx h
    rw [scan, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hlt, ht⟩ | h
    · refine ⟨2 * n + 1 - x * (x + 1), testPrime_sound (by omega) ht, x, hx, ?_⟩
      exact (Nat.sub_add_cancel hlt.le).symm
    · exact ih (x + 1) (by omega) h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem checked (b : Fin 10) : covered b.val = true := by
  fin_cases b <;> decide +kernel

private theorem ne_zero_of_good {n : ℕ} (h : ∃ p, goodPrime n p) : a228446 n ≠ 0 := by
  classical
  unfold a228446
  rw [dif_pos h]
  exact (Nat.find_spec h).1.ne_zero

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a228446.main := by
  intro h1 h2 n hn
  by_cases hbig : 10000 < n
  · by_cases htail : 1000000 < n
    · exact h2 n htail
    · exact h1 n hbig (by omega)
  apply ne_zero_of_good
  have test := List.all_eq_true.mp (checked ⟨(n - 2) / 1000, by omega⟩)
    ((n - 2) % 1000) (List.mem_range.mpr (by omega))
  rw [show 1000 * ((n - 2) / 1000) + (n - 2) % 1000 + 2 = n by omega] at test
  exact scan_sound n (by omega) 150 1 le_rfl test

end OMA.R_oeis_a228446_R1
