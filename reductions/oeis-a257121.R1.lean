import OMAStatements.S_oeis_a257121

-- Reduction oeis-a257121.R1 of A257121: every n > 0 is x + y with x, y distinct terms of
-- A257121, one of them even.
-- Credit: @vmancier
-- The kernel checks every 1 <= n <= 2000 by a search over x = 0, 1, ...; a term m is certified
-- by r <= 2 with 9m + 3r - 1 and 9m + 3r + 1 prime, primality below 143^2 = 20449 by
-- coprimality with 142!. H1 is the finite range 2000 < n <= 100000 and H2 the tail n > 100000.

namespace OMA.R_oeis_a257121_R1

open OMA.S_oeis_a257121

/-- Primality test, sound below 143^2 = 20449. -/
private def testPrime (p : ℕ) : Bool :=
  if p ≤ 142 then decide p.Prime else Nat.gcd p (Nat.factorial 142) == 1

/-- Term test with r = 0, 1, 2. -/
private def isT (m : ℕ) : Bool :=
  (List.range 3).any fun r => testPrime (9 * m + 3 * r - 1) && testPrime (9 * m + 3 * r + 1)

/-- Search x = x0, x0 + 1, ... (f values) for a valid split of n. -/
private def scan (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, x => (decide (x ≤ n) && isT x && isT (n - x) && decide (x ≠ n - x) &&
      (decide (Even x) || decide (Even (n - x)))) || scan n f (x + 1)

/-- Block b covers n = 200 b + i + 1 for i < 200. -/
private def covered (b : ℕ) : Bool :=
  (List.range 200).all fun i => scan (200 * b + i + 1) 2001 0

/-- The finite range 2000 < n <= 100000. -/
def H1 : Prop :=
  ∀ n : ℕ, 2000 < n → n ≤ 100000 →
    ∃ x y : ℕ, IsTerm x ∧ IsTerm y ∧ x ≠ y ∧ (Even x ∨ Even y) ∧ x + y = n

/-- The tail n > 100000. -/
def H2 : Prop :=
  ∀ n : ℕ, 100000 < n →
    ∃ x y : ℕ, IsTerm x ∧ IsTerm y ∧ x ≠ y ∧ (Even x ∨ Even y) ∧ x + y = n

private theorem testPrime_sound {p : ℕ} (hp : p < 20449) (h : testPrime p = true) : p.Prime := by
  unfold testPrime at h
  split at h
  · exact of_decide_eq_true h
  have hc : p.Coprime (Nat.factorial 142) := beq_iff_eq.mp h
  have hm := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hc
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have := Nat.pow_le_pow_left (show 143 ≤ p.minFac by omega) 2
  omega

private theorem isT_sound {m : ℕ} (hm : m ≤ 2000) (h : isT m = true) : IsTerm m := by
  unfold isT at h
  obtain ⟨r, hr, h⟩ := List.any_eq_true.mp h
  rw [List.mem_range] at hr
  rw [Bool.and_eq_true] at h
  exact ⟨r, by omega, testPrime_sound (by omega) h.1, testPrime_sound (by omega) h.2⟩

private theorem scan_sound (n : ℕ) (hn : n ≤ 2000) :
    ∀ f x, scan n f x = true →
      ∃ x y : ℕ, IsTerm x ∧ IsTerm y ∧ x ≠ y ∧ (Even x ∨ Even y) ∧ x + y = n := by
  intro f
  induction f with
  | zero => intro x h; simp [scan] at h
  | succ f ih =>
    intro x h
    rw [scan, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hx, h1⟩, h2⟩, hne⟩, hev⟩ := h
      exact ⟨x, n - x, isT_sound (by omega) h1, isT_sound (by omega) h2, hne, hev, by omega⟩
    · exact ih (x + 1) h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem checked (b : Fin 10) : covered b.val = true := by
  fin_cases b <;> decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257121.main := by
  intro h1 h2 n hn
  by_cases hbig : 2000 < n
  · by_cases htail : 100000 < n
    · exact h2 n htail
    · exact h1 n hbig (by omega)
  have test := List.all_eq_true.mp (checked ⟨(n - 1) / 200, by omega⟩)
    ((n - 1) % 200) (List.mem_range.mpr (by omega))
  rw [show 200 * ((n - 1) / 200) + (n - 1) % 200 + 1 = n by omega] at test
  exact scan_sound n (by omega) 2001 0 test

end OMA.R_oeis_a257121_R1
