import OMAStatements.S_oeis_a248623

-- Reduction oeis-a248623.R1 of A248623: for 1 <= k <= n the open interval (k n, (k + 1) n)
-- contains a prime, except for (n, k) = (1, 1).
-- Credit: @vmancier
-- The kernel checks every pair with n <= 100 by a search over p = k n + 1, k n + 2, ...;
-- primality below 143^2 = 20449 is decided by coprimality with 142!.
-- H1 is the finite range 100 < n <= 1000 and H2 the tail n > 1000.

namespace OMA.R_oeis_a248623_R1

/-- Primality test, sound below 143^2 = 20449. -/
private def testPrime (p : ℕ) : Bool :=
  if p ≤ 142 then decide p.Prime else Nat.gcd p (Nat.factorial 142) == 1

/-- Search p, p + 1, ... (f values) for a prime in (k n, (k + 1) n). -/
private def scan (n k : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, p => (decide (k * n < p) && decide (p < (k + 1) * n) && testPrime p) ||
      scan n k f (p + 1)

/-- Row n: every k = i + 1 with i < n. -/
private def row (n : ℕ) : Bool :=
  (List.range n).all fun i => (n == 1 && i == 0) || scan n (i + 1) n ((i + 1) * n + 1)

/-- Block b checks n = 10 b + j + 1 for j < 10. -/
private def covered (b : ℕ) : Bool :=
  (List.range 10).all fun j => row (10 * b + j + 1)

/-- The finite range 100 < n <= 1000. -/
def H1 : Prop :=
  ∀ n k : ℕ, 100 < n → n ≤ 1000 → 1 ≤ k → k ≤ n →
    ∃ p : ℕ, k * n < p ∧ p < (k + 1) * n ∧ p.Prime

/-- The tail n > 1000. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1000 < n → 1 ≤ k → k ≤ n →
    ∃ p : ℕ, k * n < p ∧ p < (k + 1) * n ∧ p.Prime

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

private theorem scan_sound (n k : ℕ) (hb : (k + 1) * n ≤ 20000) :
    ∀ f p, scan n k f p = true → ∃ p : ℕ, k * n < p ∧ p < (k + 1) * n ∧ p.Prime := by
  intro f
  induction f with
  | zero => intro p h; simp [scan] at h
  | succ f ih =>
    intro p h
    rw [scan, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      decide_eq_true_eq] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩ | h
    · exact ⟨p, h1, h2, testPrime_sound (by omega) h3⟩
    · exact ih (p + 1) h

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem checked (b : Fin 10) : covered b.val = true := by
  fin_cases b <;> decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248623.main := by
  intro h1 h2 n k hk hkn hne
  by_cases hbig : 100 < n
  · by_cases htail : 1000 < n
    · exact h2 n k htail hk hkn
    · exact h1 n k hbig (by omega) hk hkn
  have hr := List.all_eq_true.mp (checked ⟨(n - 1) / 10, by omega⟩) ((n - 1) % 10)
    (List.mem_range.mpr (by omega))
  rw [show 10 * ((n - 1) / 10) + (n - 1) % 10 + 1 = n by omega] at hr
  have t := List.all_eq_true.mp hr (k - 1) (List.mem_range.mpr (by omega))
  rw [show k - 1 + 1 = k by omega, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    beq_iff_eq] at t
  rcases t with ⟨rfl, hk0⟩ | t
  · exact absurd (by rw [show k = 1 by omega]) hne
  · have hb : (k + 1) * n ≤ 20000 :=
      (Nat.mul_le_mul (show k + 1 ≤ 101 by omega) (show n ≤ 100 by omega)).trans (by norm_num)
    exact scan_sound n k hb n (k * n + 1) t

end OMA.R_oeis_a248623_R1
