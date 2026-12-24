import OMAStatements.S_oeis_a292876

-- Reduction oeis-a292876.R1 of A292876: the orbit of every n >= 2 under
-- A039653 (n -> sigma(n) - 1) reaches a prime.
-- Credit: @vmancier
-- The kernel runs the orbit of every 2 <= k <= 200 (values stay below 1000) with
-- the statement's own map and stops at a prime; primality below 143^2 = 20449 is decided by
-- coprimality with 142!. H1 is the finite range 200 < k <= 100000 and H2 the tail k > 100000.

namespace OMA.R_oeis_a292876_R1

open OMA.S_oeis_a292876

/-- Primality test, sound below 143^2 = 20449. -/
private def testPrime (p : ℕ) : Bool :=
  if p ≤ 142 then decide p.Prime else Nat.gcd p (Nat.factorial 142) == 1

/-- Follow the orbit for at most fuel steps, staying below 20000, until a prime. -/
private def go : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, v => decide (v < 20000) && (testPrime v || go fuel (step v))

/-- Block b covers k = 100 b + i for i < 100 (2 <= k <= 200). -/
private def covered (b : ℕ) : Bool :=
  (List.range 100).all fun i =>
    decide (100 * b + i < 2) || decide (200 < 100 * b + i) || go 20 (100 * b + i)

/-- The finite range 200 < k <= 100000. -/
def H1 : Prop :=
  ∀ k : ℕ, 200 < k → k ≤ 100000 → ∃ j : ℕ, (step^[j] k).Prime

/-- The tail k > 100000. -/
def H2 : Prop :=
  ∀ k : ℕ, 100000 < k → ∃ j : ℕ, (step^[j] k).Prime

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

private theorem go_sound : ∀ fuel v, go fuel v = true → ∃ j : ℕ, (step^[j] v).Prime := by
  intro fuel
  induction fuel with
  | zero => intro v h; simp [go] at h
  | succ fuel ih =>
    intro v h
    rw [go, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨hv, h | h⟩ := h
    · exact ⟨0, testPrime_sound (p := v) (by omega) h⟩
    · obtain ⟨j, hj⟩ := ih (step v) h
      exact ⟨j + 1, by rw [Function.iterate_succ_apply]; exact hj⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
private theorem checked (b : Fin 3) : covered b.val = true := by
  fin_cases b <;> decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a292876.main := by
  intro h1 h2 k hk
  by_cases hbig : 200 < k
  · by_cases htail : 100000 < k
    · exact h2 k htail
    · exact h1 k hbig (by omega)
  have test := List.all_eq_true.mp (checked ⟨k / 100, by omega⟩) (k % 100)
    (List.mem_range.mpr (by omega))
  rw [show 100 * (k / 100) + k % 100 = k by omega, Bool.or_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, decide_eq_true_eq] at test
  rcases test with (h | h) | h
  · omega
  · omega
  · exact go_sound 20 k h

end OMA.R_oeis_a292876_R1
