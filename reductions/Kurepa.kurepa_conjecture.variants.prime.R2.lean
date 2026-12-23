import FormalConjectures.Paper.Kurepa

/-! A bounded verification and the complementary prime case of Kurepa's conjecture.

Credit: @bigdegenenergy
-/

namespace OMA.R_Kurepa_kurepa_conjecture_variants_prime_R2

/-- After `n` iterations, the two accumulators are `n!` and `!n` modulo `p`. -/
private theorem fold_residues (p n : ℕ) :
    (List.range n).foldl
        (fun (a : ℕ × ℕ) k => ((a.1 * (k + 1)) % p, (a.2 + a.1) % p))
        (1 % p, 0) = (n.factorial % p, Kurepa.left_factorial n % p) := by
  induction n with
  | zero => simp [Kurepa.left_factorial]
  | succ n ih =>
    rw [List.range_succ, List.foldl_concat, ih]
    simp only [Kurepa.left_factorial, Finset.sum_range_succ, Nat.factorial_succ, Prod.mk.injEq]
    constructor
    · rw [Nat.mul_comm (n + 1), Nat.mod_mul_mod]
    · simp only [Nat.mod_add_mod, Nat.add_mod_mod]

/-- A Boolean block check is enough: a prime greater than two cannot be skipped
by either the lower-bound check or the trial-division filter. -/
private theorem block_sound (b : ℕ)
    (h : (List.range' (100 * b) 100).all (fun p =>
      (p ≤ 2) || (List.range' 2 98).any (fun d => (d < p) && (p % d == 0)) ||
        ((List.range p).foldl
          (fun (a : ℕ × ℕ) k => ((a.1 * (k + 1)) % p, (a.2 + a.1) % p))
          (1 % p, 0)).2 != 0) = true)
    (p : ℕ) (hp : 2 < p) (hprime : p.Prime) (hb : p / 100 = b) :
    Kurepa.left_factorial p % p ≠ 0 := by
  have hmem : p ∈ List.range' (100 * b) 100 := by
    rw [List.mem_range']
    exact ⟨p % 100, by omega, by omega⟩
  have hcheck := List.all_eq_true.mp h p hmem
  have htrial : (List.range' 2 98).any (fun d => (d < p) && (p % d == 0)) = false := by
    apply Bool.eq_false_iff.mpr
    intro hall
    obtain ⟨d, hd, hdiv⟩ := List.any_eq_true.mp hall
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hdiv
    have hd' : d ≠ 1 := by
      have := List.left_le_of_mem_range' hd
      omega
    have heq := (hprime.dvd_iff_eq hd').mp (Nat.dvd_of_mod_eq_zero hdiv.2)
    omega
  simpa [htrial, not_le.mpr hp, fold_residues] using hcheck

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem blocks_verified (b : ℕ) (hb : b < 5) (p : ℕ)
    (hp : 2 < p) (hprime : p.Prime) (hblock : p / 100 = b) :
    Kurepa.left_factorial p % p ≠ 0 := by
  interval_cases b
  all_goals exact block_sound _ (by decide +kernel) p hp hprime hblock

/-- The finite range of odd primes to be verified by modular computation. -/
def H1 : Prop :=
  ∀ p : ℕ, 2 < p → p < 10000 → p.Prime → Kurepa.left_factorial p % p ≠ 0

/-- The remaining primes, outside the finite verification. -/
def H2 : Prop :=
  ∀ p : ℕ, 10000 ≤ p → p.Prime → Kurepa.left_factorial p % p ≠ 0

theorem main : H1 → H2 → type_of% @Kurepa.kurepa_conjecture.variants.prime := by
  intro small large p hp hprime
  by_cases h : p < 10000
  · exact small p hp h hprime
  · exact large p (Nat.le_of_not_gt h) hprime

end OMA.R_Kurepa_kurepa_conjecture_variants_prime_R2
