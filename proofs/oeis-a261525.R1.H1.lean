import OMAReductions.R_oeis_a261525_R1

-- Bound trial division by the square root for the kernel computations below.
local instance (p : ℕ) : Decidable p.Prime :=
  decidable_of_iff (2 ≤ p ∧ ∀ d : Fin (p.sqrt + 1), 2 ≤ d.val → ¬ d.val ∣ p) (by
    rw [Nat.prime_def_le_sqrt]
    exact and_congr_right fun _ ↦
      ⟨fun h d hd hle ↦ h ⟨d, Nat.lt_succ_of_le hle⟩ hd,
       fun h d hd ↦ h d hd (Nat.le_of_lt_succ d.isLt)⟩)

-- The rank of the right endpoint exceeds the rank of the left endpoint by
-- the number of primes in the half-open interval [p, p + 2*n).
private theorem primeGap (n p : ℕ)
    (hp : p.Prime) (hq : (p + 2 * n).Prime)
    (hc : Nat.count (fun k ↦ (p + k).Prime) (2 * n) = 2) :
    ∃ m : ℕ, 1 ≤ m ∧ Nat.nth Nat.Prime (m - 1) + 2 * n = Nat.nth Nat.Prime (m + 1) := by
  refine ⟨Nat.count Nat.Prime p + 1, Nat.le_add_left 1 _, ?_⟩
  have hcount := Nat.count_add Nat.Prime p (2 * n)
  rw [hc] at hcount
  rw [Nat.add_sub_cancel, Nat.nth_count hp]
  change p + 2 * n = Nat.nth Nat.Prime (Nat.count Nat.Prime p + 2)
  rw [← hcount, Nat.nth_count hq]

theorem OMA.solution : OMA.R_oeis_a261525_R1.H1 := by
  intro n hn hle
  interval_cases n
  · exact primeGap 2 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact primeGap 3 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact primeGap 4 23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact primeGap 5 19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact primeGap 6 47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact primeGap 7 83 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact primeGap 8 211 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact primeGap 9 109 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact primeGap 10 317 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact primeGap 11 619 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact primeGap 12 199 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact primeGap 13 1373 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact primeGap 14 1123 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact primeGap 15 1627 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact primeGap 16 4751 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact primeGap 17 2557 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact primeGap 18 3413 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact primeGap 19 4289 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact primeGap 20 1321 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact primeGap 21 2161 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact primeGap 22 2477 (by decide +kernel) (by decide +kernel) (by decide +kernel)
