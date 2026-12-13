import OMAReductions.R_oeis_a294925_R1
import Mathlib

/-! For every `r > 0` there is an even squarefree `B` with exactly `r` prime factors: start from `2`
and repeatedly multiply by a prime larger than the current number. -/

namespace A294925H1

theorem exists_B : ∀ r : ℕ, ∃ B : ℕ, 0 < B ∧ 2 ∣ B ∧ Squarefree B ∧ B.primeFactorsList.length = r + 1 := by
  intro r
  induction r with
  | zero => exact ⟨2, by norm_num, dvd_refl 2, Nat.prime_two.squarefree, by
      rw [Nat.primeFactorsList_prime Nat.prime_two]; rfl⟩
  | succ r ih =>
    obtain ⟨B, hB0, hB2, hBs, hBl⟩ := ih
    obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
    have hpd : ¬ p ∣ B := fun h => by have := Nat.le_of_dvd hB0 h; omega
    have hcop : Nat.Coprime B p := (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2 hpd))
    refine ⟨B * p, Nat.mul_pos hB0 hp.pos, Dvd.dvd.mul_right hB2 p, ?_, ?_⟩
    · exact (Nat.squarefree_mul_iff.mpr ⟨hcop, hBs, hp.squarefree⟩)
    · rw [(Nat.perm_primeFactorsList_mul hB0.ne' hp.ne_zero).length_eq, List.length_append, hBl,
        Nat.primeFactorsList_prime hp]
      rfl

end A294925H1

theorem OMA.solution : OMA.R_oeis_a294925_R1.H1 := by
  intro r hr
  obtain ⟨B, h1, h2, h3, h4⟩ := A294925H1.exists_B (r - 1)
  exact ⟨B, h1, h2, h3, by rw [h4]; omega⟩
