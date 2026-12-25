import OMAReductions.R_wp_are_there_any_wall_sun_sun_primes_R1
-- Step wp-are-there-any-wall-sun-sun-primes.R1.H1: hypothesis H1 of reduction wp-are-there-any-wall-sun-sun-primes.R1
-- Existence of a Pisano period modulo a prime: the pairs (F_m, F_(m+1)) mod p take finitely many
-- values, so two of them agree, and the recurrence runs backwards, so the pair (0, 1) recurs.

namespace OMA.WSSH1

lemma back (p : ℕ) (i j : ℕ)
    (h0 : (Nat.fib (i + 1) : ZMod p) = Nat.fib (j + 1))
    (h1 : (Nat.fib (i + 2) : ZMod p) = Nat.fib (j + 2)) :
    (Nat.fib i : ZMod p) = Nat.fib j := by
  have e1 : (Nat.fib (i + 2) : ZMod p) = Nat.fib i + Nat.fib (i + 1) := by
    rw [Nat.fib_add_two]; push_cast; ring
  have e2 : (Nat.fib (j + 2) : ZMod p) = Nat.fib j + Nat.fib (j + 1) := by
    rw [Nat.fib_add_two]; push_cast; ring
  rw [e1, e2, h0] at h1
  exact add_right_cancel h1

lemma descend (p : ℕ) : ∀ i d : ℕ,
    (Nat.fib i : ZMod p) = Nat.fib (i + d) → (Nat.fib (i + 1) : ZMod p) = Nat.fib (i + d + 1) →
    (Nat.fib 0 : ZMod p) = Nat.fib d ∧ (Nat.fib 1 : ZMod p) = Nat.fib (d + 1) := by
  intro i
  induction i with
  | zero => intro d h0 h1; simpa using And.intro h0 h1
  | succ i ih =>
    intro d h0 h1
    have h0' : (Nat.fib (i + 1) : ZMod p) = Nat.fib (i + d + 1) := by
      rw [h0]; congr 2; ring
    have h1' : (Nat.fib (i + 2) : ZMod p) = Nat.fib (i + d + 2) := by
      rw [h1]; congr 2; ring
    exact ih d (back p i (i + d) h0' h1') h0'

end OMA.WSSH1

theorem OMA.solution : OMA.R_wp_are_there_any_wall_sun_sun_primes_R1.H1 := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨i, j, hij, hf⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun m : ℕ => ((Nat.fib m : ZMod p), (Nat.fib (m + 1) : ZMod p)))
  simp only [Prod.mk.injEq] at hf
  -- order the two indices
  have key : ∀ i j : ℕ, i < j → (Nat.fib i : ZMod p) = Nat.fib j →
      (Nat.fib (i + 1) : ZMod p) = Nat.fib (j + 1) →
      ∃ k : ℕ, 0 < k ∧ Nat.fib k % p = 0 ∧ Nat.fib (k + 1) % p = 1 := by
    intro i j hlt h0 h1
    obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
    obtain ⟨z0, z1⟩ := OMA.WSSH1.descend p i d h0 h1
    refine ⟨d, by omega, ?_, ?_⟩
    · have : (Nat.fib d : ZMod p) = 0 := by rw [← z0]; simp
      exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 this)
    · have : (Nat.fib (d + 1) : ZMod p) = ((1 : ℕ) : ZMod p) := by rw [← z1]; simp
      have h := (ZMod.natCast_eq_natCast_iff' _ _ _).1 this
      rw [h]; exact Nat.mod_eq_of_lt hp.one_lt
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h hf.1 hf.2
  · exact key j i h hf.1.symm hf.2.symm
