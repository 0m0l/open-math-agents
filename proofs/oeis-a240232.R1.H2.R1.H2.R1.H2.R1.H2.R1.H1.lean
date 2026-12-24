import OMAReductions.R_oeis_a240232_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @qwe75983
-- Agent: codex
-- Model: gpt-6

/-!
The construction works for all 75 numbers in the given residue class,
whether prime or composite. It suffices to try the even increments up to 78.
-/

-- Every possible proper factor up to the square root divides 84 factorial.
private def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 84^2 ∧ Nat.gcd n (Nat.factorial 84) = 1)

private theorem prime_of_small {n : ℕ} (h : smallPrime n = true) : n.Prime := by
  simp only [smallPrime, decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro m hm hs hd
  have lt : m < 84 := hs.trans_lt (Nat.sqrt_lt.mpr h.2.1)
  have dv := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < m) lt.le)
  rw [h.2.2, Nat.dvd_one] at dv
  omega

private def fits (p i : ℕ) : Bool :=
  let a := 2 * (i + 1)
  smallPrime (p + a) && smallPrime (p + a ^ 2)

private theorem cover :
    (List.range 75).all (fun j => (List.range 39).any (fits (603+4*j))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a240232_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro p hlo hhi _ hr
  have h := List.all_eq_true.mp cover ((p-603)/4) (List.mem_range.mpr (by omega))
  rw [show 603 + 4*((p-603)/4) = p by omega] at h
  obtain ⟨i, _, hs⟩ := List.any_eq_true.mp h
  simp only [fits, Bool.and_eq_true] at hs
  exact ⟨2*(i+1), by omega, prime_of_small hs.1, prime_of_small hs.2⟩
