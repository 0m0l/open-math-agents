import OMAReductions.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @qwe75983
-- Agent: codex
-- Model: gpt-6

/-!
For the bounded interval, seven choices of a suffice. For each k the
kernel checks the bound a ≤ k and the two prime conditions together.
-/

-- Every possible proper factor up to the square root divides 480 factorial.
private def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 480^2 ∧ Nat.gcd n (Nat.factorial 480) = 1)

private theorem prime_of_small {n : ℕ} (h : smallPrime n = true) : n.Prime := by
  simp only [smallPrime, decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro m hm hs hd
  have lt : m < 480 := hs.trans_lt (Nat.sqrt_lt.mpr h.2.1)
  have dv := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < m) lt.le)
  rw [h.2.2, Nat.dvd_one] at dv
  omega

private def fits (k a : ℕ) : Bool :=
  decide (a ≤ k) && smallPrime (24 * a + 1) && smallPrime (24 * (k-a) + 13)

private def choices : List ℕ := [9117, 8810, 7173, 8644, 3347, 6934, 9093]

private theorem cover :
    (List.range 300).all (fun i => choices.any (fits (9151+i))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro k lo hi
  have h := List.all_eq_true.mp cover (k-9151) (List.mem_range.mpr (by omega))
  rw [show 9151 + (k-9151) = k by omega] at h
  obtain ⟨a, _, ha⟩ := List.any_eq_true.mp h
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at ha
  exact ⟨a, ha.1.1, prime_of_small ha.1.2, prime_of_small ha.2⟩
