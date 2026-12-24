import OMAReductions.R_oeis_a171751_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @qwe75983
-- Agent: codex
-- Model: gpt-6

/-!
For this interval the search can be cut off at k = 30.
We check the size bound on each witness as well as primality.
-/

-- Every possible proper factor up to the square root divides 300!.
private def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 300^2 ∧ Nat.gcd n (Nat.factorial 300) = 1)

private theorem prime_of_small {n : ℕ} (h : smallPrime n = true) : n.Prime := by
  simp only [smallPrime, decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro m hm hs hd
  have lt : m < 300 := hs.trans_lt (Nat.sqrt_lt.mpr h.2.1)
  have dv := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < m) lt.le)
  rw [h.2.2, Nat.dvd_one] at dv
  omega

private def fits (m i : ℕ) : Bool :=
  smallPrime (4*m*(i+1)+1)

private theorem cover :
    (List.range 300).all (fun j => (List.range 30).any (fits (701+j))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a171751_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi
  have h := List.all_eq_true.mp cover (m-701) (List.mem_range.mpr (by omega))
  rw [show 701 + (m-701) = m by omega] at h
  obtain ⟨i, hi', hp⟩ := List.any_eq_true.mp h
  have := List.mem_range.mp hi'
  exact ⟨i+1, by omega, by omega, prime_of_small hp⟩
