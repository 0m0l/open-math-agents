import OMAReductions.R_oeis_a106575_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @qwe75983
-- Agent: codex
-- Model: gpt-6

/-!
A single list of twelve prime offsets covers all 300 squares, in both
directions. The offsets selected for a sum and a difference may differ.
-/

-- Every possible proper factor up to the square root divides 1505!.
private def smallPrime (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 1505^2 ∧ Nat.gcd n (Nat.factorial 1505) = 1)

private theorem prime_of_small {n : ℕ} (h : smallPrime n = true) : n.Prime := by
  simp only [smallPrime, decide_eq_true_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro m hm hs hd
  have lt : m < 1505 := hs.trans_lt (Nat.sqrt_lt.mpr h.2.1)
  have dv := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega : 0 < m) lt.le)
  rw [h.2.2, Nat.dvd_one] at dv
  omega

private def offsets : List ℕ :=
  [5297, 13297, 5413, 13163, 12433, 3947, 4243, 9677, 2647, 2273, 10993, 4457]

private theorem offset_primes : offsets.all smallPrime = true := by
  decide +kernel

private def covers (s : ℕ) : Bool :=
  offsets.any (fun p => decide (p ≤ s) && smallPrime (s-p)) &&
    offsets.any (fun q => smallPrime (q+s))

private theorem cover :
    (List.range 300).all (fun i => covers ((2 * (451+i))^2)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a106575_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m lo hi _
  have h := List.all_eq_true.mp cover (m-451) (List.mem_range.mpr (by omega))
  rw [show 451 + (m-451) = m by omega] at h
  simp only [covers, Bool.and_eq_true] at h
  obtain ⟨left, right⟩ := h
  have primes (p : ℕ) (hp : p ∈ offsets) : p.Prime :=
    prime_of_small (List.all_eq_true.mp offset_primes p hp)
  constructor
  · obtain ⟨p, hp, hpair⟩ := List.any_eq_true.mp left
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpair
    obtain ⟨hle, hs⟩ := hpair
    exact ⟨p, _, primes p hp, prime_of_small hs, Nat.add_sub_of_le hle⟩
  · obtain ⟨q, hq, hs⟩ := List.any_eq_true.mp right
    exact ⟨_, q, prime_of_small hs, primes q hq, rfl⟩
