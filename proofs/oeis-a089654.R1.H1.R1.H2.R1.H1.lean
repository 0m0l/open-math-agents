import OMAReductions.R_oeis_a089654_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @qwe75983
-- Agent: codex
-- Model: gpt-6

/-!
The quotient of 2n+1 by 8273265 is odd, so it suffices to test 4137
possible odd quotients. Search for a small proper divisor after subtracting
one of the first 28 powers of two. The order of the divisors is chosen for
early exit. No table of witnesses is needed.
-/

namespace RowSieve

private def divisors : List ℕ := [37, 53, 47, 23, 41, 59, 101, 17, 83, 71]

private def hit (m : ℕ) : Bool :=
  divisors.any fun p => (List.range 28).any fun j =>
    Nat.beq ((m - 2^(j+1)) % p) 0

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private theorem checked (i : Fin 42) :
    (List.range 100).all (fun j => hit (8273265 * (2 * (16 + 100*i.val + j) + 1))) = true := by
  fin_cases i <;> decide +kernel

private theorem covered (u : ℕ) (lo : 16 ≤ u) (hi : u < 4153) :
    hit (8273265 * (2*u+1)) = true := by
  have h := checked ⟨(u-16)/100, by omega⟩
  have h' := List.all_eq_true.mp h ((u-16)%100) (List.mem_range.mpr (by omega))
  change hit (8273265 * (2 * (16 + 100*((u-16)/100) + (u-16)%100) + 1)) = true at h'
  rw [show 16 + 100*((u-16)/100) + (u-16)%100 = u by omega] at h'
  exact h'

private theorem obstruction {m : ℕ} (h : hit m = true) :
    ∃ j p : ℕ, 1 ≤ j ∧ j ≤ 28 ∧ 1 < p ∧ p ≤ 101 ∧ (m - 2^j) % p = 0 := by
  unfold hit at h
  rw [List.any_eq_true] at h
  obtain ⟨p, hp, htest⟩ := h
  rw [List.any_eq_true] at htest
  obtain ⟨j, hj, hd⟩ := htest
  have bounds : ∀ d ∈ divisors, 1 < d ∧ d ≤ 101 := by decide +kernel
  have hj' : j < 28 := List.mem_range.mp hj
  exact ⟨j+1, p, Nat.succ_pos j, hj', (bounds p hp).1, (bounds p hp).2,
    Nat.eq_of_beq_eq_true hd⟩

private theorem quotient {n : ℕ} (hd : 8273265 ∣ 2*n+1) :
    ∃ u, 2*n+1 = 8273265 * (2*u+1) := by
  obtain ⟨q, hq⟩ := hd
  have hodd : Odd (8273265 * q) := hq ▸ (show Odd (2*n+1) from ⟨n, rfl⟩)
  obtain ⟨u, hu⟩ := (Nat.odd_mul.mp hodd).2
  exact ⟨u, hq.trans (congrArg (8273265 * ·) hu)⟩

private theorem limits {m u : ℕ} (hm : m = 8273265 * (2*u+1))
    (lo : 268435485 < m) (hi : m ≤ 68719476773) :
    16 ≤ u ∧ u < 4153 ∧ 273017745 ≤ m := by
  rw [hm] at lo hi ⊢
  have hu : 16 ≤ u := by
    by_contra! h
    exact (not_lt_of_ge ((Nat.mul_le_mul_left 8273265
      (show 2*u+1 ≤ 31 by omega)).trans (by decide))) lo
  refine ⟨hu, ?_, Nat.mul_le_mul_left 8273265 (show 33 ≤ 2*u+1 by omega)⟩
  by_contra! h
  have le := Nat.mul_le_mul_left 8273265 (show 8307 ≤ 2*u+1 by omega)
  exact (not_lt_of_ge (le.trans hi)) (by decide)

private theorem exclude {n : ℕ} (hl : 273017745 ≤ 2*n+1) (h : hit (2*n+1) = true) :
    ¬ OMA.S_oeis_a089654.RowAllPrime n := by
  intro hr
  obtain ⟨j, p, hj, hj', hp, hp', hd⟩ := obstruction h
  have hpow : 2^j ≤ (2:ℕ)^28 := Nat.pow_le_pow_right (by decide) hj'
  exact OMA.R_oeis_a089654_R1_H1_R1.np' hd hp (by omega) (hr j hj (by omega))

end RowSieve

open RowSieve

theorem OMA.solution : OMA.R_oeis_a089654_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hdiv hr
  obtain ⟨u, hu⟩ := quotient hdiv
  obtain ⟨lo, hi, large⟩ := limits hu hlo hhi
  refine exclude large ?_ hr
  rw [hu]
  exact covered u lo hi
