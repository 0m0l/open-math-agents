import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4
import Mathlib

/-!
For a prime `p > k + 1`, any two distinct indices `i, j ≤ k` are both `< p`, so
`i ≡ n [MOD p]` and `j ≡ n [MOD p]` would force `i = j` (both residues equal their own
reduction mod `p`). Hence at most one index in the block `n, n - 1, …, n - k` is divisible
by `p`, and the valuation sum collapses to that single term (or to `0`, witnessed by
`i = 0`, when no index is divisible by `p`).
-/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4.H1 := by
  intro n k p _hp hkn hkp
  by_cases h : ∃ i ∈ range (k + 1), p ∣ (n - i)
  · obtain ⟨i0, hi0mem, hi0dvd⟩ := h
    have hi0k : i0 ≤ k := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hi0mem
    refine ⟨i0, hi0k, Finset.sum_eq_single i0 (fun j hjmem hji0 => ?_)
      (fun hcontra => absurd hi0mem hcontra)⟩
    have hjk : j ≤ k := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hjmem
    refine padicValNat.eq_zero_of_not_dvd (fun hjdvd => hji0 ?_)
    have e1 : j ≡ n [MOD p] := (Nat.modEq_iff_dvd' (by omega)).mpr hjdvd
    have e2 : i0 ≡ n [MOD p] := (Nat.modEq_iff_dvd' (by omega)).mpr hi0dvd
    have hmod : j % p = i0 % p := e1.trans e2.symm
    rwa [Nat.mod_eq_of_lt (show j < p by omega), Nat.mod_eq_of_lt (show i0 < p by omega)] at hmod
  · push_neg at h
    refine ⟨0, Nat.zero_le k, ?_⟩
    rw [Finset.sum_eq_zero (fun j hjmem => padicValNat.eq_zero_of_not_dvd (h j hjmem))]
    exact (padicValNat.eq_zero_of_not_dvd (h 0 (Finset.mem_range.mpr (Nat.succ_pos k)))).symm
