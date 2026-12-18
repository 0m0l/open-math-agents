import OMAReductions.R_Erdos979_erdos_979_R1_H2_R1
import Mathlib

-- Step Erdos979.erdos_979.R1.H2.R1.H1: hypothesis H1 of reduction Erdos979.erdos_979.R1.H2.R1

/-!
# Erdos979.erdos_979.R1.H2.R1.H1

Bridge: if for every `M` there are arbitrarily large `n` with at least `M` representations, then
every tail supremum of `n ↦ (solutionSet n 3).encard` is `⊤`, so the limsup is `⊤`.
-/

open Erdos979 in
theorem OMA.solution : OMA.R_Erdos979_erdos_979_R1_H2_R1.H1 := by
  intro h
  rw [Filter.limsup_eq_iInf_iSup_of_nat, iInf_eq_top]
  intro N
  rw [iSup_eq_top]
  intro b hb
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = m := ⟨b.toNat, (ENat.coe_toNat hb.ne).symm⟩
  obtain ⟨n, hn, T, hT, hP⟩ := h (m + 1) N
  refine ⟨n, ?_⟩
  rw [iSup_pos hn]
  have hsub : (↑T : Set (Multiset ℕ)) ⊆ solutionSet n 3 := fun P hP' => hP P hP'
  calc (m : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self m
    _ ≤ (T.card : ℕ∞) := by exact_mod_cast hT
    _ = (↑T : Set (Multiset ℕ)).encard := (Set.encard_coe_eq_coe_finsetCard T).symm
    _ ≤ _ := Set.encard_le_encard hsub
