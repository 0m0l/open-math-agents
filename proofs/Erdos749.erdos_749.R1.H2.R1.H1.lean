import OMAReductions.R_Erdos749_erdos_749_R1_H2_R1
import Mathlib

-- Step Erdos749.erdos_749.R1.H2.R1.H1: hypothesis H1 of reduction Erdos749.erdos_749.R1.H2.R1

/-!
# Erdos749.erdos_749.R1.H2.R1.H1

Bridge: `(k - 1) * N ≤ k * c` in `ℕ` gives `(1 - 1 / k) * N ≤ c` in `ℝ`; for `k = 1` the left side
is zero, so any set from the `k = 2` case works.
-/

open Filter Set Pointwise AdditiveCombinatorics Asymptotics
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos749_erdos_749_R1_H2_R1.H1 := by
  intro h2 k hk
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
  · obtain ⟨A, C, N0, hA, _⟩ := h2 2 le_rfl
    refine ⟨A, C, N0, hA, fun N _ => ?_⟩
    norm_num
  · obtain ⟨A, C, N0, hA, hN⟩ := h2 k hk2
    refine ⟨A, C, N0, hA, fun N hN0 => ?_⟩
    have h := hN N hN0
    generalize ((Finset.range N).filter (fun n => n ∈ A + A)).card = c at h ⊢
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h' : ((k : ℝ) - 1) * N ≤ k * c := by
      have h3 := (Nat.cast_le (α := ℝ)).mpr h
      push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at h3
      linarith
    have e : (1 - 1 / (k : ℝ)) * N = ((k - 1) * N) / k := by
      field_simp
    rw [e, div_le_iff₀ hkpos]
    linarith
