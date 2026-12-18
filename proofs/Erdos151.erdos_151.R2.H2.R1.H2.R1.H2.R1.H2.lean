import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos151.erdos_151.R2.H2.R1.H2.R1.H2.R1.H2: split det into the sign +1 and sign -1 parts P - N, permanent is P + N, so one part vanishes.

namespace OMA.P_E151H2

open Finset

theorem sign_law (K : Type) [Fintype K] [DecidableEq K] (A : Matrix K K ℤ)
    (hA : ∀ i j, 0 ≤ A i j) (hd : |A.det| = A.permanent) :
    ∃ ε : ℤˣ, ∀ p : Equiv.Perm K, (0 < ∏ j, A (p j) j) → Equiv.Perm.sign p = ε := by
  classical
  have t0 : ∀ p : Equiv.Perm K, 0 ≤ ∏ j, A (p j) j := fun p => prod_nonneg fun j _ => hA _ _
  have hperm : A.permanent =
      (∑ p ∈ univ.filter (fun p : Equiv.Perm K => Equiv.Perm.sign p = 1), ∏ j, A (p j) j) +
      (∑ p ∈ univ.filter (fun p : Equiv.Perm K => ¬ Equiv.Perm.sign p = 1), ∏ j, A (p j) j) := by
    rw [Matrix.permanent]
    exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hdet : A.det =
      (∑ p ∈ univ.filter (fun p : Equiv.Perm K => Equiv.Perm.sign p = 1), ∏ j, A (p j) j) -
      (∑ p ∈ univ.filter (fun p : Equiv.Perm K => ¬ Equiv.Perm.sign p = 1), ∏ j, A (p j) j) := by
    rw [Matrix.det_apply, ← sum_filter_add_sum_filter_not univ
      (fun p : Equiv.Perm K => Equiv.Perm.sign p = 1)]
    have h1 : ∑ p ∈ univ.filter (fun p : Equiv.Perm K => Equiv.Perm.sign p = 1),
        Equiv.Perm.sign p • ∏ j, A (p j) j =
        ∑ p ∈ univ.filter (fun p : Equiv.Perm K => Equiv.Perm.sign p = 1), ∏ j, A (p j) j := by
      refine sum_congr rfl fun p hp => ?_
      rw [(mem_filter.mp hp).2, one_smul]
    have h2 : ∑ p ∈ univ.filter (fun p : Equiv.Perm K => ¬ Equiv.Perm.sign p = 1),
        Equiv.Perm.sign p • ∏ j, A (p j) j =
        -∑ p ∈ univ.filter (fun p : Equiv.Perm K => ¬ Equiv.Perm.sign p = 1), ∏ j, A (p j) j := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun p hp => ?_
      have hs : Equiv.Perm.sign p = -1 := (Int.units_eq_one_or _).resolve_left (mem_filter.mp hp).2
      rw [hs, Units.neg_smul, one_smul]
    rw [h1, h2]
    ring
  have hP0 : 0 ≤ ∑ p ∈ univ.filter (fun p : Equiv.Perm K => Equiv.Perm.sign p = 1),
      ∏ j, A (p j) j := sum_nonneg fun p _ => t0 p
  have hN0 : 0 ≤ ∑ p ∈ univ.filter (fun p : Equiv.Perm K => ¬ Equiv.Perm.sign p = 1),
      ∏ j, A (p j) j := sum_nonneg fun p _ => t0 p
  rw [hdet, hperm] at hd
  have hcases : (∑ p ∈ univ.filter (fun p : Equiv.Perm K => Equiv.Perm.sign p = 1),
      ∏ j, A (p j) j) = 0 ∨
      (∑ p ∈ univ.filter (fun p : Equiv.Perm K => ¬ Equiv.Perm.sign p = 1),
      ∏ j, A (p j) j) = 0 := by
    rcases abs_cases ((∑ p ∈ univ.filter (fun p : Equiv.Perm K => Equiv.Perm.sign p = 1),
      ∏ j, A (p j) j) - (∑ p ∈ univ.filter (fun p : Equiv.Perm K => ¬ Equiv.Perm.sign p = 1),
      ∏ j, A (p j) j)) with ⟨h, _⟩ | ⟨h, _⟩
    · right
      linarith
    · left
      linarith
  rcases hcases with hP | hN
  · refine ⟨-1, fun p hp => ?_⟩
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h
    · exfalso
      have hz := (sum_eq_zero_iff_of_nonneg (fun q _ => t0 q)).mp hP p
        (mem_filter.mpr ⟨mem_univ _, h⟩)
      exact hp.ne' hz
    · exact h
  · refine ⟨1, fun p hp => ?_⟩
    by_contra h
    have hz := (sum_eq_zero_iff_of_nonneg (fun q _ => t0 q)).mp hN p
      (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact hp.ne' hz

end OMA.P_E151H2

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1.H2 :=
  fun K _ _ A hA hd => OMA.P_E151H2.sign_law K A hA hd
