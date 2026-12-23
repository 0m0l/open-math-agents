import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
import Mathlib

/-! Identify the exact first windows in the case where 43 is absent. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → 400 < p → p % 3 = 2 → 2^128 < p → ∀ (T : Finset ℕ),
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    T.filter (· ≤ 47) = ({5,11,19,23,31,37,47} : Finset ℕ) → False

def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → 400 < p → p % 3 = 2 → 2^128 < p → ∀ (T : Finset ℕ),
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    T.filter (· ≤ 61) = ({5,11,19,23,31,37,61} : Finset ℕ) → False

def H3 : Prop :=
  ∀ (p : ℕ), p.Prime → 400 < p → p % 3 = 2 → 2^128 < p → ∀ (T : Finset ℕ),
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    T.filter (· ≤ 61) = ({5,11,19,23,31,37,53,61} : Finset ℕ) → False

private def core : Finset ℕ := {5,11,19,23,31,37}

private theorem small_candidates :
    (List.range 62).all (fun r ↦ decide
      (r.Prime → 3 < r → r ∉ ({7,17,67,83,331,661} : Finset ℕ) →
        r ∈ core ∨ r = 47 ∨ r = 53 ∨ r = 61 ∨ 7 ∣ r + 1 ∨ r = 29 ∨ r = 59 ∨ r = 43)) = true := by
  decide +kernel

private theorem exact_filter {T W : Finset ℕ} {cut : ℕ} (subset : W ⊆ T)
    (small : ∀ r ∈ W, r ≤ cut) (cover : ∀ r ∈ T, r ≤ cut → r ∈ W) :
    T.filter (· ≤ cut) = W := by
  apply Finset.Subset.antisymm
  · intro r hr
    obtain ⟨member, below⟩ := mem_filter.mp hr
    exact cover r member below
  · intro r hr
    exact mem_filter.mpr ⟨subset hr, small r hr⟩

theorem bounded_of_cases (check47 : H1) (check61 : H2) (check53 : H3) :
  ∀ (p : ℕ), p.Prime → 400 < p → p % 3 = 2 → ∀ (T : Finset ℕ),
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    5 ∈ T → 11 ∈ T → 19 ∈ T → 23 ∈ T → 31 ∈ T → 37 ∈ T → 43 ∉ T →
    (47 ∈ T ∨ 61 ∈ T) → p ≤ 2^128 := by
  intro p prime high residue T allowed balance mem5 mem11 mem19 mem23 mem31 mem37 no43 some
  by_cases bounded : p ≤ 2^128
  · exact bounded
  · exfalso
    have far := Nat.lt_of_not_ge bounded
    have low : (2 : ℕ)^66 < p := lt_of_le_of_lt (by decide) far
    have data := TernaryStructure.extract prime high residue (by decide : 4 ≤ 4) low allowed balance
    obtain ⟨_, closed, unique⟩ := TernarySupport.Data.support data
    have base_in : core ⊆ T := by
      intro r hr
      simp only [core, mem_insert, mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem5
      · exact mem11
      · exact mem19
      · exact mem23
      · exact mem31
      · exact mem37
    have candidates : ∀ r ∈ T, r ≤ 61 → r ∈ core ∨ r = 47 ∨ r = 53 ∨ r = 61 := by
      intro r member small
      obtain ⟨isPrime, above, allowedPrime⟩ := allowed r member
      have listed := List.mem_range.mpr (by omega : r < 62)
      have possibilities := of_decide_eq_true (List.all_eq_true.mp small_candidates r listed)
      rcases possibilities isPrime above allowedPrime with h | h | h | h | div7 | rfl | rfl | rfl
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · have forbidden : 7 ∈ T := (closed r member 7 (by decide) (by decide) (by decide) div7).1
        exact ((allowed 7 forbidden).2.2 (by decide)).elim
      · have impossible := unique 5 mem5 19 mem19 29 member (by decide) (by decide)
        omega
      · have impossible := unique 5 mem5 19 mem19 59 member (by decide) (by decide)
        omega
      · exact (no43 member).elim
    by_cases mem47 : 47 ∈ T
    · apply check47 p prime high residue far T allowed balance
      refine exact_filter ?_ (by decide +kernel) ?_
      · intro r hr
        rcases (by decide +kernel : ∀ r ∈ ({5,11,19,23,31,37,47} : Finset ℕ), r ∈ core ∨ r = 47) r hr with h | rfl
        · exact base_in h
        · exact mem47
      · intro r hr bound47
        rcases candidates r hr (by omega) with h | rfl | rfl | rfl
        · exact (by decide +kernel : ∀ r ∈ core, r ∈ ({5,11,19,23,31,37,47} : Finset ℕ)) r h
        · decide
        · omega
        · omega
    · have mem61 := some.resolve_left mem47
      by_cases mem53 : 53 ∈ T
      · apply check53 p prime high residue far T allowed balance
        refine exact_filter ?_ (by decide +kernel) ?_
        · intro r hr
          rcases (by decide +kernel : ∀ r ∈ ({5,11,19,23,31,37,53,61} : Finset ℕ),
              r ∈ core ∨ r = 53 ∨ r = 61) r hr with h | rfl | rfl
          · exact base_in h
          · exact mem53
          · exact mem61
        · intro r hr bound61
          rcases candidates r hr bound61 with h | rfl | rfl | rfl
          · exact (by decide +kernel : ∀ r ∈ core, r ∈ ({5,11,19,23,31,37,53,61} : Finset ℕ)) r h
          · exact (mem47 hr).elim
          · decide
          · decide
      · apply check61 p prime high residue far T allowed balance
        refine exact_filter ?_ (by decide +kernel) ?_
        · intro r hr
          rcases (by decide +kernel : ∀ r ∈ ({5,11,19,23,31,37,61} : Finset ℕ), r ∈ core ∨ r = 61) r hr with h | rfl
          · exact base_in h
          · exact mem61
        · intro r hr bound61
          rcases candidates r hr bound61 with h | rfl | rfl | rfl
          · exact (by decide +kernel : ∀ r ∈ core, r ∈ ({5,11,19,23,31,37,61} : Finset ℕ)) r h
          · exact (mem47 hr).elim
          · exact (mem53 hr).elim
          · decide

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1.H2 := by
  intro check47 check61 check53
  exact ⟨2^128, bounded_of_cases check47 check61 check53⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1
