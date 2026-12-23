import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1
import Mathlib

/-! Close the upper search of block 843 against its two substantial first branches. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1

open Finset
open scoped BigOperators

open private TernarySound.Inv from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open private H4FourCases.State H4FourCases.RowFacts H4FourCases.reconstruct
  H4FourCases.RowData H4FourCases.row_facts
    from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1

private theorem reconstruct_of_ternary {T L : Finset ℕ} {s : H4FourCases.State}
    (allowed : ∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ))
    (closed : ∀ r ∈ T, ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 3 → t ∣ r+1 → t ∈ T ∧ ¬ t*t ∣ r+1)
    (facts : H4FourCases.RowFacts s L)
    (cap : (∑ r ∈ T.filter (· ≤ s.2.2.2.1), (r+1).factorization 3) ≤ s.2.2.2.2)
    (inv : TernarySound.Inv T s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) :
    T.filter (· ≤ s.2.2.2.1) = L := by
  obtain ⟨positive, weight, nodup, tops, lower⟩ := inv
  refine H4FourCases.reconstruct allowed closed facts ⟨positive, weight, nodup, ?_, le_antisymm lower cap⟩
  ext t
  rw [List.mem_toFinset]
  exact tops t

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r) →
    T.filter (· ≤ 8191) = ({5,11,19,31,37,43,47,61,73,127,191,383,751,1531,5503,6143,8191} : Finset ℕ) → False

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T, (r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T, r) →
    T.filter (· ≤ 9343) = ({5,11,19,31,37,43,47,61,73,127,191,383,751,1531,5503,6143,9343} : Finset ℕ) → False

theorem child_windows_disjoint {T : Finset ℕ}
    (h1 : T.filter (· ≤ 8191) = ({5,11,19,31,37,43,47,61,73,127,191,383,751,1531,5503,6143,8191} : Finset ℕ))
    (h2 : T.filter (· ≤ 9343) = ({5,11,19,31,37,43,47,61,73,127,191,383,751,1531,5503,6143,9343} : Finset ℕ)) : False := by
  have small : 8191 ∈ T.filter (· ≤ 8191) := by
    rw [h1]
    decide
  have large : 8191 ∈ T.filter (· ≤ 9343) :=
    mem_filter.mpr ⟨(mem_filter.mp small).1, by decide⟩
  rw [h2] at large
  exact (by decide : 8191 ∉ ({5,11,19,31,37,43,47,61,73,127,191,383,751,1531,5503,6143,9343} : Finset ℕ)) large

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1.H2 := by
  intro first second p prime high mod3 far T allowed balance window
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4 = 12 by decide, show (9 : ℕ)^4 = 3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high mod3 (by omega : 12 ≤ p)
    far allowed normalized
  have data := TernaryStructure.extract prime high mod3 (by decide : 4 ≤ 4) far allowed balance
  obtain ⟨_, closed, _⟩ := TernarySupport.Data.support data
  have cap (cut : ℕ) (small : cut ≤ 2^88) :
      (∑ r ∈ T.filter (· ≤ cut), (r+1).factorization 3) ≤ 6 :=
    TernarySupport.Data.spent_le data (filter_subset _ _)
      (fun r member ↦ (mem_filter.mp member).2.trans small)
  have steps := BalanceProfile.steps (bits := 88) (by decide : 2 ≤ 8) profile
  have gap := BalanceProfile.search_gap (bits := 88) profile
    (BalanceProfile.gap (by decide : 1 ≤ 8) profile)
  let s1 : H4FourCases.State := (51103658772515542121548011041540014080, 31905581250413087420052890863400229355, [8191, 6143, 5503, 1531, 751, 191, 127, 73, 61], 8191, 6)
  let s2 : H4FourCases.State := (58290110787400540232390700094256578560, 36392851376218956875296564441063159915, [9343, 6143, 5503, 1531, 751, 191, 127, 61], 9343, 6)
  refine TernarySound.closed_sound steps gap [s1,s2] ?_ 16
    6238239596254338637884278691594240 3895199761984261679899022202832405 [6143, 5503, 1531, 751, 191, 127, 73, 61] 6143 6 ?_ ?_
  · intro w member inv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · have facts : H4FourCases.RowFacts s1 {5,11,19,31,37,43,47,61,73,127,191,383,751,1531,5503,6143,8191} := by
        apply H4FourCases.row_facts
        unfold H4FourCases.RowData
        decide +kernel
      exact first p prime high mod3 far T allowed balance
        (reconstruct_of_ternary allowed closed facts (cap 8191 (by decide)) inv)
    · have facts : H4FourCases.RowFacts s2 {5,11,19,31,37,43,47,61,73,127,191,383,751,1531,5503,6143,9343} := by
        apply H4FourCases.row_facts
        unfold H4FourCases.RowData
        decide +kernel
      exact second p prime high mod3 far T allowed balance
        (reconstruct_of_ternary allowed closed facts (cap 9343 (by decide)) inv)
  · decide +kernel
  · refine ⟨by decide, ?_, by decide, ?_, ?_⟩
    · change (6238239596254338637884278691594240 : ℚ) / 3895199761984261679899022202832405 =
        ∏ r ∈ T.filter (· ≤ 6143), (1 + 1/(r : ℚ))
      rw [window]
      decide +kernel
    · intro q
      change q ∈ ([6143, 5503, 1531, 751, 191, 127, 73, 61] : List ℕ) ↔
        q ∈ (T.filter (· ≤ 6143)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 6143), ¬ t ∣ r+1)
      have tops : ([6143, 5503, 1531, 751, 191, 127, 73, 61] : List ℕ).toFinset =
          (T.filter (· ≤ 6143)).filter (fun t ↦ ∀ r ∈ T.filter (· ≤ 6143), ¬ t ∣ r+1) := by
        rw [window]
        decide +kernel
      rw [← tops]
      exact List.mem_toFinset.symm
    · change 6 ≤ ∑ r ∈ T.filter (· ≤ 6143), (r+1).factorization 3
      rw [window]
      decide +kernel

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1
