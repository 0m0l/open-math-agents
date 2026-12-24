import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-! The window up to 127 above the dense core up to 43: closure and uniqueness of the
support remove every prime of `(43, 127]` outside `C7`, and the weight bound `< (9/8)^4`
together with the ternary cap `≤ 6` leaves exactly the fifteen listed extensions. -/
namespace DenseWindow127

open Finset

def core43 : Finset ℕ := {5,11,19,23,31,37,43}

def C7 : Finset ℕ := {47,53,61,71,73,107,127}

def L : Finset (Finset ℕ) := {∅, {47}, {53}, {61}, {71}, {73}, {107}, {127},
    {53,127}, {61,107}, {61,127}, {71,127}, {73,107}, {73,127}, {107,127}}

/-- A lower bound for the ternary valuation of `r+1`. -/
def g (r : ℕ) : ℕ := if 27 ∣ r+1 then 3 else if 9 ∣ r+1 then 2 else if 3 ∣ r+1 then 1 else 0

theorem g_le (r : ℕ) : g r ≤ (r+1).factorization 3 := by
  unfold g
  split_ifs with h1 h2 h3
  · exact (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp
      (by rw [show (3:ℕ)^3 = 27 by norm_num]; exact h1)
  · exact (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp
      (by rw [show (3:ℕ)^2 = 9 by norm_num]; exact h2)
  · exact (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp
      (by rw [pow_one]; exact h3)
  · exact Nat.zero_le _

theorem table : ∀ F ∈ C7.powerset, (∏ r ∈ core43 ∪ F, (1 + 1/(r:ℚ))) < (9/8:ℚ)^4 →
    (∑ r ∈ core43 ∪ F, g r) ≤ 6 → F ∈ L := by
  decide +kernel

theorem classify : (List.range 128).all (fun r ↦ decide
    (r.Prime → 43 < r → r ∉ ({7,17,67,83,331,661} : Finset ℕ) →
      r ∈ C7 ∨ 5 ∣ r+1 ∨ 19 ∣ r+1 ∨ 7 ∣ r+1 ∨ 17 ∣ r+1 ∨ 13 ∣ r+1)) = true := by
  decide +kernel

end DenseWindow127

open DenseWindow127

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro p prime high residue far T allowed balance window
  have hB : 127 < p := lt_of_le_of_lt (by norm_num) far
  have data := TernaryStructure.extract (B := 127) prime high residue (by decide : 4 ≤ 4) hB
    allowed balance
  obtain ⟨_, closed, unique⟩ := TernarySupport.Data.support data
  have inT : ∀ r ∈ core43, r ∈ T := by
    intro r hr
    have : r ∈ T.filter (· ≤ 43) := by rw [window]; exact hr
    exact (Finset.mem_filter.mp this).1
  have m5 : 5 ∈ T := inT 5 (by decide)
  have m19 : 19 ∈ T := inT 19 (by decide)
  have m37 : 37 ∈ T := inT 37 (by decide)
  have hSsub : T.filter (· ≤ 127) ⊆ T := Finset.filter_subset _ _
  have wt : (∏ r ∈ T.filter (· ≤ 127), (1 + 1/(r:ℚ))) < (9/8:ℚ)^4 :=
    data.weight_lt hSsub
  have sp : (∑ r ∈ T.filter (· ≤ 127), (r+1).factorization 3) ≤ 2*4-2 :=
    data.spent_le hSsub (fun t ht => (Finset.mem_filter.mp ht).2)
  have coreS : core43 ⊆ T.filter (· ≤ 127) := by
    intro r hr
    refine Finset.mem_filter.mpr ⟨inT r hr, ?_⟩
    have : r ≤ 43 := (by decide : ∀ r ∈ core43, r ≤ 43) r hr
    omega
  have sub : T.filter (· ≤ 127) \ core43 ⊆ C7 := by
    intro r hr
    obtain ⟨hrS, hrc⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨hrT, hr127⟩ := Finset.mem_filter.mp hrS
    obtain ⟨rp, r3, good⟩ := allowed r hrT
    have big : 43 < r := by
      by_contra hle
      apply hrc
      have : r ∈ T.filter (· ≤ 43) := Finset.mem_filter.mpr ⟨hrT, by omega⟩
      rw [window] at this
      exact this
    have listed : r ∈ List.range 128 := List.mem_range.mpr (by omega)
    have cases := of_decide_eq_true (List.all_eq_true.mp classify r listed)
    rcases cases rp big good with h | h | h | h | h | h
    · exact h
    · have := unique 5 m5 19 m19 r hrT (by decide) h
      omega
    · have := unique 19 m19 37 m37 r hrT (by decide) h
      omega
    · have bad : 7 ∈ T := (closed r hrT 7 (by decide) (by decide) (by decide) h).1
      exact ((allowed 7 bad).2.2 (by decide)).elim
    · have bad : 17 ∈ T := (closed r hrT 17 (by decide) (by decide) (by decide) h).1
      exact ((allowed 17 bad).2.2 (by decide)).elim
    · have bad : 13 ∈ T := (closed r hrT 13 (by decide) (by decide) (by decide) h).1
      have : 13 ∈ T.filter (· ≤ 43) := Finset.mem_filter.mpr ⟨bad, by omega⟩
      rw [window] at this
      exact absurd this (by decide)
  have split : core43 ∪ (T.filter (· ≤ 127) \ core43) = T.filter (· ≤ 127) :=
    Finset.union_sdiff_of_subset coreS
  rw [← split] at wt sp
  have sg : (∑ r ∈ core43 ∪ (T.filter (· ≤ 127) \ core43), g r) ≤ 6 :=
    (Finset.sum_le_sum (fun r _ => g_le r)).trans sp
  refine ⟨T.filter (· ≤ 127) \ core43,
    table _ (Finset.mem_powerset.mpr sub) wt sg, ?_⟩
  exact split.symm
