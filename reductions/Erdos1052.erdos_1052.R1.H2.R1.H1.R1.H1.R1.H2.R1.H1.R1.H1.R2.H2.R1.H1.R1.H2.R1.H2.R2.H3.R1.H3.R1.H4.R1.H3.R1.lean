import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1
import Mathlib

/-! Reduce the exact original-set windows through 127 to their next primes. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1

/-! Reconstruct a child prefix from the new top and the exact positive weight. -/
namespace H4WindowWeight

open Finset
open scoped BigOperators
open private TernarySupport.weight TernarySound.Inv from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

/-- Positive prime weights determine a finite set when its inclusion is already known. -/
theorem subset_eq_of_weight {A B : Finset ℕ} (subset : A ⊆ B)
    (positive : ∀ r ∈ B, 0 < r) (weight_eq : TernarySupport.weight A = TernarySupport.weight B) :
    A = B := by
  refine Finset.Subset.antisymm subset ?_
  intro r hr
  by_contra outside
  have extended : insert r A ⊆ B := insert_subset hr subset
  have mono := TernarySupport.weight_mono extended
  have weight_pos : 0 < TernarySupport.weight A := by
    unfold TernarySupport.weight
    exact Finset.prod_pos fun q hq ↦ by
      have hqpos : (0 : ℚ) < q := by exact_mod_cast positive q (subset hq)
      positivity
  have rpos : (0 : ℚ) < r := by exact_mod_cast positive r hr
  have larger : TernarySupport.weight A < TernarySupport.weight (insert r A) := by
    have added : TernarySupport.weight (insert r A) =
        (1 + 1 / (r : ℚ)) * TernarySupport.weight A := by
      unfold TernarySupport.weight
      rw [Finset.prod_insert outside]
    rw [added]
    calc
      TernarySupport.weight A = 1 * TernarySupport.weight A := (one_mul _).symm
      _ < (1 + 1 / (r : ℚ)) * TernarySupport.weight A :=
        mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (one_div_pos.mpr rpos)) weight_pos
  rw [weight_eq] at larger
  exact (not_lt_of_ge mono) larger

/-- The newly listed top forces membership of the candidate prime in the child window. -/
theorem prefix_from_new_top {T P : Finset ℕ} {cut num den r spent : ℕ} {tops : List ℕ}
    (positive : ∀ q ∈ T, 0 < q) (prior : T.filter (· ≤ cut) = P) (ordered : cut ≤ r)
    (new_top : r ∈ tops) (ratio : (num : ℚ) / den = TernarySupport.weight (insert r P))
    (inv : TernarySound.Inv T num den tops r spent) :
    T.filter (· ≤ r) = insert r P := by
  obtain ⟨_, weight_eq, _, known, _⟩ := inv
  have child : r ∈ T.filter (· ≤ r) := by
    have top := (known r).mp new_top
    change r ∈ (T.filter (· ≤ r)).filter
      (fun t ↦ ∀ q ∈ T.filter (· ≤ r), ¬ t ∣ q+1) at top
    exact (mem_filter.mp top).1
  have previous : P ⊆ T.filter (· ≤ r) := by
    rw [← prior]
    intro q hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).1, (mem_filter.mp hq).2.trans ordered⟩
  exact (subset_eq_of_weight (insert_subset child previous)
    (fun q hq ↦ positive q (mem_filter.mp hq).1) (ratio.symm.trans weight_eq)).symm

theorem child_windows_disjoint {T P : Finset ℕ} {r s : ℕ} (ord : r < s) (outside : r ∉ P)
    (first : T.filter (· ≤ r) = insert r P) (second : T.filter (· ≤ s) = insert s P) : False := by
  have found : r ∈ T.filter (· ≤ r) := by rw [first]; exact mem_insert_self r P
  have in_larger : r ∈ T.filter (· ≤ s) :=
    mem_filter.mpr ⟨(mem_filter.mp found).1, ord.le⟩
  rw [second] at in_larger
  exact (mem_insert.mp in_larger).elim (fun h ↦ (Nat.ne_of_lt ord) h) outside

end H4WindowWeight

open Finset
open scoped BigOperators
open private TernarySound.Inv TernarySupport.weight from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ W ∈ ({(137, insert 137 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (487, insert 487 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (563, insert 563 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (607, insert 607 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (683, insert 683 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (751, insert 751 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (761, insert 761 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (773, insert 773 ({5,11,19,23,31,43,47,61,127} : Finset ℕ))} : Finset (ℕ × Finset ℕ)), T.filter (· ≤ W.1) ≠ W.2

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ W ∈ ({(151, insert 151 ({5,11,19,23,31,43,47,61,127} : Finset ℕ))} : Finset (ℕ × Finset ℕ)), T.filter (· ≤ W.1) ≠ W.2

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ W ∈ ({(191, insert 191 ({5,11,19,23,31,43,47,61,127} : Finset ℕ))} : Finset (ℕ × Finset ℕ)), T.filter (· ≤ W.1) ≠ W.2

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^128 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ W ∈ ({(227, insert 227 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (257, insert 257 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (281, insert 281 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (367, insert 367 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (383, insert 383 ({5,11,19,23,31,43,47,61,127} : Finset ℕ))} : Finset (ℕ × Finset ℕ)), T.filter (· ≤ W.1) ≠ W.2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1.H3 := by
  intro g1 g2 g3 g4 p prime high residue far T allowed balance W member equation
  have positive : ∀ q ∈ T, 0 < q := fun q hq ↦ (allowed q hq).1.pos
  have low : (2:ℕ)^88 < p := lt_of_le_of_lt (by decide) far
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4=12 by decide, show (9:ℕ)^4=3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high residue (by omega : 12 ≤ p) low allowed normalized
  have steps := BalanceProfile.steps (bits := 88) (by decide : 2 ≤ 8) profile
  have gap := BalanceProfile.search_gap (bits := 88) profile
    (BalanceProfile.gap (by decide : 1 ≤ 8) profile)
  have seed1 (fixed : T.filter (· ≤ 127) = ({5,11,19,23,31,43,47,61,127} : Finset ℕ)) : False := by
    let s0 : ℕ × ℕ × List ℕ × ℕ × ℕ := (1500285763584,937350194003,[137, 127, 61, 47, 43, 19],137,5)
    let s1 : ℕ × ℕ × List ℕ × ℕ × ℕ := (1652488667136,1033137805069,[151, 127, 61, 47, 43, 23],151,4)
    let s2 : ℕ × ℕ × List ℕ × ℕ × ℕ := (2087354105856,1306816693829,[191, 127, 61, 47, 43, 23, 19],191,5)
    let s3 : ℕ × ℕ × List ℕ × ℕ × ℕ := (2478733000704,1553127693713,[227, 127, 61, 47, 43, 23],227,5)
    let s4 : ℕ × ℕ × List ℕ × ℕ × ℕ := (2804882079744,1758386860283,[257, 127, 61, 47, 23, 19],257,5)
    let s5 : ℕ × ℕ × List ℕ × ℕ × ℕ := (3065801342976,1922594193539,[281, 127, 61, 43, 23, 19],281,5)
    let s6 : ℕ × ℕ × List ℕ × ℕ × ℕ := (4000762036224,2511003804373,[367, 127, 61, 47, 43, 19],367,4)
    let s7 : ℕ × ℕ × List ℕ × ℕ × ℕ := (4174708211712,2620475359877,[383, 127, 61, 47, 43, 23, 19],383,5)
    let s8 : ℕ × ℕ × List ℕ × ℕ × ℕ := (5305358352384,3332040470653,[487, 127, 47, 43, 23, 19],487,4)
    let s9 : ℕ × ℕ × List ℕ × ℕ × ℕ := (6131602685952,3852030359297,[563, 127, 61, 43, 23, 19],563,5)
    let s10 : ℕ × ℕ × List ℕ × ℕ × ℕ := (6609954668544,4153077136933,[607, 127, 61, 47, 43, 23],607,4)
    let s11 : ℕ × ℕ × List ℕ × ℕ × ℕ := (7436199002112,4673067025577,[683, 127, 61, 47, 43, 23],683,6)
    let s12 : ℕ × ℕ × List ℕ × ℕ × ℕ := (8175470247936,5138321136469,[751, 127, 61, 43, 23, 19],751,4)
    let s13 : ℕ × ℕ × List ℕ × ℕ × ℕ := (8284186607616,5206740858659,[761, 61, 47, 43, 23, 19],761,5)
    let s14 : ℕ × ℕ × List ℕ × ℕ × ℕ := (8414646239232,5288844525287,[773, 127, 61, 47, 23, 19],773,6)
    refine TernarySound.closed_sound steps gap [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14] ?_ 7
      10871635968 6841972219 [127, 61, 47, 43, 23, 19] 127 4 ?_ ?_
    · intro s listed inv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · apply g1 p prime high residue far T allowed balance
          (137, insert 137 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)) (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 1500285763584) (den := 937350194003)
          (tops := [137, 127, 61, 47, 43, 19]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g2 p prime high residue far T allowed balance
          (151, insert 151 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)) (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 1652488667136) (den := 1033137805069)
          (tops := [151, 127, 61, 47, 43, 23]) (spent := 4) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g3 p prime high residue far T allowed balance
          (191, insert 191 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)) (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 2087354105856) (den := 1306816693829)
          (tops := [191, 127, 61, 47, 43, 23, 19]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g4 p prime high residue far T allowed balance
          (227, insert 227 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)) (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 2478733000704) (den := 1553127693713)
          (tops := [227, 127, 61, 47, 43, 23]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g4 p prime high residue far T allowed balance
          (257, insert 257 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)) (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 2804882079744) (den := 1758386860283)
          (tops := [257, 127, 61, 47, 23, 19]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g4 p prime high residue far T allowed balance
          (281, insert 281 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)) (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 3065801342976) (den := 1922594193539)
          (tops := [281, 127, 61, 43, 23, 19]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g4 p prime high residue far T allowed balance
          (367, insert 367 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)) (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 4000762036224) (den := 2511003804373)
          (tops := [367, 127, 61, 47, 43, 19]) (spent := 4) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g4 p prime high residue far T allowed balance
          (383, insert 383 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)) (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 4174708211712) (den := 2620475359877)
          (tops := [383, 127, 61, 47, 43, 23, 19]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          (487, insert 487 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)) (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 5305358352384) (den := 3332040470653)
          (tops := [487, 127, 47, 43, 23, 19]) (spent := 4) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          (563, insert 563 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)) (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 6131602685952) (den := 3852030359297)
          (tops := [563, 127, 61, 43, 23, 19]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          (607, insert 607 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)) (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 6609954668544) (den := 4153077136933)
          (tops := [607, 127, 61, 47, 43, 23]) (spent := 4) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          (683, insert 683 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)) (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 7436199002112) (den := 4673067025577)
          (tops := [683, 127, 61, 47, 43, 23]) (spent := 6) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          (751, insert 751 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)) (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 8175470247936) (den := 5138321136469)
          (tops := [751, 127, 61, 43, 23, 19]) (spent := 4) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          (761, insert 761 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)) (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 8284186607616) (den := 5206740858659)
          (tops := [761, 61, 47, 43, 23, 19]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          (773, insert 773 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)) (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 8414646239232) (den := 5288844525287)
          (tops := [773, 127, 61, 47, 23, 19]) (spent := 6) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
    · decide +kernel
    · refine ⟨by decide, ?_, by decide, ?_, ?_⟩
      · change (10871635968:ℚ) / 6841972219 = ∏ q ∈ T.filter (· ≤ 127), (1 + 1 / (q:ℚ))
        rw [fixed]
        decide +kernel
      · intro q
        change q ∈ ([127, 61, 47, 43, 23, 19] : List ℕ) ↔
          q ∈ (T.filter (· ≤ 127)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 127), ¬ r ∣ s+1)
        have expected : ([127, 61, 47, 43, 23, 19] : List ℕ).toFinset =
            (T.filter (· ≤ 127)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 127), ¬ r ∣ s+1) := by
          rw [fixed]
          decide +kernel
        rw [← expected]
        exact List.mem_toFinset.symm
      · change 4 ≤ ∑ q ∈ T.filter (· ≤ 127), (q+1).factorization 3
        rw [fixed]
        decide +kernel
  simp only [mem_insert, mem_singleton] at member
  rcases member with rfl
  exact seed1 equation

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1
