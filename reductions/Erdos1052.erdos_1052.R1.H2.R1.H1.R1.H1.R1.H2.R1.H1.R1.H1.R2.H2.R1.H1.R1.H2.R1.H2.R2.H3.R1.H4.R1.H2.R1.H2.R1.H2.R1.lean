import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-! Enumerate the next primes in the original window through 3061. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1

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
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ r ∈ ({6143,6277,9011,9343,15493,15737,18541,20983,25111,26717,28031,31231,33023,36671,48767,49277,66047,74167,91621,100447,106871,131063,131071} : Finset ℕ), T.filter (· ≤ r) ≠ insert r ({5,11,19,31,37,43,47,61,73,127,191,383,751,1531,3061} : Finset ℕ)

def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ r ∈ ({5503} : Finset ℕ), T.filter (· ≤ r) ≠ insert r ({5,11,19,31,37,43,47,61,73,127,191,383,751,1531,3061} : Finset ℕ)

def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ r ∈ ({6007,6121} : Finset ℕ), T.filter (· ≤ r) ≠ insert r ({5,11,19,31,37,43,47,61,73,127,191,383,751,1531,3061} : Finset ℕ)

def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 400 < p → p % 3 = 2 → 2^88 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ r ∈ ({8191} : Finset ℕ), T.filter (· ≤ r) ≠ insert r ({5,11,19,31,37,43,47,61,73,127,191,383,751,1531,3061} : Finset ℕ)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro g1 g2 g3 g4 p prime high residue far T allowed balance W member equation
  have positive : ∀ q ∈ T, 0 < q := fun q hq ↦ (allowed q hq).1.pos
  have normalized :
      (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-12)*3^8*(∏ r ∈ T,r) := by
    simpa only [show 3*4=12 by decide, show (9:ℕ)^4=3^8 by decide] using balance
  have profile := BalanceProfile.extract prime high residue (by omega : 12 ≤ p) far allowed normalized
  have steps := BalanceProfile.steps (bits := 88) (by decide : 2 ≤ 8) profile
  have gap := BalanceProfile.search_gap (bits := 88) profile
    (BalanceProfile.gap (by decide : 1 ≤ 8) profile)
  have seed1 (fixed : T.filter (· ≤ 3061) = ({5,11,19,31,37,43,47,61,73,127,191,383,751,1531,3061} : Finset ℕ)) : False := by
    let s0 : ℕ × ℕ × List ℕ × ℕ × ℕ := (94116225012788625408,58757190051833462099,[5503, 3061, 751, 191, 127, 73, 61],5503,5)
    let s1 : ℕ × ℕ × List ℕ × ℕ × ℕ := (102734425849715490816,64138549998430602731,[6007, 3061, 191, 127, 73, 61, 43],6007,5)
    let s2 : ℕ × ℕ × List ℕ × ℕ × ℕ := (104683780800925138944,65355762367303765493,[6121, 751, 191, 127, 73, 61, 43],6121,5)
    let s3 : ℕ × ℕ × List ℕ × ℕ × ℕ := (105059972107298930688,65590662999893323219,[6143, 3061, 751, 191, 127, 73, 61, 43],6143,6)
    let s4 : ℕ × ℕ × List ℕ × ℕ × ℕ := (107351319155212025856,67021421398393356641,[6277, 3061, 751, 191, 127, 61],6277,5)
    let s5 : ℕ × ℕ × List ℕ × ℕ × ℕ := (140079962809731907584,87457776433684878803,[8191, 3061, 751, 191, 127, 73, 61, 43],8191,5)
    let s6 : ℕ × ℕ × List ℕ × ℕ × ℕ := (154101638774573236224,96213163648386575863,[9011, 3061, 191, 127, 73, 61, 43],9011,6)
    let s7 : ℕ × ℕ × List ℕ × ℕ × ℕ := (159778707579850457088,99758027740192628819,[9343, 3061, 751, 191, 127, 61, 43],9343,5)
    let s8 : ℕ × ℕ × List ℕ × ℕ × ℕ := (264941277316160421888,165423431850455356769,[15493, 3061, 751, 191, 73, 43],15493,5)
    let s9 : ℕ × ℕ × List ℕ × ℕ × ℕ := (269113580895942475776,168028693411903178821,[15737, 3061, 751, 191, 127, 73],15737,6)
    let s10 : ℕ × ℕ × List ℕ × ℕ × ℕ := (317060872853765750784,197967846765590445353,[18541, 3061, 751, 191, 61, 43],18541,5)
    let s11 : ℕ × ℕ × List ℕ × ℕ × ℕ := (358818107861256634368,224041816983031352939,[20983, 3061, 751, 191, 127, 73],20983,5)
    let s12 : ℕ × ℕ × List ℕ × ℕ × ℕ := (429405276620848103424,268117717498017457163,[25111, 3061, 751, 191, 127, 61],25111,5)
    let s13 : ℕ × ℕ × List ℕ × ℕ × ℕ := (456867241986134900736,285265463677055171161,[26717, 3061, 751, 191, 127, 43],26717,6)
    let s14 : ℕ × ℕ × List ℕ × ℕ × ℕ := (479336122739551371264,299295437823540573523,[28031, 3061, 751, 191, 127, 61, 43],28031,6)
    let s15 : ℕ × ℕ × List ℕ × ℕ × ℕ := (534054858212102897664,333462802563839879123,[31231, 3061, 751, 191, 127, 73, 43],31231,5)
    let s16 : ℕ × ℕ × List ℕ × ℕ × ℕ := (564697350076731752448,352596526818407490259,[33023, 3061, 751, 191, 127, 73, 61],33023,6)
    let s17 : ℕ × ℕ × List ℕ × ℕ × ℕ := (627076708515440492544,391547322622348698643,[36671, 3061, 751, 127, 73, 61, 43],36671,6)
    let s18 : ℕ × ℕ × List ℕ × ℕ × ℕ := (833913528601685262336,520699961340680073811,[48767, 3061, 751, 191, 73, 61, 43],48767,6)
    let s19 : ℕ × ℕ × List ℕ × ℕ × ℕ := (842634327067623161856,526145385096165275641,[49277, 3061, 751, 127, 73, 61],49277,6)
    let s20 : ℕ × ℕ × List ℕ × ℕ × ℕ := (1129394700153463504896,705203730938296324051,[66047, 3061, 751, 191, 127, 73, 61],66047,6)
    let s21 : ℕ × ℕ × List ℕ × ℕ × ℕ := (1268243491415063003136,791903418966805812011,[74167, 3061, 751, 191, 61, 43],74167,5)
    let s22 : ℕ × ℕ × List ℕ × ℕ × ℕ := (1566699994208161234944,978265039022175836993,[91621, 3061, 191, 127, 73, 43],91621,5)
    let s23 : ℕ × ℕ × List ℕ × ℕ × ℕ := (1717621106483392413696,1072502901896513859251,[100447, 3061, 751, 191, 127, 61],100447,5)
    let s24 : ℕ × ℕ × List ℕ × ℕ × ℕ := (1827468967944539602944,1141093886612664715243,[106871, 3061, 751, 191, 127, 43],106871,6)
    let s25 : ℕ × ℕ × List ℕ × ℕ × ℕ := (2241142608117029142528,1399399164049327465579,[131063, 3061, 751, 191, 73, 61],131063,6)
    let s26 : ℕ × ℕ × List ℕ × ℕ × ℕ := (2241279404955710521344,1399484582461178213843,[131071, 3061, 751, 191, 127, 73, 61, 43],131071,5)
    refine TernarySound.closed_sound steps gap [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26] ?_ 4
      17099604835172352 10677301481343533 [3061, 751, 191, 127, 73, 61, 43] 3061 5 ?_ ?_
    · intro s listed inv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · apply g2 p prime high residue far T allowed balance
          5503 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 94116225012788625408) (den := 58757190051833462099)
          (tops := [5503, 3061, 751, 191, 127, 73, 61]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g3 p prime high residue far T allowed balance
          6007 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 102734425849715490816) (den := 64138549998430602731)
          (tops := [6007, 3061, 191, 127, 73, 61, 43]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g3 p prime high residue far T allowed balance
          6121 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 104683780800925138944) (den := 65355762367303765493)
          (tops := [6121, 751, 191, 127, 73, 61, 43]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          6143 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 105059972107298930688) (den := 65590662999893323219)
          (tops := [6143, 3061, 751, 191, 127, 73, 61, 43]) (spent := 6) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          6277 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 107351319155212025856) (den := 67021421398393356641)
          (tops := [6277, 3061, 751, 191, 127, 61]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g4 p prime high residue far T allowed balance
          8191 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 140079962809731907584) (den := 87457776433684878803)
          (tops := [8191, 3061, 751, 191, 127, 73, 61, 43]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          9011 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 154101638774573236224) (den := 96213163648386575863)
          (tops := [9011, 3061, 191, 127, 73, 61, 43]) (spent := 6) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          9343 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 159778707579850457088) (den := 99758027740192628819)
          (tops := [9343, 3061, 751, 191, 127, 61, 43]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          15493 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 264941277316160421888) (den := 165423431850455356769)
          (tops := [15493, 3061, 751, 191, 73, 43]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          15737 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 269113580895942475776) (den := 168028693411903178821)
          (tops := [15737, 3061, 751, 191, 127, 73]) (spent := 6) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          18541 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 317060872853765750784) (den := 197967846765590445353)
          (tops := [18541, 3061, 751, 191, 61, 43]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          20983 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 358818107861256634368) (den := 224041816983031352939)
          (tops := [20983, 3061, 751, 191, 127, 73]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          25111 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 429405276620848103424) (den := 268117717498017457163)
          (tops := [25111, 3061, 751, 191, 127, 61]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          26717 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 456867241986134900736) (den := 285265463677055171161)
          (tops := [26717, 3061, 751, 191, 127, 43]) (spent := 6) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          28031 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 479336122739551371264) (den := 299295437823540573523)
          (tops := [28031, 3061, 751, 191, 127, 61, 43]) (spent := 6) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          31231 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 534054858212102897664) (den := 333462802563839879123)
          (tops := [31231, 3061, 751, 191, 127, 73, 43]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          33023 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 564697350076731752448) (den := 352596526818407490259)
          (tops := [33023, 3061, 751, 191, 127, 73, 61]) (spent := 6) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          36671 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 627076708515440492544) (den := 391547322622348698643)
          (tops := [36671, 3061, 751, 127, 73, 61, 43]) (spent := 6) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          48767 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 833913528601685262336) (den := 520699961340680073811)
          (tops := [48767, 3061, 751, 191, 73, 61, 43]) (spent := 6) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          49277 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 842634327067623161856) (den := 526145385096165275641)
          (tops := [49277, 3061, 751, 127, 73, 61]) (spent := 6) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          66047 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 1129394700153463504896) (den := 705203730938296324051)
          (tops := [66047, 3061, 751, 191, 127, 73, 61]) (spent := 6) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          74167 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 1268243491415063003136) (den := 791903418966805812011)
          (tops := [74167, 3061, 751, 191, 61, 43]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          91621 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 1566699994208161234944) (den := 978265039022175836993)
          (tops := [91621, 3061, 191, 127, 73, 43]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          100447 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 1717621106483392413696) (den := 1072502901896513859251)
          (tops := [100447, 3061, 751, 191, 127, 61]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          106871 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 1827468967944539602944) (den := 1141093886612664715243)
          (tops := [106871, 3061, 751, 191, 127, 43]) (spent := 6) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          131063 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 2241142608117029142528) (den := 1399399164049327465579)
          (tops := [131063, 3061, 751, 191, 73, 61]) (spent := 6) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
      · apply g1 p prime high residue far T allowed balance
          131071 (by decide +kernel)
        apply H4WindowWeight.prefix_from_new_top (num := 2241279404955710521344) (den := 1399484582461178213843)
          (tops := [131071, 3061, 751, 191, 127, 73, 61, 43]) (spent := 5) positive fixed
        · decide
        · decide
        · unfold TernarySupport.weight
          decide +kernel
        · exact inv
    · decide +kernel
    · refine ⟨by decide, ?_, by decide, ?_, ?_⟩
      · change (17099604835172352:ℚ) / 10677301481343533 = ∏ q ∈ T.filter (· ≤ 3061), (1 + 1 / (q:ℚ))
        rw [fixed]
        decide +kernel
      · intro q
        change q ∈ ([3061, 751, 191, 127, 73, 61, 43] : List ℕ) ↔
          q ∈ (T.filter (· ≤ 3061)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 3061), ¬ r ∣ s+1)
        have expected : ([3061, 751, 191, 127, 73, 61, 43] : List ℕ).toFinset =
            (T.filter (· ≤ 3061)).filter (fun r ↦ ∀ s ∈ T.filter (· ≤ 3061), ¬ r ∣ s+1) := by
          rw [fixed]
          decide +kernel
        rw [← expected]
        exact List.mem_toFinset.symm
      · change 5 ≤ ∑ q ∈ T.filter (· ≤ 3061), (q+1).factorization 3
        rw [fixed]
        decide +kernel
  simp only [mem_insert, mem_singleton] at member
  rcases member with rfl
  exact seed1 equation

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
