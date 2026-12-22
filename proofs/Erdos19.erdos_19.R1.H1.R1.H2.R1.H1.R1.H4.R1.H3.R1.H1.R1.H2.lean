import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1

/-!
# Closed-Form 12-Coloring for Erdős #19 Step H2

Proof of `Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1.H2`:
any linear hypergraph `L` on `Fin 12` containing a 6-point line `b`, with all other lines of
size `2` or `3`, at least three 3-point lines through some point `x ∈ b`, and at least one
3-point line `t` disjoint from `b`, admits a proper 12-coloring of its intersecting lines.

1. Normalize `Fin 12` so `b = {6,7,8,9,10,11}`, the three 3-point lines through `6` are
   `{6,0,1}`, `{6,2,3}`, `{6,4,5}`, and `t = {0,2,4}`.
2. Apply at most two transpositions on `{7,8,9,10,11}` to align `{y, 0, 3}` to `y = 9`
   and `{y, 1, 3}` to `y = 10` (or, in the Pasch case `{1, 3, 4} ∈ L`, avoid `{10, 2, 5}`
   and `{9, 0, 5}`).
3. Assign an explicit closed-form 12-coloring using a Latin-square 6-coloring
   `4 + (y - 7 + u) % 6` on bipartite 2-point lines `{y, u}` plus direct assignments on the
   remaining lines, and verify every color class is pairwise disjoint.
-/

namespace Erdos19H2

open Finset

private def B0 : Finset (Fin 12) := {6, 7, 8, 9, 10, 11}
private def S601 : Finset (Fin 12) := {6, 0, 1}
private def S623 : Finset (Fin 12) := {6, 2, 3}
private def S645 : Finset (Fin 12) := {6, 4, 5}
private def T024 : Finset (Fin 12) := {0, 2, 4}
private def T135 : Finset (Fin 12) := {1, 3, 5}
private def T035 : Finset (Fin 12) := {0, 3, 5}
private def T125 : Finset (Fin 12) := {1, 2, 5}
private def T134 : Finset (Fin 12) := {1, 3, 4}

private def liftY (y : Fin 5) : Fin 12 := ⟨y.val + 7, by omega⟩
private def liftU (u : Fin 6) : Fin 12 := ⟨u.val, by omega⟩

private def optLine (a b : Fin 12) : Option (Fin 5) → Finset (Fin 12)
  | none => {a, b}
  | some y => {liftY y, a, b}

private inductive LineKind
  | baseB
  | t024
  | t135
  | e13
  | s601
  | s623
  | s645
  | t035
  | t125
  | t134
  | y13
  | y03
  | e03
  | e25 (y : Option (Fin 5))
  | e05 (y : Option (Fin 5))
  | e12 (y : Option (Fin 5))
  | e15 (y : Option (Fin 5))
  | e35 (y : Option (Fin 5))
  | e34 (y : Option (Fin 5))
  | e14 (y : Option (Fin 5))
  | bip (y : Fin 5) (u : Fin 6)
  deriving DecidableEq

private def LineKind.toFinset : LineKind → Finset (Fin 12)
  | .baseB => B0
  | .t024 => T024
  | .t135 => T135
  | .e13 => {1, 3}
  | .s601 => S601
  | .s623 => S623
  | .s645 => S645
  | .t035 => T035
  | .t125 => T125
  | .t134 => T134
  | .y13 => {10, 1, 3}
  | .y03 => {9, 0, 3}
  | .e03 => {0, 3}
  | .e25 y => optLine 2 5 y
  | .e05 y => optLine 0 5 y
  | .e12 y => optLine 1 2 y
  | .e15 y => optLine 1 5 y
  | .e35 y => optLine 3 5 y
  | .e34 y => optLine 3 4 y
  | .e14 y => optLine 1 4 y
  | .bip y u => {liftY y, liftU u}

private def LineKind.color (L : Finset (Finset (Fin 12))) : LineKind → Fin 12
  | .baseB => 0
  | .t024 => 0
  | .t135 => 0
  | .e13 => 0
  | .s601 => 1
  | .s623 => 2
  | .s645 => 3
  | .t035 => 11
  | .t125 => 10
  | .t134 => 4
  | .y13 => 4
  | .y03 => 6
  | .e03 => 3
  | .e25 _ => 1
  | .e05 _ => 2
  | .e12 _ => 3
  | .e15 _ => 10
  | .e35 _ => 11
  | .e34 none => 1
  | .e34 (some y) => if ({liftY y, 2, 5} : Finset (Fin 12)) ∈ L then 10 else 1
  | .e14 none => 2
  | .e14 (some y) => if ({liftY y, 0, 5} : Finset (Fin 12)) ∈ L then 11 else 2
  | .bip y u =>
      if T134 ∈ L ∧ y = 3 ∧ u = 3 then 1
      else if T134 ∈ L ∧ y = 2 ∧ u = 4 then 2
      else ⟨4 + (y.val + u.val) % 6, by omega⟩

private structure IsNormalized (L : Finset (Finset (Fin 12))) : Prop where
  mem_B0 : B0 ∈ L
  mem_601 : S601 ∈ L
  mem_623 : S623 ∈ L
  mem_645 : S645 ∈ L
  mem_024 : T024 ∈ L
  card_le : ∀ a ∈ L, a ≠ B0 → a.card ≤ 3
  card_ge : ∀ a ∈ L, 2 ≤ a.card
  linear : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1
  align_y03 : ∀ y : Fin 5, ({liftY y, 0, 3} : Finset (Fin 12)) ∈ L → y = 2
  align_y13 : T134 ∉ L → ∀ y : Fin 5, ({liftY y, 1, 3} : Finset (Fin 12)) ∈ L → y = 3
  avoid_10_25 : T134 ∈ L → ({10, 2, 5} : Finset (Fin 12)) ∉ L
  avoid_9_05 : T134 ∈ L → ({9, 0, 5} : Finset (Fin 12)) ∉ L

private lemma not_both_of_two_mem {L : Finset (Finset (Fin 12))} (hN : IsNormalized L)
    {A B : Finset (Fin 12)} (hA : A ∈ L) (hB : B ∈ L) (hne : A ≠ B)
    {p q : Fin 12} (hpq : p ≠ q) (hpA : p ∈ A) (hqA : q ∈ A) (hpB : p ∈ B) (hqB : q ∈ B) :
    False := by
  have hsub : ({p, q} : Finset (Fin 12)) ⊆ A ∩ B := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_inter.mpr ⟨hpA, hpB⟩
    · exact mem_inter.mpr ⟨hqA, hqB⟩
  have hcard : 2 ≤ (A ∩ B).card := by
    calc 2 = ({p, q} : Finset (Fin 12)).card := (card_pair hpq).symm
      _ ≤ (A ∩ B).card := card_le_card hsub
  have hle := hN.linear A hA B hB hne
  omega

private lemma mem_sub_lt6 (z : Fin 12) : z ∉ B0 ↔ z.val < 6 := by
  fin_cases z <;> decide

private lemma classify_line {L : Finset (Finset (Fin 12))} (hN : IsNormalized L)
    {A : Finset (Fin 12)} (hA : A ∈ L) :
    ∃ k : LineKind, k.toFinset = A := by
  by_cases hAB : A = B0
  · exact ⟨.baseB, hAB.symm⟩
  have hcard_le : A.card ≤ 3 := hN.card_le A hA hAB
  have hcard_ge : 2 ≤ A.card := hN.card_ge A hA
  have hAB_le : (A ∩ B0).card ≤ 1 := hN.linear A hA B0 hN.mem_B0 hAB
  by_cases h6 : (6 : Fin 12) ∈ A
  · have h6B : (6 : Fin 12) ∈ A ∩ B0 := mem_inter.mpr ⟨h6, by decide⟩
    have hAB_eq : A ∩ B0 = {6} :=
      eq_singleton_iff_unique_mem.mpr ⟨h6B, fun z hz => card_le_one.mp hAB_le z hz 6 h6B⟩
    have hne6 : (A.erase 6).Nonempty := by
      have : 1 ≤ (A.erase 6).card := by rw [card_erase_of_mem h6]; omega
      exact card_pos.mp this
    obtain ⟨u, hu⟩ := hne6
    have huA : u ∈ A := mem_of_mem_erase hu
    have hu_ne6 : u ≠ 6 := ne_of_mem_erase hu
    have hu_notB : u ∉ B0 := fun huB => hu_ne6 (mem_singleton.mp (hAB_eq ▸ mem_inter.mpr ⟨huA, huB⟩))
    have hult : u.val < 6 := (mem_sub_lt6 u).mp hu_notB
    fin_cases u
    · by_contra hno; exact not_both_of_two_mem hN hA hN.mem_601
        (fun h => hno ⟨.s601, h.symm⟩) (by decide) h6 huA (by decide) (by decide)
    · by_contra hno; exact not_both_of_two_mem hN hA hN.mem_601
        (fun h => hno ⟨.s601, h.symm⟩) (by decide) h6 huA (by decide) (by decide)
    · by_contra hno; exact not_both_of_two_mem hN hA hN.mem_623
        (fun h => hno ⟨.s623, h.symm⟩) (by decide) h6 huA (by decide) (by decide)
    · by_contra hno; exact not_both_of_two_mem hN hA hN.mem_623
        (fun h => hno ⟨.s623, h.symm⟩) (by decide) h6 huA (by decide) (by decide)
    · by_contra hno; exact not_both_of_two_mem hN hA hN.mem_645
        (fun h => hno ⟨.s645, h.symm⟩) (by decide) h6 huA (by decide) (by decide)
    · by_contra hno; exact not_both_of_two_mem hN hA hN.mem_645
        (fun h => hno ⟨.s645, h.symm⟩) (by decide) h6 huA (by decide) (by decide)
    all_goals exact absurd hult (by decide)
  have hsub_union : (A \ B0) ∪ (A ∩ B0) = A := sdiff_union_inter A B0
  have hsub_disj : Disjoint (A \ B0) (A ∩ B0) := disjoint_sdiff_inter A B0
  have hcard_split : (A \ B0).card + (A ∩ B0).card = A.card := by
    rw [← card_union_of_disjoint hsub_disj, hsub_union]
  have hpair_ok : ∀ u ∈ A \ B0, ∀ v ∈ A \ B0, u < v →
      A = T024 ∨ (u, v) = (1, 3) ∨ (u, v) = (1, 5) ∨ (u, v) = (3, 5) ∨
      (u, v) = (0, 3) ∨ (u, v) = (3, 4) ∨ (u, v) = (1, 4) ∨
      (u, v) = (1, 2) ∨ (u, v) = (2, 5) ∨ (u, v) = (0, 5) := by
    intro u hu v hv huv
    have huA : u ∈ A := (mem_sdiff.mp hu).1
    have hvA : v ∈ A := (mem_sdiff.mp hv).1
    have hult : u.val < 6 := (mem_sub_lt6 u).mp (mem_sdiff.mp hu).2
    have hvlt : v.val < 6 := (mem_sub_lt6 v).mp (mem_sdiff.mp hv).2
    by_cases hAT : A = T024
    · exact Or.inl hAT
    right
    have hne_601 : A ≠ S601 := fun h => h6 (h ▸ by decide)
    have hne_623 : A ≠ S623 := fun h => h6 (h ▸ by decide)
    have hne_645 : A ≠ S645 := fun h => h6 (h ▸ by decide)
    fin_cases u <;> fin_cases v
    all_goals first
      | exact absurd hult (by decide)
      | exact absurd hvlt (by decide)
      | exact absurd huv (by decide)
      | (exfalso; exact not_both_of_two_mem hN hA hN.mem_601 hne_601 (by decide) huA hvA (by decide) (by decide))
      | (exfalso; exact not_both_of_two_mem hN hA hN.mem_623 hne_623 (by decide) huA hvA (by decide) (by decide))
      | (exfalso; exact not_both_of_two_mem hN hA hN.mem_645 hne_645 (by decide) huA hvA (by decide) (by decide))
      | (exfalso; exact not_both_of_two_mem hN hA hN.mem_024 hAT (by decide) huA hvA (by decide) (by decide))
      | simp
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hAB_le with hAB0 | hAB1
  · have hAsdiff : A \ B0 = A := by
      have hempty : A ∩ B0 = ∅ := card_eq_zero.mp hAB0
      simpa [hempty] using hsub_union
    by_cases hA2 : A.card = 2
    · obtain ⟨u, v, huv, hAuv⟩ := card_eq_two.mp hA2
      have hpair_case : ∀ u' v' : Fin 12, u' < v' → A = {u', v'} → ∃ k : LineKind, k.toFinset = A := by
        intro u' v' hlt hEq
        have hu : u' ∈ A \ B0 := hAsdiff.symm ▸ (hEq.symm ▸ mem_insert_self u' {v'})
        have hv : v' ∈ A \ B0 := hAsdiff.symm ▸ (hEq.symm ▸ mem_insert_of_mem (mem_singleton_self v'))
        rcases hpair_ok u' hu v' hv hlt with hT | h | h | h | h | h | h | h | h | h
        · exfalso; have := congrArg Finset.card hT; rw [hA2] at this; simp [T024] at this
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨.e13, hEq.symm⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨.e15 none, hEq.symm⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨.e35 none, hEq.symm⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨.e03, hEq.symm⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨.e34 none, hEq.symm⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨.e14 none, hEq.symm⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨.e12 none, hEq.symm⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨.e25 none, hEq.symm⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨.e05 none, hEq.symm⟩
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact hpair_case u v hlt hAuv
      · exact hpair_case v u hgt (by rw [hAuv, pair_comm])
    · have hA3 : A.card = 3 := by omega
      by_cases hAT : A = T024
      · exact ⟨.t024, hAT.symm⟩
      have hne_601 : A ≠ S601 := fun h => h6 (h ▸ by decide)
      have hne_623 : A ≠ S623 := fun h => h6 (h ▸ by decide)
      have hne_645 : A ≠ S645 := fun h => h6 (h ▸ by decide)
      have h_no2 : ∀ p q : Fin 12, p ≠ q → p ∈ A → q ∈ A →
          ¬ (p ∈ S601 ∧ q ∈ S601) ∧ ¬ (p ∈ S623 ∧ q ∈ S623) ∧
          ¬ (p ∈ S645 ∧ q ∈ S645) ∧ ¬ (p ∈ T024 ∧ q ∈ T024) := by
        intro p q hpq hp hq
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro ⟨hp', hq'⟩; exact not_both_of_two_mem hN hA hN.mem_601 hne_601 hpq hp hq hp' hq'
        · rintro ⟨hp', hq'⟩; exact not_both_of_two_mem hN hA hN.mem_623 hne_623 hpq hp hq hp' hq'
        · rintro ⟨hp', hq'⟩; exact not_both_of_two_mem hN hA hN.mem_645 hne_645 hpq hp hq hp' hq'
        · rintro ⟨hp', hq'⟩; exact not_both_of_two_mem hN hA hN.mem_024 hAT hpq hp hq hp' hq'
      have h01 : ¬ ((0 : Fin 12) ∈ A ∧ (1 : Fin 12) ∈ A) :=
        fun ⟨h0, h1⟩ => (h_no2 0 1 (by decide) h0 h1).1 ⟨by decide, by decide⟩
      have h23 : ¬ ((2 : Fin 12) ∈ A ∧ (3 : Fin 12) ∈ A) :=
        fun ⟨h2, h3⟩ => (h_no2 2 3 (by decide) h2 h3).2.1 ⟨by decide, by decide⟩
      have h45 : ¬ ((4 : Fin 12) ∈ A ∧ (5 : Fin 12) ∈ A) :=
        fun ⟨h4, h5⟩ => (h_no2 4 5 (by decide) h4 h5).2.2.1 ⟨by decide, by decide⟩
      have h02 : ¬ ((0 : Fin 12) ∈ A ∧ (2 : Fin 12) ∈ A) :=
        fun ⟨h0, h2⟩ => (h_no2 0 2 (by decide) h0 h2).2.2.2 ⟨by decide, by decide⟩
      have h04 : ¬ ((0 : Fin 12) ∈ A ∧ (4 : Fin 12) ∈ A) :=
        fun ⟨h0, h4⟩ => (h_no2 0 4 (by decide) h0 h4).2.2.2 ⟨by decide, by decide⟩
      have h24 : ¬ ((2 : Fin 12) ∈ A ∧ (4 : Fin 12) ∈ A) :=
        fun ⟨h2, h4⟩ => (h_no2 2 4 (by decide) h2 h4).2.2.2 ⟨by decide, by decide⟩
      have hsub6 : A ⊆ {0, 1, 2, 3, 4, 5} := by
        intro z hz
        have hzB : z ∉ B0 := (mem_sdiff.mp (hAsdiff.symm ▸ hz)).2
        have hzlt : z.val < 6 := (mem_sub_lt6 z).mp hzB
        fin_cases z <;> first | decide | exact absurd hzlt (by decide)
      by_cases h0 : (0 : Fin 12) ∈ A
      · have h1 : (1 : Fin 12) ∉ A := fun h => h01 ⟨h0, h⟩
        have h2 : (2 : Fin 12) ∉ A := fun h => h02 ⟨h0, h⟩
        have h4 : (4 : Fin 12) ∉ A := fun h => h04 ⟨h0, h⟩
        have hsub : A ⊆ T035 := by
          intro z hz
          have hz6 := hsub6 hz
          simp only [mem_insert, mem_singleton] at hz6
          rcases hz6 with rfl | rfl | rfl | rfl | rfl | rfl
          · decide
          · exact absurd hz h1
          · exact absurd hz h2
          · decide
          · exact absurd hz h4
          · decide
        exact ⟨.t035, (eq_of_subset_of_card_le hsub (by rw [hA3]; decide)).symm⟩
      · by_cases h2 : (2 : Fin 12) ∈ A
        · have h3 : (3 : Fin 12) ∉ A := fun h => h23 ⟨h2, h⟩
          have h4 : (4 : Fin 12) ∉ A := fun h => h24 ⟨h2, h⟩
          have hsub : A ⊆ T125 := by
            intro z hz
            have hz6 := hsub6 hz
            simp only [mem_insert, mem_singleton] at hz6
            rcases hz6 with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hz h0
            · decide
            · decide
            · exact absurd hz h3
            · exact absurd hz h4
            · decide
          exact ⟨.t125, (eq_of_subset_of_card_le hsub (by rw [hA3]; decide)).symm⟩
        · by_cases h4 : (4 : Fin 12) ∈ A
          · have h5 : (5 : Fin 12) ∉ A := fun h => h45 ⟨h4, h⟩
            have hsub : A ⊆ T134 := by
              intro z hz
              have hz6 := hsub6 hz
              simp only [mem_insert, mem_singleton] at hz6
              rcases hz6 with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hz h0
              · decide
              · exact absurd hz h2
              · decide
              · decide
              · exact absurd hz h5
            exact ⟨.t134, (eq_of_subset_of_card_le hsub (by rw [hA3]; decide)).symm⟩
          · have hsub : A ⊆ T135 := by
              intro z hz
              have hz6 := hsub6 hz
              simp only [mem_insert, mem_singleton] at hz6
              rcases hz6 with rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hz h0
              · decide
              · exact absurd hz h2
              · decide
              · exact absurd hz h4
              · decide
            exact ⟨.t135, (eq_of_subset_of_card_le hsub (by rw [hA3]; decide)).symm⟩
  · obtain ⟨z, hz_eq⟩ := card_eq_one.mp hAB1
    have hz_mem : z ∈ A ∩ B0 := hz_eq.symm ▸ mem_singleton_self z
    have hzA : z ∈ A := (mem_inter.mp hz_mem).1
    have hzB : z ∈ B0 := (mem_inter.mp hz_mem).2
    have hzne6 : z ≠ 6 := fun h => h6 (h ▸ hzA)
    have hz_ge7 : 7 ≤ z.val := by
      have h1 : ¬ z.val < 6 := fun h => ((mem_sub_lt6 z).mpr h) hzB
      have h2 : z.val ≠ 6 := fun h => hzne6 (Fin.ext h)
      omega
    let y : Fin 5 := ⟨z.val - 7, by omega⟩
    have hyz : liftY y = z := Fin.ext (by dsimp [liftY, y]; omega)
    by_cases hS1 : (A \ B0).card = 1
    · obtain ⟨u, hu_eq⟩ := card_eq_one.mp hS1
      have hu_mem : u ∈ A \ B0 := hu_eq.symm ▸ mem_singleton_self u
      have hult : u.val < 6 := (mem_sub_lt6 u).mp (mem_sdiff.mp hu_mem).2
      let u6 : Fin 6 := ⟨u.val, hult⟩
      have hu6 : liftU u6 = u := Fin.ext rfl
      refine ⟨.bip y u6, ?_⟩
      change ({liftY y, liftU u6} : Finset (Fin 12)) = A
      rw [hyz, hu6, ← hsub_union, hu_eq, hz_eq]
      ext w; simp [or_comm]
    · have hS2 : (A \ B0).card = 2 := by omega
      obtain ⟨u, v, huv, huv_eq⟩ := card_eq_two.mp hS2
      have htriple_case : ∀ u' v' : Fin 12, u' < v' → A \ B0 = {u', v'} →
          ∃ k : LineKind, k.toFinset = A := by
        intro u' v' hlt huv'
        have hA_eq : A = {liftY y, u', v'} := by
          rw [hyz, ← hsub_union, huv', hz_eq]
          ext w; simp [or_comm, or_left_comm]
        have hu : u' ∈ A \ B0 := huv'.symm ▸ mem_insert_self u' {v'}
        have hv : v' ∈ A \ B0 := huv'.symm ▸ mem_insert_of_mem (mem_singleton_self v')
        have hAT : A ≠ T024 := by
          intro h
          have hzT : z ∈ T024 := h ▸ hzA
          have : z.val < 6 := by
            simp only [T024, mem_insert, mem_singleton] at hzT
            rcases hzT with rfl | rfl | rfl <;> decide
          omega
        rcases hpair_ok u' hu v' hv hlt with hT | h | h | h | h | h | h | h | h | h
        · exact absurd hT hAT
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          have hnot134 : T134 ∉ L := by
            intro h134
            have hne : A ≠ T134 := by
              intro heq
              have hzT : z ∈ T134 := heq ▸ hzA
              have : z.val < 6 := by
                simp only [T134, mem_insert, mem_singleton] at hzT
                rcases hzT with rfl | rfl | rfl <;> decide
              omega
            have h1A : (1 : Fin 12) ∈ A := by rw [hA_eq]; simp
            have h3A : (3 : Fin 12) ∈ A := by rw [hA_eq]; simp
            exact not_both_of_two_mem hN hA h134 hne (by decide) h1A h3A (by decide) (by decide)
          have hy3 : y = 3 := hN.align_y13 hnot134 y (hA_eq ▸ hA)
          rw [hy3] at hA_eq
          exact ⟨.y13, hA_eq.symm⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨.e15 (some y), hA_eq.symm⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨.e35 (some y), hA_eq.symm⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          have hy2 : y = 2 := hN.align_y03 y (hA_eq ▸ hA)
          rw [hy2] at hA_eq
          exact ⟨.y03, hA_eq.symm⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨.e34 (some y), hA_eq.symm⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨.e14 (some y), hA_eq.symm⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨.e12 (some y), hA_eq.symm⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨.e25 (some y), hA_eq.symm⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨.e05 (some y), hA_eq.symm⟩
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · exact htriple_case u v hlt huv_eq
      · exact htriple_case v u hgt (by rw [huv_eq, pair_comm])

private lemma liftY_injective : Function.Injective liftY := by
  intro a b h
  have := congrArg Fin.val h
  dsimp [liftY] at this
  exact Fin.ext (by omega)

private lemma liftU_injective : Function.Injective liftU := by
  intro a b h
  have := congrArg Fin.val h
  dsimp [liftU] at this
  exact Fin.ext (by omega)

private lemma liftY_ne_liftU (y : Fin 5) (u : Fin 6) : liftY y ≠ liftU u := by
  intro h
  have := congrArg Fin.val h
  dsimp [liftY, liftU] at this
  omega

private lemma optLine_mem_eq {a b : Fin 12} {y : Option (Fin 5)} {z : Fin 12}
    (hz : z ∈ optLine a b y) :
    z = a ∨ z = b ∨ ∃ y₀ : Fin 5, y = some y₀ ∧ z = liftY y₀ := by
  cases y with
  | none =>
    simp only [optLine, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | some y₀ =>
    simp only [optLine, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact Or.inr (Or.inr ⟨y₀, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

private lemma bip_same_mod_disj {y₁ y₂ : Fin 5} {u₁ u₂ : Fin 6} {z : Fin 12}
    (hmod : (y₁.val + u₁.val) % 6 = (y₂.val + u₂.val) % 6)
    (hne : ({liftY y₁, liftU u₁} : Finset (Fin 12)) ≠ {liftY y₂, liftU u₂})
    (hz1 : z ∈ ({liftY y₁, liftU u₁} : Finset (Fin 12)))
    (hz2 : z ∈ ({liftY y₂, liftU u₂} : Finset (Fin 12))) : False := by
  simp only [mem_insert, mem_singleton] at hz1 hz2
  rcases hz1 with rfl | rfl <;> rcases hz2 with h | h
  · have hy := liftY_injective h; subst hy
    have hu : u₁ = u₂ := Fin.ext (by omega)
    subst hu; exact hne rfl
  · exact absurd h (liftY_ne_liftU y₁ u₂)
  · exact absurd h.symm (liftY_ne_liftU y₂ u₁)
  · have hu := liftU_injective h; subst hu
    have hy : y₁ = y₂ := Fin.ext (by omega)
    subst hy; exact hne rfl

private lemma color_e34_eq (L : Finset (Finset (Fin 12))) (y : Option (Fin 5)) :
    (LineKind.e34 y).color L = 1 ∨ (LineKind.e34 y).color L = 10 := by
  cases y with
  | none => exact Or.inl rfl
  | some y₀ =>
    dsimp [LineKind.color]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

private lemma color_e14_eq (L : Finset (Finset (Fin 12))) (y : Option (Fin 5)) :
    (LineKind.e14 y).color L = 2 ∨ (LineKind.e14 y).color L = 11 := by
  cases y with
  | none => exact Or.inl rfl
  | some y₀ =>
    dsimp [LineKind.color]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

private lemma color_bip_val (L : Finset (Finset (Fin 12))) (y : Fin 5) (u : Fin 6) :
    ((LineKind.bip y u).color L = 1 ∧ T134 ∈ L ∧ y = 3 ∧ u = 3) ∨
    ((LineKind.bip y u).color L = 2 ∧ T134 ∈ L ∧ y = 2 ∧ u = 4) ∨
    (((LineKind.bip y u).color L).val = 4 + (y.val + u.val) % 6 ∧
      ¬ (T134 ∈ L ∧ y = 3 ∧ u = 3) ∧ ¬ (T134 ∈ L ∧ y = 2 ∧ u = 4)) := by
  dsimp [LineKind.color]
  split_ifs with h1 h2
  · exact Or.inl ⟨rfl, h1⟩
  · exact Or.inr (Or.inl ⟨rfl, h2⟩)
  · exact Or.inr (Or.inr ⟨rfl, h1, h2⟩)

private lemma color_only_bip {L : Finset (Finset (Fin 12))} {k : LineKind} {r : ℕ}
    (hr : r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5)
    (hk : (k.color L).val = 4 + r) :
    ∃ y u, k = .bip y u ∧ (y.val + u.val) % 6 = r := by
  cases k with
  | e34 y =>
    rcases color_e34_eq L y with h | h <;> rw [h] at hk <;>
      rcases hr with rfl | rfl | rfl | rfl <;> exact absurd hk (by decide)
  | e14 y =>
    rcases color_e14_eq L y with h | h <;> rw [h] at hk <;>
      rcases hr with rfl | rfl | rfl | rfl <;> exact absurd hk (by decide)
  | bip y u =>
    rcases color_bip_val L y u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · rw [h] at hk; rcases hr with rfl | rfl | rfl | rfl <;> exact absurd hk (by decide)
    · rw [h] at hk; rcases hr with rfl | rfl | rfl | rfl <;> exact absurd hk (by decide)
    · exact ⟨y, u, rfl, by omega⟩
  | _ =>
    dsimp [LineKind.color] at hk
    rcases hr with rfl | rfl | rfl | rfl <;> exact absurd hk (by decide)

private lemma color_proper_of_norm {L : Finset (Finset (Fin 12))} (hN : IsNormalized L) :
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B := by
  classical
  have hcls : ∀ A : L, ∃ k : LineKind, k.toFinset = A.val := fun A => classify_line hN A.property
  let kindOf : L → LineKind := fun A => Classical.choose (hcls A)
  have hkind : ∀ A : L, (kindOf A).toFinset = A.val := fun A => Classical.choose_spec (hcls A)
  refine ⟨fun A => (kindOf A).color L, ?_⟩
  intro A B hAB hmeet hcol
  obtain ⟨z, hz⟩ := hmeet
  have hzA : z ∈ (kindOf A).toFinset := hkind A ▸ (mem_inter.mp hz).1
  have hzB : z ∈ (kindOf B).toFinset := hkind B ▸ (mem_inter.mp hz).2
  have hA : (kindOf A).toFinset ∈ L := hkind A ▸ A.property
  have hB : (kindOf B).toFinset ∈ L := hkind B ▸ B.property
  have hne : (kindOf A).toFinset ≠ (kindOf B).toFinset := by
    rw [hkind A, hkind B]
    exact fun h => hAB (Subtype.ext h)
  change (kindOf A).color L = (kindOf B).color L at hcol
  generalize hcA : (kindOf A).color L = c at hcol
  have hcB : (kindOf B).color L = c := hcol.symm
  fin_cases c
  · -- Color 0
    have h0 : ∀ k : LineKind, k.color L = 0 → k = .baseB ∨ k = .t024 ∨ k = .t135 ∨ k = .e13 := by
      intro k hk
      cases k with
      | baseB => exact Or.inl rfl
      | t024 => exact Or.inr (Or.inl rfl)
      | t135 => exact Or.inr (Or.inr (Or.inl rfl))
      | e13 => exact Or.inr (Or.inr (Or.inr rfl))
      | e34 y => rcases color_e34_eq L y with h | h <;> rw [h] at hk <;> exact absurd hk (by decide)
      | e14 y => rcases color_e14_eq L y with h | h <;> rw [h] at hk <;> exact absurd hk (by decide)
      | bip y u =>
        rcases color_bip_val L y u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · rw [h] at hk; exact absurd hk (by decide)
        · rw [h] at hk; exact absurd hk (by decide)
        · have hv := congrArg Fin.val hk; dsimp at hv; omega
      | _ => dsimp [LineKind.color] at hk; exact absurd hk (by decide)
    rcases h0 _ hcA with hka | hka | hka | hka <;>
    rcases h0 _ hcB with hkb | hkb | hkb | hkb
    all_goals rw [hka] at hzA hA hne; rw [hkb] at hzB hB hne
    all_goals first
      | exact hne rfl
      | (exfalso; revert hzA hzB; fin_cases z <;> decide)
      | (exact not_both_of_two_mem hN hA hB hne (p := 1) (q := 3) (by decide) (by decide) (by decide) (by decide) (by decide))
  · -- Color 1
    have h1 : ∀ k : LineKind, k.color L = 1 →
        k = .s601 ∨ (∃ y, k = .e25 y) ∨
        (∃ y, k = .e34 y ∧ ∀ y₀, y = some y₀ → ({liftY y₀, 2, 5} : Finset (Fin 12)) ∉ L) ∨
        (k = .bip 3 3 ∧ T134 ∈ L) := by
      intro k hk
      cases k with
      | s601 => exact Or.inl rfl
      | e25 y => exact Or.inr (Or.inl ⟨y, rfl⟩)
      | e34 y =>
        refine Or.inr (Or.inr (Or.inl ⟨y, rfl, ?_⟩))
        intro y₀ hy₀ hmem; subst hy₀; dsimp [LineKind.color] at hk
        rw [if_pos hmem] at hk; exact absurd hk (by decide)
      | e14 y => rcases color_e14_eq L y with h | h <;> rw [h] at hk <;> exact absurd hk (by decide)
      | bip y u =>
        rcases color_bip_val L y u with ⟨_, h134, rfl, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, h134⟩))
        · rw [h] at hk; exact absurd hk (by decide)
        · have hv := congrArg Fin.val hk; dsimp at hv; omega
      | _ => dsimp [LineKind.color] at hk; exact absurd hk (by decide)
    rcases h1 _ hcA with hka | ⟨y₁, hka⟩ | ⟨y₁, hka, hy₁⟩ | ⟨hka, h134⟩ <;>
    rcases h1 _ hcB with hkb | ⟨y₂, hkb⟩ | ⟨y₂, hkb, hy₂⟩ | ⟨hkb, h134'⟩
    all_goals rw [hka] at hzA hA hne; rw [hkb] at hzB hB hne
    · exact hne rfl
    · rcases optLine_mem_eq hzB with rfl | rfl | ⟨y₀, _, rfl⟩
      · revert hzA; decide
      · revert hzA; decide
      · have : (liftY y₀).val < 7 := by
          simp only [LineKind.toFinset, S601, mem_insert, mem_singleton] at hzA
          rcases hzA with h | h | h <;> (rw [h]; decide)
        dsimp [liftY] at this; omega
    · rcases optLine_mem_eq hzB with rfl | rfl | ⟨y₀, _, rfl⟩
      · revert hzA; decide
      · revert hzA; decide
      · have : (liftY y₀).val < 7 := by
          simp only [LineKind.toFinset, S601, mem_insert, mem_singleton] at hzA
          rcases hzA with h | h | h <;> (rw [h]; decide)
        dsimp [liftY] at this; omega
    · revert hzA hzB; fin_cases z <;> decide
    · rcases optLine_mem_eq hzA with rfl | rfl | ⟨y₀, _, rfl⟩
      · revert hzB; decide
      · revert hzB; decide
      · have : (liftY y₀).val < 7 := by
          simp only [LineKind.toFinset, S601, mem_insert, mem_singleton] at hzB
          rcases hzB with h | h | h <;> (rw [h]; decide)
        dsimp [liftY] at this; omega
    · exact not_both_of_two_mem hN hA hB hne (p := 2) (q := 5) (by decide)
        (by cases y₁ <;> simp [LineKind.toFinset, optLine])
        (by cases y₁ <;> simp [LineKind.toFinset, optLine])
        (by cases y₂ <;> simp [LineKind.toFinset, optLine])
        (by cases y₂ <;> simp [LineKind.toFinset, optLine])
    · rcases optLine_mem_eq hzA with rfl | rfl | ⟨y₀, rfl, rfl⟩ <;>
      rcases optLine_mem_eq hzB with h | h | ⟨y₀', rfl, h⟩
      all_goals first
        | exact absurd h (by decide)
        | (have := congrArg Fin.val h; dsimp [liftY] at this; omega)
        | (have := liftY_injective h; subst this; exact hy₂ y₀ rfl hA)
    · rcases optLine_mem_eq hzA with rfl | rfl | ⟨y₀, rfl, rfl⟩
      · revert hzB; decide
      · revert hzB; decide
      · simp only [LineKind.toFinset, mem_insert, mem_singleton] at hzB
        rcases hzB with h | h
        · have : y₀ = 3 := liftY_injective h; subst this; exact hN.avoid_10_25 h134' hA
        · exact absurd h (liftY_ne_liftU y₀ 3)
    · rcases optLine_mem_eq hzA with rfl | rfl | ⟨y₀, _, rfl⟩
      · revert hzB; decide
      · revert hzB; decide
      · have : (liftY y₀).val < 7 := by
          simp only [LineKind.toFinset, S601, mem_insert, mem_singleton] at hzB
          rcases hzB with h | h | h <;> (rw [h]; decide)
        dsimp [liftY] at this; omega
    · rcases optLine_mem_eq hzA with rfl | rfl | ⟨y₀, rfl, rfl⟩ <;>
      rcases optLine_mem_eq hzB with h | h | ⟨y₀', rfl, h⟩
      all_goals first
        | exact absurd h (by decide)
        | (have := congrArg Fin.val h; dsimp [liftY] at this; omega)
        | (have := liftY_injective h; subst this; exact hy₁ y₀ rfl hB)
    · exact not_both_of_two_mem hN hA hB hne (p := 3) (q := 4) (by decide)
        (by cases y₁ <;> simp [LineKind.toFinset, optLine])
        (by cases y₁ <;> simp [LineKind.toFinset, optLine])
        (by cases y₂ <;> simp [LineKind.toFinset, optLine])
        (by cases y₂ <;> simp [LineKind.toFinset, optLine])
    · have hne134 : (LineKind.e34 y₁).toFinset ≠ T134 := by
        intro h
        have : (1 : Fin 12) ∈ optLine 3 4 y₁ := by rw [← LineKind.toFinset, h]; decide
        rcases optLine_mem_eq this with h' | h' | ⟨y₀, _, h'⟩
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · have := congrArg Fin.val h'; dsimp [liftY] at this; omega
      exact not_both_of_two_mem hN hA h134' hne134 (p := 3) (q := 4) (by decide)
        (by cases y₁ <;> simp [LineKind.toFinset, optLine])
        (by cases y₁ <;> simp [LineKind.toFinset, optLine]) (by decide) (by decide)
    · revert hzA hzB; fin_cases z <;> decide
    · rcases optLine_mem_eq hzB with rfl | rfl | ⟨y₀, rfl, rfl⟩
      · revert hzA; decide
      · revert hzA; decide
      · simp only [LineKind.toFinset, mem_insert, mem_singleton] at hzA
        rcases hzA with h | h
        · have : y₀ = 3 := liftY_injective h; subst this; exact hN.avoid_10_25 h134 hB
        · exact absurd h (liftY_ne_liftU y₀ 3)
    · have hne134 : (LineKind.e34 y₂).toFinset ≠ T134 := by
        intro h
        have : (1 : Fin 12) ∈ optLine 3 4 y₂ := by rw [← LineKind.toFinset, h]; decide
        rcases optLine_mem_eq this with h' | h' | ⟨y₀, _, h'⟩
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · have := congrArg Fin.val h'; dsimp [liftY] at this; omega
      exact not_both_of_two_mem hN hB h134 hne134 (p := 3) (q := 4) (by decide)
        (by cases y₂ <;> simp [LineKind.toFinset, optLine])
        (by cases y₂ <;> simp [LineKind.toFinset, optLine]) (by decide) (by decide)
    · exact hne rfl
  · -- Color 2
    have h2 : ∀ k : LineKind, k.color L = 2 →
        k = .s623 ∨ (∃ y, k = .e05 y) ∨
        (∃ y, k = .e14 y ∧ ∀ y₀, y = some y₀ → ({liftY y₀, 0, 5} : Finset (Fin 12)) ∉ L) ∨
        (k = .bip 2 4 ∧ T134 ∈ L) := by
      intro k hk
      cases k with
      | s623 => exact Or.inl rfl
      | e05 y => exact Or.inr (Or.inl ⟨y, rfl⟩)
      | e14 y =>
        refine Or.inr (Or.inr (Or.inl ⟨y, rfl, ?_⟩))
        intro y₀ hy₀ hmem; subst hy₀; dsimp [LineKind.color] at hk
        rw [if_pos hmem] at hk; exact absurd hk (by decide)
      | e34 y => rcases color_e34_eq L y with h | h <;> rw [h] at hk <;> exact absurd hk (by decide)
      | bip y u =>
        rcases color_bip_val L y u with ⟨h, _⟩ | ⟨_, h134, rfl, rfl⟩ | ⟨h, _⟩
        · rw [h] at hk; exact absurd hk (by decide)
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, h134⟩))
        · have hv := congrArg Fin.val hk; dsimp at hv; omega
      | _ => dsimp [LineKind.color] at hk; exact absurd hk (by decide)
    rcases h2 _ hcA with hka | ⟨y₁, hka⟩ | ⟨y₁, hka, hy₁⟩ | ⟨hka, h134⟩ <;>
    rcases h2 _ hcB with hkb | ⟨y₂, hkb⟩ | ⟨y₂, hkb, hy₂⟩ | ⟨hkb, h134'⟩
    all_goals rw [hka] at hzA hA hne; rw [hkb] at hzB hB hne
    · exact hne rfl
    · rcases optLine_mem_eq hzB with rfl | rfl | ⟨y₀, _, rfl⟩
      · revert hzA; decide
      · revert hzA; decide
      · have : (liftY y₀).val < 7 := by
          simp only [LineKind.toFinset, S623, mem_insert, mem_singleton] at hzA
          rcases hzA with h | h | h <;> (rw [h]; decide)
        dsimp [liftY] at this; omega
    · rcases optLine_mem_eq hzB with rfl | rfl | ⟨y₀, _, rfl⟩
      · revert hzA; decide
      · revert hzA; decide
      · have : (liftY y₀).val < 7 := by
          simp only [LineKind.toFinset, S623, mem_insert, mem_singleton] at hzA
          rcases hzA with h | h | h <;> (rw [h]; decide)
        dsimp [liftY] at this; omega
    · revert hzA hzB; fin_cases z <;> decide
    · rcases optLine_mem_eq hzA with rfl | rfl | ⟨y₀, _, rfl⟩
      · revert hzB; decide
      · revert hzB; decide
      · have : (liftY y₀).val < 7 := by
          simp only [LineKind.toFinset, S623, mem_insert, mem_singleton] at hzB
          rcases hzB with h | h | h <;> (rw [h]; decide)
        dsimp [liftY] at this; omega
    · exact not_both_of_two_mem hN hA hB hne (p := 0) (q := 5) (by decide)
        (by cases y₁ <;> simp [LineKind.toFinset, optLine])
        (by cases y₁ <;> simp [LineKind.toFinset, optLine])
        (by cases y₂ <;> simp [LineKind.toFinset, optLine])
        (by cases y₂ <;> simp [LineKind.toFinset, optLine])
    · rcases optLine_mem_eq hzA with rfl | rfl | ⟨y₀, rfl, rfl⟩ <;>
      rcases optLine_mem_eq hzB with h | h | ⟨y₀', rfl, h⟩
      all_goals first
        | exact absurd h (by decide)
        | (have := congrArg Fin.val h; dsimp [liftY] at this; omega)
        | (have := liftY_injective h; subst this; exact hy₂ y₀ rfl hA)
    · rcases optLine_mem_eq hzA with rfl | rfl | ⟨y₀, rfl, rfl⟩
      · revert hzB; decide
      · revert hzB; decide
      · simp only [LineKind.toFinset, mem_insert, mem_singleton] at hzB
        rcases hzB with h | h
        · have : y₀ = 2 := liftY_injective h; subst this; exact hN.avoid_9_05 h134' hA
        · exact absurd h (liftY_ne_liftU y₀ 4)
    · rcases optLine_mem_eq hzA with rfl | rfl | ⟨y₀, _, rfl⟩
      · revert hzB; decide
      · revert hzB; decide
      · have : (liftY y₀).val < 7 := by
          simp only [LineKind.toFinset, S623, mem_insert, mem_singleton] at hzB
          rcases hzB with h | h | h <;> (rw [h]; decide)
        dsimp [liftY] at this; omega
    · rcases optLine_mem_eq hzA with rfl | rfl | ⟨y₀, rfl, rfl⟩ <;>
      rcases optLine_mem_eq hzB with h | h | ⟨y₀', rfl, h⟩
      all_goals first
        | exact absurd h (by decide)
        | (have := congrArg Fin.val h; dsimp [liftY] at this; omega)
        | (have := liftY_injective h; subst this; exact hy₁ y₀ rfl hB)
    · exact not_both_of_two_mem hN hA hB hne (p := 1) (q := 4) (by decide)
        (by cases y₁ <;> simp [LineKind.toFinset, optLine])
        (by cases y₁ <;> simp [LineKind.toFinset, optLine])
        (by cases y₂ <;> simp [LineKind.toFinset, optLine])
        (by cases y₂ <;> simp [LineKind.toFinset, optLine])
    · have hne134 : (LineKind.e14 y₁).toFinset ≠ T134 := by
        intro h
        have : (3 : Fin 12) ∈ optLine 1 4 y₁ := by rw [← LineKind.toFinset, h]; decide
        rcases optLine_mem_eq this with h' | h' | ⟨y₀, _, h'⟩
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · have := congrArg Fin.val h'; dsimp [liftY] at this; omega
      exact not_both_of_two_mem hN hA h134' hne134 (p := 1) (q := 4) (by decide)
        (by cases y₁ <;> simp [LineKind.toFinset, optLine])
        (by cases y₁ <;> simp [LineKind.toFinset, optLine]) (by decide) (by decide)
    · revert hzA hzB; fin_cases z <;> decide
    · rcases optLine_mem_eq hzB with rfl | rfl | ⟨y₀, rfl, rfl⟩
      · revert hzA; decide
      · revert hzA; decide
      · simp only [LineKind.toFinset, mem_insert, mem_singleton] at hzA
        rcases hzA with h | h
        · have : y₀ = 2 := liftY_injective h; subst this; exact hN.avoid_9_05 h134 hB
        · exact absurd h (liftY_ne_liftU y₀ 4)
    · have hne134 : (LineKind.e14 y₂).toFinset ≠ T134 := by
        intro h
        have : (3 : Fin 12) ∈ optLine 1 4 y₂ := by rw [← LineKind.toFinset, h]; decide
        rcases optLine_mem_eq this with h' | h' | ⟨y₀, _, h'⟩
        · exact absurd h' (by decide)
        · exact absurd h' (by decide)
        · have := congrArg Fin.val h'; dsimp [liftY] at this; omega
      exact not_both_of_two_mem hN hB h134 hne134 (p := 1) (q := 4) (by decide)
        (by cases y₂ <;> simp [LineKind.toFinset, optLine])
        (by cases y₂ <;> simp [LineKind.toFinset, optLine]) (by decide) (by decide)
    · exact hne rfl
  · -- Color 3
    have h3 : ∀ k : LineKind, k.color L = 3 →
        k = .s645 ∨ k = .e03 ∨ (∃ y, k = .e12 y) := by
      intro k hk
      cases k with
      | s645 => exact Or.inl rfl
      | e03 => exact Or.inr (Or.inl rfl)
      | e12 y => exact Or.inr (Or.inr ⟨y, rfl⟩)
      | e34 y => rcases color_e34_eq L y with h | h <;> rw [h] at hk <;> exact absurd hk (by decide)
      | e14 y => rcases color_e14_eq L y with h | h <;> rw [h] at hk <;> exact absurd hk (by decide)
      | bip y u =>
        rcases color_bip_val L y u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · rw [h] at hk; exact absurd hk (by decide)
        · rw [h] at hk; exact absurd hk (by decide)
        · have hv := congrArg Fin.val hk; dsimp at hv; omega
      | _ => dsimp [LineKind.color] at hk; exact absurd hk (by decide)
    rcases h3 _ hcA with hka | hka | ⟨y₁, hka⟩ <;>
    rcases h3 _ hcB with hkb | hkb | ⟨y₂, hkb⟩
    all_goals rw [hka] at hzA hA hne; rw [hkb] at hzB hB hne
    · exact hne rfl
    · revert hzA hzB; fin_cases z <;> decide
    · rcases optLine_mem_eq hzB with rfl | rfl | ⟨y₀, _, rfl⟩
      · revert hzA; decide
      · revert hzA; decide
      · have : (liftY y₀).val < 7 := by
          simp only [LineKind.toFinset, S645, mem_insert, mem_singleton] at hzA
          rcases hzA with h | h | h <;> (rw [h]; decide)
        dsimp [liftY] at this; omega
    · revert hzA hzB; fin_cases z <;> decide
    · exact hne rfl
    · rcases optLine_mem_eq hzB with rfl | rfl | ⟨y₀, _, rfl⟩
      · revert hzA; decide
      · revert hzA; decide
      · have : (liftY y₀).val < 7 := by
          simp only [LineKind.toFinset, mem_insert, mem_singleton] at hzA
          rcases hzA with h | h <;> (rw [h]; decide)
        dsimp [liftY] at this; omega
    · rcases optLine_mem_eq hzA with rfl | rfl | ⟨y₀, _, rfl⟩
      · revert hzB; decide
      · revert hzB; decide
      · have : (liftY y₀).val < 7 := by
          simp only [LineKind.toFinset, S645, mem_insert, mem_singleton] at hzB
          rcases hzB with h | h | h <;> (rw [h]; decide)
        dsimp [liftY] at this; omega
    · rcases optLine_mem_eq hzA with rfl | rfl | ⟨y₀, _, rfl⟩
      · revert hzB; decide
      · revert hzB; decide
      · have : (liftY y₀).val < 7 := by
          simp only [LineKind.toFinset, mem_insert, mem_singleton] at hzB
          rcases hzB with h | h <;> (rw [h]; decide)
        dsimp [liftY] at this; omega
    · exact not_both_of_two_mem hN hA hB hne (p := 1) (q := 2) (by decide)
        (by cases y₁ <;> simp [LineKind.toFinset, optLine])
        (by cases y₁ <;> simp [LineKind.toFinset, optLine])
        (by cases y₂ <;> simp [LineKind.toFinset, optLine])
        (by cases y₂ <;> simp [LineKind.toFinset, optLine])
  · -- Color 4
    have h4 : ∀ k : LineKind, k.color L = 4 →
        k = .t134 ∨ k = .y13 ∨
        (∃ y u, k = .bip y u ∧ (y.val + u.val) % 6 = 0 ∧
          ¬ (T134 ∈ L ∧ y = 3 ∧ u = 3) ∧ ¬ (T134 ∈ L ∧ y = 2 ∧ u = 4)) := by
      intro k hk
      cases k with
      | t134 => exact Or.inl rfl
      | y13 => exact Or.inr (Or.inl rfl)
      | e34 y => rcases color_e34_eq L y with h | h <;> rw [h] at hk <;> exact absurd hk (by decide)
      | e14 y => rcases color_e14_eq L y with h | h <;> rw [h] at hk <;> exact absurd hk (by decide)
      | bip y u =>
        rcases color_bip_val L y u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, hno1, hno2⟩
        · rw [h] at hk; exact absurd hk (by decide)
        · rw [h] at hk; exact absurd hk (by decide)
        · have hv := congrArg Fin.val hk; dsimp at hv
          exact Or.inr (Or.inr ⟨y, u, rfl, by omega, hno1, hno2⟩)
      | _ => dsimp [LineKind.color] at hk; exact absurd hk (by decide)
    have h4_bip_t134 : ∀ (y : Fin 5) (u : Fin 6), (y.val + u.val) % 6 = 0 →
        ¬ (T134 ∈ L ∧ y = 3 ∧ u = 3) → ¬ (T134 ∈ L ∧ y = 2 ∧ u = 4) →
        T134 ∈ L → z ∈ ({liftY y, liftU u} : Finset (Fin 12)) → z ∈ T134 → False := by
      intro y u hmod hno1 hno2 h134 hzb hzt
      simp only [mem_insert, mem_singleton] at hzb
      rcases hzb with rfl | rfl
      · have : (liftY y).val < 6 := by
          simp only [T134, mem_insert, mem_singleton] at hzt
          rcases hzt with h | h | h <;> (rw [h]; decide)
        dsimp [liftY] at this; omega
      · simp only [T134, mem_insert, mem_singleton] at hzt
        rcases hzt with h | h | h
        · have hu1 : u.val = 1 := congrArg Fin.val h; omega
        · have hu3 : u.val = 3 := congrArg Fin.val h
          exact hno1 ⟨h134, Fin.ext (by omega), Fin.ext hu3⟩
        · have hu4 : u.val = 4 := congrArg Fin.val h
          exact hno2 ⟨h134, Fin.ext (by omega), Fin.ext hu4⟩
    have h4_bip_y13 : ∀ (y : Fin 5) (u : Fin 6), (y.val + u.val) % 6 = 0 →
        ({liftY y, liftU u} : Finset (Fin 12)) ∈ L → ({10, 1, 3} : Finset (Fin 12)) ∈ L →
        ({liftY y, liftU u} : Finset (Fin 12)) ≠ {10, 1, 3} →
        z ∈ ({liftY y, liftU u} : Finset (Fin 12)) → z ∈ ({10, 1, 3} : Finset (Fin 12)) → False := by
      intro y u hmod hbL hyL hne' hzb hzy
      simp only [mem_insert, mem_singleton] at hzb hzy
      rcases hzb with rfl | rfl
      · rcases hzy with h | h | h
        · have hy3 : y.val = 3 := by have := congrArg Fin.val h; dsimp [liftY] at this; omega
          have hu3 : u.val = 3 := by omega
          have h10 : (10 : Fin 12) = liftY y := Fin.ext (by dsimp [liftY]; omega)
          have h3 : (3 : Fin 12) = liftU u := Fin.ext (by dsimp [liftU]; omega)
          exact not_both_of_two_mem hN hbL hyL hne' (p := 10) (q := 3) (by decide)
            (by rw [h10]; simp) (by rw [h3]; simp)
            (by decide) (by decide)
        · have := congrArg Fin.val h; dsimp [liftY] at this; omega
        · have := congrArg Fin.val h; dsimp [liftY] at this; omega
      · rcases hzy with h | h | h
        · have := congrArg Fin.val h; dsimp [liftU] at this; omega
        · have hu1 : u.val = 1 := congrArg Fin.val h; omega
        · have hu3 : u.val = 3 := congrArg Fin.val h
          have hy3 : y.val = 3 := by omega
          have h10 : (10 : Fin 12) = liftY y := Fin.ext (by dsimp [liftY]; omega)
          have h3 : (3 : Fin 12) = liftU u := Fin.ext (by dsimp [liftU]; omega)
          exact not_both_of_two_mem hN hbL hyL hne' (p := 10) (q := 3) (by decide)
            (by rw [h10]; simp) (by rw [h3]; simp)
            (by decide) (by decide)
    rcases h4 _ hcA with hka | hka | ⟨y₁, u₁, hka, hm₁, hn₁, hn₁'⟩ <;>
    rcases h4 _ hcB with hkb | hkb | ⟨y₂, u₂, hkb, hm₂, hn₂, hn₂'⟩
    all_goals rw [hka] at hzA hA hne; rw [hkb] at hzB hB hne
    · exact hne rfl
    · exact not_both_of_two_mem hN hA hB hne (p := 1) (q := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact h4_bip_t134 y₂ u₂ hm₂ hn₂ hn₂' hA hzB hzA
    · exact not_both_of_two_mem hN hA hB hne (p := 1) (q := 3) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact hne rfl
    · exact h4_bip_y13 y₂ u₂ hm₂ hB hA hne.symm hzB hzA
    · exact h4_bip_t134 y₁ u₁ hm₁ hn₁ hn₁' hB hzA hzB
    · exact h4_bip_y13 y₁ u₁ hm₁ hA hB hne hzA hzB
    · exact bip_same_mod_disj (by omega) hne hzA hzB
  · -- Color 5
    obtain ⟨y₁, u₁, hka, hm₁⟩ := color_only_bip (Or.inl rfl) (congrArg Fin.val hcA)
    obtain ⟨y₂, u₂, hkb, hm₂⟩ := color_only_bip (Or.inl rfl) (congrArg Fin.val hcB)
    rw [hka] at hzA hne; rw [hkb] at hzB hne
    exact bip_same_mod_disj (by omega) hne hzA hzB
  · -- Color 6
    have h6c : ∀ k : LineKind, k.color L = 6 →
        k = .y03 ∨ (∃ y u, k = .bip y u ∧ (y.val + u.val) % 6 = 2) := by
      intro k hk
      cases k with
      | y03 => exact Or.inl rfl
      | e34 y => rcases color_e34_eq L y with h | h <;> rw [h] at hk <;> exact absurd hk (by decide)
      | e14 y => rcases color_e14_eq L y with h | h <;> rw [h] at hk <;> exact absurd hk (by decide)
      | bip y u =>
        rcases color_bip_val L y u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · rw [h] at hk; exact absurd hk (by decide)
        · rw [h] at hk; exact absurd hk (by decide)
        · have hv := congrArg Fin.val hk; dsimp at hv
          exact Or.inr ⟨y, u, rfl, by omega⟩
      | _ => dsimp [LineKind.color] at hk; exact absurd hk (by decide)
    have h6_bip_y03 : ∀ (y : Fin 5) (u : Fin 6), (y.val + u.val) % 6 = 2 →
        ({liftY y, liftU u} : Finset (Fin 12)) ∈ L → ({9, 0, 3} : Finset (Fin 12)) ∈ L →
        ({liftY y, liftU u} : Finset (Fin 12)) ≠ {9, 0, 3} →
        z ∈ ({liftY y, liftU u} : Finset (Fin 12)) → z ∈ ({9, 0, 3} : Finset (Fin 12)) → False := by
      intro y u hmod hbL hyL hne' hzb hzy
      simp only [mem_insert, mem_singleton] at hzb hzy
      rcases hzb with rfl | rfl
      · rcases hzy with h | h | h
        · have hy2 : y.val = 2 := by have := congrArg Fin.val h; dsimp [liftY] at this; omega
          have hu0 : u.val = 0 := by omega
          have h9 : (9 : Fin 12) = liftY y := Fin.ext (by dsimp [liftY]; omega)
          have h0 : (0 : Fin 12) = liftU u := Fin.ext (by dsimp [liftU]; omega)
          exact not_both_of_two_mem hN hbL hyL hne' (p := 9) (q := 0) (by decide)
            (by rw [h9]; simp) (by rw [h0]; simp)
            (by decide) (by decide)
        · have := congrArg Fin.val h; dsimp [liftY] at this; omega
        · have := congrArg Fin.val h; dsimp [liftY] at this; omega
      · rcases hzy with h | h | h
        · have := congrArg Fin.val h; dsimp [liftU] at this; omega
        · have hu0 : u.val = 0 := congrArg Fin.val h
          have hy2 : y.val = 2 := by omega
          have h9 : (9 : Fin 12) = liftY y := Fin.ext (by dsimp [liftY]; omega)
          have h0 : (0 : Fin 12) = liftU u := Fin.ext (by dsimp [liftU]; omega)
          exact not_both_of_two_mem hN hbL hyL hne' (p := 9) (q := 0) (by decide)
            (by rw [h9]; simp) (by rw [h0]; simp)
            (by decide) (by decide)
        · have hu3 : u.val = 3 := congrArg Fin.val h; omega
    rcases h6c _ hcA with hka | ⟨y₁, u₁, hka, hm₁⟩ <;>
    rcases h6c _ hcB with hkb | ⟨y₂, u₂, hkb, hm₂⟩
    all_goals rw [hka] at hzA hA hne; rw [hkb] at hzB hB hne
    · exact hne rfl
    · exact h6_bip_y03 y₂ u₂ hm₂ hB hA hne.symm hzB hzA
    · exact h6_bip_y03 y₁ u₁ hm₁ hA hB hne hzA hzB
    · exact bip_same_mod_disj (by omega) hne hzA hzB
  · -- Color 7
    obtain ⟨y₁, u₁, hka, hm₁⟩ := color_only_bip (Or.inr (Or.inl rfl)) (congrArg Fin.val hcA)
    obtain ⟨y₂, u₂, hkb, hm₂⟩ := color_only_bip (Or.inr (Or.inl rfl)) (congrArg Fin.val hcB)
    rw [hka] at hzA hne; rw [hkb] at hzB hne
    exact bip_same_mod_disj (by omega) hne hzA hzB
  · -- Color 8
    obtain ⟨y₁, u₁, hka, hm₁⟩ := color_only_bip (Or.inr (Or.inr (Or.inl rfl))) (congrArg Fin.val hcA)
    obtain ⟨y₂, u₂, hkb, hm₂⟩ := color_only_bip (Or.inr (Or.inr (Or.inl rfl))) (congrArg Fin.val hcB)
    rw [hka] at hzA hne; rw [hkb] at hzB hne
    exact bip_same_mod_disj (by omega) hne hzA hzB
  · -- Color 9
    obtain ⟨y₁, u₁, hka, hm₁⟩ := color_only_bip (Or.inr (Or.inr (Or.inr rfl))) (congrArg Fin.val hcA)
    obtain ⟨y₂, u₂, hkb, hm₂⟩ := color_only_bip (Or.inr (Or.inr (Or.inr rfl))) (congrArg Fin.val hcB)
    rw [hka] at hzA hne; rw [hkb] at hzB hne
    exact bip_same_mod_disj (by omega) hne hzA hzB
  · -- Color 10
    have h10 : ∀ k : LineKind, k.color L = 10 →
        k = .t125 ∨ (∃ y, k = .e15 y) ∨
        (∃ y : Fin 5, k = .e34 (some y) ∧ ({liftY y, 2, 5} : Finset (Fin 12)) ∈ L) := by
      intro k hk
      cases k with
      | t125 => exact Or.inl rfl
      | e15 y => exact Or.inr (Or.inl ⟨y, rfl⟩)
      | e34 y =>
        cases y with
        | none => dsimp [LineKind.color] at hk; exact absurd hk (by decide)
        | some y₀ =>
          dsimp [LineKind.color] at hk
          split_ifs at hk with hm
          · exact Or.inr (Or.inr ⟨y₀, rfl, hm⟩)
          · exact absurd hk (by decide)
      | e14 y => rcases color_e14_eq L y with h | h <;> rw [h] at hk <;> exact absurd hk (by decide)
      | bip y u =>
        rcases color_bip_val L y u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · rw [h] at hk; exact absurd hk (by decide)
        · rw [h] at hk; exact absurd hk (by decide)
        · have hv := congrArg Fin.val hk; dsimp at hv; omega
      | _ => dsimp [LineKind.color] at hk; exact absurd hk (by decide)
    rcases h10 _ hcA with hka | ⟨y₁, hka⟩ | ⟨y₁, hka, hm₁⟩ <;>
    rcases h10 _ hcB with hkb | ⟨y₂, hkb⟩ | ⟨y₂, hkb, hm₂⟩
    all_goals rw [hka] at hzA hA hne; rw [hkb] at hzB hB hne
    · exact hne rfl
    · exact not_both_of_two_mem hN hA hB hne (p := 1) (q := 5) (by decide) (by decide) (by decide)
        (by cases y₂ <;> simp [LineKind.toFinset, optLine])
        (by cases y₂ <;> simp [LineKind.toFinset, optLine])
    · have hne2 : ({liftY y₂, 2, 5} : Finset (Fin 12)) ≠ T125 := by
        intro h
        have : liftY y₂ ∈ T125 := h ▸ mem_insert_self _ _
        have : (liftY y₂).val < 6 := by
          simp only [T125, mem_insert, mem_singleton] at this
          rcases this with h' | h' | h' <;> (rw [h']; decide)
        dsimp [liftY] at this; omega
      exact not_both_of_two_mem hN hm₂ hA hne2 (p := 2) (q := 5) (by decide) (by simp) (by simp) (by decide) (by decide)
    · exact not_both_of_two_mem hN hA hB hne (p := 1) (q := 5) (by decide)
        (by cases y₁ <;> simp [LineKind.toFinset, optLine])
        (by cases y₁ <;> simp [LineKind.toFinset, optLine]) (by decide) (by decide)
    · exact not_both_of_two_mem hN hA hB hne (p := 1) (q := 5) (by decide)
        (by cases y₁ <;> simp [LineKind.toFinset, optLine])
        (by cases y₁ <;> simp [LineKind.toFinset, optLine])
        (by cases y₂ <;> simp [LineKind.toFinset, optLine])
        (by cases y₂ <;> simp [LineKind.toFinset, optLine])
    · rcases optLine_mem_eq hzA with rfl | rfl | ⟨y₀, rfl, rfl⟩ <;>
      rcases optLine_mem_eq hzB with h | h | ⟨y₀', hy', h⟩
      all_goals first
        | exact absurd h (by decide)
        | (have := congrArg Fin.val h; dsimp [liftY] at this; omega)
        | (obtain rfl := Option.some.inj hy'
           have hy := liftY_injective h; subst hy
           have hne2 : ({liftY y₀, 1, 5} : Finset (Fin 12)) ≠ {liftY y₀, 2, 5} := by
             intro heq
             have : (1 : Fin 12) ∈ ({liftY y₀, 2, 5} : Finset (Fin 12)) := heq ▸ by simp
             simp only [mem_insert, mem_singleton] at this
             rcases this with h' | h' | h'
             · have := congrArg Fin.val h'; dsimp [liftY] at this; omega
             · exact absurd h' (by decide)
             · exact absurd h' (by decide)
           have hne_y5 : liftY y₀ ≠ (5 : Fin 12) := fun h' => by
             have := congrArg Fin.val h'; dsimp [liftY] at this; omega
           exact not_both_of_two_mem hN hA hm₂ hne2 (p := liftY y₀) (q := 5) hne_y5
             (by simp [LineKind.toFinset, optLine]) (by simp [LineKind.toFinset, optLine])
             (by simp) (by simp))
    · have hne2 : ({liftY y₁, 2, 5} : Finset (Fin 12)) ≠ T125 := by
        intro h
        have : liftY y₁ ∈ T125 := h ▸ mem_insert_self _ _
        have : (liftY y₁).val < 6 := by
          simp only [T125, mem_insert, mem_singleton] at this
          rcases this with h' | h' | h' <;> (rw [h']; decide)
        dsimp [liftY] at this; omega
      exact not_both_of_two_mem hN hm₁ hB hne2 (p := 2) (q := 5) (by decide) (by simp) (by simp) (by decide) (by decide)
    · rcases optLine_mem_eq hzA with rfl | rfl | ⟨y₀, hy', rfl⟩ <;>
      rcases optLine_mem_eq hzB with h | h | ⟨y₀', rfl, h⟩
      all_goals first
        | exact absurd h (by decide)
        | (have := congrArg Fin.val h; dsimp [liftY] at this; omega)
        | (obtain rfl := Option.some.inj hy'
           have hy := liftY_injective h; subst hy
           have hne2 : ({liftY y₁, 1, 5} : Finset (Fin 12)) ≠ {liftY y₁, 2, 5} := by
             intro heq
             have : (1 : Fin 12) ∈ ({liftY y₁, 2, 5} : Finset (Fin 12)) := heq ▸ by simp
             simp only [mem_insert, mem_singleton] at this
             rcases this with h' | h' | h'
             · have := congrArg Fin.val h'; dsimp [liftY] at this; omega
             · exact absurd h' (by decide)
             · exact absurd h' (by decide)
           have hne_y5 : liftY y₁ ≠ (5 : Fin 12) := fun h' => by
             have := congrArg Fin.val h'; dsimp [liftY] at this; omega
           exact not_both_of_two_mem hN hB hm₁ hne2 (p := liftY y₁) (q := 5) hne_y5
             (by simp [LineKind.toFinset, optLine]) (by simp [LineKind.toFinset, optLine])
             (by simp) (by simp))
    · exact not_both_of_two_mem hN hA hB hne (p := 3) (q := 4) (by decide)
        (by simp [LineKind.toFinset, optLine]) (by simp [LineKind.toFinset, optLine])
        (by simp [LineKind.toFinset, optLine]) (by simp [LineKind.toFinset, optLine])
  · -- Color 11
    have h11 : ∀ k : LineKind, k.color L = 11 →
        k = .t035 ∨ (∃ y, k = .e35 y) ∨
        (∃ y : Fin 5, k = .e14 (some y) ∧ ({liftY y, 0, 5} : Finset (Fin 12)) ∈ L) := by
      intro k hk
      cases k with
      | t035 => exact Or.inl rfl
      | e35 y => exact Or.inr (Or.inl ⟨y, rfl⟩)
      | e14 y =>
        cases y with
        | none => dsimp [LineKind.color] at hk; exact absurd hk (by decide)
        | some y₀ =>
          dsimp [LineKind.color] at hk
          split_ifs at hk with hm
          · exact Or.inr (Or.inr ⟨y₀, rfl, hm⟩)
          · exact absurd hk (by decide)
      | e34 y => rcases color_e34_eq L y with h | h <;> rw [h] at hk <;> exact absurd hk (by decide)
      | bip y u =>
        rcases color_bip_val L y u with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · rw [h] at hk; exact absurd hk (by decide)
        · rw [h] at hk; exact absurd hk (by decide)
        · have hv := congrArg Fin.val hk; dsimp at hv; omega
      | _ => dsimp [LineKind.color] at hk; exact absurd hk (by decide)
    rcases h11 _ hcA with hka | ⟨y₁, hka⟩ | ⟨y₁, hka, hm₁⟩ <;>
    rcases h11 _ hcB with hkb | ⟨y₂, hkb⟩ | ⟨y₂, hkb, hm₂⟩
    all_goals rw [hka] at hzA hA hne; rw [hkb] at hzB hB hne
    · exact hne rfl
    · exact not_both_of_two_mem hN hA hB hne (p := 3) (q := 5) (by decide) (by decide) (by decide)
        (by cases y₂ <;> simp [LineKind.toFinset, optLine])
        (by cases y₂ <;> simp [LineKind.toFinset, optLine])
    · have hne2 : ({liftY y₂, 0, 5} : Finset (Fin 12)) ≠ T035 := by
        intro h
        have : liftY y₂ ∈ T035 := h ▸ mem_insert_self _ _
        have : (liftY y₂).val < 6 := by
          simp only [T035, mem_insert, mem_singleton] at this
          rcases this with h' | h' | h' <;> (rw [h']; decide)
        dsimp [liftY] at this; omega
      exact not_both_of_two_mem hN hm₂ hA hne2 (p := 0) (q := 5) (by decide) (by simp) (by simp) (by decide) (by decide)
    · exact not_both_of_two_mem hN hA hB hne (p := 3) (q := 5) (by decide)
        (by cases y₁ <;> simp [LineKind.toFinset, optLine])
        (by cases y₁ <;> simp [LineKind.toFinset, optLine]) (by decide) (by decide)
    · exact not_both_of_two_mem hN hA hB hne (p := 3) (q := 5) (by decide)
        (by cases y₁ <;> simp [LineKind.toFinset, optLine])
        (by cases y₁ <;> simp [LineKind.toFinset, optLine])
        (by cases y₂ <;> simp [LineKind.toFinset, optLine])
        (by cases y₂ <;> simp [LineKind.toFinset, optLine])
    · rcases optLine_mem_eq hzA with rfl | rfl | ⟨y₀, rfl, rfl⟩ <;>
      rcases optLine_mem_eq hzB with h | h | ⟨y₀', hy', h⟩
      all_goals first
        | exact absurd h (by decide)
        | (have := congrArg Fin.val h; dsimp [liftY] at this; omega)
        | (obtain rfl := Option.some.inj hy'
           have hy := liftY_injective h; subst hy
           have hne2 : ({liftY y₀, 3, 5} : Finset (Fin 12)) ≠ {liftY y₀, 0, 5} := by
             intro heq
             have : (3 : Fin 12) ∈ ({liftY y₀, 0, 5} : Finset (Fin 12)) := heq ▸ by simp
             simp only [mem_insert, mem_singleton] at this
             rcases this with h' | h' | h'
             · have := congrArg Fin.val h'; dsimp [liftY] at this; omega
             · exact absurd h' (by decide)
             · exact absurd h' (by decide)
           have hne_y5 : liftY y₀ ≠ (5 : Fin 12) := fun h' => by
             have := congrArg Fin.val h'; dsimp [liftY] at this; omega
           exact not_both_of_two_mem hN hA hm₂ hne2 (p := liftY y₀) (q := 5) hne_y5
             (by simp [LineKind.toFinset, optLine]) (by simp [LineKind.toFinset, optLine])
             (by simp) (by simp))
    · have hne2 : ({liftY y₁, 0, 5} : Finset (Fin 12)) ≠ T035 := by
        intro h
        have : liftY y₁ ∈ T035 := h ▸ mem_insert_self _ _
        have : (liftY y₁).val < 6 := by
          simp only [T035, mem_insert, mem_singleton] at this
          rcases this with h' | h' | h' <;> (rw [h']; decide)
        dsimp [liftY] at this; omega
      exact not_both_of_two_mem hN hm₁ hB hne2 (p := 0) (q := 5) (by decide) (by simp) (by simp) (by decide) (by decide)
    · rcases optLine_mem_eq hzA with rfl | rfl | ⟨y₀, hy', rfl⟩ <;>
      rcases optLine_mem_eq hzB with h | h | ⟨y₀', rfl, h⟩
      all_goals first
        | exact absurd h (by decide)
        | (have := congrArg Fin.val h; dsimp [liftY] at this; omega)
        | (obtain rfl := Option.some.inj hy'
           have hy := liftY_injective h; subst hy
           have hne2 : ({liftY y₁, 3, 5} : Finset (Fin 12)) ≠ {liftY y₁, 0, 5} := by
             intro heq
             have : (3 : Fin 12) ∈ ({liftY y₁, 0, 5} : Finset (Fin 12)) := heq ▸ by simp
             simp only [mem_insert, mem_singleton] at this
             rcases this with h' | h' | h'
             · have := congrArg Fin.val h'; dsimp [liftY] at this; omega
             · exact absurd h' (by decide)
             · exact absurd h' (by decide)
           have hne_y5 : liftY y₁ ≠ (5 : Fin 12) := fun h' => by
             have := congrArg Fin.val h'; dsimp [liftY] at this; omega
           exact not_both_of_two_mem hN hB hm₁ hne2 (p := liftY y₁) (q := 5) hne_y5
             (by simp [LineKind.toFinset, optLine]) (by simp [LineKind.toFinset, optLine])
             (by simp) (by simp))
    · exact not_both_of_two_mem hN hA hB hne (p := 1) (q := 4) (by decide)
        (by simp [LineKind.toFinset, optLine]) (by simp [LineKind.toFinset, optLine])
        (by simp [LineKind.toFinset, optLine]) (by simp [LineKind.toFinset, optLine])

private def relabel (e : Fin 12 ≃ Fin 12) (L : Finset (Finset (Fin 12))) :
    Finset (Finset (Fin 12)) :=
  L.image (Finset.map e.toEmbedding)

private lemma color_of_relabel (e : Fin 12 ≃ Fin 12) (L : Finset (Finset (Fin 12)))
    (hcol : ∃ col : relabel e L → Fin 12,
      ∀ A B : relabel e L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B) :
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B := by
  obtain ⟨col, hproper⟩ := hcol
  refine ⟨fun A => col ⟨A.val.map e.toEmbedding, mem_image_of_mem _ A.property⟩, ?_⟩
  intro A B hne hmeet
  apply hproper
  · intro h
    have hval := congrArg Subtype.val h
    exact hne (Subtype.ext (Finset.map_injective _ hval))
  · rw [← Finset.map_inter]
    exact hmeet.map

private lemma map_swap_ge7 (y₁ y₂ : Fin 5) {S : Finset (Fin 12)}
    (hS : ∀ z ∈ S, z.val < 7) :
    S.map (Equiv.swap (liftY y₁) (liftY y₂)).toEmbedding = S := by
  ext z
  simp only [mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hwlt := hS w hw
    have h1 : w ≠ liftY y₁ := fun h => by have := congrArg Fin.val h; dsimp [liftY] at this; omega
    have h2 : w ≠ liftY y₂ := fun h => by have := congrArg Fin.val h; dsimp [liftY] at this; omega
    rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · intro hz
    have hzlt := hS z hz
    have h1 : z ≠ liftY y₁ := fun h => by have := congrArg Fin.val h; dsimp [liftY] at this; omega
    have h2 : z ≠ liftY y₂ := fun h => by have := congrArg Fin.val h; dsimp [liftY] at this; omega
    exact ⟨z, hz, Equiv.swap_apply_of_ne_of_ne h1 h2⟩

private lemma map_swap_B0 (y₁ y₂ : Fin 5) :
    B0.map (Equiv.swap (liftY y₁) (liftY y₂)).toEmbedding = B0 := by
  ext z
  simp only [mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩
    by_cases h1 : w = liftY y₁
    · subst h1; rw [Equiv.swap_apply_left]; fin_cases y₂ <;> decide
    · by_cases h2 : w = liftY y₂
      · subst h2; rw [Equiv.swap_apply_right]; fin_cases y₁ <;> decide
      · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · intro hz
    refine ⟨Equiv.swap (liftY y₁) (liftY y₂) z, ?_, Equiv.swap_apply_self _ _ _⟩
    by_cases h1 : z = liftY y₁
    · subst h1; rw [Equiv.swap_apply_left]; fin_cases y₂ <;> decide
    · by_cases h2 : z = liftY y₂
      · subst h2; rw [Equiv.swap_apply_right]; fin_cases y₁ <;> decide
      · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma map_swap_inv (y₁ y₂ : Fin 5) (A : Finset (Fin 12)) :
    (A.map (Equiv.swap (liftY y₁) (liftY y₂)).toEmbedding).map
      (Equiv.swap (liftY y₁) (liftY y₂)).toEmbedding = A := by
  ext z
  simp only [mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    simpa using hw
  · intro hz
    exact ⟨Equiv.swap (liftY y₁) (liftY y₂) z, ⟨z, hz, rfl⟩, Equiv.swap_apply_self _ _ _⟩

private lemma map_swap_triple (y₁ y₂ y : Fin 5) (a b : Fin 12) (ha : a.val < 7) (hb : b.val < 7) :
    ({liftY y, a, b} : Finset (Fin 12)).map (Equiv.swap (liftY y₁) (liftY y₂)).toEmbedding =
    {Equiv.swap (liftY y₁) (liftY y₂) (liftY y), a, b} := by
  have ha1 : a ≠ liftY y₁ := fun h => by have := congrArg Fin.val h; dsimp [liftY] at this; omega
  have ha2 : a ≠ liftY y₂ := fun h => by have := congrArg Fin.val h; dsimp [liftY] at this; omega
  have hb1 : b ≠ liftY y₁ := fun h => by have := congrArg Fin.val h; dsimp [liftY] at this; omega
  have hb2 : b ≠ liftY y₂ := fun h => by have := congrArg Fin.val h; dsimp [liftY] at this; omega
  simp [Equiv.swap_apply_of_ne_of_ne ha1 ha2, Equiv.swap_apply_of_ne_of_ne hb1 hb2]

private lemma unique_y_of_linear' {L : Finset (Finset (Fin 12))}
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    {a b : Fin 12} (hab : a ≠ b) (ha : a.val < 7) (hb : b.val < 7) {y₁ y₂ : Fin 5}
    (h1 : ({liftY y₁, a, b} : Finset (Fin 12)) ∈ L)
    (h2 : ({liftY y₂, a, b} : Finset (Fin 12)) ∈ L) : y₁ = y₂ := by
  by_contra hne
  have hne' : ({liftY y₁, a, b} : Finset (Fin 12)) ≠ {liftY y₂, a, b} := by
    intro heq
    have hmem : liftY y₁ ∈ ({liftY y₂, a, b} : Finset (Fin 12)) := heq ▸ mem_insert_self _ _
    simp only [mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact hne (liftY_injective h)
    · have := congrArg Fin.val h; dsimp [liftY] at this; omega
    · have := congrArg Fin.val h; dsimp [liftY] at this; omega
  have hsub : ({a, b} : Finset (Fin 12)) ⊆ {liftY y₁, a, b} ∩ {liftY y₂, a, b} := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp
  have hcard : 2 ≤ (({liftY y₁, a, b} : Finset (Fin 12)) ∩ {liftY y₂, a, b}).card := by
    calc 2 = ({a, b} : Finset (Fin 12)).card := (card_pair hab).symm
      _ ≤ _ := card_le_card hsub
  have hle := hlin _ h1 _ h2 hne'
  omega

private structure IsBaseNorm (L : Finset (Finset (Fin 12))) : Prop where
  mem_B0 : B0 ∈ L
  mem_601 : S601 ∈ L
  mem_623 : S623 ∈ L
  mem_645 : S645 ∈ L
  mem_024 : T024 ∈ L
  card_le : ∀ a ∈ L, a ≠ B0 → a.card ≤ 3
  card_ge : ∀ a ∈ L, 2 ≤ a.card
  linear : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1

private lemma isBaseNorm_swap {L : Finset (Finset (Fin 12))} (hB : IsBaseNorm L)
    (y₁ y₂ : Fin 5) :
    IsBaseNorm (relabel (Equiv.swap (liftY y₁) (liftY y₂)) L) := by
  let e := Equiv.swap (liftY y₁) (liftY y₂)
  have hB0 : B0.map e.toEmbedding = B0 := map_swap_B0 y₁ y₂
  have h601 : S601.map e.toEmbedding = S601 :=
    map_swap_ge7 y₁ y₂ (by intro z hz; fin_cases z <;> simp [S601] at hz ⊢)
  have h623 : S623.map e.toEmbedding = S623 :=
    map_swap_ge7 y₁ y₂ (by intro z hz; fin_cases z <;> simp [S623] at hz ⊢)
  have h645 : S645.map e.toEmbedding = S645 :=
    map_swap_ge7 y₁ y₂ (by intro z hz; fin_cases z <;> simp [S645] at hz ⊢)
  have h024 : T024.map e.toEmbedding = T024 :=
    map_swap_ge7 y₁ y₂ (by intro z hz; fin_cases z <;> simp [T024] at hz ⊢)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hB0 ▸ mem_image_of_mem _ hB.mem_B0
  · exact h601 ▸ mem_image_of_mem _ hB.mem_601
  · exact h623 ▸ mem_image_of_mem _ hB.mem_623
  · exact h645 ▸ mem_image_of_mem _ hB.mem_645
  · exact h024 ▸ mem_image_of_mem _ hB.mem_024
  · intro a ha hne
    obtain ⟨a₀, ha₀, rfl⟩ := mem_image.mp ha
    rw [card_map]
    exact hB.card_le a₀ ha₀ (fun h => hne (by rw [h, hB0]))
  · intro a ha
    obtain ⟨a₀, ha₀, rfl⟩ := mem_image.mp ha
    rw [card_map]
    exact hB.card_ge a₀ ha₀
  · intro a ha c hc hne
    obtain ⟨a₀, ha₀, rfl⟩ := mem_image.mp ha
    obtain ⟨c₀, hc₀, rfl⟩ := mem_image.mp hc
    rw [← Finset.map_inter, card_map]
    exact hB.linear a₀ ha₀ c₀ hc₀ (fun h => hne (by rw [h]))

private lemma mem_relabel_swap_triple {L : Finset (Finset (Fin 12))}
    (y₁ y₂ y : Fin 5) {a b : Fin 12} (ha : a.val < 7) (hb : b.val < 7) :
    ({liftY y, a, b} : Finset (Fin 12)) ∈ relabel (Equiv.swap (liftY y₁) (liftY y₂)) L ↔
    ({Equiv.swap (liftY y₁) (liftY y₂) (liftY y), a, b} : Finset (Fin 12)) ∈ L := by
  let e := Equiv.swap (liftY y₁) (liftY y₂)
  constructor
  · intro h
    obtain ⟨A, hAL, hAe⟩ := mem_image.mp h
    have hinv : A = ({liftY y, a, b} : Finset (Fin 12)).map e.toEmbedding := by
      have := congrArg (Finset.map e.toEmbedding) hAe
      rwa [map_swap_inv] at this
    rw [map_swap_triple y₁ y₂ y a b ha hb] at hinv
    rwa [← hinv]
  · intro h
    refine mem_image.mpr ⟨_, h, ?_⟩
    have ha1 : a ≠ liftY y₁ := fun h => by have := congrArg Fin.val h; dsimp [liftY] at this; omega
    have ha2 : a ≠ liftY y₂ := fun h => by have := congrArg Fin.val h; dsimp [liftY] at this; omega
    have hb1 : b ≠ liftY y₁ := fun h => by have := congrArg Fin.val h; dsimp [liftY] at this; omega
    have hb2 : b ≠ liftY y₂ := fun h => by have := congrArg Fin.val h; dsimp [liftY] at this; omega
    simp [Equiv.swap_apply_of_ne_of_ne ha1 ha2, Equiv.swap_apply_of_ne_of_ne hb1 hb2]

private lemma mem_relabel_swap_T134 {L : Finset (Finset (Fin 12))} (y₁ y₂ : Fin 5) :
    T134 ∈ relabel (Equiv.swap (liftY y₁) (liftY y₂)) L ↔ T134 ∈ L := by
  let e := Equiv.swap (liftY y₁) (liftY y₂)
  have h134 : T134.map e.toEmbedding = T134 :=
    map_swap_ge7 y₁ y₂ (by intro z hz; fin_cases z <;> simp [T134] at hz ⊢)
  constructor
  · intro h
    obtain ⟨A, hAL, hAe⟩ := mem_image.mp h
    have hinv : A = T134 := by
      have := congrArg (Finset.map e.toEmbedding) hAe
      rwa [map_swap_inv, h134] at this
    rwa [← hinv]
  · intro h
    exact h134 ▸ mem_image_of_mem _ h

private lemma color_of_isBaseNorm {L : Finset (Finset (Fin 12))} (hB : IsBaseNorm L) :
    ∃ col : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B := by
  classical
  suffices hstep1 : ∀ L₁ : Finset (Finset (Fin 12)), IsBaseNorm L₁ →
      (∀ y : Fin 5, ({liftY y, 0, 3} : Finset (Fin 12)) ∈ L₁ → y = 2) →
      ∃ col : L₁ → Fin 12, ∀ A B : L₁, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B by
    by_cases h03 : ∃ y : Fin 5, ({liftY y, 0, 3} : Finset (Fin 12)) ∈ L
    · obtain ⟨y₀, hy₀⟩ := h03
      apply color_of_relabel (Equiv.swap (liftY y₀) (liftY 2)) L
      apply hstep1 _ (isBaseNorm_swap hB y₀ 2)
      intro y hy
      have h9 : ({liftY 2, 0, 3} : Finset (Fin 12)) ∈
          relabel (Equiv.swap (liftY y₀) (liftY 2)) L := by
        rw [mem_relabel_swap_triple y₀ 2 2 (by decide) (by decide), Equiv.swap_apply_right]
        exact hy₀
      exact unique_y_of_linear' (isBaseNorm_swap hB y₀ 2).linear (by decide) (by decide) (by decide) hy h9
    · push Not at h03
      exact hstep1 L hB (fun y hy => absurd hy (h03 y))
  intro L₁ hB₁ h03_1
  by_cases h134 : T134 ∈ L₁
  · suffices hstep2 : ∀ L₂ : Finset (Finset (Fin 12)), IsBaseNorm L₂ → T134 ∈ L₂ →
        (∀ y : Fin 5, ({liftY y, 0, 3} : Finset (Fin 12)) ∈ L₂ → y = 2) →
        ({10, 2, 5} : Finset (Fin 12)) ∉ L₂ →
        ∃ col : L₂ → Fin 12, ∀ A B : L₂, A ≠ B → (A.val ∩ B.val).Nonempty → col A ≠ col B by
      by_cases h10_25 : ({10, 2, 5} : Finset (Fin 12)) ∈ L₁
      · apply color_of_relabel (Equiv.swap (liftY 3) (liftY 0)) L₁
        apply hstep2 _ (isBaseNorm_swap hB₁ 3 0) ((mem_relabel_swap_T134 3 0).mpr h134)
        · intro y hy
          have hy' := (mem_relabel_swap_triple 3 0 y (by decide) (by decide)).mp hy
          by_cases hy3 : y = 3
          · subst hy3; rw [Equiv.swap_apply_left] at hy'; exact absurd (h03_1 0 hy') (by decide)
          · by_cases hy0 : y = 0
            · subst hy0; rw [Equiv.swap_apply_right] at hy'; exact absurd (h03_1 3 hy') (by decide)
            · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hy3 (liftY_injective h))
                (fun h => hy0 (liftY_injective h))] at hy'
              exact h03_1 y hy'
        · intro hmem
          have hmem' : ({liftY 0, 2, 5} : Finset (Fin 12)) ∈ L₁ := by
            have := (mem_relabel_swap_triple 3 0 3 (by decide) (by decide)).mp hmem
            simpa using this
          have h10' : ({liftY 3, 2, 5} : Finset (Fin 12)) ∈ L₁ := h10_25
          have := unique_y_of_linear' hB₁.linear (by decide) (by decide) (by decide) hmem' h10'
          exact absurd this (by decide)
      · exact hstep2 L₁ hB₁ h134 h03_1 h10_25
    intro L₂ hB₂ h134_2 h03_2 h10_25_2
    by_cases h9_05 : ({9, 0, 5} : Finset (Fin 12)) ∈ L₂
    · have hno03 : ∀ y : Fin 5, ({liftY y, 0, 3} : Finset (Fin 12)) ∉ L₂ := by
        intro y hy
        have hy2 := h03_2 y hy
        subst hy2
        have hne : ({liftY 2, 0, 3} : Finset (Fin 12)) ≠ {9, 0, 5} := by decide
        have hsub : ({9, 0} : Finset (Fin 12)) ⊆ {liftY 2, 0, 3} ∩ {9, 0, 5} := by decide
        have hcard : 2 ≤ (({liftY 2, 0, 3} : Finset (Fin 12)) ∩ {9, 0, 5}).card :=
          le_trans (by decide) (card_le_card hsub)
        have hle := hB₂.linear _ hy _ h9_05 hne
        omega
      apply color_of_relabel (Equiv.swap (liftY 2) (liftY 1)) L₂
      apply color_proper_of_norm
      have hB₃ := isBaseNorm_swap hB₂ 2 1
      refine ⟨hB₃.mem_B0, hB₃.mem_601, hB₃.mem_623, hB₃.mem_645, hB₃.mem_024,
              hB₃.card_le, hB₃.card_ge, hB₃.linear, ?_, ?_, ?_, ?_⟩
      · intro y hy
        have hy' := (mem_relabel_swap_triple 2 1 y (by decide) (by decide)).mp hy
        by_cases hy2 : y = 2
        · exact hy2
        · by_cases hy1 : y = 1
          · subst hy1; rw [Equiv.swap_apply_right] at hy'; exact absurd hy' (hno03 2)
          · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hy2 (liftY_injective h))
              (fun h => hy1 (liftY_injective h))] at hy'
            exact absurd hy' (hno03 y)
      · intro hnot; exact absurd ((mem_relabel_swap_T134 2 1).mpr h134_2) hnot
      · intro _ hmem
        have hmem' := (mem_relabel_swap_triple 2 1 3 (by decide) (by decide)).mp hmem
        rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at hmem'
        exact h10_25_2 hmem'
      · intro _ hmem
        have hmem' : ({liftY 1, 0, 5} : Finset (Fin 12)) ∈ L₂ := by
          have := (mem_relabel_swap_triple 2 1 2 (by decide) (by decide)).mp hmem
          simpa using this
        have h9' : ({liftY 2, 0, 5} : Finset (Fin 12)) ∈ L₂ := h9_05
        have := unique_y_of_linear' hB₂.linear (by decide) (by decide) (by decide) hmem' h9'
        exact absurd this (by decide)
    · apply color_proper_of_norm
      exact ⟨hB₂.mem_B0, hB₂.mem_601, hB₂.mem_623, hB₂.mem_645, hB₂.mem_024,
             hB₂.card_le, hB₂.card_ge, hB₂.linear, h03_2,
             fun hnot => absurd h134_2 hnot,
             fun _ => h10_25_2, fun _ => h9_05⟩
  · by_cases h13 : ∃ y : Fin 5, ({liftY y, 1, 3} : Finset (Fin 12)) ∈ L₁
    · obtain ⟨y₀, hy₀⟩ := h13
      have hy₀_ne2 : y₀ ≠ 2 ∨ ({liftY 2, 0, 3} : Finset (Fin 12)) ∉ L₁ := by
        by_cases h2 : y₀ = 2
        · right; intro h03
          subst h2
          have hne : ({liftY 2, 1, 3} : Finset (Fin 12)) ≠ {liftY 2, 0, 3} := by decide
          have hsub : ({9, 3} : Finset (Fin 12)) ⊆ {liftY 2, 1, 3} ∩ {liftY 2, 0, 3} := by decide
          have hcard : 2 ≤ (({liftY 2, 1, 3} : Finset (Fin 12)) ∩ {liftY 2, 0, 3}).card :=
            le_trans (by decide) (card_le_card hsub)
          have hle := hB₁.linear _ hy₀ _ h03 hne
          omega
        · exact Or.inl h2
      apply color_of_relabel (Equiv.swap (liftY y₀) (liftY 3)) L₁
      apply color_proper_of_norm
      have hB₂ := isBaseNorm_swap hB₁ y₀ 3
      refine ⟨hB₂.mem_B0, hB₂.mem_601, hB₂.mem_623, hB₂.mem_645, hB₂.mem_024,
              hB₂.card_le, hB₂.card_ge, hB₂.linear, ?_, ?_, ?_, ?_⟩
      · intro y hy
        have hy' := (mem_relabel_swap_triple y₀ 3 y (by decide) (by decide)).mp hy
        by_cases hy_y0 : y = y₀
        · subst hy_y0; rw [Equiv.swap_apply_left] at hy'; exact absurd (h03_1 3 hy') (by decide)
        · by_cases hy3 : y = 3
          · subst hy3; rw [Equiv.swap_apply_right] at hy'
            have h2 := h03_1 y₀ hy'
            rcases hy₀_ne2 with hne2 | hno03
            · exact absurd h2 hne2
            · exact absurd (h2 ▸ hy') hno03
          · rw [Equiv.swap_apply_of_ne_of_ne (fun h => hy_y0 (liftY_injective h))
              (fun h => hy3 (liftY_injective h))] at hy'
            exact h03_1 y hy'
      · intro _ y hy
        have h10 : ({liftY 3, 1, 3} : Finset (Fin 12)) ∈
            relabel (Equiv.swap (liftY y₀) (liftY 3)) L₁ := by
          rw [mem_relabel_swap_triple y₀ 3 3 (by decide) (by decide), Equiv.swap_apply_right]
          exact hy₀
        exact unique_y_of_linear' hB₂.linear (by decide) (by decide) (by decide) hy h10
      · intro h134'; exact absurd ((mem_relabel_swap_T134 y₀ 3).mp h134') h134
      · intro h134'; exact absurd ((mem_relabel_swap_T134 y₀ 3).mp h134') h134
    · push Not at h13
      apply color_proper_of_norm
      exact ⟨hB₁.mem_B0, hB₁.mem_601, hB₁.mem_623, hB₁.mem_645, hB₁.mem_024,
             hB₁.card_le, hB₁.card_ge, hB₁.linear, h03_1,
             fun _ y hy => absurd hy (h13 y),
             fun h => absurd h h134, fun h => absurd h h134⟩

private lemma exists_base_equiv (L : Finset (Finset (Fin 12))) (b : Finset (Fin 12))
    (hbL : b ∈ L) (hb_card : b.card = 6)
    (hcard_le : ∀ a ∈ L, a ≠ b → a.card ≤ 3)
    (hcard_ge : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ c ∈ L, a ≠ c → (a ∩ c).card ≤ 1)
    (hx : ∃ x ∈ b, 3 ≤ (L.filter fun a => x ∈ a ∧ a.card = 3).card)
    (ht : 1 ≤ (L.filter fun a => Disjoint a b ∧ a.card = 3).card) :
    ∃ e : Fin 12 ≃ Fin 12, IsBaseNorm (relabel e L) := by
  classical
  obtain ⟨x, hxb, hx3⟩ := hx
  obtain ⟨S3, hS3_sub, hS3_card⟩ := exists_subset_card_eq hx3
  obtain ⟨l0, l1, l2, h01, h02, h12, hS3_eq⟩ := card_eq_three.mp hS3_card
  have hl_prop : ∀ l ∈ ({l0, l1, l2} : Finset (Finset (Fin 12))),
      l ∈ L ∧ x ∈ l ∧ l.card = 3 := by
    intro l hl
    have := mem_filter.mp (hS3_sub (hS3_eq.symm ▸ hl))
    exact ⟨this.1, this.2.1, this.2.2⟩
  obtain ⟨hl0L, hx0, hc0⟩ := hl_prop l0 (by simp)
  obtain ⟨hl1L, hx1, hc1⟩ := hl_prop l1 (by simp)
  obtain ⟨hl2L, hx2, hc2⟩ := hl_prop l2 (by simp)
  have hl_disj_b : ∀ l ∈ L, x ∈ l → l.card = 3 → Disjoint (l.erase x) b := by
    intro l hlL hxl hlc
    rw [disjoint_left]
    intro z hzl hzb
    have hzx : z ≠ x := ne_of_mem_erase hzl
    have hneb : l ≠ b := fun h => by rw [h] at hlc; omega
    have hsub : ({x, z} : Finset (Fin 12)) ⊆ l ∩ b := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_inter.mpr ⟨hxl, hxb⟩
      · exact mem_inter.mpr ⟨mem_of_mem_erase hzl, hzb⟩
    have hcard : 2 ≤ (l ∩ b).card := le_trans (by rw [card_pair hzx.symm]) (card_le_card hsub)
    have hle := hlin l hlL b hbL hneb
    omega
  have hd0b := hl_disj_b l0 hl0L hx0 hc0
  have hd1b := hl_disj_b l1 hl1L hx1 hc1
  have hd2b := hl_disj_b l2 hl2L hx2 hc2
  have hl_disj_pair : ∀ l l', l ∈ L → l' ∈ L → x ∈ l → x ∈ l' → l ≠ l' →
      Disjoint (l.erase x) (l'.erase x) := by
    intro l l' hl hl' hxl hxl' hne
    rw [disjoint_left]
    intro z hzl hzl'
    have hzx : z ≠ x := ne_of_mem_erase hzl
    have hsub : ({x, z} : Finset (Fin 12)) ⊆ l ∩ l' := by
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_inter.mpr ⟨hxl, hxl'⟩
      · exact mem_inter.mpr ⟨mem_of_mem_erase hzl, mem_of_mem_erase hzl'⟩
    have hcard : 2 ≤ (l ∩ l').card := le_trans (by rw [card_pair hzx.symm]) (card_le_card hsub)
    have hle := hlin l hl l' hl' hne
    omega
  have hd01 := hl_disj_pair l0 l1 hl0L hl1L hx0 hx1 h01
  have hd02 := hl_disj_pair l0 l2 hl0L hl2L hx0 hx2 h02
  have hd12 := hl_disj_pair l1 l2 hl1L hl2L hx1 hx2 h12
  have hU_card : ((l0.erase x) ∪ (l1.erase x) ∪ (l2.erase x)).card = 6 := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd02, hd12⟩),
        card_union_of_disjoint hd01,
        card_erase_of_mem hx0, card_erase_of_mem hx1, card_erase_of_mem hx2]
    omega
  have hU_sub : (l0.erase x) ∪ (l1.erase x) ∪ (l2.erase x) ⊆ univ \ b := by
    intro z hz
    rw [mem_sdiff]
    refine ⟨mem_univ _, ?_⟩
    simp only [mem_union] at hz
    rcases hz with (hz | hz) | hz
    · exact disjoint_left.mp hd0b hz
    · exact disjoint_left.mp hd1b hz
    · exact disjoint_left.mp hd2b hz
  have hU_eq : (l0.erase x) ∪ (l1.erase x) ∪ (l2.erase x) = univ \ b := by
    apply eq_of_subset_of_card_le hU_sub
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hb_card, hU_card]
  obtain ⟨t, ht_mem⟩ := card_pos.mp (by omega : 0 < (L.filter fun a => Disjoint a b ∧ a.card = 3).card)
  obtain ⟨htL, ht_disj, ht_card⟩ := mem_filter.mp ht_mem
  have ht_sub : t ⊆ (l0.erase x) ∪ (l1.erase x) ∪ (l2.erase x) := by
    rw [hU_eq]
    intro z hz
    exact mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp ht_disj hz⟩
  have ht_inter_le : ∀ l ∈ L, x ∈ l → (t ∩ l.erase x).card ≤ 1 := by
    intro l hlL hxl
    have hnet : t ≠ l := fun h => disjoint_left.mp ht_disj (h ▸ hxl) hxb
    calc (t ∩ l.erase x).card ≤ (t ∩ l).card := card_le_card (inter_subset_inter_left (erase_subset _ _))
      _ ≤ 1 := hlin t htL l hlL hnet
  have ht0_le := ht_inter_le l0 hl0L hx0
  have ht1_le := ht_inter_le l1 hl1L hx1
  have ht2_le := ht_inter_le l2 hl2L hx2
  have ht_sum : (t ∩ l0.erase x).card + (t ∩ l1.erase x).card + (t ∩ l2.erase x).card = 3 := by
    have hunion : (t ∩ l0.erase x) ∪ (t ∩ l1.erase x) ∪ (t ∩ l2.erase x) = t := by
      rw [← inter_union_distrib_left, ← inter_union_distrib_left, inter_eq_left.mpr ht_sub]
    rw [← card_union_of_disjoint (hd01.mono inter_subset_right inter_subset_right),
        ← card_union_of_disjoint ((disjoint_union_left.mpr ⟨hd02, hd12⟩).mono
          (union_subset (inter_subset_right.trans subset_union_left)
            (inter_subset_right.trans subset_union_right)) inter_subset_right),
        hunion, ht_card]
  have ht0_eq : (t ∩ l0.erase x).card = 1 := by omega
  have ht1_eq : (t ∩ l1.erase x).card = 1 := by omega
  have ht2_eq : (t ∩ l2.erase x).card = 1 := by omega
  obtain ⟨p0, hp0_eq⟩ := card_eq_one.mp ht0_eq
  obtain ⟨p2, hp2_eq⟩ := card_eq_one.mp ht1_eq
  obtain ⟨p4, hp4_eq⟩ := card_eq_one.mp ht2_eq
  have hp0_mem := mem_inter.mp (hp0_eq.symm ▸ mem_singleton_self p0)
  have hp2_mem := mem_inter.mp (hp2_eq.symm ▸ mem_singleton_self p2)
  have hp4_mem := mem_inter.mp (hp4_eq.symm ▸ mem_singleton_self p4)
  have hp1_card : ((l0.erase x).erase p0).card = 1 := by
    rw [card_erase_of_mem hp0_mem.2, card_erase_of_mem hx0, hc0]
  have hp3_card : ((l1.erase x).erase p2).card = 1 := by
    rw [card_erase_of_mem hp2_mem.2, card_erase_of_mem hx1, hc1]
  have hp5_card : ((l2.erase x).erase p4).card = 1 := by
    rw [card_erase_of_mem hp4_mem.2, card_erase_of_mem hx2, hc2]
  obtain ⟨p1, hp1_eq⟩ := card_eq_one.mp hp1_card
  obtain ⟨p3, hp3_eq⟩ := card_eq_one.mp hp3_card
  obtain ⟨p5, hp5_eq⟩ := card_eq_one.mp hp5_card
  have hl0_eq : l0 = {x, p0, p1} := by
    have h1 : l0.erase x = {p0, p1} := by rw [← insert_erase hp0_mem.2, hp1_eq]
    rw [← insert_erase hx0, h1]
  have hl1_eq : l1 = {x, p2, p3} := by
    have h1 : l1.erase x = {p2, p3} := by rw [← insert_erase hp2_mem.2, hp3_eq]
    rw [← insert_erase hx1, h1]
  have hl2_eq : l2 = {x, p4, p5} := by
    have h1 : l2.erase x = {p4, p5} := by rw [← insert_erase hp4_mem.2, hp5_eq]
    rw [← insert_erase hx2, h1]
  have hp0_ne2 : p0 ≠ p2 := fun h => disjoint_left.mp hd01 hp0_mem.2 (h ▸ hp2_mem.2)
  have hp0_ne4 : p0 ≠ p4 := fun h => disjoint_left.mp hd02 hp0_mem.2 (h ▸ hp4_mem.2)
  have hp2_ne4 : p2 ≠ p4 := fun h => disjoint_left.mp hd12 hp2_mem.2 (h ▸ hp4_mem.2)
  have ht_eq : t = {p0, p2, p4} := by
    apply (eq_of_subset_of_card_le _ _).symm
    · intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hp0_mem.1
      · exact hp2_mem.1
      · exact hp4_mem.1
    · rw [ht_card, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hp2_ne4]
      · simp [hp0_ne2, hp0_ne4]
  have hb_er_card : (b.erase x).card = 5 := by rw [card_erase_of_mem hxb, hb_card]
  let eb : Fin 5 ≃ b.erase x := (equivFinOfCardEq hb_er_card).symm
  let f : Fin 12 → Fin 12 := fun i =>
    if h0 : i.val = 0 then p0
    else if h1 : i.val = 1 then p1
    else if h2 : i.val = 2 then p2
    else if h3 : i.val = 3 then p3
    else if h4 : i.val = 4 then p4
    else if h5 : i.val = 5 then p5
    else if h6 : i.val = 6 then x
    else (eb ⟨i.val - 7, by omega⟩).1
  have hp1_mem : p1 ∈ l0.erase x := mem_of_mem_erase (hp1_eq.symm ▸ mem_singleton_self p1)
  have hp3_mem : p3 ∈ l1.erase x := mem_of_mem_erase (hp3_eq.symm ▸ mem_singleton_self p3)
  have hp5_mem : p5 ∈ l2.erase x := mem_of_mem_erase (hp5_eq.symm ▸ mem_singleton_self p5)
  have hp01 : p0 ≠ p1 := (ne_of_mem_erase (hp1_eq.symm ▸ mem_singleton_self p1)).symm
  have hp23 : p2 ≠ p3 := (ne_of_mem_erase (hp3_eq.symm ▸ mem_singleton_self p3)).symm
  have hp45 : p4 ≠ p5 := (ne_of_mem_erase (hp5_eq.symm ▸ mem_singleton_self p5)).symm
  have hf0 : ∀ i : Fin 12, i.val = 0 → f i = p0 := fun i hi => by
    dsimp only [f]; rw [dif_pos hi]
  have hf1 : ∀ i : Fin 12, i.val = 1 → f i = p1 := fun i hi => by
    dsimp only [f]; rw [dif_neg (by omega), dif_pos hi]
  have hf2 : ∀ i : Fin 12, i.val = 2 → f i = p2 := fun i hi => by
    dsimp only [f]; rw [dif_neg (by omega), dif_neg (by omega), dif_pos hi]
  have hf3 : ∀ i : Fin 12, i.val = 3 → f i = p3 := fun i hi => by
    dsimp only [f]; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hi]
  have hf4 : ∀ i : Fin 12, i.val = 4 → f i = p4 := fun i hi => by
    dsimp only [f]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos hi]
  have hf5 : ∀ i : Fin 12, i.val = 5 → f i = p5 := fun i hi => by
    dsimp only [f]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
        dif_neg (by omega), dif_pos hi]
  have hf6 : ∀ i : Fin 12, i.val = 6 → f i = x := fun i hi => by
    dsimp only [f]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
        dif_neg (by omega), dif_neg (by omega), dif_pos hi]
  have hf_ge7 : ∀ (i : Fin 12) (h : 7 ≤ i.val), f i = (eb ⟨i.val - 7, by omega⟩).1 := fun i h => by
    dsimp only [f]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
        dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  have hf_block0 : ∀ i : Fin 12, i.val < 2 → f i ∈ l0.erase x := by
    intro i hi
    by_cases h0 : i.val = 0
    · rw [hf0 i h0]; exact hp0_mem.2
    · rw [hf1 i (by omega)]; exact hp1_mem
  have hf_block1 : ∀ i : Fin 12, 2 ≤ i.val → i.val < 4 → f i ∈ l1.erase x := by
    intro i hi1 hi2
    by_cases h2 : i.val = 2
    · rw [hf2 i h2]; exact hp2_mem.2
    · rw [hf3 i (by omega)]; exact hp3_mem
  have hf_block2 : ∀ i : Fin 12, 4 ≤ i.val → i.val < 6 → f i ∈ l2.erase x := by
    intro i hi1 hi2
    by_cases h4 : i.val = 4
    · rw [hf4 i h4]; exact hp4_mem.2
    · rw [hf5 i (by omega)]; exact hp5_mem
  have hf_block3 : ∀ i : Fin 12, 6 ≤ i.val → f i ∈ b := by
    intro i hi
    by_cases h6 : i.val = 6
    · rw [hf6 i h6]; exact hxb
    · rw [hf_ge7 i (by omega)]
      exact mem_of_mem_erase (eb ⟨i.val - 7, by omega⟩).2
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_cases hi0 : i.val < 2
    · have hfi := hf_block0 i hi0
      have hj0 : j.val < 2 := by
        by_contra hj
        push Not at hj
        by_cases hj1 : j.val < 4
        · exact disjoint_left.mp hd01 hfi (hij ▸ hf_block1 j hj hj1)
        · by_cases hj2 : j.val < 6
          · exact disjoint_left.mp hd02 hfi (hij ▸ hf_block2 j (by omega) hj2)
          · exact disjoint_left.mp hd0b hfi (hij ▸ hf_block3 j (by omega))
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
      · exact Fin.ext (by omega)
      · rw [hf0 i hi, hf1 j (by omega)] at hij; exact absurd hij hp01
      · rw [hf1 i (by omega), hf0 j hj] at hij; exact absurd hij.symm hp01
      · exact Fin.ext (by omega)
    · by_cases hi1 : i.val < 4
      · have hfi := hf_block1 i (by omega) hi1
        have hj1 : 2 ≤ j.val ∧ j.val < 4 := by
          by_contra hj
          by_cases hj0 : j.val < 2
          · exact disjoint_right.mp hd01 hfi (hij ▸ hf_block0 j hj0)
          · by_cases hj2 : j.val < 6
            · exact disjoint_left.mp hd12 hfi (hij ▸ hf_block2 j (by omega) hj2)
            · exact disjoint_left.mp hd1b hfi (hij ▸ hf_block3 j (by omega))
        by_cases hi : i.val = 2 <;> by_cases hj : j.val = 2
        · exact Fin.ext (by omega)
        · rw [hf2 i hi, hf3 j (by omega)] at hij; exact absurd hij hp23
        · rw [hf3 i (by omega), hf2 j hj] at hij; exact absurd hij.symm hp23
        · exact Fin.ext (by omega)
      · by_cases hi2 : i.val < 6
        · have hfi := hf_block2 i (by omega) hi2
          have hj2 : 4 ≤ j.val ∧ j.val < 6 := by
            by_contra hj
            by_cases hj0 : j.val < 2
            · exact disjoint_right.mp hd02 hfi (hij ▸ hf_block0 j hj0)
            · by_cases hj1 : j.val < 4
              · exact disjoint_right.mp hd12 hfi (hij ▸ hf_block1 j (by omega) hj1)
              · exact disjoint_left.mp hd2b hfi (hij ▸ hf_block3 j (by omega))
          by_cases hi : i.val = 4 <;> by_cases hj : j.val = 4
          · exact Fin.ext (by omega)
          · rw [hf4 i hi, hf5 j (by omega)] at hij; exact absurd hij hp45
          · rw [hf5 i (by omega), hf4 j hj] at hij; exact absurd hij.symm hp45
          · exact Fin.ext (by omega)
        · have hfi := hf_block3 i (by omega)
          have hj3 : 6 ≤ j.val := by
            by_contra hj
            push Not at hj
            by_cases hj0 : j.val < 2
            · exact disjoint_right.mp hd0b hfi (hij ▸ hf_block0 j hj0)
            · by_cases hj1 : j.val < 4
              · exact disjoint_right.mp hd1b hfi (hij ▸ hf_block1 j (by omega) hj1)
              · exact disjoint_right.mp hd2b hfi (hij ▸ hf_block2 j (by omega) hj)
          by_cases hi6 : i.val = 6 <;> by_cases hj6 : j.val = 6
          · exact Fin.ext (by omega)
          · rw [hf6 i hi6, hf_ge7 j (by omega)] at hij
            exact absurd hij.symm (ne_of_mem_erase (eb ⟨j.val - 7, by omega⟩).2)
          · rw [hf_ge7 i (by omega), hf6 j hj6] at hij
            exact absurd hij (ne_of_mem_erase (eb ⟨i.val - 7, by omega⟩).2)
          · rw [hf_ge7 i (by omega), hf_ge7 j (by omega)] at hij
            have heq := congrArg Fin.val (eb.injective (Subtype.ext hij))
            dsimp at heq
            exact Fin.ext (by omega)
  let e_fwd : Fin 12 ≃ Fin 12 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let e : Fin 12 ≃ Fin 12 := e_fwd.symm
  have he_map : ∀ S : Finset (Fin 12), S.map e_fwd.toEmbedding = S.image f := by
    intro S; ext z; simp only [mem_map, mem_image, Equiv.toEmbedding_apply]; rfl
  have hB0_img : b.map e.toEmbedding = B0 := by
    have hfwd : B0.map e_fwd.toEmbedding = b := by
      rw [he_map]
      apply eq_of_subset_of_card_le
      · intro z hz
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        exact hf_block3 i (by
          simp only [B0, mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      · rw [card_image_of_injective _ hf_inj, hb_card]; decide
    rw [← hfwd, Finset.map_map]; ext z; simp [e]
  have h601_img : l0.map e.toEmbedding = S601 := by
    have hfwd : S601.map e_fwd.toEmbedding = l0 := by
      rw [he_map, hl0_eq]; ext z; simp [S601, hf6 6 rfl, hf0 0 rfl, hf1 1 rfl]
    rw [← hfwd, Finset.map_map]; ext z; simp [e]
  have h623_img : l1.map e.toEmbedding = S623 := by
    have hfwd : S623.map e_fwd.toEmbedding = l1 := by
      rw [he_map, hl1_eq]; ext z; simp [S623, hf6 6 rfl, hf2 2 rfl, hf3 3 rfl]
    rw [← hfwd, Finset.map_map]; ext z; simp [e]
  have h645_img : l2.map e.toEmbedding = S645 := by
    have hfwd : S645.map e_fwd.toEmbedding = l2 := by
      rw [he_map, hl2_eq]; ext z; simp [S645, hf6 6 rfl, hf4 4 rfl, hf5 5 rfl]
    rw [← hfwd, Finset.map_map]; ext z; simp [e]
  have h024_img : t.map e.toEmbedding = T024 := by
    have hfwd : T024.map e_fwd.toEmbedding = t := by
      rw [he_map, ht_eq]; ext z; simp [T024, hf0 0 rfl, hf2 2 rfl, hf4 4 rfl]
    rw [← hfwd, Finset.map_map]; ext z; simp [e]
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hB0_img ▸ mem_image_of_mem _ hbL
  · exact h601_img ▸ mem_image_of_mem _ hl0L
  · exact h623_img ▸ mem_image_of_mem _ hl1L
  · exact h645_img ▸ mem_image_of_mem _ hl2L
  · exact h024_img ▸ mem_image_of_mem _ htL
  · intro a ha hne
    obtain ⟨a₀, ha₀, rfl⟩ := mem_image.mp ha
    rw [card_map]
    exact hcard_le a₀ ha₀ (fun h => hne (by rw [h, hB0_img]))
  · intro a ha
    obtain ⟨a₀, ha₀, rfl⟩ := mem_image.mp ha
    rw [card_map]
    exact hcard_ge a₀ ha₀
  · intro a ha c hc hne
    obtain ⟨a₀, ha₀, rfl⟩ := mem_image.mp ha
    obtain ⟨c₀, hc₀, rfl⟩ := mem_image.mp hc
    rw [← Finset.map_inter, card_map]
    exact hlin a₀ ha₀ c₀ hc₀ (fun h => hne (by rw [h]))

end Erdos19H2

/-- Solution to `Erdos19.erdos_19.R1.H1.R1.H2.R1.H1.R1.H4.R1.H3.R1.H1.R1.H2`. -/
theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro L b hbL hb_card hcard_le hcard_ge hlin _ hx ht
  obtain ⟨e, hBase⟩ := Erdos19H2.exists_base_equiv L b hbL hb_card hcard_le hcard_ge hlin hx ht
  exact Erdos19H2.color_of_relabel e L (Erdos19H2.color_of_isBaseNorm hBase)
