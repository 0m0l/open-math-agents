import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H2_R1

-- Reduction Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H1.R1.H2.R1.H1.R1 of step Erdos128.erdos_128.R1.H2.R2.H2.R2.H3.R1.H1.R1.H2.R1.H1

/-!
Split according to whether some covering pair has a 4-colorable complement.
Deleting the two isolated endpoints shows that each complement has at least 13 vertices.
If every such complement needs at least five colors, each has at least 18 vertices.
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1

open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1

private lemma residual_colorable {V : Type} (G : SimpleGraph V)
    {u w : V} (k : ℕ) (hk : 0 < k) :
    let R := (G.neighborSet u ∪ G.neighborSet w)ᶜ
    (G.induce (R \ {u, w})).Colorable k → (G.induce R).Colorable k := by
  classical
  intro R ⟨c⟩
  have keep {a b : R} (hab : (G.induce R).Adj a b) : a.val ∉ ({u, w} : Set V) := by
    intro h
    have hab' : G.Adj a.val b.val := hab
    have hb : ¬ (G.Adj u b.val ∨ G.Adj w b.val) := b.property
    rcases (show a.val = u ∨ a.val = w by simpa using h) with hu | hw
    · rw [hu] at hab'
      exact hb (Or.inl hab')
    · rw [hw] at hab'
      exact hb (Or.inr hab')
  let f : R → Fin k := fun a =>
    if h : a.val ∉ ({u, w} : Set V) then c ⟨a.val, a.property, h⟩ else ⟨0, hk⟩
  refine ⟨Coloring.mk f ?_⟩
  intro a b hab
  have ha := keep hab
  have hb := keep hab.symm
  change f a ≠ f b
  dsimp only [f]
  rw [dif_pos ha, dif_pos hb]
  exact c.valid (show (G.induce (R \ {u, w})).Adj ⟨a.val, a.property, ha⟩
      ⟨b.val, b.property, hb⟩ from hab)

private lemma residual_size {V : Type} [Fintype V] (G : SimpleGraph V) (hTF : G.CliqueFree 3)
    (u w : V) (huw : u ≠ w) (hnuw : ¬ G.Adj u w)
    (hcov : Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard) :
    let R := (G.neighborSet u ∪ G.neighborSet w)ᶜ
    let S := R \ {u, w}
    (¬ (G.induce R).Colorable 3 → ¬ (G.induce S).Colorable 3 ∧
      11 ≤ S.ncard ∧ 13 ≤ R.ncard ∧ 26 ≤ Fintype.card V) ∧
    (¬ (G.induce R).Colorable 4 → ¬ (G.induce S).Colorable 4 ∧
      16 ≤ S.ncard ∧ 18 ≤ R.ncard ∧ 36 ≤ Fintype.card V) := by
  classical
  intro R S
  have hpair : ({u, w} : Set V) ⊆ R := by
    intro a ha
    rcases (show a = u ∨ a = w by simpa using ha) with hau | haw
    · subst a
      exact fun h => h.elim (G.loopless.irrefl u) (fun hwu => hnuw hwu.symm)
    · subst a
      exact fun h => h.elim hnuw (G.loopless.irrefl w)
  have hcard := Set.ncard_sdiff_add_ncard_of_subset hpair
  rw [Set.ncard_pair huw] at hcard
  change S.ncard + 2 = R.ncard at hcard
  have htotal := Set.ncard_add_ncard_compl (G.neighborSet u ∪ G.neighborSet w)
  rw [Nat.card_eq_fintype_card] at htotal
  change (G.neighborSet u ∪ G.neighborSet w).ncard + R.ncard = Fintype.card V at htotal
  have hS2 : 2 * S.ncard ≤ Fintype.card V := by
    have hsub : S.ncard ≤ R.ncard := Set.ncard_le_ncard Set.sdiff_subset
    omega
  constructor
  · intro hR3
    have hS3 : ¬ (G.induce S).Colorable 3 :=
      fun h => hR3 (residual_colorable G 3 (by decide) h)
    have hS11 := (caseA_non3col_R_card_ge_22 G hTF S hS3 hS2).1
    exact ⟨hS3, hS11, by omega, by omega⟩
  · intro hR4
    have hS4 : ¬ (G.induce S).Colorable 4 :=
      fun h => hR4 (residual_colorable G 4 (by decide) h)
    have hTF_S : (G.induce S).CliqueFree 3 := by
      intro s hs
      apply hTF (s.map ⟨Subtype.val, Subtype.val_injective⟩)
      refine ⟨?_, by simp [hs.2]⟩
      intro a ha b hb hab
      rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
      exact hs.1 ha' hb' (fun h => hab (congrArg Subtype.val h))
    have hS16 := non_four_colorable_card_ge_sixteen (G.induce S) hTF_S hS4
    rw [Set.fintypeCard_eq_ncard] at hS16
    exact ⟨hS4, hS16, by omega, by omega⟩

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let E := fun W : Set V => (G.induce W).edgeSet.ncard
    let R := fun u w => (N u ∪ N w)ᶜ
    let S := fun u w => R u w \ {u, w}
    let cover := fun u w => u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard
    G.CliqueFree 3 → 26 ≤ n → n ^ 2 < 10 * e → 9 * e ≤ n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    (∀ v, 1000 * d v < 312 * n) →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * n) →
    (∃ (c : G.Coloring (Fin 5)) (i j : Fin 5), i ≠ j ∧
      n ≤ 2 * (#(univ.filter (fun v => c v = i)) + #(univ.filter (fun v => c v = j)))) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n ∧
      2 * (n - d x - d y) ^ 2 < 25 * E (R x y)) →
    (∃ u w, cover u w) →
    (∀ u w, cover u w →
      ¬ (G.induce (R u w)).Colorable 3 ∧ ¬ (G.induce (S u w)).Colorable 3 ∧
      11 ≤ (S u w).ncard ∧ 13 ≤ (R u w).ncard ∧
      23 * (N u ∪ N w).ncard < 14 * n ∧ 1000 * (N u ∩ N w).ncard < 124 * n ∧
      n ^ 2 < 50 * E ((N u \ N w) ∪ (N w \ N u)) ∧
      225 * E ((N u \ N w) ∪ (N w \ N u)) < 7 * n ^ 2 ∧
      11 * n ^ 2 < 1000 * E (R u w)) →
    (∃ u w, cover u w ∧ (G.induce (R u w)).Colorable 4) →
    ∃ W : Set V, n ≤ 2 * W.ncard + 1 ∧ 50 * E W ≤ n ^ 2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d := fun v => (N v).ncard
    let e := G.edgeSet.ncard
    let E := fun W : Set V => (G.induce W).edgeSet.ncard
    let R := fun u w => (N u ∪ N w)ᶜ
    let S := fun u w => R u w \ {u, w}
    let cover := fun u w => u ≠ w ∧ ¬ G.Adj u w ∧ n ≤ 2 * (N u ∪ N w).ncard
    G.CliqueFree 3 → 36 ≤ n → n ^ 2 < 10 * e → 9 * e ≤ n ^ 2 →
    11240 * (∑ v, d v ^ 2) + 931 * n ^ 3 < 14163 * n * e →
    2 * (∑ v, d v ^ 2) ≤ n * e →
    (∀ v, 1000 * d v < 312 * n) →
    (∀ I : Set V, G.IsIndepSet I → 1000 * I.ncard < 347 * n) →
    (∃ (c : G.Coloring (Fin 5)) (i j : Fin 5), i ≠ j ∧
      n ≤ 2 * (#(univ.filter (fun v => c v = i)) + #(univ.filter (fun v => c v = j)))) →
    ¬ G.Colorable 4 →
    (¬ ∃ φ : V → Fin 5, ∀ u v, G.Adj u v → φ u + 1 = φ v ∨ φ v + 1 = φ u) →
    (∀ x y, G.Adj x y → 2 * (d x + d y) ≤ n ∧
      2 * (n - d x - d y) ^ 2 < 25 * E (R x y)) →
    (∃ u w, cover u w) →
    (∀ u w, cover u w →
      ¬ (G.induce (R u w)).Colorable 3 ∧ ¬ (G.induce (S u w)).Colorable 3 ∧
      11 ≤ (S u w).ncard ∧ 13 ≤ (R u w).ncard ∧
      23 * (N u ∪ N w).ncard < 14 * n ∧ 1000 * (N u ∩ N w).ncard < 124 * n ∧
      n ^ 2 < 50 * E ((N u \ N w) ∪ (N w \ N u)) ∧
      225 * E ((N u \ N w) ∪ (N w \ N u)) < 7 * n ^ 2 ∧
      11 * n ^ 2 < 1000 * E (R u w)) →
    (∀ u w, cover u w → ¬ (G.induce (R u w)).Colorable 4 ∧
      ¬ (G.induce (S u w)).Colorable 4 ∧ 16 ≤ (S u w).ncard ∧ 18 ≤ (R u w).ncard) →
    ∃ W : Set V, n ≤ 2 * W.ncard + 1 ∧ 50 * E W ≤ n ^ 2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H2_R1.H1 := by
  intro h₁ h₂ V _ G hTF _ h10e h9e hmom hD hdeg hα hcol hnot4 hnoC5 hsub hcaseA hcaseA_all
  classical
  let R := fun u w => (G.neighborSet u ∪ G.neighborSet w)ᶜ
  let S := fun u w => R u w \ {u, w}
  let cover := fun u w => u ≠ w ∧ ¬ G.Adj u w ∧
    Fintype.card V ≤ 2 * (G.neighborSet u ∪ G.neighborSet w).ncard
  have hcase : ∃ u w, cover u w := hcaseA
  obtain ⟨u₀, w₀, h₀⟩ := hcase
  have htight (u w : V) (h : cover u w) :
      ¬ (G.induce (R u w)).Colorable 3 ∧ ¬ (G.induce (S u w)).Colorable 3 ∧
      11 ≤ (S u w).ncard ∧ 13 ≤ (R u w).ncard ∧
      23 * (G.neighborSet u ∪ G.neighborSet w).ncard < 14 * Fintype.card V ∧
      1000 * (G.neighborSet u ∩ G.neighborSet w).ncard < 124 * Fintype.card V ∧
      Fintype.card V ^ 2 < 50 *
        (G.induce ((G.neighborSet u \ G.neighborSet w) ∪
          (G.neighborSet w \ G.neighborSet u))).edgeSet.ncard ∧
      225 * (G.induce ((G.neighborSet u \ G.neighborSet w) ∪
        (G.neighborSet w \ G.neighborSet u))).edgeSet.ncard < 7 * Fintype.card V ^ 2 ∧
      11 * Fintype.card V ^ 2 < 1000 * (G.induce (R u w)).edgeSet.ncard := by
    obtain ⟨hR3, _, hU, hC, hABlo, hABhi, hE⟩ := hcaseA_all u w h.1 h.2.1 h.2.2
    obtain ⟨hS3, hS11, hR13, _⟩ := (residual_size G hTF u w h.1 h.2.1 h.2.2).1 hR3
    exact ⟨hR3, hS3, hS11, hR13, hU, hC, hABlo, hABhi, hE⟩
  have hn26 := ((residual_size G hTF u₀ w₀ h₀.1 h₀.2.1 h₀.2.2).1
    (hcaseA_all u₀ w₀ h₀.1 h₀.2.1 h₀.2.2).1).2.2.2
  by_cases hR4 : ∃ u w, cover u w ∧ (G.induce (R u w)).Colorable 4
  · exact h₁ V G hTF hn26 h10e h9e hmom hD hdeg hα hcol hnot4 hnoC5 hsub hcaseA htight hR4
  · have hnon4 (u w : V) (h : cover u w) : ¬ (G.induce (R u w)).Colorable 4 :=
      fun hc => hR4 ⟨u, w, h, hc⟩
    have hstrong (u w : V) (h : cover u w) :
        ¬ (G.induce (R u w)).Colorable 4 ∧ ¬ (G.induce (S u w)).Colorable 4 ∧
        16 ≤ (S u w).ncard ∧ 18 ≤ (R u w).ncard := by
      have hR := hnon4 u w h
      obtain ⟨hS, hS16, hR18, _⟩ := (residual_size G hTF u w h.1 h.2.1 h.2.2).2 hR
      exact ⟨hR, hS, hS16, hR18⟩
    have hn36 := ((residual_size G hTF u₀ w₀ h₀.1 h₀.2.1 h₀.2.2).2
      (hnon4 u₀ w₀ h₀)).2.2.2
    exact h₂ V G hTF hn36 h10e h9e hmom hD hdeg hα hcol hnot4 hnoC5 hsub hcaseA htight hstrong

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1
