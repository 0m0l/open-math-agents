import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace BK

open Finset

section defs
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

end defs

section basic
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]


lemma Clq.sub {S T : Finset V} (h : Clq G T) (hs : S ⊆ T) : Clq G S :=
  fun a ha b hb => h a (hs ha) b (hs hb)


end basic

end BK

namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

@[simp] lemma mem_inducedEdges {Y : Finset V} {a b : V} :
    s(a, b) ∈ inducedEdges G Y ↔ G.Adj a b ∧ a ∈ Y ∧ b ∈ Y := by
  simp [inducedEdges, Finset.mem_sym2_iff, Sym2.mem_iff]

lemma inducedEdges_mono {Y Z : Finset V} (h : Y ⊆ Z) : inducedEdges G Y ⊆ inducedEdges G Z := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨ha, haY, hbY⟩ := mem_inducedEdges.mp he
    exact mem_inducedEdges.mpr ⟨ha, h haY, h hbY⟩



lemma edgeCount_clique {Y : Finset V} (hY : Clq G Y) :
    edgeCount G Y = Y.card.choose 2 := by
  let hi : G.induce (↑Y : Set V) ≃g (⊤ : SimpleGraph (↑Y : Set V)) :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro a b
        change (⊤ : SimpleGraph (↑Y : Set V)).Adj a b ↔ G.Adj a.val b.val
        rw [SimpleGraph.top_adj]
        exact ⟨fun h => hY a a.property b b.property (fun e => h (Subtype.ext e)),
          fun h e => h.ne (congrArg Subtype.val e)⟩ }
  unfold edgeCount inducedEdges
  rw [← SimpleGraph.filter_edgeFinset_toFinset_subset,
    SimpleGraph.card_filter_edgeFinset_toFinset_subset, hi.card_edgeFinset_eq,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  change (Fintype.card ↥Y).choose 2 = Y.card.choose 2
  rw [Fintype.card_coe]



@[simp] lemma mem_covered {P : Finset (Finset V)} {x : V} :
    x ∈ covered P ↔ ∃ Q ∈ P, x ∈ Q := by
  simp [covered]

lemma covered_mono {P Q : Finset (Finset V)} (h : P ⊆ Q) : covered P ⊆ covered Q := by
  intro x hx
  obtain ⟨B, hB, hxB⟩ := mem_covered.mp hx
  exact mem_covered.mpr ⟨B, h hB, hxB⟩



lemma Packing.sub {Y : Finset V} {P Q : Finset (Finset V)} (h : Packing G Y P)
    (hQP : Q ⊆ P) : Packing G Y Q :=
  Packing.mk (fun B hB => h.blocks B (hQP hB)) (fun B hB => h.inside B (hQP hB))
    (fun B hB C hC => h.disjoint B (hQP hB) C (hQP hC))



@[simp] lemma mem_packings {Y : Finset V} {P : Finset (Finset V)} :
    P ∈ packings G Y ↔ Packing G Y P := by simp [packings]

lemma packValue_le_alpha {Y : Finset V} {P : Finset (Finset V)}
    (hP : Packing G Y P) : packValue G Y P ≤ alpha G Y :=
  le_sup (f := packValue G Y) (mem_packings.mpr hP)

lemma exists_maximizingPacking (Y : Finset V) :
    ∃ P, Packing G Y P ∧ packValue G Y P = alpha G Y := by
  have he : Packing G Y ∅ := Packing.mk (by simp) (by simp) (by simp)
  obtain ⟨P, hP, hmax⟩ := exists_max_image (packings G Y) (packValue G Y)
    ⟨∅, mem_packings.mpr he⟩
  exact ⟨P, mem_packings.mp hP, le_antisymm (le_sup hP) (Finset.sup_le hmax)⟩




private lemma inducedEdges_disjoint {A B : Finset V} (h : Disjoint A B) :
    Disjoint (inducedEdges G A) (inducedEdges G B) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  induction e using Sym2.inductionOn with
  | _ a b => exact Finset.disjoint_left.mp h (mem_inducedEdges.mp he).2.1 (mem_inducedEdges.mp hf).2.1

/-- Any selection of blocks can be dropped without improving the value. -/
private def Feasible (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) (P : Finset (Finset V)) : Prop :=
  Packing G Y P ∧ ∀ S ⊆ P, packValue G Y S ≤ packValue G Y P

lemma feasible_of_maximizing {Y : Finset V} {P : Finset (Finset V)}
    (hP : Packing G Y P) (hmax : packValue G Y P = alpha G Y) : Feasible G Y P :=
  ⟨hP, fun S hS => by rw [hmax]; exact packValue_le_alpha (hP.sub hS)⟩

private lemma unpacked_anti {Y : Finset V} {P Q : Finset (Finset V)} (h : P ⊆ Q) :
    unpacked Y Q ⊆ unpacked Y P := fun _ hx =>
  mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun hh => (mem_sdiff.mp hx).2 (covered_mono h hh)⟩

private lemma sdiff_unpacked (Y : Finset V) (P S : Finset (Finset V)) :
    unpacked Y (P ∪ S) = unpacked Y P \ covered S := by
  ext v
  simp only [unpacked, mem_sdiff, mem_covered, mem_union]
  constructor
  · rintro ⟨hv, hn⟩
    exact ⟨⟨hv, fun ⟨Q, hQ, h⟩ => hn ⟨Q, Or.inl hQ, h⟩⟩,
      fun ⟨Q, hQ, h⟩ => hn ⟨Q, Or.inr hQ, h⟩⟩
  · rintro ⟨⟨hv, hp⟩, hs⟩
    exact ⟨hv, fun ⟨Q, hQ, h⟩ => hQ.elim (fun hQ => hp ⟨Q, hQ, h⟩) (fun hQ => hs ⟨Q, hQ, h⟩)⟩

private lemma unpacked_without {Y : Finset V} {P S : Finset (Finset V)} (hS : S ⊆ P) :
    unpacked Y P = unpacked Y (P \ S) \ covered S := by
  have he : P \ S ∪ S = P := by
    apply Subset.antisymm (union_subset sdiff_subset hS)
    intro B hB
    by_cases hb : B ∈ S
    · exact mem_union_right _ hb
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hB, hb⟩)
  rw [← sdiff_unpacked, he]

private lemma Feasible.drop_loss {Y : Finset V} {P S : Finset (Finset V)}
    (hP : Feasible G Y P) (hs : S ⊆ P) :
    (inducedEdges G (unpacked Y (P \ S)) \ inducedEdges G (unpacked Y P)).card ≤ 7 * S.card := by
  have h1 := hP.2 (P \ S) sdiff_subset
  have h2 := card_sdiff_add_card_eq_card (inducedEdges_mono (G := G)
    (unpacked_anti (Y := Y) (show P \ S ⊆ P from sdiff_subset)))
  change (inducedEdges G (unpacked Y (P \ S)) \ inducedEdges G (unpacked Y P)).card +
    (inducedEdges G (unpacked Y P)).card = (inducedEdges G (unpacked Y (P \ S))).card at h2
  have h3 := card_sdiff_add_card_eq_card hs
  unfold packValue edgeCount at h1
  omega

private lemma card_internal (P : Finset (Finset V)) {Y : Finset V} (hp : Packing G Y P) :
    (P.biUnion (inducedEdges G)).card = 6 * P.card := by
  have hd : (P : Set (Finset V)).PairwiseDisjoint (inducedEdges G) := by
    intro A hA B hB hAB
    exact inducedEdges_disjoint (hp.disjoint A hA B hB hAB)
  rw [card_biUnion hd, sum_const_nat (m := 6) (fun B hB => ?_), Nat.mul_comm]
  unfold inducedEdges
  change edgeCount G B = 6
  rw [edgeCount_clique (hp.blocks B hB).1, (hp.blocks B hB).2]
  decide

private lemma edge_subtract_mono {A B : Finset V} (h : A ⊆ B) (C : Finset V) :
    inducedEdges G A \ inducedEdges G (A \ C) ⊆ inducedEdges G B \ inducedEdges G (B \ C) := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b =>
    obtain ⟨he, hn⟩ := mem_sdiff.mp he
    obtain ⟨hab, ha, hb⟩ := mem_inducedEdges.mp he
    refine mem_sdiff.mpr ⟨mem_inducedEdges.mpr ⟨hab, h ha, h hb⟩, fun h' => ?_⟩
    obtain ⟨_, ha', hb'⟩ := mem_inducedEdges.mp h'
    exact hn (mem_inducedEdges.mpr ⟨hab, mem_sdiff.mpr ⟨ha, (mem_sdiff.mp ha').2⟩,
      mem_sdiff.mpr ⟨hb, (mem_sdiff.mp hb').2⟩⟩)

/-- A pack in a feasible packing meets no other four-clique. -/
lemma Feasible.pack_isolated {Y : Finset V} {P : Finset (Finset V)} (hP : Feasible G Y P)
    {B Q : Finset V} (hB : B ∈ P) (hQ : Pack G Q) (hQY : Q ⊆ Y) (hne : Q ≠ B) :
    Disjoint B Q := by
  by_contra hi
  let S := P.filter fun A => (A ∩ Q).Nonempty
  let Y' := unpacked Y (P \ S)
  let I := S.biUnion (inducedEdges G)
  let C := inducedEdges G Q \ (I ∪ inducedEdges G (unpacked Q P))
  have hsP : S ⊆ P := filter_subset _ _
  have hs : S.Nonempty := by
    refine ⟨B, mem_filter.mpr ⟨hB, ?_⟩⟩
    rwa [← not_disjoint_iff_nonempty_inter]
  have hneQ : Q ∉ P := fun h => hi (hP.1.disjoint B hB Q h hne.symm)
  have hQY' : Q ⊆ Y' := by
    intro v hv
    refine mem_sdiff.mpr ⟨hQY hv, fun h => ?_⟩
    obtain ⟨A, hA, hvA⟩ := mem_covered.mp h
    obtain ⟨hAP, haS⟩ := mem_sdiff.mp hA
    exact haS (mem_filter.mpr ⟨hAP, ⟨v, mem_inter.mpr ⟨hvA, hv⟩⟩⟩)
  have hAY' : ∀ A ∈ S, A ⊆ Y' := by
    intro A hA v hv
    refine mem_sdiff.mpr ⟨hP.1.inside A (hsP hA) hv, fun h => ?_⟩
    obtain ⟨E, hE, hvE⟩ := mem_covered.mp h
    obtain ⟨hEP, hnE⟩ := mem_sdiff.mp hE
    exact Finset.disjoint_left.mp (hP.1.disjoint A (hsP hA) E hEP (fun e => hnE (e ▸ hA))) hv hvE
  have hI : I ⊆ inducedEdges G Y' \ inducedEdges G (unpacked Y P) := by
    intro e he
    obtain ⟨A, hA, heA⟩ := mem_biUnion.mp he
    refine mem_sdiff.mpr ⟨inducedEdges_mono (hAY' A hA) heA, fun hn => ?_⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      exact (mem_sdiff.mp (mem_inducedEdges.mp hn).2.1).2
        (mem_covered.mpr ⟨A, hsP hA, (mem_inducedEdges.mp heA).2.1⟩)
  have hC : C ⊆ inducedEdges G Y' \ inducedEdges G (unpacked Y P) := by
    intro e he
    obtain ⟨he, hn⟩ := mem_sdiff.mp he
    refine mem_sdiff.mpr ⟨inducedEdges_mono hQY' he, fun hv => hn (mem_union_right _ ?_)⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hab, ha, hb⟩ := mem_inducedEdges.mp he
      obtain ⟨_, ha', hb'⟩ := mem_inducedEdges.mp hv
      exact mem_inducedEdges.mpr ⟨hab, mem_sdiff.mpr ⟨ha, (mem_sdiff.mp ha').2⟩,
        mem_sdiff.mpr ⟨hb, (mem_sdiff.mp hb').2⟩⟩
  have hdIC : Disjoint I C := Finset.disjoint_left.mpr fun _ he hf =>
    (mem_sdiff.mp hf).2 (mem_union_left _ he)
  have hub := (card_le_card (union_subset hI hC)).trans (hP.drop_loss hsP)
  rw [card_union_of_disjoint hdIC, show I.card = 6 * S.card from card_internal S (hP.1.sub hsP)] at hub
  have hlimit : C.card ≤ S.card := by omega
  let J := S.biUnion (fun A => inducedEdges G (A ∩ Q))
  have heC : C = inducedEdges G Q \ (J ∪ inducedEdges G (unpacked Q P)) := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hJI : J ⊆ I := by
        intro e he
        obtain ⟨A, ha, heA⟩ := mem_biUnion.mp he
        exact mem_biUnion.mpr ⟨A, ha, inducedEdges_mono inter_subset_left heA⟩
      constructor
      · intro he
        exact mem_sdiff.mpr ⟨(mem_sdiff.mp he).1, fun hf =>
          (mem_sdiff.mp he).2 (union_subset_union hJI Subset.rfl hf)⟩
      · intro he
        obtain ⟨hQe, he⟩ := mem_sdiff.mp he
        refine mem_sdiff.mpr ⟨hQe, fun hh => ?_⟩
        obtain ⟨hab, ha, hb⟩ := mem_inducedEdges.mp hQe
        rcases mem_union.mp hh with hh | hh
        · obtain ⟨A, hA, hAe⟩ := mem_biUnion.mp hh
          obtain ⟨_, haA, hbA⟩ := mem_inducedEdges.mp hAe
          exact he (mem_union_left _ (mem_biUnion.mpr ⟨A, hA,
            mem_inducedEdges.mpr ⟨hab, mem_inter.mpr ⟨haA, ha⟩, mem_inter.mpr ⟨hbA, hb⟩⟩⟩))
        · exact he (mem_union_right _ hh)
  have hsub : J ∪ inducedEdges G (unpacked Q P) ⊆ inducedEdges G Q := by
    apply union_subset _ (inducedEdges_mono sdiff_subset)
    intro e he
    obtain ⟨A, _, hAe⟩ := mem_biUnion.mp he
    exact inducedEdges_mono inter_subset_right hAe
  have hcnt := card_sdiff_add_card_eq_card hsub
  rw [← heC, show (inducedEdges G Q).card = 6 by
    change edgeCount G Q = 6
    rw [edgeCount_clique hQ.1, hQ.2]; decide] at hcnt
  have hcross := card_union_le J (inducedEdges G (unpacked Q P))
  have hJ := card_biUnion_le (s := S) (t := fun A => inducedEdges G (A ∩ Q))
  change J.card ≤ _ at hJ
  have hV : ∑ A ∈ S, (A ∩ Q).card = (covered P ∩ Q).card := by
    have he : S.biUnion (fun A => A ∩ Q) = covered P ∩ Q := by
      ext v
      simp only [mem_biUnion, mem_inter, mem_covered]
      constructor
      · rintro ⟨A, ha, hvA, hvQ⟩
        exact ⟨⟨A, hsP ha, hvA⟩, hvQ⟩
      · rintro ⟨⟨A, ha, hvA⟩, hvQ⟩
        exact ⟨A, mem_filter.mpr ⟨ha, ⟨v, mem_inter.mpr ⟨hvA, hvQ⟩⟩⟩, hvA, hvQ⟩
    rw [← he, card_biUnion]
    intro A hA E hE hne
    exact (hP.1.disjoint A (hsP hA) E (hsP hE) hne).mono inter_subset_left inter_subset_left
  have hweight : ∀ A ∈ S, 2 * (inducedEdges G (A ∩ Q)).card + 3 ≤ 3 * (A ∩ Q).card := by
    intro A hA
    have hlo := card_pos.mpr (mem_filter.mp hA).2
    have hhi : (A ∩ Q).card ≤ 3 := by
      have hs := card_le_card (inter_subset_right (s₁ := A) (s₂ := Q))
      by_contra hn
      have he := eq_of_subset_of_card_le (inter_subset_right (s₁ := A) (s₂ := Q))
        (show Q.card ≤ (A ∩ Q).card by have := hQ.2; omega)
      have hQA : Q ⊆ A := he ▸ inter_subset_left
      have hc := (hP.1.blocks A (hsP hA)).2
      have e := eq_of_subset_of_card_le hQA (show A.card ≤ Q.card by rw [hc, hQ.2])
      exact hneQ (e.symm ▸ hsP hA)
    change 2 * edgeCount G (A ∩ Q) + 3 ≤ _
    rw [edgeCount_clique (hQ.1.sub inter_subset_right)]
    interval_cases n : (A ∩ Q).card <;> decide
  have hweighted := sum_le_sum hweight
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const_nat (fun _ _ => rfl), hV] at hweighted
  have hunpacked : 2 * (inducedEdges G (unpacked Q P)).card ≤ 3 * (unpacked Q P).card := by
    change 2 * edgeCount G (unpacked Q P) ≤ _
    rw [edgeCount_clique (hQ.1.sub (show unpacked Q P ⊆ Q from sdiff_subset))]
    have hh := card_le_card (sdiff_subset (s := Q) (t := covered P))
    rw [hQ.2] at hh
    change (unpacked Q P).card ≤ 4 at hh
    interval_cases n : (unpacked Q P).card <;> decide
  have ht := card_sdiff_add_card_inter Q (covered P)
  rw [inter_comm Q, hQ.2] at ht
  change (unpacked Q P).card + _ = _ at ht
  have := card_pos.mpr hs
  omega


private lemma Packing.union_of_compatible {Y : Finset V} {P Q : Finset (Finset V)}
    (hP : Packing G Y P) (hQ : Packing G Y Q)
    (h : ∀ A ∈ P, ∀ B ∈ Q, A ≠ B → Disjoint A B) : Packing G Y (P ∪ Q) := by
  refine Packing.mk (fun A hA => (mem_union.mp hA).elim (hP.blocks A) (hQ.blocks A))
    (fun A hA => (mem_union.mp hA).elim (hP.inside A) (hQ.inside A)) ?_
  intro A hA B hB hAB
  rcases mem_union.mp hA with ha | ha <;> rcases mem_union.mp hB with hb | hb
  · exact hP.disjoint A ha B hb hAB
  · exact h A ha B hb hAB
  · exact (h B hb A ha hAB.symm).symm
  · exact hQ.disjoint A ha B hb hAB

private lemma compatible_gain {Y : Finset V} {P Q : Finset (Finset V)} (hQ : Feasible G Y Q) :
    packValue G Y P ≤ packValue G Y (P ∪ Q) := by
  let S := Q \ P
  have hs : S ⊆ Q := sdiff_subset
  have haux : P ∪ S = P ∪ Q := by
    ext A
    simp only [S, mem_union, mem_sdiff]
    tauto
  have hfree : unpacked Y P ⊆ unpacked Y (Q \ S) := by
    apply unpacked_anti
    intro A hA
    by_contra hn
    exact (mem_sdiff.mp hA).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hA).1, hn⟩)
  have h := card_le_card (edge_subtract_mono (G := G) hfree (covered S))
  rw [← sdiff_unpacked, ← unpacked_without hs, haux] at h
  have hh := h.trans (hQ.drop_loss hs)
  have hdiff := card_sdiff_add_card_eq_card (inducedEdges_mono (G := G)
    (unpacked_anti (Y := Y) (subset_union_left (s₁ := P) (s₂ := Q))))
  change (inducedEdges G (unpacked Y P) \ inducedEdges G (unpacked Y (P ∪ Q))).card +
    (inducedEdges G (unpacked Y (P ∪ Q))).card = (inducedEdges G (unpacked Y P)).card at hdiff
  have hsize := card_sdiff_add_card_inter Q P
  have hsize' := card_union_add_card_inter P Q
  rw [inter_comm P Q] at hsize'
  change S.card + _ = _ at hsize
  unfold packValue edgeCount
  omega

/-- The inclusion greatest maximizing packing, which also contains every feasible packing. -/
lemma exists_greatestPacking (Y : Finset V) :
    ∃ R, Packing G Y R ∧ packValue G Y R = alpha G Y ∧
      ∀ Q, Feasible G Y Q → Q ⊆ R := by
  let M := (packings G Y).filter fun P => packValue G Y P = alpha G Y
  obtain ⟨P, hp, he⟩ := exists_maximizingPacking (G := G) Y
  obtain ⟨R, hr, hmax⟩ := exists_max_image M Finset.card
    ⟨P, mem_filter.mpr ⟨mem_packings.mpr hp, he⟩⟩
  obtain ⟨hr, hre⟩ := mem_filter.mp hr
  have hR := mem_packings.mp hr
  refine ⟨R, hR, hre, fun Q hQ => ?_⟩
  have hPQ : Packing G Y (R ∪ Q) := hR.union_of_compatible hQ.1
    (fun A hA B hB hn => (feasible_of_maximizing hR hre).pack_isolated hA
      (hQ.1.blocks B hB) (hQ.1.inside B hB) hn.symm)
  have hval := compatible_gain hQ (P := R)
  rw [hre] at hval
  have hU := hmax (R ∪ Q)
    (mem_filter.mpr ⟨mem_packings.mpr hPQ, le_antisymm (packValue_le_alpha hPQ) hval⟩)
  have heq := eq_of_subset_of_card_le (subset_union_left (s₁ := R) (s₂ := Q)) hU
  exact heq ▸ subset_union_right

/-- The red packs indexed by the vertex set on which the potential is evaluated. -/
private def red (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) : Finset (Finset V) :=
  Classical.choose (exists_greatestPacking (G := G) Y)

private def ordinary (G : SimpleGraph V) [DecidableRel G.Adj] (Y : Finset V) :=
  unpacked Y (red G Y)


namespace State

end State

namespace Critical4

variable {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}

end Critical4

end

end BK

namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace State


/-- Orient a state so that the named side is on the left. -/
private def orient (s : State G) (right : Bool) : State G := if right then s.swap else s


end State

end

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj]

/-- A split of the graph left after deleting two vertices. -/
private structure PairSeparation (J : SimpleGraph V) (S : Finset V) (u v : V) (E D : Finset V) : Prop where
  ne : u ≠ v
  hu : u ∈ S
  hv : v ∈ S
  left_ne : E.Nonempty
  right_ne : D.Nonempty
  split : E ∪ D = (S.erase u).erase v
  disjoint : Disjoint E D
  noCross : Anticomplete J E D

namespace PairSeparation

variable {S E D : Finset V} {u v : V}

end PairSeparation

end

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace State

end State

end

end BK

namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace State


private def MarkIndexing.labelMarks {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    (i : RequiredLabel V) (right : Bool) : Finset V :=
  (M.marks right).filter fun v => ∃ slot, I.index v = MarkIndex.required i slot


end State

end

end BK

namespace BK.State

open Finset
open scoped Classical

noncomputable section

variable {V I : Type} [DecidableEq V] [DecidableEq I]

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

section Splice

variable {index : V → I}

end Splice


/-- Data certified at each full state of the fixed-marks component. -/
private def FullMarkedState (F : FirstFamily G) (H : Bool → Finset V) (M : MarkMatching G)
    (root base s : State G) : Prop :=
  s ∈ F.carrier ∧ HeldReach H root s ∧ Holds H s ∧ Holds M.marks s ∧
    MarkedReach H M base s ∧ s.vacancies = ∅


private def MarkedPotential (F : FirstFamily G) (H : Bool → Finset V) (M : MarkMatching G)
    (root base : State G) (b : Bool) (x : V) (D : Finset V) : Prop :=
  ∃ s, FullMarkedState F H M root base s ∧ x ∈ (s.orient b).left ∧
    (s.orient b).FreeLeft x ∧ (s.orient b).ReleasableLeft x ∧
    D = fiveClass G (insert x (nb G (s.orient b).right x))


section Balance

private def FirstFamily.balanceChoices (F : FirstFamily G) (H : Bool → Finset V) (M : MarkMatching G)
    (i : RequiredLabel V) : Finset V :=
  univ.filter fun v => UniversalIn (G := G) i.2 v ∧
    (∀ s ∈ F.carrier, s.SoleRequiredAt v i) ∧
    v ∉ H false ∪ H true ∧ v ∉ M.marks false ∪ M.marks true


private def MarkIndexing.balanceTerm {F : FirstFamily G} {M : MarkMatching G} (J : MarkIndexing F M)
    (H : Bool → Finset V) (s : State G) (i : RequiredLabel V) : ℤ :=
  max ((7 : ℤ) - i.2.card + (J.labelMarks i (!i.1)).card - (J.labelMarks i i.1).card +
    2 * (s.side (!i.1) ∩ F.balanceChoices H M i).card - (F.balanceChoices H M i).card) 0

private def MarkIndexing.balanceScore {F : FirstFamily G} {M : MarkMatching G} (J : MarkIndexing F M)
    (H : Bool → Finset V) (s : State G) : ℤ :=
  ∑ i ∈ univ.filter (fun i : RequiredLabel V => F.Active i.1 i.2), J.balanceTerm H s i



/-- A full state minimizes (8) in its fixed-marks component. -/
private def MarkIndexing.BalancedState {F : FirstFamily G} {M : MarkMatching G}
    (J : MarkIndexing F M) (H : Bool → Finset V) (root base s : State G) : Prop :=
  FullMarkedState F H M root base s ∧
    ∀ t, FullMarkedState F H M root base t → J.balanceScore H s ≤ J.balanceScore H t


end Balance

end

end BK.State

namespace BK

open Finset
open scoped Classical

noncomputable section

private def OreComposition {M N W : Type} (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
    (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W) : Prop :=
  A.Adj x y ∧ (∃ n ∈ S, B.Adj z n) ∧ (∃ n ∉ S, B.Adj z n) ∧
  (∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y)) ∧
  (∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n') ∧
  (∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔
    B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S))


private def FiveOre {U : Type} (J : SimpleGraph U) : Prop :=
  ∀ P : (W : Type) → SimpleGraph W → Prop,
    (∀ (W : Type) (K : SimpleGraph W), Nonempty (K ≃g (⊤ : SimpleGraph (Fin 5))) → P W K) →
    (∀ (M N W : Type) (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
      (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W),
      P M A → P N B → OreComposition A B K x y z S e → P W K) →
    P U J

/-- Theorem 6 of Kostochka–Yancey for k = 5 and y₅ = 4, as assumed in R3.H1. -/
private def DensityH1 : Prop :=
  ∀ (U : Type) [Fintype U] (J : SimpleGraph U),
    ¬ J.Colorable 4 → (∀ T : J.Subgraph, T ≠ ⊤ → T.coe.Colorable 4) →
    ¬ FiveOre J → 18 * Fintype.card U ≤ 8 * J.edgeSet.ncard + 4


variable {U : Type} [Fintype U] [DecidableEq U] (J : SimpleGraph U) [DecidableRel J.Adj]



/-- The side of a separating pair occupied by a detachable four-clique. -/
private structure Detachable (S : Finset U) (u v : U) (E D : Finset U) : Prop where
  sep : PairSeparation J S u v E D
  clique : Clq J D
  four : D.card = 4

namespace Detachable

variable {J} {S E D : Finset U} {u v : U}

end Detachable

private def DetachableEndpoint (S : Finset U) (v : U) : Prop :=
  ∃ w E D, Detachable J S v w E D


end

end BK

namespace BK

open Finset

private inductive OreForm
  | complete | o5 | doubleSame | doubleDifferent | exceptional
  | cycleAll | cycleOne | triangle
  deriving DecidableEq, Repr

namespace OreForm

private def size : OreForm → Nat
  | .complete => 5
  | .o5 => 9
  | .doubleSame | .doubleDifferent | .exceptional => 13
  | .cycleAll | .cycleOne | .triangle => 17



private def cliqueEdges (vs : List Nat) : List (Nat × Nat) :=
  vs.flatMap fun v => vs.filterMap fun w => if v < w then some (v,w) else none

private def splitEdges (k : Nat) (between : List (Nat × Nat)) (rest : List (List Nat)) :
    List (Nat × Nat) :=
  between ++ (List.range k).flatMap (fun i =>
    let t := (List.range 3).map fun j => 2*k + 3*i + j
    cliqueEdges t ++ t.flatMap (fun v => [(2*i,v),(2*i+1,v)])) ++
  cliqueEdges ((List.range rest.length).map fun r => 5*k+r) ++
  rest.zipIdx.flatMap fun (hs,r) => hs.map fun h => (h,5*k+r)

private def edges : OreForm → List (Nat × Nat)
  | .complete => cliqueEdges [0,1,2,3,4]
  | .o5 => splitEdges 1 [] [[0],[0],[1],[1]]
  | .doubleSame => splitEdges 2 [(0,2)] [[0,2],[1,3],[1,3]]
  | .doubleDifferent => splitEdges 2 [(0,2)] [[0,3],[1,2],[1,3]]
  | .exceptional =>
    [(0,2),(1,3),(11,12),(11,0),(12,1)] ++ cliqueEdges [4,5,6] ++
    [(4,0),(4,1),(5,0),(5,1),(6,0),(6,1)] ++ cliqueEdges [7,8,9,10] ++
    [(7,2),(8,2),(9,3),(10,3),(11,2),(11,3),(12,2),(12,3)]
  | .cycleAll => splitEdges 3 [(0,2),(3,4),(5,1)] [[0,3,5],[1,2,4]]
  | .cycleOne => splitEdges 3 [(0,2),(3,4),(5,1)] [[0,2,5],[1,3,4]]
  | .triangle => splitEdges 3 [(0,2),(0,4),(2,4)] [[1,3,5],[1,3,5]]

/-- Bit masks used to evaluate adjacency in the finite checks. -/
private def adjRows : OreForm → Array Nat
  | .complete => #[30, 29, 27, 23, 15]
  | .o5 => #[124, 412, 27, 23, 15, 449, 417, 354, 226]
  | .doubleSame => #[1140, 6256, 1921, 7040, 99, 83, 51, 780, 652, 396, 6149, 5130, 3082]
  | .doubleDifferent => #[1140, 6256, 2945, 6016, 99, 83, 51, 780, 652, 396, 6153, 5126, 3082]
  | .exceptional => #[2164, 4216, 6529, 7682, 99, 83, 51, 1796, 1668, 1416, 904, 4109, 2062]
  | .cycleAll => #[33220, 66016, 69121, 36368, 94216, 61442, 387, 323, 195, 3084, 2572, 1548, 24624, 20528, 12336, 65577, 32790]
  | .cycleOne => #[33220, 66016, 36353, 69136, 94216, 61442, 387, 323, 195, 3084, 2572, 1548, 24624, 20528, 12336, 65573, 32794]
  | .triangle => #[468, 98752, 3601, 101888, 28677, 126976, 387, 323, 195, 3084, 2572, 1548, 24624, 20528, 12336, 65578, 32810]

private def adjacent (s : OreForm) (a b : Nat) : Bool :=
  (s.adjRows[a]?.getD 0).testBit b

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma adjacent_iff (s : OreForm) (a b : Fin s.size) :
    s.adjacent a b = true ↔ (a.val,b.val) ∈ s.edges ∨ (b.val,a.val) ∈ s.edges := by
  revert a b
  cases s <;> decide +kernel

private def graph (s : OreForm) : SimpleGraph (Fin s.size) where
  Adj a b := s.adjacent a b = true
  symm := ⟨by
    intro a b
    rw [adjacent_iff, adjacent_iff, or_comm]
    exact id⟩
  loopless := ⟨by revert s; intro s; cases s <;> decide +kernel⟩


end OreForm

namespace OreForm

end OreForm

end BK

namespace BK
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

private abbrev o5Graph : SimpleGraph (Fin 9) := OreForm.graph .o5



/-- A copy of `O₅` in the graph `J` with vertex set `S`. -/
private structure O5Copy (J : SimpleGraph V) (S : Finset V) where
  vertices : Fin 9 ↪ V
  vertexSet : univ.map vertices = S
  adj : ∀ i j, J.Adj (vertices i) (vertices j) ↔ o5Graph.Adj i j

namespace O5Copy

variable {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}

end O5Copy

section Reduced

variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A vertex set inducing `O₅` with no edges to the rest of the ordinary graph. -/
private def IsolatedO5 (G : SimpleGraph V) [DecidableRel G.Adj] (Y S : Finset V) : Prop :=
  S ⊆ ordinary G Y ∧ Nonempty (O5Copy G S) ∧
    ∀ u ∈ S, ∀ v ∈ ordinary G Y \ S, ¬ G.Adj u v

private noncomputable def isolatedO5Count (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) : Nat := by
  classical
  exact (univ.filter (IsolatedO5 G Y)).card

/-- The first objective in (11). -/
private noncomputable def State.isolatedO5Total (s : State G) : Nat :=
  isolatedO5Count G s.left + isolatedO5Count G s.right

/-- The second objective in (11). -/
private noncomputable def State.redTotal (s : State G) : Nat :=
  (red G s.left).card + (red G s.right).card

namespace State

/-- Reduced states minimize the two objectives successively among balanced states. -/
private def MarkIndexing.ReducedState {F : FirstFamily G} {M : MarkMatching G}
    (J : MarkIndexing F M) (H : Bool → Finset V) (root base s : State G) : Prop :=
  J.BalancedState H root base s ∧
    (∀ t, J.BalancedState H root base t → s.isolatedO5Total ≤ t.isolatedO5Total) ∧
    ∀ t, J.BalancedState H root base t → t.isolatedO5Total = s.isolatedO5Total →
      s.redTotal ≤ t.redTotal


end State

end Reduced

end BK

namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V}

end BK

namespace BK
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]

end BK

namespace BK
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

end BK

namespace BK

open Finset
open scoped BigOperators Classical

variable {α : Type} [DecidableEq α]

section Representatives

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end Representatives
end BK

namespace BK

open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end BK

namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]

end BK

namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

namespace ExposureShape

variable {T I P R : Finset V} {x y z : V}

end ExposureShape

end BK

namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]

end BK

namespace BK

open Finset State

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]

end BK

namespace BK

open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace DeletionPair

variable {Z C C' : Finset V} {x y : V}

end DeletionPair

end BK

namespace BK

open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end BK

namespace BK

open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end BK

namespace BK

open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end BK

namespace BK

open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace O5Copy

end O5Copy

namespace O5Dynamics


end O5Dynamics

private def State.MarkIndexing.FullSupportGeometry {F : FirstFamily G} {M : MarkMatching G}
    (_ : MarkIndexing F M) (H : Bool → Finset V) (root base : State G) : Prop :=
  (∀ s, FullMarkedState F H M root base s → ∀ b, (s.orient b).SharesSupport) ∧
  ∀ (b : Bool) (x y : V) (C D : Finset V), x ≠ y →
    MarkedPotential F H M root base b x C → MarkedPotential F H M root base b y D →
    (G.Adj x y ↔ C = D)


end BK

namespace BK

open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]

end BK

namespace BK


private class HasOreCatalog : Prop where
  classify : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
    ( ∀ P : (W : Type) → SimpleGraph W → Prop, (∀ (W : Type) (K : SimpleGraph W), Nonempty (K ≃g (⊤ : SimpleGraph (Fin 5))) → P W K) → (∀ (M N W : Type) (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W) (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W), P M A → P N B → A.Adj x y → (∃ n ∈ S, B.Adj z n) → (∃ n ∉ S, B.Adj z n) → (∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y)) → (∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n') → (∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔ B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S)) → P W K) → P W K ) →
    (∀ v, K.degree v ≤ 5) →
    (∀ a b c, K.degree a = 5 → K.degree b = 5 → K.degree c = 5 →
      a ≠ c → K.Adj a b → K.Adj b c → K.Adj a c) →
    ∃ rows ∈ ([#[30,29,27,23,15],
      #[124,412,27,23,15,449,417,354,226],
      #[1140,6256,1921,7040,99,83,51,780,652,396,6149,5130,3082],
      #[1140,6256,2945,6016,99,83,51,780,652,396,6153,5126,3082],
      #[2164,4216,6529,7682,99,83,51,1796,1668,1416,904,4109,2062],
      #[33220,66016,69121,36368,94216,61442,387,323,195,3084,2572,1548,24624,20528,12336,65577,32790],
      #[33220,66016,36353,69136,94216,61442,387,323,195,3084,2572,1548,24624,20528,12336,65573,32794],
      #[468,98752,3601,101888,28677,126976,387,323,195,3084,2572,1548,24624,20528,12336,65578,32810]] : List (Array Nat)),
      ∃ e : W ≃ Fin rows.size,
        ∀ a b, K.Adj a b ↔ ((rows[(e a).val]?).getD 0).testBit (e b).val = true

end BK

namespace BK

open Finset State

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]


private noncomputable def State.releasableTotal (s : State G) : ℕ :=
  s.releasables.card + s.swap.releasables.card

private def State.MarkIndexing.OptimalState {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) (H : Bool → Finset V) (root base s : State G) : Prop :=
  I.ReducedState H root base s ∧
    ∀ t, I.ReducedState H root base t → t.releasableTotal ≤ s.releasableTotal

/-- The witness and shared-support conditions for a directed move. -/
private def State.MoveWitness (s : State G) (x : V) : Prop :=
  ∃ J : SimpleGraph V, ∃ _ : DecidableRel J.Adj, ∃ S : Finset V,
    Critical4 J S ∧ J ≤ G ∧ S ⊆ s.left ∧ x ∈ S ∧ (nb J S x).card = 5 ∧
      (¬ DetachableEndpoint J S x ∨ Nonempty (O5Copy J S))

private def State.MarkIndexing.DirectedMove {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) (H : Bool → Finset V) (root base s t : State G) (x y : V) : Prop :=
  I.OptimalState H root base s ∧ I.BalancedState H root base t ∧
    s.DirectReplacement t x y ∧ y ∈ nb G s.right x ∧ s.MoveWitness x ∧
    ∃ b ∈ s.releasables.erase x, nb G s.right b = nb G s.right x



/-- The carrier of a group includes the releasables and their support. -/
private noncomputable def State.groupCarrier (s : State G) (Q : Finset V) : Finset V :=
  s.group Q ∪ Q



private def State.OreWitness (s : State G) : Prop :=
  ∃ J : SimpleGraph V, ∃ _ : DecidableRel J.Adj, ∃ S : Finset V,
    J ≤ G ∧ S ⊆ s.left ∧ Critical4 J S ∧ FiveOre (J.induce (S : Set V))

section MoveReach

variable {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    (H : Bool → Finset V) (root base : State G)

private def State.MarkIndexing.MoveStep (s t : State G) : Prop :=
  ∃ x y, I.DirectedMove H root base s t x y

private abbrev State.MarkIndexing.MoveReach :=
  Relation.ReflTransGen (I.MoveStep H root base)

private noncomputable def State.MarkIndexing.usableGroups (s : State G) : Finset (Finset V) := by
  classical
  exact univ.filter fun U => ∃ a t x y, I.MoveReach H root base s a ∧
    I.DirectedMove H root base a t x y ∧ U = a.groupCarrier (nb G a.right x)


end MoveReach

end BK

namespace BKMoveModel
export BK (O5Copy.mk O5Copy.vertices O5Copy.vertexSet O5Copy.adj OreForm.o5 Detachable.mk Detachable.sep Detachable.clique Detachable.four PairSeparation.mk PairSeparation.ne PairSeparation.hu PairSeparation.hv PairSeparation.left_ne PairSeparation.right_ne PairSeparation.split PairSeparation.disjoint PairSeparation.noCross DensityH1 Detachable DetachableEndpoint Feasible FiveOre HasOreCatalog IsolatedO5 O5Copy OreComposition OreForm PairSeparation isolatedO5Count o5Graph ordinary red)
end BKMoveModel

namespace BK
export BKMoveModel (O5Copy.mk O5Copy.vertices O5Copy.vertexSet O5Copy.adj OreForm.o5 Detachable.mk Detachable.sep Detachable.clique Detachable.four PairSeparation.mk PairSeparation.ne PairSeparation.hu PairSeparation.hv PairSeparation.left_ne PairSeparation.right_ne PairSeparation.split PairSeparation.disjoint PairSeparation.noCross DensityH1 Detachable DetachableEndpoint Feasible FiveOre HasOreCatalog IsolatedO5 O5Copy OreComposition OreForm PairSeparation isolatedO5Count o5Graph ordinary red)
end BK

namespace BKMoveModel.OreForm
export BK.OreForm (adjRows adjacent cliqueEdges edges graph size splitEdges)
end BKMoveModel.OreForm

namespace BK.OreForm
export BKMoveModel.OreForm (adjRows adjacent cliqueEdges edges graph size splitEdges)
end BK.OreForm

namespace BKMoveModel.State
export BK.State (FullMarkedState MarkedPotential MoveWitness OreWitness groupCarrier isolatedO5Total orient redTotal releasableTotal)
end BKMoveModel.State

namespace BK.State
export BKMoveModel.State (FullMarkedState MarkedPotential MoveWitness OreWitness groupCarrier isolatedO5Total orient redTotal releasableTotal)
end BK.State

namespace BKMoveModel.State.FirstFamily
export BK.State.FirstFamily (balanceChoices)
end BKMoveModel.State.FirstFamily

namespace BK.State.FirstFamily
export BKMoveModel.State.FirstFamily (balanceChoices)
end BK.State.FirstFamily

namespace BKMoveModel.State.MarkIndexing
export BK.State.MarkIndexing (BalancedState DirectedMove FullSupportGeometry MoveReach MoveStep OptimalState ReducedState balanceScore balanceTerm labelMarks usableGroups)
end BKMoveModel.State.MarkIndexing

namespace BK.State.MarkIndexing
export BKMoveModel.State.MarkIndexing (BalancedState DirectedMove FullSupportGeometry MoveReach MoveStep OptimalState ReducedState balanceScore balanceTerm labelMarks usableGroups)
end BK.State.MarkIndexing

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

open Finset BK BK.State
open scoped Classical

/-- Insert the new marked edge using the full-state witnesses for both potential vertices. -/
private def PotentialInsertion {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {F : FirstFamily G} {M M' : MarkMatching G}
    (I : MarkIndexing F M) (I' : MarkIndexing F M')
    (hbal : M.Balanced I.index) (hbal' : M'.Balanced I'.index)
    {H : Bool → Finset V} (ha : F.Anchors H) (hmax : F.MaximalTips H)
    {root s t : State G} (hs : s ∈ F.carrier) (ht : t ∈ F.carrier) (hreach : HeldReach H root s)
    (hH : Holds H s) (hM : Holds M.marks s)
    (hsf : s.vacancies = ∅) (htf : t.vacancies = ∅)
    (right : Bool) {x g : V} (hx : x ∈ (s.orient right).left) (hg : g ∈ (t.orient right).left)
    (hxf : (s.orient right).FreeLeft x) (hgf : (t.orient right).FreeLeft g)
    (hxr : (s.orient right).ReleasableLeft x) (hgr : (t.orient right).ReleasableLeft g)
    (hAdj : G.Adj x g) (hn : fiveClass G (insert x (nb G (s.orient right).right x)) ≠
      fiveClass G (insert g (nb G (t.orient right).right g)))
    (hleft : M'.marks right ⊆ insert g (M.marks right))
    (hright : M'.marks (!right) ⊆ insert x (M.marks (!right)))
    (hdisj : Disjoint (M'.marks false ∪ M'.marks true) (H false ∪ H true)),
    I'.Admissible H root

/-- Optional-support mover branch of Lemma 5.4. -/
private def OptionalMover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {F : FirstFamily G} {M M' : MarkMatching G}
    (I : MarkIndexing F M) (I' : MarkIndexing F M')
    (hbal : M.Balanced I.index) (hbal' : M'.Balanced I'.index)
    {H : Bool → Finset V} (ha : F.Anchors H)
    {root s : State G} (hs : s ∈ F.carrier) (hreach : HeldReach H root s)
    (hH : Holds H s) (hM : Holds M.marks s) (hfull : s.vacancies = ∅)
    (right : Bool) {g x : V} (hx : x ∈ (s.orient right).left)
    (hr : (s.orient right).ReleasableLeft x)
    (hopt : (s.orient right).swap.OptionalLeft
      (fiveClass G (insert x (nb G (s.orient right).right x))))
    (hAdj : G.Adj x g) (hn : ¬ ∃ K, Five G K ∧ x ∈ K ∧ g ∈ K)
    (hleft : M'.marks right ⊆ insert g (M.marks right))
    (hright : M'.marks (!right) ⊆ insert x (M.marks (!right)))
    (hdisj : Disjoint (M'.marks false ∪ M'.marks true) (H false ∪ H true)),
    I'.Admissible H root

/-- Paired-mover branch of Lemma 5.4. -/
private def PairedMover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {F : FirstFamily G} {M M' : MarkMatching G}
    (I' : MarkIndexing F M') (hbal' : M'.Balanced I'.index)
    {H : Bool → Finset V} (ha : F.Anchors H)
    {root s : State G} (hs : s ∈ F.carrier) (hreach : HeldReach H root s)
    (hH : Holds H s) (hM : Holds M.marks s) (hfull : s.vacancies = ∅)
    {C D : Finset V} (hp : F.PairedIndex C D) (right : Bool) {g x : V}
    (hx : x ∈ s.side right) (hxU : UniversalIn (G := G) (C ∪ D) x)
    (hr : (s.orient right).ReleasableLeft x)
    (hAdj : G.Adj x g) (hn : ¬ ∃ K, Five G K ∧ x ∈ K ∧ g ∈ K)
    (hxM' : x ∈ M'.marks (!right)) (hgi : I'.index g ≠ MarkIndex.paired C D)
    (hleft : M'.marks right ⊆ insert g (M.marks right))
    (hright : M'.marks (!right) ⊆ insert x (M.marks (!right)))
    (hdisj : Disjoint (M'.marks false ∪ M'.marks true) (H false ∪ H true)),
    I'.Admissible H root

/-- Free-mover branch of Lemma 5.4. -/
private def FreeMover {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {F : FirstFamily G} {M M' : MarkMatching G}
    (I : MarkIndexing F M) (I' : MarkIndexing F M')
    (hbal : M.Balanced I.index) (hbal' : M'.Balanced I'.index)
    {H : Bool → Finset V} (ha : F.Anchors H) (hmax : F.MaximalTips H)
    {root s : State G} (hs : s ∈ F.carrier) (hreach : HeldReach H root s)
    (hH : Holds H s) (hM : Holds M.marks s) (hfull : s.vacancies = ∅)
    (right : Bool) {g x : V} (hx : x ∈ (s.orient right).left)
    (hf : (s.orient right).FreeLeft x) (hr : (s.orient right).ReleasableLeft x)
    (hAdj : G.Adj x g) (hn : ¬ ∃ K, Five G K ∧ x ∈ K ∧ g ∈ K)
    (hleft : M'.marks right ⊆ insert g (M.marks right))
    (hright : M'.marks (!right) ⊆ insert x (M.marks (!right)))
    (hdisj : Disjoint (M'.marks false ∪ M'.marks true) (H false ∪ H true)),
    I'.Admissible H root


/-- Every eligible endpoint has an index, and the two marked endpoints have distinct indices. -/
private def RequiredNeighbor {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (F : FirstFamily G) {s : State G}, s ∈ F.carrier → s.vacancies = ∅ →
  ∀ b : Bool, let a := s.orient b
  ∀ {x z}, x ∈ a.left → z ∈ a.left → a.ReleasableLeft x → a.ReleasableLeft z →
  G.Adj x z → nb G a.right x ≠ nb G a.right z → ¬ a.FreeLeft x →
  ¬ a.swap.OptionalLeft (fiveClass G (insert x (nb G a.right x))) →
  ∃ C D, F.PairedIndex C D ∧ UniversalIn (G := G) (C ∪ D) x

private def IndexConsequences {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (F : FirstFamily G) {s : State G}, s ∈ F.carrier → s.vacancies = ∅ →
    ∀ b : Bool, let a := s.orient b
    ∀ {x z}, x ∈ a.left → z ∈ a.left → a.ReleasableLeft x → a.ReleasableLeft z →
    G.Adj x z → nb G a.right x ≠ nb G a.right z →
    (∀ (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D)) {H : Bool → Finset V},
      F.Anchors H → F.MaximalTips H → Holds H s → ∃ k, ValidMarkIndex F split x k) ∧
    (∀ {M : MarkMatching G} (I : MarkIndexing F M), x ∈ M.marks false ∪ M.marks true →
      z ∈ M.marks false ∪ M.marks true → I.index x ≠ I.index z)

private def ReleasableSeparation {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {s : State G}, s.Primary → s.vacancies = ∅ →
    ∀ {x z}, x ∈ s.left → z ∈ s.left → s.ReleasableLeft x → s.ReleasableLeft z →
    nb G s.right x ≠ nb G s.right z → ¬ ∃ K, Five G K ∧ x ∈ K ∧ z ∈ K

private def UniversalPairedIndex {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) {C D : Finset V}, F.PairedIndex C D →
    ∀ {v : V}, UniversalIn (G := G) (C ∪ D) v →
    v ∈ M.marks false ∪ M.marks true → I.index v = MarkIndex.paired C D

private def PairedExhaustion {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (F : FirstFamily G)
    {C D : Finset V} (hp : F.PairedIndex C D) {s : State G} (hs : s ∈ F.carrier),
    (s.left ∩ C).card = 4 ∧ (s.right ∩ D).card = 4 ∧
    (s.left ∩ C) ∪ (s.right ∩ D) = C ∪ D ∧
    LabelledPack (G := G) s.left (s.left ∩ C) C ∧
    LabelledPack (G := G) s.right (s.right ∩ D) D

private def PotentialSeparation {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (F : FirstFamily G)
    {s t : State G} (hs : s ∈ F.carrier) (ht : t ∈ F.carrier)
    (hsf : s.vacancies = ∅) (htf : t.vacancies = ∅)
    {x z : V} (hx : x ∈ s.left) (hz : z ∈ t.left)
    (hfx : s.FreeLeft x) (hfz : t.FreeLeft z)
    (hrx : s.ReleasableLeft x) (hrz : t.ReleasableLeft z)
    (hneq : fiveClass G (insert x (nb G s.right x)) ≠ fiveClass G (insert z (nb G t.right z))),
    ¬ ∃ K, Five G K ∧ x ∈ K ∧ z ∈ K

private def PotentialFacts {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  (∀ (F : FirstFamily G)
    {H : Bool → Finset V} (ha : F.Anchors H) (hmax : F.MaximalTips H)
    {s t : State G} (hs : s ∈ F.carrier) (ht : t ∈ F.carrier)
    (hsH : Holds H s) (htH : Holds H t) (hsf : s.vacancies = ∅) (htf : t.vacancies = ∅)
    (right : Bool) {x y : V} (hx : x ∈ (s.orient right).left) (hy : y ∈ (t.orient right).left)
    (hxf : (s.orient right).FreeLeft x) (hyf : (t.orient right).FreeLeft y)
    (hxr : (s.orient right).ReleasableLeft x) (hyr : (t.orient right).ReleasableLeft y)
    (hxy : x ≠ y)
    (he : fiveClass G (insert x (nb G (s.orient right).right x)) =
      fiveClass G (insert y (nb G (t.orient right).right y))),
    G.Adj x y) ∧
  (∀ (F : FirstFamily G)
    (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D))
    {H : Bool → Finset V} (ha : F.Anchors H) (hmax : F.MaximalTips H)
    {s : State G} (hs : s ∈ F.carrier) (hH : Holds H s) (hf : s.vacancies = ∅)
    (right : Bool) {x : V} (hx : x ∈ (s.orient right).left)
    (hfree : (s.orient right).FreeLeft x) (hr : (s.orient right).ReleasableLeft x),
    ∃ k, ValidMarkIndex F split x k)

private def GroupContacts {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hGroup : 2 ≤ (s.group (nb G s.right x)).card)
    {A : Finset V} (hA : A ⊆ s.group (nb G s.right x))
    (h5 : ∀ v ∈ A, (nb J S v).card = 5),
    let P := s.group (nb G s.right x)
    2 ≤ P.card ∧ P.card ≤ (s.supportClass x).card - 4 ∧
      (s.supportClass x).card - 4 ≤ 4 ∧ contacts G P (s.left \ S) ≤ P.card - A.card

private def DensityPremise : Prop :=
  let SG:=SimpleGraph.{0}
  let O (W:Type)(K:SG W):=
  ∀ P:(W:Type)→SG W→Prop,(∀ W (K:SG W),Nonempty (K ≃g (⊤:SG (Fin 5)))→P W K)→(∀ M N W (A:SG M)(B:SG N)(K:SG W)(x y:M)(z:N)(S:Set N)(e:M ⊕ {n:N//n≠z} ≃ W),P M A→P N B→A.Adj x y→(∃ n∈S,B.Adj z n)→(∃ n∉S,B.Adj z n)→(∀ m m',K.Adj (e (.inl m)) (e (.inl m'))↔A.Adj m m'∧s(m,m')≠s(x,y))→(∀ n n',K.Adj (e (.inr n)) (e (.inr n'))↔B.Adj n n')→(∀ m n,K.Adj (e (.inl m)) (e (.inr n))↔B.Adj z n∧(m=x∧↑n∈S∨m=y∧↑n∉S))→P W K)→P W K;
  ∀ U [Fintype U](J:SG U),
  ¬ J.Colorable 4→(∀ T:J.Subgraph,T≠⊤→T.coe.Colorable 4)→
  ¬ O U J→18*Fintype.card U≤8*J.edgeSet.ncard+4

private def PacketExclusion {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {P D C : Finset V} {x z : V} (hPD : P ⊆ D) (hx : x ∈ D) (hxP : x ∉ P)
    (hz : z ∈ C) (hPacket : s.Packet C) (hxz : G.Adj x z)
    (hQualified : (nb G D z).card ≤ P.card)
    (hShare : s.SharesSupport)
    (hTrial : ∀ v ∈ P, ∃ t, s.DirectReplacement t v x ∧ x ∈ nb G s.right v ∧ t.SharesSupport)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left),
    Disjoint C S

private def NonfreeGroupGeometry {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {s : State G} (hs : s.Primary)
    (hFull : s.vacancies = ∅) {x : V} (hx : x ∈ s.releasables)
    (hnFree : ¬ s.FreeLeft x) (hSix : 6 ≤ (s.supportClass x).card),
    let D := s.supportClass x
    let Q := nb G s.right x
    UniversalIn (G := G) D x ∧
      ((D.card = 8 ∧ ¬ s.OptionalLeft D ∧
        ∀ z ∈ s.group Q, ¬ s.FreeLeft z) ∨
        (D.card = 6 ∧ ∃ y ∈ Q, ∃ R,
          LabelledPack (G := G) s.left R (insert y R) ∧ x ∈ R ∧
          (insert y R) ∩ D = {x,y} ∧
          insert x (nb G univ x) = insert y (nb G univ y)))

private def GroupGeometry {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hP : 2 ≤ (s.group (nb G s.right x)).card),
    let Q := nb G s.right x
    let P := s.group Q
    let D := s.supportClass x
    Clq G P ∧ P ⊆ S ∧ s.right ∩ D = Q ∧ P.card + 4 ≤ D.card ∧
      D.card ≤ 8 ∧ ∃ A ⊆ D, Clq G A ∧ A.card = 6

private def PotentialUniversality {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ (F : FirstFamily G)
    {H : Bool → Finset V} (ha : F.Anchors H) (hmax : F.MaximalTips H)
    {s : State G} (hs : s ∈ F.carrier) (hH : Holds H s) (hfull : s.vacancies = ∅)
    (right : Bool) {x : V} (hx : x ∈ (s.orient right).left) (hf : (s.orient right).FreeLeft x)
    (hr : (s.orient right).ReleasableLeft x),
    let Q := nb G (s.orient right).right x
    let C := fiveClass G (insert x Q)
    UniversalIn (G := G) C x ∧ ∀ y ∈ Q, y ∉ H (!right) → UniversalIn (G := G) C y

private def ReservedTriangle {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    (hFull : s.vacancies = ∅) (hShare : s.SharesSupport)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hnFree : ¬ s.FreeLeft x) (hSix : (s.supportClass x).card = 6),
    ∃ T, T.card = 3 ∧ Clq J T ∧ T ⊆ (S.filter (fun v => (nb J S v).card = 4)) ∧
      (∀ v ∈ T, ¬ s.ReleasableLeft v) ∧ ∀ v ∈ T, J.Adj x v

private def Preservation {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ [HasOreCatalog] (h1 : DensityH1) (hG : Host G)
    {J : SimpleGraph V} [DecidableRel J.Adj]
    {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {root base s t : State G} (hAd : I.Admissible H root)
    (hGeom : I.FullSupportGeometry H root base)
    (hs : I.ReducedState H root base s) (ht : I.BalancedState H root base t)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x y : V} (hx : x ∈ S) (h5 : (nb J S x).card = 5)
    (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x)
    (hContact : ∃ v ∈ (ordinary G s.left).erase x, G.Adj y v),
    I.ReducedState H root base t ∧ red G t.left = red G s.left

private def DirectedPreservation {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ [HasOreCatalog] (h1 : DensityH1) (hG : Host G)
    {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {root base s t : State G} (hAd : I.Admissible H root)
    (hGeom : I.FullSupportGeometry H root base) {x y : V}
    (hm : I.DirectedMove H root base s t x y),
    I.OptimalState H root base t ∧
      ordinary G t.left = insert y ((ordinary G s.left).erase x) ∧
      t.releasables = insert y (s.releasables.erase x) ∧
      t.swap.releasables = s.swap.releasables

private def NoReturn {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ [HasOreCatalog] (h1 : DensityH1) (hG : Host G)
    {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {root base s : State G} (hAd : I.Admissible H root)
    (hGeom : I.FullSupportGeometry H root base) (hs : I.OptimalState H root base s)
    (hOre : s.OreWitness),
    ∃ t x y, I.DirectedMove H root base s t x y ∧
      s.groupCarrier (nb G s.right x) ∉ I.usableGroups H root base t

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Preservation G

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Preservation G → DirectedPreservation G

def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Preservation G → DirectedPreservation G → NoReturn G

def H4 : Prop :=
  DensityPremise →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Host G →
  BKMarkedModel.AnchorRule G → BKMarkedModel.MarkedFull G → BKMarkedModel.MaximumTrails G →
  PotentialInsertion G → OptionalMover G → PairedMover G → FreeMover G →
  RequiredNeighbor G →
  IndexConsequences G → ReleasableSeparation G → UniversalPairedIndex G → PairedExhaustion G → PotentialSeparation G → PotentialFacts G → GroupContacts G → PacketExclusion G → NonfreeGroupGeometry G → GroupGeometry G → PotentialUniversality G → ReservedTriangle G → DirectedPreservation G → NoReturn G → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro preserve directed noReturn finish
  dsimp only [OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4]
  intro density V _ _ G _ host anchored marked trails potentialInsert optionalMover pairedMover freeMover
    requiredNeighbor indexConsequences separateReleasables universalPairedIndex pairedExhaustion
    potentialSeparation potentialFacts groupContacts packetExclusion nonfreeGroupGeometry
    groupGeometry potentialUniversality reservedTriangle
  exact finish density V G host anchored marked trails potentialInsert optionalMover pairedMover freeMover
    requiredNeighbor indexConsequences separateReleasables universalPairedIndex pairedExhaustion
    potentialSeparation potentialFacts groupContacts packetExclusion nonfreeGroupGeometry
    groupGeometry potentialUniversality reservedTriangle
    (directed G (preserve G)) (noReturn G (preserve G) (directed G (preserve G)))

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

namespace BKMovePremises
export OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1 (Preservation DirectedPreservation NoReturn)
end BKMovePremises
