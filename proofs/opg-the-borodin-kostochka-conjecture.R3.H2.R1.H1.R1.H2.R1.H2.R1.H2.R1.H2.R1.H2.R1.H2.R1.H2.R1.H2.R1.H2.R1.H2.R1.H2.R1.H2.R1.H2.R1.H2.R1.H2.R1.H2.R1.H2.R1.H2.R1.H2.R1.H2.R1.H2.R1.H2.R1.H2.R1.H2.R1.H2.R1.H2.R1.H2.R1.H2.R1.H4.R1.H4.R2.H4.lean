import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R2
import Mathlib

namespace BK

open Finset

section defs
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

end defs

section basic
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]



end basic

end BK

namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]



end BK

namespace BK

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]



namespace FiveReach

end FiveReach

namespace Core

end Core

namespace SpecialPair

end SpecialPair

end BK

namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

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


private lemma pack_extend {Q : Finset V} {v : V} (hQ : Pack G Q) (hv : v ∉ Q)
    (ha : ∀ a ∈ Q, G.Adj v a) : Five G (insert v Q) :=
  ⟨hQ.1.insert (fun x hx _ => ha x hx), by rw [card_insert_of_notMem hv, hQ.2]⟩

private lemma five_erase {F : Finset V} {v : V} (hF : Five G F) (hv : v ∈ F) :
    Pack G (F.erase v) :=
  ⟨hF.1.sub (erase_subset _ _), by rw [card_erase_of_mem hv, hF.2]⟩

private lemma five_class_of_pack {F K R : Finset V} (hF : Five G F) (hK : Five G K)
    (hR : Pack G R) (hRF : R ⊆ F) (hRK : R ⊆ K) : fiveClass G F = fiveClass G K :=
  FiveReach.class_eq (.single ⟨hF, hK, hR.2 ▸ card_le_card
    (show R ⊆ F ∩ K from fun _ h => mem_inter.mpr ⟨hRF h, hRK h⟩)⟩)

private lemma full_cover {s : State G} (hfull : s.vacancies = ∅) (x : V) :
    x ∈ s.left ∨ x ∈ s.right := by
  have hx : x ∈ s.left ∪ s.right ∪ s.vacancies := s.cover.symm ▸ mem_univ _
  rw [hfull, union_empty, mem_union] at hx
  exact hx


lemma l41_extension_class {s : State G} (hG : Host G) (hs : s.Primary)
    (hfull : s.vacancies = ∅) {x y : V} {R : Finset V}
    (hR : Pack G R) (hRX : R ⊆ s.left) (hxR : x ∈ R) (hx : s.ReleasableLeft x)
    (hyR : y ∉ R) (hF : Five G (insert y R)) :
    y ∈ nb G s.right x ∧ fiveClass G (insert y R) ∩ s.left = R := by
  have hyX : y ∉ s.left := fun h => s.freeLeft _ (insert_subset h hRX) hF
  have hyY := (full_cover hfull y).resolve_left hyX
  have hxy : G.Adj x y := hF.1 x (mem_insert_of_mem hxR) y (mem_insert_self _ _)
    (fun e => hyR (e ▸ hxR))
  let C := fiveClass G (insert y R)
  let Q := nb G s.right x
  have hyQ : y ∈ Q := mem_nb.mpr ⟨hyY, hxy⟩
  refine ⟨hyQ, Subset.antisymm ?_ (fun a ha => mem_inter.mpr
    ⟨FiveReach.subset_class .refl hF (mem_insert_of_mem ha), hRX ha⟩)⟩
  rcases (hG.l29 hF).1 with ⟨hC, _, _⟩ | ⟨U, T, he, hcore, hmax⟩
  · intro a ha
    obtain ⟨haC, haX⟩ := mem_inter.mp ha
    by_contra hn
    have hFa := pack_extend hR hn (fun b hb => hC a haC b
      (FiveReach.subset_class .refl hF (mem_insert_of_mem hb)) (fun e => hn (e ▸ hb)))
    exact s.freeLeft _ (insert_subset haX hRX) hFa
  · have hQ := (releasable_support hG hs (hRX hxR) hx).2.2.2.1
    have hxQ : x ∉ Q := fun h => (mem_nb.mp h).2.ne rfl
    have hD := pack_extend hQ hxQ (fun a ha => (mem_nb.mp ha).2)
    have hxU : x ∈ U ∪ T := he ▸ FiveReach.subset_class .refl hF (mem_insert_of_mem hxR)
    have hyU : y ∈ U ∪ T := he ▸ FiveReach.subset_class .refl hF (mem_insert_self _ _)
    have hcoreD : (insert x Q ∩ U).Nonempty := by
      rcases mem_union.mp hxU with hc | ht
      · exact ⟨x, mem_inter.mpr ⟨mem_insert_self _ _, hc⟩⟩
      · rcases mem_union.mp hyU with hc | ht'
        · exact ⟨y, mem_inter.mpr ⟨mem_insert_of_mem hyQ, hc⟩⟩
        · exact False.elim (hcore.hT x ht y ht' hxy)
    have h2 : 2 ≤ (insert x Q ∩ (U ∪ T)).card := by
      have hsub : {x, y} ⊆ insert x Q ∩ (U ∪ T) := by
        intro a ha
        rcases eq_or_of_mem_pair ha with rfl | rfl
        · exact mem_inter.mpr ⟨mem_insert_self _ _, hxU⟩
        · exact mem_inter.mpr ⟨mem_insert_of_mem hyQ, hyU⟩
      exact card_pair hxy.ne ▸ card_le_card hsub
    have hDsub : insert x Q ⊆ U ∪ T := by
      by_contra hn
      have hh := hcore.l28_2 hG hmax hD.1 hD.2 hn hcoreD
      change (insert x Q ∩ (U ∪ T)).card ≤ 1 at hh
      omega
    have hRC : R ⊆ C := (subset_insert _ _).trans (FiveReach.subset_class .refl hF)
    have hQC : Q ⊆ C := by
      change Q ⊆ fiveClass G (insert y R)
      rw [he]
      exact (subset_insert x Q).trans hDsub
    have hd : Disjoint R Q := s.sepSides.mono hRX (nb_sub _ _)
    have hUnion : R ∪ Q = C := by
      apply eq_of_subset_of_card_le (union_subset hRC hQC)
      rw [card_union_of_disjoint hd, hR.2, hQ.2]
      exact hG.class_card hF
    intro a ha
    obtain ⟨haC, haX⟩ := mem_inter.mp ha
    exact (mem_union.mp (hUnion.symm ▸ (show a ∈ C from haC))).resolve_right
      (fun h => Finset.disjoint_left.mp s.sepSides haX (nb_sub _ _ h))

private lemma five_contains_vacancy {s : State G} {v : V} {F : Finset V}
    (hF : Five G F) (hFD : F ⊆ insert v s.left) : v ∈ F := by
  by_contra h
  exact s.freeLeft F (fun a ha => (mem_insert.mp (hFD ha)).resolve_left (fun e => h (e ▸ ha))) hF



private lemma covered_block_eq {X A B : Finset V} {P : Finset (Finset V)}
    (hP : Packing G X P) (hA : A ∈ P) (hB : B ∈ P) {x : V}
    (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  by_contra hn
  exact Finset.disjoint_left.mp (hP.disjoint A hA B hB hn) hxA hxB

private lemma cross_edge_inside_blocks {X A B : Finset V} {P T : Finset (Finset V)}
    (hP : Packing G X P) (hfull : unpacked X P = ∅) (hT : T ⊆ P)
    (hAT : A ∈ T) (hBT : B ∈ T) (hne : A ≠ B) {a b : V}
    (ha : a ∈ A) (hb : b ∈ B) (hab : G.Adj a b) :
    s(a, b) ∈ packingCrossEdges G X P ∩ inducedEdges G (covered T) := by
  refine mem_inter.mpr ⟨?_, mem_inducedEdges.mpr ⟨hab,
    mem_covered.mpr ⟨A, hAT, ha⟩, mem_covered.mpr ⟨B, hBT, hb⟩⟩⟩
  refine mem_sdiff.mpr ⟨mem_inducedEdges.mpr ⟨hab, hP.inside A (hT hAT) ha,
    hP.inside B (hT hBT) hb⟩, ?_⟩
  intro he
  rcases mem_union.mp he with he | he
  · rw [hfull] at he
    exact notMem_empty _ (mem_inducedEdges.mp he).2.1
  · obtain ⟨C, hC, hc⟩ := mem_biUnion.mp he
    obtain ⟨_, haC, hbC⟩ := mem_inducedEdges.mp hc
    exact hne ((covered_block_eq hP (hT hAT) hC ha haC).trans
      (covered_block_eq hP (hT hBT) hC hb hbC).symm)

private lemma triangle_in_tree_block {X A : Finset V} {P : Finset (Finset V)}
    (hX : ConnectedOn G X) (hP : Packing G X P) (hfull : unpacked X P = ∅)
    (hcross : (packingCrossEdges G X P).card + 1 = P.card)
    (hA : A ∈ P) {a b c : V} (ha : a ∈ A) (hb : b ∈ X) (hc : c ∈ X)
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : b ∈ A ∧ c ∈ A := by
  have hcov : covered P = X := by
    apply Subset.antisymm hP.covered_subset
    intro x hx
    by_contra hn
    exact notMem_empty x (hfull ▸ (mem_sdiff.mpr ⟨hx, hn⟩ : x ∈ unpacked X P))
  have aux (b c : V) (hb : b ∈ X) (hc : c ∈ X)
      (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : b ∈ A := by
    by_contra hn
    obtain ⟨B, hB, hbB⟩ := mem_covered.mp (hcov.symm ▸ hb)
    obtain ⟨C, hC, hcC⟩ := mem_covered.mp (hcov.symm ▸ hc)
    have hAB : A ≠ B := fun e => hn (e.symm ▸ hbB)
    have common_ab_ac : s(a,b) ≠ s(a,c) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩
      · exact hbc.ne h
      · exact hac.ne h
    have common_ab_bc : s(a,b) ≠ s(b,c) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
      · exact hab.ne h
      · exact hac.ne h
    have common_ac_bc : s(a,c) ≠ s(b,c) := fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩
      · exact hab.ne h
      · exact hac.ne h
    let T := ({A, B, C} : Finset (Finset V))
    have hT : T ⊆ P := insert_subset hA (insert_subset hB (singleton_subset_iff.mpr hC))
    have hAT : A ∈ T := mem_insert_self _ _
    have hBT : B ∈ T := mem_insert_of_mem (mem_insert_self _ _)
    have hCT : C ∈ T := mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    let S := packingCrossEdges G X P ∩ inducedEdges G (covered T)
    have habS : s(a,b) ∈ S := cross_edge_inside_blocks hP hfull hT hAT hBT hAB ha hbB hab
    have hbound : S.card + 1 ≤ T.card := crossEdges_subtree_bound hX hP hfull hcross hT ⟨A, hAT⟩
    by_cases eA : A = C
    · have hcA : c ∈ A := eA.symm ▸ hcC
      have hcbS : s(c,b) ∈ S := cross_edge_inside_blocks hP hfull hT hAT hBT hAB hcA hbB hbc.symm
      have hbcS : s(b,c) ∈ S := Sym2.eq_swap ▸ hcbS
      have h2 := card_le_card (show {s(a,b), s(b,c)} ⊆ S from insert_subset habS (singleton_subset_iff.mpr hbcS))
      rw [card_pair common_ab_bc] at h2
      have hle : T.card ≤ 2 := by
        have hsub : T ⊆ ({A, B} : Finset (Finset V)) := by simp [T, ← eA, pair_comm B A]
        exact (card_le_card hsub).trans (le_of_eq (card_pair hAB))
      omega
    · by_cases eB : B = C
      · have hcB : c ∈ B := eB.symm ▸ hcC
        have hacS : s(a,c) ∈ S := cross_edge_inside_blocks hP hfull hT hAT hBT hAB ha hcB hac
        have h2 := card_le_card (show {s(a,b), s(a,c)} ⊆ S from insert_subset habS (singleton_subset_iff.mpr hacS))
        rw [card_pair common_ab_ac] at h2
        have hle : T.card ≤ 2 := by
          have hsub : T ⊆ ({A, B} : Finset (Finset V)) := by simp [T, ← eB]
          exact (card_le_card hsub).trans (le_of_eq (card_pair hAB))
        omega
      · have hacS : s(a,c) ∈ S := cross_edge_inside_blocks hP hfull hT hAT hCT eA ha hcC hac
        have hbcS : s(b,c) ∈ S := cross_edge_inside_blocks hP hfull hT hBT hCT eB hbB hcC hbc
        have h3 := card_le_card (show {s(a,b), s(a,c), s(b,c)} ⊆ S from
          insert_subset habS (insert_subset hacS (singleton_subset_iff.mpr hbcS)))
        rw [card_insert_of_notMem (by simp [common_ab_ac, common_ab_bc]), card_pair common_ac_bc] at h3
        have hle : T.card ≤ 3 := by
          have hc1 := card_insert_le A ({B,C} : Finset (Finset V))
          rw [card_pair eB] at hc1
          exact hc1
        omega
  exact ⟨aux b c hb hc hab hac hbc, aux c b hc hb hac hab hbc.symm⟩

private lemma tri_subset_block {X A S : Finset V} {P : Finset (Finset V)}
    (hX : ConnectedOn G X) (hP : Packing G X P) (hfull : unpacked X P = ∅)
    (hcross : (packingCrossEdges G X P).card + 1 = P.card)
    (hA : A ∈ P) (hS : Clq G S) (hS3 : S.card = 3) (hSX : S ⊆ X)
    {x : V} (hxS : x ∈ S) (hxA : x ∈ A) : S ⊆ A := by
  intro y hy
  by_cases e : y = x
  · exact e.symm ▸ hxA
  have hsub : {x,y} ⊆ S := insert_subset hxS (singleton_subset_iff.mpr hy)
  obtain ⟨z, hz, hzne⟩ := not_subset.mp (show ¬ S ⊆ {x,y} from fun hs => by
    have hc := card_le_card hs
    rw [hS3, card_pair (fun h => e h.symm)] at hc
    omega)
  have hzx : z ≠ x := fun e => hzne (e ▸ mem_insert_self _ _)
  have hzy : z ≠ y := fun e => hzne (e ▸ mem_insert_of_mem (mem_singleton_self _))
  exact (triangle_in_tree_block hX hP hfull hcross hA hxA (hSX hy) (hSX hz)
    (hS x hxS y hy (fun h => e h.symm)) (hS x hxS z hz hzx.symm) (hS y hy z hz hzy.symm)).1

private lemma l41_common_releasable {s : State G} (hs : s.Primary)
    {A B : Finset V} (hA : Pack G A) (hB : Pack G B)
    (hAW : A ⊆ ordinary G s.left) (hBW : B ⊆ ordinary G s.left)
    {x u : V} (hxA : x ∈ A) (hxB : x ∈ B) (huA : u ∈ A) (huB : u ∈ B) (hxu : x ≠ u)
    (hU5 : ((A ∪ B).erase u).card = 5) : s.ReleasableLeft u := by
  let W := ordinary G s.left
  let U := (A ∪ B).erase u
  let N := nb G W u
  let P := treeComponents G (W.erase u)
  have huW := hAW huA
  have hxU : x ∈ U := mem_erase.mpr ⟨hxu, mem_union_left _ hxA⟩
  have hUX : U ⊆ W.erase u := fun a ha => mem_erase.mpr
    ⟨(mem_erase.mp ha).1, union_subset hAW hBW (mem_of_mem_erase ha)⟩
  have hUN : U ⊆ N := by
    intro a ha
    have hane := (mem_erase.mp ha).1
    have haW := mem_of_mem_erase (hUX ha)
    rcases mem_union.mp (mem_of_mem_erase ha) with haA | haB
    · exact mem_nb.mpr ⟨haW, hA.1 u huA a haA hane.symm⟩
    · exact mem_nb.mpr ⟨haW, hB.1 u huB a haB hane.symm⟩
  have hstar : ∀ a ∈ U, a ≠ x → G.Adj x a := by
    intro a ha hne
    rcases mem_union.mp (mem_of_mem_erase ha) with haA | haB
    · exact hA.1 x hxA a haA hne.symm
    · exact hB.1 x hxB a haB hne.symm
  have havoid : ∀ C ∈ P, Disjoint U C := by
    intro C hC
    have hCt := mem_treeComponents.mp hC
    have move {a b : V} (ha : a ∈ C) (hb : b ∈ U) (haj : G.Adj a b) : b ∈ C := by
      by_contra hn
      exact hCt.2.2 a ha b (mem_sdiff.mpr ⟨hUX hb, hn⟩) haj
    apply Finset.disjoint_left.mpr
    intro a haU haC
    have hxC : x ∈ C := by
      by_cases e : a = x
      · exact e ▸ haC
      · exact move haC hxU (hstar a haU e).symm
    have hUC : U ⊆ C := fun a ha => if e : a = x then e.symm ▸ hxC else move hxC ha (hstar a ha e)
    obtain ⟨hconn, D, hd, hfull, hcross⟩ := hCt.2.1
    have hcov : covered D = C := by
      apply Subset.antisymm hd.covered_subset
      intro z hz
      by_contra hn
      exact notMem_empty z (hfull ▸ (mem_sdiff.mpr ⟨hz, hn⟩ : z ∈ unpacked C D))
    obtain ⟨K, hK, hxK⟩ := mem_covered.mp (hcov.symm ▸ hxC)
    have inside (R : Finset V) (hR : Pack G R) (huR : u ∈ R) (hxR : x ∈ R)
        (hRU : R ⊆ A ∪ B) : R.erase u ⊆ K := by
      exact tri_subset_block hconn hd hfull hcross hK (hR.1.sub (erase_subset _ _))
        (by rw [card_erase_of_mem huR, hR.2]) (fun z hz => hUC
          (mem_erase.mpr ⟨(mem_erase.mp hz).1, hRU (mem_of_mem_erase hz)⟩))
        (mem_erase.mpr ⟨hxu, hxR⟩) hxK
    have huK : U ⊆ K := by
      intro z hz
      have he := (mem_erase.mp hz).1
      rcases mem_union.mp (mem_of_mem_erase hz) with ha | hb
      · exact inside A hA huA hxA subset_union_left (mem_erase.mpr ⟨he, ha⟩)
      · exact inside B hB huB hxB subset_union_right (mem_erase.mpr ⟨he, hb⟩)
    have hh := card_le_card huK
    rw [(hd.blocks K hK).2, show U.card = 5 from hU5] at hh
    omega
  have hnone : treeComponents G W = ∅ := by
    apply card_eq_zero.mp
    have ha := alpha_eq_edges_add_trees (G := G) W
    have hd := alpha_ordinary (G := G) s.left
    change alpha G W = edgeCount G W at hd
    unfold treeCount at ha
    omega
  have hneighbor : ∀ C : P, ∃ a : V, a ∈ N \ U ∧ a ∈ C.val := by
    intro C
    have hCt := mem_treeComponents.mp C.property
    have has : (nb G C.val u).Nonempty := by
      by_contra hn
      have hanti : Anticomplete G C.val (W \ C.val) := by
        intro a ha b hb hab
        by_cases e : b = u
        · exact hn ⟨a, mem_nb.mpr ⟨ha, e ▸ hab.symm⟩⟩
        · exact hCt.2.2 a ha b (mem_sdiff.mpr ⟨mem_erase.mpr ⟨e, (mem_sdiff.mp hb).1⟩,
            (mem_sdiff.mp hb).2⟩) hab
      have hT : C.val ∈ treeComponents G W :=
        mem_treeComponents.mpr ⟨hCt.1.trans (erase_subset _ _), hCt.2.1, hanti⟩
      rw [hnone] at hT
      exact notMem_empty _ hT
    obtain ⟨a, ha⟩ := has
    obtain ⟨haC, hau⟩ := mem_nb.mp ha
    exact ⟨a, mem_sdiff.mpr ⟨mem_nb.mpr ⟨mem_of_mem_erase (hCt.1 haC), hau⟩,
      fun h => Finset.disjoint_left.mp (havoid C.val C.property) h haC⟩, haC⟩
  choose f hf using hneighbor
  have hle : P.card ≤ (N \ U).card := by
    apply card_le_card_of_injective (f := fun a : P => (⟨f a, (hf a).1⟩ : ↥(N \ U)))
    intro C D he
    apply Subtype.ext
    by_contra hn
    have he' : f C = f D := congrArg Subtype.val he
    exact Finset.disjoint_left.mp (treeComponents_disjoint C.property D.property hn)
      (hf C).2 (he'.symm ▸ (hf D).2)
  have hn := card_sdiff_add_card_eq_card hUN
  change (N \ U).card + U.card = N.card at hn
  have hm := marginal_ordinary huW
  change marginal G s.left u = (N.card : ℤ) - P.card at hm
  have hu := side_marginal_le hs (mem_sdiff.mp huW).1
  have hc : U.card = 5 := hU5
  change marginal G s.left u = 5
  omega

set_option maxHeartbeats 900000 in
/-- Uniqueness of the extendible pack through a releasable vertex, from Lemma 4.1. -/
lemma l41_unique {s : State G} (hG : Host G) (hs : s.Primary)
    (hfull : s.vacancies = ∅) {x : V} (hx : s.ReleasableLeft x)
    {A B C D : Finset V} (hA : LabelledPack (G := G) s.left A C)
    (hB : LabelledPack (G := G) s.left B D) (hxA : x ∈ A) (hxB : x ∈ B) : A = B := by
  obtain ⟨hAX, hA, F, hF, hAF, -⟩ := hA
  obtain ⟨hBX, hB, K, hK, hBK, -⟩ := hB
  have witness {U L : Finset V} (hU : Pack G U) (hL : Five G L) (hUL : U ⊆ L) :
      ∃ y ∈ L, y ∉ U ∧ L = insert y U := by
    have h : ¬ L ⊆ U := fun hs => by
      have hc := card_le_card hs
      rw [hL.2, hU.2] at hc
      omega
    obtain ⟨y, hyL, hyU⟩ := not_subset.mp h
    exact ⟨y, hyL, hyU, (eq_of_subset_of_card_le (insert_subset hyL hUL)
      (by rw [card_insert_of_notMem hyU, hU.2, hL.2])).symm⟩
  obtain ⟨y, _, hyA, rfl⟩ := witness hA hF hAF
  obtain ⟨z, _, hzB, rfl⟩ := witness hB hK hBK
  obtain ⟨hyQ, hCA⟩ := l41_extension_class hG hs hfull hA hAX hxA hx hyA hF
  obtain ⟨hzQ, hCB⟩ := l41_extension_class hG hs hfull hB hBX hxB hx hzB hK
  by_contra hne
  have hClass : fiveClass G (insert y A) ≠ fiveClass G (insert z B) :=
    fun h => hne (hCA.symm.trans (h ▸ hCB))
  let S := A.erase x
  let T := B.erase x
  let Q := nb G s.right x
  have hS3 : S.card = 3 := by rw [card_erase_of_mem hxA, hA.2]
  have hT3 : T.card = 3 := by rw [card_erase_of_mem hxB, hB.2]
  obtain ⟨hxO, hnb, h5, hQ, _⟩ := releasable_support hG hs (hAX hxA) hx
  have hnS : S ⊆ nb G s.left x := fun a ha =>
    mem_nb.mpr ⟨hAX (mem_of_mem_erase ha), hA.1 x hxA a (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm⟩
  have hnT : T ⊆ nb G s.left x := fun a ha =>
    mem_nb.mpr ⟨hBX (mem_of_mem_erase ha), hB.1 x hxB a (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm⟩
  have hST : 1 ≤ (S ∩ T).card := by
    have hh := (card_le_card (union_subset hnS hnT)).trans (le_of_eq h5)
    have hn := card_union_add_card_inter S T
    omega
  have hXQ : Disjoint s.left Q := s.sepSides.mono_right (nb_sub _ _)
  have hyX : y ∉ s.left := fun h => Finset.disjoint_left.mp hXQ h hyQ
  have hzX : z ∉ s.left := fun h => Finset.disjoint_left.mp hXQ h hzQ
  by_cases htwo : 2 ≤ (S ∩ T).card
  · obtain ⟨U, hUST, hU2⟩ := exists_subset_card_eq htwo
    let W := insert x U
    have hUA : U ⊆ S := hUST.trans inter_subset_left
    have hUB : U ⊆ T := hUST.trans inter_subset_right
    have hxU : x ∉ U := fun h => notMem_erase _ _ (hUA h)
    have hW3 : W.card = 3 := by rw [card_insert_of_notMem hxU, hU2]
    have hWA : W ⊆ A := insert_subset hxA (hUA.trans (erase_subset _ _))
    have hWB : W ⊆ B := insert_subset hxB (hUB.trans (erase_subset _ _))
    have hyW : y ∉ W := fun h => hyX (hAX (hWA h))
    have hzW : z ∉ W := fun h => hzX (hBX (hWB h))
    have hPy : Pack G (insert y W) := ⟨hF.1.sub (insert_subset_insert _ hWA), by
      rw [card_insert_of_notMem hyW, hW3]⟩
    have hPz : Pack G (insert z W) := ⟨hK.1.sub (insert_subset_insert _ hWB), by
      rw [card_insert_of_notMem hzW, hW3]⟩
    by_cases he : y = z
    · exact hClass (five_class_of_pack hF hK hPy (insert_subset_insert _ hWA)
        (he.symm ▸ insert_subset_insert z hWB))
    · have hAux : Five G (insert y (insert z W)) := pack_extend hPz
        (fun h => (mem_insert.mp h).elim he hyW) (fun a ha => by
          rcases mem_insert.mp ha with e | haW
          · exact e.symm ▸ hQ.1 y hyQ z hzQ he
          · exact hF.1 y (mem_insert_self _ _) a (mem_insert_of_mem (hWA haW))
              (fun e => hyW (e ▸ haW)))
      have hps : insert y W ⊆ insert y (insert z W) := insert_subset_insert _ (subset_insert _ _)
      exact hClass ((five_class_of_pack hF hAux hPy (insert_subset_insert _ hWA) hps).trans
        (five_class_of_pack hAux hK hPz (subset_insert _ _) (insert_subset_insert _ hWB)))
  · have hi1 : (S ∩ T).card = 1 := by omega
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (S ∩ T).card by omega)
    have huA := mem_of_mem_erase (mem_inter.mp hu).1
    have huB := mem_of_mem_erase (mem_inter.mp hu).2
    have hux := (mem_erase.mp (mem_inter.mp hu).1).1
    have hi : S ∩ T = {u} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hu)
      (by rw [card_singleton, hi1])).symm
    have ho (L : Finset V) (hLX : L ⊆ s.left) (hL : Pack G L) (hxL : x ∈ L) :
        L ⊆ ordinary G s.left := by
      intro a ha
      by_cases e : a = x
      · exact e.symm ▸ hxO
      · have h : a ∈ nb G s.left x := mem_nb.mpr ⟨hLX ha, hL.1 x hxL a ha (fun h => e h.symm)⟩
        exact (mem_nb.mp (hnb ▸ h)).1
    have hiAB : A ∩ B = {x,u} := by
      ext a
      by_cases e : a = x
      · simp [e, hxA, hxB]
      · have h : a ∈ A ∩ B ↔ a ∈ S ∩ T := by
          simp [S, T, e]
        rw [hi] at h
        simpa [e] using h
    have hAB6 : (A ∪ B).card = 6 := by
      have hsum := card_union_add_card_inter A B
      rw [hiAB, card_pair hux.symm, hA.2, hB.2] at hsum
      omega
    have hu5 : ((A ∪ B).erase u).card = 5 := by
      rw [card_erase_of_mem (mem_union_left _ huA), hAB6]
    have hur := l41_common_releasable hs hA hB (ho A hAX hA hxA) (ho B hBX hB hxB)
      hxA hxB huA huB hux.symm hu5
    have hyu : y ∈ nb G s.right u := mem_nb.mpr ⟨(mem_nb.mp hyQ).1,
      hF.1 u (mem_insert_of_mem huA) y (mem_insert_self _ _) (fun e => hyA (e ▸ huA))⟩
    have huQ : nb G s.right u = Q := by
      rcases releasable_support_disjoint hG hs (hAX huA) (hAX hxA) hur hx with e | hd
      · exact e
      · exact False.elim (Finset.disjoint_left.mp hd hyu hyQ)
    let Z := insert u (insert x Q)
    have hxQ : x ∉ Q := fun h => Finset.disjoint_left.mp hXQ (hAX hxA) h
    have huQ' : u ∉ Q := fun h => Finset.disjoint_left.mp hXQ (hAX huA) h
    have hZ5 := pack_extend hQ hxQ (fun a ha => (mem_nb.mp ha).2)
    have huZ : u ∉ insert x Q := fun h => (mem_insert.mp h).elim hux huQ'
    have hZ : Clq G Z := hZ5.1.insert (fun a ha _ => by
      rcases mem_insert.mp ha with e | ha
      · exact e.symm ▸ hA.1 u huA x hxA hux
      · exact (mem_nb.mp (huQ.symm ▸ (show a ∈ Q from ha))).2)
    have hZ6 : Z.card = 6 := by rw [card_insert_of_notMem huZ, hZ5.2]
    have hZ5sub : insert x Q ⊆ Z := subset_insert _ _
    have hac (R : Finset V) (y : V) (hyQ : y ∈ Q) (hRX : R ⊆ s.left)
        (hxR : x ∈ R) (huR : u ∈ R) :
        (Z ∩ insert y R).card = 3 := by
      have he : Z ∩ insert y R = {u,x,y} := by
        ext a
        simp only [Z, mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨ha | ha | ha, hb⟩
          · exact Or.inl ha
          · exact Or.inr (Or.inl ha)
          · exact Or.inr (Or.inr (hb.resolve_right (fun h => Finset.disjoint_left.mp hXQ (hRX h) ha)))
        · rintro (rfl | rfl | rfl)
          · exact ⟨Or.inl rfl, Or.inr huR⟩
          · exact ⟨Or.inr (Or.inl rfl), Or.inr hxR⟩
          · exact ⟨Or.inr (Or.inr hyQ), Or.inl rfl⟩
      have hxy : x ≠ y := fun e => hxQ (e.symm ▸ hyQ)
      have huy : u ≠ y := fun e => huQ' (e.symm ▸ hyQ)
      rw [he, card_insert_of_notMem (by simp [hux, huy]), card_pair hxy]
    have hiA := hac A y hyQ hAX hxA huA
    have hiB := hac B z hzQ hBX hxB huB
    have one_distinct : fiveClass G (insert x Q) ≠ fiveClass G (insert y A) ∨
        fiveClass G (insert x Q) ≠ fiveClass G (insert z B) := by
      by_contra hn
      push Not at hn
      exact hClass (hn.1.symm.trans hn.2)
    have exclude {F K : Finset V} (hF : Five G F) (hK : Five G K)
        (hxF : x ∈ F) (hxK : x ∈ K) (hiF : (Z ∩ F).card = 3) (hiK : (Z ∩ K).card = 3)
        (he : fiveClass G (insert x Q) ≠ fiveClass G F) (hn : fiveClass G F ≠ fiveClass G K) : False := by
      have hp : SpecialPair G Z F := (BK.SpecialPair.mk (hZ) (hZ6) (hF) (hiF) (⟨insert x Q, hZ5, hZ5sub, he⟩))
      have hpK := hp.l212_class hG hK (mem_inter.mpr ⟨hZ5sub (mem_insert_self _ _), hxF⟩) hxK
      rcases hpK with e | e
      · have hKZ : K ⊆ Z := e ▸ FiveReach.subset_class .refl hK
        have hi : Z ∩ K = K := inter_eq_right.mpr hKZ
        rw [hi, hK.2] at hiK
        omega
      · exact hn ((hp.shape hG).2.1.trans e.symm)
    rcases one_distinct with he | he
    · exact exclude hF hK (mem_insert_of_mem hxA) (mem_insert_of_mem hxB) hiA hiB he hClass
    · exact exclude hK hF (mem_insert_of_mem hxB) (mem_insert_of_mem hxA) hiB hiA he hClass.symm

private lemma support_red {s : State G} (hG : Host G) (hs : s.Primary) {x : V}
    (hxX : x ∈ s.left) (hx : s.ReleasableLeft x) : nb G s.right x ∈ red G s.right := by
  let p := (s.vacateLeft hxX).swap
  have hp := primary_swap (primary_vacate hs hxX hx)
  have hxv : x ∈ p.vacancies := mem_insert_self _ _
  have hQ := (releasable_support hG hs hxX hx).2.2.2.1
  have hf := pack_extend hQ (fun h => (mem_nb.mp h).2.ne rfl) (fun a ha => (mem_nb.mp ha).2)
  have ht := (l34_four hG hp hxv hf (insert_subset_insert _ (nb_sub _ _)) hQ.2).2.1
  rwa [erase_insert (fun h => (mem_nb.mp h).2.ne rfl)] at ht



private lemma state_eq {s t : State G} (hl : s.left = t.left) (hr : s.right = t.right)
    (hv : s.vacancies = t.vacancies) : s = t := by
  rcases s with ⟨sl, sr, sv, _, _, _, _, _, _⟩
  rcases t with ⟨tl, tr, tv, _, _, _, _, _, _⟩
  change sl = tl at hl
  change sr = tr at hr
  change sv = tv at hv
  subst tl
  subst tr
  subst tv
  rfl



/-- Optional labels cannot be vacancy incidences. -/
lemma optional_not_incident {s : State G} (hG : Host G) {v : V} {F : Finset V}
    (hv : v ∈ s.vacancies) (hOpt : s.OptionalLeft F) :
    ¬ Incidence (G := G) s.left v F := by
  obtain ⟨D, hDF, U, hUY, hU, K, hK, hUK, hKD⟩ := hOpt
  have hDU : U ⊆ D := hKD ▸ hUK.trans (FiveReach.subset_class .refl hK)
  rintro ⟨L, hLL, hL, hLF⟩
  have hFL : L ⊆ F := hLF ▸ FiveReach.subset_class .refl hL
  have hd : Disjoint L U := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rcases mem_insert.mp (hLL ha) with rfl | ha
    · exact Finset.disjoint_left.mp s.sepRight (hUY hb) hv
    · exact Finset.disjoint_left.mp s.sepSides ha (hUY hb)
  have hc := card_le_card (union_subset (hFL.trans subset_union_right) (hDU.trans subset_union_left))
  rw [card_union_of_disjoint hd, hL.2, hU.2] at hc
  have he := card_union_add_card_inter D F
  rw [hDF.sixCard, hDF.fiveClique.2, hDF.commonCard] at he
  omega



private lemma swap_twice (s : State G) : s.swap.swap = s := by cases s; rfl

private lemma step_primary (hG : Host G) {s t : State G} (h : FirstStep s t) (hs : s.Primary) :
    t.Primary := by
  cases h with
  | releaseLeft hx _ _ hr => exact primary_vacate hs hx hr
  | releaseRight hx _ _ hr => exact primary_swap (primary_vacate (primary_swap hs) hx hr)
  | exchange h => exact h.primary hs
  | fillLeft hv ho => exact (open_fill hG hs hv ho).2.2
  | fillRight hv ho => exact primary_swap (open_fill hG (primary_swap hs) hv ho).2.2
  | swapLeft h => exact fun u => h.primary_bound ▸ hs u
  | swapRight h =>
    have hu : t.swap.Primary := fun u => h.primary_bound ▸ primary_swap hs u
    simpa only [swap_twice] using primary_swap hu

private lemma step_card {s t : State G} (h : FirstStep s t) (hs : s.vacancies.card ≤ 1) :
    t.vacancies.card ≤ 1 := by
  have ex {s t : State G} {v w : V} (h : s.ExchangeLeft t v w) :
      t.vacancies.card = s.vacancies.card := by
    have hn : w ∉ s.vacancies.erase v := fun h' =>
      Finset.disjoint_left.mp s.sepLeft h.occupied (mem_of_mem_erase h')
    rw [h.vacancies_eq, card_insert_of_notMem hn, card_erase_of_mem h.vacant]
    have := card_pos.mpr ⟨v, h.vacant⟩
    omega
  cases h with
  | releaseLeft hx hf =>
    change (insert _ s.vacancies).card ≤ 1
    rw [hf]
    simp
  | releaseRight hx hf =>
    change (insert _ s.vacancies).card ≤ 1
    rw [hf]
    simp
  | exchange h =>
    cases h with
    | left h _ => exact (ex h).symm ▸ hs
    | right h _ => exact (ex h).le.trans hs
  | fillLeft hv ho => exact (card_le_card (erase_subset _ _)).trans hs
  | fillRight hv ho => exact (card_le_card (erase_subset _ _)).trans hs
  | swapLeft h => rw [h.backward.full]; simp
  | swapRight h =>
    have he : t.vacancies = ∅ := h.backward.full
    rw [he]
    simp

private lemma present_mono {X Y C : Finset V} (h : X ⊆ Y) :
    Present (G := G) X C → Present (G := G) Y C :=
  fun ⟨Q, hQ⟩ => ⟨Q, hQ.1.trans h, hQ.2⟩

private lemma release_preserves_required {s : State G} {x : V} (hx : x ∈ s.left) (hf : s.FreeLeft x)
    {C : Finset V} (hC : Present (G := G) s.left C) (hreq : ¬ s.OptionalLeft C) :
    Present (G := G) (s.vacateLeft hx).left C := by
  obtain ⟨Q, hQ, hP, F, hF, hQF, hFC⟩ := hC
  have hxC := hf C ⟨Q, hQ, hP, F, hF, hQF, hFC⟩ hreq
  exact ⟨Q, fun a ha => mem_erase.mpr ⟨fun e => hxC (e ▸ hFC ▸ FiveReach.subset_class .refl hF (hQF ha)),
    hQ ha⟩, hP, F, hF, hQF, hFC⟩

private lemma step_required (hG : Host G) {s t : State G} (h : FirstStep s t) (hs : s.Primary)
    (right : Bool) {C : Finset V} (hC : Present (G := G) (s.side right) C)
    (hreq : ¬ (if right then s.swap.OptionalLeft C else s.OptionalLeft C)) :
    Present (G := G) (t.side right) C := by
  cases h with
  | releaseLeft hx _ hf _ =>
    cases right
    · exact release_preserves_required hx hf hC hreq
    · exact hC
  | releaseRight hx _ hf _ =>
    cases right
    · exact hC
    · exact release_preserves_required hx hf hC hreq
  | exchange h =>
    exact (VacancyStep.label_invariant h hG hs right C).1.mp hC
  | fillLeft hv ho =>
    cases right
    · exact present_mono (subset_insert _ _) hC
    · exact hC
  | fillRight hv ho =>
    cases right
    · exact hC
    · exact present_mono (subset_insert _ _) hC
  | swapLeft h =>
    cases right
    · exact (h.labels C).1.mp hC
    · exact (h.labels C).2.mp hC
  | swapRight h =>
    cases right
    · exact (h.labels C).2.mp hC
    · exact (h.labels C).1.mp hC

private lemma step_six (hG : Host G) {s t : State G} (h : FirstStep s t) (hs : s.Primary)
    (right : Bool) {C : Finset V} (h6 : C.card = 6)
    (hC : Present (G := G) (s.side right) C) : Present (G := G) (t.side right) C := by
  apply step_required hG h hs right hC
  have hn (a : State G) : ¬ a.OptionalLeft C := by
    rintro ⟨D, hD, _⟩
    have := hD.fiveClique.2
    omega
  cases right
  · exact hn s
  · exact hn s.swap



private lemma first_reach_primary (hG : Host G) {s t : State G} (h : FirstReach s t) (hs : s.Primary) :
    t.Primary := by
  induction h with
  | refl => exact hs
  | tail _ h ih => exact step_primary hG h ih

private lemma first_reach_card {s t : State G} (h : FirstReach s t) (hs : s.vacancies.card ≤ 1) :
    t.vacancies.card ≤ 1 := by
  induction h with
  | refl => exact hs
  | tail _ h ih => exact step_card h ih

private lemma first_reach_six (hG : Host G) {s t : State G} (h : FirstReach s t)
    (hs : s.Primary) (right : Bool) {C : Finset V} (h6 : C.card = 6)
    (hC : Present (G := G) (s.side right) C) : Present (G := G) (t.side right) C := by
  induction h with
  | refl => exact hC
  | tail hab hbc ih => exact step_six hG hbc (first_reach_primary hG hab hs) right h6 ih

private lemma first_reach_regular (hG : Host G) {s t : State G} (h : FirstReach s t)
    (hs : s.Primary) (right : Bool) {C : Finset V} (hC : Present (G := G) (s.side right) C)
    (hreq : ∀ a, FirstReach s a → ¬ (if right then a.swap.OptionalLeft C else a.OptionalLeft C)) :
    Present (G := G) (t.side right) C := by
  induction h with
  | refl => exact hC
  | tail hab hbc ih => exact step_required hG hbc (first_reach_primary hG hab hs) right ih (hreq _ hab)

private lemma first_reach_full (hG : Host G) {s : State G} (hs : s.Primary) (h1 : s.vacancies.card ≤ 1) :
    ∃ t : State G, FirstReach s t ∧ t.vacancies = ∅ := by
  by_cases he : s.vacancies = ∅
  · exact ⟨s, .refl, he⟩
  obtain ⟨v, hv⟩ := nonempty_iff_ne_empty.mpr he
  obtain ⟨b, hb, ho⟩ := l39_open hG (a := (s,v)) hs hv
  have hstep : ∀ {a b : Position G}, Relation.ReflTransGen (VacancyStep (G := G)) a b →
      FirstReach a.1 b.1 := by
    intro a b h
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail (FirstStep.exchange h)
  have hab := hstep hb
  have hbv : b.2 ∈ b.1.vacancies := by
    induction hb with
    | refl => exact hv
    | tail _ h _ => exact h.valid
  have hcard := first_reach_card hab h1
  have hErase : b.1.vacancies.erase b.2 = ∅ := by
    apply card_eq_zero.mp
    rw [card_erase_of_mem hbv]
    omega
  rcases ho with ho | ho
  · exact ⟨b.1.fillLeft hbv ho, hab.tail (FirstStep.fillLeft hbv ho), hErase⟩
  · exact ⟨(b.1.swap.fillLeft hbv ho).swap, hab.tail (FirstStep.fillRight hbv ho), hErase⟩



private def fintype_states : Fintype (State G) :=
  Fintype.ofInjective (fun s : State G => (s.left, s.right, s.vacancies))
    (fun _ _ he => state_eq (congrArg Prod.fst he) (congrArg (fun a => a.2.1) he) (congrArg (fun a => a.2.2) he))

/-- The minimal closed family in Lemma 4.3. -/
lemma l43_family (hG : Host G) : Nonempty (FirstFamily G) := by
  classical
  let : Fintype (State G) := fintype_states
  let reach (a : State G) := univ.filter fun b => FirstReach a b
  obtain ⟨s, hs, hsFull⟩ := l39_full hG
  have hex : ∃ n : ℕ, ∃ s : State G, s.Primary ∧ s.vacancies.card ≤ 1 ∧ (reach s).card = n :=
    ⟨(reach s).card, s, hs, by rw [hsFull]; simp, rfl⟩
  obtain ⟨a, ha, ha1, hmin⟩ := Nat.find_spec hex
  let F : Set (State G) := fun t => FirstReach a t
  have hP : ∀ t ∈ F, t.Primary := fun t ht => first_reach_primary hG ht ha
  have h1 : ∀ t ∈ F, t.vacancies.card ≤ 1 := fun t ht => first_reach_card ht ha1
  have hC : ∀ {s t}, s ∈ F → FirstStep s t → t ∈ F := fun h e => h.tail e
  have hConn : ∀ s ∈ F, ∀ t ∈ F, FirstReach s t := by
    intro s hs t ht
    have hsub : reach s ⊆ reach a := fun u hu =>
      mem_filter.mpr ⟨mem_univ _, (show FirstReach a s from hs).trans (mem_filter.mp hu).2⟩
    have hle := Nat.find_min' hex (show ∃ x : State G,
      x.Primary ∧ x.vacancies.card ≤ 1 ∧ (reach x).card = (reach s).card from ⟨s, hP s hs, h1 s hs, rfl⟩)
    have he := eq_of_subset_of_card_le hsub (hmin ▸ hle)
    exact (mem_filter.mp (he.symm ▸ (show t ∈ reach a from mem_filter.mpr ⟨mem_univ _, ht⟩))).2
  have hSix : ∀ s ∈ F, ∀ t ∈ F, ∀ b C, C.card = 6 →
      (Present (G := G) (s.side b) C ↔ Present (G := G) (t.side b) C) := by
    intro s hs t ht b C h6
    exact ⟨first_reach_six hG (hConn s hs t ht) (hP s hs) b h6,
      first_reach_six hG (hConn t ht s hs) (hP t ht) b h6⟩
  have hOpt : ∀ s ∈ F, ∀ t ∈ F, ∀ (right : Bool) C,
      (if right then s.swap.OptionalLeft C else s.OptionalLeft C) ↔
        (if right then t.swap.OptionalLeft C else t.OptionalLeft C) := by
    intro s hs t ht right C
    have hf (s t : State G) (hs : s ∈ F) (ht : t ∈ F) :
        (if right then s.swap.OptionalLeft C else s.OptionalLeft C) →
          (if right then t.swap.OptionalLeft C else t.OptionalLeft C) := by
      cases right
      · rintro ⟨D, hD, h⟩
        exact ⟨D, hD, (hSix s hs t ht true D hD.sixCard).mp h⟩
      · rintro ⟨D, hD, h⟩
        exact ⟨D, hD, (hSix s hs t ht false D hD.sixCard).mp h⟩
    exact ⟨hf s t hs ht, hf t s ht hs⟩
  obtain ⟨t, ht, htFull⟩ := first_reach_full hG ha ha1
  refine ⟨FirstFamily.mk F ⟨t, ht, htFull⟩ hP h1 hC hConn hOpt ?_⟩
  intro s hs t ht right C hn
  have hf (s t : State G) (hs : s ∈ F) (ht : t ∈ F)
      (hreq : ¬ (if right then s.swap.OptionalLeft C else s.OptionalLeft C))
      (hC : Present (G := G) (s.side right) C) :
      Present (G := G) (t.side right) C := by
    apply first_reach_regular hG (hConn s hs t ht) (hP s hs) right hC
    intro b hb hopt
    have hbF : b ∈ F := (show FirstReach a s from hs).trans hb
    exact hreq ((hOpt s hs b hbF right C).mpr hopt)
  exact ⟨hf s t hs ht hn, hf t s ht hs (fun h => hn ((hOpt s hs t ht right C).mpr h))⟩

private lemma DirectReplacement.left_eq {s t : State G} {x y : V} (h : s.DirectReplacement t x y) :
    t.left = insert y (s.left.erase x) := by
  obtain ⟨r, he, hv, ho, rfl⟩ := h.exchange
  change insert y r.right = _
  rw [he.right_eq]
  rfl

private lemma SwapLeft.symm {s t : State G} {x y : V} (h : s.SwapLeft t x y) : t.SwapLeft s y x := by
  refine (BK.State.SwapLeft.mk (h.backward) (h.forward) (h.primary_bound.symm) (fun C => ⟨(h.labels C).1.symm, (h.labels C).2.symm⟩) (?_))
  obtain ⟨R, hR, hRX, hxR, hyR, hF⟩ := h.extension
  have hxy : x ≠ y := fun e => hyR (e ▸ hxR)
  let U := insert y (R.erase x)
  have hU : U = (insert y R).erase x := by
    ext a
    simp only [U, mem_insert, mem_erase]
    have h : a = y → a ≠ x := fun e => e.symm ▸ hxy.symm
    tauto
  have he : insert x U = insert y R := by
    dsimp only [U]
    rw [insert_comm, insert_erase hxR]
  refine ⟨U, hU.symm ▸ five_erase hF (mem_insert_of_mem hxR), ?_, mem_insert_self _ _, ?_, he.symm ▸ hF⟩
  · rw [h.forward.left_eq]
    exact insert_subset_insert _ (fun a ha => mem_erase.mpr ⟨(mem_erase.mp ha).1, hRX (mem_of_mem_erase ha)⟩)
  · rw [hU]
    exact notMem_erase _ _

lemma FirstFamily.fill_left_free {s : State G} (F : FirstFamily G) (hG : Host G)
    (hs : s ∈ F.carrier) {v : V} (hv : v ∈ s.vacancies) (ho : s.OpenLeft v) :
    (s.fillLeft hv ho).FreeLeft v ∧ (s.fillLeft hv ho).ReleasableLeft v := by
  let t := s.fillLeft hv ho
  have hst : FirstStep s t := FirstStep.fillLeft hv ho
  have ht := F.closed hs hst
  have hy : v ∉ s.left := fun h => Finset.disjoint_left.mp s.sepLeft h hv
  refine ⟨?_, ?_⟩
  · intro C hC hreq hmem
    have hreq' : ¬ s.OptionalLeft C := fun h => hreq ((F.optional s hs t ht false C).mp h)
    have hC' := (F.required s hs t ht false C hreq').mpr hC
    obtain ⟨K, hKD, hK, _⟩ := (incidence_iff_present hG (F.primary s hs) hv).mpr ⟨hC', hmem⟩
    exact ho K hKD hK
  · have he := le_antisymm (F.primary s hs t) (F.primary t ht s)
    change (alpha G s.left + alpha G s.right + 5 * s.vacancies.card) =
      alpha G (insert v s.left) + alpha G s.right + 5 * (s.vacancies.erase v).card at he
    rw [card_erase_of_mem hv] at he
    have hpos := card_pos.mpr ⟨v, hv⟩
    change (alpha G (insert v s.left) : ℤ) - alpha G ((insert v s.left).erase v) = 5
    rw [erase_insert hy]
    omega

private lemma FirstFamily.fill_right_free {s : State G} (F : FirstFamily G) (hG : Host G)
    (hs : s ∈ F.carrier) {v : V} (hv : v ∈ s.vacancies) (ho : s.swap.OpenLeft v) :
    (s.swap.fillLeft hv ho).FreeLeft v ∧ (s.swap.fillLeft hv ho).ReleasableLeft v := by
  let t := (s.swap.fillLeft hv ho).swap
  have hst : FirstStep s t := FirstStep.fillRight hv ho
  have ht := F.closed hs hst
  have hy : v ∉ s.right := fun h => Finset.disjoint_left.mp s.sepRight h hv
  refine ⟨?_, ?_⟩
  · intro C hC hreq hmem
    have hreq' : ¬ s.swap.OptionalLeft C := fun h => hreq (by
      have h := (F.optional s hs t ht true C).mp h
      change t.swap.OptionalLeft C at h
      simpa only [t, swap_twice] using h)
    have hC' := (F.required s hs t ht true C hreq').mpr hC
    obtain ⟨K, hKD, hK, _⟩ := (incidence_iff_present hG (primary_swap (F.primary s hs)) hv).mpr ⟨hC', hmem⟩
    exact ho K hKD hK
  · have he := le_antisymm (F.primary s hs t) (F.primary t ht s)
    change (alpha G s.left + alpha G s.right + 5 * s.vacancies.card) =
      alpha G s.left + alpha G (insert v s.right) + 5 * (s.vacancies.erase v).card at he
    rw [card_erase_of_mem hv] at he
    have hpos := card_pos.mpr ⟨v, hv⟩
    change (alpha G (insert v s.right) : ℤ) - alpha G ((insert v s.right).erase v) = 5
    rw [erase_insert hy]
    omega



/-- Each occupant of a present label belongs to a pack witnessing that label. -/
lemma present_occupant_pack {s : State G} (hG : Host G) {C : Finset V} {a : V}
    (hC : Present (G := G) s.left C) (ha : a ∈ s.left ∩ C) :
    ∃ R, LabelledPack (G := G) s.left R C ∧ a ∈ R := by
  obtain ⟨R, hRX, hR, F, hF, hRF, rfl⟩ := hC
  obtain ⟨haX, haC⟩ := mem_inter.mp ha
  by_cases haR : a ∈ R
  · exact ⟨R, ⟨hRX, hR, F, hF, hRF, rfl⟩, haR⟩
  have hn : ∃ b ∈ R, ¬ G.Adj a b := by
    by_contra hn
    push Not at hn
    exact s.freeLeft _ (insert_subset haX hRX) (pack_extend hR haR hn)
  obtain ⟨b, hbR, hab⟩ := hn
  have hRC : R ⊆ fiveClass G F := hRF.trans (FiveReach.subset_class .refl hF)
  rcases (hG.l29 hF).1 with ⟨hC, _, _⟩ | ⟨U, T, hUT, hcore, _⟩
  · exact False.elim (hab (hC a haC b (hRC hbR) (fun h => haR (h ▸ hbR))))
  · rw [hUT] at haC hRC
    have haT : a ∈ T := (mem_union.mp haC).resolve_left
      (fun h => hab (hcore.u a h b (hRC hbR) (fun e => haR (e.symm ▸ hbR))))
    have hbT : b ∈ T := (mem_union.mp (hRC hbR)).resolve_left
      (fun h => hab (hcore.hCT b h a haT).symm)
    have hRU : R.erase b ⊆ U := by
      intro z hz
      exact (mem_union.mp (hRC (mem_of_mem_erase hz))).resolve_right (fun h =>
        hcore.hT z h b hbT (hR.1 z (mem_of_mem_erase hz) b hbR (mem_erase.mp hz).1))
    let P := insert a (R.erase b)
    have hP : Pack G P :=
      ⟨(hR.1.sub (erase_subset _ _)).insert (fun z hz _ => (hcore.hCT z (hRU hz) a haT).symm),
        by rw [card_insert_of_notMem (fun h => haR (mem_of_mem_erase h)), card_erase_of_mem hbR, hR.2]⟩
    have hPX : P ⊆ s.left := insert_subset haX ((erase_subset _ _).trans hRX)
    have hPcl : P ⊆ U ∪ T := insert_subset (mem_union_right _ haT) (hRU.trans subset_union_left)
    obtain ⟨z, hzU, hzR⟩ : ∃ z ∈ U, z ∉ R.erase b := by
      have hne : ¬ U ⊆ R.erase b := fun h => by
        have hc := card_le_card h
        rw [card_erase_of_mem hbR, hR.2] at hc
        have := hcore.c4
        omega
      exact not_subset.mp hne
    have hza : z ≠ a := fun h => Finset.disjoint_left.mp hcore.disj hzU (h.symm ▸ haT)
    have hzP : z ∉ P := fun h => (mem_insert.mp h).elim hza hzR
    have hL := pack_extend hP hzP (fun p hp => hcore.u z hzU p (hPcl hp) (fun e => hzP (e ▸ hp)))
    have hsub : insert z P ⊆ fiveClass G F := hUT.symm ▸ insert_subset (mem_union_left _ hzU) hPcl
    exact ⟨P, ⟨hPX, hP, insert z P, hL, subset_insert _ _,
      (hG.reach_of_class_subset hF hL hsub).class_eq.symm⟩, mem_insert_self _ _⟩


lemma l44_at_four {s : State G} (hG : Host G) (hs : s.Primary) {v : V} {C : Finset V}
    (hv : v ∈ s.vacancies) (hI : Incidence (G := G) s.left v C) (h4 : (nb G s.left v).card = 4) :
    s.left ∩ C = nb G s.left v ∧ Pack G (s.left ∩ C) ∧
      ∀ D, D ≠ C → Present (G := G) s.left D → Disjoint (s.left ∩ C) (s.left ∩ D) := by
  obtain ⟨F, hFD, hF, hFC⟩ := hI
  have hvF := five_contains_vacancy hF hFD
  have hFv : F.erase v ⊆ nb G s.left v := by
    intro a ha
    obtain ⟨hne, haF⟩ := mem_erase.mp ha
    exact mem_nb.mpr ⟨(mem_insert.mp (hFD haF)).resolve_left hne, hF.1 v hvF a haF hne.symm⟩
  have he := eq_of_subset_of_card_le hFv (by rw [card_erase_of_mem hvF, hF.2, h4])
  have hpack := he ▸ five_erase hF hvF
  have hRed := (l34_four hG hs hv hF hFD h4).2.1
  have hPresent : Present (G := G) s.left C :=
    ((incidence_iff_present hG hs hv).mp ⟨F, hFD, hF, hFC⟩).1
  have hsub : nb G s.left v ⊆ s.left ∩ C := fun a ha => mem_inter.mpr
    ⟨nb_sub _ _ ha, hFC ▸ FiveReach.subset_class .refl hF (mem_of_mem_erase (he.symm ▸ ha))⟩
  have hboundary : s.left ∩ C = nb G s.left v := by
    apply Subset.antisymm _ hsub
    intro a ha
    obtain ⟨R, hR, haR⟩ := present_occupant_pack hG hPresent ha
    have haN : v ∈ C := hFC ▸ FiveReach.subset_class .refl hF hvF
    exact mem_nb.mpr ⟨(mem_inter.mp ha).1, (l35 hG hs hv hR haN).1 a haR⟩
  refine ⟨hboundary, hboundary.symm ▸ hpack, ?_⟩
  intro D hne hD
  apply Finset.disjoint_left.mpr
  intro a ha haD
  obtain ⟨R', hp', haR'⟩ := present_occupant_pack hG hD haD
  have hf : R' = F.erase v := by
    by_contra hn
    exact Finset.disjoint_left.mp (red_isolated hRed hp'.2.1 hp'.1 hn)
      (he.symm ▸ hboundary ▸ ha) haR'
  obtain ⟨K', hK', hRK', hKD'⟩ := hp'.2.2
  exact hne (hKD'.symm.trans ((five_class_of_pack hK' hF hp'.2.1 hRK'
    (hf.symm ▸ erase_subset _ _)).trans hFC))

private lemma DirectReplacement.right_eq {s t : State G} {x y : V} (h : s.DirectReplacement t x y) :
    t.right = insert x (s.right.erase y) := by
  obtain ⟨r, he, hv, ho, rfl⟩ := h.exchange
  change r.left = _
  rw [he.left_eq]
  change (insert x s.right).erase y = _
  have hyY : y ∈ s.right := he.occupied
  have hn : x ≠ y := fun e => Finset.disjoint_left.mp s.sepSides h.occupied (e.symm ▸ hyY)
  ext a
  simp only [mem_insert, mem_erase]
  have h : a = x → a ≠ y := fun e => e.symm ▸ hn
  tauto

private lemma DirectReplacement.entrant_side {s t : State G} {x y : V} (h : s.DirectReplacement t x y) :
    y ∈ s.right := by
  obtain ⟨r, he, _, _, _⟩ := h.exchange
  exact he.occupied

private lemma same_card_inter_of_substitute {X C : Finset V} {x y : V}
    (hx : x ∈ X) (hy : y ∉ X) (he : x ∈ C ↔ y ∈ C) :
    (X ∩ C).card = (insert y (X.erase x) ∩ C).card := by
  have hne : y ≠ x := fun e => hy (e.symm ▸ hx)
  by_cases hxC : x ∈ C
  · have hyC := he.mp hxC
    have hi : insert y (X.erase x) ∩ C = insert y ((X ∩ C).erase x) := by
      ext a
      simp only [mem_insert, mem_inter, mem_erase]
      have h1 : a = y → a ∈ C := fun e => e.symm ▸ hyC
      tauto
    rw [hi, card_insert_of_notMem (fun h => hy (mem_inter.mp (mem_of_mem_erase h)).1),
      card_erase_of_mem (mem_inter.mpr ⟨hx, hxC⟩)]
    have := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, hxC⟩⟩
    omega
  · congr 1
    have hyC : y ∉ C := fun h => hxC (he.mpr h)
    ext a
    simp only [mem_insert, mem_inter, mem_erase]
    have h1 : a ∈ C → a ≠ x := fun h e => hxC (e ▸ h)
    have h2 : a ∈ C → a ≠ y := fun h e => hyC (e ▸ h)
    tauto

private lemma SwapLeft.occupants {s t : State G} {x y : V} (h : s.SwapLeft t x y)
    (hG : Host G) (hs : s.Primary) {C : Finset V} (right : Bool)
    (hC : Present (G := G) (s.side right) C) :
    (s.side right ∩ C).card = (t.side right ∩ C).card := by
  have ht : t.Primary := fun u => h.primary_bound ▸ hs u
  have hl {s t : State G} {x y : V} (h : s.SwapLeft t x y) (hs : s.Primary)
      (hC : Present (G := G) s.left C) (hx : x ∈ C) : y ∈ C := by
    obtain ⟨P, hP, hxP⟩ := present_occupant_pack hG hC (mem_inter.mpr ⟨h.forward.occupied, hx⟩)
    obtain ⟨R, hR, hRX, hxR, _, hF⟩ := h.extension
    have hp : LabelledPack (G := G) s.left R (fiveClass G (insert y R)) :=
      ⟨hRX, hR, insert y R, hF, subset_insert _ _, rfl⟩
    have he := l41_unique hG hs h.forward.full h.forward.releasable hP hp hxP hxR
    obtain ⟨K, hK, hPK, hKC⟩ := hP.2.2
    have heC := five_class_of_pack hF hK hR (subset_insert _ _) (he ▸ hPK)
    exact hKC ▸ heC ▸ FiveReach.subset_class .refl hF (mem_insert_self _ _)
  have hr {s t : State G} {x y : V} (h : s.SwapLeft t x y) (hs : s.Primary)
      (hC : Present (G := G) s.right C) (hy : y ∈ C) : x ∈ C := by
    obtain ⟨P, hP, hyP⟩ := present_occupant_pack (s := s.swap) hG hC
      (mem_inter.mpr ⟨h.forward.entrant_side, hy⟩)
    let Q := nb G s.right x
    obtain ⟨R, hR, hRX, hxR, hyR, hF⟩ := h.extension
    obtain ⟨hyQ, _⟩ := l41_extension_class hG hs h.forward.full hR hRX hxR h.forward.releasable hyR hF
    have hQ : Pack G Q := (releasable_support hG hs h.forward.occupied h.forward.releasable).2.2.2.1
    have he : P = Q := by
      by_contra hn
      exact Finset.disjoint_left.mp (red_isolated (support_red hG hs h.forward.occupied h.forward.releasable)
        hP.2.1 hP.1 hn) hyQ hyP
    have hxQ : x ∉ Q := fun h => (mem_nb.mp h).2.ne rfl
    have hK := pack_extend hQ hxQ (fun a ha => (mem_nb.mp ha).2)
    obtain ⟨L, hL, hPL, hLC⟩ := hP.2.2
    have hQL : Q ⊆ L := he ▸ hPL
    have heC := five_class_of_pack hK hL hQ (subset_insert _ _) hQL
    exact hLC ▸ heC ▸ FiveReach.subset_class .refl hK (mem_insert_self _ _)
  have hyX : y ∉ s.left := fun hy => Finset.disjoint_left.mp s.sepSides hy h.forward.entrant_side
  have hxY : x ∉ s.right := fun hx => Finset.disjoint_left.mp s.sepSides h.forward.occupied hx
  cases right
  · change Present (G := G) s.left C at hC
    change (s.left ∩ C).card = (t.left ∩ C).card
    rw [h.forward.left_eq]
    exact same_card_inter_of_substitute h.forward.occupied hyX
      ⟨hl h hs hC, hl h.symm ht ((h.labels C).1.mp hC)⟩
  · change Present (G := G) s.right C at hC
    change (s.right ∩ C).card = (t.right ∩ C).card
    rw [h.forward.right_eq]
    exact same_card_inter_of_substitute h.forward.entrant_side hxY
      ⟨hr h hs hC, hr h.symm ht ((h.labels C).2.mp hC)⟩

private lemma erase_inter_of_notMem {A C : Finset V} {x : V} (h : x ∉ C) :
    A.erase x ∩ C = A ∩ C := by
  ext a
  simp only [mem_inter, mem_erase]
  have h' : a ∈ C → a ≠ x := fun ha e => h (e ▸ ha)
  tauto

private lemma insert_inter_of_notMem {A C : Finset V} {x : V} (h : x ∉ C) :
    insert x A ∩ C = A ∩ C := by
  ext a
  simp only [mem_inter, mem_insert]
  have h' : a ∈ C → a ≠ x := fun ha e => h (e ▸ ha)
  tauto

private lemma FirstFamily.step_occupants (F : FirstFamily G) (hG : Host G) {s t : State G}
    (hs : s ∈ F.carrier) (h : FirstStep s t) (right : Bool) {C : Finset V}
    (hC : Present (G := G) (s.side right) C)
    (hreq : ¬ (if right then s.swap.OptionalLeft C else s.OptionalLeft C)) :
    (s.side right ∩ C).card = (t.side right ∩ C).card := by
  have ht := F.closed hs h
  have hreq' : ¬ (if right then t.swap.OptionalLeft C else t.OptionalLeft C) :=
    fun h => hreq ((F.optional s hs t ht right C).mpr h)
  have hC' := (F.required s hs t ht right C hreq).mp hC
  cases h with
  | releaseLeft hx _ hf _ =>
    cases right
    · exact congrArg Finset.card (erase_inter_of_notMem (hf C hC hreq)).symm
    · rfl
  | releaseRight hx _ hf _ =>
    cases right
    · rfl
    · exact congrArg Finset.card (erase_inter_of_notMem (hf C hC hreq)).symm
  | exchange h =>
    exact (VacancyStep.label_invariant h hG (F.primary _ hs) right C).2 hC
  | fillLeft hv ho =>
    cases right
    · have hf := (F.fill_left_free hG hs hv ho).1
      exact congrArg Finset.card (insert_inter_of_notMem (hf C hC' hreq')).symm
    · rfl
  | fillRight hv ho =>
    cases right
    · rfl
    · have hf := (F.fill_right_free hG hs hv ho).1
      exact congrArg Finset.card (insert_inter_of_notMem (hf C hC' (by
        simpa only [if_true, Bool.true_eq, swap_twice] using hreq'))).symm
  | swapLeft h => exact h.occupants hG (F.primary _ hs) right hC
  | swapRight h =>
    cases right
    · exact h.occupants hG (primary_swap (F.primary _ hs)) true hC
    · exact h.occupants hG (primary_swap (F.primary _ hs)) false hC

/-- The occupant count of a present required label is constant in the first family. -/
lemma FirstFamily.l44_occupant_count (F : FirstFamily G) (hG : Host G) {s t : State G}
    (hs : s ∈ F.carrier) (ht : t ∈ F.carrier) (right : Bool) {C : Finset V}
    (hC : Present (G := G) (s.side right) C)
    (hreq : ¬ (if right then s.swap.OptionalLeft C else s.OptionalLeft C)) :
    (s.side right ∩ C).card = (t.side right ∩ C).card := by
  have h := F.connected s hs t ht
  induction h with
  | refl => rfl
  | @tail b c hab hbc ih =>
    have hbF : b ∈ F.carrier := by
      clear ih ht hbc
      induction hab with
      | refl => exact hs
      | tail _ hab ih => exact F.closed ih hab
    have hcB := (F.required s hs b hbF right C hreq).mp hC
    have hreqB : ¬ (if right then b.swap.OptionalLeft C else b.OptionalLeft C) :=
      fun h => hreq ((F.optional s hs b hbF right C).mpr h)
    exact (ih hbF).trans (F.step_occupants hG hbF hbc right hcB hreqB)



/-- An active label has four occupants in every state of the first family. -/
lemma FirstFamily.l44_active_card (F : FirstFamily G) (hG : Host G)
    {s : State G} (hs : s ∈ F.carrier) {right : Bool} {C : Finset V} (hA : F.Active right C) :
    (s.side right ∩ C).card = 4 := by
  obtain ⟨t, ht, v, hv, hi, h4⟩ := hA
  have hR : Present (G := G) (t.side right) C ∧
      ¬ (if right then t.swap.OptionalLeft C else t.OptionalLeft C) ∧
      t.side right ∩ C = nb G (t.side right) v := by
    cases right
    · exact ⟨((incidence_iff_present hG (F.primary t ht) hv).mp hi).1,
        fun h => optional_not_incident hG hv h hi, (l44_at_four hG (F.primary t ht) hv hi h4).1⟩
    · exact ⟨((incidence_iff_present hG (primary_swap (F.primary t ht)) hv).mp hi).1,
        fun h => optional_not_incident hG (s := t.swap) hv h hi,
          (l44_at_four hG (primary_swap (F.primary t ht)) hv hi h4).1⟩
  rw [← F.l44_occupant_count hG ht hs right hR.1 hR.2.1, hR.2.2, h4]

/-- The four occupants of an active label always form a witnessing pack. -/
lemma FirstFamily.l44_active_pack (F : FirstFamily G) (hG : Host G)
    {s : State G} (hs : s ∈ F.carrier) {right : Bool} {C : Finset V} (hA : F.Active right C) :
    LabelledPack (G := G) (s.side right) (s.side right ∩ C) C := by
  have h4 := F.l44_active_card hG hs hA
  obtain ⟨t, ht, v, hv, hi, hf⟩ := hA
  have ho : ¬ (if right then t.swap.OptionalLeft C else t.OptionalLeft C) := by
    cases right
    · exact fun h => optional_not_incident hG hv h hi
    · exact fun h => optional_not_incident hG (s := t.swap) hv h hi
  have hP : Present (G := G) (t.side right) C := by
    cases right
    · exact ((incidence_iff_present hG (F.primary t ht) hv).mp hi).1
    · exact ((incidence_iff_present hG (primary_swap (F.primary t ht)) hv).mp hi).1
  obtain ⟨R, hRY, hR, K, hK, hRK, he⟩ := (F.required t ht s hs right C ho).mp hP
  have hRC : R ⊆ C := he ▸ hRK.trans (FiveReach.subset_class .refl hK)
  have heR : R = s.side right ∩ C := eq_of_subset_of_card_le (fun a ha => mem_inter.mpr ⟨hRY ha, hRC ha⟩)
    (by rw [h4, hR.2])
  exact heR ▸ ⟨hRY, hR, K, hK, hRK, he⟩


end State

end

end BK

namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace State


def chooseMarkIndex (F : FirstFamily G)
    (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D)) (v : V) : MarkIndex V :=
  if h : ∃ k, ValidMarkIndex F split v k then Classical.choose h else MarkIndex.paired ∅ ∅



lemma SoleRequiredAt.swap {s : State G} {v : V} {i : RequiredLabel V}
    (h : s.SoleRequiredAt v i) : s.swap.SoleRequiredAt v (!i.1, i.2) := by
  have equiv (b : Bool) (C : Finset V) : s.swap.RequiredAt (b,C) ↔ s.RequiredAt (!b,C) := by
    cases b
    · rfl
    · change (Present (G := G) s.left C ∧ ¬ s.swap.swap.OptionalLeft C) ↔
        (Present (G := G) s.left C ∧ ¬ s.OptionalLeft C)
      rw [swap_involutive]
  obtain ⟨b,C⟩ := i
  refine ⟨(equiv (!b) C).mpr ?_, h.2.1, ?_⟩
  · simpa only [Bool.not_not] using h.1
  · rintro ⟨d,D⟩ hd hv
    have e := h.2.2 (!d,D) ((equiv d D).mp hd) hv
    have hDC : D = C := congrArg Prod.snd e
    exact Prod.ext (by simpa only [Bool.not_not] using congrArg (fun k : RequiredLabel V => !k.1) e) hDC


end State

end

end BK

namespace BK.State

open Finset
open scoped Classical

noncomputable section

variable {V I : Type} [DecidableEq V] [DecidableEq I]

inductive IndexWalk (index : V → I) : I → I → List (V × V) → Prop
  | nil (a : I) : IndexWalk index a a []
  | cons {e : V × V} {b : I} {es : List (V × V)} :
      IndexWalk index (index e.2) b es → IndexWalk index (index e.1) b (e :: es)



structure IndexTrail (V I : Type) where
  edges : Finset (V × V)
  start : I
  finish : I
  deriving DecidableEq

def IndexTrail.Valid (p : IndexTrail V I) (index : V → I) : Prop :=
  p.edges.Nonempty ∧ ∃ es : List (V × V), es.Nodup ∧ es.toFinset = p.edges ∧
    IndexWalk index p.start p.finish es

def IndexTrail.ends (p : IndexTrail V I) : Finset I :=
  if p.start = p.finish then ∅ else {p.start, p.finish}

def IndexTrail.score (p : IndexTrail V I) : ℕ := 3 ^ p.edges.card

def trailScore (T : Finset (IndexTrail V I)) : ℕ := ∑ p ∈ T, p.score


def TrailPartition (index : V → I) (T : Finset (IndexTrail V I)) : Prop :=
  (∀ p ∈ T, p.Valid index) ∧
  (T : Set (IndexTrail V I)).PairwiseDisjoint IndexTrail.edges ∧
  (T : Set (IndexTrail V I)).PairwiseDisjoint IndexTrail.ends


variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

section Splice

variable {index : V → I}

end Splice

section Balance


lemma MarkIndexing.exists_balancedState {F : FirstFamily G} {M : MarkMatching G}
    (J : MarkIndexing F M) (H : Bool → Finset V) (root base : State G)
    (h : ∃ s, FullMarkedState F H M root base s) : ∃ s, J.BalancedState H root base s := by
  let : Fintype (State G) := Fintype.ofInjective (fun s : State G => (s.left,s.right,s.vacancies))
    (by
      intro s t he
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg (fun a => a.2.1) he
      have h₃ := congrArg (fun a => a.2.2) he
      cases s
      cases t
      dsimp at h₁ h₂ h₃
      subst_vars
      rfl)
  exact Set.exists_min_image _ (J.balanceScore H) (Set.toFinite _) h



end Balance

end

end BK.State

namespace BK

open Finset
open scoped Classical

noncomputable section

lemma densityH1_iff_r3 : DensityH1 ↔
    ∀ (U : Type) [Fintype U] (J : SimpleGraph U),
      ¬ J.Colorable 4 → (∀ T : J.Subgraph, T ≠ ⊤ → T.coe.Colorable 4) →
      ¬ (∀ P : (W : Type) → SimpleGraph W → Prop,
        (∀ (W : Type) (K : SimpleGraph W), Nonempty (K ≃g (⊤ : SimpleGraph (Fin 5))) → P W K) →
        (∀ (M N W : Type) (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
          (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W),
          P M A → P N B → A.Adj x y → (∃ n ∈ S, B.Adj z n) → (∃ n ∉ S, B.Adj z n) →
          (∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y)) →
          (∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n') →
          (∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔
            B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S)) → P W K) →
        P U J) →
      18 * Fintype.card U ≤ 8 * J.edgeSet.ncard + 4 := by
  simp only [DensityH1, FiveOre, OreComposition, and_imp]

variable {U : Type} [Fintype U] [DecidableEq U] (J : SimpleGraph U) [DecidableRel J.Adj]

def highs : Finset U := univ.filter (fun v => J.degree v = 5)

def lows : Finset U := univ \ highs J

lemma lows_card_add_highs_card : (lows J).card + (highs J).card = Fintype.card U := by
  rw [lows,card_sdiff_add_card_eq_card (subset_univ _),card_univ]

lemma lows_degree (hmin : ∀ v, 4 ≤ J.degree v) (hmax : ∀ v, J.degree v ≤ 5)
    {v : U} (hv : v ∈ lows J) : J.degree v = 4 := by
  have hn : J.degree v ≠ 5 := fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have := hmin v
  have := hmax v
  omega

private lemma sum_degree_highs :
    ∑ v ∈ highs J, J.degree v = (highs J).card * 5 := by
  calc
    _ = ∑ _v ∈ highs J, (5 : ℕ) := sum_congr rfl fun v hv => (mem_filter.mp hv).2
    _ = _ := by simp

private lemma sum_degree_lows (hmin : ∀ v, 4 ≤ J.degree v) (hmax : ∀ v, J.degree v ≤ 5) :
    ∑ v ∈ lows J, J.degree v = (lows J).card * 4 := by
  calc
    _ = ∑ _v ∈ lows J, (4 : ℕ) := sum_congr rfl fun v hv => lows_degree J hmin hmax hv
    _ = _ := by simp

/-- The low/high degree sum and its parity consequence. -/
lemma low_high_degree_sum (hmin : ∀ v, 4 ≤ J.degree v) (hmax : ∀ v, J.degree v ≤ 5) :
    2 * J.edgeFinset.card = 4 * (lows J).card + 5 * (highs J).card ∧ Even (highs J).card := by
  have hsum := J.sum_degrees_eq_twice_card_edges
  have hUnion : highs J ∪ lows J = univ := union_sdiff_of_subset (subset_univ _)
  have hd : Disjoint (highs J) (lows J) := disjoint_sdiff
  rw [← hUnion, sum_union hd, sum_degree_highs J, sum_degree_lows J hmin hmax] at hsum
  refine ⟨by omega,⟨(highs J).card / 2,?_⟩⟩
  omega

lemma degree_density_identity (hmin : ∀ v, 4 ≤ J.degree v) (hmax : ∀ v, J.degree v ≤ 5) :
    (9 : ℤ) * Fintype.card U - 4 * J.edgeFinset.card = (lows J).card - (highs J).card := by
  have he := (low_high_degree_sum J hmin hmax).1
  have hc := lows_card_add_highs_card J
  omega

/-- The non-Ore branch of (10), with H1 passed as an argument. -/
lemma non_ore_density (h1 : DensityH1) (hn : ¬ J.Colorable 4)
    (hm : ∀ T : J.Subgraph, T ≠ ⊤ → T.coe.Colorable 4) (hOre : ¬ FiveOre J)
    (hmin : ∀ v, 4 ≤ J.degree v) (hmax : ∀ v, J.degree v ≤ 5) :
    (lows J).card ≤ (highs J).card + 2 := by
  have hd := h1 U J hn hm hOre
  have he : J.edgeSet.ncard = J.edgeFinset.card := by
    rw [← J.coe_edgeFinset,Set.ncard_coe_finset]
  rw [he] at hd
  have h := degree_density_identity J hmin hmax
  omega


private lemma nb_card_induce (A : Finset U) (v : (A : Set U)) :
    (J.induce (A : Set U)).degree v = (nb J A v).card := by
  let f : (A : Set U) ↪ U := Function.Embedding.subtype _
  have he : ((J.induce (A : Set U)).neighborFinset v).map f = nb J A v := by
    ext w
    simp [f,mem_nb,and_comm]
  rw [← he, card_map]
  rfl

private lemma sum_nb_internal (A : Finset U) :
    ∑ v ∈ A, (nb J A v).card = 2 * (J.induce (A : Set U)).edgeFinset.card := by
  have hd := (J.induce (A : Set U)).sum_degrees_eq_twice_card_edges
  simp_rw [nb_card_induce J A] at hd
  rw [univ_eq_attach] at hd
  exact (sum_attach A (fun v => (nb J A v).card)).symm.trans hd

private lemma sum_nb_cross (A B : Finset U) :
    ∑ v ∈ A, (nb J B v).card = ∑ w ∈ B, (nb J A w).card := by
  have eq (T : Finset U) (v : U) : (nb J T v).card = ∑ w ∈ T, if J.Adj v w then 1 else 0 := by
    simp [nb, sum_boole]
  simp_rw [eq]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun v _ => by exact if_congr (J.adj_comm v w) rfl rfl

private lemma nb_card_partition (v : U) :
    J.degree v = (nb J (lows J) v).card + (nb J (highs J) v).card := by
  have hd : J.neighborFinset v = (nb J (lows J) v) ∪ (nb J (highs J) v) := by
    ext w
    by_cases h : w ∈ highs J
    · simp [mem_nb, lows, h]
    · simp [mem_nb, lows, h]
  have disj : Disjoint (nb J (lows J) v) (nb J (highs J) v) := by
    apply disjoint_left.mpr
    intro w hw hw'
    exact (mem_sdiff.mp (mem_nb.mp hw).1).2 (mem_nb.mp hw').1
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hd, card_union_of_disjoint disj]


lemma l61_low_edge_bound (hmin : ∀ v, 4 ≤ J.degree v) (hmax : ∀ v, J.degree v ≤ 5)
    (hD : (lows J).card ≤ (highs J).card + 2)
    (hHigh : ∀ v ∈ highs J, (nb J (highs J) v).card ≤ 1) :
    (J.induce (lows J : Set U)).edgeFinset.card ≤ 4 := by
  have hl := sum_degree_lows J hmin hmax
  have hh := sum_degree_highs J
  simp_rw [nb_card_partition J, sum_add_distrib] at hl hh
  rw [sum_nb_cross J (highs J) (lows J)] at hh
  have hBound : ∑ v ∈ highs J, (nb J (highs J) v).card ≤ (highs J).card := by
    simpa using (sum_le_sum hHigh)
  have hL := sum_nb_internal J (lows J)
  omega


lemma colorable_two_of_degree_le_one (hd : ∀ v, J.degree v ≤ 1) : J.Colorable 2 := by
  let e := Fintype.equivFin U
  let c : U → Fin 2 := fun v => if ∃ w, J.Adj v w ∧ e w < e v then 1 else 0
  refine ⟨⟨c, ?_⟩⟩
  intro v w hvw
  have adjUnique {v w z : U} (hw : J.Adj v w) (hz : J.Adj v z) : w = z :=
    card_le_one.mp (hd v) _ ((J.mem_neighborFinset v w).mpr hw) _ ((J.mem_neighborFinset v z).mpr hz)
  have order {v w : U} (hv : J.Adj v w) (hlt : e v < e w) : c v = 0 ∧ c w = 1 := by
    have hn : ¬ ∃ z, J.Adj v z ∧ e z < e v := fun ⟨z,hz,hlt'⟩ =>
      (not_lt_of_ge hlt.le) (adjUnique hv hz ▸ hlt')
    exact ⟨if_neg hn, if_pos ⟨v,hv.symm,hlt⟩⟩
  rcases lt_or_gt_of_ne (fun h => hvw.ne (e.injective h)) with h | h
  · obtain ⟨h₁,h₂⟩ := order hvw h
    rw [h₁,h₂]
    decide
  · obtain ⟨h₁,h₂⟩ := order hvw.symm h
    rw [h₁,h₂]
    decide



lemma two_color_sparse_triangle_free (S : Finset U)
    (hMass : ∑ v ∈ S, (nb J S v).card ≤ 8)
    (hTriangle : ∀ v ∈ S, ∀ w ∈ S, ∀ z ∈ S, J.Adj v w → J.Adj v z → ¬ J.Adj w z) :
    ∃ c : U → Fin 2, PC J S c := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hEmpty : S = ∅
    · subst S
      exact ⟨fun _ => 0, by simp [PC]⟩
    by_cases h : ∃ v ∈ S, (nb J S v).card ≤ 1
    · obtain ⟨v,hv,hvDeg⟩ := h
      let T := S.erase v
      have hTS : T ⊂ S := erase_ssubset hv
      have hTmass : ∑ w ∈ T, (nb J T w).card ≤ 8 := by
        calc
          _ ≤ ∑ w ∈ T, (nb J S w).card :=
            sum_le_sum fun _ _ => card_le_card (nb_mono hTS.le _)
          _ ≤ ∑ w ∈ S, (nb J S w).card := sum_le_sum_of_subset hTS.le
          _ ≤ 8 := hMass
      obtain ⟨c,hc⟩ := ih T hTS hTmass
        (fun v hv w hw z hz => hTriangle v (hTS.le hv) w (hTS.le hw) z (hTS.le hz))
      obtain ⟨color,hColor⟩ : ∃ k : Fin 2, ∀ w ∈ nb J S v, k ≠ c w := by
        by_cases he : (nb J S v).Nonempty
        · obtain ⟨w,hw⟩ := he
          have hn : ∃ k : Fin 2, k ≠ c w :=
            ⟨if c w = 0 then 1 else 0, by split <;> simp_all [Ne.symm]⟩
          obtain ⟨k,hk⟩ := hn
          exact ⟨k,fun z hz => (card_le_one.mp hvDeg w hw z hz) ▸ hk⟩
        · exact ⟨0,fun w hw => False.elim (he ⟨w,hw⟩)⟩
      refine ⟨Function.update c v color,?_⟩
      intro x hx y hy hxy
      by_cases ex : x = v
      · subst x
        rw [Function.update_self,Function.update_of_ne hxy.ne.symm]
        exact hColor y (mem_nb.mpr ⟨hy,hxy⟩)
      by_cases ey : y = v
      · subst y
        rw [Function.update_self,Function.update_of_ne hxy.ne]
        exact (hColor x (mem_nb.mpr ⟨hx,hxy.symm⟩)).symm
      rw [Function.update_of_ne ex,Function.update_of_ne ey]
      exact hc x (mem_erase.mpr ⟨ex,hx⟩) y (mem_erase.mpr ⟨ey,hy⟩) hxy
    · push Not at h
      obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr hEmpty
      have hCard : S.card ≤ 4 := by
        have hl : ∑ _v ∈ S, (2 : ℕ) ≤ ∑ v ∈ S, (nb J S v).card :=
          sum_le_sum fun w hw => h w hw
        rw [sum_const_nat (fun _ _ => rfl)] at hl
        omega
      let N := nb J S v
      let R := S \ N
      have hR : R.card ≤ 2 := by
        change (S \ nb J S v).card ≤ 2
        have hh := h v hv
        have hC := card_sdiff_add_card_eq_card (nb_sub (G := J) S v)
        omega
      have hvR : v ∈ R := mem_sdiff.mpr ⟨hv,fun h => (mem_nb.mp h).2.ne rfl⟩
      have hNind : ∀ x ∈ N, ∀ y ∈ N, ¬ J.Adj x y := fun x hx y hy =>
        hTriangle v hv x (mem_nb.mp hx).1 y (mem_nb.mp hy).1 (mem_nb.mp hx).2 (mem_nb.mp hy).2
      have hRind : ∀ x ∈ R, ∀ y ∈ R, ¬ J.Adj x y := by
        intro x hx y hy hxy
        have hxv : x ≠ v := fun e => (mem_sdiff.mp hy).2 (mem_nb.mpr ⟨(mem_sdiff.mp hy).1,e ▸ hxy⟩)
        have hyv : y ≠ v := fun e => (mem_sdiff.mp hx).2 (mem_nb.mpr ⟨(mem_sdiff.mp hx).1,e ▸ hxy.symm⟩)
        have sub : ({x,y,v} : Finset U) ⊆ R := insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hvR))
        have hc := card_le_card sub
        rw [card_insert_of_notMem (by simp [hxy.ne,hxv]),card_pair hyv] at hc
        omega
      let c : U → Fin 2 := fun x => if x ∈ N then 1 else 0
      refine ⟨c,?_⟩
      intro x hx y hy hxy
      by_cases hxN : x ∈ N <;> by_cases hyN : y ∈ N
      · exact False.elim (hNind x hxN y hyN hxy)
      · simp [c,hxN,hyN]
      · simp [c,hxN,hyN]
      · exact False.elim (hRind x (mem_sdiff.mpr ⟨hx,hxN⟩) y (mem_sdiff.mpr ⟨hy,hyN⟩) hxy)

/-- The triangle-free branch of the coloring argument in Lemma 6.1. -/
lemma l61_triangle_free_low {h1 : DensityH1}
    (hn : ¬ J.Colorable 4) (hm : ∀ T : J.Subgraph, T ≠ ⊤ → T.coe.Colorable 4)
    (hmin : ∀ v, 4 ≤ J.degree v) (hmax : ∀ v, J.degree v ≤ 5)
    (hHigh : ∀ v ∈ highs J, (nb J (highs J) v).card ≤ 1)
    (hTri : ∀ v ∈ lows J, ∀ w ∈ lows J, ∀ z ∈ lows J,
      J.Adj v w → J.Adj v z → ¬ J.Adj w z) : FiveOre J := by
  by_contra ho
  have hD := non_ore_density J h1 hn hm ho hmin hmax
  have hLo := l61_low_edge_bound J hmin hmax hD hHigh
  have hMass : ∑ v ∈ lows J, (nb J (lows J) v).card ≤ 8 := by
    rw [sum_nb_internal J]
    omega
  obtain ⟨cL,hcL⟩ := two_color_sparse_triangle_free J (lows J) hMass hTri
  have hH : ∀ v : (highs J : Set U), (J.induce (highs J : Set U)).degree v ≤ 1 := by
    intro v
    rw [nb_card_induce J]
    exact hHigh v v.property
  obtain ⟨cH⟩ := colorable_two_of_degree_le_one (J.induce (highs J : Set U)) hH
  let c (v : U) : Fin 4 := if h : v ∈ highs J then ⟨(cH ⟨v,h⟩).val,by omega⟩
    else ⟨(cL v).val + 2,by omega⟩
  apply hn
  refine ⟨⟨c,?_⟩⟩
  intro x y hxy he
  have h := congrArg Fin.val he
  by_cases hx : x ∈ highs J <;> by_cases hy : y ∈ highs J
  · have h' : cH ⟨x,hx⟩ = cH ⟨y,hy⟩ := Fin.ext (by simpa only [c,dif_pos hx,dif_pos hy] using h)
    exact cH.valid (v := ⟨x,hx⟩) (w := ⟨y,hy⟩) hxy h'
  · simp only [c,dif_pos hx,dif_neg hy] at h
    omega
  · simp only [c,dif_neg hx,dif_pos hy] at h
    omega
  · have h' : cL x = cL y := Fin.ext (by simpa only [c,dif_neg hx,dif_neg hy,add_right_cancel_iff] using h)
    exact hcL x (mem_sdiff.mpr ⟨mem_univ _,hx⟩) y (mem_sdiff.mpr ⟨mem_univ _,hy⟩) hxy h'


private lemma edgeCount_induce (S : Finset U) :
    edgeCount J S = (J.induce (S : Set U)).edgeFinset.card := by
  have h := J.map_edgeFinset_induce (s := (S : Set U))
  have hc := congrArg Finset.card h
  rw [card_map] at hc
  rw [edgeCount, inducedEdges]
  have hCount (f g : Fintype (J.induce (S : Set U)).edgeSet) :
      (@SimpleGraph.edgeFinset _ (J.induce (S : Set U)) f).card =
        (@SimpleGraph.edgeFinset _ (J.induce (S : Set U)) g).card :=
    congrArg (fun e => (@SimpleGraph.edgeFinset _ (J.induce (S : Set U)) e).card) (Subsingleton.elim f g)
  simp only [Finset.toFinset_coe] at hc
  exact hc.symm.trans (hCount _ _)

private lemma degree_partition_color (c : U → Fin 4) (l : U → Fin 4)
    (hC : PC J (highs J) c) (hL : PC J (lows J) l)
    (hMix : ∀ v ∈ lows J, ∀ w ∈ highs J, J.Adj v w → l v ≠ c w) : J.Colorable 4 := by
  let d (v : U) := if v ∈ highs J then c v else l v
  refine ⟨⟨d,?_⟩⟩
  intro v w hw
  by_cases hv' : v ∈ highs J <;> by_cases hw' : w ∈ highs J
  · simpa [d,hv',hw'] using hC v hv' w hw' hw
  · simpa [d,hv',hw'] using (hMix w (mem_sdiff.mpr ⟨mem_univ _,hw'⟩) v hv' hw.symm).symm
  · simpa [d,hv',hw'] using hMix v (mem_sdiff.mpr ⟨mem_univ _,hv'⟩) w hw' hw
  · simpa [d,hv',hw'] using hL v (mem_sdiff.mpr ⟨mem_univ _,hv'⟩) w (mem_sdiff.mpr ⟨mem_univ _,hw'⟩) hw

private def allowed (c : U → Fin 4) (v : U) : Finset (Fin 4) :=
  univ \ (nb J (highs J) v).image c

private lemma allowed_size (c : U → Fin 4) (v : U) :
    (allowed J c v).card + ((nb J (highs J) v).image c).card = 4 := by
  simp [allowed,card_sdiff_add_card_eq_card (subset_univ _)]

private lemma matching_preference (P : Finset U) (hP : ∀ x ∈ P, ∀ y ∈ P, ¬ J.Adj x y)
    (hHigh : ∀ v ∈ highs J, (nb J (highs J) v).card ≤ 1) :
    ∃ c : U → Fin 4, PC J (highs J) c ∧ (∀ v, c v ∈ ({0,1} : Finset (Fin 4))) ∧ ∀ v ∈ P, c v = 0 := by
  let e := Fintype.equivFin U
  let rank (v : U) : ℕ := if v ∈ P then 0 else (e v).val + 1
  let c (v : U) : Fin 4 := if ∃ w ∈ nb J (highs J) v, rank w < rank v then 1 else 0
  refine ⟨c,?_,?_,?_⟩
  · intro x hx y hy hxy
    have unique {v w z : U} (hv : v ∈ highs J) (hw : w ∈ nb J (highs J) v)
        (hz : z ∈ nb J (highs J) v) : w = z := card_le_one.mp (hHigh v hv) _ hw _ hz
    have order {v w : U} (hv : v ∈ highs J) (hw : w ∈ highs J) (hvw : J.Adj v w)
        (hlt : rank v < rank w) : c v = 0 ∧ c w = 1 := by
      have hwN := mem_nb.mpr ⟨hw,hvw⟩
      have hn : ¬ ∃ z ∈ nb J (highs J) v, rank z < rank v := fun ⟨z,hz,hlt'⟩ =>
        (not_lt_of_ge hlt.le) (unique hv hz hwN ▸ hlt')
      exact ⟨if_neg hn,if_pos ⟨v,mem_nb.mpr ⟨hv,hvw.symm⟩,hlt⟩⟩
    have hne : rank x ≠ rank y := by
      intro h
      by_cases hxP : x ∈ P <;> by_cases hyP : y ∈ P
      · exact hP x hxP y hyP hxy
      · simp [rank,hxP,hyP] at h
      · simp [rank,hxP,hyP] at h
      · have h' : e x = e y := Fin.ext (by simpa [rank,hxP,hyP] using h)
        exact hxy.ne (e.injective h')
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨h₁,h₂⟩ := order hx hy hxy h
      rw [h₁,h₂]
      decide
    · obtain ⟨h₁,h₂⟩ := order hy hx hxy.symm h
      rw [h₁,h₂]
      decide
  · intro v
    unfold c
    split <;> simp
  · intro v hv
    apply if_neg
    rintro ⟨w,_,hw⟩
    simp [rank,hv] at hw

private lemma hall_triangle (T : Finset U) (hT : T.card = 3) (A : U → Finset (Fin 4))
    (h2 : ∀ v ∈ T, 2 ≤ (A v).card) (h3 : 3 ≤ (T.biUnion A).card) :
    ∃ d : U → Fin 4, (∀ v ∈ T, d v ∈ A v) ∧ ∀ v ∈ T, ∀ w ∈ T, d v = d w → v = w := by
  apply hall T A 0
  intro X hX
  by_cases he : X = T
  · simpa [he,hT] using h3
  have hSmall := card_lt_card (ssubset_of_subset_of_ne hX he)
  by_cases h0 : X.Nonempty
  · obtain ⟨v,hv⟩ := h0
    have hl := (h2 v (hX hv)).trans (card_le_card (subset_biUnion_of_mem _ hv))
    omega
  · simp [not_nonempty_iff_eq_empty.mp h0]


private lemma extend_single_low_edge (T : Finset U) (hT : T ⊆ lows J)
    (E : Finset (Sym2 U)) (hE : E.card ≤ 1)
    (he : ∀ v ∈ lows J, ∀ w ∈ lows J, J.Adj v w → v ∉ T ∨ w ∉ T → s(v,w) ∈ E)
    (c d : U → Fin 4) (hd : PC J T d) (hdAllowed : ∀ v ∈ T, d v ∈ allowed J c v) :
    let A (v : U) := allowed J c v \ (nb J T v).image d
    (∀ v ∈ lows J \ T, (A v).Nonempty) →
    (∀ v ∈ lows J \ T, ∀ w ∈ lows J \ T, J.Adj v w →
      2 ≤ (A v).card ∨ 2 ≤ (A w).card) →
    ∃ l : U → Fin 4, PC J (lows J) l ∧
      ∀ v ∈ lows J, l v ∈ allowed J c v := by
  intro A hA hTwo
  have choose : ∀ v : U, ∃ k, v ∈ lows J \ T → k ∈ A v := by
    intro v
    by_cases h : v ∈ lows J \ T
    · obtain ⟨k,hk⟩ := hA v h
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun hv => False.elim (h hv)⟩
  choose l hl using choose
  have extend (f : U → Fin 4) (hf : ∀ v ∈ lows J \ T, f v ∈ A v)
      (hPC : PC J (lows J \ T) f) :
      ∃ l : U → Fin 4, PC J (lows J) l ∧ ∀ v ∈ lows J, l v ∈ allowed J c v := by
    let l (v : U) := if v ∈ T then d v else f v
    refine ⟨l,?_,?_⟩
    · intro v hv w hw hAdj
      by_cases hv' : v ∈ T <;> by_cases hw' : w ∈ T
      · simpa [l,hv',hw'] using hd v hv' w hw' hAdj
      · have hF := (mem_sdiff.mp (hf w (mem_sdiff.mpr ⟨hw,hw'⟩))).2
        have hn : f w ≠ d v := fun h =>
          hF (mem_image.mpr ⟨v,mem_nb.mpr ⟨hv',hAdj.symm⟩,h.symm⟩)
        simpa [l,hv',hw'] using hn.symm
      · have hF := (mem_sdiff.mp (hf v (mem_sdiff.mpr ⟨hv,hv'⟩))).2
        have hn : f v ≠ d w := fun h => hF (mem_image.mpr ⟨w,mem_nb.mpr ⟨hw',hAdj⟩,h.symm⟩)
        simpa [l,hv',hw'] using hn
      · simpa [l,hv',hw'] using hPC v (mem_sdiff.mpr ⟨hv,hv'⟩) w (mem_sdiff.mpr ⟨hw,hw'⟩) hAdj
    · intro v hv
      by_cases h : v ∈ T
      · simpa [l,h] using hdAllowed v h
      · simpa [l,h] using (mem_sdiff.mp (hf v (mem_sdiff.mpr ⟨hv,h⟩))).1
  by_cases hEdge : ∃ v ∈ lows J \ T, ∃ w ∈ lows J \ T, J.Adj v w
  swap
  · exact extend l hl (fun v hv w hw hAdj => False.elim (hEdge ⟨v,hv,w,hw,hAdj⟩))
  have orient : ∃ v ∈ lows J \ T, ∃ w ∈ lows J \ T, J.Adj v w ∧ 2 ≤ (A v).card := by
    obtain ⟨v,hv,w,hw,had⟩ := hEdge
    rcases hTwo v hv w hw had with h | h
    · exact ⟨v,hv,w,hw,had,h⟩
    · exact ⟨w,hw,v,hv,had.symm,h⟩
  obtain ⟨v,hv,w,hw,had,hTwoV⟩ := orient
  obtain ⟨k,hk⟩ := not_subset.mp (show ¬ A v ⊆ {l w} from fun h => by
    have hc := card_le_card h
    rw [card_singleton] at hc
    omega)
  let f := Function.update l v k
  have hf (u : U) (hu : u ∈ lows J \ T) : f u ∈ A u := by
    by_cases h : u = v
    · subst u
      simpa [f] using hk.1
    · simpa [f,Function.update_of_ne h] using hl u hu
  refine extend f hf ?_
  intro x hx y hy hAdj
  have h₁ := he v (mem_sdiff.mp hv).1 w (mem_sdiff.mp hw).1 had (Or.inl (mem_sdiff.mp hv).2)
  have h₂ := he x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 hAdj (Or.inl (mem_sdiff.mp hx).2)
  have eq := card_le_one.mp hE _ h₂ _ h₁
  rcases Sym2.eq_iff.mp eq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · subst x; subst y
    simpa [f,Function.update_of_ne had.ne.symm] using (show k ≠ l w from fun h => hk.2 (mem_singleton.mpr h))
  · subst x; subst y
    simpa [f,Function.update_of_ne had.ne.symm] using
      (show k ≠ l w from fun h => hk.2 (mem_singleton.mpr h)).symm


private lemma triangle_remaining_edges {T : Finset U} (hT : T ⊆ lows J) (hClq : Clq J T)
    (h3 : T.card = 3) (hLow : edgeCount J (lows J) ≤ 4) :
    (inducedEdges J (lows J) \ inducedEdges J T).card ≤ 1 := by
  have h := card_sdiff_of_subset (inducedEdges_mono (G := J) hT)
  have hTcount : (inducedEdges J T).card = 3 := by
    change edgeCount J T = 3
    rw [edgeCount_clique hClq,h3]
    decide
  change (inducedEdges J (lows J)).card ≤ 4 at hLow
  omega

private lemma mem_low_remaining {T : Finset U} {x y : U}
    (hx : x ∈ lows J) (hy : y ∈ lows J) (hxy : J.Adj x y) (h : x ∉ T ∨ y ∉ T) :
    s(x,y) ∈ inducedEdges J (lows J) \ inducedEdges J T :=
  mem_sdiff.mpr ⟨mem_inducedEdges.mpr ⟨hxy,hx,hy⟩,
    fun h' => h.elim (fun e => e (mem_inducedEdges.mp h').2.1) (fun e => e (mem_inducedEdges.mp h').2.2)⟩

private lemma remaining_triangle_degree {T : Finset U} (hT : T ⊆ lows J)
    (hE : (inducedEdges J (lows J) \ inducedEdges J T).card ≤ 1)
    {v : U} (hv : v ∈ lows J \ T) : (nb J T v).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxT,hvx⟩ := mem_nb.mp hx
  obtain ⟨hyT,hvy⟩ := mem_nb.mp hy
  have hf := mem_sdiff.mp hv
  have h₁ := mem_low_remaining J hf.1 (hT hxT) hvx (Or.inl hf.2)
  have h₂ := mem_low_remaining J hf.1 (hT hyT) hvy (Or.inl hf.2)
  rcases Sym2.eq_iff.mp (card_le_one.mp hE _ h₁ _ h₂) with h | h
  · exact h.2
  · exact False.elim (hf.2 (h.2 ▸ hxT))

private lemma remaining_edge_no_triangle_contacts {T : Finset U} (hT : T ⊆ lows J)
    (hE : (inducedEdges J (lows J) \ inducedEdges J T).card ≤ 1)
    {v w : U} (hv : v ∈ lows J \ T) (hw : w ∈ lows J \ T) (hvw : J.Adj v w) :
    nb J T v = ∅ ∧ nb J T w = ∅ := by
  have one {v w : U} (hv : v ∈ lows J \ T) (hw : w ∈ lows J \ T) (he : J.Adj v w) :
      nb J T v = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨x,hx⟩
    obtain ⟨hxT,hvx⟩ := mem_nb.mp hx
    have hv' := mem_sdiff.mp hv
    have hw' := mem_sdiff.mp hw
    have h₁ := mem_low_remaining J hv'.1 hw'.1 he (Or.inl hv'.2)
    have h₂ := mem_low_remaining J hv'.1 (hT hxT) hvx (Or.inl hv'.2)
    rcases Sym2.eq_iff.mp (card_le_one.mp hE _ h₁ _ h₂) with h | h
    · exact hw'.2 (h.2.symm ▸ hxT)
    · exact hv'.2 (h.1.symm ▸ hxT)
  exact ⟨one hv hw hvw,one hw hv hvw.symm⟩

private lemma l61_triangle_preferred {T : Finset U} (hT : T ⊆ lows J) (hClq : Clq J T)
    (h3 : T.card = 3) (hLow : edgeCount J (lows J) ≤ 4)
    (hHigh : ∀ v ∈ highs J, (nb J (highs J) v).card ≤ 1)
    {v : U} (hv : v ∈ T)
    (hpref : ∀ x ∈ nb J (highs J) v, ∀ y ∈ nb J (highs J) v, ¬ J.Adj x y) :
    J.Colorable 4 := by
  obtain ⟨c,hc,h01,hzero⟩ := matching_preference J _ hpref hHigh
  let A := allowed J c
  have hA2 (w : U) : 2 ≤ (A w).card := by
    have hc' : (nb J (highs J) w).image c ⊆ ({0,1} : Finset (Fin 4)) := by
      rintro _ hz
      obtain ⟨z,_,rfl⟩ := mem_image.mp hz
      exact h01 z
    have h := card_le_card hc'
    have he := allowed_size J c w
    change (A w).card + _ = _ at he
    have h2 : ({0,1} : Finset (Fin 4)).card = 2 := by decide
    omega
  have hA3 : 3 ≤ (A v).card := by
    have hc' : (nb J (highs J) v).image c ⊆ ({0} : Finset (Fin 4)) := by
      rintro _ hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      exact mem_singleton.mpr (hzero a ha)
    have h := card_le_card hc'
    rw [card_singleton] at h
    have he := allowed_size J c v
    change (A v).card + _ = _ at he
    omega
  obtain ⟨d,hd,hdInj⟩ := hall_triangle T h3 A (fun w _ => hA2 w)
    (hA3.trans (card_le_card (subset_biUnion_of_mem _ hv)))
  let E := inducedEdges J (lows J) \ inducedEdges J T
  have hE : E.card ≤ 1 := triangle_remaining_edges J hT hClq h3 hLow
  obtain ⟨l,hl,hlA⟩ := extend_single_low_edge J T hT E hE (fun v hv w hw hAdj h =>
    mem_low_remaining J hv hw hAdj h) c d (fun v hv w hw hAdj h => hAdj.ne (hdInj v hv w hw h)) hd
    (by
      intro w hw
      have hDeg := remaining_triangle_degree J hT hE hw
      have hImg := (card_image_le (s := nb J T w) (f := d)).trans hDeg
      apply card_pos.mp
      have h := hA2 w
      change 0 < (A w \ (nb J T w).image d).card
      rw [card_sdiff]
      have hBound := card_le_card (inter_subset_left :
        (nb J T w).image d ∩ A w ⊆ (nb J T w).image d)
      omega)
    (by
      intro v hv w hw hAdj
      have hh := remaining_edge_no_triangle_contacts J hT hE hv hw hAdj
      exact Or.inl (by simpa [hh.1] using hA2 v))
  exact degree_partition_color J c l hc hl (fun v hv w hw hAdj he =>
    (mem_sdiff.mp (hlA v hv)).2 (mem_image.mpr ⟨w,mem_nb.mpr ⟨hw,hAdj⟩,he.symm⟩))


set_option maxHeartbeats 550000 in
private lemma l61_triangle_recolor {T : Finset U} (hT : T ⊆ lows J) (hClq : Clq J T)
    (h3 : T.card = 3) (hLow : edgeCount J (lows J) ≤ 4)
    (hmin : ∀ v, 4 ≤ J.degree v) (hmax : ∀ v, J.degree v ≤ 5)
    (hHigh : ∀ v ∈ highs J, (nb J (highs J) v).card ≤ 1)
    (hNoFive : ∀ S : Finset U, S.card = 5 → ¬ Clq J S)
    (hPair : ∀ v ∈ T, ∃ x ∈ nb J (highs J) v, ∃ y ∈ nb J (highs J) v, J.Adj x y) :
    J.Colorable 4 := by
  let P (v : U) := nb J (highs J) v
  let E := inducedEdges J (lows J) \ inducedEdges J T
  have hE : E.card ≤ 1 := triangle_remaining_edges J hT hClq h3 hLow
  have deg (v : U) (hv : v ∈ T) : (P v).card = 2 ∧ nb J (lows J) v = T.erase v := by
    obtain ⟨a,ha,b,hb,hAdj⟩ := hPair v hv
    have hp : 2 ≤ (P v).card := by
      have hh := card_le_card (insert_subset ha (singleton_subset_iff.mpr hb))
      rwa [card_pair hAdj.ne] at hh
    have hsub : T.erase v ⊆ nb J (lows J) v := fun x hx => mem_nb.mpr
      ⟨hT (mem_of_mem_erase hx),hClq v hv x (mem_of_mem_erase hx) (mem_erase.mp hx).1.symm⟩
    have hh := card_le_card hsub
    rw [card_erase_of_mem hv,h3] at hh
    have hd := (lows_degree J hmin hmax (hT hv)).symm.trans (nb_card_partition J v)
    change 4 = (nb J (lows J) v).card + (P v).card at hd
    refine ⟨by omega,(eq_of_subset_of_card_le hsub ?_).symm⟩
    rw [card_erase_of_mem hv,h3]
    omega
  have pClq (v : U) (hv : v ∈ T) : Clq J (P v) := by
    obtain ⟨a,ha,b,hb,h⟩ := hPair v hv
    have he : P v = {a,b} := (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
      (by rw [card_pair h.ne,(deg v hv).1])).symm
    rw [he]
    intro u hu w hw hn
    simp only [mem_insert,mem_singleton] at hu hw
    rcases hu with hu | hu <;> rcases hw with hw | hw <;> subst u <;> subst w
    · exact False.elim (hn rfl)
    · exact h
    · exact h.symm
    · exact False.elim (hn rfl)
  have hpHigh (v : U) : P v ⊆ highs J := nb_sub (G := J) _ _
  have distinct : ∃ x ∈ T, ∃ y ∈ T, P x ≠ P y := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
    by_contra hn
    push Not at hn
    have hDisj : Disjoint T (P x) := disjoint_left.mpr fun v hv hw =>
      (mem_sdiff.mp (hT hv)).2 (hpHigh x hw)
    apply hNoFive (T ∪ P x) (by rw [card_union_of_disjoint hDisj,h3,(deg x hx).1])
    intro v hv w hw hne
    rcases mem_union.mp hv with hv | hv <;> rcases mem_union.mp hw with hw | hw
    · exact hClq v hv w hw hne
    · exact (mem_nb.mp (hn x hx v hv ▸ hw)).2
    · exact (mem_nb.mp (hn x hx w hw ▸ hv)).2.symm
    · exact pClq x hx v hv w hw hne
  obtain ⟨x,hx,y,hy,hXY⟩ := distinct
  have hDisj : Disjoint (P x) (P y) := by
    apply disjoint_left.mpr
    intro v hv hvY
    have hOther (w : U) (hwT : w ∈ T) (hvP : v ∈ P w) :
        ∃ z ∈ P w, z ≠ v := by
      obtain ⟨z,hz,hne⟩ := not_subset.mp (show ¬ P w ⊆ {v} from fun h => by
        have hc := card_le_card h
        rw [(deg w hwT).1,card_singleton] at hc
        omega)
      exact ⟨z,hz,fun h => hne (mem_singleton.mpr h)⟩
    obtain ⟨u,hu,hun⟩ := hOther x hx hv
    obtain ⟨w,hw,hwn⟩ := hOther y hy hvY
    have hEq := card_le_one.mp (hHigh v (hpHigh x hv))
      u (mem_nb.mpr ⟨hpHigh x hu,pClq x hx v hv u hu hun.symm⟩)
      w (mem_nb.mpr ⟨hpHigh y hw,pClq y hy v hvY w hw hwn.symm⟩)
    have hPairEq (a : U) (ha : a ∈ T) {z : U} (hv' : v ∈ P a) (hz : z ∈ P a) (hne : z ≠ v) :
        {v,z} = P a := eq_of_subset_of_card_le
      (insert_subset hv' (singleton_subset_iff.mpr hz)) (by rw [card_pair hne.symm,(deg a ha).1])
    exact hXY ((hPairEq x hx hv hu hun).symm.trans (hEq.symm ▸ hPairEq y hy hvY hw hwn))
  let S := P x ∪ P y
  have hS : S.card = 4 := by rw [show S = P x ∪ P y from rfl,card_union_of_disjoint hDisj,(deg x hx).1,(deg y hy).1]
  obtain ⟨z,hzS,hAvoid⟩ : ∃ z ∈ S, ∀ v ∈ lows J \ T, ∀ w ∈ lows J \ T, J.Adj v w →
      z ∉ P v ∨ z ∉ P w := by
    by_cases he : ∃ v ∈ lows J \ T, ∃ w ∈ lows J \ T, J.Adj v w
    swap
    · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < S.card by omega)
      exact ⟨z,hz,fun v hv w hw h => False.elim (he ⟨v,hv,w,hw,h⟩)⟩
    obtain ⟨v,hv,w,hw,hvw⟩ := he
    have hvD := (lows_degree J hmin hmax (mem_sdiff.mp hv).1).symm.trans (nb_card_partition J v)
    have hL := card_pos.mpr ⟨w,mem_nb.mpr ⟨(mem_sdiff.mp hw).1,hvw⟩⟩
    have hp : (P v).card ≤ 3 := by change 4 = (nb J (lows J) v).card + (P v).card at hvD; omega
    obtain ⟨z,hz,hzp⟩ := not_subset.mp (show ¬ S ⊆ P v from fun h => by
      have hc := card_le_card h
      omega)
    refine ⟨z,hz,?_⟩
    intro a ha b hb hab
    have e₁ := mem_low_remaining J (mem_sdiff.mp hv).1 (mem_sdiff.mp hw).1 hvw (Or.inl (mem_sdiff.mp hv).2)
    have e₂ := mem_low_remaining J (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 hab (Or.inl (mem_sdiff.mp ha).2)
    exact (Sym2.eq_iff.mp (card_le_one.mp hE _ e₂ _ e₁)).elim
      (fun h => Or.inl (h.1.symm ▸ hzp)) (fun h => Or.inr (h.2.symm ▸ hzp))
  have hzH : z ∈ highs J := (mem_union.mp hzS).elim (fun h => hpHigh x h) (fun h => hpHigh y h)
  obtain ⟨u,hu,w,hw,hzu,hzw⟩ : ∃ u ∈ T, ∃ w ∈ T, z ∈ P u ∧ z ∉ P w := by
    rcases mem_union.mp hzS with h | h
    · exact ⟨x,hx,y,hy,h,disjoint_left.mp hDisj h⟩
    · exact ⟨y,hy,x,hx,h,disjoint_left.mp hDisj.symm h⟩
  obtain ⟨c,hc,h01,_⟩ := matching_preference J ∅ (by simp) hHigh
  let c' := Function.update c z 2
  have hc' : PC J (highs J) c' := by
    intro a ha b hb hab he
    by_cases ha' : a = z
    · subst a
      have h := h01 b
      dsimp only [c'] at he
      rw [Function.update_self,Function.update_of_ne hab.ne.symm] at he
      rw [← he] at h
      exact (by decide : (2 : Fin 4) ∉ ({0,1} : Finset (Fin 4))) h
    by_cases hb' : b = z
    · subst b
      have h := h01 a
      dsimp only [c'] at he
      rw [Function.update_self,Function.update_of_ne hab.ne] at he
      rw [he] at h
      exact (by decide : (2 : Fin 4) ∉ ({0,1} : Finset (Fin 4))) h
    exact hc a ha b hb hab (by simpa [c',Function.update_of_ne ha',Function.update_of_ne hb'] using he)
  let A := allowed J c'
  have hRange (v : U) : c' v ∈ ({0,1,2} : Finset (Fin 4)) := by
    by_cases h : v = z
    · subst v
      simp [c']
    · have hh := h01 v
      simp only [mem_insert, mem_singleton] at hh ⊢
      rw [show c' v = c v from Function.update_of_ne h _ _]
      exact hh.elim Or.inl (fun h => Or.inr (Or.inl h))
  have hA1 (v : U) : (A v).Nonempty := by
    refine ⟨3,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
    rintro h
    obtain ⟨a,ha,he⟩ := mem_image.mp h
    have hh := hRange a
    rw [he] at hh
    exact (by decide : (3 : Fin 4) ∉ ({0,1,2} : Finset (Fin 4))) hh
  have hA2 (v : U) (hv : v ∈ T) : 2 ≤ (A v).card := by
    have hc := card_image_le (s := P v) (f := c')
    rw [(deg v hv).1] at hc
    have he := allowed_size J c' v
    change (A v).card + ((P v).image c').card = 4 at he
    omega
  have avoid (v : U) (hv : z ∉ P v) : (P v).image c' ⊆ ({0,1} : Finset (Fin 4)) := by
    intro k hk
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
    simpa [c',Function.update_of_ne (show a ≠ z from fun h => hv (h ▸ ha))] using h01 a
  have hUn : 3 ≤ (T.biUnion A).card := by
    have hOne : c z ∈ A u := by
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      rintro hh
      obtain ⟨a,ha,he⟩ := mem_image.mp hh
      by_cases ha' : a = z
      · subst a
        have hh := h01 z
        have he' : (2 : Fin 4) = c z := by simpa [c'] using he
        rw [← he'] at hh
        exact (by decide : (2 : Fin 4) ∉ ({0,1} : Finset (Fin 4))) hh
      · exact hc a (hpHigh u ha) z hzH (pClq u hu a ha z hzu ha')
          (by simpa [c',Function.update_of_ne ha'] using he)
    have hTwo : (2 : Fin 4) ∈ A w := mem_sdiff.mpr ⟨mem_univ _,fun h =>
      (by decide : (2 : Fin 4) ∉ ({0,1} : Finset (Fin 4))) (avoid w hzw h)⟩
    have hThree : (3 : Fin 4) ∈ A w := mem_sdiff.mpr ⟨mem_univ _,fun h =>
      (by decide : (3 : Fin 4) ∉ ({0,1} : Finset (Fin 4))) (avoid w hzw h)⟩
    have hSub : ({c z,2,3} : Finset (Fin 4)) ⊆ T.biUnion A := insert_subset
      (mem_biUnion.mpr ⟨u,hu,hOne⟩) (insert_subset (mem_biUnion.mpr ⟨w,hw,hTwo⟩)
        (singleton_subset_iff.mpr (mem_biUnion.mpr ⟨w,hw,hThree⟩)))
    have h := card_le_card hSub
    have hne : c z ∉ ({2,3} : Finset (Fin 4)) :=
      disjoint_left.mp (by decide : Disjoint ({0,1} : Finset (Fin 4)) {2,3}) (h01 z)
    rw [card_insert_of_notMem hne,card_pair (by decide : (2 : Fin 4) ≠ 3)] at h
    exact h
  obtain ⟨d,hd,hdInj⟩ := hall_triangle T h3 A hA2 hUn
  have hNo (v : U) (hv : v ∈ lows J \ T) : nb J T v = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨a,ha⟩
    obtain ⟨haT,hav⟩ := mem_nb.mp ha
    have h : v ∈ nb J (lows J) a := mem_nb.mpr ⟨(mem_sdiff.mp hv).1,hav.symm⟩
    rw [(deg a haT).2] at h
    exact (mem_sdiff.mp hv).2 (mem_of_mem_erase h)
  obtain ⟨l,hl,hlA⟩ := extend_single_low_edge J T hT E hE (fun v hv w hw hAdj h =>
    mem_low_remaining J hv hw hAdj h) c' d (fun v hv w hw hAdj h => hAdj.ne (hdInj v hv w hw h)) hd
    (fun v hv => by simpa [hNo v hv] using hA1 v)
    (by
      intro v hv w hw hAdj
      have h (a : U) (ha : a ∈ lows J \ T) (hza : z ∉ P a) :
          2 ≤ (A a \ (nb J T a).image d).card := by
        rw [hNo a ha,image_empty,sdiff_empty]
        have hImg := card_le_card (avoid a hza)
        have he := allowed_size J c' a
        change (A a).card + ((P a).image c').card = 4 at he
        have h2 : ({0,1} : Finset (Fin 4)).card = 2 := by decide
        omega
      exact (hAvoid v hv w hw hAdj).elim (fun hz => Or.inl (h v hv hz)) (fun hz => Or.inr (h w hw hz)))
  exact degree_partition_color J c' l hc' hl (fun v hv w hw hAdj he =>
    (mem_sdiff.mp (hlA v hv)).2 (mem_image.mpr ⟨w,mem_nb.mpr ⟨hw,hAdj⟩,he.symm⟩))


private lemma fiveOre_of_five_clique (hm : ∀ T : J.Subgraph, T ≠ ⊤ → T.coe.Colorable 4)
    {S : Finset U} (hS : S.card = 5) (hClq : Clq J S) : FiveOre J := by
  let K := (⊤ : J.Subgraph).induce (S : Set U)
  have hK : K = ⊤ := by
    by_contra h
    have hc : (J.induce (S : Set U)).Colorable 4 := by
      rw [J.induce_eq_coe_induce_top]
      exact hm K h
    have hAll : (J.induce (S : Set U)).IsClique (univ : Finset (S : Set U)) := by
      intro v _ w _ hn
      exact hClq v v.property w w.property (fun h => hn (Subtype.ext h))
    have hCard : (univ : Finset (S : Set U)).card = 5 := by
      rw [univ_eq_attach,card_attach,hS]
    have hh := hAll.card_le_of_colorable hc
    rw [hCard] at hh
    omega
  have hall : S = univ := by
    have he := congrArg SimpleGraph.Subgraph.verts hK
    exact Finset.coe_injective (by simpa only [Finset.coe_univ] using (show (S : Set U) = Set.univ from he))
  have hCard : Fintype.card U = 5 := by rw [hall,card_univ] at hS; exact hS
  let e := Fintype.equivFinOfCardEq hCard
  have hIso : J ≃g (⊤ : SimpleGraph (Fin 5)) :=
    ⟨e,fun {v w} => ⟨fun h => hClq v (hall.symm ▸ mem_univ _) w (hall.symm ▸ mem_univ _)
      (fun h' => h (congrArg e h')),fun h => fun h' => h.ne (e.injective h')⟩⟩
  exact fun P hk _ => hk U J ⟨hIso⟩


lemma l61 (h1 : DensityH1)
    (hn : ¬ J.Colorable 4) (hm : ∀ T : J.Subgraph, T ≠ ⊤ → T.coe.Colorable 4)
    (hmin : ∀ v, 4 ≤ J.degree v) (hmax : ∀ v, J.degree v ≤ 5)
    (hHigh : ∀ v ∈ highs J, (nb J (highs J) v).card ≤ 1) : FiveOre J := by
  by_contra ho
  have hD := non_ore_density J h1 hn hm ho hmin hmax
  have hLo := l61_low_edge_bound J hmin hmax hD hHigh
  rw [← edgeCount_induce J] at hLo
  by_cases hTri : ∀ v ∈ lows J, ∀ w ∈ lows J, ∀ z ∈ lows J,
      J.Adj v w → J.Adj v z → ¬ J.Adj w z
  · exact ho (l61_triangle_free_low J (h1 := h1) hn hm hmin hmax hHigh hTri)
  push Not at hTri
  obtain ⟨v,hv,w,hw,z,hz,hvw,hvz,hwz⟩ := hTri
  let T : Finset U := {v,w,z}
  have hT : T ⊆ lows J := insert_subset hv (insert_subset hw (singleton_subset_iff.mpr hz))
  have h3 : T.card = 3 := by
    unfold T
    rw [card_insert_of_notMem (by simp [hvw.ne,hvz.ne]),card_pair hwz.ne]
  have hClq : Clq J T := by
    intro a ha b hb hn
    simp only [T,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first | contradiction | exact hvw | exact hvz | exact hwz |
      exact hvw.symm | exact hvz.symm | exact hwz.symm
  have hNoFive (A : Finset U) (hA : A.card = 5) (hc : Clq J A) : False :=
    ho (fiveOre_of_five_clique J hm hA hc)
  by_cases hPair : ∀ u ∈ T, ∃ a ∈ nb J (highs J) u, ∃ b ∈ nb J (highs J) u, J.Adj a b
  · exact hn (l61_triangle_recolor J hT hClq h3 hLo hmin hmax hHigh hNoFive hPair)
  · push Not at hPair
    obtain ⟨u,hu,hh⟩ := hPair
    exact hn (l61_triangle_preferred J hT hClq h3 hLo hHigh hu hh)



namespace Detachable

variable {J} {S E D : Finset U} {u v : U}

private lemma mem_sides (h : Detachable J S u v E D) {x : U} :
    x ∈ E ∪ D ↔ x ∈ S ∧ x ≠ u ∧ x ≠ v := by
  rw [(BK.PairSeparation.split (BK.Detachable.sep h))]
  simp only [mem_erase]
  tauto

private lemma retained (h : Detachable J S u v E D) :
    insert u (insert v E) = S \ D := by
  ext x
  have eD (hx : x ∈ D) := h.mem_sides.mp (mem_union_right _ hx)
  have eE (hx : x ∈ E) := h.mem_sides.mp (mem_union_left _ hx)
  simp only [mem_insert,mem_sdiff]
  constructor
  · rintro (rfl | rfl | hx)
    · exact ⟨(BK.PairSeparation.hu (BK.Detachable.sep h)),fun h => (eD h).2.1 rfl⟩
    · exact ⟨(BK.PairSeparation.hv (BK.Detachable.sep h)),fun h => (eD h).2.2 rfl⟩
    · exact ⟨(eE hx).1,disjoint_left.mp (BK.PairSeparation.disjoint (BK.Detachable.sep h)) hx⟩
  · intro ⟨hx,hxD⟩
    by_cases he : x = u
    · exact Or.inl he
    by_cases hv : x = v
    · exact Or.inr (Or.inl hv)
    exact Or.inr (Or.inr ((mem_union.mp (h.mem_sides.mpr ⟨hx,he,hv⟩)).resolve_right hxD))

private lemma has_endpoint_neighbor (h : Detachable J S u v E D) (hJ : Critical4 J S)
    {x : U} (hx : x ∈ D) : J.Adj x u ∨ J.Adj x v := by
  have hxS := (h.mem_sides.mp (mem_union_right _ hx)).1
  by_contra hn
  push Not at hn
  have hSub : nb J S x ⊆ D.erase x := by
    intro a ha
    obtain ⟨haS,hAdj⟩ := mem_nb.mp ha
    have ha' := h.mem_sides.mpr ⟨haS,fun e => hn.1 (e ▸ hAdj),fun e => hn.2 (e ▸ hAdj)⟩
    exact mem_erase.mpr ⟨hAdj.ne.symm,(mem_union.mp ha').resolve_left
      (fun hE => (BK.PairSeparation.noCross (BK.Detachable.sep h)) a hE x hx hAdj.symm)⟩
  have hle := card_le_card hSub
  rw [card_erase_of_mem hx,(BK.Detachable.four h)] at hle
  have hh := hJ.min_degree hxS
  omega

/-- The detachable side forces distinct colors at the endpoints. -/
lemma color_relations (h : Detachable J S u v E D) (hJ : Critical4 J S) :
    (∀ c : U → Fin 4, PC J (insert u (insert v E)) c → c u = c v) ∧
    (∀ c : U → Fin 4, PC J (insert u (insert v D)) c → c u ≠ c v) := by
  have hDiff (c : U → Fin 4) (hc : PC J (insert u (insert v D)) c) : c u ≠ c v := by
    intro hn
    have hInj : Set.InjOn c (D : Set U) := fun a ha b hb he => by
      by_contra hne
      exact hc a (mem_insert_of_mem (mem_insert_of_mem ha)) b (mem_insert_of_mem (mem_insert_of_mem hb))
        ((BK.Detachable.clique h) a ha b hb hne) he
    have he : D.image c = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      rw [card_image_of_injOn hInj,(BK.Detachable.four h),card_univ,Fintype.card_fin]
    obtain ⟨x,hx,hEq⟩ := mem_image.mp (he.symm ▸ (mem_univ (c u)))
    rcases h.has_endpoint_neighbor hJ hx with hAdj | hAdj
    · exact hc x (mem_insert_of_mem (mem_insert_of_mem hx)) u (mem_insert_self _ _) hAdj hEq
    · exact hc x (mem_insert_of_mem (mem_insert_of_mem hx)) v (mem_insert_of_mem (mem_insert_self _ _))
        hAdj (hEq.trans hn)
  refine ⟨?_,hDiff⟩
  rcases ((BK.Detachable.sep h).l310_relations hJ).2 with hRel | hRel
  · exact hRel.1
  · have hsub : insert u (insert v D) ⊆ S := insert_subset (BK.PairSeparation.hu (BK.Detachable.sep h)) (insert_subset (BK.PairSeparation.hv (BK.Detachable.sep h))
      (fun x hx => (h.mem_sides.mp (mem_union_right _ hx)).1))
    have hn : insert u (insert v D) ≠ S := by
      intro he
      obtain ⟨x,hx⟩ := (BK.PairSeparation.left_ne (BK.Detachable.sep h))
      obtain ⟨hxS,hxu,hxv⟩ := h.mem_sides.mp (mem_union_left _ hx)
      exact disjoint_left.mp (BK.PairSeparation.disjoint (BK.Detachable.sep h)) hx
        ((mem_insert.mp ((mem_insert.mp (he.symm ▸ hxS)).resolve_left hxu)).resolve_left hxv)
    obtain ⟨c,hc⟩ := hJ.vertexMinimal _ hsub hn
    exact False.elim (hDiff c hc (hRel.1 c hc))

/-- Each clique vertex has exactly one contact among the two endpoints. -/
lemma endpoint_contacts (h : Detachable J S u v E D) (hJ : Critical4 J S)
    {x : U} (hx : x ∈ D) :
    (J.Adj x u ∧ ¬ J.Adj x v) ∨ (J.Adj x v ∧ ¬ J.Adj x u) := by
  have hn := (BK.Detachable.sep h).l310_no_common hJ (h.color_relations hJ).1 hx
  exact (h.has_endpoint_neighbor hJ hx).elim
    (fun ha => Or.inl ⟨ha,fun hb => hn ha.symm hb.symm⟩)
    (fun hb => Or.inr ⟨hb,fun ha => hn ha.symm hb.symm⟩)

lemma low (h : Detachable J S u v E D) (hJ : Critical4 J S) {x : U} (hx : x ∈ D) :
    (nb J S x).card = 4 := by
  have hCount {a b : U} (e : a = u ∧ b = v ∨ a = v ∧ b = u)
      (ha : J.Adj x a) (hb : ¬ J.Adj x b) :
      nb J S x = insert a (D.erase x) := by
    have haS : a ∈ S := e.elim (fun h' => h'.1.symm ▸ (BK.PairSeparation.hu (BK.Detachable.sep h))) (fun h' => h'.1.symm ▸ (BK.PairSeparation.hv (BK.Detachable.sep h)))
    ext y
    simp only [mem_nb,mem_insert,mem_erase]
    constructor
    · intro ⟨hyS,hyJ⟩
      by_cases hay : y = a
      · exact Or.inl hay
      have hby : y ≠ b := fun he => hb (he ▸ hyJ)
      have hSide : y ∈ E ∪ D := h.mem_sides.mpr ⟨hyS,
        e.elim (fun h' => h'.1 ▸ hay) (fun h' => h'.2 ▸ hby),
        e.elim (fun h' => h'.2 ▸ hby) (fun h' => h'.1 ▸ hay)⟩
      exact Or.inr ⟨hyJ.ne.symm,(mem_union.mp hSide).resolve_left (fun hE => (BK.PairSeparation.noCross (BK.Detachable.sep h)) y hE x hx hyJ.symm)⟩
    · rintro (rfl | ⟨hxy,hyD⟩)
      · exact ⟨haS,ha⟩
      · exact ⟨(h.mem_sides.mp (mem_union_right _ hyD)).1,(BK.Detachable.clique h) x hx y hyD hxy.symm⟩
  rcases h.endpoint_contacts hJ hx with hc | hc
  · rw [hCount (Or.inl ⟨rfl,rfl⟩) hc.1 hc.2,
      card_insert_of_notMem (fun h' => (h.mem_sides.mp (mem_union_right _ (mem_of_mem_erase h'))).2.1 rfl),
      card_erase_of_mem hx,(BK.Detachable.four h)]
  · rw [hCount (Or.inr ⟨rfl,rfl⟩) hc.1 hc.2,
      card_insert_of_notMem (fun h' => (h.mem_sides.mp (mem_union_right _ (mem_of_mem_erase h'))).2.2 rfl),
      card_erase_of_mem hx,(BK.Detachable.four h)]


lemma prune (h : Detachable J S u v E D) (hJ : Critical4 J S)
    (hdeg : ∀ x ∈ S, (nb J S x).card ≤ 5) :
    let K := J ⊔ SimpleGraph.edge u v
    Critical4 K (S \ D) ∧ (∀ x ∈ S \ D, (nb K (S \ D) x).card ≤ 5) ∧
    ((S \ D).filter fun x => (nb K (S \ D) x).card = 5) =
      ((S.filter fun x => (nb J S x).card = 5).erase u).erase v := by
  have ⟨heq,hne⟩ := h.color_relations hJ
  have deg := (BK.Detachable.sep h).l310_modified_degrees hJ hdeg heq hne
  let K := J ⊔ SimpleGraph.edge u v
  have hK : Critical4 K (S \ D) := by rw [← h.retained]; exact (BK.Detachable.sep h).l310_add_edge hJ heq hne
  have hMax : ∀ x ∈ S \ D, (nb K (S \ D) x).card ≤ 5 := by rw [← h.retained]; exact deg.1
  have hu4 : (nb K (S \ D) u).card = 4 := by rw [← h.retained]; exact deg.2.2.1
  have hv4 : (nb K (S \ D) v).card = 4 := by rw [← h.retained]; exact deg.2.2.2.1
  have eq_nb {x : U} (hx : x ∈ S \ D) (hxu : x ≠ u) (hxv : x ≠ v) :
      nb K (S \ D) x = nb J S x := by
    have hxE := (mem_union.mp (h.mem_sides.mpr ⟨(mem_sdiff.mp hx).1,hxu,hxv⟩)).resolve_right
      (mem_sdiff.mp hx).2
    ext y
    have hAdj : K.Adj x y ↔ J.Adj x y := by
      change J.Adj x y ∨ (SimpleGraph.edge u v).Adj x y ↔ _
      rw [SimpleGraph.edge_adj]
      simp [hxu,hxv]
    simp only [mem_nb,hAdj,mem_sdiff]
    exact ⟨fun ⟨hy,ha⟩ => ⟨hy.1,ha⟩,fun ⟨hy,ha⟩ => ⟨⟨hy,fun hD => (BK.PairSeparation.noCross (BK.Detachable.sep h)) x hxE y hD ha⟩,ha⟩⟩
  refine ⟨hK,hMax,?_⟩
  ext x
  simp only [mem_filter,mem_erase]
  constructor
  · intro ⟨hx,hd⟩
    have hu : x ≠ u := fun e => (by decide : (4 : ℕ) ≠ 5) (hu4.symm.trans (congrArg (fun z => (nb K (S \ D) z).card) e ▸ hd))
    have hv : x ≠ v := fun e => (by decide : (4 : ℕ) ≠ 5) (hv4.symm.trans (congrArg (fun z => (nb K (S \ D) z).card) e ▸ hd))
    exact ⟨hv,hu,(mem_sdiff.mp hx).1,(eq_nb hx hu hv) ▸ hd⟩
  · intro ⟨hv,hu,hx,hd⟩
    have hx' := mem_sdiff.mpr ⟨hx,fun hD => (by decide : (4 : ℕ) ≠ 5) ((h.low hJ hD).symm.trans hd)⟩
    exact ⟨hx',by rw [eq_nb hx' hu hv,hd]⟩



lemma ore_of_pruned (h : Detachable J S u v E D) (hJ : Critical4 J S)
    (hdeg : ∀ x ∈ S, (nb J S x).card ≤ 5)
    (hOre : FiveOre ((J ⊔ SimpleGraph.edge u v).induce ((S \ D : Finset U) : Set U))) :
    FiveOre (J.induce (S : Set U)) := by
  let M := ((S \ D : Finset U) : Set U)
  let N := Option (D : Set U)
  let Keep : ↑(S : Set U) → Prop := fun a => a.val ∉ D
  have hD : D ⊆ S := fun x hx => (h.mem_sides.mp (mem_union_right _ hx)).1
  let el : M ≃ {a : (S : Set U) // Keep a} :=
    ⟨fun a => ⟨⟨a,(mem_sdiff.mp a.property).1⟩,(mem_sdiff.mp a.property).2⟩,
      fun a => ⟨a.val.val,mem_sdiff.mpr ⟨a.val.property,a.property⟩⟩,
      fun _ => rfl, fun _ => rfl⟩
  let ed : {n : N // n ≠ none} ≃ (D : Set U) :=
    ⟨fun n => n.val.get (by cases he : n.val with
        | none => exact False.elim (n.property he)
        | some d => simp),
      fun d => ⟨some d,by simp⟩,
      fun n => by
        apply Subtype.ext
        cases he : n.val with
        | none => exact False.elim (n.property he)
        | some d => simp [he],
      fun _ => rfl⟩
  let er : (D : Set U) ≃ {a : (S : Set U) // ¬ Keep a} :=
    ⟨fun a => ⟨⟨a,hD a.property⟩,not_not_intro a.property⟩,
      fun a => ⟨a.val.val,not_not.mp a.property⟩,fun _ => rfl, fun _ => rfl⟩
  let e := (Equiv.sumCongr el (ed.trans er)).trans (Equiv.sumCompl Keep)
  have elVal (a : M) : (e (.inl a)).val = a.val := rfl
  have erVal (n : {n : N // n ≠ none}) : (e (.inr n)).val = (ed n).val := rfl
  have huD : u ∉ D := fun hh => (h.mem_sides.mp (mem_union_right _ hh)).2.1 rfl
  have hvD : v ∉ D := fun hh => (h.mem_sides.mp (mem_union_right _ hh)).2.2 rfl
  let x : M := ⟨u,mem_sdiff.mpr ⟨(BK.PairSeparation.hu (BK.Detachable.sep h)),huD⟩⟩
  let y : M := ⟨v,mem_sdiff.mpr ⟨(BK.PairSeparation.hv (BK.Detachable.sep h)),hvD⟩⟩
  let A := (J ⊔ SimpleGraph.edge u v).induce M
  let B : SimpleGraph N := ⊤
  let C := J.induce (S : Set U)
  let P : Set N := {n | ∃ d : (D : Set U), n = some d ∧ J.Adj u d}
  have hRelated := h.color_relations hJ
  have hDegree := (BK.Detachable.sep h).l310_degrees hJ hdeg hRelated.1 hRelated.2
  have huv := ((BK.Detachable.sep h).l310_relations hJ).1
  have hK5 : Nonempty (B ≃g (⊤ : SimpleGraph (Fin 5))) := by
    have hCard : Fintype.card N = 5 := by
      change Fintype.card (Option (D : Set U)) = 5
      rw [Fintype.card_option]
      change (univ : Finset (D : Set U)).card + 1 = 5
      rw [univ_eq_attach,card_attach,(BK.Detachable.four h)]
    let ef := Fintype.equivFinOfCardEq hCard
    exact ⟨⟨ef,fun {a b} => ⟨fun h => fun he => h (congrArg ef he),fun h => fun he => h (ef.injective he)⟩⟩⟩
  have hComp : OreComposition A B C x y none P e := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · change J.Adj u v ∨ (SimpleGraph.edge u v).Adj u v
      rw [SimpleGraph.edge_adj]
      exact Or.inr ⟨Or.inl ⟨rfl,rfl⟩,(BK.PairSeparation.ne (BK.Detachable.sep h))⟩
    · obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (nb J D u).card by rw [hDegree.2.2.1]; decide)
      exact ⟨some ⟨d,(mem_nb.mp hd).1⟩,⟨_,rfl,(mem_nb.mp hd).2⟩,by simp [B]⟩
    · obtain ⟨d,hd⟩ := card_pos.mp (show 0 < (nb J D v).card by rw [hDegree.2.2.2.1]; decide)
      obtain ⟨hdD,hdV⟩ := mem_nb.mp hd
      refine ⟨some ⟨d,hdD⟩,?_,by simp [B]⟩
      rintro ⟨a,he,ha⟩
      have eq := congrArg Subtype.val (Option.some.inj he)
      have had : J.Adj u d := by
        change d = a.val at eq
        rw [eq]
        exact ha
      exact (BK.Detachable.sep h).l310_no_common hJ hRelated.1 hdD had hdV
    · intro a b
      change J.Adj (e (.inl a)).val (e (.inl b)).val ↔
        (J.Adj a.val b.val ∨ (SimpleGraph.edge u v).Adj a.val b.val) ∧ s(a,b) ≠ s(x,y)
      rw [elVal,elVal,SimpleGraph.edge_adj]
      have equ : s(a,b) = s(x,y) ↔ a.val = u ∧ b.val = v ∨ a.val = v ∧ b.val = u := by
        simp only [Sym2.eq_iff]
        exact ⟨fun hh => hh.elim (fun h => Or.inl ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩)
          (fun h => Or.inr ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩),
          fun hh => hh.elim (fun h => Or.inl ⟨Subtype.ext h.1,Subtype.ext h.2⟩)
            (fun h => Or.inr ⟨Subtype.ext h.1,Subtype.ext h.2⟩)⟩
      have hn : J.Adj a.val b.val → ¬ (a.val = u ∧ b.val = v ∨ a.val = v ∧ b.val = u) :=
        fun ha hh => hh.elim (fun he => huv (he.1 ▸ he.2 ▸ ha)) (fun he => huv (he.1 ▸ he.2 ▸ ha).symm)
      exact ⟨fun ha => ⟨Or.inl ha, fun h => hn ha (equ.mp h)⟩,
        fun h => h.1.elim id (fun he => False.elim (h.2 (equ.mpr he.1)))⟩
    · intro a b
      change J.Adj (e (.inr a)).val (e (.inr b)).val ↔ a.val ≠ b.val
      rw [erVal,erVal]
      exact ⟨fun ha he => ha.ne (congrArg (fun n => (ed n).val) (Subtype.ext he)),
        fun he => (BK.Detachable.clique h) _ (ed a).property _ (ed b).property
          (fun hh => he (congrArg Subtype.val (ed.injective (Subtype.ext hh))))⟩
    · intro a n
      change J.Adj (e (.inl a)).val (e (.inr n)).val ↔
        (none ≠ n.val) ∧ (a = x ∧ n.val ∈ P ∨ a = y ∧ n.val ∉ P)
      rw [elVal,erVal]
      have hn : n.val = some (ed n) := by
        cases h : n.val with
        | none => exact False.elim (n.property h)
        | some d => simp [ed,h]
      have he : n.val ∈ P ↔ J.Adj u (ed n).val := by
        rw [hn]
        exact ⟨fun ⟨d,h,hd⟩ => Option.some.inj h ▸ hd,fun h => ⟨ed n,rfl,h⟩⟩
      have hX : a = x ↔ a.val = u := ⟨congrArg Subtype.val,fun h => Subtype.ext (show _ = _ from h)⟩
      have hY : a = y ↔ a.val = v := ⟨congrArg Subtype.val,fun h => Subtype.ext (show _ = _ from h)⟩
      rw [hX,hY,he]
      have hs := mem_sdiff.mp a.property
      have hd := (ed n).property
      have hContact := h.endpoint_contacts hJ hd
      refine ⟨fun ha => ⟨n.property.symm,?_⟩,fun ⟨_,ha⟩ => ?_⟩
      · by_cases hx : a.val = u
        · exact Or.inl ⟨hx,hx ▸ ha⟩
        by_cases hy : a.val = v
        · exact Or.inr ⟨hy,fun hU => (BK.Detachable.sep h).l310_no_common hJ hRelated.1 hd hU (hy ▸ ha)⟩
        exact False.elim ((BK.PairSeparation.noCross (BK.Detachable.sep h)) a.val
          ((mem_union.mp (h.mem_sides.mpr ⟨hs.1,hx,hy⟩)).resolve_right hs.2) _ hd ha)
      · rcases ha with ⟨he,ha⟩ | ⟨he,hn⟩
        · exact he.symm ▸ ha
        · exact he.symm ▸ (hContact.resolve_left (fun h => hn h.1.symm)).1.symm
  exact fun P' hk hcomp => hcomp M N (S : Set U) A B C x y none P e
    (hOre P' hk hcomp) (hk N B hK5) hComp


private lemma flip (h : Detachable J S u v E D) : Detachable J S v u E D :=
  (BK.Detachable.mk ((BK.PairSeparation.mk ((BK.PairSeparation.ne (BK.Detachable.sep h)).symm) ((BK.PairSeparation.hv (BK.Detachable.sep h))) ((BK.PairSeparation.hu (BK.Detachable.sep h))) ((BK.PairSeparation.left_ne (BK.Detachable.sep h))) ((BK.PairSeparation.right_ne (BK.Detachable.sep h))) (
    (BK.PairSeparation.split (BK.Detachable.sep h)).trans (by ext x; simp only [mem_erase]; tauto)) ((BK.PairSeparation.disjoint (BK.Detachable.sep h))) ((BK.PairSeparation.noCross (BK.Detachable.sep h))))) ((BK.Detachable.clique h)) ((BK.Detachable.four h)))


lemma prune_preserves_other (h : Detachable J S u v E D) (hJ : Critical4 J S)
    (hdeg : ∀ x ∈ S, (nb J S x).card ≤ 5)
    {a b : U} {E' D' : Finset U} (h' : Detachable J S a b E' D')
    (ha : a ≠ u) (ha' : a ≠ v) :
    Detachable (J ⊔ SimpleGraph.edge u v) (S \ D) a b (E' \ D) D' := by
  have hu' : u ≠ b := by
    intro e
    subst b
    exact (BK.Detachable.sep h).l310_pairs_disjoint hJ hdeg (h.color_relations hJ).1 (h.color_relations hJ).2
      (BK.Detachable.sep h'.flip) ha'
  have hv' : v ≠ b := by
    intro e
    subst b
    exact (BK.Detachable.sep h.flip).l310_pairs_disjoint hJ hdeg (h.flip.color_relations hJ).1 (h.flip.color_relations hJ).2
      (BK.Detachable.sep h'.flip) ha
  have degree := (BK.Detachable.sep h).l310_degrees hJ hdeg (h.color_relations hJ).1 (h.color_relations hJ).2
  have degree' := (BK.Detachable.sep h').l310_degrees hJ hdeg (h'.color_relations hJ).1 (h'.color_relations hJ).2
  have noHigh {x : U} (hx : (nb J S x).card = 5) : x ∉ D :=
    fun hD => (by decide : (4 : ℕ) ≠ 5) ((h.low hJ hD).symm.trans hx)
  have noHigh' {x : U} (hx : (nb J S x).card = 5) : x ∉ D' :=
    fun hD => (by decide : (4 : ℕ) ≠ 5) ((h'.low hJ hD).symm.trans hx)
  have haD := noHigh degree'.2.2.2.2.1
  have hbD := noHigh degree'.2.2.2.2.2
  have huE' : u ∈ E' := (mem_union.mp (h'.mem_sides.mpr ⟨(BK.PairSeparation.hu (BK.Detachable.sep h)),ha.symm,hu'⟩)).resolve_right
    (noHigh' degree.2.2.2.2.1)
  have hDD' : Disjoint D D' := by
    apply disjoint_left.mpr
    intro z hz hz'
    have hNeighbor {w : U} (hwS : w ∈ S) (hwu : w ≠ u) (hwv : w ≠ v)
        (hwH : (nb J S w).card = 5) : ¬ J.Adj z w := fun hn =>
      (BK.PairSeparation.noCross (BK.Detachable.sep h)) w ((mem_union.mp (h.mem_sides.mpr ⟨hwS,hwu,hwv⟩)).resolve_right (noHigh hwH)) z hz hn.symm
    exact (h'.has_endpoint_neighbor hJ hz').elim
      (hNeighbor (BK.PairSeparation.hu (BK.Detachable.sep h')) ha ha' degree'.2.2.2.2.1)
      (hNeighbor (BK.PairSeparation.hv (BK.Detachable.sep h')) hu'.symm hv'.symm degree'.2.2.2.2.2)
  refine Detachable.mk (PairSeparation.mk ((BK.PairSeparation.ne (BK.Detachable.sep h'))) (mem_sdiff.mpr ⟨(BK.PairSeparation.hu (BK.Detachable.sep h')),haD⟩) (mem_sdiff.mpr ⟨(BK.PairSeparation.hv (BK.Detachable.sep h')),hbD⟩) ⟨u, mem_sdiff.mpr ⟨huE', noHigh degree.2.2.2.2.1⟩⟩ ((BK.PairSeparation.right_ne (BK.Detachable.sep h'))) (?_) ((BK.PairSeparation.disjoint (BK.Detachable.sep h')).mono_left sdiff_subset) (?_)) ?_ (BK.Detachable.four h')
  · ext x
    have hn : x ∈ D' → x ∉ D := fun hh hd => disjoint_left.mp hDD' hd hh
    have he : x ∈ E' ∨ x ∈ D' ↔ x ∈ S ∧ x ≠ a ∧ x ≠ b := by
      rw [← mem_union]
      exact h'.mem_sides
    simp only [mem_union,mem_sdiff,mem_erase]
    tauto
  · intro x hx y hy hAdj
    rcases hAdj with hAdj | hAdj
    · exact (BK.PairSeparation.noCross (BK.Detachable.sep h')) x (mem_sdiff.mp hx).1 y hy hAdj
    · rw [SimpleGraph.edge_adj] at hAdj
      rcases hAdj.1 with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact noHigh' degree.2.2.2.2.2 hy
      · exact noHigh' degree.2.2.2.2.1 hy
  · exact fun x hx y hy hn => Or.inl ((BK.Detachable.clique h') x hx y hy hn)

end Detachable

private lemma Critical4.induce_critical {S : Finset U} (h : Critical4 J S) :
    let K := J.induce (S : Set U)
    ¬ K.Colorable 4 ∧ ∀ T : K.Subgraph, T ≠ ⊤ → T.coe.Colorable 4 := by
  let K := J.induce (S : Set U)
  refine ⟨?_,?_⟩
  · rintro ⟨c⟩
    let f (v : U) : Fin 4 := if hv : v ∈ S then c ⟨v,hv⟩ else 0
    exact h.noColor f fun v hv w hw hAdj => by
      have hc := c.valid (v := ⟨v,hv⟩) (w := ⟨w,hw⟩) hAdj
      simpa [f,hv,hw] using hc
  · intro T hT
    by_cases hs : T.verts = Set.univ
    swap
    · let A := S.filter (fun v => ∃ h : v ∈ S, (⟨v,h⟩ : (S : Set U)) ∈ T.verts)
      have hsub : A ⊆ S := filter_subset _ _
      have hne : A ≠ S := by
        intro e
        apply hs
        ext v
        have h : v.val ∈ A := e.symm ▸ v.property
        simpa [A] using (mem_filter.mp h).2
      obtain ⟨c,hc⟩ := h.vertexMinimal A hsub hne
      refine ⟨⟨fun v => c v.val.val,?_⟩⟩
      intro v w hAdj
      exact hc v.val.val (mem_filter.mpr ⟨v.val.property,⟨v.val.property,v.property⟩⟩)
        w.val.val (mem_filter.mpr ⟨w.val.property,⟨w.val.property,w.property⟩⟩) (T.adj_sub hAdj)
    have hm : ∃ x y, K.Adj x y ∧ ¬ T.Adj x y := by
      by_contra hn
      push Not at hn
      apply hT
      apply SimpleGraph.Subgraph.ext hs
      funext x y
      exact propext ⟨T.adj_sub,hn x y⟩
    obtain ⟨x,y,hxy,hny⟩ := hm
    let L := J.deleteEdges {s(x.val,y.val)}
    obtain ⟨c,hc⟩ := h.edgeMinimal L (SimpleGraph.deleteEdges_le _)
      ⟨x.val,x.property,y.val,y.property,hxy,fun he => (SimpleGraph.deleteEdges_adj.mp he).2 rfl⟩
    refine ⟨⟨fun v => c v.val.val,?_⟩⟩
    intro v w hAdj
    apply hc v.val.val v.val.property w.val.val w.val.property
    refine SimpleGraph.deleteEdges_adj.mpr ⟨T.adj_sub hAdj,?_⟩
    intro he
    rcases Sym2.eq_iff.mp he with ⟨hv,hw⟩ | ⟨hv,hw⟩
    · have h₁ : v.val = x := Subtype.ext hv
      have h₂ : w.val = y := Subtype.ext hw
      exact hny (h₁ ▸ h₂ ▸ hAdj)
    · have h₁ : v.val = y := Subtype.ext hv
      have h₂ : w.val = x := Subtype.ext hw
      exact hny (h₁ ▸ h₂ ▸ hAdj.symm)


/-- Adjacency among the highs is transitive on distinct vertices. -/
def HighCliqueGraph (S : Finset U) : Prop :=
  ∀ x ∈ S.filter (fun x => (nb J S x).card = 5),
  ∀ y ∈ S.filter (fun x => (nb J S x).card = 5),
  ∀ z ∈ S.filter (fun x => (nb J S x).card = 5),
    x ≠ z → J.Adj x y → J.Adj y z → J.Adj x z



private lemma high_joint_neighbors {S : Finset U} (h1 : DensityH1) (hJ : Critical4 J S)
    (hdeg : ∀ x ∈ S, (nb J S x).card ≤ 5) (hOre : ¬ FiveOre (J.induce (S : Set U))) :
    ∃ x ∈ S.filter (fun x => (nb J S x).card = 5),
      ∃ y ∈ S.filter (fun x => (nb J S x).card = 5),
      ∃ z ∈ S.filter (fun x => (nb J S x).card = 5),
      y ≠ z ∧ J.Adj x y ∧ J.Adj x z := by
  let K := J.induce (S : Set U)
  let H := S.filter (fun x => (nb J S x).card = 5)
  have hHigh (v : (S : Set U)) : v ∈ highs K ↔ v.val ∈ H := by
    simp only [highs,H,mem_filter,mem_univ,true_and]
    rw [nb_card_induce J]
    exact ⟨fun h => ⟨v.property,h⟩,fun h => h.2⟩
  by_contra hn
  push Not at hn
  have hDeg : ∀ v ∈ highs K, (nb K (highs K) v).card ≤ 1 := by
    intro v hv
    apply card_le_one.mpr
    intro a ha b hb
    apply Subtype.ext
    have ⟨haH,haJ⟩ := mem_nb.mp ha
    have ⟨hbH,hbJ⟩ := mem_nb.mp hb
    by_contra he
    exact hn _ ((hHigh v).mp hv) _ ((hHigh a).mp haH) _ ((hHigh b).mp hbH) he haJ hbJ
  have hc := hJ.induce_critical
  exact hOre (l61 K h1 hc.1 hc.2
    (fun v => nb_card_induce J S v ▸ hJ.min_degree v.property)
    (fun v => nb_card_induce J S v ▸ hdeg v v.property) hDeg)


lemma l62 {S : Finset U} (h1 : DensityH1) (hJ : Critical4 J S)
    (hdeg : ∀ x ∈ S, (nb J S x).card ≤ 5) (hClq : HighCliqueGraph J S)
    (hOre : ¬ FiveOre (J.induce (S : Set U))) :
    ∃ T ⊆ S.filter (fun x => (nb J S x).card = 5), T.card = 3 ∧
      Clq J T ∧ ∀ x ∈ T, ¬ DetachableEndpoint J S x := by
  suffices recur : ∀ n : ℕ, ∀ (L : SimpleGraph U) [DecidableRel L.Adj] {S : Finset U},
    S.card = n → Critical4 L S → (∀ x ∈ S, (nb L S x).card ≤ 5) →
    HighCliqueGraph L S → ¬ FiveOre (L.induce (S : Set U)) →
    ∃ T ⊆ S.filter (fun x => (nb L S x).card = 5), T.card = 3 ∧
      Clq L T ∧ ∀ x ∈ T, ¬ DetachableEndpoint L S x from
        recur S.card J rfl hJ hdeg hClq hOre
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L _ S hCard hJ hdeg hClq hOre
    let H := S.filter (fun x => (nb L S x).card = 5)
    by_cases he : ∃ u v E D, Detachable L S u v E D
    · obtain ⟨u,v,E,D,h⟩ := he
      let K := L ⊔ SimpleGraph.edge u v
      let S' := S \ D
      let H' := S'.filter (fun x => (nb K S' x).card = 5)
      obtain ⟨hK,hmax,hEq⟩ := h.prune hJ hdeg
      change H' = (H.erase u).erase v at hEq
      have hlt : S'.card < n := by
        rw [← hCard,card_sdiff_of_subset (fun x hx => (h.mem_sides.mp (mem_union_right _ hx)).1),(BK.Detachable.four h)]
        have hh := card_le_card (fun x hx => (h.mem_sides.mp (mem_union_right _ hx)).1 : D ⊆ S)
        rw [(BK.Detachable.four h)] at hh
        omega
      have hOld {x : U} (hx : x ∈ H') : x ∈ H ∧ x ≠ u ∧ x ≠ v := by
        rw [hEq,mem_erase,mem_erase] at hx
        tauto
      have hAdj {x y : U} (hx : x ∈ H') : K.Adj x y ↔ L.Adj x y := by
        obtain ⟨_,hxu,hxv⟩ := hOld hx
        change L.Adj x y ∨ (SimpleGraph.edge u v).Adj x y ↔ _
        rw [SimpleGraph.edge_adj]
        simp [hxu,hxv]
      have hClq' : HighCliqueGraph K S' := fun x hx y hy z hz hn hxy hyz =>
        (hAdj hx).mpr (hClq x (hOld hx).1 y (hOld hy).1 z (hOld hz).1 hn
          ((hAdj hx).mp hxy) ((hAdj hy).mp hyz))
      obtain ⟨T,hT,hT3,hTC,hEnd⟩ := ih _ hlt K rfl hK hmax hClq'
        (fun h' => hOre (h.ore_of_pruned hJ hdeg h'))
      refine ⟨T,fun x hx => (hOld (hT hx)).1,hT3,fun x hx y hy hn =>
        (hAdj (hT hx)).mp (hTC x hx y hy hn),?_⟩
      rintro x hx ⟨w,E',D',h'⟩
      obtain ⟨_,hxu,hxv⟩ := hOld (hT hx)
      exact hEnd x hx ⟨w,E' \ D,D',h.prune_preserves_other hJ hdeg h' hxu hxv⟩
    · obtain ⟨x,hx,y,hy,z,hz,hyz,hxy,hxz⟩ := high_joint_neighbors L h1 hJ hdeg hOre
      have hyz' : L.Adj y z := hClq y hy x hx z hz hyz hxy.symm hxz
      let T : Finset U := {x,y,z}
      have hc : T.card = 3 := by
        unfold T
        rw [card_insert_of_notMem (by simp [hxy.ne,hxz.ne]),card_pair hyz]
      refine ⟨T,insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)),hc,?_,?_⟩
      · intro a ha b hb hn
        simp only [T,mem_insert,mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        all_goals first | contradiction | exact hxy | exact hxz | exact hyz' |
          exact hxy.symm | exact hxz.symm | exact hyz'.symm
      · rintro a _ ⟨b,E,D,hh⟩
        exact he ⟨a,b,E,D,hh⟩



end

end BK

namespace BK

open Finset

namespace OreForm

end OreForm

namespace OreForm

end OreForm

end BK

namespace BK
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

namespace O5Copy

variable {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}

end O5Copy

section Reduced

variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace State


lemma MarkIndexing.exists_reducedState {F : FirstFamily G} {M : MarkMatching G}
    (J : MarkIndexing F M) (H : Bool → Finset V) (root base : State G)
    (h : ∃ s, J.BalancedState H root base s) : ∃ s, J.ReducedState H root base s := by
  classical
  obtain ⟨a,ha,hMin⟩ := Nat.find_spec (show ∃ n, ∃ s, J.BalancedState H root base s ∧
      s.isolatedO5Total = n from by
    obtain ⟨s,hs⟩ := h
    exact ⟨s.isolatedO5Total,s,hs,rfl⟩)
  let n := a.isolatedO5Total
  have hFirst (t : State G) (ht : J.BalancedState H root base t) : n ≤ t.isolatedO5Total := by
    classical
    rw [show n = _ from hMin]
    exact Nat.find_min' _ ⟨t,ht,rfl⟩
  let P (m : Nat) := ∃ s, J.BalancedState H root base s ∧
    s.isolatedO5Total = n ∧ s.redTotal = m
  have hP : ∃ m, P m := ⟨a.redTotal,a,ha,rfl,rfl⟩
  obtain ⟨s,hs,hsn,hsr⟩ := Nat.find_spec hP
  refine ⟨s,hs,fun t ht => hsn.symm ▸ hFirst t ht,fun t ht he => ?_⟩
  rw [hsr]
  exact Nat.find_min' hP ⟨t,ht,he.trans hsn,rfl⟩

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

variable [HasOreCatalog]
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

namespace ExposureShape

variable {T I P R : Finset V} {x y z : V}

end ExposureShape

end BK

namespace BK

variable [HasOreCatalog]
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]

lemma replacementInfo (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y : V} (h : s.DirectReplacement t x y) :
    t.left = insert y (s.left.erase x) ∧ t.right = insert x (s.right.erase y) ∧
      y ∈ s.right ∧ t.Primary ∧ t.ReleasableLeft y ∧ y ∈ t.left := by
  obtain ⟨r, he, hv, ho, ht⟩ := h.exchange
  have hy : y ∈ s.right := he.occupied
  have hne : x ≠ y := fun e => disjoint_left.mp s.sepSides h.occupied (e.symm ▸ hy)
  have hl : t.left = insert y (s.left.erase x) := by
    rw [ht]
    change insert y r.right = _
    rw [he.right_eq]
    rfl
  have hr : t.right = insert x (s.right.erase y) := by
    rw [ht]
    change r.left = _
    rw [he.left_eq]
    change (insert x s.right).erase y = _
    ext a
    simp only [mem_insert,mem_erase]
    exact ⟨fun ⟨hn,ha⟩ => ha.imp id (fun ha => ⟨hn,ha⟩),
      fun h' => h'.elim (fun e => ⟨fun e' => hne (e.symm.trans e'),Or.inl e⟩)
        (fun ⟨hn,ha⟩ => ⟨hn,Or.inr ha⟩)⟩
  have hp := primary_swap (primary_vacate hs h.occupied h.releasable)
  have hprim := primary_swap (he.primary hp)
  have hfill := open_fill hG hprim hv ho
  have htp : t.Primary := ht.symm ▸ hfill.2.2
  have hn : y ∉ r.swap.left := fun h => disjoint_left.mp r.swap.sepLeft h hv
  have hval := le_antisymm (hprim t) (htp r.swap)
  conv at hval => rhs; rw [ht]
  change alpha G r.swap.left + alpha G r.swap.right + 5 * r.swap.vacancies.card =
    alpha G (insert y r.swap.left) + alpha G r.swap.right + 5 * (r.swap.vacancies.erase y).card at hval
  rw [card_erase_of_mem hv] at hval
  have hpos := card_pos.mpr ⟨y,hv⟩
  have hRel : t.ReleasableLeft y := by
    rw [ht]
    change (alpha G (insert y r.swap.left) : ℤ) - alpha G ((insert y r.swap.left).erase y) = 5
    rw [erase_insert hn]
    omega
  exact ⟨hl,hr,hy,htp,hRel,hl.symm ▸ mem_insert_self _ _⟩


end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace DeletionPair

variable {Z C C' : Finset V} {x y : V}

end DeletionPair

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]


lemma support_five (hG : Host G) {s : State G} (hs : s.Primary) {x : V}
    (hx : x ∈ s.left) (hr : s.ReleasableLeft x) :
    Five G (insert x (nb G s.right x)) := by
  have hQ := (releasable_support hG hs hx hr).2.2.2.1
  exact ⟨hQ.1.insert (fun _ hv _ => (mem_nb.mp hv).2),
    by rw [card_insert_of_notMem (fun hv => (mem_nb.mp hv).2.ne rfl),hQ.2]⟩



lemma replacement_class_eq (hG : Host G) {s t : State G} (hs : s.Primary) {x y : V}
    (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x) :
    t.supportClass y = s.supportClass x := by
  obtain ⟨_,hR,_,htP,hyRel,hyL⟩ := replacementInfo hG hs hd
  let Q := nb G s.right x
  have hQ := (releasable_support hG hs hd.occupied hd.releasable).2.2.2.1
  have hQ' := (releasable_support hG htP hyL hyRel).2.2.2.1
  have hxQ : x ∉ Q := fun hv => (mem_nb.mp hv).2.ne rfl
  have hN : nb G t.right y = insert x (Q.erase y) := by
    apply (eq_of_subset_of_card_le _ (show (nb G t.right y).card ≤
        (insert x (Q.erase y)).card by rw [hQ'.2,card_insert_of_notMem
          (fun he => hxQ (mem_of_mem_erase he)),card_erase_of_mem hyQ,hQ.2])).symm
    intro v hv
    rw [hR]
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_nb.mpr ⟨mem_insert_self _ _,(mem_nb.mp hyQ).2.symm⟩
    · obtain ⟨hvy,hvQ⟩ := mem_erase.mp hv
      exact mem_nb.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hvy,(mem_nb.mp hvQ).1⟩),
        hQ.1 _ hyQ _ hvQ hvy.symm⟩
  unfold State.supportClass
  rw [hN,insert_comm,insert_erase hyQ]


end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace O5Copy

end O5Copy

namespace O5Dynamics


end O5Dynamics

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G J : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel J.Adj]

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

section TreeCuts

variable {J : SimpleGraph V} [DecidableRel J.Adj]

end TreeCuts

section TrialContacts

variable {J : SimpleGraph V} [DecidableRel J.Adj]

lemma l73_trial_contacts (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hx : x ∈ S) (hShare : s.SharesSupport)
    (hw : w ∈ s.left.erase x) (hwR : s.ReleasableLeft w) :
    w ∈ t.left ∧ (nb G t.left w).card = 5 ∧
      (G.Adj x w ↔ G.Adj y w) ∧
      nb G t.right w =
        if nb G s.right w = nb G s.right x then insert x ((nb G s.right w).erase y)
        else nb G s.right w := by
  obtain ⟨hl,hr,hy,_,_,_⟩ := replacementInfo hG hs hd
  obtain ⟨hne,hwL⟩ := mem_erase.mp hw
  have hEq : G.Adj x w ↔ nb G s.right w = nb G s.right x := by
    exact ⟨fun he => (hShare x w hd.occupied hwL hd.releasable hwR he).symm,
      fun he => l311_adj_of_shared hG hs hJ hJG hS hx hwL hne.symm hd.releasable hwR he.symm⟩
  have hYEq : G.Adj y w ↔ nb G s.right w = nb G s.right x := by
    constructor
    · intro he
      exact (releasable_support_disjoint hG hs hwL hd.occupied hwR hd.releasable).resolve_right
        (fun hh => disjoint_left.mp hh (mem_nb.mpr ⟨hy,he.symm⟩) hyQ)
    · intro he
      exact (mem_nb.mp (he.symm ▸ hyQ)).2.symm
  have hAdj := hEq.trans hYEq.symm
  have hyOld : y ∉ s.left.erase x := fun he =>
    disjoint_left.mp s.sepSides (mem_of_mem_erase he) hy
  have hxOld : x ∉ s.left.erase x := notMem_erase _ _
  have hCard (v : V) (hv : v ∉ s.left.erase x) :
      (nb G (insert v (s.left.erase x)) w).card =
        (nb G (s.left.erase x) w).card + (if G.Adj v w then 1 else 0) := by
    rw [nb_split (G := G) (s.left.erase x) (insert v (s.left.erase x)) (subset_insert _ _)]
    have he : insert v (s.left.erase x) \ s.left.erase x = {v} := by
      ext u
      simp only [mem_sdiff,mem_insert,mem_singleton]
      exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨Or.inl h,fun h' => hv (h ▸ h')⟩⟩
    rw [he]
    by_cases ha : G.Adj v w
    · have he : nb G {v} w = {v} := by ext u; by_cases he : u = v <;> simp [he,ha.symm]
      rw [he,card_singleton,if_pos ha]
    · have ha' : ¬ G.Adj w v := fun h => ha h.symm
      have he : nb G {v} w = ∅ := by ext u; by_cases he : u = v <;> simp [he,ha']
      simp [he,ha]
  have hOld := (releasable_support hG hs hwL hwR).2.2.1
  have heL : insert x (s.left.erase x) = s.left := insert_erase hd.occupied
  have h5 : (nb G t.left w).card = 5 := by
    rw [← heL,hCard x hxOld] at hOld
    rw [hl,hCard y hyOld]
    by_cases he : G.Adj x w
    · simpa only [if_pos he,if_pos (hAdj.mp he)] using hOld
    · have hn : ¬ G.Adj y w := fun he' => he (hAdj.mpr he')
      simpa only [if_neg he,if_neg hn] using hOld
  refine ⟨hl.symm ▸ mem_insert_of_mem hw,h5,hAdj,?_⟩
  rw [hr]
  split
  · rename_i he
    have ha := (hEq.mpr he).symm
    ext v
    simp only [mem_nb,mem_insert,mem_erase]
    constructor
    · rintro ⟨rfl | hs,hadj⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hs.1,hs.2,hadj⟩
    · rintro (rfl | ⟨hne,hs,hadj⟩)
      · exact ⟨Or.inl rfl,ha⟩
      · exact ⟨Or.inr ⟨hne,hs⟩,hadj⟩
  · rename_i he
    have hax := fun (hadj : G.Adj w x) => he (hEq.mp hadj.symm)
    have hay := fun (hadj : G.Adj w y) => he (hYEq.mp hadj.symm)
    ext v
    simp only [mem_nb,mem_insert,mem_erase]
    constructor
    · rintro ⟨rfl | ⟨_,hv⟩,hadj⟩
      · exact (hax hadj).elim
      · exact ⟨hv,hadj⟩
    · rintro ⟨hv,hadj⟩
      exact ⟨Or.inr ⟨fun e => hay (e ▸ hadj),hv⟩,hadj⟩

end TrialContacts

section Branches

end Branches

section CriticalIntersection

variable {J : SimpleGraph V} [DecidableRel J.Adj]

end CriticalIntersection

section Exclusion

variable {J : SimpleGraph V} [DecidableRel J.Adj]

end Exclusion

section Persistence

variable {J : SimpleGraph V} [DecidableRel J.Adj]

end Persistence

section CommonContacts

variable {J : SimpleGraph V} [DecidableRel J.Adj]

end CommonContacts
end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]


@[simp] lemma mem_releasables_bk {s : State G} {v : V} :
    v ∈ s.releasables ↔ v ∈ s.left ∧ s.ReleasableLeft v := by
  classical
  exact mem_filter



lemma replacement_support_eq (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y : V} (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x) :
    nb G t.right y = insert x ((nb G s.right x).erase y) := by
  obtain ⟨_,hr,_,ht,hyRel,hyL⟩ := replacementInfo hG hs hd
  have hxY : x ∉ s.right := fun h => disjoint_left.mp s.sepSides hd.occupied h
  have hQ := (releasable_support hG hs hd.occupied hd.releasable).2.2.2.1
  have hNew := releasable_support hG ht hyL hyRel
  have hxErase : x ∉ (nb G s.right x).erase y := fun h => hxY (mem_nb.mp (mem_of_mem_erase h)).1
  apply (eq_of_subset_of_card_le _ (show (nb G t.right y).card ≤
    (insert x ((nb G s.right x).erase y)).card by
    rw [hNew.2.2.2.1.2,card_insert_of_notMem hxErase,card_erase_of_mem hyQ,hQ.2])).symm
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · exact mem_nb.mpr ⟨hr.symm ▸ mem_insert_self _ _,(mem_nb.mp hyQ).2.symm⟩
  · obtain ⟨hn,ha⟩ := mem_erase.mp ha
    exact mem_nb.mpr ⟨hr.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨hn,(mem_nb.mp ha).1⟩),
      hQ.1 y hyQ a ha hn.symm⟩


lemma replacement_opposite_iso (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y : V} (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x) :
    let f := Equiv.swap x y
    (∀ v, f v ∈ t.right ↔ v ∈ s.right) ∧
    ∀ a ∈ s.right, ∀ b ∈ s.right, G.Adj (f a) (f b) ↔ G.Adj a b := by
  obtain ⟨hl,hr,hy,ht,hyRel,hyL⟩ := replacementInfo hG hs hd
  have hxY : x ∉ s.right := fun h => disjoint_left.mp s.sepSides hd.occupied h
  have hne : x ≠ y := (mem_nb.mp hyQ).2.ne
  let f := Equiv.swap x y
  have hfix {v : V} (hv : v ∈ s.right) (hvy : v ≠ y) : f v = v :=
    Equiv.swap_apply_of_ne_of_ne (fun he => hxY (he ▸ hv)) hvy
  have hNew := releasable_support hG ht hyL hyRel
  have hQeq := replacement_support_eq hG hs hd hyQ
  have hSame {v : V} (hv : v ∈ s.right) (hvy : v ≠ y) : G.Adj x v ↔ G.Adj y v := by
    have hvT : v ∈ t.right := hr.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨hvy,hv⟩)
    constructor
    · intro h
      exact (mem_nb.mp (hQeq.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨hvy,mem_nb.mpr ⟨hv,h⟩⟩))).2
    · intro h
      have hvN : v ∈ nb G t.right y := by
        have hAll : v ∈ nb G univ y := mem_nb.mpr ⟨mem_univ _,h⟩
        rw [hNew.2.2.2.2] at hAll
        exact (mem_union.mp hAll).resolve_left (fun hh =>
          disjoint_left.mp t.sepSides (mem_nb.mp hh).1 hvT)
      have hh := mem_insert.mp (hQeq ▸ hvN)
      exact (mem_nb.mp (mem_of_mem_erase (hh.resolve_left (fun e => hxY (e ▸ hv))))).2
  change (∀ v, f v ∈ t.right ↔ v ∈ s.right) ∧
    ∀ a ∈ s.right, ∀ b ∈ s.right, G.Adj (f a) (f b) ↔ G.Adj a b
  constructor
  · intro v
    by_cases hvx : v = x
    · subst v
      have hn : y ∉ t.right := disjoint_left.mp t.sepSides hyL
      simp [f,hxY,hn]
    by_cases hvy : v = y
    · subst v
      simp [f,hy,show x ∈ t.right from hr.symm ▸ mem_insert_self _ _]
    · rw [show f v = v from Equiv.swap_apply_of_ne_of_ne hvx hvy,hr]
      simp [hvx,hvy]
  · intro a ha b hb
    by_cases ha' : a = y <;> by_cases hb' : b = y
    · subst a; subst b
      simp
    · subst a
      rw [show f y = x from Equiv.swap_apply_right _ _,hfix hb hb']
      exact hSame hb hb'
    · subst b
      rw [hfix ha ha',show f y = x from Equiv.swap_apply_right _ _]
      exact ⟨fun h => ((hSame ha ha').mp h.symm).symm,fun h => ((hSame ha ha').mpr h.symm).symm⟩
    · rw [hfix ha ha',hfix hb hb']



noncomputable def State.fixed (s : State G) : Finset V :=
  ordinary G s.left \ s.releasables



lemma l74_fixed_of_exchange (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y : V} (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x)
    (ho : ordinary G t.left = insert y ((ordinary G s.left).erase x))
    (hr : t.releasables = insert y (s.releasables.erase x)) :
    t.fixed = s.fixed := by
  have hx := mem_releasables_bk.mpr ⟨hd.occupied,hd.releasable⟩
  have hy : y ∉ ordinary G s.left := fun h =>
    disjoint_left.mp s.sepSides (mem_sdiff.mp h).1 (mem_nb.mp hyQ).1
  ext v
  simp only [State.fixed,ho,hr,mem_sdiff,mem_insert,mem_erase]
  by_cases hvx : v = x
  · subst v
    have : x ≠ y := (mem_nb.mp hyQ).2.ne
    simp [this,hx]
  by_cases hvy : v = y
  · subst v
    simp [hy]
  · simp [hvx,hvy]



@[simp] lemma mem_group_bk {s : State G} {Q : Finset V} {v : V} :
    v ∈ s.group Q ↔ v ∈ s.releasables ∧ nb G s.right v = Q := by
  classical
  exact mem_filter


lemma group_support_on_right (hG : Host G) {s : State G} (hs : s.Primary)
    {x : V} (hx : x ∈ s.releasables) :
    s.right ∩ s.supportClass x = nb G s.right x := by
  obtain ⟨hxL,hxR⟩ := mem_releasables_bk.mp hx
  let p := (s.vacateLeft hxL).swap
  have hp : p.Primary := primary_swap (primary_vacate hs hxL hxR)
  have hpv : x ∈ p.vacancies := mem_insert_self _ _
  have hPack := (releasable_support hG hs hxL hxR).2.2.2.1
  have hi : Incidence (G := G) p.left x (s.supportClass x) :=
    ⟨insert x (nb G s.right x),insert_subset_insert _ (nb_sub _ _),
      support_five hG hs hxL hxR,rfl⟩
  exact (l44_at_four hG hp hpv hi hPack.2).1



lemma l75_classes_disjoint (hG : Host G) {s : State G} (hs : s.Primary)
    {x z : V} (hx : x ∈ s.releasables) (hz : z ∈ s.releasables)
    (hNe : nb G s.right x ≠ nb G s.right z)
    (hA : ∃ A ⊆ s.supportClass x, Clq G A ∧ A.card = 6)
    (hB : ∃ B ⊆ s.supportClass z, Clq G B ∧ B.card = 6) :
    Disjoint (s.supportClass x) (s.supportClass z) := by
  obtain ⟨hxL,hxR⟩ := mem_releasables_bk.mp hx
  obtain ⟨hzL,hzR⟩ := mem_releasables_bk.mp hz
  obtain ⟨A,hAD,hA,hA6⟩ := hA
  obtain ⟨B,hBD,hB,hB6⟩ := hB
  have hNeD : s.supportClass x ≠ s.supportClass z := fun he =>
    hNe ((group_support_on_right hG hs hx).symm.trans (he.symm ▸ group_support_on_right hG hs hz))
  exact hG.l29_disjoint (support_five hG hs hxL hxR) (support_five hG hs hzL hzR)
    hA hB hA6 hB6 hAD hBD hNeD


lemma State.MarkIndexing.exists_optimalState {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) (H : Bool → Finset V) (root base : State G)
    (h : ∃ s, I.ReducedState H root base s) : ∃ s, I.OptimalState H root base s := by
  let : Fintype (State G) := Fintype.ofInjective (fun s : State G => (s.left,s.right,s.vacancies))
    (by
      intro s t he
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg (fun a => a.2.1) he
      have h₃ := congrArg (fun a => a.2.2) he
      cases s
      cases t
      dsimp at h₁ h₂ h₃
      subst_vars
      rfl)
  exact Set.exists_max_image _ State.releasableTotal (Set.toFinite _) h




/-- The move updates the acting group and leaves each other group fixed. -/
lemma groups_after_move (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y : V} (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x)
    (hShare : s.SharesSupport) {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G)
    (hS : S ⊆ s.left) (hx : x ∈ S)
    (hRel : t.releasables = insert y (s.releasables.erase x)) :
    let Q := nb G s.right x
    let Q' := insert x (Q.erase y)
    t.group Q' = insert y ((s.group Q).erase x) ∧
      (∀ R, R ⊆ s.right → R ≠ Q → t.group R = s.group R) ∧
      t.groupCarrier Q' = s.groupCarrier Q := by
  classical
  let Q := nb G s.right x
  let Q' := insert x (Q.erase y)
  have hyNew : nb G t.right y = Q' := replacement_support_eq hG hs hd hyQ
  have hxNot : x ∉ s.right := fun h => disjoint_left.mp s.sepSides hd.occupied h
  have hxQ : x ∈ Q' := mem_insert_self _ _
  have hyN : y ∉ s.left := fun h => disjoint_left.mp s.sepSides h (mem_nb.mp hyQ).1
  have hContacts {v : V} (hv : v ∈ s.releasables.erase x) :
      nb G t.right v = if nb G s.right v = Q then Q' else nb G s.right v := by
    obtain ⟨hvne,hvR⟩ := mem_erase.mp hv
    obtain ⟨hvL,hvR⟩ := mem_releasables_bk.mp hvR
    have ht := (l73_trial_contacts hG hs hd hyQ hJ hJG hS hx hShare
      (mem_erase.mpr ⟨hvne,hvL⟩) hvR).2.2.2
    by_cases he : nb G s.right v = Q
    · rw [ht,if_pos he,if_pos he,he]
    · rw [ht,if_neg he,if_neg he]
  have hGroup : t.group Q' = insert y ((s.group Q).erase x) := by
    ext v
    simp only [mem_group_bk,hRel,mem_insert,mem_erase]
    by_cases hvy : v = y
    · subst v
      simp [hyNew]
    · simp only [hvy,false_or]
      constructor
      · rintro ⟨⟨hn,hr⟩,hvQ'⟩
        refine ⟨hn,hr,?_⟩
        have hV := hContacts (mem_erase.mpr ⟨hn,hr⟩)
        by_contra hne
        rw [if_neg hne,hvQ'] at hV
        exact hxNot (mem_nb.mp (hV ▸ hxQ)).1
      · rintro ⟨hn,hr,hvQ⟩
        exact ⟨⟨hn,hr⟩,(hContacts (mem_erase.mpr ⟨hn,hr⟩)).trans (if_pos hvQ)⟩
  refine ⟨hGroup,?_,?_⟩
  · intro R hR hn
    have hRne : Q' ≠ R := fun h => hxNot (hR (h ▸ hxQ))
    ext v
    simp only [mem_group_bk,hRel,mem_insert,mem_erase]
    constructor
    · rintro ⟨rfl | ⟨hvne,hvR⟩,hvc⟩
      · exact (hRne (hyNew.symm.trans hvc)).elim
      · have hv := hContacts (mem_erase.mpr ⟨hvne,hvR⟩)
        by_cases he : nb G s.right v = Q
        · rw [if_pos he,hvc] at hv
          exact (hRne hv.symm).elim
        · exact ⟨hvR,(if_neg he).symm.trans (hv.symm.trans hvc)⟩
    · rintro ⟨hvR,hvc⟩
      have hvne : v ≠ x := fun h => hn (h ▸ hvc).symm
      have hne : nb G s.right v ≠ Q := fun h => hn (hvc.symm.trans h)
      exact ⟨Or.inr ⟨hvne,hvR⟩,(hContacts (mem_erase.mpr ⟨hvne,hvR⟩)).trans ((if_neg hne).trans hvc)⟩
  · unfold State.groupCarrier
    rw [hGroup]
    have hx : x ∈ s.group Q := mem_group_bk.mpr
      ⟨mem_releasables_bk.mpr ⟨hd.occupied,hd.releasable⟩,rfl⟩
    change insert y ((s.group Q).erase x) ∪ insert x (Q.erase y) = s.group Q ∪ Q
    rw [insert_union,union_insert,insert_comm,← union_insert,insert_erase hyQ,← insert_union,insert_erase hx]



section MoveReach

variable {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    (H : Bool → Finset V) (root base : State G)


lemma mem_usableGroups {s : State G} {U : Finset V} :
    U ∈ I.usableGroups H root base s ↔ ∃ a t x y, I.MoveReach H root base s a ∧
      I.DirectedMove H root base a t x y ∧ U = a.groupCarrier (nb G a.right x) := by
  classical
  exact mem_filter.trans (by simp only [mem_univ,true_and])

lemma usableGroups_subset {s t : State G} (h : I.MoveReach H root base s t) :
    I.usableGroups H root base t ⊆ I.usableGroups H root base s := by
  classical
  intro U hU
  obtain ⟨a,b,x,y,hReach,hMove,hId⟩ := (mem_filter.mp hU).2
  exact mem_filter.mpr ⟨mem_univ _,a,b,x,y,h.trans hReach,hMove,hId⟩


end MoveReach

end BK

namespace BK

variable [HasOreCatalog]
open Finset
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
  {J : SimpleGraph V} [DecidableRel J.Adj]

/-- Hall's theorem with a separate copy for each unit of vertex demand. -/
lemma l81_quota_assignment {E : Type} [DecidableEq E] (B : Finset V)
    (L : V → Finset E) (w : V → ℕ) (e0 : E)
    (hQuota : ∀ A ⊆ B, ∑ v ∈ A, w v ≤ (A.biUnion L).card) :
    ∃ f : (Σ v : V, Fin (w v)) → E,
      (∀ v ∈ B, ∀ i : Fin (w v), f ⟨v,i⟩ ∈ L v) ∧
      ∀ a b : (Σ v : V, Fin (w v)), a.1 ∈ B → b.1 ∈ B → f a = f b → a = b := by
  classical
  let C : Finset (Σ v : V, Fin (w v)) := B.sigma fun _ => univ
  let M : (Σ v : V, Fin (w v)) → Finset E := fun a => L a.1
  have hHall (X : Finset (Σ v : V, Fin (w v))) (hX : X ⊆ C) :
      X.card ≤ (X.biUnion M).card := by
    let A := X.image Sigma.fst
    have hA : A ⊆ B := by
      intro v hv
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
      exact (mem_sigma.mp (hX ha)).1
    have hSub : X ⊆ A.sigma (fun _ => univ) :=
      fun a ha => mem_sigma.mpr ⟨mem_image_of_mem _ ha,mem_univ _⟩
    have hCard := card_le_card hSub
    rw [card_sigma] at hCard
    simp only [card_univ,Fintype.card_fin] at hCard
    have hEq : X.biUnion M = A.biUnion L := by
      ext e
      simp only [mem_biUnion,mem_image,A,M]
      exact ⟨fun ⟨a,ha,he⟩ => ⟨a.1,⟨a,ha,rfl⟩,he⟩,
        fun ⟨v,⟨a,ha,hav⟩,he⟩ => ⟨a,ha,hav.symm ▸ he⟩⟩
    exact hCard.trans (hEq.symm ▸ hQuota A hA)
  obtain ⟨f,hf,hi⟩ := hall C M e0 hHall
  exact ⟨f,fun v hv i => hf ⟨v,i⟩ (mem_sigma.mpr ⟨hv,mem_univ _⟩),
    fun a b ha hb h => hi a (mem_sigma.mpr ⟨ha,mem_univ _⟩) b
      (mem_sigma.mpr ⟨hb,mem_univ _⟩) h⟩


lemma l81_minimal_violation_assignment {S I : Finset V} (hCrit : Critical4 J S)
    (hBad : ∃ B ⊆ S, B.Nonempty ∧
      (∑ v ∈ B, ((nb J S v).card - 3)) ≤ (cutEdges J B (I ∩ B)).card) :
    ∃ B ⊆ S, B.Nonempty ∧
      ∃ f : (Σ v : V, Fin ((nb J S v).card - 3)) → Sym2 V,
        (∀ v ∈ B, ∀ i : Fin ((nb J S v).card - 3),
          f ⟨v,i⟩ ∈ cutEdges J B (I ∩ B) ∧ v ∈ f ⟨v,i⟩) ∧
        ∀ a b : (Σ v : V, Fin ((nb J S v).card - 3)),
          a.1 ∈ B → b.1 ∈ B → f a = f b → a = b := by
  classical
  let w := fun v => (nb J S v).card - 3
  let bad : Set (Finset V) := {B | B ⊆ S ∧ B.Nonempty ∧
    (∑ v ∈ B, w v) ≤ (cutEdges J B (I ∩ B)).card}
  obtain ⟨B,⟨hBS,hB,hBadB⟩,hMin⟩ := Set.exists_min_image bad Finset.card (Set.toFinite _) hBad
  obtain ⟨v0,hv0⟩ := hB
  let E := cutEdges J B (I ∩ B)
  let L := fun v : V => E.filter (fun e => v ∈ e)
  have hQuota (A : Finset V) (hA : A ⊆ B) : (∑ v ∈ A, w v) ≤ (A.biUnion L).card := by
    by_cases hEmpty : A = ∅
    · simp [hEmpty]
    have hComp : E \ (A.biUnion L) = cutEdges J (B \ A) (I ∩ (B \ A)) := by
      ext e
      induction e using Sym2.inductionOn with
      | _ a b =>
        have hRemoved : s(a,b) ∈ A.biUnion L ↔ s(a,b) ∈ E ∧ (a ∈ A ∨ b ∈ A) := by
          simp only [L,mem_biUnion,mem_filter,Sym2.mem_iff]
          constructor
          · rintro ⟨v,hv,he,rfl | rfl⟩
            · exact ⟨he,Or.inl hv⟩
            · exact ⟨he,Or.inr hv⟩
          · rintro ⟨he,ha | hb⟩
            · exact ⟨a,ha,he,Or.inl rfl⟩
            · exact ⟨b,hb,he,Or.inr rfl⟩
        rw [mem_sdiff,hRemoved]
        constructor
        · rintro ⟨he,hn⟩
          obtain ⟨hAdj,hab,hCross⟩ := mem_cutEdges.mp he
          have ha' : a ∈ B \ A := mem_sdiff.mpr
            ⟨hab.1,fun ha => hn ⟨he,Or.inl ha⟩⟩
          have hb' : b ∈ B \ A := mem_sdiff.mpr
            ⟨hab.2,fun hb => hn ⟨he,Or.inr hb⟩⟩
          refine mem_cutEdges.mpr ⟨hAdj,⟨ha',hb'⟩,?_⟩
          rcases hCross with ⟨ha,hb⟩ | ⟨hb,ha⟩
          · exact Or.inl ⟨mem_inter.mpr ⟨(mem_inter.mp ha).1,ha'⟩,
              fun h => hb (mem_inter.mpr ⟨(mem_inter.mp h).1,hab.2⟩)⟩
          · exact Or.inr ⟨mem_inter.mpr ⟨(mem_inter.mp hb).1,hb'⟩,
              fun h => ha (mem_inter.mpr ⟨(mem_inter.mp h).1,hab.1⟩)⟩
        · intro he
          obtain ⟨hAdj,hab,hCross⟩ := mem_cutEdges.mp he
          have ha := mem_sdiff.mp hab.1
          have hb := mem_sdiff.mp hab.2
          refine ⟨mem_cutEdges.mpr ⟨hAdj,⟨ha.1,hb.1⟩,?_⟩,
            fun h => h.2.elim ha.2 hb.2⟩
          rcases hCross with ⟨ha',hb'⟩ | ⟨hb',ha'⟩
          · exact Or.inl ⟨mem_inter.mpr ⟨(mem_inter.mp ha').1,ha.1⟩,
              fun h => hb' (mem_inter.mpr ⟨(mem_inter.mp h).1,hab.2⟩)⟩
          · exact Or.inr ⟨mem_inter.mpr ⟨(mem_inter.mp hb').1,hb.1⟩,
              fun h => ha' (mem_inter.mpr ⟨(mem_inter.mp h).1,hab.1⟩)⟩
    have hSub : A.biUnion L ⊆ E := fun e he => by
      obtain ⟨v,_,hv⟩ := mem_biUnion.mp he
      exact (mem_filter.mp hv).1
    have hCard := card_sdiff_add_card_eq_card hSub
    rw [hComp] at hCard
    have hSmall : (cutEdges J (B \ A) (I ∩ (B \ A))).card ≤ ∑ v ∈ B \ A, w v := by
      by_cases he : (B \ A : Finset V) = ∅
      · simp [he,cutEdges,inducedEdges]
      · by_contra hn
        have hMin' := hMin (B \ A) ⟨sdiff_subset.trans hBS,nonempty_iff_ne_empty.mpr he,by omega⟩
        have hStrict : B \ A ⊂ B := by
          refine ssubset_of_subset_of_ne sdiff_subset ?_
          intro he
          have hN := nonempty_iff_ne_empty.mpr hEmpty
          obtain ⟨v,hv⟩ := hN
          exact (mem_sdiff.mp (he.symm ▸ hA hv)).2 hv
        exact (not_lt_of_ge hMin') (card_lt_card hStrict)
    have hSum := sum_sdiff (f := w) hA
    change (∑ v ∈ B, w v) ≤ E.card at hBadB
    omega
  obtain ⟨f,hf,hi⟩ := l81_quota_assignment B L w s(v0,v0) hQuota
  exact ⟨B,hBS,⟨v0,hv0⟩,f,fun v hv i => mem_filter.mp (hf v hv i),hi⟩



private lemma l81_color_kernel (I : Finset V) (r : V → V → Prop)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ J.Adj u v)
    (hCross : ∀ u v, r u v → (u ∈ I ↔ v ∉ I))
    (hOne : ∀ u v, r u v → ¬ r v u) (A : Finset V) :
    ∃ K ⊆ A, (∀ u ∈ K, ∀ v ∈ K, ¬ J.Adj u v) ∧
      ∀ u ∈ A \ K, ∃ v ∈ K, J.Adj u v ∧ ¬ r u v := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases hPick : ∃ u ∈ A \ I, ∀ v ∈ A ∩ I, J.Adj u v → r u v
    · obtain ⟨u,hu,hr⟩ := hPick
      let D := insert u (nb J A u)
      have huA := (mem_sdiff.mp hu).1
      have huI := (mem_sdiff.mp hu).2
      have hlt : A \ D ⊂ A := ssubset_of_subset_of_ne sdiff_subset (fun he =>
        (mem_sdiff.mp (he.symm ▸ huA)).2 (mem_insert_self _ _))
      obtain ⟨K,hK,hInd,hAbs⟩ := ih _ hlt
      have huK : u ∉ K := fun h => (mem_sdiff.mp (hK h)).2 (mem_insert_self _ _)
      have hMiss (v : V) (hv : v ∈ K) : ¬ J.Adj u v := fun he =>
        (mem_sdiff.mp (hK hv)).2 (mem_insert_of_mem (mem_nb.mpr ⟨(mem_sdiff.mp (hK hv)).1,he⟩))
      refine ⟨insert u K,insert_subset huA (hK.trans sdiff_subset),?_,?_⟩
      · intro v hv z hz
        rcases (show v = u ∨ v ∈ K from mem_insert.mp hv) with he | hv'
        · subst v
          rcases (show z = u ∨ z ∈ K from mem_insert.mp hz) with he | hz'
          · subst z
            exact fun h => h.ne rfl
          · exact hMiss _ hz'
        · rcases (show z = u ∨ z ∈ K from mem_insert.mp hz) with he | hz'
          · subst z
            exact fun h => hMiss _ hv' h.symm
          · exact hInd _ hv' _ hz'
      · intro v hv
        obtain ⟨hvA,hvK⟩ := mem_sdiff.mp hv
        by_cases hD : v ∈ D
        · have hAdj := (mem_nb.mp ((mem_insert.mp hD).resolve_left
            (fun he => hvK (by simp [he])))).2
          have hn : ¬ r v u := by
            intro h
            have hvI := (hCross v u h).mpr huI
            exact hOne u v (hr v (mem_inter.mpr ⟨hvA,hvI⟩) hAdj) h
          exact ⟨u,mem_insert_self _ _,hAdj.symm,hn⟩
        · obtain ⟨v',hv',h'⟩ := hAbs v
            (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvA,hD⟩,fun h => hvK (mem_insert_of_mem h)⟩)
          exact ⟨v',mem_insert_of_mem hv',h'⟩
    · refine ⟨A ∩ I,inter_subset_left,fun u hu v hv => hI _ (mem_inter.mp hu).2 _ (mem_inter.mp hv).2,?_⟩
      intro u hu
      have huA := (mem_sdiff.mp hu).1
      have huI : u ∉ I := fun h => (mem_sdiff.mp hu).2 (mem_inter.mpr ⟨huA,h⟩)
      push Not at hPick
      exact hPick u (mem_sdiff.mpr ⟨huA,huI⟩)


lemma l81_assignment_obstruction {S B I : Finset V} (hCrit : Critical4 J S)
    (hBS : B ⊆ S) (hB : B.Nonempty)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ J.Adj u v)
    (r : V → V → Prop) [DecidableRel r]
    (hCross : ∀ u v, r u v → (u ∈ I ↔ v ∉ I))
    (hOne : ∀ u v, r u v → ¬ r v u)
    (hBnd : ∀ u v, r u v → v ∈ B)
    (hFew : ∀ u ∈ B, ((nb J S u).filter (fun v => ¬ r u v)).card ≤ 3) : False := by
  classical
  obtain ⟨c0,hc0⟩ := hCrit.vertexMinimal (S \ B) sdiff_subset (by
    obtain ⟨v,hv⟩ := hB
    intro he
    exact (mem_sdiff.mp (he.symm ▸ hBS hv)).2 hv)
  have color (P : Finset (Fin 4)) :
      ∃ W ⊆ S, S \ B ⊆ W ∧ ∃ c : V → Fin 4, PC J W c ∧
        (∀ v ∈ W ∩ B, c v ∈ P) ∧
        ∀ u ∈ S \ W, ∀ a ∈ P, ∃ v ∈ W, J.Adj u v ∧ ¬ r u v ∧ c v = a := by
    induction P using Finset.induction_on with
    | empty =>
      exact ⟨S \ B,sdiff_subset,Subset.rfl,c0,hc0,by simp,by simp⟩
    | @insert a P ha ih =>
      obtain ⟨W,hWS,hRW,c,hc,hPal,hSeen⟩ := ih
      let A := (S \ W).filter (fun u => ∀ v ∈ W, J.Adj u v → c v ≠ a)
      obtain ⟨K,hKA,hInd,hAbs⟩ := l81_color_kernel I r hI hCross hOne A
      let U := W ∪ K
      let d := fun v : V => if v ∈ W then c v else a
      have hKU : K ⊆ S \ W := hKA.trans (filter_subset _ _)
      have hDisj : Disjoint W K := disjoint_left.mpr (fun v hv hvK => (mem_sdiff.mp (hKU hvK)).2 hv)
      have hdW (v : V) (hv : v ∈ W) : d v = c v := by simp [d,hv]
      have hdK (v : V) (hv : v ∈ K) : d v = a := by simp [d,(mem_sdiff.mp (hKU hv)).2]
      have hPC : PC J U d := by
        intro u hu v hv h
        rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
        · rw [hdW u hu,hdW v hv]; exact hc u hu v hv h
        · rw [hdW u hu,hdK v hv]; exact (mem_filter.mp (hKA hv)).2 u hu h.symm
        · rw [hdK u hu,hdW v hv]; exact ((mem_filter.mp (hKA hu)).2 v hv h).symm
        · exact (hInd u hu v hv h).elim
      refine ⟨U,union_subset hWS (hKU.trans sdiff_subset),hRW.trans subset_union_left,d,hPC,?_,?_⟩
      · intro v hv
        obtain ⟨hvU,hvB⟩ := mem_inter.mp hv
        rcases mem_union.mp hvU with hv | hv
        · rw [hdW v hv]
          exact mem_insert_of_mem (hPal v (mem_inter.mpr ⟨hv,hvB⟩))
        · rw [hdK v hv]
          exact mem_insert_self _ _
      · intro u hu b hb
        have huW : u ∈ S \ W := mem_sdiff.mpr ⟨(mem_sdiff.mp hu).1,fun h =>
          (mem_sdiff.mp hu).2 (mem_union_left _ h)⟩
        rcases mem_insert.mp hb with rfl | hb
        · by_cases huA : u ∈ A
          · obtain ⟨v,hv,hAdj,hn⟩ := hAbs u
              (mem_sdiff.mpr ⟨huA,fun h => (mem_sdiff.mp hu).2 (mem_union_right _ h)⟩)
            exact ⟨v,mem_union_right _ hv,hAdj,hn,hdK v hv⟩
          · have hn : ¬ ∀ v ∈ W, J.Adj u v → c v ≠ b :=
              fun h => huA (mem_filter.mpr ⟨huW,h⟩)
            push Not at hn
            obtain ⟨v,hv,hAdj,he⟩ := hn
            have hvB : v ∉ B := fun h => ha (he ▸ hPal v (mem_inter.mpr ⟨hv,h⟩))
            exact ⟨v,mem_union_left _ hv,hAdj,fun h => hvB (hBnd _ _ h),(hdW v hv).trans he⟩
        · obtain ⟨v,hv,hAdj,hn,he⟩ := hSeen u huW b hb
          exact ⟨v,mem_union_left _ hv,hAdj,hn,(hdW v hv).trans he⟩
  obtain ⟨W,hWS,hRW,c,hPC,_,hSeen⟩ := color univ
  have hS : S ⊆ W := by
    intro u hu
    by_contra hn
    have huB : u ∈ B := by
      by_contra h
      exact hn (hRW (mem_sdiff.mpr ⟨hu,h⟩))
    have hCov : univ ⊆ ((nb J S u).filter (fun v => ¬ r u v)).image c := by
      intro a ha
      obtain ⟨v,hv,hAdj,hnr,he⟩ := hSeen u (mem_sdiff.mpr ⟨hu,hn⟩) a ha
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_nb.mpr ⟨hWS hv,hAdj⟩,hnr⟩,he⟩
    have hCard := (card_le_card hCov).trans card_image_le
    rw [card_univ,Fintype.card_fin] at hCard
    have := hFew u huB
    omega
  exact hCrit.noColor c (fun u hu v hv h => hPC u (hS hu) v (hS hv) h)



theorem l81 {S I B : Finset V} (hCrit : Critical4 J S)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ J.Adj u v) (hBS : B ⊆ S) (hB : B.Nonempty) :
    (cutEdges J B (I ∩ B)).card < ∑ v ∈ B, ((nb J S v).card - 3) := by
  classical
  by_contra h
  obtain ⟨A,hAS,hA,f,hf,hi⟩ := l81_minimal_violation_assignment (I := I) hCrit
    ⟨B,hBS,hB,by omega⟩
  let w := fun v => (nb J S v).card - 3
  let r := fun u v => u ∈ A ∧ ∃ i : Fin (w u), f ⟨u,i⟩ = s(u,v)
  have hData {u v : V} (hr : r u v) :
      J.Adj u v ∧ v ∈ A ∧ (u ∈ I ↔ v ∉ I) := by
    obtain ⟨hu,i,he⟩ := hr
    have hE := mem_cutEdges.mp (he ▸ (hf u hu i).1)
    simp only [mem_inter] at hE
    exact ⟨hE.1,hE.2.1.2,by tauto⟩
  have hOne : ∀ u v, r u v → ¬ r v u := by
    intro u v huv hvu
    have hn := (hData huv).1.ne
    obtain ⟨hu,i,he⟩ := huv
    obtain ⟨hv,j,hj⟩ := hvu
    have hEq := hi ⟨u,i⟩ ⟨v,j⟩ hu hv (he.trans (Sym2.eq_swap.trans hj.symm))
    exact hn (congrArg Sigma.fst hEq)
  have hFew (u : V) (hu : u ∈ A) : ((nb J S u).filter (fun v => ¬ r u v)).card ≤ 3 := by
    let N := nb J S u
    let P := N.filter (r u)
    have hEach (i : Fin (w u)) : ∃ v, f ⟨u,i⟩ = s(u,v) := Sym2.mem_iff_exists.mp (hf u hu i).2
    choose g hg using hEach
    have hInj : Function.Injective g := by
      intro i j he
      have hEq := hi ⟨u,i⟩ ⟨u,j⟩ hu hu ((hg i).trans (he ▸ (hg j).symm))
      exact eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
    have hSub : (univ.image g) ⊆ P := by
      intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      have hr : r u (g i) := ⟨hu,i,hg i⟩
      obtain ⟨hAdj,hvA,_⟩ := hData hr
      exact mem_filter.mpr ⟨mem_nb.mpr ⟨hAS hvA,hAdj⟩,hr⟩
    have hCount := card_le_card hSub
    rw [card_image_of_injective _ hInj,card_univ,Fintype.card_fin] at hCount
    have hSplit := card_filter_add_card_filter_not (s := N) (p := r u)
    change w u ≤ P.card at hCount
    change P.card + (N.filter (fun v => ¬ r u v)).card = N.card at hSplit
    change (N.filter (fun v => ¬ r u v)).card ≤ 3
    change N.card - 3 ≤ P.card at hCount
    omega
  exact l81_assignment_obstruction hCrit hAS hA hI r
    (fun _ _ h => (hData h).2.2) hOne (fun _ _ h => (hData h).2.1) hFew



lemma l82_count_bounds (H b n d q t ell : Nat) (hasThree : Prop)
    (hH : 3 ≤ H) (hd : d ≤ 2 * b) (ht : t ≤ 1)
    (hLow : ell = 2 * H + 3 * b - d + q)
    (hGap : ell ≤ H + 2 * b + n + 2)
    (hIndependent : 5 * n + 4 * b + 3 * t < 2 * (n + b + t) + (ell - d))
    (hCountDouble : d ≤ ell) (hEven : Even (H + 2 * b + n))
    (hSizeWith : hasThree → H ≠ 4)
    (hSizeWithout : ¬ hasThree → 4 ≤ H ∧ H ≠ 5)
    (hChoice : hasThree → b ≤ 2 → t = 1) :
    H + (2 * b - d) + q ≤ n + b + 2 ∧ n + b + 2 + q + t ≤ 5 ∧
      q = 0 ∧ 2 * b - d ≤ 1 ∧ b ≤ H - 1 ∧
      ((H = 3 ∧ t = 1 ∧ b ≤ 1) ∨ H = 4) := by
  have hLower : 3 * n + 2 * b + t + d + 1 ≤ ell := by omega
  have hLeft : H + (2 * b - d) + q ≤ n + b + 2 := by omega
  have hRight : n + b + 2 + q + t ≤ 5 := by omega
  refine ⟨hLeft,hRight,?_⟩
  by_cases h : hasThree
  · have h4 := hSizeWith h
    have hCases : H = 3 ∨ H = 5 := by omega
    obtain ⟨k,hk⟩ := hEven
    have hOdd : 1 ≤ n := by omega
    have ht1 := hChoice h (by omega)
    exact ⟨by omega,by omega,by omega,Or.inl ⟨by omega,ht1,by omega⟩⟩
  · obtain ⟨h4,h5⟩ := hSizeWithout h
    exact ⟨by omega,by omega,by omega,Or.inr (by omega)⟩



lemma l82_find_untouched_high {W : Type} [DecidableEq W]
    {A : Finset V} {D : Finset W} {C : V → Finset V} {T : W → Finset V}
    (hCard : D.card < A.card)
    (hOnly : ∀ d ∈ D, ∀ a ∈ A, ∀ b ∈ A,
      (C a ∩ T d).Nonempty → (C b ∩ T d).Nonempty → a = b) :
    ∃ a ∈ A, ∀ d ∈ D, Disjoint (C a) (T d) := by
  classical
  by_contra h
  push Not at h
  have hMeet (a : V) (ha : a ∈ A) : ∃ d ∈ D, (C a ∩ T d).Nonempty := by
    obtain ⟨d,hd,hnd⟩ := h a ha
    exact ⟨d,hd,not_disjoint_iff_nonempty_inter.mp hnd⟩
  choose f hf hfd using hMeet
  let g : ↥A → ↥D := fun a => ⟨f a.val a.property,hf _ a.property⟩
  have hInj : Function.Injective g := by
    intro a b he
    have h : f a.val a.property = f b.val b.property := congrArg Subtype.val he
    exact Subtype.ext (hOnly _ (hf _ a.property) _ a.property _ b.property
      (hfd _ a.property) (h.symm ▸ hfd _ b.property))
  have hLe := Fintype.card_le_of_injective g hInj
  rw [Fintype.card_coe,Fintype.card_coe] at hLe
  exact (not_lt_of_ge hLe) hCard


lemma l82_triangle_neighbor_saturation {S T : Finset V} {u a b : V}
    (hT : T ⊆ S) (hTri : Clq J T) (h3 : T.card = 3) (hu : u ∈ T)
    (hLo : (nb J S u).card = 4)
    (ha : a ∈ S \ T) (hb : b ∈ S \ T) (hab : a ≠ b)
    (hua : J.Adj u a) (hub : J.Adj u b) :
    nb J S u = {a,b} ∪ T.erase u := by
  have he : Disjoint ({a,b} : Finset V) (T.erase u) := by
    apply disjoint_left.mpr
    intro v hv hvT
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact (mem_sdiff.mp ha).2 (mem_of_mem_erase hvT)
    · exact (mem_sdiff.mp hb).2 (mem_of_mem_erase hvT)
  symm
  apply eq_of_subset_of_card_le
  · intro v hv
    rcases mem_union.mp hv with hv | hv
    · simp only [mem_insert,mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact mem_nb.mpr ⟨(mem_sdiff.mp ha).1,hua⟩
      · exact mem_nb.mpr ⟨(mem_sdiff.mp hb).1,hub⟩
    · exact mem_nb.mpr ⟨hT (mem_of_mem_erase hv),hTri _ hu _ (mem_of_mem_erase hv) (mem_erase.mp hv).1.symm⟩
  · rw [hLo,card_union_of_disjoint he,card_pair hab,card_erase_of_mem hu,h3]



lemma l82_triangle_lists (T : Finset V) (L : V → Finset (Fin 4))
    (h3 : T.card = 3) (h2 : ∀ v ∈ T, 2 ≤ (L v).card)
    (hAll : 3 ≤ (T.biUnion L).card) :
    ∃ c : V → Fin 4, (∀ v ∈ T, c v ∈ L v) ∧
      ∀ u ∈ T, ∀ v ∈ T, c u = c v → u = v := by
  apply hall T L 0
  intro A hA
  by_cases hEq : A = T
  · rw [hEq,h3]
    exact hAll
  have hSize := card_lt_card (ssubset_of_subset_of_ne hA hEq)
  rw [h3] at hSize
  by_cases hEmpty : A = ∅
  · simp [hEmpty]
  obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr hEmpty
  exact (show A.card ≤ 2 by omega).trans
    ((h2 v (hA hv)).trans (card_le_card (subset_biUnion_of_mem L hv)))


lemma l82_matching_lists (U : Finset V) (L : V → Finset (Fin 4))
    (hMatching : ∀ v ∈ U, (nb J U v).card ≤ 1)
    (hNe : ∀ v ∈ U, (L v).Nonempty)
    (hPair : ∀ u ∈ U, ∀ v ∈ U, J.Adj u v → 2 ≤ (L u ∪ L v).card) :
    ∃ c : V → Fin 4, PC J U c ∧ ∀ v ∈ U, c v ∈ L v := by
  classical
  let P (v : V) := insert v (nb J U v)
  have hP (v : V) (hv : v ∈ U) : P v ⊆ U := insert_subset hv (nb_sub _ _)
  have hSize (v : V) (hv : v ∈ U) : (P v).card ≤ 2 := by
    have h := card_insert_le v (nb J U v)
    have := hMatching v hv
    change (P v).card ≤ (nb J U v).card + 1 at h
    omega
  have hAdjacent {u v : V} (hu : u ∈ U) (hv : v ∈ U) (hadj : J.Adj u v) :
      P u = {u,v} := by
    have hn : nb J U u = {v} := by
      symm
      apply eq_of_subset_of_card_le
      · exact singleton_subset_iff.mpr (mem_nb.mpr ⟨hv,hadj⟩)
      · simpa using hMatching u hu
    change insert u (nb J U u) = _
    rw [hn]
  have hHall (A : Finset V) (hA : ∃ v ∈ U, A = P v) :
      ∃ c : V → Fin 4, (∀ v ∈ A, c v ∈ L v) ∧ ∀ u ∈ A, ∀ v ∈ A, c u = c v → u = v := by
    obtain ⟨v,hv,rfl⟩ := hA
    apply hall (P v) L 0
    intro B hB
    have hCard := (card_le_card hB).trans (hSize v hv)
    by_cases h2 : B.card = 2
    · have he : B = P v := eq_of_subset_of_card_le hB (h2 ▸ hSize v hv)
      have hn : (nb J U v).Nonempty := by
        by_contra h
        have h0 := not_nonempty_iff_eq_empty.mp h
        have he' : B.card = 1 := by rw [he]; simp [P,h0]
        omega
      obtain ⟨u,hu⟩ := hn
      obtain ⟨huU,hvu⟩ := mem_nb.mp hu
      rw [he,hAdjacent hv huU hvu]
      simpa [hvu.ne] using hPair v hv u huU hvu
    · by_cases h0 : B = ∅
      · simp [h0]
      obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr h0
      exact (show B.card ≤ 1 by omega).trans ((Nat.succ_le_iff.mpr (card_pos.mpr (hNe u (hP v hv (hB hu))))).trans
        (card_le_card (subset_biUnion_of_mem L hu)))
  let d (A : Finset V) : V → Fin 4 := if hA : ∃ v ∈ U, A = P v then Classical.choose (hHall A hA) else fun _ => 0
  have hd (A : Finset V) (hA : ∃ v ∈ U, A = P v) :
      (∀ v ∈ A, d A v ∈ L v) ∧ ∀ u ∈ A, ∀ v ∈ A, d A u = d A v → u = v := by
    rw [show d A = Classical.choose (hHall A hA) by simp [d,hA]]
    exact Classical.choose_spec (hHall A hA)
  refine ⟨fun v => d (P v) v,?_,fun v hv => (hd (P v) ⟨v,hv,rfl⟩).1 v (mem_insert_self _ _)⟩
  intro u hu v hv hadj hEq
  have he := (hAdjacent hu hv hadj).trans ((hAdjacent hv hu hadj.symm).trans (pair_comm v u)).symm
  have hvP : v ∈ P u := mem_insert_of_mem (mem_nb.mpr ⟨hv,hadj⟩)
  change d (P u) u = d (P v) v at hEq
  rw [← he] at hEq
  exact hadj.ne ((hd (P u) ⟨u,hu,rfl⟩).2 u (mem_insert_self _ _) v hvP hEq)



lemma l82_intersecting_triangles {S T T' : Finset V} {u a b : V}
    (hT : T ⊆ S) (hT' : T' ⊆ S) (hCl : Clq J T) (hCl' : Clq J T')
    (h3 : T.card = 3) (h3' : T'.card = 3) (hu : u ∈ T) (hu' : u ∈ T')
    (hLo : (nb J S u).card = 4) (ha : a ∈ S \ T) (hb : b ∈ S \ T)
    (ha' : a ∉ T') (hb' : b ∉ T') (hab : a ≠ b)
    (hua : J.Adj u a) (hub : J.Adj u b) : T' = T := by
  apply eq_of_subset_of_card_le _ (by rw [h3,h3'])
  intro v hv
  by_cases he : v = u
  · exact he.symm ▸ hu
  have hN := l82_triangle_neighbor_saturation hT hCl h3 hu hLo ha hb hab hua hub
  have hvN : v ∈ nb J S u := mem_nb.mpr ⟨hT' hv,hCl' u hu' v hv (Ne.symm he)⟩
  rw [hN] at hvN
  rcases mem_union.mp hvN with hp | hp
  · simp only [mem_insert,mem_singleton] at hp
    exact (hp.elim (fun h => ha' (h ▸ hv)) (fun h => hb' (h ▸ hv))).elim
  · exact mem_of_mem_erase hp

private lemma l82_cross_count {A B : Finset V} (hd : Disjoint A B) :
    (cutEdges J (A ∪ B) A).card = contacts J A B := by
  let E (a : V) := (nb J B a).image (Sym2.mk a)
  have hE : cutEdges J (A ∪ B) A = A.biUnion E := by
    ext e
    induction e using Sym2.inductionOn with
    | _ a b =>
      constructor
      · intro h
        obtain ⟨hab, ⟨ha, hb⟩, hside⟩ := mem_cutEdges.mp h
        rcases hside with ⟨haA, hbA⟩ | ⟨hbA, haA⟩
        · exact mem_biUnion.mpr ⟨a, haA, mem_image.mpr
            ⟨b, mem_nb.mpr ⟨(mem_union.mp hb).resolve_left hbA, hab⟩, rfl⟩⟩
        · exact mem_biUnion.mpr ⟨b, hbA, mem_image.mpr
            ⟨a, mem_nb.mpr ⟨(mem_union.mp ha).resolve_left haA, hab.symm⟩, Sym2.eq_swap⟩⟩
      · intro h
        obtain ⟨x, hx, hxE⟩ := mem_biUnion.mp h
        obtain ⟨y, hy, he⟩ := mem_image.mp hxE
        change s(x, y) = s(a, b) at he
        rw [← he]
        obtain ⟨hyB, hxy⟩ := mem_nb.mp hy
        exact mem_cutEdges.mpr ⟨hxy, ⟨mem_union_left _ hx, mem_union_right _ hyB⟩,
          Or.inl ⟨hx, fun h => Finset.disjoint_left.mp hd h hyB⟩⟩
  rw [hE, card_biUnion]
  · unfold contacts
    apply sum_congr rfl
    intro a _
    apply card_image_of_injective
    intro x y he
    rcases (Sym2.mk_eq_mk_iff (p := (a, x)) (q := (a, y))).mp he with h | h
    · exact congrArg Prod.snd h
    · exact (congrArg Prod.snd h).trans (congrArg Prod.fst h)
  · intro a ha b hb hne
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨x, hx, rfl⟩ := mem_image.mp he
    obtain ⟨y, hy, hyb⟩ := mem_image.mp hf
    rcases (Sym2.mk_eq_mk_iff (p := (b, y)) (q := (a, x))).mp hyb with h | h
    · exact hne (congrArg Prod.fst h).symm
    · have he : b = x := congrArg Prod.fst h
      exact Finset.disjoint_left.mp hd hb (he.symm ▸ nb_sub _ _ hx)


lemma l82_independent_contacts {S I Low Doubled : Finset V}
    (hCrit : Critical4 J S) (hI : I ⊆ S) (hInon : I.Nonempty)
    (hL : Low ⊆ S) (hD : Doubled ⊆ Low) (hDisj : Disjoint I Low)
    (hInd : ∀ u ∈ I, ∀ v ∈ I, ¬ J.Adj u v)
    (hHigh : ∀ v ∈ I, (nb J S v).card = 5)
    (hLow : ∀ v ∈ Low, (nb J S v).card = 4)
    (hAvoid : ∀ u ∈ I, ∀ v ∈ Doubled, ¬ J.Adj u v) :
    contacts J I Low < 2 * I.card + (Low.card - Doubled.card) := by
  classical
  let L := Low.filter (fun v => ∃ u ∈ I, J.Adj u v)
  have hLL : L ⊆ Low := filter_subset _ _
  have hDisj' : Disjoint I L := hDisj.mono_right hLL
  have hIL : I ∩ (I ∪ L) = I := inter_eq_left.mpr subset_union_left
  have hB : (I ∪ L).Nonempty := hInon.mono subset_union_left
  have h := l81 hCrit hInd (union_subset hI (hLL.trans hL)) hB
  rw [hIL,l82_cross_count hDisj',sum_union hDisj'] at h
  have hEq : contacts J I L = contacts J I Low := by
    apply sum_congr rfl
    intro u hu
    congr 1
    ext v
    rw [mem_nb,mem_nb]
    exact ⟨fun ⟨hv,hadj⟩ => ⟨hLL hv,hadj⟩,fun ⟨hv,hadj⟩ =>
      ⟨mem_filter.mpr ⟨hv,u,hu,hadj⟩,hadj⟩⟩
  have hI' : (∑ v ∈ I, ((nb J S v).card - 3)) = 2 * I.card := by
    calc
      _ = ∑ _ ∈ I, (2 : ℕ) := sum_congr rfl (fun u hu => by rw [hHigh u hu])
      _ = _ := by simp [Nat.mul_comm]
  have hL' : (∑ v ∈ L, ((nb J S v).card - 3)) = L.card := by
    calc
      _ = ∑ _ ∈ L, (1 : ℕ) := sum_congr rfl (fun u hu => by rw [hLow u (hLL hu)])
      _ = _ := by simp
  have hSub : L ⊆ Low \ Doubled := by
    intro v hv
    obtain ⟨hvL,u,hu,hadj⟩ := mem_filter.mp hv
    exact mem_sdiff.mpr ⟨hvL,fun h => hAvoid u hu v h hadj⟩
  have hCard := card_le_card hSub
  rw [card_sdiff_of_subset hD] at hCard
  rw [hEq,hI',hL'] at h
  omega



lemma l82_complete_triangles {S R : Finset V} (P : Finset (Finset V))
    (hCover : R ∪ P.biUnion id = S) (hRS : Disjoint R (P.biUnion id))
    (hApart : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B ∧ Anticomplete J A B)
    (hThree : ∀ A ∈ P, A.card = 3) {c : V → Fin 4} (hc : PC J R c)
    (L : V → Finset (Fin 4))
    (hValid : ∀ v ∈ P.biUnion id, ∀ a ∈ L v, ∀ u ∈ R, J.Adj v u → a ≠ c u)
    (hSize : ∀ v ∈ P.biUnion id, 2 ≤ (L v).card)
    (hUnion : ∀ A ∈ P, 3 ≤ (A.biUnion L).card) :
    ∃ d : V → Fin 4, PC J S d ∧ ∀ v ∈ R, d v = c v := by
  classical
  have hPart (A : Finset V) (hA : A ∈ P) :=
    l82_triangle_lists A L (hThree A hA) (fun v hv => hSize v (mem_biUnion.mpr ⟨A,hA,hv⟩))
      (hUnion A hA)
  let col (A : Finset V) : V → Fin 4 := if hA : A ∈ P then Classical.choose (hPart A hA) else fun _ => 0
  have hCol (A : Finset V) (hA : A ∈ P) :
      (∀ v ∈ A, col A v ∈ L v) ∧ ∀ u ∈ A, ∀ v ∈ A, col A u = col A v → u = v := by
    simpa [col,hA] using Classical.choose_spec (hPart A hA)
  have hKey (v : V) (hv : v ∈ P.biUnion id) : ∃ A ∈ P, v ∈ A := mem_biUnion.mp hv
  let pick (v : V) : Finset V :=
    if hv : v ∈ P.biUnion id then Classical.choose (hKey v hv) else ∅
  have hPick (v : V) (hv : v ∈ P.biUnion id) : pick v ∈ P ∧ v ∈ pick v := by
    rw [show pick v = Classical.choose (hKey v hv) by unfold pick; rw [dif_pos hv]]
    exact Classical.choose_spec (hKey v hv)
  let d := fun v : V => if v ∈ R then c v else col (pick v) v
  have hR (v : V) (hv : v ∈ R) : d v = c v := by simp [d,hv]
  have hP (v : V) (hv : v ∈ P.biUnion id) : d v = col (pick v) v := by
    have hn : v ∉ R := fun h => disjoint_left.mp hRS h hv
    simp [d,hn]
  have hCross (u : V) (hu : u ∈ P.biUnion id) (v : V) (hv : v ∈ R) (hadj : J.Adj u v) :
      d u ≠ d v := by
    rw [hP u hu,hR v hv]
    exact hValid u hu _ ((hCol _ (hPick u hu).1).1 u (hPick u hu).2) v hv hadj
  refine ⟨d,?_,hR⟩
  intro u hu v hv hadj
  rw [← hCover] at hu hv
  rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
  · rw [hR u hu,hR v hv]
    exact hc u hu v hv hadj
  · exact (hCross v hv u hu hadj.symm).symm
  · exact hCross u hu v hv hadj
  · obtain ⟨huP,huK⟩ := hPick u hu
    obtain ⟨hvP,hvK⟩ := hPick v hv
    have he : pick u = pick v := by
      by_contra hn
      exact (hApart _ huP _ hvP hn).2 u huK v hvK hadj
    rw [hP u hu,hP v hv,← he]
    exact fun he' => hadj.ne ((hCol _ huP).2 u huK v (he.symm ▸ hvK) he')


/-- The high components, reserved pairs, and low choices in Lemma 8.2. -/
structure LowChoiceData (J : SimpleGraph V) [DecidableRel J.Adj] (S : Finset V) where
  components : Finset (Finset V)
  reserved : Finset (Finset V)
  designated : Finset V → V
  triangle : Finset V → Finset V
  choice : V → Finset V
  components_cover : components.biUnion id = S.filter (fun v => (nb J S v).card = 5)
  separate : ∀ A ∈ components, ∀ B ∈ components, A ≠ B → Disjoint A B ∧ Anticomplete J A B
  component_size : ∀ A ∈ components, A.Nonempty ∧ A.card ≤ 4
  component_clique : ∀ A ∈ components, Clq J A
  large : ∃ A ∈ components, 3 ≤ A.card
  reserved_subset : reserved ⊆ components
  reserved_pair : ∀ A ∈ reserved, A.card = 2
  designated_mem : ∀ A ∈ reserved, designated A ∈ A
  triangle_low : ∀ A ∈ reserved, triangle A ⊆ S.filter (fun v => (nb J S v).card = 4)
  triangle_card : ∀ A ∈ reserved, (triangle A).card = 3
  triangle_clique : ∀ A ∈ reserved, Clq J (triangle A)
  triangle_adj : ∀ A ∈ reserved, ∀ v ∈ triangle A, J.Adj (designated A) v
  choice_low : ∀ u ∈ ((components \ reserved).filter (fun A => 2 ≤ A.card)).biUnion id,
    choice u ⊆ S.filter (fun v => (nb J S v).card = 4)
  choice_card : ∀ u ∈ ((components \ reserved).filter (fun A => 2 ≤ A.card)).biUnion id,
    (choice u).card = 2
  choice_adj : ∀ u ∈ ((components \ reserved).filter (fun A => 2 ≤ A.card)).biUnion id,
    ∀ v ∈ choice u, J.Adj u v
  choice_disjoint :
    (↑(((components \ reserved).filter (fun A => 2 ≤ A.card)).biUnion id) : Set V).PairwiseDisjoint choice
  components_respect :
    let A := ((components \ reserved).filter (fun A => 2 ≤ A.card)).biUnion id
    let W := A.biUnion choice ∪ reserved.biUnion triangle
    ∀ a ∈ A, ∀ b ∈ A, ∀ u (hu : u ∈ W), ∀ v (hv : v ∈ W),
      u ∈ choice a → v ∈ choice b → (J.induce (W : Set V)).Reachable ⟨u,hu⟩ ⟨v,hv⟩ → a = b

namespace LowChoiceData

variable {S : Finset V} (C : LowChoiceData J S)

def active : Finset V :=
  ((C.components \ C.reserved).filter (fun A => 2 ≤ A.card)).biUnion id

def decorated : Finset V := C.active.biUnion C.choice ∪ C.reserved.biUnion C.triangle

lemma high_of_component {A : Finset V} (hA : A ∈ C.components) {v : V} (hv : v ∈ A) :
    v ∈ S ∧ (nb J S v).card = 5 :=
  mem_filter.mp (C.components_cover ▸ mem_biUnion.mpr ⟨A,hA,hv⟩)

lemma choice_count : (C.active.biUnion C.choice).card = 2 * C.active.card := by
  rw [card_biUnion]
  · calc
      _ = ∑ _ ∈ C.active, (2 : ℕ) := sum_congr rfl C.choice_card
      _ = _ := by simp [Nat.mul_comm]
  · exact C.choice_disjoint

lemma triangle_respects_choices {A : Finset V} (hA : A ∈ C.reserved)
    {a b : V} (ha : a ∈ C.active) (hb : b ∈ C.active)
    (haT : (C.choice a ∩ C.triangle A).Nonempty)
    (hbT : (C.choice b ∩ C.triangle A).Nonempty) : a = b := by
  obtain ⟨u,hu⟩ := haT
  obtain ⟨v,hv⟩ := hbT
  obtain ⟨huC,huT⟩ := mem_inter.mp hu
  obtain ⟨hvC,hvT⟩ := mem_inter.mp hv
  have huW : u ∈ C.decorated := mem_union_left _ (mem_biUnion.mpr ⟨a,ha,huC⟩)
  have hvW : v ∈ C.decorated := mem_union_left _ (mem_biUnion.mpr ⟨b,hb,hvC⟩)
  apply C.components_respect a ha b hb u huW v hvW huC hvC
  by_cases he : u = v
  · subst v
    exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable (C.triangle_clique A hA u huT v hvT he :
      (J.induce (C.decorated : Set V)).Adj ⟨u,huW⟩ ⟨v,hvW⟩)

lemma reserved_triangles_intersect {A B : Finset V} (hA : A ∈ C.reserved)
    (hB : B ∈ C.reserved) (hDiff : A ≠ B)
    (hMeet : (C.triangle A ∩ C.triangle B).Nonempty) : C.triangle A = C.triangle B := by
  obtain ⟨u,hu⟩ := hMeet
  obtain ⟨huA,huB⟩ := mem_inter.mp hu
  have hDA := C.high_of_component (C.reserved_subset hA) (C.designated_mem A hA)
  have hDB := C.high_of_component (C.reserved_subset hB) (C.designated_mem B hB)
  have hn X (hX : X ∈ C.reserved) {v : V} (hv : (nb J S v).card = 5) :
      v ∉ C.triangle X := by
    intro h
    have := (mem_filter.mp (C.triangle_low X hX h)).2
    omega
  apply l82_intersecting_triangles
    ((C.triangle_low B hB).trans (filter_subset _ _))
    ((C.triangle_low A hA).trans (filter_subset _ _))
    (C.triangle_clique B hB) (C.triangle_clique A hA)
    (C.triangle_card B hB) (C.triangle_card A hA) huB huA
    (mem_filter.mp (C.triangle_low B hB huB)).2
    (mem_sdiff.mpr ⟨hDA.1,hn B hB hDA.2⟩) (mem_sdiff.mpr ⟨hDB.1,hn B hB hDB.2⟩)
    (hn A hA hDA.2) (hn A hA hDB.2)
  · intro he
    exact disjoint_left.mp (C.separate A (C.reserved_subset hA) B (C.reserved_subset hB) hDiff).1
      (C.designated_mem A hA) (he.symm ▸ C.designated_mem B hB)
  · exact (C.triangle_adj A hA u huA).symm
  · exact (C.triangle_adj B hB u huB).symm


lemma active_disjoint_reserved {A : Finset V} (hA : A ∈ C.reserved) :
    Disjoint C.active A := by
  apply disjoint_left.mpr
  intro v hv hvA
  obtain ⟨B,hB,hvB⟩ := mem_biUnion.mp hv
  obtain ⟨hBC,hBN⟩ := mem_sdiff.mp (mem_filter.mp hB).1
  have hne : B ≠ A := fun he => hBN (he.symm ▸ hA)
  exact disjoint_left.mp (C.separate B hBC A (C.reserved_subset hA) hne).1 hvB hvA

lemma repeated_triangle_no_choice {A B : Finset V} (hA : A ∈ C.reserved)
    (hB : B ∈ C.reserved) (hDiff : A ≠ B) (hEq : C.triangle A = C.triangle B) :
    Disjoint (C.triangle A) (C.active.biUnion C.choice) := by
  apply disjoint_left.mpr
  intro u hu hChoice
  obtain ⟨x,hx,hxu⟩ := mem_biUnion.mp hChoice
  have hDA := C.high_of_component (C.reserved_subset hA) (C.designated_mem A hA)
  have hDB := C.high_of_component (C.reserved_subset hB) (C.designated_mem B hB)
  have hAB : C.designated A ≠ C.designated B := by
    intro he
    exact disjoint_left.mp (C.separate A (C.reserved_subset hA) B (C.reserved_subset hB) hDiff).1
      (C.designated_mem A hA) (he.symm ▸ C.designated_mem B hB)
  have hOut {v : V} (hv : v ∈ S ∧ (nb J S v).card = 5) : v ∈ S \ C.triangle A := by
    refine mem_sdiff.mpr ⟨hv.1,?_⟩
    intro h
    have h4 := (mem_filter.mp (C.triangle_low A hA h)).2
    omega
  have hSat := l82_triangle_neighbor_saturation
    ((C.triangle_low A hA).trans (filter_subset _ _)) (C.triangle_clique A hA)
    (C.triangle_card A hA) hu (mem_filter.mp (C.triangle_low A hA hu)).2 (hOut hDA) (hOut hDB) hAB
    (C.triangle_adj A hA u hu).symm (C.triangle_adj B hB u (hEq ▸ hu)).symm
  obtain ⟨X,hX,hxX⟩ := mem_biUnion.mp hx
  have hxHigh := C.high_of_component (mem_sdiff.mp (mem_filter.mp hX).1).1 hxX
  have hxN : x ∈ nb J S u := mem_nb.mpr ⟨hxHigh.1,(C.choice_adj x hx u hxu).symm⟩
  rw [hSat] at hxN
  rcases mem_union.mp hxN with hxN | hxN
  · simp only [mem_insert,mem_singleton] at hxN
    rcases hxN with he | he
    · exact disjoint_left.mp (C.active_disjoint_reserved hA) hx (he.symm ▸ C.designated_mem A hA)
    · exact disjoint_left.mp (C.active_disjoint_reserved hB) hx (he.symm ▸ C.designated_mem B hB)
  · exact (mem_sdiff.mp (hOut hxHigh)).2 (mem_of_mem_erase hxN)

lemma triangle_choice_overlap_le_two {A : Finset V} (hA : A ∈ C.reserved) :
    (C.triangle A ∩ C.active.biUnion C.choice).card ≤ 2 := by
  let D := C.triangle A ∩ C.active.biUnion C.choice
  change D.card ≤ 2
  by_cases hD : D.Nonempty
  · obtain ⟨u,hu⟩ := hD
    obtain ⟨x,hx,huX⟩ := mem_biUnion.mp (mem_inter.mp hu).2
    have hSub : D ⊆ C.choice x := by
      intro v hv
      obtain ⟨y,hy,hvY⟩ := mem_biUnion.mp (mem_inter.mp hv).2
      have he := C.triangle_respects_choices hA hx hy
        ⟨u,mem_inter.mpr ⟨huX,(mem_inter.mp hu).1⟩⟩
        ⟨v,mem_inter.mpr ⟨hvY,(mem_inter.mp hv).1⟩⟩
      exact he.symm ▸ hvY
    exact (card_le_card hSub).trans (C.choice_card x hx).le
  · rw [not_nonempty_iff_eq_empty.mp hD]
    simp


def triangleOwners (u : V) : Finset (Finset V) :=
  C.reserved.filter (fun A => u ∈ C.triangle A)

def chosen : Finset V := C.active.biUnion C.choice

def multiplicity (u : V) : ℕ := (C.triangleOwners u).card + if u ∈ C.chosen then 1 else 0

lemma triangleOwners_le_two (u : V) : (C.triangleOwners u).card ≤ 2 := by
  by_contra h
  obtain ⟨P,hP,h3⟩ := exists_subset_card_eq (show 3 ≤ (C.triangleOwners u).card by omega)
  obtain ⟨A,B,D,hAB,hAD,hBD,rfl⟩ := card_eq_three.mp h3
  obtain ⟨hA,huA⟩ := mem_filter.mp (hP (by simp : A ∈ ({A,B,D} : Finset _)))
  obtain ⟨hB,huB⟩ := mem_filter.mp (hP (by simp : B ∈ ({A,B,D} : Finset _)))
  obtain ⟨hD,huD⟩ := mem_filter.mp (hP (by simp : D ∈ ({A,B,D} : Finset _)))
  have hHigh X (hX : X ∈ C.reserved) := C.high_of_component (C.reserved_subset hX) (C.designated_mem X hX)
  have hNe X (hX : X ∈ C.reserved) Y (hY : Y ∈ C.reserved) (hn : X ≠ Y) :
      C.designated X ≠ C.designated Y := by
    intro he
    exact disjoint_left.mp (C.separate X (C.reserved_subset hX) Y (C.reserved_subset hY) hn).1
      (C.designated_mem X hX) (he.symm ▸ C.designated_mem Y hY)
  have hOut X (hX : X ∈ C.reserved) : C.designated X ∈ S \ C.triangle A := by
    refine mem_sdiff.mpr ⟨(hHigh X hX).1,?_⟩
    intro hv
    have h4 := (mem_filter.mp (C.triangle_low A hA hv)).2
    have h5 := (hHigh X hX).2
    omega
  have hSat := l82_triangle_neighbor_saturation
    ((C.triangle_low A hA).trans (filter_subset _ _)) (C.triangle_clique A hA)
    (C.triangle_card A hA) huA (mem_filter.mp (C.triangle_low A hA huA)).2 (hOut A hA) (hOut B hB)
    (hNe A hA B hB hAB) (C.triangle_adj A hA u huA).symm (C.triangle_adj B hB u huB).symm
  have hdN : C.designated D ∈ nb J S u :=
    mem_nb.mpr ⟨(hHigh D hD).1,(C.triangle_adj D hD u huD).symm⟩
  rw [hSat] at hdN
  rcases mem_union.mp hdN with hdN | hdN
  · simp only [mem_insert,mem_singleton] at hdN
    exact hdN.elim (fun he => hNe A hA D hD hAD he.symm) (fun he => hNe B hB D hD hBD he.symm)
  · exact (mem_sdiff.mp (hOut D hD)).2 (mem_of_mem_erase hdN)

lemma not_chosen_of_two_owners {u : V} (h : (C.triangleOwners u).card = 2) : u ∉ C.chosen := by
  obtain ⟨A,B,hAB,hOwn⟩ := card_eq_two.mp h
  obtain ⟨hA,huA⟩ := mem_filter.mp (hOwn.symm ▸ (by simp : A ∈ ({A,B} : Finset _)))
  obtain ⟨hB,huB⟩ := mem_filter.mp (hOwn.symm ▸ (by simp : B ∈ ({A,B} : Finset _)))
  have hEq := C.reserved_triangles_intersect hA hB hAB ⟨u,mem_inter.mpr ⟨huA,huB⟩⟩
  exact disjoint_left.mp (C.repeated_triangle_no_choice hA hB hAB hEq) huA

lemma multiplicity_le_two (u : V) : C.multiplicity u ≤ 2 := by
  unfold multiplicity
  have h := C.triangleOwners_le_two u
  split
  · rename_i hu
    have hn : (C.triangleOwners u).card ≠ 2 := fun he => C.not_chosen_of_two_owners he hu
    omega
  · omega

def lows (_ : LowChoiceData J S) : Finset V := S.filter (fun v => (nb J S v).card = 4)
def doubled : Finset V := C.lows.filter (fun v => C.multiplicity v = 2)
def omitted : Finset V := C.lows.filter (fun v => C.multiplicity v = 0)

lemma chosen_subset_lows : C.chosen ⊆ C.lows := by
  intro v hv
  obtain ⟨u,hu,hv⟩ := mem_biUnion.mp hv
  exact C.choice_low u hu hv

lemma low_occurrence_count :
    C.lows.card + C.doubled.card =
      2 * C.active.card + 3 * C.reserved.card + C.omitted.card := by
  classical
  let L := C.lows
  have hTriSum : (∑ u ∈ L, (C.triangleOwners u).card) = 3 * C.reserved.card := by
    calc
      _ = ∑ u ∈ L, ∑ A ∈ C.reserved, if u ∈ C.triangle A then 1 else 0 := by
        apply sum_congr rfl
        intro u hu
        rw [← sum_filter]
        exact card_eq_sum_ones _
      _ = ∑ A ∈ C.reserved, ∑ u ∈ L, if u ∈ C.triangle A then 1 else 0 := sum_comm
      _ = ∑ A ∈ C.reserved, 3 := by
        apply sum_congr rfl
        intro A hA
        rw [← sum_filter]
        have he : L.filter (fun u => u ∈ C.triangle A) = C.triangle A :=
          by ext u; exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨C.triangle_low A hA h,h⟩⟩
        rw [he,← card_eq_sum_ones,C.triangle_card A hA]
      _ = _ := by simp [Nat.mul_comm]
  have hChosen : (∑ u ∈ L, if u ∈ C.chosen then 1 else 0) = 2 * C.active.card := by
    rw [← sum_filter,← card_eq_sum_ones]
    have he : L.filter (fun u => u ∈ C.chosen) = C.chosen := by
      ext u
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨C.chosen_subset_lows h,h⟩⟩
    rw [he]
    exact C.choice_count
  have hMult : (∑ u ∈ L, C.multiplicity u) = 2 * C.active.card + 3 * C.reserved.card := by
    unfold multiplicity
    rw [sum_add_distrib,hTriSum,hChosen,Nat.add_comm]
  have hCount : (∑ u ∈ L, (C.multiplicity u + if C.multiplicity u = 0 then 1 else 0)) =
      ∑ u ∈ L, (1 + if C.multiplicity u = 2 then 1 else 0) := by
    apply sum_congr rfl
    intro u hu
    have h := C.multiplicity_le_two u
    split <;> split <;> omega
  rw [sum_add_distrib,sum_add_distrib,hMult,← sum_filter,← sum_filter,← card_eq_sum_ones,
    ← card_eq_sum_ones,← card_eq_sum_ones] at hCount
  exact hCount.symm


private lemma sum_triangle_occurrences (f : V → Nat) :
    (∑ A ∈ C.reserved, ∑ u ∈ C.triangle A, f u) =
      ∑ u ∈ C.lows, (C.triangleOwners u).card * f u := by
  classical
  calc
    _ = ∑ A ∈ C.reserved, ∑ u ∈ C.lows, if u ∈ C.triangle A then f u else 0 := by
      apply sum_congr rfl
      intro A hA
      rw [← sum_filter]
      have he : C.lows.filter (fun u => u ∈ C.triangle A) = C.triangle A := by
        ext u
        exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨C.triangle_low A hA h,h⟩⟩
      rw [he]
    _ = ∑ u ∈ C.lows, ∑ A ∈ C.reserved, if u ∈ C.triangle A then f u else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro u _
      rw [← sum_filter]
      change (∑ _ ∈ C.triangleOwners u, f u) = _
      rw [sum_const]
      rfl

private def occurrenceScore (u : V) : Nat :=
  if C.multiplicity u = 2 then if u ∈ C.chosen then 2 else 1 else 0

private lemma occurrence_score_bounds :
    (∑ A ∈ C.reserved, ∑ u ∈ C.triangle A, C.occurrenceScore u) = 2 * C.doubled.card ∧
      ∀ A ∈ C.reserved, (∑ u ∈ C.triangle A, C.occurrenceScore u) ≤ 4 := by
  classical
  let score := C.occurrenceScore
  have hSum : (∑ A ∈ C.reserved, ∑ u ∈ C.triangle A, score u) = 2 * C.doubled.card := by
    rw [C.sum_triangle_occurrences]
    calc
      _ = ∑ u ∈ C.lows, if C.multiplicity u = 2 then 2 else 0 := by
        apply sum_congr rfl
        intro u _
        by_cases h2 : C.multiplicity u = 2
        · unfold score occurrenceScore
          by_cases hc : u ∈ C.chosen
          · have h1 : (C.triangleOwners u).card = 1 := by
              simpa [multiplicity,hc] using h2
            simp [h2,h1,hc]
          · have h1 : (C.triangleOwners u).card = 2 := by simpa [multiplicity,hc] using h2
            simp [h2,h1,hc]
        · simp [score,occurrenceScore,h2]
      _ = _ := by rw [← sum_filter]; simp [doubled,Nat.mul_comm]
  refine ⟨hSum,?_⟩
  intro A hA
  change (∑ u ∈ C.triangle A, score u) ≤ 4
  by_cases hMeet : (C.triangle A ∩ C.chosen).Nonempty
  · have hMax (u : V) (hu : u ∈ C.triangle A) : score u ≤ if u ∈ C.chosen then 2 else 0 := by
      by_cases hc : u ∈ C.chosen
      · simp [score,occurrenceScore,hc]
        split <;> decide
      have hNe : C.multiplicity u ≠ 2 := by
        intro h2
        have hOwn2 : (C.triangleOwners u).card = 2 := by simpa [multiplicity,hc] using h2
        obtain ⟨X,Y,hXY,hOwn⟩ := card_eq_two.mp hOwn2
        have hAXY : A = X ∨ A = Y := mem_insert.mp (hOwn ▸ mem_filter.mpr ⟨hA,hu⟩)
          |>.imp_right mem_singleton.mp
        obtain ⟨hX,huX⟩ := mem_filter.mp (hOwn.symm ▸ (by simp : X ∈ ({X,Y} : Finset _)))
        obtain ⟨hY,huY⟩ := mem_filter.mp (hOwn.symm ▸ (by simp : Y ∈ ({X,Y} : Finset _)))
        have hEq := C.reserved_triangles_intersect hX hY hXY ⟨u,mem_inter.mpr ⟨huX,huY⟩⟩
        have hn := C.repeated_triangle_no_choice hX hY hXY hEq
        rw [← not_disjoint_iff_nonempty_inter] at hMeet
        rcases hAXY with rfl | rfl
        · exact hMeet hn
        · exact hMeet (hEq ▸ hn)
      simp [score,occurrenceScore,hc,hNe]
    have h := sum_le_sum hMax
    have hR : (∑ u ∈ C.triangle A, if u ∈ C.chosen then 2 else 0) =
        ∑ _ ∈ (C.triangle A).filter (fun u => u ∈ C.chosen), 2 := (sum_filter _ _).symm
    rw [hR] at h
    have hEq : (C.triangle A).filter (fun u => u ∈ C.chosen) = C.triangle A ∩ C.chosen := by
      ext u
      simp
    rw [hEq,sum_const,nsmul_eq_mul,Nat.cast_id] at h
    have h2 := C.triangle_choice_overlap_le_two hA
    change (C.triangle A ∩ C.chosen).card ≤ 2 at h2
    exact h.trans (by omega)
  · have hMax (u : V) (hu : u ∈ C.triangle A) : score u ≤ 1 := by
      have hn : u ∉ C.chosen := fun h => hMeet ⟨u,mem_inter.mpr ⟨hu,h⟩⟩
      simp [score,occurrenceScore,hn]
      split <;> decide
    exact (sum_le_sum hMax).trans (by simp [C.triangle_card A hA])
lemma doubled_count_le : C.doubled.card ≤ 2 * C.reserved.card := by
  obtain ⟨hSum,hEach⟩ := C.occurrence_score_bounds
  have hBound := sum_le_sum hEach
  rw [hSum,sum_const,nsmul_eq_mul,Nat.cast_id] at hBound
  omega


def highVertices : Finset V := C.components.biUnion id

lemma low_contacts_of_high (hCrit : Critical4 J S) (hMax : ∀ v ∈ S, (nb J S v).card ≤ 5)
    {A : Finset V} (hA : A ∈ C.components) {u : V} (hu : u ∈ A) :
    (nb J C.lows u).card = 6 - A.card := by
  have hI : Disjoint C.highVertices C.lows := by
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨B,hB,hvB⟩ := mem_biUnion.mp hv
    have := (C.high_of_component hB hvB).2
    have := (mem_filter.mp hv').2
    omega
  have hS : C.highVertices ∪ C.lows = S := by
    ext v
    change v ∈ C.components.biUnion id ∪ C.lows ↔ _
    rw [C.components_cover]
    simp only [lows,mem_union,mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hv
      have := hCrit.min_degree hv
      have := hMax v hv
      rcases (show (nb J S v).card = 4 ∨ (nb J S v).card = 5 by omega) with h4 | h5
      · exact Or.inr ⟨hv,h4⟩
      · exact Or.inl ⟨hv,h5⟩
  have hN : nb J C.highVertices u = A.erase u := by
    ext v
    rw [mem_nb,mem_erase]
    constructor
    · rintro ⟨hv,hAdj⟩
      obtain ⟨B,hB,hvB⟩ := mem_biUnion.mp hv
      have he : A = B := by
        by_contra hn
        exact (C.separate A hA B hB hn).2 u hu v hvB hAdj
      exact ⟨hAdj.ne.symm,he.symm ▸ hvB⟩
    · rintro ⟨hne,hv⟩
      exact ⟨mem_biUnion.mpr ⟨A,hA,hv⟩,C.component_clique A hA u hu v hv hne.symm⟩
  have hSub : C.highVertices ⊆ S := fun v hv =>
    (congrArg (v ∈ ·) hS).mp (mem_union_left _ hv)
  have hSplit := nb_split (G := J) C.highVertices S hSub u
  have hComp : S \ C.highVertices = C.lows := by
    have h := congrArg (· \ C.highVertices) hS.symm
    rw [h,union_sdiff_left,hI.symm.sdiff_eq_left]
  rw [hComp,hN,card_erase_of_mem hu,(C.high_of_component hA hu).2] at hSplit
  have hPos := card_pos.mpr ⟨u,hu⟩
  omega


lemma doubled_avoids {I : Finset V} (hI : I ⊆ C.highVertices)
    (hNoDesignated : ∀ A ∈ C.reserved, C.designated A ∉ I)
    (hNoChosenTriangle : ∀ x ∈ I ∩ C.active, ∀ A ∈ C.reserved,
      Disjoint (C.choice x) (C.triangle A))
    {u v : V} (hu : u ∈ I) (hv : v ∈ C.doubled) : ¬ J.Adj u v := by
  intro huv
  have huHigh : u ∈ S ∧ (nb J S u).card = 5 := by
    obtain ⟨A,hA,huA⟩ := mem_biUnion.mp (hI hu)
    exact C.high_of_component hA huA
  obtain ⟨hvL,h2⟩ := mem_filter.mp hv
  have hvLow := (mem_filter.mp hvL).2
  have fromSat {A : Finset V} (hA : A ∈ C.reserved) (hvA : v ∈ C.triangle A)
      {x : V} (hx : x ∈ S ∧ (nb J S x).card = 5)
      (hne : C.designated A ≠ x) (hvx : J.Adj v x) :
      u = C.designated A ∨ u = x := by
    have hOut {w : V} (hw : w ∈ S ∧ (nb J S w).card = 5) :
        w ∈ S \ C.triangle A := by
      refine mem_sdiff.mpr ⟨hw.1,?_⟩
      intro h
      have := (mem_filter.mp (C.triangle_low A hA h)).2
      have := hw.2
      omega
    have hDA := C.high_of_component (C.reserved_subset hA) (C.designated_mem A hA)
    have hSat := l82_triangle_neighbor_saturation
      ((C.triangle_low A hA).trans (filter_subset _ _)) (C.triangle_clique A hA)
      (C.triangle_card A hA) hvA hvLow (hOut hDA) (hOut hx)
      hne (C.triangle_adj A hA v hvA).symm hvx
    have huN : u ∈ nb J S v := mem_nb.mpr ⟨huHigh.1,huv.symm⟩
    rw [hSat] at huN
    rcases mem_union.mp huN with h | h
    · exact mem_insert.mp h |>.imp_right mem_singleton.mp
    · exact ((mem_sdiff.mp (hOut huHigh)).2 (mem_of_mem_erase h)).elim
  by_cases hc : v ∈ C.chosen
  · have hOne : (C.triangleOwners v).card = 1 := by
      have he : (C.triangleOwners v).card + 1 = 2 := by simpa [multiplicity,hc] using h2
      omega
    obtain ⟨A,hA⟩ := card_pos.mp (show 0 < (C.triangleOwners v).card by omega)
    obtain ⟨hAR,hvA⟩ := mem_filter.mp hA
    obtain ⟨x,hx,hvx⟩ := mem_biUnion.mp hc
    obtain ⟨B,hB,hxB⟩ := mem_biUnion.mp hx
    have hxHigh := C.high_of_component (mem_sdiff.mp (mem_filter.mp hB).1).1 hxB
    have hne : C.designated A ≠ x := fun he =>
      disjoint_left.mp (C.active_disjoint_reserved hAR) hx (he ▸ C.designated_mem A hAR)
    rcases fromSat hAR hvA hxHigh hne (C.choice_adj x hx v hvx).symm with he | he
    · exact hNoDesignated A hAR (he ▸ hu)
    · exact disjoint_left.mp (hNoChosenTriangle x (mem_inter.mpr ⟨he ▸ hu,hx⟩) A hAR) hvx hvA
  · have hOwn2 : (C.triangleOwners v).card = 2 := by simpa [multiplicity,hc] using h2
    obtain ⟨A,B,hAB,hOwn⟩ := card_eq_two.mp hOwn2
    obtain ⟨hA,hvA⟩ := mem_filter.mp (hOwn.symm ▸ (by simp : A ∈ ({A,B} : Finset _)))
    obtain ⟨hB,hvB⟩ := mem_filter.mp (hOwn.symm ▸ (by simp : B ∈ ({A,B} : Finset _)))
    have hDB := C.high_of_component (C.reserved_subset hB) (C.designated_mem B hB)
    have hne : C.designated A ≠ C.designated B := fun he => disjoint_left.mp
      (C.separate A (C.reserved_subset hA) B (C.reserved_subset hB) hAB).1
      (C.designated_mem A hA) (he.symm ▸ C.designated_mem B hB)
    rcases fromSat hA hvA hDB hne (C.triangle_adj B hB v hvB).symm with he | he
    · exact hNoDesignated A hA (he ▸ hu)
    · exact hNoDesignated B hB (he ▸ hu)

lemma chosen_independent_bound (hCrit : Critical4 J S) {I : Finset V}
    (hI : I ⊆ C.highVertices) (hNon : I.Nonempty)
    (hInd : ∀ u ∈ I, ∀ v ∈ I, ¬ J.Adj u v)
    (hNoDesignated : ∀ A ∈ C.reserved, C.designated A ∉ I)
    (hNoChosenTriangle : ∀ x ∈ I ∩ C.active, ∀ A ∈ C.reserved,
      Disjoint (C.choice x) (C.triangle A)) :
    contacts J I C.lows < 2 * I.card + (C.lows.card - C.doubled.card) := by
  have hHigh {v : V} (hv : v ∈ I) : v ∈ S ∧ (nb J S v).card = 5 := by
    obtain ⟨A,hA,hvA⟩ := mem_biUnion.mp (hI hv)
    exact C.high_of_component hA hvA
  apply l82_independent_contacts hCrit (fun v hv => (hHigh hv).1) hNon
    (filter_subset _ _) (filter_subset _ _) ?_ hInd (fun v hv => (hHigh hv).2)
    (fun v hv => (mem_filter.mp hv).2)
    (fun _ hu _ hv => C.doubled_avoids hI hNoDesignated hNoChosenTriangle hu hv)
  apply disjoint_left.mpr
  intro v hv hLow
  have := (hHigh hv).2
  have := (mem_filter.mp hLow).2
  omega


def activeComponents : Finset (Finset V) :=
  (C.components \ C.reserved).filter (fun A => 2 ≤ A.card)

def isolatedComponents : Finset (Finset V) :=
  C.components.filter (fun A => A.card = 1)

lemma reserved_not_isolated {A : Finset V} (hA : A ∈ C.reserved) :
    A ∉ C.isolatedComponents := by
  intro h
  have := (mem_filter.mp h).2
  have := C.reserved_pair A hA
  omega

lemma partitions_components :
    C.activeComponents ∪ C.reserved ∪ C.isolatedComponents = C.components := by
  ext A
  simp only [activeComponents,isolatedComponents,mem_union,mem_filter,mem_sdiff]
  constructor
  · rintro ((⟨⟨h,_⟩,_⟩ | h) | ⟨h,_⟩)
    · exact h
    · exact C.reserved_subset h
    · exact h
  · intro h
    by_cases hr : A ∈ C.reserved
    · exact Or.inl (Or.inr hr)
    have hPos := card_pos.mpr (C.component_size A h).1
    by_cases h1 : A.card = 1
    · exact Or.inr ⟨h,h1⟩
    · exact Or.inl (Or.inl ⟨⟨h,hr⟩,by omega⟩)

lemma high_partition_card :
    C.highVertices.card = C.active.card + 2 * C.reserved.card + C.isolatedComponents.card := by
  classical
  have hCross : Set.PairwiseDisjoint (↑C.components : Set (Finset V)) id :=
    fun A ha B hb hn => (C.separate A ha B hb hn).1
  have hAct : C.activeComponents ⊆ C.components := (filter_subset _ _).trans sdiff_subset
  have hIso : C.isolatedComponents ⊆ C.components := filter_subset _ _
  have hA : Disjoint C.activeComponents C.reserved := disjoint_left.mpr
    (fun A ha hr => (mem_sdiff.mp (mem_filter.mp ha).1).2 hr)
  have hB : Disjoint (C.activeComponents ∪ C.reserved) C.isolatedComponents := by
    apply disjoint_left.mpr
    intro A ha hi
    rcases mem_union.mp ha with ha | ha
    · have := (mem_filter.mp ha).2
      have := (mem_filter.mp hi).2
      omega
    · exact C.reserved_not_isolated ha hi
  have hTop : C.highVertices.card = ∑ A ∈ C.components, A.card :=
    card_biUnion hCross
  have hActive : C.active.card = ∑ A ∈ C.activeComponents, A.card :=
    card_biUnion (fun A ha B hb hn => hCross (hAct ha) (hAct hb) hn)
  rw [hTop,← C.partitions_components,sum_union hB,sum_union hA,← hActive]
  have hR : ∑ A ∈ C.reserved, A.card = 2 * C.reserved.card := by
    rw [sum_congr rfl C.reserved_pair]
    simp [Nat.mul_comm]
  have hN : ∑ A ∈ C.isolatedComponents, A.card = C.isolatedComponents.card := by
    have hOne (A : Finset V) (h : A ∈ C.isolatedComponents) : A.card = 1 := (mem_filter.mp h).2
    rw [sum_congr rfl hOne]
    simp
  rw [hR,hN]

private def independentPart (A : Finset V) : Finset V :=
  if A ∈ C.reserved then A.erase (C.designated A) else A

private lemma independentPart_sub (A : Finset V) : C.independentPart A ⊆ A := by
  unfold independentPart
  split
  · exact erase_subset _ _
  · exact Subset.rfl

private lemma independentPart_card {A : Finset V}
    (hA : A ∈ C.reserved ∪ C.isolatedComponents) : (C.independentPart A).card = 1 := by
  unfold independentPart
  split
  · rename_i hr
    rw [card_erase_of_mem (C.designated_mem A hr),C.reserved_pair A hr]
  · rename_i hn
    exact (mem_filter.mp ((mem_union.mp hA).resolve_left hn)).2

def baseIndependent : Finset V := (C.reserved ∪ C.isolatedComponents).biUnion C.independentPart

lemma baseIndependent_card :
    C.baseIndependent.card = C.reserved.card + C.isolatedComponents.card := by
  classical
  have hSub : C.reserved ∪ C.isolatedComponents ⊆ C.components :=
    union_subset C.reserved_subset (filter_subset _ _)
  have hRS : Disjoint C.reserved C.isolatedComponents :=
    disjoint_left.mpr (fun A ha => C.reserved_not_isolated ha)
  have hDisj : Set.PairwiseDisjoint (↑(C.reserved ∪ C.isolatedComponents) : Set (Finset V))
      C.independentPart := fun A hA B hB hne =>
    ((C.separate A (hSub hA) B (hSub hB) hne).1).mono
      (C.independentPart_sub A) (C.independentPart_sub B)
  unfold baseIndependent
  rw [card_biUnion hDisj,sum_congr rfl (fun A hA => C.independentPart_card hA),← card_eq_sum_ones,
    card_union_of_disjoint hRS]

lemma baseIndependent_high : C.baseIndependent ⊆ C.highVertices := by
  intro v hv
  obtain ⟨A,hA,hvA⟩ := mem_biUnion.mp hv
  have hAC := (mem_union.mp hA).elim (fun h => C.reserved_subset h) (fun h => (mem_filter.mp h).1)
  exact mem_biUnion.mpr ⟨A,hAC,C.independentPart_sub A hvA⟩

lemma baseIndependent_disjoint_active : Disjoint C.baseIndependent C.active := by
  apply disjoint_left.mpr
  intro v hv hv'
  obtain ⟨A,hA,hvA⟩ := mem_biUnion.mp hv
  obtain ⟨B,hB,hvB⟩ := mem_biUnion.mp hv'
  have hAC := (mem_union.mp hA).elim (fun h => C.reserved_subset h) (fun h => (mem_filter.mp h).1)
  have hBC := (mem_sdiff.mp (mem_filter.mp hB).1).1
  have hNe : A ≠ B := by
    rintro rfl
    rcases mem_union.mp hA with ha | ha
    · exact (mem_sdiff.mp (mem_filter.mp hB).1).2 ha
    · have := (mem_filter.mp ha).2
      have := (mem_filter.mp hB).2
      omega
  exact disjoint_left.mp (C.separate A hAC B hBC hNe).1 (C.independentPart_sub A hvA) hvB

lemma baseIndependent_independent :
    ∀ u ∈ C.baseIndependent, ∀ v ∈ C.baseIndependent, ¬ J.Adj u v := by
  intro u hu v hv h
  obtain ⟨A,hA,huA⟩ := mem_biUnion.mp hu
  obtain ⟨B,hB,hvB⟩ := mem_biUnion.mp hv
  have hAC := (mem_union.mp hA).elim (fun h => C.reserved_subset h) (fun h => (mem_filter.mp h).1)
  have hBC := (mem_union.mp hB).elim (fun h => C.reserved_subset h) (fun h => (mem_filter.mp h).1)
  by_cases he : A = B
  · subst B
    have hCard := C.independentPart_card hA
    obtain ⟨z,hz⟩ := card_eq_one.mp hCard
    exact h.ne ((mem_singleton.mp (hz ▸ huA)).trans (mem_singleton.mp (hz ▸ hvB)).symm)
  · exact (C.separate A hAC B hBC he).2 u (C.independentPart_sub A huA) v (C.independentPart_sub B hvB) h

lemma designated_not_baseIndependent {A : Finset V} (hA : A ∈ C.reserved) :
    C.designated A ∉ C.baseIndependent := by
  intro h
  obtain ⟨B,hB,hv⟩ := mem_biUnion.mp h
  have hBC := (mem_union.mp hB).elim (fun h => C.reserved_subset h) (fun h => (mem_filter.mp h).1)
  by_cases he : A = B
  · subst B
    simp [independentPart,hA] at hv
  · exact disjoint_left.mp (C.separate A (C.reserved_subset hA) B hBC he).1
      (C.designated_mem A hA) (C.independentPart_sub B hv)


lemma active_component_gap {A : Finset V} (hA : A ∈ C.activeComponents) :
    A.card ≤ C.active.card ∧ C.active.card ≠ A.card + 1 := by
  classical
  let R := (C.activeComponents.erase A).biUnion id
  have hSub : C.activeComponents ⊆ C.components := (filter_subset _ _).trans sdiff_subset
  have hUnion : A ∪ R = C.active := by
    change A ∪ (C.activeComponents.erase A).biUnion id = C.activeComponents.biUnion id
    conv_lhs => change id A ∪ (C.activeComponents.erase A).biUnion id
    rw [← biUnion_insert,insert_erase hA]
  have hDisj : Disjoint A R := by
    apply disjoint_left.mpr
    intro u hu huR
    obtain ⟨B,hB,huB⟩ := mem_biUnion.mp huR
    exact disjoint_left.mp (C.separate A (hSub hA) B (hSub (mem_of_mem_erase hB))
      (mem_erase.mp hB).1.symm).1 hu huB
  have hCard := card_union_of_disjoint hDisj
  rw [hUnion] at hCard
  refine ⟨by omega,?_⟩
  intro hOne
  have hR : R.card = 1 := by omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨B,hB,huB⟩ := mem_biUnion.mp hu
  have hBR : B ⊆ R := fun v hv => mem_biUnion.mpr ⟨B,hB,hv⟩
  have := card_le_card hBR
  have := (mem_filter.mp (mem_of_mem_erase hB)).2
  omega

lemma large_active_component : ∃ A ∈ C.activeComponents, 3 ≤ A.card := by
  obtain ⟨A,hA,h3⟩ := C.large
  have hn : A ∉ C.reserved := fun hr => by
    have := C.reserved_pair A hr
    omega
  exact ⟨A,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hA,hn⟩,by omega⟩,h3⟩

lemma find_extra_high {A : Finset V} (hA : A ∈ C.activeComponents) (h3 : A.card = 3)
    (hFew : C.reserved.card ≤ 2) :
    ∃ x ∈ A, ∀ B ∈ C.reserved, Disjoint (C.choice x) (C.triangle B) := by
  have hSub : A ⊆ C.active := fun v hv => mem_biUnion.mpr ⟨A,hA,hv⟩
  exact l82_find_untouched_high (D := C.reserved) (A := A) (C := C.choice) (T := C.triangle) (by omega)
    (fun B hB a ha b hb => C.triangle_respects_choices hB (hSub ha) (hSub hb))


lemma baseIndependent_contacts (hCrit : Critical4 J S)
    (hMax : ∀ v ∈ S, (nb J S v).card ≤ 5) :
    contacts J C.baseIndependent C.lows =
      4 * C.reserved.card + 5 * C.isolatedComponents.card := by
  classical
  have hSub : C.reserved ∪ C.isolatedComponents ⊆ C.components :=
    union_subset C.reserved_subset (filter_subset _ _)
  have hRS : Disjoint C.reserved C.isolatedComponents :=
    disjoint_left.mpr (fun A ha => C.reserved_not_isolated ha)
  have hDisj : Set.PairwiseDisjoint (↑(C.reserved ∪ C.isolatedComponents) : Set (Finset V))
      C.independentPart := fun A hA B hB hne =>
    ((C.separate A (hSub hA) B (hSub hB) hne).1).mono
      (C.independentPart_sub A) (C.independentPart_sub B)
  have hPart A (hA : A ∈ C.reserved ∪ C.isolatedComponents) :
      (∑ v ∈ C.independentPart A, (nb J C.lows v).card) = 6 - A.card := by
    rw [sum_congr rfl (fun v hv => C.low_contacts_of_high hCrit hMax (hSub hA)
      (C.independentPart_sub A hv)),sum_const,C.independentPart_card hA,one_nsmul]
  unfold contacts baseIndependent
  rw [sum_biUnion hDisj,sum_congr rfl hPart,sum_union hRS]
  have hR : (∑ A ∈ C.reserved, (6 - A.card)) = 4 * C.reserved.card := by
    have hR' (A : Finset V) (hA : A ∈ C.reserved) : 6 - A.card = 4 := by rw [C.reserved_pair A hA]
    rw [sum_congr rfl hR']
    simp [Nat.mul_comm]
  have hN : (∑ A ∈ C.isolatedComponents, (6 - A.card)) = 5 * C.isolatedComponents.card := by
    have hN' (A) (hA : A ∈ C.isolatedComponents) : 6 - A.card = 5 := by
      have h1 : A.card = 1 := (mem_filter.mp hA).2
      rw [h1]
    rw [sum_congr rfl hN']
    simp [Nat.mul_comm]
  rw [hR,hN]

private lemma active_high {v : V} (hv : v ∈ C.active) : v ∈ C.highVertices := by
  obtain ⟨A,hA,hvA⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨A,(mem_sdiff.mp (mem_filter.mp hA).1).1,hvA⟩

private lemma active_not_designated {x : V} (hx : x ∈ C.active) {A : Finset V} (hA : A ∈ C.reserved) :
    C.designated A ≠ x := fun he =>
      disjoint_left.mp (C.active_disjoint_reserved hA) hx (he ▸ C.designated_mem A hA)

private lemma active_misses_base {u : V} (hu : u ∈ C.active) {v : V} (hv : v ∈ C.baseIndependent) :
    ¬ J.Adj u v := by
  obtain ⟨A,hA,huA⟩ := mem_biUnion.mp hu
  obtain ⟨B,hB,hvB⟩ := mem_biUnion.mp hv
  have hAC := (mem_sdiff.mp (mem_filter.mp hA).1).1
  have hBC := (mem_union.mp hB).elim (fun h => C.reserved_subset h) (fun h => (mem_filter.mp h).1)
  have hNe : A ≠ B := by
    rintro rfl
    rcases mem_union.mp hB with hb | hb
    · exact (mem_sdiff.mp (mem_filter.mp hA).1).2 hb
    · have := (mem_filter.mp hb).2
      have := (mem_filter.mp hA).2
      omega
  exact (C.separate A hAC B hBC hNe).2 u huA v (C.independentPart_sub B hvB)


lemma independent_count_for_l82 (hCrit : Critical4 J S) (hMax : ∀ v ∈ S, (nb J S v).card ≤ 5)
    (hGap : C.lows.card ≤ C.highVertices.card + 2) :
    ∃ t ≤ 1,
      (5 * C.isolatedComponents.card + 4 * C.reserved.card + 3 * t <
        2 * (C.isolatedComponents.card + C.reserved.card + t) + (C.lows.card - C.doubled.card)) ∧
      ((∃ A ∈ C.activeComponents, A.card = 3) → C.reserved.card ≤ 2 → t = 1) := by
  classical
  have hContact := C.baseIndependent_contacts hCrit hMax
  have hCard := C.baseIndependent_card
  by_cases hExtra : ∃ A ∈ C.activeComponents, A.card = 3 ∧
      ∃ x ∈ A, ∀ B ∈ C.reserved, Disjoint (C.choice x) (C.triangle B)
  · obtain ⟨A,hA,h3,x,hx,hOff⟩ := hExtra
    have hxA : x ∈ C.active := mem_biUnion.mpr ⟨A,hA,hx⟩
    have hxN : x ∉ C.baseIndependent := fun h => disjoint_left.mp C.baseIndependent_disjoint_active h hxA
    let I := insert x C.baseIndependent
    have hI : I ⊆ C.highVertices := insert_subset (C.active_high hxA) C.baseIndependent_high
    have hInd : ∀ u ∈ I, ∀ v ∈ I, ¬ J.Adj u v := by
      intro u hu v hv
      rcases (show u = x ∨ u ∈ C.baseIndependent from mem_insert.mp hu) with he | hu'
      · subst u
        rcases (show v = x ∨ v ∈ C.baseIndependent from mem_insert.mp hv) with he | hv'
        · subst v
          exact fun h => h.ne rfl
        · exact C.active_misses_base hxA hv'
      · rcases (show v = x ∨ v ∈ C.baseIndependent from mem_insert.mp hv) with he | hv'
        · subst v
          exact fun h => C.active_misses_base hxA hu' h.symm
        · exact C.baseIndependent_independent u hu' v hv'
    have hNoD (B : Finset V) (hB : B ∈ C.reserved) : C.designated B ∉ I :=
      fun h => (mem_insert.mp h).elim (C.active_not_designated hxA hB) (C.designated_not_baseIndependent hB)
    have hNoT (v : V) (hv : v ∈ I ∩ C.active) :
        ∀ B ∈ C.reserved, Disjoint (C.choice v) (C.triangle B) := by
      obtain ⟨hvI,hvA⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvI with rfl | hvI
      · exact hOff
      · exact (disjoint_left.mp C.baseIndependent_disjoint_active hvI hvA).elim
    have h := C.chosen_independent_bound hCrit hI ⟨x,mem_insert_self _ _⟩ hInd hNoD hNoT
    have hX := C.low_contacts_of_high hCrit hMax (mem_sdiff.mp (mem_filter.mp hA).1).1 hx
    change contacts J (insert x C.baseIndependent) C.lows < 2 * (insert x C.baseIndependent).card + _ at h
    unfold contacts at h
    rw [sum_insert hxN,card_insert_of_notMem hxN,hX,h3] at h
    change 3 + contacts J C.baseIndependent C.lows < _ at h
    rw [hCard,hContact] at h
    exact ⟨1,le_rfl,by omega,fun _ _ => rfl⟩
  · have hCount := C.high_partition_card
    have hChosen := (card_le_card C.chosen_subset_lows)
    change (C.active.biUnion C.choice).card ≤ C.lows.card at hChosen
    rw [C.choice_count] at hChosen
    have hLarge := C.large_active_component
    have hAct : 3 ≤ C.active.card := by
      obtain ⟨A,hA,h3⟩ := hLarge
      exact h3.trans (C.active_component_gap hA).1
    have hNon : C.baseIndependent.Nonempty := by
      apply card_pos.mp
      rw [hCard]
      omega
    have hNoT (v : V) (h : v ∈ C.baseIndependent ∩ C.active) :
        ∀ B ∈ C.reserved, Disjoint (C.choice v) (C.triangle B) :=
      (disjoint_left.mp C.baseIndependent_disjoint_active (mem_inter.mp h).1 (mem_inter.mp h).2).elim
    have h := C.chosen_independent_bound hCrit C.baseIndependent_high hNon
      C.baseIndependent_independent (fun _ h => C.designated_not_baseIndependent h) hNoT
    rw [hCard,hContact] at h
    refine ⟨0,by decide,by omega,?_⟩
    intro ⟨A,hA,h3⟩ hFew
    exact (hExtra ⟨A,hA,h3,C.find_extra_high hA h3 hFew⟩).elim


private lemma high_even (hCrit : Critical4 J S) (hMax : ∀ v ∈ S, (nb J S v).card ≤ 5) :
    Even C.highVertices.card := by
  let K := J.induce (S : Set V)
  let e : ↥(S : Set V) ↪ V := Function.Embedding.subtype _
  have hd (v : ↥(S : Set V)) : K.degree v = (nb J S v.val).card := by
    have he : (K.neighborFinset v).map e = nb J S v.val := by
      ext u
      rw [mem_map,mem_nb]
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z.property,(SimpleGraph.mem_neighborFinset K v z).mp hz⟩
      · rintro ⟨hu,hAdj⟩
        exact ⟨⟨u,hu⟩,(SimpleGraph.mem_neighborFinset K v ⟨u,hu⟩).mpr hAdj,rfl⟩
    rw [← he,card_map,← SimpleGraph.degree]
  have hm (v : ↥(S : Set V)) : 4 ≤ K.degree v := by rw [hd]; exact hCrit.min_degree v.property
  have hM (v : ↥(S : Set V)) : K.degree v ≤ 5 := by rw [hd]; exact hMax v v.property
  have hE : (BK.highs K).map e = C.highVertices := by
    ext v
    change v ∈ (BK.highs K).map e ↔ v ∈ C.components.biUnion id
    rw [C.components_cover,mem_map,mem_filter]
    constructor
    · rintro ⟨u,hu,rfl⟩
      have h5 := (mem_filter.mp hu).2
      rw [hd] at h5
      exact ⟨u.property,h5⟩
    · rintro ⟨hv,hv5⟩
      exact ⟨⟨v,hv⟩,mem_filter.mpr ⟨mem_univ _,(hd ⟨v,hv⟩).trans hv5⟩,rfl⟩
  rw [← hE,card_map]
  exact (low_high_degree_sum K hm hM).2


lemma counting_reduction (hCrit : Critical4 J S)
    (hMax : ∀ v ∈ S, (nb J S v).card ≤ 5)
    (hGap : C.lows.card ≤ C.highVertices.card + 2) :
    Clq J C.active ∧ C.omitted = ∅ ∧ 2 * C.reserved.card - C.doubled.card ≤ 1 ∧
      ((C.active.card = 3 ∧ C.reserved.card ≤ 1) ∨ C.active.card = 4) := by
  have hPart := C.high_partition_card
  have hD := C.doubled_count_le
  have hCount := C.low_occurrence_count
  have hEven := C.high_even hCrit hMax
  rw [hPart] at hEven hGap
  let hasThree : Prop := ∃ A ∈ C.activeComponents, A.card = 3
  obtain ⟨A,hA,hLarge⟩ := C.large_active_component
  have hAM : A.card ≤ 4 := (C.component_size A (mem_sdiff.mp (mem_filter.mp hA).1).1).2
  have hAct := (C.active_component_gap hA).1
  have hSizeWith : hasThree → C.active.card ≠ 4 := by
    rintro ⟨B,hB,hB3⟩ h4
    have hGap' := (C.active_component_gap hB).2
    omega
  have hSizeWithout : ¬ hasThree → 4 ≤ C.active.card ∧ C.active.card ≠ 5 := by
    intro hNo
    have h4 : A.card = 4 := by
      by_contra h
      exact hNo ⟨A,hA,by omega⟩
    refine ⟨by omega,?_⟩
    have hGap' := (C.active_component_gap hA).2
    omega
  obtain ⟨t,ht,hI,hT⟩ := C.independent_count_for_l82 hCrit hMax (hPart.symm ▸ hGap)
  have hLow : C.lows.card = 2 * C.active.card + 3 * C.reserved.card - C.doubled.card +
      C.omitted.card := by omega
  have hSub : C.doubled.card ≤ C.lows.card := card_le_card (filter_subset _ _)
  have hI' :
      5 * C.isolatedComponents.card + 4 * C.reserved.card + 3 * t <
        2 * (C.isolatedComponents.card + C.reserved.card + t) + (C.lows.card - C.doubled.card) := hI
  obtain ⟨_,_,hQ,hDef,_,hSizes⟩ := l82_count_bounds C.active.card C.reserved.card C.isolatedComponents.card
    C.doubled.card C.omitted.card t C.lows.card hasThree (by omega) hD ht hLow hGap hI' hSub
    hEven hSizeWith hSizeWithout hT
  have hEq : A = C.active := by
    apply eq_of_subset_of_card_le (fun v hv => mem_biUnion.mpr ⟨A,hA,hv⟩)
    change C.active.card ≤ A.card
    rcases hSizes with ⟨h3,_,_⟩ | h4
    · omega
    · have hDiff := (C.active_component_gap hA).2
      omega
  have hCl := C.component_clique A (mem_sdiff.mp (mem_filter.mp hA).1).1
  exact ⟨hEq ▸ hCl,card_eq_zero.mp hQ,hDef,Or.imp (fun h => ⟨h.1,h.2.2⟩) id hSizes⟩


/-- Lows outside the designated triangles. -/
def outsideTriangles : Finset V := C.lows \ C.reserved.biUnion C.triangle

lemma outside_chosen (hOmit : C.omitted = ∅) : C.outsideTriangles ⊆ C.chosen := by
  intro v hv
  obtain ⟨hvL,hvT⟩ := mem_sdiff.mp hv
  have hOwn : C.triangleOwners v = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro A hA
    obtain ⟨hA,hvA⟩ := mem_filter.mp hA
    exact hvT (mem_biUnion.mpr ⟨A,hA,hvA⟩)
  by_contra hc
  have h0 : C.multiplicity v = 0 := by simp [multiplicity,hOwn,hc]
  have hvOm : v ∈ C.omitted := mem_filter.mpr ⟨hvL,h0⟩
  simp [hOmit] at hvOm

lemma outside_edge_same_owner (hOmit : C.omitted = ∅) {u v a b : V}
    (hu : u ∈ C.outsideTriangles) (hv : v ∈ C.outsideTriangles)
    (ha : a ∈ C.active) (hb : b ∈ C.active)
    (hua : u ∈ C.choice a) (hvb : v ∈ C.choice b) (hAdj : J.Adj u v) : a = b := by
  have huW : u ∈ C.decorated := mem_union_left _ (C.outside_chosen hOmit hu)
  have hvW : v ∈ C.decorated := mem_union_left _ (C.outside_chosen hOmit hv)
  exact C.components_respect a ha b hb u huW v hvW hua hvb
    (SimpleGraph.Adj.reachable (hAdj : (J.induce (C.decorated : Set V)).Adj ⟨u,huW⟩ ⟨v,hvW⟩))

lemma outside_is_matching (hOmit : C.omitted = ∅) :
    ∀ u ∈ C.outsideTriangles, (nb J C.outsideTriangles u).card ≤ 1 := by
  intro u hu
  obtain ⟨a,ha,hua⟩ := mem_biUnion.mp (C.outside_chosen hOmit hu)
  have hSub : nb J C.outsideTriangles u ⊆ (C.choice a).erase u := by
    intro v hv
    obtain ⟨hv,hAdj⟩ := mem_nb.mp hv
    obtain ⟨b,hb,hvb⟩ := mem_biUnion.mp (C.outside_chosen hOmit hv)
    have he := C.outside_edge_same_owner hOmit hu hv ha hb hua hvb hAdj
    exact mem_erase.mpr ⟨hAdj.ne.symm,he.symm ▸ hvb⟩
  have h := card_le_card hSub
  rw [card_erase_of_mem hua,C.choice_card a ha] at h
  exact h


lemma active_clique_component (hSmall : C.active.card = 3 ∨ C.active.card = 4) :
    C.active ∈ C.activeComponents := by
  obtain ⟨A,hA,hLarge⟩ := C.large_active_component
  have hEq : A = C.active := by
    apply eq_of_subset_of_card_le (fun v hv => mem_biUnion.mpr ⟨A,hA,hv⟩)
    change C.active.card ≤ A.card
    have hDiff := (C.active_component_gap hA).2
    omega
  exact hEq ▸ hA


lemma color_one_contacts (hCrit : Critical4 J S) (hMax : ∀ v ∈ S, (nb J S v).card ≤ 5)
    (hSmall : C.active.card = 3 ∨ C.active.card = 4)
    (hb : C.reserved.card ≤ C.active.card - 1) {x : V} (hx : x ∈ C.active) :
    let W := C.outsideTriangles \ C.choice x
    let P := (nb J W x) ∪ C.reserved.biUnion (fun A => nb J W (C.designated A))
    P.card ≤ 3 := by
  classical
  let W := C.outsideTriangles \ C.choice x
  have hW : W ⊆ C.lows := sdiff_subset.trans sdiff_subset
  have hX := C.low_contacts_of_high hCrit hMax
    (mem_sdiff.mp (mem_filter.mp (C.active_clique_component hSmall)).1).1 hx
  have hOwn : C.choice x ⊆ nb J C.lows x := fun v hv =>
    mem_nb.mpr ⟨C.choice_low x hx hv,C.choice_adj x hx v hv⟩
  have hX' : (nb J W x).card ≤ 4 - C.active.card := by
    have hSub : nb J W x ⊆ nb J C.lows x \ C.choice x := by
      intro v hv
      obtain ⟨hvW,hAdj⟩ := mem_nb.mp hv
      exact mem_sdiff.mpr ⟨mem_nb.mpr ⟨hW hvW,hAdj⟩,(mem_sdiff.mp hvW).2⟩
    have hCard := card_le_card hSub
    rw [card_sdiff_of_subset hOwn,hX,C.choice_card x hx] at hCard
    omega
  have hA (A : Finset V) (hA : A ∈ C.reserved) : (nb J W (C.designated A)).card ≤ 1 := by
    have hN := C.low_contacts_of_high hCrit hMax (C.reserved_subset hA) (C.designated_mem A hA)
    have hT : C.triangle A ⊆ nb J C.lows (C.designated A) := fun v hv =>
      mem_nb.mpr ⟨C.triangle_low A hA hv,C.triangle_adj A hA v hv⟩
    have hSub : nb J W (C.designated A) ⊆ nb J C.lows (C.designated A) \ C.triangle A := by
      intro v hv
      obtain ⟨hvW,hAdj⟩ := mem_nb.mp hv
      refine mem_sdiff.mpr ⟨mem_nb.mpr ⟨hW hvW,hAdj⟩,?_⟩
      intro hvT
      exact (mem_sdiff.mp ((mem_sdiff.mp hvW).1)).2 (mem_biUnion.mpr ⟨A,hA,hvT⟩)
    have hCard := card_le_card hSub
    rw [card_sdiff_of_subset hT,hN,C.triangle_card A hA,C.reserved_pair A hA] at hCard
    exact hCard
  have hD : (C.reserved.biUnion (fun A => nb J W (C.designated A))).card ≤ C.reserved.card := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ C.reserved, (1 : ℕ) := sum_le_sum hA
      _ = _ := by simp
  have hU := card_union_le (nb J W x) (C.reserved.biUnion (fun A => nb J W (C.designated A)))
  change (nb J W x ∪ C.reserved.biUnion (fun A => nb J W (C.designated A))).card ≤ 3
  omega


lemma matching_at_most_one_edge {U P : Finset V} (hPU : P ⊆ U) (hP : P.card ≤ 3)
    (hMatch : ∀ v ∈ U, (nb J U v).card ≤ 1) :
    ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P,
      J.Adj a b → J.Adj c d → ({a,b} : Finset V) = {c,d} := by
  classical
  have unique {a b c : V} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
      (hab : J.Adj a b) (hac : J.Adj a c) : b = c := by
    by_contra hn
    have hSub : {b,c} ⊆ nb J U a := by simp [insert_subset_iff,mem_nb,hb,hc,hab,hac]
    have hCard := card_le_card hSub
    rw [card_pair hn] at hCard
    have := hMatch a ha
    omega
  intro a ha b hb c hc d hd hab hcd
  by_cases hAC : a = c
  · subst c
    rw [unique (hPU ha) (hPU hb) (hPU hd) hab hcd]
  by_cases hAD : a = d
  · subst d
    rw [unique (hPU ha) (hPU hb) (hPU hc) hab hcd.symm,pair_comm]
  by_cases hBC : b = c
  · subst c
    rw [unique (hPU hb) (hPU ha) (hPU hd) hab.symm hcd,pair_comm]
  by_cases hBD : b = d
  · subst d
    rw [unique (hPU hb) (hPU ha) (hPU hc) hab.symm hcd.symm]
  have hSub : {a,b,c,d} ⊆ P := by simp [insert_subset_iff,ha,hb,hc,hd]
  have hCard := card_le_card hSub
  rw [card_insert_of_notMem (by simp [hab.ne,hAC,hAD]),card_insert_of_notMem (by simp [hBC,hBD]),
    card_pair hcd.ne] at hCard
  omega


def SingleTriangle (A : Finset V) : Prop :=
  ∀ B ∈ C.reserved, C.triangle B = C.triangle A → B = A

private def triangleDeficit (A : Finset V) : Nat :=
  4 - ∑ u ∈ C.triangle A, C.occurrenceScore u

private lemma sum_triangle_deficit (hDef : 2 * C.reserved.card - C.doubled.card ≤ 1) :
    (∑ A ∈ C.reserved, C.triangleDeficit A) ≤ 2 := by
  obtain ⟨hSum,hEach⟩ := C.occurrence_score_bounds
  have hEq :
      (∑ A ∈ C.reserved, (C.triangleDeficit A + ∑ u ∈ C.triangle A, C.occurrenceScore u)) =
        ∑ _ ∈ C.reserved, 4 := by
    apply sum_congr rfl
    intro A hA
    unfold triangleDeficit
    have := hEach A hA
    omega
  rw [sum_add_distrib,hSum,sum_const,nsmul_eq_mul,Nat.cast_id] at hEq
  omega

private lemma single_triangle_deficit {A : Finset V} (hA : A ∈ C.reserved)
    (hSingle : C.SingleTriangle A) :
    C.triangleDeficit A = 4 - 2 * (C.triangle A ∩ C.chosen).card := by
  classical
  have hOwner (u : V) (hu : u ∈ C.triangle A) : C.triangleOwners u = {A} := by
    ext B
    rw [mem_singleton]
    constructor
    · intro hB
      obtain ⟨hBR,huB⟩ := mem_filter.mp hB
      by_cases he : B = A
      · exact he
      · exact hSingle B hBR (C.reserved_triangles_intersect hBR hA he
          ⟨u,mem_inter.mpr ⟨huB,hu⟩⟩)
    · rintro rfl
      exact mem_filter.mpr ⟨hA,hu⟩
  unfold triangleDeficit
  have hSum : (∑ u ∈ C.triangle A, C.occurrenceScore u) =
      ∑ u ∈ C.triangle A, if u ∈ C.chosen then 2 else 0 := by
    apply sum_congr rfl
    intro u hu
    by_cases h : u ∈ C.chosen <;> simp [occurrenceScore,multiplicity,hOwner u hu,h]
  rw [hSum,← sum_filter]
  have hF : (C.triangle A).filter (fun u => u ∈ C.chosen) = C.triangle A ∩ C.chosen := by
    ext u
    simp
  rw [hF,sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm]

lemma single_triangle_meets_choice (hDef : 2 * C.reserved.card - C.doubled.card ≤ 1)
    {A : Finset V} (hA : A ∈ C.reserved) (hSingle : C.SingleTriangle A) :
    (C.triangle A ∩ C.chosen).Nonempty := by
  have hLe : C.triangleDeficit A ≤ (∑ B ∈ C.reserved, C.triangleDeficit B) := by
    simpa using sum_le_sum_of_subset_of_nonneg (singleton_subset_iff.mpr hA)
      (f := C.triangleDeficit) (fun _ _ _ => Nat.zero_le _)
  have h := hLe.trans (C.sum_triangle_deficit hDef)
  rw [C.single_triangle_deficit hA hSingle] at h
  exact card_pos.mp (by omega)

lemma two_single_triangles_meet_three (hDef : 2 * C.reserved.card - C.doubled.card ≤ 1)
    {A B : Finset V} (hA : A ∈ C.reserved) (hB : B ∈ C.reserved) (hAB : A ≠ B)
    (hSingleA : C.SingleTriangle A) (hSingleB : C.SingleTriangle B) :
    3 ≤ (C.triangle A ∩ C.chosen).card + (C.triangle B ∩ C.chosen).card := by
  classical
  have hLe : (∑ D ∈ ({A,B} : Finset (Finset V)), C.triangleDeficit D) ≤
      ∑ D ∈ C.reserved, C.triangleDeficit D :=
    sum_le_sum_of_subset_of_nonneg (by simp [insert_subset_iff,hA,hB]) (fun _ _ _ => Nat.zero_le _)
  have h := hLe.trans (C.sum_triangle_deficit hDef)
  rw [sum_insert (by simpa using hAB),sum_singleton,
    C.single_triangle_deficit hA hSingleA,C.single_triangle_deficit hB hSingleB] at h
  have hA2 := C.triangle_choice_overlap_le_two hA
  have hB2 := C.triangle_choice_overlap_le_two hB
  change (C.triangle A ∩ C.chosen).card ≤ 2 at hA2
  change (C.triangle B ∩ C.chosen).card ≤ 2 at hB2
  omega


private lemma reserved_triangles_disjoint {A B : Finset V} (hA : A ∈ C.reserved)
    (hB : B ∈ C.reserved) (hne : C.triangle A ≠ C.triangle B) :
    Disjoint (C.triangle A) (C.triangle B) := by
  apply disjoint_left.mpr
  intro v hv h
  exact hne (C.reserved_triangles_intersect hA hB
    (fun he => hne (congrArg C.triangle he)) ⟨v,mem_inter.mpr ⟨hv,h⟩⟩)

private lemma repeated_triangle_has_no_low_exit {A B : Finset V}
    (hA : A ∈ C.reserved) (hB : B ∈ C.reserved) (hAB : A ≠ B)
    (hEq : C.triangle A = C.triangle B) :
    Anticomplete J (C.triangle A) (C.lows \ C.triangle A) := by
  intro u hu v hv hadj
  have hDA := C.high_of_component (C.reserved_subset hA) (C.designated_mem A hA)
  have hDB := C.high_of_component (C.reserved_subset hB) (C.designated_mem B hB)
  have hAB' : C.designated A ≠ C.designated B := fun he =>
    disjoint_left.mp (C.separate A (C.reserved_subset hA) B (C.reserved_subset hB) hAB).1
      (C.designated_mem A hA) (he.symm ▸ C.designated_mem B hB)
  have out {w : V} (hw : w ∈ S ∧ (nb J S w).card = 5) : w ∈ S \ C.triangle A := by
    refine mem_sdiff.mpr ⟨hw.1,?_⟩
    intro h
    have := (mem_filter.mp (C.triangle_low A hA h)).2
    have := hw.2
    omega
  have hSat := l82_triangle_neighbor_saturation
    ((C.triangle_low A hA).trans (filter_subset _ _)) (C.triangle_clique A hA)
    (C.triangle_card A hA) hu (mem_filter.mp (C.triangle_low A hA hu)).2 (out hDA) (out hDB) hAB'
    (C.triangle_adj A hA u hu).symm (C.triangle_adj B hB u (hEq ▸ hu)).symm
  have hvN : v ∈ nb J S u := mem_nb.mpr ⟨(mem_filter.mp (mem_sdiff.mp hv).1).1,hadj⟩
  rw [hSat] at hvN
  rcases mem_union.mp hvN with h | h
  · have hLow := (mem_filter.mp (mem_sdiff.mp hv).1).2
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl
    · have := hDA.2
      omega
    · have := hDB.2
      omega
  · exact (mem_sdiff.mp hv).2 (mem_of_mem_erase h)

lemma distinct_triangles_anticomplete (hDef : 2 * C.reserved.card - C.doubled.card ≤ 1)
    {A B : Finset V} (hA : A ∈ C.reserved) (hB : B ∈ C.reserved)
    (hNe : C.triangle A ≠ C.triangle B) : Anticomplete J (C.triangle A) (C.triangle B) := by
  classical
  have hDisj := C.reserved_triangles_disjoint hA hB hNe
  have hAB : A ≠ B := fun he => hNe (congrArg C.triangle he)
  intro a ha b hb hAdj
  by_cases hAS : C.SingleTriangle A
  · by_cases hBS : C.SingleTriangle B
    · obtain ⟨u,hu⟩ := C.single_triangle_meets_choice hDef hA hAS
      obtain ⟨v,hv⟩ := C.single_triangle_meets_choice hDef hB hBS
      obtain ⟨x,hx,hux⟩ := mem_biUnion.mp (mem_inter.mp hu).2
      obtain ⟨y,hy,hvy⟩ := mem_biUnion.mp (mem_inter.mp hv).2
      have hW (D : Finset V) (hD : D ∈ C.reserved) (z : V) (hz : z ∈ C.triangle D) :
          z ∈ C.decorated := mem_union_right _ (mem_biUnion.mpr ⟨D,hD,hz⟩)
      let K := J.induce (C.decorated : Set V)
      have inside (D : Finset V) (hD : D ∈ C.reserved) (p q : V)
          (hp : p ∈ C.triangle D) (hq : q ∈ C.triangle D) :
          K.Reachable ⟨p,hW D hD p hp⟩ ⟨q,hW D hD q hq⟩ := by
        by_cases he : p = q
        · subst q
          exact SimpleGraph.Reachable.rfl
        · have h : K.Adj ⟨p,hW D hD p hp⟩ ⟨q,hW D hD q hq⟩ :=
            C.triangle_clique D hD p hp q hq he
          exact h.reachable
      have hBridge : K.Adj ⟨a,hW A hA a ha⟩ ⟨b,hW B hB b hb⟩ := hAdj
      have hMove : K.Reachable ⟨u,hW A hA u (mem_inter.mp hu).1⟩
          ⟨v,hW B hB v (mem_inter.mp hv).1⟩ :=
        (inside A hA u a (mem_inter.mp hu).1 ha).trans
          (hBridge.reachable.trans
            (inside B hB b v hb (mem_inter.mp hv).1))
      have he := C.components_respect x hx y hy u _ v _ hux hvy hMove
      have hSub (D : Finset V) (hD : D ∈ C.reserved) {z : V} (hz : z ∈ C.triangle D)
          (hzX : z ∈ C.choice x) : C.triangle D ∩ C.chosen ⊆ C.choice x := by
        intro w hw
        obtain ⟨r,hr,hwr⟩ := mem_biUnion.mp (mem_inter.mp hw).2
        have he' := C.triangle_respects_choices hD hx hr ⟨z,mem_inter.mpr ⟨hzX,hz⟩⟩
          ⟨w,mem_inter.mpr ⟨hwr,(mem_inter.mp hw).1⟩⟩
        exact he'.symm ▸ hwr
      have hUnion := union_subset (hSub A hA (mem_inter.mp hu).1 hux)
        (hSub B hB (mem_inter.mp hv).1 (he.symm ▸ hvy))
      have hCard := card_le_card hUnion
      rw [card_union_of_disjoint (hDisj.mono inter_subset_left inter_subset_left),C.choice_card x hx] at hCard
      have := C.two_single_triangles_meet_three hDef hA hB hAB hAS hBS
      omega
    · unfold SingleTriangle at hBS
      push Not at hBS
      obtain ⟨D,hD,hEq,hDiff⟩ := hBS
      exact C.repeated_triangle_has_no_low_exit hB hD hDiff.symm hEq.symm b hb a
        (mem_sdiff.mpr ⟨C.triangle_low A hA ha,fun h => disjoint_left.mp hDisj ha h⟩) hAdj.symm
  · unfold SingleTriangle at hAS
    push Not at hAS
    obtain ⟨D,hD,hEq,hDiff⟩ := hAS
    exact C.repeated_triangle_has_no_low_exit hA hD hDiff.symm hEq.symm a ha b
      (mem_sdiff.mpr ⟨C.triangle_low B hB hb,fun h => disjoint_left.mp hDisj h hb⟩) hAdj

end LowChoiceData
end BK

namespace BK

variable [HasOreCatalog]
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}

namespace LowChoiceData
variable (C : LowChoiceData J S)

private lemma active_component (h : C.active.card = 3 ∨ C.active.card = 4) :
    C.active ∈ C.components :=
  (mem_sdiff.mp (mem_filter.mp (C.active_clique_component h)).1).1

private lemma high_info {v : V} (hv : v ∈ C.highVertices) :
    v ∈ S ∧ (nb J S v).card = 5 := by
  obtain ⟨A,hA,h⟩ := mem_biUnion.mp hv
  exact C.high_of_component hA h

private lemma high_not_low {v : V} (hv : v ∈ C.highVertices) : v ∉ C.lows := by
  intro h
  have := (mem_filter.mp h).2
  have := (C.high_info hv).2
  omega

private lemma touching_bound (hCrit : Critical4 J S)
    (hMax : ∀ v ∈ S, (nb J S v).card ≤ 5)
    (hGap : C.lows.card ≤ C.highVertices.card + 2) : C.reserved.card ≤ 3 := by
  obtain ⟨t,ht,hi,_⟩ := C.independent_count_for_l82 hCrit hMax hGap
  have hp := C.high_partition_card
  have hc := C.low_occurrence_count
  have hd := C.doubled_count_le
  have hl := card_le_card (filter_subset (fun v => C.multiplicity v = 2) C.lows)
  change C.doubled.card ≤ C.lows.card at hl
  omega

private lemma triangle_subset (A : Finset V) (hA : A ∈ C.reserved) :
    C.triangle A ⊆ C.lows := C.triangle_low A hA

private lemma select_colors (hCrit : Critical4 J S)
    (hMax : ∀ v ∈ S, (nb J S v).card ≤ 5)
    (hGap : C.lows.card ≤ C.highVertices.card + 2)
    (hOmit : C.omitted = ∅)
    (hSizes : (C.active.card = 3 ∧ C.reserved.card ≤ 1) ∨ C.active.card = 4) :
    ∃ x ∈ C.active, ∃ y ∈ C.active, x ≠ y ∧
      (∀ A ∈ C.reserved, Disjoint (C.choice y) (C.triangle A)) ∧
      (∀ A ∈ C.reserved, ∀ z ∈ C.active, C.active.card = 3 →
        (C.choice z ∩ C.triangle A).Nonempty → z = x) ∧
      (∀ z ∈ C.active, ∀ u ∈ C.outsideTriangles, ∀ v ∈ C.outsideTriangles,
        u ∈ C.choice z → v ∈ C.choice z → J.Adj u v → z ≠ x → z ≠ y →
        ∃ w ∈ ({u,v} : Finset V), ¬ J.Adj w x ∧
          ∀ A ∈ C.reserved, ¬ J.Adj w (C.designated A)) := by
  classical
  have hs := hSizes.imp And.left id
  have hb : C.reserved.card ≤ C.active.card - 1 := by
    have := C.touching_bound hCrit hMax hGap
    rcases hSizes with h | h <;> omega
  have hn : C.active.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx,hPick⟩ : ∃ x ∈ C.active,
      (∃ z ∈ C.active, ∃ A ∈ C.reserved, (C.choice z ∩ C.triangle A).Nonempty) →
      ∃ A ∈ C.reserved, (C.choice x ∩ C.triangle A).Nonempty := by
    by_cases h : ∃ z ∈ C.active, ∃ A ∈ C.reserved, (C.choice z ∩ C.triangle A).Nonempty
    · obtain ⟨z,hz,h⟩ := h
      exact ⟨z,hz,fun _ => h⟩
    · obtain ⟨z,hz⟩ := hn
      exact ⟨z,hz,fun he => (h he).elim⟩
  refine ⟨x,hx,?_⟩
  have hThree (A : Finset V) (hA : A ∈ C.reserved) (z : V) (hz : z ∈ C.active)
      (h3 : C.active.card = 3) (hm : (C.choice z ∩ C.triangle A).Nonempty) : z = x := by
    obtain ⟨B,hB,hmB⟩ := hPick ⟨z,hz,A,hA,hm⟩
    have hLe : C.reserved.card ≤ 1 := by rcases hSizes with h | h <;> omega
    have he : A = B := by
      by_contra hne
      have hCard := card_le_card (show ({A,B} : Finset (Finset V)) ⊆ C.reserved by
        simp [insert_subset_iff,hA,hB])
      rw [card_pair hne] at hCard
      omega
    exact C.triangle_respects_choices hA hz hx hm (he.symm ▸ hmB)
  let W := C.outsideTriangles \ C.choice x
  let P := nb J W x ∪ C.reserved.biUnion (fun A => nb J W (C.designated A))
  have hP : P.card ≤ 3 := C.color_one_contacts hCrit hMax hs hb hx
  have hPU : P ⊆ C.outsideTriangles := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact (mem_sdiff.mp (mem_nb.mp h).1).1
    · obtain ⟨A,_,h⟩ := mem_biUnion.mp h
      exact (mem_sdiff.mp (mem_nb.mp h).1).1
  have hAvailable {z w : V} (hz : z ∈ C.active) (hw : w ∈ C.outsideTriangles)
      (hwz : w ∈ C.choice z) (hne : z ≠ x) :
      w ∉ P → ¬ J.Adj w x ∧ ∀ A ∈ C.reserved, ¬ J.Adj w (C.designated A) := by
    have hwW : w ∈ W := mem_sdiff.mpr ⟨hw,fun hwx => disjoint_left.mp
      (C.choice_disjoint hz hx hne) hwz hwx⟩
    intro h
    exact ⟨fun hadj => h (mem_union_left _ (mem_nb.mpr ⟨hwW,hadj.symm⟩)),
      fun A hA hadj => h (mem_union_right _ (mem_biUnion.mpr ⟨A,hA,mem_nb.mpr ⟨hwW,hadj.symm⟩⟩))⟩
  have hOff (y : V) (hy : y ∈ C.active) (u v : V) (hu : u ∈ C.outsideTriangles)
      (hv : v ∈ C.outsideTriangles) (huy : u ∈ C.choice y) (hvy : v ∈ C.choice y)
      (hne : u ≠ v) : ∀ A ∈ C.reserved, Disjoint (C.choice y) (C.triangle A) := by
    have he : C.choice y = {u,v} := (eq_of_subset_of_card_le
      (show ({u,v} : Finset V) ⊆ C.choice y by simp [insert_subset_iff,huy,hvy])
      (by rw [C.choice_card y hy,card_pair hne])).symm
    intro A hA
    rw [he]
    apply disjoint_left.mpr
    intro w hw hwA
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact (mem_sdiff.mp hu).2 (mem_biUnion.mpr ⟨A,hA,hwA⟩)
    · exact (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨A,hA,hwA⟩)
  by_cases hEdge : ∃ u ∈ P, ∃ v ∈ P, J.Adj u v
  · obtain ⟨a,ha,b,hbP,hab⟩ := hEdge
    obtain ⟨y,hy,hay⟩ := mem_biUnion.mp (C.outside_chosen hOmit (hPU ha))
    obtain ⟨r,hr,hbr⟩ := mem_biUnion.mp (C.outside_chosen hOmit (hPU hbP))
    have he := C.outside_edge_same_owner hOmit (hPU ha) (hPU hbP) hy hr hay hbr hab
    have hyx : y ≠ x := by
      intro he
      have hax : a ∈ W := by
        rcases mem_union.mp ha with h | h
        · exact (mem_nb.mp h).1
        · obtain ⟨A,_,h⟩ := mem_biUnion.mp h
          exact (mem_nb.mp h).1
      exact (mem_sdiff.mp hax).2 (he ▸ hay)
    refine ⟨y,hy,hyx.symm,hOff y hy a b (hPU ha) (hPU hbP) hay (he.symm ▸ hbr) hab.ne, hThree,?_⟩
    intro z hz u hu v hv huz hvz huv hzx hzy
    by_cases huP : u ∈ P
    · have hvP : v ∉ P := by
        intro hvP
        have he' := matching_at_most_one_edge hPU hP (C.outside_is_matching hOmit)
          u huP v hvP a ha b hbP huv hab
        have hua : u ∈ ({a,b} : Finset V) := he' ▸ mem_insert_self _ _
        simp only [mem_insert,mem_singleton] at hua
        have huy : u ∈ C.choice y := hua.elim (fun e => e.symm ▸ hay)
          (fun e => e.symm ▸ (he.symm ▸ hbr))
        exact disjoint_left.mp (C.choice_disjoint hz hy hzy) huz huy
      exact ⟨v,by simp,hAvailable hz hv hvz hzx hvP⟩
    · exact ⟨u,by simp,hAvailable hz hu huz hzx huP⟩
  · obtain ⟨y,hy,hNo⟩ : ∃ y ∈ C.active.erase x, ∀ A ∈ C.reserved,
        Disjoint (C.choice y) (C.triangle A) := by
      by_cases h : ∃ A ∈ C.reserved, (C.choice x ∩ C.triangle A).Nonempty
      · obtain ⟨A,hA,hm⟩ := h
        obtain ⟨y,hy,hY⟩ := l82_find_untouched_high (A := C.active)
          (D := C.reserved) (C := C.choice) (T := C.triangle) (by omega)
          (fun D hD _ ha _ hb => C.triangle_respects_choices hD ha hb)
        exact ⟨y,mem_erase.mpr ⟨fun he => (not_disjoint_iff_nonempty_inter.mpr hm) (he ▸ hY A hA),hy⟩,hY⟩
      · have hAll : ¬ ∃ z ∈ C.active, ∃ A ∈ C.reserved, (C.choice z ∩ C.triangle A).Nonempty :=
          fun he => h (hPick he)
        obtain ⟨y,hy⟩ : (C.active.erase x).Nonempty := card_pos.mp (by
          rw [card_erase_of_mem hx]; omega)
        exact ⟨y,hy,fun A hA => by
          by_contra hd
          exact hAll ⟨y,mem_of_mem_erase hy,A,hA,not_disjoint_iff_nonempty_inter.mp hd⟩⟩
    obtain ⟨hyx,hy⟩ := mem_erase.mp hy
    refine ⟨y,hy,hyx.symm,hNo,hThree,?_⟩
    intro z hz u hu v hv huz hvz huv hzx _
    by_cases h : u ∈ P
    · exact ⟨v,by simp,hAvailable hz hv hvz hzx (fun h' => hEdge ⟨u,h,v,h',huv⟩)⟩
    · exact ⟨u,by simp,hAvailable hz hu huz hzx h⟩


private lemma extra_low_contacts (hCrit : Critical4 J S)
    (hMax : ∀ v ∈ S, (nb J S v).card ≤ 5)
    (hs : C.active.card = 3 ∨ C.active.card = 4)
    {z : V} (hz : z ∈ C.active) :
    (nb J C.lows z \ C.choice z).card = 4 - C.active.card := by
  have hOwn : C.choice z ⊆ nb J C.lows z :=
    fun v hv => mem_nb.mpr ⟨C.choice_low z hz hv,C.choice_adj z hz v hv⟩
  rw [card_sdiff_of_subset hOwn,C.choice_card z hz,
    C.low_contacts_of_high hCrit hMax (C.active_component hs) hz]
  omega

private lemma list_mem {R : Finset V} (c : V → Fin 4) {v : V} {i : Fin 4} :
    i ∈ (univ \ (nb J R v).image c : Finset (Fin 4)) ↔
      ∀ w ∈ R, J.Adj v w → i ≠ c w := by
  simp only [mem_sdiff,mem_univ,true_and,mem_image,mem_nb,not_exists,not_and]
  exact ⟨fun h w hw ha he => h w ⟨hw,ha⟩ he.symm,
    fun h w hw he => h w hw.1 hw.2 he.symm⟩

private lemma paint_highs (hs : C.active.card = 3 ∨ C.active.card = 4)
    (hCl : Clq J C.active) {x y : V} (hx : x ∈ C.active)
    (hy : y ∈ C.active) (hne : x ≠ y) :
    ∃ c : V → Fin 4, PC J C.highVertices c ∧ c x = 0 ∧ c y = 1 ∧
      (∀ v ∈ C.active, v ≠ x → v ≠ y → 2 ≤ (c v).val) ∧
      (∀ A ∈ C.reserved, c (C.designated A) = 0) ∧
      (∀ v ∉ C.active, c v = 0 ↔ ∃ A ∈ C.reserved, C.designated A = v) ∧
      (∀ v ∉ C.active, (c v).val < 2) ∧
      (C.active.card = 3 → ∀ v, c v ≠ 3) := by
  classical
  let R := (C.active.erase x).erase y
  have hy' : y ∈ C.active.erase x := mem_erase.mpr ⟨hne.symm,hy⟩
  have hR : R.card = C.active.card - 2 := by
    simp only [R,card_erase_of_mem hy',card_erase_of_mem hx]
    omega
  let e : R ≃ Fin R.card := Finset.equivFin R
  let c (v : V) : Fin 4 :=
    if v = x then 0 else if v = y then 1 else
      if h : v ∈ R then ⟨(e ⟨v,h⟩).val + 2,by have := (e ⟨v,h⟩).isLt; omega⟩
      else if ∃ A ∈ C.reserved, C.designated A = v then 0 else 1
  have hMem (v : V) : v ∈ R ↔ v ≠ y ∧ v ≠ x ∧ v ∈ C.active := by simp [R,mem_erase]
  have hcx : c x = 0 := by simp [c]
  have hcy : c y = 1 := by simp [c,hne.symm]
  have hRest (v : V) (hv : v ∈ R) :
      (c v).val = (e ⟨v,hv⟩).val + 2 := by
    obtain ⟨h1,h2,_⟩ := (hMem v).mp hv
    simp [c,h1,h2,hv]
  have hOut (v : V) (hv : v ∉ C.active) :
      c v = if ∃ A ∈ C.reserved, C.designated A = v then 0 else 1 := by
    have h1 : v ≠ x := fun he => hv (he.symm ▸ hx)
    have h2 : v ≠ y := fun he => hv (he.symm ▸ hy)
    have h3 : v ∉ R := fun h => hv ((hMem v).mp h).2.2
    simp [c,h1,h2,h3]
  have hDH (A : Finset V) (hA : A ∈ C.reserved) : C.designated A ∉ C.active :=
    fun h => disjoint_left.mp (C.active_disjoint_reserved hA) h (C.designated_mem A hA)
  have hInj : Set.InjOn c C.active := by
    intro a ha b hb he
    change a ∈ C.active at ha
    change b ∈ C.active at hb
    have hval := congrArg Fin.val he
    by_cases hax : a = x <;> by_cases hay : a = y <;>
      by_cases hbx : b = x <;> by_cases hby : b = y
    all_goals first
      | exact hax.trans hbx.symm
      | exact hay.trans hby.symm
      | exact (hne (hax.symm.trans hay)).elim
      | exact (hne (hbx.symm.trans hby)).elim
      | have hh := hRest a ((hMem a).mpr ⟨hay,hax,ha⟩)
        simp only [hbx,hby,hcx,hcy] at hval
        omega
      | have hh := hRest b ((hMem b).mpr ⟨hby,hbx,hb⟩)
        simp only [hax,hay,hcx,hcy] at hval
        omega
      | rw [hax,hby,hcx,hcy] at he
        contradiction
      | rw [hay,hbx,hcy,hcx] at he
        contradiction
      | have haR := (hMem a).mpr ⟨hay,hax,ha⟩
        have hbR := (hMem b).mpr ⟨hby,hbx,hb⟩
        rw [hRest a haR,hRest b hbR] at hval
        exact congrArg Subtype.val (e.injective (Fin.ext (by omega) : e ⟨a,haR⟩ = e ⟨b,hbR⟩))
  have hZero (v : V) (hv : v ∉ C.active) :
      c v = 0 ↔ ∃ A ∈ C.reserved, C.designated A = v := by
    rw [hOut v hv]
    split_ifs with h <;> simp [h]
  refine ⟨c,?_,hcx,hcy,fun v hv h1 h2 => by
    rw [hRest v ((hMem v).mpr ⟨h2,h1,hv⟩)]; omega,
    fun A hA => (hZero _ (hDH A hA)).mpr ⟨A,hA,rfl⟩,hZero,?_,?_⟩
  · intro a ha b hb hab he
    obtain ⟨A,hA,haA⟩ := mem_biUnion.mp ha
    obtain ⟨B,hB,hbB⟩ := mem_biUnion.mp hb
    change a ∈ A at haA
    change b ∈ B at hbB
    by_cases hAB : A = B
    · subst B
      by_cases hAct : A = C.active
      · subst A
        exact hab.ne (hInj haA hbB he)
      have haN : a ∉ C.active := fun h =>
        disjoint_left.mp (C.separate A hA _ (C.active_component hs) hAct).1 haA h
      have hbN : b ∉ C.active := fun h =>
        disjoint_left.mp (C.separate A hA _ (C.active_component hs) hAct).1 hbB h
      have hBig : 2 ≤ A.card := by
        have hh : ({a,b} : Finset V) ⊆ A := by simp [insert_subset_iff,haA,hbB]
        simpa [card_pair hab.ne] using card_le_card hh
      have hAR : A ∈ C.reserved := by
        by_contra h
        have hAC : A ∈ C.activeComponents := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hA,h⟩,hBig⟩
        exact haN (mem_biUnion.mpr ⟨A,hAC,haA⟩)
      have hDes (v : V) (hv : v ∈ A) :
          (∃ D ∈ C.reserved, C.designated D = v) ↔ C.designated A = v := by
        refine ⟨?_,fun he => ⟨A,hAR,he⟩⟩
        rintro ⟨D,hD,he⟩
        by_cases hDA : D = A
        · simpa [hDA] using he
        · exact (disjoint_left.mp (C.separate D (C.reserved_subset hD) A hA hDA).1
            (C.designated_mem D hD) (he.symm ▸ hv)).elim
      have hPair : A = {a,b} := (eq_of_subset_of_card_le
        (by simp [insert_subset_iff,haA,hbB]) (by rw [C.reserved_pair A hAR,card_pair hab.ne])).symm
      have hD : C.designated A ∈ ({a,b} : Finset V) := by
        simpa only [← hPair] using C.designated_mem A hAR
      simp only [hOut a haN,hOut b hbN,hDes a haA,hDes b hbB] at he
      simp only [mem_insert,mem_singleton] at hD
      rcases hD with h | h
      · simp [h,hab.ne] at he
      · simp [h,hab.ne.symm] at he
    · exact (C.separate A hA B hB hAB).2 a haA b hbB hab
  · intro v hv
    rw [hOut v hv]
    split_ifs <;> decide
  · intro h3 v h
    by_cases hx' : v = x
    · simp [hx',hcx] at h
    by_cases hy' : v = y
    · simp [hy',hcy] at h
    by_cases hv : v ∈ C.active
    · have hvR := (hMem v).mpr ⟨hy',hx',hv⟩
      have he := (e ⟨v,hvR⟩).isLt
      have hval := (hRest v hvR).symm
      rw [h] at hval
      have : (3 : Fin 4).val = 3 := rfl
      omega
    · rw [hOut v hv] at h
      split_ifs at h <;> contradiction


private lemma low_high_cover (hCrit : Critical4 J S) (hMax : ∀ v ∈ S, (nb J S v).card ≤ 5) :
    C.highVertices ∪ C.lows = S := by
  ext v
  rw [mem_union,highVertices,C.components_cover]
  simp only [lows,mem_filter]
  refine ⟨by tauto,fun h => ?_⟩
  have := hCrit.min_degree h
  have := hMax v h
  exact (show (nb J S v).card = 5 ∨ (nb J S v).card = 4 by omega).elim
    (fun he => Or.inl ⟨h,he⟩) (fun he => Or.inr ⟨h,he⟩)

private lemma paint_outside (hCrit : Critical4 J S) (hMax : ∀ v ∈ S, (nb J S v).card ≤ 5)
    (hs : C.active.card = 3 ∨ C.active.card = 4) (hOmit : C.omitted = ∅)
    {x y : V} (hx : x ∈ C.active) (hy : y ∈ C.active) (hne : x ≠ y)
    {c : V → Fin 4} (hcx : c x = 0) (hcy : c y = 1)
    (hRest : ∀ v ∈ C.active, v ≠ x → v ≠ y → 2 ≤ (c v).val)
    (hLow : ∀ v ∉ C.active, (c v).val < 2)
    (hZero : ∀ v ∉ C.active, c v = 0 ↔ ∃ A ∈ C.reserved, C.designated A = v)
    (h3 : C.active.card = 3 → ∀ v, c v ≠ 3)
    (hFree : ∀ z ∈ C.active, ∀ u ∈ C.outsideTriangles, ∀ v ∈ C.outsideTriangles,
        u ∈ C.choice z → v ∈ C.choice z → J.Adj u v → z ≠ x → z ≠ y →
        ∃ w ∈ ({u,v} : Finset V), ¬ J.Adj w x ∧
          ∀ A ∈ C.reserved, ¬ J.Adj w (C.designated A)) :
    ∃ d : V → Fin 4, PC J C.outsideTriangles d ∧
      ∀ u ∈ C.outsideTriangles, ∀ v ∈ C.highVertices, J.Adj u v → d u ≠ c v := by
  classical
  let L (v : V) : Finset (Fin 4) := univ \ (nb J C.highVertices v).image c
  have hMem (u : V) (i : Fin 4) :
      i ∈ L u ↔ ∀ v ∈ C.highVertices, J.Adj u v → i ≠ c v := list_mem c
  have hAdj4 {u z : V} (hu : u ∈ C.lows) (hz : z ∈ C.active)
      (ha : J.Adj u z) (h4 : C.active.card = 4) : u ∈ C.choice z := by
    by_contra hn
    have hm : u ∈ nb J C.lows z \ C.choice z := mem_sdiff.mpr ⟨mem_nb.mpr ⟨hu,ha.symm⟩,hn⟩
    have hh := card_pos.mpr ⟨u,hm⟩
    rw [C.extra_low_contacts hCrit hMax hs hz,h4] at hh
    omega
  have hSafe4 {u z : V} (hu : u ∈ C.outsideTriangles) (hz : z ∈ C.active)
      (hc : u ∈ C.choice z) (h4 : C.active.card = 4)
      (i : Fin 4) (hi : 2 ≤ i.val) (hne : i ≠ c z) : i ∈ L u := by
    apply (hMem u i).mpr
    intro w _ hw he
    by_cases hwA : w ∈ C.active
    · have hm := hAdj4 (mem_sdiff.mp hu).1 hwA hw h4
      by_cases hW : w = z
      · exact hne (he.trans (congrArg c hW))
      · exact disjoint_left.mp (C.choice_disjoint hwA hz hW) hm hc
    · have hh := hLow w hwA
      rw [← he] at hh
      omega
  have hSafe3 (h : C.active.card = 3) (u : V) : 3 ∈ L u :=
    (hMem u 3).mpr (fun w _ _ he => h3 h w he.symm)
  have hTwo {u v : V} {i k : Fin 4} (hi : i ∈ L u ∪ L v) (hk : k ∈ L u ∪ L v)
      (hn : i ≠ k) : 2 ≤ (L u ∪ L v).card := by
    simpa [card_pair hn] using card_le_card
      (show ({i,k} : Finset (Fin 4)) ⊆ L u ∪ L v by simp [insert_subset_iff,hi,hk])
  have hNZ (u : V) (hu : u ∈ C.outsideTriangles) : (L u).Nonempty := by
    obtain ⟨z,hz,huz⟩ := mem_biUnion.mp (C.outside_chosen hOmit hu)
    rcases hs with h | h
    · exact ⟨3,hSafe3 h u⟩
    · by_cases he : (2 : Fin 4) = c z
      · exact ⟨3,hSafe4 hu hz huz h 3 (by decide) (by rw [← he]; decide)⟩
      · exact ⟨2,hSafe4 hu hz huz h 2 (by decide) he⟩
  have hPair (u : V) (hu : u ∈ C.outsideTriangles) (v : V)
      (hv : v ∈ C.outsideTriangles) (hadj : J.Adj u v) : 2 ≤ (L u ∪ L v).card := by
    obtain ⟨z,hz,huz⟩ := mem_biUnion.mp (C.outside_chosen hOmit hu)
    obtain ⟨r,hr,hvr⟩ := mem_biUnion.mp (C.outside_chosen hOmit hv)
    have hvz := (C.outside_edge_same_owner hOmit hu hv hz hr huz hvr hadj).symm ▸ hvr
    by_cases he : z = x ∨ z = y
    · have hcz : (c z).val < 2 := by rcases he with rfl | rfl <;> simp [hcx,hcy]
      rcases hs with h | h
      · have hAvail (w : V) :
            (∀ k ∈ (C.active.erase x).erase y, ¬ J.Adj w k) → 2 ∈ L w := by
          intro hw
          apply (hMem w 2).mpr
          intro k _ hk he
          by_cases hkX : k = x
          · simp [hkX,hcx] at he
          by_cases hkY : k = y
          · simp [hkY,hcy] at he
          by_cases hkA : k ∈ C.active
          · exact hw k (by simp [hkY,hkX,hkA]) hk
          · have hh := hLow k hkA
            rw [← he] at hh
            contradiction
        let R := (C.active.erase x).erase y
        have hR : R.card ≤ 1 := by
          rw [show R.card = C.active.card - 1 - 1 by
            exact (card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hy⟩)).trans
              (congrArg (fun n : Nat => n - 1) (card_erase_of_mem hx))]
          omega
        have hEither : (∀ k ∈ R, ¬ J.Adj u k) ∨ (∀ k ∈ R, ¬ J.Adj v k) := by
          by_contra hn
          push Not at hn
          obtain ⟨⟨a,ha,hua⟩,b,hb,hvb⟩ := hn
          have hab : a = b := by
            by_contra hne'
            have hh := card_le_card (show ({a,b} : Finset V) ⊆ R by simp [insert_subset_iff,ha,hb])
            rw [card_pair hne'] at hh
            omega
          subst b
          have haX := (mem_erase.mp (mem_of_mem_erase ha)).1
          have haY := (mem_erase.mp ha).1
          have haA := mem_of_mem_erase (mem_of_mem_erase ha)
          have haZ : a ≠ z := fun hh => he.elim (fun h => haX (hh.trans h)) (fun h => haY (hh.trans h))
          have hExtra (w : V) (hw : w ∈ C.outsideTriangles) (hwz : w ∈ C.choice z)
              (hwA : J.Adj w a) : w ∈ nb J C.lows a \ C.choice a :=
            mem_sdiff.mpr ⟨mem_nb.mpr ⟨(mem_sdiff.mp hw).1,hwA.symm⟩,
              fun hh => disjoint_left.mp (C.choice_disjoint haA hz haZ) hh hwz⟩
          have hh := card_le_card (show ({u,v} : Finset V) ⊆ nb J C.lows a \ C.choice a by
            simp [insert_subset_iff,hExtra u hu huz hua,hExtra v hv hvz hvb])
          rw [C.extra_low_contacts hCrit hMax (Or.inl h) haA,h,card_pair hadj.ne] at hh
          omega
        exact hTwo (hEither.elim (fun hh => mem_union_left _ (hAvail u hh))
          (fun hh => mem_union_right _ (hAvail v hh))) (mem_union_left _ (hSafe3 h u)) (by decide)
      · have hf (i : Fin 4) (hi : 2 ≤ i.val) : i ≠ c z := fun e => by rw [e] at hi; omega
        exact hTwo (mem_union_left _ (hSafe4 hu hz huz h 2 (by decide) (hf _ (by decide))))
          (mem_union_left _ (hSafe4 hu hz huz h 3 (by decide) (hf _ (by decide)))) (by decide)
    · push Not at he
      obtain ⟨w,hw,hwx,hwA⟩ := hFree z hz u hu v hv huz hvz hadj he.1 he.2
      have hZeroW : 0 ∈ L w := by
        apply (hMem w 0).mpr
        intro a _ ha hh
        by_cases haA : a ∈ C.active
        · by_cases haX : a = x
          · exact hwx (haX ▸ ha)
          by_cases haY : a = y
          · simp [haY,hcy] at hh
          have hh' := hRest a haA haX haY
          rw [← hh] at hh'
          contradiction
        · obtain ⟨A,hA,hDA⟩ := (hZero a haA).mp hh.symm
          exact hwA A hA (hDA.symm ▸ ha)
      have hwM : 0 ∈ L u ∪ L v := by
        simp only [mem_insert,mem_singleton] at hw
        exact hw.elim (fun e => mem_union_left _ (e ▸ hZeroW))
          (fun e => mem_union_right _ (e ▸ hZeroW))
      rcases hs with h | h
      · exact hTwo hwM (mem_union_left _ (hSafe3 h u)) (by decide)
      · by_cases he : (2 : Fin 4) = c z
        · exact hTwo hwM (mem_union_left _ (hSafe4 hu hz huz h 3 (by decide)
            (by rw [← he]; decide))) (by decide)
        · exact hTwo hwM (mem_union_left _ (hSafe4 hu hz huz h 2 (by decide) he)) (by decide)
  obtain ⟨d,hd,hdL⟩ := l82_matching_lists C.outsideTriangles L
    (C.outside_is_matching hOmit) hNZ hPair
  exact ⟨d,hd,fun u hu => (hMem u (d u)).mp (hdL u hu)⟩


/-- Lemma 8.2. The reserved triangles and separated choices force a four-coloring. -/
theorem l82 (hCrit : Critical4 J S) (hMax : ∀ v ∈ S, (nb J S v).card ≤ 5)
    (hGap : C.lows.card ≤ C.highVertices.card + 2) : False := by
  classical
  obtain ⟨hCl,hOmit,hDef,hSizes⟩ := C.counting_reduction hCrit hMax hGap
  have hs := hSizes.imp And.left id
  obtain ⟨x,hx,y,hy,hne,hyOff,hX3,hFree⟩ := C.select_colors hCrit hMax hGap hOmit hSizes
  obtain ⟨c,hc,hcx,hcy,hRest,hDes,hZero,hSmall,h3⟩ := C.paint_highs hs hCl hx hy hne
  obtain ⟨d,hd,hCross⟩ := C.paint_outside hCrit hMax hs hOmit hx hy hne
    hcx hcy hRest hSmall hZero h3 hFree
  let U := C.outsideTriangles
  let R := C.highVertices ∪ U
  let P := C.reserved.image C.triangle
  let e (v : V) := if v ∈ C.highVertices then c v else d v
  let L (v : V) : Finset (Fin 4) := univ \ (nb J R v).image e
  have hUT : ∀ v ∈ U, v ∈ C.lows := fun _ hv => (mem_sdiff.mp hv).1
  have hHigh (v : V) (hv : v ∈ C.highVertices) : e v = c v := if_pos hv
  have hLow (v : V) (hv : v ∈ U) : e v = d v :=
    if_neg (fun h => C.high_not_low h (hUT v hv))
  have hMem (u : V) (i : Fin 4) : i ∈ L u ↔ ∀ v ∈ R, J.Adj u v → i ≠ e v := list_mem e
  have hTriangles : P.biUnion id = C.reserved.biUnion C.triangle := by
    ext v
    simp only [P,mem_biUnion,mem_image,id_eq]
    constructor
    · rintro ⟨_,⟨A,hA,rfl⟩,hv⟩
      exact ⟨A,hA,hv⟩
    · rintro ⟨A,hA,hv⟩
      exact ⟨_,⟨A,hA,rfl⟩,hv⟩
  have hCover : R ∪ P.biUnion id = S := by
    rw [hTriangles,show R = C.highVertices ∪ (C.lows \ C.reserved.biUnion C.triangle) from rfl,
      union_assoc,sdiff_union_of_subset, C.low_high_cover hCrit hMax]
    exact fun _ hv => by obtain ⟨A,hA,hv⟩ := mem_biUnion.mp hv; exact C.triangle_subset A hA hv
  have hDis : Disjoint R (P.biUnion id) := by
    rw [hTriangles]
    apply disjoint_left.mpr
    intro v hv h
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨A,hA,hvT⟩ := mem_biUnion.mp h
      exact C.high_not_low hv (C.triangle_subset A hA hvT)
    · exact (mem_sdiff.mp hv).2 h
  have he : PC J R e := by
    intro a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · rw [hHigh a ha,hHigh b hb]
      exact hc a ha b hb hab
    · rw [hHigh a ha,hLow b hb]
      exact (hCross b hb a ha hab.symm).symm
    · rw [hLow a ha,hHigh b hb]
      exact hCross a ha b hb hab
    · rw [hLow a ha,hLow b hb]
      exact hd a ha b hb hab
  have hApart : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B ∧ Anticomplete J A B := by
    intro A ha B hb hne
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
    refine ⟨disjoint_left.mpr fun u hu hv => hne (C.reserved_triangles_intersect hA hB
      (fun he => hne (congrArg C.triangle he)) ⟨u,mem_inter.mpr ⟨hu,hv⟩⟩),
      C.distinct_triangles_anticomplete hDef hA hB hne⟩
  have hList (v : V) : (L v).card = 4 - ((nb J R v).image e).card := by
    change (univ \ (nb J R v).image e).card = _
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    rfl
  have hSize (A : Finset V) (hA : A ∈ C.reserved) (v : V) (hv : v ∈ C.triangle A) :
      2 ≤ (L v).card := by
    have hSub : nb J R v ⊆ nb J S v \ (C.triangle A).erase v := by
      intro w hw
      obtain ⟨hw,hadj⟩ := mem_nb.mp hw
      have hwS : w ∈ S := hCover ▸ mem_union_left _ hw
      refine mem_sdiff.mpr ⟨mem_nb.mpr ⟨hwS,hadj⟩,fun h => ?_⟩
      exact disjoint_left.mp hDis hw (hTriangles.symm ▸ mem_biUnion.mpr ⟨A,hA,mem_of_mem_erase h⟩)
    have hIn : (C.triangle A).erase v ⊆ nb J S v := fun w hw => mem_nb.mpr
      ⟨(mem_filter.mp (C.triangle_subset A hA (mem_of_mem_erase hw))).1,
        C.triangle_clique A hA v hv w (mem_of_mem_erase hw) (mem_erase.mp hw).1.symm⟩
    have hDeg := (mem_filter.mp (C.triangle_subset A hA hv)).2
    have hCount := card_le_card hSub
    rw [card_sdiff_of_subset hIn,hDeg,card_erase_of_mem hv,C.triangle_card A hA] at hCount
    rw [hList v]
    have hi := card_image_le (f := e) (s := nb J R v)
    omega
  have hAH (v : V) (hv : v ∈ C.active) : v ∈ C.highVertices :=
    mem_biUnion.mpr ⟨C.active,C.active_component hs,hv⟩
  have hDH (A : Finset V) (hA : A ∈ C.reserved) : C.designated A ∈ C.highVertices :=
    mem_biUnion.mpr ⟨A,C.reserved_subset hA,C.designated_mem A hA⟩
  have hSat (A : Finset V) (hA : A ∈ C.reserved) (v : V) (hv : v ∈ C.triangle A)
      (a : V) (ha : a ∈ C.highVertices) (hne : C.designated A ≠ a) (haV : J.Adj v a) :
      nb J R v = {C.designated A,a} := by
    have hTS : C.triangle A ⊆ S := (C.triangle_subset A hA).trans (filter_subset _ _)
    have hOut (w : V) (hw : w ∈ C.highVertices) : w ∈ S \ C.triangle A :=
      mem_sdiff.mpr ⟨(C.high_info hw).1,fun h => C.high_not_low hw (C.triangle_subset A hA h)⟩
    have hSat := l82_triangle_neighbor_saturation hTS (C.triangle_clique A hA)
      (C.triangle_card A hA) hv (mem_filter.mp (C.triangle_subset A hA hv)).2
      (hOut _ (hDH A hA)) (hOut a ha) hne (C.triangle_adj A hA v hv).symm haV
    apply subset_antisymm
    · intro w hw
      obtain ⟨hwR,hadj⟩ := mem_nb.mp hw
      have hwS : w ∈ S := hCover ▸ mem_union_left _ hwR
      have hm : w ∈ nb J S v := mem_nb.mpr ⟨hwS,hadj⟩
      rw [hSat] at hm
      exact (mem_union.mp hm).elim id (fun h => (disjoint_left.mp hDis hwR
        (hTriangles.symm ▸ mem_biUnion.mpr ⟨A,hA,mem_of_mem_erase h⟩)).elim)
    · intro w hw
      simp only [mem_insert,mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact mem_nb.mpr ⟨mem_union_left _ (hDH A hA),(C.triangle_adj A hA v hv).symm⟩
      · exact mem_nb.mpr ⟨mem_union_left _ ha,haV⟩
  have hSame (A : Finset V) (hA : A ∈ C.reserved) (v : V) (hv : v ∈ C.triangle A)
      (a : V) (ha : a ∈ C.highVertices) (hne : C.designated A ≠ a) (haV : J.Adj v a)
      (hca : c a = 0) : 3 ≤ ((C.triangle A).biUnion L).card := by
    have hImg : (nb J R v).image e ⊆ {(0 : Fin 4)} := by
      rw [hSat A hA v hv a ha hne haV]
      simp [hHigh _ (hDH A hA),hHigh a ha,hDes A hA,hca]
    have hCard := card_le_card hImg
    rw [card_singleton] at hCard
    have hBound := card_le_card (subset_biUnion_of_mem L hv)
    rw [hList v] at hBound
    omega
  have hUnion (A : Finset V) (hA : A ∈ C.reserved) : 3 ≤ ((C.triangle A).biUnion L).card := by
    by_cases hSingle : C.SingleTriangle A
    · obtain ⟨v,hv⟩ := C.single_triangle_meets_choice hDef hA hSingle
      obtain ⟨z,hz,hvz⟩ := mem_biUnion.mp (mem_inter.mp hv).2
      have hvT := (mem_inter.mp hv).1
      have hzne : C.designated A ≠ z := fun e => disjoint_left.mp (C.active_disjoint_reserved hA)
        hz (e ▸ C.designated_mem A hA)
      have hvAdj := (C.choice_adj z hz v hvz).symm
      by_cases hzx : z = x
      · exact hSame A hA v hvT z (hAH z hz) hzne hvAdj (hzx.symm ▸ hcx)
      have h4 : C.active.card = 4 := hs.resolve_left (fun h =>
        hzx (hX3 A hA z hz h ⟨v,mem_inter.mpr ⟨hvz,hvT⟩⟩))
      have hzy : z ≠ y := fun h => disjoint_left.mp (hyOff A hA) (h ▸ hvz) hvT
      obtain ⟨w,hwT,hwZ⟩ : ∃ w ∈ C.triangle A, w ∉ C.choice z := by
        by_contra hn
        push Not at hn
        have hh := card_le_card hn
        rw [C.triangle_card A hA,C.choice_card z hz] at hh
        omega
      have hAvail : c z ∈ L w := by
        apply (hMem w (c z)).mpr
        intro a ha hadj he
        rcases mem_union.mp ha with ha | ha
        · rw [hHigh a ha] at he
          by_cases haA : a ∈ C.active
          · have hN : w ∈ nb J C.lows a := mem_nb.mpr ⟨C.triangle_subset A hA hwT,hadj.symm⟩
            have hChoice : w ∈ C.choice a := by
              by_contra hn
              have hh := card_pos.mpr ⟨w,mem_sdiff.mpr ⟨hN,hn⟩⟩
              rw [C.extra_low_contacts hCrit hMax hs haA,h4] at hh
              omega
            have he' := C.triangle_respects_choices hA haA hz
              ⟨w,mem_inter.mpr ⟨hChoice,hwT⟩⟩ ⟨v,mem_inter.mpr ⟨hvz,hvT⟩⟩
            exact hwZ (he' ▸ hChoice)
          · have h1 := hSmall a haA
            have h2 := hRest z hz hzx hzy
            rw [he] at h2
            omega
        · obtain ⟨b,hb,hab⟩ := mem_biUnion.mp (C.outside_chosen hOmit ha)
          have hDec (r : V) (hr : r ∈ C.triangle A) : r ∈ C.decorated :=
            mem_union_right _ (mem_biUnion.mpr ⟨A,hA,hr⟩)
          have haDec : a ∈ C.decorated := mem_union_left _ (mem_biUnion.mpr ⟨b,hb,hab⟩)
          let K := J.induce (C.decorated : Set V)
          have hvw : K.Reachable ⟨v,hDec v hvT⟩ ⟨w,hDec w hwT⟩ := by
            have hne : v ≠ w := fun h => hwZ (h ▸ hvz)
            exact SimpleGraph.Adj.reachable (C.triangle_clique A hA v hvT w hwT hne :
              K.Adj ⟨v,hDec v hvT⟩ ⟨w,hDec w hwT⟩)
          have hwa : K.Adj ⟨w,hDec w hwT⟩ ⟨a,haDec⟩ := hadj
          have he' := C.components_respect z hz b hb v _ a _ hvz hab (hvw.trans hwa.reachable)
          rw [hLow a ha] at he
          exact hCross a ha z (hAH z hz) (C.choice_adj z hz a (he'.symm ▸ hab)).symm he.symm
      have hMissing : c z ∉ L v := fun h =>
        (hMem v (c z)).mp h z (mem_union_left _ (hAH z hz)) hvAdj
          (hHigh z (hAH z hz)).symm
      have hSub : insert (c z) (L v) ⊆ (C.triangle A).biUnion L := insert_subset
        (mem_biUnion.mpr ⟨w,hwT,hAvail⟩) (subset_biUnion_of_mem L hvT)
      have hCard := card_le_card hSub
      rw [card_insert_of_notMem hMissing] at hCard
      have := hSize A hA v hvT
      omega
    · unfold SingleTriangle at hSingle
      push Not at hSingle
      obtain ⟨B,hB,hEq,hBA⟩ := hSingle
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (C.triangle A).card by rw [C.triangle_card A hA]; decide)
      have hne : C.designated A ≠ C.designated B := fun he =>
        disjoint_left.mp (C.separate A (C.reserved_subset hA) B (C.reserved_subset hB) hBA.symm).1
          (C.designated_mem A hA) (he.symm ▸ C.designated_mem B hB)
      exact hSame A hA v hv (C.designated B) (hDH B hB) hne
        (C.triangle_adj B hB v (hEq.symm ▸ hv)).symm (hDes B hB)
  obtain ⟨f,hf,_⟩ := l82_complete_triangles P hCover hDis hApart
    (fun _ h => by obtain ⟨A,hA,rfl⟩ := mem_image.mp h; exact C.triangle_card A hA) he L
    (fun v _ i hi => (hMem v i).mp hi)
    (fun v hv => by
      rw [hTriangles] at hv
      obtain ⟨A,hA,hv⟩ := mem_biUnion.mp hv
      exact hSize A hA v hv)
    (fun _ h => by obtain ⟨A,hA,rfl⟩ := mem_image.mp h; exact hUnion A hA)
  exact hCrit.noColor f hf

end LowChoiceData
end BK

namespace BK

variable [HasOreCatalog]
open Finset State
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]


/-- A releasable group's neighbors outside its support class. -/
lemma group_outside_contacts (hG : Host G) {s : State G} (hs : s.Primary)
    (hFull : s.vacancies = ∅)
    {x : V} (hx : x ∈ s.releasables) (hU : UniversalIn (G := G) (s.supportClass x) x) :
    (nb G (s.left \ s.supportClass x) x).card = 10 - (s.supportClass x).card := by
  classical
  let D := s.supportClass x
  obtain ⟨hxL,hxR⟩ := mem_releasables_bk.mp hx
  have hSide := releasable_support hG hs hxL hxR
  have hQ : s.right ∩ D = nb G s.right x := group_support_on_right hG hs hx
  have hCover : (s.left ∩ D) ∪ (s.right ∩ D) = D := by
    ext v
    simp only [mem_union,mem_inter]
    refine ⟨by tauto,fun hv => ?_⟩
    have hh : v ∈ s.left ∪ s.right ∪ s.vacancies := s.cover.symm ▸ mem_univ v
    rw [hFull] at hh
    simp only [mem_union,notMem_empty,or_false] at hh
    exact hh.elim (fun h => Or.inl ⟨h,hv⟩) (fun h => Or.inr ⟨h,hv⟩)
  have hDis := s.sepSides.mono (inter_subset_left : s.left ∩ D ⊆ s.left)
    (inter_subset_left : s.right ∩ D ⊆ s.right)
  have hDom : D.card = (s.left ∩ D).card + 4 := by
    calc
      _ = ((s.left ∩ D) ∪ (s.right ∩ D)).card := congrArg Finset.card hCover.symm
      _ = _ := by rw [card_union_of_disjoint hDis,hQ,hSide.2.2.2.1.2]
  have hEq : nb G (s.left ∩ D) x = (s.left ∩ D).erase x := by
    ext v
    rw [mem_nb,mem_erase]
    refine ⟨fun h => ⟨h.2.ne.symm,h.1⟩,fun h => ⟨h.2,hU.2 v (mem_inter.mp h.2).2 h.1⟩⟩
  have hSplit : nb G s.left x = nb G (s.left ∩ D) x ∪ nb G (s.left \ D) x := by
    ext v
    simp only [mem_nb,mem_union,mem_inter,mem_sdiff]
    tauto
  have hNdis : Disjoint (nb G (s.left ∩ D) x) (nb G (s.left \ D) x) :=
    disjoint_left.mpr (fun v hv hw => (mem_sdiff.mp (mem_nb.mp hw).1).2 (mem_inter.mp (mem_nb.mp hv).1).2)
  have hCard := hSide.2.2.1
  rw [hSplit,card_union_of_disjoint hNdis,hEq,card_erase_of_mem (mem_inter.mpr ⟨hxL,hU.1⟩)] at hCard
  have hPos := card_pos.mpr (show (s.left ∩ D).Nonempty from ⟨x,mem_inter.mpr ⟨hxL,hU.1⟩⟩)
  change (nb G (s.left \ D) x).card = 10 - D.card
  change (s.left ∩ D).card - 1 + (nb G (s.left \ D) x).card = 5 at hCard
  omega




/-- Four universal vertices of a support class cannot have a common neighbor outside it. -/
lemma domain_outside_at_most_three {F T : Finset V} (hF : Five G F)
    (hT : ∀ v ∈ T, UniversalIn (G := G) (fiveClass G F) v)
    {z : V} (hz : z ∉ fiveClass G F) : (nb G T z).card ≤ 3 := by
  classical
  by_contra hn
  obtain ⟨A,hA,hA4⟩ := exists_subset_card_eq (show 4 ≤ (nb G T z).card by omega)
  have hAT : A ⊆ T := hA.trans (nb_sub _ _)
  have hFsub := FiveReach.subset_class .refl hF
  have hU : Clq G (F ∪ A) := by
    intro u hu v hv hn
    rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
    · exact hF.1 u hu v hv hn
    · exact ((hT v (hAT hv)).2 u (hFsub hu) hn).symm
    · exact (hT u (hAT hu)).2 v (hFsub hv) hn.symm
    · exact (hT u (hAT hu)).2 v (hT v (hAT hv)).1 hn.symm
  obtain ⟨a,haF,haA⟩ : ∃ a ∈ F, a ∉ A := by
    by_contra hn
    push Not at hn
    have hh := card_le_card hn
    rw [hF.2,hA4] at hh
    omega
  let K := insert a A
  have hKA : K ⊆ F ∪ A := insert_subset (mem_union_left _ haF) subset_union_right
  have hK : Five G K := ⟨hU.sub hKA,by rw [card_insert_of_notMem haA,hA4]⟩
  have hzA : z ∉ A := fun h => (mem_nb.mp (hA h)).2.ne rfl
  have hZ : Five G (insert z A) := ⟨(hU.sub (subset_union_right : A ⊆ F ∪ A)).insert
    (fun v hv _ => (mem_nb.mp (hA hv)).2),by rw [card_insert_of_notMem hzA,hA4]⟩
  have hReach : FiveReach G K (insert z A) := .single ⟨hK,hZ,
    hA4 ▸ card_le_card (fun v hv => mem_inter.mpr ⟨mem_insert_of_mem hv,mem_insert_of_mem hv⟩)⟩
  exact hz (FiveReach.subset_class ((FiveReach.within_clique hU hF hK subset_union_left hKA).trans hReach)
    hZ (mem_insert_self _ _))

/-- Each surviving high has at least two qualified neighbors outside the class. -/
lemma two_qualified_neighbors (hG : Host G) {F T N : Finset V} (hF : Five G F)
    (p : ℕ) (hp : 2 ≤ p)
    (hT : T.card = 2 * p - 1)
    (hUniv : ∀ v ∈ T, UniversalIn (G := G) (fiveClass G F) v)
    (hN : Disjoint N (fiveClass G F))
    (hSize : 6 ≤ (fiveClass G F).card ∧ (fiveClass G F).card ≤ 8)
    (hNCard : N.card = 10 - (fiveClass G F).card) :
    2 ≤ (N.filter (fun z => (nb G T z).card ≤ p)).card := by
  classical
  let D := fiveClass G F
  change 6 ≤ D.card ∧ D.card ≤ 8 at hSize
  change N.card = 10 - D.card at hNCard
  have hTD : T ⊆ D := fun v hv => (hUniv v hv).1
  have hTC : Clq G T := fun a ha b hb hne => (hUniv a ha).2 b (hTD hb) hne.symm
  by_cases h : p = 2
  · have hT3 : T.card = 3 := by omega
    let Bad := N.filter (fun z => p < (nb G T z).card)
    have hCom (a : V) (ha : a ∈ Bad) : ∀ t ∈ T, G.Adj a t := by
      have hh := (mem_filter.mp ha).2
      have he : nb G T a = T := eq_of_subset_of_card_le (nb_sub _ _) (by omega)
      exact fun t ht => (mem_nb.mp (he.symm ▸ ht)).2
    have hApart : Disjoint (D \ T) Bad := by
      apply disjoint_left.mpr
      intro z hz hb
      exact disjoint_left.mp hN (mem_filter.mp hb).1 (mem_sdiff.mp hz).1
    have hBound := hG.l25 hTC hT3 (P := (D \ T) ∪ Bad) (fun a ha t ht =>
      (mem_union.mp ha).elim (fun hh => ((hUniv t ht).2 a (mem_sdiff.mp hh).1
        (fun he => (mem_sdiff.mp hh).2 (he.symm ▸ ht))).symm) (fun hh => hCom a hh t ht))
    rw [card_union_of_disjoint hApart,card_sdiff_of_subset hTD,hT3] at hBound
    have hSum := card_filter_add_card_filter_not (s := N)
      (p := fun z => (nb G T z).card ≤ p)
    have hEq : N.filter (fun z => ¬ (nb G T z).card ≤ p) = Bad := by
      ext z
      simp [Bad,Nat.not_le]
    rw [hEq] at hSum
    omega
  · have he : N.filter (fun z => (nb G T z).card ≤ p) = N := filter_true_of_mem (fun z hz =>
      (domain_outside_at_most_three hF hUniv (fun hh => disjoint_left.mp hN hz hh)).trans (by omega))
    rw [he]
    omega


private lemma detachable_nb_unchanged {S E D : Finset V} {a b v : V}
    (h : Detachable J S a b E D) (hv : v ∈ S \ D) (ha : v ≠ a) (hb : v ≠ b) :
    nb (J ⊔ SimpleGraph.edge a b) (S \ D) v = nb J S v := by
  classical
  have hvED : v ∈ E ∪ D := by
    rw [(BK.PairSeparation.split (BK.Detachable.sep h))]
    exact mem_erase.mpr ⟨hb,mem_erase.mpr ⟨ha,(mem_sdiff.mp hv).1⟩⟩
  have hvE := (mem_union.mp hvED).resolve_right (mem_sdiff.mp hv).2
  ext w
  have hAdj : (J ⊔ SimpleGraph.edge a b).Adj v w ↔ J.Adj v w := by
    change J.Adj v w ∨ (SimpleGraph.edge a b).Adj v w ↔ J.Adj v w
    rw [SimpleGraph.edge_adj]
    simp [ha,hb]
  simp only [mem_nb,mem_sdiff,hAdj]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,
    fun h' => ⟨⟨h'.1,fun hw => (BK.PairSeparation.noCross (BK.Detachable.sep h)) v hvE w hw h'.2⟩,h'.2⟩⟩


theorem suppress_detachable_pairs {S A : Finset V}
    (hJ : Critical4 J S) (hMax : ∀ v ∈ S, (nb J S v).card ≤ 5)
    (hOre : ¬ FiveOre (J.induce (S : Set V)))
    (hA : ∀ a ∈ A, ∃ b ∈ A, ∃ E D, Detachable J S a b E D) :
    ∃ K : SimpleGraph V, ∃ _ : DecidableRel K.Adj, ∃ T ⊆ S,
      Critical4 K T ∧ (∀ v ∈ T, (nb K T v).card ≤ 5) ∧
      ¬ FiveOre (K.induce (T : Set V)) ∧
      T.filter (fun v => (nb K T v).card = 5) = (S.filter (fun v => (nb J S v).card = 5)) \ A ∧
      (∀ v ∈ T.filter (fun v => (nb K T v).card = 5), nb K T v = nb J S v) ∧
      (∀ a ∉ A, ∀ b ∉ A, K.Adj a b ↔ J.Adj a b) := by
  classical
  suffices main : ∀ n : ℕ, ∀ (J : SimpleGraph V) [DecidableRel J.Adj] (S A : Finset V),
      A.card = n → Critical4 J S → (∀ v ∈ S, (nb J S v).card ≤ 5) →
      ¬ FiveOre (J.induce (S : Set V)) →
      (∀ a ∈ A, ∃ b ∈ A, ∃ E D, Detachable J S a b E D) →
      ∃ K : SimpleGraph V, ∃ _ : DecidableRel K.Adj, ∃ T ⊆ S,
        Critical4 K T ∧ (∀ v ∈ T, (nb K T v).card ≤ 5) ∧
        ¬ FiveOre (K.induce (T : Set V)) ∧
        T.filter (fun v => (nb K T v).card = 5) = (S.filter (fun v => (nb J S v).card = 5)) \ A ∧
        (∀ v ∈ T.filter (fun v => (nb K T v).card = 5), nb K T v = nb J S v) ∧
        (∀ a ∉ A, ∀ b ∉ A, K.Adj a b ↔ J.Adj a b) from
    main A.card J S A rfl hJ hMax hOre hA
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L _ S A hCard hL hMax hOre hA
    by_cases h : A.Nonempty
    · obtain ⟨a,ha⟩ := h
      obtain ⟨b,hb,E,D,hD⟩ := hA a ha
      let J' := L ⊔ SimpleGraph.edge a b
      let S' := S \ D
      let A' := (A.erase a).erase b
      have hn : A'.card < n := by
        have hB := mem_erase.mpr ⟨(BK.PairSeparation.ne (BK.Detachable.sep hD)).symm,hb⟩
        rw [← hCard,show A'.card = (A.erase a).card - 1 from card_erase_of_mem hB,
          card_erase_of_mem ha]
        have := card_pos.mpr ⟨a,ha⟩
        omega
      obtain ⟨hJ',hMax',hHigh⟩ := hD.prune hL hMax
      have hA' (x : V) (hx : x ∈ A') : ∃ y ∈ A', ∃ E D, Detachable J' S' x y E D := by
        obtain ⟨hxb,hxa,hxA⟩ := show x ≠ b ∧ x ≠ a ∧ x ∈ A by simpa only [A',mem_erase] using hx
        obtain ⟨y,hy,E',D',hD'⟩ := hA x hxA
        have hPrune := hD.prune_preserves_other hL hMax hD' hxa hxb
        have hyHi := (((BK.Detachable.sep hD').l310_degrees hL hMax (hD'.color_relations hL).1
          (hD'.color_relations hL).2).2.2.2.2.2)
        have hyOld : y ∈ S.filter (fun v => (nb L S v).card = 5) :=
          mem_filter.mpr ⟨(BK.PairSeparation.hv (BK.Detachable.sep hD')),hyHi⟩
        have hyNew : y ∈ (S'.filter (fun v => (nb J' S' v).card = 5)) := by
          have deg := (BK.Detachable.sep hPrune).l310_degrees hJ' hMax' (hPrune.color_relations hJ').1
            (hPrune.color_relations hJ').2
          exact mem_filter.mpr ⟨(BK.PairSeparation.hv (BK.Detachable.sep hPrune)),deg.2.2.2.2.2⟩
        have hyNe := mem_erase.mp (hHigh ▸ hyNew)
        exact ⟨y,mem_erase.mpr ⟨hyNe.1,mem_erase.mpr ⟨(mem_erase.mp hyNe.2).1,hy⟩⟩,
          E' \ D,D',hPrune⟩
      obtain ⟨K,d,T,hT,hK,hKm,hKo,hKh,hKn,hKa⟩ := ih A'.card hn J' S' A' rfl hJ' hMax'
        (fun h => hOre (hD.ore_of_pruned hL hMax h)) hA'
      refine ⟨K,d,T,hT.trans sdiff_subset,hK,hKm,hKo,?_,?_,?_⟩
      · rw [hKh,hHigh]
        ext v
        simp only [A',mem_sdiff,mem_erase]
        constructor
        · rintro ⟨⟨hvb,hva,hv⟩,h⟩
          exact ⟨hv,fun h' => h ⟨hvb,hva,h'⟩⟩
        · rintro ⟨hv,h⟩
          exact ⟨⟨fun he => h (he.symm ▸ hb),fun he => h (he.symm ▸ ha),hv⟩,fun h' => h h'.2.2⟩
      · intro v hv
        have hNew := (mem_sdiff.mp (hKh ▸ hv)).1
        have hOld := mem_erase.mp (hHigh ▸ hNew)
        exact (hKn v hv).trans (detachable_nb_unchanged hD (mem_filter.mp hNew).1
          (mem_erase.mp hOld.2).1 hOld.1)
      · intro u hu v hv
        have hSub : A' ⊆ A := (erase_subset _ _).trans (erase_subset _ _)
        rw [hKa u (fun h => hu (hSub h)) v (fun h => hv (hSub h))]
        have hua : u ≠ a := fun he => hu (he.symm ▸ ha)
        have hub : u ≠ b := fun he => hu (he.symm ▸ hb)
        change L.Adj u v ∨ (SimpleGraph.edge a b).Adj u v ↔ L.Adj u v
        rw [SimpleGraph.edge_adj]
        simp [hua,hub]
    · have he := not_nonempty_iff_eq_empty.mp h
      refine ⟨L,inferInstance,S,Subset.rfl,hL,hMax,hOre,by simp [he],fun _ _ => rfl,
        fun _ _ _ _ => Iff.rfl⟩



private lemma packetRed_eq {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (Y : Finset V) :
    packetRed G Y = red G Y := by
  classical
  ext Q
  constructor
  · intro h
    obtain ⟨P, hQP, hP, hValue⟩ := (mem_filter.mp h).2
    exact Feasible.subset_red (show Feasible G Y P from ⟨hP, hValue⟩) hQP
  · intro h
    have hF := feasible_of_maximizing (red_packing (G := G) Y) (red_maximizes Y)
    exact mem_filter.mpr ⟨mem_univ Q, red G Y, h, hF.1, hF.2⟩

private lemma packetFixed_eq_fixed (s : State G) : s.packetFixed = s.fixed := by
  simp only [State.packetFixed, packetRed_eq, State.fixed, ordinary]

lemma reachable_in_packet {s : State G} {C W : Finset V}
    (hC : s.Packet C) (hW : W ⊆ s.fixed)
    (hOld : ∀ v ∈ W, ∀ w ∈ W, J.Adj v w → G.Adj v w)
    (a b : ↥(W : Set V)) (ha : a.val ∈ C)
    (h : (J.induce (W : Set V)).Reachable a b) : b.val ∈ C := by
  have hClosed (u v : ↥(W : Set V)) (hu : u.val ∈ C)
      (hadj : (J.induce (W : Set V)).Adj u v) : v.val ∈ C := by
    by_contra hn
    exact hC.2.2 u hu v (mem_sdiff.mpr ⟨(packetFixed_eq_fixed s).symm ▸ hW v.property, hn⟩)
      (hOld u u.property v v.property hadj)
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ha
  | cons hEdge p ih => exact ih (hClosed _ _ ha hEdge)


lemma l84_charge_bound {s : State G} {S P A : Finset V} {ι : Type} [DecidableEq ι]
    (charges : Finset ι) (recipient neighbor : ι → V) (packet : ι → Finset V)
    (hRec : ∀ i ∈ charges, recipient i ∈ P)
    (hAdj : ∀ i ∈ charges, G.Adj (recipient i) (neighbor i))
    (hOut : ∀ i ∈ charges, neighbor i ∈ s.left \ S)
    (hMem : ∀ i ∈ charges, neighbor i ∈ packet i)
    (hDisj : (charges : Set ι).PairwiseDisjoint packet)
    (hBound : contacts G P (s.left \ S) ≤ P.card - A.card)
    (hAP : A ⊆ P) (hA : 2 ≤ A.card) :
    charges.card < P.card - 1 := by
  classical
  let E := P.sigma (fun v => nb G (s.left \ S) v)
  let f (i : ι) := (⟨recipient i,neighbor i⟩ : Sigma (fun _ : V => V))
  have hSub : charges.image f ⊆ E := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact mem_sigma.mpr ⟨hRec i hi,mem_nb.mpr ⟨hOut i hi,hAdj i hi⟩⟩
  have hInj : Set.InjOn f charges := by
    intro i hi j hj he
    by_contra hn
    have hEq : neighbor i = neighbor j := congrArg (fun q : Sigma (fun _ : V => V) => q.2) he
    exact disjoint_left.mp (hDisj hi hj hn) (hMem i hi) (hEq.symm ▸ hMem j hj)
  have hh := card_le_card hSub
  rw [card_image_of_injOn hInj,card_sigma] at hh
  change charges.card ≤ contacts G P (s.left \ S) at hh
  have := card_le_card hAP
  omega


lemma l84_saturated {ι : Type} [DecidableEq ι] (I : Finset ι) (load capacity : ι → ℕ)
    (hCap : ∀ i ∈ I, load i ≤ capacity i)
    (hTotal : (∑ i ∈ I, capacity i) ≤ ∑ i ∈ I, load i) :
    ∀ i ∈ I, load i = capacity i := by
  intro i hi
  by_contra hn
  have hlt := lt_of_le_of_ne (hCap i hi) hn
  have hStrict := sum_lt_sum hCap ⟨i,hi,hlt⟩
  omega

/-- Disjoint palettes on the two shores give an eight-coloring. -/
lemma color_two_shores {s : State G} (hFull : s.vacancies = ∅)
    {c d : V → Fin 4} (hc : PC G s.left c) (hd : PC G s.right d) :
    ∃ e : V → Fin 8, PC G univ e := by
  classical
  let e (v : V) : Fin 8 := if v ∈ s.left then ⟨(c v).val,by have := (c v).isLt; omega⟩
    else ⟨(d v).val + 4,by have := (d v).isLt; omega⟩
  have hPart (v : V) (hv : v ∉ s.left) : v ∈ s.right := by
    have h : v ∈ s.left ∪ s.right ∪ s.vacancies := s.cover.symm ▸ mem_univ v
    simpa [hFull,hv] using h
  refine ⟨e,fun u _ v _ huv he => ?_⟩
  have h := congrArg Fin.val he
  by_cases hu : u ∈ s.left <;> by_cases hv : v ∈ s.left
  · exact hc u hu v hv huv (Fin.ext (by simpa [e,hu,hv] using h))
  · have := (c u).isLt
    simp [e,hu,hv] at h
    omega
  · have := (c v).isLt
    simp [e,hu,hv] at h
    omega
  · exact hd u (hPart u hu) v (hPart v hv) huv (Fin.ext (by simpa [e,hu,hv] using h))



lemma group_outside_fixed (hG : Host G) {s : State G} (hs : s.Primary)
    (hShare : s.SharesSupport)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x z : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hz : z ∈ nb G (s.left \ s.supportClass x) x) :
    z ∈ S ∧ z ∈ s.fixed ∧ (nb J S z).card = 4 ∧
      nb J S z = nb G (ordinary G s.left) z := by
  have hX := (s.critical_degrees hG hs hJ hJG hS hx).2.2.2.2.1 hx5
  obtain ⟨hzL,hzD⟩ := mem_sdiff.mp (mem_nb.mp hz).1
  have hxz := (mem_nb.mp hz).2
  have hzS := (mem_nb.mp (hX.2.symm ▸ mem_nb.mpr ⟨hzL,hxz⟩)).1
  have hzN : ¬ s.ReleasableLeft z := by
    intro hzr
    have hQ := hShare x z (hS hx) hzL hX.1 hzr hxz
    have hF := support_five hG hs (hS hx) hX.1
    have hZ := support_five hG hs hzL hzr
    rw [← hQ] at hZ
    have hQ4 := (releasable_support hG hs (hS hx) hX.1).2.2.2.1.2
    have hStep : FiveStep G (insert x (nb G s.right x)) (insert z (nb G s.right x)) :=
      ⟨hF,hZ,hQ4 ▸ card_le_card
        (fun _ h => mem_inter.mpr ⟨mem_insert_of_mem h,mem_insert_of_mem h⟩)⟩
    exact hzD (FiveReach.subset_class (.single hStep) hZ (mem_insert_self _ _))
  have hInfo := s.critical_degrees hG hs hJ hJG hS hzS
  have hDeg : (nb J S z).card ≠ 5 := fun hh => hzN (hInfo.2.2.2.2.1 hh).1
  have hLo := hJ.min_degree hzS
  exact ⟨hzS,mem_sdiff.mpr ⟨hInfo.1,fun h => hzN (mem_releasables_bk.mp h).2⟩,
    by have := hInfo.2.2.2.1; omega,hInfo.2.2.2.2.2 hzN⟩




private lemma detach_endpoint_partner {S E D : Finset V} {a b : V}
    (h : Detachable J S a b E D) : DetachableEndpoint J S b := by
  refine ⟨a,E,D,(BK.Detachable.mk ((BK.PairSeparation.mk ((BK.PairSeparation.ne (BK.Detachable.sep h)).symm) ((BK.PairSeparation.hv (BK.Detachable.sep h))) ((BK.PairSeparation.hu (BK.Detachable.sep h))) ((BK.PairSeparation.left_ne (BK.Detachable.sep h))) ((BK.PairSeparation.right_ne (BK.Detachable.sep h))) (
    (BK.PairSeparation.split (BK.Detachable.sep h)).trans ?_) ((BK.PairSeparation.disjoint (BK.Detachable.sep h))) ((BK.PairSeparation.noCross (BK.Detachable.sep h))))) ((BK.Detachable.clique h)) ((BK.Detachable.four h)))⟩
  ext v
  simp only [mem_erase]
  tauto

private lemma induce_critical_for_density {S : Finset V} (h : Critical4 J S) :
    let K := J.induce (S : Set V)
    ¬ K.Colorable 4 ∧ ∀ T : K.Subgraph, T ≠ ⊤ → T.coe.Colorable 4 := by
  classical
  let K := J.induce (S : Set V)
  refine ⟨?_,?_⟩
  · rintro ⟨c⟩
    let f (v : V) : Fin 4 := if hv : v ∈ S then c ⟨v,hv⟩ else 0
    exact h.noColor f fun v hv w hw hAdj => by
      have hc := c.valid (v := ⟨v,hv⟩) (w := ⟨w,hw⟩) hAdj
      simpa [f,hv,hw] using hc
  · intro T hT
    by_cases hs : T.verts = Set.univ
    swap
    · let A := S.filter (fun v => ∃ h : v ∈ S, (⟨v,h⟩ : (S : Set V)) ∈ T.verts)
      have hsub : A ⊆ S := filter_subset _ _
      have hne : A ≠ S := by
        intro e
        apply hs
        ext v
        have h : v.val ∈ A := e.symm ▸ v.property
        simpa [A] using (mem_filter.mp h).2
      obtain ⟨c,hc⟩ := h.vertexMinimal A hsub hne
      refine ⟨⟨fun v => c v.val.val,?_⟩⟩
      intro v w hAdj
      exact hc v.val.val (mem_filter.mpr ⟨v.val.property,⟨v.val.property,v.property⟩⟩)
        w.val.val (mem_filter.mpr ⟨w.val.property,⟨w.val.property,w.property⟩⟩) (T.adj_sub hAdj)
    have hm : ∃ x y, K.Adj x y ∧ ¬ T.Adj x y := by
      by_contra hn
      push Not at hn
      apply hT
      apply SimpleGraph.Subgraph.ext hs
      funext x y
      exact propext ⟨T.adj_sub,hn x y⟩
    obtain ⟨x,y,hxy,hny⟩ := hm
    let L := J.deleteEdges {s(x.val,y.val)}
    obtain ⟨c,hc⟩ := h.edgeMinimal L (SimpleGraph.deleteEdges_le _)
      ⟨x.val,x.property,y.val,y.property,hxy,fun he => (SimpleGraph.deleteEdges_adj.mp he).2 rfl⟩
    refine ⟨⟨fun v => c v.val.val,?_⟩⟩
    intro v w hAdj
    apply hc v.val.val v.val.property w.val.val w.val.property
    refine SimpleGraph.deleteEdges_adj.mpr ⟨T.adj_sub hAdj,?_⟩
    intro he
    rcases Sym2.eq_iff.mp he with ⟨hv,hw⟩ | ⟨hv,hw⟩
    · have h₁ : v.val = x := Subtype.ext hv
      have h₂ : w.val = y := Subtype.ext hw
      exact hny (h₁ ▸ h₂ ▸ hAdj)
    · have h₁ : v.val = y := Subtype.ext hv
      have h₂ : w.val = x := Subtype.ext hw
      exact hny (h₁ ▸ h₂ ▸ hAdj.symm)


private lemma degree_restrict (J : SimpleGraph V) [DecidableRel J.Adj]
    (S : Finset V) (v : ↥(S : Set V)) :
    (J.induce (S : Set V)).degree v = (nb J S v.val).card := by
  let f : ↥(S : Set V) ↪ V := Function.Embedding.subtype _
  have he : ((J.induce (S : Set V)).neighborFinset v).map f = nb J S v.val := by
    ext w
    simp [f,mem_nb,and_comm]
  rw [← he,card_map]
  rfl


lemma surviving_witness (h1 : DensityH1) {S : Finset V}
    (hJ : Critical4 J S) (hMax : ∀ v ∈ S, (nb J S v).card ≤ 5)
    (hOre : ¬ FiveOre (J.induce (S : Set V))) (hClique : HighCliqueGraph J S) :
    ∃ K : SimpleGraph V, ∃ _ : DecidableRel K.Adj, ∃ T ⊆ S,
      let high := T.filter (fun v => (nb K T v).card = 5)
      let low := T.filter (fun v => (nb K T v).card = 4)
      Critical4 K T ∧ (∀ v ∈ T, (nb K T v).card ≤ 5) ∧
      ¬ FiveOre (K.induce (T : Set V)) ∧ low.card ≤ high.card + 2 ∧
      HighCliqueGraph K T ∧
      (∃ A ⊆ high, A.card = 3 ∧ Clq K A) ∧
      (∀ v ∈ high, ¬ DetachableEndpoint J S v ∧ nb K T v = nb J S v) ∧
      (∀ v w, ¬ DetachableEndpoint J S v → ¬ DetachableEndpoint J S w → (K.Adj v w ↔ J.Adj v w)) := by
  classical
  let A := univ.filter (fun v => DetachableEndpoint J S v)
  have hA (a : V) (ha : a ∈ A) : ∃ b ∈ A, ∃ E D, Detachable J S a b E D := by
    obtain ⟨b,E,D,h⟩ := (mem_filter.mp ha).2
    exact ⟨b,mem_filter.mpr ⟨mem_univ _,detach_endpoint_partner h⟩,E,D,h⟩
  obtain ⟨K,d,T,hT,hK,hKm,hKo,hKh,hKn,hKa⟩ := suppress_detachable_pairs hJ hMax hOre hA
  let _ := d
  let high := T.filter (fun v => (nb K T v).card = 5)
  let low := T.filter (fun v => (nb K T v).card = 4)
  have hOld (v : V) (hv : v ∈ high) : v ∈ S.filter (fun v => (nb J S v).card = 5) ∧ v ∉ A :=
    mem_sdiff.mp (hKh ▸ hv)
  obtain ⟨B,hB,hB3,hBC,hNot⟩ := l62 J h1 hJ hMax hClique hOre
  have hB' : B ⊆ high := by
    intro v hv
    change v ∈ T.filter (fun v => (nb K T v).card = 5)
    exact hKh.symm ▸ mem_sdiff.mpr ⟨hB hv,fun h => hNot v hv (mem_filter.mp h).2⟩
  have hGap : low.card ≤ high.card + 2 := by
    let L := K.induce (T : Set V)
    have hD := induce_critical_for_density hK
    have hMin (v : ↥(T : Set V)) : 4 ≤ L.degree v :=
      degree_restrict K T v ▸ hK.min_degree v.property
    have hMax (v : ↥(T : Set V)) : L.degree v ≤ 5 :=
      degree_restrict K T v ▸ hKm v v.property
    have hh := non_ore_density L h1 hD.1 hD.2 hKo hMin hMax
    let e : ↥(T : Set V) ↪ V := Function.Embedding.subtype _
    have hH : (highs L).map e = high := by
      ext v
      rw [mem_map,show v ∈ high ↔ v ∈ T ∧ (nb K T v).card = 5 from mem_filter]
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨w.property,(degree_restrict K T w).symm.trans (mem_filter.mp hw).2⟩
      · rintro ⟨hv,h⟩
        exact ⟨⟨v,hv⟩,mem_filter.mpr ⟨mem_univ _,(degree_restrict K T ⟨v,hv⟩).trans h⟩,rfl⟩
    have hL : (lows L).map e = low := by
      ext v
      rw [mem_map,show v ∈ low ↔ v ∈ T ∧ (nb K T v).card = 4 from mem_filter]
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨w.property,(degree_restrict K T w).symm.trans (lows_degree L hMin hMax hw)⟩
      · rintro ⟨hv,h⟩
        have he := (degree_restrict K T ⟨v,hv⟩).trans h
        exact ⟨⟨v,hv⟩,mem_sdiff.mpr ⟨mem_univ _,fun hh => by
          have h5 := (mem_filter.mp hh).2
          change L.degree ⟨v,hv⟩ = 5 at h5
          exact (by decide : (4 : ℕ) ≠ 5) (he.symm.trans h5)⟩,rfl⟩
    rw [← hL,← hH,card_map,card_map]
    exact hh
  refine ⟨K,d,T,hT,hK,hKm,hKo,hGap,?_,⟨B,hB',hB3,?_⟩,?_,?_⟩
  · intro x hx y hy z hz hn hxy hyz
    obtain ⟨hx',hxA⟩ := hOld x hx
    obtain ⟨hy',hyA⟩ := hOld y hy
    obtain ⟨hz',hzA⟩ := hOld z hz
    exact (hKa x hxA z hzA).mpr (hClique x hx' y hy' z hz' hn
      ((hKa x hxA y hyA).mp hxy) ((hKa y hyA z hzA).mp hyz))
  · exact fun a ha b hb hne => (hKa a (hOld a (hB' ha)).2 b (hOld b (hB' hb)).2).mpr (hBC a ha b hb hne)
  · exact fun v hv => ⟨fun h => (hOld v hv).2 (mem_filter.mpr ⟨mem_univ _,h⟩),hKn v hv⟩
  · exact fun v w hv hw => hKa v (fun h => hv (mem_filter.mp h).2) w (fun h => hw (mem_filter.mp h).2)



lemma stabilize_conflict_groups {Position Group : Type} [Fintype Group] [DecidableEq Group]
    (step : Group → Position → Position → Prop) (s : Position) :
    let reach := Relation.ReflTransGen (fun a b => ∃ i, step i a b)
    let active := fun a : Position => by
      classical
      exact univ.filter (fun i => ∃ b c, reach a b ∧ step i b c)
    ∃ a, reach s a ∧ ∀ b, reach a b → active b = active a := by
  classical
  let reach := Relation.ReflTransGen (fun a b => ∃ i, step i a b)
  let active := fun a : Position => univ.filter (fun i => ∃ b c, reach a b ∧ step i b c)
  change ∃ a, reach s a ∧ ∀ b, reach a b → active b = active a
  have hNon : ∃ n, ∃ a, reach s a ∧ (active a).card = n :=
    ⟨(active s).card,s,.refl,rfl⟩
  obtain ⟨a,ha,hCard⟩ := Nat.find_spec hNon
  refine ⟨a,ha,fun b hb => eq_of_subset_of_card_le ?_ ?_⟩
  · intro i hi
    obtain ⟨u,v,hu,hv⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,u,v,hb.trans hu,hv⟩
  · rw [hCard]
    exact Nat.find_min' hNon ⟨b,ha.trans hb,rfl⟩



lemma live_charge_blocks_high (hG : Host G) {s : State G} (hs : s.Primary)
    {S C : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hC : s.Packet C) (hMiss : Disjoint C S)
    {u z : V} (hu : u ∈ S) (hz : z ∈ C) (hAdj : G.Adj u z) :
    (nb J S u).card ≠ 5 := by
  intro h5
  have hzL := (mem_sdiff.mp (mem_sdiff.mp (hC.1 hz)).1).1
  have hN := ((s.critical_degrees hG hs hJ hJG hS hu).2.2.2.2.1 h5).2
  have hzS := (mem_nb.mp (hN.symm ▸ mem_nb.mpr ⟨hzL,hAdj⟩)).1
  exact disjoint_left.mp hMiss hz hzS

end BK


private def MoveMinimization : Prop :=
  ∀ (S : Type) [Finite S] (step : S → S → Prop) (optimal witness : S → Prop)
    (weight : S → ℕ),
    (∀ {a b}, step a b → optimal a → optimal b) →
    (∀ {a b}, step a b → weight b ≤ weight a) →
    (∀ a, optimal a → witness a → ∃ b, step a b ∧ weight b < weight a) →
    ∀ s, optimal s → ∃ a, Relation.ReflTransGen step s a ∧ optimal a ∧
      ∀ b, Relation.ReflTransGen step a b → ¬ witness b
private theorem move_minimization : MoveMinimization := by
  classical
  intro S _ step optimal witness weight preserve nonincrease decrease s hs
  have facts {t : S} (h : Relation.ReflTransGen step s t) : optimal t := by
    induction h with
    | refl => exact hs
    | tail _ hab ih => exact preserve hab ih
  have monotoneAlong {a b : S} (h : Relation.ReflTransGen step a b) :
      weight b ≤ weight a := by
    induction h with
    | refl => exact le_rfl
    | tail _ hab ih => exact (nonincrease hab).trans ih
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image
    {b | Relation.ReflTransGen step s b} weight (Set.toFinite _) ⟨s, .refl⟩
  refine ⟨a, ha, facts ha, ?_⟩
  intro b hab hb
  obtain ⟨t, hbt, hlt⟩ := decrease b (facts (ha.trans hab)) hb
  exact (not_lt_of_ge (hmin t ((ha.trans hab).tail hbt)))
    (hlt.trans_le (monotoneAlong hab))

namespace BK.State
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end
end BK.State

namespace BK

open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma vacancy_eq_complement {X Y Z : Finset V}
    (hx : Disjoint X Z) (hy : Disjoint Y Z) (hc : X ∪ Y ∪ Z = univ) :
    Z = univ \ (X ∪ Y) := by
  ext v
  have all : v ∈ X ∪ Y ∪ Z := hc.symm ▸ mem_univ v
  simp only [mem_union, mem_sdiff, mem_univ, true_and] at all ⊢
  exact ⟨fun hz h => h.elim (fun h => Finset.disjoint_left.mp hx h hz)
    (fun h => Finset.disjoint_left.mp hy h hz), fun h => all.resolve_left h⟩

lemma vacancy_disjoint_left (X Y : Finset V) : Disjoint X (univ \ (X ∪ Y)) :=
  Finset.disjoint_left.mpr fun _ hx hz => (mem_sdiff.mp hz).2 (mem_union_left _ hx)

lemma vacancy_disjoint_right (X Y : Finset V) : Disjoint Y (univ \ (X ∪ Y)) :=
  Finset.disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp hz).2 (mem_union_right _ hy)

lemma vacancy_cover (X Y : Finset V) : X ∪ Y ∪ (univ \ (X ∪ Y)) = univ := by
  ext v
  simp [mem_union, mem_sdiff, or_not]

lemma core_tip_has_nonneighbor {C A T : Finset V} {x : V}
    (he : C = A ∪ T) (hc : Core G A T) (hx : x ∈ T) :
    x ∈ C ∧ ∃ y ∈ C, y ≠ x ∧ ¬G.Adj x y := by
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (T.erase x).card from by rw [card_erase_of_mem hx]; have := hc.t2; omega)
  have hyt := mem_of_mem_erase hy
  exact ⟨he.symm ▸ mem_union_right _ hx, y, he.symm ▸ mem_union_right _ hyt,
    (mem_erase.mp hy).1, hc.hT x hx y hyt⟩

lemma core_tip_of_nonneighbor (hG : Host G) {K C : Finset V} (hK : Five G K)
    (he : fiveClass G K = C) {x : V} (hx : x ∈ C)
    (hbad : ∃ y ∈ C, y ≠ x ∧ ¬G.Adj x y) :
    ∃ A T, C = A ∪ T ∧ Core G A T ∧ x ∈ T ∧
      ∀ z, (∀ a ∈ A, G.Adj z a) → z ∈ T := by
  obtain ⟨y, hy, hn, hnAdj⟩ := hbad
  rcases (hG.l29 hK).1 with ⟨hc, _, _⟩ | ⟨A, T, hEq, hcore, hmax⟩
  · exact False.elim (hnAdj (hc x (he.symm ▸ hx) y (he.symm ▸ hy) hn.symm))
  · have hC := he.symm.trans hEq
    refine ⟨A, T, hC, hcore, ?_, hmax⟩
    rcases mem_union.mp (hC ▸ hx) with hA | hT
    · rcases mem_union.mp (hC ▸ hy) with hAy | hTy
      · exact False.elim (hnAdj (hcore.hC x hA y hAy hn.symm))
      · exact False.elim (hnAdj (hcore.hCT x hA y hTy))
    · exact hT


end BK
namespace BK
open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma local_anchor_to_full (hG : Host G) (rule : (let F:=Finset V
let k (Q:F):=G.IsClique (Q:Set V)
let c (Q:F):=k Q∧Q.card=5
let f (X:F):=∀ Q⊆X,¬ c Q
let a (X:F):=(univ.filter fun B:Finset F=>
  (∀ Q∈B,k Q∧Q.card=4∧Q⊆X)∧(B:Set F).PairwiseDisjoint id).sup
  (fun B=> (G.edgeFinset∩(X\B.biUnion id).sym2).card+7*B.card)
let S:=F×F×F
let u (s:S)(i:Bool):=if i then s.2.1 else s.1
let o (s:S):=Disjoint s.1 s.2.1∧s.2.2=univ\(s.1∪s.2.1)∧f s.1∧f s.2.1
let p (s:S):=a s.1+a s.2.1+5*s.2.2.card
let R (s t:S):=o t∧∃ v∈s.2.2,∃ i,u t (!i)=u s (!i)∧
  (u t i=insert v (u s i)∨
   ¬f (insert v (u s i))∧∃ w∈u s i,u t i=(insert v (u s i)).erase w∧
      p t≤p s)
let r:=Relation.ReflTransGen (fun A B:F=> c A∧c B∧4≤(A∩B).card)
let d (Q:F)(C:F):=∀ x,x∈C↔∃ B,r Q B∧c B∧x∈B
let q (C:F)(x:V):=x∈C∧∃ y∈C,y≠x∧¬G.Adj x y
∀ (D:Set S)(L:Bool→Set F),D.Nonempty→
(∀ s∈D,o s∧s.2.2.card≤1∧∀ t,o t→p s≤p t)→
(∀ s∈D,∀ t,R s t→t∈D)→
(∀ s∈D,∀ i,∀ C∈L i,let Q:=u s i∩C; Q.card=4∧∃ B,c B∧Q⊆B∧d B C)→
∃ s∈D,s.2.2=∅∧∃ (H:Bool→F)(l:Bool→V→F),
  let h (t:S):=∀ i,H i⊆u t i
  h s∧(∀ i,Set.InjOn (l i) (H i:Set V)∧∀ x∈H i,l i x∈L i∧q (l i x) x)∧
  ∀ t∈D,h t→∀ i,∀ C∈L i,∀ x∈u t i,q C x→x∈H i)) : (let F := Finset V
let k (Q:F) := G.IsClique (Q:Set V)
let c (Q:F) := k Q ∧ Q.card=5
let free (X:F) := ∀ Q⊆X, ¬ c Q
let a (X:F) := (Finset.univ.filter fun B:Finset F =>
  (∀ Q∈B, k Q ∧ Q.card=4 ∧ Q⊆X) ∧ (B:Set F).PairwiseDisjoint id).sup
  (fun B => (G.edgeFinset∩(X\B.biUnion id).sym2).card+7*B.card)
let S := F×F×F
let u (s:S) (i:Bool) := if i then s.2.1 else s.1
let ok (s:S) := Disjoint s.1 s.2.1∧Disjoint s.1 s.2.2∧Disjoint s.2.1 s.2.2∧
  s.1∪s.2.1∪s.2.2=Finset.univ∧free s.1∧free s.2.1
let p (s:S) := a s.1+a s.2.1+5*s.2.2.card
let step (s t:S) := ok t∧∃ v∈s.2.2,∃ i, u t (!i)=u s (!i) ∧
  (u t i=insert v (u s i)∧t.2.2=s.2.2.erase v ∨
   ¬free (insert v (u s i))∧∃ w∈u s i,u t i=(insert v (u s i)).erase w∧
      t.2.2=insert w (s.2.2.erase v)∧p t≤p s)
let r := Relation.ReflTransGen (fun A B:F => c A∧c B∧4≤(A∩B).card)
let cls (Q:F) (C:F) := ∀ x, x∈C ↔ ∃ B, r Q B∧c B∧x∈B
let tip (C:F) (x:V) := ∃ A T, C=A∪T∧k A∧4≤A.card∧2≤T.card∧
  (∀ x∈T,∀ y∈T,¬G.Adj x y)∧(∀ y∈A,∀ z∈T,G.Adj y z)∧A.card+T.card≤8∧x∈T∧
  ∀ z,(∀ y∈A,G.Adj z y)→z∈T
∀ (D:Set S) (L:Bool→Set F), D.Nonempty →
(∀ s∈D,ok s∧s.2.2.card≤1∧∀ t,ok t→p s≤p t) →
(∀ s∈D,∀ t,step s t→t∈D) →
(∀ s∈D,∀ i,∀ C∈L i,let Q:=u s i∩C; k Q∧Q.card=4∧∃ B,c B∧Q⊆B∧cls B C) →
∃ s∈D,∃ (H:Bool→F) (l:Bool→V→F),
  let h (t:S) := ∀ i,H i⊆u t i
  h s ∧ (∀ i, Set.InjOn (l i) (H i:Set V) ∧ ∀ x∈H i,l i x∈L i∧tip (l i x) x) ∧
  (∀ t∈D,h t→∀ i,∀ C∈L i,∀ x∈u t i,tip C x→x∈H i) ∧
  ∃ t∈D,h t∧t.2.2=∅∧Relation.ReflTransGen (fun x y=>step x y∧h y) s t) := by
  dsimp only at rule ⊢
  intro D L nonempty valid closed packs
  have useShort := rule D L nonempty (by
    intro s hs
    obtain ⟨o, one, min⟩ := valid s hs
    refine ⟨⟨o.1, vacancy_eq_complement o.2.1 o.2.2.1 o.2.2.2.1, o.2.2.2.2⟩, one, ?_⟩
    intro t ht
    obtain ⟨sep, eq, freeL, freeR⟩ := ht
    exact min t ⟨sep, eq.symm ▸ vacancy_disjoint_left _ _, eq.symm ▸ vacancy_disjoint_right _ _,
      eq.symm ▸ vacancy_cover _ _, freeL, freeR⟩
  ) (by
    intro s hs t hst
    obtain ⟨⟨sep, comp, freeL, freeR⟩, v, hv, i, other, move⟩ := hst
    refine closed s hs t ⟨⟨sep, comp.symm ▸ vacancy_disjoint_left _ _, comp.symm ▸ vacancy_disjoint_right _ _,
      comp.symm ▸ vacancy_cover _ _, freeL, freeR⟩, v, hv, i, other, ?_⟩
    let side (t : Finset V × Finset V × Finset V) (i : Bool) := if i then t.2.1 else t.1
    have complement (q : Finset V × Finset V × Finset V)
        (h : q.2.2 = univ \ (q.1 ∪ q.2.1)) : q.2.2 = univ \ (side q i ∪ side q (!i)) := by
      cases i <;> simpa only [side, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_false, if_true,
        union_comm q.2.1 q.1] using h
    have src := (valid s hs).1
    have cs := complement s (vacancy_eq_complement src.2.1 src.2.2.1 src.2.2.2.1)
    have ct := complement t comp
    rcases move with fill | ⟨blocked, w, hw, exchanged, score⟩
    · refine Or.inl ⟨fill, ?_⟩
      change side t i = insert v (side s i) at fill
      change side t (!i) = side s (!i) at other
      rw [ct, fill, other, cs]
      ext z
      simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_insert, mem_erase]
      tauto
    · refine Or.inr ⟨blocked, w, hw, exchanged, ?_, score⟩
      change w ∈ side s i at hw
      change side t i = (insert v (side s i)).erase w at exchanged
      change side t (!i) = side s (!i) at other
      have opp : w ∉ side s (!i) := by
        cases i
        · exact fun h => Finset.disjoint_left.mp src.1 hw h
        · exact fun h => Finset.disjoint_left.mp src.1 h hw
      have hv' : v ∉ side s i ∪ side s (!i) := (mem_sdiff.mp (cs ▸ hv)).2
      have hn : w ≠ v := fun e => hv' (mem_union_left _ (e ▸ hw))
      rw [ct, exchanged, other, cs]
      ext z
      simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_insert, mem_erase]
      by_cases e₁ : z = w
      · subst z
        simp [hw, opp]
      · by_cases e₂ : z = v
        · subst z
          simp [hn.symm]
        · simp [e₁, e₂]
  ) (by
    intro s hs i C hC
    obtain ⟨_, hcard, K, hK, hs, hcls⟩ := packs s hs i C hC
    exact ⟨hcard, K, hK, hs, hcls⟩)
  obtain ⟨s, hs, full, H, labels, hold, cert, maximal⟩ := useShort
  refine ⟨s, hs, H, labels, hold, ?_, ?_, s, hs, hold, full, .refl⟩
  · intro i
    refine ⟨(cert i).1, ?_⟩
    intro x hx
    obtain ⟨active, tip⟩ := (cert i).2 x hx
    obtain ⟨_, _, K, hK, _, hcls⟩ := packs s hs i (labels i x) active
    have he : fiveClass G K = labels i x := by
      ext z
      exact mem_fiveClass.trans (hcls z).symm
    obtain ⟨A, T, he, hc, hT, hMax⟩ := core_tip_of_nonneighbor hG hK he tip.1 tip.2
    exact ⟨active, A, T, he, hc.hC, hc.c4, hc.t2, hc.hT, hc.hCT, hc.s8, hT, hMax⟩
  · intro t ht hHold i C hC x hx hTip
    obtain ⟨A,T,he,hc,h4,h2,hInd,hJoin,h8,hT,_⟩ := hTip
    exact maximal t ht hHold i C hC x hx
      (core_tip_has_nonneighbor he (BK.Core.mk (hc) (h4) (hInd) (h2) (hJoin) (h8)) hT)


end BK
namespace BK.State
open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma coords_inj : Function.Injective (fun s : State G => (s.left, s.right, s.vacancies)) := by
  intro s t h
  rcases s with ⟨sl, sr, sv, _, _, _, _, _, _⟩
  rcases t with ⟨tl, tr, tv, _, _, _, _, _, _⟩
  have hl : sl = tl := congrArg (fun z : Finset V × Finset V × Finset V => z.1) h
  have hr : sr = tr := congrArg (fun z : Finset V × Finset V × Finset V => z.2.1) h
  have hv : sv = tv := congrArg (fun z : Finset V × Finset V × Finset V => z.2.2) h
  subst tl
  subst tr
  subst tv
  rfl

private lemma exchange_of_coordinates {s t : State G} {v w : V}
    (hv : v ∈ s.vacancies) (hw : w ∈ s.left)
    (hl : t.left = (insert v s.left).erase w) (hr : t.right = s.right)
    (hz : t.vacancies = insert w (s.vacancies.erase v))
    (hle : t.value ≤ s.value) : s.ExchangeLeft t v w := by
  have hvL : v ∉ s.left := fun h => Finset.disjoint_left.mp s.sepLeft h hv
  have hwV : w ∉ s.vacancies.erase v :=
    fun h => Finset.disjoint_left.mp s.sepLeft hw (mem_of_mem_erase h)
  have hcard : t.vacancies.card = s.vacancies.card := by
    rw [hz, card_insert_of_notMem hwV, card_erase_of_mem hv]
    have := card_pos.mpr ⟨v, hv⟩
    omega
  have hpot : BK.alpha G t.left ≤ BK.alpha G s.left := by
    simpa only [State.value, hr, hcard, Nat.add_le_add_iff_right] using hle
  refine (BK.State.ExchangeLeft.mk (hv) (hw) (⟨hl ▸ t.freeLeft, ?_⟩) (hl) (hr) (hz))
  unfold BK.marginal
  rw [erase_insert hvL, ← hl]
  omega

set_option maxHeartbeats 1000000 in
private lemma coordinate_step {s t : State G} {v : V} (hv : v ∈ s.vacancies) (b : Bool)
    (other : t.side (!b) = s.side (!b))
    (action : t.side b = insert v (s.side b) ∧ t.vacancies = s.vacancies.erase v ∨
      ¬FiveFree G (insert v (s.side b)) ∧ ∃ w ∈ s.side b,
        t.side b = (insert v (s.side b)).erase w ∧
          t.vacancies = insert w (s.vacancies.erase v) ∧ t.value ≤ s.value) :
    FirstStep s t := by
  rcases action with ⟨fill, vac⟩ | ⟨blocked, w, hw, exchange, vac, score⟩
  · cases b
    · have ho : s.OpenLeft v := by
        change t.left = insert v s.left at fill
        change FiveFree G (insert v s.left)
        rw [← fill]
        exact t.freeLeft
      have he : t = s.fillLeft hv ho := coords_inj (Prod.ext fill (Prod.ext other vac))
      exact he.symm ▸ FirstStep.fillLeft hv ho
    · have ho : s.swap.OpenLeft v := by
        change t.right = insert v s.right at fill
        change FiveFree G (insert v s.right)
        rw [← fill]
        exact t.freeRight
      have he : t = (s.swap.fillLeft hv ho).swap := coords_inj (Prod.ext other (Prod.ext fill vac))
      exact he.symm ▸ FirstStep.fillRight hv ho
  · cases b
    · have he : s.ExchangeLeft t v w := exchange_of_coordinates hv hw exchange other vac score
      exact FirstStep.exchange (VacancyStep.left (a := (s, v)) (b := (t, w)) he blocked)
    · have hSwap : t.swap.value ≤ s.swap.value := by
        change BK.alpha G t.right + BK.alpha G t.left + _ ≤
          BK.alpha G s.right + BK.alpha G s.left + _
        rw [add_comm (BK.alpha G t.right), add_comm (BK.alpha G s.right)]
        exact score
      have he : s.swap.ExchangeLeft t.swap v w := exchange_of_coordinates hv hw exchange other vac hSwap
      exact FirstStep.exchange (VacancyStep.right (a := (s, v)) (b := (t, w)) he blocked)

end BK.State

namespace BK.State

open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma FirstFamily.anchored_from_triples (F : FirstFamily G) (hG : Host G)
    (rule : let F := Finset V
let k (Q:F) := G.IsClique (Q:Set V)
let c (Q:F) := k Q ∧ Q.card=5
let free (X:F) := ∀ Q⊆X, ¬ c Q
let a (X:F) := (Finset.univ.filter fun B:Finset F =>
  (∀ Q∈B, k Q ∧ Q.card=4 ∧ Q⊆X) ∧ (B:Set F).PairwiseDisjoint id).sup
  (fun B => (G.edgeFinset∩(X\B.biUnion id).sym2).card+7*B.card)
let S := F×F×F
let u (s:S) (i:Bool) := if i then s.2.1 else s.1
let ok (s:S) := Disjoint s.1 s.2.1∧Disjoint s.1 s.2.2∧Disjoint s.2.1 s.2.2∧
  s.1∪s.2.1∪s.2.2=Finset.univ∧free s.1∧free s.2.1
let p (s:S) := a s.1+a s.2.1+5*s.2.2.card
let step (s t:S) := ok t∧∃ v∈s.2.2,∃ i, u t (!i)=u s (!i) ∧
  (u t i=insert v (u s i)∧t.2.2=s.2.2.erase v ∨
   ¬free (insert v (u s i))∧∃ w∈u s i,u t i=(insert v (u s i)).erase w∧
      t.2.2=insert w (s.2.2.erase v)∧p t≤p s)
let r := Relation.ReflTransGen (fun A B:F => c A∧c B∧4≤(A∩B).card)
let cls (Q:F) (C:F) := ∀ x, x∈C ↔ ∃ B, r Q B∧c B∧x∈B
let tip (C:F) (x:V) := ∃ A T, C=A∪T∧k A∧4≤A.card∧2≤T.card∧
  (∀ x∈T,∀ y∈T,¬G.Adj x y)∧(∀ y∈A,∀ z∈T,G.Adj y z)∧A.card+T.card≤8∧x∈T∧
  ∀ z,(∀ y∈A,G.Adj z y)→z∈T
∀ (D:Set S) (L:Bool→Set F), D.Nonempty →
(∀ s∈D,ok s∧s.2.2.card≤1∧∀ t,ok t→p s≤p t) →
(∀ s∈D,∀ t,step s t→t∈D) →
(∀ s∈D,∀ i,∀ C∈L i,let Q:=u s i∩C; k Q∧Q.card=4∧∃ B,c B∧Q⊆B∧cls B C) →
∃ s∈D,∃ (H:Bool→F) (l:Bool→V→F),
  let h (t:S) := ∀ i,H i⊆u t i
  h s ∧ (∀ i, Set.InjOn (l i) (H i:Set V) ∧ ∀ x∈H i,l i x∈L i∧tip (l i x) x) ∧
  (∀ t∈D,h t→∀ i,∀ C∈L i,∀ x∈u t i,tip C x→x∈H i) ∧
  ∃ t∈D,h t∧t.2.2=∅∧Relation.ReflTransGen (fun x y=>step x y∧h y) s t) :
    ∃ s ∈ F.carrier, ∃ H : Bool → Finset V, ∃ _ : F.Anchors H,
      Holds H s ∧ F.MaximalTips H ∧
        ∃ t ∈ F.carrier, HeldReach H s t ∧ Holds H t ∧ t.vacancies = ∅ := by
  classical
  have solve := rule
  dsimp only at solve
  let S := Finset V × Finset V × Finset V
  let coord (s : State G) : S := (s.left, s.right, s.vacancies)
  let ok (s : S) := Disjoint s.1 s.2.1 ∧ Disjoint s.1 s.2.2 ∧ Disjoint s.2.1 s.2.2 ∧
    s.1 ∪ s.2.1 ∪ s.2.2 = Finset.univ ∧ BK.FiveFree G s.1 ∧ BK.FiveFree G s.2.1
  let decode (s : S) (h : ok s) : State G :=
    (BK.State.mk (s.1) (s.2.1) (s.2.2) (h.1) (h.2.1) (h.2.2.1) (h.2.2.2.1) (h.2.2.2.2.1) (h.2.2.2.2.2))
  have lawful (s : State G) : ok (coord s) :=
    ⟨s.sepSides, s.sepLeft, s.sepRight, s.cover, s.freeLeft, s.freeRight⟩
  let a (X : Finset V) := (Finset.univ.filter fun B : Finset (Finset V) =>
    (∀ Q ∈ B, G.IsClique (Q : Set V) ∧ Q.card = 4 ∧ Q ⊆ X) ∧
      (B : Set (Finset V)).PairwiseDisjoint id).sup
      (fun B => (G.edgeFinset ∩ (X \ B.biUnion id).sym2).card + 7 * B.card)
  let p (s : S) := a s.1 + a s.2.1 + 5 * s.2.2.card
  have alpha (X : Finset V) : a X = BK.alpha G X := by
    have hfilter : Finset.univ.filter (fun B : Finset (Finset V) =>
        (∀ Q ∈ B, G.IsClique (Q : Set V) ∧ Q.card = 4 ∧ Q ⊆ X) ∧
          (B : Set (Finset V)).PairwiseDisjoint id) = BK.packings G X := by
      ext B
      simp only [BK.packings, mem_filter, mem_univ, true_and]
      exact ⟨fun h => (BK.Packing.mk (fun Q hQ => ⟨(h.1 Q hQ).1, (h.1 Q hQ).2.1⟩) (
        fun Q hQ => (h.1 Q hQ).2.2) (h.2)),
        fun h => ⟨fun Q hQ => ⟨(h.blocks Q hQ).1, (h.blocks Q hQ).2, h.inside Q hQ⟩,
          h.disjoint⟩⟩
    exact congrArg (fun B => B.sup (BK.packValue G X)) hfilter
  have score (s : State G) : p (coord s) = s.value := by
    change a s.left + a s.right + _ = _
    rw [alpha, alpha]
    rfl
  let D : Set S := coord '' F.carrier
  let L (b : Bool) : Set (Finset V) := {Q | F.Active b Q}
  have nonempty : D.Nonempty := by
    obtain ⟨s, hs, _⟩ := F.full
    exact ⟨coord s, s, hs, rfl⟩
  have validRaw : ∀ s ∈ D, ok s ∧ s.2.2.card ≤ 1 ∧ ∀ t, ok t → p s ≤ p t := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨lawful s, F.one_vacancy s hs, fun t ht => ?_⟩
    have htEq : coord (decode t ht) = t := rfl
    rw [← htEq, score, score]
    exact F.primary s hs (decode t ht)
  specialize solve D L nonempty validRaw
  have applied := solve (by
    rintro _ ⟨s, hs, rfl⟩ raw ⟨hok, v, hv, i, opposite, action⟩
    let t := decode raw hok
    have coord_t : coord t = raw := rfl
    refine ⟨t, F.closed hs (coordinate_step hv i opposite ?_), coord_t⟩
    refine action.imp (fun h => h) ?_
    rintro ⟨hb, w, hw, hm, hV, hP⟩
    exact ⟨hb, w, hw, hm, hV, by rw [← score, ← score]; exact hP⟩
  ) (by
    rintro _ ⟨s, hs, rfl⟩ i Q hQ
    obtain ⟨_, hPack, B, hB, hBQ, hEq⟩ := F.l44_active_pack hG hs hQ
    exact ⟨hPack.1, hPack.2, B, hB, hBQ, fun x => hEq ▸ mem_fiveClass⟩
  )
  obtain ⟨_, _, H, labels, _, ha, hmax, _, ⟨t, ht, rfl⟩, hHold, hFull, _⟩ := applied
  have anchors : F.Anchors H := by
    refine (BK.State.FirstFamily.Anchors.mk (labels) ((fun b => (ha b).1)) ((fun i x hx => ((ha i).2 x hx).1)) (?_))
    intro i x hx
    obtain ⟨B, T, he, hClique, h4, h2, hInd, hJoin, h8, hT, hMax⟩ := ((ha i).2 x hx).2
    exact ⟨B, T, he, Core.mk hClique h4 hInd h2 hJoin h8, hT, hMax⟩
  refine ⟨t, ht, H, anchors, hHold, ?_, t, ht, .refl, hHold, hFull⟩
  intro u hu hHu i Q B T hQ he hCore hMax x hx
  exact hmax (coord u) ⟨u, hu, rfl⟩ hHu i Q hQ x (mem_inter.mp hx).1
    ⟨B, T, he, hCore.hC, hCore.c4, hCore.t2, hCore.hT,
      hCore.hCT, hCore.s8, (mem_inter.mp hx).2, hMax⟩


end BK.State

namespace BK

variable [HasOreCatalog]
open Finset State
open scoped BigOperators Classical

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

section Charging

variable {Position Group Vertex : Type} [Fintype Group] [DecidableEq Group]
  [Fintype Vertex] [DecidableEq Vertex]

theorem l84_fixed_domains
    (spare : Position → Group → Finset Vertex) (capacity : Group → ℕ)
    (move : Group → Group → Vertex → Vertex → Position → Position → Prop)
    (valid : Position → Finset (Group × Vertex) → (Group × Vertex → Group) → Prop)
    (empty : ∀ a owner, valid a ∅ owner)
    (spare_card : ∀ a i, (spare a i).card = capacity i)
    (source_spare : ∀ a L owner, valid a L owner → ∀ k ∈ L, k.2 ∈ spare a k.1)
    (move_source : ∀ i j x y a b, move i j x y a b → x ∉ spare a i ∧ y ∈ spare a i)
    (outside : ∀ i j x y a b, move i j x y a b → ∀ k, k ≠ i → spare b k = spare a k)
    (both : ∀ i j x y a b, move i j x y a b → ∃ u v c, move j i u v a c)
    (choose_spare : ∀ i j x y a b, move i j x y a b →
      ∀ z ∈ spare a i, ∃ c, move i j x z a c)
    (capacity_bound : ∀ a L owner, valid a L owner →
      ∀ i, (L.filter (fun k => owner k = i)).card ≤ capacity i)
    (strict : ∀ a L owner, valid a L owner → ∀ i j x y b, move i j x y a b →
      (L.filter (fun k => owner k = j)).card < capacity j)
    (advance : ∀ a L owner, valid a L owner → ∀ i j x y b, move i j x y a b →
      valid b (insert (i,x) (L.erase (i,y))) (Function.update owner (i,x) j))
    (s : Position) :
    ∃ a, Relation.ReflTransGen (fun a b => ∃ i j x y, move i j x y a b) s a ∧
      ∀ i j x y b, ¬ move i j x y a b := by
  classical
  let step (i : Group) (a b : Position) := ∃ j x y, move i j x y a b
  let reach := Relation.ReflTransGen (fun a b => ∃ i, step i a b)
  let active (a : Position) := univ.filter (fun i => ∃ b c, reach a b ∧ step i b c)
  obtain ⟨a,ha,hStable⟩ := stabilize_conflict_groups step s
  change reach s a at ha
  change ∀ b, reach a b → active b = active a at hStable
  let A := active a
  let P (n : ℕ) := ∃ b L owner, reach a b ∧ valid b L owner ∧
    (∀ k ∈ L, owner k ∈ A) ∧ L.card = n
  let n := Nat.findGreatest P (Fintype.card (Group × Vertex))
  have hn : P n := Nat.findGreatest_spec (Nat.zero_le _)
    ⟨a,∅,Prod.fst,.refl,empty _ _,by simp,rfl⟩
  obtain ⟨b,L,owner,hb,hL,hOwner,hCard⟩ := hn
  have hNext {p : Position} {K : Finset (Group × Vertex)} {o : Group × Vertex → Group}
      (hp : reach a p) (hK : valid p K o) (ho : ∀ k ∈ K, o k ∈ A)
      (hN : K.card = n) {i j x y q} (hm : move i j x y p q) :
      (i,y) ∈ K ∧ reach a q ∧
        valid q (insert (i,x) (K.erase (i,y))) (Function.update o (i,x) j) ∧
        (∀ k ∈ insert (i,x) (K.erase (i,y)), Function.update o (i,x) j k ∈ A) ∧
        (insert (i,x) (K.erase (i,y))).card = n := by
    have hNew : (i,x) ∉ K := fun h => (move_source i j x y p q hm).1
      (source_spare p K o hK (i,x) h)
    have hq : reach a q := hp.tail ⟨i,j,x,y,hm⟩
    have hV := advance p K o hK i j x y q hm
    have hJ : j ∈ A := by
      obtain ⟨u,v,c,hc⟩ := both i j x y p q hm
      exact mem_filter.mpr ⟨mem_univ _,p,c,hp,i,u,v,hc⟩
    have hO : ∀ k ∈ insert (i,x) (K.erase (i,y)), Function.update o (i,x) j k ∈ A := by
      intro k hk
      rcases mem_insert.mp hk with h | h
      · subst k; simpa using hJ
      · have hne : k ≠ (i,x) := fun he => hNew (he ▸ mem_of_mem_erase h)
        rw [Function.update_of_ne hne]
        exact ho k (mem_of_mem_erase h)
    have hy : (i,y) ∈ K := by
      by_contra hnY
      rw [erase_eq_of_notMem hnY] at hV hO
      have he : (insert (i,x) K).card = n + 1 := by rw [card_insert_of_notMem hNew,hN]
      have hBound : n + 1 ≤ Fintype.card (Group × Vertex) := he ▸ card_le_univ _
      have hP : P (n + 1) := ⟨q,_,_,hq,hV,hO,he⟩
      have hLe := Nat.le_findGreatest hBound hP
      omega
    have hEq := card_erase_add_one hy
    refine ⟨hy,hq,hV,hO,?_⟩
    rw [card_insert_of_notMem (fun h => hNew (mem_of_mem_erase h)),hEq,hN]
  have hCarry {p : Position} (hp : reach b p) {i : Group} {z : Vertex}
      (hSp : z ∈ spare b i) (hUn : (i,z) ∉ L) :
      ∃ K o, valid p K o ∧ (∀ k ∈ K, o k ∈ A) ∧ K.card = n ∧
        z ∈ spare p i ∧ (i,z) ∉ K := by
    induction hp with
    | refl => exact ⟨L,owner,hL,hOwner,hCard,hSp,hUn⟩
    | @tail p q hp hm ih =>
      obtain ⟨K,o,hK,ho,hN,hSp,hUn⟩ := ih
      obtain ⟨k,j,x,y,hm⟩ := hm
      have hbp := hb.trans hp
      have hne : k ≠ i := by
        rintro rfl
        obtain ⟨r,hr⟩ := choose_spare k j x y p q hm z hSp
        exact hUn (hNext hbp hK ho hN hr).1
      obtain ⟨_,_,hV,hO,hEq⟩ := hNext hbp hK ho hN hm
      refine ⟨_,_,hV,hO,hEq, (outside k j x y p q hm i (Ne.symm hne)).symm ▸ hSp,?_⟩
      intro h
      exact (mem_insert.mp h).elim (fun he => hne (congrArg Prod.fst he).symm)
        (fun he => hUn (mem_of_mem_erase he))
  have hEvery : ∀ i ∈ A, ∀ z ∈ spare b i, (i,z) ∈ L := by
    intro i hi z hz
    by_contra hnz
    have hi' : i ∈ active b := (hStable b hb).symm ▸ hi
    obtain ⟨p,q,hp,j,x,y,hm⟩ := (mem_filter.mp hi').2
    obtain ⟨K,o,hK,ho,hN,hz',hnz'⟩ := hCarry hp hz hnz
    obtain ⟨r,hr⟩ := choose_spare i j x y p q hm z hz'
    exact hnz' (hNext (hb.trans hp) hK ho hN hr).1
  have hSpares : A.sigma (spare b) ⊆ L.map
      (Equiv.sigmaEquivProd Group Vertex).symm.toEmbedding := by
    intro k hk
    exact mem_map.mpr ⟨(k.1,k.2),hEvery k.1 (mem_sigma.mp hk).1 k.2 (mem_sigma.mp hk).2,rfl⟩
  have hSum : (∑ i ∈ A, capacity i) ≤ L.card := by
    have h := card_le_card hSpares
    rw [card_sigma,card_map] at h
    simpa only [spare_card] using h
  have hTotal := card_eq_sum_card_fiberwise (f := owner) hOwner
  have hSat := l84_saturated A (fun i => (L.filter (fun k => owner k = i)).card) capacity
    (fun i _ => capacity_bound b L owner hL i) (hTotal ▸ hSum)
  refine ⟨b,ha.trans hb,fun i j x y q hm => ?_⟩
  obtain ⟨u,v,c,hc⟩ := both i j x y b q hm
  have hj : j ∈ A := mem_filter.mpr ⟨mem_univ _,b,c,hb,i,u,v,hc⟩
  exact (Nat.not_lt_of_ge (hSat j hj).ge) (strict b L owner hL i j x y q hm)

end Charging

section Domains

variable {J : SimpleGraph V} [DecidableRel J.Adj]
  {F : FirstFamily G} {M : MarkMatching G} {H : Bool → Finset V}
  {I : MarkIndexing F M} {root base : State G}

namespace ConflictDomain

variable {D : Finset V} (d : ConflictDomain F M H D)

end ConflictDomain

lemma support_class_of_same_group (hG : Host G) {s : State G}
    (hs : s.Primary) {Q : Finset V} {x y : V} (hx : x ∈ s.group Q)
    (hy : y ∈ s.group Q) : s.supportClass x = s.supportClass y := by
  obtain ⟨hxR,hxQ⟩ := mem_group_bk.mp hx
  obtain ⟨hyR,hyQ⟩ := mem_group_bk.mp hy
  obtain ⟨hxL,hxR⟩ := mem_releasables_bk.mp hxR
  obtain ⟨hyL,hyR⟩ := mem_releasables_bk.mp hyR
  have hX := support_five hG hs hxL hxR
  have hY := support_five hG hs hyL hyR
  have h4 := (releasable_support hG hs hxL hxR).2.2.2.1.2
  rw [hxQ] at hX h4
  rw [hyQ] at hY
  have hstep : FiveStep G (insert x Q) (insert y Q) :=
    ⟨hX,hY,h4 ▸ card_le_card (fun _ h => mem_inter.mpr ⟨mem_insert_of_mem h,mem_insert_of_mem h⟩)⟩
  change fiveClass G (insert x (nb G s.right x)) = fiveClass G (insert y (nb G s.right y))
  rw [hxQ,hyQ]
  exact FiveReach.class_eq (.single hstep)


lemma domain_shores_exchange {s t : State G} {x y : V} {T : Finset V}
    (hl : t.left = insert y (s.left.erase x)) (hr : t.right = insert x (s.right.erase y))
    (hx : x ∈ T) (hy : y ∈ T) :
    t.left ∩ T = insert y ((s.left ∩ T).erase x) ∧
    t.right ∩ T = insert x ((s.right ∩ T).erase y) := by
  constructor
  · ext v; rw [hl]
    simp only [mem_inter,mem_insert,mem_erase]
    by_cases h : v = y
    · subst v; simp [hy]
    · simp [h,and_assoc]
  · ext v; rw [hr]
    simp only [mem_inter,mem_insert,mem_erase]
    by_cases h : v = x
    · subst v; simp [hx]
    · simp [h,and_assoc]

lemma ConflictDomain.fits_exchange {D : Finset V} (d : ConflictDomain F M H D)
    (hG : Host G) {s t : State G} (hp : s.Primary)
    (hFit : d.Fits s) {x y : V} (hx : x ∈ d.selected s) (hy : y ∈ d.spares s)
    (hd : s.DirectReplacement t x y)
    (hGroup : t.group (insert x ((nb G s.right x).erase y)) =
      insert y ((s.group (nb G s.right x)).erase x)) :
    d.Fits t := by
  have info := replacementInfo hG hp hd
  have hX := mem_group_bk.mp (hFit.1 ▸ hx)
  have hDX := hFit.2.2.2.2.1 x hx
  have hIn := domain_shores_exchange info.1 info.2.1 (mem_inter.mp hx).2 (mem_inter.mp hy).2
  have hD := domain_shores_exchange info.1 info.2.1
    ((BK.ConflictDomain.universal d) x (mem_inter.mp hx).2).1 ((BK.ConflictDomain.universal d) y (mem_inter.mp hy).2).1
  have hSel : d.selected t = insert y ((d.selected s).erase x) := hIn.1
  have hGt : d.selected t = t.group (t.right ∩ D) := by
    rw [hSel,hFit.1,hD.2,← hX.2,hGroup]
  have hYQ : y ∈ nb G s.right x := hX.2.symm ▸ mem_inter.mpr
    ⟨(mem_inter.mp hy).1,((BK.ConflictDomain.universal d) y (mem_inter.mp hy).2).1⟩
  have hClass : t.supportClass y = D := (replacement_class_eq hG hp hd hYQ).trans hDX
  have hYS : y ∈ d.selected t := hSel.symm ▸ mem_insert_self _ _
  have hSC : (d.selected t).card = (d.selected s).card := by
    change (t.left ∩ (BK.ConflictDomain.members d)).card = (s.left ∩ (BK.ConflictDomain.members d)).card
    rw [hIn.1]
    rw [card_insert_of_notMem (fun h => disjoint_left.mp s.sepSides
      (mem_inter.mp (mem_of_mem_erase h)).1 (mem_inter.mp hy).1),card_erase_of_mem (show x ∈ s.left ∩ (BK.ConflictDomain.members d) from hx)]
    have := card_pos.mpr ⟨x,show x ∈ s.left ∩ (BK.ConflictDomain.members d) from hx⟩
    omega
  have hRC : (d.spares t).card = (d.spares s).card := by
    change (t.right ∩ (BK.ConflictDomain.members d)).card = (s.right ∩ (BK.ConflictDomain.members d)).card
    rw [hIn.2]
    rw [card_insert_of_notMem (fun h => disjoint_left.mp s.sepSides
      (mem_inter.mp hx).1 (mem_inter.mp (mem_of_mem_erase h)).1),card_erase_of_mem (show y ∈ s.right ∩ (BK.ConflictDomain.members d) from hy)]
    have := card_pos.mpr ⟨y,show y ∈ s.right ∩ (BK.ConflictDomain.members d) from hy⟩
    omega
  exact ⟨hGt,hSC.symm ▸ hFit.2.1,hSC.symm ▸ hFit.2.2.1,hRC.trans hFit.2.2.2.1,
    fun v hv => (support_class_of_same_group hG info.2.2.2.1 (hGt ▸ hv) (hGt ▸ hYS)).trans
      hClass,hFit.2.2.2.2.2⟩



lemma ConflictDomain.fits_other_exchange {D E : Finset V} (d : ConflictDomain F M H D)
    (e : ConflictDomain F M H E) (hG : Host G) {s t : State G} (hp : s.Primary)
    (hd : d.Fits s) (he : e.Fits s) (hne : D ≠ E)
    {x y : V} (hx : x ∈ d.selected s) (hy : y ∈ d.spares s)
    (hm : s.DirectReplacement t x y)
    (hGroups : ∀ C, C ⊆ s.right → C ≠ nb G s.right x → t.group C = s.group C) :
    e.Fits t ∧ e.selected t = e.selected s ∧ e.spares t = e.spares s := by
  have hX := mem_group_bk.mp (hd.1 ▸ hx)
  have hD := hd.2.2.2.2.1 x hx
  obtain ⟨z,hz⟩ : (e.selected s).Nonempty := card_pos.mp (by have := he.2.2.1; omega)
  have hZ := mem_group_bk.mp (he.1 ▸ hz)
  have hE := he.2.2.2.2.1 z hz
  have hQ : nb G s.right z ≠ nb G s.right x := by
    intro h
    have hg : z ∈ s.group (nb G s.right x) := mem_group_bk.mpr ⟨hZ.1,h⟩
    have hxg : x ∈ s.group (nb G s.right x) := mem_group_bk.mpr ⟨hX.1,rfl⟩
    exact hne (hD.symm.trans ((support_class_of_same_group hG hp hg hxg).symm.trans hE))
  have hDisj : Disjoint D E := by
    rw [← hD,← hE]
    exact l75_classes_disjoint hG hp hX.1 hZ.1 (Ne.symm hQ)
      (hD.symm ▸ hd.2.2.2.2.2) (hE.symm ▸ he.2.2.2.2.2)
  have hxE : x ∉ E := fun h => disjoint_left.mp hDisj ((BK.ConflictDomain.universal d) x (mem_inter.mp hx).2).1 h
  have hyE : y ∉ E := fun h => disjoint_left.mp hDisj ((BK.ConflictDomain.universal d) y (mem_inter.mp hy).2).1 h
  have hCut {T A : Finset V} {a b : V} (ha : a ∉ A) (hb : b ∉ A) :
      (insert a (T.erase b)) ∩ A = T ∩ A := by
    ext v
    simp only [mem_inter,mem_insert,mem_erase]
    by_cases h₁ : v = a
    · subst v; simp [ha]
    by_cases h₂ : v = b
    · subst v; simp [hb]
    simp [h₁,h₂,and_assoc]
  have info := replacementInfo hG hp hm
  have hSel : e.selected t = e.selected s := by
    change t.left ∩ (BK.ConflictDomain.members e) = s.left ∩ (BK.ConflictDomain.members e)
    rw [info.1,hCut (fun h => hyE ((BK.ConflictDomain.universal e) y h).1) (fun h => hxE ((BK.ConflictDomain.universal e) x h).1)]
  have hSp : e.spares t = e.spares s := by
    change t.right ∩ (BK.ConflictDomain.members e) = s.right ∩ (BK.ConflictDomain.members e)
    rw [info.2.1,hCut (fun h => hxE ((BK.ConflictDomain.universal e) x h).1) (fun h => hyE ((BK.ConflictDomain.universal e) y h).1)]
  have hRight : t.right ∩ E = s.right ∩ E := by rw [info.2.1,hCut hxE hyE]
  have hSame := hGroups (s.right ∩ E) inter_subset_left (hZ.2 ▸ hQ)
  refine ⟨⟨?_, by rw [hSel]; exact he.2.1, hSel.symm ▸ he.2.2.1,
    hSp.symm ▸ he.2.2.2.1,?_,he.2.2.2.2.2⟩,hSel,hSp⟩
  · rw [hSel,hRight,hSame]
    exact he.1
  · intro v hv
    have hv' : v ∈ e.selected s := hSel ▸ hv
    have hv₁ := (mem_group_bk.mp (he.1 ▸ hv')).2
    have hv₂ := (mem_group_bk.mp (hSame.symm ▸ (he.1 ▸ hv'))).2
    change fiveClass G (insert v (nb G t.right v)) = E
    rw [hv₂,← hv₁]
    exact he.2.2.2.2.1 v hv'


lemma ConflictDomain.packet_excluded (trialLaw : BKColoringLaws.DomainTrial G) (packetExclusion : (∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {P D C : Finset V} {x z : V} (hPD : P ⊆ D) (hx : x ∈ D) (hxP : x ∉ P)
    (hz : z ∈ C) (hPacket : s.Packet C) (hxz : G.Adj x z)
    (hQualified : (nb G D z).card ≤ P.card)
    (hShare : s.SharesSupport)
    (hTrial : ∀ v ∈ P, ∃ t, s.DirectReplacement t v x ∧ x ∈ nb G s.right v ∧ t.SharesSupport)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left),
    Disjoint C S)) (pairedExhaustion : (∀ (F : FirstFamily G)
    {C D : Finset V} (hp : F.PairedIndex C D) {s : State G} (hs : s ∈ F.carrier),
    (s.left ∩ C).card = 4 ∧ (s.right ∩ D).card = 4 ∧
    (s.left ∩ C) ∪ (s.right ∩ D) = C ∪ D ∧
    LabelledPack (G := G) s.left (s.left ∩ C) C ∧
    LabelledPack (G := G) s.right (s.right ∩ D) D)) {D : Finset V} (d : ConflictDomain F M H D)
    (h1 : DensityH1) (hG : Host G) (ha : F.Anchors H) (hTips : F.MaximalTips H)
    (hAd : I.Admissible H root) (hGeom : I.FullSupportGeometry H root base)
    {s : State G} (hs : I.BalancedState H root base s) (hFit : d.Fits s)
    {x z : V} {C S : Finset V} (hx : x ∈ d.spares s) (hz : z ∈ C)
    (hC : s.Packet C) (hxz : G.Adj x z) (hQual : (nb G (BK.ConflictDomain.members d) z).card ≤ (BK.ConflictDomain.capacity d) + 1)
    (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left) : Disjoint C S := by
  have hNot : x ∉ d.selected s := fun h =>
    disjoint_left.mp s.sepSides (mem_inter.mp h).1 (mem_inter.mp hx).1
  have hShare : s.SharesSupport := hGeom.1 s hs.1 false
  refine packetExclusion (F.primary s hs.1.1) inter_subset_right (mem_inter.mp hx).2 hNot
    hz hC hxz (hFit.2.1 ▸ hQual) hShare ?_ hJ hJG hS
  intro v hv
  obtain ⟨hy,t,ht,hm⟩ := trialLaw pairedExhaustion d hG ha hTips hAd hs hFit hv hx
  exact ⟨t,hm,hy,hGeom.1 t ht.1 false⟩

end Domains

section PacketMoves

variable {F : FirstFamily G} {M : MarkMatching G} {H : Bool → Finset V}
  {I : MarkIndexing F M} {root base : State G}
  {Group : Type} [Fintype Group] [DecidableEq Group]
  {cl : Group ↪ Finset V} (domains : ∀ i, ConflictDomain F M H (cl i))

structure DomainPosition (I : MarkIndexing F M) (root base : State G) where
  state : State G
  optimal : I.OptimalState H root base state
  fits : ∀ i, (domains i).Fits state

variable {domains}

/-- The original degree-five vertices retained by detachable-clique suppression. -/
noncomputable def survivingHighs (J : SimpleGraph V) [DecidableRel J.Adj]
    (S P : Finset V) : Finset V := by
  classical
  exact P.filter fun z => (nb J S z).card = 5 ∧ ¬ DetachableEndpoint J S z

@[simp] lemma mem_survivingHighs {J : SimpleGraph V} [DecidableRel J.Adj]
    {S P : Finset V} {z : V} :
    z ∈ survivingHighs J S P ↔ z ∈ P ∧ (nb J S z).card = 5 ∧ ¬ DetachableEndpoint J S z := by
  classical
  exact mem_filter

structure PacketConflict (s : State G) (i j : Group) (x u : V) where
  graph : SimpleGraph V
  [dec : DecidableRel graph.Adj]
  vertices : Finset V
  critical : Critical4 graph vertices
  subgraph : graph ≤ G
  shore : vertices ⊆ s.left
  xSelected : x ∈ (domains i).selected s
  uSelected : u ∈ (domains j).selected s
  xIn : x ∈ vertices
  uIn : u ∈ vertices
  xHigh : (nb graph vertices x).card = 5
  uHigh : (nb graph vertices u).card = 5
  xPeers : 2 ≤ (survivingHighs graph vertices ((domains i).selected s)).card
  uPeers : 2 ≤ (survivingHighs graph vertices ((domains j).selected s)).card
  xSurvives : ¬ DetachableEndpoint graph vertices x
  uSurvives : ¬ DetachableEndpoint graph vertices u
  distinct : x ≠ u
  packet : Finset V
  isPacket : s.Packet packet
  first : V
  second : V
  firstIn : first ∈ packet
  secondIn : second ∈ packet
  firstAdj : G.Adj x first
  secondAdj : G.Adj u second
  firstOutside : first ∉ cl i
  secondOutside : second ∉ cl j
  firstQualified : (nb G (BK.ConflictDomain.members (domains i)) first).card ≤ (BK.ConflictDomain.capacity (domains i)) + 1
  secondQualified : (nb G (BK.ConflictDomain.members (domains j)) second).card ≤ (BK.ConflictDomain.capacity (domains j)) + 1

def PacketConflict.reverse {s : State G} {i j : Group} {x u : V}
    (c : PacketConflict (domains := domains) s i j x u) :
    PacketConflict (domains := domains) s j i u x := by
  letI := c.dec
  exact ⟨c.graph,c.vertices,c.critical,c.subgraph,c.shore,c.uSelected,c.xSelected,c.uIn,c.xIn,
    c.uHigh,c.xHigh,c.uPeers,c.xPeers,c.uSurvives,c.xSurvives,c.distinct.symm,c.packet,
    c.isPacket,c.second,c.first,c.secondIn,c.firstIn,c.secondAdj,c.firstAdj,
    c.secondOutside,c.firstOutside,c.secondQualified,c.firstQualified⟩

def DomainPosition.move (i j : Group) (x y : V)
    (a b : DomainPosition domains I root base) : Prop :=
  ∃ u, Nonempty (PacketConflict (domains := domains) a.state i j x u) ∧
    y ∈ (domains i).spares a.state ∧ I.DirectedMove H root base a.state b.state x y ∧
    b.state.fixed = a.state.fixed ∧
    (∀ k ≠ i, (domains k).spares b.state = (domains k).spares a.state)

private lemma surviving_move_with_preservation {J : SimpleGraph V} [DecidableRel J.Adj] (directed : BKMovePremises.DirectedPreservation G) (h1 : DensityH1) (hG : Host G)
    {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {root base s t : State G} (hAd : I.Admissible H root)
    (hGeom : I.FullSupportGeometry H root base)
    (hs : I.OptimalState H root base s) (ht : I.BalancedState H root base t)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x y : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hEnd : ¬ DetachableEndpoint J S x)
    (hGroup : 2 ≤ (s.group (nb G s.right x)).card)
    (hd : s.DirectReplacement t x y) (hy : y ∈ nb G s.right x) :
    let Q := nb G s.right x
    let R := insert x (Q.erase y)
    I.DirectedMove H root base s t x y ∧ I.OptimalState H root base t ∧
      t.fixed = s.fixed ∧ t.group R = insert y ((s.group Q).erase x) ∧
      (∀ C, C ⊆ s.right → C ≠ Q → t.group C = s.group C) ∧
      t.groupCarrier R = s.groupCarrier Q := by
  classical
  let Q := nb G s.right x
  have hxR := mem_releasables_bk.mpr ⟨hd.occupied,hd.releasable⟩
  have hxP : x ∈ s.group Q := mem_group_bk.mpr ⟨hxR,rfl⟩
  have hNon : ((s.group Q).erase x).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem hxP]
    exact Nat.sub_pos_of_lt hGroup)
  obtain ⟨v,hv⟩ := hNon
  obtain ⟨hvR,hvQ⟩ := mem_group_bk.mp (mem_of_mem_erase hv)
  have hm : I.DirectedMove H root base s t x y :=
    ⟨hs,ht,hd,hy,⟨J,inferInstance,S,hJ,hJG,hS,hx,hx5,Or.inl hEnd⟩,
      v,mem_erase.mpr ⟨(mem_erase.mp hv).1,hvR⟩,hvQ⟩
  obtain ⟨hOpt,hOrd,hRel,_⟩ := directed h1 hG I ha hTips hAd hGeom hm
  have hp := F.primary s hs.1.1.1.1
  have hShare : s.SharesSupport := hGeom.1 s hs.1.1.1 false
  exact ⟨hm,hOpt,l74_fixed_of_exchange hG hp hd hy hOrd hRel,
    groups_after_move hG hp hd hy hShare hJ hJG hS hx hRel⟩

lemma DomainPosition.can_move (trialLaw : BKColoringLaws.DomainTrial G) (directed : BKMovePremises.DirectedPreservation G) (pairedExhaustion : (∀ (F : FirstFamily G)
    {C D : Finset V} (hp : F.PairedIndex C D) {s : State G} (hs : s ∈ F.carrier),
    (s.left ∩ C).card = 4 ∧ (s.right ∩ D).card = 4 ∧
    (s.left ∩ C) ∪ (s.right ∩ D) = C ∪ D ∧
    LabelledPack (G := G) s.left (s.left ∩ C) C ∧
    LabelledPack (G := G) s.right (s.right ∩ D) D)) (h1 : DensityH1) (hG : Host G) (ha : F.Anchors H)
    (hTips : F.MaximalTips H) (hAd : I.Admissible H root)
    (hGeom : I.FullSupportGeometry H root base)
    {a : DomainPosition domains I root base} {i j : Group} {x u y : V}
    (c : PacketConflict (domains := domains) a.state i j x u)
    (hy : y ∈ (domains i).spares a.state) :
    ∃ b : DomainPosition domains I root base, DomainPosition.move i j x y a b := by
  letI := c.dec
  have hb := a.optimal.1.1
  have hp := F.primary a.state hb.1.1
  obtain ⟨hyQ,t,ht,hd⟩ := trialLaw pairedExhaustion (domains i) hG ha hTips hAd hb (a.fits i) c.xSelected hy
  have hQ := (mem_group_bk.mp ((a.fits i).1 ▸ c.xSelected)).2
  have hP : 2 ≤ (a.state.group (nb G a.state.right x)).card := by
    rw [hQ,← (a.fits i).1]
    exact (a.fits i).2.2.1
  obtain ⟨hm,hOpt,hFix,hGroup,hGroups,_⟩ := surviving_move_with_preservation directed h1 hG I ha hTips hAd hGeom
    a.optimal ht c.critical c.subgraph c.shore c.xIn c.xHigh c.xSurvives hP hd hyQ
  have hOther (k : Group) (hn : k ≠ i) :=
    (domains i).fits_other_exchange (domains k) hG hp (a.fits i) (a.fits k)
      (fun he => hn (cl.injective he).symm) c.xSelected hy hd hGroups
  have hFit (k : Group) : (domains k).Fits t := by
    by_cases hn : k = i
    · rw [hn]
      exact (domains i).fits_exchange hG hp (a.fits i) c.xSelected hy hd hGroup
    · exact (hOther k hn).1
  exact ⟨⟨t,hOpt,hFit⟩,u,⟨c⟩,hy,hm,hFix,fun k hn => (hOther k hn).2.2⟩


lemma packets_disjoint_of_ne {s : State G} {C E : Finset V}
    (hC : s.Packet C) (hE : s.Packet E) (hne : C ≠ E) : Disjoint C E := by
  classical
  by_contra hDis
  have hMeet : (C ∩ E).Nonempty := nonempty_iff_ne_empty.mpr
    (fun h => hDis (disjoint_iff_inter_eq_empty.mpr h))
  have hSub {A B : Finset V} (hA : s.Packet A) (hB : s.Packet B)
      (hAB : (A ∩ B).Nonempty) : A ⊆ B := by
    by_contra hn
    refine hA.2.1.2 (A ∩ B) inter_subset_left hAB (fun he => hn (he ▸ inter_subset_right)) ?_
    intro v hv w hw hadj
    exact hB.2.2 v (mem_inter.mp hv).2 w (mem_sdiff.mpr
      ⟨hA.1 (mem_sdiff.mp hw).1,fun h => (mem_sdiff.mp hw).2
        (mem_inter.mpr ⟨(mem_sdiff.mp hw).1,h⟩)⟩) hadj
  exact hne (Subset.antisymm (hSub hC hE hMeet) (hSub hE hC (inter_comm C E ▸ hMeet)))

structure PacketLedger (a : DomainPosition domains I root base)
    (L : Finset (Group × V)) (owner : Group × V → Group)
    (target first second : Group × V → V) (packet : Group × V → Finset V) : Prop where
  spare : ∀ k ∈ L, k.2 ∈ (domains k.1).spares a.state
  selected : ∀ k ∈ L, target k ∈ (domains (owner k)).selected a.state
  isPacket : ∀ k ∈ L, a.state.Packet (packet k)
  firstIn : ∀ k ∈ L, first k ∈ packet k
  secondIn : ∀ k ∈ L, second k ∈ packet k
  firstAdj : ∀ k ∈ L, G.Adj k.2 (first k)
  secondAdj : ∀ k ∈ L, G.Adj (target k) (second k)
  qualified : ∀ k ∈ L, (nb G (BK.ConflictDomain.members (domains k.1)) (first k)).card ≤ (BK.ConflictDomain.capacity (domains k.1)) + 1
  disjoint : (L : Set (Group × V)).PairwiseDisjoint packet
  capacity : ∀ i, (L.filter fun k => owner k = i).card ≤ (BK.ConflictDomain.capacity (domains i))

variable (h1 : DensityH1) (hG : Host G) (ha : F.Anchors H) (hTips : F.MaximalTips H)
  (hAd : I.Admissible H root) (hGeom : I.FullSupportGeometry H root base)


include h1 hG ha hTips hAd hGeom

lemma PacketLedger.excluded (trialLaw : BKColoringLaws.DomainTrial G) (packetExclusion : (∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {P D C : Finset V} {x z : V} (hPD : P ⊆ D) (hx : x ∈ D) (hxP : x ∉ P)
    (hz : z ∈ C) (hPacket : s.Packet C) (hxz : G.Adj x z)
    (hQualified : (nb G D z).card ≤ P.card)
    (hShare : s.SharesSupport)
    (hTrial : ∀ v ∈ P, ∃ t, s.DirectReplacement t v x ∧ x ∈ nb G s.right v ∧ t.SharesSupport)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left),
    Disjoint C S)) (pairedExhaustion : (∀ (F : FirstFamily G)
    {C D : Finset V} (hp : F.PairedIndex C D) {s : State G} (hs : s ∈ F.carrier),
    (s.left ∩ C).card = 4 ∧ (s.right ∩ D).card = 4 ∧
    (s.left ∩ C) ∪ (s.right ∩ D) = C ∪ D ∧
    LabelledPack (G := G) s.left (s.left ∩ C) C ∧
    LabelledPack (G := G) s.right (s.right ∩ D) D)) {a : DomainPosition domains I root base}
    {L : Finset (Group × V)} {owner : Group × V → Group} {target first second packet}
    (h : PacketLedger a L owner target first second packet) {k : Group × V} (hk : k ∈ L)
    {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}
    (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ a.state.left) :
    Disjoint (packet k) S :=
  (domains k.1).packet_excluded (trialLaw := trialLaw) (packetExclusion := packetExclusion) (pairedExhaustion := pairedExhaustion) h1 hG ha hTips hAd hGeom a.optimal.1.1 (a.fits k.1)
    (h.spare k hk) (h.firstIn k hk) (h.isPacket k hk) (h.firstAdj k hk) (h.qualified k hk) hJ hJG hS

lemma PacketLedger.strict_capacity (trialLaw : BKColoringLaws.DomainTrial G) (packetExclusion : (∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {P D C : Finset V} {x z : V} (hPD : P ⊆ D) (hx : x ∈ D) (hxP : x ∉ P)
    (hz : z ∈ C) (hPacket : s.Packet C) (hxz : G.Adj x z)
    (hQualified : (nb G D z).card ≤ P.card)
    (hShare : s.SharesSupport)
    (hTrial : ∀ v ∈ P, ∃ t, s.DirectReplacement t v x ∧ x ∈ nb G s.right v ∧ t.SharesSupport)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left),
    Disjoint C S)) (groupContacts : (∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hGroup : 2 ≤ (s.group (nb G s.right x)).card)
    {A : Finset V} (hA : A ⊆ s.group (nb G s.right x))
    (h5 : ∀ v ∈ A, (nb J S v).card = 5),
    let P := s.group (nb G s.right x)
    2 ≤ P.card ∧ P.card ≤ (s.supportClass x).card - 4 ∧
      (s.supportClass x).card - 4 ≤ 4 ∧ contacts G P (s.left \ S) ≤ P.card - A.card)) (pairedExhaustion : (∀ (F : FirstFamily G)
    {C D : Finset V} (hp : F.PairedIndex C D) {s : State G} (hs : s ∈ F.carrier),
    (s.left ∩ C).card = 4 ∧ (s.right ∩ D).card = 4 ∧
    (s.left ∩ C) ∪ (s.right ∩ D) = C ∪ D ∧
    LabelledPack (G := G) s.left (s.left ∩ C) C ∧
    LabelledPack (G := G) s.right (s.right ∩ D) D)) {a : DomainPosition domains I root base}
    {L : Finset (Group × V)} {owner : Group × V → Group} {target first second packet}
    (h : PacketLedger a L owner target first second packet)
    {i j : Group} {x u : V} (c : PacketConflict (domains := domains) a.state i j x u) :
    (L.filter fun k => owner k = j).card < (BK.ConflictDomain.capacity (domains j)) := by
  letI := c.dec
  let P := (domains j).selected a.state
  have hp := F.primary a.state a.optimal.1.1.1.1
  have hQ := (mem_group_bk.mp ((a.fits j).1 ▸ c.uSelected)).2
  have hP : P = a.state.group (nb G a.state.right u) := (a.fits j).1.trans (congrArg a.state.group hQ.symm)
  let A := survivingHighs c.graph c.vertices P
  have hFilter : A ⊆ P := fun _ h => (mem_survivingHighs.mp h).1
  have hBound := (groupContacts hp c.critical c.subgraph c.shore c.uIn c.uHigh
    (hP ▸ (a.fits j).2.2.1) (hP ▸ hFilter) (fun v hv => (mem_survivingHighs.mp hv).2.1))
  simp only [← hP] at hBound
  have hcap := (a.fits j).2.1
  have h' := l84_charge_bound (S := c.vertices) (s := a.state) (P := P) (A := A)
    (L.filter fun k => owner k = j) target second packet
    (fun k hk => by
      change target k ∈ (domains j).selected a.state
      rw [← (mem_filter.mp hk).2]
      exact h.selected k (mem_filter.mp hk).1)
    (fun k hk => h.secondAdj k (mem_filter.mp hk).1) (fun k hk => by
      have hK := (mem_filter.mp hk).1
      have hMiss := h.excluded (trialLaw := trialLaw) (packetExclusion := packetExclusion) (pairedExhaustion := pairedExhaustion) h1 hG ha hTips hAd hGeom hK c.critical c.subgraph c.shore
      have hIn := h.secondIn k hK
      have hLeft := (mem_sdiff.mp (mem_sdiff.mp ((h.isPacket k hK).1 hIn)).1).1
      exact mem_sdiff.mpr ⟨hLeft,fun hS => disjoint_left.mp hMiss hIn hS⟩)
    (fun k hk => h.secondIn k (mem_filter.mp hk).1)
    (fun _ hk _ hl hn => h.disjoint (mem_filter.mp hk).1 (mem_filter.mp hl).1 hn)
    hBound.2.2.2 hFilter c.uPeers
  change (L.filter fun k => owner k = j).card < (BK.ConflictDomain.capacity (domains j))
  have hEq : P.card - 1 = (BK.ConflictDomain.capacity (domains j)) := by
    change (BK.ConflictDomain.capacity (domains j)) + 1 = P.card at hcap
    omega
  rwa [hEq] at h'

set_option maxHeartbeats 1800000 in
lemma PacketLedger.advance (trialLaw : BKColoringLaws.DomainTrial G) (packetExclusion : (∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {P D C : Finset V} {x z : V} (hPD : P ⊆ D) (hx : x ∈ D) (hxP : x ∉ P)
    (hz : z ∈ C) (hPacket : s.Packet C) (hxz : G.Adj x z)
    (hQualified : (nb G D z).card ≤ P.card)
    (hShare : s.SharesSupport)
    (hTrial : ∀ v ∈ P, ∃ t, s.DirectReplacement t v x ∧ x ∈ nb G s.right v ∧ t.SharesSupport)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left),
    Disjoint C S)) (groupContacts : (∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hGroup : 2 ≤ (s.group (nb G s.right x)).card)
    {A : Finset V} (hA : A ⊆ s.group (nb G s.right x))
    (h5 : ∀ v ∈ A, (nb J S v).card = 5),
    let P := s.group (nb G s.right x)
    2 ≤ P.card ∧ P.card ≤ (s.supportClass x).card - 4 ∧
      (s.supportClass x).card - 4 ≤ 4 ∧ contacts G P (s.left \ S) ≤ P.card - A.card)) (pairedExhaustion : (∀ (F : FirstFamily G)
    {C D : Finset V} (hp : F.PairedIndex C D) {s : State G} (hs : s ∈ F.carrier),
    (s.left ∩ C).card = 4 ∧ (s.right ∩ D).card = 4 ∧
    (s.left ∩ C) ∪ (s.right ∩ D) = C ∪ D ∧
    LabelledPack (G := G) s.left (s.left ∩ C) C ∧
    LabelledPack (G := G) s.right (s.right ∩ D) D)) {a b : DomainPosition domains I root base}
    {L : Finset (Group × V)} {owner : Group × V → Group} {target first second packet}
    (h : PacketLedger a L owner target first second packet)
    {i j : Group} {x y u : V} (c : PacketConflict (domains := domains) a.state i j x u)
    (hy : y ∈ (domains i).spares a.state)
    (hm : I.DirectedMove H root base a.state b.state x y)
    (hFix : b.state.fixed = a.state.fixed) :
    PacketLedger b (insert (i,x) (L.erase (i,y))) (Function.update owner (i,x) j)
      (Function.update target (i,x) u) (Function.update first (i,x) c.first)
      (Function.update second (i,x) c.second) (Function.update packet (i,x) c.packet) := by
  letI := c.dec
  have hp := F.primary a.state a.optimal.1.1.1.1
  have info := replacementInfo hG hp hm.2.2.1
  have hNew : (i,x) ∉ L := fun hK => disjoint_left.mp a.state.sepSides
    (mem_inter.mp c.xSelected).1 (mem_inter.mp (h.spare (i,x) hK)).1
  have oldFacts (k : Group × V) (hk : k ∈ L.erase (i,y)) :
      k.2 ∈ (domains k.1).spares b.state ∧
      target k ∈ (domains (owner k)).selected b.state ∧ Disjoint (packet k) c.packet := by
    have hK := mem_of_mem_erase hk
    have hMiss := h.excluded (trialLaw := trialLaw) (packetExclusion := packetExclusion) (pairedExhaustion := pairedExhaustion) h1 hG ha hTips hAd hGeom hK c.critical c.subgraph c.shore
    have hxNe : target k ≠ x := by
      intro he
      apply live_charge_blocks_high hG hp c.critical c.subgraph c.shore (h.isPacket k hK)
        hMiss c.xIn (h.secondIn k hK)
      · exact he ▸ h.secondAdj k hK
      · exact c.xHigh
    have hyNe : k.2 ≠ y := by
      intro he
      have hg : k.1 = i := by
        by_contra hn
        obtain ⟨v,hv⟩ : ((domains k.1).selected a.state).Nonempty :=
          card_pos.mp (by have := (a.fits k.1).2.2.1; omega)
        have hV := mem_group_bk.mp ((a.fits k.1).1 ▸ hv)
        have hX := mem_group_bk.mp ((a.fits i).1 ▸ c.xSelected)
        have hVC := (a.fits k.1).2.2.2.2.1 v hv
        have hXC := (a.fits i).2.2.2.2.1 x c.xSelected
        have hSup : nb G a.state.right v ≠ nb G a.state.right x := by
          intro hEq
          have hvg : v ∈ a.state.group (nb G a.state.right x) := mem_group_bk.mpr ⟨hV.1,hEq⟩
          have hxg : x ∈ a.state.group (nb G a.state.right x) := mem_group_bk.mpr ⟨hX.1,rfl⟩
          exact hn (cl.injective (hVC.symm.trans
            ((support_class_of_same_group hG hp hvg hxg).trans hXC)))
        have hApart := l75_classes_disjoint hG hp hV.1 hX.1 hSup
          (hVC.symm ▸ (a.fits k.1).2.2.2.2.2) (hXC.symm ▸ (a.fits i).2.2.2.2.2)
        have hY₁ := ((BK.ConflictDomain.universal (domains k.1)) k.2 (mem_inter.mp (h.spare k hK)).2).1
        have hY₂ := ((BK.ConflictDomain.universal (domains i)) y (mem_inter.mp hy).2).1
        exact disjoint_left.mp hApart (hVC.symm ▸ hY₁) (hXC.symm ▸ (he.symm ▸ hY₂))
      exact (mem_erase.mp hk).1 (Prod.ext hg he)
    have hs := mem_inter.mp (h.spare k hK)
    have hsel := mem_inter.mp (h.selected k hK)
    have hFirstLeft := (mem_sdiff.mp (mem_sdiff.mp (c.isPacket.1 c.firstIn)).1).1
    have hFirstS := (mem_nb.mp
      (((a.state.critical_degrees hG hp c.critical c.subgraph c.shore c.xIn).2.2.2.2.1
        c.xHigh).2.symm ▸ mem_nb.mpr ⟨hFirstLeft,c.firstAdj⟩)).1
    refine ⟨mem_inter.mpr ⟨info.2.1.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨hyNe,hs.1⟩),hs.2⟩,
      mem_inter.mpr ⟨info.1.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨hxNe,hsel.1⟩),hsel.2⟩,?_⟩
    exact packets_disjoint_of_ne (h.isPacket k hK) c.isPacket
      (fun he => disjoint_left.mp hMiss (he.symm ▸ c.firstIn) hFirstS)
  let L' := insert (i,x) (L.erase (i,y))
  have each (k : Group × V) (hk : k ∈ L') :
      k.2 ∈ (domains k.1).spares b.state ∧
      Function.update target (i,x) u k ∈ (domains (Function.update owner (i,x) j k)).selected b.state ∧
      b.state.Packet (Function.update packet (i,x) c.packet k) ∧
      Function.update first (i,x) c.first k ∈ Function.update packet (i,x) c.packet k ∧
      Function.update second (i,x) c.second k ∈ Function.update packet (i,x) c.packet k ∧
      G.Adj k.2 (Function.update first (i,x) c.first k) ∧
      G.Adj (Function.update target (i,x) u k) (Function.update second (i,x) c.second k) ∧
      (nb G (BK.ConflictDomain.members (domains k.1)) (Function.update first (i,x) c.first k)).card ≤
        (BK.ConflictDomain.capacity (domains k.1)) + 1 := by
    rcases mem_insert.mp hk with rfl | hOld
    · have hu := mem_inter.mp c.uSelected
      simp only [Function.update_self]
      refine ⟨mem_inter.mpr ⟨info.2.1.symm ▸ mem_insert_self _ _,(mem_inter.mp c.xSelected).2⟩,
        ?_,
        by simpa only [State.Packet,packetFixed_eq_fixed,hFix] using c.isPacket,c.firstIn,c.secondIn,c.firstAdj,c.secondAdj,c.firstQualified⟩
      have hh : u ∈ (domains j).selected b.state := mem_inter.mpr
        ⟨info.1.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨c.distinct.symm,hu.1⟩),hu.2⟩
      exact (Function.update_self (a := (i,x)) (v := j) (f := owner)).symm ▸ hh
    · have hK := mem_of_mem_erase hOld
      have hn : k ≠ (i,x) := fun he => hNew (he ▸ hK)
      simp only [Function.update_of_ne hn]
      exact ⟨(oldFacts k hOld).1,(Function.update_of_ne hn (f := owner) (v := j)).symm ▸ (oldFacts k hOld).2.1,
        by simpa only [State.Packet,packetFixed_eq_fixed,hFix] using h.isPacket k hK,
        h.firstIn k hK,h.secondIn k hK,h.firstAdj k hK,h.secondAdj k hK,h.qualified k hK⟩
  refine ⟨fun k hk => (each k hk).1,fun k hk => (each k hk).2.1,
    fun k hk => (each k hk).2.2.1,fun k hk => (each k hk).2.2.2.1,
    fun k hk => (each k hk).2.2.2.2.1,fun k hk => (each k hk).2.2.2.2.2.1,
    fun k hk => (each k hk).2.2.2.2.2.2.1,fun k hk => (each k hk).2.2.2.2.2.2.2,?_,?_⟩
  · intro k hk l hl hne
    rcases mem_insert.mp hk with rfl | hk <;> rcases mem_insert.mp hl with rfl | hl
    · exact (hne rfl).elim
    · simpa only [Function.onFun,Function.update_self, Function.update_of_ne hne.symm] using (oldFacts l hl).2.2.symm
    · simpa only [Function.onFun,Function.update_self, Function.update_of_ne hne] using (oldFacts k hk).2.2
    · have hn₁ : k ≠ (i,x) := fun he => hNew (he ▸ mem_of_mem_erase hk)
      have hn₂ : l ≠ (i,x) := fun he => hNew (he ▸ mem_of_mem_erase hl)
      simpa only [Function.onFun,Function.update_of_ne hn₁,Function.update_of_ne hn₂] using
        h.disjoint (mem_of_mem_erase hk) (mem_of_mem_erase hl) hne
  · intro k
    let old := L.filter fun z => owner z = k
    let extra := if j = k then insert (i,x) old else old
    have hSub : L'.filter (fun z => Function.update owner (i,x) j z = k) ⊆ extra := by
      intro z hz
      obtain ⟨hz,hk⟩ := mem_filter.mp hz
      rcases mem_insert.mp hz with rfl | hz
      · have hj : j = k := by simpa only [Function.update_self] using hk
        simp [extra,hj]
      · have hZ := mem_of_mem_erase hz
        have hn : z ≠ (i,x) := fun he => hNew (he ▸ hZ)
        rw [Function.update_of_ne hn] at hk
        have hw : z ∈ old := mem_filter.mpr ⟨hZ,hk⟩
        by_cases hj : j = k <;> simp [extra,hj,hw]
    refine (card_le_card hSub).trans ?_
    by_cases hk : j = k
    · subst k
      have hlt := h.strict_capacity (trialLaw := trialLaw) (packetExclusion := packetExclusion) (groupContacts := groupContacts) (pairedExhaustion := pairedExhaustion) h1 hG ha hTips hAd hGeom c
      change old.card < (BK.ConflictDomain.capacity (domains j)) at hlt
      have hn : (i,x) ∉ old := fun hm => hNew (mem_filter.mp hm).1
      rw [show extra = insert (i,x) old by simp [extra],card_insert_of_notMem hn]
      omega
    · simpa only [extra,if_neg hk] using h.capacity k


/-- A sequence of conflict moves with the registered domains held fixed. -/
abbrev DomainPosition.ConflictReach (a b : DomainPosition domains I root base) :=
  Relation.ReflTransGen (fun p q => ∃ i j x y, DomainPosition.move i j x y p q) a b

omit h1 hG ha hTips hAd hGeom in
lemma DomainPosition.ConflictReach.toMoveReach {a b : DomainPosition domains I root base}
    (h : a.ConflictReach b) : I.MoveReach H root base a.state b.state := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨i,j,x,y,u,_,_,hm,_,_⟩ := h
    exact ih.tail ⟨x,y,hm⟩


set_option maxHeartbeats 1800000 in
theorem l84_packet_separation (trialLaw : BKColoringLaws.DomainTrial G) (directed : BKMovePremises.DirectedPreservation G) (packetExclusion : (∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {P D C : Finset V} {x z : V} (hPD : P ⊆ D) (hx : x ∈ D) (hxP : x ∉ P)
    (hz : z ∈ C) (hPacket : s.Packet C) (hxz : G.Adj x z)
    (hQualified : (nb G D z).card ≤ P.card)
    (hShare : s.SharesSupport)
    (hTrial : ∀ v ∈ P, ∃ t, s.DirectReplacement t v x ∧ x ∈ nb G s.right v ∧ t.SharesSupport)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left),
    Disjoint C S)) (groupContacts : (∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hGroup : 2 ≤ (s.group (nb G s.right x)).card)
    {A : Finset V} (hA : A ⊆ s.group (nb G s.right x))
    (h5 : ∀ v ∈ A, (nb J S v).card = 5),
    let P := s.group (nb G s.right x)
    2 ≤ P.card ∧ P.card ≤ (s.supportClass x).card - 4 ∧
      (s.supportClass x).card - 4 ≤ 4 ∧ contacts G P (s.left \ S) ≤ P.card - A.card)) (pairedExhaustion : (∀ (F : FirstFamily G)
    {C D : Finset V} (hp : F.PairedIndex C D) {s : State G} (hs : s ∈ F.carrier),
    (s.left ∩ C).card = 4 ∧ (s.right ∩ D).card = 4 ∧
    (s.left ∩ C) ∪ (s.right ∩ D) = C ∪ D ∧
    LabelledPack (G := G) s.left (s.left ∩ C) C ∧
    LabelledPack (G := G) s.right (s.right ∩ D) D)) (a : DomainPosition domains I root base) :
    ∃ b : DomainPosition domains I root base, a.ConflictReach b ∧
      ∀ i j x u, IsEmpty (PacketConflict (domains := domains) b.state i j x u) := by
  classical
  let Valid (p : DomainPosition domains I root base) (L : Finset (Group × V))
      (owner : Group × V → Group) :=
    ∃ target first second packet, PacketLedger p L owner target first second packet
  have empty (p : DomainPosition domains I root base) (owner : Group × V → Group) :
      Valid p ∅ owner := by
    refine ⟨Prod.snd,Prod.snd,Prod.snd,fun _ => ∅,?_⟩
    constructor <;> simp
  have positive (p : DomainPosition domains I root base) (i : Group) :
      ((domains i).spares p.state).Nonempty := card_pos.mp (by
    rw [(p.fits i).2.2.2.1]
    have h₁ := (p.fits i).2.1
    have h₂ := (p.fits i).2.2.1
    omega)
  have reach := l84_fixed_domains (fun p i => (domains i).spares p.state)
    (fun i => (BK.ConflictDomain.capacity (domains i))) DomainPosition.move Valid empty
    (fun p i => (p.fits i).2.2.2.1) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a
  · obtain ⟨b,hReach,hStop⟩ := reach
    refine ⟨b,hReach,fun i j x u => ⟨fun c => ?_⟩⟩
    obtain ⟨y,hy⟩ := positive b i
    obtain ⟨q,hq⟩ := DomainPosition.can_move (trialLaw := trialLaw) (directed := directed) (pairedExhaustion := pairedExhaustion) h1 hG ha hTips hAd hGeom c hy
    exact hStop i j x y q hq
  · rintro p L owner ⟨target,first,second,packet,h⟩
    exact h.spare
  · rintro i j x y p q ⟨u,⟨c⟩,hy,_⟩
    exact ⟨fun hx => disjoint_left.mp p.state.sepSides
      (mem_inter.mp c.xSelected).1 (mem_inter.mp hx).1,hy⟩
  · rintro i j x y p q ⟨u,_,_,_,_,h⟩
    exact h
  · rintro i j x y p q ⟨u,⟨c⟩,_⟩
    obtain ⟨z,hz⟩ := positive p j
    obtain ⟨r,hr⟩ := DomainPosition.can_move (trialLaw := trialLaw) (directed := directed) (pairedExhaustion := pairedExhaustion) h1 hG ha hTips hAd hGeom c.reverse hz
    exact ⟨u,z,r,hr⟩
  · rintro i j x y p q ⟨u,⟨c⟩,_⟩ z hz
    exact DomainPosition.can_move (trialLaw := trialLaw) (directed := directed) (pairedExhaustion := pairedExhaustion) h1 hG ha hTips hAd hGeom c hz
  · rintro p L owner ⟨target,first,second,packet,h⟩
    exact h.capacity
  · rintro p L owner ⟨target,first,second,packet,h⟩ i j x y q ⟨u,⟨c⟩,_⟩
    exact h.strict_capacity (trialLaw := trialLaw) (packetExclusion := packetExclusion) (groupContacts := groupContacts) (pairedExhaustion := pairedExhaustion) h1 hG ha hTips hAd hGeom c
  · rintro p L owner ⟨target,first,second,packet,h⟩ i j x y q ⟨u,⟨c⟩,hy,hm,hFix,_⟩
    exact ⟨_,_,_,_,h.advance (trialLaw := trialLaw) (packetExclusion := packetExclusion) (groupContacts := groupContacts) (pairedExhaustion := pairedExhaustion) h1 hG ha hTips hAd hGeom c hy hm hFix⟩


end PacketMoves

section RegisterDomains

variable {F : FirstFamily G} {M : MarkMatching G} {H : Bool → Finset V}
  {I : MarkIndexing F M} {root base : State G}

/-- A position includes the domains registered so far, keyed by their class. -/
structure RegisteredPosition (I : MarkIndexing F M) (root base : State G) where
  state : State G
  optimal : I.OptimalState H root base state
  classes : Finset (Finset V)
  domain : ∀ D ∈ classes, ConflictDomain F M H D
  fits : ∀ D (h : D ∈ classes), (domain D h).Fits state

namespace RegisteredPosition

variable (a b : RegisteredPosition (H := H) I root base)

def empty {s : State G} (hs : I.OptimalState H root base s) :
    RegisteredPosition (H := H) I root base :=
  ⟨s,hs,∅,fun D h => (notMem_empty D h).elim,fun D h => (notMem_empty D h).elim⟩

def index : Type := {D // D ∈ a.classes}

private instance : Fintype a.index := inferInstanceAs (Fintype {D // D ∈ a.classes})

private instance : DecidableEq a.index := inferInstanceAs (DecidableEq {D // D ∈ a.classes})



def classEmbedding : a.index ↪ Finset V := Function.Embedding.subtype _

def domains (i : a.index) : ConflictDomain F M H (a.classEmbedding i) :=
  a.domain i.val i.property

def asDomainPosition : DomainPosition a.domains I root base :=
  ⟨a.state,a.optimal,fun i => a.fits i.val i.property⟩

def withState (p : DomainPosition a.domains I root base) :
    RegisteredPosition (H := H) I root base :=
  ⟨p.state,p.optimal,a.classes,a.domain,fun D h => p.fits ⟨D,h⟩⟩


def step : Prop :=
  (a.state = b.state ∧ ∃ h : a.classes ⊆ b.classes,
    ∀ D (hD : D ∈ a.classes), b.domain D (h hD) = a.domain D hD) ∨
  ∃ p : DomainPosition a.domains I root base, a.asDomainPosition.ConflictReach p ∧ b = a.withState p

lemma reach_to_moveReach {a b : RegisteredPosition (H := H) I root base}
    (h : Relation.ReflTransGen step a b) : I.MoveReach H root base a.state b.state := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    rcases h with ⟨h,_⟩ | ⟨p,h,rfl⟩
    · exact h ▸ ih
    · exact ih.trans h.toMoveReach

end RegisteredPosition

set_option maxHeartbeats 1800000 in
theorem l84 (trialLaw : BKColoringLaws.DomainTrial G) (directed : BKMovePremises.DirectedPreservation G) (packetExclusion : (∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {P D C : Finset V} {x z : V} (hPD : P ⊆ D) (hx : x ∈ D) (hxP : x ∉ P)
    (hz : z ∈ C) (hPacket : s.Packet C) (hxz : G.Adj x z)
    (hQualified : (nb G D z).card ≤ P.card)
    (hShare : s.SharesSupport)
    (hTrial : ∀ v ∈ P, ∃ t, s.DirectReplacement t v x ∧ x ∈ nb G s.right v ∧ t.SharesSupport)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left),
    Disjoint C S)) (groupContacts : (∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hGroup : 2 ≤ (s.group (nb G s.right x)).card)
    {A : Finset V} (hA : A ⊆ s.group (nb G s.right x))
    (h5 : ∀ v ∈ A, (nb J S v).card = 5),
    let P := s.group (nb G s.right x)
    2 ≤ P.card ∧ P.card ≤ (s.supportClass x).card - 4 ∧
      (s.supportClass x).card - 4 ≤ 4 ∧ contacts G P (s.left \ S) ≤ P.card - A.card)) (pairedExhaustion : (∀ (F : FirstFamily G)
    {C D : Finset V} (hp : F.PairedIndex C D) {s : State G} (hs : s ∈ F.carrier),
    (s.left ∩ C).card = 4 ∧ (s.right ∩ D).card = 4 ∧
    (s.left ∩ C) ∪ (s.right ∩ D) = C ∪ D ∧
    LabelledPack (G := G) s.left (s.left ∩ C) C ∧
    LabelledPack (G := G) s.right (s.right ∩ D) D)) (h1 : DensityH1) (hG : Host G) (ha : F.Anchors H) (hTips : F.MaximalTips H)
    (hAd : I.Admissible H root) (hGeom : I.FullSupportGeometry H root base)
    {s : State G} (hs : I.OptimalState H root base s) :
    ∃ a : RegisteredPosition (H := H) I root base,
      Relation.ReflTransGen RegisteredPosition.step (RegisteredPosition.empty hs) a ∧
      (∀ (D : Finset V) (d : ConflictDomain F M H D), d.Fits a.state → D ∈ a.classes) ∧
      (∀ (i j : a.index) (x u : V), IsEmpty
        (PacketConflict (domains := a.domains) a.state i j x u)) := by
  classical
  let start := RegisteredPosition.empty hs
  let Good (n : ℕ) := ∃ p : RegisteredPosition (H := H) I root base,
    Relation.ReflTransGen RegisteredPosition.step start p ∧ p.classes.card = n
  let N := Nat.findGreatest Good (Fintype.card (Finset V))
  have hN : Good N := Nat.findGreatest_spec (Nat.zero_le _)
    ⟨start,.refl,rfl⟩
  obtain ⟨p,hp,hpCard⟩ := hN
  obtain ⟨b,hb,hNo⟩ := l84_packet_separation (trialLaw := trialLaw) (directed := directed) (packetExclusion := packetExclusion) (groupContacts := groupContacts) (pairedExhaustion := pairedExhaustion) h1 hG ha hTips hAd hGeom p.asDomainPosition
  let q := p.withState b
  have hq : Relation.ReflTransGen RegisteredPosition.step start q :=
    hp.tail (Or.inr ⟨b,hb,rfl⟩)
  refine ⟨q,hq,?_,?_⟩
  · intro D d hFit
    by_contra hn
    let newDomain (E : Finset V) (hE : E ∈ insert D q.classes) : ConflictDomain F M H E :=
      if he : E = D then he.symm ▸ d else q.domain E ((mem_insert.mp hE).resolve_left he)
    have newFits (E : Finset V) (hE : E ∈ insert D q.classes) :
        (newDomain E hE).Fits q.state := by
      by_cases he : E = D
      · subst E
        simpa [newDomain] using hFit
      · simpa only [newDomain,dif_neg he] using q.fits E ((mem_insert.mp hE).resolve_left he)
    let r : RegisteredPosition (H := H) I root base :=
      ⟨q.state,q.optimal,insert D q.classes,newDomain,newFits⟩
    have hR : Relation.ReflTransGen RegisteredPosition.step start r := by
      apply hq.tail
      refine Or.inl ⟨rfl,subset_insert D q.classes,?_⟩
      intro E hE
      have he : E ≠ D := fun h => hn (h ▸ hE)
      simp only [r,newDomain,dif_neg he]
    have hCard : r.classes.card = N + 1 := by
      change (insert D q.classes).card = N + 1
      rw [card_insert_of_notMem hn]
      exact congrArg (· + 1) hpCard
    have hB : N + 1 ≤ Fintype.card (Finset V) := hCard ▸ card_le_univ _
    have hLe := Nat.le_findGreatest hB (show Good (N + 1) from ⟨r,hR,hCard⟩)
    omega
  · exact hNo

end RegisterDomains

section WitnessTests

variable {J K : SimpleGraph V} [DecidableRel J.Adj] [DecidableRel K.Adj]

lemma packet_for_fixed {s : State G} {v : V} (hv : v ∈ s.fixed) :
    ∃ C, s.Packet C ∧ v ∈ C := by
  classical
  let C := s.fixed.filter (fun w => ∃ hw : w ∈ s.fixed,
    (G.induce (s.fixed : Set V)).Reachable ⟨v,hv⟩ ⟨w,hw⟩)
  have hV : v ∈ C := mem_filter.mpr ⟨hv,hv,SimpleGraph.Reachable.rfl⟩
  have hSub : C ⊆ s.fixed := filter_subset _ _
  have hCut (A : Finset V) (hA : A ⊆ C) (hN : A.Nonempty) (hne : A ≠ C) :
      ¬ Anticomplete G A (C \ A) := by
    intro hNo
    have hClosed (x y : ↥(s.fixed : Set V)) (hX : x.val ∈ C) (hxy : (G.induce (s.fixed : Set V)).Adj x y) :
        y.val ∈ C := by
      obtain ⟨_,hx⟩ := (mem_filter.mp hX).2
      exact mem_filter.mpr ⟨y.property,y.property,hx.trans hxy.reachable⟩
    have hSame (x y : ↥(s.fixed : Set V)) (hX : x.val ∈ C)
        (hPath : (G.induce (s.fixed : Set V)).Reachable x y) : y.val ∈ A ↔ x.val ∈ A := by
      obtain ⟨p⟩ := hPath
      induction p with
      | nil => rfl
      | @cons x z y hEdge p ih =>
        have hz := hClosed x z hX hEdge
        have hStep : z.val ∈ A ↔ x.val ∈ A := by
          constructor
          · intro hZ
            by_contra h
            exact hNo _ hZ _ (mem_sdiff.mpr ⟨hX,h⟩) hEdge.symm
          · intro hX'
            by_contra h
            exact hNo _ hX' _ (mem_sdiff.mpr ⟨hz,h⟩) hEdge
        exact (ih hz).trans hStep
    obtain ⟨x,hx⟩ := hN
    obtain ⟨hxF,hPath⟩ := (mem_filter.mp (hA hx)).2
    have hvA := (hSame ⟨v,hv⟩ ⟨x,hxF⟩ hV hPath).mp hx
    exact hne (Subset.antisymm hA (fun w hw => by
      obtain ⟨hwF,hW⟩ := (mem_filter.mp hw).2
      exact (hSame ⟨v,hv⟩ ⟨w,hwF⟩ hV hW).mpr hvA))
  refine ⟨C, ?_, hV⟩
  change C ⊆ s.packetFixed ∧ ConnectedOn G C ∧ Anticomplete G C (s.packetFixed \ C)
  rw [packetFixed_eq_fixed]
  refine ⟨hSub, ⟨⟨v,hV⟩,hCut⟩, ?_⟩
  intro u hu w hw hadj
  obtain ⟨huF,huPath⟩ := (mem_filter.mp hu).2
  obtain ⟨hwF,hwC⟩ := mem_sdiff.mp hw
  exact hwC (mem_filter.mpr ⟨hwF,hwF,huPath.trans
    (show (G.induce (s.fixed : Set V)).Adj ⟨u,huF⟩ ⟨w,hwF⟩ from hadj).reachable⟩)

lemma witness_high_cliques (hG : Host G) {s : State G} (hp : s.Primary)
    (hShare : s.SharesSupport) {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G)
    (hS : S ⊆ s.left) : HighCliqueGraph J S := by
  intro a ha b hb c hc hn hab hbc
  obtain ⟨ha,h5a⟩ := mem_filter.mp ha
  obtain ⟨hb,h5b⟩ := mem_filter.mp hb
  obtain ⟨hc,h5c⟩ := mem_filter.mp hc
  obtain ⟨ar,an⟩ := (s.critical_degrees hG hp hJ hJG hS ha).2.2.2.2.1 h5a
  have br := ((s.critical_degrees hG hp hJ hJG hS hb).2.2.2.2.1 h5b).1
  have cr := ((s.critical_degrees hG hp hJ hJG hS hc).2.2.2.2.1 h5c).1
  have hEq := (hShare _ _ (hS ha) (hS hb) ar br (hJG hab)).trans
    (hShare _ _ (hS hb) (hS hc) br cr (hJG hbc))
  have hGac := l311_adj_of_shared hG hp hJ hJG hS ha (hS hc) hn ar cr hEq
  exact (mem_nb.mp (an.symm ▸ mem_nb.mpr ⟨hS hc,hGac⟩)).2

/-- Choose a vertex-minimal and then edge-minimal non-four-colorable subgraph. -/
lemma exists_critical_witness {X : Finset V} (hX : ¬ ∃ c : V → Fin 4, PC G X c) :
    ∃ (J : SimpleGraph V) (_ : DecidableRel J.Adj) (S : Finset V),
      Critical4 J S ∧ J ≤ G ∧ S ⊆ X := by
  classical
  let bad := {S : Finset V | S ⊆ X ∧ ¬ ∃ c : V → Fin 4, PC G S c}
  obtain ⟨S,⟨hS,hNo⟩,hMin⟩ := Set.exists_min_image bad Finset.card (Set.toFinite _) ⟨X,Subset.rfl,hX⟩
  let graphs := {J : SimpleGraph V | J ≤ G ∧ ¬ ∃ c : V → Fin 4, PC J S c}
  have hFin : graphs.Finite := Set.toFinite _
  obtain ⟨J,⟨hJG,hJNo⟩,hEdgeMin⟩ := Set.exists_min_image graphs (fun K => (K.edgeSet).ncard)
    hFin ⟨G,le_rfl,hNo⟩
  refine ⟨J,Classical.decRel _,S,(BK.Critical4.mk (fun c h => hJNo ⟨c,h⟩) (?_) (?_)),hJG,hS⟩
  · intro A hAS hNe
    by_contra hn
    have hNG : ¬ ∃ c : V → Fin 4, PC G A c := fun ⟨c,hc⟩ => hn ⟨c,fun v hv w hw he => hc v hv w hw (hJG he)⟩
    exact (not_le_of_gt (card_lt_card (ssubset_of_subset_of_ne hAS hNe)))
      (hMin A ⟨hAS.trans hS,hNG⟩)
  · intro K hK hNe
    by_contra hn
    obtain ⟨a,ha,b,hb,hAdj,hNot⟩ := hNe
    have hSub : K.edgeSet ⊂ J.edgeSet := ssubset_of_subset_of_ne
      (SimpleGraph.edgeSet_mono hK) (fun he => hNot (by
        have hE : s(a,b) ∈ J.edgeSet := hAdj
        exact (show s(a,b) ∈ K.edgeSet from he.symm ▸ hE)))
    exact (not_le_of_gt (Set.ncard_lt_ncard hSub)) (hEdgeMin K ⟨hK.trans hJG,hn⟩)


/-- High components are the closed neighborhoods in the graph on the highs. -/
lemma high_component_partition {T : Finset V} (h : HighCliqueGraph K T) :
    let A := T.filter (fun x => (nb K T x).card = 5)
    ∃ blocks : Finset (Finset V),
      blocks.biUnion id = A ∧
      (∀ B ∈ blocks, B.Nonempty ∧ Clq K B) ∧
      (∀ B ∈ blocks, ∀ C ∈ blocks, B ≠ C → Disjoint B C ∧ Anticomplete K B C) ∧
      ∀ B ⊆ A, B.Nonempty → Clq K B → ∃ C ∈ blocks, B ⊆ C := by
  classical
  let A := T.filter (fun x => (nb K T x).card = 5)
  let block (x : V) := insert x (nb K A x)
  have memBlock {x y : V} (hx : x ∈ A) : y ∈ block x ↔ y ∈ A ∧ (y = x ∨ K.Adj x y) := by
    simp only [block,mem_insert,mem_nb]
    constructor
    · rintro (rfl | ⟨hy,ha⟩)
      · exact ⟨hx,Or.inl rfl⟩
      · exact ⟨hy,Or.inr ha⟩
    · tauto
  have step {x y z : V} (hx : x ∈ A) (hy : y ∈ block x) (hz : z ∈ block y) : z ∈ block x := by
    obtain ⟨hyA,hy⟩ := (memBlock hx).mp hy
    obtain ⟨hzA,hz⟩ := (memBlock hyA).mp hz
    apply (memBlock hx).mpr
    refine ⟨hzA,?_⟩
    rcases hy with rfl | hxy
    · exact hz
    rcases hz with rfl | hyz
    · exact Or.inr hxy
    · by_cases hn : z = x
      · exact Or.inl hn
      · exact Or.inr (h x hx y hyA z hzA (Ne.symm hn) hxy hyz)
  have symm {x y : V} (hx : x ∈ A) (hy : y ∈ block x) : x ∈ block y := by
    obtain ⟨hyA,hy⟩ := (memBlock hx).mp hy
    exact (memBlock hyA).mpr ⟨hx,hy.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
  have eq {x y : V} (hx : x ∈ A) (hy : y ∈ block x) : block x = block y := by
    have hyA := (memBlock hx).mp hy |>.1
    exact Subset.antisymm (fun _ hz => step hyA (symm hx hy) hz) (fun _ hz => step hx hy hz)
  refine ⟨A.image block, ?_, ?_, ?_, ?_⟩
  · ext v
    simp only [mem_biUnion,mem_image,id_eq,exists_exists_and_eq_and]
    exact ⟨fun ⟨x,hx,hv⟩ => ((memBlock hx).mp hv).1,fun hv => ⟨v,hv,mem_insert_self _ _⟩⟩
  · rintro C hC
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hC
    refine ⟨⟨x,mem_insert_self _ _⟩,fun y hy z hz hne => ?_⟩
    have hz' : z ∈ block y := eq hx hy ▸ hz
    exact ((memBlock ((memBlock hx).mp hy).1).mp hz').2.resolve_left hne.symm
  · intro B hB C hC hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hB
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hC
    have hDis : Disjoint (block x) (block y) := disjoint_left.mpr
      (fun z hz hw => hn ((eq hx hz).trans (eq hy hw).symm))
    exact ⟨hDis,fun z hz w hw hadj => disjoint_left.mp hDis hz
      (step hy hw ((memBlock ((memBlock hy).mp hw).1).mpr ⟨((memBlock hx).mp hz).1,Or.inr hadj.symm⟩))⟩
  · intro B hBA hBN hCl
    obtain ⟨x,hx⟩ := hBN
    exact ⟨block x,mem_image_of_mem _ (hBA hx),fun y hy =>
      (memBlock (hBA hx)).mpr ⟨hBA hy,by
        by_cases hn : y = x
        · exact Or.inl hn
        · exact Or.inr (hCl x hx y hy (Ne.symm hn))⟩⟩

lemma ConflictDomain.qualified_two
    {F : FirstFamily G} {M : MarkMatching G} {H : Bool → Finset V}
    {D : Finset V} (d : ConflictDomain F M H D) (hG : Host G)
    {s : State G} (hp : s.Primary) (hFull : s.vacancies = ∅) (hFit : d.Fits s)
    {x : V} (hx : x ∈ d.selected s) :
    2 ≤ ((nb G (s.left \ D) x).filter
      (fun z => (nb G (BK.ConflictDomain.members d) z).card ≤ (BK.ConflictDomain.capacity d) + 1)).card := by
  classical
  have hEq := hFit.2.2.2.2.1 x hx
  have hRel := (mem_group_bk.mp (hFit.1 ▸ hx)).1
  obtain ⟨hxL,hxR⟩ := mem_releasables_bk.mp hRel
  have hF := support_five hG hp hxL hxR
  have hSize : 6 ≤ D.card ∧ D.card ≤ 8 := by
    obtain ⟨A,hA,_,h6⟩ := hFit.2.2.2.2.2
    exact ⟨h6 ▸ card_le_card hA, hEq ▸ hG.class_card hF⟩
  have hD : d.selected s ∪ d.spares s = (BK.ConflictDomain.members d) := by
    ext v
    change v ∈ (s.left ∩ (BK.ConflictDomain.members d)) ∪ (s.right ∩ (BK.ConflictDomain.members d)) ↔ v ∈ (BK.ConflictDomain.members d)
    have h : v ∈ s.left ∪ s.right ∪ s.vacancies := s.cover.symm ▸ mem_univ v
    rw [hFull] at h
    simp only [union_empty,mem_union] at h
    simp only [mem_union,mem_inter]
    tauto
  have hDCard : (BK.ConflictDomain.members d).card = 2 * ((BK.ConflictDomain.capacity d) + 1) - 1 := by
    have hDis : Disjoint (d.selected s) (d.spares s) := s.sepSides.mono inter_subset_left inter_subset_left
    rw [← hD, card_union_of_disjoint hDis,hFit.2.2.2.1,← hFit.2.1]
    omega
  have hNC : (nb G (s.left \ D) x).card = 10 - D.card := by
    have hXu := (BK.ConflictDomain.universal d) x (mem_inter.mp hx).2
    exact hEq ▸ group_outside_contacts hG hp hFull hRel (hEq.symm ▸ hXu)
  have hDis : Disjoint (nb G (s.left \ D) x) D :=
    disjoint_left.mpr (fun _ hv => (mem_sdiff.mp (mem_nb.mp hv).1).2)
  change fiveClass G (insert x (nb G s.right x)) = D at hEq
  have ht := two_qualified_neighbors hG (N := nb G (s.left \ D) x) hF ((BK.ConflictDomain.capacity d) + 1)
    (hFit.2.1.symm ▸ hFit.2.2.1) hDCard
    (fun v hv => hEq.symm ▸ (BK.ConflictDomain.universal d) v hv)
  exact ht (hEq.symm ▸ hDis) (hEq.symm ▸ hSize) (hEq.symm ▸ hNC)



set_option maxHeartbeats 1800000 in
theorem separated_no_witness (initialLaw : BKColoringLaws.InitialDomain G) (reservedTriangle : (∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    (hFull : s.vacancies = ∅) (hShare : s.SharesSupport)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hnFree : ¬ s.FreeLeft x) (hSix : (s.supportClass x).card = 6),
    ∃ T, T.card = 3 ∧ Clq J T ∧ T ⊆ (S.filter (fun v => (nb J S v).card = 4)) ∧
      (∀ v ∈ T, ¬ s.ReleasableLeft v) ∧ ∀ v ∈ T, J.Adj x v)) (potentialUniversality : (∀ (F : FirstFamily G)
    {H : Bool → Finset V} (ha : F.Anchors H) (hmax : F.MaximalTips H)
    {s : State G} (hs : s ∈ F.carrier) (hH : Holds H s) (hfull : s.vacancies = ∅)
    (right : Bool) {x : V} (hx : x ∈ (s.orient right).left) (hf : (s.orient right).FreeLeft x)
    (hr : (s.orient right).ReleasableLeft x),
    let Q := nb G (s.orient right).right x
    let C := fiveClass G (insert x Q)
    UniversalIn (G := G) C x ∧ ∀ y ∈ Q, y ∉ H (!right) → UniversalIn (G := G) C y)) (groupGeometry : (∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hP : 2 ≤ (s.group (nb G s.right x)).card),
    let Q := nb G s.right x
    let P := s.group Q
    let D := s.supportClass x
    Clq G P ∧ P ⊆ S ∧ s.right ∩ D = Q ∧ P.card + 4 ≤ D.card ∧
      D.card ≤ 8 ∧ ∃ A ⊆ D, Clq G A ∧ A.card = 6)) (nonfreeGroupGeometry : (∀ {s : State G} (hs : s.Primary)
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
          insert x (nb G univ x) = insert y (nb G univ y))))) (pairedExhaustion : (∀ (F : FirstFamily G)
    {C D : Finset V} (hp : F.PairedIndex C D) {s : State G} (hs : s ∈ F.carrier),
    (s.left ∩ C).card = 4 ∧ (s.right ∩ D).card = 4 ∧
    (s.left ∩ C) ∪ (s.right ∩ D) = C ∪ D ∧
    LabelledPack (G := G) s.left (s.left ∩ C) C ∧
    LabelledPack (G := G) s.right (s.right ∩ D) D)) (h1 : DensityH1) (hG : Host G)
    {F : FirstFamily G} {M : MarkMatching G} {H : Bool → Finset V}
    {I : MarkIndexing F M} {root base : State G}
    (ha : F.Anchors H) (hTips : F.MaximalTips H)
    (hAd : I.Admissible H root) (hGeom : I.FullSupportGeometry H root base)
    (a : RegisteredPosition (H := H) I root base)
    (hMaxReg : ∀ (D : Finset V) (d : ConflictDomain F M H D), d.Fits a.state → D ∈ a.classes)
    (hStop : ∀ (i j : a.index) (x u : V), IsEmpty
      (PacketConflict (domains := a.domains) a.state i j x u))
    (hNoOre : ¬ a.state.OreWitness) {S : Finset V}
    (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ a.state.left) : False := by
  classical
  let s := a.state
  have hBal := a.optimal.1.1
  have hp := F.primary s hBal.1.1
  have hFull := hBal.1.2.2.2.2.2
  have hShare : s.SharesSupport := hGeom.1 s hBal.1 false
  have hMax (v : V) (hv : v ∈ S) := (s.critical_degrees hG hp hJ hJG hS hv).2.2.2.1
  have hOre : ¬ FiveOre (J.induce (S : Set V)) := fun h => hNoOre
    ⟨J,inferInstance,S,hJG,hS,hJ,h⟩
  obtain ⟨L,d,T,hT,hL,hLM,_,hGap,hLC,⟨B,hBA,hB3,hBC⟩,hOldHigh,hOld⟩ :=
    surviving_witness h1 hJ hMax hOre (witness_high_cliques hG hp hShare hJ hJG hS)
  letI := d
  let High := T.filter (fun v => (nb L T v).card = 5)
  let Low := T.filter (fun v => (nb L T v).card = 4)
  have oldHigh (v : V) (hv : v ∈ High) :
      v ∈ S ∧ (nb J S v).card = 5 ∧ ¬ DetachableEndpoint J S v ∧ nb L T v = nb J S v :=
    ⟨hT (mem_filter.mp hv).1,(hOldHigh v hv).2 ▸ (mem_filter.mp hv).2,hOldHigh v hv⟩
  have relHigh (v : V) (hv : v ∈ High) : v ∈ s.releasables :=
    mem_releasables_bk.mpr ⟨hS (oldHigh v hv).1,
      ((s.critical_degrees hG hp hJ hJG hS (oldHigh v hv).1).2.2.2.2.1 (oldHigh v hv).2.1).1⟩
  obtain ⟨blocks,hCover,hBlocks,hSep,hContain⟩ := high_component_partition hLC
  have high (A : Finset V) (hA : A ∈ blocks) : A ⊆ High := by
    change A ⊆ T.filter _
    rw [← hCover]
    exact subset_biUnion_of_mem id hA
  let P (x : V) := s.group (nb G s.right x)
  let D (x : V) := s.supportClass x
  have inGroup (A : Finset V) (hA : A ∈ blocks) (x : V) (hx : x ∈ A) : A ⊆ P x := by
    intro y hy
    have hxH := high A hA hx
    have hyH := high A hA hy
    refine mem_group_bk.mpr ⟨relHigh y hyH,?_⟩
    by_cases hn : y = x
    · rw [hn]
    have hAdj := (hOld y x (oldHigh y hyH).2.2.1 (oldHigh x hxH).2.2.1).mp
      ((hBlocks A hA).2 y hy x hx hn)
    obtain ⟨hyL,hyR⟩ := mem_releasables_bk.mp (relHigh y hyH)
    obtain ⟨hxL,hxR⟩ := mem_releasables_bk.mp (relHigh x hxH)
    exact hShare y x hyL hxL hyR hxR (hJG hAdj)
  have shared (A : Finset V) (hA : A ∈ blocks) (x y : V) (hx : x ∈ A) (hy : y ∈ A) :
      P x = P y ∧ D x = D y := by
    have hX := inGroup A hA x hx
    have hY := inGroup A hA y hy
    exact ⟨congrArg s.group (mem_group_bk.mp (hY hx)).2,
      support_class_of_same_group hG hp (hX hx) (hX hy)⟩
  have bounds (A : Finset V) (hA : A ∈ blocks) (x : V) (hx : x ∈ A) (h2 : 2 ≤ A.card) :
      A.card ≤ (P x).card ∧ (P x).card + 4 ≤ (D x).card ∧ (D x).card ≤ 8 := by
    have hLe := card_le_card (inGroup A hA x hx)
    have hX := oldHigh x (high A hA hx)
    obtain ⟨_,_,_,hP,hD,_⟩ := groupGeometry hp hJ hJG hS hX.1 hX.2.1 (h2.trans hLe)
    exact ⟨hLe,hP,hD⟩
  have hSize (A : Finset V) (hA : A ∈ blocks) : A.Nonempty ∧ A.card ≤ 4 := by
    obtain ⟨x,hx⟩ := (hBlocks A hA).1
    refine ⟨⟨x,hx⟩,?_⟩
    by_cases h2 : 2 ≤ A.card
    · obtain ⟨hA,hP,hD⟩ := bounds A hA x hx h2
      omega
    · omega
  let reserved := blocks.filter fun A => A.card = 2 ∧ ∃ x ∈ A, (D x).card = 6 ∧ ¬ s.FreeLeft x
  have hRes (A : Finset V) (hA : A ∈ reserved) :
      ∃ x ∈ A, ∃ U : Finset V, U ⊆ Low ∧ U.card = 3 ∧ Clq L U ∧ U ⊆ s.fixed ∧
        ∀ z ∈ U, L.Adj x z := by
    obtain ⟨hAb,hA2,x,hx,hSix,hNon⟩ := mem_filter.mp hA
    have hxH := oldHigh x (high A hAb hx)
    obtain ⟨U,hU3,hUC,hUL,hUN,hAdj⟩ := reservedTriangle hp hFull hShare
      hJ hJG hS hxH.1 hxH.2.1 hNon hSix
    have hUF : U ⊆ s.fixed := by
      intro v hv
      have hvS := (mem_filter.mp (hUL hv)).1
      exact mem_sdiff.mpr ⟨(s.critical_degrees hG hp hJ hJG hS hvS).1,
        fun h => hUN v hv (mem_releasables_bk.mp h).2⟩
    have hUD (z : V) (hz : z ∈ U) : ¬ DetachableEndpoint J S z := by
      rintro ⟨y,E,D',hDet⟩
      have h5 := ((BK.Detachable.sep hDet).l310_degrees hJ hMax (hDet.color_relations hJ).1
        (hDet.color_relations hJ).2).2.2.2.2.1
      have h4 := (mem_filter.mp (hUL hz)).2
      omega
    have hZT (z : V) (hz : z ∈ U) : z ∈ T := by
      have hn : z ∈ nb J S x := mem_nb.mpr ⟨(mem_filter.mp (hUL hz)).1,hAdj z hz⟩
      exact (mem_nb.mp (hxH.2.2.2.symm ▸ hn)).1
    refine ⟨x,hx,U,?_,hU3,?_,hUF,?_⟩
    · intro z hz
      have h4 := hL.min_degree (hZT z hz)
      have h5 := hLM z (hZT z hz)
      have hNot : (nb L T z).card ≠ 5 := fun h =>
        (by decide : (4 : ℕ) ≠ 5) (((mem_filter.mp (hUL hz)).2).symm.trans
          (oldHigh z (mem_filter.mpr ⟨hZT z hz,h⟩)).2.1)
      exact mem_filter.mpr ⟨hZT z hz,by omega⟩
    · exact fun z hz w hw hn => (hOld z w (hUD z hz) (hUD w hw)).mpr (hUC z hz w hw hn)
    · exact fun z hz => (hOld x z hxH.2.2.1 (hUD z hz)).mpr (hAdj z hz)
  have hR (A : Finset V) (hA : A ∈ reserved) :
      ∃ (x : V) (U : Finset V), x ∈ A ∧ U ⊆ Low ∧ U.card = 3 ∧ Clq L U ∧ U ⊆ s.fixed ∧
        ∀ z ∈ U, L.Adj x z := by
    obtain ⟨x,hx,U,hU⟩ := hRes A hA
    exact ⟨x,U,hx,hU⟩
  choose des tri hTri using hR
  obtain ⟨v0,-⟩ := card_pos.mp (show 0 < B.card by omega)
  let designated (A : Finset V) := if hA : A ∈ reserved then des A hA else v0
  let triangle (A : Finset V) := if hA : A ∈ reserved then tri A hA else ∅
  have triInfo (A : Finset V) (hA : A ∈ reserved) :
      designated A ∈ A ∧ triangle A ⊆ Low ∧ (triangle A).card = 3 ∧ Clq L (triangle A) ∧
        triangle A ⊆ s.fixed ∧ ∀ z ∈ triangle A, L.Adj (designated A) z := by
    simpa only [designated,triangle,dif_pos hA] using hTri A hA
  let active := ((blocks \ reserved).filter (fun A => 2 ≤ A.card)).biUnion id
  have registered (x : V) (hx : x ∈ active) :
      ∃ i : a.index, a.classEmbedding i = D x ∧ x ∈ (a.domains i).selected s ∧
        2 ≤ (survivingHighs J S ((a.domains i).selected s)).card := by
    obtain ⟨A,hA,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hAb,hNo⟩ := mem_sdiff.mp (mem_filter.mp hA).1
    have h2 := (mem_filter.mp hA).2
    obtain ⟨hGP,hPS,hD⟩ := bounds A hAb x hx h2
    have hxH := oldHigh x (high A hAb hx)
    have hFree : (D x).card = 6 → ∀ z ∈ P x, s.FreeLeft z := by
      intro hSix z hz
      have hA2 : A.card = 2 := by omega
      have hEq : A = P x := eq_of_subset_of_card_le (inGroup A hAb x hx) (by omega)
      have hzA : z ∈ A := hEq.symm ▸ hz
      by_contra hn
      exact hNo (mem_filter.mpr ⟨hAb,hA2,z,hzA,(shared A hAb x z hx hzA).2 ▸ hSix,hn⟩)
    obtain ⟨dom,hFit⟩ := initialLaw potentialUniversality groupGeometry nonfreeGroupGeometry pairedExhaustion hG ha hTips hAd hAd.1 hBal hJ hJG hS
      hxH.1 hxH.2.1 (h2.trans hGP) hFree
    let i : a.index := ⟨D x,hMaxReg (D x) dom hFit⟩
    have hQ : s.right ∩ D x = nb G s.right x := group_support_on_right hG hp (relHigh x (high A hAb hx))
    have hP : (a.domains i).selected s = P x := (a.fits i.val i.property).1.trans (congrArg s.group hQ)
    refine ⟨i,rfl,hP.symm ▸ inGroup A hAb x hx hx, h2.trans (card_le_card ?_)⟩
    intro z hz
    have hzH := oldHigh z (high A hAb hz)
    exact mem_survivingHighs.mpr ⟨hP.symm ▸ inGroup A hAb x hx hz,hzH.2.1,hzH.2.2.1⟩
  choose ix hIx using registered
  have chooseLow (x : V) (hx : x ∈ active) : ∃ U : Finset V, U.card = 2 ∧
      ∀ z ∈ U, z ∈ Low ∧ z ∈ s.fixed ∧ L.Adj x z ∧ G.Adj x z ∧ z ∉ a.classEmbedding (ix x hx) ∧
        (nb G (BK.ConflictDomain.members (a.domains (ix x hx))) z).card ≤ (BK.ConflictDomain.capacity (a.domains (ix x hx))) + 1 := by
    obtain ⟨A,hA,hxA⟩ := mem_biUnion.mp hx
    have hxH := oldHigh x (high A (mem_sdiff.mp (mem_filter.mp hA).1).1 hxA)
    let i := ix x hx
    have hI := hIx x hx
    have h2 := (a.domains i).qualified_two hG hp hFull (a.fits i.val i.property) hI.2.1
    obtain ⟨U,hU,hU2⟩ := exists_subset_card_eq h2
    refine ⟨U,hU2,fun z hz => ?_⟩
    obtain ⟨hNbr,hQual⟩ := mem_filter.mp (hU hz)
    have hzN : z ∈ nb G (s.left \ D x) x := hI.1 ▸ hNbr
    obtain ⟨hzS,hzF,hz4,_⟩ := group_outside_fixed hG hp hShare hJ hJG hS hxH.1 hxH.2.1 hzN
    have hN := (mem_nb.mp hzN).2
    have hJx := ((s.critical_degrees hG hp hJ hJG hS hxH.1).2.2.2.2.1 hxH.2.1).2
    have hH : z ∈ nb L T x := (hxH.2.2.2.trans hJx).symm ▸ mem_nb.mpr ⟨hS hzS,hN⟩
    have hzT := (mem_nb.mp hH).1
    have hz5 := hLM z hzT
    have hzMin := hL.min_degree hzT
    have hn : (nb L T z).card ≠ 5 := fun h =>
      (by decide : (4 : ℕ) ≠ 5) (hz4.symm.trans (oldHigh z (mem_filter.mpr ⟨hzT,h⟩)).2.1)
    exact ⟨mem_filter.mpr ⟨hzT,by omega⟩,hzF,(mem_nb.mp hH).2,hN,(mem_sdiff.mp (mem_nb.mp hNbr).1).2,hQual⟩
  choose choice hChoice using chooseLow
  let C (x : V) : Finset V := if hx : x ∈ active then choice x hx else ∅
  have cInfo (x : V) (hx : x ∈ active) : (C x).card = 2 ∧
      ∀ z ∈ C x, z ∈ Low ∧ z ∈ s.fixed ∧ L.Adj x z ∧ G.Adj x z ∧ z ∉ a.classEmbedding (ix x hx) ∧
        (nb G (BK.ConflictDomain.members (a.domains (ix x hx))) z).card ≤ (BK.ConflictDomain.capacity (a.domains (ix x hx))) + 1 := by
    simpa [C,hx] using hChoice x hx
  let W := active.biUnion C ∪ reserved.biUnion triangle
  have hWF : W ⊆ s.fixed := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
      exact ((cInfo x hx).2 z hz).2.1
    · obtain ⟨A,hA,hz⟩ := mem_biUnion.mp hz
      exact (triInfo A hA).2.2.2.2.1 hz
  have hFixedOld (z : V) (hz : z ∈ s.fixed) : ¬ DetachableEndpoint J S z := by
    rintro ⟨y,E,D',hDet⟩
    have h5 := ((BK.Detachable.sep hDet).l310_degrees hJ hMax (hDet.color_relations hJ).1
      (hDet.color_relations hJ).2).2.2.2.2.1
    have hR := ((s.critical_degrees hG hp hJ hJG hS (BK.PairSeparation.hu (BK.Detachable.sep hDet))).2.2.2.2.1 h5).1
    exact (mem_sdiff.mp hz).2 (mem_releasables_bk.mpr ⟨hS (BK.PairSeparation.hu (BK.Detachable.sep hDet)),hR⟩)
  have hOldW (z : V) (hz : z ∈ W) (w : V) (hw : w ∈ W) (hzw : L.Adj z w) : G.Adj z w :=
    hJG ((hOld z w (hFixedOld z (hWF hz)) (hFixedOld w (hWF hw))).mp hzw)
  have noSame (x : V) (hx : x ∈ active) (u : V) (hu : u ∈ active) (hn : x ≠ u)
      (z : V) (hz : z ∈ C x) (w : V) (hw : w ∈ C u)
      (P : Finset V) (hP : s.Packet P) (hzP : z ∈ P) (hwP : w ∈ P) : False := by
    have xH : x ∈ High := by
      obtain ⟨A,hA,hxA⟩ := mem_biUnion.mp hx
      exact high A (mem_sdiff.mp (mem_filter.mp hA).1).1 hxA
    have uH : u ∈ High := by
      obtain ⟨A,hA,huA⟩ := mem_biUnion.mp hu
      exact high A (mem_sdiff.mp (mem_filter.mp hA).1).1 huA
    have hX := oldHigh x xH
    have hU := oldHigh u uH
    have hZ := (cInfo x hx).2 z hz
    have hW := (cInfo u hu).2 w hw
    exact (hStop (ix x hx) (ix u hu) x u).false
      ⟨J,S,hJ,hJG,hS,(hIx x hx).2.1,(hIx u hu).2.1,hX.1,hU.1,hX.2.1,hU.2.1,
        (hIx x hx).2.2,(hIx u hu).2.2,hX.2.2.1,hU.2.2.1,hn,P,hP,z,w,hzP,hwP,
        hZ.2.2.2.1,hW.2.2.2.1,hZ.2.2.2.2.1,hW.2.2.2.2.1,hZ.2.2.2.2.2,hW.2.2.2.2.2⟩
  have hlrg : ∃ A ∈ blocks, 3 ≤ A.card := by
    obtain ⟨A,hA,hSub⟩ := hContain B hBA (card_pos.mp (by omega)) hBC
    exact ⟨A,hA,hB3 ▸ card_le_card hSub⟩
  let Test : LowChoiceData L T :=
    { components := blocks
      reserved := reserved
      designated := designated
      triangle := triangle
      choice := C
      components_cover := hCover
      separate := hSep
      component_size := hSize
      component_clique := fun A hA => (hBlocks A hA).2
      large := hlrg
      reserved_subset := filter_subset _ _
      reserved_pair := fun A hA => (mem_filter.mp hA).2.1
      designated_mem := fun A hA => (triInfo A hA).1
      triangle_low := fun A hA => (triInfo A hA).2.1
      triangle_card := fun A hA => (triInfo A hA).2.2.1
      triangle_clique := fun A hA => (triInfo A hA).2.2.2.1
      triangle_adj := fun A hA => (triInfo A hA).2.2.2.2.2
      choice_low := fun x hx z hz => ((cInfo x hx).2 z hz).1
      choice_card := fun x hx => (cInfo x hx).1
      choice_adj := fun x hx z hz => ((cInfo x hx).2 z hz).2.2.1
      choice_disjoint := by
        intro x hx u hu hn
        apply disjoint_left.mpr
        intro z hz hw
        obtain ⟨P,hP,hzP⟩ := packet_for_fixed ((cInfo x hx).2 z hz).2.1
        exact noSame x hx u hu hn z hz z hw P hP hzP hzP
      components_respect := by
        dsimp only
        intro x hx u hu z hz w hw hzC hwC hPath
        by_contra hn
        obtain ⟨P,hP,hzP⟩ := packet_for_fixed (hWF hz)
        exact noSame x hx u hu hn z hzC w hwC P hP hzP
          (reachable_in_packet (J := L) hP hWF hOldW ⟨z,hz⟩ ⟨w,hw⟩ hzP hPath) }
  have hHigh : Test.highVertices = High := hCover
  exact LowChoiceData.l82 Test hL hLM (hHigh.symm ▸ hGap)

end WitnessTests

section Closing

variable {F : FirstFamily G} {M : MarkMatching G} {H : Bool → Finset V}
  {I : MarkIndexing F M} {root base : State G}

theorem color_acting_shore (initialLaw : BKColoringLaws.InitialDomain G) (trialLaw : BKColoringLaws.DomainTrial G) (directed : BKMovePremises.DirectedPreservation G) (noReturn : BKMovePremises.NoReturn G) (reservedTriangle : (∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    (hFull : s.vacancies = ∅) (hShare : s.SharesSupport)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hnFree : ¬ s.FreeLeft x) (hSix : (s.supportClass x).card = 6),
    ∃ T, T.card = 3 ∧ Clq J T ∧ T ⊆ (S.filter (fun v => (nb J S v).card = 4)) ∧
      (∀ v ∈ T, ¬ s.ReleasableLeft v) ∧ ∀ v ∈ T, J.Adj x v)) (potentialUniversality : (∀ (F : FirstFamily G)
    {H : Bool → Finset V} (ha : F.Anchors H) (hmax : F.MaximalTips H)
    {s : State G} (hs : s ∈ F.carrier) (hH : Holds H s) (hfull : s.vacancies = ∅)
    (right : Bool) {x : V} (hx : x ∈ (s.orient right).left) (hf : (s.orient right).FreeLeft x)
    (hr : (s.orient right).ReleasableLeft x),
    let Q := nb G (s.orient right).right x
    let C := fiveClass G (insert x Q)
    UniversalIn (G := G) C x ∧ ∀ y ∈ Q, y ∉ H (!right) → UniversalIn (G := G) C y)) (groupGeometry : (∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hP : 2 ≤ (s.group (nb G s.right x)).card),
    let Q := nb G s.right x
    let P := s.group Q
    let D := s.supportClass x
    Clq G P ∧ P ⊆ S ∧ s.right ∩ D = Q ∧ P.card + 4 ≤ D.card ∧
      D.card ≤ 8 ∧ ∃ A ⊆ D, Clq G A ∧ A.card = 6)) (nonfreeGroupGeometry : (∀ {s : State G} (hs : s.Primary)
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
          insert x (nb G univ x) = insert y (nb G univ y))))) (packetExclusion : (∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {P D C : Finset V} {x z : V} (hPD : P ⊆ D) (hx : x ∈ D) (hxP : x ∉ P)
    (hz : z ∈ C) (hPacket : s.Packet C) (hxz : G.Adj x z)
    (hQualified : (nb G D z).card ≤ P.card)
    (hShare : s.SharesSupport)
    (hTrial : ∀ v ∈ P, ∃ t, s.DirectReplacement t v x ∧ x ∈ nb G s.right v ∧ t.SharesSupport)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left),
    Disjoint C S)) (groupContacts : (∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hGroup : 2 ≤ (s.group (nb G s.right x)).card)
    {A : Finset V} (hA : A ⊆ s.group (nb G s.right x))
    (h5 : ∀ v ∈ A, (nb J S v).card = 5),
    let P := s.group (nb G s.right x)
    2 ≤ P.card ∧ P.card ≤ (s.supportClass x).card - 4 ∧
      (s.supportClass x).card - 4 ≤ 4 ∧ contacts G P (s.left \ S) ≤ P.card - A.card)) (pairedExhaustion : (∀ (F : FirstFamily G)
    {C D : Finset V} (hp : F.PairedIndex C D) {s : State G} (hs : s ∈ F.carrier),
    (s.left ∩ C).card = 4 ∧ (s.right ∩ D).card = 4 ∧
    (s.left ∩ C) ∪ (s.right ∩ D) = C ∪ D ∧
    LabelledPack (G := G) s.left (s.left ∩ C) C ∧
    LabelledPack (G := G) s.right (s.right ∩ D) D)) (h1 : DensityH1) (hG : Host G) (ha : F.Anchors H)
    (hTips : F.MaximalTips H) (hAd : I.Admissible H root)
    (hGeom : I.FullSupportGeometry H root base) {s : State G}
    (hs : I.OptimalState H root base s) :
    ∃ t, I.MoveReach H root base s t ∧ I.OptimalState H root base t ∧
      ∃ c : V → Fin 4, PC G t.left c := by
  classical
  letI : Fintype (State G) :=
    Fintype.ofInjective (fun a : State G => (a.left, a.right, a.vacancies)) (by
      intro a b h
      have hl := congrArg Prod.fst h
      have hr := congrArg (fun p => p.2.1) h
      have hv := congrArg (fun p => p.2.2) h
      cases a
      cases b
      dsimp at hl hr hv
      subst_vars
      rfl)
  have preserve {a b} (h : I.MoveStep H root base a b) :
      I.OptimalState H root base a → I.OptimalState H root base b := by
    obtain ⟨x, y, hm⟩ := h
    exact fun _ => (directed h1 hG I ha hTips hAd hGeom hm).1
  have nonincrease {a b} (h : I.MoveStep H root base a b) :
      (I.usableGroups H root base b).card ≤ (I.usableGroups H root base a).card :=
    card_le_card (usableGroups_subset I H root base (.single h))
  have decrease (a) (haOpt : I.OptimalState H root base a) (hOre : a.OreWitness) :
      ∃ b, I.MoveStep H root base a b ∧
        (I.usableGroups H root base b).card < (I.usableGroups H root base a).card := by
    obtain ⟨b, x, y, hm, hn⟩ := noReturn h1 hG I ha hTips hAd hGeom haOpt hOre
    have hStep : I.MoveStep H root base a b := ⟨x, y, hm⟩
    have hSub := usableGroups_subset I H root base (.single hStep)
    have hMem : a.groupCarrier (nb G a.right x) ∈ I.usableGroups H root base a :=
      (mem_usableGroups I H root base).mpr ⟨a, b, x, y, .refl, hm, rfl⟩
    exact ⟨b, hStep, card_lt_card (ssubset_of_subset_of_ne hSub
      (fun h => hn (h.symm ▸ hMem)))⟩
  obtain ⟨u,hu,huOpt,huOre⟩ := move_minimization (State G) (I.MoveStep H root base)
    (I.OptimalState H root base) State.OreWitness
    (fun a => (I.usableGroups H root base a).card) preserve nonincrease decrease s hs
  obtain ⟨a,hRegReach,haMax,haStop⟩ := l84 (trialLaw := trialLaw) (directed := directed) (packetExclusion := packetExclusion) (groupContacts := groupContacts) (pairedExhaustion := pairedExhaustion) h1 hG ha hTips hAd hGeom huOpt
  have haReach : I.MoveReach H root base u a.state :=
    RegisteredPosition.reach_to_moveReach hRegReach
  refine ⟨a.state,hu.trans haReach,a.optimal,?_⟩
  by_contra hn
  obtain ⟨J,d,S,hJ,hJG,hS⟩ := exists_critical_witness hn
  letI := d
  exact separated_no_witness (initialLaw := initialLaw) (reservedTriangle := reservedTriangle) (potentialUniversality := potentialUniversality) (groupGeometry := groupGeometry) (nonfreeGroupGeometry := nonfreeGroupGeometry) (pairedExhaustion := pairedExhaustion) h1 hG ha hTips hAd hGeom a haMax haStop (huOre _ haReach) hJ hJG hS

lemma opposite_coloring_along_moves (hG : Host G) {s t : State G}
    (h : I.MoveReach H root base s t) {c : V → Fin 4} (hc : PC G s.right c) :
    ∃ d : V → Fin 4, PC G t.right d := by
  induction h with
  | refl => exact ⟨c,hc⟩
  | tail _ h ih =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨x,y,hm⟩ := h
    have hp := F.primary _ hm.1.1.1.1.1
    obtain ⟨hMem,hAdj⟩ := replacement_opposite_iso hG hp hm.2.2.1 hm.2.2.2.1
    let f := Equiv.swap x y
    refine ⟨d ∘ f,fun u hu v hv huv => ?_⟩
    have hU := (hMem (f u)).mp (by simpa only [f,Equiv.swap_apply_self] using hu)
    have hV := (hMem (f v)).mp (by simpa only [f,Equiv.swap_apply_self] using hv)
    exact hd (f u) hU (f v) hV ((hAdj (f u) hU (f v) hV).mp
      (by simpa only [f,Equiv.swap_apply_self] using huv))

end Closing

section SwapShore
private lemma reverse_shores_twice (s : State G) : s.swap.swap = s := by
  cases s
  rfl

private lemma reverse_vacancy_step {a b : Position G} (h : VacancyStep a b) :
    VacancyStep (a.1.swap, a.2) (b.1.swap, b.2) := by
  cases h with
  | left he hb =>
    refine VacancyStep.right (a := (a.1.swap, a.2)) (b := (b.1.swap, b.2)) ?_ ?_
    · change a.1.swap.swap.ExchangeLeft b.1.swap.swap a.2 b.2
      simpa only [reverse_shores_twice] using he
    · change ¬ a.1.swap.swap.OpenLeft a.2
      simpa only [reverse_shores_twice] using hb
  | right he hb => exact VacancyStep.left (a := (a.1.swap, a.2)) (b := (b.1.swap, b.2)) he hb

private lemma reverse_first_step {s t : State G} (h : FirstStep s t) :
    FirstStep s.swap t.swap := by
  cases h with
  | releaseLeft hx hf ho hr =>
    simpa only [reverse_shores_twice] using
      (FirstStep.releaseRight (s := s.swap) (by simpa only [reverse_shores_twice] using hx)
        hf (by simpa only [reverse_shores_twice] using ho) (by simpa only [Function.onFun, reverse_shores_twice] using hr))
  | releaseRight hx hf ho hr =>
    simpa only [reverse_shores_twice] using FirstStep.releaseLeft hx hf ho hr
  | exchange h => exact FirstStep.exchange (reverse_vacancy_step h)
  | fillLeft hv ho =>
    simpa only [reverse_shores_twice] using
      (FirstStep.fillRight (s := s.swap) hv (by simpa only [reverse_shores_twice] using ho))
  | fillRight hv ho =>
    simpa only [reverse_shores_twice] using FirstStep.fillLeft (s := s.swap) hv ho
  | swapLeft h =>
    exact FirstStep.swapRight (by simpa only [reverse_shores_twice] using h)
  | swapRight h =>
    exact FirstStep.swapLeft h





private lemma side_reverse (s : State G) (b : Bool) : s.swap.side b = s.side (!b) := by
  cases b <;> rfl

private lemma orient_reverse (s : State G) (b : Bool) : s.swap.orient b = s.orient (!b) := by
  cases b
  · rfl
  · exact reverse_shores_twice s

private lemma holds_reverse {H : Bool → Finset V} {s : State G} (h : Holds H s) :
    Holds (fun b => H (!b)) s.swap := fun b => (side_reverse s b).symm ▸ h (!b)

private def reverseMatching (M : MarkMatching G) : MarkMatching G := by
  refine MarkMatching.mk (M.edges.map (Equiv.prodComm V V).toEmbedding) ?_ ?_ ?_ ?_
  ·
    intro a ha b hb h
    change a ∈ M.edges.map (Equiv.prodComm V V).toEmbedding at ha
    change b ∈ M.edges.map (Equiv.prodComm V V).toEmbedding at hb
    obtain ⟨p,hp,rfl⟩ := mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hb
    exact congrArg (Equiv.prodComm V V) (M.right_unique hp hq h)
  ·
    intro a ha b hb h
    change a ∈ M.edges.map (Equiv.prodComm V V).toEmbedding at ha
    change b ∈ M.edges.map (Equiv.prodComm V V).toEmbedding at hb
    obtain ⟨p,hp,rfl⟩ := mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hb
    exact congrArg (Equiv.prodComm V V) (M.left_unique hp hq h)
  ·
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_map.mp he
    exact (M.adj a ha).symm
  ·
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_map.mp he
    rintro ⟨K,hK,hb,hc⟩
    exact M.no_five a ha ⟨K,hK,hc,hb⟩

private lemma reverseMarks (M : MarkMatching G) (b : Bool) :
    (reverseMatching M).marks b = M.marks (!b) := by
  classical
  ext v
  cases b <;> simp [reverseMatching,MarkMatching.edges,MarkMatching.marks,mem_image,mem_map]

private def reverseLabel : RequiredLabel V ≃ RequiredLabel V :=
  ⟨fun x => (!x.1,x.2),fun x => (!x.1,x.2),
    fun ⟨b,D⟩ => by cases b <;> rfl,fun ⟨b,D⟩ => by cases b <;> rfl⟩

private def reverseIndex : MarkIndex V ≃ MarkIndex V where
  toFun
    | MarkIndex.required i slot => MarkIndex.required (reverseLabel i) slot
    | MarkIndex.paired C D => MarkIndex.paired D C
  invFun
    | MarkIndex.required i slot => MarkIndex.required (reverseLabel i) slot
    | MarkIndex.paired C D => MarkIndex.paired D C
  left_inv := by
    intro k
    cases k with
    | required i slot =>
      obtain ⟨b,D⟩ := i
      cases b <;> rfl
    | paired C D => rfl
  right_inv := by
    intro k
    cases k with
    | required i slot =>
      obtain ⟨b,D⟩ := i
      cases b <;> rfl
    | paired C D => rfl

private def reverseIndexing {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) : MarkIndexing F.swap (reverseMatching M) := by
    refine MarkIndexing.mk I.split I.split_iff (fun v => reverseIndex (I.index v)) ?_
    intro v hv
    rw [reverseMarks,reverseMarks] at hv
    have h : ValidMarkIndex F I.split v (I.index v) := I.valid v (by simpa [union_comm] using hv)
    cases he : I.index v with
    | required i slot =>
      simp only [he,ValidMarkIndex] at h
      change (∀ t ∈ F.swap.carrier, t.SoleRequiredAt v (reverseLabel i)) ∧ _ ∧ _
      refine ⟨fun t ht => ?_,h.2⟩
      simpa only [reverse_shores_twice,reverseLabel,Equiv.coe_fn_mk] using (h.1 t.swap ht).swap
    | paired C D =>
      simp only [he,ValidMarkIndex] at h
      change F.swap.PairedIndex D C ∧ UniversalIn (G := G) (D ∪ C) v
      refine ⟨?_,by simpa only [union_comm] using h.2⟩
      rcases h.1 with h | h
      · exact Or.inr (by
          have e : F.swap.swap = F := by cases F; simp [FirstFamily.swap, FirstFamily.carrier, reverse_shores_twice]
          exact e.symm ▸ h)
      · exact Or.inl h

private lemma reverseActive (F : FirstFamily G) (b : Bool) (D : Finset V) :
    F.swap.Active b D ↔ F.Active (!b) D := by
  constructor
  · rintro ⟨s,hs,v,hv,hi,h4⟩
    have hSide := side_reverse s.swap b
    rw [reverse_shores_twice] at hSide
    exact ⟨s.swap,hs,v,hv,hSide ▸ hi,hSide ▸ h4⟩
  · rintro ⟨s,hs,v,hv,hi,h4⟩
    exact ⟨s.swap,by simpa only [FirstFamily.swap,FirstFamily.carrier,Set.mem_ofPred_eq,reverse_shores_twice] using hs,
      v,hv,(side_reverse s b).symm ▸ hi,(side_reverse s b).symm ▸ h4⟩

private def reverseAnchors {F : FirstFamily G} {H : Bool → Finset V} (ha : F.Anchors H) :
    F.swap.Anchors (fun b => H (!b)) :=
  (BK.State.FirstFamily.Anchors.mk (fun b => ha.label (!b)) (fun b => ha.distinct (!b)) (
    fun b x h => (reverseActive F b _).mpr (ha.active (!b) x h)) (fun b => ha.tip (!b)))

private lemma reverseTips {F : FirstFamily G} {H : Bool → Finset V} (hTips : F.MaximalTips H) :
    F.swap.MaximalTips (fun b => H (!b)) := by
  intro t ht hH b C A T hAct hEq hCo hAll x hx
  have hOld : Holds H t.swap := by
    intro c
    have hr := holds_reverse hH
    simpa using hr c
  have hSide := side_reverse t.swap b
  rw [reverse_shores_twice] at hSide
  exact hTips t.swap ht hOld (!b) ((reverseActive F b C).mp hAct) hEq hCo hAll x (hSide ▸ hx)

private lemma reverseHeld {H : Bool → Finset V} {s t : State G}
    (h : HeldReach H s t) : HeldReach (fun b => H (!b)) s.swap t.swap := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨reverse_first_step h.1,holds_reverse h.2⟩

private lemma reverseMarked {H : Bool → Finset V} {M : MarkMatching G} {s t : State G}
    (h : MarkedReach H M s t) : MarkedReach (fun b => H (!b)) (reverseMatching M) s.swap t.swap := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    exact ih.tail ⟨reverse_first_step h.1,holds_reverse h.2.1,fun b =>
      reverseMarks M b ▸ holds_reverse h.2.2 b⟩

private lemma reverseFull {F : FirstFamily G} {M : MarkMatching G}
    {H : Bool → Finset V} {root base s : State G}
    (h : FullMarkedState F H M root base s) :
    FullMarkedState F.swap (fun b => H (!b)) (reverseMatching M) root.swap base.swap s.swap :=
  ⟨by simpa only [FirstFamily.swap,FirstFamily.carrier,Set.mem_ofPred_eq,reverse_shores_twice] using h.1,
    reverseHeld h.2.1,holds_reverse h.2.2.1,fun b => reverseMarks M b ▸ holds_reverse h.2.2.2.1 b,
    reverseMarked h.2.2.2.2.1,h.2.2.2.2.2⟩

private lemma reverseFull_back {F : FirstFamily G} {M : MarkMatching G}
    {H : Bool → Finset V} {root base s : State G}
    (h : FullMarkedState F.swap (fun b => H (!b)) (reverseMatching M) root.swap base.swap s.swap) :
    FullMarkedState F H M root base s := by
  have hHeld := reverseHeld h.2.1
  have hMark := reverseMarked h.2.2.2.2.1
  have hM : reverseMatching (reverseMatching M) = M := by
    cases M
    simp [reverseMatching,MarkMatching.edges,Finset.map_map,Function.Embedding.trans]
  simp only [reverse_shores_twice,Bool.not_not,hM] at hHeld hMark
  refine ⟨by simpa only [FirstFamily.swap,FirstFamily.carrier,Set.mem_ofPred_eq,reverse_shores_twice] using h.1,
    hHeld,?_,?_,hMark,h.2.2.2.2.2⟩
  · simpa only [reverse_shores_twice,Bool.not_not] using holds_reverse h.2.2.1
  · intro b
    have hs := holds_reverse h.2.2.2.1 b
    change (reverseMatching M).marks (!b) ⊆ s.swap.swap.side b at hs
    rwa [reverseMarks,Bool.not_not,reverse_shores_twice] at hs

private lemma reverseChoices {F : FirstFamily G} {M : MarkMatching G}
    (H : Bool → Finset V) (i : RequiredLabel V) :
    F.swap.balanceChoices (fun b => H (!b)) (reverseMatching M) i = F.balanceChoices H M (reverseLabel i) := by
  classical
  ext v
  obtain ⟨b,D⟩ := i
  have hS :
      (∀ t ∈ F.swap.carrier, t.SoleRequiredAt v (b,D)) ↔
      ∀ t ∈ F.carrier, t.SoleRequiredAt v (!b,D) := by
    constructor
    · intro h t ht
      have hp : t.swap ∈ F.swap.carrier := by
        simpa only [FirstFamily.swap,FirstFamily.carrier,Set.mem_ofPred_eq,reverse_shores_twice] using ht
      simpa only [reverse_shores_twice] using (h t.swap hp).swap
    · intro h t ht
      simpa only [reverse_shores_twice,Bool.not_not] using (h t.swap ht).swap
  simp only [FirstFamily.balanceChoices,mem_filter,mem_univ,true_and,reverseMarks,reverseLabel,
    Equiv.coe_fn_mk,Bool.not_false,Bool.not_true,union_comm (H true) (H false),
    union_comm (M.marks true) (M.marks false),hS,Set.mem_ofPred_eq]
  simp

private lemma reverseLabelMarks {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) (i : RequiredLabel V) (b : Bool) :
    (reverseIndexing I).labelMarks i b = I.labelMarks (reverseLabel i) (!b) := by
  classical
  ext v
  rw [MarkIndexing.labelMarks,MarkIndexing.labelMarks,reverseMarks,mem_filter,mem_filter]
  apply and_congr_right
  intro _
  constructor <;> rintro ⟨slot,h⟩ <;> refine ⟨slot,?_⟩
  · apply reverseIndex.injective
    simpa [reverseIndexing,MarkIndexing.index,reverseIndex,reverseLabel] using h
  · change reverseIndex (I.index v) = _
    rw [h]
    cases i with
    | mk side D => cases side <;> rfl

private lemma reverseScore {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) (H : Bool → Finset V) (s : State G) :
    (reverseIndexing I).balanceScore (fun b => H (!b)) s.swap = I.balanceScore H s := by
  classical
  unfold MarkIndexing.balanceScore
  refine sum_bij (fun i _ => reverseLabel i) ?_ ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (reverseActive F i.1 i.2).mp (mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => reverseLabel.injective h
  · intro i hi
    obtain ⟨b,D⟩ := i
    exact ⟨(!b,D),mem_filter.mpr ⟨mem_univ _,(reverseActive F (!b) D).mpr
      (by simpa using (mem_filter.mp hi).2)⟩,by cases b <;> rfl⟩
  · intro i _
    rw [MarkIndexing.balanceTerm,MarkIndexing.balanceTerm,reverseLabelMarks,
      reverseLabelMarks,side_reverse,reverseChoices]
    cases i with
    | mk b D => cases b <;> rfl

private lemma reverseBalance {F : FirstFamily G} {M : MarkMatching G}
    {I : MarkIndexing F M} {H : Bool → Finset V} {root base s : State G}
    (hs : I.BalancedState H root base s) :
    (reverseIndexing I).BalancedState (fun b => H (!b)) root.swap base.swap s.swap := by
  refine ⟨reverseFull hs.1,fun t ht => ?_⟩
  have ht' : FullMarkedState F H M root base t.swap := reverseFull_back
    (by simpa only [reverse_shores_twice] using ht)
  have h := hs.2 _ ht'
  rw [reverseScore,← reverse_shores_twice t]
  rw [reverseScore]
  exact h

private lemma reverseBalance_back {F : FirstFamily G} {M : MarkMatching G}
    {I : MarkIndexing F M} {H : Bool → Finset V} {root base s : State G}
    (hs : (reverseIndexing I).BalancedState (fun b => H (!b)) root.swap base.swap s.swap) :
    I.BalancedState H root base s :=
  ⟨reverseFull_back hs.1,fun t ht => by simpa only [reverseScore] using hs.2 t.swap (reverseFull ht)⟩

private lemma reverseOptimal {F : FirstFamily G} {M : MarkMatching G}
    {I : MarkIndexing F M} {H : Bool → Finset V} {root base s : State G}
    (hs : I.OptimalState H root base s) :
    (reverseIndexing I).OptimalState (fun b => H (!b)) root.swap base.swap s.swap := by
  have o5 (t : State G) : t.swap.isolatedO5Total = t.isolatedO5Total :=
    Nat.add_comm _ _
  have red (t : State G) : t.swap.redTotal = t.redTotal := Nat.add_comm _ _
  have releasable (t : State G) : t.swap.releasableTotal = t.releasableTotal := by
    unfold State.releasableTotal
    rw [reverse_shores_twice,Nat.add_comm]
  have back (t : State G)
      (ht : (reverseIndexing I).BalancedState (fun b => H (!b)) root.swap base.swap t) :
      I.BalancedState H root base t.swap :=
    reverseBalance_back (by simpa only [reverse_shores_twice] using ht)
  refine ⟨⟨reverseBalance hs.1.1,?_,?_⟩,?_⟩
  · intro t ht
    simpa only [o5,reverse_shores_twice] using hs.1.2.1 t.swap (back t ht)
  · intro t ht he
    rw [o5] at he
    simpa only [red,reverse_shores_twice] using hs.1.2.2 t.swap (back t ht) ((o5 t).trans he)
  · intro t ht
    have ht' : I.ReducedState H root base t.swap := by
      refine ⟨back t ht.1,fun u hu => ?_,fun u hu he => ?_⟩
      · simpa only [o5] using ht.2.1 u.swap (reverseBalance hu)
      · simpa only [red] using ht.2.2 u.swap (reverseBalance hu) ((o5 u).trans (he.trans (o5 t)))
    simpa only [releasable] using hs.2 t.swap ht'

private lemma reverseAdmissible {F : FirstFamily G} {M : MarkMatching G}
    {I : MarkIndexing F M} {H : Bool → Finset V} {root : State G}
    (hAd : I.Admissible H root) :
    (reverseIndexing I).Admissible (fun b => H (!b)) root.swap := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro k
    obtain ⟨k,rfl⟩ := reverseIndex.surjective k
    have eq (b : Bool) :
        ((reverseMatching M).marks b).filter (fun x => (reverseIndexing I).index x = reverseIndex k) =
          (M.marks (!b)).filter fun x => I.index x = k := by
      rw [reverseMarks]
      ext v
      simp [reverseIndexing,MarkIndexing.index,reverseIndex.injective.eq_iff]
    dsimp only
    rw [eq,eq]
    exact (hAd.1 k).symm
  · simpa only [reverseMarks,Bool.not_false,Bool.not_true,union_comm (H true) (H false),
      union_comm (M.marks true) (M.marks false)] using hAd.2.1
  · obtain ⟨s,hs,hr,hH,hM⟩ := hAd.2.2
    exact ⟨s.swap,by simpa only [FirstFamily.swap,FirstFamily.carrier,Set.mem_ofPred_eq,reverse_shores_twice] using hs,
      reverseHeld hr,holds_reverse hH,fun b => reverseMarks M b ▸ holds_reverse hM b⟩

private lemma reverseGeometry {F : FirstFamily G} {M : MarkMatching G}
    {I : MarkIndexing F M} {H : Bool → Finset V} {root base : State G}
    (h : I.FullSupportGeometry H root base) :
    (reverseIndexing I).FullSupportGeometry (fun b => H (!b)) root.swap base.swap := by
  have back (t : State G) (ht : FullMarkedState F.swap (fun b => H (!b)) (reverseMatching M) root.swap base.swap t) :
      FullMarkedState F H M root base t.swap :=
    reverseFull_back (by simpa only [reverse_shores_twice] using ht)
  have pot (b : Bool) (x : V) (D : Finset V)
      (hp : MarkedPotential F.swap (fun b => H (!b)) (reverseMatching M) root.swap base.swap b x D) :
      MarkedPotential F H M root base (!b) x D := by
    obtain ⟨s,hs,hx,hF,hR,hD⟩ := hp
    have he : s.swap.orient (!b) = s.orient b := by rw [orient_reverse,Bool.not_not]
    exact ⟨s.swap,back s hs,he.symm ▸ hx,he.symm ▸ hF,he.symm ▸ hR,he.symm ▸ hD⟩
  refine ⟨fun s hs b => ?_,fun b x y C D hn hx hy =>
    h.2 (!b) x y C D hn (pot b x C hx) (pot b y D hy)⟩
  have he : s.swap.orient (!b) = s.orient b := by rw [orient_reverse,Bool.not_not]
  exact he ▸ h.1 s.swap (back s hs) (!b)

end SwapShore


theorem no_host_of_density (geometryLaw : BKColoringLaws.MarkedGeometry G) (initialLaw : BKColoringLaws.InitialDomain G) (trialLaw : BKColoringLaws.DomainTrial G) (directed : BKMovePremises.DirectedPreservation G) (noReturn : BKMovePremises.NoReturn G) (h1 : DensityH1) (hG : Host G) (rule : (let F:=Finset V
let k (Q:F):=G.IsClique (Q:Set V)
let c (Q:F):=k Q∧Q.card=5
let f (X:F):=∀ Q⊆X,¬ c Q
let a (X:F):=(univ.filter fun B:Finset F=>
  (∀ Q∈B,k Q∧Q.card=4∧Q⊆X)∧(B:Set F).PairwiseDisjoint id).sup
  (fun B=> (G.edgeFinset∩(X\B.biUnion id).sym2).card+7*B.card)
let S:=F×F×F
let u (s:S)(i:Bool):=if i then s.2.1 else s.1
let o (s:S):=Disjoint s.1 s.2.1∧s.2.2=univ\(s.1∪s.2.1)∧f s.1∧f s.2.1
let p (s:S):=a s.1+a s.2.1+5*s.2.2.card
let R (s t:S):=o t∧∃ v∈s.2.2,∃ i,u t (!i)=u s (!i)∧
  (u t i=insert v (u s i)∨
   ¬f (insert v (u s i))∧∃ w∈u s i,u t i=(insert v (u s i)).erase w∧
      p t≤p s)
let r:=Relation.ReflTransGen (fun A B:F=> c A∧c B∧4≤(A∩B).card)
let d (Q:F)(C:F):=∀ x,x∈C↔∃ B,r Q B∧c B∧x∈B
let q (C:F)(x:V):=x∈C∧∃ y∈C,y≠x∧¬G.Adj x y
∀ (D:Set S)(L:Bool→Set F),D.Nonempty→
(∀ s∈D,o s∧s.2.2.card≤1∧∀ t,o t→p s≤p t)→
(∀ s∈D,∀ t,R s t→t∈D)→
(∀ s∈D,∀ i,∀ C∈L i,let Q:=u s i∩C; Q.card=4∧∃ B,c B∧Q⊆B∧d B C)→
∃ s∈D,s.2.2=∅∧∃ (H:Bool→F)(l:Bool→V→F),
  let h (t:S):=∀ i,H i⊆u t i
  h s∧(∀ i,Set.InjOn (l i) (H i:Set V)∧∀ x∈H i,l i x∈L i∧q (l i x) x)∧
  ∀ t∈D,h t→∀ i,∀ C∈L i,∀ x∈u t i,q C x→x∈H i)) (marked : (∀ (F : BK.State.FirstFamily G) {M : BK.State.MarkMatching G}
    (I : BK.State.MarkIndexing F M) {H : Bool → Finset V}
    (_ha : F.Anchors H) (_hm : F.MaximalTips H) {root : BK.State G},
    I.Admissible H root →
    ∃ s ∈ F.carrier, BK.State.HeldReach H root s ∧ BK.State.Holds H s ∧
      BK.State.Holds M.marks s ∧
      ∃ t ∈ F.carrier, BK.State.MarkedReach H M s t ∧ t.vacancies = ∅)) (maximize : BKMarkedModel.MaximumTrails G) (potentialInsert : (∀ {F : FirstFamily G} {M M' : MarkMatching G}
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
    I'.Admissible H root)) (optionalMover : (∀ {F : FirstFamily G} {M M' : MarkMatching G}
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
    I'.Admissible H root)) (pairedMover : (∀ {F : FirstFamily G} {M M' : MarkMatching G}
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
    I'.Admissible H root)) (freeMover : (∀ {F : FirstFamily G} {M M' : MarkMatching G}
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
    I'.Admissible H root)) (requiredNeighbor : (∀ (F : FirstFamily G)
    {s : State G} (hs : s ∈ F.carrier) (hfull : s.vacancies = ∅) (right : Bool)
    {x z : V} (hx : x ∈ (s.orient right).left) (hz : z ∈ (s.orient right).left)
    (hrx : (s.orient right).ReleasableLeft x) (hrz : (s.orient right).ReleasableLeft z)
    (hAdj : G.Adj x z) (hn : nb G (s.orient right).right x ≠ nb G (s.orient right).right z)
    (hnf : ¬ (s.orient right).FreeLeft x)
    (hreq : ¬ (s.orient right).swap.OptionalLeft
      (fiveClass G (insert x (nb G (s.orient right).right x)))),
    ∃ C D, F.PairedIndex C D ∧ UniversalIn (G := G) (C ∪ D) x)) (indexConsequences : (∀ (F : FirstFamily G) {s : State G}, s ∈ F.carrier → s.vacancies = ∅ →
    ∀ b : Bool, let a := s.orient b
    ∀ {x z}, x ∈ a.left → z ∈ a.left → a.ReleasableLeft x → a.ReleasableLeft z →
    G.Adj x z → nb G a.right x ≠ nb G a.right z →
    (∀ (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D)) {H : Bool → Finset V},
      F.Anchors H → F.MaximalTips H → Holds H s → ∃ k, ValidMarkIndex F split x k) ∧
    (∀ {M : MarkMatching G} (I : MarkIndexing F M), x ∈ M.marks false ∪ M.marks true →
      z ∈ M.marks false ∪ M.marks true → I.index x ≠ I.index z))) (separateReleasables : (∀ {s : State G}, s.Primary → s.vacancies = ∅ →
    ∀ {x z}, x ∈ s.left → z ∈ s.left → s.ReleasableLeft x → s.ReleasableLeft z →
    nb G s.right x ≠ nb G s.right z → ¬ ∃ K, Five G K ∧ x ∈ K ∧ z ∈ K)) (universalPairedIndex : (∀ {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) {C D : Finset V}, F.PairedIndex C D →
    ∀ {v : V}, UniversalIn (G := G) (C ∪ D) v →
    v ∈ M.marks false ∪ M.marks true → I.index v = MarkIndex.paired C D)) (pairedExhaustion : (∀ (F : FirstFamily G)
    {C D : Finset V} (hp : F.PairedIndex C D) {s : State G} (hs : s ∈ F.carrier),
    (s.left ∩ C).card = 4 ∧ (s.right ∩ D).card = 4 ∧
    (s.left ∩ C) ∪ (s.right ∩ D) = C ∪ D ∧
    LabelledPack (G := G) s.left (s.left ∩ C) C ∧
    LabelledPack (G := G) s.right (s.right ∩ D) D)) (potentialSeparation : (∀ (F : FirstFamily G)
    {s t : State G} (hs : s ∈ F.carrier) (ht : t ∈ F.carrier)
    (hsf : s.vacancies = ∅) (htf : t.vacancies = ∅)
    {x z : V} (hx : x ∈ s.left) (hz : z ∈ t.left)
    (hfx : s.FreeLeft x) (hfz : t.FreeLeft z)
    (hrx : s.ReleasableLeft x) (hrz : t.ReleasableLeft z)
    (hneq : fiveClass G (insert x (nb G s.right x)) ≠ fiveClass G (insert z (nb G t.right z))),
    ¬ ∃ K, Five G K ∧ x ∈ K ∧ z ∈ K)) (potentialFacts : ((∀ (F : FirstFamily G)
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
    ∃ k, ValidMarkIndex F split x k))) (groupContacts : (∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hGroup : 2 ≤ (s.group (nb G s.right x)).card)
    {A : Finset V} (hA : A ⊆ s.group (nb G s.right x))
    (h5 : ∀ v ∈ A, (nb J S v).card = 5),
    let P := s.group (nb G s.right x)
    2 ≤ P.card ∧ P.card ≤ (s.supportClass x).card - 4 ∧
      (s.supportClass x).card - 4 ≤ 4 ∧ contacts G P (s.left \ S) ≤ P.card - A.card)) (packetExclusion : (∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {P D C : Finset V} {x z : V} (hPD : P ⊆ D) (hx : x ∈ D) (hxP : x ∉ P)
    (hz : z ∈ C) (hPacket : s.Packet C) (hxz : G.Adj x z)
    (hQualified : (nb G D z).card ≤ P.card)
    (hShare : s.SharesSupport)
    (hTrial : ∀ v ∈ P, ∃ t, s.DirectReplacement t v x ∧ x ∈ nb G s.right v ∧ t.SharesSupport)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left),
    Disjoint C S)) (nonfreeGroupGeometry : (∀ {s : State G} (hs : s.Primary)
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
          insert x (nb G univ x) = insert y (nb G univ y))))) (groupGeometry : (∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hP : 2 ≤ (s.group (nb G s.right x)).card),
    let Q := nb G s.right x
    let P := s.group Q
    let D := s.supportClass x
    Clq G P ∧ P ⊆ S ∧ s.right ∩ D = Q ∧ P.card + 4 ≤ D.card ∧
      D.card ≤ 8 ∧ ∃ A ⊆ D, Clq G A ∧ A.card = 6)) (potentialUniversality : (∀ (F : FirstFamily G)
    {H : Bool → Finset V} (ha : F.Anchors H) (hmax : F.MaximalTips H)
    {s : State G} (hs : s ∈ F.carrier) (hH : Holds H s) (hfull : s.vacancies = ∅)
    (right : Bool) {x : V} (hx : x ∈ (s.orient right).left) (hf : (s.orient right).FreeLeft x)
    (hr : (s.orient right).ReleasableLeft x),
    let Q := nb G (s.orient right).right x
    let C := fiveClass G (insert x Q)
    UniversalIn (G := G) C x ∧ ∀ y ∈ Q, y ∉ H (!right) → UniversalIn (G := G) C y)) (reservedTriangle : (∀ {J : SimpleGraph V} [DecidableRel J.Adj] {s : State G} (hs : s.Primary)
    (hFull : s.vacancies = ∅) (hShare : s.SharesSupport)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hnFree : ¬ s.FreeLeft x) (hSix : (s.supportClass x).card = 6),
    ∃ T, T.card = 3 ∧ Clq J T ∧ T ⊆ (S.filter (fun v => (nb J S v).card = 4)) ∧
      (∀ v ∈ T, ¬ s.ReleasableLeft v) ∧ ∀ v ∈ T, J.Adj x v)) : False := by
  classical
  obtain ⟨F⟩ := l43_family hG
  obtain ⟨root,_,H,ha,_,hTips,hFull⟩ := F.anchored_from_triples hG (local_anchor_to_full hG rule)
  obtain ⟨M,I,base,hAd,hInit,hGeom⟩ := geometryLaw potentialFacts potentialSeparation universalPairedIndex separateReleasables indexConsequences requiredNeighbor freeMover pairedMover optionalMover potentialInsert maximize marked F hG ha hTips hFull
  obtain ⟨s,hs⟩ := I.exists_optimalState H root base
    (I.exists_reducedState H root base (I.exists_balancedState H root base hInit))
  obtain ⟨t,_,ht,c,hc⟩ := color_acting_shore initialLaw trialLaw directed noReturn (reservedTriangle := reservedTriangle) (potentialUniversality := potentialUniversality) (groupGeometry := groupGeometry) (nonfreeGroupGeometry := nonfreeGroupGeometry) (packetExclusion := packetExclusion) (groupContacts := groupContacts) (pairedExhaustion := pairedExhaustion) h1 hG ha hTips hAd hGeom hs
  obtain ⟨u,hu,huOpt,d,hd⟩ := color_acting_shore initialLaw trialLaw directed noReturn (reservedTriangle := reservedTriangle) (potentialUniversality := potentialUniversality) (groupGeometry := groupGeometry) (nonfreeGroupGeometry := nonfreeGroupGeometry) (packetExclusion := packetExclusion) (groupContacts := groupContacts) (pairedExhaustion := pairedExhaustion) h1 hG (reverseAnchors ha) (reverseTips hTips)
    (reverseAdmissible hAd) (reverseGeometry hGeom) (reverseOptimal ht)
  obtain ⟨e,he⟩ := opposite_coloring_along_moves hG hu (show PC G t.swap.right c from hc)
  obtain ⟨color,hColor⟩ := color_two_shores huOpt.1.1.1.2.2.2.2.2 hd he
  exact hG.nc color hColor

end BK


namespace BKOre

open Finset
open scoped Classical

def OreComposition {M N W : Type} (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
    (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W) : Prop :=
  A.Adj x y ∧ (∃ n ∈ S, B.Adj z n) ∧ (∃ n ∉ S, B.Adj z n) ∧
  (∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y)) ∧
  (∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n') ∧
  (∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔
    B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S))


def FiveOre {U : Type} (J : SimpleGraph U) : Prop :=
  ∀ P : (W : Type) → SimpleGraph W → Prop,
    (∀ (W : Type) (K : SimpleGraph W), Nonempty (K ≃g (⊤ : SimpleGraph (Fin 5))) → P W K) →
    (∀ (M N W : Type) (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
      (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W),
      P M A → P N B → OreComposition A B K x y z S e → P W K) →
    P U J



private lemma degree_through_equiv {M W : Type} [Fintype M] [Fintype W] [DecidableEq W]
    {K : SimpleGraph W} [DecidableRel K.Adj] (e : M ≃ W) (x : W) :
    K.degree x = (univ.filter fun m => K.Adj x (e m)).card := by
  have he : (univ.filter fun m => K.Adj x (e m)).image e = K.neighborFinset x := by
    ext v
    simp only [mem_image,mem_filter,mem_univ,true_and,SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨m,hm,he⟩ => he ▸ hm,fun hv => ⟨e.symm v,by simpa using hv,e.apply_symm_apply v⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← he, card_image_of_injective _ e.injective]

private lemma card_filter_sum {M N : Type} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    (p : M ⊕ N → Prop) [DecidablePred p] :
    (univ.filter p).card = ((univ : Finset M).filter (fun a => p (.inl a))).card +
      ((univ : Finset N).filter (fun b => p (.inr b))).card := by
  have he : univ.filter p =
      (((univ : Finset M).filter (fun a => p (.inl a))).map Function.Embedding.inl) ∪
      (((univ : Finset N).filter (fun b => p (.inr b))).map Function.Embedding.inr) := by
    ext x
    cases x <;> simp
  rw [he,card_union_of_disjoint,card_map,card_map]
  apply disjoint_left.mpr
  intro v hv hw
  obtain ⟨a,_,ha⟩ := mem_map.mp hv
  obtain ⟨b,_,hb⟩ := mem_map.mp hw
  cases ha.trans hb.symm

/-- Degrees at the Ore composition endpoints and the split vertex. -/
lemma OreComposition.degree_ends {M N W : Type} [Fintype M] [Fintype N] [Fintype W]
    [DecidableEq M] [DecidableEq N] [DecidableEq W]
    {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph W}
    [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel K.Adj]
    {x y : M} {z : N} {S : Set N} {e : M ⊕ {n : N // n ≠ z} ≃ W}
    (h : OreComposition A B K x y z S e) :
    let L := (B.neighborFinset z).filter (fun n => n ∈ S)
    let R := (B.neighborFinset z).filter (fun n => n ∉ S)
    L.card + R.card = B.degree z ∧
      K.degree (e (.inl x)) = A.degree x - 1 + L.card ∧
      K.degree (e (.inl y)) = A.degree y - 1 + R.card := by
  classical
  obtain ⟨hxy,_,_,hLeft,_,hCross⟩ := h
  let L := (B.neighborFinset z).filter (fun n => n ∈ S)
  let R := (B.neighborFinset z).filter (fun n => n ∉ S)
  have hSum : L.card + R.card = B.degree z :=
    card_filter_add_card_filter_not (fun n => n ∈ S)
  have hxLeft : ((univ : Finset M).filter (fun m => K.Adj (e (.inl x)) (e (.inl m)))).card =
      A.degree x - 1 := by
    have he : ((univ : Finset M).filter (fun m => K.Adj (e (.inl x)) (e (.inl m)))) =
        (A.neighborFinset x).erase y := by
      ext m
      simp only [mem_filter,mem_erase,mem_univ,true_and,hLeft,SimpleGraph.mem_neighborFinset]
      have eq : s(x,m) = s(x,y) ↔ m = y :=
        ⟨fun h => (Sym2.eq_iff.mp h).elim And.right (fun h => False.elim (hxy.ne h.1)),
          fun h => h ▸ rfl⟩
      exact ⟨fun ⟨h,h'⟩ => ⟨fun e => h' (eq.mpr e),h⟩,fun ⟨h,h'⟩ => ⟨h',fun e => h (eq.mp e)⟩⟩
    rw [he,card_erase_of_mem ((A.mem_neighborFinset x y).mpr hxy),SimpleGraph.card_neighborFinset_eq_degree]
  have hyLeft : ((univ : Finset M).filter (fun m => K.Adj (e (.inl y)) (e (.inl m)))).card =
      A.degree y - 1 := by
    have he : ((univ : Finset M).filter (fun m => K.Adj (e (.inl y)) (e (.inl m)))) =
        (A.neighborFinset y).erase x := by
      ext m
      simp only [mem_filter,mem_erase,mem_univ,true_and,hLeft,SimpleGraph.mem_neighborFinset]
      have eq : s(y,m) = s(x,y) ↔ m = x :=
        ⟨fun h => (Sym2.eq_iff.mp h).elim (fun h => False.elim (hxy.ne h.1.symm)) And.right,
          fun h => h ▸ Sym2.eq_swap⟩
      exact ⟨fun ⟨h,h'⟩ => ⟨fun e => h' (eq.mpr e),h⟩,fun ⟨h,h'⟩ => ⟨h',fun e => h (eq.mp e)⟩⟩
    rw [he,card_erase_of_mem ((A.mem_neighborFinset y x).mpr hxy.symm),SimpleGraph.card_neighborFinset_eq_degree]
  have hRight (a : M) (F : Finset N) (p : N → Prop) [DecidablePred p]
      (hF : F = (B.neighborFinset z).filter p)
      (hi : ∀ n : {n : N // n ≠ z}, K.Adj (e (.inl a)) (e (.inr n)) ↔ B.Adj z n.val ∧ p n.val) :
      ((univ : Finset {n : N // n ≠ z}).filter (fun n => K.Adj (e (.inl a)) (e (.inr n)))).card = F.card := by
    let f : {n : N // n ≠ z} ↪ N := Function.Embedding.subtype _
    have he : ((univ : Finset {n : N // n ≠ z}).filter
        (fun n => K.Adj (e (.inl a)) (e (.inr n)))).map f = F := by
      ext n
      rw [hF,mem_filter,SimpleGraph.mem_neighborFinset]
      constructor
      · rintro hn
        obtain ⟨m,hm,rfl⟩ := mem_map.mp hn
        exact (hi m).mp (mem_filter.mp hm).2
      · intro hn
        exact mem_map.mpr ⟨⟨n,hn.1.ne.symm⟩,mem_filter.mpr ⟨mem_univ _,(hi _).mpr hn⟩,rfl⟩
    rw [← he,card_map]
  have hXL := hRight x L (fun n => n ∈ S) rfl (fun n => by simpa [hxy.ne] using hCross x n)
  have hYR := hRight y R (fun n => n ∉ S) rfl (fun n => by simpa [hxy.ne.symm] using hCross y n)
  have hxSum := degree_through_equiv (K := K) e (e (.inl x))
  have hySum := degree_through_equiv (K := K) e (e (.inl y))
  rw [card_filter_sum,hxLeft,hXL] at hxSum
  rw [card_filter_sum,hyLeft,hYR] at hySum
  exact ⟨hSum,hxSum,hySum⟩


lemma OreComposition.two_two_split {M N W : Type} [Fintype M] [Fintype N] [Fintype W]
    [DecidableEq M] [DecidableEq N] [DecidableEq W]
    {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph W}
    [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel K.Adj]
    {x y : M} {z : N} {S : Set N} {e : M ⊕ {n : N // n ≠ z} ≃ W}
    (h : OreComposition A B K x y z S e)
    (hAx : 4 ≤ A.degree x) (hAy : 4 ≤ A.degree y) (hBz : 4 ≤ B.degree z)
    (hKx : K.degree (e (.inl x)) ≤ 5) (hKy : K.degree (e (.inl y)) ≤ 5) :
    let L := (B.neighborFinset z).filter (fun n => n ∈ S)
    let R := (B.neighborFinset z).filter (fun n => n ∉ S)
    A.degree x = 4 ∧ A.degree y = 4 ∧ B.degree z = 4 ∧ L.card = 2 ∧ R.card = 2 ∧
      K.degree (e (.inl x)) = 5 ∧ K.degree (e (.inl y)) = 5 := by
  let L := (B.neighborFinset z).filter (fun n => n ∈ S)
  let R := (B.neighborFinset z).filter (fun n => n ∉ S)
  change A.degree x = 4 ∧ A.degree y = 4 ∧ B.degree z = 4 ∧ L.card = 2 ∧ R.card = 2 ∧
      K.degree (e (.inl x)) = 5 ∧ K.degree (e (.inl y)) = 5
  have ⟨hSum,hxSum,hySum⟩ := h.degree_ends
  change L.card + R.card = B.degree z at hSum
  change K.degree (e (.inl x)) = A.degree x - 1 + L.card at hxSum
  change K.degree (e (.inl y)) = A.degree y - 1 + R.card at hySum
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩



lemma OreComposition.other_degrees {M N W : Type} [Fintype M] [Fintype N] [Fintype W]
    [DecidableEq M] [DecidableEq N] [DecidableEq W]
    {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph W}
    [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel K.Adj]
    {x y : M} {z : N} {S : Set N} {e : M ⊕ {n : N // n ≠ z} ≃ W}
    (h : OreComposition A B K x y z S e) :
    (∀ m, m ≠ x → m ≠ y → K.degree (e (.inl m)) = A.degree m) ∧
      ∀ n : {n : N // n ≠ z}, K.degree (e (.inr n)) = B.degree n.val := by
  classical
  obtain ⟨hxy,_,_,hLeft,hRight,hCross⟩ := h
  constructor
  · intro m hmx hmy
    have hl : ((univ : Finset M).filter (fun a => K.Adj (e (.inl m)) (e (.inl a)))) = A.neighborFinset m := by
      ext a
      simp only [mem_filter,mem_univ,true_and,hLeft,SimpleGraph.mem_neighborFinset]
      exact and_iff_left_of_imp fun _ he => (Sym2.eq_iff.mp he).elim
        (fun he => hmx he.1) (fun he => hmy he.1)
    have hr : ((univ : Finset {n : N // n ≠ z}).filter (fun n => K.Adj (e (.inl m)) (e (.inr n)))) = ∅ := by
      ext a
      simp [hCross,hmx,hmy]
    rw [degree_through_equiv (K := K) e,card_filter_sum,hl,hr,card_empty,add_zero,SimpleGraph.card_neighborFinset_eq_degree]
  · intro n
    let f : {n : N // n ≠ z} ↪ N := Function.Embedding.subtype _
    have hr : ((univ : Finset {n : N // n ≠ z}).filter (fun a =>
        K.Adj (e (.inr n)) (e (.inr a)))).map f = (B.neighborFinset n.val).erase z := by
      ext a
      simp only [mem_erase,SimpleGraph.mem_neighborFinset]
      constructor
      · intro h
        obtain ⟨w,hw,rfl⟩ := mem_map.mp h
        exact ⟨w.property,(hRight n w).mp (mem_filter.mp hw).2⟩
      · intro h
        exact mem_map.mpr ⟨⟨a,h.1⟩,mem_filter.mpr ⟨mem_univ _,(hRight n _).mpr h.2⟩,rfl⟩
    rw [degree_through_equiv (K := K) e,card_filter_sum,← card_map f,hr]
    by_cases hn : B.Adj z n.val
    · by_cases hs : n.val ∈ S
      · have hl : ((univ : Finset M).filter (fun a => K.Adj (e (.inr n)) (e (.inl a)))) = {x} := by
          ext a
          simp only [mem_filter,mem_univ,true_and,mem_singleton,K.adj_comm (e (.inr n)),hCross,hn,hs,not_true_eq_false,and_false,or_false,and_true]
        rw [hl,card_singleton,card_erase_of_mem ((B.mem_neighborFinset n.val z).mpr hn.symm),
          SimpleGraph.card_neighborFinset_eq_degree]
        have hp : 0 < B.degree n.val :=
          card_pos.mpr ⟨z,(B.mem_neighborFinset n.val z).mpr hn.symm⟩
        omega
      · have hl : ((univ : Finset M).filter (fun a => K.Adj (e (.inr n)) (e (.inl a)))) = {y} := by
          ext a
          simp only [mem_filter,mem_univ,true_and,mem_singleton,K.adj_comm (e (.inr n)),hCross,hn,hs,and_false,not_false_eq_true,and_true,false_or]
        rw [hl,card_singleton,card_erase_of_mem ((B.mem_neighborFinset n.val z).mpr hn.symm),
          SimpleGraph.card_neighborFinset_eq_degree]
        have hp : 0 < B.degree n.val :=
          card_pos.mpr ⟨z,(B.mem_neighborFinset n.val z).mpr hn.symm⟩
        omega
    · have hl : ((univ : Finset M).filter (fun a => K.Adj (e (.inr n)) (e (.inl a)))) = ∅ := by
        ext a
        simp [K.adj_comm (e (.inr n)),hCross,hn]
      rw [hl,card_empty,zero_add,erase_eq_of_notMem (fun h => hn ((B.mem_neighborFinset n.val z).mp h).symm),
        SimpleGraph.card_neighborFinset_eq_degree]


/-- The high components of a finite graph are cliques. -/
def HighComponents {M : Type} [Fintype M] (A : SimpleGraph M) [DecidableRel A.Adj] : Prop :=
  ∀ a b c, A.degree a = 5 → A.degree b = 5 → A.degree c = 5 →
    a ≠ c → A.Adj a b → A.Adj b c → A.Adj a c


lemma OreComposition.factors_conditions {M N W : Type} [Fintype M] [Fintype N] [Fintype W]
    [DecidableEq M] [DecidableEq N] [DecidableEq W]
    {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph W}
    [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel K.Adj]
    {x y : M} {z : N} {S : Set N} {e : M ⊕ {n : N // n ≠ z} ≃ W}
    (h : OreComposition A B K x y z S e)
    (hAx : 4 ≤ A.degree x) (hAy : 4 ≤ A.degree y) (hBz : 4 ≤ B.degree z)
    (hMax : ∀ w, K.degree w ≤ 5) (hHigh : HighComponents K) :
    (∀ m, A.degree m ≤ 5) ∧ (∀ n, B.degree n ≤ 5) ∧ HighComponents A ∧ HighComponents B := by
  have ⟨hx,hy,hz,_,_,_,_⟩ := h.two_two_split hAx hAy hBz (hMax _) (hMax _)
  have ⟨hLA,hRB⟩ := h.other_degrees
  have notEndpoints {a : M} (ha : A.degree a = 5) : a ≠ x ∧ a ≠ y :=
    ⟨fun e => by rw [e,hx] at ha; contradiction,fun e => by rw [e,hy] at ha; contradiction⟩
  have notSplit {a : N} (ha : B.degree a = 5) : a ≠ z := fun e => by rw [e,hz] at ha; contradiction
  have eA {a b : M} (ha : A.degree a = 5) :
      K.Adj (e (.inl a)) (e (.inl b)) ↔ A.Adj a b := by
    have hLeft := h.2.2.2.1 a b
    rw [hLeft]
    exact and_iff_left_of_imp fun _ he => (Sym2.eq_iff.mp he).elim
      (fun h => (notEndpoints ha).1 h.1) (fun h => (notEndpoints ha).2 h.1)
  have degA {a : M} (ha : A.degree a = 5) : K.degree (e (.inl a)) = 5 :=
    (hLA a (notEndpoints ha).1 (notEndpoints ha).2).trans ha
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    by_cases e1 : a = x
    · rw [e1,hx]; decide
    by_cases e2 : a = y
    · rw [e2,hy]; decide
    exact (hLA a e1 e2) ▸ hMax _
  · intro a
    by_cases he : a = z
    · rw [he,hz]; decide
    exact (hRB ⟨a,he⟩) ▸ hMax _
  · intro a b c ha hb hc hne hab hbc
    have hne' : e (.inl a) ≠ e (.inl c) := fun h => hne (Sum.inl.inj (e.injective h))
    exact (eA ha).mp (hHigh _ _ _ (degA ha) (degA hb) (degA hc) hne' ((eA ha).mpr hab) ((eA hb).mpr hbc))
  · intro a b c ha hb hc hne hab hbc
    let a' := e (.inr ⟨a,notSplit ha⟩)
    let b' := e (.inr ⟨b,notSplit hb⟩)
    let c' := e (.inr ⟨c,notSplit hc⟩)
    have hn : a' ≠ c' := fun he => hne (congrArg Subtype.val (Sum.inr.inj (e.injective he)))
    have hR := h.2.2.2.2.1
    exact (hR _ _).mp (hHigh a' b' c' ((hRB _).trans ha) ((hRB _).trans hb) ((hRB _).trans hc) hn
      ((hR _ _).mpr hab) ((hR _ _).mpr hbc))



lemma FiveOre.min_degree {M : Type} [Fintype M] {A : SimpleGraph M} [DecidableRel A.Adj]
    (h : FiveOre A) (v : M) : 4 ≤ A.degree v := by
  let P (U : Type) (J : SimpleGraph U) := ∀ [Fintype U] [DecidableRel J.Adj], ∀ w, 4 ≤ J.degree w
  apply h P _ _ v
  · intro W J hIso _ _ w
    obtain ⟨e⟩ := hIso
    have h := e.degree_eq w
    have h4 : ∀ w : Fin 5, 4 ≤ (⊤ : SimpleGraph (Fin 5)).degree w := by decide
    exact h ▸ h4 (e w)
  · intro M N W A B K x y z S e hA hB hComp _ _ w
    classical
    let : Fintype M := Fintype.ofInjective (fun m => e (.inl m))
      (fun _ _ h => Sum.inl.inj (e.injective h))
    let : Fintype {n : N // n ≠ z} := Fintype.ofInjective (fun n => e (.inr n))
      (fun _ _ h => Sum.inr.inj (e.injective h))
    let : Fintype N := Fintype.ofEquiv _ (Equiv.optionSubtypeNe z)
    obtain ⟨_,hx,hy⟩ := hComp.degree_ends
    obtain ⟨hLeft,hRight⟩ := hComp.other_degrees
    let L := (B.neighborFinset z).filter (fun n => n ∈ S)
    let R := (B.neighborFinset z).filter (fun n => n ∉ S)
    change K.degree (e (.inl x)) = A.degree x - 1 + L.card at hx
    change K.degree (e (.inl y)) = A.degree y - 1 + R.card at hy
    have hL : 0 < L.card := by
      obtain ⟨n,hn,ha⟩ := hComp.2.1
      exact card_pos.mpr ⟨n,mem_filter.mpr ⟨(B.mem_neighborFinset z n).mpr ha,hn⟩⟩
    have hR : 0 < R.card := by
      obtain ⟨n,hn,ha⟩ := hComp.2.2.1
      exact card_pos.mpr ⟨n,mem_filter.mpr ⟨(B.mem_neighborFinset z n).mpr ha,hn⟩⟩
    obtain ⟨a,rfl⟩ := e.surjective w
    cases a with
    | inl a =>
      by_cases e1 : a = x
      · subst a
        have hh := hA x
        omega
      by_cases e2 : a = y
      · subst a
        have hh := hA y
        omega
      rw [hLeft a e1 e2]
      exact hA a
    | inr a =>
      rw [hRight a]
      exact hB a.val



lemma OreComposition.no_mixed_highs {M N W : Type} [Fintype M] [Fintype N] [Fintype W]
    [DecidableEq M] [DecidableEq N] [DecidableEq W]
    {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph W}
    [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel K.Adj]
    {x y : M} {z : N} {S : Set N} {e : M ⊕ {n : N // n ≠ z} ≃ W}
    (h : OreComposition A B K x y z S e)
    (hAx : 4 ≤ A.degree x) (hAy : 4 ≤ A.degree y) (hBz : 4 ≤ B.degree z)
    (hMax : ∀ w, K.degree w ≤ 5) (hHigh : HighComponents K)
    {a m : M} (ha : a = x ∨ a = y) (hm : A.degree m = 5)
    {n : {n : N // n ≠ z}} (hn : B.degree n.val = 5) :
    ¬ (K.Adj (e (.inl a)) (e (.inl m)) ∧ K.Adj (e (.inl a)) (e (.inr n))) := by
  have ⟨hx,hy,_,_,_,hxK,hyK⟩ := h.two_two_split hAx hAy hBz (hMax _) (hMax _)
  have e₁ : m ≠ x := fun e => by rw [e,hx] at hm; contradiction
  have e₂ : m ≠ y := fun e => by rw [e,hy] at hm; contradiction
  have haK : K.degree (e (.inl a)) = 5 := ha.elim (fun e => e.symm ▸ hxK) (fun e => e.symm ▸ hyK)
  have hmK := (h.other_degrees.1 m e₁ e₂).trans hm
  have hnK := (h.other_degrees.2 n).trans hn
  have hne : e (.inl m) ≠ e (.inr n) := fun h => by cases e.injective h
  rintro ⟨ham,han⟩
  have hadj := hHigh _ _ _ hmK haK hnK hne ham.symm han
  exact ((h.2.2.2.2.2 m n).mp hadj).2.elim (fun hm => e₁ hm.1) (fun hm => e₂ hm.1)



end BKOre

namespace BKOre

open Finset

inductive OreForm
  | complete | o5 | doubleSame | doubleDifferent | exceptional
  | cycleAll | cycleOne | triangle
  deriving DecidableEq, Repr

namespace OreForm

def size : OreForm → Nat
  | .complete => 5
  | .o5 => 9
  | .doubleSame | .doubleDifferent | .exceptional => 13
  | .cycleAll | .cycleOne | .triangle => 17

def highCount : OreForm → Nat
  | .complete => 0
  | .o5 => 2
  | .doubleSame | .doubleDifferent | .exceptional => 4
  | .cycleAll | .cycleOne | .triangle => 6

private def cliqueEdges (vs : List Nat) : List (Nat × Nat) :=
  vs.flatMap fun v => vs.filterMap fun w => if v < w then some (v,w) else none

private def splitEdges (k : Nat) (between : List (Nat × Nat)) (rest : List (List Nat)) :
    List (Nat × Nat) :=
  between ++ (List.range k).flatMap (fun i =>
    let t := (List.range 3).map fun j => 2*k + 3*i + j
    cliqueEdges t ++ t.flatMap (fun v => [(2*i,v),(2*i+1,v)])) ++
  cliqueEdges ((List.range rest.length).map fun r => 5*k+r) ++
  rest.zipIdx.flatMap fun (hs,r) => hs.map fun h => (h,5*k+r)

def edges : OreForm → List (Nat × Nat)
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

def adjacent (s : OreForm) (a b : Nat) : Bool :=
  (s.adjRows[a]?.getD 0).testBit b

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma adjacent_iff (s : OreForm) (a b : Fin s.size) :
    s.adjacent a b = true ↔ (a.val,b.val) ∈ s.edges ∨ (b.val,a.val) ∈ s.edges := by
  revert a b
  cases s <;> decide +kernel

def graph (s : OreForm) : SimpleGraph (Fin s.size) where
  Adj a b := s.adjacent a b = true
  symm := ⟨by
    intro a b
    rw [adjacent_iff, adjacent_iff, or_comm]
    exact id⟩
  loopless := ⟨by revert s; intro s; cases s <;> decide +kernel⟩

instance (s : OreForm) : DecidableRel s.graph.Adj :=
  fun a b => inferInstanceAs (Decidable (s.adjacent a b = true))



set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma degree_graph (s : OreForm) (a : Fin s.size) :
    s.graph.degree a = if a.val < s.highCount then 5 else 4 := by
  revert a
  cases s <;> decide +kernel

lemma complete_adj (a b : Fin (size .complete)) :
    (graph .complete).Adj a b ↔ a ≠ b := by
  revert a b
  decide

end OreForm

namespace OreForm

private def cluster (vertices : List Nat) (edge : Nat → Nat → Bool) : Bool :=
  vertices.all fun a => vertices.all fun b => vertices.all fun c =>
    !(a != c && edge a b && edge b c) || edge a c

private lemma cluster_of_embedding {W : Type} [Fintype W] {K : SimpleGraph W}
    [DecidableRel K.Adj] {vs : List Nat} {edge : Nat → Nat → Bool} {f : Nat → W}
    (h : HighComponents K) (hd : ∀ a ∈ vs, K.degree (f a) = 5)
    (hi : ∀ a ∈ vs, ∀ b ∈ vs, f a = f b → a = b)
    (he : ∀ a ∈ vs, ∀ b ∈ vs, edge a b = true ↔ K.Adj (f a) (f b)) :
    cluster vs edge = true := by
  simp only [cluster, List.all_eq_true]
  intro a ha b hb c hc
  rw [Bool.or_eq_true]
  by_cases e : a = c
  · left
    simp [e]
  by_cases e₁ : edge a b = true
  · by_cases e₂ : edge b c = true
    · right
      exact (he a ha c hc).mpr
        (h _ _ _ (hd a ha) (hd b hb) (hd c hc) (fun hf => e (hi a ha c hc hf))
          ((he a ha b hb).mp e₁) ((he b hb c hc).mp e₂))
    · left
      simp [Bool.eq_false_iff.mpr e₂]
  · left
    simp [Bool.eq_false_iff.mpr e₁]

private def leftEdge (s : OreForm) (x y a b : Nat) : Bool :=
  s.adjacent a b && !((a == x && b == y) || (a == y && b == x))

private def inPart (p q v : Nat) : Bool := v == p || v == q

private def rightEdge (s : OreForm) (z p q a b : Nat) : Bool :=
  if a < s.size then
    if b < s.size then s.adjacent a b
    else s.adjacent z a && (if b == s.size then inPart p q a else !inPart p q a)
  else if b < s.size then
    s.adjacent z b && (if a == s.size then inPart p q b else !inPart p q b)
  else false

/-- Necessary conditions on the edge side of a composition. -/
private def leftOK (s : OreForm) (x y : Nat) : Bool :=
  decide (x < s.size ∧ y < s.size ∧ s.highCount ≤ x ∧ s.highCount ≤ y) &&
  s.adjacent x y && cluster (x :: y :: List.range s.highCount) (leftEdge s x y)

/-- Necessary conditions on the split side of a composition. -/
private def rightOK (s : OreForm) (z p q : Nat) : Bool :=
  decide (z < s.size ∧ p < s.size ∧ q < s.size ∧ s.highCount ≤ z ∧ p ≠ q) &&
  s.adjacent z p && s.adjacent z q &&
  cluster (s.size :: (s.size+1) :: List.range s.highCount) (rightEdge s z p q)

private def leftHit (s : OreForm) (a : Nat) : Bool :=
  (List.range s.highCount).any (s.adjacent a)

private def rightHit (s : OreForm) (z p q : Nat) (part : Bool) : Bool :=
  (List.range s.highCount).any fun a => s.adjacent z a && (inPart p q a == part)

private def noMixed (a b : OreForm) (x y z p q : Nat) : Bool :=
  !(leftHit a x && rightHit b z p q true) && !(leftHit a y && rightHit b z p q false)

private def leftCases (s : OreForm) : List (Nat × Nat) :=
  if s == .complete then [(0,1)] else
  (List.range s.size).flatMap fun x =>
    (List.range s.size).filterMap fun y => if leftOK s x y then some (x,y) else none

private def rightCases (s : OreForm) : List (Nat × Nat × Nat) :=
  if s == .complete then [(0,1,2)] else
  (List.range s.size).flatMap fun z => (List.range s.size).flatMap fun p =>
    (List.range s.size).filterMap fun q => if rightOK s z p q then some (z,p,q) else none

private def leftCaseData : OreForm → List (Nat × Nat)
  | .complete => [(0, 1)]
  | .o5 => [(5, 7), (5, 8), (6, 7), (6, 8), (7, 5), (7, 6), (8, 5), (8, 6)]
  | .doubleSame => []
  | .doubleDifferent => []
  | .exceptional => []
  | .cycleAll => []
  | .cycleOne => []
  | .triangle => []

private def rightCaseData : OreForm → List (Nat × Nat × Nat)
  | .complete => [(0, 1, 2)]
  | .o5 => [(2, 0, 3), (2, 0, 4), (2, 1, 3), (2, 1, 4), (2, 3, 0), (2, 3, 1), (2, 4, 0), (2, 4, 1), (3, 0, 2), (3, 0, 4), (3, 1, 2), (3, 1, 4), (3, 2, 0), (3, 2, 1), (3, 4, 0), (3, 4, 1), (4, 0, 2), (4, 0, 3), (4, 1, 2), (4, 1, 3), (4, 2, 0), (4, 2, 1), (4, 3, 0), (4, 3, 1), (5, 0, 6), (5, 0, 7), (5, 0, 8), (5, 6, 0), (5, 6, 7), (5, 6, 8), (5, 7, 0), (5, 7, 6), (5, 7, 8), (5, 8, 0), (5, 8, 6), (5, 8, 7), (6, 0, 5), (6, 0, 7), (6, 0, 8), (6, 5, 0), (6, 5, 7), (6, 5, 8), (6, 7, 0), (6, 7, 5), (6, 7, 8), (6, 8, 0), (6, 8, 5), (6, 8, 7), (7, 1, 5), (7, 1, 6), (7, 1, 8), (7, 5, 1), (7, 5, 6), (7, 5, 8), (7, 6, 1), (7, 6, 5), (7, 6, 8), (7, 8, 1), (7, 8, 5), (7, 8, 6), (8, 1, 5), (8, 1, 6), (8, 1, 7), (8, 5, 1), (8, 5, 6), (8, 5, 7), (8, 6, 1), (8, 6, 5), (8, 6, 7), (8, 7, 1), (8, 7, 5), (8, 7, 6)]
  | .doubleSame => [(10, 0, 2), (10, 2, 0), (10, 11, 12), (10, 12, 11), (11, 1, 10), (11, 1, 12), (11, 3, 10), (11, 3, 12), (11, 10, 1), (11, 10, 3), (11, 12, 1), (11, 12, 3), (12, 1, 10), (12, 1, 11), (12, 3, 10), (12, 3, 11), (12, 10, 1), (12, 10, 3), (12, 11, 1), (12, 11, 3)]
  | .doubleDifferent => [(12, 1, 10), (12, 1, 11), (12, 3, 10), (12, 3, 11), (12, 10, 1), (12, 10, 3), (12, 11, 1), (12, 11, 3)]
  | .exceptional => []
  | .cycleAll => []
  | .cycleOne => []
  | .triangle => []

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem leftCaseData_eq (s : OreForm) : leftCaseData s = leftCases s := by
  cases s <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem rightCaseData_eq (s : OreForm) : rightCaseData s = rightCases s := by
  cases s <;> decide +kernel

private def unskip (z w : Nat) : Nat := if w < z then w else w+1

private def patchEdge (a b : OreForm) (x y z p q u v : Nat) : Bool :=
  let liftRight := fun w => unskip z (w-a.size)
  let cross := fun i j => b.adjacent z j &&
    ((i == x && inPart p q j) || (i == y && !inPart p q j))
  if u < a.size then
    if v < a.size then leftEdge a x y u v else cross u (liftRight v)
  else if v < a.size then cross v (liftRight u)
  else b.adjacent (liftRight u) (liftRight v)


private structure Witness where
  target : OreForm
  perm : List Nat

/-- Vertex bijections for the surviving compositions. `checkedCases` checks coverage and every bijection. -/
private def witnesses : OreForm → OreForm → List ((Nat × Nat × Nat × Nat × Nat) × Witness)
  | .complete, .complete => [
    ((0,1,0,1,2),⟨.o5, [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩)
  ]
  | .complete, .o5 => [
    ((0,1,2,3,0),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 11, 12, 7, 8, 9, 10]⟩),
    ((0,1,2,3,1),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 11, 12, 9, 10, 7, 8]⟩),
    ((0,1,2,4,0),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 12, 11, 7, 8, 9, 10]⟩),
    ((0,1,2,4,1),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 12, 11, 9, 10, 7, 8]⟩),
    ((0,1,2,0,3),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 11, 12, 7, 8, 9, 10]⟩),
    ((0,1,2,0,4),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 12, 11, 7, 8, 9, 10]⟩),
    ((0,1,2,1,3),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 11, 12, 9, 10, 7, 8]⟩),
    ((0,1,2,1,4),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 12, 11, 9, 10, 7, 8]⟩),
    ((0,1,3,2,0),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 11, 12, 7, 8, 9, 10]⟩),
    ((0,1,3,2,1),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 11, 12, 9, 10, 7, 8]⟩),
    ((0,1,3,4,0),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 12, 11, 7, 8, 9, 10]⟩),
    ((0,1,3,4,1),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 12, 11, 9, 10, 7, 8]⟩),
    ((0,1,3,0,2),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 11, 12, 7, 8, 9, 10]⟩),
    ((0,1,3,0,4),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 12, 11, 7, 8, 9, 10]⟩),
    ((0,1,3,1,2),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 11, 12, 9, 10, 7, 8]⟩),
    ((0,1,3,1,4),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 12, 11, 9, 10, 7, 8]⟩),
    ((0,1,4,2,0),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 11, 12, 7, 8, 9, 10]⟩),
    ((0,1,4,2,1),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 11, 12, 9, 10, 7, 8]⟩),
    ((0,1,4,3,0),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 12, 11, 7, 8, 9, 10]⟩),
    ((0,1,4,3,1),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 12, 11, 9, 10, 7, 8]⟩),
    ((0,1,4,0,2),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 11, 12, 7, 8, 9, 10]⟩),
    ((0,1,4,0,3),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 12, 11, 7, 8, 9, 10]⟩),
    ((0,1,4,1,2),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 11, 12, 9, 10, 7, 8]⟩),
    ((0,1,4,1,3),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 12, 11, 9, 10, 7, 8]⟩),
    ((0,1,5,6,7),⟨.doubleDifferent, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,5,6,8),⟨.doubleDifferent, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 11, 10, 12]⟩),
    ((0,1,5,6,0),⟨.doubleSame, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 10, 11, 12]⟩),
    ((0,1,5,7,6),⟨.doubleDifferent, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,5,7,8),⟨.doubleSame, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 10, 11, 12]⟩),
    ((0,1,5,7,0),⟨.doubleDifferent, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 11, 10, 12]⟩),
    ((0,1,5,8,6),⟨.doubleDifferent, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 11, 10, 12]⟩),
    ((0,1,5,8,7),⟨.doubleSame, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 10, 11, 12]⟩),
    ((0,1,5,8,0),⟨.doubleDifferent, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,5,0,6),⟨.doubleSame, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 10, 11, 12]⟩),
    ((0,1,5,0,7),⟨.doubleDifferent, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 11, 10, 12]⟩),
    ((0,1,5,0,8),⟨.doubleDifferent, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,6,5,7),⟨.doubleDifferent, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,6,5,8),⟨.doubleDifferent, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 11, 10, 12]⟩),
    ((0,1,6,5,0),⟨.doubleSame, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 10, 11, 12]⟩),
    ((0,1,6,7,5),⟨.doubleDifferent, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,6,7,8),⟨.doubleSame, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 10, 11, 12]⟩),
    ((0,1,6,7,0),⟨.doubleDifferent, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 11, 10, 12]⟩),
    ((0,1,6,8,5),⟨.doubleDifferent, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 11, 10, 12]⟩),
    ((0,1,6,8,7),⟨.doubleSame, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 10, 11, 12]⟩),
    ((0,1,6,8,0),⟨.doubleDifferent, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,6,0,5),⟨.doubleSame, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 10, 11, 12]⟩),
    ((0,1,6,0,7),⟨.doubleDifferent, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 11, 10, 12]⟩),
    ((0,1,6,0,8),⟨.doubleDifferent, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,7,5,6),⟨.doubleSame, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,7,5,8),⟨.doubleDifferent, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 12, 10, 11]⟩),
    ((0,1,7,5,1),⟨.doubleDifferent, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 10, 12, 11]⟩),
    ((0,1,7,6,5),⟨.doubleSame, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,7,6,8),⟨.doubleDifferent, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 10, 12, 11]⟩),
    ((0,1,7,6,1),⟨.doubleDifferent, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 12, 10, 11]⟩),
    ((0,1,7,8,5),⟨.doubleDifferent, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 12, 10, 11]⟩),
    ((0,1,7,8,6),⟨.doubleDifferent, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 10, 12, 11]⟩),
    ((0,1,7,8,1),⟨.doubleSame, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,7,1,5),⟨.doubleDifferent, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 10, 12, 11]⟩),
    ((0,1,7,1,6),⟨.doubleDifferent, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 12, 10, 11]⟩),
    ((0,1,7,1,8),⟨.doubleSame, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,8,5,6),⟨.doubleSame, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,8,5,7),⟨.doubleDifferent, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 12, 10, 11]⟩),
    ((0,1,8,5,1),⟨.doubleDifferent, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 10, 12, 11]⟩),
    ((0,1,8,6,5),⟨.doubleSame, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,8,6,7),⟨.doubleDifferent, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 10, 12, 11]⟩),
    ((0,1,8,6,1),⟨.doubleDifferent, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 12, 10, 11]⟩),
    ((0,1,8,7,5),⟨.doubleDifferent, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 12, 10, 11]⟩),
    ((0,1,8,7,6),⟨.doubleDifferent, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 10, 12, 11]⟩),
    ((0,1,8,7,1),⟨.doubleSame, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,8,1,5),⟨.doubleDifferent, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 10, 12, 11]⟩),
    ((0,1,8,1,6),⟨.doubleDifferent, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 12, 10, 11]⟩),
    ((0,1,8,1,7),⟨.doubleSame, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 11, 12, 10]⟩)
  ]
  | .complete, .doubleSame => [
    ((0,1,10,11,12),⟨.triangle, [1, 0, 6, 7, 8, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16]⟩),
    ((0,1,10,12,11),⟨.triangle, [1, 0, 6, 7, 8, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16]⟩),
    ((0,1,10,0,2),⟨.triangle, [0, 1, 6, 7, 8, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16]⟩),
    ((0,1,10,2,0),⟨.triangle, [0, 1, 6, 7, 8, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16]⟩),
    ((0,1,11,10,1),⟨.cycleOne, [1, 0, 6, 7, 8, 4, 5, 3, 2, 12, 13, 14, 9, 10, 11, 16, 15]⟩),
    ((0,1,11,10,3),⟨.cycleOne, [1, 0, 6, 7, 8, 3, 2, 4, 5, 9, 10, 11, 12, 13, 14, 16, 15]⟩),
    ((0,1,11,12,1),⟨.cycleOne, [0, 1, 6, 7, 8, 3, 2, 4, 5, 9, 10, 11, 12, 13, 14, 16, 15]⟩),
    ((0,1,11,12,3),⟨.cycleOne, [0, 1, 6, 7, 8, 4, 5, 3, 2, 12, 13, 14, 9, 10, 11, 16, 15]⟩),
    ((0,1,11,1,10),⟨.cycleOne, [1, 0, 6, 7, 8, 4, 5, 3, 2, 12, 13, 14, 9, 10, 11, 16, 15]⟩),
    ((0,1,11,1,12),⟨.cycleOne, [0, 1, 6, 7, 8, 3, 2, 4, 5, 9, 10, 11, 12, 13, 14, 16, 15]⟩),
    ((0,1,11,3,10),⟨.cycleOne, [1, 0, 6, 7, 8, 3, 2, 4, 5, 9, 10, 11, 12, 13, 14, 16, 15]⟩),
    ((0,1,11,3,12),⟨.cycleOne, [0, 1, 6, 7, 8, 4, 5, 3, 2, 12, 13, 14, 9, 10, 11, 16, 15]⟩),
    ((0,1,12,10,1),⟨.cycleOne, [1, 0, 6, 7, 8, 4, 5, 3, 2, 12, 13, 14, 9, 10, 11, 16, 15]⟩),
    ((0,1,12,10,3),⟨.cycleOne, [1, 0, 6, 7, 8, 3, 2, 4, 5, 9, 10, 11, 12, 13, 14, 16, 15]⟩),
    ((0,1,12,11,1),⟨.cycleOne, [0, 1, 6, 7, 8, 3, 2, 4, 5, 9, 10, 11, 12, 13, 14, 16, 15]⟩),
    ((0,1,12,11,3),⟨.cycleOne, [0, 1, 6, 7, 8, 4, 5, 3, 2, 12, 13, 14, 9, 10, 11, 16, 15]⟩),
    ((0,1,12,1,10),⟨.cycleOne, [1, 0, 6, 7, 8, 4, 5, 3, 2, 12, 13, 14, 9, 10, 11, 16, 15]⟩),
    ((0,1,12,1,11),⟨.cycleOne, [0, 1, 6, 7, 8, 3, 2, 4, 5, 9, 10, 11, 12, 13, 14, 16, 15]⟩),
    ((0,1,12,3,10),⟨.cycleOne, [1, 0, 6, 7, 8, 3, 2, 4, 5, 9, 10, 11, 12, 13, 14, 16, 15]⟩),
    ((0,1,12,3,11),⟨.cycleOne, [0, 1, 6, 7, 8, 4, 5, 3, 2, 12, 13, 14, 9, 10, 11, 16, 15]⟩)
  ]
  | .complete, .doubleDifferent => [
    ((0,1,12,10,1),⟨.cycleAll, [0, 1, 6, 7, 8, 3, 2, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16]⟩),
    ((0,1,12,10,3),⟨.cycleOne, [3, 2, 9, 10, 11, 1, 0, 5, 4, 6, 7, 8, 12, 13, 14, 16, 15]⟩),
    ((0,1,12,11,1),⟨.cycleOne, [2, 3, 9, 10, 11, 1, 0, 5, 4, 6, 7, 8, 12, 13, 14, 16, 15]⟩),
    ((0,1,12,11,3),⟨.cycleAll, [0, 1, 6, 7, 8, 4, 5, 3, 2, 12, 13, 14, 9, 10, 11, 16, 15]⟩),
    ((0,1,12,1,10),⟨.cycleAll, [0, 1, 6, 7, 8, 3, 2, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16]⟩),
    ((0,1,12,1,11),⟨.cycleOne, [2, 3, 9, 10, 11, 1, 0, 5, 4, 6, 7, 8, 12, 13, 14, 16, 15]⟩),
    ((0,1,12,3,10),⟨.cycleOne, [3, 2, 9, 10, 11, 1, 0, 5, 4, 6, 7, 8, 12, 13, 14, 16, 15]⟩),
    ((0,1,12,3,11),⟨.cycleAll, [0, 1, 6, 7, 8, 4, 5, 3, 2, 12, 13, 14, 9, 10, 11, 16, 15]⟩)
  ]
  | .o5, .complete => [
    ((5,7,0,1,2),⟨.exceptional, [0, 1, 4, 5, 6, 2, 11, 3, 12, 7, 8, 9, 10]⟩),
    ((5,8,0,1,2),⟨.exceptional, [0, 1, 4, 5, 6, 2, 11, 12, 3, 7, 8, 9, 10]⟩),
    ((6,7,0,1,2),⟨.exceptional, [0, 1, 4, 5, 6, 11, 2, 3, 12, 7, 8, 9, 10]⟩),
    ((6,8,0,1,2),⟨.exceptional, [0, 1, 4, 5, 6, 11, 2, 12, 3, 7, 8, 9, 10]⟩),
    ((7,5,0,1,2),⟨.exceptional, [0, 1, 4, 5, 6, 2, 11, 3, 12, 9, 10, 7, 8]⟩),
    ((8,5,0,1,2),⟨.exceptional, [0, 1, 4, 5, 6, 2, 11, 12, 3, 9, 10, 7, 8]⟩),
    ((7,6,0,1,2),⟨.exceptional, [0, 1, 4, 5, 6, 11, 2, 3, 12, 9, 10, 7, 8]⟩),
    ((8,6,0,1,2),⟨.exceptional, [0, 1, 4, 5, 6, 11, 2, 12, 3, 9, 10, 7, 8]⟩)
  ]
  | _, _ => []

private def witness (a b : OreForm) (x y z p q : Nat) : Option Witness :=
  ((witnesses a b).lookup (x,y,z,p,q))

private def Witness.image (w : Witness) (i : Nat) : Nat := w.perm[i]?.getD 0

private def Witness.valid (w : Witness) (a b : OreForm) (x y z p q : Nat) : Bool :=
  let indices := List.range (a.size + (b.size - 1))
  !(w.target == .complete) && (w.target.size == indices.length) &&
    indices.all (fun i => w.image i < w.target.size) &&
    indices.all (fun i => indices.all (fun j => (i == j) == (w.image i == w.image j))) &&
    indices.all (fun i => indices.all (fun j =>
      patchEdge a b x y z p q i j == w.target.adjacent (w.image i) (w.image j)))

private def checkCases (a b : OreForm) : Bool :=
  (leftCaseData a).all fun (x,y) => (rightCaseData b).all fun (z,p,q) =>
    !noMixed a b x y z p q || ((witness a b x y z p q).any (fun w => w.valid a b x y z p q))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkedCases (a b : OreForm) : checkCases a b = true := by
  cases a <;> cases b <;> decide +kernel


private lemma leftCases_mem {s : OreForm} {x y : Nat} (h : leftOK s x y = true)
    (hc : s = .complete → x = 0 ∧ y = 1) : (x,y) ∈ leftCases s := by
  by_cases hs : s = .complete
  · obtain ⟨rfl,rfl⟩ := hc hs
    subst s
    decide
  have ⟨hx,hy,_,_⟩ := (by simpa [leftOK] using h :
    ((x < s.size ∧ y < s.size ∧ s.highCount ≤ x ∧ s.highCount ≤ y) ∧
      s.adjacent x y = true) ∧ cluster (x :: y :: List.range s.highCount) (leftEdge s x y) = true).1.1
  simp only [leftCases, beq_iff_eq, if_neg hs, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  exact ⟨x,hx,y,hy,by simp [h]⟩

private lemma rightCases_mem {s : OreForm} {z p q : Nat} (h : rightOK s z p q = true)
    (hc : s = .complete → z = 0 ∧ p = 1 ∧ q = 2) : (z,p,q) ∈ rightCases s := by
  by_cases hs : s = .complete
  · obtain ⟨rfl,rfl,rfl⟩ := hc hs
    subst s
    decide
  have ⟨hz,hp,hq,_,_⟩ : z < s.size ∧ p < s.size ∧ q < s.size ∧ s.highCount ≤ z ∧ p ≠ q :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1
  simp only [rightCases, beq_iff_eq, if_neg hs, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  exact ⟨z,hz,p,hp,q,hq,by simp [h]⟩

private lemma getWitness {a b : OreForm} {x y z p q : Nat}
    (hl : (x,y) ∈ leftCases a) (hr : (z,p,q) ∈ rightCases b)
    (hm : noMixed a b x y z p q = true) :
    ∃ w : Witness, w.valid a b x y z p q = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (checkedCases a b) _
    (leftCaseData_eq a ▸ hl)) _ (rightCaseData_eq b ▸ hr)
  simp only [hm, Bool.not_true, Bool.false_or] at h
  cases hw : witness a b x y z p q with
  | none => simp [hw] at h
  | some w => exact ⟨w, by simpa [hw] using h⟩

private lemma swap_three {V : Type} [DecidableEq V] {a b c x y z : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ f : Equiv.Perm V, f a = x ∧ f b = y ∧ f c = z := by
  let f := Equiv.swap a x
  have fa : f a = x := Equiv.swap_apply_left _ _
  let g := Equiv.swap (f b) y
  have gx : g x = x := Equiv.swap_apply_of_ne_of_ne
    (fun h => hab (f.injective (fa.trans h))) hxy
  have gb : g (f b) = y := Equiv.swap_apply_left _ _
  let e := f.trans g
  have ea : e a = x := by change g (f a) = x; rw [fa,gx]
  have eb : e b = y := gb
  let k := Equiv.swap (e c) z
  refine ⟨e.trans k, ?_, ?_, Equiv.swap_apply_left _ _⟩
  · change k (e a) = x
    rw [ea, Equiv.swap_apply_of_ne_of_ne (fun h => hac (e.injective (ea.trans h))) hxz]
  · change k (e b) = y
    rw [eb, Equiv.swap_apply_of_ne_of_ne (fun h => hbc (e.injective (eb.trans h))) hyz]

private lemma swap_two {V : Type} [DecidableEq V] {a b x y : V} (hab : a ≠ b) (hxy : x ≠ y) :
    ∃ f : Equiv.Perm V, f a = x ∧ f b = y := by
  let f := Equiv.swap a x
  have fa : f a = x := Equiv.swap_apply_left _ _
  let g := Equiv.swap (f b) y
  refine ⟨f.trans g, ?_, Equiv.swap_apply_left _ _⟩
  change g (f a) = x
  rw [fa, Equiv.swap_apply_of_ne_of_ne (fun h => hab (f.injective (fa.trans h))) hxy]

private def completePerm (f : Equiv.Perm (Fin (size .complete))) :
    graph .complete ≃g graph .complete :=
  { toEquiv := f
    map_rel_iff' := by
      intro a b
      change (graph .complete).Adj (f a) (f b) ↔ (graph .complete).Adj a b
      rw [complete_adj,complete_adj]
      exact not_congr f.injective.eq_iff }

private theorem normalizeLeft {V : Type} {J : SimpleGraph V} {s : OreForm}
    (f : J ≃g s.graph) {x y : V} (hxy : x ≠ y) :
    ∃ g : J ≃g s.graph, s = .complete → (g x).val = 0 ∧ (g y).val = 1 := by
  by_cases hs : s = .complete
  · subst s
    obtain ⟨e,hx,hy⟩ := swap_two (x := (0 : Fin 5)) (y := 1)
      (fun h => hxy (f.injective h)) (by decide)
    exact ⟨f.trans (completePerm e), fun _ => ⟨congrArg Fin.val hx,congrArg Fin.val hy⟩⟩
  · exact ⟨f, fun h => (hs h).elim⟩

private theorem normalizeRight {V : Type} {J : SimpleGraph V} {s : OreForm}
    (f : J ≃g s.graph) {z p q : V} (hzp : z ≠ p) (hzq : z ≠ q) (hpq : p ≠ q) :
    ∃ g : J ≃g s.graph, s = .complete → (g z).val = 0 ∧ (g p).val = 1 ∧ (g q).val = 2 := by
  by_cases hs : s = .complete
  · subst s
    obtain ⟨e,hz,hp,hq⟩ := swap_three (x := (0 : Fin 5)) (y := 1) (z := 2)
      (fun h => hzp (f.injective h)) (fun h => hzq (f.injective h)) (fun h => hpq (f.injective h))
      (by decide) (by decide) (by decide)
    exact ⟨f.trans (completePerm e), fun _ =>
      ⟨congrArg Fin.val hz,congrArg Fin.val hp,congrArg Fin.val hq⟩⟩
  · exact ⟨f, fun h => (hs h).elim⟩


private lemma size_pos (s : OreForm) : 0 < s.size := by cases s <;> decide +kernel

private lemma highCount_lt (s : OreForm) : s.highCount < s.size := by cases s <;> decide +kernel

private def rightIndex (a : OreForm) (z v : Nat) : Nat :=
  a.size + (if v < z then v else v-1)

private def patchIndex (a b : OreForm) (z : Fin b.size) :
    (Fin a.size ⊕ {n : Fin b.size // n ≠ z}) ≃ Fin (a.size + (b.size-1)) where
  toFun
    | .inl a' => ⟨a'.val,by have := a'.isLt; omega⟩
    | .inr n => ⟨rightIndex a z.val n.val.val, by
        have hn := n.val.isLt
        have hz := z.isLt
        have hne : n.val.val ≠ z.val := fun h => n.property (Fin.ext h)
        unfold rightIndex
        split <;> omega⟩
  invFun i :=
    if h : i.val < a.size then .inl ⟨i.val,h⟩
    else .inr ⟨⟨if i.val-a.size < z.val then i.val-a.size else i.val-a.size+1, by
      have hi := i.isLt
      split <;> omega⟩, fun he => by
        have he' := congrArg Fin.val he
        dsimp at he'
        split at he' <;> omega⟩
  left_inv := by
    intro i
    cases i with
    | inl v => simp [v.isLt]
    | inr n =>
      have hne : n.val.val ≠ z.val := fun h => n.property (Fin.ext h)
      have h : ¬ rightIndex a z.val n.val.val < a.size := by
        unfold rightIndex
        omega
      dsimp only
      rw [dif_neg h]
      congr 1
      apply Subtype.ext
      apply Fin.ext
      dsimp
      unfold rightIndex
      split <;> split <;> omega
  right_inv := by
    intro i
    apply Fin.ext
    dsimp only
    by_cases h : i.val < a.size
    · rw [dif_pos h]
    · rw [dif_neg h]
      dsimp [rightIndex]
      split <;> first | omega | (split <;> omega)

private lemma patchIndex_left (a b : OreForm) (z : Fin b.size) (m : Fin a.size) :
    (patchIndex a b z (.inl m)).val = m.val := rfl

private lemma patchIndex_right (a b : OreForm) (z : Fin b.size)
    (n : {n : Fin b.size // n ≠ z}) :
    (patchIndex a b z (.inr n)).val = rightIndex a z.val n.val.val := rfl



private lemma lift_right (a : OreForm) {z n : Nat} (hne : n ≠ z) :
    unskip z (rightIndex a z n-a.size) = n := by
  unfold unskip rightIndex
  split <;> split <;> omega

private lemma leftEdge_iff (a : OreForm) (x y u v : Fin a.size) :
    leftEdge a x.val y.val u.val v.val = true ↔
      a.graph.Adj u v ∧ s(u,v) ≠ s(x,y) := by
  simp [leftEdge, graph, Sym2.eq_iff, Fin.ext_iff]
  tauto

private lemma patchEdge_iff {W : Type} {K : SimpleGraph W}
    {a b : OreForm} {x y : Fin a.size} {z p q : Fin b.size}
    {e : Fin a.size ⊕ {n : Fin b.size // n ≠ z} ≃ W}
    (h : OreComposition a.graph b.graph K x y z ({p,q} : Set (Fin b.size)) e)
    (u v : Fin a.size ⊕ {n : Fin b.size // n ≠ z}) :
    patchEdge a b x.val y.val z.val p.val q.val
      (patchIndex a b z u).val (patchIndex a b z v).val = true ↔ K.Adj (e u) (e v) := by
  have hr (n : {n : Fin b.size // n ≠ z}) : ¬ rightIndex a z.val n.val.val < a.size := by
    unfold rightIndex
    omega
  have hLift (n : {n : Fin b.size // n ≠ z}) :
      unskip z.val (rightIndex a z.val n.val.val-a.size) = n.val.val :=
    lift_right a (fun (h : n.val.val = z.val) => n.property (Fin.ext h))
  have hex (m : Fin a.size) (n : {n : Fin b.size // n ≠ z}) :
      (b.adjacent z.val n.val.val &&
      ((m.val == x.val && inPart p.val q.val n.val.val) ||
      (m.val == y.val && !inPart p.val q.val n.val.val))) = true ↔
      K.Adj (e (.inl m)) (e (.inr n)) := by
    rw [h.2.2.2.2.2]
    simp [inPart, graph, Fin.ext_iff, or_assoc]
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      simp only [patchEdge, patchIndex_left, u.isLt, v.isLt, if_true]
      exact (leftEdge_iff a x y u v).trans (h.2.2.2.1 u v).symm
    | inr v =>
      simpa only [patchEdge, patchIndex_left, patchIndex_right, u.isLt, hr v, if_true, if_false,
        hLift] using hex u v
  | inr u =>
    cases v with
    | inl v =>
      rw [K.adj_comm]
      simpa only [patchEdge, patchIndex_left, patchIndex_right, v.isLt, hr u, if_true, if_false,
        hLift] using hex v u
    | inr v =>
      simpa only [patchEdge, patchIndex_right, hr u, hr v, if_false, hLift, graph] using
        (h.2.2.2.2.1 u v).symm

private noncomputable def Witness.iso {W : Type} {K : SimpleGraph W}
    {a b : OreForm} {x y : Fin a.size} {z p q : Fin b.size}
    {e : Fin a.size ⊕ {n : Fin b.size // n ≠ z} ≃ W}
    (h : OreComposition a.graph b.graph K x y z ({p,q} : Set (Fin b.size)) e)
    {w : Witness} (hw : w.valid a b x.val y.val z.val p.val q.val = true) :
    K ≃g w.target.graph := by
  classical
  simp only [Witness.valid, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.length_range] at hw
  obtain ⟨⟨⟨⟨_, hsize⟩, hbounds⟩, hinj⟩, hadj⟩ := hw
  let f (v : Fin (a.size+(b.size-1))) : Fin w.target.size :=
    ⟨w.image v.val, of_decide_eq_true (List.all_eq_true.mp hbounds _ (List.mem_range.mpr v.isLt))⟩
  have hf : Function.Injective f := by
    intro i j h
    have he := List.all_eq_true.mp (List.all_eq_true.mp hinj _ (List.mem_range.mpr i.isLt))
      _ (List.mem_range.mpr j.isLt)
    have hiv : w.image i.val = w.image j.val := congrArg Fin.val h
    exact Fin.ext (by simpa [hiv] using he)
  let equiv := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨hf, by simpa using hsize.symm⟩)
  let index := e.symm.trans (patchIndex a b z)
  refine {toEquiv := index.trans equiv, map_rel_iff' := ?_}
  intro u v
  let i := index u
  let j := index v
  have ha := List.all_eq_true.mp (List.all_eq_true.mp hadj _ (List.mem_range.mpr i.isLt))
    _ (List.mem_range.mpr j.isLt)
  have he : patchEdge a b x.val y.val z.val p.val q.val i.val j.val =
      w.target.adjacent (w.image i.val) (w.image j.val) := by simpa using ha
  change w.target.adjacent (w.image i.val) (w.image j.val) = true ↔ K.Adj u v
  rw [← he]
  simpa [i,j,index] using patchEdge_iff h (e.symm u) (e.symm v)




private lemma low_of_degree {s : OreForm} {v : Fin s.size} (h : s.graph.degree v = 4) :
    s.highCount ≤ v.val := by
  rw [degree_graph] at h
  split at h <;> omega

private theorem compositionCertified {W : Type} [Fintype W] [DecidableEq W]
    {K : SimpleGraph W} [DecidableRel K.Adj]
    {a b : OreForm} {x y : Fin a.size} {z p q : Fin b.size}
    {e : Fin a.size ⊕ {n : Fin b.size // n ≠ z} ≃ W}
    (h : OreComposition a.graph b.graph K x y z ({p,q} : Set (Fin b.size)) e)
    (hp : b.graph.Adj z p) (hq : b.graph.Adj z q) (hpq : p ≠ q)
    (hMax : ∀ w, K.degree w ≤ 5) (hHigh : HighComponents K)
    (hnl : a = .complete → x.val = 0 ∧ y.val = 1)
    (hnr : b = .complete → z.val = 0 ∧ p.val = 1 ∧ q.val = 2) :
    ∃ s : OreForm, s ≠ .complete ∧ Nonempty (K ≃g s.graph) := by
  have minDegree (s : OreForm) (i : Fin s.size) : 4 ≤ s.graph.degree i := by
    rw [degree_graph]; split <;> decide
  obtain ⟨hdx,hdy,hdz,_,_,hxK,hyK⟩ := h.two_two_split (minDegree a x) (minDegree a y)
    (minDegree b z) (hMax _) (hMax _)
  have hlx := low_of_degree hdx
  have hly := low_of_degree hdy
  have hlz := low_of_degree hdz
  let left (i : Nat) : Fin a.size := ⟨i % a.size, Nat.mod_lt _ (size_pos _)⟩
  have left_val {i : Nat} (hi : i < a.size) : (left i).val = i := Nat.mod_eq_of_lt hi
  let lv := x.val :: y.val :: List.range a.highCount
  have lv_lt {i : Nat} (hi : i ∈ lv) : i < a.size := by
    simp only [lv,List.mem_cons,List.mem_range] at hi
    rcases hi with rfl | rfl | hi
    · exact x.isLt
    · exact y.isLt
    · exact hi.trans (highCount_lt a)
  have left_k {i : Nat} (hi : i ∈ lv) : K.degree (e (.inl (left i))) = 5 := by
    have hi' := left_val (lv_lt hi)
    simp only [lv,List.mem_cons,List.mem_range] at hi
    rcases hi with rfl | rfl | hi
    · rwa [Fin.ext hi']
    · rwa [Fin.ext hi']
    · rw [h.other_degrees.1 _ (fun eq => by rw [eq] at hi'; omega)
        (fun eq => by rw [eq] at hi'; omega), degree_graph, if_pos (by omega)]
  have hLeft : leftOK a x.val y.val = true := by
    simp only [leftOK, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨x.isLt,y.isLt,hlx,hly⟩, h.1⟩, ?_⟩
    apply cluster_of_embedding (f := fun i => e (.inl (left i))) hHigh
    · exact fun _ hi => left_k hi
    · intro i hi j hj hij
      have he := congrArg Fin.val (Sum.inl.inj (e.injective hij))
      rwa [left_val (lv_lt hi),left_val (lv_lt hj)] at he
    · intro i hi j hj
      rw [h.2.2.2.1, ← leftEdge_iff, left_val (lv_lt hi),left_val (lv_lt hj)]
  let right (i : Nat) : Fin a.size ⊕ {n : Fin b.size // n ≠ z} :=
    if hi : i < b.highCount then
      .inr ⟨⟨i,hi.trans (highCount_lt b)⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    else if i = b.size then .inl x else .inl y
  have right_old {i : Nat} (hi : i < b.highCount) :
      ∃ n : {n : Fin b.size // n ≠ z}, n.val.val = i ∧ right i = .inr n := by
    simp only [right, dif_pos hi]
    exact ⟨_,rfl,rfl⟩
  have right_x : right b.size = .inl x := by
    have := highCount_lt b
    simp [right, show ¬ b.size < b.highCount by omega]
  have right_y : right (b.size+1) = .inl y := by
    have := highCount_lt b
    simp [right, show ¬ b.size+1 < b.highCount by omega]
  let rv := b.size :: (b.size+1) :: List.range b.highCount
  have rv_cases {i : Nat} (hi : i ∈ rv) : i = b.size ∨ i = b.size+1 ∨ i < b.highCount := by
    simpa [rv] using hi
  have right_k {i : Nat} (hi : i ∈ rv) : K.degree (e (right i)) = 5 := by
    rcases rv_cases hi with rfl | rfl | hi
    · rwa [right_x]
    · rwa [right_y]
    · obtain ⟨n,hn,he⟩ := right_old hi
      rw [he, h.other_degrees.2, degree_graph, hn, if_pos hi]
  have hxy : x ≠ y := h.1.ne
  have right_inj {i j : Nat} (hi : i ∈ rv) (hj : j ∈ rv) (hh : right i = right j) :
      i = j := by
    rcases rv_cases hi with rfl | rfl | hi <;> rcases rv_cases hj with rfl | rfl | hj
    all_goals try rfl
    all_goals try obtain ⟨n,hn,he⟩ := right_old hi
    all_goals try obtain ⟨m,hm,hf⟩ := right_old hj
    all_goals try rw [he] at hh
    all_goals try rw [hf] at hh
    all_goals simp only [right_x, right_y, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, hxy, hxy.symm] at hh
    rw [← hn, ← hm, hh]
  have noXY : ¬ K.Adj (e (.inl x)) (e (.inl y)) := fun hxy' =>
    (h.2.2.2.1 x y).mp hxy' |>.2 rfl
  have crossX (n : {n : Fin b.size // n ≠ z}) :
      K.Adj (e (.inl x)) (e (.inr n)) ↔
      (b.adjacent z.val n.val.val && inPart p.val q.val n.val.val) = true := by
    rw [h.2.2.2.2.2]
    simp [hxy, graph, inPart, Fin.ext_iff]
  have crossY (n : {n : Fin b.size // n ≠ z}) :
      K.Adj (e (.inl y)) (e (.inr n)) ↔
      (b.adjacent z.val n.val.val && !inPart p.val q.val n.val.val) = true := by
    rw [h.2.2.2.2.2]
    simp [hxy.symm, graph, inPart, Fin.ext_iff]
  have hRight : rightOK b z.val p.val q.val = true := by
    simp only [rightOK, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨z.isLt,p.isLt,q.isLt,hlz,fun he => hpq (Fin.ext he)⟩, hp⟩, hq⟩, ?_⟩
    apply cluster_of_embedding (f := fun i => e (right i)) hHigh
      (fun _ hi => right_k hi) (fun _ hi _ hj he => right_inj hi hj (e.injective he))
    intro i hi j hj
    have hb := highCount_lt b
    have noYX : ¬ K.Adj (e (.inl y)) (e (.inl x)) := fun ha => noXY ha.symm
    rcases rv_cases hi with rfl | rfl | hi <;> rcases rv_cases hj with rfl | rfl | hj
    all_goals try obtain ⟨n,hn,he⟩ := right_old hi
    all_goals try obtain ⟨m,hm,hf⟩ := right_old hj
    all_goals try rw [he]
    all_goals try rw [hf]
    all_goals simp only [right_x,right_y,rightEdge, not_lt.mpr (Nat.le_refl b.size),
      show ¬ b.size+1 < b.size by omega, if_false, show b.size+1 ≠ b.size by omega,
      beq_self_eq_true, beq_iff_eq, if_true, Bool.false_eq_true, SimpleGraph.irrefl, noXY,noYX]
    · simpa [hj.trans hb, hm] using (crossX m).symm
    · simpa [hj.trans hb, hm] using (crossY m).symm
    · rw [K.adj_comm]
      simpa [hi.trans hb, hn] using (crossX n).symm
    · rw [K.adj_comm]
      simpa [hi.trans hb, hn] using (crossY n).symm
    · simpa [hi.trans hb,hj.trans hb,graph,hn,hm] using (h.2.2.2.2.1 n m).symm
  have hMixed : noMixed a b x.val y.val z.val p.val q.val = true := by
    simp only [noMixed, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
    constructor
    all_goals
      intro hc
      obtain ⟨hc1,hc2⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨i,hi,hadj⟩ := List.any_eq_true.mp hc1
      obtain ⟨j,hj,hcross⟩ := List.any_eq_true.mp hc2
      have hi' := List.mem_range.mp hi
      have hj' := List.mem_range.mp hj
      let m : Fin a.size := ⟨i,hi'.trans (highCount_lt a)⟩
      obtain ⟨n,hn,_⟩ := right_old hj'
      have hm : a.graph.degree m = 5 := by rw [degree_graph, if_pos hi']
      have hn' : b.graph.degree n.val = 5 := by rw [degree_graph, hn, if_pos hj']
      have hmx : m ≠ x := fun he => by have := congrArg Fin.val he; change i = x.val at this; omega
      have hmy : m ≠ y := fun he => by have := congrArg Fin.val he; change i = y.val at this; omega
      have delX : s(x,m) ≠ s(x,y) := by simp [Sym2.eq_iff, hmx, hmy]
      have delY : s(y,m) ≠ s(x,y) := by simp [Sym2.eq_iff, hmx, hmy]
      have ⟨hjA,hjP⟩ := Bool.and_eq_true_iff.mp hcross
      rw [← hn] at hjA hjP
    · exact h.no_mixed_highs (minDegree a x) (minDegree a y) (minDegree b z) hMax hHigh
        (Or.inl rfl) hm hn'
        ⟨(h.2.2.2.1 _ _).mpr ⟨hadj,delX⟩, (crossX n).mpr (by simp_all)⟩
    · exact h.no_mixed_highs (minDegree a x) (minDegree a y) (minDegree b z) hMax hHigh
        (Or.inr rfl) hm hn'
        ⟨(h.2.2.2.1 _ _).mpr ⟨hadj,delY⟩, (crossY n).mpr (by simp_all)⟩
  obtain ⟨w,hw⟩ := getWitness (leftCases_mem hLeft hnl) (rightCases_mem hRight hnr) hMixed
  refine ⟨w.target, ?_, ⟨w.iso h hw⟩⟩
  intro ht
  simp [Witness.valid,ht] at hw


private theorem compositionForms {M N W : Type} [Fintype M] [Fintype N] [Fintype W]
    [DecidableEq M] [DecidableEq N] [DecidableEq W]
    {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph W}
    [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel K.Adj]
    {x y : M} {z : N} {S : Set N} {e : M ⊕ {n : N // n ≠ z} ≃ W}
    (h : OreComposition A B K x y z S e) (ha : FiveOre A) (hb : FiveOre B)
    (hMax : ∀ v, K.degree v ≤ 5) (hHigh : HighComponents K)
    {a b : OreForm} (fa : A ≃g a.graph) (fb : B ≃g b.graph) :
    ∃ s : OreForm, s ≠ .complete ∧ Nonempty (K ≃g s.graph) := by
  classical
  obtain ⟨_,_,_,hTwo,_,_,_⟩ := h.two_two_split (ha.min_degree x) (ha.min_degree y)
    (hb.min_degree z) (hMax _) (hMax _)
  obtain ⟨p,q,hpq,hL⟩ := card_eq_two.mp hTwo
  have subset_iff (v : N) : B.Adj z v ∧ v ∈ S ↔ v = p ∨ v = q := by
    have he := congrArg (fun (F : Finset N) => v ∈ F) hL
    simpa using Iff.of_eq he
  have hp := (subset_iff p).mpr (Or.inl rfl)
  have hq := (subset_iff q).mpr (Or.inr rfl)
  obtain ⟨f,hf⟩ := normalizeLeft fa h.1.ne
  obtain ⟨g,hg⟩ := normalizeRight fb hp.1.ne hq.1.ne hpq
  let gSub : {n : N // n ≠ z} ≃ {n : Fin b.size // n ≠ g z} :=
    g.toEquiv.subtypeEquiv (fun n => not_congr g.injective.eq_iff.symm)
  let e' := (Equiv.sumCongr f.toEquiv gSub).symm.trans e
  have gSub_val (n : {n : Fin b.size // n ≠ g z}) : (gSub.symm n).val = g.symm n.val := rfl
  have splitPart (n : N) (hn : B.Adj z n) :
      (g n ∈ ({g p,g q} : Set (Fin b.size))) ↔ n ∈ S := by
    simpa [f.injective.eq_iff,g.injective.eq_iff,hn] using (subset_iff n).symm
  have noPart : ∃ n ∉ ({g p,g q} : Set (Fin b.size)), b.graph.Adj (g z) n := by
    obtain ⟨n,hn,ha⟩ := h.2.2.1
    exact ⟨g n,fun he => hn ((splitPart n ha).mp he),g.map_adj_iff.mpr ha⟩
  have comp : OreComposition a.graph b.graph K (f x) (f y) (g z) ({g p,g q} : Set (Fin b.size)) e' := by
    refine ⟨f.map_adj_iff.mpr h.1, ⟨g p, by simp, g.map_adj_iff.mpr hp.1⟩, noPart, ?_, ?_, ?_⟩
    · intro u v
      obtain ⟨u,rfl⟩ := f.surjective u
      obtain ⟨v,rfl⟩ := f.surjective v
      change K.Adj (e (.inl (f.symm (f u)))) (e (.inl (f.symm (f v)))) ↔ _
      rw [RelIso.symm_apply_apply, RelIso.symm_apply_apply,h.2.2.2.1,f.map_adj_iff]
      simp [Sym2.eq_iff, f.injective.eq_iff]
    · intro u v
      change K.Adj (e (.inr (gSub.symm u))) (e (.inr (gSub.symm v))) ↔ _
      rw [h.2.2.2.2.1,gSub_val,gSub_val]
      exact g.symm.map_adj_iff
    · intro u v
      obtain ⟨u,rfl⟩ := f.surjective u
      change K.Adj (e (.inl (f.symm (f u)))) (e (.inr (gSub.symm v))) ↔ _
      rw [RelIso.symm_apply_apply,h.2.2.2.2.2,gSub_val]
      have hv : b.graph.Adj (g z) v.val ↔ B.Adj z (g.symm v.val) := by
        simpa using (g.map_adj_iff (v := z) (w := g.symm v.val))
      rw [hv]
      apply and_congr_right
      intro hv'
      simpa [f.injective.eq_iff] using
        (show _ ↔ (u = x ∧ g (g.symm v.val) ∈ ({g p,g q} : Set (Fin b.size))) ∨
          (u = y ∧ g (g.symm v.val) ∉ ({g p,g q} : Set (Fin b.size))) from
            or_congr (and_congr_right fun _ => (splitPart _ hv').symm)
              (and_congr_right fun _ => not_congr (splitPart _ hv').symm))
  exact compositionCertified comp (g.map_adj_iff.mpr hp.1) (g.map_adj_iff.mpr hq.1)
    (fun he => hpq (g.injective he)) hMax hHigh hf hg

end OreForm

/-- Lemma 6.3, with the complete base case included for induction. -/
theorem FiveOre.form {W : Type} [Fintype W] {K : SimpleGraph W} [DecidableRel K.Adj]
    (hK : FiveOre K) (hMax : ∀ v, K.degree v ≤ 5) (hHigh : HighComponents K) :
    ∃ s : OreForm, Nonempty (K ≃g s.graph) := by
  let P (U : Type) (J : SimpleGraph U) := FiveOre J ∧
    ∀ [Fintype U] [DecidableRel J.Adj], (∀ v, J.degree v ≤ 5) → HighComponents J →
      ∃ s : OreForm, Nonempty (J ≃g s.graph)
  suffices h : P W K from h.2 hMax hHigh
  apply hK P
  · intro U J h
    refine ⟨fun Q hQ _ => hQ U J h, ?_⟩
    intro _ _ _ _
    obtain ⟨e⟩ := h
    let k : (⊤ : SimpleGraph (Fin 5)) ≃g OreForm.graph .complete :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := fun {u v} => OreForm.complete_adj u v }
    exact ⟨.complete, ⟨e.trans k⟩⟩
  · intro M N U A B J x y z S e hA hB hStep
    refine ⟨fun Q hQ hC => hC M N U A B J x y z S e (hA.1 Q hQ hC) (hB.1 Q hQ hC) hStep, ?_⟩
    intro _ _ hMaxJ hHighJ
    classical
    let : Fintype M := Fintype.ofInjective (fun m => e (.inl m))
      (fun _ _ he => Sum.inl.inj (e.injective he))
    let : Fintype {n : N // n ≠ z} := Fintype.ofInjective (fun n => e (.inr n))
      (fun _ _ he => Sum.inr.inj (e.injective he))
    let : Fintype N := Fintype.ofEquiv _ (Equiv.optionSubtypeNe z)
    obtain ⟨hMaxA,hMaxB,hHighA,hHighB⟩ := hStep.factors_conditions (hA.1.min_degree x)
      (hA.1.min_degree y) (hB.1.min_degree z) hMaxJ hHighJ
    obtain ⟨a,⟨fa⟩⟩ := hA.2 hMaxA hHighA
    obtain ⟨b,⟨fb⟩⟩ := hB.2 hMaxB hHighB
    obtain ⟨s,_,hs⟩ := OreForm.compositionForms hStep hA.1 hB.1 hMaxJ hHighJ fa fb
    exact ⟨s,hs⟩


end BKOre

namespace BKOre

end BKOre

open BKOre

set_option maxHeartbeats 1500000 in
/-- Lemma 6.3 with the finite models expressed as adjacency bit masks. -/
theorem bkOreCatalog : (
  let SG := SimpleGraph.{0}
  let tail := #[387,323,195,3084,2572,1548,24624,20528,12336];
  let O (W : Type) (K : SG W) :=
  ∀ P : (W : Type)→SG W→Prop, (∀ (W : Type) (K : SG W), Nonempty (K ≃g (⊤ : SG (Fin 5)))→P W K)→(∀ (M N W : Type) (A : SG M) (B : SG N) (K : SG W) (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W), P M A→P N B→A.Adj x y→(∃ n ∈ S, B.Adj z n)→(∃ n ∉ S, B.Adj z n)→(∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y))→(∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n')→(∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔ B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S))→P W K)→P W K;
  (∀ (W : Type) [Fintype W] (K : SG W) [DecidableRel K.Adj],
  O W K →
  (∀ v, K.degree v ≤ 5) →
  (∀ a b c, K.degree a = 5 → K.degree b = 5 → K.degree c = 5 →
  a ≠ c → K.Adj a b → K.Adj b c → K.Adj a c) →
  ∃ rows ∈ ([#[30,29,27,23,15],
  #[124,412,27,23,15,449,417,354,226],
  #[1140,6256,1921,7040,99,83,51,780,652,396,6149,5130,3082],
  #[1140,6256,2945,6016,99,83,51,780,652,396,6153,5126,3082],
  #[2164,4216,6529,7682,99,83,51,1796,1668,1416,904,4109,2062],
  #[33220,66016,69121,36368,94216,61442]++tail++#[65577,32790],
  #[33220,66016,36353,69136,94216,61442]++tail++#[65573,32794],
  #[468,98752,3601,101888,28677,126976]++tail++#[65578,32810]]),
  ∃ e : W ≃ Fin rows.size,
  ∀ a b, K.Adj a b ↔ ((rows[(e a).val]?).getD 0).testBit (e b).val = true)) := by
  dsimp only
  intro W _ K _ hOre degree high
  have hOre' : FiveOre K := by
    simpa only [FiveOre, OreComposition, and_imp] using hOre
  obtain ⟨form, ⟨iso⟩⟩ := FiveOre.form hOre' degree high
  cases form with
  | complete => exact ⟨#[30, 29, 27, 23, 15], by decide, iso.toEquiv, fun a b => iso.map_rel_iff.symm⟩
  | o5 => exact ⟨#[124, 412, 27, 23, 15, 449, 417, 354, 226], by decide, iso.toEquiv, fun a b => iso.map_rel_iff.symm⟩
  | doubleSame => exact ⟨#[1140, 6256, 1921, 7040, 99, 83, 51, 780, 652, 396, 6149, 5130, 3082], by decide, iso.toEquiv, fun a b => iso.map_rel_iff.symm⟩
  | doubleDifferent => exact ⟨#[1140, 6256, 2945, 6016, 99, 83, 51, 780, 652, 396, 6153, 5126, 3082], by decide, iso.toEquiv, fun a b => iso.map_rel_iff.symm⟩
  | exceptional => exact ⟨#[2164, 4216, 6529, 7682, 99, 83, 51, 1796, 1668, 1416, 904, 4109, 2062], by decide, iso.toEquiv, fun a b => iso.map_rel_iff.symm⟩
  | cycleAll => exact ⟨#[33220, 66016, 69121, 36368, 94216, 61442, 387, 323, 195, 3084, 2572, 1548, 24624, 20528, 12336, 65577, 32790], by decide, iso.toEquiv, fun a b => iso.map_rel_iff.symm⟩
  | cycleOne => exact ⟨#[33220, 66016, 36353, 69136, 94216, 61442, 387, 323, 195, 3084, 2572, 1548, 24624, 20528, 12336, 65573, 32794], by decide, iso.toEquiv, fun a b => iso.map_rel_iff.symm⟩
  | triangle => exact ⟨#[468, 98752, 3601, 101888, 28677, 126976, 387, 323, 195, 3084, 2572, 1548, 24624, 20528, 12336, 65578, 32810], by decide, iso.toEquiv, fun a b => iso.map_rel_iff.symm⟩

namespace BK
open scoped Classical

theorem optimal_family_with_ore_catalog : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R2.H4 := by
  intro geometry initial trial density V _ _ G _ hHost rule marked maximize potentialInsert optionalMover pairedMover freeMover requiredNeighbor indexConsequences separateReleasables universalPairedIndex pairedExhaustion potentialSeparation potentialFacts groupContacts packetExclusion nonfreeGroupGeometry groupGeometry potentialUniversality reservedTriangle directed noReturn
  classical
  letI : HasOreCatalog := by
    constructor
    exact bkOreCatalog
  exact no_host_of_density (geometry G) (initial G) (trial G) directed noReturn (densityH1_iff_r3.mpr density) hHost rule marked maximize potentialInsert optionalMover pairedMover freeMover requiredNeighbor indexConsequences separateReleasables universalPairedIndex pairedExhaustion potentialSeparation potentialFacts groupContacts packetExclusion nonfreeGroupGeometry groupGeometry potentialUniversality reservedTriangle

end BK

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R2.H4 := BK.optimal_family_with_ore_catalog
