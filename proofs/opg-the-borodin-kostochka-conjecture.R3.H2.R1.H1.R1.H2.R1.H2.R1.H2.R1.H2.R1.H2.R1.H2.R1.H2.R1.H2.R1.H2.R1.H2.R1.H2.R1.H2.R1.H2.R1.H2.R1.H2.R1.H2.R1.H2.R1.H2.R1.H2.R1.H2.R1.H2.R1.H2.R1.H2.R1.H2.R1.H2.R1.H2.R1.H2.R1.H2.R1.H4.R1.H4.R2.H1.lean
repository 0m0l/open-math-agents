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


lemma l41_direct {s : State G} (hG : Host G) (hs : s.Primary)
    (hfull : s.vacancies = ∅) {R : Finset V} {x y : V} (hR : Pack G R) (hRX : R ⊆ s.left)
    (hxR : x ∈ R) (hx : s.ReleasableLeft x) (hyR : y ∉ R) (hF : Five G (insert y R)) :
    ∃ t : State G, s.DirectReplacement t x y ∧ t.Primary ∧ t.vacancies = ∅ ∧
      t.left = insert y (s.left.erase x) ∧ t.right = insert x (s.right.erase y) ∧
      LabelledPack (G := G) t.left (insert y (R.erase x)) (fiveClass G (insert y R)) ∧
      t.ReleasableLeft y := by
  obtain ⟨hyQ, hC⟩ := l41_extension_class hG hs hfull hR hRX hxR hx hyR hF
  let Q := nb G s.right x
  let p := (s.vacateLeft (hRX hxR)).swap
  have hp : p.Primary := primary_swap (primary_vacate hs (hRX hxR) hx)
  have hxV : x ∈ p.vacancies := mem_insert_self _ _
  have hQ := (releasable_support hG hs (hRX hxR) hx).2.2.2.1
  have hxQ : x ∉ Q := fun h => (mem_nb.mp h).2.ne rfl
  have hD := pack_extend hQ hxQ (fun a ha => (mem_nb.mp ha).2)
  have hDD : insert x Q ⊆ insert x p.left := insert_subset_insert _ (nb_sub _ _)
  have hxy : x ≠ y := (mem_nb.mp hyQ).2.ne
  have hal := (l34_four hG hp hxV hD hDD hQ.2).1 y (mem_insert_of_mem hyQ) hxy.symm
  obtain ⟨r, he⟩ := ExchangeLeft.exists_of_alternative hxV (nb_sub _ _ hyQ) hal
  let u := r.swap
  have hu : u.Primary := by
    have ht := primary_swap (he.primary hp)
    exact ht
  have huL : u.left = s.left.erase x := he.right_eq
  have huR : u.right = insert x (s.right.erase y) := by
    change r.left = _
    rw [he.left_eq]
    ext a
    simp only [p, swap, vacateLeft, mem_insert, mem_erase]
    have hh : a = x → a ≠ y := fun e => e.symm ▸ hxy
    tauto
  have hyV : y ∈ u.vacancies := he.new_vacant
  have huV : u.vacancies = {y} := by
    change r.vacancies = _
    rw [he.vacancies_eq]
    change insert y ((insert x s.vacancies).erase x) = _
    rw [hfull, erase_insert (notMem_empty _)]
    rfl
  have hyu : y ∉ u.left := fun h => Finset.disjoint_left.mp u.sepLeft h hyV
  let P := insert y (R.erase x)
  have hPe : P = (insert y R).erase x := by
    ext a
    simp only [P, mem_insert, mem_erase]
    have h : a = y → a ≠ x := fun e => e.symm ▸ hxy.symm
    tauto
  have hxF : x ∈ insert y R := mem_insert_of_mem hxR
  have hP : Pack G P := hPe.symm ▸ five_erase hF hxF
  have hPF : P ⊆ insert y R := hPe.symm ▸ erase_subset _ _
  have hPY : P ⊆ insert y u.left := by
    rw [huL]
    exact insert_subset_insert _ (fun a ha =>
      mem_erase.mpr ⟨(mem_erase.mp ha).1, hRX (mem_of_mem_erase ha)⟩)
  have hxout : x ∉ insert y u.left := by
    rw [huL, mem_insert]
    exact fun h => h.elim hxy (notMem_erase _ _)
  have ho : u.OpenLeft y := by
    intro K hKD hK
    have hyK := five_contains_vacancy hK hKD
    have hm : u.MovableLeft y y := ⟨by rw [erase_insert hyu]; exact u.freeLeft, le_rfl⟩
    have hPK := l36 hG hu hyV hK hKD hP hPY hyK (mem_insert_self _ _) hm hxout
      (fun a ha => hF.1 x hxF a (hPF ha) (fun e => hxout (e.symm ▸ hPY ha)))
    have hCK := five_class_of_pack hF hK hP hPF hPK
    have hKC : K ⊆ fiveClass G (insert y R) := hCK.symm ▸ FiveReach.subset_class .refl hK
    have hKP : K ⊆ P := by
      intro a ha
      rcases mem_insert.mp (hKD ha) with e | haL
      · exact mem_insert.mpr (Or.inl e)
      · have haX : a ∈ s.left.erase x := huL ▸ haL
        exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp haX).1, hC ▸
          mem_inter.mpr ⟨hKC ha, mem_of_mem_erase haX⟩⟩)
    have hh := card_le_card hKP
    rw [hK.2, hP.2] at hh
    omega
  let t := u.fillLeft hyV ho
  have ht := (open_fill hG hu hyV ho).2.2
  have htV : t.vacancies = ∅ := by
    change u.vacancies.erase y = ∅
    rw [huV]
    simp
  have hR' : t.ReleasableLeft y := by
    have hval := le_antisymm (hu t) (ht u)
    change (alpha G u.left + alpha G u.right + 5 * u.vacancies.card) =
      alpha G (insert y u.left) + alpha G u.right + 5 * t.vacancies.card at hval
    rw [huV, card_singleton, htV, card_empty] at hval
    change (alpha G (insert y u.left) : ℤ) - alpha G ((insert y u.left).erase y) = 5
    rw [erase_insert hyu]
    omega
  exact ⟨t, (BK.State.DirectReplacement.mk (hfull) (hRX hxR) (hx) (⟨r, he, hyV, ho, rfl⟩)), ht, htV,
    by change insert y u.left = _; rw [huL], huR, ⟨hPY, hP, insert y R, hF, hPF, rfl⟩, hR'⟩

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

private lemma l41_present_forward {s t : State G} (hG : Host G) (hs : s.Primary)
    (hfull : s.vacancies = ∅) {R : Finset V} {x y : V}
    (hR : Pack G R) (hRX : R ⊆ s.left) (hxR : x ∈ R)
    (hx : s.ReleasableLeft x) (hyR : y ∉ R) (hF : Five G (insert y R))
    (htL : t.left = insert y (s.left.erase x)) (htR : t.right = insert x (s.right.erase y))
    (hNew : LabelledPack (G := G) t.left (insert y (R.erase x)) (fiveClass G (insert y R)))
    (C : Finset V) :
    (Present (G := G) s.left C → Present (G := G) t.left C) ∧
      (Present (G := G) s.right C → Present (G := G) t.right C) := by
  obtain ⟨hyQ, _⟩ := l41_extension_class hG hs hfull hR hRX hxR hx hyR hF
  have hxQ : x ∉ nb G s.right x := fun h => (mem_nb.mp h).2.ne rfl
  have hxy : x ≠ y := (mem_nb.mp hyQ).2.ne
  have hOld : LabelledPack (G := G) s.left R (fiveClass G (insert y R)) :=
    ⟨hRX, hR, insert y R, hF, subset_insert _ _, rfl⟩
  have no_depart {U Z : Finset V} {x y : V} (hUZ : U ⊆ Z) (hxU : x ∉ U) :
      U ⊆ insert y (Z.erase x) :=
    fun a ha => mem_insert_of_mem (mem_erase.mpr ⟨fun e => hxU (e ▸ ha), hUZ ha⟩)
  constructor
  · rintro ⟨U, hU⟩
    by_cases e : x ∈ U
    · have he := l41_unique hG hs hfull hx hU hOld e hxR
      obtain ⟨_, hp, K, hK, hUK, rfl⟩ := hU
      have hC := five_class_of_pack hF hK hR (subset_insert _ _) (he ▸ hUK)
      exact ⟨_, hC ▸ hNew⟩
    · exact ⟨U, htL.symm ▸ no_depart hU.1 e, hU.2⟩
  · rintro ⟨U, hU⟩
    by_cases e : y ∈ U
    · obtain ⟨hUY, hU, K, hK, hUK, rfl⟩ := hU
      have he : U = nb G s.right x := by
        by_contra hn
        exact Finset.disjoint_left.mp (red_isolated (support_red hG hs (hRX hxR) hx) hU hUY hn) hyQ e
      let Q := nb G s.right x
      have hQ : Pack G Q := show Pack G (nb G s.right x) from he ▸ hU
      have hD := pack_extend hQ hxQ (fun a ha => (mem_nb.mp ha).2)
      have hD' : insert x (Q.erase y) = (insert x Q).erase y := by
        ext a
        simp only [mem_insert, mem_erase]
        have h : a = x → a ≠ y := fun e => e.symm ▸ hxy
        tauto
      have hclass := five_class_of_pack hD hK hQ (subset_insert _ _) (show nb G s.right x ⊆ K from he ▸ hUK)
      refine ⟨insert x (Q.erase y), ?_, ?_, insert x Q, hD, hD'.symm ▸ erase_subset _ _, hclass⟩
      · rw [htR]
        exact insert_subset_insert _ (fun a ha => mem_erase.mpr
          ⟨(mem_erase.mp ha).1, nb_sub _ _ (mem_of_mem_erase ha)⟩)
      · exact hD'.symm ▸ five_erase hD (mem_insert_of_mem hyQ)
    · exact ⟨U, htR.symm ▸ no_depart hU.1 e, hU.2⟩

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


lemma l41_swap {s : State G} (hG : Host G) (hs : s.Primary)
    (hfull : s.vacancies = ∅) {R : Finset V} {x y : V}
    (hR : Pack G R) (hRX : R ⊆ s.left) (hxR : x ∈ R)
    (hx : s.ReleasableLeft x) (hyR : y ∉ R) (hF : Five G (insert y R)) :
    ∃ t : State G, s.DirectReplacement t x y ∧ t.Primary ∧ t.vacancies = ∅ ∧
      t.DirectReplacement s y x ∧ ∀ C : Finset V,
      (Present (G := G) s.left C ↔ Present (G := G) t.left C) ∧
      (Present (G := G) s.right C ↔ Present (G := G) t.right C) := by
  obtain ⟨t, hst, ht, htFull, htL, htR, hNew, hy⟩ :=
    l41_direct hG hs hfull hR hRX hxR hx hyR hF
  obtain ⟨hyQ, _⟩ := l41_extension_class hG hs hfull hR hRX hxR hx hyR hF
  have hyY := (mem_nb.mp hyQ).1
  have hxy := (mem_nb.mp hyQ).2.ne
  have hxX := hRX hxR
  have hxY : x ∉ s.right := fun h => Finset.disjoint_left.mp s.sepSides hxX h
  have hyX : y ∉ s.left := fun h => Finset.disjoint_left.mp s.sepSides h hyY
  let U := insert y (R.erase x)
  have hxu : x ∉ U := fun h => (mem_insert.mp h).elim hxy (notMem_erase _ _)
  have hF' : insert x U = insert y R := by
    dsimp only [U]
    rw [insert_comm, insert_erase hxR]
  have hFU : Five G (insert x U) := hF'.symm ▸ hF
  have hyU : y ∈ U := mem_insert_self _ _
  obtain ⟨u, htu, hu, huFull, huL, huR, huNew, hxr⟩ :=
    l41_direct hG ht htFull hNew.2.1 hNew.1 hyU hy hxu hFU
  have heL : u.left = s.left := by
    rw [huL, htL, erase_insert (fun h => hyX (mem_of_mem_erase h)), insert_erase hxX]
  have heR : u.right = s.right := by
    rw [huR, htR, erase_insert (fun h => hxY (mem_of_mem_erase h)), insert_erase hyY]
  have heu : u = s := state_eq heL heR (huFull.trans hfull.symm)
  refine ⟨t, hst, ht, htFull, heu ▸ htu, ?_⟩
  intro C
  have hf := l41_present_forward hG hs hfull hR hRX hxR hx hyR hF htL htR hNew C
  have hb := l41_present_forward hG ht htFull hNew.2.1 hNew.1 hyU hy hxu hFU huL huR huNew C
  rw [heL, heR] at hb
  exact ⟨⟨hf.1, hb.1⟩, ⟨hf.2, hb.2⟩⟩



private lemma l42_other_class_clique (hG : Host G) {F K : Finset V} (hF : Five G F) (hK : Five G K)
    (hne : fiveClass G F ≠ fiveClass G K) {x y : V} (hxF : x ∈ F) (hyF : y ∈ F)
    (hxK : x ∈ K) (hyK : y ∈ K) (hxy : x ≠ y) : Clq G (fiveClass G F) := by
  rcases (hG.l29 hF).1 with h | ⟨C, T, he, hcore, hmax⟩
  · exact h.1
  · exfalso
    have hU : F ⊆ C ∪ T := he ▸ FiveReach.subset_class .refl hF
    have hi : 2 ≤ (K ∩ (C ∪ T)).card := by
      have hsub : {x, y} ⊆ K ∩ (C ∪ T) := by
        intro a ha
        rcases eq_or_of_mem_pair ha with rfl | rfl
        · exact mem_inter.mpr ⟨hxK, hU hxF⟩
        · exact mem_inter.mpr ⟨hyK, hU hyF⟩
      exact card_pair hxy ▸ card_le_card hsub
    have hC : (K ∩ C).Nonempty := by
      rcases mem_union.mp (hU hxF) with hxC | hxT
      · exact ⟨x, mem_inter.mpr ⟨hxK, hxC⟩⟩
      · rcases mem_union.mp (hU hyF) with hyC | hyT
        · exact ⟨y, mem_inter.mpr ⟨hyK, hyC⟩⟩
        · exact False.elim (hcore.hT x hxT y hyT (hF.1 x hxF y hyF hxy))
    have hKU : K ⊆ C ∪ T := by
      by_contra hn
      have := hcore.l28_2 hG hmax hK.1 hK.2 hn hC
      omega
    exact hne (hG.reach_of_class_subset hF hK (he.symm ▸ hKU)).class_eq

private lemma l42_distinct_class_order (hG : Host G) {F K : Finset V} (hF : Five G F) (hK : Five G K)
    (hne : fiveClass G F ≠ fiveClass G K) (hC : Clq G (fiveClass G F))
    {x : V} (hxF : x ∈ F) (hxK : x ∈ K) : (fiveClass G F).card ≤ 6 := by
  by_contra hn
  have hxC := FiveReach.subset_class .refl hF hxF
  obtain ⟨N, hxN, hNC, hN7⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hxC)
    (by simp : ({x} : Finset V).card ≤ 7) (show 7 ≤ (fiveClass G F).card by omega)
  exact hne (hG.l210_seven hF hK (hC.sub hNC) hN7 hNC ⟨x, mem_inter.mpr ⟨hxN (mem_singleton_self _), hxK⟩⟩)

/-- Class shapes and the true-twin exception at a swap, from Lemma 4.2. -/
lemma l42_classes {s : State G} (hG : Host G) (hs : s.Primary)
    (hfull : s.vacancies = ∅) {R : Finset V} {x y : V} (hR : Pack G R) (hRX : R ⊆ s.left)
    (hxR : x ∈ R) (hx : s.ReleasableLeft x) (hyR : y ∉ R) (hF : Five G (insert y R)) :
    let Q := nb G s.right x
    let C := fiveClass G (insert y R)
    let D := fiveClass G (insert x Q)
    (C = D ∧ C = R ∪ Q ∧ (Clq G C ∨ ∃ U T, C = U ∪ T ∧ Core G U T ∧ T.card = 2)) ∨
    (C ≠ D ∧ Clq G C ∧ Clq G D ∧ C.card ≤ 6 ∧ D.card ≤ 6 ∧
      (C.card = 5 ∨ D.card = 5) ∧
      (C ∪ D = R ∪ Q ∨ insert x (nb G univ x) = insert y (nb G univ y))) := by
  let Q := nb G s.right x
  let F := insert y R
  let K := insert x Q
  let C := fiveClass G F
  let D := fiveClass G K
  change (C = D ∧ C = R ∪ Q ∧ _) ∨ (C ≠ D ∧ Clq G C ∧ Clq G D ∧ _)
  obtain ⟨hyQ, _⟩ := l41_extension_class hG hs hfull hR hRX hxR hx hyR hF
  have hQ := (releasable_support hG hs (hRX hxR) hx).2.2.2.1
  have hd : Disjoint R Q := s.sepSides.mono hRX (nb_sub _ _)
  have hxQ : x ∉ Q := fun h => Finset.disjoint_left.mp hd hxR h
  have hK := pack_extend hQ hxQ (fun a ha => (mem_nb.mp ha).2)
  have hxy := (mem_nb.mp hyQ).2.ne
  have hxF : x ∈ F := mem_insert_of_mem hxR
  have hyF : y ∈ F := mem_insert_self _ _
  have hxK : x ∈ K := mem_insert_self _ _
  have hyK : y ∈ K := mem_insert_of_mem hyQ
  have hRC : R ⊆ C := (subset_insert _ _).trans (FiveReach.subset_class .refl hF)
  have hQD : Q ⊆ D := (subset_insert _ _).trans (FiveReach.subset_class .refl hK)
  have hU8 : (R ∪ Q).card = 8 := by rw [card_union_of_disjoint hd, hR.2, hQ.2]
  have hUC : R ∪ Q ⊆ C ∪ D := union_subset (hRC.trans subset_union_left) (hQD.trans subset_union_right)
  by_cases he : C = D
  · have hEq : C = R ∪ Q := (eq_of_subset_of_card_le (union_subset hRC (he.symm ▸ hQD)) (by
      rw [hU8]; exact hG.class_card hF)).symm
    refine Or.inl ⟨he, hEq, ?_⟩
    rcases (hG.l29 hF).1 with ⟨h, _, _⟩ | ⟨U, T, hh, hc, _⟩
    · exact Or.inl h
    · have hSub : T ⊆ (R ∩ T) ∪ (Q ∩ T) := by
        intro a ha
        have h : a ∈ C := show a ∈ fiveClass G (insert y R) from hh.symm ▸ mem_union_right _ ha
        exact (mem_union.mp (hEq ▸ h)).elim
          (fun h => mem_union_left _ (mem_inter.mpr ⟨h, ha⟩))
          (fun h => mem_union_right _ (mem_inter.mpr ⟨h, ha⟩))
      have hh1 := card_le_card hSub
      have hh2 := card_union_le (R ∩ T) (Q ∩ T)
      have hh3 := hc.tips_card_le_one hR.1
      have hh4 : (Q ∩ T).card ≤ 1 := hc.tips_card_le_one hQ.1
      have hh5 := hc.t2
      exact Or.inr ⟨U, T, hh, hc, by omega⟩
  · have hCC := l42_other_class_clique hG hF hK he hxF hyF hxK hyK hxy
    have hDC := l42_other_class_clique hG hK hF (fun h => he h.symm) hxK hyK hxF hyF hxy
    have hC6 : C.card ≤ 6 := l42_distinct_class_order hG hF hK he hCC hxF hxK
    have hD6 : D.card ≤ 6 := l42_distinct_class_order hG hK hF (fun h => he h.symm) hDC hxK hxF
    have hFC : F ⊆ C := FiveReach.subset_class .refl hF
    have hKD : K ⊆ D := FiveReach.subset_class .refl hK
    have hic := card_le_card hFC
    have hid := card_le_card hKD
    have hf5 : F.card = 5 := hF.2
    have hk5 : K.card = 5 := hK.2
    have hcount : C.card = 5 ∨ D.card = 5 := by
      by_contra hn
      push Not at hn
      have hc6 : C.card = 6 := by omega
      have hd6 : D.card = 6 := by omega
      exact Finset.disjoint_left.mp (hG.l29_disjoint hF hK hCC hDC hc6 hd6
        Subset.rfl Subset.rfl he) (hFC hxF) (hKD hxK)
    refine Or.inr ⟨he, hCC, hDC, hC6, hD6, hcount, ?_⟩
    have hxySub : {x, y} ⊆ C ∩ D := by
      intro a ha
      rcases eq_or_of_mem_pair ha with rfl | rfl
      · exact mem_inter.mpr ⟨hFC hxF, hKD hxK⟩
      · exact mem_inter.mpr ⟨hFC hyF, hKD hyK⟩
    have h2 := card_le_card hxySub
    rw [card_pair hxy] at h2
    have hsum := card_union_add_card_inter C D
    have hle := card_le_card hUC
    have settle {A B E L : Finset V} (hE : Five G E) (hL : Five G L)
        (hEA : E ⊆ A) (hA : Clq G A) (hA6 : A.card = 6) (hB5 : B.card = 5)
        (hLB : L ⊆ B) (hAB : 2 ≤ (A ∩ B).card) (hpair : {x,y} ⊆ A ∩ B)
        (hUnion : R ∪ Q ⊆ A ∪ B) :
        A ∪ B = R ∪ Q ∨ insert x (nb G univ x) = insert y (nb G univ y) := by
      have hBL : B = L := (eq_of_subset_of_card_le hLB (by rw [hB5, hL.2])).symm
      have hle := card_le_card hUnion
      have hsum := card_union_add_card_inter A B
      by_cases e : (A ∩ B).card = 2
      · have hxyM : x ∈ A ∩ B := hpair (mem_insert_self _ _)
        have hyxM : y ∈ A ∩ B := hpair (mem_insert_of_mem (mem_singleton_self _))
        rw [hBL] at e hxyM hyxM
        exact Or.inr ((hG.l211_twins hE hA hA6 hEA hL e).2 x hxyM y hyxM).1
      · exact Or.inl ((eq_of_subset_of_card_le hUnion (by omega)).symm)
    by_cases hC5 : C.card = 5
    · by_cases hD5 : D.card = 5
      · exact Or.inl ((eq_of_subset_of_card_le hUC (by omega)).symm)
      · have heI : D ∩ C = C ∩ D := inter_comm _ _
        have huI : R ∪ Q ⊆ D ∪ C := union_comm C D ▸ hUC
        rcases settle hK hF hKD hDC (by omega) hC5 hFC (heI.symm ▸ h2) (heI.symm ▸ hxySub) huI with hu | hu
        · exact Or.inl ((union_comm C D).trans hu)
        · exact Or.inr hu
    · have h6 : C.card = 6 := by omega
      exact settle (A := C) (B := D) hF hK hFC hCC h6 (hcount.resolve_left hC5) hKD h2 hxySub hUC


lemma l42_universal {s : State G} (hG : Host G) (hs : s.Primary)
    (hfull : s.vacancies = ∅) {R : Finset V} {x y : V} (hR : Pack G R) (hRX : R ⊆ s.left)
    (hxR : x ∈ R) (hx : s.ReleasableLeft x) (hyR : y ∉ R) (hF : Five G (insert y R)) :
    let Q := nb G s.right x
    let C := fiveClass G (insert y R)
    let D := fiveClass G (insert x Q)
    (∀ a ∈ s.right, UniversalIn (G := G) (R ∪ Q) a →
      ∃ t : State G, s.DirectReplacement t x a ∧ t.Primary) ∧
    (Clq G C → Clq G D → C ∪ D = R ∪ Q →
      ∀ a, UniversalIn (G := G) (R ∪ Q) a ↔ a ∈ C ∩ D) := by
  let Q := nb G s.right x
  let C := fiveClass G (insert y R)
  let D := fiveClass G (insert x Q)
  have hQ := (releasable_support hG hs (hRX hxR) hx).2.2.2.1
  have hRC : R ⊆ C := (subset_insert _ _).trans (FiveReach.subset_class .refl hF)
  have hxQ : x ∉ Q := fun h => (mem_nb.mp h).2.ne rfl
  have hK := pack_extend hQ hxQ (fun a ha => (mem_nb.mp ha).2)
  have hQD : Q ⊆ D := (subset_insert _ _).trans (FiveReach.subset_class .refl hK)
  have extend_mem {A F : Finset V} {a : V} (hA : Pack G A) (hF : Five G F) (hAF : A ⊆ F)
      (ha : ∀ b ∈ A, b ≠ a → G.Adj a b) : a ∈ fiveClass G F := by
    by_cases h : a ∈ A
    · exact FiveReach.subset_class .refl hF (hAF h)
    · have hK := pack_extend hA h (fun b hb => ha b hb (fun e => h (e ▸ hb)))
      have he := five_class_of_pack hK hF hA (subset_insert _ _) hAF
      exact he ▸ FiveReach.subset_class .refl hK (mem_insert_self _ _)
  constructor
  · intro a haY ha
    have haR : a ∉ R := fun h => Finset.disjoint_left.mp s.sepSides (hRX h) haY
    have hFa := pack_extend hR haR (fun b hb => ha.2 b (mem_union_left _ hb) (fun e => haR (e ▸ hb)))
    obtain ⟨t, he, hp, _⟩ := l41_direct hG hs hfull hR hRX hxR hx haR hFa
    exact ⟨t, he, hp⟩
  · intro hC hD hU a
    constructor
    · intro h
      exact mem_inter.mpr ⟨extend_mem hR hF (subset_insert _ _)
        (fun b hb => h.2 b (mem_union_left _ hb)), extend_mem hQ hK (subset_insert _ _)
          (fun b hb => h.2 b (mem_union_right _ hb))⟩
    · intro h
      obtain ⟨haC, haD⟩ := mem_inter.mp h
      refine ⟨hU ▸ mem_union_left _ haC, fun b hb hne => ?_⟩
      exact (mem_union.mp (hU.symm ▸ hb)).elim (fun hb => hC a haC b hb hne.symm)
        (fun hb => hD a haD b hb hne.symm)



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



lemma l41_swap_step {s : State G} (hG : Host G) (hs : s.Primary) (hfull : s.vacancies = ∅)
    {R : Finset V} {x y : V} (hR : Pack G R) (hRX : R ⊆ s.left) (hxR : x ∈ R)
    (hx : s.ReleasableLeft x) (hyR : y ∉ R) (hF : Five G (insert y R)) :
    ∃ t : State G, s.SwapLeft t x y := by
  obtain ⟨t, he, ht, _, hback, hlabels⟩ := l41_swap hG hs hfull hR hRX hxR hx hyR hF
  exact ⟨t, SwapLeft.mk he hback (le_antisymm (hs t) (ht s)) hlabels ⟨R, hR, hRX, hxR, hyR, hF⟩⟩



private lemma swap_twice (s : State G) : s.swap.swap = s := by cases s; rfl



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



lemma FirstFamily.l47_paired_shape (F : FirstFamily G) (hG : Host G) {C D : Finset V}
    (hp : F.Paired C D) :
    (C ≠ D ∧ Clq G C ∧ Clq G D ∧ C.card = 5 ∧ D.card = 5) ∨
    (C = D ∧ (Clq G C ∨ ∃ U T, C = U ∪ T ∧ Core G U T ∧ T.card = 2)) := by
  obtain ⟨s, hs, R, x, hxR, y, hyR, hf, hx, hR, hRX, hF, hFC, hKD, hReqC, hReqD, hn, hU⟩ := hp
  have h := l42_classes hG (F.primary s hs) hf hR hRX hxR hx hyR hF
  dsimp only at h
  rw [hFC, hKD] at h
  rcases h with ⟨he, _, hshape⟩ | ⟨hne, hC, hD, hc, hd, hsmall, hUnion⟩
  · exact Or.inr ⟨he, hshape⟩
  · have hQ := (releasable_support hG (F.primary s hs) (hRX hxR) hx).2.2.2.1
    have hK := pack_extend hQ (fun h => (mem_nb.mp h).2.ne rfl) (fun a ha => (mem_nb.mp ha).2)
    have hC5 : 5 ≤ C.card := by
      rw [← hFC, ← hF.2]
      exact card_le_card (FiveReach.subset_class .refl hF)
    have hD5 : 5 ≤ D.card := by
      rw [← hKD, ← hK.2]
      exact card_le_card (FiveReach.subset_class .refl hK)
    have hU8 : (C ∪ D).card = 8 := by
      rw [hU, card_union_of_disjoint (s.sepSides.mono hRX (nb_sub _ _)), hR.2, hQ.2]
    have five_or_six {A B E L : Finset V} (hE : Five G E) (hL : Five G L)
        (hEA : E ⊆ A) (hLB : L ⊆ B) (hA : Clq G A) (hA6 : A.card = 6) (hB5 : B.card = 5)
        (heA : fiveClass G E = A) (heB : fiveClass G L = B) (hne : A ≠ B)
        (hU : (A ∪ B).card = 8) : SpecialPair G A B := by
      have hBL : B = L := (eq_of_subset_of_card_le hLB (by rw [hB5, hL.2])).symm
      have hsum := card_union_add_card_inter A B
      rw [hU, hA6, hB5] at hsum
      exact hBL.symm ▸ (show SpecialPair G A L from
        (BK.SpecialPair.mk (hA) (hA6) (hL) (hBL ▸ (show (A ∩ B).card = 3 by omega)) (⟨E, hE, hEA, fun h => hne (heA.symm.trans (h.trans heB))⟩)))
    have hFC' : insert y R ⊆ C := hFC ▸ FiveReach.subset_class .refl hF
    have hKD' : insert x (nb G s.right x) ⊆ D := hKD ▸ FiveReach.subset_class .refl hK
    refine Or.inl ⟨hne, hC, hD, ?_, ?_⟩
    · by_contra hnC
      have h6 : C.card = 6 := by omega
      have h5 : D.card = 5 := hsmall.resolve_left hnC
      have hsp := five_or_six hF hK hFC' hKD' hC h6 h5 hFC hKD hne hU8
      exact hReqD ⟨C, hsp, R, hRX, hR, insert y R, hF, subset_insert _ _, hFC⟩
    · by_contra hnD
      have h6 : D.card = 6 := by omega
      have h5 : C.card = 5 := hsmall.resolve_right hnD
      have hsp := five_or_six hK hF hKD' hFC' hD h6 h5 hKD hFC (fun e => hne e.symm)
        (by rwa [union_comm])
      exact hReqC ⟨D, hsp, nb G s.right x, nb_sub _ _, hQ, insert x (nb G s.right x),
        hK, subset_insert _ _, hKD⟩



private lemma labels_of_releasable_occupant {s : State G} (hG : Host G) (hs : s.Primary)
    (hfull : s.vacancies = ∅) {x : V} (hx : s.ReleasableLeft x) {C D : Finset V}
    (hC : Present (G := G) s.left C) (hD : Present (G := G) s.left D)
    (hxC : x ∈ s.left ∩ C) (hxD : x ∈ D) : C = D := by
  obtain ⟨P, hP, hxP⟩ := present_occupant_pack hG hC hxC
  obtain ⟨Q, hQ, hxQ⟩ := present_occupant_pack hG hD (mem_inter.mpr ⟨(mem_inter.mp hxC).1, hxD⟩)
  have he := l41_unique hG hs hfull hx hP hQ hxP hxQ
  obtain ⟨F, hF, hPF, hFC⟩ := hP.2.2
  obtain ⟨K, hK, hQK, hKD⟩ := hQ.2.2
  exact hFC.symm.trans ((five_class_of_pack hF hK hP.2.1 hPF (he.symm ▸ hQK)).trans hKD)

private lemma labels_of_red_occupant {s : State G} (hG : Host G) {x : V} {Q C D : Finset V}
    (hQ : Q ∈ red G s.left) (hQC : LabelledPack (G := G) s.left Q C)
    (hxQ : x ∈ Q) (hD : Present (G := G) s.left D) (hxD : x ∈ D) : C = D := by
  obtain ⟨P, hP, hxP⟩ := present_occupant_pack hG hD (mem_inter.mpr ⟨hQC.1 hxQ, hxD⟩)
  have he : P = Q := by
    by_contra hn
    exact Finset.disjoint_left.mp (red_isolated hQ hP.2.1 hP.1 hn) hxQ hxP
  obtain ⟨F, hF, hQF, hFC⟩ := hQC.2.2
  obtain ⟨K, hK, hPK, hKD⟩ := hP.2.2
  exact hFC.symm.trans ((five_class_of_pack hF hK hQC.2.1 hQF (he ▸ hPK)).trans hKD)

private lemma DirectReplacement.entrant_support {s t : State G} {x y : V}
    (h : s.DirectReplacement t x y) (hG : Host G) (hs : s.Primary)
    (hyQ : y ∈ nb G s.right x) :
    t.Primary ∧ t.ReleasableLeft y ∧ nb G t.right y = insert x ((nb G s.right x).erase y) := by
  obtain ⟨r, he, hv, ho, ht⟩ := h.exchange
  have hp := primary_swap (primary_vacate hs h.occupied h.releasable)
  have hr := primary_swap (he.primary hp)
  have hfill := open_fill hG hr hv ho
  have htp : t.Primary := ht.symm ▸ hfill.2.2
  have hn : y ∉ r.swap.left := fun h => Finset.disjoint_left.mp r.swap.sepLeft h hv
  have hval := le_antisymm (hr t) (htp r.swap)
  conv at hval => rhs; rw [ht]
  change alpha G r.swap.left + alpha G r.swap.right + 5 * r.swap.vacancies.card =
    alpha G (insert y r.swap.left) + alpha G r.swap.right + 5 * (r.swap.vacancies.erase y).card at hval
  rw [card_erase_of_mem hv] at hval
  have hpos := card_pos.mpr ⟨y, hv⟩
  have hRel : t.ReleasableLeft y := by
    rw [ht]
    change (alpha G (insert y r.swap.left) : ℤ) - alpha G ((insert y r.swap.left).erase y) = 5
    rw [erase_insert hn]
    omega
  let Q := nb G s.right x
  have hQ : Pack G Q := (releasable_support hG hs h.occupied h.releasable).2.2.2.1
  have hxQ : x ∉ Q := fun h => (mem_nb.mp h).2.ne rfl
  have hsub : insert x (Q.erase y) ⊆ nb G t.right y := by
    rw [h.right_eq]
    refine insert_subset (mem_nb.mpr ⟨mem_insert_self _ _, (mem_nb.mp hyQ).2.symm⟩) ?_
    intro a ha
    exact mem_nb.mpr ⟨mem_insert_of_mem (mem_erase.mpr
      ⟨(mem_erase.mp ha).1, (mem_nb.mp (mem_of_mem_erase ha : a ∈ Q)).1⟩),
      hQ.1 y hyQ a (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm⟩
  have h4 : (nb G t.right y).card = 4 := by rw [ht]; exact hfill.2.1
  exact ⟨htp, hRel, (eq_of_subset_of_card_le hsub (by
    rw [h4, card_insert_of_notMem (fun h => hxQ (mem_of_mem_erase h)),
      card_erase_of_mem hyQ, hQ.2])).symm⟩

private lemma class_through_seven (hG : Host G) {F E : Finset V} (hF : Five G F)
    {x : V} (hx : UniversalIn (G := G) (fiveClass G F) x) (h8 : (fiveClass G F).card = 8)
    (hshape : Clq G (fiveClass G F) ∨ ∃ A T, fiveClass G F = A ∪ T ∧ Core G A T ∧ T.card = 2)
    (hE : Five G E) (hxE : x ∈ E) : fiveClass G F = fiveClass G E := by
  obtain ⟨U, hU, hU7, hUC, hxU⟩ : ∃ U, Clq G U ∧ U.card = 7 ∧ U ⊆ fiveClass G F ∧ x ∈ U := by
    rcases hshape with hC | ⟨A, T, he, hc, hT⟩
    · obtain ⟨U, h1, h2, h3⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hx.1)
        (by simp : ({x} : Finset V).card ≤ 7) (by rw [h8]; decide : 7 ≤ (fiveClass G F).card)
      exact ⟨U, hC.sub h2, h3, h2, h1 (mem_singleton_self _)⟩
    · have hxA : x ∈ A := by
        rcases mem_union.mp (he ▸ hx.1) with hxA | hxT
        · exact hxA
        · have hh : ¬ T ⊆ {x} := fun h => by
            have hle := card_le_card h
            rw [card_singleton] at hle
            have := hc.t2
            omega
          obtain ⟨a, haT, hne⟩ := not_subset.mp hh
          exact False.elim (hc.hT x hxT a haT (hx.2 a (he.symm ▸ mem_union_right _ haT)
            (fun e => hne (e ▸ mem_singleton_self _))))
      obtain ⟨d, hd⟩ := card_pos.mp (show 0 < T.card by have := hc.t2; omega)
      have hdA : d ∉ A := fun h => Finset.disjoint_left.mp hc.disj h hd
      have hbase : 7 ≤ (insert d A).card := by
        rw [card_insert_of_notMem hdA]
        have hsum : A.card + T.card = 8 := by rw [← hc.card, ← he, h8]
        omega
      obtain ⟨U, h1, h2, h3⟩ := exists_subsuperset_card_eq
        (singleton_subset_iff.mpr (mem_insert_of_mem hxA : x ∈ insert d A))
        (by simp : ({x} : Finset V).card ≤ 7) hbase
      have hsub : insert d A ⊆ fiveClass G F := he.symm ▸ insert_subset (mem_union_right _ hd) subset_union_left
      exact ⟨U, (hc.clq_insert hd).sub h2, h3, h2.trans hsub, h1 (mem_singleton_self _)⟩
  exact hG.l210_seven hF hE hU hU7 hUC ⟨x, mem_inter.mpr ⟨hxU, hxE⟩⟩


lemma FirstFamily.l47_required_labels (F : FirstFamily G) (hG : Host G)
    {C D : Finset V} (hpair : F.Paired C D) {s : State G} (hs : s ∈ F.carrier) {z : V}
    (hz : UniversalIn (G := G) (C ∪ D) z) :
    Present (G := G) s.left C ∧ ¬ s.OptionalLeft C ∧ z ∈ C ∧
    Present (G := G) s.right D ∧ ¬ s.swap.OptionalLeft D ∧ z ∈ D ∧
      ∀ (right : Bool) A, Present (G := G) (s.side right) A →
        ¬ (if right then s.swap.OptionalLeft A else s.OptionalLeft A) → z ∈ A →
        A = if right then D else C := by
  have hPair := hpair
  obtain ⟨a, ha, R, x, hxR, y, hyR, hf, hx, hR, hRX, hF, hFC, hKD, hnC, hnD, hnTwin, hU⟩ := hPair
  let Q := nb G a.right x
  have hp := F.primary a ha
  have hxX := hRX hxR
  have hQ : Pack G Q := (releasable_support hG hp hxX hx).2.2.2.1
  have hxQ : x ∉ Q := fun h => (mem_nb.mp h).2.ne rfl
  have hK : Five G (insert x Q) := pack_extend hQ hxQ (fun a ha => (mem_nb.mp ha).2)
  have hPC : Present (G := G) a.left C := ⟨R, hRX, hR, insert y R, hF, subset_insert _ _, hFC⟩
  have hPD : Present (G := G) a.right D := ⟨Q, nb_sub _ _, hQ, insert x Q, hK, subset_insert _ _, hKD⟩
  have hsPC := (F.required a ha s hs false C hnC).mp hPC
  have hsPD := (F.required a ha s hs true D hnD).mp hPD
  have hsNC : ¬ s.OptionalLeft C := fun h => hnC ((F.optional a ha s hs false C).mpr h)
  have hsND : ¬ s.swap.OptionalLeft D := fun h => hnD ((F.optional a ha s hs true D).mpr h)
  have hzCD : z ∈ C ∩ D := by
    rcases F.l47_paired_shape hG hpair with ⟨_, hc, hd, _, _⟩ | ⟨he, _⟩
    · have h := (l42_universal hG hp hf hR hRX hxR hx hyR hF).2
      rw [hFC, hKD] at h
      exact (h hc hd hU z).mp (hU ▸ hz)
    · have h : z ∈ C := by simpa [← he] using hz.1
      exact mem_inter.mpr ⟨h, he ▸ h⟩
  refine ⟨hsPC, hsNC, (mem_inter.mp hzCD).1, hsPD, hsND, (mem_inter.mp hzCD).2, ?_⟩
  intro right A hA hnA hzA
  have carry {b : State G} (hb : b ∈ F.carrier) : Present (G := G) (b.side right) A :=
    (F.required s hs b hb right A hnA).mp hA
  rcases F.l47_paired_shape hG hpair with ⟨hne, hc, hd, hC5, hD5⟩ | ⟨he, hshape⟩
  · obtain ⟨hyQ, _⟩ := l41_extension_class hG hp hf hR hRX hxR hx hyR hF
    have hxy := (mem_nb.mp hyQ).2.ne
    have hxCD : x ∈ C ∩ D := mem_inter.mpr
      ⟨hFC ▸ FiveReach.subset_class .refl hF (mem_insert_of_mem hxR),
        hKD ▸ FiveReach.subset_class .refl hK (mem_insert_self _ _)⟩
    have hyCD : y ∈ C ∩ D := mem_inter.mpr
      ⟨hFC ▸ FiveReach.subset_class .refl hF (mem_insert_self _ _),
        hKD ▸ FiveReach.subset_class .refl hK (mem_insert_of_mem hyQ)⟩
    have hCD2 : (C ∩ D).card = 2 := by
      have hsum := card_union_add_card_inter C D
      rw [hC5, hD5, hU, card_union_of_disjoint (a.sepSides.mono hRX (nb_sub _ _)), hR.2, hQ.2] at hsum
      omega
    have he : {x, y} = C ∩ D := eq_of_subset_of_card_le (insert_subset hxCD (singleton_subset_iff.mpr hyCD))
      (by rw [card_pair hxy, hCD2])
    have hzxy := eq_or_of_mem_pair (he.symm ▸ hzCD)
    obtain ⟨b, hab⟩ := l41_swap_step hG hp hf hR hRX hxR hx hyR hF
    have hb := F.closed ha (FirstStep.swapLeft hab)
    have ⟨hbP, hby, hbQ⟩ := hab.forward.entrant_support hG hp hyQ
    have hfullB := hab.backward.full
    have hyB := hab.backward.occupied
    have hbC := (F.required a ha b hb false C hnC).mp hPC
    have hbRed := support_red hG hbP hyB hby
    have hQ' : LabelledPack (G := G) b.right (nb G b.right y) D := by
      have hK' : insert y (nb G b.right y) = insert x Q := by
        rw [hbQ, insert_comm y x, insert_erase hyQ]
      have hPack := (releasable_support hG hbP hyB hby).2.2.2.1
      exact ⟨nb_sub _ _, hPack, insert x Q, hK, hK' ▸ subset_insert _ _, hKD⟩
    have hxQ' : x ∈ nb G b.right y := hbQ.symm ▸ mem_insert_self _ _
    rcases hzxy with e | e
    · subst z
      cases right
      · exact (labels_of_releasable_occupant hG hp hf hx hPC (carry ha)
          (mem_inter.mpr ⟨hxX, (mem_inter.mp hxCD).1⟩) hzA).symm
      · exact (labels_of_red_occupant (s := b.swap) hG hbRed hQ' hxQ' (carry hb) hzA).symm
    · subst z
      cases right
      · exact (labels_of_releasable_occupant hG hbP hfullB hby hbC (carry hb)
          (mem_inter.mpr ⟨hyB, (mem_inter.mp hyCD).1⟩) hzA).symm
      · exact (labels_of_red_occupant (s := a.swap) hG (support_red hG hp hxX hx)
          ⟨nb_sub _ _, hQ, insert x Q, hK, subset_insert _ _, hKD⟩ hyQ (carry ha) hzA).symm
  · have h8 : C.card = 8 := by
      have h : (C ∪ D).card = 8 := by
        rw [hU, card_union_of_disjoint (a.sepSides.mono hRX (nb_sub _ _)), hR.2, hQ.2]
      simpa [← he] using h
    have hzC : UniversalIn (G := G) C z := by simpa [← he] using hz
    obtain ⟨P, hP, hp, E, hE, hPE, hEA⟩ := hA
    obtain ⟨E', hEE', hE', hzE'⟩ := mem_fiveClass.mp (hEA.symm ▸ hzA)
    have hEq := class_through_seven hG hF (hFC.symm ▸ hzC) (hFC.symm ▸ h8)
      (hFC.symm ▸ hshape) hE' hzE'
    have hh : C = A := hFC.symm.trans (hEq.trans (hEE'.class_eq.symm.trans hEA))
    cases right
    · exact hh.symm
    · exact hh.symm.trans he


end State

end

end BK

namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace State


lemma SpecialPair.exists_split {D K : Finset V} (hG : Host G) (h : SpecialPair G D K) :
    Nonempty (SpecialSplit (G := G) D) := by
  let L := D ∩ K
  let M := D \ L
  have hl : L ⊆ D := inter_subset_left
  refine ⟨BK.State.SpecialSplit.mk (L) (M) (disjoint_sdiff) (?_) (h.commonCard) (?_) (?_)⟩
  · exact union_sdiff_of_subset hl
  · rw [show M = D \ L from rfl, card_sdiff_of_subset hl, h.sixCard, h.commonCard]
  · intro K' h'
    by_cases e : K = K'
    · exact Or.inl (by rw [← e])
    · apply Or.inr
      have hd := h.l212_disjoint hG h' e
      apply eq_of_subset_of_card_le
      · exact fun v hv => mem_sdiff.mpr ⟨(mem_inter.mp hv).1, fun hvL => disjoint_left.mp hd hvL hv⟩
      · rw [h'.commonCard, show M = D \ L from rfl, card_sdiff_of_subset hl,
          h.sixCard, h.commonCard]



private lemma adj_opposite_blocks_release {s : State G} (hG : Host G) (hs : s.Primary)
    {x y : V} (hx : x ∈ s.left) (hy : y ∈ s.right) (hxy : G.Adj x y)
    (hn : ¬ ∃ K, Five G K ∧ x ∈ K ∧ y ∈ K) : ¬ s.ReleasableLeft x := by
  intro hr
  have hpack := (releasable_support hG hs hx hr).2.2.2.1
  have hK := pack_extend hpack (fun h => (mem_nb.mp h).2.ne rfl) (fun _ ha => (mem_nb.mp ha).2)
  exact hn ⟨_, hK, mem_insert_self _ _, mem_insert_of_mem (mem_nb.mpr ⟨hy, hxy⟩)⟩

/-- Holding a marked edge across the two sides prevents either end from being releasable. -/
lemma MarkMatching.not_releasable (M : MarkMatching G) {s : State G} (hG : Host G)
    (hs : s.Primary) (hM : Holds M.marks s) (right : Bool) {v : V} (hv : v ∈ M.marks right) :
    ¬ (s.orient right).ReleasableLeft v := by
  cases right with
  | false =>
    obtain ⟨e, he, rfl⟩ := mem_image.mp hv
    exact adj_opposite_blocks_release hG hs (hM false (mem_image_of_mem _ he))
      (hM true (mem_image_of_mem _ he)) (M.adj e he) (M.no_five e he)
  | true =>
    obtain ⟨e, he, rfl⟩ := mem_image.mp hv
    exact adj_opposite_blocks_release hG (primary_swap hs) (hM true (mem_image_of_mem _ he))
      (hM false (mem_image_of_mem _ he)) (M.adj e he).symm
      (fun ⟨K, hK, hy, hx⟩ => M.no_five e he ⟨K, hK, hx, hy⟩)



private lemma FirstFamily.in_swapped (F : FirstFamily G) {s : State G} (hs : s ∈ F.carrier) :
    s.swap ∈ F.swap.carrier := by
  change s.swap.swap ∈ F.carrier
  rwa [swap_involutive]



lemma FirstFamily.paired_index_required_labels (F : FirstFamily G) (hG : Host G)
    {C D : Finset V} (hp : F.PairedIndex C D) {s : State G} (hs : s ∈ F.carrier)
    {v : V} (hv : UniversalIn (G := G) (C ∪ D) v) :
    Present (G := G) s.left C ∧ ¬ s.OptionalLeft C ∧ v ∈ C ∧
    Present (G := G) s.right D ∧ ¬ s.swap.OptionalLeft D ∧ v ∈ D ∧
      ∀ (right : Bool) A, Present (G := G) (s.side right) A →
        ¬ (if right then s.swap.OptionalLeft A else s.OptionalLeft A) → v ∈ A →
        A = if right then D else C := by
  rcases hp with hp | hp
  · exact F.l47_required_labels hG hp hs hv
  · obtain ⟨hD, hnD, hvD, hC, hnC, hvC, hsole⟩ :=
      F.swap.l47_required_labels hG hp (F.in_swapped hs) (union_comm C D ▸ hv)
    refine ⟨hC, by simpa only [swap_involutive] using hnC, hvC, hD, hnD, hvD, ?_⟩
    intro right A hA hnA hvA
    cases right
    · exact hsole true A hA (by simpa [swap_involutive] using hnA) hvA
    · exact hsole false A hA hnA hvA



lemma SpecialSplit.exists_choices (hG : Host G) :
    ∃ (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D)),
      ∀ D, (split D).isSome ↔ ∃ K, SpecialPair G D K := by
  have hex (D : Finset V) : ∃ p : Option (SpecialSplit (G := G) D),
      p.isSome ↔ ∃ K, SpecialPair G D K := by
    by_cases h : ∃ K, SpecialPair G D K
    · obtain ⟨K, hK⟩ := h
      obtain ⟨p⟩ := SpecialPair.exists_split hG hK
      exact ⟨some p, iff_of_true rfl ⟨K,hK⟩⟩
    · exact ⟨none, iff_of_false (by simp) h⟩
  choose pick hp using hex
  exact ⟨pick,hp⟩

def chooseMarkIndex (F : FirstFamily G)
    (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D)) (v : V) : MarkIndex V :=
  if h : ∃ k, ValidMarkIndex F split v k then Classical.choose h else MarkIndex.paired ∅ ∅

lemma chooseMarkIndex_valid (F : FirstFamily G)
    (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D)) {v : V}
    (h : ∃ k, ValidMarkIndex F split v k) : ValidMarkIndex F split v (chooseMarkIndex F split v) := by
  unfold chooseMarkIndex
  rw [dif_pos h]
  exact Classical.choose_spec h

def MarkIndexing.ofIndexed (F : FirstFamily G) (M : MarkMatching G)
    (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D))
    (hs : ∀ D, (split D).isSome ↔ ∃ K, SpecialPair G D K)
    (hi : ∀ v ∈ M.marks false ∪ M.marks true, ∃ k, ValidMarkIndex F split v k) :
    MarkIndexing F M :=
  (BK.State.MarkIndexing.mk (split) (hs) (chooseMarkIndex F split) (fun v hv => chooseMarkIndex_valid F split (hi v hv)))



/-- A universal paired member is not one of the anchored tips. -/
lemma FirstFamily.paired_not_anchor (F : FirstFamily G) (hG : Host G)
    {H : Bool → Finset V} (ha : F.Anchors H) {s : State G} (hs : s ∈ F.carrier)
    {C D : Finset V} (hp : F.PairedIndex C D) (right : Bool) {x : V}
    (hx : UniversalIn (G := G) (C ∪ D) x) : x ∉ H right := by
  intro hm
  obtain ⟨A, T, he, hc, hxT, _⟩ := ha.tip right x hm
  have hActive := ha.active right x hm
  have hpA : Present (G := G) (s.side right) (ha.label right x) :=
    ⟨_, F.l44_active_pack hG hs hActive⟩
  have hno : ¬ (if right then s.swap.OptionalLeft (ha.label right x) else s.OptionalLeft (ha.label right x)) := by
    obtain ⟨t, ht, v, hv, hi, _⟩ := hActive
    have e := F.optional s hs t ht right (ha.label right x)
    intro ho
    have htO := e.mp ho
    cases right
    · exact optional_not_incident hG hv htO hi
    · exact optional_not_incident hG (s := t.swap) hv htO hi
  obtain ⟨_, _, _, _, _, _, hlabels⟩ := F.paired_index_required_labels hG hp hs hx
  change ha.label right x = A ∪ T at he
  have es := hlabels right (ha.label right x) hpA hno (he.symm ▸ mem_union_right _ hxT)
  have hsub : ha.label right x ⊆ C ∪ D := by
    rw [es]
    cases right
    · exact subset_union_left
    · exact subset_union_right
  obtain ⟨y, hy, hyx⟩ := not_subset.mp (show ¬ T ⊆ {x} from fun h => by
    have hcard := card_le_card h
    rw [card_singleton] at hcard
    have := hc.t2
    omega)
  exact hc.hT x hxT y hy (hx.2 y (hsub (he.symm ▸ mem_union_right _ hy))
    (fun e => hyx (mem_singleton.mpr e)))


lemma trail_extension_score {n m : ℕ} (h : m ≤ n) : 3 ^ n + 3 ^ m < 3 ^ (n + 1) := by
  have hle : (3 : ℕ) ^ m ≤ 3 ^ n := Nat.pow_le_pow_right (by decide) h
  have hp : (0 : ℕ) < 3 ^ n := pow_pos (by decide) _
  rw [pow_succ]
  omega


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

private lemma IndexWalk.append {index : V → I} {a b c : I} {es fs : List (V × V)}
    (h : IndexWalk index a b es) (hf : IndexWalk index b c fs) :
    IndexWalk index a c (es ++ fs) := by
  induction h with
  | nil => exact hf
  | cons _ ih => exact .cons (ih hf)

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

private def indicator (k a : I) : ℤ := if a = k then 1 else 0

private lemma IndexWalk.flow {index : V → I} {a b : I} {es : List (V × V)}
    (h : IndexWalk index a b es) (hn : es.Nodup) (k : I) :
    ∑ e ∈ es.toFinset, (indicator k (index e.1) - indicator k (index e.2)) =
      indicator k a - indicator k b := by
  induction h with
  | nil => simp
  | @cons e b es h ih =>
    rw [List.toFinset_cons, sum_insert (by simpa using (List.nodup_cons.mp hn).1),
      ih (List.nodup_cons.mp hn).2]
    omega

private lemma IndexTrail.flow {index : V → I} {p : IndexTrail V I}
    (hp : p.Valid index) (k : I) :
    ∑ e ∈ p.edges, (indicator k (index e.1) - indicator k (index e.2)) =
      indicator k p.start - indicator k p.finish := by
  obtain ⟨_, es, hn, he, hw⟩ := hp
  exact he ▸ hw.flow hn k

private lemma IndexTrail.flow_zero {p : IndexTrail V I} {k : I} (hk : k ∉ p.ends) :
    indicator k p.start - indicator k p.finish = 0 := by
  by_cases h : p.start = p.finish
  · rw [h, sub_self]
  · have h' : k ≠ p.start ∧ k ≠ p.finish := by simpa [IndexTrail.ends, h] using hk
    simp [indicator, Ne.symm h'.1, Ne.symm h'.2]

private lemma TrailPartition.flow_bounds {index : V → I} {T : Finset (IndexTrail V I)}
    (hT : TrailPartition index T) (k : I) :
    let d := ∑ e ∈ T.biUnion IndexTrail.edges,
      (indicator k (index e.1) - indicator k (index e.2));
    -1 ≤ d ∧ d ≤ 1 := by
  rw [sum_biUnion hT.2.1]
  rw [show (∑ p ∈ T, ∑ e ∈ p.edges,
    (indicator k (index e.1) - indicator k (index e.2))) =
    ∑ p ∈ T, (indicator k p.start - indicator k p.finish) from
      sum_congr rfl fun p hp => IndexTrail.flow (hT.1 p hp) k]
  by_cases hh : ∃ p ∈ T, k ∈ p.ends
  · obtain ⟨p, hp, hk⟩ := hh
    rw [← sum_erase_add _ _ hp]
    have hz : ∑ q ∈ T.erase p, (indicator k q.start - indicator k q.finish) = 0 := by
      apply sum_eq_zero
      intro q hq
      obtain ⟨hne, hq⟩ := mem_erase.mp hq
      exact IndexTrail.flow_zero fun hkq => disjoint_left.mp
        (hT.2.2 (show q ∈ (T : Set _) from hq) (show p ∈ (T : Set _) from hp) hne) hkq hk
    rw [hz, zero_add]
    unfold indicator
    split <;> split <;> decide
  · push Not at hh
    rw [sum_eq_zero fun p hp => IndexTrail.flow_zero (hh p hp)]
    decide

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Distinct open endpoints imply the matching balance condition (7). -/
lemma TrailPartition.balanced {M : MarkMatching G} {index : V → I}
    {T : Finset (IndexTrail V I)} (hT : TrailPartition index T)
    (he : T.biUnion IndexTrail.edges = M.edges) : M.Balanced index := by
  intro k
  have measure (f : (V × V) → V) (hf : Set.InjOn f (M.edges : Set (V × V))) :
      ∑ e ∈ M.edges, indicator k (index (f e)) =
        (((M.edges.image f).filter (fun v => index v = k)).card : ℤ) := by
    rw [← sum_image (f := fun v => indicator k (index v)) (fun a ha b hb h => hf ha hb h)]
    simp [indicator, sum_boole]
  have h := hT.flow_bounds k
  rw [he, sum_sub_distrib, measure Prod.fst M.left_unique, measure Prod.snd M.right_unique] at h
  change ((M.marks false).filter (fun v => index v = k)).card ≤
      ((M.marks true).filter (fun v => index v = k)).card + 1 ∧
    ((M.marks true).filter (fun v => index v = k)).card ≤
      ((M.marks false).filter (fun v => index v = k)).card + 1
  simp only [MarkMatching.marks, Bool.false_eq_true, if_false, if_true]
  exact ⟨by omega, by omega⟩


section Splice

variable {index : V → I}

private lemma IndexTrail.end_subset (p : IndexTrail V I) : p.ends ⊆ {p.start, p.finish} := by
  unfold IndexTrail.ends
  split
  · exact empty_subset _
  · exact Subset.rfl

private lemma IndexTrail.append_arc {p : IndexTrail V I} (hp : p.Valid index)
    {e : V × V} (hfresh : e ∉ p.edges) (he : p.finish = index e.1) :
    (⟨insert e p.edges, p.start, index e.2⟩ : IndexTrail V I).Valid index := by
  obtain ⟨_, es, hn, hs, hw⟩ := hp
  refine ⟨insert_nonempty _ _, es ++ [e], ?_, by simp [hs, union_comm], ?_⟩
  · rw [List.nodup_append]
    refine ⟨hn, by simp, ?_⟩
    intro a ha b hb hab
    have hae := hab.trans (List.mem_singleton.mp hb)
    exact hfresh (hae ▸ (hs ▸ List.mem_toFinset.mpr ha))
  · exact hw.append (he ▸ IndexWalk.cons (.nil _))

private lemma IndexTrail.prepend_arc {p : IndexTrail V I} (hp : p.Valid index)
    {e : V × V} (hfresh : e ∉ p.edges) (he : p.start = index e.2) :
    (⟨insert e p.edges, index e.1, p.finish⟩ : IndexTrail V I).Valid index := by
  obtain ⟨_, es, hn, hs, hw⟩ := hp
  exact ⟨insert_nonempty _ _, e :: es, List.nodup_cons.mpr
    ⟨fun h => hfresh (hs ▸ List.mem_toFinset.mpr h), hn⟩, by simp [hs], .cons (he ▸ hw)⟩


private lemma IndexTrail.extend {p : IndexTrail V I} (hp : p.Valid index) {e : V × V}
    (hf : e ∉ p.edges) (hfr : e.swap ∉ p.edges)
    (hit : index e.1 ∈ p.ends ∨ index e.2 ∈ p.ends) :
    ∃ f ∈ ({e, e.swap} : Finset (V × V)), ∃ q : IndexTrail V I,
      q.Valid index ∧ q.edges = insert f p.edges ∧
      q.ends ⊆ p.ends ∪ {index e.1, index e.2} := by
  have hopen : p.start ≠ p.finish := by
    intro he
    simp [IndexTrail.ends, he] at hit
  have extendAt (a : V × V) (ha : a ∉ p.edges) (hrev : a.swap ∉ p.edges)
      (hh : index a.1 ∈ p.ends) :
      ∃ f ∈ ({a, a.swap} : Finset (V × V)), ∃ q : IndexTrail V I,
        q.Valid index ∧ q.edges = insert f p.edges ∧
        q.ends ⊆ p.ends ∪ {index a.1, index a.2} := by
    have hs := p.end_subset hh
    rcases mem_insert.mp hs with h | h
    · let q : IndexTrail V I := ⟨insert a.swap p.edges, index a.2, p.finish⟩
      refine ⟨a.swap, by simp, q, IndexTrail.prepend_arc hp hrev h.symm, rfl, q.end_subset.trans ?_⟩
      simp [q, IndexTrail.ends, hopen, insert_subset_iff]
    · have he := mem_singleton.mp h
      let q : IndexTrail V I := ⟨insert a p.edges, p.start, index a.2⟩
      refine ⟨a, by simp, q, IndexTrail.append_arc hp ha he.symm, rfl, q.end_subset.trans ?_⟩
      simp [q, IndexTrail.ends, hopen, insert_subset_iff]
  rcases hit with h | h
  · exact extendAt e hf hfr h
  · obtain ⟨f, hf', q, hq, hqe, hqs⟩ := extendAt e.swap hfr (by simpa using hf) h
    refine ⟨f, ?_, q, hq, hqe, ?_⟩
    · simpa [pair_comm] using hf'
    · simpa [pair_comm] using hqs


lemma TrailPartition.splice {T : Finset (IndexTrail V I)} (hT : TrailPartition index T)
    (e : V × V) (hf : e ∉ T.biUnion IndexTrail.edges)
    (hfr : e.swap ∉ T.biUnion IndexTrail.edges) :
    ∃ f ∈ ({e, e.swap} : Finset (V × V)), ∃ U : Finset (IndexTrail V I),
      TrailPartition index U ∧
      f ∈ U.biUnion IndexTrail.edges ∧
      U.biUnion IndexTrail.edges ⊆ insert f (T.biUnion IndexTrail.edges) ∧
      trailScore T < trailScore U := by
  let hits (p : IndexTrail V I) := index e.1 ∈ p.ends ∨ index e.2 ∈ p.ends
  let A := T.filter hits
  let K := T.filter fun p => ¬ hits p
  have hK : K ⊆ T := filter_subset _ _
  have hA : A ⊆ T := filter_subset _ _
  have hpart : trailScore T = trailScore A + trailScore K := by
    exact (sum_filter_add_sum_filter_not T hits IndexTrail.score).symm
  have fresh {f : V × V} (hm : f ∈ ({e, e.swap} : Finset (V × V))) :
      f ∉ T.biUnion IndexTrail.edges := by
    rcases mem_insert.mp hm with he | he
    · exact he.symm ▸ hf
    · exact (mem_singleton.mp he).symm ▸ hfr
  have install {f : V × V} (hf' : f ∈ ({e, e.swap} : Finset (V × V)))
      {q : IndexTrail V I} (hq : q.Valid index) (heq : f ∈ q.edges)
      (hsub : q.edges ⊆ insert f (T.biUnion IndexTrail.edges))
      (hedges : ∀ r ∈ K, Disjoint q.edges r.edges)
      (hends : ∀ r ∈ K, Disjoint q.ends r.ends)
      (hscore : trailScore A < q.score) :
      ∃ U : Finset (IndexTrail V I), TrailPartition index U ∧
        f ∈ U.biUnion IndexTrail.edges ∧
        U.biUnion IndexTrail.edges ⊆ insert f (T.biUnion IndexTrail.edges) ∧
        trailScore T < trailScore U := by
    have hn : q ∉ K := fun h => fresh hf' (mem_biUnion.mpr ⟨q, hK h, heq⟩)
    refine ⟨insert q K, ⟨?_, ?_, ?_⟩, mem_biUnion.mpr ⟨q, mem_insert_self _ _, heq⟩, ?_, ?_⟩
    · intro r hr
      exact (mem_insert.mp hr).elim (fun h => h.symm ▸ hq) (fun h => hT.1 r (hK h))
    · intro r hr s hs hne
      change r ∈ insert q K at hr
      change s ∈ insert q K at hs
      rcases mem_insert.mp hr with he | hrK
      · subst r
        exact hedges _ ((mem_insert.mp hs).resolve_left hne.symm)
      · rcases mem_insert.mp hs with he | hsK
        · subst s
          exact (hedges _ hrK).symm
        · exact hT.2.1 (hK hrK) (hK hsK) hne
    · intro r hr s hs hne
      change r ∈ insert q K at hr
      change s ∈ insert q K at hs
      rcases mem_insert.mp hr with he | hrK
      · subst r
        exact hends _ ((mem_insert.mp hs).resolve_left hne.symm)
      · rcases mem_insert.mp hs with he | hsK
        · subst s
          exact (hends _ hrK).symm
        · exact hT.2.2 (hK hrK) (hK hsK) hne
    · intro z hz
      obtain ⟨r, hr, hze⟩ := mem_biUnion.mp hz
      rcases mem_insert.mp hr with he | hrK
      · subst r
        exact hsub hze
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨r, hK hrK, hze⟩)
    · rw [hpart]
      change trailScore A + trailScore K < ∑ p ∈ insert q K, p.score
      rw [sum_insert hn]
      exact Nat.add_lt_add_right hscore _
  have avoid {r : IndexTrail V I} (hr : r ∈ K) :
      Disjoint ({index e.1, index e.2} : Finset I) r.ends := by
    have hh := (mem_filter.mp hr).2
    exact disjoint_left.mpr fun _ hj hr' => hh ((mem_insert.mp hj).elim
      (fun eq => Or.inl (eq ▸ hr')) (fun eq => Or.inr (mem_singleton.mp eq ▸ hr')))
  by_cases ha : A.Nonempty
  · obtain ⟨p, hp, hmax⟩ := A.exists_max_image (fun p => p.edges.card) ha
    have hpt := hA hp
    have hhit := (mem_filter.mp hp).2
    obtain ⟨f, hfe, q, hq, hqe, hqs⟩ := IndexTrail.extend (hT.1 p hpt)
      (fun h => hf (mem_biUnion.mpr ⟨p, hpt, h⟩))
      (fun h => hfr (mem_biUnion.mpr ⟨p, hpt, h⟩)) hhit
    have hd {r : IndexTrail V I} (hr : r ∈ K) : p ≠ r :=
      fun eq => (mem_filter.mp hr).2 (eq ▸ hhit)
    have hscore : trailScore A < q.score := by
      have one_end (j k : I) (hj : j ∈ p.ends)
          (hh : ∀ r ∈ A, j ∈ r.ends ∨ k ∈ r.ends) : (A.erase p).card ≤ 1 := by
        have uses_other {r : IndexTrail V I} (hr : r ∈ A.erase p) : k ∈ r.ends := by
          obtain ⟨hne, hrA⟩ := mem_erase.mp hr
          exact (hh r hrA).resolve_left fun h => disjoint_left.mp
            (hT.2.2 (hA hrA) hpt hne) h hj
        apply card_le_one.mpr
        intro r hr s hs
        by_contra hn
        exact disjoint_left.mp (hT.2.2 (hA (mem_of_mem_erase hr))
          (hA (mem_of_mem_erase hs)) hn) (uses_other hr) (uses_other hs)
      have h1 : (A.erase p).card ≤ 1 := by
        rcases hhit with h | h
        · exact one_end _ _ h (fun r hr => (mem_filter.mp hr).2)
        · exact one_end _ _ h (fun r hr => (mem_filter.mp hr).2.symm)
      have hle : ∑ r ∈ A.erase p, r.score ≤ p.score := by
        calc
          _ ≤ ∑ _r ∈ A.erase p, p.score := sum_le_sum fun r hr =>
            Nat.pow_le_pow_right (by decide) (hmax r (mem_of_mem_erase hr))
          _ ≤ _ := by simpa using Nat.mul_le_mul_right p.score h1
      have hn : f ∉ p.edges := fun h => fresh hfe (mem_biUnion.mpr ⟨p,hpt,h⟩)
      rw [trailScore, ← sum_erase_add _ _ hp]
      change _ + p.score < 3 ^ q.edges.card
      rw [hqe, card_insert_of_notMem hn]
      exact (Nat.add_le_add_right hle p.score).trans_lt (trail_extension_score le_rfl)
    refine ⟨f, hfe, install hfe hq (hqe.symm ▸ mem_insert_self _ _) ?_ ?_ ?_ hscore⟩
    · rw [hqe]
      exact insert_subset_insert _ (subset_biUnion_of_mem _ hpt)
    · intro r hr
      rw [hqe, disjoint_insert_left]
      exact ⟨fun hz => fresh hfe (mem_biUnion.mpr ⟨r,hK hr,hz⟩), hT.2.1 hpt (hK hr) (hd hr)⟩
    · intro r hr
      exact (disjoint_union_left.mpr ⟨hT.2.2 hpt (hK hr) (hd hr), avoid hr⟩).mono_left hqs
  · let q : IndexTrail V I := ⟨{e}, index e.1, index e.2⟩
    have hq : q.Valid index := ⟨by simp [q], [e], by simp, by simp [q],
      IndexWalk.cons (.nil _)⟩
    refine ⟨e, mem_insert_self _ _, install (mem_insert_self _ _) hq (mem_singleton_self _) ?_ ?_ ?_ ?_⟩
    · exact singleton_subset_iff.mpr (mem_insert_self _ _)
    · intro r hr
      exact disjoint_singleton_left.mpr fun h => hf (mem_biUnion.mpr ⟨r,hK hr,h⟩)
    · exact fun r hr => (avoid hr).mono_left q.end_subset
    · rw [not_nonempty_iff_eq_empty.mp ha, trailScore, sum_empty]
      exact pow_pos (by decide) _

end Splice


private lemma MarkMatching.edge_avoids {M : MarkMatching G} {e : V × V}
    (h₁ : e.1 ∉ M.marks false) : e ∉ M.edges :=
  fun h => h₁ (mem_image_of_mem _ h)

private def MarkMatching.insertSubset (M : MarkMatching G) (e : V × V)
    (E : Finset (V × V)) (hE : E ⊆ insert e M.edges)
    (h₁ : e.1 ∉ M.marks false) (h₂ : e.2 ∉ M.marks true)
    (ha : G.Adj e.1 e.2) (hn : ¬ ∃ K, Five G K ∧ e.1 ∈ K ∧ e.2 ∈ K) :
    MarkMatching G := by
  refine MarkMatching.mk E ?_ ?_ ?_ ?_
  ·
    have inj (f : V × V → V) (hf : Set.InjOn f (M.edges : Set _))
        (hn : f e ∉ M.edges.image f) : Set.InjOn f (E : Set _) := by
      intro a ha b hb hab
      rcases mem_insert.mp (hE ha) with rfl | ha'
      · exact ((mem_insert.mp (hE hb)).resolve_right fun hb' =>
          hn (hab.symm ▸ mem_image_of_mem f hb')).symm
      · rcases mem_insert.mp (hE hb) with rfl | hb'
        · exact False.elim (hn (hab ▸ mem_image_of_mem f ha'))
        · exact hf ha' hb' hab
    exact inj _ M.left_unique h₁
  ·
    intro a ha b hb hab
    rcases mem_insert.mp (hE ha) with rfl | ha'
    · exact ((mem_insert.mp (hE hb)).resolve_right fun hb' =>
        h₂ (hab.symm ▸ mem_image_of_mem Prod.snd hb')).symm
    · rcases mem_insert.mp (hE hb) with rfl | hb'
      · exact False.elim (h₂ (hab ▸ mem_image_of_mem Prod.snd ha'))
      · exact M.right_unique ha' hb' hab
  · exact fun a hm => (mem_insert.mp (hE hm)).elim (fun h => h.symm ▸ ha) (M.adj a)
  · exact fun a hm => (mem_insert.mp (hE hm)).elim (fun h => h.symm ▸ hn) (M.no_five a)

private lemma MarkMatching.marks_of_insert_subset {M M' : MarkMatching G} {e : V × V}
    (hE : M'.edges ⊆ insert e M.edges) (b : Bool) :
    M'.marks b ⊆ insert (if b then e.2 else e.1) (M.marks b) := by
  intro v hv
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hv
  rcases mem_insert.mp (hE ha) with h | h
  · subst a
    cases b <;> exact mem_insert_self _ _
  · exact mem_insert_of_mem (mem_image_of_mem _ h)

private lemma MarkMatching.end_marked {M : MarkMatching G} {e : V × V}
    (he : e ∈ M.edges) (b : Bool) : (if b then e.2 else e.1) ∈ M.marks b := by
  cases b <;> exact mem_image_of_mem _ he

private lemma FirstFamily.valid_index_not_anchor (F : FirstFamily G) (hG : Host G)
    {H : Bool → Finset V} (ha : F.Anchors H) {s : State G} (hs : s ∈ F.carrier)
    {split : ∀ D : Finset V, Option (SpecialSplit (G := G) D)} {x : V}
    {i : MarkIndex V} (hi : ValidMarkIndex F split x i) (b : Bool) : x ∉ H b := by
  cases i with
  | paired C D => exact F.paired_not_anchor hG ha hs hi.1 b hi.2
  | required i slot =>
    intro hm
    obtain ⟨A,T,he,hcore,hxT,_⟩ := ha.tip b x hm
    have hA := ha.active b x hm
    have hno : ¬ (if b then s.swap.OptionalLeft (ha.label b x) else s.OptionalLeft (ha.label b x)) := by
      intro ho
      obtain ⟨t, ht, v, hv, hI, _⟩ := hA
      have hh := (F.optional s hs t ht b _).mp ho
      cases b
      · exact optional_not_incident hG hv hh hI
      · exact optional_not_incident hG (s := t.swap) hv hh hI
    change ha.label b x = A ∪ T at he
    have eq := (hi.1 s hs).2.2 (b,ha.label b x)
      ⟨⟨_,F.l44_active_pack hG hs hA⟩,hno⟩ (he.symm ▸ mem_union_right _ hxT)
    have hD : i.2 = A ∪ T := (congrArg Prod.snd eq).symm.trans he
    obtain ⟨z, hz, hn⟩ := not_subset.mp (show ¬ T ⊆ {x} from fun h => by
      have hc := card_le_card h
      rw [card_singleton] at hc
      have := hcore.t2
      omega)
    exact hcore.hT x hxT z hz (hi.2.1.2 z (hD.symm ▸ mem_union_right _ hz)
      (fun eq => hn (mem_singleton.mpr eq)))

private lemma MarkMatching.releasable_unmarked (M : MarkMatching G) {s : State G}
    (hG : Host G) (hs : s.Primary) (hM : Holds M.marks s)
    (b : Bool) {v : V} (hv : v ∈ (s.orient b).left)
    (hr : (s.orient b).ReleasableLeft v) : v ∉ M.marks false ∪ M.marks true := by
  have hd := s.sepSides
  have hv' := orient_left s b ▸ hv
  intro hm
  rcases mem_union.mp hm with hm | hm
  · cases b
    · exact M.not_releasable hG hs hM false hm hr
    · exact disjoint_left.mp hd (hM false hm) hv'
  · cases b
    · exact disjoint_left.mp hd hv' (hM true hm)
    · exact M.not_releasable hG hs hM true hm hr



private lemma MarkedReach.toHeld {H : Bool → Finset V} {M : MarkMatching G}
    {s t : State G} (h : MarkedReach H M s t) : HeldReach H s t := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨h.1,h.2.1⟩

private lemma MarkedReach.holds {H : Bool → Finset V} {M : MarkMatching G} {s t : State G}
    (h : MarkedReach H M s t) (hH : Holds H s) (hM : Holds M.marks s) :
    Holds H t ∧ Holds M.marks t := by
  induction h with
  | refl => exact ⟨hH,hM⟩
  | tail _ h _ => exact h.2



private lemma maximalTrailPartition_no_insert
    {F : FirstFamily G} {M : MarkMatching G} {H : Bool → Finset V} {root : State G}
    (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D))
    (hsplit : ∀ D, (split D).isSome ↔ ∃ K, SpecialPair G D K)
    {T : Finset (IndexTrail V (MarkIndex V))}
    (hT : TrailPartition (chooseMarkIndex F split) T)
    (hEq : T.biUnion IndexTrail.edges = M.edges)
    (old_index : ∀ v ∈ M.marks false ∪ M.marks true, ValidMarkIndex F split v (chooseMarkIndex F split v))
    (old_disjoint : Disjoint (M.marks false ∪ M.marks true) (H false ∪ H true))
    (hmax : ∀ U : Finset (IndexTrail V (MarkIndex V)),
      (∃ (M' : MarkMatching G) (J : MarkIndexing F M'), J.split = split ∧ J.index = chooseMarkIndex F split ∧
        J.Admissible H root ∧ TrailPartition J.index U ∧ U.biUnion IndexTrail.edges = M'.edges) →
      trailScore U ≤ trailScore T)
    {x y : V} (hxM : x ∉ M.marks false ∪ M.marks true) (hyM : y ∉ M.marks false ∪ M.marks true)
    (hxH : x ∉ H false ∪ H true) (hyH : y ∉ H false ∪ H true)
    (hxI : ∃ k, ValidMarkIndex F split x k) (hyI : ∃ k, ValidMarkIndex F split y k)
    (ha : G.Adj x y) (hn : ¬ ∃ K, Five G K ∧ x ∈ K ∧ y ∈ K)
    (insert_admissible : ∀ (M' : MarkMatching G) (J : MarkIndexing F M') (b : Bool),
      M'.Balanced J.index →
      x ∈ M'.marks b → y ∈ M'.marks (!b) →
      M'.marks b ⊆ insert x (M.marks b) → M'.marks (!b) ⊆ insert y (M.marks (!b)) →
      Disjoint (M'.marks false ∪ M'.marks true) (H false ∪ H true) → J.Admissible H root) :
    False := by
  have freshL {v : V} (h : v ∉ M.marks false ∪ M.marks true) : v ∉ M.marks false :=
    fun hm => h (mem_union_left _ hm)
  have freshR {v : V} (h : v ∉ M.marks false ∪ M.marks true) : v ∉ M.marks true :=
    fun hm => h (mem_union_right _ hm)
  obtain ⟨e, he, U, hU, heU, hsub, hscore⟩ := hT.splice (x,y)
    (hEq.symm ▸ M.edge_avoids (freshL hxM)) (hEq.symm ▸ M.edge_avoids (freshL hyM))
  rw [hEq] at hsub
  have build (e : V × V) (heU : e ∈ U.biUnion IndexTrail.edges)
      (hsub : U.biUnion IndexTrail.edges ⊆ insert e M.edges)
      (hf₁ : e.1 ∉ M.marks false ∪ M.marks true) (hf₂ : e.2 ∉ M.marks false ∪ M.marks true)
      (hh₁ : e.1 ∉ H false ∪ H true) (hh₂ : e.2 ∉ H false ∪ H true)
      (hi₁ : ∃ k, ValidMarkIndex F split e.1 k) (hi₂ : ∃ k, ValidMarkIndex F split e.2 k)
      (hadj : G.Adj e.1 e.2) (hfive : ¬ ∃ K, Five G K ∧ e.1 ∈ K ∧ e.2 ∈ K)
      (admissible : ∀ (M' : MarkMatching G) (J : MarkIndexing F M'), M'.Balanced J.index →
        e.1 ∈ M'.marks false → e.2 ∈ M'.marks true →
        M'.marks false ⊆ insert e.1 (M.marks false) → M'.marks true ⊆ insert e.2 (M.marks true) →
        Disjoint (M'.marks false ∪ M'.marks true) (H false ∪ H true) → J.Admissible H root) :
      False := by
    let M' := M.insertSubset e _ hsub (freshL hf₁) (freshR hf₂) hadj hfive
    have hleft := MarkMatching.marks_of_insert_subset (M' := M') hsub false
    have hright := MarkMatching.marks_of_insert_subset (M' := M') hsub true
    have old {v : V} (hv : v ∈ M.marks false ∪ M.marks true) : ∃ k, ValidMarkIndex F split v k := by
      exact ⟨_, old_index v hv⟩
    have cover {v : V} (hv : v ∈ M'.marks false ∪ M'.marks true) :
        v = e.1 ∨ v = e.2 ∨ v ∈ M.marks false ∪ M.marks true := by
      rcases mem_union.mp hv with hv | hv
      · exact (mem_insert.mp (hleft hv)).elim Or.inl (fun h => Or.inr (Or.inr (mem_union_left _ h)))
      · exact (mem_insert.mp (hright hv)).elim (fun h => Or.inr (Or.inl h))
          (fun h => Or.inr (Or.inr (mem_union_right _ h)))
    let J := MarkIndexing.ofIndexed F M' split hsplit (fun v hv => by
      rcases cover hv with h | h | h
      · exact h.symm ▸ hi₁
      · exact h.symm ▸ hi₂
      · exact old h)
    have hd : Disjoint (M'.marks false ∪ M'.marks true) (H false ∪ H true) :=
      disjoint_left.mpr fun v hv hm => (cover hv).elim (fun h => hh₁ (h ▸ hm))
        (fun h => h.elim (fun h => hh₂ (h ▸ hm)) (fun h => disjoint_left.mp old_disjoint h hm))
    have had := admissible M' J (hU.balanced rfl) (M'.end_marked heU false) (M'.end_marked heU true)
      hleft hright hd
    exact (not_lt_of_ge (hmax U ⟨M',J,rfl,rfl,had,hU,rfl⟩)) hscore
  rcases mem_insert.mp he with hf | hf
  · subst e
    exact build (x,y) heU hsub hxM hyM hxH hyH hxI hyI ha hn
      (fun M' J hb hx hy hl hr hd => insert_admissible M' J false hb hx hy hl hr hd)
  · have hf' : e = (y,x) := mem_singleton.mp hf
    subst e
    exact build (y,x) heU hsub hyM hxM hyH hxH hyI hxI ha.symm
      (fun ⟨K,hK,hy,hx⟩ => hn ⟨K,hK,hx,hy⟩)
      (fun M' J hb hy hx hr hl hd => insert_admissible M' J true hb hx hy hl hr hd)


private lemma FirstFamily.mem_swap_carrier (F : FirstFamily G) {s : State G} (hs : s ∈ F.carrier) :
    s.swap ∈ F.swap.carrier := by
  change s.swap.swap ∈ F.carrier
  have h : s.swap.swap = s := by cases s; rfl
  rwa [h]


section Balance

end Balance

end

end BK.State

namespace BK.State
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]


private lemma l54_releasable_with_optional {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (universalPairedIndex : (∀ {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) {C D : Finset V}, F.PairedIndex C D →
    ∀ {v : V}, UniversalIn (G := G) (C ∪ D) v →
    v ∈ M.marks false ∪ M.marks true → I.index v = MarkIndex.paired C D)) (separateReleasables : (∀ {s : State G}, s.Primary → s.vacancies = ∅ →
    ∀ {x z}, x ∈ s.left → z ∈ s.left → s.ReleasableLeft x → s.ReleasableLeft z →
    nb G s.right x ≠ nb G s.right z → ¬ ∃ K, Five G K ∧ x ∈ K ∧ z ∈ K)) (requiredNeighbor : (∀ (F : FirstFamily G)
    {s : State G} (hs : s ∈ F.carrier) (hfull : s.vacancies = ∅) (right : Bool)
    {x z : V} (hx : x ∈ (s.orient right).left) (hz : z ∈ (s.orient right).left)
    (hrx : (s.orient right).ReleasableLeft x) (hrz : (s.orient right).ReleasableLeft z)
    (hAdj : G.Adj x z) (hn : nb G (s.orient right).right x ≠ nb G (s.orient right).right z)
    (hnf : ¬ (s.orient right).FreeLeft x)
    (hreq : ¬ (s.orient right).swap.OptionalLeft
      (fiveClass G (insert x (nb G (s.orient right).right x)))),
    ∃ C D, F.PairedIndex C D ∧ UniversalIn (G := G) (C ∪ D) x))
    (freeMover : (∀ {F : FirstFamily G} {M M' : MarkMatching G}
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
    I'.Admissible H root))
    (pairedMover : (∀ {F : FirstFamily G} {M M' : MarkMatching G}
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
    I'.Admissible H root))
    (optionalMover : (∀ {F : FirstFamily G} {M M' : MarkMatching G}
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
    I'.Admissible H root))
    {F : FirstFamily G} {M M' : MarkMatching G}
    (I : MarkIndexing F M) (I' : MarkIndexing F M') (hG : Host G)
    (hbal : M.Balanced I.index) (hbal' : M'.Balanced I'.index)
    {H : Bool → Finset V} (ha : F.Anchors H) (hmax : F.MaximalTips H)
    {root s : State G} (hs : s ∈ F.carrier) (hreach : HeldReach H root s)
    (hH : Holds H s) (hM : Holds M.marks s) (hfull : s.vacancies = ∅)
    (right : Bool) {g x : V} (hx : x ∈ (s.orient right).left) (hg : g ∈ (s.orient right).left)
    (hr : (s.orient right).ReleasableLeft x) (hrg : (s.orient right).ReleasableLeft g)
    (hAdj : G.Adj x g) (hneq : nb G (s.orient right).right x ≠ nb G (s.orient right).right g)
    (hxM' : x ∈ M'.marks (!right)) (hi : I'.index g ≠ I'.index x)
    (hleft : M'.marks right ⊆ insert g (M.marks right))
    (hright : M'.marks (!right) ⊆ insert x (M.marks (!right)))
    (hdisj : Disjoint (M'.marks false ∪ M'.marks true) (H false ∪ H true)) :
    I'.Admissible H root := by
  have hp : (s.orient right).Primary := by
    cases right
    · exact F.primary s hs
    · exact primary_swap (F.primary s hs)
  have hfv : (s.orient right).vacancies = ∅ := by
    cases right <;> simpa [State.orient, State.vacancies, State.swap, union_comm] using hfull
  have hn := separateReleasables hp hfv hx hg hr hrg hneq
  by_cases hf : (s.orient right).FreeLeft x
  · exact freeMover I I' hbal hbal' ha hmax hs hreach hH hM hfull right hx hf hr hAdj hn hleft hright hdisj
  by_cases hopt : (s.orient right).swap.OptionalLeft (fiveClass G (insert x (nb G (s.orient right).right x)))
  · exact optionalMover I I' hbal hbal' ha hs hreach hH hM hfull right hx hr hopt hAdj hn hleft hright hdisj
  obtain ⟨C,D,hpair,hU⟩ := requiredNeighbor F hs hfull right hx hg hr hrg hAdj hneq hf hopt
  have hxI := universalPairedIndex I' hpair hU (show x ∈ M'.marks false ∪ M'.marks true by
    cases right
    · exact mem_union_right _ hxM'
    · exact mem_union_left _ hxM')
  have hxo : x ∈ s.side right := by
    cases right <;> exact hx
  exact pairedMover I' hbal' ha hs hreach hH hM hfull hpair right
    hxo hU hr hAdj hn hxM' (hxI ▸ hi) hleft hright hdisj

private lemma l54_insert_releasables_with_optional {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (universalPairedIndex : (∀ {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) {C D : Finset V}, F.PairedIndex C D →
    ∀ {v : V}, UniversalIn (G := G) (C ∪ D) v →
    v ∈ M.marks false ∪ M.marks true → I.index v = MarkIndex.paired C D)) (separateReleasables : (∀ {s : State G}, s.Primary → s.vacancies = ∅ →
    ∀ {x z}, x ∈ s.left → z ∈ s.left → s.ReleasableLeft x → s.ReleasableLeft z →
    nb G s.right x ≠ nb G s.right z → ¬ ∃ K, Five G K ∧ x ∈ K ∧ z ∈ K)) (indexConsequences : (∀ (F : FirstFamily G) {s : State G}, s ∈ F.carrier → s.vacancies = ∅ →
    ∀ b : Bool, let a := s.orient b
    ∀ {x z}, x ∈ a.left → z ∈ a.left → a.ReleasableLeft x → a.ReleasableLeft z →
    G.Adj x z → nb G a.right x ≠ nb G a.right z →
    (∀ (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D)) {H : Bool → Finset V},
      F.Anchors H → F.MaximalTips H → Holds H s → ∃ k, ValidMarkIndex F split x k) ∧
    (∀ {M : MarkMatching G} (I : MarkIndexing F M), x ∈ M.marks false ∪ M.marks true →
      z ∈ M.marks false ∪ M.marks true → I.index x ≠ I.index z)))
    (requiredNeighbor : (∀ (F : FirstFamily G)
    {s : State G} (hs : s ∈ F.carrier) (hfull : s.vacancies = ∅) (right : Bool)
    {x z : V} (hx : x ∈ (s.orient right).left) (hz : z ∈ (s.orient right).left)
    (hrx : (s.orient right).ReleasableLeft x) (hrz : (s.orient right).ReleasableLeft z)
    (hAdj : G.Adj x z) (hn : nb G (s.orient right).right x ≠ nb G (s.orient right).right z)
    (hnf : ¬ (s.orient right).FreeLeft x)
    (hreq : ¬ (s.orient right).swap.OptionalLeft
      (fiveClass G (insert x (nb G (s.orient right).right x)))),
    ∃ C D, F.PairedIndex C D ∧ UniversalIn (G := G) (C ∪ D) x))
    (freeMover : (∀ {F : FirstFamily G} {M M' : MarkMatching G}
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
    I'.Admissible H root))
    (pairedMover : (∀ {F : FirstFamily G} {M M' : MarkMatching G}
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
    I'.Admissible H root))
    (optionalMover : (∀ {F : FirstFamily G} {M M' : MarkMatching G}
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
    I'.Admissible H root))
    {F : FirstFamily G} {M M' : MarkMatching G}
    (I : MarkIndexing F M) (I' : MarkIndexing F M') (hG : Host G)
    (hbal : M.Balanced I.index) (hbal' : M'.Balanced I'.index)
    {H : Bool → Finset V} (ha : F.Anchors H) (hmax : F.MaximalTips H)
    {root s : State G} (hs : s ∈ F.carrier) (hreach : HeldReach H root s)
    (hH : Holds H s) (hM : Holds M.marks s) (hfull : s.vacancies = ∅)
    (right : Bool) {g x : V} (hx : x ∈ (s.orient right).left) (hg : g ∈ (s.orient right).left)
    (hr : (s.orient right).ReleasableLeft x) (hrg : (s.orient right).ReleasableLeft g)
    (hAdj : G.Adj x g) (hneq : nb G (s.orient right).right x ≠ nb G (s.orient right).right g)
    (hxM' : x ∈ M'.marks (!right)) (hgM' : g ∈ M'.marks right)
    (hleft : M'.marks right ⊆ insert g (M.marks right))
    (hright : M'.marks (!right) ⊆ insert x (M.marks (!right)))
    (hdisj : Disjoint (M'.marks false ∪ M'.marks true) (H false ∪ H true)) :
    I'.Admissible H root := by
  have hxm : x ∈ M'.marks false ∪ M'.marks true := by
    cases right
    · exact mem_union_right _ hxM'
    · exact mem_union_left _ hxM'
  have hgm : g ∈ M'.marks false ∪ M'.marks true := by
    cases right
    · exact mem_union_left _ hgM'
    · exact mem_union_right _ hgM'
  have hi := (indexConsequences F hs hfull right hx hg hr hrg hAdj hneq).2 I' hxm hgm
  exact l54_releasable_with_optional universalPairedIndex separateReleasables requiredNeighbor freeMover pairedMover optionalMover I I' hG hbal hbal' ha hmax hs hreach hH hM hfull
    right hx hg hr hrg hAdj hneq hxM' hi.symm hleft hright hdisj

lemma family_from_marked (potentialFacts : ((∀ (F : FirstFamily G)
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
    ∃ k, ValidMarkIndex F split x k))) (potentialSeparation : (∀ (F : FirstFamily G)
    {s t : State G} (hs : s ∈ F.carrier) (ht : t ∈ F.carrier)
    (hsf : s.vacancies = ∅) (htf : t.vacancies = ∅)
    {x z : V} (hx : x ∈ s.left) (hz : z ∈ t.left)
    (hfx : s.FreeLeft x) (hfz : t.FreeLeft z)
    (hrx : s.ReleasableLeft x) (hrz : t.ReleasableLeft z)
    (hneq : fiveClass G (insert x (nb G s.right x)) ≠ fiveClass G (insert z (nb G t.right z))),
    ¬ ∃ K, Five G K ∧ x ∈ K ∧ z ∈ K)) (universalPairedIndex : (∀ {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) {C D : Finset V}, F.PairedIndex C D →
    ∀ {v : V}, UniversalIn (G := G) (C ∪ D) v →
    v ∈ M.marks false ∪ M.marks true → I.index v = MarkIndex.paired C D)) (separateReleasables : (∀ {s : State G}, s.Primary → s.vacancies = ∅ →
    ∀ {x z}, x ∈ s.left → z ∈ s.left → s.ReleasableLeft x → s.ReleasableLeft z →
    nb G s.right x ≠ nb G s.right z → ¬ ∃ K, Five G K ∧ x ∈ K ∧ z ∈ K)) (indexConsequences : (∀ (F : FirstFamily G) {s : State G}, s ∈ F.carrier → s.vacancies = ∅ →
    ∀ b : Bool, let a := s.orient b
    ∀ {x z}, x ∈ a.left → z ∈ a.left → a.ReleasableLeft x → a.ReleasableLeft z →
    G.Adj x z → nb G a.right x ≠ nb G a.right z →
    (∀ (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D)) {H : Bool → Finset V},
      F.Anchors H → F.MaximalTips H → Holds H s → ∃ k, ValidMarkIndex F split x k) ∧
    (∀ {M : MarkMatching G} (I : MarkIndexing F M), x ∈ M.marks false ∪ M.marks true →
      z ∈ M.marks false ∪ M.marks true → I.index x ≠ I.index z))) (requiredNeighbor : (∀ (F : FirstFamily G)
    {s : State G} (hs : s ∈ F.carrier) (hfull : s.vacancies = ∅) (right : Bool)
    {x z : V} (hx : x ∈ (s.orient right).left) (hz : z ∈ (s.orient right).left)
    (hrx : (s.orient right).ReleasableLeft x) (hrz : (s.orient right).ReleasableLeft z)
    (hAdj : G.Adj x z) (hn : nb G (s.orient right).right x ≠ nb G (s.orient right).right z)
    (hnf : ¬ (s.orient right).FreeLeft x)
    (hreq : ¬ (s.orient right).swap.OptionalLeft
      (fiveClass G (insert x (nb G (s.orient right).right x)))),
    ∃ C D, F.PairedIndex C D ∧ UniversalIn (G := G) (C ∪ D) x))
    (freeMover : (∀ {F : FirstFamily G} {M M' : MarkMatching G}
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
    I'.Admissible H root))
    (pairedMover : (∀ {F : FirstFamily G} {M M' : MarkMatching G}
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
    I'.Admissible H root))
    (optionalMover : (∀ {F : FirstFamily G} {M M' : MarkMatching G}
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
    I'.Admissible H root)) (potentialInsert : (∀ {F : FirstFamily G} {M M' : MarkMatching G}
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
    I'.Admissible H root)) (maximize : (∀ (F : FirstFamily G) (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D)),
    (∀ D, (split D).isSome ↔ ∃ K, SpecialPair G D K) →
    ∀ {H : Bool → Finset V} {root : State G},
    (∃ s ∈ F.carrier, HeldReach H root s ∧ Holds H s ∧ s.vacancies = ∅) →
    ∃ T : Finset (IndexTrail V (MarkIndex V)),
      (∃ (M : MarkMatching G) (J : MarkIndexing F M), J.split = split ∧ J.index = chooseMarkIndex F split ∧
        J.Admissible H root ∧ TrailPartition J.index T ∧ T.biUnion IndexTrail.edges = M.edges) ∧
      ∀ U : Finset (IndexTrail V (MarkIndex V)),
        (∃ (M : MarkMatching G) (J : MarkIndexing F M), J.split = split ∧ J.index = chooseMarkIndex F split ∧
          J.Admissible H root ∧ TrailPartition J.index U ∧ U.biUnion IndexTrail.edges = M.edges) →
        trailScore U ≤ trailScore T)) (marked : (∀ (F : BK.State.FirstFamily G) {M : BK.State.MarkMatching G}
    (I : BK.State.MarkIndexing F M) {H : Bool → Finset V}
    (_ha : F.Anchors H) (_hm : F.MaximalTips H) {root : BK.State G},
    I.Admissible H root →
    ∃ s ∈ F.carrier, BK.State.HeldReach H root s ∧ BK.State.Holds H s ∧
      BK.State.Holds M.marks s ∧
      ∃ t ∈ F.carrier, BK.State.MarkedReach H M s t ∧ t.vacancies = ∅))
    (F : FirstFamily G) (hG : Host G)
    {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H) {root : State G}
    (hfull : ∃ s ∈ F.carrier, HeldReach H root s ∧ Holds H s ∧ s.vacancies = ∅) :
    ∃ (M : MarkMatching G) (J : MarkIndexing F M) (base : State G),
      J.Admissible H root ∧ (∃ s, FullMarkedState F H M root base s) ∧
      (∀ (b : Bool) (x y : V) (C D : Finset V), x ≠ y →
        MarkedPotential F H M root base b x C → MarkedPotential F H M root base b y D →
        (G.Adj x y ↔ C = D)) ∧
      (∀ s, FullMarkedState F H M root base s → ∀ (b : Bool) (x y : V),
        x ∈ (s.orient b).left → y ∈ (s.orient b).left →
        (s.orient b).ReleasableLeft x → (s.orient b).ReleasableLeft y →
        G.Adj x y → nb G (s.orient b).right x = nb G (s.orient b).right y) := by
  obtain ⟨split, hsplit⟩ := SpecialSplit.exists_choices hG
  obtain ⟨T, ⟨M,J,hsplit_eq,hindex,had,hT,hEq⟩, hmax⟩ := maximize F split hsplit hfull
  have hT' : TrailPartition (chooseMarkIndex F split) T := hindex ▸ hT
  have old_index (v : V) (hv : v ∈ M.marks false ∪ M.marks true) : ValidMarkIndex F split v (chooseMarkIndex F split v) := by
    have h : ValidMarkIndex F J.split v (J.index v) := J.valid v hv
    simpa only [hsplit_eq, hindex] using h
  obtain ⟨base, _, hbaseReach, hbaseH, hbaseM, s, hs, hreach, hsfull⟩ :=
    marked F J ha hTips had
  obtain ⟨hsH, hsM⟩ := (MarkedReach.holds) hreach hbaseH hbaseM
  have unheld {s : State G} (hs : FullMarkedState F H M root base s)
      (b : Bool) {x : V} (hx : x ∈ (s.orient b).left) (hr : (s.orient b).ReleasableLeft x)
      (hi : ∃ k, ValidMarkIndex F split x k) :
      x ∉ M.marks false ∪ M.marks true ∧ x ∉ H false ∪ H true := by
    obtain ⟨k,hk⟩ := hi
    exact ⟨(MarkMatching.releasable_unmarked) M hG (F.primary s hs.1) hs.2.2.2.1 b hx hr,
      fun h => (mem_union.mp h).elim ((FirstFamily.valid_index_not_anchor) F hG ha hs.1 hk false)
        ((FirstFamily.valid_index_not_anchor) F hG ha hs.1 hk true)⟩
  refine ⟨M,J,base,had,⟨s,hs,hbaseReach.trans ((MarkedReach.toHeld) hreach),hsH,hsM,hreach,hsfull⟩,?_,?_⟩
  · intro b x y C D hne hpx hpy
    obtain ⟨s,hs,hx,hxf,hxr,rfl⟩ := hpx
    obtain ⟨t,ht,hy,hyf,hyr,rfl⟩ := hpy
    have ⟨hsF,hsR,hsH,hsM,_,hsf⟩ := hs
    have ⟨htF,htR,htH,htM,_,htf⟩ := ht
    refine ⟨?_, potentialFacts.1 F ha hTips hsF htF hsH htH hsf htf b
      hx hy hxf hyf hxr hyr hne⟩
    intro hxy
    by_contra hn
    have hxi := potentialFacts.2 F split ha hTips hsF hsH hsf b hx hxf hxr
    have hyi := potentialFacts.2 F split ha hTips htF htH htf b hy hyf hyr
    obtain ⟨hxm,hxh⟩ := unheld hs b hx hxr hxi
    obtain ⟨hym,hyh⟩ := unheld ht b hy hyr hyi
    have hnK : ¬ ∃ K, Five G K ∧ x ∈ K ∧ y ∈ K := by
      cases b
      · exact potentialSeparation F hsF htF hsf htf hx hy hxf hyf hxr hyr hn
      · exact potentialSeparation F.swap ((FirstFamily.mem_swap_carrier) F hsF) ((FirstFamily.mem_swap_carrier) F htF) hsf htf
          hx hy hxf hyf hxr hyr hn
    refine (maximalTrailPartition_no_insert) split hsplit hT' hEq old_index had.2.1 hmax
      hxm hym hxh hyh hxi hyi hxy hnK ?_
    intro M' J' c hb _ _ hl hr hd
    by_cases hc : c = b
    · subst c
      exact potentialInsert J J' had.1 hb ha hTips htF hsF htR htH htM htf hsf b
        hy hx hyf hxf hyr hxr hxy.symm (fun e => hn e.symm) hl hr hd
    · have eq : c = !b := by cases c <;> cases b <;> simp at hc ⊢
      subst c
      rw [Bool.not_not] at hr
      exact potentialInsert J J' had.1 hb ha hTips hsF htF hsR hsH hsM hsf htf b
        hx hy hxf hyf hxr hyr hxy hn hr hl hd
  · intro s hs b x y hx hy hxr hyr hxy
    have hsF := hs.1
    have hsR := hs.2.1
    have hsH := hs.2.2.1
    have hsM := hs.2.2.2.1
    have hsf := hs.2.2.2.2.2
    by_contra hn
    have hxi := (indexConsequences F hsF hsf b hx hy hxr hyr hxy hn).1 split ha hTips hsH
    have hyi := (indexConsequences F hsF hsf b hy hx hyr hxr hxy.symm (fun e => hn e.symm)).1 split ha hTips hsH
    obtain ⟨hxm,hxh⟩ := unheld hs b hx hxr hxi
    obtain ⟨hym,hyh⟩ := unheld hs b hy hyr hyi
    have hnK : ¬ ∃ K, Five G K ∧ x ∈ K ∧ y ∈ K := by
      cases b
      · exact separateReleasables (F.primary s hsF) hsf hx hy hxr hyr hn
      · exact separateReleasables (primary_swap (F.primary s hsF)) hsf hx hy hxr hyr hn
    refine (maximalTrailPartition_no_insert) split hsplit hT' hEq old_index had.2.1 hmax
      hxm hym hxh hyh hxi hyi hxy hnK ?_
    intro M' J' c hb hxm' hym' hl hr hd
    by_cases hc : c = b
    · subst c
      exact l54_insert_releasables_with_optional universalPairedIndex separateReleasables indexConsequences requiredNeighbor freeMover pairedMover optionalMover J J' hG had.1 hb ha hTips hsF hsR hsH hsM hsf b
        hy hx hyr hxr hxy.symm (fun e => hn e.symm) hym' hxm' hl hr hd
    · have eq : c = !b := by cases c <;> cases b <;> simp at hc ⊢
      subst c
      rw [Bool.not_not] at hym' hr
      exact l54_insert_releasables_with_optional universalPairedIndex separateReleasables indexConsequences requiredNeighbor freeMover pairedMover optionalMover J J' hG had.1 hb ha hTips hsF hsR hsH hsM hsf b
        hx hy hxr hyr hxy hn hxm' hym' hr hl hd

end
end BK.State

namespace BK

open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end BK
namespace BK
open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end BK
namespace BK.State
open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end BK.State

namespace BK.State

open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

end BK.State

namespace BK.State
open Finset
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private instance : Fintype (MarkIndex V) :=
  Fintype.ofInjective (fun k : MarkIndex V =>
    match k with
    | MarkIndex.required i slot => Sum.inl (i, slot)
    | MarkIndex.paired C D => Sum.inr (C, D)) (by intro a b h; cases a <;> cases b <;> simp_all)

private instance {I : Type} [Fintype I] : Fintype (IndexTrail V I) :=
  Fintype.ofInjective (fun p : IndexTrail V I => (p.edges, p.start, p.finish))
    (by intro a b h; cases a; cases b; simpa using h)

private def EligibleTrails (F : FirstFamily G)
    (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D))
    (H : Bool → Finset V) (root : State G) : Set (Finset (IndexTrail V (MarkIndex V))) :=
  {T | ∃ (M : MarkMatching G) (J : MarkIndexing F M),
    J.split = split ∧ J.index = chooseMarkIndex F split ∧
      J.Admissible H root ∧ TrailPartition J.index T ∧ T.biUnion IndexTrail.edges = M.edges}

/-- The feasible partitions form a finite set. -/
private theorem localEligibleTrails_finite (F : FirstFamily G)
    (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D))
    (H : Bool → Finset V) (root : State G) : (EligibleTrails F split H root).Finite :=
  Set.toFinite _

/-- A full anchor state makes the empty matching and empty trail partition feasible. -/
private theorem localEligibleTrails_empty (F : FirstFamily G)
    (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D))
    (hsplit : ∀ D, (split D).isSome ↔ ∃ K, SpecialPair G D K)
    {H : Bool → Finset V} {root : State G}
    (hfull : ∃ s ∈ F.carrier, HeldReach H root s ∧ Holds H s ∧ s.vacancies = ∅) :
    ∅ ∈ EligibleTrails F split H root := by
  obtain ⟨s, hs, hr, hH, _⟩ := hfull
  let M : MarkMatching G := MarkMatching.mk ∅ (by simp) (by simp) (by simp) (by simp)
  have hM (b : Bool) : M.marks b = ∅ := by simp [MarkMatching.marks, MarkMatching.edges, M]
  let J := MarkIndexing.ofIndexed F M split hsplit (by simp [hM])
  refine ⟨M, J, rfl, rfl, ⟨?_, ?_, s, hs, hr, hH, ?_⟩, ?_, rfl⟩
  · simp [MarkMatching.Balanced, hM]
  · simp [hM]
  · exact fun b => by simp [hM]
  · simp [TrailPartition]


private theorem localMaximumTrails (F : FirstFamily G)
    (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D))
    (hsplit : ∀ D, (split D).isSome ↔ ∃ K, SpecialPair G D K)
    {H : Bool → Finset V} {root : State G}
    (hfull : ∃ s ∈ F.carrier, HeldReach H root s ∧ Holds H s ∧ s.vacancies = ∅) :
    ∃ T ∈ EligibleTrails F split H root,
      ∀ U ∈ EligibleTrails F split H root, trailScore U ≤ trailScore T := by
  exact Set.exists_max_image _ trailScore (localEligibleTrails_finite F split H root)
    ⟨∅, localEligibleTrails_empty F split hsplit hfull⟩

end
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

end Charging

section Domains

variable {J : SimpleGraph V} [DecidableRel J.Adj]
  {F : FirstFamily G} {M : MarkMatching G} {H : Bool → Finset V}
  {I : MarkIndexing F M} {root base : State G}

namespace ConflictDomain

variable {D : Finset V} (d : ConflictDomain F M H D)

end ConflictDomain

end Domains

section PacketMoves

variable {F : FirstFamily G} {M : MarkMatching G} {H : Bool → Finset V}
  {I : MarkIndexing F M} {root base : State G}
  {Group : Type} [Fintype Group] [DecidableEq Group]
  {cl : Group ↪ Finset V} (domains : ∀ i, ConflictDomain F M H (cl i))

variable {domains}

variable (h1 : DensityH1) (hG : Host G) (ha : F.Anchors H) (hTips : F.MaximalTips H)
  (hAd : I.Admissible H root) (hGeom : I.FullSupportGeometry H root base)

end PacketMoves

section RegisterDomains

variable {F : FirstFamily G} {M : MarkMatching G} {H : Bool → Finset V}
  {I : MarkIndexing F M} {root base : State G}

namespace RegisteredPosition


end RegisteredPosition

end RegisterDomains

section WitnessTests

variable {J K : SimpleGraph V} [DecidableRel J.Adj] [DecidableRel K.Adj]

end WitnessTests

section Closing

variable {F : FirstFamily G} {M : MarkMatching G} {H : Bool → Finset V}
  {I : MarkIndexing F M} {root base : State G}

end Closing

section SwapShore

end SwapShore


lemma geometry_from_marked (potentialFacts : ((∀ (F : FirstFamily G)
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
    ∃ k, ValidMarkIndex F split x k))) (potentialSeparation : (∀ (F : FirstFamily G)
    {s t : State G} (hs : s ∈ F.carrier) (ht : t ∈ F.carrier)
    (hsf : s.vacancies = ∅) (htf : t.vacancies = ∅)
    {x z : V} (hx : x ∈ s.left) (hz : z ∈ t.left)
    (hfx : s.FreeLeft x) (hfz : t.FreeLeft z)
    (hrx : s.ReleasableLeft x) (hrz : t.ReleasableLeft z)
    (hneq : fiveClass G (insert x (nb G s.right x)) ≠ fiveClass G (insert z (nb G t.right z))),
    ¬ ∃ K, Five G K ∧ x ∈ K ∧ z ∈ K)) (universalPairedIndex : (∀ {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) {C D : Finset V}, F.PairedIndex C D →
    ∀ {v : V}, UniversalIn (G := G) (C ∪ D) v →
    v ∈ M.marks false ∪ M.marks true → I.index v = MarkIndex.paired C D)) (separateReleasables : (∀ {s : State G}, s.Primary → s.vacancies = ∅ →
    ∀ {x z}, x ∈ s.left → z ∈ s.left → s.ReleasableLeft x → s.ReleasableLeft z →
    nb G s.right x ≠ nb G s.right z → ¬ ∃ K, Five G K ∧ x ∈ K ∧ z ∈ K)) (indexConsequences : (∀ (F : FirstFamily G) {s : State G}, s ∈ F.carrier → s.vacancies = ∅ →
    ∀ b : Bool, let a := s.orient b
    ∀ {x z}, x ∈ a.left → z ∈ a.left → a.ReleasableLeft x → a.ReleasableLeft z →
    G.Adj x z → nb G a.right x ≠ nb G a.right z →
    (∀ (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D)) {H : Bool → Finset V},
      F.Anchors H → F.MaximalTips H → Holds H s → ∃ k, ValidMarkIndex F split x k) ∧
    (∀ {M : MarkMatching G} (I : MarkIndexing F M), x ∈ M.marks false ∪ M.marks true →
      z ∈ M.marks false ∪ M.marks true → I.index x ≠ I.index z))) (requiredNeighbor : (∀ (F : FirstFamily G)
    {s : State G} (hs : s ∈ F.carrier) (hfull : s.vacancies = ∅) (right : Bool)
    {x z : V} (hx : x ∈ (s.orient right).left) (hz : z ∈ (s.orient right).left)
    (hrx : (s.orient right).ReleasableLeft x) (hrz : (s.orient right).ReleasableLeft z)
    (hAdj : G.Adj x z) (hn : nb G (s.orient right).right x ≠ nb G (s.orient right).right z)
    (hnf : ¬ (s.orient right).FreeLeft x)
    (hreq : ¬ (s.orient right).swap.OptionalLeft
      (fiveClass G (insert x (nb G (s.orient right).right x)))),
    ∃ C D, F.PairedIndex C D ∧ UniversalIn (G := G) (C ∪ D) x))
    (freeMover : (∀ {F : FirstFamily G} {M M' : MarkMatching G}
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
    I'.Admissible H root))
    (pairedMover : (∀ {F : FirstFamily G} {M M' : MarkMatching G}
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
    I'.Admissible H root))
    (optionalMover : (∀ {F : FirstFamily G} {M M' : MarkMatching G}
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
    I'.Admissible H root)) (potentialInsert : (∀ {F : FirstFamily G} {M M' : MarkMatching G}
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
    I'.Admissible H root)) (maximize : (∀ (F : FirstFamily G) (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D)),
    (∀ D, (split D).isSome ↔ ∃ K, SpecialPair G D K) →
    ∀ {H : Bool → Finset V} {root : State G},
    (∃ s ∈ F.carrier, HeldReach H root s ∧ Holds H s ∧ s.vacancies = ∅) →
    ∃ T : Finset (IndexTrail V (MarkIndex V)),
      (∃ (M : MarkMatching G) (J : MarkIndexing F M), J.split = split ∧ J.index = chooseMarkIndex F split ∧
        J.Admissible H root ∧ TrailPartition J.index T ∧ T.biUnion IndexTrail.edges = M.edges) ∧
      ∀ U : Finset (IndexTrail V (MarkIndex V)),
        (∃ (M : MarkMatching G) (J : MarkIndexing F M), J.split = split ∧ J.index = chooseMarkIndex F split ∧
          J.Admissible H root ∧ TrailPartition J.index U ∧ U.biUnion IndexTrail.edges = M.edges) →
        trailScore U ≤ trailScore T)) (marked : (∀ (F : BK.State.FirstFamily G) {M : BK.State.MarkMatching G}
    (I : BK.State.MarkIndexing F M) {H : Bool → Finset V}
    (_ha : F.Anchors H) (_hm : F.MaximalTips H) {root : BK.State G},
    I.Admissible H root →
    ∃ s ∈ F.carrier, BK.State.HeldReach H root s ∧ BK.State.Holds H s ∧
      BK.State.Holds M.marks s ∧
      ∃ t ∈ F.carrier, BK.State.MarkedReach H M s t ∧ t.vacancies = ∅))
    (F : FirstFamily G) (hG : Host G) {H : Bool → Finset V}
    (ha : F.Anchors H) (hTips : F.MaximalTips H) {root : State G}
    (hfull : ∃ s ∈ F.carrier, HeldReach H root s ∧ Holds H s ∧ s.vacancies = ∅) :
    ∃ (M : MarkMatching G) (I : MarkIndexing F M) (base : State G),
      I.Admissible H root ∧ (∃ s, FullMarkedState F H M root base s) ∧
        I.FullSupportGeometry H root base := by
  obtain ⟨M,I,base,had,hstate,hAdj,hShare⟩ := State.family_from_marked potentialFacts potentialSeparation universalPairedIndex separateReleasables indexConsequences requiredNeighbor freeMover pairedMover optionalMover potentialInsert maximize marked F hG ha hTips hfull
  exact ⟨M,I,base,had,hstate,hShare,hAdj⟩


end BK

namespace BK
open scoped Classical

end BK

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R2.H1 := by
  intro V _ _ G _ catalog
  intro facts separation pairs releasables indices required free paired optional insert trails marked
    F host H anchors tips root full
  exact BK.geometry_from_marked facts separation pairs releasables indices required free paired optional
    insert BK.State.localMaximumTrails marked F host anchors tips full
