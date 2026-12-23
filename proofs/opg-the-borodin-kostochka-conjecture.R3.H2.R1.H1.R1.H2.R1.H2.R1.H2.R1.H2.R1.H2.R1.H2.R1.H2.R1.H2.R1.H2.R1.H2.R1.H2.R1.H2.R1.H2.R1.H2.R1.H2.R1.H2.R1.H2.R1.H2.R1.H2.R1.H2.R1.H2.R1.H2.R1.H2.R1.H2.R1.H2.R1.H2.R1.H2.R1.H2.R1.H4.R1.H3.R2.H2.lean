import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R2
import Mathlib

namespace BK
open Finset

variable {V : Type} [DecidableEq V] {J : SimpleGraph V} {S : Finset V}

private abbrev O5Copy.verts (e : O5Copy J S) := BK.O5Copy.vertices e
private abbrev O5Copy.setEq (e : O5Copy J S) := BK.O5Copy.vertexSet e
private abbrev O5Copy.adjSpec (e : O5Copy J S) := BK.O5Copy.adj e

end BK

namespace BK.State
open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {F : FirstFamily G} {M : MarkMatching G} {H : Bool → Finset V}

private lemma FirstFamily.Anchors.tipFor (ha : F.Anchors H) (b : Bool) (x : V) (hx : x ∈ H b) :
    ∃ A T, ha.label b x = A ∪ T ∧ Core G A T ∧ x ∈ T ∧
      ∀ z, (∀ a ∈ A, G.Adj z a) → z ∈ T :=
  ha.tip b x hx

private lemma MarkIndexing.validFor (I : MarkIndexing F M) (v : V)
    (hv : v ∈ M.marks false ∪ M.marks true) : ValidMarkIndex F I.split v (I.index v) :=
  I.valid v hv
end BK.State


namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace State

/-- An exposed vertex belongs to no extendible four-clique on its side. -/
def ExposedLeft (s : State G) (x : V) : Prop :=
  ∀ R C, LabelledPack (G := G) s.left R C → x ∉ R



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
  exact ⟨t, (BK.State.DirectReplacement.mk (hfull) (hRX hxR) (hx) ⟨r, he, hyV, ho, rfl⟩), ht, htV,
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
      have hp : SpecialPair G Z F := (BK.SpecialPair.mk (hZ) (hZ6) (hF) (hiF) ⟨insert x Q, hZ5, hZ5sub, he⟩)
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
  cases s
  cases t
  dsimp only [State.left, State.right, State.vacancies] at hl hr hv
  subst_vars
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
  exact ⟨t, BK.State.SwapLeft.mk (he) (hback) (le_antisymm (hs t) (ht s)) (hlabels) ⟨R, hR, hRX, hxR, hyR, hF⟩⟩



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

private lemma substitution_inter_card {A B C D : Finset V} {x y : V}
    (hx : x ∈ A) (hy : y ∉ A) (hB : B = insert y (A.erase x))
    (hc : (A ∩ C).card = (B ∩ C).card) (hd : (A ∩ D).card = (B ∩ D).card) :
    (A ∩ (C ∩ D)).card = (B ∩ (C ∩ D)).card := by
  have mem_eq (U : Finset V) (h : (A ∩ U).card = (B ∩ U).card) : x ∈ U ↔ y ∈ U := by
    have hne : y ≠ x := fun e => hy (e.symm ▸ hx)
    constructor
    · intro hxU
      by_contra hyU
      have h1 : B ∩ U = (A ∩ U).erase x := by
        rw [hB, insert_inter_of_notMem hyU]
        ext a
        simp only [mem_inter, mem_erase]
        tauto
      rw [h1, card_erase_of_mem (mem_inter.mpr ⟨hx, hxU⟩)] at h
      have := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, hxU⟩⟩
      omega
    · intro hyU
      by_contra hxU
      have h1 : B ∩ U = insert y (A ∩ U) := by
        rw [hB]
        ext a
        simp only [mem_insert, mem_inter, mem_erase]
        have ha1 : a = y → a ∈ U := fun e => e.symm ▸ hyU
        have ha2 : a ∈ U → a ≠ x := fun ha e => hxU (e ▸ ha)
        tauto
      rw [h1, card_insert_of_notMem (fun hu => hy (mem_inter.mp hu).1)] at h
      omega
  rw [hB]
  exact same_card_inter_of_substitute hx hy (by simp only [mem_inter, mem_eq C hc, mem_eq D hd])

private lemma erase_pair_count {A C D : Finset V} {x : V} (hx : x ∈ A)
    (hc : (A ∩ C).card = (A.erase x ∩ C).card) (hd : (A ∩ D).card = (A.erase x ∩ D).card) :
    (A ∩ (C ∩ D)).card = (A.erase x ∩ (C ∩ D)).card := by
  have hn : x ∉ C := by
    intro h
    have he : A.erase x ∩ C = (A ∩ C).erase x := by
      ext a
      simp only [mem_inter, mem_erase]
      tauto
    rw [he, card_erase_of_mem (mem_inter.mpr ⟨hx, h⟩)] at hc
    have := card_pos.mpr ⟨x, mem_inter.mpr ⟨hx, h⟩⟩
    omega
  rw [erase_inter_of_notMem (fun h => hn (mem_inter.mp h).1)]

private lemma FirstFamily.step_pair_count (F : FirstFamily G) (hG : Host G) {s t : State G}
    (hs : s ∈ F.carrier) (h : FirstStep s t) (right : Bool) {C D : Finset V}
    (hC : Present (G := G) (s.side right) C) (hD : Present (G := G) (s.side right) D)
    (hc : ¬ (if right then s.swap.OptionalLeft C else s.OptionalLeft C))
    (hd : ¬ (if right then s.swap.OptionalLeft D else s.OptionalLeft D)) :
    (s.side right ∩ (C ∩ D)).card = (t.side right ∩ (C ∩ D)).card := by
  have h1 := F.step_occupants hG hs h right hC hc
  have h2 := F.step_occupants hG hs h right hD hd
  have auxEx {s t : State G} {v w : V} (h : s.ExchangeLeft t v w)
      (h1 : (s.left ∩ C).card = (t.left ∩ C).card)
      (h2 : (s.left ∩ D).card = (t.left ∩ D).card) :
      (s.left ∩ (C ∩ D)).card = (t.left ∩ (C ∩ D)).card := by
    have hv : v ∉ s.left := fun he => Finset.disjoint_left.mp s.sepLeft he h.vacant
    have he : t.left = insert v (s.left.erase w) := by
      rw [h.left_eq]
      ext a
      simp only [mem_insert, mem_erase]
      have hne : v ≠ w := fun e => hv (e.symm ▸ h.occupied)
      have hh : a = v → a ≠ w := fun e => e.symm ▸ hne
      tauto
    exact substitution_inter_card h.occupied hv he h1 h2
  have auxSwap {s t : State G} {x y : V} (h : s.SwapLeft t x y) (right : Bool)
      (h1 : (s.side right ∩ C).card = (t.side right ∩ C).card)
      (h2 : (s.side right ∩ D).card = (t.side right ∩ D).card) :
      (s.side right ∩ (C ∩ D)).card = (t.side right ∩ (C ∩ D)).card := by
    cases right
    · exact substitution_inter_card h.forward.occupied
        (fun h' => Finset.disjoint_left.mp s.sepSides h' h.forward.entrant_side) h.forward.left_eq h1 h2
    · exact substitution_inter_card h.forward.entrant_side
        (fun h' => Finset.disjoint_left.mp s.sepSides h.forward.occupied h') h.forward.right_eq h1 h2
  cases h with
  | releaseLeft hx _ _ _ =>
    cases right
    · exact erase_pair_count hx h1 h2
    · rfl
  | releaseRight hx _ _ _ =>
    cases right
    · rfl
    · exact erase_pair_count hx h1 h2
  | exchange h =>
    cases h with
    | left h _ =>
      cases right
      · exact auxEx h h1 h2
      · exact congrArg (fun A => (A ∩ (C ∩ D)).card) h.right_eq.symm
    | right h _ =>
      cases right
      · exact congrArg (fun A => (A ∩ (C ∩ D)).card) h.right_eq.symm
      · exact auxEx h h1 h2
  | fillLeft hv ho =>
    cases right
    · have hn : _ ∉ s.left := fun hx => Finset.disjoint_left.mp s.sepLeft hx hv
      have he := erase_insert hn
      have hh := erase_pair_count (C := C) (D := D) (mem_insert_self _ _)
        (by rw [he]; exact h1.symm) (by rw [he]; exact h2.symm)
      rw [he] at hh
      exact hh.symm
    · rfl
  | fillRight hv ho =>
    cases right
    · rfl
    · have hn : _ ∉ s.right := fun hx => Finset.disjoint_left.mp s.sepRight hx hv
      have he := erase_insert hn
      have hh := erase_pair_count (C := C) (D := D) (mem_insert_self _ _)
        (by rw [he]; exact h1.symm) (by rw [he]; exact h2.symm)
      rw [he] at hh
      exact hh.symm
  | swapLeft h => exact auxSwap h right h1 h2
  | swapRight h =>
    cases right
    · exact auxSwap h true h1 h2
    · exact auxSwap h false h1 h2

/-- Distinct active labels on the same side have disjoint occupants throughout the family. -/
lemma FirstFamily.l44_active_disjoint (F : FirstFamily G) (hG : Host G)
    {s : State G} (hs : s ∈ F.carrier) {right : Bool} {C D : Finset V} (hCD : C ≠ D)
    (hC : F.Active right C) (hD : F.Active right D) :
    Disjoint (s.side right ∩ C) (s.side right ∩ D) := by
  have active_data {A : Finset V} (hA : F.Active right A) :
      ∀ a ∈ F.carrier, Present (G := G) (a.side right) A ∧
        ¬ (if right then a.swap.OptionalLeft A else a.OptionalLeft A) := by
    intro a ha
    have hA' := hA
    obtain ⟨b, hb, v, hv, hi, h4⟩ := hA
    have hno : ¬ (if right then b.swap.OptionalLeft A else b.OptionalLeft A) := by
      cases right
      · exact fun h => optional_not_incident hG hv h hi
      · exact fun h => optional_not_incident hG (s := b.swap) hv h hi
    exact ⟨⟨_, F.l44_active_pack hG ha hA'⟩, fun h => hno ((F.optional b hb a ha right A).mpr h)⟩
  have hpC := hC
  obtain ⟨a, ha, v, hv, hi, h4⟩ := hC
  have hd₀ : Disjoint (a.side right ∩ C) (a.side right ∩ D) := by
    have hp := (active_data hD a ha).1
    cases right
    · exact (l44_at_four hG (F.primary a ha) hv hi h4).2.2 _ (fun h => hCD h.symm) hp
    · exact (l44_at_four hG (primary_swap (F.primary a ha)) hv hi h4).2.2 _ (fun h => hCD h.symm) hp
  have he (b : State G) : ((b.side right ∩ C) ∩ (b.side right ∩ D)) = b.side right ∩ (C ∩ D) := by
    ext x
    simp only [mem_inter]
    tauto
  have hzero : (a.side right ∩ (C ∩ D)).card = 0 := by
    rw [← he, disjoint_iff_inter_eq_empty.mp hd₀, card_empty]
  have hstep := F.connected a ha s hs
  have heq : (a.side right ∩ (C ∩ D)).card = (s.side right ∩ (C ∩ D)).card := by
    induction hstep with
    | refl => rfl
    | @tail b c hab hbc ih =>
      have hb : b ∈ F.carrier := by
        clear ih hs hbc
        induction hab with
        | refl => exact ha
        | tail _ h ih => exact F.closed ih h
      obtain ⟨hCb, hnC⟩ := active_data hpC b hb
      obtain ⟨hDb, hnD⟩ := active_data hD b hb
      exact (ih hb).trans (F.step_pair_count hG hb hbc right hCb hDb hnC hnD)
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by rw [he, ← heq, hzero]))


lemma FirstFamily.l45_free_support (F : FirstFamily G) (hG : Host G)
    {s : State G} (hs : s ∈ F.carrier) (hfull : s.vacancies = ∅) {x : V}
    (hx : x ∈ s.left) (hf : s.FreeLeft x) (hr : s.ReleasableLeft x) :
    let C := fiveClass G (insert x (nb G s.right x))
    F.Active true C ∧ Present (G := G) s.right C ∧ ¬ s.swap.OptionalLeft C ∧
      ∀ (right : Bool) D, Present (G := G) (s.side right) D →
        ¬ (if right then s.swap.OptionalLeft D else s.OptionalLeft D) →
        x ∈ D → right = true ∧ D = C := by
  let t := s.vacateLeft hx
  have ht := F.closed hs (FirstStep.releaseLeft hx hfull hf hr)
  have hts := F.primary t ht
  have hv : x ∈ t.vacancies := mem_insert_self _ _
  let Q := nb G s.right x
  have hQ : Pack G Q := (releasable_support hG (F.primary s hs) hx hr).2.2.2.1
  have hK := pack_extend hQ (fun h => (mem_nb.mp h).2.ne rfl) (fun a ha => (mem_nb.mp ha).2)
  let C := fiveClass G (insert x Q)
  have hi : Incidence (G := G) t.swap.left x C :=
    ⟨insert x Q, insert_subset_insert _ (nb_sub _ _), hK, rfl⟩
  have hno : ¬ t.swap.OptionalLeft C := fun h => optional_not_incident hG (s := t.swap) hv h hi
  have hnoS : ¬ s.swap.OptionalLeft C := fun h => hno ((F.optional s hs t ht true C).mp h)
  have hp := ((incidence_iff_present hG (primary_swap hts) hv).mp hi).1
  refine ⟨⟨t, ht, x, hv, hi, hQ.2⟩, hp, hnoS, ?_⟩
  intro right D hD hreq hxD
  cases right
  · exact False.elim (hf D hD hreq hxD)
  · have hiD : Incidence (G := G) t.swap.left x D :=
      (incidence_iff_present hG (primary_swap hts) hv).mpr ⟨hD, hxD⟩
    exact ⟨rfl, incidence_unique hG (primary_swap hts) hv hiD hi⟩


lemma l46_sole_right_incidence {s : State G} (hG : Host G) (hs : s.Primary)
    {v : V} (hv : v ∈ s.vacancies) {C : Finset V} (hC : Present (G := G) s.right C)
    (hvC : v ∈ C)
    (hsole : ∀ (right : Bool) D, Present (G := G) (s.side right) D →
      ¬ (if right then s.swap.OptionalLeft D else s.OptionalLeft D) →
      v ∈ D → right = true ∧ D = C) :
    Incidence (G := G) s.right v C ∧ (nb G s.right v).card = 4 ∧ s.OpenLeft v := by
  have hi := (incidence_iff_present hG (primary_swap hs) hv).mpr ⟨hC, hvC⟩
  have ho : s.OpenLeft v := by
    by_contra hn
    unfold OpenLeft FiveFree at hn
    push Not at hn
    obtain ⟨K, hKD, hK⟩ := hn
    let D := fiveClass G K
    have hiD : Incidence (G := G) s.left v D := ⟨K, hKD, hK, rfl⟩
    have hnO : ¬ s.OptionalLeft D := fun h => optional_not_incident hG hv h hiD
    obtain ⟨hp, hvD⟩ := (incidence_iff_present hG hs hv).mp hiD
    exact Bool.false_ne_true (hsole false D hp hnO hvD).1
  exact ⟨hi, (open_fill hG hs hv ho).2.1, ho⟩


lemma FirstFamily.l46_direct (F : FirstFamily G) (hG : Host G) {s : State G}
    (hs : s ∈ F.carrier) (hfull : s.vacancies = ∅) {x y : V} (hx : x ∈ s.left)
    (hf : s.FreeLeft x) (hr : s.ReleasableLeft x) (hy : y ∈ nb G s.right x)
    (hsole : ∀ (right : Bool) D, Present (G := G) (s.side right) D →
      ¬ (if right then s.swap.OptionalLeft D else s.OptionalLeft D) → y ∈ D →
      right = true ∧ D = fiveClass G (insert x (nb G s.right x))) :
    ∃ t ∈ F.carrier, s.DirectReplacement t x y := by
  let p := s.vacateLeft hx
  have hp := F.closed hs (FirstStep.releaseLeft hx hfull hf hr)
  have hxV : x ∈ p.vacancies := mem_insert_self _ _
  let Q := nb G s.right x
  have hQ : Pack G Q := (releasable_support hG (F.primary s hs) hx hr).2.2.2.1
  have hK := pack_extend hQ (fun h => (mem_nb.mp h).2.ne rfl) (fun a ha => (mem_nb.mp ha).2)
  have hKD : insert x Q ⊆ insert x p.swap.left := insert_subset_insert _ (nb_sub _ _)
  have hal := (l34_four hG (primary_swap (F.primary p hp)) hxV hK hKD hQ.2).1 y
    (mem_insert_of_mem hy) (mem_nb.mp hy).2.ne.symm
  obtain ⟨r, he⟩ := ExchangeLeft.exists_of_alternative (s := p.swap) hxV (nb_sub _ _ hy) hal
  let b := r.swap
  have hstep : VacancyStep (p,x) (b,y) :=
    VacancyStep.right (by simpa only [b, swap_twice] using he) (fun ho => ho _ hKD hK)
  have hb := F.closed hp (FirstStep.exchange hstep)
  let C := fiveClass G (insert x Q)
  obtain ⟨_, hC, hn, _⟩ := F.l45_free_support hG hs hfull hx hf hr
  have hC' : Present (G := G) b.right C := (F.required s hs b hb true C hn).mp hC
  have hyC : y ∈ C := FiveReach.subset_class .refl hK (mem_insert_of_mem hy)
  have hv : y ∈ b.vacancies := he.new_vacant
  have hsole' (right : Bool) (D : Finset V) (hD : Present (G := G) (b.side right) D)
      (hreq : ¬ (if right then b.swap.OptionalLeft D else b.OptionalLeft D)) (hyD : y ∈ D) :
      right = true ∧ D = C := by
    have hreq' := fun h => hreq ((F.optional s hs b hb right D).mp h)
    exact hsole right D ((F.required s hs b hb right D hreq').mpr hD) hreq' hyD
  have ho := (l46_sole_right_incidence hG (F.primary b hb) hv hC' hyC hsole').2.2
  exact ⟨b.fillLeft hv ho, F.closed hb (FirstStep.fillLeft hv ho), BK.State.DirectReplacement.mk (hfull) (hx) (hr) ⟨r, he, hv, ho, rfl⟩⟩


def FirstFamily.Realized (F : FirstFamily G) (D C : Finset V) : Prop :=
  SpecialPair G D C ∧ ∃ s ∈ F.carrier, Present (G := G) s.right D ∧ Present (G := G) s.left C


lemma FirstFamily.l45_realized_only_required (F : FirstFamily G) (hG : Host G) {D C : Finset V}
    (hpair : F.Realized D C) {s : State G} (hs : s ∈ F.carrier) {x : V} (hx : x ∈ D ∩ C) :
    Present (G := G) s.right D ∧ ¬ s.swap.OptionalLeft D ∧
      ∀ (right : Bool) A, Present (G := G) (s.side right) A →
        ¬ (if right then s.swap.OptionalLeft A else s.OptionalLeft A) →
        x ∈ A → right = true ∧ A = D := by
  obtain ⟨hDC, t, ht, hpD, hpC⟩ := hpair
  obtain ⟨Q, hQY, hQ, K, hK, hQK, hKD⟩ := hpD
  obtain ⟨R, hRX, hR, L, hL, hRL, hLC⟩ := hpC
  have hQD : Q ⊆ D := hKD ▸ hQK.trans (FiveReach.subset_class .refl hK)
  have hRC : R ⊆ C := hLC ▸ hRL.trans (FiveReach.subset_class .refl hL)
  have hU8 : (D ∪ C).card = 8 := by
    have hsum := card_union_add_card_inter D C
    rw [hDC.sixCard, hDC.fiveClique.2, hDC.commonCard] at hsum
    omega
  have hU : R ∪ Q = D ∪ C := eq_of_subset_of_card_le
    (union_subset (hRC.trans subset_union_right) (hQD.trans subset_union_left))
    (by rw [card_union_of_disjoint (t.sepSides.mono hRX hQY), hR.2, hQ.2, hU8])
  have hCtY : (C ∩ t.right).card ≤ 1 := by
    have hsub : C ∩ t.right ⊆ C \ R := by
      intro a ha
      exact mem_sdiff.mpr ⟨(mem_inter.mp ha).1, fun h => Finset.disjoint_left.mp t.sepSides
        (hRX h) (mem_inter.mp ha).2⟩
    have h := card_sdiff_add_card_eq_card hRC
    have hc := card_le_card hsub
    rw [hR.2, hDC.fiveClique.2] at h
    omega
  have hDtX : (D ∩ t.left).card ≤ 2 := by
    have hsub : D ∩ t.left ⊆ D \ Q := by
      intro a ha
      exact mem_sdiff.mpr ⟨(mem_inter.mp ha).1, fun h => Finset.disjoint_left.mp t.sepSides
        (mem_inter.mp ha).2 (hQY h)⟩
    have h := card_sdiff_add_card_eq_card hQD
    have hc := card_le_card hsub
    rw [hQ.2, hDC.sixCard] at h
    omega
  have hAbsent (A : Finset V) (right : Bool) (hl : (A ∩ t.side right).card < 4) :
      ¬ Present (G := G) (t.side right) A := by
    rintro ⟨P, hPX, hP, E, hE, hPE, he⟩
    have hPA : P ⊆ A := he ▸ hPE.trans (FiveReach.subset_class .refl hE)
    have hc := card_le_card (show P ⊆ A ∩ t.side right from fun z hz => mem_inter.mpr ⟨hPA hz, hPX hz⟩)
    rw [hP.2] at hc
    omega
  have hDx : ¬ Present (G := G) t.left D := hAbsent D false (by change (D ∩ t.left).card < 4; omega)
  have hCy : ¬ Present (G := G) t.right C := hAbsent C true (by change (C ∩ t.right).card < 4; omega)
  have hSixReq (u : State G) : ¬ u.OptionalLeft D := by
    rintro ⟨A, hA, _⟩
    have h5 := hA.fiveClique.2
    rw [hDC.sixCard] at h5
    omega
  have hCyReq : ¬ t.swap.OptionalLeft C := by
    rintro ⟨A, hA, hAt⟩
    have hAD := hDC.l212_unique hG hA
    exact hDx (hAD ▸ hAt)
  have hxs := (F.required t ht s hs false D (hSixReq t)).not.mp hDx
  have hys := (F.required t ht s hs true C hCyReq).not.mp hCy
  have hoc : s.OptionalLeft C := (F.optional t ht s hs false C).mp
    ⟨D, hDC, ⟨Q, hQY, hQ, K, hK, hQK, hKD⟩⟩
  refine ⟨(F.required t ht s hs true D (hSixReq t.swap)).mp
    ⟨Q, hQY, hQ, K, hK, hQK, hKD⟩, hSixReq s.swap, ?_⟩
  intro right A hA hReq hxA
  obtain ⟨P, hPY, hP, E, hE, hPE, he⟩ := hA
  obtain ⟨E', hEE', hE', hxE'⟩ := mem_fiveClass.mp (he.symm ▸ hxA)
  have hxClass : A = D ∨ A = C := by
    have hEA := hEE'.class_eq.symm.trans he
    exact (hDC.l212_class hG hE' hx hxE').imp (fun h => hEA.symm.trans h) (fun h => hEA.symm.trans h)
  rcases hxClass with rfl | rfl
  · cases right
    · exact False.elim (hxs ⟨P, hPY, hP, E, hE, hPE, he⟩)
    · exact ⟨rfl, rfl⟩
  · cases right
    · exact False.elim (hReq hoc)
    · exact False.elim (hys ⟨P, hPY, hP, E, hE, hPE, he⟩)



/-- The four occupants of each paired label exhaust the eight-set in every state. -/
lemma FirstFamily.l47_exhaustion (F : FirstFamily G) (hG : Host G)
    {C D : Finset V} (hpair : F.Paired C D) {s : State G} (hs : s ∈ F.carrier) :
    (s.left ∩ C).card = 4 ∧ (s.right ∩ D).card = 4 ∧
    (s.left ∩ C) ∪ (s.right ∩ D) = C ∪ D ∧
    LabelledPack (G := G) s.left (s.left ∩ C) C ∧
    LabelledPack (G := G) s.right (s.right ∩ D) D := by
  obtain ⟨a, ha, R, x, hxR, y, hyR, hfull, hx, hR, hRX, hF, hFC, hKD, hCreq, hDreq, _, hU⟩ := hpair
  let Q := nb G a.right x
  have hxX := hRX hxR
  have hQ : Pack G Q := (releasable_support hG (F.primary a ha) hxX hx).2.2.2.1
  have hK : Five G (insert x Q) :=
    pack_extend hQ (fun h => (mem_nb.mp h).2.ne rfl) (fun a ha => (mem_nb.mp ha).2)
  have hPC : Present (G := G) a.left C := ⟨R, hRX, hR, insert y R, hF, subset_insert _ _, hFC⟩
  have hPD : Present (G := G) a.right D := ⟨Q, nb_sub _ _, hQ, insert x Q, hK, subset_insert _ _, hKD⟩
  have hRCa : a.left ∩ C = R := by
    rw [inter_comm, ← hFC]
    exact (l41_extension_class hG (F.primary a ha) hfull hR hRX hxR hx hyR hF).2
  have hQDa : a.right ∩ D = Q := by
    let b := a.vacateLeft hxX
    have hb := primary_swap (primary_vacate (F.primary a ha) hxX hx)
    have hv : x ∈ b.swap.vacancies := mem_insert_self _ _
    have hi : Incidence (G := G) b.swap.left x D :=
      ⟨insert x Q, insert_subset_insert _ (nb_sub _ _), hK, hKD⟩
    exact (l44_at_four hG hb hv hi hQ.2).1
  have h1 := F.l44_occupant_count hG ha hs false hPC hCreq
  have h2 := F.l44_occupant_count hG ha hs true hPD hDreq
  change (a.left ∩ C).card = (s.left ∩ C).card at h1
  change (a.right ∩ D).card = (s.right ∩ D).card at h2
  rw [hRCa, hR.2] at h1
  rw [hQDa, hQ.2] at h2
  have forward {side C : Finset V} (h : Present (G := G) side C)
      (h4 : (side ∩ C).card = 4) : LabelledPack (G := G) side (side ∩ C) C := by
    obtain ⟨P, hPX, hP, L, hL, hPL, he⟩ := h
    have hPC : P ⊆ C := he ▸ hPL.trans (FiveReach.subset_class .refl hL)
    have hE : P = side ∩ C := eq_of_subset_of_card_le (fun x hx => mem_inter.mpr ⟨hPX hx, hPC hx⟩)
      (by rw [hP.2, h4])
    exact hE ▸ ⟨hPX, hP, L, hL, hPL, he⟩
  have hpresC := (F.required a ha s hs false C hCreq).mp hPC
  have hpresD := (F.required a ha s hs true D hDreq).mp hPD
  refine ⟨h1.symm, h2.symm, ?_, forward hpresC h1.symm, forward hpresD h2.symm⟩
  apply eq_of_subset_of_card_le (union_subset (inter_subset_right.trans subset_union_left)
    (inter_subset_right.trans subset_union_right))
  rw [card_union_of_disjoint (s.sepSides.mono inter_subset_left inter_subset_left), ← h1, ← h2,
    hU, card_union_of_disjoint (a.sepSides.mono hRX (nb_sub _ _)), hR.2, hQ.2]

/-- A vacancy in the first family never lies in a paired eight-set. -/
lemma FirstFamily.l47_no_vacancy (F : FirstFamily G) (hG : Host G)
    {C D : Finset V} (hpair : F.Paired C D) {s : State G} (hs : s ∈ F.carrier) :
    Disjoint (C ∪ D) s.vacancies := by
  have he := (F.l47_exhaustion hG hpair hs).2.2.1
  apply Finset.disjoint_left.mpr
  intro x hx hv
  rcases mem_union.mp (he.symm ▸ hx) with hl | hr
  · exact Finset.disjoint_left.mp s.sepLeft (mem_inter.mp hl).1 hv
  · exact Finset.disjoint_left.mp s.sepRight (mem_inter.mp hr).1 hv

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
        (BK.SpecialPair.mk (hA) (hA6) (hL) (hBL ▸ (show (A ∩ B).card = 3 by omega)) ⟨E, hE, hEA, fun h => hne (heA.symm.trans (h.trans heB))⟩))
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


lemma l48_anchored_four {s : State G} (hG : Host G) (hs : s.Primary)
    {v q : V} (hv : v ∈ s.vacancies) (hv1 : s.vacancies.card ≤ 1)
    {C A T : Finset V} (hC : C = A ∪ T) (hc : Core G A T)
    (hmax : ∀ x, (∀ a ∈ A, G.Adj x a) → x ∈ T)
    (hI : Incidence (G := G) s.left v C)
    (hP : LabelledPack (G := G) s.left (s.left ∩ C) C)
    (hq : q ∈ s.left ∩ T) : (nb G s.left v).card = 4 := by
  have hvC := ((incidence_iff_present hG hs hv).mp hI).2
  have hqP : q ∈ s.left ∩ C := mem_inter.mpr
    ⟨(mem_inter.mp hq).1, hC.symm ▸ mem_union_right _ (mem_inter.mp hq).2⟩
  have hvq := (l35 hG hs hv hP hvC).1 q hqP
  have hvA : v ∈ A := (mem_union.mp (hC ▸ hvC)).resolve_right
    (fun h => hc.hT v h q (mem_inter.mp hq).2 hvq)
  obtain ⟨z, hzT, hzne⟩ : ∃ z ∈ T, z ∉ ({q} : Finset V) := by
    have hn : ¬ T ⊆ {q} := fun h => by
      have hh := card_le_card h
      rw [card_singleton] at hh
      have := hc.t2
      omega
    exact not_subset.mp hn
  have hzq : z ≠ q := fun e => hzne (mem_singleton.mpr e)
  have hzC : z ∈ C := hC.symm ▸ mem_union_right _ hzT
  have hzX : z ∉ s.left := fun h => hc.hT z hzT q (mem_inter.mp hq).2
    (hP.2.1.1 z (mem_inter.mpr ⟨h, hzC⟩) q hqP hzq)
  have hvz : v ≠ z := fun e => Finset.disjoint_left.mp hc.disj hvA (e.symm ▸ hzT)
  have hzV : z ∉ s.vacancies := fun h => hvz (card_le_one.mp hv1 v hv z h)
  have hzY : z ∈ s.right := by
    have h : z ∈ s.left ∪ s.right ∪ s.vacancies := s.cover.symm ▸ mem_univ _
    exact (mem_union.mp ((mem_union.mp h).resolve_right hzV)).resolve_left hzX
  have hl := vacancy_contacts_left hs hv
  have hr := vacancy_contacts_right hs hv
  have hdeg : (nb G s.left v).card + (nb G s.right v).card ≤ 9 := by
    have hd := s.sepSides.mono (nb_sub (G := G) s.left v) (nb_sub (G := G) s.right v)
    rw [← card_union_of_disjoint hd]
    exact (card_le_card (union_subset (nb_mono (subset_univ _) _) (nb_mono (subset_univ _) _))).trans
      (hG.deg v)
  by_contra hn
  have hr4 : (nb G s.right v).card = 4 := by omega
  let R := nb G s.right v
  have hzR : z ∈ R := mem_nb.mpr ⟨hzY, hc.hCT v hvA z hzT⟩
  have hvR : v ∉ R := fun h => (mem_nb.mp h).2.ne rfl
  have hK := pack_extend (Q := R) ⟨hr.2 hr4, hr4⟩ hvR (fun x hx => (mem_nb.mp hx).2)
  obtain ⟨L, hLD, hL, hLC⟩ := hI
  have hvL := five_contains_vacancy hL hLD
  have hLsub := hLC ▸ FiveReach.subset_class .refl hL
  have hKsub : insert v R ⊆ C := by
    rw [hC]
    by_contra h
    have hsub : {v,z} ⊆ insert v R ∩ (A ∪ T) := by
      intro a ha
      rcases eq_or_of_mem_pair ha with rfl | rfl
      · exact mem_inter.mpr ⟨mem_insert_self _ _, mem_union_left _ hvA⟩
      · exact mem_inter.mpr ⟨mem_insert_of_mem hzR, mem_union_right _ hzT⟩
    have hh := card_le_card hsub
    rw [card_pair hvz] at hh
    have := hc.l28_2 hG hmax hK.1 hK.2 h ⟨v, mem_inter.mpr ⟨mem_insert_self _ _, hvA⟩⟩
    omega
  have hInter : L ∩ insert v R = {v} := by
    ext a
    simp only [mem_inter, mem_insert, mem_singleton]
    refine ⟨?_, fun e => ⟨e.symm ▸ hvL, Or.inl e⟩⟩
    rintro ⟨haL, ha | haR⟩
    · exact ha
    · rcases mem_insert.mp (hLD haL) with h | hx
      · exact h
      · exact False.elim (Finset.disjoint_left.mp s.sepSides hx (nb_sub _ _ haR))
  have hcard := card_union_add_card_inter L (insert v R)
  have hU := card_le_card (union_subset hLsub hKsub)
  rw [hInter, card_singleton, hL.2, hK.2] at hcard
  have h8 : C.card ≤ 8 := by rw [← hLC]; exact hG.class_card hL
  omega



private lemma FirstFamily.anchor_allowed (F : FirstFamily G) (hG : Host G)
    {s : State G} (hs : s ∈ F.carrier) {H : Bool → Finset V} (ha : F.Anchors H)
    (hHs : Holds H s) {v : V} (hv : v ∈ s.vacancies) (right : Bool)
    {K : Finset V} (hK : Five G K) (hKD : K ⊆ insert v (s.side right)) :
    let b := s.orient right
    (∃ w ∈ K.erase v, w ∉ H right ∧ b.AlternativeLeft v w) ∧
    ((nb G (s.side right) v).card = 4 →
      ∃ w ∈ K.erase v, ∃ w' ∈ K.erase v, w ≠ w' ∧ w ∉ H right ∧ w' ∉ H right ∧
        b.AlternativeLeft v w ∧ b.AlternativeLeft v w') := by
  let b := s.orient right
  have hbL := orient_left s right
  have hbP : b.Primary := by cases right; exact F.primary s hs; exact primary_swap (F.primary s hs)
  have hbV : b.vacancies = s.vacancies := by cases right <;> rfl
  have hvb : v ∈ b.vacancies := hbV.symm ▸ hv
  have h1 : b.vacancies.card ≤ 1 := by rw [hbV]; exact F.one_vacancy s hs
  have hKD' : K ⊆ insert v b.left := hbL.symm ▸ hKD
  have hbB : ¬ b.OpenLeft v := fun h => h K hKD' hK
  let C := fiveClass G K
  have hI : Incidence (G := G) b.left v C := ⟨K, hKD', hK, rfl⟩
  have hheld w (hw : w ∈ H right) (hm : b.AlternativeLeft v w) :
      ha.label right w = C ∧ (nb G (s.side right) v).card = 4 := by
    have hwL : w ∈ b.left := hbL.symm ▸ hHs right hw
    obtain ⟨t, he⟩ := ExchangeLeft.exists_of_alternative hvb hwL hm
    have hP : LabelledPack (G := G) b.left (b.left ∩ ha.label right w) (ha.label right w) := by
      rw [show b.left = s.side right from hbL]
      exact F.l44_active_pack hG hs (ha.active right w hw)
    obtain ⟨A, T, hAT, hcore, hwT, hmax⟩ := ha.tipFor right w hw
    have hwC : w ∈ ha.label right w := hAT.symm ▸ mem_union_right _ hwT
    have hI' := (he.l37_occupants hG hbP hbB ⟨_, hP⟩).2 (Or.inr hwC)
    have heq := incidence_unique hG hbP hvb hI'.1 hI
    have hw' : w ∈ b.left ∩ T := mem_inter.mpr ⟨hwL, hwT⟩
    have h4 := l48_anchored_four hG hbP hvb h1 (heq.symm.trans hAT) hcore hmax hI (heq ▸ hP) hw'
    exact ⟨heq, hbL ▸ h4⟩
  have two (h4 : (nb G (s.side right) v).card = 4) :
      ∃ w ∈ K.erase v, ∃ w' ∈ K.erase v, w ≠ w' ∧ w ∉ H right ∧ w' ∉ H right ∧
        b.AlternativeLeft v w ∧ b.AlternativeLeft v w' := by
    have hall := (l34_four hG hbP hvb hK hKD' (hbL.symm ▸ h4)).1
    have hle : (K.erase v ∩ H right).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hxK, hxH⟩ := mem_inter.mp hx
      obtain ⟨hyK, hyH⟩ := mem_inter.mp hy
      exact ha.distinct right hxH hyH
        ((hheld x hxH (hall x (mem_of_mem_erase hxK) (mem_erase.mp hxK).1)).1.trans
          (hheld y hyH (hall y (mem_of_mem_erase hyK) (mem_erase.mp hyK).1)).1.symm)
    have h4K : (K.erase v).card = 4 := by rw [card_erase_of_mem (five_contains_vacancy hK hKD'), hK.2]
    have hsize : 2 ≤ ((K.erase v) \ H right).card := by rw [card_sdiff, inter_comm]; omega
    obtain ⟨w, w', hw, hw', hn⟩ := one_lt_card_iff.mp hsize
    obtain ⟨hwK, hwH⟩ := mem_sdiff.mp hw
    obtain ⟨hwK', hwH'⟩ := mem_sdiff.mp hw'
    exact ⟨w, hwK, w', hwK', hn, hwH, hwH',
      hall w (mem_of_mem_erase hwK) (mem_erase.mp hwK).1,
      hall w' (mem_of_mem_erase hwK') (mem_erase.mp hwK').1⟩
  refine ⟨?_, two⟩
  by_cases e : (nb G (s.side right) v).card = 4
  · obtain ⟨w, hw, w', hw', hn, hwH, _, hm, _⟩ := two e
    exact ⟨w, hw, hwH, hm⟩
  · obtain ⟨w, hw, hm⟩ := exists_alternative hG hbP hvb hK hKD'
    exact ⟨w, hw, fun h => e (hheld w h hm).2, hm⟩

private lemma anchored_exchange {s t : State G} {v w : V} {right : Bool} {H : Bool → Finset V}
    (h : (s.orient right).ExchangeLeft t v w) (hb : ¬ (s.orient right).OpenLeft v)
    (hs : Holds H s) (hw : w ∉ H right) :
    VacancyStep (s,v) (t.orient right,w) ∧ Holds H (t.orient right) := by
  have keep : H right ⊆ t.left := by
    intro a ha
    rw [h.left_eq]
    exact mem_erase.mpr ⟨fun e => hw (e ▸ ha),
      mem_insert_of_mem (orient_left s right |>.symm ▸ hs right ha)⟩
  cases right
  · exact ⟨VacancyStep.left h hb, fun b => by
      cases b
      · exact keep
      · exact (show H true ⊆ t.right from (show t.right = s.right from h.right_eq).symm ▸ hs true)⟩
  · refine ⟨VacancyStep.right (by simpa only [orient, Bool.true_eq, if_true, swap_twice] using h) hb, fun b => ?_⟩
    cases b
    · exact (show H false ⊆ t.right from (show t.right = s.left from h.right_eq).symm ▸ hs false)
    · exact keep


def AnchorStep (F : FirstFamily G) (H : Bool → Finset V) (a b : Position G) : Prop :=
  VacancyStep a b ∧ b.1 ∈ F.carrier ∧ Holds H b.1



private lemma FirstFamily.active_required (F : FirstFamily G) (hG : Host G)
    {s : State G} (hs : s ∈ F.carrier) {right : Bool} {C : Finset V} (h : F.Active right C) :
    ¬ (if right then s.swap.OptionalLeft C else s.OptionalLeft C) := by
  obtain ⟨t, ht, v, hv, hi, h4⟩ := h
  have hno : ¬ (if right then t.swap.OptionalLeft C else t.OptionalLeft C) := by
    cases right
    · exact fun h => optional_not_incident hG hv h hi
    · exact fun h => optional_not_incident hG (s := t.swap) hv h hi
  exact fun ho => hno ((F.optional t ht s hs right C).mpr ho)


lemma FirstFamily.l48_closed_small (F : FirstFamily G) (hG : Host G)
    {H : Bool → Finset V} (ha : F.Anchors H)
    (hmax : ∀ t ∈ F.carrier, Holds H t → ∀ (right : Bool) {C A T : Finset V},
      F.Active right C → C = A ∪ T → Core G A T →
      (∀ z, (∀ a ∈ A, G.Adj z a) → z ∈ T) →
      ∀ x ∈ t.side right ∩ T, x ∈ H right)
    {s : State G} (hs : s ∈ F.carrier) (hHs : Holds H s)
    {v : V} (hv : v ∈ s.vacancies) (hc : Closed (s,v)) (right : Bool) {C : Finset V}
    (hi : Incidence (G := G) (s.side right) v C) : C.card ≤ 6 := by
  let b := s.orient right
  have hbL := orient_left s right
  have hbP : b.Primary := by cases right; exact F.primary s hs; exact primary_swap (F.primary s hs)
  have hvb : v ∈ b.vacancies := by cases right <;> exact hv
  have hbc : Closed (b,v) := by
    cases right
    · exact hc
    · exact ⟨hc.2, by change ¬ s.swap.swap.OpenLeft v; rw [swap_twice]; exact hc.1⟩
  obtain ⟨K, hKD, hK, hKC⟩ := hi
  have hKDb : K ⊆ insert v b.left := hbL.symm ▸ hKD
  have hvK := five_contains_vacancy hK hKDb
  have hvC := FiveReach.subset_class .refl hK hvK
  by_contra hn
  have h7 : 7 ≤ (fiveClass G K).card := by rw [hKC]; omega
  rcases (hG.l29 hK).1 with ⟨hclq, _, _⟩ | ⟨A, T, he, hcore, hTipMax⟩
  · obtain ⟨L, hLD, hL⟩ := blocked_five hbc.2
    obtain ⟨Q, hqv, hqC, hq7⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hvC)
      (by simp : ({v} : Finset V).card ≤ 7) h7
    have hI := opposite_five_inter hK hL hKDb hLD
    have hd := (hG.l210_one hK hL (by rw [hI, card_singleton])).1 Q (hclq.sub hqC) hq7
    exact Finset.disjoint_left.mp hd (mem_union_left _ hvK) (hqv (mem_singleton_self _))
  · have hvT := closed_large_class_tip hG hK hKDb hbc he hcore hTipMax h7
    obtain ⟨w, hwK, hwH, hm⟩ := (F.anchor_allowed hG hs ha hHs hv right hK hKD).1
    have hwL : w ∈ b.left := (mem_insert.mp (hKDb (mem_of_mem_erase hwK))).resolve_left (mem_erase.mp hwK).1
    obtain ⟨t, hx⟩ := ExchangeLeft.exists_of_alternative hvb hwL hm
    let u := t.orient right
    have huL : u.side right = t.left := by cases right <;> rfl
    obtain ⟨hStep, huH⟩ := anchored_exchange (right := right) hx hbc.1 hHs hwH
    have hu := F.closed hs (FirstStep.exchange hStep)
    have htP := hx.primary hbP
    have hwv := hx.new_vacant
    have hKDt := hx.completion_eq.symm ▸ hKDb
    have hwK' := mem_of_mem_erase hwK
    have hwC : w ∈ A ∪ T := he ▸ FiveReach.subset_class .refl hK hwK'
    have hvw := hK.1 v hvK w hwK' (mem_erase.mp hwK).1.symm
    have hwA := (mem_union.mp hwC).resolve_right (fun hwT => hcore.hT v hvT w hwT hvw)
    have ho : t.swap.OpenLeft w := by
      by_contra h
      have hc : Closed (t,w) := ⟨fun o => o K hKDt hK, h⟩
      exact Finset.disjoint_left.mp hcore.disj hwA
        (closed_large_class_tip hG hK hKDt hc he hcore hTipMax h7)
    have h4 := (open_fill hG (primary_swap htP) hwv ho).2.1
    have huV : u.vacancies = t.vacancies := by cases right <;> rfl
    have hIu : Incidence (G := G) (u.side right) w C := ⟨K, huL.symm ▸ hKDt, hK, hKC⟩
    have hActive : F.Active right C := ⟨u, hu, w, huV.symm ▸ hwv, hIu, huL.symm ▸ h4⟩
    have hvL : v ∈ u.side right := by
      rw [huL, hx.left_eq]
      exact mem_erase.mpr ⟨hvw.ne, mem_insert_self _ _⟩
    have hvH := hmax u hu huH right hActive (hKC.symm.trans he) hcore hTipMax v
      (mem_inter.mpr ⟨hvL, hvT⟩)
    have hvS : v ∈ s.side right := hHs right hvH
    cases right
    · exact Finset.disjoint_left.mp s.sepLeft hvS hv
    · exact Finset.disjoint_left.mp s.sepRight hvS hv



private lemma FirstFamily.held_release {s : State G} (F : FirstFamily G) (hG : Host G)
    (hs : s ∈ F.carrier) {H : Bool → Finset V} (ha : F.Anchors H) (hH : Holds H s)
    (right : Bool) {x : V} (hx : x ∈ (s.orient right).left) (hf : (s.orient right).FreeLeft x)
    (hr : (s.orient right).ReleasableLeft x) (hfull : s.vacancies = ∅) :
    let b := s.orient right
    let r := (b.vacateLeft hx).orient right
    r ∈ F.carrier ∧ Holds H r ∧ x ∈ r.vacancies ∧
      r.side (!right) = b.right ∧ ¬ x ∈ H (!right) := by
  let b := s.orient right
  let r := (b.vacateLeft hx).orient right
  have hxH : x ∉ H right := by
    intro h
    have hAct := ha.active right x h
    have hp := F.l44_active_pack hG hs hAct
    have hn := F.active_required hG hs hAct
    obtain ⟨A, T, he, hCore, hxT, _⟩ := ha.tipFor right x h
    have hxC : x ∈ ha.label right x := he.symm ▸ mem_union_right _ hxT
    cases right
    · exact hf _ ⟨_, hp⟩ hn hxC
    · exact hf _ ⟨_, hp⟩ hn hxC
  have h1 : H right ⊆ b.left.erase x := by
    intro a ha
    exact mem_erase.mpr ⟨fun e => hxH (e ▸ ha), (orient_left s right).symm ▸ hH right ha⟩
  have hn : x ∉ H (!right) := by
    intro h
    have hxB := hH (!right) h
    cases right
    · exact Finset.disjoint_left.mp s.sepSides hx hxB
    · exact Finset.disjoint_left.mp s.sepSides hxB hx
  have hstep : FirstStep s r := by
    cases right
    · exact FirstStep.releaseLeft hx hfull hf hr
    · exact FirstStep.releaseRight hx hfull hf hr
  have hrH : Holds H r := by
    cases right
    · intro b
      cases b
      · exact h1
      · exact hH true
    · intro b
      cases b
      · exact hH false
      · exact h1
  have hxV : x ∈ r.vacancies := by cases right <;> exact mem_insert_self _ _
  have er : r.side (!right) = b.right := by cases right <;> rfl
  exact ⟨F.closed hs hstep, hrH, hxV, er, hn⟩


lemma FirstFamily.l48_potential_universal (F : FirstFamily G) (hG : Host G)
    {H : Bool → Finset V} (ha : F.Anchors H) (hmax : F.MaximalTips H)
    {s : State G} (hs : s ∈ F.carrier) (hH : Holds H s) (hfull : s.vacancies = ∅)
    (right : Bool) {x : V} (hx : x ∈ (s.orient right).left) (hf : (s.orient right).FreeLeft x)
    (hr : (s.orient right).ReleasableLeft x) :
    let Q := nb G (s.orient right).right x
    let C := fiveClass G (insert x Q)
    UniversalIn (G := G) C x ∧ ∀ y ∈ Q, y ∉ H (!right) → UniversalIn (G := G) C y := by
  let b := s.orient right
  let r := (b.vacateLeft hx).orient right
  obtain ⟨hrF, hrH, hxV, hrY, hxNH⟩ := F.held_release hG hs ha hH right hx hf hr hfull
  have hbP : b.Primary := by cases right; exact F.primary s hs; exact primary_swap (F.primary s hs)
  let Q := nb G b.right x
  let K := insert x Q
  let C := fiveClass G K
  have hQ : Pack G Q := (releasable_support hG hbP hx hr).2.2.2.1
  have hK : Five G K := pack_extend hQ (fun h => (mem_nb.mp h).2.ne rfl) (fun a ha => (mem_nb.mp ha).2)
  have rKD : K ⊆ insert x (r.side (!right)) := hrY.symm ▸ insert_subset_insert _ (nb_sub _ _)
  have hActive : F.Active (!right) C := ⟨r, hrF, x, hxV, ⟨K, rKD, hK, rfl⟩, hrY.symm ▸ hQ.2⟩
  have hxC : x ∈ C := FiveReach.subset_class .refl hK (mem_insert_self _ _)
  have hQC : Q ⊆ C := (subset_insert _ _).trans (FiveReach.subset_class .refl hK)
  rcases (hG.l29 hK).1 with ⟨hC, _, _⟩ | ⟨A,T,he,hCore,hMax⟩
  · exact ⟨⟨hxC, fun a ha h => hC x hxC a ha h.symm⟩,
      fun y hy _ => ⟨hQC hy, fun a ha h => hC y (hQC hy) a ha h.symm⟩⟩
  · have fromCore (y : V) (hy : y ∈ A) : UniversalIn (G := G) C y := by
      change UniversalIn (G := G) (fiveClass G K) y
      rw [he]
      exact ⟨mem_union_left _ hy, fun a ha hn => hCore.u y hy a ha hn⟩
    refine ⟨fromCore x ?_, fun y hy hn => fromCore y ?_⟩
    · apply (mem_union.mp (he ▸ (show x ∈ fiveClass G K from hxC))).resolve_right
      intro hxTip
      obtain ⟨w, hw, hwH, hm⟩ := (F.anchor_allowed hG hrF ha hrH hxV (!right) hK rKD).1
      have hbL := orient_left r (!right)
      have hKD' : K ⊆ insert x (r.orient (!right)).left := hbL.symm ▸ rKD
      have hxV' : x ∈ (r.orient (!right)).vacancies := by cases right <;> exact hxV
      have hwL : w ∈ (r.orient (!right)).left :=
        (mem_insert.mp (hKD' (mem_of_mem_erase hw))).resolve_left (mem_erase.mp hw).1
      obtain ⟨t, h⟩ := ExchangeLeft.exists_of_alternative hxV' hwL hm
      have hb : ¬ (r.orient (!right)).OpenLeft x := fun h => h K hKD' hK
      obtain ⟨hStep, hHold⟩ := anchored_exchange h hb hrH hwH
      have htF := F.closed hrF (FirstStep.exchange hStep)
      have huL : (t.orient (!right)).side (!right) = t.left := by cases right <;> rfl
      have hxL : x ∈ (t.orient (!right)).side (!right) := by
        rw [huL, h.left_eq]
        exact mem_erase.mpr ⟨hm.1.symm, mem_insert_self _ _⟩
      exact hxNH (hmax _ htF hHold (!right) hActive he hCore hMax x (mem_inter.mpr ⟨hxL, hxTip⟩))
    · apply (mem_union.mp (he ▸ (show y ∈ fiveClass G K from hQC hy))).resolve_right
      intro htip
      exact hn (hmax r hrF hrH (!right) hActive he hCore hMax y
        (mem_inter.mpr ⟨hrY.symm ▸ nb_sub _ _ hy, htip⟩))


lemma FirstFamily.l48_large_direct (F : FirstFamily G) (hG : Host G)
    {H : Bool → Finset V} (ha : F.Anchors H) (hmax : F.MaximalTips H)
    {s : State G} (hs : s ∈ F.carrier) (hH : Holds H s) (hfull : s.vacancies = ∅)
    (right : Bool) {x y : V} (hx : x ∈ (s.orient right).left) (hf : (s.orient right).FreeLeft x)
    (hr : (s.orient right).ReleasableLeft x) (hy : y ∈ nb G (s.orient right).right x)
    (hyH : y ∉ H (!right)) (h7 : 7 ≤ (fiveClass G (insert x (nb G (s.orient right).right x))).card) :
    ∃ t ∈ F.carrier, Holds H t ∧ (s.orient right).DirectReplacement (t.orient right) x y := by
  let b := s.orient right
  let r := (b.vacateLeft hx).orient right
  obtain ⟨hrF, hrH, hxV, hrY, hxNH⟩ := F.held_release hG hs ha hH right hx hf hr hfull
  have hbP : b.Primary := by cases right; exact F.primary s hs; exact primary_swap (F.primary s hs)
  let Q := nb G b.right x
  let K := insert x Q
  let C := fiveClass G K
  have hQ : Pack G Q := (releasable_support hG hbP hx hr).2.2.2.1
  have hK : Five G K := pack_extend hQ (fun h => (mem_nb.mp h).2.ne rfl) (fun a ha => (mem_nb.mp ha).2)
  have er : r.orient (!right) = (b.vacateLeft hx).swap := by
    cases right
    · rfl
    · rfl
  have hKD : K ⊆ insert x (r.orient (!right)).left := by
    rw [orient_left, hrY]
    exact insert_subset_insert _ (nb_sub _ _)
  have hxV' : x ∈ (r.orient (!right)).vacancies := by cases right <;> exact hxV
  have hrP : (r.orient (!right)).Primary := by
    rw [er]
    exact primary_swap (primary_vacate hbP hx hr)
  have h4 : (nb G (r.orient (!right)).left x).card = 4 := by rw [orient_left, hrY]; exact hQ.2
  have hm := (l34_four hG hrP hxV' hK hKD h4).1 y (mem_insert_of_mem hy) (mem_nb.mp hy).2.ne.symm
  have hyL : y ∈ (r.orient (!right)).left := by rw [orient_left, hrY]; exact nb_sub _ _ hy
  obtain ⟨p, he⟩ := ExchangeLeft.exists_of_alternative hxV' hyL hm
  let u := p.orient (!right)
  obtain ⟨hstep, huH⟩ := anchored_exchange (right := !right) he (fun h => h K hKD hK) hrH hyH
  have huF := F.closed hrF (FirstStep.exchange hstep)
  have hyV : y ∈ u.vacancies := by cases right <;> exact he.new_vacant
  have hK' : K ⊆ insert y p.left := he.completion_eq.symm ▸ hKD
  have hUL : u.side (!right) = p.left := by cases right <;> rfl
  have hI : Incidence (G := G) (u.side (!right)) y C := ⟨K, hUL.symm ▸ hK', hK, rfl⟩
  have ho : p.swap.OpenLeft y := by
    by_contra hn
    have hc : Closed (p,y) := ⟨fun h => h K hK' hK, hn⟩
    have hc' : Closed (u,y) := by
      cases right
      · exact ⟨hc.2, by simpa only [u, Bool.not_false, orient, Bool.true_eq, if_true, swap_twice] using hc.1⟩
      · exact hc
    have h6 := F.l48_closed_small hG ha hmax huF huH hyV hc' (!right) hI
    change 7 ≤ C.card at h7
    omega
  let t := (p.swap.fillLeft he.new_vacant ho).orient right
  have hstep' : FirstStep u t := by
    cases right
    · change FirstStep p.swap (p.swap.fillLeft he.new_vacant ho)
      exact FirstStep.fillLeft (s := p.swap) he.new_vacant ho
    · exact FirstStep.fillRight he.new_vacant ho
  have htH : Holds H t := by
    intro b'
    cases right <;> cases b'
    · exact (huH false).trans (subset_insert _ _)
    · exact huH true
    · exact huH false
    · exact (huH true).trans (subset_insert _ _)
  have ht : t.orient right = p.swap.fillLeft he.new_vacant ho := by
    cases right
    · rfl
    · exact swap_twice _
  have hbFull : b.vacancies = ∅ := by cases right <;> exact hfull
  have he' : (b.vacateLeft hx).swap.ExchangeLeft p x y := er ▸ he
  exact ⟨t, F.closed huF hstep', htH, BK.State.DirectReplacement.mk (hbFull) (hx) (hr) ⟨p, he', he.new_vacant, ho, ht⟩⟩


end State

end

end BK

namespace BK

open Finset
open scoped Classical

noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace State


/-- The support of any free releasable is the occupant set of an active label. -/
lemma FirstFamily.active_free_support (F : FirstFamily G) (hG : Host G)
    {s : State G} (hs : s ∈ F.carrier) (hfull : s.vacancies = ∅)
    {x : V} (hx : x ∈ s.left) (hf : s.FreeLeft x) (hr : s.ReleasableLeft x) :
    let C := fiveClass G (insert x (nb G s.right x))
    F.Active true C ∧ s.right ∩ C = nb G s.right x := by
  let Q := nb G s.right x
  let K := insert x Q
  have hA := (F.l45_free_support hG hs hfull hx hf hr).1
  have hQ := (releasable_support hG (F.primary s hs) hx hr).2.2.2.1
  have hxQ : x ∉ Q := fun h => (mem_nb.mp h).2.ne rfl
  have hK : Five G K := pack_extend hQ hxQ (fun a ha => (mem_nb.mp ha).2)
  refine ⟨hA, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · exact fun a ha => mem_inter.mpr ⟨nb_sub _ _ ha,
      FiveReach.subset_class .refl hK (mem_insert_of_mem ha)⟩
  · rw [show (s.right ∩ fiveClass G K).card = 4 from F.l44_active_card hG hs hA, hQ.2]



lemma FirstFamily.sole_required_invariant (F : FirstFamily G) {s t : State G}
    (hs : s ∈ F.carrier) (ht : t ∈ F.carrier) {v : V} {i : RequiredLabel V}
    (hi : s.SoleRequiredAt v i) : t.SoleRequiredAt v i := by
  have inv (j : RequiredLabel V) : s.RequiredAt j ↔ t.RequiredAt j := by
    obtain ⟨b, C⟩ := j
    have ho := F.optional s hs t ht b C
    constructor
    · exact fun ⟨hp, hn⟩ => ⟨(F.required s hs t ht b C hn).mp hp, fun h => hn (ho.mpr h)⟩
    · exact fun ⟨hp, hn⟩ => ⟨(F.required t ht s hs b C hn).mp hp, fun h => hn (ho.mp h)⟩
  exact ⟨(inv i).mp hi.1, hi.2.1, fun j hj hv => hi.2.2 j ((inv j).mpr hj) hv⟩

lemma FirstFamily.free_sole_required (F : FirstFamily G) (hG : Host G)
    {s : State G} (hs : s ∈ F.carrier) (hfull : s.vacancies = ∅)
    {x : V} (hx : x ∈ s.left) (hf : s.FreeLeft x) (hr : s.ReleasableLeft x) :
    s.SoleRequiredAt x (true, fiveClass G (insert x (nb G s.right x))) := by
  let Q := nb G s.right x
  let C := fiveClass G (insert x Q)
  obtain ⟨_, hP, hn, hsole⟩ := F.l45_free_support hG hs hfull hx hf hr
  have hQ := (releasable_support hG (F.primary s hs) hx hr).2.2.2.1
  have hK : Five G (insert x Q) :=
    pack_extend hQ (fun h => (mem_nb.mp h).2.ne rfl) (fun _ ha => (mem_nb.mp ha).2)
  exact ⟨⟨hP, hn⟩, FiveReach.subset_class .refl hK (mem_insert_self _ _),
    fun ⟨b, D⟩ hD hxD => Prod.ext (hsole b D hD.1 hD.2 hxD).1 (hsole b D hD.1 hD.2 hxD).2⟩

lemma FirstFamily.realized_sole_required (F : FirstFamily G) (hG : Host G)
    {s : State G} (hs : s ∈ F.carrier) {D C : Finset V} (hr : F.Realized D C)
    {v : V} (hv : v ∈ D ∩ C) : s.SoleRequiredAt v (true, D) := by
  obtain ⟨hP, hn, hsole⟩ := F.l45_realized_only_required hG hr hs hv
  exact ⟨⟨hP, hn⟩, (mem_inter.mp hv).1,
    fun ⟨b, A⟩ hA hvA => Prod.ext (hsole b A hA.1 hA.2 hvA).1 (hsole b A hA.1 hA.2 hvA).2⟩



lemma SpecialPair.exists_split {D K : Finset V} (hG : Host G) (h : SpecialPair G D K) :
    Nonempty (SpecialSplit (G := G) D) := by
  let L := D ∩ K
  let M := D \ L
  have hl : L ⊆ D := inter_subset_left
  refine ⟨BK.State.SpecialSplit.mk L M disjoint_sdiff ?_ h.commonCard ?_ ?_⟩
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

lemma FirstFamily.paired_index_no_vacancy (F : FirstFamily G) (hG : Host G)
    {C D : Finset V} (hp : F.PairedIndex C D) {s : State G} (hs : s ∈ F.carrier) :
    Disjoint (C ∪ D) s.vacancies := by
  rcases hp with hp | hp
  · exact F.l47_no_vacancy hG hp hs
  · rw [union_comm]
    exact F.swap.l47_no_vacancy hG hp (s := s.swap) (F.in_swapped hs)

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



lemma SoleRequiredAt.unique_incidence {s : State G} (hG : Host G)
    (hs : s.Primary) {v : V} (hv : v ∈ s.vacancies) {i : RequiredLabel V}
    (hi : s.SoleRequiredAt v i) (right : Bool) {D : Finset V}
    (hD : Incidence (G := G) (s.side right) v D) : (right, D) = i := by
  cases right
  · have hp := (incidence_iff_present hG hs hv).mp hD
    exact hi.2.2 (false, D) ⟨hp.1, fun ho => optional_not_incident hG hv ho hD⟩ hp.2
  · have hp := (incidence_iff_present hG (primary_swap hs) hv).mp hD
    exact hi.2.2 (true, D) ⟨hp.1, fun ho => optional_not_incident hG (s := s.swap) hv ho hD⟩ hp.2

lemma SoleRequiredAt.four_contacts {s : State G} (hG : Host G)
    (hs : s.Primary) {v : V} (hv : v ∈ s.vacancies) {i : RequiredLabel V}
    (hi : s.SoleRequiredAt v i) : (nb G (s.side i.1) v).card = 4 := by
  obtain ⟨b, A⟩ := i
  cases b
  · have hsole (right : Bool) (D : Finset V)
        (hP : Present (G := G) (s.swap.side right) D)
        (hn : ¬ (if right then s.swap.swap.OptionalLeft D else s.swap.OptionalLeft D))
        (hV : v ∈ D) : right = true ∧ D = A := by
      cases right
      · have e := hi.2.2 (true, D) ⟨hP, hn⟩ hV
        exact False.elim (Bool.false_ne_true (congrArg Prod.fst e).symm)
      · have e := hi.2.2 (false, D) ⟨hP, by simpa [swap_involutive] using hn⟩ hV
        exact ⟨rfl, congrArg Prod.snd e⟩
    exact (l46_sole_right_incidence hG (primary_swap hs) hv hi.1.1 hi.2.1 hsole).2.1
  · exact (l46_sole_right_incidence hG hs hv hi.1.1 hi.2.1
      (fun b D hP hn hV => let e := hi.2.2 (b,D) ⟨hP, hn⟩ hV
        ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)).2.1

private lemma nb_insert_self_no_return (A : Finset V) (v : V) :
    nb G (insert v A) v = nb G A v := by
  ext y
  simp only [mem_nb, mem_insert]
  exact ⟨fun ⟨hy, ha⟩ => ⟨hy.resolve_left (Ne.symm ha.ne), ha⟩,
    fun ⟨hy, ha⟩ => ⟨Or.inr hy, ha⟩⟩


lemma MarkIndexing.alternative {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) (hG : Host G) {s : State G} (hs : s ∈ F.carrier)
    (right : Bool) {v w : V} (hv : v ∈ s.vacancies) (hw : w ∈ s.side right)
    (hm : (s.orient right).AlternativeLeft v w) (hmw : w ∈ M.marks false ∪ M.marks true)
    {K : Finset V} (hK : Five G K) (hKD : K ⊆ insert v (s.side right)) :
    (∃ slot, I.index w = MarkIndex.required (right, fiveClass G K) slot) ∧
      (nb G (insert v (s.side right)) w).card = 4 := by
  let a := s.orient right
  have haL : a.left = s.side right := orient_left s right
  have hav : v ∈ a.vacancies := by cases right <;> exact hv
  obtain ⟨b, he⟩ := ExchangeLeft.exists_of_alternative hav (haL.symm ▸ hw) hm
  let t := b.orient right
  have htL : t.side right = b.left := by cases right <;> rfl
  have htV : w ∈ t.vacancies := by cases right <;> exact he.new_vacant
  have haKD : K ⊆ insert v a.left := haL.symm ▸ hKD
  have hblocked : ¬ a.OpenLeft v := fun ho => ho K haKD hK
  have hstep : VacancyStep (s,v) (t,w) := by
    cases right
    · exact VacancyStep.left (a := (s,v)) (b := (t,w)) he hblocked
    · exact VacancyStep.right (a := (s,v)) (b := (t,w))
        (by change s.swap.ExchangeLeft b.swap.swap v w; rwa [swap_involutive]) hblocked
  have ht := F.closed hs (FirstStep.exchange hstep)
  have hI : Incidence (G := G) (t.side right) w (fiveClass G K) :=
    ⟨K, htL.symm ▸ he.completion_eq.symm ▸ haKD, hK, rfl⟩
  have h := I.validFor w hmw
  cases e : I.index w with
  | required i slot =>
    rw [e] at h
    have htP := F.primary t ht
    have hsole := h.1 t ht
    have ei := hsole.unique_incidence hG htP htV right hI
    have h4 := hsole.four_contacts hG htP htV
    rw [← ei] at h4
    change (nb G (t.side right) w).card = 4 at h4
    refine ⟨⟨slot, congrArg (fun a => MarkIndex.required a slot) ei.symm⟩, ?_⟩
    rw [← haL, ← he.completion_eq, nb_insert_self_no_return, ← htL]
    exact h4
  | paired C D =>
    rw [e] at h
    exact False.elim (disjoint_left.mp (F.paired_index_no_vacancy hG h.1 ht) h.2.1 htV)



lemma MarkIndexing.labelMarks_subset {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    (i : RequiredLabel V) (right : Bool) : I.labelMarks i right ⊆ i.2 := by
  intro v hv
  obtain ⟨hm, slot, he⟩ := mem_filter.mp hv
  have hmem : v ∈ M.marks false ∪ M.marks true := by
    cases right
    · exact mem_union_left _ hm
    · exact mem_union_right _ hm
  have hh := I.validFor v hmem
  rw [he] at hh
  exact hh.2.1.1

/-- Summing (7) over the valid slots gives the bound on the label counts. -/
lemma MarkIndexing.label_balance {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    (hbal : M.Balanced I.index) (i : RequiredLabel V) (right : Bool) :
    (I.labelMarks i right).card ≤ (I.labelMarks i (!right)).card + if (I.split i.2).isSome then 2 else 1 := by
  let S (right : Bool) (slot : Option Bool) :=
    (M.marks right).filter (fun v => I.index v = MarkIndex.required i slot)
  have balance slot : (S right slot).card ≤ (S (!right) slot).card + 1 := by
    cases right
    · exact (hbal (MarkIndex.required i slot)).1
    · exact (hbal (MarkIndex.required i slot)).2
  have hm (b : Bool) (v : V) (hv : v ∈ M.marks b) (slot : Option Bool)
      (he : I.index v = MarkIndex.required i slot) :
      ValidSlot v (I.split i.2) slot := by
    have hmem : v ∈ M.marks false ∪ M.marks true := by
      cases b
      · exact mem_union_left _ hv
      · exact mem_union_right _ hv
    have hh := I.validFor v hmem
    rw [he] at hh
    exact hh.2.2
  cases e : I.split i.2 with
  | none =>
    have eqS (b : Bool) : I.labelMarks i b = S b none := by
      ext v
      simp only [labelMarks, S, mem_filter]
      refine and_congr_right fun hv => ⟨?_, fun h => ⟨none, h⟩⟩
      rintro ⟨slot, he⟩
      have h := hm b v hv slot he
      cases slot with
      | none => exact he
      | some k => rw [e] at h; exact False.elim h
    rw [eqS, eqS]
    exact balance none
  | some p =>
    have eqS (b : Bool) : I.labelMarks i b = S b (some false) ∪ S b (some true) := by
      ext v
      simp only [labelMarks, S, mem_filter, mem_union, ← and_or_left]
      refine and_congr_right fun hv => ⟨?_, fun h => h.elim (fun e => ⟨_, e⟩) (fun e => ⟨_, e⟩)⟩
      rintro ⟨slot, he⟩
      have h := hm b v hv slot he
      cases slot with
      | none => rw [e] at h; exact False.elim h
      | some b => cases b
                  · exact Or.inl he
                  · exact Or.inr he
    have disj (b : Bool) : Disjoint (S b (some false)) (S b (some true)) := by
      apply disjoint_left.mpr
      intro v hv hw
      have he := (mem_filter.mp hv).2.symm.trans (mem_filter.mp hw).2
      cases he
    rw [eqS, eqS, card_union_of_disjoint (disj _), card_union_of_disjoint (disj _)]
    have hL := balance (some false)
    have hR := balance (some true)
    simp only [Option.isSome_some, Bool.true_eq, if_true]
    omega



private lemma orient_right (s : State G) (right : Bool) :
    (s.orient right).right = s.side (!right) := by
  cases right <;> rfl

private lemma orient_primary {s : State G} (hs : s.Primary) (right : Bool) :
    (s.orient right).Primary := by
  cases right
  · exact hs
  · exact primary_swap hs

private lemma orient_vacancies (s : State G) (right : Bool) :
    (s.orient right).vacancies = s.vacancies := by
  cases right <;> rfl

private lemma contains_vacancy {s : State G} {v : V} {K : Finset V} (hK : Five G K)
    (hKD : K ⊆ insert v s.left) : v ∈ K := by
  by_contra hn
  exact s.freeLeft K (fun a ha => (mem_insert.mp (hKD ha)).resolve_left (fun e => hn (e ▸ ha))) hK


lemma FirstFamily.anchor_alternative (F : FirstFamily G) (hG : Host G)
    {H : Bool → Finset V} (ha : F.Anchors H) {s : State G} (hs : s ∈ F.carrier)
    (hH : Holds H s) (right : Bool) {v q : V} (hv : v ∈ s.vacancies)
    (hq : q ∈ H right) (hm : (s.orient right).AlternativeLeft v q)
    {K : Finset V} (hK : Five G K) (hKD : K ⊆ insert v (s.side right)) :
    let C := fiveClass G K
    ha.label right q = C ∧ (nb G (s.side right) v).card = 4 ∧
      ¬ Clq G C ∧ ∃ z ∈ s.side (!right) ∩ C, ¬ UniversalIn (G := G) C z := by
  let a := s.orient right
  let C := fiveClass G K
  have haL := orient_left s right
  have haR := orient_right s right
  have haV := orient_vacancies s right
  have hav : v ∈ a.vacancies := haV.symm ▸ hv
  have hp := orient_primary (F.primary s hs) right
  have hqL : q ∈ a.left := haL.symm ▸ hH right hq
  obtain ⟨b, he⟩ := ExchangeLeft.exists_of_alternative hav hqL hm
  have haKD : K ⊆ insert v a.left := haL.symm ▸ hKD
  have hi : Incidence (G := G) a.left v C := ⟨K, haKD, hK, rfl⟩
  have hP : LabelledPack (G := G) a.left (a.left ∩ ha.label right q) (ha.label right q) :=
    haL.symm ▸ F.l44_active_pack hG hs (ha.active right q hq)
  obtain ⟨A, T, hAT, hc, hqT, hmax⟩ := ha.tipFor right q hq
  have hqC : q ∈ ha.label right q := hAT.symm ▸ mem_union_right _ hqT
  have hqP : q ∈ a.left ∩ ha.label right q := mem_inter.mpr ⟨hqL, hqC⟩
  have hqI := (he.l37_occupants hG hp (fun ho => ho K haKD hK) ⟨_, hP⟩).2 (Or.inr hqC)
  have hlabel := incidence_unique hG hp hav hqI.1 hi
  have hC : C = A ∪ T := hlabel.symm.trans hAT
  have hCQ : LabelledPack (G := G) a.left (a.left ∩ C) C := hlabel ▸ hP
  have h4 := l48_anchored_four hG hp hav (haV.symm ▸ F.one_vacancy s hs)
    hC hc hmax hi hCQ (mem_inter.mpr ⟨hqL, hqT⟩)
  have hvC := ((incidence_iff_present hG hp hav).mp hi).2
  have hvq := (l35 hG hp hav hP (hlabel.symm ▸ hvC)).1 q hqP
  have hvA : v ∈ A := (mem_union.mp (hC ▸ hvC)).resolve_right (fun hvT => hc.hT v hvT q hqT hvq)
  obtain ⟨z, hzT, hzq⟩ := not_subset.mp (show ¬ T ⊆ {q} from fun h => by
    have hcard := card_le_card h
    rw [card_singleton] at hcard
    have := hc.t2
    omega)
  have hne : z ≠ q := fun e => hzq (mem_singleton.mpr e)
  have hzC : z ∈ C := hC.symm ▸ mem_union_right _ hzT
  have hnzL : z ∉ a.left := fun hzL =>
    hc.hT z hzT q hqT (hP.2.1.1 z (mem_inter.mpr ⟨hzL, hlabel.symm ▸ hzC⟩) q hqP hne)
  have hnzV : z ∉ a.vacancies := fun hzV =>
    disjoint_left.mp hc.disj
      ((card_le_one.mp (haV.symm ▸ F.one_vacancy s hs) v hav z hzV) ▸ hvA) hzT
  have hzR : z ∈ a.right := by
    have hmem : z ∈ a.left ∪ a.right ∪ a.vacancies := a.cover.symm ▸ mem_univ _
    exact (mem_union.mp ((mem_union.mp hmem).resolve_right hnzV)).resolve_left hnzL
  have hnon : ¬ G.Adj z q := hc.hT z hzT q hqT
  have hqC' : q ∈ C := hlabel ▸ hqC
  exact ⟨hlabel, haL ▸ h4, fun hcl => hnon (hcl z hzC q hqC' hne),
    z, mem_inter.mpr ⟨haR ▸ hzR, hzC⟩, fun hu => hnon (hu.2 q hqC' hne.symm)⟩


lemma MarkIndexing.vacancy_opposite_bound {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) {s : State G} (hM : Holds M.marks s) (right : Bool)
    {v : V} (hv : v ∈ s.vacancies) {K : Finset V} (hK : Five G K)
    (hKD : K ⊆ insert v (s.side right)) (h6 : (fiveClass G K).card ≤ 6) :
    let i := (right, fiveClass G K)
    (I.labelMarks i (!right)).card ≤ 1 ∧
    (∀ z ∈ s.side (!right) ∩ i.2, ¬ UniversalIn (G := G) i.2 z →
      (I.labelMarks i (!right)).card = 0) := by
  let i := (right, fiveClass G K)
  let U := I.labelMarks i (!right)
  have hUK : Disjoint U K := by
    refine disjoint_left.mpr fun x hx hxK => ?_
    have hxS := hM (!right) (mem_filter.mp hx).1
    cases right
    · rcases mem_insert.mp (hKD hxK) with e | hxL
      · exact disjoint_left.mp s.sepRight hxS (e.symm ▸ hv)
      · exact disjoint_left.mp s.sepSides hxL hxS
    · rcases mem_insert.mp (hKD hxK) with e | hxR
      · exact disjoint_left.mp s.sepLeft hxS (e.symm ▸ hv)
      · exact disjoint_left.mp s.sepSides hxS hxR
  have hUC := I.labelMarks_subset i (!right)
  have hKC := FiveReach.subset_class .refl hK
  have hc := card_le_card (union_subset hUC hKC)
  rw [card_union_of_disjoint hUK, hK.2] at hc
  change U.card + 5 ≤ (fiveClass G K).card at hc
  change U.card ≤ 1 ∧ _
  refine ⟨by omega, ?_⟩
  intro z hz hn
  change U.card = 0
  have hzU : z ∉ U := by
    intro hzU
    obtain ⟨hm, slot, he⟩ := mem_filter.mp hzU
    have hmem : z ∈ M.marks false ∪ M.marks true := by
      cases right
      · exact mem_union_right _ hm
      · exact mem_union_left _ hm
    have h := I.validFor z hmem
    rw [he] at h
    exact hn h.2.1
  have hzK : z ∉ K := by
    intro hzK
    have hzS := (mem_inter.mp hz).1
    cases right
    · rcases mem_insert.mp (hKD hzK) with e | hzL
      · exact disjoint_left.mp s.sepRight hzS (e.symm ▸ hv)
      · exact disjoint_left.mp s.sepSides hzL hzS
    · rcases mem_insert.mp (hKD hzK) with e | hzR
      · exact disjoint_left.mp s.sepLeft hzS (e.symm ▸ hv)
      · exact disjoint_left.mp s.sepSides hzS hzR
  have hb := card_le_card (insert_subset (mem_inter.mp hz).2 (union_subset hUC hKC))
  rw [card_insert_of_notMem (fun h => (mem_union.mp h).elim hzU hzK),
    card_union_of_disjoint hUK, hK.2] at hb
  change U.card + 5 + 1 ≤ (fiveClass G K).card at hb
  omega


lemma MarkIndexing.small_alternatives {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) (hG : Host G) (hbal : M.Balanced I.index)
    {H : Bool → Finset V} (ha : F.Anchors H) {s : State G} (hs : s ∈ F.carrier)
    (hH : Holds H s) (hM : Holds M.marks s) (right : Bool) {v : V} (hv : v ∈ s.vacancies)
    {K : Finset V} (hK : Five G K) (hKD : K ⊆ insert v (s.side right))
    (h6 : (fiveClass G K).card ≤ 6) :
    let a := s.orient right
    let C := fiveClass G K
    let E := (K.erase v).filter fun w => a.AlternativeLeft v w ∧ w ∉ H right ∧ w ∉ M.marks right
    1 ≤ E.card ∧ ((nb G (s.side right) v).card = 4 → 2 ≤ E.card ∨
      4 ≤ (((M.marks false ∪ M.marks true) ∩ C)).card) := by
  let a := s.orient right
  let C := fiveClass G K
  let i := (right, C)
  let E := (K.erase v).filter fun w => a.AlternativeLeft v w ∧ w ∉ H right ∧ w ∉ M.marks right
  let U := I.labelMarks i (!right)
  let W := I.labelMarks i right
  let B := ((K.erase v) ∩ H right).filter fun w => a.AlternativeLeft v w
  have haL := orient_left s right
  have hvA : v ∈ a.vacancies := (orient_vacancies s right).symm ▸ hv
  have haKD : K ⊆ insert v a.left := haL.symm ▸ hKD
  have hp := orient_primary (F.primary s hs) right
  have hvK := contains_vacancy hK haKD
  have hK4 : (K.erase v).card = 4 := by rw [card_erase_of_mem hvK, hK.2]
  have hocc (w : V) (hw : w ∈ K.erase v) : w ∈ s.side right :=
    (mem_insert.mp (hKD (mem_of_mem_erase hw))).resolve_left (mem_erase.mp hw).1
  have hmark (w : V) (hw : w ∈ K.erase v) (hm : w ∈ M.marks right)
      (halt : a.AlternativeLeft v w) :
      w ∈ W ∧ (nb G (insert v a.left) w).card = 4 := by
    have hm' : w ∈ M.marks false ∪ M.marks true := by
      cases right
      · exact mem_union_left _ hm
      · exact mem_union_right _ hm
    obtain ⟨hI, h4⟩ := I.alternative hG hs right hv (hocc w hw) halt hm' hK hKD
    exact ⟨mem_filter.mpr ⟨hm, hI⟩, haL.symm ▸ h4⟩
  have haTest (w : V) (hw : w ∈ B) :=
    F.anchor_alternative hG ha hs hH right hv (mem_inter.mp (mem_filter.mp hw).1).2
      (mem_filter.mp hw).2 hK hKD
  have hB1 : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu w hw
    exact ha.distinct right (mem_inter.mp (mem_filter.mp hu).1).2
      (mem_inter.mp (mem_filter.mp hw).1).2 ((haTest u hu).1.trans (haTest w hw).1.symm)
  have hU : U.card ≤ 1 := (I.vacancy_opposite_bound hM right hv hK hKD h6).1
  have hW : W.card ≤ U.card + if (I.split C).isSome then 2 else 1 :=
    I.label_balance hbal i right
  have hW2 : W.card ≤ U.card + 2 := by
    by_cases h : (I.split C).isSome = true <;> simp [h] at hW <;> omega
  have anchor_bound (hb : B.Nonempty) : B.card + W.card ≤ 2 := by
    obtain ⟨w, hw⟩ := hb
    obtain ⟨_, _, hnclq, z, hz, hn⟩ := haTest w hw
    have hzero : U.card = 0 := (I.vacancy_opposite_bound hM right hv hK hKD h6).2 z hz hn
    have hnosplit : (I.split C).isSome = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      obtain ⟨K', hp⟩ := (I.split_iff C).mp e
      exact hnclq hp.sixClique
    have hW1 : W.card ≤ 1 := by simpa [hnosplit, hzero] using hW
    omega
  have hblocked : B.card + W.card ≤ 3 := by
    by_cases hb : B.Nonempty
    · exact (anchor_bound hb).trans (by decide)
    · have hzero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hb)
      omega
  have all_bound (hall : ∀ w ∈ K.erase v, a.AlternativeLeft v w) :
      4 ≤ E.card + (B.card + W.card) := by
    have hsub : K.erase v ⊆ E ∪ (B ∪ W) := by
      intro w hw
      have hm := hall w hw
      by_cases hh : w ∈ H right
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hw, hh⟩, hm⟩))
      by_cases hm' : w ∈ M.marks right
      · exact mem_union_right _ (mem_union_right _ (hmark w hw hm' hm).1)
      · exact mem_union_left _ (mem_filter.mpr ⟨hw, hm, hh, hm'⟩)
    rw [← hK4]
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have four (h4 : (nb G (s.side right) v).card = 4) :
      ∀ w ∈ K.erase v, a.AlternativeLeft v w := by
    intro w hw
    exact (l34_four hG hp hvA hK haKD (haL.symm ▸ h4)).1
      w (mem_of_mem_erase hw) (mem_erase.mp hw).1
  have high_free (hn4 : (nb G (s.side right) v).card ≠ 4) (w : V)
      (hw : w ∈ K.erase v) (hm : a.AlternativeLeft v w)
      (hd : 5 ≤ (nb G (insert v a.left) w).card) : w ∈ E := by
    apply mem_filter.mpr
    refine ⟨hw, hm, ?_, ?_⟩
    · intro hh
      exact hn4 (haTest w (mem_filter.mpr ⟨mem_inter.mpr ⟨hw, hh⟩, hm⟩)).2.1
    · intro hh
      have := (hmark w hw hh hm).2
      omega
  change 1 ≤ E.card ∧ ((nb G (s.side right) v).card = 4 → 2 ≤ E.card ∨ _)
  constructor
  · by_cases h4 : (nb G (s.side right) v).card = 4
    · have := all_bound (four h4)
      omega
    by_cases hu : ∀ J ⊆ insert v a.left, Five G J → J = K
    · by_cases hm : marginal G (insert v a.left) v < 5
      · have hh := (l34_unique hG hp hvA hK haKD hu).2 hm
        have := all_bound (fun w hw => hh w (mem_of_mem_erase hw) (mem_erase.mp hw).1)
        omega
      · obtain ⟨w, hwK, hw⟩ := (l34_unique hG hp hvA hK haKD hu).1
        have hb := marginal_le_max_degree (G := G) (haKD hwK)
        have hm' : marginal G (insert v a.left) v ≤ marginal G (insert v a.left) w := hw.2.2
        have hd : 5 ≤ (nb G (insert v a.left) w).card := by omega
        exact card_pos.mpr ⟨w, high_free h4 w (mem_erase.mpr ⟨hw.1, hwK⟩) hw hd⟩
    · push Not at hu
      obtain ⟨J, hJD, hJ, hj⟩ := hu
      obtain ⟨h5, p, hpN, q, hqN, hpq, hn, heK, heJ, hall, _, hw⟩ :=
        l34_two hG hp hvA hK hJ haKD hJD (Ne.symm hj)
      have hJv := contains_vacancy hJ hJD
      have hJ4 : 4 ≤ (K ∩ J).card := by
        let N := insert v (nb G a.left v)
        have hKN : K ⊆ N := heK.symm ▸ erase_subset _ _
        have hJN : J ⊆ N := heJ.symm ▸ erase_subset _ _
        have hnV : v ∉ nb G a.left v := fun h => (mem_nb.mp h).2.ne rfl
        have hN := card_insert_of_notMem hnV
        have hh := card_le_card (union_subset hKN hJN)
        have hu := card_union_add_card_inter K J
        change (K ∪ J).card ≤ N.card at hh
        change N.card = (nb G a.left v).card + 1 at hN
        change (nb G a.left v).card = 5 at h5
        rw [hN, h5] at hh
        rw [hK.2, hJ.2] at hu
        omega
      have hpos : 0 < ((K ∩ J).erase v).card := by
        rw [card_erase_of_mem (mem_inter.mpr ⟨hvK, hJv⟩)]
        omega
      obtain ⟨w', hw'⟩ := card_pos.mp hpos
      obtain ⟨hn', hI⟩ := mem_erase.mp hw'
      obtain ⟨hm', hd'⟩ := hw w' hI
      exact card_pos.mpr ⟨w', high_free h4 w' (mem_erase.mpr ⟨hn', (mem_inter.mp hI).1⟩)
        ⟨hn', hm'⟩ (show 5 ≤ (nb G (insert v a.left) w').card from Nat.le_of_eq hd'.symm)⟩
  · intro h4
    by_cases he : 2 ≤ E.card
    · exact Or.inl he
    · apply Or.inr
      have hcount := all_bound (four h4)
      have hb : B.card = 0 := by
        by_contra hn
        have hh := anchor_bound (card_pos.mp (show 0 < B.card by omega))
        omega
      have hWu : Disjoint W U := by
        apply disjoint_left.mpr
        intro w hw hu
        have hw' := hM right (mem_filter.mp hw).1
        have hu' := hM (!right) (mem_filter.mp hu).1
        cases right
        · exact disjoint_left.mp s.sepSides hw' hu'
        · exact disjoint_left.mp s.sepSides hu' hw'
      have hsub : W ∪ U ⊆ (M.marks false ∪ M.marks true) ∩ C := by
        intro w hw
        rcases mem_union.mp hw with hw | hw
        · refine mem_inter.mpr ⟨?_, I.labelMarks_subset i right hw⟩
          have hm := (mem_filter.mp hw).1
          cases right
          · exact mem_union_left _ hm
          · exact mem_union_right _ hm
        · refine mem_inter.mpr ⟨?_, I.labelMarks_subset i (!right) hw⟩
          have hm := (mem_filter.mp hw).1
          cases right
          · exact mem_union_right _ hm
          · exact mem_union_left _ hm
      have hh := card_le_card hsub
      rw [card_union_of_disjoint hWu] at hh
      change 4 ≤ ((M.marks false ∪ M.marks true) ∩ C).card
      omega

/-- Exchanges allowed after imposing both anchors and marks. -/
def MarkedStep (F : FirstFamily G) (H : Bool → Finset V) (M : MarkMatching G)
    (a b : Position G) : Prop :=
  AnchorStep F H a b ∧ Holds M.marks b.1

private lemma marked_reach_valid {F : FirstFamily G} {H : Bool → Finset V} {M : MarkMatching G}
    {s : State G} {v : V} (hs : s ∈ F.carrier) (hh : Holds H s) (hm : Holds M.marks s)
    (hv : v ∈ s.vacancies) {b : Position G} (hb : Relation.ReflTransGen (MarkedStep F H M) (s,v) b) :
    b.1 ∈ F.carrier ∧ Holds H b.1 ∧ Holds M.marks b.1 ∧ b.2 ∈ b.1.vacancies := by
  induction hb with
  | refl => exact ⟨hs, hh, hm, hv⟩
  | tail _ h _ => exact ⟨h.1.2.1, h.1.2.2, h.2, h.1.1.valid⟩

private lemma marked_step {F : FirstFamily G} {H : Bool → Finset V} {M : MarkMatching G}
    {s : State G} {v w : V} (hs : s ∈ F.carrier) (hh : Holds H s) (hm : Holds M.marks s)
    (right : Bool) (hv : v ∈ s.vacancies) (hw : w ∈ s.side right)
    (he : (s.orient right).AlternativeLeft v w) (hb : ¬ (s.orient right).OpenLeft v)
    (hwh : w ∉ H right) (hwm : w ∉ M.marks right) :
    ∃ t, (s.orient right).ExchangeLeft t v w ∧ MarkedStep F H M (s,v) (t.orient right,w) := by
  obtain ⟨t, ht⟩ := ExchangeLeft.exists_of_alternative
    ((orient_vacancies s right).symm ▸ hv) ((orient_left s right).symm ▸ hw) he
  have step : VacancyStep (s,v) (t.orient right,w) := by
    cases right
    · exact VacancyStep.left (a := (s,v)) (b := (t,w)) ht hb
    · exact VacancyStep.right (a := (s,v)) (b := (t.swap,w)) (by simpa [orient, swap_involutive] using ht) hb
  have same : (t.orient right).side (!right) = s.side (!right) := by
    cases right <;> exact ht.right_eq
  have moved : (t.orient right).side right = (insert v (s.side right)).erase w := by
    cases right <;> exact ht.left_eq
  have hold (m : Bool → Finset V) (hh : Holds m s) (hw : w ∉ m right) :
      Holds m (t.orient right) := by
    intro b x hx
    by_cases e : b = right
    · subst b
      rw [moved]
      exact mem_erase.mpr ⟨fun e => hw (e ▸ hx), mem_insert_of_mem (hh _ hx)⟩
    · have e' : b = !right := by cases b <;> cases right <;> simp_all
      subst b
      rw [same]
      exact hh _ hx
  exact ⟨t, ht, ⟨step, F.closed hs (FirstStep.exchange step), hold H hh hwh⟩, hold M.marks hm hwm⟩

private lemma marked_vacancy_label {F : FirstFamily G} {H : Bool → Finset V} {M : MarkMatching G}
    (hG : Host G) {a b : Position G} (ha : a.1.Primary) (hav : a.2 ∈ a.1.vacancies)
    (hab : Relation.ReflTransGen (MarkedStep F H M) a b) (i : RequiredLabel V) :
    i ∈ mobileLabels a b.2 ↔ Incidence (G := G) (b.1.side i.1) b.2 i.2 := by
  have h := l37_path hG ha hav (Relation.ReflTransGen.mono (fun _ _ h => h.1.1) a b hab) i.1 i.2
  simpa [mobileLabels, labels] using h.2.2.2.2.symm

private lemma marked_closed_when_no_sole {F : FirstFamily G} {H : Bool → Finset V} {M : MarkMatching G}
    (hG : Host G) {a b : Position G} (ha : a.1.Primary) (hav : a.2 ∈ a.1.vacancies)
    (hab : Relation.ReflTransGen (MarkedStep F H M) a b) {i : RequiredLabel V}
    (hi : Incidence (G := G) (b.1.side i.1) b.2 i.2)
    (h0 : mobileSoleCount (mobiles (MarkedStep F H M) a) (mobileLabels a) i = 0) :
    Closed b := by
  have hinc := marked_vacancy_label hG ha hav hab i
  have hp := l37_path hG ha hav (Relation.ReflTransGen.mono (fun _ _ h => h.1.1) a b hab) i.1 i.2
  have hsingle (j : RequiredLabel V) (hj : j ∈ mobileLabels a b.2)
      (hside : i.1 = j.1) : j = i := by
    have hj' := (marked_vacancy_label hG ha hav hab j).mp hj
    apply Prod.ext hside.symm
    have hi' := hi
    rw [hside] at hi'
    cases h : j.1
    · exact incidence_unique hG hp.1 hp.2.1 (by rwa [h] at hj') (by rwa [h] at hi')
    · exact incidence_unique hG (primary_swap hp.1) hp.2.1 (by rwa [h] at hj') (by rwa [h] at hi')
  have contradiction (right : Bool) (ho : (b.1.orient right).OpenLeft b.2) : False := by
    have hn (j : RequiredLabel V) (hj : j ∈ mobileLabels a b.2) : j.1 ≠ right := by
      intro he
      have hj' := (marked_vacancy_label hG ha hav hab j).mp hj
      rw [he, ← orient_left b.1 right] at hj'
      obtain ⟨K, hKD, hK, _⟩ := hj'
      exact ho K hKD hK
    have hsame (j : RequiredLabel V) (hj : j ∈ mobileLabels a b.2) : i.1 = j.1 := by
      have hiN := hn i (hinc.mpr hi)
      have hjN := hn j hj
      exact (show ∀ a b c : Bool, a ≠ c → b ≠ c → a = b by decide) _ _ _ hiN hjN
    have he : mobileLabels a b.2 = {i} := by
      ext j
      simp only [mem_singleton]
      exact ⟨fun hj => hsingle j hj (hsame j hj), fun e => e.symm ▸ hinc.mpr hi⟩
    have hpos : 0 < mobileSoleCount (mobiles (MarkedStep F H M) a) (mobileLabels a) i := by
      unfold mobileSoleCount
      apply card_pos.mpr
      refine ⟨b.2, ?_⟩
      simp only [mobiles, mem_filter]
      exact ⟨⟨mem_univ _, b, hab, rfl⟩, hinc.mpr hi, by rw [he, card_singleton]⟩
    omega
  exact ⟨contradiction false, contradiction true⟩


lemma MarkIndexing.l52_bound {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) (hG : Host G) (hbal : M.Balanced I.index)
    {H : Bool → Finset V} (ha : F.Anchors H) (hmax : F.MaximalTips H)
    {s : State G} (hs : s ∈ F.carrier) (hh : Holds H s) (hm : Holds M.marks s)
    {v : V} (hv : v ∈ s.vacancies) {i : RequiredLabel V} (hi : i ∈ labels (s,v))
    (h0 : mobileSoleCount (mobiles (MarkedStep F H M) (s,v)) (mobileLabels (s,v)) i = 0) :
    mobileIncidenceCount (mobiles (MarkedStep F H M) (s,v)) (mobileLabels (s,v)) i ≤
      2 * mobileOccupiedCount (mobiles (MarkedStep F H M) (s,v)) (occupiedLabels (s,v)) i := by
  let a : Position G := (s,v)
  let R := MarkedStep F H M
  let N := mobiles R a
  let A := N ∩ i.2
  let k := (s.side i.1 ∩ A).card
  change mobileIncidenceCount N (mobileLabels a) i ≤ 2 * mobileOccupiedCount N (occupiedLabels a) i
  have hiA : i ∈ labels a := hi
  have hN : mobileIncidenceCount N (mobileLabels a) i = A.card := by
    unfold mobileIncidenceCount
    congr 1
    ext x
    simp [mobileLabels, hiA, A]
  have hO : mobileOccupiedCount N (occupiedLabels a) i = k := by
    unfold mobileOccupiedCount k
    congr 1
    ext x
    simp only [occupiedLabels, mobileLabels, mem_filter, hiA, true_and, A, mem_inter]
    tauto
  rw [hN, hO]
  by_cases hE : A.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hE, card_empty]
    exact Nat.zero_le _
  have step : ∀ ⦃b c⦄, R b c → VacancyStep b c := fun _ _ h => h.1.1
  have valid {b : Position G} (hb : Relation.ReflTransGen R a b) :=
    marked_reach_valid (F := F) (H := H) (M := M) (s := s) (v := v) (b := b) hs hh hm hv hb
  have allowed {b : Position G} (hb : Relation.ReflTransGen R a b)
      {K : Finset V} (hK : Five G K) (hKD : K ⊆ insert b.2 (b.1.side i.1))
      {w : V} (hw : w ∈ K.erase b.2)
      (hwA : (b.1.orient i.1).AlternativeLeft b.2 w) (hwh : w ∉ H i.1)
      (hwm : w ∉ M.marks i.1) :
      ∃ t, (b.1.orient i.1).ExchangeLeft t b.2 w ∧ R b (t.orient i.1,w) := by
    obtain ⟨hbF, hbH, hbM, hbV⟩ := valid hb
    exact marked_step (F := F) (H := H) (M := M) (s := b.1) (v := b.2) (w := w) hbF hbH hbM i.1 hbV
      ((mem_insert.mp (hKD (mem_of_mem_erase hw))).resolve_left (mem_erase.mp hw).1) hwA
      (fun ho => ho K ((orient_left b.1 i.1).symm ▸ hKD) hK) hwh hwm
  have local_alt {b : Position G} (hb : Relation.ReflTransGen R a b)
      {K : Finset V} (hK : Five G K) (hKD : K ⊆ insert b.2 (b.1.side i.1))
      (hKC : fiveClass G K = i.2) :
      let E := (K.erase b.2).filter fun w =>
        (b.1.orient i.1).AlternativeLeft b.2 w ∧ w ∉ H i.1 ∧ w ∉ M.marks i.1
      1 ≤ E.card ∧ ((nb G (b.1.side i.1) b.2).card = 4 →
        2 ≤ E.card ∨ 4 ≤ ((M.marks false ∪ M.marks true) ∩ fiveClass G K).card) := by
    obtain ⟨hbF, hbH, hbM, hbV⟩ := valid hb
    have hib : Incidence (G := G) (b.1.side i.1) b.2 i.2 := ⟨K, hKD, hK, hKC⟩
    have hclosed := marked_closed_when_no_sole (F := F) (H := H) (M := M) (a := a) (b := b) hG (F.primary s hs) hv hb hib h0
    have h6 := F.l48_closed_small hG ha hmax hbF hbH hbV hclosed i.1 hib
    have h6' : (fiveClass G K).card ≤ 6 := by rw [hKC]; exact h6
    exact I.small_alternatives hG hbal ha (s := b.1) hbF hbH hbM i.1 (v := b.2) hbV hK hKD h6' 
  have marks_disjoint : Disjoint N (M.marks false ∪ M.marks true) := by
    apply disjoint_left.mpr
    intro x hx hm'
    have reach : ∃ b : Position G, Relation.ReflTransGen R a b ∧ b.2 = x := by
      unfold N mobiles at hx
      simp only [mem_filter] at hx
      exact hx.2
    obtain ⟨b, hb, rfl⟩ := reach
    obtain ⟨_, _, hbM, hbV⟩ := valid hb
    exact (mem_union.mp hm').elim
      (fun h => disjoint_left.mp b.1.sepLeft (hbM false h) hbV)
      (fun h => disjoint_left.mp b.1.sepRight (hbM true h) hbV)
  have hpresent : Present (G := G) (a.1.side i.1) i.2 := (mem_filter.mp hi).2
  obtain ⟨x, hx⟩ := hE
  have hxm := (mem_inter.mp hx).1
  have reach : ∃ b : Position G, Relation.ReflTransGen R a b ∧ b.2 = x := by
    unfold N mobiles at hxm
    simp only [mem_filter] at hxm
    exact hxm.2
  obtain ⟨b, hb, rfl⟩ := reach
  have hib := (marked_vacancy_label (F := F) (H := H) (M := M) (a := a) (b := b) hG (F.primary s hs) hv hb i).mp
    (mem_filter.mpr ⟨hi, (mem_inter.mp hx).2⟩)
  obtain ⟨K, hKD, hK, hKC⟩ := hib
  obtain ⟨w, hw⟩ := card_pos.mp (local_alt hb hK hKD hKC).1
  obtain ⟨hwK, hwA, hwh, hwm⟩ := mem_filter.mp hw
  obtain ⟨t, he, ht⟩ := allowed hb hK hKD hwK hwA hwh hwm
  let c : Position G := (t.orient i.1,w)
  have hc : Relation.ReflTransGen R a c := hb.tail ht
  have hcL : c.1.side i.1 = t.left :=
    (show ∀ r, (t.orient r).side r = t.left by intro r; cases r <;> rfl) i.1
  have hlb := orient_left b.1 i.1
  have hKDt : K ⊆ insert c.2 (c.1.side i.1) := by
    rw [hcL]
    exact he.completion_eq.symm ▸ hlb.symm ▸ hKD
  have closed {d : Position G} (hd : Relation.ReflTransGen R a d)
      (hD : K ⊆ insert d.2 (d.1.side i.1)) : Closed (d.1.orient i.1, d.2) := by
    have h := marked_closed_when_no_sole (F := F) (H := H) (M := M) (a := a) (b := d) hG (F.primary s hs) hv hd ⟨K, hD, hK, hKC⟩ h0
    exact (show ∀ r, Closed (d.1,d.2) → Closed (d.1.orient r,d.2) by
      intro r hd
      cases r
      · exact hd
      · exact ⟨hd.2, fun ho => hd.1 (by simpa [orient, swap_involutive] using ho)⟩) i.1 h
  have hcb := closed hb hKD
  have hct : Closed (t,w) := by
    have h := closed hc hKDt
    have e (r : Bool) : (t.orient r).orient r = t := by cases r <;> simp [orient, swap_involutive]
    change Closed ((t.orient i.1).orient i.1,w) at h
    rwa [e] at h
  have fixed : Disjoint N ((b.1.orient i.1).vacancies.erase b.2) := by
    rw [orient_vacancies]
    have hcard := F.one_vacancy _ (valid hb).1
    have he : b.1.vacancies.erase b.2 = ∅ := by
      apply card_eq_zero.mp
      rw [card_erase_of_mem (valid hb).2.2.2]
      omega
    simp [he]
  have hmB : b.2 ∈ N := (mem_inter.mp hx).1
  have hmC : w ∈ N := mem_filter.mpr ⟨mem_univ _, c, hc, rfl⟩
  have bound := he.l38_mobile_bounds hG (orient_primary (F.primary _ (valid hb).1) i.1)
    hK (hlb.symm ▸ hKD) hcb hct hmB hmC fixed
  have occ {d} (hd : Relation.ReflTransGen R a d) :
      k = (d.1.side i.1 ∩ A).card :=
    l38_restricted_occupants (R := R) (a := a) (b := d) hG step (F.primary s hs) hv hd hpresent
  have hkb : k = ((b.1.orient i.1).left ∩ A).card := by rw [hlb]; exact occ hb
  have hkc : k = (t.left ∩ A).card := by rw [← hcL]; exact occ hc
  dsimp only at bound
  rw [hKC] at bound
  change 1 ≤ ((b.1.orient i.1).left ∩ A).card ∧ _ at bound
  rw [← hkb] at bound
  by_contra hn
  have four {d : Position G} (hd : Relation.ReflTransGen R a d)
      (hD : K ⊆ insert d.2 (d.1.side i.1)) (h4 : (nb G (d.1.side i.1) d.2).card = 4) :
      2 ≤ k := by
    have hchoices := (local_alt hd hK hD hKC).2 h4
    rcases hchoices with htwo | hmark
    · obtain ⟨w₁, w₂, hw₁, hw₂, hne⟩ := one_lt_card_iff.mp htwo
      obtain ⟨h₁K, h₁A, h₁H, h₁M⟩ := mem_filter.mp hw₁
      obtain ⟨h₂K, h₂A, h₂H, h₂M⟩ := mem_filter.mp hw₂
      obtain ⟨t₁, _, ht₁⟩ := allowed hd hK hD h₁K h₁A h₁H h₁M
      obtain ⟨t₂, _, ht₂⟩ := allowed hd hK hD h₂K h₂A h₂H h₂M
      have hmem {w : V} (hw : w ∈ K.erase d.2) : w ∈ d.1.side i.1 ∩ i.2 :=
        mem_inter.mpr ⟨(mem_insert.mp (hD (mem_of_mem_erase hw))).resolve_left (mem_erase.mp hw).1,
          hKC ▸ FiveReach.subset_class .refl hK (mem_of_mem_erase hw)⟩
      rw [occ hd]
      exact l38_two_allowed hd ht₁ ht₂ hne i.1 (hmem h₁K) (hmem h₂K)
    · have hiD : Incidence (G := G) (d.1.side i.1) d.2 i.2 := ⟨K, hD, hK, hKC⟩
      obtain ⟨hdF, hdH, _, hdV⟩ := valid hd
      have h6 := F.l48_closed_small hG ha hmax hdF hdH hdV
        (marked_closed_when_no_sole (F := F) (H := H) (M := M) (a := a) (b := d) hG (F.primary s hs) hv hd hiD h0) i.1 hiD
      have hdj : Disjoint A ((M.marks false ∪ M.marks true) ∩ fiveClass G K) :=
        marks_disjoint.mono inter_subset_left inter_subset_left
      have hsub : A ∪ ((M.marks false ∪ M.marks true) ∩ fiveClass G K) ⊆ i.2 :=
        union_subset inter_subset_right (hKC ▸ inter_subset_right)
      have hcard := card_le_card hsub
      rw [card_union_of_disjoint hdj] at hcard
      omega
  exact hn (bound.2.2
    (fun h4 => four hb hKD (hlb ▸ h4))
    (fun h4 => hkc ▸ four hc hKDt (hcL.symm ▸ h4)))



/-- A direct replacement preserves any holds that avoid its two movers. -/
lemma DirectReplacement.preserves_holds {s t : State G} {x y : V}
    (h : s.DirectReplacement t x y) {H : Bool → Finset V} (hH : Holds H s)
    (hx : x ∉ H false) (hy : y ∉ H true) : Holds H t := by
  obtain ⟨r, hr, hv, ho, rfl⟩ := h.exchange
  intro b z hz
  cases b
  · have hl : r.right = s.left.erase x := hr.right_eq
    change z ∈ insert y r.right
    rw [hl]
    exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hx (e ▸ hz), hH false hz⟩)
  · have hr' : r.left = (insert x s.right).erase y := hr.left_eq
    change z ∈ r.left
    rw [hr']
    exact mem_erase.mpr ⟨fun e => hy (e ▸ hz), mem_insert_of_mem (hH true hz)⟩

/-- A universal paired member is not one of the anchored tips. -/
lemma FirstFamily.paired_not_anchor (F : FirstFamily G) (hG : Host G)
    {H : Bool → Finset V} (ha : F.Anchors H) {s : State G} (hs : s ∈ F.carrier)
    {C D : Finset V} (hp : F.PairedIndex C D) (right : Bool) {x : V}
    (hx : UniversalIn (G := G) (C ∪ D) x) : x ∉ H right := by
  intro hm
  obtain ⟨A, T, he, hc, hxT, _⟩ := ha.tipFor right x hm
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

/-- The large-class replacement in Corollary 5.3(1), with both sets of holds. -/
lemma FirstFamily.l53_large_replacement (F : FirstFamily G) (hG : Host G)
    {H : Bool → Finset V} (ha : F.Anchors H) (hmax : F.MaximalTips H)
    {M : MarkMatching G} {s : State G} (hs : s ∈ F.carrier) (hH : Holds H s) (hM : Holds M.marks s)
    (hfull : s.vacancies = ∅) (right : Bool) {x y : V}
    (hx : x ∈ (s.orient right).left) (hf : (s.orient right).FreeLeft x)
    (hr : (s.orient right).ReleasableLeft x) (hy : y ∈ nb G (s.orient right).right x)
    (hyH : y ∉ H (!right)) (hyM : y ∉ M.marks (!right))
    (h7 : 7 ≤ (fiveClass G (insert x (nb G (s.orient right).right x))).card) :
    ∃ t ∈ F.carrier, Holds H t ∧ Holds M.marks t ∧
      (s.orient right).DirectReplacement (t.orient right) x y := by
  obtain ⟨t, ht, htH, hrp⟩ := F.l48_large_direct hG ha hmax hs hH hfull right hx hf hr hy hyH h7
  have hxM : x ∉ M.marks right :=
    fun hxM => M.not_releasable hG (F.primary s hs) hM right hxM hr
  refine ⟨t, ht, htH, ?_, hrp⟩
  cases right
  · exact hrp.preserves_holds hM hxM hyM
  · let holds (b : Bool) := M.marks (!b)
    have hsM : Holds holds s.swap := by intro b; cases b <;> exact hM _
    have htM := DirectReplacement.preserves_holds (s := s.swap) (t := t.swap) hrp
      (H := holds) hsM hxM hyM
    intro b
    cases b
    · exact htM true
    · exact htM false

lemma FirstFamily.active_free_support_orient (F : FirstFamily G) (hG : Host G)
    {s : State G} (hs : s ∈ F.carrier) (hf : s.vacancies = ∅) (right : Bool)
    {x : V} (hx : x ∈ (s.orient right).left) (hfree : (s.orient right).FreeLeft x)
    (hr : (s.orient right).ReleasableLeft x) :
    let Q := nb G (s.orient right).right x
    let C := fiveClass G (insert x Q)
    F.Active (!right) C ∧ s.side (!right) ∩ C = Q := by
  cases right
  · exact F.active_free_support hG hs hf hx hfree hr
  · obtain ⟨hA, he⟩ := F.swap.active_free_support hG (s := s.swap)
      (by change s.swap.swap ∈ F.carrier; rwa [swap_involutive]) hf hx hfree hr
    obtain ⟨t, ht, w, hw, hi, hb⟩ := hA
    exact ⟨⟨t.swap, ht, w, hw, hi, hb⟩, he⟩

private lemma full_partition_class {s : State G} (hf : s.vacancies = ∅) (D : Finset V) :
    (s.left ∩ D).card + (s.right ∩ D).card = D.card := by
  have he : (s.left ∩ D) ∪ (s.right ∩ D) = D := by
    ext x
    simp only [mem_union, mem_inter, ← or_and_right]
    exact and_iff_right_of_imp fun _ => full_cover hf x
  rw [← card_union_of_disjoint (s.sepSides.mono inter_subset_left inter_subset_left), he]


lemma l53_eight_universal {s : State G} (hG : Host G) (hf : s.vacancies = ∅)
    {K : Finset V} (hK : Five G K) {x : V}
    (h8 : (fiveClass G K).card = 8) (h4 : (s.right ∩ fiveClass G K).card = 4)
    (hx : x ∈ fiveClass G K) (hfree : s.FreeLeft x) :
    ((s.left ∩ fiveClass G K).filter (UniversalIn (G := G) (fiveClass G K))).card ≤ 2 := by
  let D := fiveClass G K
  let R := s.left ∩ D
  let U := R.filter (UniversalIn (G := G) D)
  have hR4 : R.card = 4 := by
    have hh := full_partition_class hf D
    change (s.right ∩ D).card = 4 at h4
    change D.card = 8 at h8
    rw [h4, h8] at hh
    change R.card + 4 = 8 at hh
    omega
  have forbid (y : V) (hy : y ∈ D) (hyR : y ∉ R) (hcl : Clq G (insert y R)) : False := by
    have h5 : Five G (insert y R) := ⟨hcl, by rw [card_insert_of_notMem hyR, hR4]⟩
    have he := (hG.reach_of_class_subset hK h5 (insert_subset hy inter_subset_right)).class_eq
    have hp : Present (G := G) s.left D :=
      ⟨R, inter_subset_left, ⟨hcl.sub (subset_insert _ _), hR4⟩, insert y R, h5, subset_insert _ _, he.symm⟩
    exact hfree D hp (fun ⟨A, hA, _⟩ => by
      have hs := hA.fiveClique.2
      change D.card = 8 at h8
      omega) hx
  rcases (hG.l29 hK).1 with ⟨hcl, _, _⟩ | ⟨A, T, he, hc, _⟩
  · have ex : ∃ y ∈ D, y ∉ R := not_subset.mp fun h => by
      have hh := card_le_card h
      change D.card = 8 at h8
      omega
    obtain ⟨y, hy, hyR⟩ := ex
    exact False.elim (forbid y hy hyR (hcl.sub (insert_subset hy inter_subset_right)))
  · by_contra hn
    change D = A ∪ T at he
    change ¬ U.card ≤ 2 at hn
    have huA : U ⊆ A := by
      intro z hz
      have hzU := (mem_filter.mp hz).2
      have hzD : z ∈ A ∪ T := he ▸ hzU.1
      apply (mem_union.mp hzD).resolve_right
      intro hzT
      obtain ⟨y, hyT, hyz⟩ := not_subset.mp (show ¬ T ⊆ {z} from fun h => by
        have hcard := card_le_card h
        rw [card_singleton] at hcard
        have := hc.t2
        omega)
      exact hc.hT z hzT y hyT (hzU.2 y (he.symm ▸ mem_union_right _ hyT)
        (fun e => hyz (mem_singleton.mpr e)))
    have hRT : (R ∩ T).card ≤ 1 := by
      have hd : Disjoint U (R ∩ T) := hc.disj.mono huA inter_subset_right
      have hsub : U ∪ (R ∩ T) ⊆ R := union_subset (filter_subset _ _) inter_subset_left
      have hb := card_le_card hsub
      rw [card_union_of_disjoint hd, hR4] at hb
      omega
    have hRcl : Clq G R := by
      intro a ha b hb hne
      have ha' : a ∈ A ∪ T := he ▸ (mem_inter.mp ha).2
      have hb' : b ∈ A ∪ T := he ▸ (mem_inter.mp hb).2
      rcases mem_union.mp ha' with haA | haT
      · exact hc.u a haA b hb' hne.symm
      · rcases mem_union.mp hb' with hbA | hbT
        · exact (hc.u b hbA a ha' hne).symm
        · exact False.elim (hne (card_le_one.mp hRT _ (mem_inter.mpr ⟨ha, haT⟩) _ (mem_inter.mpr ⟨hb, hbT⟩)))
    by_cases hsub : A ⊆ R
    · have hRA : R = A := (eq_of_subset_of_card_le hsub (by rw [hR4]; exact hc.c4)).symm
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < T.card from lt_of_lt_of_le (by decide) hc.t2)
      exact forbid y (he.symm ▸ mem_union_right _ hy)
        (fun h => disjoint_left.mp hc.disj (hRA ▸ h) hy) (hRA.symm ▸ hc.clq_insert hy)
    · obtain ⟨y, hy, hyR⟩ := not_subset.mp hsub
      exact forbid y (he.symm ▸ mem_union_left _ hy) hyR (hRcl.insert fun a ha hne =>
        hc.u y hy a (he ▸ (mem_inter.mp ha).2) hne)


lemma MarkIndexing.l53_support_count {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) (hG : Host G) (hbal : M.Balanced I.index)
    {H : Bool → Finset V} (ha : F.Anchors H) (hmax : F.MaximalTips H)
    {s : State G} (hs : s ∈ F.carrier) (hH : Holds H s) (hM : Holds M.marks s)
    (hfull : s.vacancies = ∅) (right : Bool) {x : V}
    (hx : x ∈ (s.orient right).left) (hf : (s.orient right).FreeLeft x)
    (hr : (s.orient right).ReleasableLeft x) {P : Finset V}
    (hP : ∀ z ∈ P, z ∈ (s.orient right).left ∧ (s.orient right).FreeLeft z ∧
      (s.orient right).ReleasableLeft z ∧ nb G (s.orient right).right z = nb G (s.orient right).right x) :
    P.card ≤ (nb G (s.orient right).right x \ (H (!right) ∪ M.marks (!right))).card := by
  let a := s.orient right
  let Q := nb G a.right x
  let K := insert x Q
  let C := fiveClass G K
  let i := (!right,C)
  let U := I.labelMarks i right
  let W := I.labelMarks i (!right)
  let B := Q ∩ H (!right)
  have haL := orient_left s right
  have haR := orient_right s right
  have haP := orient_primary (F.primary s hs) right
  have haF : a.vacancies = ∅ := (orient_vacancies s right).trans hfull
  have hQ : Pack G Q := (releasable_support hG haP hx hr).2.2.2.1
  have hK : Five G K := pack_extend hQ (fun h => (mem_nb.mp h).2.ne rfl) (fun _ h => (mem_nb.mp h).2)
  obtain ⟨hactive, hQ'⟩ := F.active_free_support_orient hG hs hfull right hx hf hr
  have hQeq : a.right ∩ C = Q := haR.symm ▸ hQ'
  have hW : W.card ≤ U.card + if (I.split C).isSome then 2 else 1 := by
    have he := I.label_balance hbal i (!right)
    rwa [Bool.not_not] at he
  have hul : ∀ z ∈ U, z ∈ a.left ∩ C ∧ UniversalIn (G := G) C z := by
    intro z hz
    obtain ⟨hm, k, he⟩ := mem_filter.mp hz
    have hm' : z ∈ M.marks false ∪ M.marks true := by
      cases right
      · exact mem_union_left _ hm
      · exact mem_union_right _ hm
    have hh := I.validFor z hm'
    rw [he] at hh
    exact ⟨mem_inter.mpr ⟨haL.symm ▸ hM right hm, hh.2.1.1⟩, hh.2.1⟩
  have hpU : ∀ z ∈ P, z ∈ a.left ∩ C ∧ UniversalIn (G := G) C z := by
    intro z hz
    obtain ⟨hzL, hzF, hzR, hQz⟩ := hP z hz
    have hh := (F.l48_potential_universal hG ha hmax hs hH hfull right hzL hzF hzR).1
    rw [hQz] at hh
    have hKz : Five G (insert z Q) := by
      change nb G a.right z = Q at hQz
      rw [← hQz]
      exact pack_extend (releasable_support hG haP hzL hzR).2.2.2.1
        (fun h => (mem_nb.mp h).2.ne rfl) (fun _ h => (mem_nb.mp h).2)
    have e : fiveClass G (insert z Q) = C := FiveReach.class_eq (.single
      ⟨hKz, hK, hQ.2 ▸ card_le_card (show Q ⊆ insert z Q ∩ K from
        fun y hy => mem_inter.mpr ⟨mem_insert_of_mem hy, mem_insert_of_mem hy⟩)⟩)
    have hzU : UniversalIn (G := G) C z := by
      change UniversalIn (G := G) (fiveClass G (insert z Q)) z at hh
      exact e ▸ hh
    exact ⟨mem_inter.mpr ⟨hzL, hzU.1⟩, hzU⟩
  have hdPU : Disjoint P U := disjoint_left.mpr fun z hz hzU =>
    M.not_releasable hG (F.primary s hs) hM right (mem_filter.mp hzU).1 (hP z hz).2.2.1
  have hPU : P ∪ U ⊆ a.left ∩ C :=
    union_subset (fun z hz => (hpU z hz).1) (fun z hz => (hul z hz).1)
  have hPUcount := card_le_card hPU
  rw [card_union_of_disjoint hdPU] at hPUcount
  have hpart : (a.left ∩ C).card + 4 = C.card := by
    have hh := full_partition_class haF C
    rwa [hQeq, hQ.2] at hh
  have h8 := hG.class_card hK
  have hu2 (hC8 : C.card = 8) : P.card + U.card ≤ 2 := by
    have hh := l53_eight_universal hG haF hK hC8 (hQeq.symm ▸ hQ.2)
      (FiveReach.subset_class .refl hK (mem_insert_self _ _)) hf
    have hsub : P ∪ U ⊆ (a.left ∩ C).filter (UniversalIn (G := G) C) :=
      union_subset (fun z hz => mem_filter.mpr (hpU z hz)) (fun z hz => mem_filter.mpr (hul z hz))
    exact ((card_union_of_disjoint hdPU).symm ▸ card_le_card hsub).trans hh
  have anchor_label (q : V) (hq : q ∈ B) : ha.label (!right) q = C := by
    obtain ⟨hqQ, hqH⟩ := mem_inter.mp hq
    obtain ⟨A,T,he,_,hqT,_⟩ := ha.tipFor (!right) q hqH
    have h1 : q ∈ s.side (!right) ∩ ha.label (!right) q :=
      mem_inter.mpr ⟨hH (!right) hqH, he.symm ▸ mem_union_right _ hqT⟩
    have h2 : q ∈ s.side (!right) ∩ C := hQ'.symm ▸ hqQ
    by_contra hn
    exact disjoint_left.mp (F.l44_active_disjoint hG hs hn (ha.active (!right) q hqH) hactive) h1 h2
  have hB1 : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu w hw
    exact ha.distinct (!right) (mem_inter.mp hu).2 (mem_inter.mp hw).2
      ((anchor_label u hu).trans (anchor_label w hw).symm)
  have anchor_tip (q : V) (hq : q ∈ B) : ¬ Clq G C ∧
      ∃ z ∈ a.left ∩ C, ¬ UniversalIn (G := G) C z := by
    obtain ⟨hqQ, hqH⟩ := mem_inter.mp hq
    obtain ⟨A,T,he,hc,hqT,_⟩ := ha.tipFor (!right) q hqH
    have hC := (anchor_label q hq).symm.trans he
    obtain ⟨z, hzT, hzn⟩ := not_subset.mp (show ¬ T ⊆ {q} from fun h => by
      have hh := card_le_card h
      rw [card_singleton] at hh
      have := hc.t2
      omega)
    have hne : z ≠ q := fun e => hzn (mem_singleton.mpr e)
    have hzC : z ∈ C := hC.symm ▸ mem_union_right _ hzT
    have hqC : q ∈ C := hC.symm ▸ mem_union_right _ hqT
    have hnzR : z ∉ a.right := fun hzR =>
      hc.hT z hzT q hqT (hQ.1 z (hQeq ▸ mem_inter.mpr ⟨hzR, hzC⟩) q hqQ hne)
    exact ⟨fun hcl => hc.hT z hzT q hqT (hcl z hzC q hqC hne),
      z, mem_inter.mpr ⟨(full_cover haF z).resolve_right hnzR, hzC⟩,
      fun hU => hc.hT z hzT q hqT (hU.2 q hqC hne.symm)⟩
  have hbudget : P.card + (B.card + W.card) ≤ 4 := by
    by_cases hb : B.Nonempty
    · obtain ⟨q, hq⟩ := hb
      obtain ⟨hncl, z, hz, hzU⟩ := anchor_tip q hq
      have hnSplit : ¬ (I.split C).isSome = true := fun he =>
        let ⟨_, hS⟩ := (I.split_iff C).mp he
        hncl hS.sixClique
      have hW1 : W.card ≤ U.card + 1 := by simpa [hnSplit] using hW
      by_cases hC8 : C.card = 8
      · have := hu2 hC8
        omega
      · have hn : z ∉ P ∪ U := fun h => (mem_union.mp h).elim
          (fun hz => hzU (hpU z hz).2) (fun hz => hzU (hul z hz).2)
        have hh := card_le_card (insert_subset hz hPU)
        rw [card_insert_of_notMem hn, card_union_of_disjoint hdPU] at hh
        change C.card ≤ 8 at h8
        omega
    · have hb0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hb)
      by_cases hSplit : (I.split C).isSome = true
      · obtain ⟨L, hL⟩ := (I.split_iff C).mp hSplit
        have h6 := hL.sixCard
        simp only [hSplit, if_true] at hW
        omega
      · have hW1 : W.card ≤ U.card + 1 := by simpa [hSplit] using hW
        by_cases hC8 : C.card = 8
        · have := hu2 hC8
          omega
        · change C.card ≤ 8 at h8
          omega
  let r := (a.vacateLeft hx).orient right
  have hstep : FirstStep s r := by
    cases right
    · exact FirstStep.releaseLeft hx hfull hf hr
    · exact FirstStep.releaseRight hx hfull hf hr
  have hrF := F.closed hs hstep
  have hrV : x ∈ r.vacancies := by cases right <;> exact mem_insert_self _ _
  have hrY : r.side (!right) = a.right := by cases right <;> rfl
  have hKDr : K ⊆ insert x (r.side (!right)) := hrY.symm ▸ insert_subset_insert _ (nb_sub _ _)
  have hOr : (r.orient (!right)).left = r.side (!right) := orient_left r (!right)
  have hmarked : Q ∩ M.marks (!right) ⊆ W := by
    intro y hy
    obtain ⟨hyQ, hyM⟩ := mem_inter.mp hy
    have hyR : y ∈ r.side (!right) := hrY.symm ▸ nb_sub _ _ hyQ
    have hn : y ≠ x := (mem_nb.mp hyQ).2.ne.symm
    have h4 : (nb G (r.orient (!right)).left x).card = 4 := by
      rw [hOr, hrY, hQ.2]
    have hAlt := (l34_four hG (orient_primary (F.primary r hrF) (!right))
      ((orient_vacancies r (!right)).symm ▸ hrV) hK (hOr.symm ▸ hKDr) h4).1
      y (mem_insert_of_mem hyQ) hn
    have hyM' : y ∈ M.marks false ∪ M.marks true := by
      cases right
      · exact mem_union_right _ hyM
      · exact mem_union_left _ hyM
    exact mem_filter.mpr ⟨hyM, (I.alternative hG hrF (!right) hrV hyR hAlt hyM' hK hKDr).1⟩
  have hsub : (H (!right) ∪ M.marks (!right)) ∩ Q ⊆ B ∪ W := by
    intro z hz
    obtain ⟨hz, hQ⟩ := mem_inter.mp hz
    exact (mem_union.mp hz).elim
      (fun hz => mem_union_left _ (mem_inter.mpr ⟨hQ, hz⟩))
      (fun hz => mem_union_right _ (hmarked (mem_inter.mpr ⟨hQ, hz⟩)))
  have hcount := (card_le_card hsub).trans (card_union_le B W)
  change P.card ≤ (Q \ (H (!right) ∪ M.marks (!right))).card
  rw [card_sdiff, hQ.2]
  omega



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


lemma MarkIndexing.index_of_sole {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) (hG : Host G) {s : State G} (hs : s ∈ F.carrier)
    {x : V} {i : RequiredLabel V} (hsole : s.SoleRequiredAt x i)
    (hm : x ∈ M.marks false ∪ M.marks true) :
    ∃ slot, I.index x = MarkIndex.required i slot ∧ ValidSlot x (I.split i.2) slot := by
  have h := I.validFor x hm
  cases e : I.index x with
  | required j slot =>
    rw [e] at h
    have hj := h.1 s hs
    have e' := hsole.2.2 j hj.1 hj.2.1
    exact ⟨slot, congrArg (fun k => MarkIndex.required k slot) e', e' ▸ h.2.2⟩
  | paired C D =>
    rw [e] at h
    obtain ⟨hC, hnC, hxC, hD, hnD, hxD, _⟩ := F.paired_index_required_labels hG h.1 hs h.2
    have eC := hsole.2.2 (false, C) ⟨hC, hnC⟩ hxC
    have eD := hsole.2.2 (true, D) ⟨hD, hnD⟩ hxD
    exact False.elim (Bool.false_ne_true (congrArg Prod.fst (eC.trans eD.symm)))

lemma FirstFamily.sole_clique_not_anchor (F : FirstFamily G) (hG : Host G)
    {H : Bool → Finset V} (ha : F.Anchors H) {s : State G} (hs : s ∈ F.carrier)
    (right : Bool) {v : V} {i : RequiredLabel V} (hv : s.SoleRequiredAt v i)
    (hc : Clq G i.2) : v ∉ H right := by
  intro h
  obtain ⟨A,T,he,hcore,hvT,_⟩ := ha.tipFor right v h
  have hAct := ha.active right v h
  have hP : Present (G := G) (s.side right) (ha.label right v) :=
    ⟨_, F.l44_active_pack hG hs hAct⟩
  have hno : ¬ (if right then s.swap.OptionalLeft (ha.label right v) else s.OptionalLeft (ha.label right v)) := by
    intro ho
    obtain ⟨t, ht, w, hw, hI, _⟩ := hAct
    have ho' := (F.optional s hs t ht right (ha.label right v)).mp ho
    cases right
    · exact optional_not_incident hG hw ho' hI
    · exact optional_not_incident hG (s := t.swap) hw ho' hI
  have e := hv.2.2 (right,ha.label right v) ⟨hP,hno⟩ (he.symm ▸ mem_union_right _ hvT)
  have hC : i.2 = A ∪ T := (congrArg Prod.snd e).symm.trans he
  obtain ⟨z, hz, hn⟩ := not_subset.mp (show ¬ T ⊆ {v} from fun h => by
    have hh := card_le_card h
    rw [card_singleton] at hh
    have := hcore.t2
    omega)
  exact hcore.hT z hz v hvT (hc z (hC.symm ▸ mem_union_right _ hz) v
    (hC.symm ▸ mem_union_right _ hvT) (fun e => hn (mem_singleton.mpr e)))


lemma FirstFamily.valid_index_of_sole (F : FirstFamily G)
    (split : ∀ D : Finset V, Option (SpecialSplit (G := G) D))
    {s : State G} (hs : s ∈ F.carrier) {i : RequiredLabel V} {v : V}
    (hsole : s.SoleRequiredAt v i) (hu : UniversalIn (G := G) i.2 v) :
    ∃ k, ValidMarkIndex F split v k := by
  have hAll : ∀ t ∈ F.carrier, t.SoleRequiredAt v i :=
    fun _ ht => F.sole_required_invariant hs ht hsole
  cases e : split i.2 with
  | none =>
    refine ⟨MarkIndex.required i none,hAll,hu,?_⟩
    simp [e, ValidSlot]
  | some p =>
    have hv := (mem_union.mp (p.union_eq.symm ▸ hu.1))
    rcases hv with hv | hv
    · refine ⟨MarkIndex.required i (some false),hAll,hu,?_⟩
      simpa [e, ValidSlot] using hv
    · refine ⟨MarkIndex.required i (some true),hAll,hu,?_⟩
      simpa [e, ValidSlot] using hv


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


private lemma FirstFamily.valid_index_not_anchor (F : FirstFamily G) (hG : Host G)
    {H : Bool → Finset V} (ha : F.Anchors H) {s : State G} (hs : s ∈ F.carrier)
    {split : ∀ D : Finset V, Option (SpecialSplit (G := G) D)} {x : V}
    {i : MarkIndex V} (hi : ValidMarkIndex F split x i) (b : Bool) : x ∉ H b := by
  cases i with
  | paired C D => exact F.paired_not_anchor hG ha hs hi.1 b hi.2
  | required i slot =>
    intro hm
    obtain ⟨A,T,he,hcore,hxT,_⟩ := ha.tipFor b x hm
    have hA := ha.active b x hm
    have hno : ¬ (if b then s.swap.OptionalLeft (ha.label b x) else s.OptionalLeft (ha.label b x)) := by
      intro ho
      obtain ⟨t, ht, v, hv, hI, _⟩ := hA
      have hh := (F.optional s hs t ht b _).mp ho
      cases b
      · exact optional_not_incident hG hv hh hI
      · exact optional_not_incident hG (s := t.swap) hv hh hI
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




private lemma FirstFamily.mem_swap_carrier (F : FirstFamily G) {s : State G} (hs : s ∈ F.carrier) :
    s.swap ∈ F.swap.carrier := by
  change s.swap.swap ∈ F.carrier
  have h : s.swap.swap = s := by cases s; rfl
  rwa [h]


section Balance

private lemma side_cover {s : State G} (hf : s.vacancies = ∅) (b : Bool) :
    s.side b ∪ s.side (!b) = univ := by
  have h : s.left ∪ s.right = univ := by simpa [hf] using s.cover
  cases b
  · exact h
  · exact (union_comm _ _).trans h

private lemma side_disjoint (s : State G) (b : Bool) :
    Disjoint (s.side b) (s.side (!b)) := by
  cases b
  · exact s.sepSides
  · exact s.sepSides.symm

private lemma side_partition {s : State G} (hf : s.vacancies = ∅) (b : Bool)
    (D : Finset V) : (s.side b ∩ D).card + (s.side (!b) ∩ D).card = D.card := by
  rw [← card_union_of_disjoint ((side_disjoint s b).mono inter_subset_left inter_subset_left),
    ← union_inter_distrib_right, side_cover hf, univ_inter]

private lemma FirstFamily.free_required_orient (F : FirstFamily G) (hG : Host G)
    {s : State G} (hs : s ∈ F.carrier) (hf : s.vacancies = ∅) (b : Bool)
    {x : V} (hx : x ∈ (s.orient b).left) (hfree : (s.orient b).FreeLeft x)
    (hr : (s.orient b).ReleasableLeft x) :
    s.SoleRequiredAt x (!b, fiveClass G (insert x (nb G (s.orient b).right x))) := by
  cases b
  · exact F.free_sole_required hG hs hf hx hfree hr
  · have he : s.swap.swap = s := by cases s; rfl
    have h := F.swap.free_sole_required hG (F.mem_swap_carrier hs) hf hx hfree hr
    change s.SoleRequiredAt x (false, fiveClass G (insert x (nb G s.swap.right x)))
    simpa only [he, Bool.not_true] using h.swap



lemma FirstFamily.balanceChoices_disjoint (F : FirstFamily G) (H : Bool → Finset V)
    (M : MarkMatching G) {i j : RequiredLabel V} (hne : i ≠ j) :
    Disjoint (F.balanceChoices H M i) (F.balanceChoices H M j) := by
  obtain ⟨s, hs, _⟩ := F.full
  apply disjoint_left.mpr
  intro x hx hy
  have hi := ((mem_filter.mp hx).2.2.1 s hs)
  have hj := ((mem_filter.mp hy).2.2.1 s hs)
  exact hne (hj.2.2 _ hi.1 hi.2.1)

lemma FirstFamily.potential_mem_balanceChoices (F : FirstFamily G) (hG : Host G)
    {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {M : MarkMatching G} {s : State G} (hs : s ∈ F.carrier)
    (hH : Holds H s) (hM : Holds M.marks s) (hf : s.vacancies = ∅)
    (b : Bool) {x : V} (hx : x ∈ (s.orient b).left) (hfree : (s.orient b).FreeLeft x)
    (hr : (s.orient b).ReleasableLeft x) :
    x ∈ F.balanceChoices H M (!b, fiveClass G (insert x (nb G (s.orient b).right x))) := by
  let i : RequiredLabel V := (!b, fiveClass G (insert x (nb G (s.orient b).right x)))
  have sole := F.free_required_orient hG hs hf b hx hfree hr
  have hu := (F.l48_potential_universal hG ha hTips hs hH hf b hx hfree hr).1
  have hxH : x ∉ H false ∪ H true := by
    obtain ⟨split, _⟩ := SpecialSplit.exists_choices hG
    obtain ⟨k, hk⟩ := F.valid_index_of_sole split hs sole hu
    exact fun h => (mem_union.mp h).elim (F.valid_index_not_anchor hG ha hs hk false)
      (F.valid_index_not_anchor hG ha hs hk true)
  exact mem_filter.mpr ⟨mem_univ _, hu, fun _ ht => F.sole_required_invariant hs ht sole, hxH,
    M.releasable_unmarked hG (F.primary s hs) hM b hx hr⟩



lemma MarkIndexing.balanceTerm_eq_residual {F : FirstFamily G} {M : MarkMatching G}
    (J : MarkIndexing F M) (H : Bool → Finset V) {s : State G}
    (hG : Host G) (hs : s ∈ F.carrier) (hf : s.vacancies = ∅) (hm : Holds M.marks s)
    (i : RequiredLabel V) (ha : F.Active i.1 i.2) :
    let rest (b : Bool) := (s.side b ∩ i.2) \ (F.balanceChoices H M i ∪ J.labelMarks i b)
    J.balanceTerm H s i = max ((rest i.1).card - (rest (!i.1)).card - (1 : ℤ)) 0 := by
  let P := F.balanceChoices H M i
  have hPD : P ⊆ i.2 := fun _ hv => (mem_filter.mp hv).2.1.1
  have count (b : Bool) :
      ((((s.side b ∩ i.2) \ (P ∪ J.labelMarks i b)).card : ℕ) : ℤ) =
        ((s.side b ∩ i.2).card : ℤ) - (s.side b ∩ P).card - (J.labelMarks i b).card := by
    have hM : J.labelMarks i b ⊆ M.marks b := filter_subset _ _
    have hsub : J.labelMarks i b ⊆ s.side b ∩ i.2 :=
      subset_inter (hM.trans (hm b)) (J.labelMarks_subset i b)
    have hInt : (s.side b ∩ i.2) ∩ (P ∪ J.labelMarks i b) =
        (s.side b ∩ P) ∪ J.labelMarks i b := by
      rw [inter_union_distrib_left, inter_eq_right.mpr hsub, inter_assoc, inter_eq_right.mpr hPD]
    have hd : Disjoint (s.side b ∩ P) (J.labelMarks i b) := by
      apply disjoint_left.mpr
      intro x hx hxm
      have hx' := (mem_filter.mp (mem_inter.mp hx).2).2.2.2.2
      cases b
      · exact hx' (mem_union_left _ (hM hxm))
      · exact hx' (mem_union_right _ (hM hxm))
    have hcount := card_inter_add_card_sdiff (s.side b ∩ i.2) (P ∪ J.labelMarks i b)
    rw [hInt, card_union_of_disjoint hd] at hcount
    omega
  have hD := side_partition hf i.1 i.2
  have hP := side_partition hf i.1 P
  have h4 := F.l44_active_card hG hs ha
  dsimp only
  rw [count i.1, count (!i.1)]
  unfold MarkIndexing.balanceTerm
  change max ((7 : ℤ) - i.2.card + _ - _ + 2 * (s.side (!i.1) ∩ P).card - P.card) 0 = _
  congr 1
  omega


private lemma swap_swap_eq (s : State G) : s.swap.swap = s := by cases s; rfl

private lemma DirectReplacement.full_target {s t : State G} {x y : V}
    (h : s.DirectReplacement t x y) : t.vacancies = ∅ := by
  obtain ⟨r, he, hv, ho, rfl⟩ := h.exchange
  change r.vacancies.erase y = ∅
  rw [he.vacancies_eq]
  change (insert y ((insert x s.vacancies).erase x)).erase y = ∅
  simp [h.full]

private lemma DirectReplacement.sides {s t : State G} {x y : V} (h : s.DirectReplacement t x y) :
    t.left = insert y (s.left.erase x) ∧ t.right = insert x (s.right.erase y) := by
  obtain ⟨r, he, hv, ho, rfl⟩ := h.exchange
  change insert y r.right = _ ∧ r.left = _
  rw [he.right_eq, he.left_eq]
  refine ⟨rfl, ?_⟩
  have hy : y ∈ s.right := he.occupied
  have hne : x ≠ y := fun e => disjoint_left.mp s.sepSides h.occupied (e.symm ▸ hy)
  change (insert x s.right).erase y = _
  ext a
  simp only [mem_insert, mem_erase]
  exact ⟨fun ⟨hn, ha⟩ => ha.imp id (fun ha => ⟨hn,ha⟩),
    fun h' => h'.elim (fun e => ⟨fun e' => hne (e.symm.trans e'),Or.inl e⟩)
      (fun ⟨hn,ha⟩ => ⟨hn,Or.inr ha⟩)⟩

private lemma DirectReplacement.preserves_oriented_holds {s t : State G} {x y : V}
    (b : Bool) (h : (s.orient b).DirectReplacement (t.orient b) x y)
    {U : Bool → Finset V} (hu : Holds U s) (hx : x ∉ U b) (hy : y ∉ U (!b)) :
    Holds U t := by
  cases b
  · exact h.preserves_holds hu hx hy
  · let rev (c : Bool) := U (!c)
    have hu' : Holds rev s.swap := by intro c; cases c <;> exact hu _
    have ht := h.preserves_holds hu' hx hy
    intro c
    cases c
    · exact ht true
    · exact ht false

/-- The direct replacements by members of `Pᵢ ∩ Y` in Lemma 5.6. -/
lemma FirstFamily.l56_direct_choice (F : FirstFamily G) (hG : Host G)
    {H : Bool → Finset V} (ha : F.Anchors H) {M : MarkMatching G} {s : State G}
    (hs : s ∈ F.carrier) (hH : Holds H s) (hM : Holds M.marks s) (hf : s.vacancies = ∅)
    (b : Bool) {x y : V} (hx : x ∈ (s.orient b).left) (hfree : (s.orient b).FreeLeft x)
    (hr : (s.orient b).ReleasableLeft x)
    (hy : y ∈ s.side (!b) ∩ F.balanceChoices H M (!b, fiveClass G (insert x (nb G (s.orient b).right x)))) :
    ∃ t ∈ F.carrier, Holds H t ∧ Holds M.marks t ∧ t.vacancies = ∅ ∧
      (s.orient b).DirectReplacement (t.orient b) x y := by
  let i : RequiredLabel V := (!b, fiveClass G (insert x (nb G (s.orient b).right x)))
  have hyp := (mem_inter.mp hy).2
  obtain ⟨_,hsole,hyH,hyM⟩ := (mem_filter.mp hyp).2
  have hyQ : y ∈ nb G (s.orient b).right x :=
    (F.active_free_support_orient hG hs hf b hx hfree hr).2 ▸
      (mem_inter.mpr ⟨(mem_inter.mp hy).1,(hsole s hs).2.1⟩ : y ∈ s.side (!b) ∩ i.2)
  have hex : ∃ t ∈ F.carrier, (s.orient b).DirectReplacement (t.orient b) x y := by
    cases b
    · apply F.l46_direct hG hs hf hx hfree hr hyQ
      intro c D hp hn hyD
      have he := (hsole s hs).2.2 (c,D) ⟨hp,hn⟩ hyD
      exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    · have hss := F.mem_swap_carrier hs
      have hsole' := (hsole s hs).swap
      obtain ⟨t,ht,hd⟩ := F.swap.l46_direct hG hss hf hx hfree hr hyQ (by
        intro c D hp hn hyD
        have he := hsole'.2.2 (c,D) ⟨hp,hn⟩ hyD
        exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩)
      exact ⟨t.swap,ht,by simpa only [orient, Bool.true_eq, if_true, swap_swap_eq] using hd⟩
  obtain ⟨t,ht,hd⟩ := hex
  have hxM : x ∉ M.marks b := fun hm => M.not_releasable hG (F.primary s hs) hM b hm hr
  have hxH : x ∉ H b := by
    intro h
    obtain ⟨A,T,he,_,hxT,_⟩ := ha.tipFor b x h
    have hAct := ha.active b x h
    have hP : Present (G := G) (s.side b) (ha.label b x) := ⟨_, F.l44_active_pack hG hs hAct⟩
    have hno : ¬ (if b then s.swap.OptionalLeft (ha.label b x) else s.OptionalLeft (ha.label b x)) := by
      intro ho
      obtain ⟨t,ht,v,hv,hi,_⟩ := hAct
      have htO := (F.optional s hs t ht b _).mp ho
      cases b
      · exact optional_not_incident hG hv htO hi
      · exact optional_not_incident hG (s := t.swap) hv htO hi
    have hxC := he.symm ▸ (mem_union_right A hxT)
    cases b
    · exact hfree _ hP hno hxC
    · exact hfree _ hP hno hxC
  have target : t.vacancies = ∅ := by cases b <;> exact hd.full_target
  refine ⟨t,ht,hd.preserves_oriented_holds b hH hxH ?_,hd.preserves_oriented_holds b hM hxM ?_,target,hd⟩
  · intro hy
    cases b
    · exact hyH (mem_union_right _ hy)
    · exact hyH (mem_union_left _ hy)
  · intro hy
    cases b
    · exact hyM (mem_union_right _ hy)
    · exact hyM (mem_union_left _ hy)


private lemma DirectReplacement.marked_path {s t : State G} {x y : V}
    (hG : Host G) (b : Bool) (hs : (s.orient b).Primary)
    (h : (s.orient b).DirectReplacement (t.orient b) x y)
    (hfree : (s.orient b).FreeLeft x)
    {H : Bool → Finset V} {M : MarkMatching G}
    (hH : Holds H s) (hM : Holds M.marks s)
    (hxH : x ∉ H b) (hyH : y ∉ H (!b)) (hxM : x ∉ M.marks b) (hyM : y ∉ M.marks (!b)) :
    MarkedReach H M s t := by
  let a := s.orient b
  let r := (a.vacateLeft h.occupied).orient b
  obtain ⟨p, he, hv, ho, ht⟩ := h.exchange
  let u := p.orient (!b)
  have hp : ¬ (a.vacateLeft h.occupied).swap.OpenLeft x := by
    let Q := nb G a.right x
    have hQ := (releasable_support hG hs h.occupied h.releasable).2.2.2.1
    have hF : Five G (insert x Q) :=
      ⟨hQ.1.insert (fun _ hz _ => (mem_nb.mp hz).2),
        by rw [card_insert_of_notMem (fun hz => (mem_nb.mp hz).2.ne rfl), hQ.2]⟩
    exact fun hO => hO _ (insert_subset_insert _ (nb_sub _ _)) hF
  have hRelease : FirstStep s r := by
    cases b
    · exact FirstStep.releaseLeft h.occupied h.full hfree h.releasable
    · exact FirstStep.releaseRight h.occupied h.full hfree h.releasable
  have hExchange : VacancyStep (r,x) (u,y) := by
    cases b
    · exact VacancyStep.right (a := (r,x)) (b := (u,y)) (by
        change (a.vacateLeft h.occupied).swap.ExchangeLeft p.swap.swap x y
        rw [swap_swap_eq]
        exact he) hp
    · exact VacancyStep.left (a := (r,x)) (b := (u,y)) he hp
  have hFill : FirstStep u t := by
    cases b
    · change FirstStep p.swap t
      change t = p.swap.fillLeft hv ho at ht
      rw [ht]
      exact FirstStep.fillLeft hv ho
    · change t.swap = _ at ht
      have ht' := congrArg State.swap ht
      rw [swap_swap_eq] at ht'
      change FirstStep p t
      rw [ht']
      exact FirstStep.fillRight (s := p) hv ho
  have releaseHold (U : Bool → Finset V) (hu : Holds U s) (hx : x ∉ U b) : Holds U r := by
    have hX : r.side b = (s.side b).erase x := by cases b <;> rfl
    have hY : r.side (!b) = s.side (!b) := by cases b <;> rfl
    intro c z hz
    by_cases hc : c = b
    · subst c
      rw [hX]
      exact mem_erase.mpr ⟨fun e => hx (e ▸ hz), hu _ hz⟩
    · have hcb : c = !b := by cases c <;> cases b <;> simp at hc ⊢
      subst c
      exact hY.symm ▸ hu _ hz
  have exchangeHold (U : Bool → Finset V) (hu : Holds U r) (hy : y ∉ U (!b)) : Holds U u := by
    have hX : u.side b = r.side b := by cases b <;> exact he.right_eq
    have hY : u.side (!b) = (insert x (r.side (!b))).erase y := by cases b <;> exact he.left_eq
    intro c z hz
    by_cases hc : c = b
    · subst c
      exact hX.symm ▸ hu _ hz
    · have hcb : c = !b := by cases c <;> cases b <;> simp at hc ⊢
      subst c
      rw [hY]
      exact mem_erase.mpr ⟨fun e => hy (e ▸ hz), mem_insert_of_mem (hu _ hz)⟩
  have hrH := releaseHold H hH hxH
  have hrM := releaseHold M.marks hM hxM
  exact ((Relation.ReflTransGen.single ⟨hRelease,hrH,hrM⟩).tail
    ⟨FirstStep.exchange hExchange,exchangeHold H hrH hyH,exchangeHold M.marks hrM hyM⟩).tail
      ⟨hFill,h.preserves_oriented_holds b hH hxH hyH,h.preserves_oriented_holds b hM hxM hyM⟩

private lemma DirectReplacement.balanceScore_eq {F : FirstFamily G} {M : MarkMatching G}
    (J : MarkIndexing F M) (H : Bool → Finset V) {s t : State G} {x y : V}
    (b : Bool) (h : (s.orient b).DirectReplacement (t.orient b) x y)
    (hmem : ∀ i : RequiredLabel V, x ∈ F.balanceChoices H M i ↔ y ∈ F.balanceChoices H M i) :
    J.balanceScore H t = J.balanceScore H s := by
  have hx : x ∈ s.side b := orient_left s b ▸ h.occupied
  have hy : y ∈ s.side (!b) := by
    obtain ⟨r, he, _, _, _⟩ := h.exchange
    cases b <;> exact he.occupied
  have hSides := h.sides
  have hX : t.side b = insert y ((s.side b).erase x) := by cases b <;> exact hSides.1
  have hY : t.side (!b) = insert x ((s.side (!b)).erase y) := by cases b <;> exact hSides.2
  have card_eq {A P : Finset V} {v w : V} (hv : v ∈ A) (hw : w ∉ A) (hm : v ∈ P ↔ w ∈ P) :
      (insert w (A.erase v) ∩ P).card = (A ∩ P).card := by
    by_cases hP : v ∈ P
    · have hwP := hm.mp hP
      rw [insert_inter_of_mem hwP, erase_inter, card_insert_of_notMem,
        card_erase_of_mem (mem_inter.mpr ⟨hv,hP⟩)]
      · have := card_pos.mpr ⟨v, mem_inter.mpr ⟨hv,hP⟩⟩
        omega
      · exact fun h => hw (mem_inter.mp (mem_of_mem_erase h)).1
    · rw [insert_inter_of_notMem (fun h => hP (hm.mpr h)), erase_inter,
        erase_eq_of_notMem (fun h => hP (mem_inter.mp h).2)]
  unfold MarkIndexing.balanceScore
  apply sum_congr rfl
  intro i _
  have hc : (t.side (!i.1) ∩ F.balanceChoices H M i).card = (s.side (!i.1) ∩ F.balanceChoices H M i).card := by
    by_cases he : (!i.1) = b
    · rw [he,hX]
      exact card_eq hx (fun hh => disjoint_left.mp (side_disjoint s b) hh hy) (hmem i)
    · have eq : (!i.1) = !b := by
        obtain ⟨j,D⟩ := i
        cases j <;> cases b <;> simp at he ⊢
      rw [eq,hY]
      exact card_eq hy (fun hh => disjoint_left.mp (side_disjoint s b) hx hh) (hmem i).symm
  unfold MarkIndexing.balanceTerm
  rw [hc]

/-- A choice in `Pᵢ ∩ Y` stays in the fixed-marks component and preserves (8). -/
lemma MarkIndexing.l56_choice_preserves_balance {F : FirstFamily G} {M : MarkMatching G}
    (J : MarkIndexing F M) (hG : Host G) {H : Bool → Finset V}
    (ha : F.Anchors H) (hTips : F.MaximalTips H) {root base s : State G}
    (hs : FullMarkedState F H M root base s)
    (b : Bool) {x y : V} (hx : x ∈ (s.orient b).left) (hfree : (s.orient b).FreeLeft x)
    (hr : (s.orient b).ReleasableLeft x)
    (hy : y ∈ s.side (!b) ∩ F.balanceChoices H M (!b, fiveClass G (insert x (nb G (s.orient b).right x)))) :
    ∃ t, FullMarkedState F H M root base t ∧
      (s.orient b).DirectReplacement (t.orient b) x y ∧ J.balanceScore H t = J.balanceScore H s := by
  obtain ⟨hsF,hsR,hsH,hsM,hsPath,hsFull⟩ := hs
  let i : RequiredLabel V := (!b, fiveClass G (insert x (nb G (s.orient b).right x)))
  have hxP := F.potential_mem_balanceChoices hG ha hTips hsF hsH hsM hsFull b hx hfree hr
  have hyP := (mem_inter.mp hy).2
  obtain ⟨t,ht,htH,htM,htFull,hd⟩ := F.l56_direct_choice hG ha hsF hsH hsM hsFull b hx hfree hr hy
  have unheld {z : V} (hz : z ∈ F.balanceChoices H M i) (c : Bool) :
      z ∉ H c ∧ z ∉ M.marks c := by
    obtain ⟨_,_,hzH,hzM⟩ := (mem_filter.mp hz).2
    cases c
    · exact ⟨fun h => hzH (mem_union_left _ h), fun h => hzM (mem_union_left _ h)⟩
    · exact ⟨fun h => hzH (mem_union_right _ h), fun h => hzM (mem_union_right _ h)⟩
  have hp : (s.orient b).Primary := by
    cases b
    · exact F.primary s hsF
    · exact primary_swap (F.primary s hsF)
  have path := DirectReplacement.marked_path hG b hp hd hfree hsH hsM
    (unheld hxP b).1 (unheld hyP (!b)).1 (unheld hxP b).2 (unheld hyP (!b)).2
  refine ⟨t,⟨ht,hsR.trans (MarkedReach.toHeld path),htH,htM,hsPath.trans path,htFull⟩,hd,?_⟩
  apply hd.balanceScore_eq J H b
  intro j
  by_cases h : i = j
  · subst j
    exact iff_of_true hxP hyP
  · have disj := F.balanceChoices_disjoint H M h
    exact iff_of_false (disjoint_left.mp disj hxP) (disjoint_left.mp disj hyP)


private lemma FirstFamily.direct_entrant (F : FirstFamily G) (hG : Host G)
    {s t : State G} (hs : s ∈ F.carrier) {x y : V} (hf : s.FreeLeft x)
    (hd : s.DirectReplacement t x y) :
    y ∈ t.left ∧ t.FreeLeft y ∧ t.ReleasableLeft y ∧
      insert y (nb G t.right y) = insert x (nb G s.right x) := by
  let Q := nb G s.right x
  let K := insert x Q
  let r := s.vacateLeft hd.occupied
  obtain ⟨p,he,hv,ho,rfl⟩ := hd.exchange
  have hpF : p.swap ∈ F.carrier := by
    have hrF := F.closed hs (FirstStep.releaseLeft hd.occupied hd.full hf hd.releasable)
    have hblock : ¬ r.swap.OpenLeft x := by
      intro hopen
      have hQ := (releasable_support hG (F.primary s hs) hd.occupied hd.releasable).2.2.2.1
      have hK : Five G K := ⟨hQ.1.insert (fun z hz _ => (mem_nb.mp hz).2),
        card_insert_of_notMem (fun h => (mem_nb.mp h).2.ne rfl) |>.trans (congrArg (· + 1) hQ.2)⟩
      exact hopen _ (insert_subset_insert _ (nb_sub _ _)) hK
    refine F.closed hrF (FirstStep.exchange (VacancyStep.right (a := (r,x)) (b := (p.swap,y)) ?_ hblock))
    change r.swap.ExchangeLeft p.swap.swap x y
    rwa [swap_swap_eq]
  obtain ⟨hyF,hyR⟩ := F.fill_left_free hG hpF hv ho
  have hyL : y ∈ (p.swap.fillLeft hv ho).left := mem_insert_self _ _
  refine ⟨hyL,hyF,hyR,?_⟩
  have hQ := (releasable_support hG (F.primary s hs) hd.occupied hd.releasable).2.2.2.1
  have hK : Five G K := ⟨hQ.1.insert (fun z hz _ => (mem_nb.mp hz).2),
    card_insert_of_notMem (fun h => (mem_nb.mp h).2.ne rfl) |>.trans (congrArg (· + 1) hQ.2)⟩
  have hKD : K ⊆ insert x r.swap.left := insert_subset_insert _ (nb_sub _ _)
  have hyK : y ∈ K := by
    by_contra hn
    exact he.movable.1 K (fun z hz => mem_erase.mpr ⟨fun e => hn (e ▸ hz), hKD hz⟩) hK
  have hKD' : K ⊆ insert y p.left := he.completion_eq.symm ▸ hKD
  have hsub : K.erase y ⊆ nb G (p.swap.fillLeft hv ho).right y := by
    intro z hz
    exact mem_nb.mpr ⟨(mem_insert.mp (hKD' (mem_of_mem_erase hz))).resolve_left (mem_erase.mp hz).1,
      hK.1 y hyK z (mem_of_mem_erase hz) (mem_erase.mp hz).1.symm⟩
  have ht := F.closed hpF (FirstStep.fillLeft hv ho)
  have hcard := (releasable_support hG (F.primary _ ht) hyL hyR).2.2.2.1.2
  rw [← eq_of_subset_of_card_le hsub (by rw [hcard, card_erase_of_mem hyK, hK.2]), insert_erase hyK]

/-- Every held direct replacement after a free release preserves (8). -/
lemma MarkIndexing.l56_direct_preserves_balance {F : FirstFamily G} {M : MarkMatching G}
    (J : MarkIndexing F M) (hG : Host G) {H : Bool → Finset V} (ha : F.Anchors H)
    (hTips : F.MaximalTips H) {s t : State G} (hs : s ∈ F.carrier) (ht : t ∈ F.carrier)
    (hsH : Holds H s) (htH : Holds H t) (hsM : Holds M.marks s) (htM : Holds M.marks t)
    (b : Bool) {x y : V} (hf : (s.orient b).FreeLeft x)
    (hd : (s.orient b).DirectReplacement (t.orient b) x y) :
    J.balanceScore H t = J.balanceScore H s := by
  let i : RequiredLabel V := (!b, fiveClass G (insert x (nb G (s.orient b).right x)))
  have hsFull : s.vacancies = ∅ := by cases b <;> exact hd.full
  have htFull : t.vacancies = ∅ := by cases b <;> exact hd.full_target
  have hEntrant : y ∈ (t.orient b).left ∧ (t.orient b).FreeLeft y ∧ (t.orient b).ReleasableLeft y ∧
      insert y (nb G (t.orient b).right y) = insert x (nb G (s.orient b).right x) := by
    cases b
    · exact F.direct_entrant hG hs hf hd
    · exact F.swap.direct_entrant hG (F.mem_swap_carrier hs) hf hd
  obtain ⟨hy,hyF,hyR,hEq⟩ := hEntrant
  have hxP : x ∈ F.balanceChoices H M i :=
    F.potential_mem_balanceChoices hG ha hTips hs hsH hsM hsFull b hd.occupied hf hd.releasable
  have hyP : y ∈ F.balanceChoices H M i := by
    have h := F.potential_mem_balanceChoices hG ha hTips ht htH htM htFull b hy hyF hyR
    rwa [hEq] at h
  apply hd.balanceScore_eq J H b
  intro j
  by_cases h : i = j
  · subst j
    exact iff_of_true hxP hyP
  · have disj := F.balanceChoices_disjoint H M h
    exact iff_of_false (disjoint_left.mp disj hxP) (disjoint_left.mp disj hyP)




private lemma marked_path_valid {F : FirstFamily G} {H : Bool → Finset V} {M : MarkMatching G}
    {a b : Position G} (haF : a.1 ∈ F.carrier) (haH : Holds H a.1) (haM : Holds M.marks a.1)
    (haV : a.2 ∈ a.1.vacancies) (h : Relation.ReflTransGen (MarkedStep F H M) a b) :
    b.1 ∈ F.carrier ∧ Holds H b.1 ∧ Holds M.marks b.1 ∧ b.2 ∈ b.1.vacancies := by
  induction h with
  | refl => exact ⟨haF,haH,haM,haV⟩
  | tail _ h _ => exact ⟨h.1.2.1,h.1.2.2,h.2,h.1.1.valid⟩

private lemma marked_path_exchange {F : FirstFamily G} {H : Bool → Finset V} {M : MarkMatching G}
    {a b : Position G} (h : Relation.ReflTransGen (MarkedStep F H M) a b) :
    Relation.ReflTransGen (VacancyStep (G := G)) a b :=
  Relation.ReflTransGen.mono (fun _ _ h => h.1.1) _ _ h

private lemma marked_path_reverse {F : FirstFamily G} {H : Bool → Finset V} {M : MarkMatching G}
    {a b : Position G} (haF : a.1 ∈ F.carrier) (haH : Holds H a.1) (haM : Holds M.marks a.1)
    (haV : a.2 ∈ a.1.vacancies) (h : Relation.ReflTransGen (MarkedStep F H M) a b) :
    Relation.ReflTransGen (MarkedStep F H M) b a := by
  induction h with
  | refl => exact .refl
  | @tail p q hp hq ih =>
    obtain ⟨hF,hH,hM,_⟩ := marked_path_valid haF haH haM haV hp
    exact (Relation.ReflTransGen.single ⟨⟨hq.1.1.symm (F.primary p.1 hF),hF,hH⟩,hM⟩).trans ih

private lemma vacancy_path_departure (hG : Host G)
    {a b : Position G} (ha : a.1.Primary) (hbV : b.2 ∈ b.1.vacancies)
    (path : Relation.ReflTransGen (VacancyStep (G := G)) a b)
    (c : Bool) (hocc : b.2 ∈ a.1.side c) :
    ∃ D, Present (G := G) (a.1.side c) D ∧ b.2 ∈ D := by
  have depart {s t : State G} {v w : V} (he : s.ExchangeLeft t v w)
      (hn : ¬ s.OpenLeft v) {x : V} (hx : x ∈ s.left) :
      (∃ D, Present (G := G) s.left D ∧ x ∈ D) ∨ x ∈ t.left := by
    by_cases h : x = w
    · subst x
      unfold OpenLeft FiveFree at hn
      push Not at hn
      obtain ⟨K,hKD,hK⟩ := hn
      have hI : Incidence (G := G) s.left v (fiveClass G K) := ⟨K,hKD,hK,rfl⟩
      have hvK : v ∈ K := by
        by_contra hvK
        exact s.freeLeft K (fun z hz => (mem_insert.mp (hKD hz)).resolve_left (fun e => hvK (e ▸ hz))) hK
      have hwK : w ∈ K := by
        by_contra hwK
        exact he.movable.1 K (fun z hz => mem_erase.mpr ⟨fun e => hwK (e ▸ hz),hKD hz⟩) hK
      have hPack : Pack G (K.erase v) :=
        ⟨hK.1.sub (erase_subset _ _), by rw [card_erase_of_mem hvK,hK.2]⟩
      refine Or.inl ⟨fiveClass G K, ⟨K.erase v, ⟨?_,hPack,K,hK,erase_subset _ _,rfl⟩⟩,
        FiveReach.subset_class .refl hK hwK⟩
      exact fun z hz => (mem_insert.mp (hKD (mem_of_mem_erase hz))).resolve_left (mem_erase.mp hz).1
    · exact Or.inr (he.left_eq.symm ▸ mem_erase.mpr ⟨h,mem_insert_of_mem hx⟩)
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    cases c
    · exact False.elim (disjoint_left.mp b.1.sepLeft hocc hbV)
    · exact False.elim (disjoint_left.mp b.1.sepRight hocc hbV)
  | @head p q he _ ih =>
    have hdep : (∃ D, Present (G := G) (p.1.side c) D ∧ b.2 ∈ D) ∨ b.2 ∈ q.1.side c := by
      cases he with
      | left h hb =>
        cases c
        · exact depart h hb hocc
        · exact Or.inr (show b.2 ∈ q.1.right from h.right_eq.symm ▸ hocc)
      | right h hb =>
        cases c
        · have eq : q.1.left = p.1.left := h.right_eq
          exact Or.inr (show b.2 ∈ q.1.left from eq.symm ▸ hocc)
        · exact depart h hb hocc
    rcases hdep with h | h
    · exact h
    · obtain ⟨D,hD,hz⟩ := ih (he.primary ha) h
      exact ⟨D,(he.label_invariant hG ha c D).1.mpr hD,hz⟩

private lemma sole_mobile_label {a b : Position G} (hG : Host G)
    (ha : a.1.Primary) (haV : a.2 ∈ a.1.vacancies) (path : Relation.ReflTransGen VacancyStep a b)
    {i : RequiredLabel V} (hi : i ∈ mobileLabels a b.2) (hone : (mobileLabels a b.2).card = 1) :
    b.1.SoleRequiredAt b.2 i := by
  have path_label (j : RequiredLabel V) := l37_path hG ha haV path j.1 j.2
  have inc : Incidence (G := G) (b.1.side i.1) b.2 i.2 :=
    (path_label i).2.2.2.2.mpr (by simpa [mobileLabels,labels] using hi)
  have hp : Present (G := G) (b.1.side i.1) i.2 ∧ b.2 ∈ i.2 := by
    have hh : Present (G := G) (a.1.side i.1) i.2 ∧ b.2 ∈ i.2 := by
      simpa [mobileLabels,labels] using hi
    exact ⟨(path_label i).2.2.1.mp hh.1,hh.2⟩
  have hno : ¬ (if i.1 then b.1.swap.OptionalLeft i.2 else b.1.OptionalLeft i.2) := by
    intro ho
    cases h : i.1
    · rw [h] at inc ho
      exact optional_not_incident hG (path_label i).2.1 ho inc
    · rw [h] at inc ho
      exact optional_not_incident hG (s := b.1.swap) (path_label i).2.1 ho inc
  refine ⟨⟨hp.1,hno⟩,hp.2,fun j hj hb => ?_⟩
  have hj' : j ∈ mobileLabels a b.2 := by
    simpa [mobileLabels,labels] using And.intro ((path_label j).2.2.1.mpr hj.1) hb
  exact card_le_one.mp hone.le j hj' i hi

private lemma FirstFamily.fill_sole_mobile (F : FirstFamily G) (hG : Host G)
    {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {M : MarkMatching G} {p : Position G} (hp : p.1 ∈ F.carrier)
    (hh : Holds H p.1) (hm : Holds M.marks p.1) (hv : p.2 ∈ p.1.vacancies)
    {i : RequiredLabel V} (hi : p.1.SoleRequiredAt p.2 i) :
    ∃ t ∈ F.carrier, Holds H t ∧ Holds M.marks t ∧ t.vacancies = ∅ ∧
      FirstStep p.1 t ∧ t.side i.1 = p.1.side i.1 ∧
      t.side (!i.1) = insert p.2 (p.1.side (!i.1)) ∧ p.2 ∈ F.balanceChoices H M i := by
  have ho : (p.1.orient (!i.1)).OpenLeft p.2 := by
    intro K hKD hK
    have eq := hi.unique_incidence hG (F.primary p.1 hp) hv (!i.1)
      ⟨K, orient_left p.1 (!i.1) ▸ hKD,hK,rfl⟩
    have h := congrArg Prod.fst eq
    obtain ⟨c,D⟩ := i
    cases c <;> contradiction
  let u := p.1.orient (!i.1)
  have hv' : p.2 ∈ u.vacancies := by obtain ⟨c,D⟩ := i; cases c <;> exact hv
  let t := (u.fillLeft hv' ho).orient (!i.1)
  have hStep : FirstStep p.1 t := by
    obtain ⟨c,D⟩ := i
    cases c
    · exact FirstStep.fillRight hv ho
    · exact FirstStep.fillLeft hv ho
  have ht := F.closed hp hStep
  have hSame : t.side i.1 = p.1.side i.1 := by obtain ⟨c,D⟩ := i; cases c <;> rfl
  have hAdd : t.side (!i.1) = insert p.2 (p.1.side (!i.1)) := by obtain ⟨c,D⟩ := i; cases c <;> rfl
  have hHold (U : Bool → Finset V) (h : Holds U p.1) : Holds U t := by
    intro b
    by_cases e : b = i.1
    · subst b
      exact hSame.symm ▸ h _
    · have e' : b = !i.1 := by obtain ⟨c,D⟩ := i; cases b <;> cases c <;> simp at e ⊢
      subst b
      rw [hAdd]
      exact (h _).trans (subset_insert _ _)
  have htV : t.vacancies = ∅ := by
    have h : (p.1.vacancies.erase p.2).card = 0 := by
      rw [card_erase_of_mem hv]
      have := F.one_vacancy _ hp
      omega
    have he := card_eq_zero.mp h
    obtain ⟨c,D⟩ := i
    cases c <;> exact he
  have hx : p.2 ∈ (t.orient (!i.1)).left := by
    rw [orient_left,hAdd]
    exact mem_insert_self _ _
  have free : (t.orient (!i.1)).FreeLeft p.2 ∧ (t.orient (!i.1)).ReleasableLeft p.2 := by
    obtain ⟨c,D⟩ := i
    cases c
    · have h := F.swap.fill_left_free hG (F.mem_swap_carrier hp) hv ho
      simpa only [t,u,Prod.fst, Bool.not_false, orient, Bool.true_eq, if_true, swap_swap_eq] using h
    · exact F.fill_left_free hG hp hv ho
  have choice := F.potential_mem_balanceChoices hG ha hTips ht (hHold _ hh) (hHold _ hm)
    htV (!i.1) hx free.1 free.2
  have hsole := F.free_required_orient hG ht htV (!i.1) hx free.1 free.2
  have eq := (F.sole_required_invariant hp ht hi).2.2 _ hsole.1 hsole.2.1
  rw [eq] at choice
  exact ⟨t,ht,hHold _ hh,hHold _ hm,htV,hStep,hSame,hAdd,choice⟩


set_option maxHeartbeats 550000 in
private lemma MarkIndexing.balanceTerm_at_surplus {F : FirstFamily G} {M : MarkMatching G}
    (J : MarkIndexing F M) (hG : Host G) {H : Bool → Finset V}
    (ha : F.Anchors H) (hTips : F.MaximalTips H)
    (Jdisj : Disjoint (M.marks false ∪ M.marks true) (H false ∪ H true))
    {a p : Position G} (haF : a.1 ∈ F.carrier) (haH : Holds H a.1) (haM : Holds M.marks a.1)
    (haV : a.2 ∈ a.1.vacancies) (hp : Relation.ReflTransGen (MarkedStep F H M) a p)
    {i : RequiredLabel V} (hi : i ∈ mobileLabels a p.2) (hone : (mobileLabels a p.2).card = 1)
    (hGain : 2 * mobileOccupiedCount (mobiles (MarkedStep F H M) a) (occupiedLabels a) i <
      mobileIncidenceCount (mobiles (MarkedStep F H M) a) (mobileLabels a) i +
      mobileSoleCount (mobiles (MarkedStep F H M) a) (mobileLabels a) i) :
    F.Active i.1 i.2 ∧
    ∃ t ∈ F.carrier, Holds H t ∧ Holds M.marks t ∧ t.vacancies = ∅ ∧
      FirstStep p.1 t ∧ t.side i.1 = p.1.side i.1 ∧
      t.side (!i.1) = insert p.2 (p.1.side (!i.1)) ∧
      p.2 ∈ F.balanceChoices H M i ∧ J.balanceTerm H t i = 0 := by
  let R := MarkedStep F H M
  let N := mobiles R a
  let Y := p.1.side i.1
  let X := p.1.side (!i.1)
  let D := i.2
  let Q := Y ∩ D
  let P := F.balanceChoices H M i
  let W := J.labelMarks i i.1
  let W' := J.labelMarks i (!i.1)
  let B := Q ∩ H i.1
  let S := (X ∩ D) \ (P ∪ W')
  let NX := X ∩ (N ∩ D)
  let NY := Y ∩ (N ∩ D)
  have haP := F.primary _ haF
  obtain ⟨hpF,hpH,hpM,hpV⟩ := marked_path_valid haF haH haM haV hp
  have hpP := F.primary _ hpF
  have hsole := sole_mobile_label hG haP haV (marked_path_exchange hp) hi hone
  have h4 := hsole.four_contacts hG hpP hpV
  have hinc : Incidence (G := G) Y p.2 D :=
    (l37_path hG haP haV (marked_path_exchange hp) i.1 i.2).2.2.2.2.mpr
      (by simpa [mobileLabels,labels] using hi)
  have active : F.Active i.1 D := ⟨p.1,hpF,p.2,hpV,hinc,h4⟩
  obtain ⟨t,ht,htH,htM,htV,hStep,hSame,hAdd,hpPChoice⟩ :=
    F.fill_sole_mobile hG ha hTips hpF hpH hpM hpV hsole
  refine ⟨active,t,ht,htH,htM,htV,hStep,hSame,hAdd,hpPChoice,?_⟩
  have hQ := F.l44_active_pack hG hpF active
  have hQ4 : Q.card = 4 := F.l44_active_card hG hpF active
  have hPo : (p.1.orient i.1).Primary := by
    obtain ⟨b,D⟩ := i
    cases b
    · exact hpP
    · exact primary_swap hpP
  have hvO : p.2 ∈ (p.1.orient i.1).vacancies := by
    obtain ⟨b,D⟩ := i
    cases b <;> exact hpV
  have hQo : LabelledPack (G := G) (p.1.orient i.1).left Q D :=
    (orient_left p.1 i.1).symm ▸ hQ
  have hAdj := (l35 hG hPo hvO hQo hsole.2.1).1
  have hv_not (c : Bool) : p.2 ∉ p.1.side c := by
    cases c
    · exact fun h => disjoint_left.mp p.1.sepLeft h hpV
    · exact fun h => disjoint_left.mp p.1.sepRight h hpV
  have hK : Five G (insert p.2 Q) :=
    ⟨hQ.2.1.1.insert (fun z hz _ => hAdj z hz),
      by rw [card_insert_of_notMem (fun h => hv_not i.1 (mem_inter.mp h).1), hQ4]⟩
  have hKD : insert p.2 Q ⊆ insert p.2 (p.1.orient i.1).left := by
    rw [orient_left]
    exact insert_subset_insert _ inter_subset_left
  have hClass : fiveClass G (insert p.2 Q) = D := by
    obtain ⟨K,hK',hQK,hKD'⟩ := hQ.2.2
    exact (FiveReach.class_eq (.single ⟨hK,hK',hQ4 ▸
      card_le_card (subset_inter (subset_insert _ _) hQK)⟩)).trans hKD'
  have alt (z : V) (hz : z ∈ Q) : (p.1.orient i.1).AlternativeLeft p.2 z := by
    apply (l34_four hG hPo hvO hK hKD (by rwa [orient_left])).1 z (mem_insert_of_mem hz)
    exact fun he => hv_not i.1 (he ▸ (mem_inter.mp hz).1)
  have hW : W ⊆ Q := subset_inter ((filter_subset _ _).trans (hpM i.1)) (J.labelMarks_subset i i.1)
  have hBW : Disjoint B W := by
    apply disjoint_left.mpr
    intro z hz hw
    have hzH := (mem_inter.mp hz).2
    have hzM := (mem_filter.mp hw).1
    obtain ⟨b,D⟩ := i
    cases b
    · exact disjoint_left.mp Jdisj (mem_union_left _ hzM) (mem_union_left _ hzH)
    · exact disjoint_left.mp Jdisj (mem_union_right _ hzM) (mem_union_right _ hzH)
  have hBlabel : ∀ z ∈ B, ha.label i.1 z = D := by
    intro z hz
    obtain ⟨hzQ,hzH⟩ := mem_inter.mp hz
    have h := (F.anchor_alternative hG ha hpF hpH i.1 hpV hzH (alt z hzQ) hK
      ((orient_left p.1 i.1) ▸ hKD)).1
    exact h.trans hClass
  have hB1 : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact ha.distinct i.1 (mem_inter.mp hx).2 (mem_inter.mp hy).2
      ((hBlabel x hx).trans (hBlabel y hy).symm)
  have marked_not_mobile {z : V} (hz : z ∈ N) (b : Bool) : z ∉ M.marks b := by
    obtain ⟨u,hu,he⟩ := (mem_filter.mp hz).2
    obtain ⟨_,_,huM,huV⟩ := marked_path_valid haF haH haM haV hu
    intro hm
    have huS : u.2 ∈ u.1.side b := huM b (he.symm ▸ hm)
    cases b
    · exact disjoint_left.mp u.1.sepLeft huS huV
    · exact disjoint_left.mp u.1.sepRight huS huV
  have opp_not_choice {z : V} (hz : z ∈ N) (hzX : z ∈ X) : z ∉ P := by
    obtain ⟨u,hu,he⟩ := (mem_filter.mp hz).2
    have hpu := (marked_path_reverse haF haH haM haV hp).trans hu
    obtain ⟨huF,_,_,huV⟩ := marked_path_valid haF haH haM haV hu
    obtain ⟨C,hC,hzC⟩ := vacancy_path_departure hG hpP huV (marked_path_exchange hpu) (!i.1)
      (he.symm ▸ hzX)
    have huC := (l37_path hG hpP hpV (marked_path_exchange hpu) (!i.1) C).2.2.2.2.mpr ⟨hC,hzC⟩
    intro hzP
    have hn := ((mem_filter.mp hzP).2.2.1 u.1 huF)
    have eq := (show u.1.SoleRequiredAt u.2 i from he.symm ▸ hn).unique_incidence
      hG (F.primary _ huF) huV (!i.1) huC
    have h := congrArg Prod.fst eq
    obtain ⟨b,D⟩ := i
    cases b <;> contradiction
  have hNX : NX ⊆ S := by
    intro z hz
    have ⟨hzX, hzND⟩ := mem_inter.mp (show z ∈ X ∩ (N ∩ D) from hz)
    have ⟨hzN,hzD⟩ := mem_inter.mp hzND
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hzX,hzD⟩,fun h => (mem_union.mp h).elim
      (opp_not_choice hzN hzX) (fun h => marked_not_mobile hzN (!i.1) (mem_filter.mp h).1)⟩
  have hNXB : NX.card + B.card ≤ S.card := by
    by_cases hB : B.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hB, card_empty, add_zero]
      exact card_le_card hNX
    obtain ⟨q,hq⟩ := hB
    obtain ⟨hqQ,hqH⟩ := mem_inter.mp hq
    obtain ⟨A,L,hD,hcore,hqL,_⟩ := ha.tipFor i.1 q hqH
    have he : D = A ∪ L := (hBlabel q hq).symm.trans hD
    obtain ⟨z,hzL,hzne⟩ := not_subset.mp (show ¬ L ⊆ {q} from fun h => by
      have hh := card_le_card h
      rw [card_singleton] at hh
      have := hcore.t2
      omega)
    have hzD : z ∈ D := he.symm ▸ mem_union_right _ hzL
    have hzq : z ≠ q := fun e => hzne (mem_singleton.mpr e)
    have hzY : z ∉ Y := fun h => hcore.hT z hzL q hqL
      (hQ.2.1.1 _ (mem_inter.mpr ⟨h,hzD⟩) _ hqQ hzq)
    have hzV : z ∉ p.1.vacancies := by
      intro hzV
      have h := card_le_one.mp (F.one_vacancy _ hpF) z hzV p.2 hpV
      exact hcore.hT z hzL q hqL (h.symm ▸ hAdj q hqQ)
    have hzX : z ∈ X := by
      have h : z ∈ p.1.left ∪ p.1.right ∪ p.1.vacancies := p.1.cover.symm ▸ mem_univ _
      have h' := (mem_union.mp h).resolve_right hzV
      obtain ⟨b,D⟩ := i
      cases b
      · exact (mem_union.mp h').resolve_left hzY
      · exact (mem_union.mp h').resolve_right hzY
    have hzNU : ¬ UniversalIn (G := G) D z :=
      fun h => hcore.hT z hzL q hqL (h.2 q (mem_inter.mp hqQ).2 hzq.symm)
    have hzS : z ∈ S := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hzX,hzD⟩,fun h =>
      (mem_union.mp h).elim (fun h => hzNU (mem_filter.mp h).2.1) (fun h => by
        obtain ⟨hm,slot,he⟩ := mem_filter.mp h
        have hm' : z ∈ M.marks false ∪ M.marks true := by
          obtain ⟨b,D⟩ := i
          cases b
          · exact mem_union_right _ hm
          · exact mem_union_left _ hm
        have hh := J.validFor z hm'
        rw [he] at hh
        exact hzNU hh.2.1)⟩
    have hzN : z ∉ N := by
      intro hz
      obtain ⟨u,hu,eq⟩ := (mem_filter.mp hz).2
      obtain ⟨huF,huH,_,huV⟩ := marked_path_valid haF haH haM haV hu
      have hPack := F.l44_active_pack hG huF active
      have hqMem : q ∈ u.1.side i.1 ∩ D := mem_inter.mpr ⟨huH _ hqH,(mem_inter.mp hqQ).2⟩
      have huD : u.2 ∈ D := eq.symm ▸ hzD
      obtain ⟨b,E⟩ := i
      cases b
      · exact hcore.hT z hzL q hqL (eq ▸ (l35 hG (F.primary _ huF) huV hPack huD).1 q hqMem)
      · exact hcore.hT z hzL q hqL (eq ▸
          (l35 hG (primary_swap (F.primary _ huF)) (s := u.1.swap) huV hPack huD).1 q hqMem)
    have hc := card_le_card (insert_subset hzS hNX)
    rw [card_insert_of_notMem (fun h => hzN (mem_inter.mp (mem_inter.mp h).2).1)] at hc
    exact (Nat.add_le_add_left hB1 _).trans hc
  have hNY : Q \ (W ∪ B) ⊆ NY := by
    intro z hz
    obtain ⟨hzQ,hzNo⟩ := mem_sdiff.mp hz
    have hzY := (mem_inter.mp hzQ).1
    have hzH : z ∉ H i.1 := fun h => hzNo (mem_union_right _ (mem_inter.mpr ⟨hzQ,h⟩))
    have hzM : z ∉ M.marks i.1 := by
      intro hm
      have hm' : z ∈ M.marks false ∪ M.marks true := by
        obtain ⟨b,D⟩ := i
        cases b
        · exact mem_union_left _ hm
        · exact mem_union_right _ hm
      have hi' := (J.alternative hG hpF i.1 hpV hzY (alt z hzQ) hm' hK
        (orient_left p.1 i.1 ▸ hKD)).1
      rw [hClass] at hi'
      exact hzNo (mem_union_left _ (mem_filter.mpr ⟨hm,hi'⟩))
    obtain ⟨q,he⟩ := ExchangeLeft.exists_of_alternative hvO
      ((orient_left p.1 i.1).symm ▸ hzY) (alt z hzQ)
    let q' := q.orient i.1
    have hVac : VacancyStep p (q',z) := by
      have hblock : ¬ (p.1.orient i.1).OpenLeft p.2 := fun o => o _ hKD hK
      obtain ⟨b,D⟩ := i
      cases b
      · exact VacancyStep.left (a := p) (b := (q',z)) he hblock
      · exact VacancyStep.right (a := p) (b := (q',z))
          (by simpa only [q',Prod.fst,orient,Bool.true_eq,if_true,swap_swap_eq] using he) hblock
    have hHold (U : Bool → Finset V) (hU : Holds U p.1) (hzU : z ∉ U i.1) : Holds U q' := by
      have hY : q'.side i.1 = (insert p.2 Y).erase z := by obtain ⟨b,D⟩ := i; cases b <;> exact he.left_eq
      have hX : q'.side (!i.1) = X := by obtain ⟨b,D⟩ := i; cases b <;> exact he.right_eq
      intro b w hw
      by_cases e : b = i.1
      · subst b
        rw [hY]
        exact mem_erase.mpr ⟨fun eq => hzU (eq ▸ hw),mem_insert_of_mem (hU _ hw)⟩
      · have e' : b = !i.1 := by obtain ⟨c,D⟩ := i; cases b <;> cases c <;> simp at e ⊢
        subst b
        rw [hX]
        exact hU _ hw
    have hN : z ∈ N := mem_filter.mpr ⟨mem_univ _,(q',z),
      hp.tail ⟨⟨hVac,F.closed hpF (FirstStep.exchange hVac),hHold H hpH hzH⟩,hHold _ hpM hzM⟩,rfl⟩
    exact mem_inter.mpr ⟨hzY,mem_inter.mpr ⟨hN,(mem_inter.mp hzQ).2⟩⟩
  have hOcc : mobileOccupiedCount N (occupiedLabels a) i = NY.card := by
    have hD : Present (G := G) (a.1.side i.1) D := (mem_filter.mp (mem_filter.mp hi).1).2
    have hEq := l38_restricted_occupants hG (fun _ _ h => h.1.1) haP haV hp hD
    rw [← hEq]
    unfold mobileOccupiedCount
    apply congrArg Finset.card
    ext z
    simp only [mobileOccupiedCount,occupiedLabels,mobileLabels,mem_filter,mem_inter]
    have hiA := (mem_filter.mp hi).1
    change z ∈ N ∧ (i ∈ labels a ∧ z ∈ D) ∧ z ∈ a.1.side i.1 ↔ z ∈ a.1.side i.1 ∧ z ∈ N ∧ z ∈ D
    tauto
  have hInc : mobileIncidenceCount N (mobileLabels a) i ≤ NY.card + NX.card + 1 := by
    unfold mobileIncidenceCount
    refine (card_le_card ?_).trans ((card_insert_le p.2 (NY ∪ NX)).trans
      (Nat.add_le_add_right (card_union_le NY NX) 1))
    intro z hz
    simp only [mem_filter] at hz
    have hzN := hz.1
    have hzD := (mem_filter.mp hz.2).2
    by_cases he : z = p.2
    · exact mem_insert.mpr (Or.inl he)
    · have hv : z ∉ p.1.vacancies := fun hzV => he (card_le_one.mp (F.one_vacancy _ hpF) _ hzV _ hpV)
      have hc : z ∈ p.1.left ∪ p.1.right ∪ p.1.vacancies := p.1.cover.symm ▸ mem_univ _
      have hc' := (mem_union.mp hc).resolve_right hv
      have hd : z ∈ Y ∨ z ∈ X := by obtain ⟨b,D⟩ := i; cases b; exact mem_union.mp hc'; exact (mem_union.mp hc').symm
      exact mem_insert_of_mem (hd.elim (fun h => mem_union_left _ (mem_inter.mpr ⟨h,mem_inter.mpr ⟨hzN,hzD⟩⟩))
        (fun h => mem_union_right _ (mem_inter.mpr ⟨h,mem_inter.mpr ⟨hzN,hzD⟩⟩)))
  have hSole : mobileSoleCount N (mobileLabels a) i ≤ (Y ∩ P).card + 1 := by
    unfold mobileSoleCount
    refine (card_le_card ?_).trans (card_insert_le p.2 (Y ∩ P))
    intro z hz
    simp only [mem_filter] at hz
    obtain ⟨hzN,hzI,hzOne⟩ := hz
    obtain ⟨u,hu,rfl⟩ := (mem_filter.mp hzN).2
    obtain ⟨huF,huH,huM,huV⟩ := marked_path_valid haF haH haM haV hu
    have hsole := sole_mobile_label hG haP haV (marked_path_exchange hu) hzI hzOne
    obtain ⟨t,ht,htH,htM,htV,htS,htY,htX,hzP⟩ := F.fill_sole_mobile hG ha hTips huF huH huM huV hsole
    by_cases he : u.2 = p.2
    · exact mem_insert.mpr (Or.inl he)
    · have hv : u.2 ∉ p.1.vacancies := fun hzV => he (card_le_one.mp (F.one_vacancy _ hpF) _ hzV _ hpV)
      have hc : u.2 ∈ p.1.left ∪ p.1.right ∪ p.1.vacancies := p.1.cover.symm ▸ mem_univ _
      have hc' := (mem_union.mp hc).resolve_right hv
      have hd : u.2 ∈ Y ∨ u.2 ∈ X := by obtain ⟨b,D⟩ := i; cases b; exact mem_union.mp hc'; exact (mem_union.mp hc').symm
      exact mem_insert_of_mem (mem_inter.mpr ⟨hd.resolve_right (fun hx => opp_not_choice hzN hx hzP),hzP⟩)
  have hLower := card_le_card hNY
  have hWB : W ∪ B ⊆ Q := union_subset hW inter_subset_left
  rw [card_sdiff_of_subset hWB,card_union_of_disjoint hBW.symm,hQ4] at hLower
  have hWB4 : W.card + B.card ≤ 4 := by
    have hh := card_le_card hWB
    rwa [card_union_of_disjoint hBW.symm,hQ4] at hh
  have hS : (t.side (!i.1) ∩ D) \ (P ∪ W') = S := by
    rw [hAdd]
    ext z
    simp only [S,mem_sdiff,mem_inter,mem_union,mem_insert]
    have h : z = p.2 → z ∈ P := fun h => h.symm ▸ hpPChoice
    tauto
  rw [J.balanceTerm_eq_residual H hG ht htV htM i active]
  change max ((((t.side i.1 ∩ D) \ (P ∪ W)).card : ℤ) - (((t.side (!i.1) ∩ D) \ (P ∪ W')).card : ℤ) - 1) 0 = 0
  rw [hS,hSame]
  have hRem : (Q \ (P ∪ W)).card + (Y ∩ P).card + W.card = 4 := by
    have hPD : P ⊆ D := fun _ h => (mem_filter.mp h).2.1.1
    have he : Q ∩ (P ∪ W) = (Y ∩ P) ∪ W := by
      rw [inter_union_distrib_left, inter_eq_right.mpr hW]
      change (Y ∩ D) ∩ P ∪ W = _
      rw [inter_assoc, inter_eq_right.mpr hPD]
    have hd : Disjoint (Y ∩ P) W := by
      apply disjoint_left.mpr
      intro z hz hw
      have hz' := (mem_filter.mp (mem_inter.mp hz).2).2.2.2.2
      have hm := (mem_filter.mp hw).1
      obtain ⟨b,D⟩ := i
      cases b
      · exact hz' (mem_union_left _ hm)
      · exact hz' (mem_union_right _ hm)
    have h := card_inter_add_card_sdiff Q (P ∪ W)
    rw [he,card_union_of_disjoint hd,hQ4] at h
    omega
  apply max_eq_right
  change ((Q \ (P ∪ W)).card : ℤ) - S.card - 1 ≤ 0
  change 2 * mobileOccupiedCount N (occupiedLabels a) i <
    mobileIncidenceCount N (mobileLabels a) i + mobileSoleCount N (mobileLabels a) i at hGain
  rw [hOcc] at hGain
  omega


private lemma FirstFamily.marked_exchange_choice_count (F : FirstFamily G) (hG : Host G)
    {H : Bool → Finset V} {M : MarkMatching G} {a b : Position G}
    (ha : a.1 ∈ F.carrier) (h : MarkedStep F H M a b) (i : RequiredLabel V) :
    (a.1.side (!i.1) ∩ F.balanceChoices H M i).card =
      (b.1.side (!i.1) ∩ F.balanceChoices H M i).card := by
  let P := F.balanceChoices H M i
  have hb := h.1.2.1
  have same (c : Bool) (hc : c = !i.1)
      {s t : State G} {v w : V} (he : s.ExchangeLeft t v w) (hn : ¬ s.OpenLeft v)
      (hs : s.Primary) (ht : t.Primary)
      (hside : s.left = a.1.side c) (htside : t.left = b.1.side c)
      (hev : v = a.2) (hew : w = b.2) (hav : v ∈ a.1.vacancies) (hbv : w ∈ b.1.vacancies) :
      (s.left ∩ P).card = (t.left ∩ P).card := by
    unfold OpenLeft FiveFree at hn
    push Not at hn
    obtain ⟨K,hKD,hK⟩ := hn
    have hOld : Incidence (G := G) (a.1.side c) v (fiveClass G K) := ⟨K,hside ▸ hKD,hK,rfl⟩
    have hNew : Incidence (G := G) (b.1.side c) w (fiveClass G K) :=
      ⟨K,htside ▸ he.completion_eq.symm ▸ hKD,hK,rfl⟩
    have h₁ : v ∉ P := by
      intro hv
      have hsole := (mem_filter.mp hv).2.2.1 _ ha
      have eq := hsole.unique_incidence hG (F.primary _ ha) hav c hOld
      have h := congrArg Prod.fst eq
      obtain ⟨d,D⟩ := i
      cases d <;> simp_all
    have h₂ : w ∉ P := by
      intro hw
      have hsole := (mem_filter.mp hw).2.2.1 _ hb
      have eq := hsole.unique_incidence hG (F.primary _ hb) hbv c hNew
      have h := congrArg Prod.fst eq
      obtain ⟨d,D⟩ := i
      cases d <;> simp_all
    rw [he.left_eq,erase_inter,insert_inter_of_notMem h₁,
      erase_eq_of_notMem (fun hh => h₂ (mem_inter.mp hh).2)]
  obtain ⟨c,D⟩ := i
  cases h.1.1 with
  | left he hno =>
    cases c
    · have eq : b.1.right = a.1.right := he.right_eq
      change (a.1.right ∩ P).card = (b.1.right ∩ P).card
      rw [eq]
    · exact same false rfl he hno (F.primary _ ha) (F.primary _ hb) rfl rfl rfl rfl he.vacant he.new_vacant
  | right he hno =>
    cases c
    · exact same true rfl he hno (primary_swap (F.primary _ ha)) (primary_swap (F.primary _ hb))
        rfl rfl rfl rfl he.vacant he.new_vacant
    · have eq : b.1.left = a.1.left := he.right_eq
      change (a.1.left ∩ P).card = (b.1.left ∩ P).card
      rw [eq]

private lemma FirstFamily.marked_path_choice_count (F : FirstFamily G) (hG : Host G)
    {H : Bool → Finset V} {M : MarkMatching G} {a b : Position G}
    (ha : a.1 ∈ F.carrier) (h : Relation.ReflTransGen (MarkedStep F H M) a b)
    (i : RequiredLabel V) :
    (a.1.side (!i.1) ∩ F.balanceChoices H M i).card =
      (b.1.side (!i.1) ∩ F.balanceChoices H M i).card := by
  have hb : b.1 ∈ F.carrier := by
    cases h
    · exact ha
    · rename_i h
      exact h.1.2.1
  induction h with
  | refl => rfl
  | @tail p q hp hq ih =>
    have hpF : p.1 ∈ F.carrier := by
      cases hp
      · exact ha
      · rename_i h
        exact h.1.2.1
    exact (ih hpF).trans (F.marked_exchange_choice_count hG hpF hq i)

private lemma FirstFamily.balance_term_shift {F : FirstFamily G} {M : MarkMatching G}
    (J : MarkIndexing F M) (H : Bool → Finset V) {s t : State G}
    (i j : RequiredLabel V)
    (hCounts : ∀ k : RequiredLabel V,
      ((t.side (!k.1) ∩ F.balanceChoices H M k).card : ℤ) =
        (s.side (!k.1) ∩ F.balanceChoices H M k).card - (if k = i then 1 else 0) +
        (if k = j then 1 else 0))
    (hi : F.Active i.1 i.2) (hj : F.Active j.1 j.2)
    (hPos : 0 < J.balanceTerm H s i) (hZero : J.balanceTerm H t j = 0) :
    J.balanceScore H t < J.balanceScore H s := by
  have hne : i ≠ j := by
    intro e
    subst j
    have h : ((t.side (!i.1) ∩ F.balanceChoices H M i).card : ℤ) =
        (s.side (!i.1) ∩ F.balanceChoices H M i).card := by
      simpa using hCounts i
    unfold MarkIndexing.balanceTerm at hZero hPos
    rw [h] at hZero
    rw [hZero] at hPos
    exact (lt_irrefl _ hPos)
  have hiStrict : J.balanceTerm H t i < J.balanceTerm H s i := by
    have h := hCounts i
    simp [hne] at h
    unfold MarkIndexing.balanceTerm at hPos ⊢
    omega
  unfold MarkIndexing.balanceScore
  apply sum_lt_sum
  · intro k _
    by_cases hk : k = i
    · subst k
      exact hiStrict.le
    by_cases hk' : k = j
    · subst k
      rw [hZero]
      exact le_max_right _ _
    unfold MarkIndexing.balanceTerm
    have h := hCounts k
    simp [hk,hk'] at h
    rw [h]
  · exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,hiStrict⟩




private lemma FirstFamily.choice_count_add (F : FirstFamily G) {H : Bool → Finset V}
    {M : MarkMatching G} {p t : State G} {v : V} {j : RequiredLabel V}
    (hSame : t.side j.1 = p.side j.1) (hAdd : t.side (!j.1) = insert v (p.side (!j.1)))
    (hv : v ∉ p.side (!j.1)) (hj : v ∈ F.balanceChoices H M j) (k : RequiredLabel V) :
    ((t.side (!k.1) ∩ F.balanceChoices H M k).card : ℤ) =
      (p.side (!k.1) ∩ F.balanceChoices H M k).card + (if k = j then 1 else 0) := by
  by_cases he : k = j
  · subst k
    rw [if_pos rfl,hAdd,insert_inter_of_mem hj,card_insert_of_notMem (fun h => hv (mem_inter.mp h).1)]
    exact Int.natCast_add _ _
  · rw [if_neg he,add_zero]
    have hNot : v ∉ F.balanceChoices H M k :=
      fun h => disjoint_left.mp (F.balanceChoices_disjoint H M he) h hj
    by_cases hb : (!k.1) = j.1
    · rw [hb,hSame]
    · have eq : (!k.1) = !j.1 := by
        obtain ⟨b,D⟩ := k
        obtain ⟨c,E⟩ := j
        cases b <;> cases c <;> simp at hb ⊢
      rw [eq,hAdd,insert_inter_of_notMem hNot]

set_option maxHeartbeats 500000 in
/-- Inequality (9) at a full state minimizing (8). -/
lemma MarkIndexing.l56_balanced_inequality {F : FirstFamily G} {M : MarkMatching G}
    (J : MarkIndexing F M) (hG : Host G) {H : Bool → Finset V}
    (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {root base s : State G} (hAd : J.Admissible H root) (hs : J.BalancedState H root base s)
    (b : Bool) {x : V} (hx : x ∈ (s.orient b).left)
    (hfree : (s.orient b).FreeLeft x) (hr : (s.orient b).ReleasableLeft x) :
    let i : RequiredLabel V := (!b,fiveClass G (insert x (nb G (s.orient b).right x)))
    ((s.side i.1 ∩ F.balanceChoices H M i).card : ℤ) ≥
      (s.side (!i.1) ∩ F.balanceChoices H M i).card + 7 - i.2.card +
        (J.labelMarks i (!i.1)).card - (J.labelMarks i i.1).card := by
  obtain ⟨⟨hsF,hsR,hsH,hsM,hsReach,hsFull⟩,hsMin⟩ := hs
  let i : RequiredLabel V := (!b,fiveClass G (insert x (nb G (s.orient b).right x)))
  let r := ((s.orient b).vacateLeft hx).orient b
  let a : Position G := (r,x)
  let R := MarkedStep F H M
  let N := mobiles R a
  change ((s.side i.1 ∩ F.balanceChoices H M i).card : ℤ) ≥
    (s.side (!i.1) ∩ F.balanceChoices H M i).card + 7 - i.2.card +
      (J.labelMarks i (!i.1)).card - (J.labelMarks i i.1).card
  by_contra hn
  have hActive : F.Active i.1 i.2 := (F.active_free_support_orient hG hsF hsFull b hx hfree hr).1
  have hiPos : 0 < J.balanceTerm H s i := by
    have hh := side_partition hsFull i.1 (F.balanceChoices H M i)
    unfold MarkIndexing.balanceTerm
    omega
  have hxP : x ∈ F.balanceChoices H M i :=
    F.potential_mem_balanceChoices hG ha hTips hsF hsH hsM hsFull b hx hfree hr
  have hRel : FirstStep s r := by
    cases b
    · exact FirstStep.releaseLeft hx hsFull hfree hr
    · exact FirstStep.releaseRight hx hsFull hfree hr
  have hrF := F.closed hsF hRel
  have hrV : x ∈ r.vacancies := by cases b <;> exact mem_insert_self _ _
  have hY : s.side i.1 = r.side i.1 := by cases b <;> rfl
  have hX : r.side (!i.1) = (s.side (!i.1)).erase x := by cases b <;> rfl
  have hxX : x ∈ s.side (!i.1) := by cases b <;> exact hx
  have hrHold (U : Bool → Finset V) (hu : Holds U s) (hxU : x ∉ U (!i.1)) : Holds U r := by
    intro c z hz
    by_cases hc : c = i.1
    · subst c
      exact hY ▸ hu _ hz
    · have e : c = !i.1 := by cases c <;> cases b <;> simp [i] at hc ⊢
      subst c
      rw [hX]
      exact mem_erase.mpr ⟨fun eq => hxU (eq ▸ hz), hu _ hz⟩
  obtain ⟨_,_,hxH,hxM⟩ := (mem_filter.mp hxP).2
  have hrH := hrHold H hsH (fun h => hxH (by cases b; exact mem_union_left _ h; exact mem_union_right _ h))
  have hrM := hrHold M.marks hsM (fun h => hxM (by cases b; exact mem_union_left _ h; exact mem_union_right _ h))
  have hStep : ∀ ⦃u v⦄, R u v → VacancyStep u v := fun _ _ h => h.1.1
  have sumEq := l38_component_formula (R := R) (a := a) hG (F.primary r hrF) hrV hStep
  have surplus : ∃ j ∈ labels a, 2 * mobileOccupiedCount N (occupiedLabels a) j <
      mobileIncidenceCount N (mobileLabels a) j + mobileSoleCount N (mobileLabels a) j := by
    by_contra h
    push Not at h
    have hh : ∑ j ∈ labels a, ((mobileIncidenceCount N (mobileLabels a) j : ℤ) +
        mobileSoleCount N (mobileLabels a) j - 2 * mobileOccupiedCount N (occupiedLabels a) j) ≤ 0 :=
      sum_nonpos fun j hj => by have := h j hj; omega
    change ∑ j ∈ labels a, ((mobileIncidenceCount N (mobileLabels a) j : ℤ) +
      mobileSoleCount N (mobileLabels a) j - 2 * mobileOccupiedCount N (occupiedLabels a) j) = 2 at sumEq
    omega
  obtain ⟨j,hj,hGain⟩ := surplus
  have hSole : 0 < mobileSoleCount N (mobileLabels a) j := by
    by_contra h
    have hz : mobileSoleCount N (mobileLabels a) j = 0 := by omega
    have hh := J.l52_bound hG hAd.1 ha hTips hrF hrH hrM hrV hj hz
    change mobileIncidenceCount N (mobileLabels a) j ≤ 2 * mobileOccupiedCount N (occupiedLabels a) j at hh
    omega
  obtain ⟨v,hvN,hvI,hvOne⟩ : ∃ v ∈ N, j ∈ mobileLabels a v ∧ (mobileLabels a v).card = 1 := by
    unfold mobileSoleCount at hSole
    obtain ⟨v,hv⟩ := card_pos.mp hSole
    simp only [mem_filter] at hv
    exact ⟨v,hv⟩
  obtain ⟨p,hp,rfl⟩ := (mem_filter.mp hvN).2
  obtain ⟨hjA,t,ht,htH,htM,htV,hfill,hSame,hAdd,hpP,hZero⟩ :=
    J.balanceTerm_at_surplus hG ha hTips hAd.2.1 hrF hrH hrM hrV hp hvI hvOne hGain
  have hpV := (marked_path_valid hrF hrH hrM hrV hp).2.2.2
  have hpNo : p.2 ∉ p.1.side (!j.1) := by
    obtain ⟨c,D⟩ := j
    cases c
    · exact fun h => disjoint_left.mp p.1.sepRight h hpV
    · exact fun h => disjoint_left.mp p.1.sepLeft h hpV
  have rNo : x ∉ r.side (!i.1) := by rw [hX]; exact notMem_erase _ _
  have hCounts (k : RequiredLabel V) :
      ((t.side (!k.1) ∩ F.balanceChoices H M k).card : ℤ) =
        (s.side (!k.1) ∩ F.balanceChoices H M k).card - (if k = i then 1 else 0) +
        (if k = j then 1 else 0) := by
    have hadd := F.choice_count_add hSame hAdd hpNo hpP k
    have heAdd : s.side (!i.1) = insert x (r.side (!i.1)) := by rw [hX,insert_erase hxX]
    have hrAdd := F.choice_count_add hY heAdd rNo hxP k
    have he := F.marked_path_choice_count hG hrF hp k
    change (r.side (!k.1) ∩ F.balanceChoices H M k).card =
      (p.1.side (!k.1) ∩ F.balanceChoices H M k).card at he
    omega
  have toMarked {u : Position G} (path : Relation.ReflTransGen R a u) : MarkedReach H M r u.1 := by
    induction path with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail ⟨FirstStep.exchange h.1.1,h.1.2.2,h.2⟩
  have hMarked := toMarked hp
  have path : MarkedReach H M s t :=
    ((Relation.ReflTransGen.single ⟨hRel,hrH,hrM⟩).trans hMarked).tail ⟨hfill,htH,htM⟩
  have hstrict := FirstFamily.balance_term_shift J H i j hCounts hActive hjA hiPos hZero
  exact (not_lt_of_ge (hsMin t ⟨ht,hsR.trans (MarkedReach.toHeld path),htH,htM,hsReach.trans path,htV⟩)) hstrict


private lemma MarkIndexing.balanced_of_score_eq {F : FirstFamily G} {M : MarkMatching G}
    (J : MarkIndexing F M) {H : Bool → Finset V} {root base s t : State G}
    (hs : J.BalancedState H root base s) (ht : FullMarkedState F H M root base t)
    (he : J.balanceScore H t = J.balanceScore H s) : J.BalancedState H root base t :=
  ⟨ht,fun u hu => he ▸ hs.2 u hu⟩

/-- The large-class choices in Lemma 5.7(2). -/
lemma MarkIndexing.l57_large_choice {F : FirstFamily G} {M : MarkMatching G}
    (J : MarkIndexing F M) (hG : Host G) {H : Bool → Finset V}
    (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {root base s : State G} (hs : J.BalancedState H root base s)
    (b : Bool) {x y : V} (hx : x ∈ (s.orient b).left)
    (hfree : (s.orient b).FreeLeft x) (hr : (s.orient b).ReleasableLeft x)
    (hy : y ∈ nb G (s.orient b).right x) (hyH : y ∉ H (!b)) (hyM : y ∉ M.marks (!b))
    (h7 : 7 ≤ (fiveClass G (insert x (nb G (s.orient b).right x))).card) :
    UniversalIn (G := G) (fiveClass G (insert x (nb G (s.orient b).right x))) y ∧
      ∃ t, J.BalancedState H root base t ∧ (s.orient b).DirectReplacement (t.orient b) x y := by
  obtain ⟨hsF,hsR,hsH,hsM,hsPath,hsf⟩ := hs.1
  obtain ⟨t,ht,htH,htM,hd⟩ := F.l53_large_replacement hG ha hTips hsF hsH hsM hsf b hx hfree hr hy hyH hyM h7
  have hxP := F.potential_mem_balanceChoices hG ha hTips hsF hsH hsM hsf b hx hfree hr
  obtain ⟨_,_,hxH,hxM⟩ := (mem_filter.mp hxP).2
  have hp : (s.orient b).Primary := by
    cases b
    · exact F.primary s hsF
    · exact primary_swap (F.primary s hsF)
  have path := DirectReplacement.marked_path hG b hp hd hfree hsH hsM
    (fun h => hxH (by cases b; exact mem_union_left _ h; exact mem_union_right _ h)) hyH
    (fun h => hxM (by cases b; exact mem_union_left _ h; exact mem_union_right _ h)) hyM
  have htV : t.vacancies = ∅ := by cases b <;> exact hd.full_target
  exact ⟨(F.l48_potential_universal hG ha hTips hsF hsH hsf b hx hfree hr).2 y hy hyH,
    t,J.balanced_of_score_eq hs ⟨ht,hsR.trans (MarkedReach.toHeld path),htH,htM,hsPath.trans path,htV⟩
      (J.l56_direct_preserves_balance hG ha hTips hsF ht hsH htH hsM htM b hfree hd),hd⟩




private lemma FirstFamily.choice_of_open_exchange (F : FirstFamily G) (hG : Host G)
    {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {M : MarkMatching G} {s : State G} (hs : s ∈ F.carrier) (hsH : Holds H s) (hsM : Holds M.marks s)
    (hf : s.vacancies = ∅) (b : Bool) {x y : V}
    (hx : x ∈ (s.orient b).left) (hfree : (s.orient b).FreeLeft x)
    (hr : (s.orient b).ReleasableLeft x) (hy : y ∈ nb G (s.orient b).right x)
    (hyH : y ∉ H (!b)) (hyM : y ∉ M.marks (!b))
    (ho : FiveFree G (insert y ((s.orient b).left.erase x))) :
    y ∈ F.balanceChoices H M (!b,fiveClass G (insert x (nb G (s.orient b).right x))) := by
  let a := s.orient b
  let Q := nb G a.right x
  let r := a.vacateLeft hx
  have haP : a.Primary := by cases b; exact F.primary s hs; exact primary_swap (F.primary s hs)
  have hQ := (releasable_support hG haP hx hr).2.2.2.1
  have hK : Five G (insert x Q) :=
    ⟨hQ.1.insert (fun z hz _ => (mem_nb.mp hz).2),
      by rw [card_insert_of_notMem (fun h => (mem_nb.mp h).2.ne rfl),hQ.2]⟩
  have hKD : insert x Q ⊆ insert x r.swap.left := insert_subset_insert _ (nb_sub _ _)
  have hRV : x ∈ r.swap.vacancies := mem_insert_self _ _
  have hRP := primary_swap (primary_vacate haP hx hr)
  have hAlt := (l34_four hG hRP hRV hK hKD hQ.2).1 y (mem_insert_of_mem hy) (mem_nb.mp hy).2.ne.symm
  obtain ⟨p,he⟩ := ExchangeLeft.exists_of_alternative hRV (nb_sub _ _ hy) hAlt
  have hpOpen : p.swap.OpenLeft y := by
    change FiveFree G (insert y p.right)
    rw [he.right_eq]
    exact ho
  let t := (p.swap.fillLeft he.new_vacant hpOpen).orient b
  have htO : t.orient b = p.swap.fillLeft he.new_vacant hpOpen := by cases b; rfl; exact swap_swap_eq _
  have hd : (s.orient b).DirectReplacement (t.orient b) x y :=
    (BK.State.DirectReplacement.mk (by cases b <;> exact hf) (hx) (hr) ⟨p, he, he.new_vacant, hpOpen, htO⟩)
  have hxP := F.potential_mem_balanceChoices hG ha hTips hs hsH hsM hf b hx hfree hr
  obtain ⟨_,_,hxH,hxM⟩ := (mem_filter.mp hxP).2
  have hxH' : x ∉ H b := fun h => hxH (by cases b; exact mem_union_left _ h; exact mem_union_right _ h)
  have hxM' : x ∉ M.marks b := fun h => hxM (by cases b; exact mem_union_left _ h; exact mem_union_right _ h)
  have path := DirectReplacement.marked_path hG b haP hd hfree hsH hsM hxH' hyH hxM' hyM
  have closed {u : State G} (h : MarkedReach H M s u) : u ∈ F.carrier := by
    induction h with
    | refl => exact hs
    | tail _ h ih => exact F.closed ih h.1
  have ht := closed path
  have htH := hd.preserves_oriented_holds b hsH hxH' hyH
  have htM := hd.preserves_oriented_holds b hsM hxM' hyM
  have htV : t.vacancies = ∅ := by cases b <;> exact hd.full_target
  have he : y ∈ (t.orient b).left ∧ (t.orient b).FreeLeft y ∧ (t.orient b).ReleasableLeft y ∧
      insert y (nb G (t.orient b).right y) = insert x (nb G (s.orient b).right x) := by
    cases b
    · exact F.direct_entrant hG hs hfree hd
    · exact F.swap.direct_entrant hG (F.mem_swap_carrier hs) hfree hd
  have hP := F.potential_mem_balanceChoices hG ha hTips ht htH htM htV b he.1 he.2.1 he.2.2.1
  rwa [he.2.2.2] at hP

private lemma MarkIndexing.split_counts {F : FirstFamily G} {M : MarkMatching G}
    (J : MarkIndexing F M) (hbal : M.Balanced J.index)
    (i : RequiredLabel V) {p : SpecialSplit (G := G) i.2} (hp : J.split i.2 = some p)
    (c : Bool) (hdiff : (J.labelMarks i c).card = (J.labelMarks i (!c)).card + 2)
    (b : Bool) :
    ((M.marks c).filter (fun v => J.index v = MarkIndex.required i (some b))).card =
      ((M.marks (!c)).filter (fun v => J.index v = MarkIndex.required i (some b))).card + 1 := by
  let S (c : Bool) (b : Bool) := (M.marks c).filter (fun v => J.index v = MarkIndex.required i (some b))
  have eq (c : Bool) : J.labelMarks i c = S c false ∪ S c true := by
    ext v
    simp only [MarkIndexing.labelMarks,S,mem_filter,mem_union,← and_or_left]
    apply and_congr_right
    intro hm
    constructor
    · rintro ⟨slot,h⟩
      have hm' : v ∈ M.marks false ∪ M.marks true := by
        cases c
        · exact mem_union_left _ hm
        · exact mem_union_right _ hm
      have hh := J.validFor v hm'
      rw [h] at hh
      cases slot with
      | none =>
        have hSlot : ValidSlot v (J.split i.2) none := hh.2.2
        rw [hp] at hSlot
        exact False.elim hSlot
      | some b => cases b; exact Or.inl h; exact Or.inr h
    · exact fun h => h.elim (fun h => ⟨_,h⟩) (fun h => ⟨_,h⟩)
  have disj (c : Bool) : Disjoint (S c false) (S c true) := disjoint_left.mpr fun z hz hw =>
    by have e := (mem_filter.mp hz).2.symm.trans (mem_filter.mp hw).2; cases e
  have bal (b : Bool) : (S c b).card ≤ (S (!c) b).card + 1 := by
    cases c
    · exact (hbal (MarkIndex.required i (some b))).1
    · exact (hbal (MarkIndex.required i (some b))).2
  have h₁ := bal false
  have h₂ := bal true
  rw [eq,eq,card_union_of_disjoint (disj _),card_union_of_disjoint (disj _)] at hdiff
  change (S c b).card = (S (!c) b).card + 1
  cases b <;> omega


set_option maxHeartbeats 550000 in
private lemma MarkIndexing.l57_split_exception {F : FirstFamily G} {M : MarkMatching G}
    (J : MarkIndexing F M) (hG : Host G) {H : Bool → Finset V}
    (ha : F.Anchors H) (hTips : F.MaximalTips H) {root base s : State G}
    (hAd : J.Admissible H root) (hs : FullMarkedState F H M root base s)
    (b : Bool) {x : V} (hx : x ∈ (s.orient b).left)
    (hfree : (s.orient b).FreeLeft x) (hr : (s.orient b).ReleasableLeft x)
    (p : SpecialSplit (G := G) (fiveClass G (insert x (nb G (s.orient b).right x))))
    (hp : J.split (fiveClass G (insert x (nb G (s.orient b).right x))) = some p)
    (hDiff : let i : RequiredLabel V := (!b,fiveClass G (insert x (nb G (s.orient b).right x)))
      (J.labelMarks i i.1).card = (J.labelMarks i (!i.1)).card + 2)
    (hEmpty : let i : RequiredLabel V := (!b,fiveClass G (insert x (nb G (s.orient b).right x)))
      s.side i.1 ∩ F.balanceChoices H M i = ∅)
    (hOne : let i : RequiredLabel V := (!b,fiveClass G (insert x (nb G (s.orient b).right x)))
      (s.side (!i.1) ∩ F.balanceChoices H M i).card = 1) :
    let D := fiveClass G (insert x (nb G (s.orient b).right x))
    Clq G D ∧ ∃ z, s.side b ∩ D = {x,z} ∧ z ≠ x ∧ z ∈ M.marks b ∧
      ∀ w ∈ s.side b, ¬ (G.Adj x w ∧ G.Adj z w) := by
  let a := s.orient b
  let Q := nb G a.right x
  let D := fiveClass G (insert x Q)
  let Y := s.side (!b)
  let X := s.side b
  let i : RequiredLabel V := (!b,D)
  change Clq G D ∧ ∃ z, X ∩ D = {x,z} ∧ z ≠ x ∧ z ∈ M.marks b ∧ _
  obtain ⟨hsF,_,hsH,hsM,_,hsf⟩ := hs
  have hsP := F.primary _ hsF
  have haP : a.Primary := by cases b; exact hsP; exact primary_swap hsP
  have hxX : x ∈ X := by change x ∈ s.side b; rw [← orient_left]; exact hx
  have haX : a.left = X := orient_left s b
  have hQ := (releasable_support hG haP hx hr).2.2.2.1
  have hK : Five G (insert x Q) :=
    ⟨hQ.1.insert (fun z hz _ => (mem_nb.mp hz).2),
      by rw [card_insert_of_notMem (fun h => (mem_nb.mp h).2.ne rfl),hQ.2]⟩
  have hxD : x ∈ D := FiveReach.subset_class .refl hK (mem_insert_self _ _)
  obtain ⟨A,hA⟩ := (J.split_iff D).mp (by change (J.split D).isSome = true; rw [hp]; rfl)
  let L := D ∩ A
  have hL : L.card = 3 := hA.commonCard
  have hD : D.card = 6 := hA.sixCard
  obtain ⟨hAct,hSupp⟩ := F.active_free_support_orient hG hsF hsf b hx hfree hr
  change Y ∩ D = Q at hSupp
  have hY4 : (Y ∩ D).card = 4 := by rw [hSupp]; exact hQ.2
  have hX2 : (X ∩ D).card = 2 := by
    have h := side_partition hsf b D
    change (X ∩ D).card + (Y ∩ D).card = D.card at h
    omega
  have hSmall : ((X.erase x) ∩ D).card = 1 := by
    rw [erase_inter,card_erase_of_mem (mem_inter.mpr ⟨hxX,hxD⟩),hX2]
  have hAY : Y ∩ L ⊆ M.marks (!b) := by
    intro y hy
    obtain ⟨hyY,hyL⟩ := mem_inter.mp hy
    have hyD := (mem_inter.mp hyL).1
    have hyQ : y ∈ Q := hSupp ▸ mem_inter.mpr ⟨hyY,hyD⟩
    by_contra hn
    have hyH : y ∉ H (!b) := by
      intro h
      obtain ⟨U,T,he,hCore,hyT,_⟩ := ha.tipFor (!b) y h
      have hyOther : y ∈ Y ∩ ha.label (!b) y :=
        mem_inter.mpr ⟨hyY,he.symm ▸ mem_union_right _ hyT⟩
      have hEq : ha.label (!b) y = D := by
        by_contra hne
        exact disjoint_left.mp (F.l44_active_disjoint hG hsF hne (ha.active _ _ h) hAct)
          hyOther (mem_inter.mpr ⟨hyY,hyD⟩)
      obtain ⟨z,hz,hzne⟩ := not_subset.mp (show ¬ T ⊆ {y} from fun h => by
        have hc := card_le_card h
        rw [card_singleton] at hc
        have := hCore.t2
        omega)
      have he' := hEq.symm.trans he
      exact hCore.hT z hz y hyT (hA.sixClique z (he'.symm ▸ mem_union_right _ hz) y hyD
        (fun eq => hzne (mem_singleton.mpr eq)))
    have ho : FiveFree G (insert y (a.left.erase x)) := by
      intro K hKD hFive
      rw [haX] at hKD
      have hyK : y ∈ K := by
        by_contra h
        apply (s.orient b).freeLeft K ?_ hFive
        intro z hz
        change z ∈ a.left
        rw [haX]
        exact mem_of_mem_erase ((mem_insert.mp (hKD hz)).resolve_left (fun e => h (e ▸ hz)))
      have hRest : K.erase y ⊆ X.erase x := by
        intro z hz
        exact (mem_insert.mp (hKD (mem_of_mem_erase hz))).resolve_left (mem_erase.mp hz).1
      have h4 : (K.erase y).card = 4 := by rw [card_erase_of_mem hyK,hFive.2]
      rcases hA.l212_class hG hFive hyL hyK with h | h
      · have hSub : K.erase y ⊆ X.erase x ∩ D := subset_inter hRest
          (fun z hz => h ▸ FiveReach.subset_class .refl hFive (mem_of_mem_erase hz))
        have hc := card_le_card hSub
        omega
      · have hSub : K.erase y ⊆ (X.erase x ∩ D) ∪ (A \ D) := by
          intro z hz
          by_cases hzD : z ∈ D
          · exact mem_union_left _ (mem_inter.mpr ⟨hRest hz,hzD⟩)
          · exact mem_union_right _ (mem_sdiff.mpr
              ⟨h ▸ FiveReach.subset_class .refl hFive (mem_of_mem_erase hz),hzD⟩)
        have hc := (card_le_card hSub).trans (card_union_le _ _)
        have h2 : (A \ D).card = 2 := by rw [card_sdiff,hA.fiveClique.2,hA.commonCard]
        omega
    have hChoice := F.choice_of_open_exchange hG ha hTips hsF hsH hsM hsf b hx hfree hr hyQ hyH hn ho
    exact notMem_empty y (hEmpty ▸ (mem_inter.mpr ⟨hyY,hChoice⟩ : y ∈ Y ∩ F.balanceChoices H M i))
  obtain ⟨slot,hSlot⟩ : ∃ c : Bool, L = if c then p.second else p.first := by
    rcases p.covers A hA with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  let W (c : Bool) := (M.marks c).filter (fun v => J.index v = MarkIndex.required i (some slot))
  have hSlotMem {v : V} {k : Option Bool} (hv : v ∈ L) (hk : ValidSlot v (J.split D) k) :
      k = some slot := by
    rw [hp] at hk
    cases k with
    | none => exact False.elim hk
    | some k =>
      cases slot <;> cases k <;> simp only [ite_false,ite_true,Bool.false_eq_true] at hSlot hk ⊢
      · exact False.elim (disjoint_left.mp p.disjoint (show v ∈ p.first from hSlot ▸ hv) hk)
      · exact False.elim (disjoint_left.mp p.disjoint hk (show v ∈ p.second from hSlot ▸ hv))
  have hWMem {v : V} {c : Bool} (hv : v ∈ W c) : v ∈ s.side c ∩ L := by
    obtain ⟨hm,hi⟩ := mem_filter.mp hv
    have hm' : v ∈ M.marks false ∪ M.marks true := by cases c; exact mem_union_left _ hm; exact mem_union_right _ hm
    have hh := J.validFor v hm'
    rw [hi] at hh
    have hSlot' : ValidSlot v (J.split D) (some slot) := hh.2.2
    rw [hp] at hSlot'
    exact mem_inter.mpr ⟨hsM c hm,by cases slot <;> exact hSlot.symm ▸ hSlot'⟩
  have hWY : W (!b) = Y ∩ L := by
    apply Subset.antisymm (fun v h => hWMem h)
    intro v hv
    have hm := hAY hv
    have hvY := (mem_inter.mp hv).1
    let r := (a.vacateLeft hx).orient b
    have hRel : FirstStep s r := by cases b; exact FirstStep.releaseLeft hx hsf hfree hr; exact FirstStep.releaseRight hx hsf hfree hr
    have hrF := F.closed hsF hRel
    have hV : x ∈ r.vacancies := by cases b <;> exact mem_insert_self _ _
    have hY : r.side (!b) = a.right := by cases b <;> rfl
    have hQ' : v ∈ Q := hSupp ▸ mem_inter.mpr ⟨hvY,(mem_inter.mp (mem_inter.mp hv).2).1⟩
    have hvY' : v ∈ r.side (!b) := hY.symm ▸ nb_sub _ _ hQ'
    have hKD : insert x Q ⊆ insert x (r.side (!b)) := hY.symm ▸ insert_subset_insert _ (nb_sub _ _)
    have hAlt : (r.orient (!b)).AlternativeLeft x v := by
      have hOr : r.orient (!b) = (a.vacateLeft hx).swap := by cases b <;> rfl
      rw [hOr]
      exact (l34_four hG (primary_swap (primary_vacate haP hx hr))
        (mem_insert_self _ _) hK (insert_subset_insert _ (nb_sub _ _)) hQ.2).1
        v (mem_insert_of_mem hQ') (mem_nb.mp hQ').2.ne.symm
    have hm' : v ∈ M.marks false ∪ M.marks true := by cases b; exact mem_union_right _ hm; exact mem_union_left _ hm
    obtain ⟨k,hk⟩ := (J.alternative hG hrF (!b) hV hvY' hAlt hm' hK hKD).1
    have hh := J.validFor v hm'
    rw [hk] at hh
    have he := hSlotMem (mem_inter.mp hv).2 hh.2.2
    subst k
    exact mem_filter.mpr ⟨hm,hk⟩
  have hSlotCount : (W (!b)).card = (W b).card + 1 := by
    have hh := J.split_counts hAd.1 i hp (!b) hDiff slot
    simpa only [Bool.not_not] using hh
  have hSides := side_partition hsf b L
  change (X ∩ L).card + (Y ∩ L).card = L.card at hSides
  have hWx : (W b).card ≤ (X ∩ L).card := card_le_card (fun v hv => hWMem hv)
  have subL : X ∩ L ⊆ X ∩ D := fun z hz =>
    mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_inter.mp (mem_inter.mp hz).2).1⟩
  have hXl : (X ∩ L).card ≤ 2 := (card_le_card subL).trans hX2.le
  have hSlotExact : (Y ∩ L).card = (W b).card + 1 := by rwa [hWY] at hSlotCount
  have hLpos : 1 ≤ (X ∩ L).card := by omega
  have hLn2 : (X ∩ L).card ≠ 2 := by
    intro htwo
    have hEq : X ∩ L = X ∩ D :=
      eq_of_subset_of_card_le subL (by omega)
    have hxL : x ∈ L := (mem_inter.mp (hEq.symm ▸ (mem_inter.mpr ⟨hxX,hxD⟩ : x ∈ X ∩ D))).2
    have hAW : A \ D ⊆ X := by
      intro z hz
      have hzFull : z ∈ X ∪ Y := (side_cover hsf b).symm ▸ mem_univ _
      refine (mem_union.mp hzFull).resolve_right fun hzY => (mem_sdiff.mp hz).2 ?_
      have hne : x ≠ z := fun e => (mem_sdiff.mp hz).2 (e ▸ hxD)
      have hzQ : z ∈ Q := mem_nb.mpr ⟨by cases b <;> exact hzY,
        hA.fiveClique.1 x (mem_inter.mp hxL).2 z (mem_sdiff.mp hz).1 hne⟩
      exact (mem_inter.mp (hSupp.symm ▸ hzQ)).2
    have hA4 : (X ∩ A).card = 4 := by
      have hEq : X ∩ A = (X ∩ L) ∪ (A \ D) := by
        ext z
        simp only [L,mem_inter,mem_union,mem_sdiff]
        constructor
        · exact fun ⟨hzX,hzA⟩ => if h : z ∈ D then Or.inl ⟨hzX,h,hzA⟩ else Or.inr ⟨hzA,h⟩
        · exact fun h => h.elim (fun h => ⟨h.1,h.2.2⟩) (fun h => ⟨hAW (mem_sdiff.mpr h),h.1⟩)
      rw [hEq,card_union_of_disjoint (disjoint_left.mpr fun z hz hn =>
        (mem_sdiff.mp hn).2 (mem_inter.mp (mem_inter.mp hz).2).1),htwo,
        card_sdiff,hA.fiveClique.2,hA.commonCard]
    have hLabA : Present (G := G) X A :=
      ⟨_,inter_subset_left,⟨hA.fiveClique.1.sub inter_subset_right,hA4⟩,A,hA.fiveClique,
        inter_subset_right,(hA.shape hG).2.1⟩
    have hLabD : Present (G := G) Y D := ⟨_,F.l44_active_pack hG hsF hAct⟩
    have hSole : ∀ v ∈ L, s.SoleRequiredAt v i := by
      intro v hv
      cases b
      · exact F.realized_sole_required hG hsF ⟨hA,s,hsF,hLabD,hLabA⟩ hv
      · have h := F.swap.realized_sole_required hG (F.mem_swap_carrier hsF)
          ⟨hA,s.swap,F.mem_swap_carrier hsF,hLabD,hLabA⟩ hv
        change s.SoleRequiredAt v (false,D)
        simpa only [swap_swap_eq,Bool.not_true] using h.swap
    have hzW : (W b).card = 0 := by omega
    have hSub : X ∩ L ⊆ X ∩ F.balanceChoices H M i := by
      intro v hv
      have hvL := (mem_inter.mp hv).2
      have hvX := (mem_inter.mp hv).1
      have hNotM : v ∉ M.marks false ∪ M.marks true := by
        intro hm
        have hmB : v ∈ M.marks b := by
          rcases mem_union.mp hm with hm | hm
          · cases b
            · exact hm
            · exact False.elim (disjoint_left.mp s.sepSides (hsM false hm) hvX)
          · cases b
            · exact False.elim (disjoint_left.mp s.sepSides hvX (hsM true hm))
            · exact hm
        obtain ⟨k,hk,hValid⟩ := J.index_of_sole hG hsF (hSole v hvL) hm
        have he := hSlotMem hvL hValid
        subst k
        have hh : v ∈ W b := mem_filter.mpr ⟨hmB,hk⟩
        exact notMem_empty v (card_eq_zero.mp hzW ▸ hh)
      have hNotH : v ∉ H false ∪ H true := fun h =>
        (mem_union.mp h).elim (F.sole_clique_not_anchor hG ha hsF false (hSole v hvL) hA.sixClique)
          (F.sole_clique_not_anchor hG ha hsF true (hSole v hvL) hA.sixClique)
      exact mem_inter.mpr ⟨hvX,mem_filter.mpr ⟨mem_univ _,⟨(mem_inter.mp hvL).1,
        fun w hw hn => hA.sixClique v (mem_inter.mp hvL).1 w hw hn.symm⟩,
        (fun _ ht => F.sole_required_invariant hsF ht (hSole v hvL)),hNotH,hNotM⟩⟩
    have hc := card_le_card hSub
    have hOne' : (X ∩ F.balanceChoices H M i).card = 1 := by
      change (s.side (!(!b)) ∩ F.balanceChoices H M i).card = 1 at hOne
      simpa only [Bool.not_not] using hOne
    omega
  have hXl1 : (X ∩ L).card = 1 := by omega
  have hW1 : (W b).card = 1 := by omega
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (W b).card by omega)
  have hzL := (mem_inter.mp (hWMem hz)).2
  have hzX := (mem_inter.mp (hWMem hz)).1
  have hzD := (mem_inter.mp hzL).1
  have hzM := (mem_filter.mp hz).1
  have hne : z ≠ x := fun e => M.not_releasable hG hsP hsM b (e ▸ hzM) hr
  have heq : X ∩ D = {x,z} := (eq_of_subset_of_card_le (by
    apply insert_subset
    · exact mem_inter.mpr ⟨hxX,hxD⟩
    · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hzX,hzD⟩)) (by rw [card_pair hne.symm,hX2])).symm
  have hxL : x ∉ L := by
    intro h
    exact hne (card_le_one.mp hXl1.le _ (mem_inter.mpr ⟨hzX,hzL⟩) _ (mem_inter.mpr ⟨hxX,h⟩))
  have hxNotA : x ∉ A := fun h => hxL (mem_inter.mpr ⟨hxD,h⟩)
  refine ⟨hA.sixClique,z,heq,hne,hzM,?_⟩
  intro w hw hAdj
  by_cases hwD : w ∈ D
  · rcases mem_insert.mp (heq ▸ mem_inter.mpr ⟨hw,hwD⟩) with h | h
    · exact hAdj.1.ne h.symm
    · exact hAdj.2.ne (mem_singleton.mp h).symm
  by_cases hwA : w ∈ A
  · exact (hA.shape hG).2.2 x (mem_sdiff.mpr ⟨hxD,hxNotA⟩) w
      (mem_sdiff.mpr ⟨hwA,hwD⟩) hAdj.1
  · have eq := hA.l212_exterior hG hzL (mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_union.mp h).elim hwD hwA⟩) hAdj.2.symm
    exact hne (mem_singleton.mp (eq ▸ (mem_nb.mpr ⟨mem_union_left _ hxD,hAdj.1.symm⟩))).symm



lemma MarkIndexing.l57_small_choices {F : FirstFamily G} {M : MarkMatching G}
    (J : MarkIndexing F M) (hG : Host G) {H : Bool → Finset V}
    (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {root base s : State G} (hAd : J.Admissible H root) (hs : J.BalancedState H root base s)
    (b : Bool) {x : V} (hx : x ∈ (s.orient b).left)
    (hfree : (s.orient b).FreeLeft x) (hr : (s.orient b).ReleasableLeft x) :
    let D := fiveClass G (insert x (nb G (s.orient b).right x))
    let choices := s.side (!b) ∩ F.balanceChoices H M (!b,D)
    (∀ y ∈ choices, UniversalIn (G := G) D y ∧
      ∃ t, J.BalancedState H root base t ∧ (s.orient b).DirectReplacement (t.orient b) x y) ∧
    (D.card = 5 → 2 ≤ choices.card) ∧
    (D.card = 6 → choices.Nonempty ∨
      (Clq G D ∧ ∃ z, s.side b ∩ D = {x,z} ∧ z ≠ x ∧ z ∈ M.marks b ∧
        ∀ w ∈ s.side b, ¬ (G.Adj x w ∧ G.Adj z w))) := by
  let D := fiveClass G (insert x (nb G (s.orient b).right x))
  let i : RequiredLabel V := (!b,D)
  let P := F.balanceChoices H M i
  let YP := s.side i.1 ∩ P
  let XP := s.side (!i.1) ∩ P
  obtain ⟨hsF,_,hsH,hsM,_,hsf⟩ := hs.1
  have hxP : x ∈ P := F.potential_mem_balanceChoices hG ha hTips hsF hsH hsM hsf b hx hfree hr
  have hxX : x ∈ XP := mem_inter.mpr ⟨by cases b <;> exact hx,hxP⟩
  have hXpos := card_pos.mpr ⟨x,hxX⟩
  have hIneq := J.l56_balanced_inequality hG ha hTips hAd hs b hx hfree hr
  change (YP.card : ℤ) ≥ XP.card + 7 - D.card +
    (J.labelMarks i (!i.1)).card - (J.labelMarks i i.1).card at hIneq
  have hMarks := J.label_balance hAd.1 i i.1
  rw [← show D = i.2 from rfl] at hMarks
  refine ⟨?_,?_,?_⟩
  · intro y hy
    have hu := (mem_filter.mp (mem_inter.mp (show y ∈ YP from hy)).2).2.1
    obtain ⟨t,ht,hd,he⟩ := J.l56_choice_preserves_balance hG ha hTips hs.1 b hx hfree hr hy
    exact ⟨hu,t,J.balanced_of_score_eq hs ht he,hd⟩
  · intro hD
    change D.card = 5 at hD
    have hNo : (J.split D).isSome = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨A,hA⟩ := (J.split_iff D).mp h
      exact (by decide : (5 : ℕ) ≠ 6) (hD.symm.trans hA.sixCard)
    simp only [hNo, Bool.false_eq_true, if_false] at hMarks
    change 2 ≤ YP.card
    omega
  · intro hD
    change D.card = 6 at hD
    by_cases hYP : YP.Nonempty
    · exact Or.inl hYP
    · right
      have hEmpty := not_nonempty_iff_eq_empty.mp hYP
      have hZero := card_eq_zero.mpr hEmpty
      cases hp : J.split D with
      | none =>
        simp only [hp,Option.isSome_none,Bool.false_eq_true,if_false] at hMarks
        omega
      | some p =>
        simp only [hp,Option.isSome_some,Bool.true_eq,if_true] at hMarks
        have hOne : XP.card = 1 := by omega
        have hDiff : (J.labelMarks i i.1).card = (J.labelMarks i (!i.1)).card + 2 := by omega
        exact J.l57_split_exception hG ha hTips hAd hs.1 b hx hfree hr p hp hDiff hEmpty hOne

end Balance

end

end BK.State

namespace BK

open Finset

inductive OreCase
  | complete | o5 | doubleSame | doubleDifferent | exceptional
  | cycleAll | cycleOne | triangle
  deriving DecidableEq, Repr

namespace OreCase

def size : OreCase → Nat
  | .complete => 5
  | .o5 => 9
  | .doubleSame | .doubleDifferent | .exceptional => 13
  | .cycleAll | .cycleOne | .triangle => 17

def highCount : OreCase → Nat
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

def edges : OreCase → List (Nat × Nat)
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
private def adjRows : OreCase → Array Nat
  | .complete => #[30, 29, 27, 23, 15]
  | .o5 => #[124, 412, 27, 23, 15, 449, 417, 354, 226]
  | .doubleSame => #[1140, 6256, 1921, 7040, 99, 83, 51, 780, 652, 396, 6149, 5130, 3082]
  | .doubleDifferent => #[1140, 6256, 2945, 6016, 99, 83, 51, 780, 652, 396, 6153, 5126, 3082]
  | .exceptional => #[2164, 4216, 6529, 7682, 99, 83, 51, 1796, 1668, 1416, 904, 4109, 2062]
  | .cycleAll => #[33220, 66016, 69121, 36368, 94216, 61442, 387, 323, 195, 3084, 2572, 1548, 24624, 20528, 12336, 65577, 32790]
  | .cycleOne => #[33220, 66016, 36353, 69136, 94216, 61442, 387, 323, 195, 3084, 2572, 1548, 24624, 20528, 12336, 65573, 32794]
  | .triangle => #[468, 98752, 3601, 101888, 28677, 126976, 387, 323, 195, 3084, 2572, 1548, 24624, 20528, 12336, 65578, 32810]

def adjacent (s : OreCase) (a b : Nat) : Bool :=
  (s.adjRows[a]?.getD 0).testBit b

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma adjacent_iff (s : OreCase) (a b : Fin s.size) :
    s.adjacent a b = true ↔ (a.val,b.val) ∈ s.edges ∨ (b.val,a.val) ∈ s.edges := by
  revert a b
  cases s <;> decide +kernel

def graph (s : OreCase) : SimpleGraph (Fin s.size) where
  Adj a b := s.adjacent a b = true
  symm := ⟨by
    intro a b
    rw [adjacent_iff, adjacent_iff, or_comm]
    exact id⟩
  loopless := ⟨by revert s; intro s; cases s <;> decide +kernel⟩

instance (s : OreCase) : DecidableRel s.graph.Adj :=
  fun a b => inferInstanceAs (Decidable (s.adjacent a b = true))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma degree_graph (s : OreCase) (a : Fin s.size) :
    s.graph.degree a = if a.val < s.highCount then 5 else 4 := by
  revert a
  cases s <;> decide +kernel

lemma complete_adj (a b : Fin (size .complete)) :
    (graph .complete).Adj a b ↔ a ≠ b := by
  revert a b
  decide

end OreCase

namespace OreCase

end OreCase

end BK

namespace BK
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]


instance : DecidableRel o5Graph.Adj :=
  fun a b => inferInstanceAs (Decidable (OreCase.o5.adjacent a b = true))


namespace O5Copy

variable {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}

lemma mem (h : O5Copy J S) (i : Fin 9) : (BK.O5Copy.vertices h) i ∈ S :=
  (congrArg ((BK.O5Copy.vertices h) i ∈ ·) (BK.O5Copy.vertexSet h)).mp (mem_map.mpr ⟨i,mem_univ _,rfl⟩)

lemma exists_vertex (h : O5Copy J S) {v : V} (hv : v ∈ S) :
    ∃ i, (BK.O5Copy.vertices h) i = v := by
  obtain ⟨i,_,he⟩ := mem_map.mp ((BK.O5Copy.vertexSet h).symm ▸ hv)
  exact ⟨i,he⟩

lemma degree (h : O5Copy J S) (i : Fin 9) :
    (nb J S ((BK.O5Copy.vertices h) i)).card = if i.val < 2 then 5 else 4 := by
  have he : nb J S ((BK.O5Copy.vertices h) i) =
      (o5Graph.neighborFinset i).map (BK.O5Copy.vertices h) := by
    ext v
    rw [mem_nb, mem_map]
    constructor
    · rintro ⟨hv,hav⟩
      obtain ⟨j,rfl⟩ := h.exists_vertex hv
      exact ⟨j,(SimpleGraph.mem_neighborFinset _ _ _).mpr (((BK.O5Copy.adj h) _ _).mp hav),rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨h.mem j,((BK.O5Copy.adj h) _ _).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hj)⟩
  rw [he,card_map,SimpleGraph.card_neighborFinset_eq_degree]
  exact OreCase.degree_graph .o5 i

end O5Copy

private lemma o5_triangle_contacts : ∀ i : Fin 9, 2 ≤ i.val → i.val < 5 →
    o5Graph.Adj 0 i ∧ o5Graph.Adj 1 i := by decide

private lemma o5_four_clique : ∀ i j : Fin 9, 5 ≤ i.val → 5 ≤ j.val → i ≠ j →
    o5Graph.Adj i j := by decide


theorem l64_induced {G : SimpleGraph V} [DecidableRel G.Adj] (hG : Host G)
    {s : State G} (hs : s.Primary) {J : SimpleGraph V} [DecidableRel J.Adj]
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (h : O5Copy J S)
    (hShare : ∀ x y, x ∈ s.left → y ∈ s.left →
      s.ReleasableLeft x → s.ReleasableLeft y → G.Adj x y →
      nb G s.right x = nb G s.right y) :
    ∀ u ∈ S, ∀ v ∈ S, G.Adj u v ↔ J.Adj u v := by
  classical
  let f := (BK.O5Copy.vertices h)
  have props (i : Fin 9) := s.critical_degrees hG hs hJ hJG hS (h.mem i)
  have high (i : Fin 9) (hi : i.val < 2) :
      s.ReleasableLeft (f i) ∧ nb J S (f i) = nb G s.left (f i) := by
    apply (props i).2.2.2.2.1
    rw [h.degree i,if_pos hi]
  have h0 := high 0 (by decide)
  have h1 := high 1 (by decide)
  have noJ : ¬ J.Adj (f 0) (f 1) := fun he =>
    (by decide : ¬ o5Graph.Adj 0 1) (((BK.O5Copy.adj h) 0 1).mp he)
  have noG : ¬ G.Adj (f 0) (f 1) := by
    intro ha
    exact noJ (mem_nb.mp (h0.2.symm ▸ mem_nb.mpr ⟨hS (h.mem 1),ha⟩)).2
  have lowT (i : Fin 9) (hi : 2 ≤ i.val) (hj : i.val < 5) : ¬ s.ReleasableLeft (f i) := by
    intro hr
    obtain ⟨e0,e1⟩ := o5_triangle_contacts i hi hj
    have a0 := hShare _ _ (hS (h.mem 0)) (hS (h.mem i)) h0.1 hr (hJG (((BK.O5Copy.adj h) _ _).mpr e0))
    have a1 := hShare _ _ (hS (h.mem 1)) (hS (h.mem i)) h1.1 hr (hJG (((BK.O5Copy.adj h) _ _).mpr e1))
    have hC := (State.l311 hG hs hJ hJG hS (h.mem 0) h0.1).1
    exact noG (hC _ (mem_filter.mpr ⟨hS (h.mem 0),h0.1,rfl⟩) _
      (mem_filter.mpr ⟨hS (h.mem 1),h1.1,a1.trans a0.symm⟩)
      (fun he => (by decide : (0 : Fin 9) ≠ 1) (f.injective he)))
  have small (i j : Fin 9) (hi : i.val < 5) (ha : G.Adj (f i) (f j)) : J.Adj (f i) (f j) := by
    by_cases he : i.val < 2
    · exact (mem_nb.mp ((high i he).2.symm ▸ mem_nb.mpr ⟨hS (h.mem j),ha⟩)).2
    · have hmem : f j ∈ nb G (ordinary G s.left) (f i) := mem_nb.mpr ⟨(props j).1,ha⟩
      exact (mem_nb.mp ((props i).2.2.2.2.2 (lowT i (by omega) hi) ▸ hmem)).2
  intro u hu v hv
  obtain ⟨i,rfl⟩ := h.exists_vertex hu
  obtain ⟨j,rfl⟩ := h.exists_vertex hv
  refine ⟨fun ha => ?_,fun he => hJG he⟩
  by_cases hi : i.val < 5
  · exact small i j hi ha
  by_cases hj : j.val < 5
  · exact (small j i hj ha.symm).symm
  exact ((BK.O5Copy.adj h) i j).mpr (o5_four_clique i j (by omega) (by omega) (fun he => ha.ne (congrArg f he)))


section Reduced

variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace State

end State

lemma l66_preserve {Y : Finset V} {x : V} (hx : x ∈ ordinary G Y) :
    red G (Y.erase x) = red G Y ∪ red G ((ordinary G Y).erase x) := by
  have h := (red_sdiff_ordinary (G := G) (show {x} ⊆ ordinary G Y from singleton_subset_iff.mpr hx)).1
  simpa only [sdiff_singleton_eq_erase] using h

end Reduced

end BK

namespace BK

open Finset

private def o5DeletionColor (i j : Fin 9) : Fin 9 → Fin 4 :=
  fun v => (match min i.val j.val, max i.val j.val with
     | 0, 2 => (![0, 1, 0, 2, 3, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 0, 3 => (![0, 1, 2, 0, 3, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 0, 4 => (![0, 1, 2, 3, 0, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 0, 5 => (![0, 0, 1, 2, 3, 0, 1, 2, 3] : Fin 9 → Fin 4)
     | 0, 6 => (![0, 0, 1, 2, 3, 1, 0, 2, 3] : Fin 9 → Fin 4)
     | 1, 2 => (![0, 1, 1, 2, 3, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 1, 3 => (![0, 1, 2, 1, 3, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 1, 4 => (![0, 1, 2, 3, 1, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 1, 7 => (![0, 0, 1, 2, 3, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 1, 8 => (![0, 0, 1, 2, 3, 1, 2, 3, 0] : Fin 9 → Fin 4)
     | 2, 3 => (![0, 1, 2, 2, 3, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 2, 4 => (![0, 1, 2, 3, 2, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 3, 4 => (![0, 1, 2, 3, 3, 1, 2, 0, 3] : Fin 9 → Fin 4)
     | 5, 6 => (![0, 0, 1, 2, 3, 1, 1, 2, 3] : Fin 9 → Fin 4)
     | 5, 7 => (![0, 0, 1, 2, 3, 1, 2, 1, 3] : Fin 9 → Fin 4)
     | 5, 8 => (![0, 0, 1, 2, 3, 1, 2, 3, 1] : Fin 9 → Fin 4)
     | 6, 7 => (![0, 0, 1, 2, 3, 1, 2, 2, 3] : Fin 9 → Fin 4)
     | 6, 8 => (![0, 0, 1, 2, 3, 1, 2, 3, 2] : Fin 9 → Fin 4)
     | 7, 8 => (![0, 0, 1, 2, 3, 1, 2, 3, 3] : Fin 9 → Fin 4)
     | _, _ => fun _ => 0) v

private lemma o5DeletionValid :
    ∀ i j : Fin 9, o5Graph.Adj i j → ∀ u v : Fin 9,
      o5Graph.Adj u v → s(u,v) ≠ s(i,j) → o5DeletionColor i j u ≠ o5DeletionColor i j v := by
  decide +kernel

private lemma o5Contacts :
    (∀ i j : Fin 9, i.val < 5 → j.val < 5 → i ≠ j → s(i,j) ≠ s(0,1) → o5Graph.Adj i j) ∧
    (∀ j : Fin 9, 5 ≤ j.val → o5Graph.Adj 0 j ∨ o5Graph.Adj 1 j) ∧
    (∀ i : Fin 9, ∃ j : Fin 9, o5Graph.Adj i j) := by decide +kernel

private lemma colors_card_bound {C : Finset (Fin 9)} {d : Fin 9 → Fin 4}
    (hinj : Set.InjOn d C) : C.card ≤ 4 := by
  rw [← card_image_of_injOn hinj]
  exact (card_le_univ _).trans (Fintype.card_fin 4).le

private lemma o5_not_color (d : Fin 9 → Fin 4) : ¬ PC o5Graph univ d := by
  intro h
  have hcol {i j : Fin 9} (ha : o5Graph.Adj i j) : d i ≠ d j := h _ (mem_univ _) _ (mem_univ _) ha
  have he : d 0 = d 1 := by
    by_contra hne
    have hc : Set.InjOn d ({0,1,2,3,4} : Finset (Fin 9)) := by
      intro i hi j hj hd
      by_contra hij
      have hs : ∀ i : Fin 9, i ∈ ({0,1,2,3,4} : Finset (Fin 9)) → i.val < 5 := by decide
      have hi' := hs i hi
      have hj' := hs j hj
      by_cases e : s(i,j) = s((0 : Fin 9),1)
      · rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact hne hd
        · exact hne hd.symm
      · exact hcol (o5Contacts.1 i j hi' hj' hij e) hd
    have hc' := colors_card_bound hc
    exact (by decide : ¬ ({0,1,2,3,4} : Finset (Fin 9)).card ≤ 4) hc'
  have bad : Set.InjOn d ({0,5,6,7,8} : Finset (Fin 9)) := by
    intro i hi j hj hd
    have hFin : ∀ i : Fin 9, i ∈ ({0,5,6,7,8} : Finset (Fin 9)) → i = 0 ∨ 5 ≤ i.val := by decide
    have highColor (b : Fin 9) (hb : 5 ≤ b.val) : d 0 ≠ d b := by
      rcases o5Contacts.2.1 b hb with h0 | h1
      · exact hcol h0
      · rw [he]; exact hcol h1
    rcases hFin i hi with rfl | hi' <;> rcases hFin j hj with rfl | hj'
    · rfl
    · exact (highColor j hj' hd).elim
    · exact (highColor i hi' hd.symm).elim
    · by_contra hn
      exact hcol (by
        have hh : ∀ i j : Fin 9, 5 ≤ i.val → 5 ≤ j.val → i ≠ j → o5Graph.Adj i j := by decide
        exact hh _ _ hi' hj' hn) hd
  exact (by decide : ¬ ({0,5,6,7,8} : Finset (Fin 9)).card ≤ 4) (colors_card_bound bad)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V}

/-- Every copy of `O₅` is 5-critical. -/
lemma O5Copy.critical (h : O5Copy G S) : Critical4 G S := by
  classical
  let e : Fin 9 ≃ (S : Set V) := Equiv.ofBijective (fun i => ⟨(BK.O5Copy.vertices h) i,h.mem i⟩)
    ⟨fun _ _ he => (BK.O5Copy.vertices h).injective (congrArg Subtype.val he),fun v => by
      obtain ⟨i,hi⟩ := h.exists_vertex v.property
      exact ⟨i,Subtype.ext hi⟩⟩
  let lift (c : Fin 9 → Fin 4) (v : V) : Fin 4 :=
    if hv : v ∈ S then c (e.symm ⟨v,hv⟩) else 0
  have lift_at (c : Fin 9 → Fin 4) (i : Fin 9) : lift c ((BK.O5Copy.vertices h) i) = c i := by
    change (if hv : (e i).val ∈ S then c (e.symm ⟨(e i).val,hv⟩) else 0) = c i
    rw [dif_pos (show (e i).val ∈ S from (e i).property)]
    change c (e.symm (e i)) = c i
    rw [e.symm_apply_apply]
  refine (BK.Critical4.mk (?_) (?_) (?_))
  · intro c hc
    exact o5_not_color (c ∘ (BK.O5Copy.vertices h)) fun i _ j _ ha =>
      hc _ (h.mem i) _ (h.mem j) (((BK.O5Copy.adj h) _ _).mpr ha)
  · intro A hA hne
    obtain ⟨a,ha,hna⟩ := not_subset.mp (fun he => hne (Subset.antisymm hA he))
    obtain ⟨i,rfl⟩ := h.exists_vertex ha
    obtain ⟨j,hij⟩ := o5Contacts.2.2 i
    refine ⟨lift (o5DeletionColor i j),?_⟩
    intro u hu v hv hadj
    obtain ⟨m,rfl⟩ := h.exists_vertex (hA hu)
    obtain ⟨n,rfl⟩ := h.exists_vertex (hA hv)
    rw [lift_at,lift_at]
    refine o5DeletionValid i j hij m n (((BK.O5Copy.adj h) _ _).mp hadj) ?_
    rintro hh
    rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hna hu
    · exact hna hv
  · rintro K hKG ⟨u,hu,v,hv,hadj,hnot⟩
    obtain ⟨i,rfl⟩ := h.exists_vertex hu
    obtain ⟨j,rfl⟩ := h.exists_vertex hv
    refine ⟨lift (o5DeletionColor i j),?_⟩
    intro u hu v hv hK
    obtain ⟨m,rfl⟩ := h.exists_vertex hu
    obtain ⟨n,rfl⟩ := h.exists_vertex hv
    rw [lift_at,lift_at]
    refine o5DeletionValid _ _ (((BK.O5Copy.adj h) _ _).mp hadj) _ _ (((BK.O5Copy.adj h) _ _).mp (hKG hK)) ?_
    intro hh
    rcases Sym2.eq_iff.mp hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hnot hK
    · exact hnot hK.symm

end BK

namespace BK
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The two highs of an `O₅` on a primary side are releasable and have disjoint supports. -/
lemma O5Copy.high_supports (hG : Host G) {s : State G} (hs : s.Primary)
    {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}
    (hJG : J ≤ G) (hS : S ⊆ s.left) (h : O5Copy J S) :
    s.ReleasableLeft ((BK.O5Copy.vertices h) 0) ∧ s.ReleasableLeft ((BK.O5Copy.vertices h) 1) ∧
      Disjoint (nb G s.right ((BK.O5Copy.vertices h) 0)) (nb G s.right ((BK.O5Copy.vertices h) 1)) := by
  classical
  let x := (BK.O5Copy.vertices h) 0
  let z := (BK.O5Copy.vertices h) 1
  have hxS : x ∈ S := h.mem 0
  have hzS : z ∈ S := h.mem 1
  have dx : (nb J S x).card = 5 := h.degree 0
  have dz : (nb J S z).card = 5 := h.degree 1
  obtain ⟨rx,hX⟩ := (s.critical_degrees hG hs h.critical hJG hS hxS).2.2.2.2.1 dx
  obtain ⟨rz,_⟩ := (s.critical_degrees hG hs h.critical hJG hS hzS).2.2.2.2.1 dz
  refine ⟨rx,rz,(State.releasable_support_disjoint hG hs (hS hxS) (hS hzS) rx rz).resolve_left ?_⟩
  intro he
  have hClq := (State.l311 hG hs h.critical hJG hS hxS rx).1
  have hAdj : G.Adj x z := hClq _ (mem_filter.mpr ⟨hS hxS,rx,rfl⟩)
    _ (mem_filter.mpr ⟨hS hzS,rz,he.symm⟩)
    (fun hh => (by decide : (0 : Fin 9) ≠ 1) (h.verts.injective hh))
  have hAdjJ := (mem_nb.mp (hX.symm ▸ mem_nb.mpr ⟨hS hzS,hAdj⟩)).2
  exact (by decide : ¬ o5Graph.Adj 0 1) ((h.adjSpec 0 1).mp hAdjJ)


lemma O5Copy.extender_misses_other (hG : Host G) {s : State G} (hs : s.Primary)
    (hfull : s.vacancies = ∅) {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}
    (hJG : J ≤ G) (hS : S ⊆ s.left) (h : O5Copy J S)
    {F : Finset V} (hF : Pack G F) (hFX : F ⊆ s.left) (hx : (BK.O5Copy.vertices h) 0 ∈ F)
    {y : V} (hy : y ∉ F) (hyF : ∀ v ∈ F, G.Adj y v) :
    y ∈ nb G s.right ((BK.O5Copy.vertices h) 0) ∧ ¬ G.Adj y ((BK.O5Copy.vertices h) 1) := by
  have yNotLeft : y ∉ s.left := by
    intro hyLeft
    apply s.freeLeft (insert y F) (insert_subset hyLeft hFX)
    exact ⟨hF.1.insert (fun v hv _ => hyF v hv), by rw [card_insert_of_notMem hy,hF.2]⟩
  have hcover : y ∈ s.left ∪ s.right ∪ s.vacancies := s.cover.symm ▸ mem_univ _
  rw [hfull,union_empty,mem_union] at hcover
  have hyR := hcover.resolve_left yNotLeft
  have hyX : y ∈ nb G s.right ((BK.O5Copy.vertices h) 0) := mem_nb.mpr ⟨hyR,(hyF _ hx).symm⟩
  refine ⟨hyX,fun he => ?_⟩
  exact disjoint_left.mp (h.high_supports hG hs hJG hS).2.2 hyX (mem_nb.mpr ⟨hyR,he.symm⟩)



lemma Host.l64_equal_exterior_colors (hG : Host G) {F : Finset V} (hF : Five G F)
    {z x y : V} (hz : z ∉ F) (hx : x ∈ F) (hy : y ∈ F)
    (hzx : ¬ G.Adj z x) (hzy : ¬ G.Adj z y)
    (h3 : 3 ≤ (nb G F z).card) (h2 : 2 ≤ (F \ nb G F z).card)
    {c : V → Fin 8} (hc : PC G (univ.erase z) c) :
    let H := univ \ insert z F
    (nb G H x).image c = (nb G H y).image c ∧ ((nb G H x).image c).card = 5 := by
  intro H
  obtain ⟨_,hz2,_,hmiss⟩ := hG.l21 hF.1 hz h3 h2 hc
  let M := lst G H c
  have Mx : M x = F.image c \ M z := hmiss x hx hzx
  have My : M y = F.image c \ M z := hmiss y hy hzy
  have hzSub : M z ⊆ F.image c := by
    intro color hcZ
    by_contra hn
    apply hG.no_ext (W := {z}) (c := c) (d := fun _ => color)
    · simpa only [sdiff_singleton_eq_erase] using hc
    · intro a ha b hb hab
      rw [mem_singleton.mp ha,mem_singleton.mp hb] at hab
      exact (hab.ne rfl).elim
    · intro i hi
      rw [mem_singleton.mp hi]
      apply mem_lst.mpr
      intro w hw hzw he
      by_cases hwF : w ∈ F
      · exact hn (mem_image.mpr ⟨w,hwF,he⟩)
      · have hwZ : w ≠ z := fun he => (mem_sdiff.mp hw).2 (mem_singleton.mpr he)
        have hwH : w ∈ H := mem_sdiff.mpr ⟨mem_univ _,by simp [hwZ,hwF]⟩
        exact (mem_lst.mp hcZ) w hwH hzw he
  have hF5 : (F.image c).card = 5 := by
    rw [← hF.2]
    apply card_image_of_injOn
    intro u hu v hv he
    by_contra hn
    exact hc u (mem_erase.mpr ⟨fun e => hz (e ▸ hu),mem_univ _⟩)
      v (mem_erase.mpr ⟨fun e => hz (e ▸ hv),mem_univ _⟩) (hF.1 _ hu _ hv hn) he
  have hMx : (M x).card = 3 := by
    change (M z).card = 2 at hz2
    rw [Mx,card_sdiff_of_subset hzSub,hF5,hz2]
  have hcEq : (nb G H x).image c = (nb G H y).image c := by
    have he := Mx.trans My.symm
    change univ \ (nb G H x).image c = univ \ (nb G H y).image c at he
    ext a
    have hh := congrArg (fun (U : Finset (Fin 8)) => a ∈ U) he
    apply not_iff_not.mp
    simpa only [mem_sdiff,mem_univ,true_and] using Iff.of_eq hh
  have hcard := lst_card (G := G) H c x
  change (M x).card = _ at hcard
  have hh : ((nb G H x).image c).card ≤ 8 := by
    simpa using card_le_univ ((nb G H x).image c)
  exact ⟨hcEq,by omega⟩

end BK

namespace BK
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

lemma l64_color_on_pair {P I : Finset V} (hP : P.card = 4) (hI : I.card = 2) (hIP : I ⊆ P)
    (L : V → Finset (Fin 8)) (hL : ∀ v ∈ P, 3 ≤ (L v).card)
    (hCol : ∃ d : V → Fin 8, (∀ v ∈ P, d v ∈ L v) ∧ Set.InjOn d P)
    {a : V} (ha : a ∈ I) {color : Fin 8} (hcolor : color ∈ L a) :
    ∃ d : V → Fin 8, (∀ v ∈ P, d v ∈ L v) ∧ Set.InjOn d P ∧ color ∈ I.image d := by
  classical
  let Q := P.erase a
  let M := fun v => (L v).erase color
  have haP := hIP ha
  have hQ : Q.card = 3 := by rw [card_erase_of_mem haP,hP]
  have hM (v : V) (hv : v ∈ Q) : 2 ≤ (M v).card := by
    have h₁ := hL v (mem_of_mem_erase hv)
    have h₂ := pred_card_le_card_erase (s := L v) (a := color)
    change 2 ≤ ((L v).erase color).card
    omega
  by_cases hh : ∃ d : V → Fin 8, (∀ v ∈ Q, d v ∈ M v) ∧
      ∀ v ∈ Q, ∀ w ∈ Q, d v = d w → v = w
  · obtain ⟨d,hd,hinj⟩ := hh
    let e := Function.update d a color
    have old {v : V} (hv : v ∈ P) (hne : v ≠ a) :
        e v = d v ∧ d v ≠ color ∧ d v ∈ L v :=
      ⟨Function.update_of_ne hne _ _, mem_erase.mp (hd _ (mem_erase.mpr ⟨hne,hv⟩))⟩
    have ea : e a = color := Function.update_self _ _ _
    refine ⟨e, ?_, ?_, mem_image.mpr ⟨a,ha,ea⟩⟩
    · intro v hv
      by_cases hne : v = a
      · simpa [hne,ea] using hcolor
      · obtain ⟨he,_,hv'⟩ := old hv hne
        rwa [he]
    · intro u hu v hv he
      by_cases hU : u = a <;> by_cases hV : v = a
      · exact hU.trans hV.symm
      · subst u
        obtain ⟨he',hv',_⟩ := old hv hV
        rw [ea,he'] at he
        exact (hv' he.symm).elim
      · subst v
        obtain ⟨he',hu',_⟩ := old hu hU
        rw [he',ea] at he
        exact (hu' he).elim
      · obtain ⟨hu',_,_⟩ := old hu hU
        obtain ⟨hv',_,_⟩ := old hv hV
        rw [hu',hv'] at he
        exact hinj _ (mem_erase.mpr ⟨hU,hu⟩) _ (mem_erase.mpr ⟨hV,hv⟩) he
  · obtain ⟨X,hX,hlt⟩ := hall_fail Q M 0 hh
    have he : X = Q := by
      have h₁ := card_le_card hX
      obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < X.card)
      have h₂ := card_le_card (subset_biUnion_of_mem M hv)
      have h₃ := hM v (hX hv)
      exact eq_of_subset_of_card_le hX (by omega)
    subst X
    let U := insert color (Q.biUnion M)
    have hU : U.card ≤ 3 := by
      dsimp [U]
      have := card_insert_le color (Q.biUnion M)
      omega
    have allLists (v : V) (hv : v ∈ Q) : L v = U := by
      apply eq_of_subset_of_card_le _ (hU.trans (hL v (mem_of_mem_erase hv)))
      intro c hc
      by_cases he : c = color
      · exact he.symm ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨v,hv,mem_erase.mpr ⟨he,hc⟩⟩)
    obtain ⟨d,hd,hinj⟩ := hCol
    have da : d a ∉ U := by
      intro hda
      have hsub : P.image d ⊆ U := by
        intro c hc
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
        by_cases he : v = a
        · exact he.symm ▸ hda
        · rw [← allLists v (mem_erase.mpr ⟨he,hv⟩)]
          exact hd v hv
      have hc := card_le_card hsub
      rw [card_image_of_injOn hinj,hP] at hc
      omega
    obtain ⟨b,hb,hba⟩ := exists_mem_notMem_of_card_lt_card
      (by simp [hI] : ({a} : Finset V).card < I.card)
    have hba' : b ≠ a := by simpa using hba
    have hbP := hIP hb
    have hbU : d b ∈ U := by rw [← allLists b (mem_erase.mpr ⟨hba',hbP⟩)]; exact hd b hbP
    have hcolorU : color ∈ U := mem_insert_self _ _
    let f := Equiv.swap (d b) color
    have fa : f (d a) = d a :=
      Equiv.swap_apply_of_ne_of_ne (fun he => da (he.symm ▸ hbU)) (fun he => da (he.symm ▸ hcolorU))
    have fb : f (d b) = color := Equiv.swap_apply_left _ _
    refine ⟨f ∘ d, ?_, (fun u hu v hv he => hinj hu hv (f.injective he)),
      mem_image.mpr ⟨b,hb,fb⟩⟩
    intro v hv
    by_cases he : v = a
    · subst v
      simpa only [Function.comp_apply,fa] using hd a haP
    · have hl := allLists v (mem_erase.mpr ⟨he,hv⟩)
      have hmem := hd v hv
      rw [hl] at hmem ⊢
      change f (d v) ∈ U
      by_cases h1 : d v = d b
      · rwa [h1,fb]
      by_cases h2 : d v = color
      · rw [h2,Equiv.swap_apply_right]
        exact hbU
      rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]

end BK

namespace BK

open Finset
open scoped BigOperators Classical

variable {α : Type} [DecidableEq α]

private lemma orderedPairCount (B C : Finset α) :
    B.card * (C.card-1) ≤ ((B ×ˢ C).filter fun w => w.1 ≠ w.2).card := by
  let D := (B ×ˢ C).filter fun w => w.1 = w.2
  have hInj : Set.InjOn Prod.fst (D : Set (α × α)) := by
    intro ⟨a,b⟩ ha ⟨c,d⟩ hc h
    obtain ⟨_,hab⟩ := mem_filter.mp ha
    obtain ⟨_,hcd⟩ := mem_filter.mp hc
    exact Prod.ext h (hab.symm.trans (h.trans hcd))
  have hSubset : D.image Prod.fst ⊆ B := by
    intro a ha
    obtain ⟨⟨b,c⟩,hv,rfl⟩ := mem_image.mp ha
    exact (mem_product.mp (mem_filter.mp hv).1).1
  have hD := card_le_card hSubset
  rw [card_image_of_injOn hInj] at hD
  have hSum := card_filter_add_card_filter_not
    (s := B ×ˢ C) (p := fun w : α × α => w.1 = w.2)
  rw [card_product] at hSum
  change D.card + ((B ×ˢ C).filter fun w => w.1 ≠ w.2).card = _ at hSum
  by_cases hC : 0 < C.card
  · have hc : C.card-1+1 = C.card := by omega
    have hh := congrArg (B.card * ·) hc
    rw [Nat.mul_add,Nat.mul_one] at hh
    omega
  · simp [show C.card-1 = 0 by omega]


private lemma chooseOrderedPair (D : Finset (Finset α)) (B C : Finset α)
    (hD : ∀ S ∈ D, S.card = 2) (h : 2 * D.card < B.card * (C.card-1)) :
    ∃ b ∈ B, ∃ c ∈ C, b ≠ c ∧ ({b,c} : Finset α) ∉ D := by
  let bad (S : Finset α) := (S ×ˢ S).filter fun w => w.1 ≠ w.2
  have hBad (S : Finset α) (hS : S ∈ D) : (bad S).card ≤ 2 := by
    obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (hD S hS)
    have hSub : bad {a,b} ⊆ {(a,b),(b,a)} := by
      intro ⟨u,v⟩ hv
      simp only [bad,mem_filter,mem_product,mem_insert,mem_singleton] at hv ⊢
      obtain ⟨⟨rfl | rfl,rfl | rfl⟩,hNe⟩ := hv <;> simp_all
    exact (card_le_card hSub).trans (by simp [hab])
  by_contra hn
  push Not at hn
  have cover : ((B ×ˢ C).filter fun w => w.1 ≠ w.2) ⊆ D.biUnion bad := by
    intro ⟨b,c⟩ hm
    simp only [mem_filter,mem_product] at hm
    exact mem_biUnion.mpr ⟨{b,c},hn b hm.1.1 c hm.1.2 hm.2,by simp [bad,hm.2]⟩
  have a := card_le_card cover
  have b := card_biUnion_le (s := D) (t := bad)
  have c := sum_le_sum (fun S hS => hBad S hS)
  simp only [sum_const,smul_eq_mul] at c
  have d := orderedPairCount B C
  omega

private lemma triangleFirst (A : Finset α) (F : Finset (Finset α))
    (hA : 5 ≤ A.card) (hSum : ∑ S ∈ F, S.card ≤ 9) :
    ∃ a ∈ A, (F.filter fun S => a ∈ S).card ≤ 1 := by
  by_contra hn
  push Not at hn
  have lower : ∑ a ∈ A, 2 ≤ ∑ a ∈ A, (F.filter fun S => a ∈ S).card :=
    sum_le_sum fun a ha => hn a ha
  have upper : ∑ a ∈ A, (F.filter fun S => a ∈ S).card ≤ ∑ S ∈ F, S.card := by
    simp_rw [card_filter, sum_comm (s := A) (t := F)]
    exact sum_le_sum fun S _ => by
      rw [← card_filter]
      exact card_le_card fun a ha => (mem_filter.mp ha).2
  simp only [sum_const,smul_eq_mul] at lower
  omega

/-- A triangle has a list coloring that omits at least one color from each forbidden set. -/
private lemma triangleAvoid (A B C : Finset α) (F : Finset (Finset α))
    (hA : 5 ≤ A.card) (hB : 5 ≤ B.card) (hC : 5 ≤ C.card)
    (hF : ∀ S ∈ F, 2 ≤ S.card) (hF4 : F.card ≤ 4)
    (hPairs : (F.filter fun S => S.card = 2).card ≤ 3)
    (hSum : ∑ S ∈ F, S.card ≤ 9) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ∀ S ∈ F, ¬ S ⊆ ({a,b,c} : Finset α) := by
  obtain ⟨a,ha,hFirst⟩ := triangleFirst A F hA hSum
  have firstUnique {S T : Finset α} (hS : S ∈ F) (hT : T ∈ F) (haS : a ∈ S) (haT : a ∈ T) :
      S = T := by
    have hSub : {S,T} ⊆ F.filter (a ∈ ·) := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact mem_filter.mpr ⟨hS,haS⟩
      · rw [mem_singleton.mp hu]
        exact mem_filter.mpr ⟨hT,haT⟩
    by_contra hne
    have hc := card_le_card hSub
    simp [hne] at hc
    omega
  by_cases hPair : ∃ S ∈ F, a ∈ S ∧ S.card = 2
  · obtain ⟨S,hSF,haS,hS2⟩ := hPair
    obtain ⟨u,hu⟩ : (S.erase a).Nonempty := by
      rw [← card_pos, card_erase_of_mem haS, hS2]
      decide
    have hua := (mem_erase.mp hu).1
    have S_eq : S = {a,u} := by
      symm
      apply eq_of_subset_of_card_le
      · intro i hi; simp only [mem_insert,mem_singleton] at hi; rcases hi with rfl | rfl; exact haS; exact (mem_erase.mp hu).2
      · simp [hS2,hua.symm]
    let D := (F.filter fun T => T.card = 2).erase S
    have hD : D.card ≤ 2 := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨hSF,hS2⟩)]
      omega
    have hB' : 3 ≤ ((B.erase a).erase u).card :=
      le_trans (by omega : 3 ≤ B.card - 1 - 1)
        (Nat.le_trans (Nat.sub_le_sub_right (pred_card_le_card_erase (s := B) (a := a)) 1) (pred_card_le_card_erase (s := B.erase a) (a := u)))
    have hC' : 3 ≤ ((C.erase a).erase u).card :=
      le_trans (by omega : 3 ≤ C.card - 1 - 1)
        (Nat.le_trans (Nat.sub_le_sub_right (pred_card_le_card_erase (s := C) (a := a)) 1) (pred_card_le_card_erase (s := C.erase a) (a := u)))
    obtain ⟨b,hb,c,hc,hbc,hnot⟩ := chooseOrderedPair D ((B.erase a).erase u) ((C.erase a).erase u)
      (fun _ hT => (mem_filter.mp (mem_erase.mp hT).2).2) (by
        have hLow := Nat.mul_le_mul hB' (show 2 ≤ ((C.erase a).erase u).card - 1 by omega)
        omega)
    have hb' := mem_erase.mp (mem_erase.mp hb).2
    have hc' := mem_erase.mp (mem_erase.mp hc).2
    refine ⟨a,ha,b,hb'.2,c,hc'.2,hb'.1.symm,hc'.1.symm,hbc, ?_⟩
    intro T hTF hSub
    by_cases haT : a ∈ T
    · have ht := firstUnique hTF hSF haT haS
      have hU := hSub (ht.symm ▸ S_eq.symm ▸ (by simp : u ∈ ({a,u} : Finset α)))
      simp [hua, (mem_erase.mp hb).1.symm, (mem_erase.mp hc).1.symm] at hU
    · have ht : T ⊆ {b,c} := by
        intro v hv
        simpa [show v ≠ a from fun e => haT (e ▸ hv)] using hSub hv
      have he : {b,c} = T := eq_of_subset_of_card_le ht (by have := hF T hTF; simp [hbc]; omega) |>.symm
      have hT2 : T.card = 2 := by rw [← he]; simp [hbc]
      exact hnot (he.symm ▸ mem_erase.mpr ⟨fun e => haT (e.symm ▸ haS),mem_filter.mpr ⟨hTF,hT2⟩⟩)
  · let D := (F.image fun S => S.erase a).filter fun S => S.card = 2
    have hD : D.card ≤ 4 := (card_filter_le _ _).trans (card_image_le.trans hF4)
    have hB' : 4 ≤ (B.erase a).card := (by omega : 4 ≤ B.card-1).trans (pred_card_le_card_erase (s := B) (a := a))
    have hC' : 4 ≤ (C.erase a).card := (by omega : 4 ≤ C.card-1).trans (pred_card_le_card_erase (s := C) (a := a))
    obtain ⟨b,hb,c,hc,hbc,hnot⟩ := chooseOrderedPair D (B.erase a) (C.erase a)
      (fun _ hT => (mem_filter.mp hT).2) (by
        have hLow := Nat.mul_le_mul hB' (show 3 ≤ (C.erase a).card - 1 by omega)
        omega)
    have hb' := mem_erase.mp hb
    have hc' := mem_erase.mp hc
    refine ⟨a,ha,b,hb'.2,c,hc'.2,hb'.1.symm,hc'.1.symm,hbc, ?_⟩
    intro S hSF hSub
    have hss : S.erase a ⊆ {b,c} := by
      intro v hv
      exact (mem_insert.mp (hSub (mem_erase.mp hv).2)).resolve_left (mem_erase.mp hv).1
    have hmin : 2 ≤ (S.erase a).card := by
      by_cases haS : a ∈ S
      · have hne : S.card ≠ 2 := fun h => hPair ⟨S,hSF,haS,h⟩
        have := hF S hSF
        rw [card_erase_of_mem haS]
        omega
      · rw [erase_eq_of_notMem haS]
        exact hF S hSF
    have he : S.erase a = {b,c} := eq_of_subset_of_card_le hss (by simpa [hbc])
    apply hnot
    exact mem_filter.mpr ⟨mem_image.mpr ⟨S,hSF,he⟩, by simp [hbc]⟩


private lemma triangle_lists {V : Type} [DecidableEq V] (T R : Finset V)
    (L : V → Finset α) (hT : T.card = 3) (hR : R.card = 4)
    (hLT : ∀ t ∈ T, 5 ≤ (L t).card) (hLR : ∀ r ∈ R, 2 ≤ (L r).card)
    (hChoice : (∃ r ∈ R, 3 ≤ (L r).card) ∨ (∃ u ∈ R, ∃ v ∈ R, u ≠ v ∧ L u = L v))
    (defaultColor : α) :
    ∃ d : V → α, (∀ t ∈ T, d t ∈ L t) ∧ Set.InjOn d T ∧
      ∀ r ∈ R, ∃ color ∈ L r, color ∉ T.image d := by
  classical
  have pairs (r : V) (hr : r ∈ R) : ∃ S ⊆ L r, S.card = 2 :=
    exists_subset_card_eq (hLR r hr)
  choose! E hE hE2 using pairs
  have families :
      ∃ F : Finset (Finset α), (∀ S ∈ F, 2 ≤ S.card) ∧ F.card ≤ 4 ∧
        (F.filter fun S => S.card = 2).card ≤ 3 ∧ (∑ S ∈ F, S.card ≤ 9) ∧
        ∀ r ∈ R, ∃ S ∈ F, S ⊆ L r := by
    rcases hChoice with ⟨r,hr,h3⟩ | ⟨u,hu,v,hv,huv,he⟩
    · obtain ⟨D,hD,hD3⟩ := exists_subset_card_eq h3
      let F := (R.erase r).image E
      have hF2 (S : Finset α) (hS : S ∈ F) : S.card = 2 := by
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
        exact hE2 x (erase_subset _ _ hx)
      have hF3 : F.card ≤ 3 := card_image_le.trans (by rw [card_erase_of_mem hr,hR])
      have hDn : D ∉ F := fun hh => by have := hF2 D hh; omega
      refine ⟨insert D F, ?_, ?_, ?_, ?_, ?_⟩
      · intro S hS
        rcases mem_insert.mp hS with rfl | hS
        · omega
        · rw [hF2 S hS]
      · rw [card_insert_of_notMem hDn]; omega
      · have hb : (insert D F).filter (fun S => S.card = 2) ⊆ F := by
          intro S hS
          obtain ⟨h1,h2⟩ := mem_filter.mp hS
          rcases mem_insert.mp h1 with rfl | hh
          · omega
          · exact hh
        exact (card_le_card hb).trans hF3
      · rw [sum_insert hDn, hD3, sum_congr rfl hF2, sum_const, smul_eq_mul]
        omega
      · intro x hx
        by_cases e : x = r
        · exact ⟨D,mem_insert_self _ _,e.symm ▸ hD⟩
        · exact ⟨E x,mem_insert_of_mem (mem_image.mpr ⟨x,mem_erase.mpr ⟨e,hx⟩,rfl⟩),hE x hx⟩
    · let F := (R.erase u).image E
      have hF2 (S : Finset α) (hS : S ∈ F) : S.card = 2 := by
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hS
        exact hE2 x (erase_subset _ _ hx)
      have hF3 : F.card ≤ 3 := card_image_le.trans (by rw [card_erase_of_mem hu,hR])
      refine ⟨F, fun S hS => (hF2 S hS).ge, hF3.trans (by decide),
        (card_filter_le _ _).trans hF3, ?_, ?_⟩
      · rw [sum_congr rfl hF2, sum_const, smul_eq_mul]
        omega
      · intro x hx
        by_cases e : x = u
        · exact ⟨E v,mem_image.mpr ⟨v,mem_erase.mpr ⟨huv.symm,hv⟩,rfl⟩,
            by rw [e,he]; exact hE v hv⟩
        · exact ⟨E x,mem_image.mpr ⟨x,mem_erase.mpr ⟨e,hx⟩,rfl⟩,hE x hx⟩
  obtain ⟨F,hF,hF4,hF3,hFsum,hFR⟩ := families
  obtain ⟨t,u,v,htu,htv,huv,rfl⟩ := card_eq_three.mp hT
  have ht : t ∈ ({t,u,v} : Finset V) := by simp
  have hu : u ∈ ({t,u,v} : Finset V) := by simp
  have hv : v ∈ ({t,u,v} : Finset V) := by simp
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,hAvoid⟩ :=
    triangleAvoid (L t) (L u) (L v) F (hLT t ht) (hLT u hu) (hLT v hv) hF hF4 hF3 hFsum
  let d := fun w => if w = t then a else if w = u then b else if w = v then c else defaultColor
  have dt : d t = a := by simp [d]
  have du : d u = b := by simp [d,htu.symm]
  have dv : d v = c := by simp [d,htv.symm,huv.symm]
  refine ⟨d, ?_, ?_, ?_⟩
  · intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · rwa [dt]
    · rwa [du]
    · rwa [dv]
  · intro w hw w' hw' hd
    simp only [mem_coe,mem_insert,mem_singleton] at hw hw'
    rcases hw with rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl <;>
      simp_all only [dt,du,dv,hab,hac,hbc,hab.symm,hac.symm,hbc.symm]
  · intro r hr
    obtain ⟨S,hSF,hS⟩ := hFR r hr
    obtain ⟨color,hcolor,hnot⟩ := not_subset.mp (hAvoid S hSF)
    exact ⟨color,hS hcolor, by simpa [image_insert,dt,du,dv] using hnot⟩


section Representatives

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

structure RepConfiguration (G : SimpleGraph V) [DecidableRel G.Adj] (T I K U Z : Finset V) : Prop where
  triangle : T.card = 3
  pairI : I.card = 2
  pairK : K.card = 2
  four : (U ∪ Z).card = 4
  someI : U.Nonempty
  someK : Z.Nonempty
  disjIK : Disjoint I K
  disjUZ : Disjoint U Z
  disjTP : Disjoint T (I ∪ K)
  disjTR : Disjoint T (U ∪ Z)
  disjPR : Disjoint (I ∪ K) (U ∪ Z)
  adjT : ∀ t ∈ T, nb G (T ∪ (I ∪ K) ∪ (U ∪ Z)) t = T.erase t ∪ (U ∪ Z)
  adjI : ∀ i ∈ I, nb G (T ∪ (I ∪ K) ∪ (U ∪ Z)) i = (I ∪ K).erase i ∪ U
  adjK : ∀ k ∈ K, nb G (T ∪ (I ∪ K) ∪ (U ∪ Z)) k = (I ∪ K).erase k ∪ Z
  adjU : ∀ u ∈ U, nb G (T ∪ (I ∪ K) ∪ (U ∪ Z)) u = T ∪ I
  adjZ : ∀ z ∈ Z, nb G (T ∪ (I ∪ K) ∪ (U ∪ Z)) z = T ∪ K

private lemma RepConfiguration.swap {T I K U Z : Finset V}
    (h : RepConfiguration G T I K U Z) : RepConfiguration G T K I Z U := by
  refine ⟨h.triangle,h.pairK,h.pairI,by rw [union_comm Z U,h.four],h.someK,h.someI,
    h.disjIK.symm,h.disjUZ.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rw [union_comm K I]
  all_goals try rw [union_comm Z U]
  exacts [h.disjTP,h.disjTR,h.disjPR,h.adjT,h.adjK,h.adjI,h.adjZ,h.adjU]

private lemma pair_prescription {I K : Finset V} (hI : I.card = 2) (hK : K.card = 2)
    (hd : Disjoint I K) {L : V → Finset (Fin 8)}
    (hLI : ∀ i ∈ I, 4 ≤ (L i).card) (hLK : ∀ k ∈ K, 3 ≤ (L k).card)
    {i : V} (hi : i ∈ I) {color : Fin 8} (hcolor : color ∈ L i) :
    ∃ d : V → Fin 8, (∀ v ∈ I ∪ K, d v ∈ L v) ∧ Set.InjOn d ((I ∪ K : Finset V) : Set V) ∧ d i = color := by
  let P := I ∪ K
  let M := fun u => (L u).erase color
  have hP : P.card = 4 := by rw [card_union_of_disjoint hd,hI,hK]
  have hiP : i ∈ P := mem_union_left _ hi
  obtain ⟨d,hL,hInj⟩ := hall (P.erase i) M 0 (by
    intro X hX
    by_cases h0 : X = ∅
    · simp [h0]
    by_cases hXI : ∃ u ∈ X, u ∈ I
    · obtain ⟨u,huX,huI⟩ := hXI
      have hA := card_le_card hX
      rw [card_erase_of_mem hiP,hP] at hA
      have hB := card_le_card (subset_biUnion_of_mem M huX)
      have hC := pred_card_le_card_erase (s := L u) (a := color)
      have hD := hLI u huI
      change ((L u).erase color).card ≤ _ at hB
      omega
    · have hXK : X ⊆ K := by
        intro u hu
        exact (mem_union.mp (mem_erase.mp (hX hu)).2).resolve_left (fun huI => hXI ⟨u,hu,huI⟩)
      obtain ⟨u,huX⟩ := nonempty_iff_ne_empty.mpr h0
      have hA := card_le_card hXK
      have hB := card_le_card (subset_biUnion_of_mem M huX)
      have hC := pred_card_le_card_erase (s := L u) (a := color)
      have hD := hLK u (hXK huX)
      change ((L u).erase color).card ≤ _ at hB
      omega)
  let d' := Function.update d i color
  have old {v : V} (hv : v ∈ P) (hne : v ≠ i) :
      d' v = d v ∧ d v ≠ color ∧ d v ∈ L v :=
    ⟨Function.update_of_ne hne _ _, mem_erase.mp (hL _ (mem_erase.mpr ⟨hne,hv⟩))⟩
  refine ⟨d', ?_, ?_, Function.update_self _ _ _⟩
  · intro v hv
    by_cases he : v = i
    · subst v; simpa [d'] using hcolor
    · obtain ⟨hv',_,hL'⟩ := old hv he
      rwa [hv']
  · intro v hv w hw he
    change v ∈ P at hv
    change w ∈ P at hw
    by_cases eV : v = i <;> by_cases eW : w = i
    · exact eV.trans eW.symm
    · subst v
      obtain ⟨hw',hwne,_⟩ := old hw eW
      rw [show d' i = color from Function.update_self _ _ _,hw'] at he
      exact (hwne he.symm).elim
    · subst w
      obtain ⟨hv',hvne,_⟩ := old hv eV
      rw [hv',show d' i = color from Function.update_self _ _ _] at he
      exact (hvne he).elim
    · obtain ⟨hv',_,_⟩ := old hv eV
      obtain ⟨hw',_,_⟩ := old hw eW
      rw [hv',hw'] at he
      exact hInj _ (mem_erase.mpr ⟨eV,hv⟩) _ (mem_erase.mpr ⟨eW,hw⟩) he

private lemma RepConfiguration.impossible_major {T I K U Z : Finset V}
    (h : RepConfiguration G T I K U Z) (hG : Host G) (hu2 : 2 ≤ U.card) : False := by
  classical
  let P := I ∪ K
  let R := U ∪ Z
  let W := T ∪ P ∪ R
  have adjT (t : V) (ht : t ∈ T) : nb G W t = T.erase t ∪ R := h.adjT t ht
  have adjI (i : V) (hi : i ∈ I) : nb G W i = P.erase i ∪ U := h.adjI i hi
  have adjK (k : V) (hk : k ∈ K) : nb G W k = P.erase k ∪ Z := h.adjK k hk
  have hR4 : R.card = 4 := h.four
  have hP4 : P.card = 4 := by rw [card_union_of_disjoint h.disjIK,h.pairI,h.pairK]
  have hiP : I ⊆ P := subset_union_left
  have hkP : K ⊆ P := subset_union_right
  have huR : U ⊆ R := subset_union_left
  have hzR : Z ⊆ R := subset_union_right
  have htW : T ⊆ W := subset_union_left.trans subset_union_left
  have hpW : P ⊆ W := subset_union_right.trans subset_union_left
  have hrW : R ⊆ W := subset_union_right
  have hW : 0 < W.card := by
    have ht := card_le_card htW
    have := h.triangle
    omega
  obtain ⟨c,hc⟩ := hG.col (univ \ W) (by simpa using hW)
  let L := lst G (univ \ W) c
  have hL (v : V) : (nb G W v).card ≤ (L v).card + 1 := hG.lst_ge W c v
  have hLT (t : V) (ht : t ∈ T) : 5 ≤ (L t).card := by
    have ht' := hL t
    rw [adjT t ht, card_union_of_disjoint (h.disjTR.mono_left (erase_subset _ _)),
      card_erase_of_mem ht,h.triangle,hR4] at ht'
    omega
  have hLI (i : V) (hi : i ∈ I) : 4 ≤ (L i).card := by
    have hi' := hL i
    rw [adjI i hi, card_union_of_disjoint (h.disjPR.mono (erase_subset _ _) huR),
      card_erase_of_mem (hiP hi),hP4] at hi'
    omega
  have hLK (k : V) (hk : k ∈ K) : 3 ≤ (L k).card := by
    have hk' := hL k
    rw [adjK k hk,card_union_of_disjoint (h.disjPR.mono (erase_subset _ _) hzR),
      card_erase_of_mem (hkP hk),hP4] at hk'
    have := card_pos.mpr h.someK
    omega
  let side (r : V) := if r ∈ U then I else K
  have hrNb (r : V) (hr : r ∈ R) : nb G W r = T ∪ side r := by
    rcases mem_union.mp hr with hu | hz
    · rw [show side r = I by simp [side,hu]]
      exact h.adjU r hu
    · have hn : r ∉ U := fun hu => disjoint_left.mp h.disjUZ hu hz
      rw [show side r = K by simp [side,hn]]
      exact h.adjZ r hz
  have sideP (r : V) : side r ⊆ P := by unfold side; split <;> assumption
  have side2 (r : V) : (side r).card = 2 := by unfold side; split <;> [exact h.pairI; exact h.pairK]
  have hLR (r : V) (hr : r ∈ R) : 4 ≤ (L r).card := by
    have hr' := hL r
    rw [hrNb r hr,card_union_of_disjoint (h.disjTP.mono_right (sideP r)),h.triangle,side2] at hr'
    omega
  obtain ⟨i,hi⟩ := card_pos.mp (by rw [h.pairI]; decide : 0 < I.card)
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < U.card)
  obtain ⟨v,hv,hvu⟩ := exists_mem_notMem_of_card_lt_card
    (by simp; omega : ({u} : Finset V).card < U.card)
  have huv : u ≠ v := fun e => hvu (by simp [e])
  let remain (d : V → Fin 8) (r : V) := L r \ (side r).image d
  have minus2 (d : V → Fin 8) (r : V) :
      (L r).card ≤ (remain d r).card + 2 := by
    have h₁ := card_sdiff_add_card_inter (L r) ((side r).image d)
    have h₂ := card_le_card (inter_subset_right (s₁ := L r) (s₂ := (side r).image d))
    have h₃ : ((side r).image d).card ≤ 2 := card_image_le.trans (side2 r).le
    change (remain d r).card + _ = _ at h₁
    omega
  have chooseP : ∃ d : V → Fin 8, (∀ w ∈ P, d w ∈ L w) ∧ Set.InjOn d P ∧
      ((∃ r ∈ R, 3 ≤ (remain d r).card) ∨
        (∃ r ∈ R, ∃ s ∈ R, r ≠ s ∧ remain d r = remain d s)) := by
    have any : ∃ d : V → Fin 8, (∀ w ∈ P, d w ∈ L w) ∧ Set.InjOn d P := by
      obtain ⟨color,hcolor⟩ := card_pos.mp (by have := hLI i hi; omega : 0 < (L i).card)
      obtain ⟨d,hd1,hd2,_⟩ := pair_prescription h.pairI h.pairK h.disjIK hLI hLK hi hcolor
      exact ⟨d,hd1,hd2⟩
    by_cases hl : ∃ r ∈ R, 5 ≤ (L r).card
    · obtain ⟨r,hr,hr5⟩ := hl
      obtain ⟨d,hd1,hd2⟩ := any
      exact ⟨d,hd1,hd2,Or.inl ⟨r,hr,by have := minus2 d r; omega⟩⟩
    push Not at hl
    by_cases he : L u = L v
    · obtain ⟨d,hd1,hd2⟩ := any
      exact ⟨d,hd1,hd2,Or.inr ⟨u,huR hu,v,huR hv,huv,by simp [remain,side,hu,hv,he]⟩⟩
    have hu4 : (L u).card = 4 := by have := hl u (huR hu); have := hLR u (huR hu); omega
    have hv4 : (L v).card = 4 := by have := hl v (huR hv); have := hLR v (huR hv); omega
    have hInter : ((L u) ∩ (L v)).card < 4 := by
      have hSub : (L u) ∩ (L v) ⊆ L u := inter_subset_left
      apply (card_lt_card (hSub.ssubset_of_ne ?_)).trans_le hu4.le
      intro eq
      apply he
      exact eq_of_subset_of_card_le (eq ▸ inter_subset_right) (by rw [hu4,hv4])
    obtain ⟨color,hcolor,houtside⟩ := exists_mem_notMem_of_card_lt_card
      (hInter.trans_le (hLI i hi))
    obtain ⟨d,hd1,hd2,hdi⟩ := pair_prescription h.pairI h.pairK h.disjIK hLI hLK hi hcolor
    have retain (r : V) (hr : r ∈ U) (hn : color ∉ L r) : 3 ≤ (remain d r).card := by
      have hmem : color ∈ (side r).image d := mem_image.mpr ⟨i,by simpa [side,hr] using hi,hdi⟩
      have hSub : L r ∩ (side r).image d ⊆ ((side r).image d).erase color := by
        intro η hη
        exact mem_erase.mpr ⟨fun e => hn (e ▸ (mem_inter.mp hη).1),(mem_inter.mp hη).2⟩
      have h₁ := card_le_card hSub
      rw [card_erase_of_mem hmem] at h₁
      have h₂ := card_sdiff_add_card_inter (L r) ((side r).image d)
      have h₃ : ((side r).image d).card ≤ 2 := card_image_le.trans (side2 r).le
      have h₄ := hLR r (huR hr)
      change (remain d r).card + _ = _ at h₂
      omega
    refine ⟨d,hd1,hd2,Or.inl ?_⟩
    by_cases hcu : color ∈ L u
    · exact ⟨v,huR hv,retain v hv (fun hcv => houtside (mem_inter.mpr ⟨hcu,hcv⟩))⟩
    · exact ⟨u,huR hu,retain u hu hcu⟩
  obtain ⟨dP,hdP,hIP,hChoice⟩ := chooseP
  let M (w : V) := if w ∈ T then L w else remain dP w
  have MR (r : V) (hr : r ∈ R) : M r = remain dP r := by
    simp [M,show r ∉ T from fun ht => disjoint_left.mp h.disjTR ht hr]
  have hChoice' : (∃ r ∈ R, 3 ≤ (M r).card) ∨ (∃ u ∈ R, ∃ v ∈ R, u ≠ v ∧ M u = M v) := by
    rcases hChoice with ⟨r,hr,h3⟩ | ⟨r,hr,s,hs,hne,he⟩
    · exact Or.inl ⟨r,hr,by rwa [MR r hr]⟩
    · exact Or.inr ⟨r,hr,s,hs,hne,by rwa [MR r hr,MR s hs]⟩
  obtain ⟨dT,hdT,hIT,hdR⟩ := triangle_lists T R M h.triangle hR4
    (fun t ht => by simpa [M,ht] using hLT t ht)
    (fun r hr => by rw [MR r hr]; have := hLR r hr; have := minus2 dP r; omega)
    hChoice' (0 : Fin 8)
  choose! dR hRmem hRnot using hdR
  let d (w : V) := if w ∈ P then dP w else if w ∈ T then dT w else dR w
  have onP (w : V) (hw : w ∈ P) : d w = dP w := by simp [d,hw]
  have onT (w : V) (hw : w ∈ T) : d w = dT w := by
    simp [d,hw,show w ∉ P from fun hwp => disjoint_left.mp h.disjTP hw hwp]
  have onR (w : V) (hw : w ∈ R) : d w = dR w := by
    simp [d,show w ∉ P from fun hwp => disjoint_left.mp h.disjPR hwp hw,
      show w ∉ T from fun hwt => disjoint_left.mp h.disjTR hwt hw]
  have pcRT (r t : V) (hr : r ∈ R) (ht : t ∈ T) : d r ≠ d t := by
    rw [onR r hr,onT t ht]
    intro he
    exact hRnot r hr (mem_image.mpr ⟨t,ht,he.symm⟩)
  have pcRP (r w : V) (hr : r ∈ R) (hw : w ∈ side r) : d r ≠ d w := by
    rw [onR r hr,onP w (sideP r hw)]
    have hm := hRmem r hr
    rw [MR r hr] at hm
    intro he
    exact (mem_sdiff.mp hm).2 (mem_image.mpr ⟨w,hw,he.symm⟩)
  apply hG.no_ext hc (d := d)
  · intro w hw v hv hwv
    have hn := mem_nb.mpr ⟨hv,hwv⟩
    simp only [W,R,P,mem_union] at hw
    rcases hw with ((ht | hi | hk) | hu | hz)
    · rw [adjT _ ht,mem_union] at hn
      rcases hn with hn | hr
      · rw [onT w ht,onT v (mem_erase.mp hn).2]
        exact fun he => hwv.ne (hIT ht (mem_erase.mp hn).2 he)
      · exact (pcRT v w hr ht).symm
    · rw [adjI _ hi,mem_union] at hn
      rcases hn with hn | hr
      · rw [onP w (hiP hi),onP v (mem_erase.mp hn).2]
        exact fun he => hwv.ne (hIP (hiP hi) (mem_erase.mp hn).2 he)
      · exact (pcRP v w (huR hr) (by simpa [side,hr] using hi)).symm
    · rw [adjK _ hk,mem_union] at hn
      rcases hn with hn | hr
      · rw [onP w (hkP hk),onP v (mem_erase.mp hn).2]
        exact fun he => hwv.ne (hIP (hkP hk) (mem_erase.mp hn).2 he)
      · have hnu : v ∉ U := fun hva => disjoint_left.mp h.disjUZ hva hr
        exact (pcRP v w (hzR hr) (by simpa [side,hnu] using hk)).symm
    · rw [hrNb w (huR hu),mem_union] at hn
      exact hn.elim (pcRT w v (huR hu)) (pcRP w v (huR hu))
    · rw [hrNb w (hzR hz),mem_union] at hn
      exact hn.elim (pcRT w v (hzR hz)) (pcRP w v (hzR hz))
  · intro w hw
    rcases mem_union.mp hw with hTP | hR
    · rcases mem_union.mp hTP with hT | hP
      · rw [onT w hT]
        simpa [M,hT] using hdT w hT
      · rw [onP w hP]
        exact hdP w hP
    · rw [onR w hR]
      have hm := hRmem w hR
      rw [MR w hR] at hm
      exact (mem_sdiff.mp hm).1

/-- Lemma 6.5. A host has no such triangle, four-clique and representatives. -/
theorem Host.l65 {T I K U Z : Finset V} (hG : Host G)
    (h : RepConfiguration G T I K U Z) : False := by
  by_cases hU : 2 ≤ U.card
  · exact h.impossible_major hG hU
  · have hadd := card_union_of_disjoint h.disjUZ
    rw [h.four] at hadd
    exact h.swap.impossible_major hG (by omega)

end Representatives
end BK

namespace BK

open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma packing_sep {A B : Finset V} {P Q : Finset (Finset V)}
    (hd : Disjoint A B) (ha : Anticomplete G A B)
    (hP : Packing G A P) (hQ : Packing G B Q) :
    Packing G (A ∪ B) (P ∪ Q) ∧ packValue G (A ∪ B) (P ∪ Q) =
      packValue G A P + packValue G B Q := by
  have blocks (C : Finset V) (hc : C ∈ P) (D : Finset V) (hD : D ∈ Q) :
      Disjoint C D := hd.mono (hP.inside C hc) (hQ.inside D hD)
  have hdPQ : Disjoint P Q := disjoint_left.mpr fun C hc hC => by
    obtain ⟨v,hv⟩ := card_pos.mp (by rw [(hP.blocks C hc).2]; decide : 0 < C.card)
    exact disjoint_left.mp (blocks C hc C hC) hv hv
  constructor
  · refine (BK.Packing.mk (fun C hc => (mem_union.mp hc).elim (hP.blocks C) (hQ.blocks C)) (
      fun C hc => (mem_union.mp hc).elim (fun hC => (hP.inside C hC).trans subset_union_left)
        (fun hC => (hQ.inside C hC).trans subset_union_right)) (?_))
    intro C hc D hD hne
    rcases mem_union.mp hc with hc | hc <;> rcases mem_union.mp hD with hD | hD
    · exact hP.disjoint C hc D hD hne
    · exact blocks C hc D hD
    · exact (blocks D hD C hc).symm
    · exact hQ.disjoint C hc D hD hne
  · have he : unpacked (A ∪ B) (P ∪ Q) = unpacked A P ∪ unpacked B Q := by
      ext v
      simp only [unpacked,mem_sdiff,mem_union]
      have hc : v ∈ covered (P ∪ Q) ↔ v ∈ covered P ∨ v ∈ covered Q := by
        simp only [mem_covered,mem_union]
        constructor
        · rintro ⟨C,hC | hC,hv⟩
          · exact Or.inl ⟨C,hC,hv⟩
          · exact Or.inr ⟨C,hC,hv⟩
        · rintro (⟨C,hC,hv⟩ | ⟨C,hC,hv⟩)
          · exact ⟨C,Or.inl hC,hv⟩
          · exact ⟨C,Or.inr hC,hv⟩
      rw [hc]
      have h₁ (hv : v ∈ A) (hv' : v ∈ covered Q) : False :=
        disjoint_left.mp hd hv (hQ.covered_subset hv')
      have h₂ (hv : v ∈ B) (hv' : v ∈ covered P) : False :=
        disjoint_left.mp hd (hP.covered_subset hv') hv
      tauto
    unfold packValue
    rw [he,edgeCount_union_of_anticomplete
      (hd.mono (show unpacked A P ⊆ A from sdiff_subset) (show unpacked B Q ⊆ B from sdiff_subset))
      (ha.mono sdiff_subset sdiff_subset),card_union_of_disjoint hdPQ]
    omega

private lemma red_sep {A B : Finset V} (hd : Disjoint A B) (ha : Anticomplete G A B) :
    red G (A ∪ B) = red G A ∪ red G B := by
  have haα := alpha_union_of_anticomplete hd ha
  have hp := packing_sep hd ha (red_packing (G := G) A) (red_packing (G := G) B)
  have hEq : packValue G (A ∪ B) (red G A ∪ red G B) = alpha G (A ∪ B) :=
    hp.2.trans (by rw [red_maximizes,red_maximizes,haα])
  have hSub := (feasible_of_maximizing hp.1 hEq).subset_red
  let R := red G (A ∪ B)
  let P := R.filter fun C => C ⊆ A
  let Q := R.filter fun C => C ⊆ B
  have hR := red_packing (G := G) (A ∪ B)
  have hRP : Packing G A P := (BK.Packing.mk ((hR.sub (filter_subset _ _)).blocks) (
    fun _ hC => (mem_filter.mp hC).2) ((hR.sub (filter_subset _ _)).disjoint))
  have hRQ : Packing G B Q := (BK.Packing.mk ((hR.sub (filter_subset _ _)).blocks) (
    fun _ hC => (mem_filter.mp hC).2) ((hR.sub (filter_subset _ _)).disjoint))
  have hSplit : R = P ∪ Q := by
    apply Subset.antisymm _ (union_subset (filter_subset _ _) (filter_subset _ _))
    intro C hC
    by_cases hCA : C ⊆ A
    · exact mem_union_left _ (mem_filter.mpr ⟨hC,hCA⟩)
    · obtain ⟨v,hv,hvN⟩ := not_subset.mp hCA
      have hvB := (mem_union.mp (hR.inside C hC hv)).resolve_left hvN
      apply mem_union_right _
      refine mem_filter.mpr ⟨hC,fun u hu => (mem_union.mp (hR.inside C hC hu)).resolve_left ?_⟩
      intro huA
      exact ha u huA v hvB ((hR.blocks C hC).1 u hu v hv
        (fun h => disjoint_left.mp hd huA (h.symm ▸ hvB)))
  have he : packValue G A P + packValue G B Q = alpha G A + alpha G B := by
    rw [← (packing_sep hd ha hRP hRQ).2, ← hSplit, red_maximizes, haα]
  have hA := packValue_le_alpha hRP
  have hB := packValue_le_alpha hRQ
  have hmA : packValue G A P = alpha G A := by omega
  have hmB : packValue G B Q = alpha G B := by omega
  apply Subset.antisymm _ hSub
  change R ⊆ _
  rw [hSplit]
  exact union_subset_union (feasible_of_maximizing hRP hmA).subset_red
    (feasible_of_maximizing hRQ hmB).subset_red

private lemma O5Copy.mapEdges {S : Finset V} (h : O5Copy G S) (X : Finset (Fin 9)) :
    inducedEdges G (X.map (BK.O5Copy.vertices h)) = (inducedEdges o5Graph X).map (BK.O5Copy.vertices h).sym2Map := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    constructor
    · intro he
      obtain ⟨ha,hu,hv⟩ := mem_inducedEdges.mp he
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
      exact mem_map.mpr ⟨s(i,j),mem_inducedEdges.mpr ⟨((BK.O5Copy.adj h) _ _).mp ha,hi,hj⟩,rfl⟩
    · intro he
      obtain ⟨e,he,heq⟩ := mem_map.mp he
      rw [← heq]
      induction e using Sym2.inductionOn with
      | _ i j =>
        obtain ⟨ha,hi,hj⟩ := mem_inducedEdges.mp he
        exact mem_inducedEdges.mpr ⟨((BK.O5Copy.adj h) _ _).mpr ha,mem_map.mpr ⟨i,hi,rfl⟩,
          mem_map.mpr ⟨j,hj,rfl⟩⟩

private lemma O5Copy.mapPackValue {S : Finset V} (h : O5Copy G S)
    (Y : Finset (Fin 9)) (P : Finset (Finset (Fin 9))) :
    packValue G (Y.map (BK.O5Copy.vertices h)) (P.map (mapEmbedding (BK.O5Copy.vertices h)).toEmbedding) =
      packValue o5Graph Y P := by
  have hCov : covered (P.map (mapEmbedding (BK.O5Copy.vertices h)).toEmbedding) = (covered P).map (BK.O5Copy.vertices h) := by
    ext v
    simp only [mem_covered,mem_map]
    constructor
    · rintro ⟨B,⟨C,hC,rfl⟩,hB⟩
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hB
      exact ⟨i,⟨C,hC,hi⟩,rfl⟩
    · rintro ⟨i,⟨C,hC,hi⟩,rfl⟩
      exact ⟨C.map h.verts,⟨C,hC,rfl⟩,mem_map.mpr ⟨i,hi,rfl⟩⟩
  simp only [packValue,unpacked,hCov,← Finset.map_sdiff,edgeCount,h.mapEdges,card_map]

def o5LeftRemnant (i : Fin 9) : Finset (Fin 9) := ({0,1,2,3,4} : Finset (Fin 9)).erase i

def o5RightRemnant : Finset (Fin 9) := {5,6,7,8}

private lemma remnantCheck :
    ∀ i : Fin 9, i.val < 2 →
      o5LeftRemnant i ∪ o5RightRemnant = univ.erase i ∧
      Disjoint (o5LeftRemnant i) o5RightRemnant ∧
      Pack o5Graph (o5LeftRemnant i) ∧ Pack o5Graph o5RightRemnant ∧
      packValue o5Graph (univ.erase i) ∅ ≤
        packValue o5Graph (univ.erase i) {o5LeftRemnant i,o5RightRemnant} ∧
      packValue o5Graph (univ.erase i) {o5LeftRemnant i} ≤
        packValue o5Graph (univ.erase i) {o5LeftRemnant i,o5RightRemnant} ∧
      packValue o5Graph (univ.erase i) {o5RightRemnant} ≤
        packValue o5Graph (univ.erase i) {o5LeftRemnant i,o5RightRemnant} := by
  intro i hi
  have hi' : i = 0 ∨ i = 1 := by
    have h01 : i.val = 0 ∨ i.val = 1 := by omega
    exact h01.imp Fin.ext Fin.ext
  rcases hi' with rfl | rfl
  all_goals refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first
    | (apply Finset.ext; decide +kernel)
    | (apply disjoint_left.mpr; decide +kernel)
    | (unfold Pack Clq; decide +kernel)
    | decide +kernel

private lemma O5Copy.red_erase {S : Finset V} (h : O5Copy G S) (i : Fin 9) (hi : i.val < 2) :
    red G (S.erase ((BK.O5Copy.vertices h) i)) =
      {(o5LeftRemnant i).map (BK.O5Copy.vertices h),o5RightRemnant.map (BK.O5Copy.vertices h)} := by
  obtain ⟨hr,hd,hPL,hPR,h0,h1,h2⟩ := remnantCheck i hi
  let L := (o5LeftRemnant i).map (BK.O5Copy.vertices h)
  let R := o5RightRemnant.map h.verts
  let W := S.erase (h.verts i)
  let P := ({L,R} : Finset (Finset V))
  have hW : W = (univ.erase i).map h.verts := by
    unfold W
    exact (congrArg (fun X : Finset V => X.erase (h.verts i)) h.setEq).symm.trans
      (map_erase _ _ _).symm
  have hUnion : L ∪ R = W := by rw [hW,← hr,map_union]
  have hDisj : Disjoint L R := (disjoint_map _).mpr hd
  have mapPack (U : Finset (Fin 9)) (hU : Pack o5Graph U) : Pack G (U.map h.verts) := by
    refine ⟨?_, by rw [card_map,hU.2]⟩
    intro u hu v hv hne
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hv
    exact (h.adjSpec a b).mpr (hU.1 _ ha _ hb (fun he => hne (congrArg h.verts he)))
  have pl := mapPack (o5LeftRemnant i) hPL
  have pr := mapPack o5RightRemnant hPR
  have pack : Packing G W P := by
    refine BK.Packing.mk ?_ ?_ ?_
    · intro C hc
      rcases mem_insert.mp hc with rfl | hc
      · exact pl
      · rwa [mem_singleton.mp hc]
    · intro C hc
      rw [← hUnion]
      rcases mem_insert.mp hc with rfl | hc
      · exact subset_union_left
      · rw [mem_singleton.mp hc]; exact subset_union_right
    · intro C hc D hD hne
      simp only [P,mem_insert,mem_singleton] at hc hD
      rcases hc with rfl | rfl <;> rcases hD with rfl | rfl
      · exact (hne rfl).elim
      · exact hDisj
      · exact hDisj.symm
      · exact (hne rfl).elim
  have pv (T : Finset (Finset (Fin 9))) :
      packValue G W (T.map (mapEmbedding h.verts).toEmbedding) =
        packValue o5Graph (univ.erase i) T := hW.symm ▸ h.mapPackValue (univ.erase i) T
  have hpv : packValue G W P =
      packValue o5Graph (univ.erase i) {o5LeftRemnant i,o5RightRemnant} := by
    simpa [map_insert,map_singleton,P,L,R] using pv {o5LeftRemnant i,o5RightRemnant}
  have feasible : Feasible G W P := by
    refine ⟨pack,?_⟩
    intro T hTP
    by_cases hl : L ∈ T <;> by_cases hr : R ∈ T
    · have he : T = P := Subset.antisymm hTP (by simp [P,insert_subset_iff,hl,hr])
      rw [he]
    · have he : T = {L} := by
        ext C
        have hsub := hTP (x := C)
        simp only [P,mem_insert,mem_singleton] at hsub ⊢
        aesop
      rw [he,hpv]
      simpa [L] using (pv {o5LeftRemnant i}).le.trans h1
    · have he : T = {R} := by
        ext C
        have hsub := hTP (x := C)
        simp only [P,mem_insert,mem_singleton] at hsub ⊢
        aesop
      rw [he,hpv]
      simpa [R] using (pv {o5RightRemnant}).le.trans h2
    · have he : T = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro C hc
        rcases mem_insert.mp (hTP hc) with rfl | he
        · exact hl hc
        · exact hr (mem_singleton.mp he ▸ hc)
      rw [he,hpv]
      simpa using (pv ∅).le.trans h0
  have hSub := feasible.subset_red
  apply Subset.antisymm _ hSub
  intro C hC
  by_contra hNC
  have hRed := red_packing (G := G) W
  obtain ⟨v,hv⟩ := card_pos.mp (by rw [(hRed.blocks C hC).2]; decide : 0 < C.card)
  have hvW := hRed.inside C hC hv
  rw [← hUnion] at hvW
  rcases mem_union.mp hvW with hvL | hvR
  · exact disjoint_left.mp (hRed.disjoint _ hC _ (hSub (mem_insert_self _ _))
      (fun e => hNC (e.symm ▸ mem_insert_self _ _))) hv hvL
  · have hm : R ∈ P := mem_insert_of_mem (mem_singleton_self _)
    exact disjoint_left.mp (hRed.disjoint _ hC _ (hSub hm)
      (fun e => hNC (e.symm ▸ hm))) hv hvR


lemma l66_of_isolated {Y S : Finset V} (h : IsolatedO5 G Y S)
    (e : O5Copy G S) (i : Fin 9) (hi : i.val < 2) :
    red G (Y.erase ((BK.O5Copy.vertices e) i)) =
      red G Y ∪ {(o5LeftRemnant i).map (BK.O5Copy.vertices e),o5RightRemnant.map (BK.O5Copy.vertices e)} := by
  have hx := h.1 (e.mem i)
  rw [l66_preserve hx]
  let W := ordinary G Y
  let R := W \ S
  let D := S.erase (e.verts i)
  have dR : Disjoint D R := disjoint_left.mpr (fun _ hd hr => (mem_sdiff.mp hr).2 (mem_of_mem_erase hd))
  have hanti : Anticomplete G S R := h.2.2
  have he : W.erase (e.verts i) = D ∪ R := by
    ext v
    simp only [D,R,mem_erase,mem_union,mem_sdiff]
    have hv : v ∈ S → v ∈ W := fun hv => h.1 hv
    have hv' : v = e.verts i → v ∈ S := fun hh => hh.symm ▸ e.mem i
    tauto
  have noRed : red G R = ∅ := by
    by_contra hn
    have nonempty := nonempty_iff_ne_empty.mpr hn
    have pack := (red_packing (G := G) R).mono_set (show R ⊆ W from sdiff_subset)
    have hlt := ordinary_strict pack nonempty
    have hc : Disjoint S R := disjoint_left.mpr fun _ hv hv' => (mem_sdiff.mp hv').2 hv
    have hEmpty : Packing G S ∅ := by
      refine BK.Packing.mk ?_ ?_ ?_ <;> simp
    have hunion : S ∪ R = W := by
      ext v
      simp only [R,mem_union,mem_sdiff]
      have hh : v ∈ S → v ∈ W := fun hv => h.1 hv
      tauto
    have hv := (packing_sep hc hanti hEmpty (red_packing (G := G) R)).2
    have hedges := edgeCount_union_of_anticomplete hc hanti
    rw [hunion,empty_union,red_maximizes] at hv
    rw [hunion] at hedges
    have hf : packValue G S ∅ = edgeCount G S := by simp [packValue,unpacked,covered]
    rw [hf] at hv
    have ha := packValue_le_alpha (G := G) (P := ∅) (Y := R) (by
      refine BK.Packing.mk ?_ ?_ ?_ <;> simp)
    have hr : packValue G R ∅ = edgeCount G R := by simp [packValue,unpacked,covered]
    rw [hr] at ha
    change packValue G W (red G R) < edgeCount G W at hlt
    omega
  rw [he,red_sep dR (hanti.mono (erase_subset _ _) Subset.rfl),noRed,union_empty,e.red_erase i hi]


/-- Deletion of a high of an isolated copy cannot create another isolated copy. -/
lemma l66_no_new_of_isolated {Y S : Finset V} (h : IsolatedO5 G Y S)
    (e : O5Copy G S) (i : Fin 9) (hi : i.val < 2) {C : Finset V}
    (hC : IsolatedO5 G (Y.erase ((BK.O5Copy.vertices e) i)) C) : IsolatedO5 G Y C := by
  have hr := l66_of_isolated h e i hi
  let L := (o5LeftRemnant i).map (BK.O5Copy.vertices e)
  let R := o5RightRemnant.map e.verts
  have hLR : L ∪ R = S.erase (e.verts i) := by
    change (o5LeftRemnant i).map e.verts ∪ o5RightRemnant.map e.verts = _
    rw [← map_union, (remnantCheck i hi).1, map_erase]
    exact congrArg (fun X : Finset V => X.erase (e.verts i)) e.setEq
  have hOrd : ordinary G (Y.erase (e.verts i)) = ordinary G Y \ S := by
    ext v
    have hm : v ∈ covered ({L,R} : Finset (Finset V)) ↔ v ∈ L ∪ R := by
      simp [covered]
    have ha : v ∈ covered (red G Y ∪ {L,R}) ↔ v ∈ covered (red G Y) ∨ v ∈ L ∪ R := by
      rw [← hm]
      simp only [mem_covered,mem_union]
      constructor
      · rintro ⟨B,hB | hB,hv⟩
        · exact Or.inl ⟨B,hB,hv⟩
        · exact Or.inr ⟨B,hB,hv⟩
      · rintro (⟨B,hB,hv⟩ | ⟨B,hB,hv⟩)
        · exact ⟨B,Or.inl hB,hv⟩
        · exact ⟨B,Or.inr hB,hv⟩
    rw [hLR] at ha
    have ht : v = e.verts i → v ∈ S := fun hv => hv.symm ▸ e.mem i
    change v ∈ (Y.erase (e.verts i) \ covered (red G (Y.erase (e.verts i)))) ↔
      v ∈ (Y \ covered (red G Y)) \ S
    change red G (Y.erase (e.verts i)) = red G Y ∪ {L,R} at hr
    rw [hr]
    simp only [mem_sdiff,mem_erase,ha]
    exact ⟨fun ⟨⟨hne,hY⟩,hn⟩ => ⟨⟨hY,fun hp => hn (.inl hp)⟩,
      fun hS => hn (.inr ⟨hne,hS⟩)⟩, fun ⟨⟨hY,hpc⟩,hnS⟩ =>
      ⟨⟨fun he => hnS (ht he),hY⟩,fun he => he.elim hpc (fun hp => hnS hp.2)⟩⟩
  obtain ⟨h1,h2,h3⟩ := hC
  rw [hOrd] at h1 h3
  refine ⟨h1.trans sdiff_subset,h2,?_⟩
  intro u hu v hv huv
  obtain ⟨hvY,hvC⟩ := mem_sdiff.mp hv
  by_cases hvS : v ∈ S
  · exact h.2.2 v hvS u (h1 hu) huv.symm
  · exact h3 u hu v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hvY,hvS⟩,hvC⟩) huv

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

/-- Join a coloring of the exterior to a compatible list coloring. -/
private lemma joinLists {U P : Finset V} {c d : V → Fin 8}
    (hc : PC G (U \ P) c) (hd : PC G P d)
    (hl : ∀ v ∈ P, d v ∈ lst G (U \ P) c v) :
    ∃ e : V → Fin 8, PC G (U ∪ P) e ∧
      (∀ v ∈ U \ P, e v = c v) ∧ ∀ v ∈ P, e v = d v := by
  let e := fun v => if v ∈ P then d v else c v
  refine ⟨e, ?_, fun v hv => if_neg (mem_sdiff.mp hv).2, fun v hv => if_pos hv⟩
  intro u hu v hv huv
  have out {w : V} (hw : w ∈ U ∪ P) (hn : w ∉ P) : w ∈ U \ P :=
    mem_sdiff.mpr ⟨(mem_union.mp hw).resolve_right hn, hn⟩
  by_cases hp : u ∈ P <;> by_cases hq : v ∈ P
  · simpa [e, hp, hq] using hd u hp v hq huv
  · simpa [e, hp, hq] using ((mem_lst.mp (hl u hp)) v (out hv hq) huv).symm
  · simpa [e, hp, hq] using (mem_lst.mp (hl v hq)) u (out hu hp) huv.symm
  · simpa [e, hp, hq] using hc u (out hu hp) v (out hv hq) huv

private lemma clqLists {P : Finset V} (hP : Clq G P) (L : V → Finset (Fin 8))
    (hsmall : ∀ v ∈ P, P.card - 1 ≤ (L v).card)
    (hunion : P.card ≤ (P.biUnion L).card) :
    ∃ d : V → Fin 8, PC G P d ∧ ∀ v ∈ P, d v ∈ L v := by
  obtain ⟨d, hd, hi⟩ := hall P L 0 (by
    intro A hA
    by_cases he : A = P
    · simpa [he] using hunion
    by_cases hn : A.Nonempty
    · obtain ⟨v, hv⟩ := hn
      have hlt := card_lt_card (ssubset_of_subset_of_ne hA he)
      exact (show A.card ≤ P.card - 1 by omega).trans
        ((hsmall v (hA hv)).trans (card_le_card (subset_biUnion_of_mem L hv)))
    · simp [not_nonempty_iff_eq_empty.mp hn])
  exact ⟨d, fun u hu v hv huv he => huv.ne (hi u hu v hv he), hd⟩

private lemma fiveLists {F T : Finset V} (hF : Five G F) (hT : T ⊆ F)
    (ht : T.card = 3) (L : V → Finset (Fin 8))
    (h3 : ∀ v ∈ F, 3 ≤ (L v).card) (h4 : ∀ v ∈ T, 4 ≤ (L v).card)
    (h5 : 5 ≤ (F.biUnion L).card) :
    ∃ d : V → Fin 8, PC G F d ∧ ∀ v ∈ F, d v ∈ L v := by
  obtain ⟨d, hd, hi⟩ := hall F L 0 (by
    intro A hA
    have hle := card_le_card hA
    rw [hF.2] at hle
    by_cases hA5 : A.card = 5
    · rw [eq_of_subset_of_card_le hA (by rw [hA5, hF.2]), hF.2]; exact h5
    by_cases hA4 : A.card = 4
    · have hc := card_union_add_card_inter A T
      have hu := card_le_card (union_subset hA hT)
      rw [hF.2] at hu
      obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (A ∩ T).card by omega)
      exact (hA4 ▸ h4 v (mem_inter.mp hv).2).trans
        (card_le_card (subset_biUnion_of_mem L (mem_inter.mp hv).1))
    by_cases hn : A.Nonempty
    · obtain ⟨v, hv⟩ := hn
      exact (show A.card ≤ 3 by omega).trans
        ((h3 v (hA hv)).trans (card_le_card (subset_biUnion_of_mem L hv)))
    · simp [not_nonempty_iff_eq_empty.mp hn])
  exact ⟨d, fun u hu v hv huv he => huv.ne (hi u hu v hv he), hd⟩

private lemma lst_ge_of_contacts (hG : Host G) {A U : Finset V} {v : V}
    (hA : A ⊆ univ \ U) (c : V → Fin 8) :
    (nb G A v).card ≤ (lst G U c v).card + 1 := by
  have h := hG.lst_ge (univ \ U) c v
  have he : univ \ (univ \ U) = U := by ext w; simp
  rw [he] at h
  exact (card_le_card (nb_mono hA v)).trans h

private lemma listAgreement {U : Finset V} {c d : V → Fin 8} {v : V}
    (he : ∀ w ∈ nb G U v, c w = d w) : lst G U c v = lst G U d v := by
  ext k
  simp only [mem_lst]
  exact ⟨fun h w hw hv => he w (mem_nb.mpr ⟨hw,hv⟩) ▸ h w hw hv,
    fun h w hw hv => (he w (mem_nb.mpr ⟨hw,hv⟩)).symm ▸ h w hw hv⟩


private structure ExposureShape (G : SimpleGraph V) [DecidableRel G.Adj]
    (T I P R : Finset V) (x y z : V) : Prop where
  t3 : T.card = 3
  i2 : I.card = 2
  p4 : P.card = 4
  r3 : R.card = 3
  fx : x ∉ T
  fy : y ∉ insert x T
  fz : z ∉ insert y (insert x T)
  ip : I ⊆ P
  pOut : Disjoint P (insert z (insert y (insert x T)))
  rOut : Disjoint R (P ∪ insert z (insert y (insert x T)))
  fcl : Clq G (insert y (insert x T))
  qcl : Clq G (insert x (insert y R))
  pcl : Clq G P
  xOut : nb G (univ \ insert z (insert y (insert x T))) x = R ∪ I
  zT : nb G (insert y (insert x T)) z = T
  zP : ∀ v ∈ P \ I, G.Adj z v
  tP : ∀ t ∈ T, ∀ v ∈ P, ¬ G.Adj t v

namespace ExposureShape

variable {T I P R : Finset V} {x y z : V}

private lemma exterior (hG : Host G) (h : ExposureShape G T I P R x y z)
    {c : V → Fin 8} (hc : PC G (univ.erase z) c) :
    let H := univ \ insert z (insert y (insert x T))
    (nb G H y).image c = (R ∪ I).image c ∧ ((R ∪ I).image c).card = 5 := by
  have hx : x ∈ insert y (insert x T) := mem_insert_of_mem (mem_insert_self _ _)
  have hy : y ∈ insert y (insert x T) := mem_insert_self _ _
  have hF : Five G (insert y (insert x T)) :=
    ⟨h.fcl, by rw [card_insert_of_notMem h.fy, card_insert_of_notMem h.fx, h.t3]⟩
  have hzx : ¬ G.Adj z x := fun he => h.fx (h.zT ▸ mem_nb.mpr ⟨hx, he⟩)
  have hzy : ¬ G.Adj z y := fun he =>
    h.fy (mem_insert_of_mem (h.zT ▸ mem_nb.mpr ⟨hy, he⟩))
  have hsub : T ⊆ insert y (insert x T) :=
    fun _ hv => mem_insert_of_mem (mem_insert_of_mem hv)
  have hcard := card_sdiff_add_card_eq_card hsub
  rw [hF.2, h.t3] at hcard
  have he := hG.l64_equal_exterior_colors hF h.fz hx hy hzx hzy
    (by rw [h.zT, h.t3]) (by rw [h.zT]; omega) hc
  dsimp only at he ⊢
  rw [h.xOut] at he
  exact ⟨he.1.symm, he.2⟩


private lemma five (h : ExposureShape G T I P R x y z) :
    Five G (insert y (insert x T)) :=
  ⟨h.fcl, by rw [card_insert_of_notMem h.fy, card_insert_of_notMem h.fx, h.t3]⟩

private lemma tsub : T ⊆ insert y (insert x T) :=
  fun _ hv => mem_insert_of_mem (mem_insert_of_mem hv)

private lemma psub (h : ExposureShape G T I P R x y z) :
    P ⊆ univ \ insert z (insert y (insert x T)) :=
  fun _ hv => mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp h.pOut hv⟩

private lemma rsub (h : ExposureShape G T I P R x y z) :
    R ⊆ (univ \ insert z (insert y (insert x T))) \ P := by
  intro v hv
  have hh := disjoint_left.mp h.rOut hv
  exact mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨mem_univ _, fun hm => hh (mem_union_right _ hm)⟩,
      fun hvp => hh (mem_union_left _ hvp)⟩

private lemma fLists (hG : Host G) (h : ExposureShape G T I P R x y z)
    (c : V → Fin 8) :
    let F := insert y (insert x T)
    let H := univ \ insert z F
    (∀ v ∈ F, 3 ≤ (lst G H c v).card) ∧ ∀ v ∈ T, 4 ≤ (lst G H c v).card := by
  intro F H
  have hsub : F ⊆ univ \ H := by
    intro v hv
    exact mem_sdiff.mpr ⟨mem_univ _,fun hn => (mem_sdiff.mp hn).2 (mem_insert_of_mem hv)⟩
  constructor
  · intro v hv
    have hg := lst_ge_of_contacts hG hsub c (v := v)
    rw [nb_clq_card h.fcl hv, h.five.2] at hg
    omega
  · intro v hv
    have hsub' : insert z F ⊆ univ \ H := by
      intro w hw
      exact mem_sdiff.mpr ⟨mem_univ _, fun hn => (mem_sdiff.mp hn).2 hw⟩
    have hvF := tsub (x := x) (y := y) hv
    have hzv : G.Adj v z := (mem_nb.mp (h.zT.symm ▸ hv : v ∈ nb G F z)).2.symm
    have he : nb G (insert z F) v = insert z (nb G F v) := by
      ext u
      simp only [mem_nb, mem_insert]
      constructor
      · rintro ⟨rfl | hu, ha⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hu,ha⟩
      · rintro (rfl | ⟨hu,ha⟩)
        · exact ⟨Or.inl rfl,hzv⟩
        · exact ⟨Or.inr hu,ha⟩
    have hg := lst_ge_of_contacts hG hsub' c (v := v)
    rw [he,card_insert_of_notMem (fun hz => h.fz (mem_nb.mp hz).1),
      nb_clq_card h.fcl hvF,h.five.2] at hg
    omega

private lemma pLists (hG : Host G) (h : ExposureShape G T I P R x y z)
    {U : Finset V} (hU : U ⊆ (univ \ insert z (insert y (insert x T))) \ P)
    (c : V → Fin 8) :
    (∀ v ∈ P, 3 ≤ (lst G U c v).card) ∧
      (∀ v ∈ I, G.Adj y v → 4 ≤ (lst G U c v).card) := by
  let F := insert y (insert x T)
  let W := P ∪ insert z F
  have hW : W ⊆ univ \ U := by
    intro v hv
    exact mem_sdiff.mpr ⟨mem_univ _, fun hn => by
      rcases mem_union.mp hv with hp | hf
      · exact (mem_sdiff.mp (hU hn)).2 hp
      · exact (mem_sdiff.mp (mem_sdiff.mp (hU hn)).1).2 hf⟩
  have out (u : V) (hu : u ∈ insert z F) : u ∉ P :=
    fun hp => disjoint_left.mp h.pOut hp hu
  have hxF : x ∈ F := mem_insert_of_mem (mem_insert_self _ _)
  have hxZ : x ∈ insert z F := mem_insert_of_mem hxF
  have hyZ : y ∈ insert z F := mem_insert_of_mem (mem_insert_self _ _)
  have hxI (v : V) (hv : v ∈ I) : G.Adj v x :=
    (mem_nb.mp (h.xOut.symm ▸ mem_union_right R hv)).2.symm
  have base {v a : V} (hv : v ∈ P) (ha : a ∈ insert z F) (hadj : G.Adj v a) :
      insert a (P.erase v) ⊆ nb G W v := by
    intro u hu
    rcases mem_insert.mp hu with he | hu
    · subst u; exact mem_nb.mpr ⟨mem_union_right _ ha,hadj⟩
    · exact mem_nb.mpr ⟨mem_union_left _ (mem_of_mem_erase hu),
        h.pcl v hv u (mem_of_mem_erase hu) (mem_erase.mp hu).1.symm⟩
  have baseCard {v a : V} (hv : v ∈ P) (ha : a ∈ insert z F) :
      (insert a (P.erase v)).card = 4 := by
    rw [card_insert_of_notMem (fun he => out a ha (mem_of_mem_erase he)),
      card_erase_of_mem hv, h.p4]
  constructor
  · intro v hv
    have hg := lst_ge_of_contacts hG hW c (v := v)
    by_cases hi : v ∈ I
    · have hb := card_le_card (base hv hxZ (hxI v hi))
      rw [baseCard hv hxZ] at hb
      omega
    · have hzZ : z ∈ insert z F := mem_insert_self _ _
      have hb := card_le_card (base hv hzZ (h.zP v (mem_sdiff.mpr ⟨hv,hi⟩)).symm)
      rw [baseCard hv hzZ] at hb
      omega
  · intro v hi hy
    have hv := h.ip hi
    have hg := lst_ge_of_contacts hG hW c (v := v)
    have hb := card_le_card (insert_subset
      (mem_nb.mpr ⟨mem_union_right _ hyZ,hy.symm⟩) (base hv hxZ (hxI v hi)))
    rw [card_insert_of_notMem (by
      intro he
      rcases mem_insert.mp he with he | he
      · exact h.fy (he ▸ mem_insert_self _ _)
      · exact out y hyZ (mem_of_mem_erase he)), baseCard hv hxZ] at hb
    change 5 ≤ (nb G W v).card at hb
    omega

private lemma colorFive (hG : Host G) (h : ExposureShape G T I P R x y z)
    {c : V → Fin 8} (hc : PC G (univ \ insert z (insert y (insert x T))) c)
    (h5 : 5 ≤ ((insert y (insert x T)).biUnion
      (lst G (univ \ insert z (insert y (insert x T))) c)).card) :
    ∃ d : V → Fin 8, PC G (univ.erase z) d ∧
      ∀ v ∈ univ \ insert z (insert y (insert x T)), d v = c v := by
  let F := insert y (insert x T)
  let H := univ \ insert z F
  obtain ⟨d, hd, hl⟩ := fiveLists h.five tsub h.t3 (lst G H c)
    (h.fLists hG c).1 (h.fLists hG c).2 h5
  have he : H \ F = H := by
    ext v
    simp only [H,mem_sdiff,mem_insert,mem_univ,true_and]
    tauto
  obtain ⟨e, hePC, hec, _⟩ := joinLists (G := G) (U := H) (P := F)
    (by rwa [he]) hd (by rwa [he])
  have hu : H ∪ F = univ.erase z := by
    ext v
    simp only [H,mem_union,mem_sdiff,mem_insert,mem_erase,mem_univ,and_true,true_and]
    have hn : v ∈ F → v ≠ z := fun hv he => h.fz (he ▸ hv)
    tauto
  rw [hu] at hePC
  exact ⟨e,hePC,by simpa only [he] using hec⟩


private lemma yMissesRest (hG : Host G) (h : ExposureShape G T I P R x y z)
    {v : V} (hv : v ∈ P \ I) : ¬ G.Adj y v := by
  intro hy
  let F := insert y (insert x T)
  let H := univ \ insert z F
  obtain ⟨c,hc⟩ := hG.col (univ.erase z) (card_pos.mpr ⟨z,by simp⟩)
  have ⟨he,_⟩ := h.exterior hG hc
  have hvH := h.psub (mem_sdiff.mp hv).1
  have hvc : c v ∈ (nb G H y).image c := mem_image.mpr ⟨v,mem_nb.mpr ⟨hvH,hy⟩,rfl⟩
  rw [he] at hvc
  obtain ⟨w,hw,hwc⟩ := mem_image.mp hvc
  have hHz : H ⊆ univ.erase z := fun _ hh =>
    mem_erase.mpr ⟨fun e => (mem_sdiff.mp hh).2 (mem_insert.mpr (Or.inl e)),mem_univ _⟩
  rcases mem_union.mp hw with hwR | hwI
  · have hrY : G.Adj y w :=
      h.qcl y (mem_insert_of_mem (mem_insert_self _ _)) w
        (mem_insert_of_mem (mem_insert_of_mem hwR))
        (fun he' => (mem_sdiff.mp (mem_sdiff.mp (h.rsub hwR)).1).2
          (mem_insert_of_mem (mem_insert.mpr (Or.inl he'.symm))))
    have hI := (h.exterior hG hc).2
    have hvNot : v ∉ R ∪ I := fun hn => (mem_union.mp hn).elim
      (fun hr => (mem_sdiff.mp (h.rsub hr)).2 (mem_sdiff.mp hv).1) (mem_sdiff.mp hv).2
    -- The degree bound alone does not rule out a repeated exterior color.
    -- The five distinct colors exhaust the five available exterior contacts.
    have hnb := hG.deg y
    rw [nb_univ_split F y,nb_clq_card h.fcl (mem_insert_self _ _),h.five.2] at hnb
    have hsub : nb G H y ⊆ nb G (univ \ F) y :=
      nb_mono (fun u hu => mem_sdiff.mpr ⟨mem_univ _,fun hn =>
        (mem_sdiff.mp hu).2 (mem_insert_of_mem hn)⟩) _
    have hcard := card_le_card hsub
    have hcolors : ((nb G H y).image c).card = 5 := by rw [he, hI]
    have hle : 5 ≤ (nb G H y).card := hcolors ▸ (card_image_le (s := nb G H y) (f := c))
    have hji : Set.InjOn c (nb G H y : Set V) :=
      card_image_iff.mp (by omega)
    exact hvNot ((hji (mem_nb.mpr ⟨mem_sdiff.mp (h.rsub hwR) |>.1,hrY⟩)
      (mem_nb.mpr ⟨hvH,hy⟩) hwc) ▸ hw)
  · exact hc w (hHz (h.psub (h.ip hwI))) v (hHz hvH)
      (h.pcl w (h.ip hwI) v (mem_sdiff.mp hv).1
        (fun eq => (mem_sdiff.mp hv).2 (eq ▸ hwI))) hwc

private lemma yMeetsPair (hG : Host G) (h : ExposureShape G T I P R x y z) :
    ∃ a ∈ I, G.Adj y a := by
  by_contra hn
  push Not at hn
  let F := insert y (insert x T)
  let H := univ \ insert z F
  obtain ⟨c,hc⟩ := hG.col (univ.erase z) (card_pos.mpr ⟨z,by simp⟩)
  have hHz : H ⊆ univ.erase z := fun _ hh =>
    mem_erase.mpr ⟨fun e => (mem_sdiff.mp hh).2 (mem_insert.mpr (Or.inl e)),mem_univ _⟩
  have hFz : F ⊆ univ.erase z := fun _ hv =>
    mem_erase.mpr ⟨fun he => h.fz (he ▸ hv),mem_univ _⟩
  let L := lst G (H \ P) c
  have hl : ∀ v ∈ P, c v ∈ L v := by
    intro v hv
    exact mem_lst.mpr fun u hu hvu => hc u (hHz (mem_sdiff.mp hu).1)
      v (hHz (h.psub hv)) hvu.symm
  have hi : Set.InjOn c (P : Set V) :=
    fun u hu v hv he => by
      by_contra hne
      exact hc u (hHz (h.psub hu)) v (hHz (h.psub hv))
        (h.pcl u hu v hv hne) he
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < I.card by rw [h.i2]; decide)
  have hcard := (h.pLists hG (Subset.refl (H \ P)) c).1 a (h.ip ha)
  have hlt : (I.image c).card < (L a).card := by
    have hu := card_image_le (s := I) (f := c)
    rw [h.i2] at hu
    change 3 ≤ (L a).card at hcard
    omega
  obtain ⟨k,hk,hkold⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨d,hd,hdinj,hkd⟩ := l64_color_on_pair h.p4 h.i2 h.ip L
    (h.pLists hG Subset.rfl c).1 ⟨c,hl,hi⟩ ha hk
  obtain ⟨e,he,hec,hed⟩ := joinLists (G := G) (U := H) (P := P)
    (hc.sub ((sdiff_subset : H \ P ⊆ H).trans hHz))
    (fun u hu v hv huv eq => huv.ne (hdinj hu hv eq)) hd
  rw [union_eq_left.mpr h.psub] at he
  have same (v : V) (hanti : ∀ u ∈ P, ¬ G.Adj v u) :
      lst G H c v = lst G H e v := listAgreement fun u hu => by
    obtain ⟨huh,hvu⟩ := mem_nb.mp hu
    exact (hec u (mem_sdiff.mpr ⟨huh,fun hp => hanti u hp hvu⟩)).symm
  have hyP (v : V) (hv : v ∈ P) : ¬ G.Adj y v := by
    by_cases hvI : v ∈ I
    · exact hn v hvI
    · exact h.yMissesRest hG (mem_sdiff.mpr ⟨hv,hvI⟩)
  have ⟨hcExt,_⟩ := h.exterior hG hc
  have hxy : lst G H c x = lst G H c y := by
    change univ \ (nb G H x).image c = univ \ (nb G H y).image c
    rw [h.xOut,hcExt]
  have hcolors : F.image c ⊆ F.biUnion (lst G H e) := by
    intro m hm
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
    have hvCol : c v ∈ lst G H c v := mem_lst.mpr fun u hu hvu =>
      hc u (hHz hu) v (hFz hv) hvu.symm
    rcases mem_insert.mp hv with hv | hv
    · subst v; exact mem_biUnion.mpr ⟨y,mem_insert_self _ _,same y hyP ▸ hvCol⟩
    rcases mem_insert.mp hv with hv | hv
    · subst v; exact mem_biUnion.mpr ⟨y,mem_insert_self _ _,(hxy.trans (same y hyP)) ▸ hvCol⟩
    · exact mem_biUnion.mpr ⟨v,tsub hv,same v (h.tP v hv) ▸ hvCol⟩
  have h5 := card_le_card hcolors
  rw [card_image_of_injOn (fun u hu v hv eq => by
    by_contra hne
    exact hc u (hFz hu) v (hFz hv) (h.fcl u hu v hv hne) eq),h.five.2] at h5
  obtain ⟨b,hb,hbe⟩ := h.colorFive hG he h5
  have ⟨hbExt,_⟩ := h.exterior hG hb
  have preserve : (nb G H y).image b = (nb G H y).image c :=
    image_congr fun u hu => (hbe u (mem_nb.mp hu).1).trans
      (hec u (mem_sdiff.mpr ⟨(mem_nb.mp hu).1,fun hp => hyP u hp (mem_nb.mp hu).2⟩))
  have hnew : k ∈ (R ∪ I).image b := by
    obtain ⟨u,hu,hdU⟩ := mem_image.mp hkd
    exact mem_image.mpr ⟨u,mem_union_right _ hu,
      (hbe u (h.psub (h.ip hu))).trans ((hed u (h.ip hu)).trans hdU)⟩
  rw [← hbExt,preserve,hcExt] at hnew
  rcases mem_image.mp hnew with ⟨u,hu,huc⟩
  rcases mem_union.mp hu with huR | huI
  · obtain ⟨v,hv,hvd⟩ := mem_image.mp hkd
    have hRC : (R ∪ I).card = 5 := by
      rw [card_union_of_disjoint,h.r3,h.i2]
      exact disjoint_left.mpr fun w hwR hwI => (mem_sdiff.mp (h.rsub hwR)).2 (h.ip hwI)
    have hbC := (h.exterior hG hb).2
    have hbi : Set.InjOn b (R ∪ I : Finset V) := card_image_iff.mp (hbC.trans hRC.symm)
    have hbu : b u = k := (hbe u (mem_sdiff.mp (h.rsub huR)).1).trans
      ((hec u (h.rsub huR)).trans huc)
    have hbv : b v = k := (hbe v (h.psub (h.ip hv))).trans ((hed v (h.ip hv)).trans hvd)
    have heq := hbi (mem_union_left I huR) (mem_union_right R hv) (hbu.trans hbv.symm)
    exact (mem_sdiff.mp (h.rsub huR)).2 (heq.symm ▸ h.ip hv)

  · exact hkold (mem_image.mpr ⟨u,huI,huc⟩)


private lemma qFive (h : ExposureShape G T I P R x y z) : Five G (insert x (insert y R)) := by
  have hy : y ∉ R := fun hy => disjoint_left.mp h.rOut hy
    (mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _)))
  have hx : x ∉ R := fun hx => disjoint_left.mp h.rOut hx
    (mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))))
  have xy : x ≠ y := fun he => h.fy (he ▸ mem_insert_self _ _)
  refine ⟨h.qcl,?_⟩
  rw [card_insert_of_notMem (fun hv => (mem_insert.mp hv).elim
    (fun (he : x = y) => xy he) hx),card_insert_of_notMem hy,h.r3]

private lemma chooseProxyVertices (hG : Host G) (h : ExposureShape G T I P R x y z) :
    ∃ a ∈ I, ∃ s ∈ R, ∃ t ∈ T, ∃ r ∈ R.erase s,
      G.Adj y a ∧ ¬ G.Adj a s ∧ ¬ G.Adj t r := by
  let F := insert y (insert x T)
  let Q := insert x (insert y R)
  have xy : x ≠ y := fun he => h.fy (he ▸ mem_insert_self _ _)
  have yT : y ∉ T := fun hy => h.fy (mem_insert_of_mem hy)
  have xF : x ∈ F := mem_insert_of_mem (mem_insert_self _ _)
  have yF : y ∈ F := mem_insert_self _ _
  have xQ : x ∈ Q := mem_insert_self _ _
  have yQ : y ∈ Q := mem_insert_of_mem (mem_insert_self _ _)
  have RF : Disjoint R F :=
    disjoint_left.mpr fun _ hv hw => disjoint_left.mp h.rOut hv
      (mem_union_right _ (mem_insert_of_mem hw))
  have IF : Disjoint I F := disjoint_left.mpr fun _ hv hw =>
    disjoint_left.mp h.pOut (h.ip hv) (mem_insert_of_mem hw)
  have IQ : Disjoint I Q := by
    apply disjoint_left.mpr
    intro v hv hw
    rcases mem_insert.mp hw with hw | hw
    · exact disjoint_left.mp IF hv (hw.symm ▸ xF)
    rcases mem_insert.mp hw with hw | hw
    · exact disjoint_left.mp IF hv (hw.symm ▸ yF)
    · exact (mem_sdiff.mp (h.rsub hw)).2 (h.ip hv)
  have xa (v : V) (hv : v ∈ I) : G.Adj x v :=
    (mem_nb.mp (h.xOut.symm ▸ mem_union_right R hv)).2
  have QF : Q ∩ F = {x,y} := by
    ext v
    simp only [mem_inter, Q, mem_insert,mem_singleton]
    exact ⟨fun ⟨hv,hf⟩ => hv.elim Or.inl (fun hv => hv.elim Or.inr
      (fun hv => (disjoint_left.mp RF hv hf).elim)),
      fun hv => ⟨hv.elim Or.inl (fun e => Or.inr (Or.inl e)),
        hv.elim (fun (e : v = x) => e.symm ▸ xF) (fun (e : v = y) => e.symm ▸ yF)⟩⟩
  obtain ⟨a,ha,s,hs,hya,has⟩ : ∃ a ∈ I, ∃ s ∈ R, G.Adj y a ∧ ¬ G.Adj a s := by
    by_contra hn
    have all (v : V) (hv : v ∈ I) (hyv : G.Adj y v) (r : V) (hr : r ∈ R) : G.Adj v r :=
      by by_contra hvr; exact hn ⟨v,hv,r,hr,hyv,hvr⟩
    obtain ⟨a,ha,hya⟩ := h.yMeetsPair hG
    have haQ : a ∉ Q := disjoint_left.mp IQ ha
    have hD : Clq G (insert a Q) := h.qcl.insert (by
      intro u hu _
      rcases mem_insert.mp hu with he | hu
      · subst u; exact (xa a ha).symm
      rcases mem_insert.mp hu with he | hu
      · subst u; exact hya.symm
      · exact all a ha hya u hu)
    have hD6 : (insert a Q).card = 6 := by rw [card_insert_of_notMem haQ,h.qFive.2]
    have hi : insert a Q ∩ F = {x,y} := by
      rw [← QF]
      ext v
      simp only [mem_inter,mem_insert]
      exact ⟨fun ⟨hv,hvf⟩ => ⟨hv.resolve_left (fun (e : v = a) =>
        disjoint_left.mp IF ha (show a ∈ F from e ▸ hvf)),hvf⟩,
        fun ⟨hv,hvf⟩ => ⟨Or.inr hv,hvf⟩⟩
    have htwin := (hG.l211_twins h.qFive hD hD6 (subset_insert _ _) h.five
      (hi ▸ card_pair xy)).2 x (hi.symm ▸ mem_insert_self _ _) y
        (hi.symm ▸ mem_insert_of_mem (mem_singleton_self _))
    have yI (v : V) (hv : v ∈ I) : G.Adj y v := by
      have hvx : v ∈ insert x (nb G univ x) :=
        mem_insert_of_mem (mem_nb.mpr ⟨mem_univ _,xa v hv⟩)
      exact (mem_nb.mp ((mem_insert.mp (htwin.1 ▸ hvx)).resolve_left
        (fun (he : v = y) => disjoint_left.mp IF hv (he.symm ▸ yF)))).2
    have hU : Clq G (Q ∪ I) := h.qcl.union (h.pcl.sub h.ip) (by
      intro u hu v hv _
      rcases mem_insert.mp hu with he | hu
      · subst u; exact xa _ hv
      rcases mem_insert.mp hu with he | hu
      · subst u; exact yI _ hv
      · exact (all _ hv (yI _ hv) _ hu).symm)
    have hU7 : (Q ∪ I).card = 7 := by rw [card_union_of_disjoint IQ.symm,h.qFive.2,h.i2]
    have he : (Q ∪ I) ∩ F = {x,y} := by
      rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp IF,union_empty,QF]
    have hh := hG.l26 hU h.fcl (by rw [hU7,h.five.2])
      (he.symm ▸ ⟨x,mem_insert_self _ _⟩)
    rw [he,card_pair xy] at hh
    omega
  by_contra hn
  have all (t : V) (ht : t ∈ T) (r : V) (hr : r ∈ R.erase s) : G.Adj t r :=
    by by_contra hl; exact hn ⟨a,ha,s,hs,t,ht,r,hr,hya,has,hl⟩
  let B := F ∪ R.erase s
  let U := F ∪ R
  have hB : Clq G B := h.fcl.union
    (h.qcl.sub (fun _ hv => mem_insert_of_mem (mem_insert_of_mem (mem_of_mem_erase hv)))) (by
      intro u hu v hv hne
      rcases mem_insert.mp hu with he | hu
      · subst u; exact h.qcl y yQ v (mem_insert_of_mem (mem_insert_of_mem (mem_of_mem_erase hv))) hne
      rcases mem_insert.mp hu with he | hu
      · subst u; exact h.qcl x xQ v (mem_insert_of_mem (mem_insert_of_mem (mem_of_mem_erase hv))) hne
      · exact all _ hu _ hv)
  have hB7 : B.card = 7 := by
    rw [card_union_of_disjoint (RF.symm.mono_right (erase_subset _ _)),h.five.2,
      card_erase_of_mem hs,h.r3]
  have hBC := FiveReach.clique_subset_class h.five hB (subset_union_left (s₂ := R.erase s))
  have hQC := FiveReach.subset_class (G := G) .refl h.qFive
  have hCQ := hG.class_eq_of_overlap h.five h.qFive hB h.qcl (by omega)
    (by rw [h.qFive.2]) hBC hQC (by
      have hp : ({x,y} : Finset V) ⊆ B ∩ Q := by
        rw [← QF]
        exact fun _ hv => mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp hv).2,(mem_inter.mp hv).1⟩
      have hr : R.erase s ⊆ B ∩ Q := fun _ hv => mem_inter.mpr
        ⟨mem_union_right _ hv,mem_insert_of_mem (mem_insert_of_mem (mem_of_mem_erase hv))⟩
      have hd : Disjoint ({x,y} : Finset V) (R.erase s) := by
        rw [← QF]
        exact (RF.mono (erase_subset _ _) inter_subset_right).symm
      have hc := card_le_card (union_subset hp hr)
      rwa [card_union_of_disjoint hd, card_pair xy, card_erase_of_mem hs, h.r3] at hc)
  have hUC : U ⊆ fiveClass G F :=
    union_subset ((subset_union_left (s₂ := R.erase s)).trans hBC)
      (fun _ hu => hCQ.symm ▸ hQC (mem_insert_of_mem (mem_insert_of_mem hu)))
  have hU8 : U.card = 8 := by rw [card_union_of_disjoint RF.symm,h.five.2,h.r3]
  have hCU : fiveClass G F = U :=
    (eq_of_subset_of_card_le hUC (hU8 ▸ hG.class_card h.five)).symm
  have haU : a ∉ U := fun hv => (mem_union.mp hv).elim (disjoint_left.mp IF ha)
    (fun hR => (mem_sdiff.mp (h.rsub hR)).2 (h.ip ha))
  have h2 : 2 ≤ (nb G U a).card := by
    rw [← card_pair xy]
    apply card_le_card
    intro v hv
    rcases eq_or_of_mem_pair hv with rfl | rfl
    · exact mem_nb.mpr ⟨mem_union_left _ xF,(xa _ ha).symm⟩
    · exact mem_nb.mpr ⟨mem_union_left _ yF,hya.symm⟩
  have xUniversal : ∀ v ∈ U, v ≠ x → G.Adj x v := by
    intro v hv hne
    rcases mem_union.mp hv with hv | hv
    · exact h.fcl _ xF _ hv hne.symm
    · exact h.qcl _ xQ _ (mem_insert_of_mem (mem_insert_of_mem hv)) hne.symm
  rcases (hG.l29 h.five).1 with hc | ⟨C,D,hCD,hcore,hmax⟩
  · have hh := hG.l24 (hCU ▸ hc.1) hU8 haU
    omega
  · have hcoreU := hCU.symm.trans hCD
    have hxC : x ∈ C := by
      rcases mem_union.mp (hcoreU ▸ mem_union_left R xF : x ∈ C ∪ D) with hc | hd
      · exact hc
      obtain ⟨v,hv,hne⟩ := exists_mem_notMem_of_card_lt_card
        (show ({x} : Finset V).card < D.card by have := hcore.t2; simp; omega)
      exact (hcore.hT x hd v hv
        (xUniversal v (hcoreU.symm ▸ mem_union_right _ hv) (by simpa using hne))).elim
    have hh := hcore.l28_1 hG hmax (hcoreU ▸ haU) hxC (xa _ ha).symm
    rw [← hcoreU, ← hcore.card, ← hcoreU, hU8] at hh
    omega


private lemma nbBound (hG : Host G) {A U : Finset V} {v w : V}
    (hA : A ⊆ nb G (univ \ U) v) (hw : w ∉ U) (hwA : w ∉ A) (E : Prop)
    [Decidable E] (he : E → G.Adj v w) :
    (nb G U v).card + A.card + (if E then 1 else 0) ≤ 9 := by
  have hh := hG.deg v
  rw [nb_univ_split U v] at hh
  have hc := card_le_card hA
  by_cases h : E
  · have hc' := card_le_card (insert_subset
      (mem_nb.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hw⟩,he h⟩) hA)
    rw [card_insert_of_notMem hwA] at hc'
    simp only [if_pos h]
    omega
  · simp only [if_neg h,add_zero]
    omega

set_option maxHeartbeats 2000000 in
/-- The two-proxy contradiction for an extender of the triangle through a high. -/
private lemma impossible (hG : Host G) (h : ExposureShape G T I P R x y z) : False := by
  let F := insert y (insert x T)
  let Q := insert x (insert y R)
  let H := univ \ insert z F
  let U := (H \ P) \ R
  obtain ⟨a,ha,s,hs,t,ht,r,hr,hya,has,htr⟩ := h.chooseProxyVertices hG
  have hrR := mem_of_mem_erase hr
  have hrs := (mem_erase.mp hr).1
  have haP := h.ip ha
  have htF : t ∈ F := tsub ht
  have fU {v : V} (hv : v ∈ insert z F) : v ∉ U :=
    fun hm => (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hm).1).1).2 hv
  have pU {v : V} (hv : v ∈ P) : v ∉ U :=
    fun hm => (mem_sdiff.mp (mem_sdiff.mp hm).1).2 hv
  have rU {v : V} (hv : v ∈ R) : v ∉ U := fun hm => (mem_sdiff.mp hm).2 hv
  have RF {v : V} (hv : v ∈ R) : v ∉ insert z F :=
    fun hm => disjoint_left.mp h.rOut hv (mem_union_right _ hm)
  have RP {v : V} (hv : v ∈ R) : v ∉ P := fun hm => (mem_sdiff.mp (h.rsub hv)).2 hm
  have PF {v : V} (hv : v ∈ P) : v ∉ insert z F := disjoint_left.mp h.pOut hv
  have qR {v : V} (hv : v ∈ R) : v ∈ Q :=
    mem_insert_of_mem (mem_insert_of_mem hv)
  have xF : x ∈ F := mem_insert_of_mem (mem_insert_self _ _)
  have yF : y ∈ F := mem_insert_self _ _
  have ax : G.Adj a x := (mem_nb.mp (h.xOut.symm ▸ mem_union_right R ha)).2.symm
  have az : a ≠ z := fun he => PF haP (mem_insert.mpr (Or.inl he))
  have xy : x ≠ y := fun he => h.fy (he ▸ mem_insert_self _ _)
  let E := G.Adj t s ∨ G.Adj a r
  let A := insert x (insert y (P.erase a))
  have hA5 : A.card = 5 := by
    have nY : y ∉ P := fun hmem => PF hmem (mem_insert_of_mem yF)
    have nX : x ∉ P := fun hmem => PF hmem (mem_insert_of_mem xF)
    rw [card_insert_of_notMem (fun hm => (mem_insert.mp hm).elim xy
      (fun e => nX (mem_of_mem_erase e))),card_insert_of_notMem
      (fun hm => nY (mem_of_mem_erase hm)),card_erase_of_mem haP,h.p4]
  have hA : A ⊆ nb G (univ \ U) a := by
    intro v hv
    rcases mem_insert.mp hv with he | hv
    · subst v
      exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fU (mem_insert_of_mem xF)⟩,ax⟩
    rcases mem_insert.mp hv with he | hv
    · subst v
      exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fU (mem_insert_of_mem yF)⟩,hya.symm⟩
    exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,pU (mem_of_mem_erase hv)⟩,
      h.pcl a haP v (mem_of_mem_erase hv) (mem_erase.mp hv).1.symm⟩
  have hQ' (v : V) (hv : v ∈ R) : Q.erase v ⊆ nb G (univ \ U) v := by
    intro w hw
    obtain ⟨hne,hwQ⟩ := mem_erase.mp hw
    have hwU : w ∉ U := by
      rcases mem_insert.mp hwQ with he | hwQ
      · exact he.symm ▸ fU (mem_insert_of_mem xF)
      rcases mem_insert.mp hwQ with he | hwQ
      · exact he.symm ▸ fU (mem_insert_of_mem yF)
      · exact rU hwQ
    exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hwU⟩,h.qcl _ (qR hv) _ hwQ hne.symm⟩
  have hQ4 (v : V) (hv : v ∈ R) : (Q.erase v).card = 4 := by
    rw [card_erase_of_mem (qR hv),h.qFive.2]
  let B := insert z (F.erase t)
  have hB5 : B.card = 5 := by
    rw [card_insert_of_notMem (fun hz => h.fz (mem_of_mem_erase hz)),
      card_erase_of_mem htF,h.five.2]
  have hB : B ⊆ nb G (univ \ U) t := by
    intro v hv
    rcases mem_insert.mp hv with he | hv
    · subst v
      exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fU (mem_insert_self _ _)⟩,
        (mem_nb.mp (h.zT.symm ▸ ht : t ∈ nb G F z)).2.symm⟩
    · exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fU (mem_insert_of_mem (mem_of_mem_erase hv))⟩,
        h.fcl _ htF _ (mem_of_mem_erase hv) (mem_erase.mp hv).1.symm⟩
  have haQ : a ∉ Q := by
    intro hv
    rcases mem_insert.mp hv with he | hv
    · exact PF haP (he.symm ▸ mem_insert_of_mem xF)
    rcases mem_insert.mp hv with he | hv
    · exact PF haP (he.symm ▸ mem_insert_of_mem yF)
    · exact RP hv haP
  have htQ : t ∉ Q := by
    intro hv
    rcases mem_insert.mp hv with he | hv
    · exact h.fx (he ▸ ht)
    rcases mem_insert.mp hv with he | hv
    · exact h.fy (mem_insert_of_mem (he ▸ ht))
    · exact RF hv (mem_insert_of_mem htF)
  have hrA : r ∉ A := by
    intro hv
    rcases mem_insert.mp hv with he | hv
    · exact RF hrR (he.symm ▸ mem_insert_of_mem xF)
    rcases mem_insert.mp hv with he | hv
    · exact RF hrR (he.symm ▸ mem_insert_of_mem yF)
    · exact RP hrR (mem_of_mem_erase hv)
  have hsB : s ∉ B := fun hv => RF hs
    ((mem_insert.mp hv).elim (fun e => mem_insert.mpr (Or.inl e))
      (fun hev => mem_insert_of_mem (mem_of_mem_erase hev)))
  have h9tr : (nb G U t ∪ nb G U r).card + (if E then 1 else 0) ≤ 9 := by
    have hu := card_union_le (nb G U t) (nb G U r)
    by_cases hts : G.Adj t s
    · have htB := nbBound hG hB (rU hs) hsB E (fun _ => hts)
      have hrQ := nbBound hG (hQ' r hrR) (pU haP)
        (fun he => haQ (mem_of_mem_erase he)) False False.elim
      rw [hB5] at htB
      rw [hQ4 r hrR] at hrQ
      simp at hrQ
      omega
    · have htB := nbBound hG hB (rU hs) hsB False False.elim
      have hrQ := nbBound hG (hQ' r hrR) (pU haP)
        (fun he => haQ (mem_of_mem_erase he)) E (fun he => (he.resolve_left hts).symm)
      rw [hB5] at htB
      rw [hQ4 r hrR] at hrQ
      simp at htB
      omega
  have h9as : (nb G U a ∪ nb G U s).card + (if E then 1 else 0) ≤ 9 := by
    have hu := card_union_le (nb G U a) (nb G U s)
    by_cases hts : G.Adj t s
    · have hsQ := nbBound hG (hQ' s hs) (fU (mem_insert_of_mem htF))
        (fun he => htQ (mem_of_mem_erase he)) E (fun _ => hts.symm)
      have haA := nbBound hG hA (rU hrR) hrA False False.elim
      rw [hQ4 s hs] at hsQ
      rw [hA5] at haA
      simp at haA
      omega
    · have hsQ := nbBound hG (hQ' s hs) (fU (mem_insert_of_mem htF))
        (fun he => htQ (mem_of_mem_erase he)) False False.elim
      have haA := nbBound hG hA (rU hrR) hrA E (fun he => he.resolve_left hts)
      rw [hQ4 s hs] at hsQ
      rw [hA5] at haA
      simp at hsQ
      omega
  obtain ⟨c,k,l,hc,hkt,hkr,hla,hls,hkl⟩ := hG.proxy2 U
    (fU (mem_insert_of_mem htF)) (rU hrR) (pU haP) (rU hs)
    (fun he => RF hrR (he ▸ mem_insert_of_mem htF))
    (fun he => PF haP (he ▸ mem_insert_of_mem htF))
    (fun he => RF hs (he ▸ mem_insert_of_mem htF))
    (fun he => RP hrR (he.symm ▸ haP)) hrs E h9tr h9as
  let L := lst G U c
  have hrL : ∀ v ∈ R, (nb G R v).card < (L v).card := by
    intro v hv
    have hg := lst_ge_of_contacts hG
      (fun w hw => (mem_nb.mp (hQ' v hv hw)).1) c (v := v)
    have he : nb G (Q.erase v) v = Q.erase v := by
      ext w
      exact ⟨fun hw => (mem_nb.mp hw).1,fun hw => mem_nb.mpr ⟨hw,
        (mem_nb.mp (hQ' v hv hw)).2⟩⟩
    rw [he] at hg
    rw [hQ4 v hv] at hg
    rw [nb_clq_card (h.qcl.sub (fun _ hu => qR hu)) hv,h.r3]
    change 3 - 1 < (L v).card
    change _ ≤ (L v).card + 1 at hg
    omega
  obtain ⟨d,hd,hdl,hdt,hda⟩ :
      ∃ d : V → Fin 8, PC G R d ∧ (∀ v ∈ R, d v ∈ L v) ∧
        (∃ v ∈ R, ¬ G.Adj t v ∧ d v = k) ∧
        (∃ v ∈ R, ¬ G.Adj a v ∧ d v = l) := by
    by_cases he : k = l
    · have har : ¬ G.Adj a r := fun ha => hkl (Or.inr ha) he
      obtain ⟨d,hd,hl,heq⟩ := greedy (G := G) (singleton_subset_iff.mpr hrR)
        (L := L) (d := fun _ => k)
        (fun u hu v hv huv => (huv.ne ((mem_singleton.mp hu).trans (mem_singleton.mp hv).symm)).elim)
        (fun v hv => (mem_singleton.mp hv).symm ▸ hkr)
        (fun v hv => hrL _ (mem_sdiff.mp hv).1)
      exact ⟨d,hd,hl,⟨r,hrR,htr,heq r (mem_singleton_self r)⟩,
        ⟨r,hrR,har,(heq r (mem_singleton_self r)).trans he⟩⟩
    · let e := fun v => if v = r then k else l
      have her : e r = k := if_pos rfl
      have hes : e s = l := if_neg hrs.symm
      obtain ⟨d,hd,hl,heq⟩ := greedy (G := G) (insert_subset hrR (singleton_subset_iff.mpr hs))
        (L := L) (d := e)
        (by
          intro u hu v hv huv
          rcases eq_or_of_mem_pair hu with h1 | h1 <;> rcases eq_or_of_mem_pair hv with h2 | h2
          · exact (huv.ne (h1.trans h2.symm)).elim
          · rwa [h1,h2,her,hes]
          · rw [h1,h2,hes,her]; exact Ne.symm he
          · exact (huv.ne (h1.trans h2.symm)).elim)
        (by
          intro u hu
          rcases eq_or_of_mem_pair hu with hu | hu
          · rwa [hu,her]
          · rwa [hu,hes])
        (fun v hv => hrL _ (mem_sdiff.mp hv).1)
      exact ⟨d,hd,hl,⟨r,hrR,htr,(heq r (mem_insert_self _ _)).trans her⟩,
        ⟨s,hs,has,(heq s (mem_insert_of_mem (mem_singleton_self _))).trans hes⟩⟩
  obtain ⟨e,he,hec,hed⟩ := joinLists (G := G) (U := H \ P) (P := R) hc hd hdl
  rw [union_eq_left.mpr h.rsub] at he
  have avail {v : V} {m : Fin 8} (hm : m ∈ L v)
      (hR : ∃ w ∈ R, ¬ G.Adj v w ∧ d w = m) :
      m ∈ lst G (H \ P) e v := by
    obtain ⟨w,hw,hn,hmw⟩ := hR
    apply mem_lst.mpr
    intro u hu hvu heq
    by_cases huR : u ∈ R
    · rw [hed _ huR,← hmw] at heq
      have huw : u ≠ w := fun he => hn (he ▸ hvu)
      exact hd _ huR _ hw (h.qcl _ (qR huR) _ (qR hw) huw) heq
    · exact (mem_lst.mp hm) _ (mem_sdiff.mpr ⟨hu,huR⟩) hvu
        ((hec _ (mem_sdiff.mpr ⟨hu,huR⟩)).symm.trans heq)
  have hlA := avail hla hda
  have hkT := avail hkt hdt
  let M := lst G (H \ P) e
  have hM := (h.pLists hG (Subset.refl (H \ P)) e).1
  obtain ⟨p,hp,hpL⟩ := clqLists h.pcl M (by rw [h.p4]; exact hM) (by
    rw [h.p4]
    exact ((h.pLists hG (Subset.refl (H \ P)) e).2 a ha hya).trans
      (card_le_card (subset_biUnion_of_mem M haP)))
  have hpinj : Set.InjOn p (P : Set V) := fun u hu v hv he => by
    by_contra hne
    exact hp u hu v hv (h.pcl u hu v hv hne) he
  obtain ⟨p,hpL,hpi,hpl⟩ := l64_color_on_pair h.p4 h.i2 h.ip M hM
    ⟨p,hpL,hpinj⟩ ha hlA
  obtain ⟨f,hf,hfe,hfp⟩ := joinLists (G := G) (U := H) (P := P) he
    (fun u hu v hv huv h => huv.ne (hpi hu hv h)) hpL
  rw [union_eq_left.mpr h.psub] at hf
  obtain ⟨w,hw,_,hwl⟩ := hda
  obtain ⟨v,hv,hvl⟩ := mem_image.mp hpl
  have hrepeat : f w = f v :=
    ((hfe w (h.rsub hw)).trans ((hed w hw).trans hwl)).trans
      ((hfp v (h.ip hv)).trans hvl).symm
  have RI5 : (R ∪ I).card = 5 := by
    rw [card_union_of_disjoint,h.r3,h.i2]
    exact disjoint_left.mpr fun u hu hr => RP hu (h.ip hr)
  have imageLt : ((R ∪ I).image f).card < 5 := by
    have hlt := card_image_le (s := R ∪ I) (f := f)
    rw [RI5] at hlt
    by_contra hn
    have hi := card_image_iff.mp (show ((R ∪ I).image f).card = (R ∪ I).card by omega)
    have eq := hi (mem_union_left I hw) (mem_union_right R hv) hrepeat
    exact RP hw (eq.symm ▸ h.ip hv)
  have hxL : 4 ≤ (lst G H f x).card := by
    rw [lst_card,h.xOut]
    omega
  have hktF : k ∈ lst G H f t := by
    apply mem_lst.mpr
    intro v hv htv
    have hvP : v ∉ P := fun hm => h.tP t ht v hm htv
    rw [hfe v (mem_sdiff.mpr ⟨hv,hvP⟩)]
    exact (mem_lst.mp hkT) v (mem_sdiff.mpr ⟨hv,hvP⟩) htv
  have hkx : k ∉ lst G H f x := by
    obtain ⟨u,hu,_,huk⟩ := hdt
    have hun : u ∈ nb G H x := h.xOut.symm ▸ mem_union_left I hu
    exact fun hk => (mem_lst.mp hk) _ (mem_nb.mp hun).1 (mem_nb.mp hun).2
      ((hfe u (h.rsub hu)).trans ((hed u hu).trans huk))
  have h5 : 5 ≤ (F.biUnion (lst G H f)).card := by
    have hsub : insert k (lst G H f x) ⊆ F.biUnion (lst G H f) :=
      insert_subset (mem_biUnion.mpr ⟨t,htF,hktF⟩)
        (subset_biUnion_of_mem (lst G H f) xF)
    have hbound := card_le_card hsub
    rw [card_insert_of_notMem hkx] at hbound
    omega
  obtain ⟨b,hb,hbe⟩ := h.colorFive hG hf h5
  have heq : (R ∪ I).image b = (R ∪ I).image f :=
    image_congr fun u hu => hbe u ((mem_union.mp hu).elim
      (fun hr => (mem_sdiff.mp (h.rsub hr)).1) (fun hi => h.psub (h.ip hi)))
  have hb5 := (h.exterior hG hb).2
  rw [heq] at hb5
  omega

end ExposureShape

private def o5T : Finset (Fin 9) := {2,3,4}
private def o5I : Finset (Fin 9) := {5,6}
private def o5P : Finset (Fin 9) := {5,6,7,8}

private lemma o5_shape :
    (∀ j : Fin 9, o5Graph.Adj 0 j ↔ j ∈ o5T ∪ o5I) ∧
    (∀ j : Fin 9, j ∈ o5T → o5Graph.Adj 1 j) ∧
    (∀ j : Fin 9, j ∈ o5P \ o5I → o5Graph.Adj 1 j) ∧
    Clq o5Graph o5T ∧ Clq o5Graph o5P ∧ Anticomplete o5Graph o5T o5P := by
  unfold Clq Anticomplete
  decide

private lemma mapDisjoint {A B : Finset (Fin 9)} (f : Fin 9 ↪ V)
    (h : Disjoint A B) : Disjoint (A.map f) (B.map f) := by
  apply disjoint_left.mpr
  intro v hv hv'
  obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
  obtain ⟨b,hb,he⟩ := mem_map.mp hv'
  exact disjoint_left.mp h ha (f.injective he ▸ hb)

set_option maxHeartbeats 2000000 in
private lemma O5Copy.exposed_first (hG : Host G) {s : State G} (hs : s.Primary)
    (hfull : s.vacancies = ∅) {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}
    (hJG : J ≤ G) (hS : S ⊆ s.left) (e : O5Copy J S)
    (hShare : ∀ u v, u ∈ s.left → v ∈ s.left →
      s.ReleasableLeft u → s.ReleasableLeft v → G.Adj u v →
      nb G s.right u = nb G s.right v) : s.ExposedLeft ((BK.O5Copy.vertices e) 0) := by
  let f := (BK.O5Copy.vertices e)
  let x := f 0
  let z := f 1
  let T := o5T.map f
  let I := o5I.map f
  let P := o5P.map f
  have memSide {A : Finset (Fin 9)} : A.map f ⊆ s.left :=
    fun _ hv => by obtain ⟨i,_,rfl⟩ := mem_map.mp hv; exact hS (e.mem i)
  have hxS : x ∈ s.left := hS (e.mem 0)
  have hzS : z ∈ s.left := hS (e.mem 1)
  have hxT : x ∉ T := fun hx => by
    obtain ⟨i,hi,he⟩ := mem_map.mp hx
    exact (by decide : (0 : Fin 9) ∉ o5T) (f.injective he ▸ hi)
  have hzT : z ∉ T := fun hz => by
    obtain ⟨i,hi,he⟩ := mem_map.mp hz
    exact (by decide : (1 : Fin 9) ∉ o5T) (f.injective he ▸ hi)
  have xP : x ∉ P := fun hx => by
    obtain ⟨i,hi,he⟩ := mem_map.mp hx
    exact (by decide : (0 : Fin 9) ∉ o5P) (f.injective he ▸ hi)
  have zP : z ∉ P := fun hz => by
    obtain ⟨i,hi,he⟩ := mem_map.mp hz
    exact (by decide : (1 : Fin 9) ∉ o5P) (f.injective he ▸ hi)
  have xz : x ≠ z := fun he => (by decide : (0 : Fin 9) ≠ 1) (f.injective he)
  have ind := l64_induced hG hs e.critical hJG hS e hShare
  have adj (i j : Fin 9) : G.Adj (f i) (f j) ↔ o5Graph.Adj i j :=
    (ind _ (e.mem i) _ (e.mem j)).trans (e.adjSpec i j)
  have hT3 : T.card = 3 := by rw [card_map]; decide
  have hI2 : I.card = 2 := by rw [card_map]; decide
  have hP4 : P.card = 4 := by rw [card_map]; decide
  have hIP : I ⊆ P := map_subset_map.mpr (by decide)
  have hTI : Disjoint T I := mapDisjoint f (by decide)
  have hTP : Disjoint T P := mapDisjoint f (by decide)
  have hax : nb J S x = T ∪ I := by
    ext v
    constructor
    · intro hv
      obtain ⟨hv,ha⟩ := mem_nb.mp hv
      obtain ⟨i,rfl⟩ := e.exists_vertex hv
      exact mem_union.mp ((o5_shape.1 i).mp ((e.adjSpec 0 i).mp ha)) |>.elim
        (fun hi => mem_union_left _ (mem_map.mpr ⟨i,hi,rfl⟩))
        (fun hi => mem_union_right _ (mem_map.mpr ⟨i,hi,rfl⟩))
    · intro hv
      have hv' : v ∈ (o5T ∪ o5I).map f := by rwa [map_union]
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hv'
      exact mem_nb.mpr ⟨e.mem i,(e.adjSpec 0 i).mpr ((o5_shape.1 i).mpr hi)⟩
  obtain ⟨hrx,hxnb⟩ := (s.critical_degrees hG hs e.critical hJG hS (e.mem 0)).2.2.2.2.1
    (e.degree 0)
  have hxnb := hxnb.symm.trans hax
  have hsup := State.releasable_support hG hs hxS hrx
  have hTPanti : Anticomplete G T P := by
    intro u hu v hv
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
    exact fun he => o5_shape.2.2.2.2.2 i hi j hj ((adj i j).mp he)
  intro U C hU hxU
  have hUS : U ⊆ insert x (T ∪ I) := by
    intro v hv
    by_cases he : v = x
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert_of_mem (hxnb ▸ mem_nb.mpr ⟨hU.1 hv,hU.2.1.1 x hxU v hv (Ne.symm he)⟩)
  have hU4 := hU.2.1.2
  have hmeet : ∃ t ∈ U, t ∈ T := by
    by_contra hn
    have hsub : U ⊆ insert x I := by
      intro v hv
      rcases mem_insert.mp (hUS hv) with he | he
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert_of_mem ((mem_union.mp he).resolve_left (fun ht => hn ⟨v,hv,ht⟩))
    have hcard := (card_le_card hsub).trans (card_insert_le x I)
    rw [hU4,hI2] at hcard
    omega
  obtain ⟨t,htU,htT⟩ := hmeet
  have hUT : U = insert x T := eq_of_subset_of_card_le (by
    intro v hv
    rcases mem_insert.mp (hUS hv) with he | he
    · exact mem_insert.mpr (Or.inl he)
    rcases mem_union.mp he with he | he
    · exact mem_insert_of_mem he
    · have htne : t ≠ v := fun eq => disjoint_left.mp hTI htT (eq.symm ▸ he)
      exact (hTPanti t htT v (hIP he) (hU.2.1.1 t htU v hv htne)).elim)
    (by rw [card_insert_of_notMem hxT,hT3,hU4])
  obtain ⟨D,hD,hUD,_⟩ := hU.2.2
  have hd1 := card_sdiff_add_card_eq_card hUD
  rw [hD.2,hU4] at hd1
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (D \ U).card by omega)
  obtain ⟨hyD, hyU⟩ := mem_sdiff.mp hy
  have hyTo (v : V) (hv : v ∈ U) : G.Adj y v :=
    hD.1 _ hyD _ (hUD hv) (fun eq => hyU (eq.symm ▸ hv))
  obtain ⟨hyQ,hyz⟩ := e.extender_misses_other hG hs hfull hJG hS
    hU.2.1 hU.1 hxU hyU hyTo
  let Q := nb G s.right x
  let R := Q.erase y
  have hQ := hsup.2.2.2.1
  have hR3 : R.card = 3 := by rw [card_erase_of_mem hyQ,hQ.2]
  have rightQ : Q ⊆ s.right := nb_sub _ _
  have LR : Disjoint s.left s.right := s.sepSides
  have yLeft : y ∉ s.left := fun hyL => disjoint_left.mp LR hyL (rightQ hyQ)
  have yP : y ∉ P := fun hv => yLeft (memSide hv)
  have yT : y ∉ insert x T := hUT ▸ hyU
  have Fcl : Clq G (insert y (insert x T)) := by
    rw [← hUT]
    exact hD.1.sub (insert_subset hyD hUD)
  have xnotQ : x ∉ Q := fun he => disjoint_left.mp LR hxS (rightQ he)
  have hQr : insert y R = Q := insert_erase hyQ
  have Qcl : Clq G (insert x (insert y R)) := by
    rw [hQr]
    exact hQ.1.insert fun v hv _ => (mem_nb.mp hv).2
  have Pcl : Clq G P := by
    intro u hu v hv huv
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
    exact (adj i j).mpr (o5_shape.2.2.2.2.1 i hi j hj (fun he => huv (congrArg f he)))
  have zF : z ∉ insert y (insert x T) := by
    intro hv
    rcases mem_insert.mp hv with he | hv
    · exact yLeft (he ▸ hzS)
    rcases mem_insert.mp hv with he | hv
    · exact xz he.symm
    · exact hzT hv
  have outP : Disjoint P (insert z (insert y (insert x T))) := by
    apply disjoint_left.mpr
    intro v hv hm
    rcases mem_insert.mp hm with rfl | hm
    · exact zP hv
    rcases mem_insert.mp hm with rfl | hm
    · exact yP hv
    rcases mem_insert.mp hm with rfl | hm
    · exact xP hv
    · exact disjoint_left.mp hTP hm hv
  have outR : Disjoint R (P ∪ insert z (insert y (insert x T))) := by
    apply disjoint_left.mpr
    intro v hv hm
    have hvR := rightQ (mem_of_mem_erase hv)
    have hvL : v ∉ s.left := fun he => disjoint_left.mp LR he hvR
    rcases mem_union.mp hm with hm | hm
    · exact hvL (memSide hm)
    rcases mem_insert.mp hm with rfl | hm
    · exact hvL hzS
    rcases mem_insert.mp hm with rfl | hm
    · exact (mem_erase.mp hv).1 rfl
    rcases mem_insert.mp hm with rfl | hm
    · exact hvL hxS
    · exact hvL (memSide hm)
  have outX : nb G (univ \ insert z (insert y (insert x T))) x = R ∪ I := by
    ext v
    have nbEq : nb G univ x = (T ∪ I) ∪ Q := hsup.2.2.2.2.trans
      (congrArg (fun A : Finset V => A ∪ Q) hxnb)
    have ho (u : V) : G.Adj x u ↔ u ∈ T ∨ u ∈ I ∨ u ∈ Q := by
      have he := congrArg (u ∈ ·) nbEq
      simpa only [mem_nb,mem_univ,true_and,mem_union,or_assoc] using Iff.of_eq he
    simp only [mem_nb,mem_sdiff,mem_univ,true_and,mem_union,mem_insert,R,mem_erase,ho]
    have rSafe (hq : v ∈ Q) (hn : v ≠ y) :
        ¬ (v = z ∨ v = y ∨ v = x ∨ v ∈ T) := by
      intro hd
      have hd' : v ∈ P ∪ insert z (insert y (insert x T)) := by
        apply mem_union_right
        simpa only [mem_insert] using hd
      exact disjoint_left.mp outR (mem_erase.mpr ⟨hn,hq⟩) hd'
    have iSafe (hi : v ∈ I) : ¬ (v = z ∨ v = y ∨ v = x ∨ v ∈ T) :=
      fun hv => disjoint_left.mp outP (hIP hi) (by simpa only [mem_insert] using hv)
    tauto
  have hzt : nb G (insert y (insert x T)) z = T := by
    ext v
    constructor
    · rintro hv
      obtain ⟨hv,hzv⟩ := mem_nb.mp hv
      rcases mem_insert.mp hv with rfl | hv
      · exact (hyz hzv.symm).elim
      rcases mem_insert.mp hv with rfl | hv
      · exact ((by decide : ¬ o5Graph.Adj 1 0) ((adj 1 0).mp hzv)).elim
      · exact hv
    · intro hv
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
      exact mem_nb.mpr ⟨ExposureShape.tsub (mem_map.mpr ⟨i,hi,rfl⟩),(adj 1 i).mpr (o5_shape.2.1 i hi)⟩
  have hzp : ∀ v ∈ P \ I, G.Adj z v := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_map.mp (mem_sdiff.mp hv).1
    exact (adj 1 i).mpr (o5_shape.2.2.1 i (mem_sdiff.mpr
      ⟨hi,fun he => (mem_sdiff.mp hv).2 (mem_map.mpr ⟨i,he,rfl⟩)⟩))
  exact ExposureShape.impossible hG
    ⟨hT3,hI2,hP4,hR3,hxT,yT,zF,hIP,outP,outR,Fcl,Qcl,Pcl,outX,hzt,hzp,hTPanti⟩

private def o5Flip : Equiv.Perm (Fin 9) :=
  Equiv.swap 0 1 * Equiv.swap 5 7 * Equiv.swap 6 8

private lemma o5Flip_adj :
    ∀ i j, o5Graph.Adj (o5Flip i) (o5Flip j) ↔ o5Graph.Adj i j := by decide

private def O5Copy.flip {J : SimpleGraph V} {S : Finset V} (e : O5Copy J S) :
    O5Copy J S :=
  BK.O5Copy.mk (o5Flip.toEmbedding.trans (BK.O5Copy.vertices e))
    (by rw [← map_map, map_univ_equiv, BK.O5Copy.vertexSet e])
    (fun i j => (BK.O5Copy.adj e _ _).trans (o5Flip_adj i j))

/-- Lemma 6.4. Every copy on a full side is induced, and both highs are exposed. -/
theorem l64 (hG : Host G) {s : State G} (hs : s.Primary) (hfull : s.vacancies = ∅)
    {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V} (hJG : J ≤ G)
    (hS : S ⊆ s.left) (e : O5Copy J S)
    (hShare : ∀ u v, u ∈ s.left → v ∈ s.left →
      s.ReleasableLeft u → s.ReleasableLeft v → G.Adj u v →
      nb G s.right u = nb G s.right v) :
    (∀ u ∈ S, ∀ v ∈ S, G.Adj u v ↔ J.Adj u v) ∧
      s.ExposedLeft ((BK.O5Copy.vertices e) 0) ∧ s.ExposedLeft ((BK.O5Copy.vertices e) 1) := by
  have he : o5Flip 0 = 1 := by decide
  have hf := e.flip.exposed_first hG hs hfull hJG hS hShare
  change s.ExposedLeft ((BK.O5Copy.vertices e) (o5Flip 0)) at hf
  rw [he] at hf
  exact ⟨l64_induced hG hs e.critical hJG hS e hShare,
    e.exposed_first hG hs hfull hJG hS hShare,hf⟩

end BK

namespace BK

variable [HasOreCatalog]
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]

lemma selectedCrossBound {W : Finset V} {P T : Finset (Finset V)}
    (hP : Feasible G W P) (hT : T ⊆ P) :
    (packingCrossEdges G (unpacked W (P \ T)) T).card ≤ T.card := by
  have he : P \ (P \ T) = T := by
    ext B
    simp only [mem_sdiff]
    exact ⟨by tauto,fun h => ⟨hT h,fun hn => hn.2 h⟩⟩
  have hR := hP.1.residual (show P \ T ⊆ P from sdiff_subset)
  rw [he] at hR
  have hval := hP.2 (P \ T) sdiff_subset
  have hsplit := packing_value_balance hR
  have hE : unpacked (unpacked W (P \ T)) T = unpacked W P := by
    ext v
    have hcovered : v ∈ covered P ↔ v ∈ covered (P \ T) ∨ v ∈ covered T := by
      simp only [mem_covered,mem_sdiff]
      constructor
      · rintro ⟨A,hA,hv⟩
        by_cases hAT : A ∈ T
        · exact Or.inr ⟨A,hAT,hv⟩
        · exact Or.inl ⟨A,⟨hA,hAT⟩,hv⟩
      · rintro (⟨A,hA,hv⟩ | ⟨A,hA,hv⟩)
        · exact ⟨A,hA.1,hv⟩
        · exact ⟨A,hT hA,hv⟩
    simp only [unpacked,mem_sdiff,hcovered]
    tauto
  have hcard := card_sdiff_add_card_eq_card hT
  unfold packValue at hval hsplit
  rw [hE] at hsplit
  omega

lemma crossMem {W : Finset V} {P : Finset (Finset V)} (hP : Packing G W P)
    {A : Finset V} (hA : A ∈ P) {u v : V}
    (hu : u ∈ A) (hv : v ∈ W) (hvA : v ∉ A) (he : G.Adj u v) :
    s(u,v) ∈ packingCrossEdges G W P := by
  refine mem_sdiff.mpr ⟨mem_inducedEdges.mpr ⟨he,hP.inside A hA hu,hv⟩,?_⟩
  intro hf
  rcases mem_union.mp hf with hf | hf
  · exact (mem_sdiff.mp (mem_inducedEdges.mp hf).2.1).2 (mem_covered.mpr ⟨A,hA,hu⟩)
  · obtain ⟨B,hB,hE⟩ := mem_biUnion.mp hf
    obtain ⟨_,huB,hvB⟩ := mem_inducedEdges.mp hE
    have hne : A ≠ B := fun h => hvA (h.symm ▸ hvB)
    exact disjoint_left.mp (hP.disjoint A hA B hB hne) hu huB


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

private lemma redSupport (hG : Host G) {s : State G} (hs : s.Primary) {x : V}
    (hxX : x ∈ s.left) (hx : s.ReleasableLeft x) : nb G s.right x ∈ red G s.right := by
  let p := (s.vacateLeft hxX).swap
  have hp := primary_swap (primary_vacate hs hxX hx)
  have hxv : x ∈ p.vacancies := mem_insert_self _ _
  have hQ := (releasable_support hG hs hxX hx).2.2.2.1
  have hn : x ∉ nb G s.right x := fun h => (mem_nb.mp h).2.ne rfl
  have hf : Five G (insert x (nb G s.right x)) :=
    ⟨hQ.1.insert (fun _ hv _ => (mem_nb.mp hv).2),by rw [card_insert_of_notMem hn,hQ.2]⟩
  have ht := (l34_four hG hp hxv hf (insert_subset_insert _ (nb_sub _ _)) hQ.2).2.1
  rwa [erase_insert hn] at ht

private lemma redResidual {Y : Finset V} {Q : Finset (Finset V)} (hQ : Q ⊆ red G Y) :
    red G Y = Q ∪ red G (unpacked Y Q) := by
  let D := red G Y \ Q
  have hR := red_packing (G := G) Y
  have hD := hR.residual hQ
  have he : Q ∪ D = red G Y := union_sdiff_of_subset hQ
  have h1 := ((hR.sub hQ).union_residual hD).2
  rw [he,red_maximizes] at h1
  have h2 := (hR.sub hQ).union_residual (red_packing (G := G) (unpacked Y Q))
  rw [red_maximizes] at h2
  have hle := packValue_le_alpha h2.1
  rw [h2.2,h1] at hle
  change alpha G (unpacked Y Q) + 7 * Q.card ≤ packValue G (unpacked Y Q) D + 7 * Q.card at hle
  have heD : packValue G (unpacked Y Q) D = alpha G (unpacked Y Q) :=
    le_antisymm (packValue_le_alpha hD) (by omega)
  have heA : alpha G Y = alpha G (unpacked Y Q) + 7 * Q.card := by rw [h1,heD]
  have hh := (feasible_of_maximizing h2.1 (h2.2.trans heA.symm)).subset_red
  have hh' := (feasible_of_maximizing hD heD).subset_red
  exact Subset.antisymm (he ▸ union_subset_union Subset.rfl hh') hh


lemma replacement_opposite (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y : V} (h : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x) :
    ordinary G t.right = ordinary G s.right ∧
      (red G t.right).card = (red G s.right).card := by
  obtain ⟨hl,hr,hy,htp,hRel,hyL⟩ := replacementInfo hG hs h
  let Q := nb G s.right x
  let Q' := nb G t.right y
  have hQ := (releasable_support hG hs h.occupied h.releasable).2.2.2.1
  have hQ' := (releasable_support hG htp hyL hRel).2.2.2.1
  have hxQ : x ∉ Q := fun h => (mem_nb.mp h).2.ne rfl
  have hQeq : Q' = insert x (Q.erase y) := by
    apply (eq_of_subset_of_card_le _ (show (nb G t.right y).card ≤
      (insert x (Q.erase y)).card by
      rw [hQ'.2,card_insert_of_notMem (fun h => hxQ (mem_of_mem_erase h)),
        card_erase_of_mem hyQ,hQ.2])).symm
    intro a ha
    rw [hr]
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_nb.mpr ⟨mem_insert_self _ _,(mem_nb.mp hyQ).2.symm⟩
    · obtain ⟨hay,haQ⟩ := mem_erase.mp ha
      exact mem_nb.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨hay,(mem_nb.mp haQ).1⟩),
        hQ.1 _ hyQ _ haQ hay.symm⟩
  have hUn : t.right \ Q' = s.right \ Q := by
    rw [hr,hQeq]
    ext v
    simp only [mem_sdiff,mem_insert,mem_erase]
    have hh : v = y → v ∈ Q := fun e => e.symm ▸ hyQ
    have hxs : v ∈ s.right → v ≠ x :=
      fun hv he => disjoint_left.mp s.sepSides h.occupied (he ▸ hv)
    tauto
  have hOld : red G s.right = insert Q (red G (s.right \ Q)) := by
    simpa [unpacked,covered] using
      redResidual (singleton_subset_iff.mpr (redSupport hG hs h.occupied h.releasable))
  have hNew : red G t.right = insert Q' (red G (s.right \ Q)) := by
    rw [← hUn]
    simpa [unpacked,covered] using redResidual (singleton_subset_iff.mpr (redSupport hG htp hyL hRel))
  have hcov {P : Finset (Finset V)} {B : Finset V} {v : V} :
      v ∈ covered (insert B P) ↔ v ∈ B ∨ v ∈ covered P := by
    simp only [mem_covered,mem_insert]
    constructor
    · rintro ⟨D,rfl | hD,hv⟩
      · exact Or.inl hv
      · exact Or.inr ⟨D,hD,hv⟩
    · rintro (hv | ⟨D,hD,hv⟩)
      · exact ⟨B,Or.inl rfl,hv⟩
      · exact ⟨D,Or.inr hD,hv⟩
  have hNo {Y B : Finset V} (hB : Pack G B) : B ∉ red G (Y \ B) := by
    intro he
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by rw [hB.2]; decide)
    exact (mem_sdiff.mp ((red_packing (G := G) (Y \ B)).inside _ he hb)).2 hb
  constructor
  · unfold ordinary unpacked
    rw [hOld,hNew]
    ext v
    simp only [mem_sdiff,hcov]
    have he := congrArg (v ∈ ·) hUn
    simp only [mem_sdiff] at he
    tauto
  · rw [hOld,hNew,card_insert_of_notMem (hNo hQ),
      card_insert_of_notMem (show Q' ∉ red G (s.right \ Q) from hUn ▸ hNo hQ')]


lemma IsolatedO5.erase_of_notMem {Y S : Finset V} {y : V}
    (h : IsolatedO5 G Y S) (hy : y ∈ ordinary G Y) (hn : y ∉ S) :
    IsolatedO5 G (Y.erase y) S := by
  obtain ⟨hS,⟨e⟩,hAnt⟩ := h
  have hSY : S ⊆ Y.erase y := fun _ hv =>
    mem_erase.mpr ⟨fun he => hn (he ▸ hv),(mem_sdiff.mp (hS hv)).1⟩
  refine ⟨e.critical.subset_ordinary le_rfl hSY,⟨e⟩,?_⟩
  intro u hu v hv huv
  have hr := l66_preserve hy
  obtain ⟨hvO,hvS⟩ := mem_sdiff.mp hv
  obtain ⟨hvY,hvR⟩ := mem_sdiff.mp hvO
  rw [hr] at hvR
  exact hAnt u hu v (mem_sdiff.mpr
    ⟨mem_sdiff.mpr ⟨mem_of_mem_erase hvY,fun he =>
      hvR (covered_mono (subset_union_left (s₂ := red G ((ordinary G Y).erase y))) he)⟩,hvS⟩) huv





private lemma IsolatedO5.eq_of_common {Y A B : Finset V}
    (hA : IsolatedO5 G Y A) (hB : IsolatedO5 G Y B) (hne : (A ∩ B).Nonempty) : A = B := by
  have subsetOf {A B : Finset V}
      (hA : IsolatedO5 G Y A) (hB : IsolatedO5 G Y B) (hne : (A ∩ B).Nonempty) :
      A ⊆ B := by
    obtain ⟨e⟩ := hA.2.1
    by_contra hn
    have hcut := e.critical.cut_ge_four inter_subset_left hne
      (fun he => hn (he ▸ inter_subset_right))
    have he : cutEdges G A (A ∩ B) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      induction d using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨hAdj,⟨hu,hv⟩,hSep⟩ := mem_cutEdges.mp hd
        rcases hSep with ⟨huB,hvB⟩ | ⟨hvB,huB⟩
        · exact hB.2.2 _ (mem_inter.mp huB).2 _
            (mem_sdiff.mpr ⟨hA.1 hv,fun he => hvB (mem_inter.mpr ⟨hv,he⟩)⟩) hAdj
        · exact hB.2.2 _ (mem_inter.mp hvB).2 _
            (mem_sdiff.mpr ⟨hA.1 hu,fun he => huB (mem_inter.mpr ⟨hu,he⟩)⟩) hAdj.symm
    rw [he,card_empty] at hcut
    omega
  exact subset_antisymm (subsetOf hA hB hne) (subsetOf hB hA ((inter_comm A B) ▸ hne))

private lemma l66_isolated_counts {Y C : Finset V} (hC : IsolatedO5 G Y C)
    (e : O5Copy G C) (i : Fin 9) (hi : i.val < 2) :
    isolatedO5Count G (Y.erase ((BK.O5Copy.vertices e) i)) + 1 = isolatedO5Count G Y ∧
      (red G (Y.erase (e.verts i))).card = (red G Y).card + 2 := by
  classical
  let D := univ.filter (IsolatedO5 G Y)
  have hCD : C ∈ D := mem_filter.mpr ⟨mem_univ _,hC⟩
  have heq : univ.filter (IsolatedO5 G (Y.erase (e.verts i))) = D.erase C := by
    ext B
    simp only [D,mem_filter,mem_erase,mem_univ,true_and]
    constructor
    · intro hB
      exact ⟨fun he => notMem_erase _ _ (mem_sdiff.mp (hB.1 (he.symm ▸ e.mem i))).1,
        l66_no_new_of_isolated hC e i hi hB⟩
    · rintro ⟨hn,hB⟩
      apply hB.erase_of_notMem (hC.1 (e.mem i))
      exact fun hm => hn (hB.eq_of_common hC ⟨_,mem_inter.mpr ⟨hm,e.mem i⟩⟩)
  constructor
  · unfold isolatedO5Count
    rw [heq,card_erase_of_mem hCD]
    change D.card - 1 + 1 = D.card
    have hpos := card_pos.mpr ⟨C,hCD⟩
    omega
  · let L := (o5LeftRemnant i).map e.verts
    let R := o5RightRemnant.map e.verts
    have hL4 : L.card = 4 := by
      rw [card_map]
      exact (by decide : ∀ j : Fin 9, j.val < 2 → (o5LeftRemnant j).card = 4) i hi
    have hR4 : R.card = 4 := by rw [card_map]; decide
    have hL : L ⊆ C := fun _ hv => by
      obtain ⟨j,_,rfl⟩ := mem_map.mp hv
      exact e.mem j
    have hR : R ⊆ C := fun _ hv => by
      obtain ⟨j,_,rfl⟩ := mem_map.mp hv
      exact e.mem j
    have hLR : L ≠ R := by
      intro he
      have hd : Disjoint L R := by
        refine disjoint_left.mpr ?_
        intro v hl hr
        obtain ⟨j,hj,rfl⟩ := mem_map.mp hl
        obtain ⟨k,hk,he⟩ := mem_map.mp hr
        have hdis : Disjoint (o5LeftRemnant i) o5RightRemnant :=
          (by decide : ∀ j : Fin 9, Disjoint (o5LeftRemnant j) o5RightRemnant) i
        exact disjoint_left.mp hdis hj (e.verts.injective he ▸ hk)
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < L.card by rw [hL4]; decide)
      exact disjoint_left.mp hd hv (he ▸ hv)
    have hdd : Disjoint (red G Y) {L,R} := by
      refine disjoint_left.mpr ?_
      intro B hb hPair
      rcases eq_or_of_mem_pair hPair with rfl | rfl
      · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < L.card by rw [hL4]; decide)
        exact (mem_sdiff.mp (hC.1 (hL hv))).2 (mem_covered.mpr ⟨L,hb,hv⟩)
      · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < R.card by rw [hR4]; decide)
        exact (mem_sdiff.mp (hC.1 (hR hv))).2 (mem_covered.mpr ⟨R,hb,hv⟩)
    rw [l66_of_isolated hC e i hi,card_union_of_disjoint hdd,card_pair hLR]

lemma IsolatedO5.isHigh {Y C : Finset V} {y : V} (hC : IsolatedO5 G Y C)
    (e : O5Copy G C) (i : Fin 9) (hei : e.verts i = y)
    (hy5 : (nb G (ordinary G Y) y).card = 5) : i.val < 2 := by
  have hNbC : nb G C y = nb G (ordinary G Y) y := by
    refine Subset.antisymm (nb_mono hC.1 _) ?_
    intro v hv
    obtain ⟨hvO,hAdj⟩ := mem_nb.mp hv
    refine mem_nb.mpr ⟨?_,hAdj⟩
    by_contra hn
    exact hC.2.2 y (hei ▸ e.mem i) v (mem_sdiff.mpr ⟨hvO,hn⟩) hAdj
  have hh := e.degree i
  rw [hei,hNbC,hy5] at hh
  split at hh <;> omega


lemma l67_isolated_move (hG : Host G) {s t : State G} (hP : s.Primary)
    (hMin : s.isolatedO5Total ≤ t.isolatedO5Total)
    {C : Finset V} (hC : IsolatedO5 G s.left C)
    (e : O5Copy G C) (i : Fin 9) (hi : i.val < 2) {y : V}
    (hd : s.DirectReplacement t (e.verts i) y) (hyQ : y ∈ nb G s.right (e.verts i)) :
    t.isolatedO5Total = s.isolatedO5Total ∧ t.redTotal = s.redTotal ∧
      ∃ D, IsolatedO5 G t.left D ∧ y ∈ D := by
  classical
  let x := e.verts i
  obtain ⟨htL,_,hyR,htP,hyRel,hyL⟩ := replacementInfo hG hP hd
  have ⟨hRO,hRR⟩ := replacement_opposite hG hP hd hyQ
  have hRCount : isolatedO5Count G t.right = isolatedO5Count G s.right := by
    unfold isolatedO5Count
    congr 1
    ext C
    simp only [mem_filter,mem_univ,true_and,IsolatedO5,hRO]
  have hyOrd := (releasable_support hG htP hyL hyRel).1
  have hyOld : y ∉ s.left.erase x := fun hm =>
    disjoint_left.mp s.sepSides (mem_of_mem_erase hm) hyR
  have hMid : t.left.erase y = s.left.erase x := by rw [htL,erase_insert hyOld]
  obtain ⟨hCount,hRedCount⟩ := l66_isolated_counts hC e i hi
  change isolatedO5Count G (s.left.erase x) + 1 = _ at hCount
  change (red G (s.left.erase x)).card = _ at hRedCount
  have hz : ∃ D, IsolatedO5 G t.left D ∧ y ∈ D := by
    by_contra hn
    have hsub : univ.filter (IsolatedO5 G t.left) ⊆
        univ.filter (IsolatedO5 G (t.left.erase y)) := by
      intro D hD
      have hIso := (mem_filter.mp hD).2
      exact mem_filter.mpr ⟨mem_univ _,
        hIso.erase_of_notMem hyOrd (fun he => hn ⟨D,hIso,he⟩)⟩
    have hle := card_le_card hsub
    change isolatedO5Count G t.left ≤ isolatedO5Count G (t.left.erase y) at hle
    rw [hMid] at hle
    unfold State.isolatedO5Total at hMin
    rw [hRCount] at hMin
    omega
  obtain ⟨D,hD,hyD⟩ := hz
  obtain ⟨f⟩ := hD.2.1
  obtain ⟨j,hj⟩ := f.exists_vertex hyD
  have hy5 : (nb G (ordinary G t.left) y).card = 5 := by
    have hh := releasable_support hG htP hyL hyRel
    rw [← hh.2.1,hh.2.2.1]
  have hjHi := hD.isHigh f j hj hy5
  obtain ⟨hCount',hRedCount'⟩ := l66_isolated_counts hD f j hjHi
  rw [hj,hMid] at hCount' hRedCount'
  have heA : t.isolatedO5Total = s.isolatedO5Total := by
    unfold State.isolatedO5Total
    rw [hRCount,← hCount,← hCount']
  have heR : t.redTotal = s.redTotal := by
    unfold State.redTotal
    rw [hRR]
    omega
  exact ⟨heA,heR,D,hD,hyD⟩



end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def otherHigh (i : Fin 9) : Fin 9 := if i = 0 then 1 else 0
private def otherPair (i : Fin 9) : Finset (Fin 9) := if i = 0 then {7,8} else {5,6}

private lemma remnantPattern : ∀ i : Fin 9, i.val < 2 →
    o5LeftRemnant i ∪ o5RightRemnant = univ.erase i ∧
    Disjoint (o5LeftRemnant i) o5RightRemnant ∧
    (otherHigh i ∈ o5LeftRemnant i) ∧ (otherPair i ⊆ o5RightRemnant) ∧
    (otherPair i).card = 2 ∧
    (∀ l ∈ o5LeftRemnant i, ∀ r ∈ o5RightRemnant,
      o5Graph.Adj l r ↔ l = otherHigh i ∧ r ∈ otherPair i) ∧
    (∀ l ∈ (o5LeftRemnant i).erase (otherHigh i), o5Graph.Adj i l) := by
  decide

private structure DeletionPair (G : SimpleGraph V) [DecidableRel G.Adj]
    (Z C : Finset V) (x : V) where
  L : Finset V
  R : Finset V
  z : V
  K : Finset V
  Lred : L ∈ red G Z
  Rred : R ∈ red G Z
  cover : L ∪ R = C.erase x
  disj : Disjoint L R
  zL : z ∈ L
  KR : K ⊆ R
  K2 : K.card = 2
  cross : ∀ l ∈ L, ∀ r ∈ R, G.Adj l r ↔ l = z ∧ r ∈ K
  xT : ∀ l ∈ L.erase z, G.Adj x l

private def O5Copy.deletionPair {Y C : Finset V} (hC : IsolatedO5 G Y C)
    (e : O5Copy G C) (i : Fin 9) (hi : i.val < 2) :
    DeletionPair G (Y.erase (e.verts i)) C (e.verts i) := by
  obtain ⟨hCov,hdis,hz,hK,hK2,hCross,hT⟩ := remnantPattern i hi
  let L := (o5LeftRemnant i).map e.verts
  let R := o5RightRemnant.map e.verts
  let K := (otherPair i).map e.verts
  let z := e.verts (otherHigh i)
  have hred := l66_of_isolated hC e i hi
  refine ⟨L,R,z,K,?_,?_,?_,?_,?_,map_subset_map.mpr hK,?_,?_,?_⟩
  · rw [hred]; exact mem_union_right _ (mem_insert_self _ _)
  · rw [hred]; exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
  · change (o5LeftRemnant i).map e.verts ∪ o5RightRemnant.map e.verts = _
    rw [← map_union,hCov,map_erase,e.setEq]
  · apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hv
    obtain ⟨b,hb,he⟩ := mem_map.mp hw
    exact disjoint_left.mp hdis ha (e.verts.injective he ▸ hb)
  · exact mem_map.mpr ⟨_,hz,rfl⟩
  · rwa [card_map]
  · intro u hu v hv
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hv
    rw [e.adjSpec,hCross _ ha _ hb]
    constructor
    · rintro ⟨rfl,hb⟩
      exact ⟨rfl,mem_map.mpr ⟨b,hb,rfl⟩⟩
    · intro ⟨h1,h2⟩
      obtain ⟨b',hb',he⟩ := mem_map.mp h2
      exact ⟨e.verts.injective h1,e.verts.injective he ▸ hb'⟩
  · intro u hu
    have huu : u ∈ ((o5LeftRemnant i).erase (otherHigh i)).map e.verts := by rwa [map_erase]
    obtain ⟨a,ha,rfl⟩ := mem_map.mp huu
    exact (e.adjSpec _ _).mpr (hT _ ha)

namespace DeletionPair

variable {Z C C' : Finset V} {x y : V}

private def edges (p : DeletionPair G Z C x) : Finset (Sym2 V) :=
  p.K.image (Sym2.mk p.z)

private lemma edges_card (p : DeletionPair G Z C x) : p.edges.card = 2 := by
  unfold edges
  rw [card_image_of_injective, p.K2]
  intro a b h
  rcases Sym2.eq_iff.mp h with h | h
  · exact h.2
  · exact h.2.trans h.1

private lemma edges_subset (p : DeletionPair G Z C x)
    {F : Finset (Finset V)} {U : Finset V} (hF : Packing G U F)
    (hl : p.L ∈ F) (hr : p.R ∈ F) :
    p.edges ⊆ packingCrossEdges G U F := by
  intro e he
  obtain ⟨v,hv,rfl⟩ := mem_image.mp he
  have hvR := p.KR hv
  exact crossMem hF hl p.zL (hF.inside _ hr hvR)
    (fun he => disjoint_left.mp p.disj he hvR) ((p.cross _ p.zL _ hvR).mpr ⟨rfl,hv⟩)

private lemma pairs_eq_of_overlap (p : DeletionPair G Z C x) (q : DeletionPair G Z C' y)
    (hOverlap : (({p.L,p.R} : Finset (Finset V)) ∩ {q.L,q.R}).Nonempty) :
    ({p.L,p.R} : Finset (Finset V)) = {q.L,q.R} := by
  let P : Finset (Finset V) := {p.L,p.R}
  let Q : Finset (Finset V) := {q.L,q.R}
  let R := red G Z
  have hp : P ⊆ R := by
    intro A hA
    rcases eq_or_of_mem_pair hA with rfl | rfl
    · exact p.Lred
    · exact p.Rred
  have hq : Q ⊆ R := by
    intro A hA
    rcases eq_or_of_mem_pair hA with rfl | rfl
    · exact q.Lred
    · exact q.Rred
  have neq {B : Finset V} {w : V} (a : DeletionPair G Z B w) : a.L ≠ a.R :=
    fun he => disjoint_left.mp a.disj a.zL (he ▸ a.zL)
  have hp2 : P.card = 2 := card_pair (neq p)
  have hq2 : Q.card = 2 := card_pair (neq q)
  let S := P ∪ Q
  have hS : S ⊆ R := union_subset hp hq
  have hS3 : S.card ≤ 3 := by
    have hc := card_union_add_card_inter P Q
    have ht : 0 < (P ∩ Q).card := card_pos.mpr hOverlap
    change S.card + _ = _ at hc
    omega
  have hE := selectedCrossBound (feasible_of_maximizing
     (red_packing (G := G) Z) (red_maximizes (G := G) Z)) hS
  let U := unpacked Z (R \ S)
  have hRes : R \ (R \ S) = S := by
    ext A
    simp only [mem_sdiff]
    exact ⟨by tauto,fun hv => ⟨hS hv,fun he => he.2 hv⟩⟩
  have hPS : Packing G U S := by
    rw [← hRes]
    exact (red_packing (G := G) Z).residual sdiff_subset
  have hPL : p.L ∈ S := mem_union_left _ (mem_insert_self _ _)
  have hPR : p.R ∈ S := mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
  have hQL : q.L ∈ S := mem_union_right _ (mem_insert_self _ _)
  have hQR : q.R ∈ S := mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
  by_contra hPQ
  have hd : Disjoint p.edges q.edges := by
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨b,hb,heq⟩ := mem_image.mp he'
    have hr : a ∈ p.R := p.KR ha
    have hr' : b ∈ q.R := q.KR hb
    have eq {A B : Finset V} (hA : A ∈ S) (hB : B ∈ S) {v : V}
        (hvA : v ∈ A) (hvB : v ∈ B) : A = B := by
      by_contra hn
      exact disjoint_left.mp (hPS.disjoint A hA B hB hn) hvA hvB
    rcases Sym2.eq_iff.mp heq with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have hL := eq hPL hQL p.zL (h1 ▸ q.zL)
      have hR := eq hPR hQR hr (h2 ▸ hr')
      exact hPQ (by rw [hL,hR])
    · have hL := eq hPL hQR p.zL (h2 ▸ hr')
      have hR := eq hPR hQL hr (h1 ▸ q.zL)
      exact hPQ (by rw [hL,hR, pair_comm])
  have hle := card_le_card (union_subset
    (p.edges_subset hPS hPL hPR) (q.edges_subset hPS hQL hQR))
  rw [card_union_of_disjoint hd,p.edges_card,q.edges_card] at hle
  change 4 ≤ (packingCrossEdges G U S).card at hle
  change (packingCrossEdges G U S).card ≤ S.card at hE
  omega

private lemma left_eq_of_pairs_eq (p : DeletionPair G Z C x) (q : DeletionPair G Z C' y)
    (he : ({p.L,p.R} : Finset (Finset V)) = {q.L,q.R}) :
    p.L = q.L ∧ p.z = q.z := by
  have hne {B : Finset V} {w : V} (a : DeletionPair G Z B w) : a.L ≠ a.R :=
    fun he => disjoint_left.mp a.disj a.zL (he ▸ a.zL)
  have hL : p.L = q.L ∨ p.L = q.R := eq_or_of_mem_pair (he ▸ mem_insert_self _ _)
  have hR : p.R = q.L ∨ p.R = q.R := eq_or_of_mem_pair
    (he ▸ mem_insert_of_mem (mem_singleton_self _))
  rcases hL with hL | hL
  · have hR := hR.resolve_left (fun h => hne p (hL.trans h.symm))
    refine ⟨hL,?_⟩
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < p.K.card by rw [p.K2]; decide)
    exact ((q.cross _ (hL ▸ p.zL) _ (hR ▸ p.KR hv)).mp
      ((p.cross _ p.zL _ (p.KR hv)).mpr ⟨rfl,hv⟩)).1
  · have hR := hR.resolve_right (fun h => hne p (hL.trans h.symm))
    have hpc : ∀ v ∈ p.K, v = q.z := by
      intro v hv
      exact ((q.cross _ (hR ▸ p.KR hv) _ (hL ▸ p.zL)).mp
        (((p.cross _ p.zL _ (p.KR hv)).mpr ⟨rfl,hv⟩).symm)).1
    have hCard := card_le_card (s := p.K) (t := {q.z}) (fun v hv =>
      mem_singleton.mpr (hpc v hv))
    rw [p.K2,card_singleton] at hCard
    omega

end DeletionPair

theorem l67_disjoint_remnants {s t : State G} {C D : Finset V}
    (hC : IsolatedO5 G s.left C) (hD : IsolatedO5 G t.left D)
    (e : O5Copy G C) (f : O5Copy G D) (i j : Fin 9) (hi : i.val < 2) (hj : j.val < 2)
    (hmid : t.left.erase (f.verts j) = s.left.erase (e.verts i))
    (hxy : G.Adj (e.verts i) (f.verts j)) (hyR : f.verts j ∈ s.right)
    (hxE : s.ExposedLeft (e.verts i)) :
    Disjoint (C.erase (e.verts i)) (D.erase (f.verts j)) := by
  let x := e.verts i
  let y := f.verts j
  let Z := s.left.erase x
  let p := e.deletionPair hC i hi
  let q : DeletionPair G Z D y := by
    change DeletionPair G (s.left.erase (e.verts i)) D (f.verts j)
    rw [← hmid]
    exact f.deletionPair hD j hj
  apply disjoint_left.mpr
  intro v hv hw
  have hpv : v ∈ p.L ∨ v ∈ p.R := mem_union.mp (p.cover.symm ▸ hv)
  have hqv : v ∈ q.L ∨ v ∈ q.R := mem_union.mp (q.cover.symm ▸ hw)
  have eq {A B : Finset V} (hA : A ∈ red G Z) (hB : B ∈ red G Z)
      (hvA : v ∈ A) (hvB : v ∈ B) : A = B := by
    by_contra hn
    exact disjoint_left.mp ((red_packing (G := G) Z).disjoint A hA B hB hn) hvA hvB
  have hMeet : (({p.L,p.R} : Finset (Finset V)) ∩ {q.L,q.R}).Nonempty := by
    have mk {A B : Finset V} (hA : A ∈ ({p.L,p.R} : Finset (Finset V)))
        (hB : B ∈ ({q.L,q.R} : Finset (Finset V))) (he : A = B) :
        (({p.L,p.R} : Finset (Finset V)) ∩ {q.L,q.R}).Nonempty :=
      ⟨A,mem_inter.mpr ⟨hA,he.symm ▸ hB⟩⟩
    rcases hpv with hpv | hpv <;> rcases hqv with hqv | hqv
    · exact mk (mem_insert_self _ _) (mem_insert_self _ _) (eq p.Lred q.Lred hpv hqv)
    · exact mk (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
        (eq p.Lred q.Rred hpv hqv)
    · exact mk (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
        (eq p.Rred q.Lred hpv hqv)
    · exact mk (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
        (eq p.Rred q.Rred hpv hqv)
  have hePair : ({p.L,p.R} : Finset (Finset V)) = {q.L,q.R} := DeletionPair.pairs_eq_of_overlap p q hMeet
  have heSig : p.L = q.L ∧ p.z = q.z := DeletionPair.left_eq_of_pairs_eq p q hePair
  have heL := heSig.1
  have hez := heSig.2
  let T := p.L.erase p.z
  have hT : T = q.L.erase q.z := by dsimp [T]; rw [heL,hez]
  have hSL : p.L ⊆ s.left := ((red_packing (G := G) Z).inside _ p.Lred).trans (erase_subset _ _)
  have xL : x ∈ s.left := (mem_sdiff.mp (hC.1 (e.mem i))).1
  have xT : x ∉ T := fun he => notMem_erase _ _ ((red_packing (G := G) Z).inside _ p.Lred (mem_of_mem_erase he))
  have yU : y ∉ insert x T := fun he => disjoint_left.mp s.sepSides
    ((insert_subset xL ((erase_subset _ _).trans hSL)) he) hyR
  have hPack : Pack G (insert x T) := by
    have hR := (red_packing (G := G) Z).blocks _ p.Lred
    refine ⟨(hR.1.sub (erase_subset _ _)).insert (fun u hu _ => p.xT u hu),?_⟩
    rw [card_insert_of_notMem xT,card_erase_of_mem p.zL,hR.2]
  have hyAll : ∀ u ∈ insert x T, G.Adj y u := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact hxy.symm
    · exact q.xT u (hT ▸ hu)
  have hFive : Five G (insert y (insert x T)) :=
    ⟨hPack.1.insert (fun u hu _ => hyAll u hu),by rw [card_insert_of_notMem yU,hPack.2]⟩
  exact hxE _ _ ⟨insert_subset xL ((erase_subset _ _).trans hSL),hPack,
    insert y (insert x T),hFive,subset_insert _ _,rfl⟩ (mem_insert_self _ _)

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A high of an isolated ordinary copy of `O₅`. -/
def State.IsolatedHigh (s : State G) (x : V) : Prop :=
  ∃ C, IsolatedO5 G s.left C ∧ ∃ e : O5Copy G C,
    ∃ i : Fin 9, i.val < 2 ∧ e.verts i = x



lemma State.IsolatedHigh.props {s : State G} {x : V} (hx : s.IsolatedHigh x)
    (hG : Host G) (hs : s.Primary) (hf : s.vacancies = ∅) (hshare : s.SharesSupport) :
    x ∈ s.left ∧ s.ReleasableLeft x ∧ s.ExposedLeft x ∧ s.FreeLeft x := by
  obtain ⟨C,hC,e,i,hi,rfl⟩ := hx
  have hS : C ⊆ s.left := fun _ hv => (mem_sdiff.mp (hC.1 hv)).1
  have h5 : (nb G C (e.verts i)).card = 5 := by rw [e.degree,if_pos hi]
  have hp := (s.critical_degrees hG hs e.critical le_rfl hS (e.mem i)).2.2.2.2.1 h5
  obtain ⟨_,h0,h1⟩ := l64 hG hs hf le_rfl hS e hshare
  have hI : i = 0 ∨ i = 1 := by
    by_cases h0 : i.val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by omega))
  have he := hI.elim (fun h => h.symm ▸ h0) (fun h => h.symm ▸ h1)
  refine ⟨hS (e.mem i),hp.1,he,?_⟩
  intro D hD _ hxD
  obtain ⟨Q,hQ,hxQ⟩ := present_occupant_pack hG hD (mem_inter.mpr ⟨hS (e.mem i),hxD⟩)
  exact he Q D hQ hxQ

lemma State.IsolatedHigh.contact_triangles {s : State G} {x : V}
    (hx : s.IsolatedHigh x) (hG : Host G) (hs : s.Primary)
    {v : V} (hv : v ∈ s.left) (hAdj : G.Adj x v) :
    ∃ w ∈ s.left, G.Adj x w ∧ G.Adj v w := by
  obtain ⟨C,hC,e,i,hi,rfl⟩ := hx
  have hS : C ⊆ s.left := fun _ hv => (mem_sdiff.mp (hC.1 hv)).1
  have h5 : (nb G C (e.verts i)).card = 5 := by rw [e.degree,if_pos hi]
  have hEq := ((s.critical_degrees hG hs e.critical le_rfl hS (e.mem i)).2.2.2.2.1 h5).2
  have hvC := mem_nb.mp (hEq.symm ▸ mem_nb.mpr ⟨hv,hAdj⟩)
  obtain ⟨k,rfl⟩ := e.exists_vertex hvC.1
  have hPattern : ∀ i k : Fin 9, i.val < 2 → o5Graph.Adj i k →
      ∃ j : Fin 9, o5Graph.Adj i j ∧ o5Graph.Adj k j := by decide
  obtain ⟨j,ha,hb⟩ := hPattern i k hi ((e.adjSpec _ _).mp hvC.2)
  exact ⟨e.verts j,hS (e.mem j),(e.adjSpec _ _).mpr ha,(e.adjSpec _ _).mpr hb⟩

lemma support_five (hG : Host G) {s : State G} (hs : s.Primary) {x : V}
    (hx : x ∈ s.left) (hr : s.ReleasableLeft x) :
    Five G (insert x (nb G s.right x)) := by
  have hQ := (releasable_support hG hs hx hr).2.2.2.1
  exact ⟨hQ.1.insert (fun _ hv _ => (mem_nb.mp hv).2),
    by rw [card_insert_of_notMem (fun hv => (mem_nb.mp hv).2.ne rfl),hQ.2]⟩

lemma IsolatedO5.contacts_inside (hG : Host G) {s : State G} (hs : s.Primary)
    {C : Finset V} (hC : IsolatedO5 G s.left C)
    (e : O5Copy G C) (i : Fin 9) (hi : i.val < 2) :
    nb G s.left (e.verts i) ⊆ C := by
  have hS : C ⊆ s.left := hC.1.trans sdiff_subset
  have h5 : (nb G C (e.verts i)).card = 5 := by rw [e.degree,if_pos hi]
  rw [← ((s.critical_degrees hG hs e.critical le_rfl hS (e.mem i)).2.2.2.2.1 h5).2]
  exact nb_sub _ _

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

lemma replacement_isolated_high (hG : Host G) {s t : State G} (hs : s.Primary) {x y : V}
    (hd : s.DirectReplacement t x y) {C : Finset V}
    (hC : IsolatedO5 G t.left C) (hyC : y ∈ C) : t.IsolatedHigh y := by
  obtain ⟨_,_,_,htP,hyRel,hyL⟩ := replacementInfo hG hs hd
  have hy5 : (nb G (ordinary G t.left) y).card = 5 := by
    have hh := releasable_support hG htP hyL hyRel
    rw [← hh.2.1,hh.2.2.1]
  obtain ⟨e⟩ := hC.2.1
  obtain ⟨i,he⟩ := e.exists_vertex hyC
  exact ⟨C,hC,e,i,hC.isHigh e i he hy5,he⟩

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma countReps {T L : Type} [DecidableEq T] [DecidableEq L]
    {P R : Finset V} (hPR : P ⊆ R) (type : V → T) (label : V → L)
    (ht : P.image type = R.image type) (hl : Set.InjOn label (P : Set V))
    {x y : V} (hx : x ∈ P) (hy : y ∈ P) (hxy : x ≠ y) (hType : type x = type y)
    (hbound : ∀ t ∈ R.image type, (R.filter (fun v => type v = t)).card ≤ 3)
    (hthree : ∀ l ∈ P.image label, 3 ≤ (R.filter (fun v => label v = l)).card) :
    False := by
  have hlt : (P.image type).card < P.card := by
    have hle := card_image_le (s := P) (f := type)
    by_contra hn
    exact hxy (card_image_iff.mp (show (P.image type).card = P.card by omega) hx hy hType)
  have hUpper : R.card ≤ 3 * (R.image type).card := by
    rw [card_eq_sum_card_image type R]
    have he := sum_le_sum (s := R.image type) hbound
    simpa only [sum_const_nat (fun _ _ => rfl),Nat.mul_comm] using he
  have hLower : 3 * (P.image label).card ≤ R.card := by
    have hs : P.image label ⊆ R.image label := image_mono label hPR
    have h1 := sum_le_sum (s := P.image label) hthree
    have h2 := sum_le_sum_of_subset_of_nonneg hs (fun l _ _ => Nat.zero_le
      ((R.filter (fun v => label v = l)).card))
    rw [← card_eq_sum_card_image label R] at h2
    exact (by simpa only [sum_const_nat (fun _ _ => rfl),Nat.mul_comm] using h1.trans h2)
  rw [card_image_of_injOn hl] at hLower
  rw [← ht] at hUpper
  omega

set_option maxHeartbeats 1000000 in
/-- A representative type can contain at most three independent vertices. -/
lemma typeCard (hG : Host G) {T I K R : Finset V}
    (hT : Clq G T) (ht3 : T.card = 3)
    (hp : Clq G (I ∪ K)) (hi2 : I.card = 2) (hk2 : K.card = 2)
    (hik : Disjoint I K) (htp : Disjoint T (I ∪ K))
    (htR : Disjoint T R) (hpR : Disjoint (I ∪ K) R)
    (hAnti : Anticomplete G T (I ∪ K)) (hr : Anticomplete G R R)
    (hNeighbors : ∀ u ∈ R, nb G (T ∪ (I ∪ K)) u = T ∪ I ∨
      nb G (T ∪ (I ∪ K)) u = T ∪ K)
    (hi : ∃ u ∈ R, nb G (T ∪ (I ∪ K)) u = T ∪ I)
    (hk : ∃ u ∈ R, nb G (T ∪ (I ∪ K)) u = T ∪ K) : R.card ≤ 3 := by
  by_contra hn
  obtain ⟨u,hu,huI⟩ := hi
  obtain ⟨v,hv,hvK⟩ := hk
  have unequal : T ∪ I ≠ T ∪ K := by
    intro he
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < I.card by rw [hi2]; decide)
    rcases mem_union.mp (he ▸ mem_union_right T hw) with hwT | hwK
    · exact disjoint_left.mp htp hwT (mem_union_left _ hw)
    · exact disjoint_left.mp hik hw hwK
  have huv : u ≠ v := fun he => unequal (huI.symm.trans (he.symm ▸ hvK))
  obtain ⟨A,hA,hAR,hA4⟩ := exists_subsuperset_card_eq
    (show ({u,v} : Finset V) ⊆ R from insert_subset hu (singleton_subset_iff.mpr hv))
    (by rw [card_pair huv]; decide) (show 4 ≤ R.card by omega)
  let U := A.filter (fun u => nb G (T ∪ (I ∪ K)) u = T ∪ I)
  let Z := A \ U
  have hUA : U ⊆ A := filter_subset _ _
  have hZA : Z ⊆ A := sdiff_subset
  have hUZ : U ∪ Z = A := union_sdiff_of_subset hUA
  have hnU (u : V) (hu : u ∈ U) : nb G (T ∪ (I ∪ K)) u = T ∪ I :=
    (mem_filter.mp hu).2
  have hnZ (u : V) (hu : u ∈ Z) : nb G (T ∪ (I ∪ K)) u = T ∪ K :=
    (hNeighbors u (hAR (hZA hu))).resolve_left (fun h => (mem_sdiff.mp hu).2
      (mem_filter.mpr ⟨hZA hu,h⟩))
  have hBase (a : V) (ha : a ∈ U ∪ Z) : a ∈ R := hAR (hUZ ▸ ha)
  have hUR : U.Nonempty := ⟨u,mem_filter.mpr ⟨hA (mem_insert_self _ _),huI⟩⟩
  have hZR : Z.Nonempty := ⟨v,mem_sdiff.mpr
    ⟨hA (mem_insert_of_mem (mem_singleton_self _)),fun h => unequal ((hnU _ h).symm.trans hvK)⟩⟩
  have adjSome {a b : V} (hb : b ∈ T ∪ (I ∪ K)) :
      (a ∈ U → (G.Adj a b ↔ b ∈ T ∪ I)) ∧
      (a ∈ Z → (G.Adj a b ↔ b ∈ T ∪ K)) := by
    constructor
    · intro ha
      have h := congrArg (b ∈ ·) (hnU _ ha)
      simpa only [mem_nb,hb,true_and] using Iff.of_eq h
    · intro ha
      have h := congrArg (b ∈ ·) (hnZ _ ha)
      simpa only [mem_nb,hb,true_and] using Iff.of_eq h
  apply hG.l65 (T := T) (I := I) (K := K) (U := U) (Z := Z)
  refine ⟨ht3,hi2,hk2,hUZ.symm ▸ hA4,hUR,hZR,hik,disjoint_sdiff,htp,
    htR.mono_right (fun _ h => hBase _ h),hpR.mono_right (fun _ h => hBase _ h),
    ?_,?_,?_,?_,?_⟩
  · intro t ht
    ext w
    simp only [mem_nb,mem_union,mem_erase]
    have hP : w ∈ I ∨ w ∈ K → ¬ G.Adj t w :=
      fun h => hAnti _ ht _ (mem_union.mpr h)
    have hT : w ∈ T → (G.Adj t w ↔ w ≠ t) :=
      fun hw => ⟨fun h => h.ne.symm,fun h => hT _ ht _ hw h.symm⟩
    have hu : w ∈ U → G.Adj t w := fun hw =>
      (((adjSome (mem_union_left _ ht)).1 hw).mpr (mem_union_left _ ht)).symm
    have hz : w ∈ Z → G.Adj t w := fun hw =>
      (((adjSome (mem_union_left _ ht)).2 hw).mpr (mem_union_left _ ht)).symm
    tauto
  · intro a ha
    ext w
    simp only [mem_nb,mem_union,mem_erase]
    have hTc : w ∈ T → ¬ G.Adj a w := fun hw he => hAnti _ hw _ (mem_union_left _ ha) he.symm
    have hPc : w ∈ I ∨ w ∈ K → (G.Adj a w ↔ w ≠ a) := fun h =>
      ⟨fun he => he.ne.symm,fun hn => hp _ (mem_union_left _ ha) _ (mem_union.mpr h) hn.symm⟩
    have hu : w ∈ U → G.Adj a w := fun hw =>
      (((adjSome (mem_union_right _ (mem_union_left _ ha))).1 hw).mpr (mem_union_right _ ha)).symm
    have hz : w ∈ Z → ¬ G.Adj a w := fun hw he => by
      have hh := ((adjSome (mem_union_right _ (mem_union_left _ ha))).2 hw).mp he.symm
      exact (mem_union.mp hh).elim (fun he => disjoint_left.mp htp he (mem_union_left _ ha))
        (fun he => disjoint_left.mp hik ha he)
    tauto
  · intro a ha
    ext w
    simp only [mem_nb,mem_union,mem_erase]
    have hTc : w ∈ T → ¬ G.Adj a w := fun hw he => hAnti _ hw _ (mem_union_right _ ha) he.symm
    have hPc : w ∈ I ∨ w ∈ K → (G.Adj a w ↔ w ≠ a) := fun h =>
      ⟨fun he => he.ne.symm,fun hn => hp _ (mem_union_right _ ha) _ (mem_union.mpr h) hn.symm⟩
    have hz : w ∈ Z → G.Adj a w := fun hw =>
      (((adjSome (mem_union_right _ (mem_union_right _ ha))).2 hw).mpr (mem_union_right _ ha)).symm
    have hu : w ∈ U → ¬ G.Adj a w := fun hw he => by
      have hh := ((adjSome (mem_union_right _ (mem_union_right _ ha))).1 hw).mp he.symm
      exact (mem_union.mp hh).elim (fun he => disjoint_left.mp htp he (mem_union_right _ ha))
        (fun he => disjoint_left.mp hik he ha)
    tauto
  · intro a ha
    ext w
    simp only [mem_nb,mem_union]
    have hr' : w ∈ U ∨ w ∈ Z → ¬ G.Adj a w :=
      fun hw => hr _ (hBase _ (mem_union_left _ ha)) _ (hBase _ (mem_union.mpr hw))
    have hw : w ∈ T ∨ w ∈ I ∨ w ∈ K → (G.Adj a w ↔ w ∈ T ∨ w ∈ I) := fun hw =>
      by simpa only [mem_union] using (adjSome (mem_union.mpr (hw.imp id mem_union.mpr))).1 ha
    tauto
  · intro a ha
    ext w
    simp only [mem_nb,mem_union]
    have hr' : w ∈ U ∨ w ∈ Z → ¬ G.Adj a w :=
      fun hw => hr _ (hBase _ (mem_union_right _ ha)) _ (hBase _ (mem_union.mpr hw))
    have hw : w ∈ T ∨ w ∈ I ∨ w ∈ K → (G.Adj a w ↔ w ∈ T ∨ w ∈ K) := fun hw =>
      by simpa only [mem_union] using (adjSome (mem_union.mpr (hw.imp id mem_union.mpr))).2 ha
    tauto

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma o5_orient_left (s : State G) (b : Bool) : (s.orient b).left = s.side b := by
  cases b <;> rfl

lemma o5_orient_right (s : State G) (b : Bool) : (s.orient b).right = s.side (!b) := by
  cases b <;> rfl

lemma o5_orient_vacancies (s : State G) (b : Bool) : (s.orient b).vacancies = s.vacancies := by
  cases b <;> rfl

lemma o5_orient_primary {s : State G} (b : Bool) (hs : s.Primary) : (s.orient b).Primary := by
  cases b
  · exact hs
  · exact primary_swap hs

lemma o5_orient_a (s : State G) (b : Bool) : (s.orient b).isolatedO5Total = s.isolatedO5Total := by
  cases b
  · rfl
  · exact Nat.add_comm _ _

lemma o5_orient_r (s : State G) (b : Bool) : (s.orient b).redTotal = s.redTotal := by
  cases b
  · rfl
  · exact Nat.add_comm _ _

lemma o5_orient_twice (s : State G) (b : Bool) : (s.orient b).orient b = s := by
  cases b <;> cases s <;> rfl


lemma l67_choice_on (hG : Host G) {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {root base s : State G} (hAd : I.Admissible H root) (b : Bool)
    (hs : I.BalancedState H root base s) (hShare : (s.orient b).SharesSupport)
    {x : V} (hx : (s.orient b).IsolatedHigh x) :
    ∃ y ∈ nb G (s.orient b).right x, UniversalIn (G := G) ((s.orient b).supportClass x) y ∧
      ∃ t, I.BalancedState H root base t ∧ (s.orient b).DirectReplacement (t.orient b) x y := by
  have hP := o5_orient_primary b (F.primary s hs.1.1)
  have hf := (o5_orient_vacancies s b).trans hs.1.2.2.2.2.2
  obtain ⟨hxL,hRel,_,hFree⟩ := hx.props hG hP hf hShare
  let D := (s.orient b).supportClass x
  have hK := support_five hG hP hxL hRel
  have h5 : 5 ≤ D.card := hK.2 ▸ card_le_card (FiveReach.subset_class .refl hK)
  have hAct := F.active_free_support_orient hG hs.1.1 hs.1.2.2.2.2.2 b hxL hFree hRel
  have hSmall := I.l57_small_choices hG ha hTips hAd hs b hxL hFree hRel
  let A := s.side (!b) ∩ F.balanceChoices H M (!b,D)
  change (∀ y ∈ A, UniversalIn (G := G) D y ∧
    ∃ t, I.BalancedState H root base t ∧ (s.orient b).DirectReplacement (t.orient b) x y) ∧
    (D.card = 5 → 2 ≤ A.card) ∧
    (D.card = 6 → A.Nonempty ∨
      Clq G D ∧ ∃ z, s.side b ∩ D = {x,z} ∧ z ≠ x ∧ z ∈ M.marks b ∧
        ∀ w ∈ s.side b, ¬ (G.Adj x w ∧ G.Adj z w)) at hSmall
  have fromSmall (hA : A.Nonempty) :
      ∃ y ∈ nb G (s.orient b).right x, UniversalIn (G := G) D y ∧
        ∃ t, I.BalancedState H root base t ∧ (s.orient b).DirectReplacement (t.orient b) x y := by
    obtain ⟨y,hy⟩ := hA
    have hh := hSmall.1 y hy
    exact ⟨y,hAct.2 ▸ mem_inter.mpr ⟨(mem_inter.mp hy).1,hh.1.1⟩,hh⟩
  by_cases hn : D.card = 5
  · exact fromSmall (card_pos.mp (by have := hSmall.2.1 hn; omega))
  by_cases hn' : D.card = 6
  · rcases hSmall.2.2 hn' with hA | ⟨hCl,z,hz,hne,_,hmiss⟩
    · exact fromSmall hA
    have hzD : z ∈ s.side b ∩ D := hz.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have hxD : x ∈ s.side b ∩ D := hz.symm ▸ mem_insert_self _ _
    obtain ⟨w,hw,ha,hb⟩ := hx.contact_triangles hG hP ((o5_orient_left s b).symm ▸ (mem_inter.mp hzD).1)
      (hCl x (mem_inter.mp hxD).2 z (mem_inter.mp hzD).2 hne.symm)
    exact (hmiss w (o5_orient_left s b ▸ hw) ⟨ha,hb⟩).elim
  have h7 : 7 ≤ D.card := by omega
  have hCount := I.l53_support_count hG hAd.1 ha hTips hs.1.1 hs.1.2.2.1 hs.1.2.2.2.1 hs.1.2.2.2.2.2
    b hxL hFree hRel (P := {x})
    (by intro z hz; rw [mem_singleton.mp hz]; exact ⟨hxL,hFree,hRel,rfl⟩)
  change ({x} : Finset V).card ≤
    (nb G (s.orient b).right x \ (H (!b) ∪ M.marks (!b))).card at hCount
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (nb G (s.orient b).right x \ (H (!b) ∪ M.marks (!b))).card by
    rw [card_singleton] at hCount; exact hCount)
  obtain ⟨hyQ,hyNo⟩ := mem_sdiff.mp hy
  exact ⟨y,hyQ,I.l57_large_choice hG ha hTips hs b hxL hFree hRel hyQ
    (fun he => hyNo (mem_union_left _ he)) (fun he => hyNo (mem_union_right _ he)) h7⟩



lemma l67_isolated_support_on (hG : Host G) {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {root base s : State G} (hAd : I.Admissible H root) (b : Bool)
    (hs : I.ReducedState H root base s) (hShare : (s.orient b).SharesSupport)
    {x : V} (hx : (s.orient b).IsolatedHigh x) :
    (s.orient b).supportClass x = insert x (nb G (s.orient b).right x) := by
  have hsP := o5_orient_primary b (F.primary s hs.1.1.1)
  have hsF := (o5_orient_vacancies s b).trans hs.1.1.2.2.2.2.2
  obtain ⟨hxL,hxR,hxE,hxFree⟩ := hx.props hG hsP hsF hShare
  have hxU := (F.l48_potential_universal hG ha hTips hs.1.1.1 hs.1.1.2.2.1 hs.1.1.2.2.2.2.2
    b hxL hxFree hxR).1
  obtain ⟨y,hyQ,hyU,t,ht,hd⟩ := l67_choice_on hG I ha hTips hAd b hs.1 hShare hx
  obtain ⟨C,hC,e,i,hi,rfl⟩ := hx
  have hMin : (s.orient b).isolatedO5Total ≤ (t.orient b).isolatedO5Total := by
    rw [o5_orient_a,o5_orient_a]
    exact hs.2.1 _ ht
  obtain ⟨_,_,D,hD,hyD⟩ := l67_isolated_move hG hsP hMin hC e i hi hd hyQ
  obtain ⟨htL,_,hyR,htP,hyRel,hyL⟩ := replacementInfo hG hsP hd
  have hy5 : (nb G (ordinary G (t.orient b).left) y).card = 5 := by
    have hh := releasable_support hG htP hyL hyRel
    rw [← hh.2.1,hh.2.2.1]
  obtain ⟨f⟩ := hD.2.1
  obtain ⟨j,hj⟩ := f.exists_vertex hyD
  have hjHi := hD.isHigh f j hj hy5
  have hMid : (t.orient b).left.erase y = (s.orient b).left.erase (e.verts i) := by
    rw [htL,erase_insert (fun hm =>
      disjoint_left.mp (s.orient b).sepSides (mem_of_mem_erase hm) hyR)]
  have hdj : Disjoint (C.erase (e.verts i)) (D.erase y) := by
    rw [← hj]
    exact l67_disjoint_remnants hC hD e f i j hi hjHi (by rwa [hj]) (by
      rw [hj]; exact (mem_nb.mp hyQ).2) (hj.symm ▸ hyR) hxE
  have hNo (v : V) (hv : v ∈ (s.orient b).left.erase (e.verts i))
      (h1 : G.Adj (e.verts i) v) (h2 : G.Adj y v) : False := by
    have hvT : v ∈ (t.orient b).left.erase y := hMid.symm ▸ hv
    have h1' := hC.contacts_inside hG hsP e i hi (mem_nb.mpr ⟨mem_of_mem_erase hv,h1⟩)
    have h2' := hD.contacts_inside hG htP f j hjHi
      (mem_nb.mpr ⟨mem_of_mem_erase hvT, hj.symm ▸ h2⟩)
    exact disjoint_left.mp hdj (mem_erase.mpr ⟨(mem_erase.mp hv).1,h1'⟩)
      (mem_erase.mpr ⟨(mem_erase.mp hvT).1,h2'⟩)
  have hQ := (F.active_free_support_orient hG hs.1.1.1 hs.1.1.2.2.2.2.2 b hxL hxFree hxR).2
  refine Subset.antisymm ?_ (FiveReach.subset_class .refl (support_five hG hsP hxL hxR))
  intro v hv
  have hvY : v ∈ (s.orient b).left ∨ v ∈ (s.orient b).right := by
    have h := (show v ∈ (s.orient b).left ∪ (s.orient b).right ∪ (s.orient b).vacancies from (s.orient b).cover.symm ▸ mem_univ _)
    simpa only [hsF,union_empty,mem_union] using h
  rcases hvY with hvL | hvR
  · by_cases he : v = e.verts i
    · exact mem_insert.mpr (Or.inl he)
    have hne : v ≠ y := fun he => disjoint_left.mp (s.orient b).sepSides hvL (he.symm ▸ hyR)
    exact (hNo v (mem_erase.mpr ⟨he,hvL⟩) (hxU.2 v hv he) (hyU.2 v hv hne)).elim
  · exact mem_insert_of_mem (hQ ▸ mem_inter.mpr ⟨o5_orient_right s b ▸ hvR,hv⟩)



lemma l67_two_choices_on (hG : Host G) {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {root base s : State G} (hAd : I.Admissible H root) (b : Bool)
    (hs : I.ReducedState H root base s) (hShare : (s.orient b).SharesSupport)
    {x : V} (hx : (s.orient b).IsolatedHigh x) :
    ∃ Y : Finset V, 2 ≤ Y.card ∧ Y ⊆ nb G (s.orient b).right x ∧
      ∀ y ∈ Y, ∃ t, I.BalancedState H root base t ∧ (s.orient b).DirectReplacement (t.orient b) x y := by
  have hP := o5_orient_primary b (F.primary s hs.1.1.1)
  have hf := (o5_orient_vacancies s b).trans hs.1.1.2.2.2.2.2
  obtain ⟨hxL,hRel,_,hFree⟩ := hx.props hG hP hf hShare
  let D := (s.orient b).supportClass x
  have he := l67_isolated_support_on hG I ha hTips hAd b hs hShare hx
  have hD5 : D.card = 5 := by
    change ((s.orient b).supportClass x).card = 5
    rw [he]
    exact (support_five hG hP hxL hRel).2
  have hAct := F.active_free_support_orient hG hs.1.1.1 hs.1.1.2.2.2.2.2 b hxL hFree hRel
  obtain ⟨hChoice,hCount,_⟩ := I.l57_small_choices hG ha hTips hAd hs.1 b hxL hFree hRel
  let A := s.side (!b) ∩ F.balanceChoices H M (!b,D)
  refine ⟨A,hCount hD5,?_,?_⟩
  · intro y hy
    exact hAct.2 ▸ mem_inter.mpr ⟨(mem_inter.mp hy).1,(hChoice y hy).1.1⟩
  · exact fun y hy => (hChoice y hy).2


end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def typeTriangle : Finset (Fin 9) := {2,3,4}
private def typePair (i : Fin 9) : Finset (Fin 9) := if i = 0 then {5,6} else {7,8}
private def typeMate (i : Fin 9) : Fin 9 := if i = 0 then 1 else 0
private def typeP : Finset (Fin 9) := {5,6,7,8}

private lemma type_pattern : ∀ i : Fin 9, i.val < 2 →
    (typeMate i).val < 2 ∧ i ≠ typeMate i ∧ typeMate (typeMate i) = i ∧
    (typePair i).card = 2 ∧ (typePair (typeMate i)).card = 2 ∧
    typePair i ∪ typePair (typeMate i) = typeP ∧
    Disjoint (typePair i) (typePair (typeMate i)) ∧
    Disjoint typeTriangle typeP ∧ Disjoint ({i,typeMate i} : Finset (Fin 9)) (typeTriangle ∪ typeP) ∧
    (∀ j, o5Graph.Adj i j ↔ j ∈ typeTriangle ∪ typePair i) ∧
    Clq o5Graph typeTriangle ∧ Clq o5Graph typeP ∧ Anticomplete o5Graph typeTriangle typeP := by
  intro i hi
  have he : i = 0 ∨ i = 1 := by
    by_cases h : i.val = 0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by omega))
  rcases he with rfl | rfl <;> unfold Clq Anticomplete <;> decide

private lemma type_P_unique : ∀ i : Fin 9, i.val < 2 → ∀ j : Fin 9,
    j ∉ typeP → (∀ k ∈ typePair i, o5Graph.Adj j k) → j = i := by decide



private lemma mapDisj {A B : Finset (Fin 9)} (e : Fin 9 ↪ V) (h : Disjoint A B) :
    Disjoint (A.map e) (B.map e) := by
  apply disjoint_left.mpr
  intro v hv hw
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
  obtain ⟨j,hj,he⟩ := mem_map.mp hw
  exact disjoint_left.mp h hi (e.injective he ▸ hj)

namespace O5Copy

private def tri {C : Finset V} (e : O5Copy G C) := typeTriangle.map e.verts
private def pair {C : Finset V} (e : O5Copy G C) (i : Fin 9) := (typePair i).map e.verts
private def four {C : Finset V} (e : O5Copy G C) := typeP.map e.verts
private def mate {C : Finset V} (e : O5Copy G C) (i : Fin 9) := e.verts (typeMate i)

private lemma map_sub {C : Finset V} (e : O5Copy G C) (A : Finset (Fin 9)) :
    A.map e.verts ⊆ C := fun _ hv => by
  obtain ⟨i,_,rfl⟩ := mem_map.mp hv
  exact e.mem i

private theorem localPattern {C : Finset V} (e : O5Copy G C) (i : Fin 9) (hi : i.val < 2) :
    (typeMate i).val < 2 ∧ e.verts i ≠ e.mate i ∧
    e.tri.card = 3 ∧ (e.pair i).card = 2 ∧ (e.pair (typeMate i)).card = 2 ∧
    e.pair i ∪ e.pair (typeMate i) = e.four ∧
    Disjoint (e.pair i) (e.pair (typeMate i)) ∧ Disjoint e.tri e.four ∧
    Disjoint {e.verts i,e.mate i} (e.tri ∪ e.four) ∧
    nb G C (e.verts i) = e.tri ∪ e.pair i ∧
    Clq G e.tri ∧ Clq G e.four ∧ Anticomplete G e.tri e.four := by
  obtain ⟨hMate,hne,_,hI,hK,hP,hIK,hTP,hX,hN,hTcl,hPcl,hAnt⟩ := type_pattern i hi
  refine ⟨hMate,fun he => hne (e.verts.injective he),?_,?_,?_,?_,
    mapDisj _ hIK,mapDisj _ hTP,?_,?_,?_,?_,?_⟩
  · rw [tri,card_map]; decide
  · rwa [pair,card_map]
  · rwa [pair,card_map]
  · rw [pair,pair,← map_union,hP]; rfl
  · have h := mapDisj e.verts hX
    rwa [map_union,map_insert,map_singleton] at h
  · ext v
    constructor
    · intro hv
      obtain ⟨hS,hAdj⟩ := mem_nb.mp hv
      obtain ⟨j,rfl⟩ := e.exists_vertex hS
      change e.verts j ∈ typeTriangle.map e.verts ∪ (typePair i).map e.verts
      rw [← map_union]
      exact mem_map.mpr ⟨j,(hN j).mp ((e.adjSpec _ _).mp hAdj),rfl⟩
    · intro hv
      change v ∈ typeTriangle.map e.verts ∪ (typePair i).map e.verts at hv
      rw [← map_union] at hv
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
      exact mem_nb.mpr ⟨e.mem j,(e.adjSpec _ _).mpr ((hN j).mpr hj)⟩
  · intro u hu v hv hn
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hv
    exact (e.adjSpec _ _).mpr (hTcl a ha b hb (fun he => hn (congrArg e.verts he)))
  · intro u hu v hv hn
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hv
    exact (e.adjSpec _ _).mpr (hPcl a ha b hb (fun he => hn (congrArg e.verts he)))
  · intro u hu v hv h
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hv
    exact hAnt a ha b hb ((e.adjSpec _ _).mp h)

private lemma four_unique {Y C A : Finset V} (hC : IsolatedO5 G Y C)
    (e : O5Copy G C) (i : Fin 9) (hi : i.val < 2)
    (hA : Pack G A) (hAY : A ⊆ Y) (hIA : e.pair i ⊆ A) :
    A = e.four := by
  have hPat := e.localPattern i hi
  have hI2 := hPat.2.2.2.1
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (e.pair i).card by rw [hI2]; decide)
  have hvC := e.map_sub (typePair i) hv
  have hvO := hC.1 hvC
  have hAO : A ⊆ ordinary G Y := by
    intro w hw
    refine mem_sdiff.mpr ⟨hAY hw,?_⟩
    rintro hc
    obtain ⟨B,hB,hwB⟩ := mem_covered.mp hc
    have he : B = A := by
      by_contra hn
      exact disjoint_left.mp (red_isolated hB hA hAY (Ne.symm hn)) hwB hw
    exact (mem_sdiff.mp hvO).2 (mem_covered.mpr ⟨B,hB,he.symm ▸ hIA hv⟩)
  have hAC : A ⊆ C := by
    intro w hw
    by_cases hn : w ∈ C
    · exact hn
    · have hne : v ≠ w := fun eq => hn (eq ▸ hvC)
      exact (hC.2.2 v hvC w (mem_sdiff.mpr ⟨hAO hw,hn⟩)
        (hA.1 _ (hIA hv) _ hw hne)).elim
  have hAF : A ⊆ e.four := by
    intro w hw
    by_contra hn
    obtain ⟨j,rfl⟩ := e.exists_vertex (hAC hw)
    have hj : j ∉ typeP := fun hj => hn (mem_map.mpr ⟨j,hj,rfl⟩)
    have he := type_P_unique i hi j hj (by
      intro k hk
      have hkA : e.verts k ∈ A := hIA (mem_map.mpr ⟨k,hk,rfl⟩)
      have hne : e.verts j ≠ e.verts k := fun he => hj (e.verts.injective he ▸
        (show k ∈ typeP from (by
          have h := (type_pattern i hi).2.2.2.2.2.1
          exact h ▸ mem_union_left _ hk)))
      exact (e.adjSpec _ _).mp (hA.1 _ hw _ hkA hne))
    subst j
    have hsub : A.erase (e.verts i) ⊆ e.pair i := by
      intro a ha
      have haC := hAC (mem_of_mem_erase ha)
      have hAdj := hA.1 _ hw _ (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm
      have haN : a ∈ e.tri ∪ e.pair i :=
        hPat.2.2.2.2.2.2.2.2.2.1 ▸ mem_nb.mpr ⟨haC,hAdj⟩
      rcases mem_union.mp haN with haT | haI
      · have hvP : v ∈ e.four := hPat.2.2.2.2.2.1 ▸ mem_union_left _ hv
        have hne : a ≠ v := fun eq => disjoint_left.mp hPat.2.2.2.2.2.2.2.1 haT (eq.symm ▸ hvP)
        exact (hPat.2.2.2.2.2.2.2.2.2.2.2.2 _ haT _ hvP
          (hA.1 _ (mem_of_mem_erase ha) _ (hIA hv) hne)).elim
      · exact haI
    have hle := card_le_card hsub
    rw [card_erase_of_mem hw,hA.2,hI2] at hle
    omega
  exact eq_of_subset_of_card_le hAF (by rw [hA.2,four,card_map]; decide)

end O5Copy

private structure O5Dynamics (G : SimpleGraph V) [DecidableRel G.Adj] where
  good : State G → Prop
  primary : ∀ s, good s → s.Primary
  full : ∀ s, good s → s.vacancies = ∅
  share : ∀ s, good s → s.SharesSupport
  support : ∀ s, good s → ∀ x, s.IsolatedHigh x →
    s.supportClass x = insert x (nb G s.right x)
  labelUnique : ∀ s t, good s → good t → ∀ x, s.IsolatedHigh x → t.IsolatedHigh x →
    s.supportClass x = t.supportClass x
  adjacent : ∀ s t, good s → good t → ∀ x y, s.IsolatedHigh x → t.IsolatedHigh y →
    x ≠ y → G.Adj x y → s.supportClass x = t.supportClass y
  occupants : ∀ s t, good s → good t → ∀ x, t.IsolatedHigh x →
    (s.right ∩ t.supportClass x).card = 4
  choices : ∀ s, good s → ∀ x, s.IsolatedHigh x →
    ∃ Y : Finset V, 2 ≤ Y.card ∧ Y ⊆ nb G s.right x ∧
      ∀ y ∈ Y, ∃ t, good t ∧ s.DirectReplacement t x y ∧ t.IsolatedHigh y

namespace O5Dynamics

variable (D : O5Dynamics G) (hG : Host G) {root : State G}

private def step (s t : State G) : Prop :=
  D.good t ∧ ∃ x y, s.IsolatedHigh x ∧ t.IsolatedHigh y ∧
    y ∈ nb G s.right x ∧ s.DirectReplacement t x y

private abbrev reach (root s : State G) : Prop := Relation.ReflTransGen D.step root s

private lemma good_of_reach (hroot : D.good root) {s : State G} (hs : D.reach root s) : D.good s := by
  cases hs with
  | refl => exact hroot
  | tail _ h => exact h.1

private def representative (root : State G) (x : V) : Prop :=
  ∃ s, D.reach root s ∧ s.IsolatedHigh x

private structure Witness (root : State G) (x : V) where
  s : State G
  reachable : D.reach root s
  C : Finset V
  iso : IsolatedO5 G s.left C
  e : O5Copy G C
  i : Fin 9
  high : i.val < 2
  vertex : e.verts i = x

private lemma Witness.rep {x : V} (w : D.Witness root x) : D.representative root x :=
  ⟨w.s,w.reachable,w.C,w.iso,w.e,w.i,w.high,w.vertex⟩

private lemma Witness.isHigh {x : V} (w : D.Witness root x) : w.s.IsolatedHigh x :=
  ⟨w.C,w.iso,w.e,w.i,w.high,w.vertex⟩

private noncomputable def witness {x : V} (hx : D.representative root x) : D.Witness root x :=
  Classical.choice (by
    obtain ⟨s,hs,C,hC,e,i,hi,he⟩ := hx
    exact ⟨⟨s,hs,C,hC,e,i,hi,he⟩⟩)

private def Witness.partner {x : V} (w : D.Witness root x) : D.Witness root (w.e.mate w.i) :=
  ⟨w.s,w.reachable,w.C,w.iso,w.e,typeMate w.i,(type_pattern w.i w.high).1,rfl⟩

private def Witness.type {x : V} (w : D.Witness root x) : Finset V × Finset (Finset V) :=
  (w.e.tri,{w.e.pair w.i,w.e.pair (typeMate w.i)})

private lemma Witness.partner_type {x : V} (w : D.Witness root x) :
    w.partner.type = w.type := by
  unfold Witness.partner Witness.type
  simp only [(type_pattern w.i w.high).2.2.1,pair_comm]

private noncomputable def label (root : State G) (x : V) : Finset V := by
  classical
  exact if hx : D.representative root x then (D.witness hx).s.supportClass x else ∅

private noncomputable def type (root : State G) (x : V) : Finset V × Finset (Finset V) := by
  classical
  exact if hx : D.representative root x then (D.witness hx).type else (∅,∅)

private lemma Witness.label_eq (hroot : D.good root) {x : V} (w : D.Witness root x) :
    D.label root x = w.s.supportClass x := by
  unfold label
  rw [dif_pos w.rep]
  exact D.labelUnique _ _ (D.good_of_reach hroot (D.witness w.rep).reachable)
    (D.good_of_reach hroot w.reachable) x (D.witness w.rep).isHigh w.isHigh

private lemma Witness.side_vertices (hroot : D.good root) {x : V} (w : D.Witness root x) :
    x ∈ w.s.left ∧ w.e.mate w.i ∈ w.s.left := by
  have h := w.iso.1.trans (show ordinary G w.s.left ⊆ w.s.left from sdiff_subset)
  exact ⟨(congrArg (· ∈ w.s.left) w.vertex).mp (h (w.e.mem w.i)),h (w.e.mem _)⟩

private lemma Witness.leftNeighbor_fixed (hroot : D.good root) {x : V} (w : D.Witness root x)
    {v : V} (hv : v ∈ w.s.left) (ha : G.Adj x v) :
    ¬ D.representative root v := by
  intro hvR
  let u := D.witness hvR
  have hgs := D.good_of_reach hroot w.reachable
  have hgt := D.good_of_reach hroot u.reachable
  have he := D.adjacent _ _ hgs hgt x v w.isHigh u.isHigh ha.ne ha
  have hm : v ∈ w.s.supportClass x := he.symm ▸
    ((D.support _ hgt _ u.isHigh).symm ▸ mem_insert_self _ _)
  rw [D.support _ hgs _ w.isHigh] at hm
  exact (mem_insert.mp hm).elim ha.ne.symm (fun hvQ =>
    disjoint_left.mp w.s.sepSides hv (mem_nb.mp hvQ).1)

private lemma Witness.vertices_fixed (hroot : D.good root) {x : V} (w : D.Witness root x) :
    ∀ v ∈ w.e.tri ∪ w.e.four, ¬ D.representative root v := by
  obtain ⟨_,_,_,_,_,hP,_,_,_,hNx,_,_,_⟩ := w.e.localPattern w.i w.high
  let w' := w.partner
  obtain ⟨_,_,_,_,_,_,_,_,_,hNz,_,_,_⟩ := w'.e.localPattern w'.i w'.high
  change nb G w.C (w.e.mate w.i) = w.e.tri ∪ w.e.pair (typeMate w.i) at hNz
  intro v hv
  have hvC : v ∈ w.C := (union_subset (w.e.map_sub typeTriangle) (w.e.map_sub typeP)) hv
  have hvL := (mem_sdiff.mp (w.iso.1 hvC)).1
  rw [← hP,← union_assoc] at hv
  rcases mem_union.mp hv with hv | hv
  · exact w.leftNeighbor_fixed (D := D) hroot hvL ((congrArg (fun x => G.Adj x v) w.vertex).mp (mem_nb.mp (hNx.symm ▸ hv)).2)
  · exact w'.leftNeighbor_fixed (D := D) hroot hvL (mem_nb.mp (hNz.symm ▸ mem_union_right _ hv)).2

include hG in
private lemma fixed_side (hroot : D.good root) {s : State G} (hs : D.reach root s)
    {v : V} (hv : ¬ D.representative root v) :
    v ∈ s.left ↔ v ∈ root.left := by
  induction hs with
  | refl => rfl
  | @tail s t hs hst ih =>
    obtain ⟨ht,x,y,hx,hy,hyQ,hm⟩ := hst
    have hp := D.primary _ (D.good_of_reach hroot hs)
    have hL := (replacementInfo hG hp hm).1
    have hxne : v ≠ x := fun he => hv ⟨s,hs,he.symm ▸ hx⟩
    have hyne : v ≠ y := fun he => hv ⟨t,hs.tail ⟨ht,x,y,hx,hy,hyQ,hm⟩,he.symm ▸ hy⟩
    rw [hL,mem_insert,mem_erase]
    exact ⟨fun h => ih.mp ((h.resolve_left hyne).2),fun h => Or.inr ⟨hxne,ih.mpr h⟩⟩

include hG in
private lemma Witness.neighborhood (hroot : D.good root) {x : V} (w : D.Witness root x) :
    nb G (univ \ D.label root x) x = w.e.tri ∪ w.e.pair w.i := by
  have hgood := D.good_of_reach hroot w.reachable
  have hp := D.primary _ hgood
  have hside := Witness.side_vertices D hroot w
  have hS : w.C ⊆ w.s.left := w.iso.1.trans sdiff_subset
  have hi5 : (nb G w.C x).card = 5 :=
    (congrArg (fun v => (nb G w.C v).card = 5) w.vertex).mp (by rw [w.e.degree,if_pos w.high])
  obtain ⟨hRel,hEq⟩ := (w.s.critical_degrees hG hp w.e.critical le_rfl hS
    (show x ∈ w.C from (congrArg (· ∈ w.C) w.vertex).mp (w.e.mem w.i))).2.2.2.2.1 hi5
  have hAll := (releasable_support hG hp hside.1 hRel).2.2.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,hN,_,_,_⟩ := w.e.localPattern w.i w.high
  rw [w.vertex] at hN
  rw [w.label_eq (D := D) hroot,D.support _ hgood _ w.isHigh,← hN,hEq]
  ext v
  have he := congrArg (v ∈ ·) hAll
  simp only [mem_nb,mem_univ,true_and,mem_union] at he
  simp only [mem_nb,mem_sdiff,mem_univ,true_and,mem_insert]
  have hd : v ∈ w.s.left → v ∈ w.s.right → False :=
    fun hv hw => disjoint_left.mp w.s.sepSides hv hw
  have hn : G.Adj x v → v ≠ x := fun h => h.ne.symm
  tauto


private lemma triangle_from_neighbors {T I T' I' : Finset V}
    (ht : T.card = 3) (ht' : T'.card = 3) (hi : I.card = 2)
    (hcl : Clq G T') (ha : Anticomplete G T I)
    (hd : Disjoint T I) (hd' : Disjoint T' I') (he : T ∪ I = T' ∪ I') :
    T = T' ∧ I = I' := by
  have hsub : T' ⊆ T ∪ I := he.symm ▸ subset_union_left
  have hT' : T' ⊆ T := by
    by_contra hn
    obtain ⟨v,hv,hvT⟩ := not_subset.mp hn
    have hvI := (mem_union.mp (hsub hv)).resolve_left hvT
    have hh : T' ⊆ I := by
      intro u hu
      rcases mem_union.mp (hsub hu) with huT | huI
      · exact (ha _ huT _ hvI (hcl _ hu _ hv (fun he => hvT (he ▸ huT)))).elim
      · exact huI
    have hc := card_le_card hh
    omega
  have hTeq : T = T' := (eq_of_subset_of_card_le hT' (ht.trans ht'.symm).le).symm
  subst T'
  refine ⟨rfl,?_⟩
  ext v
  have he' : v ∈ T ∪ I ↔ v ∈ T ∪ I' := he ▸ Iff.rfl
  simp only [mem_union] at he'
  have hd : v ∈ T → v ∈ I → False := fun h g => disjoint_left.mp hd h g
  have hd' : v ∈ T → v ∈ I' → False := fun h g => disjoint_left.mp hd' h g
  tauto

include hG in
private lemma Witness.type_unique (hroot : D.good root) {x : V}
    (w u : D.Witness root x) : w.type = u.type := by
  have hn := (w.neighborhood (D := D) hG hroot).symm.trans (u.neighborhood (D := D) hG hroot)
  obtain ⟨_,_,ht,hi,_,hP,hIK,hTP,_,_,hTcl,_,hAnt⟩ := w.e.localPattern w.i w.high
  obtain ⟨_,_,ht',_,_,hP',hIK',hTP',_,_,hTcl',hPcl',_⟩ := u.e.localPattern u.i u.high
  have hd : Disjoint w.e.tri (w.e.pair w.i) :=
    hTP.mono_right (hP ▸ subset_union_left)
  have hd' : Disjoint u.e.tri (u.e.pair u.i) :=
    hTP'.mono_right (hP' ▸ subset_union_left)
  have ha : Anticomplete G w.e.tri (w.e.pair w.i) :=
    hAnt.mono Subset.rfl (hP ▸ subset_union_left)
  obtain ⟨heT,heI⟩ := triangle_from_neighbors ht ht' hi hTcl' ha hd hd' hn
  have hUS : u.e.four ⊆ w.s.left := by
    intro v hv
    have hvU := (mem_sdiff.mp (u.iso.1 (u.e.map_sub typeP hv))).1
    have hn := u.vertices_fixed (D := D) hroot v (mem_union_right _ hv)
    exact (D.fixed_side hG hroot w.reachable hn).mpr
      ((D.fixed_side hG hroot u.reachable hn).mp hvU)
  have hp : Pack G u.e.four := ⟨hPcl',by rw [O5Copy.four,card_map]; decide⟩
  have heP : u.e.four = w.e.four := w.e.four_unique w.iso w.i w.high hp hUS
    (heI.symm ▸ (hP' ▸ subset_union_left))
  have heK : w.e.pair (typeMate w.i) = u.e.pair (typeMate u.i) := by
    have he : w.e.pair w.i ∪ w.e.pair (typeMate w.i) =
        u.e.pair u.i ∪ u.e.pair (typeMate u.i) := hP.trans (heP.symm.trans hP'.symm)
    ext v
    have he' := congrArg (v ∈ ·) he
    simp only [mem_union,heI] at he'
    have hd := fun (h : v ∈ w.e.pair w.i) (g : v ∈ w.e.pair (typeMate w.i)) => disjoint_left.mp hIK h g
    rw [heI] at hd
    have hd' := fun (h : v ∈ u.e.pair u.i) (g : v ∈ u.e.pair (typeMate u.i)) => disjoint_left.mp hIK' h g
    tauto
  unfold Witness.type
  rw [heT,heI,heK]

include hG in
private lemma Witness.type_eq (hroot : D.good root) {x : V} (w : D.Witness root x) :
    D.type root x = w.type := by
  unfold O5Dynamics.type
  rw [dif_pos w.rep]
  exact (D.witness w.rep).type_unique (D := D) hG hroot w

private lemma Witness.four_from_type {x : V} (w : D.Witness root x) :
    covered w.type.2 = w.e.four := by
  have hP := (w.e.localPattern w.i w.high).2.2.2.2.2.1
  rw [← hP]
  simp [Witness.type,covered]

private lemma Witness.nb_on_type {x : V} (w : D.Witness root x) :
    nb G (w.e.tri ∪ w.e.four) x = w.e.tri ∪ w.e.pair w.i := by
  obtain ⟨_,_,_,_,_,hP,_,_,_,hn,_,_,_⟩ := w.e.localPattern w.i w.high
  rw [w.vertex] at hn
  have hsub := union_subset (w.e.map_sub typeTriangle) (w.e.map_sub typeP)
  refine Subset.antisymm ((nb_mono hsub x).trans hn.le) ?_
  intro v hv
  exact mem_nb.mpr ⟨(mem_union.mp hv).elim (mem_union_left _)
    (fun h => mem_union_right _ (hP ▸ mem_union_left _ h)),(mem_nb.mp (hn.symm ▸ hv)).2⟩

private lemma Witness.adj_triangle {x : V} (w : D.Witness root x) :
    ∀ v ∈ w.e.tri, G.Adj x v := fun v hv =>
  (mem_nb.mp (w.nb_on_type.symm ▸ mem_union_left _ hv)).2

include hG in
private lemma same_type_anticomplete (hroot : D.good root) {x y : V}
    (wx : D.Witness root x) (wy : D.Witness root y) (hType : wx.type = wy.type) :
    ¬ G.Adj x y := by
  intro hxy
  have hs := D.good_of_reach hroot wx.reachable
  have hP := D.primary _ hs
  have hxL := (Witness.side_vertices D hroot wx).1
  have hE := (wx.isHigh.props hG hP (D.full _ hs) (D.share _ hs)).2.2.1
  let T := wx.e.tri
  have hxTri : x ∉ T := fun he => wx.vertices_fixed (D := D) hroot x (mem_union_left _ he) wx.rep
  have hyTri : y ∉ T := fun he => wx.vertices_fixed (D := D) hroot y (mem_union_left _ he) wy.rep
  have hEqT : T = wy.e.tri := congrArg Prod.fst hType
  have hTsub : T ⊆ wx.s.left := (wx.e.map_sub typeTriangle).trans (wx.iso.1.trans sdiff_subset)
  have hPat := wx.e.localPattern wx.i wx.high
  have hT3 := hPat.2.2.1
  have hTcl := hPat.2.2.2.2.2.2.2.2.2.2.1
  have hPack : Pack G (insert x T) := ⟨hTcl.insert (fun v hv _ => wx.adj_triangle (D := D) v hv),
    by rw [card_insert_of_notMem hxTri,hT3]⟩
  have hyNot : y ∉ insert x T := fun he => (mem_insert.mp he).elim hxy.ne.symm hyTri
  have hyAdj : ∀ v ∈ insert x T, G.Adj y v := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact hxy.symm
    · exact wy.adj_triangle (D := D) v (hEqT ▸ hv)
  have hFive : Five G (insert y (insert x T)) :=
    ⟨hPack.1.insert (fun v hv _ => hyAdj v hv),by rw [card_insert_of_notMem hyNot,hPack.2]⟩
  exact hE _ _ ⟨insert_subset hxL hTsub,hPack,
    insert y (insert x T),hFive,subset_insert _ _,rfl⟩ (mem_insert_self _ _)


private lemma exists_witness_at {s : State G} (hs : D.reach root s) {x : V}
    (hx : s.IsolatedHigh x) : ∃ w : D.Witness root x, w.s = s := by
  obtain ⟨C,hC,e,i,hi,he⟩ := hx
  exact ⟨⟨s,hs,C,hC,e,i,hi,he⟩,rfl⟩

include hG in
private lemma type_present_at_root (hroot : D.good root) {s : State G}
    (hs : D.reach root s) {x : V} (hx : x ∈ s.left) (hxR : D.representative root x) :
    ∃ y ∈ root.left, D.representative root y ∧ D.type root y = D.type root x := by
  induction hs generalizing x with
  | refl => exact ⟨x,hx,hxR,rfl⟩
  | @tail s t hs hst ih =>
    obtain ⟨ht,u,v,hu,hv,hvQ,hm⟩ := hst
    have htReach : D.reach root t := hs.tail ⟨ht,u,v,hu,hv,hvQ,hm⟩
    have hL := (replacementInfo hG (D.primary _ (D.good_of_reach hroot hs)) hm).1
    rcases mem_insert.mp (hL ▸ hx) with he | hS
    · subst x
      obtain ⟨w,hw⟩ := D.exists_witness_at htReach hv
      let wz := w.partner
      have hMateNe : w.e.mate w.i ≠ v := by
        intro he
        have he' := he.trans w.vertex.symm
        exact (type_pattern w.i w.high).2.1 (w.e.verts.injective he').symm
      have hMate : w.e.mate w.i ∈ t.left := hw ▸ (Witness.side_vertices D hroot w).2
      have hMateOld : w.e.mate w.i ∈ s.left :=
        mem_of_mem_erase ((mem_insert.mp (hL ▸ hMate)).resolve_left hMateNe)
      obtain ⟨z,hz,hzR,hzt⟩ := ih hMateOld wz.rep
      exact ⟨z,hz,hzR,hzt.trans ((wz.type_eq (D := D) hG hroot).trans
        (w.partner_type.trans (w.type_eq (D := D) hG hroot).symm))⟩
    · exact ih (mem_of_mem_erase hS) hxR

include hG in
private lemma type_fiber_bound (hroot : D.good root) (R : Finset V)
    (hR : ∀ v, v ∈ R ↔ D.representative root v)
    {τ : Finset V × Finset (Finset V)} (hτ : τ ∈ R.image (D.type root)) :
    (R.filter (fun v => D.type root v = τ)).card ≤ 3 := by
  classical
  obtain ⟨x,hx,hxτ⟩ := mem_image.mp hτ
  let w := D.witness ((hR x).mp hx)
  let A := R.filter (fun v => D.type root v = τ)
  let T := w.e.tri
  let I := w.e.pair w.i
  let K := w.e.pair (typeMate w.i)
  have wτ : w.type = τ := (w.type_eq (D := D) hG hroot).symm.trans hxτ
  obtain ⟨_,_,hT3,hI2,hK2,hP,hIK,hTP,_,_,hT,hPcl,hAnt⟩ := w.e.localPattern w.i w.high
  have hFixed : ∀ v ∈ T ∪ (I ∪ K), v ∉ A := by
    intro v hv hvA
    have hn := w.vertices_fixed (D := D) hroot v (by
      change v ∈ T ∪ (I ∪ K) at hv
      rwa [hP] at hv)
    exact hn ((hR v).mp (mem_filter.mp hvA).1)
  have hTdis : Disjoint T A :=
    disjoint_left.mpr (fun _ hv => hFixed _ (mem_union_left _ hv))
  have hPdis : Disjoint (I ∪ K) A :=
    disjoint_left.mpr (fun _ hv => hFixed _ (mem_union_right _ hv))
  have hAanti : Anticomplete G A A := by
    intro u hu v hv
    let a := D.witness ((hR u).mp (mem_filter.mp hu).1)
    let b := D.witness ((hR v).mp (mem_filter.mp hv).1)
    have h1 := (a.type_eq (D := D) hG hroot).symm.trans (mem_filter.mp hu).2
    have h2 := (b.type_eq (D := D) hG hroot).symm.trans (mem_filter.mp hv).2
    exact D.same_type_anticomplete hG hroot a b (h1.trans h2.symm)
  have hNb : ∀ u ∈ A, nb G (T ∪ (I ∪ K)) u = T ∪ I ∨
      nb G (T ∪ (I ∪ K)) u = T ∪ K := by
    intro u hu
    let a := D.witness ((hR u).mp (mem_filter.mp hu).1)
    have h1 := (a.type_eq (D := D) hG hroot).symm.trans (mem_filter.mp hu).2
    have he := h1.trans wτ.symm
    have heT : a.e.tri = T := congrArg Prod.fst he
    have heP := a.four_from_type.symm.trans ((congrArg (fun m => covered m.2) he).trans w.four_from_type)
    have hI : a.e.pair a.i ∈ ({I,K} : Finset (Finset V)) := by
      have hI : a.e.pair a.i ∈ a.type.2 := mem_insert_self _ _
      exact (congrArg (fun t => a.e.pair a.i ∈ t.2) he).mp hI
    have hh := a.nb_on_type
    rw [heT,heP,← hP] at hh
    rcases eq_or_of_mem_pair hI with heI | heK
    · rw [heI] at hh; exact Or.inl hh
    · rw [heK] at hh; exact Or.inr hh
  have hxA : x ∈ A := mem_filter.mpr ⟨hx,hxτ⟩
  have hwA : w.e.mate w.i ∈ A := mem_filter.mpr
    ⟨(hR _).mpr w.partner.rep,(w.partner.type_eq (D := D) hG hroot).trans (w.partner_type.trans wτ)⟩
  have hxI : nb G (T ∪ (I ∪ K)) x = T ∪ I := by rw [hP]; exact w.nb_on_type
  have hzK : nb G (T ∪ (I ∪ K)) (w.e.mate w.i) = T ∪ K := by
    rw [hP]
    exact w.partner.nb_on_type
  exact typeCard hG hT hT3 (hP.symm ▸ hPcl) hI2 hK2 hIK (hP.symm ▸ hTP)
    hTdis hPdis (hP.symm ▸ hAnt) hAanti hNb ⟨x,hxA,hxI⟩ ⟨_,hwA,hzK⟩

set_option maxHeartbeats 1200000 in
include hG in
private theorem no_isolated (hroot : D.good root) {C : Finset V}
    (hC : IsolatedO5 G root.left C) : False := by
  classical
  let R := univ.filter (D.representative root)
  let P := R ∩ root.left
  have hR (v : V) : v ∈ R ↔ D.representative root v :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hPR : P ⊆ R := inter_subset_left
  have ht : P.image (D.type root) = R.image (D.type root) := by
    apply Subset.antisymm (image_mono _ hPR)
    intro τ hτ
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hτ
    let w := D.witness ((hR x).mp hx)
    obtain ⟨y,hy,hyR,he⟩ := D.type_present_at_root hG hroot w.reachable
      (Witness.side_vertices D hroot w).1 ((hR x).mp hx)
    exact mem_image.mpr ⟨y,mem_inter.mpr ⟨(hR y).mpr hyR,hy⟩,he⟩
  have hl : Set.InjOn (D.label root) (P : Set V) := by
    intro x hx y hy he
    obtain ⟨hxR,hxL⟩ := mem_inter.mp hx
    obtain ⟨hyR,hyL⟩ := mem_inter.mp hy
    let w := D.witness ((hR x).mp hxR)
    let u := D.witness ((hR y).mp hyR)
    let B := D.label root x
    have hgood := D.good_of_reach hroot w.reachable
    have hxB : x ∈ D.label root x := (w.label_eq (D := D) hroot).symm ▸
      ((D.support _ hgood _ w.isHigh).symm ▸ mem_insert_self _ _)
    have hyB : y ∈ D.label root x := (congrArg (y ∈ ·) he).mpr ((u.label_eq (D := D) hroot).symm ▸
      ((D.support _ (D.good_of_reach hroot u.reachable) _ u.isHigh).symm ▸ mem_insert_self _ _))
    have hCard : B.card = 5 := by
      have hp := D.primary _ hgood
      have hh := w.isHigh.props hG hp (D.full _ hgood) (D.share _ hgood)
      change (D.label root x).card = 5
      rw [w.label_eq (D := D) hroot,D.support _ hgood _ w.isHigh]
      exact (support_five hG hp hh.1 hh.2.1).2
    have hRight : (root.right ∩ B).card = 4 := by
      change (root.right ∩ D.label root x).card = 4
      rw [w.label_eq (D := D) hroot]
      exact D.occupants _ _ hroot hgood _ w.isHigh
    by_contra hne
    have hSub : ({x,y} : Finset V) ⊆ root.left ∩ B :=
      insert_subset (mem_inter.mpr ⟨hxL,hxB⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyL,hyB⟩))
    have hDis : Disjoint (root.left ∩ B) (root.right ∩ B) :=
      root.sepSides.mono inter_subset_left inter_subset_left
    have hUB : (root.left ∩ B) ∪ (root.right ∩ B) ⊆ B :=
      union_subset inter_subset_right inter_subset_right
    have hc := card_le_card hSub
    have hb := card_le_card hUB
    rw [card_pair hne] at hc
    rw [card_union_of_disjoint hDis,hRight,hCard] at hb
    omega
  have hThree : ∀ l ∈ P.image (D.label root), 3 ≤ (R.filter (fun v => D.label root v = l)).card := by
    intro l hl
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    let w := D.witness ((hR x).mp (hPR hx))
    have hg := D.good_of_reach hroot w.reachable
    obtain ⟨Y,hY,hQ,hChoice⟩ := D.choices _ hg x w.isHigh
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Y.card by omega)
    obtain ⟨b,hb,hba⟩ := exists_mem_notMem_of_card_lt_card
      (show ({a} : Finset V).card < Y.card by rw [card_singleton]; omega)
    have hba' : b ≠ a := fun he => hba (mem_singleton.mpr he)
    have inFiber (y : V) (hy : y ∈ Y) : y ∈ R.filter (fun v => D.label root v = D.label root x) := by
      obtain ⟨t,ht,hd,hyH⟩ := hChoice y hy
      have htr : D.reach root t := w.reachable.tail ⟨ht,x,y,w.isHigh,hyH,hQ hy,hd⟩
      obtain ⟨q,hq⟩ := D.exists_witness_at htr hyH
      have hEq := replacement_class_eq hG (D.primary _ hg) hd (hQ hy)
      exact mem_filter.mpr ⟨(hR y).mpr q.rep,(q.label_eq (D := D) hroot).trans
        ((hq.symm ▸ hEq).trans (w.label_eq (D := D) hroot).symm)⟩
    have hxa : x ≠ a := (mem_nb.mp (hQ ha)).2.ne
    have hxb : x ≠ b := (mem_nb.mp (hQ hb)).2.ne
    have hSub : ({x,a,b} : Finset V) ⊆ R.filter (fun v => D.label root v = D.label root x) :=
      insert_subset (mem_filter.mpr ⟨hPR hx,rfl⟩)
        (insert_subset (inFiber a ha) (singleton_subset_iff.mpr (inFiber b hb)))
    have hc := card_le_card hSub
    rw [card_insert_of_notMem (by simp [hxa,hxb]),card_pair (Ne.symm hba')] at hc
    exact hc
  obtain ⟨e⟩ := hC.2.1
  let w : D.Witness root (e.verts 0) := ⟨root,.refl,C,hC,e,0,by decide,rfl⟩
  have hw : e.verts 0 ∈ P :=
    mem_inter.mpr ⟨(hR _).mpr w.rep,(Witness.side_vertices D hroot w).1⟩
  have hz : e.mate 0 ∈ P :=
    mem_inter.mpr ⟨(hR _).mpr w.partner.rep,(Witness.side_vertices D hroot w).2⟩
  have hne := (e.localPattern 0 (by decide)).2.1
  have he := (w.type_eq (D := D) hG hroot).trans (w.partner_type.symm.trans (w.partner.type_eq (D := D) hG hroot).symm)
  exact countReps hPR (D.type root) (D.label root) ht hl hw hz hne he
    (fun _ ht => D.type_fiber_bound hG hroot R hR ht) hThree

end O5Dynamics

private lemma oriented_sole (F : FirstFamily G) (hG : Host G)
    {s : State G} (hs : s ∈ F.carrier) (hf : s.vacancies = ∅) (b : Bool)
    {v : V} (hv : v ∈ (s.orient b).left) (hfree : (s.orient b).FreeLeft v)
    (hr : (s.orient b).ReleasableLeft v) :
    s.SoleRequiredAt v (!b,(s.orient b).supportClass v) := by
  cases b
  · exact F.free_sole_required hG hs hf hv hfree hr
  · have hswap : s.swap.swap = s := o5_orient_twice s true
    have hs' : s.swap ∈ F.swap.carrier := by
      change s.swap.swap ∈ F.carrier
      simpa only [hswap] using hs
    have h := F.swap.free_sole_required hG hs' hf hv hfree hr
    change s.SoleRequiredAt v (false,fiveClass G (insert v (nb G s.swap.right v)))
    simpa only [hswap, Bool.not_true] using h.swap



private noncomputable def markedDynamics (hG : Host G) {F : FirstFamily G}
    {M : MarkMatching G} (I : MarkIndexing F M)
    {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {root base : State G} (hAd : I.Admissible H root)
    (hGeom : I.FullSupportGeometry H root base) (b : Bool) : O5Dynamics G := by
  let good (s : State G) := I.ReducedState H root base (s.orient b)
  have prop (s : State G) (hs : good s) : s.Primary ∧ s.vacancies = ∅ ∧ s.SharesSupport := by
    have he := o5_orient_twice s b
    have hp := o5_orient_primary b (F.primary _ hs.1.1.1)
    have hf := hs.1.1.2.2.2.2.2
    have hg := hGeom.1 _ hs.1.1 b
    rw [he] at hp hg
    rw [o5_orient_vacancies] at hf
    exact ⟨hp,hf,hg⟩
  have supportProps (s : State G) (hs : good s) (x : V) (hx : s.IsolatedHigh x) :
      x ∈ s.left ∧ s.ReleasableLeft x ∧ s.FreeLeft x := by
    obtain ⟨hxL,hRel,_,hFree⟩ := hx.props hG (prop s hs).1 (prop s hs).2.1 (prop s hs).2.2
    exact ⟨hxL,hRel,hFree⟩
  have atOrient (s : State G) (hs : good s) (x : V) (hx : s.IsolatedHigh x) :
      let S := s.orient b
      x ∈ (S.orient b).left ∧ (S.orient b).ReleasableLeft x ∧ (S.orient b).FreeLeft x := by
    dsimp only
    rw [o5_orient_twice]
    exact supportProps s hs x hx
  have sole (s : State G) (hs : good s) (x : V) (hx : s.IsolatedHigh x) :
      (s.orient b).SoleRequiredAt x (!b,s.supportClass x) := by
    obtain ⟨hL,hR,hF⟩ := atOrient s hs x hx
    have hh := oriented_sole F hG hs.1.1.1 hs.1.1.2.2.2.2.2 b hL hF hR
    rwa [o5_orient_twice] at hh
  refine ⟨good,fun s hs => (prop s hs).1,fun s hs => (prop s hs).2.1,
    fun s hs => (prop s hs).2.2,?_,?_,?_,?_,?_⟩
  · intro s hs x hx
    have he := o5_orient_twice s b
    have hShare : ((s.orient b).orient b).SharesSupport := he.symm ▸ (prop s hs).2.2
    have hHi : ((s.orient b).orient b).IsolatedHigh x := he.symm ▸ hx
    have hh := l67_isolated_support_on hG I ha hTips hAd b hs hShare hHi
    rwa [he] at hh
  · intro s t hs ht x hx hy
    have hOld := F.sole_required_invariant hs.1.1.1 ht.1.1.1 (sole _ hs _ hx)
    have hNew := sole _ ht _ hy
    exact congrArg Prod.snd (hNew.2.2 _ hOld.1 hOld.2.1)
  · intro s t hs ht x y hx hy hne hAdj
    obtain ⟨hsx,hsR,hsF⟩ := atOrient s hs x hx
    obtain ⟨hty,htR,htF⟩ := atOrient t ht y hy
    have hm (s : State G) : (s.orient b).orient b = s := o5_orient_twice s b
    have hpotS : MarkedPotential F H M root base b x (s.supportClass x) :=
      ⟨s.orient b,hs.1.1,hsx,hsF,hsR,by rw [hm]; rfl⟩
    have hpotT : MarkedPotential F H M root base b y (t.supportClass y) :=
      ⟨t.orient b,ht.1.1,hty,htF,htR,by rw [hm]; rfl⟩
    exact (hGeom.2 _ _ _ _ _ hne hpotS hpotT).mp hAdj
  · intro s t hs ht x hx
    obtain ⟨hL,hR,hF⟩ := atOrient t ht x hx
    have hAct := (F.active_free_support_orient hG ht.1.1.1 ht.1.1.2.2.2.2.2 b hL hF hR).1
    rw [o5_orient_twice] at hAct
    have hh := F.l44_active_card hG hs.1.1.1 hAct
    have he := o5_orient_right (s.orient b) b
    rw [o5_orient_twice] at he
    rw [he]
    exact hh
  · intro s hs x hx
    have he := o5_orient_twice s b
    have hShare : ((s.orient b).orient b).SharesSupport := he.symm ▸ (prop s hs).2.2
    have hHi : ((s.orient b).orient b).IsolatedHigh x := he.symm ▸ hx
    obtain ⟨Y,hY,hQ,hChoice⟩ := l67_two_choices_on hG I ha hTips hAd b hs hShare hHi
    rw [he] at hQ hChoice
    refine ⟨Y,hY,hQ,?_⟩
    intro y hy
    obtain ⟨t,ht,hd⟩ := hChoice y hy
    have hMin : s.isolatedO5Total ≤ (t.orient b).isolatedO5Total := by
      rw [o5_orient_a,← o5_orient_a s b]
      exact hs.2.1 _ ht
    obtain ⟨C,hC,e,i,hi,heX⟩ := hx
    have hD : s.DirectReplacement (t.orient b) (e.verts i) y := by rwa [heX]
    have hyQ : y ∈ nb G s.right (e.verts i) := by rw [heX]; exact hQ hy
    obtain ⟨hA,hR,D,hD',hyD⟩ := l67_isolated_move hG (prop s hs).1 hMin hC e i hi hD hyQ
    rw [o5_orient_a] at hA
    rw [o5_orient_r] at hR
    rw [← o5_orient_a s b] at hA
    rw [← o5_orient_r s b] at hR
    refine ⟨t.orient b,?_,hd,replacement_isolated_high hG (prop s hs).1 hd hD' hyD⟩
    change I.ReducedState H root base ((t.orient b).orient b)
    rw [o5_orient_twice]
    exact ⟨ht,fun u hu => hA.symm ▸ hs.2.1 u hu,
      fun u hu he => hR.symm ▸ hs.2.2 u hu (he.trans hA)⟩

/-- Lemma 6.7, first conclusion. The first minimum in (11) is zero. -/
theorem l67_zero (hG : Host G) {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {root base s : State G} (hAd : I.Admissible H root)
    (hGeom : I.FullSupportGeometry H root base) (hs : I.ReducedState H root base s) :
    s.isolatedO5Total = 0 := by
  classical
  have hZ (b : Bool) : isolatedO5Count G (s.orient b).left = 0 := by
    let a := s.orient b
    let D := markedDynamics hG I ha hTips hAd hGeom b
    have hgood : D.good a := by
      change I.ReducedState H root base ((s.orient b).orient b)
      rwa [o5_orient_twice]
    unfold isolatedO5Count
    rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro C hC
    exact D.no_isolated hG hgood (mem_filter.mp hC).2
  have hL := hZ false
  have hR := hZ true
  change isolatedO5Count G s.left = 0 at hL
  change isolatedO5Count G s.right = 0 at hR
  unfold State.isolatedO5Total
  rw [hL,hR]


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

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]


@[simp] lemma State.mem_releasables {s : State G} {v : V} :
    v ∈ s.releasables ↔ v ∈ s.left ∧ s.ReleasableLeft v := by
  classical
  exact mem_filter



@[simp] lemma State.mem_group {s : State G} {Q : Finset V} {v : V} :
    v ∈ s.group Q ↔ v ∈ s.releasables ∧ nb G s.right v = Q := by
  classical
  exact mem_filter


lemma group_support_on_right (hG : Host G) {s : State G} (hs : s.Primary)
    {x : V} (hx : x ∈ s.releasables) :
    s.right ∩ s.supportClass x = nb G s.right x := by
  obtain ⟨hxL,hxR⟩ := State.mem_releasables.mp hx
  let p := (s.vacateLeft hxL).swap
  have hp : p.Primary := primary_swap (primary_vacate hs hxL hxR)
  have hpv : x ∈ p.vacancies := mem_insert_self _ _
  have hPack := (releasable_support hG hs hxL hxR).2.2.2.1
  have hi : Incidence (G := G) p.left x (s.supportClass x) :=
    ⟨insert x (nb G s.right x),insert_subset_insert _ (nb_sub _ _),
      support_five hG hs hxL hxR,rfl⟩
  exact (l44_at_four hG hp hpv hi hPack.2).1




/-- A high with a nonadjacent high mate and a common triangle of lows. -/
def Terminal (J : SimpleGraph V) [DecidableRel J.Adj] (S : Finset V) (x : V) : Prop :=
  x ∈ S ∧ (nb J S x).card = 5 ∧
    ∃ c ∈ S, c ≠ x ∧ (nb J S c).card = 5 ∧ ¬ J.Adj x c ∧
      ∃ T ⊆ S, Clq J T ∧ T.card = 3 ∧
        ∀ a ∈ T, (nb J S a).card = 4 ∧ J.Adj x a ∧ J.Adj c a

private lemma o5_terminal_pair {S : Finset V} (c : O5Copy J S) :
    Terminal J S (c.verts 0) ∧ Terminal J S (c.verts 1) := by
  let A := (univ : Finset (Fin 9)).filter (fun i => 2 ≤ i.val ∧ i.val < 5)
  let T := A.map c.verts
  have h3 : T.card = 3 := by rw [card_map]; decide
  have hSub : T ⊆ S := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    exact c.mem i
  have hClq : Clq J T := by
    intro u hu v hv hne
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
    exact (c.adjSpec i j).mpr ((show ∀ i ∈ A, ∀ j ∈ A, i ≠ j → o5Graph.Adj i j by decide) i hi j hj
      (fun h => hne (congrArg c.verts h)))
  have hTri (v : V) (hv : v ∈ T) :
      (nb J S v).card = 4 ∧ J.Adj (c.verts 0) v ∧ J.Adj (c.verts 1) v := by
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
    have hi' : 2 ≤ i.val := (mem_filter.mp hi).2.1
    have h := (show ∀ i ∈ A, o5Graph.Adj 0 i ∧ o5Graph.Adj 1 i by decide) i hi
    exact ⟨by rw [c.degree,if_neg (by omega)],(c.adjSpec 0 i).mpr h.1,(c.adjSpec 1 i).mpr h.2⟩
  have h05 : (nb J S (c.verts 0)).card = 5 := by rw [c.degree,if_pos (by decide)]
  have h15 : (nb J S (c.verts 1)).card = 5 := by rw [c.degree,if_pos (by decide)]
  have hn : c.verts 0 ≠ c.verts 1 := fun h => (by decide : (0 : Fin 9) ≠ 1) (c.verts.injective h)
  have h01 : ¬ J.Adj (c.verts 0) (c.verts 1) :=
    fun h => (by decide : ¬ o5Graph.Adj 0 1) ((c.adjSpec 0 1).mp h)
  exact ⟨⟨c.mem 0,h05,c.verts 1,c.mem 1,hn.symm,h15,h01,T,hSub,hClq,h3,hTri⟩,
    ⟨c.mem 1,h15,c.verts 0,c.mem 0,hn,h05,fun h => h01 h.symm,T,hSub,hClq,h3,
     fun v hv => ⟨(hTri v hv).1,(hTri v hv).2.2,(hTri v hv).2.1⟩⟩⟩


lemma l76_o5_terminal (hG : Host G) {s : State G} (hs : s.Primary)
    (hFull : s.vacancies = ∅) (hShare : s.SharesSupport)
    {S : Finset V} (hJG : J ≤ G) (hS : S ⊆ s.left)
    (c : O5Copy J S) (hNoIso : ¬ IsolatedO5 G s.left S) :
    ∃ x, Terminal J S x ∧ s.ExposedLeft x ∧
      ∃ b ∈ s.releasables.erase x, nb G s.right b = nb G s.right x ∧
        ∃ i : Fin 9, 5 ≤ i.val ∧ c.verts i = b := by
  classical
  have hJ := c.critical
  have hOrd := hJ.subset_ordinary hJG hS
  have hProps (i : Fin 9) := s.critical_degrees hG hs hJ hJG hS (c.mem i)
  have h05 : (nb J S (c.verts 0)).card = 5 := by rw [c.degree,if_pos (by decide)]
  have h15 : (nb J S (c.verts 1)).card = 5 := by rw [c.degree,if_pos (by decide)]
  have hR0 := (hProps 0).2.2.2.2.1 h05
  have hR1 := (hProps 1).2.2.2.2.1 h15
  have h01J : ¬ J.Adj (c.verts 0) (c.verts 1) :=
    fun h => (by decide : ¬ o5Graph.Adj 0 1) ((c.adjSpec 0 1).mp h)
  have h01G : ¬ G.Adj (c.verts 0) (c.verts 1) := fun h =>
    h01J (mem_nb.mp (hR0.2.symm ▸ mem_nb.mpr ⟨hS (c.mem 1),h⟩)).2
  have hTriFix (i : Fin 9) (hi : 2 ≤ i.val ∧ i.val < 5) : ¬ s.ReleasableLeft (c.verts i) := by
    intro hR
    have h := (show ∀ i : Fin 9, 2 ≤ i.val → i.val < 5 →
      o5Graph.Adj 0 i ∧ o5Graph.Adj 1 i by decide) i hi.1 hi.2
    have he := (hShare _ _ (hS (c.mem 0)) (hS (c.mem i)) hR0.1 hR
        (hJG ((c.adjSpec 0 i).mpr h.1))).trans
      (hShare _ _ (hS (c.mem 1)) (hS (c.mem i)) hR1.1 hR (hJG ((c.adjSpec 1 i).mpr h.2))).symm
    exact h01G (l311_adj_of_shared hG hs hJ hJG hS (c.mem 0) (hS (c.mem 1))
      (fun e => (by decide : (0 : Fin 9) ≠ 1) (c.verts.injective e)) hR0.1 hR1.1 he)
  have hExt : ∃ b ∈ S, ∃ u ∈ ordinary G s.left \ S, G.Adj b u := by
    by_contra hn
    push Not at hn
    have hIso : IsolatedO5 G s.left S := by
      use hOrd
      constructor
      · refine ⟨BK.O5Copy.mk c.verts c.setEq ?_⟩
        intro i j
        exact ((l64 hG hs hFull hJG hS c hShare).1 _ (c.mem i) _ (c.mem j)).trans (c.adjSpec i j)
      · exact hn
    exact hNoIso hIso
  obtain ⟨b,hbS,u,hu,hbu⟩ := hExt
  obtain ⟨i,hi⟩ := c.exists_vertex hbS
  have huO := (mem_sdiff.mp hu).1
  have huL := (mem_sdiff.mp huO).1
  have huS := (mem_sdiff.mp hu).2
  have hRel (h : ¬ s.ReleasableLeft (c.verts i)) : False := by
    have hN := (hProps i).2.2.2.2.2 h
    exact huS (mem_nb.mp (hN.symm ▸ mem_nb.mpr ⟨huO,hi.symm ▸ hbu⟩)).1
  have hi5 : 5 ≤ i.val := by
    by_contra hn
    by_cases hH : i.val < 2
    · have hd : (nb J S (c.verts i)).card = 5 := by rw [c.degree,if_pos hH]
      have hN := ((hProps i).2.2.2.2.1 hd).2
      exact huS (mem_nb.mp (hN.symm ▸ mem_nb.mpr ⟨huL,hi.symm ▸ hbu⟩)).1
    · exact hRel (hTriFix i ⟨by omega,by omega⟩)
  have hbR : s.ReleasableLeft b := hi ▸ not_not.mp hRel
  have hHi := (show ∀ i : Fin 9, 5 ≤ i.val → o5Graph.Adj 0 i ∨ o5Graph.Adj 1 i by decide) i hi5
  have hExp := l64 hG hs hFull hJG hS c hShare
  have hTerm := o5_terminal_pair c
  have hResult (a : Fin 9) (ht : Terminal J S (c.verts a))
      (hadj : o5Graph.Adj a i) (haR : s.ReleasableLeft (c.verts a))
      (he : s.ExposedLeft (c.verts a)) :
      ∃ x, Terminal J S x ∧ s.ExposedLeft x ∧
        ∃ b ∈ s.releasables.erase x, nb G s.right b = nb G s.right x ∧
          ∃ i : Fin 9, 5 ≤ i.val ∧ c.verts i = b := by
    have hAdj : G.Adj (c.verts a) b := hi ▸ hJG ((c.adjSpec a i).mpr hadj)
    exact ⟨c.verts a,ht,he,b,mem_erase.mpr
      ⟨hAdj.ne.symm,State.mem_releasables.mpr ⟨hS hbS,hbR⟩⟩,
      hShare b _ (hS hbS) (hS (c.mem a)) hbR haR hAdj.symm,i,hi5,hi⟩
  exact hHi.elim
    (fun h => hResult 0 hTerm.1 h hR0.1 hExp.2.1)
    (fun h => hResult 1 hTerm.2 h hR1.1 hExp.2.2)



lemma replacement_entrant_free (F : FirstFamily G) (hG : Host G)
    {s t : State G} (hs : s ∈ F.carrier) {x y : V} (hd : s.DirectReplacement t x y)
    (hf : s.FreeLeft x) : t.FreeLeft y := by
  obtain ⟨hFull,hx,hRel,r,hEx,hyV,ho,rfl⟩ := hd
  let p := s.vacateLeft hx
  have hp : p ∈ F.carrier := F.closed hs (FirstStep.releaseLeft hx hFull hf hRel)
  have hxBlocked : ¬ p.swap.OpenLeft x := by
    intro hOpen
    exact hOpen _ (insert_subset_insert _ (nb_sub _ _)) (support_five hG (F.primary s hs) hx hRel)
  have hStep : VacancyStep (p,x) (r.swap,y) :=
    VacancyStep.right (by rw [show r.swap.swap = r by cases r; rfl]; exact hEx) hxBlocked
  have hr : r.swap ∈ F.carrier := F.closed hp (FirstStep.exchange hStep)
  have ht := F.closed hr (FirstStep.fillLeft hyV ho)
  intro C hC hn hyC
  have hn' : ¬ r.swap.OptionalLeft C := fun h => hn ((F.optional _ hr _ ht false C).mp h)
  have hPres : Present (G := G) r.swap.left C := (F.required _ hr _ ht false C hn').mpr hC
  obtain ⟨K,hKSub,hK,_⟩ := (incidence_iff_present hG (F.primary _ hr) hyV).mpr ⟨hPres,hyC⟩
  exact ho K hKSub hK



set_option maxHeartbeats 750000 in
/-- An O₅ witness admits a balanced directed move at an exposed terminal. -/
lemma l76_o5_move (hG : Host G) {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) {H : Bool → Finset V} (ha : F.Anchors H)
    (hTips : F.MaximalTips H) {root base s : State G} (hAd : I.Admissible H root)
    (hGeom : I.FullSupportGeometry H root base) (hs : I.OptimalState H root base s)
    {S : Finset V} (hJG : J ≤ G) (hS : S ⊆ s.left) (c : O5Copy J S) :
    ∃ x y t, Terminal J S x ∧ s.ExposedLeft x ∧ t.FreeLeft y ∧
      I.DirectedMove H root base s t x y := by
  classical
  have hReduced : I.ReducedState H root base s := hs.1
  have hBalanced : I.BalancedState H root base s := hReduced.1
  obtain ⟨hF,hReach,hH,hM,hPath,hFull⟩ := hBalanced.1
  have hP := F.primary s hF
  have hShare : s.SharesSupport := hGeom.1 s hBalanced.1 false
  have hZero := l67_zero hG I ha hTips hAd hGeom hReduced
  have hnIso : ¬ IsolatedO5 G s.left S := by
    intro hIso
    have hPos : 0 < isolatedO5Count G s.left :=
      card_pos.mpr ⟨S,mem_filter.mpr ⟨mem_univ _,hIso⟩⟩
    change isolatedO5Count G s.left + isolatedO5Count G s.right = 0 at hZero
    omega
  obtain ⟨x,hTerm,hExp,b,hb,hbQ,_⟩ := l76_o5_terminal hG hP hFull hShare hJG hS c hnIso
  have hxS := hTerm.1
  have hx5 := hTerm.2.1
  have hxL := hS hxS
  have hxR := ((s.critical_degrees hG hP c.critical hJG hS hxS).2.2.2.2.1 hx5).1
  have hxFree : s.FreeLeft x := by
    intro C hC _ hxC
    obtain ⟨R,hR,hxR'⟩ := present_occupant_pack hG hC (mem_inter.mpr ⟨hxL,hxC⟩)
    exact hExp R C hR hxR'
  let Q := nb G s.right x
  let D := s.supportClass x
  let A := s.right ∩ F.balanceChoices H M (true,D)
  have hK := support_five hG hP hxL hxR
  have hK5 : 5 ≤ D.card := hK.2 ▸ card_le_card (FiveReach.subset_class .refl hK)
  have hRight := group_support_on_right hG hP (State.mem_releasables.mpr ⟨hxL,hxR⟩)
  change s.right ∩ D = Q at hRight
  have hSmall := I.l57_small_choices hG ha hTips hAd hBalanced false hxL hxFree hxR
  change (∀ y ∈ A, UniversalIn (G := G) D y ∧
      ∃ t, I.BalancedState H root base t ∧ s.DirectReplacement t x y) ∧
    (D.card = 5 → 2 ≤ A.card) ∧ (D.card = 6 → A.Nonempty ∨
      Clq G D ∧ ∃ z, s.left ∩ D = {x,z} ∧ z ≠ x ∧ z ∈ M.marks false ∧
        ∀ w ∈ s.left, ¬ (G.Adj x w ∧ G.Adj z w)) at hSmall
  have hTarget : ∃ y ∈ Q, ∃ t, I.BalancedState H root base t ∧ s.DirectReplacement t x y := by
    have fromSmall (hne : A.Nonempty) :
        ∃ y ∈ Q, ∃ t, I.BalancedState H root base t ∧ s.DirectReplacement t x y := by
      obtain ⟨y,hy⟩ := hne
      obtain ⟨hyU,t,ht,hd⟩ := hSmall.1 y hy
      exact ⟨y,hRight ▸ mem_inter.mpr ⟨(mem_inter.mp hy).1,hyU.1⟩,t,ht,hd⟩
    by_cases h5 : D.card = 5
    · exact fromSmall (card_pos.mp (by have := hSmall.2.1 h5; omega))
    by_cases h6 : D.card = 6
    · rcases hSmall.2.2 h6 with hA | ⟨_,z,hz,_,hzM,_⟩
      · exact fromSmall hA
      · obtain ⟨hbL,hbR⟩ := State.mem_releasables.mp (mem_of_mem_erase hb)
        have hB : Five G (insert b Q) := by
          change nb G s.right b = Q at hbQ
          rw [← hbQ]
          exact support_five hG hP hbL hbR
        have hCard := (releasable_support hG hP hxL hxR).2.2.2.1.2
        have hStep : FiveStep G (insert x Q) (insert b Q) :=
          ⟨hK,hB,hCard ▸ card_le_card (fun _ hv =>
            mem_inter.mpr ⟨mem_insert_of_mem hv,mem_insert_of_mem hv⟩)⟩
        have hbD : b ∈ D := FiveReach.subset_class (.single hStep) hB (mem_insert_self _ _)
        have hbz := (mem_insert.mp (hz ▸ mem_inter.mpr ⟨hbL,hbD⟩ : b ∈ ({x,z} : Finset V)))
          |>.resolve_left (mem_erase.mp hb).1
        exact (M.not_releasable hG hP hM false ((mem_singleton.mp hbz).symm ▸ hzM) hbR).elim
    · have h7 : 7 ≤ D.card := by omega
      have hCount := I.l53_support_count hG hAd.1 ha hTips hF hH hM hFull false hxL hxFree hxR
        (P := {x}) (by
          intro z hz
          rw [mem_singleton.mp hz]
          exact ⟨hxL,hxFree,hxR,rfl⟩)
      change ({x} : Finset V).card ≤ (Q \ (H true ∪ M.marks true)).card at hCount
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (Q \ (H true ∪ M.marks true)).card by
        rw [card_singleton] at hCount
        omega)
      obtain ⟨hyQ,hyNo⟩ := mem_sdiff.mp hy
      obtain ⟨_,t,ht,hd⟩ := I.l57_large_choice hG ha hTips hBalanced false hxL hxFree hxR hyQ
        (fun h => hyNo (mem_union_left _ h)) (fun h => hyNo (mem_union_right _ h)) h7
      exact ⟨y,hyQ,t,ht,hd⟩
  obtain ⟨y,hyQ,t,ht,hd⟩ := hTarget
  refine ⟨x,y,t,hTerm,hExp,replacement_entrant_free F hG hF hd hxFree,hs,ht,hd,hyQ,?_,b,hb,hbQ⟩
  exact ⟨J,inferInstance,S,c.critical,hJG,hS,hxS,hx5,Or.inr ⟨c⟩⟩



section MoveReach

variable {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    (H : Bool → Finset V) (root base : State G)

end MoveReach

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]


/-- A low touching two nonadjacent highs must be fixed. -/
lemma l76_fixed_of_nonadjacent_highs (hG : Host G) {s : State G} (hs : s.Primary)
    (hShare : s.SharesSupport) {S : Finset V} (hJ : Critical4 J S)
    (hJG : J ≤ G) (hS : S ⊆ s.left) {u a b : V} (hu : u ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (ha5 : (nb J S a).card = 5) (hb5 : (nb J S b).card = 5)
    (hab : a ≠ b) (hau : J.Adj a u) (hbu : J.Adj b u) (hn : ¬ J.Adj a b) :
    u ∈ s.fixed := by
  refine mem_sdiff.mpr ⟨hJ.subset_ordinary hJG hS hu,?_⟩
  intro huR
  have har := (s.critical_degrees hG hs hJ hJG hS ha).2.2.2.2.1 ha5
  have hbr := (s.critical_degrees hG hs hJ hJG hS hb).2.2.2.2.1 hb5
  have he := (hShare _ _ (hS ha) (hS hu) har.1 (State.mem_releasables.mp huR).2 (hJG hau)).trans
    (hShare _ _ (hS hb) (hS hu) hbr.1 (State.mem_releasables.mp huR).2 (hJG hbu)).symm
  exact hn (mem_nb.mp (har.2.symm ▸ mem_nb.mpr ⟨hS hb,
    l311_adj_of_shared hG hs hJ hJG hS ha (hS hb) hab har.1 hbr.1 he⟩)).2

/-- A low touching only one end of a high edge must be fixed. -/
lemma l76_fixed_of_split_high_edge (hG : Host G) {s : State G} (hs : s.Primary)
    (hShare : s.SharesSupport) {S : Finset V} (hJ : Critical4 J S)
    (hJG : J ≤ G) (hS : S ⊆ s.left) {u a b : V} (hu : u ∈ S)
    (ha : a ∈ S) (hb : b ∈ S) (ha5 : (nb J S a).card = 5) (hb5 : (nb J S b).card = 5)
    (hab : J.Adj a b) (hau : J.Adj a u) (hn : ¬ J.Adj b u) (hub : u ≠ b) :
    u ∈ s.fixed := by
  refine mem_sdiff.mpr ⟨hJ.subset_ordinary hJG hS hu,?_⟩
  intro huR
  have har := (s.critical_degrees hG hs hJ hJG hS ha).2.2.2.2.1 ha5
  have hbr := (s.critical_degrees hG hs hJ hJG hS hb).2.2.2.2.1 hb5
  have he := (hShare _ _ (hS ha) (hS hb) har.1 hbr.1 (hJG hab)).symm.trans
    (hShare _ _ (hS ha) (hS hu) har.1 (State.mem_releasables.mp huR).2 (hJG hau))
  exact hn (mem_nb.mp (hbr.2.symm ▸ mem_nb.mpr ⟨hS hu,
    l311_adj_of_shared hG hs hJ hJG hS hb (hS hu) hub.symm (hbr.1)
      (State.mem_releasables.mp huR).2 he⟩)).2

/-- In an exposed terminal move, the entrant misses a member of the common triangle. -/
lemma l77_terminal_misses (hG : Host G) {s : State G} {S T : Finset V}
    (hJG : J ≤ G) (hS : S ⊆ s.left) {x y : V} (hx : x ∈ S)
    (hExposed : s.ExposedLeft x) (hT : T ⊆ S) (hTri : Clq J T) (h3 : T.card = 3)
    (hXT : ∀ t ∈ T, J.Adj x t) (hy : y ∈ nb G s.right x) :
    ∃ t ∈ T, ¬ G.Adj y t := by
  by_contra hn
  push Not at hn
  let R := insert x T
  have hxT : x ∉ T := fun h => (hXT x h).ne rfl
  have hR : R ⊆ s.left := insert_subset (hS hx) (hT.trans hS)
  have hyR : y ∉ R := fun h => disjoint_left.mp s.sepSides (hR h) (mem_nb.mp hy).1
  have hRC : Clq G R := (show Clq G T from fun a ha b hb hn => hJG (hTri a ha b hb hn)).insert (fun u hu _ => hJG (hXT u hu))
  have h4 : R.card = 4 := by rw [card_insert_of_notMem hxT,h3]
  have hF : Five G (insert y R) := ⟨hRC.insert (by
    intro u hu _
    rcases mem_insert.mp hu with rfl | h
    · exact (mem_nb.mp hy).2.symm
    · exact hn u h),by rw [card_insert_of_notMem hyR,h4]⟩
  exact hExposed R _ ⟨hR,⟨hRC,h4⟩,_,hF,subset_insert _ _,rfl⟩ (mem_insert_self _ _)


namespace OreCase

/-- Adjacency coordinates for a witness in one of the finite Ore forms. -/
structure Copy (o : OreCase) (J : SimpleGraph V) (S : Finset V) where
  vertices : Fin o.size ↪ V
  vertexSet : univ.map vertices = S
  adj : ∀ i j, J.Adj (vertices i) (vertices j) ↔ o.graph.Adj i j

variable {o : OreCase} {S : Finset V}

lemma Copy.mem (e : o.Copy J S) (i : Fin o.size) : e.vertices i ∈ S :=
  (congrArg (e.vertices i ∈ ·) e.vertexSet).mp <| mem_map.mpr ⟨i,mem_univ _,rfl⟩

lemma Copy.exists_vertex (e : o.Copy J S) {v : V} (hv : v ∈ S) :
    ∃ i, e.vertices i = v := by
  obtain ⟨i,_,he⟩ := mem_map.mp (e.vertexSet.symm ▸ hv)
  exact ⟨i,he⟩

lemma Copy.degree (e : o.Copy J S) (i : Fin o.size) :
    (nb J S (e.vertices i)).card = if i.val < o.highCount then 5 else 4 := by
  have h : nb J S (e.vertices i) = (o.graph.neighborFinset i).map e.vertices := by
    ext v
    rw [mem_nb,mem_map]
    constructor
    · rintro ⟨hv,ha⟩
      obtain ⟨j,rfl⟩ := e.exists_vertex hv
      exact ⟨j,(SimpleGraph.mem_neighborFinset _ _ _).mpr ((e.adj i j).mp ha),rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨e.mem j,(e.adj i j).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hj)⟩
  rw [h,card_map,← SimpleGraph.degree,degree_graph]



/-- The low vertices whose contacts with highs force them to be fixed. -/
def forcedFixed (o : OreCase) (u : Fin o.size) : Prop :=
  ∃ a b : Fin o.size, a.val < o.highCount ∧ b.val < o.highCount ∧ a ≠ b ∧ u ≠ b ∧
    o.graph.Adj a u ∧
    ((o.graph.Adj b u ∧ ¬ o.graph.Adj a b) ∨ (o.graph.Adj a b ∧ ¬ o.graph.Adj b u))

instance (o : OreCase) (u : Fin o.size) : Decidable (o.forcedFixed u) := by
  unfold forcedFixed
  infer_instance

lemma Copy.fixed_of_certificate (e : o.Copy J S) (hG : Host G)
    {s : State G} (hs : s.Primary) (hShare : s.SharesSupport)
    (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {u : Fin o.size} (hf : o.forcedFixed u) : e.vertices u ∈ s.fixed := by
  obtain ⟨a,b,ha,hb,hab,hub,hau,h⟩ := hf
  have ha5 : (nb J S (e.vertices a)).card = 5 := by rw [e.degree,if_pos ha]
  have hb5 : (nb J S (e.vertices b)).card = 5 := by rw [e.degree,if_pos hb]
  have hau' := (e.adj a u).mpr hau
  rcases h with ⟨hbu,hn⟩ | ⟨hab',hn⟩
  · exact l76_fixed_of_nonadjacent_highs hG hs hShare hJ hJG hS (e.mem u) (e.mem a) (e.mem b)
      ha5 hb5 (fun h => hab (e.vertices.injective h)) hau'
      ((e.adj b u).mpr hbu) (fun h => hn ((e.adj a b).mp h))
  · exact l76_fixed_of_split_high_edge hG hs hShare hJ hJG hS (e.mem u) (e.mem a) (e.mem b)
      ha5 hb5 ((e.adj a b).mpr hab') hau' (fun h => hn ((e.adj b u).mp h))
      (fun h => hub (e.vertices.injective h))

/-- Evaluate the exclusion rule on the finite witness graph. -/
def excludeAfter (o : OreCase) (fixed : Fin o.size → Bool)
    (x seed : Fin o.size) : Nat → Fin o.size → Bool
  | 0, v => v == seed && v != x
  | n + 1, v =>
    let N := (univ : Finset (Fin o.size)).filter
      fun a => o.graph.Adj v a ∧ excludeAfter o fixed x seed n a = true
    Bool.and (v != x) ((excludeAfter o fixed x seed n v ||
      (fixed v && decide (1 ≤ N.card))) || decide (2 ≤ N.card))

lemma Copy.exclusion_of_certificate (e : o.Copy J S) (hJG : J ≤ G)
    {s : State G} {fixed : Fin o.size → Bool}
    (hFixed : ∀ a, fixed a = true → e.vertices a ∈ s.fixed)
    {x seed : Fin o.size} (n : Nat) {v : Fin o.size}
    (hv : o.excludeAfter fixed x seed n v = true) :
    ExclusionClosure G s.fixed (S.erase (e.vertices x)) (e.vertices seed) (e.vertices v) := by
  have member {a : Fin o.size} (h : a ≠ x) : e.vertices a ∈ S.erase (e.vertices x) :=
    mem_erase.mpr ⟨fun he => h (e.vertices.injective he),e.mem a⟩
  induction n generalizing v with
  | zero =>
    simp only [excludeAfter,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hv
    obtain ⟨rfl,hNe⟩ := hv
    exact ExclusionClosure.seed_mem (member hNe)
  | succ n ih =>
    let N := (univ : Finset (Fin o.size)).filter
      fun a => o.graph.Adj v a ∧ o.excludeAfter fixed x seed n a = true
    change Bool.and (v != x) ((o.excludeAfter fixed x seed n v ||
      (fixed v && decide (1 ≤ N.card))) || decide (2 ≤ N.card)) = true at hv
    simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq] at hv
    have fromMem {a : Fin o.size} (ha : a ∈ N) :
        G.Adj (e.vertices v) (e.vertices a) ∧
          ExclusionClosure G s.fixed (S.erase (e.vertices x)) (e.vertices seed) (e.vertices a) := by
      obtain ⟨hadj,hprev⟩ := (mem_filter.mp ha).2
      exact ⟨hJG ((e.adj v a).mpr hadj),ih hprev⟩
    rcases hv.2 with (h | ⟨hf,hcard⟩) | hcard
    · exact ih h
    · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < N.card by omega)
      exact ExclusionClosure.fixed_step (member hv.1) (hFixed _ hf) (fromMem ha).1 (fromMem ha).2
    · obtain ⟨P,hPN,hP⟩ := exists_subset_card_eq hcard
      obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hP
      have ha := fromMem (hPN (by simp : a ∈ ({a,b} : Finset _)))
      have hb := fromMem (hPN (by simp : b ∈ ({a,b} : Finset _)))
      exact ExclusionClosure.two_step (member hv.1) (fun h => hab (e.vertices.injective h)) ha.1 hb.1 ha.2 hb.2

end OreCase

namespace OreCase

private def o5Mate (x : Fin OreCase.o5.size) : Fin OreCase.o5.size := if x.val = 0 then ⟨1,by decide⟩ else ⟨0,by decide⟩

private def o5Fixed (x b u : Fin OreCase.o5.size) : Bool :=
  decide (OreCase.o5.forcedFixed u ∨
    (OreCase.o5.graph.Adj (o5Mate x) u ∧ OreCase.o5.graph.Adj b u))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma o5_exclusion_certificate :
    ∀ x b u v : Fin OreCase.o5.size, x.val < 2 → 5 ≤ b.val → OreCase.o5.graph.Adj x b →
      (2 ≤ u.val ∧ u.val < 5) → v ≠ x →
      OreCase.o5.excludeAfter (o5Fixed x b) x u 4 v = true := by
  decide +kernel

private lemma o5_mate_high : ∀ x : Fin OreCase.o5.size, x.val < 2 →
    (o5Mate x).val < 2 ∧ x ≠ o5Mate x ∧ ¬ OreCase.o5.graph.Adj x (o5Mate x) := by decide

private lemma o5_triangle_fixed : ∀ j : Fin OreCase.o5.size, 2 ≤ j.val → j.val < 5 →
    OreCase.o5.forcedFixed j := by decide

private lemma o5_available_triangle : ∀ x : Fin 9, x.val < 2 →
    ∀ v : Fin 9, 2 ≤ v.val → v.val < 5 → o5Graph.Adj x v := by decide

private lemma o5_triangle_clique : ∀ i j : Fin 9, 2 ≤ i.val → i.val < 5 →
    2 ≤ j.val → j.val < 5 → i ≠ j → o5Graph.Adj i j := by decide

end OreCase

set_option maxHeartbeats 1200000 in
/-- The move in an O₅ witness exhausts its group for all later moves. -/
lemma l77_o5_no_return (direct : BKMovePremises.DirectedPreservation G) (closed : BKNoReturn.ClosureLaw G) (h1 : DensityH1) (hG : Host G)
    {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {root base s : State G} (hAd : I.Admissible H root)
    (hGeom : I.FullSupportGeometry H root base) (hs : I.OptimalState H root base s)
    {S : Finset V} (hJG : J ≤ G) (hS : S ⊆ s.left) (c : O5Copy J S) :
    ∃ t x y, I.DirectedMove H root base s t x y ∧
      s.groupCarrier (nb G s.right x) ∉ I.usableGroups H root base t := by
  classical
  have hsF := hs.1.1.1
  have hP := F.primary s hsF.1
  have hShare := hGeom.1 s hsF false
  let e : OreCase.o5.Copy J S := ⟨c.verts,c.setEq,c.adjSpec⟩
  obtain ⟨x,y,t,hTerm,hEx,hFreeY,hm⟩ := l76_o5_move hG I ha hTips hAd hGeom hs hJG hS c
  have hm' := hm
  obtain ⟨_,_,hd,hyQ,_,b,hb,hbQ⟩ := hm'
  have hx := hTerm.1
  have hx5 := hTerm.2.1
  have hxInfo := (s.critical_degrees hG hP c.critical hJG hS hx).2.2.2.2.1 hx5
  have hbGroup : b ∈ s.group (nb G s.right x) := State.mem_group.mpr ⟨mem_of_mem_erase hb,hbQ⟩
  obtain ⟨hbL,hbr⟩ := State.mem_releasables.mp (mem_of_mem_erase hb)
  have hbx : b ≠ x := (mem_erase.mp hb).1
  have hxb := l311_adj_of_shared hG hP c.critical hJG hS hx hbL hbx.symm hxInfo.1 hbr hbQ.symm
  have hbS : b ∈ S := (mem_nb.mp (hxInfo.2.symm ▸ mem_nb.mpr ⟨hbL,hxb⟩)).1
  have hxbJ : J.Adj x b := (mem_nb.mp (hxInfo.2.symm ▸ mem_nb.mpr ⟨hbL,hxb⟩)).2
  have hxFree : s.FreeLeft x := by
    intro C hC _ hxC
    obtain ⟨R,hR,hxR⟩ := present_occupant_pack hG hC (mem_inter.mpr ⟨hS hx,hxC⟩)
    exact hEx R C hR hxR
  obtain ⟨i,hi⟩ := e.exists_vertex hx
  obtain ⟨j,hj⟩ := e.exists_vertex hbS
  have hiHigh : i.val < 2 := by
    have hdg := c.degree i
    change (nb J S (e.vertices i)).card = _ at hdg
    rw [hi,hx5] at hdg
    split at hdg <;> omega
  have hij : o5Graph.Adj i j := (e.adj i j).mp (hi.symm ▸ hj.symm ▸ hxbJ)
  have hjLow : 5 ≤ j.val := by
    apply (show ∀ i j : Fin 9, i.val < 2 → o5Graph.Adj i j → 5 ≤ j.val ∨ 2 ≤ j.val ∧ j.val < 5 by decide)
      i j hiHigh hij |>.resolve_right
    intro hjTri
    have hjCert : OreCase.o5.forcedFixed j :=
      OreCase.o5_triangle_fixed j hjTri.1 hjTri.2
    exact (mem_sdiff.mp (hj ▸ e.fixed_of_certificate hG hP hShare c.critical hJG hS hjCert)).2
      (mem_of_mem_erase hb)
  have mate := OreCase.o5_mate_high i hiHigh
  let m : Fin OreCase.o5.size := OreCase.o5Mate i
  have hm5 : (nb J S (e.vertices m)).card = 5 := by
    rw [e.degree]
    exact if_pos (show m.val < OreCase.o5.highCount from mate.1)
  have hmInfo := (s.critical_degrees hG hP c.critical hJG hS (e.mem m)).2.2.2.2.1 hm5
  have hxM : ¬ G.Adj x (e.vertices m) := by
    intro h
    apply mate.2.2
    apply (e.adj i m).mp
    rw [hi]
    exact (mem_nb.mp (hxInfo.2.symm ▸ mem_nb.mpr ⟨hS (e.mem m),h⟩)).2
  have hSup : nb G s.right x ≠ nb G s.right (e.vertices m) := fun h =>
    hxM (l311_adj_of_shared hG hP c.critical hJG hS hx (hS (e.mem m))
      (fun he => mate.2.1 (e.vertices.injective (hi.trans he))) hxInfo.1 hmInfo.1 h)
  have hFix (v : Fin OreCase.o5.size) (hv : OreCase.o5Fixed i j v = true) : e.vertices v ∈ s.fixed := by
    rcases of_decide_eq_true hv with h | ⟨hmv,hjv⟩
    · exact e.fixed_of_certificate hG hP hShare c.critical hJG hS h
    · refine mem_sdiff.mpr ⟨c.critical.subset_ordinary hJG hS (e.mem v),?_⟩
      intro hvR
      have hvr := (State.mem_releasables.mp hvR).2
      have hmEq := hShare _ _ (hS (e.mem m)) (hS (e.mem v)) hmInfo.1 hvr
        (hJG ((e.adj m v).mpr hmv))
      have hbEq := hShare _ _ hbL (hS (e.mem v)) hbr hvr
        (hJG (hj ▸ (e.adj j v).mpr hjv))
      exact hSup (hbQ.symm.trans (hbEq.trans hmEq.symm))
  let A := (univ : Finset (Fin OreCase.o5.size)).filter (fun i => 2 ≤ i.val ∧ i.val < 5)
  let T := A.map e.vertices
  have hT : T ⊆ S := fun v hv => by obtain ⟨l,_,rfl⟩ := mem_map.mp hv; exact e.mem l
  have hTri : Clq J T := by
    intro v hv w hw hn
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hv
    obtain ⟨l,hl,rfl⟩ := mem_map.mp hw
    exact (e.adj k l).mpr (OreCase.o5_triangle_clique k l (mem_filter.mp hk).2.1
      (mem_filter.mp hk).2.2 (mem_filter.mp hl).2.1 (mem_filter.mp hl).2.2
      (fun h => hn (congrArg e.vertices h)))
  have h3 : T.card = 3 := by change (A.map e.vertices).card = 3; rw [card_map]; decide
  have hXT (v : V) (hv : v ∈ T) : J.Adj x v := by
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hv
    rw [← hi]
    exact (e.adj i k).mpr (OreCase.o5_available_triangle i hiHigh k
      (mem_filter.mp hk).2.1 (mem_filter.mp hk).2.2)
  obtain ⟨u,hu,hyu⟩ := l77_terminal_misses hG hJG hS hx hEx hT hTri h3 hXT hyQ
  have hxu := hJG (hXT u hu)
  have huy : u ≠ y := fun h => disjoint_left.mp s.sepSides (hS (hT hu)) (h.symm ▸ (mem_nb.mp hyQ).1)
  refine ⟨t,x,y,hm,closed h1 hG I ha hTips hAd hGeom hm hxFree hFreeY
    c.critical hJG hS hx (mem_erase.mpr ⟨hbx,hbS⟩) hbGroup hxu hyu huy ?_⟩
  intro v hv
  obtain ⟨k,hk,hku⟩ := mem_map.mp hu
  obtain ⟨l,hl⟩ := e.exists_vertex (mem_of_mem_erase hv)
  have hli : l ≠ i := fun h => (mem_erase.mp hv).1 (hl.symm.trans ((congrArg e.vertices h).trans hi))
  rw [← hi,← hku,← hl]
  exact e.exclusion_of_certificate hJG hFix 4
    (OreCase.o5_exclusion_certificate i j k l hiHigh hjLow hij (mem_filter.mp hk).2 hli)




namespace OreCase

variable {o : OreCase} {S : Finset V}

end OreCase

namespace OreCase
variable {o : OreCase} {S : Finset V}

end OreCase

namespace OreCase

variable {o : OreCase}

end OreCase

namespace OreCase

end OreCase

namespace OreCase

end OreCase

end BK

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R2.H2 := by
  intro V _ _ G _ _ direct closed catalog J dec density host F M I H ha tips root base s had geom hs S sub shore copy
  exact BK.l77_o5_no_return direct closed density host I ha tips had geom hs sub shore copy
