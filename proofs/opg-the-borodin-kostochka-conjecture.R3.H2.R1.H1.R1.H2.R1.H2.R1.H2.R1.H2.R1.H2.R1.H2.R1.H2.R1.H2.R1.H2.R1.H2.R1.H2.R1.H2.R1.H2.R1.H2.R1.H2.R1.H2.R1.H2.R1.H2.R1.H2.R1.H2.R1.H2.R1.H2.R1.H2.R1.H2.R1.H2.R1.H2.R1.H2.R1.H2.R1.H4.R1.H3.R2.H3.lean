import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R2
import Mathlib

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


lemma FirstFamily.l45_free_unexposed (F : FirstFamily G) (hG : Host G)
    {s : State G} (hs : s ∈ F.carrier) (hfull : s.vacancies = ∅) {x : V}
    (hx : x ∈ s.left) (hf : s.FreeLeft x) (hr : s.ReleasableLeft x)
    {R C : Finset V} (hR : LabelledPack (G := G) s.left R C) (hxR : x ∈ R) :
    SpecialPair G (fiveClass G (insert x (nb G s.right x))) C := by
  have hp : Present (G := G) s.left C := ⟨R, hR⟩
  have hxC : x ∈ C := by
    obtain ⟨L, hL, hRL, hLC⟩ := hR.2.2
    exact hLC ▸ FiveReach.subset_class .refl hL (hRL hxR)
  obtain ⟨D, hDC, U, hU⟩ : s.OptionalLeft C := by
    by_contra hn
    exact hf C hp hn hxC
  obtain ⟨hRX, hpack, L, hL, hRL, hLC⟩ := hR
  have hne : ¬ L ⊆ R := fun h => by
    have hc := card_le_card h
    rw [hL.2, hpack.2] at hc
    omega
  obtain ⟨y, hyL, hyR⟩ := not_subset.mp hne
  have heL : insert y R = L := eq_of_subset_of_card_le (insert_subset hyL hRL) (by
    rw [card_insert_of_notMem hyR, hpack.2, hL.2])
  have hE : Five G (insert y R) := heL.symm ▸ hL
  obtain ⟨hyQ, _⟩ := l41_extension_class hG (F.primary s hs) hfull hpack hRX hxR hr hyR hE
  have hyC := hLC ▸ FiveReach.subset_class .refl hL hyL
  obtain ⟨hUY, hpackU, K, hK, hUK, hKD⟩ := hU
  have hUD : U ⊆ D := hKD ▸ hUK.trans (FiveReach.subset_class .refl hK)
  have hRC : R ⊆ C := hLC ▸ hRL.trans (FiveReach.subset_class .refl hL)
  have heU : R ∪ U = D ∪ C := by
    apply eq_of_subset_of_card_le (union_subset (hRC.trans subset_union_right) (hUD.trans subset_union_left))
    rw [card_union_of_disjoint (s.sepSides.mono hRX hUY), hpack.2, hpackU.2]
    have hs := card_union_add_card_inter D C
    rw [hDC.sixCard, hDC.fiveClique.2, hDC.commonCard] at hs
    omega
  have hyU := (mem_union.mp (heU.symm ▸ mem_union_right _ hyC)).resolve_left hyR
  have heQ : U = nb G s.right x := by
    by_contra hn
    exact Finset.disjoint_left.mp (red_isolated (support_red hG (F.primary s hs) hx hr) hpackU hUY hn) hyQ hyU
  have hQ : Pack G (nb G s.right x) := heQ ▸ hpackU
  have hB := pack_extend hQ (fun h => (mem_nb.mp h).2.ne rfl) (fun a ha => (mem_nb.mp ha).2)
  have hBC := five_class_of_pack hB hK hQ (subset_insert _ _) (heQ ▸ hUK)
  exact (hBC.trans hKD).symm ▸ hDC


lemma l45_nonfree_required {s : State G} (hG : Host G) (hs : s.Primary)
    (hfull : s.vacancies = ∅) {x : V} (hx : x ∈ s.left) (hr : s.ReleasableLeft x)
    (hnfree : ¬ s.FreeLeft x) (hreq : ¬ s.swap.OptionalLeft (fiveClass G (insert x (nb G s.right x)))) :
    let Q := nb G s.right x
    let K := insert x Q
    let D := fiveClass G K
    ∃ y R C, LabelledPack (G := G) s.left R C ∧ ¬ s.OptionalLeft C ∧ x ∈ R ∧
      y ∉ R ∧ Five G (insert y R) ∧ fiveClass G (insert y R) = C ∧
      (insert x (nb G univ x) ≠ insert y (nb G univ y) →
        (C.card = 5 ∧ D.card = 5) ∨ (C = D ∧ C.card = 8)) := by
  let Q := nb G s.right x
  let K := insert x Q
  let D := fiveClass G K
  have hQ : Pack G Q := (releasable_support hG hs hx hr).2.2.2.1
  have hK : Five G K := pack_extend hQ (fun h => (mem_nb.mp h).2.ne rfl) (fun a ha => (mem_nb.mp ha).2)
  unfold FreeLeft at hnfree
  push Not at hnfree
  obtain ⟨C, hC, hc, hxC⟩ := hnfree
  obtain ⟨R, ⟨hRX, hR, L, hL, hRL, hLC⟩, hxR⟩ := present_occupant_pack hG hC (mem_inter.mpr ⟨hx, hxC⟩)
  have hn : ¬ L ⊆ R := fun h => by
    have hc := card_le_card h
    rw [hL.2, hR.2] at hc
    omega
  obtain ⟨y, hyL, hyR⟩ := not_subset.mp hn
  have heL : insert y R = L := eq_of_subset_of_card_le (insert_subset hyL hRL) (by
    rw [card_insert_of_notMem hyR, hR.2, hL.2])
  have hF : Five G (insert y R) := heL.symm ▸ hL
  have heC : fiveClass G (insert y R) = C := heL ▸ hLC
  refine ⟨y, R, C, ⟨hRX, hR, L, hL, hRL, hLC⟩, hc, hxR, hyR, hF, heC, fun htwin => ?_⟩
  have hU8 : (R ∪ Q).card = 8 := by
    rw [card_union_of_disjoint (s.sepSides.mono hRX (nb_sub _ _)), hR.2, hQ.2]
  have hcases := l42_classes hG hs hfull hR hRX hxR hr hyR hF
  dsimp only at hcases
  have hc' : ¬ s.OptionalLeft (fiveClass G (insert y R)) := fun h => hc (heC ▸ h)
  rcases hcases with ⟨he, hU, _⟩ | ⟨hne, hClC, hClD, hC6, hD6, hsmall, hU⟩
  · exact Or.inr ⟨heC.symm.trans he, by rw [← heC, hU]; exact hU8⟩
  · have hUnion := hU.resolve_right htwin
    have hn (A B E L : Finset V) (hE : Five G E) (hL : Five G L) (hEA : E ⊆ A)
        (hLB : L ⊆ B) (hA : Clq G A) (hA6 : A.card = 6) (hB5 : B.card = 5)
        (heA : fiveClass G E = A) (heB : fiveClass G L = B) (hne : A ≠ B)
        (hU : A ∪ B = R ∪ Q) : SpecialPair G A L := by
      have hBL : B = L := (eq_of_subset_of_card_le hLB (by rw [hB5, hL.2])).symm
      have hsum := card_union_add_card_inter A B
      rw [hU, hU8, hA6, hB5, hBL] at hsum
      exact (BK.SpecialPair.mk (hA) (hA6) (hL) (by omega) ⟨E, hE, hEA, fun h => hne (heA.symm.trans (h.trans heB))⟩)
    have hP : Present (G := G) s.right D := ⟨Q, nb_sub _ _, hQ, K, hK, subset_insert _ _, rfl⟩
    have hKC : K ⊆ D := FiveReach.subset_class .refl hK
    have hFC : insert y R ⊆ fiveClass G (insert y R) := FiveReach.subset_class .refl hF
    have hK5 := hK.2
    have hF5 := hF.2
    have hGeC := card_le_card hFC
    have hGeD := card_le_card hKC
    have hD6' : D.card ≤ 6 := hD6
    have hC6' : (fiveClass G (insert y R)).card ≤ 6 := hC6
    have hnD : ¬ s.swap.OptionalLeft D := hreq
    by_cases h5 : (fiveClass G (insert y R)).card = 5
    · by_cases h5' : D.card = 5
      · exact Or.inl ⟨heC ▸ h5, h5'⟩
      · have h6 : D.card = 6 := by omega
        have hSp := hn D (fiveClass G (insert y R)) K (insert y R) hK hF hKC hFC hClD h6 h5
          rfl rfl (fun h => hne h.symm) ((union_comm _ _).trans hUnion)
        have hCF : fiveClass G (insert y R) = insert y R :=
          (eq_of_subset_of_card_le hFC (by rw [h5, hF5])).symm
        exact False.elim (hc' ⟨D, hCF.symm ▸ hSp, hP⟩)
    · have h6 : (fiveClass G (insert y R)).card = 6 := by omega
      have h5D : D.card = 5 := hsmall.resolve_left h5
      have hSp := hn (fiveClass G (insert y R)) D (insert y R) K hF hK hFC hKC hClC h6 h5D
        rfl rfl hne hUnion
      have he : D = K := (eq_of_subset_of_card_le hKC (by rw [h5D, hK.2])).symm
      exact False.elim (hnD ⟨_, he.symm ▸ hSp, heC.symm ▸ hC⟩)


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
open scoped Classical

noncomputable section

variable {U : Type} [Fintype U] [DecidableEq U] (J : SimpleGraph U) [DecidableRel J.Adj]

namespace Detachable

variable {J} {S E D : Finset U} {u v : U}

private lemma mem_sides (h : Detachable J S u v E D) {x : U} :
    x ∈ E ∪ D ↔ x ∈ S ∧ x ≠ u ∧ x ≠ v := by
  rw [(BK.PairSeparation.split (BK.Detachable.sep h))]
  simp only [mem_erase]
  tauto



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


end Detachable



/-- The high components of a finite graph are cliques. -/
def HighComponents {M : Type} [Fintype M] (A : SimpleGraph M) [DecidableRel A.Adj] : Prop :=
  ∀ a b c, A.degree a = 5 → A.degree b = 5 → A.degree c = 5 →
    a ≠ c → A.Adj a b → A.Adj b c → A.Adj a c


end

end BK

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

namespace O5Copy

variable {J : SimpleGraph V} [DecidableRel J.Adj] {S : Finset V}

end O5Copy

section Reduced

variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace State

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

theorem ore_form_of_catalog
    (catalog : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
    (∀ P : (W : Type) → SimpleGraph W → Prop, (∀ (W : Type) (K : SimpleGraph W), Nonempty (K ≃g (⊤ : SimpleGraph (Fin 5))) → P W K) → (∀ (M N W : Type) (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W) (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W), P M A → P N B → A.Adj x y → (∃ n ∈ S, B.Adj z n) → (∃ n ∉ S, B.Adj z n) → (∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y)) → (∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n') → (∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔ B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S)) → P W K) → P W K ) →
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
        ∀ a b, K.Adj a b ↔ ((rows[(e a).val]?).getD 0).testBit (e b).val = true)
    {W : Type} [Fintype W] {K : SimpleGraph W} [DecidableRel K.Adj]
    (hK : FiveOre K) (hMax : ∀ v, K.degree v ≤ 5) (hHigh : HighComponents K)
    : ∃ s : OreCase, Nonempty (K ≃g s.graph) := by
  have hOre := hK
  simp only [FiveOre, OreComposition, and_imp] at hOre
  obtain ⟨rows, hRows, e, adj⟩ := catalog W K hOre hMax hHigh
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hRows
  rcases hRows with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hLast
  · exact ⟨.complete, ⟨{toEquiv := e, map_rel_iff' := fun {a b} => (adj a b).symm}⟩⟩
  · exact ⟨.o5, ⟨{toEquiv := e, map_rel_iff' := fun {a b} => (adj a b).symm}⟩⟩
  · exact ⟨.doubleSame, ⟨{toEquiv := e, map_rel_iff' := fun {a b} => (adj a b).symm}⟩⟩
  · exact ⟨.doubleDifferent, ⟨{toEquiv := e, map_rel_iff' := fun {a b} => (adj a b).symm}⟩⟩
  · exact ⟨.exceptional, ⟨{toEquiv := e, map_rel_iff' := fun {a b} => (adj a b).symm}⟩⟩
  · exact ⟨.cycleAll, ⟨{toEquiv := e, map_rel_iff' := fun {a b} => (adj a b).symm}⟩⟩
  · exact ⟨.cycleOne, ⟨{toEquiv := e, map_rel_iff' := fun {a b} => (adj a b).symm}⟩⟩
  · subst rows
    exact ⟨.triangle, ⟨{toEquiv := e, map_rel_iff' := fun {a b} => (adj a b).symm}⟩⟩
theorem l63_of_catalog
    (catalog : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
    (∀ P : (W : Type) → SimpleGraph W → Prop, (∀ (W : Type) (K : SimpleGraph W), Nonempty (K ≃g (⊤ : SimpleGraph (Fin 5))) → P W K) → (∀ (M N W : Type) (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W) (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W), P M A → P N B → A.Adj x y → (∃ n ∈ S, B.Adj z n) → (∃ n ∉ S, B.Adj z n) → (∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y)) → (∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n') → (∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔ B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S)) → P W K) → P W K ) →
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
        ∀ a b, K.Adj a b ↔ ((rows[(e a).val]?).getD 0).testBit (e b).val = true)
    {W : Type} [Fintype W] {K : SimpleGraph W} [DecidableRel K.Adj]
    (hK : FiveOre K) (hMax : ∀ v, K.degree v ≤ 5) (hHigh : HighComponents K)
    (hn : ¬ Nonempty (K ≃g (⊤ : SimpleGraph (Fin 5)))) :
    ∃ s : OreCase, s ≠ .complete ∧ Nonempty (K ≃g s.graph) := by
  obtain ⟨s, ⟨e⟩⟩ := ore_form_of_catalog catalog hK hMax hHigh
  refine ⟨s, ?_, ⟨e⟩⟩
  rintro rfl
  apply hn
  exact ⟨e.trans { toEquiv := Equiv.refl _, map_rel_iff' := fun {u v} =>
    (OreCase.complete_adj u v).symm }⟩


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

/-- The clique, order bounds, and six-clique conclusion of Lemma 7.5. -/
lemma l75_geometry (hG : Host G) {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hP : 2 ≤ (s.group (nb G s.right x)).card) :
    let Q := nb G s.right x
    let P := s.group Q
    let D := s.supportClass x
    Clq G P ∧ P ⊆ S ∧ s.right ∩ D = Q ∧ P.card + 4 ≤ D.card ∧
      D.card ≤ 8 ∧ ∃ A ⊆ D, Clq G A ∧ A.card = 6 := by
  classical
  let Q := nb G s.right x
  let P := s.group Q
  let D := s.supportClass x
  have hxR := ((s.critical_degrees hG hs hJ hJG hS hx).2.2.2.2.1 hx5).1
  change 2 ≤ P.card at hP
  have hxP : x ∈ P := State.mem_group.mpr ⟨State.mem_releasables.mpr ⟨hS hx,hxR⟩,rfl⟩
  have hDef : P = s.left.filter (fun v => s.ReleasableLeft v ∧ nb G s.right v = Q) := by
    ext v
    simp only [P,State.mem_group,State.mem_releasables,mem_filter,and_assoc]
  have hp := l311 hG hs hJ hJG hS hx hxR
  change Clq G (s.left.filter _) ∧ _ ∧ _ at hp
  rw [← hDef] at hp
  have hPJ := hp.2.2 ⟨x,mem_inter.mpr ⟨hxP,hx⟩,hx5⟩
  have hQ := (releasable_support hG hs (hS hx) hxR).2.2.2.1
  have hClique : Clq G (P ∪ Q) := by
    intro a ha b hb hne
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hp.1 a ha b hb hne
    · exact (mem_nb.mp ((State.mem_group.mp ha).2.symm ▸ hb)).2
    · exact (mem_nb.mp ((State.mem_group.mp hb).2.symm ▸ ha)).2.symm
    · exact hQ.1 a ha b hb hne
  have hF := support_five hG hs (hS hx) hxR
  have hSub : insert x Q ⊆ P ∪ Q := insert_subset (mem_union_left _ hxP) subset_union_right
  have hU := FiveReach.clique_subset_class hF hClique hSub
  change P ∪ Q ⊆ D at hU
  have hSize : (P ∪ Q).card = P.card + 4 := by
    rw [card_union_of_disjoint (s.sepSides.mono (hPJ.trans hS) (nb_sub _ _)),hQ.2]
  obtain ⟨A,hA,hA6⟩ := exists_subset_card_eq (show 6 ≤ (P ∪ Q).card by omega)
  exact ⟨hp.1,hPJ,group_support_on_right hG hs (State.mem_releasables.mpr ⟨hS hx,hxR⟩),
    hSize ▸ card_le_card hU,hG.class_card hF,A,hA.trans hU,hClique.sub hA,hA6⟩


lemma l75_nonfree_geometry (hG : Host G) {s : State G} (hs : s.Primary)
    (hFull : s.vacancies = ∅) {x : V} (hx : x ∈ s.releasables)
    (hnFree : ¬ s.FreeLeft x) (hSix : 6 ≤ (s.supportClass x).card) :
    let D := s.supportClass x
    let Q := nb G s.right x
    UniversalIn (G := G) D x ∧
      ((D.card = 8 ∧ ¬ s.OptionalLeft D ∧
        ∀ z ∈ s.group Q, ¬ s.FreeLeft z) ∨
        (D.card = 6 ∧ ∃ y ∈ Q, ∃ R,
          LabelledPack (G := G) s.left R (insert y R) ∧ x ∈ R ∧
          (insert y R) ∩ D = {x,y} ∧
          insert x (nb G univ x) = insert y (nb G univ y))) := by
  classical
  let D := s.supportClass x
  let Q := nb G s.right x
  obtain ⟨hxL,hxR⟩ := State.mem_releasables.mp hx
  have hDreq : ¬ s.swap.OptionalLeft D := by
    rintro ⟨B,hB,_⟩
    have := hB.fiveClique.2
    change 6 ≤ D.card at hSix
    omega
  obtain ⟨y,R,C,hR,hCreq,hxR',hyR,hF,hC,hNtwin⟩ :=
    l45_nonfree_required hG hs hFull hxL hxR hnFree hDreq
  obtain ⟨hyQ,_⟩ := l41_extension_class hG hs hFull hR.2.1 hR.1 hxR' hxR hyR hF
  have hK := support_five hG hs hxL hxR
  have hQ := (releasable_support hG hs hxL hxR).2.2.2.1
  have hDmem : insert x Q ⊆ D := FiveReach.subset_class .refl hK
  have hxD : x ∈ D := hDmem (mem_insert_self _ _)
  have hsC := l42_classes hG hs hFull hR.2.1 hR.1 hxR' hxR hyR hF
  change (fiveClass G (insert y R) = D ∧ fiveClass G (insert y R) = R ∪ Q ∧ _) ∨ _ at hsC
  rcases hsC with ⟨hEq,hU,_⟩ | ⟨hNe,hClC,hClD,hC6,hD6,hFive,hUnion⟩
  · have hEU : D = R ∪ Q := hEq.symm.trans hU
    have h8 : D.card = 8 := by
      rw [hEU, card_union_of_disjoint (s.sepSides.mono hR.1 (nb_sub _ _)), hR.2.1.2,hQ.2]
    have hDR : ¬ s.OptionalLeft D := fun h => hCreq ((hC.symm.trans hEq).symm ▸ h)
    refine ⟨⟨hxD,?_⟩,Or.inl ⟨h8,hDR,?_⟩⟩
    · intro v hv hvx
      change v ∈ D at hv
      rw [hEU] at hv
      exact (mem_union.mp hv).elim (fun hvR => hR.2.1.1 x hxR' v hvR hvx.symm)
        (fun hvQ => (mem_nb.mp hvQ).2)
    · intro z hz hFree
      obtain ⟨hzR,hzQ⟩ := State.mem_group.mp hz
      have hzS := State.mem_releasables.mp hzR
      have hzD : z ∈ D := by
        have hzFive : Five G (insert z Q) := by
          change Five G (insert z (nb G s.right x))
          rw [← hzQ]
          exact support_five hG hs hzS.1 hzS.2
        have hQz : fiveClass G (insert z Q) = D := by
          apply FiveReach.class_eq
          apply Relation.ReflTransGen.single
          refine ⟨hzFive,hK,?_⟩
          exact hQ.2 ▸ card_le_card (fun _ hv =>
            mem_inter.mpr ⟨mem_insert_of_mem hv,mem_insert_of_mem hv⟩)
        exact hQz ▸ FiveReach.subset_class .refl hzFive (mem_insert_self _ _)
      have hPres : Present (G := G) s.left D := ⟨R,(hC.symm.trans hEq) ▸ hR⟩
      exact hFree D hPres hDR hzD
  · change Clq G D at hClD
    change D.card ≤ 6 at hD6
    change 6 ≤ D.card at hSix
    have h6 : D.card = 6 := by omega
    have hC5 : (fiveClass G (insert y R)).card = 5 := hFive.resolve_right (show D.card ≠ 5 by omega)
    have hFC : insert y R ⊆ fiveClass G (insert y R) := FiveReach.subset_class .refl hF
    have hCF : fiveClass G (insert y R) = insert y R :=
      (eq_of_subset_of_card_le hFC (by rw [hC5,hF.2])).symm
    have hTwin : insert x (nb G univ x) = insert y (nb G univ y) := by
      by_contra hn
      rcases hNtwin hn with h | h
      · have h5 : D.card = 5 := h.2
        omega
      · exact hNe (hC.trans h.1)
    have hi2 : (insert y R ∩ D).card = 2 := by
      have hyD := hDmem (mem_insert_of_mem hyQ)
      have hSub : ({x,y} : Finset V) ⊆ insert y R ∩ D := by
        intro v hv
        rcases mem_insert.mp hv with rfl | hv
        · exact mem_inter.mpr ⟨mem_insert_of_mem hxR',hxD⟩
        · rw [mem_singleton.mp hv]
          exact mem_inter.mpr ⟨mem_insert_self _ _,hyD⟩
      have hNeXY : x ≠ y := (mem_nb.mp hyQ).2.ne
      have hLo := card_le_card hSub
      rw [card_insert_of_notMem (by simp [hNeXY]),card_singleton] at hLo
      have hShape := hG.l211_shape hK hClD h6 hDmem hF (by rwa [inter_comm]) (fun h => hNe h.symm)
      have hUp := hShape.2.2.1
      rw [inter_comm] at hUp
      by_contra hn
      have h3 : (D ∩ insert y R).card = 3 := by rw [inter_comm]; omega
      have hSpecial : SpecialPair G D (insert y R) :=
        (BK.SpecialPair.mk (hClD) (h6) (hF) (h3) ⟨insert x Q, hK, hDmem, fun h => hNe h.symm⟩)
      have hPresent : Present (G := G) s.right D :=
        ⟨Q,nb_sub _ _,hQ,insert x Q,hK,subset_insert _ _,rfl⟩
      exact hCreq ⟨D,(hCF.symm.trans hC) ▸ hSpecial,hPresent⟩
    have hInter : insert y R ∩ D = {x,y} := by
      apply (eq_of_subset_of_card_le ?_ ?_).symm
      · intro v hv
        rcases mem_insert.mp hv with rfl | hv
        · exact mem_inter.mpr ⟨mem_insert_of_mem hxR',hxD⟩
        · rw [mem_singleton.mp hv]
          exact mem_inter.mpr ⟨mem_insert_self _ _,hDmem (mem_insert_of_mem hyQ)⟩
      · rw [hi2,card_insert_of_notMem (by simp [(mem_nb.mp hyQ).2.ne]),card_singleton]
    exact ⟨⟨hxD,fun v hv hne => hClD x hxD v hv hne.symm⟩,
      Or.inr ⟨h6,y,hyQ,R,(hC.symm.trans hCF) ▸ hR,hxR',hInter,hTwin⟩⟩


/-- A high with a nonadjacent high mate and a common triangle of lows. -/
def Terminal (J : SimpleGraph V) [DecidableRel J.Adj] (S : Finset V) (x : V) : Prop :=
  x ∈ S ∧ (nb J S x).card = 5 ∧
    ∃ c ∈ S, c ≠ x ∧ (nb J S c).card = 5 ∧ ¬ J.Adj x c ∧
      ∃ T ⊆ S, Clq J T ∧ T.card = 3 ∧
        ∀ a ∈ T, (nb J S a).card = 4 ∧ J.Adj x a ∧ J.Adj c a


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


section MoveReach

variable {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    (H : Bool → Finset V) (root base : State G)

end MoveReach

lemma l75_universal {F : FirstFamily G} (hG : Host G)
    {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {s : State G} (hs : s ∈ F.carrier) (hH : Holds H s) (hFull : s.vacancies = ∅)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : V} (hx : x ∈ S) (hx5 : (nb J S x).card = 5)
    (hSize : 2 ≤ (s.group (nb G s.right x)).card)
    {z : V} (hz : z ∈ s.group (nb G s.right x)) :
    UniversalIn (G := G) (s.supportClass x) z := by
  classical
  have hp := F.primary s hs
  have hxR := ((s.critical_degrees hG hp hJ hJG hS hx).2.2.2.2.1 hx5).1
  obtain ⟨hzR,hzQ⟩ := State.mem_group.mp hz
  obtain ⟨hzL,hzr⟩ := State.mem_releasables.mp hzR
  have hK := support_five hG hp (hS hx) hxR
  have hKz := support_five hG hp hzL hzr
  have hQ := (releasable_support hG hp (hS hx) hxR).2.2.2.1
  have he : s.supportClass z = s.supportClass x := by
    unfold State.supportClass
    rw [hzQ] at hKz ⊢
    apply FiveReach.class_eq
    exact .single ⟨hKz,hK,hQ.2 ▸ card_le_card (fun _ hv =>
      mem_inter.mpr ⟨mem_insert_of_mem hv,mem_insert_of_mem hv⟩)⟩
  by_cases hf : s.FreeLeft z
  · have h := (F.l48_potential_universal hG ha hTips hs hH hFull false hzL hf hzr).1
    change UniversalIn (G := G) (s.supportClass z) z at h
    exact he ▸ h
  · obtain ⟨_,_,_,hCard,_,_⟩ := l75_geometry hG hp hJ hJG hS hx hx5 hSize
    have hSix : 6 ≤ (s.supportClass z).card := by rw [he]; omega
    have h := (l75_nonfree_geometry hG hp hFull hzR hf hSix).1
    exact he ▸ h

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]

private lemma nb_card_le_of_deleted (hG : Host G) {R : Finset V} {v : V}
    {A : Finset V} (hA : A ⊆ nb G (univ \ R) v) :
    (nb G R v).card + A.card ≤ 9 := by
  have h := hG.deg v
  rw [nb_univ_split R v] at h
  exact (Nat.add_le_add_left (card_le_card hA) _).trans h

private lemma color_one_of_two_deleted (hG : Host G) {R : Finset V} {c : V → Fin 8}
    (hc : PC G R c) {v a b : V} (hv : v ∉ R)
    (ha : a ∉ R) (hb : b ∉ R) (hne : a ≠ b)
    (hva : G.Adj v a) (hvb : G.Adj v b) :
    ∃ c', PC G (insert v R) c' ∧ ∀ u ∈ R, c' u = c u := by
  have h := nb_card_le_of_deleted hG (R := R) (v := v) (A := {a,b})
    (by simp [insert_subset_iff, mem_nb, ha, hb, hva, hvb])
  rw [card_pair hne] at h
  obtain ⟨c',hc',_,he⟩ := greedy_one (L := fun _ => univ) hc
    (fun _ _ => mem_univ _) hv (by rw [card_univ, Fintype.card_fin]; omega)
  exact ⟨c',hc',he⟩

private lemma color_proxy_pair {R : Finset V} {c : V → Fin 8} (hc : PC G R c)
    {p q : V} (hp : p ∉ R) (hq : q ∉ R) (hpq : p ≠ q) (hn : ¬ G.Adj p q)
    {a : Fin 8} (hap : a ∈ lst G R c p) (haq : a ∈ lst G R c q) :
    ∃ c', PC G ({p,q} ∪ R) c' ∧ c' p = a ∧ c' q = a ∧ ∀ u ∈ R, c' u = c u := by
  let c' : V → Fin 8 := fun v => if v = p ∨ v = q then a else c v
  have hOld (u : V) (hu : u ∈ R) : c' u = c u := by
    have hp' : u ≠ p := fun e => hp (e ▸ hu)
    have hq' : u ≠ q := fun e => hq (e ▸ hu)
    simp [c', hp', hq']
  have hNew (u : V) (hu : u ∈ ({p,q} : Finset V)) : c' u = a := by
    simp only [mem_insert,mem_singleton] at hu
    simp [c', hu]
  have hCross (u : V) (hu : u ∈ ({p,q} : Finset V)) (v : V) (hv : v ∈ R)
      (h : G.Adj u v) : c' u ≠ c' v := by
    rw [hNew u hu,hOld v hv]
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact (mem_lst.mp hap v hv h).symm
    · exact (mem_lst.mp haq v hv h).symm
  refine ⟨c',?_,by simp [c'],by simp [c'],hOld⟩
  intro u hu v hv hadj
  rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
  · simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (hadj.ne rfl).elim
    · exact (hn hadj).elim
    · exact (hn hadj.symm).elim
    · exact (hadj.ne rfl).elim
  · exact hCross u hu v hv hadj
  · exact (hCross v hv u hu hadj.symm).symm
  · rw [hOld u hu,hOld v hv]
    exact hc u hu v hv hadj

/-- Two repeated colors in the common neighborhood exclude adjacent true twins. -/
private lemma twins_finish_coloring (hG : Host G) {x w p q p' q' : V}
    (hxw : G.Adj x w) (hTwin : insert x (nb G univ x) = insert w (nb G univ w))
    {c : V → Fin 8} (hc : PC G (univ \ {x,w}) c)
    (hP : {p,q,p',q'} ⊆ nb G (univ \ {x,w}) x)
    (hP4 : ({p,q,p',q'} : Finset V).card = 4) (h1 : c p = c q) (h2 : c p' = c q') : False := by
  let R : Finset V := univ \ {x,w}
  let A : Finset V := {p,q,p',q'}
  have hN : nb G R x = nb G R w := by
    ext u
    rw [mem_nb,mem_nb]
    apply and_congr_right
    intro hu
    have hux : u ≠ x := fun e => (mem_sdiff.mp hu).2 (by simp [e])
    have huw : u ≠ w := fun e => (mem_sdiff.mp hu).2 (by simp [e])
    simpa [hux,huw,mem_nb] using congrArg (fun S : Finset V => u ∈ S) hTwin
  have hN8 : (nb G R x).card ≤ 8 := by
    have h := hG.deg x
    rw [nb_univ_split ({x,w} : Finset V) x] at h
    have hw : w ∈ nb G {x,w} x := mem_nb.mpr ⟨by simp,hxw⟩
    have := card_pos.mpr ⟨w,hw⟩
    change (nb G {x,w} x).card + (nb G R x).card ≤ 9 at h
    omega
  have hImg : (A.image c).card ≤ 2 := by
    simp only [A,image_insert,image_singleton,h1,h2,insert_idem]
    exact (card_insert_le _ _).trans (by simp)
  have h6 : ((nb G R x).image c).card ≤ 6 := by
    have hCard := card_sdiff_add_card_eq_card hP
    have hU := image_union (f := c) (s₁ := nb G R x \ A) (s₂ := A)
    rw [sdiff_union_of_subset hP] at hU
    rw [hU]
    have := card_union_le ((nb G R x \ A).image c) (A.image c)
    have hle : ((nb G R x \ A).image c).card ≤ (nb G R x \ A).card := card_image_le
    change (nb G R x \ A).card + A.card = (nb G R x).card at hCard
    change A.card = 4 at hP4
    omega
  have hList : 2 ≤ (lst G R c x).card := by rw [lst_card]; omega
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (lst G R c x).card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((lst G R c x).erase a).card by
    rw [card_erase_of_mem ha]; omega)
  have hb' : b ∈ lst G R c w := by
    unfold lst
    rw [← hN]
    exact mem_of_mem_erase hb
  apply hG.no_ext (W := {x,w}) hc (d := fun u => if u = x then a else b)
  · intro u hu v hv huv
    have h : a ≠ b := (mem_erase.mp hb).1.symm
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (huv.ne rfl).elim
    · simpa [hxw.ne.symm] using h
    · simpa [hxw.ne.symm] using h.symm
    · exact (huv.ne rfl).elim
  · intro u hu
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl
    · simpa using ha
    · simpa [hxw.ne.symm] using hb'

set_option maxHeartbeats 1200000 in
/-- The two-proxy coloring used for the nonfree terminal in Lemma 7.6. -/
lemma l76_proxy_obstruction (hG : Host G)
    {x w t k p q p' q' : V} {R : Finset V}
    (hxw : G.Adj x w) (hTwin : insert x (nb G univ x) = insert w (nb G univ w))
    (hR : R ⊆ univ \ {x,w}) (ht : t ∉ {p,q,p',q'} ∪ R)
    (hk : k ∉ insert t ({p,q,p',q'} ∪ R))
    (htk : G.Adj t k) (htu : ∃ u ∉ insert t ({p,q,p',q'} ∪ R), u ≠ k ∧ G.Adj t u)
    (hku : ∃ u ∉ insert k (insert t ({p,q,p',q'} ∪ R)),
        ∃ v ∉ insert k (insert t ({p,q,p',q'} ∪ R)), u ≠ v ∧ G.Adj k u ∧ G.Adj k v)
    (hRest : ∀ u ∈ (univ \ {x,w}) \ insert k (insert t ({p,q,p',q'} ∪ R)),
        G.Adj u x ∧ G.Adj u w)
    (htR : t ∈ univ \ {x,w}) (hkR : k ∈ univ \ {x,w})
    (hPairs : {p,q,p',q'} ⊆ nb G (univ \ {x,w}) x)
    (hCopies : Disjoint ({p,q,p',q'} : Finset V) R)
    (hpq : p ≠ q) (hpq' : p' ≠ q')
    (h1 : p ≠ p') (h2 : p ≠ q') (h3 : q ≠ p') (h4 : q ≠ q')
    (hn : ¬ G.Adj p q) (hn' : ¬ G.Adj p' q')
    (hDeg : ∀ v ∈ ({p,q,p',q'} : Finset V), (nb G R v).card ≤ 4) : False := by
  have notR (v : V) (hv : v ∈ ({p,q,p',q'} : Finset V)) : v ∉ R :=
    fun hr => disjoint_left.mp hCopies hv hr
  have hBound {a b : V} (ha : a ∈ ({p,q,p',q'} : Finset V))
      (hb : b ∈ ({p,q,p',q'} : Finset V)) :
      (nb G R a ∪ nb G R b).card + (if True then 1 else 0) ≤ 9 := by
    have := card_union_le (nb G R a) (nb G R b)
    have := hDeg a ha
    have := hDeg b hb
    simp only [if_true]
    omega
  obtain ⟨c,a,a',hc,hpa,hqa,hp'a',hq'a',hdiff⟩ := hG.proxy2 R
    (notR p (by simp)) (notR q (by simp)) (notR p' (by simp)) (notR q' (by simp))
    hpq h1 h2 h3 h4 True (hBound (by simp) (by simp)) (hBound (by simp) (by simp))
  obtain ⟨c₁,hc₁,hp,hq,he₁⟩ := color_proxy_pair hc
    (notR p (by simp)) (notR q (by simp)) hpq hn hpa hqa
  have list₂ {v : V} (hv : a' ∈ lst G R c v) : a' ∈ lst G ({p,q} ∪ R) c₁ v := by
    apply mem_lst.mpr
    intro u hu hadj
    rcases mem_union.mp hu with hu | hu
    · simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl | rfl
      · rw [hp]; exact hdiff trivial
      · rw [hq]; exact hdiff trivial
    · rw [he₁ u hu]; exact mem_lst.mp hv u hu hadj
  obtain ⟨c₂,hc₂,hp',hq',he₂⟩ := color_proxy_pair hc₁
    (by simp [h1.symm,h3.symm,notR p' (by simp)])
    (by simp [h2.symm,h4.symm,notR q' (by simp)])
    hpq' hn' (list₂ hp'a') (list₂ hq'a')
  let U : Finset V := {p,q,p',q'} ∪ R
  have hEq : ({p',q'} : Finset V) ∪ ({p,q} ∪ R) = U := by
    ext v
    simp only [U,mem_insert,mem_singleton,mem_union]
    tauto
  rw [hEq] at hc₂
  have hp₂ : c₂ p = c₂ q := by rw [he₂ p (mem_union_left _ (by simp)),he₂ q (mem_union_left _ (by simp)),hp,hq]
  obtain ⟨u,hu,huk,htu'⟩ := htu
  have hkU : k ∉ U := fun h => hk (mem_insert_of_mem h)
  have huU : u ∉ U := fun h => hu (mem_insert_of_mem h)
  obtain ⟨c₃,hc₃,he₃⟩ := color_one_of_two_deleted hG hc₂ ht hkU huU huk.symm htk htu'
  obtain ⟨v,hv,v',hv',hvv',hkv,hkv'⟩ := hku
  obtain ⟨c₄,hc₄,he₄⟩ := color_one_of_two_deleted hG hc₃ hk
    (fun h => hv (mem_insert_of_mem h)) (fun h => hv' (mem_insert_of_mem h)) hvv' hkv hkv'
  let W : Finset V := univ \ {x,w}
  have hSub : insert k (insert t U) ⊆ W :=
    insert_subset hkR (insert_subset htR (union_subset (hPairs.trans (nb_sub _ _)) hR))
  obtain ⟨c₅,hc₅,_,he₅⟩ := greedy (L := fun _ => univ) hSub hc₄
    (fun _ _ => mem_univ _) (by
      intro v hv
      obtain ⟨hx,hw⟩ := hRest v hv
      have h := nb_card_le_of_deleted hG (R := W) (v := v) (A := {x,w})
        (by simp [insert_subset_iff,mem_nb,W,hx,hw])
      rw [card_pair hxw.ne] at h
      rw [card_univ,Fintype.card_fin]
      omega)
  have he (v : V) (hv : v ∈ U) : c₅ v = c₂ v := by
    rw [he₅ v (mem_insert_of_mem (mem_insert_of_mem hv)),
      he₄ v (mem_insert_of_mem hv),he₃ v hv]
  apply twins_finish_coloring hG hxw hTwin hc₅ hPairs
  · rw [card_insert_of_notMem (by simp [hpq,h1,h2]),
      card_insert_of_notMem (by simp [h3,h4]),card_pair hpq']
  · rw [he p (by simp [U]),he q (by simp [U]),hp₂]
  · rw [he p' (by simp [U]),he q' (by simp [U]),hp',hq']


lemma l76_free_high_move (hG : Host G) {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) {H : Bool → Finset V} (ha : F.Anchors H)
    (hTips : F.MaximalTips H) {root base s : State G} (hAd : I.Admissible H root)
    (hs : I.OptimalState H root base s)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x b : V} (hxS : x ∈ S) (hx5 : (nb J S x).card = 5) (hxFree : s.FreeLeft x)
    (hb : b ∈ s.releasables.erase x) (hbQ : nb G s.right b = nb G s.right x)
    (hType : ¬ DetachableEndpoint J S x ∨ Nonempty (O5Copy J S)) :
    ∃ y t, t.FreeLeft y ∧ I.DirectedMove H root base s t x y := by
  classical
  have hBalanced := hs.1.1
  obtain ⟨hF,hReach,hH,hM,hPath,hFull⟩ := hBalanced.1
  have hP := F.primary s hF
  have hxL := hS hxS
  have hxR := ((s.critical_degrees hG hP hJ hJG hS hxS).2.2.2.2.1 hx5).1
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
  refine ⟨y,t,replacement_entrant_free F hG hF hd hxFree,hs,ht,hd,hyQ,?_,b,hb,hbQ⟩
  exact ⟨J,inferInstance,S,hJ,hJG,hS,hxS,hx5,hType⟩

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


lemma witness_edge_forced (hG : Host G) {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (hA : (nb J S a).card = 5 ∨ a ∈ s.fixed) (hab : G.Adj a b) : J.Adj a b := by
  have h := s.critical_degrees hG hs hJ hJG hS ha
  rcases hA with h5 | hf
  · exact (mem_nb.mp ((h.2.2.2.2.1 h5).2.symm ▸ mem_nb.mpr ⟨hS hb,hab⟩)).2
  · have hn : ¬ s.ReleasableLeft a := fun hr =>
      (mem_sdiff.mp hf).2 (State.mem_releasables.mpr ⟨hS ha,hr⟩)
    exact (mem_nb.mp ((h.2.2.2.2.2 hn).symm ▸ mem_nb.mpr
      ⟨hJ.subset_ordinary hJG hS hb,hab⟩)).2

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


end OreCase

lemma l76_class_at_high_edge (hG : Host G) {F : FirstFamily G}
    {s : State G} (hs : s ∈ F.carrier) (hFull : s.vacancies = ∅)
    {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H) (hH : Holds H s)
    {S T : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x b : V} (hx : x ∈ S) (hb : b ∈ S) (hx5 : (nb J S x).card = 5)
    (hb5 : (nb J S b).card = 5) (hxb : J.Adj x b) (hShare : s.SharesSupport)
    (hT : T ⊆ S) (hbT : b ∉ T) (hMiss : ∀ v ∈ T, ¬ J.Adj b v)
    (hCommon : (nb J S x ∩ nb J S b).card ≤ 1)
    (hUnique : ∀ R ⊆ s.left, Pack G R → x ∈ R → R = insert x T) :
    let D := s.supportClass x
    let Q := nb G s.right x
    b ∈ s.group Q ∧ x ∈ D ∧ b ∈ D ∧ 6 ≤ D.card ∧ D.card ≤ 7 ∧ Disjoint T D ∧
      (s.FreeLeft x → s.ExposedLeft x) := by
  classical
  let D := s.supportClass x
  let Q := nb G s.right x
  have hp := F.primary s hs
  have xInfo := (s.critical_degrees hG hp hJ hJG hS hx).2.2.2.2.1 hx5
  have bInfo := (s.critical_degrees hG hp hJ hJG hS hb).2.2.2.2.1 hb5
  have hxRel := State.mem_releasables.mpr ⟨hS hx,xInfo.1⟩
  have hbRel := State.mem_releasables.mpr ⟨hS hb,bInfo.1⟩
  have hq := hShare _ _ (hS hb) (hS hx) bInfo.1 xInfo.1 (hJG hxb.symm)
  have hxQ : x ∈ s.group Q := State.mem_group.mpr ⟨hxRel,rfl⟩
  have hbQ : b ∈ s.group Q := State.mem_group.mpr ⟨hbRel,hq⟩
  have hSize : 2 ≤ (s.group Q).card := by
    have := card_le_card (show ({x,b} : Finset V) ⊆ s.group Q from by
      simp [insert_subset_iff,hxQ,hbQ])
    rwa [card_pair hxb.ne] at this
  have xU := l75_universal hG ha hTips hs hH hFull hJ hJG hS hx hx5 hSize hxQ
  have bU := l75_universal hG ha hTips hs hH hFull hJ hJG hS hx hx5 hSize hbQ
  have hGeo := l75_geometry hG hp hJ hJG hS hx hx5 hSize
  have hD6 : 6 ≤ D.card := by
    have h : (s.group Q).card + 4 ≤ D.card := hGeo.2.2.2.1
    omega
  have hDQ : s.right ∩ D = Q := hGeo.2.2.1
  have hQC : Q.card = 4 := (releasable_support hG hp (hS hx) xInfo.1).2.2.2.1.2
  have hDL : D ⊆ {x,b} ∪ ((nb J S x ∩ nb J S b) ∪ Q) := by
    intro v hv
    by_cases hL : v ∈ s.left
    · by_cases hPair : v ∈ ({x,b} : Finset V)
      · exact mem_union_left _ hPair
      · have hvx : v ≠ x := fun e => hPair (by simp [e])
        have hvb : v ≠ b := fun e => hPair (by simp [e])
        have hax := xInfo.2.symm ▸ mem_nb.mpr ⟨hL,xU.2 v hv hvx⟩
        have hab := bInfo.2.symm ▸ mem_nb.mpr ⟨hL,bU.2 v hv hvb⟩
        exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hax,hab⟩))
    · exact mem_union_right _ (mem_union_right _ (hDQ ▸
        mem_inter.mpr ⟨(by have h : v ∈ s.left ∪ s.right ∪ s.vacancies := s.cover.symm ▸ mem_univ _; simpa [hL,hFull] using h),hv⟩))
  have hD7 : D.card ≤ 7 := by
    have h := card_le_card hDL
    have h' := card_union_le ({x,b} : Finset V) ((nb J S x ∩ nb J S b) ∪ Q)
    have h'' := card_union_le (nb J S x ∩ nb J S b) Q
    rw [card_pair hxb.ne] at h'
    omega
  have hTD : Disjoint T D := by
    apply disjoint_left.mpr
    intro v hv hvD
    have hvb : v ≠ b := fun e => hbT (e ▸ hv)
    exact hMiss v hv (mem_nb.mp (bInfo.2.symm ▸ mem_nb.mpr ⟨hS (hT hv),bU.2 v hvD hvb⟩)).2
  refine ⟨hbQ,xU.1,bU.1,hD6,hD7,hTD,?_⟩
  intro hFree R C hR hxR
  have hSp := F.l45_free_unexposed hG hs hFull (hS hx) hFree xInfo.1 hR hxR
  obtain ⟨hRL,hPack,L,hL,hSub,hLC⟩ := hR
  have hRC := hUnique R hRL hPack hxR
  have hLC' : L = C := eq_of_subset_of_card_le (hLC ▸ FiveReach.subset_class .refl hL)
    (by rw [hSp.fiveClique.2,hL.2])
  obtain ⟨w,hwL,hwR⟩ := not_subset.mp (show ¬ L ⊆ R from fun h => by
    have := card_le_card h
    rw [hL.2,hPack.2] at this
    omega)
  have hLe : insert w R = L := eq_of_subset_of_card_le (insert_subset hwL hSub)
    (by rw [card_insert_of_notMem hwR,hPack.2,hL.2])
  have hwQ := (l41_extension_class hG hp hFull hPack hRL hxR xInfo.1 hwR (hLe.symm ▸ hL)).1
  have hwD : w ∈ D := by
    change w ∈ Q at hwQ
    exact (mem_inter.mp (hDQ.symm ▸ hwQ)).2
  have hInt : D ∩ C = {x,w} := by
    rw [← hLC',← hLe,hRC]
    ext v
    simp only [mem_inter,mem_insert,mem_singleton]
    have hn : v ∈ T → v ∉ D := fun hv => disjoint_left.mp hTD hv
    have he (h : v = x) : v ∈ D := h.symm ▸ xU.1
    have he' (h : v = w) : v ∈ D := h.symm ▸ hwD
    tauto
  have hCard := hSp.commonCard
  change (D ∩ C).card = 3 at hCard
  rw [hInt,card_pair (mem_nb.mp hwQ).2.ne] at hCard
  omega


namespace OreCase

end OreCase




/-- Classify an Ore witness at a full state with common supports on edges. -/
lemma l76_ore_forms (hG : Host G) {s : State G} (hs : s.Primary)
    (hShare : s.SharesSupport) {S : Finset V} (hJ : Critical4 J S)
    (hJG : J ≤ G) (hS : S ⊆ s.left) (hOre : FiveOre (J.induce (S : Set V))) :
    ∃ o : OreCase, o ≠ .complete ∧ Nonempty (o.Copy J S) := by
  classical
  let K := J.induce (S : Set V)
  have hNb (v : (S : Set V)) : K.degree v = (nb J S v.val).card := by
    rw [SimpleGraph.degree]
    let e : (S : Set V) ↪ V := Function.Embedding.subtype _
    have hEq : (K.neighborFinset v).map e = nb J S v.val := by
      ext u
      rw [mem_nb,mem_map]
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨z.property,(SimpleGraph.mem_neighborFinset K v z).mp hz⟩
      · rintro ⟨hu,ha⟩
        exact ⟨⟨u,hu⟩,(SimpleGraph.mem_neighborFinset K v ⟨u,hu⟩).mpr ha,rfl⟩
    rw [← hEq,card_map]
  have hD (v : (S : Set V)) : K.degree v ≤ 5 := by
    rw [hNb]
    exact (s.critical_degrees hG hs hJ hJG hS v.property).2.2.2.1
  have hHigh : HighComponents K := by
    intro a b c hA hB hC hac hab hbc
    have hA' := (s.critical_degrees hG hs hJ hJG hS a.property).2.2.2.2.1 ((hNb a).symm.trans hA)
    have hB' := (s.critical_degrees hG hs hJ hJG hS b.property).2.2.2.2.1 ((hNb b).symm.trans hB)
    have hC' := (s.critical_degrees hG hs hJ hJG hS c.property).2.2.2.2.1 ((hNb c).symm.trans hC)
    have hab' : J.Adj a.val b.val := hab
    have hbc' : J.Adj b.val c.val := hbc
    have hEq := (hShare _ _ (hS a.property) (hS b.property) hA'.1 hB'.1 (hJG hab')).trans
      (hShare _ _ (hS b.property) (hS c.property) hB'.1 hC'.1 (hJG hbc'))
    have hGac := l311_adj_of_shared hG hs hJ hJG hS a.property (hS c.property)
      (fun he => hac (Subtype.ext he)) hA'.1 hC'.1 hEq
    change J.Adj a.val c.val
    exact (mem_nb.mp (hA'.2.symm ▸ mem_nb.mpr ⟨hS c.property,hGac⟩)).2
  have hNot : ¬ Nonempty (K ≃g (⊤ : SimpleGraph (Fin 5))) := by
    rintro ⟨e⟩
    have hCard := Fintype.card_congr e.toEquiv
    have hCard' := (Fintype.card_coe S).symm.trans hCard
    rw [Fintype.card_fin] at hCard'
    apply s.freeLeft S hS
    refine ⟨?_,hCard'⟩
    intro a ha b hb hn
    apply hJG
    have hNe : e ⟨a,ha⟩ ≠ e ⟨b,hb⟩ := fun he => hn (congrArg Subtype.val (e.injective he))
    exact e.map_rel_iff.mp hNe
  obtain ⟨classify⟩ := (inferInstance : HasOreCatalog)
  obtain ⟨o,ho,⟨e⟩⟩ := l63_of_catalog classify hOre hD hHigh hNot
  let f := e.symm.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨o,ho,⟨f,?_,fun i j => e.symm.map_rel_iff⟩⟩
  ext v
  constructor
  · intro hv
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    exact (e.symm i).property
  · intro hv
    exact mem_map.mpr ⟨e ⟨v,hv⟩,mem_univ _,congrArg Subtype.val (e.symm_apply_apply ⟨v,hv⟩)⟩

namespace OreCase

variable {o : OreCase} {S : Finset V}

lemma Copy.induced_of_fixed (e : o.Copy J S) (hG : Host G)
    {s : State G} (hs : s.Primary) (hShare : s.SharesSupport)
    (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hF : ∀ a b : Fin o.size, a ≠ b →
      (a.val < o.highCount ∨ o.forcedFixed a) ∨ (b.val < o.highCount ∨ o.forcedFixed b)) :
    ∀ a ∈ S, ∀ b ∈ S, G.Adj a b ↔ J.Adj a b := by
  intro a ha b hb
  refine ⟨?_,fun h => hJG h⟩
  intro hab
  obtain ⟨i,rfl⟩ := e.exists_vertex ha
  obtain ⟨j,rfl⟩ := e.exists_vertex hb
  have hForce (k l : Fin o.size) (h : k.val < o.highCount ∨ o.forcedFixed k)
      (hadj : G.Adj (e.vertices k) (e.vertices l)) : J.Adj (e.vertices k) (e.vertices l) :=
    witness_edge_forced hG hs hJ hJG hS (e.mem k) (e.mem l)
      (h.imp (fun hk => by rw [e.degree,if_pos hk])
        (e.fixed_of_certificate hG hs hShare hJ hJG hS)) hadj
  rcases hF i j (fun e' => hab.ne (congrArg e.vertices e')) with hi | hj
  · exact hForce i j hi hab
  · exact (hForce j i hj hab.symm).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma large_fixed_certificate (o : OreCase) (ho : o ≠ .complete) (hO : o ≠ .o5) :
    ∀ a b : Fin o.size, a ≠ b →
      (a.val < o.highCount ∨ o.forcedFixed a) ∨ (b.val < o.highCount ∨ o.forcedFixed b) := by
  cases o <;> first | contradiction | decide +kernel

end OreCase

lemma l76_exclude_terminal_twin (hG : Host G) {x w b p c d : V} {T Z : Finset V}
    (hT : Clq G T) (hT3 : T.card = 3) (hZ : Clq G Z) (hZ3 : Z.card = 3)
    (hTZ : Disjoint T Z) (hAnti : Anticomplete G T Z)
    (hDisjT : Disjoint T {x,w,b,p,c,d}) (hDisjZ : Disjoint Z {x,w,b,p,c,d})
    (hDistinct : [x,w,b,p,c,d].Nodup)
    (hTwin : insert x (nb G univ x) = insert w (nb G univ w))
    (hxw : G.Adj x w) (hxb : G.Adj x b) (hxp : G.Adj x p)
    (hxT : ∀ v ∈ T, G.Adj x v) (hxZ : ∀ v ∈ Z, G.Adj x v)
    (hbZ : ∀ v ∈ Z, G.Adj b v) (hcT : ∀ v ∈ T, G.Adj c v)
    (hcd : G.Adj c d) (hdb : G.Adj d b) (hdp : G.Adj d p) : False := by
  classical
  let A : Finset V := {x,w,b,p,c,d}
  let W := T ∪ Z ∪ A
  let R := univ \ W
  have notR (v : V) (h : v ∈ W) : v ∉ R := fun hv => (mem_sdiff.mp hv).2 h
  have hAW : A ⊆ W := subset_union_right
  have hTW : T ⊆ W := subset_union_left.trans subset_union_left
  have hZW : Z ⊆ W := subset_union_right.trans subset_union_left
  have hTA := disjoint_left.mp hDisjT
  have hZA := disjoint_left.mp hDisjZ
  have hTwinAdj {v : V} (hv : v ≠ w) (ha : G.Adj x v) : G.Adj w v := by
    have hh : v ∈ insert x (nb G univ x) := mem_insert_of_mem (mem_nb.mpr ⟨mem_univ _,ha⟩)
    rw [hTwin,mem_insert] at hh
    rcases hh with rfl | hh
    · exact (hv rfl).elim
    · exact (mem_nb.mp hh).2
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,true_and,and_true] at hDistinct
  obtain ⟨⟨hxw',hxb',hxp',hxc',hxd'⟩,⟨hwb,hwp,hwc,hwd⟩,⟨hbp,hbc,hbd⟩,⟨hpc,hpd⟩,hcd'⟩ := hDistinct
  have hTR (v : V) (hv : v ∈ T) : (nb G R v).card ≤ 4 := by
    have hU : ({x,w,c} : Finset V) ⊆ A := by simp [A,insert_subset_iff]
    have hS : ({x,w,c} : Finset V) ∪ T.erase v ⊆ nb G (univ \ R) v := by
      intro u hu
      rcases mem_union.mp hu with hu | hu
      · refine mem_nb.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,notR u (hAW (hU hu))⟩,?_⟩
        simp only [mem_insert,mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact (hxT v hv).symm
        · exact (hTwinAdj (fun he => hTA hv (by simp [he])) (hxT v hv)).symm
        · exact (hcT v hv).symm
      · obtain ⟨hne,huT⟩ := mem_erase.mp hu
        exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,notR u (hTW huT)⟩,hT _ hv _ huT hne.symm⟩
    have hN := nb_card_le_of_deleted hG hS
    have hDisj : Disjoint ({x,w,c} : Finset V) (T.erase v) :=
      hDisjT.symm.mono hU (erase_subset _ _)
    rw [card_union_of_disjoint hDisj,card_insert_of_notMem (by simp [hxw',hxc']),
      card_pair hwc,card_erase_of_mem hv,hT3] at hN
    omega
  have hZR (v : V) (hv : v ∈ Z) : (nb G R v).card ≤ 4 := by
    have hU : ({x,w,b} : Finset V) ⊆ A := by simp [A,insert_subset_iff]
    have hS : ({x,w,b} : Finset V) ∪ Z.erase v ⊆ nb G (univ \ R) v := by
      intro u hu
      rcases mem_union.mp hu with hu | hu
      · refine mem_nb.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,notR u (hAW (hU hu))⟩,?_⟩
        simp only [mem_insert,mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact (hxZ v hv).symm
        · exact (hTwinAdj (fun he => hZA hv (by simp [he])) (hxZ v hv)).symm
        · exact (hbZ v hv).symm
      · obtain ⟨hne,huZ⟩ := mem_erase.mp hu
        exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,notR u (hZW huZ)⟩,hZ _ hv _ huZ hne.symm⟩
    have hN := nb_card_le_of_deleted hG hS
    have hDisj : Disjoint ({x,w,b} : Finset V) (Z.erase v) :=
      hDisjZ.symm.mono hU (erase_subset _ _)
    rw [card_union_of_disjoint hDisj,card_insert_of_notMem (by simp [hxw',hxb']),
      card_pair hwb,card_erase_of_mem hv,hZ3] at hN
    omega
  obtain ⟨t₁,t₂,t₃,ht₁₂,ht₁₃,ht₂₃,hTe⟩ := card_eq_three.mp hT3
  obtain ⟨z₁,z₂,z₃,hz₁₂,hz₁₃,hz₂₃,hZe⟩ := card_eq_three.mp hZ3
  have ht₁ : t₁ ∈ T := by simp [hTe]
  have ht₂ : t₂ ∈ T := by simp [hTe]
  have ht₃ : t₃ ∈ T := by simp [hTe]
  have hz₁ : z₁ ∈ Z := by simp [hZe]
  have hz₂ : z₂ ∈ Z := by simp [hZe]
  have hz₃ : z₃ ∈ Z := by simp [hZe]
  have hNe {a b : V} (ha : a ∈ T) (hb : b ∈ Z) : a ≠ b := fun he =>
    disjoint_left.mp hTZ ha (he.symm ▸ hb)
  let P : Finset V := {t₁,z₁,t₂,z₂}
  let U := P ∪ R
  have hPW : P ⊆ W := by simp [P,insert_subset_iff,hTW ht₁,hTW ht₂,hZW hz₁,hZW hz₂]
  have hPU : P ⊆ nb G (univ \ {x,w}) x := by
    have hCover : P ⊆ T ∪ Z := by
      simp [P,insert_subset_iff,mem_union,ht₁,ht₂,hz₁,hz₂]
    intro v hv
    rcases mem_union.mp (hCover hv) with hvt | hvz
    · exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun he => hTA hvt (by
        simp only [A,mem_insert,mem_singleton] at he ⊢; tauto)⟩,hxT v hvt⟩
    · exact mem_nb.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun he => hZA hvz (by
        simp only [A,mem_insert,mem_singleton] at he ⊢; tauto)⟩,hxZ v hvz⟩
  have hRA {v : V} (hv : v ∈ A) : v ∉ U := by
    have h1 : v ≠ t₁ := fun h => hTA ht₁ (h ▸ hv)
    have h2 : v ≠ t₂ := fun h => hTA ht₂ (h ▸ hv)
    have h3 : v ≠ z₁ := fun h => hZA hz₁ (h ▸ hv)
    have h4 : v ≠ z₂ := fun h => hZA hz₂ (h ▸ hv)
    simp [U,P,h1,h2,h3,h4,notR v (hAW hv)]
  have ht₃U : t₃ ∉ U := by
    simp [U,P,ht₁₃.symm,ht₂₃.symm,hNe ht₃ hz₁,hNe ht₃ hz₂,notR t₃ (hTW ht₃)]
  have hcU : c ∉ U := hRA (by simp [A])
  have hdU : d ∉ U := hRA (by simp [A])
  have hbU : b ∉ U := hRA (by simp [A])
  have hpU : p ∉ U := hRA (by simp [A])
  have hc3 : c ≠ t₃ := fun h => hTA ht₃ (by simp [← h,A])
  have hd3 : d ≠ t₃ := fun h => hTA ht₃ (by simp [← h,A])
  have hb3 : b ≠ t₃ := fun h => hTA ht₃ (by simp [← h,A])
  have hp3 : p ≠ t₃ := fun h => hTA ht₃ (by simp [← h,A])
  apply l76_proxy_obstruction (R := R) (t := c) (k := d)
      (p := t₁) (q := z₁) (p' := t₂) (q' := z₂) hG hxw hTwin
  · exact sdiff_subset_sdiff Subset.rfl (by simp [insert_subset_iff,hAW (by simp [A] : x ∈ A),
      hAW (by simp [A] : w ∈ A)])
  · exact hcU
  · change d ∉ insert c U
    simp only [mem_insert,not_or]
    exact ⟨Ne.symm hcd'.1,hdU⟩
  · exact hcd
  · exact ⟨t₃,by change t₃ ∉ insert c U; exact fun h => (mem_insert.mp h).elim (fun he => hc3 he.symm) ht₃U,hd3.symm,hcT _ ht₃⟩
  · exact ⟨b,by change b ∉ insert d (insert c U); simp only [mem_insert,not_or]; exact ⟨hbd,hbc,hbU⟩,p,by change p ∉ insert d (insert c U); simp only [mem_insert,not_or]; exact ⟨hpd,hpc,hpU⟩,hbp,hdb,hdp⟩
  · intro v hv
    obtain ⟨hvX,hvU⟩ := mem_sdiff.mp hv
    have hvW : v ∈ W := by
      by_contra h
      exact hvU (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (by simp [R,h]))))
    have hvx : v ≠ x := fun h => (mem_sdiff.mp hvX).2 (by simp [h])
    have hvw : v ≠ w := fun h => (mem_sdiff.mp hvX).2 (by simp [h])
    have hvc : v ≠ c := fun h => hvU (by simp [h])
    have hvd : v ≠ d := fun h => hvU (by simp [h])
    have hAdj : G.Adj x v := by
      rcases mem_union.mp hvW with h | h
      · exact (mem_union.mp h).elim (hxT v) (hxZ v)
      · simp only [A,mem_insert,mem_singleton] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hvx rfl).elim
        · exact (hvw rfl).elim
        · exact hxb
        · exact hxp
        · exact (hvc rfl).elim
        · exact (hvd rfl).elim
    exact ⟨hAdj.symm,(hTwinAdj hvw hAdj).symm⟩
  · simp [Ne.symm hxc',Ne.symm hwc]
  · simp [Ne.symm hxd',Ne.symm hwd]
  · exact hPU
  · exact disjoint_left.mpr (fun v hv => notR v (hPW hv))
  · exact hNe ht₁ hz₁
  · exact hNe ht₂ hz₂
  · exact ht₁₂
  · exact hNe ht₁ hz₂
  · exact (hNe ht₂ hz₁).symm
  · exact hz₁₂
  · exact hAnti _ ht₁ _ hz₁
  · exact hAnti _ ht₂ _ hz₂
  · intro v hv
    change v ∈ P at hv
    simp only [P,mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact hTR _ ht₁
    · exact hZR _ hz₁
    · exact hTR _ ht₂
    · exact hZR _ hz₂



lemma l76_nonfree_terminal_data (hG : Host G) {s : State G} (hs : s.Primary)
    (hFull : s.vacancies = ∅) {x b : V} {T : Finset V}
    (hx : x ∈ s.releasables) (hb : b ∈ s.group (nb G s.right x)) (hxb : G.Adj x b)
    (hnFree : ¬ s.FreeLeft x)
    (hSize : 6 ≤ (s.supportClass x).card ∧ (s.supportClass x).card ≤ 7)
    (hT : T ⊆ s.left) (h3 : T.card = 3) (hTD : Disjoint T (s.supportClass x))
    (hUnique : ∀ R ⊆ s.left, Pack G R → x ∈ R → R = insert x T) :
    let Q := nb G s.right x
    let D := s.supportClass x
    ∃ w ∈ Q, D = insert x (insert b Q) ∧ Clq G D ∧
      Anticomplete G T (Q.erase w) ∧
      insert x (nb G univ x) = insert w (nb G univ w) := by
  classical
  let Q := nb G s.right x
  let D := s.supportClass x
  obtain ⟨hxL,hxr⟩ := State.mem_releasables.mp hx
  obtain ⟨hbR,hbQ⟩ := State.mem_group.mp hb
  obtain ⟨hbL,hbr⟩ := State.mem_releasables.mp hbR
  have hQ := (releasable_support hG hs hxL hxr).2.2.2.1
  have hK := support_five hG hs hxL hxr
  have hNotQ (v : V) (hv : v ∈ s.left) : v ∉ Q :=
    fun h => disjoint_left.mp s.sepSides hv (nb_sub _ _ h)
  have hSub : insert x Q ⊆ D := FiveReach.subset_class .refl hK
  obtain ⟨_,hAlt⟩ := l75_nonfree_geometry hG hs hFull hx hnFree hSize.1
  rcases hAlt with ⟨h8,_,_⟩ | ⟨h6,w,hw,R,hR,hxR,hInter,hTwin⟩
  · have := hSize.2
    omega
  have hCl : Clq G (insert x (insert b Q)) :=
    (hQ.1.insert (fun v hv _ => (mem_nb.mp (hbQ.symm ▸ hv)).2)).insert (by
      intro v hv _
      exact (mem_insert.mp hv).elim (fun he => he.symm ▸ hxb) (fun hv => (mem_nb.mp hv).2))
  have hTopSub : insert x Q ⊆ insert x (insert b Q) := insert_subset_insert _ (subset_insert _ _)
  have hD : D = insert x (insert b Q) := (eq_of_subset_of_card_le
    (FiveReach.clique_subset_class hK hCl hTopSub) (by
      have hxB : x ∉ insert b Q := by simp [hxb.ne,hNotQ x hxL]
      change D.card ≤ _
      change D.card = 6 at h6
      rw [card_insert_of_notMem hxB,card_insert_of_notMem (hNotQ b hbL),hQ.2,h6])).symm
  have hxT : x ∉ T := fun ht => disjoint_left.mp hTD ht (hSub (mem_insert_self _ _))
  have hR' := hUnique R hR.1 hR.2.1 hxR
  have hwR : w ∉ R := fun hr => disjoint_left.mp s.sepSides (hR.1 hr) (nb_sub _ _ hw)
  obtain ⟨L,hL,_,hLC⟩ := hR.2.2
  have hLR : L = insert w R := eq_of_subset_of_card_le
    (hLC ▸ FiveReach.subset_class .refl hL)
    (by rw [card_insert_of_notMem hwR,hR.2.1.2,hL.2])
  have hC : Five G (insert w R) := hLR ▸ hL
  have hCClass : fiveClass G (insert w R) = insert w R := hLR ▸ hLC
  have hRNot : fiveClass G (insert x Q) ≠ fiveClass G (insert w R) := by
    rw [hCClass]
    intro he
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < T.card by omega)
    have hvC : v ∈ insert w R := by rw [hR']; exact mem_insert_of_mem (mem_insert_of_mem hv)
    change D = insert w R at he
    change Disjoint T D at hTD
    exact disjoint_left.mp hTD hv (he.symm ▸ hvC)
  have hi : 2 ≤ (D ∩ insert w R).card := by
    rw [inter_comm,hInter,card_pair (mem_nb.mp hw).2.ne]
  have hClD : Clq G D := hD.symm ▸ hCl
  have hShape := hG.l211_shape hK hClD h6 hSub hC hi hRNot
  refine ⟨w,hw,hD,hClD,?_,hTwin⟩
  intro u hu v hv huv
  have hvD : v ∈ D := hSub (mem_insert_of_mem (mem_of_mem_erase hv))
  have huC : u ∈ insert w R := by rw [hR']; exact mem_insert_of_mem (mem_insert_of_mem hu)
  have huD : u ∉ D := disjoint_left.mp hTD hu
  have hvC : v ∉ insert w R := by
    rw [mem_insert]
    exact not_or.mpr ⟨(mem_erase.mp hv).1,
      fun h => disjoint_left.mp s.sepSides (hR.1 h) (nb_sub _ _ (mem_of_mem_erase hv))⟩
  exact hShape.2.2.2 v (mem_sdiff.mpr ⟨hvD,hvC⟩) u (mem_sdiff.mpr ⟨huC,huD⟩) huv.symm


set_option maxHeartbeats 1000000 in
/-- A terminal with distinct cross contacts to the low remainder is free. -/
lemma l76_cross_terminal_free (hG : Host G) {s : State G} (hs : s.Primary)
    (hFull : s.vacancies = ∅) {x b p c d : V} {T : Finset V}
    (hx : x ∈ s.releasables) (hb : b ∈ s.group (nb G s.right x))
    (hp : p ∈ s.left) (hc : c ∈ s.left) (hd : d ∈ s.left)
    (hSize : 6 ≤ (s.supportClass x).card ∧ (s.supportClass x).card ≤ 7)
    (hT : T ⊆ s.left) (hCl : Clq G T) (h3 : T.card = 3)
    (hTD : Disjoint T (s.supportClass x)) (hDisj : Disjoint T {x,b,p,c,d})
    (hUnique : ∀ R ⊆ s.left, Pack G R → x ∈ R → R = insert x T)
    (hDistinct : [x,b,p,c,d].Nodup)
    (hxb : G.Adj x b) (hxp : G.Adj x p) (hcd : G.Adj c d) (hdb : G.Adj d b)
    (hdp : G.Adj d p) (hxT : ∀ v ∈ T, G.Adj x v) (hcT : ∀ v ∈ T, G.Adj c v) :
    s.FreeLeft x := by
  classical
  by_contra hn
  let Q := nb G s.right x
  let D := s.supportClass x
  obtain ⟨w,hw,_,_,hAnti,hTwin⟩ :=
    l76_nonfree_terminal_data hG hs hFull hx hb hxb hn hSize hT h3 hTD hUnique
  let Z := Q.erase w
  have hZ : Z ⊆ s.right := (erase_subset _ _).trans (nb_sub _ _)
  have hwR := (mem_nb.mp hw).1
  obtain ⟨hxL,hxr⟩ := State.mem_releasables.mp hx
  obtain ⟨hbR,hbQ⟩ := State.mem_group.mp hb
  have hbL := (State.mem_releasables.mp hbR).1
  have hQ := (releasable_support hG hs hxL hxr).2.2.2.1
  have hZ3 : Z.card = 3 := by rw [card_erase_of_mem hw,hQ.2]
  have hDT : Disjoint T ({x,w,b,p,c,d} : Finset V) := by
    apply disjoint_left.mpr
    intro v hv h
    rcases mem_insert.mp h with he | h
    · exact disjoint_left.mp hDisj hv (by simp [he])
    rcases mem_insert.mp h with rfl | h
    · exact disjoint_left.mp s.sepSides (hT hv) hwR
    exact disjoint_left.mp hDisj hv (mem_insert_of_mem h)
  have hDZ : Disjoint Z ({x,w,b,p,c,d} : Finset V) := by
    apply disjoint_left.mpr
    intro v hv h
    rcases mem_insert.mp h with rfl | h
    · exact disjoint_left.mp s.sepSides hxL (hZ hv)
    rcases mem_insert.mp h with rfl | h
    · exact (mem_erase.mp hv).1 rfl
    have hL : ({b,p,c,d} : Finset V) ⊆ s.left := by simp [insert_subset_iff,hbL,hp,hc,hd]
    exact disjoint_left.mp s.sepSides (hL h) (hZ hv)
  have hW (v : V) (hv : v ∈ s.left) : v ≠ w :=
    fun he => disjoint_left.mp s.sepSides hv (he.symm ▸ hwR)
  have hND : [x,w,b,p,c,d].Nodup := by
    rw [List.nodup_cons] at hDistinct ⊢
    refine ⟨?_,List.nodup_cons.mpr ⟨?_,hDistinct.2⟩⟩
    · exact fun hm => (List.mem_cons.mp hm).elim (hW x hxL) hDistinct.1
    · simp [Ne.symm (hW b hbL),Ne.symm (hW p hp),Ne.symm (hW c hc),Ne.symm (hW d hd)]
  exact l76_exclude_terminal_twin hG hCl h3 (hQ.1.sub (erase_subset _ _)) hZ3
    (s.sepSides.mono hT hZ) hAnti hDT hDZ hND hTwin (mem_nb.mp hw).2 hxb hxp hxT
    (fun v hv => (mem_nb.mp (mem_of_mem_erase hv)).2)
    (fun v hv => (mem_nb.mp (hbQ.symm ▸ mem_of_mem_erase hv)).2) hcT hcd hdb hdp



lemma l76_shared_contact_free (hG : Host G) {s : State G} (hs : s.Primary)
    (hFull : s.vacancies = ∅) {x b p a : V} {T : Finset V}
    (hx : x ∈ s.releasables) (hb : b ∈ s.group (nb G s.right x))
    (hSize : 6 ≤ (s.supportClass x).card ∧ (s.supportClass x).card ≤ 7)
    (hT : T ⊆ s.left) (h3 : T.card = 3) (hTD : Disjoint T (s.supportClass x))
    (hUnique : ∀ R ⊆ s.left, Pack G R → x ∈ R → R = insert x T)
    (hp : p ∈ s.left) (hpx : p ≠ x) (hpb : p ≠ b)
    (hxb : G.Adj x b) (hxp : G.Adj x p) (hbp : G.Adj b p)
    (hxa : G.Adj x a) (hna : ¬ G.Adj b a) (hab : a ≠ b) :
    s.FreeLeft x ∨ s.FreeLeft b := by
  classical
  by_contra h
  push Not at h
  let Q := nb G s.right x
  let D := s.supportClass x
  obtain ⟨hxL,hxr⟩ := State.mem_releasables.mp hx
  obtain ⟨hbRel,hbQ⟩ := State.mem_group.mp hb
  obtain ⟨hbL,hbr⟩ := State.mem_releasables.mp hbRel
  have hQ := (releasable_support hG hs hxL hxr).2.2.2.1
  have hK := support_five hG hs hxL hxr
  have hKB := support_five hG hs hbL hbr
  have hClass : s.supportClass b = D := by
    change nb G s.right b = Q at hbQ
    unfold State.supportClass
    rw [hbQ] at hKB ⊢
    exact FiveReach.class_eq (.single ⟨hKB,hK,hQ.2 ▸ card_le_card (fun v hv =>
      mem_inter.mpr ⟨mem_insert_of_mem hv,mem_insert_of_mem hv⟩)⟩)
  obtain ⟨w,hw,hD,hCl,_,hTwin⟩ :=
    l76_nonfree_terminal_data hG hs hFull hx hb hxb h.1 hSize hT h3 hTD hUnique
  obtain ⟨_,hAlt⟩ := l75_nonfree_geometry hG hs hFull hbRel h.2 (hClass.symm ▸ hSize.1)
  change nb G s.right b = Q at hbQ
  rcases hAlt with ⟨h8,_,_⟩ | ⟨_,z,hz,_,_,_,_,hTwin'⟩
  · rw [hClass] at h8
    have h7 : D.card ≤ 7 := hSize.2
    omega
  have hzQ : z ∈ Q := hbQ ▸ hz
  have hTwinAdj {u v k : V} (he : insert u (nb G univ u) = insert v (nb G univ v))
      (hkv : k ≠ v) (h : G.Adj u k) : G.Adj v k := by
    have hk : k ∈ insert u (nb G univ u) := mem_insert_of_mem (mem_nb.mpr ⟨mem_univ _,h⟩)
    rw [he,mem_insert] at hk
    exact (mem_nb.mp (hk.resolve_left hkv)).2
  have hwz : w ≠ z := by
    intro he
    rw [← he] at hTwin'
    exact hna (hTwinAdj (hTwin.trans hTwin'.symm) hab hxa)
  have hLeftNe (v u : V) (hv : v ∈ s.left) (hu : u ∈ Q) : v ≠ u :=
    fun he => disjoint_left.mp s.sepSides hv (he.symm ▸ (nb_sub _ _ hu))
  have hwp := hTwinAdj hTwin (hLeftNe p w hp hw) hxp
  have hzp := hTwinAdj hTwin' (hLeftNe p z hp hzQ) hbp
  change D = insert x (insert b Q) at hD
  change Clq G D at hCl
  change w ∈ Q at hw
  have hpD : p ∉ D := by
    have hpQ : p ∉ Q := fun h => disjoint_left.mp s.sepSides hp (nb_sub _ _ h)
    rw [hD]
    simp [hpx,hpb,hpQ]
  have h4 : 4 ≤ (nb G D p).card := by
    have hSub : {x,b,w,z} ⊆ nb G D p := by
      rw [hD]
      simp [insert_subset_iff,mem_nb,hxp.symm,hbp.symm,hwp.symm,hzp.symm,hw,hzQ]
    have hCard := card_le_card hSub
    rw [card_insert_of_notMem (by simp [hxb.ne,hLeftNe x w hxL hw,hLeftNe x z hxL hzQ]),
      card_insert_of_notMem (by simp [hLeftNe b w hbL hw,hLeftNe b z hbL hzQ]),card_pair hwz] at hCard
    exact hCard
  have h5 : 5 ≤ (nb G D p).card := by
    by_contra hn
    have hCard := card_sdiff_add_card_eq_card (nb_sub (G := G) D p)
    have hMiss : 2 ≤ (D \ nb G D p).card := by have h6 : 6 ≤ D.card := hSize.1; omega
    have := hG.l21c hCl hpD (by omega) hMiss
    omega
  obtain ⟨L,hLN,hL5⟩ := exists_subset_card_eq h5
  have hLD := hLN.trans (nb_sub _ _)
  have hL : Five G L := ⟨hCl.sub hLD,hL5⟩
  have hReach := ((hG.l29 hK).2 L hL).mpr hLD
  have hpL : p ∈ fiveClass G L := FiveReach.clique_subset_class hL
    (hL.1.insert (fun u hu _ => (mem_nb.mp (hLN hu)).2)) (subset_insert _ _) (mem_insert_self _ _)
  have hEq : D = fiveClass G L := FiveReach.class_eq hReach
  exact hpD (hEq.symm ▸ hpL)


namespace OreCase
variable {o : OreCase} {S : Finset V}

private def UniqueTerminalPack (o : OreCase) (x : Fin o.size) (T : Finset (Fin o.size)) : Prop :=
  ∀ a : Fin o.size, o.graph.Adj x a →
    ∀ b : Fin o.size, o.graph.Adj x b → o.graph.Adj a b →
    ∀ c : Fin o.size, o.graph.Adj x c → o.graph.Adj a c → o.graph.Adj b c →
      ({x,a,b,c} : Finset (Fin o.size)) = insert x T

private instance (o : OreCase) (x : Fin o.size) (T : Finset (Fin o.size)) :
    Decidable (UniqueTerminalPack o x T) := by
  unfold UniqueTerminalPack
  infer_instance

private lemma Copy.unique_terminal_pack (e : o.Copy J S) (hG : Host G)
    {s : State G} (hs : s.Primary) (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x : Fin o.size} (hx : x.val < o.highCount)
    (hInd : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b ↔ J.Adj a b)
    {T : Finset (Fin o.size)} (hU : UniqueTerminalPack o x T)
    (R : Finset V) (hR : R ⊆ s.left) (hPack : Pack G R) (hxR : e.vertices x ∈ R) :
    R = insert (e.vertices x) (T.map e.vertices) := by
  have hx5 : (nb J S (e.vertices x)).card = 5 := by rw [e.degree,if_pos hx]
  have hInfo := (s.critical_degrees hG hs hJ hJG hS (e.mem x)).2.2.2.2.1 hx5
  have hRS : R ⊆ S := by
    intro v hv
    by_cases he : v = e.vertices x
    · exact he.symm ▸ e.mem x
    · exact (mem_nb.mp (hInfo.2.symm ▸ mem_nb.mpr
        ⟨hR hv,hPack.1 _ hxR _ hv (Ne.symm he)⟩)).1
  have h3 : (R.erase (e.vertices x)).card = 3 := by rw [card_erase_of_mem hxR,hPack.2]
  obtain ⟨a,b,c,hab,hac,hbc,hABC⟩ := card_eq_three.mp h3
  have haR : a ∈ R.erase (e.vertices x) := hABC.symm ▸ mem_insert_self _ _
  have hbR : b ∈ R.erase (e.vertices x) := hABC.symm ▸ (by simp : b ∈ ({a,b,c} : Finset V))
  have hcR : c ∈ R.erase (e.vertices x) := hABC.symm ▸ (by simp : c ∈ ({a,b,c} : Finset V))
  obtain ⟨i,rfl⟩ := e.exists_vertex (hRS (mem_of_mem_erase haR))
  obtain ⟨j,rfl⟩ := e.exists_vertex (hRS (mem_of_mem_erase hbR))
  obtain ⟨k,rfl⟩ := e.exists_vertex (hRS (mem_of_mem_erase hcR))
  have hxI : x ≠ i := fun he => (mem_erase.mp haR).1 (congrArg e.vertices he.symm)
  have hxJ : x ≠ j := fun he => (mem_erase.mp hbR).1 (congrArg e.vertices he.symm)
  have hxK : x ≠ k := fun he => (mem_erase.mp hcR).1 (congrArg e.vertices he.symm)
  have hiJ : i ≠ j := fun he => hab (congrArg e.vertices he)
  have hiK : i ≠ k := fun he => hac (congrArg e.vertices he)
  have hjK : j ≠ k := fun he => hbc (congrArg e.vertices he)
  have hAdj {u v : Fin o.size} (hu : e.vertices u ∈ R) (hv : e.vertices v ∈ R)
      (hne : u ≠ v) : o.graph.Adj u v := (e.adj u v).mp
    ((hInd _ (e.mem u) _ (e.mem v)).mp (hPack.1 _ hu _ hv (fun h => hne (e.vertices.injective h))))
  have hI := mem_of_mem_erase haR
  have hJ' := mem_of_mem_erase hbR
  have hK := mem_of_mem_erase hcR
  have hE := congrArg (fun L : Finset (Fin o.size) => L.map e.vertices)
    (hU i (hAdj hxR hI hxI) j (hAdj hxR hJ' hxJ) (hAdj hI hJ' hiJ)
      k (hAdj hxR hK hxK) (hAdj hI hK hiK) (hAdj hJ' hK hjK))
  simpa [← hABC,insert_erase hxR] using hE

private def NoLowFourContact (o : OreCase) (x : Fin o.size) : Prop :=
  ∀ a : Fin o.size, o.graph.Adj x a → o.highCount ≤ a.val →
    ∀ b : Fin o.size, o.highCount ≤ b.val → o.graph.Adj a b →
    ∀ c : Fin o.size, o.highCount ≤ c.val → o.graph.Adj a c → o.graph.Adj b c →
    ∀ d : Fin o.size, o.highCount ≤ d.val →
      ¬ (o.graph.Adj a d ∧ o.graph.Adj b d ∧ o.graph.Adj c d)

private instance (o : OreCase) (x : Fin o.size) : Decidable (NoLowFourContact o x) := by
  unfold NoLowFourContact
  infer_instance

private lemma Copy.not_detachable (e : o.Copy J S) (hJ : Critical4 J S)
    {x : Fin o.size} (hNo : NoLowFourContact o x) : ¬ DetachableEndpoint J S (e.vertices x) := by
  intro h
  obtain ⟨m,E,D,h⟩ := h
  have hDeg (v : V) (hv : v ∈ S) : (nb J S v).card ≤ 5 := by
    obtain ⟨i,rfl⟩ := e.exists_vertex hv
    rw [e.degree]
    split <;> decide
  have hDE := (BK.Detachable.sep h).l310_degrees hJ hDeg (h.color_relations hJ).1 (h.color_relations hJ).2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (nb J D (e.vertices x)).card by rw [hDE.2.2.1]; decide)
  obtain ⟨haD,hxa⟩ := mem_nb.mp ha
  have h3 : (D.erase a).card = 3 := by rw [card_erase_of_mem haD,BK.Detachable.four h]
  obtain ⟨b,c,d,hbc,hbd,hcd,hE⟩ := card_eq_three.mp h3
  have hbD : b ∈ D.erase a := hE.symm ▸ mem_insert_self _ _
  have hcD : c ∈ D.erase a := hE.symm ▸ (by simp : c ∈ ({b,c,d} : Finset V))
  have hdD : d ∈ D.erase a := hE.symm ▸ (by simp : d ∈ ({b,c,d} : Finset V))
  have hDS : D ⊆ S := fun v hv => by
    have he := mem_union_right E hv
    rw [(BK.PairSeparation.split (BK.Detachable.sep h))] at he
    exact mem_of_mem_erase (mem_of_mem_erase he)
  obtain ⟨i,rfl⟩ := e.exists_vertex (hDS haD)
  obtain ⟨j,rfl⟩ := e.exists_vertex (hDS (mem_of_mem_erase hbD))
  obtain ⟨k,rfl⟩ := e.exists_vertex (hDS (mem_of_mem_erase hcD))
  obtain ⟨l,rfl⟩ := e.exists_vertex (hDS (mem_of_mem_erase hdD))
  have hiJ : i ≠ j := fun he => (mem_erase.mp hbD).1 (congrArg e.vertices he.symm)
  have hiK : i ≠ k := fun he => (mem_erase.mp hcD).1 (congrArg e.vertices he.symm)
  have hiL : i ≠ l := fun he => (mem_erase.mp hdD).1 (congrArg e.vertices he.symm)
  have hjK : j ≠ k := fun he => hbc (congrArg e.vertices he)
  have hjL : j ≠ l := fun he => hbd (congrArg e.vertices he)
  have hkL : k ≠ l := fun he => hcd (congrArg e.vertices he)
  have low {u : Fin o.size} (hu : e.vertices u ∈ D) : o.highCount ≤ u.val := by
    have hLo := h.low hJ hu
    rw [e.degree] at hLo
    split at hLo <;> omega
  have hAdj {u v : Fin o.size} (hu : e.vertices u ∈ D) (hv : e.vertices v ∈ D)
      (hne : u ≠ v) : o.graph.Adj u v :=
    (e.adj u v).mp (BK.Detachable.clique h _ hu _ hv (fun he => hne (e.vertices.injective he)))
  have hJ' := mem_of_mem_erase hbD
  have hK := mem_of_mem_erase hcD
  have hL := mem_of_mem_erase hdD
  exact hNo i ((e.adj x i).mp hxa) (low haD) j (low hJ') (hAdj haD hJ' hiJ)
    k (low hK) (hAdj haD hK hiK) (hAdj hJ' hK hjK) l (low hL)
      ⟨hAdj haD hL hiL,hAdj hJ' hL hjL,hAdj hK hL hkL⟩

end OreCase

namespace OreCase

/-- A trace lists vertices in reverse order of exclusion. -/
private def TraceValid (o : OreCase) (x seed : Fin o.size) : List (Fin o.size) → Prop
  | [] => True
  | a :: L => a ≠ x ∧ (a = seed ∨
      let N := L.toFinset.filter (o.graph.Adj a)
      (o.forcedFixed a ∧ 1 ≤ N.card) ∨ 2 ≤ N.card) ∧ TraceValid o x seed L

private instance (o : OreCase) (x seed : Fin o.size) (L : List (Fin o.size)) :
    Decidable (TraceValid o x seed L) := by
  induction L with
  | nil => exact isTrue trivial
  | cons a L ih =>
    letI := ih
    unfold TraceValid
    infer_instance

private lemma Copy.trace_excludes {o : OreCase} {S : Finset V}
    (e : o.Copy J S) (hG : Host G) {s : State G} (hs : s.Primary)
    (hShare : s.SharesSupport) (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x seed : Fin o.size} {u : V}
    (hSeed : ExclusionClosure G s.fixed (S.erase (e.vertices x)) u (e.vertices seed))
    {L : List (Fin o.size)} (hTrace : TraceValid o x seed L) :
    ∀ a ∈ L, ExclusionClosure G s.fixed (S.erase (e.vertices x)) u (e.vertices a) := by
  induction L with
  | nil => simp
  | cons v L ih =>
    intro a ha
    obtain ⟨hvx,hvPrev,hTail⟩ := hTrace
    rcases List.mem_cons.mp ha with rfl | ha
    · have hDom : e.vertices a ∈ S.erase (e.vertices x) :=
        mem_erase.mpr ⟨fun h => hvx (e.vertices.injective h),e.mem a⟩
      rcases hvPrev with rfl | hPrev
      · exact hSeed
      let N := L.toFinset.filter (o.graph.Adj a)
      have useN {b : Fin o.size} (hb : b ∈ N) :
          G.Adj (e.vertices a) (e.vertices b) ∧
          ExclusionClosure G s.fixed (S.erase (e.vertices x)) u (e.vertices b) :=
        ⟨hJG ((e.adj a b).mpr (mem_filter.mp hb).2),ih hTail _ (List.mem_toFinset.mp (mem_filter.mp hb).1)⟩
      rcases hPrev with ⟨hf,hpos⟩ | h2
      · obtain ⟨b,hb⟩ := card_pos.mp hpos
        exact ExclusionClosure.fixed_step hDom (e.fixed_of_certificate hG hs hShare hJ hJG hS hf) (useN hb).1 (useN hb).2
      · obtain ⟨P,hP,hP2⟩ := exists_subset_card_eq h2
        obtain ⟨b,c,hbc,rfl⟩ := card_eq_two.mp hP2
        have hb := useN (hP (by simp : b ∈ ({b,c} : Finset _)))
        have hc := useN (hP (by simp : c ∈ ({b,c} : Finset _)))
        exact ExclusionClosure.two_step hDom (fun h => hbc (e.vertices.injective h)) hb.1 hc.1 hb.2 hc.2
    · exact ih hTail a ha

private def index (o : OreCase) (v : Nat) : Fin o.size :=
  ⟨v % o.size, Nat.mod_lt _ (by cases o <;> decide)⟩

/-- Coordinates and exclusion trace for an oriented high edge. -/
private structure Site (o : OreCase) where
  x : Fin o.size
  b : Fin o.size
  c : Fin o.size
  seed : Fin o.size
  T : Finset (Fin o.size)
  trace : List (Fin o.size)

private def site (o : OreCase) (x b c seed : Nat) (T trace : List Nat) : Site o :=
  ⟨o.index x,o.index b,o.index c,o.index seed,(T.map o.index).toFinset,trace.map o.index⟩

variable {o : OreCase}

private def Site.Good (a : Site o) : Prop :=
  a.x.val < o.highCount ∧ a.b.val < o.highCount ∧ a.c.val < o.highCount ∧ a.c ≠ a.x ∧
  o.graph.Adj a.x a.b ∧ ¬ o.graph.Adj a.x a.c ∧ a.b ∉ a.T ∧ a.x ∉ a.T ∧ a.c ∉ a.T ∧
  a.T.card = 3 ∧ a.seed ∈ a.T ∧
  (∀ i, i ∈ a.T → o.forcedFixed i ∧ o.highCount ≤ i.val ∧
    o.graph.Adj a.x i ∧ o.graph.Adj a.c i ∧ ¬ o.graph.Adj a.b i) ∧
  (∀ i j, i ∈ a.T → j ∈ a.T → i ≠ j → o.graph.Adj i j) ∧
  ((o.graph.neighborFinset a.x ∩ o.graph.neighborFinset a.b).card ≤ 1) ∧
  UniqueTerminalPack o a.x a.T ∧ NoLowFourContact o a.x ∧
  TraceValid o a.x a.seed a.trace ∧ (∀ v, v ≠ a.x → v ∈ a.trace)

set_option synthInstance.maxSize 512 in
private instance (a : Site o) : Decidable a.Good := by
  unfold Site.Good
  infer_instance

private def preferred : (o : OreCase) → Site o
  | .doubleSame => site .doubleSame 0 2 1 4 [4,5,6] [10,9,2,8,7,3,12,11,6,1,5,4]
  | .doubleDifferent => site .doubleDifferent 0 2 1 4 [4,5,6] [9,8,2,7,3,12,10,11,6,1,5,4]
  | .exceptional => site .exceptional 0 2 1 4 [4,5,6] [11,10,8,2,7,9,3,12,6,1,5,4]
  | .cycleAll => site .cycleAll 0 2 1 6 [6,7,8] [14,13,11,10,2,9,3,4,12,5,15,16,8,1,7,6]
  | .cycleOne => site .cycleOne 5 1 4 12 [12,13,14] [8,7,1,6,0,15,11,2,10,9,3,16,14,4,13,12]
  | .triangle => site .triangle 0 2 1 6 [6,7,8] [14,13,4,12,11,2,10,9,5,3,16,15,8,1,7,6]
  | o => site o 0 0 0 0 [] []

private def sharedReverse : Site .doubleSame :=
  site .doubleSame 2 0 3 7 [7,8,9] [10,6,0,5,4,1,12,11,9,3,8,7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma preferred_good (o : OreCase) (hC : o ≠ .complete) (hO : o ≠ .o5) :
    (preferred o).Good := by
  cases o <;> first | contradiction | decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma sharedReverse_good : sharedReverse.Good := by decide +kernel

end OreCase

namespace OreCase

private lemma Copy.neighbors {o : OreCase} {S : Finset V} (e : o.Copy J S) (x : Fin o.size) :
    nb J S (e.vertices x) = (o.graph.neighborFinset x).map e.vertices := by
  ext v
  rw [mem_nb,mem_map]
  constructor
  · rintro ⟨hv,ha⟩
    obtain ⟨j,rfl⟩ := e.exists_vertex hv
    exact ⟨j,(SimpleGraph.mem_neighborFinset _ _ _).mpr ((e.adj x j).mp ha),rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨e.mem j,(e.adj x j).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hj)⟩

private structure Site.Data {o : OreCase} (a : Site o) {S : Finset V}
    (e : o.Copy J S) (s : State G) : Prop where
  x5 : (nb J S (e.vertices a.x)).card = 5
  b5 : (nb J S (e.vertices a.b)).card = 5
  xRel : e.vertices a.x ∈ s.releasables
  bGroup : e.vertices a.b ∈ s.group (nb G s.right (e.vertices a.x))
  Tsub : a.T.map e.vertices ⊆ S
  Tcard : (a.T.map e.vertices).card = 3
  Tcl : Clq J (a.T.map e.vertices)
  toX : ∀ v ∈ a.T.map e.vertices, J.Adj (e.vertices a.x) v
  toC : ∀ v ∈ a.T.map e.vertices, J.Adj (e.vertices a.c) v
  size : 6 ≤ (s.supportClass (e.vertices a.x)).card ∧ (s.supportClass (e.vertices a.x)).card ≤ 7
  disjoint : Disjoint (a.T.map e.vertices) (s.supportClass (e.vertices a.x))
  unique : ∀ R ⊆ s.left, Pack G R → e.vertices a.x ∈ R → R = insert (e.vertices a.x) (a.T.map e.vertices)
  exposed : s.FreeLeft (e.vertices a.x) → s.ExposedLeft (e.vertices a.x)

set_option maxHeartbeats 1200000 in
private lemma Site.makeData {o : OreCase} {a : Site o} (h : a.Good)
    {F : FirstFamily G} (hG : Host G) {s : State G} (hs : s ∈ F.carrier)
    (hFull : s.vacancies = ∅) {H : Bool → Finset V} (ha : F.Anchors H)
    (hTips : F.MaximalTips H) (hH : Holds H s) (hShare : s.SharesSupport)
    {S : Finset V} (e : o.Copy J S) (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hInd : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b ↔ J.Adj a b) : a.Data e s := by
  obtain ⟨hx,hb,hc,hcx,hxb,hnxc,hbT,hxT,hcT,h3,hseed,hT,hCl,hCommon,hPack,hNo,hTrace,hCov⟩ := h
  have hx5 : (nb J S (e.vertices a.x)).card = 5 := by rw [e.degree,if_pos hx]
  have hb5 : (nb J S (e.vertices a.b)).card = 5 := by rw [e.degree,if_pos hb]
  have hTSub : a.T.map e.vertices ⊆ S := fun v hv => by
    obtain ⟨i,_,rfl⟩ := mem_map.mp hv
    exact e.mem i
  have hbT' : e.vertices a.b ∉ a.T.map e.vertices := fun hv => by
    obtain ⟨i,hi,he⟩ := mem_map.mp hv
    exact hbT (e.vertices.injective he ▸ hi)
  have hMiss : ∀ v ∈ a.T.map e.vertices, ¬ J.Adj (e.vertices a.b) v := by
    intro v hv h
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
    exact (hT i hi).2.2.2.2 ((e.adj _ _).mp h)
  have hCommon' : (nb J S (e.vertices a.x) ∩ nb J S (e.vertices a.b)).card ≤ 1 := by
    rw [e.neighbors,e.neighbors,← map_inter,card_map]
    exact hCommon
  have hX : e.vertices a.x ∈ s.releasables := State.mem_releasables.mpr
    ⟨hS (e.mem a.x),((s.critical_degrees hG (F.primary s hs) hJ hJG hS (e.mem a.x)).2.2.2.2.1 hx5).1⟩
  have hU := e.unique_terminal_pack hG (F.primary s hs) hJ hJG hS hx hInd hPack
  have hData := l76_class_at_high_edge hG hs hFull ha hTips hH hJ hJG hS (e.mem a.x)
    (e.mem a.b) hx5 hb5 ((e.adj a.x a.b).mpr hxb) hShare hTSub hbT' hMiss hCommon' hU
  obtain ⟨hbg,_,_,h6,h7,hDisj,hExp⟩ := hData
  refine ⟨hx5,hb5,hX,hbg,hTSub,by rw [card_map,h3],?_,?_,?_,⟨h6,h7⟩,hDisj,hU,hExp⟩
  · intro u hu v hv hn
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
    exact (e.adj i j).mpr (hCl i j hi hj (fun he => hn (congrArg e.vertices he)))
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
    exact (e.adj a.x i).mpr (hT i hi).2.2.1
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
    exact (e.adj a.c i).mpr (hT i hi).2.2.2.1

set_option maxHeartbeats 1200000 in
private lemma Site.move (closed : BKNoReturn.ClosureLaw G) {o : OreCase} {a : Site o} (h : a.Good)
    (h1 : DensityH1) (hG : Host G)
    {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {root base s : State G} (hAd : I.Admissible H root)
    (hGeom : I.FullSupportGeometry H root base) (hs : I.OptimalState H root base s)
    {S : Finset V} (e : o.Copy J S) (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (data : a.Data e s) (hFree : s.FreeLeft (e.vertices a.x)) :
    ∃ t x y b, Terminal J S x ∧ s.ExposedLeft x ∧ t.FreeLeft y ∧
      b ∈ S ∧ (nb J S b).card = 5 ∧ J.Adj x b ∧ nb G s.right b = nb G s.right x ∧
      I.DirectedMove H root base s t x y ∧
      s.groupCarrier (nb G s.right x) ∉ I.usableGroups H root base t := by
  classical
  obtain ⟨hx,hb,hc,hcx,hxb,hnxc,hbT,hxT,hcT,h3,hseed,hT,hCl,hCommon,hPack,hNo,hTrace,hCov⟩ := h
  let x := e.vertices a.x
  let b := e.vertices a.b
  let c := e.vertices a.c
  have hxbJ : J.Adj x b := (e.adj a.x a.b).mpr hxb
  have hbR := State.mem_group.mp data.bGroup
  obtain ⟨y,t,hFreeY,hm⟩ := l76_free_high_move hG I ha hTips hAd hs hJ hJG hS (e.mem a.x)
    data.x5 hFree (mem_erase.mpr ⟨hxbJ.ne.symm,hbR.1⟩) hbR.2 (Or.inl (e.not_detachable hJ hNo))
  have hTerminal : Terminal J S x := by
    refine ⟨e.mem a.x,data.x5,c,e.mem a.c,fun he => hcx (e.vertices.injective he),?_,
      fun h => hnxc ((e.adj a.x a.c).mp h),_,data.Tsub,data.Tcl,data.Tcard,?_⟩
    · change (nb J S (e.vertices a.c)).card = 5
      rw [e.degree,if_pos hc]
    · intro v hv
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hv
      exact ⟨by rw [e.degree,if_neg (by have := (hT j hj).2.1; omega)],
        data.toX _ hv,data.toC _ hv⟩
  obtain ⟨u,hu,hyu⟩ := l77_terminal_misses hG hJG hS (e.mem a.x) (data.exposed hFree)
    data.Tsub data.Tcl data.Tcard data.toX hm.2.2.2.1
  have hxu := hJG (data.toX _ hu)
  have huy : u ≠ y := fun h => disjoint_left.mp s.sepSides (hS (data.Tsub hu))
    (h.symm ▸ (mem_nb.mp hm.2.2.2.1).1)
  refine ⟨t,x,y,b,hTerminal,data.exposed hFree,hFreeY,e.mem a.b,data.b5,hxbJ,hbR.2,hm,
    closed h1 hG I ha hTips hAd hGeom hm hFree hFreeY hJ hJG hS (e.mem a.x)
      (mem_erase.mpr ⟨hxbJ.ne.symm,e.mem a.b⟩) data.bGroup hxu hyu huy ?_⟩
  obtain ⟨i,hi,hiu⟩ := mem_map.mp hu
  let C := ExclusionClosure G s.fixed (S.erase x) u
  have huC : C u := ExclusionClosure.seed_mem (mem_erase.mpr ⟨hxu.ne.symm,data.Tsub hu⟩)
  have hsF := hs.1.1.1
  have hP := F.primary s hsF.1
  have hShare := hGeom.1 s hsF false
  have hsC : C (e.vertices a.seed) := by
    by_cases he : a.seed = i
    · exact (show e.vertices a.seed = u from (congrArg e.vertices he).trans hiu).symm ▸ huC
    · exact ExclusionClosure.fixed_step (mem_erase.mpr ⟨fun h => hxT (e.vertices.injective h ▸ hseed),e.mem a.seed⟩)
        (e.fixed_of_certificate hG hP hShare hJ hJG hS (hT _ hseed).1)
        (hiu ▸ hJG ((e.adj _ _).mpr (hCl _ _ hseed hi he))) huC
  intro v hv
  obtain ⟨j,hj⟩ := e.exists_vertex (mem_of_mem_erase hv)
  have hjx : j ≠ a.x := fun he => (mem_erase.mp hv).1 (hj.symm.trans (congrArg e.vertices he))
  exact hj ▸ e.trace_excludes hG hP hShare hJ hJG hS hsC hTrace j (hCov j hjx)

end OreCase

namespace OreCase

private def Site.Cross {o : OreCase} (a : Site o) (p d : Fin o.size) : Prop :=
  [a.x,a.b,p,a.c,d].Nodup ∧ p ∉ a.T ∧ d ∉ a.T ∧
    o.graph.Adj a.x p ∧ o.graph.Adj a.c d ∧ o.graph.Adj d a.b ∧ o.graph.Adj d p

private instance {o : OreCase} (a : Site o) (p d : Fin o.size) : Decidable (a.Cross p d) := by
  unfold Site.Cross
  infer_instance

private def crossP (o : OreCase) : Fin o.size := o.index (match o with
  | .doubleDifferent => 10 | .exceptional => 11 | .cycleAll | .cycleOne => 15 | _ => 0)

private def crossD (o : OreCase) : Fin o.size := o.index (match o with
  | .doubleDifferent => 11 | .exceptional => 12 | .cycleAll | .cycleOne => 16 | _ => 0)

private lemma cross_good (o : OreCase) (hC : o ≠ .complete) (hO : o ≠ .o5)
    (hS : o ≠ .doubleSame) (hT : o ≠ .triangle) :
    (preferred o).Cross (crossP o) (crossD o) := by
  cases o <;> first | contradiction | decide

set_option maxHeartbeats 1200000 in
private lemma Site.cross_free {o : OreCase} {a : Site o} (h : a.Good)
    (hG : Host G) {s : State G} (hs : s.Primary) (hFull : s.vacancies = ∅)
    {S : Finset V} (e : o.Copy J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (data : a.Data e s) {p d : Fin o.size} (hCross : a.Cross p d) :
    s.FreeLeft (e.vertices a.x) := by
  obtain ⟨hx,hb,hc,hcx,hxb,hnxc,hbT,hxT,hcT,h3,hseed,hT,hCl,hCommon,hPack,hNo,hTrace,hCov⟩ := h
  obtain ⟨hND,hpT,hdT,hxp,hcd,hdb,hdp⟩ := hCross
  have hDisj : Disjoint (a.T.map e.vertices)
      {e.vertices a.x,e.vertices a.b,e.vertices p,e.vertices a.c,e.vertices d} := by
    apply disjoint_left.mpr
    intro v hv hvD
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
    simp only [mem_insert,mem_singleton,e.vertices.injective.eq_iff] at hvD
    rcases hvD with rfl | rfl | rfl | rfl | rfl
    · exact hxT hi
    · exact hbT hi
    · exact hpT hi
    · exact hcT hi
    · exact hdT hi
  exact l76_cross_terminal_free hG hs hFull data.xRel data.bGroup (hS (e.mem p)) (hS (e.mem a.c))
    (hS (e.mem d)) data.size (data.Tsub.trans hS)
    (fun u hu v hv hn => hJG (data.Tcl u hu v hv hn)) data.Tcard data.disjoint hDisj data.unique
    (by simpa using hND.map e.vertices.injective) (hJG ((e.adj _ _).mpr hxb))
    (hJG ((e.adj _ _).mpr hxp)) (hJG ((e.adj _ _).mpr hcd))
    (hJG ((e.adj _ _).mpr hdb)) (hJG ((e.adj _ _).mpr hdp))
    (fun v hv => hJG (data.toX v hv)) (fun v hv => hJG (data.toC v hv))

private lemma shared_free (hG : Host G) {s : State G} (hs : s.Primary) (hFull : s.vacancies = ∅)
    {S : Finset V} (e : OreCase.doubleSame.Copy J S) (hJ : Critical4 J S)
    (hJG : J ≤ G) (hS : S ⊆ s.left) (data : (preferred .doubleSame).Data e s) :
    s.FreeLeft (e.vertices (preferred .doubleSame).x) ∨ s.FreeLeft (e.vertices sharedReverse.x) := by
  let a := preferred .doubleSame
  let p := OreCase.doubleSame.index 10
  have hxa : J.Adj (e.vertices a.x) (e.vertices a.seed) :=
    (e.adj _ _).mpr (show OreCase.doubleSame.graph.Adj a.x a.seed by decide)
  have hna : ¬ G.Adj (e.vertices a.b) (e.vertices a.seed) := by
    intro h
    exact (show ¬ OreCase.doubleSame.graph.Adj a.b a.seed by decide)
      ((e.adj _ _).mp (witness_edge_forced hG hs hJ hJG hS (e.mem a.b) (e.mem a.seed) (Or.inl data.b5) h))
  change s.FreeLeft (e.vertices a.x) ∨ s.FreeLeft (e.vertices a.b)
  exact l76_shared_contact_free hG hs hFull data.xRel data.bGroup data.size
    (data.Tsub.trans hS) data.Tcard data.disjoint data.unique (hS (e.mem p))
    (fun he => (show p ≠ a.x by decide) (e.vertices.injective he))
    (fun he => (show p ≠ a.b by decide) (e.vertices.injective he))
    (hJG ((e.adj _ _).mpr (show OreCase.doubleSame.graph.Adj a.x a.b by decide)))
    (hJG ((e.adj _ _).mpr (show OreCase.doubleSame.graph.Adj a.x p by decide)))
    (hJG ((e.adj _ _).mpr (show OreCase.doubleSame.graph.Adj a.b p by decide)))
    (hJG hxa) hna (fun he => (show a.seed ≠ a.b by decide) (e.vertices.injective he))

private lemma triangle_free (hG : Host G) {s : State G} (hs : s.Primary)
    (hFull : s.vacancies = ∅) (hShare : s.SharesSupport)
    {S : Finset V} (e : OreCase.triangle.Copy J S) (hJ : Critical4 J S)
    (hJG : J ≤ G) (hS : S ⊆ s.left) (data : (preferred .triangle).Data e s) :
    s.FreeLeft (e.vertices (preferred .triangle).x) := by
  let a := preferred .triangle
  let x := e.vertices a.x
  let b := e.vertices a.b
  let i := OreCase.triangle.index 4
  let z := e.vertices i
  let Q := nb G s.right x
  have hz5 : (nb J S z).card = 5 := by
    change (nb J S (e.vertices i)).card = 5
    rw [e.degree,if_pos (show i.val < OreCase.triangle.highCount by decide)]
  have hzR := ((s.critical_degrees hG hs hJ hJG hS (e.mem i)).2.2.2.2.1 hz5).1
  have hzx : J.Adj z x := (e.adj _ _).mpr (show OreCase.triangle.graph.Adj i a.x by decide)
  have hzQ : z ∈ s.group Q := State.mem_group.mpr ⟨State.mem_releasables.mpr ⟨hS (e.mem i),hzR⟩,
    hShare _ _ (hS (e.mem i)) (hS (e.mem a.x)) hzR (State.mem_releasables.mp data.xRel).2 (hJG hzx)⟩
  have hxQ : x ∈ s.group Q := State.mem_group.mpr ⟨data.xRel,rfl⟩
  have hbQ : b ∈ s.group Q := data.bGroup
  have hSize : 3 ≤ (s.group Q).card := by
    have h := card_le_card (show ({x,b,z} : Finset V) ⊆ s.group Q from
      by simp only [insert_subset_iff,singleton_subset_iff,hxQ,hbQ,hzQ,and_self])
    have hxb : x ≠ b := fun he => (show a.x ≠ a.b by decide) (e.vertices.injective he)
    have hxz : x ≠ z := fun he => (show a.x ≠ i by decide) (e.vertices.injective he)
    have hbz : b ≠ z := fun he => (show a.b ≠ i by decide) (e.vertices.injective he)
    rw [card_insert_of_notMem (by simp [hxb,hxz]),card_pair hbz] at h
    exact h
  have hGeo := (l75_geometry hG hs hJ hJG hS (e.mem a.x) data.x5 (by exact Nat.le_trans (by decide : 2 ≤ 3) hSize)).2.2.2.1
  change (s.group Q).card + 4 ≤ (s.supportClass x).card at hGeo
  by_contra hn
  have hSix : 6 ≤ (s.supportClass x).card := by omega
  obtain ⟨_,h8 | h6⟩ := l75_nonfree_geometry hG hs hFull data.xRel hn hSix
  · have h7 := data.size.2
    change (s.supportClass x).card ≤ 7 at h7
    have h8' : (s.supportClass x).card = 8 := h8.1
    omega
  · have h6' : (s.supportClass x).card = 6 := h6.1
    omega

end OreCase

lemma l76_large_move (direct : BKMovePremises.DirectedPreservation G) (closed : BKNoReturn.ClosureLaw G) (h1 : DensityH1) (hG : Host G)
    {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {root base s : State G} (hAd : I.Admissible H root)
    (hGeom : I.FullSupportGeometry H root base) (hs : I.OptimalState H root base s)
    {S : Finset V} {o : OreCase} (e : o.Copy J S) (hC : o ≠ .complete) (hO : o ≠ .o5)
    (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left) :
    ∃ t x y b, Terminal J S x ∧ s.ExposedLeft x ∧ t.FreeLeft y ∧
      b ∈ S ∧ (nb J S b).card = 5 ∧ J.Adj x b ∧ nb G s.right b = nb G s.right x ∧
      I.DirectedMove H root base s t x y ∧
      s.groupCarrier (nb G s.right x) ∉ I.usableGroups H root base t := by
  have hsF := hs.1.1.1
  have hShare := hGeom.1 s hsF false
  obtain ⟨hF,_,hH,_,_,hFull⟩ := hsF
  have hP := F.primary s hF
  have hInd := e.induced_of_fixed hG hP hShare hJ hJG hS (OreCase.large_fixed_certificate o hC hO)
  let a := OreCase.preferred o
  have hGood : a.Good := OreCase.preferred_good o hC hO
  have data := OreCase.Site.makeData hGood hG hF hFull ha hTips hH hShare e hJ hJG hS hInd
  have moveOfFree (hFree : s.FreeLeft (e.vertices a.x)) := OreCase.Site.move closed hGood h1 hG I ha hTips hAd hGeom hs e
    hJ hJG hS data hFree
  by_cases hSame : o = .doubleSame
  · subst o
    rcases OreCase.shared_free hG hP hFull e hJ hJG hS data with hf | hf
    · exact moveOfFree hf
    · have hr := OreCase.sharedReverse_good
      have dr := OreCase.Site.makeData hr hG hF hFull ha hTips hH hShare e hJ hJG hS hInd
      exact OreCase.Site.move closed hr h1 hG I ha hTips hAd hGeom hs e hJ hJG hS dr hf
  by_cases hTri : o = .triangle
  · subst o
    exact moveOfFree (OreCase.triangle_free hG hP hFull hShare e hJ hJG hS data)
  exact moveOfFree (OreCase.Site.cross_free hGood hG hP hFull e hJG hS data
    (OreCase.cross_good o hC hO hSame hTri))


end BK

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R2.H3 := by
  intro V _ _ G _ _ direct closed catalog J dec density host F M I H ha tips root base s had geom hs S sub shore critical oreGraph notO5
  have hsF := hs.1.1.1
  obtain ⟨o, hC, ⟨e⟩⟩ := BK.l76_ore_forms host (F.primary s hsF.1)
    (geom.1 s hsF false) critical sub shore oreGraph
  have hO : o ≠ BK.OreCase.o5 := by
    intro he
    subst o
    exact notO5 ⟨BK.O5Copy.mk e.vertices e.vertexSet e.adj⟩
  obtain ⟨t, x, y, _, _, _, _, _, _, _, _, move, noReturn⟩ :=
    BK.l76_large_move direct closed density host I ha tips had geom hs e hC hO critical sub shore
  exact ⟨t, x, y, move, noReturn⟩
