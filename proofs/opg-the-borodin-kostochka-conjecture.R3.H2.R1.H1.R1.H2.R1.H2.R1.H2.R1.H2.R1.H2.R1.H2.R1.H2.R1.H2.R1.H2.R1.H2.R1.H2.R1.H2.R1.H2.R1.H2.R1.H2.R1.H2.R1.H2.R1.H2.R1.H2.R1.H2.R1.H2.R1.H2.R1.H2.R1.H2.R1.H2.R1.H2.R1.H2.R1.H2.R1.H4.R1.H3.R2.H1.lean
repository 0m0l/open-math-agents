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



private lemma FirstFamily.active_required (F : FirstFamily G) (hG : Host G)
    {s : State G} (hs : s ∈ F.carrier) {right : Bool} {C : Finset V} (h : F.Active right C) :
    ¬ (if right then s.swap.OptionalLeft C else s.OptionalLeft C) := by
  obtain ⟨t, ht, v, hv, hi, h4⟩ := h
  have hno : ¬ (if right then t.swap.OptionalLeft C else t.OptionalLeft C) := by
    cases right
    · exact fun h => optional_not_incident hG hv h hi
    · exact fun h => optional_not_incident hG (s := t.swap) hv h hi
  exact fun ho => hno ((F.optional t ht s hs right C).mpr ho)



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


private lemma side_disjoint (s : State G) (b : Bool) :
    Disjoint (s.side b) (s.side (!b)) := by
  cases b
  · exact s.sepSides
  · exact s.sepSides.symm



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



end Balance

end

end BK.State

namespace BK

open Finset
open scoped Classical

noncomputable section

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


end Detachable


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



lemma OreComposition.edge_count {M N W : Type} [Fintype M] [Fintype N] [Fintype W]
    [DecidableEq M] [DecidableEq N] [DecidableEq W]
    {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph W}
    [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel K.Adj]
    {x y : M} {z : N} {S : Set N} {e : M ⊕ {n : N // n ≠ z} ≃ W}
    (h : OreComposition A B K x y z S e) :
    K.edgeFinset.card + 1 = A.edgeFinset.card + B.edgeFinset.card := by
  classical
  let F (m : M) := K.degree (e (.inl m))
  let R (n : {n : N // n ≠ z}) := K.degree (e (.inr n))
  let Ls := (B.neighborFinset z).filter (fun n => n ∈ S)
  let Rs := (B.neighborFinset z).filter (fun n => n ∉ S)
  have ⟨hCount,hx,hy⟩ := h.degree_ends
  change Ls.card + Rs.card = B.degree z at hCount
  change F x = A.degree x - 1 + Ls.card at hx
  change F y = A.degree y - 1 + Rs.card at hy
  obtain ⟨hF,hR⟩ := h.other_degrees
  have rest : ∑ m ∈ (univ.erase x).erase y, F m =
      ∑ m ∈ (univ.erase x).erase y, A.degree m := by
    exact sum_congr rfl fun m hm => hF m
      (mem_erase.mp (mem_of_mem_erase hm)).1 (mem_erase.mp hm).1
  have addX (f : M → ℕ) := sum_erase_add univ f (mem_univ x)
  have addY (f : M → ℕ) := sum_erase_add (univ.erase x) f
    (mem_erase.mpr ⟨h.1.ne.symm,mem_univ y⟩)
  have posX : 0 < A.degree x := card_pos.mpr ⟨y,(A.mem_neighborFinset x y).mpr h.1⟩
  have posY : 0 < A.degree y := card_pos.mpr ⟨x,(A.mem_neighborFinset y x).mpr h.1.symm⟩
  have hASum : (∑ m, F m) + 2 = (∑ m, A.degree m) + B.degree z := by
    have h₁ := addX F
    have h₂ := addY F
    have h₃ := addX (fun m => A.degree m)
    have h₄ := addY (fun m => A.degree m)
    omega
  have hBSum : (∑ n, R n) + B.degree z = ∑ n, B.degree n := by
    rw [sum_congr rfl (fun n _ => hR n)]
    have hSub : ((univ : Finset N).subtype fun n => n ≠ z) =
        (univ : Finset {n : N // n ≠ z}) := by ext n; simp [n.property]
    have hErase : ((univ : Finset N).filter fun n => n ≠ z) = univ.erase z := by
      ext n
      simp
    have he := sum_subtype_eq_sum_filter (s := (univ : Finset N)) (p := fun n => n ≠ z)
      (fun n => B.degree n)
    rw [hSub,hErase] at he
    rw [he]
    exact sum_erase_add univ (fun n => B.degree n) (mem_univ z)
  have hKSum := Equiv.sum_comp e (fun w => K.degree w)
  rw [Fintype.sum_sum_type] at hKSum
  change (∑ m, F m) + (∑ n, R n) = ∑ w, K.degree w at hKSum
  have hKA := A.sum_degrees_eq_twice_card_edges
  have hKB := B.sum_degrees_eq_twice_card_edges
  have hKK := K.sum_degrees_eq_twice_card_edges
  omega


lemma FiveOre.degree_density {M : Type} [Fintype M] {A : SimpleGraph M} [DecidableRel A.Adj]
    (h : FiveOre A) : (9 : ℤ) * Fintype.card M - 4 * A.edgeFinset.card = 5 := by
  let P (U : Type) (J : SimpleGraph U) := ∀ [Fintype U] [DecidableRel J.Adj],
    (9 : ℤ) * Fintype.card U - 4 * J.edgeFinset.card = 5
  apply h P
  · intro W J hIso _ _
    obtain ⟨e⟩ := hIso
    have hv := Fintype.card_congr e.toEquiv
    have he := e.card_edgeFinset_eq
    rw [hv,he]
    decide
  · intro M N W A B K x y z S e hA hB hComp _ _
    classical
    let : Fintype M := Fintype.ofInjective (fun m => e (.inl m))
      (fun _ _ h => Sum.inl.inj (e.injective h))
    let : Fintype {n : N // n ≠ z} := Fintype.ofInjective (fun n => e (.inr n))
      (fun _ _ h => Sum.inr.inj (e.injective h))
    let : Fintype N := Fintype.ofEquiv _ (Equiv.optionSubtypeNe z)
    have hM := Fintype.card_congr e
    have hN := Fintype.card_congr (Equiv.optionSubtypeNe z)
    rw [Fintype.card_sum] at hM
    rw [Fintype.card_option] at hN
    have hE := hComp.edge_count
    have h₁ := hA
    have h₂ := hB
    omega

end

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

private lemma tree_erase {Y C : Finset V} {x : V} (hC : TreeComponent G Y C)
    (hx : x ∉ C) : TreeComponent G (Y.erase x) C :=
  ⟨fun _ hv => mem_erase.mpr ⟨fun he => hx (he ▸ hv),hC.1 hv⟩,hC.2.1,
    hC.2.2.mono Subset.rfl (sdiff_subset_sdiff_left _ (erase_subset _ _))⟩

private lemma tree_add {Y C : Finset V} {x : V} (hC : TreeComponent G Y C)
    (hx : nb G C x = ∅) : TreeComponent G (insert x Y) C := by
  refine ⟨hC.1.trans (subset_insert _ _),hC.2.1,?_⟩
  intro u hu v hv huv
  obtain ⟨hv,hvC⟩ := mem_sdiff.mp hv
  rcases mem_insert.mp hv with rfl | hv
  · exact notMem_empty _ (hx ▸ mem_nb.mpr ⟨hu,huv.symm⟩)
  · exact hC.2.2 u hu v (mem_sdiff.mpr ⟨hv,hvC⟩) huv

private lemma tree_ordinary_miss {Y C : Finset V} {v : V} (hC : TreeComponent G Y C)
    (hv : v ∈ ordinary G Y) : v ∉ C := by
  intro hvC
  obtain ⟨P,hP,hcov⟩ := tree_component_red hC
  exact (mem_sdiff.mp hv).2 (covered_mono hP (hcov.symm ▸ hvC))

/-- The tree components left by deletion that have an edge to the deleted vertex. -/
noncomputable def touchingTrees (G : SimpleGraph V) [DecidableRel G.Adj]
    (Y : Finset V) (v : V) : Finset (Finset V) := by
  classical
  exact (treeComponents G (Y.erase v)).filter fun C => (nb G C v).Nonempty

private lemma trees_missed_after_deletion {Y : Finset V} {v : V} (hv : v ∈ Y) :
    (treeComponents G (Y.erase v)).filter (fun C => nb G C v = ∅) =
      (treeComponents G Y).filter (fun C => v ∉ C) := by
  ext C
  rw [mem_filter,mem_filter,mem_treeComponents,mem_treeComponents]
  constructor
  · rintro ⟨hC,hN⟩
    have h := tree_add hC hN
    rw [insert_erase hv] at h
    exact ⟨h,fun he => notMem_erase _ _ (hC.1 he)⟩
  · rintro ⟨hC,hvC⟩
    refine ⟨tree_erase hC hvC,eq_empty_iff_forall_notMem.mpr ?_⟩
    intro u hu
    obtain ⟨huC,hvu⟩ := mem_nb.mp hu
    exact hC.2.2 _ huC _ (mem_sdiff.mpr ⟨hv,hvC⟩) hvu.symm

private lemma tree_count_balance {Y : Finset V} {v : V} (hv : v ∈ Y) :
    treeCount G (Y.erase v) + ((treeComponents G Y).filter (fun C => v ∈ C)).card =
      treeCount G Y + (touchingTrees G Y v).card := by
  classical
  have hold := card_filter_add_card_filter_not (s := treeComponents G Y) (p := fun C => v ∈ C)
  have hnew := card_filter_add_card_filter_not
    (s := treeComponents G (Y.erase v)) (p := fun C => nb G C v = ∅)
  rw [trees_missed_after_deletion hv] at hnew
  change _ + _ = treeCount G Y at hold
  change _ + _ = treeCount G (Y.erase v) at hnew
  have he : (treeComponents G (Y.erase v)).filter (fun C => ¬ nb G C v = ∅) =
      touchingTrees G Y v := by
    unfold touchingTrees
    ext C
    simp [nonempty_iff_ne_empty]
  rw [he] at hnew
  omega

/-- Section 7.1's tree test for a vertex with five contacts on its side. -/
theorem degree_five_tree_test (hG : Host G) {s : State G} (hs : s.Primary) {v : V}
    (hv : v ∈ s.left) (h5 : (nb G s.left v).card = 5) :
    s.ReleasableLeft v ↔ ∀ C, TreeComponent G (s.left.erase v) C → nb G C v = ∅ := by
  classical
  have hA := alpha_eq_edges_add_trees (G := G) s.left
  have hB := alpha_eq_edges_add_trees (G := G) (s.left.erase v)
  have hE := edgeCount_erase (G := G) s.left v hv
  have hT := tree_count_balance (G := G) hv
  have hM := State.side_marginal_le hs hv
  have hnt : (touchingTrees G s.left v).card = 0 ↔
      ∀ C, TreeComponent G (s.left.erase v) C → nb G C v = ∅ := by
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    simp only [touchingTrees,mem_filter,mem_treeComponents]
    exact ⟨fun h C hC => not_nonempty_iff_eq_empty.mp (fun hN => h C ⟨hC,hN⟩),
      fun h C hC => not_nonempty_iff_eq_empty.mpr (h C hC.1) hC.2⟩
  rw [← hnt]
  change marginal G s.left v = 5 ↔ _
  constructor
  · intro hR
    have hvO := (releasable_support hG hs hv hR).1
    have hzero : (treeComponents G s.left).filter (fun C => v ∈ C) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro C hC
      exact tree_ordinary_miss (mem_treeComponents.mp (mem_filter.mp hC).1)
        hvO (mem_filter.mp hC).2
    rw [hzero,card_empty,add_zero] at hT
    unfold marginal at hR
    omega
  · intro hzero
    unfold marginal at hM ⊢
    omega


lemma trial_common_side (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (h : s.DirectReplacement t x y) :
    (t.left.erase w).erase y = (s.left.erase x).erase w := by
  obtain ⟨hL,_,hy,_,_,_⟩ := replacementInfo hG hs h
  have hyOld : y ∉ s.left.erase x := fun he =>
    disjoint_left.mp s.sepSides (mem_of_mem_erase he) hy
  rw [erase_right_comm, hL, erase_insert hyOld]


lemma trial_tree_avoiding_entrant (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (h : s.DirectReplacement t x y) (hwy : w ≠ y)
    {C : Finset V} (hC : TreeComponent G (t.left.erase w) C) (hyC : y ∉ C) :
    TreeComponent G ((s.left.erase x).erase w) C ∧ nb G C y = ∅ := by
  refine ⟨trial_common_side hG hs h ▸ tree_erase hC hyC,?_⟩
  have hyL := (replacementInfo hG hs h).2.2.2.2.2
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hvC,hadj⟩ := mem_nb.mp hv
  exact hC.2.2 v hvC y (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwy.symm,hyL⟩,hyC⟩) hadj.symm


lemma trial_tree_entrant_contacts (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (h : s.DirectReplacement t x y) (hw : w ∈ t.left)
    {C : Finset V} (hC : TreeComponent G (t.left.erase w) C) (hyC : y ∈ C) :
    ∃ P, Packing G C P ∧ unpacked C P = ∅ ∧
      (packingCrossEdges G C P).card + 1 = P.card ∧
      ∃ B ∈ P, y ∈ B ∧ (nb G (C \ B) y).card = if G.Adj y w then 1 else 2 := by
  obtain ⟨_,_,_,ht,hyR,hyL⟩ := replacementInfo hG hs h
  obtain ⟨P,hP,hFull,hCross⟩ := hC.2.1.2
  have hCov := eq_empty_iff_forall_notMem.mp hFull
  have hyP : y ∈ covered P := by
    by_contra hn
    exact hCov y (mem_sdiff.mpr ⟨hyC,hn⟩)
  obtain ⟨B,hB,hyB⟩ := mem_covered.mp hyP
  refine ⟨P,hP,hFull,hCross,B,hB,hyB,?_⟩
  have hy5 := (releasable_support hG ht hyL hyR).2.2.1
  have hBC := hP.inside _ hB
  have hI := nb_split (G := G) B C hBC y
  rw [nb_clq_card (hP.blocks B hB).1 hyB,(hP.blocks B hB).2] at hI
  have hN : nb G (t.left.erase w) y = nb G C y := by
    ext a
    simp only [mem_nb]
    refine ⟨fun ⟨ha,hadj⟩ => ⟨?_,hadj⟩,fun ⟨ha,hadj⟩ => ⟨hC.1 ha,hadj⟩⟩
    by_contra hn
    exact hC.2.2 y hyC a (mem_sdiff.mpr ⟨ha,hn⟩) hadj
  have hEr := nb_split (G := G) (t.left.erase w) t.left (erase_subset _ _) y
  have hDiff : t.left \ t.left.erase w = {w} := by
    ext a
    simp only [mem_sdiff,mem_erase,mem_singleton,not_and,not_not]
    have h : a = w → a ∈ t.left := fun e => e.symm ▸ hw
    tauto
  rw [hN,hDiff,hy5] at hEr
  by_cases hyw : G.Adj y w
  · have he : nb G {w} y = {w} := by ext a; by_cases he : a = w <;> simp [he,hyw]
    rw [he,card_singleton] at hEr
    simp only [if_pos hyw]
    omega
  · have he : nb G {w} y = ∅ := by ext a; by_cases he : a = w <;> simp [he,hyw]
    rw [he,card_empty] at hEr
    simp only [if_neg hyw]
    omega


section TreeCuts

variable {J : SimpleGraph V} [DecidableRel J.Adj]

private lemma contact_edges_card_no_return {A B : Finset V} (hd : Disjoint A B) :
    (cutEdges G (A ∪ B) A).card = contacts G A B := by
  let E (a : V) := (nb G B a).image (Sym2.mk a)
  have hE : cutEdges G (A ∪ B) A = A.biUnion E := by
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

private lemma contactsCut {S A : Finset V} (hA : A ⊆ S) :
    (cutEdges J S A).card = contacts J A (S \ A) := by
  have he : A ∪ (S \ A) = S := union_sdiff_of_subset hA
  rw [← contact_edges_card_no_return (G := J) (disjoint_sdiff : Disjoint A (S \ A)),he]

private lemma sumCutCard {S : Finset V} {P : Finset (Finset V)}
    {E : Finset (Sym2 V)} (hE : ∀ A ∈ P, cutEdges J S A ⊆ E) :
    ∑ A ∈ P, (cutEdges J S A).card =
      ∑ e ∈ E, (P.filter fun A => e ∈ cutEdges J S A).card := by
  calc
    _ = ∑ A ∈ P, ∑ e ∈ E, if e ∈ cutEdges J S A then 1 else 0 := by
      apply sum_congr rfl
      intro A ha
      rw [← sum_filter,sum_const_nat (fun _ _ => rfl),Nat.mul_one,
        filter_mem_eq_inter,inter_eq_right.mpr (hE A ha)]
    _ = ∑ e ∈ E, ∑ A ∈ P, if e ∈ cutEdges J S A then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro e _
      rw [← sum_filter,sum_const_nat (fun _ _ => rfl),Nat.mul_one]

private lemma cutCountUpper {S : Finset V} {P : Finset (Finset V)}
    (hP : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) (e : Sym2 V) :
    (P.filter fun A => e ∈ cutEdges J S A).card ≤ 2 := by
  induction e using Sym2.inductionOn with
  | _ u v =>
    have one (w : V) : (P.filter fun B => w ∈ B).card ≤ 1 := by
      apply card_le_one.mpr
      intro A ha B hb
      obtain ⟨ha,hwA⟩ := mem_filter.mp ha
      obtain ⟨hb,hwB⟩ := mem_filter.mp hb
      by_contra hne
      exact disjoint_left.mp (hP A ha B hb hne) hwA hwB
    have hsub : (P.filter fun A => s(u,v) ∈ cutEdges J S A) ⊆
        (P.filter fun A => u ∈ A) ∪ (P.filter fun A => v ∈ A) := by
      intro B hb
      obtain ⟨hb,he⟩ := mem_filter.mp hb
      rcases (mem_cutEdges.mp he).2.2 with he | he
      · exact mem_union_left _ (mem_filter.mpr ⟨hb,he.1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hb,he.1⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have hu := one u
    have hv := one v
    omega

private lemma cutStarCount {S : Finset V} {P : Finset (Finset V)}
    (hP : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    {x b : V} (hx : x ∉ covered P) :
    (P.filter fun A => s(x,b) ∈ cutEdges J S A).card ≤ 1 := by
  apply card_le_one.mpr
  intro A ha B hb
  obtain ⟨ha,hea⟩ := mem_filter.mp ha
  obtain ⟨hb,heb⟩ := mem_filter.mp hb
  have hbA := ((mem_cutEdges.mp hea).2.2.resolve_left
    (fun he => hx (mem_covered.mpr ⟨A,ha,he.1⟩))).1
  have hbB := ((mem_cutEdges.mp heb).2.2.resolve_left
    (fun he => hx (mem_covered.mpr ⟨B,hb,he.1⟩))).1
  by_contra hn
  exact disjoint_left.mp (hP A ha B hb hn) hbA hbB


private lemma part_cut_highs {S A : Finset V} (hJ : Critical4 J S)
    (hA : A ⊆ S) (hNe : A.Nonempty) (h4 : A.card ≤ 4) :
    4 + (A.filter fun v => (nb J S v).card = 5).card ≤ (cutEdges J S A).card := by
  have hPos := card_pos.mpr hNe
  have hlb : 4 ≤ A.card * (5 - A.card) := by
    interval_cases h : A.card <;> decide
  apply (Nat.add_le_add_right hlb _).trans
  rw [contactsCut hA,contacts]
  have hsum := sum_le_sum (s := A) (fun v hv => show
      (5 - A.card) + (if (nb J S v).card = 5 then 1 else 0) ≤ (nb J (S \ A) v).card from by
    have hd := hJ.min_degree (hA hv)
    have hs := nb_split (G := J) A S hA v
    have he : nb J A v ⊆ A.erase v := fun _ h =>
      mem_erase.mpr ⟨(mem_nb.mp h).2.ne.symm,(mem_nb.mp h).1⟩
    have hc := card_le_card he
    rw [card_erase_of_mem hv] at hc
    split <;> omega)
  rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),← sum_filter,
    sum_const_nat (fun _ _ => rfl),Nat.mul_one] at hsum
  exact hsum


theorem l71_cut_bound {S T C : Finset V} {P : Finset (Finset V)}
    (hJ : Critical4 J S) (hJG : J ≤ G) (hT : T ⊆ S) (hTC : T ⊆ C) (hTne : T.Nonempty)
    (hConn : ConnectedOn G C) (hP : Packing G C P) (hFull : unpacked C P = ∅)
    (hCross : (packingCrossEdges G C P).card + 1 = P.card) :
    let Q := P.filter fun B => (T ∩ B).Nonempty
    2 * Q.card + 2 + (T.filter fun v => (nb J S v).card = 5).card ≤
      (cutEdges J S T).card := by
  classical
  let Q := P.filter fun B => (T ∩ B).Nonempty
  let A := Q.image (fun B => T ∩ B)
  let E := packingCrossEdges G C P ∩ inducedEdges G (covered Q)
  let F := cutEdges J S T
  let High := fun v => (nb J S v).card = 5
  change 2 * Q.card + 2 + (T.filter High).card ≤ F.card
  have hQP : Q ⊆ P := filter_subset _ _
  have hCQ : T ⊆ covered Q := by
    intro v hv
    have hh : v ∈ covered P := by
      by_contra hn
      exact eq_empty_iff_forall_notMem.mp hFull v (mem_sdiff.mpr ⟨hTC hv,hn⟩)
    obtain ⟨B,hB,hvB⟩ := mem_covered.mp hh
    exact mem_covered.mpr ⟨B,mem_filter.mpr ⟨hB,⟨v,mem_inter.mpr ⟨hv,hvB⟩⟩⟩,hvB⟩
  have hQne : Q.Nonempty := by
    obtain ⟨v,hv⟩ := hTne
    obtain ⟨B,hB,_⟩ := mem_covered.mp (hCQ hv)
    exact ⟨B,hB⟩
  have hE := crossEdges_subtree_bound hConn hP hFull hCross hQP hQne
  change E.card + 1 ≤ Q.card at hE
  have hAcard : A.card = Q.card := by
    apply card_image_of_injOn
    intro X hx Y hy he
    by_contra hn
    obtain ⟨v,hv⟩ := (mem_filter.mp hx).2
    change T ∩ X = T ∩ Y at he
    exact disjoint_left.mp (hP.disjoint _ (hQP hx) _ (hQP hy) hn)
      (mem_inter.mp hv).2 (mem_inter.mp (he ▸ hv)).2
  have hAT {B : Finset V} (hB : B ∈ A) : B ⊆ T := by
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hB
    exact inter_subset_left
  have hAd : ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → Disjoint X Y := by
    intro X hx Y hy hn
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hx
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hy
    exact (hP.disjoint _ (hQP hX) _ (hQP hY)
      (fun he => hn (congrArg (T ∩ ·) he))).mono inter_subset_right inter_subset_right
  have hAH : A.biUnion (fun B => B.filter High) = T.filter High := by
    ext v
    simp only [mem_biUnion,mem_filter]
    constructor
    · rintro ⟨B,hB,hv,hHigh⟩
      exact ⟨hAT hB hv,hHigh⟩
    · rintro ⟨hv,hHigh⟩
      obtain ⟨B,hB,hvB⟩ := mem_covered.mp (hCQ hv)
      exact ⟨T ∩ B,mem_image.mpr ⟨B,hB,rfl⟩,mem_inter.mpr ⟨hv,hvB⟩,hHigh⟩
  have hHighSum : ∑ B ∈ A, (B.filter High).card = (T.filter High).card := by
    rw [← hAH,card_biUnion]
    intro X hx Y hy hn
    exact (hAd X hx Y hy hn).mono (filter_subset _ _) (filter_subset _ _)
  have hLower : 4 * Q.card + (T.filter High).card ≤ ∑ B ∈ A, (cutEdges J S B).card := by
    have hh : (∑ B ∈ A, (4 + (B.filter High).card)) ≤
        ∑ B ∈ A, (cutEdges J S B).card := sum_le_sum (fun B hB => by
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hB
      have hs : (T ∩ X) ⊆ S := inter_subset_left.trans hT
      have hle : (T ∩ X).card ≤ 4 := (card_le_card inter_subset_right).trans
        ((hP.blocks _ (hQP hX)).2.le)
      exact part_cut_highs hJ hs (mem_filter.mp hX).2 hle)
    rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),Nat.mul_comm A.card,
      hAcard] at hh
    change 4 * Q.card + (∑ B ∈ A, (B.filter High).card) ≤ _ at hh
    rwa [hHighSum] at hh
  have hUpper : ∑ B ∈ A, (cutEdges J S B).card ≤ 2 * E.card + F.card := by
    have hCuts : ∀ B ∈ A, cutEdges J S B ⊆ E ∪ F := by
      intro B hB e he
      obtain ⟨X,hX,rfl⟩ := mem_image.mp hB
      induction e using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨hAdj,⟨hu,hv⟩,hSep⟩ := mem_cutEdges.mp he
        by_cases huT : u ∈ T
        · by_cases hvT : v ∈ T
          · have hL : s(u,v) ∈ packingCrossEdges G C P := by
              rcases hSep with ⟨huA,hvA⟩ | ⟨hvA,huA⟩
              · exact crossMem hP (hQP hX) (mem_inter.mp huA).2 (hTC hvT)
                  (fun he => hvA (mem_inter.mpr ⟨hvT,he⟩)) (hJG hAdj)
              · rw [Sym2.eq_swap]
                exact crossMem hP (hQP hX) (mem_inter.mp hvA).2 (hTC huT)
                  (fun he => huA (mem_inter.mpr ⟨huT,he⟩)) (hJG hAdj.symm)
            exact mem_union_left _ (mem_inter.mpr
              ⟨hL,mem_inducedEdges.mpr ⟨hJG hAdj,hCQ huT,hCQ hvT⟩⟩)
          · exact mem_union_right _ (mem_cutEdges.mpr ⟨hAdj,⟨hu,hv⟩,Or.inl ⟨huT,hvT⟩⟩)
        · have hvT : v ∈ T :=
            (mem_inter.mp (hSep.resolve_left (fun h => huT (mem_inter.mp h.1).1)).1).1
          exact mem_union_right _ (mem_cutEdges.mpr ⟨hAdj,⟨hu,hv⟩,Or.inr ⟨hvT,huT⟩⟩)
    rw [sumCutCard hCuts, ← sdiff_union_self_eq_union, sum_union disjoint_sdiff.symm]
    have hb1 := sum_le_sum (s := E \ F) (fun e _ => cutCountUpper (J := J) (S := S) hAd e)
    have hEF := card_le_card (sdiff_subset : E \ F ⊆ E)
    have hb2 : (∑ e ∈ F, (A.filter fun B => e ∈ cutEdges J S B).card) ≤ ∑ _e ∈ F, (1 : ℕ) := by
      apply sum_le_sum
      intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        rcases (mem_cutEdges.mp he).2.2 with ⟨hu,hv⟩ | ⟨hv,hu⟩
        · have hn : v ∉ covered A := fun hc => by
            obtain ⟨B,hB,hvB⟩ := mem_covered.mp hc
            exact hv (hAT hB hvB)
          simp only [Sym2.eq_swap (a := u) (b := v)]
          exact cutStarCount (J := J) (S := S) hAd hn
        · have hn : u ∉ covered A := fun hc => by
            obtain ⟨B,hB,huB⟩ := mem_covered.mp hc
            exact hu (hAT hB huB)
          exact cutStarCount (J := J) (S := S) hAd hn
    simp only [sum_const_nat (fun _ _ => rfl),Nat.mul_one] at hb1 hb2
    omega
  omega

end TreeCuts

section TrialContacts

variable {J : SimpleGraph V} [DecidableRel J.Adj]

lemma l72_new_contact_low (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hw : w ∈ S) (hwx : w ≠ x) (hwy : G.Adj y w) (hn : ¬ G.Adj x w) :
    ¬ s.ReleasableLeft w ∧ (nb J S w).card = 4 ∧
      nb J S w = nb G (ordinary G s.left) w := by
  have hNot : ¬ s.ReleasableLeft w := by
    intro hwR
    have hyW : y ∈ nb G s.right w := mem_nb.mpr ⟨(mem_nb.mp hyQ).1,hwy.symm⟩
    have hp := releasable_support_disjoint hG hs (hS hw) hd.occupied hwR hd.releasable
    have he := hp.resolve_right (fun h => disjoint_left.mp h hyW hyQ)
    exact hn (l311_adj_of_shared hG hs hJ hJG hS hw hd.occupied hwx hwR hd.releasable he).symm
  have hProps := s.critical_degrees hG hs hJ hJG hS hw
  have hOrd := hProps.2.2.2.2.2 hNot
  have hLo := hJ.min_degree hw
  have hLe := hProps.2.2.2.1
  have hNe : (nb J S w).card ≠ 5 := fun he => hNot (hProps.2.2.2.2.1 he).1
  exact ⟨hNot,by omega,hOrd⟩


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

private lemma connected_grow {A : Finset V} (hA : ConnectedOn G A)
    {v u : V} (hv : v ∉ A) (hu : u ∈ A) (hadj : G.Adj u v) :
    ConnectedOn G (insert v A) := by
  refine ⟨⟨v,mem_insert_self _ _⟩,?_⟩
  intro B hB hne hproper hAnti
  let D := B ∩ A
  have hDA : D ⊆ A := inter_subset_right
  have hcut : Anticomplete G D (A \ D) := fun a ha b hb hab =>
    hAnti a (mem_inter.mp ha).1 b
      (mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hb).1,
        fun hb' => (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨hb',(mem_sdiff.mp hb).1⟩)⟩) hab
  by_cases hd : D.Nonempty
  · have hEq : D = A := by by_contra hn; exact hA.2 D hDA hd hn hcut
    have haB : A ⊆ B := hEq ▸ inter_subset_left
    have hvB : v ∈ B := by
      by_contra hn
      exact hAnti _ (haB hu) _ (mem_sdiff.mpr ⟨mem_insert_self _ _,hn⟩) hadj
    exact hproper (Subset.antisymm hB (insert_subset hvB haB))
  · obtain ⟨b,hb⟩ := hne
    have hbv : b = v := (mem_insert.mp (hB hb)).resolve_right
      (fun he => hd ⟨b,mem_inter.mpr ⟨hb,he⟩⟩)
    have huB : u ∉ B := fun he => hd ⟨u,mem_inter.mpr ⟨he,hu⟩⟩
    exact hAnti v (hbv ▸ hb) u (mem_sdiff.mpr ⟨mem_insert_of_mem hu,huB⟩) hadj.symm

private lemma component_at (Y : Finset V) {v : V} (hv : v ∈ Y) :
    ∃ A ⊆ Y, v ∈ A ∧ ConnectedOn G A ∧ Anticomplete G A (Y \ A) := by
  classical
  let P : Finset (Finset V) := univ.filter (fun A => A ⊆ Y ∧ v ∈ A ∧ ConnectedOn G A)
  have hSingle : ConnectedOn G ({v} : Finset V) := by
    refine ⟨⟨v,mem_singleton_self _⟩,?_⟩
    intro B hB hne hn _
    obtain ⟨b,hb⟩ := hne
    have he : b = v := mem_singleton.mp (hB hb)
    exact hn (Subset.antisymm hB (singleton_subset_iff.mpr (he ▸ hb)))
  obtain ⟨A,hA,hMax⟩ := exists_max_image P card
    ⟨{v},mem_filter.mpr ⟨mem_univ _,singleton_subset_iff.mpr hv,mem_singleton_self _,hSingle⟩⟩
  obtain ⟨hAY,hvA,hConn⟩ := (mem_filter.mp hA).2
  refine ⟨A,hAY,hvA,hConn,?_⟩
  intro a ha b hb hab
  have hh := hMax (insert b A) (mem_filter.mpr ⟨mem_univ _,
    insert_subset (mem_sdiff.mp hb).1 hAY,mem_insert_of_mem hvA,
    connected_grow hConn (mem_sdiff.mp hb).2 ha hab⟩)
  rw [card_insert_of_notMem (mem_sdiff.mp hb).2] at hh
  omega

private lemma packed_connected_cross_lower {C : Finset V} {P : Finset (Finset V)}
    (hC : ConnectedOn G C) (hP : Packing G C P) (hFull : unpacked C P = ∅) :
    P.card ≤ (packingCrossEdges G C P).card + 1 := by
  have ht : (treeComponents G C).card ≤ 1 := by
    apply card_le_one.mpr
    have eq (A : Finset V) (ha : A ∈ treeComponents G C) : A = C := by
      have hh := mem_treeComponents.mp ha
      by_contra hn
      exact hC.2 A hh.1 hh.2.1.1.1 hn hh.2.2
    exact fun a ha b hb => (eq a ha).trans (eq b hb).symm
  have hB := packing_value_balance hP
  have hLe := packValue_le_alpha hP
  have hAlpha := alpha_eq_edges_add_trees (G := G) C
  change _ = edgeCount G C + (treeComponents G C).card at hAlpha
  unfold packValue at hB hLe
  rw [hFull] at hB hLe
  omega


lemma tree_branch_at {C B : Finset V} {P : Finset (Finset V)}
    (hConn : ConnectedOn G C) (hP : Packing G C P) (hFull : unpacked C P = ∅)
    (hCross : (packingCrossEdges G C P).card + 1 = P.card)
    (hB : B ∈ P) {u v : V} (hu : u ∈ B) (hv : v ∈ C \ B) (huv : G.Adj u v) :
    ∃ A, TreeComponent G (C \ B) A ∧ v ∈ A ∧
      (∀ a ∈ A, ∀ b ∈ B, G.Adj b a → a = v ∧ b = u) := by
  obtain ⟨A,hA,hvA,hAc,hAnti⟩ := component_at (G := G) (C \ B) hv
  let Q := P.filter fun D => (A ∩ D).Nonempty
  have hQP : Q ⊆ P := filter_subset _ _
  have hBQ : B ∉ Q := fun he => by
    obtain ⟨a,ha⟩ := (mem_filter.mp he).2
    exact (mem_sdiff.mp (hA (mem_inter.mp ha).1)).2 (mem_inter.mp ha).2
  have inside (D : Finset V) (hD : D ∈ Q) : D ⊆ A := by
    obtain ⟨a,ha⟩ := (mem_filter.mp hD).2
    obtain ⟨haA,haD⟩ := mem_inter.mp ha
    have hDX := hP.inside _ (hQP hD)
    have hDB := hP.disjoint _ (hQP hD) _ hB (fun he => hBQ (he ▸ hD))
    intro b hb
    by_contra hn
    exact hAnti a haA b (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hDX hb,
      fun he => disjoint_left.mp hDB hb he⟩,hn⟩)
      ((hP.blocks _ (hQP hD)).1 a haD b hb (fun he => hn (he ▸ haA)))
  have hPacking : Packing G A Q := (BK.Packing.mk ((hP.sub hQP).blocks) (inside) ((hP.sub hQP).disjoint))
  have hCov : A = covered Q := by
    refine Subset.antisymm ?_ hPacking.covered_subset
    intro a ha
    have ah : a ∈ covered P := by
      by_contra hn
      exact eq_empty_iff_forall_notMem.mp hFull a (mem_sdiff.mpr ⟨(mem_sdiff.mp (hA ha)).1,hn⟩)
    obtain ⟨D,hD,haD⟩ := mem_covered.mp ah
    exact mem_covered.mpr ⟨D,mem_filter.mpr ⟨hD,⟨a,mem_inter.mpr ⟨ha,haD⟩⟩⟩,haD⟩
  have hFullA : unpacked A Q = ∅ := by unfold unpacked; simp [← hCov]
  let E := packingCrossEdges G A Q
  let S := insert B Q
  let F := packingCrossEdges G C P ∩ inducedEdges G (covered S)
  have hS : S ⊆ P := insert_subset hB hQP
  have hCard := crossEdges_subtree_bound hConn hP hFull hCross hS ⟨B,mem_insert_self _ _⟩
  change F.card + 1 ≤ S.card at hCard
  change _ ≤ (insert B Q).card at hCard
  rw [card_insert_of_notMem hBQ] at hCard
  have hE : E ⊆ F := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨he',hno⟩ := mem_sdiff.mp he
      obtain ⟨hab,ha,hb⟩ := mem_inducedEdges.mp he'
      have hcrossP : s(a,b) ∈ packingCrossEdges G C P := by
        obtain ⟨D,hD,haD⟩ := mem_covered.mp (hCov ▸ ha)
        exact crossMem hP (hQP hD) haD (mem_sdiff.mp (hA hb)).1
          (fun hbD => hno (mem_union_right _ (mem_biUnion.mpr
            ⟨D,hD,mem_inducedEdges.mpr ⟨hab,haD,hbD⟩⟩))) hab
      have hh : A ⊆ covered S := hCov ▸ covered_mono (subset_insert _ _)
      exact mem_inter.mpr ⟨hcrossP,mem_inducedEdges.mpr ⟨hab,hh ha,hh hb⟩⟩
  have outsideEdge {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hab : G.Adj b a) :
      s(b,a) ∈ F ∧ s(b,a) ∉ E := by
    have haB := (mem_sdiff.mp (hA ha)).2
    have hbA : b ∉ A := fun he => (mem_sdiff.mp (hA he)).2 hb
    have hh : A ⊆ covered S := hCov ▸ covered_mono (subset_insert _ _)
    refine ⟨mem_inter.mpr ⟨crossMem hP hB hb (mem_sdiff.mp (hA ha)).1 haB hab,
      mem_inducedEdges.mpr ⟨hab,mem_covered.mpr ⟨B,mem_insert_self _ _,hb⟩,hh ha⟩⟩,?_⟩
    exact fun he => hbA (mem_inducedEdges.mp (mem_sdiff.mp he).1).2.1
  have huv' := outsideEdge hvA hu huv
  have hInc := card_le_card (insert_subset huv'.1 hE)
  rw [card_insert_of_notMem huv'.2] at hInc
  have hLo := packed_connected_cross_lower hAc hPacking hFullA
  change Q.card ≤ E.card + 1 at hLo
  have hExact : E.card + 1 = Q.card := by omega
  have hEqF : insert s(u,v) E = F := eq_of_subset_of_card_le (insert_subset huv'.1 hE)
    (by rw [card_insert_of_notMem huv'.2]; omega)
  refine ⟨A,⟨hA,⟨hAc,Q,hPacking,hFullA,hExact⟩,hAnti⟩,hvA,?_⟩
  intro a ha b hb hab
  have hh := outsideEdge ha hb hab
  have he := (mem_insert.mp (hEqF.symm ▸ hh.1)).resolve_right hh.2
  rcases Sym2.eq_iff.mp he with ⟨e1,e2⟩ | ⟨e1,_⟩
  · exact ⟨e2,e1⟩
  · exact ((mem_sdiff.mp hv).2 (e1 ▸ hb)).elim



theorem trial_tree_branches (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (h : s.DirectReplacement t x y) (hw : w ∈ t.left)
    {C : Finset V} (hC : TreeComponent G (t.left.erase w) C) (hyC : y ∈ C) :
    ∃ B ⊆ C, y ∈ B ∧ (nb G (C \ B) y).card = (if G.Adj y w then 1 else 2) ∧
      ∀ v ∈ nb G (C \ B) y, ∃ A ⊆ C,
        TreeComponent G ((s.left.erase x).erase w) A ∧
        v ∈ A ∧ nb G A y = {v} ∧ (nb G A w).Nonempty := by
  have hyw : y ≠ w := (mem_erase.mp (hC.1 hyC)).1
  obtain ⟨P,hP,hFull,hCross,B,hB,hyB,hCount⟩ :=
    trial_tree_entrant_contacts hG hs h hw hC hyC
  refine ⟨B,hP.inside _ hB,hyB,hCount,?_⟩
  intro v hv
  obtain ⟨hvMem,hyv⟩ := mem_nb.mp hv
  obtain ⟨A,hA,hvA,hUnique⟩ := tree_branch_at hC.2.1.1 hP hFull hCross hB hyB hvMem hyv
  have hAC : A ⊆ C := hA.1.trans sdiff_subset
  have hN : nb G A y = {v} := by
    ext a
    simp only [mem_nb,mem_singleton]
    exact ⟨fun h => (hUnique a h.1 y hyB h.2).1,fun he => ⟨he.symm ▸ hvA,he.symm ▸ hyv⟩⟩
  let H := (t.left.erase w).erase y
  have hTree : TreeComponent G H A := by
    refine ⟨?_,hA.2.1,?_⟩
    · intro a ha
      exact mem_erase.mpr ⟨fun he => (mem_sdiff.mp (hA.1 ha)).2 (he.symm ▸ hyB),
        hC.1 (hAC ha)⟩
    · intro a ha b hb hab
      obtain ⟨hb,hbA⟩ := mem_sdiff.mp hb
      obtain ⟨hby,hbW⟩ := mem_erase.mp hb
      by_cases hbC : b ∈ C
      · by_cases hbB : b ∈ B
        · exact hby (hUnique _ ha _ hbB hab.symm).2
        · exact hA.2.2 a ha b
            (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hbC,hbB⟩,hbA⟩) hab
      · exact hC.2.2 a (hAC ha) b (mem_sdiff.mpr ⟨hbW,hbC⟩) hab
  have hTouch : (nb G A w).Nonempty := by
    by_contra hn
    have hY : insert w H = t.left.erase y := by
      change insert w ((t.left.erase w).erase y) = _
      rw [erase_right_comm,insert_erase (mem_erase.mpr ⟨hyw.symm,hw⟩)]
    have hTree' := tree_add hTree (not_nonempty_iff_eq_empty.mp hn)
    rw [hY] at hTree'
    obtain ⟨_,_,_,ht,hyRel,hyL⟩ := replacementInfo hG hs h
    have hy5 := (releasable_support hG ht hyL hyRel).2.2.1
    have he := (degree_five_tree_test hG ht hyL hy5).mp hyRel A hTree'
    rw [hN] at he
    exact notMem_empty _ (he ▸ mem_singleton_self v)
  exact ⟨A,hAC,trial_common_side hG hs h ▸ hTree,hvA,hN,hTouch⟩


lemma trial_tree_test (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (h : s.DirectReplacement t x y) (hw : w ∈ t.left) (hwy : w ≠ y)
    {C : Finset V} (hC : TreeComponent G (t.left.erase w) C) (hTouch : (nb G C w).Nonempty) :
    ∃ A ⊆ C, TreeComponent G ((s.left.erase x).erase w) A ∧
      (nb G A w).Nonempty ∧ (nb G A y).card ≤ 1 := by
  by_cases hy : y ∈ C
  · obtain ⟨B,_,_,hCard,hBranch⟩ := trial_tree_branches hG hs h hw hC hy
    have hp : 0 < (nb G (C \ B) y).card := by
      rw [hCard]
      split <;> decide
    obtain ⟨v,hv⟩ := card_pos.mp hp
    obtain ⟨A,hAC,hA,_,hN,hTouchA⟩ := hBranch v hv
    exact ⟨A,hAC,hA,hTouchA,by rw [hN,card_singleton]⟩
  · obtain ⟨hA,hN⟩ := trial_tree_avoiding_entrant hG hs h hwy hC hy
    exact ⟨C,Subset.rfl,hA,hTouch,by simp [hN]⟩

end Branches

section CriticalIntersection

variable {J : SimpleGraph V} [DecidableRel J.Adj]

private lemma critical_connected {S : Finset V} (hJ : Critical4 J S) : ConnectedOn J S := by
  refine ⟨hJ.nonempty,?_⟩
  intro A hA hNe hProper hAnti
  have h4 := hJ.cut_ge_four hA hNe hProper
  have he : cutEdges J S A = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hadj,⟨ha,hb⟩,hs⟩ := mem_cutEdges.mp he
      exact hs.elim
        (fun h => hAnti _ h.1 _ (mem_sdiff.mpr ⟨hb,h.2⟩) hadj)
        (fun h => hAnti _ h.1 _ (mem_sdiff.mpr ⟨ha,h.2⟩) hadj.symm)
  rw [he,card_empty] at h4
  omega

private lemma connected_inside_component {T Y C : Finset V} (hJG : J ≤ G)
    (hC : TreeComponent G Y C) (hT : ConnectedOn J T) (hY : T ⊆ Y)
    (hNe : (T ∩ C).Nonempty) : T ⊆ C := by
  by_contra hn
  let A := T ∩ C
  have hProper : A ≠ T := fun he => hn (he ▸ inter_subset_right)
  apply hT.2 A inter_subset_left hNe hProper
  intro a ha b hb hab
  exact hC.2.2 a (mem_inter.mp ha).2 b
    (mem_sdiff.mpr ⟨hY (mem_sdiff.mp hb).1,fun he =>
      (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨(mem_sdiff.mp hb).1,he⟩)⟩) (hJG hab)

private lemma single_vertex_cut_le {S : Finset V} (v : V) :
    (cutEdges J S (S.erase v)).card ≤ (nb J S v).card := by
  have he : cutEdges J S (S.erase v) ⊆ (nb J S v).image (Sym2.mk v) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hadj,⟨ha,hb⟩,hs⟩ := mem_cutEdges.mp he
      rcases hs with hs | hs
      · have h : b = v := by
          by_contra hn
          exact hs.2 (mem_erase.mpr ⟨hn,hb⟩)
        subst b
        exact mem_image.mpr ⟨a,mem_nb.mpr ⟨ha,hadj.symm⟩,Sym2.eq_swap⟩
      · have h : a = v := by
          by_contra hn
          exact hs.2 (mem_erase.mpr ⟨hn,ha⟩)
        subst a
        exact mem_image.mpr ⟨b,mem_nb.mpr ⟨hb,hadj⟩,rfl⟩
  exact (card_le_card he).trans card_image_le


lemma l71_endpoints_mem (hG : Host G) {s : State G} (hs : s.Primary)
    {S C : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x w : V} (hC : TreeComponent G ((s.left.erase x).erase w) C)
    (hMeet : (S ∩ C).Nonempty) : x ∈ S ∧ w ∈ S := by
  have hS6 : 6 ≤ S.card := by
    have h5 := hJ.card_ge_five
    by_contra hn
    have hEq : S.card = 5 := by omega
    exact s.freeLeft S hS ⟨fun a ha b hb hne => hJG ((hJ.clique_of_card_five hEq) a ha b hb hne),hEq⟩
  have main {a b : V} (ha : a ∉ S)
      (hC : TreeComponent G ((s.left.erase a).erase b) C) : False := by
    let T := S.erase b
    have hTY : T ⊆ (s.left.erase a).erase b := by
      intro v hv
      obtain ⟨hne,hv⟩ := mem_erase.mp hv
      exact mem_erase.mpr ⟨hne,mem_erase.mpr ⟨fun he => ha (he ▸ hv),hS hv⟩⟩
    have hTCon : ConnectedOn J T := by
      by_cases hb : b ∈ S
      · exact hJ.connected_erase hb
      · change ConnectedOn J (S.erase b)
        rw [erase_eq_of_notMem hb]
        exact critical_connected hJ
    have hTC : T ⊆ C := connected_inside_component hJG hC hTCon hTY (by
      obtain ⟨v,hv⟩ := hMeet
      exact ⟨v,mem_inter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (hC.1 (mem_inter.mp hv).2)).1,
        (mem_inter.mp hv).1⟩,(mem_inter.mp hv).2⟩⟩)
    obtain ⟨hConn,P,hP,hFull,hCross⟩ := hC.2.1
    let Q := P.filter (fun B => (T ∩ B).Nonempty)
    have hsize : 5 ≤ T.card := by
      have he := pred_card_le_card_erase (s := S) (a := b)
      change 5 ≤ (S.erase b).card
      omega
    have hQ : 2 ≤ Q.card := by
      have hCover : T ⊆ covered Q := by
        intro v hv
        have h := eq_empty_iff_forall_notMem.mp hFull
        have hvP : v ∈ covered P := by
          by_contra hn
          exact h v (mem_sdiff.mpr ⟨hTC hv,hn⟩)
        obtain ⟨B,hB,hvB⟩ := mem_covered.mp hvP
        exact mem_covered.mpr ⟨B,mem_filter.mpr ⟨hB,⟨v,mem_inter.mpr ⟨hv,hvB⟩⟩⟩,hvB⟩
      by_contra hn
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < T.card by omega)
      obtain ⟨B,hB,_⟩ := mem_covered.mp (hCover hv)
      have hTB : T ⊆ B := by
        intro u hu
        obtain ⟨D,hD,huD⟩ := mem_covered.mp (hCover hu)
        exact card_le_one.mp (show Q.card ≤ 1 by omega) D hD B hB ▸ huD
      have hh := card_le_card hTB
      rw [(hP.blocks B (mem_filter.mp hB).1).2] at hh
      omega
    have hcut : (cutEdges J S T).card ≤ 5 := by
      by_cases hb : b ∈ S
      · exact (single_vertex_cut_le b).trans (s.critical_degrees hG hs hJ hJG hS hb).2.2.2.1
      · have hE : cutEdges J S T = ∅ := by
          change cutEdges J S (S.erase b) = _
          rw [erase_eq_of_notMem hb]
          simp [cutEdges]
        simp [hE]
    have hB := l71_cut_bound (T := T) hJ hJG (erase_subset _ _) hTC hTCon.1 hConn hP hFull hCross
    change 2 * Q.card + 2 + _ ≤ (cutEdges J S T).card at hB
    omega
  exact ⟨by by_contra h; exact main h hC,by by_contra h; exact main (b := x) h (by rwa [erase_right_comm])⟩

end CriticalIntersection

section Exclusion

variable {J : SimpleGraph V} [DecidableRel J.Adj]

theorem l72_of_tree_exclusion (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hw : w ∈ S.erase x) (hShare : t.SharesSupport)
    (hLocal : ∀ A, TreeComponent G ((s.left.erase x).erase w) A →
      (nb G A y).card ≤ 1 → (A ∩ S).Nonempty → (nb J S w).card = 5)
    (hyw : G.Adj y w) : G.Adj x w := by
  classical
  by_contra hn
  have hwS := mem_of_mem_erase hw
  have hwx := (mem_erase.mp hw).1
  obtain ⟨_,h4,_⟩ := l72_new_contact_low hG hs hd hyQ hJ hJG hS hwS hwx hyw hn
  obtain ⟨hL,hR,hyR,htP,hyRel,hyL⟩ := replacementInfo hG hs hd
  have hwLeft : w ∈ t.left := hL.symm ▸ mem_insert_of_mem
    (mem_erase.mpr ⟨hwx,hS hwS⟩)
  have hwy : w ≠ y := hyw.ne.symm
  let F := touchingTrees G t.left w
  have hPick (C : Finset V) (hC : C ∈ F) :
      ∃ v ∈ C, v ∈ nb G t.left w ∧ v ∉ S ∧ v ≠ y := by
    have hC' := (mem_filter.mp hC).1
    have hTouch := (mem_filter.mp hC).2
    have hTree := mem_treeComponents.mp hC'
    obtain ⟨A,hAC,hA,hAw,hAy⟩ := trial_tree_test hG hs hd hwLeft hwy hTree hTouch
    have hAS : Disjoint A S := by
      rw [disjoint_iff_inter_eq_empty,← not_nonempty_iff_eq_empty]
      intro hh
      have he := hLocal A hA hAy hh
      omega
    obtain ⟨v,hv⟩ := hAw
    obtain ⟨hvA,hAdj⟩ := mem_nb.mp hv
    have hvC := hAC hvA
    have hvS : v ∉ S := fun hh => disjoint_left.mp hAS hvA hh
    have hvY : v ≠ y := (mem_erase.mp
      ((trial_common_side hG hs hd).symm ▸ hA.1 hvA : v ∈ (t.left.erase w).erase y)).1
    exact ⟨v,hvC,mem_nb.mpr ⟨mem_of_mem_erase (hTree.1 hvC),hAdj⟩,hvS,hvY⟩
  let f (C : Finset V) : V := if hC : C ∈ F then (hPick C hC).choose else w
  have hf (C : Finset V) (hC : C ∈ F) :
      f C ∈ C ∧ f C ∈ nb G t.left w ∧ f C ∉ S ∧ f C ≠ y := by
    simpa only [f,dif_pos hC] using (hPick C hC).choose_spec
  have hInj : Set.InjOn f (F : Set (Finset V)) := by
    intro C hC D hD he
    by_contra hne
    have hh := treeComponents_disjoint (G := G) (Y := t.left.erase w)
      (mem_filter.mp hC).1 (mem_filter.mp hD).1 hne
    exact disjoint_left.mp hh (hf C hC).1 (he.symm ▸ (hf D hD).1)
  have hCol : nb J S w ⊆ nb G t.left w := by
    intro v hv
    obtain ⟨hvs,hAdj⟩ := mem_nb.mp hv
    have hvx : v ≠ x := fun he => hn (he ▸ (hJG hAdj).symm)
    exact mem_nb.mpr ⟨hL.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨hvx,hS hvs⟩),hJG hAdj⟩
  have hyOld : y ∉ nb J S w := fun he => disjoint_left.mp s.sepSides (hS (mem_nb.mp he).1) hyR
  let N := insert y (nb J S w)
  have hN5 : N.card = 5 := by rw [card_insert_of_notMem hyOld,h4]
  have hN : N ⊆ nb G t.left w := insert_subset (mem_nb.mpr ⟨hyL,hyw.symm⟩) hCol
  have hD : Disjoint N (F.image f) := by
    apply disjoint_left.mpr
    intro v hv he
    obtain ⟨C,hC,rfl⟩ := mem_image.mp he
    rcases mem_insert.mp hv with hv | hv
    · exact (hf C hC).2.2.2 hv
    · exact (hf C hC).2.2.1 (mem_nb.mp hv).1
  have hSub : N ∪ F.image f ⊆ nb G t.left w := union_subset hN (by
    intro v hv
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hv
    exact (hf C hC).2.1)
  have hc := card_le_card hSub
  rw [card_union_of_disjoint hD,hN5,card_image_of_injOn hInj] at hc
  have hA := alpha_eq_edges_add_trees (G := G) t.left
  have hB := alpha_eq_edges_add_trees (G := G) (t.left.erase w)
  have hE := edgeCount_erase (G := G) t.left w hwLeft
  have hT := tree_count_balance (G := G) hwLeft
  change _ = _ + F.card at hT
  have hM := State.side_marginal_le htP hwLeft
  have hwRel : t.ReleasableLeft w := by
    unfold ReleasableLeft marginal at *
    omega
  have hSup := hShare y w hyL hwLeft hyRel hwRel hyw
  have hxN : x ∈ nb G t.right y := mem_nb.mpr ⟨hR.symm ▸ mem_insert_self _ _,
    (mem_nb.mp hyQ).2.symm⟩
  exact hn (mem_nb.mp (hSup ▸ hxN)).2.symm

end Exclusion

section Persistence

variable {J : SimpleGraph V} [DecidableRel J.Adj]

end Persistence

section CommonContacts

variable {J : SimpleGraph V} [DecidableRel J.Adj]

lemma l71_common_neighbors (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x)
    (hw : w ∈ s.left.erase x) (hShare : s.SharesSupport)
    {S C : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hC : TreeComponent G ((s.left.erase x).erase w) C) :
    (C ∩ S).filter (fun v => G.Adj x v ∧ G.Adj w v) ⊆ nb G C y := by
  intro v hv
  obtain ⟨hvCS,hxv,hwv⟩ := mem_filter.mp hv
  obtain ⟨hvC,hvS⟩ := mem_inter.mp hvCS
  obtain ⟨P,hP,hFull,_⟩ := hC.2.1.2
  have hvCov : v ∈ covered P := by
    by_contra hn
    exact eq_empty_iff_forall_notMem.mp hFull _ (mem_sdiff.mpr ⟨hvC,hn⟩)
  obtain ⟨B,hB,hvB⟩ := mem_covered.mp hvCov
  have hBX := (hP.inside _ hB).trans (hC.1.trans ((erase_subset _ _).trans (erase_subset _ _)))
  have hvOrd := hJ.subset_ordinary hJG hS hvS
  have hBO : B ⊆ ordinary G s.left := by
    intro u hu
    refine mem_sdiff.mpr ⟨hBX hu,?_⟩
    rintro huCov
    obtain ⟨A,hA,huA⟩ := mem_covered.mp huCov
    have he : B = A := by
      by_contra he
      exact disjoint_left.mp (red_isolated hA (hP.blocks _ hB) hBX he) huA hu
    exact (mem_sdiff.mp hvOrd).2 (mem_covered.mpr ⟨A,hA,he ▸ hvB⟩)
  have hxO := (releasable_support hG hs hd.occupied hd.releasable).1
  have hwX := mem_of_mem_erase hw
  have hNo (u : V) (hu : u ∈ B) :
      u ∈ (s.left.erase x).erase w := hC.1 (hP.inside _ hB hu)
  have hxB : x ∉ B := fun he => notMem_erase _ _ (mem_of_mem_erase (hNo _ he))
  have hwB : w ∉ B := fun he => notMem_erase _ _ (hNo _ he)
  let N := insert x (insert w (B.erase v))
  have hN5 : N.card = 5 := by
    rw [card_insert_of_notMem (fun he => (mem_insert.mp he).elim
      (mem_erase.mp hw).1.symm (fun e => hxB (mem_of_mem_erase e))),
      card_insert_of_notMem (fun he => hwB (mem_of_mem_erase he)),
      card_erase_of_mem hvB,(hP.blocks _ hB).2]
  have hN : N ⊆ nb G s.left v := by
    intro u hu
    rcases mem_insert.mp hu with rfl | hu
    · exact mem_nb.mpr ⟨hd.occupied,hxv.symm⟩
    rcases mem_insert.mp hu with rfl | hu
    · exact mem_nb.mpr ⟨hwX,hwv.symm⟩
    · exact mem_nb.mpr ⟨hBX (mem_of_mem_erase hu),(hP.blocks _ hB).1 _ hvB _
        (mem_of_mem_erase hu) (mem_erase.mp hu).1.symm⟩
  have hMeet : (S ∩ C).Nonempty := ⟨v,mem_inter.mpr ⟨hvS,hvC⟩⟩
  have hwO := hJ.subset_ordinary hJG hS (l71_endpoints_mem hG hs hJ hJG hS hC hMeet).2
  have hOrd : N ⊆ nb G (ordinary G s.left) v := by
    intro u hu
    have hadj := (mem_nb.mp (hN hu)).2
    refine mem_nb.mpr ⟨?_,hadj⟩
    rcases mem_insert.mp hu with rfl | hu
    · exact hxO
    rcases mem_insert.mp hu with rfl | hu
    · exact hwO
    · exact hBO (mem_of_mem_erase hu)
  have hDeg := card_le_card hOrd
  rw [hN5] at hDeg
  have hProps := s.critical_degrees hG hs hJ hJG hS hvS
  have hRel := hProps.2.2.1 (by have := hProps.2.1.2; omega)
  have hEq := hShare x v hd.occupied (hS hvS) hd.releasable hRel hxv
  exact mem_nb.mpr ⟨hvC,(mem_nb.mp (hEq ▸ hyQ)).2.symm⟩

end CommonContacts
end BK

namespace BK

variable [HasOreCatalog]
open Finset State PairSeparation

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]

private lemma l71_induced_degree {S : Finset V} (v : (S : Set V)) :
    (J.induce (S : Set V)).degree v = (nb J S v).card := by
  let f : (S : Set V) ↪ V := Function.Embedding.subtype _
  have he : ((J.induce (S : Set V)).neighborFinset v).map f = nb J S v := by
    ext w
    simp [f,mem_nb,and_comm]
  rw [← he, card_map]
  rfl

private lemma criticalInduce {S : Finset V} (h : Critical4 J S) :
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


/-- The order bound (10), with parity, for a critical graph of maximum degree five. -/
lemma l71_order_bound (h1 : DensityH1) {S : Finset V} (hJ : Critical4 J S)
    (hDeg : ∀ v ∈ S, (nb J S v).card ≤ 5) :
    let H := S.filter (fun v => (nb J S v).card = 5)
    S.card ≤ 2 * H.card + 5 ∧ Even H.card := by
  classical
  let K := J.induce (S : Set V)
  let H := S.filter (fun v => (nb J S v).card = 5)
  have hMap : (highs K).map (Function.Embedding.subtype _) = H := by
    ext v
    simp only [mem_map, highs, H, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.property, (l71_induced_degree u).symm.trans hu⟩
    · rintro ⟨hv,hd⟩
      exact ⟨⟨v,hv⟩, (l71_induced_degree ⟨v,hv⟩).trans hd, rfl⟩
  have hCard : (highs K).card = H.card := by rw [← hMap, card_map]
  have hmin (v : (S : Set V)) : 4 ≤ K.degree v :=
    by simpa only [K, l71_induced_degree (J := J)] using hJ.min_degree v.property
  have hmax (v : (S : Set V)) : K.degree v ≤ 5 :=
    by simpa only [K, l71_induced_degree (J := J)] using hDeg v v.property
  have hTotal := lows_card_add_highs_card K
  have hSize : Fintype.card (S : Set V) = S.card := Fintype.card_coe S
  refine ⟨?_,hCard ▸ (low_high_degree_sum K hmin hmax).2⟩
  change S.card ≤ 2 * H.card + 5
  by_cases ho : FiveOre K
  · have hOre := ho.degree_density
    have hId := degree_density_identity K hmin hmax
    omega
  · have hc := criticalInduce hJ
    have hD := non_ore_density K h1 hc.1 hc.2 ho hmin hmax
    omega

private lemma l71_parts_cover {C T : Finset V} {P : Finset (Finset V)}
    (hTC : T ⊆ C) (hFull : unpacked C P = ∅) :
    T ⊆ covered (P.filter fun B => (T ∩ B).Nonempty) := by
  intro v hv
  have hvP : v ∈ covered P := by
    by_contra hn
    exact eq_empty_iff_forall_notMem.mp hFull v (mem_sdiff.mpr ⟨hTC hv,hn⟩)
  obtain ⟨B,hB,hvB⟩ := mem_covered.mp hvP
  exact mem_covered.mpr ⟨B,mem_filter.mpr ⟨hB,⟨v,mem_inter.mpr ⟨hv,hvB⟩⟩⟩,hvB⟩

private lemma l71_parts_card {C T : Finset V} {P : Finset (Finset V)}
    (hTC : T ⊆ C) (hP : Packing G C P) (hFull : unpacked C P = ∅) :
    T.card ≤ 4 * (P.filter fun B => (T ∩ B).Nonempty).card := by
  let Q := P.filter fun B => (T ∩ B).Nonempty
  change T.card ≤ 4 * Q.card
  have hCover := card_le_card (l71_parts_cover hTC hFull)
  change T.card ≤ (covered Q).card at hCover
  have hSum : (covered Q).card = 4 * Q.card := by
    unfold covered
    rw [card_biUnion]
    · change ∑ B ∈ Q, B.card = _
      rw [sum_congr rfl (fun B hB => (hP.blocks B (mem_filter.mp hB).1).2)]
      simp only [sum_const_nat (fun _ _ => rfl), Nat.mul_comm]
      rfl
    · intro A hA B hB hn
      exact hP.disjoint A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hn
  omega

private lemma l71_inside_component {T Y C : Finset V} (hJG : J ≤ G)
    (hC : TreeComponent G Y C) (hT : ConnectedOn J T) (hY : T ⊆ Y)
    (hNe : (T ∩ C).Nonempty) : T ⊆ C := by
  by_contra hn
  apply hT.2 (T ∩ C) inter_subset_left hNe (fun he => hn (he ▸ inter_subset_right))
  intro a ha b hb hab
  exact hC.2.2 a (mem_inter.mp ha).2 b
    (mem_sdiff.mpr ⟨hY (mem_sdiff.mp hb).1,fun he =>
      (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨(mem_sdiff.mp hb).1,he⟩)⟩) (hJG hab)

private lemma l71_cut_pair_le {S T : Finset V} {x w : V}
    (hOut : ∀ v ∈ S \ T, v = x ∨ v = w ∨ Anticomplete J {v} T) :
    (cutEdges J S T).card ≤ (nb J T x).card + (nb J T w).card := by
  let A := (nb J T x).image (Sym2.mk x)
  let B := (nb J T w).image (Sym2.mk w)
  have hSub : cutEdges J S T ⊆ A ∪ B := by
    have edge {a b : V} (hab : J.Adj a b) (ha : a ∈ T) (hb : b ∈ S \ T) :
        s(b,a) ∈ A ∪ B := by
      rcases hOut b hb with rfl | rfl | hn
      · exact mem_union_left _ (mem_image.mpr ⟨a,mem_nb.mpr ⟨ha,hab.symm⟩,rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨a,mem_nb.mpr ⟨ha,hab.symm⟩,rfl⟩)
      · exact (hn b (mem_singleton_self b) a ha hab.symm).elim
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hab,⟨ha,hb⟩,hs⟩ := mem_cutEdges.mp he
      rcases hs with hs | hs
      · rw [Sym2.eq_swap]
        exact edge hab hs.1 (mem_sdiff.mpr ⟨hb,hs.2⟩)
      · exact edge hab.symm hs.1 (mem_sdiff.mpr ⟨ha,hs.2⟩)
  exact ((card_le_card hSub).trans (card_union_le A B)).trans
    (Nat.add_le_add card_image_le card_image_le)

private lemma l71_split_mem {S E D : Finset V} {x w v : V}
    (hSep : PairSeparation J S x w E D) :
    v ∈ E ∪ D ↔ v ∈ S ∧ v ≠ x ∧ v ≠ w := by
  rw [(BK.PairSeparation.split hSep)]
  simp only [mem_erase]
  tauto

private lemma l71_cut_shore_le {S E D : Finset V} {x w : V}
    (hSep : PairSeparation J S x w E D) :
    (cutEdges J S E).card ≤ (nb J E x).card + (nb J E w).card := by
  apply l71_cut_pair_le
  intro v hv
  by_cases hx : v = x
  · exact Or.inl hx
  by_cases hw : v = w
  · exact Or.inr (Or.inl hw)
  have hvD := (mem_union.mp (l71_split_mem hSep |>.mpr ⟨(mem_sdiff.mp hv).1,hx,hw⟩))
    |>.resolve_left (mem_sdiff.mp hv).2
  exact Or.inr (Or.inr (fun a ha b hb hab =>
    (BK.PairSeparation.noCross hSep) b hb v hvD ((mem_singleton.mp ha) ▸ hab.symm)))

private lemma l71_flip_shores {S E D : Finset V} {x w : V}
    (h : PairSeparation J S x w E D) : PairSeparation J S x w D E :=
  (BK.PairSeparation.mk ((BK.PairSeparation.ne h)) ((BK.PairSeparation.hu h)) ((BK.PairSeparation.hv h)) ((BK.PairSeparation.right_ne h)) ((BK.PairSeparation.left_ne h)) (by rw [union_comm,(BK.PairSeparation.split h)]) ((BK.PairSeparation.disjoint h).symm) ((BK.PairSeparation.noCross h).symm))


lemma l71_separated (h1 : DensityH1) {S E D Y C : Finset V} {x w : V}
    (hJ : Critical4 J S) (hJG : J ≤ G) (hDeg : ∀ v ∈ S, (nb J S v).card ≤ 5)
    (hSep : PairSeparation J S x w E D)
    (heq : ∀ c : V → Fin 4, PC J (insert x (insert w E)) c → c x = c w)
    (hne : ∀ c : V → Fin 4, PC J (insert x (insert w D)) c → c x ≠ c w)
    (hY : (S.erase x).erase w ⊆ Y) (hCS : C ∩ S ⊆ (S.erase x).erase w)
    (hC : TreeComponent G Y C) (hMeet : (C ∩ S).Nonempty)
    (hCommon : ((C ∩ S).filter (fun v => G.Adj x v ∧ G.Adj w v)).card ≤ 1) :
    Detachable J S x w E D ∧ C ∩ S = D := by
  classical
  have hSides := hSep.l310_components hJ hDeg
  obtain ⟨hEx,hEw,hDx,hDw,_,_⟩ := hSep.l310_degrees hJ hDeg heq hne
  obtain ⟨hc,P,hP,hFull,hCross⟩ := hC.2.1
  have hSubE : E ⊆ (S.erase x).erase w := fun v hv => (BK.PairSeparation.split hSep) ▸ mem_union_left D hv
  have hSubD : D ⊆ (S.erase x).erase w := fun v hv => (BK.PairSeparation.split hSep) ▸ mem_union_right E hv
  have hES : E ⊆ S := hSubE.trans ((erase_subset _ _).trans (erase_subset _ _))
  have hDS : D ⊆ S := hSubD.trans ((erase_subset _ _).trans (erase_subset _ _))
  have hNoE : ¬ (E ∩ C).Nonempty := by
    intro hEC
    have hECsub := l71_inside_component hJG hC hSides.1 (hSubE.trans hY) hEC
    let S' := insert x (insert w E)
    let K := J ⊔ SimpleGraph.edge x w
    let Q := P.filter fun B => (E ∩ B).Nonempty
    have hCmn : (nb J E x ∩ nb J E w).card ≤ 1 :=
      (card_le_card (show nb J E x ∩ nb J E w ⊆
        (C ∩ S).filter (fun v => G.Adj x v ∧ G.Adj w v) from by
          intro v hv
          obtain ⟨hx,hw⟩ := mem_inter.mp hv
          obtain ⟨hvE,hx⟩ := mem_nb.mp hx
          exact mem_filter.mpr ⟨mem_inter.mpr ⟨hECsub hvE,hES hvE⟩,hJG hx,hJG (mem_nb.mp hw).2⟩)).trans hCommon
    have hUnion := card_union_add_card_inter (nb J E x) (nb J E w)
    have hUnionSub := card_le_card (union_subset (nb_sub E x) (nb_sub E w) :
        nb J E x ∪ nb J E w ⊆ E)
    have hPart := l71_parts_card hECsub hP hFull
    change E.card ≤ 4 * Q.card at hPart
    have hCut := (l71_cut_shore_le hSep).trans (show (nb J E x).card + (nb J E w).card ≤ 6 by omega)
    have hB := l71_cut_bound hJ hJG hES hECsub (BK.PairSeparation.left_ne hSep) hc hP hFull hCross
    change 2 * Q.card + 2 + (E.filter _).card ≤ _ at hB
    have hZero : (E.filter (fun v => (nb J S v).card = 5)).card = 0 := by omega
    have hK := hSep.l310_add_edge hJ heq hne
    have hMod := hSep.l310_modified_degrees hJ hDeg heq hne
    have hEq (v : V) (hv : v ∈ E) : nb K S' v = nb J S v := by
      have hOut := (l71_split_mem hSep).mp (mem_union_left _ hv)
      ext a
      simp only [mem_nb]
      constructor
      · rintro ⟨ha,hadj⟩
        have haS : a ∈ S := (mem_insert.mp ha).elim (fun h => h.symm ▸ (BK.PairSeparation.hu hSep))
          (fun h => (mem_insert.mp h).elim (fun e => e.symm ▸ (BK.PairSeparation.hv hSep)) (fun ha => hES ha))
        refine ⟨haS,hadj.resolve_right ?_⟩
        intro he
        rcases ((SimpleGraph.edge_adj x w v a).mp he).1 with he | he
        · exact hOut.2.1 he.1
        · exact hOut.2.2 he.1
      · rintro ⟨ha,hadj⟩
        refine ⟨?_,Or.inl hadj⟩
        by_cases hx : a = x
        · exact mem_insert.mpr (Or.inl hx)
        by_cases hw : a = w
        · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl hw)))
        exact mem_insert_of_mem (mem_insert_of_mem
          ((mem_union.mp ((l71_split_mem hSep).mpr ⟨ha,hx,hw⟩)).resolve_right
            (fun haD => (BK.PairSeparation.noCross hSep) v hv a haD hadj)))
    have hNoHigh : (S'.filter (fun v => (nb K S' v).card = 5)).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hv,h5⟩ := mem_filter.mp hv
      rcases mem_insert.mp hv with e | hv
      · rw [e] at h5
        have he := hMod.2.2.1
        change (nb K S' x).card = 4 at he
        omega
      rcases mem_insert.mp hv with e | hv
      · rw [e] at h5
        have he := hMod.2.2.2.1
        change (nb K S' w).card = 4 at he
        omega
      · rw [hEq v hv] at h5
        exact (eq_empty_iff_forall_notMem.mp (card_eq_zero.mp hZero)) v (mem_filter.mpr ⟨hv,h5⟩)
    have hOrder := (l71_order_bound h1 hK hMod.1).1
    change S'.card ≤ 2 * (S'.filter (fun v => (nb K S' v).card = 5)).card + 5 at hOrder
    have hSize : S'.card = E.card + 2 := by
      have hxE : x ∉ E := fun hv => ((l71_split_mem hSep).mp (mem_union_left _ hv)).2.1 rfl
      have hwE : w ∉ E := fun hv => ((l71_split_mem hSep).mp (mem_union_left _ hv)).2.2 rfl
      rw [card_insert_of_notMem (by simp [(BK.PairSeparation.ne hSep),hxE]),card_insert_of_notMem hwE]
    omega
  have hEq : C ∩ S = D := by
    have hSub : C ∩ S ⊆ D := by
      intro v hv
      have hV : v ∈ E ∪ D := (BK.PairSeparation.split hSep).symm ▸ hCS hv
      exact (mem_union.mp hV).resolve_left (fun hE => hNoE ⟨v,mem_inter.mpr ⟨hE,(mem_inter.mp hv).1⟩⟩)
    have hDC : (D ∩ C).Nonempty := by
      obtain ⟨v,hv⟩ := hMeet
      exact ⟨v,mem_inter.mpr ⟨hSub hv,(mem_inter.mp hv).1⟩⟩
    have hDCsub := l71_inside_component hJG hC hSides.2 (hSubD.trans hY) hDC
    exact hSub.antisymm (fun v hv => mem_inter.mpr ⟨hDCsub hv,hDS hv⟩)
  have hDC : D ⊆ C := fun v hv => (mem_inter.mp (hEq.symm ▸ hv)).1
  let Q := P.filter fun B => (D ∩ B).Nonempty
  have hPart := l71_parts_card hDC hP hFull
  change D.card ≤ 4 * Q.card at hPart
  have hCut := (l71_cut_shore_le (l71_flip_shores hSep)).trans
    (show (nb J D x).card + (nb J D w).card ≤ 4 by omega)
  have hB := l71_cut_bound hJ hJG hDS hDC (BK.PairSeparation.right_ne hSep) hc hP hFull hCross
  change 2 * Q.card + 2 + _ ≤ _ at hB
  have hK := hSep.l310_identify hJ hDeg heq hne
  have hKmin := hK.card_ge_five
  have hKsize : (insert x D).card = D.card + 1 :=
    card_insert_of_notMem (fun hv => ((l71_split_mem hSep).mp (mem_union_right _ hv)).2.1 rfl)
  have h4 : D.card = 4 := by omega
  have hClq := hK.clique_of_card_five (by omega)
  refine ⟨BK.Detachable.mk hSep ?_ h4, hEq⟩
  intro a ha b hb hab
  have hadj := hClq a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab
  obtain ⟨_,p,_,q,_,hpq,hpa,hqb⟩ := hadj
  have original {u z : V} (hz : z ∈ D) (h : identifyAt x w u = z) : u = z := by
    by_cases hw : u = w
    · have hxz : x = z := by simpa [identifyAt,hw] using h
      exact (((l71_split_mem hSep).mp (mem_union_right _ hz)).2.1 hxz.symm).elim
    · simpa [identifyAt,hw] using h
  exact original ha hpa ▸ original hb hqb ▸ hpq




private lemma l71_part_sum {C T : Finset V} {P : Finset (Finset V)}
    (hJG : J ≤ G) (hC : ConnectedOn G C) (hTC : T ⊆ C) (hP : Packing G C P)
    (hFull : unpacked C P = ∅) (hCross : (packingCrossEdges G C P).card + 1 = P.card)
    (hT : T.Nonempty) :
    let Q := P.filter (fun B => (T ∩ B).Nonempty)
    (∑ B ∈ Q, (cutEdges J T (T ∩ B)).card) + 2 ≤ 2 * Q.card := by
  classical
  let Q := P.filter (fun B => (T ∩ B).Nonempty)
  let A := Q.image (fun B => T ∩ B)
  let E := packingCrossEdges G C P ∩ inducedEdges G (covered Q)
  have hc := l71_parts_cover hTC hFull
  obtain ⟨v,hv⟩ := hT
  obtain ⟨B,hB,_⟩ := mem_covered.mp (hc hv)
  have hE := crossEdges_subtree_bound hC hP hFull hCross (filter_subset _ _) (show Q.Nonempty from ⟨B,hB⟩)
  change E.card + 1 ≤ Q.card at hE
  have hi : Set.InjOn (fun B => T ∩ B) Q := by
    intro X hx Y hy he
    by_contra hn
    obtain ⟨v,hv⟩ := (mem_filter.mp hx).2
    change T ∩ X = T ∩ Y at he
    exact disjoint_left.mp (hP.disjoint X (mem_filter.mp hx).1 Y (mem_filter.mp hy).1 hn)
      (mem_inter.mp hv).2 (mem_inter.mp (he ▸ hv)).2
  have hAd : ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → Disjoint X Y := by
    intro X hx Y hy hn
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hx
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hy
    exact (hP.disjoint _ (mem_filter.mp hX).1 _ (mem_filter.mp hY).1
      (fun he => hn (congrArg (T ∩ ·) he))).mono inter_subset_right inter_subset_right
  have hCuts : ∀ B ∈ A, cutEdges J T B ⊆ E := by
    intro B hB e he
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hB
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨hadj,⟨hu,hv⟩,hsep⟩ := mem_cutEdges.mp he
      refine mem_inter.mpr ⟨?_,mem_inducedEdges.mpr ⟨hJG hadj,hc hu,hc hv⟩⟩
      rcases hsep with ⟨huB,hvB⟩ | ⟨hvB,huB⟩
      · exact crossMem hP (mem_filter.mp hX).1 (mem_inter.mp huB).2 (hTC hv)
          (fun h => hvB (mem_inter.mpr ⟨hv,h⟩)) (hJG hadj)
      · rw [Sym2.eq_swap]
        exact crossMem hP (mem_filter.mp hX).1 (mem_inter.mp hvB).2 (hTC hu)
          (fun h => huB (mem_inter.mpr ⟨hu,h⟩)) (hJG hadj.symm)
  change (∑ B ∈ Q, (cutEdges J T (T ∩ B)).card) + 2 ≤ 2 * Q.card
  have hEq := sum_image (f := fun B => (cutEdges J T B).card) hi
  change (∑ B ∈ A, (cutEdges J T B).card) = _ at hEq
  rw [← hEq, sumCutCard hCuts]
  have hSum := sum_le_sum (s := E) (fun e _ => cutCountUpper (J := J) (S := T) hAd e)
  simp only [sum_const_nat (fun _ _ => rfl)] at hSum
  omega

private lemma l71_local_count {S A T : Finset V} {x w : V}
    (hJ : Critical4 J S) (hA : A ⊆ T) (hT : T = (S.erase x).erase w)
    (hq : A.card ≤ 4) :
    A.card * (4 - A.card) ≤ (cutEdges J T A).card +
      (A.filter (fun v => J.Adj v x ∧ J.Adj v w)).card := by
  classical
  rw [contactsCut hA, contacts]
  have hAS : A ⊆ S := hA.trans (hT ▸ (erase_subset _ _).trans (erase_subset _ _))
  have hEach (v : V) (hv : v ∈ A) :
      4 - A.card ≤ (nb J (T \ A) v).card + (if J.Adj v x ∧ J.Adj v w then 1 else 0) := by
    have hAT := nb_split A T hA v (G := J)
    have hTS := nb_split T S (hT ▸ (erase_subset _ _).trans (erase_subset _ _)) v (G := J)
    have hIn : nb J A v ⊆ A.erase v := fun _ h => mem_erase.mpr
      ⟨(mem_nb.mp h).2.ne.symm,(mem_nb.mp h).1⟩
    have hI := card_le_card hIn
    rw [card_erase_of_mem hv] at hI
    have hOut : nb J (S \ T) v ⊆
        ({x,w} : Finset V).filter (J.Adj v) := by
      intro a ha
      obtain ⟨ha,hadj⟩ := mem_nb.mp ha
      refine mem_filter.mpr ⟨?_,hadj⟩
      rw [hT] at ha
      simp only [mem_sdiff,mem_erase] at ha
      simp only [mem_insert,mem_singleton]
      tauto
    have hC := card_le_card hOut
    have h2 : (({x,w} : Finset V).filter (J.Adj v)).card ≤
        1 + (if J.Adj v x ∧ J.Adj v w then 1 else 0) := by
      by_cases hx : J.Adj v x <;> by_cases hw : J.Adj v w
      · have he : ({w} : Finset V).filter (J.Adj v) = {w} := by ext a; by_cases ha : a = w <;> simp [ha,hw]
        rw [filter_insert,if_pos hx,he,if_pos ⟨hx,hw⟩]
        exact (card_insert_le x ({w} : Finset V)).trans (by simp)
      · have he : ({w} : Finset V).filter (J.Adj v) = ∅ := by ext a; by_cases ha : a = w <;> simp [ha,hw]
        simp [filter_insert,hx,hw,he]
      · have he : ({w} : Finset V).filter (J.Adj v) = {w} := by ext a; by_cases ha : a = w <;> simp [ha,hw]
        simp [filter_insert,hx,hw,he]
      · have he : ({w} : Finset V).filter (J.Adj v) = ∅ := by ext a; by_cases ha : a = w <;> simp [ha,hw]
        simp [filter_insert,hx,hw,he]
    have hm := hJ.min_degree (hAS hv)
    have hn := card_pos.mpr (show A.Nonempty from ⟨v,hv⟩)
    omega
  have hh := sum_le_sum (s := A) hEach
  rw [sum_add_distrib, ← sum_filter] at hh
  simpa only [sum_const_nat (fun _ _ => rfl),Nat.mul_one] using hh


private lemma l71_erase_pair {A : Finset V} {x w v : V}
    (hx : x ∈ A) (hw : w ∈ A) (hNe : x ≠ w) (hSelf : ¬ J.Adj v x) :
    (nb J A v).card = (nb J ((A.erase x).erase w) v).card +
      (if J.Adj v w then 1 else 0) := by
  have h := nb_split (G := J) ((A.erase x).erase w) A
    ((erase_subset _ _).trans (erase_subset _ _)) v
  have hOut : A \ (A.erase x).erase w = {x,w} := by
    ext a
    simp only [mem_sdiff,mem_erase,mem_insert,mem_singleton]
    constructor
    · tauto
    · rintro (rfl | rfl)
      · exact ⟨hx,by simp⟩
      · exact ⟨hw,by simp⟩
  rw [hOut] at h
  have he : ({w} : Finset V).filter (J.Adj v) = if J.Adj v w then {w} else ∅ := by
    by_cases hvw : J.Adj v w <;> ext a <;> by_cases ha : a = w <;> simp [ha,hvw]
  by_cases hvw : J.Adj v w <;> simpa [nb,filter_insert,hSelf,hvw,he] using h

private lemma l71_neighbor_cut {T B : Finset V} {v : V} (hv : v ∈ T ∩ B) :
    (nb J (T \ (T ∩ B)) v).card ≤ (cutEdges J T (T ∩ B)).card := by
  rw [contactsCut inter_subset_left,contacts]
  exact single_le_sum (f := fun a => (nb J (T \ (T ∩ B)) a).card) (fun _ _ => Nat.zero_le _) hv

private lemma l71_block_ordinary {s : State G} {S C B : Finset V}
    {P : Finset (Finset V)} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hC : C ⊆ s.left) (hP : Packing G C P) (hB : B ∈ P) (hMeet : (S ∩ B).Nonempty) :
    B ⊆ ordinary G s.left := by
  obtain ⟨v,hv⟩ := hMeet
  have hvO := hJ.subset_ordinary hJG hS (mem_inter.mp hv).1
  intro u hu
  refine mem_sdiff.mpr ⟨hC (hP.inside B hB hu),?_⟩
  rintro huCov
  obtain ⟨A,hA,huA⟩ := mem_covered.mp huCov
  have he : B = A := by
    by_contra hn
    exact disjoint_left.mp (red_isolated hA (hP.blocks B hB) ((hP.inside B hB).trans hC) hn) huA hu
  exact (mem_sdiff.mp hvO).2 (mem_covered.mpr ⟨A,hA,he ▸ (mem_inter.mp hv).2⟩)

private lemma l71_common_releasable (hG : Host G) {s : State G} (hs : s.Primary)
    {S C B : Finset V} {P : Finset (Finset V)} {x w v : V}
    (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hx : x ∈ S) (hw : w ∈ S) (hNe : x ≠ w)
    (hC : C ⊆ (s.left.erase x).erase w) (hP : Packing G C P) (hB : B ∈ P)
    (hvS : v ∈ S) (hvB : v ∈ B) (hxv : G.Adj x v) (hwv : G.Adj w v) :
    s.ReleasableLeft v := by
  have hOrd := hJ.subset_ordinary hJG hS
  have hBO := l71_block_ordinary hJ hJG hS
    (hC.trans ((erase_subset _ _).trans (erase_subset _ _))) hP hB ⟨v,mem_inter.mpr ⟨hvS,hvB⟩⟩
  have hBE := (hP.inside B hB).trans hC
  have hxB : x ∉ B := fun hv => notMem_erase _ _ (mem_of_mem_erase (hBE hv))
  have hwB : w ∉ B := fun hv => notMem_erase _ _ (hBE hv)
  let N := insert x (insert w (B.erase v))
  have hN5 : N.card = 5 := by
    rw [card_insert_of_notMem (by simp [hNe,hxB]),
        card_insert_of_notMem (by simp [hwB]),card_erase_of_mem hvB,(hP.blocks B hB).2]
  have hN : N ⊆ nb G (ordinary G s.left) v := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_nb.mpr ⟨hOrd hx,hxv.symm⟩
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_nb.mpr ⟨hOrd hw,hwv.symm⟩
    · exact mem_nb.mpr ⟨hBO (mem_of_mem_erase ha),
        (hP.blocks B hB).1 v hvB a (mem_of_mem_erase ha) (mem_erase.mp ha).1.symm⟩
  have hl := card_le_card hN
  have hp := s.critical_degrees hG hs hJ hJG hS hvS
  exact hp.2.2.1 (by have := hp.2.1.2; omega)

private lemma l71_part_positive {T C B : Finset V} {P : Finset (Finset V)}
    (hT : ConnectedOn J T) (hTC : T ⊆ C) (hP : Packing G C P) (hFull : unpacked C P = ∅)
    (hM : 2 ≤ (P.filter (fun B => (T ∩ B).Nonempty)).card)
    (hB : B ∈ P.filter (fun B => (T ∩ B).Nonempty)) : 0 < (cutEdges J T (T ∩ B)).card := by
  classical
  have hNe : T ∩ B ≠ T := by
    intro he
    have hSub : T ⊆ B := he ▸ inter_subset_right
    have hQ : (P.filter (fun B => (T ∩ B).Nonempty)) ⊆ {B} := by
      intro A hA
      obtain ⟨v,hv⟩ := (mem_filter.mp hA).2
      apply mem_singleton.mpr
      by_contra hn
      exact disjoint_left.mp (hP.disjoint A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hn)
        (mem_inter.mp hv).2 (hSub (mem_inter.mp hv).1)
    have hh := card_le_card hQ
    rw [card_singleton] at hh
    omega
  by_contra hn
  have hz : cutEdges J T (T ∩ B) = ∅ := card_eq_zero.mp (by omega)
  apply hT.2 (T ∩ B) inter_subset_left (mem_filter.mp hB).2 hNe
  intro a ha b hb hab
  exact notMem_empty _ (hz ▸ (mem_cutEdges.mpr
    ⟨hab,⟨(mem_inter.mp ha).1,(mem_sdiff.mp hb).1⟩,Or.inl ⟨ha,(mem_sdiff.mp hb).2⟩⟩ :
      s(a,b) ∈ cutEdges J T (T ∩ B)))

private lemma l71_two_leaves {ι : Type} [DecidableEq ι] (Q : Finset ι) (k : ι → ℕ)
    (hk : ∀ b ∈ Q, 0 < k b) (hSum : (∑ b ∈ Q, k b) + 2 ≤ 2 * Q.card) :
    ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ k a = 1 ∧ k b = 1 := by
  let L := Q.filter (fun b => k b = 1)
  have hL : 2 ≤ L.card := by
    have hsum' := sum_le_sum (s := Q) (fun b hb => show
        2 ≤ k b + (if k b = 1 then 1 else 0) from by
          have hh := hk b hb
          split <;> omega)
    rw [sum_add_distrib,← sum_filter] at hsum'
    simp only [sum_const_nat (fun _ _ => rfl),Nat.mul_one] at hsum'
    change Q.card * 2 ≤ (∑ b ∈ Q, k b) + L.card at hsum'
    omega
  obtain ⟨a,ha,b,hb,hn⟩ := one_lt_card.mp (show 1 < L.card by omega)
  exact ⟨a,(mem_filter.mp ha).1,b,(mem_filter.mp hb).1,hn,
    (mem_filter.mp ha).2,(mem_filter.mp hb).2⟩



lemma l71_connected (h1 : DensityH1) (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x)
    (hShare : s.SharesSupport) {S C : Finset V}
    (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hx : x ∈ S) (hw : w ∈ S) (hNe : x ≠ w)
    (hC : TreeComponent G ((s.left.erase x).erase w) C)
    (hyC : (nb G C y).card ≤ 1) (hMeet : (C ∩ S).Nonempty)
    (hConn : ConnectedOn J ((S.erase x).erase w)) : False := by
  classical
  let T := (S.erase x).erase w
  have hTY : T ⊆ (s.left.erase x).erase w := erase_subset_erase _ (erase_subset_erase _ hS)
  have hTS : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have hCS : C ∩ S ⊆ T := by
    intro v hv
    obtain ⟨hvC,hvS⟩ := mem_inter.mp hv
    have he := hC.1 hvC
    exact mem_erase.mpr ⟨(mem_erase.mp he).1,mem_erase.mpr
      ⟨(mem_erase.mp (mem_of_mem_erase he)).1,hvS⟩⟩
  have hTC : T ⊆ C := l71_inside_component hJG hC hConn hTY (by
    obtain ⟨v,hv⟩ := hMeet
    exact ⟨v,mem_inter.mpr ⟨hCS hv,(mem_inter.mp hv).1⟩⟩)
  obtain ⟨hc,P,hP,hFull,hCross⟩ := hC.2.1
  let Q := P.filter (fun B => (T ∩ B).Nonempty)
  let k := fun B => (cutEdges J T (T ∩ B)).card
  let H := S.filter (fun v => (nb J S v).card = 5)
  let HT := T.filter (fun v => (nb J S v).card = 5)
  let e := if J.Adj x w then 1 else 0
  let rx := if (nb J S x).card = 5 then 1 else 0
  let rw' := if (nb J S w).card = 5 then 1 else 0
  have hDeg (v : V) (hv : v ∈ S) : (nb J S v).card ≤ 5 :=
    (s.critical_degrees hG hs hJ hJG hS hv).2.2.2.1
  have hMinx := hJ.min_degree hx
  have hMinw := hJ.min_degree hw
  have hdX : (nb J S x).card = 4 + rx := by
    have hh := hDeg x hx
    unfold rx
    split <;> omega
  have hdW : (nb J S w).card = 4 + rw' := by
    have hh := hDeg w hw
    unfold rw'
    split <;> omega
  have hRel (v : V) (hv : v ∈ S) (h5 : (nb J S v).card = 5) :
      s.ReleasableLeft v ∧ nb J S v = nb G s.left v :=
    (s.critical_degrees hG hs hJ hJG hS hv).2.2.2.2.1 h5
  have hCmn := l71_common_neighbors hG hs hd hyQ
    (mem_erase.mpr ⟨hNe.symm,hS hw⟩) hShare hJ hJG hS hC
  have hCommon : ((C ∩ S).filter (fun v => G.Adj x v ∧ G.Adj w v)).card ≤ 1 :=
    (card_le_card hCmn).trans hyC
  have hCommonJ {A : Finset V} (hA : A ⊆ T) :
      (A.filter (fun v => J.Adj v x ∧ J.Adj v w)).card ≤ 1 := by
    apply (card_le_card ?_).trans hCommon
    intro v hv
    obtain ⟨hv,hvx,hvw⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hTC (hA hv),hTS (hA hv)⟩,hJG hvx.symm,hJG hvw.symm⟩
  have hxCut := l71_erase_pair (J := J) (v := x) hx hw hNe J.irrefl
  have hwCut := l71_erase_pair (J := J) (v := w) hw hx hNe.symm J.irrefl
  rw [erase_right_comm] at hwCut
  have hSym : J.Adj w x ↔ J.Adj x w := ⟨fun h => h.symm,fun h => h.symm⟩
  simp only [hSym] at hwCut
  change (nb J S x).card = (nb J T x).card + e at hxCut
  change (nb J S w).card = (nb J T w).card + e at hwCut
  have hEle : e ≤ 1 := by unfold e; split <;> omega
  have hRle : rx ≤ 1 ∧ rw' ≤ 1 := by
    constructor
    · unfold rx; split <;> omega
    · unfold rw'; split <;> omega
  have hUnion := card_union_add_card_inter (nb J T x) (nb J T w)
  have hUnionSub := card_le_card
    (union_subset (nb_sub T x) (nb_sub T w) : nb J T x ∪ nb J T w ⊆ T)
  have hInter : (nb J T x ∩ nb J T w).card ≤ 1 := by
    apply (card_le_card ?_).trans (hCommonJ (A := T) Subset.rfl)
    intro v hv
    obtain ⟨hv,hw⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨(mem_nb.mp hv).1,(mem_nb.mp hv).2.symm,(mem_nb.mp hw).2.symm⟩
  have hSize := l71_parts_card hTC hP hFull
  change T.card ≤ 4 * Q.card at hSize
  have hM : 2 ≤ Q.card := by omega
  have hCut := l71_cut_pair_le (J := J) (S := S) (T := T) (x := x) (w := w) (by
    intro v hv
    rw [mem_sdiff] at hv
    simp only [T,mem_erase] at hv
    tauto)
  have hB := l71_cut_bound hJ hJG hTS hTC hConn.1 hc hP hFull hCross
  change 2 * Q.card + 2 + HT.card ≤ _ at hB
  have hCount : H.card = HT.card + rx + rw' := by
    have hEq : HT = (H.erase x).erase w := by
      ext v
      simp only [HT,H,T,mem_filter,mem_erase]
      tauto
    have hDel {A : Finset V} {v : V} :
        A.card = (A.erase v).card + (if v ∈ A then 1 else 0) := by
      by_cases hv : v ∈ A
      · simp only [hv,if_pos,card_erase_of_mem]
        have := card_pos.mpr (show A.Nonempty from ⟨v,hv⟩)
        omega
      · simp [hv,erase_eq_of_notMem]
    have hX := hDel (A := H) (v := x)
    have hW := hDel (A := H.erase x) (v := w)
    simp only [H,mem_filter,hx,true_and] at hX
    have hWmem : w ∈ H.erase x ↔ (nb J S w).card = 5 := by
      simp [H,hw,show w ≠ x from hNe.symm]
    rw [if_congr hWmem rfl rfl] at hW
    change H.card = (H.erase x).card + rx at hX
    change (H.erase x).card = ((H.erase x).erase w).card + rw' at hW
    rw [hEq]
    omega
  have h13 : 2 * Q.card + H.card + 2 * e ≤ 6 + 2 * rx + 2 * rw' := by omega
  obtain ⟨hOrder,hEven⟩ := l71_order_bound h1 hJ hDeg
  change S.card ≤ 2 * H.card + 5 at hOrder
  have hEven : Even H.card := hEven
  have hTotal : S.card = T.card + 2 := by
    have hw' := mem_erase.mpr ⟨hNe.symm,hw⟩
    have hPos := card_pos.mpr (show (S.erase x).Nonempty from ⟨w,hw'⟩)
    change S.card = ((S.erase x).erase w).card + 2
    rw [card_erase_of_mem hw',card_erase_of_mem hx]
    rw [card_erase_of_mem hx] at hPos
    omega
  have hSum := l71_part_sum hJG hc hTC hP hFull hCross hConn.1
  change (∑ B ∈ Q, k B) + 2 ≤ 2 * Q.card at hSum
  have hPos (B : Finset V) (hB : B ∈ Q) : 0 < k B :=
    l71_part_positive hConn hTC hP hFull hM hB
  have hFour (B : Finset V) (hB : B ∈ Q) (hk : k B = 1) : (T ∩ B).card = 4 := by
    have hUp := (card_le_card (inter_subset_right : T ∩ B ⊆ B)).trans
      (hP.blocks B (mem_filter.mp hB).1).2.le
    have hLo := card_pos.mpr (mem_filter.mp hB).2
    have hL := l71_local_count hJ inter_subset_left rfl hUp
    change (T ∩ B).card * (4 - (T ∩ B).card) ≤
      k B + ((T ∩ B).filter (fun v => J.Adj v x ∧ J.Adj v w)).card at hL
    have hcm := hCommonJ (A := T ∩ B) inter_subset_left
    by_contra hn
    have hCases : (T ∩ B).card = 1 ∨ (T ∩ B).card = 2 ∨ (T ∩ B).card = 3 := by omega
    rcases hCases with he | he | he <;> rw [he,hk] at hL <;> norm_num at hL <;> omega
  obtain ⟨A,hA,B,hB,hAB,hka,hkb⟩ := l71_two_leaves Q k hPos hSum
  have hAB8 : 8 ≤ T.card := by
    have hDis := (hP.disjoint A (mem_filter.mp hA).1 B (mem_filter.mp hB).1 hAB).mono
      (inter_subset_right : T ∩ A ⊆ A) (inter_subset_right : T ∩ B ⊆ B)
    have hCard := card_le_card (union_subset inter_subset_left inter_subset_left :
      (T ∩ A) ∪ (T ∩ B) ⊆ T)
    rw [card_union_of_disjoint hDis,hFour A hA hka,hFour B hB hkb] at hCard
    exact hCard
  have hH4 : 4 ≤ H.card := by obtain ⟨n,hn⟩ := hEven; omega
  have hSmall (m : ℕ) (hm : Q.card = m) (D : Finset V) (hD : D ∈ Q) :
      k D ≤ m - 1 := by
    have hRest := sum_le_sum (s := Q.erase D) (fun B hb => show 1 ≤ k B from
      hPos B (mem_of_mem_erase hb))
    have hEq := sum_erase_add Q k hD
    rw [sum_const_nat (fun _ _ => rfl),Nat.mul_one,card_erase_of_mem hD] at hRest
    omega
  by_cases hBoth : rx = 1 ∧ rw' = 1 ∧ e = 0
  · have hx5 : (nb J S x).card = 5 := by omega
    have hw5 : (nb J S w).card = 5 := by omega
    have hJxw : ¬ J.Adj x w := by
      intro hh
      have he : e = 1 := if_pos hh
      omega
    have hGxw : ¬ G.Adj x w := fun hh =>
      hJxw (mem_nb.mp ((hRel x hx hx5).2.symm ▸ mem_nb.mpr ⟨hS hw,hh⟩)).2
    have hSupp : nb G s.right x ≠ nb G s.right w := fun he => hGxw
      (l311_adj_of_shared hG hs hJ hJG hS hx (hS hw) hNe (hRel x hx hx5).1 (hRel w hw hw5).1 he)
    have hNo {v : V} (hv : v ∈ T) (hxv : G.Adj x v) (hwv : G.Adj w v) : False := by
      obtain ⟨D,hD,hvD⟩ := mem_covered.mp (l71_parts_cover hTC hFull hv)
      have hVR := l71_common_releasable hG hs hJ hJG hS hx hw hNe hC.1 hP
        (mem_filter.mp hD).1 (hTS hv) hvD hxv hwv
      exact hSupp ((hShare x v (hS hx) (hS (hTS hv)) (hRel x hx hx5).1 hVR hxv).trans
        (hShare w v (hS hw) (hS (hTS hv)) (hRel w hw hw5).1 hVR hwv).symm)
    have hTwo : Disjoint (nb J T x) (nb J T w) := disjoint_left.mpr fun v hv hw =>
      hNo (mem_nb.mp hv).1 (hJG (mem_nb.mp hv).2) (hJG (mem_nb.mp hw).2)
    rw [card_union_of_disjoint hTwo] at hUnionSub
    have hm : Q.card = 3 := by omega
    have hh : H.card = 4 := by omega
    have hFullPart (D : Finset V) (hD : D ∈ Q) : (T ∩ D).card = 4 := by
      have hUp := (card_le_card (inter_subset_right : T ∩ D ⊆ D)).trans
        (hP.blocks D (mem_filter.mp hD).1).2.le
      have hLo := card_pos.mpr (mem_filter.mp hD).2
      have hL := l71_local_count hJ inter_subset_left rfl hUp
      change (T ∩ D).card * (4 - (T ∩ D).card) ≤
        k D + ((T ∩ D).filter (fun v => J.Adj v x ∧ J.Adj v w)).card at hL
      have hZero : (T ∩ D).filter (fun v => J.Adj v x ∧ J.Adj v w) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hv,hvx,hvw⟩ := mem_filter.mp hv
        exact hNo (mem_inter.mp hv).1 (hJG hvx.symm) (hJG hvw.symm)
      rw [hZero,card_empty,add_zero] at hL
      have hK := hSmall 3 hm D hD
      by_contra hn
      have hCases : (T ∩ D).card = 1 ∨ (T ∩ D).card = 2 ∨ (T ∩ D).card = 3 := by omega
      rcases hCases with he | he | he <;> rw [he] at hL <;> norm_num at hL <;> omega
    have hEq : Q.biUnion (fun D => T ∩ D) = T := by
      ext v
      constructor
      · intro hv
        obtain ⟨D,_,hvD⟩ := mem_biUnion.mp hv
        exact (mem_inter.mp hvD).1
      · intro hv
        obtain ⟨D,hD,hvD⟩ := mem_covered.mp (l71_parts_cover hTC hFull hv)
        exact mem_biUnion.mpr ⟨D,hD,mem_inter.mpr ⟨hv,hvD⟩⟩
    have hCard : (Q.biUnion (fun D => T ∩ D)).card = 4 * Q.card := by
      rw [card_biUnion, sum_congr rfl hFullPart]
      · simp [Nat.mul_comm]
      · intro D hD E hE hn
        exact (hP.disjoint D (mem_filter.mp hD).1 E (mem_filter.mp hE).1 hn).mono
          inter_subset_right inter_subset_right
    rw [hEq] at hCard
    omega
  · have hm : Q.card = 2 := by omega
    have hh : H.card = 4 := by omega
    have hAtMost (D : Finset V) (hD : D ∈ Q) : k D ≤ 1 := hSmall 2 hm D hD
    have hY (v : V) (hv : v ∈ HT) (hSup : nb G s.right v = nb G s.right x) :
        v ∈ nb G C y := by
      exact mem_nb.mpr ⟨hTC (mem_filter.mp hv).1,(mem_nb.mp (hSup.symm ▸ hyQ)).2.symm⟩
    have hEndpoint (v : V) (hv : v ∈ HT) (h4 : (nb J T v).card ≤ 4) :
        J.Adj v x ∨ J.Adj v w := by
      by_contra hn
      push Not at hn
      have heq := l71_erase_pair (J := J) hx hw hNe hn.1
      simp only [hn.2,if_false,add_zero] at heq
      have h5 := (mem_filter.mp hv).2
      change (nb J S v).card = (nb J T v).card at heq
      omega
    by_cases hr : rx = 1 ∧ rw' = 1
    · have he : e = 1 := by omega
      have hx5 : (nb J S x).card = 5 := by omega
      have hw5 : (nb J S w).card = 5 := by omega
      have hxw : J.Adj x w := by
        by_contra hn
        have : e = 0 := if_neg hn
        omega
      have hEq := hShare w x (hS hw) (hS hx) (hRel w hw hw5).1 (hRel x hx hx5).1 (hJG hxw.symm)
      have hCard : 2 ≤ HT.card := by omega
      have hSub : HT ⊆ nb G C y := by
        intro v hv
        obtain ⟨hvT,hv5⟩ := mem_filter.mp hv
        obtain ⟨D,hD,hvD⟩ := mem_covered.mp (l71_parts_cover hTC hFull hvT)
        have hIn : v ∈ T ∩ D := mem_inter.mpr ⟨hvT,hvD⟩
        have hI := nb_split (G := J) (T ∩ D) T inter_subset_left v
        have hLocal := l71_neighbor_cut (J := J) hIn
        change _ ≤ k D at hLocal
        have hNb : nb J (T ∩ D) v ⊆ (T ∩ D).erase v := fun _ h =>
          mem_erase.mpr ⟨(mem_nb.mp h).2.ne.symm,(mem_nb.mp h).1⟩
        have hCard := card_le_card hNb
        rw [card_erase_of_mem hIn] at hCard
        have hD4 := (card_le_card (inter_subset_right : T ∩ D ⊆ D)).trans
          (hP.blocks D (mem_filter.mp hD).1).2.le
        have hkD := hAtMost D hD
        have hR := (hRel v (hTS hvT) hv5).1
        apply hY v hv
        rcases hEndpoint v hv (by omega) with hadj | hadj
        · exact hShare v x (hS (hTS hvT)) (hS hx) hR (hRel x hx hx5).1 (hJG hadj)
        · exact (hShare v w (hS (hTS hvT)) (hS hw) hR (hRel w hw hw5).1 (hJG hadj)).trans hEq
      have := card_le_card hSub
      omega
    · have hr1 : rx + rw' = 1 := by omega
      have hHT : HT.card = 3 := by omega
      have hUnion : HT ⊆ (HT ∩ A) ∪ (HT ∩ B) := by
        intro v hv
        obtain ⟨D,hD,hvD⟩ := mem_covered.mp (l71_parts_cover hTC hFull (mem_filter.mp hv).1)
        have hQ : Q = {A,B} := by
          apply (eq_of_subset_of_card_le ?_ (by simp [hm,hAB])).symm
          intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact hA
          · exact (mem_singleton.mp hz).symm ▸ hB
        change D ∈ Q at hD
        rw [hQ] at hD
        rcases mem_insert.mp hD with rfl | hD
        · exact mem_union_left _ (mem_inter.mpr ⟨hv,hvD⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨hv,(mem_singleton.mp hD) ▸ hvD⟩)
      have hPair : ∃ D ∈ Q, 2 ≤ (HT ∩ D).card := by
        by_contra hn
        push Not at hn
        have hg := (card_le_card hUnion).trans (card_union_le _ _)
        have ha := hn A hA
        have hb := hn B hB
        omega
      obtain ⟨D,hD,hTwo⟩ := hPair
      obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < (HT ∩ D).card by omega)
      have haT := (mem_filter.mp (mem_inter.mp ha).1).1
      have hbT := (mem_filter.mp (mem_inter.mp hb).1).1
      have ha5 := (mem_filter.mp (mem_inter.mp ha).1).2
      have hb5 := (mem_filter.mp (mem_inter.mp hb).1).2
      have haR := (hRel a (hTS haT) ha5).1
      have hbR := (hRel b (hTS hbT) hb5).1
      have hABsup := hShare a b (hS (hTS haT)) (hS (hTS hbT)) haR hbR
        ((hP.blocks D (mem_filter.mp hD).1).1 a (mem_inter.mp ha).2 b (mem_inter.mp hb).2 hab)
      have hHit (v : V) (hv : v ∈ HT ∩ D) (hMiss : ¬ (J.Adj v x ∧ J.Adj v w)) :
          ∃ u ∈ T \ (T ∩ D), J.Adj v u := by
        by_contra hn
        push Not at hn
        have hN : nb J T v ⊆ (T ∩ D).erase v := by
          intro u hu
          obtain ⟨hu,hadj⟩ := mem_nb.mp hu
          refine mem_erase.mpr ⟨hadj.ne.symm,?_⟩
          by_contra h
          exact hn u (mem_sdiff.mpr ⟨hu,h⟩) hadj
        have hIn : v ∈ T ∩ D := mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hv).1).1,(mem_inter.mp hv).2⟩
        have hCard := card_le_card hN
        rw [card_erase_of_mem hIn] at hCard
        have hD4 := (card_le_card (inter_subset_right : T ∩ D ⊆ D)).trans
          (hP.blocks D (mem_filter.mp hD).1).2.le
        have h5 := (mem_filter.mp (mem_inter.mp hv).1).2
        by_cases hxv : J.Adj v x
        · have hnv : ¬ J.Adj v w := fun hh => hMiss ⟨hxv,hh⟩
          have hNb := l71_erase_pair (J := J) hw hx hNe.symm hnv
          rw [erase_right_comm] at hNb
          change (nb J S v).card = (nb J T v).card + (if J.Adj v x then 1 else 0) at hNb
          simp only [hxv,if_true] at hNb
          omega
        · have hNb := l71_erase_pair (J := J) hx hw hNe hxv
          change (nb J S v).card = (nb J T v).card + (if J.Adj v w then 1 else 0) at hNb
          split at hNb <;> omega
      have hBothAdj (v : V) (hv : v ∈ HT ∩ D) (hAdj : J.Adj v x ∧ J.Adj v w) :
          nb G s.right v = nb G s.right x :=
        hShare v x (hS (hTS (mem_filter.mp (mem_inter.mp hv).1).1)) (hS hx)
          (hRel v (hTS (mem_filter.mp (mem_inter.mp hv).1).1) (mem_filter.mp (mem_inter.mp hv).1).2).1
          hd.releasable (hJG hAdj.1)
      have hOne : (J.Adj a x ∧ J.Adj a w) ∨ (J.Adj b x ∧ J.Adj b w) := by
        by_contra hn
        push Not at hn
        obtain ⟨u,hu,hau⟩ := hHit a ha (fun h => hn.1 h.1 h.2)
        obtain ⟨v,hv,hbv⟩ := hHit b hb (fun h => hn.2 h.1 h.2)
        have hAu : s(a,u) ∈ cutEdges J T (T ∩ D) := mem_cutEdges.mpr
          ⟨hau,⟨haT,(mem_sdiff.mp hu).1⟩,Or.inl ⟨mem_inter.mpr ⟨haT,(mem_inter.mp ha).2⟩,(mem_sdiff.mp hu).2⟩⟩
        have hBv : s(b,v) ∈ cutEdges J T (T ∩ D) := mem_cutEdges.mpr
          ⟨hbv,⟨hbT,(mem_sdiff.mp hv).1⟩,Or.inl ⟨mem_inter.mpr ⟨hbT,(mem_inter.mp hb).2⟩,(mem_sdiff.mp hv).2⟩⟩
        have hEq := card_le_one.mp (hAtMost D hD) _ hAu _ hBv
        rcases Sym2.eq_iff.mp hEq with h | h
        · exact hab h.1
        · exact (mem_sdiff.mp hv).2 (h.1 ▸ mem_inter.mpr ⟨haT,(mem_inter.mp ha).2⟩)
      have hAsup : nb G s.right a = nb G s.right x := hOne.elim (hBothAdj a ha)
        (fun h => hABsup.trans (hBothAdj b hb h))
      exact hab (card_le_one.mp hyC _ (hY a (mem_inter.mp ha).1 hAsup) _
        (hY b (mem_inter.mp hb).1 (hABsup.symm.trans hAsup)))



theorem l71 (h1 : DensityH1) (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x)
    (hw : w ∈ s.left.erase x) (hShare : s.SharesSupport)
    {S C : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hC : TreeComponent G ((s.left.erase x).erase w) C)
    (hyC : (nb G C y).card ≤ 1) (hMeet : (C ∩ S).Nonempty) :
    ∃ E D, Detachable J S x w E D ∧ C ∩ S = D := by
  classical
  let T := (S.erase x).erase w
  have hMeet' : (S ∩ C).Nonempty := by rwa [inter_comm]
  obtain ⟨hx,hwS⟩ := l71_endpoints_mem hG hs hJ hJG hS hC hMeet'
  have hne := (mem_erase.mp hw).1.symm
  have hT : T.Nonempty := by
    obtain ⟨v,hv⟩ := hMeet
    have hV := hC.1 (mem_inter.mp hv).1
    exact ⟨v,mem_erase.mpr ⟨(mem_erase.mp hV).1,
      mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hV)).1,(mem_inter.mp hv).2⟩⟩⟩
  by_cases hConn : ConnectedOn J T
  · exact (l71_connected h1 hG hs hd hyQ hShare hJ hJG hS hx hwS hne hC hyC hMeet hConn).elim
  · have hspl : ∃ E ⊆ T, E.Nonempty ∧ E ≠ T ∧ Anticomplete J E (T \ E) := by
      by_contra hn
      push Not at hn
      exact hConn ⟨hT,hn⟩
    obtain ⟨E,hET,hE,hEn,hAnti⟩ := hspl
    let D := T \ E
    have hD : D.Nonempty := by
      obtain ⟨a,ha,hn⟩ := not_subset.mp (fun h => hEn (hET.antisymm h))
      exact ⟨a,mem_sdiff.mpr ⟨ha,hn⟩⟩
    have hSep : PairSeparation J S x w E D :=
      (BK.PairSeparation.mk (hne) (hx) (hwS) (hE) (hD) (union_sdiff_of_subset hET) (disjoint_sdiff) (hAnti))
    have hDeg : ∀ v ∈ S, (nb J S v).card ≤ 5 := fun v hv =>
      (s.critical_degrees hG hs hJ hJG hS hv).2.2.2.1
    have hY : T ⊆ (s.left.erase x).erase w := erase_subset_erase _ (erase_subset_erase _ hS)
    have hCS : C ∩ S ⊆ T := by
      intro v hv
      have hV := hC.1 (mem_inter.mp hv).1
      exact mem_erase.mpr ⟨(mem_erase.mp hV).1,
        mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hV)).1,(mem_inter.mp hv).2⟩⟩
    have hCommon := (card_le_card (l71_common_neighbors hG hs hd hyQ hw hShare hJ hJG hS hC)).trans hyC
    rcases (hSep.l310_relations hJ).2 with ⟨heq,hneq⟩ | ⟨heq,hneq⟩
    · exact ⟨E,D,l71_separated h1 hJ hJG hDeg hSep heq hneq hY hCS hC hMeet hCommon⟩
    · exact ⟨D,E,l71_separated h1 hJ hJG hDeg (l71_flip_shores hSep) heq hneq hY hCS hC hMeet hCommon⟩

/-- Lemma 7.2. A trial brings no new contact to a critical subgraph. -/
theorem l72 (h1 : DensityH1) (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y w : V} (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hw : w ∈ S.erase x) (hsShare : s.SharesSupport) (htShare : t.SharesSupport)
    (hyw : G.Adj y w) : G.Adj x w := by
  apply l72_of_tree_exclusion hG hs hd hyQ hJ hJG hS hw htShare _ hyw
  intro C hC hyC hMeet
  have hw' : w ∈ s.left.erase x := mem_erase.mpr ⟨(mem_erase.mp hw).1,hS (mem_of_mem_erase hw)⟩
  obtain ⟨E,D,hD,_⟩ := l71 h1 hG hs hd hyQ hw' hsShare hJ hJG hS hC hyC hMeet
  have hdeg : ∀ v ∈ S, (nb J S v).card ≤ 5 := fun _ hv =>
    (s.critical_degrees hG hs hJ hJG hS hv).2.2.2.1
  have hColor := hD.color_relations hJ
  exact ((BK.Detachable.sep hD).l310_degrees hJ hdeg hColor.1 hColor.2).2.2.2.2.2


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



lemma l74_fixed_of_exchange (hG : Host G) {s t : State G} (hs : s.Primary)
    {x y : V} (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x)
    (ho : ordinary G t.left = insert y ((ordinary G s.left).erase x))
    (hr : t.releasables = insert y (s.releasables.erase x)) :
    t.fixed = s.fixed := by
  have hx := State.mem_releasables.mpr ⟨hd.occupied,hd.releasable⟩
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



@[simp] lemma State.mem_group {s : State G} {Q : Finset V} {v : V} :
    v ∈ s.group Q ↔ v ∈ s.releasables ∧ nb G s.right v = Q := by
  classical
  exact mem_filter



lemma group_carriers_disjoint (hG : Host G) {s : State G} (hs : s.Primary)
    {P Q : Finset V} (hNe : P ≠ Q)
    (hP : (s.group P).Nonempty) (hQ : (s.group Q).Nonempty) :
    Disjoint (s.groupCarrier P) (s.groupCarrier Q) := by
  obtain ⟨x,hx⟩ := hP
  obtain ⟨y,hy⟩ := hQ
  have left {R : Finset V} : s.group R ⊆ s.left :=
    fun _ h => (State.mem_releasables.mp (State.mem_group.mp h).1).1
  have hp := State.mem_group.mp hx
  have hq := State.mem_group.mp hy
  have hxR := State.mem_releasables.mp hp.1
  have hyR := State.mem_releasables.mp hq.1
  have hd : Disjoint P Q := by
    rw [← hp.2, ← hq.2]
    exact (releasable_support_disjoint hG hs hxR.1 hyR.1 hxR.2 hyR.2).resolve_left
      (fun h => hNe (hp.2.symm.trans (h.trans hq.2)))
  have hPR : P ⊆ s.right := hp.2 ▸ nb_sub _ _
  have hQR : Q ⊆ s.right := hq.2 ▸ nb_sub _ _
  apply disjoint_left.mpr
  intro v hvP hvQ
  rcases mem_union.mp hvP with hvP | hvP <;> rcases mem_union.mp hvQ with hvQ | hvQ
  · exact hNe ((State.mem_group.mp hvP).2.symm.trans (State.mem_group.mp hvQ).2)
  · exact disjoint_left.mp s.sepSides (left hvP) (hQR hvQ)
  · exact disjoint_left.mp s.sepSides (left hvQ) (hPR hvP)
  · exact disjoint_left.mp hd hvP hvQ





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
    obtain ⟨hvL,hvR⟩ := State.mem_releasables.mp hvR
    have ht := (l73_trial_contacts hG hs hd hyQ hJ hJG hS hx hShare
      (mem_erase.mpr ⟨hvne,hvL⟩) hvR).2.2.2
    by_cases he : nb G s.right v = Q
    · rw [ht,if_pos he,if_pos he,he]
    · rw [ht,if_neg he,if_neg he]
  have hGroup : t.group Q' = insert y ((s.group Q).erase x) := by
    ext v
    simp only [State.mem_group,hRel,mem_insert,mem_erase]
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
    simp only [State.mem_group,hRel,mem_insert,mem_erase]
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
    have hx : x ∈ s.group Q := State.mem_group.mpr
      ⟨State.mem_releasables.mpr ⟨hd.occupied,hd.releasable⟩,rfl⟩
    change insert y ((s.group Q).erase x) ∪ insert x (Q.erase y) = s.group Q ∪ Q
    rw [insert_union,union_insert,insert_comm,← union_insert,insert_erase hyQ,← insert_union,insert_erase hx]



lemma witness_contains_fixed_neighbor (hG : Host G) {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {v u : V} (hv : v ∈ S) (hf : v ∈ s.fixed) (hu : u ∈ ordinary G s.left) (hvu : G.Adj v u) :
    u ∈ S := by
  obtain ⟨hvO,hvR⟩ := mem_sdiff.mp hf
  have hN := (s.critical_degrees hG hs hJ hJG hS hv).2.2.2.2.2
    (fun hr => hvR (State.mem_releasables.mpr ⟨(mem_sdiff.mp hvO).1,hr⟩))
  exact (mem_nb.mp (hN.symm ▸ mem_nb.mpr ⟨hu,hvu⟩)).1


lemma witness_misses_at_most_one (hG : Host G) {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {v : V} (hv : v ∈ S) (hr : s.ReleasableLeft v) :
    (nb G (ordinary G s.left) v \ S).card ≤ 1 := by
  have hOrd := hJ.subset_ordinary hJG hS
  let N := nb G (ordinary G s.left) v
  have hRel := releasable_support hG hs (hS hv) hr
  have h5 : N.card = 5 := by
    change (nb G (ordinary G s.left) v).card = 5
    rw [← hRel.2.1]
    exact hRel.2.2.1
  have hSub : nb J S v ⊆ N ∩ S := by
    intro u hu
    obtain ⟨hu,hadj⟩ := mem_nb.mp hu
    exact mem_inter.mpr ⟨mem_nb.mpr ⟨hOrd hu,hJG hadj⟩,hu⟩
  have hCard := card_le_card hSub
  have hMin := hJ.min_degree hv
  have hEq : N \ (N ∩ S) = N \ S := by ext u; simp only [mem_sdiff,mem_inter]; tauto
  have h := card_sdiff_add_card_eq_card (inter_subset_left : N ∩ S ⊆ N)
  rw [hEq,h5] at h
  change (N \ S).card ≤ 1
  omega


section MoveReach

variable {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    (H : Bool → Finset V) (root base : State G)


lemma mem_usableGroups {s : State G} {U : Finset V} :
    U ∈ I.usableGroups H root base s ↔ ∃ a t x y, I.MoveReach H root base s a ∧
      I.DirectedMove H root base a t x y ∧ U = a.groupCarrier (nb G a.right x) := by
  classical
  exact mem_filter.trans (by simp only [mem_univ,true_and])


end MoveReach

end BK

namespace BK

variable [HasOreCatalog]
open Finset State

variable {V : Type} [Fintype V] [DecidableEq V]
  {G J : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel J.Adj]

lemma l77_reverse_excludes (h1 : DensityH1) (hG : Host G)
    {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {root base s a : State G} (hGeom : I.FullSupportGeometry H root base)
    (hs : FullMarkedState F H M root base s) (hA : FullMarkedState F H M root base a)
    {x y u : V} (hx : x ∈ s.left) (hxFree : s.FreeLeft x) (hxRel : s.ReleasableLeft x)
    (hy : y ∈ a.left) (hyFree : a.FreeLeft y) (hyRel : a.ReleasableLeft y)
    (hxQ : x ∈ nb G a.right y) (hClass : a.supportClass y = s.supportClass x)
    (hxu : G.Adj x u) (hyu : ¬ G.Adj y u) (huy : u ≠ y) {S : Finset V}
    (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ a.left) : u ∉ S := by
  intro hu
  have hxP := F.potential_mem_balanceChoices hG ha hTips hs.1 hs.2.2.1 hs.2.2.2.1
    hs.2.2.2.2.2 false hx hxFree hxRel
  change x ∈ F.balanceChoices H M (true,s.supportClass x) at hxP
  have hChoice : x ∈ a.side true ∩ F.balanceChoices H M (true,a.supportClass y) :=
    mem_inter.mpr ⟨(mem_nb.mp hxQ).1,hClass.symm ▸ hxP⟩
  obtain ⟨r,hr,hd,_⟩ := I.l56_choice_preserves_balance hG ha hTips hA false hy hyFree hyRel hChoice
  change a.DirectReplacement r y x at hd
  exact hyu (l72 h1 hG (F.primary a hA.1) hd hxQ hJ hJG hS (mem_erase.mpr ⟨huy,hu⟩)
    (hGeom.1 a hA false) (hGeom.1 r hr false) hxu)



lemma l77_exclusion_step (hG : Host G) {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {u : V} (hu : u ∈ ordinary G s.left)
    (h : (u ∈ s.fixed ∧ ∃ a ∈ ordinary G s.left, a ∉ S ∧ G.Adj u a) ∨
      ∃ a ∈ ordinary G s.left, ∃ b ∈ ordinary G s.left,
        a ≠ b ∧ a ∉ S ∧ b ∉ S ∧ G.Adj u a ∧ G.Adj u b) : u ∉ S := by
  intro huS
  have fixed (hf : u ∈ s.fixed) (hN : ∃ a ∈ ordinary G s.left, a ∉ S ∧ G.Adj u a) : False := by
    obtain ⟨a,ha,haS,hua⟩ := hN
    exact haS (witness_contains_fixed_neighbor hG hs hJ hJG hS huS hf ha hua)
  rcases h with ⟨hf,hN⟩ | ⟨a,ha,b,hb,hab,haS,hbS,hua,hub⟩
  · exact fixed hf hN
  by_cases hRel : u ∈ s.releasables
  · have hSub : {a,b} ⊆ nb G (ordinary G s.left) u \ S := by
      simp [insert_subset_iff,mem_nb,ha,hb,haS,hbS,hua,hub]
    have hCard := card_le_card hSub
    rw [card_pair hab] at hCard
    have := witness_misses_at_most_one hG hs hJ hJG hS huS (State.mem_releasables.mp hRel).2
    omega
  · exact fixed (mem_sdiff.mpr ⟨hu,hRel⟩) ⟨a,ha,haS,hua⟩



lemma ExclusionClosure.excludes (hG : Host G) {s : State G} (hs : s.Primary)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {fixed domain : Finset V} {seed u : V} (hDom : domain ⊆ ordinary G s.left)
    (hFixed : fixed ⊆ s.fixed) (hSeed : seed ∉ S)
    (h : ExclusionClosure G fixed domain seed u) : u ∉ S := by
  have hMem {v : V} (hv : ExclusionClosure G fixed domain seed v) : v ∈ domain := by
    cases hv with
    | seed_mem hm | fixed_step hm | two_step hm => exact hm
  induction h with
  | seed_mem => exact hSeed
  | fixed_step hu hf ha hPrev ih =>
    exact l77_exclusion_step hG hs hJ hJG hS (hDom hu)
      (Or.inl ⟨hFixed hf,_,hDom (hMem hPrev),ih,ha⟩)
  | two_step hu hab ha hb hPrev hPrev' ih ih' =>
    exact l77_exclusion_step hG hs hJ hJG hS (hDom hu)
      (Or.inr ⟨_,hDom (hMem hPrev),_,hDom (hMem hPrev'),hab,ih,ih',ha,hb⟩)



lemma l77_no_return_of_closure (direct : BKMovePremises.DirectedPreservation G) (h1 : DensityH1) (hG : Host G)
    {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {root base s t : State G} (hAd : I.Admissible H root)
    (hGeom : I.FullSupportGeometry H root base)
    {x y b u : V} (hm : I.DirectedMove H root base s t x y)
    (hxFree : s.FreeLeft x) (hyFree : t.FreeLeft y)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hxS : x ∈ S) (hbS : b ∈ S.erase x) (hbR : b ∈ s.group (nb G s.right x))
    (hxu : G.Adj x u) (hyu : ¬ G.Adj y u) (huy : u ≠ y)
    (hClosure : ∀ v ∈ S.erase x, ExclusionClosure G s.fixed (S.erase x) u v) :
    s.groupCarrier (nb G s.right x) ∉ I.usableGroups H root base t := by
  classical
  have hmCopy := hm
  obtain ⟨hs,ht,hd,hyQ,_,_⟩ := hm
  have hsF := hs.1.1.1
  have htF := ht.1
  have hsP := F.primary s hsF.1
  have hsShare := hGeom.1 s hsF false
  let Q := nb G s.right x
  let Q' := insert x (Q.erase y)
  let A := S.erase x
  let U := s.groupCarrier Q
  obtain ⟨htOpt,htOrd,htRel,_⟩ := direct h1 hG I ha hTips hAd hGeom hmCopy
  have htFixed := l74_fixed_of_exchange hG hsP hd hyQ htOrd htRel
  obtain ⟨htGroup,_,htCarrier⟩ :=
    groups_after_move hG hsP hd hyQ hsShare hJ hJG hS hxS htRel
  have hyT : y ∈ t.group Q' := htGroup.symm ▸ mem_insert_self _ _
  have hbT : b ∈ t.group Q' := htGroup.symm ▸ mem_insert_of_mem
    (mem_erase.mpr ⟨(mem_erase.mp hbS).1,hbR⟩)
  obtain ⟨hyTL,hyTR⟩ := State.mem_releasables.mp (State.mem_group.mp hyT).1
  have hySole := F.free_sole_required hG htF.1 htF.2.2.2.2.2 hyTL hyFree hyTR
  have hEq : insert y Q' = insert x Q := by
    change insert y (insert x (Q.erase y)) = insert x Q
    rw [insert_comm, insert_erase hyQ]
  let Stable (a : State G) : Prop :=
    I.OptimalState H root base a ∧ A ⊆ ordinary G a.left ∧ a.fixed = s.fixed ∧
    y ∈ a.group Q' ∧ b ∈ a.group Q' ∧ a.groupCarrier Q' = U
  have hStart : Stable t := by
    refine ⟨htOpt,?_,htFixed,hyT,hbT,htCarrier⟩
    intro v hv
    rw [htOrd]
    exact mem_insert_of_mem (mem_erase.mpr
      ⟨(mem_erase.mp hv).1,hJ.subset_ordinary hJG hS (mem_of_mem_erase hv)⟩)
  have hStep {a r : State G} {v z : V} (hA : Stable a)
      (hMove : I.DirectedMove H root base a r v z) :
      Stable r ∧ a.groupCarrier (nb G a.right v) ≠ U := by
    obtain ⟨hOpt,hOrd,hFixed,hyA,hbA,hU⟩ := hA
    have hAF := hOpt.1.1.1
    have hAP := F.primary a hAF.1
    have hShare := hGeom.1 a hAF false
    have hMoveCopy := hMove
    obtain ⟨_,_,hD,hzQ,⟨K,dK,B,hK,hKG,hBL,hvB,hv5,_⟩,_⟩ := hMove
    let _ : DecidableRel K.Adj := dK
    obtain ⟨hyAr,hyQ'⟩ := State.mem_group.mp hyA
    obtain ⟨hyAL,hyAR⟩ := State.mem_releasables.mp hyAr
    have hxQ : x ∈ nb G a.right y := hyQ'.symm ▸ mem_insert_self _ _
    have hyFree' : a.FreeLeft y := by
      have hInv := F.sole_required_invariant htF.1 hAF.1 hySole
      intro C hC hN hyC
      have h := hInv.2.2 (false,C) ⟨hC,hN⟩ hyC
      exact Bool.noConfusion (congrArg Prod.fst h)
    have hClass : a.supportClass y = s.supportClass x := by
      unfold State.supportClass
      rw [hyQ',hEq]
    have huB := l77_reverse_excludes h1 hG I ha hTips hGeom hsF hAF
      hd.occupied hxFree hd.releasable hyAL hyFree' hyAR hxQ hClass hxu hyu huy hK hKG hBL
    have hNone (w : V) (hw : w ∈ A) : w ∉ B :=
      (hClosure w hw).excludes hG hAP hK hKG hBL hOrd (by rw [hFixed]) huB
    have hvA : v ∉ A := fun h => hNone v h hvB
    have hDiff : Q' ≠ nb G a.right v := by
      intro hEq'
      obtain ⟨hbRel,hbQ⟩ := State.mem_group.mp hbA
      obtain ⟨hbL,hbR⟩ := State.mem_releasables.mp hbRel
      have hGroup := (State.l311 hG hAP hK hKG hBL hvB hD.releasable).2.2
        ⟨v,mem_inter.mpr ⟨mem_filter.mpr ⟨hD.occupied,hD.releasable,rfl⟩,hvB⟩,hv5⟩
      exact hNone b hbS (hGroup (mem_filter.mpr ⟨hbL,hbR,hbQ.trans hEq'⟩))
    obtain ⟨hrOpt,hrOrd,hrRel,_⟩ := direct h1 hG I ha hTips hAd hGeom hMoveCopy
    have hrFixed := l74_fixed_of_exchange hG hAP hD hzQ hrOrd hrRel
    have hStay := (groups_after_move hG hAP hD hzQ hShare hK hKG hBL hvB hrRel).2.1
      Q' (hyQ' ▸ nb_sub _ _) hDiff
    have hCarrierNe : a.groupCarrier (nb G a.right v) ≠ U := by
      intro he
      have hv : v ∈ a.groupCarrier (nb G a.right v) :=
        mem_union_left _ (State.mem_group.mpr ⟨State.mem_releasables.mpr
          ⟨hD.occupied,hD.releasable⟩,rfl⟩)
      have hDisj := group_carriers_disjoint hG hAP hDiff ⟨y,hyA⟩
        ⟨v,State.mem_group.mpr ⟨State.mem_releasables.mpr ⟨hD.occupied,hD.releasable⟩,rfl⟩⟩
      exact disjoint_left.mp hDisj (hU.symm ▸ he ▸ hv) hv
    refine ⟨⟨hrOpt,?_,hrFixed.trans hFixed,hStay.symm ▸ hyA,hStay.symm ▸ hbA,?_⟩,hCarrierNe⟩
    · intro w hw
      rw [hrOrd]
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun he => hvA (he ▸ hw),hOrd hw⟩)
    · unfold State.groupCarrier at hU ⊢
      rw [hStay,hU]
  have hAll {a : State G} (hReach : I.MoveReach H root base t a) : Stable a := by
    induction hReach with
    | refl => exact hStart
    | tail _ hStep' ih =>
      obtain ⟨v,z,hm'⟩ := hStep'
      exact (hStep ih hm').1
  intro h
  obtain ⟨a,r,v,z,hReach,hMove,hId⟩ := (mem_usableGroups I H root base).mp h
  exact (hStep (hAll hReach) hMove).2 hId.symm


namespace OreForm

variable {o : OreForm} {S : Finset V}

end OreForm

namespace OreForm

end OreForm

namespace OreForm

variable {o : OreForm} {S : Finset V}

end OreForm

namespace OreForm
variable {o : OreForm} {S : Finset V}

end OreForm

namespace OreForm

variable {o : OreForm}

end OreForm

namespace OreForm

end OreForm

namespace OreForm

end OreForm

end BK

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R2.H1 := by
  intro V _ _ G _ _ direct
  exact BK.l77_no_return_of_closure direct
