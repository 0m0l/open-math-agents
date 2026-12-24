import OMAReductions.R_mo_514705_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Roberts-Simpson structural lower bound on minimal point-separating odd-cardinality
union-closed counterexamples (mo-514705.R1.H2.R1.H1.R1.H2).
-/

namespace OMA.P_mo_514705_R1_H2_R1_H1_R1_H2

open Finset

private def freq {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (i : α) : ℕ :=
  (F.filter (i ∈ ·)).card

private lemma unionMember {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (hc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) (B : Finset (Finset α)) (hsub : B ⊆ F)
    (hne : B.Nonempty) : B.biUnion id ∈ F := by
  classical
  induction B using Finset.induction_on with
  | empty => simp at hne
  | @insert X B _ ih =>
    have hx : X ∈ F := hsub (mem_insert_self X B)
    by_cases hBne : B.Nonempty
    · rw [biUnion_insert]
      exact hc X hx (B.biUnion id) (ih (fun _ h => hsub (mem_insert_of_mem h)) hBne)
    · rw [not_nonempty_iff_eq_empty.mp hBne]
      simpa using hx

private lemma basisBelow {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (hc : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) {U : Finset α} (hU : U ∈ F) {x : α} (hx : x ∈ U) :
    ∃ B ∈ F, x ∈ B ∧ B ⊆ U ∧ (∀ V ∈ F.erase B, ∀ W ∈ F.erase B, V ∪ W ∈ F.erase B) := by
  classical
  let K := F.filter (fun B => x ∈ B ∧ B ⊆ U)
  have hK : K.Nonempty := ⟨U, mem_filter.mpr ⟨hU, hx, Subset.refl U⟩⟩
  obtain ⟨B, hB, least⟩ := K.exists_min_image Finset.card hK
  obtain ⟨bF, xb, bu⟩ := mem_filter.mp hB
  refine ⟨B, bF, xb, bu, ?_⟩
  intro V hV W hW
  refine mem_erase.mpr ⟨?_, hc V (mem_erase.mp hV).2 W (mem_erase.mp hW).2⟩
  intro heq
  have proper (T : Finset α) (hT : T ∈ F.erase B) (tB : T ⊆ B) (xt : x ∈ T) : False := by
    have lc := least T (mem_filter.mpr ⟨(mem_erase.mp hT).2, xt, tB.trans bu⟩)
    exact (mem_erase.mp hT).1 (eq_of_subset_of_card_le tB lc)
  rcases mem_union.mp (heq.symm ▸ xb : x ∈ V ∪ W) with xv | xw
  · exact proper V hV (heq ▸ subset_union_left) xv
  · exact proper W hW (heq ▸ subset_union_right) xw

private lemma freqErase {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    {B : Finset α} (hb : B ∈ F) {x : α} (hx : x ∈ B) :
    freq (F.erase B) x = freq F x - 1 := by
  classical
  have h : (F.erase B).filter (x ∈ ·) = (F.filter (x ∈ ·)).erase B := by
    ext A
    simp [and_assoc]
  exact (congrArg Finset.card h).trans (card_erase_of_mem (mem_filter.mpr ⟨hb, hx⟩))

private lemma freqMono {α : Type*} [DecidableEq α] {B F : Finset (Finset α)} (hsub : B ⊆ F)
    (x : α) : freq B x ≤ freq F x :=
  card_le_card (filter_subset_filter _ hsub)

lemma prove_h2 : OMA.R_mo_514705_R1_H2_R1_H1_R1.H2 := by
  classical
  intro m r F hm hempty huniv hc sep count cap heavy minimal
  change ∀ i : Fin m, freq F i ≤ r at cap
  change ∃ i : Fin m, freq F i = r at heavy
  let M (i : Fin m) : Finset (Fin m) := (F.filter (i ∉ ·)).biUnion id
  have avoid (i : Fin m) : i ∉ M i := by
    intro hi
    obtain ⟨X, hX, hix⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hX).2 hix
  have inside (i : Fin m) (X : Finset (Fin m)) (hX : X ∈ F) (hi : i ∉ X) : X ⊆ M i :=
    fun _ hy => mem_biUnion.mpr ⟨X, mem_filter.mpr ⟨hX, hi⟩, hy⟩
  have maximal (i : Fin m) : M i ∈ F := by
    apply unionMember hc _ (filter_subset _ _)
    apply card_pos.mp
    have parts := card_filter_add_card_filter_not (s := F) (p := (i ∈ ·))
    change freq F i + (F.filter (i ∉ ·)).card = F.card at parts
    have := cap i
    omega
  have inj : Function.Injective M := by
    intro i j heq
    apply sep
    ext X
    simp only [mem_filter]
    by_cases hX : X ∈ F
    · simp only [hX, true_and]
      constructor
      · intro hi
        by_contra hj
        exact avoid i (heq.symm ▸ inside j X hX hj hi)
      · intro hj
        by_contra hi
        exact avoid j (heq ▸ inside i X hX hi hj)
    · simp [hX]
  let G := (univ : Finset (Fin m)).image M
  let C : Finset (Finset (Fin m)) := insert univ G
  have gc : G.card = m := by simp [G, card_image_of_injective _ inj]
  have topNot : (univ : Finset (Fin m)) ∉ G := by
    intro h
    obtain ⟨i, _, heq⟩ := mem_image.mp h
    exact avoid i (heq.symm ▸ mem_univ i)
  have subC : C ⊆ F := by
    intro U hU
    rcases mem_insert.mp hU with rfl | h
    · exact huniv
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h
      exact maximal i
  have cb : C.card = m + 1 := by
    change (insert univ G).card = m + 1
    rw [card_insert_of_notMem topNot, gc]
  have enough : 4 ≤ r := by
    have := card_le_card subC
    omega
  have hMne (i : Fin m) : M i ≠ ∅ := by
    have hparts := card_filter_add_card_filter_not (s := F) (p := (i ∈ ·))
    have hci := cap i
    have hgt1 : 1 < (F.filter (i ∉ ·)).card := by
      change freq F i + (F.filter (i ∉ ·)).card = F.card at hparts
      omega
    obtain ⟨X, hX, Y, hY, hXY⟩ := one_lt_card.mp hgt1
    by_cases hX0 : X = ∅
    · have hYne : Y.Nonempty :=
        nonempty_iff_ne_empty.mpr (fun h0 => hXY (hX0.trans h0.symm))
      obtain ⟨a, ha⟩ := hYne
      intro hM0
      have haM : a ∈ M i := mem_biUnion.mpr ⟨Y, hY, ha⟩
      rw [hM0] at haM
      exact notMem_empty a haM
    · obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.mpr hX0
      intro hM0
      have haM : a ∈ M i := mem_biUnion.mpr ⟨X, hX, ha⟩
      rw [hM0] at haM
      exact notMem_empty a haM
  have other (z i : Fin m) (hz : freq F z = r) (diff : z ≠ i) : z ∈ M i := by
    by_contra missing
    have dominated : F.filter (z ∈ ·) ⊆ F.filter (i ∈ ·) := by
      intro X hX
      obtain ⟨hXF, hzX⟩ := mem_filter.mp hX
      refine mem_filter.mpr ⟨hXF, ?_⟩
      by_contra hi
      exact missing (inside i X hXF hi hzX)
    have hequal := eq_of_subset_of_card_le dominated (show freq F i ≤ freq F z by rw [hz]; exact cap i)
    exact diff (sep hequal)
  have cannotErase (i : Fin m) : ¬ (∀ X ∈ F.erase (M i), ∀ Y ∈ F.erase (M i), X ∪ Y ∈ F.erase (M i)) := by
    intro eraseClosed
    let E := F.erase (M i)
    have Ecard : E.card = 2 * r := by
      change (F.erase (M i)).card = 2 * r
      rw [card_erase_of_mem (maximal i), count]
      omega
    have Esub : E ⊆ F := erase_subset _ _
    have Eproper : E.card < F.card := by omega
    have Eempty : ∅ ∈ E := mem_erase.mpr ⟨(hMne i).symm, hempty⟩
    by_cases hi : freq F i = r
    · obtain ⟨B, bF, ib, _, bc⟩ := basisBelow hc huniv (mem_univ i)
      have diff : B ≠ M i := fun heq => avoid i (heq ▸ ib)
      have bE : B ∈ E := mem_erase.mpr ⟨diff, bF⟩
      have bne0 : B ≠ ∅ := fun h0 => notMem_empty i (h0 ▸ ib)
      let V := E.erase B
      have vc : ∀ X ∈ V, ∀ Y ∈ V, X ∪ Y ∈ V := by
        intro X hx Y hy
        obtain ⟨nx, hxE⟩ := mem_erase.mp hx
        obtain ⟨ny, hyE⟩ := mem_erase.mp hy
        have v1 := eraseClosed X hxE Y hyE
        have v2 := bc X (mem_erase.mpr ⟨nx, Esub hxE⟩) Y (mem_erase.mpr ⟨ny, Esub hyE⟩)
        exact mem_erase.mpr ⟨(mem_erase.mp v2).1, v1⟩
      have vcard : V.card = 2 * r - 1 := by
        change (E.erase B).card = 2 * r - 1
        rw [card_erase_of_mem bE, Ecard]
      have vempty : ∅ ∈ V := mem_erase.mpr ⟨bne0.symm, Eempty⟩
      have vnt : V ≠ {∅} := by
        intro heq
        have : V.card = 1 := by rw [heq, card_singleton]
        omega
      obtain ⟨z, hz⟩ := minimal V ((erase_subset B E).trans Esub) (by omega) vempty vnt vc
      change V.card ≤ 2 * freq V z at hz
      have vb : freq V z ≤ freq E z := freqMono (erase_subset _ _) z
      have ef : freq E z ≤ freq F z := freqMono Esub z
      have zfull : freq F z = r := by have := cap z; omega
      by_cases iz : z = i
      · subst iz
        have h : freq V z = freq E z - 1 := freqErase E bE ib
        omega
      · have h : freq E z = freq F z - 1 := freqErase F (maximal i) (other z i zfull iz)
        omega
    · have ent : E ≠ {∅} := by
        intro heq
        have : E.card = 1 := by rw [heq, card_singleton]
        omega
      obtain ⟨z, hz⟩ := minimal E Esub Eproper Eempty ent eraseClosed
      change E.card ≤ 2 * freq E z at hz
      have ef : freq E z ≤ freq F z := freqMono Esub z
      have zfull : freq F z = r := by have := cap z; omega
      have diff : z ≠ i := fun heq => hi (heq ▸ zfull)
      have h : freq E z = freq F z - 1 := freqErase F (maximal i) (other z i zfull diff)
      omega
  let K := F \ C
  obtain ⟨y, _, highest⟩ := (univ : Finset (Fin m)).exists_max_image (freq K)
    ⟨⟨0, by omega⟩, mem_univ _⟩
  have alldiff (i : Fin m) (diff : y ≠ i) : y ∈ M i := by
    by_contra absent
    have dom (X : Finset (Fin m)) (hX : X ∈ F) (hy : y ∈ X) : i ∈ X := by
      by_contra hi
      exact absent (inside i X hX hi hy)
    have strictCol : ∃ U ∈ F, i ∈ U ∧ y ∉ U := by
      by_contra! hno
      apply diff
      apply sep
      ext U
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1, dom U h.1 h.2⟩, fun h => ⟨h.1, hno U h.1 h.2⟩⟩
    obtain ⟨U, hU, iu, ny⟩ := strictCol
    obtain ⟨B, bF, ib, bu, bc⟩ := basisBelow hc hU iu
    have yb : y ∉ B := fun hy => ny (bu hy)
    have bK : B ∈ K := by
      apply mem_sdiff.mpr
      refine ⟨bF, ?_⟩
      intro h
      rcases mem_insert.mp h with heq | hG
      · exact yb (heq.symm ▸ mem_univ y)
      · obtain ⟨j, _, heq⟩ := mem_image.mp hG
        exact cannotErase j (heq.symm ▸ bc)
    have inc : K.filter (y ∈ ·) ⊆ K.filter (i ∈ ·) := by
      intro X hX
      obtain ⟨hXK, hy⟩ := mem_filter.mp hX
      exact mem_filter.mpr ⟨hXK, dom X (mem_sdiff.mp hXK).1 hy⟩
    have same := eq_of_subset_of_card_le inc (highest i (mem_univ i))
    have h : B ∈ K.filter (y ∈ ·) :=
      same.symm ▸ (mem_filter.mpr ⟨bK, ib⟩ : B ∈ K.filter (i ∈ ·))
    exact yb (mem_filter.mp h).2
  have counted : m ≤ freq C y := by
    let J := ((univ : Finset (Fin m)).erase y).image M
    have jsub : J ⊆ G := image_subset_image (erase_subset _ _)
    have jcount : J.card = m - 1 := by
      change (((univ : Finset (Fin m)).erase y).image M).card = m - 1
      rw [card_image_of_injective _ inj, card_erase_of_mem (mem_univ y), card_univ, Fintype.card_fin]
    have cov : insert univ J ⊆ C.filter (y ∈ ·) := by
      intro X hX
      rcases mem_insert.mp hX with rfl | hj
      · exact mem_filter.mpr ⟨mem_insert_self _ _, mem_univ y⟩
      · obtain ⟨i, hi, heq⟩ := mem_image.mp hj
        exact mem_filter.mpr ⟨mem_insert_of_mem (jsub hj),
          heq ▸ alldiff i (mem_erase.mp hi).1.symm⟩
    have hcard := card_le_card cov
    have nj : (univ : Finset (Fin m)) ∉ J := fun h => topNot (jsub h)
    rw [card_insert_of_notMem nj, jcount] at hcard
    change m ≤ (C.filter (y ∈ ·)).card
    omega
  have decomp : freq K y + freq C y = freq F y := by
    have heq : K.filter (y ∈ ·) = (F.filter (y ∈ ·)) \ (C.filter (y ∈ ·)) := by
      ext X
      simp [K]
      tauto
    exact (congrArg (· + freq C y) (congrArg Finset.card heq)).trans
      (card_sdiff_add_card_eq_card (filter_subset_filter _ subC))
  have hcap_y := cap y
  have hm_le_r : m ≤ r := by omega
  have hK_bound : ∀ z : Fin m, ((F \ C).filter (z ∈ ·)).card ≤ r - m := by
    intro z
    have h := highest z (mem_univ z)
    change freq K z ≤ r - m
    omega
  obtain ⟨x, hx⟩ := heavy
  have hexcep : ((F.filter (x ∉ ·)) ∩ C).card ≤ 1 := by
    have hsingle : (F.filter (x ∉ ·)) ∩ C ⊆ {M x} := by
      intro X hX
      obtain ⟨hno, hC⟩ := mem_inter.mp hX
      have miss := (mem_filter.mp hno).2
      rcases mem_insert.mp hC with rfl | hG
      · exact (miss (mem_univ x)).elim
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hG
        by_cases heq : x = i
        · simp [heq]
        · exact (miss (other x i hx heq)).elim
    simpa using card_le_card hsingle
  let D := F.filter (x ∉ ·)
  have hDparts := card_filter_add_card_filter_not (s := F) (p := (x ∈ ·))
  have hDcard : D.card = r + 1 := by
    change freq F x + D.card = F.card at hDparts
    omega
  have hDempty : ∅ ∈ D := mem_filter.mpr ⟨hempty, notMem_empty x⟩
  have hDnt : D ≠ {∅} := by
    intro heq
    have : D.card = 1 := by rw [heq, card_singleton]
    omega
  have hDuc : ∀ A ∈ D, ∀ B ∈ D, A ∪ B ∈ D := by
    intro A hA B hB
    obtain ⟨hAF, hxA⟩ := mem_filter.mp hA
    obtain ⟨hBF, hxB⟩ := mem_filter.mp hB
    exact mem_filter.mpr ⟨hc A hAF B hBF, by simpa using And.intro hxA hxB⟩
  obtain ⟨w, hw⟩ := minimal D (filter_subset _ _) (by omega) hDempty hDnt hDuc
  have hcover : D.filter (w ∈ ·) ⊆ ((F \ C).filter (w ∈ ·)) ∪ (D ∩ C) := by
    intro X hX
    obtain ⟨hXD, hwX⟩ := mem_filter.mp hX
    by_cases hXC : X ∈ C
    · exact mem_union_right _ (mem_inter.mpr ⟨hXD, hXC⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hXD).1, hXC⟩, hwX⟩)
  have hupper : (D.filter (w ∈ ·)).card ≤ ((F \ C).filter (w ∈ ·)).card + (D ∩ C).card :=
    (card_le_card hcover).trans (card_union_le _ _)
  change (D ∩ C).card ≤ 1 at hexcep
  have hres := hK_bound w
  omega

end OMA.P_mo_514705_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R1_H1_R1.H2 :=
  OMA.P_mo_514705_R1_H2_R1_H1_R1_H2.prove_h2
