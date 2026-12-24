import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1
import Mathlib.Combinatorics.Hall.Finite

/-! Star matchings and a saturated triple-system reduction for the degree-nine case. -/
open private Core MatchCertificate HardEdges Tight Load Triples
  Seed.mk Seed.degree Seed.forest Seed.compatible
  Compatible.mk Compatible.matching Compatible.avoids Compatible.unique
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1

open Finset

namespace E19NineStar

private theorem cover_inter {α : Type*} [DecidableEq α] {C D : Finset α}
    (s : α → Finset (Fin 12)) (hC : C.card ≤ 2) (hD : D.card ≤ 2)
    (hinter : ∀ a ∈ C, ∀ b ∈ D, ((s a) ∩ (s b)).card ≤ 1) :
    ((C.biUnion s) ∩ (D.biUnion s)).card ≤ 4 := by
  have hsub : (C.biUnion s) ∩ (D.biUnion s) ⊆
      C.biUnion (fun a => D.biUnion fun b => s a ∩ s b) := by
    intro v hv
    obtain ⟨a, ha, hva⟩ := mem_biUnion.mp (mem_inter.mp hv).1
    obtain ⟨b, hb, hvb⟩ := mem_biUnion.mp (mem_inter.mp hv).2
    exact mem_biUnion.mpr ⟨a, ha, mem_biUnion.mpr ⟨b, hb, mem_inter.mpr ⟨hva, hvb⟩⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _a ∈ C, 2 := by
      refine sum_le_sum fun a ha => card_biUnion_le.trans ?_
      exact (sum_le_sum (g := fun _ => 1) fun b hb => hinter a ha b hb).trans
        (by simpa using hD)
    _ ≤ 4 := by simp; omega

private theorem pick {V : Finset (Fin 12)} (hV : V.card = 9)
    (S : Fin 8 → Finset (Fin 12)) (F : Finset (Fin 8))
    (hS : ∀ i, (S i).card ≤ 6)
    (hinter : ∀ i j, i ≠ j → (S i ∩ S j).card ≤ 4)
    (hfreq : ∀ v ∈ V, (univ.filter fun i => v ∈ S i).card ≤ 5) :
    ∃ f : F → Fin 12, Function.Injective f ∧ ∀ i : F, f i ∈ V ∧ f i ∉ S i.1 := by
  classical
  let A (i : F) := V \ S i.1
  have hall (B : Finset F) : B.card ≤ (B.biUnion A).card := by
    by_cases hn : B.Nonempty
    · obtain ⟨i, hi⟩ := hn
      by_cases h1 : B.card ≤ 1
      · have hc := card_sdiff_add_card_inter V (S i.1)
        have hle := (card_le_card (inter_subset_right (s₁ := V) (s₂ := S i.1))).trans (hS i.1)
        have hAi := card_le_card (t := B.biUnion A) (fun v hv => mem_biUnion.mpr ⟨i, hi, hv⟩)
        change (V \ S i.1).card ≤ _ at hAi
        omega
      · by_cases h5 : B.card ≤ 5
        · obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (B.erase i).card by
            rw [card_erase_of_mem hi]; omega)
          obtain ⟨hji, hjB⟩ := mem_erase.mp hj
          have hs : V \ (S i.1 ∩ S j.1) ⊆ B.biUnion A := by
            intro v hv
            obtain ⟨hvV, hvN⟩ := mem_sdiff.mp hv
            by_cases hvI : v ∈ S i.1
            · exact mem_biUnion.mpr ⟨j, hjB,
                mem_sdiff.mpr ⟨hvV, fun hvJ => hvN (mem_inter.mpr ⟨hvI, hvJ⟩)⟩⟩
            · exact mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr ⟨hvV, hvI⟩⟩
          have hc := card_sdiff_add_card_inter V (S i.1 ∩ S j.1)
          have hle := (card_le_card (inter_subset_right (s₁ := V))).trans
            (hinter i.1 j.1 fun h => hji (Subtype.ext h.symm))
          have hh := card_le_card hs
          omega
        · have hs : V ⊆ B.biUnion A := by
            intro v hv
            have hfree : ∃ j ∈ B, v ∉ S j.1 := by
              by_contra! ha
              have hinj : Set.InjOn (fun j : F => j.1) B := fun _ _ _ _ he => Subtype.ext he
              have hsub : B.image (fun j => j.1) ⊆ univ.filter (fun j => v ∈ S j) := by
                intro z hz
                obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
                exact mem_filter.mpr ⟨mem_univ _, ha j hj⟩
              have hle := (card_le_card hsub).trans (hfreq v hv)
              rw [card_image_of_injOn hinj] at hle
              exact h5 hle
            obtain ⟨j, hj, hvj⟩ := hfree
            exact mem_biUnion.mpr ⟨j, hj, mem_sdiff.mpr ⟨hv, hvj⟩⟩
          have hb : B.card ≤ 8 := by
            rw [← card_image_of_injOn (s := B) (f := Subtype.val)
              (fun _ _ _ _ he => Subtype.ext he)]
            simpa using card_le_univ (B.image (fun j => j.1))
          have hcard := card_le_card hs
          rw [hV] at hcard
          omega
    · simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  exact ⟨f, hf, fun i => mem_sdiff.mp (hm i)⟩

private theorem steer {V R : Finset (Fin 12)} (hRV : R ⊆ V) (hR : R.card ≤ 2)
    (S : Fin 8 → Finset (Fin 12)) (F : Finset (Fin 8)) (hF : 7 ≤ F.card)
    (hfreq : ∀ v ∈ V, (univ.filter fun i => v ∈ S i).card ≤ 5)
    (hex : ∃ f : F → Fin 12, Function.Injective f ∧ ∀ i : F, f i ∈ V ∧ f i ∉ S i.1) :
    ∃ f : F → Fin 12, Function.Injective f ∧
      (∀ i : F, f i ∈ V ∧ f i ∉ S i.1) ∧ ∀ v ∈ R, ∃ i : F, f i = v := by
  classical
  let valid (f : F → Fin 12) := Function.Injective f ∧ ∀ i : F, f i ∈ V ∧ f i ∉ S i.1
  let covered (f : F → Fin 12) := R ∩ univ.image f
  let C := univ.filter valid
  obtain ⟨g, hg⟩ := hex
  obtain ⟨f, hfC, hmax⟩ := exists_max_image C (fun f => (covered f).card)
    ⟨g, mem_filter.mpr ⟨mem_univ _, hg⟩⟩
  have hf := (mem_filter.mp hfC).2
  refine ⟨f, hf.1, hf.2, fun y hy => ?_⟩
  by_contra! hmiss
  let D := F.filter fun i => y ∉ S i
  have hD : 2 ≤ D.card := by
    have hsplit := E19H4Analytic.card_filter_add_not F (fun i => y ∈ S i)
      (fun i => y ∉ S i) (fun _ => Iff.rfl)
    have hc := (card_le_card (filter_subset_filter (fun i => y ∈ S i) (subset_univ F))).trans
      (hfreq y (hRV hy))
    change _ + D.card = F.card at hsplit
    omega
  have hfree : ∃ (i : Fin 8) (hi : i ∈ D), f ⟨i, filter_subset _ _ hi⟩ ∉ R := by
    by_contra! h
    let I : D → F := fun i => ⟨i.1, filter_subset _ _ i.2⟩
    have hinj : Function.Injective I := fun i j hi => Subtype.ext (congrArg (fun a : F => a.1) hi)
    have hsub : (univ : Finset D).image (f ∘ I) ⊆ R.erase y := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      exact mem_erase.mpr ⟨hmiss _, h i.1 i.2⟩
    have hb := card_le_card hsub
    rw [card_image_of_injective _ (hf.1.comp hinj), card_univ, Fintype.card_coe,
      card_erase_of_mem hy] at hb
    omega
  obtain ⟨i, hi, hiR⟩ := hfree
  let a : F := ⟨i, filter_subset _ _ hi⟩
  let f' : F → Fin 12 := Function.update f a y
  have hu : f' a = y := Function.update_self a y f
  have ho (b : F) (hb : b ≠ a) : f' b = f b := Function.update_of_ne hb y f
  have hf' : valid f' := by
    refine ⟨?_, fun b => ?_⟩
    · intro b c he
      by_cases hb : b = a
      · subst b
        by_contra hc
        exact hmiss c ((ho c (Ne.symm hc)).symm.trans (he.symm.trans hu))
      · by_cases hc : c = a
        · subst c
          exact (hmiss b ((ho b hb).symm.trans (he.trans hu))).elim
        · exact hf.1 ((ho b hb).symm.trans (he.trans (ho c hc)))
    · by_cases hb : b = a
      · subst b
        rw [hu]
        exact ⟨hRV hy, (mem_filter.mp hi).2⟩
      · rw [ho b hb]
        exact hf.2 b
  have hsub : insert y (covered f) ⊆ covered f' := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_inter.mpr ⟨hy, mem_image.mpr ⟨a, mem_univ _, hu⟩⟩
    · obtain ⟨hvR, hvi⟩ := mem_inter.mp hv
      obtain ⟨b, _, rfl⟩ := mem_image.mp hvi
      have hb : b ≠ a := by
        intro he
        subst b
        exact hiR hvR
      exact mem_inter.mpr ⟨hvR, mem_image.mpr ⟨b, mem_univ _, ho b hb⟩⟩
  have hnot : y ∉ covered f := by
    intro hy'
    obtain ⟨b, _, hb⟩ := mem_image.mp (mem_inter.mp hy').2
    exact hmiss b hb
  have hb := card_le_card hsub
  rw [card_insert_of_notMem hnot] at hb
  have hf'C : f' ∈ C := mem_filter.mpr ⟨mem_univ _, hf'⟩
  have := hmax f' hf'C
  omega

end E19NineStar

namespace E19NineStar

open Finset
open scoped Classical

private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Space := Finset Block
private abbrev Pairs (M : Space) := M.filter fun a => a.card = 2
private abbrev d (M : Space) (x : Point) := (M.filter fun a => x ∈ a).card
private abbrev Paint (M : Space) := ↑(Triples M) → Fin 8
private theorem insert_inj {x y z : Point} (hy : y ≠ x) (_hz : z ≠ x)
    (h : ({x,y} : Block) = {x,z}) : y = z := by
  have hm : y ∈ ({x,z} : Block) := h ▸ (by simp : y ∈ ({x,y} : Block))
  simpa [hy] using hm

private abbrev ParentCore := Core
private abbrev ParentCertificate := MatchCertificate

set_option maxHeartbeats 800000 in
theorem few_large_degrees (L M : Space) (hC : ParentCore L M) (x : Point)
    (hx : d (Pairs M) x = 9) (hsm : ∀ y, y ≠ x → d (Pairs M) y ≤ 5)
    (hR : (univ.filter fun y => y ≠ x ∧ d (Pairs M) y = 5).card ≤ 2)
    (hRx : ∀ y, y ≠ x → d (Pairs M) y = 5 → ({x,y} : Block) ∈ Pairs M) :
    ParentCertificate M := by
  classical
  rcases hC with ⟨hsize, hlin, hcover, hmax, _, _, _, _, _, _, hsub, htrip, _, _, _, hpaint⟩
  obtain ⟨c, hc, hpaired⟩ := hpaint
  change Paint M at c
  let m (i : Fin 8) := (Triples M).attach.filter fun A => c A = i
  let S (i : Fin 8) := (m i).biUnion fun A => A.1
  have hdeg (y : Point) : d (Pairs M) y + 2 * d (Triples M) y ≤ 11 := by
    have hb := E19H4Analytic.deg2_add_two_L3_le_11 L M hsub
      hsize hlin hcover y
    have hp : (Pairs M).filter (fun a => y ∈ a) = M.filter (fun a => a.card = 2 ∧ y ∈ a) := by
      ext a; simp [Pairs, and_assoc]
    have ht : (Triples M).filter (fun a => y ∈ a) = L.filter (fun a => 3 ≤ a.card ∧ y ∈ a) := by
      rw [htrip]
      ext a; simp [Triples, and_assoc]
    simpa only [d, hp, ht] using hb
  have hS (i : Fin 8) : (S i).card ≤ 6 := by
    have hmc : (m i).card ≤ 2 := hpaired i
    calc
      (S i).card ≤ ∑ a ∈ m i, a.1.card := card_biUnion_le
      _ ≤ ∑ _ ∈ m i, 3 := sum_le_sum fun A _ => hmax A.1 (hsub (mem_filter.mp A.2).1)
      _ = (m i).card * 3 := by simp
      _ ≤ 6 := by omega
  have hfreq (y : Point) : (univ.filter fun i => y ∈ S i).card ≤ d (Triples M) y := by
    let A := (Triples M).attach.filter fun a => y ∈ a.1
    have hA : A.card = d (Triples M) y := by
      refine card_bij (fun a _ => a.1) ?_ ?_ ?_
      · intro a ha
        exact mem_filter.mpr ⟨a.2, (mem_filter.mp ha).2⟩
      · intro a _ b _ he; exact Subtype.ext he
      · intro b hb
        obtain ⟨hb, hy⟩ := mem_filter.mp hb
        exact ⟨⟨b, hb⟩, mem_filter.mpr ⟨mem_attach _ _, hy⟩, rfl⟩
    rw [← hA]
    refine (card_le_card (t := A.image c) ?_).trans card_image_le
    intro i hi
    obtain ⟨a, ha, hy⟩ := mem_biUnion.mp (mem_filter.mp hi).2
    exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_attach _ _, hy⟩, (mem_filter.mp ha).2⟩
  let F : Finset (Fin 8) := univ.filter fun i => x ∉ S i
  have hF : 7 ≤ F.card := by
    have hb := hdeg x
    have hr := hfreq x
    have hsplit := E19H4Analytic.card_filter_add_not (univ : Finset (Fin 8))
      (fun i => x ∈ S i) (fun i => x ∉ S i) (fun _ => Iff.rfl)
    change _ + F.card = (univ : Finset (Fin 8)).card at hsplit
    simp only [card_univ, Fintype.card_fin] at hsplit
    change d (Pairs M) x = 9 at hx
    omega
  let V : Finset Point := univ.filter fun y => y ≠ x ∧ ({x,y} : Block) ∈ Pairs M
  have hV : V.card = 9 := by
    have hcard : V.card = d (Pairs M) x := by
      refine card_bij (fun y _ => ({x,y} : Block)) ?_ ?_ ?_
      · intro y hy
        exact mem_filter.mpr ⟨(mem_filter.mp hy).2.2, by simp⟩
      · intro y hy z hz h
        exact insert_inj (mem_filter.mp hy).2.1 (mem_filter.mp hz).2.1 h
      · intro a ha
        obtain ⟨ha, hxa⟩ := mem_filter.mp ha
        obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_filter.mp ha).2
        simp only [mem_insert, mem_singleton] at hxa
        rcases hxa with rfl | rfl
        · exact ⟨v, mem_filter.mpr ⟨mem_univ _, huv.symm, ha⟩, rfl⟩
        · rw [pair_comm] at ha
          exact ⟨u, mem_filter.mpr ⟨mem_univ _, huv, ha⟩, pair_comm _ _⟩
    exact hcard.trans hx
  have hI (i j : Fin 8) (hij : i ≠ j) : (S i ∩ S j).card ≤ 4 := by
    apply cover_inter Subtype.val (hpaired i) (hpaired j)
    intro a ha b hb
    have hai := (mem_filter.mp ha).2
    have hbj := (mem_filter.mp hb).2
    exact hlin a.1 (hsub (mem_filter.mp a.2).1) b.1 (hsub (mem_filter.mp b.2).1)
      (fun he => hij (hai.symm.trans ((congrArg c (Subtype.ext he)).trans hbj)))
  have hfr (v : Point) (hv : v ∈ V) : (univ.filter fun i => v ∈ S i).card ≤ 5 := by
    have hb := hdeg v
    have hc := hfreq v
    omega
  let R : Finset Point := univ.filter fun y => y ≠ x ∧ d (Pairs M) y = 5
  have hRV : R ⊆ V := by
    intro y hy
    obtain ⟨hne, hd⟩ := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _, hne, hRx y hne hd⟩
  obtain ⟨f, hf, hfV, hcovered⟩ := steer hRV hR S F hF hfr (pick hV S F hS hI hfr)
  let G := F
  have hGF : G ⊆ F := Subset.rfl
  have hG : 7 ≤ G.card := hF
  let N (i : Fin 8) : Space := if h : i ∈ G then {{x, f ⟨i,h⟩}} else ∅
  have hmN (i : Fin 8) (a : Block) :
      a ∈ N i ↔ ∃ hi : i ∈ G, a = {x, f ⟨i,hi⟩} := by
    by_cases hi : i ∈ G <;> simp [N, hi]
  have havoid (A : ↑(Triples M)) (e : Block) (he : e ∈ N (c A)) : Disjoint A.1 e := by
    obtain ⟨hi, rfl⟩ := (hmN _ e).mp he
    have sub : A.1 ⊆ S (c A) := fun y hy => mem_biUnion.mpr
      ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hy⟩
    rw [disjoint_left]
    intro y hy hy'
    simp only [mem_insert, mem_singleton] at hy'
    rcases hy' with rfl | rfl
    · exact (mem_filter.mp (hGF hi)).2 (sub hy)
    · exact (hfV ⟨c A, hi⟩).2 (sub hy)
  have hpairs (i : Fin 8) : N i ⊆ Pairs M := by
    intro a ha
    obtain ⟨hi, rfl⟩ := (hmN i a).mp ha
    exact (mem_filter.mp (hfV ⟨i, hi⟩).1).2.2
  let P := Pairs M
  let U := (univ : Finset (Fin 8)).biUnion N
  let E := P \ U
  have hcardU : 7 ≤ (U.filter (fun e => x ∈ e)).card := by
    let form : G → Block := fun i => {x, f i}
    have hinj : Function.Injective form := fun i j he =>
      hf (insert_inj (mem_filter.mp (hfV i).1).2.1 (mem_filter.mp (hfV j).1).2.1 he)
    have hcard := card_le_card (s := (univ : Finset G).image form)
      (t := U.filter (fun e => x ∈ e)) (by
        intro a ha
        obtain ⟨i, _, rfl⟩ := mem_image.mp ha
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨i.1, mem_univ _, (hmN _ _).mpr ⟨i.2, rfl⟩⟩, by simp [form]⟩)
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe] at hcard
    exact hG.trans hcard
  have split_degree (v : Point) : d (Pairs M) v =
      d E v + d U v := by
    have heq : (E.filter (fun a => v ∈ a)) ∪ (U.filter (fun a => v ∈ a)) =
        (P.filter (fun a => v ∈ a)) := by
      have hsub : U ⊆ P := fun a ha => by
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp ha
        exact hpairs i hi
      ext a
      simp only [mem_union, mem_filter, E, mem_sdiff]
      exact ⟨fun h => h.elim (fun h => ⟨h.1.1, h.2⟩) (fun h => ⟨hsub h.1, h.2⟩),
        fun h => by by_cases hm : a ∈ U
                    · exact Or.inr ⟨hm, h.2⟩
                    · exact Or.inl ⟨⟨h.1, hm⟩, h.2⟩⟩
    have hdis : Disjoint (E.filter (fun a => v ∈ a)) (U.filter (fun a => v ∈ a)) := by
      rw [disjoint_left]
      exact fun a ha hb => (mem_sdiff.mp (mem_filter.mp ha).1).2 (mem_filter.mp hb).1
    have hs := card_union_of_disjoint hdis
    rwa [heq] at hs
  have hEx : d E x ≤ 2 := by
    have hsplit := split_degree x
    change 7 ≤ d U x at hcardU
    omega
  have hEd (v : Point) : d E v ≤ d (Pairs M) v :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hE (v : Point) : d E v ≤ 4 := by
    by_cases hv : v = x
    · exact (hv ▸ hEx).trans (by decide)
    have hsmv := hsm v hv
    by_cases heq : d (Pairs M) v = 5
    · obtain ⟨i, hi⟩ := hcovered v (mem_filter.mpr ⟨mem_univ _, hv, heq⟩)
      have hU : ({x, f i} : Block) ∈ U :=
        mem_biUnion.mpr ⟨i.1, mem_univ _, (hmN i.1 _).mpr ⟨i.2, rfl⟩⟩
      have hbound : 1 ≤ d U v := card_pos.mpr ⟨_, mem_filter.mpr ⟨hU, by simp [hi]⟩⟩
      have := split_degree v
      omega
    · exact (hEd v).trans (by omega)
  refine ⟨8, le_rfl, c, N, hc, Seed.mk (Compatible.mk hpairs ?_ havoid ?_) hE ?_⟩
  · intro i a ha b hb hne
    obtain ⟨hi, rfl⟩ := (hmN i a).mp ha
    obtain ⟨_, rfl⟩ := (hmN i b).mp hb
    exact (hne rfl).elim
  · intro i j hij
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨hi, rfl⟩ := (hmN i a).mp ha
    obtain ⟨hj, he⟩ := (hmN j _).mp hb
    exact hij (congrArg Subtype.val (hf (insert_inj (mem_filter.mp (hfV ⟨i, hi⟩).1).2.1
      (mem_filter.mp (hfV ⟨j, hj⟩).1).2.1 he)))
  · intro B hBsub hn
    obtain ⟨v, hv⟩ := hn
    refine ⟨v, hv, ?_⟩
    have hnotx (w : Point) (hw : w ∈ B) : w ≠ x := by
      intro he
      subst w
      have hdeg4 : d E x = 4 := (mem_filter.mp (hBsub hw)).2
      omega
    have hard (e : Block) (he : e ∈ HardEdges M E 8) (heB : e ⊆ B) : e ⊆ R := by
      have he2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp he2
      have haB : a ∈ B := heB (by simp)
      have hbB : b ∈ B := heB (by simp)
      have hna := hnotx a haB
      have hnb := hnotx b hbB
      have hpA := hsm a hna
      have hpB := hsm b hnb
      have hdA : d E a = 4 := (mem_filter.mp (hBsub haB)).2
      have hdB : d E b = 4 := (mem_filter.mp (hBsub hbB)).2
      have hldA := hdeg a
      have hldB := hdeg b
      have hleA := hEd a
      have hleB := hEd b
      have hsum := (mem_filter.mp he).2
      rw [sum_insert (by simp [hab]), sum_singleton] at hsum
      change 8 ≤ (d (Triples M) a + (d (Pairs M) a - 4)) +
          (d (Triples M) b + (d (Pairs M) b - 4)) at hsum
      exact insert_subset_iff.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, hna, by omega⟩,
          singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _, hnb, by omega⟩)⟩
    apply (card_le_card (t := {R}) _).trans (by simp)
    intro e he
    obtain ⟨hh, _, hsub⟩ := mem_filter.mp he
    have he2 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hh).1).1).2
    exact mem_singleton.mpr (eq_of_subset_of_card_le (hard e hh hsub) (he2 ▸ hR))

end E19NineStar
namespace E19NineStar

open Finset
open scoped Classical

theorem restrict_certificate {L M : Space} (hsub : M ⊆ L)
    (hT : Triples M = Triples L) (hcert : ParentCertificate L) : ParentCertificate M := by
  classical
  obtain ⟨k, hk, c, N, hc, hseed⟩ := hcert
  let lift (A : ↑(Triples M)) : ↑(Triples L) := ⟨A.1, hT ▸ A.2⟩
  let c' (A : ↑(Triples M)) := c (lift A)
  let N' (i : Fin k) := N i ∩ Pairs M
  have hP : Pairs M ⊆ Pairs L := filter_subset_filter _ hsub
  let U := (univ : Finset (Fin k)).biUnion N
  let U' := (univ : Finset (Fin k)).biUnion N'
  let E := Pairs L \ U
  let E' := Pairs M \ U'
  have hE : E' ⊆ E := by
    intro a ha
    obtain ⟨ha, hna⟩ := mem_sdiff.mp ha
    refine mem_sdiff.mpr ⟨hP ha, fun hU => hna ?_⟩
    obtain ⟨i, hi, hia⟩ := mem_biUnion.mp hU
    exact mem_biUnion.mpr ⟨i, hi, mem_inter.mpr ⟨hia, ha⟩⟩
  have hbound (v : Point) : d E' v ≤ d E v :=
    card_le_card (filter_subset_filter _ hE)
  have hTight : Tight E' (12 - k) ⊆ Tight E (12 - k) := by
    intro v hv
    have heq : d E' v = 12 - k := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _, le_antisymm ((Seed.degree hseed v)) (heq ▸ hbound v)⟩
  have hHard : HardEdges M E' k ⊆ HardEdges L E k := by
    intro e he
    obtain ⟨he, hl⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨hE he, hl.trans (sum_le_sum fun v _ => ?_)⟩
    have hp : d (Pairs M) v ≤ d (Pairs L) v :=
      card_le_card (filter_subset_filter _ hP)
    simpa only [Load, hT] using
      Nat.add_le_add_left (Nat.sub_le_sub_right hp (12 - k)) (d (Triples L) v)
  refine ⟨k, hk, c', N', ?_, Seed.mk (Compatible.mk ?_ ?_ ?_ ?_) ?_ ?_⟩
  · intro A B hne hm
    exact hc (lift A) (lift B) (fun he => hne (Subtype.ext (congrArg (fun A : ↑(Triples L) => A.1) he))) hm
  · exact fun i => inter_subset_right
  · intro i a ha b hb hne
    exact Compatible.matching (Seed.compatible hseed) i a (mem_inter.mp ha).1 b (mem_inter.mp hb).1 hne
  · intro A e he
    exact Compatible.avoids (Seed.compatible hseed) (lift A) e (mem_inter.mp he).1
  · intro i j hij
    rw [disjoint_left]
    exact fun a ha hb => disjoint_left.mp (Compatible.unique (Seed.compatible hseed) i j hij)
      (mem_inter.mp ha).1 (mem_inter.mp hb).1
  · exact fun v => (hbound v).trans ((Seed.degree hseed v))
  · intro B hB hne
    obtain ⟨v, hv, hdeg⟩ := Seed.forest hseed B (hB.trans hTight) hne
    exact ⟨v, hv, (card_le_card (filter_subset_filter _ hHard)).trans hdeg⟩

end E19NineStar

namespace E19NineStar

open scoped Classical

private lemma pair_degree_eq {L : Space}
    (hs : ∀ a ∈ L, 2 ≤ a.card) (hl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hc : ∀ i j : Point, i ≠ j → ∃ a ∈ L, i ∈ a ∧ j ∈ a)
    (hu : ∀ a ∈ L, a.card ≤ 3) (v : Point) :
    d (Pairs L) v + 2 * d (Triples L) v = 11 := by
  simpa only [Pairs, d, filter_filter, and_assoc, and_comm] using
    E19H4R1Analytic.deg2_add_two_deg3_eq_11 L hs hl hc hu v

private def complete (T : Space) : Space :=
  T ∪ (univ.powersetCard 2).filter fun e => ∀ a ∈ T, ¬ e ⊆ a

private lemma complete_eq {L : Space}
    (hs : ∀ a ∈ L, 2 ≤ a.card) (hl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hc : ∀ i j : Point, i ≠ j → ∃ a ∈ L, i ∈ a ∧ j ∈ a) :
    complete (Triples L) = L := by
  ext e
  simp only [complete, mem_union, mem_filter, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro (⟨he, _⟩ | ⟨he, hfree⟩)
    · exact he
    · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp he
      obtain ⟨a, ha, hx, hy⟩ := hc x y hxy
      have hsub : ({x, y} : Block) ⊆ a := insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
      have hsmall : a.card ≤ 2 := by
        by_contra! hgt
        exact hfree a ⟨ha, hgt⟩ hsub
      exact (eq_of_subset_of_card_le hsub (hsmall.trans_eq he.symm)) ▸ ha
  · intro he
    by_cases ht : 3 ≤ e.card
    · exact Or.inl ⟨he, ht⟩
    · have htwo : e.card = 2 := by have := hs e he; omega
      exact Or.inr ⟨htwo, fun a ha hsub => by
        have hne : e ≠ a := fun h => ht (h ▸ ha.2)
        have hbound := hl e he a ha.1 hne
        rw [inter_eq_left.mpr hsub, htwo] at hbound
        omega⟩

private abbrev Full (T : Space) : Prop :=
  ∀ v : Point, 1 ≤ d T v

private abbrev NoFive (T : Space) : Prop :=
  ¬ ∃ c : T → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

private abbrev Paint8 (T : Space) : Prop :=
  ∃ c : T → Fin 8,
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∧
    ∀ i, (T.attach.filter fun a => c a = i).card ≤ 2

private structure Packing (T : Space) : Prop where
  size : ∀ a ∈ T, a.card = 3
  linear : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → (a ∩ b).card ≤ 1
  full : Full T
  lower : 8 ≤ T.card
  upper : T.card ≤ 15
  noFive : NoFive T
  paired : Paint8 T

private def Ready (T : Space) (x : Point) : Prop :=
  let P := Pairs (complete T)
  (∀ y, y ≠ x → d P y ≤ 5) ∧
    (univ.filter fun y => y ≠ x ∧ d P y = 5).card ≤ 2 ∧
    ∀ y, y ≠ x → d P y = 5 → ({x, y} : Block) ∈ P

private def SaturatedRecovery (T : Space) : Prop :=
  let L := complete T
  ∃ (k : ℕ) (_ : k ≤ 8) (c : Triples L → Fin k) (N : Fin k → Space),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∧
    (∀ i, N i ⊆ Pairs L) ∧
    (∀ i, ∀ a ∈ N i, ∀ b ∈ N i, a ≠ b → Disjoint a b) ∧
    (∀ A e, e ∈ N (c A) → Disjoint A.1 e) ∧
    (∀ i j, i ≠ j → Disjoint (N i) (N j)) ∧
    let E := Pairs L \ (univ : Finset (Fin k)).biUnion N
    (∀ v, d E v ≤ 12 - k) ∧
    ∀ B ⊆ (univ.filter fun v => d E v = 12 - k), B.Nonempty →
      ∃ v ∈ B, (E.filter fun e => v ∈ e ∧ e ⊆ B ∧ 2 + (∑ w ∈ e, d T w) ≤ k).card ≤ 1

private theorem saturate {L : Space}
    (hs : ∀ a ∈ L, 2 ≤ a.card) (hl : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hc : ∀ i j : Point, i ≠ j → ∃ a ∈ L, i ∈ a ∧ j ∈ a)
    (hu : ∀ a ∈ L, a.card ≤ 3)
    (h : SaturatedRecovery (Triples L)) : ParentCertificate L := by
  unfold SaturatedRecovery at h
  rw [complete_eq hs hl hc] at h
  obtain ⟨k, hk, c, N, hproper, hpairs, hmatch, havoid, hunique, hdegree, hforest⟩ := h
  refine ⟨k, hk, c, N, hproper, Seed.mk (Compatible.mk hpairs hmatch havoid hunique) hdegree ?_⟩
  let E := Pairs L \ (univ : Finset (Fin k)).biUnion N
  intro B hB hn
  obtain ⟨v, hv, hf⟩ := hforest B hB hn
  refine ⟨v, hv, (card_le_card (t := E.filter
    fun e => v ∈ e ∧ e ⊆ B ∧ 2 + (∑ w ∈ e, d (Triples L) w) ≤ k) ?_).trans hf⟩
  intro e he
  obtain ⟨hh, hve, heB⟩ := mem_filter.mp he
  obtain ⟨heE, hload⟩ := mem_filter.mp hh
  have htwo := (mem_filter.mp (mem_sdiff.mp heE).1).2
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp htwo
  have hle (w : Point) (hw : w ∈ B) : 12 - k ≤ d (Pairs L) w := by
    have heq : d E w = 12 - k := (mem_filter.mp (hB hw)).2
    exact heq ▸ card_le_card (filter_subset_filter (fun e => w ∈ e)
      (sdiff_subset : E ⊆ Pairs L))
  have ha := hle a (heB (by simp))
  have hb := hle b (heB (by simp))
  have hda := pair_degree_eq hs hl hc hu a
  have hdb := pair_degree_eq hs hl hc hu b
  rw [sum_insert (by simp [hab]), sum_singleton] at hload
  change k ≤ (d (Triples L) a + (d (Pairs L) a - (12 - k))) +
    (d (Triples L) b + (d (Pairs L) b - (12 - k))) at hload
  refine mem_filter.mpr ⟨heE, hve, heB, ?_⟩
  rw [sum_insert (by simp [hab]), sum_singleton]
  omega

private theorem ready_on_core {L M : Space} (hC : ParentCore L M) (x : Point)
    (hx : d (Pairs M) x = 9) (hxL : d (Pairs L) x = 9)
    (h : Ready (Triples L) x) : ParentCertificate M := by
  classical
  have hOrig := hC
  rcases hC with ⟨hs, hl, hc, _, _, _, _, _, _, _, hML, _, _, _, _, _⟩
  unfold Ready at h
  rw [complete_eq hs hl hc] at h
  obtain ⟨hmax, hcard, hneighbor⟩ := h
  have hsub : Pairs M ⊆ Pairs L := filter_subset_filter _ hML
  have hd (y : Point) : d (Pairs M) y ≤ d (Pairs L) y :=
    card_le_card (filter_subset_filter _ hsub)
  have hsame : (Pairs M).filter (fun e => x ∈ e) =
      (Pairs L).filter (fun e => x ∈ e) :=
    eq_of_subset_of_card_le (filter_subset_filter _ hsub) (by simpa only [d, hx, hxL] using (Nat.le_refl 9))
  apply few_large_degrees L M hOrig x hx (fun y hy => (hd y).trans (hmax y hy))
  · refine (card_le_card (t := univ.filter fun y => y ≠ x ∧ d (Pairs L) y = 5) ?_).trans hcard
    intro y hy
    obtain ⟨hn, h5⟩ := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _, hn, le_antisymm (hmax y hn) (h5 ▸ hd y)⟩
  · intro y hn h5
    have h5L := le_antisymm (hmax y hn) (h5 ▸ hd y)
    have hm : ({x,y} : Block) ∈ (Pairs L).filter (fun e => x ∈ e) :=
      mem_filter.mpr ⟨hneighbor y hn h5L, by simp⟩
    rw [← hsame] at hm
    exact (mem_filter.mp hm).1

end E19NineStar

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

open E19NineStar
open scoped Classical

/-- A saturated triple packing with a unique point of triple degree one. -/
def H1 : Prop := ∀ T, Packing T → ∀ x, d T x = 1 → ¬ Ready T x →
  (∀ y, d T y = 1 → y = x) → SaturatedRecovery T

/-- A saturated triple packing with at least two points of triple degree one. -/
def H2 : Prop := ∀ T, Packing T → ∀ x, d T x = 1 → ¬ Ready T x →
  (∃ y, y ≠ x ∧ d T y = 1) → SaturatedRecovery T

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1.H4 := by
  classical
  intro h1 h2 L M hC _ ⟨x, hx⟩
  change d (Pairs M) x = 9 at hx
  have hOrig := hC
  rcases hC with ⟨hs, hl, hc, hu, _, h8, h15, hsupport, _, hn5, hML, htrip, _, _, _, hp⟩
  by_cases hr : (∀ y, y ≠ x → d (Pairs M) y ≤ 5) ∧
      (univ.filter fun y => y ≠ x ∧ d (Pairs M) y = 5).card ≤ 2 ∧
      ∀ y, y ≠ x → d (Pairs M) y = 5 → ({x,y} : Block) ∈ Pairs M
  · exact few_large_degrees L M hOrig x hx hr.1 hr.2.1 hr.2.2
  have hfull (v : Point) : 1 ≤ d (Triples L) v :=
    E19H4R1Analytic.deg3_pos_of_full_support_12 L hsupport v
  have hcounts (v : Point) : d (Pairs L) v + 2 * d (Triples L) v = 11 :=
    pair_degree_eq hs hl hc hu v
  have hle : d (Pairs M) x ≤ d (Pairs L) x :=
    card_le_card (filter_subset_filter _ (filter_subset_filter _ hML))
  have hdegx : d (Triples L) x = 1 := by have := hfull x; have := hcounts x; omega
  have hxL : d (Pairs L) x = 9 := by have := hcounts x; omega
  by_cases hready : Ready (Triples L) x
  · exact ready_on_core hOrig x hx hxL hready
  have hpack : Packing (Triples L) := by
    refine ⟨fun a ha => E19H4R1Analytic.card_eq_three_of_mem_L3 hu ha,
      fun a ha b hb hn => hl a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn,
      hfull, h8, h15, ?_, ?_⟩
    · rw [htrip] at hn5
      exact hn5
    · change Paint8 (Triples M) at hp
      rw [htrip] at hp
      exact hp
  apply restrict_certificate hML htrip
  apply saturate hs hl hc hu
  by_cases huniq : ∀ y, d (Triples L) y = 1 → y = x
  · exact h1 _ hpack x hdegx hready huniq
  · push Not at huniq
    obtain ⟨y, hdy, hne⟩ := huniq
    exact h2 _ hpack x hdegx hready ⟨y, hne, hdy⟩

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1
