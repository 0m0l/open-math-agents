import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

/-! List constraints for four-point cycles in a critical hypergraph. -/

open private Block Space Frame CriticalCore deg inc Colorable IsProper
  CriticalCore.uncolorable CriticalCore.erase_colorable
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

open Finset
open scoped Classical

namespace E19FourHighTight

private lemma pick_other (A : Block) (hA : 2 ≤ A.card) (x : Fin 12) :
    ∃ y ∈ A, y ≠ x := by
  by_contra h
  push Not at h
  have hsub : A ⊆ {x} := fun a ha => mem_singleton.mpr (h a ha)
  have hs := card_le_card hsub
  simp only [card_singleton] at hs
  omega

private lemma cycle4_lists (A : Fin 4 → Block) (hA : ∀ i, 2 ≤ (A i).card) :
    ∃ f : Fin 4 → Fin 12, (∀ i, f i ∈ A i) ∧ ∀ i, f i ≠ f (i + 1) := by
  by_cases h : ∃ i : Fin 4, ∃ a ∈ A i, a ∉ A (i + 3)
  · obtain ⟨i, a, ha, ha'⟩ := h
    obtain ⟨b, hb, hab⟩ := pick_other _ (hA (i + 1)) a
    obtain ⟨c, hc, hbc⟩ := pick_other _ (hA (i + 2)) b
    obtain ⟨d, hd, hcd⟩ := pick_other _ (hA (i + 3)) c
    have hda : d ≠ a := fun eq => ha' (eq ▸ hd)
    let g : Fin 4 → Fin 12 := ![a, b, c, d]
    have hg (j : Fin 4) : g j ∈ A (i + j) ∧ g j ≠ g (j + 1) := by
      fin_cases j
      · simpa [g] using And.intro ha hab.symm
      · exact ⟨hb, hbc.symm⟩
      · exact ⟨hc, hcd.symm⟩
      · exact ⟨hd, hda⟩
    refine ⟨fun j => g (j - i), fun j => ?_, fun j => ?_⟩
    · simpa [add_comm i, sub_add_cancel] using (hg (j - i)).1
    · simpa [sub_add_eq_add_sub] using (hg (j - i)).2
  · push Not at h
    have hsub (i : Fin 4) : A i ⊆ A (i + 3) := h i
    have h03 : A 0 ⊆ A 3 := hsub 0
    have h32 : A 3 ⊆ A 2 := hsub 3
    have h21 : A 2 ⊆ A 1 := hsub 2
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (A 0).card from by have := hA 0; omega)
    obtain ⟨b, hb, hab⟩ := pick_other (A 0) (hA 0) a
    refine ⟨![a, b, a, b], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ha
      · exact h21 (h32 (h03 hb))
      · exact h32 (h03 ha)
      · exact h03 hb
    · intro i
      fin_cases i
      · exact hab.symm
      · exact hab
      · exact hab.symm
      · exact hab

/-- Four consecutive pairs with degree sum fourteen cannot occur in a critical core. -/
theorem tight_cycle4 {L S : Space} (hcore : CriticalCore L S)
    (v : Fin 4 → Fin 12) (hv : Function.Injective v)
    (hmem : ∀ i : Fin 4, ({v i, v (i + 1)} : Block) ∈ S)
    (hdeg : ∀ i : Fin 4, deg S (v i) + deg S (v (i + 1)) = 14) : False := by
  let C (i : Fin 4) : Block := {v i, v (i + 1)}
  have hCinj : Function.Injective C := by
    intro i j he
    have hx : v i ∈ C j := he ▸ mem_insert_self _ _
    simp only [C, mem_insert, mem_singleton, hv.eq_iff] at hx
    rcases hx with heq | heq
    · exact heq
    · have hy : v (i + 1) ∈ C j := he ▸ mem_insert_of_mem (mem_singleton_self _)
      simp only [C, mem_insert, mem_singleton, hv.eq_iff, heq] at hy
      fin_cases j <;> simp_all
  let Q := (univ : Finset (Fin 4)).image C
  let M := S \ Q
  have hQM (i : Fin 4) : C i ∈ Q := mem_image_of_mem C (mem_univ i)
  have hMsub : M ⊆ S.erase (C 0) := by
    intro b hb
    obtain ⟨hbS, hbQ⟩ := mem_sdiff.mp hb
    exact mem_erase.mpr ⟨fun h => hbQ (h.symm ▸ hQM 0), hbS⟩
  obtain ⟨c, hc⟩ := CriticalCore.erase_colorable hcore (C 0) (hmem 0)
  have hp : IsProper M c := fun a ha b hb => hc a (hMsub ha) b (hMsub hb)
  have hbound (i j : Fin 4) (hij : i ≠ j) (x : Fin 12)
      (hxi : x ∈ C i) (hxj : x ∈ C j) : deg M x + 2 ≤ deg S x := by
    let R : Space := {C i, C j}
    have hR : R.card = 2 := card_pair (fun he => hij (hCinj he))
    have hdis : Disjoint (inc M x) R := by
      rw [disjoint_left]
      intro a ha hn
      have haQ : a ∈ Q := by
        rcases mem_insert.mp hn with eq | eq
        · exact eq.symm ▸ hQM i
        · exact (mem_singleton.mp eq).symm ▸ hQM j
      exact (mem_sdiff.mp (mem_filter.mp ha).1).2 haQ
    have hsub : inc M x ∪ R ⊆ inc S x := by
      intro a ha
      rcases mem_union.mp ha with ha | ha
      · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩
      · rcases mem_insert.mp ha with eq | eq
        · exact eq.symm ▸ mem_filter.mpr ⟨hmem i, hxi⟩
        · exact (mem_singleton.mp eq).symm ▸ mem_filter.mpr ⟨hmem j, hxj⟩
    have h := card_le_card hsub
    rw [card_union_of_disjoint hdis, hR] at h
    exact h
  have hprev (i : Fin 4) : v i ∈ C (i + 3) := by
    have hi : i + 3 + 1 = i := by fin_cases i <;> decide
    exact mem_insert_of_mem (hi.symm ▸ mem_singleton_self _)
  have hs (i : Fin 4) : deg M (v i) + 2 ≤ deg S (v i) :=
    hbound i (i + 3) (by fin_cases i <;> decide) _ (mem_insert_self _ _) (hprev i)
  let U (x : Fin 12) := (inc M x).image c
  let A (i : Fin 4) : Block := univ \ (U (v i) ∪ U (v (i + 1)))
  have hA (i : Fin 4) : 2 ≤ (A i).card := by
    have h1 : (U (v i)).card ≤ deg M (v i) := card_image_le
    have h2 : (U (v (i + 1))).card ≤ deg M (v (i + 1)) := card_image_le
    have h3 := card_union_le (U (v i)) (U (v (i + 1)))
    have h4 := hdeg i
    have h5 := hs i
    have h6 := hs (i + 1)
    rw [show A i = _ from rfl, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  obtain ⟨f, hf, hfadj⟩ := cycle4_lists A hA
  have hnon (i : Fin 4) : Disjoint (C i) (C (i + 2)) := by
    rw [disjoint_left]
    intro x hx hy
    simp only [C, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with he | he <;>
      have he' := hv he <;>
      exact (by fin_cases i <;> decide : _ ≠ _) he'
  let c' (b : Block) : Fin 12 := if h : ∃ i, C i = b then f h.choose else c b
  have old (b : Block) (hb : b ∈ M) : c' b = c b := by
    apply dif_neg
    rintro ⟨i, eq⟩
    exact (mem_sdiff.mp hb).2 (eq ▸ hQM i)
  have new (i : Fin 4) : c' (C i) = f i := by
    have h : ∃ j, C j = C i := ⟨i, rfl⟩
    dsimp only [c']
    rw [dif_pos h, hCinj h.choose_spec]
  have mixed (i : Fin 4) (b : Block) (hb : b ∈ M) (h : (C i ∩ b).Nonempty) : f i ≠ c b := by
    intro he
    have hnot := (mem_sdiff.mp (hf i)).2
    obtain ⟨x, hx⟩ := h
    obtain ⟨hxC, hxb⟩ := mem_inter.mp hx
    rcases mem_insert.mp hxC with rfl | hxv
    · exact hnot (mem_union_left _ (mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hxb⟩, he.symm⟩))
    · have hx' := mem_singleton.mp hxv
      subst x
      exact hnot (mem_union_right _ (mem_image.mpr ⟨b, mem_filter.mpr ⟨hb, hxb⟩, he.symm⟩))
  have hii (i j : Fin 4) (hne : i ≠ j) :
      j = i + 1 ∨ i = j + 1 ∨ j = i + 2 := by
    fin_cases i <;> fin_cases j <;> simp_all
  apply CriticalCore.uncolorable hcore
  refine ⟨c', ?_⟩
  intro a ha b hb hne hi
  by_cases haQ : a ∈ Q
  · obtain ⟨i, _, rfl⟩ := mem_image.mp haQ
    by_cases hbQ : b ∈ Q
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hbQ
      rw [new, new]
      rcases hii i j (fun eq => hne (congrArg C eq)) with rfl | rfl | rfl
      · exact hfadj i
      · exact (hfadj j).symm
      · exact ((disjoint_left.mp (hnon i)) (mem_inter.mp hi.choose_spec).1
          (mem_inter.mp hi.choose_spec).2).elim
    · have hbM := mem_sdiff.mpr ⟨hb, hbQ⟩
      simpa only [new, old _ hbM] using mixed i b hbM hi
  · have haM := mem_sdiff.mpr ⟨ha, haQ⟩
    by_cases hbQ : b ∈ Q
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hbQ
      rw [inter_comm] at hi
      simpa only [new, old _ haM] using (mixed j a haM hi).symm
    · have hbM := mem_sdiff.mpr ⟨hb, hbQ⟩
      simpa only [old _ haM, old _ hbM] using hp a haM b hbM hne hi

end E19FourHighTight


/- Incidence bounds for degree-ten points in the four-high-point case. -/

open private Block Space Frame CriticalCore deg inc E2 L3 highPoints counts
  Frame.size Frame.linear Frame.card_le CriticalCore.sub CriticalCore.degree_le
  CriticalCore.two_degree_lower CriticalCore.high_degree_sum_pairs sum_inc_card_sub_one_le_11
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

open Finset
open scoped Classical

namespace E19FourHighQuad

private lemma incident_sum (S : Space) (U : Block) :
    ∑ v ∈ U, deg S v = ∑ b ∈ S, (b ∩ U).card := by
  calc
    _ = ∑ v ∈ U, ∑ b ∈ S, (if v ∈ b then 1 else 0) :=
      sum_congr rfl fun v _ => card_filter _ _
    _ = ∑ b ∈ S, ∑ v ∈ U, (if v ∈ b then 1 else 0) := sum_comm
    _ = _ := by
      refine sum_congr rfl fun b _ => ?_
      rw [← card_filter]
      congr 1
      ext v
      simp [and_comm]

private lemma degree_quad_bound {L S R : Space} (h : Frame L) (hc : CriticalCore L S)
    (hR : R ⊆ L.filter fun b => b.card = 4) (v : Fin 12) :
    deg S v + 2 * deg R v ≤ 11 := by
  have hsub : inc S v ⊆ inc L v := filter_subset_filter _ (CriticalCore.sub hc)
  have hinc : inc R v ⊆ (inc L v).filter fun b => b.card = 4 := by
    intro b hb
    obtain ⟨hbR, hvb⟩ := mem_filter.mp hb
    obtain ⟨hbL, hb4⟩ := mem_filter.mp (hR hbR)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hbL, hvb⟩, hb4⟩
  have hcount := sum_inc_card_sub_one_le_11 (Frame.linear h) v
  have hterm (b : Block) (hb : b ∈ inc L v) :
      1 + 2 * (if b.card = 4 then 1 else 0) ≤ b.card - 1 := by
    have := Frame.size h b (mem_filter.mp hb).1
    split_ifs <;> omega
  have hsum := sum_le_sum hterm
  simp only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, sum_const,
    smul_eq_mul, mul_one] at hsum
  have h1 := card_le_card hsub
  have h2 := card_le_card hinc
  change deg S v ≤ deg L v at h1
  change deg R v ≤ _ at h2
  change deg L v + _ ≤ _ at hsum
  omega

private lemma dual_count {R : Space}
    (hlin : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1) (W : Block) :
    ∑ v ∈ W, deg R v * (deg R v - 1) ≤ R.card * (R.card - 1) := by
  let f (v : Fin 12) (a b : Block) : ℕ := if a ≠ b ∧ v ∈ a ∧ v ∈ b then 1 else 0
  have hf (v : Fin 12) :
      ∑ a ∈ R, ∑ b ∈ R, f v a b = deg R v * (deg R v - 1) := by
    have hinner (a : Block) :
        ∑ b ∈ R, f v a b = if v ∈ a then ((inc R v).erase a).card else 0 := by
      by_cases hva : v ∈ a
      · simp only [f, hva, true_and, if_true]
        rw [sum_boole, Nat.cast_id]
        have heq : (R.filter fun b => a ≠ b ∧ v ∈ b) = (inc R v).erase a := by
          ext b
          simp only [inc, mem_filter, mem_erase]
          tauto
        rw [heq]
      · simp [f, hva]
    simp only [hinner, ← sum_filter]
    change ∑ a ∈ inc R v, ((inc R v).erase a).card = _
    rw [sum_congr rfl (fun _ ha => card_erase_of_mem ha), sum_const, smul_eq_mul]
    rfl
  have hcol (a : Block) (ha : a ∈ R) (b : Block) (hb : b ∈ R) :
      ∑ v ∈ W, f v a b ≤ if a ≠ b then 1 else 0 := by
    by_cases he : a = b
    · simp [f, he]
    · simp only [f, ne_eq, he, not_false_eq_true, true_and, if_true]
      rw [sum_boole, Nat.cast_id]
      exact (card_le_card (fun v hv => mem_inter.mpr (mem_filter.mp hv).2)).trans (hlin a ha b hb he)
  calc
    _ = ∑ v ∈ W, ∑ a ∈ R, ∑ b ∈ R, f v a b :=
      sum_congr rfl fun v _ => (hf v).symm
    _ = ∑ a ∈ R, ∑ b ∈ R, ∑ v ∈ W, f v a b := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_comm
    _ ≤ ∑ a ∈ R, ∑ b ∈ R, (if a ≠ b then 1 else 0) :=
      sum_le_sum fun a ha => sum_le_sum fun b hb => hcol a ha b hb
    _ = _ := by
      have hi (a : Block) (ha : a ∈ R) :
          ∑ b ∈ R, (if a ≠ b then 1 else 0 : ℕ) = R.card - 1 := by
        rw [sum_boole, Nat.cast_id, ← card_erase_of_mem ha]
        have heq : (R.filter fun b => a ≠ b) = R.erase a := by
          ext b
          simp [and_comm, ne_comm]
        rw [heq]
      rw [sum_congr rfl hi, sum_const, smul_eq_mul]

theorem few_quads_of_two_ten {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hH : (highPoints S).card = 4)
    {a b : Fin 12} (hab : a ≠ b) (ha : deg S a = 10) (hb : deg S b = 10) :
    (L.filter fun e => e.card = 4).card ≤ 4 := by
  by_contra hn
  obtain ⟨R, hR, hrc⟩ := exists_subset_card_eq (show 5 ≤ (L.filter fun e => e.card = 4).card from by omega)
  let H := highPoints S
  let W : Block := univ \ H
  have hhc : H.card = 4 := hH
  have hwc : W.card = 8 := by
    rw [show W = _ from rfl, card_sdiff_of_subset (subset_univ H), card_univ, Fintype.card_fin, hhc]
  have habH : ({a,b} : Block) ⊆ H := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    · obtain rfl := mem_singleton.mp hx
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hhi (x : Fin 12) (hx : x ∈ H) : deg R x ≤ 1 := by
    have h8 : 8 ≤ deg S x := (mem_filter.mp hx).2
    have := degree_quad_bound h hc hR x
    omega
  have hzero (x : Fin 12) (hx : x ∈ ({a,b} : Block)) : deg R x = 0 := by
    have hx10 : deg S x = 10 := by
      rcases mem_insert.mp hx with he | he
      · exact he.symm ▸ ha
      · exact (mem_singleton.mp he).symm ▸ hb
    have := degree_quad_bound h hc hR x
    omega
  have hhi' : ∑ x ∈ H, deg R x ≤ 2 := by
    have hsplit := sum_sdiff habH (f := deg R)
    have hsize := card_sdiff_of_subset habH
    rw [card_pair hab, hhc] at hsize
    have hnull : ∑ x ∈ ({a,b} : Block), deg R x = 0 := sum_eq_zero hzero
    have hle : ∑ x ∈ H \ ({a,b} : Block), deg R x ≤ (H \ ({a,b} : Block)).card := by
      simpa using (sum_le_sum fun x hx => hhi x (mem_sdiff.mp hx).1 :
        ∑ x ∈ H \ ({a,b} : Block), deg R x ≤ ∑ _x ∈ H \ ({a,b} : Block), (1 : ℕ))
    omega
  have htot : ∑ x ∈ H, deg R x + ∑ x ∈ W, deg R x = 20 := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ H), incident_sum]
    simp only [inter_univ]
    rw [sum_congr rfl (fun b hb => (mem_filter.mp (hR hb)).2), sum_const, smul_eq_mul, hrc]
  have hlo : 18 ≤ ∑ x ∈ W, deg R x := by omega
  have hpair := dual_count (fun a ha b hb => Frame.linear h a (mem_filter.mp (hR ha)).1
    b (mem_filter.mp (hR hb)).1) W
  rw [hrc] at hpair
  have hp (x : Fin 12) : 4 * deg R x ≤ 6 + deg R x * (deg R x - 1) := by
    have h := card_le_card (show inc R x ⊆ R from filter_subset _ _)
    change deg R x ≤ R.card at h
    rw [hrc] at h
    interval_cases deg R x <;> decide
  have hsum := sum_le_sum fun x (_ : x ∈ W) => hp x
  simp only [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, hwc] at hsum
  omega

theorem at_most_two_ten {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hH : (highPoints S).card = 4) :
    (univ.filter fun v : Fin 12 => deg S v = 10).card ≤ 2 := by
  by_contra hn
  let H := highPoints S
  let T := univ.filter fun v : Fin 12 => deg S v = 10
  have htc : 3 ≤ T.card := by change ¬ T.card ≤ 2 at hn; omega
  have hhc : H.card = 4 := hH
  have hsub : T ⊆ H := by
    intro v hv
    have he : deg S v = 10 := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  have hsumT : 9 * T.card ≤ ∑ v ∈ T, deg (E2 S) v := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun v hv => by
      have he : deg S v = 10 := (mem_filter.mp hv).2
      have := CriticalCore.two_degree_lower hc v
      omega
  have hsumH : 5 * (H \ T).card ≤ ∑ v ∈ H \ T, deg (E2 S) v := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun v hv => by
      have hd : 8 ≤ deg S v := (mem_filter.mp (mem_sdiff.mp hv).1).2
      have := CriticalCore.two_degree_lower hc v
      omega
  have hsum := sum_sdiff hsub (f := deg (E2 S))
  have htch := card_sdiff_of_subset hsub
  have hedge := CriticalCore.high_degree_sum_pairs hc
  change 2 * (∑ v ∈ H, deg (E2 S) v) ≤ 2 * (E2 S).card + H.card * (H.card - 1) at hedge
  rw [hhc] at hedge htch
  have h26 : 26 ≤ (E2 S).card := by omega
  have hL26 := h26.trans (card_le_card (filter_subset_filter _ (CriticalCore.sub hc)))
  change 26 ≤ (E2 L).card at hL26
  obtain ⟨a, ha, b, hb, hab⟩ := (one_lt_card.mp (show 1 < T.card by omega))
  have hq := few_quads_of_two_ten h hc hH hab (mem_filter.mp ha).2 (mem_filter.mp hb).2
  have hcnt := (counts h).1
  have hpair := (counts h).2.1
  have hcard := Frame.card_le h
  omega

end E19FourHighQuad


/- Incidence bounds for degree-ten points in the four-high-point case. -/

open private Block Space Frame CriticalCore deg inc E2 L3 highPoints counts
  Frame.size Frame.linear Frame.card_le CriticalCore.sub CriticalCore.degree_le
  CriticalCore.two_degree_lower CriticalCore.high_degree_sum_pairs sum_inc_card_sub_one_le_11
  neighbors volume linSpace IsLinSpace.hinter Frame.cover Frame.size_le Frame.has_four
  CriticalCore.vertex_cover CriticalCore.neighbor_of_eight g2_nbr_card_eq_deg
  sum_card_le_of_sub deg_eq_E2_add_L3
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

open private sum_inc_card_sub_one_eq_11 IsLinSpace.mk
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

open Finset
open scoped Classical

namespace E19FourHighPairs

private lemma incident_sum (S : Space) (U : Block) :
    ∑ v ∈ U, deg S v = ∑ b ∈ S, (b ∩ U).card := by
  calc
    _ = ∑ v ∈ U, ∑ b ∈ S, (if v ∈ b then 1 else 0) :=
      sum_congr rfl fun v _ => card_filter _ _
    _ = ∑ b ∈ S, ∑ v ∈ U, (if v ∈ b then 1 else 0) := sum_comm
    _ = _ := by
      refine sum_congr rfl fun b _ => ?_
      rw [← card_filter]
      congr 1
      ext v
      simp [and_comm]

private lemma frame_degree {L : Space} (h : Frame L) (v : Fin 12) :
    2 * deg L v + deg (L.filter fun b => b.card = 4) v = 11 + deg (E2 L) v := by
  let Q := L.filter fun b => b.card = 4
  have hp (b : Block) (hb : b ∈ inc L v) :
      2 + (if b.card = 4 then 1 else 0) =
        (b.card - 1) + (if b.card = 2 then 1 else 0) := by
    have hlo := Frame.size h b (mem_filter.mp hb).1
    have hhi := Frame.size_le h b (mem_filter.mp hb).1
    interval_cases b.card <;> decide
  have hs := sum_congr rfl hp
  simp only [sum_add_distrib, sum_const, smul_eq_mul, sum_boole, Nat.cast_id] at hs
  have he : (inc L v).filter (fun b => b.card = 2) = inc (E2 L) v := by
    ext b
    simp only [inc, E2, mem_filter]
    tauto
  have hq : (inc L v).filter (fun b => b.card = 4) = inc Q v := by
    ext b
    simp only [inc, Q, mem_filter]
    tauto
  rw [he, hq, Nat.mul_comm] at hs
  have hr : ∑ b ∈ inc L v, (b.card - 1) = 11 :=
    sum_inc_card_sub_one_eq_11 (IsLinSpace.mk (Frame.size h) (Frame.linear h) (Frame.cover h)) v
  rw [hr] at hs
  exact hs

private lemma neigh_sym {S : Space} {u v : Fin 12} (h : v ∈ neighbors S u) :
    u ∈ neighbors S v := by
  obtain ⟨_, hne, he⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨mem_univ _, hne.symm, pair_comm u v ▸ he⟩

private lemma volume_sum (S : Space) : ∑ v : Fin 12, deg S v = volume S := by
  rw [incident_sum]
  simp [volume]

theorem at_least_eighteen_pairs {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (h13 : 13 ≤ (E2 L).card) (hH : (highPoints S).card = 4) :
    18 ≤ (E2 L).card := by
  let H := highPoints S
  let E := E2 S
  let Q := L.filter fun b => b.card = 4
  have hhc : H.card = 4 := hH
  have hc1 := (counts h).1
  have hc2 := (counts h).2.1
  have hc3 := (counts h).2.2
  change L.card + 2 * (L3 L).card + 3 * Q.card = 66 at hc2
  change 2 * volume L + Q.card = 3 * L.card + 66 at hc3
  by_contra hlt
  have h15 : (E2 L).card = 15 := by omega
  have hq1 : 1 ≤ Q.card := by
    obtain ⟨b, hb, hb4⟩ := Frame.has_four h
    exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, hb4⟩⟩
  have hvolL : volume L = 81 - 2 * Q.card := by omega
  have hvolS := sum_card_le_of_sub (CriticalCore.sub hc)
  change volume S ≤ volume L at hvolS
  have h79 : volume S ≤ 79 := by omega
  have hEsub : E ⊆ E2 L := filter_subset_filter _ (CriticalCore.sub hc)
  have hE15 := card_le_card hEsub
  rw [h15] at hE15
  have hH20 : 20 ≤ ∑ v ∈ H, deg E v := by
    calc
      20 = ∑ _v ∈ H, (5 : ℕ) := by simp [hhc]
      _ ≤ _ := sum_le_sum fun v hv => by
        have h8 : 8 ≤ deg S v := (mem_filter.mp hv).2
        have := CriticalCore.two_degree_lower hc v
        change 2 * deg S v ≤ 11 + deg E v at this
        omega
  have hH21 := CriticalCore.high_degree_sum_pairs hc
  change 2 * (∑ v ∈ H, deg E v) ≤ 2 * E.card + H.card * (H.card - 1) at hH21
  rw [hhc] at hH21
  have h8 (v : Fin 12) (hv : v ∈ H) : deg S v = 8 := by
    have hbase : 8 ≤ deg S v := (mem_filter.mp hv).2
    have hsum : ∑ w ∈ H.erase v, deg E w ≥ 15 := by
      calc
        15 = ∑ _w ∈ H.erase v, (5 : ℕ) := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hhc]
        _ ≤ _ := sum_le_sum fun w hw => by
          have h8w : 8 ≤ deg S w := (mem_filter.mp (mem_of_mem_erase hw)).2
          have := CriticalCore.two_degree_lower hc w
          change 2 * deg S w ≤ 11 + deg E w at this
          omega
    have hsp := add_sum_erase H (deg E) hv
    have hvdeg := CriticalCore.two_degree_lower hc v
    change 2 * deg S v ≤ 11 + deg E v at hvdeg
    omega
  let I := E.filter fun e => e ⊆ H
  let U := univ.filter fun v : Fin 12 => deg S v = 7
  have hrE (e : Block) (he : e ∈ E) : e.card = 2 := (mem_filter.mp he).2
  have hIface : ∑ v ∈ H, deg E v = E.card + I.card := by
    rw [incident_sum]
    have hp (e : Block) (he : e ∈ E) :
        (e ∩ H).card = 1 + (if e ⊆ H then 1 else 0) := by
      split_ifs with hsub
      · rw [inter_eq_left.mpr hsub, hrE e he]
      · obtain ⟨v, hvH, hve⟩ := CriticalCore.vertex_cover hc e he
        have hpos : 0 < (e ∩ H).card := card_pos.mpr ⟨v, mem_inter.mpr ⟨hve, hvH⟩⟩
        have hlt : (e ∩ H).card < e.card := by
          refine card_lt_card (ssubset_of_subset_of_ne inter_subset_left ?_)
          exact fun heq => hsub (heq ▸ inter_subset_right)
        have := hrE e he
        omega
    rw [sum_congr rfl hp, sum_add_distrib, sum_boole, Nat.cast_id, sum_const, smul_eq_mul, mul_one]
  have hI6 : I.card ≤ 6 := by
    have hi : I ⊆ H.powersetCard 2 := by
      intro e he
      exact mem_powersetCard.mpr ⟨(mem_filter.mp he).2, hrE e (mem_filter.mp he).1⟩
    have := card_le_card hi
    rw [card_powersetCard, hhc] at this
    exact this
  have hI5 : 5 ≤ I.card := by omega
  have hE_I : E2 I = I := filter_true_of_mem fun _ he => hrE _ (mem_filter.mp he).1
  have hIsub (v : Fin 12) : neighbors I v ⊆ H.erase v := by
    intro w hw
    obtain ⟨_, hne, he⟩ := mem_filter.mp hw
    rw [hE_I] at he
    exact mem_erase.mpr ⟨hne, (mem_filter.mp he).2 (mem_insert_of_mem (mem_singleton_self w))⟩
  have hI3 : ∃ v ∈ H, neighbors I v = H.erase v := by
    by_contra hn
    push Not at hn
    have hlt (v : Fin 12) (hv : v ∈ H) : deg I v ≤ 2 := by
      have hcard := card_lt_card (ssubset_of_subset_of_ne (hIsub v) (hn v hv))
      rw [show (neighbors I v).card = deg (E2 I) v from g2_nbr_card_eq_deg v,
        hE_I, card_erase_of_mem hv, hhc] at hcard
      omega
    have hcap := sum_le_sum fun v hv => hlt v hv
    rw [sum_const, smul_eq_mul, hhc, incident_sum] at hcap
    have hsum : (∑ e ∈ I, (e ∩ H).card) = I.card * 2 := by
      rw [sum_congr rfl (fun e he => (congrArg Finset.card (inter_eq_left.mpr (mem_filter.mp he).2)).trans
        (hrE e (mem_filter.mp he).1)), sum_const, smul_eq_mul]
    omega
  obtain ⟨v, hvH, hvI⟩ := hI3
  have hIS (x : Fin 12) : neighbors I x ⊆ neighbors S x := by
    intro y hy
    obtain ⟨hU, hne, he⟩ := mem_filter.mp hy
    rw [hE_I] at he
    exact mem_filter.mpr ⟨hU, hne, (mem_filter.mp he).1⟩
  have hlo (w : Fin 12) (hw : w ∉ H) : neighbors S w ⊆ H := by
    intro x hx
    obtain ⟨_, _, he⟩ := mem_filter.mp hx
    obtain ⟨a, ha, haw⟩ := CriticalCore.vertex_cover hc _ he
    rcases mem_insert.mp haw with eq | eq
    · exact (hw (eq ▸ ha)).elim
    · exact mem_singleton.mp eq ▸ ha
  have hnot4 (w : Fin 12) (hw : w ∉ H) : deg E w ≤ 3 := by
    have hcap := card_le_card (hlo w hw)
    rw [show (neighbors S w).card = deg E w from g2_nbr_card_eq_deg w, hhc] at hcap
    change deg E w ≤ 4 at hcap
    by_contra hn
    have hwN : neighbors S w = H := eq_of_subset_of_card_le (hlo w hw) (by
      rw [show (neighbors S w).card = deg E w from g2_nbr_card_eq_deg w, hhc]
      omega)
    have hew : v ∈ neighbors S w := hwN.symm ▸ hvH
    have hed := (mem_filter.mp (neigh_sym hew)).2
    have hdw : deg S w = 7 := by
      have hge := (CriticalCore.neighbor_of_eight hc v w (neigh_sym hew)).1 (by omega) (h8 v hvH)
      by_contra hne
      exact hw (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    have hbound := E19H4CommonKempe.common_bound hc hed.1.symm (mem_filter.mp hed.2).1
    rw [h8 v hvH, hdw] at hbound
    have hsub : H.erase v ⊆ (neighbors S v ∩ neighbors S w).filter (fun x => deg S x < 26 - (8 + 7)) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hIS v (hvI.symm ▸ hx), hwN.symm ▸ mem_of_mem_erase hx⟩, by
        have := CriticalCore.degree_le hc x
        omega⟩
    have hle := card_le_card hsub
    rw [card_erase_of_mem hvH, hhc] at hle
    omega
  have hU_H : Disjoint U H := by
    rw [disjoint_left]
    intro w hw hwh
    have h7 : deg S w = 7 := (mem_filter.mp hw).2
    have h8w := h8 w hwh
    omega
  have hU3 (w : Fin 12) (hw : w ∈ U) : deg E w = 3 := by
    have h7 : deg S w = 7 := (mem_filter.mp hw).2
    have hlow := CriticalCore.two_degree_lower hc w
    have hhi := hnot4 w (fun hwH => disjoint_left.mp hU_H hw hwH)
    change 2 * deg S w ≤ 11 + deg E w at hlow
    omega
  have hzero (w : Fin 12) (hw : w ∉ H) (hwu : w ∉ U) : deg E w = 0 := by
    rw [← show (neighbors S w).card = deg E w from g2_nbr_card_eq_deg w]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxH := hlo w hw hx
    have hw7 := (CriticalCore.neighbor_of_eight hc x w (neigh_sym hx)).1 (by omega) (h8 x hxH)
    have : deg S w = 7 := by
      by_contra hne
      exact hw (mem_filter.mpr ⟨mem_univ _, by omega⟩)
    exact hwu (mem_filter.mpr ⟨mem_univ _, this⟩)
  let W : Block := univ \ (H ∪ U)
  have hsplit : ∑ x ∈ H, deg E x + ∑ x ∈ U, deg E x + ∑ x ∈ W, deg E x = 2 * E.card := by
    rw [← sum_union hU_H.symm, ← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ _), incident_sum]
    simp only [inter_univ]
    rw [sum_congr rfl hrE, sum_const, smul_eq_mul, Nat.mul_comm]
  have hsumU : ∑ x ∈ U, deg E x = U.card * 3 := by
    rw [sum_congr rfl hU3, sum_const, smul_eq_mul]
  have hsumW : ∑ x ∈ W, deg E x = 0 := sum_eq_zero fun x hx =>
    hzero x (fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h))
      (fun h => (mem_sdiff.mp hx).2 (mem_union_right _ h))
  have hIc : I.card = 6 := by omega
  have hEc : E.card = 15 := by omega
  have hUc : U.card = 3 := by omega
  have hWc : W.card = 5 := by
    rw [show W = _ from rfl, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin, card_union_of_disjoint hU_H.symm, hhc, hUc]
  have hEeq : E = E2 L := eq_of_subset_of_card_le hEsub (by rw [h15, hEc])
  have hDsub (x : Fin 12) : deg S x ≤ deg L x :=
    card_le_card (filter_subset_filter _ (CriticalCore.sub hc))
  have h77 : 77 ≤ volume S := by
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < U.card from by omega)
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (neighbors S w).card from by
      rw [show (neighbors S w).card = deg E w from g2_nbr_card_eq_deg w]
      rw [hU3 w hw]
      decide)
    have hwH : w ∉ H := fun h => disjoint_left.mp hU_H hw h
    have hxH := hlo w hwH hx
    by_contra hlt
    exact hwH ((CriticalCore.neighbor_of_eight hc x w (neigh_sym hx)).2 (by omega) (h8 x hxH))
  have hq2 : Q.card ≤ 2 := by omega
  have hsumVol : ∑ x ∈ W, deg S x + 53 = volume S := by
    have htotal := volume_sum S
    rw [← union_sdiff_of_subset (subset_univ (H ∪ U)),
      sum_union (show Disjoint (H ∪ U) W from disjoint_sdiff),
      sum_union hU_H.symm, sum_congr rfl h8,
      sum_congr (s₂ := U) rfl (fun x hx => (mem_filter.mp hx).2),
      sum_const, sum_const, smul_eq_mul, smul_eq_mul, hhc, hUc] at htotal
    omega
  have hWzero (x : Fin 12) (hx : x ∈ W) : deg E x = 0 :=
    hzero x (fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h))
      (fun h => (mem_sdiff.mp hx).2 (mem_union_right _ h))
  have hWcap (x : Fin 12) (hx : x ∈ W) : deg L x ≤ 5 := by
    have he := frame_degree h x
    rw [← hEeq, hWzero x hx] at he
    change 2 * deg L x + deg Q x = 11 + 0 at he
    omega
  have hquota (x : Fin 12) (hx : x ∈ W) : deg S x ≤ 4 + deg Q x := by
    have he := frame_degree h x
    rw [← hEeq, hWzero x hx] at he
    change 2 * deg L x + deg Q x = 11 + 0 at he
    have := hDsub x
    omega
  have hqW := sum_le_sum fun x hx => hquota x hx
  rw [sum_add_distrib, sum_const, smul_eq_mul, hWc] at hqW
  have hqge : 4 ≤ ∑ x ∈ W, deg Q x := by omega
  have hqH : 1 ≤ ∑ x ∈ H, deg Q x := by
    have hex : ∃ x ∈ H, 6 ≤ deg E x := by
      by_contra hn
      push Not at hn
      have hh : ∑ x ∈ H, deg E x ≤ ∑ _x ∈ H, 5 :=
        sum_le_sum fun x hx => by have := hn x hx; omega
      rw [sum_const, smul_eq_mul, hhc] at hh
      omega
    obtain ⟨x, hx, h6⟩ := hex
    have hcap : deg E x ≤ 6 := by
      have hsum : 15 ≤ ∑ y ∈ H.erase x, deg E y := by
        calc
          15 = ∑ _y ∈ H.erase x, (5 : ℕ) := by rw [sum_const, smul_eq_mul, card_erase_of_mem hx, hhc]
          _ ≤ _ := sum_le_sum fun y hy => by
            have hd := h8 y (mem_of_mem_erase hy)
            have := CriticalCore.two_degree_lower hc y
            change 2 * deg S y ≤ 11 + deg E y at this
            omega
      have := add_sum_erase H (deg E) hx
      omega
    have he := frame_degree h x
    rw [← hEeq] at he
    change 2 * deg L x + deg Q x = 11 + deg E x at he
    have hq : 1 ≤ deg Q x := by omega
    exact hq.trans (single_le_sum (fun _ _ => Nat.zero_le _) hx)
  have hqTot : ∑ x : Fin 12, deg Q x = 4 * Q.card := by
    rw [incident_sum]
    simp only [inter_univ]
    rw [sum_congr rfl (fun b hb => (mem_filter.mp hb).2), sum_const, smul_eq_mul, Nat.mul_comm]
  have hqSum : ∑ x ∈ H, deg Q x + ∑ x ∈ W, deg Q x ≤ 4 * Q.card := by
    rw [← sum_union]
    · rw [← hqTot]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    · exact disjoint_left.mpr fun x hxH hxW => (mem_sdiff.mp hxW).2 (mem_union_left _ hxH)
  have hqc : Q.card = 2 := by omega
  have h77L : volume L = 77 := by omega
  have hSL : S = L := by
    apply eq_of_subset_of_card_le (CriticalCore.sub hc)
    by_contra hn
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (L \ S).card from by
      rw [card_sdiff_of_subset (CriticalCore.sub hc)]
      omega)
    have hbL := (mem_sdiff.mp hb).1
    have hbnot := (mem_sdiff.mp hb).2
    have hs : S ⊆ L.erase b := fun a ha =>
      mem_erase.mpr ⟨fun he => hbnot (he ▸ ha), CriticalCore.sub hc ha⟩
    have hle := sum_card_le_of_sub hs
    have hs' := add_sum_erase L (fun b => b.card) hbL
    have hb2 := Frame.size h b hbL
    change volume S ≤ _ at hle
    change b.card + _ = volume L at hs'
    omega
  have hnotcap : ∃ x ∈ W, deg L x < 5 := by
    by_contra hn
    push Not at hn
    have hsum : ∑ x ∈ W, (5 : ℕ) ≤ ∑ x ∈ W, deg L x := sum_le_sum hn
    rw [sum_const, smul_eq_mul, hWc, ← hSL] at hsum
    omega
  obtain ⟨x, hx, hd⟩ := hnotcap
  have he := frame_degree h x
  rw [← hEeq, hWzero x hx] at he
  change 2 * deg L x + deg Q x = 11 + 0 at he
  have hle : deg Q x ≤ Q.card := card_le_card (filter_subset _ _)
  omega

end E19FourHighPairs


open private Block Space Frame CriticalCore E2 L3 highPoints inc deg volume
  neighbors counts Frame.linear Frame.size Frame.card_le Frame.has_four
  CriticalCore.sub CriticalCore.neighbor_of_eight CriticalCore.degree_le
  CriticalCore.vertex_cover CriticalCore.high_degree_sum_pairs CriticalCore.two_degree_lower
  CriticalCore.uncolorable CriticalCore.volume_le
  g2_nbr_card_eq_deg deg_eq_E2_add_L3 sum_inc_card_sub_one_le_11 sum_card_le_of_sub
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1

open private RecoloringObstruction
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1

namespace E19FourHighProfiles

private def quads (L : Space) : Space := L.filter fun b => b.card = 4

private lemma qbounds {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hH : (highPoints S).card = 4) : 1 ≤ (quads L).card ∧ (quads L).card ≤ 5 := by
  constructor
  · obtain ⟨b,hb,h4⟩ := Frame.has_four h
    exact card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,h4⟩⟩
  · by_contra hn
    obtain ⟨R,hR,h6⟩ := exists_subset_card_eq (show 6 ≤ (quads L).card by omega)
    let H := highPoints S
    let W := univ \ H
    have hw8 : W.card = 8 := by
      rw [show W = _ from rfl, card_sdiff_of_subset (subset_univ H), card_univ,Fintype.card_fin,hH]
    have hHi : ∑ v ∈ H, deg R v ≤ 4 := by
      calc
        _ ≤ ∑ _v ∈ H, (1 : ℕ) := sum_le_sum fun v hv => by
          have hv8 : 8 ≤ deg S v := (mem_filter.mp hv).2
          have := E19FourHighQuad.degree_quad_bound h hc hR v
          omega
        _ = 4 := by simp [H,hH]
    have hsum : ∑ v ∈ H, deg R v + ∑ v ∈ W, deg R v = 24 := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ H),
        E19FourHighQuad.incident_sum]
      simp only [inter_univ]
      rw [sum_congr rfl (fun b hb => (mem_filter.mp (hR hb)).2),sum_const,smul_eq_mul,h6]
    have hd := E19FourHighQuad.dual_count
      (fun a ha b hb => Frame.linear h a (mem_filter.mp (hR ha)).1 b (mem_filter.mp (hR hb)).1) W
    rw [h6] at hd
    have hline (v : Fin 12) : 4 * deg R v ≤ 6 + deg R v * (deg R v - 1) := by
      have hv := card_le_card (show inc R v ⊆ R from filter_subset _ _)
      change deg R v ≤ R.card at hv
      rw [h6] at hv
      interval_cases deg R v <;> decide
    have hs := sum_le_sum fun v (_ : v ∈ W) => hline v
    simp only [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,hw8] at hs
    omega

private lemma budget {L S : Space} (h : Frame L) (hc : CriticalCore L S) (v : Fin 12) :
    deg S v + deg (L3 S) v + deg (quads L) v ≤ 11 := by
  let Q := quads L
  let K := L3 S
  have term (b : Block) (hb : b ∈ inc L v) :
      (if b ∈ S then 1 else 0) + (if b ∈ K then 1 else 0) +
        (if b ∈ Q then 1 else 0) ≤ b.card - 1 := by
    have hbL := (mem_filter.mp hb).1
    have hsize := Frame.size h b hbL
    by_cases hK : b ∈ K
    · have h3 : 3 ≤ b.card := (mem_filter.mp hK).2
      by_cases hQ : b ∈ Q
      · have h4 : b.card = 4 := (mem_filter.mp hQ).2
        simp only [hK,hQ,if_true]
        split_ifs <;> omega
      · simp only [hK,hQ,if_true,if_false]
        split_ifs <;> omega
    · by_cases hQ : b ∈ Q
      · have h4 : b.card = 4 := (mem_filter.mp hQ).2
        simp only [hK,hQ,if_true,if_false]
        split_ifs <;> omega
      · simp only [hK,hQ,if_false]
        split_ifs <;> omega
  have hs := sum_le_sum term
  simp only [sum_add_distrib,sum_boole,Nat.cast_id] at hs
  have replace (A : Space) (hA : A ⊆ L) :
      ((inc L v).filter fun b => b ∈ A) = inc A v := by
    ext b
    simp only [inc,mem_filter]
    constructor
    · exact fun ⟨⟨_,hv⟩,ha⟩ => ⟨ha,hv⟩
    · exact fun ⟨ha,hv⟩ => ⟨⟨hA ha,hv⟩,ha⟩
  rw [replace S (CriticalCore.sub hc),replace K ((filter_subset _ _).trans (CriticalCore.sub hc)),
    replace Q (filter_subset _ _)] at hs
  exact hs.trans (sum_inc_card_sub_one_le_11 (Frame.linear h) v)

private lemma low_neighbors {L S : Space} (hc : CriticalCore L S) {v : Fin 12}
    (hv : v ∉ highPoints S) : neighbors S v ⊆ highPoints S := by
  intro w hw
  obtain ⟨x,hx,hxpair⟩ := CriticalCore.vertex_cover hc _ (mem_filter.mp hw).2.2
  rcases mem_insert.mp hxpair with rfl | hw'
  · exact (hv hx).elim
  · exact (mem_singleton.mp hw') ▸ hx

private lemma qfive {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hH : (highPoints S).card = 4) (hq : (quads L).card = 5) :
    (∀ v ∈ highPoints S, 9 ≤ deg S v) ∧ 25 ≤ (E2 S).card := by
  let H := highPoints S
  let W := univ \ H
  let Q := quads L
  have hw8 : W.card = 8 := by
    rw [show W = _ from rfl,card_sdiff_of_subset (subset_univ H),card_univ,Fintype.card_fin,hH]
  have htot : (∑ v ∈ H, deg Q v) + (∑ v ∈ W, deg Q v) = 20 := by
    rw [← sum_union disjoint_sdiff,union_sdiff_of_subset (subset_univ H),
      E19FourHighQuad.incident_sum]
    simp only [inter_univ]
    have hQ4 (b : Block) (hb : b ∈ Q) : b.card = 4 := (mem_filter.mp hb).2
    rw [sum_congr rfl hQ4,sum_const,smul_eq_mul,show Q.card = 5 from hq]
  have hHi (v : Fin 12) (hv : v ∈ H) : deg Q v ≤ 1 := by
    have hv8 : 8 ≤ deg S v := (mem_filter.mp hv).2
    have := E19FourHighQuad.degree_quad_bound h hc (subset_refl Q) v
    omega
  have hH4 : (∑ v ∈ H, deg Q v) ≤ 4 := by
    calc
      _ ≤ ∑ _v ∈ H, (1 : ℕ) := sum_le_sum hHi
      _ = 4 := by simp [H,hH]
  have hD := E19FourHighQuad.dual_count (R := Q)
    (fun a ha b hb => Frame.linear h a (mem_filter.mp ha).1 b (mem_filter.mp hb).1) W
  change _ ≤ Q.card * (Q.card - 1) at hD
  rw [hq] at hD
  let V := W.filter fun v => deg Q v ≤ 1
  have hline (v : Fin 12) :
      4 * deg Q v + (if deg Q v ≤ 1 then 2 else 0) ≤ 6 + deg Q v * (deg Q v - 1) := by
    have hv := card_le_card (show inc Q v ⊆ Q from filter_subset _ _)
    change deg Q v ≤ Q.card at hv
    rw [hq] at hv
    interval_cases deg Q v <;> decide
  have hs := sum_le_sum fun v (_ : v ∈ W) => hline v
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,hw8] at hs
  have hVsum : (∑ v ∈ W, if deg Q v ≤ 1 then (2 : ℕ) else 0) = 2 * V.card := by
    rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_comm]
  rw [hVsum] at hs
  have hV2 : V.card ≤ 2 := by omega
  have hsize : ∀ b ∈ S, 2 ≤ b.card := fun b hb => Frame.size h b (CriticalCore.sub hc hb)
  have h83 : volume S ≤ 83 := by
    have hl := (counts h).2.2
    change 2 * volume L + (quads L).card = 3 * L.card + 66 at hl
    have hm := sum_card_le_of_sub (CriticalCore.sub hc)
    change volume S ≤ volume L at hm
    have := Frame.card_le h
    omega
  have h9 (v : Fin 12) (hv : v ∈ H) : 9 ≤ deg S v := by
    have hv8 : 8 ≤ deg S v := (mem_filter.mp hv).2
    by_contra hn
    have hd8 : deg S v = 8 := by omega
    let N := neighbors S v
    have hN (w : Fin 12) (hw : w ∈ N \ H) : w ∈ V := by
      obtain ⟨hwN,hwH⟩ := mem_sdiff.mp hw
      have hw7 := (CriticalCore.neighbor_of_eight hc v w hwN).1 h83 hd8
      have hwle : deg S w ≤ 7 := by
        by_contra hbad
        exact hwH (mem_filter.mpr ⟨mem_univ _,by omega⟩)
      have he4 := card_le_card (low_neighbors hc hwH)
      rw [show (neighbors S w).card = deg (E2 S) w from g2_nbr_card_eq_deg w,hH] at he4
      have hd := deg_eq_E2_add_L3 hsize w
      have hb := budget h hc w
      change deg S w + deg (L3 S) w + deg Q w ≤ 11 at hb
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hwH⟩,by omega⟩
    have hn2 := (card_le_card fun w hw => hN w hw).trans hV2
    have hNH : N ∩ H ⊆ H.erase v := by
      intro w hw
      obtain ⟨hwN,hwH⟩ := mem_inter.mp hw
      exact mem_erase.mpr ⟨(mem_filter.mp hwN).2.1,hwH⟩
    have hn3 := card_le_card hNH
    rw [card_erase_of_mem hv,hH] at hn3
    have hns : (N \ H).card + (N ∩ H).card = N.card := card_sdiff_add_card_inter _ _
    have he : N.card = deg (E2 S) v := g2_nbr_card_eq_deg v
    have hlo := CriticalCore.two_degree_lower hc v
    have he5 : deg (E2 S) v = 5 := by omega
    have hl := deg_eq_E2_add_L3 hsize v
    have h0 : deg Q v = 0 := by
      have hb : deg S v + deg (L3 S) v + deg Q v ≤ 11 := budget h hc v
      omega
    have hSplit := sum_erase_add H (deg Q) hv
    have hcap : (∑ w ∈ H.erase v, deg Q w) ≤ 3 := by
      calc
        _ ≤ ∑ _w ∈ H.erase v, (1 : ℕ) :=
          sum_le_sum fun w hw => hHi w (mem_of_mem_erase hw)
        _ = 3 := by simp [card_erase_of_mem hv,show H.card = 4 from hH]
    have hV0 : V.card = 0 := by omega
    have hn0 : (N \ H).card = 0 := by
      have := card_le_card fun w hw => hN w hw
      omega
    omega
  have hql (v : Fin 12) (hv : v ∈ H) : 7 + deg Q v ≤ deg (E2 S) v := by
    have hd := h9 v hv
    have hlow := CriticalCore.two_degree_lower hc v
    have hq1 := hHi v hv
    have hp := deg_eq_E2_add_L3 hsize v
    have hb : deg S v + deg (L3 S) v + deg Q v ≤ 11 := budget h hc v
    omega
  have hsum := sum_le_sum hql
  simp only [sum_add_distrib,sum_const,smul_eq_mul,show H.card = 4 from hH] at hsum
  have he := CriticalCore.high_degree_sum_pairs hc
  change 2 * (∑ v ∈ H, deg (E2 S) v) ≤ 2 * (E2 S).card + H.card * (H.card - 1) at he
  rw [show H.card = 4 from hH] at he
  exact ⟨h9, by omega⟩

end E19FourHighProfiles

namespace E19FourHighProfiles

/-- Conditions shared by the four remaining pair counts. -/
private structure Obstruction (L S : Space) : Prop where
  frame : Frame L
  core : CriticalCore L S
  four : (highPoints S).card = 4
  recoloring : RecoloringObstruction S
  two_ten : (univ.filter fun v : Fin 12 => deg S v = 10).card ≤ 2
  no_tight_square : ∀ v : Fin 4 → Fin 12, Function.Injective v →
    (∀ i : Fin 4, ({v i, v (i + 1)} : Block) ∈ S) →
    (∀ i : Fin 4, deg S (v i) + deg S (v (i + 1)) = 14) → False
  eight_low : volume S ≤ 83 → ∀ v w : Fin 12, deg S v = 8 →
    w ∈ neighbors S v \ highPoints S → deg S w = 7

private lemma high_sum {L S : Space} (hc : CriticalCore L S)
    (hH : (highPoints S).card = 4) :
    2 * (∑ v ∈ highPoints S, deg S v) ≤ 50 + (E2 S).card := by
  have hs := sum_le_sum (s := highPoints S) fun v _ => CriticalCore.two_degree_lower hc v
  simp only [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,hH] at hs
  have hp := CriticalCore.high_degree_sum_pairs hc
  rw [hH] at hp
  omega

private lemma eight_of_few {L S : Space} (hc : CriticalCore L S)
    (hH : (highPoints S).card = 4) (he : (E2 S).card ≤ 21) :
    ∃ v : Fin 12, deg S v = 8 := by
  by_contra hn
  have hl (v : Fin 12) (hv : v ∈ highPoints S) : 9 ≤ deg S v := by
    have hv8 : 8 ≤ deg S v := (mem_filter.mp hv).2
    have hvn : deg S v ≠ 8 := fun eq => hn ⟨v,eq⟩
    omega
  have hs := sum_le_sum hl
  rw [sum_const,smul_eq_mul,hH] at hs
  have hh := high_sum hc hH
  omega

private lemma eight_volume {L S : Space} (hc : CriticalCore L S)
    (hH : (highPoints S).card = 4) {v : Fin 12} (h8 : deg S v = 8) :
    77 ≤ volume S := by
  by_contra hn
  have hv : v ∈ highPoints S := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have hsub : neighbors S v ⊆ (highPoints S).erase v := by
    intro w hw
    exact mem_erase.mpr ⟨(mem_filter.mp hw).2.1,
      (CriticalCore.neighbor_of_eight hc v w hw).2 (by omega) h8⟩
  have hcap := card_le_card hsub
  rw [show (neighbors S v).card = deg (E2 S) v from g2_nbr_card_eq_deg v,
    card_erase_of_mem hv,hH] at hcap
  have := CriticalCore.two_degree_lower hc v
  omega

private lemma dense_full {L S : Space} (h : Frame L) (hc : CriticalCore L S)
    (hq : 1 ≤ (quads L).card) (hv : 84 ≤ volume S) : S = L := by
  have hcount := (counts h).2.2
  change 2 * volume L + (quads L).card = 3 * L.card + 66 at hcount
  have hcard := Frame.card_le h
  by_contra heq
  have hn : ¬ L ⊆ S := fun hSL => heq (Subset.antisymm (CriticalCore.sub hc) hSL)
  obtain ⟨b,hbL,hbS⟩ := not_subset.mp hn
  have hmono := sum_card_le_of_sub (insert_subset hbL (CriticalCore.sub hc))
  rw [sum_insert hbS] at hmono
  have hb2 := Frame.size h b hbL
  change b.card + volume S ≤ volume L at hmono
  omega

end E19FourHighProfiles

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1

open E19FourHighProfiles

/-- Eighteen frame pairs force at least two degree-eight centers. -/
def H1 : Prop := ∀ L S, Obstruction L S →
  (E2 L).card = 18 → 1 ≤ (quads L).card → (quads L).card ≤ 3 →
  (L3 L).card + (quads L).card = 16 →
  77 ≤ volume S → volume S ≤ 82 →
  (∑ v ∈ highPoints S, deg S v) ≤ 34 → False

/-- Twenty-one frame pairs force a degree-eight center. Volume 85 gives the full frame. -/
def H2 : Prop := ∀ L S, Obstruction L S →
  (E2 L).card = 21 → 1 ≤ (quads L).card → (quads L).card ≤ 4 →
  (L3 L).card + (quads L).card = 15 →
  77 ≤ volume S → (∑ v ∈ highPoints S, deg S v) ≤ 35 →
  (84 ≤ volume S → S = L ∧ volume S = 85 ∧ (quads L).card = 1) → False

/-- Twenty-four frame pairs leave ten or eleven large blocks. -/
def H3 : Prop := ∀ L S, Obstruction L S →
  (E2 L).card = 24 → 3 ≤ (quads L).card → (quads L).card ≤ 4 →
  (L3 L).card + (quads L).card = 14 →
  (∑ v ∈ highPoints S, deg S v) ≤ 37 →
  (84 ≤ volume S → S = L ∧ volume S = 84 ∧ (quads L).card = 3) → False

/-- Five quads force twenty-seven frame pairs and no degree-eight center. -/
def H4 : Prop := ∀ L S, Obstruction L S →
  (E2 L).card = 27 → (quads L).card = 5 → (L3 L).card = 8 →
  25 ≤ (E2 S).card → (∀ v ∈ highPoints S, 9 ≤ deg S v) →
  (univ.filter fun v : Fin 12 => deg S v = 10).card ≤ 1 → False

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h18 h21 h24 h27 L S h hc h13 hH hr
  have hten := E19FourHighQuad.at_most_two_ten h hc hH
  have hobs : Obstruction L S := ⟨h,hc,hH,hr,hten,E19FourHighTight.tight_cycle4 hc,
    fun h83 v w hv hw => by
      obtain ⟨hwN,hwH⟩ := mem_sdiff.mp hw
      have hlow := (CriticalCore.neighbor_of_eight hc v w hwN).1 h83 hv
      by_contra hn
      exact hwH (mem_filter.mpr ⟨mem_univ _,by omega⟩)⟩
  obtain ⟨hq1,hq5⟩ := qbounds h hc hH
  have he18 := E19FourHighPairs.at_least_eighteen_pairs h hc h13 hH
  obtain ⟨hsplit,hpairs,hvol⟩ := counts h
  change L.card + 2 * (L3 L).card + 3 * (quads L).card = 66 at hpairs
  change 2 * volume L + (quads L).card = 3 * L.card + 66 at hvol
  have hcard := Frame.card_le h
  have hmono := card_le_card (filter_subset_filter _ (CriticalCore.sub hc) :
    E2 S ⊆ E2 L)
  change (E2 S).card ≤ (E2 L).card at hmono
  have hmv := sum_card_le_of_sub (CriticalCore.sub hc)
  change volume S ≤ volume L at hmv
  have hsum := high_sum hc hH
  have hq4 (he : (E2 L).card ≤ 24) : (quads L).card ≤ 4 := by
    by_contra hn
    have hq : (quads L).card = 5 := by omega
    have := (qfive h hc hH hq).2
    omega
  rcases (show (E2 L).card = 18 ∨ (E2 L).card = 21 ∨
      (E2 L).card = 24 ∨ (E2 L).card = 27 by omega) with he | he | he | he
  · obtain ⟨v,hv⟩ := eight_of_few hc hH (by omega)
    have h77 := eight_volume hc hH hv
    exact h18 L S hobs he hq1 (by omega) (by omega) h77 (by omega) (by omega)
  · obtain ⟨v,hv⟩ := eight_of_few hc hH (by omega)
    have h77 := eight_volume hc hH hv
    refine h21 L S hobs he hq1 (hq4 (by omega)) (by omega) h77 (by omega) ?_
    intro h84
    have hSL := dense_full h hc hq1 h84
    have hsvol := congrArg volume hSL
    exact ⟨hSL,by omega,by omega⟩
  · refine h24 L S hobs he (by omega) (hq4 (by omega)) (by omega) (by omega) ?_
    intro h84
    have hSL := dense_full h hc hq1 h84
    have hsvol := congrArg volume hSL
    exact ⟨hSL,by omega,by omega⟩
  · have hq : (quads L).card = 5 := by omega
    obtain ⟨h9,h25⟩ := qfive h hc hH hq
    refine h27 L S hobs he hq (by omega) h25 h9 ?_
    by_contra hn
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show
      1 < (univ.filter fun v : Fin 12 => deg S v = 10).card by omega)
    have hle := E19FourHighQuad.few_quads_of_two_ten h hc hH hab
      (mem_filter.mp ha).2 (mem_filter.mp hb).2
    change (quads L).card ≤ 4 at hle
    omega

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
