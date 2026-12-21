import OMAReductions.R_opg_big_line_or_big_clique_in_planar_point_sets_R1
open Finset renaming mem_filter → 𝒜,mem_sdiff → 𝒥,mem_range → 𝒪,range → 𝒬,mem_image → 𝒰,mem_singleton → 𝒵,mem_insert → 𝒷,sdiff_subset → 𝒸,mem_image_of_mem → 𝒻,card_image_of_injOn → 𝒽,card_insert_of_notMem → 𝓀,card_le_card → 𝓋,exists_max_image → 𝓌,card_range → 𝓏,filter_subset → 𝓒,ssubset_iff_of_subset → 𝓖,mem_coe → 𝓗,image_subset_iff → 𝓚,exists_min_image → 𝓛,sum_range_sub → 𝓥,mem_powerset → 𝓧,card_lt_card → 𝓨,one_lt_card → 𝓪,card_sdiff_add_card_eq_card → 𝓫,mem_powersetCard → 𝓯,insert_subset → 𝓱,mem_attach → 𝓶,card_pair → 𝓹,mem_Icc → 𝓼,sum_sub_distrib → 𝔂,sum_pos' → 𝔃,sum_pos → 𝔄,sum_mul → 𝔅,sum_le_sum → 𝔇,singleton_subset_iff → 𝔈,not_nonempty_empty → 𝔉,nonempty_range_iff → 𝔊,mem_union → 𝔍,mem_product → 𝔎,mem_insert_self → 𝔏,mem_insert_of_mem → 𝔐,mem_biUnion → 𝔑,induction_on → 𝔒,exists_subset_card_eq → 𝔓,empty_subset → 𝔔,disjoint_left → 𝔖,coe_union → 𝔗,card_union_of_disjoint → 𝔘,card_singleton → 𝔙,card_powersetCard → 𝔚,card_pos → 𝔛,card_image_of_injective → 𝔜,card_eq_two → 𝔞,card_biUnion_le → 𝔟,card → 𝔡,attach_nonempty_iff → 𝔢,Icc → 𝔣
open List renaming mem_toFinset → 𝒢,getElem_mem → 𝒦,getElem?_eq_getElem → 𝒲,length_map → 𝒳,getElem_map → 𝒴,getElem_append_left → 𝒶,getLast?_eq_getElem? → 𝓂,nodup_iff_injective_getElem → 𝓃,toFinset_card_of_nodup → 𝓈,mem_iff_getElem → 𝓉,length_cons → 𝓊,mem_map → 𝓐,getElem_cons_zero → 𝓑,mem_cons → 𝓓,getElem_append_right → 𝓘,not_mem_nil → 𝓠,length_dropLast → 𝓦,getElem_cons_succ → 𝓰,length_singleton → 𝓲,getElem_dropLast → 𝓳,dropLast_subset → 𝓴,mem_singleton → 𝓷,length_append → 𝓸,mem_append → 𝓽,mem_reverse → 𝔤,mem_of_getLast? → 𝔥,length_reverse → 𝔦,length_eq_one_iff → 𝔧,getLast?_singleton → 𝔨,getLast?_isSome → 𝔩,getElem_reverse → 𝔪,getElem?_cons_zero → 𝔫
open Nat renaming lt_of_succ_lt → 𝒞,lt_of_lt_of_le → 𝒩,zero_lt_two → 𝒯,mod_lt → 𝒱,lt_trans → 𝒹,le_of_lt_succ → 𝒾,zero_lt_one → 𝓁,succ_le_of_lt → 𝓅,mul_le_mul_right → 𝓆,mod_eq_of_lt → 𝓇,sub_lt → 𝓍,add_mod → 𝓎,lt_succ_self → 𝓔,add_mul → 𝓙,find_spec → 𝓜,strong_induction_on → 𝓢,find_min → 𝓣,pow_le_pow_right → 𝓩,mod_self → 𝓬,find → 𝓮,zero_le → 𝓵,le_pred_of_lt → 𝓺,add_mod_right → 𝓻,mod_mod → 𝓾
open Option.some renaming inj → 𝒿,injEq → 𝓿
open Set renaming InjOn → 𝓭


-- Adapted from the Apache-2.0 open batch PR #187476 by claudevsmith-coder.

namespace OpgBigLineProof

open OMA.S_opg_big_line_or_big_clique_in_planar_point_sets

/-! ## Section 1: 2D Orientation, Collinearity, and Weak-5-Hole to 5-Clique Reduction -/

private abbrev Pt := ℝ × ℝ

private def orient (a b c : Pt) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private lemma orient_cyclic (a b c : Pt) : orient a b c = orient b c a := by
  unfold orient; ring

private lemma orient_cyclic' (a b c : Pt) : orient a b c = orient c a b := by
  unfold orient; ring

private lemma orient_swap23 (a b c : Pt) : orient a c b = -orient a b c := by
  unfold orient; ring

private lemma orient_swap12 (a b c : Pt) : orient b a c = -orient a b c := by
  unfold orient; ring

private lemma orient_self12 (a b : Pt) : orient a a b = 0 := by
  unfold orient; ring

private lemma orient_self23 (a b : Pt) : orient a b b = 0 := by
  unfold orient; ring

private lemma orient_self13 (a b : Pt) : orient a b a = 0 := by
  unfold orient; ring

private lemma orient_neg (a b c : Pt) : orient (-a) (-b) (-c) = orient a b c := by
  simp only [orient, Prod.fst_neg, Prod.snd_neg]; ring

private lemma orient_sum (a b c u : Pt) :
    orient a b c = orient b c u + orient c a u + orient a b u := by
  unfold orient; ring

private lemma orient_linear_comb (a b c x y u : Pt) :
    orient a b c * orient x y u =
      orient b c u * orient x y a + orient c a u * orient x y b + orient a b u * orient x y c := by
  unfold orient; ring

private lemma orient_bary1 (a b c u : Pt) :
    orient a b c * u.1 =
      orient b c u * a.1 + orient c a u * b.1 + orient a b u * c.1 := by
  unfold orient; ring

private lemma orient_bary2 (a b c u : Pt) :
    orient a b c * u.2 =
      orient b c u * a.2 + orient c a u * b.2 + orient a b u * c.2 := by
  unfold orient; ring

private lemma orient_plucker (z p x y q : Pt) :
    orient z p x * orient z y q + orient z p q * orient z x y =
      orient z p y * orient z x q := by
  unfold orient; ring

private lemma orient_affine3 (a b p q : Pt) (t : ℝ) :
    orient a b ((1 - t) • p + t • q) = (1 - t) * orient a b p + t * orient a b q := by
  simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma orient_affine1 (p q b c : Pt) (t : ℝ) :
    orient ((1 - t) • p + t • q) b c = (1 - t) * orient p b c + t * orient q b c := by
  simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma orient_affine2 (a p q c : Pt) (t : ℝ) :
    orient a ((1 - t) • p + t • q) c = (1 - t) * orient a p c + t * orient a q c := by
  simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private lemma orient_det_id (d1 d2 w : Pt) :
    d1.1 * (w.1 * d2.2 - w.2 * d2.1) =
      d2.1 * (w.1 * d1.2 - w.2 * d1.1) + w.1 * (d1.1 * d2.2 - d1.2 * d2.1) := by
  ring

private lemma orient_eq_zero_of_collinear {a b c : Pt} (h : Collinear ℝ ({a, b, c} : Set Pt)) :
    orient a b c = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at h
  rcases h with ⟨p₀, v, hp⟩
  obtain ⟨ra, ha⟩ := hp a (by simp)
  obtain ⟨rb, hb⟩ := hp b (by simp)
  obtain ⟨rc, hc⟩ := hp c (by simp)
  have ha1 : a.1 = ra * v.1 + p₀.1 := by simpa [vadd_eq_add] using congrArg Prod.fst ha
  have ha2 : a.2 = ra * v.2 + p₀.2 := by simpa [vadd_eq_add] using congrArg Prod.snd ha
  have hb1 : b.1 = rb * v.1 + p₀.1 := by simpa [vadd_eq_add] using congrArg Prod.fst hb
  have hb2 : b.2 = rb * v.2 + p₀.2 := by simpa [vadd_eq_add] using congrArg Prod.snd hb
  have hc1 : c.1 = rc * v.1 + p₀.1 := by simpa [vadd_eq_add] using congrArg Prod.fst hc
  have hc2 : c.2 = rc * v.2 + p₀.2 := by simpa [vadd_eq_add] using congrArg Prod.snd hc
  unfold orient
  rw [ha1, ha2, hb1, hb2, hc1, hc2]
  ring

private lemma collinear_of_orient_zero {a b : Pt} (hab : a ≠ b) {L : Set Pt}
    (h : ∀ p ∈ L, orient a b p = 0) : Collinear ℝ L := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun p hp => ?_⟩
  have ho : (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1) = 0 := h p hp
  by_cases h1 : b.1 - a.1 ≠ 0
  · refine ⟨(p.1 - a.1) / (b.1 - a.1), ?_⟩
    ext
    · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      field_simp [h1]; ring
    · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      have hmul : (b.1 - a.1) * (p.2 - a.2) = (b.2 - a.2) * (p.1 - a.1) := by linarith
      field_simp [h1]; linarith
  · push Not at h1
    have h2 : b.2 - a.2 ≠ 0 := by
      intro h2
      apply hab
      ext <;> linarith
    refine ⟨(p.2 - a.2) / (b.2 - a.2), ?_⟩
    have hp1 : p.1 - a.1 = 0 := by
      have : (b.2 - a.2) * (p.1 - a.1) = 0 := by rw [h1] at ho; linarith
      exact (mul_eq_zero.mp this).resolve_left h2
    ext
    · simp only [vadd_eq_add, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      rw [h1]; linarith
    · simp only [vadd_eq_add, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      field_simp [h2]; ring

private lemma eq_affine_of_orient_zero {a b u : Pt} (hab : a ≠ b) (ho : orient a b u = 0) :
    ∃ t : ℝ, u = (1 - t) • a + t • b := by
  have ho' : (b.1 - a.1) * (u.2 - a.2) - (b.2 - a.2) * (u.1 - a.1) = 0 := ho
  by_cases h1 : b.1 - a.1 ≠ 0
  · refine ⟨(u.1 - a.1) / (b.1 - a.1), ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp [h1]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have : (b.1 - a.1) * (u.2 - a.2) = (b.2 - a.2) * (u.1 - a.1) := by linarith
      field_simp [h1]; linarith
  · push Not at h1
    have h2 : b.2 - a.2 ≠ 0 := by
      intro h2; apply hab; ext <;> linarith
    have hu1 : u.1 - a.1 = 0 := by
      have : (b.2 - a.2) * (u.1 - a.1) = 0 := by rw [h1] at ho'; linarith
      exact (mul_eq_zero.mp this).resolve_left h2
    refine ⟨(u.2 - a.2) / (b.2 - a.2), ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have : b.1 = a.1 := by linarith
      rw [this]; linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp [h2]; ring

private lemma mem_openSegment_iff_param (a b u : Pt) :
    u ∈ openSegment ℝ a b ↔ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ u = (1 - t) • a + t • b := by
  constructor
  · rintro ⟨x, y, hx, hy, hxy, rfl⟩
    refine ⟨y, hy, by linarith, ?_⟩
    have hx' : x = 1 - y := by linarith
    rw [hx']
  · rintro ⟨t, ht0, ht1, rfl⟩
    exact ⟨1 - t, t, by linarith, ht0, by ring, rfl⟩

/-- Strictly convex CCW pentagon: all 10 ordered triples have positive orientation. -/
private def IsConvex5 (p0 p1 p2 p3 p4 : Pt) : Prop :=
  orient p0 p1 p2 > 0 ∧ orient p0 p1 p3 > 0 ∧ orient p0 p1 p4 > 0 ∧
  orient p0 p2 p3 > 0 ∧ orient p0 p2 p4 > 0 ∧ orient p0 p3 p4 > 0 ∧
  orient p1 p2 p3 > 0 ∧ orient p1 p2 p4 > 0 ∧ orient p1 p3 p4 > 0 ∧
  orient p2 p3 p4 > 0

private def InInt5 (p0 p1 p2 p3 p4 q : Pt) : Prop :=
  orient p0 p1 q > 0 ∧ orient p1 p2 q > 0 ∧ orient p2 p3 q > 0 ∧
  orient p3 p4 q > 0 ∧ orient p4 p0 q > 0

private def InCl5 (p0 p1 p2 p3 p4 q : Pt) : Prop :=
  orient p0 p1 q ≥ 0 ∧ orient p1 p2 q ≥ 0 ∧ orient p2 p3 q ≥ 0 ∧
  orient p3 p4 q ≥ 0 ∧ orient p4 p0 q ≥ 0

private def IsWeak5Hole (S : Finset Pt) (p0 p1 p2 p3 p4 : Pt) : Prop :=
  p0 ∈ S ∧ p1 ∈ S ∧ p2 ∈ S ∧ p3 ∈ S ∧ p4 ∈ S ∧
  IsConvex5 p0 p1 p2 p3 p4 ∧ ∀ q ∈ S, ¬ InInt5 p0 p1 p2 p3 p4 q

private def HasWeak5Hole (S : Finset Pt) : Prop :=
  ∃ p0 p1 p2 p3 p4, IsWeak5Hole S p0 p1 p2 p3 p4

private lemma isConvex5_rot {p0 p1 p2 p3 p4 : Pt} (h : IsConvex5 p0 p1 p2 p3 p4) :
    IsConvex5 p1 p2 p3 p4 p0 := by
  rcases h with ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩
  refine ⟨h123, h124, ?_, h134, ?_, ?_, h234, ?_, ?_, ?_⟩
  · rwa [orient_cyclic']
  · rwa [orient_cyclic']
  · rwa [orient_cyclic']
  · rwa [orient_cyclic']
  · rwa [orient_cyclic']
  · rwa [orient_cyclic']

private lemma inInt5_rot {p0 p1 p2 p3 p4 q : Pt} :
    InInt5 p0 p1 p2 p3 p4 q ↔ InInt5 p1 p2 p3 p4 p0 q := by
  unfold InInt5; tauto

private lemma inCl5_rot {p0 p1 p2 p3 p4 q : Pt} :
    InCl5 p0 p1 p2 p3 p4 q ↔ InCl5 p1 p2 p3 p4 p0 q := by
  unfold InCl5; tauto

private lemma isWeak5Hole_rot {S : Finset Pt} {p0 p1 p2 p3 p4 : Pt}
    (h : IsWeak5Hole S p0 p1 p2 p3 p4) : IsWeak5Hole S p1 p2 p3 p4 p0 := by
  rcases h with ⟨h0, h1, h2, h3, h4, hc, he⟩
  refine ⟨h1, h2, h3, h4, h0, isConvex5_rot hc, fun q hq hi => he q hq (inInt5_rot.mpr hi)⟩

private lemma isConvex5_replace_edge {p0 p1 p2 p3 p4 q : Pt} {t : ℝ}
    (hc : IsConvex5 p0 p1 p2 p3 p4) (ht0 : 0 < t) (ht1 : t < 1)
    (hq : q = (1 - t) • p0 + t • p1) :
    IsConvex5 q p1 p2 p3 p4 := by
  rcases hc with ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩
  subst hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h123, h124, h134, h234⟩
  · rw [orient_affine1, orient_self12]; nlinarith
  · rw [orient_affine1, orient_self12]; nlinarith
  · rw [orient_affine1, orient_self12]; nlinarith
  · rw [orient_affine1]; nlinarith
  · rw [orient_affine1]; nlinarith
  · rw [orient_affine1]; nlinarith

private lemma inCl5_mono_edge {p0 p1 p2 p3 p4 q u : Pt} {t : ℝ}
    (hc : IsConvex5 p0 p1 p2 p3 p4) (ht0 : 0 < t) (ht1 : t < 1)
    (hq : q = (1 - t) • p0 + t • p1) (hu : InCl5 q p1 p2 p3 p4 u) :
    InCl5 p0 p1 p2 p3 p4 u := by
  rcases hc with ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩
  rcases hu with ⟨hu0, hu1, hu2, hu3, hu4⟩
  have hc' := isConvex5_replace_edge ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩
    ht0 ht1 hq
  have h40q : orient p4 p0 q > 0 := by
    rw [hq, orient_affine3, orient_self23, orient_cyclic]; nlinarith
  have h401 : orient p4 p0 p1 > 0 := by rwa [orient_cyclic]
  have h402 : orient p4 p0 p2 > 0 := by rwa [orient_cyclic]
  have h403 : orient p4 p0 p3 > 0 := by rwa [orient_cyclic]
  have h404 : orient p4 p0 p4 = 0 := orient_self13 p4 p0
  have h01u : orient p0 p1 u ≥ 0 := by
    rw [hq, orient_affine1, orient_self12] at hu0; nlinarith
  have h40u : orient p4 p0 u ≥ 0 := by
    by_cases hq2 : orient q p2 u ≤ 0
    · have hid := orient_linear_comb q p1 p2 p4 p0 u
      have h2qu : orient p2 q u ≥ 0 := by rw [orient_swap12]; linarith
      nlinarith [hc'.1]
    · push Not at hq2
      by_cases hq3 : orient q p3 u ≤ 0
      · have hid := orient_linear_comb q p2 p3 p4 p0 u
        have h3qu : orient p3 q u ≥ 0 := by rw [orient_swap12]; linarith
        nlinarith [hc'.2.2.2.1]
      · push Not at hq3
        have hid := orient_linear_comb q p3 p4 p4 p0 u
        nlinarith [hc'.2.2.2.2.2.1]
  exact ⟨h01u, hu1, hu2, hu3, h40u⟩

private lemma inInt5_mono_edge {p0 p1 p2 p3 p4 q u : Pt} {t : ℝ}
    (hc : IsConvex5 p0 p1 p2 p3 p4) (ht0 : 0 < t) (ht1 : t < 1)
    (hq : q = (1 - t) • p0 + t • p1) (hu : InInt5 q p1 p2 p3 p4 u) :
    InInt5 p0 p1 p2 p3 p4 u := by
  rcases hc with ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩
  rcases hu with ⟨hu0, hu1, hu2, hu3, hu4⟩
  have hc' := isConvex5_replace_edge ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩
    ht0 ht1 hq
  have h40q : orient p4 p0 q > 0 := by
    rw [hq, orient_affine3, orient_self23, orient_cyclic]; nlinarith
  have h401 : orient p4 p0 p1 > 0 := by rwa [orient_cyclic]
  have h402 : orient p4 p0 p2 > 0 := by rwa [orient_cyclic]
  have h403 : orient p4 p0 p3 > 0 := by rwa [orient_cyclic]
  have h404 : orient p4 p0 p4 = 0 := orient_self13 p4 p0
  have h01u : orient p0 p1 u > 0 := by
    rw [hq, orient_affine1, orient_self12] at hu0; nlinarith
  have h40u : orient p4 p0 u > 0 := by
    by_cases hq2 : orient q p2 u ≤ 0
    · have hid := orient_linear_comb q p1 p2 p4 p0 u
      have h2qu : orient p2 q u ≥ 0 := by rw [orient_swap12]; linarith
      nlinarith [hc'.1]
    · push Not at hq2
      by_cases hq3 : orient q p3 u ≤ 0
      · have hid := orient_linear_comb q p2 p3 p4 p0 u
        have h3qu : orient p3 q u ≥ 0 := by rw [orient_swap12]; linarith
        nlinarith [hc'.2.2.2.1]
      · push Not at hq3
        have hid := orient_linear_comb q p3 p4 p4 p0 u
        nlinarith [hc'.2.2.2.2.2.1]
  exact ⟨h01u, hu1, hu2, hu3, h40u⟩

private lemma weak5Hole_to_strong5Hole {S : Finset Pt} (hw : HasWeak5Hole S) :
    ∃ p0 p1 p2 p3 p4, IsWeak5Hole S p0 p1 p2 p3 p4 ∧
      ∀ q ∈ S, InCl5 p0 p1 p2 p3 p4 q → q = p0 ∨ q = p1 ∨ q = p2 ∨ q = p3 ∨ q = p4 := by
  classical
  have hhex : ∃ n, ∃ p0 p1 p2 p3 p4, IsWeak5Hole S p0 p1 p2 p3 p4 ∧
      (S.filter (InCl5 p0 p1 p2 p3 p4)).card = n := by
    rcases hw with ⟨p0, p1, p2, p3, p4, h⟩
    exact ⟨_, p0, p1, p2, p3, p4, h, rfl⟩
  let m : ℕ := 𝓮        hhex
  have hm_spec : ∃ p0 p1 p2 p3 p4, IsWeak5Hole S p0 p1 p2 p3 p4 ∧
      (S.filter (InCl5 p0 p1 p2 p3 p4)).card = m := 𝓜             hhex
  rcases hm_spec with ⟨p0, p1, p2, p3, p4, hw0, hcard⟩
  refine ⟨p0, p1, p2, p3, p4, hw0, fun q hq hcl => ?_⟩
  by_contra hne
  push Not at hne
  have hstep : ∀ (a0 a1 a2 a3 a4 : Pt), IsWeak5Hole S a0 a1 a2 a3 a4 →
      (S.filter (InCl5 a0 a1 a2 a3 a4)).card = m →
      InCl5 a0 a1 a2 a3 a4 q → orient a0 a1 q = 0 →
      q ≠ a0 → q ≠ a1 → False := by
    intro a0 a1 a2 a3 a4 hwa hca hcla h01 hqa0 hqa1
    rcases hwa with ⟨ha0, ha1, ha2, ha3, ha4, hc, hemp⟩
    have ha01 : a0 ≠ a1 := by
      intro h; subst h; linarith [hc.1, orient_self12 a0 a2]
    obtain ⟨t, hqt⟩ := eq_affine_of_orient_zero ha01 h01
    have h401 : orient a4 a0 a1 > 0 := by rw [orient_cyclic]; exact hc.2.2.1
    have h120 : orient a1 a2 a0 > 0 := by rw [orient_cyclic']; exact hc.1
    have ht_nonneg : 0 ≤ t := by
      have h40q := hcla.2.2.2.2
      rw [hqt, orient_affine3, orient_self23] at h40q
      nlinarith
    have ht_le_one : t ≤ 1 := by
      have h12q := hcla.2.1
      rw [hqt, orient_affine3, orient_self13] at h12q
      nlinarith
    have ht0 : 0 < t := by
      rcases eq_or_lt_of_le ht_nonneg with rfl | h
      · exfalso; apply hqa0; simp [hqt]
      · exact h
    have ht1 : t < 1 := by
      rcases eq_or_lt_of_le ht_le_one with rfl | h
      · exfalso; apply hqa1; simp [hqt]
      · exact h
    have hw' : IsWeak5Hole S q a1 a2 a3 a4 :=
      ⟨hq, ha1, ha2, ha3, ha4, isConvex5_replace_edge hc ht0 ht1 hqt,
        fun u hu hi => hemp u hu (inInt5_mono_edge hc ht0 ht1 hqt hi)⟩
    have hsub : S.filter (InCl5 q a1 a2 a3 a4) ⊂ S.filter (InCl5 a0 a1 a2 a3 a4) := by
      rw [𝓖                           ]
      · refine ⟨a0, ?_, ?_⟩
        · simp only [𝒜                ]
          refine ⟨ha0, ?_, ?_, ?_, ?_, ?_⟩
          · rw [orient_self13]
          · exact le_of_lt h120
          · rw [orient_cyclic']; exact le_of_lt hc.2.2.2.1
          · rw [orient_cyclic']; exact le_of_lt hc.2.2.2.2.2.1
          · rw [orient_self23]
        · simp only [𝒜                , not_and]
          intro _ hcl'
          have h4q0 := hcl'.2.2.2.2
          rw [hqt, orient_affine2, orient_self23, orient_swap23] at h4q0
          nlinarith
      · intro u hu
        simp only [𝒜                ] at hu ⊢
        exact ⟨hu.1, inCl5_mono_edge hc ht0 ht1 hqt hu.2⟩
    have hlt : (S.filter (InCl5 q a1 a2 a3 a4)).card < m := by
      rw [← hca]; exact 𝓨                   hsub
    exact 𝓣            hhex hlt ⟨q, a1, a2, a3, a4, hw', rfl⟩
  have hnotint : ¬ InInt5 p0 p1 p2 p3 p4 q := hw0.2.2.2.2.2.2 q hq
  unfold InInt5 at hnotint
  have hcard_rot : ∀ a0 a1 a2 a3 a4,
      (S.filter (InCl5 a1 a2 a3 a4 a0)).card = (S.filter (InCl5 a0 a1 a2 a3 a4)).card := by
    intro a0 a1 a2 a3 a4
    congr 1; ext u; simp only [𝒜                ]; rw [← inCl5_rot]
  rcases eq_or_lt_of_le hcl.1 with h0 | h0
  · exact hstep p0 p1 p2 p3 p4 hw0 hcard hcl h0.symm hne.1 hne.2.1
  rcases eq_or_lt_of_le hcl.2.1 with h1 | h1
  · exact hstep p1 p2 p3 p4 p0 (isWeak5Hole_rot hw0) (by rw [hcard_rot, hcard])
      (inCl5_rot.mp hcl) h1.symm hne.2.1 hne.2.2.1
  rcases eq_or_lt_of_le hcl.2.2.1 with h2 | h2
  · exact hstep p2 p3 p4 p0 p1 (isWeak5Hole_rot (isWeak5Hole_rot hw0))
      (by rw [hcard_rot, hcard_rot, hcard])
      (inCl5_rot.mp (inCl5_rot.mp hcl)) h2.symm hne.2.2.1 hne.2.2.2.1
  rcases eq_or_lt_of_le hcl.2.2.2.1 with h3 | h3
  · exact hstep p3 p4 p0 p1 p2 (isWeak5Hole_rot (isWeak5Hole_rot (isWeak5Hole_rot hw0)))
      (by rw [hcard_rot, hcard_rot, hcard_rot, hcard])
      (inCl5_rot.mp (inCl5_rot.mp (inCl5_rot.mp hcl))) h3.symm hne.2.2.2.1 hne.2.2.2.2
  rcases eq_or_lt_of_le hcl.2.2.2.2 with h4 | h4
  · exact hstep p4 p0 p1 p2 p3
      (isWeak5Hole_rot (isWeak5Hole_rot (isWeak5Hole_rot (isWeak5Hole_rot hw0))))
      (by rw [hcard_rot, hcard_rot, hcard_rot, hcard_rot, hcard])
      (inCl5_rot.mp (inCl5_rot.mp (inCl5_rot.mp (inCl5_rot.mp hcl)))) h4.symm hne.2.2.2.2 hne.1
  exact hnotint ⟨h0, h1, h2, h3, h4⟩

private lemma weak5Hole_to_clique {S : Finset Pt} {k : ℕ} (hk : k ≤ 5) (hw : HasWeak5Hole S) :
    ∃ K ⊆ S, k ≤ K.card ∧ ∀ v ∈ K, ∀ w ∈ K, v ≠ w → Visible S v w := by
  classical
  obtain ⟨p0, p1, p2, p3, p4, ⟨h0, h1, h2, h3, h4, hc, _⟩, hstr⟩ := weak5Hole_to_strong5Hole hw
  rcases hc with ⟨h012, h013, h014, h023, h024, h034, h123, h124, h134, h234⟩
  have hne : p0 ≠ p1 ∧ p0 ≠ p2 ∧ p0 ≠ p3 ∧ p0 ≠ p4 ∧
      p1 ≠ p2 ∧ p1 ≠ p3 ∧ p1 ≠ p4 ∧ p2 ≠ p3 ∧ p2 ≠ p4 ∧ p3 ≠ p4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; linarith [orient_self12 p0 p2]
    · rintro rfl; linarith [orient_self13 p0 p1]
    · rintro rfl; linarith [orient_self13 p0 p1]
    · rintro rfl; linarith [orient_self13 p0 p1]
    · rintro rfl; linarith [orient_self23 p0 p1]
    · rintro rfl; linarith [orient_self23 p0 p1]
    · rintro rfl; linarith [orient_self23 p0 p1]
    · rintro rfl; linarith [orient_self23 p0 p2]
    · rintro rfl; linarith [orient_self23 p0 p2]
    · rintro rfl; linarith [orient_self23 p0 p3]
  let K5 : Finset Pt := {p0, p1, p2, p3, p4}
  have hK5_sub : K5 ⊆ S := by
    intro x hx
    simp only [K5, 𝒷                , 𝒵                   ] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hK5_card : K5.card = 5 := by
    simp only [K5]
    rw [𝓀                           , 𝓀                           ,
        𝓀                           , 𝓀                           , 𝔙                    ]
    · simp only [𝒵                   ]; exact hne.2.2.2.2.2.2.2.2.2
    · simp only [𝒷                , 𝒵                   , not_or]
      exact ⟨hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.1⟩
    · simp only [𝒷                , 𝒵                   , not_or]
      exact ⟨hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1⟩
    · simp only [𝒷                , 𝒵                   , not_or]
      exact ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1⟩
  have hK5_inCl : ∀ v ∈ K5, InCl5 p0 p1 p2 p3 p4 v := by
    intro v hv
    simp only [K5, 𝒷                , 𝒵                   ] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · refine ⟨by rw [orient_self13], by rw [orient_cyclic']; linarith,
        by rw [orient_cyclic']; linarith, by rw [orient_cyclic']; linarith,
        by rw [orient_self23]⟩
    · refine ⟨by rw [orient_self23], by rw [orient_self13], by rw [orient_cyclic']; linarith,
        by rw [orient_cyclic']; linarith, by rw [orient_cyclic]; linarith⟩
    · refine ⟨by linarith, by rw [orient_self23], by rw [orient_self13],
        by rw [orient_cyclic']; linarith, by rw [orient_cyclic]; linarith⟩
    · refine ⟨by linarith, by linarith, by rw [orient_self23],
        by rw [orient_self13], by rw [orient_cyclic]; linarith⟩
    · refine ⟨by linarith, by linarith, by linarith,
        by rw [orient_self23], by rw [orient_self13]⟩
  have hK5_no3 : ∀ a ∈ K5, ∀ b ∈ K5, ∀ c ∈ K5, a ≠ b → b ≠ c → a ≠ c → orient a b c ≠ 0 := by
    have hperm : ∀ x y z : Pt, orient x y z > 0 →
        orient x y z ≠ 0 ∧ orient x z y ≠ 0 ∧ orient y x z ≠ 0 ∧
        orient y z x ≠ 0 ∧ orient z x y ≠ 0 ∧ orient z y x ≠ 0 := fun x y z h =>
      ⟨ne_of_gt h,
       by rw [orient_swap23]; linarith,
       by rw [orient_swap12]; linarith,
       by rw [← orient_cyclic]; exact ne_of_gt h,
       by rw [← orient_cyclic']; exact ne_of_gt h,
       by intro h0'; unfold orient at h h0'; linarith⟩
    intro a ha b hb c hc' hab hbc hac
    simp only [K5, 𝒷                , 𝒵                   ] at ha hb hc'
    rcases ha with ha | ha | ha | ha | ha <;>
    rcases hb with hb | hb | hb | hb | hb <;>
    rcases hc' with hc' | hc' | hc' | hc' | hc' <;>
    simp only [ha, hb, hc'] at hab hbc hac ⊢ <;>
    try (exfalso; first | exact hab rfl | exact hbc rfl | exact hac rfl)
    · exact (hperm _ _ _ h012).1
    · exact (hperm _ _ _ h013).1
    · exact (hperm _ _ _ h014).1
    · exact (hperm _ _ _ h012).2.1
    · exact (hperm _ _ _ h023).1
    · exact (hperm _ _ _ h024).1
    · exact (hperm _ _ _ h013).2.1
    · exact (hperm _ _ _ h023).2.1
    · exact (hperm _ _ _ h034).1
    · exact (hperm _ _ _ h014).2.1
    · exact (hperm _ _ _ h024).2.1
    · exact (hperm _ _ _ h034).2.1
    · exact (hperm _ _ _ h012).2.2.1
    · exact (hperm _ _ _ h013).2.2.1
    · exact (hperm _ _ _ h014).2.2.1
    · exact (hperm _ _ _ h012).2.2.2.1
    · exact (hperm _ _ _ h123).1
    · exact (hperm _ _ _ h124).1
    · exact (hperm _ _ _ h013).2.2.2.1
    · exact (hperm _ _ _ h123).2.1
    · exact (hperm _ _ _ h134).1
    · exact (hperm _ _ _ h014).2.2.2.1
    · exact (hperm _ _ _ h124).2.1
    · exact (hperm _ _ _ h134).2.1
    · exact (hperm _ _ _ h012).2.2.2.2.1
    · exact (hperm _ _ _ h023).2.2.1
    · exact (hperm _ _ _ h024).2.2.1
    · exact (hperm _ _ _ h012).2.2.2.2.2
    · exact (hperm _ _ _ h123).2.2.1
    · exact (hperm _ _ _ h124).2.2.1
    · exact (hperm _ _ _ h023).2.2.2.1
    · exact (hperm _ _ _ h123).2.2.2.1
    · exact (hperm _ _ _ h234).1
    · exact (hperm _ _ _ h024).2.2.2.1
    · exact (hperm _ _ _ h124).2.2.2.1
    · exact (hperm _ _ _ h234).2.1
    · exact (hperm _ _ _ h013).2.2.2.2.1
    · exact (hperm _ _ _ h023).2.2.2.2.1
    · exact (hperm _ _ _ h034).2.2.1
    · exact (hperm _ _ _ h013).2.2.2.2.2
    · exact (hperm _ _ _ h123).2.2.2.2.1
    · exact (hperm _ _ _ h134).2.2.1
    · exact (hperm _ _ _ h023).2.2.2.2.2
    · exact (hperm _ _ _ h123).2.2.2.2.2
    · exact (hperm _ _ _ h234).2.2.1
    · exact (hperm _ _ _ h034).2.2.2.1
    · exact (hperm _ _ _ h134).2.2.2.1
    · exact (hperm _ _ _ h234).2.2.2.1
    · exact (hperm _ _ _ h014).2.2.2.2.1
    · exact (hperm _ _ _ h024).2.2.2.2.1
    · exact (hperm _ _ _ h034).2.2.2.2.1
    · exact (hperm _ _ _ h014).2.2.2.2.2
    · exact (hperm _ _ _ h124).2.2.2.2.1
    · exact (hperm _ _ _ h134).2.2.2.2.1
    · exact (hperm _ _ _ h024).2.2.2.2.2
    · exact (hperm _ _ _ h124).2.2.2.2.2
    · exact (hperm _ _ _ h234).2.2.2.2.1
    · exact (hperm _ _ _ h034).2.2.2.2.2
    · exact (hperm _ _ _ h134).2.2.2.2.2
    · exact (hperm _ _ _ h234).2.2.2.2.2
  have hK5_vis : ∀ v ∈ K5, ∀ w ∈ K5, v ≠ w → Visible S v w := by
    intro v hv w hw hvw u hu hseg
    rw [mem_openSegment_iff_param] at hseg
    rcases hseg with ⟨t, ht0, ht1, rfl⟩
    have hvcl := hK5_inCl v hv
    have hwcl := hK5_inCl w hw
    have hucl : InCl5 p0 p1 p2 p3 p4 ((1 - t) • v + t • w) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [orient_affine3] <;>
        nlinarith [hvcl.1, hvcl.2.1, hvcl.2.2.1, hvcl.2.2.2.1, hvcl.2.2.2.2,
                   hwcl.1, hwcl.2.1, hwcl.2.2.1, hwcl.2.2.2.1, hwcl.2.2.2.2]
    have huK : (1 - t) • v + t • w ∈ K5 := by
      have hor := hstr _ hu hucl
      simp only [K5, 𝒷                , 𝒵                   ]
      exact hor
    have hne1 : (1 - t) • v + t • w ≠ v := by
      intro heq
      have : t • (w - v) = 0 := by
        ext
        · have := congrArg Prod.fst heq; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
          simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul, Prod.fst_zero]; linarith
        · have := congrArg Prod.snd heq; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
          simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul, Prod.snd_zero]; linarith
      rcases smul_eq_zero.mp this with h0' | h0'
      · linarith
      · exact hvw (sub_eq_zero.mp h0').symm
    have hne2 : (1 - t) • v + t • w ≠ w := by
      intro heq
      have : (1 - t) • (v - w) = 0 := by
        ext
        · have := congrArg Prod.fst heq; simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this
          simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul, Prod.fst_zero]; linarith
        · have := congrArg Prod.snd heq; simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at this
          simp only [Prod.smul_snd, Prod.snd_sub, smul_eq_mul, Prod.snd_zero]; linarith
      rcases smul_eq_zero.mp this with h0' | h0'
      · linarith
      · exact hvw (sub_eq_zero.mp h0')
    have ho0 : orient v w ((1 - t) • v + t • w) = 0 := by
      rw [orient_affine3, orient_self13, orient_self23]; ring
    exact hK5_no3 v hv w hw _ huK hvw hne2.symm hne1.symm ho0
  obtain ⟨K, hKsub, hKcard⟩ := 𝔓                            (by omega : k ≤ K5.card)
  exact ⟨K, hKsub.trans hK5_sub, hKcard.ge,
    fun v hv w hw hvw => hK5_vis v (hKsub hv) w (hKsub hw) hvw⟩

/-! ## Section 2: General Position Extraction & Erdős-Szekeres Cups-Caps -/

private def InGenPos (G : Finset Pt) : Prop :=
  ∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, a ≠ b → b ≠ c → a ≠ c → orient a b c ≠ 0

private lemma exists_genPos_or_collinear (ℓ M : ℕ) (hℓ : 3 ≤ ℓ) (S : Finset Pt)
    (hS : (ℓ - 3) * (M - 1).choose 2 + M ≤ S.card)
    (hno : ∀ L ⊆ S, ℓ ≤ L.card → ¬ Collinear ℝ (L : Set Pt)) :
    ∃ G ⊆ S, M ≤ G.card ∧ InGenPos G := by
  classical
  let GP := S.powerset.filter InGenPos
  have hGP_ne : GP.Nonempty := ⟨∅, by
    simp only [GP, 𝒜                , 𝓧                  ]
    exact ⟨𝔔                   _, fun _ ha => by simp at ha⟩⟩
  obtain ⟨G, hGmem, hGmax⟩ := 𝓌                       GP 𝔡           hGP_ne
  simp only [GP, 𝒜                , 𝓧                  ] at hGmem
  rcases hGmem with ⟨hGsub, hGgp⟩
  refine ⟨G, hGsub, ?_, hGgp⟩
  by_contra hlt
  push Not at hlt
  have hG_le : G.card ≤ M - 1 := by omega
  have hcov : S \ G ⊆ (G.powersetCard 2).biUnion (fun P =>
      (S \ G).filter (fun p => ∀ a ∈ P, ∀ b ∈ P, orient a b p = 0)) := by
    intro p hp
    rw [𝒥               ] at hp
    have hnotgp : ¬ InGenPos (insert p G) := by
      intro hgp'
      have hmem' : insert p G ∈ GP := by
        simp only [GP, 𝒜                , 𝓧                  ]
        exact ⟨𝓱                    hp.1 hGsub, hgp'⟩
      have hle := hGmax _ hmem'
      rw [𝓀                            hp.2] at hle
      omega
    unfold InGenPos at hnotgp
    push Not at hnotgp
    rcases hnotgp with ⟨a, ha, b, hb, c, hc, hab, hbc, hac, ho⟩
    simp only [𝒷                ] at ha hb hc
    have hexpair : ∃ x ∈ G, ∃ y ∈ G, x ≠ y ∧ orient x y p = 0 := by
      rcases ha with rfl | ha' <;> rcases hb with rfl | hb' <;> rcases hc with rfl | hc'
      · exact absurd rfl hab
      · exact absurd rfl hab
      · exact absurd rfl hac
      · exact ⟨b, hb', c, hc', hbc, by rw [orient_cyclic']; exact ho⟩
      · exact absurd rfl hbc
      · exact ⟨a, ha', c, hc', hac, by rw [orient_swap23]; linarith⟩
      · exact ⟨a, ha', b, hb', hab, ho⟩
      · exact absurd ho (hGgp a ha' b hb' c hc' hab hbc hac)
    rcases hexpair with ⟨x, hx, y, hy, hxy, hoxy⟩
    rw [𝔑                 ]
    refine ⟨{x, y}, ?_, ?_⟩
    · rw [𝓯                      ]
      exact ⟨𝓱                    hx (𝔈.mpr                           hy), 𝓹                hxy⟩
    · simp only [𝒜                , 𝒥               , 𝒷                , 𝒵                   ]
      refine ⟨hp, ?_⟩
      rintro u (hu | hu) v (hv | hv) <;> rw [hu, hv]
      · exact orient_self12 x p
      · exact hoxy
      · rw [orient_swap12]; linarith
      · exact orient_self12 y p
  have hfiber : ∀ P ∈ G.powersetCard 2,
      ((S \ G).filter (fun p => ∀ a ∈ P, ∀ b ∈ P, orient a b p = 0)).card ≤ ℓ - 3 := by
    intro P hP
    rw [𝓯                      ] at hP
    obtain ⟨a, b, hab, rfl⟩ := 𝔞.mp                  hP.2
    let F := (S \ G).filter (fun p => ∀ u ∈ ({a, b} : Finset Pt), ∀ v ∈ ({a, b} : Finset Pt),
      orient u v p = 0)
    have hLsub : F ∪ {a, b} ⊆ S := by
      intro x hx
      rw [𝔍               ] at hx
      rcases hx with hx | hx
      · exact (𝒥.mp                (𝒜.mp                 hx).1).1
      · exact hGsub (hP.1 hx)
    have hdisj : Disjoint F {a, b} := by
      rw [𝔖                   ]
      intro x hxF hxab
      have hxnotG : x ∉ G := (𝒥.mp                (𝒜.mp                 hxF).1).2
      exact hxnotG (hP.1 hxab)
    have hcol : Collinear ℝ ((F ∪ {a, b} : Finset Pt) : Set Pt) := by
      refine collinear_of_orient_zero hab (fun p hp => ?_)
      simp only [𝔗               , Set.mem_union, 𝓗             ] at hp
      rcases hp with hp | hp
      · exact (𝒜.mp                 hp).2 a (by simp) b (by simp)
      · simp only [𝒷                , 𝒵                   ] at hp
        rcases hp with hp | hp <;> rw [hp]
        · exact orient_self13 a b
        · exact orient_self23 a b
    have hlt_l : (F ∪ {a, b}).card < ℓ := by
      by_contra hge; push Not at hge
      exact hno _ hLsub hge hcol
    rw [𝔘                             hdisj, 𝓹                hab] at hlt_l
    have hFcard : F.card ≤ ℓ - 3 := by omega
    exact hFcard
  have hsdiff : (S \ G).card ≤ (G.card.choose 2) * (ℓ - 3) := by
    calc (S \ G).card
        ≤ ((G.powersetCard 2).biUnion _).card := 𝓋                   hcov
      _ ≤ ∑ P ∈ G.powersetCard 2,
            ((S \ G).filter (fun p => ∀ a ∈ P, ∀ b ∈ P, orient a b p = 0)).card :=
            𝔟                     
      _ ≤ ∑ _P ∈ G.powersetCard 2, (ℓ - 3) := 𝔇                 hfiber
      _ = (G.powersetCard 2).card * (ℓ - 3) := by simp
      _ = (G.card.choose 2) * (ℓ - 3) := by rw [𝔚                       ]
  have hchoose : G.card.choose 2 ≤ (M - 1).choose 2 := Nat.choose_le_choose 2 hG_le
  have hcard_eq : S.card = G.card + (S \ G).card := by
    have := 𝓫                                  hGsub
    omega
  have hbound : (G.card.choose 2) * (ℓ - 3) ≤ (ℓ - 3) * (M - 1).choose 2 := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hchoose
  omega

/-- Shear map preserving `orient` identically. -/
private def shear (m : ℝ) (p : Pt) : Pt := (p.1 + m * p.2, p.2)

private lemma orient_shear (m : ℝ) (a b c : Pt) :
    orient (shear m a) (shear m b) (shear m c) = orient a b c := by
  unfold orient shear; ring

private lemma shear_inj (m : ℝ) : Function.Injective (shear m) := by
  intro a b h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [shear] at h1 h2
  rw [h2] at h1
  ext <;> linarith

private lemma exists_shear_distinct_x (G : Finset Pt) :
    ∃ m : ℝ, ∀ a ∈ G, ∀ b ∈ G, a ≠ b → (shear m a).1 ≠ (shear m b).1 := by
  classical
  let bad : Finset ℝ := (G.product G).image (fun p => -(p.1.1 - p.2.1) / (p.1.2 - p.2.2))
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset bad
  refine ⟨m, fun a ha b hb hab heq => ?_⟩
  simp only [shear] at heq
  by_cases hy : a.2 - b.2 = 0
  · have h2 : a.2 = b.2 := by linarith
    rw [h2] at heq
    apply hab; ext <;> linarith
  · apply hm
    rw [𝒰               ]
    refine ⟨(a, b), 𝔎.mpr                  ⟨ha, hb⟩, ?_⟩
    field_simp [hy]; linarith

private def IsCup (P : Finset Pt) (n : ℕ) (L : List Pt) : Prop :=
  L.length = n ∧ (∀ p ∈ L, p ∈ P) ∧
  (∀ i (hi : i + 1 < L.length), L[i].1 < L[i + 1].1) ∧
  (∀ i (hi : i + 2 < L.length), orient L[i] L[i + 1] L[i + 2] > 0)

private def IsCap (P : Finset Pt) (n : ℕ) (L : List Pt) : Prop :=
  L.length = n ∧ (∀ p ∈ L, p ∈ P) ∧
  (∀ i (hi : i + 1 < L.length), L[i].1 < L[i + 1].1) ∧
  (∀ i (hi : i + 2 < L.length), orient L[i] L[i + 1] L[i + 2] < 0)

private lemma cups_caps_step : ∀ s a b : ℕ, a + b = s → 2 ≤ a → 2 ≤ b →
    ∀ P : Finset Pt, InGenPos P → (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1) →
    (a + b - 4).choose (a - 2) + 1 ≤ P.card →
    (∃ C, IsCup P a C) ∨ (∃ D, IsCap P b D) := by
  intro s
  induction s using 𝓢                       with
  | h s ih =>
    intro a b hab ha hb P hgp hdx hcard
    by_cases ha2 : a = 2
    · subst ha2
      have h2 : 2 ≤ P.card := by
        simp only [Nat.sub_self, Nat.choose_zero_right] at hcard
        omega
      obtain ⟨p, hp, q, hq, hpq⟩ := 𝓪.mp                  (by omega : 1 < P.card)
      have hxne : p.1 ≠ q.1 := hdx p hp q hq hpq
      rcases lt_or_gt_of_ne hxne with hlt | hgt
      · left; refine ⟨[p, q], rfl, ?_, ?_, ?_⟩
        · intro x hx; simp only [𝓓            , 𝓠               , or_false] at hx
          rcases hx with rfl | rfl <;> assumption
        · intro i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; exact hlt
        · intro i hi; simp at hi
      · left; refine ⟨[q, p], rfl, ?_, ?_, ?_⟩
        · intro x hx; simp only [𝓓            , 𝓠               , or_false] at hx
          rcases hx with rfl | rfl <;> assumption
        · intro i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; exact hgt
        · intro i hi; simp at hi
    by_cases hb2 : b = 2
    · subst hb2
      have h2 : 2 ≤ P.card := by
        have hch : (a + 2 - 4).choose (a - 2) = 1 := by
          have : a + 2 - 4 = a - 2 := by omega
          rw [this, Nat.choose_self]
        omega
      obtain ⟨p, hp, q, hq, hpq⟩ := 𝓪.mp                  (by omega : 1 < P.card)
      have hxne : p.1 ≠ q.1 := hdx p hp q hq hpq
      rcases lt_or_gt_of_ne hxne with hlt | hgt
      · right; refine ⟨[p, q], rfl, ?_, ?_, ?_⟩
        · intro x hx; simp only [𝓓            , 𝓠               , or_false] at hx
          rcases hx with rfl | rfl <;> assumption
        · intro i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; exact hlt
        · intro i hi; simp at hi
      · right; refine ⟨[q, p], rfl, ?_, ?_, ?_⟩
        · intro x hx; simp only [𝓓            , 𝓠               , or_false] at hx
          rcases hx with rfl | rfl <;> assumption
        · intro i hi
          have hi0 : i = 0 := by simp at hi; omega
          subst hi0; exact hgt
        · intro i hi; simp at hi
    have ha3 : 3 ≤ a := by omega
    have hb3 : 3 ≤ b := by omega
    classical
    let E := P.filter (fun p => ∃ C, IsCup P (a - 1) C ∧ C.getLast? = some p)
    have hEsub : E ⊆ P := 𝓒                    _ _
    have hpascal : (a + b - 4).choose (a - 2) =
        (a - 1 + b - 4).choose (a - 3) + (a + (b - 1) - 4).choose (a - 2) := by
      have h1 : a + b - 4 = (a + b - 5) + 1 := by omega
      have h2 : a - 2 = (a - 3) + 1 := by omega
      have h3 : a - 1 + b - 4 = a + b - 5 := by omega
      have h4 : a + (b - 1) - 4 = a + b - 5 := by omega
      rw [h1, h2, h3, h4, Nat.choose_succ_succ]
    by_cases hPE : (a - 1 + b - 4).choose (a - 3) + 1 ≤ (P \ E).card
    · have hrec := ih (a - 1 + b) (by omega) (a - 1) b rfl (by omega) hb (P \ E)
        (fun x hx y hy z hz => hgp x (𝒸                   hx) y (𝒸                   hy)
          z (𝒸                   hz))
        (fun x hx y hy => hdx x (𝒸                   hx) y (𝒸                   hy)) hPE
      rcases hrec with ⟨C, hC⟩ | ⟨D, hD⟩
      · exfalso
        have hCne : C ≠ [] := by intro h; rw [h] at hC; simp [IsCup] at hC; omega
        obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (𝔩.mpr                    hCne)
        have hpC : p ∈ C := 𝔥                    hp
        have hpPE : p ∈ P \ E := hC.2.1 p hpC
        have hpE : p ∈ E := by
          simp only [E, 𝒜                ]
          refine ⟨(𝒥.mp                hpPE).1, C, ?_, hp⟩
          exact ⟨hC.1, fun x hx => 𝒸                   (hC.2.1 x hx), hC.2.2.1, hC.2.2.2⟩
        exact (𝒥.mp                hpPE).2 hpE
      · right
        exact ⟨D, hD.1, fun x hx => 𝒸                   (hD.2.1 x hx), hD.2.2.1, hD.2.2.2⟩
    · push Not at hPE
      have hEcard : (a + (b - 1) - 4).choose (a - 2) + 1 ≤ E.card := by
        have hsum := 𝓫                                  hEsub
        omega
      have hrec := ih (a + (b - 1)) (by omega) a (b - 1) rfl ha (by omega) E
        (fun x hx y hy z hz => hgp x (hEsub hx) y (hEsub hy) z (hEsub hz))
        (fun x hx y hy => hdx x (hEsub hx) y (hEsub hy)) hEcard
      rcases hrec with ⟨C, hC⟩ | ⟨D, hD⟩
      · left
        exact ⟨C, hC.1, fun x hx => hEsub (hC.2.1 x hx), hC.2.2.1, hC.2.2.2⟩
      · have hDlen : 2 ≤ D.length := by rw [hD.1]; omega
        have hpE : D[0] ∈ E := hD.2.1 D[0] (𝒦                _)
        have hqP : D[1] ∈ P := hEsub (hD.2.1 D[1] (𝒦                _))
        simp only [E, 𝒜                ] at hpE
        rcases hpE with ⟨hpP, C, hC, hClast⟩
        have hClen : 2 ≤ C.length := by rw [hC.1]; omega
        have hClast_eq : C[C.length - 1]'(by omega) = D[0] := by
          rw [𝓂                        ] at hClast
          have hsome : C[C.length - 1]? = some (C[C.length - 1]'(by omega)) :=
            𝒲                        (by omega)
          rw [hsome] at hClast
          exact 𝒿               hClast
        let r := C[C.length - 2]'(by omega)
        have hrP : r ∈ P := hC.2.1 r (𝒦                _)
        have hrp_x : r.1 < D[0].1 := by
          have := hC.2.2.1 (C.length - 2) (by omega)
          have heq : C.length - 2 + 1 = C.length - 1 := by omega
          simpa [r, heq, hClast_eq] using this
        have hpq_x : D[0].1 < D[1].1 := hD.2.2.1 0 (by omega)
        have hne_rp : r ≠ D[0] := fun h => by rw [h] at hrp_x; exact lt_irrefl _ hrp_x
        have hne_pq : D[0] ≠ D[1] := fun h => by rw [h] at hpq_x; exact lt_irrefl _ hpq_x
        have hne_rq : r ≠ D[1] := fun h => by rw [h] at hrp_x; linarith
        have ho_ne : orient r D[0] D[1] ≠ 0 := hgp r hrP D[0] hpP D[1] hqP hne_rp hne_pq hne_rq
        rcases lt_or_gt_of_ne ho_ne with hneg | hpos
        · right
          refine ⟨r :: D, ?_, ?_, ?_, ?_⟩
          · simp [hD.1]; omega
          · intro x hx
            simp only [𝓓            ] at hx
            rcases hx with rfl | hx
            · exact hrP
            · exact hEsub (hD.2.1 x hx)
          · intro i hi
            cases i with
            | zero => simpa using hrp_x
            | succ j =>
              simp only [𝓊               ] at hi
              simpa using hD.2.2.1 j (by omega)
          · intro i hi
            cases i with
            | zero => simpa using hneg
            | succ j =>
              simp only [𝓊               ] at hi
              simpa using hD.2.2.2 j (by omega)
        · left
          refine ⟨C ++ [D[1]], ?_, ?_, ?_, ?_⟩
          · simp [hC.1]; omega
          · intro x hx
            simp only [𝓽              , 𝓷                 ] at hx
            rcases hx with hx | rfl
            · exact hC.2.1 x hx
            · exact hqP
          · intro i hi
            simp only [𝓸                 , 𝓲                    ] at hi
            by_cases hlt : i + 1 < C.length
            · rw [𝒶                        (by omega), 𝒶                        hlt]
              exact hC.2.2.1 i hlt
            · have hi_eq : i = C.length - 1 := by omega
              subst hi_eq
              rw [𝒶                        (by omega), 𝓘                         (by omega)]
              have h0 : C.length - 1 + 1 - C.length = 0 := by omega
              simp only [h0, 𝓑                     , hClast_eq]
              exact hpq_x
          · intro i hi
            simp only [𝓸                 , 𝓲                    ] at hi
            by_cases hlt : i + 2 < C.length
            · rw [𝒶                        (by omega), 𝒶                        (by omega),
                  𝒶                        hlt]
              exact hC.2.2.2 i hlt
            · have hi_eq : i = C.length - 2 := by omega
              subst hi_eq
              rw [𝒶                        (by omega), 𝒶                        (by omega),
                  𝓘                         (by omega)]
              have h1 : C.length - 2 + 1 = C.length - 1 := by omega
              have h2 : C.length - 2 + 2 - C.length = 0 := by omega
              simp only [h1, h2, 𝓑                     , hClast_eq]
              exact hpos

private lemma cup_all_triples_pos {P : Finset Pt} {n : ℕ} {C : List Pt} (hC : IsCup P n C) :
    ∀ i j m (hi : i < j) (hj : j < m) (hm : m < C.length),
      orient C[i] C[j] C[m] > 0 := by
  have hx_lt : ∀ a b (ha : a < b) (hb : b < C.length), C[a].1 < C[b].1 := by
    intro a b ha hb
    induction b with
    | zero => omega
    | succ b ih =>
      rcases eq_or_lt_of_le (𝒾                 ha) with rfl | hlt
      · exact hC.2.2.1 a hb
      · exact lt_trans (ih hlt (by omega)) (hC.2.2.1 b hb)
  have hslope_mono : ∀ a b (hab : a ≤ b) (hb : b + 1 < C.length),
      (C[a + 1].2 - C[a].2) / (C[a + 1].1 - C[a].1) ≤
        (C[b + 1].2 - C[b].2) / (C[b + 1].1 - C[b].1) := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact le_rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · refine le_trans (ih (by omega) (by omega)) ?_
        have hstep := hC.2.2.2 b hb
        have hdx1 : 0 < C[b + 1].1 - C[b].1 := sub_pos.mpr (hC.2.2.1 b (by omega))
        have hdx2 : 0 < C[b + 2].1 - C[b + 1].1 := sub_pos.mpr (hC.2.2.1 (b + 1) hb)
        rw [div_le_div_iff₀ hdx1 hdx2]
        unfold orient at hstep
        have hid : (C[b + 1].1 - C[b].1) * (C[b + 2].2 - C[b + 1].2) -
            (C[b + 1].2 - C[b].2) * (C[b + 2].1 - C[b + 1].1) =
            (C[b + 1].1 - C[b].1) * (C[b + 2].2 - C[b].2) -
            (C[b + 1].2 - C[b].2) * (C[b + 2].1 - C[b].1) := by ring
        linarith
  have hslope_strict : ∀ a b (hab : a < b) (hb : b + 1 < C.length),
      (C[a + 1].2 - C[a].2) / (C[a + 1].1 - C[a].1) <
        (C[b + 1].2 - C[b].2) / (C[b + 1].1 - C[b].1) := by
    intro a b hab hb
    have hstep := hC.2.2.2 a (by omega)
    have hdx1 : 0 < C[a + 1].1 - C[a].1 := sub_pos.mpr (hC.2.2.1 a (by omega))
    have hdx2 : 0 < C[a + 2].1 - C[a + 1].1 := sub_pos.mpr (hC.2.2.1 (a + 1) (by omega))
    have hlt1 : (C[a + 1].2 - C[a].2) / (C[a + 1].1 - C[a].1) <
        (C[a + 2].2 - C[a + 1].2) / (C[a + 2].1 - C[a + 1].1) := by
      rw [div_lt_div_iff₀ hdx1 hdx2]
      unfold orient at hstep
      have hid : (C[a + 1].1 - C[a].1) * (C[a + 2].2 - C[a + 1].2) -
          (C[a + 1].2 - C[a].2) * (C[a + 2].1 - C[a + 1].1) =
          (C[a + 1].1 - C[a].1) * (C[a + 2].2 - C[a].2) -
          (C[a + 1].2 - C[a].2) * (C[a + 2].1 - C[a].1) := by ring
      linarith
    exact lt_of_lt_of_le hlt1 (hslope_mono (a + 1) b (by omega) hb)
  have havg_le : ∀ a b (hab : a < b) (hb : b < C.length),
      (C[b].2 - C[a].2) / (C[b].1 - C[a].1) ≤
        (C[b].2 - C[b - 1].2) / (C[b].1 - C[b - 1].1) := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      rcases eq_or_lt_of_le (𝒾                 hab) with rfl | hlt
      · simp
      · have hprev := ih hlt (by omega)
        have hstep := hslope_mono (b - 1) b (by omega) hb
        have h1 : (C[b].2 - C[a].2) / (C[b].1 - C[a].1) ≤
            (C[b + 1].2 - C[b].2) / (C[b + 1].1 - C[b].1) := by
          have hCb : C[b - 1 + 1]'(by omega) = C[b]'(by omega) := by
            congr 1; omega
          rw [hCb] at hstep
          exact le_trans hprev hstep
        have hdx1 : 0 < C[b].1 - C[a].1 := sub_pos.mpr (hx_lt a b hlt (by omega))
        have hdx2 : 0 < C[b + 1].1 - C[b].1 := sub_pos.mpr (hC.2.2.1 b hb)
        have hdx3 : 0 < C[b + 1].1 - C[a].1 := sub_pos.mpr (hx_lt a (b + 1) hab hb)
        rw [div_le_div_iff₀ hdx1 hdx2] at h1
        simp only [Nat.add_sub_cancel]
        rw [div_le_div_iff₀ hdx3 hdx2]
        nlinarith
  have havg_ge : ∀ a b (hab : a < b) (hb : b < C.length),
      (C[a + 1].2 - C[a].2) / (C[a + 1].1 - C[a].1) ≤
        (C[b].2 - C[a].2) / (C[b].1 - C[a].1) := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      rcases eq_or_lt_of_le (𝒾                 hab) with rfl | hlt
      · exact le_rfl
      · have hprev := ih hlt (by omega)
        have hstep := hslope_mono a b (by omega) hb
        have hdx1 : 0 < C[a + 1].1 - C[a].1 := sub_pos.mpr (hC.2.2.1 a (by omega))
        have hdx2 : 0 < C[b].1 - C[a].1 := sub_pos.mpr (hx_lt a b hlt (by omega))
        have hdx3 : 0 < C[b + 1].1 - C[b].1 := sub_pos.mpr (hC.2.2.1 b hb)
        have hdx4 : 0 < C[b + 1].1 - C[a].1 := sub_pos.mpr (hx_lt a (b + 1) hab hb)
        rw [div_le_div_iff₀ hdx1 hdx2] at hprev
        rw [div_le_div_iff₀ hdx1 hdx3] at hstep
        rw [div_le_div_iff₀ hdx1 hdx4]
        nlinarith
  intro i j m hi hj hm
  have h1 := havg_le i j hi (by omega)
  have h2 := hslope_strict (j - 1) j (by omega) (by omega)
  have h3 := havg_ge j m hj hm
  have hj1 : j - 1 + 1 = j := by omega
  simp only [hj1] at h2
  have hlt : (C[j].2 - C[i].2) / (C[j].1 - C[i].1) <
      (C[m].2 - C[j].2) / (C[m].1 - C[j].1) := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  have hdx1 : 0 < C[j].1 - C[i].1 := sub_pos.mpr (hx_lt i j hi (by omega))
  have hdx2 : 0 < C[m].1 - C[j].1 := sub_pos.mpr (hx_lt j m hj hm)
  rw [div_lt_div_iff₀ hdx1 hdx2] at hlt
  unfold orient
  have hid : (C[j].1 - C[i].1) * (C[m].2 - C[i].2) - (C[j].2 - C[i].2) * (C[m].1 - C[i].1) =
      (C[j].1 - C[i].1) * (C[m].2 - C[j].2) - (C[j].2 - C[i].2) * (C[m].1 - C[j].1) := by ring
  linarith

private lemma cap_all_triples_neg {P : Finset Pt} {n : ℕ} {D : List Pt} (hD : IsCap P n D) :
    ∀ i j m (hi : i < j) (hj : j < m) (hm : m < D.length),
      orient D[i] D[j] D[m] < 0 := by
  let flip : Pt → Pt := fun p => (p.1, -p.2)
  have hcup : IsCup (P.image flip) n (D.map flip) := by
    refine ⟨by simp [hD.1], ?_, ?_, ?_⟩
    · intro p hp
      rw [𝓐           ] at hp
      rcases hp with ⟨q, hq, rfl⟩
      exact 𝒻                       _ (hD.2.1 q hq)
    · intro i hi
      simp only [𝒳              ] at hi
      simpa [flip] using hD.2.2.1 i hi
    · intro i hi
      simp only [𝒳              ] at hi
      have hlt := hD.2.2.2 i hi
      simp only [𝒴               , flip, orient] at hlt ⊢
      linarith
  intro i j m hi hj hm
  have hpos := cup_all_triples_pos hcup i j m hi hj (by simpa using hm)
  simp only [𝒴               , flip, orient] at hpos ⊢
  linarith

private def IsStrictConvexList (L : List Pt) : Prop :=
  ∀ i j m (hi : i < j) (hj : j < m) (hm : m < L.length), orient L[i] L[j] L[m] > 0

private lemma exists_strict_convex_or_collinear (k ℓ : ℕ) (hk : 3 ≤ k) (hℓ : 3 ≤ ℓ) :
    ∃ N : ℕ, ∀ S : Finset Pt, N ≤ S.card →
      (∃ L ⊆ S, ℓ ≤ L.card ∧ Collinear ℝ (L : Set Pt)) ∨
      (∃ C : List Pt, C.length = k ∧ (∀ p ∈ C, p ∈ S) ∧ IsStrictConvexList C) := by
  let M := (2 * k - 4).choose (k - 2) + 1
  refine ⟨(ℓ - 3) * (M - 1).choose 2 + M, fun S hS => ?_⟩
  by_cases hcol : ∃ L ⊆ S, ℓ ≤ L.card ∧ Collinear ℝ (L : Set Pt)
  · exact Or.inl hcol
  · right
    push Not at hcol
    obtain ⟨G, hGsub, hGM, hGgp⟩ := exists_genPos_or_collinear ℓ M hℓ S hS hcol
    obtain ⟨m, hm⟩ := exists_shear_distinct_x G
    let P := G.image (shear m)
    have hPcard : P.card = G.card := 𝔜                              G (shear_inj m)
    have hPgp : InGenPos P := by
      intro a ha b hb c hc hab hbc hac
      rw [𝒰               ] at ha hb hc
      rcases ha with ⟨a', ha', rfl⟩
      rcases hb with ⟨b', hb', rfl⟩
      rcases hc with ⟨c', hc', rfl⟩
      rw [orient_shear]
      exact hGgp a' ha' b' hb' c' hc' (fun h => hab (by rw [h]))
        (fun h => hbc (by rw [h])) (fun h => hac (by rw [h]))
    have hPdx : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 := by
      intro p hp q hq hpq
      rw [𝒰               ] at hp hq
      rcases hp with ⟨p', hp', rfl⟩
      rcases hq with ⟨q', hq', rfl⟩
      exact hm p' hp' q' hq' (fun h => hpq (by rw [h]))
    have hcc := cups_caps_step (k + k) k k rfl (by omega) (by omega) P hPgp hPdx
      (by
        dsimp only [M] at hGM
        rw [show k + k - 4 = 2 * k - 4 by omega, hPcard]
        exact hGM)
    have hinv : ∀ p, shear (-m) (shear m p) = p := by
      intro p; ext <;> simp [shear]
    rcases hcc with ⟨C, hC⟩ | ⟨D, hD⟩
    · refine ⟨C.map (shear (-m)), by simp [hC.1], ?_, ?_⟩
      · intro p hp
        rw [𝓐           ] at hp
        rcases hp with ⟨q, hq, rfl⟩
        have hqP := hC.2.1 q hq
        rw [𝒰               ] at hqP
        rcases hqP with ⟨r, hr, rfl⟩
        rw [hinv]; exact hGsub hr
      · intro i j t hi hj ht
        simp only [𝒳              ] at ht
        simp only [𝒴               , orient_shear]
        exact cup_all_triples_pos hC i j t hi hj ht
    · refine ⟨D.reverse.map (shear (-m)), by simp [hD.1], ?_, ?_⟩
      · intro p hp
        rw [𝓐           ] at hp
        rcases hp with ⟨q, hq, rfl⟩
        rw [𝔤               ] at hq
        have hqP := hD.2.1 q hq
        rw [𝒰               ] at hqP
        rcases hqP with ⟨r, hr, rfl⟩
        rw [hinv]; exact hGsub hr
      · intro i j t hi hj ht
        simp only [𝒳              , 𝔦                  ] at ht
        simp only [𝒴               , 𝔪                   , orient_shear]
        have hlt := cap_all_triples_neg hD (D.length - 1 - t) (D.length - 1 - j)
          (D.length - 1 - i) (by omega) (by omega) (by omega)
        have hsw : orient D[D.length - 1 - i] D[D.length - 1 - j] D[D.length - 1 - t] =
            -orient D[D.length - 1 - t] D[D.length - 1 - j] D[D.length - 1 - i] := by
          rw [orient_cyclic, orient_swap12, orient_cyclic']
        linarith

/-! ## Section 3: Pure Algebraic 2D Convex Hull Cycle (Andrew's Monotone Chain) -/

private def lexLt (p q : Pt) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

private def lexLe (p q : Pt) : Prop :=
  lexLt p q ∨ p = q

private lemma lexLt_irrefl (p : Pt) : ¬ lexLt p p := by
  unfold lexLt; rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private lemma lexLt_trans {a b c : Pt} (h1 : lexLt a b) (h2 : lexLt b c) : lexLt a c := by
  unfold lexLt at *; rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
  · left; linarith
  · left; linarith
  · left; linarith
  · right; exact ⟨by linarith, by linarith⟩

private lemma lexLt_trichotomy (a b : Pt) : lexLt a b ∨ a = b ∨ lexLt b a := by
  rcases lt_trichotomy a.1 b.1 with h | h | h
  · left; left; exact h
  · rcases lt_trichotomy a.2 b.2 with h2 | h2 | h2
    · left; right; exact ⟨h, h2⟩
    · right; left; exact Prod.ext h h2
    · right; right; right; exact ⟨h.symm, h2⟩
  · right; right; left; exact h

private lemma lexLt_neg {a b : Pt} (h : lexLt a b) : lexLt (-b) (-a) := by
  unfold lexLt at *
  simp only [Prod.fst_neg, Prod.snd_neg]
  rcases h with h | ⟨h1, h2⟩
  · left; linarith
  · right; exact ⟨by linarith, by linarith⟩

private lemma lexLe_of_lexLt {a b : Pt} (h : lexLt a b) : lexLe a b := Or.inl h

private lemma lexLe_fst_le {a b : Pt} (h : lexLe a b) : a.1 ≤ b.1 := by
  rcases h with (h | ⟨h, _⟩) | rfl <;> linarith

private lemma lexLe_trans_lt {a b c : Pt} (h1 : lexLe a b) (h2 : lexLt b c) : lexLt a c := by
  rcases h1 with h1 | rfl
  · exact lexLt_trans h1 h2
  · exact h2

private lemma lexLt_trans_le {a b c : Pt} (h1 : lexLt a b) (h2 : lexLe b c) : lexLt a c := by
  rcases h2 with h2 | rfl
  · exact lexLt_trans h1 h2
  · exact h1

private lemma exists_min_of_strict_total {α : Type*} (R : α → α → Prop)
    (htr : ∀ x y z, R x y → R y z → R x z)
    (htot : ∀ x y, x ≠ y → R x y ∨ R y x)
    (S : Finset α) (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, x ≠ m → R m x := by
  classical
  induction S using 𝔒                   with
  | empty => exact absurd hS 𝔉                        
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, by simp, fun x hx hxa => absurd (𝒵.mp                    hx) hxa⟩
    · obtain ⟨m, hm, hmin⟩ := ih hs
      have ham : a ≠ m := fun h => ha (h ▸ hm)
      rcases htot a m ham with hlt | hgt
      · refine ⟨a, 𝔏                      _ _, fun x hx hxa => ?_⟩
        rw [𝒷                ] at hx
        rcases hx with rfl | hx
        · exact absurd rfl hxa
        · by_cases hxm : x = m
          · exact hxm ▸ hlt
          · exact htr a m x hlt (hmin x hx hxm)
      · refine ⟨m, 𝔐                        hm, fun x hx hxm => ?_⟩
        rw [𝒷                ] at hx
        rcases hx with rfl | hx
        · exact hgt
        · exact hmin x hx hxm

private def lowerLt (cur u w : Pt) : Prop :=
  orient cur u w > 0 ∨ (orient cur u w = 0 ∧ lexLt u w)

private lemma lowerLt_trans {cur u v w : Pt}
    (hu : lexLt cur u) (hv : lexLt cur v) (hw : lexLt cur w)
    (h1 : lowerLt cur u v) (h2 : lowerLt cur v w) : lowerLt cur u w := by
  have hu_ge : cur.1 ≤ u.1 := by rcases hu with h | ⟨h, _⟩ <;> linarith
  have hv_ge : cur.1 ≤ v.1 := by rcases hv with h | ⟨h, _⟩ <;> linarith
  have hw_ge : cur.1 ≤ w.1 := by rcases hw with h | ⟨h, _⟩ <;> linarith
  have h1_nn : 0 ≤ orient cur u v := by rcases h1 with h | ⟨h, _⟩ <;> linarith
  have h2_nn : 0 ≤ orient cur v w := by rcases h2 with h | ⟨h, _⟩ <;> linarith
  have hid : (v.1 - cur.1) * orient cur u w =
      (w.1 - cur.1) * orient cur u v + (u.1 - cur.1) * orient cur v w := by
    unfold orient; ring
  by_cases hv1 : cur.1 < v.1
  · by_cases hu1 : cur.1 < u.1
    · by_cases hw1 : cur.1 < w.1
      · rcases h1 with h1p | ⟨h1z, h1l⟩
        · left; nlinarith
        · rcases h2 with h2p | ⟨h2z, h2l⟩
          · left; nlinarith
          · right
            have h0 : orient cur u w = 0 := by nlinarith
            exact ⟨h0, lexLt_trans h1l h2l⟩
      · have hw_eq : w.1 = cur.1 := by linarith
        have hw2 : cur.2 < w.2 := by
          rcases hw with h | ⟨_, h⟩
          · linarith
          · exact h
        left; unfold orient; rw [hw_eq]; nlinarith
    · have hu_eq : u.1 = cur.1 := by linarith
      have hu2 : cur.2 < u.2 := by
        rcases hu with h | ⟨_, h⟩
        · linarith
        · exact h
      exfalso
      have : orient cur u v < 0 := by unfold orient; rw [hu_eq]; nlinarith
      linarith
  · have hv_eq : v.1 = cur.1 := by linarith
    have hv2 : cur.2 < v.2 := by
      rcases hv with h | ⟨_, h⟩
      · linarith
      · exact h
    have hw_eq : w.1 = cur.1 := by
      have : orient cur v w = -(v.2 - cur.2) * (w.1 - cur.1) := by
        unfold orient; rw [hv_eq]; ring
      nlinarith
    have hw2 : cur.2 < w.2 := by
      rcases hw with h | ⟨_, h⟩
      · linarith
      · exact h
    by_cases hu1 : cur.1 < u.1
    · left; unfold orient; rw [hw_eq]; nlinarith
    · have hu_eq : u.1 = cur.1 := by linarith
      have h0uv : orient cur u v = 0 := by unfold orient; rw [hu_eq, hv_eq]; ring
      have h0vw : orient cur v w = 0 := by unfold orient; rw [hv_eq, hw_eq]; ring
      have h0uw : orient cur u w = 0 := by unfold orient; rw [hu_eq, hw_eq]; ring
      right
      refine ⟨h0uw, lexLt_trans (b := v) ?_ ?_⟩
      · rcases h1 with h | ⟨_, h⟩
        · linarith
        · exact h
      · rcases h2 with h | ⟨_, h⟩
        · linarith
        · exact h

open Classical in
private lemma exists_lowerNext (X : Finset Pt) (cur : Pt)
    (hR : (X.filter (fun u => lexLt cur u)).Nonempty) :
    ∃ nxt ∈ X, lexLt cur nxt ∧
      (∀ u ∈ X, lexLt cur u → orient cur nxt u ≥ 0) ∧
      (∀ u ∈ X, lexLt cur u → orient cur nxt u = 0 → lexLe nxt u) := by
  let R := X.filter (fun u => lexLt cur u)
  have hsub : ∀ p ∈ R, lexLt cur p := fun p hp => (𝒜.mp                 hp).2
  let R' := R.attach
  obtain ⟨⟨nxt, hnxtR⟩, _, hmin⟩ := exists_min_of_strict_total
    (fun (x y : {p // p ∈ R}) => lowerLt cur x.1 y.1)
    (fun x y z h1 h2 => lowerLt_trans (hsub x.1 x.2) (hsub y.1 y.2) (hsub z.1 z.2) h1 h2)
    (fun x y hxy => by
      have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      rcases lt_trichotomy (orient cur x.1 y.1) 0 with h | h | h
      · right; left; rw [orient_swap23]; linarith
      · rcases lexLt_trichotomy x.1 y.1 with hl | he | hr
        · left; right; exact ⟨h, hl⟩
        · exact absurd he hne
        · right; right; exact ⟨by rw [orient_swap23]; linarith, hr⟩
      · left; left; exact h)
    R' (𝔢.mpr                          hR)
  have hnxtX : nxt ∈ X := (𝒜.mp                 hnxtR).1
  have hnxtLt : lexLt cur nxt := (𝒜.mp                 hnxtR).2
  refine ⟨nxt, hnxtX, hnxtLt, ?_, ?_⟩
  · intro u hu hlt
    by_cases heq : u = nxt
    · rw [heq, orient_self23]
    · have huR : u ∈ R := 𝒜.mpr                 ⟨hu, hlt⟩
      have hlt' := hmin ⟨u, huR⟩ (𝓶                 _ _) (fun h => heq (congrArg Subtype.val h))
      rcases hlt' with h | ⟨h, _⟩ <;> linarith
  · intro u hu hlt ho
    by_cases heq : u = nxt
    · exact Or.inr heq.symm
    · have huR : u ∈ R := 𝒜.mpr                 ⟨hu, hlt⟩
      have hlt' := hmin ⟨u, huR⟩ (𝓶                 _ _) (fun h => heq (congrArg Subtype.val h))
      rcases hlt' with h | ⟨_, h⟩
      · linarith
      · exact Or.inl h

/-- Propagating supporting halfplane to points `u ≤_lex cur` along the lower hull. -/
private lemma lower_step_support {a b c u : Pt}
    (hab : lexLt a b) (hbc : lexLt b c) (huc : lexLe u b)
    (habc : orient a b c ≥ 0) (habu : orient a b u ≥ 0) :
    orient b c u ≥ 0 := by
  rcases huc with hub | rfl
  · have hd1_ge : a.1 ≤ b.1 := by rcases hab with h | ⟨h, _⟩ <;> linarith
    have hd2_ge : b.1 ≤ c.1 := by rcases hbc with h | ⟨h, _⟩ <;> linarith
    have hw_ge : u.1 ≤ b.1 := by rcases hub with h | ⟨h, _⟩ <;> linarith
    have hid : (b.1 - a.1) * orient b c u =
        (c.1 - b.1) * orient a b u + (b.1 - u.1) * orient a b c := by
      unfold orient; ring
    by_cases h1 : a.1 < b.1
    · nlinarith
    · have ha1 : a.1 = b.1 := by linarith
      have ha2 : a.2 < b.2 := by
        rcases hab with h | ⟨_, h⟩
        · linarith
        · exact h
      have hc1 : b.1 = c.1 := by
        have : orient a b c = -(b.2 - a.2) * (c.1 - b.1) := by unfold orient; rw [ha1]; ring
        nlinarith
      have hc2 : b.2 < c.2 := by
        rcases hbc with h | ⟨_, h⟩
        · linarith
        · exact h
      have : orient b c u = (c.2 - b.2) * (b.1 - u.1) := by unfold orient; rw [← hc1]; ring
      nlinarith
  · rw [orient_self13]

private lemma lexLt_openSegment {a b u : Pt} (hab : lexLt a b) (hu : u ∈ openSegment ℝ a b) :
    lexLt a u ∧ lexLt u b := by
  rw [mem_openSegment_iff_param] at hu
  rcases hu with ⟨t, ht0, ht1, rfl⟩
  unfold lexLt at hab ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rcases hab with h | ⟨h1, h2⟩
  · exact ⟨Or.inl (by nlinarith), Or.inl (by nlinarith)⟩
  · exact ⟨Or.inr ⟨by nlinarith, by nlinarith⟩, Or.inr ⟨by nlinarith, by nlinarith⟩⟩

/-- Existence of lower hull chain from `x_min` to `x_max`. -/
private lemma exists_lowerHull (X : Finset Pt) (x_min x_max : Pt)
    (hminX : x_min ∈ X) (hmaxX : x_max ∈ X) (hminlt : lexLt x_min x_max)
    (hmin_all : ∀ u ∈ X, lexLe x_min u) (hmax_all : ∀ u ∈ X, lexLe u x_max) :
    ∃ L : List Pt,
      2 ≤ L.length ∧
      L[0]? = some x_min ∧
      L.getLast? = some x_max ∧
      (∀ p ∈ L, p ∈ X) ∧
      (∀ i (hi : i + 1 < L.length), lexLt (L[i]'(𝒞                 hi)) (L[i + 1]'hi)) ∧
      (∀ i (hi : i + 1 < L.length), ∀ u ∈ X, orient (L[i]'(𝒞                 hi)) (L[i + 1]'hi) u ≥ 0) ∧
      (∀ i (hi : i + 1 < L.length), ∀ u ∈ X, u ∉ openSegment ℝ (L[i]'(𝒞                 hi)) (L[i + 1]'hi)) ∧
      (∀ i (hi : i + 1 < L.length), (L[i]'(𝒞                 hi)).1 = (L[i + 1]'hi).1 → (L[i]'(𝒞                 hi)).1 = x_max.1) := by
  classical
  have hbuild : ∀ n (cur : Pt), cur ∈ X → (X.filter (fun u => lexLt cur u)).card = n →
      (∀ prev, prev ∈ X → lexLt prev cur → (∀ u ∈ X, orient prev cur u ≥ 0) → True) →
      (∃ L : List Pt,
        1 ≤ L.length ∧
        L[0]? = some cur ∧
        L.getLast? = some x_max ∧
        (∀ p ∈ L, p ∈ X) ∧
        (∀ i (hi : i + 1 < L.length), lexLt L[i] L[i + 1]) ∧
        (∀ i (hi : i + 1 < L.length), ∀ u ∈ X, lexLt L[i] u → orient L[i] L[i + 1] u ≥ 0) ∧
        (∀ i (hi : i + 1 < L.length), ∀ u ∈ X, lexLt L[i] u → orient L[i] L[i + 1] u = 0 →
          lexLe L[i + 1] u) ∧
        (∀ i (hi : i + 1 < L.length), L[i].1 = L[i + 1].1 → L[i].1 = x_max.1)) := by
    intro n
    induction n using 𝓢                       with
    | h n ih =>
      intro cur hcurX hcard _
      by_cases hcur_max : cur = x_max
      · subst hcur_max
        refine ⟨[cur], by simp, rfl, rfl, fun p hp => (𝓷.mp                  hp) ▸ hcurX,
          fun i hi => by simp at hi, fun i hi => by simp at hi,
          fun i hi => by simp at hi, fun i hi => by simp at hi⟩
      · have hcur_lt : lexLt cur x_max := by
          rcases hmax_all cur hcurX with h | h
          · exact h
          · exact absurd h hcur_max
        have hRne : (X.filter (fun u => lexLt cur u)).Nonempty :=
          ⟨x_max, 𝒜.mpr                 ⟨hmaxX, hcur_lt⟩⟩
        obtain ⟨nxt, hnxtX, hnxt_lt, hnxt_sup, hnxt_close⟩ := exists_lowerNext X cur hRne
        have hssub : X.filter (fun u => lexLt nxt u) ⊂ X.filter (fun u => lexLt cur u) := by
          rw [𝓖                           ]
          · refine ⟨nxt, 𝒜.mpr                 ⟨hnxtX, hnxt_lt⟩, ?_⟩
            simp only [𝒜                , not_and]
            intro _; exact lexLt_irrefl nxt
          · intro u hu
            simp only [𝒜                ] at hu ⊢
            exact ⟨hu.1, lexLt_trans hnxt_lt hu.2⟩
        have hlt_card : (X.filter (fun u => lexLt nxt u)).card < n := by
          rw [← hcard]; exact 𝓨                   hssub
        obtain ⟨L', hL'len, hL'0, hL'last, hL'X, hL'inc, hL'sup, hL'cl, hL'vert⟩ :=
          ih _ hlt_card nxt hnxtX rfl (fun _ _ _ _ => trivial)
        have hL'head : L'[0]'(by omega) = nxt := by
          have : L'[0]? = some (L'[0]'(by omega)) := 𝒲                        (by omega)
          rw [this] at hL'0; exact 𝒿               hL'0
        refine ⟨cur :: L', by simp, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · cases L' with
          | nil => simp at hL'len
          | cons a t => simpa using hL'last
        · intro p hp
          simp only [𝓓            ] at hp
          rcases hp with rfl | hp
          · exact hcurX
          · exact hL'X p hp
        · intro i hi
          cases i with
          | zero => simpa [hL'head] using hnxt_lt
          | succ j => simp only [𝓊               ] at hi; simpa using hL'inc j (by omega)
        · intro i hi u hu hlu
          cases i with
          | zero => simpa [hL'head] using hnxt_sup u hu hlu
          | succ j => simp only [𝓊               ] at hi; simpa using hL'sup j (by omega) u hu hlu
        · intro i hi u hu hlu ho
          cases i with
          | zero =>
            simp only [𝓑                     , 𝓰                     , hL'head] at hlu ho ⊢
            exact hnxt_close u hu hlu ho
          | succ j => simp only [𝓊               ] at hi; simpa using hL'cl j (by omega) u hu hlu ho
        · intro i hi heqx
          cases i with
          | zero =>
            simp only [𝓑                     , 𝓰                     , hL'head] at heqx ⊢
            have hnxt2 : cur.2 < nxt.2 := by
              rcases hnxt_lt with h | ⟨_, h⟩
              · linarith
              · exact h
            have hsupmax := hnxt_sup x_max hmaxX hcur_lt
            have hxmax_ge : cur.1 ≤ x_max.1 := by rcases hcur_lt with h | ⟨h, _⟩ <;> linarith
            have : orient cur nxt x_max = -(nxt.2 - cur.2) * (x_max.1 - cur.1) := by
              unfold orient; rw [← heqx]; ring
            nlinarith
          | succ j =>
            simp only [𝓊               ] at hi
            simpa using hL'vert j (by omega) heqx
  obtain ⟨L, hlen, h0, hlast, hLX, hinc, hsup_gt, hcl_gt, hvert⟩ :=
    hbuild _ x_min hminX rfl (fun _ _ _ _ => trivial)
  have hlen2 : 2 ≤ L.length := by
    by_contra hlt
    have h1 : L.length = 1 := by omega
    obtain ⟨a, rfl⟩ := 𝔧.mp                      h1
    simp only [𝔫                      , 𝔨                      , 𝓿                ] at h0 hlast
    rw [h0] at hlast
    exact lexLt_irrefl x_min (hlast ▸ hminlt)
  have hL0 : L[0]'(by omega) = x_min := by
    have : L[0]? = some (L[0]'(by omega)) := 𝒲                        (by omega)
    rw [this] at h0; exact 𝒿               h0
  have hsup_all : ∀ i (hi : i + 1 < L.length), ∀ u ∈ X, orient L[i] L[i + 1] u ≥ 0 := by
    intro i
    induction i with
    | zero =>
      intro hi u hu
      rcases hmin_all u hu with hlt | rfl
      · exact hsup_gt 0 hi u hu (by rw [hL0]; exact hlt)
      · rw [hL0, orient_self13]
    | succ j ih =>
      intro hi u hu
      rcases lexLt_trichotomy L[j + 1] u with hlt | heq | hgt
      · exact hsup_gt (j + 1) hi u hu hlt
      · rw [← heq, orient_self13]
      · exact lower_step_support (hinc j (by omega)) (hinc (j + 1) hi) (Or.inl hgt)
          (ih (by omega) L[j + 2] (hLX _ (𝒦                _))) (ih (by omega) u hu)
  have hno_seg : ∀ i (hi : i + 1 < L.length), ∀ u ∈ X, u ∉ openSegment ℝ L[i] L[i + 1] := by
    intro i hi u hu hseg
    have ⟨hlt1, hlt2⟩ := lexLt_openSegment (hinc i hi) hseg
    rw [mem_openSegment_iff_param] at hseg
    rcases hseg with ⟨t, _, _, rfl⟩
    have ho0 : orient L[i] L[i + 1] ((1 - t) • L[i] + t • L[i + 1]) = 0 := by
      rw [orient_affine3, orient_self13, orient_self23]; ring
    have hle := hcl_gt i hi _ hu hlt1 ho0
    exact lexLt_irrefl _ (lexLe_trans_lt hle hlt2)
  exact ⟨L, hlen2, h0, hlast, hLX, hinc, hsup_all, hno_seg, hvert⟩

/-- Every triple along a lower hull has `orient ≥ 0`. -/
private lemma lowerHull_triple_nonneg {X : Finset Pt} {L : List Pt}
    (hLX : ∀ p ∈ L, p ∈ X)
    (hinc : ∀ i (hi : i + 1 < L.length), lexLt L[i] L[i + 1])
    (hsup : ∀ i (hi : i + 1 < L.length), ∀ u ∈ X, orient L[i] L[i + 1] u ≥ 0)
    {a b c : ℕ} (hab : a < b) (hbc : b < c) (hc : c < L.length) :
    orient L[a] L[b] L[c] ≥ 0 := by
  have hL_lt : ∀ i j (hi : i < j) (hj : j < L.length), lexLt L[i] L[j] := by
    intro i j hi hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (𝒾                 hi) with rfl | h
      · exact hinc i hj
      · exact lexLt_trans (ih h (by omega)) (hinc j hj)
  have hlt_ab : lexLt L[a] L[b] := hL_lt a b hab (by omega)
  have hlt_bc : lexLt L[b] L[c] := hL_lt b c hbc hc
  have hlt_eb : lexLt L[b - 1] L[b] := by
    have : b - 1 + 1 = b := by omega
    simpa [this] using hinc (b - 1) (by omega)
  have h1 : orient L[b - 1] L[b] L[a] ≥ 0 := by
    have : b - 1 + 1 = b := by omega
    simpa [this] using hsup (b - 1) (by omega) L[a] (hLX _ (𝒦                _))
  have h2 : orient L[b - 1] L[b] L[c] ≥ 0 := by
    have : b - 1 + 1 = b := by omega
    simpa [this] using hsup (b - 1) (by omega) L[c] (hLX _ (𝒦                _))
  have hd1_ge : L[a].1 ≤ L[b].1 := by rcases hlt_ab with h | ⟨h, _⟩ <;> linarith
  have hd2_ge : L[b].1 ≤ L[c].1 := by rcases hlt_bc with h | ⟨h, _⟩ <;> linarith
  have he_ge : L[b - 1].1 ≤ L[b].1 := by rcases hlt_eb with h | ⟨h, _⟩ <;> linarith
  have hid : (L[b].1 - L[b - 1].1) * orient L[a] L[b] L[c] =
      (L[c].1 - L[b].1) * orient L[b - 1] L[b] L[a] +
      (L[b].1 - L[a].1) * orient L[b - 1] L[b] L[c] := by
    unfold orient; ring
  by_cases he1 : L[b - 1].1 < L[b].1
  · nlinarith
  · have he_eq : L[b - 1].1 = L[b].1 := by linarith
    have he2 : L[b - 1].2 < L[b].2 := by
      rcases hlt_eb with h | ⟨_, h⟩
      · linarith
      · exact h
    have hc1 : L[b].1 = L[c].1 := by
      have : orient L[b - 1] L[b] L[c] = -(L[b].2 - L[b - 1].2) * (L[c].1 - L[b].1) := by
        unfold orient; rw [he_eq]; ring
      nlinarith
    have hc2 : L[b].2 < L[c].2 := by
      rcases hlt_bc with h | ⟨_, h⟩
      · linarith
      · exact h
    have : orient L[a] L[b] L[c] = (L[b].1 - L[a].1) * (L[c].2 - L[b].2) := by
      unfold orient; rw [← hc1]; ring
    nlinarith

/-- Any point of `X` collinear with a lower-hull edge belongs to the lower hull. -/
private lemma lowerHull_mem_of_orient_zero {X : Finset Pt} {M : List Pt}
    (hMlen : 2 ≤ M.length) (hMX : ∀ p ∈ M, p ∈ X)
    (hMinc : ∀ k (hk : k + 1 < M.length), lexLt M[k] M[k + 1])
    (hMsup : ∀ k (hk : k + 1 < M.length), ∀ w ∈ X, orient M[k] M[k + 1] w ≥ 0)
    (hMseg : ∀ k (hk : k + 1 < M.length), ∀ w ∈ X, w ∉ openSegment ℝ M[k] M[k + 1])
    (hM0 : ∀ w ∈ X, lexLe (M[0]'(by omega)) w)
    (hMlast : ∀ w ∈ X, lexLe w (M[M.length - 1]'(by omega)))
    {k : ℕ} (hk : k + 1 < M.length) {w : Pt} (hw : w ∈ X)
    (hwo : orient M[k] M[k + 1] w = 0) : w ∈ M := by
  by_contra hwM
  have hne_get : ∀ i (hi : i < M.length), w ≠ M[i] := fun i hi heq =>
    hwM (heq ▸ 𝒦                hi)
  have hfind : ∀ m (hm : m < M.length), lexLt (M[0]'(by omega)) w → lexLt w M[m] →
      ∃ t, ∃ ht : t + 1 < M.length, lexLt M[t] w ∧ lexLt w M[t + 1] := by
    intro m
    induction m with
    | zero => intro _ h1 h2; exact absurd (lexLt_trans h1 h2) (lexLt_irrefl _)
    | succ j ih =>
      intro hj h0w hwj
      rcases lexLt_trichotomy (M[j]'(by omega)) w with hlt | heq | hgt
      · exact ⟨j, hj, hlt, hwj⟩
      · exact absurd heq.symm (hne_get j (by omega))
      · exact ih (by omega) h0w hgt
  have h0w : lexLt (M[0]'(by omega)) w := by
    rcases hM0 w hw with h | h
    · exact h
    · exact absurd h.symm (hne_get 0 (by omega))
  have hwlast : lexLt w (M[M.length - 1]'(by omega)) := by
    rcases hMlast w hw with h | h
    · exact h
    · exact absurd h (hne_get (M.length - 1) (by omega))
  obtain ⟨t, ht, hlt1, hlt2⟩ := hfind (M.length - 1) (by omega) h0w hwlast
  have hmem_seg : orient M[t] M[t + 1] w = 0 → False := by
    intro ho0
    apply hMseg t ht w hw
    have hne : M[t] ≠ M[t + 1] := fun h => lexLt_irrefl _ (h ▸ hMinc t ht)
    obtain ⟨s, hs⟩ := eq_affine_of_orient_zero hne ho0
    rw [mem_openSegment_iff_param]
    have hs0 : 0 < s := by
      have hmt := hMinc t ht
      rw [hs] at hlt1
      unfold lexLt at hmt hlt1
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hlt1
      rcases hmt with hx | ⟨hx, hy⟩ <;> rcases hlt1 with h1 | ⟨h1, h2⟩
      · nlinarith
      · have hs_z : s = 0 := by nlinarith
        rw [hs_z] at h2; linarith
      · rw [hx] at h1; linarith
      · nlinarith
    have hs1 : s < 1 := by
      have hmt := hMinc t ht
      rw [hs] at hlt2
      unfold lexLt at hmt hlt2
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hlt2
      rcases hmt with hx | ⟨hx, hy⟩ <;> rcases hlt2 with h1 | ⟨h1, h2⟩
      · nlinarith
      · have hs_o : s = 1 := by nlinarith
        rw [hs_o] at h2; linarith
      · rw [hx] at h1; linarith
      · nlinarith
    exact ⟨s, hs0, hs1, hs⟩
  have hmt_le : M[t].1 ≤ w.1 := by rcases hlt1 with h | ⟨h, _⟩ <;> linarith
  have hw_le : w.1 ≤ M[t + 1].1 := by rcases hlt2 with h | ⟨h, _⟩ <;> linarith
  have hmk_le : M[k].1 ≤ M[k + 1].1 := by rcases hMinc k hk with h | ⟨h, _⟩ <;> linarith
  by_cases hteq : M[t].1 = M[t + 1].1
  · apply hmem_seg
    have hw1 : w.1 = M[t].1 := by linarith
    unfold orient; rw [← hteq, hw1]; ring
  · have htlt : M[t].1 < M[t + 1].1 := lt_of_le_of_ne (by linarith) hteq
    by_cases hkeq : M[k].1 = M[k + 1].1
    · have hk2 : M[k].2 < M[k + 1].2 := by
        rcases hMinc k hk with h | ⟨_, h⟩
        · linarith
        · exact h
      have hw1 : w.1 = M[k].1 := by
        have : orient M[k] M[k + 1] w = -(M[k + 1].2 - M[k].2) * (w.1 - M[k].1) := by
          unfold orient; rw [← hkeq]; ring
        nlinarith
      have hmt1_le : M[t + 1].1 ≤ M[k].1 := by
        have hsup1 := hMsup k hk M[t + 1] (hMX _ (𝒦                _))
        have : orient M[k] M[k + 1] M[t + 1] =
            -(M[k + 1].2 - M[k].2) * (M[t + 1].1 - M[k].1) := by
          unfold orient; rw [← hkeq]; ring
        nlinarith
      have hw1' : w.1 = M[t + 1].1 := by linarith
      have hw2 : w.2 < M[t + 1].2 := by
        rcases hlt2 with h | ⟨_, h⟩
        · linarith
        · exact h
      have hsupw := hMsup t ht w hw
      have hneg : orient M[t] M[t + 1] w = (M[t + 1].1 - M[t].1) * (w.2 - M[t + 1].2) := by
        unfold orient; rw [hw1']; ring
      nlinarith
    · have hklt : M[k].1 < M[k + 1].1 := lt_of_le_of_ne hmk_le hkeq
      let s := (w.1 - M[t].1) / (M[t + 1].1 - M[t].1)
      have hs0 : 0 ≤ s := div_nonneg (by linarith) (by linarith)
      have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      let u := (1 - s) • M[t] + s • M[t + 1]
      have hu1 : u.1 = w.1 := by
        simp only [u, Prod.fst_add, Prod.smul_fst, smul_eq_mul, s]
        have hne : M[t + 1].1 - M[t].1 ≠ 0 := by linarith
        field_simp [hne]; ring
      have hsup_tw := hMsup t ht w hw
      have h1 : orient M[t] M[t + 1] w = (M[t + 1].1 - M[t].1) * (w.2 - u.2) := by
        simp only [u, orient, Prod.snd_add, Prod.smul_snd, smul_eq_mul, s]
        have hne : M[t + 1].1 - M[t].1 ≠ 0 := by linarith
        field_simp [hne]; ring
      have hsup_ku : orient M[k] M[k + 1] u ≥ 0 := by
        rw [orient_affine3]
        have ha := hMsup k hk M[t] (hMX _ (𝒦                _))
        have hb := hMsup k hk M[t + 1] (hMX _ (𝒦                _))
        nlinarith
      have h2 : orient M[k] M[k + 1] u - orient M[k] M[k + 1] w =
          (M[k + 1].1 - M[k].1) * (u.2 - w.2) := by
        unfold orient; rw [hu1]; ring
      have huw2 : w.2 = u.2 := by nlinarith
      apply hmem_seg
      rw [h1, huw2]; ring

/-- Structure packaging the CCW boundary polygon of a non-collinear finite point set `X`. -/
private structure HullPoly (X : Finset Pt) where
  L : List Pt
  hlen : 3 ≤ L.length
  hnodup : L.Nodup
  hsub : ∀ p ∈ L, p ∈ X
  hedge : ∀ i (hi : i < L.length), ∀ u ∈ X,
    orient L[i] (L[(i + 1) % L.length]'(𝒱          _ (by omega))) u ≥ 0
  hno_seg : ∀ i (hi : i < L.length), ∀ u ∈ X,
    u ∉ openSegment ℝ L[i] (L[(i + 1) % L.length]'(𝒱          _ (by omega)))
  htriple : ∀ a b c (hab : a < b) (hbc : b < c) (hc : c < L.length), orient L[a] L[b] L[c] ≥ 0
  hbdy : ∀ u ∈ X,
    (∃ i, ∃ hi : i < L.length, orient L[i] (L[(i + 1) % L.length]'(𝒱          _ (by omega))) u = 0) →
    u ∈ L

private def IsNonCollinear (X : Finset Pt) : Prop :=
  ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, orient a b c > 0

/-- Helper lemma for Case 3/4 of `HullPoly.htriple`: two points on lower hull vs one on upper hull. -/
private lemma lowerHull_vs_upperHull_nonneg {X : Finset Pt} {x_min x_max : Pt}
    {Lo Up : List Pt}
    (hLoX : ∀ p ∈ Lo, p ∈ X)
    (hLoInc : ∀ i (hi : i + 1 < Lo.length), lexLt Lo[i] Lo[i + 1])
    (hLoSup : ∀ i (hi : i + 1 < Lo.length), ∀ u ∈ X, orient Lo[i] Lo[i + 1] u ≥ 0)
    (hLoVert : ∀ i (hi : i + 1 < Lo.length), Lo[i].1 = Lo[i + 1].1 → Lo[i].1 = x_max.1)
    (hUpX : ∀ p ∈ Up, p ∈ X)
    (hUpDec : ∀ i (hi : i + 1 < Up.length), lexLt Up[i + 1] Up[i])
    (hUpSup : ∀ i (hi : i + 1 < Up.length), ∀ u ∈ X, orient Up[i] Up[i + 1] u ≥ 0)
    (hUpVert : ∀ i (hi : i + 1 < Up.length), Up[i].1 = Up[i + 1].1 → Up[i].1 = x_min.1)
    (hmin_all : ∀ u ∈ X, lexLe x_min u) (hmax_all : ∀ u ∈ X, lexLe u x_max)
    {a b j : ℕ} (hab : a < b) (hb : b < Lo.length) (hj : j + 1 < Up.length) :
    orient (Lo[a]'(by omega)) (Lo[b]'(by omega)) (Up[j]'(by omega)) ≥ 0 := by
  have hLo_lt : ∀ i k (hi : i < k) (hk : k < Lo.length), lexLt Lo[i] Lo[k] := by
    intro i k hi hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (𝒾                 hi) with rfl | h
      · exact hLoInc i hk
      · exact lexLt_trans (ih h (by omega)) (hLoInc k hk)
  let wa := Lo[a]'(by omega)
  let wb := Lo[b]'(by omega)
  let w := Up[j]'(by omega)
  change orient wa wb w ≥ 0
  have hlt_ab : lexLt wa wb := hLo_lt a b hab hb
  rcases lexLt_trichotomy w wa with hw_lt | hw_eq | hw_gt
  · have h1 : orient wa (Lo[a + 1]'(by omega)) w ≥ 0 :=
      hLoSup a (by omega) w (hUpX _ (𝒦                _))
    have h2 : orient wa (Lo[a + 1]'(by omega)) wb ≥ 0 := by
      rcases eq_or_lt_of_le (𝓅                 hab) with h | h
      · have : wb = Lo[a + 1]'(by omega) := by simp only [wb, ← h]
        rw [this, orient_self23]
      · exact lowerHull_triple_nonneg hLoX hLoInc hLoSup (𝓔                a) h hb
    have ha1 : lexLt wa (Lo[a + 1]'(by omega)) := hLoInc a (by omega)
    have hd1_ge : wa.1 ≤ (Lo[a + 1]'(by omega)).1 := by rcases ha1 with h | ⟨h, _⟩ <;> linarith
    have hd2_ge : wa.1 ≤ wb.1 := by rcases hlt_ab with h | ⟨h, _⟩ <;> linarith
    have hu_ge : w.1 ≤ wa.1 := by rcases hw_lt with h | ⟨h, _⟩ <;> linarith
    have hid : ((Lo[a + 1]'(by omega)).1 - wa.1) * orient wa wb w =
        (wb.1 - wa.1) * orient wa (Lo[a + 1]'(by omega)) w +
        (wa.1 - w.1) * orient wa (Lo[a + 1]'(by omega)) wb := by
      unfold orient; ring
    by_cases hpos : wa.1 < (Lo[a + 1]'(by omega)).1
    · nlinarith
    · have heq : wa.1 = (Lo[a + 1]'(by omega)).1 := by linarith
      have hxmax : wa.1 = x_max.1 := hLoVert a (by omega) heq
      have hw_max : w.1 ≤ x_max.1 := lexLe_fst_le (hmax_all w (hUpX _ (𝒦                _)))
      have hwb_max : wb.1 = x_max.1 :=
        le_antisymm (lexLe_fst_le (hmax_all wb (hLoX _ (𝒦                _)))) (by linarith)
      have hwb2 : wa.2 < wb.2 := by rcases hlt_ab with h | ⟨_, h⟩; linarith; exact h
      have : orient wa wb w = (wb.2 - wa.2) * (wa.1 - w.1) := by
        unfold orient; rw [hwb_max, hxmax]; ring
      nlinarith
  · rw [hw_eq, orient_self13]
  · rcases lexLt_trichotomy wb w with hw_gt2 | hw_eq2 | hw_lt2
    · have hb1_eq : Lo[b - 1 + 1]'(by omega) = wb := by simp only [wb]; congr 1; omega
      have h1 : orient (Lo[b - 1]'(by omega)) wb w ≥ 0 := by
        rw [← hb1_eq]; exact hLoSup (b - 1) (by omega) w (hUpX _ (𝒦                _))
      have h2 : orient (Lo[b - 1]'(by omega)) wb wa ≥ 0 := by
        rw [← hb1_eq]; exact hLoSup (b - 1) (by omega) wa (hLoX _ (𝒦                _))
      have hb1lt : lexLt (Lo[b - 1]'(by omega)) wb := by
        rw [← hb1_eq]; exact hLoInc (b - 1) (by omega)
      have hd1_ge : wa.1 ≤ wb.1 := by rcases hlt_ab with h | ⟨h, _⟩ <;> linarith
      have hd2_ge : (Lo[b - 1]'(by omega)).1 ≤ wb.1 := by rcases hb1lt with h | ⟨h, _⟩ <;> linarith
      have hu_ge : wb.1 ≤ w.1 := by rcases hw_gt2 with h | ⟨h, _⟩ <;> linarith
      have hid : (wb.1 - (Lo[b - 1]'(by omega)).1) * orient wa wb w =
          (w.1 - wb.1) * orient (Lo[b - 1]'(by omega)) wb wa +
          (wb.1 - wa.1) * orient (Lo[b - 1]'(by omega)) wb w := by
        unfold orient; ring
      by_cases hpos : (Lo[b - 1]'(by omega)).1 < wb.1
      · nlinarith
      · have heq : (Lo[b - 1]'(by omega)).1 = wb.1 := by linarith
        have hxmax : (Lo[b - 1]'(by omega)).1 = x_max.1 :=
          hLoVert (b - 1) (by omega) (by rw [hb1_eq]; exact heq)
        have hw_le : w.1 ≤ x_max.1 := lexLe_fst_le (hmax_all w (hUpX _ (𝒦                _)))
        have hw1 : w.1 = wb.1 := by linarith
        have hw2 : wb.2 < w.2 := by rcases hw_gt2 with h | ⟨_, h⟩; linarith; exact h
        have : orient wa wb w = (wb.1 - wa.1) * (w.2 - wb.2) := by
          unfold orient; rw [hw1]; ring
        nlinarith
    · rw [← hw_eq2, orient_self23]
    · have hwa_le : wa.1 ≤ w.1 := by rcases hw_gt with h | ⟨h, _⟩ <;> linarith
      have hwb_ge : w.1 ≤ wb.1 := by rcases hw_lt2 with h | ⟨h, _⟩ <;> linarith
      by_cases hxe : wa.1 = wb.1
      · have hw1 : w.1 = wa.1 := by linarith
        have h0 : orient wa wb w = 0 := by unfold orient; rw [← hxe, hw1]; ring
        linarith
      · have hxlt : wa.1 < wb.1 := lt_of_le_of_ne (by linarith) hxe
        let t := (w.1 - wa.1) / (wb.1 - wa.1)
        have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
        have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        let p := (1 - t) • wa + t • wb
        have hp1 : p.1 = w.1 := by
          simp only [p, Prod.fst_add, Prod.smul_fst, smul_eq_mul, t]
          have hne : wb.1 - wa.1 ≠ 0 := by linarith
          field_simp [hne]; ring
        have hor_eq : orient wa wb w = (wb.1 - wa.1) * (w.2 - p.2) := by
          simp only [p, orient, Prod.snd_add, Prod.smul_snd, smul_eq_mul, t]
          have hne : wb.1 - wa.1 ≠ 0 := by linarith
          field_simp [hne]; ring
        rw [hor_eq]
        have hw'lt : lexLt (Up[j + 1]'(by omega)) w := hUpDec j hj
        have hw'le : (Up[j + 1]'(by omega)).1 ≤ w.1 := by rcases hw'lt with h | ⟨h, _⟩ <;> linarith
        by_cases hw'eq : w.1 = (Up[j + 1]'(by omega)).1
        · have hxmin : w.1 = x_min.1 := hUpVert j hj hw'eq
          have hwa_min : x_min.1 ≤ wa.1 := lexLe_fst_le (hmin_all wa (hLoX _ (𝒦                _)))
          have hwa_eq : wa.1 = w.1 := by linarith
          have ht_zero : t = 0 := by simp [t, hwa_eq]
          have hp2 : p.2 = wa.2 := by simp [p, ht_zero]
          have hwa2 : wa.2 < w.2 := by rcases hw_gt with h | ⟨_, h⟩; linarith; exact h
          rw [hp2]; nlinarith
        · have hw'lt1 : (Up[j + 1]'(by omega)).1 < w.1 := lt_of_le_of_ne hw'le (Ne.symm hw'eq)
          have hsupA := hUpSup j hj wa (hLoX _ (𝒦                _))
          have hsupB := hUpSup j hj wb (hLoX _ (𝒦                _))
          have hsupP : orient w (Up[j + 1]'(by omega)) p ≥ 0 := by
            rw [orient_affine3]; nlinarith
          have hsimp : orient w (Up[j + 1]'(by omega)) p =
              ((Up[j + 1]'(by omega)).1 - w.1) * (p.2 - w.2) := by
            unfold orient; rw [hp1]; ring
          nlinarith

private lemma lexLt_affine_lt {a b : Pt} (hab : lexLt a b) {s t : ℝ}
    (hlt : lexLt ((1 - s) • a + s • b) ((1 - t) • a + t • b)) : s < t := by
  unfold lexLt at hab hlt
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hlt
  rcases hab with hx | ⟨hx, hy⟩ <;> rcases hlt with h1 | ⟨h1, h2⟩
  · nlinarith only [hx, h1]
  · have hst : s = t := by nlinarith only [hx, h1]
    rw [hst] at h2; linarith
  · rw [hx] at h1; linarith
  · nlinarith only [hy, h2]

/-- Helper for `HullPoly.hnodup`: no strict interior vertex of `Lo` equals a strict interior vertex of `Up`. -/
private lemma hullPoly_lo_up_disjoint {X : Finset Pt} {x_min x_max : Pt}
    (hnc : IsNonCollinear X) (hminX : x_min ∈ X) (hmaxX : x_max ∈ X) (hminlt : lexLt x_min x_max)
    {Lo Up : List Pt}
    (hLo_len : 2 ≤ Lo.length)
    (hLoX : ∀ p ∈ Lo, p ∈ X)
    (hLoInc : ∀ k (hk : k + 1 < Lo.length), lexLt Lo[k] Lo[k + 1])
    (hLoSup : ∀ k (hk : k + 1 < Lo.length), ∀ u ∈ X, orient Lo[k] Lo[k + 1] u ≥ 0)
    (hLo0 : Lo[0]'(by omega) = x_min) (hLoLast : Lo[Lo.length - 1]'(by omega) = x_max)
    (hUp_len : 2 ≤ Up.length)
    (hUpDec : ∀ k (hk : k + 1 < Up.length), lexLt Up[k + 1] Up[k])
    (hUpSup : ∀ k (hk : k + 1 < Up.length), ∀ u ∈ X, orient Up[k] Up[k + 1] u ≥ 0)
    (hUp0 : Up[0]'(by omega) = x_max) (hUpLast : Up[Up.length - 1]'(by omega) = x_min)
    (hUpTri : ∀ a b c (hab : a < b) (hbc : b < c) (hc : c < Up.length), orient Up[a] Up[b] Up[c] ≥ 0)
    {i j : ℕ} (hi0 : 0 < i) (hir : i + 1 < Lo.length) (hj0 : 0 < j) (hjs : j + 1 < Up.length)
    (heq : Lo[i]'(by omega) = Up[j]'(by omega)) : False := by
  rcases hnc with ⟨pa, hpa, pb, hpb, pc, hpc, hpabc⟩
  have hLo_lt : ∀ a b (ha : a < b) (hb : b < Lo.length), lexLt Lo[a] Lo[b] := by
    intro a b ha hb
    induction b with
    | zero => omega
    | succ b ih =>
      rcases eq_or_lt_of_le (𝒾                 ha) with rfl | h
      · exact hLoInc a hb
      · exact lexLt_trans (ih h (by omega)) (hLoInc b hb)
  have h1 : orient x_min x_max (Lo[i]'(by omega)) ≤ 0 := by
    have htr := lowerHull_triple_nonneg hLoX hLoInc hLoSup hi0 (by omega : i < Lo.length - 1) (by omega)
    rw [hLo0, hLoLast] at htr
    rw [orient_swap23]; linarith
  have h2 : orient x_min x_max (Up[j]'(by omega)) ≥ 0 := by
    have htr := hUpTri 0 j (Up.length - 1) hj0 (by omega) (by omega)
    rw [hUp0, hUpLast] at htr
    have hsw : orient x_min x_max (Up[j]'(by omega)) = orient x_max (Up[j]'(by omega)) x_min := by
      unfold orient; ring
    linarith
  have h0 : orient x_min x_max (Lo[i]'(by omega)) = 0 := by
    have h2' : orient x_min x_max (Lo[i]'(by omega)) ≥ 0 := heq ▸ h2
    linarith
  have hne_mm : x_min ≠ x_max := fun h => lexLt_irrefl _ (h ▸ hminlt)
  obtain ⟨t, ht⟩ := eq_affine_of_orient_zero hne_mm h0
  have hlt1 : lexLt x_min (Lo[i]'(by omega)) := by rw [← hLo0]; exact hLo_lt 0 i hi0 (by omega)
  have hlt2 : lexLt (Lo[i]'(by omega)) x_max := by rw [← hLoLast]; exact hLo_lt i (Lo.length - 1) (by omega) (by omega)
  have ht0 : 0 < t := lexLt_affine_lt hminlt (by rw [← ht]; simpa using hlt1)
  have ht1 : t < 1 := lexLt_affine_lt hminlt (by rw [← ht]; simpa using hlt2)
  have hi1_eq : Lo[i - 1 + 1]'(by omega) = Lo[i]'(by omega) := by congr 1; omega
  have hj1_eq : Up[j - 1 + 1]'(by omega) = Up[j]'(by omega) := by congr 1; omega
  have hLo_e1 : orient (Lo[i - 1]'(by omega)) (Lo[i]'(by omega)) x_min ≥ 0 := by
    rw [← hi1_eq]; exact hLoSup (i - 1) (by omega) x_min hminX
  have hLo_e2 : orient (Lo[i - 1]'(by omega)) (Lo[i]'(by omega)) x_max ≥ 0 := by
    rw [← hi1_eq]; exact hLoSup (i - 1) (by omega) x_max hmaxX
  have hline_lo : orient (Lo[i - 1]'(by omega)) (Lo[i]'(by omega)) x_min = 0 ∧
      orient (Lo[i - 1]'(by omega)) (Lo[i]'(by omega)) x_max = 0 := by
    have hz : (1 - t) * orient (Lo[i - 1]'(by omega)) (Lo[i]'(by omega)) x_min +
        t * orient (Lo[i - 1]'(by omega)) (Lo[i]'(by omega)) x_max = 0 := by
      rw [← orient_affine3, ← ht, orient_self23]
    exact ⟨by nlinarith only [ht0, ht1, hLo_e1, hLo_e2, hz],
           by nlinarith only [ht0, ht1, hLo_e1, hLo_e2, hz]⟩
  have hlo_all : ∀ u ∈ X, orient x_min x_max u ≥ 0 := by
    intro u hu
    have hsupu : orient (Lo[i - 1]'(by omega)) (Lo[i]'(by omega)) u ≥ 0 := by
      rw [← hi1_eq]; exact hLoSup (i - 1) (by omega) u hu
    have hlt_i : lexLt (Lo[i - 1]'(by omega)) (Lo[i]'(by omega)) := by
      rw [← hi1_eq]; exact hLoInc (i - 1) (by omega)
    have hcol_prev : orient x_min x_max (Lo[i - 1]'(by omega)) = 0 := by
      have ha' := hline_lo.1; have hb' := hline_lo.2
      have hid : orient (Lo[i - 1]'(by omega)) (Lo[i]'(by omega)) x_max -
          orient (Lo[i - 1]'(by omega)) (Lo[i]'(by omega)) x_min =
          orient x_min x_max (Lo[i - 1]'(by omega)) - orient x_min x_max (Lo[i]'(by omega)) := by
        unfold orient; ring
      linarith
    obtain ⟨s1, hs1⟩ := eq_affine_of_orient_zero hne_mm hcol_prev
    have hs_lt : s1 < t := lexLt_affine_lt hminlt (by rwa [← hs1, ← ht])
    have hrel : orient (Lo[i - 1]'(by omega)) (Lo[i]'(by omega)) u =
        (t - s1) * orient x_min x_max u := by
      rw [hs1, ht]; simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    nlinarith only [hs_lt, hsupu, hrel]
  have hUp_e1 : orient (Up[j - 1]'(by omega)) (Up[j]'(by omega)) x_min ≥ 0 := by
    rw [← hj1_eq]; exact hUpSup (j - 1) (by omega) x_min hminX
  have hUp_e2 : orient (Up[j - 1]'(by omega)) (Up[j]'(by omega)) x_max ≥ 0 := by
    rw [← hj1_eq]; exact hUpSup (j - 1) (by omega) x_max hmaxX
  have hline_up : orient (Up[j - 1]'(by omega)) (Up[j]'(by omega)) x_min = 0 ∧
      orient (Up[j - 1]'(by omega)) (Up[j]'(by omega)) x_max = 0 := by
    have hz : (1 - t) * orient (Up[j - 1]'(by omega)) (Up[j]'(by omega)) x_min +
        t * orient (Up[j - 1]'(by omega)) (Up[j]'(by omega)) x_max = 0 := by
      rw [← orient_affine3, ← ht, heq, orient_self23]
    exact ⟨by nlinarith only [ht0, ht1, hUp_e1, hUp_e2, hz],
           by nlinarith only [ht0, ht1, hUp_e1, hUp_e2, hz]⟩
  have hup_all : ∀ u ∈ X, orient x_max x_min u ≥ 0 := by
    intro u hu
    have hsupu : orient (Up[j - 1]'(by omega)) (Up[j]'(by omega)) u ≥ 0 := by
      rw [← hj1_eq]; exact hUpSup (j - 1) (by omega) u hu
    have hlt_j : lexLt (Up[j]'(by omega)) (Up[j - 1]'(by omega)) := by
      rw [← hj1_eq]; exact hUpDec (j - 1) (by omega)
    have hcol_prev : orient x_min x_max (Up[j - 1]'(by omega)) = 0 := by
      have ha' := hline_up.1; have hb' := hline_up.2
      have h0' : orient x_min x_max (Up[j]'(by omega)) = 0 := heq ▸ h0
      have hid : orient (Up[j - 1]'(by omega)) (Up[j]'(by omega)) x_max -
          orient (Up[j - 1]'(by omega)) (Up[j]'(by omega)) x_min =
          orient x_min x_max (Up[j - 1]'(by omega)) - orient x_min x_max (Up[j]'(by omega)) := by
        unfold orient; ring
      linarith
    obtain ⟨s2, hs2⟩ := eq_affine_of_orient_zero hne_mm hcol_prev
    have hs_gt : t < s2 := lexLt_affine_lt hminlt (by rwa [← ht, ← hs2, heq])
    have hrel : orient (Up[j - 1]'(by omega)) (Up[j]'(by omega)) u =
        (s2 - t) * orient x_max x_min u := by
      rw [hs2, ← heq, ht]; simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    nlinarith only [hs_gt, hsupu, hrel]
  have hcol : ∀ u ∈ X, orient x_min x_max u = 0 := fun u hu => by
    have ha' := hlo_all u hu; have hb' := hup_all u hu
    rw [orient_swap12] at hb'; linarith
  obtain ⟨ta, hta⟩ := eq_affine_of_orient_zero hne_mm (hcol pa hpa)
  obtain ⟨tb, htb⟩ := eq_affine_of_orient_zero hne_mm (hcol pb hpb)
  obtain ⟨tc, htc⟩ := eq_affine_of_orient_zero hne_mm (hcol pc hpc)
  have : orient pa pb pc = 0 := by
    rw [hta, htb, htc]
    simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  linarith

private lemma upperHull_of_lowerHull (X : Finset Pt) (x_min x_max : Pt)
    (hminX : x_min ∈ X) (hmaxX : x_max ∈ X) (hminlt : lexLt x_min x_max)
    (hmin_all : ∀ u ∈ X, lexLe x_min u) (hmax_all : ∀ u ∈ X, lexLe u x_max) :
    ∃ Up : List Pt,
      2 ≤ Up.length ∧
      Up[0]? = some x_max ∧
      Up.getLast? = some x_min ∧
      (∀ p ∈ Up, p ∈ X) ∧
      (∀ i (hi : i + 1 < Up.length), lexLt (Up[i + 1]'hi) (Up[i]'(𝒞                 hi))) ∧
      (∀ i (hi : i + 1 < Up.length), ∀ u ∈ X, orient (Up[i]'(𝒞                 hi)) (Up[i + 1]'hi) u ≥ 0) ∧
      (∀ i (hi : i + 1 < Up.length), ∀ u ∈ X, u ∉ openSegment ℝ (Up[i]'(𝒞                 hi)) (Up[i + 1]'hi)) ∧
      (∀ i (hi : i + 1 < Up.length), (Up[i]'(𝒞                 hi)).1 = (Up[i + 1]'hi).1 → (Up[i]'(𝒞                 hi)).1 = x_min.1) ∧
      (∀ a b c (hab : a < b) (hbc : b < c) (hc : c < Up.length),
        orient (Up[a]'(𝒹            hab (𝒹            hbc hc))) (Up[b]'(𝒹            hbc hc)) (Up[c]'hc) ≥ 0) ∧
      (∀ i (hi : i + 1 < Up.length), ∀ u ∈ X, orient (Up[i]'(𝒞                 hi)) (Up[i + 1]'hi) u = 0 → u ∈ Up) := by
  classical
  let Xneg := X.image (fun p : Pt => -p)
  have hneg_minX : -x_max ∈ Xneg := 𝒻                       _ hmaxX
  have hneg_maxX : -x_min ∈ Xneg := 𝒻                       _ hminX
  have hneg_min_all : ∀ u ∈ Xneg, lexLe (-x_max) u := by
    intro u hu; rw [𝒰               ] at hu; rcases hu with ⟨v, hv, rfl⟩
    rcases hmax_all v hv with h | rfl
    · exact Or.inl (lexLt_neg h)
    · exact Or.inr rfl
  have hneg_max_all : ∀ u ∈ Xneg, lexLe u (-x_min) := by
    intro u hu; rw [𝒰               ] at hu; rcases hu with ⟨v, hv, rfl⟩
    rcases hmin_all v hv with h | rfl
    · exact Or.inl (lexLt_neg h)
    · exact Or.inr rfl
  obtain ⟨UpN, hUpN_len, hUpN0, hUpNLast, hUpNX, hUpNInc, hUpNSup, hUpNSeg, hUpNVert⟩ :=
    exists_lowerHull Xneg (-x_max) (-x_min) hneg_minX hneg_maxX (lexLt_neg hminlt)
      hneg_min_all hneg_max_all
  have hUpN0' : UpN[0]'(by omega) = -x_max := by
    have : UpN[0]? = some (UpN[0]'(by omega)) := 𝒲                        (by omega)
    rw [this] at hUpN0; exact 𝒿               hUpN0
  have hUpNLast' : UpN[UpN.length - 1]'(by omega) = -x_min := by
    rw [𝓂                        ] at hUpNLast
    have : UpN[UpN.length - 1]? = some (UpN[UpN.length - 1]'(by omega)) :=
      𝒲                        (by omega)
    rw [this] at hUpNLast; exact 𝒿               hUpNLast
  let Up := UpN.map (fun p : Pt => -p)
  have hUp_len_eq : Up.length = UpN.length := 𝒳               _
  refine ⟨Up, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [𝒲                        (by omega : 0 < Up.length)]
    simp [Up, hUpN0']
  · rw [𝓂                        , 𝒲                        (by omega)]
    simp [Up, hUpNLast']
  · intro p hp; rw [𝓐           ] at hp; rcases hp with ⟨q, hq, rfl⟩
    have := hUpNX q hq; rw [𝒰               ] at this; rcases this with ⟨v, hv, rfl⟩
    simpa using hv
  · intro i hi
    simp only [Up, 𝒳              ] at hi
    simpa [Up] using lexLt_neg (hUpNInc i hi)
  · intro i hi u hu
    simp only [Up, 𝒳              ] at hi
    have h1 := hUpNSup i hi (-u) (𝒻                       _ hu)
    simp only [Up, 𝒴               ]
    rw [← orient_neg (UpN[i]'(by omega)) (UpN[i + 1]'(by omega)) (-u), neg_neg] at h1
    exact h1
  · intro i hi u hu hseg
    simp only [Up, 𝒳              ] at hi
    apply hUpNSeg i hi (-u) (𝒻                       _ hu)
    rw [mem_openSegment_iff_param] at hseg ⊢
    rcases hseg with ⟨t, ht0, ht1, heq⟩
    refine ⟨t, ht0, ht1, ?_⟩
    simp only [Up, 𝒴               ] at heq
    ext
    · have := congrArg Prod.fst heq; simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_neg, smul_eq_mul] at this ⊢; linarith
    · have := congrArg Prod.snd heq; simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_neg, smul_eq_mul] at this ⊢; linarith
  · intro i hi heq
    simp only [Up, 𝒳              ] at hi
    simp only [Up, 𝒴               , Prod.fst_neg] at heq ⊢
    have h1 := hUpNVert i hi (by linarith)
    simp only [Prod.fst_neg] at h1; linarith
  · intro a b c hab hbc hc
    have htr := lowerHull_triple_nonneg hUpNX hUpNInc hUpNSup hab hbc (by omega)
    simp only [Up, 𝒴               ]; rw [orient_neg]; exact htr
  · intro i hi u hu ho
    have ho_neg : orient (UpN[i]'(by omega)) (UpN[i + 1]'(by omega)) (-u) = 0 := by
      simp only [Up, 𝒴               ] at ho
      rw [← orient_neg (UpN[i]'(by omega)) (UpN[i + 1]'(by omega)) (-u), neg_neg]
      exact ho
    have hne_u : -u ∈ UpN := lowerHull_mem_of_orient_zero hUpN_len hUpNX hUpNInc hUpNSup hUpNSeg
      (by rw [hUpN0']; exact hneg_min_all) (by rw [hUpNLast']; exact hneg_max_all)
      (by omega : i + 1 < UpN.length) (𝒻                       _ hu) ho_neg
    rw [𝓐           ]; exact ⟨-u, hne_u, neg_neg u⟩

private lemma upperHull_vs_lowerHull_nonneg {X : Finset Pt} {x_min x_max : Pt}
    {Lo Up : List Pt}
    (hLoX : ∀ p ∈ Lo, p ∈ X)
    (hLoInc : ∀ k (hk : k + 1 < Lo.length), lexLt (Lo[k]'(𝒞                 hk)) (Lo[k + 1]'hk))
    (hLoSup : ∀ k (hk : k + 1 < Lo.length), ∀ u ∈ X, orient (Lo[k]'(𝒞                 hk)) (Lo[k + 1]'hk) u ≥ 0)
    (hLoVert : ∀ k (hk : k + 1 < Lo.length), (Lo[k]'(𝒞                 hk)).1 = (Lo[k + 1]'hk).1 → (Lo[k]'(𝒞                 hk)).1 = x_max.1)
    (hUpX : ∀ p ∈ Up, p ∈ X)
    (hUpDec : ∀ k (hk : k + 1 < Up.length), lexLt (Up[k + 1]'hk) (Up[k]'(𝒞                 hk)))
    (hUpSup : ∀ k (hk : k + 1 < Up.length), ∀ u ∈ X, orient (Up[k]'(𝒞                 hk)) (Up[k + 1]'hk) u ≥ 0)
    (hUpVert : ∀ k (hk : k + 1 < Up.length), (Up[k]'(𝒞                 hk)).1 = (Up[k + 1]'hk).1 → (Up[k]'(𝒞                 hk)).1 = x_min.1)
    (hmin_all : ∀ u ∈ X, lexLe x_min u) (hmax_all : ∀ u ∈ X, lexLe u x_max)
    {a b i : ℕ} (hab : a < b) (hb : b < Up.length) (hi : i + 1 < Lo.length) :
    orient (Up[a]'(𝒹            hab hb)) (Up[b]'hb) (Lo[i]'(𝒞                 hi)) ≥ 0 := by
  classical
  let Xneg := X.image (fun p : Pt => -p)
  let UpN := Up.map (fun p : Pt => -p)
  let LoN := Lo.map (fun p : Pt => -p)
  have hUpN_len : UpN.length = Up.length := 𝒳               _
  have hLoN_len : LoN.length = Lo.length := 𝒳               _
  have hUpNX : ∀ p ∈ UpN, p ∈ Xneg := by
    intro p hp; rw [𝓐           ] at hp; rcases hp with ⟨q, hq, rfl⟩
    exact 𝒻                       _ (hUpX q hq)
  have hUpNInc : ∀ k (hk : k + 1 < UpN.length), lexLt (UpN[k]'(𝒞                 hk)) (UpN[k + 1]'hk) := by
    intro k hk; simp only [UpN, 𝒳              ] at hk
    simpa [UpN] using lexLt_neg (hUpDec k hk)
  have hUpNSup : ∀ k (hk : k + 1 < UpN.length), ∀ u ∈ Xneg, orient (UpN[k]'(𝒞                 hk)) (UpN[k + 1]'hk) u ≥ 0 := by
    intro k hk u hu; simp only [UpN, 𝒳              ] at hk
    rw [𝒰               ] at hu; rcases hu with ⟨v, hv, rfl⟩
    simp only [UpN, 𝒴               , orient_neg]; exact hUpSup k hk v hv
  have hUpNVert : ∀ k (hk : k + 1 < UpN.length), (UpN[k]'(𝒞                 hk)).1 = (UpN[k + 1]'hk).1 → (UpN[k]'(𝒞                 hk)).1 = (-x_min).1 := by
    intro k hk heq; simp only [UpN, 𝒳              ] at hk
    simp only [UpN, 𝒴               , Prod.fst_neg] at heq ⊢
    have := hUpVert k hk (by linarith); linarith
  have hLoNX : ∀ p ∈ LoN, p ∈ Xneg := by
    intro p hp; rw [𝓐           ] at hp; rcases hp with ⟨q, hq, rfl⟩
    exact 𝒻                       _ (hLoX q hq)
  have hLoNDec : ∀ k (hk : k + 1 < LoN.length), lexLt (LoN[k + 1]'hk) (LoN[k]'(𝒞                 hk)) := by
    intro k hk; simp only [LoN, 𝒳              ] at hk
    simpa [LoN] using lexLt_neg (hLoInc k hk)
  have hLoNSup : ∀ k (hk : k + 1 < LoN.length), ∀ u ∈ Xneg, orient (LoN[k]'(𝒞                 hk)) (LoN[k + 1]'hk) u ≥ 0 := by
    intro k hk u hu; simp only [LoN, 𝒳              ] at hk
    rw [𝒰               ] at hu; rcases hu with ⟨v, hv, rfl⟩
    simp only [LoN, 𝒴               , orient_neg]; exact hLoSup k hk v hv
  have hLoNVert : ∀ k (hk : k + 1 < LoN.length), (LoN[k]'(𝒞                 hk)).1 = (LoN[k + 1]'hk).1 → (LoN[k]'(𝒞                 hk)).1 = (-x_max).1 := by
    intro k hk heq; simp only [LoN, 𝒳              ] at hk
    simp only [LoN, 𝒴               , Prod.fst_neg] at heq ⊢
    have := hLoVert k hk (by linarith); linarith
  have hneg_min_all : ∀ u ∈ Xneg, lexLe (-x_max) u := by
    intro u hu; rw [𝒰               ] at hu; rcases hu with ⟨v, hv, rfl⟩
    rcases hmax_all v hv with h | rfl
    · exact Or.inl (lexLt_neg h)
    · exact Or.inr rfl
  have hneg_max_all : ∀ u ∈ Xneg, lexLe u (-x_min) := by
    intro u hu; rw [𝒰               ] at hu; rcases hu with ⟨v, hv, rfl⟩
    rcases hmin_all v hv with h | rfl
    · exact Or.inl (lexLt_neg h)
    · exact Or.inr rfl
  have hres := lowerHull_vs_upperHull_nonneg (a := a) (b := b) (j := i)
    hUpNX hUpNInc hUpNSup hUpNVert hLoNX hLoNDec hLoNSup hLoNVert hneg_min_all hneg_max_all
    hab (by omega) (by omega)
  simp only [UpN, LoN, 𝒴               , orient_neg] at hres
  exact hres

private lemma hullPoly_of_chains {X : Finset Pt} {x_min x_max : Pt}
    (hnc : IsNonCollinear X) (hminX : x_min ∈ X) (hmaxX : x_max ∈ X) (hminlt : lexLt x_min x_max)
    (hmin_all : ∀ u ∈ X, lexLe x_min u) (hmax_all : ∀ u ∈ X, lexLe u x_max)
    {Lo Up L : List Pt} {r s : ℕ}
    (hLo_len : 2 ≤ Lo.length) (hUp_len : 2 ≤ Up.length)
    (hr_eq : r = Lo.length - 1) (hs_eq : s = Up.length - 1)
    (hLlen_eq : L.length = r + s)
    (hL_get_lo : ∀ i (hiL : i < L.length) (hiLo : i < Lo.length), i < r → L[i]'hiL = Lo[i]'hiLo)
    (hL_get_up : ∀ j (hjL : r + j < L.length) (hjUp : j < Up.length), j < s → L[r + j]'hjL = Up[j]'hjUp)
    (hL_mem : ∀ p ∈ L, p ∈ Lo ∨ p ∈ Up)
    (hLo0' : Lo[0]'(𝒩                  𝒯               hLo_len) = x_min)
    (hLoLast' : Lo[Lo.length - 1]'(𝓍          (𝒩                  𝒯               hLo_len) 𝓁              ) = x_max)
    (hLoX : ∀ p ∈ Lo, p ∈ X)
    (hLoInc : ∀ i (hi : i + 1 < Lo.length), lexLt (Lo[i]'(𝒞                 hi)) (Lo[i + 1]'hi))
    (hLoSup : ∀ i (hi : i + 1 < Lo.length), ∀ u ∈ X, orient (Lo[i]'(𝒞                 hi)) (Lo[i + 1]'hi) u ≥ 0)
    (hLoSeg : ∀ i (hi : i + 1 < Lo.length), ∀ u ∈ X, u ∉ openSegment ℝ (Lo[i]'(𝒞                 hi)) (Lo[i + 1]'hi))
    (hLoVert : ∀ i (hi : i + 1 < Lo.length), (Lo[i]'(𝒞                 hi)).1 = (Lo[i + 1]'hi).1 → (Lo[i]'(𝒞                 hi)).1 = x_max.1)
    (hUp0 : Up[0]'(𝒩                  𝒯               hUp_len) = x_max)
    (hUpLast : Up[Up.length - 1]'(𝓍          (𝒩                  𝒯               hUp_len) 𝓁              ) = x_min)
    (hUpX : ∀ p ∈ Up, p ∈ X)
    (hUpDec : ∀ i (hi : i + 1 < Up.length), lexLt (Up[i + 1]'hi) (Up[i]'(𝒞                 hi)))
    (hUpSup : ∀ i (hi : i + 1 < Up.length), ∀ u ∈ X, orient (Up[i]'(𝒞                 hi)) (Up[i + 1]'hi) u ≥ 0)
    (hUpSeg : ∀ i (hi : i + 1 < Up.length), ∀ u ∈ X, u ∉ openSegment ℝ (Up[i]'(𝒞                 hi)) (Up[i + 1]'hi))
    (hUpVert : ∀ i (hi : i + 1 < Up.length), (Up[i]'(𝒞                 hi)).1 = (Up[i + 1]'hi).1 → (Up[i]'(𝒞                 hi)).1 = x_min.1)
    (hUpTri : ∀ a b c (hab : a < b) (hbc : b < c) (hc : c < Up.length),
      orient (Up[a]'(𝒹            hab (𝒹            hbc hc))) (Up[b]'(𝒹            hbc hc)) (Up[c]'hc) ≥ 0)
    (hUpBdy : ∀ i (hi : i + 1 < Up.length), ∀ u ∈ X, orient (Up[i]'(𝒞                 hi)) (Up[i + 1]'hi) u = 0 → u ∈ Up) :
    Nonempty (HullPoly X) := by
  have hL_get_lo_le : ∀ i (hiL : i < L.length) (hiLo : i < Lo.length), i ≤ r → L[i]'hiL = Lo[i]'hiLo := by
    intro i hiL hiLo hi
    rcases eq_or_lt_of_le hi with heq | hlt
    · have h1 : L[i]'hiL = L[r + 0]'(by omega) := by congr 1
      have h2 : Lo[i]'hiLo = Lo[Lo.length - 1]'(by omega) := by congr 1; omega
      exact ((h1.trans (hL_get_up 0 (by omega) (by omega) (by omega))).trans hUp0).trans (h2.trans hLoLast').symm
    · exact hL_get_lo i hiL hiLo hlt
  have hL_get_up' : ∀ k (hkL : k < L.length) (hkUp : k - r < Up.length), r ≤ k → L[k]'hkL = Up[k - r]'hkUp := by
    intro k hkL hkUp hk1
    have h1 : L[k]'hkL = L[r + (k - r)]'(by omega) := by congr 1; omega
    exact h1.trans (hL_get_up (k - r) (by omega) hkUp (by omega))
  have hL_get_lo_eq : ∀ i (hiM : i % L.length < L.length) (hiLo : i < Lo.length),
      i ≤ r → L[i % L.length]'hiM = Lo[i]'hiLo := by
    intro i hiM hiLo hi
    have h1 : L[i % L.length]'hiM = L[i]'(by omega) := by
      congr 1; exact 𝓇                (by omega)
    exact h1.trans (hL_get_lo_le i (by omega) hiLo hi)
  have hL_get_up_eq : ∀ j (hjM : (r + j) % L.length < L.length) (hjUp : j < Up.length),
      j ≤ s → L[(r + j) % L.length]'hjM = Up[j]'hjUp := by
    intro j hjM hjUp hj
    rcases eq_or_lt_of_le hj with heq | hlt
    · have h1 : L[(r + j) % L.length]'hjM = L[0]'(by omega) := by
        congr 1; rw [heq, ← hLlen_eq, 𝓬           ]
      have h2 : Up[j]'hjUp = Up[Up.length - 1]'(by omega) := by congr 1; omega
      exact ((h1.trans (hL_get_lo 0 (by omega) (by omega) (by omega))).trans hLo0').trans (h2.trans hUpLast).symm
    · have h1 : L[(r + j) % L.length]'hjM = L[r + j]'(by omega) := by
        congr 1; exact 𝓇                (by omega)
      exact h1.trans (hL_get_up j (by omega) hjUp hlt)
  have hLsub : ∀ p ∈ L, p ∈ X := fun p hp =>
    (hL_mem p hp).elim (hLoX p) (hUpX p)
  have hLo_lt : ∀ i j (hij : i < j) (hj : j < Lo.length), lexLt (Lo[i]'(𝒹            hij hj)) (Lo[j]'hj) := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (𝒾                 hij) with rfl | h
      · exact hLoInc i hj
      · exact lexLt_trans (ih h (𝒞                 hj)) (hLoInc j hj)
  have hUp_lt : ∀ i j (hij : i < j) (hj : j < Up.length), lexLt (Up[j]'hj) (Up[i]'(𝒹            hij hj)) := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (𝒾                 hij) with rfl | h
      · exact hUpDec i hj
      · exact lexLt_trans (hUpDec j hj) (ih h (𝒞                 hj))
  have hLlen3 : 3 ≤ L.length := by
    rcases hnc with ⟨pa, hpa, pb, hpb, pc, hpc, hpabc⟩
    by_contra hlt
    have hLo1 : Lo[1]'(by omega) = x_max := by
      have : Lo[1]'(by omega) = Lo[Lo.length - 1]'(by omega) := by congr 1; omega
      exact this.trans hLoLast'
    have hUp1 : Up[1]'(by omega) = x_min := by
      have : Up[1]'(by omega) = Up[Up.length - 1]'(by omega) := by congr 1; omega
      exact this.trans hUpLast
    have hcol : ∀ u ∈ X, orient x_min x_max u = 0 := fun u hu => by
      have h1 : orient x_min x_max u ≥ 0 := by
        rw [← hLo0', ← hLo1]; exact hLoSup 0 (by omega) u hu
      have h2 : orient x_max x_min u ≥ 0 := by
        rw [← hUp0, ← hUp1]; exact hUpSup 0 (by omega) u hu
      rw [orient_swap12] at h2; linarith
    have hne : x_min ≠ x_max := fun h => lexLt_irrefl _ (h ▸ hminlt)
    obtain ⟨ta, hta⟩ := eq_affine_of_orient_zero hne (hcol pa hpa)
    obtain ⟨tb, htb⟩ := eq_affine_of_orient_zero hne (hcol pb hpb)
    obtain ⟨tc, htc⟩ := eq_affine_of_orient_zero hne (hcol pc hpc)
    have hzero : orient pa pb pc = 0 := by
      rw [hta, htb, htc]
      simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    linarith
  have hLpos : 0 < L.length := 𝒩                  (by decide) hLlen3
  have hLedge : ∀ i (hi : i < L.length), ∀ u ∈ X,
      orient (L[i]'hi) (L[(i + 1) % L.length]'(𝒱          _ hLpos)) u ≥ 0 := by
    intro i hi u hu
    by_cases hir : i < r
    · rw [hL_get_lo i hi (by omega) hir, hL_get_lo_eq (i + 1) _ (by omega) (by omega)]
      exact hLoSup i (by omega) u hu
    · have heq1 : L[i]'hi = Up[i - r]'(by omega) := hL_get_up' i hi (by omega) (by omega)
      have heq2 : L[(i + 1) % L.length]'(𝒱          _ hLpos) = Up[i - r + 1]'(by omega) := by
        have h1 : L[(i + 1) % L.length]'(𝒱          _ hLpos) =
            L[(r + (i - r + 1)) % L.length]'(𝒱          _ hLpos) := by congr 2; omega
        exact h1.trans (hL_get_up_eq (i - r + 1) _ (by omega) (by omega))
      rw [heq1, heq2]
      exact hUpSup (i - r) (by omega) u hu
  have hLseg : ∀ i (hi : i < L.length), ∀ u ∈ X,
      u ∉ openSegment ℝ (L[i]'hi) (L[(i + 1) % L.length]'(𝒱          _ hLpos)) := by
    intro i hi u hu
    by_cases hir : i < r
    · rw [hL_get_lo i hi (by omega) hir, hL_get_lo_eq (i + 1) _ (by omega) (by omega)]
      exact hLoSeg i (by omega) u hu
    · have heq1 : L[i]'hi = Up[i - r]'(by omega) := hL_get_up' i hi (by omega) (by omega)
      have heq2 : L[(i + 1) % L.length]'(𝒱          _ hLpos) = Up[i - r + 1]'(by omega) := by
        have h1 : L[(i + 1) % L.length]'(𝒱          _ hLpos) =
            L[(r + (i - r + 1)) % L.length]'(𝒱          _ hLpos) := by congr 2; omega
        exact h1.trans (hL_get_up_eq (i - r + 1) _ (by omega) (by omega))
      rw [heq1, heq2]
      exact hUpSeg (i - r) (by omega) u hu
  have hLnodup : L.Nodup := by
    rw [𝓃                               ]
    intro a b heq
    rcases a with ⟨i, hi⟩; rcases b with ⟨j, hj⟩
    ext
    simp only at heq ⊢
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi heq.symm (Ne.symm hne) (by omega)
    by_cases hjr : j < r
    · rw [hL_get_lo i hi (by omega) (by omega), hL_get_lo j hj (by omega) hjr] at heq
      exact lexLt_irrefl _ (heq ▸ hLo_lt i j hlt (by omega))
    · by_cases hir : i < r
      · rw [hL_get_lo i hi (by omega) hir, hL_get_up' j hj (by omega) (by omega)] at heq
        by_cases hj0 : j = r
        · have hsub0 : Up[j - r]'(by omega) = Up[0]'(𝒩                  𝒯               hUp_len) := by congr 1; omega
          rw [hsub0, hUp0] at heq
          have hlt_m : lexLt (Lo[i]'(by omega)) x_max := by
            rw [← hLoLast']; exact hLo_lt i (Lo.length - 1) (by omega) (by omega)
          exact lexLt_irrefl _ (heq ▸ hlt_m)
        · by_cases hi0 : i = 0
          · have h0eq : Lo[i]'(by omega) = Lo[0]'(𝒩                  𝒯               hLo_len) := by congr 1
            rw [h0eq, hLo0'] at heq
            have hlt_m : lexLt x_min (Up[j - r]'(by omega)) := by
              rw [← hUpLast]; exact hUp_lt (j - r) (Up.length - 1) (by omega) (by omega)
            exact lexLt_irrefl _ (heq ▸ hlt_m)
          · exact hullPoly_lo_up_disjoint hnc hminX hmaxX hminlt
              hLo_len hLoX hLoInc hLoSup hLo0' hLoLast' hUp_len hUpDec hUpSup hUp0 hUpLast hUpTri
              (by omega) (by omega) (by omega) (by omega) heq
      · rw [hL_get_up' i hi (by omega) (by omega), hL_get_up' j hj (by omega) (by omega)] at heq
        exact lexLt_irrefl _ (heq ▸ hUp_lt (i - r) (j - r) (by omega) (by omega))
  have hLtriple : ∀ a b c (hab : a < b) (hbc : b < c) (hc : c < L.length),
      orient (L[a]'(𝒹            hab (𝒹            hbc hc))) (L[b]'(𝒹            hbc hc)) (L[c]'hc) ≥ 0 := by
    intro a b c hab hbc hc
    by_cases hcr : c ≤ r
    · rw [hL_get_lo a _ (by omega) (by omega), hL_get_lo b _ (by omega) (by omega), hL_get_lo_le c hc (by omega) hcr]
      exact lowerHull_triple_nonneg hLoX hLoInc hLoSup hab hbc (by omega)
    · by_cases hbr : b ≤ r
      · rw [hL_get_lo a _ (by omega) (by omega), hL_get_lo_le b _ (by omega) hbr, hL_get_up' c hc (by omega) (by omega)]
        exact lowerHull_vs_upperHull_nonneg hLoX hLoInc hLoSup hLoVert hUpX hUpDec hUpSup hUpVert
          hmin_all hmax_all hab (by omega) (by omega)
      · by_cases har : r ≤ a
        · rw [hL_get_up' a _ (by omega) har, hL_get_up' b _ (by omega) (by omega), hL_get_up' c hc (by omega) (by omega)]
          exact hUpTri (a - r) (b - r) (c - r) (by omega) (by omega) (by omega)
        · by_cases ha0 : a = 0
          · have ha : L[a]'(𝒹            hab (𝒹            hbc hc)) = Up[s]'(by omega) := by
              have h0 : L[a]'(𝒹            hab (𝒹            hbc hc)) = L[0]'hLpos := by congr 1
              have h1 := hL_get_lo 0 hLpos (𝒩                  𝒯               hLo_len) (by omega)
              have h2 : Up[s]'(by omega) = Up[Up.length - 1]'(𝓍          (𝒩                  𝒯               hUp_len) 𝓁              ) := by congr 1
              rw [h0, h1, hLo0', h2, hUpLast]
            rw [ha, hL_get_up' b _ (by omega) (by omega), hL_get_up' c hc (by omega) (by omega), orient_cyclic]
            exact hUpTri (b - r) (c - r) s (by omega) (by omega) (by omega)
          · rw [hL_get_lo a _ (by omega) (by omega), hL_get_up' b _ (by omega) (by omega), hL_get_up' c hc (by omega) (by omega), orient_cyclic]
            exact upperHull_vs_lowerHull_nonneg hLoX hLoInc hLoSup hLoVert hUpX hUpDec hUpSup hUpVert
              hmin_all hmax_all (by omega) (by omega) (by omega)
  have hLbdy : ∀ u ∈ X,
      (∃ i, ∃ hi : i < L.length, orient (L[i]'hi) (L[(i + 1) % L.length]'(𝒱          _ hLpos)) u = 0) →
      u ∈ L := by
    intro u hu ⟨i, hi, ho⟩
    by_cases hir : i < r
    · rw [hL_get_lo i hi (by omega) hir, hL_get_lo_eq (i + 1) _ (by omega) (by omega)] at ho
      have huLo : u ∈ Lo := lowerHull_mem_of_orient_zero hLo_len hLoX hLoInc hLoSup hLoSeg
        (by rw [hLo0']; exact hmin_all) (by rw [hLoLast']; exact hmax_all) (by omega) hu ho
      by_cases hu_max : u = x_max
      · rw [hu_max]
        have hr_x : L[r]'(by omega) = x_max := by
          have h1 : L[r]'(by omega) = L[r + 0]'(by omega) := by congr 1
          exact (h1.trans (hL_get_up 0 (by omega) (𝒩                  𝒯               hUp_len) (by omega))).trans hUp0
        rw [← hr_x]; exact 𝒦                _
      · rw [𝓉                   ] at huLo
        rcases huLo with ⟨k, hk, rfl⟩
        have hkr : k < r := by
          by_contra hge
          have hkeq : Lo[k]'hk = Lo[Lo.length - 1]'(𝓍          (𝒩                  𝒯               hLo_len) 𝓁              ) := by congr 1; omega
          exact hu_max (hkeq.trans hLoLast')
        rw [← hL_get_lo k (by omega) hk hkr]; exact 𝒦                _
    · have heq1 : L[i]'hi = Up[i - r]'(by omega) := hL_get_up' i hi (by omega) (by omega)
      have heq2 : L[(i + 1) % L.length]'(𝒱          _ hLpos) = Up[i - r + 1]'(by omega) := by
        have h1 : L[(i + 1) % L.length]'(𝒱          _ hLpos) =
            L[(r + (i - r + 1)) % L.length]'(𝒱          _ hLpos) := by congr 2; omega
        exact h1.trans (hL_get_up_eq (i - r + 1) _ (by omega) (by omega))
      rw [heq1, heq2] at ho
      have huUp : u ∈ Up := hUpBdy (i - r) (by omega) u hu ho
      by_cases hu_min : u = x_min
      · rw [hu_min]
        have h0 : L[0]'hLpos = x_min := (hL_get_lo 0 hLpos (𝒩                  𝒯               hLo_len) (by omega)).trans hLo0'
        rw [← h0]; exact 𝒦                _
      · rw [𝓉                   ] at huUp
        rcases huUp with ⟨k, hk, rfl⟩
        have hks : k < s := by
          by_contra hge
          have hkeq : Up[k]'hk = Up[Up.length - 1]'(𝓍          (𝒩                  𝒯               hUp_len) 𝓁              ) := by congr 1; omega
          exact hu_min (hkeq.trans hUpLast)
        rw [← hL_get_up k (by omega) hk hks]; exact 𝒦                _
  exact ⟨⟨L, hLlen3, hLnodup, hLsub, hLedge, hLseg, hLtriple, hLbdy⟩⟩

private lemma exists_hullPoly {X : Finset Pt} (hnc : IsNonCollinear X) : Nonempty (HullPoly X) := by
  classical
  rcases hnc with ⟨pa, hpa, pb, hpb, pc, hpc, hpabc⟩
  have hXne : X.Nonempty := ⟨pa, hpa⟩
  obtain ⟨x_min, hminX, hmin_all'⟩ := exists_min_of_strict_total lexLt
    (fun _ _ _ => lexLt_trans)
    (fun a b hab => by rcases lexLt_trichotomy a b with h | h | h; exact Or.inl h; exact absurd h hab; exact Or.inr h)
    X hXne
  obtain ⟨x_max, hmaxX, hmax_all'⟩ := exists_min_of_strict_total (fun a b => lexLt b a)
    (fun _ _ _ h1 h2 => lexLt_trans h2 h1)
    (fun a b hab => by rcases lexLt_trichotomy a b with h | h | h; exact Or.inr h; exact absurd h hab; exact Or.inl h)
    X hXne
  have hmin_all : ∀ u ∈ X, lexLe x_min u := fun u hu => by
    by_cases h : u = x_min; exact Or.inr h.symm; exact Or.inl (hmin_all' u hu h)
  have hmax_all : ∀ u ∈ X, lexLe u x_max := fun u hu => by
    by_cases h : u = x_max; exact Or.inr h; exact Or.inl (hmax_all' u hu h)
  have hx_lt : x_min.1 < x_max.1 := by
    have hle : x_min.1 ≤ x_max.1 := lexLe_fst_le (hmin_all x_max hmaxX)
    by_contra hge
    have heq : x_min.1 = x_max.1 := by linarith
    have hall : ∀ u ∈ X, u.1 = x_min.1 := fun u hu => by
      have h1 : x_min.1 ≤ u.1 := lexLe_fst_le (hmin_all u hu)
      have h2 : u.1 ≤ x_max.1 := lexLe_fst_le (hmax_all u hu)
      linarith
    have : orient pa pb pc = 0 := by
      unfold orient; rw [hall pa hpa, hall pb hpb, hall pc hpc]; ring
    linarith
  have hminlt : lexLt x_min x_max := Or.inl hx_lt
  obtain ⟨Lo, hLo_len, hLo0, hLoLast, hLoX, hLoInc, hLoSup, hLoSeg, hLoVert⟩ :=
    exists_lowerHull X x_min x_max hminX hmaxX hminlt hmin_all hmax_all
  obtain ⟨Up, hUp_len, hUp0, hUpLast, hUpX, hUpDec, hUpSup, hUpSeg, hUpVert, hUpTri, hUpBdy⟩ :=
    upperHull_of_lowerHull X x_min x_max hminX hmaxX hminlt hmin_all hmax_all
  have hLo0' : Lo[0]'(𝒩                  𝒯               hLo_len) = x_min := by
    have hq := 𝒲                        (𝒩                  𝒯               hLo_len)
    rw [hq] at hLo0; exact 𝒿               hLo0
  have hLoLast' : Lo[Lo.length - 1]'(𝓍          (𝒩                  𝒯               hLo_len) 𝓁              ) = x_max := by
    rw [𝓂                        ] at hLoLast
    have hq := 𝒲                        (𝓍          (𝒩                  𝒯               hLo_len) 𝓁              )
    rw [hq] at hLoLast; exact 𝒿               hLoLast
  have hUp0' : Up[0]'(𝒩                  𝒯               hUp_len) = x_max := by
    have hq := 𝒲                        (𝒩                  𝒯               hUp_len)
    rw [hq] at hUp0; exact 𝒿               hUp0
  have hUpLast' : Up[Up.length - 1]'(𝓍          (𝒩                  𝒯               hUp_len) 𝓁              ) = x_min := by
    rw [𝓂                        ] at hUpLast
    have hq := 𝒲                        (𝓍          (𝒩                  𝒯               hUp_len) 𝓁              )
    rw [hq] at hUpLast; exact 𝒿               hUpLast
  have hLlen : (Lo.dropLast ++ Up.dropLast).length = (Lo.length - 1) + (Up.length - 1) := by
    simp
  have hL_get_lo : ∀ i (hiL : i < (Lo.dropLast ++ Up.dropLast).length) (hiLo : i < Lo.length),
      i < Lo.length - 1 → (Lo.dropLast ++ Up.dropLast)[i]'hiL = Lo[i]'hiLo := by
    intro i hiL hiLo hi
    rw [𝒶                        (by simp only [𝓦                   ]; exact hi), 𝓳                    ]
  have hL_get_up : ∀ j (hjL : (Lo.length - 1) + j < (Lo.dropLast ++ Up.dropLast).length) (hjUp : j < Up.length),
      j < Up.length - 1 → (Lo.dropLast ++ Up.dropLast)[(Lo.length - 1) + j]'hjL = Up[j]'hjUp := by
    intro j hjL hjUp hj
    rw [𝓘                         (by simp only [𝓦                   ]; exact Nat.le_add_right _ _)]
    simp only [𝓦                   , Nat.add_sub_cancel_left, 𝓳                    ]
  have hL_mem : ∀ p ∈ Lo.dropLast ++ Up.dropLast, p ∈ Lo ∨ p ∈ Up := by
    intro p hp; rw [𝓽              ] at hp
    exact hp.imp (fun h => 𝓴                    _ h) (fun h => 𝓴                    _ h)
  exact hullPoly_of_chains ⟨pa, hpa, pb, hpb, pc, hpc, hpabc⟩ hminX hmaxX hminlt hmin_all hmax_all
    hLo_len hUp_len rfl rfl hLlen hL_get_lo hL_get_up hL_mem
    hLo0' hLoLast' hLoX hLoInc hLoSup hLoSeg hLoVert
    hUp0' hUpLast' hUpX hUpDec hUpSup hUpSeg hUpVert hUpTri hUpBdy

/-! ## Section 4: HullPoly Geometry (Star Triangulation, Sector Partition, Corners, Disjoint Blocks) -/

private lemma hullPoly_pos {X : Finset Pt} (hp : HullPoly X) : 0 < hp.L.length := by
  have := hp.hlen; omega

private def getC {X : Finset Pt} (hp : HullPoly X) (i : ℕ) : Pt :=
  hp.L[i % hp.L.length]'(𝒱          _ (hullPoly_pos hp))

private lemma getC_mem {X : Finset Pt} (hp : HullPoly X) (i : ℕ) : getC hp i ∈ hp.L :=
  𝒦                _

private lemma getC_mem_X {X : Finset Pt} (hp : HullPoly X) (i : ℕ) : getC hp i ∈ X :=
  hp.hsub _ (getC_mem hp i)

private lemma getC_eq_getElem {X : Finset Pt} (hp : HullPoly X) {i : ℕ} (hi : i < hp.L.length) :
    getC hp i = hp.L[i] := by
  simp only [getC, 𝓇                hi]

private lemma getC_mod {X : Finset Pt} (hp : HullPoly X) (i : ℕ) :
    getC hp (i % hp.L.length) = getC hp i := by
  simp only [getC, 𝓾          ]

private lemma getC_add_len {X : Finset Pt} (hp : HullPoly X) (i : ℕ) :
    getC hp (i + hp.L.length) = getC hp i := by
  simp only [getC, 𝓻                ]

private lemma getC_edge_nonneg {X : Finset Pt} (hp : HullPoly X) (i : ℕ) {u : Pt} (hu : u ∈ X) :
    orient (getC hp i) (getC hp (i + 1)) u ≥ 0 := by
  have h1 : (i % hp.L.length + 1) % hp.L.length = (i + 1) % hp.L.length := by
    simp [𝓎          ]
  have := hp.hedge (i % hp.L.length) (𝒱          _ (hullPoly_pos hp)) u hu
  simpa only [getC, h1] using this

private lemma getC_no_seg {X : Finset Pt} (hp : HullPoly X) (i : ℕ) {u : Pt} (hu : u ∈ X) :
    u ∉ openSegment ℝ (getC hp i) (getC hp (i + 1)) := by
  have h1 : (i % hp.L.length + 1) % hp.L.length = (i + 1) % hp.L.length := by
    simp [𝓎          ]
  have := hp.hno_seg (i % hp.L.length) (𝒱          _ (hullPoly_pos hp)) u hu
  simpa only [getC, h1] using this

private lemma getC_inj {X : Finset Pt} (hp : HullPoly X) {i j : ℕ}
    (hi : i < hp.L.length) (hj : j < hp.L.length) (h : getC hp i = getC hp j) : i = j := by
  rw [getC_eq_getElem hp hi, getC_eq_getElem hp hj] at h
  have hinj := 𝓃.mp                                hp.hnodup
  exact congrArg Fin.val (@hinj ⟨i, hi⟩ ⟨j, hj⟩ h)

private lemma getC_ne_succ {X : Finset Pt} (hp : HullPoly X) (i : ℕ) :
    getC hp i ≠ getC hp (i + 1) := by
  intro h
  have hn := hp.hlen
  have h1 : i % hp.L.length < hp.L.length := 𝒱          _ (hullPoly_pos hp)
  have h2 : (i + 1) % hp.L.length < hp.L.length := 𝒱          _ (hullPoly_pos hp)
  have heq : i % hp.L.length = (i + 1) % hp.L.length := by
    apply getC_inj hp h1 h2
    rwa [getC_mod, getC_mod]
  have hstep : (i + 1) % hp.L.length =
      if i % hp.L.length + 1 = hp.L.length then 0 else i % hp.L.length + 1 := by
    rw [𝓎          , 𝓇                (by omega : 1 < hp.L.length)]
    split_ifs with hlast
    · rw [hlast, 𝓬           ]
    · exact 𝓇                (by omega)
  rw [hstep] at heq
  split_ifs at heq <;> omega

private def PolyInHull {X : Finset Pt} (hp : HullPoly X) (q : Pt) : Prop :=
  ∀ i, orient (getC hp i) (getC hp (i + 1)) q ≥ 0

private def PolyInInt {X : Finset Pt} (hp : HullPoly X) (q : Pt) : Prop :=
  ∀ i, orient (getC hp i) (getC hp (i + 1)) q > 0

private lemma polyInHull_of_mem {X : Finset Pt} (hp : HullPoly X) {u : Pt} (hu : u ∈ X) :
    PolyInHull hp u := fun i => getC_edge_nonneg hp i hu

private lemma mem_poly_iff_not_inInt {X : Finset Pt} (hp : HullPoly X) {u : Pt} (hu : u ∈ X) :
    u ∈ hp.L ↔ ¬ PolyInInt hp u := by
  constructor
  · intro huL hint
    rw [𝓉                   ] at huL
    rcases huL with ⟨i, hi, rfl⟩
    have hpos := hint i
    rw [getC_eq_getElem hp hi, orient_self13] at hpos
    linarith
  · intro hnot
    unfold PolyInInt at hnot
    push Not at hnot
    rcases hnot with ⟨i, hle⟩
    have hge := getC_edge_nonneg hp i hu
    have h0 : orient (getC hp i) (getC hp (i + 1)) u = 0 := by linarith
    apply hp.hbdy u hu
    refine ⟨i % hp.L.length, 𝒱          _ (hullPoly_pos hp), ?_⟩
    have h1 : (i % hp.L.length + 1) % hp.L.length = (i + 1) % hp.L.length := by
      simp [𝓎          ]
    simpa only [getC, h1] using h0

private lemma exists_centroid_inInt {X : Finset Pt} (hp : HullPoly X) (hnc : IsNonCollinear X) :
    ∃ g : Pt, PolyInInt hp g := by
  rcases hnc with ⟨a, ha, b, hb, c, hc, habc⟩
  refine ⟨((a.1 + b.1 + c.1) / 3, (a.2 + b.2 + c.2) / 3), fun i => ?_⟩
  have h1 := getC_edge_nonneg hp i ha
  have h2 := getC_edge_nonneg hp i hb
  have h3 := getC_edge_nonneg hp i hc
  have hsum : orient (getC hp i) (getC hp (i + 1)) ((a.1 + b.1 + c.1) / 3, (a.2 + b.2 + c.2) / 3) =
      (orient (getC hp i) (getC hp (i + 1)) a + orient (getC hp i) (getC hp (i + 1)) b +
       orient (getC hp i) (getC hp (i + 1)) c) / 3 := by
    unfold orient; ring
  rw [hsum]
  by_contra hle
  push Not at hle
  have hz1 : orient (getC hp i) (getC hp (i + 1)) a = 0 := by linarith
  have hz2 : orient (getC hp i) (getC hp (i + 1)) b = 0 := by linarith
  have hz3 : orient (getC hp i) (getC hp (i + 1)) c = 0 := by linarith
  have hne := getC_ne_succ hp i
  obtain ⟨ta, hta⟩ := eq_affine_of_orient_zero hne hz1
  obtain ⟨tb, htb⟩ := eq_affine_of_orient_zero hne hz2
  obtain ⟨tc, htc⟩ := eq_affine_of_orient_zero hne hz3
  have : orient a b c = 0 := by
    rw [hta, htb, htc]
    simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  linarith

/-- On any supporting line of `hp`, any `w ∈ PolyInHull hp` lies on a closed boundary edge. -/
private lemma hullPoly_on_edge_mem_seg {X : Finset Pt} (hp : HullPoly X) {z w : Pt}
    (hz : PolyInInt hp z) (hw : PolyInHull hp w) {i₀ : ℕ}
    (h0 : orient (getC hp i₀) (getC hp (i₀ + 1)) w = 0) :
    ∃ k < hp.L.length, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      w = (1 - t) • getC hp k + t • getC hp (k + 1) := by
  classical
  let n := hp.L.length
  have hn : 0 < n := hullPoly_pos hp
  let a := getC hp i₀
  let b := getC hp (i₀ + 1)
  have hab : a ≠ b := getC_ne_succ hp i₀
  have hzab : orient z a b > 0 := by rw [orient_cyclic]; exact hz i₀
  let s : Pt → ℝ := fun p => orient z a p / orient z a b
  have hparam : ∀ p, orient a b p = 0 → p = (1 - s p) • a + s p • b := by
    intro p hp0
    obtain ⟨t, ht⟩ := eq_affine_of_orient_zero hab hp0
    have hst : s p = t := by
      simp only [s, ht, orient_affine3, orient_self23]
      have hne : orient z a b ≠ 0 := ne_of_gt hzab
      field_simp [hne]; ring
    rw [hst]; exact ht
  have horient_line : ∀ p q, orient a b p = 0 → orient a b q = 0 →
      orient z p q = (s q - s p) * orient z a b := by
    intro p q hp0 hq0
    have hp' := hparam p hp0; have hq' := hparam q hq0
    conv_lhs => rw [hp', hq']
    simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have horient_prev : ∀ u p q, orient a b p = 0 → orient a b q = 0 →
      orient u p q = (s q - s p) * orient a b u := by
    intro u p q hp0 hq0
    have hp' := hparam p hp0; have hq' := hparam q hq0
    conv_lhs => rw [hp', hq']
    simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  let E := (𝒬            n).filter (fun j => orient a b (getC hp j) = 0)
  have hEne : E.Nonempty := ⟨i₀ % n, by
    simp only [E, 𝒜                , 𝒪               ]
    exact ⟨𝒱          _ hn, by rw [getC_mod]; exact orient_self13 a b⟩⟩
  obtain ⟨jmin, hjminE, hjmin⟩ := 𝓛                       E (fun j => s (getC hp j)) hEne
  obtain ⟨jmax, hjmaxE, hjmax⟩ := 𝓌                       E (fun j => s (getC hp j)) hEne
  have hjmin0 : orient a b (getC hp jmin) = 0 := (𝒜.mp                 hjminE).2
  have hjmax0 : orient a b (getC hp jmax) = 0 := (𝒜.mp                 hjmaxE).2
  have hjmin_le : s (getC hp jmin) ≤ s w := by
    let p := (jmin + n - 1) % n
    have hp_next : getC hp (p + 1) = getC hp jmin := by
      have hlt : jmin < n := 𝒪.mp                (𝒜.mp                 hjminE).1
      have hmod : (p + 1) % n = jmin % n := by
        simp only [p]
        rw [𝓎          , 𝓾          , ← 𝓎          ]
        have heq : jmin + n - 1 + 1 = jmin + n := by omega
        rw [heq, 𝓻                ]
      simp only [getC, n] at hmod ⊢
      simp only [hmod]
    have hp_pos : orient a b (getC hp p) > 0 := by
      have hge := getC_edge_nonneg hp i₀ (getC_mem_X hp p)
      rcases eq_or_lt_of_le hge with heq | hgt
      · exfalso
        have hpE : p ∈ E := 𝒜.mpr                 ⟨𝒪.mpr                (𝒱          _ hn), heq.symm⟩
        have hle := hjmin p hpE
        have hpos : orient z (getC hp p) (getC hp jmin) > 0 := by
          rw [← hp_next, orient_cyclic]; exact hz p
        rw [horient_line _ _ heq.symm hjmin0] at hpos
        nlinarith
      · exact hgt
    have hhw : orient (getC hp p) (getC hp jmin) w ≥ 0 := by rw [← hp_next]; exact hw p
    rw [horient_prev _ _ _ hjmin0 h0] at hhw
    nlinarith
  have hjmax_ge : s w ≤ s (getC hp jmax) := by
    let q := (jmax + 1) % n
    have hq_eq : getC hp q = getC hp (jmax + 1) := getC_mod hp (jmax + 1)
    have hq_pos : orient a b (getC hp q) > 0 := by
      have hge := getC_edge_nonneg hp i₀ (getC_mem_X hp q)
      rcases eq_or_lt_of_le hge with heq | hgt
      · exfalso
        have hqE : q ∈ E := 𝒜.mpr                 ⟨𝒪.mpr                (𝒱          _ hn), heq.symm⟩
        have hge' := hjmax q hqE
        have hpos : orient z (getC hp jmax) (getC hp q) > 0 := by
          rw [hq_eq, orient_cyclic]; exact hz jmax
        rw [horient_line _ _ hjmax0 heq.symm] at hpos
        nlinarith
      · exact hgt
    have hhw : orient (getC hp jmax) (getC hp q) w ≥ 0 := by rw [hq_eq]; exact hw jmax
    have hswap : orient (getC hp jmax) (getC hp q) w = -orient (getC hp q) (getC hp jmax) w :=
      orient_swap12 _ _ _
    rw [hswap, horient_prev _ _ _ hjmax0 h0] at hhw
    nlinarith
  let Eleft := E.filter (fun j => s (getC hp j) ≤ s w)
  have hElne : Eleft.Nonempty := ⟨jmin, 𝒜.mpr                 ⟨hjminE, hjmin_le⟩⟩
  obtain ⟨k, hkEl, hkmax⟩ := 𝓌                       Eleft (fun j => s (getC hp j)) hElne
  have hkE : k ∈ E := (𝒜.mp                 hkEl).1
  have hks_le : s (getC hp k) ≤ s w := (𝒜.mp                 hkEl).2
  have hkn : k < n := 𝒪.mp                (𝒜.mp                 hkE).1
  have hk0 : orient a b (getC hp k) = 0 := (𝒜.mp                 hkE).2
  rcases eq_or_lt_of_le hks_le with heq | hlt
  · refine ⟨k, hkn, 0, le_rfl, zero_le_one, ?_⟩
    rw [hparam w h0, ← heq, ← hparam _ hk0]; simp
  · let k1 := (k + 1) % n
    have hk1_eq : getC hp k1 = getC hp (k + 1) := getC_mod hp (k + 1)
    have hk1_0 : orient a b (getC hp k1) = 0 := by
      have hge := getC_edge_nonneg hp i₀ (getC_mem_X hp k1)
      rcases eq_or_lt_of_le hge with h | hpos
      · exact h.symm
      · exfalso
        have hhw : orient (getC hp k) (getC hp k1) w ≥ 0 := by rw [hk1_eq]; exact hw k
        have hswap : orient (getC hp k) (getC hp k1) w = -orient (getC hp k1) (getC hp k) w :=
          orient_swap12 _ _ _
        rw [hswap, horient_prev _ _ _ hk0 h0] at hhw
        nlinarith
    have hk1_gt : s (getC hp k) < s (getC hp k1) := by
      have hpos : orient z (getC hp k) (getC hp k1) > 0 := by
        rw [hk1_eq, orient_cyclic]; exact hz k
      rw [horient_line _ _ hk0 hk1_0] at hpos
      nlinarith
    have hsw_lt : s w < s (getC hp k1) := by
      by_contra hle; push Not at hle
      have hk1El : k1 ∈ Eleft := 𝒜.mpr                
        ⟨𝒜.mpr                 ⟨𝒪.mpr                (𝒱          _ hn), hk1_0⟩, hle⟩
      have := hkmax k1 hk1El
      linarith
    let t := (s w - s (getC hp k)) / (s (getC hp k1) - s (getC hp k))
    refine ⟨k, hkn, t, div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith), ?_⟩
    rw [← hk1_eq, hparam w h0, hparam (getC hp k) hk0, hparam (getC hp k1) hk1_0]
    have hne : s (getC hp k1) - s (getC hp k) ≠ 0 := by linarith
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, t]; field_simp [hne]; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, t]; field_simp [hne]; ring

/-- Sector coverage around any interior point `z`: every `u ≠ z` lies in some closed cone `(L[k], L[k+1])`. -/
private lemma hullPoly_sector_cover {X : Finset Pt} (hp : HullPoly X) {z u : Pt}
    (hz : PolyInInt hp z) (huz : u ≠ z) :
    ∃ k < hp.L.length, orient z (getC hp k) u ≥ 0 ∧ orient z u (getC hp (k + 1)) ≥ 0 := by
  classical
  let n := hp.L.length
  have hn : 0 < n := hullPoly_pos hp
  let det : ℕ → ℝ := fun i =>
    ((getC hp (i + 1)).1 - (getC hp i).1) * (u.2 - z.2) -
    ((getC hp (i + 1)).2 - (getC hp i).2) * (u.1 - z.1)
  have hsum_zero : ∑ i ∈ 𝒬            n, det i = 0 := by
    have htele1 : ∑ i ∈ 𝒬            n, ((getC hp (i + 1)).1 - (getC hp i).1) = 0 := by
      rw [𝓥                    (fun i => (getC hp i).1)]
      simp [getC, n]
    have htele2 : ∑ i ∈ 𝒬            n, ((getC hp (i + 1)).2 - (getC hp i).2) = 0 := by
      rw [𝓥                    (fun i => (getC hp i).2)]
      simp [getC, n]
    calc ∑ i ∈ 𝒬            n, det i
        = (∑ i ∈ 𝒬            n, ((getC hp (i + 1)).1 - (getC hp i).1)) * (u.2 - z.2) -
          (∑ i ∈ 𝒬            n, ((getC hp (i + 1)).2 - (getC hp i).2)) * (u.1 - z.1) := by
            simp only [det, 𝔂                     , ← 𝔅             ]
      _ = 0 := by rw [htele1, htele2]; ring
  have hex_neg : ∃ i ∈ 𝒬            n, det i < 0 := by
    by_contra hno; push Not at hno
    have hall0 : ∀ i ∈ 𝒬            n, det i = 0 := by
      intro i hi
      by_contra hne
      have hpos : 0 < det i := lt_of_le_of_ne (hno i hi) (Ne.symm hne)
      have hsum_pos : 0 < ∑ j ∈ 𝒬            n, det j :=
        𝔃               hno ⟨i, hi, hpos⟩
      linarith
    -- Every edge vector is parallel to u - z ≠ 0, so L[0], L[1], L[2] are collinear, contradicting hz!
    have hcol_all : ∀ i < n, orient z (getC hp 0) (getC hp i) = orient z (getC hp 0) (getC hp 0) →
        True := fun _ _ _ => trivial
    have hpar : ∀ i < n, ((getC hp (i + 1)).1 - (getC hp i).1) * (u.2 - z.2) =
        ((getC hp (i + 1)).2 - (getC hp i).2) * (u.1 - z.1) := fun i hi => by
      have := hall0 i (𝒪.mpr                hi); simp only [det] at this; linarith
    -- Wait: edge 0 → 1 and edge 1 → 2 are both parallel to u - z ≠ 0, so orient L[0] L[1] L[2] = 0!
    -- Even better: for EVERY i, orient L[i] L[i+1] z has the same sign? Wait: all L[i] lie on a single line
    -- parallel to u - z, so orient L[0] L[1] L[i] = 0 for all i, hence orient L[i] L[i+1] L[j] = 0...
    -- Simplest: pick c = (u.2 - z.2, -(u.1 - z.1)) ≠ 0; dot c L[i] is constant!
    -- So ∑_{i=0}^{n-1} orient L[i] L[i+1] z = 0? Wait: orient a b z = (b-a)×(z-a), and since L[i] = L[0] + t_i(u-z):
    -- orient L[0] L[1] z = t_1 * ((u-z)×(z-L[0])) and orient L[i] L[i+1] z = (t_{i+1}-t_i)*((u-z)×(z-L[0])),
    -- so ∑_{i=0}^{n-1} orient L[i] L[i+1] z = 0, contradicting EVERY term > 0 (hz)!
    have hlin : ∀ i, ∃ t : ℝ, getC hp i = getC hp 0 + t • (u - z) := by
      intro i
      induction i with
      | zero => exact ⟨0, by simp⟩
      | succ j ih =>
        rcases ih with ⟨t, ht⟩
        have hj := hall0 (j % n) (𝒪.mpr                (𝒱          _ hn))
        have hj' : ((getC hp (j + 1)).1 - (getC hp j).1) * (u.2 - z.2) -
            ((getC hp (j + 1)).2 - (getC hp j).2) * (u.1 - z.1) = 0 := by
          have hg1 : getC hp (j % n) = getC hp j := getC_mod hp j
          have hg2 : getC hp (j % n + 1) = getC hp (j + 1) := by
            have h1 : (j % n + 1) % hp.L.length = (j + 1) % hp.L.length := by
              simp [n, 𝓎          ]
            simp only [getC, h1]
          simpa only [det, hg1, hg2] using hj
        by_cases h1 : u.1 - z.1 ≠ 0
        · refine ⟨t + ((getC hp (j + 1)).1 - (getC hp j).1) / (u.1 - z.1), ?_⟩
          ext
          · have hx := congrArg Prod.fst ht
            simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul] at hx ⊢
            field_simp [h1]; linarith
          · have hy := congrArg Prod.snd ht
            simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul] at hy ⊢
            field_simp [h1]
            have hmul : ((getC hp (j + 1)).2 - (getC hp j).2) * (u.1 - z.1) =
                ((getC hp (j + 1)).1 - (getC hp j).1) * (u.2 - z.2) := by linarith
            have hy' : (getC hp j).2 * (u.1 - z.1) = ((getC hp 0).2 + t * (u.2 - z.2)) * (u.1 - z.1) := by
              rw [hy]
            linarith
        · push Not at h1
          have h2 : u.2 - z.2 ≠ 0 := by intro h2; apply huz; ext <;> linarith
          have hx0 : (getC hp (j + 1)).1 - (getC hp j).1 = 0 := by
            have : ((getC hp (j + 1)).1 - (getC hp j).1) * (u.2 - z.2) = 0 := by rw [h1] at hj'; linarith
            exact (mul_eq_zero.mp this).resolve_right h2
          refine ⟨t + ((getC hp (j + 1)).2 - (getC hp j).2) / (u.2 - z.2), ?_⟩
          ext
          · have hx := congrArg Prod.fst ht
            simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul] at hx ⊢
            rw [h1] at hx ⊢; linarith
          · have hy := congrArg Prod.snd ht
            simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul] at hy ⊢
            field_simp [h2]; linarith
    have hsum_pos : 0 < ∑ i ∈ 𝒬            n, orient (getC hp i) (getC hp (i + 1)) z :=
      𝔄              (fun i _ => hz i) (𝔊.mpr                         (by omega))
    have hsum_eq : ∑ i ∈ 𝒬            n, orient (getC hp i) (getC hp (i + 1)) z = 0 := by
      have hterm : ∀ i, orient (getC hp i) (getC hp (i + 1)) z =
          orient (getC hp 0) (getC hp (i + 1)) z - orient (getC hp 0) (getC hp i) z := by
        intro i
        obtain ⟨t1, ht1⟩ := hlin i
        obtain ⟨t2, ht2⟩ := hlin (i + 1)
        rw [ht1, ht2]
        simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                   Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
      simp_rw [hterm]
      rw [𝓥                    (fun i => orient (getC hp 0) (getC hp i) z)]
      simp [getC, n]
    linarith
  let Neg := (𝒬            n).filter (fun i => det i < 0)
  have hNeg_ne : Neg.Nonempty := by
    rcases hex_neg with ⟨i, hi, hdi⟩
    exact ⟨i, 𝒜.mpr                 ⟨hi, hdi⟩⟩
  let ratio : ℕ → ℝ := fun i => orient (getC hp i) (getC hp (i + 1)) z / (-det i)
  obtain ⟨i₀, hi₀Neg, hi₀min⟩ := 𝓛                       Neg ratio hNeg_ne
  have hdi₀ : det i₀ < 0 := (𝒜.mp                 hi₀Neg).2
  let t₀ := ratio i₀
  have ht₀_pos : 0 < t₀ := div_pos (hz i₀) (by linarith)
  let w : Pt := z + t₀ • (u - z)
  have horient_w : ∀ j, orient (getC hp j) (getC hp (j + 1)) w =
      orient (getC hp j) (getC hp (j + 1)) z + t₀ * det j := by
    intro j
    simp only [w, det, orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
               Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
  have hw_inHull : PolyInHull hp w := by
    intro j
    have hg1 : getC hp (j % n) = getC hp j := getC_mod hp j
    have hg2 : getC hp (j % n + 1) = getC hp (j + 1) := by
      have h1 : (j % n + 1) % hp.L.length = (j + 1) % hp.L.length := by simp [n, 𝓎          ]
      simp only [getC, h1]
    have hmod_eq : orient (getC hp j) (getC hp (j + 1)) w =
        orient (getC hp (j % n)) (getC hp (j % n + 1)) w := by rw [hg1, hg2]
    rw [hmod_eq, horient_w]
    by_cases hneg : det (j % n) < 0
    · have hjNeg : j % n ∈ Neg := 𝒜.mpr                 ⟨𝒪.mpr                (𝒱          _ hn), hneg⟩
      have hle : t₀ ≤ ratio (j % n) := hi₀min (j % n) hjNeg
      simp only [ratio] at hle
      have hmul := (le_div_iff₀ (by linarith : 0 < -det (j % n))).mp hle
      linarith
    · push Not at hneg
      have := hz (j % n); nlinarith
  have hw_zero : orient (getC hp i₀) (getC hp (i₀ + 1)) w = 0 := by
    rw [horient_w]
    simp only [t₀, ratio]
    have hne : det i₀ ≠ 0 := by linarith
    have hneg : -det i₀ ≠ 0 := by linarith
    field_simp [hne, hneg]; ring
  obtain ⟨k, hkn, s, hs0, hs1, hws⟩ := hullPoly_on_edge_mem_seg hp hz hw_inHull hw_zero
  refine ⟨k, hkn, ?_, ?_⟩
  · have h1 : orient z (getC hp k) w = t₀ * orient z (getC hp k) u := by
      simp only [w, orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                 Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
    have h2 : orient z (getC hp k) w = s * orient z (getC hp k) (getC hp (k + 1)) := by
      rw [hws, orient_affine3, orient_self23]; ring
    have hpos : orient z (getC hp k) (getC hp (k + 1)) > 0 := by rw [orient_cyclic]; exact hz k
    nlinarith
  · have h1 : orient z w (getC hp (k + 1)) = t₀ * orient z u (getC hp (k + 1)) := by
      simp only [w, orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                 Prod.fst_sub, Prod.snd_sub, smul_eq_mul]; ring
    have h2 : orient z w (getC hp (k + 1)) = (1 - s) * orient z (getC hp k) (getC hp (k + 1)) := by
      rw [hws, orient_affine2, orient_self23]; ring
    have hpos : orient z (getC hp k) (getC hp (k + 1)) > 0 := by rw [orient_cyclic]; exact hz k
    nlinarith

/-- Open sectors around `z` for distinct edges of `hp` are pairwise disjoint. -/
private lemma hullPoly_openSector_disjoint {X : Finset Pt} (hp : HullPoly X) {z u : Pt}
    (hz : PolyInInt hp z) {i j : ℕ} (hi : i < hp.L.length) (hj : j < hp.L.length) (hij : i ≠ j)
    (hui1 : orient z (getC hp i) u > 0) (hui2 : orient z u (getC hp (i + 1)) > 0)
    (huj1 : orient z (getC hp j) u > 0) (huj2 : orient z u (getC hp (j + 1)) > 0) : False := by
  let pi := getC hp i
  let qi := getC hp (i + 1)
  let pj := getC hp j
  let qj := getC hp (j + 1)
  have hzi : orient z pi qi > 0 := by rw [orient_cyclic]; exact hz i
  have hzj : orient z pj qj > 0 := by rw [orient_cyclic]; exact hz j
  let αi := orient z u qi
  let βi := orient z pi u
  let αj := orient z u qj
  let βj := orient z pj u
  have hsi : αi + βi > 0 := by linarith
  have hsj : αj + βj > 0 := by linarith
  let t1 := orient z pi qi / (αi + βi)
  let t2 := orient z pj qj / (αj + βj)
  have ht1 : 0 < t1 := div_pos hzi hsi
  have ht2 : 0 < t2 := div_pos hzj hsj
  let w1 : Pt := z + t1 • (u - z)
  let w2 : Pt := z + t2 • (u - z)
  have hw1_seg : w1 = (αi / (αi + βi)) • pi + (βi / (αi + βi)) • qi := by
    have hne' : orient z u qi + orient z pi u ≠ 0 := ne_of_gt hsi
    ext
    · simp only [w1, t1, αi, βi, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      field_simp [hne']; unfold orient; ring
    · simp only [w1, t1, αi, βi, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      field_simp [hne']; unfold orient; ring
  have hw2_seg : w2 = (αj / (αj + βj)) • pj + (βj / (αj + βj)) • qj := by
    have hne' : orient z u qj + orient z pj u ≠ 0 := ne_of_gt hsj
    ext
    · simp only [w2, t2, αj, βj, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
      field_simp [hne']; unfold orient; ring
    · simp only [w2, t2, αj, βj, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      field_simp [hne']; unfold orient; ring
  have hw1_0 : orient pi qi w1 = 0 := by
    rw [hw1_seg, show αi / (αi + βi) = 1 - βi / (αi + βi) by field_simp [ne_of_gt hsi]; ring,
        orient_affine3, orient_self13, orient_self23]; ring
  have hw2_0 : orient pj qj w2 = 0 := by
    rw [hw2_seg, show αj / (αj + βj) = 1 - βj / (αj + βj) by field_simp [ne_of_gt hsj]; ring,
        orient_affine3, orient_self13, orient_self23]; ring
  have hw2_ge_i : orient pi qi w2 ≥ 0 := by
    rw [hw2_seg, show αj / (αj + βj) = 1 - βj / (αj + βj) by field_simp [ne_of_gt hsj]; ring,
        orient_affine3]
    have h1 := getC_edge_nonneg hp i (getC_mem_X hp j)
    have h2 := getC_edge_nonneg hp i (getC_mem_X hp (j + 1))
    have hα : 0 < αj / (αj + βj) := div_pos huj2 hsj
    have hβ : 0 < βj / (αj + βj) := div_pos huj1 hsj
    have h1m : 1 - βj / (αj + βj) = αj / (αj + βj) := by field_simp [ne_of_gt hsj]; ring
    rw [h1m]; nlinarith
  have hw1_ge_j : orient pj qj w1 ≥ 0 := by
    rw [hw1_seg, show αi / (αi + βi) = 1 - βi / (αi + βi) by field_simp [ne_of_gt hsi]; ring,
        orient_affine3]
    have h1 := getC_edge_nonneg hp j (getC_mem_X hp i)
    have h2 := getC_edge_nonneg hp j (getC_mem_X hp (i + 1))
    have hα : 0 < αi / (αi + βi) := div_pos hui2 hsi
    have hβ : 0 < βi / (αi + βi) := div_pos hui1 hsi
    have h1m : 1 - βi / (αi + βi) = αi / (αi + βi) := by field_simp [ne_of_gt hsi]; ring
    rw [h1m]; nlinarith
  have ht2_le : t2 ≤ t1 := by
    have hrel : orient pi qi w2 = (1 - t2 / t1) * orient pi qi z + (t2 / t1) * orient pi qi w1 := by
      have hw2_eq : w2 = (1 - t2 / t1) • z + (t2 / t1) • w1 := by
        have hne : t1 ≠ 0 := ne_of_gt ht1
        ext <;> simp only [w1, w2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> field_simp [hne] <;> ring
      rw [hw2_eq, orient_affine3]
    rw [hw1_0] at hrel
    have hpos : orient pi qi z > 0 := hz i
    have hle1 : t2 / t1 ≤ 1 := by nlinarith
    exact (div_le_one ht1).mp hle1
  have ht1_le : t1 ≤ t2 := by
    have hrel : orient pj qj w1 = (1 - t1 / t2) * orient pj qj z + (t1 / t2) * orient pj qj w2 := by
      have hw1_eq : w1 = (1 - t1 / t2) • z + (t1 / t2) • w2 := by
        have hne : t2 ≠ 0 := ne_of_gt ht2
        ext <;> simp only [w1, w2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Prod.fst_sub, Prod.snd_sub, smul_eq_mul] <;> field_simp [hne] <;> ring
      rw [hw1_eq, orient_affine3]
    rw [hw2_0] at hrel
    have hpos : orient pj qj z > 0 := hz j
    have hle1 : t1 / t2 ≤ 1 := by nlinarith
    exact (div_le_one ht2).mp hle1
  have hteq : t1 = t2 := le_antisymm ht1_le ht2_le
  have hweq : w1 = w2 := by simp only [w1, w2, hteq]
  have hw2_0i : orient pi qi w2 = 0 := hweq ▸ hw1_0
  -- So pj and qj both lie on line pi qi!
  have hpj0 : orient pi qi pj = 0 := by
    rw [hw2_seg, show αj / (αj + βj) = 1 - βj / (αj + βj) by field_simp [ne_of_gt hsj]; ring,
        orient_affine3] at hw2_0i
    have h1 := getC_edge_nonneg hp i (getC_mem_X hp j)
    have h2 := getC_edge_nonneg hp i (getC_mem_X hp (j + 1))
    have hα : 0 < αj / (αj + βj) := div_pos huj2 hsj
    have hβ : 0 < βj / (αj + βj) := div_pos huj1 hsj
    have h1m : 1 - βj / (αj + βj) = αj / (αj + βj) := by field_simp [ne_of_gt hsj]; ring
    rw [h1m] at hw2_0i; nlinarith
  have hqj0 : orient pi qi qj = 0 := by
    rw [hw2_seg, show αj / (αj + βj) = 1 - βj / (αj + βj) by field_simp [ne_of_gt hsj]; ring,
        orient_affine3] at hw2_0i
    have h1 := getC_edge_nonneg hp i (getC_mem_X hp j)
    have h2 := getC_edge_nonneg hp i (getC_mem_X hp (j + 1))
    have hα : 0 < αj / (αj + βj) := div_pos huj2 hsj
    have hβ : 0 < βj / (αj + βj) := div_pos huj1 hsj
    have h1m : 1 - βj / (αj + βj) = αj / (αj + βj) := by field_simp [ne_of_gt hsj]; ring
    rw [h1m] at hw2_0i; nlinarith
  -- Parametrize line pi qi via s(p) = orient z pi p / orient z pi qi
  have hpiqi : pi ≠ qi := getC_ne_succ hp i
  obtain ⟨sp, hsp⟩ := eq_affine_of_orient_zero hpiqi hpj0
  obtain ⟨sq, hsq⟩ := eq_affine_of_orient_zero hpiqi hqj0
  have hsp_lt_sq : sp < sq := by
    have hpos : orient z pj qj > 0 := hzj
    rw [hsp, hsq] at hpos
    have : orient z ((1 - sp) • pi + sp • qi) ((1 - sq) • pi + sq • qi) =
        (sq - sp) * orient z pi qi := by
      simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    nlinarith
  have hsp_not : ¬ (0 < sp ∧ sp < 1) := by
    rintro ⟨h0, h1⟩
    exact getC_no_seg hp i (getC_mem_X hp j) (mem_openSegment_iff_param pi qi pj |>.mpr ⟨sp, h0, h1, hsp⟩)
  have hsq_not : ¬ (0 < sq ∧ sq < 1) := by
    rintro ⟨h0, h1⟩
    exact getC_no_seg hp i (getC_mem_X hp (j + 1)) (mem_openSegment_iff_param pi qi qj |>.mpr ⟨sq, h0, h1, hsq⟩)
  let sw := βi / (αi + βi)
  have hsw0 : 0 < sw := div_pos hui1 hsi
  have hsw1 : sw < 1 := (div_lt_one hsi).mpr (by linarith)
  have hw1_sw : w1 = (1 - sw) • pi + sw • qi := by
    rw [hw1_seg]; congr 1
    have : αi / (αi + βi) = 1 - sw := by simp only [sw]; field_simp [ne_of_gt hsi]; ring
    rw [this]
  -- Also w1 = w2 is strictly between pj and qj, so sp < sw < sq!
  have hsw_between : sp < sw ∧ sw < sq := by
    have hmu0 : 0 < βj / (αj + βj) := div_pos huj1 hsj
    have hmu1 : βj / (αj + βj) < 1 := (div_lt_one hsj).mpr (by linarith)
    have hcomb : w1 = (1 - βj / (αj + βj)) • pj + (βj / (αj + βj)) • qj := by
      rw [hweq, hw2_seg]
      have : αj / (αj + βj) = 1 - βj / (αj + βj) := by field_simp [ne_of_gt hsj]; ring
      rw [this]
    have hsweq : sw = (1 - βj / (αj + βj)) * sp + (βj / (αj + βj)) * sq := by
      have h1 : orient z pi w1 = sw * orient z pi qi := by
        rw [hw1_sw, orient_affine3, orient_self23]; ring
      have h2 : orient z pi w1 = ((1 - βj / (αj + βj)) * sp + (βj / (αj + βj)) * sq) *
          orient z pi qi := by
        rw [hcomb, hsp, hsq]
        simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      nlinarith
    exact ⟨by nlinarith, by nlinarith⟩
  have hsp_le0 : sp ≤ 0 := by
    by_contra h; push Not at h
    exact hsp_not ⟨h, by linarith⟩
  have hsq_ge1 : 1 ≤ sq := by
    by_contra h; push Not at h
    exact hsq_not ⟨by linarith, h⟩
  rcases eq_or_lt_of_le hsp_le0 with hsp0 | hsplt
  · -- sp = 0 ⇒ pj = pi, contradicting hij!
    have heqp : pj = pi := by rw [hsp, hsp0]; simp
    exact hij (getC_inj hp hi hj heqp.symm)
  · -- sp < 0 < 1 ≤ sq ⇒ pi ∈ openSegment pj qj, contradicting getC_no_seg!
    apply getC_no_seg hp j (getC_mem_X hp i)
    rw [mem_openSegment_iff_param]
    refine ⟨-sp / (sq - sp), div_pos (by linarith) (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
    change pi = (1 - -sp / (sq - sp)) • pj + (-sp / (sq - sp)) • qj
    rw [hsp, hsq]
    have hne : sq - sp ≠ 0 := by linarith
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [hne] <;> ring

/-- Star triangulation: any affine `orient a b` nonneg/pos on `hp.L` is nonneg/pos on `PolyInHull hp`. -/
private lemma polyInHull_orient_nonneg {X : Finset Pt} (hp : HullPoly X) {z w a b : Pt}
    (hz : PolyInInt hp z) (hw : PolyInHull hp w)
    (hL : ∀ i, orient a b (getC hp i) ≥ 0) (hz0 : orient a b z ≥ 0) :
    orient a b w ≥ 0 := by
  by_cases hwz : w = z
  · rwa [hwz]
  · obtain ⟨k, _, h1, h2⟩ := hullPoly_sector_cover hp hz hwz
    have h3 : orient (getC hp k) (getC hp (k + 1)) w ≥ 0 := hw k
    have hpos : orient z (getC hp k) (getC hp (k + 1)) > 0 := by rw [orient_cyclic]; exact hz k
    have hid := orient_linear_comb z (getC hp k) (getC hp (k + 1)) a b w
    have h2' : orient (getC hp (k + 1)) z w ≥ 0 := by
      have : orient (getC hp (k + 1)) z w = orient z w (getC hp (k + 1)) := by unfold orient; ring
      linarith
    have hLk := hL k
    have hLk1 := hL (k + 1)
    nlinarith

private lemma polyInHull_orient_pos {X : Finset Pt} (hp : HullPoly X) {z w a b : Pt}
    (hz : PolyInInt hp z) (hw : PolyInHull hp w)
    (hL : ∀ i, orient a b (getC hp i) > 0) (hz0 : orient a b z > 0) :
    orient a b w > 0 := by
  by_cases hwz : w = z
  · rwa [hwz]
  · obtain ⟨k, _, h1, h2⟩ := hullPoly_sector_cover hp hz hwz
    have h3 : orient (getC hp k) (getC hp (k + 1)) w ≥ 0 := hw k
    have hpos : orient z (getC hp k) (getC hp (k + 1)) > 0 := by rw [orient_cyclic]; exact hz k
    have hid := orient_linear_comb z (getC hp k) (getC hp (k + 1)) a b w
    have hsum := orient_sum z (getC hp k) (getC hp (k + 1)) w
    have h2' : orient (getC hp (k + 1)) z w ≥ 0 := by
      have : orient (getC hp (k + 1)) z w = orient z w (getC hp (k + 1)) := by unfold orient; ring
      linarith
    have hLk := hL k
    have hLk1 := hL (k + 1)
    have hprod : orient (getC hp k) (getC hp (k + 1)) w * orient a b z +
        orient (getC hp (k + 1)) z w * orient a b (getC hp k) +
        orient z (getC hp k) w * orient a b (getC hp (k + 1)) > 0 := by
      by_cases ha : orient (getC hp k) (getC hp (k + 1)) w > 0
      · nlinarith
      · by_cases hb : orient (getC hp (k + 1)) z w > 0
        · nlinarith
        · have hc : orient z (getC hp k) w > 0 := by linarith
          nlinarith
    nlinarith

/-- Star triangulation using the centroid of any 3 non-collinear points of `X`. -/
private lemma polyInHull_orient_nonneg_of_X {X : Finset Pt} (hp : HullPoly X)
    (hnc : IsNonCollinear X) {w a b : Pt} (hw : PolyInHull hp w)
    (hX : ∀ u ∈ X, orient a b u ≥ 0) : orient a b w ≥ 0 := by
  rcases hnc with ⟨pa, hpa, pb, hpb, pc, hpc, habc⟩
  let g : Pt := ((pa.1 + pb.1 + pc.1) / 3, (pa.2 + pb.2 + pc.2) / 3)
  have hg : PolyInInt hp g := by
    intro i
    have h1 := getC_edge_nonneg hp i hpa
    have h2 := getC_edge_nonneg hp i hpb
    have h3 := getC_edge_nonneg hp i hpc
    have hsum : orient (getC hp i) (getC hp (i + 1)) g =
        (orient (getC hp i) (getC hp (i + 1)) pa + orient (getC hp i) (getC hp (i + 1)) pb +
         orient (getC hp i) (getC hp (i + 1)) pc) / 3 := by
      simp only [g, orient]; ring
    rw [hsum]
    by_contra hle; push Not at hle
    have hz1 : orient (getC hp i) (getC hp (i + 1)) pa = 0 := by linarith
    have hz2 : orient (getC hp i) (getC hp (i + 1)) pb = 0 := by linarith
    have hz3 : orient (getC hp i) (getC hp (i + 1)) pc = 0 := by linarith
    have hne := getC_ne_succ hp i
    obtain ⟨ta, hta⟩ := eq_affine_of_orient_zero hne hz1
    obtain ⟨tb, htb⟩ := eq_affine_of_orient_zero hne hz2
    obtain ⟨tc, htc⟩ := eq_affine_of_orient_zero hne hz3
    have : orient pa pb pc = 0 := by
      rw [hta, htb, htc]
      simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    linarith
  have hg0 : orient a b g ≥ 0 := by
    have hsum : orient a b g = (orient a b pa + orient a b pb + orient a b pc) / 3 := by
      simp only [g, orient]; ring
    rw [hsum]; linarith [hX pa hpa, hX pb hpb, hX pc hpc]
  exact polyInHull_orient_nonneg hp hg hw (fun i => hX _ (getC_mem_X hp i)) hg0

private lemma polyInHull_orient_pos_of_X {X : Finset Pt} (hp : HullPoly X)
    (hnc : IsNonCollinear X) {w a b : Pt} (hw : PolyInHull hp w)
    (hX : ∀ u ∈ X, orient a b u > 0) : orient a b w > 0 := by
  rcases hnc with ⟨pa, hpa, pb, hpb, pc, hpc, habc⟩
  let g : Pt := ((pa.1 + pb.1 + pc.1) / 3, (pa.2 + pb.2 + pc.2) / 3)
  have hg : PolyInInt hp g := by
    intro i
    have h1 := getC_edge_nonneg hp i hpa
    have h2 := getC_edge_nonneg hp i hpb
    have h3 := getC_edge_nonneg hp i hpc
    have hsum : orient (getC hp i) (getC hp (i + 1)) g =
        (orient (getC hp i) (getC hp (i + 1)) pa + orient (getC hp i) (getC hp (i + 1)) pb +
         orient (getC hp i) (getC hp (i + 1)) pc) / 3 := by
      simp only [g, orient]; ring
    rw [hsum]
    by_contra hle; push Not at hle
    have hz1 : orient (getC hp i) (getC hp (i + 1)) pa = 0 := by linarith
    have hz2 : orient (getC hp i) (getC hp (i + 1)) pb = 0 := by linarith
    have hz3 : orient (getC hp i) (getC hp (i + 1)) pc = 0 := by linarith
    have hne := getC_ne_succ hp i
    obtain ⟨ta, hta⟩ := eq_affine_of_orient_zero hne hz1
    obtain ⟨tb, htb⟩ := eq_affine_of_orient_zero hne hz2
    obtain ⟨tc, htc⟩ := eq_affine_of_orient_zero hne hz3
    have : orient pa pb pc = 0 := by
      rw [hta, htb, htc]
      simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    linarith
  have hg0 : orient a b g > 0 := by
    have hsum : orient a b g = (orient a b pa + orient a b pb + orient a b pc) / 3 := by
      simp only [g, orient]; ring
    rw [hsum]; linarith [hX pa hpa, hX pb hpb, hX pc hpc]
  exact polyInHull_orient_pos hp hg hw (fun i => hX _ (getC_mem_X hp i)) hg0

/-- No interior point can maximize a nontrivial linear functional `orient a b` over `hp.L`. -/
private lemma polyInInt_not_max_orient {X : Finset Pt} (hp : HullPoly X) {q a b : Pt}
    (hq : PolyInInt hp q) (hab : a ≠ b) :
    ∃ p ∈ hp.L, orient a b p > orient a b q := by
  let v : Pt := (-(b.2 - a.2), b.1 - a.1)
  have hv2 : v.1 ^ 2 + v.2 ^ 2 > 0 := by
    have : b.1 - a.1 ≠ 0 ∨ b.2 - a.2 ≠ 0 := by
      by_contra h; push Not at h; apply hab; ext <;> linarith
    rcases this with h | h <;> simp only [v] <;> nlinarith [sq_pos_of_ne_zero h]
  let u : Pt := q + v
  have huq : u ≠ q := by
    intro h
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    simp only [u, Prod.fst_add, Prod.snd_add] at h1 h2
    nlinarith
  obtain ⟨k, _, h1, h2⟩ := hullPoly_sector_cover hp hq huq
  have hpos : orient q (getC hp k) (getC hp (k + 1)) > 0 := by rw [orient_cyclic]; exact hq k
  have hor_u : orient a b u - orient a b q = v.1 ^ 2 + v.2 ^ 2 := by
    simp only [u, v, orient, Prod.fst_add, Prod.snd_add]; ring
  have hdiff : orient q (getC hp k) (getC hp (k + 1)) * (orient a b u - orient a b q) =
      orient q u (getC hp (k + 1)) * (orient a b (getC hp k) - orient a b q) +
      orient q (getC hp k) u * (orient a b (getC hp (k + 1)) - orient a b q) := by
    unfold orient; ring
  by_contra hall; push Not at hall
  have hk1 := hall (getC hp k) (getC_mem hp k)
  have hk2 := hall (getC hp (k + 1)) (getC_mem hp (k + 1))
  nlinarith

/-- Fan triangulation from `L[0]` for any interior point `w`. -/
private lemma hullPoly_fan_triangulation {X : Finset Pt} (hp : HullPoly X) {w : Pt}
    (hw : PolyInInt hp w) :
    ∃ t, 1 ≤ t ∧ t + 1 < hp.L.length ∧
      orient (getC hp 0) (getC hp t) w ≥ 0 ∧
      orient (getC hp t) (getC hp (t + 1)) w > 0 ∧
      orient (getC hp (t + 1)) (getC hp 0) w ≥ 0 ∧
      orient (getC hp 0) (getC hp t) (getC hp (t + 1)) > 0 := by
  let n := hp.L.length
  have hn3 : 3 ≤ n := hp.hlen
  have h1 : orient (getC hp 0) (getC hp 1) w > 0 := hw 0
  have hlast : orient (getC hp 0) (getC hp (n - 1)) w < 0 := by
    have := hw (n - 1)
    have hwrap : getC hp (n - 1 + 1) = getC hp 0 := by
      have : n - 1 + 1 = n := by omega
      simp [getC, this, n]
    rw [hwrap, orient_swap12] at this; linarith
  -- Discrete IVT on f(k) = orient (getC hp 0) (getC hp k) w for k ∈ [1, n-1]
  have hivt : ∀ m, 1 ≤ m → m < n → orient (getC hp 0) (getC hp m) w ≤ 0 →
      ∃ t, 1 ≤ t ∧ t < m ∧
        orient (getC hp 0) (getC hp t) w ≥ 0 ∧ orient (getC hp 0) (getC hp (t + 1)) w ≤ 0 := by
    intro m
    induction m with
    | zero => intro hm; omega
    | succ j ih =>
      intro _ hj hle
      by_cases hj1 : j = 0
      · subst hj1; linarith
      · by_cases hpos : orient (getC hp 0) (getC hp j) w ≥ 0
        · exact ⟨j, by omega, 𝓔                j, hpos, hle⟩
        · push Not at hpos
          obtain ⟨t, ht1, htj, ha, hb⟩ := ih (by omega) (by omega) (le_of_lt hpos)
          exact ⟨t, ht1, by omega, ha, hb⟩
  obtain ⟨t, ht1, ht_lt, ha, hb⟩ := hivt (n - 1) (by omega) (by omega) (le_of_lt hlast)
  have hc : orient (getC hp t) (getC hp (t + 1)) w > 0 := hw t
  have hb' : orient (getC hp (t + 1)) (getC hp 0) w ≥ 0 := by rw [orient_swap12]; linarith
  have htri : orient (getC hp 0) (getC hp t) (getC hp (t + 1)) > 0 := by
    have := orient_sum (getC hp 0) (getC hp t) (getC hp (t + 1)) w
    linarith
  exact ⟨t, ht1, by omega, ha, hc, hb', htri⟩

/-- Cyclic triple monotonicity on `HullPoly`: for any `0 ≤ a < b < c < n`, `orient L[a] L[b] L[c] ≥ 0`. -/
private lemma getC_triple_nonneg {X : Finset Pt} (hp : HullPoly X) {a b c : ℕ}
    (hab : a < b) (hbc : b < c) (hc : c < hp.L.length) :
    orient (getC hp a) (getC hp b) (getC hp c) ≥ 0 := by
  rw [getC_eq_getElem hp (by omega), getC_eq_getElem hp (by omega), getC_eq_getElem hp hc]
  exact hp.htriple a b c hab hbc hc

private def IsCorner {X : Finset Pt} (hp : HullPoly X) (i : ℕ) : Prop :=
  orient (getC hp (i + hp.L.length - 1)) (getC hp i) (getC hp (i + 1)) > 0

private lemma corner_triple_pos {X : Finset Pt} (hp : HullPoly X) {a b c : ℕ}
    (hab : a < b) (hbc : b < c) (hc : c < hp.L.length)
    (ha : IsCorner hp a) (hb : IsCorner hp b) (hc' : IsCorner hp c) :
    orient (getC hp a) (getC hp b) (getC hp c) > 0 := by
  have hge := getC_triple_nonneg hp hab hbc hc
  rcases eq_or_lt_of_le hge with h0 | hpos
  · exfalso
    -- Three distinct points with orient = 0: one lies strictly between the other two, contradicting IsCorner!
    have hne_ab : getC hp a ≠ getC hp b := fun h => by have := getC_inj hp (by omega) (by omega) h; omega
    have hne_bc : getC hp b ≠ getC hp c := fun h => by have := getC_inj hp (by omega) hc h; omega
    have hne_ac : getC hp a ≠ getC hp c := fun h => by have := getC_inj hp (by omega) hc h; omega
    have hmid_contra : ∀ (x y z : Pt) (k : ℕ), getC hp k = y → IsCorner hp k →
        x ∈ X → z ∈ X → x ≠ y → y ≠ z → x ≠ z →
        (∃ t : ℝ, 0 < t ∧ t < 1 ∧ y = (1 - t) • x + t • z) → False := by
      intro x y z k hky hk hxX hzX _ _ hxz ⟨t, ht0, ht1, hy⟩
      let n := hp.L.length
      have hn : 0 < n := hullPoly_pos hp
      have hprev_eq : getC hp ((k + n - 1) + 1) = getC hp k := by
        have : (k + n - 1) + 1 = k + n := by omega
        rw [this, getC_add_len]
      have h1x : orient (getC hp (k + n - 1)) y x ≥ 0 := by
        rw [← hky, ← hprev_eq]; exact getC_edge_nonneg hp (k + n - 1) hxX
      have h1z : orient (getC hp (k + n - 1)) y z ≥ 0 := by
        rw [← hky, ← hprev_eq]; exact getC_edge_nonneg hp (k + n - 1) hzX
      have h2x : orient y (getC hp (k + 1)) x ≥ 0 := by
        rw [← hky]; exact getC_edge_nonneg hp k hxX
      have h2z : orient y (getC hp (k + 1)) z ≥ 0 := by
        rw [← hky]; exact getC_edge_nonneg hp k hzX
      have h10 : orient (getC hp (k + n - 1)) y x = 0 ∧ orient (getC hp (k + n - 1)) y z = 0 := by
        have : (1 - t) * orient (getC hp (k + n - 1)) y x + t * orient (getC hp (k + n - 1)) y z = 0 := by
          rw [← orient_affine3, ← hy, orient_self23]
        exact ⟨by nlinarith, by nlinarith⟩
      have h20 : orient y (getC hp (k + 1)) x = 0 ∧ orient y (getC hp (k + 1)) z = 0 := by
        have : (1 - t) * orient y (getC hp (k + 1)) x + t * orient y (getC hp (k + 1)) z = 0 := by
          rw [← orient_affine3, ← hy, orient_self13]
        exact ⟨by nlinarith, by nlinarith⟩
      -- Both getC hp (k+n-1) and getC hp (k+1) lie on line x z!
      have hp_col : orient x z (getC hp (k + n - 1)) = 0 := by
        have ha' := h10.1; have hb' := h10.2
        rw [hy] at ha' hb'
        simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at ha' hb' ⊢
        nlinarith
      have hq_col : orient x z (getC hp (k + 1)) = 0 := by
        have ha' := h20.1; have hb' := h20.2
        rw [hy] at ha' hb'
        simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at ha' hb' ⊢
        nlinarith
      obtain ⟨sp, hsp⟩ := eq_affine_of_orient_zero hxz hp_col
      obtain ⟨sq, hsq⟩ := eq_affine_of_orient_zero hxz hq_col
      have hzero : orient (getC hp (k + n - 1)) (getC hp k) (getC hp (k + 1)) = 0 := by
        rw [hky, hy, hsp, hsq]
        simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      unfold IsCorner at hk; linarith
    obtain ⟨t, ht⟩ := eq_affine_of_orient_zero hne_ab h0.symm
    by_cases ht0 : t < 0
    · -- a is strictly between c and b!
      have ha_eq : getC hp a = (1 - (-t / (1 - t))) • getC hp c + (-t / (1 - t)) • getC hp b := by
        rw [ht]; have hne : 1 - t ≠ 0 := by linarith
        ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
          field_simp [hne] <;> ring
      exact hmid_contra (getC hp c) (getC hp a) (getC hp b) a rfl ha
        (getC_mem_X hp c) (getC_mem_X hp b) hne_ac.symm hne_ab hne_bc.symm
        ⟨-t / (1 - t), div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith), ha_eq⟩
    · by_cases ht1 : t < 1
      · have ht0' : 0 < t := by
          rcases eq_or_lt_of_le (not_lt.mp ht0) with rfl | h
          · exfalso; apply hne_ac; simpa using ht.symm
          · exact h
        exact hmid_contra (getC hp a) (getC hp c) (getC hp b) c rfl hc'
          (getC_mem_X hp a) (getC_mem_X hp b) hne_ac hne_bc.symm hne_ab ⟨t, ht0', ht1, ht⟩
      · have ht1' : 1 < t := by
          rcases eq_or_lt_of_le (not_lt.mp ht1) with rfl | h
          · exfalso; apply hne_bc; simpa using ht.symm
          · exact h
        have hb_eq : getC hp b = (1 - (1 / t)) • getC hp a + (1 / t) • getC hp c := by
          rw [ht]; have hne : t ≠ 0 := by linarith
          ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
            field_simp [hne] <;> ring
        exact hmid_contra (getC hp a) (getC hp b) (getC hp c) b rfl hb
          (getC_mem_X hp a) (getC_mem_X hp c) hne_ab hne_bc hne_ac
          ⟨1 / t, div_pos zero_lt_one (by linarith), (div_lt_one (by linarith)).mpr ht1', hb_eq⟩
  · exact hpos

/-- Step 3: Every contiguous block of `6 * ℓ` vertices of `hp.L` contains 5 corners (hence `IsConvex5`). -/
private lemma block_five_corners {X : Finset Pt} (hp : HullPoly X) {ℓ s : ℕ}
    (hℓ : 4 ≤ ℓ) (hno : ∀ L ⊆ X, ℓ ≤ L.card → ¬ Collinear ℝ (L : Set Pt))
    (hs : s + 6 * ℓ ≤ hp.L.length) :
    ∃ c0 c1 c2 c3 c4,
      s ≤ c0 ∧ c0 < c1 ∧ c1 < c2 ∧ c2 < c3 ∧ c3 < c4 ∧ c4 < s + 6 * ℓ ∧
      IsConvex5 (getC hp c0) (getC hp c1) (getC hp c2) (getC hp c3) (getC hp c4) := by
  classical
  -- First prove clean strong induction for non-corner run collinearity
  have hrun : ∀ p q, p < q → q < hp.L.length → (∀ j, p < j → j < q → ¬ IsCorner hp j) →
      q - p + 1 < ℓ := by
    intro p q hpq hq hnoc
    let n := hp.L.length
    have hprev_eq : ∀ j, 0 < j → getC hp (j + n - 1) = getC hp (j - 1) := by
      intro j hj
      have : j + n - 1 = (j - 1) + n := by omega
      rw [this]; exact getC_add_len hp (j - 1)
    have hcol : ∀ j, p ≤ j → j ≤ q → orient (getC hp p) (getC hp (p + 1)) (getC hp j) = 0 := by
      intro j
      induction j using 𝓢                       with
      | h j ih =>
        intro hjp hjq
        by_cases hj0 : j = p
        · subst hj0; exact orient_self13 _ _
        by_cases hj1 : j = p + 1
        · subst hj1; exact orient_self23 _ _
        have h1 := ih (j - 1) (by omega) (by omega) (by omega)
        have h2 := ih (j - 2) (by omega) (by omega) (by omega)
        have hne_pp1 : getC hp p ≠ getC hp (p + 1) := getC_ne_succ hp p
        have hne_21 : getC hp (j - 2) ≠ getC hp (j - 1) := by
          have : j - 2 + 1 = j - 1 := by omega
          simpa [this] using getC_ne_succ hp (j - 2)
        have hadj : orient (getC hp (j - 2)) (getC hp (j - 1)) (getC hp j) = 0 := by
          have hnc := hnoc (j - 1) (by omega) (by omega)
          unfold IsCorner at hnc
          rw [hprev_eq (j - 1) (by omega)] at hnc
          have hge : orient (getC hp (j - 2)) (getC hp (j - 1)) (getC hp j) ≥ 0 := by
            have he1 : j - 2 + 1 = j - 1 := by omega
            have he2 : j - 1 + 1 = j := by omega
            simpa [he1, he2] using getC_edge_nonneg hp (j - 2) (getC_mem_X hp j)
          have he1 : j - 1 - 1 = j - 2 := by omega
          have he2 : j - 1 + 1 = j := by omega
          rw [he1, he2] at hnc; linarith
        obtain ⟨t1, ht1⟩ := eq_affine_of_orient_zero hne_pp1 h2
        obtain ⟨t2, ht2⟩ := eq_affine_of_orient_zero hne_pp1 h1
        have ht12 : t1 ≠ t2 := by intro h; apply hne_21; rw [ht1, ht2, h]
        obtain ⟨t3, ht3⟩ := eq_affine_of_orient_zero hne_21 hadj
        rw [ht3, ht1, ht2]
        simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    let Lset : Finset Pt := (𝔣          p q).image (fun j => getC hp j)
    have hLsub : Lset ⊆ X := by
      intro x hx; rw [𝒰               ] at hx; rcases hx with ⟨j, _, rfl⟩; exact getC_mem_X hp j
    have hLcard : Lset.card = q - p + 1 := by
      rw [𝒽                         ]
      · simp; omega
      · intro a ha b hb hab
        simp only [𝓗             , 𝓼             ] at ha hb
        exact getC_inj hp (by omega) (by omega) hab
    have hLcol : Collinear ℝ (Lset : Set Pt) := by
      refine collinear_of_orient_zero (getC_ne_succ hp p) (fun x hx => ?_)
      simp only [𝓗             , Lset, 𝒰               , 𝓼             ] at hx
      rcases hx with ⟨j, ⟨h1, h2⟩, rfl⟩
      exact hcol j h1 h2
    by_contra hge; push Not at hge
    exact hno Lset hLsub (by omega) hLcol
  -- Now prove every subinterval of length ≥ ℓ contains a corner strictly inside!
  have hex_corner : ∀ a, s ≤ a → a + ℓ < s + 6 * ℓ → ∃ c, a < c ∧ c < a + ℓ ∧ IsCorner hp c := by
    intro a ha1 ha2
    by_contra hno_c; push Not at hno_c
    have hlt := hrun a (a + ℓ) (by omega) (by omega) hno_c
    omega
  obtain ⟨c0, hc0a, hc0b, hC0⟩ := hex_corner s le_rfl (by omega)
  obtain ⟨c1, hc1a, hc1b, hC1⟩ := hex_corner (s + ℓ) (by omega) (by omega)
  obtain ⟨c2, hc2a, hc2b, hC2⟩ := hex_corner (s + 2 * ℓ) (by omega) (by omega)
  obtain ⟨c3, hc3a, hc3b, hC3⟩ := hex_corner (s + 3 * ℓ) (by omega) (by omega)
  obtain ⟨c4, hc4a, hc4b, hC4⟩ := hex_corner (s + 4 * ℓ) (by omega) (by omega)
  refine ⟨c0, c1, c2, c3, c4, by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  refine ⟨
    corner_triple_pos hp (by omega) (by omega) (by omega) hC0 hC1 hC2,
    corner_triple_pos hp (by omega) (by omega) (by omega) hC0 hC1 hC3,
    corner_triple_pos hp (by omega) (by omega) (by omega) hC0 hC1 hC4,
    corner_triple_pos hp (by omega) (by omega) (by omega) hC0 hC2 hC3,
    corner_triple_pos hp (by omega) (by omega) (by omega) hC0 hC2 hC4,
    corner_triple_pos hp (by omega) (by omega) (by omega) hC0 hC3 hC4,
    corner_triple_pos hp (by omega) (by omega) (by omega) hC1 hC2 hC3,
    corner_triple_pos hp (by omega) (by omega) (by omega) hC1 hC2 hC4,
    corner_triple_pos hp (by omega) (by omega) (by omega) hC1 hC3 hC4,
    corner_triple_pos hp (by omega) (by omega) (by omega) hC2 hC3 hC4⟩

/-- Any point in `InInt5` of 5 vertices of `hp` lies in `PolyInInt hp` AND strictly on the block side of the chord. -/
private lemma inInt5_mem_polyInInt_and_chord {X : Finset Pt} (hp : HullPoly X)
    {s B c0 c1 c2 c3 c4 : ℕ} {q : Pt}
    (hs0 : s ≤ c0) (h01 : c0 < c1) (h12 : c1 < c2) (h23 : c2 < c3) (h34 : c3 < c4)
    (hc4 : c4 < s + B) (hsB : s + B ≤ hp.L.length)
    (hcvx : IsConvex5 (getC hp c0) (getC hp c1) (getC hp c2) (getC hp c3) (getC hp c4))
    (hq : InInt5 (getC hp c0) (getC hp c1) (getC hp c2) (getC hp c3) (getC hp c4) q) :
    PolyInInt hp q ∧ orient (getC hp (s + B - 1)) (getC hp s) q > 0 := by
  let p0 := getC hp c0; let p1 := getC hp c1; let p2 := getC hp c2
  let p3 := getC hp c3; let p4 := getC hp c4
  -- Helper: any affine `orient a b` nonneg on p0..p4 and not identically zero on diagonals is > 0 at q!
  have hpos_of_nonneg : ∀ a b : Pt,
      orient a b p0 ≥ 0 → orient a b p1 ≥ 0 → orient a b p2 ≥ 0 →
      orient a b p3 ≥ 0 → orient a b p4 ≥ 0 →
      ¬ (orient a b p0 = 0 ∧ orient a b p2 = 0) →
      ¬ (orient a b p0 = 0 ∧ orient a b p3 = 0) →
      orient a b q > 0 := by
    intro a b h0 h1 h2 h3 h4 h02 h03
    have hnot_tri : ∀ x y z, orient x y z > 0 →
        orient a b x ≥ 0 → orient a b y ≥ 0 → orient a b z ≥ 0 →
        ¬ (orient a b x = 0 ∧ orient a b y = 0 ∧ orient a b z = 0) →
        orient y z q ≥ 0 → orient z x q ≥ 0 → orient x y q ≥ 0 →
        orient y z q > 0 → orient z x q > 0 → orient x y q > 0 → orient a b q > 0 := by
      intro x y z hxyz hx hy hz hnz hq1 hq2 hq3 hq1' hq2' hq3'
      have hid := orient_linear_comb x y z a b q
      by_contra hle; push Not at hle
      have hx0 : orient a b x = 0 := by nlinarith
      have hy0 : orient a b y = 0 := by nlinarith
      have hz0 : orient a b z = 0 := by nlinarith
      exact hnz ⟨hx0, hy0, hz0⟩
    rcases lt_trichotomy (orient p0 p2 q) 0 with hq2 | hq2 | hq2
    · -- q in open triangle (p0, p1, p2)
      exact hnot_tri p0 p1 p2 hcvx.1 h0 h1 h2 (fun ⟨ha, _, hc⟩ => h02 ⟨ha, hc⟩)
        (le_of_lt hq.2.1) (by rw [orient_swap12]; linarith) (le_of_lt hq.1)
        hq.2.1 (by rw [orient_swap12]; linarith) hq.1
    · -- q on open diagonal (p0, p2)
      have hid := orient_linear_comb p0 p1 p2 a b q
      have h1' : orient p1 p2 q > 0 := hq.2.1
      have h2' : orient p2 p0 q = 0 := by rw [orient_swap12]; linarith
      have h3' : orient p0 p1 q > 0 := hq.1
      by_contra hle; push Not at hle
      exact h02 ⟨by nlinarith [hcvx.1], by nlinarith [hcvx.1]⟩
    · rcases lt_trichotomy (orient p0 p3 q) 0 with hq3 | hq3 | hq3
      · -- q in open triangle (p0, p2, p3)
        exact hnot_tri p0 p2 p3 hcvx.2.2.2.1 h0 h2 h3 (fun ⟨ha, hb, _⟩ => h02 ⟨ha, hb⟩)
          (le_of_lt hq.2.2.1) (by rw [orient_swap12]; linarith) (le_of_lt hq2)
          hq.2.2.1 (by rw [orient_swap12]; linarith) hq2
      · -- q on open diagonal (p0, p3)
        have hid := orient_linear_comb p0 p2 p3 a b q
        have h1' : orient p2 p3 q > 0 := hq.2.2.1
        have h2' : orient p3 p0 q = 0 := by rw [orient_swap12]; linarith
        by_contra hle; push Not at hle
        exact h03 ⟨by nlinarith [hcvx.2.2.2.1], by nlinarith [hcvx.2.2.2.1]⟩
      · -- q in open triangle (p0, p3, p4)
        exact hnot_tri p0 p3 p4 hcvx.2.2.2.2.2.1 h0 h3 h4 (fun ⟨ha, hb, _⟩ => h03 ⟨ha, hb⟩)
          (le_of_lt hq.2.2.2.1) (le_of_lt hq.2.2.2.2) (le_of_lt hq3)
          hq.2.2.2.1 hq.2.2.2.2 hq3
  -- Notice: no supporting halfplane can vanish on BOTH endpoints of a diagonal p0 p2 or p0 p3!
  have hdiag_sep : ∀ a b : Pt, a ≠ b →
      orient a b p0 ≥ 0 → orient a b p1 ≥ 0 → orient a b p2 ≥ 0 →
      orient a b p3 ≥ 0 → orient a b p4 ≥ 0 →
      ¬ (orient a b p0 = 0 ∧ orient a b p2 = 0) ∧
      ¬ (orient a b p0 = 0 ∧ orient a b p3 = 0) := by
    intro a b hab h0 h1 h2 h3 h4
    constructor
    · rintro ⟨hz0, hz2⟩
      obtain ⟨t0, ht0⟩ := eq_affine_of_orient_zero hab hz0
      obtain ⟨t2, ht2⟩ := eq_affine_of_orient_zero hab hz2
      -- p1 and p3 lie on opposite sides of line p0 p2 (orient p0 p2 p1 < 0, orient p0 p2 p3 > 0)!
      have hrel1 : orient p0 p2 p1 = (t2 - t0) * orient a b p1 := by
        rw [ht0, ht2]; simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hrel3 : orient p0 p2 p3 = (t2 - t0) * orient a b p3 := by
        rw [ht0, ht2]; simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hneg1 : orient p0 p2 p1 < 0 := by rw [orient_swap23]; linarith [hcvx.1]
      have hpos3 : orient p0 p2 p3 > 0 := hcvx.2.2.2.1
      rcases lt_trichotomy (t2 - t0) 0 with h | h | h <;> nlinarith
    · rintro ⟨hz0, hz3⟩
      obtain ⟨t0, ht0⟩ := eq_affine_of_orient_zero hab hz0
      obtain ⟨t3, ht3⟩ := eq_affine_of_orient_zero hab hz3
      have hrel1 : orient p0 p3 p1 = (t3 - t0) * orient a b p1 := by
        rw [ht0, ht3]; simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hrel4 : orient p0 p3 p4 = (t3 - t0) * orient a b p4 := by
        rw [ht0, ht3]; simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hneg1 : orient p0 p3 p1 < 0 := by rw [orient_swap23]; linarith [hcvx.2.1]
      have hpos4 : orient p0 p3 p4 > 0 := hcvx.2.2.2.2.2.1
      rcases lt_trichotomy (t3 - t0) 0 with h | h | h <;> nlinarith
  constructor
  · intro i
    have h0 := getC_edge_nonneg hp i (getC_mem_X hp c0)
    have h1 := getC_edge_nonneg hp i (getC_mem_X hp c1)
    have h2 := getC_edge_nonneg hp i (getC_mem_X hp c2)
    have h3 := getC_edge_nonneg hp i (getC_mem_X hp c3)
    have h4 := getC_edge_nonneg hp i (getC_mem_X hp c4)
    have hsep := hdiag_sep _ _ (getC_ne_succ hp i) h0 h1 h2 h3 h4
    exact hpos_of_nonneg _ _ h0 h1 h2 h3 h4 hsep.1 hsep.2
  · have hblk_nn : ∀ c, s ≤ c → c ≤ s + B - 1 →
        orient (getC hp (s + B - 1)) (getC hp s) (getC hp c) ≥ 0 := by
      intro c hc1 hc2
      rcases eq_or_lt_of_le hc1 with rfl | h1
      · rw [orient_self23]
      · rcases eq_or_lt_of_le hc2 with rfl | h2
        · rw [orient_self13]
        · rw [orient_cyclic]
          exact getC_triple_nonneg hp h1 h2 (by omega)
    have hne_ch : getC hp (s + B - 1) ≠ getC hp s := fun h => by
      have := getC_inj hp (by omega) (by omega) h; omega
    have h0 := hblk_nn c0 (by omega) (by omega)
    have h1 := hblk_nn c1 (by omega) (by omega)
    have h2 := hblk_nn c2 (by omega) (by omega)
    have h3 := hblk_nn c3 (by omega) (by omega)
    have h4 := hblk_nn c4 (by omega) (by omega)
    have hsep := hdiag_sep _ _ hne_ch h0 h1 h2 h3 h4
    exact hpos_of_nonneg _ _ h0 h1 h2 h3 h4 hsep.1 hsep.2

/-- Disjoint blocks have disjoint strict chord-halfplanes inside `PolyInInt hp`. -/
private lemma disjoint_block_orient_excl {X : Finset Pt} (hp : HullPoly X)
    {s1 s2 B : ℕ} {w : Pt} (hB : 2 ≤ B) (h12 : s1 + B ≤ s2) (h2n : s2 + B ≤ hp.L.length)
    (hw : PolyInInt hp w)
    (h1 : orient (getC hp (s1 + B - 1)) (getC hp s1) w > 0)
    (h2 : orient (getC hp (s2 + B - 1)) (getC hp s2) w > 0) : False := by
  obtain ⟨t, ht1, ht_lt, ha, hc, hb, htri⟩ := hullPoly_fan_triangulation hp hw
  have hmust : ∀ s, s + B ≤ hp.L.length → orient (getC hp (s + B - 1)) (getC hp s) w > 0 →
      s ≤ t ∧ t ≤ s + B - 2 := by
    intro s hsB hpos
    have hout : ∀ j, j < hp.L.length → (j ≤ s ∨ s + B - 1 ≤ j) →
        orient (getC hp (s + B - 1)) (getC hp s) (getC hp j) ≤ 0 := by
      intro j hj hside
      rcases hside with hjle | hjge
      · rcases eq_or_lt_of_le hjle with rfl | hjlt
        · rw [orient_self23]
        · have := getC_triple_nonneg hp hjlt (by omega : s < s + B - 1) (by omega)
          rw [orient_swap12, orient_cyclic']; linarith
      · rcases eq_or_lt_of_le hjge with rfl | hjgt
        · rw [orient_self13]
        · have := getC_triple_nonneg hp (by omega : s < s + B - 1) hjgt hj
          rw [orient_swap12]; linarith
    have h0le : orient (getC hp (s + B - 1)) (getC hp s) (getC hp 0) ≤ 0 :=
      hout 0 (by omega) (Or.inl (𝓵           s))
    by_contra hnot
    have htle : orient (getC hp (s + B - 1)) (getC hp s) (getC hp t) ≤ 0 := by
      apply hout t (by omega); omega
    have ht1le : orient (getC hp (s + B - 1)) (getC hp s) (getC hp (t + 1)) ≤ 0 := by
      apply hout (t + 1) (by omega); omega
    have hid := orient_linear_comb (getC hp 0) (getC hp t) (getC hp (t + 1))
      (getC hp (s + B - 1)) (getC hp s) w
    nlinarith
  have hm1 := hmust s1 (by omega) h1
  have hm2 := hmust s2 h2n h2
  omega

/-! ## Section 5: Convex Layer Tower, Empty Arcs, Followers, Claim 12, Claim 13, Final Pentagon -/

/-- A subset `I ⊆ S` is hull-closed with boundary polygon `hp` if `I = S ∩ PolyInHull hp`. -/
private structure HullLayer (S : Finset Pt) where
  I : Finset Pt
  hIsub : I ⊆ S
  hnc : IsNonCollinear I
  hp : HullPoly I
  hclosed : ∀ u ∈ S, PolyInHull hp u → u ∈ I

private lemma hullLayer_of_strictConvex {S : Finset Pt} {C : List Pt}
    (hClen : 3 ≤ C.length) (hCS : ∀ p ∈ C, p ∈ S) (hC : IsStrictConvexList C) :
    ∃ L : HullLayer S, C.length ≤ L.hp.L.length := by
  classical
  let X0 : Finset Pt := C.toFinset
  have hX0sub : X0 ⊆ S := fun p hp => hCS p (𝒢.mp                 hp)
  have hX0nc : IsNonCollinear X0 :=
    ⟨C[0]'(by omega), 𝒢.mpr                 (𝒦                _),
     C[1]'(by omega), 𝒢.mpr                 (𝒦                _),
     C[2]'(by omega), 𝒢.mpr                 (𝒦                _),
     hC 0 1 2 (by omega) (by omega) (by omega)⟩
  obtain ⟨hp0⟩ := exists_hullPoly hX0nc
  let I := S.filter (PolyInHull hp0)
  have hIsub : I ⊆ S := 𝓒                    _ _
  have hX0I : X0 ⊆ I := fun p hp => 𝒜.mpr                 ⟨hX0sub hp, polyInHull_of_mem hp0 hp⟩
  have hInc : IsNonCollinear I := by
    rcases hX0nc with ⟨a, ha, b, hb, c, hc, h⟩
    exact ⟨a, hX0I ha, b, hX0I hb, c, hX0I hc, h⟩
  obtain ⟨hpI⟩ := exists_hullPoly hInc
  have hI_in_hp0 : ∀ u, PolyInHull hpI u → PolyInHull hp0 u := fun u hu i =>
    polyInHull_orient_nonneg_of_X hpI hInc hu (fun w hw => (𝒜.mp                 hw).2 i)
  -- Every vertex of C is in hpI.L (since C is strictly convex, each C[i] minimizes orient C[i] C[i+1] over X0, hence over I!)
  have hCnodup : C.Nodup := by
    rw [𝓃                               ]
    intro a b heq
    rcases a with ⟨i, hi⟩; rcases b with ⟨j, hj⟩
    ext; simp only at heq ⊢
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi heq.symm (Ne.symm hne) (by omega)
    by_cases h1 : j + 1 < C.length
    · have := hC i j (j + 1) hlt (𝓔                j) h1
      rw [heq, orient_self12] at this; linarith
    · by_cases hi0 : i = 0
      · subst hi0
        have := hC 0 1 j (by omega) (by omega) hj
        rw [heq, orient_self13] at this; linarith
      · have := hC 0 i j (by omega) hlt hj
        rw [heq, orient_self23] at this; linarith
  have hC_in_hpI : ∀ i (hi : i < C.length), C[i] ∈ hpI.L := by
    intro i hi
    have hiI : C[i] ∈ I := hX0I (𝒢.mpr                 (𝒦                hi))
    rw [mem_poly_iff_not_inInt hpI hiI]
    intro hint
    let nxt := C[(i + 1) % C.length]'(𝒱          _ (by omega))
    have hne : C[i] ≠ nxt := by
      intro heq
      have hinj := 𝓃.mp                                hCnodup
      have hidx := congrArg Fin.val (@hinj ⟨i, hi⟩ ⟨(i + 1) % C.length, 𝒱          _ (by omega)⟩ heq)
      simp only at hidx
      have hstep : (i + 1) % C.length = if i + 1 = C.length then 0 else i + 1 := by
        split_ifs with hlast
        · rw [hlast, 𝓬           ]
        · exact 𝓇                (by omega)
      rw [hstep] at hidx
      split_ifs at hidx <;> omega
    -- orient C[i] nxt u ≥ 0 for all u ∈ X0, hence for all u ∈ I, contradicting polyInInt_not_max_orient for nxt → C[i]!
    have hX0_nn : ∀ u ∈ X0, orient nxt C[i] u ≤ 0 := by
      intro u hu
      rw [𝒢                , 𝓉                   ] at hu
      rcases hu with ⟨j, hj, rfl⟩
      rw [orient_swap12]
      by_cases hje : j = i
      · subst hje; rw [orient_self13]; linarith
      by_cases hj1 : j = (i + 1) % C.length
      · subst hj1; simp only [nxt, orient_self23]; linarith
      have hpos : orient C[i] nxt C[j] > 0 := by
        by_cases hilast : i + 1 < C.length
        · have hmod : (i + 1) % C.length = i + 1 := 𝓇                hilast
          simp only [nxt, hmod]
          by_cases hlt : j < i
          · rw [orient_cyclic']; exact hC j i (i + 1) hlt (𝓔                i) hilast
          · exact hC i (i + 1) j (𝓔                i) (by omega) hj
        · have hieq : i = C.length - 1 := by omega
          have hmod : (i + 1) % C.length = 0 := by rw [show i + 1 = C.length by omega, 𝓬           ]
          simp only [nxt, hmod]
          rw [orient_cyclic]
          exact hC 0 j i (by omega) (by omega) hi
      linarith
    -- Every point of I satisfies PolyInHull hp0, hence orient nxt C[i] u ≤ 0!
    -- Apply polyInInt_not_max_orient to hpI at C[i] with (nxt, C[i]): gives p ∈ hpI.L with orient nxt C[i] p > 0!
    obtain ⟨p, hpL, hgt⟩ := polyInInt_not_max_orient hpI hint hne.symm
    rw [orient_self23] at hgt
    have hpI' : p ∈ I := hpI.hsub p hpL
    have hp0_hull : PolyInHull hp0 p := (𝒜.mp                 hpI').2
    have hpos_p : orient C[i] nxt p ≥ 0 :=
      polyInHull_orient_nonneg_of_X hp0 hX0nc hp0_hull (fun w hw => by
        have := hX0_nn w hw; rw [orient_swap12] at this; linarith)
    rw [orient_swap12] at hgt
    linarith
  have hcard_le : C.length ≤ hpI.L.length := by
    have hsub_fin : C.toFinset ⊆ hpI.L.toFinset := by
      intro x hx
      rw [𝒢                , 𝓉                   ] at hx
      rcases hx with ⟨i, hi, rfl⟩
      exact 𝒢.mpr                 (hC_in_hpI i hi)
    have h1 : C.toFinset.card = C.length := 𝓈                           hCnodup
    have h2 : hpI.L.toFinset.card = hpI.L.length := 𝓈                           hpI.hnodup
    have h3 := 𝓋                   hsub_fin
    omega
  exact ⟨⟨I, hIsub, hInc, hpI, fun u hu hpu => 𝒜.mpr                 ⟨hu, hI_in_hp0 u hpu⟩⟩, hcard_le⟩

/-! ## Section 5b: Layer Peeling, Tower, Empty Arcs, Followers, Claim 12, Claim 13, Final Pentagon -/

private lemma isNonCollinear_of_not_collinear {X : Finset Pt} (hcard : 3 ≤ X.card)
    (hnc : ¬ Collinear ℝ (X : Set Pt)) : IsNonCollinear X := by
  by_contra h
  unfold IsNonCollinear at h
  push Not at h
  have hall0 : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, orient a b c = 0 := by
    intro a ha b hb c hc
    have h1 := h a ha b hb c hc
    have h2 := h a ha c hc b hb
    rw [orient_swap23] at h2
    linarith
  obtain ⟨a, ha, b, hb, hab⟩ := 𝓪.mp                  (by omega : 1 < X.card)
  exact hnc (collinear_of_orient_zero hab (fun p hp => hall0 a ha b hb p hp))

private lemma layer_peel_nonempty {S : Finset Pt} {ℓ : ℕ} (hℓ : 4 ≤ ℓ)
    (hno_col : ∀ L ⊆ S, ℓ ≤ L.card → ¬ Collinear ℝ (L : Set Pt))
    (hno_5 : ¬ HasWeak5Hole S) (L : HullLayer S) (hlen : 6 * ℓ ≤ L.hp.L.length) :
    (L.I \ L.hp.L.toFinset).Nonempty := by
  classical
  have hnoI : ∀ M ⊆ L.I, ℓ ≤ M.card → ¬ Collinear ℝ (M : Set Pt) :=
    fun M hM => hno_col M (hM.trans L.hIsub)
  obtain ⟨c0, c1, c2, c3, c4, h0, h01, h12, h23, h34, hc4, hcvx⟩ :=
    block_five_corners L.hp hℓ hnoI (by omega : 0 + 6 * ℓ ≤ L.hp.L.length)
  have hex_q : ∃ q ∈ S, InInt5 (getC L.hp c0) (getC L.hp c1) (getC L.hp c2)
      (getC L.hp c3) (getC L.hp c4) q := by
    by_contra hnone; push Not at hnone
    exact hno_5 ⟨_, _, _, _, _,
      L.hIsub (getC_mem_X L.hp c0), L.hIsub (getC_mem_X L.hp c1),
      L.hIsub (getC_mem_X L.hp c2), L.hIsub (getC_mem_X L.hp c3),
      L.hIsub (getC_mem_X L.hp c4), hcvx, hnone⟩
  rcases hex_q with ⟨q, hqS, hqint5⟩
  have ⟨hqint, _⟩ := inInt5_mem_polyInInt_and_chord L.hp h0 h01 h12 h23 h34 hc4
    (by omega) hcvx hqint5
  have hqI : q ∈ L.I := L.hclosed q hqS (fun i => le_of_lt (hqint i))
  have hqnotL : q ∉ L.hp.L.toFinset := by
    rw [𝒢                , mem_poly_iff_not_inInt L.hp hqI]
    exact not_not.mpr hqint
  exact ⟨q, 𝒥.mpr                ⟨hqI, hqnotL⟩⟩

private lemma layer_peel_step {S : Finset Pt} {ℓ m : ℕ} (hℓ : 4 ≤ ℓ) (hm : ℓ ≤ m)
    (hno_col : ∀ L ⊆ S, ℓ ≤ L.card → ¬ Collinear ℝ (L : Set Pt))
    (hno_5 : ¬ HasWeak5Hole S) (L : HullLayer S) (hlen : m * (6 * ℓ) ≤ L.hp.L.length) :
    ∃ L' : HullLayer S, L'.I = L.I \ L.hp.L.toFinset ∧ m ≤ L'.hp.L.length := by
  classical
  let B := 6 * ℓ
  let I' := L.I \ L.hp.L.toFinset
  have hnoI : ∀ M ⊆ L.I, ℓ ≤ M.card → ¬ Collinear ℝ (M : Set Pt) :=
    fun M hM => hno_col M (hM.trans L.hIsub)
  have hI'sub : I' ⊆ S := 𝒸.trans                   L.hIsub
  have hI'int : ∀ u ∈ I', PolyInInt L.hp u := by
    intro u hu
    have ⟨huI, hunotL⟩ := 𝒥.mp                hu
    rw [𝒢                , mem_poly_iff_not_inInt L.hp huI] at hunotL
    exact not_not.mp hunotL
  have hblock_pt : ∀ r < m, ∃ q ∈ I',
      orient (getC L.hp (r * B + B - 1)) (getC L.hp (r * B)) q > 0 := by
    intro r hr
    have hsb : r * B + B ≤ L.hp.L.length := by
      have : (r + 1) * B ≤ m * B := 𝓆                    B (𝓅                 hr)
      rw [𝓙          , one_mul] at this; exact le_trans this hlen
    obtain ⟨c0, c1, c2, c3, c4, h0, h01, h12, h23, h34, hc4, hcvx⟩ :=
      block_five_corners L.hp hℓ hnoI hsb
    have hex_q : ∃ q ∈ S, InInt5 (getC L.hp c0) (getC L.hp c1) (getC L.hp c2)
        (getC L.hp c3) (getC L.hp c4) q := by
      by_contra hnone; push Not at hnone
      exact hno_5 ⟨_, _, _, _, _,
        L.hIsub (getC_mem_X L.hp c0), L.hIsub (getC_mem_X L.hp c1),
        L.hIsub (getC_mem_X L.hp c2), L.hIsub (getC_mem_X L.hp c3),
        L.hIsub (getC_mem_X L.hp c4), hcvx, hnone⟩
    rcases hex_q with ⟨q, hqS, hqint5⟩
    have ⟨hqint, hqch⟩ := inInt5_mem_polyInInt_and_chord L.hp h0 h01 h12 h23 h34 hc4
      hsb hcvx hqint5
    have hqI : q ∈ L.I := L.hclosed q hqS (fun i => le_of_lt (hqint i))
    have hqnotL : q ∉ L.hp.L.toFinset := by
      rw [𝒢                , mem_poly_iff_not_inInt L.hp hqI]; exact not_not.mpr hqint
    exact ⟨q, 𝒥.mpr                ⟨hqI, hqnotL⟩, hqch⟩
  -- Pick one point q_r per block to show I'.card ≥ m ≥ ℓ, hence I' is non-collinear!
  have hI'card : m ≤ I'.card := by
    let f : ℕ → Pt := fun r =>
      if h : r < m then Classical.choose (hblock_pt r h) else (0, 0)
    have hf_mem : ∀ r ∈ 𝒬            m, f r ∈ I' := by
      intro r hr
      have hrm : r < m := 𝒪.mp                hr
      simp only [f, dif_pos hrm]
      exact (Classical.choose_spec (hblock_pt r hrm)).1
    have hf_inj : 𝓭         f (𝒬            m : Set ℕ) := by
      intro r1 hr1 r2 hr2 heq
      have h1 : r1 < m := 𝒪.mp                hr1
      have h2 : r2 < m := 𝒪.mp                hr2
      by_contra hne
      wlog hlt : r1 < r2 generalizing r1 r2
      · exact this hr2 hr1 heq.symm h2 h1 (Ne.symm hne) (by omega)
      have hspec1 := Classical.choose_spec (hblock_pt r1 h1)
      have hspec2 := Classical.choose_spec (hblock_pt r2 h2)
      have hfr1 : f r1 = Classical.choose (hblock_pt r1 h1) := dif_pos h1
      have hfr2 : f r2 = Classical.choose (hblock_pt r2 h2) := dif_pos h2
      have hch1 : orient (getC L.hp (r1 * B + B - 1)) (getC L.hp (r1 * B)) (f r1) > 0 := by
        rw [hfr1]; exact hspec1.2
      have hch2 : orient (getC L.hp (r2 * B + B - 1)) (getC L.hp (r2 * B)) (f r1) > 0 := by
        rw [heq, hfr2]; exact hspec2.2
      have hstep12 : r1 * B + B ≤ r2 * B := by
        have : (r1 + 1) * B ≤ r2 * B := 𝓆                    B (𝓅                 hlt)
        rw [𝓙          , one_mul] at this; exact this
      have hstep2n : r2 * B + B ≤ L.hp.L.length := by
        have : (r2 + 1) * B ≤ m * B := 𝓆                    B (𝓅                 h2)
        rw [𝓙          , one_mul] at this; exact le_trans this hlen
      exact disjoint_block_orient_excl L.hp (by omega : 2 ≤ B) hstep12 hstep2n
        (hI'int (f r1) (hf_mem r1 hr1)) hch1 hch2
    calc m = (𝒬            m).card := (𝓏                 m).symm
      _ = ((𝒬            m).image f).card := (𝒽                          hf_inj).symm
      _ ≤ I'.card := 𝓋                   (𝓚.mpr                       hf_mem)
  have hI'nc : IsNonCollinear I' :=
    isNonCollinear_of_not_collinear (by omega) (hno_col I' hI'sub (by omega))
  obtain ⟨hp'⟩ := exists_hullPoly hI'nc
  have hI'closed : ∀ u ∈ S, PolyInHull hp' u → u ∈ I' := by
    intro u huS huhull
    have huint : PolyInInt L.hp u := fun i =>
      polyInHull_orient_pos_of_X hp' hI'nc huhull (fun w hw => hI'int w hw i)
    have huL : u ∈ L.I := L.hclosed u huS (fun i => le_of_lt (huint i))
    have hunotL : u ∉ L.hp.L.toFinset := by
      rw [𝒢                , mem_poly_iff_not_inInt L.hp huL]; exact not_not.mpr huint
    exact 𝒥.mpr                ⟨huL, hunotL⟩
  -- For each block r < m, maximize orient along chord over I' to get a point on hp'.L!
  have hI'ne : I'.Nonempty := 𝔛.mp               (by omega)
  have hblock_bdy : ∀ r < m, ∃ a ∈ hp'.L,
      orient (getC L.hp (r * B + B - 1)) (getC L.hp (r * B)) a > 0 := by
    intro r hr
    obtain ⟨q, hqI', hqch⟩ := hblock_pt r hr
    let a0 := getC L.hp (r * B + B - 1)
    let b0 := getC L.hp (r * B)
    have hsb : r * B + B ≤ L.hp.L.length := by
      have : (r + 1) * B ≤ m * B := 𝓆                    B (𝓅                 hr)
      rw [𝓙          , one_mul] at this; exact le_trans this hlen
    have hab0 : a0 ≠ b0 := fun h => by
      have := getC_inj L.hp (by omega) (by omega) h; omega
    obtain ⟨a, haI', hamax⟩ := 𝓌                       I' (fun u => orient a0 b0 u) hI'ne
    have hach : orient a0 b0 a > 0 := lt_of_lt_of_le hqch (hamax q hqI')
    have haL' : a ∈ hp'.L := by
      rw [mem_poly_iff_not_inInt hp' haI']
      intro hint
      obtain ⟨p, hpL', hpgt⟩ := polyInInt_not_max_orient hp' hint hab0
      have hple := hamax p (hp'.hsub p hpL')
      linarith
    exact ⟨a, haL', hach⟩
  have hlen' : m ≤ hp'.L.length := by
    let g : ℕ → Pt := fun r =>
      if h : r < m then Classical.choose (hblock_bdy r h) else (0, 0)
    have hg_mem : ∀ r ∈ 𝒬            m, g r ∈ hp'.L.toFinset := by
      intro r hr
      have hrm : r < m := 𝒪.mp                hr
      simp only [g, dif_pos hrm, 𝒢                ]
      exact (Classical.choose_spec (hblock_bdy r hrm)).1
    have hg_inj : 𝓭         g (𝒬            m : Set ℕ) := by
      intro r1 hr1 r2 hr2 heq
      have h1 : r1 < m := 𝒪.mp                hr1
      have h2 : r2 < m := 𝒪.mp                hr2
      by_contra hne
      wlog hlt : r1 < r2 generalizing r1 r2
      · exact this hr2 hr1 heq.symm h2 h1 (Ne.symm hne) (by omega)
      have hspec1 := Classical.choose_spec (hblock_bdy r1 h1)
      have hspec2 := Classical.choose_spec (hblock_bdy r2 h2)
      have hgr1 : g r1 = Classical.choose (hblock_bdy r1 h1) := dif_pos h1
      have hgr2 : g r2 = Classical.choose (hblock_bdy r2 h2) := dif_pos h2
      have hch1 : orient (getC L.hp (r1 * B + B - 1)) (getC L.hp (r1 * B)) (g r1) > 0 := by
        rw [hgr1]; exact hspec1.2
      have hch2 : orient (getC L.hp (r2 * B + B - 1)) (getC L.hp (r2 * B)) (g r1) > 0 := by
        rw [heq, hgr2]; exact hspec2.2
      have hstep12 : r1 * B + B ≤ r2 * B := by
        have : (r1 + 1) * B ≤ r2 * B := 𝓆                    B (𝓅                 hlt)
        rw [𝓙          , one_mul] at this; exact this
      have hstep2n : r2 * B + B ≤ L.hp.L.length := by
        have : (r2 + 1) * B ≤ m * B := 𝓆                    B (𝓅                 h2)
        rw [𝓙          , one_mul] at this; exact le_trans this hlen
      have hgr1_I' : g r1 ∈ I' := hp'.hsub _ (𝒢.mp                 (hg_mem r1 hr1))
      exact disjoint_block_orient_excl L.hp (by omega : 2 ≤ B) hstep12 hstep2n
        (hI'int (g r1) hgr1_I') hch1 hch2
    calc m = (𝒬            m).card := (𝓏                 m).symm
      _ = ((𝒬            m).image g).card := (𝒽                          hg_inj).symm
      _ ≤ hp'.L.toFinset.card := 𝓋                   (𝓚.mpr                       hg_mem)
      _ = hp'.L.length := 𝓈                           hp'.hnodup
  exact ⟨⟨I', hI'sub, hI'nc, hp', hI'closed⟩, rfl, hlen'⟩

/-- An arc `i` of `L1` is empty with respect to `L2` and `z` if no vertex of `L2` lies in its open sector. -/
private def IsEmptyArc {S : Finset Pt} (L1 L2 : HullLayer S) (z : Pt) (i : ℕ) : Prop :=
  ∀ w ∈ L2.hp.L, ¬ (orient z (getC L1.hp i) w > 0 ∧ orient z w (getC L1.hp (i + 1)) > 0)

/-- If `L2.hp.L.length < L1.hp.L.length`, some arc of `L1` is empty. -/
private lemma exists_empty_arc {S : Finset Pt} (L1 L2 : HullLayer S) {z : Pt}
    (hz1 : PolyInInt L1.hp z) (hlt : L2.hp.L.length < L1.hp.L.length) :
    ∃ i < L1.hp.L.length, IsEmptyArc L1 L2 z i := by
  classical
  by_contra hno; push Not at hno
  have hex : ∀ i < L1.hp.L.length, ∃ w ∈ L2.hp.L,
      orient z (getC L1.hp i) w > 0 ∧ orient z w (getC L1.hp (i + 1)) > 0 := by
    intro i hi
    have h1 := hno i hi
    unfold IsEmptyArc at h1; push Not at h1; exact h1
  let f : ℕ → Pt := fun i => if h : i < L1.hp.L.length then Classical.choose (hex i h) else (0, 0)
  have hf_mem : ∀ i ∈ 𝒬            L1.hp.L.length, f i ∈ L2.hp.L.toFinset := by
    intro i hi
    have hlt' : i < L1.hp.L.length := 𝒪.mp                hi
    simp only [f, dif_pos hlt', 𝒢                ]
    exact (Classical.choose_spec (hex i hlt')).1
  have hf_inj : 𝓭         f (𝒬            L1.hp.L.length : Set ℕ) := by
    intro i hi j hj heq
    have hi' : i < L1.hp.L.length := 𝒪.mp                hi
    have hj' : j < L1.hp.L.length := 𝒪.mp                hj
    by_contra hij
    have hs1 := Classical.choose_spec (hex i hi')
    have hs2 := Classical.choose_spec (hex j hj')
    have hf1 : f i = Classical.choose (hex i hi') := dif_pos hi'
    have hf2 : f j = Classical.choose (hex j hj') := dif_pos hj'
    rw [hf1, hf2] at heq
    exact hullPoly_openSector_disjoint L1.hp hz1 hi' hj' hij
      hs1.2.1 hs1.2.2 (heq ▸ hs2.2.1) (heq ▸ hs2.2.2)
  have hle : L1.hp.L.length ≤ L2.hp.L.length := by
    calc L1.hp.L.length = (𝒬            L1.hp.L.length).card := (𝓏                 _).symm
      _ = ((𝒬            L1.hp.L.length).image f).card := (𝒽                          hf_inj).symm
      _ ≤ L2.hp.L.toFinset.card := 𝓋                   (𝓚.mpr                       hf_mem)
      _ = L2.hp.L.length := 𝓈                           L2.hp.hnodup
  omega

/-- Packaged properties of a follower arc `j` of `L2` for an empty arc `i` of `L1`. -/
private structure IsFollower {S : Finset Pt} (L1 L2 : HullLayer S) (z : Pt) (i j : ℕ) : Prop where
  hj : j < L2.hp.L.length
  h_zpq : orient z (getC L2.hp j) (getC L2.hp (j + 1)) > 0
  h_zpx : orient z (getC L2.hp j) (getC L1.hp i) ≥ 0
  h_zyq : orient z (getC L1.hp (i + 1)) (getC L2.hp (j + 1)) ≥ 0
  h_zpy : orient z (getC L2.hp j) (getC L1.hp (i + 1)) > 0
  h_zxq : orient z (getC L1.hp i) (getC L2.hp (j + 1)) > 0
  h_xyp : orient (getC L1.hp i) (getC L1.hp (i + 1)) (getC L2.hp j) > 0
  h_xyq : orient (getC L1.hp i) (getC L1.hp (i + 1)) (getC L2.hp (j + 1)) > 0
  h_xyz : orient (getC L1.hp i) (getC L1.hp (i + 1)) z > 0
  h_pqx : orient (getC L2.hp j) (getC L2.hp (j + 1)) (getC L1.hp i) < 0
  h_pqy : orient (getC L2.hp j) (getC L2.hp (j + 1)) (getC L1.hp (i + 1)) < 0
  h_pqz : orient (getC L2.hp j) (getC L2.hp (j + 1)) z > 0
  h_4hole : ∀ u ∈ S, ¬ (orient (getC L1.hp i) (getC L1.hp (i + 1)) u > 0 ∧
      orient (getC L1.hp (i + 1)) (getC L2.hp (j + 1)) u > 0 ∧
      orient (getC L2.hp (j + 1)) (getC L2.hp j) u > 0 ∧
      orient (getC L2.hp j) (getC L1.hp i) u > 0)
  h_noseg : ∀ u ∈ S, u ∉ openSegment ℝ (getC L2.hp j) (getC L2.hp (j + 1))

private lemma exists_follower {S : Finset Pt} (L1 L2 : HullLayer S) {z : Pt} {i : ℕ}
    (hstep : L2.I = L1.I \ L1.hp.L.toFinset)
    (hz1 : PolyInInt L1.hp z) (hz2 : PolyInInt L2.hp z)
    (hemp : IsEmptyArc L1 L2 z i) :
    ∃ j, IsFollower L1 L2 z i j := by
  let x := getC L1.hp i
  let y := getC L1.hp (i + 1)
  have hzxy : orient z x y > 0 := by rw [orient_cyclic]; exact hz1 i
  let mid : Pt := ((x.1 + y.1) / 2, (x.2 + y.2) / 2)
  have hmid_ne : mid ≠ z := by
    intro h
    have hy1 : y.1 = 2 * z.1 - x.1 := by have := congrArg Prod.fst h; simp only [mid] at this; linarith
    have hy2 : y.2 = 2 * z.2 - x.2 := by have := congrArg Prod.snd h; simp only [mid] at this; linarith
    have : orient z x y = 0 := by unfold orient; rw [hy1, hy2]; ring
    linarith
  obtain ⟨j, hj, hpm, hmq⟩ := hullPoly_sector_cover L2.hp hz2 hmid_ne
  let p := getC L2.hp j
  let q := getC L2.hp (j + 1)
  have hzpq : orient z p q > 0 := by rw [orient_cyclic]; exact hz2 j
  have hpm2 : orient z p x + orient z p y ≥ 0 := by
    have : orient z p mid = (orient z p x + orient z p y) / 2 := by simp only [mid, orient]; ring
    linarith
  have hmq2 : orient z x q + orient z y q ≥ 0 := by
    have : orient z mid q = (orient z x q + orient z y q) / 2 := by simp only [mid, orient]; ring
    linarith
  have hzpx : orient z p x ≥ 0 := by
    by_contra hlt; push Not at hlt
    have hxp : orient z x p > 0 := by rw [orient_swap23]; linarith
    have hpy : orient z p y > 0 := by linarith
    exact hemp p (getC_mem L2.hp j) ⟨hxp, hpy⟩
  have hzyq : orient z y q ≥ 0 := by
    by_contra hlt; push Not at hlt
    have hqy : orient z q y > 0 := by rw [orient_swap23]; linarith
    have hxq : orient z x q > 0 := by linarith
    exact hemp q (getC_mem L2.hp (j + 1)) ⟨hxq, hqy⟩
  have hprod : orient z p y * orient z x q > 0 := by
    have hpl := orient_plucker z p x y q
    nlinarith
  have hboth_pos : orient z p y > 0 ∧ orient z x q > 0 := by
    by_contra hnot
    have hneg : orient z p y < 0 ∧ orient z x q < 0 := by
      rcases lt_trichotomy (orient z p y) 0 with h1 | h1 | h1
      · refine ⟨h1, ?_⟩
        rcases lt_trichotomy (orient z x q) 0 with h2 | h2 | h2
        · exact h2
        · rw [h2] at hprod; linarith
        · nlinarith
      · rw [h1] at hprod; linarith
      · exfalso; apply hnot; refine ⟨h1, ?_⟩
        rcases lt_trichotomy (orient z x q) 0 with h2 | h2 | h2
        · nlinarith
        · rw [h2] at hprod; linarith
        · exact h2
    -- If both < 0, then p and q are negative combinations of (x-z) and (y-z), contradicting mid in cone(p, q)!
    have hpx_pos : orient z p x > 0 := by linarith
    have hyq_pos : orient z y q > 0 := by linarith
    -- Evaluate orient z mid _? Better: use linear_comb on (z, p, q) applied to orient z x and orient z y!
    -- Actually direct: orient z x mid = orient z x y / 2 > 0, and
    -- orient z p q * orient z x mid = orient z mid q * orient z x p + orient z p mid * orient z x q ≤ 0!
    have hmid_x : orient z x mid = orient z x y / 2 := by simp only [mid, orient]; ring
    have hid_x : orient z p q * orient z x mid =
        orient z mid q * orient z x p + orient z p mid * orient z x q := by
      unfold orient; ring
    have hxp_neg : orient z x p < 0 := by rw [orient_swap23]; linarith
    nlinarith
  have hI2_int : ∀ u ∈ L2.I, PolyInInt L1.hp u := by
    intro u hu
    rw [hstep, 𝒥               ] at hu
    have hnot := hu.2
    rw [𝒢                , mem_poly_iff_not_inInt L1.hp hu.1] at hnot
    exact not_not.mp hnot
  have hxyp : orient x y p > 0 := hI2_int p (getC_mem_X L2.hp j) i
  have hxyq : orient x y q > 0 := hI2_int q (getC_mem_X L2.hp (j + 1)) i
  have hxyz : orient x y z > 0 := hz1 i
  have hpqz : orient p q z > 0 := hz2 j
  have hpqx : orient p q x < 0 := by
    have hid := orient_linear_comb z p q x y x
    rw [orient_self13 x y] at hid
    have hqzx : orient q z x = orient z x q := by unfold orient; ring
    nlinarith [hboth_pos.2]
  have hpqy : orient p q y < 0 := by
    have hid := orient_linear_comb z p q x y y
    rw [orient_self23 x y] at hid
    have hqzy : orient q z y = orient z y q := by unfold orient; ring
    nlinarith [hboth_pos.1]
  have h4hole : ∀ u ∈ S, ¬ (orient x y u > 0 ∧ orient y q u > 0 ∧
      orient q p u > 0 ∧ orient p x u > 0) := by
    intro u huS ⟨h1, h2, h3, h4⟩
    -- Show u ∈ PolyInInt L1.hp, hence u ∈ L2.I, hence orient p q u ≥ 0, contradicting h3!
    have huint1 : PolyInInt L1.hp u := by
      intro k
      have hx_nn := getC_edge_nonneg L1.hp k (getC_mem_X L1.hp i)
      have hy_nn := getC_edge_nonneg L1.hp k (getC_mem_X L1.hp (i + 1))
      have hp_pos := hI2_int p (getC_mem_X L2.hp j) k
      have hq_pos := hI2_int q (getC_mem_X L2.hp (j + 1)) k
      by_cases hxq_u : orient x q u ≤ 0
      · have hid := orient_linear_comb x y q (getC L1.hp k) (getC L1.hp (k + 1)) u
        have hqxu : orient q x u ≥ 0 := by rw [orient_swap12]; linarith
        nlinarith
      · push Not at hxq_u
        have hid := orient_linear_comb x q p (getC L1.hp k) (getC L1.hp (k + 1)) u
        have hxqp : orient x q p > 0 := by
          have : orient x q p = -orient p q x := by unfold orient; ring
          linarith
        nlinarith
    have hu1 : u ∈ L1.I := L1.hclosed u huS (fun k => le_of_lt (huint1 k))
    have hunot1 : u ∉ L1.hp.L.toFinset := by
      rw [𝒢                , mem_poly_iff_not_inInt L1.hp hu1]; exact not_not.mpr huint1
    have hu2 : u ∈ L2.I := by rw [hstep]; exact 𝒥.mpr                ⟨hu1, hunot1⟩
    have hpqu : orient p q u ≥ 0 := getC_edge_nonneg L2.hp j hu2
    rw [orient_swap12] at h3; linarith
  have hnoseg : ∀ u ∈ S, u ∉ openSegment ℝ p q := by
    intro u huS hseg
    rw [mem_openSegment_iff_param] at hseg
    rcases hseg with ⟨t, ht0, ht1, rfl⟩
    have huint1 : PolyInInt L1.hp ((1 - t) • p + t • q) := fun k => by
      rw [orient_affine3]
      have hp_pos := hI2_int p (getC_mem_X L2.hp j) k
      have hq_pos := hI2_int q (getC_mem_X L2.hp (j + 1)) k
      nlinarith
    have hu1 : (1 - t) • p + t • q ∈ L1.I := L1.hclosed _ huS (fun k => le_of_lt (huint1 k))
    have hunot1 : (1 - t) • p + t • q ∉ L1.hp.L.toFinset := by
      rw [𝒢                , mem_poly_iff_not_inInt L1.hp hu1]; exact not_not.mpr huint1
    have hu2 : (1 - t) • p + t • q ∈ L2.I := by rw [hstep]; exact 𝒥.mpr                ⟨hu1, hunot1⟩
    exact getC_no_seg L2.hp j hu2 (mem_openSegment_iff_param p q _ |>.mpr ⟨t, ht0, ht1, rfl⟩)
  exact ⟨j, ⟨hj, hzpq, hzpx, hzyq, hboth_pos.1, hboth_pos.2, hxyp, hxyq, hxyz,
    hpqx, hpqy, hpqz, h4hole, hnoseg⟩⟩

/-- Shared 5-hole builder for Claims 12 & 13: given a minimal-height `r ∈ S ∩ Δ[z, p, q]`
    making `(x, y, q, r, p)` strictly convex, produces a weak 5-hole. -/
private lemma follower_min_r_gives_5hole {S : Finset Pt} {L1 L2 : HullLayer S} {z : Pt} {i j : ℕ}
    (hf : IsFollower L1 L2 z i j) {D : Finset Pt} (hDsub : D ⊆ S) (hDne : D.Nonempty)
    (hD_in : ∀ r ∈ D, orient z (getC L2.hp j) r ≥ 0 ∧
      orient z r (getC L2.hp (j + 1)) ≥ 0 ∧
      orient (getC L2.hp j) (getC L2.hp (j + 1)) r > 0)
    (hD_sub_tri : ∀ r ∈ D, ∀ u ∈ S,
      orient (getC L2.hp j) (getC L2.hp (j + 1)) u > 0 →
      orient (getC L2.hp (j + 1)) r u > 0 →
      orient r (getC L2.hp j) u > 0 → u ∈ D)
    (hD_strict : ∀ r ∈ D,
      orient (getC L1.hp (i + 1)) (getC L2.hp (j + 1)) r > 0 ∧
      orient (getC L2.hp j) (getC L1.hp i) r > 0) :
    HasWeak5Hole S := by
  classical
  let x := getC L1.hp i; let y := getC L1.hp (i + 1)
  let p := getC L2.hp j; let q := getC L2.hp (j + 1)
  obtain ⟨r, hrD, hrmin⟩ := 𝓛                       D (fun u => orient p q u) hDne
  have hrS : r ∈ S := hDsub hrD
  have ⟨hr1, hr2, hr3⟩ := hD_in r hrD
  have ⟨hryq, hrpx⟩ := hD_strict r hrD
  have hxyr : orient x y r > 0 := by
    have hid := orient_linear_comb z p q x y r
    have hqzr : orient q z r = orient z r q := by unfold orient; ring
    have hsum := orient_sum z p q r
    nlinarith [hf.h_zpq, hf.h_xyp, hf.h_xyq, hf.h_xyz]
  have hxqr : orient x q r > 0 := by
    have hid := orient_linear_comb z p q x q r
    rw [orient_self23 x q] at hid
    have hxqz : orient x q z = orient z x q := by unfold orient; ring
    have hxqp : orient x q p = -orient p q x := by unfold orient; ring
    have hqzr : orient q z r = orient z r q := by unfold orient; ring
    nlinarith [hf.h_zpq, hf.h_zxq, hf.h_pqx]
  have hyrp : orient y r p > 0 := by
    rw [orient_cyclic']
    have hid := orient_linear_comb z p q p y r
    rw [orient_self13 p y] at hid
    have hpyz : orient p y z = orient z p y := by unfold orient; ring
    have hpyq : orient p y q = -orient p q y := by unfold orient; ring
    nlinarith [hf.h_zpq, hf.h_zpy, hf.h_pqy]
  have hcvx5 : IsConvex5 x y q r p := by
    refine ⟨hf.h_xyq, hxyr, hf.h_xyp, hxqr, ?_, ?_, hryq, ?_, ?_, ?_⟩
    · have : orient x q p = -orient p q x := by unfold orient; ring
      linarith [hf.h_pqx]
    · have : orient x r p = orient p x r := by unfold orient; ring
      linarith
    · have : orient y q p = -orient p q y := by unfold orient; ring
      linarith [hf.h_pqy]
    · exact hyrp
    · have : orient q r p = orient p q r := by unfold orient; ring
      linarith
  refine ⟨x, y, q, r, p, L1.hIsub (getC_mem_X L1.hp i), L1.hIsub (getC_mem_X L1.hp (i + 1)),
    L2.hIsub (getC_mem_X L2.hp (j + 1)), hrS, L2.hIsub (getC_mem_X L2.hp j), hcvx5, ?_⟩
  intro u huS ⟨hu1, hu2, hu3, hu4, hu5⟩
  rcases lt_trichotomy (orient p q u) 0 with hpqu | hpqu | hpqu
  · exact hf.h_4hole u huS ⟨hu1, hu2, by rw [orient_swap12]; linarith, hu5⟩
  · -- u on openSegment p q
    apply hf.h_noseg u huS
    have hpq_ne : p ≠ q := getC_ne_succ L2.hp j
    obtain ⟨t, ht⟩ := eq_affine_of_orient_zero hpq_ne hpqu
    rw [mem_openSegment_iff_param]
    have hqr_u : orient q r u = (1 - t) * orient p q r := by
      rw [ht, orient_affine3, orient_self13, orient_cyclic']; ring
    have hrp_u : orient r p u = t * orient p q r := by
      rw [ht, orient_affine3, orient_self23, orient_cyclic]; ring
    exact ⟨t, by nlinarith, by nlinarith, ht⟩
  · -- u ∈ open triangle (p, q, r), so u ∈ D and orient p q u < orient p q r!
    have huD : u ∈ D := hD_sub_tri r hrD u huS hpqu hu3 hu4
    have hmin_le := hrmin u huD
    have hsum := orient_sum p q r u
    have hlt : orient p q u < orient p q r := by linarith
    linarith

/-- Claim 12: If `¬ HasWeak5Hole S`, then the follower `j` of an empty arc `i` is itself empty. -/
private lemma claim12_follower_empty {S : Finset Pt} {L1 L2 L3 : HullLayer S} {z : Pt} {i j : ℕ}
    (hstep23 : L3.I = L2.I \ L2.hp.L.toFinset)
    (hno_5 : ¬ HasWeak5Hole S) (hf : IsFollower L1 L2 z i j) :
    IsEmptyArc L2 L3 z j := by
  classical
  let p := getC L2.hp j; let q := getC L2.hp (j + 1)
  let x := getC L1.hp i; let y := getC L1.hp (i + 1)
  intro w hw ⟨hw1, hw2⟩
  have hw_int2 : PolyInInt L2.hp w := by
    have hwI3 : w ∈ L3.I := L3.hp.hsub w hw
    rw [hstep23, 𝒥               ] at hwI3
    have hnot := hwI3.2
    rw [𝒢                , mem_poly_iff_not_inInt L2.hp hwI3.1] at hnot
    exact not_not.mp hnot
  let D := S.filter (fun r => orient z p r > 0 ∧ orient z r q > 0 ∧ orient p q r > 0)
  have hDne : D.Nonempty := ⟨w, 𝒜.mpr                
    ⟨L3.hIsub (L3.hp.hsub w hw), hw1, hw2, hw_int2 j⟩⟩
  apply hno_5
  refine follower_min_r_gives_5hole hf (𝓒                    _ _) hDne ?_ ?_ ?_
  · intro r hr; have h := (𝒜.mp                 hr).2
    exact ⟨le_of_lt h.1, le_of_lt h.2.1, h.2.2⟩
  · intro r hr u huS hu1 hu2 hu3
    have hr' := (𝒜.mp                 hr).2
    refine 𝒜.mpr                 ⟨huS, ?_, ?_, hu1⟩
    · have hid := orient_linear_comb p q r z p u
      rw [orient_self23 z p] at hid
      have hzp_q : orient z p q > 0 := hf.h_zpq
      nlinarith
    · have hid2 := orient_linear_comb p q r q z u
      rw [orient_self13 q z] at hid2
      have hqz_p : orient q z p = orient z p q := by unfold orient; ring
      have hqz_r : orient q z r = orient z r q := by unfold orient; ring
      have hqz_u : orient q z u = orient z u q := by unfold orient; ring
      nlinarith [hf.h_zpq]
  · intro r hr
    have hr' := (𝒜.mp                 hr).2
    constructor
    · have hid := orient_linear_comb z p q y q r
      rw [orient_self23 y q] at hid
      have hyqz : orient y q z = orient z y q := by unfold orient; ring
      have hyqp : orient y q p = -orient p q y := by unfold orient; ring
      have hqzr : orient q z r = orient z r q := by unfold orient; ring
      nlinarith [hf.h_zpq, hf.h_zyq, hf.h_pqy]
    · have hid := orient_linear_comb z p q p x r
      rw [orient_self13 p x] at hid
      have hpxz : orient p x z = orient z p x := by unfold orient; ring
      have hpxq : orient p x q = -orient p q x := by unfold orient; ring
      nlinarith [hf.h_zpq, hf.h_zpx, hf.h_pqx]

/-- Claim 13: If `¬ HasWeak5Hole S` and `z ∈ S`, then every follower is left- or right-aligned. -/
private lemma claim13_aligned {S : Finset Pt} {L1 L2 : HullLayer S} {z : Pt} {i j : ℕ}
    (hzS : z ∈ S) (hno_5 : ¬ HasWeak5Hole S) (hf : IsFollower L1 L2 z i j) :
    orient z (getC L2.hp j) (getC L1.hp i) = 0 ∨
    orient z (getC L1.hp (i + 1)) (getC L2.hp (j + 1)) = 0 := by
  classical
  by_contra hnot; push Not at hnot
  have hpx_pos : orient z (getC L2.hp j) (getC L1.hp i) > 0 :=
    lt_of_le_of_ne hf.h_zpx (Ne.symm hnot.1)
  have hyq_pos : orient z (getC L1.hp (i + 1)) (getC L2.hp (j + 1)) > 0 :=
    lt_of_le_of_ne hf.h_zyq (Ne.symm hnot.2)
  let p := getC L2.hp j; let q := getC L2.hp (j + 1)
  let x := getC L1.hp i; let y := getC L1.hp (i + 1)
  let D := S.filter (fun r => orient z p r ≥ 0 ∧ orient z r q ≥ 0 ∧ orient p q r > 0)
  have hDne : D.Nonempty := ⟨z, 𝒜.mpr                
    ⟨hzS, by rw [orient_self13], by rw [orient_self12], hf.h_pqz⟩⟩
  apply hno_5
  refine follower_min_r_gives_5hole hf (𝓒                    _ _) hDne ?_ ?_ ?_
  · intro r hr; exact (𝒜.mp                 hr).2
  · intro r hr u huS hu1 hu2 hu3
    have hr' := (𝒜.mp                 hr).2
    refine 𝒜.mpr                 ⟨huS, ?_, ?_, hu1⟩
    · have hid := orient_linear_comb p q r z p u
      rw [orient_self23 z p] at hid
      nlinarith [hf.h_zpq]
    · have hid := orient_linear_comb p q r q z u
      rw [orient_self13 q z] at hid
      have hqz_p : orient q z p = orient z p q := by unfold orient; ring
      have hqz_r : orient q z r = orient z r q := by unfold orient; ring
      have hqz_u : orient q z u = orient z u q := by unfold orient; ring
      nlinarith [hf.h_zpq]
  · intro r hr
    have hr' := (𝒜.mp                 hr).2
    constructor
    · have hid := orient_linear_comb z p q y q r
      rw [orient_self23 y q] at hid
      have hyqz : orient y q z = orient z y q := by unfold orient; ring
      have hyqp : orient y q p = -orient p q y := by unfold orient; ring
      have hqzr : orient q z r = orient z r q := by unfold orient; ring
      nlinarith [hf.h_zpq, hf.h_pqy]
    · have hid := orient_linear_comb z p q p x r
      rw [orient_self13 p x] at hid
      have hpxz : orient p x z = orient z p x := by unfold orient; ring
      have hpxq : orient p x q = -orient p q x := by unfold orient; ring
      nlinarith [hf.h_zpq, hf.h_pqx]

/-- Helper: collinearity along a ray from `z` gives parameter `t ∈ (0, 1)`. -/
private lemma param_on_ray {z a c d : Pt}
    (h0 : orient z c a = 0) (hcdz : orient c d z > 0) (hcda : orient c d a < 0) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ c = (1 - s) • z + s • a := by
  have hza : z ≠ a := by intro h; subst h; linarith
  have h0' : orient z a c = 0 := by rw [orient_swap23]; linarith
  obtain ⟨s, hs⟩ := eq_affine_of_orient_zero hza h0'
  have heq : 0 = (1 - s) * orient c d z + s * orient c d a := by
    have := congrArg (orient c d) hs
    rw [orient_self13, orient_affine3] at this
    exact this
  exact ⟨s, by nlinarith, by nlinarith, hs⟩

private lemma param_on_ray' {z b c d : Pt}
    (h0 : orient z b d = 0) (hcdz : orient c d z > 0) (hcdb : orient c d b < 0) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ d = (1 - s) • z + s • b := by
  have hzb : z ≠ b := by intro h; subst h; linarith
  obtain ⟨s, hs⟩ := eq_affine_of_orient_zero hzb h0
  have heq : 0 = (1 - s) * orient c d z + s * orient c d b := by
    have := congrArg (orient c d) hs
    rw [orient_self23, orient_affine3] at this
    exact this
  exact ⟨s, by nlinarith, by nlinarith, hs⟩

/-- Final 5-hole (Case 1: `L(j-1) ∧ ¬R(j-1) ∧ R(j)`): `(a, b, d, f, c)` is a weak 5-hole. -/
private lemma final_pentagon_L {S : Finset Pt} {L1 L2 L3 : HullLayer S} {z : Pt} {i1 i2 i3 : ℕ}
    (hstep23 : L3.I = L2.I \ L2.hp.L.toFinset)
    (hf1 : IsFollower L1 L2 z i1 i2) (hf2 : IsFollower L2 L3 z i2 i3)
    (hL1 : orient z (getC L2.hp i2) (getC L1.hp i1) = 0)
    (hR1 : orient z (getC L1.hp (i1 + 1)) (getC L2.hp (i2 + 1)) > 0)
    (hR2 : orient z (getC L2.hp (i2 + 1)) (getC L3.hp (i3 + 1)) = 0) :
    HasWeak5Hole S := by
  let a := getC L1.hp i1; let b := getC L1.hp (i1 + 1)
  let c := getC L2.hp i2; let d := getC L2.hp (i2 + 1)
  let e := getC L3.hp i3; let f := getC L3.hp (i3 + 1)
  obtain ⟨s, hs0, hs1, hcs⟩ := param_on_ray hL1 hf1.h_pqz hf1.h_pqx
  obtain ⟨t, ht0, ht1, hft⟩ := param_on_ray' hR2 hf2.h_pqz hf2.h_pqy
  change c = (1 - s) • z + s • a at hcs
  change f = (1 - t) • z + t • d at hft
  have h_abf : orient a b f > 0 := by rw [hft, orient_affine3]; nlinarith [hf1.h_xyz, hf1.h_xyq]
  have h_adf : orient a d f > 0 := by
    rw [hft, orient_affine3, orient_self23]
    have : orient a d z = orient z a d := by unfold orient; ring
    nlinarith [hf1.h_zxq]
  have h_adc : orient a d c > 0 := by
    have : orient a d c = -orient c d a := by unfold orient; ring
    linarith [hf1.h_pqx]
  have h_afc : orient a f c > 0 := by
    rw [hcs, orient_affine3, orient_self13]
    have : orient a f z = orient z a f := by unfold orient; ring
    rw [this, hft, orient_affine3, orient_self13]
    nlinarith [mul_pos (by linarith : 0 < 1 - s) ht0, hf1.h_zxq]
  have h_bdf : orient b d f > 0 := by
    rw [hft, orient_affine3, orient_self23]
    have : orient b d z = orient z b d := by unfold orient; ring
    nlinarith [hR1]
  have h_bdc : orient b d c > 0 := by
    have : orient b d c = -orient c d b := by unfold orient; ring
    linarith [hf1.h_pqy]
  have h_bfc : orient b f c > 0 := by
    rw [hft, orient_affine2]
    have hbzc : orient b z c = orient z c b := by unfold orient; ring
    nlinarith [hf1.h_zpy, h_bdc]
  have h_dfc : orient d f c > 0 := by
    rw [hft, orient_affine2, orient_self12]
    have : orient d z c = orient z c d := by unfold orient; ring
    nlinarith [hf1.h_zpq]
  have hcvx5 : IsConvex5 a b d f c :=
    ⟨hf1.h_xyq, h_abf, hf1.h_xyp, h_adf, h_adc, h_afc, h_bdf, h_bdc, h_bfc, h_dfc⟩
  refine ⟨a, b, d, f, c, L1.hIsub (getC_mem_X L1.hp i1), L1.hIsub (getC_mem_X L1.hp (i1 + 1)),
    L2.hIsub (getC_mem_X L2.hp (i2 + 1)), L3.hIsub (getC_mem_X L3.hp (i3 + 1)),
    L2.hIsub (getC_mem_X L2.hp i2), hcvx5, ?_⟩
  intro u huS ⟨hu1, hu2, hu3, hu4, hu5⟩
  rcases lt_trichotomy (orient c d u) 0 with hcdu | hcdu | hcdu
  · exact hf1.h_4hole u huS ⟨hu1, hu2, by rw [orient_swap12]; linarith, hu5⟩
  · apply hf1.h_noseg u huS
    have hcd_ne : c ≠ d := getC_ne_succ L2.hp i2
    obtain ⟨mu, hmu⟩ := eq_affine_of_orient_zero hcd_ne hcdu
    rw [mem_openSegment_iff_param]
    have hdfu : orient d f u = (1 - mu) * orient c d f := by
      rw [hmu, orient_affine3, orient_self13]
      have : orient d f c = orient c d f := by unfold orient; ring
      rw [this]; ring
    have hfcu : orient f c u = mu * orient c d f := by
      rw [hmu, orient_affine3, orient_self23]
      have : orient f c d = orient c d f := by unfold orient; ring
      rw [this]; ring
    exact ⟨mu, by nlinarith [hf2.h_xyq], by nlinarith [hf2.h_xyq], hmu⟩
  · have huint2 : PolyInInt L2.hp u := by
      intro k
      have hc_nn := getC_edge_nonneg L2.hp k (getC_mem_X L2.hp i2)
      have hd_nn := getC_edge_nonneg L2.hp k (getC_mem_X L2.hp (i2 + 1))
      have hf_int : PolyInInt L2.hp f := by
        have hfI3 : f ∈ L3.I := getC_mem_X L3.hp (i3 + 1)
        rw [hstep23, 𝒥               ] at hfI3
        have hnot := hfI3.2
        rw [𝒢                , mem_poly_iff_not_inInt L2.hp hfI3.1] at hnot
        exact not_not.mp hnot
      have hid := orient_linear_comb c d f (getC L2.hp k) (getC L2.hp (k + 1)) u
      nlinarith [hf2.h_xyq, hf_int k]
    have hu2I : u ∈ L2.I := L2.hclosed u huS (fun k => le_of_lt (huint2 k))
    have hunot2 : u ∉ L2.hp.L.toFinset := by
      rw [𝒢                , mem_poly_iff_not_inInt L2.hp hu2I]; exact not_not.mpr huint2
    have hu3I : u ∈ L3.I := by rw [hstep23]; exact 𝒥.mpr                ⟨hu2I, hunot2⟩
    have hefu : orient e f u ≥ 0 := getC_edge_nonneg L3.hp i3 hu3I
    have hid := orient_linear_comb c d f e f u
    rw [orient_self23 e f] at hid
    nlinarith [hf2.h_xyq, hf2.h_pqx, hf2.h_pqy]

/-- Final 5-hole (Case 2: `R(j-1) ∧ ¬L(j-1) ∧ L(j)`): `(a, b, d, e, c)` is a weak 5-hole. -/
private lemma final_pentagon_R {S : Finset Pt} {L1 L2 L3 : HullLayer S} {z : Pt} {i1 i2 i3 : ℕ}
    (hstep23 : L3.I = L2.I \ L2.hp.L.toFinset)
    (hf1 : IsFollower L1 L2 z i1 i2) (hf2 : IsFollower L2 L3 z i2 i3)
    (hR1 : orient z (getC L1.hp (i1 + 1)) (getC L2.hp (i2 + 1)) = 0)
    (hL1 : orient z (getC L2.hp i2) (getC L1.hp i1) > 0)
    (hL2 : orient z (getC L3.hp i3) (getC L2.hp i2) = 0) :
    HasWeak5Hole S := by
  let a := getC L1.hp i1; let b := getC L1.hp (i1 + 1)
  let c := getC L2.hp i2; let d := getC L2.hp (i2 + 1)
  let e := getC L3.hp i3; let f := getC L3.hp (i3 + 1)
  obtain ⟨s, hs0, hs1, hds⟩ := param_on_ray' hR1 hf1.h_pqz hf1.h_pqy
  obtain ⟨t, ht0, ht1, het⟩ := param_on_ray hL2 hf2.h_pqz hf2.h_pqx
  change d = (1 - s) • z + s • b at hds
  change e = (1 - t) • z + t • c at het
  have h_abe : orient a b e > 0 := by rw [het, orient_affine3]; nlinarith [hf1.h_xyz, hf1.h_xyp]
  have h_adc : orient a d c > 0 := by
    have : orient a d c = -orient c d a := by unfold orient; ring
    linarith [hf1.h_pqx]
  have h_ade : orient a d e > 0 := by
    rw [het, orient_affine3]
    have hadz : orient a d z = orient z a d := by unfold orient; ring
    nlinarith [hf1.h_zxq, h_adc]
  have h_aec : orient a e c > 0 := by
    rw [het, orient_affine2, orient_self23]
    have : orient a z c = orient z c a := by unfold orient; ring
    nlinarith [hL1]
  have h_bde : orient b d e > 0 := by
    rw [hds, orient_affine2, orient_self12]
    have : orient b z e = orient z e b := by unfold orient; ring
    rw [this, het, orient_affine2, orient_self12]
    nlinarith [mul_pos (by linarith : 0 < 1 - s) ht0, hf1.h_zpy]
  have h_bdc : orient b d c > 0 := by
    have : orient b d c = -orient c d b := by unfold orient; ring
    linarith [hf1.h_pqy]
  have h_bec : orient b e c > 0 := by
    rw [het, orient_affine2, orient_self23]
    have hbzc : orient b z c = orient z c b := by unfold orient; ring
    nlinarith [hf1.h_zpy]
  have h_dec : orient d e c > 0 := by
    rw [het, orient_affine2, orient_self23]
    have : orient d z c = orient z c d := by unfold orient; ring
    nlinarith [hf1.h_zpq]
  have hcvx5 : IsConvex5 a b d e c :=
    ⟨hf1.h_xyq, h_abe, hf1.h_xyp, h_ade, h_adc, h_aec, h_bde, h_bdc, h_bec, h_dec⟩
  refine ⟨a, b, d, e, c, L1.hIsub (getC_mem_X L1.hp i1), L1.hIsub (getC_mem_X L1.hp (i1 + 1)),
    L2.hIsub (getC_mem_X L2.hp (i2 + 1)), L3.hIsub (getC_mem_X L3.hp i3),
    L2.hIsub (getC_mem_X L2.hp i2), hcvx5, ?_⟩
  intro u huS ⟨hu1, hu2, hu3, hu4, hu5⟩
  rcases lt_trichotomy (orient c d u) 0 with hcdu | hcdu | hcdu
  · exact hf1.h_4hole u huS ⟨hu1, hu2, by rw [orient_swap12]; linarith, hu5⟩
  · apply hf1.h_noseg u huS
    have hcd_ne : c ≠ d := getC_ne_succ L2.hp i2
    obtain ⟨mu, hmu⟩ := eq_affine_of_orient_zero hcd_ne hcdu
    rw [mem_openSegment_iff_param]
    have hdeu : orient d e u = (1 - mu) * orient c d e := by
      rw [hmu, orient_affine3, orient_self13]
      have : orient d e c = orient c d e := by unfold orient; ring
      rw [this]; ring
    have hecu : orient e c u = mu * orient c d e := by
      rw [hmu, orient_affine3, orient_self23]
      have : orient e c d = orient c d e := by unfold orient; ring
      rw [this]; ring
    exact ⟨mu, by nlinarith [hf2.h_xyp], by nlinarith [hf2.h_xyp], hmu⟩
  · have huint2 : PolyInInt L2.hp u := by
      intro k
      have hc_nn := getC_edge_nonneg L2.hp k (getC_mem_X L2.hp i2)
      have hd_nn := getC_edge_nonneg L2.hp k (getC_mem_X L2.hp (i2 + 1))
      have he_int : PolyInInt L2.hp e := by
        have heI3 : e ∈ L3.I := getC_mem_X L3.hp i3
        rw [hstep23, 𝒥               ] at heI3
        have hnot := heI3.2
        rw [𝒢                , mem_poly_iff_not_inInt L2.hp heI3.1] at hnot
        exact not_not.mp hnot
      have hid := orient_linear_comb c d e (getC L2.hp k) (getC L2.hp (k + 1)) u
      nlinarith [hf2.h_xyp, he_int k]
    have hu2I : u ∈ L2.I := L2.hclosed u huS (fun k => le_of_lt (huint2 k))
    have hunot2 : u ∉ L2.hp.L.toFinset := by
      rw [𝒢                , mem_poly_iff_not_inInt L2.hp hu2I]; exact not_not.mpr huint2
    have hu3I : u ∈ L3.I := by rw [hstep23]; exact 𝒥.mpr                ⟨hu2I, hunot2⟩
    have hefu : orient e f u ≥ 0 := getC_edge_nonneg L3.hp i3 hu3I
    have hid := orient_linear_comb c d e e f u
    rw [orient_self13 e f] at hid
    nlinarith [hf2.h_xyp, hf2.h_pqx, hf2.h_pqy]

/-- Pure combinatorial lemma for the alignment chain (`m = ℓ - 2 ≥ 2`). -/
private lemma alignment_switch {m : ℕ} (hm : 2 ≤ m) (L R : ℕ → Prop)
    (hor : ∀ t < m, L t ∨ R t)
    (hnotL : ¬ ∀ t < m, L t) (hnotR : ¬ ∀ t < m, R t) :
    (∃ t, t + 1 < m ∧ L t ∧ ¬ R t ∧ R (t + 1)) ∨
    (∃ t, t + 1 < m ∧ R t ∧ ¬ L t ∧ L (t + 1)) := by
  classical
  -- Find minimal index i < m - 1 where ¬ (L i ∧ R i)
  have hex_i : ∃ i, i < m - 1 ∧ ¬ (L i ∧ R i) := by
    by_contra hno; push Not at hno
    rcases hor (m - 1) (by omega) with hLlast | hRlast
    · apply hnotL; intro t ht
      rcases eq_or_lt_of_le (𝓺                 ht) with rfl | hlt
      · exact hLlast
      · exact (hno t hlt).1
    · apply hnotR; intro t ht
      rcases eq_or_lt_of_le (𝓺                 ht) with rfl | hlt
      · exact hRlast
      · exact (hno t hlt).2
  let i := 𝓮        hex_i
  have hi_spec : i < m - 1 ∧ ¬ (L i ∧ R i) := 𝓜             hex_i
  have hi_min : ∀ t < i, L t ∧ R t := fun t ht => by
    by_contra h; exact 𝓣            hex_i ht ⟨by omega, h⟩
  rcases hor i (by omega) with hLi | hRi
  · -- L i ∧ ¬ R i: find minimal j > i with R j
    have hnotRi : ¬ R i := fun h => hi_spec.2 ⟨hLi, h⟩
    have hex_j : ∃ j, i < j ∧ j < m ∧ R j := by
      by_contra hno; push Not at hno
      apply hnotL; intro t ht
      by_cases hti : t < i
      · exact (hi_min t hti).1
      · by_cases hteq : t = i
        · exact hteq ▸ hLi
        · rcases hor t ht with hL | hR
          · exact hL
          · exact absurd hR (hno t (by omega) ht)
    let j := 𝓮        hex_j
    have hj_spec : i < j ∧ j < m ∧ R j := 𝓜             hex_j
    have hnotRprev : ¬ R (j - 1) := by
      by_cases heq : j - 1 = i
      · exact heq ▸ hnotRi
      · intro hR
        exact 𝓣            hex_j (by omega : j - 1 < j) ⟨by omega, by omega, hR⟩
    have hLprev : L (j - 1) := (hor (j - 1) (by omega)).resolve_right hnotRprev
    left
    exact ⟨j - 1, by omega, hLprev, hnotRprev, by rw [show j - 1 + 1 = j by omega]; exact hj_spec.2.2⟩
  · -- R i ∧ ¬ L i: find minimal j > i with L j
    have hnotLi : ¬ L i := fun h => hi_spec.2 ⟨h, hRi⟩
    have hex_j : ∃ j, i < j ∧ j < m ∧ L j := by
      by_contra hno; push Not at hno
      apply hnotR; intro t ht
      by_cases hti : t < i
      · exact (hi_min t hti).2
      · by_cases hteq : t = i
        · exact hteq ▸ hRi
        · rcases hor t ht with hL | hR
          · exact absurd hL (hno t (by omega) ht)
          · exact hR
    let j := 𝓮        hex_j
    have hj_spec : i < j ∧ j < m ∧ L j := 𝓜             hex_j
    have hnotLprev : ¬ L (j - 1) := by
      by_cases heq : j - 1 = i
      · exact heq ▸ hnotLi
      · intro hL
        exact 𝓣            hex_j (by omega : j - 1 < j) ⟨by omega, by omega, hL⟩
    have hRprev : R (j - 1) := (hor (j - 1) (by omega)).resolve_left hnotLprev
    right
    exact ⟨j - 1, by omega, hRprev, hnotLprev, by rw [show j - 1 + 1 = j by omega]; exact hj_spec.2.2⟩

/-- Main Generalized Empty Pentagon Theorem (Abel et al. Theorem 3). -/
private lemma exists_collinear_or_weak5Hole (ℓ : ℕ) (hℓ : 4 ≤ ℓ) :
    ∃ n : ℕ, ∀ S : Finset Pt, n ≤ S.card →
      (∃ L ⊆ S, ℓ ≤ L.card ∧ Collinear ℝ (L : Set Pt)) ∨ HasWeak5Hole S := by
  classical
  let B := 6 * ℓ
  let K := B ^ ℓ
  have hB_ge : 24 ≤ B := by omega
  have hK_ge3 : 3 ≤ K := by
    have h1 : B ^ 1 ≤ B ^ ℓ := 𝓩                    (by omega) (by omega)
    simp only [pow_one] at h1; omega
  obtain ⟨N, hN⟩ := exists_strict_convex_or_collinear K ℓ hK_ge3 (by omega)
  refine ⟨N, fun S hS => ?_⟩
  by_cases hcol : ∃ L ⊆ S, ℓ ≤ L.card ∧ Collinear ℝ (L : Set Pt)
  · exact Or.inl hcol
  · right
    by_contra hno5
    push Not at hcol
    rcases hN S hS with hcol' | ⟨C, hClen, hCS, hC⟩
    · rcases hcol' with ⟨L, hLsub, hLcard, hLcol⟩
      exact hcol L hLsub hLcard hLcol
    obtain ⟨Linit, hLinit⟩ := hullLayer_of_strictConvex (by omega) hCS hC
    -- Choose a HullLayer L0 with K ≤ L0.hp.L.length minimizing L0.I.card
    have hex_min : ∃ c : ℕ, ∃ L : HullLayer S, K ≤ L.hp.L.length ∧ L.I.card = c :=
      ⟨Linit.I.card, Linit, by rw [← hClen]; exact hLinit, rfl⟩
    let cmin := 𝓮        hex_min
    have hmin_spec : ∃ L : HullLayer S, K ≤ L.hp.L.length ∧ L.I.card = cmin := 𝓜             hex_min
    obtain ⟨L0, hL0len, hL0card⟩ := hmin_spec
    -- Recursively build the tower of (ℓ - 1) layers L_0, L_1, ..., L_{ℓ - 2} as a total function
    have hbuild_tower : ∀ t, t ≤ ℓ - 2 →
        ∃ (lay : ℕ → HullLayer S),
          lay 0 = L0 ∧
          (∀ r < t, (lay (r + 1)).I = (lay r).I \ (lay r).hp.L.toFinset) ∧
          (∀ r ≤ t, B ^ (ℓ - r) ≤ (lay r).hp.L.length) := by
      intro t
      induction t with
      | zero =>
        intro _
        refine ⟨fun _ => L0, rfl, fun r hr => by omega, fun r hr => ?_⟩
        have hr0 : r = 0 := by omega
        subst hr0; simpa [K] using hL0len
      | succ t ih =>
        intro ht
        obtain ⟨lay, hlay0, hlay_step, hlay_len⟩ := ih (by omega)
        have hlast_len : B ^ (ℓ - t) ≤ (lay t).hp.L.length := hlay_len t le_rfl
        have hm_ge : ℓ ≤ B ^ (ℓ - (t + 1)) := by
          have h1 : B ^ 1 ≤ B ^ (ℓ - (t + 1)) := 𝓩                    (by omega) (by omega)
          simp only [pow_one] at h1; omega
        have hmul_eq : B ^ (ℓ - (t + 1)) * B = B ^ (ℓ - t) := by
          rw [← pow_succ, show ℓ - (t + 1) + 1 = ℓ - t by omega]
        obtain ⟨Lnext, hnextI, hnext_len⟩ :=
          layer_peel_step hℓ hm_ge hcol hno5 (lay t) (by rw [hmul_eq]; exact hlast_len)
        refine ⟨fun idx => if idx ≤ t then lay idx else Lnext, ?_, ?_, ?_⟩
        · dsimp only; rw [if_pos (𝓵           t)]; exact hlay0
        · intro r hr
          dsimp only
          by_cases hr' : r + 1 ≤ t
          · rw [if_pos hr', if_pos (by omega : r ≤ t)]
            exact hlay_step r (by omega)
          · have hreq : r = t := by omega
            rw [hreq, if_neg (by omega : ¬ t + 1 ≤ t), if_pos le_rfl]
            exact hnextI
        · intro r hr
          dsimp only
          by_cases hr' : r ≤ t
          · rw [if_pos hr']; exact hlay_len r hr'
          · have hreq : r = t + 1 := by omega
            rw [hreq, if_neg (by omega : ¬ t + 1 ≤ t)]
            exact hnext_len
    obtain ⟨lay, hlay0, hlay_step, hlay_len⟩ := hbuild_tower (ℓ - 2) le_rfl
    -- Pick z in the interior of the innermost layer lay (ℓ - 2)
    have hLin_len : 6 * ℓ ≤ (lay (ℓ - 2)).hp.L.length := by
      have h1 := hlay_len (ℓ - 2) le_rfl
      have h2 : B ^ 1 ≤ B ^ (ℓ - (ℓ - 2)) := 𝓩                    (by omega) (by omega)
      simp only [pow_one] at h2; omega
    obtain ⟨z, hz_in⟩ := layer_peel_nonempty hℓ hcol hno5 (lay (ℓ - 2)) hLin_len
    -- Show z ∈ (lay r).I \ (lay r).hp.L.toFinset and PolyInInt (lay r).hp z for ALL r ≤ ℓ - 2!
    have hz_below : ∀ r ≤ ℓ - 2, z ∈ (lay r).I \ (lay r).hp.L.toFinset := by
      have hdown : ∀ d ≤ ℓ - 2, z ∈ (lay (ℓ - 2 - d)).I \ (lay (ℓ - 2 - d)).hp.L.toFinset := by
        intro d
        induction d with
        | zero => intro _; simpa using hz_in
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          have hmem_next : z ∈ (lay (ℓ - 2 - d)).I := (𝒥.mp                hprev).1
          have hstep := hlay_step (ℓ - 2 - (d + 1)) (by omega)
          have heq : ℓ - 2 - (d + 1) + 1 = ℓ - 2 - d := by omega
          rw [heq] at hstep
          rwa [← hstep]
      intro r hr
      have := hdown (ℓ - 2 - r) (by omega)
      rwa [show ℓ - 2 - (ℓ - 2 - r) = r by omega] at this
    have hz_int : ∀ r ≤ ℓ - 2, PolyInInt (lay r).hp z := by
      intro r hr
      have h := 𝒥.mp                (hz_below r hr)
      have hnot := h.2
      rw [𝒢                , mem_poly_iff_not_inInt (lay r).hp h.1] at hnot
      exact not_not.mp hnot
    have hzS : z ∈ S := (lay 0).hIsub (𝒥.mp                (hz_below 0 (by omega))).1
    -- Minimality of L0 gives (lay 1).hp.L.length < (lay 0).hp.L.length!
    have hL1_lt_L0 : (lay 1).hp.L.length < (lay 0).hp.L.length := by
      have hsub : (lay 1).I ⊂ (lay 0).I := by
        rw [hlay_step 0 (by omega), 𝓖                            𝒸                  ]
        refine ⟨getC (lay 0).hp 0, getC_mem_X _ 0, ?_⟩
        simp only [𝒥               , 𝒢                , not_and, not_not]
        intro _; exact getC_mem _ 0
      have hcard_lt : (lay 1).I.card < cmin := by
        rw [← hL0card, ← hlay0]; exact 𝓨                   hsub
      have hnot_ge : ¬ (K ≤ (lay 1).hp.L.length) := fun hge =>
        𝓣            hex_min hcard_lt ⟨lay 1, hge, rfl⟩
      have h0ge : K ≤ (lay 0).hp.L.length := by rw [hlay0]; exact hL0len
      omega
    obtain ⟨i0, _, hi0_emp⟩ := exists_empty_arc (lay 0) (lay 1) (hz_int 0 (by omega)) hL1_lt_L0
    -- Recursively construct the chain of follower arcs arc 0, arc 1, ..., arc (ℓ - 2)
    have hbuild_chain : ∀ t ≤ ℓ - 2,
        ∃ (arc : ℕ → ℕ),
          arc 0 = i0 ∧
          (∀ r < t, IsFollower (lay r) (lay (r + 1)) z (arc r) (arc (r + 1))) ∧
          (t < ℓ - 2 → IsEmptyArc (lay t) (lay (t + 1)) z (arc t)) := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨fun _ => i0, rfl, fun r hr => by omega, fun _ => hi0_emp⟩
      | succ t ih =>
        intro ht
        obtain ⟨arc, harc0, harc_f, harc_emp⟩ := ih (by omega)
        have hemp_t := harc_emp (by omega)
        obtain ⟨jnext, hjnext⟩ := exists_follower (lay t) (lay (t + 1))
          (hlay_step t (by omega)) (hz_int t (by omega)) (hz_int (t + 1) ht) hemp_t
        refine ⟨fun idx => if idx ≤ t then arc idx else jnext, ?_, ?_, ?_⟩
        · dsimp only; rw [if_pos (𝓵           t)]; exact harc0
        · intro r hr
          dsimp only
          by_cases hr' : r + 1 ≤ t
          · rw [if_pos hr', if_pos (by omega : r ≤ t)]
            exact harc_f r (by omega)
          · have hreq : r = t := by omega
            rw [hreq, if_neg (by omega : ¬ t + 1 ≤ t), if_pos le_rfl]
            exact hjnext
        · intro hlt
          dsimp only; rw [if_neg (by omega : ¬ t + 1 ≤ t)]
          exact claim12_follower_empty (hlay_step (t + 1) hlt) hno5 hjnext
    obtain ⟨arc, _, harc_f, _⟩ := hbuild_chain (ℓ - 2) le_rfl
    -- Define alignment predicates L_al, R_al on t ∈ [0, ℓ - 3] (i.e. t < ℓ - 2)
    let xpt : ℕ → Pt := fun r => getC (lay r).hp (arc r)
    let ypt : ℕ → Pt := fun r => getC (lay r).hp (arc r + 1)
    let L_al : ℕ → Prop := fun t => orient z (xpt (t + 1)) (xpt t) = 0
    let R_al : ℕ → Prop := fun t => orient z (ypt t) (ypt (t + 1)) = 0
    have hor_al : ∀ t < ℓ - 2, L_al t ∨ R_al t := fun t ht =>
      claim13_aligned hzS hno5 (harc_f t ht)
    -- Disjointness of layers: points on distinct layers and z are pairwise distinct!
    have hlayer_sub : ∀ a b, a < b → b ≤ ℓ - 2 →
        (lay b).I ⊆ (lay a).I \ (lay a).hp.L.toFinset := by
      intro a b hab hb
      induction b with
      | zero => omega
      | succ b ih =>
        rcases eq_or_lt_of_le (𝒾                 hab) with rfl | hlt
        · rw [hlay_step a (by omega)]
        · have h1 : (lay (b + 1)).I ⊆ (lay b).I := by
            rw [hlay_step b (by omega)]; exact 𝒸                  
          exact h1.trans (ih hlt (by omega))
    have hnot_all_L : ¬ ∀ t < ℓ - 2, L_al t := by
      intro hallL
      have hx_ray : ∀ r ≤ ℓ - 2, orient z (xpt 0) (xpt r) = 0 := by
        intro r
        induction r with
        | zero => intro _; exact orient_self23 _ _
        | succ r ih =>
          intro hr
          have hprev := ih (by omega)
          have hstepL : orient z (xpt (r + 1)) (xpt r) = 0 := hallL r (by omega)
          have hf_r := harc_f r (by omega)
          obtain ⟨s, _, _, hs⟩ := param_on_ray hstepL hf_r.h_pqz hf_r.h_pqx
          have : orient z (xpt 0) (xpt (r + 1)) = s * orient z (xpt 0) (xpt r) := by
            change xpt (r + 1) = (1 - s) • z + s • xpt r at hs
            rw [hs, orient_affine3, orient_self13]; ring
          rw [this, hprev]; ring
      let g : ℕ → Pt := fun r => if r ≤ ℓ - 2 then xpt r else z
      let Lset := (𝒬            ℓ).image g
      have hLsub : Lset ⊆ S := by
        intro p hp; rw [𝒰               ] at hp; rcases hp with ⟨r, _, rfl⟩
        by_cases hr : r ≤ ℓ - 2
        · simp only [g, hr, ↓reduceIte, xpt]; exact (lay r).hIsub (getC_mem_X _ _)
        · simp only [g, hr, ↓reduceIte]; exact hzS
      have hg_inj : 𝓭         g (𝒬            ℓ : Set ℕ) := by
        intro a ha b hb heq
        have ha' : a < ℓ := 𝒪.mp                ha
        have hb' : b < ℓ := 𝒪.mp                hb
        by_contra hne
        wlog hlt : a < b generalizing a b
        · exact this hb ha heq.symm hb' ha' (Ne.symm hne) (by omega)
        have ha1 : a ≤ ℓ - 2 := by omega
        have hga : g a ∈ (lay a).hp.L.toFinset := by
          simp only [g, ha1, ↓reduceIte, xpt, 𝒢                ]; exact getC_mem _ _
        by_cases hb1 : b ≤ ℓ - 2
        · have hgb : g b ∈ (lay a).I \ (lay a).hp.L.toFinset := by
            apply hlayer_sub a b hlt hb1
            simp only [g, hb1, ↓reduceIte, xpt]; exact getC_mem_X _ _
          exact (𝒥.mp                hgb).2 (heq ▸ hga)
        · have hgb : g b = z := by simp only [g, hb1, ↓reduceIte]
          exact (𝒥.mp                (hz_below a ha1)).2 (hgb ▸ heq ▸ hga)
      have hLcard : Lset.card = ℓ := by
        rw [𝒽                          hg_inj, 𝓏                ]
      have hzx0 : z ≠ xpt 0 := by
        intro h
        exact (𝒥.mp                (hz_below 0 (by omega))).2
          (by rw [h, 𝒢                ]; exact getC_mem _ _)
      have hLcol : Collinear ℝ (Lset : Set Pt) := by
        refine collinear_of_orient_zero hzx0 (fun p hp => ?_)
        simp only [𝓗             , Lset, 𝒰               ] at hp
        rcases hp with ⟨r, _, rfl⟩
        by_cases hr : r ≤ ℓ - 2
        · simp only [g, hr, ↓reduceIte]; exact hx_ray r hr
        · simp only [g, hr, ↓reduceIte]; exact orient_self13 _ _
      exact hcol Lset hLsub (by omega) hLcol
    have hnot_all_R : ¬ ∀ t < ℓ - 2, R_al t := by
      intro hallR
      have hy_ray : ∀ r ≤ ℓ - 2, orient z (ypt 0) (ypt r) = 0 := by
        intro r
        induction r with
        | zero => intro _; exact orient_self23 _ _
        | succ r ih =>
          intro hr
          have hprev := ih (by omega)
          have hstepR : orient z (ypt r) (ypt (r + 1)) = 0 := hallR r (by omega)
          have hf_r := harc_f r (by omega)
          obtain ⟨s, _, _, hs⟩ := param_on_ray' hstepR hf_r.h_pqz hf_r.h_pqy
          have : orient z (ypt 0) (ypt (r + 1)) = s * orient z (ypt 0) (ypt r) := by
            change ypt (r + 1) = (1 - s) • z + s • ypt r at hs
            rw [hs, orient_affine3, orient_self13]; ring
          rw [this, hprev]; ring
      let g : ℕ → Pt := fun r => if r ≤ ℓ - 2 then ypt r else z
      let Lset := (𝒬            ℓ).image g
      have hLsub : Lset ⊆ S := by
        intro p hp; rw [𝒰               ] at hp; rcases hp with ⟨r, _, rfl⟩
        by_cases hr : r ≤ ℓ - 2
        · simp only [g, hr, ↓reduceIte, ypt]; exact (lay r).hIsub (getC_mem_X _ _)
        · simp only [g, hr, ↓reduceIte]; exact hzS
      have hg_inj : 𝓭         g (𝒬            ℓ : Set ℕ) := by
        intro a ha b hb heq
        have ha' : a < ℓ := 𝒪.mp                ha
        have hb' : b < ℓ := 𝒪.mp                hb
        by_contra hne
        wlog hlt : a < b generalizing a b
        · exact this hb ha heq.symm hb' ha' (Ne.symm hne) (by omega)
        have ha1 : a ≤ ℓ - 2 := by omega
        have hga : g a ∈ (lay a).hp.L.toFinset := by
          simp only [g, ha1, ↓reduceIte, ypt, 𝒢                ]; exact getC_mem _ _
        by_cases hb1 : b ≤ ℓ - 2
        · have hgb : g b ∈ (lay a).I \ (lay a).hp.L.toFinset := by
            apply hlayer_sub a b hlt hb1
            simp only [g, hb1, ↓reduceIte, ypt]; exact getC_mem_X _ _
          exact (𝒥.mp                hgb).2 (heq ▸ hga)
        · have hgb : g b = z := by simp only [g, hb1, ↓reduceIte]
          exact (𝒥.mp                (hz_below a ha1)).2 (hgb ▸ heq ▸ hga)
      have hLcard : Lset.card = ℓ := by
        rw [𝒽                          hg_inj, 𝓏                ]
      have hzy0 : z ≠ ypt 0 := by
        intro h
        exact (𝒥.mp                (hz_below 0 (by omega))).2
          (by rw [h, 𝒢                ]; exact getC_mem _ _)
      have hLcol : Collinear ℝ (Lset : Set Pt) := by
        refine collinear_of_orient_zero hzy0 (fun p hp => ?_)
        simp only [𝓗             , Lset, 𝒰               ] at hp
        rcases hp with ⟨r, _, rfl⟩
        by_cases hr : r ≤ ℓ - 2
        · simp only [g, hr, ↓reduceIte]; exact hy_ray r hr
        · simp only [g, hr, ↓reduceIte]; exact orient_self13 _ _
      exact hcol Lset hLsub (by omega) hLcol
    rcases alignment_switch (by omega : 2 ≤ ℓ - 2) L_al R_al hor_al hnot_all_L hnot_all_R with
      ⟨t, ht, hLt, hnotRt, hRt1⟩ | ⟨t, ht, hRt, hnotLt, hLt1⟩
    · have hf1 := harc_f t (by omega)
      have hf2 := harc_f (t + 1) ht
      have hR1_pos : orient z (getC (lay t).hp (arc t + 1))
          (getC (lay (t + 1)).hp (arc (t + 1) + 1)) > 0 :=
        lt_of_le_of_ne hf1.h_zyq (Ne.symm hnotRt)
      exact hno5 (final_pentagon_L (hlay_step (t + 1) ht) hf1 hf2 hLt hR1_pos hRt1)
    · have hf1 := harc_f t (by omega)
      have hf2 := harc_f (t + 1) ht
      have hL1_pos : orient z (getC (lay (t + 1)).hp (arc (t + 1)))
          (getC (lay t).hp (arc t)) > 0 :=
        lt_of_le_of_ne hf1.h_zpx (Ne.symm hnotLt)
      exact hno5 (final_pentagon_R (hlay_step (t + 1) ht) hf1 hf2 hRt hL1_pos hLt1)

end OpgBigLineProof

theorem OMA.solution : OMA.R_opg_big_line_or_big_clique_in_planar_point_sets_R1.H1 := by
  intro k ℓ _ hk5 hℓ
  obtain ⟨n, hn⟩ := OpgBigLineProof.exists_collinear_or_weak5Hole ℓ hℓ
  refine ⟨n, fun S hS => ?_⟩
  rcases hn S hS with hcol | hw5
  · exact Or.inl hcol
  · exact Or.inr (OpgBigLineProof.weak5Hole_to_clique hk5 hw5)
