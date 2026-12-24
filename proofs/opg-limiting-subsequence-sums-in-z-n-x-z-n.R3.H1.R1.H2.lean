import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1
import Mathlib

/-!
# Stabilizer of order between `2 (t + 1) / 3` and `t`

`K` is the stabilizer of `Σ₀ = {0} ∪ Σ(a)`, `m = |K|`, `U` the terms outside `K` (at least `n`).
Writing `S(W) = Σ₀(W) + K`, we show `2 |S(U)| ≥ 3 n m`; with `3 m ≥ 2 (t + 1)` this gives
`|Σ₀| ≥ n (t + 1)`.
* Every `S(W)` has stabilizer exactly `K`, so Kneser's theorem gives: a term outside `K` adds
  at least `m` elements, and two terms `x, y` with `x ≠ ± y` modulo `K` add at least `3 m`.
* If no class `± x` modulo `K` holds more than half the terms, pairs across classes give
  `|S(U)| ≥ m (1 + |U| + |U| / 2)`.
* Otherwise the terms in `C = K + ⟨x⟩` are more than half; some term `y` lies outside `C`
  (else `Σ₀ ⊆ C`, too small), it doubles `S(terms in C)`, and `|S(U)| ≥ m (|U| + |C-terms| + 1)`.

Kneser's theorem below is the formalization of Mantas Bakšys and Yaël Dillies (repository
misc-yd, Apache 2.0, after Matt DeVos' proof), copied with its credit header; only the
additive attribute and the local notation were removed.
-/
/-
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mantas Bakšys, Yaël Dillies
-/


/-!
# Stabilizer of a finset

This file defines the stabilizer of a finset of a group as a finset.

## Main declarations

* `Finset.mulStab`: The stabilizer of a **nonempty** finset as a finset.
-/


open Function MulAction
open scoped Pointwise

namespace Finset
variable {ι α : Type*}


section Group
variable [Group α] [DecidableEq α] {s t : Finset α} {a : α}

instance (s : Finset α) : DecidablePred (· ∈ stabilizer α (s : Set α)) :=
  fun a ↦ decidable_of_iff (a ∈ stabilizer α s) (by simp)

/-- The stabilizer of `s` as a finset. As an exception, this sends `∅` to `∅`. -/
def mulStab (s : Finset α) : Finset α := {a ∈ s / s | a • s = s}

@[simp]
lemma mem_mulStab (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s = s := by
  rw [mulStab, mem_filter, mem_div, and_iff_right_of_imp]
  obtain ⟨b, hb⟩ := hs
  exact fun h ↦ ⟨_, by rw [← h]; exact smul_mem_smul_finset hb, _, hb, mul_div_cancel_right _ _⟩

lemma mulStab_subset_div : s.mulStab ⊆ s / s := filter_subset _ _

lemma mulStab_subset_div_right (ha : a ∈ s) : s.mulStab ⊆ s / {a} := by
  refine fun b hb ↦ mem_div.2 ⟨_, ?_, _, mem_singleton_self _, mul_div_cancel_right _ _⟩
  rw [mem_mulStab ⟨a, ha⟩] at hb
  rw [← hb]
  exact smul_mem_smul_finset ha

@[simp]
lemma coe_mulStab (hs : s.Nonempty) : (s.mulStab : Set α) = stabilizer α (s : Set α) := by
  ext; simp [mem_mulStab hs]

lemma mem_mulStab_iff_subset_smul_finset (hs : s.Nonempty) : a ∈ s.mulStab ↔ s ⊆ a • s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_subset_smul_finset]

lemma mem_mulStab_iff_smul_finset_subset (hs : s.Nonempty) : a ∈ s.mulStab ↔ a • s ⊆ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset,
    mem_stabilizer_finset_iff_smul_finset_subset]

lemma mem_mulStab' (hs : s.Nonempty) : a ∈ s.mulStab ↔ ∀ ⦃b⦄, b ∈ s → a • b ∈ s := by
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe, stabilizer_coe_finset, mem_stabilizer_finset']

@[simp]
lemma mulStab_empty : mulStab (∅ : Finset α) = ∅ := by simp [mulStab]

@[simp]
lemma mulStab_singleton (a : α) : mulStab ({a} : Finset α) = 1 := by
  simp [mulStab, singleton_one, filter_true_of_mem]

lemma Nonempty.of_mulStab : s.mulStab.Nonempty → s.Nonempty := by
  simp_rw [nonempty_iff_ne_empty, not_imp_not]; rintro rfl; exact mulStab_empty

@[simp]
lemma one_mem_mulStab : (1 : α) ∈ s.mulStab ↔ s.Nonempty :=
  ⟨fun h ↦ Nonempty.of_mulStab ⟨_, h⟩, fun h ↦ (mem_mulStab h).2 <| one_smul _ _⟩

protected lemma Nonempty.one_mem_mulStab (h : s.Nonempty) : (1 : α) ∈ s.mulStab :=
  one_mem_mulStab.2 h

lemma Nonempty.mulStab (h : s.Nonempty) : s.mulStab.Nonempty := ⟨_, h.one_mem_mulStab⟩

@[simp]
lemma mulStab_nonempty : s.mulStab.Nonempty ↔ s.Nonempty := ⟨Nonempty.of_mulStab, Nonempty.mulStab⟩

@[simp]
lemma card_mulStab_eq_one : #s.mulStab = 1 ↔ s.mulStab = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, card_one]⟩
  obtain ⟨a, ha⟩ := card_eq_one.1 h
  rw [ha]
  rw [eq_singleton_iff_nonempty_unique_mem, mulStab_nonempty, ← one_mem_mulStab] at ha
  rw [← ha.2 _ ha.1, singleton_one]

lemma Nonempty.mulStab_nontrivial (h : s.Nonempty) : s.mulStab.Nontrivial ↔ s.mulStab ≠ 1 :=
  nontrivial_iff_ne_singleton h.one_mem_mulStab

lemma subset_mulStab_mul_left (ht : t.Nonempty) : s.mulStab ⊆ (s * t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  simp_rw [subset_iff, mem_mulStab hs, mem_mulStab (hs.mul ht)]
  rintro a h
  rw [← smul_mul_assoc, h]

@[simp]
lemma mulStab_mul (s : Finset α) : s.mulStab * s = s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact mul_empty _
  · simp only [← coe_inj, hs, coe_mul, coe_mulStab, stabilizer_mul_self]

lemma mul_subset_right_iff (ht : t.Nonempty) : s * t ⊆ t ↔ s ⊆ t.mulStab := by
  simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_subset,
    ← mem_mulStab_iff_smul_finset_subset ht, subset_iff]

lemma mul_subset_right : s ⊆ t.mulStab → s * t ⊆ t := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  · exact (mul_subset_right_iff ht).2

lemma smul_mulStab (ha : a ∈ s.mulStab) : a • s.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← mem_coe, coe_mulStab hs, SetLike.mem_coe] at ha
  rw [← coe_inj, coe_smul_finset, coe_mulStab hs, smul_coe_set ha]

@[simp]
lemma mulStab_mul_mulStab (s : Finset α) : s.mulStab * s.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · simp_rw [← smul_eq_mul, ← biUnion_smul_finset, biUnion_congr rfl fun _ ↦ smul_mulStab,
      ← sup_eq_biUnion, sup_const hs.mulStab]

lemma inter_mulStab_subset_mulStab_union : s.mulStab ∩ t.mulStab ⊆ (s ∪ t).mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  intro x hx
  rw [mem_mulStab (hs.mono subset_union_left), smul_finset_union,
    (mem_mulStab hs).mp (mem_of_mem_inter_left hx),
    (mem_mulStab ht).mp (mem_of_mem_inter_right hx)]

end Group

variable [CommGroup α] [DecidableEq α] {s t : Finset α} {a : α}

lemma mulStab_subset_div_left (ha : a ∈ s) : s.mulStab ⊆ {a} / s := by
  refine fun b hb ↦ mem_div.2 ⟨_, mem_singleton_self _, _, ?_, div_div_cancel _ _⟩
  rw [mem_mulStab ⟨a, ha⟩] at hb
  rwa [← hb, ← inv_smul_mem_iff, smul_eq_mul, inv_mul_eq_div] at ha

lemma subset_mulStab_mul_right (hs : s.Nonempty) : t.mulStab ⊆ (s * t).mulStab := by
  rw [mul_comm]; exact subset_mulStab_mul_left hs

@[simp]
lemma mul_mulStab (s : Finset α) : s * s.mulStab = s := by rw [mul_comm]; exact mulStab_mul _

@[simp]
lemma mul_mulStab_mul_mul_mul_mulStab_mul :
    s * (s * t).mulStab * (t * (s * t).mulStab) = s * t := by
  rw [mul_mul_mul_comm, mulStab_mul_mulStab, mul_mulStab]

lemma smul_finset_mulStab_subset (ha : a ∈ s) : a • s.mulStab ⊆ s :=
  (smul_finset_subset_smul ha).trans s.mul_mulStab.subset

lemma mul_subset_left_iff (hs : s.Nonempty) : s * t ⊆ s ↔ t ⊆ s.mulStab := by
  rw [mul_comm, mul_subset_right_iff hs]

lemma mul_subset_left : t ⊆ s.mulStab → s * t ⊆ s := by rw [mul_comm]; exact mul_subset_right

@[simp]
lemma mulStab_idem (s : Finset α) : s.mulStab.mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.mulStab, coe_mulStab hs]
  simp

@[simp]
lemma mulStab_smul (a : α) (s : Finset α) : (a • s).mulStab = s.mulStab := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [← coe_inj, coe_mulStab hs, coe_mulStab hs.smul_finset, stabilizer_coe_finset,
    stabilizer_coe_finset, stabilizer_smul_eq_right]

lemma mulStab_image_coe_quotient (hs : s.Nonempty) :
    (s.image (↑) : Finset (α ⧸ stabilizer α (s : Set α))).mulStab = 1 := by
  simp_rw [← coe_inj, coe_mulStab (hs.image _), coe_image, coe_one]
  rw [stabilizer_image_coe_quotient, Subgroup.coe_bot, Set.singleton_one]

lemma preimage_image_quotientMk_stabilizer_eq_mul_mulStab (ht : t.Nonempty) (s : Finset α) :
    QuotientGroup.mk ⁻¹' ((Set.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s)) = s * t.mulStab := by
  rw [QuotientGroup.preimage_image_mk_eq_mul, coe_mulStab ht, stabilizer_coe_finset]

omit [DecidableEq α] in
lemma preimage_image_quotientMk_mulStabilizer (s : Finset α) :
    QuotientGroup.mk ⁻¹' ((Set.image ((↑) : α → α ⧸ stabilizer α (s : Set α)) s)) = s := by
  classical
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  · rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab hs s, ← coe_mul, mul_mulStab]

lemma pairwiseDisjoint_smul_finset_mulStab (s : Finset α) :
    (Set.range fun a : α ↦ a • s.mulStab).PairwiseDisjoint id := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  simp only [onFun, id_eq]
  simp_rw [← disjoint_coe, ← coe_injective.ne_iff, coe_smul_finset, coe_mulStab hs]
  exact fun h ↦ isBlock_subgroup h

lemma disjoint_smul_finset_mulStab_mul_mulStab :
    ¬a • s.mulStab ⊆ t * s.mulStab → Disjoint (a • s.mulStab) (t * s.mulStab) := by
  simp_rw [@not_imp_comm (_ ≤ _), ← smul_eq_mul, ← biUnion_smul_finset, disjoint_biUnion_right,
    Classical.not_forall]
  rintro ⟨b, hb, h⟩
  rw [s.pairwiseDisjoint_smul_finset_mulStab.eq (Set.mem_range_self _) (Set.mem_range_self _) h]
  exact subset_biUnion_of_mem (· • mulStab s) hb

lemma card_mulStab_dvd_card_mul_mulStab (s t : Finset α) : #t.mulStab ∣ #(s * t.mulStab) :=
  card_dvd_card_smul_right <|
    t.pairwiseDisjoint_smul_finset_mulStab.subset <| Set.image_subset_range _ _

lemma card_mulStab_dvd_card (s : Finset α) : #s.mulStab ∣ #s := by
  simpa only [mul_mulStab] using s.card_mulStab_dvd_card_mul_mulStab s

lemma card_mulStab_le_card : #s.mulStab ≤ #s := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · rfl
  · exact Nat.le_of_dvd hs.card_pos s.card_mulStab_dvd_card

/-- A fintype instance for the stabilizer of a nonempty finset `s` in terms of `s.mulStab`. -/
private def fintypeStabilizerOfMulStab (hs : s.Nonempty) : Fintype (stabilizer α s) where
  elems := s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩
  complete a := mem_map.2
    ⟨⟨_, (mem_mulStab hs).2 a.2⟩, mem_attach _ ⟨_, (mem_mulStab hs).2 a.2⟩, Subtype.ext rfl⟩

lemma card_mulStab_dvd_card_mulStab (hs : s.Nonempty) (h : s.mulStab ⊆ t.mulStab) :
    #s.mulStab ∣ #t.mulStab := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  rw [← coe_subset, coe_mulStab hs, coe_mulStab ht, SetLike.coe_subset_coe] at h
  let : Fintype (stabilizer α s) := fintypeStabilizerOfMulStab hs
  let : Fintype (stabilizer α t) := fintypeStabilizerOfMulStab ht
  convert Subgroup.card_dvd_of_le h using 1
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(s.mulStab.attach.map
    ⟨Subtype.map id fun _ ↦ (mem_mulStab hs).1, Subtype.map_injective _ injective_id⟩)
    simp
  · simp only [stabilizer_coe_finset, Nat.card_eq_fintype_card]
    change _ = #(t.mulStab.attach.map
      ⟨Subtype.map id fun _ ↦ (mem_mulStab ht).1, Subtype.map_injective _ injective_id⟩)
    simp

/-- A version of Lagrange's theorem. -/
lemma card_mulStab_mul_card_image_coe' (s t : Finset α)
    [DecidableEq (α ⧸ stabilizer α (t : Set α))] :
    #t.mulStab * #((Finset.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s)) = #(s * t.mulStab) := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ ((Set.image ((↑) : α → α ⧸ stabilizer α (t : Set α)) s))
  have that : ↥(stabilizer α (t : Set α)) = ↥t.mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab ht, Finset.coe_sort_coe]
  have temp := this.trans ((Equiv.cast that).prodCongr (Equiv.refl _))
  rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab ht] at temp
  simpa only [coe_sort_coe, ← coe_mul, Fintype.card_prod, Fintype.card_coe, Fintype.card_ofFinset,
    toFinset_coe, mem_image, Set.mem_image, mem_coe, forall_const, eq_comm]
    using Fintype.card_congr temp

lemma card_mul_card_eq_mulStab_card_mul_coe (s t : Finset α) :
    #(s * t) = #(s * t).mulStab * #((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) (s * t))) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ <|
    (Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) ↑(s * t))
  have that : ↥(stabilizer α (↑(s * t) : Set α)) = ↥(s * t).mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  have temp := this.trans <| (Equiv.cast that).prodCongr (Equiv.refl _)
  rw [preimage_image_quotientMk_mulStabilizer] at temp
  simpa [-coe_mul] using Fintype.card_congr temp

/-- A version of Lagrange's theorem. -/
lemma card_mulStab_mul_card_image_coe (s t : Finset α) :
    #(s * t).mulStab *
      #(((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) =
        #(s * t) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  let this := QuotientGroup.preimageMkEquivSubgroupProdSet (stabilizer α (↑(s * t) : Set α))
    (((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)))
  have image_coe_mul :
    ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) (↑(s * t) : Set α))) =
      ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)) := by
    simpa [coe_mul] using Set.image_mul (QuotientGroup.mk' (stabilizer α (↑(s * t) : Set α)))
  rw [← image_coe_mul, preimage_image_quotientMk_mulStabilizer, image_coe_mul] at this
  have that :
    (stabilizer α (↑(s * t) : Set α) ×
      ↥(((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)))) =
      ((s * t).mulStab ×
        ↥(((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)))) := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  let temp := this.trans (Equiv.cast that)
  replace temp := Fintype.card_congr temp
  simp only [Fintype.card_prod, Fintype.card_coe] at temp
  have h1 : Fintype.card ((s * t : Finset α) : Set α) = Fintype.card (s * t) := by congr
  have h2 : ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t)) =
    ↑(((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) := by simp
  have h3 :
    Fintype.card (((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) * ((Set.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) =
      Fintype.card (((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) s)) *
        ((Finset.image ((↑) : α → α ⧸ stabilizer α (↑(s * t) : Set α)) t))) := by
    simp_rw [h2]
    congr
  simp only [h1, h3, Fintype.card_coe] at temp
  rw [temp]

lemma subgroup_mul_card_eq_mul_of_mul_stab_subset (s : Subgroup α) [DecidablePred (· ∈ s)]
    (t : Finset α) (hst : (s : Set α) ⊆ t.mulStab) : Nat.card s * #((Finset.image ((↑) : α → α ⧸ s) t)) = #t := by
  suffices h : (t : Set α) * s = t by
    simpa [h, eq_comm] using s.card_mul_eq_card_subgroup_mul_card_quotient  t
  apply Set.Subset.antisymm (Set.Subset.trans (Set.mul_subset_mul_left hst) _)
  · intro x
    rw [Set.mem_mul]
    aesop
  · rw [← coe_mul, mul_mulStab]

lemma mulStab_quotient_commute_subgroup (s : Subgroup α) [DecidablePred (· ∈ s)] (t : Finset α)
    (hst : (s : Set α) ⊆ t.mulStab) : ((Finset.image ((↑) : α → α ⧸ s) t.mulStab)) = ((Finset.image ((↑) : α → α ⧸ s) t)).mulStab := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have hti : (image (QuotientGroup.mk (s := s)) t).Nonempty := by aesop
  ext x;
  simp only [mem_image, mem_mulStab hti]
  constructor
  · rintro ⟨a, hax⟩
    rw [← hax.2]
    ext z
    simp only [mem_smul_finset, mem_image, smul_eq_mul, exists_exists_and_eq_and]
    constructor
    · rintro ⟨b, hbt, hbaz⟩
      use (b * a)
      rw [← mul_mulStab t]
      refine ⟨mul_mem_mul hbt hax.1, ?_⟩
      rw [← hbaz, QuotientGroup.mk_mul, mul_comm]
    · rintro ⟨b, hbt, hbz⟩
      rw [← hbz, ← mul_mulStab t, mul_comm]
      use a⁻¹ * b
      refine ⟨mul_mem_mul ?_ hbt, by simp⟩
      rw [← mem_coe, coe_mulStab ht]
      aesop
  · intro hx
    have : s ≤ stabilizer α t := by aesop
    obtain ⟨y, hyx⟩ := Quotient.exists_rep x
    refine ⟨y, (mem_mulStab_iff_subset_smul_finset ht).mpr ?_, by simpa⟩
    intros z hzt
    replace hx : image QuotientGroup.mk (y • t) = image (QuotientGroup.mk (s := s)) t := by
      rw [← hx, ← hyx]
      exact image_smul_comm QuotientGroup.mk y t (congrFun rfl)
    have hyz : QuotientGroup.mk z ∈ image (QuotientGroup.mk (s := s)) (y • t) := by aesop
    simp only [mem_image] at hyz
    obtain ⟨a, ha, hayz⟩ := hyz
    obtain ⟨b, hbt, haby⟩ := mem_smul_finset.mp ha
    subst a
    rw [QuotientGroup.eq, smul_eq_mul] at hayz
    replace : ∃ c ∈ mulStab t, (y • b)⁻¹ * z = c := by aesop
    obtain ⟨c, hct, hcbyz⟩ := this
    rw [inv_mul_eq_iff_eq_mul] at hcbyz
    rw [hcbyz, smul_mul_assoc, mul_comm, ← smul_eq_mul]
    exact smul_mem_smul_finset ((mem_mulStab' ht).mp hct hbt)

end Finset

/-
Copyright (c) 2023 Mantas Bakšys, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mantas Bakšys, Yaël Dillies
-/


/-!
# Kneser's addition theorem

This file proves Kneser's theorem. This states that `|s + H| + |t + H| - |H| ≤ |s + t|` where `s`,
`t` are finite nonempty sets in a commutative group and `H` is the stabilizer of `s + t`. Further,
if the inequality is strict, then we in fact have `|s + H| + |t + H| ≤ |s + t|`.

## Main declarations

* `Finset.mul_kneser`: Kneser's theorem.
* `Finset.mul_strict_kneser`: Strict Kneser theorem.

## References

* [Imre Ruzsa, *Sumsets and structure*][ruzsa2009]
* Matt DeVos, *A short proof of Kneser's addition theorem*
-/


open Function MulAction
open scoped Pointwise

variable {α : Type*} [CommGroup α] [DecidableEq α] {s s' t t' C : Finset α} {a b : α}

namespace Finset

/-! ### Auxiliary results -/

lemma mulStab_mul_ssubset_mulStab (hs₁ : (s ∩ a • C.mulStab).Nonempty)
    (ht₁ : (t ∩ b • C.mulStab).Nonempty) (hab : ¬(a * b) • C.mulStab ⊆ s * t) :
    (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊂ C.mulStab := by
  have hCne : C.Nonempty := by
    contrapose! hab
    simp only [hab, mulStab_empty, smul_finset_empty, empty_subset]
  obtain ⟨x, hx⟩ := hs₁
  obtain ⟨y, hy⟩ := ht₁
  obtain ⟨c, hc, hac⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hx)
  obtain ⟨d, hd, had⟩ := mem_smul_finset.mp (mem_of_mem_inter_right hy)
  have hsubset : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab := by
    have hxymem : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
    apply subset_trans (mulStab_subset_div_right hxymem)
    have : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (x * y) • C.mulStab := by
      apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
      rw [smul_mul_smul_comm]
      rw [← hac, ← had, smul_mul_smul_comm, smul_assoc]
      apply smul_finset_subset_smul_finset
      rw [← smul_smul]
      rw [mul_subset_iff]
      intro x hx y hy
      rw [smul_mulStab hd, smul_mulStab hc, mem_mulStab hCne, ← smul_smul,
        (mem_mulStab hCne).mp hy, (mem_mulStab hCne).mp hx]
    apply subset_trans (div_subset_div_right this) _
    simp [singleton_mul, div_eq_inv_mul, smul_smul, mul_assoc]
  have : (a * b) • C.mulStab = (a * c * (b * d)) • C.mulStab := by
    rw [smul_eq_iff_eq_inv_smul, ← smul_assoc, smul_eq_mul, mul_assoc, mul_comm c _, ← mul_assoc, ←
      mul_assoc, ← mul_assoc, mul_assoc _ a b, inv_mul_cancel (a * b), one_mul, ← smul_eq_mul,
      smul_assoc, smul_mulStab hc, smul_mulStab hd]
  have hsub : s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊆ (a * b) • C.mulStab := by
    apply subset_trans (mul_subset_mul inter_subset_right inter_subset_right)
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  have hxy : x * y ∈ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) := mul_mem_mul hx hy
  rw [this] at hsub
  rw [this] at hab
  obtain ⟨z, hz, hzst⟩ := not_subset.1 hab
  obtain ⟨w, hw, hwz⟩ := mem_smul_finset.mp hz
  refine (Finset.ssubset_iff_of_subset hsubset).mpr ⟨w, hw, ?_⟩
  rw [mem_mulStab' ⟨x * y, hxy⟩]
  push Not
  refine ⟨a * c * (b * d), by simp_all, ?_⟩
  rw [smul_eq_mul, mul_comm w, ← smul_eq_mul (b := w), hwz]
  exact notMem_mono (mul_subset_mul inter_subset_left inter_subset_left) hzst

lemma mulStab_union (hs₁ : (s ∩ a • C.mulStab).Nonempty) (ht₁ : (t ∩ b • C.mulStab).Nonempty)
    (hab : ¬(a * b) • C.mulStab ⊆ s * t)
    (hC : Disjoint C (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))) :
    (C ∪ s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab =
      (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab := by
  obtain rfl | hCne := C.eq_empty_or_nonempty
  · simp
  refine
    ((subset_inter (mulStab_mul_ssubset_mulStab hs₁ ht₁ hab).subset Subset.rfl).trans
          inter_mulStab_subset_mulStab_union).antisymm'
      fun x hx => ?_
  replace hx := (mem_mulStab <| (hs₁.mul ht₁).mono subset_union_right).mp hx
  rw [smul_finset_union] at hx
  suffices hxC : x ∈ C.mulStab by
    rw [(mem_mulStab hCne).mp hxC] at hx
    rw [mem_mulStab_iff_subset_smul_finset (hs₁.mul ht₁)]
    exact hC.symm.left_le_of_le_sup_left (le_sup_right.trans hx.ge)
  rw [mem_mulStab_iff_smul_finset_subset hCne]
  obtain h | h := disjoint_or_nonempty_inter (x • C) (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))
  · exact h.left_le_of_le_sup_right (le_sup_left.trans_eq hx)
  have hUn :
    ((C.biUnion fun y => x • y • C.mulStab) ∩
        (s ∩ a • C.mulStab * (t ∩ b • C.mulStab))).Nonempty := by
    have : (x • C.biUnion fun y => y • C.mulStab) = C.biUnion fun y => x • y • C.mulStab :=
      biUnion_image
    simpa [← this]
  simp_rw [biUnion_inter, biUnion_nonempty, ← smul_assoc, smul_eq_mul] at hUn
  obtain ⟨y, hy, hyne⟩ := hUn
  have hxyCsubC : (x * y) • C.mulStab ⊆ x • C := by
    rw [← smul_eq_mul, smul_assoc, smul_finset_subset_smul_finset_iff]
    exact smul_finset_mulStab_subset hy
  have hxyC : Disjoint ((x * y) • C.mulStab) C := by
    convert disjoint_smul_finset_mulStab_mul_mulStab fun hxyC => _
    · exact C.mul_mulStab.symm
    rw [mul_mulStab] at hxyC
    exact hyne.not_disjoint (hC.mono_left hxyC)
  have hxysub : (x * y) • C.mulStab ⊆ s ∩ a • C.mulStab * (t ∩ b • C.mulStab) :=
    hxyC.left_le_of_le_sup_left (hxyCsubC.trans <| subset_union_left.trans hx.subset)
  suffices s ∩ a • C.mulStab * (t ∩ b • C.mulStab) ⊂ (a * b) • C.mulStab by
    have := (card_le_card hxysub).not_gt ((card_lt_card this).trans_eq ?_)
    cases this
    simp_rw [card_smul_finset]
  apply ssubset_of_subset_not_subset
  · refine (mul_subset_mul inter_subset_right inter_subset_right).trans ?_
    simp only [smul_mul_smul_comm, mulStab_mul_mulStab, subset_refl]
  · contrapose hab
    exact hab.trans (mul_subset_mul inter_subset_left inter_subset_left)

lemma mul_aux1
    (ih : #(s' * (s' * t').mulStab) + #(t' * (s' * t').mulStab) ≤ #(s' * t') + #(s' * t').mulStab)
    (hconv : #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab)
    (hnotconv :
      #(C ∪ s' * t') + #(C ∪ s' * t').mulStab < #(s ∩ t) + #((s ∪ t) * (C ∪ s' * t').mulStab))
    (hCun : (C ∪ s' * t').mulStab = (s' * t').mulStab) (hdisj : Disjoint C (s' * t')) :
    (#((s ∪ t) * C.mulStab) - #((s ∪ t) * (s' * t').mulStab) : ℤ) <
      #C.mulStab - #(s' * (s' * t').mulStab) - #(t' * (s' * t').mulStab) := by
  set H := C.mulStab
  set H' := (s' * t').mulStab
  set C' := C ∪ s' * t'
  zify at hconv hnotconv ih
  calc
    (#((s ∪ t) * H) - #((s ∪ t) * H') : ℤ) < #C + #H - #(s ∩ t) - (#C' + #H' - #(s ∩ t)) := by
      rw [← hCun]
      linarith [hconv, hnotconv]
    _ = #H - #(s' * t') - #H' := by
      rw [card_union_of_disjoint hdisj, Int.natCast_add]
      abel
    _ ≤ #H - #(s' * H') - #(t' * H') := by linarith [ih]

lemma disjoint_smul_mulStab (hst : s ⊆ t) (has : ¬a • s.mulStab ⊆ t) :
    Disjoint s (a • s.mulStab) := by
  suffices Disjoint (a • s.mulStab) (s * s.mulStab) by
    simpa [mul_comm, disjoint_comm, mulStab_mul]
  apply disjoint_smul_finset_mulStab_mul_mulStab
  rw [mul_comm, mulStab_mul]
  contrapose has
  exact subset_trans has hst

lemma disjoint_mul_sub_card_le {a : α} (b : α) {s t C : Finset α} (has : a ∈ s)
    (hsC : Disjoint t (a • C.mulStab))
    (hst : (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab ⊆ C.mulStab) :
    (#C.mulStab : ℤ) -
        #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) ≤
      #((s ∪ t) * C.mulStab) -
        #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStab : ℤ) -
          #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) =
        #(a • C.mulStab \
            (s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab)) := by
      rw [card_sdiff_of_subset
          (subset_trans (mul_subset_mul_left hst)
            (subset_trans (mul_subset_mul_right inter_subset_right) _)),
        card_smul_finset, Int.ofNat_sub]
      · apply le_trans (card_le_card (mul_subset_mul_left hst))
        apply
          le_trans (card_le_card inter_mul_subset)
            (le_of_le_of_eq (card_le_card inter_subset_right) _)
        rw [smul_mul_assoc, mulStab_mul_mulStab, card_smul_finset]
      · simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStab) -
          #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ b • C.mulStab)).mulStab) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      gcongr #?_
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose hx'
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      replace hyst : y ∈ s := by
        apply or_iff_not_imp_right.mp (mem_union.mp hyst)
        contrapose hsC
        exact not_disjoint_iff.mpr ⟨y, hsC, hyC⟩
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd

lemma inter_mul_sub_card_le {a : α} {s t C : Finset α} (has : a ∈ s)
    (hst : (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab ⊆ C.mulStab) :
    (#C.mulStab : ℤ) -
          #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
        #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
      #((s ∪ t) * C.mulStab) -
        #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp
  calc
    (#C.mulStab : ℤ) -
            #(s ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) -
          #(t ∩ a • C.mulStab * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) ≤
        #(a • C.mulStab \
            ((s ∩ a • C.mulStab ∪ t ∩ a • C.mulStab) *
              (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab)) := by
      rw [card_sdiff_of_subset, Int.ofNat_sub (card_le_card _), card_smul_finset]
      · grw [union_mul, le_sub_iff_add_le, card_union_le]
        norm_num
      all_goals
        apply subset_trans (mul_subset_mul_left hst)
        rw [← union_inter_distrib_right]
        refine subset_trans (mul_subset_mul_right inter_subset_right) ?_
        simp only [smul_mul_assoc, mulStab_mul_mulStab, Subset.rfl]
    _ ≤ #((s ∪ t) * C.mulStab) -
          #((s ∪ t) * (s ∩ a • C.mulStab * (t ∩ a • C.mulStab)).mulStab) := by
      rw [← Int.ofNat_sub (card_le_card (mul_subset_mul_left hst)),
        ← card_sdiff_of_subset (mul_subset_mul_left hst)]
      norm_cast
      apply card_le_card
      refine fun x hx => mem_sdiff.mpr ⟨?_, ?_⟩
      · apply smul_finset_subset_smul (mem_union_left t has) (mem_sdiff.mp hx).1
      have hx' := (mem_sdiff.mp hx).2
      contrapose hx'
      rw [← union_inter_distrib_right]
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      rw [eq_mul_inv_iff_mul_eq, hcx] at hxyd
      rw [← hxyd]
      exact mul_mem_mul (mem_inter.mpr ⟨hyst, hyC⟩) hd

private lemma card_mul_add_card_lt (hC : C.Nonempty) (hs : s' ⊆ s) (ht : t' ⊆ t)
    (hCst : C ⊆ s * t) (hCst' : Disjoint C (s' * t')) :
    #(s' * t') + #s' < #(s * t) + #s :=
  add_lt_add_of_lt_of_le
      (by
        rw [← tsub_pos_iff_lt, ← card_sdiff_of_subset (mul_subset_mul hs ht), card_pos]
        exact hC.mono (subset_sdiff.2 ⟨hCst, hCst'⟩)) <|
    card_le_card hs

/-! ### Kneser's theorem -/

variable (s t)

/-- **Kneser's multiplication theorem**: A lower bound on the size of `s * t` in terms of its
stabilizer. -/
theorem mul_kneser :
    #(s * (s * t).mulStab) + #(t * (s * t).mulStab)
      ≤ #(s * t) + #(s * t).mulStab := by
  -- We're doing induction on `#(s * t) + #s` generalizing the group. This is a bit tricky
  -- in Lean.
  set n : ℕ := #(s * t) + #s with hn
  clear_value n
  induction n using Nat.strong_induction_on generalizing α with | h n ih =>
  subst hn
  -- The cases `s = ∅` and `t = ∅` are easily taken care of.
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  classical
  -- We distinguish whether `s * t` has trivial stabilizer.
  obtain hstab | hstab := ne_or_eq (s * t).mulStab 1
  · have image_coe_mul :
      ((s * t).image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) =
        s.image (↑) * t.image (↑) :=
      image_mul (QuotientGroup.mk' _ : α →* α ⧸ stabilizer α (↑(s * t) : Set α))
    suffices hineq :
      #(s * t).mulStab *
          (#(s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) +
              #(t.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) -  1) ≤
        #(s * t) by
    -- now to prove that `#(s * (s * t).mulStab) = #(s * t).mulStab * #(s.image (↑))` and
    -- the analogous statement for `s` and `t` interchanged
    -- this will conclude the proof of the first case immediately
      rw [mul_tsub, mul_one, mul_add, tsub_le_iff_left, card_mulStab_mul_card_image_coe',
        card_mulStab_mul_card_image_coe'] at hineq
      convert! hineq using 1
      exact add_comm _ _
    refine le_of_le_of_eq (mul_le_mul_right ?_ _) (card_mul_card_eq_mulStab_card_mul_coe s t).symm
    have := ih _ ?_ (s.image (↑) : Finset (α ⧸ stabilizer α (↑(s * t) : Set α))) (t.image (↑)) rfl
    · classical
      simpa only [← image_coe_mul, mulStab_image_coe_quotient (hs.mul ht), mul_one,
        tsub_le_iff_right, card_one] using this
    rw [← image_coe_mul, card_mul_card_eq_mulStab_card_mul_coe]
    exact
      add_lt_add_of_lt_of_le
        (lt_mul_left ((hs.mul ht).image _).card_pos <|
          Finset.one_lt_card.2 ((hs.mul ht).mulStab_nontrivial.2 hstab))
        card_image_le
  -- Simplify the induction hypothesis a bit. We will only need it over `α` from now on.
  simp only [hstab, mul_one, card_one] at ih ⊢
  replace ih := fun s' t' h => @ih _ h α _ _ s' t' rfl
  obtain ⟨a, rfl⟩ | ⟨a, ha, b, hb, hab⟩ := hs.exists_eq_singleton_or_nontrivial
  · rw [card_singleton, card_singleton_mul, add_comm]
  have : b / a ∉ t.mulStab := by
    refine fun h => hab (Eq.symm (eq_of_div_eq_one ?_))
    replace h := subset_mulStab_mul_right hs h
    rw [hstab, mem_one] at h
    exact h
  simp only [mem_mulStab' ht, smul_eq_mul, Classical.not_forall, exists_prop] at this
  obtain ⟨c, hc, hbac⟩ := this
  set t' := (a / c) • t with ht'
  clear_value t'
  rw [← inv_smul_eq_iff] at ht'
  subst ht'
  rename' t' => t
  rw [mem_inv_smul_finset_iff, smul_eq_mul, div_mul_cancel] at hc
  rw [div_mul_comm, mem_inv_smul_finset_iff, smul_eq_mul, ← mul_assoc, div_mul_div_cancel',
    div_self', one_mul] at hbac
  rw [smul_finset_nonempty] at ht
  simp only [mul_smul_comm, mulStab_smul, card_smul_finset] at *
  have hst : (s ∩ t).Nonempty := ⟨_, mem_inter.2 ⟨ha, hc⟩⟩
  have hsts : s ∩ t ⊂ s :=
    ⟨inter_subset_left, not_subset.2 ⟨_, hb, fun h => hbac <| inter_subset_right h⟩⟩
  clear! a b
  set convergent : Set (Finset α) :=
    {C | C ⊆ s * t ∧ #(s ∩ t) + #((s ∪ t) * C.mulStab) ≤ #C + #C.mulStab}
  have convergent_nonempty : convergent.Nonempty := by
    refine ⟨s ∩ t * (s ∪ t), inter_mul_union_subset, (add_le_add_left (card_le_card <|
      subset_mul_left _ <| one_mem_mulStab.2 <| hst.mul <| hs.mono subset_union_left) _).trans <|
        ih (s ∩ t) (s ∪ t) ?_⟩
    exact add_lt_add_of_le_of_lt (card_le_card inter_mul_union_subset) (card_lt_card hsts)
  let C := argminOn (fun C : Finset α => #C.mulStab) _ convergent_nonempty
  set H := C.mulStab with hH
  obtain ⟨hCst, hCcard⟩ : C ∈ convergent := argminOn_mem _ _ _
  have hCmin (D : Finset α) (hDH : D.mulStab ⊂ H) : D ∉ convergent := fun hD ↦
    (card_lt_card hDH).not_ge <| argminOn_le (fun D : Finset α => #D.mulStab) _ hD
  clear_value C
  clear convergent_nonempty
  obtain rfl | hC := C.eq_empty_or_nonempty
  · simp [hst.ne_empty] at hCcard
  -- If the stabilizer of `C` is trivial, then
  -- `#s + #t - 1 = #(s ∩ t) + #(s ∪ t) - 1 = ≤ #C ≤ #(s * t)`
  obtain hCstab | hCstab := eq_singleton_or_nontrivial (one_mem_mulStab.2 hC)
  · simp only [hCstab, card_singleton, card_mul_singleton, card_inter_add_card_union] at hCcard
    grw [hCcard, hCst]
  exfalso
  have : ¬s * t * H ⊆ s * t := by
    rw [mul_subset_left_iff (hs.mul ht), hstab, ← coe_subset, coe_one]
    exact hCstab.coe.not_subset_singleton
  simp_rw [mul_subset_iff_left, Classical.not_forall, mem_mul] at this
  obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, hab⟩ := this
  set s₁ := s ∩ a • H with hs₁
  set s₂ := s ∩ b • H with hs₂
  set t₁ := t ∩ b • H with ht₁
  set t₂ := t ∩ a • H with ht₂
  have hs₁s : s₁ ⊆ s := inter_subset_left
  have hs₂s : s₂ ⊆ s := inter_subset_left
  have ht₁t : t₁ ⊆ t := inter_subset_left
  have ht₂t : t₂ ⊆ t := inter_subset_left
  have has₁ : a ∈ s₁ := mem_inter.mpr ⟨ha, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hbt₁ : b ∈ t₁ := mem_inter.mpr ⟨hb, mem_smul_finset.2 ⟨1, one_mem_mulStab.2 hC, mul_one _⟩⟩
  have hs₁ne : s₁.Nonempty := ⟨_, has₁⟩
  have ht₁ne : t₁.Nonempty := ⟨_, hbt₁⟩
  set C₁ := C ∪ s₁ * t₁
  set C₂ := C ∪ s₂ * t₂
  set H₁ := (s₁ * t₁).mulStab with hH₁
  set H₂ := (s₂ * t₂).mulStab
  have hC₁st : C₁ ⊆ s * t := union_subset hCst (mul_subset_mul hs₁s ht₁t)
  have hC₂st : C₂ ⊆ s * t := union_subset hCst (mul_subset_mul hs₂s ht₂t)
  have hstabH₁ : s₁ * t₁ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hstabH₂ : s₂ * t₂ ⊆ (a * b) • H := by
    rw [hH, ← mulStab_mul_mulStab C, ← smul_mul_smul_comm, mul_comm s₂ t₂]
    apply mul_subset_mul inter_subset_right inter_subset_right
  have hCst₁ := disjoint_of_subset_right hstabH₁ (disjoint_smul_mulStab hCst hab)
  have hCst₂ := disjoint_of_subset_right hstabH₂ (disjoint_smul_mulStab hCst hab)
  have hst₁ : #(s₁ * t₁) + #s₁ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₁s ht₁t hCst hCst₁
  have hst₂ : #(s₂ * t₂) + #s₂ < #(s * t) + #s :=
    card_mul_add_card_lt hC hs₂s ht₂t hCst hCst₂
  have hC₁stab : C₁.mulStab = H₁ := mulStab_union hs₁ne ht₁ne hab hCst₁
  have hH₁H : H₁ ⊂ H := mulStab_mul_ssubset_mulStab hs₁ne ht₁ne hab
  have aux1₁ :=
    mul_aux1 (ih _ _ hst₁) hCcard
      (not_le.1 fun h => hCmin _ (hC₁stab.trans_ssubset hH₁H) ⟨hC₁st, h⟩) hC₁stab hCst₁
  obtain ht₂ | ht₂ne := t₂.eq_empty_or_nonempty
  · have aux₁_contr :=
      disjoint_mul_sub_card_le b (hs₁s has₁) (disjoint_iff_inter_eq_empty.2 ht₂) hH₁H.subset
    linarith [aux1₁, aux₁_contr, Int.natCast_nonneg #(t₁ * (s₁ * t₁).mulStab)]
  obtain hs₂ | hs₂ne := s₂.eq_empty_or_nonempty
  · have aux1₁_contr :
      (#C.mulStab : ℤ) - #(t₁ * (s₁ * t₁).mulStab) ≤
        #((s ∪ t) * C.mulStab) - #((s ∪ t) * (s₁ * t₁).mulStab) := by
      simpa [union_comm, mul_comm s₁ t₁] using
        disjoint_mul_sub_card_le a (ht₁t hbt₁) (disjoint_iff_inter_eq_empty.2 hs₂)
          (by rw [mul_comm]; exact hH₁H.subset)
    linarith [aux1₁, aux1₁_contr, Int.natCast_nonneg #(s₁ * (s₁ * t₁).mulStab)]
  have hC₂stab : C₂.mulStab = H₂ := mulStab_union hs₂ne ht₂ne (by rwa [mul_comm]) hCst₂
  have hH₂H : H₂ ⊂ H := mulStab_mul_ssubset_mulStab hs₂ne ht₂ne (by rwa [mul_comm])
  have aux1₂ :=
    mul_aux1 (ih _ _ hst₂) hCcard
      (not_le.1 fun h => hCmin _ (hC₂stab.trans_ssubset hH₂H) ⟨hC₂st, h⟩) hC₂stab hCst₂
  obtain habH | habH := eq_or_ne (a • H) (b • H)
  · rw [hH₁, hs₁, ht₁, ← habH, hH] at hH₁H
    refine aux1₁.not_ge ?_
    simp only [hs₁, ht₁, ← habH, inter_mul_sub_card_le (hs₁s has₁) hH₁H.subset, H]
  -- temporarily skipping deduction of inequality (2)
  set S := a • H \ (s₁ ∪ t₂) with hS
  set T := b • H \ (s₂ ∪ t₁) with hT
  have hST : Disjoint S T :=
    (C.pairwiseDisjoint_smul_finset_mulStab (Set.mem_range_self _) (Set.mem_range_self _)
          habH).mono
      sdiff_le sdiff_le
  have hSst : S ⊆ a • H \ (s ∪ t) := by
    simp only [hS, hs₁, ht₂, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hTst : T ⊆ b • H \ (s ∪ t) := by
    simp only [hT, hs₂, ht₁, ← union_inter_distrib_right, sdiff_inter_self_right, Subset.rfl]
  have hSTst : Disjoint (S ∪ T) (s ∪ t) := (subset_sdiff.1 hSst).2.sup_left (subset_sdiff.1 hTst).2
  have hstconv : s * t ∉ convergent := by
    apply hCmin (s * t)
    rw [hstab]
    refine (hC.mulStab_nontrivial.mp hCstab).symm.ssubset_of_subset ?_
    simp only [one_subset, one_mem_mulStab, hC]
  simp only [Set.mem_ofPred_eq, Subset.rfl, true_and, not_le, hstab, mul_one, card_one,
    convergent] at hstconv
  zify at hstconv
  have hSTcard : (#S : ℤ) + #T + #(s ∪ t) ≤ #((s ∪ t) * H) := by
    norm_cast
    conv_lhs => rw [← card_union_of_disjoint hST, ← card_union_of_disjoint hSTst, ← mul_one (s ∪ t)]
    refine card_le_card
      (union_subset (union_subset ?_ ?_) <| mul_subset_mul_left <| one_subset.2 hC.one_mem_mulStab)
    · exact hSst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_left _ ha)
    · exact hTst.trans (sdiff_subset.trans <| smul_finset_subset_smul <| mem_union_right _ hb)
  have hH₁ne : H₁.Nonempty := (hs₁ne.mul ht₁ne).mulStab
  have hH₂ne : H₂.Nonempty := (hs₂ne.mul ht₂ne).mulStab
  -- Now we prove inequality (2)
  have aux2₁ : (#s₁ : ℤ) + #t₁ + #H₁ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₁H.subset).trans_lt aux1₁) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₁ne.mul ht₁ne) hH₁H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    gcongr _ - (Nat.cast ?_ + Nat.cast ?_) <;> exact card_le_card_mul_right hH₁ne
  have aux2₂ : (#s₂ : ℤ) + #t₂ + #H₂ ≤ #H := by
    rw [← le_sub_iff_add_le']
    refine (Int.le_of_dvd ((sub_nonneg_of_le <| Nat.cast_le.2 <| card_le_card <|
      mul_subset_mul_left hH₂H.subset).trans_lt aux1₂) <| dvd_sub
        (dvd_sub (card_mulStab_dvd_card_mulStab (hs₂ne.mul ht₂ne) hH₂H.subset).natCast
          (card_mulStab_dvd_card_mul_mulStab _ _).natCast) <|
        (card_mulStab_dvd_card_mul_mulStab _ _).natCast).trans ?_
    rw [sub_sub]
    exact sub_le_sub_left (add_le_add (Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) <|
      Nat.cast_le.2 <| card_le_card_mul_right hH₂ne) _
  -- Now we deduce inequality (3) using the above lemma in addition to the facts that `s * t` is not
  -- convergent and then induction hypothesis applied to `sᵢ` and `tᵢ`
  have aux3₁ : (#S : ℤ) + #T + #s₁ + #t₁ - #H₁ < #H :=
    calc
      (#S : ℤ) + #T + #s₁ + #t₁ - #H₁
        < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₁ * t₁) := by
        have ih₁ :=
          (add_le_add (card_le_card_mul_right hH₁ne) <| card_le_card_mul_right hH₁ne).trans
            (ih _ _ hst₁)
        zify at ih₁
        linarith [hstconv, ih₁]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₁ * t₁) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₁] using card_le_card hC₁st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux3₂ : (#S : ℤ) + #T + #s₂ + #t₂ - #H₂ < #H :=
    calc
      (#S : ℤ) + #T + #s₂ + #t₂ - #H₂
       < #S + #T + #(s ∪ t) + #(s ∩ t) - #(s * t) + #(s₂ * t₂) := by
        have ih₂ :=
          (add_le_add (card_le_card_mul_right hH₂ne) <| card_le_card_mul_right hH₂ne).trans
            (ih _ _ hst₂)
        zify at hstconv ih₂
        linarith [ih₂]
      _ ≤ #((s ∪ t) * H) + #(s ∩ t) - #C := by
        suffices (#C : ℤ) + #(s₂ * t₂) ≤ #(s * t) by linarith [this, hSTcard]
        · norm_cast
          simpa only [← card_union_of_disjoint hCst₂] using card_le_card hC₂st
      _ ≤ #H := by
        simpa only [sub_le_iff_le_add, ← Int.natCast_add, Int.ofNat_le, add_comm _ #C,
          add_comm _ #(s ∩ t)] using hCcard
  have aux4₁ : #H ≤ #S + (#s₁ + #t₂) := by
    grw [← card_smul_finset a H, card_le_card_sdiff_add_card, card_union_le]
  have aux4₂ : #H ≤ #T + (#s₂ + #t₁) := by
    grw [← card_smul_finset b H, card_le_card_sdiff_add_card, card_union_le]
  linarith [aux2₁, aux2₂, aux3₁, aux3₂, aux4₁, aux4₂]

/-- The strict version of **Kneser's multiplication theorem**. If the LHS of `Finset.mul_kneser`
does not equal the RHS, then it is in fact much smaller. -/
lemma mul_strict_kneser (h : #(s * (s * t).mulStab) + #(t * (s * t).mulStab) <
      #(s * t) + #(s * t).mulStab) :
    #(s * (s * t).mulStab) + #(t * (s * t).mulStab) ≤ #(s * t) :=
  Nat.le_of_lt_add_of_dvd h
      ((card_mulStab_dvd_card_mul_mulStab _ _).add <| card_mulStab_dvd_card_mul_mulStab _ _) <|
    card_mulStab_dvd_card _

end Finset


namespace SliceH2

open Finset
open scoped Pointwise
open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n (subseqSums)
open OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1
  (mem_allSums allSums_insert card_filter_mem add_periodic card_mul_le card_allSums_ge)

section Transfer

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

lemma image_ofMul_add (X Y : Finset G) :
    (X + Y).image Multiplicative.ofAdd =
      X.image Multiplicative.ofAdd * Y.image Multiplicative.ofAdd := by
  ext z
  simp only [mem_image, mem_add, mem_mul]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, rfl⟩

lemma card_image_ofMul (X : Finset G) : #(X.image Multiplicative.ofAdd) = #X :=
  card_image_of_injective _ Multiplicative.ofAdd.injective

lemma mem_smul_image (m : Multiplicative G) (P : Finset G) (y : Multiplicative G) :
    y ∈ m • P.image Multiplicative.ofAdd ↔
      Multiplicative.toAdd y - Multiplicative.toAdd m ∈ P := by
  rw [mem_smul_finset]
  constructor
  · rintro ⟨_, hz, rfl⟩
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hz
    simpa [smul_eq_mul] using hz
  · intro h
    refine ⟨Multiplicative.ofAdd (Multiplicative.toAdd y - Multiplicative.toAdd m),
      mem_image_of_mem _ h, ?_⟩
    rw [smul_eq_mul]
    apply Multiplicative.toAdd.injective
    simp

/-- Kneser's theorem in additive form, the stabilizer of `A + B` given as a finset. -/
lemma kneser_add (A B Kf : Finset G) (hA : A.Nonempty) (hB : B.Nonempty)
    (hK : ∀ g, g ∈ Kf ↔ ∀ x, x ∈ A + B ↔ x + g ∈ A + B) :
    #(A + Kf) + #(B + Kf) ≤ #(A + B) + #Kf := by
  have hne : (A.image Multiplicative.ofAdd * B.image Multiplicative.ofAdd).Nonempty :=
    (hA.image _).mul (hB.image _)
  have hst : (A.image Multiplicative.ofAdd * B.image Multiplicative.ofAdd).mulStab =
      Kf.image Multiplicative.ofAdd := by
    ext m
    rw [mem_mulStab hne, ← image_ofMul_add]
    constructor
    · intro hm
      refine mem_image.mpr ⟨Multiplicative.toAdd m, (hK _).mpr fun x => ?_, rfl⟩
      constructor
      · intro hx
        have : Multiplicative.ofAdd (x + Multiplicative.toAdd m) ∈
            m • (A + B).image Multiplicative.ofAdd := by
          rw [mem_smul_image]; simpa using hx
        rw [hm] at this
        obtain ⟨w, hw, he⟩ := mem_image.mp this
        rwa [Multiplicative.ofAdd.injective he] at hw
      · intro hx
        have : Multiplicative.ofAdd (x + Multiplicative.toAdd m) ∈
            (A + B).image Multiplicative.ofAdd := mem_image_of_mem _ hx
        rw [← hm, mem_smul_image] at this
        simpa using this
    · intro hm
      obtain ⟨g, hg, rfl⟩ := mem_image.mp hm
      have hg' := (hK g).mp hg
      ext y
      rw [mem_smul_image]
      constructor
      · intro hy
        have := (hg' _).mp hy
        simp only [toAdd_ofAdd, sub_add_cancel] at this
        exact mem_image.mpr ⟨_, this, ofAdd_toAdd y⟩
      · intro hy
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
        apply (hg' _).mpr
        simpa using hw
  have h := Finset.mul_kneser (s := A.image Multiplicative.ofAdd)
    (t := B.image Multiplicative.ofAdd)
  rw [hst, ← image_ofMul_add, ← image_ofMul_add, ← image_ofMul_add, card_image_ofMul,
    card_image_ofMul, card_image_ofMul, card_image_ofMul] at h
  exact h

end Transfer

section Growth

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `{0} ∪ Σ(a|W)`, thickened by `K`. -/
def SK (a : ι → G) (K : AddSubgroup G) [DecidablePred (· ∈ K)] (W : Finset ι) : Finset G :=
  (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset W)) + univ.filter (· ∈ K)

variable (a : ι → G) (K : AddSubgroup G) [DecidablePred (· ∈ K)]

lemma SK_insert (W : Finset ι) (i : ι) (hi : i ∉ W) :
    SK a K (insert i W) = SK a K W + {0, a i} := by
  unfold SK
  rw [allSums_insert a W i hi]
  ext w
  simp only [mem_add, mem_union, mem_image, mem_insert, mem_singleton]
  constructor
  · rintro ⟨u, hu | ⟨v, hv, rfl⟩, k, hk, rfl⟩
    · exact ⟨u + k, ⟨u, hu, k, hk, rfl⟩, 0, Or.inl rfl, add_zero _⟩
    · exact ⟨v + k, ⟨v, hv, k, hk, rfl⟩, a i, Or.inr rfl, by abel⟩
  · rintro ⟨_, ⟨u, hu, k, hk, rfl⟩, c, hc | hc, rfl⟩
    · exact ⟨u, Or.inl hu, k, hk, by rw [hc, add_zero]⟩
    · exact ⟨u + a i, Or.inr ⟨u, hu, rfl⟩, k, hk, by rw [hc]; abel⟩

lemma SK_empty : SK a K ∅ = univ.filter (· ∈ K) := by
  unfold SK
  rw [powerset_empty, image_singleton, sum_empty, singleton_add, zero_vadd]

lemma SK_add_K (W : Finset ι) : SK a K W + univ.filter (· ∈ K) = SK a K W := by
  unfold SK
  rw [add_assoc]
  congr 1
  ext x
  simp only [mem_add, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact K.add_mem hu hv
  · intro hx
    exact ⟨x, hx, 0, K.zero_mem, add_zero x⟩

variable (hper : ∀ k ∈ K, ∀ x, x ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) ↔
  x + k ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)))
variable (hstab : ∀ g, (∀ x, x ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) ↔
  x + g ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ))) → g ∈ K)
include hper hstab

lemma full_decomp (W : Finset ι) (x : G) :
    x ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) ↔
      ∃ y ∈ SK a K W, ∃ z ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset (univ \ W))),
        y + z = x := by
  constructor
  · intro hx
    obtain ⟨J, -, rfl⟩ := (mem_allSums a _ _).mp hx
    refine ⟨∑ j ∈ J ∩ W, a j, ?_, ∑ j ∈ J \ W, a j, ?_, ?_⟩
    · exact mem_add.mpr ⟨_, (mem_allSums a W _).mpr ⟨J ∩ W, inter_subset_right, rfl⟩, 0,
        mem_filter.mpr ⟨mem_univ _, K.zero_mem⟩, add_zero _⟩
    · exact (mem_allSums a _ _).mpr ⟨J \ W, fun j hj => mem_sdiff.mpr
        ⟨mem_univ _, (mem_sdiff.mp hj).2⟩, rfl⟩
    · rw [add_comm, ← sum_union (disjoint_sdiff_inter J W), sdiff_union_inter]
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨w, hw, k, hk, rfl⟩ := mem_add.mp hy
    obtain ⟨J, hJ, rfl⟩ := (mem_allSums a W _).mp hw
    obtain ⟨J', hJ', rfl⟩ := (mem_allSums a _ _).mp hz
    have hdis : Disjoint J J' := by
      rw [disjoint_left]
      intro j hj hj'
      exact (mem_sdiff.mp (hJ' hj')).2 (hJ hj)
    have hmem : ∑ j ∈ J ∪ J', a j ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) :=
      (mem_allSums a _ _).mpr ⟨J ∪ J', subset_univ _, rfl⟩
    have h2 := (hper k (mem_filter.mp hk).2 _).mp hmem
    rw [sum_union hdis] at h2
    convert h2 using 1
    abel

lemma stab_SK (W : Finset ι) (g : G) :
    g ∈ univ.filter (· ∈ K) ↔ ∀ x, x ∈ SK a K W ↔ x + g ∈ SK a K W := by
  constructor
  · intro hg
    have hgK := (mem_filter.mp hg).2
    intro x
    constructor
    · intro hx
      exact add_periodic K _ hx hgK
    · intro hx
      have := add_periodic K _ hx (K.neg_mem hgK)
      rwa [add_neg_cancel_right] at this
  · intro hg
    refine mem_filter.mpr ⟨mem_univ _, hstab g fun x => ?_⟩
    rw [full_decomp a K hper hstab W, full_decomp a K hper hstab W]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      exact ⟨y + g, (hg y).mp hy, z, hz, by abel⟩
    · rintro ⟨y, hy, z, hz, he⟩
      refine ⟨y - g, (hg _).mpr (by simpa using hy), z, hz, ?_⟩
      rw [show y - g + z = y + z - g by abel, he]
      abel

lemma SK_nonempty (W : Finset ι) : (SK a K W).Nonempty :=
  ⟨0 + 0, mem_add.mpr ⟨0, (mem_allSums a W 0).mpr ⟨∅, empty_subset _, sum_empty⟩, 0,
    mem_filter.mpr ⟨mem_univ _, K.zero_mem⟩, rfl⟩⟩

/-- One Kneser step: adding `B` to the thickened sum set of `W`. -/
lemma kstep (W W' : Finset ι) (B : Finset G) (hB : B.Nonempty)
    (h : SK a K W' = SK a K W + B) :
    #(SK a K W) + #(B + univ.filter (· ∈ K)) ≤ #(SK a K W') + Nat.card K := by
  have hk := kneser_add (SK a K W) B (univ.filter (· ∈ K)) (SK_nonempty a K hper hstab W) hB
    (fun g => by rw [← h]; exact stab_SK a K hper hstab W' g)
  rw [SK_add_K, ← h, card_filter_mem] at hk
  exact hk

omit hper hstab in
/-- Elements in distinct cosets of `K` give that many cosets. -/
lemma card_cosets (D : Finset G) (hD : ∀ x ∈ D, ∀ y ∈ D, x - y ∈ K → x = y) :
    #D * Nat.card K ≤ #(D + univ.filter (· ∈ K)) := by
  have hsub : D.biUnion (fun d => (univ.filter (· ∈ K)).image (d + ·)) ⊆
      D + univ.filter (· ∈ K) := by
    intro x hx
    obtain ⟨d, hd, hx⟩ := mem_biUnion.mp hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    exact mem_add.mpr ⟨d, hd, k, hk, rfl⟩
  have hcard := card_le_card hsub
  rw [card_biUnion] at hcard
  · simp only [card_image_of_injective _ (add_right_injective _), card_filter_mem,
      sum_const, smul_eq_mul] at hcard
    exact hcard
  · intro d hd d' hd' hne
    rw [Function.onFun, disjoint_left]
    intro x hx hx'
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    obtain ⟨k', hk', he⟩ := mem_image.mp hx'
    have h3 : d' - d = k - k' := by rw [sub_eq_sub_iff_add_eq_add, he, add_comm]
    have h4 : d' - d ∈ K := h3 ▸ K.sub_mem (mem_filter.mp hk).2 (mem_filter.mp hk').2
    exact hne (hD d' hd' d hd h4).symm

lemma single_step (W : Finset ι) (i : ι) (hi : i ∉ W) (hai : a i ∉ K) :
    #(SK a K W) + Nat.card K ≤ #(SK a K (insert i W)) := by
  have hk := kstep a K hper hstab W (insert i W) {0, a i} (insert_nonempty _ _)
    (SK_insert a K W i hi)
  have hc := card_cosets K ({0, a i} : Finset G) (by
    intro x hx y hy hxy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rfl
    · exact absurd (by simpa using hxy) hai
    · exact absurd (by simpa using hxy) hai
    · rfl)
  have h2 : #({0, a i} : Finset G) = 2 := by
    rw [card_insert_of_notMem, card_singleton]
    rw [mem_singleton]
    intro h
    exact hai (h ▸ K.zero_mem)
  rw [h2] at hc
  omega

lemma pair_step (W : Finset ι) (i j : ι) (hi : i ∉ W) (hj : j ∉ W) (hij : i ≠ j)
    (hai : a i ∉ K) (haj : a j ∉ K) (hd : a i - a j ∉ K) (hs : a i + a j ∉ K) :
    #(SK a K W) + 3 * Nat.card K ≤ #(SK a K (insert i (insert j W))) := by
  have hiW : i ∉ insert j W := by simp [hij, hi]
  have heq : SK a K (insert i (insert j W)) = SK a K W + ({0, a j} + {0, a i}) := by
    rw [SK_insert a K _ i hiW, SK_insert a K W j hj, add_assoc]
  have hk := kstep a K hper hstab W _ _ ((insert_nonempty _ _).add (insert_nonempty _ _)) heq
  set D : Finset G := {0, a i, a j, a i + a j} with hDdef
  have hDsub : D ⊆ ({0, a j} + {0, a i} : Finset G) := by
    intro x hx
    simp only [hDdef, mem_insert, mem_singleton] at hx
    rw [mem_add]
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp, 0, by simp, add_zero 0⟩
    · exact ⟨0, by simp, a i, by simp, zero_add _⟩
    · exact ⟨a j, by simp, 0, by simp, add_zero _⟩
    · exact ⟨a j, by simp, a i, by simp, add_comm _ _⟩
  have hd' : a j - a i ∉ K := fun h => hd (by simpa using K.neg_mem h)
  have hD : ∀ x ∈ D, ∀ y ∈ D, x - y ∈ K → x = y := by
    intro x hx y hy hxy
    simp only [hDdef, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso; try simp only [zero_sub, sub_zero, neg_mem_iff, add_sub_cancel_left,
          sub_add_cancel_left, add_sub_cancel_right, sub_add_cancel_right] at hxy;
         first
         | exact hai hxy | exact haj hxy | exact hd hxy | exact hd' hxy | exact hs hxy
         | exact hai (by simpa using hxy) | exact haj (by simpa using hxy)
         | exact hs (by simpa using hxy)
         | exact hai (by simpa [add_comm] using hxy)
         | exact haj (by simpa [add_comm] using hxy)
         | exact hs (by simpa [add_comm] using hxy))
  have hc := card_cosets K D hD
  have h4 : #D = 4 := by
    have n1 : a i ≠ 0 := fun h => hai (h ▸ K.zero_mem)
    have n2 : a j ≠ 0 := fun h => haj (h ▸ K.zero_mem)
    have n3 : a i + a j ≠ 0 := fun h => hs (h ▸ K.zero_mem)
    have n4 : a i ≠ a j := fun h => hd (by rw [h, sub_self]; exact K.zero_mem)
    have n5 : a i ≠ a i + a j := fun h => n2 (by
      have := congrArg (· - a i) h; simpa using this.symm)
    have n6 : a j ≠ a i + a j := fun h => n1 (by
      have := congrArg (· - a j) h; simpa using this.symm)
    rw [hDdef, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
      card_singleton]
    · simpa using n6
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨n4, n5⟩
    · simp only [mem_insert, mem_singleton, not_or]; exact ⟨n1.symm, n2.symm, n3.symm⟩
  rw [h4] at hc
  have hc2 := card_le_card (add_subset_add_right hDsub :
    D + univ.filter (· ∈ K) ⊆ ({0, a j} + {0, a i}) + univ.filter (· ∈ K))
  omega

/-- Each term outside `K` adds a coset. -/
lemma grow1 (V : Finset ι) (hV : ∀ i ∈ V, a i ∉ K) :
    ∀ W : Finset ι, Disjoint W V → #(SK a K W) + Nat.card K * #V ≤ #(SK a K (W ∪ V)) := by
  induction V using Finset.induction_on with
  | empty => intro W _; simp
  | @insert i V hi ih =>
    intro W hW
    have hiW : i ∉ W := fun h => disjoint_left.mp hW h (mem_insert_self _ _)
    have hW' : Disjoint W V := disjoint_of_subset_right (subset_insert _ _) hW
    have h1 := ih (fun j hj => hV j (mem_insert_of_mem hj)) W hW'
    have hiWV : i ∉ W ∪ V := by simp [hiW, hi]
    have h2 := single_step a K hper hstab (W ∪ V) i hiWV (hV i (mem_insert_self _ _))
    rw [union_insert, card_insert_of_notMem hi]
    calc #(SK a K W) + Nat.card K * (#V + 1)
        = #(SK a K W) + Nat.card K * #V + Nat.card K := by ring
      _ ≤ #(SK a K (W ∪ V)) + Nat.card K := by omega
      _ ≤ _ := h2

/-- The relation `a i = ± a j` modulo `K`. -/
abbrev rel (i j : ι) : Prop := a i - a j ∈ K ∨ a i + a j ∈ K

omit hper hstab in
lemma rel_refl (i : ι) : rel a K i i := Or.inl (by rw [sub_self]; exact K.zero_mem)

omit hper hstab in
lemma rel_symm {i j : ι} (h : rel a K i j) : rel a K j i := by
  rcases h with h | h
  · left; simpa using K.neg_mem h
  · right; rwa [add_comm]

omit hper hstab in
lemma rel_trans {i j k : ι} (h1 : rel a K i j) (h2 : rel a K j k) : rel a K i k := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · left; rw [show a i - a k = (a i - a j) + (a j - a k) by abel]; exact K.add_mem h1 h2
  · right; rw [show a i + a k = (a i - a j) + (a j + a k) by abel]; exact K.add_mem h1 h2
  · right; rw [show a i + a k = (a i + a j) - (a j - a k) by abel]; exact K.sub_mem h1 h2
  · left; rw [show a i - a k = (a i + a j) - (a j + a k) by abel]; exact K.sub_mem h1 h2

/-- Pairing: when no class of `± a i` holds more than half the terms, pairs add three cosets. -/
lemma grow2 : ∀ N : ℕ, ∀ V : Finset ι, #V = N → (∀ i ∈ V, a i ∉ K) →
    (∀ i ∈ V, 2 * #(V.filter (rel a K i)) ≤ #V + 1) →
    Nat.card K * (1 + #V + #V / 2) ≤ #(SK a K V) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro V hN hV hR
  by_cases hsmall : #V ≤ 1
  · have h := card_mul_le a K hper hstab V hV
    have : #V / 2 = 0 := by omega
    rw [this]
    calc Nat.card K * (1 + #V + 0) = Nat.card K * (#V + 1) := by ring
      _ ≤ _ := by unfold SK; exact h
  have hVne : V.Nonempty := card_pos.mp (by omega)
  obtain ⟨i, hi, himax⟩ := exists_max_image V (fun i => #(V.filter (rel a K i))) hVne
  set O := V.filter (fun j => ¬ rel a K i j) with hO
  have hOne : O.Nonempty := by
    by_contra hcon
    rw [not_nonempty_iff_eq_empty] at hcon
    have : V.filter (rel a K i) = V := by
      apply filter_true_of_mem
      intro j hj
      by_contra hn
      have : j ∈ O := mem_filter.mpr ⟨hj, hn⟩
      rw [hcon] at this
      exact absurd this (notMem_empty _)
    have := hR i hi
    rw [‹V.filter (rel a K i) = V›] at this
    omega
  obtain ⟨j, hj, hjmax⟩ := exists_max_image O (fun j => #(V.filter (rel a K j))) hOne
  have hjV : j ∈ V := (mem_filter.mp hj).1
  have hnij : ¬ rel a K i j := (mem_filter.mp hj).2
  have hij : i ≠ j := fun h => hnij (h ▸ rel_refl a K i)
  set V' := (V.erase i).erase j with hV'
  have hjV1 : j ∈ V.erase i := mem_erase.mpr ⟨hij.symm, hjV⟩
  have hcard : #V' + 2 = #V := by
    rw [hV', card_erase_of_mem hjV1, card_erase_of_mem hi]
    omega
  have hiV' : i ∉ V' := by simp [hV']
  have hjV' : j ∉ V' := by simp [hV']
  have hV'sub : V' ⊆ V := (erase_subset _ _).trans (erase_subset _ _)
  have hR' : ∀ k ∈ V', 2 * #(V'.filter (rel a K k)) ≤ #V' + 1 := by
    intro k hk
    have hkV := hV'sub hk
    by_cases hki : rel a K k i
    · have hsub : V'.filter (rel a K k) ⊆ (V.filter (rel a K i)).erase i := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
        refine mem_erase.mpr ⟨fun h => hiV' (h ▸ hx1), mem_filter.mpr ⟨hV'sub hx1, ?_⟩⟩
        exact rel_trans a K (rel_symm a K hki) hx2
      have h1 := card_le_card hsub
      rw [card_erase_of_mem (mem_filter.mpr ⟨hi, rel_refl a K i⟩)] at h1
      have h2 := hR i hi
      omega
    by_cases hkj : rel a K k j
    · have hsub : V'.filter (rel a K k) ⊆ (V.filter (rel a K j)).erase j := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
        refine mem_erase.mpr ⟨fun h => hjV' (h ▸ hx1), mem_filter.mpr ⟨hV'sub hx1, ?_⟩⟩
        exact rel_trans a K (rel_symm a K hkj) hx2
      have h1 := card_le_card hsub
      rw [card_erase_of_mem (mem_filter.mpr ⟨hjV, rel_refl a K j⟩)] at h1
      have h2 := hR i hi
      have h3 := himax j hjV
      omega
    · have hkO : k ∈ O := mem_filter.mpr ⟨hkV, fun h => hki (rel_symm a K h)⟩
      have hck := hjmax k hkO
      have hci := himax j hjV
      have hdis : Disjoint (V.filter (rel a K i))
          ((V.filter (rel a K j)) ∪ (V.filter (rel a K k))) := by
        rw [disjoint_left]
        intro x hx hx'
        have hx := (mem_filter.mp hx).2
        rcases mem_union.mp hx' with hx' | hx'
        · exact hnij (rel_trans a K hx (rel_symm a K (mem_filter.mp hx').2))
        · exact hki (rel_symm a K (rel_trans a K hx (rel_symm a K (mem_filter.mp hx').2)))
      have hdis2 : Disjoint (V.filter (rel a K j)) (V.filter (rel a K k)) := by
        rw [disjoint_left]
        intro x hx hx'
        exact hkj (rel_symm a K (rel_trans a K (mem_filter.mp hx).2
          (rel_symm a K (mem_filter.mp hx').2)))
      have hU : #(V.filter (rel a K i) ∪ (V.filter (rel a K j) ∪ V.filter (rel a K k))) ≤ #V := by
        apply card_le_card
        intro x hx
        simp only [mem_union, mem_filter] at hx
        rcases hx with h | h | h <;> exact h.1
      rw [card_union_of_disjoint hdis, card_union_of_disjoint hdis2] at hU
      have hk1 : 1 ≤ #(V.filter (rel a K k)) :=
        card_pos.mpr ⟨k, mem_filter.mpr ⟨hkV, rel_refl a K k⟩⟩
      have hsub : V'.filter (rel a K k) ⊆ V.filter (rel a K k) := filter_subset_filter _ hV'sub
      have h1 := card_le_card hsub
      omega
  have ih' := ih #V' (by omega) V' rfl (fun x hx => hV x (hV'sub hx)) hR'
  have hai := hV i hi
  have haj := hV j hjV
  have hd : a i - a j ∉ K := fun h => hnij (Or.inl h)
  have hs : a i + a j ∉ K := fun h => hnij (Or.inr h)
  have hstep := pair_step a K hper hstab V' i j hiV' hjV' hij hai haj hd hs
  have hVeq : insert i (insert j V') = V := by
    rw [hV', insert_erase hjV1, insert_erase hi]
  rw [hVeq] at hstep
  have hdiv : #V / 2 = #V' / 2 + 1 := by omega
  rw [hdiv, ← hcard]
  calc Nat.card K * (1 + (#V' + 2) + (#V' / 2 + 1))
      = Nat.card K * (1 + #V' + #V' / 2) + 3 * Nat.card K := by ring
    _ ≤ #(SK a K V') + 3 * Nat.card K := by omega
    _ ≤ _ := hstep

end Growth

end SliceH2

namespace SliceH2

open Finset
open scoped Pointwise
open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n (subseqSums)
open OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1
  (mem_allSums allSums_insert card_filter_mem add_periodic card_mul_le card_allSums_ge)

section Cyclic

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma card_sup_le (K : AddSubgroup G) [DecidablePred (· ∈ K)] (n : ℕ) (hn0 : 0 < n)
    (hn : ∀ x : G, n • x = 0) (g : G) [DecidablePred (· ∈ K ⊔ AddSubgroup.zmultiples g)] :
    #(univ.filter (· ∈ K ⊔ AddSubgroup.zmultiples g)) ≤ n * Nat.card K := by
  have hsub : univ.filter (· ∈ K ⊔ AddSubgroup.zmultiples g) ⊆
      (range n ×ˢ univ.filter (· ∈ K)).image (fun p : ℕ × G => p.1 • g + p.2) := by
    intro x hx
    have hxC := (mem_filter.mp hx).2
    rw [AddSubgroup.mem_sup] at hxC
    obtain ⟨y, hy, z, hz, rfl⟩ := hxC
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn0.ne'
    have h0 : 0 ≤ m % n := Int.emod_nonneg m hn'
    have hlt : m % n < n := Int.emod_lt_of_pos m (by exact_mod_cast hn0)
    refine mem_image.mpr ⟨((m % n).toNat, y), mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_filter.mpr ⟨mem_univ _, hy⟩⟩, ?_⟩
    change (m % (n : ℤ)).toNat • g + y = y + m • g
    rw [add_comm]
    congr 1
    have h1 : (((m % n).toNat : ℕ) : ℤ) = m % n := Int.toNat_of_nonneg h0
    rw [← natCast_zsmul, h1]
    conv_rhs => rw [← Int.emod_add_mul_ediv m n]
    rw [add_smul, mul_comm, mul_smul, natCast_zsmul, hn, smul_zero, add_zero]
  calc _ ≤ _ := card_le_card hsub
    _ ≤ #(range n ×ˢ univ.filter (· ∈ K)) := card_image_le
    _ = n * Nat.card K := by rw [card_product, card_range, card_filter_mem]

lemma card_add_pair (X : Finset G) (c : G) (hd : ∀ x ∈ X, x + c ∉ X) :
    #(X + {0, c}) = 2 * #X := by
  have he : X + {0, c} = X ∪ X.image (· + c) := by
    ext w
    simp only [mem_add, mem_union, mem_image, mem_insert, mem_singleton]
    constructor
    · rintro ⟨u, hu, d, hd | hd, rfl⟩
      · left; rwa [hd, add_zero]
      · right; exact ⟨u, hu, by rw [hd]⟩
    · rintro (h | ⟨u, hu, rfl⟩)
      · exact ⟨w, h, 0, Or.inl rfl, add_zero w⟩
      · exact ⟨u, hu, c, Or.inr rfl, rfl⟩
  rw [he, card_union_of_disjoint, card_image_of_injective _ (add_left_injective c)]
  · ring
  · rw [disjoint_left]
    intro x hx hx'
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx'
    exact hd u hu hx

end Cyclic

theorem step : OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1.H2 := by
  intro n t hn ht a h0 K hK hbot htop hsmall h23 q hq
  classical
  have : NeZero n := ⟨by omega⟩
  have hS0 : insert 0 (subseqSums a) =
      (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) := by
    ext x
    unfold subseqSums
    rw [mem_allSums, mem_insert]
    constructor
    · rintro (rfl | hx)
      · exact ⟨∅, empty_subset _, sum_empty⟩
      · obtain ⟨J, -, rfl⟩ := mem_image.mp hx
        exact ⟨J, subset_univ _, rfl⟩
    · rintro ⟨J, -, rfl⟩
      rcases J.eq_empty_or_nonempty with rfl | hJ
      · left; simp
      · right
        exact mem_image.mpr ⟨J, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hJ⟩, rfl⟩
  have hf : ∀ J : Finset (Fin (n - 1 + t)), J.Nonempty → ∑ i ∈ J, a i ≠ 0 := by
    intro J hJ he
    apply h0
    exact mem_image.mpr ⟨J, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hJ⟩, he⟩
  rw [hS0] at hK hq
  have hper : ∀ k ∈ K, ∀ x, x ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) ↔
      x + k ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) :=
    fun k hk => (hK k).mp hk
  have hstab : ∀ g, (∀ x, x ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) ↔
      x + g ∈ (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ))) → g ∈ K :=
    fun g hg => (hK g).mpr hg
  set U : Finset (Fin (n - 1 + t)) := univ.filter fun i => a i ∉ K with hU
  set T : Finset (Fin (n - 1 + t)) := univ.filter fun i => a i ∈ K with hT
  have hTK : T.card + 1 ≤ Nat.card K := by
    have h1 := card_allSums_ge a hf T
    have hsub : (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset T)) ⊆
        univ.filter (· ∈ K) := by
      intro x hx
      obtain ⟨J, hJ, rfl⟩ := (mem_allSums a T _).mp hx
      exact mem_filter.mpr ⟨mem_univ _, K.sum_mem fun j hj => (mem_filter.mp (hJ hj)).2⟩
    have h2 := card_le_card hsub
    rw [card_filter_mem] at h2
    omega
  have hTU : T.card + U.card = n - 1 + t := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n - 1 + t))))
      (fun i => a i ∈ K)
    rw [card_univ, Fintype.card_fin] at this
    exact this
  have hN : n ≤ #U := by omega
  have hUK : ∀ i ∈ U, a i ∉ K := fun i hi => (mem_filter.mp hi).2
  have hSKsub : ∀ W : Finset (Fin (n - 1 + t)), SK a K W ⊆
      (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) := by
    intro W x hx
    obtain ⟨y, hy, k, hk, rfl⟩ := mem_add.mp hx
    obtain ⟨J, -, rfl⟩ := (mem_allSums a W _).mp hy
    exact (hper k (mem_filter.mp hk).2 _).mp ((mem_allSums a _ _).mpr ⟨J, subset_univ _, rfl⟩)
  have hpos : 0 < Nat.card K := Nat.card_pos
  have hnx : ∀ x : ZMod n × ZMod n, n • x = 0 := fun x => by ext <;> simp
  have key : 3 * n * Nat.card K ≤ 2 * #(SK a K U) := by
    by_cases hbig : ∃ i0 ∈ U, #U + 1 < 2 * #(U.filter (rel a K i0))
    · obtain ⟨i0, hi0, hbig⟩ := hbig
      set C := K ⊔ AddSubgroup.zmultiples (a i0) with hC
      set V1 := U.filter (fun i => a i ∈ C) with hV1
      have hcls : U.filter (rel a K i0) ⊆ V1 := by
        intro j hj
        obtain ⟨hjU, hr⟩ := mem_filter.mp hj
        refine mem_filter.mpr ⟨hjU, ?_⟩
        rw [hC, AddSubgroup.mem_sup]
        rcases hr with h | h
        · exact ⟨_, K.neg_mem h, a i0, AddSubgroup.mem_zmultiples _, by abel⟩
        · exact ⟨_, h, -a i0, (AddSubgroup.zmultiples (a i0)).neg_mem
            (AddSubgroup.mem_zmultiples _), by abel⟩
      have hV1U : V1 ⊆ U := filter_subset _ _
      have hgrowU := card_mul_le a K hper hstab U hUK
      have hy : ∃ y ∈ U, a y ∉ C := by
        by_contra hno
        push Not at hno
        have hallC : ∀ i, a i ∈ C := by
          intro i
          by_cases hi : a i ∈ K
          · exact (le_sup_left : K ≤ C) hi
          · exact hno i (mem_filter.mpr ⟨mem_univ _, hi⟩)
        have hsubC : (Finset.image (fun J => ∑ i ∈ J, a i) (Finset.powerset univ)) ⊆
            univ.filter (· ∈ C) := by
          intro x hx
          obtain ⟨J, -, rfl⟩ := (mem_allSums a _ _).mp hx
          exact mem_filter.mpr ⟨mem_univ _, C.sum_mem fun j _ => hallC j⟩
        have h1 := card_le_card hsubC
        have h2 := card_sup_le K n (by omega) hnx (a i0)
        have h3 := card_le_card (hSKsub U)
        unfold SK at h3
        have h4 : Nat.card K * (n + 1) ≤ Nat.card K * (#U + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have h5 : Nat.card K * (n + 1) ≤ n * Nat.card K := by
          calc _ ≤ _ := h4
            _ ≤ _ := hgrowU
            _ ≤ _ := h3
            _ ≤ _ := h1
            _ ≤ _ := h2
        nlinarith
      obtain ⟨y, hyU, hyC⟩ := hy
      have hyV1 : y ∉ V1 := fun h => hyC (mem_filter.mp h).2
      have hV1C : ∀ x ∈ SK a K V1, x ∈ C := by
        intro x hx
        obtain ⟨u, hu, k, hk, rfl⟩ := mem_add.mp hx
        obtain ⟨J, hJ, rfl⟩ := (mem_allSums a V1 _).mp hu
        exact C.add_mem (C.sum_mem fun j hj => (mem_filter.mp (hJ hj)).2)
          ((le_sup_left : K ≤ C) (mem_filter.mp hk).2)
      have hdouble : #(SK a K (insert y V1)) = 2 * #(SK a K V1) := by
        rw [SK_insert a K V1 y hyV1]
        apply card_add_pair
        intro x hx hx'
        apply hyC
        have := C.sub_mem (hV1C _ hx') (hV1C _ hx)
        rwa [add_sub_cancel_left] at this
      have hgrow1 := card_mul_le a K hper hstab V1 (fun i hi => hUK i (hV1U hi))
      set R3 := U \ insert y V1 with hR3
      have hdisj : Disjoint (insert y V1) R3 := disjoint_sdiff
      have hgrow3 := grow1 a K hper hstab R3 (fun i hi => hUK i (mem_sdiff.mp hi).1)
        (insert y V1) hdisj
      have hunion : insert y V1 ∪ R3 = U := by
        rw [hR3, union_sdiff_of_subset (insert_subset hyU hV1U)]
      rw [hunion] at hgrow3
      have hR3card : #R3 + #V1 + 1 = #U := by
        rw [hR3, card_sdiff_of_subset (insert_subset hyU hV1U), card_insert_of_notMem hyV1]
        have := card_le_card (insert_subset hyU hV1U)
        rw [card_insert_of_notMem hyV1] at this
        omega
      have hc := card_le_card hcls
      have hfinal : Nat.card K * (#U + #V1 + 1) ≤ #(SK a K U) := by
        have e : #U + #V1 + 1 = 2 * (#V1 + 1) + #R3 := by omega
        rw [e, mul_add]
        calc Nat.card K * (2 * (#V1 + 1)) + Nat.card K * #R3
            = 2 * (Nat.card K * (#V1 + 1)) + Nat.card K * #R3 := by ring
          _ ≤ 2 * #(SK a K V1) + Nat.card K * #R3 := by unfold SK; omega
          _ = #(SK a K (insert y V1)) + Nat.card K * #R3 := by rw [hdouble]
          _ ≤ _ := hgrow3
      have h3n : 3 * n ≤ 2 * (#U + #V1 + 1) := by omega
      calc 3 * n * Nat.card K ≤ 2 * (#U + #V1 + 1) * Nat.card K :=
            Nat.mul_le_mul_right _ h3n
        _ = 2 * (Nat.card K * (#U + #V1 + 1)) := by ring
        _ ≤ _ := by omega
    · push Not at hbig
      have h := grow2 a K hper hstab #U U rfl hUK hbig
      have h3n : 3 * n ≤ 2 * (1 + #U + #U / 2) := by omega
      calc 3 * n * Nat.card K ≤ 2 * (1 + #U + #U / 2) * Nat.card K :=
            Nat.mul_le_mul_right _ h3n
        _ = 2 * (Nat.card K * (1 + #U + #U / 2)) := by ring
        _ ≤ _ := by omega
  have hle := card_le_card (hSKsub U)
  rw [hq] at hle
  have e1 : n * (2 * (t + 1)) ≤ n * (3 * Nat.card K) := Nat.mul_le_mul_left _ h23
  have e2 : 2 * (n * (t + 1)) ≤ 2 * (Nat.card K * q) := by nlinarith
  omega

end SliceH2

theorem OMA.solution : OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R3_H1_R1.H2 :=
  SliceH2.step
