import OMAReductions.R_Erdos13_erdos_13_variants_general_R2_H4_R1
import Mathlib

/-! A weighted upper-half bound for the general Erdős 13 admissibility condition.
The least-element residue method follows Yi Yu's interval estimates
(Zenodo record 24752966). We count the terminal block separately.
The adapted Kneser formalization and its authors are identified below.
Credit: @tharunekam
-/
/- Adapted from MiscYD/AddCombi/Kneser/MulStab.lean and Kneser.lean in
YaelDillies/misc-yd at 8bf8e09 (Lean 4.33.0). The original Apache-2.0
license applies. This adaptation keeps the multiplicative proof, expands the
two quotient-image notations and uses the existing type synonym for addition. -/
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

section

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

 protected alias ⟨_, Nonempty.one_mem_mulStab⟩ := one_mem_mulStab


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
    QuotientGroup.mk ⁻¹' ((Set.image ((↑) : α → α ⧸ (stabilizer α (t : Set α))) s)) = s * t.mulStab := by
  rw [QuotientGroup.preimage_image_mk_eq_mul, coe_mulStab ht, stabilizer_coe_finset]

omit [DecidableEq α] in

lemma preimage_image_quotientMk_mulStabilizer (s : Finset α) :
    QuotientGroup.mk ⁻¹' ((Set.image ((↑) : α → α ⧸ (stabilizer α (s : Set α))) s)) = s := by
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

private abbrev fintypeStabilizerOfMulStab (hs : s.Nonempty) : Fintype (stabilizer α s) where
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
    #t.mulStab * #((Finset.image ((↑) : α → α ⧸ (stabilizer α (t : Set α))) s)) = #(s * t.mulStab) := by
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ ((Set.image ((↑) : α → α ⧸ (stabilizer α (t : Set α))) s))
  have that : ↥(stabilizer α (t : Set α)) = ↥t.mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab ht, Finset.coe_sort_coe]
  have temp := this.trans ((Equiv.cast that).prodCongr (Equiv.refl _))
  rw [preimage_image_quotientMk_stabilizer_eq_mul_mulStab ht] at temp
  simpa only [coe_sort_coe, ← coe_mul, Fintype.card_prod, Fintype.card_coe, Fintype.card_ofFinset,
    toFinset_coe, mem_image, Set.mem_image, mem_coe, forall_const, eq_comm]
    using Fintype.card_congr temp


lemma card_mul_card_eq_mulStab_card_mul_coe (s t : Finset α) :
    #(s * t) = #(s * t).mulStab * #((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (s * t))) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  have := QuotientGroup.preimageMkEquivSubgroupProdSet _ <|
    (Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) ↑(s * t))
  have that : ↥(stabilizer α (↑(s * t) : Set α)) = ↥(s * t).mulStab := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  have temp := this.trans <| (Equiv.cast that).prodCongr (Equiv.refl _)
  rw [preimage_image_quotientMk_mulStabilizer] at temp
  simpa [-coe_mul] using Fintype.card_congr temp

/-- A version of Lagrange's theorem. -/

lemma card_mulStab_mul_card_image_coe (s t : Finset α) :
    #(s * t).mulStab *
      #(((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t))) =
        #(s * t) := by
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp
  obtain rfl | ht := t.eq_empty_or_nonempty
  · simp
  let this := QuotientGroup.preimageMkEquivSubgroupProdSet (stabilizer α (↑(s * t) : Set α))
    (((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t)))
  have image_coe_mul :
    ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) (↑(s * t) : Set α))) =
      ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t)) := by
    simpa [coe_mul] using Set.image_mul (QuotientGroup.mk' (stabilizer α (↑(s * t) : Set α)))
  rw [← image_coe_mul, preimage_image_quotientMk_mulStabilizer, image_coe_mul] at this
  have that :
    (stabilizer α (↑(s * t) : Set α) ×
      ↥(((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t)))) =
      ((s * t).mulStab ×
        ↥(((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t)))) := by
    rw [← SetLike.coe_sort_coe, ← coe_mulStab (hs.mul ht), Finset.coe_sort_coe]
  let temp := this.trans (Equiv.cast that)
  replace temp := Fintype.card_congr temp
  simp only [Fintype.card_prod, Fintype.card_coe] at temp
  have h1 : Fintype.card ((s * t : Finset α) : Set α) = Fintype.card (s * t) := by congr
  have h2 : ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t)) =
    ↑(((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t))) := by simp
  have h3 :
    Fintype.card (((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) * ((Set.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t))) =
      Fintype.card (((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) s)) *
        ((Finset.image ((↑) : α → α ⧸ (stabilizer α (↑(s * t) : Set α))) t))) := by
    simp_rw [h2]
    congr
  simp only [h1, h3, Fintype.card_coe] at temp
  rw [temp]


end Finset
end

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

section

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
  · contrapose! hab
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
  contrapose! has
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
      contrapose! hx'
      obtain ⟨y, hyst, d, hd, hxyd⟩ := mem_mul.mp hx'
      obtain ⟨c, hc, hcx⟩ := mem_smul_finset.mp (mem_sdiff.mp hx).1
      rw [← hcx, ← eq_mul_inv_iff_mul_eq] at hxyd
      have hyC : y ∈ a • C.mulStab := by
        rw [hxyd, smul_mul_assoc, smul_mem_smul_finset_iff, ← mulStab_mul_mulStab]
        apply mul_mem_mul hc ((mem_mulStab hC).mpr (inv_smul_eq_iff.mpr _))
        exact Eq.symm ((mem_mulStab hC).mp (hst hd))
      replace hyst : y ∈ s := by
        apply or_iff_not_imp_right.mp (mem_union.mp hyst)
        contrapose! hsC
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
      contrapose! hx'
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

private theorem measureInduction {P : ℕ → Prop} (n : ℕ)
    (step : ∀ i, (∀ j < i, P j) → P i) : P n := Nat.strong_induction_on n step

/-- **Kneser's multiplication theorem**: A lower bound on the size of `s * t` in terms of its
stabilizer. -/
theorem mul_kneser :
    #(s * (s * t).mulStab) + #(t * (s * t).mulStab)
      ≤ #(s * t) + #(s * t).mulStab := by
  -- We're doing induction on `#(s * t) + #s` generalizing the group. This is a bit tricky
  -- in Lean.
  set n : ℕ := #(s * t) + #s with hn
  clear_value n
  induction n using measureInduction generalizing α with | step n ih =>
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

end Finset
end


namespace OMA

open scoped Pointwise

/-- The additive aperiodic two-set bound, obtained from the multiplicative
Kneser theorem through Mathlib's group type synonym. -/
theorem aperiodicTwoSetGrowth {Q : Type*} [AddCommGroup Q] [DecidableEq Q]
    (s t : Finset Q) (hs : s.Nonempty) (ht : t.Nonempty)
    (h : ∀ x : Q, x +ᵥ (s + t) = s + t → x = 0) :
    s.card + t.card ≤ (s + t).card + 1 := by
  let S : Finset (Multiplicative Q) := s
  let T : Finset (Multiplicative Q) := t
  have hS : S.Nonempty := hs
  have hT : T.Nonempty := ht
  have hOne : (S * T).mulStab = 1 := by
    ext x
    rw [Finset.mem_mulStab (hS.mul hT), Finset.mem_one]
    constructor
    · intro hx
      exact h x.toAdd hx
    · rintro rfl
      exact one_smul _ _
  have hKn := Finset.mul_kneser S T
  have k : S.card + T.card ≤ (S * T).card + 1 := by
    simpa only [hOne, mul_one, Finset.card_one] using hKn
  exact k

end OMA

open scoped Pointwise

namespace OMA

universe u

/-- Addition of a fixed remainder preserves a period, so an aperiodic r-fold sum
has aperiodic partial sums. The hypotheses refer only to finset translations. -/
private theorem partialSumAperiodic {Q : Type*} [AddCommGroup Q] [DecidableEq Q]
    (C : Finset Q) {k r : ℕ} (hk : k ≤ r)
    (hr : ∀ x : Q, x +ᵥ (r • C) = r • C → x = 0) :
    ∀ x : Q, x +ᵥ (k • C) = k • C → x = 0 := by
  intro x hx
  apply hr
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_nsmul, ← Finset.singleton_add, ← add_assoc, Finset.singleton_add, hx]

/-- The finite Kneser growth bound iterated in an aperiodic quotient. -/
private theorem iteratedGrowth {Q : Type*} [AddCommGroup Q] [DecidableEq Q]
    (grow : ∀ s t : Finset Q, s.Nonempty → t.Nonempty →
      (∀ x : Q, x +ᵥ (s + t) = s + t → x = 0) →
      s.card + t.card ≤ (s + t).card + 1)
    (C : Finset Q) (hn : C.Nonempty) (r : ℕ)
    (hap : ∀ x : Q, x +ᵥ (r • C) = r • C → x = 0) :
    r * C.card + 1 ≤ (r • C).card + r := by
  induction r with
  | zero => simp
  | succ k ih =>
    have prev := ih (partialSumAperiodic C (Nat.le_succ k) hap)
    have hk : (k • C).Nonempty := by
      obtain ⟨c, hc⟩ := hn
      exact ⟨k • c, Finset.nsmul_mem_nsmul hc⟩
    have step := grow (k • C) C hk hn (by simpa only [succ_nsmul] using hap)
    rw [Nat.succ_mul, succ_nsmul]
    omega

/-- In the quotient by the period of rD, no element of D lies in the zero
class; r times the number of occupied classes is at most |Q|+r-2. -/
theorem rfoldQuotientCardOfGrowth {G : Type u} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (D : Finset G) (r : ℕ) (hne : D.Nonempty)
    (h0 : 0 ∉ r • D)
    (grow : ∀ {Q : Type u} [AddCommGroup Q] [DecidableEq Q],
      ∀ s t : Finset Q, s.Nonempty → t.Nonempty →
      (∀ x : Q, x +ᵥ (s + t) = s + t → x = 0) →
      s.card + t.card ≤ (s + t).card + 1) :
    let H := AddAction.stabilizer G ((r • D : Finset G) : Set G)
    letI := Classical.decEq (G ⧸ H)
    let C := D.image (QuotientAddGroup.mk' H)
    0 ∉ C ∧ r * C.card + 2 ≤ Nat.card (G ⧸ H) + r := by
  classical
  let S := r • D
  let H := AddAction.stabilizer G (S : Set G)
  let Q := G ⧸ H
  letI : DecidableEq Q := Classical.decEq Q
  let π : G →+ Q := QuotientAddGroup.mk' H
  let C := D.image π
  change 0 ∉ C ∧ r * C.card + 2 ≤ Nat.card Q + r
  have he : S.image π = r • C := Finset.image_nsmul π D r
  have hz : (0 : Q) ∉ r • C := by
    rw [← he]
    rintro h
    obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp h
    have hxH : x ∈ H := (QuotientAddGroup.eq_zero_iff x).mp hx0
    have hn := (AddAction.mem_stabilizer_set.mp (H.neg_mem hxH) x).2 hx
    exact h0 (by simpa [vadd_eq_add] using hn)
  have hs : AddAction.stabilizer Q ((r • C : Finset Q) : Set Q) = ⊥ := by
    rw [← he, Finset.coe_image]
    exact AddAction.stabilizer_image_coe_quotient (S : Set G)
  have hperiod : ∀ x : Q, x +ᵥ (r • C) = r • C → x = 0 := by
    intro x hx
    have hxmem : x ∈ AddAction.stabilizer Q (r • C) := hx
    rw [← AddAction.stabilizer_coe_finset, hs] at hxmem
    exact hxmem
  have hc := iteratedGrowth grow C (hne.image _) r hperiod
  letI : Fintype Q := Fintype.ofFinite Q
  have hlt : (r • C).card < Fintype.card Q := by
    apply Finset.card_lt_card
    apply lt_of_le_of_ne (Finset.subset_univ _)
    intro e
    exact hz (e ▸ Finset.mem_univ 0)
  constructor
  · intro hC
    apply hz
    simpa using (Finset.nsmul_mem_nsmul (n := r) hC)
  · rw [Nat.card_eq_fintype_card]
    omega

end OMA

namespace OMA

open scoped Pointwise

/-- A forbidden r-term divisible sum is exactly zero avoidance after reduction
modulo a. Repetitions are allowed, since the witnesses range over Fin r. -/
theorem avoidZeroMod {a r : ℕ} (D : Finset ℕ)
    (hf : ∀ f : Fin r → ℕ, (∀ i, f i ∈ D) → ¬ a ∣ ∑ i, f i) :
    0 ∉ r • D.image (Nat.castAddMonoidHom (ZMod a)) := by
  rw [← Finset.image_nsmul]
  intro h
  obtain ⟨x, hx, hx0⟩ := Finset.mem_image.mp h
  obtain ⟨f, he⟩ := Finset.mem_nsmul.mp hx
  have hsum : ∑ i, ((f i : D) : ℕ) = x := by
    simpa only [List.sum_ofFn] using he
  exact hf (fun i => f i) (fun i => (f i).property)
    (hsum.symm ▸ (ZMod.natCast_eq_zero_iff x a).mp hx0)

end OMA

namespace OMA.Erdos13Upper

open Finset

/-- Identify the index of a subgroup of a finite cyclic group with the order
of the image of one, and compare occupied classes with natural remainders. -/
theorem naturalIndex {a : ℕ} [NeZero a] (H : AddSubgroup (ZMod a)) (T : Finset ℕ) (r : ℕ) :
    letI := Classical.decEq (ZMod a ⧸ H)
    let P := (T.image (fun x : ℕ => (x : ZMod a))).image (QuotientAddGroup.mk' H)
    0 ∉ P → r * P.card + 2 ≤ Nat.card (ZMod a ⧸ H) + r →
    ∃ q h : ℕ, 0 < q ∧ 0 < h ∧ a = q*h ∧
      (∀ x ∈ T, ¬q ∣ x) ∧ r*(T.image (fun x => x%q)).card ≤ q+r-2 := by
  classical
  let Q := ZMod a ⧸ H
  letI : DecidableEq Q := Classical.decEq Q
  let π : ZMod a →+ Q := QuotientAddGroup.mk' H
  let g := π 1
  let q := addOrderOf g
  let P := (T.image (fun x : ℕ => (x : ZMod a))).image π
  change 0 ∉ P → r*P.card+2 ≤ Nat.card Q+r → _
  intro avoid count
  have mult (n : ℕ) : n • g = π (n : ZMod a) := by
    change n • π (1 : ZMod a) = _
    rw [← map_nsmul]
    simp
  have card : q = Nat.card Q := by
    apply addOrderOf_eq_card_of_forall_mem_multiples
    intro z
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective H z
    exact ⟨u.val, (mult u.val).trans (congrArg π (ZMod.natCast_zmod_val u))⟩
  have qpos : 0 < q := card.trans_gt Nat.card_pos
  have div : q ∣ a := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [mult, ZMod.natCast_self, map_zero]
  obtain ⟨h, period⟩ := div
  have hpos : 0 < h := by
    by_contra hz
    have he : h=0 := by omega
    exact NeZero.ne a (by simpa [he] using period)
  have inP {x : ℕ} (hx : x ∈ T) : π (x : ZMod a) ∈ P :=
    mem_image.mpr ⟨_, mem_image.mpr ⟨x,hx,rfl⟩,rfl⟩
  refine ⟨q,h,qpos,hpos,period,?_,?_⟩
  · intro x hx divides
    have hz : x • g = 0 := (addOrderOf_dvd_iff_nsmul_eq_zero).1 divides
    rw [mult] at hz
    exact avoid (hz ▸ inP hx)
  · let R := T.image (fun x => x%q)
    have maps : Set.MapsTo (fun k : ℕ => k • g) (R : Set ℕ) (P : Set Q) := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hk
      change (x % q) • g ∈ P
      rw [show (x%q) • g = x • g by exact mod_addOrderOf_nsmul g x, mult]
      exact inP hx
    have bound (k : ℕ) (hk : k ∈ R) : k < q := by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hk
      exact Nat.mod_lt _ qpos
    have inj : Set.InjOn (fun k : ℕ => k • g) (R : Set ℕ) := by
      intro k hk l hl eq
      have eq' : k % q = l % q := nsmul_inj_mod.mp eq
      simpa [Nat.mod_eq_of_lt (bound k hk), Nat.mod_eq_of_lt (bound l hl)] using eq'
    have bound' := Nat.mul_le_mul_left r (Finset.card_le_card_of_injOn _ maps inj)
    change r*R.card ≤ _
    omega

end OMA.Erdos13Upper

open Finset

lemma card_le_residues_mul_ceiling (S : Finset ℕ) {a N q : ℕ} (hq : 0 < q)
    (hs : S ⊆ Finset.Ioc a N) :
    S.card ≤ (S.image (fun x => x % q)).card * ((N - a + (q - 1)) / q) := by
  classical
  let B := (N - a + (q - 1)) / q
  let f : ℕ → ℕ × ℕ := fun x => (x % q, (x - (a + 1)) / q)
  have maps : Set.MapsTo f (S : Set ℕ)
      (((S.image (fun x => x % q)).product (range B) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro x hx
    change x ∈ S at hx
    obtain ⟨hax, hxN⟩ := mem_Ioc.mp (hs hx)
    apply mem_product.mpr
    refine ⟨mem_image.mpr ⟨x, hx, rfl⟩, mem_range.mpr ?_⟩
    change (x - (a + 1)) / q < (N - a + (q - 1)) / q
    have h := Nat.div_le_div_right (c := q) (show (x - (a + 1)) + q ≤ N - a + (q - 1) by omega)
    rwa [Nat.add_div_right _ hq] at h
  have injective : Set.InjOn f (S : Set ℕ) := by
    intro x hx y hy heq
    obtain ⟨hx₁, hx₂⟩ := mem_Ioc.mp (hs hx)
    obtain ⟨hy₁, hy₂⟩ := mem_Ioc.mp (hs hy)
    have hr : x % q = y % q := congrArg Prod.fst heq
    have hd : (x - (a+1)) / q = (y - (a+1)) / q := congrArg Prod.snd heq
    have hm : Nat.ModEq q ((a+1)+(x-(a+1))) ((a+1)+(y-(a+1))) := by
      rw [show (a+1)+(x-(a+1))=x by omega, show (a+1)+(y-(a+1))=y by omega]
      exact hr
    have hh : (x - (a+1)) % q = (y - (a+1)) % q := Nat.ModEq.add_left_cancel' _ hm
    have hsum := Nat.mod_add_div (x-(a+1)) q
    rw [hh, hd, Nat.mod_add_div] at hsum
    omega
  simpa [B] using card_le_card_of_injOn f maps injective

lemma mul_card_le_residue_span (S : Finset ℕ) {a N q : ℕ} (hq : 0 < q)
    (hs : S ⊆ Finset.Ioc a N) :
    q * S.card ≤ (S.image (fun x => x % q)).card * (N - a + q) := by
  have hc := Nat.mul_le_mul_left q (card_le_residues_mul_ceiling S hq hs)
  have hb := Nat.mod_add_div (N-a+(q-1)) q
  have hB : q * ((N-a+(q-1))/q) ≤ N-a+q := by omega
  calc
    _ ≤ q * ((S.image (fun x => x % q)).card * ((N-a+(q-1))/q)) := hc
    _ = (S.image (fun x => x % q)).card * (q * ((N-a+(q-1))/q)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hB

lemma card_le_residue_mul_h (S : Finset ℕ) {a N q h : ℕ} (hq : 0 < q)
    (hs : S ⊆ Finset.Ioc a N) (hN : N < 2*a) (ha : a = q*h) :
    S.card ≤ (S.image (fun x => x % q)).card * h := by
  apply (card_le_residues_mul_ceiling S hq hs).trans
  apply Nat.mul_le_mul_left
  have hlt : (N-a+(q-1))/q < h+1 := by
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm h q, ← ha]
    omega
  omega

namespace Erdos13UpperHalf

private theorem cancel_right_nat {x y k : Nat} (h : x*k ≤ y*k) (hk : 0 < k) : x ≤ y := by
  apply Nat.le_of_not_gt
  intro hgt
  exact (Nat.not_lt_of_ge h) (Nat.mul_lt_mul_of_pos_right hgt hk)

/-- A quotient and a stabilizer of large order cannot support a dense upper half. -/
theorem large_fiber_bound (r m a q h c s : Nat) (hr : 3 ≤ r) (hs : 0 < s)
    (half : (r+1)*m < 2*a) (a_le : a ≤ (r+1)*m) (period : a = q*h)
    (q_large : 100*r ≤ q) (h_large : 100*r ≤ h) (classes : r*c ≤ q+r-2)
    (fibers : q*(s-1) ≤ c*((r+1)*m-a+q)) :
    (r+1)*s ≤ r*m+(r+1) := by
  let n := (r+1)*m
  let t := s-1
  let l := n-a+q
  change q*t ≤ c*l at fibers
  change n < 2*a at half
  change a ≤ n at a_le
  have qpos : 0 < q := by omega
  have rpos : 0 < r := by omega
  have hc : 100*(r*c) ≤ 101*q := by omega
  have qn : 100*q ≤ n := calc
    100*q ≤ h*q := Nat.mul_le_mul_right q (by omega)
    _ = a := by rw [Nat.mul_comm, ← period]
    _ ≤ n := a_le
  have hl : 100*l ≤ 51*n := by dsimp [l]; omega
  have cross : (10000*(r*t))*q ≤ (5151*n)*q := calc
    (10000*(r*t))*q = (10000*r)*(q*t) := by ac_rfl
    _ ≤ (10000*r)*(c*l) := Nat.mul_le_mul_left _ fibers
    _ = (100*(r*c))*(100*l) := by change ((100*100)*r)*(c*l) = _; ac_rfl
    _ ≤ (101*q)*(51*n) := Nat.mul_le_mul hc hl
    _ = (5151*n)*q := by change _ = ((101*51)*n)*q; ac_rfl
  have hn := cancel_right_nat cross qpos
  have ht : 16*(r*t) ≤ 9*n := by omega
  have hratio : 3*(r+1) ≤ 4*r := by omega
  have hn' : 3*n ≤ 4*(r*m) := calc
    3*n = (3*(r+1))*m := by dsimp [n]; ac_rfl
    _ ≤ (4*r)*m := Nat.mul_le_mul_right m hratio
    _ = 4*(r*m) := by ac_rfl
  have ht' : (4*t)*r ≤ (3*m)*r := calc
    (4*t)*r = 4*(r*t) := by ac_rfl
    _ ≤ 3*(r*m) := by omega
    _ = (3*m)*r := by ac_rfl
  have scaled : 12*((r+1)*t) ≤ 12*(r*m) := calc
    12*((r+1)*t) = (3*(r+1))*(4*t) := by change (3*4)*((r+1)*t) = _; ac_rfl
    _ ≤ (4*r)*(3*m) := Nat.mul_le_mul hratio (cancel_right_nat ht' rpos)
    _ = 12*(r*m) := by change _ = (4*3)*(r*m); ac_rfl
  have tail : (r+1)*t ≤ r*m := by omega
  have s_eq : s = t+1 := by dsimp [t]; omega
  rw [s_eq, Nat.mul_add, Nat.mul_one]
  exact Nat.add_le_add_right tail _

/-- The bounded stabilizer estimate consumes only an additive constant. -/
theorem small_fiber_bound (r m a h s top : Nat) (r_ge : 3 ≤ r) (s_pos : 0 < s)
    (h_small : h < 100*r) (a_le : a ≤ r*m) (top_le : top ≤ s)
    (count : r*(s-1) ≤ a+(r-2)*h) (outside : s-top ≤ r*m-a+1) :
    (r+1)*s ≤ r*m+top+(r+1)+(r-2)*(100*r) := by
  have loss := Nat.mul_le_mul_left (r-2) (Nat.le_of_lt h_small)
  have s_eq : s = (s-1)+1 := by omega
  have restore : r*s = r*(s-1)+r := calc
    r*s = r*((s-1)+1) := congrArg (r*·) s_eq
    _ = _ := by rw [Nat.mul_add, Nat.mul_one]
  rw [Nat.add_mul, Nat.one_mul]
  omega

end Erdos13UpperHalf

namespace OMA.Erdos13Upper

open Finset

/-- Every element is compared only with elements strictly above it. -/
def Admissible (r : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b : Fin r → ℕ, (∀ i, b i ∈ S) → (∀ i, a < b i) → ¬a ∣ ∑ i, b i

private lemma adm_subset {r : ℕ} {S T : Finset ℕ} (h : Admissible r S)
    (sub : T ⊆ S) : Admissible r T :=
  fun a ha b hb hlt => h a (sub ha) b (fun i => sub (hb i)) hlt

/-- Potential used to pay once for each exceptional small modulus. -/
def moduli (r : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range (100*r)).filter (fun q => ∃ a ∈ S, q ∣ a)

private lemma moduli_drop {r a q : ℕ} {S : Finset ℕ} (ha : a ∈ S)
    (hq : q < 100*r) (hd : q ∣ a) (havoid : ∀ x ∈ S.erase a, ¬q ∣ x) :
    (moduli r (S.erase a)).card < (moduli r S).card := by
  classical
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro k hk
    obtain ⟨hb, x, hx, hdx⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hb, x, mem_of_mem_erase hx, hdx⟩
  · intro eq
    have hs : q ∈ moduli r S := mem_filter.mpr ⟨mem_range.mpr hq, a, ha, hd⟩
    rw [← eq] at hs
    obtain ⟨_, x, hx, hdx⟩ := mem_filter.mp hs
    exact havoid x hx hdx

/-- The least member is either dispensable at the cost of one modulus, or the
weighted estimate already holds for this suffix. -/
def SuffixStep (r m K : ℕ) : Prop :=
  ∀ (S : Finset ℕ), (∀ x ∈ S, (r+1)*m < 2*x ∧ x ≤ (r+1)*m) →
    Admissible r S → S.Nonempty →
    (r+1)*S.card ≤ r*m + (S.filter (r*m < ·)).card + K ∨
    ∃ a ∈ S, ∃ q < 100*r, q ∣ a ∧ ∀ x ∈ S.erase a, ¬q ∣ x

theorem descend {r m K : ℕ} (step : SuffixStep r m K) (S : Finset ℕ)
    (interval : ∀ x ∈ S, (r+1)*m < 2*x ∧ x ≤ (r+1)*m)
    (adm : Admissible r S) :
    (r+1)*S.card ≤ r*m + (S.filter (r*m < ·)).card + K + (r+1)*(moduli r S).card := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hn : S.Nonempty
  · rcases step S interval adm hn with good | ⟨a, ha, q, hq, hd, hex⟩
    · omega
    · have sub := Finset.erase_subset a S
      have recur := ih (S.erase a) (Finset.erase_ssubset ha)
        (fun x hx => interval x (sub hx)) (adm_subset adm sub)
      have drop := moduli_drop ha hq hd hex
      have paid := Nat.mul_le_mul_left (r+1) (Nat.succ_le_of_lt drop)
      have top_bound : ((S.erase a).filter (r*m < ·)).card ≤ (S.filter (r*m < ·)).card :=
        Finset.card_le_card (fun x hx => mem_filter.mpr
          ⟨sub (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
      have sc : S.card = (S.erase a).card + 1 := (Finset.card_erase_add_one ha).symm
      rw [sc, Nat.mul_add, Nat.mul_one]
      rw [Nat.mul_succ] at paid
      omega
  · have h : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp [h]

theorem upper_of_step {r : ℕ} (K : ℕ)
    (steps : ∀ m, SuffixStep r m K) :
    ∃ C : ℕ, ∀ (m : ℕ) (A : Finset ℕ), A ⊆ Icc 1 ((r+1)*m) → Admissible r A →
      (r+1)*(A.filter (fun x => (r+1)*m < 2*x)).card ≤
        r*m + (Ioc (r*m) ((r+1)*m) ∩ A).card + C := by
  classical
  refine ⟨K+(r+1)*(100*r), ?_⟩
  intro m A sub adm
  let S := A.filter (fun x => (r+1)*m < 2*x)
  have small : (moduli r S).card ≤ 100*r := by
    unfold moduli
    simpa only [Finset.card_range] using Finset.card_le_card (Finset.filter_subset _ (range (100*r)))
  have bound := descend (steps m) S
    (fun x hx => ⟨(mem_filter.mp hx).2, (mem_Icc.mp (sub (mem_filter.mp hx).1)).2⟩)
    (adm_subset adm (Finset.filter_subset _ _))
  have top : (S.filter (r*m < ·)).card ≤ (Ioc (r*m) ((r+1)*m) ∩ A).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hs, above⟩ := mem_filter.mp hx
    have ha := (mem_filter.mp hs).1
    exact mem_inter.mpr ⟨mem_Ioc.mpr ⟨above, (mem_Icc.mp (sub ha)).2⟩, ha⟩
  have budget := Nat.mul_le_mul_left (r+1) small
  change (r+1)*S.card ≤ _
  omega

end OMA.Erdos13Upper

open Finset

namespace OMA.Erdos13Upper

/-- Convert a Kneser residue obstruction at the least point to a one-step estimate. -/
theorem suffix_of_residue (r m : ℕ) (r_ge : 3 ≤ r)
    (obstruct : ∀ (a : ℕ) (T : Finset ℕ), 0 < a → T.Nonempty →
      (∀ b : Fin r → ℕ, (∀ i, b i ∈ T) → ¬ a ∣ ∑ i, b i) →
      ∃ q h : ℕ, 0 < q ∧ 0 < h ∧ a = q*h ∧
        (∀ x ∈ T, ¬ q ∣ x) ∧ r*(T.image (fun x => x%q)).card ≤ q+r-2) :
    SuffixStep r m ((r+1)+(r-2)*(100*r)) := by
  classical
  intro S interval adm ne
  let a := S.min' ne
  have ha : a ∈ S := S.min'_mem ne
  have least : ∀ x ∈ S, a ≤ x := fun x hx => S.min'_le x hx
  obtain ⟨half, a_le⟩ := interval a ha
  have a_pos : 0 < a := by omega
  let T := S.erase a
  have t_card : T.card = S.card - 1 := Finset.card_erase_of_mem ha
  by_cases tne : T.Nonempty
  · have t_interval : T ⊆ Ioc a ((r+1)*m) := by
      intro x hx
      obtain ⟨hne, hs⟩ := mem_erase.mp hx
      exact mem_Ioc.mpr ⟨lt_of_le_of_ne (least x hs) (Ne.symm hne), (interval x hs).2⟩
    obtain ⟨q, h, qpos, _, period, avoids, classes⟩ := obstruct a T a_pos tne (by
      intro b hb
      apply adm a ha b
      · exact fun i => mem_of_mem_erase (hb i)
      · exact fun i => (mem_Ioc.mp (t_interval (hb i))).1)
    by_cases qsmall : q < 100*r
    · exact Or.inr ⟨a, ha, q, qsmall, ⟨h, period⟩, avoids⟩
    left
    have spos := Finset.card_pos.mpr ne
    by_cases tops : r*m < a
    · have all : ∀ x ∈ S, r*m < x := fun x hx => lt_of_lt_of_le tops (least x hx)
      have same : S.filter (r*m < ·) = S := Finset.filter_true_of_mem all
      have sub : S ⊆ Ioc (r*m) ((r+1)*m) := by
        intro x hx; exact mem_Ioc.mpr ⟨all x hx, (interval x hx).2⟩
      have card := Finset.card_le_card sub
      rw [Nat.card_Ioc, Nat.add_mul, Nat.one_mul] at card
      have bound := Nat.mul_le_mul_left r (show S.card ≤ m by omega)
      rw [same, Nat.add_mul, Nat.one_mul]
      omega
    by_cases hsmall : h < 100*r
    · have small := card_le_residue_mul_h T qpos t_interval half period
      have count : r*(S.card-1) ≤ a+(r-2)*h := calc
        _ = r*T.card := by rw [t_card]
        _ ≤ r*((T.image (fun x => x%q)).card*h) := Nat.mul_le_mul_left r small
        _ = (r*(T.image (fun x => x%q)).card)*h := by ac_rfl
        _ ≤ (q+r-2)*h := Nat.mul_le_mul_right h classes
        _ = _ := by rw [show q+r-2=q+(r-2) by omega, Nat.add_mul, ← period]
      have split := S.card_filter_add_card_filter_not (r*m < ·)
      have sub : S.filter (fun x => ¬r*m < x) ⊆ Icc a (r*m) := by
        intro x hx
        obtain ⟨hs, low⟩ := mem_filter.mp hx
        exact mem_Icc.mpr ⟨least x hs, Nat.le_of_not_gt low⟩
      have low := Finset.card_le_card sub
      rw [Nat.card_Icc] at low
      have bound := Erdos13UpperHalf.small_fiber_bound r m a h S.card
        (S.filter (r*m < ·)).card r_ge spos hsmall (by omega)
        (Finset.card_le_card (Finset.filter_subset _ _)) count (by omega)
      omega
    · have fibers := mul_card_le_residue_span T qpos t_interval
      rw [t_card] at fibers
      have bound := Erdos13UpperHalf.large_fiber_bound r m a q h
        (T.image (fun x => x%q)).card S.card r_ge spos half a_le period
        (by omega) (by omega) classes fibers
      omega
  · left
    have t_empty := Finset.not_nonempty_iff_eq_empty.mp tne
    rw [t_empty, Finset.card_empty] at t_card
    have spos := Finset.card_pos.mpr ne
    rw [show S.card = 1 by omega, Nat.mul_one]
    omega

end OMA.Erdos13Upper

open scoped Pointwise

/-- The upper-half estimate of the general Erdős 13 reduction. -/
theorem OMA.solution : OMA.R_Erdos13_erdos_13_variants_general_R2_H4_R1.H1 := by
  classical
  intro r hr _
  apply OMA.Erdos13Upper.upper_of_step ((r+1)+(r-2)*(100*r))
  intro m
  apply OMA.Erdos13Upper.suffix_of_residue r m hr
  intro a T ha hn free
  letI : NeZero a := ⟨Nat.ne_of_gt ha⟩
  let D := T.image (fun x : ℕ => (x : ZMod a))
  have hz : 0 ∉ r • D := OMA.avoidZeroMod T free
  have bound := OMA.rfoldQuotientCardOfGrowth D r (hn.image _) hz (@OMA.aperiodicTwoSetGrowth)
  let H := AddAction.stabilizer (ZMod a) ((r • D : Finset (ZMod a)) : Set (ZMod a))
  exact OMA.Erdos13Upper.naturalIndex H T r bound.1 bound.2
