import OMAStatements.S_mo_428995
import Mathlib

namespace OMA.P_mo_428995
open OMA.S_mo_428995

open Classical in
lemma pt {P G : Type} [Fintype P] [Fintype G] [AddCommGroup G] (i : P → G) :
    misses i = 1 - classFraction i := by
  unfold misses classFraction
  set H := doubles G
  set S : Finset (G ⧸ H) := Finset.univ.image (fun p => QuotientAddGroup.mk' H (i p)) with hS
  have key : ∀ t : G, (∃ (p : P) (d : G), i p = 2 • d + t) ↔
      (QuotientAddGroup.mk t : G ⧸ H) ∈ S := by
    intro t
    simp only [hS, Finset.mem_image, Finset.mem_univ, true_and, QuotientAddGroup.mk'_apply]
    constructor
    · rintro ⟨p, d, hp⟩
      refine ⟨p, ?_⟩
      rw [QuotientAddGroup.eq]
      refine ⟨-d, ?_⟩
      simp only [AddMonoidHom.smul_apply, AddMonoidHom.id_apply, hp]
      abel
    · rintro ⟨p, hp⟩
      rw [QuotientAddGroup.eq] at hp
      obtain ⟨d, hd⟩ := hp
      simp only [AddMonoidHom.smul_apply, AddMonoidHom.id_apply] at hd
      refine ⟨p, -d, ?_⟩
      rw [smul_neg, hd]
      abel
  simp only [key]
  rw [Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _),
    Finset.card_univ]
  have hA : (Finset.univ.filter (fun t : G => (QuotientAddGroup.mk t : G ⧸ H) ∈ S)).card =
      Nat.card H * S.card := by
    have := Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet H (S : Set (G ⧸ H)))
    have e1 : Nat.card ((S : Set (G ⧸ H))) = S.card := by simp
    have e2 : Nat.card (QuotientAddGroup.mk ⁻¹' (S : Set (G ⧸ H))) =
        (Finset.univ.filter (fun t : G => (QuotientAddGroup.mk t : G ⧸ H) ∈ S)).card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]
      congr 1
      ext t
      simp
    rw [Nat.card_prod, e1, e2] at this
    exact this
  have hG := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hG
  rw [hA]
  have hHpos : 0 < Nat.card H := Nat.card_pos
  have hQpos : 0 < Fintype.card (G ⧸ H) := Fintype.card_pos
  have hle : Nat.card H * S.card ≤ Fintype.card G := by
    rw [← hA]; exact Finset.card_le_univ _
  rw [Nat.cast_sub hle, hG]
  push_cast
  have h1 : (Nat.card H : ℚ) ≠ 0 := by exact_mod_cast hHpos.ne'
  have h2 : (Fintype.card (G ⧸ H) : ℚ) ≠ 0 := by exact_mod_cast hQpos.ne'
  field_simp
  ring

end OMA.P_mo_428995

open OMA.S_mo_428995 OMA.P_mo_428995 in
theorem OMA.solution : type_of% @OMA.S_mo_428995.main := by
  intro F _ _ n _ _ _ J _ _ i _
  classical
  rw [Finset.sum_congr rfl (fun f _ => pt (i f))]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hN : (Fintype.card (Family F n) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  field_simp
