import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Theorem 9.1 of Bender and Glauberman, for a minimal simple group of odd order, from Theorem 5.7 and Section 8.

Source of most lemmas: https://github.com/yawara/odd-order at commit 20a6fccbb63c0b138acda9f7fafd798c42f9441b.
Copyright (c) 2026 Yawara Ishida. Released under the Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Changes: only the needed declarations are kept, comments are removed, long internal names are shortened,
and the files are joined into one. New short proofs replace the solvable cases of the two-dimensional
representation theorem and of the Baer-Suzuki theorem. The bridge from the hypotheses is new.
-/
-- Credit: @bigdegenenergy

namespace OddOrder
end OddOrder
namespace OddOrder.BG
end OddOrder.BG
namespace OddOrder.BG.AppA
end OddOrder.BG.AppA
namespace OddOrder.BG.AppB
end OddOrder.BG.AppB
namespace OddOrder.BG.Ch1.S01
end OddOrder.BG.Ch1.S01
namespace OddOrder.BG.Ch1.S02
end OddOrder.BG.Ch1.S02
namespace OddOrder.BG.Ch1_Preliminary
end OddOrder.BG.Ch1_Preliminary
namespace OddOrder.BG.Ch2.S08
end OddOrder.BG.Ch2.S08
namespace OddOrder.BG.Ch2.S09
end OddOrder.BG.Ch2.S09
namespace OddOrder.GroupTheory
end OddOrder.GroupTheory
namespace OddOrder.GroupTheory.RepresentationTheory
end OddOrder.GroupTheory.RepresentationTheory
namespace OddOrder.Isaacs
end OddOrder.Isaacs
namespace OddOrder.Isaacs.Ch01
end OddOrder.Isaacs.Ch01
namespace OddOrder.Isaacs.Ch02
end OddOrder.Isaacs.Ch02
namespace OddOrder.Isaacs.Ch03
end OddOrder.Isaacs.Ch03
namespace OddOrder.Isaacs.Ch04
end OddOrder.Isaacs.Ch04
namespace OddOrder.Isaacs.Ch06
end OddOrder.Isaacs.Ch06
namespace OddOrder.RepresentationTheory
end OddOrder.RepresentationTheory
section
namespace OddOrder.GroupTheory
variable {G : Type*} [Group G]
def maximalSubgroups (G : Type*) [Group G] : Set (Subgroup G) :=
  {M | IsCoatom M}
def IsUniquelyMaximal (H : Subgroup G) : Prop :=
  H < ⊤ ∧ ∃! M : Subgroup G, IsCoatom M ∧ H ≤ M
@[simp]
theorem zm174 {M : Subgroup G} : M ∈ maximalSubgroups G ↔ IsCoatom M :=
  Iff.rfl
theorem ze57 [Finite (Subgroup G)] {H M : Subgroup G}
    (w : Subgroup G → ℕ)
    (hne : ∃ K : Subgroup G, K ∈ maximalSubgroups G ∧ H ≤ K ∧ K ≠ M) :
    ∃ K : Subgroup G,
      K ∈ maximalSubgroups G ∧ H ≤ K ∧ K ≠ M ∧
        ∀ L : Subgroup G, L ∈ maximalSubgroups G → H ≤ L → L ≠ M → w L ≤ w K := by
  classical
  let := Fintype.ofFinite (Subgroup G)
  let family : Finset (Subgroup G) :=
    Finset.univ.filter (fun K => K ∈ maximalSubgroups G ∧ H ≤ K ∧ K ≠ M)
  have hfamily_ne : family.Nonempty := by
    rcases hne with ⟨K, hK, hHK, hKM⟩
    exact ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ K, hK, hHK, hKM⟩⟩
  obtain ⟨K, hK_mem, hK_max⟩ := family.exists_max_image w hfamily_ne
  obtain ⟨_, hK, hHK, hKM⟩ := Finset.mem_filter.mp hK_mem
  refine ⟨K, hK, hHK, hKM, ?_⟩
  intro L hL hHL hLM
  exact hK_max L (Finset.mem_filter.mpr ⟨Finset.mem_univ L, hL, hHL, hLM⟩)
namespace IsUniquelyMaximal
theorem existsUnique {H : Subgroup G} (h : IsUniquelyMaximal H) :
    ∃! M : Subgroup G, IsCoatom M ∧ H ≤ M :=
  h.2
noncomputable def uniqueMaximalSubgroup {H : Subgroup G} (h : IsUniquelyMaximal H) :
    Subgroup G :=
  Classical.choose h.existsUnique
theorem of_unique_maximal {H M : Subgroup G}
    (hH : H < ⊤) (hM : M ∈ maximalSubgroups G) (hHM : H ≤ M)
    (huniq : ∀ N : Subgroup G, N ∈ maximalSubgroups G → H ≤ N → N = M) :
    IsUniquelyMaximal H := by
  refine ⟨hH, ⟨M, ⟨hM, hHM⟩, ?_⟩⟩
  intro N hN
  exact huniq N hN.1 hN.2
theorem ze26 {H M : Subgroup G}
    (h : IsUniquelyMaximal H) (hM : IsCoatom M) (hHM : H ≤ M) :
    M = h.uniqueMaximalSubgroup :=
  (Classical.choose_spec h.existsUnique).2 M ⟨hM, hHM⟩
theorem ze175 {H M N : Subgroup G} (h : IsUniquelyMaximal H)
    (hM : IsCoatom M) (hHM : H ≤ M) (hN : IsCoatom N) (hHN : H ≤ N) :
    M = N :=
  (h.ze26 hM hHM).trans
    (h.ze26 hN hHN).symm
end IsUniquelyMaximal
theorem ze6 {H M : Subgroup G}
    (hHproper : H < ⊤) (hM : M ∈ maximalSubgroups G) (hHM : H ≤ M)
    (hnot : ¬ IsUniquelyMaximal H) :
    ∃ K : Subgroup G, K ∈ maximalSubgroups G ∧ H ≤ K ∧ K ≠ M := by
  by_contra hnone
  apply hnot
  refine IsUniquelyMaximal.of_unique_maximal hHproper hM hHM ?_
  intro K hK hHK
  by_contra hKM
  exact hnone ⟨K, hK, hHK, hKM⟩
theorem ze4
    [Finite (Subgroup G)] {H M : Subgroup G} (w : Subgroup G → ℕ)
    (hHproper : H < ⊤) (hM : M ∈ maximalSubgroups G) (hHM : H ≤ M)
    (hnot : ¬ IsUniquelyMaximal H) :
    ∃ K : Subgroup G,
      K ∈ maximalSubgroups G ∧ H ≤ K ∧ K ≠ M ∧
        ∀ L : Subgroup G, L ∈ maximalSubgroups G → H ≤ L → L ≠ M → w L ≤ w K :=
  ze57 w
    (ze6 hHproper hM hHM hnot)
end OddOrder.GroupTheory
end
section
namespace OddOrder.BG
structure IsMinimalSimpleOdd (G : Type*) [Group G] [Finite G] : Prop where
  odd : Odd (Nat.card G)
  simple : IsSimpleGroup G
  notSolvable : ¬ Group.IsSolvable G
  properSolvable : ∀ M : Subgroup G, M < ⊤ → Group.IsSolvable M
namespace IsMinimalSimpleOdd
variable {G : Type*} [Group G] [Finite G]
theorem zi176 (hG : IsMinimalSimpleOdd G) (M : Subgroup G) (hM : M < ⊤) :
    Group.IsSolvable M :=
  hG.properSolvable M hM
theorem zi159 (hG : IsMinimalSimpleOdd G) {M : Subgroup G} (hM : IsCoatom M) :
    Group.IsSolvable M :=
  hG.zi176 M hM.lt_top
theorem zi67 (hG : IsMinimalSimpleOdd G) {M : Subgroup G}
    (hM : M ∈ OddOrder.GroupTheory.maximalSubgroups G) :
    Group.IsSolvable M :=
  hG.zi159 (OddOrder.GroupTheory.zm174.mp hM)
end IsMinimalSimpleOdd
end OddOrder.BG
end
section
namespace Subgroup
variable {G : Type*} [Group G]
open scoped Pointwise
theorem zc46 (H K : Subgroup G) :
    Nat.card (↑H * ↑K : Set G) * Nat.card ↥(H ⊓ K) = Nat.card H * Nat.card K := by
  classical
  rw [card_mul_eq_card_subgroup_mul_card_quotient K (↑H : Set G)]
  set img := (↑H : Set G).image (QuotientGroup.mk : G → G ⧸ K) with himg
  let f : H → ↥img := fun h => ⟨QuotientGroup.mk h.val, h.val, h.property, rfl⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨_, h, hh, rfl⟩
    exact ⟨⟨h, hh⟩, rfl⟩
  have hsetoid_rel :
      ∀ h₁ h₂ : H,
        (QuotientGroup.leftRel (K.subgroupOf H)) h₁ h₂ ↔ (Setoid.ker f) h₁ h₂ := by
    intro h₁ h₂
    rw [QuotientGroup.leftRel_apply, mem_subgroupOf, Setoid.ker_def]
    constructor
    · intro hrel
      apply Subtype.ext
      change QuotientGroup.mk h₁.val = QuotientGroup.mk h₂.val
      rw [QuotientGroup.eq]
      exact hrel
    · intro hrel
      have : QuotientGroup.mk h₁.val = (QuotientGroup.mk h₂.val : G ⧸ K) :=
        congrArg Subtype.val hrel
      rwa [QuotientGroup.eq] at this
  have hquot_img_card : Nat.card (H ⧸ K.subgroupOf H) = Nat.card ↥img :=
    (Nat.card_congr (Quotient.congrRight hsetoid_rel)).trans
      (Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hf_surj))
  have hH_split : Nat.card H = Nat.card (H ⧸ K.subgroupOf H) * Nat.card ↥(K.subgroupOf H) :=
    (K.subgroupOf H).card_eq_card_quotient_mul_card_subgroup
  have hKHinf : K.subgroupOf H = (H ⊓ K).subgroupOf H := by
    ext x
    simp only [mem_subgroupOf, mem_inf, and_iff_right x.property]
  have hker_card : Nat.card ↥(K.subgroupOf H) = Nat.card ↥(H ⊓ K) := by
    rw [hKHinf]
    exact Nat.card_congr (subgroupOfEquivOfLe (inf_le_left : H ⊓ K ≤ H)).toEquiv
  rw [hquot_img_card, hker_card] at hH_split
  rw [mul_assoc, ← hH_split, Nat.mul_comm]
def fixedPointsOfMulAut {A G : Type*} [Group A] [Group G] (φ : A →* MulAut G) :
    Subgroup G where
  carrier := {g | ∀ a : A, (φ a) g = g}
  one_mem' := fun a => map_one (φ a)
  mul_mem' := fun {x y} hx hy a => by rw [map_mul, hx, hy]
  inv_mem' := fun {x} hx a => by rw [map_inv, hx]
@[simp]
theorem zm151 {A G : Type*} [Group A] [Group G]
    {φ : A →* MulAut G} {g : G} :
    g ∈ fixedPointsOfMulAut φ ↔ ∀ a : A, (φ a) g = g := Iff.rfl
theorem zn33 {G : Type*} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (K : Subgroup G) :
    Nat.card ((↥K) ⧸ (N.subgroupOf K)) = Nat.card (K.map (QuotientGroup.mk' N)) := by
  let f0 : ↥K →* G ⧸ N := (QuotientGroup.mk' N).comp K.subtype
  have hker : f0.ker = N.subgroupOf K := by
    ext ⟨x, hx⟩
    simp only [f0, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hrange : f0.range = K.map (QuotientGroup.mk' N) := by
    ext y
    constructor
    · rintro ⟨⟨x, hx⟩, hxy⟩
      exact ⟨x, hx, hxy⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨⟨x, hx⟩, hxy⟩
  have hEq : Nat.card ((↥K) ⧸ f0.ker) = Nat.card ↥(f0.range) :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f0).toEquiv
  conv_lhs => rw [show N.subgroupOf K = f0.ker from hker.symm]
  conv_rhs => rw [show K.map (QuotientGroup.mk' N) = f0.range from hrange.symm]
  exact hEq
theorem zc129 {G : Type*} [Group G] [Finite G]
    {K : Subgroup G} (hK : K ≠ ⊥) :
    Nat.card (G ⧸ K) < Nat.card G := by
  have h_eq : Nat.card (G ⧸ K) * Nat.card K = Nat.card G :=
    (Subgroup.card_eq_card_quotient_mul_card_subgroup K).symm
  have hK_gt : 1 < Nat.card K := (Subgroup.one_lt_card_iff_ne_bot K).mpr hK
  have hQ_pos : 0 < Nat.card (G ⧸ K) := Nat.card_pos
  calc
    Nat.card (G ⧸ K) = Nat.card (G ⧸ K) * 1 := (mul_one _).symm
    _ < Nat.card (G ⧸ K) * Nat.card K :=
      (Nat.mul_lt_mul_left hQ_pos).mpr hK_gt
    _ = Nat.card G := h_eq
theorem zn104 {G : Type*} [Group G]
    {N H : Subgroup G} [N.Normal] (hCompl : N.IsComplement' H)
    (hCommute : ∀ n ∈ N, ∀ h ∈ H, n * h = h * n) :
    H.Normal := by
  refine ⟨fun h hh g => ?_⟩
  have hsurj : Function.Surjective (fun x : N × H => (x.1 : G) * x.2) := hCompl.surjective
  obtain ⟨⟨⟨n, hn⟩, ⟨h', hh'⟩⟩, hg⟩ := hsurj g
  simp only at hg
  rw [← hg]
  have hy_in_H : h' * h * h'⁻¹ ∈ H := H.mul_mem (H.mul_mem hh' hh) (H.inv_mem hh')
  have heq : (n * h') * h * (n * h')⁻¹ = h' * h * h'⁻¹ := by
    calc (n * h') * h * (n * h')⁻¹
        = n * (h' * h * h'⁻¹) * n⁻¹ := by group
      _ = (h' * h * h'⁻¹) * n * n⁻¹ := by
          rw [hCommute n hn (h' * h * h'⁻¹) hy_in_H]
      _ = h' * h * h'⁻¹ := by group
  rw [heq]
  exact hy_in_H
theorem zc118 {G : Type*} [Group G]
    {B C : Subgroup G} [B.Normal] (hBC : B ≤ C)
    {K_GB : Subgroup (G ⧸ B)} (hK : K_GB ≤ C.map (QuotientGroup.mk' B)) :
    K_GB.comap (QuotientGroup.mk' B) ≤ C := by
  calc K_GB.comap (QuotientGroup.mk' B)
      ≤ (C.map (QuotientGroup.mk' B)).comap (QuotientGroup.mk' B) :=
        Subgroup.comap_mono hK
    _ = B ⊔ C := QuotientGroup.comap_map_mk' B C
    _ = C := by rw [sup_comm]; exact sup_of_le_left hBC
theorem zi68
    {E A M : Subgroup G} [E.Normal] (hEM : E ≤ M) :
    M ⊓ (E ⊔ A) = E ⊔ (M ⊓ A) := by
  apply le_antisymm
  · intro x hx
    have hxM : x ∈ M := hx.1
    have hxEA : x ∈ E ⊔ A := hx.2
    obtain ⟨e, he, a, ha, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hxEA
    have ha_in_M : a ∈ M := by
      have : e⁻¹ * (e * a) ∈ M := M.mul_mem (M.inv_mem (hEM he)) hxM
      simpa [mul_assoc] using this
    exact Subgroup.mul_mem_sup he ⟨ha_in_M, ha⟩
  · refine sup_le ?_ ?_
    · intro x hx
      exact ⟨hEM hx, Subgroup.mem_sup_left hx⟩
    · intro x ⟨hxM, hxA⟩
      exact ⟨hxM, Subgroup.mem_sup_right hxA⟩
theorem ze52
    {E A M : Subgroup G} [E.Normal] (hEM : E ≤ M) (hMle : M ≤ E ⊔ A) :
    M = E ⊔ (M ⊓ A) := by
  rw [← zi68 hEM]
  exact (inf_eq_left.mpr hMle).symm
end Subgroup
end
section
namespace OddOrder.Isaacs.Ch01
open scoped IsMulCommutative
section
open scoped Pointwise
variable {G : Type*} [Group G]
theorem IsPGroup.zn105 {P : Type*} [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P)
    {N : Subgroup P} [N.Normal] (hN : Nontrivial N) :
    Nontrivial ((N ⊓ Subgroup.center P : Subgroup P)) := by
  have hCA : IsPGroup p (ConjAct P) := hP.of_equiv ConjAct.toConjAct
  have hpN : p ∣ Nat.card N := by
    obtain ⟨n, hn0, hn⟩ := (hP.to_subgroup N).nontrivial_iff_card.mp hN
    exact hn.symm ▸ dvd_pow_self _ hn0.ne'
  have h1 : (1 : N) ∈ MulAction.fixedPoints (ConjAct P) N := by
    intro g
    apply Subtype.ext
    change (g : ConjAct P) • ((1 : N) : P) = ((1 : N) : P)
    rw [ConjAct.smul_def]
    simp
  obtain ⟨g, hgFix, hg1⟩ :=
    hCA.exists_fixed_point_of_prime_dvd_card_of_fixed_point (α := N) hpN h1
  have hg_center : (g : P) ∈ Subgroup.center P := by
    rw [Subgroup.mem_center_iff]
    intro h
    have heq : ConjAct.toConjAct h • g = g := hgFix _
    have hcoe : (((ConjAct.toConjAct h) • g : N) : P) = (g : P) := by rw [heq]
    rw [ConjAct.Subgroup.val_conj_smul, ConjAct.toConjAct_smul_eq_mulAut_conj,
      MulAut.conj_apply] at hcoe
    rw [mul_inv_eq_iff_eq_mul] at hcoe
    exact hcoe
  refine ⟨⟨1, ⟨((g : N) : P), Subgroup.mem_inf.mpr ⟨g.2, hg_center⟩⟩, ?_⟩⟩
  intro heq
  apply hg1
  apply Subtype.ext
  have := congrArg (fun x : (N ⊓ Subgroup.center P : Subgroup P) => (x : P)) heq
  simpa using this
theorem IsPGroup.ze106 {P : Type*} [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P)
    {N M : Subgroup P} [N.Normal] [M.Normal] (hNM : N < M) :
    ∃ L : Subgroup P, L.Normal ∧ N < L ∧ L ≤ M ∧ N.relIndex L = p := by
  have hQuot_pgroup : IsPGroup p (P ⧸ N) := hP.to_quotient N
  let M' : Subgroup (P ⧸ N) := M.map (QuotientGroup.mk' N)
  have : M'.Normal := inferInstance
  have hM'_nontriv : Nontrivial M' := by
    rw [Subgroup.nontrivial_iff_ne_bot]
    intro hbot
    obtain ⟨m, hmM, hmN⟩ := SetLike.exists_of_lt hNM
    apply hmN
    have hm_in : QuotientGroup.mk' N m ∈ M' := Subgroup.mem_map.mpr ⟨m, hmM, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hm_in
    exact (QuotientGroup.eq_one_iff m).mp hm_in
  have : Finite (P ⧸ N) := Quotient.finite _
  have hinf_nontriv : Nontrivial ((M' ⊓ Subgroup.center (P ⧸ N) : Subgroup (P ⧸ N))) :=
    IsPGroup.zn105 hQuot_pgroup hM'_nontriv
  have h_subgroup_pgroup : IsPGroup p (↥(M' ⊓ Subgroup.center (P ⧸ N))) :=
    hQuot_pgroup.to_subgroup _
  obtain ⟨k, hk0, hk_card⟩ := h_subgroup_pgroup.nontrivial_iff_card.mp hinf_nontriv
  have hp_dvd_inf : p ∣ Nat.card (↥(M' ⊓ Subgroup.center (P ⧸ N))) := by
    rw [hk_card]; exact dvd_pow_self _ hk0.ne'
  obtain ⟨ysub, hy_ord⟩ := exists_prime_orderOf_dvd_card' p hp_dvd_inf
  set y : P ⧸ N := (ysub : P ⧸ N)
  have hy_M : y ∈ M' := (Subgroup.mem_inf.mp ysub.2).1
  have hy_Z : y ∈ Subgroup.center (P ⧸ N) := (Subgroup.mem_inf.mp ysub.2).2
  have hy_order : orderOf y = p := by
    rw [show y = ((ysub : ↥(M' ⊓ Subgroup.center (P ⧸ N))) : P ⧸ N) from rfl]
    exact (orderOf_injective ((M' ⊓ Subgroup.center (P ⧸ N)).subtype)
      Subtype.coe_injective ysub).trans hy_ord
  have hzpowers_le_center : Subgroup.zpowers y ≤ Subgroup.center (P ⧸ N) :=
    Subgroup.zpowers_le.mpr hy_Z
  have hzpowers_normal : (Subgroup.zpowers y).Normal := by
    refine ⟨fun n hn g => ?_⟩
    have hn_center := hzpowers_le_center hn
    rw [Subgroup.mem_center_iff] at hn_center
    have hgn : g * n = n * g := hn_center g
    have : g * n * g⁻¹ = n := by rw [hgn, mul_inv_cancel_right]
    rw [this]; exact hn
  have hzpowers_le_M' : Subgroup.zpowers y ≤ M' := Subgroup.zpowers_le.mpr hy_M
  set L : Subgroup P := (Subgroup.zpowers y).comap (QuotientGroup.mk' N) with hL_def
  refine ⟨L, inferInstance, ?_, ?_, ?_⟩
  ·
    refine lt_of_le_of_ne ?_ ?_
    · intro x hx
      rw [hL_def, Subgroup.mem_comap, QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff x).mpr hx]
      exact (Subgroup.zpowers y).one_mem
    · intro heq
      have hy_eq_one : y = 1 := by
        obtain ⟨pbar, hpbar⟩ := QuotientGroup.mk'_surjective N y
        have hpbar_L : pbar ∈ L := by
          rw [hL_def, Subgroup.mem_comap, hpbar]; exact Subgroup.mem_zpowers y
        rw [← heq] at hpbar_L
        rw [← hpbar]; exact (QuotientGroup.eq_one_iff pbar).mpr hpbar_L
      have hOrder1 : orderOf (1 : P ⧸ N) = p := hy_eq_one ▸ hy_order
      rw [orderOf_one] at hOrder1
      exact (Fact.out (p := p.Prime)).one_lt.ne hOrder1
  ·
    intro x hx
    simp only [hL_def, Subgroup.mem_comap, QuotientGroup.mk'_apply] at hx
    have hx_M' : QuotientGroup.mk x ∈ M' := hzpowers_le_M' hx
    obtain ⟨m, hmM, hmEq⟩ := Subgroup.mem_map.mp hx_M'
    have hmx : (QuotientGroup.mk m : P ⧸ N) = QuotientGroup.mk x := by
      have := hmEq; simp only [QuotientGroup.mk'_apply] at this; exact this
    have hinN : m⁻¹ * x ∈ N := QuotientGroup.eq.mp hmx
    have hmix_M : m⁻¹ * x ∈ M := hNM.le hinN
    have hxeq : x = m * (m⁻¹ * x) := by group
    rw [hxeq]; exact M.mul_mem hmM hmix_M
  ·
    have hN_le_L : N ≤ L := by
      intro x hx
      rw [hL_def, Subgroup.mem_comap, QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff x).mpr hx]
      exact (Subgroup.zpowers y).one_mem
    have hLidx : L.index = (Subgroup.zpowers y).index :=
      Subgroup.index_comap_of_surjective (Subgroup.zpowers y) (QuotientGroup.mk'_surjective N)
    have hLag1 : Nat.card (Subgroup.zpowers y) * (Subgroup.zpowers y).index = Nat.card (P ⧸ N) :=
      (Subgroup.zpowers y).card_mul_index
    have hzy_card : Nat.card (Subgroup.zpowers y) = p := by rw [Nat.card_zpowers, hy_order]
    have hLag2 : N.relIndex L * L.index = N.index := Subgroup.relIndex_mul_index hN_le_L
    have hN_index : N.index = Nat.card (P ⧸ N) := rfl
    have h_N_eq : N.index = p * L.index := by rw [hN_index, ← hLag1, hzy_card, hLidx]
    have h_eq : N.relIndex L * L.index = p * L.index := by rw [hLag2, h_N_eq]
    have : Finite (P ⧸ L) := Quotient.finite _
    have hL_index_ne_zero : L.index ≠ 0 := Nat.card_pos.ne'
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hL_index_ne_zero) h_eq
def opCore (p : ℕ) (G : Type*) [Group G] : Subgroup G :=
  ⨅ P : Sylow p G, (P : Subgroup G)
@[simp]
theorem mem_opCore {p : ℕ} {x : G} :
    x ∈ opCore p G ↔ ∀ P : Sylow p G, x ∈ (P : Subgroup G) := by
  simp [opCore, Subgroup.mem_iInf]
theorem opCore_le {p : ℕ} (P : Sylow p G) : opCore p G ≤ (P : Subgroup G) :=
  iInf_le _ P
theorem opCore_isPGroup (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] :
    IsPGroup p (opCore p G) := by
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  exact P.2.of_injective (Subgroup.inclusion (opCore_le P))
    (Subgroup.inclusion_injective _)
instance opCore.normal (p : ℕ) (G : Type*) [Group G] : (opCore p G).Normal := by
  apply Subgroup.Normal.of_conjugate_fixed
  intro g
  ext x
  simp only [mem_opCore, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def]
  constructor
  · intro h P
    have hQ : (MulAut.conj g)⁻¹ x ∈ (↑(g⁻¹ • P) : Subgroup G) := h (g⁻¹ • P)
    rw [Sylow.coe_subgroup_smul, ← map_inv,
        Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hQ
    simp only [map_inv, inv_inv, MulAut.smul_def] at hQ
    rwa [MulAut.apply_inv_self] at hQ
  · intro h P
    have hQ : x ∈ (↑(g • P) : Subgroup G) := h (g • P)
    rw [Sylow.coe_subgroup_smul,
        Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hQ
    exact hQ
instance opCore.characteristic (p : ℕ) (G : Type*) [Group G] :
    (opCore p G).Characteristic := by
  rw [Subgroup.characteristic_iff_le_comap]
  intro φ x hx
  rw [Subgroup.mem_comap, mem_opCore]
  rw [mem_opCore] at hx
  intro Q
  have hinj : Function.Injective (φ.toMonoidHom : G →* G) := φ.injective
  have hrange : (Q : Subgroup G) ≤ (φ.toMonoidHom : G →* G).range := by
    rw [MonoidHom.range_eq_top.mpr φ.surjective]; exact le_top
  have hxQ' := hx (Q.comapOfInjective (φ.toMonoidHom : G →* G) hinj hrange)
  rwa [Sylow.coe_comapOfInjective, Subgroup.mem_comap] at hxQ'
theorem zn152 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    [Finite (Sylow p G)]
    {N : Subgroup G} [N.Normal] (hN : IsPGroup p N) :
    N ≤ opCore p G := by
  rw [opCore, le_iInf_iff]
  intro P
  obtain ⟨Q, hNQ⟩ := hN.exists_le_sylow
  obtain ⟨g, hgQ⟩ := MulAction.exists_smul_eq G Q P
  calc (N : Subgroup G)
      = MulAut.conj g • N := (Subgroup.Normal.conj_smul_eq_self g N).symm
    _ ≤ MulAut.conj g • (Q : Subgroup G) :=
        Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hNQ
    _ = ↑(g • Q) := Sylow.coe_subgroup_smul.symm
    _ = ↑P := by rw [hgQ]
theorem zi58 [Finite G] :
    Group.IsNilpotent G ↔
      ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), (↑P : Subgroup G).Normal :=
  Group.isNilpotent_of_finite_tfae.out 0 3
theorem Sylow.zn166 [Finite G] [Group.IsNilpotent G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) : (↑P : Subgroup G).Normal :=
  zi58.mp ‹_› p P
def fitting (G : Type*) [Group G] : Subgroup G :=
  ⨆ p : Nat.Primes, opCore (p : ℕ) G
theorem opCore_le_fitting (p : Nat.Primes) (G : Type*) [Group G] :
    opCore (p : ℕ) G ≤ fitting G :=
  le_iSup (fun q : Nat.Primes => opCore (q : ℕ) G) p
instance fitting.normal (G : Type*) [Group G] : (fitting G).Normal := by
  refine ⟨fun n hn g => ?_⟩
  refine Subgroup.iSup_induction _ (C := fun x => g * x * g⁻¹ ∈ fitting G) hn
    ?mem ?one ?mul
  case mem =>
    intro p x hx
    exact (opCore_le_fitting p G) ((opCore.normal (p : ℕ) G).conj_mem x hx g)
  case one =>
    simp
  case mul =>
    intro x y hx hy
    have heq : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
    rw [heq]
    exact (fitting G).mul_mem hx hy
theorem zi41
    (N : Type*) [Group N] [Finite N] [Group.IsNilpotent N] :
    ⨆ p : (Nat.card N).primeFactors,
        ((default : Sylow (p : ℕ) N) : Subgroup N) = ⊤ := by
  classical
  have hnormal : ∀ {p : ℕ} [Fact p.Prime] (P : Sylow p N), P.Normal := fun P =>
    Sylow.zn166 P
  have _ := Fintype.ofFinite N
  set ps := (Nat.card N).primeFactors with hps
  let P : ∀ p, Sylow p N := default
  have hPfin : ∀ p, Fintype (P p) := fun p ↦ Fintype.ofFinite (P p)
  have hcomm : Pairwise fun p₁ p₂ : ps =>
      ∀ x y : N, x ∈ (P p₁ : Subgroup N) → y ∈ (P p₂ : Subgroup N) → Commute x y := by
    rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hne
    have hp₁' := Fact.mk (Nat.prime_of_mem_primeFactors hp₁)
    have hp₂' := Fact.mk (Nat.prime_of_mem_primeFactors hp₂)
    have hne' : p₁ ≠ p₂ := by simpa using hne
    apply Subgroup.commute_of_normal_of_disjoint _ _ (hnormal (P p₁)) (hnormal (P p₂))
    exact IsPGroup.disjoint_of_ne p₁ p₂ hne' _ _ (P p₁).isPGroup' (P p₂).isPGroup'
  set f := Subgroup.noncommPiCoprod (G := N) (H := fun p : ps => (P p : Subgroup N)) hcomm
    with hf
  have hinj : Function.Injective f := by
    apply Subgroup.injective_noncommPiCoprod_of_iSupIndep
    apply Subgroup.independent_of_coprime_order hcomm
    rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hne
    have hp₁' := Fact.mk (Nat.prime_of_mem_primeFactors hp₁)
    have hp₂' := Fact.mk (Nat.prime_of_mem_primeFactors hp₂)
    have hne' : p₁ ≠ p₂ := by simpa using hne
    simp only [← Nat.card_eq_fintype_card]
    exact IsPGroup.coprime_card_of_ne p₁ p₂ hne' _ _ (P p₁).isPGroup' (P p₂).isPGroup'
  have hcard : Fintype.card (∀ p : ps, P p) = Fintype.card N := by
    simp only [← Nat.card_eq_fintype_card]
    calc Nat.card (∀ p : ps, P p)
        = ∏ p : ps, Nat.card (P p) := Nat.card_pi
      _ = ∏ p : ps, p.1 ^ (Nat.card N).factorization p.1 := by
          refine Finset.prod_congr rfl ?_
          rintro ⟨p, hp⟩ _
          exact @Sylow.card_eq_multiplicity _ _ _ p
            ⟨Nat.prime_of_mem_primeFactors hp⟩ (P p)
      _ = ∏ p ∈ ps, p ^ (Nat.card N).factorization p :=
          Finset.prod_finset_coe (fun p => p ^ (Nat.card N).factorization p) _
      _ = (Nat.card N).factorization.prod (· ^ ·) := rfl
      _ = Nat.card N := Nat.prod_factorization_pow_eq_self Nat.card_pos.ne'
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩
  have hrange : f.range = (⊤ : Subgroup N) :=
    MonoidHom.range_eq_top.mpr hbij.surjective
  have hrange' : f.range = ⨆ p : ps, (P p : Subgroup N) :=
    Subgroup.noncommPiCoprod_range
  rw [hrange'] at hrange
  exact hrange
theorem zn119 [Finite G] {N : Subgroup G} [N.Normal]
    [Group.IsNilpotent N] : N ≤ fitting G := by
  have hsup : (⊤ : Subgroup N).map N.subtype = N := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  rw [← hsup, ← zi41 N, Subgroup.map_iSup]
  refine iSup_le ?_
  rintro ⟨p, hp⟩
  have hp' : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hPN : (default : Sylow p N).Normal := Sylow.zn166 _
  have : ((default : Sylow p N) : Subgroup N).Characteristic :=
    Sylow.characteristic_of_normal _ hPN
  have : (((default : Sylow p N) : Subgroup N).map N.subtype).Normal :=
    inferInstance
  have hpGroup : IsPGroup p (((default : Sylow p N) : Subgroup N).map N.subtype) :=
    (default : Sylow p N).2.map N.subtype
  calc ((default : Sylow p N) : Subgroup N).map N.subtype
      ≤ opCore p G := zn152 hpGroup
    _ ≤ fitting G := opCore_le_fitting ⟨p, hp'.out⟩ G
theorem zo47 [Finite G]
    {p : ℕ} [Fact p.Prime] (hp : p ∉ (Nat.card G).primeFactors) :
    opCore p G = ⊥ := by
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  have hcard : Nat.card (P : Subgroup G) = 1 := by
    rw [Sylow.card_eq_multiplicity P]
    have hfact : (Nat.card G).factorization p = 0 := by
      by_cases hdvd : p ∣ Nat.card G
      ·
        exfalso
        exact hp (Nat.mem_primeFactors.mpr
          ⟨(Fact.out : p.Prime), hdvd, Nat.card_pos.ne'⟩)
      · exact Nat.factorization_eq_zero_of_not_dvd hdvd
    rw [hfact, pow_zero]
  have hPbot : (P : Subgroup G) = ⊥ := Subgroup.eq_bot_of_card_eq _ hcard
  exact le_bot_iff.mp (le_of_le_of_eq (opCore_le P) hPbot)
theorem zf107 [Finite G] :
    fitting G = ⨆ p : (Nat.card G).primeFactors, opCore (p : ℕ) G := by
  apply le_antisymm
  ·
    refine iSup_le (fun p => ?_)
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    by_cases hmem : (p : ℕ) ∈ (Nat.card G).primeFactors
    ·
      exact le_iSup (fun q : (Nat.card G).primeFactors => opCore (q : ℕ) G) ⟨p, hmem⟩
    ·
      rw [zo47 hmem]
      exact bot_le
  ·
    refine iSup_le (fun p => ?_)
    have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
    exact opCore_le_fitting ⟨(p : ℕ), hp⟩ G
instance fitting.isNilpotent [Finite G] : Group.IsNilpotent (fitting G) := by
  classical
  have _ := Fintype.ofFinite G
  set ps := (Nat.card G).primeFactors with hps
  have hcomm : Pairwise fun p₁ p₂ : ps =>
      ∀ x y : G, x ∈ opCore (p₁ : ℕ) G → y ∈ opCore (p₂ : ℕ) G → Commute x y := by
    rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hne
    have hp₁' : Fact (p₁ : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors hp₁⟩
    have hp₂' : Fact (p₂ : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors hp₂⟩
    have hne' : p₁ ≠ p₂ := by simpa using hne
    apply Subgroup.commute_of_normal_of_disjoint _ _ (opCore.normal p₁ G)
      (opCore.normal p₂ G)
    exact IsPGroup.disjoint_of_ne p₁ p₂ hne' _ _
      (opCore_isPGroup p₁ G) (opCore_isPGroup p₂ G)
  set f := Subgroup.noncommPiCoprod (G := G)
    (H := fun p : ps => opCore (p : ℕ) G) hcomm with hf
  have hinj : Function.Injective f := by
    apply Subgroup.injective_noncommPiCoprod_of_iSupIndep
    apply Subgroup.independent_of_coprime_order hcomm
    rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hne
    have hp₁' : Fact (p₁ : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors hp₁⟩
    have hp₂' : Fact (p₂ : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors hp₂⟩
    have hne' : p₁ ≠ p₂ := by simpa using hne
    simp only [← Nat.card_eq_fintype_card]
    exact IsPGroup.coprime_card_of_ne p₁ p₂ hne' _ _
      (opCore_isPGroup p₁ G) (opCore_isPGroup p₂ G)
  have hrange : f.range = fitting G := by
    rw [hf, Subgroup.noncommPiCoprod_range, ← zf107]
  let e : (∀ p : ps, opCore (p : ℕ) G) ≃* fitting G :=
    (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)
  have hnilp : ∀ p : ps, Group.IsNilpotent (opCore (p : ℕ) G) := by
    rintro ⟨p, hp⟩
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    exact (opCore_isPGroup p G).isNilpotent
  have : ∀ p : ps, Group.IsNilpotent (opCore (p : ℕ) G) := hnilp
  have : Group.IsNilpotent (∀ p : ps, opCore (p : ℕ) G) := Group.isNilpotent_pi
  exact Group.nilpotent_of_mulEquiv e
end
end OddOrder.Isaacs.Ch01
end
section
open scoped IsMulCommutative
namespace OddOrder.GroupTheory
def IsElementaryAbelian (p : ℕ) (G : Type*) [Group G] : Prop :=
  (∀ x y : G, x * y = y * x) ∧ (∀ x : G, x ^ p = 1)
namespace IsElementaryAbelian
variable {p : ℕ} {G : Type*} [Group G]
theorem comm (h : IsElementaryAbelian p G) (x y : G) : x * y = y * x := h.1 x y
theorem pow_eq_one (h : IsElementaryAbelian p G) (x : G) : x ^ p = 1 := h.2 x
theorem isPGroup (h : IsElementaryAbelian p G) : IsPGroup p G := fun x =>
  ⟨1, by simpa using h.pow_eq_one x⟩
theorem of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : IsElementaryAbelian p A) : IsElementaryAbelian p B := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  ·
    have := h.comm (e.symm x) (e.symm y)
    have h2 := congrArg e this
    simpa using h2
  ·
    have := h.pow_eq_one (e.symm x)
    have h2 := congrArg e this
    simpa using h2
end IsElementaryAbelian
end OddOrder.GroupTheory
namespace Subgroup
variable {G : Type*} [Group G]
def IsElementaryAbelian (H : Subgroup G) (p : ℕ) : Prop :=
  OddOrder.GroupTheory.IsElementaryAbelian p ↥H
theorem IsElementaryAbelian.map {p : ℕ} {N : Type*} [Group N] {H : Subgroup G}
    {f : G →* N} (hf : Function.Injective f) (hH : H.IsElementaryAbelian p) :
    (H.map f).IsElementaryAbelian p :=
  OddOrder.GroupTheory.IsElementaryAbelian.of_mulEquiv
    (Subgroup.equivMapOfInjective H f hf) hH
end Subgroup
end
section
open scoped Pointwise
open scoped IsMulCommutative
namespace Subgroup
variable {G : Type*} [Group G]
theorem IsComplement'.map_mk' {N K : Subgroup G} [Finite G] [N.Normal]
    (hK : IsComplement' N K) (h_cop : Nat.Coprime (Nat.card N) (Nat.card K))
    (L : Subgroup G) [L.Normal] :
    IsComplement' (N.map (QuotientGroup.mk' L)) (K.map (QuotientGroup.mk' L)) := by
  apply isComplement'_of_disjoint_and_mul_eq_univ
  ·
    refine disjoint_of_coprime_natCard ?_
    refine h_cop.coprime_dvd_left ?_ |>.coprime_dvd_right ?_
    · exact Subgroup.card_map_dvd _ _
    · exact Subgroup.card_map_dvd _ _
  ·
    rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    have hg_top : g ∈ (N ⊔ K : Subgroup G) := by rw [hK.sup_eq_top]; trivial
    rw [mem_sup_of_normal_left] at hg_top
    obtain ⟨n, hn, k, hk, hnk⟩ := hg_top
    refine ⟨QuotientGroup.mk n, ?_, QuotientGroup.mk k, ?_, ?_⟩
    · exact mem_map.mpr ⟨n, hn, rfl⟩
    · exact mem_map.mpr ⟨k, hk, rfl⟩
    · change (QuotientGroup.mk n : G ⧸ L) * QuotientGroup.mk k = QuotientGroup.mk g
      rw [← QuotientGroup.mk_mul, hnk]
theorem IsComplement'.subgroupOf_of_le {N K U : Subgroup G} [N.Normal]
    (hK : IsComplement' N K) (hKU : K ≤ U) :
    IsComplement' (N.subgroupOf U) (K.subgroupOf U) := by
  apply isComplement'_of_disjoint_and_mul_eq_univ
  ·
    rw [disjoint_iff]
    ext ⟨u, hu⟩
    simp only [mem_inf, mem_subgroupOf, mem_bot, Subtype.ext_iff, OneMemClass.coe_one]
    refine ⟨fun ⟨hN, hKmem⟩ => ?_, fun h => by simp [h]⟩
    have : u ∈ (N ⊓ K : Subgroup G) := ⟨hN, hKmem⟩
    rwa [hK.disjoint.eq_bot, mem_bot] at this
  ·
    rw [Set.eq_univ_iff_forall]
    rintro ⟨u, hu⟩
    have hu_top : (u : G) ∈ (N ⊔ K : Subgroup G) := by rw [hK.sup_eq_top]; trivial
    rw [mem_sup_of_normal_left] at hu_top
    obtain ⟨n, hn, k, hk, hnk⟩ := hu_top
    have hkU : k ∈ U := hKU hk
    have hnU : n ∈ U := by
      have heq : n = u * k⁻¹ := by rw [← hnk]; group
      rw [heq]
      exact U.mul_mem hu (U.inv_mem hkU)
    refine ⟨⟨n, hnU⟩, mem_subgroupOf.mpr hn, ⟨k, hkU⟩, mem_subgroupOf.mpr hk, ?_⟩
    ext; simpa using hnk
universe u
namespace SchurZassenhausConj
private def IH (G : Type u) [Group G] [Finite G] : Prop :=
  ∀ (G' : Type u) [Group G'] [Finite G'],
    Nat.card G' < Nat.card G → ∀ {N' : Subgroup G'} [N'.Normal],
      Nat.Coprime (Nat.card N') N'.index →
      (Group.IsSolvable N' ∨ Group.IsSolvable (G' ⧸ N')) →
      ∀ {K K' : Subgroup G'}, IsComplement' N' K → IsComplement' N' K' →
      ∃ n : G', n ∈ N' ∧ K.map (MulAut.conj n).toMonoidHom = K'
variable {G : Type u} [Group G]
private def subgroupOfInclToN (N U : Subgroup G) : ↥(N.subgroupOf U) →* ↥N where
  toFun x := ⟨x.val.val, x.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
private theorem zs120 (N U : Subgroup G) :
    Function.Injective (subgroupOfInclToN N U) := by
  intro x y h
  exact Subtype.ext (Subtype.ext (congrArg (fun t : N => (t : G)) h))
instance subgroupOf_isSolvable_of_isSolvable (N U : Subgroup G) [Group.IsSolvable N] :
    Group.IsSolvable (N.subgroupOf U) :=
  Group.isSolvable_of_isSolvable_injective (zs120 N U)
instance quotient_subgroupOf_isSolvable_of_quotient {U N : Subgroup G} [N.Normal]
    [Group.IsSolvable (G ⧸ N)] : Group.IsSolvable (U ⧸ N.subgroupOf U) :=
  Group.isSolvable_of_isSolvable_injective
    (f := QuotientGroup.map (N.subgroupOf U) N U.subtype (fun _ hx => hx)) (by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro x
      refine QuotientGroup.induction_on x fun x hx => ?_
      exact (QuotientGroup.eq_one_iff _).2 ((QuotientGroup.eq_one_iff (N := N) (x : G)).1 hx))
variable [Finite G]
variable {N : Subgroup G} [N.Normal]
omit [Finite G] in
private theorem zs138 {U K : Subgroup G} (hKU : K ≤ U) :
    (K.subgroupOf U).map U.subtype = K := by
  rw [subgroupOf, Subgroup.map_comap_eq, Subgroup.range_subtype, inf_of_le_right hKU]
omit [Finite G] in
private theorem zs177 {U : Subgroup G} (n' : ↥U) :
    U.subtype.comp ((MulAut.conj n').toMonoidHom) =
      ((MulAut.conj (n'.val : G)).toMonoidHom).comp U.subtype := by
  ext ⟨x, hx⟩
  rfl
omit [Finite G] in
private theorem zm121 {U : Subgroup G} (n' : ↥U) (K : Subgroup G)
    (hKU : K ≤ U) :
    ((K.subgroupOf U).map (MulAut.conj n').toMonoidHom).map U.subtype =
      K.map (MulAut.conj (n'.val : G)).toMonoidHom := by
  rw [Subgroup.map_map, zs177, ← Subgroup.map_map, zs138 hKU]
private theorem step_restriction
    (h1 : Nat.Coprime (Nat.card N) N.index)
    (hSolv : Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N))
    (ih : IH G)
    {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K')
    {U : Subgroup G} (hKU : K ≤ U) (hK'U : K' ≤ U) (hU_lt : U ≠ ⊤) :
    ∃ n : G, n ∈ N ∧ K.map (MulAut.conj n).toMonoidHom = K' := by
  have hcard_lt : Nat.card ↥U < Nat.card G := by
    have h_idx : 1 < U.index := Subgroup.one_lt_index_of_ne_top hU_lt
    calc Nat.card ↥U = Nat.card ↥U * 1 := (mul_one _).symm
      _ < Nat.card ↥U * U.index := (Nat.mul_lt_mul_left Nat.card_pos).mpr h_idx
      _ = Nat.card G := Subgroup.card_mul_index U
  have h_card_dvd : Nat.card (N.subgroupOf U) ∣ Nat.card N :=
    Subgroup.card_comap_dvd_of_injective N U.subtype U.subtype_injective
  have h_index_dvd : (N.subgroupOf U).index ∣ N.index :=
    Subgroup.relIndex_dvd_index_of_normal N U
  have h_cop : Nat.Coprime (Nat.card (N.subgroupOf U)) (N.subgroupOf U).index :=
    (h1.coprime_dvd_left h_card_dvd).coprime_dvd_right h_index_dvd
  have h_solv : Group.IsSolvable (N.subgroupOf U) ∨ Group.IsSolvable (↥U ⧸ N.subgroupOf U) := by
    rcases hSolv with h | h
    · left; have := h; infer_instance
    · right; have := h; infer_instance
  have hK_U : IsComplement' (N.subgroupOf U) (K.subgroupOf U) := hK.subgroupOf_of_le hKU
  have hK'_U : IsComplement' (N.subgroupOf U) (K'.subgroupOf U) := hK'.subgroupOf_of_le hK'U
  obtain ⟨n', hn'_mem, hconj⟩ := ih ↥U hcard_lt h_cop h_solv hK_U hK'_U
  refine ⟨n'.val, hn'_mem, ?_⟩
  have hpush : ((K.subgroupOf U).map (MulAut.conj n').toMonoidHom).map U.subtype =
               (K'.subgroupOf U).map U.subtype := by rw [hconj]
  rw [zm121 n' K hKU, zs138 hK'U] at hpush
  exact hpush
omit [Finite G] in
private theorem mk'_comp_conj_eq {L : Subgroup G} [L.Normal] (g : G) :
    (QuotientGroup.mk' L).comp (MulAut.conj g).toMonoidHom =
      ((MulAut.conj (QuotientGroup.mk g : G ⧸ L)).toMonoidHom).comp (QuotientGroup.mk' L) := by
  ext x
  change (QuotientGroup.mk (g * x * g⁻¹) : G ⧸ L) =
       (QuotientGroup.mk g) * (QuotientGroup.mk x) * (QuotientGroup.mk g)⁻¹
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
private theorem step_factor
    (h1 : Nat.Coprime (Nat.card N) N.index)
    (hSolv : Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N))
    (ih : IH G)
    {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K')
    {L : Subgroup G} [L.Normal] (hL_ne_bot : L ≠ ⊥) :
    ∃ g : G, g ∈ N ∧ (K.map (MulAut.conj g).toMonoidHom) ⊔ L = K' ⊔ L := by
  have hcard_lt := Subgroup.zc129 hL_ne_bot
  have h_NK_cop : Nat.Coprime (Nat.card N) (Nat.card K) := by
    rw [show Nat.card K = N.index from hK.symm.index_eq_card.symm]
    exact h1
  have h_NK'_cop : Nat.Coprime (Nat.card N) (Nat.card K') := by
    rw [show Nat.card K' = N.index from hK'.symm.index_eq_card.symm]
    exact h1
  have hK_q : IsComplement' (N.map (QuotientGroup.mk' L)) (K.map (QuotientGroup.mk' L)) :=
    hK.map_mk' h_NK_cop L
  have hK'_q : IsComplement' (N.map (QuotientGroup.mk' L)) (K'.map (QuotientGroup.mk' L)) :=
    hK'.map_mk' h_NK'_cop L
  have h_cop_q : Nat.Coprime (Nat.card (N.map (QuotientGroup.mk' L)))
                  (N.map (QuotientGroup.mk' L)).index :=
    (h1.coprime_dvd_left (Subgroup.card_map_dvd _ _)).coprime_dvd_right
      (N.index_map_dvd (QuotientGroup.mk'_surjective L))
  have h_solv_q : Group.IsSolvable (N.map (QuotientGroup.mk' L)) ∨
                   Group.IsSolvable ((G ⧸ L) ⧸ (N.map (QuotientGroup.mk' L))) := by
    rcases hSolv with h | h
    · left
      have : Group.IsSolvable N := h
      let f : N →* ↥(N.map (QuotientGroup.mk' L)) :=
        ((QuotientGroup.mk' L).comp N.subtype).codRestrict _ (fun x =>
          Subgroup.mem_map.mpr ⟨x.val, x.property, rfl⟩)
      have hf_surj : Function.Surjective f := by
        rintro ⟨y, hy⟩
        obtain ⟨n, hn, hny⟩ := Subgroup.mem_map.mp hy
        exact ⟨⟨n, hn⟩, by ext; exact hny⟩
      exact Group.isSolvable_of_surjective hf_surj
    · right
      have : Group.IsSolvable (G ⧸ N) := h
      let φ : G ⧸ N →* (G ⧸ L) ⧸ (N.map (QuotientGroup.mk' L)) :=
        QuotientGroup.lift N
          ((QuotientGroup.mk' (N.map (QuotientGroup.mk' L))).comp (QuotientGroup.mk' L))
          (fun n hn => by
            change (QuotientGroup.mk (QuotientGroup.mk n : G ⧸ L) :
                  (G ⧸ L) ⧸ (N.map (QuotientGroup.mk' L))) = 1
            rw [QuotientGroup.eq_one_iff]
            exact Subgroup.mem_map.mpr ⟨n, hn, rfl⟩)
      have hφ_surj : Function.Surjective φ := by
        rintro ⟨⟨g⟩⟩
        exact ⟨QuotientGroup.mk g, rfl⟩
      exact Group.isSolvable_of_surjective hφ_surj
  obtain ⟨x, hx_mem, hx_conj⟩ := ih (G ⧸ L) hcard_lt h_cop_q h_solv_q hK_q hK'_q
  obtain ⟨g, hg_N, hg_eq⟩ := Subgroup.mem_map.mp hx_mem
  refine ⟨g, hg_N, ?_⟩
  have key : (K.map (MulAut.conj g).toMonoidHom).map (QuotientGroup.mk' L) =
             K'.map (QuotientGroup.mk' L) := by
    rw [Subgroup.map_map, mk'_comp_conj_eq, ← Subgroup.map_map]
    rw [show (QuotientGroup.mk g : G ⧸ L) = x from hg_eq]
    exact hx_conj
  have heq := (Subgroup.map_eq_map_iff (f := QuotientGroup.mk' L)).mp key
  rwa [QuotientGroup.ker_mk'] at heq
omit [Finite G] in
private theorem zm34
    {N L : Subgroup G} [N.Normal] [L.Normal] (hL_le : L ≤ N) (hL_ne : L ≠ ⊥)
    (hL_min : ∀ L' : Subgroup G, L'.Normal → L' ≤ L → L' ≠ ⊥ → L' = L)
    (hN_solv : Group.IsSolvable N) : IsMulCommutative L := by
  have hN_solv' : Group.IsSolvable N := hN_solv
  have h_LL_le : ⁅L, L⁆ ≤ L := Subgroup.commutator_le_self L
  have h_LL_normal : (⁅L, L⁆ : Subgroup G).Normal := Subgroup.commutator_normal L L
  by_cases h : (⁅L, L⁆ : Subgroup G) = ⊥
  ·
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at h
    refine ⟨⟨fun a b => ?_⟩⟩
    have ha_cent : (a : G) ∈ Subgroup.centralizer L := h a.property
    rw [Subgroup.mem_centralizer_iff] at ha_cent
    apply Subtype.ext
    exact (ha_cent b.val b.property).symm
  ·
    exfalso
    have h_eq : (⁅L, L⁆ : Subgroup G) = L := hL_min _ h_LL_normal h_LL_le h
    have hL_solv : Group.IsSolvable L := by
      have : Group.IsSolvable (L.subgroupOf N) := inferInstance
      let e := (subgroupOfEquivOfLe hL_le).symm
      exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
    have h_comm_map : (⁅(⊤ : Subgroup ↥L), ⊤⁆ : Subgroup ↥L).map L.subtype = ⁅L, L⁆ := by
      rw [Subgroup.map_commutator, ← L.subtype.range_eq_map, Subgroup.range_subtype]
    have h_map_range : (⁅(⊤ : Subgroup ↥L), ⊤⁆ : Subgroup ↥L).map L.subtype = L.subtype.range := by
      rw [h_comm_map, h_eq, Subgroup.range_subtype]
    have h_comm_top : (⁅(⊤ : Subgroup ↥L), ⊤⁆ : Subgroup ↥L) = ⊤ := by
      have := Subgroup.map_eq_range_iff.mp h_map_range
      rw [show L.subtype.ker = ⊥ from L.ker_subtype] at this
      exact codisjoint_bot.mp this
    have h_ds_top : ∀ n, derivedSeries L n = ⊤ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [derivedSeries_succ]; rw [ih]; exact h_comm_top
    have : Nontrivial ↥L := (Subgroup.bot_or_nontrivial L).resolve_left hL_ne
    obtain ⟨n, hn⟩ := hL_solv.solvable
    rw [h_ds_top] at hn
    exact bot_lt_top.ne' hn
omit [Finite G] in
private theorem zm59
    {L : Subgroup G} [Finite G] [L.Normal] [Group.IsSolvable L]
    (hL_ne : L ≠ ⊥)
    (hL_min : ∀ L' : Subgroup G, L'.Normal → L' ≤ L → L' ≠ ⊥ → L' = L) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p L := by
  have hL_comm : IsMulCommutative L :=
    zm34 (N := L) le_rfl hL_ne hL_min inferInstance
  have hL_nontriv : Nontrivial L := (Subgroup.bot_or_nontrivial L).resolve_left hL_ne
  have hL_card_pos : 1 < Nat.card L := Finite.one_lt_card
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hL_card_pos.ne'
  refine ⟨p, hp_prime, ?_⟩
  have : Fact p.Prime := ⟨hp_prime⟩
  let T : Subgroup ↥L :=
    { carrier := {x | x ^ p = 1}
      one_mem' := one_pow p
      mul_mem' := by
        intro a b ha hb
        change (a * b) ^ p = 1
        change a ^ p = 1 at ha
        change b ^ p = 1 at hb
        rw [mul_pow, ha, hb, one_mul]
      inv_mem' := by
        intro a ha
        change a⁻¹ ^ p = 1
        change a ^ p = 1 at ha
        rw [inv_pow, ha, inv_one] }
  have hT_char : T.Characteristic := by
    rw [Subgroup.characteristic_iff_le_comap]
    intro φ x hx
    rw [Subgroup.mem_comap]
    change (φ x) ^ p = 1
    change x ^ p = 1 at hx
    rw [← map_pow, hx, map_one]
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' (G := ↥L) p hp_dvd
  have hx_pow : x ^ p = 1 := by rw [← hx_ord]; exact pow_orderOf_eq_one x
  have hx_ne_one : x ≠ 1 := by
    intro heq
    rw [heq, orderOf_one] at hx_ord
    exact hp_prime.ne_one hx_ord.symm
  have hT_ne_bot : T ≠ ⊥ := by
    intro hbot
    have hx_T : x ∈ T := hx_pow
    rw [hbot, Subgroup.mem_bot] at hx_T
    exact hx_ne_one hx_T
  have hTL_normal : (T.map L.subtype).Normal := inferInstance
  have hTL_le : T.map L.subtype ≤ L := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  have hTL_ne_bot : T.map L.subtype ≠ ⊥ := by
    intro hbot
    have hT_eq : T = ⊥ := by
      have h : T.map L.subtype = (⊥ : Subgroup ↥L).map L.subtype := by
        rw [hbot, Subgroup.map_bot]
      exact Subgroup.map_injective L.subtype_injective h
    exact hT_ne_bot hT_eq
  have hTL_eq : T.map L.subtype = L := hL_min _ hTL_normal hTL_le hTL_ne_bot
  have hT_top : T = ⊤ := by
    have h_top_map : (⊤ : Subgroup ↥L).map L.subtype = L := by
      rw [← L.subtype.range_eq_map, Subgroup.range_subtype]
    have hh : T.map L.subtype = (⊤ : Subgroup ↥L).map L.subtype := by
      rw [h_top_map, hTL_eq]
    exact Subgroup.map_injective L.subtype_injective hh
  intro x
  refine ⟨1, ?_⟩
  have hxT : x ∈ T := by rw [hT_top]; trivial
  change x ^ p = 1 at hxT
  rw [pow_one]
  exact hxT
omit [Finite G] [N.Normal] in
private theorem zs82 {K : Subgroup G} [N.Normal]
    [IsMulCommutative N] [Finite G]
    (hN : Nat.Coprime (Nat.card N) N.index) (hK : IsComplement' N K)
    (αK : N.QuotientDiff)
    (hαK : αK =
      (Quotient.mk'' (⟨(K : Set G), hK.symm⟩ : N.LeftTransversal) : N.QuotientDiff)) :
    MulAction.stabilizer G αK = K := by
  have hK_le : K ≤ MulAction.stabilizer G αK := by
    intro k hkK
    rw [MulAction.mem_stabilizer_iff, hαK]
    have h_set : (MulOpposite.op (k⁻¹ : G)) • (K : Set G) = (K : Set G) := by
      ext x
      refine ⟨?_, fun hxK => ⟨x * k, K.mul_mem hxK hkK, ?_⟩⟩
      · rintro ⟨y, hyK, hxy⟩
        change (y * k⁻¹ : G) = x at hxy
        rw [← hxy]
        exact K.mul_mem hyK (K.inv_mem hkK)
      ·
        change ((x * k) * k⁻¹ : G) = x
        group
    have h_trans :
        (MulOpposite.op (k⁻¹ : G)) • (⟨(K : Set G), hK.symm⟩ : N.LeftTransversal)
          = ⟨(K : Set G), hK.symm⟩ := Subtype.ext h_set
    exact congrArg Quotient.mk'' h_trans
  have hStab_compl : IsComplement' N (MulAction.stabilizer G αK) :=
    isComplement'_stabilizer_of_coprime hN
  have h_card_K : Nat.card K = N.index := hK.symm.index_eq_card.symm
  have h_card_stab : Nat.card (MulAction.stabilizer G αK) = N.index :=
    hStab_compl.symm.index_eq_card.symm
  have h_eq : Nat.card (MulAction.stabilizer G αK) = Nat.card K := by
    rw [h_card_stab, ← h_card_K]
  exact (Subgroup.eq_of_le_of_card_ge hK_le h_eq.le).symm
omit [Finite G] in
private theorem za178
    {N : Subgroup G} [N.Normal] [Finite G] [IsMulCommutative N]
    (hN : Nat.Coprime (Nat.card N) N.index)
    {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K') :
    ∃ n : G, n ∈ N ∧ K.map (MulAut.conj n).toMonoidHom = K' := by
  let αK : N.QuotientDiff :=
    Quotient.mk'' (⟨(K : Set G), hK.symm⟩ : N.LeftTransversal)
  let αK' : N.QuotientDiff :=
    Quotient.mk'' (⟨(K' : Set G), hK'.symm⟩ : N.LeftTransversal)
  have hαK : αK = (Quotient.mk'' (⟨(K : Set G), hK.symm⟩ : N.LeftTransversal)
      : N.QuotientDiff) := rfl
  have hαK' : αK' = (Quotient.mk'' (⟨(K' : Set G), hK'.symm⟩ : N.LeftTransversal)
      : N.QuotientDiff) := rfl
  obtain ⟨⟨n, hn⟩, hsmul⟩ := Subgroup.exists_smul_eq hN αK αK'
  refine ⟨n, hn, ?_⟩
  have hsmul_G : (n : G) • αK = αK' := hsmul
  have hstab :
      MulAction.stabilizer G ((n : G) • αK)
        = (MulAction.stabilizer G αK).map (MulAut.conj n).toMonoidHom :=
    MulAction.stabilizer_smul_eq_stabilizer_map_conj n αK
  rw [hsmul_G] at hstab
  rw [zs82 hN hK' αK' hαK',
      zs82 hN hK αK hαK] at hstab
  exact hstab.symm
theorem ze143 {N : Subgroup G} (hN_normal : N.Normal) (hN : N ≠ ⊥) :
    ∃ L : Subgroup G, L.Normal ∧ L ≤ N ∧ L ≠ ⊥ ∧
      ∀ L' : Subgroup G, L'.Normal → L' ≤ L → L' ≠ ⊥ → L' = L := by
  let S : Set (Subgroup G) := {L | L.Normal ∧ L ≤ N ∧ L ≠ ⊥}
  have hS_fin : S.Finite := Set.toFinite S
  have hS_ne : S.Nonempty := ⟨N, hN_normal, le_refl N, hN⟩
  obtain ⟨L, hL_min⟩ := hS_fin.exists_minimal hS_ne
  obtain ⟨⟨hL_normal, hL_le, hL_ne⟩, hL_minimal⟩ := hL_min
  refine ⟨L, hL_normal, hL_le, hL_ne, ?_⟩
  intro L' hL'_normal hL'_le hL'_ne
  have hL'_mem : L' ∈ S := ⟨hL'_normal, hL'_le.trans hL_le, hL'_ne⟩
  exact le_antisymm hL'_le (hL_minimal hL'_mem hL'_le)
private theorem step_caseA
    (h1 : Nat.Coprime (Nat.card N) N.index)
    (hN_solv : Group.IsSolvable N)
    (ih : IH G)
    {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K') :
    ∃ n : G, n ∈ N ∧ K.map (MulAut.conj n).toMonoidHom = K' := by
  by_cases hN_bot : N = ⊥
  · subst hN_bot
    have hK_top : K = ⊤ := by
      have := hK.sup_eq_top
      rwa [bot_sup_eq] at this
    have hK'_top : K' = ⊤ := by
      have := hK'.sup_eq_top
      rwa [bot_sup_eq] at this
    refine ⟨1, (⊥ : Subgroup G).one_mem, ?_⟩
    rw [hK_top, hK'_top]
    ext x
    simp
  have hN_normal_inst : N.Normal := inferInstance
  obtain ⟨L, hL_normal, hL_le, hL_ne_bot, hL_min⟩ :=
    ze143 hN_normal_inst hN_bot
  have : L.Normal := hL_normal
  have hL_comm : IsMulCommutative L :=
    zm34 hL_le hL_ne_bot hL_min hN_solv
  obtain ⟨g_f, hg_f_N, h_factor⟩ :=
    step_factor h1 (Or.inl hN_solv) ih hK hK' hL_ne_bot
  have hK_g_compl : IsComplement' N (K.map (MulAut.conj g_f).toMonoidHom) := by
    apply isComplement'_of_disjoint_and_mul_eq_univ
    ·
      rw [disjoint_iff]
      ext x
      simp only [Subgroup.mem_inf, Subgroup.mem_bot, Subgroup.mem_map,
                 MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      refine ⟨fun ⟨hxN, k, hkK, hkx⟩ => ?_, fun h => ?_⟩
      ·
        have hk_eq : k = g_f⁻¹ * x * g_f := by rw [← hkx]; group
        have hkN : k ∈ N := by
          rw [hk_eq]
          exact N.mul_mem (N.mul_mem (N.inv_mem hg_f_N) hxN) hg_f_N
        have hk_inter : k ∈ N ⊓ K := ⟨hkN, hkK⟩
        rw [hK.disjoint.eq_bot, Subgroup.mem_bot] at hk_inter
        rw [hk_inter, mul_one, mul_inv_cancel] at hkx
        exact hkx.symm
      · subst h
        exact ⟨N.one_mem, 1, K.one_mem, by simp⟩
    ·
      rw [Set.eq_univ_iff_forall]
      intro x
      have h_conj_in_sup : g_f⁻¹ * x * g_f ∈ (N ⊔ K : Subgroup G) := by
        rw [hK.sup_eq_top]; trivial
      rw [mem_sup_of_normal_left] at h_conj_in_sup
      obtain ⟨n', hn'_N, k', hk'_K, hnk'⟩ := h_conj_in_sup
      have hN_normal_inst' : N.Normal := inferInstance
      refine ⟨g_f * n' * g_f⁻¹, hN_normal_inst'.conj_mem n' hn'_N g_f,
              g_f * k' * g_f⁻¹, ?_, ?_⟩
      · exact Subgroup.mem_map.mpr ⟨k', hk'_K, rfl⟩
      ·
        change g_f * n' * g_f⁻¹ * (g_f * k' * g_f⁻¹) = x
        have : g_f * n' * g_f⁻¹ * (g_f * k' * g_f⁻¹) = g_f * (n' * k') * g_f⁻¹ := by group
        rw [this, hnk']
        group
  by_cases hH_top : (K.map (MulAut.conj g_f).toMonoidHom) ⊔ L = ⊤
  ·
    have h_inter_bot : (K.map (MulAut.conj g_f).toMonoidHom) ⊓ L = ⊥ := by
      apply le_bot_iff.mp
      have h_KgN : (K.map (MulAut.conj g_f).toMonoidHom) ⊓ N = ⊥ := by
        rw [inf_comm]; exact hK_g_compl.disjoint.eq_bot
      calc (K.map (MulAut.conj g_f).toMonoidHom) ⊓ L
          ≤ (K.map (MulAut.conj g_f).toMonoidHom) ⊓ N := inf_le_inf_left _ hL_le
        _ = ⊥ := h_KgN
    have hKgL_compl : IsComplement' (K.map (MulAut.conj g_f).toMonoidHom) L := by
      apply isComplement'_of_disjoint_and_mul_eq_univ
      · rw [disjoint_iff]; exact h_inter_bot
      ·
        rw [Set.eq_univ_iff_forall]
        intro x
        have hx_top : x ∈ (K.map (MulAut.conj g_f).toMonoidHom ⊔ L : Subgroup G) := by
          rw [hH_top]; trivial
        rw [mem_sup_of_normal_right] at hx_top
        obtain ⟨k, hk, l, hl, hkl⟩ := hx_top
        exact ⟨k, hk, l, hl, hkl⟩
    have h_card_L_eq_N : Nat.card ↥L = Nat.card N := by
      have h1' : Nat.card (K.map (MulAut.conj g_f).toMonoidHom) * Nat.card ↥L = Nat.card G :=
        hKgL_compl.card_mul_card
      have h2' : Nat.card ↥N * Nat.card (K.map (MulAut.conj g_f).toMonoidHom) = Nat.card G :=
        hK_g_compl.card_mul_card
      have h_swap : Nat.card (K.map (MulAut.conj g_f).toMonoidHom) * Nat.card ↥N = Nat.card G := by
        rw [mul_comm]; exact h2'
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1'.trans h_swap.symm)
    have hL_eq_N : L = N :=
      Subgroup.eq_of_le_of_card_ge hL_le h_card_L_eq_N.ge
    subst hL_eq_N
    exact za178 h1 hK hK'
  ·
    have hKgU : K.map (MulAut.conj g_f).toMonoidHom ≤
                K.map (MulAut.conj g_f).toMonoidHom ⊔ L := le_sup_left
    have hK'U : K' ≤ K.map (MulAut.conj g_f).toMonoidHom ⊔ L := by
      rw [h_factor]; exact le_sup_left
    obtain ⟨n', hn'_N, h_conj⟩ :=
      step_restriction h1 (Or.inl hN_solv) ih hK_g_compl hK' hKgU hK'U hH_top
    refine ⟨n' * g_f, N.mul_mem hn'_N hg_f_N, ?_⟩
    rw [show (MulAut.conj (n' * g_f)).toMonoidHom =
          (MulAut.conj n').toMonoidHom.comp (MulAut.conj g_f).toMonoidHom from ?_,
        ← Subgroup.map_map]
    · exact h_conj
    · ext x
      change n' * g_f * x * (n' * g_f)⁻¹ = n' * (g_f * x * g_f⁻¹) * n'⁻¹
      group
omit [Finite G] in
theorem zi199 {N K : Subgroup G} [N.Normal]
    (hK : IsComplement' N K) (g : G) :
    IsComplement' N (K.map (MulAut.conj g).toMonoidHom) := by
  have hN_normal : N.Normal := inferInstance
  apply isComplement'_of_disjoint_and_mul_eq_univ
  ·
    rw [disjoint_iff]
    ext x
    simp only [Subgroup.mem_inf, Subgroup.mem_bot, Subgroup.mem_map,
               MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    refine ⟨fun ⟨hxN, k, hkK, hkx⟩ => ?_, fun h => ?_⟩
    · have hk_eq : k = g⁻¹ * x * g := by rw [← hkx]; group
      have hkN : k ∈ N := by
        rw [hk_eq]
        have := hN_normal.conj_mem x hxN g⁻¹
        simpa [mul_assoc] using this
      have hk_inter : k ∈ N ⊓ K := ⟨hkN, hkK⟩
      rw [hK.disjoint.eq_bot, Subgroup.mem_bot] at hk_inter
      rw [hk_inter, mul_one, mul_inv_cancel] at hkx
      exact hkx.symm
    · subst h
      exact ⟨N.one_mem, 1, K.one_mem, by simp⟩
  ·
    rw [Set.eq_univ_iff_forall]
    intro x
    have h_conj_in_sup : g⁻¹ * x * g ∈ (N ⊔ K : Subgroup G) := by
      rw [hK.sup_eq_top]; trivial
    rw [mem_sup_of_normal_left] at h_conj_in_sup
    obtain ⟨n', hn'_N, k', hk'_K, hnk'⟩ := h_conj_in_sup
    refine ⟨g * n' * g⁻¹, hN_normal.conj_mem n' hn'_N g,
            g * k' * g⁻¹, ?_, ?_⟩
    · exact Subgroup.mem_map.mpr ⟨k', hk'_K, rfl⟩
    · change g * n' * g⁻¹ * (g * k' * g⁻¹) = x
      have hcalc : g * n' * g⁻¹ * (g * k' * g⁻¹) = g * (n' * k') * g⁻¹ := by group
      rw [hcalc, hnk']
      group
private theorem step_caseB
    (h1 : Nat.Coprime (Nat.card N) N.index)
    (hQN_solv : Group.IsSolvable (G ⧸ N))
    (ih : IH G)
    {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K') :
    ∃ n : G, n ∈ N ∧ K.map (MulAut.conj n).toMonoidHom = K' := by
  by_cases hN_top : N = ⊤
  · subst hN_top
    have hK_bot : K = ⊥ := by
      have h_inf : ⊤ ⊓ K = ⊥ := hK.disjoint.eq_bot
      rwa [top_inf_eq] at h_inf
    have hK'_bot : K' = ⊥ := by
      have h_inf : ⊤ ⊓ K' = ⊥ := hK'.disjoint.eq_bot
      rwa [top_inf_eq] at h_inf
    refine ⟨1, (⊤ : Subgroup G).one_mem, ?_⟩
    rw [hK_bot, hK'_bot]
    ext x
    simp [Subgroup.mem_bot]
  by_cases hN_bot : N = ⊥
  · subst hN_bot
    have hK_top : K = ⊤ := by
      have hsup := hK.sup_eq_top
      rwa [bot_sup_eq] at hsup
    have hK'_top : K' = ⊤ := by
      have hsup := hK'.sup_eq_top
      rwa [bot_sup_eq] at hsup
    refine ⟨1, (⊥ : Subgroup G).one_mem, ?_⟩
    rw [hK_top, hK'_top]
    ext x
    simp
  have hGN_nontriv : Nontrivial (G ⧸ N) := by
    have h_idx : 1 < N.index := Subgroup.one_lt_index_of_ne_top hN_top
    have h_card : 1 < Nat.card (G ⧸ N) := h_idx
    exact Finite.one_lt_card_iff_nontrivial.mp h_card
  have h_top_ne_bot : (⊤ : Subgroup (G ⧸ N)) ≠ ⊥ := by
    intro h_eq
    obtain ⟨a, b, hab⟩ := exists_pair_ne (G ⧸ N)
    have ha : a ∈ (⊤ : Subgroup (G ⧸ N)) := trivial
    have hb : b ∈ (⊤ : Subgroup (G ⧸ N)) := trivial
    rw [h_eq, Subgroup.mem_bot] at ha hb
    exact hab (ha.trans hb.symm)
  obtain ⟨M_bar, hM_bar_normal, _, hM_bar_ne_bot, hM_bar_min⟩ :=
    ze143 (N := (⊤ : Subgroup (G ⧸ N))) inferInstance h_top_ne_bot
  have : M_bar.Normal := hM_bar_normal
  let M : Subgroup G := M_bar.comap (QuotientGroup.mk' N)
  have hM_normal : M.Normal := M_bar.normal_comap (QuotientGroup.mk' N)
  have hN_le_M : N ≤ M := by
    intro n hn
    change (QuotientGroup.mk n : G ⧸ N) ∈ M_bar
    rw [(QuotientGroup.eq_one_iff n).mpr hn]
    exact M_bar.one_mem
  have hM_ne_bot : M ≠ ⊥ := fun hbot => hN_bot (le_bot_iff.mp (hN_le_M.trans hbot.le))
  have : Group.IsSolvable M_bar := inferInstance
  obtain ⟨p, hp_prime, hp_pgroup⟩ :=
    zm59 (L := M_bar) hM_bar_ne_bot hM_bar_min
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨g_f, hg_f_N, h_factor⟩ :=
    step_factor h1 (Or.inr hQN_solv) ih hK hK' hM_ne_bot
  set H := K.map (MulAut.conj g_f).toMonoidHom with hH_def
  have hH_compl : IsComplement' N H := zi199 hK g_f
  by_cases hHM_top : H ⊔ M = ⊤
  ·
    have h_M_le_NH : M ≤ N ⊔ H := by
      rw [hH_compl.sup_eq_top]; exact le_top
    have h_M_eq : M = N ⊔ (M ⊓ H) := by
      exact Subgroup.ze52 hN_le_M h_M_le_NH
    have h_MH_inf_N : (M ⊓ H : Subgroup G) ⊓ N = ⊥ := by
      have h_le : (M ⊓ H : Subgroup G) ⊓ N ≤ H ⊓ N := by
        intro x ⟨⟨_, hxH⟩, hxN⟩
        exact ⟨hxH, hxN⟩
      have h_HN_bot : (H : Subgroup G) ⊓ N = ⊥ := by
        rw [inf_comm]; exact hH_compl.disjoint.eq_bot
      exact le_bot_iff.mp (h_le.trans h_HN_bot.le)
    have h_MH_sup_N : (M ⊓ H : Subgroup G) ⊔ N = M := by
      rw [sup_comm]; exact h_M_eq.symm
    have h_MH_card : Nat.card (M ⊓ H : Subgroup G) * Nat.card N = Nat.card M := by
      have h_card := zc46 (M ⊓ H : Subgroup G) N
      rw [h_MH_inf_N, Subgroup.card_bot, mul_one] at h_card
      have h_set_eq : (↑(M ⊓ H : Subgroup G) * ↑N : Set G) = (↑M : Set G) := by
        rw [← Subgroup.mul_normal, h_MH_sup_N]
      rw [h_set_eq] at h_card
      exact h_card.symm
    have h_M_card : Nat.card N * Nat.card M_bar = Nat.card M := by
      have h_M_idx_eq : M.index = M_bar.index :=
        M_bar.index_comap_of_surjective (QuotientGroup.mk'_surjective N)
      have h_M_lagrange : Nat.card ↥M * M.index = Nat.card G := M.card_mul_index
      have h_M_bar_lagrange : Nat.card ↥M_bar * M_bar.index = N.index := by
        rw [show N.index = Nat.card (G ⧸ N) from rfl]
        exact M_bar.card_mul_index
      have h_N_lagrange : Nat.card ↥N * N.index = Nat.card G := N.card_mul_index
      have h_M_idx_pos : 0 < M.index :=
        Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      apply Nat.eq_of_mul_eq_mul_right h_M_idx_pos
      calc Nat.card N * Nat.card M_bar * M.index
          = Nat.card N * (Nat.card M_bar * M_bar.index) := by rw [h_M_idx_eq]; ring
        _ = Nat.card N * N.index := by rw [h_M_bar_lagrange]
        _ = Nat.card G := h_N_lagrange
        _ = Nat.card M * M.index := h_M_lagrange.symm
    have h_MH_card_eq_M_bar : Nat.card (M ⊓ H : Subgroup G) = Nat.card M_bar := by
      have hN_pos : 0 < Nat.card N := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_right hN_pos
      rw [h_MH_card, mul_comm, h_M_card]
    obtain ⟨k, hk_eq⟩ := hp_pgroup.exists_card_eq
    have h_MH_card_eq_pk : Nat.card ↥(M ⊓ H : Subgroup G) = p ^ k := by
      rw [h_MH_card_eq_M_bar, hk_eq]
    have hk_pos : 1 ≤ k := by
      by_contra h
      push Not at h
      interval_cases k
      rw [pow_zero] at hk_eq
      have hM_bar_nontriv : Nontrivial M_bar :=
        (Subgroup.bot_or_nontrivial _).resolve_left hM_bar_ne_bot
      have : 1 < Nat.card M_bar := Finite.one_lt_card
      omega
    have hp_dvd_M_bar : p ∣ Nat.card M_bar := by
      rw [hk_eq]
      exact dvd_pow_self p (Nat.one_le_iff_ne_zero.mp hk_pos)
    have hp_dvd_idx : p ∣ N.index := by
      have h_dvd : Nat.card M_bar ∣ N.index := by
        have := Subgroup.card_subgroup_dvd_card M_bar
        rwa [show Nat.card (G ⧸ N) = N.index from rfl] at this
      exact hp_dvd_M_bar.trans h_dvd
    have hp_not_dvd_N : ¬ p ∣ Nat.card N := by
      intro h_dvd_N
      have h_dvd_gcd : p ∣ Nat.gcd (Nat.card N) N.index := Nat.dvd_gcd h_dvd_N hp_dvd_idx
      rw [h1] at h_dvd_gcd
      exact hp_prime.one_lt.ne' (Nat.dvd_one.mp h_dvd_gcd)
    have h_N_card_ne_zero : Nat.card ↥N ≠ 0 := Nat.card_pos.ne'
    have h_M_bar_card_ne_zero : Nat.card ↥M_bar ≠ 0 := Nat.card_pos.ne'
    have h_M_factorization : (Nat.card ↥M).factorization p = k := by
      rw [← h_M_card]
      rw [Nat.factorization_mul h_N_card_ne_zero h_M_bar_card_ne_zero]
      rw [Finsupp.add_apply]
      rw [Nat.factorization_eq_zero_of_not_dvd hp_not_dvd_N, zero_add]
      rw [hk_eq, hp_prime.factorization_pow, Finsupp.single_apply, if_pos rfl]
    have h_MH_subgroupOf_card_eq :
        Nat.card ((M ⊓ H : Subgroup G).subgroupOf M) = Nat.card ↥(M ⊓ H : Subgroup G) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : (M ⊓ H : Subgroup G) ≤ M)).toEquiv
    have h_MH_subgroupOf_card :
        Nat.card ((M ⊓ H : Subgroup G).subgroupOf M) = p ^ (Nat.card ↥M).factorization p := by
      rw [h_MH_subgroupOf_card_eq, h_MH_card_eq_pk, h_M_factorization]
    have : Fact p.Prime := ⟨hp_prime⟩
    let P_H : Sylow p ↥M := Sylow.ofCard ((M ⊓ H : Subgroup G).subgroupOf M) h_MH_subgroupOf_card
    have hK'M_top : K' ⊔ M = ⊤ := by rw [← h_factor]; exact hHM_top
    have h_M_le_NK' : M ≤ N ⊔ K' := by rw [hK'.sup_eq_top]; exact le_top
    have h_M_eq_K' : M = N ⊔ (M ⊓ K') :=
      Subgroup.ze52 hN_le_M h_M_le_NK'
    have h_MK'_inf_N : (M ⊓ K' : Subgroup G) ⊓ N = ⊥ := by
      have h_le : (M ⊓ K' : Subgroup G) ⊓ N ≤ K' ⊓ N := by
        intro x ⟨⟨_, hxK'⟩, hxN⟩
        exact ⟨hxK', hxN⟩
      have h_K'N_bot : (K' : Subgroup G) ⊓ N = ⊥ := by
        rw [inf_comm]; exact hK'.disjoint.eq_bot
      exact le_bot_iff.mp (h_le.trans h_K'N_bot.le)
    have h_MK'_sup_N : (M ⊓ K' : Subgroup G) ⊔ N = M := by
      rw [sup_comm]; exact h_M_eq_K'.symm
    have h_MK'_card : Nat.card (M ⊓ K' : Subgroup G) * Nat.card N = Nat.card M := by
      have h_card := zc46 (M ⊓ K' : Subgroup G) N
      rw [h_MK'_inf_N, Subgroup.card_bot, mul_one] at h_card
      have h_set_eq : (↑(M ⊓ K' : Subgroup G) * ↑N : Set G) = (↑M : Set G) := by
        rw [← Subgroup.mul_normal, h_MK'_sup_N]
      rw [h_set_eq] at h_card
      exact h_card.symm
    have h_MK'_card_eq_M_bar : Nat.card (M ⊓ K' : Subgroup G) = Nat.card M_bar := by
      have hN_pos : 0 < Nat.card N := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_right hN_pos
      rw [h_MK'_card, mul_comm, h_M_card]
    have h_MK'_card_eq_pk : Nat.card ↥(M ⊓ K' : Subgroup G) = p ^ k := by
      rw [h_MK'_card_eq_M_bar, hk_eq]
    have h_MK'_subgroupOf_card_eq :
        Nat.card ((M ⊓ K' : Subgroup G).subgroupOf M) =
          Nat.card ↥(M ⊓ K' : Subgroup G) :=
      Nat.card_congr
        (Subgroup.subgroupOfEquivOfLe
          (inf_le_left : (M ⊓ K' : Subgroup G) ≤ M)).toEquiv
    have h_MK'_subgroupOf_card :
        Nat.card ((M ⊓ K' : Subgroup G).subgroupOf M) = p ^ (Nat.card ↥M).factorization p := by
      rw [h_MK'_subgroupOf_card_eq, h_MK'_card_eq_pk, h_M_factorization]
    let P_K' : Sylow p ↥M := Sylow.ofCard ((M ⊓ K' : Subgroup G).subgroupOf M) h_MK'_subgroupOf_card
    obtain ⟨m_M, h_mM_smul⟩ : ∃ m_M : ↥M, m_M • P_K' = P_H :=
      MulAction.exists_smul_eq ↥M P_K' P_H
    let m : G := m_M.val
    have hm_M : m ∈ M := m_M.2
    have h_conj_in_M :
        ((M ⊓ K' : Subgroup G).subgroupOf M).map (MulAut.conj m_M).toMonoidHom =
          (M ⊓ H : Subgroup G).subgroupOf M := by
      have h := congr_arg (Sylow.toSubgroup) h_mM_smul
      rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at h
      exact h
    have h_push : (M ⊓ K' : Subgroup G).map (MulAut.conj m).toMonoidHom = M ⊓ H := by
      have h_rhs : ((M ⊓ H : Subgroup G).subgroupOf M).map M.subtype = M ⊓ H :=
        zs138 (inf_le_left : (M ⊓ H : Subgroup G) ≤ M)
      have h_lhs_eq :
          (((M ⊓ K' : Subgroup G).subgroupOf M).map (MulAut.conj m_M).toMonoidHom).map M.subtype =
            (M ⊓ K' : Subgroup G).map (MulAut.conj m).toMonoidHom :=
        zm121 m_M (M ⊓ K' : Subgroup G)
          (inf_le_left : (M ⊓ K' : Subgroup G) ≤ M)
      rw [← h_rhs, ← h_conj_in_M, h_lhs_eq]
    set K'm : Subgroup G := K'.map (MulAut.conj m).toMonoidHom with hK'm_def
    have h_M_inter_K'm : M ⊓ K'm = M ⊓ H := by
      rw [← h_push]
      ext x
      simp only [Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      have : M.Normal := inferInstance
      constructor
      · rintro ⟨hxM, y, hyK', rfl⟩
        refine ⟨y, ⟨?_, hyK'⟩, rfl⟩
        have : m⁻¹ * (m * y * m⁻¹) * m ∈ M :=
          M.mul_mem (M.mul_mem (M.inv_mem hm_M) hxM) hm_M
        simpa [mul_assoc] using this
      · rintro ⟨y, ⟨hyM, hyK'⟩, rfl⟩
        refine ⟨?_, y, hyK', rfl⟩
        exact (inferInstance : M.Normal).conj_mem _ hyM _
    set L : Subgroup G := M ⊓ H with hL_def
    have hL_eq : L = M ⊓ K'm := h_M_inter_K'm.symm
    have hL_le_H : L ≤ H := inf_le_right
    have hL_le_K'm : L ≤ K'm := hL_eq ▸ inf_le_right
    have hL_ne_bot : L ≠ ⊥ := by
      intro hbot
      have h_card : Nat.card ↥L = 1 := by rw [hbot]; exact Subgroup.card_bot
      have : Nat.card ↥L = p ^ k := h_MH_card_eq_pk
      rw [h_card] at this
      have : p ^ k = 1 := this.symm
      have hk_pos' := Nat.one_le_iff_ne_zero.mp hk_pos
      have hp_gt_one : 1 < p := hp_prime.one_lt
      exact absurd this (Nat.ne_of_gt (Nat.one_lt_pow hk_pos' hp_gt_one))
    have hH_le_NL : H ≤ normalizer (L : Set G) := by
      intro h hHmem
      rw [Subgroup.mem_normalizer_iff]
      intro x
      have : M.Normal := inferInstance
      constructor
      · rintro ⟨hxM, hxH⟩
        refine ⟨(inferInstance : M.Normal).conj_mem _ hxM _, ?_⟩
        exact H.mul_mem (H.mul_mem hHmem hxH) (H.inv_mem hHmem)
      · rintro ⟨hcM, hcH⟩
        refine ⟨?_, ?_⟩
        · have : h⁻¹ * (h * x * h⁻¹) * h ∈ M := by
            have hin := (inferInstance : M.Normal).conj_mem (h * x * h⁻¹) hcM h⁻¹
            simpa [mul_assoc] using hin
          simpa [mul_assoc] using this
        · have : h⁻¹ * (h * x * h⁻¹) * h ∈ H :=
            H.mul_mem (H.mul_mem (H.inv_mem hHmem) hcH) hHmem
          simpa [mul_assoc] using this
    have hK'm_le_NL : K'm ≤ normalizer (L : Set G) := by
      intro k hKmem
      rw [Subgroup.mem_normalizer_iff]
      intro x
      have : M.Normal := inferInstance
      constructor
      · intro hxL
        have hxL' : x ∈ (M ⊓ K'm : Subgroup G) := hL_eq ▸ hxL
        obtain ⟨hxM, hxK'm⟩ := hxL'
        have hL_form : (M ⊓ K'm : Subgroup G) = L := hL_eq.symm
        rw [← hL_form]
        refine ⟨(inferInstance : M.Normal).conj_mem _ hxM _, ?_⟩
        exact K'm.mul_mem (K'm.mul_mem hKmem hxK'm) (K'm.inv_mem hKmem)
      · intro hL
        have hL' : k * x * k⁻¹ ∈ (M ⊓ K'm : Subgroup G) := hL_eq ▸ hL
        obtain ⟨hcM, hcKm⟩ := hL'
        have hL_form : (M ⊓ K'm : Subgroup G) = L := hL_eq.symm
        rw [← hL_form]
        refine ⟨?_, ?_⟩
        · have : k⁻¹ * (k * x * k⁻¹) * k ∈ M := by
            have hin := (inferInstance : M.Normal).conj_mem (k * x * k⁻¹) hcM k⁻¹
            simpa [mul_assoc] using hin
          simpa [mul_assoc] using this
        · have : k⁻¹ * (k * x * k⁻¹) * k ∈ K'm :=
            K'm.mul_mem (K'm.mul_mem (K'm.inv_mem hKmem) hcKm) hKmem
          simpa [mul_assoc] using this
    have hK'm_compl : IsComplement' N K'm := zi199 hK' m
    by_cases hNL_top : normalizer (L : Set G) = ⊤
    ·
      have hL_normal : L.Normal := by
        refine ⟨fun n hn g => ?_⟩
        have hg_mem : g ∈ normalizer (L : Set G) := by rw [hNL_top]; trivial
        exact (Subgroup.mem_normalizer_iff.mp hg_mem n).mp hn
      obtain ⟨g', hg'_N, h_factor_L⟩ :=
        step_factor h1 (Or.inr hQN_solv) ih hH_compl hK' hL_ne_bot
      have hL_le_Hg : L ≤ H.map (MulAut.conj g').toMonoidHom := by
        intro x hxL
        rw [Subgroup.mem_map]
        refine ⟨g'⁻¹ * x * g', ?_, ?_⟩
        ·
          have h_in_L : g'⁻¹ * x * g' ∈ L := by
            have := hL_normal.conj_mem x hxL g'⁻¹
            simpa [mul_assoc] using this
          exact hL_le_H h_in_L
        · change g' * (g'⁻¹ * x * g') * g'⁻¹ = x; group
      have hHg_sup : (H.map (MulAut.conj g').toMonoidHom) ⊔ L =
          H.map (MulAut.conj g').toMonoidHom :=
        sup_eq_left.mpr hL_le_Hg
      have hHg_eq_K'L : H.map (MulAut.conj g').toMonoidHom = K' ⊔ L := by
        rw [← hHg_sup, h_factor_L]
      have hK'_le_Hg : K' ≤ H.map (MulAut.conj g').toMonoidHom := by
        rw [hHg_eq_K'L]; exact le_sup_left
      have hHg_compl : IsComplement' N (H.map (MulAut.conj g').toMonoidHom) :=
        zi199 hH_compl g'
      have h_K'_card_eq_Hg : Nat.card ↥K' = Nat.card ↥(H.map (MulAut.conj g').toMonoidHom) :=
        hK'.symm.index_eq_card.symm.trans hHg_compl.symm.index_eq_card
      have hK'_eq_Hg : K' = H.map (MulAut.conj g').toMonoidHom :=
        Subgroup.eq_of_le_of_card_ge hK'_le_Hg h_K'_card_eq_Hg.symm.le
      refine ⟨g' * g_f, N.mul_mem hg'_N hg_f_N, ?_⟩
      have hcomp : (MulAut.conj (g' * g_f)).toMonoidHom =
            (MulAut.conj g').toMonoidHom.comp (MulAut.conj g_f).toMonoidHom := by
        ext x
        change g' * g_f * x * (g' * g_f)⁻¹ = g' * (g_f * x * g_f⁻¹) * g'⁻¹
        group
      rw [hcomp, ← Subgroup.map_map]
      exact hK'_eq_Hg.symm
    ·
      obtain ⟨n', hn'_N, h_conj⟩ :=
        step_restriction h1 (Or.inr hQN_solv) ih hH_compl hK'm_compl hH_le_NL hK'm_le_NL hNL_top
      have h_chain : K.map (MulAut.conj (m⁻¹ * n' * g_f)).toMonoidHom = K' := by
        have h1 : K.map (MulAut.conj g_f).toMonoidHom = H := rfl
        have h2 : H.map (MulAut.conj n').toMonoidHom = K'm := h_conj
        have h3 : K'm.map (MulAut.conj m⁻¹).toMonoidHom = K' := by
          rw [hK'm_def, Subgroup.map_map]
          have h_inv_comp : (MulAut.conj m⁻¹).toMonoidHom.comp (MulAut.conj m).toMonoidHom =
              MonoidHom.id G := by
            ext x
            change m⁻¹ * (m * x * m⁻¹) * m⁻¹⁻¹ = x
            group
          rw [h_inv_comp]
          ext; simp
        have hcomp : (MulAut.conj (m⁻¹ * n' * g_f)).toMonoidHom =
              (MulAut.conj m⁻¹).toMonoidHom.comp
                ((MulAut.conj n').toMonoidHom.comp (MulAut.conj g_f).toMonoidHom) := by
          ext x
          change m⁻¹ * n' * g_f * x * (m⁻¹ * n' * g_f)⁻¹ =
            m⁻¹ * (n' * (g_f * x * g_f⁻¹) * n'⁻¹) * m⁻¹⁻¹
          group
        rw [hcomp, ← Subgroup.map_map, ← Subgroup.map_map, h1, h2, h3]
      have h_g_in_sup : (m⁻¹ * n' * g_f) ∈ (N ⊔ K : Subgroup G) := by
        rw [hK.sup_eq_top]; trivial
      rw [mem_sup_of_normal_left] at h_g_in_sup
      obtain ⟨n_N, hn_N_N, k_K, hk_K_K, hg_decomp⟩ := h_g_in_sup
      refine ⟨n_N, hn_N_N, ?_⟩
      have hcomp_NK : (MulAut.conj (n_N * k_K)).toMonoidHom =
            (MulAut.conj n_N).toMonoidHom.comp (MulAut.conj k_K).toMonoidHom := by
        ext x
        change n_N * k_K * x * (n_N * k_K)⁻¹ = n_N * (k_K * x * k_K⁻¹) * n_N⁻¹
        group
      have h_K_conj_kK : K.map (MulAut.conj k_K).toMonoidHom = K := by
        ext y
        simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        constructor
        · rintro ⟨z, hzK, rfl⟩
          exact K.mul_mem (K.mul_mem hk_K_K hzK) (K.inv_mem hk_K_K)
        · intro hyK
          refine ⟨k_K⁻¹ * y * k_K, ?_, ?_⟩
          · exact K.mul_mem (K.mul_mem (K.inv_mem hk_K_K) hyK) hk_K_K
          · group
      calc K.map (MulAut.conj n_N).toMonoidHom
          = (K.map (MulAut.conj k_K).toMonoidHom).map (MulAut.conj n_N).toMonoidHom := by
              rw [h_K_conj_kK]
        _ = K.map (MulAut.conj (n_N * k_K)).toMonoidHom := by
              rw [hcomp_NK, ← Subgroup.map_map]
        _ = K.map (MulAut.conj (m⁻¹ * n' * g_f)).toMonoidHom := by rw [hg_decomp]
        _ = K' := h_chain
  ·
    have hHU : H ≤ H ⊔ M := le_sup_left
    have hK'U : K' ≤ H ⊔ M := by rw [h_factor]; exact le_sup_left
    obtain ⟨n', hn'_N, h_conj⟩ :=
      step_restriction h1 (Or.inr hQN_solv) ih hH_compl hK' hHU hK'U hHM_top
    refine ⟨n' * g_f, N.mul_mem hn'_N hg_f_N, ?_⟩
    have hcomp : (MulAut.conj (n' * g_f)).toMonoidHom =
          (MulAut.conj n').toMonoidHom.comp (MulAut.conj g_f).toMonoidHom := by
      ext x
      change n' * g_f * x * (n' * g_f)⁻¹ = n' * (g_f * x * g_f⁻¹) * n'⁻¹
      group
    rw [hcomp, ← Subgroup.map_map]
    exact h_conj
private theorem main_aux {n : ℕ} :
    ∀ {G : Type u} [Group G] [Finite G] (_hG : Nat.card G = n)
      {N : Subgroup G} [N.Normal]
      (_h1 : Nat.Coprime (Nat.card N) N.index)
      (_hSolv : Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N))
      {K K' : Subgroup G} (_hK : IsComplement' N K) (_hK' : IsComplement' N K'),
      ∃ n : G, n ∈ N ∧ K.map (MulAut.conj n).toMonoidHom = K' := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro G _ _ hG N _ h1 hSolv K K' hK hK'
    have ih_G : IH G := by
      intro G' _ _ hcard_G' N' _ h1' hSolv' K1 K2 hK1 hK2
      exact ih (Nat.card G') (hG ▸ hcard_G') rfl h1' hSolv' hK1 hK2
    rcases hSolv with hN | hGN
    · exact step_caseA h1 hN ih_G hK hK'
    · exact step_caseB h1 hGN ih_G hK hK'
end SchurZassenhausConj
theorem IsComplement'.ze160 {G : Type u} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal]
    (hN : Nat.Coprime (Nat.card N) N.index)
    (hSolv : Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N))
    {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K') :
    ∃ n : G, n ∈ N ∧ K.map (MulAut.conj n).toMonoidHom = K' :=
  SchurZassenhausConj.main_aux rfl hN hSolv hK hK'
end Subgroup
end
section
open OddOrder.Isaacs.Ch01
namespace OddOrder.Isaacs.Ch02
section
variable {G : Type*} [Group G]
def IsMinimalNormal (M : Subgroup G) : Prop :=
  M.Normal ∧ M ≠ ⊥ ∧ ∀ N : Subgroup G, N.Normal → N ≤ M → N = ⊥ ∨ N = M
theorem ze60 [Finite G] (N : Subgroup G) [N.Normal]
    (hN : N ≠ ⊥) : ∃ M : Subgroup G, IsMinimalNormal M ∧ M ≤ N := by
  classical
  suffices h : ∀ (k : ℕ) (N : Subgroup G), N.Normal → Nat.card N ≤ k → N ≠ ⊥ →
      ∃ M : Subgroup G, IsMinimalNormal M ∧ M ≤ N by
    exact h (Nat.card N) N ‹N.Normal› le_rfl hN
  intro k
  induction k with
  | zero =>
    intro N _ hcard _
    exact absurd (Nat.le_zero.mp hcard) Nat.card_pos.ne'
  | succ k ih =>
    intro N hNn hcard hNne
    by_cases hmin : ∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N
    · exact ⟨N, ⟨hNn, hNne, hmin⟩, le_rfl⟩
    · push Not at hmin
      obtain ⟨K, hKnorm, hKleN, hKne_bot, hKne_N⟩ := hmin
      have hKlt : K < N := lt_of_le_of_ne hKleN hKne_N
      have hsub : (K : Set G) ⊂ (N : Set G) := SetLike.coe_ssubset_coe.mpr hKlt
      obtain ⟨x, hxN, hxK⟩ := Set.exists_of_ssubset hsub
      have hcard_K : Nat.card K < Nat.card N := by
        have hequiv : K ≃ {n : N // (n : G) ∈ K} :=
          { toFun := fun ⟨g, hg⟩ => ⟨⟨g, hKleN hg⟩, hg⟩
            invFun := fun ⟨⟨g, _⟩, hg⟩ => ⟨g, hg⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
        rw [Nat.card_congr hequiv]
        exact Finite.card_subtype_lt (p := fun n : N => (n : G) ∈ K)
          (x := ⟨x, hxN⟩) hxK
      have hcard_K_le : Nat.card K ≤ k := by omega
      obtain ⟨M, hMmin, hMleK⟩ := ih K hKnorm hcard_K_le hKne_bot
      exact ⟨M, hMmin, hMleK.trans hKleN⟩
end
end OddOrder.Isaacs.Ch02
end
section
open scoped commutatorElement Pointwise
namespace OddOrder.Isaacs.Ch04
variable {G : Type*} [Group G]
theorem zc35
    {G : Type*} [Group G]
    (E : Subgroup G) [Group.IsSolvable ↥E] [Nontrivial ↥E] :
    ⁅E, E⁆ < E := by
  rw [← E.range_subtype, MonoidHom.range_eq_map, ← Subgroup.map_commutator,
      Subgroup.map_subtype_lt_map_subtype]
  exact Group.IsSolvable.commutator_lt_top_of_nontrivial ↥E
end OddOrder.Isaacs.Ch04
end
section
namespace OddOrder.Isaacs.Ch03
open SemidirectProduct
open scoped Pointwise
section
variable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)
instance inl_range_normal : ((inl : N →* N ⋊[φ] H)).range.Normal := by
  rw [range_inl_eq_ker_rightHom]
  infer_instance
theorem zi76 :
    ((inl : N →* N ⋊[φ] H).range).IsComplement' ((inr : H →* N ⋊[φ] H).range) := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨_, n₁, rfl⟩, ⟨_, h₁, rfl⟩⟩ ⟨⟨_, n₂, rfl⟩, ⟨_, h₂, rfl⟩⟩ heq
    have hL : (inl n₁ * inr h₁ : N ⋊[φ] H).left  = (inl n₂ * inr h₂ : N ⋊[φ] H).left  :=
      congrArg left heq
    have hR : (inl n₁ * inr h₁ : N ⋊[φ] H).right = (inl n₂ * inr h₂ : N ⋊[φ] H).right :=
      congrArg right heq
    simp only [mul_left, mul_right, left_inl, right_inl, left_inr, right_inr,
               map_one, mul_one, one_mul] at hL hR
    subst hL; subst hR; rfl
  · intro g
    exact ⟨(⟨inl g.left, g.left, rfl⟩, ⟨inr g.right, g.right, rfl⟩), inl_left_mul_inr_right g⟩
end
end OddOrder.Isaacs.Ch03
end
section
namespace OddOrder.Isaacs.Ch03
open SemidirectProduct
open scoped Pointwise
section
variable {G : Type*} [Group G]
open scoped commutatorElement in
theorem zm42 {G : Type*} [Group G]
    {M : Subgroup G} [Group.IsSolvable ↥M] (hM : OddOrder.Isaacs.Ch02.IsMinimalNormal M) :
    ∀ x ∈ M, ∀ y ∈ M, x * y = y * x := by
  have hMnormal : M.Normal := hM.1
  have hM_ne_bot : M ≠ ⊥ := hM.2.1
  have : Nontrivial ↥M := (Subgroup.nontrivial_iff_ne_bot M).mpr hM_ne_bot
  have hcomm_lt : ⁅M, M⁆ < M :=
    OddOrder.Isaacs.Ch04.zc35 M
  have hCommNormal : (⁅M, M⁆ : Subgroup G).Normal := inferInstance
  have hcomm_eq_bot : ⁅M, M⁆ = ⊥ := by
    rcases hM.2.2 ⁅M, M⁆ hCommNormal hcomm_lt.le with h | h
    · exact h
    · exact absurd h hcomm_lt.ne
  intro x hx y hy
  have hcomm_xy : ⁅x, y⁆ ∈ ⁅M, M⁆ := Subgroup.commutator_mem_commutator hx hy
  rw [hcomm_eq_bot, Subgroup.mem_bot] at hcomm_xy
  exact commutatorElement_eq_one_iff_mul_comm.mp hcomm_xy
theorem zm14
    {M : Subgroup G} [Finite ↥M] [Group.IsSolvable ↥M]
    (hM : OddOrder.Isaacs.Ch02.IsMinimalNormal M) :
    ∃ p : ℕ, p.Prime ∧ M.IsElementaryAbelian p := by
  have hMnormal : M.Normal := hM.1
  have hM_ne_bot : M ≠ ⊥ := hM.2.1
  have habel := zm42 hM
  have hMcomm : IsMulCommutative ↥M :=
    ⟨⟨fun a b => Subtype.ext (habel a a.2 b b.2)⟩⟩
  have hMnt : Nontrivial ↥M := (Subgroup.nontrivial_iff_ne_bot M).mpr hM_ne_bot
  have hM_card_pos : 1 < Nat.card ↥M := Finite.one_lt_card
  obtain ⟨p, hp_prime, hp_dvd⟩ :=
    Nat.exists_prime_and_dvd hM_card_pos.ne'
  refine ⟨p, hp_prime, ?_⟩
  have hpFact : Fact p.Prime := ⟨hp_prime⟩
  let T : Subgroup ↥M :=
    { carrier := {x | x ^ p = 1}
      one_mem' := one_pow p
      mul_mem' := by
        intro a b ha hb
        change (a * b) ^ p = 1
        change a ^ p = 1 at ha
        change b ^ p = 1 at hb
        have hcomm : Commute a b := Subtype.ext (habel a a.2 b b.2)
        rw [hcomm.mul_pow, ha, hb, one_mul]
      inv_mem' := by
        intro a ha
        change a⁻¹ ^ p = 1
        change a ^ p = 1 at ha
        rw [inv_pow, ha, inv_one] }
  have hT_char : T.Characteristic := by
    rw [Subgroup.characteristic_iff_le_comap]
    intro φ x hx
    rw [Subgroup.mem_comap]
    change (φ x) ^ p = 1
    change x ^ p = 1 at hx
    rw [← map_pow, hx, map_one]
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card' (G := ↥M) p hp_dvd
  have hx_pow : x ^ p = 1 := by
    rw [← hx_ord]; exact pow_orderOf_eq_one x
  have hx_ne_one : x ≠ 1 := by
    intro heq
    rw [heq, orderOf_one] at hx_ord
    exact hp_prime.ne_one hx_ord.symm
  have hT_ne_bot : T ≠ ⊥ := by
    intro hbot
    have hx_T : x ∈ T := hx_pow
    rw [hbot, Subgroup.mem_bot] at hx_T
    exact hx_ne_one hx_T
  have hTM_normal : (T.map M.subtype).Normal := inferInstance
  have hTM_le_M : T.map M.subtype ≤ M := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  rcases hM.2.2 (T.map M.subtype) hTM_normal hTM_le_M with hTM_bot | hTM_eq
  · exfalso
    have hT_eq_bot : T = ⊥ := by
      have : T.map M.subtype = (⊥ : Subgroup ↥M).map M.subtype := by
        rw [hTM_bot, Subgroup.map_bot]
      exact Subgroup.map_injective M.subtype_injective this
    exact hT_ne_bot hT_eq_bot
  · refine ⟨fun a b => Subtype.ext (habel a a.2 b b.2), fun y => ?_⟩
    have hy_TM : (y : G) ∈ T.map M.subtype := by
      rw [hTM_eq]; exact y.2
    obtain ⟨z, hz_T, hz_eq⟩ := hy_TM
    have hzy : z = y := Subtype.ext hz_eq
    exact hzy ▸ hz_T
end
section
variable {G : Type*} [Group G]
def IsHallSubgroup (π : Set ℕ) (H : Subgroup G) : Prop :=
  (∀ p ∈ (Nat.card H).primeFactors, p ∈ π) ∧
  (∀ p ∈ H.index.primeFactors, p ∉ π)
theorem IsHallSubgroup.zp144 {π : Set ℕ} {H : Subgroup G}
    (h : IsHallSubgroup π H) : ∀ p ∈ (Nat.card H).primeFactors, p ∈ π := h.1
theorem IsHallSubgroup.index_no_pi {π : Set ℕ} {H : Subgroup G}
    (h : IsHallSubgroup π H) : ∀ p ∈ H.index.primeFactors, p ∉ π := h.2
theorem IsHallSubgroup.bot_iff (π : Set ℕ) :
    IsHallSubgroup π (⊥ : Subgroup G) ↔ ∀ p ∈ (Nat.card G).primeFactors, p ∉ π := by
  unfold IsHallSubgroup
  rw [Subgroup.index_bot, Subgroup.card_bot, Nat.primeFactors_one]
  simp
theorem IsHallSubgroup.zb200 (π : Set ℕ) (h : Nat.card G = 1) :
    IsHallSubgroup π (⊥ : Subgroup G) := by
  rw [IsHallSubgroup.bot_iff]
  intro p hp
  rw [h, Nat.primeFactors_one] at hp
  exact absurd hp (Finset.notMem_empty p)
private theorem hall_E_strong_aux : ∀ n : ℕ,
    ∀ (G : Type*) [Group G] [Finite G] [Group.IsSolvable G],
      Nat.card G ≤ n → ∀ (π : Set ℕ),
      ∃ H : Subgroup G, IsHallSubgroup π H := by
  intro n
  induction n with
  | zero =>
    intro G _ _ _ hcard _
    exact absurd hcard (Nat.not_le_of_lt Nat.card_pos)
  | succ n ih =>
    intro G _ _ _ hcard π
    by_cases hsmall : Nat.card G ≤ n
    · exact ih G hsmall π
    · by_cases hG_one : Nat.card G = 1
      · exact ⟨⊥, IsHallSubgroup.zb200 π hG_one⟩
      ·
        have hG_nontrivial : Nontrivial G :=
          Finite.one_lt_card_iff_nontrivial.mp
            (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Nat.card_pos.ne', hG_one⟩)
        obtain ⟨M, hM, _⟩ :=
          OddOrder.Isaacs.Ch02.ze60 (⊤ : Subgroup G) top_ne_bot
        have hMnormal : M.Normal := hM.1
        have hM_ne_bot : M ≠ ⊥ := hM.2.1
        obtain ⟨_p, _hp_prime, _hp_elem⟩ := zm14 hM
        have hM_nontrivial : Nontrivial ↥M := (Subgroup.nontrivial_iff_ne_bot M).mpr hM_ne_bot
        have hM_card_ge_two : 2 ≤ Nat.card ↥M := Finite.one_lt_card
        have hquot_card : Nat.card (G ⧸ M) ≤ n := by
          have key : Nat.card G = Nat.card (G ⧸ M) * Nat.card M :=
            Subgroup.card_eq_card_quotient_mul_card_subgroup M
          have hQ_pos : 0 < Nat.card (G ⧸ M) := Nat.card_pos
          have h1 : Nat.card (G ⧸ M) * 2 ≤ Nat.card G := by
            rw [key]
            exact Nat.mul_le_mul_left _ hM_card_ge_two
          omega
        have hQuot_sol : Group.IsSolvable (G ⧸ M) := inferInstance
        obtain ⟨Hbar, hHbar⟩ := ih (G ⧸ M) hquot_card π
        set H : Subgroup G := Subgroup.comap (QuotientGroup.mk' M) Hbar with hH_def
        have hH_index : H.index = Hbar.index :=
          Hbar.index_comap_of_surjective (QuotientGroup.mk'_surjective (N := M))
        have hHbar_idx_pos : 0 < Hbar.index := Nat.pos_of_ne_zero
          (Subgroup.index_ne_zero_of_finite)
        have hH_card_eq : Nat.card H = Nat.card Hbar * Nat.card ↥M := by
          have eq1 : Nat.card H * H.index = Nat.card G := Subgroup.card_mul_index H
          have eq2 : Nat.card Hbar * Hbar.index = Nat.card (G ⧸ M) :=
            Subgroup.card_mul_index Hbar
          have eq3 : Nat.card (G ⧸ M) * Nat.card ↥M = Nat.card G :=
            (Subgroup.card_eq_card_quotient_mul_card_subgroup M).symm
          have h_eq : Nat.card H * Hbar.index = (Nat.card Hbar * Nat.card ↥M) * Hbar.index := by
            calc Nat.card H * Hbar.index
                = Nat.card H * H.index := by rw [hH_index]
              _ = Nat.card G := eq1
              _ = Nat.card (G ⧸ M) * Nat.card ↥M := eq3.symm
              _ = (Nat.card Hbar * Hbar.index) * Nat.card ↥M := by rw [eq2]
              _ = (Nat.card Hbar * Nat.card ↥M) * Hbar.index := by ring
          exact Nat.mul_right_cancel hHbar_idx_pos h_eq
        have hM_pPower : ∃ k, Nat.card ↥M = _p ^ k := by
          have : Fact _p.Prime := ⟨_hp_prime⟩
          have hPG : IsPGroup _p ↥M := fun x => ⟨1, by
            rw [pow_one]
            exact _hp_elem.2 x⟩
          exact IsPGroup.iff_card.mp hPG
        have hM_primes : ∀ q ∈ (Nat.card ↥M).primeFactors, q = _p := by
          obtain ⟨k, hk⟩ := hM_pPower
          intro q hq
          rw [hk] at hq
          rw [Nat.mem_primeFactors] at hq
          obtain ⟨hq_prime, hq_dvd, _⟩ := hq
          exact (Nat.prime_dvd_prime_iff_eq hq_prime _hp_prime).mp
            (hq_prime.dvd_of_dvd_pow hq_dvd)
        by_cases hp_pi : _p ∈ π
        ·
          refine ⟨H, ?_, ?_⟩
          ·
            intro q hq_pf
            rw [hH_card_eq] at hq_pf
            rw [Nat.mem_primeFactors] at hq_pf
            obtain ⟨hq_prime, hq_dvd, hq_ne0⟩ := hq_pf
            rcases hq_prime.dvd_mul.mp hq_dvd with h_in_Hbar | h_in_M
            ·
              refine hHbar.1 q ?_
              exact Nat.mem_primeFactors.mpr ⟨hq_prime, h_in_Hbar, Nat.card_pos.ne'⟩
            ·
              have hq_in_M_pf : q ∈ (Nat.card ↥M).primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hq_prime, h_in_M, Nat.card_pos.ne'⟩
              rw [hM_primes q hq_in_M_pf]
              exact hp_pi
          ·
            rw [hH_index]
            exact hHbar.2
        ·
          have hM_le_H : M ≤ H := QuotientGroup.le_comap_mk' M Hbar
          have h_card_MH : Nat.card ↥(M.subgroupOf H) = Nat.card ↥M :=
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe hM_le_H).toEquiv
          have h_disjoint : Disjoint (Nat.card ↥M).primeFactors (Nat.card Hbar).primeFactors := by
            rw [Finset.disjoint_left]
            intro q hq_M hq_Hbar
            exact hp_pi (hM_primes q hq_M ▸ hHbar.1 q hq_Hbar)
          have h_coprime_M_Hbar : Nat.Coprime (Nat.card ↥M) (Nat.card Hbar) :=
            (Nat.disjoint_primeFactors Nat.card_pos.ne' Nat.card_pos.ne').mp h_disjoint
          have h_idx_MH : (M.subgroupOf H).index = Nat.card Hbar := by
            have hMH_lag : Nat.card ↥(M.subgroupOf H) * (M.subgroupOf H).index = Nat.card ↥H :=
              Subgroup.card_mul_index (M.subgroupOf H)
            rw [h_card_MH, hH_card_eq] at hMH_lag
            have hM_pos : 0 < Nat.card ↥M := Nat.card_pos
            have : Nat.card ↥M * (M.subgroupOf H).index = Nat.card ↥M * Nat.card Hbar := by
              rw [hMH_lag, mul_comm (Nat.card Hbar)]
            exact Nat.mul_left_cancel hM_pos this
          have h_coprime_MH : Nat.Coprime (Nat.card ↥(M.subgroupOf H)) (M.subgroupOf H).index := by
            rw [h_card_MH, h_idx_MH]; exact h_coprime_M_Hbar
          have : (M.subgroupOf H).Normal := hMnormal.subgroupOf H
          obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime h_coprime_MH
          have hK_index : K.index = Nat.card ↥(M.subgroupOf H) := hK.index_eq_card
          have hK_card : Nat.card ↥K = Nat.card Hbar := by
            have := hK.card_mul_card
            rw [h_card_MH, hH_card_eq] at this
            have hM_pos : 0 < Nat.card ↥M := Nat.card_pos
            have h_eq : Nat.card ↥M * Nat.card ↥K = Nat.card ↥M * Nat.card Hbar := by
              rw [this, mul_comm]
            exact Nat.mul_left_cancel hM_pos h_eq
          have hKlift_card : Nat.card ↥(K.map H.subtype) = Nat.card Hbar := by
            rw [Subgroup.card_subtype, hK_card]
          have hKlift_index : (K.map H.subtype).index = Nat.card ↥M * Hbar.index := by
            rw [Subgroup.index_map, Subgroup.ker_subtype, sup_bot_eq, hK_index, h_card_MH,
                Subgroup.range_subtype, hH_index]
          refine ⟨K.map H.subtype, ?_, ?_⟩
          ·
            intro q hq_pf
            rw [hKlift_card] at hq_pf
            exact hHbar.1 q hq_pf
          ·
            intro q hq_pf hq_pi
            rw [hKlift_index] at hq_pf
            rw [Nat.mem_primeFactors] at hq_pf
            obtain ⟨hq_prime, hq_dvd, _⟩ := hq_pf
            rcases hq_prime.dvd_mul.mp hq_dvd with h_in_M | h_in_HbarIdx
            ·
              have hq_in_M_pf : q ∈ (Nat.card ↥M).primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hq_prime, h_in_M, Nat.card_pos.ne'⟩
              have hq_eq_p : q = _p := hM_primes q hq_in_M_pf
              rw [hq_eq_p] at hq_pi
              exact hp_pi hq_pi
            ·
              have hq_in_HbarIdx_pf : q ∈ Hbar.index.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hq_prime, h_in_HbarIdx, Subgroup.index_ne_zero_of_finite⟩
              exact hHbar.2 q hq_in_HbarIdx_pf hq_pi
theorem hall_E_exists [Finite G] [Group.IsSolvable G] (π : Set ℕ) :
    ∃ H : Subgroup G, IsHallSubgroup π H :=
  hall_E_strong_aux (Nat.card G) G le_rfl π
end
end OddOrder.Isaacs.Ch03
end
section
namespace Subgroup
variable {G : Type*} [Group G]
def IsPiSubgroup (π : Set ℕ) (N : Subgroup G) : Prop :=
  ∀ p ∈ (Nat.card N).primeFactors, p ∈ π
end Subgroup
end
section
namespace OddOrder.Isaacs.Ch03
open SemidirectProduct
open scoped Pointwise
section
variable {G : Type*} [Group G]
def IsPiGroup (π : Set ℕ) (G : Type*) [Group G] : Prop :=
  ∀ p ∈ (Nat.card G).primeFactors, p ∈ π
abbrev Subgroup.IsPiGroup (π : Set ℕ) (H : Subgroup G) : Prop :=
  H.IsPiSubgroup π
def oPiCore (π : Set ℕ) (G : Type*) [Group G] : Subgroup G :=
  ⨆ H : {H : Subgroup G // H.Normal ∧ Subgroup.IsPiGroup π H}, (H.val : Subgroup G)
instance oPiCore.normal (π : Set ℕ) (G : Type*) [Group G] : (oPiCore π G).Normal := by
  refine ⟨fun n hn g => ?_⟩
  refine Subgroup.iSup_induction _ (C := fun x => g * x * g⁻¹ ∈ oPiCore π G) hn
    ?mem ?one ?mul
  case mem =>
    rintro ⟨H, hN, _⟩ x hx
    have hHle : H ≤ oPiCore π G :=
      le_iSup (fun K : {K : Subgroup G // K.Normal ∧ Subgroup.IsPiGroup π K} =>
        (K.val : Subgroup G)) ⟨H, hN, ‹_›⟩
    exact hHle (hN.conj_mem x hx g)
  case one => simp
  case mul =>
    intro x y hx hy
    have heq : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
    rw [heq]
    exact (oPiCore π G).mul_mem hx hy
instance oPiCore.characteristic (π : Set ℕ) (G : Type*) [Group G] :
    (oPiCore π G).Characteristic := by
  rw [Subgroup.characteristic_iff_le_comap]
  intro φ
  refine iSup_le ?_
  rintro ⟨H, hHN, hHpi⟩ h hh
  rw [Subgroup.mem_comap]
  have hMapN : (H.map φ.toMonoidHom).Normal := hHN.map φ.toMonoidHom φ.surjective
  have hMapPi : Subgroup.IsPiGroup π (H.map φ.toMonoidHom) := by
    intro p hp
    have hcardEq : Nat.card ↥(H.map φ.toMonoidHom) = Nat.card ↥H :=
      Nat.card_congr (Subgroup.equivMapOfInjective H φ.toMonoidHom φ.injective).symm.toEquiv
    rw [hcardEq] at hp
    exact hHpi p hp
  have hMapMem : φ h ∈ H.map φ.toMonoidHom := ⟨h, hh, rfl⟩
  exact le_iSup (fun K : {K : Subgroup G // K.Normal ∧ Subgroup.IsPiGroup π K} =>
    (K.val : Subgroup G)) ⟨H.map φ.toMonoidHom, hMapN, hMapPi⟩ hMapMem
private def piFittingSeriesAux (π : Set ℕ) (G : Type*) [Group G] :
    ℕ → {S : Subgroup G // S.Normal}
  | 0 => ⟨⊥, inferInstance⟩
  | n + 1 =>
    let prev := piFittingSeriesAux π G n
    haveI : prev.val.Normal := prev.property
    ⟨Subgroup.comap (QuotientGroup.mk' prev.val)
        (oPiCore π (G ⧸ prev.val) ⊔ oPiCore {p | p ∉ π} (G ⧸ prev.val)),
     inferInstance⟩
def piFittingSeries (π : Set ℕ) (G : Type*) [Group G] (n : ℕ) : Subgroup G :=
  (piFittingSeriesAux π G n).val
instance piFittingSeries.normal (π : Set ℕ) (G : Type*) [Group G] (n : ℕ) :
    (piFittingSeries π G n).Normal :=
  (piFittingSeriesAux π G n).property
@[simp] theorem zp179 (π : Set ℕ) (G : Type*) [Group G] :
    piFittingSeries π G 0 = ⊥ := rfl
theorem zp180 (π : Set ℕ) (G : Type*) [Group G] (n : ℕ) :
    piFittingSeries π G (n + 1) =
      Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
        (oPiCore π (G ⧸ piFittingSeries π G n) ⊔
         oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n)) := rfl
theorem zp153 (π : Set ℕ) (G : Type*) [Group G] (n : ℕ) :
    piFittingSeries π G n ≤ piFittingSeries π G (n + 1) := by
  intro g hg
  rw [zp180, Subgroup.mem_comap]
  rw [show (QuotientGroup.mk' (piFittingSeries π G n) g : G ⧸ piFittingSeries π G n) = 1
        from (QuotientGroup.eq_one_iff g).mpr hg]
  exact (oPiCore π (G ⧸ piFittingSeries π G n) ⊔
         oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n)).one_mem
class IsPiSeparable (π : Set ℕ) (G : Type*) [Group G] : Prop where
  exists_top : ∃ n : ℕ, piFittingSeries π G n = ⊤
theorem Subgroup.IsPiGroup.le_oPiCore {G : Type*} [Group G] {π : Set ℕ} {H : Subgroup G}
    [H.Normal] (hH : Subgroup.IsPiGroup π H) : H ≤ oPiCore π G :=
  le_iSup (fun K : {K : Subgroup G // K.Normal ∧ Subgroup.IsPiGroup π K} =>
    (K.val : Subgroup G)) ⟨H, ‹_›, hH⟩
theorem Subgroup.IsPiGroup.le {G : Type*} [Group G] [Finite G] {π : Set ℕ}
    {H K : Subgroup G} (hHK : H ≤ K) (hK : Subgroup.IsPiGroup π K) :
    Subgroup.IsPiGroup π H := by
  intro p hp
  have hdvd : Nat.card ↥H ∣ Nat.card ↥K := Subgroup.card_dvd_of_le hHK
  exact hK p (Nat.primeFactors_mono hdvd Nat.card_pos.ne' hp)
theorem ze48 {G : Type*} [Group G] (π : Set ℕ)
    {H : Subgroup G} [H.Normal] (hHpi : Subgroup.IsPiGroup π H)
    (hCore : oPiCore π G = ⊥) :
    H = ⊥ := by
  rw [eq_bot_iff, ← hCore]
  exact hHpi.le_oPiCore
theorem Nat.zc37
    {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) {π : Set ℕ}
    (hnPi : ∀ p ∈ n.primeFactors, p ∈ π)
    (hmPi' : ∀ p ∈ m.primeFactors, p ∉ π) :
    Nat.Coprime n m := by
  rw [← Nat.disjoint_primeFactors hn hm, Finset.disjoint_left]
  intro p hp_n hp_m
  exact absurd (hnPi p hp_n) (hmPi' p hp_m)
theorem zh130 {G : Type*} [Group G] [Finite G] (π : Set ℕ)
    {K : Subgroup G} [K.Normal] (hKpi : Subgroup.IsPiGroup π K)
    (hKC : K ≤ Subgroup.centralizer (oPiCore π G : Set G)) :
    K ≤ Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G :=
  le_inf hKC hKpi.le_oPiCore
theorem Subgroup.IsPiGroup.subgroupOf {G : Type*} [Group G] {π : Set ℕ}
    {B K : Subgroup G} (hBK : B ≤ K) (hB : Subgroup.IsPiGroup π B) :
    Subgroup.IsPiGroup π (B.subgroupOf K) := by
  intro p hp
  have hcard : Nat.card ↥(B.subgroupOf K) = Nat.card ↥B :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hBK).toEquiv
  rw [hcard] at hp
  exact hB p hp
theorem IsPiGroup.zo201 {H : Type*} [Group H] [Finite H]
    {π : Set ℕ} (N : Subgroup H) [N.Normal]
    (hN : ∀ p ∈ (Nat.card ↥N).primeFactors, p ∈ π)
    (hQ : ∀ p ∈ (Nat.card (H ⧸ N)).primeFactors, p ∈ π) :
    IsPiGroup π H := by
  intro p hp
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N] at hp
  rw [Nat.primeFactors_mul Nat.card_pos.ne' Nat.card_pos.ne'] at hp
  rcases Finset.mem_union.mp hp with h | h
  · exact hQ p h
  · exact hN p h
theorem Subgroup.IsPiGroup.sup_of_normal {G : Type*} [Group G] [Finite G] {π : Set ℕ}
    {H K : Subgroup G} [H.Normal] [K.Normal]
    (hH : Subgroup.IsPiGroup π H) (hK : Subgroup.IsPiGroup π K) :
    Subgroup.IsPiGroup π (H ⊔ K) := by
  intro p hp
  have hcard_eq : Nat.card ↥(H ⊔ K) = Nat.card (↑H * ↑K : Set G) := by
    refine Nat.card_congr ⟨fun x => ⟨x.val, ?_⟩, fun y => ⟨y.val, ?_⟩,
        fun _ => rfl, fun _ => rfl⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_left.mp x.2
      exact ⟨a, ha, b, hb, hab⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := y.2
      rw [← hab]
      exact Subgroup.mul_mem_sup ha hb
  have hHKformula : Nat.card (↑H * ↑K : Set G) * Nat.card ↥(H ⊓ K)
      = Nat.card H * Nat.card K :=
    Subgroup.zc46 H K
  have hdvd : Nat.card ↥(H ⊔ K) ∣ Nat.card ↥H * Nat.card ↥K := by
    rw [hcard_eq]
    exact ⟨_, hHKformula.symm⟩
  have hne : Nat.card ↥H * Nat.card ↥K ≠ 0 :=
    mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  have hsubset : (Nat.card ↥(H ⊔ K)).primeFactors
      ⊆ (Nat.card ↥H * Nat.card ↥K).primeFactors :=
    Nat.primeFactors_mono hdvd hne
  rw [Nat.primeFactors_mul Nat.card_pos.ne' Nat.card_pos.ne'] at hsubset
  rcases Finset.mem_union.mp (hsubset hp) with hpH | hpK
  · exact hH p hpH
  · exact hK p hpK
theorem oPiCore.isPiGroup [Finite G] (π : Set ℕ) :
    Subgroup.IsPiGroup π (oPiCore π G) := by
  classical
  have hSubF : Fintype {H : Subgroup G // H.Normal ∧ Subgroup.IsPiGroup π H} :=
    Fintype.ofFinite _
  set p : Subgroup G → Prop := fun H => H.Normal ∧ Subgroup.IsPiGroup π H with hp_def
  have hgoal : p (oPiCore π G) := by
    change p (⨆ H : {H : Subgroup G // H.Normal ∧ Subgroup.IsPiGroup π H},
        (H.val : Subgroup G))
    have hsup : (⨆ H : {H : Subgroup G // H.Normal ∧ Subgroup.IsPiGroup π H},
        (H.val : Subgroup G)) =
        (Finset.univ : Finset {H : Subgroup G // H.Normal ∧ Subgroup.IsPiGroup π H}).sup
          (fun H => (H.val : Subgroup G)) := by
      rw [Finset.sup_eq_iSup]
      simp [iSup_pos]
    rw [hsup]
    refine Finset.sup_induction (p := p) ?_ ?_ ?_
    · refine ⟨inferInstance, ?_⟩
      intro q hq
      simp at hq
    · rintro a₁ ⟨ha₁N, ha₁Pi⟩ a₂ ⟨ha₂N, ha₂Pi⟩
      have := ha₁N
      have := ha₂N
      exact ⟨inferInstance, Subgroup.IsPiGroup.sup_of_normal ha₁Pi ha₂Pi⟩
    · intro b _
      exact ⟨b.2.1, b.2.2⟩
  exact hgoal.2
theorem Subgroup.IsPiGroup.zp77
    {G : Type*} [Group G] [Finite G] {π : Set ℕ}
    {N : Subgroup G} [N.Normal] {K : Subgroup G}
    (hMap : Subgroup.IsPiGroup π (K.map (QuotientGroup.mk' N))) :
    ∀ p ∈ (Nat.card ((↥K) ⧸ (N.subgroupOf K))).primeFactors, p ∈ π := by
  intro p hp
  rw [Subgroup.zn33 N K] at hp
  exact hMap p hp
theorem ze36
    {G : Type*} [Group G] [Finite G] [Nontrivial G] [Group.IsSolvable G] (π : Set ℕ) :
    oPiCore π G ≠ ⊥ ∨ oPiCore {p | p ∉ π} G ≠ ⊥ := by
  have hTopNeBot : (⊤ : Subgroup G) ≠ ⊥ := top_ne_bot
  obtain ⟨M, hMin, _⟩ :=
    OddOrder.Isaacs.Ch02.ze60 _ hTopNeBot
  have hMNormal : M.Normal := hMin.1
  have hM_ne_bot : M ≠ ⊥ := hMin.2.1
  obtain ⟨p, hp_prime, hElem⟩ := zm14 hMin
  have hpFact : Fact p.Prime := ⟨hp_prime⟩
  have hIsPGroup : IsPGroup p ↥M := fun x => ⟨1, by
    rw [pow_one]; exact hElem.pow_eq_one x⟩
  obtain ⟨n, hn_card⟩ := (IsPGroup.iff_card (G := ↥M)).mp hIsPGroup
  have hMnt : Nontrivial ↥M := (Subgroup.nontrivial_iff_ne_bot M).mpr hM_ne_bot
  have hM_card_gt : 1 < Nat.card ↥M := Finite.one_lt_card
  have hn_ne : n ≠ 0 := by
    intro h
    rw [h, pow_zero] at hn_card
    rw [hn_card] at hM_card_gt
    exact absurd hM_card_gt (lt_irrefl _)
  have hPF : (Nat.card ↥M).primeFactors = {p} := by
    rw [hn_card]
    exact Nat.primeFactors_prime_pow hn_ne hp_prime
  by_cases hp_pi : p ∈ π
  · left
    intro hbot
    have hM_isPi : Subgroup.IsPiGroup π M := by
      intro q hq
      rw [hPF, Finset.mem_singleton] at hq
      exact hq ▸ hp_pi
    have hMle : M ≤ oPiCore π G :=
      le_iSup (fun K : {K : Subgroup G // K.Normal ∧ Subgroup.IsPiGroup π K} =>
        (K.val : Subgroup G)) ⟨M, hMNormal, hM_isPi⟩
    have : M = ⊥ := le_antisymm (hbot ▸ hMle) bot_le
    exact hM_ne_bot this
  · right
    intro hbot
    have hM_isPi' : Subgroup.IsPiGroup {q | q ∉ π} M := by
      intro q hq
      rw [hPF, Finset.mem_singleton] at hq
      exact hq ▸ hp_pi
    have hMle : M ≤ oPiCore {q | q ∉ π} G :=
      le_iSup (fun K : {K : Subgroup G // K.Normal ∧ Subgroup.IsPiGroup {q | q ∉ π} K} =>
        (K.val : Subgroup G)) ⟨M, hMNormal, hM_isPi'⟩
    have : M = ⊥ := le_antisymm (hbot ▸ hMle) bot_le
    exact hM_ne_bot this
theorem oPiCore.zm181 {G H : Type*} [Group G] [Finite G] [Group H] (π : Set ℕ)
    (f : G →* H) (hf : Function.Surjective f) :
    (oPiCore π G).map f ≤ oPiCore π H := by
  rw [oPiCore, Subgroup.map_iSup]
  refine iSup_le ?_
  rintro ⟨K, hKN, hKpi⟩
  have hKmapN : (K.map f).Normal := hKN.map f hf
  have hKmapPi : Subgroup.IsPiGroup π (K.map f) :=
    fun p hp => hKpi p (Nat.primeFactors_mono (K.card_map_dvd f) Nat.card_pos.ne' hp)
  exact Subgroup.IsPiGroup.le_oPiCore hKmapPi
private theorem oPiCore.zm202 {G H : Type*} [Group G] [Group H]
    (π : Set ℕ) (e : G ≃* H) :
    (oPiCore π G).map (e : G →* H) ≤ oPiCore π H := by
  rw [oPiCore, Subgroup.map_le_iff_le_comap]
  refine iSup_le fun N => ?_
  rw [← Subgroup.map_le_iff_le_comap]
  have : (N.val.map (e : G →* H)).Normal := N.2.1.map _ e.surjective
  refine Subgroup.IsPiGroup.le_oPiCore fun q hq => N.2.2 q ?_
  rwa [Nat.card_congr (Subgroup.equivMapOfInjective N.val (e : G →* H) e.injective).toEquiv]
theorem oPiCore.zm203 {G H : Type*} [Group G] [Group H]
    (π : Set ℕ) (e : G ≃* H) :
    (oPiCore π G).map e = oPiCore π H := by
  refine le_antisymm (oPiCore.zm202 π e) ?_
  have h := Subgroup.map_mono (f := (e : G →* H)) (oPiCore.zm202 π e.symm)
  rwa [Subgroup.map_map,
    show ((e : G →* H).comp (e.symm : H →* G)) = MonoidHom.id H from by ext x; simp,
    Subgroup.map_id] at h
theorem oPiCore.zc167 {G H : Type*} [Group G] [Group H] [Finite H] (π : Set ℕ)
    (f : G →* H) (hf : Function.Injective f) :
    (oPiCore π H).comap f ≤ oPiCore π G := by
  have hN : ((oPiCore π H).comap f).Normal := inferInstance
  have hPi : Subgroup.IsPiGroup π ((oPiCore π H).comap f) := by
    intro p hp
    have hcard_eq : Nat.card ↥((oPiCore π H).comap f) =
        Nat.card ↥(((oPiCore π H).comap f).map f) :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ f hf).toEquiv
    have hle : ((oPiCore π H).comap f).map f ≤ oPiCore π H :=
      Subgroup.map_comap_le _ _
    have hdvd : Nat.card ↥((oPiCore π H).comap f) ∣ Nat.card ↥(oPiCore π H) := by
      rw [hcard_eq]; exact Subgroup.card_dvd_of_le hle
    exact (oPiCore.isPiGroup π) p (Nat.primeFactors_mono hdvd Nat.card_pos.ne' hp)
  exact Subgroup.IsPiGroup.le_oPiCore hPi
theorem zo108 {G : Type*} [Group G] [Finite G] (π : Set ℕ) :
    oPiCore π (G ⧸ oPiCore π G) = ⊥ := by
  let N : Subgroup G := oPiCore π G
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  let Kbar : Subgroup (G ⧸ N) := oPiCore π (G ⧸ N)
  let K : Subgroup G := Kbar.comap q
  have hN_normal : N.Normal := inferInstance
  have hK_normal : K.Normal := inferInstance
  have hN_le_K : N ≤ K := by
    intro x hx
    change q x ∈ Kbar
    rw [show q x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact Kbar.one_mem
  have hK_map : K.map q = Kbar := by
    dsimp [K, q]
    exact Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) Kbar
  have hKmap_pi : Subgroup.IsPiGroup π (K.map q) := by
    rw [hK_map]
    exact oPiCore.isPiGroup π
  have hNsub_pi : Subgroup.IsPiGroup π (N.subgroupOf K) :=
    Subgroup.IsPiGroup.subgroupOf hN_le_K (oPiCore.isPiGroup π)
  have hKquot_pi :
      ∀ p ∈ (Nat.card (↥K ⧸ N.subgroupOf K)).primeFactors, p ∈ π :=
    Subgroup.IsPiGroup.zp77 hKmap_pi
  have hK_pi : Subgroup.IsPiGroup π K :=
    IsPiGroup.zo201 (N.subgroupOf K) hNsub_pi hKquot_pi
  have hK_le_N : K ≤ N := hK_pi.le_oPiCore
  have hK_eq_N : K = N := le_antisymm hK_le_N hN_le_K
  have hN_map_bot : N.map q = ⊥ := by
    rw [Subgroup.map_eq_bot_iff N]
    dsimp [q]
    rw [QuotientGroup.ker_mk']
  calc
    Kbar = K.map q := hK_map.symm
    _ = N.map q := by rw [hK_eq_N]
    _ = ⊥ := hN_map_bot
theorem oPiCore.coprime_inf {G : Type*} [Group G] [Finite G] (π : Set ℕ) :
    oPiCore π G ⊓ oPiCore {p | p ∉ π} G = ⊥ := by
  apply Disjoint.eq_bot
  apply Subgroup.disjoint_of_coprime_natCard
  exact Nat.zc37
    Nat.card_pos.ne' Nat.card_pos.ne'
    (oPiCore.isPiGroup π) (oPiCore.isPiGroup _)
private theorem zd109 {Q : Type*} [Group Q] [Finite Q] (π : Set ℕ)
    {A B : Subgroup Q} [hAN : A.Normal] [hBN : B.Normal]
    (hA : Subgroup.IsPiGroup π A) (hB : Subgroup.IsPiGroup {p | p ∉ π} B)
    (hAB : A ⊓ B = ⊥) {x : Q} (hx : x ∈ A ⊔ B) :
    ∃ k₁ k₂ : ℤ, k₁ + k₂ = 1 ∧ x^k₁ ∈ A ∧ x^k₂ ∈ B := by
  obtain ⟨aA, haA, bB, hbB, hxeq⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  have hdis : Disjoint A B := disjoint_iff.mpr hAB
  have hcomm : Commute aA bB :=
    Subgroup.commute_of_normal_of_disjoint A B hAN hBN hdis aA bB haA hbB
  have hm_dvd : orderOf aA ∣ Nat.card ↥A := A.orderOf_dvd_natCard haA
  have hn_dvd : orderOf bB ∣ Nat.card ↥B := B.orderOf_dvd_natCard hbB
  have hm_pi : ∀ p ∈ (orderOf aA).primeFactors, p ∈ π := fun p hp =>
    hA p (Nat.primeFactors_mono hm_dvd Nat.card_pos.ne' hp)
  have hn_pi' : ∀ p ∈ (orderOf bB).primeFactors, p ∉ π := fun p hp =>
    hB p (Nat.primeFactors_mono hn_dvd Nat.card_pos.ne' hp)
  have hcop : (orderOf aA).Coprime (orderOf bB) :=
    Nat.zc37
      (orderOf_pos aA).ne' (orderOf_pos bB).ne' hm_pi hn_pi'
  have hbezout : (orderOf aA : ℤ) * (orderOf aA).gcdA (orderOf bB) +
      (orderOf bB : ℤ) * (orderOf aA).gcdB (orderOf bB) = 1 := by
    have h := Nat.gcd_eq_gcd_ab (orderOf aA) (orderOf bB)
    have hg : Nat.gcd (orderOf aA) (orderOf bB) = 1 := hcop
    rw [hg, Nat.cast_one] at h
    linarith
  refine ⟨(orderOf bB : ℤ) * (orderOf aA).gcdB (orderOf bB),
          (orderOf aA : ℤ) * (orderOf aA).gcdA (orderOf bB), ?_, ?_, ?_⟩
  · linarith
  · rw [show x = aA * bB from hxeq.symm, hcomm.mul_zpow]
    have hb_pow : bB ^ ((orderOf bB : ℤ) * (orderOf aA).gcdB (orderOf bB)) = 1 := by
      rw [zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    rw [hb_pow, mul_one]
    exact A.zpow_mem haA _
  · rw [show x = aA * bB from hxeq.symm, hcomm.mul_zpow]
    have ha_pow : aA ^ ((orderOf aA : ℤ) * (orderOf aA).gcdA (orderOf bB)) = 1 := by
      rw [zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    rw [ha_pow, one_mul]
    exact B.zpow_mem hbB _
private lemma zi122 (π : Set ℕ) {G : Type*} [Group G] [Finite G]
    {F : Subgroup G} [F.Normal] {H : Subgroup G} [H.Normal] (_hFH : F ≤ H)
    (hH_pi : Subgroup.IsPiGroup π (H.map (QuotientGroup.mk' F)))
    {N : Subgroup G} {F' : Subgroup ↥N} [F'.Normal]
    (hF'_le : F.subgroupOf N ≤ F') :
    (H.subgroupOf N).map (QuotientGroup.mk' F') ≤ oPiCore π (↥N ⧸ F') := by
  apply Subgroup.IsPiGroup.le_oPiCore
  intro p hp
  set S : Subgroup ↥N := H.subgroupOf N with hS_def
  let φ : ↥S →* G ⧸ F := (QuotientGroup.mk' F).comp (N.subtype.comp S.subtype)
  have hφ_range : φ.range ≤ H.map (QuotientGroup.mk' F) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨x.val.val, x.property, rfl⟩
  have hφ_ker : φ.ker = (F.subgroupOf N).subgroupOf S := by
    ext x
    simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
               QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have h_T_eq : Nat.card ↥(S.map (QuotientGroup.mk' F')) = Nat.card (↥S ⧸ F'.subgroupOf S) :=
    (Subgroup.zn33 F' S).symm
  have hKK' : (F.subgroupOf N).subgroupOf S ≤ F'.subgroupOf S := fun x hx => hF'_le hx
  have h_quot_dvd : Nat.card (↥S ⧸ F'.subgroupOf S) ∣
      Nat.card (↥S ⧸ (F.subgroupOf N).subgroupOf S) := by
    apply Subgroup.card_dvd_of_surjective
      (QuotientGroup.map ((F.subgroupOf N).subgroupOf S) (F'.subgroupOf S) (MonoidHom.id ↥S)
        (fun x hx => by simpa using hKK' hx))
    apply QuotientGroup.map_surjective_of_surjective
    exact QuotientGroup.mk_surjective
  have h_ker_eq : Nat.card (↥S ⧸ (F.subgroupOf N).subgroupOf S) = Nat.card (↥S ⧸ φ.ker) := by
    rw [hφ_ker]
  have h_first_iso : Nat.card (↥S ⧸ φ.ker) = Nat.card ↥φ.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have h_range_dvd : Nat.card ↥φ.range ∣ Nat.card ↥(H.map (QuotientGroup.mk' F)) :=
    Subgroup.card_dvd_of_le hφ_range
  have hT_dvd : Nat.card ↥(S.map (QuotientGroup.mk' F')) ∣
      Nat.card ↥(H.map (QuotientGroup.mk' F)) := by
    calc Nat.card ↥(S.map (QuotientGroup.mk' F'))
        = Nat.card (↥S ⧸ F'.subgroupOf S) := h_T_eq
      _ ∣ Nat.card (↥S ⧸ (F.subgroupOf N).subgroupOf S) := h_quot_dvd
      _ = Nat.card (↥S ⧸ φ.ker) := h_ker_eq
      _ = Nat.card ↥φ.range := h_first_iso
      _ ∣ Nat.card ↥(H.map (QuotientGroup.mk' F)) := h_range_dvd
  exact hH_pi p (Nat.primeFactors_mono hT_dvd Nat.card_pos.ne' hp)
private theorem zp123 (π : Set ℕ) (G : Type*) [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] : ∀ n,
    (piFittingSeries π G n).map (QuotientGroup.mk' N) ≤ piFittingSeries π (G ⧸ N) n := by
  intro n
  induction n with
  | zero => simp [zp179, Subgroup.map_bot]
  | succ n ih =>
    intro x hx
    obtain ⟨g, hg, rfl⟩ := hx
    have hg' : (QuotientGroup.mk' (piFittingSeries π G n)) g ∈
        oPiCore π (G ⧸ piFittingSeries π G n) ⊔
        oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n) := by
      rw [zp180] at hg
      exact Subgroup.mem_comap.mp hg
    have hH_le : piFittingSeries π G n ≤
        (piFittingSeries π (G ⧸ N) n).comap (QuotientGroup.mk' N) := by
      intro y hy
      rw [Subgroup.mem_comap]
      exact ih ⟨y, hy, rfl⟩
    set Q : G ⧸ piFittingSeries π G n →* (G ⧸ N) ⧸ piFittingSeries π (G ⧸ N) n :=
      QuotientGroup.map _ _ (QuotientGroup.mk' N) hH_le with hQ_def
    have hQsurj : Function.Surjective Q := by
      apply QuotientGroup.map_surjective_of_surjective
      exact (QuotientGroup.mk_surjective).comp (QuotientGroup.mk'_surjective N)
    have hQ_eq : (QuotientGroup.mk' (piFittingSeries π (G ⧸ N) n)) ((QuotientGroup.mk' N) g) =
        Q ((QuotientGroup.mk' (piFittingSeries π G n)) g) := by
      simp [hQ_def]
    rw [zp180, Subgroup.mem_comap, hQ_eq]
    have hMapSup : (oPiCore π (G ⧸ piFittingSeries π G n) ⊔
        oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n)).map Q ≤
        oPiCore π ((G ⧸ N) ⧸ piFittingSeries π (G ⧸ N) n) ⊔
        oPiCore {p | p ∉ π} ((G ⧸ N) ⧸ piFittingSeries π (G ⧸ N) n) := by
      rw [Subgroup.map_sup]
      exact sup_le_sup (oPiCore.zm181 π Q hQsurj)
                       (oPiCore.zm181 {p | p ∉ π} Q hQsurj)
    exact hMapSup ⟨_, hg', rfl⟩
instance quotient_isPiSeparable (π : Set ℕ) (G : Type*) [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsPiSeparable π G] : IsPiSeparable π (G ⧸ N) where
  exists_top := by
    obtain ⟨n, hn⟩ := IsPiSeparable.exists_top (π := π) (G := G)
    refine ⟨n, ?_⟩
    have hmap := zp123 π G N n
    rw [hn, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)] at hmap
    exact top_le_iff.mp hmap
private theorem zp101 (π : Set ℕ)
    (G : Type*) [Group G] [Finite G] (N : Subgroup G) : ∀ n,
    (piFittingSeries π G n).subgroupOf N ≤ piFittingSeries π N n := by
  intro n
  induction n with
  | zero =>
    rw [zp179, Subgroup.bot_subgroupOf, zp179]
  | succ n ih =>
    intro x hx
    have hFn_normal : (piFittingSeries π G n).Normal := piFittingSeries.normal π G n
    have hF'n_normal : (piFittingSeries π N n).Normal := piFittingSeries.normal π N n
    rw [Subgroup.mem_subgroupOf, zp180, Subgroup.mem_comap] at hx
    obtain ⟨k₁, k₂, hsum, hk₁mem, hk₂mem⟩ :=
      zd109 π (oPiCore.isPiGroup π) (oPiCore.isPiGroup _)
        (oPiCore.coprime_inf π) hx
    rw [zp180, Subgroup.mem_comap]
    have hx_zpow : x = x^k₁ * x^k₂ := by
      rw [← zpow_add, hsum, zpow_one]
    rw [hx_zpow, map_mul]
    have hF_le_Hπ : piFittingSeries π G n ≤
        Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
          (oPiCore π (G ⧸ piFittingSeries π G n)) := by
      calc
        piFittingSeries π G n = (QuotientGroup.mk' (piFittingSeries π G n)).ker :=
          (QuotientGroup.ker_mk' _).symm
        _ ≤ Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
            (oPiCore π (G ⧸ piFittingSeries π G n)) :=
          Subgroup.ker_le_comap _ _
    have hF_le_Hπ' : piFittingSeries π G n ≤
        Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
          (oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n)) := by
      calc
        piFittingSeries π G n = (QuotientGroup.mk' (piFittingSeries π G n)).ker :=
          (QuotientGroup.ker_mk' _).symm
        _ ≤ Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
            (oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n)) :=
          Subgroup.ker_le_comap _ _
    have hHπ_image_eq : (Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
          (oPiCore π (G ⧸ piFittingSeries π G n))).map
          (QuotientGroup.mk' (piFittingSeries π G n)) =
        oPiCore π (G ⧸ piFittingSeries π G n) := by
      rw [Subgroup.map_comap_eq,
          MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)]
      exact top_inf_eq _
    have hHπ'_image_eq : (Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
          (oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n))).map
          (QuotientGroup.mk' (piFittingSeries π G n)) =
        oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n) := by
      rw [Subgroup.map_comap_eq,
          MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)]
      exact top_inf_eq _
    have hHπ_pi : Subgroup.IsPiGroup π
        ((Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
          (oPiCore π (G ⧸ piFittingSeries π G n))).map
          (QuotientGroup.mk' (piFittingSeries π G n))) := by
      rw [hHπ_image_eq]; exact oPiCore.isPiGroup π
    have hHπ'_pi : Subgroup.IsPiGroup {p | p ∉ π}
        ((Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
          (oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n))).map
          (QuotientGroup.mk' (piFittingSeries π G n))) := by
      rw [hHπ'_image_eq]; exact oPiCore.isPiGroup _
    have hT1 : ((Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
        (oPiCore π (G ⧸ piFittingSeries π G n))).subgroupOf N).map
        (QuotientGroup.mk' (piFittingSeries π N n)) ≤
        oPiCore π (↥N ⧸ piFittingSeries π N n) :=
      zi122 π hF_le_Hπ hHπ_pi ih
    have hT2 : ((Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
        (oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n))).subgroupOf N).map
        (QuotientGroup.mk' (piFittingSeries π N n)) ≤
        oPiCore {p | p ∉ π} (↥N ⧸ piFittingSeries π N n) :=
      zi122 {p | p ∉ π} hF_le_Hπ' hHπ'_pi ih
    have hy1_in : x^k₁ ∈ (Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
        (oPiCore π (G ⧸ piFittingSeries π G n))).subgroupOf N := by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap, Subgroup.coe_zpow, map_zpow]
      exact hk₁mem
    have hy2_in : x^k₂ ∈ (Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
        (oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n))).subgroupOf N := by
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap, Subgroup.coe_zpow, map_zpow]
      exact hk₂mem
    exact Subgroup.mul_mem_sup
      (hT1 ⟨x^k₁, hy1_in, rfl⟩)
      (hT2 ⟨x^k₂, hy2_in, rfl⟩)
theorem Subgroup.zi93 (π : Set ℕ)
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [IsPiSeparable π G] :
    IsPiSeparable π ↥N where
  exists_top := by
    obtain ⟨n, hn⟩ := IsPiSeparable.exists_top (π := π) (G := G)
    refine ⟨n, ?_⟩
    have hle := zp101 π G N n
    rw [hn, Subgroup.top_subgroupOf] at hle
    exact top_le_iff.mp hle
instance normalSubgroup_isPiSeparable (π : Set ℕ) (G : Type*) [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsPiSeparable π G] : IsPiSeparable π ↥N :=
  Subgroup.zi93 π N
theorem zp124 (π : Set ℕ) {G : Type*} [Group G] (n : ℕ) :
    piFittingSeries π G n < piFittingSeries π G (n + 1) ↔
      (oPiCore π (G ⧸ piFittingSeries π G n) ⊔
        oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n)) ≠ ⊥ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · intro h_sup_bot
    apply ne_of_lt h
    rw [zp180, h_sup_bot]
    rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
  · refine lt_of_le_of_ne (zp153 π G n) ?_
    intro h_eq
    apply h
    have hSurj : Function.Surjective (QuotientGroup.mk' (piFittingSeries π G n)) :=
      QuotientGroup.mk'_surjective _
    apply Subgroup.comap_injective hSurj
    rw [MonoidHom.comap_bot, QuotientGroup.ker_mk', ← zp180, h_eq]
end
end OddOrder.Isaacs.Ch03
end
section
instance SemidirectProduct.finite {N G : Type*} [Group N] [Group G] [Finite N] [Finite G]
    {φ : G →* MulAut N} : Finite (N ⋊[φ] G) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm
end
section
namespace OddOrder.Isaacs.Ch03
open scoped Pointwise
section
variable {G : Type*} [Group G]
private theorem zo19
    {G : Type*} [Group G] [Finite G] (π : Set ℕ)
    (hbot : oPiCore π G = ⊥) :
    oPiCore π (G ⧸ (⊥ : Subgroup G)) = ⊥ := by
  let q : G →* G ⧸ (⊥ : Subgroup G) := QuotientGroup.mk' (⊥ : Subgroup G)
  have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hq_inj : Function.Injective q := by
    have hker : q.ker = ⊥ := by
      dsimp [q]
      exact QuotientGroup.ker_mk' (⊥ : Subgroup G)
    exact (MonoidHom.ker_eq_bot_iff q).mp hker
  apply Subgroup.comap_injective hq_surj
  apply le_antisymm
  · rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
    exact (oPiCore.zc167 π q hq_inj).trans (le_of_eq hbot)
  · rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
    exact bot_le
theorem zo61
    {G : Type*} [Group G] [Finite G] (π : Set ℕ) [Nontrivial G] [IsPiSeparable π G] :
    (oPiCore π G ⊔ oPiCore {p | p ∉ π} G) ≠ ⊥ := by
  have hF1_ne_bot : piFittingSeries π G 1 ≠ ⊥ := by
    intro hF1
    obtain ⟨n, hn⟩ := IsPiSeparable.exists_top (π := π) (G := G)
    have hQsup_bot : (oPiCore π (G ⧸ (⊥ : Subgroup G)) ⊔
        oPiCore {p | p ∉ π} (G ⧸ (⊥ : Subgroup G))) = ⊥ := by
      apply Subgroup.comap_injective (QuotientGroup.mk'_surjective (⊥ : Subgroup G))
      rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
      exact hF1
    have h_all_bot : ∀ n, piFittingSeries π G n = ⊥ := by
      intro n
      induction n with
      | zero =>
        exact zp179 π G
      | succ n ih =>
        let e : G ⧸ piFittingSeries π G n ≃* G ⧸ (⊥ : Subgroup G) :=
          QuotientGroup.quotientMulEquivOfEq ih
        let Sₙ : Subgroup (G ⧸ piFittingSeries π G n) :=
          oPiCore π (G ⧸ piFittingSeries π G n) ⊔
            oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n)
        have hSₙ_map : Sₙ.map e.toMonoidHom =
            oPiCore π (G ⧸ (⊥ : Subgroup G)) ⊔
              oPiCore {p | p ∉ π} (G ⧸ (⊥ : Subgroup G)) := by
          dsimp [Sₙ, e]
          rw [Subgroup.map_sup, oPiCore.zm203 π,
            oPiCore.zm203 {p | p ∉ π}]
        have hSₙ_bot : Sₙ = ⊥ := by
          refine (Subgroup.map_eq_bot_iff_of_injective (f := e.toMonoidHom)
            (H := Sₙ) e.injective).mp ?_
          rw [hSₙ_map, hQsup_bot]
        rw [zp180]
        change Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n)) Sₙ = ⊥
        rw [hSₙ_bot, MonoidHom.comap_bot, QuotientGroup.ker_mk', ih]
    have htop_bot : (⊤ : Subgroup G) = ⊥ := by
      rw [← hn, h_all_bot n]
    exact top_ne_bot htop_bot
  have hF0_lt : piFittingSeries π G 0 < piFittingSeries π G 1 := by
    refine lt_of_le_of_ne (zp153 π G 0) ?_
    intro hEq
    exact hF1_ne_bot (by rw [← hEq, zp179])
  have hQsup0 :=
    (zp124 π (G := G) 0).mp hF0_lt
  have hQsup : (oPiCore π (G ⧸ (⊥ : Subgroup G)) ⊔
      oPiCore {p | p ∉ π} (G ⧸ (⊥ : Subgroup G))) ≠ ⊥ := by
    exact hQsup0
  intro hsup_bot
  have hπ_bot : oPiCore π G = ⊥ := by
    apply le_antisymm ?_ bot_le
    rw [← hsup_bot]
    exact le_sup_left
  have hπ'_bot : oPiCore {p | p ∉ π} G = ⊥ := by
    apply le_antisymm ?_ bot_le
    rw [← hsup_bot]
    exact le_sup_right
  have hQπ_bot : oPiCore π (G ⧸ (⊥ : Subgroup G)) = ⊥ :=
    zo19 π hπ_bot
  have hQπ'_bot : oPiCore {p | p ∉ π} (G ⧸ (⊥ : Subgroup G)) = ⊥ :=
    zo19 {p | p ∉ π} hπ'_bot
  exact hQsup (by rw [hQπ_bot, hQπ'_bot, bot_sup_eq])
theorem ze5
    {G : Type*} [Group G] [Finite G] (π : Set ℕ) [Nontrivial G] [IsPiSeparable π G] :
    oPiCore π G ≠ ⊥ ∨ oPiCore {p | p ∉ π} G ≠ ⊥ := by
  have hsup := zo61 (G := G) π
  by_cases hπ : oPiCore π G = ⊥
  · right
    intro hπ'
    exact hsup (by rw [hπ, hπ', bot_sup_eq])
  · exact Or.inl hπ
end
end OddOrder.Isaacs.Ch03
end
section
namespace OddOrder.Isaacs.Ch03
open SemidirectProduct
open scoped Pointwise
section
variable {G : Type*} [Group G]
instance isPiSeparable_of_isSolvable (π : Set ℕ) (G : Type*) [Group G] [Finite G]
    [Group.IsSolvable G] :
    IsPiSeparable π G where
  exists_top := by
    classical
    suffices h : ∀ (k : ℕ) (n : ℕ),
        Nat.card G ≤ Nat.card (piFittingSeries π G n) + k →
        ∃ m, piFittingSeries π G m = ⊤ from
      h (Nat.card G) 0 (by simp)
    intro k
    induction k with
    | zero =>
      intro n hk
      refine ⟨n, ?_⟩
      have hle : piFittingSeries π G n ≤ (⊤ : Subgroup G) := le_top
      apply Subgroup.eq_of_le_of_card_ge hle
      have hcardTop : Nat.card ↥(⊤ : Subgroup G) = Nat.card G :=
        Nat.card_congr Subgroup.topEquiv.toEquiv
      omega
    | succ k ih =>
      intro n hk
      by_cases h_top : piFittingSeries π G n = ⊤
      · exact ⟨n, h_top⟩
      · have hFn_lt_top : piFittingSeries π G n < ⊤ := lt_of_le_of_ne le_top h_top
        have : Nontrivial (G ⧸ piFittingSeries π G n) := by
          rw [QuotientGroup.nontrivial_iff]
          exact ne_of_lt hFn_lt_top
        have : Group.IsSolvable (G ⧸ piFittingSeries π G n) := inferInstance
        have hOplus : oPiCore π (G ⧸ piFittingSeries π G n) ⊔
            oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n) ≠ ⊥ := by
          rcases ze36 (G := G ⧸ piFittingSeries π G n) π with
            hπ | hπ'
          · intro h; exact hπ (le_bot_iff.mp (h ▸ le_sup_left))
          · intro h; exact hπ' (le_bot_iff.mp (h ▸ le_sup_right))
        have hFn_lt : piFittingSeries π G n < piFittingSeries π G (n + 1) :=
          (zp124 π n).mpr hOplus
        have hcard_lt : Nat.card (piFittingSeries π G n) <
            Nat.card (piFittingSeries π G (n + 1)) := by
          rcases lt_iff_le_and_ne.mp hFn_lt with ⟨hle, hne⟩
          refine lt_of_le_of_ne (Subgroup.card_le_of_le hle) ?_
          intro hcard_eq
          exact hne (Subgroup.eq_of_le_of_card_ge hle (le_of_eq hcard_eq.symm))
        apply ih (n + 1)
        omega
theorem Subgroup.zm71 {G : Type*} [Group G]
    {B C : Subgroup G} [B.Normal] (hBC : B < C) :
    C.map (QuotientGroup.mk' B) ≠ ⊥ := by
  intro h
  have hCleB : C ≤ B := by
    intro c hc
    have hmem : (QuotientGroup.mk' B) c ∈ C.map (QuotientGroup.mk' B) := ⟨c, hc, rfl⟩
    rw [h, Subgroup.mem_bot] at hmem
    rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmem
  exact absurd hCleB (fun hCB => (lt_irrefl _) (hBC.trans_le hCB))
theorem zh110 {G : Type*} [Group G] (π : Set ℕ)
    (h_not_le : ¬ Subgroup.centralizer (oPiCore π G : Set G) ≤ oPiCore π G) :
    Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G <
      Subgroup.centralizer (oPiCore π G : Set G) := by
  refine lt_of_le_of_ne inf_le_left ?_
  intro h
  apply h_not_le
  rw [show Subgroup.centralizer (oPiCore π G : Set G) =
       Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G from h.symm]
  exact inf_le_right
theorem zh72
    {G : Type*} [Group G] [Finite G] (π : Set ℕ)
    {K : Subgroup G} [K.Normal]
    (hKle : K ≤ Subgroup.centralizer (oPiCore π G : Set G))
    (hBle : Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G ≤ K)
    (hQpi : ∀ p ∈ (Nat.card ((↥K) ⧸
        (Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G).subgroupOf K)).primeFactors,
      p ∈ π)
    (hStrict : Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G < K) :
    False := by
  have hBpi : Subgroup.IsPiGroup π
      (Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G) :=
    Subgroup.IsPiGroup.le inf_le_right (oPiCore.isPiGroup π)
  have hBsubpi : Subgroup.IsPiGroup π
      ((Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G).subgroupOf K) :=
    Subgroup.IsPiGroup.subgroupOf hBle hBpi
  have hKpi : Subgroup.IsPiGroup π K := fun p hp =>
    IsPiGroup.zo201 _ hBsubpi hQpi p hp
  have hKle_B := zh130 π hKpi hKle
  exact absurd hKle_B (lt_irrefl _ ∘ hStrict.trans_le)
private theorem zh145
    {G : Type*} [Group G] [Finite G] (π : Set ℕ)
    (h_not_le : ¬ Subgroup.centralizer (oPiCore π G : Set G) ≤ oPiCore π G)
    (hCπ : oPiCore π ↥((Subgroup.centralizer (oPiCore π G : Set G)).map
        (QuotientGroup.mk' (Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G))) ≠ ⊥) :
    False := by
  set O : Subgroup G := oPiCore π G with hO_def
  set C : Subgroup G := Subgroup.centralizer (O : Set G) with hC_def
  set B : Subgroup G := C ⊓ O with hB_def
  have hO_normal : O.Normal := inferInstance
  have hC_normal : C.Normal := Subgroup.normal_centralizer
  have hB_normal : B.Normal := by rw [hB_def]; infer_instance
  have hBC_lt : B < C := zh110 π h_not_le
  set CB : Subgroup (G ⧸ B) := C.map (QuotientGroup.mk' B) with hCB_def
  have hCB_normal : CB.Normal := hC_normal.map _ QuotientGroup.mk_surjective
  set K_quot : Subgroup ↥CB := oPiCore π ↥CB
  have hKq_norm : K_quot.Normal := inferInstance
  have hKq_char : K_quot.Characteristic := inferInstance
  set K_GB : Subgroup (G ⧸ B) := K_quot.map CB.subtype with hKGB_def
  have hKGB_norm : K_GB.Normal := inferInstance
  set K : Subgroup G := K_GB.comap (QuotientGroup.mk' B) with hK_def
  have hK_norm : K.Normal := inferInstance
  have hKGB_le_CB : K_GB ≤ CB := by
    have hRangEq : CB = (⊤ : Subgroup ↥CB).map CB.subtype := by
      rw [← MonoidHom.range_eq_map]; exact CB.range_subtype.symm
    rw [hRangEq]; exact Subgroup.map_mono le_top
  have hKle_C : K ≤ C := Subgroup.zc118 inf_le_left hKGB_le_CB
  have hBle_K : B ≤ K := by
    intro x hx
    simp only [hK_def, Subgroup.mem_comap]
    rw [show (QuotientGroup.mk' B) x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact K_GB.one_mem
  have hBK_lt : B < K := by
    refine lt_of_le_of_ne hBle_K ?_
    intro hBKeq
    apply hCπ
    have hKGB_bot : K_GB = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, hxy⟩ := QuotientGroup.mk_surjective y
      rw [← hxy] at hy ⊢
      have hx_K : x ∈ K := Subgroup.mem_comap.mpr hy
      rw [← hBKeq] at hx_K
      exact (QuotientGroup.eq_one_iff x).mpr hx_K
    apply Subgroup.map_injective CB.subtype_injective
    rw [Subgroup.map_bot]
    exact hKGB_bot
  have hQpi : ∀ p ∈ (Nat.card ((↥K) ⧸ (B.subgroupOf K))).primeFactors, p ∈ π := by
    intro p hp
    rw [Subgroup.zn33 B K] at hp
    have hKmap_eq : K.map (QuotientGroup.mk' B) = K_GB :=
      Subgroup.map_comap_eq_self_of_surjective QuotientGroup.mk_surjective K_GB
    rw [hKmap_eq] at hp
    have hcard : Nat.card ↥K_GB = Nat.card ↥K_quot :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective K_quot CB.subtype CB.subtype_injective).symm.toEquiv
    rw [hcard] at hp
    exact (oPiCore.isPiGroup (G := ↥CB) π) p hp
  exact zh72 π hKle_C hBle_K hQpi hBK_lt
private theorem zh139
    {G : Type*} [Group G] [Finite G] (π : Set ℕ)
    (hπ' : oPiCore {p | p ∉ π} G = ⊥)
    (h_not_le : ¬ Subgroup.centralizer (oPiCore π G : Set G) ≤ oPiCore π G)
    (hCπ' : oPiCore {p | p ∉ π} ↥((Subgroup.centralizer (oPiCore π G : Set G)).map
        (QuotientGroup.mk' (Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G))) ≠ ⊥) :
    False := by
  set O : Subgroup G := oPiCore π G with hO_def
  set C : Subgroup G := Subgroup.centralizer (O : Set G) with hC_def
  set B : Subgroup G := C ⊓ O with hB_def
  have hO_normal : O.Normal := inferInstance
  have hC_normal : C.Normal := Subgroup.normal_centralizer
  have hB_normal : B.Normal := by rw [hB_def]; infer_instance
  have hBC_lt : B < C := zh110 π h_not_le
  set CB : Subgroup (G ⧸ B) := C.map (QuotientGroup.mk' B) with hCB_def
  have hCB_normal : CB.Normal := hC_normal.map _ QuotientGroup.mk_surjective
  set K_quot : Subgroup ↥CB := oPiCore {p | p ∉ π} ↥CB
  have hKq_norm : K_quot.Normal := inferInstance
  have hKq_char : K_quot.Characteristic := inferInstance
  set K_GB : Subgroup (G ⧸ B) := K_quot.map CB.subtype with hKGB_def
  have hKGB_norm : K_GB.Normal := inferInstance
  set K : Subgroup G := K_GB.comap (QuotientGroup.mk' B) with hK_def
  have hK_norm : K.Normal := inferInstance
  have hKGB_le_CB : K_GB ≤ CB := by
    have hRangEq : CB = (⊤ : Subgroup ↥CB).map CB.subtype := by
      rw [← MonoidHom.range_eq_map]; exact CB.range_subtype.symm
    rw [hRangEq]; exact Subgroup.map_mono le_top
  have hKle_C : K ≤ C := Subgroup.zc118 inf_le_left hKGB_le_CB
  have hBle_K : B ≤ K := by
    intro x hx
    simp only [hK_def, Subgroup.mem_comap]
    rw [show (QuotientGroup.mk' B) x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact K_GB.one_mem
  have hBK_lt : B < K := by
    refine lt_of_le_of_ne hBle_K ?_
    intro hBKeq
    apply hCπ'
    have hKGB_bot : K_GB = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, hxy⟩ := QuotientGroup.mk_surjective y
      rw [← hxy] at hy ⊢
      have hx_K : x ∈ K := Subgroup.mem_comap.mpr hy
      rw [← hBKeq] at hx_K
      exact (QuotientGroup.eq_one_iff x).mpr hx_K
    apply Subgroup.map_injective CB.subtype_injective
    rw [Subgroup.map_bot]
    exact hKGB_bot
  have hBpi : Subgroup.IsPiGroup π B :=
    Subgroup.IsPiGroup.le inf_le_right (oPiCore.isPiGroup π)
  have hBsub_pi : Subgroup.IsPiGroup π (B.subgroupOf K) :=
    Subgroup.IsPiGroup.subgroupOf hBle_K hBpi
  have hKBindex_pi' : ∀ p ∈ (B.subgroupOf K).index.primeFactors, p ∉ π := by
    intro p hp
    have hindex_eq : (B.subgroupOf K).index = Nat.card ↥K_GB := by
      change Nat.card (↥K ⧸ (B.subgroupOf K)) = _
      rw [Subgroup.zn33 B K]
      have hKmap_eq : K.map (QuotientGroup.mk' B) = K_GB :=
        Subgroup.map_comap_eq_self_of_surjective QuotientGroup.mk_surjective K_GB
      rw [hKmap_eq]
    rw [hindex_eq] at hp
    have hcard : Nat.card ↥K_GB = Nat.card ↥K_quot :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective K_quot CB.subtype CB.subtype_injective).symm.toEquiv
    rw [hcard] at hp
    exact (oPiCore.isPiGroup (G := ↥CB) {p | p ∉ π}) p hp
  have hBsub_K_normal : (B.subgroupOf K).Normal := inferInstance
  have hCoprime : Nat.Coprime (Nat.card ↥(B.subgroupOf K)) (B.subgroupOf K).index :=
    Nat.zc37 Nat.card_pos.ne'
      Subgroup.index_ne_zero_of_finite hBsub_pi hKBindex_pi'
  obtain ⟨H', hH'_compl⟩ :=
    Subgroup.exists_right_complement'_of_coprime (N := B.subgroupOf K) hCoprime
  have hCommute : ∀ n ∈ B.subgroupOf K, ∀ h ∈ H', n * h = h * n := by
    intro n hn h _
    apply Subtype.ext
    change n.val * h.val = h.val * n.val
    have hnB : n.val ∈ B := hn
    have hnO : n.val ∈ O := by
      rw [hB_def, Subgroup.mem_inf] at hnB
      exact hnB.2
    have hh_in_K : h.val ∈ K := h.property
    have hh_in_C : h.val ∈ C := hKle_C hh_in_K
    exact (Subgroup.mem_centralizer_iff.mp hh_in_C) n.val hnO
  have hH'_normal : H'.Normal := Subgroup.zn104 hH'_compl hCommute
  have hH'_card : Nat.card ↥H' = (B.subgroupOf K).index := by
    have hCompl_card : Nat.card ↥(B.subgroupOf K) * Nat.card ↥H' = Nat.card ↥K := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (Subgroup.IsComplement.equiv hH'_compl).symm
    have hKcard : Nat.card ↥K =
        Nat.card (↥K ⧸ B.subgroupOf K) * Nat.card ↥(B.subgroupOf K) :=
      (B.subgroupOf K).card_eq_card_quotient_mul_card_subgroup
    have hpos : 0 < Nat.card ↥(B.subgroupOf K) := Nat.card_pos
    have heq : Nat.card ↥H' * Nat.card ↥(B.subgroupOf K) =
        (B.subgroupOf K).index * Nat.card ↥(B.subgroupOf K) := by
      rw [Nat.mul_comm (Nat.card ↥H') _, hCompl_card, hKcard]
      change (B.subgroupOf K).index * Nat.card ↥(B.subgroupOf K) =
           (B.subgroupOf K).index * Nat.card ↥(B.subgroupOf K)
      rfl
    exact Nat.eq_of_mul_eq_mul_right hpos heq
  have hH'_pi' : Subgroup.IsPiGroup {p | p ∉ π} H' := by
    intro p hp
    rw [hH'_card] at hp
    exact hKBindex_pi' p hp
  have hH'_le : H' ≤ oPiCore {p | p ∉ π} ↥K := hH'_pi'.le_oPiCore
  have hOpi'_KG_normal : ((oPiCore {p | p ∉ π} ↥K).map K.subtype).Normal := inferInstance
  have hOpi'_KG_pi' : Subgroup.IsPiGroup {p | p ∉ π}
      ((oPiCore {p | p ∉ π} ↥K).map K.subtype) := by
    intro p hp
    have hcard : Nat.card ↥((oPiCore {p | p ∉ π} ↥K).map K.subtype) =
        Nat.card ↥(oPiCore {p | p ∉ π} ↥K) :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ K.subtype K.subtype_injective).symm.toEquiv
    rw [hcard] at hp
    exact oPiCore.isPiGroup (G := ↥K) {p | p ∉ π} p hp
  have hKG_le_bot : (oPiCore {p | p ∉ π} ↥K).map K.subtype = ⊥ :=
    ze48 {p | p ∉ π} hOpi'_KG_pi' hπ'
  have hOpi'_K_bot : oPiCore {p | p ∉ π} ↥K = ⊥ := by
    apply Subgroup.map_injective K.subtype_injective
    rw [Subgroup.map_bot]
    exact hKG_le_bot
  have hH'_bot : H' = ⊥ := le_bot_iff.mp (hH'_le.trans (le_of_eq hOpi'_K_bot))
  have hBsub_ne_top : B.subgroupOf K ≠ ⊤ := by
    intro hEq
    rw [Subgroup.subgroupOf_eq_top] at hEq
    exact absurd hEq (fun hKleB => (lt_irrefl _) (hBK_lt.trans_le hKleB))
  have hH'_card_gt : 1 < Nat.card ↥H' := by
    rw [hH'_card]
    exact Subgroup.one_lt_index_of_ne_top hBsub_ne_top
  have hH'_card_one : Nat.card ↥H' = 1 := by
    rw [hH'_bot, Subgroup.card_bot]
  omega
theorem hall_higman_1_2_3 [Finite G] (π : Set ℕ) [IsPiSeparable π G]
    (hπ' : oPiCore {p | p ∉ π} G = ⊥) :
    Subgroup.centralizer (oPiCore π G : Set G) ≤ oPiCore π G := by
  by_contra h_not_le
  set O : Subgroup G := oPiCore π G with hO_def
  set C : Subgroup G := Subgroup.centralizer (O : Set G) with hC_def
  set B : Subgroup G := C ⊓ O with hB_def
  have hO_normal : O.Normal := inferInstance
  have hC_normal : C.Normal := Subgroup.normal_centralizer
  have hB_normal : B.Normal := by rw [hB_def]; infer_instance
  have hBC_lt : B < C := zh110 π h_not_le
  set CB : Subgroup (G ⧸ B) := C.map (QuotientGroup.mk' B) with hCB_def
  have hCB_ne_bot : CB ≠ ⊥ := Subgroup.zm71 hBC_lt
  have hCB_nontrivial : Nontrivial ↥CB := (Subgroup.nontrivial_iff_ne_bot CB).mpr hCB_ne_bot
  have hCB_normal : CB.Normal := hC_normal.map _ QuotientGroup.mk_surjective
  have hQuot_piSeparable : IsPiSeparable π (G ⧸ B) :=
    quotient_isPiSeparable π G B
  have hCB_piSeparable : IsPiSeparable π ↥CB :=
    normalSubgroup_isPiSeparable π (G ⧸ B) CB
  rcases ze5 (G := ↥CB) π with
    hπCase | hπ'Case
  · exact zh145 π h_not_le hπCase
  · exact zh139 π hπ' h_not_le hπ'Case
end
section
variable {G : Type*} [Group G]
def IsAInvariant {A : Type*} [Group A] (φ : A →* MulAut G) (H : Subgroup G) : Prop :=
  ∀ a : A, (φ a : MulAut G) • H = H
theorem IsAInvariant.smul_mem {A : Type*} [Group A] {φ : A →* MulAut G} {H : Subgroup G}
    (hH : IsAInvariant φ H) (a : A) {g : G} (hg : g ∈ H) : (φ a) g ∈ H := by
  have : (φ a) g ∈ (φ a) • H := ⟨g, hg, rfl⟩
  rwa [hH a] at this
theorem zi140 {A : Type*} [Group A] {φ : A →* MulAut G} {H : Subgroup G} :
    IsAInvariant φ H ↔ ∀ a : A, ∀ g, g ∈ H → (φ a) g ∈ H := by
  refine ⟨fun hH a g hg => hH.smul_mem a hg, fun h a => ?_⟩
  apply le_antisymm
  ·
    rintro _ ⟨g, hg, rfl⟩
    exact h a g hg
  ·
    intro g hg
    refine ⟨(φ a)⁻¹ g, ?_, MulAut.apply_inv_self G (φ a) g⟩
    have hg' : (φ a⁻¹) g ∈ H := h a⁻¹ g hg
    rw [φ.map_inv] at hg'
    exact hg'
theorem IsAInvariant.inv_smul_mem {A : Type*} [Group A] {φ : A →* MulAut G} {H : Subgroup G}
    (hH : IsAInvariant φ H) (a : A) {g : G} (hg : g ∈ H) : (φ a)⁻¹ g ∈ H := by
  have hHinv : (φ a⁻¹) • H = H := hH a⁻¹
  rw [φ.map_inv] at hHinv
  have : (φ a)⁻¹ g ∈ (φ a)⁻¹ • H := ⟨g, hg, rfl⟩
  rwa [hHinv] at this
theorem IsAInvariant.normalizer {A : Type*} [Group A] {φ : A →* MulAut G} {H : Subgroup G}
    (hH : IsAInvariant φ H) : IsAInvariant φ (Subgroup.normalizer H) := fun a => by
  change (Subgroup.normalizer H).map (φ a).toMonoidHom = Subgroup.normalizer H
  rw [Subgroup.map_normalizer_eq_of_bijective H (φ a).bijective,
      show H.map (φ a).toMonoidHom = H from hH a]
def IsAInvariant.restrict {A : Type*} [Group A] {φ : A →* MulAut G} {H : Subgroup G}
    (hH : IsAInvariant φ H) : A →* MulAut ↥H where
  toFun a := {
    toFun := fun h => ⟨(φ a) h.val, hH.smul_mem a h.property⟩
    invFun := fun h => ⟨(φ a)⁻¹ h.val, hH.inv_smul_mem a h.property⟩
    left_inv := fun h => Subtype.ext (MulAut.inv_apply_self G (φ a) h.val)
    right_inv := fun h => Subtype.ext (MulAut.apply_inv_self G (φ a) h.val)
    map_mul' := fun x y => Subtype.ext (map_mul (φ a) x.val y.val)
  }
  map_one' := by
    apply MulEquiv.ext
    intro ⟨g, hg⟩
    apply Subtype.ext
    change (φ 1) g = g
    rw [φ.map_one]
    rfl
  map_mul' a b := by
    apply MulEquiv.ext
    intro ⟨g, hg⟩
    apply Subtype.ext
    change (φ (a * b)) g = (φ a) ((φ b) g)
    rw [φ.map_mul]
    rfl
@[simp]
theorem IsAInvariant.zr204 {A : Type*} [Group A] {φ : A →* MulAut G}
    {H : Subgroup G} (hH : IsAInvariant φ H) (a : A) (h : ↥H) :
    ((hH.restrict a) h).val = (φ a) h.val := rfl
end
end OddOrder.Isaacs.Ch03
end
section
namespace OddOrder.Isaacs.Ch04
open scoped Pointwise
open OddOrder.Isaacs.Ch03 (IsAInvariant)
open Subgroup
variable {G : Type*} [Group G]
section CompatibleAction
variable {A : Type*} [Group A] (φ : A →* MulAut G) (Ω : Type*)
def IsCompatibleMulAction [MulAction G Ω] [MulAction A Ω] : Prop :=
  ∀ (a : A) (g : G) (ω : Ω), a • (g • ω) = (φ a g) • (a • ω)
variable {φ Ω}
noncomputable def IsCompatibleMulAction.toPermHom
    [MulAction G Ω] [MulAction A Ω] (h : IsCompatibleMulAction φ Ω) :
    SemidirectProduct G A φ →* Equiv.Perm Ω :=
  SemidirectProduct.lift (MulAction.toPermHom G Ω) (MulAction.toPermHom A Ω) (fun a => by
    ext g ω
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAction.toPermHom_apply, MulAction.toPerm_apply, MulAut.conj_apply,
      Equiv.Perm.mul_apply]
    have heq := h a g (a⁻¹ • ω)
    rw [smul_smul, mul_inv_cancel, one_smul] at heq
    exact heq.symm)
noncomputable def IsCompatibleMulAction.toMulAction
    [MulAction G Ω] [MulAction A Ω] (h : IsCompatibleMulAction φ Ω) :
    MulAction (SemidirectProduct G A φ) Ω :=
  MulAction.compHom Ω h.toPermHom
@[simp] lemma IsCompatibleMulAction.zt182
    [MulAction G Ω] [MulAction A Ω] (h : IsCompatibleMulAction φ Ω) (g : G) (ω : Ω) :
    letI := h.toMulAction
    (SemidirectProduct.inl g : SemidirectProduct G A φ) • ω = g • ω := by
  let := h.toMulAction
  change h.toPermHom (SemidirectProduct.inl g) ω = g • ω
  simp [IsCompatibleMulAction.toPermHom, SemidirectProduct.lift_inl]
@[simp] lemma IsCompatibleMulAction.zt183
    [MulAction G Ω] [MulAction A Ω] (h : IsCompatibleMulAction φ Ω) (a : A) (ω : Ω) :
    letI := h.toMulAction
    (SemidirectProduct.inr a : SemidirectProduct G A φ) • ω = a • ω := by
  let := h.toMulAction
  change h.toPermHom (SemidirectProduct.inr a) ω = a • ω
  simp [IsCompatibleMulAction.toPermHom, SemidirectProduct.lift_inr]
end CompatibleAction
section Glauberman
variable {A : Type*} [Group A] [Finite A] [Finite G]
omit [Finite A] in
omit [Finite G] in
private lemma zi73 {φ : A →* MulAut G} [Group.IsSolvable G] :
    Group.IsSolvable (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range :=
  Group.isSolvable_of_surjective (MonoidHom.rangeRestrict_surjective
    (SemidirectProduct.inl : G →* SemidirectProduct G A φ))
omit [Finite A] in
omit [Finite G] in
private lemma zi27
    {φ : A →* MulAut G} [Group.IsSolvable A] :
    Group.IsSolvable (SemidirectProduct G A φ ⧸
      (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range) := by
  have h_ker_eq : (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range =
      (SemidirectProduct.rightHom : SemidirectProduct G A φ →* A).ker :=
    SemidirectProduct.range_inl_eq_ker_rightHom
  have h_iso1 : SemidirectProduct G A φ ⧸
      (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range ≃*
      SemidirectProduct G A φ ⧸
      (SemidirectProduct.rightHom : SemidirectProduct G A φ →* A).ker :=
    QuotientGroup.quotientMulEquivOfEq h_ker_eq
  have h_iso2 :
      SemidirectProduct G A φ ⧸
        (SemidirectProduct.rightHom : SemidirectProduct G A φ →* A).ker ≃* A :=
    QuotientGroup.quotientKerEquivOfSurjective _ SemidirectProduct.rightHom_surjective
  let h_iso : A ≃* SemidirectProduct G A φ ⧸
      (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range :=
    (h_iso1.trans h_iso2).symm
  exact Group.isSolvable_of_surjective (f := h_iso.toMonoidHom) h_iso.surjective
omit [Finite A] in
private lemma zi146 {φ : A →* MulAut G} :
    (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range.index = Nat.card A := by
  have h_card_Gamma : Nat.card (SemidirectProduct G A φ) = Nat.card G * Nat.card A :=
    SemidirectProduct.card
  have h_card_inlG : Nat.card
      (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range = Nat.card G :=
    Nat.card_range_of_injective SemidirectProduct.inl_injective
  have key := Subgroup.card_mul_index
    (H := (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range)
  rw [h_card_inlG, h_card_Gamma] at key
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos key
theorem zg102
    {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
    (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G)
    {Ω : Type*} [MulAction G Ω] [MulAction A Ω] [Nonempty Ω]
    (h : IsCompatibleMulAction φ Ω) (hG_trans : MulAction.IsPretransitive G Ω) :
    ∃ α : Ω, ∀ a : A, a • α = α := by
  let := h.toMulAction
  set α₀ : Ω := Classical.arbitrary Ω with hα₀_def
  set Γ := SemidirectProduct G A φ with hΓ_def
  set inlG : Subgroup Γ := (SemidirectProduct.inl : G →* Γ).range with hinlG_def
  set inrA : Subgroup Γ := (SemidirectProduct.inr : A →* Γ).range with hinrA_def
  set U : Subgroup Γ := MulAction.stabilizer Γ α₀ with hU_def
  have hinlG_normal : inlG.Normal := by
    rw [hinlG_def, SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance
  have h_index_A : inlG.index = Nat.card A := zi146
  have h_card_inlG : Nat.card inlG = Nat.card G := by
    rw [hinlG_def]; exact Nat.card_range_of_injective SemidirectProduct.inl_injective
  have h_coprime_inlG : Nat.Coprime (Nat.card inlG) inlG.index := by
    rw [h_card_inlG, h_index_A]; exact hCop.symm
  have hSolv_inlG : Group.IsSolvable inlG ∨ Group.IsSolvable (Γ ⧸ inlG) := by
    rcases hSolv with hA | hG
    · exact Or.inr (zi27 (φ := φ))
    · exact Or.inl (zi73 (φ := φ))
  have h_UG_top : U ⊔ inlG = ⊤ := by
    rw [eq_top_iff]; intro γ _
    obtain ⟨g, hg⟩ := hG_trans.exists_smul_eq α₀ (γ • α₀)
    have h_eq : (SemidirectProduct.inl g : Γ) • α₀ = γ • α₀ := by
      rw [show ((SemidirectProduct.inl g : Γ) • α₀ : Ω) = g • α₀ from
        IsCompatibleMulAction.zt182 h g α₀]
      exact hg
    have h_in_U : (SemidirectProduct.inl g : Γ)⁻¹ * γ ∈ U := by
      rw [hU_def, MulAction.mem_stabilizer_iff, mul_smul]
      rw [show (γ • α₀ : Ω) = (SemidirectProduct.inl g : Γ) • α₀ from h_eq.symm]
      rw [← mul_smul, inv_mul_cancel, one_smul]
    have h_in_inlG : (SemidirectProduct.inl g : Γ) ∈ inlG := ⟨g, rfl⟩
    have h_decomp : γ = (SemidirectProduct.inl g : Γ) * ((SemidirectProduct.inl g : Γ)⁻¹ * γ) := by
      group
    rw [h_decomp, sup_comm]
    exact Subgroup.mul_mem_sup h_in_inlG h_in_U
  have h_relIndex : inlG.relIndex U = Nat.card A := by
    rw [← Subgroup.relIndex_sup_right (H := U) (K := inlG), h_UG_top,
        Subgroup.relIndex_top_right, h_index_A]
  have h_card_subof_dvd_G : Nat.card (inlG.subgroupOf U) ∣ Nat.card G := by
    have h_iso : (inlG.subgroupOf U : Subgroup U) ≃* ((U ⊓ inlG).subgroupOf U) := by
      rw [Subgroup.inf_subgroupOf_left]
    have h_card_eq : Nat.card (inlG.subgroupOf U) = Nat.card (U ⊓ inlG : Subgroup Γ) := by
      rw [Nat.card_congr h_iso.toEquiv]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
    rw [h_card_eq, ← h_card_inlG]
    exact Subgroup.card_dvd_of_le inf_le_right
  have h_subof_index : (inlG.subgroupOf U).index = Nat.card A := by
    change inlG.relIndex U = Nat.card A
    exact h_relIndex
  have h_coprime_subof : Nat.Coprime (Nat.card (inlG.subgroupOf U)) (inlG.subgroupOf U).index := by
    rw [h_subof_index]
    exact hCop.symm.coprime_dvd_left h_card_subof_dvd_G
  have hU_finite : Finite U := Subtype.finite
  obtain ⟨H_in_U, hH_compl_in_U⟩ :=
    Subgroup.exists_right_complement'_of_coprime (N := inlG.subgroupOf U) h_coprime_subof
  set H : Subgroup Γ := H_in_U.map U.subtype with hH_def
  have h_card_H : Nat.card H = Nat.card A := by
    rw [hH_def, Subgroup.card_subtype]
    exact hH_compl_in_U.symm.index_eq_card.symm.trans h_subof_index
  have h_H_le_U : H ≤ U := by rintro x ⟨y, _, rfl⟩; exact y.property
  have hH_compl_inlG : inlG.IsComplement' H := by
    rw [Subgroup.isComplement'_iff_card_mul_and_disjoint]
    refine ⟨?_, ?_⟩
    ·
      rw [h_card_inlG, h_card_H, hΓ_def, SemidirectProduct.card]
    ·
      rw [disjoint_iff]
      ext x
      simp only [Subgroup.mem_inf, Subgroup.mem_bot]
      refine ⟨?_, fun hx => by rw [hx]; exact ⟨Subgroup.one_mem _, Subgroup.one_mem _⟩⟩
      rintro ⟨hx_inlG, ⟨y, hy_in, rfl⟩⟩
      have hy_in_subof : y ∈ inlG.subgroupOf U := hx_inlG
      have h_disj_in_U : Disjoint (inlG.subgroupOf U) H_in_U := hH_compl_in_U.disjoint
      rw [disjoint_iff] at h_disj_in_U
      have : y ∈ (inlG.subgroupOf U) ⊓ H_in_U := ⟨hy_in_subof, hy_in⟩
      rw [h_disj_in_U, Subgroup.mem_bot] at this
      rw [this]; rfl
  have h_inrA_compl : inlG.IsComplement' inrA := by
    rw [hinlG_def, hinrA_def]
    exact OddOrder.Isaacs.Ch03.zi76 φ
  have hΓ_finite : Finite Γ := by rw [hΓ_def]; infer_instance
  obtain ⟨n, hn_in_inlG, hn_conj⟩ :=
    Subgroup.IsComplement'.ze160 h_coprime_inlG hSolv_inlG
      h_inrA_compl hH_compl_inlG
  obtain ⟨g, rfl⟩ := hn_in_inlG
  refine ⟨g⁻¹ • α₀, ?_⟩
  intro a
  have h_a_smul : (a • (g⁻¹ • α₀) : Ω) = ((SemidirectProduct.inr a : Γ) *
      (SemidirectProduct.inl g : Γ)⁻¹) • α₀ := by
    rw [mul_smul, ← map_inv,
        IsCompatibleMulAction.zt182 h g⁻¹ α₀,
        IsCompatibleMulAction.zt183 h a (g⁻¹ • α₀)]
  rw [h_a_smul]
  have h_rewrite : (SemidirectProduct.inr a : Γ) * (SemidirectProduct.inl g : Γ)⁻¹ =
      (SemidirectProduct.inl g : Γ)⁻¹ *
        ((SemidirectProduct.inl g : Γ) * (SemidirectProduct.inr a : Γ) *
          (SemidirectProduct.inl g : Γ)⁻¹) := by group
  rw [h_rewrite, mul_smul]
  have h_h_in_H : (SemidirectProduct.inl g : Γ) * (SemidirectProduct.inr a : Γ) *
      (SemidirectProduct.inl g : Γ)⁻¹ ∈ H := by
    rw [← hn_conj]
    exact ⟨SemidirectProduct.inr a, ⟨a, rfl⟩, rfl⟩
  have h_fixes : ((SemidirectProduct.inl g : Γ) * (SemidirectProduct.inr a : Γ) *
      (SemidirectProduct.inl g : Γ)⁻¹) • α₀ = α₀ :=
    h_H_le_U h_h_in_H
  rw [h_fixes]
  rw [← map_inv, IsCompatibleMulAction.zt182 h g⁻¹ α₀]
end Glauberman
section CosetFixed
variable {A : Type*} [Group A] [Finite A] [Finite G]
theorem za8
    {φ : A →* MulAut G} {N : Subgroup G}
    (hCop : Nat.Coprime (Nat.card A) (Nat.card ↥N))
    (hSolv : Group.IsSolvable A ∨ Group.IsSolvable ↥N)
    (hN_inv : IsAInvariant φ N) {g : G}
    (hgN_inv : ∀ a : A, ∃ n ∈ N, φ a g = g * n) :
    ∃ c : G, (∃ n ∈ N, c = g * n) ∧ ∀ a : A, (φ a) c = c := by
  let Ω := { x : G // ∃ n ∈ N, x = g * n }
  have hΩ_nonempty : Nonempty Ω := ⟨⟨g, 1, N.one_mem, (mul_one g).symm⟩⟩
  let mulN : MulAction ↥N Ω := {
    smul := fun n ω => ⟨ω.val * n.val⁻¹, by
      obtain ⟨m, hm, hω_eq⟩ := ω.property
      refine ⟨m * n.val⁻¹, N.mul_mem hm (N.inv_mem n.property), ?_⟩
      rw [hω_eq, mul_assoc]⟩
    one_smul := fun ω => Subtype.ext (by
      change ω.val * (1 : ↥N).val⁻¹ = ω.val
      simp)
    mul_smul := fun m n ω => Subtype.ext (by
      change ω.val * (m * n).val⁻¹ = ω.val * n.val⁻¹ * m.val⁻¹
      rw [Subgroup.coe_mul, mul_inv_rev, mul_assoc])
  }
  let mulA : MulAction A Ω := {
    smul := fun a ω => ⟨φ a ω.val, by
      obtain ⟨n, hn, hω_eq⟩ := ω.property
      obtain ⟨m, hm, hg_eq⟩ := hgN_inv a
      refine ⟨m * (φ a n), N.mul_mem hm (hN_inv.smul_mem a hn), ?_⟩
      rw [hω_eq, map_mul, hg_eq, mul_assoc]⟩
    one_smul := fun ω => Subtype.ext (by
      change (φ 1) ω.val = ω.val
      rw [map_one]; rfl)
    mul_smul := fun a b ω => Subtype.ext (by
      change (φ (a * b)) ω.val = (φ a) ((φ b) ω.val)
      rw [map_mul]; rfl)
  }
  have hcompat : IsCompatibleMulAction (hN_inv.restrict) Ω := by
    intro a n ω
    apply Subtype.ext
    change (φ a) (ω.val * n.val⁻¹) = (φ a) ω.val * ((hN_inv.restrict a) n).val⁻¹
    rw [map_mul, map_inv]
    rfl
  have hN_trans : MulAction.IsPretransitive ↥N Ω := by
    constructor
    intro ω₁ ω₂
    obtain ⟨n₁, hn₁, hω₁_eq⟩ := ω₁.property
    obtain ⟨n₂, hn₂, hω₂_eq⟩ := ω₂.property
    refine ⟨⟨n₂⁻¹ * n₁, N.mul_mem (N.inv_mem hn₂) hn₁⟩, ?_⟩
    apply Subtype.ext
    change ω₁.val * (n₂⁻¹ * n₁)⁻¹ = ω₂.val
    rw [hω₁_eq, hω₂_eq, mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc n₁, mul_inv_cancel, one_mul]
  have hN_finite : Finite ↥N := Subtype.finite
  obtain ⟨ω₀, hω₀_fix⟩ :=
    zg102 (G := ↥N) (A := A) (φ := hN_inv.restrict)
      hCop hSolv (Ω := Ω) hcompat hN_trans
  refine ⟨ω₀.val, ω₀.property, ?_⟩
  intro a
  have := hω₀_fix a
  have h_eq : ((a • ω₀ : Ω) : G) = (φ a) ω₀.val := rfl
  rw [← h_eq, this]
theorem zc17
    {φ : A →* MulAut G}
    {N : Subgroup G} [N.Normal]
    (hCop : Nat.Coprime (Nat.card A) (Nat.card ↥N))
    (hSolv : Group.IsSolvable A ∨ Group.IsSolvable ↥N)
    (hN_inv : IsAInvariant φ N) {g : G}
    (hg_fix : ∀ a : A, ∃ n ∈ N, φ a g = g * n) :
    ∃ c : G, (∀ a : A, (φ a) c = c) ∧ (∃ n ∈ N, c = g * n) := by
  obtain ⟨c, hc_coset, hc_fixed⟩ :=
    za8 hCop hSolv hN_inv hg_fix
  exact ⟨c, hc_fixed, hc_coset⟩
theorem zc111
    {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
    (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G)
    {N : Subgroup G} [N.Normal] (hN_inv : IsAInvariant φ N) {g : G}
    (hg_fix : ∀ a : A, ∃ n ∈ N, φ a g = g * n) :
    ∃ c : G, (∀ a : A, (φ a) c = c) ∧ (∃ n ∈ N, c = g * n) := by
  have hCopN : Nat.Coprime (Nat.card A) (Nat.card ↥N) :=
    hCop.coprime_dvd_right (Subgroup.card_subgroup_dvd_card N)
  have hSolvN : Group.IsSolvable A ∨ Group.IsSolvable ↥N := by
    rcases hSolv with hA | hG
    · exact Or.inl hA
    · have := hG
      exact Or.inr inferInstance
  exact zc17
    hCopN hSolvN hN_inv hg_fix
end CosetFixed
end OddOrder.Isaacs.Ch04
end
section
namespace OddOrder.Isaacs.Ch04
open scoped commutatorElement
variable {G : Type*} [Group G]
section
theorem zc94 {H K : Subgroup G}
    (h : K ≤ Subgroup.normalizer H) : ⁅H, K⁆ ≤ H := by
  rw [Subgroup.commutator_le]
  intro h' hh' k hk
  have hk_in_N : k ∈ Subgroup.normalizer H := h hk
  rw [Subgroup.mem_normalizer_iff] at hk_in_N
  have h_inv : h'⁻¹ ∈ H := H.inv_mem hh'
  have h_kh : k * h'⁻¹ * k⁻¹ ∈ H := (hk_in_N h'⁻¹).mp h_inv
  have eq : ⁅h', k⁆ = h' * (k * h'⁻¹ * k⁻¹) := by
    simp only [commutatorElement_def]; group
  rw [eq]
  exact H.mul_mem hh' h_kh
end
end OddOrder.Isaacs.Ch04
end
section
namespace OddOrder.Isaacs.Ch04
open scoped commutatorElement
variable {G : Type*} [Group G]
section
theorem zi83 {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] {H : Subgroup G} (hH : IsPGroup p H) :
    OddOrder.Isaacs.Ch03.Subgroup.IsPiGroup ({p} : Set ℕ) H := by
  intro q hq
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (G := H)).mp hH
  rw [hn] at hq
  by_cases hn0 : n = 0
  · simp [hn0] at hq
  · rw [Nat.primeFactors_prime_pow hn0 Fact.out] at hq
    simpa using hq
theorem zi84 {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] {H : Subgroup G}
    (hH : OddOrder.Isaacs.Ch03.Subgroup.IsPiGroup ({p} : Set ℕ) H) :
    IsPGroup p H := by
  rw [IsPGroup.iff_card]
  exact ⟨(Nat.card H).primeFactorsList.length,
    Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (fun {q} hq_prime hq_dvd => by
      have hq_pf : q ∈ (Nat.card H).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, Nat.card_pos.ne'⟩
      simpa using hH q hq_pf)⟩
theorem zo125 {G : Type*} [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] :
    OddOrder.Isaacs.Ch03.oPiCore ({p} : Set ℕ) G =
      OddOrder.Isaacs.Ch01.opCore p G := by
  apply le_antisymm
  · exact OddOrder.Isaacs.Ch01.zn152
      (zi84 (OddOrder.Isaacs.Ch03.oPiCore.isPiGroup ({p} : Set ℕ)))
  · exact OddOrder.Isaacs.Ch03.Subgroup.IsPiGroup.le_oPiCore
      (zi83 (OddOrder.Isaacs.Ch01.opCore_isPGroup p G))
end
end OddOrder.Isaacs.Ch04
end
section
namespace OddOrder.GroupTheory
open scoped commutatorElement
variable {G : Type*} [Group G]
structure IsChiefFactor (U V : Subgroup G) : Prop where
  normal_top : U.Normal
  normal_bot : V.Normal
  lt : V < U
  eq_bot_or_eq_top_of_normal :
    ∀ W : Subgroup G, W.Normal → V ≤ W → W ≤ U → W = V ∨ W = U
namespace IsChiefFactor
variable {U V W : Subgroup G}
theorem le (h : IsChiefFactor U V) : V ≤ U :=
  h.lt.le
theorem ze205 (h : IsChiefFactor U V)
    (hW_normal : W.Normal) (hVW : V ≤ W) (hWU : W ≤ U) :
    W = V ∨ W = U :=
  h.eq_bot_or_eq_top_of_normal W hW_normal hVW hWU
end IsChiefFactor
def zc161 (U V : Subgroup G) [V.Normal] : Subgroup G :=
  (Subgroup.centralizer
    ((U.map (QuotientGroup.mk' V) : Subgroup (G ⧸ V)) : Set (G ⧸ V))).comap
      (QuotientGroup.mk' V)
namespace zc161
variable {U V H : Subgroup G} [V.Normal]
instance normal [U.Normal] : (zc161 U V).Normal := by
  change ((Subgroup.centralizer
    (U.map (QuotientGroup.mk' V) : Subgroup (G ⧸ V))).comap
      (QuotientGroup.mk' V)).Normal
  infer_instance
theorem mem_iff {g : G} :
    g ∈ zc161 U V ↔
      (QuotientGroup.mk' V) g ∈
        Subgroup.centralizer
          ((U.map (QuotientGroup.mk' V) : Subgroup (G ⧸ V)) : Set (G ⧸ V)) :=
  Iff.rfl
theorem zl141 :
    H ≤ zc161 U V ↔
      H.map (QuotientGroup.mk' V) ≤
        Subgroup.centralizer
          ((U.map (QuotientGroup.mk' V) : Subgroup (G ⧸ V)) : Set (G ⧸ V)) := by
  constructor
  · intro hH
    rintro _ ⟨h, hh, rfl⟩
    exact hH hh
  · intro hH g hg
    exact hH ⟨g, hg, rfl⟩
theorem zc191 (hH : H ≤ zc161 U V) :
    ⁅U, H⁆ ≤ V := by
  rw [Subgroup.commutator_le]
  intro u hu h hh
  have hqh_cent :
      (QuotientGroup.mk' V) h ∈
        Subgroup.centralizer
          ((U.map (QuotientGroup.mk' V) : Subgroup (G ⧸ V)) : Set (G ⧸ V)) :=
    mem_iff.mp (hH hh)
  have hmul :
      (QuotientGroup.mk' V) u * (QuotientGroup.mk' V) h =
        (QuotientGroup.mk' V) h * (QuotientGroup.mk' V) u :=
    Subgroup.mem_centralizer_iff.mp hqh_cent
      ((QuotientGroup.mk' V) u) ⟨u, hu, rfl⟩
  apply (QuotientGroup.eq_one_iff ⁅u, h⁆).mp
  change (QuotientGroup.mk' V) ⁅u, h⁆ = 1
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr hmul
theorem zl192 (hcomm : ⁅U, H⁆ ≤ V) :
    H ≤ zc161 U V := by
  rw [zl141]
  intro qh hqh
  rw [Subgroup.mem_centralizer_iff]
  intro qu hqu
  obtain ⟨h, hh, rfl⟩ := hqh
  obtain ⟨u, hu, rfl⟩ := hqu
  have hcomm_el : ⁅u, h⁆ ∈ V :=
    Subgroup.commutator_le.mp hcomm u hu h hh
  have hq_comm : ⁅(QuotientGroup.mk' V) u, (QuotientGroup.mk' V) h⁆ = 1 := by
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff ⁅u, h⁆).mpr hcomm_el
  exact commutatorElement_eq_one_iff_mul_comm.mp hq_comm
theorem zl184 :
    H ≤ zc161 U V ↔ ⁅U, H⁆ ≤ V :=
  ⟨zc191, zl192⟩
end zc161
section ChiefSeriesInside
variable [Finite G]
noncomputable def maxProperNormalOrBot (K : Subgroup G) : Subgroup G := by
  classical
  by_cases h : ∃ L : Subgroup G, L.Normal ∧ L < K
  · exact ((Set.toFinite {L : Subgroup G | L.Normal ∧ L < K}).exists_maximal h).choose
  · exact ⊥
private theorem zm78
    {K : Subgroup G} (h : ∃ L : Subgroup G, L.Normal ∧ L < K) :
    let L := ((Set.toFinite {L : Subgroup G | L.Normal ∧ L < K}).exists_maximal h).choose
    L.Normal ∧ L < K ∧
      ∀ W : Subgroup G, W.Normal → W < K → L ≤ W → W ≤ L := by
  classical
  intro L
  have hspec :=
    ((Set.toFinite {L : Subgroup G | L.Normal ∧ L < K}).exists_maximal h).choose_spec
  refine ⟨hspec.1.1, hspec.1.2, ?_⟩
  intro W hW_normal hW_lt hLW
  have hW_mem : W ∈ {L : Subgroup G | L.Normal ∧ L < K} := ⟨hW_normal, hW_lt⟩
  exact hspec.2 hW_mem hLW
theorem zm126 (K : Subgroup G) :
    (maxProperNormalOrBot K).Normal := by
  classical
  unfold maxProperNormalOrBot
  by_cases h : ∃ L : Subgroup G, L.Normal ∧ L < K
  · rw [dif_pos h]
    exact (zm78 h).1
  · rw [dif_neg h]
    exact inferInstance
theorem zm154 (K : Subgroup G) :
    maxProperNormalOrBot K ≤ K := by
  classical
  unfold maxProperNormalOrBot
  by_cases h : ∃ L : Subgroup G, L.Normal ∧ L < K
  · rw [dif_pos h]
    exact (zm78 h).2.1.le
  · rw [dif_neg h]
    exact bot_le
theorem zm74 {K : Subgroup G} (hK : K ≠ ⊥) :
    maxProperNormalOrBot K < K := by
  classical
  have h_exists : ∃ L : Subgroup G, L.Normal ∧ L < K :=
    ⟨⊥, inferInstance, bot_lt_iff_ne_bot.mpr hK⟩
  unfold maxProperNormalOrBot
  rw [dif_pos h_exists]
  exact (zm78 h_exists).2.1
theorem zi69
    {K : Subgroup G} [hK_normal : K.Normal] (hK : K ≠ ⊥) :
    IsChiefFactor K (maxProperNormalOrBot K) := by
  classical
  have h_exists : ∃ L : Subgroup G, L.Normal ∧ L < K :=
    ⟨⊥, inferInstance, bot_lt_iff_ne_bot.mpr hK⟩
  have hV_normal : (maxProperNormalOrBot K).Normal := zm126 K
  have hV_lt : maxProperNormalOrBot K < K := zm74 hK
  refine ⟨hK_normal, hV_normal, hV_lt, ?_⟩
  intro W hW_normal hVW hWK
  rcases lt_or_eq_of_le hWK with h_WK_lt | h_WK_eq
  ·
    left
    have hV_max : ∀ W' : Subgroup G, W'.Normal → W' < K →
        maxProperNormalOrBot K ≤ W' → W' ≤ maxProperNormalOrBot K := by
      unfold maxProperNormalOrBot
      rw [dif_pos h_exists]
      exact (zm78 h_exists).2.2
    exact le_antisymm (hV_max W hW_normal h_WK_lt hVW) hVW
  · right
    exact h_WK_eq
noncomputable def chiefSeriesInside (K : Subgroup G) : ℕ → Subgroup G
  | 0 => K
  | n + 1 => maxProperNormalOrBot (chiefSeriesInside K n)
@[simp]
theorem zc162 (K : Subgroup G) : chiefSeriesInside K 0 = K := rfl
theorem zc163 (K : Subgroup G) (n : ℕ) :
    chiefSeriesInside K (n + 1) = maxProperNormalOrBot (chiefSeriesInside K n) := rfl
instance chiefSeriesInside_instNormal (K : Subgroup G) [K.Normal] (n : ℕ) :
    (chiefSeriesInside K n).Normal := by
  induction n with
  | zero => exact ‹K.Normal›
  | succ n _ => rw [zc163]; exact zm126 _
theorem zc185 (K : Subgroup G) [K.Normal] (n : ℕ) :
    chiefSeriesInside K n ≤ K := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [zc163]
    exact (zm154 _).trans ih
theorem zc131 (K : Subgroup G) [K.Normal] :
    Antitone (chiefSeriesInside K) := by
  refine antitone_nat_of_succ_le ?_
  intro n
  rw [zc163]
  exact zm154 _
theorem zc95 {K : Subgroup G} [K.Normal] {n : ℕ}
    (hne : chiefSeriesInside K n ≠ ⊥) :
    chiefSeriesInside K (n + 1) < chiefSeriesInside K n := by
  rw [zc163]
  exact zm74 hne
theorem zi85 {K : Subgroup G} [K.Normal] {n : ℕ}
    (hne : chiefSeriesInside K n ≠ ⊥) :
    IsChiefFactor (chiefSeriesInside K n) (chiefSeriesInside K (n + 1)) := by
  rw [zc163]
  exact zi69 hne
theorem zc86 (K : Subgroup G) [K.Normal] :
    ∃ N : ℕ, chiefSeriesInside K N = ⊥ := by
  by_contra h
  push Not at h
  have h_strict_anti : StrictAnti (chiefSeriesInside K) :=
    strictAnti_nat_of_succ_lt (fun n => zc95 (h n))
  have h_inj : Function.Injective (chiefSeriesInside K) := h_strict_anti.injective
  have : Finite ℕ := Finite.of_injective _ h_inj
  exact (Infinite.not_finite (α := ℕ)) this
end ChiefSeriesInside
section SolvableChiefFactor
theorem IsChiefFactor.zi112
    {U V : Subgroup G} (hChief : IsChiefFactor U V) :
    haveI : V.Normal := hChief.normal_bot
    OddOrder.Isaacs.Ch02.IsMinimalNormal (U.map (QuotientGroup.mk' V)) := by
  have hV_normal : V.Normal := hChief.normal_bot
  refine ⟨hChief.normal_top.map _ QuotientGroup.mk_surjective, ?_, ?_⟩
  · intro hbot
    have hU_le_V : U ≤ V := by
      intro u hu
      have hu_map : (QuotientGroup.mk' V) u ∈ U.map (QuotientGroup.mk' V) :=
        ⟨u, hu, rfl⟩
      rw [hbot, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hu_map
      exact hu_map
    exact hChief.lt.not_ge hU_le_V
  · intro N hN_normal hN_le_Ubar
    let W : Subgroup G := N.comap (QuotientGroup.mk' V)
    have hW_normal : W.Normal := hN_normal.comap _
    have hV_le_W : V ≤ W := by
      intro v hv
      change (QuotientGroup.mk' V) v ∈ N
      rw [show (QuotientGroup.mk' V) v = 1 from (QuotientGroup.eq_one_iff v).mpr hv]
      exact N.one_mem
    have hW_le_U : W ≤ U := by
      intro g hg
      have hqg_Ubar : (QuotientGroup.mk' V) g ∈ U.map (QuotientGroup.mk' V) :=
        hN_le_Ubar hg
      obtain ⟨u, hu, hqu⟩ := hqg_Ubar
      have hg_u_inv : g * u⁻¹ ∈ V := by
        apply (QuotientGroup.eq_one_iff (N := V) (g * u⁻¹)).mp
        change (QuotientGroup.mk' V) (g * u⁻¹) = 1
        rw [map_mul, map_inv, ← hqu, mul_inv_cancel]
      have hgU : (g * u⁻¹) * u ∈ U := U.mul_mem (hChief.le hg_u_inv) hu
      simpa [mul_assoc] using hgU
    rcases hChief.ze205 hW_normal hV_le_W hW_le_U with hW_eq_V | hW_eq_U
    · left
      rw [eq_bot_iff]
      intro n hn
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (N := V) n
      have hgW : g ∈ W := hn
      rw [hW_eq_V] at hgW
      exact (QuotientGroup.eq_one_iff g).mpr hgW
    · right
      apply le_antisymm hN_le_Ubar
      intro x hx
      obtain ⟨g, hgU, rfl⟩ := hx
      have hgW : g ∈ W := by
        rw [hW_eq_U]
        exact hgU
      exact hgW
end SolvableChiefFactor
end OddOrder.GroupTheory
end
section
open scoped IsMulCommutative
namespace OddOrder.GroupTheory
variable (G : Type*) [Group G]
noncomputable def pRank (p : ℕ) : ℕ :=
  ⨆ A : {A : Subgroup G // A.IsElementaryAbelian p}, Nat.log p (Nat.card (A.val : Subgroup G))
noncomputable def rank : ℕ :=
  ⨆ p : {p : ℕ // p.Prime}, pRank G p.1
variable {G}
section Properties
variable {p : ℕ}
theorem zb155 : (⊥ : Subgroup G).IsElementaryAbelian p :=
  ⟨fun x y => by
      have hx : (x : G) = 1 := Subgroup.mem_bot.mp x.2
      have hy : (y : G) = 1 := Subgroup.mem_bot.mp y.2
      apply Subtype.ext
      push_cast
      rw [hx, hy],
    fun x => by
      have hx : (x : G) = 1 := Subgroup.mem_bot.mp x.2
      apply Subtype.ext
      push_cast
      rw [hx, one_pow]⟩
theorem zp186 :
    Nonempty {A : Subgroup G // A.IsElementaryAbelian p} :=
  ⟨⟨⊥, zb155⟩⟩
theorem pRank_bddAbove [Finite G] :
    BddAbove (Set.range fun A : {A : Subgroup G // A.IsElementaryAbelian p} =>
      Nat.log p (Nat.card (A.val : Subgroup G))) := by
  refine ⟨Nat.log p (Nat.card G), ?_⟩
  rintro _ ⟨A, rfl⟩
  exact Nat.log_mono_right (Subgroup.card_le_card_group A.val)
theorem le_pRank [Finite G] (A : Subgroup G) (hA : A.IsElementaryAbelian p) :
    Nat.log p (Nat.card A) ≤ pRank G p :=
  le_ciSup pRank_bddAbove (⟨A, hA⟩ : {A : Subgroup G // A.IsElementaryAbelian p})
theorem pRank_le_iff [Finite G] {n : ℕ} :
    pRank G p ≤ n ↔ ∀ A : Subgroup G, A.IsElementaryAbelian p → Nat.log p (Nat.card A) ≤ n := by
  have := zp186 (G := G) (p := p)
  rw [pRank, ciSup_le_iff pRank_bddAbove]
  constructor
  · intro h A hA
    exact h ⟨A, hA⟩
  · intro h A
    exact h A.val A.2
theorem ze7 [Finite G] {n : ℕ}
    (hnpos : 0 < n) (hn : n ≤ pRank G p) :
    ∃ A : Subgroup G, A.IsElementaryAbelian p ∧ n ≤ Nat.log p (Nat.card A) := by
  by_contra hnone
  push Not at hnone
  have hrank_le : pRank G p ≤ n - 1 := by
    rw [pRank_le_iff]
    intro A hA
    have hlt : Nat.log p (Nat.card A) < n := hnone A hA
    omega
  omega
theorem zp168 [Finite G] {H : Type*} [Group H] [Finite H]
    {f : H →* G} (hf : Function.Injective f) :
    pRank H p ≤ pRank G p := by
  rw [pRank_le_iff]
  intro A hA
  have hmap : (A.map f).IsElementaryAbelian p := Subgroup.IsElementaryAbelian.map hf hA
  have hcard : Nat.card (A.map f) = Nat.card A :=
    Subgroup.card_map_of_injective hf
  calc
    Nat.log p (Nat.card A) = Nat.log p (Nat.card (A.map f)) := by rw [hcard]
    _ ≤ pRank G p := le_pRank (A.map f) hmap
end Properties
section Rank
variable {p : ℕ}
theorem pRank_le_log_two [Finite G] (hp : 2 ≤ p) :
    pRank G p ≤ Nat.log 2 (Nat.card G) := by
  rw [pRank_le_iff]
  intro A _
  calc
    Nat.log p (Nat.card A) ≤ Nat.log 2 (Nat.card A) :=
      Nat.log_anti_left (by norm_num) hp
    _ ≤ Nat.log 2 (Nat.card G) := Nat.log_mono_right (Subgroup.card_le_card_group A)
theorem rank_bddAbove [Finite G] :
    BddAbove (Set.range fun p : {p : ℕ // p.Prime} => pRank G p.1) := by
  refine ⟨Nat.log 2 (Nat.card G), ?_⟩
  rintro _ ⟨p, rfl⟩
  exact pRank_le_log_two p.2.two_le
theorem pRank_le_rank [Finite G] (p : ℕ) [Fact p.Prime] : pRank G p ≤ rank G :=
  le_ciSup rank_bddAbove (⟨p, (Fact.out : p.Prime)⟩ : {p : ℕ // p.Prime})
theorem rank_le_iff [Finite G] {n : ℕ} :
    rank G ≤ n ↔ ∀ p : ℕ, p.Prime → pRank G p ≤ n := by
  have : Nonempty {p : ℕ // p.Prime} := ⟨⟨2, Nat.prime_two⟩⟩
  rw [rank, ciSup_le_iff rank_bddAbove]
  constructor
  · intro h p hp
    exact h ⟨p, hp⟩
  · intro h p
    exact h p.1 p.2
theorem zr187 [Finite G] {H : Type*} [Group H] [Finite H]
    {f : H →* G} (hf : Function.Injective f) :
    rank H ≤ rank G := by
  rw [rank_le_iff]
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  exact (zp168 hf).trans (pRank_le_rank (G := G) p)
theorem ze96 [Finite G] {n : ℕ} (hnpos : 0 < n)
    (hn : n ≤ rank G) :
    ∃ p : ℕ, p.Prime ∧ n ≤ pRank G p := by
  by_contra hnone
  have hrank_le : rank G ≤ n - 1 := by
    rw [rank_le_iff]
    intro p hp
    have hnot : ¬ n ≤ pRank G p := by
      intro hpRank
      exact hnone ⟨p, hp, hpRank⟩
    omega
  omega
end Rank
end OddOrder.GroupTheory
end
section
namespace OddOrder.GroupTheory
open OddOrder.Isaacs
variable {G : Type*} [Group G]
def opiCoreInG (π : Set ℕ) (H : Subgroup G) : Subgroup G :=
  (Ch03.oPiCore π ↥H).map H.subtype
theorem opiCoreInG_le (π : Set ℕ) (H : Subgroup G) : opiCoreInG π H ≤ H :=
  Subgroup.map_subtype_le _
theorem card_opiCoreInG (π : Set ℕ) (H : Subgroup G) :
    Nat.card ↥(opiCoreInG π H) = Nat.card ↥(Ch03.oPiCore π ↥H) :=
  (Nat.card_congr (Subgroup.equivMapOfInjective _ H.subtype
    H.subtype_injective).toEquiv).symm
theorem zi156 [Finite G] (π : Set ℕ) (H : Subgroup G) :
    Subgroup.IsPiSubgroup π (opiCoreInG π H) := by
  intro r hr
  rw [card_opiCoreInG] at hr
  exact Ch03.oPiCore.isPiGroup π r hr
theorem zl147 (π : Set ℕ) (H : Subgroup G) :
    H ≤ Subgroup.normalizer (opiCoreInG π H) := by
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro y
  have hfix := Subgroup.characteristic_iff_comap_eq.mp
    (Ch03.oPiCore.characteristic π ↥H) (MulAut.conj (⟨x, hx⟩ : ↥H))
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨MulAut.conj (⟨x, hx⟩ : ↥H) z, ?_, rfl⟩
    have h1 : z ∈ (Ch03.oPiCore π ↥H).comap
        (MulAut.conj (⟨x, hx⟩ : ↥H)).toMonoidHom := by
      rw [hfix]
      exact hz
    exact Subgroup.mem_comap.mp h1
  · intro hy
    obtain ⟨z, hz, hz_eq⟩ := hy
    have hy_mem : y ∈ H := by
      have hyH : x * y * x⁻¹ ∈ H := hz_eq ▸ z.2
      have h1 : x⁻¹ * (x * y * x⁻¹) * x = y := by group
      rw [← h1]
      exact H.mul_mem (H.mul_mem (H.inv_mem hx) hyH) hx
    have hzy : z = MulAut.conj (⟨x, hx⟩ : ↥H) (⟨y, hy_mem⟩ : ↥H) := by
      apply Subtype.ext
      simpa [MulAut.conj_apply] using hz_eq
    have h2 : (⟨y, hy_mem⟩ : ↥H) ∈ (Ch03.oPiCore π ↥H).comap
        (MulAut.conj (⟨x, hx⟩ : ↥H)).toMonoidHom := by
      rw [Subgroup.mem_comap]
      rw [hzy] at hz
      exact hz
    rw [hfix] at h2
    exact ⟨⟨y, hy_mem⟩, h2, rfl⟩
end OddOrder.GroupTheory
end
section
namespace OddOrder.GroupTheory
variable {G : Type*} [Group G]
def hInvariant (H A : Subgroup G) (π : Set ℕ) : Set (Subgroup G) :=
  {Q | Q ≤ H ∧ A ≤ Subgroup.normalizer Q ∧ Subgroup.IsPiSubgroup π Q}
theorem zh148 {H A : Subgroup G} {π : Set ℕ} {Q : Subgroup G}
    (hQ : Q ∈ hInvariant H A π) :
    A ≤ Subgroup.normalizer Q :=
  hQ.2.1
theorem zh157 {H A : Subgroup G} {π : Set ℕ} {Q : Subgroup G}
    (hQ : Q ∈ hInvariant H A π) :
    Subgroup.IsPiSubgroup π Q :=
  hQ.2.2
open scoped Pointwise
theorem zc62 {Q : Subgroup G} {a : G}
    (ha : a ∈ Subgroup.normalizer Q) : MulAut.conj a • Q = Q := by
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def, MulAut.conj_apply]
  exact ((Subgroup.mem_normalizer_iff.1 (inv_mem ha)) x).symm
theorem zm63 {Q : Subgroup G} {a : G}
    (h : MulAut.conj a • Q = Q) : a ∈ Subgroup.normalizer Q := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  have h1 := Subgroup.smul_mem_pointwise_smul_iff (a := MulAut.conj a) (S := Q) (x := y)
  rw [h, MulAut.smul_def, MulAut.conj_apply] at h1
  exact h1.symm
theorem zc28 {A : Subgroup G} {π : Set ℕ}
    {Q : Subgroup G} (hQ : Q ∈ hInvariant ⊤ A π) {g : G}
    (hgA : MulAut.conj g • A = A) :
    MulAut.conj g • Q ∈ hInvariant ⊤ A π := by
  obtain ⟨-, hQnorm, hQpi⟩ := hQ
  have hgA' : MulAut.conj g⁻¹ • A = A := by
    conv_lhs => rw [← hgA]
    rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  refine ⟨le_top, ?_, ?_⟩
  · intro a ha
    apply zm63
    have ha' : g⁻¹ * a * g ∈ A := by
      have hmem : MulAut.conj g⁻¹ a ∈ MulAut.conj g⁻¹ • A :=
        Subgroup.smul_mem_pointwise_smul_iff.mpr ha
      rw [hgA'] at hmem
      simpa only [MulAut.conj_apply, inv_inv] using hmem
    calc MulAut.conj a • MulAut.conj g • Q
        = MulAut.conj (a * g) • Q := by rw [smul_smul, ← map_mul]
      _ = MulAut.conj (g * (g⁻¹ * a * g)) • Q := by group
      _ = MulAut.conj g • MulAut.conj (g⁻¹ * a * g) • Q := by
          rw [smul_smul, ← map_mul]
      _ = MulAut.conj g • Q := by
          rw [zc62 (hQnorm ha')]
  · have hcard : Nat.card ↥(MulAut.conj g • Q) = Nat.card ↥Q :=
      (Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) Q).toEquiv).symm
    intro r hr
    rw [hcard] at hr
    exact hQpi r hr
end OddOrder.GroupTheory
end
section
namespace OddOrder.BG.Ch1.S01
open OddOrder.Isaacs.Ch01
open Pointwise
theorem zc23
    {G : Type*} [Group G] [Finite G]
    {A : Type*} [Group A] [Finite A]
    {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
    (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G)
    {N : Subgroup G} [N.Normal]
    (hN_inv : OddOrder.Isaacs.Ch03.IsAInvariant φ N)
    (h_triv_N : ∀ a : A, ∀ n ∈ N, (φ a) n = n)
    (h_triv_quot : ∀ a : A, ∀ g : G, ∃ x ∈ N, (φ a) g = g * x) :
    ∀ a : A, ∀ g : G, (φ a) g = g := by
  intro a g
  obtain ⟨c, hc_fix, hc_coset⟩ :=
    OddOrder.Isaacs.Ch04.zc111 hCop hSolv hN_inv
      (fun a' => h_triv_quot a' g)
  obtain ⟨n, hn_in, hc_eq⟩ := hc_coset
  have hg_eq : g = c * n⁻¹ := by rw [hc_eq]; group
  rw [hg_eq, map_mul, hc_fix a, map_inv, h_triv_N a n hn_in]
open OddOrder.Isaacs.Ch03 in
theorem zc79
    {K : Type*} [Group K] [Finite K] {A : Type*} [Group A] [Finite A]
    (ψ : A →* MulAut K) (hcop : (Nat.card A).Coprime (Nat.card K))
    (hsolv : Group.IsSolvable A ∨ Group.IsSolvable K)
    (s : ℕ → Subgroup K) (hanti : Antitone s) (hs0 : s 0 = ⊤) {n : ℕ} (hsn : s n = ⊥)
    (hnorm : ∀ i, (s i).Normal)
    (hinv : ∀ i, IsAInvariant ψ (s i))
    (htriv : ∀ i, ∀ a : A, ∀ x ∈ s i, ∃ y ∈ s (i + 1), (ψ a) x = x * y) :
    ∀ a : A, ψ a = 1 := by
  have stepdown : ∀ i, (∀ a : A, ∀ x, x ∈ s (i + 1) → (ψ a) x = x) →
      ∀ a : A, ∀ x, x ∈ s i → (ψ a) x = x := by
    intro i hIH
    have hN1 : (s (i + 1)).Normal := hnorm (i + 1)
    have hcopi : (Nat.card A).Coprime (Nat.card ↥(s i)) :=
      hcop.coprime_dvd_right (Subgroup.card_subgroup_dvd_card (s i))
    have hsolvi : Group.IsSolvable A ∨ Group.IsSolvable ↥(s i) := by
      rcases hsolv with h | h
      · exact Or.inl h
      · have := h; exact Or.inr inferInstance
    have hInvN : IsAInvariant ((hinv i).restrict) ((s (i + 1)).subgroupOf (s i)) := by
      rw [zi140]
      intro a' g hg
      rw [Subgroup.mem_subgroupOf] at hg ⊢
      rw [IsAInvariant.zr204]
      exact (hinv (i + 1)).smul_mem a' hg
    have htrivN : ∀ a' : A, ∀ g ∈ (s (i + 1)).subgroupOf (s i),
        ((hinv i).restrict a') g = g := by
      intro a' g hg
      rw [Subgroup.mem_subgroupOf] at hg
      exact Subtype.ext (by rw [IsAInvariant.zr204]; exact hIH a' g.val hg)
    have htrivQ : ∀ a' : A, ∀ g : ↥(s i),
        ∃ y ∈ (s (i + 1)).subgroupOf (s i), ((hinv i).restrict a') g = g * y := by
      intro a' g
      obtain ⟨y, hy_mem, hy_eq⟩ := htriv i a' g.val g.property
      refine ⟨⟨y, hanti (Nat.le_succ i) hy_mem⟩, ?_, ?_⟩
      · rw [Subgroup.mem_subgroupOf]; exact hy_mem
      · exact Subtype.ext (by rw [IsAInvariant.zr204, Subgroup.coe_mul]; exact hy_eq)
    have hconc := zc23
      (φ := (hinv i).restrict) hcopi hsolvi hInvN htrivN htrivQ
    intro a x hx
    have h2 := congrArg Subtype.val (hconc a ⟨x, hx⟩)
    rw [IsAInvariant.zr204] at h2
    exact h2
  have key : ∀ m i, n ≤ i + m → ∀ a : A, ∀ x, x ∈ s i → (ψ a) x = x := by
    intro m
    induction m with
    | zero =>
      intro i hi a x hx
      have hxn : x ∈ s n := hanti (by simpa using hi) hx
      rw [hsn, Subgroup.mem_bot] at hxn
      subst hxn
      exact map_one (ψ a)
    | succ m ih =>
      intro i hi a x hx
      exact stepdown i (ih (i + 1) (by omega)) a x hx
  intro a
  refine MulEquiv.ext (fun x => ?_)
  change (ψ a) x = x
  exact key n 0 (by omega) a x (by rw [hs0]; exact Subgroup.mem_top x)
open OddOrder.Isaacs.Ch03 (IsAInvariant) in
def restrictAction {A G : Type*} [Group A] [Group G] {φ : A →* MulAut G} {H : Subgroup G}
    (hH : IsAInvariant φ H) : A →* MulAut ↥H where
  toFun a :=
    { toFun := fun g => ⟨φ a g, hH.smul_mem a g.2⟩
      invFun := fun g => ⟨(φ a)⁻¹ g, hH.inv_smul_mem a g.2⟩
      left_inv := fun g => Subtype.ext (MulAut.inv_apply_self G (φ a) g.1)
      right_inv := fun g => Subtype.ext (MulAut.apply_inv_self G (φ a) g.1)
      map_mul' := fun x y => Subtype.ext (map_mul (φ a) x.1 y.1) }
  map_one' := MulEquiv.ext fun g => Subtype.ext <| by
    change (φ 1) g.1 = g.1; rw [map_one, MulAut.one_apply]
  map_mul' a b := MulEquiv.ext fun g => Subtype.ext <| by
    change (φ (a * b)) g.1 = (φ a) ((φ b) g.1); rw [map_mul, MulAut.mul_apply]
open OddOrder.Isaacs.Ch03 (IsAInvariant) in
@[simp]
theorem zr188 {A G : Type*} [Group A] [Group G] {φ : A →* MulAut G}
    {H : Subgroup G} (hH : IsAInvariant φ H) (a : A) (g : ↥H) :
    (restrictAction hH a g : G) = φ a g := rfl
open OddOrder.Isaacs.Ch03 (IsAInvariant) in
theorem zc9
    {A G : Type*} [Group A] [Finite A] [Group G] [Finite G] [Group.IsNilpotent G]
    {φ : A →* MulAut G}
    (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
    (hCC : Subgroup.centralizer (Subgroup.fixedPointsOfMulAut φ : Set G)
        ≤ Subgroup.fixedPointsOfMulAut φ) :
    ∀ a : A, ∀ g : G, (φ a) g = g := by
  set C := Subgroup.fixedPointsOfMulAut φ with hC
  have hC_inv : IsAInvariant φ C := by
    rw [OddOrder.Isaacs.Ch03.zi140]
    intro a g hg
    rw [hC, Subgroup.zm151] at hg ⊢
    intro a'
    rw [hg a, hg a']
  have hNC_inv : IsAInvariant φ (Subgroup.normalizer (C : Set G)) := hC_inv.normalizer
  have hC_le_NC : C ≤ Subgroup.normalizer (C : Set G) := Subgroup.le_normalizer
  have : (C.subgroupOf (Subgroup.normalizer (C : Set G))).Normal := Subgroup.normal_in_normalizer
  have hcardNC : Nat.card ↥(Subgroup.normalizer (C : Set G)) ∣ Nat.card G :=
    (Subgroup.normalizer (C : Set G)).card_subgroup_dvd_card
  have hCopNC : Nat.Coprime (Nat.card A) (Nat.card ↥(Subgroup.normalizer (C : Set G))) :=
    hCop.coprime_dvd_right hcardNC
  have : Group.IsSolvable G := inferInstance
  have hNinv_eng : IsAInvariant (restrictAction hNC_inv)
      (C.subgroupOf (Subgroup.normalizer (C : Set G))) := by
    rw [OddOrder.Isaacs.Ch03.zi140]
    intro a x hx
    have hx' : (x : G) ∈ C := Subgroup.mem_subgroupOf.mp hx
    rw [Subgroup.mem_subgroupOf, zr188]
    exact hC_inv.smul_mem a hx'
  have hTrivN_eng : ∀ a : A, ∀ x ∈ C.subgroupOf (Subgroup.normalizer (C : Set G)),
      (restrictAction hNC_inv a) x = x := by
    intro a x hx
    rw [Subgroup.mem_subgroupOf] at hx
    apply Subtype.ext
    rw [zr188]
    exact (Subgroup.zm151.mp hx) a
  have hQuot_eng : ∀ a : A, ∀ x : ↥(Subgroup.normalizer (C : Set G)),
      ∃ y ∈ C.subgroupOf (Subgroup.normalizer (C : Set G)),
        (restrictAction hNC_inv a) x = x * y := by
    intro a x
    set g : G := x.1 with hg
    have hgNC : g ∈ Subgroup.normalizer (C : Set G) := x.2
    have htC : (φ a) g * g⁻¹ ∈ C := by
      apply hCC
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [SetLike.mem_coe] at hy
      have hyc : g⁻¹ * y * g ∈ C := by
        have h := Subgroup.mem_normalizer_iff.mp (inv_mem hgNC) y
        rw [inv_inv] at h
        exact h.mp hy
      have hfix : (φ a) (g⁻¹ * y * g) = g⁻¹ * y * g := by
        rw [hC, Subgroup.zm151] at hyc; exact hyc a
      rw [map_mul, map_mul, map_inv] at hfix
      have hyfix : (φ a) y = y := by
        rw [hC, Subgroup.zm151] at hy; exact hy a
      rw [hyfix] at hfix
      have key : ((φ a) g * g⁻¹) * y * ((φ a) g * g⁻¹)⁻¹ = y :=
        calc ((φ a) g * g⁻¹) * y * ((φ a) g * g⁻¹)⁻¹
            = (φ a) g * (g⁻¹ * y * g) * ((φ a) g)⁻¹ := by group
          _ = (φ a) g * (((φ a) g)⁻¹ * y * ((φ a) g)) * ((φ a) g)⁻¹ := by rw [← hfix]
          _ = y := by group
      exact (mul_inv_eq_iff_eq_mul.mp key).symm
    have hyC : g⁻¹ * (φ a) g ∈ C := by
      have h := Subgroup.mem_normalizer_iff.mp (inv_mem hgNC) ((φ a) g * g⁻¹)
      rw [inv_inv] at h
      have h2 : g⁻¹ * ((φ a) g * g⁻¹) * g ∈ C := h.mp htC
      rwa [show g⁻¹ * ((φ a) g * g⁻¹) * g = g⁻¹ * (φ a) g by group] at h2
    refine ⟨⟨g⁻¹ * (φ a) g, hC_le_NC hyC⟩, ?_, ?_⟩
    · rw [Subgroup.mem_subgroupOf]; exact hyC
    · apply Subtype.ext
      rw [zr188]
      simp only [Subgroup.coe_mul]
      rw [← hg]; group
  have hTrivNC : ∀ a : A, ∀ x : ↥(Subgroup.normalizer (C : Set G)),
      (restrictAction hNC_inv a) x = x :=
    zc23 hCopNC (Or.inr inferInstance)
      hNinv_eng hTrivN_eng hQuot_eng
  have hNC_le_C : Subgroup.normalizer (C : Set G) ≤ C := by
    intro g hg
    rw [hC, Subgroup.zm151]
    intro a
    exact congrArg Subtype.val (hTrivNC a ⟨g, hg⟩)
  have hNCeqC : Subgroup.normalizer (C : Set G) = C := le_antisymm hNC_le_C hC_le_NC
  have hC_top : C = ⊤ :=
    (normalizerCondition_iff_only_full_group_self_normalizing.mp
      Group.normalizerCondition_of_isNilpotent) C hNCeqC
  intro a g
  have hmem : g ∈ C := hC_top ▸ Subgroup.mem_top g
  rw [hC, Subgroup.zm151] at hmem
  exact hmem a
end OddOrder.BG.Ch1.S01
end
section
namespace OddOrder.BG.Ch1.S01
open OddOrder.Isaacs.Ch01
open Pointwise
theorem zi113
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    {T : Subgroup G} (hT : IsPGroup p T)
    {M : Subgroup G} (hM_p' : (Nat.card M).Coprime p) :
    T ⊓ M = ⊥ := by
  have hTM_le_T : T ⊓ M ≤ T := inf_le_left
  have hTM_le_M : T ⊓ M ≤ M := inf_le_right
  have hTM_pgroup : IsPGroup p (T ⊓ M : Subgroup G) :=
    hT.of_injective (Subgroup.inclusion hTM_le_T) (Subgroup.inclusion_injective hTM_le_T)
  have hcard_dvd : Nat.card (T ⊓ M : Subgroup G) ∣ Nat.card M :=
    Subgroup.card_dvd_of_le hTM_le_M
  obtain ⟨k, hk⟩ := hTM_pgroup.exists_card_eq
  rw [hk] at hcard_dvd
  have hcop_pow : ((p ^ k).Coprime (Nat.card M)) := (hM_p'.symm).pow_left k
  have hpow_eq_one : p ^ k = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop_pow dvd_rfl hcard_dvd
  rw [hpow_eq_one] at hk
  exact Subgroup.eq_bot_of_card_eq _ hk
theorem zh64
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    (hp' : OddOrder.Isaacs.Ch03.oPiCore {q | q ∉ ({p} : Set ℕ)} G = ⊥) :
    Subgroup.centralizer (OddOrder.Isaacs.Ch03.oPiCore ({p} : Set ℕ) G : Set G) ≤
      OddOrder.Isaacs.Ch03.oPiCore ({p} : Set ℕ) G :=
  OddOrder.Isaacs.Ch03.hall_higman_1_2_3 ({p} : Set ℕ) hp'
variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]
end OddOrder.BG.Ch1.S01
end
section
namespace IsPGroup
open Representation
universe uG uF uV
variable {p : ℕ} [Fact p.Prime]
variable {G : Type uG} [Group G] [Finite G]
variable {F : Type uF} [Field F] [CharP F p]
variable {V : Type uV} [AddCommGroup V] [Module F V] [Module.Finite F V]
omit [Finite G] [Module.Finite F V] [CharP F p] in
theorem zm164 (ρ : Representation F G V) (g : G) :
    (ρ g) ^ orderOf g = (1 : Module.End F V) := by
  rw [← map_pow, pow_orderOf_eq_one, map_one]
omit [Finite G] [Module.Finite F V] [CharP F p] in
theorem ze87
    (hG : IsPGroup p G) (ρ : Representation F G V) (g : G) :
    ∃ k : ℕ, (ρ g) ^ (p ^ k) = (1 : Module.End F V) := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hG g
  exact ⟨k, hk ▸ zm164 ρ g⟩
omit [Fact p.Prime] [Finite G] [Module.Finite F V] in
theorem zc206 [Nontrivial V] : CharP (Module.End F V) p := by
  refine charP_of_injective_algebraMap (R := F) (A := Module.End F V) ?_ p
  intro a b hab
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply smul_left_injective F hv
  have h_apply := DFunLike.congr_fun hab v
  simpa [Algebra.algebraMap_eq_smul_one, Module.End.one_apply] using h_apply
omit [Finite G] [Module.Finite F V] in
theorem ze132
    [Nontrivial V]
    (hG : IsPGroup p G) (ρ : Representation F G V) (g : G) :
    ∃ k : ℕ, ((ρ g : Module.End F V) - 1) ^ (p ^ k) = 0 := by
  have : CharP (Module.End F V) p := zc206
  obtain ⟨k, hk⟩ := ze87 hG ρ g
  refine ⟨k, ?_⟩
  rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), hk, one_pow, sub_self]
omit [Fact p.Prime] [Finite G] [Module.Finite F V] [CharP F p] in
theorem zk142
    [Nontrivial V] {f : Module.End F V} {N : ℕ} (hf : f ^ N = 0) :
    LinearMap.ker f ≠ ⊥ := by
  intro h_bot
  rw [LinearMap.ker_eq_bot] at h_bot
  have h_pow_inj : Function.Injective (⇑(f ^ N) : V → V) := by
    clear hf
    induction N with
    | zero =>
      intro a b hab
      simpa using hab
    | succ k ih =>
      intro a b hab
      rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply] at hab
      exact h_bot (ih hab)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply hv
  apply h_pow_inj
  rw [hf, LinearMap.zero_apply, map_zero]
omit [Fact p.Prime] [Finite G] [Module.Finite F V] [CharP F p] in
private theorem zz114
    {z : G} (hz : z ∈ Subgroup.center G) :
    (Subgroup.zpowers z).Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
  have hgz : Commute g z := Subgroup.mem_center_iff.mp hz g
  rw [(hgz.zpow_right k).eq, mul_inv_cancel_right]
  exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k
omit [Fact p.Prime] [Finite G] [Module.Finite F V] [CharP F p] in
private theorem zt97
    {W : Submodule F V} (hW : W ≠ ⊥) :
    (⊤ : Submodule F W) ≠ ⊥ := by
  obtain ⟨v, hvW, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  intro htop_bot
  have hv_bot : (⟨v, hvW⟩ : W) ∈ (⊥ : Submodule F W) := by
    simpa [htop_bot] using (Submodule.mem_top : (⟨v, hvW⟩ : W) ∈ (⊤ : Submodule F W))
  have hv_zero : (⟨v, hvW⟩ : W) = 0 := by
    simpa using hv_bot
  exact hv_ne (congrArg Subtype.val hv_zero)
theorem invariants_ne_bot
    (hG : IsPGroup p G) (ρ : Representation F G V)
    (hV : (⊤ : Submodule F V) ≠ ⊥) :
    ρ.invariants ≠ ⊥ := by
  classical
  let motive : ℕ → Prop := fun n =>
    ∀ {G' : Type uG} [Group G'] [Finite G'], Nat.card G' = n →
      ∀ {F' : Type uF} [Field F'] [CharP F' p]
        {V' : Type uV} [AddCommGroup V'] [Module F' V'] [Module.Finite F' V'],
        (hG : IsPGroup p G') → (ρ : Representation F' G' V') →
          (⊤ : Submodule F' V') ≠ ⊥ → ρ.invariants ≠ ⊥
  refine (Nat.strongRecOn (motive := motive) (Nat.card G) ?_) rfl hG ρ hV
  intro n ih G _ _ hcard F _ _ V _ _ _ hG ρ hV
  by_cases hNontriv : Nontrivial G
  ·
    have := hNontriv
    have := hG.center_nontrivial
    have : Nontrivial V := by
      obtain ⟨v, _, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
      exact ⟨v, 0, hv⟩
    obtain ⟨z, hz_ne⟩ := exists_ne (1 : Subgroup.center G)
    let Z : Subgroup G := Subgroup.zpowers (z : G)
    have hz_ne_coe : (z : G) ≠ 1 := fun hz => hz_ne (Subtype.ext hz)
    have hZ_normal : Z.Normal := zz114 z.2
    have hZ_ne_bot : Z ≠ ⊥ := Subgroup.zpowers_ne_bot.mpr hz_ne_coe
    have _hZ_card_lt : Nat.card (G ⧸ Z) < Nat.card G :=
      Subgroup.zc129 hZ_ne_bot
    obtain ⟨k, hk_pow⟩ := ze132 hG ρ (z : G)
    have hker_ne_bot : LinearMap.ker ((ρ (z : G) : Module.End F V) - 1) ≠ ⊥ :=
      zk142 hk_pow
    have hz_fixed_ne_bot :
        Representation.invariants (ρ.comp Z.subtype : Representation F Z V) ≠ ⊥ := by
      obtain ⟨v, hvker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
      have hvz : ρ (z : G) v = v := by
        change (((ρ (z : G) : Module.End F V) - 1) v = 0) at hvker
        rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hvker
        exact hvker
      let zZ : Z := ⟨z, Subgroup.mem_zpowers (z : G)⟩
      have hZ_cyclic : ∀ x : Z, x ∈ Subgroup.zpowers zZ := by
        intro x
        rw [Subgroup.mem_zpowers_iff]
        obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp x.2
        refine ⟨j, ?_⟩
        ext
        simpa [zZ] using hj
      have hv_inv :
          v ∈ Representation.invariants (ρ.comp Z.subtype : Representation F Z V) := by
        rw [Representation.mem_invariants_iff_of_forall_mem_zpowers
          (ρ := (ρ.comp Z.subtype : Representation F Z V)) zZ hZ_cyclic]
        simpa [zZ] using hvz
      intro hbot
      have hv_bot : v ∈ (⊥ : Submodule F V) := by
        simpa [hbot] using hv_inv
      exact hv_ne (by simpa using hv_bot)
    have hquot_inv_ne_bot :
        Representation.invariants (Representation.quotientToInvariants ρ Z) ≠ ⊥ := by
      have hlt : Nat.card (G ⧸ Z) < n := by
        simpa [hcard] using _hZ_card_lt
      exact ih (Nat.card (G ⧸ Z)) hlt rfl (hG.to_quotient Z)
        (Representation.quotientToInvariants ρ Z) (zt97 hz_fixed_ne_bot)
    obtain ⟨w, hw_inv, hw_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot hquot_inv_ne_bot
    have hwV_inv : (w : V) ∈ ρ.invariants := by
      rw [Representation.mem_invariants]
      intro g
      have hwg := (Representation.mem_invariants (Representation.quotientToInvariants ρ Z) w).mp
        hw_inv (QuotientGroup.mk' Z g)
      simpa using congrArg Subtype.val hwg
    intro hbot
    have hw_bot : (w : V) ∈ (⊥ : Submodule F V) := by
      simpa [hbot] using hwV_inv
    apply hw_ne
    ext
    simpa using hw_bot
  ·
    have : Subsingleton G := not_nontrivial_iff_subsingleton.mp hNontriv
    have h_eq_top : ρ.invariants = ⊤ := by
      rw [eq_top_iff]
      intro v _ g
      have hg : g = 1 := Subsingleton.elim g 1
      rw [hg, map_one, Module.End.one_apply]
    intro h_inv_bot
    apply hV
    calc (⊤ : Submodule F V)
        = ρ.invariants := h_eq_top.symm
      _ = ⊥ := h_inv_bot
end IsPGroup
end
section
open scoped TensorProduct
namespace OddOrder.RepresentationTheory
universe uFrobeniusL uFrobeniusV uFrobeniusW
noncomputable def zb149
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (K : Type*) [Field K] [Algebra F K]
    (ρ : Representation F G V) :
    Representation K G (TensorProduct F K V) where
  toFun g := TensorProduct.AlgebraTensorModule.map (R := F) (A := K)
    (M := K) (N := V) (P := K) (Q := V)
    (LinearMap.id : K →ₗ[K] K) (ρ g)
  map_one' := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a v
    simp
  map_mul' g h := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a v
    simp [map_mul]
theorem zb75
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (K : Type*) [Field K] [Algebra F K] [Module.FaithfullyFlat F K]
    (ρ : Representation F G V) (hfaithful : Function.Injective ρ) :
    Function.Injective (zb149 K ρ) := by
  intro g h hgh
  apply hfaithful
  ext v
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := F) (B := K) V
  have hmap := congrArg
    (fun f : TensorProduct F K V →ₗ[K] TensorProduct F K V => f (1 ⊗ₜ[F] v)) hgh
  simpa [zb149] using hmap
universe uBaseChangeF uBaseChangeK uBaseChangeC uBaseChangeV uBaseChangeW
end OddOrder.RepresentationTheory
end
section
namespace OddOrder.Isaacs.Ch06
open OddOrder.GroupTheory
theorem ze3
    {P : Type*} [Group P] [Finite P] {p : ℕ} [hp : Fact p.Prime]
    (hP : IsPGroup p P)
    {C : Subgroup P} [C.Normal]
    (hC_lt_cent : C < Subgroup.centralizer (C : Set P)) :
    ∃ B : Subgroup P, B.Normal ∧ C < B ∧ B ≤ Subgroup.centralizer (C : Set P) ∧
      C.relIndex B = p ∧ IsMulCommutative B := by
  have hCent_normal : (Subgroup.centralizer (C : Set P)).Normal :=
    Subgroup.normal_centralizer
  obtain ⟨B, hB_normal, hC_lt_B, hB_le_cent, hC_rel⟩ :=
    OddOrder.Isaacs.Ch01.IsPGroup.ze106
      hP (N := C) (M := Subgroup.centralizer (C : Set P)) hC_lt_cent
  have hC_sub_normal : (C.subgroupOf B).Normal := inferInstance
  have hC_sub_le_center : C.subgroupOf B ≤ Subgroup.center B := by
    intro c hc
    rw [Subgroup.mem_center_iff]
    intro b
    apply Subtype.ext
    have hb_cent : ((b : B) : P) ∈ Subgroup.centralizer (C : Set P) :=
      hB_le_cent b.2
    have hc_mem : ((c : B) : P) ∈ C := by
      simpa [Subgroup.mem_subgroupOf] using hc
    have h_comm :
        ((c : B) : P) * ((b : B) : P) = ((b : B) : P) * ((c : B) : P) :=
      (Subgroup.mem_centralizer_iff.mp hb_cent) ((c : B) : P) hc_mem
    exact h_comm.symm
  have h_card_quot : Nat.card (B ⧸ C.subgroupOf B) = p := by
    rw [← Subgroup.index_eq_card]
    simpa [Subgroup.relIndex] using hC_rel
  have h_cyclic_quot : IsCyclic (B ⧸ C.subgroupOf B) :=
    isCyclic_of_prime_card h_card_quot
  have hB_comm : ∀ x y : B, x * y = y * x := by
    have : IsCyclic (B ⧸ C.subgroupOf B) := h_cyclic_quot
    exact (MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
      (QuotientGroup.mk' (C.subgroupOf B)) (by
        rw [QuotientGroup.ker_mk']
        exact hC_sub_le_center)).is_comm.comm
  exact ⟨B, hB_normal, hC_lt_B, hB_le_cent, hC_rel, ⟨⟨hB_comm⟩⟩⟩
theorem ze43
    {P : Type*} [Group P] [Finite P] :
    ∃ C : Subgroup P, C.Normal ∧ IsMulCommutative C ∧
      ∀ B : Subgroup P, B.Normal → IsMulCommutative B → C < B → False := by
  classical
  let S : Set (Subgroup P) := {C | C.Normal ∧ IsMulCommutative C}
  have hS_nonempty : S.Nonempty := by
    refine ⟨⊥, ?_⟩
    exact ⟨inferInstance, inferInstance⟩
  obtain ⟨C, hC_max⟩ := (Set.toFinite S).exists_maximal hS_nonempty
  refine ⟨C, hC_max.1.1, hC_max.1.2, ?_⟩
  intro B hB_normal hB_comm hC_lt_B
  have hB_mem : B ∈ S := ⟨hB_normal, hB_comm⟩
  exact hC_lt_B.not_ge (hC_max.2 hB_mem hC_lt_B.le)
theorem zc11
    {P : Type*} [Group P] [Finite P] {p : ℕ} [hp : Fact p.Prime]
    (hP : IsPGroup p P)
    {C : Subgroup P} [C.Normal] (hC_comm : IsMulCommutative C)
    (hC_max : ∀ B : Subgroup P, B.Normal → IsMulCommutative B → C < B → False) :
    Subgroup.centralizer (C : Set P) = C := by
  have hC_le_cent : C ≤ Subgroup.centralizer (C : Set P) := by
    have : IsMulCommutative C := hC_comm
    exact Subgroup.le_centralizer (H := C)
  have hcent_le_C : Subgroup.centralizer (C : Set P) ≤ C := by
    by_contra hnot
    have hne : C ≠ Subgroup.centralizer (C : Set P) := by
      intro h_eq
      exact hnot (le_of_eq h_eq.symm)
    have hlt : C < Subgroup.centralizer (C : Set P) := lt_of_le_of_ne hC_le_cent hne
    obtain ⟨B, hB_normal, hC_lt_B, _hB_le_cent, _hC_rel, hB_comm⟩ :=
      ze3 hP hlt
    exact hC_max B hB_normal hB_comm hC_lt_B
  exact le_antisymm hcent_le_C hC_le_cent
end OddOrder.Isaacs.Ch06
end
section
open scoped IsMulCommutative
namespace OddOrder.BG.Ch1_Preliminary
open OddOrder.GroupTheory OddOrder.Isaacs.Ch03 OddOrder.Isaacs.Ch04
variable {p : ℕ}
variable {R : Type*} [Group R] {A : Type*} [Group A] {φ : A →* MulAut R}
noncomputable def mulAutToEnd (W : Type*) [Group W] [IsMulCommutative W] (p : ℕ)
    [Module (ZMod p) (Additive W)] :
    MulAut W →* Module.End (ZMod p) (Additive W) where
  toFun φ := ((MulEquiv.toAdditive φ).toLinearEquiv
      (fun c x => ZMod.map_smul (MulEquiv.toAdditive φ).toAddMonoidHom c x)).toLinearMap
  map_one' := by ext x; rfl
  map_mul' φ ψ := by ext x; rfl
end OddOrder.BG.Ch1_Preliminary
end
section
namespace OddOrder.GroupTheory.RepresentationTheory
section RelativeStep
variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]
variable {G : Type*} [Group G] [Finite G]
private lemma zp88
    (T : Module.End F V) {w : V} (hTw : T w = 0) :
    ∀ n : ℕ, (((1 : Module.End F V) + T) ^ n) w = w := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    have h_one_add_w : ((1 : Module.End F V) + T) w = w := by
      rw [LinearMap.add_apply, Module.End.one_apply, hTw, add_zero]
    rw [h_one_add_w, ih]
private lemma zp49
    (T : Module.End F V) {u : V} (hT2u : T (T u) = 0) :
    ∀ n : ℕ, (((1 : Module.End F V) + T) ^ n) u = u + n • T u := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    have h_one_add_u : ((1 : Module.End F V) + T) u = u + T u := by
      rw [LinearMap.add_apply, Module.End.one_apply]
    rw [h_one_add_u, map_add, ih,
        zp88 T hT2u k, succ_nsmul]
    abel
omit [Finite G] in
theorem zc53
    (ρ : Representation F G V) [NeZero (Nat.card G : F)]
    {W U : Submodule F V}
    (hW_triv : ∀ (g : G) (w : V), w ∈ W → ρ g w = w)
    (hUW_triv : ∀ (g : G) (u : V), u ∈ U → ρ g u - u ∈ W) :
    ∀ (g : G) (u : V), u ∈ U → ρ g u = u := by
  intro g u huU
  set T : Module.End F V := (ρ g : Module.End F V) - 1 with hT_def
  have hTu : T u ∈ W := by
    change ρ g u - u ∈ W
    exact hUW_triv g u huU
  have hT2u : T (T u) = 0 := by
    have h1 : ρ g (T u) = T u := hW_triv g _ hTu
    change ((ρ g : Module.End F V) - 1) (T u) = 0
    rw [LinearMap.sub_apply, Module.End.one_apply, h1, sub_self]
  set m : ℕ := orderOf g with hm_def
  have h_pow_apply : (((1 : Module.End F V) + T) ^ m) u = u + m • T u :=
    zp49 T hT2u m
  have h_one_add_T : (1 : Module.End F V) + T = (ρ g : Module.End F V) := by
    rw [hT_def]; abel
  have h_pow_one : (((1 : Module.End F V) + T) ^ m) u = u := by
    rw [h_one_add_T]
    have hpow : (ρ g : Module.End F V) ^ m = ρ (g ^ m) := (map_pow ρ g m).symm
    rw [hpow, hm_def, pow_orderOf_eq_one, map_one, Module.End.one_apply]
  have h_m_T_u : m • T u = 0 := by
    have h_eq : u + m • T u = u := h_pow_apply.symm.trans h_pow_one
    have := h_eq.trans (add_zero u).symm
    exact add_left_cancel this
  have hm_dvd : m ∣ Nat.card G := orderOf_dvd_natCard g
  have h_m_ne_zero : (m : F) ≠ 0 := by
    intro h_zero
    apply NeZero.ne (Nat.card G : F)
    obtain ⟨k, hk⟩ := hm_dvd
    rw [hk, Nat.cast_mul, h_zero, zero_mul]
  have h_smul_T_u : (m : F) • T u = 0 := by
    rw [Nat.cast_smul_eq_nsmul]; exact h_m_T_u
  have h_T_u_zero : T u = 0 := by
    rcases smul_eq_zero.mp h_smul_T_u with h | h
    · exact absurd h h_m_ne_zero
    · exact h
  have h_diff : (ρ g : Module.End F V) u - u = 0 := by
    have h1 : T u = (ρ g : Module.End F V) u - u := by
      change ((ρ g : Module.End F V) - 1) u = _
      rw [LinearMap.sub_apply, Module.End.one_apply]
    rw [← h1]; exact h_T_u_zero
  exact sub_eq_zero.mp h_diff
omit [Finite G] in
theorem zc115
    (ρ : Representation F G V) [NeZero (Nat.card G : F)]
    {n : ℕ} (s : Fin (n + 1) → Submodule F V)
    (h_bot : s 0 = ⊥) (h_top : s (Fin.last n) = ⊤)
    (h_triv_quot : ∀ (g : G) (i : Fin n) (v : V),
        v ∈ s i.succ → ρ g v - v ∈ s i.castSucc) :
    ∀ (g : G) (v : V), ρ g v = v := by
  suffices h_key : ∀ (i : Fin (n + 1)) (g : G) (v : V), v ∈ s i → ρ g v = v by
    intro g v
    exact h_key (Fin.last n) g v (by rw [h_top]; trivial)
  intro i
  induction i using Fin.induction with
  | zero =>
    intro g v hv
    rw [h_bot] at hv
    rw [(Submodule.mem_bot _).mp hv, map_zero]
  | succ j ih =>
    intro g v hv
    exact zc53 ρ
      (W := s j.castSucc) (U := s j.succ)
      (fun g' w hw => ih g' w hw)
      (fun g' u hu => h_triv_quot g' j u hu) g v hv
end RelativeStep
end OddOrder.GroupTheory.RepresentationTheory
end
section
open Module
namespace OddOrder.BG.AppA
/-- A solvable group of odd order has no faithful irreducible representation of degree two and
determinant one over an algebraically closed field. -/
theorem no_two_dim {F : Type*} [Field F] [IsAlgClosed F] {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    (hodd : Odd (Nat.card G)) (hdim : finrank F V = 2) (ρ : Representation F G V)
    (hinj : Function.Injective ρ)
    (hirr : ∀ U : Submodule F V, (∀ g : G, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hdet : ∀ g, LinearMap.det (ρ g) = 1) : False := by
  classical
  have hmul : ∀ g h v, ρ (g * h) v = ρ g (ρ h v) := fun g h v => by rw [map_mul]; rfl
  have hinv : ∀ g v, ρ g⁻¹ (ρ g v) = v := fun g v => by rw [← hmul]; simp
  have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  have hroot : ∀ h : G, h ^ 2 = 1 → h = 1 := by
    intro h hh
    have h1 := orderOf_dvd_of_pow_eq_one hh
    have h2 := orderOf_dvd_natCard h
    exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes hodd.coprime_two_left h1 h2)
  -- the group is not trivial
  have hG : Nontrivial G := by
    by_contra hc
    rw [not_nontrivial_iff_subsingleton] at hc
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    rcases hirr (F ∙ v) (fun g w hw => by rw [Subsingleton.elim g 1]; simpa using hw) with h | h
    · exact hv (Submodule.span_singleton_eq_bot.1 h)
    · have := finrank_span_singleton (K := F) hv
      rw [h, finrank_top, hdim] at this; omega
  obtain ⟨N, hN, -⟩ := OddOrder.Isaacs.Ch02.ze60 (⊤ : Subgroup G)
    top_ne_bot
  obtain ⟨r, -, hel⟩ := OddOrder.Isaacs.Ch03.zm14 hN
  have hNn : N.Normal := hN.1
  obtain ⟨⟨n, hnN⟩, hn⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hN.2.1
  have hn1 : n ≠ 1 := fun e => hn (Subtype.ext e)
  have hcom : ∀ m ∈ N, m * n = n * m := fun m hm => congrArg Subtype.val (hel.1 ⟨m, hm⟩ ⟨n, hnN⟩)
  -- `n` is not a scalar
  have hns : ∀ a : F, ¬ ∀ v, ρ n v = a • v := by
    intro a ha
    have h1 : ρ n = a • (LinearMap.id : V →ₗ[F] V) := LinearMap.ext ha
    have h2 := hdet n
    rw [h1, LinearMap.det_smul, LinearMap.det_id, hdim, mul_one] at h2
    refine hn1 (hroot n (hinj ?_))
    ext v
    rw [pow_two, hmul, ha, ha, smul_smul, ← pow_two, h2, map_one]; simp
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (ρ n)
  have hlt : ∀ c : F, finrank F (Module.End.eigenspace (ρ n) c) ≤ 1 := by
    intro c
    have : Module.End.eigenspace (ρ n) c ≠ ⊤ := by
      intro h
      exact hns c fun v => Module.End.mem_eigenspace_iff.1 (h ▸ Submodule.mem_top)
    have := Submodule.finrank_lt this
    omega
  set E := Module.End.eigenspace (ρ n) a with hE
  obtain ⟨v, hvE, hv0⟩ := (Submodule.ne_bot_iff E).1 ha
  have hE1 : ∀ w ∈ E, ∃ c : F, c • v = w := by
    have h1 : finrank F E = 1 := by
      have : 0 < finrank F E := Module.finrank_pos_iff_exists_ne_zero.2
        ⟨⟨v, hvE⟩, fun h => hv0 (congrArg Subtype.val h)⟩
      have := hlt a
      rw [← hE] at this
      omega
    intro w hw
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hvE⟩ : E)
      (fun h => hv0 (congrArg Subtype.val h))).1 h1 ⟨w, hw⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  -- each `ρ h v` is an eigenvector of `n`
  have hev : ∀ h : G, ∃ c : F, ρ n (ρ h v) = c • ρ h v := by
    intro h
    have hm : h⁻¹ * n * h ∈ N := by simpa using hNn.conj_mem n hnN h⁻¹
    have h1 : ρ (h⁻¹ * n * h) v ∈ E := by
      rw [hE, Module.End.mem_eigenspace_iff, ← hmul, ← hcom _ hm, hmul,
        Module.End.mem_eigenspace_iff.1 hvE, map_smul]
    obtain ⟨c, hc⟩ := hE1 _ h1
    refine ⟨c, ?_⟩
    rw [← map_smul, hc, ← hmul, ← hmul]
    congr 2; group
  choose χ hχ using hev
  have hne : ∀ h, ρ h v ≠ 0 := fun h h0 => hv0 (by rw [← hinv h v, h0, map_zero])
  -- two elements with the same eigenvalue give the same line
  have hsame : ∀ h k, χ h = χ k → ∃ c : F, ρ k v = c • ρ h v := by
    intro h k e
    have h1 : ρ h v ∈ Module.End.eigenspace (ρ n) (χ h) := Module.End.mem_eigenspace_iff.2 (hχ h)
    have h2 : ρ k v ∈ Module.End.eigenspace (ρ n) (χ h) :=
      Module.End.mem_eigenspace_iff.2 (e ▸ hχ k)
    have h3 : finrank F (Module.End.eigenspace (ρ n) (χ h)) = 1 := by
      have : 0 < finrank F (Module.End.eigenspace (ρ n) (χ h)) :=
        Module.finrank_pos_iff_exists_ne_zero.2
          ⟨⟨_, h1⟩, fun h0 => hne h (congrArg Subtype.val h0)⟩
      have := hlt (χ h)
      omega
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨_, h1⟩ : Module.End.eigenspace (ρ n) (χ h))
      (fun h0 => hne h (congrArg Subtype.val h0))).1 h3 ⟨_, h2⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  -- the stabilizer of the first line
  have hχ1 : ∀ (h k : G) (c : F), ρ h v = c • ρ k v → χ h = χ k := by
    intro h k c e
    have h1 := hχ h
    rw [e, map_smul, hχ k, smul_comm c, ← e] at h1
    have h2 := sub_eq_zero.2 h1
    rw [← sub_smul] at h2
    exact (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right (hne h))).symm
  have hthree : ∀ h k l, χ h = χ k ∨ χ h = χ l ∨ χ k = χ l := by
    intro h k l
    by_contra hc
    push Not at hc
    have hi : Function.Injective ![χ h, χ k, χ l] := by
      obtain ⟨h1, h2, h3⟩ := hc
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact absurd hij h1
        | exact absurd hij h2
        | exact absurd hij h3
        | exact absurd hij.symm h1
        | exact absurd hij.symm h2
        | exact absurd hij.symm h3
    have := Module.End.eigenvectors_linearIndependent' (ρ n) ![χ h, χ k, χ l] hi
      ![ρ h v, ρ k v, ρ l v] (by
        intro i
        fin_cases i
        · exact Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (hχ h), hne h⟩
        · exact Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (hχ k), hne k⟩
        · exact Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (hχ l), hne l⟩)
    have := this.fintype_card_le_finrank
    rw [hdim] at this
    simp at this
  -- `h` sends lines to lines
  have hmove : ∀ g h k, χ h = χ k → χ (g * h) = χ (g * k) := by
    intro g h k e
    obtain ⟨c, hc⟩ := hsame k h e.symm
    exact hχ1 _ _ c (by rw [hmul, hc, map_smul, hmul])
  have hall : ∀ h, χ h = χ 1 := by
    intro h
    by_contra hh
    have h2 : χ (h ^ 2) = χ 1 := by
      rcases hthree (h ^ 2) h 1 with e | e | e
      · have := hmove h⁻¹ _ _ e
        rw [pow_two, inv_mul_cancel_left, inv_mul_cancel] at this
        exact absurd this hh
      · exact e
      · exact absurd e hh
    have h3 : ∀ k : ℕ, χ ((h ^ 2) ^ k) = χ 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        have := hmove (h ^ 2) _ _ ih
        rw [this, mul_one, h2]
    obtain ⟨m, hm⟩ := hodd
    have h4 : (h ^ 2) ^ (m + 1) = h := by
      rw [← pow_mul, show 2 * (m + 1) = Nat.card G + 1 by omega, pow_succ, pow_card_eq_one',
        one_mul]
    exact hh (h4 ▸ h3 (m + 1))
  rcases hirr (F ∙ v) (fun g w hw => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    obtain ⟨d, hd⟩ := hsame 1 g (hall g).symm
    rw [map_smul, hd]
    simp only [map_one, Module.End.one_apply]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)))
    with h | h
  · exact hv0 (Submodule.span_singleton_eq_bot.1 h)
  · have := finrank_span_singleton (K := F) hv0
    rw [h, finrank_top, hdim] at this; omega
theorem det_one_of_sq {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] [Nontrivial V] {p : ℕ} [Fact p.Prime] [CharP F p] (T : Module.End F V)
    (h : (T - 1) ^ 2 = 0) : LinearMap.det T = 1 := by
  have hp : p.Prime := Fact.out
  have hT : T ^ p = 1 := by
    have : CharP (Module.End F V) p := IsPGroup.zc206
    have h0 : (T - 1) ^ p = 0 := by
      rw [← Nat.sub_add_cancel hp.two_le, pow_add, h, mul_zero]
    rw [sub_pow_char_of_commute p (Commute.one_right _), one_pow, sub_eq_zero] at h0
    exact h0
  have h2 := congrArg LinearMap.det hT
  rw [map_pow, map_one] at h2
  have h3 : (LinearMap.det T - 1) ^ p = 0 := by rw [sub_pow_char, one_pow, h2, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff hp.ne_zero |>.1 h3)
end OddOrder.BG.AppA
end
section
open Subgroup
namespace OddOrder.BG.AppA
theorem ze189 {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {p : ℕ}
    [Fact p.Prime] (hO : OddOrder.Isaacs.Ch01.opCore p G = ⊥) (x : G)
    (h : ∀ g : G, IsPGroup p (Subgroup.closure ({x, g * x * g⁻¹} : Set G))) : x = 1 := by
  have hp : p.Prime := Fact.out
  set K : Subgroup G := OddOrder.Isaacs.Ch03.oPiCore ({p} : Set ℕ)ᶜ G with hK
  have hKn : K.Normal := by rw [hK]; infer_instance
  have hCK : centralizer (K : Set G) ≤ K := by
    refine OddOrder.Isaacs.Ch03.hall_higman_1_2_3 (({p} : Set ℕ)ᶜ) ?_
    have : {q | q ∉ (({p} : Set ℕ)ᶜ)} = ({p} : Set ℕ) := by ext q; simp
    rw [this, OddOrder.Isaacs.Ch04.zo125, hO]
  have hpK : ¬ p ∣ Nat.card K := by
    intro hd
    have := OddOrder.Isaacs.Ch03.oPiCore.isPiGroup (G := G) (({p} : Set ℕ)ᶜ) p
      (Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.card_pos.ne'⟩)
    exact this rfl
  have key : ∀ g c : G, c ∈ K → c ∈ Subgroup.closure ({x, g * x * g⁻¹} : Set G) → c = 1 := by
    intro g c hc hc'
    obtain ⟨k, hk⟩ := h g ⟨c, hc'⟩
    have hk' : c ^ p ^ k = 1 := congrArg Subtype.val hk
    have h1 : orderOf c ∣ Nat.card K := K.orderOf_dvd_natCard hc
    have h2 : orderOf c ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk'
    exact orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes
      (Nat.Coprime.pow_right k ((hp.coprime_iff_not_dvd.2 hpK).symm)) h1 h2)
  have hxC : x ∈ centralizer (K : Set G) := by
    rw [mem_centralizer_iff]
    intro k hk
    have hc : x * k * x⁻¹ * k⁻¹ = 1 := by
      refine key k _ (K.mul_mem (hKn.conj_mem k hk x) (K.inv_mem hk)) ?_
      have : x * k * x⁻¹ * k⁻¹ = x * (k * x * k⁻¹)⁻¹ := by group
      rw [this]
      exact mul_mem (subset_closure (by simp)) (inv_mem (subset_closure (by simp)))
    have := mul_inv_eq_one.1 hc
    exact (mul_inv_eq_iff_eq_mul.1 this).symm
  exact key 1 x (hCK hxC) (subset_closure (by simp))
end OddOrder.BG.AppA
end
section
namespace OddOrder.BG.AppA
open Representation Module Function LinearMap Submodule
universe uF uG uV
variable {p : ℕ} [Fact p.Prime]
variable {F : Type uF} [Field F] [CharP F p]
variable {V : Type uV} [AddCommGroup V] [Module F V] [Module.Finite F V]
variable {G : Type uG} [Group G]
section DimReduction
theorem zq10
    [IsAlgClosed F] [Nontrivial V]
    (ρ : Representation F G V) (_hfaithful : Function.Injective ρ)
    (hirr : ∀ U : Submodule F V,
      (∀ g : G, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = ⊤)
    (x y : G) (hgen : Subgroup.closure ({x, y} : Set G) = ⊤)
    (hx : ((ρ x : Module.End F V) - 1) ^ 2 = 0) (hxne : ρ x ≠ 1)
    (hy : ((ρ y : Module.End F V) - 1) ^ 2 = 0) (hyne : ρ y ≠ 1) :
    Module.finrank F V = 2 := by
  set Tx : Module.End F V := (ρ x : Module.End F V) - 1 with hTx_def
  set Ty : Module.End F V := (ρ y : Module.End F V) - 1 with hTy_def
  set V_1 : Submodule F V := LinearMap.ker Tx with hV1_def
  set V_2 : Submodule F V := LinearMap.ker Ty with hV2_def
  set W_1 : Submodule F V := LinearMap.range Tx with hW1_def
  set W_2 : Submodule F V := LinearMap.range Ty with hW2_def
  have hW1_le_V1 : W_1 ≤ V_1 := by
    rw [hW1_def, hV1_def, LinearMap.range_le_ker_iff]
    have : Tx * Tx = 0 := by
      have : Tx ^ 2 = 0 := hx
      simpa [pow_two] using this
    exact this
  have hW2_le_V2 : W_2 ≤ V_2 := by
    rw [hW2_def, hV2_def, LinearMap.range_le_ker_iff]
    have : Ty * Ty = 0 := by
      have : Ty ^ 2 = 0 := hy
      simpa [pow_two] using this
    exact this
  have h_rn_x : Module.finrank F W_1 + Module.finrank F V_1 = Module.finrank F V :=
    LinearMap.finrank_range_add_finrank_ker Tx
  have h_rn_y : Module.finrank F W_2 + Module.finrank F V_2 = Module.finrank F V :=
    LinearMap.finrank_range_add_finrank_ker Ty
  have hd_le_2d1 : Module.finrank F V ≤ 2 * Module.finrank F V_1 := by
    have hW1_le := Submodule.finrank_mono hW1_le_V1
    omega
  have hd_le_2d2 : Module.finrank F V ≤ 2 * Module.finrank F V_2 := by
    have hW2_le := Submodule.finrank_mono hW2_le_V2
    omega
  have hx_triv_V1 : ∀ v ∈ V_1, ρ x v = v := by
    intro v hv
    have h : Tx v = 0 := hv
    have e : Tx v = ρ x v - v := by
      simp [hTx_def, LinearMap.sub_apply, Module.End.one_apply]
    rw [e] at h
    exact sub_eq_zero.mp h
  have hy_triv_V2 : ∀ v ∈ V_2, ρ y v = v := by
    intro v hv
    have h : Ty v = 0 := hv
    have e : Ty v = ρ y v - v := by
      simp [hTy_def, LinearMap.sub_apply, Module.End.one_apply]
    rw [e] at h
    exact sub_eq_zero.mp h
  have hV12_inter_bot : V_1 ⊓ V_2 = ⊥ := by
    by_contra hne
    have h_triv_all : ∀ g : G, ∀ v ∈ V_1 ⊓ V_2, ρ g v = v := by
      intro g v hv
      have hg_mem : g ∈ Subgroup.closure ({x, y} : Set G) := by rw [hgen]; trivial
      induction hg_mem using Subgroup.closure_induction with
      | mem h hh =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
        rcases hh with h_eq | h_eq
        · subst h_eq
          exact hx_triv_V1 v (Submodule.mem_inf.mp hv).1
        · subst h_eq
          exact hy_triv_V2 v (Submodule.mem_inf.mp hv).2
      | one => rw [map_one, Module.End.one_apply]
      | mul a b _ _ ihA ihB =>
        rw [map_mul, Module.End.mul_apply, ihB, ihA]
      | inv a _ ihA =>
        have : ρ a⁻¹ (ρ a v) = ρ a⁻¹ v := by rw [ihA]
        rw [← this, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
          Module.End.one_apply]
    have hW_inv : ∀ g : G, ∀ v ∈ V_1 ⊓ V_2, ρ g v ∈ V_1 ⊓ V_2 := by
      intro g v hv
      rw [h_triv_all g v hv]; exact hv
    rcases hirr (V_1 ⊓ V_2) hW_inv with h_bot | h_top
    · exact hne h_bot
    ·
      apply hxne
      ext v
      rw [Module.End.one_apply]
      have hv1 : v ∈ V_1 := by
        have : v ∈ V_1 ⊓ V_2 := by rw [h_top]; exact Submodule.mem_top
        exact (Submodule.mem_inf.mp this).1
      exact hx_triv_V1 v hv1
  have hV2_ne_bot : V_2 ≠ ⊥ := by
    intro h
    have hW2_le : W_2 ≤ ⊥ := hW2_le_V2.trans h.le
    have hW2_bot : W_2 = ⊥ := le_bot_iff.mp hW2_le
    have hTy_zero : Ty = 0 := LinearMap.range_eq_bot.mp hW2_bot
    apply hyne
    have : (ρ y : Module.End F V) - 1 = 0 := hTy_zero
    exact sub_eq_zero.mp this
  have hT_maps : ∀ v ∈ V_2, ((Ty * Tx : Module.End F V)) v ∈ V_2 := by
    intro v _
    change Ty (Tx v) ∈ V_2
    exact hW2_le_V2 ⟨Tx v, rfl⟩
  have hV2_fd : FiniteDimensional F V_2 := inferInstance
  have hV2_nontriv : Nontrivial (V_2 : Submodule F V) :=
    Submodule.nontrivial_iff_ne_bot.mpr hV2_ne_bot
  let T : V_2 →ₗ[F] V_2 := (Ty * Tx : Module.End F V).restrict hT_maps
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
  obtain ⟨v_sub, hv_sub_mem, hv_sub_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  have hT_eq : T v_sub = μ • v_sub := by
    rwa [Module.End.mem_eigenspace_iff] at hv_sub_mem
  set v : V := v_sub.val with hv_def
  have hu_1_ne : v ≠ 0 := by
    intro h
    apply hv_sub_ne
    ext
    exact h
  have hu_2_V1 : Tx v ∈ V_1 := hW1_le_V1 ⟨v, rfl⟩
  have hT_inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w_sub hw_ker
    have h_val_zero : (Ty * Tx : Module.End F V) w_sub.val = 0 := by
      have h := congr_arg Subtype.val (hw_ker : T w_sub = 0)
      simpa [T] using h
    have hTyTx : Ty (Tx w_sub.val) = 0 := by
      rw [Module.End.mul_apply] at h_val_zero; exact h_val_zero
    have hTxw_V2 : Tx w_sub.val ∈ V_2 := hTyTx
    have hTxw_V1 : Tx w_sub.val ∈ V_1 := hW1_le_V1 ⟨w_sub.val, rfl⟩
    have hTxw_zero : Tx w_sub.val = 0 := by
      have : Tx w_sub.val ∈ V_1 ⊓ V_2 := Submodule.mem_inf.mpr ⟨hTxw_V1, hTxw_V2⟩
      rw [hV12_inter_bot] at this
      exact (Submodule.mem_bot _).mp this
    have hw_V1 : w_sub.val ∈ V_1 := hTxw_zero
    have : w_sub.val ∈ V_1 ⊓ V_2 := Submodule.mem_inf.mpr ⟨hw_V1, w_sub.prop⟩
    rw [hV12_inter_bot] at this
    exact Subtype.ext ((Submodule.mem_bot _).mp this)
  have hμ_ne : μ ≠ 0 := by
    intro hμ_zero
    apply hv_sub_ne
    apply hT_inj
    rw [hT_eq, hμ_zero, zero_smul, LinearMap.map_zero]
  have hu_2_ne : Tx v ≠ 0 := by
    intro hu_2_zero
    have hv_V1 : v ∈ V_1 := hu_2_zero
    have : v ∈ V_1 ⊓ V_2 := Submodule.mem_inf.mpr ⟨hv_V1, v_sub.prop⟩
    rw [hV12_inter_bot] at this
    exact hu_1_ne ((Submodule.mem_bot _).mp this)
  have hxv : ρ x v = v + Tx v := by
    have h : Tx v = ρ x v - v := by
      simp [hTx_def, LinearMap.sub_apply, Module.End.one_apply]
    rw [h]; abel
  have hxTxv : ρ x (Tx v) = Tx v := hx_triv_V1 (Tx v) hu_2_V1
  have hyv : ρ y v = v := hy_triv_V2 v v_sub.prop
  have hyTxv : ρ y (Tx v) = Tx v + μ • v := by
    have hTyTxv : Ty (Tx v) = μ • v := by
      have h1 : (Ty * Tx : Module.End F V) v = (T v_sub).val := by
        change (Ty * Tx : Module.End F V) v_sub.val = (T v_sub).val
        simp [T]
      rw [Module.End.mul_apply] at h1
      rw [h1, hT_eq]
      rfl
    have h_diff : ρ y (Tx v) - Tx v = μ • v := by
      have e : Ty (Tx v) = ρ y (Tx v) - Tx v := by
        simp [hTy_def, LinearMap.sub_apply, Module.End.one_apply]
      rw [e] at hTyTxv; exact hTyTxv
    rw [← h_diff]; abel
  set U : Submodule F V := Submodule.span F {v, Tx v} with hU_def
  have hv_in_U : v ∈ U := Submodule.subset_span (Set.mem_insert _ _)
  have hTxv_in_U : Tx v ∈ U := Submodule.subset_span (by simp)
  have hU_fd : FiniteDimensional F U := inferInstance
  let stab : Subgroup G :=
    { carrier := { g | ∀ u ∈ U, ρ g u ∈ U }
      one_mem' := by intro u hu; rw [map_one, Module.End.one_apply]; exact hu
      mul_mem' := by
        intro a b ha hb u hu
        rw [map_mul, Module.End.mul_apply]; exact ha _ (hb _ hu)
      inv_mem' := by
        intro a ha u hu
        let f : U →ₗ[F] U := LinearMap.restrict (ρ a) (fun w hw => ha w hw)
        have hρa_inj : Function.Injective ((ρ a) : V → V) := by
          intro p q hpq
          have : ρ a⁻¹ (ρ a p) = ρ a⁻¹ (ρ a q) := congr_arg _ hpq
          have heq : (ρ a⁻¹ * ρ a : Module.End F V) = 1 := by
            rw [← map_mul, inv_mul_cancel, map_one]
          rwa [show (ρ a⁻¹ : V → V) (ρ a p) = (ρ a⁻¹ * ρ a : Module.End F V) p
            from rfl,
            show (ρ a⁻¹ : V → V) (ρ a q) = (ρ a⁻¹ * ρ a : Module.End F V) q
            from rfl,
            heq, Module.End.one_apply, Module.End.one_apply] at this
        have hf_inj : Function.Injective f := by
          intro p q hpq
          apply Subtype.ext
          have := congr_arg Subtype.val hpq
          simpa [f] using hρa_inj this
        have hf_surj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hf_inj
        obtain ⟨w, hw⟩ := hf_surj ⟨u, hu⟩
        have h_val : ρ a w.val = u := by
          have := congr_arg Subtype.val hw
          simpa [f] using this
        have : ρ a⁻¹ u = w.val := by
          rw [← h_val]
          have heq : (ρ a⁻¹ * ρ a : Module.End F V) = 1 := by
            rw [← map_mul, inv_mul_cancel, map_one]
          change (ρ a⁻¹ * ρ a : Module.End F V) w.val = w.val
          rw [heq, Module.End.one_apply]
        rw [this]; exact w.prop }
  have hStab_top : stab = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    change ∀ u ∈ U, ρ g u ∈ U
    rcases hg with rfl | rfl
    ·
      intro u hu
      induction hu using Submodule.span_induction with
      | mem w hw =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl
        · rw [hxv]
          exact U.add_mem hv_in_U hTxv_in_U
        · rw [hxTxv]; exact hTxv_in_U
      | zero => rw [map_zero]; exact U.zero_mem
      | add a b _ _ iha ihb => rw [map_add]; exact U.add_mem iha ihb
      | smul s a _ iha => rw [map_smul]; exact U.smul_mem s iha
    ·
      intro u hu
      induction hu using Submodule.span_induction with
      | mem w hw =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rcases hw with rfl | rfl
        · rw [hyv]; exact hv_in_U
        · rw [hyTxv]
          exact U.add_mem hTxv_in_U (U.smul_mem μ hv_in_U)
      | zero => rw [map_zero]; exact U.zero_mem
      | add a b _ _ iha ihb => rw [map_add]; exact U.add_mem iha ihb
      | smul s a _ iha => rw [map_smul]; exact U.smul_mem s iha
  have hU_G_inv : ∀ g : G, ∀ u ∈ U, ρ g u ∈ U := fun g => by
    have : g ∈ stab := by rw [hStab_top]; trivial
    exact this
  have hU_ne_bot : U ≠ ⊥ := by
    intro h
    apply hu_1_ne
    have : v ∈ (⊥ : Submodule F V) := h ▸ hv_in_U
    exact (Submodule.mem_bot _).mp this
  have hU_top : U = ⊤ := (hirr U hU_G_inv).resolve_left hU_ne_bot
  have h_lin_ind : LinearIndependent F ![v, Tx v] := by
    rw [LinearIndependent.pair_iff' hu_1_ne]
    intro a heq
    have hav_V2 : a • v ∈ V_2 := V_2.smul_mem a v_sub.prop
    have hTxv_V2 : Tx v ∈ V_2 := heq ▸ hav_V2
    have : Tx v ∈ V_1 ⊓ V_2 := Submodule.mem_inf.mpr ⟨hu_2_V1, hTxv_V2⟩
    rw [hV12_inter_bot] at this
    exact hu_2_ne ((Submodule.mem_bot _).mp this)
  have h_setrange : Set.range ![v, Tx v] = ({v, Tx v} : Set V) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ rfl
    · rintro h
      rcases h with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hSpan_top : Submodule.span F (Set.range ![v, Tx v]) = ⊤ := by
    rw [h_setrange]; exact hU_top
  let B : Module.Basis (Fin 2) F V := Basis.mk h_lin_ind hSpan_top.ge
  rw [Module.finrank_eq_card_basis B]
  simp
end DimReduction
section
theorem thmA2new {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [CharP F p] {V : Type*}
    [AddCommGroup V] [Module F V] [Module.Finite F V] {G : Type*} [Group G]
    [Finite G] [Group.IsSolvable G] [IsAlgClosed F] [Nontrivial V]
    (_hp_odd : p ≠ 2)
    (ρ : Representation F G V) (hfaithful : Function.Injective ρ)
    (hirr : ∀ U : Submodule F V,
      (∀ g : G, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = ⊤)
    (x y : G) (hgen : Subgroup.closure ({x, y} : Set G) = ⊤)
    (hx : ((ρ x : Module.End F V) - 1) ^ 2 = 0) (hxne : ρ x ≠ 1)
    (hy : ((ρ y : Module.End F V) - 1) ^ 2 = 0) (hyne : ρ y ≠ 1) :
    ¬ Odd (Nat.card G) := by
  intro hodd
  refine no_two_dim hodd (zq10 ρ hfaithful hirr
      x y hgen hx hxne hy hyne) ρ hfaithful hirr fun g => ?_
  let f : G →* F := LinearMap.det.comp ρ
  have hle : Subgroup.closure ({x, y} : Set G) ≤ f.ker := by
    rw [Subgroup.closure_le]
    rintro z (rfl | rfl)
    · exact det_one_of_sq (p := p) _ hx
    · exact det_one_of_sq (p := p) _ hy
  exact hle (hgen ▸ Subgroup.mem_top g)
end
section PStability
omit [Module.Finite F V] in
lemma zr127
    (ρ : Representation F G V) (x g : G) :
    (ρ (g * x * g⁻¹) : Module.End F V) - 1
      = ρ g * ((ρ x : Module.End F V) - 1) * ρ g⁻¹ := by
  have hgg : (ρ g : Module.End F V) * ρ g⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [map_mul, map_mul, mul_sub, sub_mul, mul_one, hgg]
omit [Module.Finite F V] in
lemma zr103
    (ρ : Representation F G V) (x g : G)
    (hxsq : ((ρ x : Module.End F V) - 1) ^ 2 = 0) :
    ((ρ (g * x * g⁻¹) : Module.End F V) - 1) ^ 2 = 0 := by
  have hgg' : (ρ g⁻¹ : Module.End F V) * ρ g = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [zr127 ρ x g]
  calc (ρ g * ((ρ x : Module.End F V) - 1) * ρ g⁻¹) ^ 2
      = ρ g * ((ρ x : Module.End F V) - 1) * ρ g⁻¹
          * (ρ g * ((ρ x : Module.End F V) - 1) * ρ g⁻¹) := by rw [sq]
    _ = ρ g * ((ρ x : Module.End F V) - 1) * (ρ g⁻¹ * ρ g)
          * ((ρ x : Module.End F V) - 1) * ρ g⁻¹ := by
            simp only [mul_assoc]
    _ = ρ g * ((ρ x : Module.End F V) - 1) * 1
          * ((ρ x : Module.End F V) - 1) * ρ g⁻¹ := by rw [hgg']
    _ = ρ g * (((ρ x : Module.End F V) - 1)
          * ((ρ x : Module.End F V) - 1)) * ρ g⁻¹ := by
            simp only [mul_one, mul_assoc]
    _ = ρ g * ((ρ x : Module.End F V) - 1) ^ 2 * ρ g⁻¹ := by rw [← sq]
    _ = ρ g * 0 * ρ g⁻¹ := by rw [hxsq]
    _ = 0 := by rw [mul_zero, zero_mul]
omit [Module.Finite F V] in
lemma zr133
    (ρ : Representation F G V) (x g : G) (hxne : ρ x ≠ 1) :
    ρ (g * x * g⁻¹) ≠ 1 := by
  intro h
  apply hxne
  have hgg : (ρ g : Module.End F V) * ρ g⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  have hg'g : (ρ g⁻¹ : Module.End F V) * ρ g = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  have h1 : (ρ g : Module.End F V) * ρ x * ρ g⁻¹ = 1 := by
    rw [← map_mul, ← map_mul]; exact h
  have : (ρ x : Module.End F V)
       = ρ g⁻¹ * (ρ g * ρ x * ρ g⁻¹) * ρ g := by
    calc (ρ x : Module.End F V)
        = 1 * ρ x * 1 := by rw [one_mul, mul_one]
      _ = (ρ g⁻¹ * ρ g) * ρ x * (ρ g⁻¹ * ρ g) := by rw [hg'g]
      _ = ρ g⁻¹ * (ρ g * ρ x * ρ g⁻¹) * ρ g := by
            simp only [mul_assoc]
  rw [this, h1, mul_one, hg'g]
lemma zi169 [Finite G]
    (x g : G) (hxp : IsPGroup p (Subgroup.zpowers x)) :
    IsPGroup p (Subgroup.zpowers (g * x * g⁻¹)) := by
  have hp_prime : p.Prime := Fact.out
  have hsemi : SemiconjBy g x (g * x * g⁻¹) := by
    unfold SemiconjBy
    group
  have horder : orderOf x = orderOf (g * x * g⁻¹) := hsemi.orderOf_eq g
  rw [IsPGroup.iff_card] at hxp ⊢
  rw [Nat.card_zpowers, ← horder, ← Nat.card_zpowers]
  exact hxp
def IsPStable (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ ⦃F : Type*⦄ [Field F] [CharP F p] [IsAlgClosed F]
    ⦃V : Type*⦄ [AddCommGroup V] [Module F V] [Module.Finite F V] [Nontrivial V]
    (ρ : Representation F G V), Function.Injective ρ →
    ∀ x : G, IsPGroup p (Subgroup.zpowers x) →
      ((ρ x : Module.End F V) - 1) ^ 2 = 0 → ρ x = 1
theorem thmA3 [Finite G] [Group.IsSolvable G] (_hp_odd : p ≠ 2)
    (h_Op_trivial : OddOrder.Isaacs.Ch01.opCore p G = ⊥)
    (h_not_pstable : ¬ IsPStable p G) :
    ¬ Odd (Nat.card G) := by
  intro hodd
  unfold IsPStable at h_not_pstable
  push Not at h_not_pstable
  obtain ⟨F, _, _, _, V, _, _, _, _, ρ, hfaithful, x, hxp, hxsq, hxne⟩ :=
    h_not_pstable
  have hx_ne_one : x ≠ 1 := by
    intro h; apply hxne; rw [h, map_one]
  have hx_not_in_Op : x ∉ OddOrder.Isaacs.Ch01.opCore p G := by
    rw [h_Op_trivial]
    intro h
    exact hx_ne_one (Subgroup.mem_bot.mp h)
  have h_exists_g : ∃ g : G,
      ¬ IsPGroup p ↥(Subgroup.closure ({x, g * x * g⁻¹} : Set G)) := by
    by_contra h_all
    push Not at h_all
    exact hx_ne_one (ze189 h_Op_trivial x h_all)
  obtain ⟨g, h_pair_not_pgroup⟩ := h_exists_g
  set y : G := g * x * g⁻¹ with hy_def
  have hysq : ((ρ y : Module.End F V) - 1) ^ 2 = 0 :=
    zr103 ρ x g hxsq
  have hyne : ρ y ≠ 1 := zr133 ρ x g hxne
  have hyp : IsPGroup p (Subgroup.zpowers y) := zi169 x g hxp
  set H : Subgroup G := Subgroup.closure ({x, y} : Set G) with hH_def
  have hH_not_pgroup : ¬ IsPGroup p H := h_pair_not_pgroup
  have hxH : x ∈ H := Subgroup.subset_closure (by simp)
  have hyH : y ∈ H := Subgroup.subset_closure (by simp)
  have h_two_dvd : 2 ∣ Nat.card G := by
    let ρ_H : Representation F ↥H V := ρ.comp H.subtype
    have hρH_faithful : Function.Injective ρ_H :=
      fun a b hab => Subtype.ext (hfaithful hab)
    have hwf_LT : WellFoundedLT (Subrepresentation ρ_H) := by
      apply StrictMono.wellFoundedLT (f := Subrepresentation.toSubmodule)
      intros a b hab
      exact lt_of_le_of_ne hab.le
        (fun h => hab.ne (Subrepresentation.toSubmodule_injective h))
    have hwf_GT : WellFoundedGT (Subrepresentation ρ_H) := by
      apply StrictMono.wellFoundedGT (f := Subrepresentation.toSubmodule)
      intros a b hab
      exact lt_of_le_of_ne hab.le
        (fun h => hab.ne (Subrepresentation.toSubmodule_injective h))
    have : Nonempty (Subrepresentation ρ_H) := ⟨⊥⟩
    obtain ⟨a, h_min, n, h_max, h_cov⟩ :=
      exists_covBy_seq_of_wellFoundedLT_wellFoundedGT (Subrepresentation ρ_H)
    have h_a0_bot : (a 0).toSubmodule = ⊥ := by
      have h_eq : a 0 = ⊥ := h_min.eq_bot
      rw [h_eq]; rfl
    have h_an_top : (a n).toSubmodule = ⊤ := by
      have h_eq : a n = ⊤ := h_max.eq_top
      rw [h_eq]; rfl
    by_cases h_all_triv : ∀ i : ℕ, i < n → ∀ (h : ↥H) (v : V),
        v ∈ (a (i + 1)).toSubmodule → ρ_H h v - v ∈ (a i).toSubmodule
    ·
      exfalso
      have hH_card_pos : 0 < Nat.card ↥H := Nat.card_pos
      have hH_card_ne_zero : Nat.card ↥H ≠ 0 := hH_card_pos.ne'
      have h_not_pow : ¬ ∃ k : ℕ, Nat.card ↥H = p ^ k := by
        intro hc; exact hH_not_pgroup (IsPGroup.iff_card.mpr hc)
      obtain ⟨r, hr_prime, hr_dvd, hr_ne_p⟩ :
          ∃ r : ℕ, r.Prime ∧ r ∣ Nat.card ↥H ∧ r ≠ p := by
        by_contra h_no
        push Not at h_no
        apply h_not_pow
        have hall : ∀ q ∈ (Nat.card ↥H).primeFactorsList, q = p := by
          intro q hq
          rw [Nat.mem_primeFactorsList hH_card_ne_zero] at hq
          exact h_no q hq.1 hq.2
        refine ⟨(Nat.card ↥H).primeFactorsList.length, ?_⟩
        rw [← List.prod_replicate, ← List.eq_replicate_of_mem hall,
          Nat.prod_primeFactorsList hH_card_ne_zero]
      have : Fact r.Prime := ⟨hr_prime⟩
      obtain ⟨q, hq_order⟩ : ∃ q : ↥H, orderOf q = r :=
        exists_prime_orderOf_dvd_card' r hr_dvd
      have hq_ne_one : q ≠ 1 := by
        intro h
        rw [h, orderOf_one] at hq_order
        exact hr_prime.one_lt.ne hq_order
      have hqG_ne_one : (q : G) ≠ 1 := by
        intro h
        exact hq_ne_one (Subtype.ext h)
      let Q : Subgroup ↥H := Subgroup.zpowers q
      let ρ_Q : Representation F ↥Q V := ρ_H.comp Q.subtype
      have hQ_card : Nat.card ↥Q = r := by
        rw [Nat.card_zpowers]; exact hq_order
      have hQ_nezero : NeZero ((Nat.card ↥Q : F)) := by
        constructor
        intro h_zero
        rw [hQ_card] at h_zero
        have hp_dvd_r : p ∣ r := by
          rwa [CharP.cast_eq_zero_iff F p r] at h_zero
        have hp_prime : p.Prime := Fact.out
        rcases hr_prime.eq_one_or_self_of_dvd p hp_dvd_r with h1 | h2
        · exact hp_prime.one_lt.ne' h1
        · exact hr_ne_p h2.symm
      have : Finite ↥Q := inferInstance
      have h_Q_triv : ∀ (g : ↥Q) (v : V), ρ_Q g v = v := by
        apply OddOrder.GroupTheory.RepresentationTheory.zc115
          ρ_Q (s := fun i : Fin (n + 1) => (a (i : ℕ)).toSubmodule)
        ·
          simpa using h_a0_bot
        ·
          have hlast : ((Fin.last n : Fin (n + 1)) : ℕ) = n := by simp
          change (a ((Fin.last n : Fin (n + 1)) : ℕ)).toSubmodule = ⊤
          rw [hlast]; exact h_an_top
        ·
          intro g_q i v hv
          have h_eq : ρ_Q g_q v = ρ_H (g_q : ↥H) v := rfl
          change ρ_Q g_q v - v ∈ (a ((i.castSucc : Fin (n + 1)) : ℕ)).toSubmodule
          rw [h_eq]
          have hcastSucc : ((i.castSucc : Fin (n + 1)) : ℕ) = i.val := by simp
          have hsucc : ((i.succ : Fin (n + 1)) : ℕ) = i.val + 1 := by simp
          rw [hcastSucc]
          have hv' : v ∈ (a (i.val + 1)).toSubmodule := by
            have hv_in : v ∈ (a ((i.succ : Fin (n + 1)) : ℕ)).toSubmodule := hv
            rwa [hsucc] at hv_in
          exact h_all_triv i.val i.isLt (g_q : ↥H) v hv'
      have h_ρq_one : ρ (q : G) = 1 := by
        ext v
        rw [Module.End.one_apply]
        have hself : q ∈ Subgroup.zpowers q := Subgroup.mem_zpowers q
        have h_app := h_Q_triv ⟨q, hself⟩ v
        change ρ (q : G) v = v at h_app
        exact h_app
      have hq_eq_one : (q : G) = 1 := by
        apply hfaithful
        rw [h_ρq_one, map_one]
      exact hqG_ne_one hq_eq_one
    ·
      push Not at h_all_triv
      obtain ⟨i, hi_lt_n, q_witness, v_witness, hv_witness, h_not_triv_witness⟩ :=
        h_all_triv
      let N_i : Subgroup ↥H :=
        { carrier := { h | ∀ v ∈ (a (i + 1)).toSubmodule,
                            ρ_H h v - v ∈ (a i).toSubmodule }
          one_mem' := by
            intro v _
            change ρ_H 1 v - v ∈ (a i).toSubmodule
            simp [map_one, Module.End.one_apply]
          mul_mem' := by
            intro h₁ h₂ hh₁ hh₂ v hv
            change ρ_H (h₁ * h₂) v - v ∈ (a i).toSubmodule
            have h_decomp : ρ_H (h₁ * h₂) v - v
                = ρ_H h₁ (ρ_H h₂ v - v) + (ρ_H h₁ v - v) := by
              rw [map_mul, Module.End.mul_apply, map_sub]
              abel
            rw [h_decomp]
            exact (a i).toSubmodule.add_mem
              ((a i).apply_mem_toSubmodule h₁ (hh₂ v hv)) (hh₁ v hv)
          inv_mem' := by
            intro h hh v hv
            change ρ_H h⁻¹ v - v ∈ (a i).toSubmodule
            have h_apply : ρ_H h⁻¹ (-(ρ_H h v - v)) = ρ_H h⁻¹ v - v := by
              rw [map_neg, map_sub]
              have hh_inv : ρ_H h⁻¹ (ρ_H h v) = v := by
                rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
                  Module.End.one_apply]
              rw [hh_inv]; abel
            rw [← h_apply]
            exact (a i).apply_mem_toSubmodule h⁻¹
              ((a i).toSubmodule.neg_mem (hh v hv)) }
      have h_q_notin_Ni : q_witness ∉ N_i := by
        intro h_in
        exact h_not_triv_witness (h_in v_witness hv_witness)
      have hN_i_normal : N_i.Normal := by
        constructor
        intro n hn g v hv
        change ρ_H (g * n * g⁻¹) v - v ∈ (a i).toSubmodule
        have h_inv_v : ρ_H g (ρ_H g⁻¹ v) = v := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
            Module.End.one_apply]
        have h_compute : ρ_H (g * n * g⁻¹) v - v
            = ρ_H g (ρ_H n (ρ_H g⁻¹ v) - ρ_H g⁻¹ v) := by
          rw [map_sub]
          congr 1
          · rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
          · exact h_inv_v.symm
        rw [h_compute]
        have hgv_in : ρ_H g⁻¹ v ∈ (a (i + 1)).toSubmodule :=
          (a (i + 1)).apply_mem_toSubmodule g⁻¹ hv
        have h_n_act : ρ_H n (ρ_H g⁻¹ v) - ρ_H g⁻¹ v ∈ (a i).toSubmodule :=
          hn (ρ_H g⁻¹ v) hgv_in
        exact (a i).apply_mem_toSubmodule g h_n_act
      let aip1_top : Submodule F V := (a (i + 1)).toSubmodule
      let ai_in_aip1 : Submodule F ↥aip1_top :=
        (a i).toSubmodule.comap aip1_top.subtype
      have h_ai_lt_aip1 : (a i).toSubmodule < aip1_top := by
        have h_lt : a i < a (i + 1) := (h_cov i hi_lt_n).lt
        change (a i).toSubmodule < (a (i + 1)).toSubmodule
        exact lt_of_le_of_ne h_lt.le
          (fun h_eq => h_lt.ne (Subrepresentation.toSubmodule_injective h_eq))
      have h_ai_in_aip1_ne_top : ai_in_aip1 ≠ ⊤ := by
        intro h_eq
        apply h_ai_lt_aip1.ne
        apply le_antisymm h_ai_lt_aip1.le
        intro w hw
        have hw_subt : (⟨w, hw⟩ : ↥aip1_top) ∈ ai_in_aip1 := by rw [h_eq]; trivial
        exact hw_subt
      have hV_quot_nontriv : Nontrivial (↥aip1_top ⧸ ai_in_aip1) := by
        rw [Submodule.Quotient.nontrivial_iff]
        exact h_ai_in_aip1_ne_top
      have hV_quot_finite : Module.Finite F (↥aip1_top ⧸ ai_in_aip1) :=
        Module.Finite.of_surjective ai_in_aip1.mkQ ai_in_aip1.mkQ_surjective
      have h_inv_aip1 : ∀ g : ↥H,
          ai_in_aip1 ≤ ai_in_aip1.comap ((a (i + 1)).toRepresentation g) := by
        intro g w hw
        change ((a (i + 1)).toRepresentation g w).val ∈ (a i).toSubmodule
        change ρ_H g w.val ∈ (a i).toSubmodule
        exact (a i).apply_mem_toSubmodule g hw
      let ρ_quot : Representation F ↥H (↥aip1_top ⧸ ai_in_aip1) :=
        Representation.quotient (a (i + 1)).toRepresentation ai_in_aip1 h_inv_aip1
      have hN_i_triv :
          Representation.IsTrivial (ρ_quot.comp N_i.subtype) := by
        constructor
        intro n
        apply LinearMap.ext
        intro v_q
        refine Quotient.inductionOn' v_q (fun w => ?_)
        change Submodule.Quotient.mk ((a (i + 1)).toRepresentation
                (N_i.subtype n) w) = Submodule.Quotient.mk w
        rw [Submodule.Quotient.eq]
        change ρ_H (N_i.subtype n) w.val - w.val ∈ (a i).toSubmodule
        exact n.property w.val w.property
      have := hN_i_normal
      let ρ_bar : Representation F (↥H ⧸ N_i) (↥aip1_top ⧸ ai_in_aip1) :=
        Representation.ofQuotient ρ_quot N_i
      have hρ_bar_faithful : Function.Injective ρ_bar := by
        rw [injective_iff_map_eq_one]
        intro hbar
        refine Quotient.inductionOn' hbar (fun h => ?_)
        intro hh_eq
        rw [QuotientGroup.eq_one_iff]
        intro v hv
        have h_quot_h_eq : ρ_quot h = 1 := by
          apply LinearMap.ext
          intro v_q
          refine Quotient.inductionOn' v_q (fun w => ?_)
          have h_app : ρ_quot h (Submodule.Quotient.mk w) =
              ρ_bar (QuotientGroup.mk h) (Submodule.Quotient.mk w) :=
            (Representation.ofQuotient_coe_apply ρ_quot N_i h _).symm
          have h_mk_eq : (Submodule.Quotient.mk w : ↥aip1_top ⧸ ai_in_aip1) =
              Quotient.mk'' w := rfl
          rw [← h_mk_eq, h_app]
          have h_eq_qbar : (QuotientGroup.mk h : ↥H ⧸ N_i) = Quotient.mk'' h := rfl
          rw [h_eq_qbar, hh_eq]
        have h_app_v : ρ_quot h (Submodule.Quotient.mk ⟨v, hv⟩)
            = Submodule.Quotient.mk ⟨v, hv⟩ := by
          rw [h_quot_h_eq, Module.End.one_apply]
        change Submodule.Quotient.mk ((a (i + 1)).toRepresentation h ⟨v, hv⟩)
            = Submodule.Quotient.mk ⟨v, hv⟩ at h_app_v
        rw [Submodule.Quotient.eq] at h_app_v
        change ρ_H h v - v ∈ (a i).toSubmodule
        exact h_app_v
      have hρ_bar_irr : ∀ U : Submodule F (↥aip1_top ⧸ ai_in_aip1),
          (∀ g : ↥H ⧸ N_i, ∀ v ∈ U, ρ_bar g v ∈ U) → U = ⊥ ∨ U = ⊤ := by
        intro U hU_inv
        let W : Submodule F ↥aip1_top := Submodule.comap ai_in_aip1.mkQ U
        have hW_ge : ai_in_aip1 ≤ W := Submodule.le_comap_mkQ ai_in_aip1 U
        have hW_inv : ∀ h : ↥H, ∀ w ∈ W, (a (i + 1)).toRepresentation h w ∈ W := by
          intro h w hw_W
          change ai_in_aip1.mkQ ((a (i + 1)).toRepresentation h w) ∈ U
          have h_step : ai_in_aip1.mkQ ((a (i + 1)).toRepresentation h w) =
              ρ_quot h (ai_in_aip1.mkQ w) := rfl
          rw [h_step]
          have hw_U : ai_in_aip1.mkQ w ∈ U := hw_W
          have h_eq : ρ_quot h (ai_in_aip1.mkQ w) =
              ρ_bar (QuotientGroup.mk h) (ai_in_aip1.mkQ w) :=
            (Representation.ofQuotient_coe_apply ρ_quot N_i h _).symm
          rw [h_eq]
          exact hU_inv (QuotientGroup.mk h) (ai_in_aip1.mkQ w) hw_U
        let σ : Subrepresentation ρ_H :=
          { toSubmodule := Submodule.map aip1_top.subtype W
            apply_mem_toSubmodule := by
              intro g v hv
              obtain ⟨⟨w, hw_aip1⟩, hw_W, hval_eq⟩ := hv
              refine ⟨(a (i + 1)).toRepresentation g ⟨w, hw_aip1⟩,
                hW_inv g ⟨w, hw_aip1⟩ hw_W, ?_⟩
              rw [← hval_eq]; rfl }
        have hai_le_σ : a i ≤ σ := by
          intro v hv
          have h_in_aip1 : v ∈ aip1_top := (h_cov i hi_lt_n).le hv
          refine ⟨⟨v, h_in_aip1⟩, ?_, rfl⟩
          change (⟨v, h_in_aip1⟩ : ↥aip1_top) ∈ W
          exact hW_ge hv
        have hσ_le_aip1 : σ ≤ a (i + 1) := by
          intro v hv
          obtain ⟨⟨w, hw_aip1⟩, _, hval_eq⟩ := hv
          rw [← hval_eq]; exact hw_aip1
        have h_covby : a i ⋖ a (i + 1) := h_cov i hi_lt_n
        rcases h_covby.eq_or_eq hai_le_σ hσ_le_aip1 with hσ_eq_ai | hσ_eq_aip1
        ·
          left
          rw [eq_bot_iff]
          intro u hu_U
          obtain ⟨w, rfl⟩ := ai_in_aip1.mkQ_surjective u
          have hw_W : w ∈ W := hu_U
          have hwval_σ : w.val ∈ σ.toSubmodule := ⟨w, hw_W, rfl⟩
          have hσ_eq : σ.toSubmodule = (a i).toSubmodule :=
            congr_arg Subrepresentation.toSubmodule hσ_eq_ai
          rw [hσ_eq] at hwval_σ
          have hw_ai : w ∈ ai_in_aip1 := hwval_σ
          change (ai_in_aip1.mkQ w : ↥aip1_top ⧸ ai_in_aip1) ∈
            (⊥ : Submodule F (↥aip1_top ⧸ ai_in_aip1))
          rw [Submodule.mem_bot, Submodule.mkQ_apply,
            Submodule.Quotient.mk_eq_zero]
          exact hw_ai
        ·
          right
          rw [eq_top_iff]
          intro u _
          obtain ⟨w, rfl⟩ := ai_in_aip1.mkQ_surjective u
          change w ∈ W
          have hwval_aip1 : w.val ∈ aip1_top := w.property
          have hσ_eq : σ.toSubmodule = (a (i + 1)).toSubmodule :=
            congr_arg Subrepresentation.toSubmodule hσ_eq_aip1
          have hwval_σ : w.val ∈ σ.toSubmodule := by
            rw [hσ_eq]; exact hwval_aip1
          obtain ⟨⟨w', hw'_aip1⟩, hw'_W, hval_eq⟩ := hwval_σ
          have h_eq_w : w = ⟨w', hw'_aip1⟩ := Subtype.ext hval_eq.symm
          rw [h_eq_w]; exact hw'_W
      let x_subt : ↥H := ⟨x, hxH⟩
      let y_subt : ↥H := ⟨y, hyH⟩
      let x_bar : ↥H ⧸ N_i := QuotientGroup.mk x_subt
      let y_bar : ↥H ⧸ N_i := QuotientGroup.mk y_subt
      have h_gen_subt : Subgroup.closure ({x_subt, y_subt} : Set ↥H) = ⊤ := by
        apply Subgroup.map_injective H.subtype_injective
        rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, H.range_subtype]
        congr 1
        ext g
        constructor
        · rintro ⟨a, ha_mem, rfl⟩
          rcases ha_mem with rfl | rfl
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ rfl
        · rintro (rfl | rfl)
          · exact ⟨x_subt, Set.mem_insert _ _, rfl⟩
          · exact ⟨y_subt, Set.mem_insert_of_mem _ rfl, rfl⟩
      have h_gen_bar : Subgroup.closure ({x_bar, y_bar} : Set (↥H ⧸ N_i)) = ⊤ := by
        have h_eq : ({x_bar, y_bar} : Set (↥H ⧸ N_i)) =
            (QuotientGroup.mk' N_i) '' ({x_subt, y_subt} : Set ↥H) := by
          ext z
          constructor
          · rintro (rfl | rfl)
            · exact ⟨x_subt, Set.mem_insert _ _, rfl⟩
            · exact ⟨y_subt, Set.mem_insert_of_mem _ rfl, rfl⟩
          · rintro ⟨a, ha_mem, rfl⟩
            rcases ha_mem with rfl | rfl
            · exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ rfl
        rw [h_eq, ← MonoidHom.map_closure, h_gen_subt,
          ← MonoidHom.range_eq_map]
        exact MonoidHom.range_eq_top_of_surjective _
          (QuotientGroup.mk'_surjective N_i)
      have h_lift_sq : ∀ (z_subt : ↥H)
          (hzsq : ((ρ_H z_subt : Module.End F V) - 1) ^ 2 = 0),
          ((ρ_bar (QuotientGroup.mk z_subt) :
              Module.End F (↥aip1_top ⧸ ai_in_aip1)) - 1) ^ 2 = 0 := by
        intro z_subt hzsq
        apply LinearMap.ext
        intro v_q
        refine Quotient.inductionOn' v_q (fun w => ?_)
        have h_step : ∀ (u : ↥aip1_top),
            ((ρ_bar (QuotientGroup.mk z_subt) - 1)
              (Submodule.Quotient.mk u : ↥aip1_top ⧸ ai_in_aip1)) =
            Submodule.Quotient.mk ((a (i + 1)).toRepresentation z_subt u - u) := by
          intro u
          rw [LinearMap.sub_apply, Module.End.one_apply]
          have h_app : ρ_bar (QuotientGroup.mk z_subt) (Submodule.Quotient.mk u) =
              Submodule.Quotient.mk ((a (i + 1)).toRepresentation z_subt u) :=
            Representation.ofQuotient_coe_apply ρ_quot N_i z_subt _
          rw [h_app]; rfl
        set M : Module.End F (↥aip1_top ⧸ ai_in_aip1) :=
          (ρ_bar (QuotientGroup.mk z_subt) - 1) ^ 2 with hM_def
        have h_sq_app : M (Quotient.mk'' w) =
            Submodule.Quotient.mk ((a (i + 1)).toRepresentation z_subt
              ((a (i + 1)).toRepresentation z_subt w - w) -
              ((a (i + 1)).toRepresentation z_subt w - w)) := by
          change M (Submodule.Quotient.mk w) = _
          rw [hM_def, pow_two, Module.End.mul_apply, h_step, h_step]
        rw [h_sq_app]
        have h_inner_zero : (a (i + 1)).toRepresentation z_subt
            ((a (i + 1)).toRepresentation z_subt w - w) -
            ((a (i + 1)).toRepresentation z_subt w - w) = (0 : ↥aip1_top) := by
          apply Subtype.ext
          have h_act : ∀ (u' : ↥aip1_top),
              ((a (i + 1)).toRepresentation z_subt u' : ↥aip1_top).val =
              ρ_H z_subt u'.val := fun _ => rfl
          change ((((a (i + 1)).toRepresentation z_subt
              ((a (i + 1)).toRepresentation z_subt w - w) -
              ((a (i + 1)).toRepresentation z_subt w - w)) : ↥aip1_top).val) =
              (0 : ↥aip1_top).val
          rw [show ((((a (i + 1)).toRepresentation z_subt
                  ((a (i + 1)).toRepresentation z_subt w - w) -
                  ((a (i + 1)).toRepresentation z_subt w - w)) : ↥aip1_top).val) =
              (((a (i + 1)).toRepresentation z_subt
                  ((a (i + 1)).toRepresentation z_subt w - w)) : ↥aip1_top).val -
              (((a (i + 1)).toRepresentation z_subt w - w) : ↥aip1_top).val from rfl]
          rw [show ((((a (i + 1)).toRepresentation z_subt w - w) : ↥aip1_top).val) =
              ((a (i + 1)).toRepresentation z_subt w : ↥aip1_top).val - w.val from rfl]
          rw [h_act ((a (i + 1)).toRepresentation z_subt w - w), h_act w]
          change ρ_H z_subt (ρ_H z_subt w.val - w.val) - (ρ_H z_subt w.val - w.val)
              = (0 : V)
          have h_at_val :
              ρ_H z_subt (ρ_H z_subt w.val - w.val) - (ρ_H z_subt w.val - w.val) = 0 := by
            have h := congr_arg (· w.val) hzsq
            simp only [LinearMap.zero_apply] at h
            rw [pow_two, Module.End.mul_apply,
              LinearMap.sub_apply, LinearMap.sub_apply,
              Module.End.one_apply, Module.End.one_apply] at h
            exact h
          exact h_at_val
        rw [h_inner_zero, Submodule.Quotient.mk_zero]
        rfl
      have hx_bar_sq : ((ρ_bar x_bar : Module.End F _) - 1) ^ 2 = 0 := by
        have h_eq : ρ_H x_subt = ρ x := rfl
        exact h_lift_sq x_subt (by rw [h_eq]; exact hxsq)
      have hy_bar_sq : ((ρ_bar y_bar : Module.End F _) - 1) ^ 2 = 0 := by
        have h_eq : ρ_H y_subt = ρ y := rfl
        exact h_lift_sq y_subt (by rw [h_eq]; exact hysq)
      have h_HN_not_pgroup_via : ∀ (z : G) (z_subt : ↥H) (hz_eq : (z_subt : G) = z)
          (hzp : IsPGroup p (Subgroup.zpowers z)),
          (Subgroup.zpowers (QuotientGroup.mk z_subt : ↥H ⧸ N_i)
            = (⊤ : Subgroup (↥H ⧸ N_i))) → False := by
        intro z z_subt hz_eq hzp h_top_zpow
        have h_HN_pgroup : IsPGroup p (↥H ⧸ N_i) := by
          rw [IsPGroup.iff_card] at hzp
          obtain ⟨n, hn⟩ := hzp
          rw [Nat.card_zpowers] at hn
          have h_ord_z_subt : orderOf z_subt = orderOf z := by
            have h := orderOf_injective H.subtype Subtype.coe_injective z_subt
            simp only [Subgroup.coe_subtype] at h
            rw [hz_eq] at h
            exact h.symm
          have h_pow_mk : (QuotientGroup.mk z_subt : ↥H ⧸ N_i) ^ (p ^ n) = 1 := by
            have h_pow : z_subt ^ (p ^ n) = 1 := by
              rw [← h_ord_z_subt] at hn
              rw [← hn, pow_orderOf_eq_one]
            have h_eq : (QuotientGroup.mk z_subt : ↥H ⧸ N_i) ^ (p ^ n)
                = (QuotientGroup.mk (z_subt ^ (p ^ n)) : ↥H ⧸ N_i) := by
              change ((QuotientGroup.mk' N_i) z_subt) ^ (p ^ n) =
                (QuotientGroup.mk' N_i) (z_subt ^ (p ^ n))
              rw [map_pow]
            rw [h_eq, h_pow]; rfl
          have h_ord_mk_dvd : orderOf (QuotientGroup.mk z_subt : ↥H ⧸ N_i) ∣ p ^ n :=
            orderOf_dvd_of_pow_eq_one h_pow_mk
          obtain ⟨m, _, h_ord_mk⟩ := (Nat.dvd_prime_pow Fact.out).mp h_ord_mk_dvd
          intro g
          have h_g_in : g ∈ Subgroup.zpowers (QuotientGroup.mk z_subt : ↥H ⧸ N_i) := by
            rw [h_top_zpow]; trivial
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h_g_in
          refine ⟨m, ?_⟩
          have h_pow_g : g ^ (p ^ m) = 1 := by
            rw [← hk]
            rw [show ((QuotientGroup.mk z_subt : ↥H ⧸ N_i)^k)^(p^m)
                = ((QuotientGroup.mk z_subt : ↥H ⧸ N_i)^(p^m))^k by group]
            have : (QuotientGroup.mk z_subt : ↥H ⧸ N_i) ^ (p ^ m) = 1 := by
              rw [← h_ord_mk, pow_orderOf_eq_one]
            rw [this, one_zpow]
          exact h_pow_g
        have hHN_finite : Finite (↥H ⧸ N_i) := inferInstance
        have h_VQ_top_ne_bot : (⊤ : Submodule F (↥aip1_top ⧸ ai_in_aip1)) ≠ ⊥ := by
          intro h_bot
          obtain ⟨v, hv⟩ := exists_ne (0 : ↥aip1_top ⧸ ai_in_aip1)
          apply hv
          have : v ∈ (⊥ : Submodule F (↥aip1_top ⧸ ai_in_aip1)) := h_bot ▸ Submodule.mem_top
          exact (Submodule.mem_bot _).mp this
        have h_inv_ne_bot : ρ_bar.invariants ≠ ⊥ :=
          h_HN_pgroup.invariants_ne_bot ρ_bar h_VQ_top_ne_bot
        have h_inv_subm_inv : ∀ g : ↥H ⧸ N_i, ∀ v ∈ ρ_bar.invariants,
            ρ_bar g v ∈ ρ_bar.invariants := by
          intro g v hv
          rw [Representation.mem_invariants] at hv ⊢
          intro h
          calc ρ_bar h (ρ_bar g v) = (ρ_bar h * ρ_bar g) v := by
                rw [Module.End.mul_apply]
            _ = ρ_bar (h * g) v := by rw [← map_mul]
            _ = ρ_bar g (ρ_bar (g⁻¹ * h * g) v) := by
                rw [show h * g = g * (g⁻¹ * h * g) by group, map_mul, Module.End.mul_apply]
            _ = ρ_bar g v := by rw [hv (g⁻¹ * h * g)]
        rcases hρ_bar_irr ρ_bar.invariants h_inv_subm_inv with h_bot | h_top
        · exact h_inv_ne_bot h_bot
        ·
          have h_triv : ∀ g : ↥H ⧸ N_i, ρ_bar g = 1 := by
            intro g
            apply LinearMap.ext
            intro v
            have hv_inv : v ∈ ρ_bar.invariants := by rw [h_top]; exact Submodule.mem_top
            have := (Representation.mem_invariants ρ_bar v).mp hv_inv g
            rw [Module.End.one_apply]
            exact this
          have h_HN_trivial : ∀ g : ↥H ⧸ N_i, g = 1 := by
            intro g
            apply hρ_bar_faithful
            rw [h_triv g, map_one]
          have h_q_bar_ne_one : (QuotientGroup.mk q_witness : ↥H ⧸ N_i) ≠ 1 := by
            intro h_eq; apply h_q_notin_Ni
            exact (QuotientGroup.eq_one_iff _).mp h_eq
          exact h_q_bar_ne_one (h_HN_trivial _)
      have hx_bar_ne : ρ_bar x_bar ≠ 1 := by
        intro h_eq
        have hx_bar_one : x_bar = 1 := hρ_bar_faithful (h_eq.trans (map_one ρ_bar).symm)
        have h_zpow_y : Subgroup.zpowers y_bar = (⊤ : Subgroup (↥H ⧸ N_i)) := by
          apply le_antisymm le_top
          rw [← h_gen_bar]
          rw [Subgroup.closure_le]
          intro z hz
          rcases hz with hz | hz
          · subst hz; rw [hx_bar_one]; exact one_mem _
          · subst hz; exact Subgroup.mem_zpowers _
        exact h_HN_not_pgroup_via y y_subt rfl hyp h_zpow_y
      have hy_bar_ne : ρ_bar y_bar ≠ 1 := by
        intro h_eq
        have hy_bar_one : y_bar = 1 := hρ_bar_faithful (h_eq.trans (map_one ρ_bar).symm)
        have h_zpow_x : Subgroup.zpowers x_bar = (⊤ : Subgroup (↥H ⧸ N_i)) := by
          apply le_antisymm le_top
          rw [← h_gen_bar]
          rw [Subgroup.closure_le]
          intro z hz
          rcases hz with hz | hz
          · subst hz; exact Subgroup.mem_zpowers _
          · subst hz; rw [hy_bar_one]; exact one_mem _
        exact h_HN_not_pgroup_via x x_subt rfl hxp h_zpow_x
      have : Finite (↥H ⧸ N_i) := inferInstance
      have h_HN_even : ¬ Odd (Nat.card (↥H ⧸ N_i)) :=
        thmA2new _hp_odd ρ_bar hρ_bar_faithful hρ_bar_irr x_bar y_bar h_gen_bar
          hx_bar_sq hx_bar_ne hy_bar_sq hy_bar_ne
      have h_2_dvd_HN : 2 ∣ Nat.card (↥H ⧸ N_i) := by
        rcases Nat.even_or_odd (Nat.card (↥H ⧸ N_i)) with h_even | h_odd
        · exact h_even.two_dvd
        · exact absurd h_odd h_HN_even
      have h_HN_dvd_H : Nat.card (↥H ⧸ N_i) ∣ Nat.card ↥H := by
        rw [← Subgroup.index_eq_card]
        exact ⟨Nat.card N_i, N_i.index_mul_card.symm⟩
      have h_H_dvd_G : Nat.card ↥H ∣ Nat.card G := H.card_subgroup_dvd_card
      exact h_2_dvd_HN.trans (h_HN_dvd_H.trans h_H_dvd_G)
  exact hodd.not_two_dvd_nat h_two_dvd
end PStability
end OddOrder.BG.AppA
end
section
namespace Subgroup
variable {G : Type*} [Group G]
instance instFiniteSubgroupOfFinite [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
end Subgroup
end
section
namespace OddOrder.BG.AppA
open Representation Module Function LinearMap Submodule
universe uF uG uV
variable {p : ℕ} [Fact p.Prime]
variable {F : Type uF} [Field F] [CharP F p]
variable {V : Type uV} [AddCommGroup V] [Module F V] [Module.Finite F V]
variable {G : Type uG} [Group G]
section PStability
theorem thmA4a [Finite G] [Group.IsSolvable G] (hp_odd : p ≠ 2) (hodd : Odd (Nat.card G))
    (h_Op_trivial : OddOrder.Isaacs.Ch01.opCore p G = ⊥) :
    IsPStable p G := by
  by_contra h_not
  exact thmA3 hp_odd h_Op_trivial h_not hodd
open scoped commutatorElement in
open OddOrder.GroupTheory OddOrder.Isaacs.Ch03 OddOrder.BG.Ch1.S01 in
omit [Fact (Nat.Prime p)] in
private theorem zc44
    {M : Type*} [Group M] [Finite M]
    {K : Subgroup M} [K.Normal] (_hK : IsPGroup p K)
    {D : Subgroup M} (hcop : (Nat.card ↥D).Coprime (Nat.card ↥K))
    (hsolv : Group.IsSolvable ↥D ∨ Group.IsSolvable ↥K)
    (hstab : ∀ i, ⁅chiefSeriesInside K i, D⁆ ≤ chiefSeriesInside K (i + 1)) :
    D ≤ Subgroup.centralizer (K : Set M) := by
  classical
  obtain ⟨N, hN⟩ := zc86 K
  set ψ : ↥D →* MulAut ↥K := (MulAut.conjNormal (H := K)).comp D.subtype with hψ
  set s : ℕ → Subgroup ↥K := fun i => (chiefSeriesInside K i).subgroupOf K with hs
  have hψcoe : ∀ (a : ↥D) (g : ↥K), ((ψ a) g : M) = (a : M) * (g : M) * (a : M)⁻¹ := by
    intro a g; rw [hψ]; simp [MulAut.conjNormal_apply]
  have htrivψ : ∀ a : ↥D, ψ a = 1 := by
    refine zc79 ψ hcop hsolv s ?_ ?_ (n := N) ?_ ?_ ?_ ?_
    ·
      intro i j hij
      exact Subgroup.comap_mono (zc131 K hij)
    ·
      simp [hs, zc162, Subgroup.subgroupOf_self]
    ·
      simp [hs, hN, Subgroup.bot_subgroupOf]
    ·
      intro i
      exact (inferInstance : (chiefSeriesInside K i).Normal).subgroupOf K
    ·
      intro i
      rw [zi140]
      intro a g hg
      rw [hs, Subgroup.mem_subgroupOf] at hg ⊢
      rw [hψcoe]
      exact (chiefSeriesInside_instNormal K i).conj_mem _ hg _
    ·
      intro i a x hx
      rw [hs, Subgroup.mem_subgroupOf] at hx
      refine ⟨x⁻¹ * ψ a x, ?_, by group⟩
      rw [hs, Subgroup.mem_subgroupOf]
      have hcoe : ((x⁻¹ * ψ a x : ↥K) : M) = ⁅(x : M)⁻¹, (a : M)⁆ := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, hψcoe, commutatorElement_def]; group
      rw [hcoe]
      exact hstab i (Subgroup.commutator_mem_commutator
        (Subgroup.inv_mem _ hx) (SetLike.coe_mem a))
  intro x hx
  rw [Subgroup.mem_centralizer_iff]
  intro k hk
  have h1 := DFunLike.congr_fun (htrivψ ⟨x, hx⟩) ⟨k, hk⟩
  have h2 : (x : M) * k * x⁻¹ = k := by
    have := congrArg (Subtype.val) h1
    rwa [hψcoe] at this
  have h3 : x * k = k * x := by
    have := congrArg (· * x) h2
    simpa [mul_assoc] using this
  exact h3.symm
open OddOrder.GroupTheory OddOrder.BG.Ch1.S02 OddOrder.RepresentationTheory in
open scoped commutatorElement IsMulCommutative in
private theorem zs193
    {M : Type*} [Group M] [Finite M] [Group.IsSolvable M]
    (hp_odd : p ≠ 2) (hodd : Odd (Nat.card M))
    {K : Subgroup M} [K.Normal] (hK : IsPGroup p K)
    {A : Subgroup M} (hA_p : IsPGroup p A)
    (hKAA : ⁅⁅K, A⁆, A⁆ = (⊥ : Subgroup M)) (i : ℕ) :
    ⁅chiefSeriesInside K i, A⁆ ≤ chiefSeriesInside K (i + 1) := by
  classical
  rcases eq_or_ne (chiefSeriesInside K i) ⊥ with hU0 | hU0
  · rw [hU0, Subgroup.commutator_bot_left]; exact bot_le
  have hchief : IsChiefFactor (chiefSeriesInside K i) (chiefSeriesInside K (i + 1)) :=
    zi85 hU0
  set U : Subgroup M := chiefSeriesInside K i with hUdef
  set V : Subgroup M := chiefSeriesInside K (i + 1) with hVdef
  have hVn : V.Normal := hchief.normal_bot
  have hUn : U.Normal := hchief.normal_top
  suffices hAC : A ≤ zc161 U V from
    zc161.zc191 hAC
  set W : Subgroup (M ⧸ V) := U.map (QuotientGroup.mk' V) with hWdef
  have hWn : W.Normal := hUn.map _ (QuotientGroup.mk'_surjective V)
  have hMin : OddOrder.Isaacs.Ch02.IsMinimalNormal W := hchief.zi112
  have hW_ne_bot : W ≠ ⊥ := hMin.2.1
  obtain ⟨q, hq_prime, hElem⟩ :=
    OddOrder.Isaacs.Ch03.zm14 hMin
  have hq_eq_p : q = p := by
    have hUp : IsPGroup p ↥U := by
      rw [hUdef]; exact hK.to_le (zc185 K i)
    have hWp : IsPGroup p ↥W := by
      rw [hWdef]; exact hUp.map (QuotientGroup.mk' V)
    have hElemG : OddOrder.GroupTheory.IsElementaryAbelian q ↥W := hElem
    have : Fact q.Prime := ⟨hq_prime⟩
    have hp_prime : p.Prime := Fact.out
    have : Nontrivial ↥W := (Subgroup.nontrivial_iff_ne_bot W).mpr hW_ne_bot
    obtain ⟨x, hx⟩ := exists_ne (1 : ↥W)
    obtain ⟨ka, hka⟩ := IsPGroup.iff_orderOf.mp hElemG.isPGroup x
    obtain ⟨kb, hkb⟩ := IsPGroup.iff_orderOf.mp hWp x
    have hox : orderOf x ≠ 1 := fun h => hx (orderOf_eq_one_iff.mp h)
    have hka0 : ka ≠ 0 := fun h => hox (by rw [hka, h, pow_zero])
    have hqd : q ∣ orderOf x := hka ▸ dvd_pow_self q hka0
    rw [hkb] at hqd
    exact (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp (hq_prime.dvd_of_dvd_pow hqd)
  rw [hq_eq_p] at hElem
  have hElemT : OddOrder.GroupTheory.IsElementaryAbelian p ↥W := hElem
  have hWcomm : IsMulCommutative ↥W :=
    ⟨⟨fun a b => hElemT.comm a b⟩⟩
  have hpsmul : ∀ x : Additive ↥W, (p : ℕ) • x = 0 := by
    intro x
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    exact hElemT.pow_eq_one x.toMul
  have hWmod : Module (ZMod p) (Additive ↥W) := AddCommGroup.zmodModule hpsmul
  have hWnt : Nontrivial ↥W := (Subgroup.nontrivial_iff_ne_bot W).mpr hW_ne_bot
  have : Finite ↥W := inferInstance
  set ρ : Representation (ZMod p) M (Additive ↥W) :=
    (OddOrder.BG.Ch1_Preliminary.mulAutToEnd ↥W p).comp
      ((MulAut.conjNormal (H := W)).comp (QuotientGroup.mk' V)) with hρdef
  have hρ_apply : ∀ (g : M) (x : Additive ↥W),
      ρ g x = Additive.ofMul (MulAut.conjNormal (H := W) (QuotientGroup.mk' V g)
        (Additive.toMul x)) := by
    intro g x; rfl
  have hker : ∀ g : M, ρ g = 1 ↔ g ∈ zc161 U V := by
    intro g
    rw [zc161.mem_iff, Subgroup.mem_centralizer_iff]
    constructor
    · intro hg w hw
      have hx := DFunLike.congr_fun hg (Additive.ofMul (⟨w, hw⟩ : ↥W))
      rw [hρ_apply, Module.End.one_apply] at hx
      have hcoe := congrArg (Subtype.val) (Additive.ofMul.injective hx)
      rw [MulAut.conjNormal_apply] at hcoe
      exact (mul_inv_eq_iff_eq_mul.mp hcoe).symm
    · intro hg
      ext x
      have h : MulAut.conjNormal (H := W) (QuotientGroup.mk' V g) (Additive.toMul x)
          = Additive.toMul x := by
        apply Subtype.ext
        rw [MulAut.conjNormal_apply]
        have hcomm := hg ((Additive.toMul x : ↥W) : M ⧸ V) (Additive.toMul x).2
        exact mul_inv_eq_iff_eq_mul.mpr hcomm.symm
      simp only [hρ_apply, Module.End.one_apply, h, ofMul_toMul]
  set C : Subgroup M := zc161 U V with hCdef
  have hCn : C.Normal := zc161.normal
  have hC_le_ker : C ≤ (ρ : M →* _).ker := fun g hg => (hker g).mpr hg
  set ρbar : Representation (ZMod p) (M ⧸ C) (Additive ↥W) :=
    QuotientGroup.lift C ρ hC_le_ker with hρbardef
  have hρbar_mk : ∀ g : M, ρbar (QuotientGroup.mk' C g) = ρ g := fun g => rfl
  have hρbar_faithful : Function.Injective ρbar := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective C x
    rw [hρbar_mk] at hx
    exact (QuotientGroup.eq_one_iff g).mpr ((hker g).mp hx)
  have hOp : OddOrder.Isaacs.Ch01.opCore p (M ⧸ C) = ⊥ := by
    set Q : Subgroup (M ⧸ C) := OddOrder.Isaacs.Ch01.opCore p (M ⧸ C) with hQdef
    have hQp : IsPGroup p ↥Q := OddOrder.Isaacs.Ch01.opCore_isPGroup p (M ⧸ C)
    have hQn : Q.Normal := OddOrder.Isaacs.Ch01.opCore.normal p (M ⧸ C)
    set σ : Representation (ZMod p) ↥Q (Additive ↥W) := ρbar.comp Q.subtype with hσdef
    have hσ_apply : ∀ (q : ↥Q) (z : Additive ↥W), σ q z = ρbar (Q.subtype q) z :=
      fun _ _ => rfl
    have hWtop_ne : (⊤ : Submodule (ZMod p) (Additive ↥W)) ≠ ⊥ := by
      obtain ⟨w, hw⟩ := exists_ne (1 : ↥W)
      rw [Submodule.ne_bot_iff]
      refine ⟨Additive.ofMul w, Submodule.mem_top, fun h => hw ?_⟩
      rwa [← ofMul_one, Equiv.apply_eq_iff_eq] at h
    have hinv_ne : σ.invariants ≠ ⊥ := hQp.invariants_ne_bot σ hWtop_ne
    let Wfix : Subgroup ↥W :=
      { carrier := {w : ↥W | ∀ q : ↥Q, σ q (Additive.ofMul w) = Additive.ofMul w}
        one_mem' := fun q => by rw [ofMul_one, map_zero]
        mul_mem' := fun {w w'} hw hw' q => by rw [ofMul_mul, map_add, hw q, hw' q]
        inv_mem' := fun {w} hw q => by rw [ofMul_inv, map_neg, hw q] }
    have hmem_Wfix : ∀ w : ↥W,
        w ∈ Wfix ↔ ∀ q : ↥Q, σ q (Additive.ofMul w) = Additive.ofMul w := fun _ => Iff.rfl
    set N : Subgroup (M ⧸ V) := Wfix.map W.subtype with hNdef
    have hNle : N ≤ W := by rw [hNdef]; rintro _ ⟨w, _, rfl⟩; exact w.2
    have hN_ne : N ≠ ⊥ := by
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinv_ne
      have hfix : Additive.toMul v ∈ Wfix :=
        (hmem_Wfix _).mpr fun q => by
          rw [ofMul_toMul]; exact (Representation.mem_invariants σ v).mp hv_mem q
      have hmemN : ((Additive.toMul v : ↥W) : M ⧸ V) ∈ N := by
        rw [hNdef]; exact ⟨Additive.toMul v, hfix, rfl⟩
      intro hbot
      rw [hbot, Subgroup.mem_bot] at hmemN
      have hone : Additive.toMul v = 1 := by
        have hcoe : ((Additive.toMul v : ↥W) : M ⧸ V) = ((1 : ↥W) : M ⧸ V) := by
          rw [Subgroup.coe_one]; exact hmemN
        exact Subtype.coe_inj.mp hcoe
      exact hv_ne (by rw [← ofMul_toMul v, hone, ofMul_one])
    have hNnorm : N.Normal := by
      rw [hNdef]
      refine ⟨?_⟩
      rintro _ ⟨w, hw, rfl⟩ gbar
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective V gbar
      have hconjW :
          (QuotientGroup.mk' V g) * (W.subtype w) * (QuotientGroup.mk' V g)⁻¹ ∈ W :=
        hWn.conj_mem _ w.2 _
      refine ⟨⟨_, hconjW⟩, (hmem_Wfix _).mpr fun q => ?_, rfl⟩
      have heq : (⟨_, hconjW⟩ : ↥W) = MulAut.conjNormal (QuotientGroup.mk' V g) w := by
        apply Subtype.ext
        simp only [MulAut.conjNormal_apply, Subgroup.coe_subtype]
      rw [heq]
      have hρg : ρ g (Additive.ofMul w)
          = Additive.ofMul (MulAut.conjNormal (QuotientGroup.mk' V g) w) := by
        rw [hρ_apply, toMul_ofMul]
      rw [hσ_apply, ← hρg, ← hρbar_mk g, ← Module.End.mul_apply, ← map_mul]
      have hq' : (QuotientGroup.mk' C g)⁻¹ * Q.subtype q * QuotientGroup.mk' C g ∈ Q := by
        simpa using hQn.conj_mem (Q.subtype q) q.2 ((QuotientGroup.mk' C g)⁻¹)
      have hfixq' :
          ρbar ((QuotientGroup.mk' C g)⁻¹ * Q.subtype q * QuotientGroup.mk' C g)
              (Additive.ofMul w) = Additive.ofMul w := by
        have h2 := (hmem_Wfix w).mp hw ⟨_, hq'⟩
        rwa [hσ_apply] at h2
      have hconj_eq : Q.subtype q * QuotientGroup.mk' C g
          = QuotientGroup.mk' C g * ((QuotientGroup.mk' C g)⁻¹ * Q.subtype q
              * QuotientGroup.mk' C g) := by group
      rw [hconj_eq, map_mul, Module.End.mul_apply, hfixq']
    have hNW : N = W := (hMin.2.2 N hNnorm hNle).resolve_left hN_ne
    have hWfix_top : ∀ w : ↥W, w ∈ Wfix := by
      intro w
      have hwN : ((w : ↥W) : M ⧸ V) ∈ N := by rw [hNW]; exact w.2
      rw [hNdef] at hwN
      obtain ⟨w', hw', hw'eq⟩ := hwN
      rwa [← Subtype.coe_inj.mp hw'eq]
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have hρx : ρbar x = 1 := by
      have hone : ρbar (Q.subtype ⟨x, hx⟩) = 1 := by
        refine LinearMap.ext fun z => ?_
        rw [Module.End.one_apply, ← hσ_apply, ← ofMul_toMul z]
        exact (hmem_Wfix _).mp (hWfix_top (Additive.toMul z)) ⟨x, hx⟩
      exact hone
    exact hρbar_faithful (by rw [hρx, map_one])
  have hodd_bar : Odd (Nat.card (M ⧸ C)) :=
    hodd.of_dvd_nat (Subgroup.card_quotient_dvd_card C)
  have hpstable : IsPStable p (M ⧸ C) := thmA4a hp_odd hodd_bar hOp
  intro a ha
  set abar : M ⧸ C := QuotientGroup.mk' C a with habardef
  have habar_p : IsPGroup p (Subgroup.zpowers abar) := by
    have hmem : abar ∈ A.map (QuotientGroup.mk' C) := by
      rw [habardef]; exact Subgroup.mem_map_of_mem _ ha
    exact (hA_p.map (QuotientGroup.mk' C)).to_le (Subgroup.zpowers_le.mpr hmem)
  have hquadZ : ((ρbar abar : Module.End (ZMod p) (Additive ↥W)) - 1) ^ 2 = 0 := by
    have hρbar_eq : ρbar abar = ρ a := by rw [habardef]; exact hρbar_mk a
    have hsub : ∀ y : Additive ↥W,
        (ρ a - (1 : Module.End (ZMod p) (Additive ↥W))) y
          = Additive.ofMul (MulAut.conjNormal (QuotientGroup.mk' V a) (Additive.toMul y)
              * (Additive.toMul y)⁻¹) := by
      intro y
      rw [LinearMap.sub_apply, Module.End.one_apply, hρ_apply, ofMul_mul, ofMul_inv,
        ofMul_toMul, sub_eq_add_neg]
    have hcomm_coe : ∀ s : ↥W,
        ((MulAut.conjNormal (QuotientGroup.mk' V a) s * s⁻¹ : ↥W) : M ⧸ V)
          = ⁅(QuotientGroup.mk' V a), (s : M ⧸ V)⁆ := by
      intro s
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply,
        commutatorElement_def]
    rw [hρbar_eq]
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.zero_apply, pow_two, Module.End.mul_apply, hsub x, hsub, toMul_ofMul,
      ← ofMul_one]
    refine congrArg Additive.ofMul ?_
    obtain ⟨u, hu, hux⟩ := Subgroup.mem_map.mp
      (show ((Additive.toMul x : ↥W) : M ⧸ V) ∈ U.map (QuotientGroup.mk' V) by
        rw [← hWdef]; exact (Additive.toMul x).2)
    apply Subtype.ext
    rw [Subgroup.coe_one,
      hcomm_coe (MulAut.conjNormal (QuotientGroup.mk' V a) (Additive.toMul x)
        * (Additive.toMul x)⁻¹),
      hcomm_coe (Additive.toMul x), ← hux, ← map_commutatorElement (QuotientGroup.mk' V),
      ← map_commutatorElement (QuotientGroup.mk' V)]
    have huK : u ∈ K := zc185 K i (hUdef ▸ hu)
    have hc1 : ⁅a, u⁆ ∈ ⁅K, A⁆ := by
      rw [Subgroup.commutator_comm]; exact Subgroup.commutator_mem_commutator ha huK
    have hc2 : ⁅a, ⁅a, u⁆⁆ ∈ ⁅⁅K, A⁆, A⁆ := by
      rw [Subgroup.commutator_comm ⁅K, A⁆ A]
      exact Subgroup.commutator_mem_commutator ha hc1
    rw [hKAA] at hc2
    rw [Subgroup.mem_bot.mp hc2, map_one]
  set Kalg := AlgebraicClosure (ZMod p)
  have : CharP Kalg p := inferInstance
  have hρ'_faithful : Function.Injective (zb149 Kalg ρbar) :=
    zb75 Kalg ρbar hρbar_faithful
  have hquad' :
      ((zb149 Kalg ρbar abar :
          Module.End Kalg (TensorProduct (ZMod p) Kalg (Additive ↥W))) - 1) ^ 2 = 0 := by
    have happ : (zb149 Kalg ρbar abar :
        Module.End Kalg (TensorProduct (ZMod p) Kalg (Additive ↥W)))
        = Module.End.baseChangeHom (ZMod p) Kalg (Additive ↥W) (ρbar abar) := rfl
    rw [happ, show (1 : Module.End Kalg (TensorProduct (ZMod p) Kalg (Additive ↥W)))
          = Module.End.baseChangeHom (ZMod p) Kalg (Additive ↥W) 1 from (map_one _).symm,
        ← map_sub (Module.End.baseChangeHom (ZMod p) Kalg (Additive ↥W)), ← map_pow, hquadZ,
        map_zero]
  have h1 : zb149 Kalg ρbar abar = 1 :=
    hpstable (zb149 Kalg ρbar) hρ'_faithful abar habar_p hquad'
  have habar1 : abar = 1 := hρ'_faithful (by rw [h1, map_one])
  exact (QuotientGroup.eq_one_iff a).mp habar1
open OddOrder.GroupTheory in
private theorem stabilityLiftAux
    {M : Type*} [Group M] [Finite M] [Group.IsSolvable M]
    (hp_odd : p ≠ 2) (hodd : Odd (Nat.card M))
    {K : Subgroup M} [K.Normal] (hK : IsPGroup p K)
    {A : Subgroup M} (hA_p : IsPGroup p A)
    (hKAA : ⁅⁅K, A⁆, A⁆ = (⊥ : Subgroup M))
    {C₀ : Subgroup M} [C₀.Normal] (hC₀ : C₀ = Subgroup.centralizer (K : Set M)) :
    A.map (QuotientGroup.mk' C₀) ≤ OddOrder.Isaacs.Ch01.opCore p (M ⧸ C₀) := by
  subst hC₀
  classical
  have hCnorm : (Subgroup.centralizer (K : Set M)).Normal := inferInstance
  set H : Subgroup M :=
    ⨅ i : ℕ, zc161 (chiefSeriesInside K i) (chiefSeriesInside K (i + 1))
    with hH
  have hC_le_H : Subgroup.centralizer (K : Set M) ≤ H := by
    rw [hH]
    refine le_iInf (fun i => ?_)
    rw [zc161.zl184]
    refine le_trans ?_ (bot_le : (⊥ : Subgroup M) ≤ _)
    rw [Subgroup.commutator_le]
    intro u hu c hc
    have huK : u ∈ K := zc185 K i hu
    have hcomm : u * c = c * u := Subgroup.mem_centralizer_iff.mp hc u huK
    rw [Subgroup.mem_bot]
    exact commutatorElement_eq_one_iff_mul_comm.mpr hcomm
  have hA_le_H : A ≤ H := by
    rw [hH, le_iInf_iff]
    intro i
    rw [zc161.zl184]
    exact zs193 hp_odd hodd hK hA_p hKAA i
  have hHnorm : H.Normal := by
    rw [hH]; exact Subgroup.normal_iInf_normal (fun _ => inferInstance)
  have hHmap_pgroup :
      IsPGroup p (H.map (QuotientGroup.mk' (Subgroup.centralizer (K : Set M)))) := by
    have hH_stab : ∀ i, ⁅chiefSeriesInside K i, H⁆ ≤ chiefSeriesInside K (i + 1) := by
      intro i
      rw [← zc161.zl184, hH]
      exact iInf_le _ i
    obtain ⟨D, hD⟩ := OddOrder.Isaacs.Ch03.hall_E_exists (G := ↥H) {q : ℕ | q ≠ p}
    have hpD : ¬ p ∣ Nat.card ↥D := by
      intro hpdvd
      exact absurd rfl (hD.zp144 p
        (Nat.mem_primeFactors.mpr ⟨Fact.out, hpdvd, Nat.card_pos.ne'⟩))
    have hcardD' : Nat.card ↥(D.map H.subtype) = Nat.card ↥D :=
      (Nat.card_congr (D.equivMapOfInjective H.subtype (Subgroup.subtype_injective H)).toEquiv).symm
    have hcop : (Nat.card ↥(D.map H.subtype)).Coprime (Nat.card ↥K) := by
      obtain ⟨j, hjK⟩ := hK.exists_card_eq
      rw [hcardD', hjK]
      exact ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hpD).symm.pow_right j
    have hstabD' : ∀ i,
        ⁅chiefSeriesInside K i, D.map H.subtype⁆ ≤ chiefSeriesInside K (i + 1) :=
      fun i => le_trans (Subgroup.commutator_mono le_rfl (Subgroup.map_subtype_le D)) (hH_stab i)
    have hsolvD' : Group.IsSolvable ↥(D.map H.subtype) ∨ Group.IsSolvable ↥K := by
      have := hK.isNilpotent; exact Or.inr inferInstance
    have hD'C : D.map H.subtype ≤ Subgroup.centralizer (K : Set M) :=
      zc44 hK hcop hsolvD' hstabD'
    have hDC : D ≤ (Subgroup.centralizer (K : Set M)).subgroupOf H :=
      Subgroup.map_le_iff_le_comap.mp hD'C
    obtain ⟨k, hk⟩ : ∃ k, D.index = p ^ k := by
      refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Subgroup.index_ne_zero_of_finite
        (fun {d} hd hdvd => ?_)⟩
      simpa using hD.index_no_pi d
        (Nat.mem_primeFactors.mpr ⟨hd, hdvd, Subgroup.index_ne_zero_of_finite⟩)
    set ψH : ↥H →* M ⧸ Subgroup.centralizer (K : Set M) :=
      (QuotientGroup.mk' (Subgroup.centralizer (K : Set M))).comp H.subtype with hψH
    have hrange : ψH.range = H.map (QuotientGroup.mk' (Subgroup.centralizer (K : Set M))) := by
      rw [hψH, MonoidHom.range_comp, Subgroup.range_subtype]
    have hker : ψH.ker = (Subgroup.centralizer (K : Set M)).subgroupOf H := by
      rw [hψH, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
      rfl
    have hcard_eq :
        Nat.card ↥(H.map (QuotientGroup.mk' (Subgroup.centralizer (K : Set M))))
          = ((Subgroup.centralizer (K : Set M)).subgroupOf H).index := by
      rw [← hrange, ← hker]
      exact (Nat.card_congr (QuotientGroup.quotientKerEquivRange ψH).toEquiv).symm
    rw [IsPGroup.iff_card]
    have hdvd :
        Nat.card ↥(H.map (QuotientGroup.mk' (Subgroup.centralizer (K : Set M)))) ∣ p ^ k := by
      rw [hcard_eq, ← hk]; exact Subgroup.index_dvd_of_le hDC
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Fact.out).mp hdvd
    exact ⟨j, hj⟩
  have hHmap_norm :
      (H.map (QuotientGroup.mk' (Subgroup.centralizer (K : Set M)))).Normal :=
    hHnorm.map _ (QuotientGroup.mk'_surjective _)
  calc A.map (QuotientGroup.mk' (Subgroup.centralizer (K : Set M)))
      ≤ H.map (QuotientGroup.mk' (Subgroup.centralizer (K : Set M))) :=
        Subgroup.map_mono hA_le_H
    _ ≤ OddOrder.Isaacs.Ch01.opCore p (M ⧸ Subgroup.centralizer (K : Set M)) :=
        OddOrder.Isaacs.Ch01.zn152 hHmap_pgroup
open scoped commutatorElement in
theorem thmA5_part1 [Finite G] (hp_odd : p ≠ 2) (hsolv : Group.IsSolvable G) (hodd : Odd
    (Nat.card G))
    {P : Subgroup G} [P.Normal] (hP : IsPGroup p P)
    {X : Subgroup G}
    (hX : X ≤ ⨆ A ∈ {A : Subgroup G | IsMulCommutative ↥A ∧ IsPGroup p ↥A ∧
        P ≤ Subgroup.normalizer (A : Set G)}, A) :
    X.map (QuotientGroup.mk' (Subgroup.centralizer (P : Set G)))
      ≤ OddOrder.Isaacs.Ch01.opCore p (G ⧸ Subgroup.centralizer (P : Set G)) := by
  have : Group.IsSolvable G := hsolv
  refine le_trans (Subgroup.map_mono hX) ?_
  rw [Subgroup.map_iSup]
  refine iSup_le fun A => ?_
  rw [Subgroup.map_iSup]
  refine iSup_le fun hA => ?_
  obtain ⟨hAcomm, hA_pg, hA_norm⟩ := hA
  have hPAA : ⁅⁅P, A⁆, A⁆ = (⊥ : Subgroup G) := by
    have hPA_le : ⁅P, A⁆ ≤ A := by
      rw [Subgroup.commutator_comm]
      exact OddOrder.Isaacs.Ch04.zc94 hA_norm
    have hAA : ⁅A, A⁆ = (⊥ : Subgroup G) := by
      rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro a ha
      rw [Subgroup.mem_centralizer_iff]
      intro b hb
      exact congrArg Subtype.val (hAcomm.is_comm.comm ⟨b, hb⟩ ⟨a, ha⟩)
    exact le_bot_iff.mp (le_trans (Subgroup.commutator_mono hPA_le le_rfl) hAA.le)
  exact stabilityLiftAux hp_odd hodd hP hA_pg hPAA rfl
theorem thmA5_part2 [Finite G] (hp_odd : p ≠ 2) (hsolv : Group.IsSolvable G)
    (hodd : Odd (Nat.card G))
    {P : Subgroup G} [P.Normal] (hP : IsPGroup p P)
    {X : Subgroup G}
    (hX : X ≤ ⨆ A ∈ {A : Subgroup G | IsMulCommutative ↥A ∧ IsPGroup p ↥A ∧
        P ≤ Subgroup.normalizer (A : Set G)}, A)
    (hOp' : OddOrder.Isaacs.Ch03.oPiCore {q | q ≠ p} G = ⊥)
    (hCP : Subgroup.centralizer (P : Set G) ⊓ OddOrder.Isaacs.Ch01.opCore p G ≤ P) :
    X ≤ OddOrder.Isaacs.Ch01.opCore p G := by
  have : Group.IsSolvable G := hsolv
  classical
  set Q : Subgroup G := OddOrder.Isaacs.Ch01.opCore p G with hQ
  set C : Subgroup G := Subgroup.centralizer (P : Set G) with hC
  have hP_le_Q : P ≤ Q := OddOrder.Isaacs.Ch01.zn152 hP
  have hset : {p_1 | p_1 ∉ ({p} : Set ℕ)} = {q | q ≠ p} := by ext q; simp
  have hCGQ_le_Q : Subgroup.centralizer (Q : Set G) ≤ Q := by
    have hHH := OddOrder.BG.Ch1.S01.zh64 (p := p) (G := G)
      (by rw [hset]; exact hOp')
    rw [OddOrder.Isaacs.Ch04.zo125, ← hQ] at hHH
    exact hHH
  have hstep3 : ∀ u : G, u ∈ C → (orderOf u).Coprime p → u = 1 := by
    intro u huC hu_cop
    set φ : ↥(Subgroup.zpowers u) →* MulAut ↥Q :=
      (MulAut.conjNormal (H := Q)).comp (Subgroup.zpowers u).subtype with hφ
    have hφcoe : ∀ (a : ↥(Subgroup.zpowers u)) (g : ↥Q),
        ((φ a) g : G) = (a : G) * (g : G) * (a : G)⁻¹ := by
      intro a g; rw [hφ]; simp [MulAut.conjNormal_apply]
    have hPsub_le_fix : P.subgroupOf Q ≤ Subgroup.fixedPointsOfMulAut φ := by
      intro g hg
      rw [Subgroup.mem_subgroupOf] at hg
      rw [Subgroup.zm151]
      intro a
      refine Subtype.ext ?_
      rw [hφcoe]
      have hcu : Commute (g : G) u := Subgroup.mem_centralizer_iff.mp huC (g : G) hg
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp a.2
      have hcomm_a : Commute (a : G) (g : G) := by
        rw [← hk]; exact (hcu.symm).zpow_left k
      rw [hcomm_a.eq, mul_assoc, mul_inv_cancel, mul_one]
    have hCQP_le_Psub : Subgroup.centralizer ((P.subgroupOf Q : Subgroup ↥Q) : Set ↥Q)
        ≤ P.subgroupOf Q := by
      intro g hg
      rw [Subgroup.mem_subgroupOf]
      apply hCP
      rw [Subgroup.mem_inf]
      refine ⟨?_, g.2⟩
      rw [hC, Subgroup.mem_centralizer_iff]
      intro x hxP
      have hxQ : x ∈ Q := hP_le_Q hxP
      have hx'_mem : (⟨x, hxQ⟩ : ↥Q) ∈ (P.subgroupOf Q : Subgroup ↥Q) := by
        rw [Subgroup.mem_subgroupOf]; exact hxP
      have h := Subgroup.mem_centralizer_iff.mp hg ⟨x, hxQ⟩ hx'_mem
      have h2 := congrArg Subtype.val h
      simpa using h2
    have hCC : Subgroup.centralizer (Subgroup.fixedPointsOfMulAut φ : Set ↥Q)
        ≤ Subgroup.fixedPointsOfMulAut φ :=
      calc Subgroup.centralizer (Subgroup.fixedPointsOfMulAut φ : Set ↥Q)
          ≤ Subgroup.centralizer ((P.subgroupOf Q : Subgroup ↥Q) : Set ↥Q) :=
            Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr hPsub_le_fix)
        _ ≤ P.subgroupOf Q := hCQP_le_Psub
        _ ≤ Subgroup.fixedPointsOfMulAut φ := hPsub_le_fix
    have : Group.IsNilpotent ↥Q := (OddOrder.Isaacs.Ch01.opCore_isPGroup p G).isNilpotent
    have hcop : Nat.Coprime (Nat.card ↥(Subgroup.zpowers u)) (Nat.card ↥Q) := by
      obtain ⟨n, hn⟩ := (OddOrder.Isaacs.Ch01.opCore_isPGroup p G).exists_card_eq
      rw [Nat.card_zpowers, hQ, hn]
      exact hu_cop.pow_right n
    have htrivφ := OddOrder.BG.Ch1.S01.zc9
      (A := ↥(Subgroup.zpowers u)) (G := ↥Q) (φ := φ) hcop hCC
    have hu_cent_Q : u ∈ Subgroup.centralizer (Q : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro x hxQ
      have h := htrivφ ⟨u, Subgroup.mem_zpowers u⟩ ⟨x, hxQ⟩
      have hco := congrArg Subtype.val h
      rw [hφcoe] at hco
      have hco' : u * x * u⁻¹ = x := hco
      have hux : u * x = x * u := by
        have := congrArg (· * u) hco'
        simpa [mul_assoc] using this
      exact hux.symm
    have huQ : u ∈ Q := hCGQ_le_Q hu_cent_Q
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp (OddOrder.Isaacs.Ch01.opCore_isPGroup p G))
      ⟨u, huQ⟩
    rw [Subgroup.orderOf_mk] at hk
    have hk1 : orderOf u = 1 := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simpa using hk
      · exact absurd (Nat.eq_one_of_dvd_coprimes hu_cop
          (by rw [hk]; exact dvd_pow_self p hkpos.ne') (dvd_refl p)) (Fact.out : p.Prime).ne_one
    exact orderOf_eq_one_iff.mp hk1
  have hC_pg : IsPGroup p ↥C := by
    rw [IsPGroup.iff_card]
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_⟩
    intro q hq hqdvd
    by_contra hqp
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' q hqdvd
    have hg_cop : (orderOf (g : G)).Coprime p := by
      rw [Subgroup.orderOf_coe, hg]
      exact (Nat.coprime_primes hq Fact.out).mpr hqp
    have hg1 : (g : G) = 1 := hstep3 (g : G) g.2 hg_cop
    have hq1 : q = 1 := by rw [← hg, ← Subgroup.orderOf_coe, hg1, orderOf_one]
    exact hq.ne_one hq1
  have hPart1 := thmA5_part1 hp_odd hsolv hodd hP hX
  have hcomap_pg : IsPGroup p
      ((OddOrder.Isaacs.Ch01.opCore p (G ⧸ C)).comap (QuotientGroup.mk' C)) := by
    refine (OddOrder.Isaacs.Ch01.opCore_isPGroup p _).comap_of_ker_isPGroup
      (QuotientGroup.mk' C) ?_
    rw [QuotientGroup.ker_mk']
    exact hC_pg
  have hcomap_le_Q :
      (OddOrder.Isaacs.Ch01.opCore p (G ⧸ C)).comap (QuotientGroup.mk' C) ≤ Q :=
    OddOrder.Isaacs.Ch01.zn152 hcomap_pg
  have hX_comap : X ≤ (OddOrder.Isaacs.Ch01.opCore p (G ⧸ C)).comap (QuotientGroup.mk' C) :=
    Subgroup.map_le_iff_le_comap.mp hPart1
  exact le_trans hX_comap hcomap_le_Q
end PStability
end OddOrder.BG.AppA
end
section
namespace OddOrder.BG.AppB
variable {G : Type*} [Group G]
def lRelIn (H X : Subgroup G) : Subgroup G :=
  ⨆ A ∈ {A : Subgroup G | IsMulCommutative ↥A ∧ A ≤ H ∧
      X ≤ Subgroup.normalizer (A : Set G)}, A
def lNIn (H : Subgroup G) : ℕ → Subgroup G
  | 0 => ⊥
  | (n + 1) => lRelIn H (lNIn H n)
def lOddIn (H : Subgroup G) : Subgroup G := ⨅ n, lNIn H (2 * n + 1)
def lStarIn (H : Subgroup G) : Subgroup G := ⨆ n, lNIn H (2 * n)
@[simp] theorem lNIn_zero (H : Subgroup G) : lNIn H 0 = ⊥ := rfl
theorem lNIn_succ (H : Subgroup G) (n : ℕ) : lNIn H (n + 1) = lRelIn H (lNIn H n) := rfl
theorem le_lRelIn {H X A : Subgroup G} (hcomm : IsMulCommutative ↥A) (hAH : A ≤ H)
    (hnorm : X ≤ Subgroup.normalizer (A : Set G)) : A ≤ lRelIn H X := by
  unfold lRelIn
  exact le_iSup₂ (f := fun A _ => A) A ⟨hcomm, hAH, hnorm⟩
theorem lRelIn_le {H X K : Subgroup G}
    (h : ∀ A : Subgroup G, IsMulCommutative ↥A → A ≤ H →
      X ≤ Subgroup.normalizer (A : Set G) → A ≤ K) : lRelIn H X ≤ K := by
  unfold lRelIn
  exact iSup₂_le fun A hA => h A hA.1 hA.2.1 hA.2.2
theorem lRelIn_le_self (H X : Subgroup G) : lRelIn H X ≤ H :=
  lRelIn_le fun _A _ hAH _ => hAH
theorem lNIn_le_self (H : Subgroup G) (n : ℕ) : lNIn H n ≤ H := by
  cases n with
  | zero => exact bot_le
  | succ n => exact lRelIn_le_self H _
theorem lRelIn_anti_right {H : Subgroup G} {X Y : Subgroup G} (h : X ≤ Y) :
    lRelIn H Y ≤ lRelIn H X :=
  lRelIn_le fun _A hcomm hAH hnorm => le_lRelIn hcomm hAH (le_trans h hnorm)
theorem lRelIn_mono_left {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) (X : Subgroup G) :
    lRelIn H₁ X ≤ lRelIn H₂ X :=
  lRelIn_le fun _A hcomm hAH hnorm => le_lRelIn hcomm (le_trans hAH h) hnorm
theorem lNIn_interleave (H : Subgroup G) :
    ∀ n, lNIn H (2 * n) ≤ lNIn H (2 * n + 2) ∧ lNIn H (2 * n + 2) ≤ lNIn H (2 * n + 1)
  | 0 => ⟨bot_le, lRelIn_anti_right bot_le⟩
  | (n + 1) => by
      rw [show 2 * (n + 1) = 2 * n + 2 from by ring]
      obtain ⟨h1, h2⟩ := lNIn_interleave H n
      have hodd : lNIn H (2 * n + 2 + 1) ≤ lNIn H (2 * n + 1) := lRelIn_anti_right h1
      have hmid : lNIn H (2 * n + 2) ≤ lNIn H (2 * n + 2 + 1) := lRelIn_anti_right h2
      exact ⟨lRelIn_anti_right hodd, lRelIn_anti_right hmid⟩
theorem lNIn_even_mono (H : Subgroup G) : Monotone fun n => lNIn H (2 * n) :=
  monotone_nat_of_le_succ fun n => by
    show lNIn H (2 * n) ≤ lNIn H (2 * (n + 1))
    rw [show 2 * (n + 1) = 2 * n + 2 from by ring]
    exact (lNIn_interleave H n).1
theorem lNIn_odd_anti (H : Subgroup G) : Antitone fun n => lNIn H (2 * n + 1) :=
  antitone_nat_of_succ_le fun n => by
    show lNIn H (2 * (n + 1) + 1) ≤ lNIn H (2 * n + 1)
    rw [show 2 * (n + 1) + 1 = 2 * n + 2 + 1 from by ring]
    exact lRelIn_anti_right (lNIn_interleave H n).1
theorem lNIn_even_le_odd (H : Subgroup G) (m n : ℕ) :
    lNIn H (2 * m) ≤ lNIn H (2 * n + 1) := by
  have e1 : lNIn H (2 * m) ≤ lNIn H (2 * max m n) := lNIn_even_mono H (le_max_left m n)
  have e3 : lNIn H (2 * max m n + 1) ≤ lNIn H (2 * n + 1) := lNIn_odd_anti H (le_max_right m n)
  have e2 : lNIn H (2 * max m n) ≤ lNIn H (2 * max m n + 1) :=
    (lNIn_interleave H (max m n)).1.trans (lNIn_interleave H (max m n)).2
  exact e1.trans (e2.trans e3)
theorem lStarIn_le_lOddIn (H : Subgroup G) : lStarIn H ≤ lOddIn H := by
  change ⨆ m, lNIn H (2 * m) ≤ ⨅ n, lNIn H (2 * n + 1)
  exact iSup_le fun m => le_iInf fun n => lNIn_even_le_odd H m n
private theorem zi134 {f : ℕ → Subgroup G} (hf : Monotone f) {k : ℕ}
    (hk : ∀ m, k ≤ m → f k = f m) : ⨆ n, f n = f k := by
  refine le_antisymm (iSup_le fun n => ?_) (le_iSup f k)
  rcases le_total n k with h | h
  · exact hf h
  · exact (hk n h).ge
private theorem zi135 {f : ℕ → Subgroup G} (hf : Antitone f) {k : ℕ}
    (hk : ∀ m, k ≤ m → f k = f m) : ⨅ n, f n = f k := by
  refine le_antisymm (iInf_le f k) (le_iInf fun n => ?_)
  rcases le_total n k with h | h
  · exact hf h
  · exact (hk n h).le
theorem ze207 [Finite G] (H : Subgroup G) :
    ∃ k, ∀ m, k ≤ m → lNIn H (2 * k) = lNIn H (2 * m) := by
  obtain ⟨k, hk⟩ :=
    WellFoundedGT.monotone_chain_condition ⟨fun n => lNIn H (2 * n), lNIn_even_mono H⟩
  exact ⟨k, hk⟩
theorem exists_odd_stable [Finite G] (H : Subgroup G) :
    ∃ k, ∀ m, k ≤ m → lNIn H (2 * k + 1) = lNIn H (2 * m + 1) := by
  obtain ⟨k, hk⟩ := WellFoundedLT.antitone_chain_condition (lNIn_odd_anti H)
  exact ⟨k, hk⟩
theorem exists_lStarIn_eq [Finite G] (H : Subgroup G) :
    ∃ k, ∀ j, k ≤ j → lStarIn H = lNIn H (2 * j) := by
  obtain ⟨k, hk⟩ := ze207 H
  have h0 : lStarIn H = lNIn H (2 * k) := zi134 (lNIn_even_mono H) hk
  exact ⟨k, fun j hj => h0.trans (hk j hj)⟩
theorem exists_lOddIn_eq [Finite G] (H : Subgroup G) :
    ∃ k, ∀ j, k ≤ j → lOddIn H = lNIn H (2 * j + 1) := by
  obtain ⟨k, hk⟩ := exists_odd_stable H
  have h0 : lOddIn H = lNIn H (2 * k + 1) := zi135 (lNIn_odd_anti H) hk
  exact ⟨k, fun j hj => h0.trans (hk j hj)⟩
theorem lRelIn_lStarIn [Finite G] (H : Subgroup G) : lRelIn H (lStarIn H) = lOddIn H := by
  obtain ⟨k1, h1⟩ := exists_lStarIn_eq H
  obtain ⟨k2, h2⟩ := exists_lOddIn_eq H
  rw [h1 (max k1 k2) (le_max_left _ _), h2 (max k1 k2) (le_max_right _ _)]
  exact (lNIn_succ H (2 * max k1 k2)).symm
theorem lRelIn_lOddIn [Finite G] (H : Subgroup G) : lRelIn H (lOddIn H) = lStarIn H := by
  obtain ⟨k1, h1⟩ := exists_lStarIn_eq H
  obtain ⟨k2, h2⟩ := exists_lOddIn_eq H
  set K := max k1 k2 with hK
  rw [h2 K (le_max_right _ _), h1 (K + 1) (le_trans (le_max_left _ _) (Nat.le_succ _)),
    show 2 * (K + 1) = 2 * K + 1 + 1 from by ring]
  exact (lNIn_succ H (2 * K + 1)).symm
theorem lNIn_one (H : Subgroup G) : lNIn H 1 = H := by
  refine le_antisymm (lNIn_le_self H 1) ?_
  intro x hx
  have hle : Subgroup.zpowers x ≤ lNIn H 1 := by
    rw [lNIn_succ]
    exact le_lRelIn (Subgroup.zpowers_isMulCommutative x) (Subgroup.zpowers_le.mpr hx) bot_le
  exact hle (Subgroup.mem_zpowers x)
theorem lOddIn_le_self (H : Subgroup G) : lOddIn H ≤ H := by
  have h : lOddIn H ≤ lNIn H (2 * 0 + 1) := iInf_le _ 0
  have e : lNIn H (2 * 0 + 1) = H := lNIn_one H
  exact h.trans_eq e
theorem abelian_le_lNIn {A H : Subgroup G} (hcomm : IsMulCommutative ↥A) (hAH : A ≤ H)
    (hnorm : H ≤ Subgroup.normalizer (A : Set G)) {i : ℕ} (hi : 0 < i) : A ≤ lNIn H i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [lNIn_succ]
  exact le_lRelIn hcomm hAH ((lNIn_le_self H j).trans hnorm)
theorem za165 {A H : Subgroup G} (hcomm : IsMulCommutative ↥A)
    (hnormal : A.Normal) (hAH : A ≤ H) {i : ℕ} (hi : 0 < i) : A ≤ lNIn H i :=
  abelian_le_lNIn hcomm hAH
    (le_top.trans_eq (Subgroup.normalizer_eq_top_iff.mpr hnormal).symm) hi
theorem zc194 [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    {i : ℕ} (hi : 0 < i) :
    Subgroup.centralizer (lNIn (⊤ : Subgroup G) i : Set G) ≤ lNIn (⊤ : Subgroup G) i := by
  obtain ⟨M, hM_normal, hM_comm, hM_max⟩ :=
    OddOrder.Isaacs.Ch06.ze43 (P := G)
  have : M.Normal := hM_normal
  have hM_le : M ≤ lNIn (⊤ : Subgroup G) i := za165 hM_comm hM_normal le_top hi
  have hCent : Subgroup.centralizer (M : Set G) = M :=
    OddOrder.Isaacs.Ch06.zc11 hG hM_comm hM_max
  have hanti : Subgroup.centralizer (lNIn (⊤ : Subgroup G) i : Set G)
      ≤ Subgroup.centralizer (M : Set G) := by
    intro g hg
    rw [Subgroup.mem_centralizer_iff] at hg ⊢
    exact fun h hh => hg h (hM_le hh)
  exact hanti.trans (hCent.le.trans hM_le)
theorem zc136 (i : ℕ) :
    Subgroup.center G ≤ Subgroup.centralizer (lNIn (⊤ : Subgroup G) i : Set G) := by
  intro g hg
  rw [Subgroup.mem_centralizer_iff]
  exact fun h _ => Subgroup.mem_center_iff.mp hg h
theorem center_le_lNIn [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    {i : ℕ} (hi : 0 < i) : Subgroup.center G ≤ lNIn (⊤ : Subgroup G) i :=
  (zc136 i).trans (zc194 hG hi)
theorem center_le_lStarIn [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    Subgroup.center G ≤ lStarIn (⊤ : Subgroup G) := by
  obtain ⟨k, hk⟩ := exists_lStarIn_eq (⊤ : Subgroup G)
  rw [hk (k + 1) (Nat.le_succ k)]
  exact center_le_lNIn hG (by omega)
theorem lStarIn_ne_bot [Finite G] {p : ℕ} [Fact p.Prime] [Nontrivial G] (hG : IsPGroup p G) :
    lStarIn (⊤ : Subgroup G) ≠ ⊥ := by
  intro h
  have hc : Subgroup.center G ≤ ⊥ := h ▸ center_le_lStarIn hG
  exact hG.bot_lt_center.ne' (le_bot_iff.mp hc)
theorem lOddIn_ne_bot [Finite G] {p : ℕ} [Fact p.Prime] [Nontrivial G] (hG : IsPGroup p G) :
    lOddIn (⊤ : Subgroup G) ≠ ⊥ := fun h =>
  lStarIn_ne_bot hG (le_bot_iff.mp ((lStarIn_le_lOddIn ⊤).trans h.le))
theorem zl195 (H : Subgroup G) (m : ℕ) : lNIn H (2 * m) ≤ lOddIn H :=
  le_iInf fun n => lNIn_even_le_odd H m n
theorem lRelIn_le_lRelIn {H₁ W W' H₂ : Subgroup G} (hW' : W' ≤ W)
    (hsub : lRelIn H₁ W ≤ H₂) : lRelIn H₁ W ≤ lRelIn H₂ W' := by
  refine lRelIn_le fun A hcomm hAH hnorm => le_lRelIn hcomm ?_ (le_trans hW' hnorm)
  exact le_trans (le_lRelIn hcomm hAH hnorm) hsub
private theorem b2_even_le {H₀ H : Subgroup G} (hH₀H : lOddIn H₀ ≤ H) {n : ℕ}
    (hodd : lNIn H (2 * n + 1) ≤ lNIn H₀ (2 * n + 1)) :
    lNIn H₀ (2 * n + 2) ≤ lNIn H (2 * n + 2) := by
  have hev_le : lNIn H₀ (2 * n + 2) ≤ lOddIn H₀ := by
    have h := zl195 H₀ (n + 1)
    rwa [show 2 * (n + 1) = 2 * n + 2 from by ring] at h
  exact lRelIn_le_lRelIn hodd (hev_le.trans hH₀H)
private theorem b2_odd_le {H₀ H : Subgroup G} (hHH₀ : H ≤ H₀) {n : ℕ}
    (hev : lNIn H₀ (2 * n + 2) ≤ lNIn H (2 * n + 2)) :
    lNIn H (2 * n + 3) ≤ lNIn H₀ (2 * n + 3) :=
  (lRelIn_mono_left hHH₀ (lNIn H (2 * n + 2))).trans (lRelIn_anti_right hev)
theorem b2_step1 {H₀ H : Subgroup G} (hHH₀ : H ≤ H₀) (hH₀H : lOddIn H₀ ≤ H) :
    ∀ n, lNIn H (2 * n + 1) ≤ lNIn H₀ (2 * n + 1)
  | 0 => by
      have e1 : lNIn H (2 * 0 + 1) = H := lNIn_one H
      have e2 : lNIn H₀ (2 * 0 + 1) = H₀ := lNIn_one H₀
      rw [e1, e2]; exact hHH₀
  | (n + 1) => by
      have hodd := b2_odd_le hHH₀ (b2_even_le hH₀H (b2_step1 hHH₀ hH₀H n))
      rwa [show 2 * (n + 1) + 1 = 2 * n + 3 from by ring]
private theorem b2_star_le {H₀ H : Subgroup G} [Finite G] (hHH₀ : H ≤ H₀) {n : ℕ}
    (hIH : lOddIn H₀ ≤ lNIn H (2 * n + 1)) :
    lNIn H (2 * n + 2) ≤ lStarIn H₀ := by
  rw [← lRelIn_lOddIn H₀]
  exact (lRelIn_mono_left hHH₀ (lNIn H (2 * n + 1))).trans (lRelIn_anti_right hIH)
private theorem b2_odd_ge {H₀ H : Subgroup G} [Finite G] (hH₀H : lOddIn H₀ ≤ H)
    {n : ℕ} (hstar : lNIn H (2 * n + 2) ≤ lStarIn H₀) :
    lOddIn H₀ ≤ lNIn H (2 * n + 3) := by
  rw [← lRelIn_lStarIn H₀]
  exact lRelIn_le_lRelIn hstar ((lRelIn_lStarIn H₀).le.trans hH₀H)
theorem b2_step2 {H₀ H : Subgroup G} [Finite G] (hHH₀ : H ≤ H₀) (hH₀H : lOddIn H₀ ≤ H) :
    ∀ n, lOddIn H₀ ≤ lNIn H (2 * n + 1)
  | 0 => by
      have e : lNIn H (2 * 0 + 1) = H := lNIn_one H
      rw [e]; exact hH₀H
  | (n + 1) => by
      have hodd := b2_odd_ge hH₀H (b2_star_le hHH₀ (b2_step2 hHH₀ hH₀H n))
      rwa [show 2 * (n + 1) + 1 = 2 * n + 3 from by ring]
theorem zl89 {H₀ H : Subgroup G} [Finite G]
    (hHH₀ : H ≤ H₀) (hH₀H : lOddIn H₀ ≤ H) : lOddIn H = lOddIn H₀ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk⟩ := exists_lOddIn_eq H
    obtain ⟨k', hk'⟩ := exists_lOddIn_eq H₀
    rw [hk (max k k') (le_max_left _ _), hk' (max k k') (le_max_right _ _)]
    exact b2_step1 hHH₀ hH₀H (max k k')
  · obtain ⟨k, hk⟩ := exists_lOddIn_eq H
    rw [hk k (le_refl k)]
    exact b2_step2 hHH₀ hH₀H k
theorem zl80 {p : ℕ} [Fact p.Prime] {H : Subgroup G}
    (hH : IsPGroup p ↥H) {P X : Subgroup G} (hPX : P ≤ X) :
    lRelIn H X ≤ ⨆ A ∈ {A : Subgroup G | IsMulCommutative ↥A ∧ IsPGroup p ↥A ∧
        P ≤ Subgroup.normalizer (A : Set G)}, A := by
  refine lRelIn_le fun A hcomm hAH hnorm => ?_
  exact le_iSup₂ (f := fun A _ => A) A ⟨hcomm, hH.to_le hAH, le_trans hPX hnorm⟩
theorem zl65 {H : Subgroup G} {M' : Subgroup ↥H}
    (hM'_normal : M'.Normal) :
    H ≤ Subgroup.normalizer ((M'.map H.subtype : Subgroup G) : Set G) := by
  have heq : (M'.map H.subtype).subgroupOf H = M' :=
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective M'
  rw [← Subgroup.normal_subgroupOf_iff_le_normalizer (Subgroup.map_subtype_le M'), heq]
  exact hM'_normal
theorem zc38 {H : Subgroup G} {M' : Subgroup ↥H}
    (hM'_cent : Subgroup.centralizer (M' : Set ↥H) = M') :
    Subgroup.centralizer ((M'.map H.subtype : Subgroup G) : Set G) ⊓ H
      ≤ (M'.map H.subtype : Subgroup G) := by
  rintro g ⟨hg_cent, hg_H⟩
  have hg_tilde : (⟨g, hg_H⟩ : ↥H) ∈ Subgroup.centralizer (M' : Set ↥H) := by
    rw [Subgroup.mem_centralizer_iff]
    intro c hc
    have hcM : ((c : ↥H) : G) ∈ (M'.map H.subtype : Subgroup G) := by
      have h := Subgroup.apply_coe_mem_map H.subtype M' ⟨c, hc⟩
      simpa [Subgroup.coe_subtype] using h
    have hcomm := Subgroup.mem_centralizer_iff.mp hg_cent ((c : ↥H) : G) hcM
    apply Subtype.ext
    push_cast
    exact hcomm
  rw [hM'_cent] at hg_tilde
  have h := Subgroup.apply_coe_mem_map H.subtype M' ⟨⟨g, hg_H⟩, hg_tilde⟩
  simpa [Subgroup.coe_subtype] using h
theorem zc158 [Finite G] {p : ℕ} [Fact p.Prime] {H : Subgroup G}
    (hH : IsPGroup p ↥H) {i : ℕ} (hi : 0 < i) :
    Subgroup.centralizer (lNIn H i : Set G) ⊓ H ≤ lNIn H i := by
  obtain ⟨M', hM'_normal, hM'_comm, hM'_max⟩ :=
    OddOrder.Isaacs.Ch06.ze43 (P := ↥H)
  have : M'.Normal := hM'_normal
  have : IsMulCommutative ↥M' := hM'_comm
  have hM_comm : IsMulCommutative ↥(M'.map H.subtype) := inferInstance
  have hM_le_Li : M'.map H.subtype ≤ lNIn H i :=
    abelian_le_lNIn hM_comm (Subgroup.map_subtype_le M')
      (zl65 hM'_normal) hi
  have hM'_self : Subgroup.centralizer (M' : Set ↥H) = M' :=
    OddOrder.Isaacs.Ch06.zc11 hH hM'_comm hM'_max
  have hanti : Subgroup.centralizer (lNIn H i : Set G)
      ≤ Subgroup.centralizer ((M'.map H.subtype : Subgroup G) : Set G) :=
    Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr hM_le_Li)
  exact (inf_le_inf_right H hanti).trans
    ((zc38 hM'_self).trans hM_le_Li)
theorem zc137 [Finite G] {p : ℕ} [Fact p.Prime] {H : Subgroup G}
    (hH : IsPGroup p ↥H) : Subgroup.centralizer (lStarIn H : Set G) ⊓ H ≤ lStarIn H := by
  obtain ⟨k, hk⟩ := exists_lStarIn_eq H
  rw [hk (k + 1) (Nat.le_succ k)]
  exact zc158 hH (by omega)
theorem lRelIn_map_equiv (φ : G ≃* G) (H X : Subgroup G) :
    (lRelIn H X).map φ.toMonoidHom = lRelIn (H.map φ.toMonoidHom) (X.map φ.toMonoidHom) := by
  have hle : ∀ (ψ : G ≃* G) (H₁ X₁ : Subgroup G),
      (lRelIn H₁ X₁).map ψ.toMonoidHom ≤ lRelIn (H₁.map ψ.toMonoidHom) (X₁.map ψ.toMonoidHom) := by
    intro ψ H₁ X₁
    rw [Subgroup.map_le_iff_le_comap]
    refine lRelIn_le fun A hcomm hAH hnorm => ?_
    rw [← Subgroup.map_le_iff_le_comap]
    have := hcomm
    refine le_lRelIn inferInstance (Subgroup.map_mono hAH) ?_
    rw [← Subgroup.map_equiv_normalizer_eq A ψ]
    exact Subgroup.map_mono hnorm
  have hAB : ∀ K : Subgroup G, (K.map φ.toMonoidHom).map φ.symm.toMonoidHom = K := by
    intro K; rw [Subgroup.map_map]; simp
  have hBA : ∀ K : Subgroup G, (K.map φ.symm.toMonoidHom).map φ.toMonoidHom = K := by
    intro K; rw [Subgroup.map_map]; simp
  refine le_antisymm (hle φ H X) ?_
  have h := hle φ.symm (H.map φ.toMonoidHom) (X.map φ.toMonoidHom)
  rw [hAB, hAB] at h
  have h2 := Subgroup.map_mono (f := φ.toMonoidHom) h
  rwa [hBA] at h2
theorem lNIn_map_equiv (φ : G ≃* G) {H : Subgroup G} (hH : H.map φ.toMonoidHom = H) :
    ∀ k, (lNIn H k).map φ.toMonoidHom = lNIn H k
  | 0 => by rw [lNIn_zero, Subgroup.map_bot]
  | (k + 1) => by
      rw [lNIn_succ, lRelIn_map_equiv φ H (lNIn H k), hH, lNIn_map_equiv φ hH k]
theorem zl50 {H : Subgroup G} (hH : H.Characteristic)
    (k : ℕ) : (lNIn H k).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq]
  exact fun φ => lNIn_map_equiv φ (Subgroup.characteristic_iff_map_eq.mp hH φ) k
theorem zl39 [Finite G] {H : Subgroup G}
    (hH : H.Characteristic) : (lOddIn H).Characteristic := by
  obtain ⟨k, hk⟩ := exists_lOddIn_eq H
  rw [Subgroup.characteristic_iff_map_eq]
  intro φ
  rw [hk k le_rfl]
  have hchar := zl50 hH (2 * k + 1)
  exact Subgroup.characteristic_iff_map_eq.mp hchar φ
end OddOrder.BG.AppB
end
section
namespace OddOrder.BG.AppB
open OddOrder.Isaacs.Ch01 OddOrder.Isaacs.Ch03 OddOrder.BG.AppA
variable {G : Type*} [Group G]
private theorem b3_interleave [Finite G] {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    (hsolv : Group.IsSolvable G) (hodd : Odd (Nat.card G))
    (hOp' : oPiCore {q | q ≠ p} G = ⊥) (S : Sylow p G) :
    ∀ n, lNIn (S : Subgroup G) (2 * n) ≤ lNIn (opCore p G) (2 * n) ∧
      lNIn (opCore p G) (2 * n) ≤ lNIn (opCore p G) (2 * n + 1) ∧
      lNIn (opCore p G) (2 * n + 1) ≤ lNIn (S : Subgroup G) (2 * n + 1) := by
  have hT_le_S : opCore p G ≤ (S : Subgroup G) := opCore_le S
  have hT_pg : IsPGroup p ↥(opCore p G) := opCore_isPGroup p G
  intro n
  induction n with
  | zero =>
      have h1 : lNIn (S : Subgroup G) (2 * 0) = ⊥ := lNIn_zero _
      have h2 : lNIn (opCore p G) (2 * 0) = ⊥ := lNIn_zero _
      have h3 : lNIn (opCore p G) (2 * 0 + 1) = opCore p G := lNIn_one _
      have h4 : lNIn (S : Subgroup G) (2 * 0 + 1) = (S : Subgroup G) := lNIn_one _
      rw [h1, h2, h3, h4]
      exact ⟨le_refl _, bot_le, hT_le_S⟩
  | succ n ih =>
      obtain ⟨_, _, hTS⟩ := ih
      have hP_char : (lNIn (opCore p G) (2 * n + 1)).Characteristic :=
        zl50 (opCore.characteristic p G) (2 * n + 1)
      have hP_normal : (lNIn (opCore p G) (2 * n + 1)).Normal := inferInstance
      have hP_pg : IsPGroup p ↥(lNIn (opCore p G) (2 * n + 1)) := hT_pg.to_le (lNIn_le_self _ _)
      have hX : lNIn (S : Subgroup G) (2 * n + 2) ≤ ⨆ A ∈ {A : Subgroup G | IsMulCommutative ↥A ∧
          IsPGroup p ↥A ∧ lNIn (opCore p G) (2 * n + 1) ≤ Subgroup.normalizer (A : Set G)}, A := by
        rw [show lNIn (S : Subgroup G) (2 * n + 2)
            = lRelIn (S : Subgroup G) (lNIn (S : Subgroup G) (2 * n + 1)) from lNIn_succ _ _]
        exact zl80 S.isPGroup' hTS
      have hST2 : lNIn (S : Subgroup G) (2 * n + 2) ≤ opCore p G :=
        thmA5_part2 hp_odd hsolv hodd hP_pg hX hOp' (zc158 hT_pg (by omega))
      have e1 : lNIn (S : Subgroup G) (2 * n + 2)
          = lRelIn (S : Subgroup G) (lNIn (S : Subgroup G) (2 * n + 1)) := lNIn_succ _ _
      have e2 : lNIn (opCore p G) (2 * n + 2)
          = lRelIn (opCore p G) (lNIn (opCore p G) (2 * n + 1)) := lNIn_succ _ _
      have ha : lNIn (S : Subgroup G) (2 * n + 2) ≤ lNIn (opCore p G) (2 * n + 2) := by
        rw [e1, e2]; exact lRelIn_le_lRelIn hTS hST2
      have hb : lNIn (opCore p G) (2 * n + 2) ≤ lNIn (opCore p G) (2 * n + 3) := by
        have h := lNIn_even_le_odd (opCore p G) (n + 1) (n + 1)
        rwa [show 2 * (n + 1) = 2 * n + 2 from by ring] at h
      have hc : lNIn (opCore p G) (2 * n + 3) ≤ lNIn (S : Subgroup G) (2 * n + 3) := by
        rw [show lNIn (opCore p G) (2 * n + 3)
              = lRelIn (opCore p G) (lNIn (opCore p G) (2 * n + 2)) from lNIn_succ _ _,
          show lNIn (S : Subgroup G) (2 * n + 3)
              = lRelIn (S : Subgroup G) (lNIn (S : Subgroup G) (2 * n + 2)) from lNIn_succ _ _]
        exact (lRelIn_anti_right ha).trans (lRelIn_mono_left hT_le_S _)
      refine ⟨?_, ?_, ?_⟩
      · rw [show 2 * (n + 1) = 2 * n + 2 from by ring]; exact ha
      · rw [show 2 * (n + 1) = 2 * n + 2 from by ring]; exact hb
      · rw [show 2 * (n + 1) + 1 = 2 * n + 3 from by ring]; exact hc
theorem b3_chain [Finite G] {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    (hsolv : Group.IsSolvable G) (hodd : Odd (Nat.card G))
    (hOp' : oPiCore {q | q ≠ p} G = ⊥) (S : Sylow p G) :
    lStarIn (S : Subgroup G) ≤ lStarIn (opCore p G) ∧
      lStarIn (opCore p G) ≤ lOddIn (opCore p G) ∧
      lOddIn (opCore p G) ≤ lOddIn (S : Subgroup G) := by
  obtain ⟨k1, hk1⟩ := exists_lStarIn_eq (S : Subgroup G)
  obtain ⟨k2, hk2⟩ := exists_lStarIn_eq (opCore p G)
  obtain ⟨k3, hk3⟩ := exists_lOddIn_eq (opCore p G)
  obtain ⟨k4, hk4⟩ := exists_lOddIn_eq (S : Subgroup G)
  set K := max (max k1 k2) (max k3 k4) with hK
  obtain ⟨hSS, _, hTS⟩ := b3_interleave hp_odd hsolv hodd hOp' S K
  refine ⟨?_, lStarIn_le_lOddIn (opCore p G), ?_⟩
  · rw [hk1 K (le_trans (le_max_left _ _) (le_max_left _ _)),
      hk2 K (le_trans (le_max_right _ _) (le_max_left _ _))]
    exact hSS
  · rw [hk3 K (le_trans (le_max_left _ _) (le_max_right _ _)),
      hk4 K (le_trans (le_max_right _ _) (le_max_right _ _))]
    exact hTS
def zCenterLOdd (H : Subgroup G) : Subgroup G :=
  (Subgroup.center (lOddIn H : Subgroup G)).map (lOddIn H).subtype
theorem zz170 (H : Subgroup G) : zCenterLOdd H ≤ (lOddIn H : Subgroup G) :=
  Subgroup.map_subtype_le _
theorem zz98 (H : Subgroup G) :
    zCenterLOdd H = Subgroup.centralizer (lOddIn H : Set G) ⊓ (lOddIn H : Subgroup G) := by
  refine le_antisymm (le_inf ?_ (zz170 H)) ?_
  · rintro g hg
    obtain ⟨z, hz_center, rfl⟩ := Subgroup.mem_map.mp hg
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    have hw := Subgroup.mem_center_iff.mp hz_center ⟨h, hh⟩
    have hco := congrArg (Subtype.val) hw
    push_cast at hco
    exact hco
  · intro g hg
    rw [Subgroup.mem_inf, Subgroup.mem_centralizer_iff] at hg
    obtain ⟨hg_cent, hg_mem⟩ := hg
    refine ⟨⟨g, hg_mem⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_center_iff]
    intro w
    apply Subtype.ext
    push_cast
    exact hg_cent (w : G) w.2
theorem zz116 (H : Subgroup G) :
    IsMulCommutative ↥(zCenterLOdd H) := by
  refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
  have hle : zCenterLOdd H ≤ Subgroup.centralizer (lOddIn H : Set G) := by
    rw [zz98]; exact inf_le_left
  have ha_cent : (a : G) ∈ Subgroup.centralizer (lOddIn H : Set G) := hle a.2
  have hb_mem : (b : G) ∈ (lOddIn H : Subgroup G) := zz170 H b.2
  rw [Subgroup.mem_centralizer_iff] at ha_cent
  exact (ha_cent (b : G) hb_mem).symm
theorem zz40 [Finite G] {p : ℕ} [Fact p.Prime]
    (hp_odd : p ≠ 2) (hsolv : Group.IsSolvable G) (hodd : Odd (Nat.card G))
    (hOp' : oPiCore {q | q ≠ p} G = ⊥) (S : Sylow p G) :
    zCenterLOdd (S : Subgroup G) ≤ zCenterLOdd (opCore p G) := by
  obtain ⟨hSS, hST, hTS⟩ := b3_chain hp_odd hsolv hodd hOp' S
  have hZ_cent_LS : zCenterLOdd (S : Subgroup G)
      ≤ Subgroup.centralizer (lOddIn (S : Subgroup G) : Set G) := by
    rw [zz98]; exact inf_le_left
  have hZ_le_S : zCenterLOdd (S : Subgroup G) ≤ (S : Subgroup G) :=
    (zz170 (S : Subgroup G)).trans (lOddIn_le_self (S : Subgroup G))
  have hZ_cent_LstarS : zCenterLOdd (S : Subgroup G)
      ≤ Subgroup.centralizer (lStarIn (S : Subgroup G) : Set G) :=
    hZ_cent_LS.trans (Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr (lStarIn_le_lOddIn _)))
  have hZ_le_LstarS : zCenterLOdd (S : Subgroup G) ≤ lStarIn (S : Subgroup G) :=
    (le_inf hZ_cent_LstarS hZ_le_S).trans (zc137 S.isPGroup')
  have hZ_le_LT : zCenterLOdd (S : Subgroup G) ≤ lOddIn (opCore p G) :=
    (hZ_le_LstarS.trans hSS).trans hST
  have hZ_cent_LT : zCenterLOdd (S : Subgroup G)
      ≤ Subgroup.centralizer (lOddIn (opCore p G) : Set G) :=
    hZ_cent_LS.trans (Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr hTS))
  rw [zz98 (opCore p G)]
  exact le_inf hZ_cent_LT hZ_le_LT
theorem lOddIn_map_equiv (φ : G ≃* G) {H : Subgroup G} (hH : H.map φ.toMonoidHom = H) :
    (lOddIn H).map φ.toMonoidHom = lOddIn H := by
  change (⨅ n, lNIn H (2 * n + 1)).map φ.toMonoidHom = ⨅ n, lNIn H (2 * n + 1)
  rw [Subgroup.map_iInf φ.toMonoidHom φ.injective]
  exact iInf_congr fun n => lNIn_map_equiv φ hH (2 * n + 1)
theorem zm99 {K : Subgroup G} {g : G} :
    K.map (MulAut.conj g).toMonoidHom = K ↔ g ∈ Subgroup.normalizer (K : Set G) := by
  rw [Subgroup.mem_set_normalizer_iff]
  constructor
  · intro hmap h
    constructor
    · intro hh
      have hm : (MulAut.conj g).toMonoidHom h ∈ K.map (MulAut.conj g).toMonoidHom :=
        Subgroup.mem_map_of_mem _ hh
      rw [hmap] at hm
      simpa [MulAut.conj_apply] using hm
    · intro hh
      have hm : g * h * g⁻¹ ∈ K.map (MulAut.conj g).toMonoidHom := by rw [hmap]; exact hh
      obtain ⟨y, hy, hxy⟩ := hm
      have hyh : y = h := mul_left_cancel (mul_right_cancel hxy)
      rwa [← hyh]
  · intro hnorm
    ext x
    simp only [Subgroup.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hnorm y).mp hy
    · intro hx
      have he : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
      refine ⟨g⁻¹ * x * g, ?_, he⟩
      rw [← SetLike.mem_coe, hnorm (g⁻¹ * x * g), he]
      exact hx
theorem zn90 (H : Subgroup G) :
    Subgroup.normalizer (H : Set G) ≤ Subgroup.normalizer (lOddIn H : Set G) := by
  intro g hg
  exact zm99.mp
    (lOddIn_map_equiv (MulAut.conj g) (zm99.mpr hg))
theorem zn18
    {H : Type*} [Group H] {K : Subgroup H} {W : Subgroup ↥K} [W.Characteristic] :
    Subgroup.normalizer (K : Set H) ≤ Subgroup.normalizer ((W.map K.subtype) : Set H) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  set cg : ↥K ≃* ↥K := K.normalizerMonoidHom (⟨g, hg⟩ : ↥(Subgroup.normalizer K)) with hcg_def
  have hWfix : W.map (cg : ↥K →* ↥K) = W :=
    (Subgroup.characteristic_iff_map_eq.mp ‹W.Characteristic›) cg
  have hcg_apply : ∀ w : ↥K, ((cg w : ↥K) : H) = g * (w : H) * g⁻¹ := fun w => rfl
  have hcg_symm_apply : ∀ w : ↥K, ((cg.symm w : ↥K) : H) = g⁻¹ * (w : H) * g := by
    intro w
    have h := hcg_apply (cg.symm w)
    rw [cg.apply_symm_apply] at h
    rw [h]; group
  intro y
  simp only [Subgroup.mem_map, Subgroup.coe_subtype]
  constructor
  · rintro ⟨w, hwW, rfl⟩
    refine ⟨cg w, ?_, ?_⟩
    · rw [← hWfix]; exact ⟨w, hwW, rfl⟩
    · rw [hcg_apply]
  · rintro ⟨w, hwW, hyeq⟩
    refine ⟨cg.symm w, ?_, ?_⟩
    · rw [← hWfix] at hwW
      obtain ⟨w', hw'W, hw'eq⟩ := hwW
      have : cg.symm w = w' := by rw [← hw'eq]; exact cg.symm_apply_apply w'
      rw [this]; exact hw'W
    · rw [hcg_symm_apply, hyeq]; group
private theorem zr117 [Finite G] {Q N : Subgroup G} [N.Normal] :
    (Q ⊓ N).relIndex N = Q.relIndex (Q ⊔ N) := by
  have hpos : 0 < N.relIndex Q :=
    Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := N.subgroupOf Q))
  apply Nat.eq_of_mul_eq_mul_right hpos
  have e1 : (Q ⊓ N).relIndex N * N.relIndex (Q ⊔ N) = (Q ⊓ N).relIndex (Q ⊔ N) :=
    Subgroup.relIndex_mul_relIndex (Q ⊓ N) N (Q ⊔ N) inf_le_right le_sup_right
  have e2 : (Q ⊓ N).relIndex Q * Q.relIndex (Q ⊔ N) = (Q ⊓ N).relIndex (Q ⊔ N) :=
    Subgroup.relIndex_mul_relIndex (Q ⊓ N) Q (Q ⊔ N) inf_le_left le_sup_left
  rw [Subgroup.relIndex_sup_right] at e1
  rw [Subgroup.inf_relIndex_left] at e2
  rw [e1, ← e2]; ring
noncomputable def normalInf_isSylow {p : ℕ} [Fact p.Prime] [Finite G]
    {N : Subgroup G} [N.Normal] (Q : Sylow p G) : Sylow p ↥N :=
  (show IsPGroup p (((Q : Subgroup G) ⊓ N).subgroupOf N) from Q.2.to_inf_left.comap_subtype).toSylow
    (by
      change ¬ p ∣ ((Q : Subgroup G) ⊓ N).relIndex N
      rw [zr117]
      exact fun h => Q.not_dvd_index (h.trans (Subgroup.relIndex_dvd_index_of_le le_sup_left)))
theorem zn171 {p : ℕ} [Fact p.Prime] [Finite G]
    {N : Subgroup G} [N.Normal] (Q : Sylow p G) :
    ((normalInf_isSylow (N := N) Q : Sylow p ↥N) : Subgroup ↥N)
      = ((Q : Subgroup G) ⊓ N).subgroupOf N :=
  rfl
theorem zz51 [Finite G] {p : ℕ} [Fact p.Prime]
    (hp_odd : p ≠ 2) (hsolv : Group.IsSolvable G) (hodd : Odd (Nat.card G))
    (hOp' : oPiCore {q | q ≠ p} G = ⊥) (S : Sylow p G) :
    (zCenterLOdd (S : Subgroup G)).Normal := by
  have hZ_le_Y : zCenterLOdd (S : Subgroup G) ≤ zCenterLOdd (opCore p G) :=
    zz40 hp_odd hsolv hodd hOp' S
  have hLT_char : (lOddIn (opCore p G)).Characteristic :=
    zl39 (opCore.characteristic p G)
  have hLT_normal : (lOddIn (opCore p G)).Normal := inferInstance
  have hY_normal : (zCenterLOdd (opCore p G)).Normal := by
    unfold zCenterLOdd; infer_instance
  set Y := zCenterLOdd (opCore p G) with hY_def
  have hC₀_normal : (Subgroup.centralizer (Y : Set G)).Normal := inferInstance
  have hC_normal :
      ((opCore p (G ⧸ Subgroup.centralizer (Y : Set G))).comap
        (QuotientGroup.mk' (Subgroup.centralizer (Y : Set G)))).Normal := inferInstance
  set C := (opCore p (G ⧸ Subgroup.centralizer (Y : Set G))).comap
    (QuotientGroup.mk' (Subgroup.centralizer (Y : Set G))) with hC_def
  set CapS := C ⊓ (S : Subgroup G) with hCapS_def
  have hY_le_T : Y ≤ opCore p G :=
    (zz170 (opCore p G)).trans (lOddIn_le_self (opCore p G))
  have hY_le_S : Y ≤ (S : Subgroup G) := hY_le_T.trans (opCore_le S)
  have hY_pg : IsPGroup p ↥Y := (opCore_isPGroup p G).to_le hY_le_T
  have hY_comm : IsMulCommutative ↥Y := zz116 (opCore p G)
  have hS_norm_Y : (S : Subgroup G) ≤ Subgroup.normalizer (Y : Set G) :=
    le_top.trans_eq (Subgroup.normalizer_eq_top_iff.mpr hY_normal).symm
  have hY_le_LstarS : Y ≤ lStarIn (S : Subgroup G) := by
    obtain ⟨k, hk⟩ := exists_lStarIn_eq (S : Subgroup G)
    have hpos : 0 < 2 * max k 1 := by have := le_max_right k 1; omega
    rw [hk (max k 1) (le_max_left _ _)]
    exact abelian_le_lNIn hY_comm hY_le_S hS_norm_Y hpos
  have hX : lOddIn (S : Subgroup G) ≤ ⨆ A ∈ {A : Subgroup G | IsMulCommutative ↥A ∧
      IsPGroup p ↥A ∧ Y ≤ Subgroup.normalizer (A : Set G)}, A := by
    rw [← lRelIn_lStarIn (S : Subgroup G)]
    exact zl80 S.isPGroup' hY_le_LstarS
  have hmap := thmA5_part1 hp_odd hsolv hodd (P := Y) hY_pg hX
  have hL_le_C : lOddIn (S : Subgroup G) ≤ C := Subgroup.map_le_iff_le_comap.mp hmap
  have hLeq : lOddIn CapS = lOddIn (S : Subgroup G) :=
    zl89 (H := CapS) (H₀ := (S : Subgroup G))
      (by rw [hCapS_def]; exact inf_le_right)
      (by rw [hCapS_def]; exact le_inf hL_le_C (lOddIn_le_self _))
  have hN : Subgroup.normalizer (CapS : Set G)
      ≤ Subgroup.normalizer (lOddIn (S : Subgroup G) : Set G) := by
    have h := zn90 CapS
    rwa [hLeq] at h
  have : Finite (Sylow p ↥C) := inferInstance
  have hQcs_map : ((normalInf_isSylow (N := C) S : Sylow p ↥C) : Subgroup ↥C).map C.subtype
      = CapS := by
    rw [zn171, Subgroup.subgroupOf_map_subtype, hCapS_def, inf_assoc, inf_idem,
      inf_comm]
  have hFr : Subgroup.normalizer (CapS : Set G) ⊔ C = ⊤ := by
    have h := Sylow.normalizer_sup_eq_top (normalInf_isSylow (N := C) S)
    rwa [hQcs_map] at h
  have hC_absorb : C ≤ Subgroup.centralizer (Y : Set G) ⊔ CapS := by
    intro c hc
    rw [hC_def, Subgroup.mem_comap] at hc
    have hle : opCore p (G ⧸ Subgroup.centralizer (Y : Set G))
        ≤ (S : Subgroup G).map (QuotientGroup.mk' (Subgroup.centralizer (Y : Set G))) := by
      have h := opCore_le (S.mapSurjective (QuotientGroup.mk'_surjective
        (Subgroup.centralizer (Y : Set G))))
      rwa [Sylow.coe_mapSurjective] at h
    obtain ⟨s, hsS, hs_eq⟩ := Subgroup.mem_map.mp (hle hc)
    have hsC : s ∈ C := by rw [hC_def, Subgroup.mem_comap, hs_eq]; exact hc
    have hcs : c * s⁻¹ ∈ Subgroup.centralizer (Y : Set G) := by
      have hker : (QuotientGroup.mk' (Subgroup.centralizer (Y : Set G))) (c * s⁻¹) = 1 := by
        rw [map_mul, map_inv, hs_eq, mul_inv_cancel]
      rwa [← QuotientGroup.ker_mk' (Subgroup.centralizer (Y : Set G)), MonoidHom.mem_ker]
    have hsCapS : s ∈ CapS := by rw [hCapS_def, Subgroup.mem_inf]; exact ⟨hsC, hsS⟩
    have hceq : c = (c * s⁻¹) * s := by group
    rw [hceq]; exact Subgroup.mul_mem_sup hcs hsCapS
  have hCabs : C ≤ Subgroup.centralizer (Y : Set G) ⊔ Subgroup.normalizer (CapS : Set G) :=
    hC_absorb.trans (sup_le_sup_left Subgroup.le_normalizer _)
  have hTop : Subgroup.centralizer (Y : Set G) ⊔ Subgroup.normalizer (CapS : Set G) = ⊤ := by
    rw [eq_top_iff, ← hFr]; exact sup_le le_sup_right hCabs
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hTop]
  refine sup_le ?_ ?_
  ·
    exact (Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr hZ_le_Y)).trans
      (Subgroup.centralizer_le_normalizer _)
  ·
    exact hN.trans (zn18
      (K := lOddIn (S : Subgroup G)) (W := Subgroup.center _))
end OddOrder.BG.AppB
end
section
namespace OddOrder.BG.AppB
open OddOrder.Isaacs.Ch01 OddOrder.Isaacs.Ch03
variable {G : Type*} [Group G]
private theorem lRelIn_map_le {G' : Type*} [Group G'] (φ : G ≃* G') (H X : Subgroup G) :
    (lRelIn H X).map φ.toMonoidHom ≤ lRelIn (H.map φ.toMonoidHom) (X.map φ.toMonoidHom) := by
  rw [Subgroup.map_le_iff_le_comap]
  refine lRelIn_le fun A hcomm hAH hnorm => ?_
  rw [← Subgroup.map_le_iff_le_comap]
  have := hcomm
  refine le_lRelIn inferInstance (Subgroup.map_mono hAH) ?_
  rw [← Subgroup.map_equiv_normalizer_eq A φ]
  exact Subgroup.map_mono hnorm
theorem lRelIn_map_equiv' {G' : Type*} [Group G'] (φ : G ≃* G') (H X : Subgroup G) :
    (lRelIn H X).map φ.toMonoidHom = lRelIn (H.map φ.toMonoidHom) (X.map φ.toMonoidHom) := by
  have hAB : ∀ K : Subgroup G, (K.map φ.toMonoidHom).map φ.symm.toMonoidHom = K := by
    intro K; rw [Subgroup.map_map]; simp
  have hBA : ∀ K : Subgroup G', (K.map φ.symm.toMonoidHom).map φ.toMonoidHom = K := by
    intro K; rw [Subgroup.map_map]; simp
  refine le_antisymm (lRelIn_map_le φ H X) ?_
  have h := lRelIn_map_le φ.symm (H.map φ.toMonoidHom) (X.map φ.toMonoidHom)
  rw [hAB, hAB] at h
  have h2 := Subgroup.map_mono (f := φ.toMonoidHom) h
  rwa [hBA] at h2
theorem lNIn_map_equiv' {G' : Type*} [Group G'] (φ : G ≃* G') (H : Subgroup G) :
    ∀ k, (lNIn H k).map φ.toMonoidHom = lNIn (H.map φ.toMonoidHom) k
  | 0 => by rw [lNIn_zero, lNIn_zero, Subgroup.map_bot]
  | (k + 1) => by
      rw [lNIn_succ H k, lNIn_succ (H.map φ.toMonoidHom) k,
        lRelIn_map_equiv' φ H (lNIn H k), lNIn_map_equiv' φ H k]
theorem lOddIn_map_equiv' {G' : Type*} [Group G'] (φ : G ≃* G') (H : Subgroup G) :
    (lOddIn H).map φ.toMonoidHom = lOddIn (H.map φ.toMonoidHom) := by
  change (⨅ n, lNIn H (2 * n + 1)).map φ.toMonoidHom = ⨅ n, lNIn (H.map φ.toMonoidHom) (2 * n + 1)
  rw [Subgroup.map_iInf φ.toMonoidHom φ.injective]
  exact iInf_congr fun n => lNIn_map_equiv' φ H (2 * n + 1)
theorem zl172 {H : Subgroup G} (X : Subgroup G) (hX : X ≤ H) :
    lRelIn H X = (lRelIn (⊤ : Subgroup ↥H) (X.subgroupOf H)).map H.subtype := by
  refine le_antisymm (lRelIn_le fun A hcomm hAH hnorm => ?_) ?_
  · have hAeq : A = (A.subgroupOf H).map H.subtype := by
      rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hAH]
    rw [hAeq]
    refine Subgroup.map_mono ?_
    have := hcomm
    refine le_lRelIn (Subgroup.comap_injective_isMulCommutative A H.subtype_injective) le_top ?_
    rw [← Subgroup.subgroupOf_normalizer_eq hAH]
    exact Subgroup.comap_mono hnorm
  · rw [Subgroup.map_le_iff_le_comap]
    refine lRelIn_le fun B hcomm hBH hnorm => ?_
    rw [← Subgroup.map_le_iff_le_comap]
    have := hcomm
    have hBsub : B.map H.subtype ≤ H := Subgroup.map_subtype_le B
    refine le_lRelIn inferInstance hBsub ?_
    have hBB : (B.map H.subtype).subgroupOf H = B :=
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective B
    have hnorm' : X.subgroupOf H
        ≤ (Subgroup.normalizer (↑(B.map H.subtype) : Set G)).subgroupOf H := by
      rw [Subgroup.subgroupOf_normalizer_eq hBsub, hBB]; exact hnorm
    have h2 := Subgroup.map_mono (f := H.subtype) hnorm'
    rw [Subgroup.subgroupOf_map_subtype, Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hX] at h2
    exact h2.trans inf_le_left
theorem zl196 (H : Subgroup G) :
    ∀ k, lNIn H k = (lNIn (⊤ : Subgroup ↥H) k).map H.subtype
  | 0 => by rw [lNIn_zero, lNIn_zero, Subgroup.map_bot]
  | (k + 1) => by
      have hmm : ((lNIn (⊤ : Subgroup ↥H) k).map H.subtype).subgroupOf H
          = lNIn (⊤ : Subgroup ↥H) k :=
        Subgroup.comap_map_eq_self_of_injective H.subtype_injective _
      rw [lNIn_succ H k, lNIn_succ (⊤ : Subgroup ↥H) k, zl196 H k,
        zl172 ((lNIn (⊤ : Subgroup ↥H) k).map H.subtype)
          (Subgroup.map_subtype_le _), hmm]
theorem zl173 (H : Subgroup G) :
    lOddIn H = (lOddIn (⊤ : Subgroup ↥H)).map H.subtype := by
  change (⨅ n, lNIn H (2 * n + 1)) = (⨅ n, lNIn (⊤ : Subgroup ↥H) (2 * n + 1)).map H.subtype
  rw [Subgroup.map_iInf H.subtype H.subtype_injective]
  exact iInf_congr fun n => zl196 H (2 * n + 1)
theorem zl197 {G' : Type*} [Group G'] (f : G →* G') {H : Subgroup G}
    (hf : Function.Injective (f.comp H.subtype)) :
    (lOddIn H).map f = lOddIn (H.map f) := by
  have hrange : (f.comp H.subtype).range = H.map f := by
    rw [← MonoidHom.map_range, Subgroup.range_subtype]
  set e : ↥H ≃* ↥(H.map f) :=
    (MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hrange) with he_def
  have he : ∀ x : ↥H, ((e x : ↥(H.map f)) : G') = f (x : G) := by
    intro x
    rw [he_def]
    simp [MonoidHom.ofInjective_apply, MulEquiv.subgroupCongr_apply]
  have hcomp : f.comp H.subtype = (H.map f).subtype.comp e.toMonoidHom := by
    ext x; simpa using (he x).symm
  have hetop : (⊤ : Subgroup ↥H).map e.toMonoidHom = ⊤ := by
    rw [← MonoidHom.range_eq_map]; exact MonoidHom.range_eq_top.mpr e.surjective
  calc (lOddIn H).map f
      = ((lOddIn (⊤ : Subgroup ↥H)).map H.subtype).map f := by rw [zl173]
    _ = (lOddIn (⊤ : Subgroup ↥H)).map (f.comp H.subtype) := by rw [Subgroup.map_map]
    _ = (lOddIn (⊤ : Subgroup ↥H)).map ((H.map f).subtype.comp e.toMonoidHom) := by rw [hcomp]
    _ = ((lOddIn (⊤ : Subgroup ↥H)).map e.toMonoidHom).map (H.map f).subtype := by
          rw [Subgroup.map_map]
    _ = (lOddIn ((⊤ : Subgroup ↥H).map e.toMonoidHom)).map (H.map f).subtype := by
          rw [lOddIn_map_equiv']
    _ = (lOddIn (⊤ : Subgroup ↥(H.map f))).map (H.map f).subtype := by rw [hetop]
    _ = lOddIn (H.map f) := (zl173 (H.map f)).symm
theorem zm198 {G' : Type*} [Group G'] (f : G →* G') {L : Subgroup G}
    (hf : Function.Injective (f.comp L.subtype)) :
    (Subgroup.centralizer (L : Set G) ⊓ L).map f
      = Subgroup.centralizer ((L.map f : Subgroup G') : Set G') ⊓ L.map f := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_inf] at hx
    obtain ⟨hxc, hxL⟩ := hx
    rw [Subgroup.mem_inf]
    refine ⟨Subgroup.mem_centralizer_iff.mpr ?_, Subgroup.mem_map_of_mem f hxL⟩
    rintro m hm
    rw [SetLike.mem_coe, Subgroup.mem_map] at hm
    obtain ⟨l, hl, rfl⟩ := hm
    rw [← map_mul, ← map_mul, Subgroup.mem_centralizer_iff.mp hxc l (SetLike.mem_coe.mpr hl)]
  · rintro hy
    rw [Subgroup.mem_inf] at hy
    obtain ⟨hy_cent, x, hxL, rfl⟩ := hy
    rw [Subgroup.mem_map]
    refine ⟨x, ?_, rfl⟩
    rw [Subgroup.mem_inf]
    refine ⟨Subgroup.mem_centralizer_iff.mpr fun l hl => ?_, hxL⟩
    have hc := Subgroup.mem_centralizer_iff.mp hy_cent (f l)
      (SetLike.mem_coe.mpr (Subgroup.mem_map_of_mem f (SetLike.mem_coe.mp hl)))
    rw [← map_mul, ← map_mul] at hc
    have hlxL : l * x ∈ L := L.mul_mem (SetLike.mem_coe.mp hl) hxL
    have hxlL : x * l ∈ L := L.mul_mem hxL (SetLike.mem_coe.mp hl)
    exact Subtype.ext_iff.mp (hf (a₁ := ⟨l * x, hlxL⟩) (a₂ := ⟨x * l, hxlL⟩) hc)
theorem zm150 {G' : Type*} [Group G'] (f : G →* G') {H : Subgroup G}
    (hf : Function.Injective (f.comp H.subtype)) :
    (zCenterLOdd H).map f = zCenterLOdd (H.map f) := by
  have hfL : Function.Injective (f.comp (lOddIn H).subtype) := by
    have heq : f.comp (lOddIn H).subtype
        = (f.comp H.subtype).comp (Subgroup.inclusion (lOddIn_le_self H)) := by
      ext x; rfl
    rw [heq]; exact hf.comp (Subgroup.inclusion_injective _)
  rw [zz98, zz98,
    zm198 f hfL, zl197 f hf]
theorem zz91 [Finite G] {p : ℕ} [Fact p.Prime]
    (hp_odd : p ≠ 2) (hsolv : Group.IsSolvable G) (hodd : Odd (Nat.card G)) (S : Sylow p G) :
    (zCenterLOdd (S : Subgroup G) ⊔ oPiCore {q | q ≠ p} G).Normal := by
  have : Group.IsSolvable G := hsolv
  set N := oPiCore {q | q ≠ p} G with hN_def
  have hN_normal : N.Normal := by rw [hN_def]; infer_instance
  have hSN : (↑S : Subgroup G) ⊓ N = ⊥ := by
    have hpg : IsPGroup p ↥((↑S : Subgroup G) ⊓ N) := S.2.to_inf_left
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hpg
    have hdvd : Nat.card ↥((↑S : Subgroup G) ⊓ N) ∣ Nat.card ↥N := by
      rw [← Nat.card_congr
        (Subgroup.subgroupOfEquivOfLe (inf_le_right : (↑S : Subgroup G) ⊓ N ≤ N)).toEquiv]
      exact Subgroup.card_subgroup_dvd_card _
    have hpN : ¬ p ∣ Nat.card ↥N := fun hd =>
      (OddOrder.Isaacs.Ch03.oPiCore.isPiGroup {q | q ≠ p} p
        (Nat.mem_primeFactors.mpr ⟨Fact.out, hd, Nat.card_pos.ne'⟩)) rfl
    rw [Subgroup.eq_bot_iff_card, hk]
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0, pow_zero]
    · exact absurd (dvd_trans (dvd_pow_self p hkpos.ne') (hk ▸ hdvd)) hpN
  have hinj : Function.Injective ((QuotientGroup.mk' N).comp (↑S : Subgroup G).subtype) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hxN : (x : G) ∈ N := by rw [← QuotientGroup.ker_mk' N]; exact hx
    have hxSN : (x : G) ∈ (↑S : Subgroup G) ⊓ N := ⟨x.2, hxN⟩
    rw [hSN, Subgroup.mem_bot] at hxSN
    exact Subtype.ext hxSN
  set Sbar : Sylow p (G ⧸ N) := S.mapSurjective (QuotientGroup.mk'_surjective N) with hSbar_def
  have hSbar_coe : (↑Sbar : Subgroup (G ⧸ N)) = (↑S : Subgroup G).map (QuotientGroup.mk' N) := rfl
  have hoddbar : Odd (Nat.card (G ⧸ N)) := by
    obtain ⟨c, hc⟩ := N.index_dvd_card
    rw [hc] at hodd
    exact (Nat.odd_mul.mp hodd).1
  have hZbar : (zCenterLOdd (↑Sbar : Subgroup (G ⧸ N))).Normal :=
    zz51 hp_odd inferInstance hoddbar
      (zo108 {q | q ≠ p}) Sbar
  have hcov : (zCenterLOdd (↑S : Subgroup G)).map (QuotientGroup.mk' N)
      = zCenterLOdd (↑Sbar : Subgroup (G ⧸ N)) := by
    rw [hSbar_coe]; exact zm150 (QuotientGroup.mk' N) hinj
  have hassemble : zCenterLOdd (↑S : Subgroup G) ⊔ N
      = (zCenterLOdd (↑Sbar : Subgroup (G ⧸ N))).comap (QuotientGroup.mk' N) := by
    rw [← hcov, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
  rw [hassemble]
  exact hZbar.comap (QuotientGroup.mk' N)
end OddOrder.BG.AppB
end
section
namespace OddOrder.BG.Ch2.S08
open OddOrder.GroupTheory
open OddOrder.Isaacs
open scoped Pointwise
variable {G : Type*} [Group G]
def fittingInG (M : Subgroup G) : Subgroup G :=
  (Ch01.fitting ↥M).map M.subtype
theorem fittingInG_le (M : Subgroup G) : fittingInG M ≤ M :=
  Subgroup.map_subtype_le _
end OddOrder.BG.Ch2.S08
end
section
namespace OddOrder.BG.Ch2.S08
open OddOrder.GroupTheory
open OddOrder.Isaacs
open scoped Pointwise
variable {G : Type*} [Group G]
theorem zn45 [Finite G] (hG : IsMinimalSimpleOdd G)
    {M L : Subgroup G} (hM : M ∈ maximalSubgroups G) (hLM : (L.subgroupOf M).Normal)
    (hLne : L ≠ ⊥) (hLleM : L ≤ M) :
    Subgroup.normalizer (L : Set G) = M := by
  have : IsSimpleGroup G := hG.simple
  have hMco : IsCoatom M := zm174.mp hM
  have hMleN : M ≤ Subgroup.normalizer (L : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hLleM).mp hLM
  have hNne : Subgroup.normalizer (L : Set G) ≠ ⊤ := by
    intro hNtop
    have hLnormal : L.Normal := Subgroup.normalizer_eq_top_iff.mp hNtop
    rcases hLnormal.eq_bot_or_eq_top with hLbot | hLtop
    · exact hLne hLbot
    · have htop_le_M : ⊤ ≤ M := by
        rw [← hLtop]
        exact hLleM
      exact hMco.lt_top.ne (eq_top_iff.mpr htop_le_M)
  have hNleM : Subgroup.normalizer (L : Set G) ≤ M :=
    (isCoatom_iff_ge_of_le.mp hMco).2 _ hNne hMleN
  exact le_antisymm hNleM hMleN
end OddOrder.BG.Ch2.S08
end
section
namespace OddOrder.BG.Ch2.S08
open OddOrder.GroupTheory
open OddOrder.Isaacs
open scoped Pointwise
variable {G : Type*} [Group G]
theorem zz70
    {X : Type*} [Group X] [Finite X] {p : ℕ} [Fact p.Prime] [Nontrivial X]
    (hX : IsPGroup p X) :
    OddOrder.BG.AppB.zCenterLOdd (⊤ : Subgroup X) ≠ ⊥ := by
  have hL_ne : OddOrder.BG.AppB.lOddIn (⊤ : Subgroup X) ≠ ⊥ :=
    OddOrder.BG.AppB.lOddIn_ne_bot hX
  have hL_pg : IsPGroup p (OddOrder.BG.AppB.lOddIn (⊤ : Subgroup X)) :=
    hX.to_subgroup _
  have hL_nontriv : Nontrivial ↥(OddOrder.BG.AppB.lOddIn (⊤ : Subgroup X)) :=
    (Subgroup.nontrivial_iff_ne_bot _).mpr hL_ne
  have hcenter_ne :
      Subgroup.center (OddOrder.BG.AppB.lOddIn (⊤ : Subgroup X) : Subgroup X) ≠ ⊥ :=
    (Subgroup.nontrivial_iff_ne_bot _).mp hL_pg.center_nontrivial
  intro hZ
  rw [OddOrder.BG.AppB.zCenterLOdd] at hZ
  exact hcenter_ne ((Subgroup.map_eq_bot_iff_of_injective
    (Subgroup.center (OddOrder.BG.AppB.lOddIn (⊤ : Subgroup X) : Subgroup X))
    (OddOrder.BG.AppB.lOddIn (⊤ : Subgroup X)).subtype_injective).mp hZ)
theorem zz100 [Finite G]
    {p : ℕ} [Fact p.Prime] {H : Subgroup G} (hHp : IsPGroup p H) (hH_ne : H ≠ ⊥) :
    OddOrder.BG.AppB.zCenterLOdd H ≠ ⊥ := by
  have hH_nontriv : Nontrivial ↥H := (Subgroup.nontrivial_iff_ne_bot H).mpr hH_ne
  have htop_ne : OddOrder.BG.AppB.zCenterLOdd (⊤ : Subgroup ↥H) ≠ ⊥ :=
    zz70 (X := ↥H) hHp
  have hinj : Function.Injective (H.subtype.comp (⊤ : Subgroup ↥H).subtype) := by
    intro x y hxy
    exact Subtype.ext (H.subtype_injective hxy)
  have hmap := OddOrder.BG.AppB.zm150
    (G := ↥H) (G' := G) H.subtype (H := (⊤ : Subgroup ↥H)) hinj
  have htop_map : ((⊤ : Subgroup ↥H).map H.subtype) = H := by
    rw [← MonoidHom.range_eq_map, H.range_subtype]
  rw [htop_map] at hmap
  intro hbot
  have hmap_bot : (OddOrder.BG.AppB.zCenterLOdd (⊤ : Subgroup ↥H)).map H.subtype = ⊥ := by
    rw [hmap, hbot]
  exact htop_ne ((Subgroup.map_eq_bot_iff_of_injective _ H.subtype_injective).mp hmap_bot)
theorem zn54 (H : Subgroup G) :
    Subgroup.normalizer (H : Set G) ≤
      Subgroup.normalizer (OddOrder.BG.AppB.zCenterLOdd H : Set G) := by
  intro g hg
  have hHmap : H.map (MulAut.conj g).toMonoidHom = H :=
    OddOrder.BG.AppB.zm99.mpr hg
  have hinj : Function.Injective ((MulAut.conj g).toMonoidHom.comp H.subtype) :=
    (MulAut.conj g).injective.comp H.subtype_injective
  have hmap : (OddOrder.BG.AppB.zCenterLOdd H).map (MulAut.conj g).toMonoidHom =
      OddOrder.BG.AppB.zCenterLOdd (H.map (MulAut.conj g).toMonoidHom) :=
    OddOrder.BG.AppB.zm150
      (G := G) (G' := G) (MulAut.conj g).toMonoidHom (H := H) hinj
  have hZmap : (OddOrder.BG.AppB.zCenterLOdd H).map (MulAut.conj g).toMonoidHom =
      OddOrder.BG.AppB.zCenterLOdd H := by
    calc
      (OddOrder.BG.AppB.zCenterLOdd H).map (MulAut.conj g).toMonoidHom
          = OddOrder.BG.AppB.zCenterLOdd (H.map (MulAut.conj g).toMonoidHom) := hmap
      _ = OddOrder.BG.AppB.zCenterLOdd H := by rw [hHmap]
  exact OddOrder.BG.AppB.zm99.mp hZmap
theorem zn24 {H : Subgroup G} (K : Subgroup ↥H) :
    Subgroup.normalizer ((K.map H.subtype) : Set G) ≤
      Subgroup.normalizer (((OddOrder.BG.AppB.zCenterLOdd K).map H.subtype) : Set G) := by
  have hinj : Function.Injective (H.subtype.comp K.subtype) := by
    intro x y hxy
    exact K.subtype_injective (H.subtype_injective hxy)
  have hZmap :
      (OddOrder.BG.AppB.zCenterLOdd K).map H.subtype =
        OddOrder.BG.AppB.zCenterLOdd (K.map H.subtype) :=
    OddOrder.BG.AppB.zm150
      (G := ↥H) (G' := G) H.subtype (H := K) hinj
  simpa [hZmap] using zn54 (K.map H.subtype)
theorem zz1
    [Finite G] (hG : IsMinimalSimpleOdd G) {H : Subgroup G} {p : ℕ} [Fact p.Prime]
    (hp_dvd_G : p ∣ Nat.card G) (R : Sylow p ↥H) (hH_solvable : Group.IsSolvable ↥H)
    (hOpBot : opiCoreInG ({p} : Set ℕ)ᶜ H = ⊥) :
    (((OddOrder.BG.AppB.zCenterLOdd (R : Subgroup ↥H)).map H.subtype).subgroupOf H).Normal := by
  have hp_odd_prop : Odd p := hG.odd.of_dvd_nat hp_dvd_G
  have hp_odd : p ≠ 2 := by
    rintro rfl
    rw [Nat.odd_iff] at hp_odd_prop
    omega
  have hoddH : Odd (Nat.card ↥H) :=
    hG.odd.of_dvd_nat (Subgroup.card_subgroup_dvd_card H)
  have hmap_bot : (Ch03.oPiCore (({p} : Set ℕ)ᶜ) ↥H).map H.subtype = ⊥ := by
    simpa [opiCoreInG] using hOpBot
  have hcore_bot_compl : Ch03.oPiCore (({p} : Set ℕ)ᶜ) ↥H = ⊥ :=
    (Subgroup.map_eq_bot_iff_of_injective
      (Ch03.oPiCore (({p} : Set ℕ)ᶜ) ↥H) H.subtype_injective).mp hmap_bot
  have hcore_bot : Ch03.oPiCore {q | q ≠ p} ↥H = ⊥ := hcore_bot_compl
  have hZ_norm_H : (OddOrder.BG.AppB.zCenterLOdd (R : Subgroup ↥H)).Normal := by
    have h := OddOrder.BG.AppB.zz91 hp_odd hH_solvable hoddH R
    rwa [hcore_bot, sup_bot_eq] at h
  have hH_norm_Z : H ≤ Subgroup.normalizer
      (((OddOrder.BG.AppB.zCenterLOdd (R : Subgroup ↥H)).map H.subtype) : Set G) := by
    have h1 : (Subgroup.normalizer (OddOrder.BG.AppB.zCenterLOdd (R : Subgroup ↥H) : Set ↥H)).map
        H.subtype ≤ Subgroup.normalizer
          (((OddOrder.BG.AppB.zCenterLOdd (R : Subgroup ↥H)).map H.subtype) : Set G) :=
      Subgroup.le_normalizer_map H.subtype
    rw [Subgroup.normalizer_eq_top_iff.mpr hZ_norm_H] at h1
    have htop_map : (⊤ : Subgroup ↥H).map H.subtype = H := by
      rw [← MonoidHom.range_eq_map, H.range_subtype]
    simpa [htop_map] using h1
  exact Subgroup.normal_subgroupOf_of_le_normalizer hH_norm_Z
theorem ze15 [Finite G]
    {p : ℕ} [Fact p.Prime] {H K : Subgroup G}
    (hKp : IsPGroup p K) (hKH : K ≤ H) (hidx : ¬ p ∣ (K.subgroupOf H).index) :
    ∃ R : Sylow p ↥H, (R : Subgroup ↥H).map H.subtype = K := by
  have hidx' : ¬ p ∣ (K.comap H.subtype).index := by
    rwa [Subgroup.comap_subtype]
  let R : Sylow p ↥H := (hKp.comap_subtype (K := H)).toSylow hidx'
  refine ⟨R, ?_⟩
  change ((hKp.comap_subtype (K := H)).toSylow hidx' : Subgroup ↥H).map H.subtype = K
  rw [(hKp.comap_subtype (K := H)).toSylow_coe hidx', Subgroup.comap_subtype,
    Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr hKH]
theorem zn29 [Finite G]
    {p : ℕ} [Fact p.Prime] {H K : Subgroup G}
    (hKp : IsPGroup p K) (hKH : K ≤ H)
    (hmax : ∀ L : Subgroup G, IsPGroup p L → K ≤ L → L ≤ H →
      Nat.card ↥L ≤ Nat.card ↥K) :
    ¬ p ∣ (K.subgroupOf H).index := by
  intro hidx
  have hKsub_p : IsPGroup p (K.subgroupOf H) :=
    hKp.of_equiv (Subgroup.subgroupOfEquivOfLe hKH).symm
  obtain ⟨S, hKS⟩ := hKsub_p.exists_le_sylow
  have hS_ne : (S : Subgroup ↥H) ≠ K.subgroupOf H := by
    intro hS
    have hnot : ¬ p ∣ (K.subgroupOf H).index := by
      simpa [hS] using S.not_dvd_index
    exact hnot hidx
  have hKsub_lt_S : K.subgroupOf H < (S : Subgroup ↥H) :=
    lt_of_le_of_ne hKS (fun h => hS_ne h.symm)
  have hcard_lt : Nat.card ↥(K.subgroupOf H) < Nat.card ↥(S : Subgroup ↥H) := by
    have hss : (K.subgroupOf H : Set ↥H) ⊂ ((S : Subgroup ↥H) : Set ↥H) :=
      SetLike.coe_ssubset_coe.mpr hKsub_lt_S
    exact Set.Finite.card_lt_card (Set.toFinite ((S : Subgroup ↥H) : Set ↥H)) hss
  have hK_le_Smap : K ≤ (S : Subgroup ↥H).map H.subtype := by
    rw [← Subgroup.map_subgroupOf_eq_of_le hKH]
    exact Subgroup.map_mono hKS
  have hSmap_p : IsPGroup p ((S : Subgroup ↥H).map H.subtype) :=
    S.isPGroup'.map H.subtype
  have hSmap_le_H : (S : Subgroup ↥H).map H.subtype ≤ H :=
    Subgroup.map_subtype_le _
  have hSmap_card_le_K :
      Nat.card ↥((S : Subgroup ↥H).map H.subtype) ≤ Nat.card ↥K :=
    hmax _ hSmap_p hK_le_Smap hSmap_le_H
  have hSmap_card :
      Nat.card ↥((S : Subgroup ↥H).map H.subtype) = Nat.card ↥(S : Subgroup ↥H) :=
    Subgroup.card_map_of_injective H.subtype_injective
  have hKsub_card : Nat.card ↥(K.subgroupOf H) = Nat.card ↥K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKH).toEquiv
  have hS_card_le_Ksub : Nat.card ↥(S : Subgroup ↥H) ≤ Nat.card ↥(K.subgroupOf H) := by
    rw [← hSmap_card, hKsub_card]
    exact hSmap_card_le_K
  exact (not_lt_of_ge hS_card_le_Ksub) hcard_lt
theorem zl81 [Finite G]
    {p : ℕ} [Fact p.Prime] {K L : Subgroup G}
    (hL : IsPGroup p L) (hKL : K < L) :
    K < L ⊓ Subgroup.normalizer (K : Set G) := by
  have : Group.IsNilpotent ↥L := hL.isNilpotent
  have hNC : NormalizerCondition ↥L := Group.normalizerCondition_of_isNilpotent (G := ↥L)
  have hK_le : K ≤ L := le_of_lt hKL
  have hsub_lt_top : K.subgroupOf L < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    rw [Subgroup.subgroupOf_eq_top] at htop
    exact (ne_of_lt hKL) (le_antisymm hK_le htop)
  have hlt := hNC (K.subgroupOf L) hsub_lt_top
  obtain ⟨t, ht_norm, ht_not⟩ := SetLike.exists_of_lt hlt
  rw [← Subgroup.subgroupOf_normalizer_eq hK_le, Subgroup.mem_subgroupOf] at ht_norm
  rw [Subgroup.mem_subgroupOf] at ht_not
  refine lt_of_le_of_ne (le_inf hK_le Subgroup.le_normalizer) ?_
  intro heq
  apply ht_not
  have hmem : (t : G) ∈ L ⊓ Subgroup.normalizer (K : Set G) := ⟨t.2, ht_norm⟩
  rw [← heq] at hmem
  exact hmem
theorem zc128 [Finite G]
    {M H : Subgroup G} {p : ℕ} [Fact p.Prime]
    (R : Sylow p ↥(H ⊓ M)) {L : Subgroup G}
    (hLp : IsPGroup p L)
    (hRL : (R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype ≤ L)
    (hLH : L ≤ H) (hLM : L ≤ M) :
    Nat.card ↥L ≤ Nat.card ↥((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) := by
  have hL_inf : L ≤ H ⊓ M := le_inf hLH hLM
  have hLsub_p : IsPGroup p (L.subgroupOf (H ⊓ M)) :=
    hLp.of_equiv (Subgroup.subgroupOfEquivOfLe hL_inf).symm
  have hR_le_Lsub : (R : Subgroup ↥(H ⊓ M)) ≤ L.subgroupOf (H ⊓ M) := by
    intro x hx
    rw [Subgroup.mem_subgroupOf]
    exact hRL ⟨x, hx, rfl⟩
  have hLsub_eq_R : L.subgroupOf (H ⊓ M) = (R : Subgroup ↥(H ⊓ M)) :=
    R.is_maximal' hLsub_p hR_le_Lsub
  have hLsub_card : Nat.card ↥(L.subgroupOf (H ⊓ M)) = Nat.card ↥L :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hL_inf).toEquiv
  have hRmap_card :
      Nat.card ↥((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) =
        Nat.card ↥(R : Subgroup ↥(H ⊓ M)) :=
    Subgroup.card_map_of_injective (H ⊓ M).subtype_injective
  rw [← hLsub_card, hLsub_eq_R, hRmap_card]
theorem zf20 [Finite G]
    {M H : Subgroup G} {p : ℕ} [Fact p.Prime]
    (R : Sylow p ↥(H ⊓ M))
    (hN_le_M : Subgroup.normalizer
      (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) ≤ M) :
    ∀ L : Subgroup G, IsPGroup p L →
      (R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype ≤ L → L ≤ H →
      Nat.card ↥L ≤ Nat.card ↥((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) := by
  intro L hLp hRL hLH
  by_cases hL_le_R : L ≤ (R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype
  · exact Subgroup.card_le_of_le hL_le_R
  · have hR_lt_L :
        (R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype < L :=
      lt_of_le_of_ne hRL (fun hEq => hL_le_R (le_of_eq hEq.symm))
    have hR_lt_LN := zl81 hLp hR_lt_L
    have hLN_p : IsPGroup p
        (L ⊓ Subgroup.normalizer
          (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) : Subgroup G) :=
      hLp.to_inf_left
    have hLN_le_H : L ⊓ Subgroup.normalizer
        (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) ≤ H :=
      inf_le_left.trans hLH
    have hLN_le_M : L ⊓ Subgroup.normalizer
        (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) ≤ M :=
      inf_le_right.trans hN_le_M
    have hLN_card_le_R :=
      zc128 R hLN_p hR_lt_LN.le hLN_le_H hLN_le_M
    have hcard_lt :
        Nat.card ↥((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) <
          Nat.card ↥(L ⊓ Subgroup.normalizer
            (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) : Subgroup G) := by
      have hss :
          (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype : Subgroup G) : Set G) ⊂
            ((L ⊓ Subgroup.normalizer
              (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) : Subgroup G) : Set G) :=
        SetLike.coe_ssubset_coe.mpr hR_lt_LN
      exact Set.Finite.card_lt_card (Set.toFinite
        ((L ⊓ Subgroup.normalizer
          (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) : Subgroup G) : Set G)) hss
    exact False.elim ((not_lt_of_ge hLN_card_le_R) hcard_lt)
theorem zn12 [Finite G]
    (hG : IsMinimalSimpleOdd G) {H : Subgroup G} (hH : H ∈ maximalSubgroups G)
    {K : Subgroup ↥H}
    (hZnorm : (((OddOrder.BG.AppB.zCenterLOdd K).map H.subtype).subgroupOf H).Normal)
    (hZne : (OddOrder.BG.AppB.zCenterLOdd K).map H.subtype ≠ ⊥) :
    Subgroup.normalizer (((OddOrder.BG.AppB.zCenterLOdd K).map H.subtype) : Set G) = H :=
  zn45 hG hH hZnorm hZne (Subgroup.map_subtype_le _)
noncomputable def sylowInfCard (p : ℕ) [Fact p.Prime] (K M : Subgroup G) : ℕ :=
  Nat.card ↥((default : Sylow p ↥(K ⊓ M)) : Subgroup ↥(K ⊓ M))
theorem zs190 [Finite G]
    (p : ℕ) [Fact p.Prime] (K M : Subgroup G) (R : Sylow p ↥(K ⊓ M)) :
    sylowInfCard p K M = Nat.card ↥(R : Subgroup ↥(K ⊓ M)) := by
  unfold sylowInfCard
  rw [Sylow.card_eq_multiplicity (default : Sylow p ↥(K ⊓ M)),
    Sylow.card_eq_multiplicity R]
theorem zc66 [Finite G]
    {p : ℕ} [Fact p.Prime] {L M K : Subgroup G}
    (hKp : IsPGroup p K) (hKL : K ≤ L) (hKM : K ≤ M) :
    Nat.card ↥K ≤ sylowInfCard p L M := by
  have hK_inf : K ≤ L ⊓ M := le_inf hKL hKM
  have hKsub_p : IsPGroup p (K.subgroupOf (L ⊓ M)) :=
    hKp.of_equiv (Subgroup.subgroupOfEquivOfLe hK_inf).symm
  obtain ⟨S, hKS⟩ := hKsub_p.exists_le_sylow
  have hKsub_card : Nat.card ↥(K.subgroupOf (L ⊓ M)) = Nat.card ↥K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK_inf).toEquiv
  calc
    Nat.card ↥K = Nat.card ↥(K.subgroupOf (L ⊓ M)) := hKsub_card.symm
    _ ≤ Nat.card ↥(S : Subgroup ↥(L ⊓ M)) := Subgroup.card_le_of_le hKS
    _ = sylowInfCard p L M := (zs190 p L M S).symm
theorem ze2 [Finite G]
    (hG : IsMinimalSimpleOdd G) {M K : Subgroup G} (hM : M ∈ maximalSubgroups G)
    (hKne : K ≠ ⊥) (hKM : K ≤ M) :
    ∃ L : Subgroup G, L ∈ maximalSubgroups G ∧ Subgroup.normalizer (K : Set G) ≤ L := by
  have : IsSimpleGroup G := hG.simple
  have hMco : IsCoatom M := zm174.mp hM
  have hN_ne_top : Subgroup.normalizer (K : Set G) ≠ ⊤ := by
    intro hN_top
    have hK_normal : K.Normal := Subgroup.normalizer_eq_top_iff.mp hN_top
    rcases hK_normal.eq_bot_or_eq_top with hK_bot | hK_top
    · exact hKne hK_bot
    · have htop_le_M : ⊤ ≤ M := by
        rw [← hK_top]
        exact hKM
      exact hMco.lt_top.ne (eq_top_iff.mpr htop_le_M)
  obtain ⟨L, hLco, hN_le_L⟩ :=
    (eq_top_or_exists_le_coatom (Subgroup.normalizer (K : Set G))).resolve_left hN_ne_top
  exact ⟨L, hLco, hN_le_L⟩
end OddOrder.BG.Ch2.S08
end
section
open Subgroup OddOrder.GroupTheory OddOrder.BG OddOrder.Isaacs OddOrder.BG.Ch2
namespace OddOrder.Final
def DLT : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G →
    ∀ F : Subgroup G, F.Normal → Group.IsNilpotent F →
    (∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F) →
    (∀ (p : ℕ) (E : Subgroup G), p.Prime → E ≤ F → (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
      (∀ a ∈ E, a ^ p = 1) → Nat.card E < p ^ 3) →
    commutator G ≤ F
def EXT (S : Type) [Group S] : Prop :=
  ∀ (M N : Subgroup S) (p : ℕ) (E : Subgroup S), IsCoatom M → N ≤ M →
    M ≤ normalizer (N : Set S) → Group.IsNilpotent N → p.Prime → E ≤ N →
    (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) → p ^ 3 ≤ Nat.card E →
    ∃ U F : Subgroup S, U ≤ F ∧ F ≤ M ∧ M ≤ normalizer (F : Set S) ∧ Group.IsNilpotent F ∧
      ∃! L : Subgroup S, IsCoatom L ∧ U ≤ L
theorem lt_cube {G : Type*} [Group G] [Finite G] {F E : Subgroup G} {p : ℕ} (hp : p.Prime)
    (hEF : E ≤ F) (h1 : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) (h2 : ∀ a ∈ E, a ^ p = 1)
    (h3 : p ^ 3 ≤ Nat.card E) : 3 ≤ pRank ↥F p := by
  have : Fact p.Prime := ⟨hp⟩
  have hea : (E.subgroupOf F).IsElementaryAbelian p :=
    ⟨fun x y => Subtype.ext (Subtype.ext (h1 _ (mem_subgroupOf.1 x.2) _ (mem_subgroupOf.1 y.2))),
      fun x => Subtype.ext (Subtype.ext (h2 _ (mem_subgroupOf.1 x.2)))⟩
  refine le_trans ?_ (le_pRank _ hea)
  rw [Nat.card_congr (subgroupOfEquivOfLe hEF).toEquiv]
  exact Nat.le_log_of_pow_le hp.one_lt h3
theorem dl (h : DLT) {G : Type} [Group G] [Finite G] [Group.IsSolvable G] (ho : Odd (Nat.card G))
    (hr : rank ↥(Ch01.fitting G) ≤ 2) : commutator G ≤ Ch01.fitting G := by
  refine h G ho inferInstance (Ch01.fitting G) inferInstance Ch01.fitting.isNilpotent
    (fun N _ _ => Ch01.zn119) fun p E hp hEF h1 h2 => ?_
  by_contra hlt
  have : Fact p.Prime := ⟨hp⟩
  have h3 := (lt_cube hp hEF h1 h2 (not_lt.1 hlt)).trans (pRank_le_rank _)
  omega
theorem le_fit {G : Type*} [Group G] [Finite G] {F M : Subgroup G} (h1 : F ≤ M)
    (h2 : M ≤ normalizer (F : Set G)) (h3 : Group.IsNilpotent F) : F ≤ S08.fittingInG M := by
  have : (F.subgroupOf M).Normal := normal_subgroupOf_of_le_normalizer h2
  have : Group.IsNilpotent (F.subgroupOf M) :=
    Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe h1).symm
  rw [← map_subgroupOf_eq_of_le h1]
  exact map_mono Ch01.zn119
theorem ex {G : Type} [Group G] [Finite G] (h : EXT G) (hG : IsMinimalSimpleOdd G) {q : ℕ}
    [Fact q.Prime] {M : Subgroup G} (hM : M ∈ maximalSubgroups G)
    (hr : 3 ≤ pRank ↥(S08.fittingInG M) q) :
    ∃ U : Subgroup G, U ≤ S08.fittingInG M ∧ IsUniquelyMaximal U := by
  obtain ⟨B, hB, hBl⟩ := ze7
    (G := ↥(S08.fittingInG M)) (p := q) (n := 3) (by norm_num) hr
  have hle := S08.fittingInG_le M
  have hnorm : M ≤ normalizer (S08.fittingInG M : Set G) := by
    have h1 := le_normalizer_map (H := Ch01.fitting ↥M) M.subtype
    have h2 : normalizer (Ch01.fitting ↥M : Set ↥M) = ⊤ := normalizer_eq_top _
    rw [h2, ← MonoidHom.range_eq_map, range_subtype] at h1
    exact h1
  have hnil : Group.IsNilpotent ↥(S08.fittingInG M) := by
    have := Ch01.fitting.isNilpotent (G := ↥M)
    exact Group.nilpotent_of_mulEquiv
      ((Ch01.fitting ↥M).equivMapOfInjective M.subtype M.subtype_injective)
  have hc : Nat.card (B.map (S08.fittingInG M).subtype) = Nat.card B :=
    (Nat.card_congr (B.equivMapOfInjective _ (subtype_injective _)).toEquiv).symm
  obtain ⟨U, F, hUF, hFM, hMF, hF, hU⟩ := h M (S08.fittingInG M) q (B.map (S08.fittingInG M).subtype)
    hM hle hnorm hnil Fact.out (map_subtype_le _)
    (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact congrArg (fun t : B => ((t : ↥(S08.fittingInG M)) : G)) (hB.1 ⟨a, ha⟩ ⟨b, hb⟩))
    (by
      rintro _ ⟨a, ha, rfl⟩
      exact congrArg (fun t : B => ((t : ↥(S08.fittingInG M)) : G)) (hB.2 ⟨a, ha⟩))
    (by
      rw [hc]
      exact Nat.pow_le_of_le_log Nat.card_pos.ne' hBl)
  refine ⟨U, hUF.trans (le_fit hFM hMF hF), lt_of_le_of_lt (hUF.trans hFM) ?_, hU⟩
  exact (zm174.1 hM).lt_top
end OddOrder.Final
end
section
namespace OddOrder.BG.Ch2.S09
open OddOrder.GroupTheory
open OddOrder.Isaacs
open scoped Pointwise
variable {G : Type} [Group G]
private theorem zl55
    {p : ℕ} [Fact p.Prime] {G' : Type*} [Group G'] [Finite G'] [Group.IsSolvable G']
        (P : Sylow p G')
    {Y : Subgroup G'} (hPY : (P : Subgroup G') ≤ Subgroup.normalizer Y)
    (hYpi : Subgroup.IsPiSubgroup ({p} : Set ℕ)ᶜ Y) :
    Y ≤ Ch03.oPiCore ({p} : Set ℕ)ᶜ G' := by
  classical
  set N : Subgroup G' := Ch03.oPiCore ({p} : Set ℕ)ᶜ G' with hN
  set mk := QuotientGroup.mk' N with hmkdef
  have hsurj : Function.Surjective mk := QuotientGroup.mk'_surjective N
  have hker : mk.ker = N := QuotientGroup.ker_mk' N
  set Q : Subgroup (G' ⧸ N) := Ch03.oPiCore ({p} : Set ℕ) (G' ⧸ N) with hQ
  have hQnorm : Q.Normal := by rw [hQ]; infer_instance
  set Ybar : Subgroup (G' ⧸ N) := Y.map mk with hYbar
  have hQ_pg : IsPGroup p ↥Q := by
    rw [hQ, OddOrder.Isaacs.Ch04.zo125]
    exact OddOrder.Isaacs.Ch01.opCore_isPGroup p _
  have hYbar_pi : Subgroup.IsPiSubgroup ({p} : Set ℕ)ᶜ Ybar := by
    intro q hq
    have hdvd : Nat.card ↥Ybar ∣ Nat.card ↥Y := by rw [hYbar]; exact Subgroup.card_map_dvd _ _
    exact hYpi q (Nat.primeFactors_mono hdvd Nat.card_pos.ne' hq)
  have hYbar_cop : Nat.Coprime (Nat.card ↥Ybar) p := by
    refine OddOrder.Isaacs.Ch03.Nat.zc37
      (π := ({p} : Set ℕ)ᶜ) Nat.card_pos.ne' (Fact.out : p.Prime).pos.ne' ?_ ?_
    · intro q hq
      exact hYbar_pi q hq
    · intro q hq
      rw [Nat.Prime.primeFactors (Fact.out : p.Prime), Finset.mem_singleton] at hq
      simp [hq]
  have hQYbot : Q ⊓ Ybar = ⊥ := OddOrder.BG.Ch1.S01.zi113 hQ_pg hYbar_cop
  have hQ_le_Pbar : Q ≤ (P : Subgroup G').map mk := by
    have hle := OddOrder.Isaacs.Ch01.opCore_le (P.mapSurjective hsurj)
    rw [Sylow.coe_mapSurjective, ← OddOrder.Isaacs.Ch04.zo125] at hle
    exact hle
  have hPbar_norm : (P : Subgroup G').map mk ≤ Subgroup.normalizer Ybar := by
    rw [hYbar]
    exact (Subgroup.map_mono hPY).trans (Subgroup.le_normalizer_map mk)
  have hQ_norm_Ybar : Q ≤ Subgroup.normalizer Ybar := hQ_le_Pbar.trans hPbar_norm
  have hYbar_cent_Q : Ybar ≤ Subgroup.centralizer (Q : Set (G' ⧸ N)) := by
    intro y hy
    rw [Subgroup.mem_centralizer_iff]
    intro c hc
    have hin_Q : y * c * y⁻¹ * c⁻¹ ∈ Q := by
      have hconj : y * c * y⁻¹ ∈ Q := hQnorm.conj_mem c hc y
      simpa [mul_assoc] using Q.mul_mem hconj (Q.inv_mem hc)
    have hin_Y : y * c * y⁻¹ * c⁻¹ ∈ Ybar := by
      have hconj : c * y⁻¹ * c⁻¹ ∈ Ybar :=
        (Subgroup.mem_normalizer_iff.mp (hQ_norm_Ybar hc) y⁻¹).mp (Ybar.inv_mem hy)
      have heq : y * c * y⁻¹ * c⁻¹ = y * (c * y⁻¹ * c⁻¹) := by group
      rw [heq]; exact Ybar.mul_mem hy hconj
    have h1 : y * c * y⁻¹ * c⁻¹ = 1 :=
      Subgroup.mem_bot.mp (hQYbot ▸ Subgroup.mem_inf.mpr ⟨hin_Q, hin_Y⟩)
    have h2 : y * c * y⁻¹ = c := mul_inv_eq_one.mp h1
    have h3 : y * c = c * y := by
      have h4 := congrArg (· * y) h2
      simpa [mul_assoc] using h4
    exact h3.symm
  have hbot : Ch03.oPiCore ({p} : Set ℕ)ᶜ (G' ⧸ N) = ⊥ := by
    have := OddOrder.Isaacs.Ch03.zo108 (G := G') ({p} : Set ℕ)ᶜ
    simpa [hN] using this
  have : OddOrder.Isaacs.Ch03.IsPiSeparable ({p} : Set ℕ) (G' ⧸ N) := inferInstance
  have hHH : Subgroup.centralizer (Ch03.oPiCore ({p} : Set ℕ) (G' ⧸ N) : Set (G' ⧸ N))
      ≤ Ch03.oPiCore ({p} : Set ℕ) (G' ⧸ N) :=
    OddOrder.Isaacs.Ch03.hall_higman_1_2_3 (G := G' ⧸ N) ({p} : Set ℕ) hbot
  have hYbar_le_Q : Ybar ≤ Q := hYbar_cent_Q.trans hHH
  have hYbar_bot : Ybar = ⊥ := by
    have : Ybar ⊓ Q = Ybar := inf_eq_left.mpr hYbar_le_Q
    rw [inf_comm] at this
    rw [← this, hQYbot]
  rw [hYbar, Subgroup.map_eq_bot_iff, hker] at hYbar_bot
  rw [hN]; exact hYbar_bot
private theorem zn30 [Finite G]
    (hG : IsMinimalSimpleOdd G) {π : Set ℕ} {M : Subgroup G}
    (hM : M ∈ maximalSubgroups G) (hOne : opiCoreInG π M ≠ ⊥) :
    Subgroup.normalizer (opiCoreInG π M : Set G) ≤ M := by
  have : IsSimpleGroup G := hG.simple
  have hMco : IsCoatom M := zm174.mp hM
  have hMleN : M ≤ Subgroup.normalizer (opiCoreInG π M : Set G) :=
    zl147 π M
  have hNne : Subgroup.normalizer (opiCoreInG π M : Set G) ≠ ⊤ := by
    intro hNtop
    have hO_normal : (opiCoreInG π M).Normal :=
      Subgroup.normalizer_eq_top_iff.mp hNtop
    rcases hG.simple.eq_bot_or_eq_top_of_normal (opiCoreInG π M)
        inferInstance with hObot | hOtop
    · exact hOne hObot
    · have htop_le_M : ⊤ ≤ M := by
        rw [← hOtop]
        exact opiCoreInG_le π M
      exact hMco.lt_top.ne (eq_top_iff.mpr htop_le_M)
  exact (isCoatom_iff_ge_of_le.mp hMco).2 _ hNne hMleN
private theorem zs21 [Finite G]
    {p : ℕ} [Fact p.Prime] {M : Subgroup G} [Group.IsSolvable ↥M] (P : Sylow p ↥M)
    (hPle : ∀ K : Subgroup G, K ∈ hInvariant ⊤ ((P : Subgroup ↥M).map M.subtype) ({p} : Set ℕ)ᶜ →
      K ≤ M) :
    sSup (hInvariant ⊤ ((P : Subgroup ↥M).map M.subtype) ({p} : Set ℕ)ᶜ)
      = opiCoreInG ({p} : Set ℕ)ᶜ M := by
  classical
  set Pamb : Subgroup G := (P : Subgroup ↥M).map M.subtype with hPamb
  have hPamb_le_M : Pamb ≤ M := Subgroup.map_subtype_le _
  refine le_antisymm ?_ ?_
  ·
    rw [sSup_le_iff]
    intro K hK
    have hKM : K ≤ M := hPle K hK
    have hKnorm : Pamb ≤ Subgroup.normalizer K := zh148 hK
    have hKpi : Subgroup.IsPiSubgroup ({p} : Set ℕ)ᶜ K := zh157 hK
    have hPsub : (P : Subgroup ↥M) ≤ Subgroup.normalizer (K.subgroupOf M) := by
      intro x hx
      have hxamb : (x : G) ∈ Pamb := ⟨x, hx, rfl⟩
      have hxn : (x : G) ∈ Subgroup.normalizer K := hKnorm hxamb
      rw [Subgroup.mem_normalizer_iff]
      intro z
      simp only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
      exact Subgroup.mem_normalizer_iff.mp hxn (z : G)
    have hKpi_sub : Subgroup.IsPiSubgroup ({p} : Set ℕ)ᶜ (K.subgroupOf M) := by
      intro r hr
      refine hKpi r ?_
      rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKM).toEquiv] at hr
    have hcore : K.subgroupOf M ≤ Ch03.oPiCore ({p} : Set ℕ)ᶜ ↥M :=
      zl55 P hPsub hKpi_sub
    calc K = (K.subgroupOf M).map M.subtype := (Subgroup.map_subgroupOf_eq_of_le hKM).symm
      _ ≤ (Ch03.oPiCore ({p} : Set ℕ)ᶜ ↥M).map M.subtype := Subgroup.map_mono hcore
      _ = opiCoreInG ({p} : Set ℕ)ᶜ M := rfl
  ·
    refine le_sSup ?_
    refine ⟨le_top, ?_, ?_⟩
    ·
      refine hPamb_le_M.trans ?_
      exact zl147 ({p} : Set ℕ)ᶜ M
    · exact zi156 ({p} : Set ℕ)ᶜ M
private theorem zn25 {A : Subgroup G} {π : Set ℕ} :
    Subgroup.normalizer (A : Set G)
      ≤ Subgroup.normalizer ((sSup (hInvariant ⊤ A π) : Subgroup G) : Set G) := by
  intro g hg
  have hgA : MulAut.conj g • A = A := zc62 hg
  have hgA' : MulAut.conj g⁻¹ • A = A := by
    have hg' : g⁻¹ ∈ Subgroup.normalizer (A : Set G) :=
      (Subgroup.normalizer (A : Set G)).inv_mem hg
    exact zc62 hg'
  apply zm63
  have key : ∀ {h : G}, MulAut.conj h • A = A →
      MulAut.conj h • (sSup (hInvariant ⊤ A π) : Subgroup G) ≤ sSup (hInvariant ⊤ A π) := by
    intro h hhA
    rw [Subgroup.pointwise_smul_subset_iff]
    refine sSup_le ?_
    intro Q hQ
    have hmem : MulAut.conj h • Q ∈ hInvariant ⊤ A π :=
      zc28 hQ hhA
    have hle : MulAut.conj h • Q ≤ sSup (hInvariant ⊤ A π) := le_sSup hmem
    rwa [Subgroup.pointwise_smul_subset_iff] at hle
  refine le_antisymm (key hgA) ?_
  have h2 := key hgA'
  rw [Subgroup.pointwise_smul_subset_iff, ← map_inv, inv_inv] at h2
  exact h2
private theorem zn92 [Finite G] (hG : IsMinimalSimpleOdd G)
    {p : ℕ} [Fact p.Prime] {M : Subgroup G} (hM : M ∈ maximalSubgroups G)
    (P : Sylow p ↥M) (hp_dvd_G : p ∣ Nat.card G)
    (hPamb_ne_bot : (P : Subgroup ↥M).map M.subtype ≠ ⊥)
    (hPle : ∀ K : Subgroup G, K ∈ hInvariant ⊤ ((P : Subgroup ↥M).map M.subtype) ({p} : Set ℕ)ᶜ →
      K ≤ M) :
    Subgroup.normalizer (((P : Subgroup ↥M).map M.subtype) : Set G) ≤ M := by
  classical
  set Pamb : Subgroup G := (P : Subgroup ↥M).map M.subtype with hPamb
  have hM_solvable : Group.IsSolvable ↥M := hG.zi67 hM
  by_cases hOp : opiCoreInG ({p} : Set ℕ)ᶜ M = ⊥
  ·
    have hZnorm :
        (((OddOrder.BG.AppB.zCenterLOdd (P : Subgroup ↥M)).map M.subtype).subgroupOf M).Normal :=
      S08.zz1
        hG hp_dvd_G P hM_solvable hOp
    have hZne : (OddOrder.BG.AppB.zCenterLOdd (P : Subgroup ↥M)).map M.subtype ≠ ⊥ := by
      have hZ_ne : OddOrder.BG.AppB.zCenterLOdd (P : Subgroup ↥M) ≠ ⊥ :=
        S08.zz100 P.isPGroup'
          (by
            intro hPbot
            exact hPamb_ne_bot (by rw [hPamb, hPbot, Subgroup.map_bot]))
      intro hmap
      exact hZ_ne ((Subgroup.map_eq_bot_iff_of_injective _ M.subtype_injective).mp hmap)
    have hNZ_eq_M : Subgroup.normalizer
        (((OddOrder.BG.AppB.zCenterLOdd (P : Subgroup ↥M)).map M.subtype) : Set G) = M :=
      S08.zn12 hG hM hZnorm hZne
    calc Subgroup.normalizer (Pamb : Set G)
        ≤ Subgroup.normalizer
            (((OddOrder.BG.AppB.zCenterLOdd (P : Subgroup ↥M)).map M.subtype) : Set G) :=
          S08.zn24 (P : Subgroup ↥M)
      _ = M := hNZ_eq_M
  ·
    have hEq91 : sSup (hInvariant ⊤ Pamb ({p} : Set ℕ)ᶜ) = opiCoreInG ({p} : Set ℕ)ᶜ M :=
      zs21 P hPle
    calc Subgroup.normalizer (Pamb : Set G)
        ≤ Subgroup.normalizer
            ((sSup (hInvariant ⊤ Pamb ({p} : Set ℕ)ᶜ) : Subgroup G) : Set G) :=
          zn25
      _ = Subgroup.normalizer ((opiCoreInG ({p} : Set ℕ)ᶜ M : Subgroup G) : Set G) := by
          rw [hEq91]
      _ ≤ M := zn30 hG hM hOp
theorem zn13
    {K M L : Subgroup G} (hM : M ∈ maximalSubgroups G) (hL : L ∈ maximalSubgroups G)
    (hKML : K ≤ M ⊓ L) (hLM : L ≠ M) :
    ¬ IsUniquelyMaximal K := by
  intro hK
  have hKM : K ≤ M := hKML.trans inf_le_left
  have hKL : K ≤ L := hKML.trans inf_le_right
  exact hLM (hK.ze175 hL hKL hM hKM)
private theorem zf56 [Finite G]
    {p : ℕ} [Fact p.Prime] {H M : Subgroup G} (R : Sylow p ↥H)
    (hRM : (R : Subgroup ↥H).map H.subtype ≤ M)
    (hOpM : opiCoreInG ({p} : Set ℕ)ᶜ H ≤ M) :
    S08.fittingInG H ≤ M := by
  classical
  have hfitN : Ch01.fitting ↥H ≤ (R : Subgroup ↥H) ⊔ Ch03.oPiCore ({p} : Set ℕ)ᶜ ↥H := by
    rw [Ch01.zf107]
    refine iSup_le (fun q => ?_)
    have : Fact (q : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
    by_cases hq : (q : ℕ) = p
    · subst hq; exact le_sup_of_le_left (Ch01.opCore_le R)
    · refine le_sup_of_le_right (Ch03.Subgroup.IsPiGroup.le_oPiCore ?_)
      intro r hr
      have hrq : r = (q : ℕ) := by
        obtain ⟨n, hn⟩ := (Ch01.opCore_isPGroup (q : ℕ) ↥H).exists_card_eq
        rw [hn] at hr
        have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
        exact (Nat.prime_dvd_prime_iff_eq hrp Fact.out).mp
          (hrp.dvd_of_dvd_pow (Nat.mem_primeFactors.mp hr).2.1)
      simp [hrq, hq]
  rw [S08.fittingInG]
  calc (Ch01.fitting ↥H).map H.subtype
      ≤ ((R : Subgroup ↥H) ⊔ Ch03.oPiCore ({p} : Set ℕ)ᶜ ↥H).map H.subtype :=
        Subgroup.map_mono hfitN
    _ = (R : Subgroup ↥H).map H.subtype ⊔ opiCoreInG ({p} : Set ℕ)ᶜ H := by
        rw [Subgroup.map_sup]; rfl
    _ ≤ M := sup_le hRM hOpM
private theorem zl31 [Finite G] (hDL : OddOrder.Final.DLT)
    {p : ℕ} [Fact p.Prime] {H M : Subgroup G} [Group.IsSolvable ↥H]
    (hoddH : Odd (Nat.card ↥H)) (R : Sylow p ↥H)
    (hrank : rank ↥(Ch01.fitting ↥H) ≤ 2)
    (hRM : (R : Subgroup ↥H).map H.subtype ≤ M)
    (hOpM : opiCoreInG ({p} : Set ℕ)ᶜ H ≤ M)
    (hNRM : Subgroup.normalizer (((R : Subgroup ↥H).map H.subtype) : Set G) ≤ M) :
    H ≤ M := by
  classical
  set N : Subgroup ↥H := (R : Subgroup ↥H) ⊔ Ch03.oPiCore ({p} : Set ℕ)ᶜ ↥H with hN
  have hderiv : commutator ↥H ≤ Ch01.fitting ↥H := by
    exact OddOrder.Final.dl hDL hoddH hrank
  have hfitN : Ch01.fitting ↥H ≤ N := by
    rw [Ch01.zf107]
    refine iSup_le (fun q => ?_)
    have : Fact (q : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
    by_cases hq : (q : ℕ) = p
    · subst hq; exact le_sup_of_le_left (Ch01.opCore_le R)
    · refine le_sup_of_le_right (Ch03.Subgroup.IsPiGroup.le_oPiCore ?_)
      intro r hr
      have hrq : r = (q : ℕ) := by
        obtain ⟨n, hn⟩ := (Ch01.opCore_isPGroup (q : ℕ) ↥H).exists_card_eq
        rw [hn] at hr
        have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
        exact (Nat.prime_dvd_prime_iff_eq hrp Fact.out).mp
          (hrp.dvd_of_dvd_pow (Nat.mem_primeFactors.mp hr).2.1)
      simp [hrq, hq]
  have hNnorm : N.Normal := Subgroup.Normal.of_commutator_le _ (hderiv.trans hfitN)
  have := hNnorm
  have hRN : (R : Subgroup ↥H) ≤ N := le_sup_left
  have hfrattini : Subgroup.normalizer (R : Subgroup ↥H) ⊔ N = ⊤ :=
    Sylow.normalizer_sup_eq_top' R hRN
  have hmaptop : (⊤ : Subgroup ↥H).map H.subtype = H := by
    rw [← MonoidHom.range_eq_map, H.range_subtype]
  calc H = (⊤ : Subgroup ↥H).map H.subtype := hmaptop.symm
    _ = (Subgroup.normalizer (R : Subgroup ↥H) ⊔ N).map H.subtype := by rw [hfrattini]
    _ ≤ M := by
        rw [Subgroup.map_sup]
        refine sup_le (le_trans (Subgroup.le_normalizer_map H.subtype) hNRM) ?_
        rw [hN, Subgroup.map_sup]
        refine sup_le hRM ?_
        have hrfl : (Ch03.oPiCore ({p} : Set ℕ)ᶜ ↥H).map H.subtype
            = opiCoreInG ({p} : Set ℕ)ᶜ H := rfl
        rw [hrfl]; exact hOpM
private theorem zr32 [Finite G] (hEX : OddOrder.Final.EXT G) (hG : IsMinimalSimpleOdd G)
    {M : Subgroup G} (hM : M ∈ maximalSubgroups G)
    (hno : ∀ U : Subgroup G, U ≤ S08.fittingInG M → ¬ IsUniquelyMaximal U) :
    rank ↥(S08.fittingInG M) ≤ 2 := by
  classical
  by_contra hnot
  have h3 : 3 ≤ rank ↥(S08.fittingInG M) := by omega
  obtain ⟨q, hq, h3q⟩ :=
    ze96 (G := ↥(S08.fittingInG M)) (n := 3) (by norm_num) h3
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨U, hUF, hUU⟩ :=
    OddOrder.Final.ex hEX hG hM h3q
  exact hno U hUF hUU
private theorem ze16 [Finite G]
    {p : ℕ} [Fact p.Prime] {M H : Subgroup G}
    {B : Subgroup G} (hBp : IsPGroup p B) (hBH : B ≤ H) (hBM : B ≤ M)
    (hNloc : ∀ Rinf : Sylow p ↥(H ⊓ M),
      (((Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Subgroup G) ≤ M →
      B ≤ ((Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) →
      Subgroup.normalizer (((Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) ≤ M) :
    ∃ R : Sylow p ↥H,
      ((R : Subgroup ↥H).map H.subtype ≤ M) ∧
      Subgroup.normalizer (((R : Subgroup ↥H).map H.subtype) : Set G) ≤ M := by
  classical
  have hBinf : B ≤ H ⊓ M := le_inf hBH hBM
  obtain ⟨Rinf, hB_Rinf⟩ := (hBp.comap_subtype (K := H ⊓ M)).exists_le_sylow
  set Ramb : Subgroup G := (Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype with hRamb
  have hRamb_le_H : Ramb ≤ H := by
    rw [hRamb]; rintro x ⟨xi, -, rfl⟩; exact xi.2.1
  have hRamb_le_M : Ramb ≤ M := by
    rw [hRamb]; rintro x ⟨xi, -, rfl⟩; exact xi.2.2
  have hRamb_p : IsPGroup p Ramb := Rinf.isPGroup'.map (H ⊓ M).subtype
  have hB_Ramb : B ≤ Ramb := by
    rw [hRamb]
    calc B = (B.subgroupOf (H ⊓ M)).map (H ⊓ M).subtype :=
          (Subgroup.map_subgroupOf_eq_of_le hBinf).symm
      _ ≤ (Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype := Subgroup.map_mono hB_Rinf
  have hNRamb_le_M : Subgroup.normalizer (Ramb : Set G) ≤ M :=
    hNloc Rinf hRamb_le_M hB_Ramb
  have hforall :
      ∀ L : Subgroup G, IsPGroup p L → Ramb ≤ L → L ≤ H → Nat.card ↥L ≤ Nat.card ↥Ramb := by
    have := S08.zf20 Rinf hNRamb_le_M
    simpa [hRamb] using this
  obtain ⟨R, hR_map⟩ :=
    S08.ze15 hRamb_p hRamb_le_H
      (S08.zn29 hRamb_p hRamb_le_H hforall)
  refine ⟨R, ?_, ?_⟩
  · rw [hR_map]; exact hRamb_le_M
  · rw [hR_map]; exact hNRamb_le_M
theorem zn22 [Finite G] (hDL : OddOrder.Final.DLT) (hEX : OddOrder.Final.EXT G) (hG : IsMinimalSimpleOdd G)
    {p : ℕ} [Fact p.Prime] {M : Subgroup G} (hM : M ∈ maximalSubgroups G)
    {B : Subgroup G} (hBea : B.IsElementaryAbelian p) (hBle : B ≤ M) (hBnc : ¬ IsCyclic ↥B)
    (hcase :
      False ∨
      sSup (hInvariant ⊤ B {p}ᶜ) ≤ M) :
    IsUniquelyMaximal B := by
  classical
  have hMsolv : Group.IsSolvable ↥M := hG.zi67 hM
  have hBp : IsPGroup p B := hBea.isPGroup
  have hb : sSup (hInvariant ⊤ B ({p} : Set ℕ)ᶜ) ≤ M := by
    rcases hcase with hcent | hb
    · exact hcent.elim
    · exact hb
  have hBproper : B < ⊤ := lt_of_le_of_lt hBle (zm174.mp hM).lt_top
  have hBne : B ≠ ⊥ := by
    intro hBbot
    exact hBnc (hBbot ▸ (by infer_instance : IsCyclic ↥(⊥ : Subgroup G)))
  have hp_dvd_G : p ∣ Nat.card G := by
    have hBcard : p ∣ Nat.card ↥B := by
      obtain ⟨k, hk⟩ := hBp.exists_card_eq
      have hk0 : k ≠ 0 := by
        rintro rfl; rw [pow_zero] at hk
        exact hBne (Subgroup.card_eq_one.mp hk)
      rw [hk]; exact dvd_pow_self p hk0
    exact hBcard.trans (Subgroup.card_subgroup_dvd_card B)
  by_contra hBnotU
  obtain ⟨H, hH, hBH, hHM, hHmax⟩ :=
    ze4
      (H := B) (M := M) (w := fun K : Subgroup G => S08.sylowInfCard p K M)
      hBproper hM hBle hBnotU
  have hHsolv : Group.IsSolvable ↥H := hG.zi67 hH
  have hoddH : Odd (Nat.card ↥H) := hG.odd.of_dvd_nat (Subgroup.card_subgroup_dvd_card H)
  have hNloc : ∀ Rinf : Sylow p ↥(H ⊓ M),
      (((Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Subgroup G) ≤ M →
      B ≤ ((Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) →
      Subgroup.normalizer (((Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) ≤ M := by
    intro Rinf hRamb_le_M hB_Ramb
    set Ramb : Subgroup G := (Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype with hRamb
    have hRamb_p : IsPGroup p Ramb := Rinf.isPGroup'.map (H ⊓ M).subtype
    have hRamb_ne : Ramb ≠ ⊥ := fun hbot => hBne (le_bot_iff.mp (hB_Ramb.trans (le_of_eq hbot)))
    obtain ⟨P, hRamb_P⟩ :=
      (hRamb_p.comap_subtype (K := M)).exists_le_sylow
    set Pamb : Subgroup G := (P : Subgroup ↥M).map M.subtype with hPamb
    have hPamb_le_M : Pamb ≤ M := Subgroup.map_subtype_le _
    have hRamb_Pamb : Ramb ≤ Pamb := by
      rw [hPamb]
      calc Ramb = (Ramb.subgroupOf M).map M.subtype :=
            (Subgroup.map_subgroupOf_eq_of_le hRamb_le_M).symm
        _ ≤ (P : Subgroup ↥M).map M.subtype := Subgroup.map_mono hRamb_P
    have hB_Pamb : B ≤ Pamb := hB_Ramb.trans hRamb_Pamb
    have hPle : ∀ K : Subgroup G,
        K ∈ hInvariant ⊤ Pamb ({p} : Set ℕ)ᶜ → K ≤ M := by
      intro K hK
      refine (le_sSup ?_).trans hb
      exact ⟨le_top, hB_Pamb.trans (zh148 hK), zh157 hK⟩
    have hNPamb_le_M : Subgroup.normalizer (Pamb : Set G) ≤ M :=
      zn92 hG hM P hp_dvd_G
        (by rw [← hPamb]; intro hbot; exact hRamb_ne (le_bot_iff.mp (hRamb_Pamb.trans (le_of_eq
            hbot))))
        (by rw [← hPamb]; exact hPle)
    by_cases hRP : Ramb = Pamb
    · rw [hRP]; exact hNPamb_le_M
    ·
      have hRamb_lt_Pamb : Ramb < Pamb := lt_of_le_of_ne hRamb_Pamb hRP
      obtain ⟨L, hL, hNG_le_L⟩ :=
        S08.ze2
          hG hM hRamb_ne hRamb_le_M
      by_cases hLM : L = M
      · rw [← hLM]; exact hNG_le_L
      · exfalso
        have hPamb_p : IsPGroup p Pamb := P.isPGroup'.map M.subtype
        have hRamb_lt_N : Ramb < Pamb ⊓ Subgroup.normalizer (Ramb : Set G) :=
          S08.zl81 hPamb_p hRamb_lt_Pamb
        set N : Subgroup G := Pamb ⊓ Subgroup.normalizer (Ramb : Set G) with hNdef
        have hN_p : IsPGroup p N := hPamb_p.to_inf_left
        have hN_le_M : N ≤ M := inf_le_left.trans hPamb_le_M
        have hN_le_L : N ≤ L := inf_le_right.trans hNG_le_L
        have hN_card_le_L : Nat.card ↥N ≤ S08.sylowInfCard p L M :=
          S08.zc66 hN_p hN_le_L hN_le_M
        have hB_L : B ≤ L := hB_Ramb.trans (Subgroup.le_normalizer.trans hNG_le_L)
        have hL_le_H : S08.sylowInfCard p L M ≤ S08.sylowInfCard p H M :=
          hHmax L hL hB_L hLM
        have hHcard : S08.sylowInfCard p H M = Nat.card ↥Ramb := by
          rw [S08.zs190 p H M Rinf, hRamb,
            Subgroup.card_map_of_injective (H ⊓ M).subtype_injective]
        have hRamb_lt_card : Nat.card ↥Ramb < Nat.card ↥N :=
          Set.Finite.card_lt_card (Set.toFinite (N : Set G))
            (SetLike.coe_ssubset_coe.mpr hRamb_lt_N)
        have : Nat.card ↥N ≤ Nat.card ↥Ramb := by
          calc Nat.card ↥N ≤ S08.sylowInfCard p L M := hN_card_le_L
            _ ≤ S08.sylowInfCard p H M := hL_le_H
            _ = Nat.card ↥Ramb := hHcard
        exact (not_lt_of_ge this) hRamb_lt_card
  obtain ⟨R, hRamb_le_M, hNRamb_le_M⟩ :=
    ze16 hBp hBH hBle hNloc
  have hOpH_le_M : opiCoreInG ({p} : Set ℕ)ᶜ H ≤ M := by
    refine (le_sSup ?_).trans hb
    refine ⟨le_top, ?_, zi156 ({p} : Set ℕ)ᶜ H⟩
    exact hBH.trans (zl147 ({p} : Set ℕ)ᶜ H)
  have hFHM : S08.fittingInG H ≤ M := zf56 R hRamb_le_M hOpH_le_M
  have hrankFInG : rank ↥(S08.fittingInG H) ≤ 2 := by
    refine zr32 hEX hG hH ?_
    intro U hUF
    have hUMH : U ≤ M ⊓ H := le_inf (hUF.trans hFHM) (hUF.trans (S08.fittingInG_le H))
    exact zn13 hM hH hUMH hHM
  have hrank : rank ↥(Ch01.fitting ↥H) ≤ 2 := by
    have heq : rank ↥(Ch01.fitting ↥H) = rank ↥(S08.fittingInG H) := by
      rw [S08.fittingInG]
      exact le_antisymm
        (zr187
          (f := (Subgroup.equivMapOfInjective (Ch01.fitting ↥H) H.subtype
            H.subtype_injective).toMonoidHom)
          (Subgroup.equivMapOfInjective (Ch01.fitting ↥H) H.subtype
            H.subtype_injective).injective)
        (zr187
          (f := (Subgroup.equivMapOfInjective (Ch01.fitting ↥H) H.subtype
            H.subtype_injective).symm.toMonoidHom)
          (Subgroup.equivMapOfInjective (Ch01.fitting ↥H) H.subtype
            H.subtype_injective).symm.injective)
    rw [heq]; exact hrankFInG
  have hHleM : H ≤ M :=
    zl31 hDL hoddH R hrank hRamb_le_M hOpH_le_M hNRamb_le_M
  have hHeqM : H = M := by
    rcases eq_or_lt_of_le hHleM with heq | hlt
    · exact heq
    · exact absurd ((zm174.mp hH).2 M hlt) (zm174.mp hM).1
  exact hHM hHeqM
end OddOrder.BG.Ch2.S09
end
section
open Subgroup OddOrder.GroupTheory OddOrder.BG OddOrder.Isaacs OddOrder.BG.Ch2
namespace OddOrder.Final
theorem final3 (S : Type) [Group S] [Finite S] [IsSimpleGroup S] (hodd : Odd (Nat.card S))
    (hsol : ∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) (hnc : ∃ a b : S, a * b ≠ b * a)
    (h1 : DLT) (h2 : EXT S) :
  ∀ (M : Subgroup S) (p : ℕ) (B : Subgroup S), IsCoatom M → p.Prime → B ≤ M →
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) → (∀ a ∈ B, a ^ p = 1) → p ^ 2 ≤ Nat.card B →
    (∀ K : Subgroup S, B ≤ normalizer (K : Set S) → ¬ p ∣ Nat.card K → K ≤ M) →
    ∃! L : Subgroup S, IsCoatom L ∧ B ≤ L := by
  intro M p B hM hp hBM hab hpow hcard hinv
  have : Fact p.Prime := ⟨hp⟩
  have hns : ¬ Group.IsSolvable S := by
    intro h
    obtain ⟨a, b, hab⟩ := hnc
    exact hab (IsSimpleGroup.comm_iff_isSolvable.2 h a b)
  have hG : IsMinimalSimpleOdd S := ⟨hodd, inferInstance, hns, fun M hM => hsol M hM.ne⟩
  have hea : B.IsElementaryAbelian p :=
    ⟨fun x y => Subtype.ext (hab _ x.2 _ y.2), fun x => Subtype.ext (hpow _ x.2)⟩
  refine (S09.zn22 h1 h2 hG hM hea hBM ?_ (Or.inr ?_)).2
  · intro hcyc
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have h3 := orderOf_eq_card_of_forall_mem_zpowers hg
    have h4 := orderOf_dvd_of_pow_eq_one (hea.2 g)
    rw [h3] at h4
    have h5 := (hcard.trans (Nat.le_of_dvd hp.pos h4))
    have := hp.one_lt
    nlinarith
  · refine sSup_le fun K hK => hinv K hK.2.1 fun hd => ?_
    exact hK.2.2 p (Nat.mem_primeFactors.2 ⟨hp, hd, Nat.card_pos.ne'⟩) rfl
end OddOrder.Final
end

theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro S _ _ _ hodd hsol hnc _ h1 h2
  exact OddOrder.Final.final3 S hodd hsol hnc h1 h2
