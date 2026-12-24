import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Theorem 8.1 of Bender and Glauberman, case of a p-group, for a minimal simple group of odd order.

Source of most lemmas: https://github.com/yawara/odd-order at commit 20a6fccbb63c0b138acda9f7fafd798c42f9441b.
Copyright (c) 2026 Yawara Ishida. Released under the Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Changes: only the needed declarations are kept, comments are removed, long internal names are shortened,
and the files are joined into one. New short proofs replace the solvable cases of the two-dimensional
representation theorem and of the Baer-Suzuki theorem. The bridge from the hypotheses is new.
-/
-- Credit: @bigdegenenergy

namespace Od
end Od
namespace Od.BG
end Od.BG
namespace Od.BG.AppA
end Od.BG.AppA
namespace Od.BG.AppB
end Od.BG.AppB
namespace Od.BG.Ch1.S01
end Od.BG.Ch1.S01
namespace Od.BG.Ch1.S02
end Od.BG.Ch1.S02
namespace Od.BG.Ch1.S04
end Od.BG.Ch1.S04
namespace Od.BG.Ch1.S05
end Od.BG.Ch1.S05
namespace Od.BG.Ch1_Preliminary
end Od.BG.Ch1_Preliminary
namespace Od.BG.Ch2.S07
end Od.BG.Ch2.S07
namespace Od.BG.Ch2.S08
end Od.BG.Ch2.S08
namespace Od.BG.Ch2.S09
end Od.BG.Ch2.S09
namespace Od.GroupTheory
end Od.GroupTheory
namespace Od.GroupTheory.RepresentationTheory
end Od.GroupTheory.RepresentationTheory
namespace Od.Isaacs
end Od.Isaacs
namespace Od.Isaacs.Ch01
end Od.Isaacs.Ch01
namespace Od.Isaacs.Ch02
end Od.Isaacs.Ch02
namespace Od.Isaacs.Ch03
end Od.Isaacs.Ch03
namespace Od.Isaacs.Ch04
end Od.Isaacs.Ch04
namespace Od.Isaacs.Ch06
end Od.Isaacs.Ch06
namespace Od.Isaacs.Ch07
end Od.Isaacs.Ch07
namespace Od.RepresentationTheory
end Od.RepresentationTheory
section
namespace Od.GroupTheory
variable {G : Type*} [Group G]
def maximalSubgroups (G : Type*) [Group G] : Set (Subgroup G) :=
  {M | IsCoatom M}
def IsUniquelyMaximal (H : Subgroup G) : Prop :=
  H < ⊤ ∧ ∃! M : Subgroup G, IsCoatom M ∧ H ≤ M
@[simp]
theorem zbn {M : Subgroup G} : M ∈ maximalSubgroups G ↔ IsCoatom M :=
  Iff.rfl
theorem zif [Finite (Subgroup G)] {H M : Subgroup G}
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
theorem zoc {H M : Subgroup G}
    (hH : H < ⊤) (hM : M ∈ maximalSubgroups G) (hHM : H ≤ M)
    (huniq : ∀ N : Subgroup G, N ∈ maximalSubgroups G → H ≤ N → N = M) :
    IsUniquelyMaximal H := by
  refine ⟨hH, ⟨M, ⟨hM, hHM⟩, ?_⟩⟩
  intro N hN
  exact huniq N hN.1 hN.2
end IsUniquelyMaximal
theorem zee {H M : Subgroup G}
    (hztf : H < ⊤) (hM : M ∈ maximalSubgroups G) (hHM : H ≤ M)
    (hnot : ¬ IsUniquelyMaximal H) :
    ∃ K : Subgroup G, K ∈ maximalSubgroups G ∧ H ≤ K ∧ K ≠ M := by
  by_contra hnone
  apply hnot
  refine IsUniquelyMaximal.zoc hztf hM hHM ?_
  intro K hK hHK
  by_contra hKM
  exact hnone ⟨K, hK, hHK, hKM⟩
theorem zdf
    [Finite (Subgroup G)] {H M : Subgroup G} (w : Subgroup G → ℕ)
    (hztf : H < ⊤) (hM : M ∈ maximalSubgroups G) (hHM : H ≤ M)
    (hnot : ¬ IsUniquelyMaximal H) :
    ∃ K : Subgroup G,
      K ∈ maximalSubgroups G ∧ H ≤ K ∧ K ≠ M ∧
        ∀ L : Subgroup G, L ∈ maximalSubgroups G → H ≤ L → L ≠ M → w L ≤ w K :=
  zif w
    (zee hztf hM hHM hnot)
end Od.GroupTheory
end
section
namespace Od.BG
structure IsMinimalSimpleOdd (G : Type*) [Group G] [Finite G] : Prop where
  odd : Odd (Nat.card G)
  simple : IsSimpleGroup G
  notSolvable : ¬ Group.IsSolvable G
  properSolvable : ∀ M : Subgroup G, M < ⊤ → Group.IsSolvable M
namespace IsMinimalSimpleOdd
variable {G : Type*} [Group G] [Finite G]
theorem zgv (hG : IsMinimalSimpleOdd G) (M : Subgroup G) (hM : M < ⊤) :
    Group.IsSolvable M :=
  hG.properSolvable M hM
theorem zmy (hG : IsMinimalSimpleOdd G) {M : Subgroup G} (hM : IsCoatom M) :
    Group.IsSolvable M :=
  hG.zgv M hM.lt_top
theorem zbd (hG : IsMinimalSimpleOdd G) {M : Subgroup G}
    (hM : M ∈ Od.GroupTheory.maximalSubgroups G) :
    Group.IsSolvable M :=
  hG.zmy (Od.GroupTheory.zbn.mp hM)
end IsMinimalSimpleOdd
end Od.BG
end
section
namespace Subgroup
variable {G : Type*} [Group G]
open scoped Pointwise
theorem zbr (H K : Subgroup G) :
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
  have hzwz : Nat.card H = Nat.card (H ⧸ K.subgroupOf H) * Nat.card ↥(K.subgroupOf H) :=
    (K.subgroupOf H).card_eq_card_quotient_mul_card_subgroup
  have hKHinf : K.subgroupOf H = (H ⊓ K).subgroupOf H := by
    ext x
    simp only [mem_subgroupOf, mem_inf, and_iff_right x.property]
  have hker_card : Nat.card ↥(K.subgroupOf H) = Nat.card ↥(H ⊓ K) := by
    rw [hKHinf]
    exact Nat.card_congr (subgroupOfEquivOfLe (inf_le_left : H ⊓ K ≤ H)).toEquiv
  rw [hquot_img_card, hker_card] at hzwz
  rw [mul_assoc, ← hzwz, Nat.mul_comm]
def fixedPointsOfMulAut {A G : Type*} [Group A] [Group G] (φ : A →* MulAut G) :
    Subgroup G where
  carrier := {g | ∀ a : A, (φ a) g = g}
  one_mem' := fun a => map_one (φ a)
  mul_mem' := fun {x y} hx hy a => by rw [map_mul, hx, hy]
  inv_mem' := fun {x} hx a => by rw [map_inv, hx]
@[simp]
theorem zh {A G : Type*} [Group A] [Group G]
    {φ : A →* MulAut G} {g : G} :
    g ∈ fixedPointsOfMulAut φ ↔ ∀ a : A, (φ a) g = g := Iff.rfl
theorem zjv {G G' : Type*} [Group G] [Group G']
    (s : Set G) (f : G →* G') (hf : Function.Bijective f) :
    (Subgroup.centralizer s).map f = Subgroup.centralizer (f '' s) := by
  apply le_antisymm (Subgroup.map_centralizer_le_centralizer_image s f)
  intro y hy
  obtain ⟨g, rfl⟩ := hf.surjective y
  refine ⟨g, ?_, rfl⟩
  change g ∈ Subgroup.centralizer s
  rw [Subgroup.mem_centralizer_iff]
  intro x hx
  have hfx : f x ∈ f '' s := ⟨x, hx, rfl⟩
  have := Subgroup.mem_centralizer_iff.mp hy (f x) hfx
  rw [← map_mul, ← map_mul] at this
  exact hf.injective this
theorem zm {G : Type*} [Group G] [Finite G]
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
theorem zhc {G : Type*} [Group G] [Finite G]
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
theorem zkp {G : Type*} [Group G]
    {N H : Subgroup G} [N.Normal] (hCompl : N.IsComplement' H)
    (hztg : ∀ n ∈ N, ∀ h ∈ H, n * h = h * n) :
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
          rw [hztg n hn (h' * h * h'⁻¹) hy_in_H]
      _ = h' * h * h'⁻¹ := by group
  rw [heq]
  exact hy_in_H
theorem zgm {G : Type*} [Group G]
    {B C : Subgroup G} [B.Normal] (hBC : B ≤ C)
    {K_GB : Subgroup (G ⧸ B)} (hK : K_GB ≤ C.map (QuotientGroup.mk' B)) :
    K_GB.comap (QuotientGroup.mk' B) ≤ C := by
  calc K_GB.comap (QuotientGroup.mk' B)
      ≤ (C.map (QuotientGroup.mk' B)).comap (QuotientGroup.mk' B) :=
        Subgroup.comap_mono hK
    _ = B ⊔ C := QuotientGroup.comap_map_mk' B C
    _ = C := by rw [sup_comm]; exact sup_of_le_left hBC
theorem zis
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
theorem zec
    {E A M : Subgroup G} [E.Normal] (hEM : E ≤ M) (hMle : M ≤ E ⊔ A) :
    M = E ⊔ (M ⊓ A) := by
  rw [← zis hEM]
  exact (inf_eq_left.mpr hMle).symm
end Subgroup
end
section
namespace Od.Isaacs.Ch01
open scoped IsMulCommutative
section
open scoped Pointwise
variable {G : Type*} [Group G]
theorem IsPGroup.zks {P : Type*} [Group P] [Finite P]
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
theorem IsPGroup.zkx {P : Type*} [Group P] [Finite P]
    {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P)
    {N M : Subgroup P} [N.Normal] [M.Normal] (hNM : N < M) :
    ∃ L : Subgroup P, L.Normal ∧ N < L ∧ L ≤ M ∧ N.relIndex L = p := by
  have hzsc : IsPGroup p (P ⧸ N) := hP.to_quotient N
  let M' : Subgroup (P ⧸ N) := M.map (QuotientGroup.mk' N)
  have : M'.Normal := inferInstance
  have hzym : Nontrivial M' := by
    rw [Subgroup.nontrivial_iff_ne_bot]
    intro hbot
    obtain ⟨m, hmM, hmN⟩ := SetLike.exists_of_lt hNM
    apply hmN
    have hm_in : QuotientGroup.mk' N m ∈ M' := Subgroup.mem_map.mpr ⟨m, hmM, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hm_in
    exact (QuotientGroup.eq_one_iff m).mp hm_in
  have : Finite (P ⧸ N) := Quotient.finite _
  have hinf_nontriv : Nontrivial ((M' ⊓ Subgroup.center (P ⧸ N) : Subgroup (P ⧸ N))) :=
    IsPGroup.zks hzsc hzym
  have hzsz : IsPGroup p (↥(M' ⊓ Subgroup.center (P ⧸ N))) :=
    hzsc.to_subgroup _
  obtain ⟨k, hk0, hk_card⟩ := hzsz.nontrivial_iff_card.mp hinf_nontriv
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
      have hzbaa : orderOf (1 : P ⧸ N) = p := hy_eq_one ▸ hy_order
      rw [orderOf_one] at hzbaa
      exact (Fact.out (p := p.Prime)).one_lt.ne hzbaa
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
    have hzpz : N ≤ L := by
      intro x hx
      rw [hL_def, Subgroup.mem_comap, QuotientGroup.mk'_apply,
        (QuotientGroup.eq_one_iff x).mpr hx]
      exact (Subgroup.zpowers y).one_mem
    have hLidx : L.index = (Subgroup.zpowers y).index :=
      Subgroup.index_comap_of_surjective (Subgroup.zpowers y) (QuotientGroup.mk'_surjective N)
    have hLag1 : Nat.card (Subgroup.zpowers y) * (Subgroup.zpowers y).index = Nat.card (P ⧸ N) :=
      (Subgroup.zpowers y).card_mul_index
    have hzy_card : Nat.card (Subgroup.zpowers y) = p := by rw [Nat.card_zpowers, hy_order]
    have hLag2 : N.relIndex L * L.index = N.index := Subgroup.relIndex_mul_index hzpz
    have hzbgf : N.index = Nat.card (P ⧸ N) := rfl
    have h_N_eq : N.index = p * L.index := by rw [hzbgf, ← hLag1, hzy_card, hLidx]
    have h_eq : N.relIndex L * L.index = p * L.index := by rw [hLag2, h_N_eq]
    have : Finite (P ⧸ L) := Quotient.finite _
    have hzth : L.index ≠ 0 := Nat.card_pos.ne'
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hzth) h_eq
def opCore (p : ℕ) (G : Type*) [Group G] : Subgroup G :=
  ⨅ P : Sylow p G, (P : Subgroup G)
@[simp]
theorem mem_opCore {p : ℕ} {x : G} :
    x ∈ opCore p G ↔ ∀ P : Sylow p G, x ∈ (P : Subgroup G) := by
  simp [opCore, Subgroup.mem_iInf]
theorem opCore_le {p : ℕ} (P : Sylow p G) : opCore p G ≤ (P : Subgroup G) :=
  iInf_le _ P
theorem ze (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] :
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
theorem zbl {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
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
theorem zie [Finite G] :
    Group.IsNilpotent G ↔
      ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), (↑P : Subgroup G).Normal :=
  Group.isNilpotent_of_finite_tfae.out 0 3
theorem Sylow.zcy [Finite G] [Group.IsNilpotent G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) : (↑P : Subgroup G).Normal :=
  zie.mp ‹_› p P
def fitting (G : Type*) [Group G] : Subgroup G :=
  ⨆ p : Nat.Primes, opCore (p : ℕ) G
theorem zfy (p : Nat.Primes) (G : Type*) [Group G] :
    opCore (p : ℕ) G ≤ fitting G :=
  le_iSup (fun q : Nat.Primes => opCore (q : ℕ) G) p
instance fitting.characteristic (G : Type*) [Group G] : (fitting G).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq]
  intro φ
  change (⨆ p : Nat.Primes, opCore (p : ℕ) G).map φ.toMonoidHom
    = ⨆ p : Nat.Primes, opCore (p : ℕ) G
  rw [Subgroup.map_iSup]
  exact iSup_congr fun _ =>
    Subgroup.characteristic_iff_map_eq.mp (opCore.characteristic _ _) φ
instance fitting.normal (G : Type*) [Group G] : (fitting G).Normal := by
  refine ⟨fun n hn g => ?_⟩
  refine Subgroup.iSup_induction _ (C := fun x => g * x * g⁻¹ ∈ fitting G) hn
    ?mem ?one ?mul
  case mem =>
    intro p x hx
    exact (zfy p G) ((opCore.normal (p : ℕ) G).conj_mem x hx g)
  case one =>
    simp
  case mul =>
    intro x y hx hy
    have heq : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
    rw [heq]
    exact (fitting G).mul_mem hx hy
theorem zds
    (N : Type*) [Group N] [Finite N] [Group.IsNilpotent N] :
    ⨆ p : (Nat.card N).primeFactors,
        ((default : Sylow (p : ℕ) N) : Subgroup N) = ⊤ := by
  classical
  have hnormal : ∀ {p : ℕ} [Fact p.Prime] (P : Sylow p N), P.Normal := fun P =>
    Sylow.zcy P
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
theorem zhm [Finite G] [Group.IsNilpotent G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    (Subgroup.center ↥(P : Subgroup G)).map (P : Subgroup G).subtype ≤ Subgroup.center G := by
  classical
  intro z hz
  obtain ⟨zp, hzp_center, hzp_eq⟩ := hz
  have hzp_eqG : (zp : G) = z := hzp_eq
  have hzP : z ∈ (P : Subgroup G) := by
    rw [← hzp_eqG]
    exact zp.2
  rw [Subgroup.mem_center_iff]
  intro g
  have hg_sup :
      g ∈ ⨆ r : (Nat.card G).primeFactors,
          ((default : Sylow (r : ℕ) G) : Subgroup G) := by
    rw [zds G]
    exact trivial
  refine Subgroup.iSup_induction _ (C := fun x => x * z = z * x) hg_sup ?mem ?one ?mul
  · rintro ⟨r, hr⟩ x hx
    have hrprime : Fact r.Prime := ⟨Nat.prime_of_mem_primeFactors hr⟩
    by_cases hrp : r = p
    · subst p
      have hzqs : P.Normal := Sylow.zcy P
      have : Unique (Sylow r G) := Sylow.unique_of_normal P hzqs
      have hxP : x ∈ (P : Subgroup G) := by
        simpa [Subsingleton.elim (default : Sylow r G) P] using hx
      have hcomm := congrArg Subtype.val
        (Subgroup.mem_center_iff.mp hzp_center ⟨x, hxP⟩)
      simpa [hzp_eqG] using hcomm
    · have hzsd : ((default : Sylow r G) : Subgroup G).Normal :=
        Sylow.zcy _
      have hzqs : (P : Subgroup G).Normal := Sylow.zcy P
      have hdisjoint : Disjoint ((default : Sylow r G) : Subgroup G) (P : Subgroup G) :=
        IsPGroup.disjoint_of_ne r p hrp _ _ (default : Sylow r G).isPGroup' P.isPGroup'
      exact (Subgroup.commute_of_normal_of_disjoint _ _ hzsd hzqs hdisjoint _ _
        hx hzP).eq
  · simp
  · intro x y hx hy
    calc
      (x * y) * z = x * (y * z) := by group
      _ = x * (z * y) := by rw [hy]
      _ = (x * z) * y := by group
      _ = (z * x) * y := by rw [hx]
      _ = z * (x * y) := by group
theorem zhj [Finite G] [Group.IsNilpotent G]
    {p : ℕ} [Fact p.Prime] (hp : p ∈ (Nat.card G).primeFactors) :
    p ∈ (Nat.card ↥(Subgroup.center G)).primeFactors := by
  let P : Sylow p G := default
  let ZP : Subgroup G := (Subgroup.center ↥(P : Subgroup G)).map (P : Subgroup G).subtype
  have hp_dvd : p ∣ Nat.card G := (Nat.mem_primeFactors.mp hp).2.1
  have hP_ne : (P : Subgroup G) ≠ ⊥ := P.ne_bot_of_dvd_card hp_dvd
  have hZP_ne : ZP ≠ ⊥ := by
    dsimp [ZP]
    intro hbot
    have hcenter_bot : Subgroup.center ↥(P : Subgroup G) = ⊥ :=
      (Subgroup.map_eq_bot_iff_of_injective _ (P : Subgroup G).subtype_injective).mp hbot
    have : Nontrivial ↥(P : Subgroup G) := (P : Subgroup G).nontrivial_iff_ne_bot.mpr hP_ne
    exact (Subgroup.center _).nontrivial_iff_ne_bot.mp P.isPGroup'.center_nontrivial hcenter_bot
  have hzwk : ZP ≤ Subgroup.center G := by
    dsimp [ZP]
    exact zhm P
  have hzbat : IsPGroup p ZP := by
    dsimp [ZP]
    exact (P.isPGroup'.to_subgroup (Subgroup.center ↥(P : Subgroup G))).map
      (P : Subgroup G).subtype
  have hp_dvd_ZP : p ∣ Nat.card ↥ZP := by
    obtain ⟨n, hn⟩ := hzbat.exists_card_eq
    have hn0 : n ≠ 0 := by
      intro hn0
      apply hZP_ne
      apply Subgroup.card_eq_one.mp
      rw [hn, hn0, pow_zero]
    rw [hn]
    exact dvd_pow_self p hn0
  exact Nat.mem_primeFactors.mpr ⟨Fact.out, hp_dvd_ZP.trans
    (Subgroup.card_dvd_of_le hzwk), Nat.card_pos.ne'⟩
theorem zcm [Finite G] {N : Subgroup G} [N.Normal]
    [Group.IsNilpotent N] : N ≤ fitting G := by
  have hsup : (⊤ : Subgroup N).map N.subtype = N := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  rw [← hsup, ← zds N, Subgroup.map_iSup]
  refine iSup_le ?_
  rintro ⟨p, hp⟩
  have hp' : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hPN : (default : Sylow p N).Normal := Sylow.zcy _
  have : ((default : Sylow p N) : Subgroup N).Characteristic :=
    Sylow.characteristic_of_normal _ hPN
  have : (((default : Sylow p N) : Subgroup N).map N.subtype).Normal :=
    inferInstance
  have hpGroup : IsPGroup p (((default : Sylow p N) : Subgroup N).map N.subtype) :=
    (default : Sylow p N).2.map N.subtype
  calc ((default : Sylow p N) : Subgroup N).map N.subtype
      ≤ opCore p G := zbl hpGroup
    _ ≤ fitting G := zfy ⟨p, hp'.out⟩ G
theorem zdl
    (M : Type*) [Group M] [Finite M] [Nontrivial M] [Group.IsSolvable M] :
    fitting M ≠ ⊥ := by
  classical
  obtain ⟨N, hN⟩ := (Group.isSolvable_def M).mp inferInstance
  have hex : ∃ n, derivedSeries M n = ⊥ := ⟨N, hN⟩
  set n := Nat.find hex with hn_def
  have hn_bot : derivedSeries M n = ⊥ := Nat.find_spec hex
  have hn_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exfalso
      have : derivedSeries M 0 = ⊥ := h0 ▸ hn_bot
      rw [derivedSeries_zero] at this
      exact (bot_ne_top (α := Subgroup M)) this.symm
    · exact hpos
  set m := n - 1 with hm_def
  have hm_succ : m + 1 = n := by omega
  set L := derivedSeries M m with hL_def
  have hzpd : L ≠ ⊥ := by
    rw [hL_def]
    exact Nat.find_min hex (by omega)
  have hzbab : ⁅L, L⁆ = ⊥ := by
    rw [hL_def, ← derivedSeries_succ, hm_succ, hn_bot]
  have hzbac : IsMulCommutative L := by
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at hzbab
    refine ⟨⟨fun a b => ?_⟩⟩
    have ha_cent : (a : M) ∈ Subgroup.centralizer (L : Set M) := hzbab a.property
    rw [Subgroup.mem_centralizer_iff] at ha_cent
    apply Subtype.ext
    exact (ha_cent b.val b.property).symm
  have hzpt : L.Normal := by
    rw [hL_def]
    exact derivedSeries_normal M m
  have hzbor : Group.IsNilpotent ↥L := inferInstance
  have hzru : L ≤ fitting M := zcm
  intro hF_bot
  rw [hF_bot, le_bot_iff] at hzru
  exact hzpd hzru
theorem zhp [Finite G]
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
theorem zkq [Finite G] :
    fitting G = ⨆ p : (Nat.card G).primeFactors, opCore (p : ℕ) G := by
  apply le_antisymm
  ·
    refine iSup_le (fun p => ?_)
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    by_cases hmem : (p : ℕ) ∈ (Nat.card G).primeFactors
    ·
      exact le_iSup (fun q : (Nat.card G).primeFactors => opCore (q : ℕ) G) ⟨p, hmem⟩
    ·
      rw [zhp hmem]
      exact bot_le
  ·
    refine iSup_le (fun p => ?_)
    have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
    exact zfy ⟨(p : ℕ), hp⟩ G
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
      (ze p₁ G) (ze p₂ G)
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
      (ze p₁ G) (ze p₂ G)
  have hrange : f.range = fitting G := by
    rw [hf, Subgroup.noncommPiCoprod_range, ← zkq]
  let e : (∀ p : ps, opCore (p : ℕ) G) ≃* fitting G :=
    (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)
  have hnilp : ∀ p : ps, Group.IsNilpotent (opCore (p : ℕ) G) := by
    rintro ⟨p, hp⟩
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    exact (ze p G).isNilpotent
  have : ∀ p : ps, Group.IsNilpotent (opCore (p : ℕ) G) := hnilp
  have : Group.IsNilpotent (∀ p : ps, opCore (p : ℕ) G) := Group.isNilpotent_pi
  exact Group.nilpotent_of_mulEquiv e
theorem zjz [Finite G] {M : Subgroup G} [M.Normal] :
    (fitting ↥M).map M.subtype ≤ fitting G := by
  have : Finite ↥M := inferInstance
  have : Group.IsNilpotent ↥(fitting (↥M : Type _)) := fitting.isNilpotent
  have hNilp : Group.IsNilpotent ↥((fitting ↥M).map M.subtype) :=
    Group.nilpotent_of_mulEquiv (Subgroup.equivMapOfInjective (fitting ↥M) M.subtype
      M.subtype_injective)
  exact zcm
end
end Od.Isaacs.Ch01
end
section
open scoped IsMulCommutative
namespace Od.GroupTheory
def IsElementaryAbelian (p : ℕ) (G : Type*) [Group G] : Prop :=
  (∀ x y : G, x * y = y * x) ∧ (∀ x : G, x ^ p = 1)
namespace IsElementaryAbelian
variable {p : ℕ} {G : Type*} [Group G]
theorem comm (h : IsElementaryAbelian p G) (x y : G) : x * y = y * x := h.1 x y
theorem pow_eq_one (h : IsElementaryAbelian p G) (x : G) : x ^ p = 1 := h.2 x
theorem isPGroup (h : IsElementaryAbelian p G) : IsPGroup p G := fun x =>
  ⟨1, by simpa using h.pow_eq_one x⟩
theorem to_subgroup (h : IsElementaryAbelian p G) (H : Subgroup G) :
    IsElementaryAbelian p H := by
  refine ⟨?_, ?_⟩
  · intro x y
    ext
    exact h.comm (x : G) (y : G)
  · intro x
    ext
    exact h.pow_eq_one (x : G)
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
end Od.GroupTheory
namespace Subgroup
variable {G : Type*} [Group G]
def IsElementaryAbelian (H : Subgroup G) (p : ℕ) : Prop :=
  Od.GroupTheory.IsElementaryAbelian p ↥H
theorem IsElementaryAbelian.map {p : ℕ} {N : Type*} [Group N] {H : Subgroup G}
    {f : G →* N} (hf : Function.Injective f) (hH : H.IsElementaryAbelian p) :
    (H.map f).IsElementaryAbelian p :=
  Od.GroupTheory.IsElementaryAbelian.of_mulEquiv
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
theorem IsComplement'.zmk {N K U : Subgroup G} [N.Normal]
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
private theorem zlh (N U : Subgroup G) :
    Function.Injective (subgroupOfInclToN N U) := by
  intro x y h
  exact Subtype.ext (Subtype.ext (congrArg (fun t : N => (t : G)) h))
instance subgroupOf_isSolvable_of_isSolvable (N U : Subgroup G) [Group.IsSolvable N] :
    Group.IsSolvable (N.subgroupOf U) :=
  Group.isSolvable_of_isSolvable_injective (zlh N U)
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
private theorem zet {U K : Subgroup G} (hKU : K ≤ U) :
    (K.subgroupOf U).map U.subtype = K := by
  rw [subgroupOf, Subgroup.map_comap_eq, Subgroup.range_subtype, inf_of_le_right hKU]
omit [Finite G] in
private theorem znj {U : Subgroup G} (n' : ↥U) :
    U.subtype.comp ((MulAut.conj n').toMonoidHom) =
      ((MulAut.conj (n'.val : G)).toMonoidHom).comp U.subtype := by
  ext ⟨x, hx⟩
  rfl
omit [Finite G] in
private theorem zgq {U : Subgroup G} (n' : ↥U) (K : Subgroup G)
    (hKU : K ≤ U) :
    ((K.subgroupOf U).map (MulAut.conj n').toMonoidHom).map U.subtype =
      K.map (MulAut.conj (n'.val : G)).toMonoidHom := by
  rw [Subgroup.map_map, znj, ← Subgroup.map_map, zet hKU]
private theorem zjk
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
  have hzbau : Nat.card (N.subgroupOf U) ∣ Nat.card N :=
    Subgroup.card_comap_dvd_of_injective N U.subtype U.subtype_injective
  have hzyn : (N.subgroupOf U).index ∣ N.index :=
    Subgroup.relIndex_dvd_index_of_normal N U
  have h_cop : Nat.Coprime (Nat.card (N.subgroupOf U)) (N.subgroupOf U).index :=
    (h1.coprime_dvd_left hzbau).coprime_dvd_right hzyn
  have h_solv : Group.IsSolvable (N.subgroupOf U) ∨ Group.IsSolvable (↥U ⧸ N.subgroupOf U) := by
    rcases hSolv with h | h
    · left; have := h; infer_instance
    · right; have := h; infer_instance
  have hK_U : IsComplement' (N.subgroupOf U) (K.subgroupOf U) := hK.zmk hKU
  have hK'_U : IsComplement' (N.subgroupOf U) (K'.subgroupOf U) := hK'.zmk hK'U
  obtain ⟨n', hn'_mem, hconj⟩ := ih ↥U hcard_lt h_cop h_solv hK_U hK'_U
  refine ⟨n'.val, hn'_mem, ?_⟩
  have hpush : ((K.subgroupOf U).map (MulAut.conj n').toMonoidHom).map U.subtype =
               (K'.subgroupOf U).map U.subtype := by rw [hconj]
  rw [zgq n' K hKU, zet hK'U] at hpush
  exact hpush
omit [Finite G] in
private theorem zoh {L : Subgroup G} [L.Normal] (g : G) :
    (QuotientGroup.mk' L).comp (MulAut.conj g).toMonoidHom =
      ((MulAut.conj (QuotientGroup.mk g : G ⧸ L)).toMonoidHom).comp (QuotientGroup.mk' L) := by
  ext x
  change (QuotientGroup.mk (g * x * g⁻¹) : G ⧸ L) =
       (QuotientGroup.mk g) * (QuotientGroup.mk x) * (QuotientGroup.mk g)⁻¹
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
private theorem zmz
    (h1 : Nat.Coprime (Nat.card N) N.index)
    (hSolv : Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N))
    (ih : IH G)
    {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K')
    {L : Subgroup G} [L.Normal] (hzpd : L ≠ ⊥) :
    ∃ g : G, g ∈ N ∧ (K.map (MulAut.conj g).toMonoidHom) ⊔ L = K' ⊔ L := by
  have hcard_lt := Subgroup.zhc hzpd
  have hzbgg : Nat.Coprime (Nat.card N) (Nat.card K) := by
    rw [show Nat.card K = N.index from hK.symm.index_eq_card.symm]
    exact h1
  have hzbdj : Nat.Coprime (Nat.card N) (Nat.card K') := by
    rw [show Nat.card K' = N.index from hK'.symm.index_eq_card.symm]
    exact h1
  have hK_q : IsComplement' (N.map (QuotientGroup.mk' L)) (K.map (QuotientGroup.mk' L)) :=
    hK.map_mk' hzbgg L
  have hK'_q : IsComplement' (N.map (QuotientGroup.mk' L)) (K'.map (QuotientGroup.mk' L)) :=
    hK'.map_mk' hzbdj L
  have hzbje : Nat.Coprime (Nat.card (N.map (QuotientGroup.mk' L)))
                  (N.map (QuotientGroup.mk' L)).index :=
    (h1.coprime_dvd_left (Subgroup.card_map_dvd _ _)).coprime_dvd_right
      (N.index_map_dvd (QuotientGroup.mk'_surjective L))
  have hzbgh : Group.IsSolvable (N.map (QuotientGroup.mk' L)) ∨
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
  obtain ⟨x, hx_mem, hx_conj⟩ := ih (G ⧸ L) hcard_lt hzbje hzbgh hK_q hK'_q
  obtain ⟨g, hg_N, hg_eq⟩ := Subgroup.mem_map.mp hx_mem
  refine ⟨g, hg_N, ?_⟩
  have key : (K.map (MulAut.conj g).toMonoidHom).map (QuotientGroup.mk' L) =
             K'.map (QuotientGroup.mk' L) := by
    rw [Subgroup.map_map, zoh, ← Subgroup.map_map]
    rw [show (QuotientGroup.mk g : G ⧸ L) = x from hg_eq]
    exact hx_conj
  have heq := (Subgroup.map_eq_map_iff (f := QuotientGroup.mk' L)).mp key
  rwa [QuotientGroup.ker_mk'] at heq
omit [Finite G] in
private theorem zde
    {N L : Subgroup G} [N.Normal] [L.Normal] (hL_le : L ≤ N) (hL_ne : L ≠ ⊥)
    (hL_min : ∀ L' : Subgroup G, L'.Normal → L' ≤ L → L' ≠ ⊥ → L' = L)
    (hzre : Group.IsSolvable N) : IsMulCommutative L := by
  have hzbon : Group.IsSolvable N := hzre
  have hzbjf : ⁅L, L⁆ ≤ L := Subgroup.commutator_le_self L
  have hzyo : (⁅L, L⁆ : Subgroup G).Normal := Subgroup.commutator_normal L L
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
    have h_eq : (⁅L, L⁆ : Subgroup G) = L := hL_min _ hzyo hzbjf h
    have hzbjg : Group.IsSolvable L := by
      have : Group.IsSolvable (L.subgroupOf N) := inferInstance
      let e := (subgroupOfEquivOfLe hL_le).symm
      exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
    have hzbav : (⁅(⊤ : Subgroup ↥L), ⊤⁆ : Subgroup ↥L).map L.subtype = ⁅L, L⁆ := by
      rw [Subgroup.map_commutator, ← L.subtype.range_eq_map, Subgroup.range_subtype]
    have hzyp : (⁅(⊤ : Subgroup ↥L), ⊤⁆ : Subgroup ↥L).map L.subtype = L.subtype.range := by
      rw [hzbav, h_eq, Subgroup.range_subtype]
    have hzbaw : (⁅(⊤ : Subgroup ↥L), ⊤⁆ : Subgroup ↥L) = ⊤ := by
      have := Subgroup.map_eq_range_iff.mp hzyp
      rw [show L.subtype.ker = ⊥ from L.ker_subtype] at this
      exact codisjoint_bot.mp this
    have hzbgi : ∀ n, derivedSeries L n = ⊤ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [derivedSeries_succ]; rw [ih]; exact hzbaw
    have : Nontrivial ↥L := (Subgroup.bot_or_nontrivial L).resolve_left hL_ne
    obtain ⟨n, hn⟩ := hzbjg.solvable
    rw [hzbgi] at hn
    exact bot_lt_top.ne' hn
omit [Finite G] in
private theorem zhz
    {L : Subgroup G} [Finite G] [L.Normal] [Group.IsSolvable L]
    (hL_ne : L ≠ ⊥)
    (hL_min : ∀ L' : Subgroup G, L'.Normal → L' ≤ L → L' ≠ ⊥ → L' = L) :
    ∃ p : ℕ, p.Prime ∧ IsPGroup p L := by
  have hzbac : IsMulCommutative L :=
    zde (N := L) le_rfl hL_ne hL_min inferInstance
  have hzbax : Nontrivial L := (Subgroup.bot_or_nontrivial L).resolve_left hL_ne
  have hzyq : 1 < Nat.card L := Finite.one_lt_card
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hzyq.ne'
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
  have hzbjh : T.Characteristic := by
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
  have hzse : T ≠ ⊥ := by
    intro hbot
    have hx_T : x ∈ T := hx_pow
    rw [hbot, Subgroup.mem_bot] at hx_T
    exact hx_ne_one hx_T
  have hzbay : (T.map L.subtype).Normal := inferInstance
  have hTL_le : T.map L.subtype ≤ L := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  have hzbaz : T.map L.subtype ≠ ⊥ := by
    intro hbot
    have hT_eq : T = ⊥ := by
      have h : T.map L.subtype = (⊥ : Subgroup ↥L).map L.subtype := by
        rw [hbot, Subgroup.map_bot]
      exact Subgroup.map_injective L.subtype_injective h
    exact hzse hT_eq
  have hTL_eq : T.map L.subtype = L := hL_min _ hzbay hTL_le hzbaz
  have hT_top : T = ⊤ := by
    have hzbdk : (⊤ : Subgroup ↥L).map L.subtype = L := by
      rw [← L.subtype.range_eq_map, Subgroup.range_subtype]
    have hh : T.map L.subtype = (⊤ : Subgroup ↥L).map L.subtype := by
      rw [hzbdk, hTL_eq]
    exact Subgroup.map_injective L.subtype_injective hh
  intro x
  refine ⟨1, ?_⟩
  have hxT : x ∈ T := by rw [hT_top]; trivial
  change x ^ p = 1 at hxT
  rw [pow_one]
  exact hxT
omit [Finite G] [N.Normal] in
private theorem zfg {K : Subgroup G} [N.Normal]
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
    have hzbji :
        (MulOpposite.op (k⁻¹ : G)) • (⟨(K : Set G), hK.symm⟩ : N.LeftTransversal)
          = ⟨(K : Set G), hK.symm⟩ := Subtype.ext h_set
    exact congrArg Quotient.mk'' hzbji
  have hzyr : IsComplement' N (MulAction.stabilizer G αK) :=
    isComplement'_stabilizer_of_coprime hN
  have hzbgj : Nat.card K = N.index := hK.symm.index_eq_card.symm
  have hzys : Nat.card (MulAction.stabilizer G αK) = N.index :=
    hzyr.symm.index_eq_card.symm
  have h_eq : Nat.card (MulAction.stabilizer G αK) = Nat.card K := by
    rw [hzys, ← hzbgj]
  exact (Subgroup.eq_of_le_of_card_ge hK_le h_eq.le).symm
omit [Finite G] in
private theorem zng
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
  rw [zfg hN hK' αK' hαK',
      zfg hN hK αK hαK] at hstab
  exact hstab.symm
theorem zhr {N : Subgroup G} (hzpa : N.Normal) (hN : N ≠ ⊥) :
    ∃ L : Subgroup G, L.Normal ∧ L ≤ N ∧ L ≠ ⊥ ∧
      ∀ L' : Subgroup G, L'.Normal → L' ≤ L → L' ≠ ⊥ → L' = L := by
  let S : Set (Subgroup G) := {L | L.Normal ∧ L ≤ N ∧ L ≠ ⊥}
  have hS_fin : S.Finite := Set.toFinite S
  have hS_ne : S.Nonempty := ⟨N, hzpa, le_refl N, hN⟩
  obtain ⟨L, hL_min⟩ := hS_fin.exists_minimal hS_ne
  obtain ⟨⟨hzpt, hL_le, hL_ne⟩, hzbba⟩ := hL_min
  refine ⟨L, hzpt, hL_le, hL_ne, ?_⟩
  intro L' hzbbb hL'_le hL'_ne
  have hzbjj : L' ∈ S := ⟨hzbbb, hL'_le.trans hL_le, hL'_ne⟩
  exact le_antisymm hL'_le (hzbba hzbjj hL'_le)
private theorem step_caseA
    (h1 : Nat.Coprime (Nat.card N) N.index)
    (hzre : Group.IsSolvable N)
    (ih : IH G)
    {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K') :
    ∃ n : G, n ∈ N ∧ K.map (MulAut.conj n).toMonoidHom = K' := by
  by_cases hN_bot : N = ⊥
  · subst hN_bot
    have hK_top : K = ⊤ := by
      have := hK.sup_eq_top
      rwa [bot_sup_eq] at this
    have hzuz : K' = ⊤ := by
      have := hK'.sup_eq_top
      rwa [bot_sup_eq] at this
    refine ⟨1, (⊥ : Subgroup G).one_mem, ?_⟩
    rw [hK_top, hzuz]
    ext x
    simp
  have hzva : N.Normal := inferInstance
  obtain ⟨L, hzpt, hL_le, hzpd, hL_min⟩ :=
    zhr hzva hN_bot
  have : L.Normal := hzpt
  have hzbac : IsMulCommutative L :=
    zde hL_le hzpd hL_min hzre
  obtain ⟨g_f, hg_f_N, hzrk⟩ :=
    zmz h1 (Or.inl hzre) ih hK hK' hzpd
  have hzrl : IsComplement' N (K.map (MulAut.conj g_f).toMonoidHom) := by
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
      have hzpi : g_f⁻¹ * x * g_f ∈ (N ⊔ K : Subgroup G) := by
        rw [hK.sup_eq_top]; trivial
      rw [mem_sup_of_normal_left] at hzpi
      obtain ⟨n', hn'_N, k', hk'_K, hnk'⟩ := hzpi
      have hzud : N.Normal := inferInstance
      refine ⟨g_f * n' * g_f⁻¹, hzud.conj_mem n' hn'_N g_f,
              g_f * k' * g_f⁻¹, ?_, ?_⟩
      · exact Subgroup.mem_map.mpr ⟨k', hk'_K, rfl⟩
      ·
        change g_f * n' * g_f⁻¹ * (g_f * k' * g_f⁻¹) = x
        have : g_f * n' * g_f⁻¹ * (g_f * k' * g_f⁻¹) = g_f * (n' * k') * g_f⁻¹ := by group
        rw [this, hnk']
        group
  by_cases hH_top : (K.map (MulAut.conj g_f).toMonoidHom) ⊔ L = ⊤
  ·
    have hzyt : (K.map (MulAut.conj g_f).toMonoidHom) ⊓ L = ⊥ := by
      apply le_bot_iff.mp
      have h_KgN : (K.map (MulAut.conj g_f).toMonoidHom) ⊓ N = ⊥ := by
        rw [inf_comm]; exact hzrl.disjoint.eq_bot
      calc (K.map (MulAut.conj g_f).toMonoidHom) ⊓ L
          ≤ (K.map (MulAut.conj g_f).toMonoidHom) ⊓ N := inf_le_inf_left _ hL_le
        _ = ⊥ := h_KgN
    have hzbbc : IsComplement' (K.map (MulAut.conj g_f).toMonoidHom) L := by
      apply isComplement'_of_disjoint_and_mul_eq_univ
      · rw [disjoint_iff]; exact hzyt
      ·
        rw [Set.eq_univ_iff_forall]
        intro x
        have hx_top : x ∈ (K.map (MulAut.conj g_f).toMonoidHom ⊔ L : Subgroup G) := by
          rw [hH_top]; trivial
        rw [mem_sup_of_normal_right] at hx_top
        obtain ⟨k, hk, l, hl, hkl⟩ := hx_top
        exact ⟨k, hk, l, hl, hkl⟩
    have hzwl : Nat.card ↥L = Nat.card N := by
      have h1' : Nat.card (K.map (MulAut.conj g_f).toMonoidHom) * Nat.card ↥L = Nat.card G :=
        hzbbc.card_mul_card
      have h2' : Nat.card ↥N * Nat.card (K.map (MulAut.conj g_f).toMonoidHom) = Nat.card G :=
        hzrl.card_mul_card
      have h_swap : Nat.card (K.map (MulAut.conj g_f).toMonoidHom) * Nat.card ↥N = Nat.card G := by
        rw [mul_comm]; exact h2'
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1'.trans h_swap.symm)
    have hzbjk : L = N :=
      Subgroup.eq_of_le_of_card_ge hL_le hzwl.ge
    subst hzbjk
    exact zng h1 hK hK'
  ·
    have hKgU : K.map (MulAut.conj g_f).toMonoidHom ≤
                K.map (MulAut.conj g_f).toMonoidHom ⊔ L := le_sup_left
    have hK'U : K' ≤ K.map (MulAut.conj g_f).toMonoidHom ⊔ L := by
      rw [hzrk]; exact le_sup_left
    obtain ⟨n', hn'_N, h_conj⟩ :=
      zjk h1 (Or.inl hzre) ih hzrl hK' hKgU hK'U hH_top
    refine ⟨n' * g_f, N.mul_mem hn'_N hg_f_N, ?_⟩
    rw [show (MulAut.conj (n' * g_f)).toMonoidHom =
          (MulAut.conj n').toMonoidHom.comp (MulAut.conj g_f).toMonoidHom from ?_,
        ← Subgroup.map_map]
    · exact h_conj
    · ext x
      change n' * g_f * x * (n' * g_f)⁻¹ = n' * (g_f * x * g_f⁻¹) * n'⁻¹
      group
omit [Finite G] in
theorem zhx {N K : Subgroup G} [N.Normal]
    (hK : IsComplement' N K) (g : G) :
    IsComplement' N (K.map (MulAut.conj g).toMonoidHom) := by
  have hzpa : N.Normal := inferInstance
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
        have := hzpa.conj_mem x hxN g⁻¹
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
    have hzpi : g⁻¹ * x * g ∈ (N ⊔ K : Subgroup G) := by
      rw [hK.sup_eq_top]; trivial
    rw [mem_sup_of_normal_left] at hzpi
    obtain ⟨n', hn'_N, k', hk'_K, hnk'⟩ := hzpi
    refine ⟨g * n' * g⁻¹, hzpa.conj_mem n' hn'_N g,
            g * k' * g⁻¹, ?_, ?_⟩
    · exact Subgroup.mem_map.mpr ⟨k', hk'_K, rfl⟩
    · change g * n' * g⁻¹ * (g * k' * g⁻¹) = x
      have hcalc : g * n' * g⁻¹ * (g * k' * g⁻¹) = g * (n' * k') * g⁻¹ := by group
      rw [hcalc, hnk']
      group
private theorem step_caseB
    (h1 : Nat.Coprime (Nat.card N) N.index)
    (hzrm : Group.IsSolvable (G ⧸ N))
    (ih : IH G)
    {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K') :
    ∃ n : G, n ∈ N ∧ K.map (MulAut.conj n).toMonoidHom = K' := by
  by_cases hN_top : N = ⊤
  · subst hN_top
    have hK_bot : K = ⊥ := by
      have h_inf : ⊤ ⊓ K = ⊥ := hK.disjoint.eq_bot
      rwa [top_inf_eq] at h_inf
    have hzbjl : K' = ⊥ := by
      have h_inf : ⊤ ⊓ K' = ⊥ := hK'.disjoint.eq_bot
      rwa [top_inf_eq] at h_inf
    refine ⟨1, (⊤ : Subgroup G).one_mem, ?_⟩
    rw [hK_bot, hzbjl]
    ext x
    simp [Subgroup.mem_bot]
  by_cases hN_bot : N = ⊥
  · subst hN_bot
    have hK_top : K = ⊤ := by
      have hsup := hK.sup_eq_top
      rwa [bot_sup_eq] at hsup
    have hzuz : K' = ⊤ := by
      have hsup := hK'.sup_eq_top
      rwa [bot_sup_eq] at hsup
    refine ⟨1, (⊥ : Subgroup G).one_mem, ?_⟩
    rw [hK_top, hzuz]
    ext x
    simp
  have hzbnl : Nontrivial (G ⧸ N) := by
    have h_idx : 1 < N.index := Subgroup.one_lt_index_of_ne_top hN_top
    have h_card : 1 < Nat.card (G ⧸ N) := h_idx
    exact Finite.one_lt_card_iff_nontrivial.mp h_card
  have hzxa : (⊤ : Subgroup (G ⧸ N)) ≠ ⊥ := by
    intro h_eq
    obtain ⟨a, b, hab⟩ := exists_pair_ne (G ⧸ N)
    have ha : a ∈ (⊤ : Subgroup (G ⧸ N)) := trivial
    have hb : b ∈ (⊤ : Subgroup (G ⧸ N)) := trivial
    rw [h_eq, Subgroup.mem_bot] at ha hb
    exact hab (ha.trans hb.symm)
  obtain ⟨M_bar, hzwm, _, hzrv, hzbbd⟩ :=
    zhr (N := (⊤ : Subgroup (G ⧸ N))) inferInstance hzxa
  have : M_bar.Normal := hzwm
  let M : Subgroup G := M_bar.comap (QuotientGroup.mk' N)
  have hzsf : M.Normal := M_bar.normal_comap (QuotientGroup.mk' N)
  have hzpn : N ≤ M := by
    intro n hn
    change (QuotientGroup.mk n : G ⧸ N) ∈ M_bar
    rw [(QuotientGroup.eq_one_iff n).mpr hn]
    exact M_bar.one_mem
  have hzpb : M ≠ ⊥ := fun hbot => hN_bot (le_bot_iff.mp (hzpn.trans hbot.le))
  have : Group.IsSolvable M_bar := inferInstance
  obtain ⟨p, hp_prime, hp_pgroup⟩ :=
    zhz (L := M_bar) hzrv hzbbd
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨g_f, hg_f_N, hzrk⟩ :=
    zmz h1 (Or.inr hzrm) ih hK hK' hzpb
  set H := K.map (MulAut.conj g_f).toMonoidHom with hH_def
  have hzqa : IsComplement' N H := zhx hK g_f
  by_cases hzbad : H ⊔ M = ⊤
  ·
    have hzbdl : M ≤ N ⊔ H := by
      rw [hzqa.sup_eq_top]; exact le_top
    have h_M_eq : M = N ⊔ (M ⊓ H) := by
      exact Subgroup.zec hzpn hzbdl
    have hzbbe : (M ⊓ H : Subgroup G) ⊓ N = ⊥ := by
      have h_le : (M ⊓ H : Subgroup G) ⊓ N ≤ H ⊓ N := by
        intro x ⟨⟨_, hxH⟩, hxN⟩
        exact ⟨hxH, hxN⟩
      have hzbgk : (H : Subgroup G) ⊓ N = ⊥ := by
        rw [inf_comm]; exact hzqa.disjoint.eq_bot
      exact le_bot_iff.mp (h_le.trans hzbgk.le)
    have hzbbf : (M ⊓ H : Subgroup G) ⊔ N = M := by
      rw [sup_comm]; exact h_M_eq.symm
    have hzbdm : Nat.card (M ⊓ H : Subgroup G) * Nat.card N = Nat.card M := by
      have h_card := zbr (M ⊓ H : Subgroup G) N
      rw [hzbbe, Subgroup.card_bot, mul_one] at h_card
      have hzti : (↑(M ⊓ H : Subgroup G) * ↑N : Set G) = (↑M : Set G) := by
        rw [← Subgroup.mul_normal, hzbbf]
      rw [hzti] at h_card
      exact h_card.symm
    have hztj : Nat.card N * Nat.card M_bar = Nat.card M := by
      have hzbbg : M.index = M_bar.index :=
        M_bar.index_comap_of_surjective (QuotientGroup.mk'_surjective N)
      have hzxb : Nat.card ↥M * M.index = Nat.card G := M.card_mul_index
      have hztk : Nat.card ↥M_bar * M_bar.index = N.index := by
        rw [show N.index = Nat.card (G ⧸ N) from rfl]
        exact M_bar.card_mul_index
      have hzxc : Nat.card ↥N * N.index = Nat.card G := N.card_mul_index
      have hzyu : 0 < M.index :=
        Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      apply Nat.eq_of_mul_eq_mul_right hzyu
      calc Nat.card N * Nat.card M_bar * M.index
          = Nat.card N * (Nat.card M_bar * M_bar.index) := by rw [hzbbg]; ring
        _ = Nat.card N * N.index := by rw [hztk]
        _ = Nat.card G := hzxc
        _ = Nat.card M * M.index := hzxb.symm
    have hzsg : Nat.card (M ⊓ H : Subgroup G) = Nat.card M_bar := by
      have hN_pos : 0 < Nat.card N := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_right hN_pos
      rw [hzbdm, mul_comm, hztj]
    obtain ⟨k, hk_eq⟩ := hp_pgroup.exists_card_eq
    have hzqt : Nat.card ↥(M ⊓ H : Subgroup G) = p ^ k := by
      rw [hzsg, hk_eq]
    have hk_pos : 1 ≤ k := by
      by_contra h
      push Not at h
      interval_cases k
      rw [pow_zero] at hk_eq
      have hzbjm : Nontrivial M_bar :=
        (Subgroup.bot_or_nontrivial _).resolve_left hzrv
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
      intro hzbjn
      have hzwa : p ∣ Nat.gcd (Nat.card N) N.index := Nat.dvd_gcd hzbjn hp_dvd_idx
      rw [h1] at hzwa
      exact hp_prime.one_lt.ne' (Nat.dvd_one.mp hzwa)
    have hztl : Nat.card ↥N ≠ 0 := Nat.card_pos.ne'
    have hzrn : Nat.card ↥M_bar ≠ 0 := Nat.card_pos.ne'
    have hzqg : (Nat.card ↥M).factorization p = k := by
      rw [← hztj]
      rw [Nat.factorization_mul hztl hzrn]
      rw [Finsupp.add_apply]
      rw [Nat.factorization_eq_zero_of_not_dvd hp_not_dvd_N, zero_add]
      rw [hk_eq, hp_prime.factorization_pow, Finsupp.single_apply, if_pos rfl]
    have hzqr :
        Nat.card ((M ⊓ H : Subgroup G).subgroupOf M) = Nat.card ↥(M ⊓ H : Subgroup G) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : (M ⊓ H : Subgroup G) ≤ M)).toEquiv
    have hzro :
        Nat.card ((M ⊓ H : Subgroup G).subgroupOf M) = p ^ (Nat.card ↥M).factorization p := by
      rw [hzqr, hzqt, hzqg]
    have : Fact p.Prime := ⟨hp_prime⟩
    let P_H : Sylow p ↥M := Sylow.ofCard ((M ⊓ H : Subgroup G).subgroupOf M) hzro
    have hzboo : K' ⊔ M = ⊤ := by rw [← hzrk]; exact hzbad
    have hzbbh : M ≤ N ⊔ K' := by rw [hK'.sup_eq_top]; exact le_top
    have hzbdn : M = N ⊔ (M ⊓ K') :=
      Subgroup.zec hzpn hzbbh
    have hzyv : (M ⊓ K' : Subgroup G) ⊓ N = ⊥ := by
      have h_le : (M ⊓ K' : Subgroup G) ⊓ N ≤ K' ⊓ N := by
        intro x ⟨⟨_, hxK'⟩, hxN⟩
        exact ⟨hxK', hxN⟩
      have hzbdo : (K' : Subgroup G) ⊓ N = ⊥ := by
        rw [inf_comm]; exact hK'.disjoint.eq_bot
      exact le_bot_iff.mp (h_le.trans hzbdo.le)
    have hzyw : (M ⊓ K' : Subgroup G) ⊔ N = M := by
      rw [sup_comm]; exact hzbdn.symm
    have hzbbi : Nat.card (M ⊓ K' : Subgroup G) * Nat.card N = Nat.card M := by
      have h_card := zbr (M ⊓ K' : Subgroup G) N
      rw [hzyv, Subgroup.card_bot, mul_one] at h_card
      have hzti : (↑(M ⊓ K' : Subgroup G) * ↑N : Set G) = (↑M : Set G) := by
        rw [← Subgroup.mul_normal, hzyw]
      rw [hzti] at h_card
      exact h_card.symm
    have hzsa : Nat.card (M ⊓ K' : Subgroup G) = Nat.card M_bar := by
      have hN_pos : 0 < Nat.card N := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_right hN_pos
      rw [hzbbi, mul_comm, hztj]
    have hztm : Nat.card ↥(M ⊓ K' : Subgroup G) = p ^ k := by
      rw [hzsa, hk_eq]
    have hzqm :
        Nat.card ((M ⊓ K' : Subgroup G).subgroupOf M) =
          Nat.card ↥(M ⊓ K' : Subgroup G) :=
      Nat.card_congr
        (Subgroup.subgroupOfEquivOfLe
          (inf_le_left : (M ⊓ K' : Subgroup G) ≤ M)).toEquiv
    have hzrf :
        Nat.card ((M ⊓ K' : Subgroup G).subgroupOf M) = p ^ (Nat.card ↥M).factorization p := by
      rw [hzqm, hztm, hzqg]
    let P_K' : Sylow p ↥M := Sylow.ofCard ((M ⊓ K' : Subgroup G).subgroupOf M) hzrf
    obtain ⟨m_M, hzbdp⟩ : ∃ m_M : ↥M, m_M • P_K' = P_H :=
      MulAction.exists_smul_eq ↥M P_K' P_H
    let m : G := m_M.val
    have hm_M : m ∈ M := m_M.2
    have hzyx :
        ((M ⊓ K' : Subgroup G).subgroupOf M).map (MulAut.conj m_M).toMonoidHom =
          (M ⊓ H : Subgroup G).subgroupOf M := by
      have h := congr_arg (Sylow.toSubgroup) hzbdp
      rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at h
      exact h
    have h_push : (M ⊓ K' : Subgroup G).map (MulAut.conj m).toMonoidHom = M ⊓ H := by
      have h_rhs : ((M ⊓ H : Subgroup G).subgroupOf M).map M.subtype = M ⊓ H :=
        zet (inf_le_left : (M ⊓ H : Subgroup G) ≤ M)
      have hzbgl :
          (((M ⊓ K' : Subgroup G).subgroupOf M).map (MulAut.conj m_M).toMonoidHom).map M.subtype =
            (M ⊓ K' : Subgroup G).map (MulAut.conj m).toMonoidHom :=
        zgq m_M (M ⊓ K' : Subgroup G)
          (inf_le_left : (M ⊓ K' : Subgroup G) ≤ M)
      rw [← h_rhs, ← hzyx, hzbgl]
    set K'm : Subgroup G := K'.map (MulAut.conj m).toMonoidHom with hzbgm
    have hzwn : M ⊓ K'm = M ⊓ H := by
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
    have hL_eq : L = M ⊓ K'm := hzwn.symm
    have hzbjo : L ≤ H := inf_le_right
    have hzboc : L ≤ K'm := hL_eq ▸ inf_le_right
    have hzpd : L ≠ ⊥ := by
      intro hbot
      have h_card : Nat.card ↥L = 1 := by rw [hbot]; exact Subgroup.card_bot
      have : Nat.card ↥L = p ^ k := hzqt
      rw [h_card] at this
      have : p ^ k = 1 := this.symm
      have hk_pos' := Nat.one_le_iff_ne_zero.mp hk_pos
      have hp_gt_one : 1 < p := hp_prime.one_lt
      exact absurd this (Nat.ne_of_gt (Nat.one_lt_pow hk_pos' hp_gt_one))
    have hzbgn : H ≤ normalizer (L : Set G) := by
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
    have hzbbj : K'm ≤ normalizer (L : Set G) := by
      intro k hKmem
      rw [Subgroup.mem_normalizer_iff]
      intro x
      have : M.Normal := inferInstance
      constructor
      · intro hxL
        have hxL' : x ∈ (M ⊓ K'm : Subgroup G) := hL_eq ▸ hxL
        obtain ⟨hxM, hxK'm⟩ := hxL'
        have hzvb : (M ⊓ K'm : Subgroup G) = L := hL_eq.symm
        rw [← hzvb]
        refine ⟨(inferInstance : M.Normal).conj_mem _ hxM _, ?_⟩
        exact K'm.mul_mem (K'm.mul_mem hKmem hxK'm) (K'm.inv_mem hKmem)
      · intro hL
        have hL' : k * x * k⁻¹ ∈ (M ⊓ K'm : Subgroup G) := hL_eq ▸ hL
        obtain ⟨hcM, hcKm⟩ := hL'
        have hzvb : (M ⊓ K'm : Subgroup G) = L := hL_eq.symm
        rw [← hzvb]
        refine ⟨?_, ?_⟩
        · have : k⁻¹ * (k * x * k⁻¹) * k ∈ M := by
            have hin := (inferInstance : M.Normal).conj_mem (k * x * k⁻¹) hcM k⁻¹
            simpa [mul_assoc] using hin
          simpa [mul_assoc] using this
        · have : k⁻¹ * (k * x * k⁻¹) * k ∈ K'm :=
            K'm.mul_mem (K'm.mul_mem (K'm.inv_mem hKmem) hcKm) hKmem
          simpa [mul_assoc] using this
    have hzbbk : IsComplement' N K'm := zhx hK' m
    by_cases hzbae : normalizer (L : Set G) = ⊤
    ·
      have hzpt : L.Normal := by
        refine ⟨fun n hn g => ?_⟩
        have hg_mem : g ∈ normalizer (L : Set G) := by rw [hzbae]; trivial
        exact (Subgroup.mem_normalizer_iff.mp hg_mem n).mp hn
      obtain ⟨g', hg'_N, hzbbl⟩ :=
        zmz h1 (Or.inr hzrm) ih hzqa hK' hzpd
      have hzbgo : L ≤ H.map (MulAut.conj g').toMonoidHom := by
        intro x hxL
        rw [Subgroup.mem_map]
        refine ⟨g'⁻¹ * x * g', ?_, ?_⟩
        ·
          have h_in_L : g'⁻¹ * x * g' ∈ L := by
            have := hzpt.conj_mem x hxL g'⁻¹
            simpa [mul_assoc] using this
          exact hzbjo h_in_L
        · change g' * (g'⁻¹ * x * g') * g'⁻¹ = x; group
      have hzbjp : (H.map (MulAut.conj g').toMonoidHom) ⊔ L =
          H.map (MulAut.conj g').toMonoidHom :=
        sup_eq_left.mpr hzbgo
      have hzbbm : H.map (MulAut.conj g').toMonoidHom = K' ⊔ L := by
        rw [← hzbjp, hzbbl]
      have hzbdq : K' ≤ H.map (MulAut.conj g').toMonoidHom := by
        rw [hzbbm]; exact le_sup_left
      have hzbdr : IsComplement' N (H.map (MulAut.conj g').toMonoidHom) :=
        zhx hzqa g'
      have hzue : Nat.card ↥K' = Nat.card ↥(H.map (MulAut.conj g').toMonoidHom) :=
        hK'.symm.index_eq_card.symm.trans hzbdr.symm.index_eq_card
      have hzbds : K' = H.map (MulAut.conj g').toMonoidHom :=
        Subgroup.eq_of_le_of_card_ge hzbdq hzue.symm.le
      refine ⟨g' * g_f, N.mul_mem hg'_N hg_f_N, ?_⟩
      have hcomp : (MulAut.conj (g' * g_f)).toMonoidHom =
            (MulAut.conj g').toMonoidHom.comp (MulAut.conj g_f).toMonoidHom := by
        ext x
        change g' * g_f * x * (g' * g_f)⁻¹ = g' * (g_f * x * g_f⁻¹) * g'⁻¹
        group
      rw [hcomp, ← Subgroup.map_map]
      exact hzbds.symm
    ·
      obtain ⟨n', hn'_N, h_conj⟩ :=
        zjk h1 (Or.inr hzrm) ih hzqa hzbbk hzbgn hzbbj hzbae
      have hzbjq : K.map (MulAut.conj (m⁻¹ * n' * g_f)).toMonoidHom = K' := by
        have h1 : K.map (MulAut.conj g_f).toMonoidHom = H := rfl
        have h2 : H.map (MulAut.conj n').toMonoidHom = K'm := h_conj
        have h3 : K'm.map (MulAut.conj m⁻¹).toMonoidHom = K' := by
          rw [hzbgm, Subgroup.map_map]
          have hzbbn : (MulAut.conj m⁻¹).toMonoidHom.comp (MulAut.conj m).toMonoidHom =
              MonoidHom.id G := by
            ext x
            change m⁻¹ * (m * x * m⁻¹) * m⁻¹⁻¹ = x
            group
          rw [hzbbn]
          ext; simp
        have hcomp : (MulAut.conj (m⁻¹ * n' * g_f)).toMonoidHom =
              (MulAut.conj m⁻¹).toMonoidHom.comp
                ((MulAut.conj n').toMonoidHom.comp (MulAut.conj g_f).toMonoidHom) := by
          ext x
          change m⁻¹ * n' * g_f * x * (m⁻¹ * n' * g_f)⁻¹ =
            m⁻¹ * (n' * (g_f * x * g_f⁻¹) * n'⁻¹) * m⁻¹⁻¹
          group
        rw [hcomp, ← Subgroup.map_map, ← Subgroup.map_map, h1, h2, h3]
      have hzuf : (m⁻¹ * n' * g_f) ∈ (N ⊔ K : Subgroup G) := by
        rw [hK.sup_eq_top]; trivial
      rw [mem_sup_of_normal_left] at hzuf
      obtain ⟨n_N, hn_N_N, k_K, hk_K_K, hg_decomp⟩ := hzuf
      refine ⟨n_N, hn_N_N, ?_⟩
      have hcomp_NK : (MulAut.conj (n_N * k_K)).toMonoidHom =
            (MulAut.conj n_N).toMonoidHom.comp (MulAut.conj k_K).toMonoidHom := by
        ext x
        change n_N * k_K * x * (n_N * k_K)⁻¹ = n_N * (k_K * x * k_K⁻¹) * n_N⁻¹
        group
      have hzyy : K.map (MulAut.conj k_K).toMonoidHom = K := by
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
              rw [hzyy]
        _ = K.map (MulAut.conj (n_N * k_K)).toMonoidHom := by
              rw [hcomp_NK, ← Subgroup.map_map]
        _ = K.map (MulAut.conj (m⁻¹ * n' * g_f)).toMonoidHom := by rw [hg_decomp]
        _ = K' := hzbjq
  ·
    have hHU : H ≤ H ⊔ M := le_sup_left
    have hK'U : K' ≤ H ⊔ M := by rw [hzrk]; exact le_sup_left
    obtain ⟨n', hn'_N, h_conj⟩ :=
      zjk h1 (Or.inr hzrm) ih hzqa hK' hHU hK'U hzbad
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
theorem IsComplement'.zmt {G : Type u} [Group G] [Finite G]
    {N : Subgroup G} [N.Normal]
    (hN : Nat.Coprime (Nat.card N) N.index)
    (hSolv : Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N))
    {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K') :
    ∃ n : G, n ∈ N ∧ K.map (MulAut.conj n).toMonoidHom = K' :=
  SchurZassenhausConj.main_aux rfl hN hSolv hK hK'
end Subgroup
end
section
open Od.Isaacs.Ch01
namespace Od.Isaacs.Ch02
section
variable {G : Type*} [Group G]
def IsMinimalNormal (M : Subgroup G) : Prop :=
  M.Normal ∧ M ≠ ⊥ ∧ ∀ N : Subgroup G, N.Normal → N ≤ M → N = ⊥ ∨ N = M
theorem zcd [Finite G] (N : Subgroup G) [N.Normal]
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
      obtain ⟨K, hKnorm, hKleN, hzbgp, hKne_N⟩ := hmin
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
      obtain ⟨M, hMmin, hMleK⟩ := ih K hKnorm hcard_K_le hzbgp
      exact ⟨M, hMmin, hMleK.trans hKleN⟩
end
end Od.Isaacs.Ch02
end
section
open scoped commutatorElement Pointwise
namespace Od.Isaacs.Ch04
variable {G : Type*} [Group G]
theorem zgs
    {G : Type*} [Group G]
    (E : Subgroup G) [Group.IsSolvable ↥E] [Nontrivial ↥E] :
    ⁅E, E⁆ < E := by
  rw [← E.range_subtype, MonoidHom.range_eq_map, ← Subgroup.map_commutator,
      Subgroup.map_subtype_lt_map_subtype]
  exact Group.IsSolvable.commutator_lt_top_of_nontrivial ↥E
end Od.Isaacs.Ch04
end
section
namespace Od.Isaacs.Ch03
open SemidirectProduct
open scoped Pointwise
section
variable {N H : Type*} [Group N] [Group H] (φ : H →* MulAut N)
instance inl_range_normal : ((inl : N →* N ⋊[φ] H)).range.Normal := by
  rw [range_inl_eq_ker_rightHom]
  infer_instance
theorem zjh :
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
end Od.Isaacs.Ch03
end
section
namespace Od.Isaacs.Ch03
open SemidirectProduct
open scoped Pointwise
section
variable {G : Type*} [Group G]
open scoped commutatorElement in
theorem zhi {G : Type*} [Group G]
    {M : Subgroup G} [Group.IsSolvable ↥M] (hM : Od.Isaacs.Ch02.IsMinimalNormal M) :
    ∀ x ∈ M, ∀ y ∈ M, x * y = y * x := by
  have hztn : M.Normal := hM.1
  have hzpb : M ≠ ⊥ := hM.2.1
  have : Nontrivial ↥M := (Subgroup.nontrivial_iff_ne_bot M).mpr hzpb
  have hcomm_lt : ⁅M, M⁆ < M :=
    Od.Isaacs.Ch04.zgs M
  have hzyz : (⁅M, M⁆ : Subgroup G).Normal := inferInstance
  have hcomm_eq_bot : ⁅M, M⁆ = ⊥ := by
    rcases hM.2.2 ⁅M, M⁆ hzyz hcomm_lt.le with h | h
    · exact h
    · exact absurd h hcomm_lt.ne
  intro x hx y hy
  have hcomm_xy : ⁅x, y⁆ ∈ ⁅M, M⁆ := Subgroup.commutator_mem_commutator hx hy
  rw [hcomm_eq_bot, Subgroup.mem_bot] at hcomm_xy
  exact commutatorElement_eq_one_iff_mul_comm.mp hcomm_xy
theorem zf
    {M : Subgroup G} [Finite ↥M] [Group.IsSolvable ↥M]
    (hM : Od.Isaacs.Ch02.IsMinimalNormal M) :
    ∃ p : ℕ, p.Prime ∧ M.IsElementaryAbelian p := by
  have hztn : M.Normal := hM.1
  have hzpb : M ≠ ⊥ := hM.2.1
  have habel := zhi hM
  have hMcomm : IsMulCommutative ↥M :=
    ⟨⟨fun a b => Subtype.ext (habel a a.2 b b.2)⟩⟩
  have hMnt : Nontrivial ↥M := (Subgroup.nontrivial_iff_ne_bot M).mpr hzpb
  have hzza : 1 < Nat.card ↥M := Finite.one_lt_card
  obtain ⟨p, hp_prime, hp_dvd⟩ :=
    Nat.exists_prime_and_dvd hzza.ne'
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
  have hzbjh : T.Characteristic := by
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
  have hzse : T ≠ ⊥ := by
    intro hbot
    have hx_T : x ∈ T := hx_pow
    rw [hbot, Subgroup.mem_bot] at hx_T
    exact hx_ne_one hx_T
  have hzbbo : (T.map M.subtype).Normal := inferInstance
  have hzbgq : T.map M.subtype ≤ M := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  rcases hM.2.2 (T.map M.subtype) hzbbo hzbgq with hzbjr | hTM_eq
  · exfalso
    have hzbdt : T = ⊥ := by
      have : T.map M.subtype = (⊥ : Subgroup ↥M).map M.subtype := by
        rw [hzbjr, Subgroup.map_bot]
      exact Subgroup.map_injective M.subtype_injective this
    exact hzse hzbdt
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
theorem IsHallSubgroup.zmj {π : Set ℕ} {H : Subgroup G}
    (h : IsHallSubgroup π H) : ∀ p ∈ (Nat.card H).primeFactors, p ∈ π := h.1
theorem IsHallSubgroup.zow {π : Set ℕ} {H : Subgroup G}
    (h : IsHallSubgroup π H) : ∀ p ∈ H.index.primeFactors, p ∉ π := h.2
theorem IsHallSubgroup.bot_iff (π : Set ℕ) :
    IsHallSubgroup π (⊥ : Subgroup G) ↔ ∀ p ∈ (Nat.card G).primeFactors, p ∉ π := by
  unfold IsHallSubgroup
  rw [Subgroup.index_bot, Subgroup.card_bot, Nat.primeFactors_one]
  simp
theorem IsHallSubgroup.znv (π : Set ℕ) (h : Nat.card G = 1) :
    IsHallSubgroup π (⊥ : Subgroup G) := by
  rw [IsHallSubgroup.bot_iff]
  intro p hp
  rw [h, Nat.primeFactors_one] at hp
  exact absurd hp (Finset.notMem_empty p)
private theorem zod : ∀ n : ℕ,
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
      · exact ⟨⊥, IsHallSubgroup.znv π hG_one⟩
      ·
        have hzbnc : Nontrivial G :=
          Finite.one_lt_card_iff_nontrivial.mp
            (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Nat.card_pos.ne', hG_one⟩)
        obtain ⟨M, hM, _⟩ :=
          Od.Isaacs.Ch02.zcd (⊤ : Subgroup G) top_ne_bot
        have hztn : M.Normal := hM.1
        have hzpb : M ≠ ⊥ := hM.2.1
        obtain ⟨_p, _hp_prime, _hp_elem⟩ := zf hM
        have hzbnd : Nontrivial ↥M := (Subgroup.nontrivial_iff_ne_bot M).mpr hzpb
        have hzvc : 2 ≤ Nat.card ↥M := Finite.one_lt_card
        have hquot_card : Nat.card (G ⧸ M) ≤ n := by
          have key : Nat.card G = Nat.card (G ⧸ M) * Nat.card M :=
            Subgroup.card_eq_card_quotient_mul_card_subgroup M
          have hQ_pos : 0 < Nat.card (G ⧸ M) := Nat.card_pos
          have h1 : Nat.card (G ⧸ M) * 2 ≤ Nat.card G := by
            rw [key]
            exact Nat.mul_le_mul_left _ hzvc
          omega
        have hzbod : Group.IsSolvable (G ⧸ M) := inferInstance
        obtain ⟨Hbar, hHbar⟩ := ih (G ⧸ M) hquot_card π
        set H : Subgroup G := Subgroup.comap (QuotientGroup.mk' M) Hbar with hH_def
        have hzto : H.index = Hbar.index :=
          Hbar.index_comap_of_surjective (QuotientGroup.mk'_surjective (N := M))
        have hzwo : 0 < Hbar.index := Nat.pos_of_ne_zero
          (Subgroup.index_ne_zero_of_finite)
        have hzrp : Nat.card H = Nat.card Hbar * Nat.card ↥M := by
          have eq1 : Nat.card H * H.index = Nat.card G := Subgroup.card_mul_index H
          have eq2 : Nat.card Hbar * Hbar.index = Nat.card (G ⧸ M) :=
            Subgroup.card_mul_index Hbar
          have eq3 : Nat.card (G ⧸ M) * Nat.card ↥M = Nat.card G :=
            (Subgroup.card_eq_card_quotient_mul_card_subgroup M).symm
          have h_eq : Nat.card H * Hbar.index = (Nat.card Hbar * Nat.card ↥M) * Hbar.index := by
            calc Nat.card H * Hbar.index
                = Nat.card H * H.index := by rw [hzto]
              _ = Nat.card G := eq1
              _ = Nat.card (G ⧸ M) * Nat.card ↥M := eq3.symm
              _ = (Nat.card Hbar * Hbar.index) * Nat.card ↥M := by rw [eq2]
              _ = (Nat.card Hbar * Nat.card ↥M) * Hbar.index := by ring
          exact Nat.mul_right_cancel hzwo h_eq
        have hzbdu : ∃ k, Nat.card ↥M = _p ^ k := by
          have : Fact _p.Prime := ⟨_hp_prime⟩
          have hPG : IsPGroup _p ↥M := fun x => ⟨1, by
            rw [pow_one]
            exact _hp_elem.2 x⟩
          exact IsPGroup.iff_card.mp hPG
        have hzsh : ∀ q ∈ (Nat.card ↥M).primeFactors, q = _p := by
          obtain ⟨k, hk⟩ := hzbdu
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
            rw [hzrp] at hq_pf
            rw [Nat.mem_primeFactors] at hq_pf
            obtain ⟨hq_prime, hq_dvd, hq_ne0⟩ := hq_pf
            rcases hq_prime.dvd_mul.mp hq_dvd with hzbdv | h_in_M
            ·
              refine hHbar.1 q ?_
              exact Nat.mem_primeFactors.mpr ⟨hq_prime, hzbdv, Nat.card_pos.ne'⟩
            ·
              have hq_in_M_pf : q ∈ (Nat.card ↥M).primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hq_prime, h_in_M, Nat.card_pos.ne'⟩
              rw [hzsh q hq_in_M_pf]
              exact hp_pi
          ·
            rw [hzto]
            exact hHbar.2
        ·
          have hzbjs : M ≤ H := QuotientGroup.le_comap_mk' M Hbar
          have hzqu : Nat.card ↥(M.subgroupOf H) = Nat.card ↥M :=
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzbjs).toEquiv
          have hzbbp : Disjoint (Nat.card ↥M).primeFactors (Nat.card Hbar).primeFactors := by
            rw [Finset.disjoint_left]
            intro q hq_M hq_Hbar
            exact hp_pi (hzsh q hq_M ▸ hHbar.1 q hq_Hbar)
          have hztp : Nat.Coprime (Nat.card ↥M) (Nat.card Hbar) :=
            (Nat.disjoint_primeFactors Nat.card_pos.ne' Nat.card_pos.ne').mp hzbbp
          have hzbgr : (M.subgroupOf H).index = Nat.card Hbar := by
            have hzbaf : Nat.card ↥(M.subgroupOf H) * (M.subgroupOf H).index = Nat.card ↥H :=
              Subgroup.card_mul_index (M.subgroupOf H)
            rw [hzqu, hzrp] at hzbaf
            have hM_pos : 0 < Nat.card ↥M := Nat.card_pos
            have : Nat.card ↥M * (M.subgroupOf H).index = Nat.card ↥M * Nat.card Hbar := by
              rw [hzbaf, mul_comm (Nat.card Hbar)]
            exact Nat.mul_left_cancel hM_pos this
          have hzxd : Nat.Coprime (Nat.card ↥(M.subgroupOf H)) (M.subgroupOf H).index := by
            rw [hzqu, hzbgr]; exact hztp
          have : (M.subgroupOf H).Normal := hztn.subgroupOf H
          obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime hzxd
          have hzbgs : K.index = Nat.card ↥(M.subgroupOf H) := hK.index_eq_card
          have hzbjt : Nat.card ↥K = Nat.card Hbar := by
            have := hK.card_mul_card
            rw [hzqu, hzrp] at this
            have hM_pos : 0 < Nat.card ↥M := Nat.card_pos
            have h_eq : Nat.card ↥M * Nat.card ↥K = Nat.card ↥M * Nat.card Hbar := by
              rw [this, mul_comm]
            exact Nat.mul_left_cancel hM_pos h_eq
          have hzzb : Nat.card ↥(K.map H.subtype) = Nat.card Hbar := by
            rw [Subgroup.card_subtype, hzbjt]
          have hzxe : (K.map H.subtype).index = Nat.card ↥M * Hbar.index := by
            rw [Subgroup.index_map, Subgroup.ker_subtype, sup_bot_eq, hzbgs, hzqu,
                Subgroup.range_subtype, hzto]
          refine ⟨K.map H.subtype, ?_, ?_⟩
          ·
            intro q hq_pf
            rw [hzzb] at hq_pf
            exact hHbar.1 q hq_pf
          ·
            intro q hq_pf hq_pi
            rw [hzxe] at hq_pf
            rw [Nat.mem_primeFactors] at hq_pf
            obtain ⟨hq_prime, hq_dvd, _⟩ := hq_pf
            rcases hq_prime.dvd_mul.mp hq_dvd with h_in_M | hzxf
            ·
              have hq_in_M_pf : q ∈ (Nat.card ↥M).primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hq_prime, h_in_M, Nat.card_pos.ne'⟩
              have hq_eq_p : q = _p := hzsh q hq_in_M_pf
              rw [hq_eq_p] at hq_pi
              exact hp_pi hq_pi
            ·
              have hq_in_HbarIdx_pf : q ∈ Hbar.index.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hq_prime, hzxf, Subgroup.index_ne_zero_of_finite⟩
              exact hHbar.2 q hq_in_HbarIdx_pf hq_pi
theorem zos [Finite G] [Group.IsSolvable G] (π : Set ℕ) :
    ∃ H : Subgroup G, IsHallSubgroup π H :=
  zod (Nat.card G) G le_rfl π
end
end Od.Isaacs.Ch03
end
section
namespace Subgroup
variable {G : Type*} [Group G]
def IsPiSubgroup (π : Set ℕ) (N : Subgroup G) : Prop :=
  ∀ p ∈ (Nat.card N).primeFactors, p ∈ π
theorem zjw {G : Type*} [Group G] [Finite G] {π : Set ℕ} {p : ℕ}
    [Fact p.Prime] {X : Subgroup G} (hX : IsPGroup p ↥X) (hp : p ∈ π) : X.IsPiSubgroup π := by
  intro q hq
  obtain ⟨k, hk⟩ := hX.exists_card_eq
  rw [hk] at hq
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqp : q = p :=
    (Nat.prime_dvd_prime_iff_eq hq_prime Fact.out).mp
      (hq_prime.dvd_of_dvd_pow (Nat.mem_primeFactors.mp hq).2.1)
  rwa [hqp]
end Subgroup
end
section
namespace Od.Isaacs.Ch03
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
  have hzbju : φ h ∈ H.map φ.toMonoidHom := ⟨h, hh, rfl⟩
  exact le_iSup (fun K : {K : Subgroup G // K.Normal ∧ Subgroup.IsPiGroup π K} =>
    (K.val : Subgroup G)) ⟨H.map φ.toMonoidHom, hMapN, hMapPi⟩ hzbju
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
@[simp] theorem zdj (π : Set ℕ) (G : Type*) [Group G] :
    piFittingSeries π G 0 = ⊥ := rfl
theorem zy (π : Set ℕ) (G : Type*) [Group G] (n : ℕ) :
    piFittingSeries π G (n + 1) =
      Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
        (oPiCore π (G ⧸ piFittingSeries π G n) ⊔
         oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n)) := rfl
theorem zij (π : Set ℕ) (G : Type*) [Group G] (n : ℕ) :
    piFittingSeries π G n ≤ piFittingSeries π G (n + 1) := by
  intro g hg
  rw [zy, Subgroup.mem_comap]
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
theorem zhn {G : Type*} [Group G] (π : Set ℕ)
    {H : Subgroup G} [H.Normal] (hHpi : Subgroup.IsPiGroup π H)
    (hCore : oPiCore π G = ⊥) :
    H = ⊥ := by
  rw [eq_bot_iff, ← hCore]
  exact hHpi.le_oPiCore
theorem Nat.zs
    {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) {π : Set ℕ}
    (hnPi : ∀ p ∈ n.primeFactors, p ∈ π)
    (hmPi' : ∀ p ∈ m.primeFactors, p ∉ π) :
    Nat.Coprime n m := by
  rw [← Nat.disjoint_primeFactors hn hm, Finset.disjoint_left]
  intro p hp_n hp_m
  exact absurd (hnPi p hp_n) (hmPi' p hp_m)
theorem zlp {G : Type*} [Group G] [Finite G] (π : Set ℕ)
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
theorem IsPiGroup.zlk {H : Type*} [Group H] [Finite H]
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
theorem Subgroup.IsPiGroup.zou {G : Type*} [Group G] [Finite G] {π : Set ℕ}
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
  have hzbbq : Nat.card (↑H * ↑K : Set G) * Nat.card ↥(H ⊓ K)
      = Nat.card H * Nat.card K :=
    Subgroup.zbr H K
  have hdvd : Nat.card ↥(H ⊔ K) ∣ Nat.card ↥H * Nat.card ↥K := by
    rw [hcard_eq]
    exact ⟨_, hzbbq.symm⟩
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
      exact ⟨inferInstance, Subgroup.IsPiGroup.zou ha₁Pi ha₂Pi⟩
    · intro b _
      exact ⟨b.2.1, b.2.2⟩
  exact hgoal.2
theorem Subgroup.IsPiGroup.zjj
    {G : Type*} [Group G] [Finite G] {π : Set ℕ}
    {N : Subgroup G} [N.Normal] {K : Subgroup G}
    (hMap : Subgroup.IsPiGroup π (K.map (QuotientGroup.mk' N))) :
    ∀ p ∈ (Nat.card ((↥K) ⧸ (N.subgroupOf K))).primeFactors, p ∈ π := by
  intro p hp
  rw [Subgroup.zm N K] at hp
  exact hMap p hp
theorem zgu
    {G : Type*} [Group G] [Finite G] [Nontrivial G] [Group.IsSolvable G] (π : Set ℕ) :
    oPiCore π G ≠ ⊥ ∨ oPiCore {p | p ∉ π} G ≠ ⊥ := by
  have hzbdw : (⊤ : Subgroup G) ≠ ⊥ := top_ne_bot
  obtain ⟨M, hMin, _⟩ :=
    Od.Isaacs.Ch02.zcd _ hzbdw
  have hzxg : M.Normal := hMin.1
  have hzpb : M ≠ ⊥ := hMin.2.1
  obtain ⟨p, hp_prime, hElem⟩ := zf hMin
  have hpFact : Fact p.Prime := ⟨hp_prime⟩
  have hzbdx : IsPGroup p ↥M := fun x => ⟨1, by
    rw [pow_one]; exact hElem.pow_eq_one x⟩
  obtain ⟨n, hn_card⟩ := (IsPGroup.iff_card (G := ↥M)).mp hzbdx
  have hMnt : Nontrivial ↥M := (Subgroup.nontrivial_iff_ne_bot M).mpr hzpb
  have hzug : 1 < Nat.card ↥M := Finite.one_lt_card
  have hn_ne : n ≠ 0 := by
    intro h
    rw [h, pow_zero] at hn_card
    rw [hn_card] at hzug
    exact absurd hzug (lt_irrefl _)
  have hPF : (Nat.card ↥M).primeFactors = {p} := by
    rw [hn_card]
    exact Nat.primeFactors_prime_pow hn_ne hp_prime
  by_cases hp_pi : p ∈ π
  · left
    intro hbot
    have hzbjv : Subgroup.IsPiGroup π M := by
      intro q hq
      rw [hPF, Finset.mem_singleton] at hq
      exact hq ▸ hp_pi
    have hMle : M ≤ oPiCore π G :=
      le_iSup (fun K : {K : Subgroup G // K.Normal ∧ Subgroup.IsPiGroup π K} =>
        (K.val : Subgroup G)) ⟨M, hzxg, hzbjv⟩
    have : M = ⊥ := le_antisymm (hbot ▸ hMle) bot_le
    exact hzpb this
  · right
    intro hbot
    have hzbgt : Subgroup.IsPiGroup {q | q ∉ π} M := by
      intro q hq
      rw [hPF, Finset.mem_singleton] at hq
      exact hq ▸ hp_pi
    have hMle : M ≤ oPiCore {q | q ∉ π} G :=
      le_iSup (fun K : {K : Subgroup G // K.Normal ∧ Subgroup.IsPiGroup {q | q ∉ π} K} =>
        (K.val : Subgroup G)) ⟨M, hzxg, hzbgt⟩
    have : M = ⊥ := le_antisymm (hbot ▸ hMle) bot_le
    exact hzpb this
theorem oPiCore.zke {G H : Type*} [Group G] [Finite G] [Group H] (π : Set ℕ)
    (f : G →* H) (hf : Function.Surjective f) :
    (oPiCore π G).map f ≤ oPiCore π H := by
  rw [oPiCore, Subgroup.map_iSup]
  refine iSup_le ?_
  rintro ⟨K, hKN, hKpi⟩
  have hKmapN : (K.map f).Normal := hKN.map f hf
  have hzbjw : Subgroup.IsPiGroup π (K.map f) :=
    fun p hp => hKpi p (Nat.primeFactors_mono (K.card_map_dvd f) Nat.card_pos.ne' hp)
  exact Subgroup.IsPiGroup.le_oPiCore hzbjw
private theorem oPiCore.zll {G H : Type*} [Group G] [Group H]
    (π : Set ℕ) (e : G ≃* H) :
    (oPiCore π G).map (e : G →* H) ≤ oPiCore π H := by
  rw [oPiCore, Subgroup.map_le_iff_le_comap]
  refine iSup_le fun N => ?_
  rw [← Subgroup.map_le_iff_le_comap]
  have : (N.val.map (e : G →* H)).Normal := N.2.1.map _ e.surjective
  refine Subgroup.IsPiGroup.le_oPiCore fun q hq => N.2.2 q ?_
  rwa [Nat.card_congr (Subgroup.equivMapOfInjective N.val (e : G →* H) e.injective).toEquiv]
theorem oPiCore.zhy {G H : Type*} [Group G] [Group H]
    (π : Set ℕ) (e : G ≃* H) :
    (oPiCore π G).map e = oPiCore π H := by
  refine le_antisymm (oPiCore.zll π e) ?_
  have h := Subgroup.map_mono (f := (e : G →* H)) (oPiCore.zll π e.symm)
  rwa [Subgroup.map_map,
    show ((e : G →* H).comp (e.symm : H →* G)) = MonoidHom.id H from by ext x; simp,
    Subgroup.map_id] at h
theorem oPiCore.zna {G H : Type*} [Group G] [Group H] [Finite H] (π : Set ℕ)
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
theorem zgh {G : Type*} [Group G] [Finite G] (π : Set ℕ) :
    oPiCore π (G ⧸ oPiCore π G) = ⊥ := by
  let N : Subgroup G := oPiCore π G
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  let Kbar : Subgroup (G ⧸ N) := oPiCore π (G ⧸ N)
  let K : Subgroup G := Kbar.comap q
  have hzpa : N.Normal := inferInstance
  have hzpe : K.Normal := inferInstance
  have hzbag : N ≤ K := by
    intro x hx
    change q x ∈ Kbar
    rw [show q x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact Kbar.one_mem
  have hK_map : K.map q = Kbar := by
    dsimp [K, q]
    exact Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) Kbar
  have hzbgu : Subgroup.IsPiGroup π (K.map q) := by
    rw [hK_map]
    exact oPiCore.isPiGroup π
  have hzbgv : Subgroup.IsPiGroup π (N.subgroupOf K) :=
    Subgroup.IsPiGroup.subgroupOf hzbag (oPiCore.isPiGroup π)
  have hzbdy :
      ∀ p ∈ (Nat.card (↥K ⧸ N.subgroupOf K)).primeFactors, p ∈ π :=
    Subgroup.IsPiGroup.zjj hzbgu
  have hK_pi : Subgroup.IsPiGroup π K :=
    IsPiGroup.zlk (N.subgroupOf K) hzbgv hzbdy
  have hzbjx : K ≤ N := hK_pi.le_oPiCore
  have hzbjy : K = N := le_antisymm hzbjx hzbag
  have hzbbr : N.map q = ⊥ := by
    rw [Subgroup.map_eq_bot_iff N]
    dsimp [q]
    rw [QuotientGroup.ker_mk']
  calc
    Kbar = K.map q := hK_map.symm
    _ = N.map q := by rw [hzbjy]
    _ = ⊥ := hzbbr
theorem oPiCore.zox {G : Type*} [Group G] [Finite G] (π : Set ℕ) :
    oPiCore π G ⊓ oPiCore {p | p ∉ π} G = ⊥ := by
  apply Disjoint.eq_bot
  apply Subgroup.disjoint_of_coprime_natCard
  exact Nat.zs
    Nat.card_pos.ne' Nat.card_pos.ne'
    (oPiCore.isPiGroup π) (oPiCore.isPiGroup _)
private theorem zky {Q : Type*} [Group Q] [Finite Q] (π : Set ℕ)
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
    Nat.zs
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
private lemma zgo (π : Set ℕ) {G : Type*} [Group G] [Finite G]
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
    (Subgroup.zm F' S).symm
  have hKK' : (F.subgroupOf N).subgroupOf S ≤ F'.subgroupOf S := fun x hx => hF'_le hx
  have hzbbs : Nat.card (↥S ⧸ F'.subgroupOf S) ∣
      Nat.card (↥S ⧸ (F.subgroupOf N).subgroupOf S) := by
    apply Subgroup.card_dvd_of_surjective
      (QuotientGroup.map ((F.subgroupOf N).subgroupOf S) (F'.subgroupOf S) (MonoidHom.id ↥S)
        (fun x hx => by simpa using hKK' hx))
    apply QuotientGroup.map_surjective_of_surjective
    exact QuotientGroup.mk_surjective
  have hztq : Nat.card (↥S ⧸ (F.subgroupOf N).subgroupOf S) = Nat.card (↥S ⧸ φ.ker) := by
    rw [hφ_ker]
  have hzzc : Nat.card (↥S ⧸ φ.ker) = Nat.card ↥φ.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have hzzd : Nat.card ↥φ.range ∣ Nat.card ↥(H.map (QuotientGroup.mk' F)) :=
    Subgroup.card_dvd_of_le hφ_range
  have hT_dvd : Nat.card ↥(S.map (QuotientGroup.mk' F')) ∣
      Nat.card ↥(H.map (QuotientGroup.mk' F)) := by
    calc Nat.card ↥(S.map (QuotientGroup.mk' F'))
        = Nat.card (↥S ⧸ F'.subgroupOf S) := h_T_eq
      _ ∣ Nat.card (↥S ⧸ (F.subgroupOf N).subgroupOf S) := hzbbs
      _ = Nat.card (↥S ⧸ φ.ker) := hztq
      _ = Nat.card ↥φ.range := hzzc
      _ ∣ Nat.card ↥(H.map (QuotientGroup.mk' F)) := hzzd
  exact hH_pi p (Nat.primeFactors_mono hT_dvd Nat.card_pos.ne' hp)
private theorem zlg (π : Set ℕ) (G : Type*) [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] : ∀ n,
    (piFittingSeries π G n).map (QuotientGroup.mk' N) ≤ piFittingSeries π (G ⧸ N) n := by
  intro n
  induction n with
  | zero => simp [zdj, Subgroup.map_bot]
  | succ n ih =>
    intro x hx
    obtain ⟨g, hg, rfl⟩ := hx
    have hg' : (QuotientGroup.mk' (piFittingSeries π G n)) g ∈
        oPiCore π (G ⧸ piFittingSeries π G n) ⊔
        oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n) := by
      rw [zy] at hg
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
    rw [zy, Subgroup.mem_comap, hQ_eq]
    have hzbjz : (oPiCore π (G ⧸ piFittingSeries π G n) ⊔
        oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n)).map Q ≤
        oPiCore π ((G ⧸ N) ⧸ piFittingSeries π (G ⧸ N) n) ⊔
        oPiCore {p | p ∉ π} ((G ⧸ N) ⧸ piFittingSeries π (G ⧸ N) n) := by
      rw [Subgroup.map_sup]
      exact sup_le_sup (oPiCore.zke π Q hQsurj)
                       (oPiCore.zke {p | p ∉ π} Q hQsurj)
    exact hzbjz ⟨_, hg', rfl⟩
instance quotient_isPiSeparable (π : Set ℕ) (G : Type*) [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsPiSeparable π G] : IsPiSeparable π (G ⧸ N) where
  exists_top := by
    obtain ⟨n, hn⟩ := IsPiSeparable.exists_top (π := π) (G := G)
    refine ⟨n, ?_⟩
    have hmap := zlg π G N n
    rw [hn, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)] at hmap
    exact top_le_iff.mp hmap
private theorem zki (π : Set ℕ)
    (G : Type*) [Group G] [Finite G] (N : Subgroup G) : ∀ n,
    (piFittingSeries π G n).subgroupOf N ≤ piFittingSeries π N n := by
  intro n
  induction n with
  | zero =>
    rw [zdj, Subgroup.bot_subgroupOf, zdj]
  | succ n ih =>
    intro x hx
    have hzbnr : (piFittingSeries π G n).Normal := piFittingSeries.normal π G n
    have hzbnm : (piFittingSeries π N n).Normal := piFittingSeries.normal π N n
    rw [Subgroup.mem_subgroupOf, zy, Subgroup.mem_comap] at hx
    obtain ⟨k₁, k₂, hsum, hk₁mem, hk₂mem⟩ :=
      zky π (oPiCore.isPiGroup π) (oPiCore.isPiGroup _)
        (oPiCore.zox π) hx
    rw [zy, Subgroup.mem_comap]
    have hx_zpow : x = x^k₁ * x^k₂ := by
      rw [← zpow_add, hsum, zpow_one]
    rw [hx_zpow, map_mul]
    have hzbgw : piFittingSeries π G n ≤
        Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
          (oPiCore π (G ⧸ piFittingSeries π G n)) := by
      calc
        piFittingSeries π G n = (QuotientGroup.mk' (piFittingSeries π G n)).ker :=
          (QuotientGroup.ker_mk' _).symm
        _ ≤ Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
            (oPiCore π (G ⧸ piFittingSeries π G n)) :=
          Subgroup.ker_le_comap _ _
    have hzbdz : piFittingSeries π G n ≤
        Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
          (oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n)) := by
      calc
        piFittingSeries π G n = (QuotientGroup.mk' (piFittingSeries π G n)).ker :=
          (QuotientGroup.ker_mk' _).symm
        _ ≤ Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
            (oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n)) :=
          Subgroup.ker_le_comap _ _
    have hzxh : (Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
          (oPiCore π (G ⧸ piFittingSeries π G n))).map
          (QuotientGroup.mk' (piFittingSeries π G n)) =
        oPiCore π (G ⧸ piFittingSeries π G n) := by
      rw [Subgroup.map_comap_eq,
          MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)]
      exact top_inf_eq _
    have hzwp : (Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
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
      rw [hzxh]; exact oPiCore.isPiGroup π
    have hzbka : Subgroup.IsPiGroup {p | p ∉ π}
        ((Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
          (oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n))).map
          (QuotientGroup.mk' (piFittingSeries π G n))) := by
      rw [hzwp]; exact oPiCore.isPiGroup _
    have hT1 : ((Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
        (oPiCore π (G ⧸ piFittingSeries π G n))).subgroupOf N).map
        (QuotientGroup.mk' (piFittingSeries π N n)) ≤
        oPiCore π (↥N ⧸ piFittingSeries π N n) :=
      zgo π hzbgw hHπ_pi ih
    have hT2 : ((Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
        (oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n))).subgroupOf N).map
        (QuotientGroup.mk' (piFittingSeries π N n)) ≤
        oPiCore {p | p ∉ π} (↥N ⧸ piFittingSeries π N n) :=
      zgo {p | p ∉ π} hzbdz hzbka ih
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
theorem Subgroup.zkd (π : Set ℕ)
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [IsPiSeparable π G] :
    IsPiSeparable π ↥N where
  exists_top := by
    obtain ⟨n, hn⟩ := IsPiSeparable.exists_top (π := π) (G := G)
    refine ⟨n, ?_⟩
    have hle := zki π G N n
    rw [hn, Subgroup.top_subgroupOf] at hle
    exact top_le_iff.mp hle
instance normalSubgroup_isPiSeparable (π : Set ℕ) (G : Type*) [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsPiSeparable π G] : IsPiSeparable π ↥N :=
  Subgroup.zkd π N
theorem zgp (π : Set ℕ) {G : Type*} [Group G] (n : ℕ) :
    piFittingSeries π G n < piFittingSeries π G (n + 1) ↔
      (oPiCore π (G ⧸ piFittingSeries π G n) ⊔
        oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n)) ≠ ⊥ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · intro hzbea
    apply ne_of_lt h
    rw [zy, hzbea]
    rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
  · refine lt_of_le_of_ne (zij π G n) ?_
    intro h_eq
    apply h
    have hSurj : Function.Surjective (QuotientGroup.mk' (piFittingSeries π G n)) :=
      QuotientGroup.mk'_surjective _
    apply Subgroup.comap_injective hSurj
    rw [MonoidHom.comap_bot, QuotientGroup.ker_mk', ← zy, h_eq]
end
end Od.Isaacs.Ch03
end
section
instance SemidirectProduct.finite {N G : Type*} [Group N] [Group G] [Finite N] [Finite G]
    {φ : G →* MulAut N} : Finite (N ⋊[φ] G) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm
end
section
namespace Od.Isaacs.Ch03
open scoped Pointwise
section
variable {G : Type*} [Group G]
private theorem zck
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
    exact (oPiCore.zna π q hq_inj).trans (le_of_eq hbot)
  · rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
    exact bot_le
theorem zii
    {G : Type*} [Group G] [Finite G] (π : Set ℕ) [Nontrivial G] [IsPiSeparable π G] :
    (oPiCore π G ⊔ oPiCore {p | p ∉ π} G) ≠ ⊥ := by
  have hzbbt : piFittingSeries π G 1 ≠ ⊥ := by
    intro hF1
    obtain ⟨n, hn⟩ := IsPiSeparable.exists_top (π := π) (G := G)
    have hzbeb : (oPiCore π (G ⧸ (⊥ : Subgroup G)) ⊔
        oPiCore {p | p ∉ π} (G ⧸ (⊥ : Subgroup G))) = ⊥ := by
      apply Subgroup.comap_injective (QuotientGroup.mk'_surjective (⊥ : Subgroup G))
      rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
      exact hF1
    have hzbec : ∀ n, piFittingSeries π G n = ⊥ := by
      intro n
      induction n with
      | zero =>
        exact zdj π G
      | succ n ih =>
        let e : G ⧸ piFittingSeries π G n ≃* G ⧸ (⊥ : Subgroup G) :=
          QuotientGroup.quotientMulEquivOfEq ih
        let Sₙ : Subgroup (G ⧸ piFittingSeries π G n) :=
          oPiCore π (G ⧸ piFittingSeries π G n) ⊔
            oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n)
        have hzbkb : Sₙ.map e.toMonoidHom =
            oPiCore π (G ⧸ (⊥ : Subgroup G)) ⊔
              oPiCore {p | p ∉ π} (G ⧸ (⊥ : Subgroup G)) := by
          dsimp [Sₙ, e]
          rw [Subgroup.map_sup, oPiCore.zhy π,
            oPiCore.zhy {p | p ∉ π}]
        have hzbkc : Sₙ = ⊥ := by
          refine (Subgroup.map_eq_bot_iff_of_injective (f := e.toMonoidHom)
            (H := Sₙ) e.injective).mp ?_
          rw [hzbkb, hzbeb]
        rw [zy]
        change Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n)) Sₙ = ⊥
        rw [hzbkc, MonoidHom.comap_bot, QuotientGroup.ker_mk', ih]
    have htop_bot : (⊤ : Subgroup G) = ⊥ := by
      rw [← hn, hzbec n]
    exact top_ne_bot htop_bot
  have hF0_lt : piFittingSeries π G 0 < piFittingSeries π G 1 := by
    refine lt_of_le_of_ne (zij π G 0) ?_
    intro hEq
    exact hzbbt (by rw [← hEq, zdj])
  have hQsup0 :=
    (zgp π (G := G) 0).mp hF0_lt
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
  have hzbkd : oPiCore π (G ⧸ (⊥ : Subgroup G)) = ⊥ :=
    zck π hπ_bot
  have hzbgx : oPiCore {p | p ∉ π} (G ⧸ (⊥ : Subgroup G)) = ⊥ :=
    zck {p | p ∉ π} hπ'_bot
  exact hQsup (by rw [hzbkd, hzbgx, bot_sup_eq])
theorem zdr
    {G : Type*} [Group G] [Finite G] (π : Set ℕ) [Nontrivial G] [IsPiSeparable π G] :
    oPiCore π G ≠ ⊥ ∨ oPiCore {p | p ∉ π} G ≠ ⊥ := by
  have hsup := zii (G := G) π
  by_cases hπ : oPiCore π G = ⊥
  · right
    intro hπ'
    exact hsup (by rw [hπ, hπ', bot_sup_eq])
  · exact Or.inl hπ
end
end Od.Isaacs.Ch03
end
section
namespace Od.Isaacs.Ch03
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
      · have hzbbu : piFittingSeries π G n < ⊤ := lt_of_le_of_ne le_top h_top
        have : Nontrivial (G ⧸ piFittingSeries π G n) := by
          rw [QuotientGroup.nontrivial_iff]
          exact ne_of_lt hzbbu
        have : Group.IsSolvable (G ⧸ piFittingSeries π G n) := inferInstance
        have hOplus : oPiCore π (G ⧸ piFittingSeries π G n) ⊔
            oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n) ≠ ⊥ := by
          rcases zgu (G := G ⧸ piFittingSeries π G n) π with
            hπ | hπ'
          · intro h; exact hπ (le_bot_iff.mp (h ▸ le_sup_left))
          · intro h; exact hπ' (le_bot_iff.mp (h ▸ le_sup_right))
        have hFn_lt : piFittingSeries π G n < piFittingSeries π G (n + 1) :=
          (zgp π n).mpr hOplus
        have hcard_lt : Nat.card (piFittingSeries π G n) <
            Nat.card (piFittingSeries π G (n + 1)) := by
          rcases lt_iff_le_and_ne.mp hFn_lt with ⟨hle, hne⟩
          refine lt_of_le_of_ne (Subgroup.card_le_of_le hle) ?_
          intro hcard_eq
          exact hne (Subgroup.eq_of_le_of_card_ge hle (le_of_eq hcard_eq.symm))
        apply ih (n + 1)
        omega
theorem Subgroup.zjb {G : Type*} [Group G]
    {B C : Subgroup G} [B.Normal] (hBC : B < C) :
    C.map (QuotientGroup.mk' B) ≠ ⊥ := by
  intro h
  have hCleB : C ≤ B := by
    intro c hc
    have hmem : (QuotientGroup.mk' B) c ∈ C.map (QuotientGroup.mk' B) := ⟨c, hc, rfl⟩
    rw [h, Subgroup.mem_bot] at hmem
    rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmem
  exact absurd hCleB (fun hCB => (lt_irrefl _) (hBC.trans_le hCB))
theorem zdy {G : Type*} [Group G] (π : Set ℕ)
    (hzph : ¬ Subgroup.centralizer (oPiCore π G : Set G) ≤ oPiCore π G) :
    Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G <
      Subgroup.centralizer (oPiCore π G : Set G) := by
  refine lt_of_le_of_ne inf_le_left ?_
  intro h
  apply hzph
  rw [show Subgroup.centralizer (oPiCore π G : Set G) =
       Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G from h.symm]
  exact inf_le_right
theorem zix
    {G : Type*} [Group G] [Finite G] (π : Set ℕ)
    {K : Subgroup G} [K.Normal]
    (hKle : K ≤ Subgroup.centralizer (oPiCore π G : Set G))
    (hBle : Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G ≤ K)
    (hQpi : ∀ p ∈ (Nat.card ((↥K) ⧸
        (Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G).subgroupOf K)).primeFactors,
      p ∈ π)
    (hzbke : Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G < K) :
    False := by
  have hBpi : Subgroup.IsPiGroup π
      (Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G) :=
    Subgroup.IsPiGroup.le inf_le_right (oPiCore.isPiGroup π)
  have hzbkf : Subgroup.IsPiGroup π
      ((Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G).subgroupOf K) :=
    Subgroup.IsPiGroup.subgroupOf hBle hBpi
  have hKpi : Subgroup.IsPiGroup π K := fun p hp =>
    IsPiGroup.zlk _ hzbkf hQpi p hp
  have hKle_B := zlp π hKpi hKle
  exact absurd hKle_B (lt_irrefl _ ∘ hzbke.trans_le)
private theorem zml
    {G : Type*} [Group G] [Finite G] (π : Set ℕ)
    (hzph : ¬ Subgroup.centralizer (oPiCore π G : Set G) ≤ oPiCore π G)
    (hCπ : oPiCore π ↥((Subgroup.centralizer (oPiCore π G : Set G)).map
        (QuotientGroup.mk' (Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G))) ≠ ⊥) :
    False := by
  set O : Subgroup G := oPiCore π G with hO_def
  set C : Subgroup G := Subgroup.centralizer (O : Set G) with hC_def
  set B : Subgroup G := C ⊓ O with hB_def
  have hzwb : O.Normal := inferInstance
  have hzpf : C.Normal := Subgroup.normal_centralizer
  have hzpg : B.Normal := by rw [hB_def]; infer_instance
  have hBC_lt : B < C := zdy π hzph
  set CB : Subgroup (G ⧸ B) := C.map (QuotientGroup.mk' B) with hzbah
  have hzuh : CB.Normal := hzpf.map _ QuotientGroup.mk_surjective
  set K_quot : Subgroup ↥CB := oPiCore π ↥CB
  have hzbgy : K_quot.Normal := inferInstance
  have hzbgz : K_quot.Characteristic := inferInstance
  set K_GB : Subgroup (G ⧸ B) := K_quot.map CB.subtype with hzbha
  have hzbed : K_GB.Normal := inferInstance
  set K : Subgroup G := K_GB.comap (QuotientGroup.mk' B) with hK_def
  have hzbkg : K.Normal := inferInstance
  have hzrq : K_GB ≤ CB := by
    have hzvd : CB = (⊤ : Subgroup ↥CB).map CB.subtype := by
      rw [← MonoidHom.range_eq_map]; exact CB.range_subtype.symm
    rw [hzvd]; exact Subgroup.map_mono le_top
  have hKle_C : K ≤ C := Subgroup.zgm inf_le_left hzrq
  have hBle_K : B ≤ K := by
    intro x hx
    simp only [hK_def, Subgroup.mem_comap]
    rw [show (QuotientGroup.mk' B) x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact K_GB.one_mem
  have hBK_lt : B < K := by
    refine lt_of_le_of_ne hBle_K ?_
    intro hBKeq
    apply hCπ
    have hztr : K_GB = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, hxy⟩ := QuotientGroup.mk_surjective y
      rw [← hxy] at hy ⊢
      have hx_K : x ∈ K := Subgroup.mem_comap.mpr hy
      rw [← hBKeq] at hx_K
      exact (QuotientGroup.eq_one_iff x).mpr hx_K
    apply Subgroup.map_injective CB.subtype_injective
    rw [Subgroup.map_bot]
    exact hztr
  have hQpi : ∀ p ∈ (Nat.card ((↥K) ⧸ (B.subgroupOf K))).primeFactors, p ∈ π := by
    intro p hp
    rw [Subgroup.zm B K] at hp
    have hzts : K.map (QuotientGroup.mk' B) = K_GB :=
      Subgroup.map_comap_eq_self_of_surjective QuotientGroup.mk_surjective K_GB
    rw [hzts] at hp
    have hcard : Nat.card ↥K_GB = Nat.card ↥K_quot :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective K_quot CB.subtype CB.subtype_injective).symm.toEquiv
    rw [hcard] at hp
    exact (oPiCore.isPiGroup (G := ↥CB) π) p hp
  exact zix π hKle_C hBle_K hQpi hBK_lt
private theorem zme
    {G : Type*} [Group G] [Finite G] (π : Set ℕ)
    (hπ' : oPiCore {p | p ∉ π} G = ⊥)
    (hzph : ¬ Subgroup.centralizer (oPiCore π G : Set G) ≤ oPiCore π G)
    (hCπ' : oPiCore {p | p ∉ π} ↥((Subgroup.centralizer (oPiCore π G : Set G)).map
        (QuotientGroup.mk' (Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G))) ≠ ⊥) :
    False := by
  set O : Subgroup G := oPiCore π G with hO_def
  set C : Subgroup G := Subgroup.centralizer (O : Set G) with hC_def
  set B : Subgroup G := C ⊓ O with hB_def
  have hzwb : O.Normal := inferInstance
  have hzpf : C.Normal := Subgroup.normal_centralizer
  have hzpg : B.Normal := by rw [hB_def]; infer_instance
  have hBC_lt : B < C := zdy π hzph
  set CB : Subgroup (G ⧸ B) := C.map (QuotientGroup.mk' B) with hzbah
  have hzuh : CB.Normal := hzpf.map _ QuotientGroup.mk_surjective
  set K_quot : Subgroup ↥CB := oPiCore {p | p ∉ π} ↥CB
  have hzbgy : K_quot.Normal := inferInstance
  have hzbgz : K_quot.Characteristic := inferInstance
  set K_GB : Subgroup (G ⧸ B) := K_quot.map CB.subtype with hzbha
  have hzbed : K_GB.Normal := inferInstance
  set K : Subgroup G := K_GB.comap (QuotientGroup.mk' B) with hK_def
  have hzbkg : K.Normal := inferInstance
  have hzrq : K_GB ≤ CB := by
    have hzvd : CB = (⊤ : Subgroup ↥CB).map CB.subtype := by
      rw [← MonoidHom.range_eq_map]; exact CB.range_subtype.symm
    rw [hzvd]; exact Subgroup.map_mono le_top
  have hKle_C : K ≤ C := Subgroup.zgm inf_le_left hzrq
  have hBle_K : B ≤ K := by
    intro x hx
    simp only [hK_def, Subgroup.mem_comap]
    rw [show (QuotientGroup.mk' B) x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact K_GB.one_mem
  have hBK_lt : B < K := by
    refine lt_of_le_of_ne hBle_K ?_
    intro hBKeq
    apply hCπ'
    have hztr : K_GB = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, hxy⟩ := QuotientGroup.mk_surjective y
      rw [← hxy] at hy ⊢
      have hx_K : x ∈ K := Subgroup.mem_comap.mpr hy
      rw [← hBKeq] at hx_K
      exact (QuotientGroup.eq_one_iff x).mpr hx_K
    apply Subgroup.map_injective CB.subtype_injective
    rw [Subgroup.map_bot]
    exact hztr
  have hBpi : Subgroup.IsPiGroup π B :=
    Subgroup.IsPiGroup.le inf_le_right (oPiCore.isPiGroup π)
  have hzbhb : Subgroup.IsPiGroup π (B.subgroupOf K) :=
    Subgroup.IsPiGroup.subgroupOf hBle_K hBpi
  have hzsi : ∀ p ∈ (B.subgroupOf K).index.primeFactors, p ∉ π := by
    intro p hp
    have hindex_eq : (B.subgroupOf K).index = Nat.card ↥K_GB := by
      change Nat.card (↥K ⧸ (B.subgroupOf K)) = _
      rw [Subgroup.zm B K]
      have hzts : K.map (QuotientGroup.mk' B) = K_GB :=
        Subgroup.map_comap_eq_self_of_surjective QuotientGroup.mk_surjective K_GB
      rw [hzts]
    rw [hindex_eq] at hp
    have hcard : Nat.card ↥K_GB = Nat.card ↥K_quot :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective K_quot CB.subtype CB.subtype_injective).symm.toEquiv
    rw [hcard] at hp
    exact (oPiCore.isPiGroup (G := ↥CB) {p | p ∉ π}) p hp
  have hzbkh : (B.subgroupOf K).Normal := inferInstance
  have hzbhc : Nat.Coprime (Nat.card ↥(B.subgroupOf K)) (B.subgroupOf K).index :=
    Nat.zs Nat.card_pos.ne'
      Subgroup.index_ne_zero_of_finite hzbhb hzsi
  obtain ⟨H', hzwc⟩ :=
    Subgroup.exists_right_complement'_of_coprime (N := B.subgroupOf K) hzbhc
  have hztg : ∀ n ∈ B.subgroupOf K, ∀ h ∈ H', n * h = h * n := by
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
  have hzbns : H'.Normal := Subgroup.zkp hzwc hztg
  have hzxi : Nat.card ↥H' = (B.subgroupOf K).index := by
    have hzze : Nat.card ↥(B.subgroupOf K) * Nat.card ↥H' = Nat.card ↥K := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (Subgroup.IsComplement.equiv hzwc).symm
    have hKcard : Nat.card ↥K =
        Nat.card (↥K ⧸ B.subgroupOf K) * Nat.card ↥(B.subgroupOf K) :=
      (B.subgroupOf K).card_eq_card_quotient_mul_card_subgroup
    have hpos : 0 < Nat.card ↥(B.subgroupOf K) := Nat.card_pos
    have heq : Nat.card ↥H' * Nat.card ↥(B.subgroupOf K) =
        (B.subgroupOf K).index * Nat.card ↥(B.subgroupOf K) := by
      rw [Nat.mul_comm (Nat.card ↥H') _, hzze, hKcard]
      change (B.subgroupOf K).index * Nat.card ↥(B.subgroupOf K) =
           (B.subgroupOf K).index * Nat.card ↥(B.subgroupOf K)
      rfl
    exact Nat.eq_of_mul_eq_mul_right hpos heq
  have hzbki : Subgroup.IsPiGroup {p | p ∉ π} H' := by
    intro p hp
    rw [hzxi] at hp
    exact hzsi p hp
  have hH'_le : H' ≤ oPiCore {p | p ∉ π} ↥K := hzbki.le_oPiCore
  have hzbjb : ((oPiCore {p | p ∉ π} ↥K).map K.subtype).Normal := inferInstance
  have hzxj : Subgroup.IsPiGroup {p | p ∉ π}
      ((oPiCore {p | p ∉ π} ↥K).map K.subtype) := by
    intro p hp
    have hcard : Nat.card ↥((oPiCore {p | p ∉ π} ↥K).map K.subtype) =
        Nat.card ↥(oPiCore {p | p ∉ π} ↥K) :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ K.subtype K.subtype_injective).symm.toEquiv
    rw [hcard] at hp
    exact oPiCore.isPiGroup (G := ↥K) {p | p ∉ π} p hp
  have hzbbv : (oPiCore {p | p ∉ π} ↥K).map K.subtype = ⊥ :=
    zhn {p | p ∉ π} hzxj hπ'
  have hzzf : oPiCore {p | p ∉ π} ↥K = ⊥ := by
    apply Subgroup.map_injective K.subtype_injective
    rw [Subgroup.map_bot]
    exact hzbbv
  have hzbkj : H' = ⊥ := le_bot_iff.mp (hH'_le.trans (le_of_eq hzzf))
  have hzxk : B.subgroupOf K ≠ ⊤ := by
    intro hEq
    rw [Subgroup.subgroupOf_eq_top] at hEq
    exact absurd hEq (fun hKleB => (lt_irrefl _) (hBK_lt.trans_le hKleB))
  have hzbnn : 1 < Nat.card ↥H' := by
    rw [hzxi]
    exact Subgroup.one_lt_index_of_ne_top hzxk
  have hzbng : Nat.card ↥H' = 1 := by
    rw [hzbkj, Subgroup.card_bot]
  omega
theorem zma [Finite G] (π : Set ℕ) [IsPiSeparable π G]
    (hπ' : oPiCore {p | p ∉ π} G = ⊥) :
    Subgroup.centralizer (oPiCore π G : Set G) ≤ oPiCore π G := by
  by_contra hzph
  set O : Subgroup G := oPiCore π G with hO_def
  set C : Subgroup G := Subgroup.centralizer (O : Set G) with hC_def
  set B : Subgroup G := C ⊓ O with hB_def
  have hzwb : O.Normal := inferInstance
  have hzpf : C.Normal := Subgroup.normal_centralizer
  have hzpg : B.Normal := by rw [hB_def]; infer_instance
  have hBC_lt : B < C := zdy π hzph
  set CB : Subgroup (G ⧸ B) := C.map (QuotientGroup.mk' B) with hzbah
  have hzbbw : CB ≠ ⊥ := Subgroup.zjb hBC_lt
  have hzbkk : Nontrivial ↥CB := (Subgroup.nontrivial_iff_ne_bot CB).mpr hzbbw
  have hzuh : CB.Normal := hzpf.map _ QuotientGroup.mk_surjective
  have hzbge : IsPiSeparable π (G ⧸ B) :=
    quotient_isPiSeparable π G B
  have hzbjc : IsPiSeparable π ↥CB :=
    normalSubgroup_isPiSeparable π (G ⧸ B) CB
  rcases zdr (G := ↥CB) π with
    hπCase | hπ'Case
  · exact zml π hzph hπCase
  · exact zme π hπ' hzph hπ'Case
def oPiPrimePiCore (π : Set ℕ) (G : Type*) [Group G] : Subgroup G :=
  Subgroup.comap (QuotientGroup.mk' (oPiCore {p | p ∉ π} G))
    (oPiCore π (G ⧸ oPiCore {p | p ∉ π} G))
end
section
variable {G : Type*} [Group G]
def IsAInvariant {A : Type*} [Group A] (φ : A →* MulAut G) (H : Subgroup G) : Prop :=
  ∀ a : A, (φ a : MulAut G) • H = H
theorem IsAInvariant.smul_mem {A : Type*} [Group A] {φ : A →* MulAut G} {H : Subgroup G}
    (hH : IsAInvariant φ H) (a : A) {g : G} (hg : g ∈ H) : (φ a) g ∈ H := by
  have : (φ a) g ∈ (φ a) • H := ⟨g, hg, rfl⟩
  rwa [hH a] at this
theorem zdb {A : Type*} [Group A] {φ : A →* MulAut G} {H : Subgroup G} :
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
theorem IsAInvariant.znt {A : Type*} [Group A] {φ : A →* MulAut G} {H : Subgroup G}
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
    invFun := fun h => ⟨(φ a)⁻¹ h.val, hH.znt a h.property⟩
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
theorem IsAInvariant.zfs {A : Type*} [Group A] {φ : A →* MulAut G}
    {H : Subgroup G} (hH : IsAInvariant φ H) (a : A) (h : ↥H) :
    ((hH.restrict a) h).val = (φ a) h.val := rfl
end
end Od.Isaacs.Ch03
end
section
namespace Od.Isaacs.Ch04
open scoped Pointwise
open Od.Isaacs.Ch03 (IsAInvariant)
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
@[simp] lemma IsCompatibleMulAction.zgt
    [MulAction G Ω] [MulAction A Ω] (h : IsCompatibleMulAction φ Ω) (g : G) (ω : Ω) :
    letI := h.toMulAction
    (SemidirectProduct.inl g : SemidirectProduct G A φ) • ω = g • ω := by
  let := h.toMulAction
  change h.toPermHom (SemidirectProduct.inl g) ω = g • ω
  simp [IsCompatibleMulAction.toPermHom, SemidirectProduct.lift_inl]
@[simp] lemma IsCompatibleMulAction.znh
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
private lemma ziz {φ : A →* MulAut G} [Group.IsSolvable G] :
    Group.IsSolvable (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range :=
  Group.isSolvable_of_surjective (MonoidHom.rangeRestrict_surjective
    (SemidirectProduct.inl : G →* SemidirectProduct G A φ))
omit [Finite A] in
omit [Finite G] in
private lemma zge
    {φ : A →* MulAut G} [Group.IsSolvable A] :
    Group.IsSolvable (SemidirectProduct G A φ ⧸
      (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range) := by
  have hztq : (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range =
      (SemidirectProduct.rightHom : SemidirectProduct G A φ →* A).ker :=
    SemidirectProduct.range_inl_eq_ker_rightHom
  have h_iso1 : SemidirectProduct G A φ ⧸
      (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range ≃*
      SemidirectProduct G A φ ⧸
      (SemidirectProduct.rightHom : SemidirectProduct G A φ →* A).ker :=
    QuotientGroup.quotientMulEquivOfEq hztq
  have h_iso2 :
      SemidirectProduct G A φ ⧸
        (SemidirectProduct.rightHom : SemidirectProduct G A φ →* A).ker ≃* A :=
    QuotientGroup.quotientKerEquivOfSurjective _ SemidirectProduct.rightHom_surjective
  let h_iso : A ≃* SemidirectProduct G A φ ⧸
      (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range :=
    (h_iso1.trans h_iso2).symm
  exact Group.isSolvable_of_surjective (f := h_iso.toMonoidHom) h_iso.surjective
omit [Finite A] in
private lemma zmg {φ : A →* MulAut G} :
    (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range.index = Nat.card A := by
  have hzxl : Nat.card (SemidirectProduct G A φ) = Nat.card G * Nat.card A :=
    SemidirectProduct.card
  have hzpr : Nat.card
      (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range = Nat.card G :=
    Nat.card_range_of_injective SemidirectProduct.inl_injective
  have key := Subgroup.card_mul_index
    (H := (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range)
  rw [hzpr, hzxl] at key
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos key
theorem zkl
    {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
    (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G)
    {Ω : Type*} [MulAction G Ω] [MulAction A Ω] [Nonempty Ω]
    (h : IsCompatibleMulAction φ Ω) (hzbhd : MulAction.IsPretransitive G Ω) :
    ∃ α : Ω, ∀ a : A, a • α = α := by
  let := h.toMulAction
  set α₀ : Ω := Classical.arbitrary Ω with hα₀_def
  set Γ := SemidirectProduct G A φ with hΓ_def
  set inlG : Subgroup Γ := (SemidirectProduct.inl : G →* Γ).range with hinlG_def
  set inrA : Subgroup Γ := (SemidirectProduct.inr : A →* Γ).range with hinrA_def
  set U : Subgroup Γ := MulAction.stabilizer Γ α₀ with hU_def
  have hinlG_normal : inlG.Normal := by
    rw [hinlG_def, SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance
  have hzwd : inlG.index = Nat.card A := zmg
  have hzpr : Nat.card inlG = Nat.card G := by
    rw [hinlG_def]; exact Nat.card_range_of_injective SemidirectProduct.inl_injective
  have hzve : Nat.Coprime (Nat.card inlG) inlG.index := by
    rw [hzpr, hzwd]; exact hCop.symm
  have hzbbx : Group.IsSolvable inlG ∨ Group.IsSolvable (Γ ⧸ inlG) := by
    rcases hSolv with hA | hG
    · exact Or.inr (zge (φ := φ))
    · exact Or.inl (ziz (φ := φ))
  have hzbhe : U ⊔ inlG = ⊤ := by
    rw [eq_top_iff]; intro γ _
    obtain ⟨g, hg⟩ := hzbhd.exists_smul_eq α₀ (γ • α₀)
    have h_eq : (SemidirectProduct.inl g : Γ) • α₀ = γ • α₀ := by
      rw [show ((SemidirectProduct.inl g : Γ) • α₀ : Ω) = g • α₀ from
        IsCompatibleMulAction.zgt h g α₀]
      exact hg
    have h_in_U : (SemidirectProduct.inl g : Γ)⁻¹ * γ ∈ U := by
      rw [hU_def, MulAction.mem_stabilizer_iff, mul_smul]
      rw [show (γ • α₀ : Ω) = (SemidirectProduct.inl g : Γ) • α₀ from h_eq.symm]
      rw [← mul_smul, inv_mul_cancel, one_smul]
    have hzbee : (SemidirectProduct.inl g : Γ) ∈ inlG := ⟨g, rfl⟩
    have hztt : γ = (SemidirectProduct.inl g : Γ) * ((SemidirectProduct.inl g : Γ)⁻¹ * γ) := by
      group
    rw [hztt, sup_comm]
    exact Subgroup.mul_mem_sup hzbee h_in_U
  have hzbby : inlG.relIndex U = Nat.card A := by
    rw [← Subgroup.relIndex_sup_right (H := U) (K := inlG), hzbhe,
        Subgroup.relIndex_top_right, hzwd]
  have hzsj : Nat.card (inlG.subgroupOf U) ∣ Nat.card G := by
    have h_iso : (inlG.subgroupOf U : Subgroup U) ≃* ((U ⊓ inlG).subgroupOf U) := by
      rw [Subgroup.inf_subgroupOf_left]
    have hzbef : Nat.card (inlG.subgroupOf U) = Nat.card (U ⊓ inlG : Subgroup Γ) := by
      rw [Nat.card_congr h_iso.toEquiv]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
    rw [hzbef, ← hzpr]
    exact Subgroup.card_dvd_of_le inf_le_right
  have hzrw : (inlG.subgroupOf U).index = Nat.card A := by
    change inlG.relIndex U = Nat.card A
    exact hzbby
  have hzui : Nat.Coprime (Nat.card (inlG.subgroupOf U)) (inlG.subgroupOf U).index := by
    rw [hzrw]
    exact hCop.symm.coprime_dvd_left hzsj
  have hzboe : Finite U := Subtype.finite
  obtain ⟨H_in_U, hzrx⟩ :=
    Subgroup.exists_right_complement'_of_coprime (N := inlG.subgroupOf U) hzui
  set H : Subgroup Γ := H_in_U.map U.subtype with hH_def
  have hzbhf : Nat.card H = Nat.card A := by
    rw [hH_def, Subgroup.card_subtype]
    exact hzrx.symm.index_eq_card.symm.trans hzrw
  have hzbhg : H ≤ U := by rintro x ⟨y, _, rfl⟩; exact y.property
  have hzwq : inlG.IsComplement' H := by
    rw [Subgroup.isComplement'_iff_card_mul_and_disjoint]
    refine ⟨?_, ?_⟩
    ·
      rw [hzpr, hzbhf, hΓ_def, SemidirectProduct.card]
    ·
      rw [disjoint_iff]
      ext x
      simp only [Subgroup.mem_inf, Subgroup.mem_bot]
      refine ⟨?_, fun hx => by rw [hx]; exact ⟨Subgroup.one_mem _, Subgroup.one_mem _⟩⟩
      rintro ⟨hx_inlG, ⟨y, hy_in, rfl⟩⟩
      have hy_in_subof : y ∈ inlG.subgroupOf U := hx_inlG
      have hztc : Disjoint (inlG.subgroupOf U) H_in_U := hzrx.disjoint
      rw [disjoint_iff] at hztc
      have : y ∈ (inlG.subgroupOf U) ⊓ H_in_U := ⟨hy_in_subof, hy_in⟩
      rw [hztc, Subgroup.mem_bot] at this
      rw [this]; rfl
  have hzxm : inlG.IsComplement' inrA := by
    rw [hinlG_def, hinrA_def]
    exact Od.Isaacs.Ch03.zjh φ
  have hΓ_finite : Finite Γ := by rw [hΓ_def]; infer_instance
  obtain ⟨n, hn_in_inlG, hn_conj⟩ :=
    Subgroup.IsComplement'.zmt hzve hzbbx
      hzxm hzwq
  obtain ⟨g, rfl⟩ := hn_in_inlG
  refine ⟨g⁻¹ • α₀, ?_⟩
  intro a
  have hzbhh : (a • (g⁻¹ • α₀) : Ω) = ((SemidirectProduct.inr a : Γ) *
      (SemidirectProduct.inl g : Γ)⁻¹) • α₀ := by
    rw [mul_smul, ← map_inv,
        IsCompatibleMulAction.zgt h g⁻¹ α₀,
        IsCompatibleMulAction.znh h a (g⁻¹ • α₀)]
  rw [hzbhh]
  have hzbeg : (SemidirectProduct.inr a : Γ) * (SemidirectProduct.inl g : Γ)⁻¹ =
      (SemidirectProduct.inl g : Γ)⁻¹ *
        ((SemidirectProduct.inl g : Γ) * (SemidirectProduct.inr a : Γ) *
          (SemidirectProduct.inl g : Γ)⁻¹) := by group
  rw [hzbeg, mul_smul]
  have hzbhi : (SemidirectProduct.inl g : Γ) * (SemidirectProduct.inr a : Γ) *
      (SemidirectProduct.inl g : Γ)⁻¹ ∈ H := by
    rw [← hn_conj]
    exact ⟨SemidirectProduct.inr a, ⟨a, rfl⟩, rfl⟩
  have hzbkl : ((SemidirectProduct.inl g : Γ) * (SemidirectProduct.inr a : Γ) *
      (SemidirectProduct.inl g : Γ)⁻¹) • α₀ = α₀ :=
    hzbhg hzbhi
  rw [hzbkl]
  rw [← map_inv, IsCompatibleMulAction.zgt h g⁻¹ α₀]
end Glauberman
section CosetFixed
variable {A : Type*} [Group A] [Finite A] [Finite G]
theorem zem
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
  have hzbhj : MulAction.IsPretransitive ↥N Ω := by
    constructor
    intro ω₁ ω₂
    obtain ⟨n₁, hn₁, hω₁_eq⟩ := ω₁.property
    obtain ⟨n₂, hn₂, hω₂_eq⟩ := ω₂.property
    refine ⟨⟨n₂⁻¹ * n₁, N.mul_mem (N.inv_mem hn₂) hn₁⟩, ?_⟩
    apply Subtype.ext
    change ω₁.val * (n₂⁻¹ * n₁)⁻¹ = ω₂.val
    rw [hω₁_eq, hω₂_eq, mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc n₁, mul_inv_cancel, one_mul]
  have hzbof : Finite ↥N := Subtype.finite
  obtain ⟨ω₀, hω₀_fix⟩ :=
    zkl (G := ↥N) (A := A) (φ := hN_inv.restrict)
      hCop hSolv (Ω := Ω) hcompat hzbhj
  refine ⟨ω₀.val, ω₀.property, ?_⟩
  intro a
  have := hω₀_fix a
  have h_eq : ((a • ω₀ : Ω) : G) = (φ a) ω₀.val := rfl
  rw [← h_eq, this]
theorem zfl
    {φ : A →* MulAut G}
    {N : Subgroup G} [N.Normal]
    (hCop : Nat.Coprime (Nat.card A) (Nat.card ↥N))
    (hSolv : Group.IsSolvable A ∨ Group.IsSolvable ↥N)
    (hN_inv : IsAInvariant φ N) {g : G}
    (hg_fix : ∀ a : A, ∃ n ∈ N, φ a g = g * n) :
    ∃ c : G, (∀ a : A, (φ a) c = c) ∧ (∃ n ∈ N, c = g * n) := by
  obtain ⟨c, hc_coset, hc_fixed⟩ :=
    zem hCop hSolv hN_inv hg_fix
  exact ⟨c, hc_fixed, hc_coset⟩
theorem zkz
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
  exact zfl
    hCopN hSolvN hN_inv hg_fix
end CosetFixed
end Od.Isaacs.Ch04
end
section
namespace Od.Isaacs.Ch04
open scoped commutatorElement
variable {G : Type*} [Group G]
section
theorem zfu {H K : Subgroup G}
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
end Od.Isaacs.Ch04
end
section
namespace Od.Isaacs.Ch04
open scoped commutatorElement
variable {G : Type*} [Group G]
section
theorem zjp {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] {H : Subgroup G} (hH : IsPGroup p H) :
    Od.Isaacs.Ch03.Subgroup.IsPiGroup ({p} : Set ℕ) H := by
  intro q hq
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (G := H)).mp hH
  rw [hn] at hq
  by_cases hn0 : n = 0
  · simp [hn0] at hq
  · rw [Nat.primeFactors_prime_pow hn0 Fact.out] at hq
    simpa using hq
theorem zjs {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] {H : Subgroup G}
    (hH : Od.Isaacs.Ch03.Subgroup.IsPiGroup ({p} : Set ℕ) H) :
    IsPGroup p H := by
  rw [IsPGroup.iff_card]
  exact ⟨(Nat.card H).primeFactorsList.length,
    Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (fun {q} hq_prime hq_dvd => by
      have hq_pf : q ∈ (Nat.card H).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, Nat.card_pos.ne'⟩
      simpa using hH q hq_pf)⟩
theorem zw {G : Type*} [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] :
    Od.Isaacs.Ch03.oPiCore ({p} : Set ℕ) G =
      Od.Isaacs.Ch01.opCore p G := by
  apply le_antisymm
  · exact Od.Isaacs.Ch01.zbl
      (zjs (Od.Isaacs.Ch03.oPiCore.isPiGroup ({p} : Set ℕ)))
  · exact Od.Isaacs.Ch03.Subgroup.IsPiGroup.le_oPiCore
      (zjp (Od.Isaacs.Ch01.ze p G))
end
end Od.Isaacs.Ch04
end
section
namespace Od.GroupTheory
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
theorem znu (h : IsChiefFactor U V)
    (hzpj : W.Normal) (hVW : V ≤ W) (hWU : W ≤ U) :
    W = V ∨ W = U :=
  h.eq_bot_or_eq_top_of_normal W hzpj hVW hWU
end IsChiefFactor
def zb (U V : Subgroup G) [V.Normal] : Subgroup G :=
  (Subgroup.centralizer
    ((U.map (QuotientGroup.mk' V) : Subgroup (G ⧸ V)) : Set (G ⧸ V))).comap
      (QuotientGroup.mk' V)
namespace zb
variable {U V H : Subgroup G} [V.Normal]
instance normal [U.Normal] : (zb U V).Normal := by
  change ((Subgroup.centralizer
    (U.map (QuotientGroup.mk' V) : Subgroup (G ⧸ V))).comap
      (QuotientGroup.mk' V)).Normal
  infer_instance
theorem mem_iff {g : G} :
    g ∈ zb U V ↔
      (QuotientGroup.mk' V) g ∈
        Subgroup.centralizer
          ((U.map (QuotientGroup.mk' V) : Subgroup (G ⧸ V)) : Set (G ⧸ V)) :=
  Iff.rfl
theorem zmd :
    H ≤ zb U V ↔
      H.map (QuotientGroup.mk' V) ≤
        Subgroup.centralizer
          ((U.map (QuotientGroup.mk' V) : Subgroup (G ⧸ V)) : Set (G ⧸ V)) := by
  constructor
  · intro hH
    rintro _ ⟨h, hh, rfl⟩
    exact hH hh
  · intro hH g hg
    exact hH ⟨g, hg, rfl⟩
theorem zkn (hH : H ≤ zb U V) :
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
theorem zno (hcomm : ⁅U, H⁆ ≤ V) :
    H ≤ zb U V := by
  rw [zmd]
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
theorem zgz :
    H ≤ zb U V ↔ ⁅U, H⁆ ≤ V :=
  ⟨zkn, zno⟩
end zb
section ChiefSeriesInside
variable [Finite G]
noncomputable def maxProperNormalOrBot (K : Subgroup G) : Subgroup G := by
  classical
  by_cases h : ∃ L : Subgroup G, L.Normal ∧ L < K
  · exact ((Set.toFinite {L : Subgroup G | L.Normal ∧ L < K}).exists_maximal h).choose
  · exact ⊥
private theorem zbm
    {K : Subgroup G} (h : ∃ L : Subgroup G, L.Normal ∧ L < K) :
    let L := ((Set.toFinite {L : Subgroup G | L.Normal ∧ L < K}).exists_maximal h).choose
    L.Normal ∧ L < K ∧
      ∀ W : Subgroup G, W.Normal → W < K → L ≤ W → W ≤ L := by
  classical
  intro L
  have hspec :=
    ((Set.toFinite {L : Subgroup G | L.Normal ∧ L < K}).exists_maximal h).choose_spec
  refine ⟨hspec.1.1, hspec.1.2, ?_⟩
  intro W hzpj hW_lt hLW
  have hW_mem : W ∈ {L : Subgroup G | L.Normal ∧ L < K} := ⟨hzpj, hW_lt⟩
  exact hspec.2 hW_mem hLW
theorem zgl (K : Subgroup G) :
    (maxProperNormalOrBot K).Normal := by
  classical
  unfold maxProperNormalOrBot
  by_cases h : ∃ L : Subgroup G, L.Normal ∧ L < K
  · rw [dif_pos h]
    exact (zbm h).1
  · rw [dif_neg h]
    exact inferInstance
theorem zik (K : Subgroup G) :
    maxProperNormalOrBot K ≤ K := by
  classical
  unfold maxProperNormalOrBot
  by_cases h : ∃ L : Subgroup G, L.Normal ∧ L < K
  · rw [dif_pos h]
    exact (zbm h).2.1.le
  · rw [dif_neg h]
    exact bot_le
theorem zez {K : Subgroup G} (hK : K ≠ ⊥) :
    maxProperNormalOrBot K < K := by
  classical
  have hzqn : ∃ L : Subgroup G, L.Normal ∧ L < K :=
    ⟨⊥, inferInstance, bot_lt_iff_ne_bot.mpr hK⟩
  unfold maxProperNormalOrBot
  rw [dif_pos hzqn]
  exact (zbm hzqn).2.1
theorem ziq
    {K : Subgroup G} [hzpe : K.Normal] (hK : K ≠ ⊥) :
    IsChiefFactor K (maxProperNormalOrBot K) := by
  classical
  have hzqn : ∃ L : Subgroup G, L.Normal ∧ L < K :=
    ⟨⊥, inferInstance, bot_lt_iff_ne_bot.mpr hK⟩
  have hzwe : (maxProperNormalOrBot K).Normal := zgl K
  have hV_lt : maxProperNormalOrBot K < K := zez hK
  refine ⟨hzpe, hzwe, hV_lt, ?_⟩
  intro W hzpj hVW hWK
  rcases lt_or_eq_of_le hWK with hzbkm | hzbkn
  ·
    left
    have hV_max : ∀ W' : Subgroup G, W'.Normal → W' < K →
        maxProperNormalOrBot K ≤ W' → W' ≤ maxProperNormalOrBot K := by
      unfold maxProperNormalOrBot
      rw [dif_pos hzqn]
      exact (zbm hzqn).2.2
    exact le_antisymm (hV_max W hzpj hzbkm hVW) hVW
  · right
    exact hzbkn
noncomputable def chiefSeriesInside (K : Subgroup G) : ℕ → Subgroup G
  | 0 => K
  | n + 1 => maxProperNormalOrBot (chiefSeriesInside K n)
@[simp]
theorem zmv (K : Subgroup G) : chiefSeriesInside K 0 = K := rfl
theorem zcp (K : Subgroup G) (n : ℕ) :
    chiefSeriesInside K (n + 1) = maxProperNormalOrBot (chiefSeriesInside K n) := rfl
instance chiefSeriesInside_instNormal (K : Subgroup G) [K.Normal] (n : ℕ) :
    (chiefSeriesInside K n).Normal := by
  induction n with
  | zero => exact ‹K.Normal›
  | succ n _ => rw [zcp]; exact zgl _
theorem zgy (K : Subgroup G) [K.Normal] (n : ℕ) :
    chiefSeriesInside K n ≤ K := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [zcp]
    exact (zik _).trans ih
theorem zls (K : Subgroup G) [K.Normal] :
    Antitone (chiefSeriesInside K) := by
  refine antitone_nat_of_succ_le ?_
  intro n
  rw [zcp]
  exact zik _
theorem zka {K : Subgroup G} [K.Normal] {n : ℕ}
    (hne : chiefSeriesInside K n ≠ ⊥) :
    chiefSeriesInside K (n + 1) < chiefSeriesInside K n := by
  rw [zcp]
  exact zez hne
theorem zju {K : Subgroup G} [K.Normal] {n : ℕ}
    (hne : chiefSeriesInside K n ≠ ⊥) :
    IsChiefFactor (chiefSeriesInside K n) (chiefSeriesInside K (n + 1)) := by
  rw [zcp]
  exact ziq hne
theorem zjn (K : Subgroup G) [K.Normal] :
    ∃ N : ℕ, chiefSeriesInside K N = ⊥ := by
  by_contra h
  push Not at h
  have hzwr : StrictAnti (chiefSeriesInside K) :=
    strictAnti_nat_of_succ_lt (fun n => zka (h n))
  have h_inj : Function.Injective (chiefSeriesInside K) := hzwr.injective
  have : Finite ℕ := Finite.of_injective _ h_inj
  exact (Infinite.not_finite (α := ℕ)) this
end ChiefSeriesInside
section SolvableChiefFactor
theorem IsChiefFactor.zla
    {U V : Subgroup G} (hChief : IsChiefFactor U V) :
    haveI : V.Normal := hChief.normal_bot
    Od.Isaacs.Ch02.IsMinimalNormal (U.map (QuotientGroup.mk' V)) := by
  have hzwe : V.Normal := hChief.normal_bot
  refine ⟨hChief.normal_top.map _ QuotientGroup.mk_surjective, ?_, ?_⟩
  · intro hbot
    have hzbko : U ≤ V := by
      intro u hu
      have hu_map : (QuotientGroup.mk' V) u ∈ U.map (QuotientGroup.mk' V) :=
        ⟨u, hu, rfl⟩
      rw [hbot, Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hu_map
      exact hu_map
    exact hChief.lt.not_ge hzbko
  · intro N hzpa hzuj
    let W : Subgroup G := N.comap (QuotientGroup.mk' V)
    have hzpj : W.Normal := hzpa.comap _
    have hzbkp : V ≤ W := by
      intro v hv
      change (QuotientGroup.mk' V) v ∈ N
      rw [show (QuotientGroup.mk' V) v = 1 from (QuotientGroup.eq_one_iff v).mpr hv]
      exact N.one_mem
    have hzbkq : W ≤ U := by
      intro g hg
      have hqg_Ubar : (QuotientGroup.mk' V) g ∈ U.map (QuotientGroup.mk' V) :=
        hzuj hg
      obtain ⟨u, hu, hqu⟩ := hqg_Ubar
      have hg_u_inv : g * u⁻¹ ∈ V := by
        apply (QuotientGroup.eq_one_iff (N := V) (g * u⁻¹)).mp
        change (QuotientGroup.mk' V) (g * u⁻¹) = 1
        rw [map_mul, map_inv, ← hqu, mul_inv_cancel]
      have hgU : (g * u⁻¹) * u ∈ U := U.mul_mem (hChief.le hg_u_inv) hu
      simpa [mul_assoc] using hgU
    rcases hChief.znu hzpj hzbkp hzbkq with hzbkr | hzbks
    · left
      rw [eq_bot_iff]
      intro n hn
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (N := V) n
      have hgW : g ∈ W := hn
      rw [hzbkr] at hgW
      exact (QuotientGroup.eq_one_iff g).mpr hgW
    · right
      apply le_antisymm hzuj
      intro x hx
      obtain ⟨g, hgU, rfl⟩ := hx
      have hgW : g ∈ W := by
        rw [hzbks]
        exact hgU
      exact hgW
end SolvableChiefFactor
end Od.GroupTheory
end
section
namespace Od.GroupTheory
private theorem zjt
    {G : Type*} [Group G] [Finite G] {C F : Subgroup G} [C.Normal]
    (hzqy : ¬ C ≤ F) :
    ∃ K : Subgroup G, K.Normal ∧ K ≤ C ∧ ¬ K ≤ F ∧
      ∀ K' : Subgroup G, K'.Normal → K' ≤ K → ¬ K' ≤ F → K ≤ K' := by
  classical
  let S : Set (Subgroup G) := {K | K.Normal ∧ K ≤ C ∧ ¬ K ≤ F}
  have hS_fin : S.Finite := Set.toFinite S
  have hzqz : S.Nonempty := ⟨C, inferInstance, le_rfl, hzqy⟩
  obtain ⟨K, hK_min⟩ := hS_fin.exists_minimal hzqz
  obtain ⟨⟨hzpe, hzpu, hzqd⟩, hzbbz⟩ := hK_min
  refine ⟨K, hzpe, hzpu, hzqd, ?_⟩
  intro K' hzbca hK'_le hzxn
  have hzbkt : K' ∈ S := ⟨hzbca, hK'_le.trans hzpu, hzxn⟩
  exact hzbbz hzbkt hK'_le
private theorem zgf
    {G : Type*} [Group G] {K F : Subgroup G}
    (hzpu : K ≤ Subgroup.centralizer (F : Set G)) :
    (K ⊓ F).subgroupOf K ≤ Subgroup.center K := by
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro y
  apply Subtype.ext
  have hx_inf : (x : G) ∈ K ⊓ F := hx
  have hxF : (x : G) ∈ F := hx_inf.2
  have hyC : (y : G) ∈ Subgroup.centralizer (F : Set G) := hzpu y.2
  exact (Subgroup.mem_centralizer_iff.mp hyC (x : G) hxF).symm
theorem zkf
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] :
    Subgroup.centralizer ((Od.Isaacs.Ch01.fitting G : Subgroup G) : Set G) ≤
      Od.Isaacs.Ch01.fitting G := by
  classical
  set F : Subgroup G := Od.Isaacs.Ch01.fitting G with hF_def
  set C : Subgroup G := Subgroup.centralizer (F : Set G) with hC_def
  have hzbog : F.Normal := by
    dsimp [F]
    infer_instance
  have hzpf : C.Normal := by
    dsimp [C]
    exact Subgroup.normal_centralizer
  by_contra hzqy
  obtain ⟨K, hzpe, hzpu, hzqd, hK_min⟩ :=
    zjt (C := C) (F := F) hzqy
  have hzbku : K.Normal := hzpe
  have hzpk : K ≠ ⊥ := by
    intro hK_bot
    apply hzqd
    rw [hK_bot]
    exact bot_le
  have hcomm_lt : ⁅K, K⁆ < K := Group.IsSolvable.commutator_lt_of_ne_bot hzpk
  have hcomm_le_F : ⁅K, K⁆ ≤ F := by
    by_contra hcomm_not_le_F
    have hzbcb : K ≤ ⁅K, K⁆ :=
      hK_min ⁅K, K⁆ inferInstance (Subgroup.commutator_le_left K K) hcomm_not_le_F
    exact hcomm_lt.not_ge hzbcb
  let N : Subgroup K := (K ⊓ F).subgroupOf K
  have hzpa : N.Normal := by
    dsimp [N]
    infer_instance
  have hzxo : N ≤ Subgroup.center K := by
    dsimp [N]
    exact zgf hzpu
  have hcomm_K_le_N : commutator K ≤ N := by
    intro x hx
    have hx_map : (x : G) ∈ (commutator K).map K.subtype := ⟨x, hx, rfl⟩
    rw [Subgroup.map_subtype_commutator] at hx_map
    exact ⟨x.2, hcomm_le_F hx_map⟩
  have hquot_mul_comm : ∀ x y : K ⧸ N, x * y = y * x :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hcomm_K_le_N).is_comm.comm
  have hquot_nilpotent : Group.IsNilpotent (K ⧸ N) := by
    rw [Subgroup.nilpotent_iff_lowerCentralSeries]
    refine ⟨1, ?_⟩
    rw [Subgroup.top_lowerCentralSeries_one, commutator_eq_bot_iff_center_eq_top, eq_top_iff]
    intro q _
    rw [Subgroup.mem_center_iff]
    intro r
    exact hquot_mul_comm r q
  have hker_le_center : (QuotientGroup.mk' N).ker ≤ Subgroup.center K := by
    rw [QuotientGroup.ker_mk']
    exact hzxo
  have hzbnh : Group.IsNilpotent K :=
    Subgroup.isNilpotent_of_ker_le_center (QuotientGroup.mk' N) hker_le_center
  have hzws : K ≤ Od.Isaacs.Ch01.fitting G :=
    Od.Isaacs.Ch01.zcm
  apply hzqd
  simpa [F, hF_def] using hzws
end Od.GroupTheory
end
section
open scoped commutatorElement
open scoped IsMulCommutative
namespace Od.GroupTheory
namespace IsPGroup
variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [Group R] [Finite R]
lemma _root_.IsCoatom.zht
    (hR : IsPGroup p R) {M : Subgroup R} (hM : IsCoatom M) : M.Normal := by
  have : Group.IsNilpotent R := hR.isNilpotent
  exact Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
private lemma zlf {M : Subgroup R} (hM : IsCoatom M) [M.Normal]
    (H' : Subgroup (R ⧸ M)) : H' = ⊥ ∨ H' = ⊤ := by
  set K : Subgroup R := H'.comap (QuotientGroup.mk' M) with hK_def
  have hMleK : M ≤ K := by
    intro x hx
    change (QuotientGroup.mk' M) x ∈ H'
    have hone : (QuotientGroup.mk' M) x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [hone]; exact H'.one_mem
  rcases lt_or_eq_of_le hMleK with hMlt | hMeq
  · right
    have hKtop : K = ⊤ := hM.2 K hMlt
    have hsurj := QuotientGroup.mk'_surjective M
    have hH'_eq : H' = K.map (QuotientGroup.mk' M) :=
      (Subgroup.map_comap_eq_self_of_surjective hsurj H').symm
    rw [hH'_eq, hKtop, Subgroup.map_top_of_surjective _ hsurj]
  · left
    have hmap_eq : H' = K.map (QuotientGroup.mk' M) :=
      (Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M) H').symm
    rw [hmap_eq, ← hMeq]
    ext g
    simp only [Subgroup.mem_map, Subgroup.mem_bot]
    refine ⟨?_, fun h => ⟨1, M.one_mem, by rw [h, map_one]⟩⟩
    rintro ⟨x, hxM, rfl⟩
    exact (QuotientGroup.eq_one_iff x).mpr hxM
lemma _root_.IsCoatom.zmf
    (hR : IsPGroup p R) {M : Subgroup R} (hM : IsCoatom M) :
    Nat.card (R ⧸ M) = p := by
  have hMnorm : M.Normal := hM.zht hR
  have hzbhk : IsPGroup p (R ⧸ M) := hR.to_quotient M
  have hntriv : Nontrivial (R ⧸ M) := QuotientGroup.nontrivial_iff.mpr hM.1
  obtain ⟨n, hn_card⟩ := IsPGroup.iff_card.mp hzbhk
  have hn_pos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    ·
      exfalso
      have h1 : (1 : ℕ) < Nat.card (R ⧸ M) := Finite.one_lt_card_iff_nontrivial.mpr hntriv
      rw [hn_card] at h1
      simp at h1
    · exact hpos
  have hp_dvd : p ∣ Nat.card (R ⧸ M) := by
    rw [hn_card]; exact dvd_pow_self p hn_pos.ne'
  obtain ⟨y, hy_order⟩ := exists_prime_orderOf_dvd_card' (G := R ⧸ M) p hp_dvd
  have hy_ne_one : y ≠ 1 := by
    intro hy_eq
    rw [hy_eq, orderOf_one] at hy_order
    exact hp.out.one_lt.ne' hy_order.symm
  have hzpowers_ne_bot : Subgroup.zpowers y ≠ ⊥ := by
    rw [Subgroup.zpowers_ne_bot]; exact hy_ne_one
  have hzpowers_top : Subgroup.zpowers y = ⊤ :=
    (zlf hM (Subgroup.zpowers y)).resolve_left hzpowers_ne_bot
  have hcard_eq : Nat.card (R ⧸ M) = Nat.card (Subgroup.zpowers y) := by
    rw [hzpowers_top]; exact (Subgroup.card_top).symm
  rw [hcard_eq, Nat.card_zpowers, hy_order]
theorem zmo
    (hR : IsPGroup p R) (x y : R) : ⁅x, y⁆ ∈ frattini R := by
  rw [frattini, Order.radical, Subgroup.mem_iInf]
  intro M
  rw [Subgroup.mem_iInf]
  intro hM
  have hMnorm : M.Normal := hM.zht hR
  have hcard : Nat.card (R ⧸ M) = p := hM.zmf hR
  have : IsCyclic (R ⧸ M) := isCyclic_of_prime_card hcard
  suffices h : (QuotientGroup.mk' M) ⁅x, y⁆ = 1 by
    exact (QuotientGroup.eq_one_iff _).mp h
  rw [map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
end IsPGroup
end Od.GroupTheory
end
section
open scoped IsMulCommutative
namespace Od.GroupTheory
section Bridge
variable {p : ℕ} {G : Type*} [Group G]
noncomputable def IsElementaryAbelian.zmodModule [NeZero p]
    (h : IsElementaryAbelian p G) :
    letI : IsMulCommutative G := IsMulCommutative.of_comm h.comm
    Module (ZMod p) (Additive G) :=
  letI : IsMulCommutative G := IsMulCommutative.of_comm h.comm
  letI : CommGroup G := inferInstance
  AddCommGroup.zmodModule (G := Additive G) (n := p) (by
    intro x
    have hx : (Additive.toMul x) ^ p = 1 := h.pow_eq_one _
    have h2 : Additive.ofMul ((Additive.toMul x) ^ p) = Additive.ofMul (1 : G) := by
      rw [hx]
    rw [ofMul_pow, ofMul_one, ofMul_toMul] at h2
    exact h2)
theorem IsElementaryAbelian.card_eq_pow_finrank [Fact p.Prime] [Finite G]
    (h : IsElementaryAbelian p G) :
    letI : IsMulCommutative G := IsMulCommutative.of_comm h.comm
    letI := h.zmodModule
    Nat.card G = p ^ Module.finrank (ZMod p) (Additive G) := by
  let : IsMulCommutative G := IsMulCommutative.of_comm h.comm
  let := h.zmodModule
  have hcard : Nat.card (Additive G) = Nat.card G := Nat.card_congr Additive.toMul
  have := FiniteField.pow_finrank_eq_natCard p (Additive G)
  rw [hcard] at this
  exact this.symm
theorem IsElementaryAbelian.zkm [Fact p.Prime] [Finite G]
    (h : IsElementaryAbelian p G) :
    letI : IsMulCommutative G := IsMulCommutative.of_comm h.comm
    letI := h.zmodModule
    Nat.log p (Nat.card G) = Module.finrank (ZMod p) (Additive G) := by
  let : IsMulCommutative G := IsMulCommutative.of_comm h.comm
  let := h.zmodModule
  rw [h.card_eq_pow_finrank, Nat.log_pow (Fact.out : p.Prime).one_lt]
end Bridge
section AutGL
noncomputable def AddAut.toZModLinearEquiv {p : ℕ} {M : Type*}
    [AddCommGroup M] [Module (ZMod p) M] :
    Multiplicative (AddAut M) ≃* (M ≃ₗ[ZMod p] M) where
  toFun e := { e.toAdd with map_smul' := ZMod.map_smul e.toAdd.toAddMonoidHom }
  invFun e := Multiplicative.ofAdd { e.toAddEquiv with }
  left_inv _ := rfl
  right_inv _ := by ext; rfl
  map_mul' _ _ := by ext; rfl
set_option maxHeartbeats 2000000 in
noncomputable def IsElementaryAbelian.addAutEquivGL {p : ℕ} [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module (ZMod p) M] [Finite M] :
    Multiplicative (AddAut M) ≃* GL (Fin (Module.finrank (ZMod p) M)) (ZMod p) := by
  haveI : Module.Finite (ZMod p) M := Module.Finite.of_finite
  let b : Module.Basis (Fin (Module.finrank (ZMod p) M)) (ZMod p) M :=
    Module.finBasisOfFinrankEq (ZMod p) M rfl
  exact (AddAut.toZModLinearEquiv).trans
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) M).symm.trans
      (Matrix.GeneralLinearGroup.toLin' b).symm)
noncomputable def IsElementaryAbelian.zkk
    {p : ℕ} {E : Type*} [Group E] [Finite E] [Fact p.Prime]
    (hE : IsElementaryAbelian p E) :
    letI : IsMulCommutative E := IsMulCommutative.of_comm hE.comm
    letI := hE.zmodModule
    MulAut E ≃* GL (Fin (Module.finrank (ZMod p) (Additive E))) (ZMod p) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  letI : IsMulCommutative E := IsMulCommutative.of_comm hE.comm
  letI := hE.zmodModule
  haveI : Finite (Additive E) := inferInstanceAs (Finite E)
  exact (AddEquiv.toMultiplicativeLeft (AddAutAdditive (G := E))).symm.trans
    IsElementaryAbelian.addAutEquivGL
theorem IsElementaryAbelian.card_mulAut
    {p : ℕ} {E : Type*} [Group E] [Finite E] [Fact p.Prime]
    (hE : IsElementaryAbelian p E) :
    letI : IsMulCommutative E := IsMulCommutative.of_comm hE.comm
    letI := hE.zmodModule
    Nat.card (MulAut E) =
      ∏ i : Fin (Module.finrank (ZMod p) (Additive E)),
        (p ^ Module.finrank (ZMod p) (Additive E) - p ^ (i : ℕ)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let : IsMulCommutative E := IsMulCommutative.of_comm hE.comm
  let := hE.zmodModule
  rw [Nat.card_congr (hE.zkk).toEquiv,
      Matrix.card_GL_field, ZMod.card]
theorem zha {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] {K : Subgroup G} (hK : IsPGroup p K) (hnsq : ¬ p ^ 2 ∣ Nat.card G) :
    Nat.card K ≤ p := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hK
  rw [hk]
  by_contra hlt
  push Not at hlt
  have hk2 : 2 ≤ k := by
    by_contra h
    push Not at h
    have hle : p ^ k ≤ p := by
      calc p ^ k ≤ p ^ 1 := Nat.pow_le_pow_right (Fact.out : p.Prime).one_lt.le (by omega)
        _ = p := pow_one p
    omega
  exact hnsq ((pow_dvd_pow p hk2).trans (hk ▸ K.card_subgroup_dvd_card))
private theorem zmr {p n : ℕ} (hp : p.Prime) (hn : n ≤ 2) :
    ¬ p ^ 2 ∣ ∏ i : Fin n, (p ^ n - p ^ (i : ℕ)) := by
  have h2p : 2 ≤ p := hp.two_le
  interval_cases n
  ·
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    intro h
    have hle := Nat.le_of_dvd one_pos h
    have h4 : (2 : ℕ) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h2p 2
    norm_num at h4
    omega
  ·
    simp only [Fin.prod_univ_one, Fin.val_zero, pow_zero, pow_one]
    intro h
    have hle := Nat.le_of_dvd (by omega) h
    have hps : p ≤ p ^ 2 := Nat.le_self_pow two_ne_zero p
    omega
  ·
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    have hpp : p ^ 2 - p = p * (p - 1) := by rw [Nat.mul_sub_one, pow_two]
    have hfac : (p ^ 2 - 1) * (p ^ 2 - p) = p * ((p ^ 2 - 1) * (p - 1)) := by
      rw [hpp]; ring
    intro hdvd
    rw [hfac, pow_two] at hdvd
    have hM : p ∣ (p * p - 1) * (p - 1) := (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
    rcases hp.dvd_mul.mp hM with h1 | h2
    ·
      have hpsq : p ∣ p * p := dvd_mul_right p p
      have hd1 : p ∣ p * p - (p * p - 1) := Nat.dvd_sub hpsq h1
      have hX1 : 1 ≤ p * p := by nlinarith
      have : p * p - (p * p - 1) = 1 := by omega
      rw [this] at hd1
      exact hp.one_lt.ne' (Nat.dvd_one.mp hd1)
    ·
      have := Nat.le_of_dvd (by omega) h2
      omega
theorem zew
    {E : Type*} [Group E] [Finite E] {p : ℕ} [Fact p.Prime]
    (hE : IsElementaryAbelian p E) (hcard : Nat.card E ≤ p ^ 2)
    {K : Subgroup (MulAut E)} (hK : IsPGroup p K) :
    Nat.card K ≤ p := by
  have hp := (Fact.out : p.Prime)
  refine zha hK ?_
  rw [hE.card_mulAut]
  refine zmr hp ?_
  have hcardE := hE.card_eq_pow_finrank
  rw [hcardE] at hcard
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard
end AutGL
variable (G : Type*) [Group G]
noncomputable def pRank (p : ℕ) : ℕ :=
  ⨆ A : {A : Subgroup G // A.IsElementaryAbelian p}, Nat.log p (Nat.card (A.val : Subgroup G))
noncomputable def rank : ℕ :=
  ⨆ p : {p : ℕ // p.Prime}, pRank G p.1
variable {G}
section Properties
variable {p : ℕ}
theorem zmm : (⊥ : Subgroup G).IsElementaryAbelian p :=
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
theorem znf :
    Nonempty {A : Subgroup G // A.IsElementaryAbelian p} :=
  ⟨⟨⊥, zmm⟩⟩
theorem znc [Finite G] :
    BddAbove (Set.range fun A : {A : Subgroup G // A.IsElementaryAbelian p} =>
      Nat.log p (Nat.card (A.val : Subgroup G))) := by
  refine ⟨Nat.log p (Nat.card G), ?_⟩
  rintro _ ⟨A, rfl⟩
  exact Nat.log_mono_right (Subgroup.card_le_card_group A.val)
theorem le_pRank [Finite G] (A : Subgroup G) (hA : A.IsElementaryAbelian p) :
    Nat.log p (Nat.card A) ≤ pRank G p :=
  le_ciSup znc (⟨A, hA⟩ : {A : Subgroup G // A.IsElementaryAbelian p})
theorem zga [Finite G] {n : ℕ} :
    pRank G p ≤ n ↔ ∀ A : Subgroup G, A.IsElementaryAbelian p → Nat.log p (Nat.card A) ≤ n := by
  have := znf (G := G) (p := p)
  rw [pRank, ciSup_le_iff znc]
  constructor
  · intro h A hA
    exact h ⟨A, hA⟩
  · intro h A
    exact h A.val A.2
theorem zl [Finite G] {n : ℕ}
    (hnpos : 0 < n) (hn : n ≤ pRank G p) :
    ∃ A : Subgroup G, A.IsElementaryAbelian p ∧ n ≤ Nat.log p (Nat.card A) := by
  by_contra hnone
  push Not at hnone
  have hrank_le : pRank G p ≤ n - 1 := by
    rw [zga]
    intro A hA
    have hlt : Nat.log p (Nat.card A) < n := hnone A hA
    omega
  omega
theorem zmn [Finite G] [Fact p.Prime] {n : ℕ} (A : Subgroup G)
    (hA : A.IsElementaryAbelian p) (hcard : Nat.card A = p ^ n) :
    n ≤ pRank G p := by
  have := le_pRank A hA
  rwa [hcard, Nat.log_pow (Fact.out : p.Prime).one_lt] at this
theorem IsElementaryAbelian.zlz [Finite G] [Fact p.Prime]
    (hG : IsElementaryAbelian p G) :
    Nat.log p (Nat.card G) ≤ pRank G p := by
  have : IsMulCommutative G := IsMulCommutative.of_comm hG.comm
  have htop : (⊤ : Subgroup G).IsElementaryAbelian p :=
    IsElementaryAbelian.of_mulEquiv Subgroup.topEquiv.symm hG
  refine zmn ⊤ htop ?_
  rw [Subgroup.card_top, hG.zkm]
  exact hG.card_eq_pow_finrank
theorem zbw [Finite G] {H : Type*} [Group H] [Finite H]
    {f : H →* G} (hf : Function.Injective f) :
    pRank H p ≤ pRank G p := by
  rw [zga]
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
theorem zog [Finite G] (hp : 2 ≤ p) :
    pRank G p ≤ Nat.log 2 (Nat.card G) := by
  rw [zga]
  intro A _
  calc
    Nat.log p (Nat.card A) ≤ Nat.log 2 (Nat.card A) :=
      Nat.log_anti_left (by norm_num) hp
    _ ≤ Nat.log 2 (Nat.card G) := Nat.log_mono_right (Subgroup.card_le_card_group A)
theorem zop [Finite G] :
    BddAbove (Set.range fun p : {p : ℕ // p.Prime} => pRank G p.1) := by
  refine ⟨Nat.log 2 (Nat.card G), ?_⟩
  rintro _ ⟨p, rfl⟩
  exact zog p.2.two_le
theorem zov [Finite G] (p : ℕ) [Fact p.Prime] : pRank G p ≤ rank G :=
  le_ciSup zop (⟨p, (Fact.out : p.Prime)⟩ : {p : ℕ // p.Prime})
end Rank
end Od.GroupTheory
end
section
namespace Od.GroupTheory
variable (G : Type*) [Group G]
def Omega (p n : ℕ) : Subgroup G :=
  Subgroup.closure {g : G | g ^ (p ^ n) = 1}
variable {G}
namespace Omega
variable {p n : ℕ}
theorem mem_of_pow_eq_one {g : G} (hg : g ^ (p ^ n) = 1) : g ∈ Omega G p n :=
  Subgroup.subset_closure hg
instance characteristic : (Omega G p n).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq]
  intro φ
  rw [Omega, MonoidHom.map_closure]
  congr 1
  ext h
  simp only [Set.mem_image, Set.mem_ofPred_eq, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [← map_pow, hg, map_one]
  · intro hh
    exact ⟨φ.symm h, by rw [← map_pow, hh, map_one], φ.apply_symm_apply h⟩
end Omega
open scoped commutatorElement
def omega1OfAbelian (G : Type*) [Group G] (H : Subgroup G) (p : ℕ)
    (hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) :
    Subgroup G where
  carrier := {g : G | g ∈ H ∧ g ^ p = 1}
  mul_mem' := by
    rintro x y ⟨hxH, hxp⟩ ⟨hyH, hyp⟩
    refine ⟨H.mul_mem hxH hyH, ?_⟩
    have hcomm : Commute x y := hH x hxH y hyH
    rw [hcomm.mul_pow, hxp, hyp, mul_one]
  one_mem' := ⟨H.one_mem, one_pow p⟩
  inv_mem' := by
    rintro x ⟨hxH, hxp⟩
    refine ⟨H.inv_mem hxH, ?_⟩
    rw [inv_pow, hxp, inv_one]
variable {p : ℕ}
@[simp]
theorem zv {H : Subgroup G} {p : ℕ}
    {hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x} {g : G} :
    g ∈ omega1OfAbelian G H p hH ↔ g ∈ H ∧ g ^ p = 1 :=
  Iff.rfl
theorem zft {H : Subgroup G} {p : ℕ}
    {hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x} :
    omega1OfAbelian G H p hH ≤ H :=
  fun _ hg => hg.1
theorem ziw {H : Subgroup G} {p : ℕ}
    {hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x} {g : G}
    (hg : g ∈ omega1OfAbelian G H p hH) : g ^ p = 1 :=
  hg.2
end Od.GroupTheory
end
section
namespace Od.GroupTheory
variable {G : Type*} [Group G]
section MaximalAbelianNormal
variable {P : Type*} [Group P]
theorem zeo {p : ℕ} [Fact p.Prime] [Finite P]
    (hP : IsPGroup p P) {K : Subgroup P} [K.Normal] (hK : K ≠ ⊥) :
    ∃ x : P, x ∈ K ∧ x ∈ Subgroup.center P ∧ x ≠ 1 := by
  have hConj : IsPGroup p (ConjAct P) := hP.of_equiv ConjAct.toConjAct
  have hKp : IsPGroup p K := hP.to_subgroup K
  have : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).mpr hK
  have hdvd : p ∣ Nat.card K := by
    obtain ⟨n, hn0, hn⟩ := hKp.nontrivial_iff_card.mp inferInstance
    exact hn.symm ▸ dvd_pow_self _ (ne_of_gt hn0)
  have h1fix : (1 : K) ∈ MulAction.fixedPoints (ConjAct P) K := by
    rw [MulAction.mem_fixedPoints]
    intro g
    apply Subtype.ext
    rw [ConjAct.Subgroup.val_conj_smul]
    simp
  obtain ⟨b, hb_fix, hb_ne⟩ :=
    hConj.exists_fixed_point_of_prime_dvd_card_of_fixed_point (α := K) hdvd h1fix
  refine ⟨(b : P), b.2, ?_, ?_⟩
  ·
    rw [Subgroup.mem_center_iff]
    intro g
    have hfix := (MulAction.mem_fixedPoints.mp hb_fix) (ConjAct.toConjAct g)
    have hval : ((ConjAct.toConjAct g • b : K) : P) = g * (b : P) * g⁻¹ := by
      rw [ConjAct.Subgroup.val_conj_smul, ConjAct.toConjAct_smul]
    rw [Subtype.ext_iff, hval] at hfix
    rwa [mul_inv_eq_iff_eq_mul] at hfix
  ·
    exact fun h => hb_ne (Subtype.ext (by simpa using h.symm))
variable [Finite P] {p : ℕ} [Fact p.Prime]
theorem zcl
    (hP : IsPGroup p P) {M : Subgroup P} [M.Normal]
    (hzqk : ∀ x ∈ M, ∀ y ∈ M, x * y = y * x)
    (hM_max : ∀ N : Subgroup P, N.Normal → (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) →
      M ≤ N → N = M) :
    Subgroup.centralizer (M : Set P) = M := by
  have hM_le : M ≤ Subgroup.centralizer (M : Set P) := by
    intro m hm
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    exact (hzqk h hh m hm)
  refine le_antisymm ?_ hM_le
  by_contra hnot
  set H := Subgroup.centralizer (M : Set P) with hH_def
  have hMH : M < H := lt_of_le_of_ne hM_le (fun h => hnot (h ▸ le_refl _))
  have : H.Normal := inferInstance
  set q := QuotientGroup.mk' M with hq_def
  set Hbar := H.map q with hzbeh
  have : Hbar.Normal := Subgroup.Normal.map inferInstance q (QuotientGroup.mk'_surjective M)
  have hzbhl : Hbar ≠ ⊥ := by
    obtain ⟨h, hhH, hhM⟩ := SetLike.exists_of_lt hMH
    intro hbot
    apply hhM
    have : q h ∈ Hbar := Subgroup.mem_map_of_mem q hhH
    rw [hbot, Subgroup.mem_bot] at this
    exact (QuotientGroup.eq_one_iff h).mp this
  have hPbar : IsPGroup p (P ⧸ M) := hP.to_quotient M
  obtain ⟨xbar, hxbar_H, hxbar_center, hxbar_ne⟩ :=
    zeo hPbar hzbhl
  have hzp_le_center : Subgroup.zpowers xbar ≤ Subgroup.center (P ⧸ M) :=
    Subgroup.zpowers_le.mpr hxbar_center
  have hzp_normal : (Subgroup.zpowers xbar).Normal :=
    { conj_mem := fun n hn g => by
        rw [Subgroup.mem_center_iff.mp (hzp_le_center hn) g, mul_assoc,
          mul_inv_cancel, mul_one]
        exact hn }
  set X := (Subgroup.zpowers xbar).comap q with hX_def
  have : X.Normal := inferInstance
  have hMX : M ≤ X := by
    intro m hm
    rw [hX_def, Subgroup.mem_comap, hq_def, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff m).mpr hm]
    exact one_mem _
  have hXH : X ≤ H := by
    have h1 : X ≤ Hbar.comap q :=
      Subgroup.comap_mono (Subgroup.zpowers_le.mpr hxbar_H)
    have h2 : Hbar.comap q = M ⊔ H := by
      rw [hzbeh, hq_def, QuotientGroup.comap_map_mk']
    rw [h2, sup_eq_right.mpr hMH.le] at h1
    exact h1
  have hf_mem : ∀ g : X, q (g : P) ∈ Subgroup.zpowers xbar := fun g => g.2
  set f : X →* Subgroup.zpowers xbar :=
    (q.comp X.subtype).codRestrict (Subgroup.zpowers xbar) hf_mem with hf_def
  have hker : f.ker ≤ Subgroup.center X := by
    intro g hg
    rw [MonoidHom.mem_ker, hf_def] at hg
    have hgM : (g : P) ∈ M := by
      have : q (g : P) = 1 := by
        have := congrArg (Subtype.val) hg
        exact this
      exact (QuotientGroup.eq_one_iff (g : P)).mp this
    rw [Subgroup.mem_center_iff]
    intro h
    apply Subtype.ext
    have hhH : (h : P) ∈ Subgroup.centralizer (M : Set P) := hXH h.2
    have := Subgroup.mem_centralizer_iff.mp hhH (g : P) hgM
    simpa using this.symm
  have hzvf : ∀ x ∈ X, ∀ y ∈ X, x * y = y * x := by
    intro x hx y hy
    have := (f.isMulCommutative_of_isCyclic_of_ker_le_center hker).is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩
    exact congrArg Subtype.val this
  obtain ⟨x, hx_eq⟩ := QuotientGroup.mk'_surjective M xbar
  have hxX : x ∈ X := by
    rw [hX_def, Subgroup.mem_comap, hq_def, hx_eq]
    exact Subgroup.mem_zpowers xbar
  have hxM : x ∉ M := by
    intro hmem
    apply hxbar_ne
    rw [← hx_eq, QuotientGroup.mk'_apply]
    exact (QuotientGroup.eq_one_iff x).mpr hmem
  have hXeqM : X = M := hM_max X inferInstance hzvf hMX
  exact hxM (hXeqM ▸ hxX)
theorem zgj
    (hP : IsPGroup p P) {N : Subgroup P} [N.Normal] (hN : N ≠ ⊥) :
    ∃ x : P, x ∈ N ∧ x ∈ Subgroup.center P ∧ x ≠ 1 ∧ x ^ p = 1 := by
  obtain ⟨y, hyN, hyZ, hy1⟩ := zeo hP hN
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hP) y
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · exact absurd (orderOf_eq_one_iff.mp (by rw [hk, hk0, pow_zero])) hy1
    · exact hk0
  refine ⟨y ^ (p ^ (k - 1)), N.pow_mem hyN _, (Subgroup.center P).pow_mem hyZ _, ?_, ?_⟩
  ·
    have hp1 : (1 : ℕ) < p := (Fact.out (p := p.Prime)).one_lt
    have hox : orderOf (y ^ (p ^ (k - 1))) = p := by
      rw [orderOf_pow_of_dvd (by positivity) (hk ▸ pow_dvd_pow p (Nat.sub_le k 1)), hk,
        Nat.div_eq_iff_eq_mul_left (by positivity) (pow_dvd_pow p (Nat.sub_le k 1)),
        ← pow_succ', Nat.sub_add_cancel hkpos]
    intro hx1
    rw [hx1, orderOf_one] at hox
    exact hp1.ne hox
  ·
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hkpos, ← hk, pow_orderOf_eq_one]
end MaximalAbelianNormal
section ClassTwoExponent
variable {K : Type*} [Group K]
open scoped commutatorElement
private theorem zok (k : ℕ) :
    (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
  have h := Nat.choose_succ_succ' k 1
  rw [Nat.choose_two_right, Nat.choose_two_right, Nat.choose_one_right] at h
  omega
private theorem zfe (x y : K)
    (hz : ⁅y, x⁆ ∈ Subgroup.center K) (n : ℕ) :
    y ^ n * x = ⁅y, x⁆ ^ n * x * y ^ n := by
  have hzc : ∀ g : K, ⁅y, x⁆ * g = g * ⁅y, x⁆ :=
    fun g => (Subgroup.mem_center_iff.mp hz g).symm
  have hbase : y * x = ⁅y, x⁆ * x * y := by
    rw [commutatorElement_def]; group
  have hycomm : ∀ j : ℕ, y * ⁅y, x⁆ ^ j = ⁅y, x⁆ ^ j * y :=
    fun j => (Commute.pow_right (show Commute y ⁅y, x⁆ from (hzc y).symm) j).eq
  induction n with
  | zero => simp
  | succ k ih =>
    calc y ^ (k + 1) * x
        = y * (y ^ k * x) := by rw [pow_succ']; group
      _ = y * (⁅y, x⁆ ^ k * x * y ^ k) := by rw [ih]
      _ = (y * ⁅y, x⁆ ^ k) * x * y ^ k := by group
      _ = (⁅y, x⁆ ^ k * y) * x * y ^ k := by rw [hycomm]
      _ = ⁅y, x⁆ ^ k * (y * x) * y ^ k := by group
      _ = ⁅y, x⁆ ^ k * (⁅y, x⁆ * x * y) * y ^ k := by rw [hbase]
      _ = ⁅y, x⁆ ^ (k + 1) * x * (y ^ (k + 1)) := by
          rw [pow_succ ⁅y, x⁆ k, pow_succ' y k]; simp only [mul_assoc]
theorem zfo
    (hcl : _root_.commutator K ≤ Subgroup.center K) (x y : K) (n : ℕ) :
    (x * y) ^ n = ⁅y, x⁆ ^ (n * (n - 1) / 2) * x ^ n * y ^ n := by
  have hz : ⁅y, x⁆ ∈ Subgroup.center K :=
    hcl (Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x))
  have hzc : ∀ g : K, ⁅y, x⁆ * g = g * ⁅y, x⁆ :=
    fun g => (Subgroup.mem_center_iff.mp hz g).symm
  have hzpow : ∀ (j : ℕ) (g : K), Commute (⁅y, x⁆ ^ j) g :=
    fun j g => Commute.pow_left (hzc g) j
  induction n with
  | zero => simp
  | succ k ih =>
    have hexp : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := zok k
    calc (x * y) ^ (k + 1)
        = ⁅y, x⁆ ^ (k * (k - 1) / 2) * x ^ k * y ^ k * (x * y) := by rw [pow_succ, ih]
      _ = ⁅y, x⁆ ^ (k * (k - 1) / 2) * x ^ k * (y ^ k * x) * y := by group
      _ = ⁅y, x⁆ ^ (k * (k - 1) / 2) * x ^ k * (⁅y, x⁆ ^ k * x * y ^ k) * y := by
          rw [zfe x y hz k]
      _ = ⁅y, x⁆ ^ (k * (k - 1) / 2) * (x ^ k * ⁅y, x⁆ ^ k) * x * (y ^ k * y) := by group
      _ = ⁅y, x⁆ ^ (k * (k - 1) / 2) * (⁅y, x⁆ ^ k * x ^ k) * x * (y ^ k * y) := by
          rw [(hzpow k (x ^ k)).eq]
      _ = ⁅y, x⁆ ^ (k * (k - 1) / 2 + k) * (x ^ k * x) * (y ^ k * y) := by
          rw [pow_add]; group
      _ = ⁅y, x⁆ ^ ((k + 1) * (k + 1 - 1) / 2) * x ^ (k + 1) * y ^ (k + 1) := by
          rw [hexp, pow_succ x, pow_succ y]
theorem zeg {p : ℕ} (hp_odd : Odd p)
    (hcl : _root_.commutator K ≤ Subgroup.center K) {x y : K}
    (hx : x ^ p = 1) (hy : y ^ p = 1) : (x * y) ^ p = 1 := by
  have hz : ⁅y, x⁆ ∈ Subgroup.center K :=
    hcl (Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x))
  have hzp : ⁅y, x⁆ ^ p = 1 := by
    have h := zfe x y hz p
    rw [hy, one_mul, mul_one] at h
    nth_rewrite 1 [← one_mul x] at h
    exact (mul_right_cancel h).symm
  have hdvd : p ∣ p * (p - 1) / 2 := by
    obtain ⟨k, rfl⟩ := hp_odd
    rw [show 2 * k + 1 - 1 = 2 * k by omega,
      Nat.mul_div_assoc _ (Dvd.intro k rfl : 2 ∣ 2 * k), Nat.mul_div_cancel_left k two_pos]
    exact Dvd.intro k rfl
  obtain ⟨m, hm⟩ := hdvd
  rw [zfo hcl, hx, hy, mul_one, mul_one, hm,
    pow_mul, hzp, one_pow]
end ClassTwoExponent
section Omega1Critical
open scoped commutatorElement
variable {P : Type*} [Group P]
variable {p : ℕ}
def omega1Map (C : Subgroup P) (p : ℕ) : Subgroup P :=
  (Omega ↥C p 1).map C.subtype
theorem znx {C : Subgroup P} : omega1Map C p ≤ C := by
  rw [omega1Map]; exact Subgroup.map_subtype_le _
variable [Finite P] [Fact p.Prime]
open Od.Isaacs.Ch04
end Omega1Critical
end Od.GroupTheory
end
section
namespace Od.GroupTheory
open Od.Isaacs
variable {G : Type*} [Group G]
def opiCoreInG (π : Set ℕ) (H : Subgroup G) : Subgroup G :=
  (Ch03.oPiCore π ↥H).map H.subtype
theorem zlv (π : Set ℕ) (H : Subgroup G) : opiCoreInG π H ≤ H :=
  Subgroup.map_subtype_le _
theorem zoj (π : Set ℕ) (H : Subgroup G) :
    Nat.card ↥(opiCoreInG π H) = Nat.card ↥(Ch03.oPiCore π ↥H) :=
  (Nat.card_congr (Subgroup.equivMapOfInjective _ H.subtype
    H.subtype_injective).toEquiv).symm
theorem zbk [Finite G] (π : Set ℕ) (H : Subgroup G) :
    Subgroup.IsPiSubgroup π (opiCoreInG π H) := by
  intro r hr
  rw [zoj] at hr
  exact Ch03.oPiCore.isPiGroup π r hr
theorem zn [Finite G] {π : Set ℕ}
    {H N : Subgroup G} (hNH : N ≤ H) (hHpi : Subgroup.IsPiSubgroup π H)
    (hNpic : Subgroup.IsPiSubgroup πᶜ N) :
    N = ⊥ := by
  apply Subgroup.card_eq_one.mp
  have hEmpty : (Nat.card ↥N).primeFactors = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    have hrH : r ∈ (Nat.card ↥H).primeFactors :=
      Nat.mem_primeFactors.mpr
        ⟨(Nat.mem_primeFactors.mp hr).1,
          (Nat.mem_primeFactors.mp hr).2.1.trans (Subgroup.card_dvd_of_le hNH),
          Nat.card_pos.ne'⟩
    have hr_not_pi : r ∉ π := by
      simpa using hNpic r hr
    exact hr_not_pi (hHpi r hrH)
  rcases Nat.primeFactors_eq_empty.mp hEmpty with hzero | hone
  · exact False.elim (Nat.card_pos.ne' hzero)
  · exact hone
theorem zes [Finite G]
    {π : Set ℕ} {H K : Subgroup G} (hHpi : Subgroup.IsPiSubgroup π H)
    (hKpi : Subgroup.IsPiSubgroup πᶜ K) :
    Nat.Coprime (Nat.card ↥H) (Nat.card ↥K) :=
  Od.Isaacs.Ch03.Nat.zs
    (π := π) Nat.card_pos.ne' Nat.card_pos.ne' hHpi hKpi
theorem zbc [Finite G] {q : ℕ} [Fact q.Prime]
    {H : Subgroup G} (hH : IsPGroup q ↥H) : Subgroup.IsPiSubgroup {q} H :=
  Subgroup.zjw hH rfl
theorem zit [Finite G] {q : ℕ} [Fact q.Prime]
    {H : Subgroup G} (hH : Subgroup.IsPiSubgroup {q} H) : IsPGroup q ↥H :=
  IsPGroup.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne'
    (fun {d} hd hdvd => Set.mem_singleton_iff.mp
      (hH d (Nat.mem_primeFactors.mpr ⟨hd, hdvd, Nat.card_pos.ne'⟩))))
theorem zq {π : Set ℕ} {H N : Subgroup G}
    (hNH : N ≤ H) (hNnorm : (N.subgroupOf H).Normal)
    (hNpi : Subgroup.IsPiSubgroup π N) :
    N ≤ opiCoreInG π H := by
  have := hNnorm
  have hzbhm : Ch03.Subgroup.IsPiGroup π (N.subgroupOf H) := by
    intro r hr
    refine hNpi r ?_
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNH).toEquiv] at hr
  calc N = (N.subgroupOf H).map H.subtype :=
      (Subgroup.map_subgroupOf_eq_of_le hNH).symm
    _ ≤ (Ch03.oPiCore π ↥H).map H.subtype :=
        Subgroup.map_mono (Ch03.Subgroup.IsPiGroup.le_oPiCore hzbhm)
    _ = opiCoreInG π H := rfl
theorem zhv (π : Set ℕ) (H : Subgroup G) :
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
theorem zdd (π : Set ℕ) {A H : Subgroup G}
    (hAH : A ≤ Subgroup.normalizer (H : Set G)) :
    A ≤ Subgroup.normalizer (opiCoreInG π H) := by
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro y
  have hxH : x ∈ Subgroup.normalizer (H : Set G) := hAH hx
  let ψ : MulAut ↥H := H.normalizerMonoidHom ⟨x, hxH⟩
  have hfix := Subgroup.characteristic_iff_comap_eq.mp
    (Ch03.oPiCore.characteristic π ↥H) ψ
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨ψ z, ?_, ?_⟩
    · have hzCore : z ∈ (Ch03.oPiCore π ↥H).comap ψ.toMonoidHom := by
        rw [hfix]
        exact hz
      exact Subgroup.mem_comap.mp hzCore
    · change ↑(ψ z) = x * ↑z * x⁻¹
      rfl
  · intro hy
    obtain ⟨z, hz, hz_eq⟩ := hy
    have hyH : y ∈ H :=
      (Subgroup.mem_normalizer_iff.mp hxH y).mpr (hz_eq ▸ z.2)
    have hzy : z = (MulEquiv.toMonoidHom ψ) ⟨y, hyH⟩ := by
      apply Subtype.ext
      change (z : G) = x * y * x⁻¹
      exact hz_eq
    have hyCore : (⟨y, hyH⟩ : ↥H) ∈ (Ch03.oPiCore π ↥H).comap ψ.toMonoidHom := by
      rw [Subgroup.mem_comap]
      rw [← hzy]
      exact hz
    rw [hfix] at hyCore
    exact ⟨⟨y, hyH⟩, hyCore, rfl⟩
end Od.GroupTheory
end
section
namespace Od.GroupTheory
variable {G : Type*} [Group G]
def hInvariant (H A : Subgroup G) (π : Set ℕ) : Set (Subgroup G) :=
  {Q | Q ≤ H ∧ A ≤ Subgroup.normalizer Q ∧ Subgroup.IsPiSubgroup π Q}
def hInvariantStar (H A : Subgroup G) (π : Set ℕ) : Set (Subgroup G) :=
  {Q | Q ∈ hInvariant H A π ∧ ∀ Q' ∈ hInvariant H A π, Q ≤ Q' → Q' = Q}
@[simp]
theorem zih {H A : Subgroup G} {π : Set ℕ} {Q : Subgroup G} :
    Q ∈ hInvariant H A π ↔
      Q ≤ H ∧ A ≤ Subgroup.normalizer Q ∧ Subgroup.IsPiSubgroup π Q :=
  Iff.rfl
theorem zmi {H A : Subgroup G} {π : Set ℕ} {Q : Subgroup G}
    (hQ : Q ∈ hInvariant H A π) :
    A ≤ Subgroup.normalizer Q :=
  hQ.2.1
theorem zmq {H A : Subgroup G} {π : Set ℕ} {Q : Subgroup G}
    (hQ : Q ∈ hInvariant H A π) :
    Subgroup.IsPiSubgroup π Q :=
  hQ.2.2
theorem zkj {H A : Subgroup G} {π : Set ℕ} {Q : Subgroup G}
    (hQ : Q ∈ hInvariantStar H A π) :
    Q ∈ hInvariant H A π :=
  hQ.1
theorem zkw {H A : Subgroup G} {π : Set ℕ} {Q : Subgroup G}
    (hQ : Q ∈ hInvariantStar H A π) :
    A ≤ Subgroup.normalizer Q :=
  hQ.1.2.1
theorem zbj {H A : Subgroup G} {π : Set ℕ} {Q : Subgroup G}
    (hQ : Q ∈ hInvariantStar H A π) :
    Subgroup.IsPiSubgroup π Q :=
  hQ.1.2.2
theorem zmp {H A : Subgroup G} {π : Set ℕ} {Q Q' : Subgroup G}
    (hQ : Q ∈ hInvariantStar H A π) (hQ' : Q' ∈ hInvariant H A π) (hQQ' : Q ≤ Q') :
    Q' = Q :=
  hQ.2 Q' hQ' hQQ'
open scoped Pointwise
theorem zcc {Q : Subgroup G} {a : G}
    (ha : a ∈ Subgroup.normalizer Q) : MulAut.conj a • Q = Q := by
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def, MulAut.conj_apply]
  exact ((Subgroup.mem_normalizer_iff.1 (inv_mem ha)) x).symm
theorem zcf {Q : Subgroup G} {a : G}
    (h : MulAut.conj a • Q = Q) : a ∈ Subgroup.normalizer Q := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  have h1 := Subgroup.smul_mem_pointwise_smul_iff (a := MulAut.conj a) (S := Q) (x := y)
  rw [h, MulAut.smul_def, MulAut.conj_apply] at h1
  exact h1.symm
theorem zda {A : Subgroup G} {π : Set ℕ}
    {Q : Subgroup G} (hQ : Q ∈ hInvariant ⊤ A π) {g : G}
    (hgA : MulAut.conj g • A = A) :
    MulAut.conj g • Q ∈ hInvariant ⊤ A π := by
  obtain ⟨-, hQnorm, hQpi⟩ := hQ
  have hgA' : MulAut.conj g⁻¹ • A = A := by
    conv_lhs => rw [← hgA]
    rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  refine ⟨le_top, ?_, ?_⟩
  · intro a ha
    apply zcf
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
          rw [zcc (hQnorm ha')]
  · have hcard : Nat.card ↥(MulAut.conj g • Q) = Nat.card ↥Q :=
      (Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) Q).toEquiv).symm
    intro r hr
    rw [hcard] at hr
    exact hQpi r hr
theorem zcg {A : Subgroup G} {π : Set ℕ}
    {Q : Subgroup G} (hQ : Q ∈ hInvariantStar ⊤ A π) {g : G}
    (hgA : MulAut.conj g • A = A) :
    MulAut.conj g • Q ∈ hInvariantStar ⊤ A π := by
  obtain ⟨hQmem, hQmax⟩ := hQ
  have hgA' : MulAut.conj g⁻¹ • A = A := by
    conv_lhs => rw [← hgA]
    rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  refine ⟨zda hQmem hgA, ?_⟩
  intro Q' hQ' hle
  have h1 : MulAut.conj g⁻¹ • Q' ∈ hInvariant ⊤ A π :=
    zda hQ' hgA'
  have h2 : Q ≤ MulAut.conj g⁻¹ • Q' := by
    calc Q = MulAut.conj g⁻¹ • MulAut.conj g • Q := by
          rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      _ ≤ MulAut.conj g⁻¹ • Q' := by
          rw [Subgroup.pointwise_smul_le_pointwise_smul_iff]
          exact hle
  have h3 : MulAut.conj g⁻¹ • Q' = Q := hQmax _ h1 h2
  calc Q' = MulAut.conj g • MulAut.conj g⁻¹ • Q' := by
        rw [smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
    _ = MulAut.conj g • Q := by rw [h3]
theorem zhw [Finite G] {H A : Subgroup G} {π : Set ℕ} {Q : Subgroup G}
    (hQ : Q ∈ hInvariant H A π) :
    ∃ Qs ∈ hInvariantStar H A π, Q ≤ Qs := by
  obtain ⟨Qs, hQQs, hzbkv, hzbkw⟩ :=
    exists_maximal_ge_of_wellFoundedGT (· ∈ hInvariant H A π) Q hQ
  refine ⟨Qs, ⟨hzbkv, ?_⟩, hQQs⟩
  intro Q' hQ' hle
  exact le_antisymm (hzbkw hQ' hle) hle
end Od.GroupTheory
end
section
namespace Od.BG.Ch1.S01
open Od.Isaacs.Ch01
open Pointwise
theorem zcq
    {G : Type*} [Group G] [Finite G]
    {A : Type*} [Group A] [Finite A]
    {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
    (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G)
    {N : Subgroup G} [N.Normal]
    (hN_inv : Od.Isaacs.Ch03.IsAInvariant φ N)
    (hzbhn : ∀ a : A, ∀ n ∈ N, (φ a) n = n)
    (hzra : ∀ a : A, ∀ g : G, ∃ x ∈ N, (φ a) g = g * x) :
    ∀ a : A, ∀ g : G, (φ a) g = g := by
  intro a g
  obtain ⟨c, hc_fix, hc_coset⟩ :=
    Od.Isaacs.Ch04.zkz hCop hSolv hN_inv
      (fun a' => hzra a' g)
  obtain ⟨n, hn_in, hc_eq⟩ := hc_coset
  have hg_eq : g = c * n⁻¹ := by rw [hc_eq]; group
  rw [hg_eq, map_mul, hc_fix a, map_inv, hzbhn a n hn_in]
open Od.Isaacs.Ch03 in
theorem zjg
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
      rw [zdb]
      intro a' g hg
      rw [Subgroup.mem_subgroupOf] at hg ⊢
      rw [IsAInvariant.zfs]
      exact (hinv (i + 1)).smul_mem a' hg
    have htrivN : ∀ a' : A, ∀ g ∈ (s (i + 1)).subgroupOf (s i),
        ((hinv i).restrict a') g = g := by
      intro a' g hg
      rw [Subgroup.mem_subgroupOf] at hg
      exact Subtype.ext (by rw [IsAInvariant.zfs]; exact hIH a' g.val hg)
    have htrivQ : ∀ a' : A, ∀ g : ↥(s i),
        ∃ y ∈ (s (i + 1)).subgroupOf (s i), ((hinv i).restrict a') g = g * y := by
      intro a' g
      obtain ⟨y, hy_mem, hy_eq⟩ := htriv i a' g.val g.property
      refine ⟨⟨y, hanti (Nat.le_succ i) hy_mem⟩, ?_, ?_⟩
      · rw [Subgroup.mem_subgroupOf]; exact hy_mem
      · exact Subtype.ext (by rw [IsAInvariant.zfs, Subgroup.coe_mul]; exact hy_eq)
    have hconc := zcq
      (φ := (hinv i).restrict) hcopi hsolvi hInvN htrivN htrivQ
    intro a x hx
    have h2 := congrArg Subtype.val (hconc a ⟨x, hx⟩)
    rw [IsAInvariant.zfs] at h2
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
open Od.Isaacs.Ch03 (IsAInvariant) in
def restrictAction {A G : Type*} [Group A] [Group G] {φ : A →* MulAut G} {H : Subgroup G}
    (hH : IsAInvariant φ H) : A →* MulAut ↥H where
  toFun a :=
    { toFun := fun g => ⟨φ a g, hH.smul_mem a g.2⟩
      invFun := fun g => ⟨(φ a)⁻¹ g, hH.znt a g.2⟩
      left_inv := fun g => Subtype.ext (MulAut.inv_apply_self G (φ a) g.1)
      right_inv := fun g => Subtype.ext (MulAut.apply_inv_self G (φ a) g.1)
      map_mul' := fun x y => Subtype.ext (map_mul (φ a) x.1 y.1) }
  map_one' := MulEquiv.ext fun g => Subtype.ext <| by
    change (φ 1) g.1 = g.1; rw [map_one, MulAut.one_apply]
  map_mul' a b := MulEquiv.ext fun g => Subtype.ext <| by
    change (φ (a * b)) g.1 = (φ a) ((φ b) g.1); rw [map_mul, MulAut.mul_apply]
open Od.Isaacs.Ch03 (IsAInvariant) in
@[simp]
theorem zgx {A G : Type*} [Group A] [Group G] {φ : A →* MulAut G}
    {H : Subgroup G} (hH : IsAInvariant φ H) (a : A) (g : ↥H) :
    (restrictAction hH a g : G) = φ a g := rfl
open Od.Isaacs.Ch03 (IsAInvariant) in
theorem zbo
    {A G : Type*} [Group A] [Finite A] [Group G] [Finite G] [Group.IsNilpotent G]
    {φ : A →* MulAut G}
    (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
    (hCC : Subgroup.centralizer (Subgroup.fixedPointsOfMulAut φ : Set G)
        ≤ Subgroup.fixedPointsOfMulAut φ) :
    ∀ a : A, ∀ g : G, (φ a) g = g := by
  set C := Subgroup.fixedPointsOfMulAut φ with hC
  have hC_inv : IsAInvariant φ C := by
    rw [Od.Isaacs.Ch03.zdb]
    intro a g hg
    rw [hC, Subgroup.zh] at hg ⊢
    intro a'
    rw [hg a, hg a']
  have hzsx : IsAInvariant φ (Subgroup.normalizer (C : Set G)) := hC_inv.normalizer
  have hzxp : C ≤ Subgroup.normalizer (C : Set G) := Subgroup.le_normalizer
  have : (C.subgroupOf (Subgroup.normalizer (C : Set G))).Normal := Subgroup.normal_in_normalizer
  have hcardNC : Nat.card ↥(Subgroup.normalizer (C : Set G)) ∣ Nat.card G :=
    (Subgroup.normalizer (C : Set G)).card_subgroup_dvd_card
  have hCopNC : Nat.Coprime (Nat.card A) (Nat.card ↥(Subgroup.normalizer (C : Set G))) :=
    hCop.coprime_dvd_right hcardNC
  have : Group.IsSolvable G := inferInstance
  have hzbei : IsAInvariant (restrictAction hzsx)
      (C.subgroupOf (Subgroup.normalizer (C : Set G))) := by
    rw [Od.Isaacs.Ch03.zdb]
    intro a x hx
    have hx' : (x : G) ∈ C := Subgroup.mem_subgroupOf.mp hx
    rw [Subgroup.mem_subgroupOf, zgx]
    exact hC_inv.smul_mem a hx'
  have hzbcc : ∀ a : A, ∀ x ∈ C.subgroupOf (Subgroup.normalizer (C : Set G)),
      (restrictAction hzsx a) x = x := by
    intro a x hx
    rw [Subgroup.mem_subgroupOf] at hx
    apply Subtype.ext
    rw [zgx]
    exact (Subgroup.zh.mp hx) a
  have hzbej : ∀ a : A, ∀ x : ↥(Subgroup.normalizer (C : Set G)),
      ∃ y ∈ C.subgroupOf (Subgroup.normalizer (C : Set G)),
        (restrictAction hzsx a) x = x * y := by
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
        rw [hC, Subgroup.zh] at hyc; exact hyc a
      rw [map_mul, map_mul, map_inv] at hfix
      have hyfix : (φ a) y = y := by
        rw [hC, Subgroup.zh] at hy; exact hy a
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
    refine ⟨⟨g⁻¹ * (φ a) g, hzxp hyC⟩, ?_, ?_⟩
    · rw [Subgroup.mem_subgroupOf]; exact hyC
    · apply Subtype.ext
      rw [zgx]
      simp only [Subgroup.coe_mul]
      rw [← hg]; group
  have hzbkx : ∀ a : A, ∀ x : ↥(Subgroup.normalizer (C : Set G)),
      (restrictAction hzsx a) x = x :=
    zcq hCopNC (Or.inr inferInstance)
      hzbei hzbcc hzbej
  have hzbho : Subgroup.normalizer (C : Set G) ≤ C := by
    intro g hg
    rw [hC, Subgroup.zh]
    intro a
    exact congrArg Subtype.val (hzbkx a ⟨g, hg⟩)
  have hNCeqC : Subgroup.normalizer (C : Set G) = C := le_antisymm hzbho hzxp
  have hC_top : C = ⊤ :=
    (normalizerCondition_iff_only_full_group_self_normalizing.mp
      Group.normalizerCondition_of_isNilpotent) C hNCeqC
  intro a g
  have hmem : g ∈ C := hC_top ▸ Subgroup.mem_top g
  rw [hC, Subgroup.zh] at hmem
  exact hmem a
end Od.BG.Ch1.S01
end
section
namespace Od.BG.Ch1.S01
open Od.Isaacs.Ch01
open Pointwise
theorem zek
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    (hp' : Od.Isaacs.Ch03.oPiCore {q | q ∉ ({p} : Set ℕ)} G = ⊥) :
    Subgroup.centralizer (Od.Isaacs.Ch03.oPiCore ({p} : Set ℕ) G : Set G) ≤
      Od.Isaacs.Ch03.oPiCore ({p} : Set ℕ) G :=
  Od.Isaacs.Ch03.zma ({p} : Set ℕ) hp'
variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]
end Od.BG.Ch1.S01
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
theorem zmu (ρ : Representation F G V) (g : G) :
    (ρ g) ^ orderOf g = (1 : Module.End F V) := by
  rw [← map_pow, pow_orderOf_eq_one, map_one]
omit [Finite G] [Module.Finite F V] [CharP F p] in
theorem zjm
    (hG : IsPGroup p G) (ρ : Representation F G V) (g : G) :
    ∃ k : ℕ, (ρ g) ^ (p ^ k) = (1 : Module.End F V) := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hG g
  exact ⟨k, hk ▸ zmu ρ g⟩
omit [Fact p.Prime] [Finite G] [Module.Finite F V] in
theorem zli [Nontrivial V] : CharP (Module.End F V) p := by
  refine charP_of_injective_algebraMap (R := F) (A := Module.End F V) ?_ p
  intro a b hab
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply smul_left_injective F hv
  have hzvg := DFunLike.congr_fun hab v
  simpa [Algebra.algebraMap_eq_smul_one, Module.End.one_apply] using hzvg
omit [Finite G] [Module.Finite F V] in
theorem zln
    [Nontrivial V]
    (hG : IsPGroup p G) (ρ : Representation F G V) (g : G) :
    ∃ k : ℕ, ((ρ g : Module.End F V) - 1) ^ (p ^ k) = 0 := by
  have : CharP (Module.End F V) p := zli
  obtain ⟨k, hk⟩ := zjm hG ρ g
  refine ⟨k, ?_⟩
  rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), hk, one_pow, sub_self]
omit [Fact p.Prime] [Finite G] [Module.Finite F V] [CharP F p] in
theorem zmc
    [Nontrivial V] {f : Module.End F V} {N : ℕ} (hf : f ^ N = 0) :
    LinearMap.ker f ≠ ⊥ := by
  intro h_bot
  rw [LinearMap.ker_eq_bot] at h_bot
  have hzbek : Function.Injective (⇑(f ^ N) : V → V) := by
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
  apply hzbek
  rw [hf, LinearMap.zero_apply, map_zero]
omit [Fact p.Prime] [Finite G] [Module.Finite F V] [CharP F p] in
private theorem zkr
    {z : G} (hz : z ∈ Subgroup.center G) :
    (Subgroup.zpowers z).Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
  have hgz : Commute g z := Subgroup.mem_center_iff.mp hz g
  rw [(hgz.zpow_right k).eq, mul_inv_cancel_right]
  exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k
omit [Fact p.Prime] [Finite G] [Module.Finite F V] [CharP F p] in
private theorem zkg
    {W : Submodule F V} (hW : W ≠ ⊥) :
    (⊤ : Submodule F W) ≠ ⊥ := by
  obtain ⟨v, hvW, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  intro htop_bot
  have hv_bot : (⟨v, hvW⟩ : W) ∈ (⊥ : Submodule F W) := by
    simpa [htop_bot] using (Submodule.mem_top : (⟨v, hvW⟩ : W) ∈ (⊤ : Submodule F W))
  have hv_zero : (⟨v, hvW⟩ : W) = 0 := by
    simpa using hv_bot
  exact hv_ne (congrArg Subtype.val hv_zero)
theorem zmb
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
  by_cases hzxq : Nontrivial G
  ·
    have := hzxq
    have := hG.center_nontrivial
    have : Nontrivial V := by
      obtain ⟨v, _, hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
      exact ⟨v, 0, hv⟩
    obtain ⟨z, hz_ne⟩ := exists_ne (1 : Subgroup.center G)
    let Z : Subgroup G := Subgroup.zpowers (z : G)
    have hz_ne_coe : (z : G) ≠ 1 := fun hz => hz_ne (Subtype.ext hz)
    have hzboh : Z.Normal := zkr z.2
    have hzbel : Z ≠ ⊥ := Subgroup.zpowers_ne_bot.mpr hz_ne_coe
    have _hZ_card_lt : Nat.card (G ⧸ Z) < Nat.card G :=
      Subgroup.zhc hzbel
    obtain ⟨k, hk_pow⟩ := zln hG ρ (z : G)
    have hker_ne_bot : LinearMap.ker ((ρ (z : G) : Module.End F V) - 1) ≠ ⊥ :=
      zmc hk_pow
    have hz_fixed_ne_bot :
        Representation.invariants (ρ.comp Z.subtype : Representation F Z V) ≠ ⊥ := by
      obtain ⟨v, hvker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
      have hvz : ρ (z : G) v = v := by
        change (((ρ (z : G) : Module.End F V) - 1) v = 0) at hvker
        rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hvker
        exact hvker
      let zZ : Z := ⟨z, Subgroup.mem_zpowers (z : G)⟩
      have hzbem : ∀ x : Z, x ∈ Subgroup.zpowers zZ := by
        intro x
        rw [Subgroup.mem_zpowers_iff]
        obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp x.2
        refine ⟨j, ?_⟩
        ext
        simpa [zZ] using hj
      have hv_inv :
          v ∈ Representation.invariants (ρ.comp Z.subtype : Representation F Z V) := by
        rw [Representation.mem_invariants_iff_of_forall_mem_zpowers
          (ρ := (ρ.comp Z.subtype : Representation F Z V)) zZ hzbem]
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
        (Representation.quotientToInvariants ρ Z) (zkg hz_fixed_ne_bot)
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
    have : Subsingleton G := not_nontrivial_iff_subsingleton.mp hzxq
    have hzbhp : ρ.invariants = ⊤ := by
      rw [eq_top_iff]
      intro v _ g
      have hg : g = 1 := Subsingleton.elim g 1
      rw [hg, map_one, Module.End.one_apply]
    intro hzben
    apply hV
    calc (⊤ : Submodule F V)
        = ρ.invariants := hzbhp.symm
      _ = ⊥ := hzben
end IsPGroup
end
section
open scoped TensorProduct
namespace Od.RepresentationTheory
universe uFrobeniusL uFrobeniusV uFrobeniusW
noncomputable def zu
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
theorem zja
    {F : Type*} [Field F] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [Module F V]
    (K : Type*) [Field K] [Algebra F K] [Module.FaithfullyFlat F K]
    (ρ : Representation F G V) (hfaithful : Function.Injective ρ) :
    Function.Injective (zu K ρ) := by
  intro g h hgh
  apply hfaithful
  ext v
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := F) (B := K) V
  have hmap := congrArg
    (fun f : TensorProduct F K V →ₗ[K] TensorProduct F K V => f (1 ⊗ₜ[F] v)) hgh
  simpa [zu] using hmap
universe uBaseChangeF uBaseChangeK uBaseChangeC uBaseChangeV uBaseChangeW
end Od.RepresentationTheory
end
section
namespace Od.GroupTheory
variable {G : Type*} [Group G]
structure IsSCN (A : Subgroup G) : Prop where
  isNormal : A.Normal
  isMulCommutative : IsMulCommutative A
  selfCentralizing : Subgroup.centralizer (A : Set G) = A
namespace IsSCN
variable {A : Subgroup G}
theorem centralizer_le (h : IsSCN A) : Subgroup.centralizer (A : Set G) ≤ A :=
  h.selfCentralizing.le
theorem map_equiv {G' : Type*} [Group G'] (e : G ≃* G') (h : IsSCN A) :
    IsSCN (A.map e.toMonoidHom) := by
  refine ⟨h.isNormal.map e.toMonoidHom e.surjective, ?_, ?_⟩
  · exact IsMulCommutative.of_setLike_mul_comm fun x hx y hy => by
      let : IsMulCommutative A := h.isMulCommutative
      obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hx
      obtain ⟨b, hb, rfl⟩ := Subgroup.mem_map.mp hy
      have hab : a * b = b * a :=
        congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : A) ⟨b, hb⟩)
      simpa [map_mul] using congrArg e hab
  · rw [Subgroup.coe_map]
    rw [← Subgroup.zjv (A : Set G) e.toMonoidHom e.bijective,
      h.selfCentralizing]
end IsSCN
section MaximalAbelianNormal
structure IsMaximalAbelianNormal (A : Subgroup G) : Prop where
  isNormal : A.Normal
  isMulCommutative : IsMulCommutative A
  maximal : ∀ N : Subgroup G, N.Normal → IsMulCommutative N → A ≤ N → N = A
theorem IsMaximalAbelianNormal.isSCN {p : ℕ} [Fact p.Prime] [Finite G] (hG : IsPGroup p G)
    {A : Subgroup G} (h : IsMaximalAbelianNormal A) :
    IsSCN A := by
  have := h.isNormal
  have := h.isMulCommutative
  have hzoz : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := fun x hx y hy =>
    congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : A) ⟨y, hy⟩)
  have hA_max : ∀ N : Subgroup G, N.Normal →
      (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) → A ≤ N → N = A := by
    intro N hzpa hzvh hAN
    exact h.maximal N hzpa (IsMulCommutative.of_comm fun x y =>
      Subtype.ext (hzvh x x.2 y y.2)) hAN
  exact
    { isNormal := h.isNormal
      isMulCommutative := h.isMulCommutative
      selfCentralizing :=
        zcl hG hzoz hA_max }
theorem zdi [Finite G] {B : Subgroup G}
    (hBnorm : B.Normal) (hBcomm : IsMulCommutative B) :
    ∃ A : Subgroup G, B ≤ A ∧ IsMaximalAbelianNormal A := by
  obtain ⟨A, hBA, hAmax⟩ :=
    exists_maximal_ge_of_wellFoundedGT
      (fun N : Subgroup G => N.Normal ∧ IsMulCommutative N) B ⟨hBnorm, hBcomm⟩
  refine ⟨A, hBA, { isNormal := hAmax.1.1, isMulCommutative := hAmax.1.2, maximal := ?_ }⟩
  intro N hzbky hzvh hAN
  exact le_antisymm (hAmax.2 ⟨hzbky, hzvh⟩ hAN) hAN
theorem zic [Finite G] (p : ℕ) :
    ∃ A : Subgroup G, IsMaximalAbelianNormal A ∧
      ∀ B : Subgroup G, B.Normal → IsMulCommutative B → pRank B p ≤ pRank A p := by
  classical
  have hbot : IsMulCommutative (⊥ : Subgroup G) :=
    IsMulCommutative.of_comm (fun a b => Subsingleton.elim _ _)
  obtain ⟨A₀, -, hA₀⟩ :=
    zdi (B := (⊥ : Subgroup G)) inferInstance hbot
  have : Nonempty {A : Subgroup G // IsMaximalAbelianNormal A} := ⟨⟨A₀, hA₀⟩⟩
  obtain ⟨A, hA⟩ := Finite.exists_max
    (fun A : {A : Subgroup G // IsMaximalAbelianNormal A} => pRank (A : Subgroup G) p)
  refine ⟨A.1, A.2, fun B hBnorm hBcomm => ?_⟩
  obtain ⟨A_B, hBA_B, hzbkz⟩ := zdi hBnorm hBcomm
  calc pRank B p
      ≤ pRank A_B p := zbw (Subgroup.inclusion_injective hBA_B)
    _ ≤ pRank (A : Subgroup G) p := hA ⟨A_B, hzbkz⟩
end MaximalAbelianNormal
section SCN_n
def IsSCN_n (p n : ℕ) (A : Subgroup G) : Prop :=
  IsSCN A ∧ n ≤ pRank A p
abbrev IsSCN₃ (p : ℕ) (A : Subgroup G) : Prop := IsSCN_n p 3 A
theorem IsSCN_n.isSCN {p n : ℕ} {A : Subgroup G} (h : IsSCN_n p n A) : IsSCN A := h.1
theorem IsSCN_n.le_pRank {p n : ℕ} {A : Subgroup G} (h : IsSCN_n p n A) :
    n ≤ pRank A p := h.2
theorem IsSCN_n.map_equiv [Finite G] {G' : Type*} [Group G'] [Finite G']
    {p n : ℕ} {A : Subgroup G} (e : G ≃* G') (h : IsSCN_n p n A) :
    IsSCN_n p n (A.map e.toMonoidHom) := by
  refine ⟨h.isSCN.map_equiv e, ?_⟩
  exact h.le_pRank.trans
    (zbw
      (f := (Subgroup.equivMapOfInjective A e.toMonoidHom e.injective).toMonoidHom)
      (Subgroup.equivMapOfInjective A e.toMonoidHom e.injective).injective)
end SCN_n
end Od.GroupTheory
end
section
namespace Od.Isaacs.Ch06
open Od.GroupTheory
theorem zcx
    {P : Type*} [Group P] [Finite P] {p : ℕ} [hp : Fact p.Prime]
    (hP : IsPGroup p P)
    {C : Subgroup P} [C.Normal]
    (hzbcd : C < Subgroup.centralizer (C : Set P)) :
    ∃ B : Subgroup P, B.Normal ∧ C < B ∧ B ≤ Subgroup.centralizer (C : Set P) ∧
      C.relIndex B = p ∧ IsMulCommutative B := by
  have hzbni : (Subgroup.centralizer (C : Set P)).Normal :=
    Subgroup.normal_centralizer
  obtain ⟨B, hzpg, hzql, hzqi, hC_rel⟩ :=
    Od.Isaacs.Ch01.IsPGroup.zkx
      hP (N := C) (M := Subgroup.centralizer (C : Set P)) hzbcd
  have hzbne : (C.subgroupOf B).Normal := inferInstance
  have hztu : C.subgroupOf B ≤ Subgroup.center B := by
    intro c hc
    rw [Subgroup.mem_center_iff]
    intro b
    apply Subtype.ext
    have hb_cent : ((b : B) : P) ∈ Subgroup.centralizer (C : Set P) :=
      hzqi b.2
    have hc_mem : ((c : B) : P) ∈ C := by
      simpa [Subgroup.mem_subgroupOf] using hc
    have h_comm :
        ((c : B) : P) * ((b : B) : P) = ((b : B) : P) * ((c : B) : P) :=
      (Subgroup.mem_centralizer_iff.mp hb_cent) ((c : B) : P) hc_mem
    exact h_comm.symm
  have hzzg : Nat.card (B ⧸ C.subgroupOf B) = p := by
    rw [← Subgroup.index_eq_card]
    simpa [Subgroup.relIndex] using hC_rel
  have hzwt : IsCyclic (B ⧸ C.subgroupOf B) :=
    isCyclic_of_prime_card hzzg
  have hzrg : ∀ x y : B, x * y = y * x := by
    have : IsCyclic (B ⧸ C.subgroupOf B) := hzwt
    exact (MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
      (QuotientGroup.mk' (C.subgroupOf B)) (by
        rw [QuotientGroup.ker_mk']
        exact hztu)).is_comm.comm
  exact ⟨B, hzpg, hzql, hzqi, hC_rel, ⟨⟨hzrg⟩⟩⟩
theorem zdq
    {P : Type*} [Group P] [Finite P] :
    ∃ C : Subgroup P, C.Normal ∧ IsMulCommutative C ∧
      ∀ B : Subgroup P, B.Normal → IsMulCommutative B → C < B → False := by
  classical
  let S : Set (Subgroup P) := {C | C.Normal ∧ IsMulCommutative C}
  have hzqz : S.Nonempty := by
    refine ⟨⊥, ?_⟩
    exact ⟨inferInstance, inferInstance⟩
  obtain ⟨C, hC_max⟩ := (Set.toFinite S).exists_maximal hzqz
  refine ⟨C, hC_max.1.1, hC_max.1.2, ?_⟩
  intro B hzpg hzrg hzql
  have hB_mem : B ∈ S := ⟨hzpg, hzrg⟩
  exact hzql.not_ge (hC_max.2 hB_mem hzql.le)
theorem zby
    {P : Type*} [Group P] [Finite P] {p : ℕ} [hp : Fact p.Prime]
    (hP : IsPGroup p P)
    {C : Subgroup P} [C.Normal] (hzbla : IsMulCommutative C)
    (hC_max : ∀ B : Subgroup P, B.Normal → IsMulCommutative B → C < B → False) :
    Subgroup.centralizer (C : Set P) = C := by
  have hzuk : C ≤ Subgroup.centralizer (C : Set P) := by
    have : IsMulCommutative C := hzbla
    exact Subgroup.le_centralizer (H := C)
  have hcent_le_C : Subgroup.centralizer (C : Set P) ≤ C := by
    by_contra hnot
    have hne : C ≠ Subgroup.centralizer (C : Set P) := by
      intro h_eq
      exact hnot (le_of_eq h_eq.symm)
    have hlt : C < Subgroup.centralizer (C : Set P) := lt_of_le_of_ne hzuk hne
    obtain ⟨B, hzpg, hzql, _hB_le_cent, _hC_rel, hzrg⟩ :=
      zcx hP hlt
    exact hC_max B hzpg hzrg hzql
  exact le_antisymm hcent_le_C hzuk
end Od.Isaacs.Ch06
end
section
namespace Od.BG.Ch1.S04
open Od.BG.Ch1.S02
section SCN3Empty
open Od.GroupTheory
variable {R : Type*} [Group R] [Finite R] {p : ℕ}
theorem zgr [Fact p.Prime] (hR : IsPGroup p R)
    (hSCN : ∀ A : Subgroup R, ¬ IsSCN₃ p A)
    {B : Subgroup R} (hBnorm : B.Normal) (hBcomm : IsMulCommutative B) :
    pRank B p ≤ 2 := by
  obtain ⟨A, hBA, hAmax⟩ := zdi hBnorm hBcomm
  have hAscn : IsSCN A := hAmax.isSCN hR
  have hApr : pRank A p ≤ 2 := by
    by_contra h
    exact hSCN A ⟨hAscn, by omega⟩
  have hmono : pRank B p ≤ pRank A p :=
    zbw (Subgroup.inclusion_injective hBA)
  omega
end SCN3Empty
end Od.BG.Ch1.S04
end
section
open scoped commutatorElement Pointwise
namespace Od.BG.Ch1.S04
open Od.GroupTheory
variable {P : Type*} [Group P] [Finite P] {p : ℕ} [Fact p.Prime]
private theorem zle (hP : IsPGroup p P) {x y : P}
    (hncyc : ¬ IsCyclic ↥(Subgroup.closure ({x, y} : Set P))) :
    Subgroup.closure ({y, x * y * x⁻¹} : Set P) < Subgroup.closure ({x, y} : Set P) := by
  set Q := Subgroup.closure ({y, x * y * x⁻¹} : Set P) with hQ
  set P₀ := Subgroup.closure ({x, y} : Set P) with hP₀
  have hyP₀ : y ∈ P₀ := Subgroup.subset_closure (by simp)
  have hxP₀ : x ∈ P₀ := Subgroup.subset_closure (by simp)
  have hcyP₀ : x * y * x⁻¹ ∈ P₀ :=
    P₀.mul_mem (P₀.mul_mem hxP₀ hyP₀) (P₀.inv_mem hxP₀)
  have hQle : Q ≤ P₀ := by
    rw [hQ, Subgroup.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hyP₀
    · exact hcyP₀
  refine lt_of_le_of_ne hQle (fun hQeq => hncyc ?_)
  have hyQ : y ∈ Q := Subgroup.subset_closure (by simp)
  have hcyQ : x * y * x⁻¹ ∈ Q := Subgroup.subset_closure (by simp)
  have hxQ : x ∈ Q := hQeq ▸ hxP₀
  set y₀ : Q := ⟨y, hyQ⟩ with hy₀
  set x₀ : Q := ⟨x, hxQ⟩ with hx₀
  set c₀ : Q := ⟨x * y * x⁻¹, hcyQ⟩ with hc₀
  have hQpg : IsPGroup p Q := hP.to_subgroup Q
  have hc₀_mem : c₀ ∈ Subgroup.zpowers y₀ ⊔ frattini Q := by
    have hcomm : ⁅x₀, y₀⁆ ∈ frattini Q := hQpg.zmo x₀ y₀
    have heq : c₀ = ⁅x₀, y₀⁆ * y₀ := by
      apply Subtype.ext
      rw [Subgroup.coe_mul, commutatorElement_def]
      push_cast [hc₀, hx₀, hy₀]
      group
    rw [heq]
    exact Subgroup.mul_mem _
      (Subgroup.mem_sup_right hcomm) (Subgroup.mem_sup_left (Subgroup.mem_zpowers y₀))
  have hsup_top : Subgroup.zpowers y₀ ⊔ frattini Q = ⊤ := by
    rw [eq_top_iff, ← Subgroup.map_subtype_le_map_subtype, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
    refine le_trans (le_of_eq hQ) ?_
    rw [Subgroup.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨y₀, Subgroup.mem_sup_left (Subgroup.mem_zpowers y₀), rfl⟩
    · exact ⟨c₀, hc₀_mem, rfl⟩
  have hzeq : Subgroup.zpowers y₀ = ⊤ := frattini_nongenerating hsup_top
  have : IsCyclic Q := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨y₀, hzeq⟩
  exact isCyclic_of_surjective (MulEquiv.subgroupCongr hQeq).toMonoidHom
    (MulEquiv.subgroupCongr hQeq).surjective
private theorem zia {G : Type*} [Group G] {K : Subgroup G}
    [K.Normal] {H : Subgroup G} (hHK : H ≤ K)
    (hchar : (H.subgroupOf K).Characteristic) : H.Normal where
  conj_mem := by
    intro n hn g
    have hnK : n ∈ K := hHK hn
    have hmem : (⟨n, hnK⟩ : K) ∈ H.subgroupOf K := by
      rw [Subgroup.mem_subgroupOf]; exact hn
    have hfix : (H.subgroupOf K).map (MulAut.conjNormal g).toMonoidHom = H.subgroupOf K :=
      Subgroup.characteristic_iff_map_eq.mp hchar (MulAut.conjNormal g)
    have himg : MulAut.conjNormal g ⟨n, hnK⟩ ∈ H.subgroupOf K := by
      rw [← hfix]; exact Subgroup.mem_map_of_mem _ hmem
    rw [Subgroup.mem_subgroupOf, MulAut.conjNormal_apply] at himg
    exact himg
private theorem ziv {M : Type*} [Group M]
    {X Y : Subgroup M} [X.Normal] [Y.Normal]
    (hX : ∀ a ∈ X, ∀ b ∈ X, a * b = b * a) (hY : ∀ a ∈ Y, ∀ b ∈ Y, a * b = b * a)
    (hsup : X ⊔ Y = ⊤) :
    _root_.commutator M ≤ Subgroup.center M := by
  have hXc : IsMulCommutative X := ⟨⟨fun a b => Subtype.ext (hX a a.2 b b.2)⟩⟩
  have hYc : IsMulCommutative Y := ⟨⟨fun a b => Subtype.ext (hY a a.2 b b.2)⟩⟩
  have hzzh : ⁅X, Y⁆ ≤ Subgroup.center M := by
    have h1 : ⁅X, Y⁆ ≤ X ⊓ Y := Subgroup.commutator_le_inf X Y
    refine le_trans h1 ?_
    intro z hz
    rw [Subgroup.mem_center_iff]
    intro g
    have hgmem : g ∈ X ⊔ Y := hsup ▸ Subgroup.mem_top g
    rw [Subgroup.sup_eq_closure] at hgmem
    refine Subgroup.closure_induction (p := fun g _ => g * z = z * g) ?_ ?_ ?_ ?_ hgmem
    · rintro w (hwX | hwY)
      · exact hX w hwX z (Subgroup.mem_inf.mp hz).1
      · exact hY w hwY z (Subgroup.mem_inf.mp hz).2
    · simp
    · intro a b _ _ ha hb
      rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
    · intro a _ ha
      have : Commute a z := ha
      exact this.inv_left.eq
  have hMM_le : _root_.commutator M ≤ ⁅X, Y⁆ := by
    set N := ⁅X, Y⁆ with hN
    rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
    refine ⟨⟨fun p q => ?_⟩⟩
    obtain ⟨p', rfl⟩ := QuotientGroup.mk'_surjective N p
    obtain ⟨q', rfl⟩ := QuotientGroup.mk'_surjective N q
    have hp'mem : p' ∈ (↑(X ⊔ Y) : Set M) := by rw [hsup]; trivial
    have hq'mem : q' ∈ (↑(X ⊔ Y) : Set M) := by rw [hsup]; trivial
    rw [Subgroup.normal_mul] at hp'mem hq'mem
    obtain ⟨ux, hux, vx, hvx, rfl⟩ := hp'mem
    obtain ⟨uy, huy, vy, hvy, rfl⟩ := hq'mem
    have key : ∀ (a : M), a ∈ X → ∀ (b : M), b ∈ Y →
        Commute (QuotientGroup.mk' N a) (QuotientGroup.mk' N b) := by
      intro a ha b hb
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul]
      have hmem : ⁅a, b⁆ ∈ N := Subgroup.commutator_mem_commutator ha hb
      have : (QuotientGroup.mk' N) ⁅a, b⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at this
      exact this
    have keyX : ∀ (a : M), a ∈ X → ∀ (b : M), b ∈ X →
        Commute (QuotientGroup.mk' N a) (QuotientGroup.mk' N b) := fun a ha b hb => by
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul, hX a ha b hb]
    have keyY : ∀ (a : M), a ∈ Y → ∀ (b : M), b ∈ Y →
        Commute (QuotientGroup.mk' N a) (QuotientGroup.mk' N b) := fun a ha b hb => by
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul, hY a ha b hb]
    change Commute (QuotientGroup.mk' N (ux * vx)) (QuotientGroup.mk' N (uy * vy))
    rw [map_mul, map_mul]
    have cux : Commute (QuotientGroup.mk' N ux) (QuotientGroup.mk' N uy * QuotientGroup.mk' N vy) :=
      (keyX ux hux uy huy).mul_right (key ux hux vy hvy)
    have cvx : Commute (QuotientGroup.mk' N vx) (QuotientGroup.mk' N uy * QuotientGroup.mk' N vy) :=
      (key uy huy vx hvx).symm.mul_right (keyY vx hvx vy hvy)
    exact cux.mul_left cvx
  exact le_trans hMM_le hzzh
omit [Finite P] in
theorem zib {A H : Subgroup P} [A.Normal]
    (hH_le : H ≤ A) (hzblb : ∀ s ∈ H, ∀ t ∈ H, s * t = t * s) {g₁ g₂ : P}
    (hdisp₁ : ∀ a ∈ A, g₁⁻¹ * a * g₁ * a⁻¹ ∈ H)
    (hdisp₂ : ∀ a ∈ A, g₂⁻¹ * a * g₂ * a⁻¹ ∈ H)
    (hfix₁ : ∀ w ∈ H, g₁ * w = w * g₁) (hfix₂ : ∀ w ∈ H, g₂ * w = w * g₂) :
    ∀ a ∈ A, ⁅g₂, g₁⁆ * a = a * ⁅g₂, g₁⁆ := by
  intro a ha
  set s := g₁⁻¹ * a * g₁ * a⁻¹ with hs_def
  set t := g₂⁻¹ * a * g₂ * a⁻¹ with ht_def
  have hsH : s ∈ H := hdisp₁ a ha
  have htH : t ∈ H := hdisp₂ a ha
  have hsA : s ∈ A := hH_le hsH
  have htA : t ∈ A := hH_le htH
  have hconj₁ : g₁⁻¹ * a * g₁ = s * a := by rw [hs_def]; group
  have hconj₂ : g₂⁻¹ * a * g₂ = t * a := by rw [ht_def]; group
  have hg1s : g₁ * s = s * g₁ := hfix₁ s hsH
  have hg2t : g₂ * t = t * g₂ := hfix₂ t htH
  have fixR : ∀ (g w : P), g * w = w * g → g * w * g⁻¹ = w := fun g w hgw => by
    rw [hgw]; group
  have fixL : ∀ (g w : P), g * w = w * g → g⁻¹ * w * g = w := fun g w hgw => by
    rw [mul_assoc, ← hgw]; group
  have hconj₁' : g₁ * a * g₁⁻¹ = s⁻¹ * a := by
    have h1 : a = s * (g₁ * a * g₁⁻¹) := by
      have h := congrArg (fun z => g₁ * z * g₁⁻¹) hconj₁
      rw [show g₁ * (g₁⁻¹ * a * g₁) * g₁⁻¹ = a by group,
        show g₁ * (s * a) * g₁⁻¹ = (g₁ * s * g₁⁻¹) * (g₁ * a * g₁⁻¹) by group,
        fixR g₁ s hg1s] at h
      exact h
    refine mul_left_cancel (a := s) ?_
    rw [← h1]; group
  have hconj₂' : g₂ * a * g₂⁻¹ = t⁻¹ * a := by
    have h1 : a = t * (g₂ * a * g₂⁻¹) := by
      have h := congrArg (fun z => g₂ * z * g₂⁻¹) hconj₂
      rw [show g₂ * (g₂⁻¹ * a * g₂) * g₂⁻¹ = a by group,
        show g₂ * (t * a) * g₂⁻¹ = (g₂ * t * g₂⁻¹) * (g₂ * a * g₂⁻¹) by group,
        fixR g₂ t hg2t] at h
      exact h
    refine mul_left_cancel (a := t) ?_
    rw [← h1]; group
  have hst : s * t = t * s := hzblb s hsH t htH
  have hg2s : g₂ * s = s * g₂ := hfix₂ s hsH
  have hg1t : g₁ * t = t * g₁ := hfix₁ t htH
  have hg2si : g₂ * s⁻¹ = s⁻¹ * g₂ := hfix₂ s⁻¹ (H.inv_mem hsH)
  have hconj : ⁅g₂, g₁⁆ * a * (⁅g₂, g₁⁆)⁻¹ = a := by
    rw [commutatorElement_def]
    calc g₂ * g₁ * g₂⁻¹ * g₁⁻¹ * a * (g₂ * g₁ * g₂⁻¹ * g₁⁻¹)⁻¹
        = g₂ * g₁ * g₂⁻¹ * (g₁⁻¹ * a * g₁) * g₂ * g₁⁻¹ * g₂⁻¹ := by group
      _ = g₂ * g₁ * g₂⁻¹ * (s * a) * g₂ * g₁⁻¹ * g₂⁻¹ := by rw [hconj₁]
      _ = g₂ * g₁ * (g₂⁻¹ * s * g₂) * (g₂⁻¹ * a * g₂) * g₁⁻¹ * g₂⁻¹ := by group
      _ = g₂ * g₁ * s * (t * a) * g₁⁻¹ * g₂⁻¹ := by
            rw [hconj₂, fixL g₂ s hg2s]
      _ = g₂ * ((g₁ * s * g₁⁻¹) * (g₁ * t * g₁⁻¹) * (g₁ * a * g₁⁻¹)) * g₂⁻¹ := by group
      _ = g₂ * (s * t * (s⁻¹ * a)) * g₂⁻¹ := by
            rw [hconj₁', fixR g₁ s hg1s, fixR g₁ t hg1t]
      _ = (g₂ * s * g₂⁻¹) * (g₂ * t * g₂⁻¹) * (g₂ * s⁻¹ * g₂⁻¹) * (g₂ * a * g₂⁻¹) := by group
      _ = s * t * s⁻¹ * (t⁻¹ * a) := by
            rw [hconj₂', fixR g₂ s hg2s, fixR g₂ t hg2t, fixR g₂ s⁻¹ hg2si]
      _ = (s * t * s⁻¹ * t⁻¹) * a := by group
      _ = a := by
            rw [show s * t * s⁻¹ * t⁻¹ = 1 by
              rw [hst]; group]
            group
  have := hconj
  rw [mul_inv_eq_iff_eq_mul] at this
  rw [this]
omit [Finite P] in
omit [Fact (Nat.Prime p)] in
private theorem zgw (M : Subgroup P) :
    omega1Map M p = Subgroup.closure {n : P | n ∈ M ∧ n ^ p = 1} := by
  rw [omega1Map, Omega, MonoidHom.map_closure]
  congr 1
  ext n
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subgroup.coe_subtype, pow_one]
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨m.2, ?_⟩
    have : ((m ^ p : M) : P) = ((1 : M) : P) := by rw [hm]
    rwa [SubmonoidClass.coe_pow, OneMemClass.coe_one] at this
  · rintro ⟨hnM, hnp⟩
    refine ⟨⟨n, hnM⟩, ?_, rfl⟩
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    exact hnp
omit [Finite P] in
omit [Fact (Nat.Prime p)] in
private theorem zns {M : Subgroup P} {g n : P}
    (hM : ∀ m : P, m ∈ M → g * m * g⁻¹ ∈ M) (hn : n ∈ omega1Map M p) :
    g * n * g⁻¹ ∈ omega1Map M p := by
  rw [zgw] at hn ⊢
  induction hn using Subgroup.closure_induction with
  | mem w hw =>
    refine Subgroup.subset_closure ⟨hM w hw.1, ?_⟩
    rw [conj_pow, hw.2, mul_one, mul_inv_cancel]
  | one => simp
  | mul a b _ _ ha hb =>
    rw [show g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) by group]
    exact Subgroup.mul_mem _ ha hb
  | inv a _ ha =>
    rw [show g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ by group]
    exact Subgroup.inv_mem _ ha
private theorem zen (hp_odd : Odd p) (hP : IsPGroup p P)
    {A : Subgroup P} [A.Normal] (hzoz : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) {x : P}
    (hx_cent : ∀ w ∈ omega1OfAbelian P A p hzoz, x * w = w * x) (hxp : x ^ p = 1) :
    ∀ a ∈ A, x⁻¹ * a * x * a⁻¹ ∈ omega1OfAbelian P A p hzoz := by
  classical
  set H := omega1OfAbelian P A p hzoz with hH_def
  have hzpc : H ≤ A := zft
  have hztv : ∀ s ∈ H, ∀ t ∈ H, s * t = t * s :=
    fun s hs t ht => hzoz s (hzpc hs) t (hzpc ht)
  set G := A ⊔ Subgroup.zpowers x with hG_def
  set B₁ := H ⊔ Subgroup.zpowers x with hzvi
  have hxG : x ∈ G := Subgroup.mem_sup_right (Subgroup.mem_zpowers x)
  have hxB₁ : x ∈ B₁ := Subgroup.mem_sup_right (Subgroup.mem_zpowers x)
  have hzbai : A ≤ G := le_sup_left
  have hzbhq : B₁ ≤ G := sup_le (le_trans hzpc hzbai) le_sup_right
  have hzpl : H.Normal := by
    refine { conj_mem := ?_ }
    intro h hh g
    have hh' : h ∈ A ∧ h ^ p = 1 := hh
    refine (zv).mpr ⟨(inferInstance : A.Normal).conj_mem h hh'.1 g, ?_⟩
    calc (g * h * g⁻¹) ^ p = g * h ^ p * g⁻¹ := conj_pow
      _ = 1 := by rw [hh'.2, mul_one, mul_inv_cancel]
  have hzbnj : H.Normal := hzpl
  have hzblc : (↑B₁ : Set P) = (↑H : Set P) * (↑(Subgroup.zpowers x) : Set P) := by
    rw [hzvi]; exact Subgroup.normal_mul H (Subgroup.zpowers x)
  have hmem_B₁ : ∀ {b : P}, b ∈ B₁ → ∃ h ∈ H, ∃ k : ℤ, b = h * x ^ k := by
    intro b hb
    have hb' : b ∈ (↑H : Set P) * (↑(Subgroup.zpowers x) : Set P) := by
      rw [← hzblc]; exact hb
    obtain ⟨h, hh, z, hz, rfl⟩ := hb'
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    exact ⟨h, hh, k, rfl⟩
  have hzbhr : ∀ b ∈ B₁, ∀ b' ∈ B₁, b * b' = b' * b := by
    intro b hb b' hb'
    obtain ⟨h, hh, k, rfl⟩ := hmem_B₁ hb
    obtain ⟨h', hh', k', rfl⟩ := hmem_B₁ hb'
    have hxkh' : x ^ k * h' = h' * x ^ k := by
      have hxh' : x * h' = h' * x := hx_cent h' hh'
      exact (Commute.zpow_left (h := hxh') k).eq
    have hxk'h : x ^ k' * h = h * x ^ k' := by
      have : x * h = h * x := hx_cent h hh
      exact (Commute.zpow_left (h := this) k').eq
    have hhh' : h * h' = h' * h := hztv h hh h' hh'
    calc h * x ^ k * (h' * x ^ k') = h * (x ^ k * h') * x ^ k' := by group
      _ = h * (h' * x ^ k) * x ^ k' := by rw [hxkh']
      _ = (h * h') * (x ^ k * x ^ k') := by group
      _ = (h' * h) * (x ^ k' * x ^ k) := by rw [hhh', ← zpow_add, ← zpow_add, add_comm]
      _ = h' * (h * x ^ k') * x ^ k := by group
      _ = h' * (x ^ k' * h) * x ^ k := by rw [hxk'h]
      _ = h' * x ^ k' * (h * x ^ k) := by group
  have hmem_G : ∀ {m : P}, m ∈ G → ∃ a ∈ A, ∃ k : ℤ, m = a * x ^ k := by
    intro m hm
    have hm' : m ∈ (↑A : Set P) * (↑(Subgroup.zpowers x) : Set P) := by
      rw [← Subgroup.normal_mul A (Subgroup.zpowers x)]; exact hm
    obtain ⟨a, haA, z, hz, rfl⟩ := hm'
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
    exact ⟨a, haA, k, rfl⟩
  have hnorm_all : ∀ n : ℕ, ∀ G' : Subgroup P, Nat.card ↥G' = n → B₁ ≤ G' → G' ≤ G →
      ∀ b ∈ B₁, ∀ g ∈ G', g * b * g⁻¹ ∈ B₁ := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro G' hcard hB₁G' hG'G b hb g hg
      rcases eq_or_lt_of_le hB₁G' with hEq | hLt
      ·
        have hgB₁ : g ∈ B₁ := hEq ▸ hg
        exact B₁.mul_mem (B₁.mul_mem hgB₁ hb) (B₁.inv_mem hgB₁)
      ·
        have hG'pg : IsPGroup p ↥G' := hP.to_subgroup G'
        have : Finite ↥G' := inferInstance
        have hsub_lt : B₁.subgroupOf G' < ⊤ := by
          rw [lt_top_iff_ne_top, Ne, Subgroup.subgroupOf_eq_top]
          exact fun hle => absurd (le_antisymm hB₁G' hle) (ne_of_lt hLt)
        obtain ⟨M', hzxr, hM'_ge⟩ :=
          (IsCoatomic.eq_top_or_exists_le_coatom (B₁.subgroupOf G')).resolve_left
            (ne_of_lt hsub_lt)
        set M : Subgroup P := M'.map G'.subtype with hM_def
        have hzbhs : M ≤ G' := by rw [hM_def]; exact Subgroup.map_subtype_le M'
        have hztw : B₁ ≤ M := by
          rw [hM_def]
          intro y hy
          rw [Subgroup.mem_map]
          exact ⟨⟨y, hB₁G' hy⟩, hM'_ge (by rw [Subgroup.mem_subgroupOf]; exact hy), rfl⟩
        have hxM : x ∈ M := hztw hxB₁
        have hzvj : M ≤ G := le_trans hzbhs hG'G
        have hzpo : M'.Normal := hzxr.zht hG'pg
        have hzul : ∀ m ∈ M, ∀ g' ∈ G', g' * m * g'⁻¹ ∈ M := by
          intro m hm g' hg'
          rw [hM_def, Subgroup.mem_map] at hm ⊢
          obtain ⟨m₀, hm₀, rfl⟩ := hm
          refine ⟨(⟨g', hg'⟩ : ↥G') * m₀ * (⟨g', hg'⟩ : ↥G')⁻¹,
            hzpo.conj_mem m₀ hm₀ ⟨g', hg'⟩, ?_⟩
          rfl
        have hzbht : M < G' := by
          rw [hM_def]
          refine lt_of_le_of_ne (Subgroup.map_subtype_le M') (fun heq => ?_)
          apply hzxr.1
          have htop_map : (⊤ : Subgroup ↥G').map G'.subtype = G' :=
            (MonoidHom.range_eq_map G'.subtype).symm.trans G'.range_subtype
          exact Subgroup.map_injective G'.subtype_injective (heq.trans htop_map.symm)
        have hcard_lt : Nat.card ↥M < Nat.card ↥G' := by
          have hssub : (M : Set P) ⊂ (G' : Set P) := hzbht
          have h1 : Nat.card ↥M = (M : Set P).ncard := by
            rw [← Nat.card_coe_set_eq]; exact Nat.card_congr (Equiv.refl _)
          have h2 : Nat.card ↥G' = (G' : Set P).ncard := by
            rw [← Nat.card_coe_set_eq]; exact Nat.card_congr (Equiv.refl _)
          rw [h1, h2]
          exact Set.ncard_lt_ncard hssub
        have hIH : ∀ b ∈ B₁, ∀ g ∈ M, g * b * g⁻¹ ∈ B₁ :=
          ih (Nat.card ↥M) (hcard ▸ hcard_lt) M rfl hztw hzvj
        set X : Subgroup ↥M := B₁.subgroupOf M with hX_def
        set Y : Subgroup ↥M := A.subgroupOf M with hY_def
        have hzwf : Y.Normal := by
          rw [hY_def]; exact (inferInstance : A.Normal).comap M.subtype
        have hzboi : X.Normal := by
          refine { conj_mem := ?_ }
          intro w hw g
          rw [hX_def, Subgroup.mem_subgroupOf] at hw ⊢
          have hconj := hIH (w : P) hw (g : P) g.2
          rw [Subgroup.coe_mul, Subgroup.coe_mul, InvMemClass.coe_inv]
          exact hconj
        have hzvf : ∀ a ∈ X, ∀ b ∈ X, a * b = b * a := by
          intro a ha b hb
          rw [hX_def, Subgroup.mem_subgroupOf] at ha hb
          exact Subtype.ext (hzbhr (a : P) ha (b : P) hb)
        have hzvk : ∀ a ∈ Y, ∀ b ∈ Y, a * b = b * a := by
          intro a ha b hb
          rw [hY_def, Subgroup.mem_subgroupOf] at ha hb
          exact Subtype.ext (hzoz (a : P) ha (b : P) hb)
        have hzbld : X ⊔ Y = ⊤ := by
          rw [eq_top_iff]
          intro m _
          obtain ⟨a, haA, k, hk⟩ := hmem_G (hzvj m.2)
          have haM : a ∈ M := by
            have : a = (m : P) * (x ^ k)⁻¹ := by rw [hk]; group
            rw [this]; exact M.mul_mem m.2 (M.inv_mem (M.zpow_mem hxM k))
          have hxkM : x ^ k ∈ M := M.zpow_mem hxM k
          have hxkB₁ : x ^ k ∈ B₁ := B₁.zpow_mem hxB₁ k
          have hmem_a : (⟨a, haM⟩ : ↥M) ∈ Y := by rw [hY_def, Subgroup.mem_subgroupOf]; exact haA
          have hmem_xk : (⟨x ^ k, hxkM⟩ : ↥M) ∈ X := by
            rw [hX_def, Subgroup.mem_subgroupOf]; exact hxkB₁
          have hsplit : m = (⟨a, haM⟩ : ↥M) * ⟨x ^ k, hxkM⟩ := by
            apply Subtype.ext; rw [Subgroup.coe_mul]; exact hk
          rw [hsplit]
          exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hmem_a) (Subgroup.mem_sup_left hmem_xk)
        have hcl_M : _root_.commutator ↥M ≤ Subgroup.center ↥M :=
          ziv hzvf hzvk hzbld
        have hB₁_eq : B₁ = omega1Map M p := by
          rw [zgw]
          apply le_antisymm
          ·
            have hzble : H ≤ M := le_trans le_sup_left hztw
            rw [hzvi]
            apply sup_le
            · intro h hh
              exact Subgroup.subset_closure ⟨hzble hh, ((zv).mp hh).2⟩
            · rw [Subgroup.zpowers_le]
              exact Subgroup.subset_closure ⟨hxM, hxp⟩
          ·
            rw [Subgroup.closure_le]
            rintro n ⟨hnM, hnp⟩
            obtain ⟨a, haA, k, hk⟩ := hmem_G (hzvj hnM)
            have haM : a ∈ M := by
              have : a = n * (x ^ k)⁻¹ := by rw [hk]; group
              rw [this]; exact M.mul_mem hnM (M.inv_mem (M.zpow_mem hxM k))
            have hxkM : x ^ k ∈ M := M.zpow_mem hxM k
            have hxkpP : (x ^ k) ^ p = 1 := by
              rw [← zpow_natCast (x ^ k) p, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hxp,
                one_zpow]
            have hap : a ^ p = 1 := by
              have hnp' : (⟨n, hnM⟩ : ↥M) ^ p = 1 := by
                apply Subtype.ext
                rw [SubmonoidClass.coe_pow, OneMemClass.coe_one, Subgroup.coe_mk]; exact hnp
              have hxkp' : ((⟨x ^ k, hxkM⟩ : ↥M)⁻¹) ^ p = 1 := by
                apply Subtype.ext
                rw [SubmonoidClass.coe_pow, OneMemClass.coe_one, InvMemClass.coe_inv,
                  Subgroup.coe_mk, inv_pow, hxkpP, inv_one]
              have hmul := zeg hp_odd hcl_M hnp' hxkp'
              have hcoe : (((⟨n, hnM⟩ : ↥M) * (⟨x ^ k, hxkM⟩ : ↥M)⁻¹ : ↥M) : P) = a := by
                simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
                rw [hk]; group
              have hfin : ((((⟨n, hnM⟩ : ↥M) * (⟨x ^ k, hxkM⟩ : ↥M)⁻¹) ^ p : ↥M) : P)
                  = ((1 : ↥M) : P) := by rw [hmul]
              rwa [SubmonoidClass.coe_pow, hcoe, OneMemClass.coe_one] at hfin
            have haH : a ∈ H := (zv).mpr ⟨haA, hap⟩
            have haB₁ : a ∈ B₁ := by rw [hzvi]; exact Subgroup.mem_sup_left haH
            rw [hk]
            exact B₁.mul_mem haB₁ (B₁.zpow_mem hxB₁ k)
        rw [hB₁_eq] at hb ⊢
        exact zns (fun m hm => hzul m hm g hg) hb
  have hzum : ∀ b ∈ B₁, ∀ g ∈ G, g * b * g⁻¹ ∈ B₁ :=
    hnorm_all (Nat.card ↥G) G rfl hzbhq le_rfl
  intro a ha
  have haxa : a * x * a⁻¹ ∈ B₁ := hzum x hxB₁ a (hzbai ha)
  obtain ⟨h, hh, k, hk⟩ := hmem_B₁ haxa
  have hcomm_eq : a * x * a⁻¹ * x⁻¹ = h * x ^ (k - 1) := by
    rw [hk, zpow_sub, zpow_one]; group
  have hcomm_A : a * x * a⁻¹ * x⁻¹ ∈ A := by
    have h1 : x * a⁻¹ * x⁻¹ ∈ A := (inferInstance : A.Normal).conj_mem a⁻¹ (A.inv_mem ha) x
    have : a * (x * a⁻¹ * x⁻¹) ∈ A := A.mul_mem ha h1
    rwa [show a * (x * a⁻¹ * x⁻¹) = a * x * a⁻¹ * x⁻¹ by group] at this
  have hxk_A : x ^ (k - 1) ∈ A := by
    have : x ^ (k - 1) = h⁻¹ * (a * x * a⁻¹ * x⁻¹) := by rw [hcomm_eq]; group
    rw [this]; exact A.mul_mem (A.inv_mem (hzpc hh)) hcomm_A
  have hxk_pow : (x ^ (k - 1)) ^ p = 1 := by
    rw [← zpow_natCast (x ^ (k - 1)) p, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hxp,
      one_zpow]
  have hxk_H : x ^ (k - 1) ∈ H := (zv).mpr ⟨hxk_A, hxk_pow⟩
  have hcomm_H : a * x * a⁻¹ * x⁻¹ ∈ H := by rw [hcomm_eq]; exact H.mul_mem hh hxk_H
  have hconj_mem : x⁻¹ * (a * x * a⁻¹ * x⁻¹) * (x⁻¹)⁻¹ ∈ H :=
    hzpl.conj_mem _ hcomm_H x⁻¹
  have heq : x⁻¹ * a * x * a⁻¹ = x⁻¹ * (a * x * a⁻¹ * x⁻¹) * (x⁻¹)⁻¹ := by group
  rw [heq]; exact hconj_mem
private theorem zlt (hp_odd : Odd p) (hP : IsPGroup p P)
    {A : Subgroup P} [A.Normal] (hzoz : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hzqo : ∀ N : Subgroup P, N.Normal →
      (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) → A ≤ N → N = A) :
    ∀ u v : P, u ∈ Subgroup.centralizer (↑(omega1OfAbelian P A p hzoz) : Set P) →
      v ∈ Subgroup.centralizer (↑(omega1OfAbelian P A p hzoz) : Set P) →
      u ^ p = 1 → v ^ p = 1 → (u * v) ^ p = 1 := by
  classical
  set H := omega1OfAbelian P A p hzoz with hH_def
  set C := Subgroup.centralizer (↑H : Set P) with hC_def
  have hp : p.Prime := Fact.out
  have hzpc : H ≤ A := zft
  have hztv : ∀ s ∈ H, ∀ t ∈ H, s * t = t * s :=
    fun s hs t ht => hzoz s (hzpc hs) t (hzpc ht)
  have hCA : Subgroup.centralizer (↑A : Set P) = A :=
    zcl hP hzoz hzqo
  have key : ∀ n : ℕ, ∀ u v : P, u ∈ C → v ∈ C → u ^ p = 1 → v ^ p = 1 →
      Nat.card ↥(Subgroup.closure ({u, v} : Set P)) = n → (u * v) ^ p = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u v huC hvC hup hvp hcard
      have hconj_C : u * v * u⁻¹ ∈ C := by
        rw [hC_def, Subgroup.mem_centralizer_iff]
        intro w hw
        have hxw : Commute w u := (Subgroup.mem_centralizer_iff.mp huC) w hw
        have hyw : Commute w v := (Subgroup.mem_centralizer_iff.mp hvC) w hw
        exact ((hxw.mul_right hyw).mul_right hxw.inv_right).eq
      set K := Subgroup.closure ({u, v} : Set P) with hK_def
      have huK : u ∈ K := Subgroup.subset_closure (by simp)
      have hvK : v ∈ K := Subgroup.subset_closure (by simp)
      by_cases hcl : _root_.commutator ↥K ≤ Subgroup.center ↥K
      ·
        have hup' : (⟨u, huK⟩ : ↥K) ^ p = 1 := by
          apply Subtype.ext; rw [SubmonoidClass.coe_pow, OneMemClass.coe_one, Subgroup.coe_mk]
          exact hup
        have hvp' : (⟨v, hvK⟩ : ↥K) ^ p = 1 := by
          apply Subtype.ext; rw [SubmonoidClass.coe_pow, OneMemClass.coe_one, Subgroup.coe_mk]
          exact hvp
        have hmul := zeg hp_odd hcl hup' hvp'
        have h2 : (((⟨u, huK⟩ : ↥K) * ⟨v, hvK⟩) ^ p : ↥K) = (1 : ↥K) := hmul
        have h3 : ((((⟨u, huK⟩ : ↥K) * ⟨v, hvK⟩) ^ p : ↥K) : P) = ((1 : ↥K) : P) := by rw [h2]
        rwa [SubmonoidClass.coe_pow, Subgroup.coe_mul, Subgroup.coe_mk, Subgroup.coe_mk,
          OneMemClass.coe_one] at h3
      ·
        exfalso
        have hncyc : ¬ IsCyclic ↥K := by
          intro hcyc
          apply hcl
          have := hcyc
          have hcomm_K : ∀ a b : ↥K, a * b = b * a :=
            (MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
              (MonoidHom.id ↥K) (by simp)).is_comm.comm
          have hcenter_top : Subgroup.center ↥K = ⊤ := by
            rw [eq_top_iff]
            intro z _
            rw [Subgroup.mem_center_iff]
            intro w; exact hcomm_K w z
          rw [hcenter_top]; exact le_top
        have hVU_eq : Subgroup.closure ({v, u} : Set P) = K := by
          rw [hK_def, Set.pair_comm v u]
        have hncyc' : ¬ IsCyclic ↥(Subgroup.closure ({v, u} : Set P)) := by
          rw [hVU_eq]; exact hncyc
        have hlt : Subgroup.closure ({u, v * u * v⁻¹} : Set P) < K := by
          have hlt0 := zle (x := v) (y := u) hP hncyc'
          rwa [hVU_eq] at hlt0
        have hconj_C' : v * u * v⁻¹ ∈ C := by
          rw [hC_def, Subgroup.mem_centralizer_iff]
          intro w hw
          have hxw : Commute w v := (Subgroup.mem_centralizer_iff.mp hvC) w hw
          have hyw : Commute w u := (Subgroup.mem_centralizer_iff.mp huC) w hw
          exact ((hxw.mul_right hyw).mul_right hxw.inv_right).eq
        have hvuv_p : (v * u * v⁻¹) ^ p = 1 := by rw [conj_pow, hup, mul_one, mul_inv_cancel]
        have huinv_p : (u⁻¹) ^ p = 1 := by rw [inv_pow, hup, inv_one]
        have hsub_le : Subgroup.closure ({v * u * v⁻¹, u⁻¹} : Set P) ≤
            Subgroup.closure ({u, v * u * v⁻¹} : Set P) := by
          rw [Subgroup.closure_le]
          rintro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · exact Subgroup.subset_closure (by simp)
          · exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
        have hncard : ∀ S : Subgroup P, Nat.card ↥S = (S : Set P).ncard := fun S => by
          rw [← Nat.card_coe_set_eq]; exact Nat.card_congr (Equiv.refl _)
        have hcard_sub : Nat.card ↥(Subgroup.closure ({v * u * v⁻¹, u⁻¹} : Set P)) < n := by
          rw [← hcard, hncard, hncard]
          calc ((Subgroup.closure ({v * u * v⁻¹, u⁻¹} : Set P)) : Set P).ncard
              ≤ ((Subgroup.closure ({u, v * u * v⁻¹} : Set P)) : Set P).ncard :=
                Set.ncard_le_ncard hsub_le (Set.toFinite _)
            _ < (K : Set P).ncard := Set.ncard_lt_ncard hlt (Set.toFinite _)
        have hvu_comm_p : (v * u * v⁻¹ * u⁻¹) ^ p = 1 := by
          have := ih _ (hcard ▸ hcard_sub) (v * u * v⁻¹) u⁻¹ hconj_C' (C.inv_mem huC)
            hvuv_p huinv_p rfl
          rwa [show v * u * v⁻¹ * u⁻¹ = (v * u * v⁻¹) * u⁻¹ by group]
        have hu_cent : ∀ w ∈ H, u * w = w * u := fun w hw =>
          ((Subgroup.mem_centralizer_iff.mp huC) w hw).symm
        have hv_cent : ∀ w ∈ H, v * w = w * v := fun w hw =>
          ((Subgroup.mem_centralizer_iff.mp hvC) w hw).symm
        have hstab_u : ∀ a ∈ A, u⁻¹ * a * u * a⁻¹ ∈ H :=
          zen hp_odd hP hzoz hu_cent hup
        have hstab_v : ∀ a ∈ A, v⁻¹ * a * v * a⁻¹ ∈ H :=
          zen hp_odd hP hzoz hv_cent hvp
        have hcomm_cent_A : ∀ a ∈ A, ⁅v, u⁆ * a = a * ⁅v, u⁆ :=
          zib hzpc hztv hstab_u hstab_v hu_cent hv_cent
        have hcomm_in_A : ⁅v, u⁆ ∈ A := by
          rw [← hCA, Subgroup.mem_centralizer_iff]
          intro a ha; exact (hcomm_cent_A a ha).symm
        have hcomm_p : (⁅v, u⁆) ^ p = 1 := by rw [commutatorElement_def]; exact hvu_comm_p
        have hcomm_in_H : ⁅v, u⁆ ∈ H := (zv).mpr ⟨hcomm_in_A, hcomm_p⟩
        have hzpu : K ≤ C := by
          rw [hK_def, Subgroup.closure_le]
          intro z hz
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · exact huC
          · exact hvC
        have hvuK : ⁅v, u⁆ ∈ K := by
          rw [commutatorElement_def]
          exact K.mul_mem (K.mul_mem (K.mul_mem hvK huK) (K.inv_mem hvK)) (K.inv_mem huK)
        have hz_center : (⟨⁅v, u⁆, hvuK⟩ : ↥K) ∈ Subgroup.center ↥K := by
          rw [Subgroup.mem_center_iff]
          intro w
          apply Subtype.ext
          rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mk]
          have hwC : (w : P) ∈ C := hzpu w.2
          exact ((Subgroup.mem_centralizer_iff.mp hwC) _ hcomm_in_H).symm
        apply hcl
        rw [← Subgroup.Normal.quotient_commutative_iff_commutator_le]
        have huK' : (⟨u, huK⟩ : ↥K) ∈ (⊤ : Subgroup ↥K) := Subgroup.mem_top _
        have hvK' : (⟨v, hvK⟩ : ↥K) ∈ (⊤ : Subgroup ↥K) := Subgroup.mem_top _
        have htop_gen : (⊤ : Subgroup ↥K) =
            Subgroup.closure ({⟨u, huK⟩, ⟨v, hvK⟩} : Set ↥K) := by
          refine le_antisymm (fun w _ => ?_) le_top
          have hwK : (w : P) ∈ Subgroup.closure ({u, v} : Set P) := by rw [← hK_def]; exact w.2
          have key2 : ∀ z : P, z ∈ Subgroup.closure ({u, v} : Set P) →
              ∀ (hz : z ∈ K), (⟨z, hz⟩ : ↥K) ∈ Subgroup.closure ({⟨u, huK⟩, ⟨v, hvK⟩} : Set ↥K) :=
                  by
            intro z hzc
            induction hzc using Subgroup.closure_induction with
            | mem w hw =>
              intro hzK
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
              rcases hw with rfl | rfl
              · exact Subgroup.subset_closure (by simp)
              · exact Subgroup.subset_closure (by simp)
            | one =>
              intro hz
              exact (show (⟨1, hz⟩ : ↥K) = 1 from Subtype.ext rfl) ▸ one_mem _
            | mul a b ha hb iha ihb =>
              intro hzK
              have haK : a ∈ K := hK_def ▸ ha
              have hbK : b ∈ K := hK_def ▸ hb
              have := Subgroup.mul_mem _ (iha haK) (ihb hbK)
              rwa [show (⟨a * b, hzK⟩ : ↥K) = ⟨a, haK⟩ * ⟨b, hbK⟩ from rfl]
            | inv a ha iha =>
              intro hzK
              have haK : a ∈ K := hK_def ▸ ha
              have := Subgroup.inv_mem _ (iha haK)
              rwa [show (⟨a⁻¹, hzK⟩ : ↥K) = (⟨a, haK⟩ : ↥K)⁻¹ from rfl]
          have := key2 (w : P) hwK w.2
          rwa [Subtype.coe_eta] at this
        refine ⟨⟨fun a b => ?_⟩⟩
        obtain ⟨a', rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center ↥K) a
        obtain ⟨b', rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center ↥K) b
        have hgen_comm : ∀ s ∈ ({⟨u, huK⟩, ⟨v, hvK⟩} : Set ↥K),
            ∀ t ∈ ({⟨u, huK⟩, ⟨v, hvK⟩} : Set ↥K),
            Commute (QuotientGroup.mk' (Subgroup.center ↥K) s)
              (QuotientGroup.mk' (Subgroup.center ↥K) t) := by
          have hzxs : Commute (QuotientGroup.mk' (Subgroup.center ↥K) ⟨u, huK⟩)
              (QuotientGroup.mk' (Subgroup.center ↥K) ⟨v, hvK⟩) := by
            rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
            have hcomm_eq : (⁅(⟨u, huK⟩ : ↥K), ⟨v, hvK⟩⁆ : ↥K) = (⟨⁅v, u⁆, hvuK⟩ : ↥K)⁻¹ := by
              rw [commutatorElement_def]
              apply Subtype.ext
              simp only [Subgroup.coe_mul, InvMemClass.coe_inv,
                commutatorElement_def]
              group
            rw [hcomm_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
            exact Subgroup.inv_mem _ hz_center
          intro s hs t ht
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs ht
          rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
          · exact Commute.refl _
          · exact hzxs
          · exact hzxs.symm
          · exact Commute.refl _
        have hmem_a : a' ∈ Subgroup.closure ({⟨u, huK⟩, ⟨v, hvK⟩} : Set ↥K) := by
          rw [← htop_gen]; exact Subgroup.mem_top _
        have hmem_b : b' ∈ Subgroup.closure ({⟨u, huK⟩, ⟨v, hvK⟩} : Set ↥K) := by
          rw [← htop_gen]; exact Subgroup.mem_top _
        change Commute (QuotientGroup.mk' (Subgroup.center ↥K) a')
          (QuotientGroup.mk' (Subgroup.center ↥K) b')
        refine Subgroup.closure_induction₂ (p := fun a b _ _ =>
          Commute (QuotientGroup.mk' (Subgroup.center ↥K) a)
            (QuotientGroup.mk' (Subgroup.center ↥K) b)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hmem_a hmem_b
        ·
          intro s t hs ht; exact hgen_comm s hs t ht
        ·
          intro s _; exact Commute.one_left _
        ·
          intro s _; exact Commute.one_right _
        ·
          intro s t z _ _ _ h1 h2; rw [map_mul]; exact h1.mul_left h2
        ·
          intro s t z _ _ _ h1 h2; rw [map_mul]; exact h1.mul_right h2
        ·
          intro s t _ _ h; rw [map_inv]; exact h.inv_left
        ·
          intro s t _ _ h; rw [map_inv]; exact h.inv_right
  exact fun u v huC hvC hup hvp => key _ u v huC hvC hup hvp rfl
theorem zeq
    {P : Type*} [Group P] [Finite P] {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (hP : IsPGroup p P) {A : Subgroup P} [A.Normal]
    (hzoz : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hzqo : ∀ N : Subgroup P, N.Normal →
      (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) → A ≤ N → N = A)
    (hzbce : ∀ B : Subgroup P, B.Normal → IsMulCommutative B →
      pRank B p ≤ pRank A p) :
    (Omega (↥(Subgroup.centralizer ((omega1OfAbelian P A p hzoz : Subgroup P) : Set P))) p 1).map
        (Subgroup.centralizer
          ((omega1OfAbelian P A p hzoz : Subgroup P) : Set P)).subtype
      = omega1OfAbelian P A p hzoz := by
  classical
  set H := omega1OfAbelian P A p hzoz with hH_def
  set C := Subgroup.centralizer (↑H : Set P) with hC_def
  have hp : p.Prime := Fact.out
  have hzpc : H ≤ A := zft
  change omega1Map C p = H
  have hmul := zlt hp_odd hP hzoz hzqo
  let Dsub : Subgroup P :=
    { carrier := {n : P | n ∈ C ∧ n ^ p = 1}
      mul_mem' := fun {a b} ha hb => ⟨C.mul_mem ha.1 hb.1, hmul a b ha.1 hb.1 ha.2 hb.2⟩
      one_mem' := ⟨C.one_mem, one_pow p⟩
      inv_mem' := fun {a} ha => ⟨C.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hDset : ∀ d : P, d ∈ omega1Map C p ↔ d ∈ C ∧ d ^ p = 1 := by
    intro d
    rw [zgw]
    constructor
    · intro hd
      have hsub : Subgroup.closure {n : P | n ∈ C ∧ n ^ p = 1} ≤ Dsub := by
        rw [Subgroup.closure_le]; exact fun z hz => hz
      exact hsub hd
    · intro ⟨hdC, hdp⟩
      exact Subgroup.subset_closure ⟨hdC, hdp⟩
  have hzblf : H ≤ C := by
    rw [hC_def]
    intro h hh
    rw [Subgroup.mem_centralizer_iff]
    intro w hw
    exact (hzoz w (hzpc hw) h (hzpc hh))
  have hzvl : H ≤ omega1Map C p := by
    intro h hh
    rw [hDset]
    exact ⟨hzblf hh, ((zv).mp hh).2⟩
  have hzpl : H.Normal := by
    refine { conj_mem := ?_ }
    intro h hh g
    have hh' : h ∈ A ∧ h ^ p = 1 := hh
    refine (zv).mpr ⟨(inferInstance : A.Normal).conj_mem h hh'.1 g, ?_⟩
    calc (g * h * g⁻¹) ^ p = g * h ^ p * g⁻¹ := conj_pow
      _ = 1 := by rw [hh'.2, mul_one, mul_inv_cancel]
  have := hzpl
  have hzpf : C.Normal := by rw [hC_def]; infer_instance
  have hzsd : (omega1Map C p).Normal :=
    zia znx
      (by rw [omega1Map]; rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective
        C.subtype_injective]; exact Omega.characteristic)
  refine le_antisymm ?_ hzvl
  by_contra hnotle
  have hHD_lt : H < omega1Map C p := lt_of_le_of_ne hzvl (fun heq => hnotle (heq ▸ le_rfl))
  set q := QuotientGroup.mk' H with hq_def
  have hPQ : IsPGroup p (P ⧸ H) := hP.to_quotient H
  set Dbar := (omega1Map C p).map q with hzbeo
  have hzbnk : Dbar.Normal :=
    Subgroup.Normal.map hzsd q (QuotientGroup.mk'_surjective H)
  have hzbhu : Dbar ≠ ⊥ := by
    obtain ⟨d, hdD, hdH⟩ := SetLike.exists_of_lt hHD_lt
    intro hbot
    apply hdH
    have : q d ∈ Dbar := Subgroup.mem_map_of_mem q hdD
    rw [hbot, Subgroup.mem_bot] at this
    exact (QuotientGroup.eq_one_iff d).mp this
  obtain ⟨xbar, hxbar_D, hxbar_center, hxbar_ne, hxbar_p⟩ :=
    zgj hPQ hzbhu
  have hzp_center : Subgroup.zpowers xbar ≤ Subgroup.center (P ⧸ H) :=
    Subgroup.zpowers_le.mpr hxbar_center
  have hzp_normal : (Subgroup.zpowers xbar).Normal :=
    { conj_mem := fun n hn g => by
        rw [Subgroup.mem_center_iff.mp (hzp_center hn) g, mul_assoc, mul_inv_cancel, mul_one]
        exact hn }
  set E := (Subgroup.zpowers xbar).comap q with hE_def
  have hzbep : E.Normal := inferInstance
  have hzsy : H ≤ E := by
    intro h hh
    rw [hE_def, Subgroup.mem_comap, hq_def, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff h).mpr hh]
    exact one_mem _
  have hzbaj : E ≤ omega1Map C p := by
    have h1 : E ≤ Dbar.comap q := Subgroup.comap_mono (Subgroup.zpowers_le.mpr hxbar_D)
    have h2 : Dbar.comap q = H ⊔ omega1Map C p := by
      rw [hzbeo, hq_def, QuotientGroup.comap_map_mk']
    rwa [h2, sup_eq_right.mpr hzvl] at h1
  have hHE_lt : H < E := by
    refine lt_of_le_of_ne hzsy (fun heq => hxbar_ne ?_)
    obtain ⟨x, hx_eq⟩ := QuotientGroup.mk'_surjective H xbar
    have hxE : x ∈ E := by
      rw [hE_def, Subgroup.mem_comap, hq_def, hx_eq]; exact Subgroup.mem_zpowers xbar
    have hxH : x ∈ H := by rw [heq]; exact hxE
    rw [← hx_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hxH
  have hzvm : E ≤ C := le_trans hzbaj znx
  have hcard_E : Nat.card ↥E = p * Nat.card ↥H := by
    have hf_mem : ∀ e : E, q (e : P) ∈ Subgroup.zpowers xbar := fun e => e.2
    set f : E →* Subgroup.zpowers xbar :=
      (q.comp E.subtype).codRestrict (Subgroup.zpowers xbar) hf_mem with hf_def
    have hf_surj : Function.Surjective f := by
      rintro ⟨z, hz⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      obtain ⟨w, hw_eq⟩ := QuotientGroup.mk'_surjective H xbar
      refine ⟨⟨w ^ k, ?_⟩, ?_⟩
      · rw [hE_def, Subgroup.mem_comap, hq_def, map_zpow, hw_eq]
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
      · apply Subtype.ext
        change q (w ^ k) = xbar ^ k
        rw [map_zpow, hw_eq]
    have hf_ker : f.ker = H.subgroupOf E := by
      ext e
      rw [MonoidHom.mem_ker, hf_def, Subgroup.mem_subgroupOf]
      constructor
      · intro he
        have : q (e : P) = 1 := by
          have := congrArg Subtype.val he
          exact this
        exact (QuotientGroup.eq_one_iff _).mp this
      · intro he
        apply Subtype.ext
        change q (e : P) = 1
        rw [hq_def, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact he
    have hord : orderOf xbar = p := by
      have hdvd : orderOf xbar ∣ p := orderOf_dvd_of_pow_eq_one hxbar_p
      rcases (hp.eq_one_or_self_of_dvd _ hdvd) with h1 | h1
      · exact absurd (orderOf_eq_one_iff.mp h1) hxbar_ne
      · exact h1
    have hquot_card : Nat.card (E ⧸ H.subgroupOf E) = p := by
      rw [← hf_ker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv,
        Nat.card_zpowers, hord]
    have hcard_H_sub : Nat.card ↥(H.subgroupOf E) = Nat.card ↥H :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzsy).toEquiv
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (H.subgroupOf E), hquot_card,
      hcard_H_sub]
  have hzun : (H.subgroupOf E) ≤ Subgroup.center ↥E := by
    intro h hh
    rw [Subgroup.mem_subgroupOf] at hh
    rw [Subgroup.mem_center_iff]
    intro e
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul]
    have heC : (e : P) ∈ C := hzvm e.2
    exact ((Subgroup.mem_centralizer_iff.mp heC) _ hh).symm
  have hzbnt : IsCyclic (E ⧸ H.subgroupOf E) := by
    have hf_mem : ∀ e : E, q (e : P) ∈ Subgroup.zpowers xbar := fun e => e.2
    set f : E →* Subgroup.zpowers xbar :=
      (q.comp E.subtype).codRestrict (Subgroup.zpowers xbar) hf_mem with hf_def
    have hf_surj : Function.Surjective f := by
      rintro ⟨z, hz⟩
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
      obtain ⟨w, hw_eq⟩ := QuotientGroup.mk'_surjective H xbar
      refine ⟨⟨w ^ k, ?_⟩, ?_⟩
      · rw [hE_def, Subgroup.mem_comap, hq_def, map_zpow, hw_eq]
        exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
      · apply Subtype.ext
        change q (w ^ k) = xbar ^ k
        rw [map_zpow, hw_eq]
    have hf_ker : f.ker = H.subgroupOf E := by
      ext e
      rw [MonoidHom.mem_ker, hf_def, Subgroup.mem_subgroupOf]
      constructor
      · intro he
        have : q (e : P) = 1 := by
          have := congrArg Subtype.val he
          exact this
        exact (QuotientGroup.eq_one_iff _).mp this
      · intro he
        apply Subtype.ext
        change q (e : P) = 1
        rw [hq_def, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact he
    have : IsCyclic (Subgroup.zpowers xbar) := inferInstance
    have hcyc_ker : IsCyclic (E ⧸ f.ker) := isCyclic_of_surjective
      (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).symm.toMonoidHom
      (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).symm.surjective
    exact isCyclic_of_surjective (QuotientGroup.quotientMulEquivOfEq hf_ker).toMonoidHom
      (QuotientGroup.quotientMulEquivOfEq hf_ker).surjective
  have hzbak : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a := by
    intro a ha b hb
    have := (MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
      (QuotientGroup.mk' (H.subgroupOf E))
      (le_trans (le_of_eq (QuotientGroup.ker_mk' _)) hzun)).is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩
    exact congrArg Subtype.val this
  have hzbcf : IsMulCommutative ↥E := ⟨⟨fun a b => Subtype.ext (hzbak a a.2 b b.2)⟩⟩
  have hzbeq : E.IsElementaryAbelian p := by
    refine ⟨fun a b => Subtype.ext (hzbak a a.2 b b.2), fun e => ?_⟩
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, OneMemClass.coe_one]
    exact ((hDset (e : P)).mp (hzbaj e.2)).2
  have hlogE_le : Nat.log p (Nat.card ↥E) ≤ pRank ↥E p := by
    have htop : (⊤ : Subgroup ↥E).IsElementaryAbelian p :=
      (hzbeq : Od.GroupTheory.IsElementaryAbelian p ↥E).to_subgroup ⊤
    have hle := le_pRank (⊤ : Subgroup ↥E) htop
    rwa [Subgroup.card_top] at hle
  have hcardH_pos : Nat.card ↥H ≠ 0 := Nat.card_pos.ne'
  have hlogE_eq : Nat.log p (Nat.card ↥E) = Nat.log p (Nat.card ↥H) + 1 := by
    rw [hcard_E, mul_comm, Nat.log_mul_base hp.one_lt hcardH_pos]
  have hpRankA_le : pRank ↥A p ≤ Nat.log p (Nat.card ↥H) := by
    rw [zga]
    intro B hB
    have hBH : B.map A.subtype ≤ H := by
      rintro _ ⟨b, hbB, rfl⟩
      refine (zv).mpr ⟨b.2, ?_⟩
      have hbp : (⟨b, hbB⟩ : ↥B) ^ p = 1 := hB.pow_eq_one ⟨b, hbB⟩
      have hbA : (b : A) ^ p = 1 := by
        have h2 : (((⟨b, hbB⟩ : ↥B) ^ p : ↥B) : ↥A) = ((1 : ↥B) : ↥A) := by rw [hbp]
        simpa using h2
      have h3 : (((b : A) ^ p : ↥A) : P) = ((1 : ↥A) : P) := by rw [hbA]
      simpa [Subgroup.coe_subtype] using h3
    calc Nat.log p (Nat.card B) = Nat.log p (Nat.card (B.map A.subtype)) := by
          rw [Subgroup.card_map_of_injective A.subtype_injective]
      _ ≤ Nat.log p (Nat.card ↥H) :=
          Nat.log_mono_right (Nat.card_le_card_of_injective _
            (Subgroup.inclusion_injective hBH))
  have hmaxRank := hzbce E hzbep hzbcf
  have : Nat.log p (Nat.card ↥H) + 1 ≤ Nat.log p (Nat.card ↥H) :=
    calc Nat.log p (Nat.card ↥H) + 1 = Nat.log p (Nat.card ↥E) := hlogE_eq.symm
      _ ≤ pRank ↥E p := hlogE_le
      _ ≤ pRank ↥A p := hmaxRank
      _ ≤ Nat.log p (Nat.card ↥H) := hpRankA_le
  exact Nat.not_succ_le_self _ this
theorem zgc
    {P : Type*} [Group P] [Finite P] {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (hP : IsPGroup p P)
    (hdn : ∀ B : Subgroup P, B.Normal → IsMulCommutative B → pRank B p ≤ 2) :
    pRank P p ≤ 2 := by
  classical
  have hp := (Fact.out : p.Prime)
  rw [zga]
  intro E hE
  by_contra hElog
  rw [not_le] at hElog
  obtain ⟨A, hAmax, hzber⟩ := zic (G := P) p
  have hAnorm : A.Normal := hAmax.isNormal
  have hzbno : IsMulCommutative A := hAmax.isMulCommutative
  have hzoz : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x :=
    fun x hx y hy => congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : A) (⟨y, hy⟩ : A))
  have hzqo : ∀ N : Subgroup P, N.Normal →
      (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) → A ≤ N → N = A :=
    fun N hN hNc hAN => hAmax.maximal N hN
      (IsMulCommutative.of_comm fun x y => Subtype.ext (hNc x x.2 y y.2)) hAN
  have h414 := zeq hp_odd hP hzoz hzqo
    hzber
  set H := omega1OfAbelian P A p hzoz with hHdef
  set C := Subgroup.centralizer (↑H : Set P) with hCdef
  have hzpc : H ≤ A := zft
  have hzpl : H.Normal := by
    refine { conj_mem := fun h hh g => ?_ }
    have hh' : h ∈ A ∧ h ^ p = 1 := hh
    refine (zv).mpr ⟨hAnorm.conj_mem h hh'.1 g, ?_⟩
    calc (g * h * g⁻¹) ^ p = g * h ^ p * g⁻¹ := conj_pow
      _ = 1 := by rw [hh'.2, mul_one, mul_inv_cancel]
  have : H.Normal := hzpl
  have hH_ea : IsElementaryAbelian p ↥H :=
    ⟨fun x y => Subtype.ext (hzoz x.val (hzpc x.2) y.val (hzpc y.2)),
     fun x => Subtype.ext (by simpa using ziw x.2)⟩
  have hHcomm : IsMulCommutative ↥H := IsMulCommutative.of_comm hH_ea.comm
  have hzsk : Nat.card ↥H ≤ p ^ 2 := by
    have hlogle : Nat.log p (Nat.card ↥H) ≤ 2 :=
      le_trans hH_ea.zlz (hdn H hzpl hHcomm)
    calc Nat.card ↥H = p ^ Nat.log p (Nat.card ↥H) := by
            rw [hH_ea.zkm, hH_ea.card_eq_pow_finrank]
      _ ≤ p ^ 2 := Nat.pow_le_pow_right hp.one_le hlogle
  have hΩC_le_H : ∀ x : P, x ∈ C → x ^ p = 1 → x ∈ H := by
    intro x hxC hxp
    have hg1 : (⟨x, hxC⟩ : ↥C) ^ (p ^ 1) = 1 := by
      rw [pow_one]; exact Subtype.ext (by push_cast; exact hxp)
    have hmem : x ∈ (Omega (↥C) p 1).map C.subtype :=
      ⟨⟨x, hxC⟩, Omega.mem_of_pow_eq_one hg1, rfl⟩
    rwa [h414] at hmem
  let φ : ↥E →* MulAut ↥H := (MulAut.conjNormal (H := H)).comp E.subtype
  have hrange_pg : IsPGroup p ↥φ.range :=
    hE.isPGroup.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hrange_le : Nat.card ↥φ.range ≤ p :=
    zew hH_ea hzsk hrange_pg
  have hzbes : Nat.card ↥E = Nat.card ↥φ.range * Nat.card ↥φ.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker,
        Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv]
  have hker_map_le : φ.ker.map E.subtype ≤ H := by
    rintro _ hx
    rw [Subgroup.mem_map] at hx
    obtain ⟨e, he_ker, rfl⟩ := hx
    have he_pow : (E.subtype e) ^ p = 1 := by
      simpa using congrArg (Subgroup.subtype E) (hE.pow_eq_one e)
    have hc1 : MulAut.conjNormal (H := H) (E.subtype e) = 1 := by
      have hk : φ e = 1 := he_ker
      simpa [φ, MonoidHom.comp_apply] using hk
    have he_C : (E.subtype e) ∈ C := by
      rw [hCdef, Subgroup.mem_centralizer_iff]
      intro h hh
      have happ : (MulAut.conjNormal (H := H) (E.subtype e)) ⟨h, hh⟩ = ⟨h, hh⟩ := by
        rw [hc1]; rfl
      have heq := congrArg Subtype.val happ
      rw [MulAut.conjNormal_apply] at heq
      exact (mul_inv_eq_iff_eq_mul.mp heq).symm
    exact hΩC_le_H (E.subtype e) he_C he_pow
  obtain ⟨cE, hcE⟩ := IsPGroup.iff_card.mp hE.isPGroup
  have hcE3 : 3 ≤ cE := by
    have : Nat.log p (Nat.card ↥E) = cE := by rw [hcE, Nat.log_pow hp.one_lt]
    omega
  have hpE : p ^ 3 ≤ Nat.card ↥E := by rw [hcE]; exact Nat.pow_le_pow_right hp.one_le hcE3
  have hEpK : Nat.card ↥E ≤ p * Nat.card ↥φ.ker := by
    rw [hzbes]; exact Nat.mul_le_mul_right _ hrange_le
  have hp2K : p ^ 2 ≤ Nat.card ↥φ.ker := by
    have hp3 : p ^ 3 = p * p ^ 2 := by ring
    have h3 : p * p ^ 2 ≤ p * Nat.card ↥φ.ker := by rw [← hp3]; exact le_trans hpE hEpK
    exact Nat.le_of_mul_le_mul_left h3 hp.pos
  have hkmap_card : Nat.card ↥(φ.ker.map E.subtype) = Nat.card ↥φ.ker :=
    Subgroup.card_map_of_injective E.subtype_injective
  have hzblg : Nat.card ↥φ.ker ≤ Nat.card ↥H := by
    rw [← hkmap_card]
    exact Nat.card_le_card_of_injective (Subgroup.inclusion hker_map_le)
      (Subgroup.inclusion_injective hker_map_le)
  have hKH : Nat.card ↥φ.ker = Nat.card ↥H := le_antisymm hzblg (le_trans hzsk hp2K)
  have hkmap_eq : φ.ker.map E.subtype = H :=
    Subgroup.eq_of_le_of_card_ge hker_map_le (le_of_eq (hkmap_card.trans hKH).symm)
  have hzsy : H ≤ E := by
    rw [← hkmap_eq]; exact Subgroup.map_subtype_le _
  have hzvm : E ≤ C := by
    intro x hx
    rw [hCdef, Subgroup.mem_centralizer_iff]
    intro h hh
    exact congrArg Subtype.val (hE.comm ⟨h, hzsy hh⟩ ⟨x, hx⟩)
  have hzbal : E ≤ H := by
    intro x hx
    refine hΩC_le_H x (hzvm hx) ?_
    simpa using congrArg (Subgroup.subtype E) (hE.pow_eq_one ⟨x, hx⟩)
  have hcard_le : Nat.card ↥E ≤ Nat.card ↥H :=
    Nat.card_le_card_of_injective (Subgroup.inclusion hzbal)
      (Subgroup.inclusion_injective hzbal)
  rw [hcE] at hcard_le
  have : p ^ cE ≤ p ^ 2 := le_trans hcard_le hzsk
  have : cE ≤ 2 := (Nat.pow_le_pow_iff_right hp.one_lt).mp this
  omega
theorem zlo {R : Type*} [Group R] [Finite R] {p : ℕ} [Fact p.Prime]
    (hp : Odd p) (hpg : IsPGroup p R) (hSCN : ∀ A : Subgroup R, ¬ IsSCN₃ p A) :
    pRank R p ≤ 2 :=
  zgc hp hpg
    fun _ hB hBc => zgr hpg hSCN hB hBc
end Od.BG.Ch1.S04
end
section
open scoped IsMulCommutative
namespace Od.BG.Ch1_Preliminary
open Od.GroupTheory Od.Isaacs.Ch03 Od.Isaacs.Ch04
variable {p : ℕ}
variable {R : Type*} [Group R] {A : Type*} [Group A] {φ : A →* MulAut R}
noncomputable def mulAutToEnd (W : Type*) [Group W] [IsMulCommutative W] (p : ℕ)
    [Module (ZMod p) (Additive W)] :
    MulAut W →* Module.End (ZMod p) (Additive W) where
  toFun φ := ((MulEquiv.toAdditive φ).toLinearEquiv
      (fun c x => ZMod.map_smul (MulEquiv.toAdditive φ).toAddMonoidHom c x)).toLinearMap
  map_one' := by ext x; rfl
  map_mul' φ ψ := by ext x; rfl
end Od.BG.Ch1_Preliminary
end
section
namespace Od.BG.Ch1.S05
open Od.GroupTheory
open Od.Isaacs
open scoped IsMulCommutative commutatorElement
variable {R : Type*} [Group R]
theorem zjq [Finite R] {p : ℕ} [Fact p.Prime]
    (hp : Odd p) (hpg : IsPGroup p R) (h3 : 3 ≤ pRank R p) :
    ∃ A : Subgroup R, IsSCN₃ p A := by
  by_contra hcon
  rw [not_exists] at hcon
  exact absurd (S04.zlo hp hpg hcon) (by omega)
end Od.BG.Ch1.S05
end
section
namespace Od.GroupTheory.RepresentationTheory
section RelativeStep
variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]
variable {G : Type*} [Group G] [Finite G]
private lemma zjy
    (T : Module.End F V) {w : V} (hTw : T w = 0) :
    ∀ n : ℕ, (((1 : Module.End F V) + T) ^ n) w = w := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    have hzzi : ((1 : Module.End F V) + T) w = w := by
      rw [LinearMap.add_apply, Module.End.one_apply, hTw, add_zero]
    rw [hzzi, ih]
private lemma zho
    (T : Module.End F V) {u : V} (hT2u : T (T u) = 0) :
    ∀ n : ℕ, (((1 : Module.End F V) + T) ^ n) u = u + n • T u := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    have hzzj : ((1 : Module.End F V) + T) u = u + T u := by
      rw [LinearMap.add_apply, Module.End.one_apply]
    rw [hzzj, map_add, ih,
        zjy T hT2u k, succ_nsmul]
    abel
omit [Finite G] in
theorem zhu
    (ρ : Representation F G V) [NeZero (Nat.card G : F)]
    {W U : Submodule F V}
    (hzblh : ∀ (g : G) (w : V), w ∈ W → ρ g w = w)
    (hzbhv : ∀ (g : G) (u : V), u ∈ U → ρ g u - u ∈ W) :
    ∀ (g : G) (u : V), u ∈ U → ρ g u = u := by
  intro g u huU
  set T : Module.End F V := (ρ g : Module.End F V) - 1 with hT_def
  have hTu : T u ∈ W := by
    change ρ g u - u ∈ W
    exact hzbhv g u huU
  have hT2u : T (T u) = 0 := by
    have h1 : ρ g (T u) = T u := hzblh g _ hTu
    change ((ρ g : Module.End F V) - 1) (T u) = 0
    rw [LinearMap.sub_apply, Module.End.one_apply, h1, sub_self]
  set m : ℕ := orderOf g with hm_def
  have hzzk : (((1 : Module.End F V) + T) ^ m) u = u + m • T u :=
    zho T hT2u m
  have hzzl : (1 : Module.End F V) + T = (ρ g : Module.End F V) := by
    rw [hT_def]; abel
  have hzbet : (((1 : Module.End F V) + T) ^ m) u = u := by
    rw [hzzl]
    have hpow : (ρ g : Module.End F V) ^ m = ρ (g ^ m) := (map_pow ρ g m).symm
    rw [hpow, hm_def, pow_orderOf_eq_one, map_one, Module.End.one_apply]
  have hzbli : m • T u = 0 := by
    have h_eq : u + m • T u = u := hzzk.symm.trans hzbet
    have := h_eq.trans (add_zero u).symm
    exact add_left_cancel this
  have hm_dvd : m ∣ Nat.card G := orderOf_dvd_natCard g
  have hzzm : (m : F) ≠ 0 := by
    intro h_zero
    apply NeZero.ne (Nat.card G : F)
    obtain ⟨k, hk⟩ := hm_dvd
    rw [hk, Nat.cast_mul, h_zero, zero_mul]
  have hzbcg : (m : F) • T u = 0 := by
    rw [Nat.cast_smul_eq_nsmul]; exact hzbli
  have hzbch : T u = 0 := by
    rcases smul_eq_zero.mp hzbcg with h | h
    · exact absurd h hzzm
    · exact h
  have h_diff : (ρ g : Module.End F V) u - u = 0 := by
    have h1 : T u = (ρ g : Module.End F V) u - u := by
      change ((ρ g : Module.End F V) - 1) u = _
      rw [LinearMap.sub_apply, Module.End.one_apply]
    rw [← h1]; exact hzbch
  exact sub_eq_zero.mp h_diff
omit [Finite G] in
theorem zku
    (ρ : Representation F G V) [NeZero (Nat.card G : F)]
    {n : ℕ} (s : Fin (n + 1) → Submodule F V)
    (h_bot : s 0 = ⊥) (h_top : s (Fin.last n) = ⊤)
    (hzra : ∀ (g : G) (i : Fin n) (v : V),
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
    exact zhu ρ
      (W := s j.castSucc) (U := s j.succ)
      (fun g' w hw => ih g' w hw)
      (fun g' u hu => hzra g' j u hu) g v hv
end RelativeStep
end Od.GroupTheory.RepresentationTheory
end
section
open Module
namespace Od.BG.AppA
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
  obtain ⟨N, hN, -⟩ := Od.Isaacs.Ch02.zcd (⊤ : Subgroup G)
    top_ne_bot
  obtain ⟨r, -, hel⟩ := Od.Isaacs.Ch03.zf hN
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
theorem znl {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [Module.Finite F V] [Nontrivial V] {p : ℕ} [Fact p.Prime] [CharP F p] (T : Module.End F V)
    (h : (T - 1) ^ 2 = 0) : LinearMap.det T = 1 := by
  have hp : p.Prime := Fact.out
  have hT : T ^ p = 1 := by
    have : CharP (Module.End F V) p := IsPGroup.zli
    have h0 : (T - 1) ^ p = 0 := by
      rw [← Nat.sub_add_cancel hp.two_le, pow_add, h, mul_zero]
    rw [sub_pow_char_of_commute p (Commute.one_right _), one_pow, sub_eq_zero] at h0
    exact h0
  have h2 := congrArg LinearMap.det hT
  rw [map_pow, map_one] at h2
  have h3 : (LinearMap.det T - 1) ^ p = 0 := by rw [sub_pow_char, one_pow, h2, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff hp.ne_zero |>.1 h3)
end Od.BG.AppA
end
section
open Subgroup
namespace Od.BG.AppA
theorem zni {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] {p : ℕ}
    [Fact p.Prime] (hO : Od.Isaacs.Ch01.opCore p G = ⊥) (x : G)
    (h : ∀ g : G, IsPGroup p (Subgroup.closure ({x, g * x * g⁻¹} : Set G))) : x = 1 := by
  have hp : p.Prime := Fact.out
  set K : Subgroup G := Od.Isaacs.Ch03.oPiCore ({p} : Set ℕ)ᶜ G with hK
  have hKn : K.Normal := by rw [hK]; infer_instance
  have hCK : centralizer (K : Set G) ≤ K := by
    refine Od.Isaacs.Ch03.zma (({p} : Set ℕ)ᶜ) ?_
    have : {q | q ∉ (({p} : Set ℕ)ᶜ)} = ({p} : Set ℕ) := by ext q; simp
    rw [this, Od.Isaacs.Ch04.zw, hO]
  have hpK : ¬ p ∣ Nat.card K := by
    intro hd
    have := Od.Isaacs.Ch03.oPiCore.isPiGroup (G := G) (({p} : Set ℕ)ᶜ) p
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
end Od.BG.AppA
end
section
namespace Od.BG.AppA
open Representation Module Function LinearMap Submodule
universe uF uG uV
variable {p : ℕ} [Fact p.Prime]
variable {F : Type uF} [Field F] [CharP F p]
variable {V : Type uV} [AddCommGroup V] [Module F V] [Module.Finite F V]
variable {G : Type uG} [Group G]
section DimReduction
theorem zex
    [IsAlgClosed F] [Nontrivial V]
    (ρ : Representation F G V) (_hfaithful : Function.Injective ρ)
    (hirr : ∀ U : Submodule F V,
      (∀ g : G, ∀ v ∈ U, ρ g v ∈ U) → U = ⊥ ∨ U = ⊤)
    (x y : G) (hgen : Subgroup.closure ({x, y} : Set G) = ⊤)
    (hx : ((ρ x : Module.End F V) - 1) ^ 2 = 0) (hxne : ρ x ≠ 1)
    (hy : ((ρ y : Module.End F V) - 1) ^ 2 = 0) (hyne : ρ y ≠ 1) :
    Module.finrank F V = 2 := by
  set Tx : Module.End F V := (ρ x : Module.End F V) - 1 with hzbam
  set Ty : Module.End F V := (ρ y : Module.End F V) - 1 with hzban
  set V_1 : Submodule F V := LinearMap.ker Tx with hzblj
  set V_2 : Submodule F V := LinearMap.ker Ty with hzblk
  set W_1 : Submodule F V := LinearMap.range Tx with hzbll
  set W_2 : Submodule F V := LinearMap.range Ty with hzblm
  have hzsl : W_1 ≤ V_1 := by
    rw [hzbll, hzblj, LinearMap.range_le_ker_iff]
    have : Tx * Tx = 0 := by
      have : Tx ^ 2 = 0 := hx
      simpa [pow_two] using this
    exact this
  have hzsm : W_2 ≤ V_2 := by
    rw [hzblm, hzblk, LinearMap.range_le_ker_iff]
    have : Ty * Ty = 0 := by
      have : Ty ^ 2 = 0 := hy
      simpa [pow_two] using this
    exact this
  have h_rn_x : Module.finrank F W_1 + Module.finrank F V_1 = Module.finrank F V :=
    LinearMap.finrank_range_add_finrank_ker Tx
  have h_rn_y : Module.finrank F W_2 + Module.finrank F V_2 = Module.finrank F V :=
    LinearMap.finrank_range_add_finrank_ker Ty
  have hd_le_2d1 : Module.finrank F V ≤ 2 * Module.finrank F V_1 := by
    have hW1_le := Submodule.finrank_mono hzsl
    omega
  have hd_le_2d2 : Module.finrank F V ≤ 2 * Module.finrank F V_2 := by
    have hW2_le := Submodule.finrank_mono hzsm
    omega
  have hx_triv_V1 : ∀ v ∈ V_1, ρ x v = v := by
    intro v hv
    have h : Tx v = 0 := hv
    have e : Tx v = ρ x v - v := by
      simp [hzbam, LinearMap.sub_apply, Module.End.one_apply]
    rw [e] at h
    exact sub_eq_zero.mp h
  have hy_triv_V2 : ∀ v ∈ V_2, ρ y v = v := by
    intro v hv
    have h : Ty v = 0 := hv
    have e : Ty v = ρ y v - v := by
      simp [hzban, LinearMap.sub_apply, Module.End.one_apply]
    rw [e] at h
    exact sub_eq_zero.mp h
  have hzpp : V_1 ⊓ V_2 = ⊥ := by
    by_contra hne
    have hzbci : ∀ g : G, ∀ v ∈ V_1 ⊓ V_2, ρ g v = v := by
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
      rw [hzbci g v hv]; exact hv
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
  have hzbcj : V_2 ≠ ⊥ := by
    intro h
    have hW2_le : W_2 ≤ ⊥ := hzsm.trans h.le
    have hzbln : W_2 = ⊥ := le_bot_iff.mp hW2_le
    have hzbhw : Ty = 0 := LinearMap.range_eq_bot.mp hzbln
    apply hyne
    have : (ρ y : Module.End F V) - 1 = 0 := hzbhw
    exact sub_eq_zero.mp this
  have hzblo : ∀ v ∈ V_2, ((Ty * Tx : Module.End F V)) v ∈ V_2 := by
    intro v _
    change Ty (Tx v) ∈ V_2
    exact hzsm ⟨Tx v, rfl⟩
  have hV2_fd : FiniteDimensional F V_2 := inferInstance
  have hzbnp : Nontrivial (V_2 : Submodule F V) :=
    Submodule.nontrivial_iff_ne_bot.mpr hzbcj
  let T : V_2 →ₗ[F] V_2 := (Ty * Tx : Module.End F V).restrict hzblo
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
  have hu_2_V1 : Tx v ∈ V_1 := hzsl ⟨v, rfl⟩
  have hT_inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w_sub hw_ker
    have hzuo : (Ty * Tx : Module.End F V) w_sub.val = 0 := by
      have h := congr_arg Subtype.val (hw_ker : T w_sub = 0)
      simpa [T] using h
    have hTyTx : Ty (Tx w_sub.val) = 0 := by
      rw [Module.End.mul_apply] at hzuo; exact hzuo
    have hzblp : Tx w_sub.val ∈ V_2 := hTyTx
    have hzblq : Tx w_sub.val ∈ V_1 := hzsl ⟨w_sub.val, rfl⟩
    have hzbeu : Tx w_sub.val = 0 := by
      have : Tx w_sub.val ∈ V_1 ⊓ V_2 := Submodule.mem_inf.mpr ⟨hzblq, hzblp⟩
      rw [hzpp] at this
      exact (Submodule.mem_bot _).mp this
    have hw_V1 : w_sub.val ∈ V_1 := hzbeu
    have : w_sub.val ∈ V_1 ⊓ V_2 := Submodule.mem_inf.mpr ⟨hw_V1, w_sub.prop⟩
    rw [hzpp] at this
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
    rw [hzpp] at this
    exact hu_1_ne ((Submodule.mem_bot _).mp this)
  have hxv : ρ x v = v + Tx v := by
    have h : Tx v = ρ x v - v := by
      simp [hzbam, LinearMap.sub_apply, Module.End.one_apply]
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
        simp [hzban, LinearMap.sub_apply, Module.End.one_apply]
      rw [e] at hTyTxv; exact hTyTxv
    rw [← h_diff]; abel
  set U : Submodule F V := Submodule.span F {v, Tx v} with hU_def
  have hv_in_U : v ∈ U := Submodule.subset_span (Set.mem_insert _ _)
  have hzsn : Tx v ∈ U := Submodule.subset_span (by simp)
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
  have hzbev : stab = ⊤ := by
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
          exact U.add_mem hv_in_U hzsn
        · rw [hxTxv]; exact hzsn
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
          exact U.add_mem hzsn (U.smul_mem μ hv_in_U)
      | zero => rw [map_zero]; exact U.zero_mem
      | add a b _ _ iha ihb => rw [map_add]; exact U.add_mem iha ihb
      | smul s a _ iha => rw [map_smul]; exact U.smul_mem s iha
  have hzbhx : ∀ g : G, ∀ u ∈ U, ρ g u ∈ U := fun g => by
    have : g ∈ stab := by rw [hzbev]; trivial
    exact this
  have hzbew : U ≠ ⊥ := by
    intro h
    apply hu_1_ne
    have : v ∈ (⊥ : Submodule F V) := h ▸ hv_in_U
    exact (Submodule.mem_bot _).mp this
  have hU_top : U = ⊤ := (hirr U hzbhx).resolve_left hzbew
  have hzbex : LinearIndependent F ![v, Tx v] := by
    rw [LinearIndependent.pair_iff' hu_1_ne]
    intro a heq
    have hav_V2 : a • v ∈ V_2 := V_2.smul_mem a v_sub.prop
    have hzblr : Tx v ∈ V_2 := heq ▸ hav_V2
    have : Tx v ∈ V_1 ⊓ V_2 := Submodule.mem_inf.mpr ⟨hu_2_V1, hzblr⟩
    rw [hzpp] at this
    exact hu_2_ne ((Submodule.mem_bot _).mp this)
  have hzbck : Set.range ![v, Tx v] = ({v, Tx v} : Set V) := by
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
  have hzbey : Submodule.span F (Set.range ![v, Tx v]) = ⊤ := by
    rw [hzbck]; exact hU_top
  let B : Module.Basis (Fin 2) F V := Basis.mk hzbex hzbey.ge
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
  refine no_two_dim hodd (zex ρ hfaithful hirr
      x y hgen hx hxne hy hyne) ρ hfaithful hirr fun g => ?_
  let f : G →* F := LinearMap.det.comp ρ
  have hle : Subgroup.closure ({x, y} : Set G) ≤ f.ker := by
    rw [Subgroup.closure_le]
    rintro z (rfl | rfl)
    · exact znl (p := p) _ hx
    · exact znl (p := p) _ hy
  exact hle (hgen ▸ Subgroup.mem_top g)
end
section PStability
omit [Module.Finite F V] in
lemma zlj
    (ρ : Representation F G V) (x g : G) :
    (ρ (g * x * g⁻¹) : Module.End F V) - 1
      = ρ g * ((ρ x : Module.End F V) - 1) * ρ g⁻¹ := by
  have hgg : (ρ g : Module.End F V) * ρ g⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  rw [map_mul, map_mul, mul_sub, sub_mul, mul_one, hgg]
omit [Module.Finite F V] in
lemma zkh
    (ρ : Representation F G V) (x g : G)
    (hxsq : ((ρ x : Module.End F V) - 1) ^ 2 = 0) :
    ((ρ (g * x * g⁻¹) : Module.End F V) - 1) ^ 2 = 0 := by
  have hgg' : (ρ g⁻¹ : Module.End F V) * ρ g = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  rw [zlj ρ x g]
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
lemma zlx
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
lemma znb [Finite G]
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
    (hzpv : Od.Isaacs.Ch01.opCore p G = ⊥)
    (hzqe : ¬ IsPStable p G) :
    ¬ Odd (Nat.card G) := by
  intro hodd
  unfold IsPStable at hzqe
  push Not at hzqe
  obtain ⟨F, _, _, _, V, _, _, _, _, ρ, hfaithful, x, hxp, hxsq, hxne⟩ :=
    hzqe
  have hx_ne_one : x ≠ 1 := by
    intro h; apply hxne; rw [h, map_one]
  have hx_not_in_Op : x ∉ Od.Isaacs.Ch01.opCore p G := by
    rw [hzpv]
    intro h
    exact hx_ne_one (Subgroup.mem_bot.mp h)
  have hzbcl : ∃ g : G,
      ¬ IsPGroup p ↥(Subgroup.closure ({x, g * x * g⁻¹} : Set G)) := by
    by_contra h_all
    push Not at h_all
    exact hx_ne_one (zni hzpv x h_all)
  obtain ⟨g, hzta⟩ := hzbcl
  set y : G := g * x * g⁻¹ with hy_def
  have hysq : ((ρ y : Module.End F V) - 1) ^ 2 = 0 :=
    zkh ρ x g hxsq
  have hyne : ρ y ≠ 1 := zlx ρ x g hxne
  have hyp : IsPGroup p (Subgroup.zpowers y) := znb x g hxp
  set H : Subgroup G := Subgroup.closure ({x, y} : Set G) with hH_def
  have hzwu : ¬ IsPGroup p H := hzta
  have hxH : x ∈ H := Subgroup.subset_closure (by simp)
  have hyH : y ∈ H := Subgroup.subset_closure (by simp)
  have hzbez : 2 ∣ Nat.card G := by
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
    have hzbhy : (a 0).toSubmodule = ⊥ := by
      have h_eq : a 0 = ⊥ := h_min.eq_bot
      rw [h_eq]; rfl
    have hzbhz : (a n).toSubmodule = ⊤ := by
      have h_eq : a n = ⊤ := h_max.eq_top
      rw [h_eq]; rfl
    by_cases hzrr : ∀ i : ℕ, i < n → ∀ (h : ↥H) (v : V),
        v ∈ (a (i + 1)).toSubmodule → ρ_H h v - v ∈ (a i).toSubmodule
    ·
      exfalso
      have hzzn : 0 < Nat.card ↥H := Nat.card_pos
      have hzqv : Nat.card ↥H ≠ 0 := hzzn.ne'
      have hzbfa : ¬ ∃ k : ℕ, Nat.card ↥H = p ^ k := by
        intro hc; exact hzwu (IsPGroup.iff_card.mpr hc)
      obtain ⟨r, hr_prime, hr_dvd, hr_ne_p⟩ :
          ∃ r : ℕ, r.Prime ∧ r ∣ Nat.card ↥H ∧ r ≠ p := by
        by_contra h_no
        push Not at h_no
        apply hzbfa
        have hall : ∀ q ∈ (Nat.card ↥H).primeFactorsList, q = p := by
          intro q hq
          rw [Nat.mem_primeFactorsList hzqv] at hq
          exact h_no q hq.1 hq.2
        refine ⟨(Nat.card ↥H).primeFactorsList.length, ?_⟩
        rw [← List.prod_replicate, ← List.eq_replicate_of_mem hall,
          Nat.prod_primeFactorsList hzqv]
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
      have hzbls : Nat.card ↥Q = r := by
        rw [Nat.card_zpowers]; exact hq_order
      have hzboj : NeZero ((Nat.card ↥Q : F)) := by
        constructor
        intro h_zero
        rw [hzbls] at h_zero
        have hp_dvd_r : p ∣ r := by
          rwa [CharP.cast_eq_zero_iff F p r] at h_zero
        have hp_prime : p.Prime := Fact.out
        rcases hr_prime.eq_one_or_self_of_dvd p hp_dvd_r with h1 | h2
        · exact hp_prime.one_lt.ne' h1
        · exact hr_ne_p h2.symm
      have : Finite ↥Q := inferInstance
      have hzbia : ∀ (g : ↥Q) (v : V), ρ_Q g v = v := by
        apply Od.GroupTheory.RepresentationTheory.zku
          ρ_Q (s := fun i : Fin (n + 1) => (a (i : ℕ)).toSubmodule)
        ·
          simpa using hzbhy
        ·
          have hlast : ((Fin.last n : Fin (n + 1)) : ℕ) = n := by simp
          change (a ((Fin.last n : Fin (n + 1)) : ℕ)).toSubmodule = ⊤
          rw [hlast]; exact hzbhz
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
          exact hzrr i.val i.isLt (g_q : ↥H) v hv'
      have hzbib : ρ (q : G) = 1 := by
        ext v
        rw [Module.End.one_apply]
        have hself : q ∈ Subgroup.zpowers q := Subgroup.mem_zpowers q
        have h_app := hzbia ⟨q, hself⟩ v
        change ρ (q : G) v = v at h_app
        exact h_app
      have hq_eq_one : (q : G) = 1 := by
        apply hfaithful
        rw [hzbib, map_one]
      exact hqG_ne_one hq_eq_one
    ·
      push Not at hzrr
      obtain ⟨i, hi_lt_n, q_witness, v_witness, hv_witness, hzso⟩ :=
        hzrr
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
            have hztt : ρ_H (h₁ * h₂) v - v
                = ρ_H h₁ (ρ_H h₂ v - v) + (ρ_H h₁ v - v) := by
              rw [map_mul, Module.End.mul_apply, map_sub]
              abel
            rw [hztt]
            exact (a i).toSubmodule.add_mem
              ((a i).apply_mem_toSubmodule h₁ (hh₂ v hv)) (hh₁ v hv)
          inv_mem' := by
            intro h hh v hv
            change ρ_H h⁻¹ v - v ∈ (a i).toSubmodule
            have hzvg : ρ_H h⁻¹ (-(ρ_H h v - v)) = ρ_H h⁻¹ v - v := by
              rw [map_neg, map_sub]
              have hh_inv : ρ_H h⁻¹ (ρ_H h v) = v := by
                rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
                  Module.End.one_apply]
              rw [hh_inv]; abel
            rw [← hzvg]
            exact (a i).apply_mem_toSubmodule h⁻¹
              ((a i).toSubmodule.neg_mem (hh v hv)) }
      have hzxt : q_witness ∉ N_i := by
        intro h_in
        exact hzso (h_in v_witness hv_witness)
      have hzzo : N_i.Normal := by
        constructor
        intro n hn g v hv
        change ρ_H (g * n * g⁻¹) v - v ∈ (a i).toSubmodule
        have hzblt : ρ_H g (ρ_H g⁻¹ v) = v := by
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
            Module.End.one_apply]
        have hzbfb : ρ_H (g * n * g⁻¹) v - v
            = ρ_H g (ρ_H n (ρ_H g⁻¹ v) - ρ_H g⁻¹ v) := by
          rw [map_sub]
          congr 1
          · rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
          · exact hzblt.symm
        rw [hzbfb]
        have hgv_in : ρ_H g⁻¹ v ∈ (a (i + 1)).toSubmodule :=
          (a (i + 1)).apply_mem_toSubmodule g⁻¹ hv
        have hzblu : ρ_H n (ρ_H g⁻¹ v) - ρ_H g⁻¹ v ∈ (a i).toSubmodule :=
          hn (ρ_H g⁻¹ v) hgv_in
        exact (a i).apply_mem_toSubmodule g hzblu
      let aip1_top : Submodule F V := (a (i + 1)).toSubmodule
      let ai_in_aip1 : Submodule F ↥aip1_top :=
        (a i).toSubmodule.comap aip1_top.subtype
      have hzsp : (a i).toSubmodule < aip1_top := by
        have h_lt : a i < a (i + 1) := (h_cov i hi_lt_n).lt
        change (a i).toSubmodule < (a (i + 1)).toSubmodule
        exact lt_of_le_of_ne h_lt.le
          (fun h_eq => h_lt.ne (Subrepresentation.toSubmodule_injective h_eq))
      have hzsb : ai_in_aip1 ≠ ⊤ := by
        intro h_eq
        apply hzsp.ne
        apply le_antisymm hzsp.le
        intro w hw
        have hw_subt : (⟨w, hw⟩ : ↥aip1_top) ∈ ai_in_aip1 := by rw [h_eq]; trivial
        exact hw_subt
      have hzbjd : Nontrivial (↥aip1_top ⧸ ai_in_aip1) := by
        rw [Submodule.Quotient.nontrivial_iff]
        exact hzsb
      have hzblv : Module.Finite F (↥aip1_top ⧸ ai_in_aip1) :=
        Module.Finite.of_surjective ai_in_aip1.mkQ ai_in_aip1.mkQ_surjective
      have hzbcm : ∀ g : ↥H,
          ai_in_aip1 ≤ ai_in_aip1.comap ((a (i + 1)).toRepresentation g) := by
        intro g w hw
        change ((a (i + 1)).toRepresentation g w).val ∈ (a i).toSubmodule
        change ρ_H g w.val ∈ (a i).toSubmodule
        exact (a i).apply_mem_toSubmodule g hw
      let ρ_quot : Representation F ↥H (↥aip1_top ⧸ ai_in_aip1) :=
        Representation.quotient (a (i + 1)).toRepresentation ai_in_aip1 hzbcm
      have hzbok :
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
      have := hzzo
      let ρ_bar : Representation F (↥H ⧸ N_i) (↥aip1_top ⧸ ai_in_aip1) :=
        Representation.ofQuotient ρ_quot N_i
      have hρ_bar_faithful : Function.Injective ρ_bar := by
        rw [injective_iff_map_eq_one]
        intro hbar
        refine Quotient.inductionOn' hbar (fun h => ?_)
        intro hh_eq
        rw [QuotientGroup.eq_one_iff]
        intro v hv
        have hzzp : ρ_quot h = 1 := by
          apply LinearMap.ext
          intro v_q
          refine Quotient.inductionOn' v_q (fun w => ?_)
          have h_app : ρ_quot h (Submodule.Quotient.mk w) =
              ρ_bar (QuotientGroup.mk h) (Submodule.Quotient.mk w) :=
            (Representation.ofQuotient_coe_apply ρ_quot N_i h _).symm
          have hzblw : (Submodule.Quotient.mk w : ↥aip1_top ⧸ ai_in_aip1) =
              Quotient.mk'' w := rfl
          rw [← hzblw, h_app]
          have hzbfc : (QuotientGroup.mk h : ↥H ⧸ N_i) = Quotient.mk'' h := rfl
          rw [hzbfc, hh_eq]
        have hzvn : ρ_quot h (Submodule.Quotient.mk ⟨v, hv⟩)
            = Submodule.Quotient.mk ⟨v, hv⟩ := by
          rw [hzzp, Module.End.one_apply]
        change Submodule.Quotient.mk ((a (i + 1)).toRepresentation h ⟨v, hv⟩)
            = Submodule.Quotient.mk ⟨v, hv⟩ at hzvn
        rw [Submodule.Quotient.eq] at hzvn
        change ρ_H h v - v ∈ (a i).toSubmodule
        exact hzvn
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
          have hzwg : v ∈ aip1_top := (h_cov i hi_lt_n).le hv
          refine ⟨⟨v, hzwg⟩, ?_, rfl⟩
          change (⟨v, hzwg⟩ : ↥aip1_top) ∈ W
          exact hW_ge hv
        have hσ_le_aip1 : σ ≤ a (i + 1) := by
          intro v hv
          obtain ⟨⟨w, hw_aip1⟩, _, hval_eq⟩ := hv
          rw [← hval_eq]; exact hw_aip1
        have hzblx : a i ⋖ a (i + 1) := h_cov i hi_lt_n
        rcases hzblx.eq_or_eq hai_le_σ hσ_le_aip1 with hσ_eq_ai | hσ_eq_aip1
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
      have hzbcn : Subgroup.closure ({x_subt, y_subt} : Set ↥H) = ⊤ := by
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
      have hzsr : Subgroup.closure ({x_bar, y_bar} : Set (↥H ⧸ N_i)) = ⊤ := by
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
        rw [h_eq, ← MonoidHom.map_closure, hzbcn,
          ← MonoidHom.range_eq_map]
        exact MonoidHom.range_eq_top_of_surjective _
          (QuotientGroup.mk'_surjective N_i)
      have hzwh : ∀ (z_subt : ↥H)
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
        have hzbic : M (Quotient.mk'' w) =
            Submodule.Quotient.mk ((a (i + 1)).toRepresentation z_subt
              ((a (i + 1)).toRepresentation z_subt w - w) -
              ((a (i + 1)).toRepresentation z_subt w - w)) := by
          change M (Submodule.Quotient.mk w) = _
          rw [hM_def, pow_two, Module.End.mul_apply, h_step, h_step]
        rw [hzbic]
        have hzxu : (a (i + 1)).toRepresentation z_subt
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
          have hzbid :
              ρ_H z_subt (ρ_H z_subt w.val - w.val) - (ρ_H z_subt w.val - w.val) = 0 := by
            have h := congr_arg (· w.val) hzsq
            simp only [LinearMap.zero_apply] at h
            rw [pow_two, Module.End.mul_apply,
              LinearMap.sub_apply, LinearMap.sub_apply,
              Module.End.one_apply, Module.End.one_apply] at h
            exact h
          exact hzbid
        rw [hzxu, Submodule.Quotient.mk_zero]
        rfl
      have hx_bar_sq : ((ρ_bar x_bar : Module.End F _) - 1) ^ 2 = 0 := by
        have h_eq : ρ_H x_subt = ρ x := rfl
        exact hzwh x_subt (by rw [h_eq]; exact hxsq)
      have hy_bar_sq : ((ρ_bar y_bar : Module.End F _) - 1) ^ 2 = 0 := by
        have h_eq : ρ_H y_subt = ρ y := rfl
        exact hzwh y_subt (by rw [h_eq]; exact hysq)
      have hzpy : ∀ (z : G) (z_subt : ↥H) (hz_eq : (z_subt : G) = z)
          (hzp : IsPGroup p (Subgroup.zpowers z)),
          (Subgroup.zpowers (QuotientGroup.mk z_subt : ↥H ⧸ N_i)
            = (⊤ : Subgroup (↥H ⧸ N_i))) → False := by
        intro z z_subt hz_eq hzp hzbco
        have hzzq : IsPGroup p (↥H ⧸ N_i) := by
          rw [IsPGroup.iff_card] at hzp
          obtain ⟨n, hn⟩ := hzp
          rw [Nat.card_zpowers] at hn
          have hzxv : orderOf z_subt = orderOf z := by
            have h := orderOf_injective H.subtype Subtype.coe_injective z_subt
            simp only [Subgroup.coe_subtype] at h
            rw [hz_eq] at h
            exact h.symm
          have hzbie : (QuotientGroup.mk z_subt : ↥H ⧸ N_i) ^ (p ^ n) = 1 := by
            have h_pow : z_subt ^ (p ^ n) = 1 := by
              rw [← hzxv] at hn
              rw [← hn, pow_orderOf_eq_one]
            have h_eq : (QuotientGroup.mk z_subt : ↥H ⧸ N_i) ^ (p ^ n)
                = (QuotientGroup.mk (z_subt ^ (p ^ n)) : ↥H ⧸ N_i) := by
              change ((QuotientGroup.mk' N_i) z_subt) ^ (p ^ n) =
                (QuotientGroup.mk' N_i) (z_subt ^ (p ^ n))
              rw [map_pow]
            rw [h_eq, h_pow]; rfl
          have hzxw : orderOf (QuotientGroup.mk z_subt : ↥H ⧸ N_i) ∣ p ^ n :=
            orderOf_dvd_of_pow_eq_one hzbie
          obtain ⟨m, _, hzbif⟩ := (Nat.dvd_prime_pow Fact.out).mp hzxw
          intro g
          have h_g_in : g ∈ Subgroup.zpowers (QuotientGroup.mk z_subt : ↥H ⧸ N_i) := by
            rw [hzbco]; trivial
          obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h_g_in
          refine ⟨m, ?_⟩
          have hzbly : g ^ (p ^ m) = 1 := by
            rw [← hk]
            rw [show ((QuotientGroup.mk z_subt : ↥H ⧸ N_i)^k)^(p^m)
                = ((QuotientGroup.mk z_subt : ↥H ⧸ N_i)^(p^m))^k by group]
            have : (QuotientGroup.mk z_subt : ↥H ⧸ N_i) ^ (p ^ m) = 1 := by
              rw [← hzbif, pow_orderOf_eq_one]
            rw [this, one_zpow]
          exact hzbly
        have hzbnu : Finite (↥H ⧸ N_i) := inferInstance
        have hzup : (⊤ : Submodule F (↥aip1_top ⧸ ai_in_aip1)) ≠ ⊥ := by
          intro h_bot
          obtain ⟨v, hv⟩ := exists_ne (0 : ↥aip1_top ⧸ ai_in_aip1)
          apply hv
          have : v ∈ (⊥ : Submodule F (↥aip1_top ⧸ ai_in_aip1)) := h_bot ▸ Submodule.mem_top
          exact (Submodule.mem_bot _).mp this
        have hzxx : ρ_bar.invariants ≠ ⊥ :=
          hzzq.zmb ρ_bar hzup
        have hzvo : ∀ g : ↥H ⧸ N_i, ∀ v ∈ ρ_bar.invariants,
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
        rcases hρ_bar_irr ρ_bar.invariants hzvo with h_bot | h_top
        · exact hzxx h_bot
        ·
          have h_triv : ∀ g : ↥H ⧸ N_i, ρ_bar g = 1 := by
            intro g
            apply LinearMap.ext
            intro v
            have hv_inv : v ∈ ρ_bar.invariants := by rw [h_top]; exact Submodule.mem_top
            have := (Representation.mem_invariants ρ_bar v).mp hv_inv g
            rw [Module.End.one_apply]
            exact this
          have hzxy : ∀ g : ↥H ⧸ N_i, g = 1 := by
            intro g
            apply hρ_bar_faithful
            rw [h_triv g, map_one]
          have hzvp : (QuotientGroup.mk q_witness : ↥H ⧸ N_i) ≠ 1 := by
            intro h_eq; apply hzxt
            exact (QuotientGroup.eq_one_iff _).mp h_eq
          exact hzvp (hzxy _)
      have hx_bar_ne : ρ_bar x_bar ≠ 1 := by
        intro h_eq
        have hx_bar_one : x_bar = 1 := hρ_bar_faithful (h_eq.trans (map_one ρ_bar).symm)
        have hzbig : Subgroup.zpowers y_bar = (⊤ : Subgroup (↥H ⧸ N_i)) := by
          apply le_antisymm le_top
          rw [← hzsr]
          rw [Subgroup.closure_le]
          intro z hz
          rcases hz with hz | hz
          · subst hz; rw [hx_bar_one]; exact one_mem _
          · subst hz; exact Subgroup.mem_zpowers _
        exact hzpy y y_subt rfl hyp hzbig
      have hy_bar_ne : ρ_bar y_bar ≠ 1 := by
        intro h_eq
        have hy_bar_one : y_bar = 1 := hρ_bar_faithful (h_eq.trans (map_one ρ_bar).symm)
        have hzbih : Subgroup.zpowers x_bar = (⊤ : Subgroup (↥H ⧸ N_i)) := by
          apply le_antisymm le_top
          rw [← hzsr]
          rw [Subgroup.closure_le]
          intro z hz
          rcases hz with hz | hz
          · subst hz; exact Subgroup.mem_zpowers _
          · subst hz; rw [hy_bar_one]; exact one_mem _
        exact hzpy x x_subt rfl hxp hzbih
      have : Finite (↥H ⧸ N_i) := inferInstance
      have hzbfd : ¬ Odd (Nat.card (↥H ⧸ N_i)) :=
        thmA2new _hp_odd ρ_bar hρ_bar_faithful hρ_bar_irr x_bar y_bar hzsr
          hx_bar_sq hx_bar_ne hy_bar_sq hy_bar_ne
      have hzbcp : 2 ∣ Nat.card (↥H ⧸ N_i) := by
        rcases Nat.even_or_odd (Nat.card (↥H ⧸ N_i)) with h_even | h_odd
        · exact h_even.two_dvd
        · exact absurd h_odd hzbfd
      have hzbcq : Nat.card (↥H ⧸ N_i) ∣ Nat.card ↥H := by
        rw [← Subgroup.index_eq_card]
        exact ⟨Nat.card N_i, N_i.index_mul_card.symm⟩
      have hzbfe : Nat.card ↥H ∣ Nat.card G := H.card_subgroup_dvd_card
      exact hzbcp.trans (hzbcq.trans hzbfe)
  exact hodd.not_two_dvd_nat hzbez
end PStability
end Od.BG.AppA
end
section
namespace Subgroup
variable {G : Type*} [Group G]
instance instFiniteSubgroupOfFinite [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
end Subgroup
end
section
namespace Od.BG.AppA
open Representation Module Function LinearMap Submodule
universe uF uG uV
variable {p : ℕ} [Fact p.Prime]
variable {F : Type uF} [Field F] [CharP F p]
variable {V : Type uV} [AddCommGroup V] [Module F V] [Module.Finite F V]
variable {G : Type uG} [Group G]
section PStability
theorem thmA4a [Finite G] [Group.IsSolvable G] (hp_odd : p ≠ 2) (hodd : Odd (Nat.card G))
    (hzpv : Od.Isaacs.Ch01.opCore p G = ⊥) :
    IsPStable p G := by
  by_contra h_not
  exact thmA3 hp_odd hzpv h_not hodd
open scoped commutatorElement in
open Od.GroupTheory Od.Isaacs.Ch03 Od.BG.Ch1.S01 in
omit [Fact (Nat.Prime p)] in
private theorem zhh
    {M : Type*} [Group M] [Finite M]
    {K : Subgroup M} [K.Normal] (_hK : IsPGroup p K)
    {D : Subgroup M} (hcop : (Nat.card ↥D).Coprime (Nat.card ↥K))
    (hsolv : Group.IsSolvable ↥D ∨ Group.IsSolvable ↥K)
    (hstab : ∀ i, ⁅chiefSeriesInside K i, D⁆ ≤ chiefSeriesInside K (i + 1)) :
    D ≤ Subgroup.centralizer (K : Set M) := by
  classical
  obtain ⟨N, hN⟩ := zjn K
  set ψ : ↥D →* MulAut ↥K := (MulAut.conjNormal (H := K)).comp D.subtype with hψ
  set s : ℕ → Subgroup ↥K := fun i => (chiefSeriesInside K i).subgroupOf K with hs
  have hψcoe : ∀ (a : ↥D) (g : ↥K), ((ψ a) g : M) = (a : M) * (g : M) * (a : M)⁻¹ := by
    intro a g; rw [hψ]; simp [MulAut.conjNormal_apply]
  have htrivψ : ∀ a : ↥D, ψ a = 1 := by
    refine zjg ψ hcop hsolv s ?_ ?_ (n := N) ?_ ?_ ?_ ?_
    ·
      intro i j hij
      exact Subgroup.comap_mono (zls K hij)
    ·
      simp [hs, zmv, Subgroup.subgroupOf_self]
    ·
      simp [hs, hN, Subgroup.bot_subgroupOf]
    ·
      intro i
      exact (inferInstance : (chiefSeriesInside K i).Normal).subgroupOf K
    ·
      intro i
      rw [zdb]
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
open Od.GroupTheory Od.BG.Ch1.S02 Od.RepresentationTheory in
open scoped commutatorElement IsMulCommutative in
private theorem znm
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
    zju hU0
  set U : Subgroup M := chiefSeriesInside K i with hUdef
  set V : Subgroup M := chiefSeriesInside K (i + 1) with hVdef
  have hVn : V.Normal := hchief.normal_bot
  have hUn : U.Normal := hchief.normal_top
  suffices hAC : A ≤ zb U V from
    zb.zkn hAC
  set W : Subgroup (M ⧸ V) := U.map (QuotientGroup.mk' V) with hWdef
  have hWn : W.Normal := hUn.map _ (QuotientGroup.mk'_surjective V)
  have hMin : Od.Isaacs.Ch02.IsMinimalNormal W := hchief.zla
  have hzwi : W ≠ ⊥ := hMin.2.1
  obtain ⟨q, hq_prime, hElem⟩ :=
    Od.Isaacs.Ch03.zf hMin
  have hq_eq_p : q = p := by
    have hUp : IsPGroup p ↥U := by
      rw [hUdef]; exact hK.to_le (zgy K i)
    have hWp : IsPGroup p ↥W := by
      rw [hWdef]; exact hUp.map (QuotientGroup.mk' V)
    have hElemG : Od.GroupTheory.IsElementaryAbelian q ↥W := hElem
    have : Fact q.Prime := ⟨hq_prime⟩
    have hp_prime : p.Prime := Fact.out
    have : Nontrivial ↥W := (Subgroup.nontrivial_iff_ne_bot W).mpr hzwi
    obtain ⟨x, hx⟩ := exists_ne (1 : ↥W)
    obtain ⟨ka, hka⟩ := IsPGroup.iff_orderOf.mp hElemG.isPGroup x
    obtain ⟨kb, hkb⟩ := IsPGroup.iff_orderOf.mp hWp x
    have hox : orderOf x ≠ 1 := fun h => hx (orderOf_eq_one_iff.mp h)
    have hka0 : ka ≠ 0 := fun h => hox (by rw [hka, h, pow_zero])
    have hqd : q ∣ orderOf x := hka ▸ dvd_pow_self q hka0
    rw [hkb] at hqd
    exact (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp (hq_prime.dvd_of_dvd_pow hqd)
  rw [hq_eq_p] at hElem
  have hElemT : Od.GroupTheory.IsElementaryAbelian p ↥W := hElem
  have hWcomm : IsMulCommutative ↥W :=
    ⟨⟨fun a b => hElemT.comm a b⟩⟩
  have hpsmul : ∀ x : Additive ↥W, (p : ℕ) • x = 0 := by
    intro x
    apply Additive.toMul.injective
    rw [toMul_nsmul, toMul_zero]
    exact hElemT.pow_eq_one x.toMul
  have hWmod : Module (ZMod p) (Additive ↥W) := AddCommGroup.zmodModule hpsmul
  have hWnt : Nontrivial ↥W := (Subgroup.nontrivial_iff_ne_bot W).mpr hzwi
  have : Finite ↥W := inferInstance
  set ρ : Representation (ZMod p) M (Additive ↥W) :=
    (Od.BG.Ch1_Preliminary.mulAutToEnd ↥W p).comp
      ((MulAut.conjNormal (H := W)).comp (QuotientGroup.mk' V)) with hρdef
  have hρ_apply : ∀ (g : M) (x : Additive ↥W),
      ρ g x = Additive.ofMul (MulAut.conjNormal (H := W) (QuotientGroup.mk' V g)
        (Additive.toMul x)) := by
    intro g x; rfl
  have hker : ∀ g : M, ρ g = 1 ↔ g ∈ zb U V := by
    intro g
    rw [zb.mem_iff, Subgroup.mem_centralizer_iff]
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
  set C : Subgroup M := zb U V with hCdef
  have hCn : C.Normal := zb.normal
  have hzbff : C ≤ (ρ : M →* _).ker := fun g hg => (hker g).mpr hg
  set ρbar : Representation (ZMod p) (M ⧸ C) (Additive ↥W) :=
    QuotientGroup.lift C ρ hzbff with hρbardef
  have hρbar_mk : ∀ g : M, ρbar (QuotientGroup.mk' C g) = ρ g := fun g => rfl
  have hρbar_faithful : Function.Injective ρbar := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective C x
    rw [hρbar_mk] at hx
    exact (QuotientGroup.eq_one_iff g).mpr ((hker g).mp hx)
  have hOp : Od.Isaacs.Ch01.opCore p (M ⧸ C) = ⊥ := by
    set Q : Subgroup (M ⧸ C) := Od.Isaacs.Ch01.opCore p (M ⧸ C) with hQdef
    have hQp : IsPGroup p ↥Q := Od.Isaacs.Ch01.ze p (M ⧸ C)
    have hQn : Q.Normal := Od.Isaacs.Ch01.opCore.normal p (M ⧸ C)
    set σ : Representation (ZMod p) ↥Q (Additive ↥W) := ρbar.comp Q.subtype with hσdef
    have hσ_apply : ∀ (q : ↥Q) (z : Additive ↥W), σ q z = ρbar (Q.subtype q) z :=
      fun _ _ => rfl
    have hzbii : (⊤ : Submodule (ZMod p) (Additive ↥W)) ≠ ⊥ := by
      obtain ⟨w, hw⟩ := exists_ne (1 : ↥W)
      rw [Submodule.ne_bot_iff]
      refine ⟨Additive.ofMul w, Submodule.mem_top, fun h => hw ?_⟩
      rwa [← ofMul_one, Equiv.apply_eq_iff_eq] at h
    have hinv_ne : σ.invariants ≠ ⊥ := hQp.zmb σ hzbii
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
    have hzbfg : ∀ w : ↥W, w ∈ Wfix := by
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
        exact (hmem_Wfix _).mp (hzbfg (Additive.toMul z)) ⟨x, hx⟩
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
    have huK : u ∈ K := zgy K i (hUdef ▸ hu)
    have hc1 : ⁅a, u⁆ ∈ ⁅K, A⁆ := by
      rw [Subgroup.commutator_comm]; exact Subgroup.commutator_mem_commutator ha huK
    have hc2 : ⁅a, ⁅a, u⁆⁆ ∈ ⁅⁅K, A⁆, A⁆ := by
      rw [Subgroup.commutator_comm ⁅K, A⁆ A]
      exact Subgroup.commutator_mem_commutator ha hc1
    rw [hKAA] at hc2
    rw [Subgroup.mem_bot.mp hc2, map_one]
  set Kalg := AlgebraicClosure (ZMod p)
  have : CharP Kalg p := inferInstance
  have hρ'_faithful : Function.Injective (zu Kalg ρbar) :=
    zja Kalg ρbar hρbar_faithful
  have hquad' :
      ((zu Kalg ρbar abar :
          Module.End Kalg (TensorProduct (ZMod p) Kalg (Additive ↥W))) - 1) ^ 2 = 0 := by
    have happ : (zu Kalg ρbar abar :
        Module.End Kalg (TensorProduct (ZMod p) Kalg (Additive ↥W)))
        = Module.End.baseChangeHom (ZMod p) Kalg (Additive ↥W) (ρbar abar) := rfl
    rw [happ, show (1 : Module.End Kalg (TensorProduct (ZMod p) Kalg (Additive ↥W)))
          = Module.End.baseChangeHom (ZMod p) Kalg (Additive ↥W) 1 from (map_one _).symm,
        ← map_sub (Module.End.baseChangeHom (ZMod p) Kalg (Additive ↥W)), ← map_pow, hquadZ,
        map_zero]
  have h1 : zu Kalg ρbar abar = 1 :=
    hpstable (zu Kalg ρbar) hρ'_faithful abar habar_p hquad'
  have habar1 : abar = 1 := hρ'_faithful (by rw [h1, map_one])
  exact (QuotientGroup.eq_one_iff a).mp habar1
open Od.GroupTheory in
private theorem stabilityLiftAux
    {M : Type*} [Group M] [Finite M] [Group.IsSolvable M]
    (hp_odd : p ≠ 2) (hodd : Odd (Nat.card M))
    {K : Subgroup M} [K.Normal] (hK : IsPGroup p K)
    {A : Subgroup M} (hA_p : IsPGroup p A)
    (hKAA : ⁅⁅K, A⁆, A⁆ = (⊥ : Subgroup M))
    {C₀ : Subgroup M} [C₀.Normal] (hC₀ : C₀ = Subgroup.centralizer (K : Set M)) :
    A.map (QuotientGroup.mk' C₀) ≤ Od.Isaacs.Ch01.opCore p (M ⧸ C₀) := by
  subst hC₀
  classical
  have hCnorm : (Subgroup.centralizer (K : Set M)).Normal := inferInstance
  set H : Subgroup M :=
    ⨅ i : ℕ, zb (chiefSeriesInside K i) (chiefSeriesInside K (i + 1))
    with hH
  have hzbos : Subgroup.centralizer (K : Set M) ≤ H := by
    rw [hH]
    refine le_iInf (fun i => ?_)
    rw [zb.zgz]
    refine le_trans ?_ (bot_le : (⊥ : Subgroup M) ≤ _)
    rw [Subgroup.commutator_le]
    intro u hu c hc
    have huK : u ∈ K := zgy K i hu
    have hcomm : u * c = c * u := Subgroup.mem_centralizer_iff.mp hc u huK
    rw [Subgroup.mem_bot]
    exact commutatorElement_eq_one_iff_mul_comm.mpr hcomm
  have hzblz : A ≤ H := by
    rw [hH, le_iInf_iff]
    intro i
    rw [zb.zgz]
    exact znm hp_odd hodd hK hA_p hKAA i
  have hHnorm : H.Normal := by
    rw [hH]; exact Subgroup.normal_iInf_normal (fun _ => inferInstance)
  have hzxz :
      IsPGroup p (H.map (QuotientGroup.mk' (Subgroup.centralizer (K : Set M)))) := by
    have hzbma : ∀ i, ⁅chiefSeriesInside K i, H⁆ ≤ chiefSeriesInside K (i + 1) := by
      intro i
      rw [← zb.zgz, hH]
      exact iInf_le _ i
    obtain ⟨D, hD⟩ := Od.Isaacs.Ch03.zos (G := ↥H) {q : ℕ | q ≠ p}
    have hpD : ¬ p ∣ Nat.card ↥D := by
      intro hpdvd
      exact absurd rfl (hD.zmj p
        (Nat.mem_primeFactors.mpr ⟨Fact.out, hpdvd, Nat.card_pos.ne'⟩))
    have hcardD' : Nat.card ↥(D.map H.subtype) = Nat.card ↥D :=
      (Nat.card_congr (D.equivMapOfInjective H.subtype (Subgroup.subtype_injective H)).toEquiv).symm
    have hcop : (Nat.card ↥(D.map H.subtype)).Coprime (Nat.card ↥K) := by
      obtain ⟨j, hjK⟩ := hK.exists_card_eq
      rw [hcardD', hjK]
      exact ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hpD).symm.pow_right j
    have hstabD' : ∀ i,
        ⁅chiefSeriesInside K i, D.map H.subtype⁆ ≤ chiefSeriesInside K (i + 1) :=
      fun i => le_trans (Subgroup.commutator_mono le_rfl (Subgroup.map_subtype_le D)) (hzbma i)
    have hsolvD' : Group.IsSolvable ↥(D.map H.subtype) ∨ Group.IsSolvable ↥K := by
      have := hK.isNilpotent; exact Or.inr inferInstance
    have hD'C : D.map H.subtype ≤ Subgroup.centralizer (K : Set M) :=
      zhh hK hcop hsolvD' hstabD'
    have hDC : D ≤ (Subgroup.centralizer (K : Set M)).subgroupOf H :=
      Subgroup.map_le_iff_le_comap.mp hD'C
    obtain ⟨k, hk⟩ : ∃ k, D.index = p ^ k := by
      refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Subgroup.index_ne_zero_of_finite
        (fun {d} hd hdvd => ?_)⟩
      simpa using hD.zow d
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
  have hzbnv :
      (H.map (QuotientGroup.mk' (Subgroup.centralizer (K : Set M)))).Normal :=
    hHnorm.map _ (QuotientGroup.mk'_surjective _)
  calc A.map (QuotientGroup.mk' (Subgroup.centralizer (K : Set M)))
      ≤ H.map (QuotientGroup.mk' (Subgroup.centralizer (K : Set M))) :=
        Subgroup.map_mono hzblz
    _ ≤ Od.Isaacs.Ch01.opCore p (M ⧸ Subgroup.centralizer (K : Set M)) :=
        Od.Isaacs.Ch01.zbl hzxz
theorem thmA4b [Finite G] (hp_odd : p ≠ 2) (hsolv : Group.IsSolvable G) (hodd : Odd (Nat.card G))
    (P : Sylow p G) {A : Subgroup G} (hA_le : A ≤ (P : Subgroup G))
    (hzqb : (P : Subgroup G) ≤ Subgroup.normalizer (A : Set G)) [IsMulCommutative A] :
    A ≤ Od.Isaacs.Ch03.oPiPrimePiCore ({p} : Set ℕ) G := by
  have : Group.IsSolvable G := hsolv
  set N : Subgroup G := Od.Isaacs.Ch03.oPiCore {q | q ≠ p} G with hN
  set mk := QuotientGroup.mk' N with hmk
  set Abar : Subgroup (G ⧸ N) := A.map mk with hAbar
  set Rbar : Subgroup (G ⧸ N) := Od.Isaacs.Ch01.opCore p (G ⧸ N) with hRbar
  have hset : {p_1 | p_1 ∉ ({p} : Set ℕ)} = {q | q ≠ p} := by ext q; simp
  have hoddBar : Odd (Nat.card (G ⧸ N)) :=
    hodd.of_dvd_nat (Subgroup.card_quotient_dvd_card N)
  have hzbmb : Od.Isaacs.Ch03.oPiCore {q | q ≠ p} (G ⧸ N) = ⊥ :=
    Od.Isaacs.Ch03.zgh {q | q ≠ p}
  have hA_pg : IsPGroup p A := P.2.to_le hA_le
  have hzbij : IsPGroup p Abar := hA_pg.map mk
  set Pbar : Sylow p (G ⧸ N) := P.mapSurjective (QuotientGroup.mk'_surjective N) with hPbar
  have hzbfh : (Pbar : Subgroup (G ⧸ N)) = (P : Subgroup G).map mk :=
    P.coe_mapSurjective (QuotientGroup.mk'_surjective N)
  have hzzr : Rbar ≤ Subgroup.normalizer (Abar : Set (G ⧸ N)) := by
    refine le_trans (Od.Isaacs.Ch01.opCore_le Pbar) ?_
    rw [hzbfh, hAbar]
    exact le_trans (Subgroup.map_mono hzqb) (Subgroup.le_normalizer_map mk)
  have hAA : ⁅A, A⁆ = (⊥ : Subgroup G) := by
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro a ha
    rw [Subgroup.mem_centralizer_iff]
    intro b hb
    exact congrArg Subtype.val (‹IsMulCommutative A›.is_comm.comm ⟨b, hb⟩ ⟨a, ha⟩)
  have hzbfi : ⁅Abar, Abar⁆ = (⊥ : Subgroup (G ⧸ N)) := by
    rw [hAbar, ← Subgroup.map_commutator, hAA, Subgroup.map_bot]
  have hzbfj : ⁅Rbar, Abar⁆ ≤ Abar := by
    rw [Subgroup.commutator_comm]
    exact Od.Isaacs.Ch04.zfu hzzr
  have hKAA : ⁅⁅Rbar, Abar⁆, Abar⁆ = (⊥ : Subgroup (G ⧸ N)) :=
    le_bot_iff.mp (le_trans (Subgroup.commutator_mono hzbfj le_rfl) hzbfi.le)
  have hStab := stabilityLiftAux (M := G ⧸ N) (K := Rbar) (A := Abar)
    hp_odd hoddBar (Od.Isaacs.Ch01.ze p (G ⧸ N)) hzbij hKAA
    (C₀ := Subgroup.centralizer (Rbar : Set (G ⧸ N))) rfl
  have hzbik : Subgroup.centralizer (Rbar : Set (G ⧸ N)) ≤ Rbar := by
    have hHH := Od.BG.Ch1.S01.zek (p := p) (G := G ⧸ N)
      (by rw [hset]; exact hzbmb)
    rwa [Od.Isaacs.Ch04.zw, ← hRbar] at hHH
  have hC₀_pg : IsPGroup p (Subgroup.centralizer (Rbar : Set (G ⧸ N))) :=
    (Od.Isaacs.Ch01.ze p (G ⧸ N)).to_le hzbik
  set C₀ := Subgroup.centralizer (Rbar : Set (G ⧸ N)) with hC₀
  have hcomap_pg : IsPGroup p
      ((Od.Isaacs.Ch01.opCore p ((G ⧸ N) ⧸ C₀)).comap (QuotientGroup.mk' C₀)) := by
    refine (Od.Isaacs.Ch01.ze p _).comap_of_ker_isPGroup
      (QuotientGroup.mk' C₀) ?_
    rw [QuotientGroup.ker_mk']
    exact hC₀_pg
  have hcomap_le_R : (Od.Isaacs.Ch01.opCore p ((G ⧸ N) ⧸ C₀)).comap
      (QuotientGroup.mk' C₀) ≤ Rbar :=
    Od.Isaacs.Ch01.zbl hcomap_pg
  have hzbcr : Abar ≤ Rbar :=
    le_trans (Subgroup.map_le_iff_le_comap.mp hStab) hcomap_le_R
  change A ≤ Subgroup.comap mk (Od.Isaacs.Ch03.oPiCore ({p} : Set ℕ) (G ⧸ N))
  rw [← Subgroup.map_le_iff_le_comap, Od.Isaacs.Ch04.zw]
  exact hzbcr
open scoped commutatorElement in
theorem zoe [Finite G] (hp_odd : p ≠ 2) (hsolv : Group.IsSolvable G) (hodd : Odd
    (Nat.card G))
    {P : Subgroup G} [P.Normal] (hP : IsPGroup p P)
    {X : Subgroup G}
    (hX : X ≤ ⨆ A ∈ {A : Subgroup G | IsMulCommutative ↥A ∧ IsPGroup p ↥A ∧
        P ≤ Subgroup.normalizer (A : Set G)}, A) :
    X.map (QuotientGroup.mk' (Subgroup.centralizer (P : Set G)))
      ≤ Od.Isaacs.Ch01.opCore p (G ⧸ Subgroup.centralizer (P : Set G)) := by
  have : Group.IsSolvable G := hsolv
  refine le_trans (Subgroup.map_mono hX) ?_
  rw [Subgroup.map_iSup]
  refine iSup_le fun A => ?_
  rw [Subgroup.map_iSup]
  refine iSup_le fun hA => ?_
  obtain ⟨hAcomm, hA_pg, hzqb⟩ := hA
  have hPAA : ⁅⁅P, A⁆, A⁆ = (⊥ : Subgroup G) := by
    have hPA_le : ⁅P, A⁆ ≤ A := by
      rw [Subgroup.commutator_comm]
      exact Od.Isaacs.Ch04.zfu hzqb
    have hAA : ⁅A, A⁆ = (⊥ : Subgroup G) := by
      rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro a ha
      rw [Subgroup.mem_centralizer_iff]
      intro b hb
      exact congrArg Subtype.val (hAcomm.is_comm.comm ⟨b, hb⟩ ⟨a, ha⟩)
    exact le_bot_iff.mp (le_trans (Subgroup.commutator_mono hPA_le le_rfl) hAA.le)
  exact stabilityLiftAux hp_odd hodd hP hA_pg hPAA rfl
theorem zoy [Finite G] (hp_odd : p ≠ 2) (hsolv : Group.IsSolvable G)
    (hodd : Odd (Nat.card G))
    {P : Subgroup G} [P.Normal] (hP : IsPGroup p P)
    {X : Subgroup G}
    (hX : X ≤ ⨆ A ∈ {A : Subgroup G | IsMulCommutative ↥A ∧ IsPGroup p ↥A ∧
        P ≤ Subgroup.normalizer (A : Set G)}, A)
    (hOp' : Od.Isaacs.Ch03.oPiCore {q | q ≠ p} G = ⊥)
    (hCP : Subgroup.centralizer (P : Set G) ⊓ Od.Isaacs.Ch01.opCore p G ≤ P) :
    X ≤ Od.Isaacs.Ch01.opCore p G := by
  have : Group.IsSolvable G := hsolv
  classical
  set Q : Subgroup G := Od.Isaacs.Ch01.opCore p G with hQ
  set C : Subgroup G := Subgroup.centralizer (P : Set G) with hC
  have hzbmc : P ≤ Q := Od.Isaacs.Ch01.zbl hP
  have hset : {p_1 | p_1 ∉ ({p} : Set ℕ)} = {q | q ≠ p} := by ext q; simp
  have hzbfk : Subgroup.centralizer (Q : Set G) ≤ Q := by
    have hHH := Od.BG.Ch1.S01.zek (p := p) (G := G)
      (by rw [hset]; exact hOp')
    rw [Od.Isaacs.Ch04.zw, ← hQ] at hHH
    exact hHH
  have hstep3 : ∀ u : G, u ∈ C → (orderOf u).Coprime p → u = 1 := by
    intro u huC hu_cop
    set φ : ↥(Subgroup.zpowers u) →* MulAut ↥Q :=
      (MulAut.conjNormal (H := Q)).comp (Subgroup.zpowers u).subtype with hφ
    have hφcoe : ∀ (a : ↥(Subgroup.zpowers u)) (g : ↥Q),
        ((φ a) g : G) = (a : G) * (g : G) * (a : G)⁻¹ := by
      intro a g; rw [hφ]; simp [MulAut.conjNormal_apply]
    have hzss : P.subgroupOf Q ≤ Subgroup.fixedPointsOfMulAut φ := by
      intro g hg
      rw [Subgroup.mem_subgroupOf] at hg
      rw [Subgroup.zh]
      intro a
      refine Subtype.ext ?_
      rw [hφcoe]
      have hcu : Commute (g : G) u := Subgroup.mem_centralizer_iff.mp huC (g : G) hg
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp a.2
      have hcomm_a : Commute (a : G) (g : G) := by
        rw [← hk]; exact (hcu.symm).zpow_left k
      rw [hcomm_a.eq, mul_assoc, mul_inv_cancel, mul_one]
    have hzya : Subgroup.centralizer ((P.subgroupOf Q : Subgroup ↥Q) : Set ↥Q)
        ≤ P.subgroupOf Q := by
      intro g hg
      rw [Subgroup.mem_subgroupOf]
      apply hCP
      rw [Subgroup.mem_inf]
      refine ⟨?_, g.2⟩
      rw [hC, Subgroup.mem_centralizer_iff]
      intro x hxP
      have hxQ : x ∈ Q := hzbmc hxP
      have hx'_mem : (⟨x, hxQ⟩ : ↥Q) ∈ (P.subgroupOf Q : Subgroup ↥Q) := by
        rw [Subgroup.mem_subgroupOf]; exact hxP
      have h := Subgroup.mem_centralizer_iff.mp hg ⟨x, hxQ⟩ hx'_mem
      have h2 := congrArg Subtype.val h
      simpa using h2
    have hCC : Subgroup.centralizer (Subgroup.fixedPointsOfMulAut φ : Set ↥Q)
        ≤ Subgroup.fixedPointsOfMulAut φ :=
      calc Subgroup.centralizer (Subgroup.fixedPointsOfMulAut φ : Set ↥Q)
          ≤ Subgroup.centralizer ((P.subgroupOf Q : Subgroup ↥Q) : Set ↥Q) :=
            Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr hzss)
        _ ≤ P.subgroupOf Q := hzya
        _ ≤ Subgroup.fixedPointsOfMulAut φ := hzss
    have : Group.IsNilpotent ↥Q := (Od.Isaacs.Ch01.ze p G).isNilpotent
    have hcop : Nat.Coprime (Nat.card ↥(Subgroup.zpowers u)) (Nat.card ↥Q) := by
      obtain ⟨n, hn⟩ := (Od.Isaacs.Ch01.ze p G).exists_card_eq
      rw [Nat.card_zpowers, hQ, hn]
      exact hu_cop.pow_right n
    have htrivφ := Od.BG.Ch1.S01.zbo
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
    have huQ : u ∈ Q := hzbfk hu_cent_Q
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp (Od.Isaacs.Ch01.ze p G))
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
  have hPart1 := zoe hp_odd hsolv hodd hP hX
  have hcomap_pg : IsPGroup p
      ((Od.Isaacs.Ch01.opCore p (G ⧸ C)).comap (QuotientGroup.mk' C)) := by
    refine (Od.Isaacs.Ch01.ze p _).comap_of_ker_isPGroup
      (QuotientGroup.mk' C) ?_
    rw [QuotientGroup.ker_mk']
    exact hC_pg
  have hcomap_le_Q :
      (Od.Isaacs.Ch01.opCore p (G ⧸ C)).comap (QuotientGroup.mk' C) ≤ Q :=
    Od.Isaacs.Ch01.zbl hcomap_pg
  have hzbil : X ≤ (Od.Isaacs.Ch01.opCore p (G ⧸ C)).comap (QuotientGroup.mk' C) :=
    Subgroup.map_le_iff_le_comap.mp hPart1
  exact le_trans hzbil hcomap_le_Q
end PStability
end Od.BG.AppA
end
section
namespace Od.Isaacs.Ch07
open scoped commutatorElement
open scoped Pointwise
open scoped IsMulCommutative
variable {G : Type*} [Group G]
theorem zhl
    {G : Type*} [Group G] [IsSimpleGroup G]
    {M K : Subgroup G} (hM_max : IsCoatom M)
    (hzpk : K ≠ ⊥) (hKM_le : K ≤ M)
    (hzwv : M ≤ Subgroup.normalizer K) :
    Subgroup.normalizer K = M := by
  rcases hM_max.le_iff.mp hzwv with h | h
  ·
    exfalso
    have hzbfl : K.Normal := by
      refine ⟨fun x hx g => ?_⟩
      have hg_in_N : g ∈ Subgroup.normalizer K := h ▸ Subgroup.mem_top g
      rw [Subgroup.mem_normalizer_iff] at hg_in_N
      exact (hg_in_N x).mp hx
    rcases hzbfl.eq_bot_or_eq_top with hK_bot | hK_top
    · exact hzpk hK_bot
    ·
      have : K ≤ M := hKM_le
      rw [hK_top] at this
      exact hM_max.ne_top (le_antisymm le_top this)
  ·
    exact h
end Od.Isaacs.Ch07
end
section
namespace Od.BG.Ch2.S07
open Od.GroupTheory
open Od.Isaacs
open scoped Pointwise
variable {G : Type*} [Group G]
def primesOf (A : Subgroup G) : Set ℕ := {q | q ∈ (Nat.card ↥A).primeFactors}
def ConjTransitiveOn (K : Subgroup G) (S : Set (Subgroup G)) : Prop :=
  ∀ Q₁ ∈ S, ∀ Q₂ ∈ S, ∃ k ∈ K, MulAut.conj k • Q₁ = Q₂
theorem zgk
    {K H A : Subgroup G} {π : Set ℕ} (hKbot : K = ⊥)
    (htrans : ConjTransitiveOn K (hInvariantStar H A π))
    {Q₁ Q₂ : Subgroup G} (hQ₁ : Q₁ ∈ hInvariantStar H A π)
    (hQ₂ : Q₂ ∈ hInvariantStar H A π) :
    Q₁ = Q₂ := by
  obtain ⟨k, hkK, hkQ⟩ := htrans Q₁ hQ₁ Q₂ hQ₂
  have hk_one : k = 1 := by
    rw [hKbot, Subgroup.mem_bot] at hkK
    exact hkK
  rw [hk_one, map_one, one_smul] at hkQ
  exact hkQ
def scn3Global (p : ℕ) (G : Type*) [Group G] : Set (Subgroup G) :=
  {A | ∃ P : Sylow p G, A ≤ (P : Subgroup G) ∧ IsSCN₃ p (A.subgroupOf (P : Subgroup G))}
end Od.BG.Ch2.S07
end
section
namespace Od.BG.AppB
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
theorem zon (H X : Subgroup G) : lRelIn H X ≤ H :=
  lRelIn_le fun _A _ hAH _ => hAH
theorem zmh (H : Subgroup G) (n : ℕ) : lNIn H n ≤ H := by
  cases n with
  | zero => exact bot_le
  | succ n => exact zon H _
theorem zbe {H : Subgroup G} {X Y : Subgroup G} (h : X ≤ Y) :
    lRelIn H Y ≤ lRelIn H X :=
  lRelIn_le fun _A hcomm hAH hnorm => le_lRelIn hcomm hAH (le_trans h hnorm)
theorem zje {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) (X : Subgroup G) :
    lRelIn H₁ X ≤ lRelIn H₂ X :=
  lRelIn_le fun _A hcomm hAH hnorm => le_lRelIn hcomm (le_trans hAH h) hnorm
theorem zfr (H : Subgroup G) :
    ∀ n, lNIn H (2 * n) ≤ lNIn H (2 * n + 2) ∧ lNIn H (2 * n + 2) ≤ lNIn H (2 * n + 1)
  | 0 => ⟨bot_le, zbe bot_le⟩
  | (n + 1) => by
      rw [show 2 * (n + 1) = 2 * n + 2 from by ring]
      obtain ⟨h1, h2⟩ := zfr H n
      have hodd : lNIn H (2 * n + 2 + 1) ≤ lNIn H (2 * n + 1) := zbe h1
      have hmid : lNIn H (2 * n + 2) ≤ lNIn H (2 * n + 2 + 1) := zbe h2
      exact ⟨zbe hodd, zbe hmid⟩
theorem zlc (H : Subgroup G) : Monotone fun n => lNIn H (2 * n) :=
  monotone_nat_of_le_succ fun n => by
    show lNIn H (2 * n) ≤ lNIn H (2 * (n + 1))
    rw [show 2 * (n + 1) = 2 * n + 2 from by ring]
    exact (zfr H n).1
theorem zly (H : Subgroup G) : Antitone fun n => lNIn H (2 * n + 1) :=
  antitone_nat_of_succ_le fun n => by
    show lNIn H (2 * (n + 1) + 1) ≤ lNIn H (2 * n + 1)
    rw [show 2 * (n + 1) + 1 = 2 * n + 2 + 1 from by ring]
    exact zbe (zfr H n).1
theorem zjf (H : Subgroup G) (m n : ℕ) :
    lNIn H (2 * m) ≤ lNIn H (2 * n + 1) := by
  have e1 : lNIn H (2 * m) ≤ lNIn H (2 * max m n) := zlc H (le_max_left m n)
  have e3 : lNIn H (2 * max m n + 1) ≤ lNIn H (2 * n + 1) := zly H (le_max_right m n)
  have e2 : lNIn H (2 * max m n) ≤ lNIn H (2 * max m n + 1) :=
    (zfr H (max m n)).1.trans (zfr H (max m n)).2
  exact e1.trans (e2.trans e3)
theorem zim (H : Subgroup G) : lStarIn H ≤ lOddIn H := by
  change ⨆ m, lNIn H (2 * m) ≤ ⨅ n, lNIn H (2 * n + 1)
  exact iSup_le fun m => le_iInf fun n => zjf H m n
private theorem zlq {f : ℕ → Subgroup G} (hf : Monotone f) {k : ℕ}
    (hk : ∀ m, k ≤ m → f k = f m) : ⨆ n, f n = f k := by
  refine le_antisymm (iSup_le fun n => ?_) (le_iSup f k)
  rcases le_total n k with h | h
  · exact hf h
  · exact (hk n h).ge
private theorem zlu {f : ℕ → Subgroup G} (hf : Antitone f) {k : ℕ}
    (hk : ∀ m, k ≤ m → f k = f m) : ⨅ n, f n = f k := by
  refine le_antisymm (iInf_le f k) (le_iInf fun n => ?_)
  rcases le_total n k with h | h
  · exact hf h
  · exact (hk n h).le
theorem znw [Finite G] (H : Subgroup G) :
    ∃ k, ∀ m, k ≤ m → lNIn H (2 * k) = lNIn H (2 * m) := by
  obtain ⟨k, hk⟩ :=
    WellFoundedGT.monotone_chain_condition ⟨fun n => lNIn H (2 * n), zlc H⟩
  exact ⟨k, hk⟩
theorem zoa [Finite G] (H : Subgroup G) :
    ∃ k, ∀ m, k ≤ m → lNIn H (2 * k + 1) = lNIn H (2 * m + 1) := by
  obtain ⟨k, hk⟩ := WellFoundedLT.antitone_chain_condition (zly H)
  exact ⟨k, hk⟩
theorem zcj [Finite G] (H : Subgroup G) :
    ∃ k, ∀ j, k ≤ j → lStarIn H = lNIn H (2 * j) := by
  obtain ⟨k, hk⟩ := znw H
  have h0 : lStarIn H = lNIn H (2 * k) := zlq (zlc H) hk
  exact ⟨k, fun j hj => h0.trans (hk j hj)⟩
theorem zbz [Finite G] (H : Subgroup G) :
    ∃ k, ∀ j, k ≤ j → lOddIn H = lNIn H (2 * j + 1) := by
  obtain ⟨k, hk⟩ := zoa H
  have h0 : lOddIn H = lNIn H (2 * k + 1) := zlu (zly H) hk
  exact ⟨k, fun j hj => h0.trans (hk j hj)⟩
theorem zld [Finite G] (H : Subgroup G) : lRelIn H (lStarIn H) = lOddIn H := by
  obtain ⟨k1, h1⟩ := zcj H
  obtain ⟨k2, h2⟩ := zbz H
  rw [h1 (max k1 k2) (le_max_left _ _), h2 (max k1 k2) (le_max_right _ _)]
  exact (lNIn_succ H (2 * max k1 k2)).symm
theorem zoo [Finite G] (H : Subgroup G) : lRelIn H (lOddIn H) = lStarIn H := by
  obtain ⟨k1, h1⟩ := zcj H
  obtain ⟨k2, h2⟩ := zbz H
  set K := max k1 k2 with hK
  rw [h2 K (le_max_right _ _), h1 (K + 1) (le_trans (le_max_left _ _) (Nat.le_succ _)),
    show 2 * (K + 1) = 2 * K + 1 + 1 from by ring]
  exact (lNIn_succ H (2 * K + 1)).symm
theorem lNIn_one (H : Subgroup G) : lNIn H 1 = H := by
  refine le_antisymm (zmh H 1) ?_
  intro x hx
  have hle : Subgroup.zpowers x ≤ lNIn H 1 := by
    rw [lNIn_succ]
    exact le_lRelIn (Subgroup.zpowers_isMulCommutative x) (Subgroup.zpowers_le.mpr hx) bot_le
  exact hle (Subgroup.mem_zpowers x)
theorem zfa (H : Subgroup G) : lOddIn H ≤ H := by
  have h : lOddIn H ≤ lNIn H (2 * 0 + 1) := iInf_le _ 0
  have e : lNIn H (2 * 0 + 1) = H := lNIn_one H
  exact h.trans_eq e
theorem zkb {A H : Subgroup G} (hcomm : IsMulCommutative ↥A) (hAH : A ≤ H)
    (hnorm : H ≤ Subgroup.normalizer (A : Set G)) {i : ℕ} (hi : 0 < i) : A ≤ lNIn H i := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [lNIn_succ]
  exact le_lRelIn hcomm hAH ((zmh H j).trans hnorm)
theorem zmx {A H : Subgroup G} (hcomm : IsMulCommutative ↥A)
    (hnormal : A.Normal) (hAH : A ≤ H) {i : ℕ} (hi : 0 < i) : A ≤ lNIn H i :=
  zkb hcomm hAH
    (le_top.trans_eq (Subgroup.normalizer_eq_top_iff.mpr hnormal).symm) hi
theorem znp [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    {i : ℕ} (hi : 0 < i) :
    Subgroup.centralizer (lNIn (⊤ : Subgroup G) i : Set G) ≤ lNIn (⊤ : Subgroup G) i := by
  obtain ⟨M, hzsf, hzqk, hM_max⟩ :=
    Od.Isaacs.Ch06.zdq (P := G)
  have : M.Normal := hzsf
  have hM_le : M ≤ lNIn (⊤ : Subgroup G) i := zmx hzqk hzsf le_top hi
  have hCent : Subgroup.centralizer (M : Set G) = M :=
    Od.Isaacs.Ch06.zby hG hzqk hM_max
  have hanti : Subgroup.centralizer (lNIn (⊤ : Subgroup G) i : Set G)
      ≤ Subgroup.centralizer (M : Set G) := by
    intro g hg
    rw [Subgroup.mem_centralizer_iff] at hg ⊢
    exact fun h hh => hg h (hM_le hh)
  exact hanti.trans (hCent.le.trans hM_le)
theorem zlr (i : ℕ) :
    Subgroup.center G ≤ Subgroup.centralizer (lNIn (⊤ : Subgroup G) i : Set G) := by
  intro g hg
  rw [Subgroup.mem_centralizer_iff]
  exact fun h _ => Subgroup.mem_center_iff.mp hg h
theorem zol [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    {i : ℕ} (hi : 0 < i) : Subgroup.center G ≤ lNIn (⊤ : Subgroup G) i :=
  (zlr i).trans (znp hG hi)
theorem zny [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    Subgroup.center G ≤ lStarIn (⊤ : Subgroup G) := by
  obtain ⟨k, hk⟩ := zcj (⊤ : Subgroup G)
  rw [hk (k + 1) (Nat.le_succ k)]
  exact zol hG (by omega)
theorem zom [Finite G] {p : ℕ} [Fact p.Prime] [Nontrivial G] (hG : IsPGroup p G) :
    lStarIn (⊤ : Subgroup G) ≠ ⊥ := by
  intro h
  have hc : Subgroup.center G ≤ ⊥ := h ▸ zny hG
  exact hG.bot_lt_center.ne' (le_bot_iff.mp hc)
theorem zor [Finite G] {p : ℕ} [Fact p.Prime] [Nontrivial G] (hG : IsPGroup p G) :
    lOddIn (⊤ : Subgroup G) ≠ ⊥ := fun h =>
  zom hG (le_bot_iff.mp ((zim ⊤).trans h.le))
theorem znn (H : Subgroup G) (m : ℕ) : lNIn H (2 * m) ≤ lOddIn H :=
  le_iInf fun n => zjf H m n
theorem zji {H₁ W W' H₂ : Subgroup G} (hW' : W' ≤ W)
    (hsub : lRelIn H₁ W ≤ H₂) : lRelIn H₁ W ≤ lRelIn H₂ W' := by
  refine lRelIn_le fun A hcomm hAH hnorm => le_lRelIn hcomm ?_ (le_trans hW' hnorm)
  exact le_trans (le_lRelIn hcomm hAH hnorm) hsub
private theorem b2_even_le {H₀ H : Subgroup G} (hH₀H : lOddIn H₀ ≤ H) {n : ℕ}
    (hodd : lNIn H (2 * n + 1) ≤ lNIn H₀ (2 * n + 1)) :
    lNIn H₀ (2 * n + 2) ≤ lNIn H (2 * n + 2) := by
  have hev_le : lNIn H₀ (2 * n + 2) ≤ lOddIn H₀ := by
    have h := znn H₀ (n + 1)
    rwa [show 2 * (n + 1) = 2 * n + 2 from by ring] at h
  exact zji hodd (hev_le.trans hH₀H)
private theorem b2_odd_le {H₀ H : Subgroup G} (hHH₀ : H ≤ H₀) {n : ℕ}
    (hev : lNIn H₀ (2 * n + 2) ≤ lNIn H (2 * n + 2)) :
    lNIn H (2 * n + 3) ≤ lNIn H₀ (2 * n + 3) :=
  (zje hHH₀ (lNIn H (2 * n + 2))).trans (zbe hev)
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
  rw [← zoo H₀]
  exact (zje hHH₀ (lNIn H (2 * n + 1))).trans (zbe hIH)
private theorem b2_odd_ge {H₀ H : Subgroup G} [Finite G] (hH₀H : lOddIn H₀ ≤ H)
    {n : ℕ} (hstar : lNIn H (2 * n + 2) ≤ lStarIn H₀) :
    lOddIn H₀ ≤ lNIn H (2 * n + 3) := by
  rw [← zld H₀]
  exact zji hstar ((zld H₀).le.trans hH₀H)
theorem b2_step2 {H₀ H : Subgroup G} [Finite G] (hHH₀ : H ≤ H₀) (hH₀H : lOddIn H₀ ≤ H) :
    ∀ n, lOddIn H₀ ≤ lNIn H (2 * n + 1)
  | 0 => by
      have e : lNIn H (2 * 0 + 1) = H := lNIn_one H
      rw [e]; exact hH₀H
  | (n + 1) => by
      have hodd := b2_odd_ge hH₀H (b2_star_le hHH₀ (b2_step2 hHH₀ hH₀H n))
      rwa [show 2 * (n + 1) + 1 = 2 * n + 3 from by ring]
theorem zjr {H₀ H : Subgroup G} [Finite G]
    (hHH₀ : H ≤ H₀) (hH₀H : lOddIn H₀ ≤ H) : lOddIn H = lOddIn H₀ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨k, hk⟩ := zbz H
    obtain ⟨k', hk'⟩ := zbz H₀
    rw [hk (max k k') (le_max_left _ _), hk' (max k k') (le_max_right _ _)]
    exact b2_step1 hHH₀ hH₀H (max k k')
  · obtain ⟨k, hk⟩ := zbz H
    rw [hk k (le_refl k)]
    exact b2_step2 hHH₀ hH₀H k
theorem zfc {p : ℕ} [Fact p.Prime] {H : Subgroup G}
    (hH : IsPGroup p ↥H) {P X : Subgroup G} (hPX : P ≤ X) :
    lRelIn H X ≤ ⨆ A ∈ {A : Subgroup G | IsMulCommutative ↥A ∧ IsPGroup p ↥A ∧
        P ≤ Subgroup.normalizer (A : Set G)}, A := by
  refine lRelIn_le fun A hcomm hAH hnorm => ?_
  exact le_iSup₂ (f := fun A _ => A) A ⟨hcomm, hH.to_le hAH, le_trans hPX hnorm⟩
theorem zig {H : Subgroup G} {M' : Subgroup ↥H}
    (hzpo : M'.Normal) :
    H ≤ Subgroup.normalizer ((M'.map H.subtype : Subgroup G) : Set G) := by
  have heq : (M'.map H.subtype).subgroupOf H = M' :=
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective M'
  rw [← Subgroup.normal_subgroupOf_iff_le_normalizer (Subgroup.map_subtype_le M'), heq]
  exact hzpo
theorem zhb {H : Subgroup G} {M' : Subgroup ↥H}
    (hzbim : Subgroup.centralizer (M' : Set ↥H) = M') :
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
  rw [hzbim] at hg_tilde
  have h := Subgroup.apply_coe_mem_map H.subtype M' ⟨⟨g, hg_H⟩, hg_tilde⟩
  simpa [Subgroup.coe_subtype] using h
theorem zil [Finite G] {p : ℕ} [Fact p.Prime] {H : Subgroup G}
    (hH : IsPGroup p ↥H) {i : ℕ} (hi : 0 < i) :
    Subgroup.centralizer (lNIn H i : Set G) ⊓ H ≤ lNIn H i := by
  obtain ⟨M', hzpo, hzyb, hzbmd⟩ :=
    Od.Isaacs.Ch06.zdq (P := ↥H)
  have : M'.Normal := hzpo
  have : IsMulCommutative ↥M' := hzyb
  have hzqk : IsMulCommutative ↥(M'.map H.subtype) := inferInstance
  have hzyc : M'.map H.subtype ≤ lNIn H i :=
    zkb hzqk (Subgroup.map_subtype_le M')
      (zig hzpo) hi
  have hzbin : Subgroup.centralizer (M' : Set ↥H) = M' :=
    Od.Isaacs.Ch06.zby hH hzyb hzbmd
  have hanti : Subgroup.centralizer (lNIn H i : Set G)
      ≤ Subgroup.centralizer ((M'.map H.subtype : Subgroup G) : Set G) :=
    Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr hzyc)
  exact (inf_le_inf_right H hanti).trans
    ((zhb hzbin).trans hzyc)
theorem zlw [Finite G] {p : ℕ} [Fact p.Prime] {H : Subgroup G}
    (hH : IsPGroup p ↥H) : Subgroup.centralizer (lStarIn H : Set G) ⊓ H ≤ lStarIn H := by
  obtain ⟨k, hk⟩ := zcj H
  rw [hk (k + 1) (Nat.le_succ k)]
  exact zil hH (by omega)
theorem zof (φ : G ≃* G) (H X : Subgroup G) :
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
theorem zkt (φ : G ≃* G) {H : Subgroup G} (hH : H.map φ.toMonoidHom = H) :
    ∀ k, (lNIn H k).map φ.toMonoidHom = lNIn H k
  | 0 => by rw [lNIn_zero, Subgroup.map_bot]
  | (k + 1) => by
      rw [lNIn_succ, zof φ H (lNIn H k), hH, zkt φ hH k]
theorem zeb {H : Subgroup G} (hH : H.Characteristic)
    (k : ℕ) : (lNIn H k).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq]
  exact fun φ => zkt φ (Subgroup.characteristic_iff_map_eq.mp hH φ) k
theorem zhe [Finite G] {H : Subgroup G}
    (hH : H.Characteristic) : (lOddIn H).Characteristic := by
  obtain ⟨k, hk⟩ := zbz H
  rw [Subgroup.characteristic_iff_map_eq]
  intro φ
  rw [hk k le_rfl]
  have hchar := zeb hH (2 * k + 1)
  exact Subgroup.characteristic_iff_map_eq.mp hchar φ
end Od.BG.AppB
end
section
namespace Od.BG.AppB
open Od.Isaacs.Ch01 Od.Isaacs.Ch03 Od.BG.AppA
variable {G : Type*} [Group G]
private theorem zoq [Finite G] {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    (hsolv : Group.IsSolvable G) (hodd : Odd (Nat.card G))
    (hOp' : oPiCore {q | q ≠ p} G = ⊥) (S : Sylow p G) :
    ∀ n, lNIn (S : Subgroup G) (2 * n) ≤ lNIn (opCore p G) (2 * n) ∧
      lNIn (opCore p G) (2 * n) ≤ lNIn (opCore p G) (2 * n + 1) ∧
      lNIn (opCore p G) (2 * n + 1) ≤ lNIn (S : Subgroup G) (2 * n + 1) := by
  have hzbao : opCore p G ≤ (S : Subgroup G) := opCore_le S
  have hT_pg : IsPGroup p ↥(opCore p G) := ze p G
  intro n
  induction n with
  | zero =>
      have h1 : lNIn (S : Subgroup G) (2 * 0) = ⊥ := lNIn_zero _
      have h2 : lNIn (opCore p G) (2 * 0) = ⊥ := lNIn_zero _
      have h3 : lNIn (opCore p G) (2 * 0 + 1) = opCore p G := lNIn_one _
      have h4 : lNIn (S : Subgroup G) (2 * 0 + 1) = (S : Subgroup G) := lNIn_one _
      rw [h1, h2, h3, h4]
      exact ⟨le_refl _, bot_le, hzbao⟩
  | succ n ih =>
      obtain ⟨_, _, hTS⟩ := ih
      have hzbot : (lNIn (opCore p G) (2 * n + 1)).Characteristic :=
        zeb (opCore.characteristic p G) (2 * n + 1)
      have hzqs : (lNIn (opCore p G) (2 * n + 1)).Normal := inferInstance
      have hP_pg : IsPGroup p ↥(lNIn (opCore p G) (2 * n + 1)) := hT_pg.to_le (zmh _ _)
      have hX : lNIn (S : Subgroup G) (2 * n + 2) ≤ ⨆ A ∈ {A : Subgroup G | IsMulCommutative ↥A ∧
          IsPGroup p ↥A ∧ lNIn (opCore p G) (2 * n + 1) ≤ Subgroup.normalizer (A : Set G)}, A := by
        rw [show lNIn (S : Subgroup G) (2 * n + 2)
            = lRelIn (S : Subgroup G) (lNIn (S : Subgroup G) (2 * n + 1)) from lNIn_succ _ _]
        exact zfc S.isPGroup' hTS
      have hST2 : lNIn (S : Subgroup G) (2 * n + 2) ≤ opCore p G :=
        zoy hp_odd hsolv hodd hP_pg hX hOp' (zil hT_pg (by omega))
      have e1 : lNIn (S : Subgroup G) (2 * n + 2)
          = lRelIn (S : Subgroup G) (lNIn (S : Subgroup G) (2 * n + 1)) := lNIn_succ _ _
      have e2 : lNIn (opCore p G) (2 * n + 2)
          = lRelIn (opCore p G) (lNIn (opCore p G) (2 * n + 1)) := lNIn_succ _ _
      have ha : lNIn (S : Subgroup G) (2 * n + 2) ≤ lNIn (opCore p G) (2 * n + 2) := by
        rw [e1, e2]; exact zji hTS hST2
      have hb : lNIn (opCore p G) (2 * n + 2) ≤ lNIn (opCore p G) (2 * n + 3) := by
        have h := zjf (opCore p G) (n + 1) (n + 1)
        rwa [show 2 * (n + 1) = 2 * n + 2 from by ring] at h
      have hc : lNIn (opCore p G) (2 * n + 3) ≤ lNIn (S : Subgroup G) (2 * n + 3) := by
        rw [show lNIn (opCore p G) (2 * n + 3)
              = lRelIn (opCore p G) (lNIn (opCore p G) (2 * n + 2)) from lNIn_succ _ _,
          show lNIn (S : Subgroup G) (2 * n + 3)
              = lRelIn (S : Subgroup G) (lNIn (S : Subgroup G) (2 * n + 2)) from lNIn_succ _ _]
        exact (zbe ha).trans (zje hzbao _)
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
  obtain ⟨k1, hk1⟩ := zcj (S : Subgroup G)
  obtain ⟨k2, hk2⟩ := zcj (opCore p G)
  obtain ⟨k3, hk3⟩ := zbz (opCore p G)
  obtain ⟨k4, hk4⟩ := zbz (S : Subgroup G)
  set K := max (max k1 k2) (max k3 k4) with hK
  obtain ⟨hSS, _, hTS⟩ := zoq hp_odd hsolv hodd hOp' S K
  refine ⟨?_, zim (opCore p G), ?_⟩
  · rw [hk1 K (le_trans (le_max_left _ _) (le_max_left _ _)),
      hk2 K (le_trans (le_max_right _ _) (le_max_left _ _))]
    exact hSS
  · rw [hk3 K (le_trans (le_max_left _ _) (le_max_right _ _)),
      hk4 K (le_trans (le_max_right _ _) (le_max_right _ _))]
    exact hTS
def zCenterLOdd (H : Subgroup G) : Subgroup G :=
  (Subgroup.center (lOddIn H : Subgroup G)).map (lOddIn H).subtype
theorem zbx (H : Subgroup G) : zCenterLOdd H ≤ (lOddIn H : Subgroup G) :=
  Subgroup.map_subtype_le _
theorem zz (H : Subgroup G) :
    zCenterLOdd H = Subgroup.centralizer (lOddIn H : Set G) ⊓ (lOddIn H : Subgroup G) := by
  refine le_antisymm (le_inf ?_ (zbx H)) ?_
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
theorem zkv (H : Subgroup G) :
    IsMulCommutative ↥(zCenterLOdd H) := by
  refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
  have hle : zCenterLOdd H ≤ Subgroup.centralizer (lOddIn H : Set G) := by
    rw [zz]; exact inf_le_left
  have ha_cent : (a : G) ∈ Subgroup.centralizer (lOddIn H : Set G) := hle a.2
  have hb_mem : (b : G) ∈ (lOddIn H : Subgroup G) := zbx H b.2
  rw [Subgroup.mem_centralizer_iff] at ha_cent
  exact (ha_cent (b : G) hb_mem).symm
theorem zhf [Finite G] {p : ℕ} [Fact p.Prime]
    (hp_odd : p ≠ 2) (hsolv : Group.IsSolvable G) (hodd : Odd (Nat.card G))
    (hOp' : oPiCore {q | q ≠ p} G = ⊥) (S : Sylow p G) :
    zCenterLOdd (S : Subgroup G) ≤ zCenterLOdd (opCore p G) := by
  obtain ⟨hSS, hST, hTS⟩ := b3_chain hp_odd hsolv hodd hOp' S
  have hzuq : zCenterLOdd (S : Subgroup G)
      ≤ Subgroup.centralizer (lOddIn (S : Subgroup G) : Set G) := by
    rw [zz]; exact inf_le_left
  have hzbme : zCenterLOdd (S : Subgroup G) ≤ (S : Subgroup G) :=
    (zbx (S : Subgroup G)).trans (zfa (S : Subgroup G))
  have hzvq : zCenterLOdd (S : Subgroup G)
      ≤ Subgroup.centralizer (lStarIn (S : Subgroup G) : Set G) :=
    hzuq.trans (Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr (zim _)))
  have hzyd : zCenterLOdd (S : Subgroup G) ≤ lStarIn (S : Subgroup G) :=
    (le_inf hzvq hzbme).trans (zlw S.isPGroup')
  have hzbio : zCenterLOdd (S : Subgroup G) ≤ lOddIn (opCore p G) :=
    (hzyd.trans hSS).trans hST
  have hzbcs : zCenterLOdd (S : Subgroup G)
      ≤ Subgroup.centralizer (lOddIn (opCore p G) : Set G) :=
    hzuq.trans (Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr hTS))
  rw [zz (opCore p G)]
  exact le_inf hzbcs hzbio
theorem zoi (φ : G ≃* G) {H : Subgroup G} (hH : H.map φ.toMonoidHom = H) :
    (lOddIn H).map φ.toMonoidHom = lOddIn H := by
  change (⨅ n, lNIn H (2 * n + 1)).map φ.toMonoidHom = ⨅ n, lNIn H (2 * n + 1)
  rw [Subgroup.map_iInf φ.toMonoidHom φ.injective]
  exact iInf_congr fun n => zkt φ hH (2 * n + 1)
theorem zbq {K : Subgroup G} {g : G} :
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
theorem zjo (H : Subgroup G) :
    Subgroup.normalizer (H : Set G) ≤ Subgroup.normalizer (lOddIn H : Set G) := by
  intro g hg
  exact zbq.mp
    (zoi (MulAut.conj g) (zbq.mpr hg))
theorem zfn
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
private theorem zlb [Finite G] {Q N : Subgroup G} [N.Normal] :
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
noncomputable def zio {p : ℕ} [Fact p.Prime] [Finite G]
    {N : Subgroup G} [N.Normal] (Q : Sylow p G) : Sylow p ↥N :=
  (show IsPGroup p (((Q : Subgroup G) ⊓ N).subgroupOf N) from Q.2.to_inf_left.comap_subtype).toSylow
    (by
      change ¬ p ∣ ((Q : Subgroup G) ⊓ N).relIndex N
      rw [zlb]
      exact fun h => Q.not_dvd_index (h.trans (Subgroup.relIndex_dvd_index_of_le le_sup_left)))
theorem znd {p : ℕ} [Fact p.Prime] [Finite G]
    {N : Subgroup G} [N.Normal] (Q : Sylow p G) :
    ((zio (N := N) Q : Sylow p ↥N) : Subgroup ↥N)
      = ((Q : Subgroup G) ⊓ N).subgroupOf N :=
  rfl
theorem zhq [Finite G] {p : ℕ} [Fact p.Prime]
    (hp_odd : p ≠ 2) (hsolv : Group.IsSolvable G) (hodd : Odd (Nat.card G))
    (hOp' : oPiCore {q | q ≠ p} G = ⊥) (S : Sylow p G) :
    (zCenterLOdd (S : Subgroup G)).Normal := by
  have hzbmf : zCenterLOdd (S : Subgroup G) ≤ zCenterLOdd (opCore p G) :=
    zhf hp_odd hsolv hodd hOp' S
  have hzbop : (lOddIn (opCore p G)).Characteristic :=
    zhe (opCore.characteristic p G)
  have hzbnw : (lOddIn (opCore p G)).Normal := inferInstance
  have hzwf : (zCenterLOdd (opCore p G)).Normal := by
    unfold zCenterLOdd; infer_instance
  set Y := zCenterLOdd (opCore p G) with hY_def
  have hzbnx : (Subgroup.centralizer (Y : Set G)).Normal := inferInstance
  have hzpf :
      ((opCore p (G ⧸ Subgroup.centralizer (Y : Set G))).comap
        (QuotientGroup.mk' (Subgroup.centralizer (Y : Set G)))).Normal := inferInstance
  set C := (opCore p (G ⧸ Subgroup.centralizer (Y : Set G))).comap
    (QuotientGroup.mk' (Subgroup.centralizer (Y : Set G))) with hC_def
  set CapS := C ⊓ (S : Subgroup G) with hzqw
  have hzbap : Y ≤ opCore p G :=
    (zbx (opCore p G)).trans (zfa (opCore p G))
  have hzbmg : Y ≤ (S : Subgroup G) := hzbap.trans (opCore_le S)
  have hY_pg : IsPGroup p ↥Y := (ze p G).to_le hzbap
  have hzvk : IsMulCommutative ↥Y := zkv (opCore p G)
  have hzbfm : (S : Subgroup G) ≤ Subgroup.normalizer (Y : Set G) :=
    le_top.trans_eq (Subgroup.normalizer_eq_top_iff.mpr hzwf).symm
  have hzye : Y ≤ lStarIn (S : Subgroup G) := by
    obtain ⟨k, hk⟩ := zcj (S : Subgroup G)
    have hpos : 0 < 2 * max k 1 := by have := le_max_right k 1; omega
    rw [hk (max k 1) (le_max_left _ _)]
    exact zkb hzvk hzbmg hzbfm hpos
  have hX : lOddIn (S : Subgroup G) ≤ ⨆ A ∈ {A : Subgroup G | IsMulCommutative ↥A ∧
      IsPGroup p ↥A ∧ Y ≤ Subgroup.normalizer (A : Set G)}, A := by
    rw [← zld (S : Subgroup G)]
    exact zfc S.isPGroup' hzye
  have hmap := zoe hp_odd hsolv hodd (P := Y) hY_pg hX
  have hzbmh : lOddIn (S : Subgroup G) ≤ C := Subgroup.map_le_iff_le_comap.mp hmap
  have hLeq : lOddIn CapS = lOddIn (S : Subgroup G) :=
    zjr (H := CapS) (H₀ := (S : Subgroup G))
      (by rw [hzqw]; exact inf_le_right)
      (by rw [hzqw]; exact le_inf hzbmh (zfa _))
  have hN : Subgroup.normalizer (CapS : Set G)
      ≤ Subgroup.normalizer (lOddIn (S : Subgroup G) : Set G) := by
    have h := zjo CapS
    rwa [hLeq] at h
  have : Finite (Sylow p ↥C) := inferInstance
  have hzbip : ((zio (N := C) S : Sylow p ↥C) : Subgroup ↥C).map C.subtype
      = CapS := by
    rw [znd, Subgroup.subgroupOf_map_subtype, hzqw, inf_assoc, inf_idem,
      inf_comm]
  have hFr : Subgroup.normalizer (CapS : Set G) ⊔ C = ⊤ := by
    have h := Sylow.normalizer_sup_eq_top (zio (N := C) S)
    rwa [hzbip] at h
  have hzbfn : C ≤ Subgroup.centralizer (Y : Set G) ⊔ CapS := by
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
    have hsCapS : s ∈ CapS := by rw [hzqw, Subgroup.mem_inf]; exact ⟨hsC, hsS⟩
    have hceq : c = (c * s⁻¹) * s := by group
    rw [hceq]; exact Subgroup.mul_mem_sup hcs hsCapS
  have hCabs : C ≤ Subgroup.centralizer (Y : Set G) ⊔ Subgroup.normalizer (CapS : Set G) :=
    hzbfn.trans (sup_le_sup_left Subgroup.le_normalizer _)
  have hTop : Subgroup.centralizer (Y : Set G) ⊔ Subgroup.normalizer (CapS : Set G) = ⊤ := by
    rw [eq_top_iff, ← hFr]; exact sup_le le_sup_right hCabs
  rw [← Subgroup.normalizer_eq_top_iff, eq_top_iff, ← hTop]
  refine sup_le ?_ ?_
  ·
    exact (Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr hzbmf)).trans
      (Subgroup.centralizer_le_normalizer _)
  ·
    exact hN.trans (zfn
      (K := lOddIn (S : Subgroup G)) (W := Subgroup.center _))
end Od.BG.AppB
end
section
namespace Od.BG.AppB
open Od.Isaacs.Ch01 Od.Isaacs.Ch03
variable {G : Type*} [Group G]
private theorem znk {G' : Type*} [Group G'] (φ : G ≃* G') (H X : Subgroup G) :
    (lRelIn H X).map φ.toMonoidHom ≤ lRelIn (H.map φ.toMonoidHom) (X.map φ.toMonoidHom) := by
  rw [Subgroup.map_le_iff_le_comap]
  refine lRelIn_le fun A hcomm hAH hnorm => ?_
  rw [← Subgroup.map_le_iff_le_comap]
  have := hcomm
  refine le_lRelIn inferInstance (Subgroup.map_mono hAH) ?_
  rw [← Subgroup.map_equiv_normalizer_eq A φ]
  exact Subgroup.map_mono hnorm
theorem zob {G' : Type*} [Group G'] (φ : G ≃* G') (H X : Subgroup G) :
    (lRelIn H X).map φ.toMonoidHom = lRelIn (H.map φ.toMonoidHom) (X.map φ.toMonoidHom) := by
  have hAB : ∀ K : Subgroup G, (K.map φ.toMonoidHom).map φ.symm.toMonoidHom = K := by
    intro K; rw [Subgroup.map_map]; simp
  have hBA : ∀ K : Subgroup G', (K.map φ.symm.toMonoidHom).map φ.toMonoidHom = K := by
    intro K; rw [Subgroup.map_map]; simp
  refine le_antisymm (znk φ H X) ?_
  have h := znk φ.symm (H.map φ.toMonoidHom) (X.map φ.toMonoidHom)
  rw [hAB, hAB] at h
  have h2 := Subgroup.map_mono (f := φ.toMonoidHom) h
  rwa [hBA] at h2
theorem zms {G' : Type*} [Group G'] (φ : G ≃* G') (H : Subgroup G) :
    ∀ k, (lNIn H k).map φ.toMonoidHom = lNIn (H.map φ.toMonoidHom) k
  | 0 => by rw [lNIn_zero, lNIn_zero, Subgroup.map_bot]
  | (k + 1) => by
      rw [lNIn_succ H k, lNIn_succ (H.map φ.toMonoidHom) k,
        zob φ H (lNIn H k), zms φ H k]
theorem znz {G' : Type*} [Group G'] (φ : G ≃* G') (H : Subgroup G) :
    (lOddIn H).map φ.toMonoidHom = lOddIn (H.map φ.toMonoidHom) := by
  change (⨅ n, lNIn H (2 * n + 1)).map φ.toMonoidHom = ⨅ n, lNIn (H.map φ.toMonoidHom) (2 * n + 1)
  rw [Subgroup.map_iInf φ.toMonoidHom φ.injective]
  exact iInf_congr fun n => zms φ H (2 * n + 1)
theorem zne {H : Subgroup G} (X : Subgroup G) (hX : X ≤ H) :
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
theorem zko (H : Subgroup G) :
    ∀ k, lNIn H k = (lNIn (⊤ : Subgroup ↥H) k).map H.subtype
  | 0 => by rw [lNIn_zero, lNIn_zero, Subgroup.map_bot]
  | (k + 1) => by
      have hmm : ((lNIn (⊤ : Subgroup ↥H) k).map H.subtype).subgroupOf H
          = lNIn (⊤ : Subgroup ↥H) k :=
        Subgroup.comap_map_eq_self_of_injective H.subtype_injective _
      rw [lNIn_succ H k, lNIn_succ (⊤ : Subgroup ↥H) k, zko H k,
        zne ((lNIn (⊤ : Subgroup ↥H) k).map H.subtype)
          (Subgroup.map_subtype_le _), hmm]
theorem zjl (H : Subgroup G) :
    lOddIn H = (lOddIn (⊤ : Subgroup ↥H)).map H.subtype := by
  change (⨅ n, lNIn H (2 * n + 1)) = (⨅ n, lNIn (⊤ : Subgroup ↥H) (2 * n + 1)).map H.subtype
  rw [Subgroup.map_iInf H.subtype H.subtype_injective]
  exact iInf_congr fun n => zko H (2 * n + 1)
theorem znr {G' : Type*} [Group G'] (f : G →* G') {H : Subgroup G}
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
      = ((lOddIn (⊤ : Subgroup ↥H)).map H.subtype).map f := by rw [zjl]
    _ = (lOddIn (⊤ : Subgroup ↥H)).map (f.comp H.subtype) := by rw [Subgroup.map_map]
    _ = (lOddIn (⊤ : Subgroup ↥H)).map ((H.map f).subtype.comp e.toMonoidHom) := by rw [hcomp]
    _ = ((lOddIn (⊤ : Subgroup ↥H)).map e.toMonoidHom).map (H.map f).subtype := by
          rw [Subgroup.map_map]
    _ = (lOddIn ((⊤ : Subgroup ↥H).map e.toMonoidHom)).map (H.map f).subtype := by
          rw [znz]
    _ = (lOddIn (⊤ : Subgroup ↥(H.map f))).map (H.map f).subtype := by rw [hetop]
    _ = lOddIn (H.map f) := (zjl (H.map f)).symm
theorem znq {G' : Type*} [Group G'] (f : G →* G') {L : Subgroup G}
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
theorem zt {G' : Type*} [Group G'] (f : G →* G') {H : Subgroup G}
    (hf : Function.Injective (f.comp H.subtype)) :
    (zCenterLOdd H).map f = zCenterLOdd (H.map f) := by
  have hfL : Function.Injective (f.comp (lOddIn H).subtype) := by
    have heq : f.comp (lOddIn H).subtype
        = (f.comp H.subtype).comp (Subgroup.inclusion (zfa H)) := by
      ext x; rfl
    rw [heq]; exact hf.comp (Subgroup.inclusion_injective _)
  rw [zz, zz,
    znq f hfL, znr f hf]
theorem zfh [Finite G] {p : ℕ} [Fact p.Prime]
    (hp_odd : p ≠ 2) (hsolv : Group.IsSolvable G) (hodd : Odd (Nat.card G)) (S : Sylow p G) :
    (zCenterLOdd (S : Subgroup G) ⊔ oPiCore {q | q ≠ p} G).Normal := by
  have : Group.IsSolvable G := hsolv
  set N := oPiCore {q | q ≠ p} G with hN_def
  have hzpa : N.Normal := by rw [hN_def]; infer_instance
  have hSN : (↑S : Subgroup G) ⊓ N = ⊥ := by
    have hpg : IsPGroup p ↥((↑S : Subgroup G) ⊓ N) := S.2.to_inf_left
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hpg
    have hdvd : Nat.card ↥((↑S : Subgroup G) ⊓ N) ∣ Nat.card ↥N := by
      rw [← Nat.card_congr
        (Subgroup.subgroupOfEquivOfLe (inf_le_right : (↑S : Subgroup G) ⊓ N ≤ N)).toEquiv]
      exact Subgroup.card_subgroup_dvd_card _
    have hpN : ¬ p ∣ Nat.card ↥N := fun hd =>
      (Od.Isaacs.Ch03.oPiCore.isPiGroup {q | q ≠ p} p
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
  set Sbar : Sylow p (G ⧸ N) := S.mapSurjective (QuotientGroup.mk'_surjective N) with hzbol
  have hzbfo : (↑Sbar : Subgroup (G ⧸ N)) = (↑S : Subgroup G).map (QuotientGroup.mk' N) := rfl
  have hoddbar : Odd (Nat.card (G ⧸ N)) := by
    obtain ⟨c, hc⟩ := N.index_dvd_card
    rw [hc] at hodd
    exact (Nat.odd_mul.mp hodd).1
  have hZbar : (zCenterLOdd (↑Sbar : Subgroup (G ⧸ N))).Normal :=
    zhq hp_odd inferInstance hoddbar
      (zgh {q | q ≠ p}) Sbar
  have hcov : (zCenterLOdd (↑S : Subgroup G)).map (QuotientGroup.mk' N)
      = zCenterLOdd (↑Sbar : Subgroup (G ⧸ N)) := by
    rw [hzbfo]; exact zt (QuotientGroup.mk' N) hinj
  have hassemble : zCenterLOdd (↑S : Subgroup G) ⊔ N
      = (zCenterLOdd (↑Sbar : Subgroup (G ⧸ N))).comap (QuotientGroup.mk' N) := by
    rw [← hcov, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
  rw [hassemble]
  exact hZbar.comap (QuotientGroup.mk' N)
end Od.BG.AppB
end
section
namespace Od.BG.Ch2.S08
open Od.GroupTheory
open Od.Isaacs
open scoped Pointwise
variable {G : Type*} [Group G]
def fittingInG (M : Subgroup G) : Subgroup G :=
  (Ch01.fitting ↥M).map M.subtype
theorem zbp (M : Subgroup G) : fittingInG M ≤ M :=
  Subgroup.map_subtype_le _
theorem zci [Finite G] {q : ℕ} [Fact q.Prime]
    (M : Subgroup G) :
    opiCoreInG ({q} : Set ℕ) M ≤ fittingInG M := by
  rw [opiCoreInG, fittingInG]
  refine Subgroup.map_mono ?_
  rw [Od.Isaacs.Ch04.zw (G := ↥M) q]
  exact Ch01.zfy ⟨q, Fact.out⟩ ↥M
theorem zfk [Finite G]
    {q : ℕ} [Fact q.Prime] {M Q : Subgroup G}
    (hQM : Q ≤ M) (hQnorm : (Q.subgroupOf M).Normal)
    (hQpi : Subgroup.IsPiSubgroup ({q} : Set ℕ) Q) :
    Q ≤ fittingInG M :=
  (zq hQM hQnorm hQpi).trans
    (zci M)
def cFittingInG (M A0 : Subgroup G) : Subgroup G :=
  Subgroup.centralizer (A0 : Set G) ⊓ fittingInG M
theorem zfb (M : Subgroup G) :
    (fittingInG M).subgroupOf M = Ch01.fitting ↥M := by
  ext x
  rw [Subgroup.mem_subgroupOf, fittingInG, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, hy_eq⟩
    have hyx : y = x := Subtype.ext hy_eq
    rwa [← hyx]
  · intro hx
    exact ⟨x, hx, rfl⟩
theorem zfv [Finite G] {M : Subgroup G}
    [Group.IsSolvable ↥M] {x : G} (hxM : x ∈ M)
    (hxC : x ∈ Subgroup.centralizer (fittingInG M : Set G)) :
    x ∈ fittingInG M := by
  have hxC_M : (⟨x, hxM⟩ : ↥M) ∈
      Subgroup.centralizer ((Ch01.fitting ↥M : Subgroup ↥M) : Set ↥M) := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    apply Subtype.ext
    have hyF : (y : G) ∈ fittingInG M := by
      have hySub : y ∈ (fittingInG M).subgroupOf M := by
        rwa [zfb M]
      exact Subgroup.mem_subgroupOf.mp hySub
    exact Subgroup.mem_centralizer_iff.mp hxC (y : G) hyF
  have hxF_M : (⟨x, hxM⟩ : ↥M) ∈ Ch01.fitting ↥M :=
    Od.GroupTheory.zkf hxC_M
  have hxSub : (⟨x, hxM⟩ : ↥M) ∈ (fittingInG M).subgroupOf M := by
    rwa [zfb M]
  exact Subgroup.mem_subgroupOf.mp hxSub
theorem zea (M : Subgroup G) :
    ((fittingInG M).subgroupOf M).Normal := by
  rw [zfb]
  exact Ch01.fitting.normal ↥M
theorem zfd {M : Subgroup G} {x : G} (hxM : x ∈ M) :
    x ∈ Subgroup.normalizer (fittingInG M : Set G) := by
  have hzbfp : M ≤ Subgroup.normalizer (fittingInG M : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer (zbp M)).mp
      (zea M)
  exact hzbfp hxM
theorem zhd {M : Subgroup G} {x : G} (hxM : x ∈ M) :
    Subgroup.zpowers x ≤ Subgroup.normalizer (fittingInG M : Set G) :=
  Subgroup.zpowers_le.mpr (zfd hxM)
def zo {M : Subgroup G} {x : G} (hxM : x ∈ M) :
    ↥(Subgroup.zpowers x) →* MulAut ↥(fittingInG M) :=
  (fittingInG M).normalizerMonoidHom.comp
    (Subgroup.inclusion (zhd hxM))
theorem zdt {M : Subgroup G} {x : G} (hxM : x ∈ M)
    (a : ↥(Subgroup.zpowers x)) (f : ↥(fittingInG M)) :
    ((zo hxM a) f : G) = (a : G) * (f : G) * (a : G)⁻¹ := by
  rw [zo]
  rfl
theorem zhk {M : Subgroup G} {x : G} (hxM : x ∈ M) :
    Subgroup.fixedPointsOfMulAut (zo hxM) =
      (Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
        (fittingInG M) := by
  ext f
  constructor
  · intro hf
    rw [Subgroup.mem_subgroupOf]
    refine ⟨?_, f.2⟩
    refine Subgroup.mem_centralizer_iff.mpr ?_
    intro y hy
    have hfix := Subgroup.zh.mp hf ⟨y, hy⟩
    have hfixG := congrArg Subtype.val hfix
    rw [zdt] at hfixG
    calc y * (f : G) = (y * (f : G) * y⁻¹) * y := by group
      _ = (f : G) * y := by rw [hfixG]
  · intro hf
    rw [Subgroup.zh]
    intro a
    apply Subtype.ext
    rw [zdt]
    have hfcent : (f : G) ∈ Subgroup.centralizer (Subgroup.zpowers x : Set G) :=
      (Subgroup.mem_subgroupOf.mp hf).1
    have hcomm : (a : G) * (f : G) = (f : G) * (a : G) :=
      Subgroup.mem_centralizer_iff.mp hfcent (a : G) a.2
    calc (a : G) * (f : G) * (a : G)⁻¹ = (f : G) * (a : G) * (a : G)⁻¹ := by rw [hcomm]
      _ = (f : G) := by group
theorem zjc [Finite G] (M : Subgroup G) :
    Group.IsNilpotent ↥(fittingInG M) := by
  rw [fittingInG]
  have : Group.IsNilpotent ↥(Ch01.fitting ↥M) := Ch01.fitting.isNilpotent
  exact Group.nilpotent_of_mulEquiv (Subgroup.equivMapOfInjective (Ch01.fitting ↥M)
    M.subtype M.subtype_injective)
end Od.BG.Ch2.S08
end
section
namespace Od.BG.Ch2.S08
open Od.GroupTheory
open Od.Isaacs
open scoped Pointwise
variable {G : Type*} [Group G]
theorem zfx [Finite G]
    {H : Subgroup G} [Group.IsSolvable ↥H] :
    opiCoreInG (Od.BG.Ch2.S07.primesOf (fittingInG H))ᶜ H = ⊥ := by
  classical
  let σ : Set ℕ := Od.BG.Ch2.S07.primesOf (fittingInG H)
  let N : Subgroup G := opiCoreInG σᶜ H
  suffices N = ⊥ by simpa [N, σ]
  by_contra hzbfq
  have hNH : N ≤ H := by
    dsimp [N]
    exact zlv σᶜ H
  let NH : Subgroup H := N.subgroupOf H
  have hzbny : NH.Normal := by
    dsimp [NH]
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer hNH).mpr (by
      dsimp [N]
      exact zhv σᶜ H)
  have hzbct : NH ≠ ⊥ := by
    intro hbot
    apply hzbfq
    have hmap : NH.map H.subtype = N := by
      dsimp [NH]
      exact Subgroup.map_subgroupOf_eq_of_le hNH
    rw [← hmap, hbot, Subgroup.map_bot]
  have hzbmi : Nontrivial ↥NH :=
    (Subgroup.nontrivial_iff_ne_bot NH).mpr hzbct
  have hzrb : Ch01.fitting ↥NH ≠ ⊥ :=
    Ch01.zdl ↥NH
  let FNH : Subgroup H := (Ch01.fitting ↥NH).map NH.subtype
  have hzrb : FNH ≠ ⊥ := by
    intro hbot
    apply hzrb
    exact (Subgroup.map_eq_bot_iff_of_injective (Ch01.fitting ↥NH)
      NH.subtype_injective).mp hbot
  let B : Subgroup G := FNH.map H.subtype
  have hzbfr : B ≠ ⊥ := by
    intro hbot
    apply hzrb
    exact (Subgroup.map_eq_bot_iff_of_injective FNH H.subtype_injective).mp hbot
  have hztx : FNH ≤ Ch01.fitting ↥H := by
    dsimp [FNH]
    exact Ch01.zjz
  have hzvr : B ≤ fittingInG H := by
    dsimp [B, fittingInG]
    exact Subgroup.map_mono hztx
  have hzbcu : FNH ≤ NH := by
    dsimp [FNH]
    exact Subgroup.map_subtype_le _
  have hzbmj : B ≤ N := by
    dsimp [B]
    calc FNH.map H.subtype
        ≤ NH.map H.subtype := Subgroup.map_mono hzbcu
      _ = N := by
        dsimp [NH]
        exact Subgroup.map_subgroupOf_eq_of_le hNH
  have hzzs : Subgroup.IsPiSubgroup σᶜ N := by
    dsimp [N]
    exact zbk σᶜ H
  have hzzt : Subgroup.IsPiSubgroup σᶜ B := by
    intro r hr
    exact hzzs r
      (Nat.primeFactors_mono (Subgroup.card_dvd_of_le hzbmj) Nat.card_pos.ne' hr)
  have hzyf : Subgroup.IsPiSubgroup σ (fittingInG H) := by
    intro r hr
    simpa [σ, Od.BG.Ch2.S07.primesOf] using hr
  have hB_bot : B = ⊥ :=
    zn hzvr hzyf
      hzzt
  exact hzbfr hB_bot
theorem zdw [Finite G]
    {M : Subgroup G} {x : G} (hxM : x ∈ M)
    (hcop : Nat.Coprime (Nat.card ↥(Subgroup.zpowers x)) (Nat.card ↥(fittingInG M)))
    (hCC :
      Subgroup.centralizer
        ((Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
          (fittingInG M) : Set ↥(fittingInG M))
        ≤ (Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
          (fittingInG M)) :
    ∀ a : ↥(Subgroup.zpowers x), ∀ f : ↥(fittingInG M),
      (zo hxM a) f = f := by
  have : Group.IsNilpotent ↥(fittingInG M) := zjc M
  have hzbfs : Subgroup.centralizer
      (Subgroup.fixedPointsOfMulAut (zo hxM) : Set ↥(fittingInG M))
      ≤ Subgroup.fixedPointsOfMulAut (zo hxM) := by
    rw [zhk hxM]
    exact hCC
  exact Od.BG.Ch1.S01.zbo
    (A := ↥(Subgroup.zpowers x)) (G := ↥(fittingInG M))
    (φ := zo hxM) hcop hzbfs
theorem zel {M : Subgroup G} {x : G}
    (hxM : x ∈ M)
    (htriv : ∀ a : ↥(Subgroup.zpowers x), ∀ f : ↥(fittingInG M),
      (zo hxM a) f = f) :
    x ∈ Subgroup.centralizer (fittingInG M : Set G) := by
  refine Subgroup.mem_centralizer_iff.mpr ?_
  intro y hy
  let a : ↥(Subgroup.zpowers x) := ⟨x, Subgroup.mem_zpowers x⟩
  let f : ↥(fittingInG M) := ⟨y, hy⟩
  have hfix := htriv a f
  have hfixG := congrArg Subtype.val hfix
  rw [zdt] at hfixG
  have hcomm : x * y = y * x := by
    calc x * y = (x * y * x⁻¹) * x := by group
      _ = y * x := by rw [hfixG]
  exact hcomm.symm
theorem zed [Finite G]
    {M : Subgroup G} {x : G} (hxM : x ∈ M)
    (hcop : Nat.Coprime (Nat.card ↥(Subgroup.zpowers x)) (Nat.card ↥(fittingInG M)))
    (hCC :
      Subgroup.centralizer
        ((Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
          (fittingInG M) : Set ↥(fittingInG M))
        ≤ (Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
          (fittingInG M)) :
    x ∈ Subgroup.centralizer (fittingInG M : Set G) :=
  zel hxM
    (zdw hxM hcop hCC)
theorem zgb [Finite G]
    {M : Subgroup G} [Group.IsSolvable ↥M] {x : G} (hxM : x ∈ M)
    (hcop : Nat.Coprime (Nat.card ↥(Subgroup.zpowers x)) (Nat.card ↥(fittingInG M)))
    (hCC :
      Subgroup.centralizer
        ((Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
          (fittingInG M) : Set ↥(fittingInG M))
        ≤ (Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
          (fittingInG M)) :
    x ∈ fittingInG M := by
  exact zfv hxM
    (zed hxM hcop hCC)
theorem zdc [Finite G]
    {M : Subgroup G} {x : G}
    (hxpi : Subgroup.IsPiSubgroup (Od.BG.Ch2.S07.primesOf (fittingInG M))ᶜ
      (Subgroup.zpowers x)) :
    Nat.Coprime (Nat.card ↥(Subgroup.zpowers x)) (Nat.card ↥(fittingInG M)) :=
  (zes
    (π := Od.BG.Ch2.S07.primesOf (fittingInG M)) (H := fittingInG M)
    (K := Subgroup.zpowers x)
    (fun r hr => by simpa [Od.BG.Ch2.S07.primesOf] using hr) hxpi).symm
def centerFittingInG (M : Subgroup G) : Subgroup G :=
  (Subgroup.center ↥(fittingInG M)).map (fittingInG M).subtype
theorem zdh (M : Subgroup G) :
    centerFittingInG M ≤ fittingInG M :=
  Subgroup.map_subtype_le _
theorem zhg (M : Subgroup G) :
    centerFittingInG M ≤ M :=
  (zdh M).trans (zbp M)
theorem zgg (M : Subgroup G) :
    fittingInG M ≤ Subgroup.centralizer (centerFittingInG M : Set G) := by
  intro x hx
  rw [Subgroup.mem_centralizer_iff]
  intro z hz
  obtain ⟨zc, hzc, hzc_eq⟩ := hz
  have hzc_eqG : (zc : G) = z := hzc_eq
  have hcomm :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp hzc ⟨x, hx⟩)
  simpa [hzc_eqG] using hcomm.symm
theorem ziy (M : Subgroup G) :
    IsMulCommutative ↥(centerFittingInG M) := by
  rw [centerFittingInG]
  exact Subgroup.map_isMulCommutative (Subgroup.center ↥(fittingInG M))
    (fittingInG M).subtype
theorem zcv [Finite G]
    {q : ℕ} [Fact q.Prime] {M : Subgroup G}
    (hq : q ∈ (Nat.card ↥(fittingInG M)).primeFactors) :
    q ∈ (Nat.card ↥(centerFittingInG M)).primeFactors := by
  have : Group.IsNilpotent ↥(fittingInG M) := zjc M
  rw [centerFittingInG, Subgroup.card_map_of_injective (fittingInG M).subtype_injective]
  exact Ch01.zhj hq
theorem zir (M : Subgroup G) :
    ((centerFittingInG M).subgroupOf M).Normal := by
  let F : Subgroup G := fittingInG M
  let Z : Subgroup G := centerFittingInG M
  have hZF : Z ≤ F := by
    dsimp [Z]
    exact zdh M
  have hZM : Z ≤ M := by
    dsimp [Z]
    exact zhg M
  have hzwj : M ≤ Subgroup.normalizer (F : Set G) := by
    dsimp [F]
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer (zbp M)).mp
      (zea M)
  have hconj_mem : ∀ m ∈ M, ∀ z ∈ Z, m * z * m⁻¹ ∈ Z := by
    intro m hm z hz
    have hzF : z ∈ F := hZF hz
    have hconjF : m * z * m⁻¹ ∈ F :=
      (Subgroup.mem_normalizer_iff.mp (hzwj hm) z).mp hzF
    obtain ⟨zc, hzc, hzc_eq⟩ := hz
    have hzc_eqG : (zc : G) = z := hzc_eq
    refine ⟨⟨m * z * m⁻¹, hconjF⟩, ?_, rfl⟩
    refine Subgroup.mem_center_iff.mpr ?_
    intro y
    apply Subtype.ext
    have hyF : (y : G) ∈ F := y.2
    have hyPrimeF : m⁻¹ * (y : G) * m ∈ F := by
      have hm_inv : m⁻¹ ∈ M := M.inv_mem hm
      simpa using (Subgroup.mem_normalizer_iff.mp (hzwj hm_inv) (y : G)).mp hyF
    have hcomm :
        (m⁻¹ * (y : G) * m) * z = z * (m⁻¹ * (y : G) * m) := by
      have hcommPrime :
          (m⁻¹ * (y : G) * m) * (zc : G) =
            (zc : G) * (m⁻¹ * (y : G) * m) := by
        simpa using
          congrArg Subtype.val
            (Subgroup.mem_center_iff.mp hzc ⟨m⁻¹ * (y : G) * m, hyPrimeF⟩)
      simpa [hzc_eqG] using hcommPrime
    calc
      (y : G) * (m * z * m⁻¹) = m * ((m⁻¹ * (y : G) * m) * z) * m⁻¹ := by
        group
      _ = m * (z * (m⁻¹ * (y : G) * m)) * m⁻¹ := by rw [hcomm]
      _ = m * z * m⁻¹ * (y : G) := by group
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer hZM]
  intro m hm
  rw [Subgroup.mem_normalizer_iff]
  intro z
  constructor
  · exact hconj_mem m hm z
  · intro hz
    have hback := hconj_mem m⁻¹ (M.inv_mem hm) (m * z * m⁻¹) hz
    have heq : m⁻¹ * (m * z * m⁻¹) * m⁻¹⁻¹ = z := by group
    rwa [heq] at hback
def za (q : ℕ) (M : Subgroup G) : Subgroup G :=
  opiCoreInG ({q} : Set ℕ) (centerFittingInG M)
theorem zbf (q : ℕ) (M : Subgroup G) :
    za q M ≤ centerFittingInG M :=
  zlv ({q} : Set ℕ) (centerFittingInG M)
theorem zeu (q : ℕ) (M : Subgroup G) :
    za q M ≤ M :=
  (zbf q M).trans (zhg M)
theorem zdg (q : ℕ) (M : Subgroup G) :
    ((za q M).subgroupOf M).Normal := by
  have hOM : za q M ≤ M := zeu q M
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer hOM]
  have hMZ : M ≤ Subgroup.normalizer (centerFittingInG M : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer (zhg M)).mp
      (zir M)
  exact zdd ({q} : Set ℕ) hMZ
theorem zdz [Finite G]
    {q : ℕ} [Fact q.Prime] {M : Subgroup G}
    (hq : q ∈ (Nat.card ↥(centerFittingInG M)).primeFactors) :
    za q M ≠ ⊥ := by
  let Z : Subgroup G := centerFittingInG M
  let P : Sylow q ↥Z := default
  let N : Subgroup G := (P : Subgroup ↥Z).map Z.subtype
  have hq_dvd : q ∣ Nat.card ↥Z := (Nat.mem_primeFactors.mp hq).2.1
  have hP_ne : (P : Subgroup ↥Z) ≠ ⊥ := P.ne_bot_of_dvd_card hq_dvd
  have hN_ne : N ≠ ⊥ := by
    intro hN_bot
    exact hP_ne ((Subgroup.map_eq_bot_iff_of_injective (P : Subgroup ↥Z)
      Z.subtype_injective).mp hN_bot)
  have hzbou : IsMulCommutative ↥Z := by
    dsimp [Z]
    exact ziy M
  have hNZ : N ≤ Z := by
    dsimp [N]
    exact Subgroup.map_subtype_le _
  have hNnorm : (N.subgroupOf Z).Normal :=
    Subgroup.normal_of_isMulCommutative (N.subgroupOf Z)
  have hNpi : Subgroup.IsPiSubgroup ({q} : Set ℕ) N := by
    dsimp [N]
    exact zbc (P.isPGroup'.map Z.subtype)
  have hNle : N ≤ za q M := by
    dsimp [za, Z]
    exact zq hNZ hNnorm hNpi
  intro hcore_bot
  apply hN_ne
  exact le_bot_iff.mp (by rw [← hcore_bot]; exact hNle)
theorem zba [Finite G]
    {q : ℕ} [Fact q.Prime] {M : Subgroup G}
    (hq : q ∈ (Nat.card ↥(fittingInG M)).primeFactors) :
    za q M ≠ ⊥ :=
  zdz
    (zcv hq)
def isMaxElemAbelianIn (p : ℕ) (A₀ H : Subgroup G) : Prop :=
  A₀.IsElementaryAbelian p ∧ A₀ ≤ H ∧
    ∀ B : Subgroup G, B.IsElementaryAbelian p → B ≤ H → A₀ ≤ B → B = A₀
theorem zdp [Finite G] (hG : IsMinimalSimpleOdd G)
    {M L : Subgroup G} (hM : M ∈ maximalSubgroups G) (hLM : (L.subgroupOf M).Normal)
    (hLne : L ≠ ⊥) (hLleM : L ≤ M) :
    Subgroup.normalizer (L : Set G) = M := by
  have : IsSimpleGroup G := hG.simple
  have hMco : IsCoatom M := zbn.mp hM
  have hMleN : M ≤ Subgroup.normalizer (L : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hLleM).mp hLM
  have hNne : Subgroup.normalizer (L : Set G) ≠ ⊤ := by
    intro hNtop
    have hzbiq : L.Normal := Subgroup.normalizer_eq_top_iff.mp hNtop
    rcases hzbiq.eq_bot_or_eq_top with hLbot | hLtop
    · exact hLne hLbot
    · have htop_le_M : ⊤ ≤ M := by
        rw [← hLtop]
        exact hLleM
      exact hMco.lt_top.ne (eq_top_iff.mpr htop_le_M)
  have hNleM : Subgroup.normalizer (L : Set G) ≤ M :=
    (isCoatom_iff_ge_of_le.mp hMco).2 _ hNne hMleN
  exact le_antisymm hNleM hMleN
theorem zdk [Finite G]
    (hG : IsMinimalSimpleOdd G) {q : ℕ} [Fact q.Prime]
    {M Q : Subgroup G} (hM : M ∈ maximalSubgroups G)
    (hMQ : M ≤ Subgroup.normalizer (Q : Set G))
    (hQne : Q ≠ ⊥) (hQpi : Subgroup.IsPiSubgroup ({q} : Set ℕ) Q) :
    Q ≤ M := by
  by_contra hzbir
  have hMco : IsCoatom M := zbn.mp hM
  have hMQtop : M ⊔ Q = ⊤ := by
    rcases hMco.le_iff.mp (le_sup_left : M ≤ M ⊔ Q) with htop | hsup_eq
    · exact htop
    · exfalso
      apply hzbir
      rw [← hsup_eq]
      exact le_sup_right
  have hsup_le_NQ : M ⊔ Q ≤ Subgroup.normalizer (Q : Set G) :=
    sup_le hMQ Subgroup.le_normalizer
  have hNQtop : Subgroup.normalizer (Q : Set G) = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hMQtop]
    exact hsup_le_NQ
  have : Q.Normal := Subgroup.normalizer_eq_top_iff.mp hNQtop
  rcases hG.simple.eq_bot_or_eq_top_of_normal Q inferInstance with hQbot | hQtop
  · exact hQne hQbot
  · have hQp : IsPGroup q ↥Q :=
      Od.GroupTheory.zit hQpi
    have hGp : IsPGroup q G :=
      (hQtop ▸ hQp : IsPGroup q ↥(⊤ : Subgroup G)).of_surjective
        (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toMonoidHom
        Subgroup.topEquiv.surjective
    have : Group.IsNilpotent G := hGp.isNilpotent
    exact hG.notSolvable inferInstance
theorem zfm [Finite G]
    (hG : IsMinimalSimpleOdd G) {q : ℕ} {M : Subgroup G}
    (hM : M ∈ maximalSubgroups G) (hO_ne : za q M ≠ ⊥) :
    Subgroup.normalizer (za q M : Set G) = M :=
  zdp hG hM
    (zdg q M) hO_ne (zeu q M)
theorem zep [Finite G]
    (hG : IsMinimalSimpleOdd G) {q : ℕ} {M B : Subgroup G}
    (hM : M ∈ maximalSubgroups G) (hO_ne : za q M ≠ ⊥)
    (hOB : za q M ≤ B) :
    Subgroup.centralizer (B : Set G) ≤ M := by
  have hcent_le_norm :
      Subgroup.centralizer (B : Set G) ≤
        Subgroup.normalizer (za q M : Set G) :=
    (Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr hOB)).trans
      (Subgroup.centralizer_le_normalizer (za q M : Set G))
  simpa [zfm hG hM hO_ne]
    using hcent_le_norm
end Od.BG.Ch2.S08
end
section
namespace Od.BG.Ch2.S08
open Od.GroupTheory
open Od.Isaacs
open scoped Pointwise
variable {G : Type*} [Group G]
theorem zdn [Finite G]
    {q : ℕ} [Fact q.Prime] {H : Subgroup G}
    (hq : q ∈ (Nat.card ↥(fittingInG H)).primeFactors) :
    opiCoreInG ({q} : Set ℕ) H ≠ ⊥ := by
  have hZne : za q H ≠ ⊥ :=
    zba hq
  have hZpi : Subgroup.IsPiSubgroup ({q} : Set ℕ) (za q H) := by
    dsimp [za]
    exact zbk ({q} : Set ℕ) (centerFittingInG H)
  have hZleO : za q H ≤ opiCoreInG ({q} : Set ℕ) H :=
    zq (zeu q H)
      (zdg q H) hZpi
  intro hObot
  apply hZne
  exact le_bot_iff.mp (by
    rw [← hObot]
    exact hZleO)
theorem zco [Finite G] {p : ℕ} [Fact p.Prime]
    {M : Subgroup G} (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
    (hFp : IsPGroup p ↥(fittingInG M)) :
    Od.BG.Ch2.S07.primesOf (fittingInG M) = ({p} : Set ℕ) := by
  have hzst : fittingInG M ≠ ⊥ := by
    intro hbot
    have hcard : Nat.card ↥(fittingInG M) = 1 := Subgroup.card_eq_one.mpr hbot
    rw [hcard, Nat.primeFactors_one] at hp
    exact Finset.notMem_empty p hp
  obtain ⟨n, hn⟩ := hFp.exists_card_eq
  have hn0 : n ≠ 0 := by
    intro hn_zero
    apply hzst
    rw [Subgroup.eq_bot_iff_card, hn, hn_zero, pow_zero]
  ext q
  simp only [Od.BG.Ch2.S07.primesOf, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  rw [hn, Nat.primeFactors_prime_pow hn0 (Fact.out : p.Prime), Finset.mem_singleton]
theorem zk [Finite G]
    {p : ℕ} [Fact p.Prime] {M : Subgroup G} [Group.IsSolvable ↥M]
    (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
    (hFp : IsPGroup p ↥(fittingInG M)) :
    opiCoreInG ({p} : Set ℕ)ᶜ M = ⊥ := by
  have hπ : Od.BG.Ch2.S07.primesOf (fittingInG M) = ({p} : Set ℕ) :=
    zco hp hFp
  have hcore : opiCoreInG (Od.BG.Ch2.S07.primesOf (fittingInG M))ᶜ M = ⊥ :=
    zfx
  simpa [hπ] using hcore
theorem zfj [Finite G]
    {p : ℕ} [Fact p.Prime] {M : Subgroup G}
    (hFp : IsPGroup p ↥(fittingInG M)) :
    fittingInG M = opiCoreInG ({p} : Set ℕ) M := by
  apply le_antisymm
  · have hFpi : Subgroup.IsPiSubgroup ({p} : Set ℕ) (fittingInG M) :=
      Od.GroupTheory.zbc hFp
    exact zq (zbp M)
      (zea M) hFpi
  · exact zci M
theorem zdm
    {X : Type*} [Group X] [Finite X] {p : ℕ} [Fact p.Prime]
    (h : Ch03.oPiCore (({p} : Set ℕ)ᶜ) X = ⊥) :
    Ch03.oPiPrimePiCore ({p} : Set ℕ) X = Ch03.oPiCore ({p} : Set ℕ) X := by
  have key : ∀ (N : Subgroup X) [N.Normal], N = ⊥ →
      Subgroup.comap (QuotientGroup.mk' N) (Ch03.oPiCore ({p} : Set ℕ) (X ⧸ N))
        = Ch03.oPiCore ({p} : Set ℕ) X := by
    intro N _ hN
    subst hN
    rw [show (QuotientGroup.mk' (⊥ : Subgroup X))
        = (QuotientGroup.quotientBot (G := X)).symm.toMonoidHom from rfl]
    rw [Subgroup.comap_equiv_eq_map_symm']
    simp only [MulEquiv.symm_symm]
    exact Ch03.oPiCore.zhy ({p} : Set ℕ) (QuotientGroup.quotientBot (G := X))
  exact key _ h
theorem zct [Finite G]
    {p : ℕ} [Fact p.Prime] {M : Subgroup G} [Group.IsSolvable ↥M]
    (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
    (hFp : IsPGroup p ↥(fittingInG M)) :
    (Ch03.oPiPrimePiCore ({p} : Set ℕ) ↥M).map M.subtype ≤ fittingInG M := by
  have hmap_bot : (Ch03.oPiCore (({p} : Set ℕ)ᶜ) ↥M).map M.subtype = ⊥ := by
    simpa [opiCoreInG] using
      (zk (M := M) hp hFp)
  have hbot : Ch03.oPiCore (({p} : Set ℕ)ᶜ) ↥M = ⊥ :=
    (Subgroup.map_eq_bot_iff_of_injective
      (Ch03.oPiCore (({p} : Set ℕ)ᶜ) ↥M) M.subtype_injective).mp hmap_bot
  have hcollapse :
      Ch03.oPiPrimePiCore ({p} : Set ℕ) ↥M = Ch03.oPiCore ({p} : Set ℕ) ↥M :=
    zdm hbot
  calc
    (Ch03.oPiPrimePiCore ({p} : Set ℕ) ↥M).map M.subtype
        = (Ch03.oPiCore ({p} : Set ℕ) ↥M).map M.subtype := by rw [hcollapse]
    _ = opiCoreInG ({p} : Set ℕ) M := rfl
    _ ≤ fittingInG M := zci M
end Od.BG.Ch2.S08
end
section
namespace Od.BG.Ch2.S08
open Od.GroupTheory
open Od.Isaacs
open scoped Pointwise
variable {G : Type*} [Group G]
theorem zd [Finite G]
    (hG : IsMinimalSimpleOdd G) {M : Subgroup G} (hM : M ∈ maximalSubgroups G)
    {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
    (P : Sylow p ↥M) (hFp : IsPGroup p ↥(fittingInG M))
    {A : Subgroup ↥M} (hAP : A ≤ (P : Subgroup ↥M))
    (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M))) :
    A.map M.subtype ≤ fittingInG M := by
  have hp_dvd_G : p ∣ Nat.card G :=
    (Nat.mem_primeFactors.mp hp).2.1.trans (Subgroup.card_subgroup_dvd_card (fittingInG M))
  have hp_odd_prop : Odd p := hG.odd.of_dvd_nat hp_dvd_G
  have hp_odd : p ≠ 2 := by
    rintro rfl
    rw [Nat.odd_iff] at hp_odd_prop
    omega
  have hsolvM : Group.IsSolvable ↥M := hG.zbd hM
  have hoddM : Odd (Nat.card ↥M) :=
    hG.odd.of_dvd_nat (Subgroup.card_subgroup_dvd_card M)
  have hAcomm : IsMulCommutative A :=
    IsMulCommutative.of_setLike_mul_comm fun a ha b hb =>
      congrArg Subtype.val (isMulCommutative_iff_of_setLike.mp hA.1.isMulCommutative
        (⟨a, hAP ha⟩ : ↥(P : Subgroup ↥M)) (Subgroup.mem_subgroupOf.mpr ha)
        ⟨b, hAP hb⟩ (Subgroup.mem_subgroupOf.mpr hb))
  have hzqb : (P : Subgroup ↥M) ≤ Subgroup.normalizer (A : Set ↥M) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hAP).mp hA.1.isNormal
  have hzbft : A ≤ Ch03.oPiPrimePiCore ({p} : Set ℕ) ↥M :=
    Od.BG.AppA.thmA4b hp_odd hsolvM hoddM P hAP hzqb
  exact (Subgroup.map_mono hzbft).trans
    (zct (M := M) hp hFp)
theorem zff [Finite G]
    (hG : IsMinimalSimpleOdd G) {M K : Subgroup G} (hM : M ∈ maximalSubgroups G)
    {p : ℕ} [Fact p.Prime] (S : Sylow p ↥M)
    (hzpk : K ≠ ⊥) (hzty : K ≤ (S : Subgroup ↥M).map M.subtype)
    (hzsu : M ≤ Subgroup.normalizer (K : Set G))
    (hzrc : Subgroup.normalizer (((S : Subgroup ↥M).map M.subtype : Subgroup G) : Set G) ≤
      Subgroup.normalizer (K : Set G)) :
    ∃ Q : Sylow p G, (Q : Subgroup G) = (S : Subgroup ↥M).map M.subtype := by
  classical
  have : IsSimpleGroup G := hG.simple
  set SH : Subgroup G := (S : Subgroup ↥M).map M.subtype with hzqc
  have hSH_p : IsPGroup p SH := S.isPGroup'.map M.subtype
  obtain ⟨PH, hzqx⟩ := IsPGroup.exists_le_sylow hSH_p
  have hzbmk : K ≤ M := by
    exact hzty.trans (hzqc ▸ Subgroup.map_subtype_le _)
  have hzbis : Subgroup.normalizer K = M :=
    Od.Isaacs.Ch07.zhl
      (zbn.mp hM) hzpk hzbmk hzsu
  have hzzu : IsPGroup p ((PH : Subgroup G).subgroupOf M) :=
    PH.isPGroup'.comap_subtype
  have hzvs : (S : Subgroup ↥M) ≤ (PH : Subgroup G).subgroupOf M := by
    intro s hs
    have : M.subtype s ∈ SH := ⟨s, hs, rfl⟩
    exact hzqx this
  have hS_eq : (PH : Subgroup G).subgroupOf M = (S : Subgroup ↥M) :=
    S.is_maximal' hzzu hzvs
  suffices hSH_eq : SH = (PH : Subgroup G) by
    exact ⟨PH, hSH_eq.symm.trans hzqc⟩
  refine le_antisymm hzqx ?_
  by_contra hzur
  have hzbom : SH < (PH : Subgroup G) := lt_of_le_of_ne hzqx (by
    intro h
    exact hzur (le_of_eq h.symm))
  have : Group.IsNilpotent ↥(PH : Subgroup G) := PH.isPGroup'.isNilpotent
  have hNC : NormalizerCondition ↥(PH : Subgroup G) :=
    Group.normalizerCondition_of_isNilpotent (G := ↥(PH : Subgroup G))
  have hztz : SH.subgroupOf (PH : Subgroup G) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    rw [Subgroup.subgroupOf_eq_top] at htop
    exact hzur htop
  have hlt := hNC (SH.subgroupOf (PH : Subgroup G)) hztz
  obtain ⟨t, ht_norm, ht_not⟩ := SetLike.exists_of_lt hlt
  rw [← Subgroup.subgroupOf_normalizer_eq hzqx, Subgroup.mem_subgroupOf] at ht_norm
  rw [Subgroup.mem_subgroupOf] at ht_not
  set tG : G := (t : G) with htG_def
  have htG_norm_K : tG ∈ Subgroup.normalizer (K : Set G) := hzrc ht_norm
  have htG_in_M : tG ∈ M := hzbis ▸ htG_norm_K
  have htG_in_PH : tG ∈ (PH : Subgroup G) := t.2
  have htM_in_S : (⟨tG, htG_in_M⟩ : ↥M) ∈ (S : Subgroup ↥M) := by
    rw [← hS_eq, Subgroup.mem_subgroupOf]
    exact htG_in_PH
  have htG_in_SH : tG ∈ SH := ⟨⟨tG, htG_in_M⟩, htM_in_S, rfl⟩
  exact ht_not htG_in_SH
theorem zbb [Finite G]
    {p : ℕ} [Fact p.Prime] {M : Subgroup G} (P : Sylow p ↥M)
    (hFp : IsPGroup p ↥(fittingInG M)) :
    fittingInG M ≤ (P : Subgroup ↥M).map M.subtype := by
  rw [zfj (M := M) hFp, opiCoreInG]
  rw [Od.Isaacs.Ch04.zw (G := ↥M) p]
  exact Subgroup.map_mono (Od.Isaacs.Ch01.opCore_le P)
theorem zbv
    {M : Subgroup G} {p : ℕ} [Fact p.Prime]
    (P : Sylow p ↥M) {A : Subgroup ↥M} {B : Subgroup G}
    (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M)))
    (hzbml : B ≤ (P : Subgroup ↥M).map M.subtype)
    (hzqi : B ≤ Subgroup.centralizer (A.map M.subtype : Set G)) :
    B ≤ A.map M.subtype := by
  intro b hb
  obtain ⟨y, hyP, hy_eq⟩ := Subgroup.mem_map.mp (hzbml hb)
  have hy_cent : (⟨y, hyP⟩ : ↥(P : Subgroup ↥M)) ∈
      Subgroup.centralizer ((A.subgroupOf (P : Subgroup ↥M)) : Set ↥(P : Subgroup ↥M)) := by
    rw [Subgroup.mem_centralizer_iff]
    intro z hz
    have hzA : ((z : ↥(P : Subgroup ↥M)) : ↥M) ∈ A :=
      Subgroup.mem_subgroupOf.mp hz
    have hz_map : M.subtype ((z : ↥(P : Subgroup ↥M)) : ↥M) ∈ A.map M.subtype :=
      Subgroup.mem_map.mpr ⟨((z : ↥(P : Subgroup ↥M)) : ↥M), hzA, rfl⟩
    have hb_cent : b ∈ Subgroup.centralizer (A.map M.subtype : Set G) := hzqi hb
    have hcommG :=
      Subgroup.mem_centralizer_iff.mp hb_cent
        (M.subtype ((z : ↥(P : Subgroup ↥M)) : ↥M)) hz_map
    have hcommM : ((z : ↥(P : Subgroup ↥M)) : ↥M) * y =
        y * ((z : ↥(P : Subgroup ↥M)) : ↥M) := by
      apply M.subtype_injective
      simpa [map_mul, hy_eq] using hcommG
    exact Subtype.ext hcommM
  have hyA_sub : (⟨y, hyP⟩ : ↥(P : Subgroup ↥M)) ∈
      A.subgroupOf (P : Subgroup ↥M) :=
    hA.1.centralizer_le hy_cent
  have hyA : y ∈ A := Subgroup.mem_subgroupOf.mp hyA_sub
  exact Subgroup.mem_map.mpr ⟨y, hyA, hy_eq⟩
theorem zdo [Finite G]
    (hG : IsMinimalSimpleOdd G) {M : Subgroup G} (hM : M ∈ maximalSubgroups G)
    {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
    (P : Sylow p ↥M) (hFp : IsPGroup p ↥(fittingInG M))
    {A : Subgroup ↥M} (hAP : A ≤ (P : Subgroup ↥M))
    (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M))) :
    za p M ≤ A.map M.subtype := by
  apply zbv P hA
  · exact ((zbf p M).trans
        (zdh M)).trans
      (zbb P hFp)
  · intro z hz
    rw [Subgroup.mem_centralizer_iff]
    intro a ha
    have hAF : A.map M.subtype ≤ fittingInG M :=
      zd hG hM hp P hFp hAP hA
    have haF : a ∈ fittingInG M := hAF ha
    have hzZ : z ∈ centerFittingInG M :=
      zbf p M hz
    exact (Subgroup.mem_centralizer_iff.mp
      (zgg M haF) z hzZ).symm
theorem zbi [Finite G]
    (hG : IsMinimalSimpleOdd G) {M : Subgroup G} (hM : M ∈ maximalSubgroups G)
    {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
    (P : Sylow p ↥M) (hFp : IsPGroup p ↥(fittingInG M))
    {A : Subgroup ↥M} (hAP : A ≤ (P : Subgroup ↥M))
    (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M))) :
    Subgroup.centralizer (A.map M.subtype : Set G) ≤ M :=
  zep hG hM
    (zba hp)
    (zdo
      hG hM hp P hFp hAP hA)
theorem zce
    [Finite G] {M : Subgroup G} {p : ℕ} [Fact p.Prime]
    (P : Sylow p ↥M) (hFp : IsPGroup p ↥(fittingInG M))
    {A : Subgroup ↥M} (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M))) :
    Subgroup.centralizer (A.map M.subtype : Set G) ⊓ fittingInG M ≤ A.map M.subtype := by
  apply zbv P hA
  · exact inf_le_right.trans (zbb P hFp)
  · exact inf_le_left
theorem zcs
    {M : Subgroup G} {A : Subgroup ↥M} {x : G}
    (hAF : A.map M.subtype ≤ fittingInG M)
    (hxC : x ∈ Subgroup.centralizer (A.map M.subtype : Set G)) :
    A.map M.subtype ≤ Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M := by
  intro a haA
  refine ⟨?_, hAF haA⟩
  change a ∈ Subgroup.centralizer (Subgroup.zpowers x : Set G)
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  have hcomm_eq : (a : G) * x = x * (a : G) :=
    Subgroup.mem_centralizer_iff.mp hxC (a : G) haA
  have hcomm : Commute (a : G) x := hcomm_eq
  exact (hcomm.symm.zpow_left n).eq
theorem zcn
    [Finite G] (hG : IsMinimalSimpleOdd G) {M : Subgroup G}
    (hM : M ∈ maximalSubgroups G) {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
    (P : Sylow p ↥M) (hFp : IsPGroup p ↥(fittingInG M))
    {A : Subgroup ↥M} (hAP : A ≤ (P : Subgroup ↥M))
    (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M)))
    {x : G} (hxC : x ∈ Subgroup.centralizer (A.map M.subtype : Set G)) :
    Subgroup.centralizer
        ((Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
          (fittingInG M) : Set ↥(fittingInG M))
      ≤ (Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
          (fittingInG M) := by
  let Amap : Subgroup G := A.map M.subtype
  let C : Subgroup G := Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M
  have hAF : Amap ≤ fittingInG M := by
    dsimp [Amap]
    exact zd hG hM hp P hFp hAP hA
  have hCFA : Subgroup.centralizer (Amap : Set G) ⊓ fittingInG M ≤ Amap := by
    dsimp [Amap]
    exact zce
      P hFp hA
  have hzbaq : Amap ≤ C := by
    dsimp [Amap, C]
    exact zcs hAF hxC
  intro y hy
  rw [Subgroup.mem_subgroupOf]
  have hyA : (y : G) ∈ Amap := by
    apply hCFA
    rw [Subgroup.mem_inf]
    refine ⟨?_, y.2⟩
    rw [Subgroup.mem_centralizer_iff]
    intro a ha
    let aF : ↥(fittingInG M) := ⟨a, hAF ha⟩
    have haC : aF ∈ C.subgroupOf (fittingInG M) := by
      rw [Subgroup.mem_subgroupOf]
      exact hzbaq ha
    exact congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hy aF haC)
  exact hzbaq hyA
theorem zbh
    [Finite G] (hG : IsMinimalSimpleOdd G) {M : Subgroup G}
    (hM : M ∈ maximalSubgroups G) {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
    (P : Sylow p ↥M) (hFp : IsPGroup p ↥(fittingInG M))
    {A : Subgroup ↥M} (hAP : A ≤ (P : Subgroup ↥M))
    (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M))) :
    opiCoreInG ({p} : Set ℕ)ᶜ (Subgroup.centralizer (A.map M.subtype : Set G)) ≤
      fittingInG M := by
  have hMsolv : Group.IsSolvable ↥M := hG.zbd hM
  let C : Subgroup G := Subgroup.centralizer (A.map M.subtype : Set G)
  let K : Subgroup G := opiCoreInG ({p} : Set ℕ)ᶜ C
  change K ≤ fittingInG M
  intro x hxK
  have hxC : x ∈ C := by
    dsimp [K] at hxK
    exact zlv ({p} : Set ℕ)ᶜ C hxK
  have hxM : x ∈ M :=
    zbi hG hM hp P hFp hAP hA hxC
  have hxpi_singleton : Subgroup.IsPiSubgroup ({p} : Set ℕ)ᶜ (Subgroup.zpowers x) := by
    intro r hr
    have hz_le_K : Subgroup.zpowers x ≤ K := Subgroup.zpowers_le.mpr hxK
    have hrK : r ∈ (Nat.card ↥K).primeFactors :=
      Nat.primeFactors_mono (Subgroup.card_dvd_of_le hz_le_K) Nat.card_pos.ne' hr
    exact zbk ({p} : Set ℕ)ᶜ C r hrK
  have hxpi : Subgroup.IsPiSubgroup (Od.BG.Ch2.S07.primesOf (fittingInG M))ᶜ
      (Subgroup.zpowers x) := by
    have hπ : Od.BG.Ch2.S07.primesOf (fittingInG M) = ({p} : Set ℕ) :=
      zco hp hFp
    simpa [hπ] using hxpi_singleton
  exact zgb hxM
    (zdc hxpi)
    (zcn
      hG hM hp P hFp hAP hA hxC)
theorem zg
    [Finite G] (hG : IsMinimalSimpleOdd G) {M : Subgroup G}
    (hM : M ∈ maximalSubgroups G) {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
    (P : Sylow p ↥M) (hFp : IsPGroup p ↥(fittingInG M))
    {A : Subgroup ↥M} (hAP : A ≤ (P : Subgroup ↥M))
    (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M))) :
    opiCoreInG ({p} : Set ℕ)ᶜ (Subgroup.centralizer (A.map M.subtype : Set G)) = ⊥ := by
  exact zn
    (zbh
      hG hM hp P hFp hAP hA)
    (zbc hFp)
    (zbk ({p} : Set ℕ)ᶜ
      (Subgroup.centralizer (A.map M.subtype : Set G)))
end Od.BG.Ch2.S08
end
section
open Subgroup Od.GroupTheory Od.BG Od.Isaacs Od.BG.Ch2
open scoped Pointwise
namespace Od.Final
def TRT (S : Type) [Group S] : Prop :=
  ∀ (p q : ℕ) (P : Sylow p S) (A E Q R : Subgroup S), p.Prime → q.Prime → q ≠ p →
    A ≤ P → P ≤ normalizer (A : Set S) → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
    (P : Subgroup S) ⊓ centralizer (A : Set S) ≤ A →
    E ≤ A → (∀ e ∈ E, e ^ p = 1) → p ^ 3 ≤ Nat.card E →
    (IsPGroup q Q ∧ A ≤ normalizer (Q : Set S) ∧
      ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer (T : Set S) → Q ≤ T → T = Q) →
    (IsPGroup q R ∧ A ≤ normalizer (R : Set S) ∧
      ∀ T : Subgroup S, IsPGroup q T → A ≤ normalizer (T : Set S) → R ≤ T → T = R) →
    ∃ K : Subgroup S, K ≤ centralizer (A : Set S) ∧
      centralizer (A : Set S) ≤ normalizer (K : Set S) ∧ ¬ p ∣ Nat.card K ∧
      ∃ k ∈ K, ∀ x, x ∈ R ↔ k⁻¹ * x * k ∈ Q
theorem isPi_iff' {S : Type*} [Group S] [Finite S] {q : ℕ} (hq : q.Prime) (T : Subgroup S) :
    T.IsPiSubgroup {q} ↔ IsPGroup q T := by
  have : Fact q.Prime := ⟨hq⟩
  constructor
  · intro h
    refine IsPGroup.of_card (n := (Nat.card T).primeFactorsList.length) ?_
    refine Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {d} hd hdvd => ?_
    exact h d (Nat.mem_primeFactors.2 ⟨hd, hdvd, Nat.card_pos.ne'⟩)
  · intro h r hr
    obtain ⟨n, hn⟩ := h.exists_card_eq
    obtain ⟨hr1, hr2, -⟩ := Nat.mem_primeFactors.1 hr
    rw [hn] at hr2
    exact (Nat.prime_dvd_prime_iff_eq hr1 hq).1 (hr1.dvd_of_dvd_pow hr2)
theorem tr {G : Type} [Group G] [Finite G] (h : TRT G) {p : ℕ} [Fact p.Prime]
    {A : Subgroup G} (hA : A ∈ S07.scn3Global p G) {q : ℕ} [Fact q.Prime] (hq : q ≠ p) :
    S07.ConjTransitiveOn (opiCoreInG ({p} : Set ℕ)ᶜ (Subgroup.centralizer (A : Set G)))
      (hInvariantStar ⊤ A {q}) := by
  obtain ⟨P, hAP, ⟨⟨h1, h2, h3⟩, h4⟩⟩ := hA
  obtain ⟨E, hE, hEl⟩ := zl
    (n := 3) (by norm_num) h4
  intro Q hQ R hR
  let f : ↥(A.subgroupOf (P : Subgroup G)) →* G :=
    (P : Subgroup G).subtype.comp (A.subgroupOf (P : Subgroup G)).subtype
  have hf : Function.Injective f := (subtype_injective _).comp (subtype_injective _)
  have hstar : ∀ Q ∈ hInvariantStar ⊤ A {q}, IsPGroup q Q ∧ A ≤ normalizer (Q : Set G) ∧
      ∀ T : Subgroup G, IsPGroup q T → A ≤ normalizer (T : Set G) → Q ≤ T → T = Q :=
    fun Q hQ => ⟨(isPi_iff' Fact.out Q).1 hQ.1.2.2, hQ.1.2.1, fun T h5 h6 h7 =>
      hQ.2 T ⟨le_top, h6, (isPi_iff' Fact.out T).2 h5⟩ h7⟩
  obtain ⟨K, hK1, hK2, hK3, k, hk, hkR⟩ := h p q P A (E.map f) Q R Fact.out Fact.out hq hAP
    ((normal_subgroupOf_iff_le_normalizer hAP).1 h1)
    (fun a ha b hb => congrArg (fun t : ↥(A.subgroupOf (P : Subgroup G)) => f t)
      (h2.is_comm.comm ⟨⟨a, hAP ha⟩, mem_subgroupOf.2 ha⟩ ⟨⟨b, hAP hb⟩, mem_subgroupOf.2 hb⟩))
    (fun x hx => by
      have h5 : (⟨x, hx.1⟩ : ↥(P : Subgroup G)) ∈ centralizer (A.subgroupOf (P : Subgroup G) :
          Set ↥(P : Subgroup G)) := mem_centralizer_iff.2 fun a ha =>
        Subtype.ext (mem_centralizer_iff.1 hx.2 _ (mem_subgroupOf.1 ha))
      rw [h3] at h5
      exact mem_subgroupOf.1 h5)
    (by rintro _ ⟨a, -, rfl⟩; exact mem_subgroupOf.1 a.2)
    (by
      rintro _ ⟨a, ha, rfl⟩
      rw [← map_pow]
      exact (congrArg (fun t : E => f t) (hE.2 ⟨a, ha⟩)).trans (map_one f))
    (by
      rw [← Nat.card_congr (E.equivMapOfInjective f hf).toEquiv]
      exact Nat.pow_le_of_le_log Nat.card_pos.ne' hEl)
    (hstar Q hQ) (hstar R hR)
  refine ⟨k, ?_, ?_⟩
  · have : (K.subgroupOf (centralizer (A : Set G))).Normal := normal_subgroupOf_of_le_normalizer hK2
    have h6 : K.subgroupOf (centralizer (A : Set G)) ≤
        Ch03.oPiCore ({p} : Set ℕ)ᶜ ↥(centralizer (A : Set G)) := by
      refine Ch03.Subgroup.IsPiGroup.le_oPiCore fun r hr => ?_
      rw [Nat.card_congr (subgroupOfEquivOfLe hK1).toEquiv] at hr
      rintro rfl
      exact hK3 (Nat.mem_primeFactors.1 hr).2.1
    exact ⟨⟨k, hK1 hk⟩, h6 (mem_subgroupOf.2 hk), rfl⟩
  · ext x
    rw [mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def, MulAut.conj_apply, inv_inv,
      hkR]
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
theorem le_fit {G : Type*} [Group G] [Finite G] {F M : Subgroup G} (h1 : F ≤ M)
    (h2 : M ≤ normalizer (F : Set G)) (h3 : Group.IsNilpotent F) : F ≤ S08.fittingInG M := by
  have : (F.subgroupOf M).Normal := normal_subgroupOf_of_le_normalizer h2
  have : Group.IsNilpotent (F.subgroupOf M) :=
    Group.nilpotent_of_mulEquiv (subgroupOfEquivOfLe h1).symm
  rw [← map_subgroupOf_eq_of_le h1]
  exact map_mono Ch01.zcm
end Od.Final
end
section
namespace Od.BG.Ch2.S08
open Od.GroupTheory
open Od.Isaacs
open scoped Pointwise
variable {G : Type} [Group G]
theorem zip
    {X : Type*} [Group X] [Finite X] {p : ℕ} [Fact p.Prime] [Nontrivial X]
    (hX : IsPGroup p X) :
    Od.BG.AppB.zCenterLOdd (⊤ : Subgroup X) ≠ ⊥ := by
  have hL_ne : Od.BG.AppB.lOddIn (⊤ : Subgroup X) ≠ ⊥ :=
    Od.BG.AppB.zor hX
  have hL_pg : IsPGroup p (Od.BG.AppB.lOddIn (⊤ : Subgroup X)) :=
    hX.to_subgroup _
  have hzbax : Nontrivial ↥(Od.BG.AppB.lOddIn (⊤ : Subgroup X)) :=
    (Subgroup.nontrivial_iff_ne_bot _).mpr hL_ne
  have hcenter_ne :
      Subgroup.center (Od.BG.AppB.lOddIn (⊤ : Subgroup X) : Subgroup X) ≠ ⊥ :=
    (Subgroup.nontrivial_iff_ne_bot _).mp hL_pg.center_nontrivial
  intro hZ
  rw [Od.BG.AppB.zCenterLOdd] at hZ
  exact hcenter_ne ((Subgroup.map_eq_bot_iff_of_injective
    (Subgroup.center (Od.BG.AppB.lOddIn (⊤ : Subgroup X) : Subgroup X))
    (Od.BG.AppB.lOddIn (⊤ : Subgroup X)).subtype_injective).mp hZ)
theorem zfq [Finite G]
    {p : ℕ} [Fact p.Prime] {H : Subgroup G} (hHp : IsPGroup p H) (hH_ne : H ≠ ⊥) :
    Od.BG.AppB.zCenterLOdd H ≠ ⊥ := by
  have hzbnz : Nontrivial ↥H := (Subgroup.nontrivial_iff_ne_bot H).mpr hH_ne
  have htop_ne : Od.BG.AppB.zCenterLOdd (⊤ : Subgroup ↥H) ≠ ⊥ :=
    zip (X := ↥H) hHp
  have hinj : Function.Injective (H.subtype.comp (⊤ : Subgroup ↥H).subtype) := by
    intro x y hxy
    exact Subtype.ext (H.subtype_injective hxy)
  have hmap := Od.BG.AppB.zt
    (G := ↥H) (G' := G) H.subtype (H := (⊤ : Subgroup ↥H)) hinj
  have htop_map : ((⊤ : Subgroup ↥H).map H.subtype) = H := by
    rw [← MonoidHom.range_eq_map, H.range_subtype]
  rw [htop_map] at hmap
  intro hbot
  have hmap_bot : (Od.BG.AppB.zCenterLOdd (⊤ : Subgroup ↥H)).map H.subtype = ⊥ := by
    rw [hmap, hbot]
  exact htop_ne ((Subgroup.map_eq_bot_iff_of_injective _ H.subtype_injective).mp hmap_bot)
theorem zei (H : Subgroup G) :
    Subgroup.normalizer (H : Set G) ≤
      Subgroup.normalizer (Od.BG.AppB.zCenterLOdd H : Set G) := by
  intro g hg
  have hHmap : H.map (MulAut.conj g).toMonoidHom = H :=
    Od.BG.AppB.zbq.mpr hg
  have hinj : Function.Injective ((MulAut.conj g).toMonoidHom.comp H.subtype) :=
    (MulAut.conj g).injective.comp H.subtype_injective
  have hmap : (Od.BG.AppB.zCenterLOdd H).map (MulAut.conj g).toMonoidHom =
      Od.BG.AppB.zCenterLOdd (H.map (MulAut.conj g).toMonoidHom) :=
    Od.BG.AppB.zt
      (G := G) (G' := G) (MulAut.conj g).toMonoidHom (H := H) hinj
  have hZmap : (Od.BG.AppB.zCenterLOdd H).map (MulAut.conj g).toMonoidHom =
      Od.BG.AppB.zCenterLOdd H := by
    calc
      (Od.BG.AppB.zCenterLOdd H).map (MulAut.conj g).toMonoidHom
          = Od.BG.AppB.zCenterLOdd (H.map (MulAut.conj g).toMonoidHom) := hmap
      _ = Od.BG.AppB.zCenterLOdd H := by rw [hHmap]
  exact Od.BG.AppB.zbq.mp hZmap
theorem zfw {H : Subgroup G} (K : Subgroup ↥H) :
    Subgroup.normalizer ((K.map H.subtype) : Set G) ≤
      Subgroup.normalizer (((Od.BG.AppB.zCenterLOdd K).map H.subtype) : Set G) := by
  have hinj : Function.Injective (H.subtype.comp K.subtype) := by
    intro x y hxy
    exact K.subtype_injective (H.subtype_injective hxy)
  have hZmap :
      (Od.BG.AppB.zCenterLOdd K).map H.subtype =
        Od.BG.AppB.zCenterLOdd (K.map H.subtype) :=
    Od.BG.AppB.zt
      (G := ↥H) (G' := G) H.subtype (H := K) hinj
  simpa [hZmap] using zei (K.map H.subtype)
theorem zmw {H : Subgroup G} (K : Subgroup ↥H) :
    (Od.BG.AppB.zCenterLOdd K).map H.subtype ≤ K.map H.subtype :=
  Subgroup.map_mono ((Od.BG.AppB.zbx K).trans
    (Od.BG.AppB.zfa K))
theorem zfz {H₁ H₂ : Subgroup G}
    {K₁ : Subgroup ↥H₁} {K₂ : Subgroup ↥H₂}
    (hK : K₁.map H₁.subtype = K₂.map H₂.subtype) :
    (Od.BG.AppB.zCenterLOdd K₁).map H₁.subtype =
      (Od.BG.AppB.zCenterLOdd K₂).map H₂.subtype := by
  have hinj₁ : Function.Injective (H₁.subtype.comp K₁.subtype) := by
    intro x y hxy
    exact K₁.subtype_injective (H₁.subtype_injective hxy)
  have hinj₂ : Function.Injective (H₂.subtype.comp K₂.subtype) := by
    intro x y hxy
    exact K₂.subtype_injective (H₂.subtype_injective hxy)
  have hZ₁ :
      (Od.BG.AppB.zCenterLOdd K₁).map H₁.subtype =
        Od.BG.AppB.zCenterLOdd (K₁.map H₁.subtype) :=
    Od.BG.AppB.zt
      (G := ↥H₁) (G' := G) H₁.subtype (H := K₁) hinj₁
  have hZ₂ :
      (Od.BG.AppB.zCenterLOdd K₂).map H₂.subtype =
        Od.BG.AppB.zCenterLOdd (K₂.map H₂.subtype) :=
    Od.BG.AppB.zt
      (G := ↥H₂) (G' := G) H₂.subtype (H := K₂) hinj₂
  rw [hZ₁, hZ₂, hK]
theorem zcz [Finite G]
    (hG : IsMinimalSimpleOdd G) {M : Subgroup G} (hM : M ∈ maximalSubgroups G)
    {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
    (P : Sylow p ↥M) (hFp : IsPGroup p ↥(fittingInG M)) :
    ∃ Q : Sylow p G, (Q : Subgroup G) = (P : Subgroup ↥M).map M.subtype := by
  classical
  set SH : Subgroup G := (P : Subgroup ↥M).map M.subtype with hzqc
  set K : Subgroup G := Od.BG.AppB.zCenterLOdd SH with hK_def
  have hzst : fittingInG M ≠ ⊥ := by
    intro hbot
    have hcard : Nat.card ↥(fittingInG M) = 1 := Subgroup.card_eq_one.mpr hbot
    rw [hcard, Nat.primeFactors_one] at hp
    exact Finset.notMem_empty p hp
  have hzbit : fittingInG M ≤ SH := by
    rw [hzqc]
    exact zbb P hFp
  have hzbcv : SH ≠ ⊥ := by
    intro hbot
    exact hzst (le_bot_iff.mp (hzbit.trans (le_of_eq hbot)))
  have hSH_p : IsPGroup p SH := by
    rw [hzqc]
    exact P.isPGroup'.map M.subtype
  have hzpk : K ≠ ⊥ := by
    rw [hK_def]
    exact zfq hSH_p hzbcv
  have hzty : K ≤ SH := by
    rw [hK_def]
    exact (Od.BG.AppB.zbx SH).trans
      (Od.BG.AppB.zfa SH)
  have hp_dvd_G : p ∣ Nat.card G :=
    (Nat.mem_primeFactors.mp hp).2.1.trans (Subgroup.card_subgroup_dvd_card (fittingInG M))
  have hp_odd_prop : Odd p := hG.odd.of_dvd_nat hp_dvd_G
  have hp_odd : p ≠ 2 := by
    rintro rfl
    rw [Nat.odd_iff] at hp_odd_prop
    omega
  have hsolvM : Group.IsSolvable ↥M := hG.zbd hM
  have hoddM : Odd (Nat.card ↥M) :=
    hG.odd.of_dvd_nat (Subgroup.card_subgroup_dvd_card M)
  have hmap_bot : (Ch03.oPiCore (({p} : Set ℕ)ᶜ) ↥M).map M.subtype = ⊥ := by
    simpa [opiCoreInG] using
      (zk (M := M) hp hFp)
  have hcore_bot_compl : Ch03.oPiCore (({p} : Set ℕ)ᶜ) ↥M = ⊥ :=
    (Subgroup.map_eq_bot_iff_of_injective
      (Ch03.oPiCore (({p} : Set ℕ)ᶜ) ↥M) M.subtype_injective).mp hmap_bot
  have hcore_bot : Ch03.oPiCore {q | q ≠ p} ↥M = ⊥ := hcore_bot_compl
  have hzbfu : (Od.BG.AppB.zCenterLOdd (P : Subgroup ↥M)).Normal := by
    have h := Od.BG.AppB.zfh hp_odd hsolvM hoddM P
    rwa [hcore_bot, sup_bot_eq] at h
  have hinjP : Function.Injective (M.subtype.comp (P : Subgroup ↥M).subtype) := by
    intro x y hxy
    exact Subtype.ext (M.subtype_injective hxy)
  have hZmap : (Od.BG.AppB.zCenterLOdd (P : Subgroup ↥M)).map M.subtype = K := by
    have h := Od.BG.AppB.zt
      (G := ↥M) (G' := G) M.subtype (H := (P : Subgroup ↥M)) hinjP
    rw [← hzqc] at h
    simpa [hK_def] using h
  have hzsu : M ≤ Subgroup.normalizer (K : Set G) := by
    have h1 : (Subgroup.normalizer (Od.BG.AppB.zCenterLOdd (P : Subgroup ↥M) : Set ↥M)).map
        M.subtype ≤ Subgroup.normalizer (((Od.BG.AppB.zCenterLOdd (P : Subgroup ↥M)).map
          M.subtype) : Set G) :=
      Subgroup.le_normalizer_map M.subtype
    rw [Subgroup.normalizer_eq_top_iff.mpr hzbfu] at h1
    have htop_map : (⊤ : Subgroup ↥M).map M.subtype = M := by
      rw [← MonoidHom.range_eq_map, M.range_subtype]
    rw [htop_map, hZmap] at h1
    exact h1
  have hzrc : Subgroup.normalizer (SH : Set G) ≤ Subgroup.normalizer (K : Set G) := by
    rw [hK_def]
    exact zei SH
  exact zff hG hM P hzpk hzty
    hzsu (by simpa [hzqc] using hzrc)
theorem zeh [Finite G]
    {M : Subgroup G} {p : ℕ} [Fact p.Prime]
    (P : Sylow p ↥M) {Q : Sylow p G}
    (hQ : (Q : Subgroup G) = (P : Subgroup ↥M).map M.subtype)
    {A : Subgroup ↥M} (hAP : A ≤ (P : Subgroup ↥M))
    (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M))) :
    A.map M.subtype ∈ Od.BG.Ch2.S07.scn3Global p G := by
  classical
  let Pm : Subgroup ↥M := (P : Subgroup ↥M)
  let SH : Subgroup G := Pm.map M.subtype
  have hQSH : (Q : Subgroup G) = SH := by
    simpa [SH, Pm] using hQ
  let e0 : ↥Pm ≃* ↥SH :=
    Subgroup.equivMapOfInjective Pm M.subtype M.subtype_injective
  let eQ : ↥SH ≃* ↥(Q : Subgroup G) := (MulEquiv.subgroupCongr hQSH).symm
  let e : ↥Pm ≃* ↥(Q : Subgroup G) := e0.trans eQ
  have hAQ : A.map M.subtype ≤ (Q : Subgroup G) := by
    rw [hQ]
    exact Subgroup.map_mono hAP
  have htarget :
      (A.subgroupOf Pm).map e.toMonoidHom =
        (A.map M.subtype).subgroupOf (Q : Subgroup G) := by
    apply (Subgroup.map_subtype_inj (H := (Q : Subgroup G))).mp
    rw [Subgroup.map_subgroupOf_eq_of_le hAQ]
    rw [Subgroup.map_map]
    have hcomp : (Q : Subgroup G).subtype.comp e.toMonoidHom = M.subtype.comp Pm.subtype := by
      ext x
      simp [e, e0, eQ, SH, Pm]
    rw [hcomp, ← Subgroup.map_map, Subgroup.map_subgroupOf_eq_of_le hAP]
  exact ⟨Q, hAQ, by
    rw [← htarget]
    exact hA.map_equiv e⟩
section
variable [Fact (Od.Final.TRT G)]
theorem zbu
    [Finite G] (hG : IsMinimalSimpleOdd G) {M : Subgroup G}
    (hM : M ∈ maximalSubgroups G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
    (P : Sylow p ↥M) (hFp : IsPGroup p ↥(fittingInG M))
    {A : Subgroup ↥M} (hAP : A ≤ (P : Subgroup ↥M))
    (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M))) (hq : q ≠ p)
    {Q₁ Q₂ : Subgroup G}
    (hQ₁ : Q₁ ∈ hInvariantStar ⊤ (A.map M.subtype) {q})
    (hQ₂ : Q₂ ∈ hInvariantStar ⊤ (A.map M.subtype) {q}) :
    Q₁ = Q₂ := by
  have hp_dvd_G : p ∣ Nat.card G :=
    (Nat.mem_primeFactors.mp hp).2.1.trans (Subgroup.card_subgroup_dvd_card (fittingInG M))
  obtain ⟨Q, hQ⟩ := zcz hG hM hp P hFp
  have hzyg : A.map M.subtype ∈ Od.BG.Ch2.S07.scn3Global p G :=
    zeh P hQ hAP hA
  have hKbot :
      opiCoreInG ({p} : Set ℕ)ᶜ (Subgroup.centralizer (A.map M.subtype : Set G)) = ⊥ :=
    zg
      hG hM hp P hFp hAP hA
  exact Od.BG.Ch2.S07.zgk hKbot
    (Od.Final.tr (Fact.out : Od.Final.TRT G) hzyg hq) hQ₁ hQ₂
theorem zjd
    {M : Subgroup G} {p : ℕ} [Fact p.Prime] (P : Sylow p ↥M)
    {A : Subgroup ↥M} (hAP : A ≤ (P : Subgroup ↥M))
    (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M))) :
    (P : Subgroup ↥M).map M.subtype ≤
      Subgroup.normalizer (A.map M.subtype : Set G) := by
  have hzqb : (P : Subgroup ↥M) ≤ Subgroup.normalizer (A : Set ↥M) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hAP).mp hA.1.isNormal
  exact (Subgroup.map_mono hzqb).trans (Subgroup.le_normalizer_map M.subtype)
theorem zdv
    [Finite G] {M : Subgroup G} {p : ℕ} [Fact p.Prime]
    (P : Sylow p ↥M) (hFp : IsPGroup p ↥(fittingInG M))
    {A : Subgroup ↥M} (hAP : A ≤ (P : Subgroup ↥M))
    (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M))) :
    fittingInG M ≤ Subgroup.normalizer (A.map M.subtype : Set G) :=
  (zbb P hFp).trans
    (zjd P hAP hA)
theorem zca
    [Finite G] (hG : IsMinimalSimpleOdd G) {M : Subgroup G}
    (hM : M ∈ maximalSubgroups G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
    (P : Sylow p ↥M) (hFp : IsPGroup p ↥(fittingInG M))
    {A : Subgroup ↥M} (hAP : A ≤ (P : Subgroup ↥M))
    (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M))) (hq : q ≠ p)
    {Q : Subgroup G} (hQ : Q ∈ hInvariantStar ⊤ (A.map M.subtype) {q}) :
    Subgroup.normalizer (A.map M.subtype : Set G) ≤ Subgroup.normalizer (Q : Set G) := by
  intro x hxA
  have hxA_eq : MulAut.conj x • (A.map M.subtype) = A.map M.subtype :=
    zcc hxA
  have hQconj : MulAut.conj x • Q ∈ hInvariantStar ⊤ (A.map M.subtype) {q} :=
    zcg hQ hxA_eq
  have hconj_eq : MulAut.conj x • Q = Q :=
    zbu
      hG hM hp P hFp hAP hA hq hQconj hQ
  exact zcf hconj_eq
theorem zi
    [Finite G] (hG : IsMinimalSimpleOdd G) {M : Subgroup G}
    (hM : M ∈ maximalSubgroups G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
    (P : Sylow p ↥M) (hFp : IsPGroup p ↥(fittingInG M))
    {A : Subgroup ↥M} (hAP : A ≤ (P : Subgroup ↥M))
    (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M))) (hq : q ≠ p)
    {Q : Subgroup G} (hQ : Q ∈ hInvariantStar ⊤ (A.map M.subtype) {q}) :
    Q ∈ hInvariantStar ⊤ (fittingInG M) {q} := by
  have hzbfv : fittingInG M ≤ Subgroup.normalizer (A.map M.subtype : Set G) :=
    zdv P hFp hAP hA
  have hzbfw : fittingInG M ≤ Subgroup.normalizer (Q : Set G) :=
    hzbfv.trans
      (zca
        hG hM hp P hFp hAP hA hq hQ)
  refine ⟨⟨le_top, hzbfw, zbj hQ⟩, ?_⟩
  intro R hR hQR
  have hzvt : A.map M.subtype ≤ fittingInG M :=
    zd hG hM hp P hFp hAP hA
  have hR_A : R ∈ hInvariant ⊤ (A.map M.subtype) {q} := by
    rw [zih] at hR ⊢
    exact ⟨le_top, hzvt.trans hR.2.1, hR.2.2⟩
  exact hQ.2 R hR_A hQR
theorem zcw
    [Finite G] (hG : IsMinimalSimpleOdd G) {M : Subgroup G}
    (hM : M ∈ maximalSubgroups G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
    (P : Sylow p ↥M) (hFp : IsPGroup p ↥(fittingInG M))
    {A : Subgroup ↥M} (hAP : A ≤ (P : Subgroup ↥M))
    (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M))) (hq : q ≠ p)
    {Q R : Subgroup G} (hQ : Q ∈ hInvariantStar ⊤ (A.map M.subtype) {q})
    (hR : R ∈ hInvariantStar ⊤ (fittingInG M) {q}) :
    R = Q := by
  have hzvt : A.map M.subtype ≤ fittingInG M :=
    zd hG hM hp P hFp hAP hA
  have hR_A : R ∈ hInvariant ⊤ (A.map M.subtype) {q} := by
    rw [zih]
    exact ⟨le_top, hzvt.trans (zkw hR),
      zbj hR⟩
  obtain ⟨S, hSstar, hRS⟩ := zhw hR_A
  have hzbmm : S = Q :=
    zbu
      hG hM hp P hFp hAP hA hq hSstar hQ
  have hRQ : R ≤ Q := by
    rw [← hzbmm]
    exact hRS
  have hQF : Q ∈ hInvariantStar ⊤ (fittingInG M) {q} :=
    zi
      hG hM hp P hFp hAP hA hq hQ
  exact (zmp hR (zkj hQF) hRQ).symm
theorem zch
    [Finite G] (hG : IsMinimalSimpleOdd G) {M : Subgroup G}
    (hM : M ∈ maximalSubgroups G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
    (P : Sylow p ↥M) (hFp : IsPGroup p ↥(fittingInG M))
    {A : Subgroup ↥M} (hAP : A ≤ (P : Subgroup ↥M))
    (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M))) (hq : q ≠ p)
    {Q : Subgroup G} (hQ : Q ∈ hInvariantStar ⊤ (A.map M.subtype) {q}) :
    M ≤ Subgroup.normalizer (Q : Set G) := by
  have hQF : Q ∈ hInvariantStar ⊤ (fittingInG M) {q} :=
    zi
      hG hM hp P hFp hAP hA hq hQ
  intro x hxM
  have hxF : x ∈ Subgroup.normalizer (fittingInG M : Set G) :=
    zfd hxM
  have hxF_eq : MulAut.conj x • (fittingInG M) = fittingInG M :=
    zcc hxF
  have hzbmn : MulAut.conj x • Q ∈ hInvariantStar ⊤ (fittingInG M) {q} :=
    zcg hQF hxF_eq
  have hconj_eq : MulAut.conj x • Q = Q :=
    zcw
      hG hM hp P hFp hAP hA hq hQ hzbmn
  exact zcf hconj_eq
theorem zej
    [Finite G] (hG : IsMinimalSimpleOdd G) {M : Subgroup G}
    (hM : M ∈ maximalSubgroups G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
    (P : Sylow p ↥M) (hFp : IsPGroup p ↥(fittingInG M))
    {A : Subgroup ↥M} (hAP : A ≤ (P : Subgroup ↥M))
    (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M))) (hq : q ≠ p)
    {Q : Subgroup G} (hQ : Q ∈ hInvariantStar ⊤ (A.map M.subtype) {q}) :
    Q = ⊥ := by
  by_cases hQbot : Q = ⊥
  · exact hQbot
  have hMQ : M ≤ Subgroup.normalizer (Q : Set G) :=
    zch
      hG hM hp P hFp hAP hA hq hQ
  have hQM : Q ≤ M :=
    zdk hG hM hMQ hQbot
      (zbj hQ)
  have hQnorm : (Q.subgroupOf M).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer hMQ
  have hQleF : Q ≤ fittingInG M :=
    zfk hQM hQnorm
      (zbj hQ)
  have hFpi : Subgroup.IsPiSubgroup ({p} : Set ℕ) (fittingInG M) :=
    zbc hFp
  have hzbcw : Subgroup.IsPiSubgroup ({p} : Set ℕ)ᶜ Q := by
    intro r hr
    have hrq : r = q := Set.mem_singleton_iff.mp ((zbj hQ) r hr)
    rw [hrq]
    simpa [Set.mem_singleton_iff] using hq
  exact zn hQleF hFpi hzbcw
theorem zbs
    [Finite G] (hG : IsMinimalSimpleOdd G) {M : Subgroup G}
    (hM : M ∈ maximalSubgroups G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
    (P : Sylow p ↥M) (hFp : IsPGroup p ↥(fittingInG M))
    {A : Subgroup ↥M} (hAP : A ≤ (P : Subgroup ↥M))
    (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M))) (hq : q ≠ p)
    {Q : Subgroup G} (hQ : Q ∈ hInvariant ⊤ (A.map M.subtype) {q}) :
    Q = ⊥ := by
  obtain ⟨R, hRstar, hQR⟩ := zhw hQ
  have hRbot : R = ⊥ :=
    zej
      hG hM hp P hFp hAP hA hq hRstar
  exact le_bot_iff.mp (by simpa [hRbot] using hQR)
theorem zr
    [Finite G] (hG : IsMinimalSimpleOdd G) {M : Subgroup G}
    (hM : M ∈ maximalSubgroups G) {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
    (P : Sylow p ↥M) (hFp : IsPGroup p ↥(fittingInG M))
    {A : Subgroup ↥M} (hAP : A ≤ (P : Subgroup ↥M))
    (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M)))
    {Y : Subgroup G} (hY : Y ∈ hInvariant ⊤ (A.map M.subtype) ({p} : Set ℕ)ᶜ) :
    Y = ⊥ := by
  by_contra hYne
  have hp_dvd_G : p ∣ Nat.card G :=
    (Nat.mem_primeFactors.mp hp).2.1.trans (Subgroup.card_subgroup_dvd_card (fittingInG M))
  have hYpi : Subgroup.IsPiSubgroup ({p} : Set ℕ)ᶜ Y := zmq hY
  have hYlt : Y < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro hYtop
    have hpY : p ∈ (Nat.card ↥Y).primeFactors := by
      rw [hYtop, Subgroup.card_top]
      exact Nat.mem_primeFactors.mpr ⟨Fact.out, hp_dvd_G, Nat.card_pos.ne'⟩
    have hp_not : p ∈ ({p} : Set ℕ)ᶜ := hYpi p hpY
    exact hp_not (by simp)
  have hYsolv : Group.IsSolvable ↥Y := hG.zgv Y hYlt
  have hzboa : Nontrivial ↥Y := (Subgroup.nontrivial_iff_ne_bot Y).mpr hYne
  have hFY_ne : fittingInG Y ≠ ⊥ := by
    have hF_ne : Ch01.fitting ↥Y ≠ ⊥ := Ch01.zdl ↥Y
    intro hbot
    rw [fittingInG] at hbot
    exact hF_ne ((Subgroup.map_eq_bot_iff_of_injective (Ch01.fitting ↥Y)
      Y.subtype_injective).mp hbot)
  have hzus : Nat.card ↥(fittingInG Y) ≠ 1 := by
    intro hcard
    exact hFY_ne (Subgroup.card_eq_one.mp hcard)
  obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hzus
  have hqFact : Fact q.Prime := ⟨hq_prime⟩
  have hqF : q ∈ (Nat.card ↥(fittingInG Y)).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, Nat.card_pos.ne'⟩
  have hqY : q ∈ (Nat.card ↥Y).primeFactors :=
    Nat.primeFactors_mono (Subgroup.card_dvd_of_le (zbp Y)) Nat.card_pos.ne' hqF
  have hq_compl : q ∈ ({p} : Set ℕ)ᶜ := hYpi q hqY
  have hq_ne_p : q ≠ p := by
    simpa [Set.mem_singleton_iff] using hq_compl
  let Oq : Subgroup G := opiCoreInG ({q} : Set ℕ) Y
  have hOq_ne : Oq ≠ ⊥ := by
    dsimp [Oq]
    exact zdn (H := Y) hqF
  have hzbmo : Oq ∈ hInvariant ⊤ (A.map M.subtype) {q} := by
    rw [zih]
    refine ⟨le_top, ?_, ?_⟩
    · dsimp [Oq]
      exact zdd ({q} : Set ℕ)
        (zmi hY)
    · dsimp [Oq]
      exact zbk ({q} : Set ℕ) Y
  have hzbmp : Oq = ⊥ :=
    zbs
      hG hM hp P hFp hAP hA hq_ne_p hzbmo
  exact hOq_ne hzbmp
theorem zcb
    [Finite G] (hG : IsMinimalSimpleOdd G) {M H : Subgroup G}
    (hM : M ∈ maximalSubgroups G) {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
    (P : Sylow p ↥M) (hFp : IsPGroup p ↥(fittingInG M))
    {A : Subgroup ↥M} (hAP : A ≤ (P : Subgroup ↥M))
    (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M)))
    (hAH : A.map M.subtype ≤ H) :
    opiCoreInG ({p} : Set ℕ)ᶜ H = ⊥ := by
  have hY : opiCoreInG ({p} : Set ℕ)ᶜ H ∈
      hInvariant ⊤ (A.map M.subtype) ({p} : Set ℕ)ᶜ := by
    rw [zih]
    refine ⟨le_top, ?_, ?_⟩
    · exact hAH.trans (zhv ({p} : Set ℕ)ᶜ H)
    · exact zbk ({p} : Set ℕ)ᶜ H
  exact zr
    hG hM hp P hFp hAP hA hY
end
theorem zj
    [Finite G] (hG : IsMinimalSimpleOdd G) {H : Subgroup G} {p : ℕ} [Fact p.Prime]
    (hp_dvd_G : p ∣ Nat.card G) (R : Sylow p ↥H) (hzrd : Group.IsSolvable ↥H)
    (hOpBot : opiCoreInG ({p} : Set ℕ)ᶜ H = ⊥) :
    (((Od.BG.AppB.zCenterLOdd (R : Subgroup ↥H)).map H.subtype).subgroupOf H).Normal := by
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
  have hzbfx : (Od.BG.AppB.zCenterLOdd (R : Subgroup ↥H)).Normal := by
    have h := Od.BG.AppB.zfh hp_odd hzrd hoddH R
    rwa [hcore_bot, sup_bot_eq] at h
  have hzbfy : H ≤ Subgroup.normalizer
      (((Od.BG.AppB.zCenterLOdd (R : Subgroup ↥H)).map H.subtype) : Set G) := by
    have h1 : (Subgroup.normalizer (Od.BG.AppB.zCenterLOdd (R : Subgroup ↥H) : Set ↥H)).map
        H.subtype ≤ Subgroup.normalizer
          (((Od.BG.AppB.zCenterLOdd (R : Subgroup ↥H)).map H.subtype) : Set G) :=
      Subgroup.le_normalizer_map H.subtype
    rw [Subgroup.normalizer_eq_top_iff.mpr hzbfx] at h1
    have htop_map : (⊤ : Subgroup ↥H).map H.subtype = H := by
      rw [← MonoidHom.range_eq_map, H.range_subtype]
    simpa [htop_map] using h1
  exact Subgroup.normal_subgroupOf_of_le_normalizer hzbfy
theorem zgd
    {M H : Subgroup G} {p : ℕ} [Fact p.Prime]
    (P : Sylow p ↥M) {A : Subgroup ↥M}
    (hAP : A ≤ (P : Subgroup ↥M)) (hAH : A.map M.subtype ≤ H) :
    ∃ R : Sylow p ↥(H ⊓ M),
      (A.map M.subtype).subgroupOf (H ⊓ M) ≤ (R : Subgroup ↥(H ⊓ M)) := by
  have hzsv : A.map M.subtype ≤ H ⊓ M :=
    le_inf hAH (Subgroup.map_subtype_le A)
  have hzbmq : IsPGroup p (A.subgroupOf (P : Subgroup ↥M)) :=
    P.isPGroup'.to_subgroup _
  have hA_p : IsPGroup p A :=
    hzbmq.of_equiv (Subgroup.subgroupOfEquivOfLe hAP)
  have hzbmr : IsPGroup p (A.map M.subtype) :=
    hA_p.map M.subtype
  have hzbms : IsPGroup p ((A.map M.subtype).subgroupOf (H ⊓ M)) :=
    hzbmr.of_equiv (Subgroup.subgroupOfEquivOfLe hzsv).symm
  exact hzbms.exists_le_sylow
theorem zot [Finite G] {p : ℕ} [Fact p.Prime] {A : Subgroup G}
    (hA : IsSCN₃ p A) :
    A ≠ ⊥ := by
  intro hbot
  have hprank_le : pRank A p ≤ 0 := by
    rw [zga]
    intro B hB
    have : Subsingleton A := by
      rw [hbot]
      infer_instance
    have hBcard : Nat.card B = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩
    rw [hBcard, Nat.log_one_right]
  have h3 : 3 ≤ pRank A p := hA.le_pRank
  omega
theorem zlm [Finite G]
    {M : Subgroup G} {p : ℕ} [Fact p.Prime]
    (P : Sylow p ↥M) {A : Subgroup ↥M}
    (hAP : A ≤ (P : Subgroup ↥M))
    (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M))) :
    A.map M.subtype ≠ ⊥ := by
  have hzbiu : A.subgroupOf (P : Subgroup ↥M) ≠ ⊥ :=
    zot (G := ↥(P : Subgroup ↥M)) hA
  intro hzbfz
  have hA_bot : A = ⊥ :=
    (Subgroup.map_eq_bot_iff_of_injective A M.subtype_injective).mp hzbfz
  have hzbga : A.subgroupOf (P : Subgroup ↥M) = ⊥ := by
    have hmap_bot : (A.subgroupOf (P : Subgroup ↥M)).map
        (P : Subgroup ↥M).subtype = ⊥ := by
      rw [Subgroup.map_subgroupOf_eq_of_le hAP, hA_bot]
    exact (Subgroup.map_eq_bot_iff_of_injective _ (P : Subgroup ↥M).subtype_injective).mp
      hmap_bot
  exact hzbiu hzbga
theorem zjx [Finite G]
    {M H : Subgroup G} {p : ℕ} [Fact p.Prime]
    (P : Sylow p ↥M) {A : Subgroup ↥M}
    (hAP : A ≤ (P : Subgroup ↥M))
    (hA : IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M)))
    (hAH : A.map M.subtype ≤ H) {R : Sylow p ↥(H ⊓ M)}
    (hA_R : (A.map M.subtype).subgroupOf (H ⊓ M) ≤
      (R : Subgroup ↥(H ⊓ M))) :
    (R : Subgroup ↥(H ⊓ M)) ≠ ⊥ := by
  have hzbiv : A.map M.subtype ≠ ⊥ :=
    zlm P hAP hA
  have hzsv : A.map M.subtype ≤ H ⊓ M :=
    le_inf hAH (Subgroup.map_subtype_le A)
  have hzbiw : (A.map M.subtype).subgroupOf (H ⊓ M) ≠ ⊥ := by
    intro hzbgb
    apply hzbiv
    have hmap_bot : ((A.map M.subtype).subgroupOf (H ⊓ M)).map
        (H ⊓ M).subtype = ⊥ := by
      rw [hzbgb, Subgroup.map_bot]
    rwa [Subgroup.map_subgroupOf_eq_of_le hzsv] at hmap_bot
  intro hR_bot
  exact hzbiw (le_bot_iff.mp (hA_R.trans (le_of_eq hR_bot)))
theorem zx [Finite G]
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
theorem zbg [Finite G]
    {p : ℕ} [Fact p.Prime] {H K : Subgroup G}
    (hKp : IsPGroup p K) (hKH : K ≤ H)
    (hmax : ∀ L : Subgroup G, IsPGroup p L → K ≤ L → L ≤ H →
      Nat.card ↥L ≤ Nat.card ↥K) :
    ¬ p ∣ (K.subgroupOf H).index := by
  intro hidx
  have hzvu : IsPGroup p (K.subgroupOf H) :=
    hKp.of_equiv (Subgroup.subgroupOfEquivOfLe hKH).symm
  obtain ⟨S, hKS⟩ := hzvu.exists_le_sylow
  have hS_ne : (S : Subgroup ↥H) ≠ K.subgroupOf H := by
    intro hS
    have hnot : ¬ p ∣ (K.subgroupOf H).index := by
      simpa [hS] using S.not_dvd_index
    exact hnot hidx
  have hzbcx : K.subgroupOf H < (S : Subgroup ↥H) :=
    lt_of_le_of_ne hKS (fun h => hS_ne h.symm)
  have hcard_lt : Nat.card ↥(K.subgroupOf H) < Nat.card ↥(S : Subgroup ↥H) := by
    have hss : (K.subgroupOf H : Set ↥H) ⊂ ((S : Subgroup ↥H) : Set ↥H) :=
      SetLike.coe_ssubset_coe.mpr hzbcx
    exact Set.Finite.card_lt_card (Set.toFinite ((S : Subgroup ↥H) : Set ↥H)) hss
  have hzbcy : K ≤ (S : Subgroup ↥H).map H.subtype := by
    rw [← Subgroup.map_subgroupOf_eq_of_le hKH]
    exact Subgroup.map_mono hKS
  have hzbmt : IsPGroup p ((S : Subgroup ↥H).map H.subtype) :=
    S.isPGroup'.map H.subtype
  have hzbcz : (S : Subgroup ↥H).map H.subtype ≤ H :=
    Subgroup.map_subtype_le _
  have hzut :
      Nat.card ↥((S : Subgroup ↥H).map H.subtype) ≤ Nat.card ↥K :=
    hmax _ hzbmt hzbcy hzbcz
  have hzbda :
      Nat.card ↥((S : Subgroup ↥H).map H.subtype) = Nat.card ↥(S : Subgroup ↥H) :=
    Subgroup.card_map_of_injective H.subtype_injective
  have hzrs : Nat.card ↥(K.subgroupOf H) = Nat.card ↥K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKH).toEquiv
  have hzuu : Nat.card ↥(S : Subgroup ↥H) ≤ Nat.card ↥(K.subgroupOf H) := by
    rw [← hzbda, hzrs]
    exact hzut
  exact (not_lt_of_ge hzuu) hcard_lt
theorem zcu [Finite G]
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
theorem zgn [Finite G]
    {M H : Subgroup G} {p : ℕ} [Fact p.Prime]
    (R : Sylow p ↥(H ⊓ M)) {L : Subgroup G}
    (hLp : IsPGroup p L)
    (hRL : (R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype ≤ L)
    (hLH : L ≤ H) (hLM : L ≤ M) :
    Nat.card ↥L ≤ Nat.card ↥((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) := by
  have hL_inf : L ≤ H ⊓ M := le_inf hLH hLM
  have hzbmu : IsPGroup p (L.subgroupOf (H ⊓ M)) :=
    hLp.of_equiv (Subgroup.subgroupOfEquivOfLe hL_inf).symm
  have hzbdb : (R : Subgroup ↥(H ⊓ M)) ≤ L.subgroupOf (H ⊓ M) := by
    intro x hx
    rw [Subgroup.mem_subgroupOf]
    exact hRL ⟨x, hx, rfl⟩
  have hzbdc : L.subgroupOf (H ⊓ M) = (R : Subgroup ↥(H ⊓ M)) :=
    R.is_maximal' hzbmu hzbdb
  have hzbdd : Nat.card ↥(L.subgroupOf (H ⊓ M)) = Nat.card ↥L :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hL_inf).toEquiv
  have hzbde :
      Nat.card ↥((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) =
        Nat.card ↥(R : Subgroup ↥(H ⊓ M)) :=
    Subgroup.card_map_of_injective (H ⊓ M).subtype_injective
  rw [← hzbdd, hzbdc, hzbde]
theorem zfp [Finite G]
    {M H : Subgroup G} {p : ℕ} [Fact p.Prime]
    (R : Sylow p ↥(H ⊓ M))
    (hzpn : Subgroup.normalizer
      (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) ≤ M) :
    ∀ L : Subgroup G, IsPGroup p L →
      (R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype ≤ L → L ≤ H →
      Nat.card ↥L ≤ Nat.card ↥((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) := by
  intro L hLp hRL hLH
  by_cases hzrh : L ≤ (R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype
  · exact Subgroup.card_le_of_le hzrh
  · have hzvv :
        (R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype < L :=
      lt_of_le_of_ne hRL (fun hEq => hzrh (le_of_eq hEq.symm))
    have hzqp := zcu hLp hzvv
    have hLN_p : IsPGroup p
        (L ⊓ Subgroup.normalizer
          (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) : Subgroup G) :=
      hLp.to_inf_left
    have hzua : L ⊓ Subgroup.normalizer
        (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) ≤ H :=
      inf_le_left.trans hLH
    have hzub : L ⊓ Subgroup.normalizer
        (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) ≤ M :=
      inf_le_right.trans hzpn
    have hzqf :=
      zgn R hLN_p hzqp.le hzua hzub
    have hcard_lt :
        Nat.card ↥((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) <
          Nat.card ↥(L ⊓ Subgroup.normalizer
            (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) : Subgroup G) := by
      have hss :
          (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype : Subgroup G) : Set G) ⊂
            ((L ⊓ Subgroup.normalizer
              (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) : Subgroup G) : Set G) :=
        SetLike.coe_ssubset_coe.mpr hzqp
      exact Set.Finite.card_lt_card (Set.toFinite
        ((L ⊓ Subgroup.normalizer
          (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) : Subgroup G) : Set G)) hss
    exact False.elim ((not_lt_of_ge hzqf) hcard_lt)
theorem zbt [Finite G]
    (hG : IsMinimalSimpleOdd G) {H : Subgroup G} (hH : H ∈ maximalSubgroups G)
    {K : Subgroup ↥H}
    (hZnorm : (((Od.BG.AppB.zCenterLOdd K).map H.subtype).subgroupOf H).Normal)
    (hZne : (Od.BG.AppB.zCenterLOdd K).map H.subtype ≠ ⊥) :
    Subgroup.normalizer (((Od.BG.AppB.zCenterLOdd K).map H.subtype) : Set G) = H :=
  zdp hG hH hZnorm hZne (Subgroup.map_subtype_le _)
noncomputable def sylowInfCard (p : ℕ) [Fact p.Prime] (K M : Subgroup G) : ℕ :=
  Nat.card ↥((default : Sylow p ↥(K ⊓ M)) : Subgroup ↥(K ⊓ M))
theorem zkc [Finite G]
    (p : ℕ) [Fact p.Prime] (K M : Subgroup G) (R : Sylow p ↥(K ⊓ M)) :
    sylowInfCard p K M = Nat.card ↥(R : Subgroup ↥(K ⊓ M)) := by
  unfold sylowInfCard
  rw [Sylow.card_eq_multiplicity (default : Sylow p ↥(K ⊓ M)),
    Sylow.card_eq_multiplicity R]
theorem zid [Finite G]
    {p : ℕ} [Fact p.Prime] {L M K : Subgroup G}
    (hKp : IsPGroup p K) (hKL : K ≤ L) (hKM : K ≤ M) :
    Nat.card ↥K ≤ sylowInfCard p L M := by
  have hK_inf : K ≤ L ⊓ M := le_inf hKL hKM
  have hzvu : IsPGroup p (K.subgroupOf (L ⊓ M)) :=
    hKp.of_equiv (Subgroup.subgroupOfEquivOfLe hK_inf).symm
  obtain ⟨S, hKS⟩ := hzvu.exists_le_sylow
  have hzrs : Nat.card ↥(K.subgroupOf (L ⊓ M)) = Nat.card ↥K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK_inf).toEquiv
  calc
    Nat.card ↥K = Nat.card ↥(K.subgroupOf (L ⊓ M)) := hzrs.symm
    _ ≤ Nat.card ↥(S : Subgroup ↥(L ⊓ M)) := Subgroup.card_le_of_le hKS
    _ = sylowInfCard p L M := (zkc p L M S).symm
theorem zer [Finite G]
    {p : ℕ} [Fact p.Prime] {L M K : Subgroup G}
    (hzpz : Subgroup.normalizer (K : Set G) ≤ L)
    (hbound : sylowInfCard p L M ≤ Nat.card ↥K) :
    ∀ T : Subgroup G, IsPGroup p T → K ≤ T → T ≤ M → Nat.card ↥T ≤ Nat.card ↥K := by
  intro T hTp hKT hTM
  by_cases hzbar : T ≤ K
  · exact Subgroup.card_le_of_le hzbar
  · have hzbmv : K < T :=
      lt_of_le_of_ne hKT (fun hEq => hzbar (le_of_eq hEq.symm))
    have hzbix := zcu hTp hzbmv
    have hTN_p : IsPGroup p (T ⊓ Subgroup.normalizer (K : Set G) : Subgroup G) :=
      hTp.to_inf_left
    have hzbiy : T ⊓ Subgroup.normalizer (K : Set G) ≤ L :=
      inf_le_right.trans hzpz
    have hzbiz : T ⊓ Subgroup.normalizer (K : Set G) ≤ M :=
      inf_le_left.trans hTM
    have hzww :
        Nat.card ↥(T ⊓ Subgroup.normalizer (K : Set G) : Subgroup G) ≤ Nat.card ↥K :=
      (zid hTN_p hzbiy hzbiz).trans hbound
    have hcard_lt :
        Nat.card ↥K < Nat.card ↥(T ⊓ Subgroup.normalizer (K : Set G) : Subgroup G) := by
      have hss : (K : Set G) ⊂ ((T ⊓ Subgroup.normalizer (K : Set G) : Subgroup G) : Set G) :=
        SetLike.coe_ssubset_coe.mpr hzbix
      exact Set.Finite.card_lt_card (Set.toFinite
        ((T ⊓ Subgroup.normalizer (K : Set G) : Subgroup G) : Set G)) hss
    exact False.elim ((not_lt_of_ge hzww) hcard_lt)
theorem zdu [Finite G]
    {p : ℕ} [Fact p.Prime] {L M K : Subgroup G}
    (hKp : IsPGroup p K) (hKM : K ≤ M)
    (hzpz : Subgroup.normalizer (K : Set G) ≤ L)
    (hbound : sylowInfCard p L M ≤ Nat.card ↥K) :
    ∃ R : Sylow p ↥M, (R : Subgroup ↥M).map M.subtype = K :=
  zx hKp hKM
    (zbg hKp hKM
      (zer hzpz hbound))
theorem zhs [Finite G]
    {p : ℕ} [Fact p.Prime] {K L : Subgroup G} (Q : Sylow p G)
    (hKcard : Nat.card ↥K = Nat.card ↥(Q : Subgroup G))
    (hLp : IsPGroup p L) :
    Nat.card ↥L ≤ Nat.card ↥K := by
  obtain ⟨S, hLS⟩ := hLp.exists_le_sylow
  calc
    Nat.card ↥L ≤ Nat.card ↥(S : Subgroup G) := Subgroup.card_le_of_le hLS
    _ = Nat.card ↥(Q : Subgroup G) := by
      rw [Sylow.card_eq_multiplicity S, Sylow.card_eq_multiplicity Q]
    _ = Nat.card ↥K := hKcard.symm
theorem zey [Finite G]
    {M H : Subgroup G} {p : ℕ} [Fact p.Prime]
    (R : Sylow p ↥(H ⊓ M))
    (hzbmw : Subgroup.normalizer
      (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) ≤ H) :
    ∀ L : Subgroup G, IsPGroup p L →
      (R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype ≤ L → L ≤ M →
      Nat.card ↥L ≤ Nat.card ↥((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) := by
  intro L hLp hRL hLM
  by_cases hzrh : L ≤ (R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype
  · exact Subgroup.card_le_of_le hzrh
  · have hzvv :
        (R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype < L :=
      lt_of_le_of_ne hRL (fun hEq => hzrh (le_of_eq hEq.symm))
    have hzqp := zcu hLp hzvv
    have hLN_p : IsPGroup p
        (L ⊓ Subgroup.normalizer
          (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) : Subgroup G) :=
      hLp.to_inf_left
    have hzua : L ⊓ Subgroup.normalizer
        (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) ≤ H :=
      inf_le_right.trans hzbmw
    have hzub : L ⊓ Subgroup.normalizer
        (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) ≤ M :=
      inf_le_left.trans hLM
    have hzqf :=
      zgn R hLN_p hzqp.le hzua hzub
    have hcard_lt :
        Nat.card ↥((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) <
          Nat.card ↥(L ⊓ Subgroup.normalizer
            (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) : Subgroup G) := by
      have hss :
          (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype : Subgroup G) : Set G) ⊂
            ((L ⊓ Subgroup.normalizer
              (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) : Subgroup G) : Set G) :=
        SetLike.coe_ssubset_coe.mpr hzqp
      exact Set.Finite.card_lt_card (Set.toFinite
        ((L ⊓ Subgroup.normalizer
          (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) : Subgroup G) : Set G)) hss
    exact False.elim ((not_lt_of_ge hzqf) hcard_lt)
theorem zfi
    {M H : Subgroup G} {p : ℕ} [Fact p.Prime] {A : Subgroup ↥M}
    (hAH : A.map M.subtype ≤ H) {R : Sylow p ↥(H ⊓ M)}
    (hA_R : (A.map M.subtype).subgroupOf (H ⊓ M) ≤
      (R : Subgroup ↥(H ⊓ M))) :
    A.map M.subtype ≤ (R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype := by
  intro x hx
  have hx_inf : x ∈ H ⊓ M := ⟨hAH hx, Subgroup.map_subtype_le A hx⟩
  let xinf : ↥(H ⊓ M) := ⟨x, hx_inf⟩
  have hx_sub : xinf ∈ (A.map M.subtype).subgroupOf (H ⊓ M) := by
    rw [Subgroup.mem_subgroupOf]
    exact hx
  exact ⟨xinf, hA_R hx_sub, rfl⟩
theorem zgi
    {M H : Subgroup G} {p : ℕ} [Fact p.Prime] {A : Subgroup ↥M}
    (hAH : A.map M.subtype ≤ H) {R : Sylow p ↥(H ⊓ M)}
    (hA_R : (A.map M.subtype).subgroupOf (H ⊓ M) ≤
      (R : Subgroup ↥(H ⊓ M))) :
    A.map M.subtype ≤
      Subgroup.normalizer (((R : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) :=
  (zfi hAH hA_R).trans Subgroup.le_normalizer
theorem zcr [Finite G]
    (hG : IsMinimalSimpleOdd G) {M K : Subgroup G} (hM : M ∈ maximalSubgroups G)
    (hKne : K ≠ ⊥) (hKM : K ≤ M) :
    ∃ L : Subgroup G, L ∈ maximalSubgroups G ∧ Subgroup.normalizer (K : Set G) ≤ L := by
  have : IsSimpleGroup G := hG.simple
  have hMco : IsCoatom M := zbn.mp hM
  have hzbgc : Subgroup.normalizer (K : Set G) ≠ ⊤ := by
    intro hN_top
    have hzpe : K.Normal := Subgroup.normalizer_eq_top_iff.mp hN_top
    rcases hzpe.eq_bot_or_eq_top with hK_bot | hK_top
    · exact hKne hK_bot
    · have htop_le_M : ⊤ ≤ M := by
        rw [← hK_top]
        exact hKM
      exact hMco.lt_top.ne (eq_top_iff.mpr htop_le_M)
  obtain ⟨L, hLco, hzpz⟩ :=
    (eq_top_or_exists_le_coatom (Subgroup.normalizer (K : Set G))).resolve_left hzbgc
  exact ⟨L, hLco, hzpz⟩
theorem zev [Finite G]
    [Fact (Od.Final.TRT G)] (hG : IsMinimalSimpleOdd G)
    {M : Subgroup G} (hM : M ∈ maximalSubgroups G) {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
    {A₀ : Subgroup G} (_hA₀ : isMaxElemAbelianIn p A₀ (fittingInG M))
    (_hm : 3 ≤ rank ↥A₀)
    (P : Sylow p ↥M) (hFp : IsPGroup p ↥(fittingInG M)) :
    (∃ Q : Sylow p G, (Q : Subgroup G) = (P : Subgroup ↥M).map M.subtype) ∧
    (∀ A : Subgroup ↥M, A ≤ (P : Subgroup ↥M) → IsSCN₃ p (A.subgroupOf (P : Subgroup ↥M)) →
      A.map M.subtype ≤ fittingInG M ∧ IsUniquelyMaximal (A.map M.subtype)) := by
  obtain ⟨Q, hQ⟩ := zcz hG hM hp P hFp
  refine ⟨⟨Q, hQ⟩, ?_⟩
  intro A hAP hA
  have hzyg : A.map M.subtype ∈ Od.BG.Ch2.S07.scn3Global p G :=
    zeh P hQ hAP hA
  have hCentM : Subgroup.centralizer (A.map M.subtype : Set G) ≤ M :=
    zbi hG hM hp P hFp hAP hA
  have hzbob :
      opiCoreInG ({p} : Set ℕ)ᶜ (Subgroup.centralizer (A.map M.subtype : Set G)) = ⊥ :=
    zg
      hG hM hp P hFp hAP hA
  have hHqBot : ∀ {q : ℕ} [Fact q.Prime], q ≠ p →
      ∀ {Y : Subgroup G}, Y ∈ hInvariant ⊤ (A.map M.subtype) {q} → Y = ⊥ := by
    intro q _ hq Y hY
    exact zbs
      hG hM hp P hFp hAP hA hq hY
  have hzbnq : ∀ {Y : Subgroup G},
      Y ∈ hInvariant ⊤ (A.map M.subtype) ({p} : Set ℕ)ᶜ → Y = ⊥ := by
    intro Y hY
    exact zr
      hG hM hp P hFp hAP hA hY
  have hAF : A.map M.subtype ≤ fittingInG M :=
    zd hG hM hp P hFp hAP hA
  refine ⟨hAF, ?_⟩
  have hzbas : A.map M.subtype ≤ M := hAF.trans (zbp M)
  have hzbgd : A.map M.subtype < ⊤ :=
    lt_of_le_of_lt hzbas (zbn.mp hM).lt_top
  by_contra hnotU
  obtain ⟨H, hH, hAH, hzbmx, hHmax⟩ :=
    zdf
      (H := A.map M.subtype) (M := M)
      (w := fun K : Subgroup G => sylowInfCard p K M)
      hzbgd hM hzbas hnotU
  have hHco : IsCoatom H := zbn.mp hH
  have hzrd : Group.IsSolvable ↥H := hG.zgv H hHco.lt_top
  have hzyh : opiCoreInG ({p} : Set ℕ)ᶜ H = ⊥ :=
    zcb
      hG hM hp P hFp hAP hA hAH
  have hp_dvd_G : p ∣ Nat.card G :=
    (Nat.mem_primeFactors.mp hp).2.1.trans (Subgroup.card_subgroup_dvd_card (fittingInG M))
  have hzbmy : ∀ R : Sylow p ↥H,
      (((Od.BG.AppB.zCenterLOdd (R : Subgroup ↥H)).map H.subtype).subgroupOf H).Normal := by
    intro R
    exact zj
      hG hp_dvd_G R hzrd hzyh
  obtain ⟨Rinf, hzvw⟩ := zgd P hAP hAH
  have hzsw : (Rinf : Subgroup ↥(H ⊓ M)) ≠ ⊥ :=
    zjx P hAP hA hAH hzvw
  have hzri :
      ((Od.BG.AppB.zCenterLOdd (Rinf : Subgroup ↥(H ⊓ M))).map
        (H ⊓ M).subtype) ≠ ⊥ := by
    have hZ_ne : Od.BG.AppB.zCenterLOdd (Rinf : Subgroup ↥(H ⊓ M)) ≠ ⊥ :=
      zfq Rinf.isPGroup' hzsw
    intro hzpw
    exact hZ_ne ((Subgroup.map_eq_bot_iff_of_injective _
      (H ⊓ M).subtype_injective).mp hzpw)
  have hzbdi :
      ((Od.BG.AppB.zCenterLOdd (Rinf : Subgroup ↥(H ⊓ M))).map
        (H ⊓ M).subtype) ≤
          (Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype :=
    zmw (H := H ⊓ M) (Rinf : Subgroup ↥(H ⊓ M))
  have hzuv :
      sylowInfCard p H M = Nat.card ↥(Rinf : Subgroup ↥(H ⊓ M)) :=
    zkc p H M Rinf
  have hzbdf : ∀ L : Subgroup G, L ∈ maximalSubgroups G →
      A.map M.subtype ≤ L → L ≠ M →
      sylowInfCard p L M ≤ Nat.card ↥(Rinf : Subgroup ↥(H ⊓ M)) := by
    intro L hL hAL hLM
    calc
      sylowInfCard p L M ≤ sylowInfCard p H M := hHmax L hL hAL hLM
      _ = Nat.card ↥(Rinf : Subgroup ↥(H ⊓ M)) := hzuv
  have hzbmz :
      A.map M.subtype ≤ (Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype :=
    zfi hAH hzvw
  have hztd : A.map M.subtype ≤
      Subgroup.normalizer (((Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) :=
    zgi hAH hzvw
  have hzqh :
      Subgroup.normalizer
          (((Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) ≤
        Subgroup.normalizer
          (((Od.BG.AppB.zCenterLOdd (Rinf : Subgroup ↥(H ⊓ M))).map
            (H ⊓ M).subtype) : Set G) :=
    zfw
      (H := H ⊓ M) (Rinf : Subgroup ↥(H ⊓ M))
  have hzbnf : A.map M.subtype ≤
      Subgroup.normalizer
        (((Od.BG.AppB.zCenterLOdd (Rinf : Subgroup ↥(H ⊓ M))).map
          (H ⊓ M).subtype) : Set G) :=
    hztd.trans hzqh
  have hzuc :
      (Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype ≠ ⊥ := by
    intro hzbdg
    exact hzsw
      ((Subgroup.map_eq_bot_iff_of_injective _
        (H ⊓ M).subtype_injective).mp hzbdg)
  have hzpq :
      (Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype ≤ M := by
    intro x hx
    rcases hx with ⟨xinf, -, rfl⟩
    exact xinf.2.2
  have hzrj :
      (Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype ≤ H := by
    intro x hx
    rcases hx with ⟨xinf, -, rfl⟩
    exact xinf.2.1
  have hzps :
      IsPGroup p ((Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) :=
    Rinf.isPGroup'.map (H ⊓ M).subtype
  have hztb :
      (¬ p ∣ (((Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype).subgroupOf H).index) →
        ∃ RinfH : Sylow p ↥H,
          (RinfH : Subgroup ↥H).map H.subtype =
            (Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype := by
    intro hidx
    exact zx
      hzps hzrj hidx
  have hzpm :
      (∀ L : Subgroup G, IsPGroup p L →
          (Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype ≤ L → L ≤ H →
          Nat.card ↥L ≤ Nat.card ↥((Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype)) →
        ∃ RinfH : Sylow p ↥H,
          (RinfH : Subgroup ↥H).map H.subtype =
            (Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype := by
    intro hmax
    exact hztb
      (zbg
        hzps hzrj hmax)
  have hzqj :
      Subgroup.normalizer
          (((Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) ≤ M →
        ∃ RinfH : Sylow p ↥H,
          (RinfH : Subgroup ↥H).map H.subtype =
            (Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype := by
    intro hzpn
    exact hzpm
      (zfp Rinf hzpn)
  obtain ⟨LRinf, hLRinf, hzpx⟩ :=
    zcr
      hG hM hzuc hzpq
  have hzzv : A.map M.subtype ≤ LRinf :=
    hztd.trans hzpx
  have hzyi : LRinf ≠ M →
      sylowInfCard p LRinf M ≤ Nat.card ↥(Rinf : Subgroup ↥(H ⊓ M)) := by
    intro hzzw
    exact hzbdf LRinf hLRinf hzzv hzzw
  have hzrt :
      Subgroup.normalizer
          (((Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) ≤ M ∨
        sylowInfCard p LRinf M ≤ Nat.card ↥(Rinf : Subgroup ↥(H ⊓ M)) := by
    by_cases hzte : LRinf = M
    · left
      simpa [hzte] using hzpx
    · right
      exact hzyi hzte
  have hzuw :
      (∃ RinfH : Sylow p ↥H,
          (RinfH : Subgroup ↥H).map H.subtype =
            (Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) ∨
        sylowInfCard p LRinf M ≤ Nat.card ↥(Rinf : Subgroup ↥(H ⊓ M)) := by
    rcases hzrt with hzpn | hbound
    · left
      exact hzqj hzpn
    · right
      exact hbound
  have hzux :
      sylowInfCard p LRinf M ≤ Nat.card ↥(Rinf : Subgroup ↥(H ⊓ M)) →
        ∃ RinfH : Sylow p ↥H,
          (RinfH : Subgroup ↥H).map H.subtype =
            (Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype := by
    intro hbound
    have hzvx :
        Nat.card ↥((Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) =
          Nat.card ↥(Rinf : Subgroup ↥(H ⊓ M)) :=
      Subgroup.card_map_of_injective (H ⊓ M).subtype_injective
    have hbound_amb :
        sylowInfCard p LRinf M ≤
          Nat.card ↥((Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) := by
      calc
        sylowInfCard p LRinf M ≤ Nat.card ↥(Rinf : Subgroup ↥(H ⊓ M)) := hbound
        _ = Nat.card ↥((Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) :=
          hzvx.symm
    obtain ⟨RM, hzvy⟩ :=
      zdu
        hzps hzpq hzpx hbound_amb
    have hzyj :
        Nat.card ↥((Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) =
          Nat.card ↥(Q : Subgroup G) := by
      calc
        Nat.card ↥((Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype)
            = Nat.card ↥(RM : Subgroup ↥M) := by
              rw [← hzvy, Subgroup.card_map_of_injective M.subtype_injective]
        _ = Nat.card ↥(P : Subgroup ↥M) := by
              rw [Sylow.card_eq_multiplicity RM, Sylow.card_eq_multiplicity P]
        _ = Nat.card ↥((P : Subgroup ↥M).map M.subtype) := by
              rw [Subgroup.card_map_of_injective M.subtype_injective]
        _ = Nat.card ↥(Q : Subgroup G) := by rw [hQ]
    exact hzpm fun L hLp _hRL _hLH =>
      zhs Q hzyj hLp
  have hzwx :
      ∃ RinfH : Sylow p ↥H,
        (RinfH : Subgroup ↥H).map H.subtype =
          (Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype := by
    rcases hzuw with hRinfH | hbound
    · exact hRinfH
    · exact hzux hbound
  obtain ⟨RinfH, hzbdh⟩ := hzwx
  have hzqq :
      (Od.BG.AppB.zCenterLOdd (RinfH : Subgroup ↥H)).map H.subtype =
        (Od.BG.AppB.zCenterLOdd (Rinf : Subgroup ↥(H ⊓ M))).map (H ⊓ M).subtype :=
    zfz hzbdh
  have hzuy :
      (Od.BG.AppB.zCenterLOdd (RinfH : Subgroup ↥H)).map H.subtype ≠ ⊥ := by
    intro hzpw
    exact hzri (by rw [← hzqq, hzpw])
  have hzry : Subgroup.normalizer
      (((Od.BG.AppB.zCenterLOdd (Rinf : Subgroup ↥(H ⊓ M))).map
        (H ⊓ M).subtype) : Set G) = H := by
    have hzvz : Subgroup.normalizer
        (((Od.BG.AppB.zCenterLOdd (RinfH : Subgroup ↥H)).map H.subtype) : Set G) = H :=
      zbt
        hG hH (hzbmy RinfH) hzuy
    simpa [hzqq] using hzvz
  have hzzx :
      Subgroup.normalizer
          (((Rinf : Subgroup ↥(H ⊓ M)).map (H ⊓ M).subtype) : Set G) ≤ H :=
    hzqh.trans (le_of_eq hzry)
  obtain ⟨RM, hzvy⟩ :=
    zx hzps hzpq
      (zbg hzps hzpq
        (zey Rinf hzzx))
  have hzzy : Group.IsSolvable ↥M := hG.zbd hM
  have hzyk : opiCoreInG ({p} : Set ℕ)ᶜ M = ⊥ :=
    zk (M := M) hp hFp
  have hzbna :
      (((Od.BG.AppB.zCenterLOdd (RM : Subgroup ↥M)).map M.subtype).subgroupOf M).Normal :=
    zj
      hG hp_dvd_G RM hzzy hzyk
  have hzrz :
      (Od.BG.AppB.zCenterLOdd (RM : Subgroup ↥M)).map M.subtype =
        (Od.BG.AppB.zCenterLOdd (Rinf : Subgroup ↥(H ⊓ M))).map (H ⊓ M).subtype :=
    zfz hzvy
  have hzyl :
      (Od.BG.AppB.zCenterLOdd (RM : Subgroup ↥M)).map M.subtype ≠ ⊥ := by
    intro hzpw
    exact hzri (by rw [← hzrz, hzpw])
  have hzwy : Subgroup.normalizer
      (((Od.BG.AppB.zCenterLOdd (Rinf : Subgroup ↥(H ⊓ M))).map
        (H ⊓ M).subtype) : Set G) = M := by
    have hzzz : Subgroup.normalizer
        (((Od.BG.AppB.zCenterLOdd (RM : Subgroup ↥M)).map M.subtype) : Set G) = M :=
      zbt hG hM hzbna hzyl
    simpa [hzrz] using hzzz
  exact hzbmx (hzry.symm.trans hzwy)
end Od.BG.Ch2.S08
end
section
namespace Od.BG.Ch2.S09
open Od.GroupTheory
open Od.Isaacs
open scoped Pointwise
variable {G : Type} [Group G]
theorem zin {H : Type*} [Group H] [Finite H]
    {p : ℕ} [Fact p.Prime] (hpos : 0 < pRank H p) :
    p ∈ (Nat.card H).primeFactors := by
  obtain ⟨E, hEea, hElog⟩ :=
    zl
      (G := H) (p := p) (n := 1) (by norm_num) hpos
  have hEp : IsPGroup p E := hEea.isPGroup
  have hp_dvd_E : p ∣ Nat.card E := by
    obtain ⟨n, hn⟩ := hEp.exists_card_eq
    have hnpos : 0 < n := by
      by_contra hn0
      have hn_zero : n = 0 := by omega
      rw [hn_zero, pow_zero] at hn
      rw [hn] at hElog
      norm_num at hElog
    rw [hn]
    exact dvd_pow_self p hnpos.ne'
  exact Nat.mem_primeFactors.mpr
    ⟨Fact.out, hp_dvd_E.trans (Subgroup.card_subgroup_dvd_card E), Nat.card_pos.ne'⟩
private theorem ziu [Finite G] {p : ℕ}
    {E H : Subgroup G} (hE : E.IsElementaryAbelian p) (hEH : E ≤ H) :
    ∃ A₀ : Subgroup G, E ≤ A₀ ∧ S08.isMaxElemAbelianIn p A₀ H := by
  obtain ⟨A₀, hEA₀, hA₀max⟩ :=
    Finite.exists_le_maximal
      (p := fun A₀ : Subgroup G => A₀.IsElementaryAbelian p ∧ A₀ ≤ H) ⟨hE, hEH⟩
  refine ⟨A₀, hEA₀, hA₀max.1.1, hA₀max.1.2, ?_⟩
  intro B hB hBH hA₀B
  exact le_antisymm (hA₀max.2 ⟨hB, hBH⟩ hA₀B) hA₀B
theorem zef [Finite G]
    {p : ℕ} [Fact p.Prime] {H : Subgroup G} (h3 : 3 ≤ pRank ↥H p) :
    ∃ A₀ : Subgroup G, S08.isMaxElemAbelianIn p A₀ H ∧ 3 ≤ rank ↥A₀ := by
  obtain ⟨E, hEea, hElog⟩ :=
    zl
      (G := ↥H) (p := p) (n := 3) (by norm_num) h3
  let EG : Subgroup G := E.map H.subtype
  have hEG_ea : EG.IsElementaryAbelian p := by
    change (E.map H.subtype).IsElementaryAbelian p
    exact Subgroup.IsElementaryAbelian.map H.subtype_injective hEea
  have hEGH : EG ≤ H := by
    change E.map H.subtype ≤ H
    exact Subgroup.map_subtype_le E
  obtain ⟨A₀, hEGA₀, hA₀max⟩ := ziu hEG_ea hEGH
  have hEGlog : 3 ≤ Nat.log p (Nat.card EG) := by
    change 3 ≤ Nat.log p (Nat.card (E.map H.subtype))
    rw [Subgroup.card_map_of_injective H.subtype_injective]
    exact hElog
  have h3EG : 3 ≤ pRank ↥EG p := hEGlog.trans hEG_ea.zlz
  have h3A₀p : 3 ≤ pRank ↥A₀ p :=
    h3EG.trans
      (zbw (f := Subgroup.inclusion hEGA₀)
        (Subgroup.inclusion_injective hEGA₀))
  exact ⟨A₀, hA₀max, h3A₀p.trans (zov (G := ↥A₀) p)⟩
theorem zdx [Finite G]
    [Fact (Od.Final.TRT G)]
    (hG : IsMinimalSimpleOdd G) {q : ℕ} [Fact q.Prime] {M : Subgroup G}
    (hM : M ∈ maximalSubgroups G) (hr : 3 ≤ pRank ↥(S08.fittingInG M) q)
    (hFp : IsPGroup q ↥(S08.fittingInG M)) :
    ∃ U D : Subgroup G, U ≤ S08.fittingInG M ∧ IsUniquelyMaximal U ∧
      (∀ a ∈ D, ∀ b ∈ D, a * b = b * a) ∧ (∀ a ∈ D, a ^ q = 1) ∧ q ^ 3 ≤ Nat.card D ∧
      ∀ u ∈ U, ∀ d ∈ D, d * u = u * d := by
  classical
  have hpF : q ∈ (Nat.card ↥(S08.fittingInG M)).primeFactors :=
    zin (H := ↥(S08.fittingInG M)) (p := q) (by omega)
  obtain ⟨A₀, hA₀max, hzbnb⟩ :=
    zef (H := S08.fittingInG M) hr
  ·
    have hFpM : IsPGroup q ((S08.fittingInG M).subgroupOf M) :=
      hFp.of_equiv (Subgroup.subgroupOfEquivOfLe (S08.zbp M)).symm
    obtain ⟨P, hFP⟩ := hFpM.exists_le_sylow
    have h3Fsub : 3 ≤ pRank ↥((S08.fittingInG M).subgroupOf M) q :=
      hr.trans
        (zbw
          (f := (Subgroup.subgroupOfEquivOfLe (S08.zbp M)).symm.toMonoidHom)
          (Subgroup.subgroupOfEquivOfLe (S08.zbp M)).symm.injective)
    have h3P : 3 ≤ pRank ↥(P : Subgroup ↥M) q :=
      h3Fsub.trans
        (zbw (f := Subgroup.inclusion hFP)
          (Subgroup.inclusion_injective hFP))
    have hp_dvd_G : q ∣ Nat.card G :=
      (Nat.mem_primeFactors.mp hpF).2.1.trans
        (Subgroup.card_subgroup_dvd_card (S08.fittingInG M))
    have hp_odd : Odd q := hG.odd.of_dvd_nat hp_dvd_G
    obtain ⟨Asc, hzboq⟩ :=
      Od.BG.Ch1.S05.zjq hp_odd P.isPGroup' h3P
    let A_M : Subgroup ↥M := Asc.map (P : Subgroup ↥M).subtype
    have hA_MP : A_M ≤ (P : Subgroup ↥M) := Subgroup.map_subtype_le Asc
    have hzbja : IsSCN₃ q (A_M.subgroupOf (P : Subgroup ↥M)) := by
      have htarget : A_M.subgroupOf (P : Subgroup ↥M) = Asc := by
        apply (Subgroup.map_subtype_inj (H := (P : Subgroup ↥M))).mp
        rw [Subgroup.map_subgroupOf_eq_of_le hA_MP]
      rwa [htarget]
    have h8 :=
      (S08.zev
        hG hM hpF hA₀max hzbnb P hFp).2 A_M hA_MP hzbja
    obtain ⟨E, hE, hEl⟩ := zl (G := ↥Asc) (p := q) (n := 3) (by norm_num) hzboq.2
    have hc : ∀ a b : ↥Asc, a * b = b * a := hzboq.1.isMulCommutative.is_comm.comm
    refine ⟨A_M.map M.subtype,
      ((E.map Asc.subtype).map (P : Subgroup ↥M).subtype).map M.subtype, h8.1, h8.2, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩ _ ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      simp only [← map_mul]
      rw [hc a b]
    · rintro _ ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
      have h1 : a ^ q = 1 := congrArg Subtype.val (hE.2 ⟨a, ha⟩)
      simp only [← map_pow, h1, map_one]
    · rw [Subgroup.card_map_of_injective M.subtype_injective,
        Subgroup.card_map_of_injective (P : Subgroup ↥M).subtype_injective,
        Subgroup.card_map_of_injective Asc.subtype_injective]
      exact Nat.pow_le_of_le_log Nat.card_pos.ne' hEl
    · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ _ ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      have h1 : Asc.subtype b * a = a * Asc.subtype b := congrArg Subtype.val (hc b ⟨a, ha⟩)
      simp only [← map_mul]
      rw [h1]
end Od.BG.Ch2.S09
end
section
open Subgroup Od.GroupTheory Od.BG Od.Isaacs Od.BG.Ch2
namespace Od.Final
theorem finalP (S : Type) [Group S] [Finite S] [IsSimpleGroup S] (hodd : Odd (Nat.card S))
    (hsol : ∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) (hnc : ∃ a b : S, a * b ≠ b * a)
    (hT : TRT S) :
∀ (M N : Subgroup S) (p : ℕ) (E : Subgroup S), IsCoatom M → N ≤ M →
    M ≤ normalizer (N : Set S) → Group.IsNilpotent N → p.Prime → E ≤ N →
    (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) → p ^ 3 ≤ Nat.card E →
    (∀ F : Subgroup S, F ≤ M → M ≤ normalizer (F : Set S) → Group.IsNilpotent F →
      IsPGroup p F) →
    ∃ U F D : Subgroup S, U ≤ F ∧ F ≤ M ∧ M ≤ normalizer (F : Set S) ∧ Group.IsNilpotent F ∧
      (∃! L : Subgroup S, IsCoatom L ∧ U ≤ L) ∧ (∀ a ∈ D, ∀ b ∈ D, a * b = b * a) ∧
      (∀ a ∈ D, a ^ p = 1) ∧ p ^ 3 ≤ Nat.card D ∧ ∀ u ∈ U, ∀ d ∈ D, d * u = u * d := by
  intro M N p E hM hNM hMN hN hp hEN h1 h2 h3 hF
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (TRT S) := ⟨hT⟩
  have hns : ¬ Group.IsSolvable S := by
    intro h
    obtain ⟨a, b, hab⟩ := hnc
    exact hab (IsSimpleGroup.comm_iff_isSolvable.2 h a b)
  have hG : IsMinimalSimpleOdd S := ⟨hodd, inferInstance, hns, fun M hM => hsol M hM.ne⟩
  have hnorm : M ≤ normalizer (S08.fittingInG M : Set S) := by
    have h1 := le_normalizer_map (H := Ch01.fitting ↥M) M.subtype
    have h2 : normalizer (Ch01.fitting ↥M : Set ↥M) = ⊤ := normalizer_eq_top _
    rw [h2, ← MonoidHom.range_eq_map, range_subtype] at h1
    exact h1
  have hnil : Group.IsNilpotent ↥(S08.fittingInG M) := by
    have := Ch01.fitting.isNilpotent (G := ↥M)
    exact Group.nilpotent_of_mulEquiv
      ((Ch01.fitting ↥M).equivMapOfInjective M.subtype M.subtype_injective)
  obtain ⟨U, D, hU, hU2, hD⟩ := S09.zdx hG hM
    (lt_cube hp (hEN.trans (le_fit hNM hMN hN)) h1 h2 h3)
    (hF _ (S08.zbp M) hnorm hnil)
  exact ⟨U, _, D, hU, S08.zbp M, hnorm, hnil, hU2.2, hD⟩
end Od.Final
end

theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro S _ _ _ hodd hsol hnc h
  exact Od.Final.finalP S hodd hsol hnc h
