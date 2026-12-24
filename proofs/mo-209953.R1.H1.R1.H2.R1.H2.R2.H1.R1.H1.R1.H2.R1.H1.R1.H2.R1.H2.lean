import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Theorem 8.1 of Bender and Glauberman, case of a Fitting subgroup that is not a p-group, for a minimal simple group of odd order.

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
namespace Od.BG.Ch1.S01
end Od.BG.Ch1.S01
namespace Od.BG.Ch1.S06
end Od.BG.Ch1.S06
namespace Od.BG.Ch2.S07
end Od.BG.Ch2.S07
namespace Od.BG.Ch2.S08
end Od.BG.Ch2.S08
namespace Od.BG.Ch2.S09
end Od.BG.Ch2.S09
namespace Od.GroupTheory
end Od.GroupTheory
namespace Od.Isaacs
end Od.Isaacs
namespace Od.Isaacs.Ch01
end Od.Isaacs.Ch01
namespace Od.Isaacs.Ch02
end Od.Isaacs.Ch02
namespace Od.Isaacs.Ch03
end Od.Isaacs.Ch03
namespace Od.Isaacs.Ch03.IsAInvariant
end Od.Isaacs.Ch03.IsAInvariant
namespace Od.Isaacs.Ch04
end Od.Isaacs.Ch04
namespace Od.Isaacs.Ch06
end Od.Isaacs.Ch06
section
namespace Od.GroupTheory
variable {G : Type*} [Group G]
def maximalSubgroups (G : Type*) [Group G] : Set (Subgroup G) :=
  {M | IsCoatom M}
def IsUniquelyMaximal (H : Subgroup G) : Prop :=
  H < ⊤ ∧ ∃! M : Subgroup G, IsCoatom M ∧ H ≤ M
@[simp]
theorem zcu {M : Subgroup G} : M ∈ maximalSubgroups G ↔ IsCoatom M :=
  Iff.rfl
namespace IsUniquelyMaximal
theorem zqo {H M : Subgroup G}
 (hH : H < ⊤) (hM : M ∈ maximalSubgroups G) (hHM : H ≤ M)
 (huniq : ∀ N : Subgroup G, N ∈ maximalSubgroups G → H ≤ N → N = M) :
 IsUniquelyMaximal H := by
  refine ⟨hH, ⟨M, ⟨hM, hHM⟩, ?_⟩⟩
  intro N hN
  exact huniq N hN.1 hN.2
end IsUniquelyMaximal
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
theorem zca (hG : IsMinimalSimpleOdd G) (M : Subgroup G) (hM : M < ⊤) :
 Group.IsSolvable M :=
  hG.properSolvable M hM
theorem zpp (hG : IsMinimalSimpleOdd G) {M : Subgroup G} (hM : IsCoatom M) :
 Group.IsSolvable M :=
  hG.zca M hM.lt_top
theorem zcl (hG : IsMinimalSimpleOdd G) {M : Subgroup G}
 (hM : M ∈ Od.GroupTheory.maximalSubgroups G) :
 Group.IsSolvable M :=
  hG.zpp (Od.GroupTheory.zcu.mp hM)
end IsMinimalSimpleOdd
end Od.BG
end
section
namespace Subgroup
variable {G : Type*} [Group G]
open scoped Pointwise
theorem zz (H K : Subgroup G) :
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
  have hzzm : Nat.card H = Nat.card (H ⧸ K.subgroupOf H) * Nat.card ↥(K.subgroupOf H) :=
    (K.subgroupOf H).card_eq_card_quotient_mul_card_subgroup
  have hKHinf : K.subgroupOf H = (H ⊓ K).subgroupOf H := by
    ext x
    simp only [mem_subgroupOf, mem_inf, and_iff_right x.property]
  have hker_card : Nat.card ↥(K.subgroupOf H) = Nat.card ↥(H ⊓ K) := by
    rw [hKHinf]
    exact Nat.card_congr (subgroupOfEquivOfLe (inf_le_left : H ⊓ K ≤ H)).toEquiv
  rw [hquot_img_card, hker_card] at hzzm
  rw [mul_assoc, ← hzzm, Nat.mul_comm]
def fixedPointsOfMulAut {A G : Type*} [Group A] [Group G] (φ : A →* MulAut G) :
    Subgroup G where
  carrier := {g | ∀ a : A, (φ a) g = g}
  one_mem' := fun a => map_one (φ a)
  mul_mem' := fun {x y} hx hy a => by rw [map_mul, hx, hy]
  inv_mem' := fun {x} hx a => by rw [map_inv, hx]
@[simp]
theorem zo {A G : Type*} [Group A] [Group G]
    {φ : A →* MulAut G} {g : G} :
    g ∈ fixedPointsOfMulAut φ ↔ ∀ a : A, (φ a) g = g := Iff.rfl
theorem zby {G : Type*} [Group G] [Finite G]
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
theorem zkq {G : Type*} [Group G] [Finite G]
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
theorem zoi {G : Type*} [Group G]
 {N H : Subgroup G} [N.Normal] (hCompl : N.IsComplement' H)
 (hzvo : ∀ n ∈ N, ∀ h ∈ H, n * h = h * n) :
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
          rw [hzvo n hn (h' * h * h'⁻¹) hy_in_H]
      _ = h' * h * h'⁻¹ := by group
  rw [heq]
  exact hy_in_H
theorem zka {G : Type*} [Group G]
 {B C : Subgroup G} [B.Normal] (hBC : B ≤ C)
 {K_GB : Subgroup (G ⧸ B)} (hK : K_GB ≤ C.map (QuotientGroup.mk' B)) :
 K_GB.comap (QuotientGroup.mk' B) ≤ C := by
  calc K_GB.comap (QuotientGroup.mk' B)
      ≤ (C.map (QuotientGroup.mk' B)).comap (QuotientGroup.mk' B) :=
        Subgroup.comap_mono hK
    _ = B ⊔ C := QuotientGroup.comap_map_mk' B C
    _ = C := by rw [sup_comm]; exact sup_of_le_left hBC
theorem znz {G : Type*} [Group G] [Finite G]
 {N : Subgroup G} [N.Normal] (h : N ≠ ⊤) : Nontrivial (G ⧸ N) := by
  rw [← Finite.one_lt_card_iff_nontrivial]
  change 1 < N.index
  exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr
    ⟨Subgroup.index_ne_zero_of_finite, mt Subgroup.index_eq_one.mp h⟩
theorem zmj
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
theorem zhh
 {E A M : Subgroup G} [E.Normal] (hEM : E ≤ M) (hMle : M ≤ E ⊔ A) :
 M = E ⊔ (M ⊓ A) := by
  rw [← zmj hEM]
  exact (inf_eq_left.mpr hMle).symm
end Subgroup
end
section
namespace Od.Isaacs.Ch01
open scoped IsMulCommutative
section
open scoped Pointwise
variable {G : Type*} [Group G]
def opCore (p : ℕ) (G : Type*) [Group G] : Subgroup G :=
  ⨅ P : Sylow p G, (P : Subgroup G)
@[simp]
theorem mem_opCore {p : ℕ} {x : G} :
 x ∈ opCore p G ↔ ∀ P : Sylow p G, x ∈ (P : Subgroup G) := by
  simp [opCore, Subgroup.mem_iInf]
theorem opCore_le {p : ℕ} (P : Sylow p G) : opCore p G ≤ (P : Subgroup G) :=
  iInf_le _ P
theorem zep (p : ℕ) [Fact p.Prime] (G : Type*) [Group G] :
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
theorem zmb {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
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
theorem zlz [Finite G] :
 Group.IsNilpotent G ↔
 ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), (↑P : Subgroup G).Normal :=
  Group.isNilpotent_of_finite_tfae.out 0 3
theorem Sylow.zdo [Finite G] [Group.IsNilpotent G]
 {p : ℕ} [Fact p.Prime] (P : Sylow p G) : (↑P : Subgroup G).Normal :=
  zlz.mp ‹_› p P
def fitting (G : Type*) [Group G] : Subgroup G :=
  ⨆ p : Nat.Primes, opCore (p : ℕ) G
theorem zjk (p : Nat.Primes) (G : Type*) [Group G] :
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
    exact (zjk p G) ((opCore.normal (p : ℕ) G).conj_mem x hx g)
  case one =>
    simp
  case mul =>
    intro x y hx hy
    have heq : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
    rw [heq]
    exact (fitting G).mul_mem hx hy
theorem zdf
 (N : Type*) [Group N] [Finite N] [Group.IsNilpotent N] :
 ⨆ p : (Nat.card N).primeFactors,
 ((default : Sylow (p : ℕ) N) : Subgroup N) = ⊤ := by
  classical
  have hnormal : ∀ {p : ℕ} [Fact p.Prime] (P : Sylow p N), P.Normal := fun P =>
    Sylow.zdo P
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
theorem zlg [Finite G] [Group.IsNilpotent G]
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
    rw [zdf G]
    exact trivial
  refine Subgroup.iSup_induction _ (C := fun x => x * z = z * x) hg_sup ?mem ?one ?mul
  · rintro ⟨r, hr⟩ x hx
    have hrprime : Fact r.Prime := ⟨Nat.prime_of_mem_primeFactors hr⟩
    by_cases hrp : r = p
    · subst p
      have hzsg : P.Normal := Sylow.zdo P
      have : Unique (Sylow r G) := Sylow.unique_of_normal P hzsg
      have hxP : x ∈ (P : Subgroup G) := by
        simpa [Subsingleton.elim (default : Sylow r G) P] using hx
      have hcomm := congrArg Subtype.val
        (Subgroup.mem_center_iff.mp hzp_center ⟨x, hxP⟩)
      simpa [hzp_eqG] using hcomm
    · have hzbgn : ((default : Sylow r G) : Subgroup G).Normal :=
        Sylow.zdo _
      have hzsg : (P : Subgroup G).Normal := Sylow.zdo P
      have hdisjoint : Disjoint ((default : Sylow r G) : Subgroup G) (P : Subgroup G) :=
        IsPGroup.disjoint_of_ne r p hrp _ _ (default : Sylow r G).isPGroup' P.isPGroup'
      exact (Subgroup.commute_of_normal_of_disjoint _ _ hzbgn hzsg hdisjoint _ _
        hx hzP).eq
  · simp
  · intro x y hx hy
    calc
      (x * y) * z = x * (y * z) := by group
      _ = x * (z * y) := by rw [hy]
      _ = (x * z) * y := by group
      _ = (z * x) * y := by rw [hx]
      _ = z * (x * y) := by group
theorem zlc [Finite G] [Group.IsNilpotent G]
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
  have hzyy : ZP ≤ Subgroup.center G := by
    dsimp [ZP]
    exact zlg P
  have hzbdn : IsPGroup p ZP := by
    dsimp [ZP]
    exact (P.isPGroup'.to_subgroup (Subgroup.center ↥(P : Subgroup G))).map
      (P : Subgroup G).subtype
  have hp_dvd_ZP : p ∣ Nat.card ↥ZP := by
    obtain ⟨n, hn⟩ := hzbdn.exists_card_eq
    have hn0 : n ≠ 0 := by
      intro hn0
      apply hZP_ne
      apply Subgroup.card_eq_one.mp
      rw [hn, hn0, pow_zero]
    rw [hn]
    exact dvd_pow_self p hn0
  exact Nat.mem_primeFactors.mpr ⟨Fact.out, hp_dvd_ZP.trans
    (Subgroup.card_dvd_of_le hzyy), Nat.card_pos.ne'⟩
theorem zcs [Finite G] {N : Subgroup G} [N.Normal]
 [Group.IsNilpotent N] : N ≤ fitting G := by
  have hsup : (⊤ : Subgroup N).map N.subtype = N := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  rw [← hsup, ← zdf N, Subgroup.map_iSup]
  refine iSup_le ?_
  rintro ⟨p, hp⟩
  have hp' : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hPN : (default : Sylow p N).Normal := Sylow.zdo _
  have : ((default : Sylow p N) : Subgroup N).Characteristic :=
    Sylow.characteristic_of_normal _ hPN
  have : (((default : Sylow p N) : Subgroup N).map N.subtype).Normal :=
    inferInstance
  have hpGroup : IsPGroup p (((default : Sylow p N) : Subgroup N).map N.subtype) :=
    (default : Sylow p N).2.map N.subtype
  calc ((default : Sylow p N) : Subgroup N).map N.subtype
      ≤ opCore p G := zmb hpGroup
    _ ≤ fitting G := zjk ⟨p, hp'.out⟩ G
theorem zkr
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
  have hzrj : L ≠ ⊥ := by
    rw [hL_def]
    exact Nat.find_min hex (by omega)
  have hzbcv : ⁅L, L⁆ = ⊥ := by
    rw [hL_def, ← derivedSeries_succ, hm_succ, hn_bot]
  have hzbcw : IsMulCommutative L := by
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at hzbcv
    refine ⟨⟨fun a b => ?_⟩⟩
    have ha_cent : (a : M) ∈ Subgroup.centralizer (L : Set M) := hzbcv a.property
    rw [Subgroup.mem_centralizer_iff] at ha_cent
    apply Subtype.ext
    exact (ha_cent b.val b.property).symm
  have hzrw : L.Normal := by
    rw [hL_def]
    exact derivedSeries_normal M m
  have hzbrn : Group.IsNilpotent ↥L := inferInstance
  have hzul : L ≤ fitting M := zcs
  intro hF_bot
  rw [hF_bot, le_bot_iff] at hzul
  exact hzrj hzul
theorem zlf [Finite G]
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
theorem zog [Finite G] :
 fitting G = ⨆ p : (Nat.card G).primeFactors, opCore (p : ℕ) G := by
  apply le_antisymm
  ·
    refine iSup_le (fun p => ?_)
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    by_cases hmem : (p : ℕ) ∈ (Nat.card G).primeFactors
    ·
      exact le_iSup (fun q : (Nat.card G).primeFactors => opCore (q : ℕ) G) ⟨p, hmem⟩
    ·
      rw [zlf hmem]
      exact bot_le
  ·
    refine iSup_le (fun p => ?_)
    have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
    exact zjk ⟨(p : ℕ), hp⟩ G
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
      (zep p₁ G) (zep p₂ G)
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
      (zep p₁ G) (zep p₂ G)
  have hrange : f.range = fitting G := by
    rw [hf, Subgroup.noncommPiCoprod_range, ← zog]
  let e : (∀ p : ps, opCore (p : ℕ) G) ≃* fitting G :=
    (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hrange)
  have hnilp : ∀ p : ps, Group.IsNilpotent (opCore (p : ℕ) G) := by
    rintro ⟨p, hp⟩
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    exact (zep p G).isNilpotent
  have : ∀ p : ps, Group.IsNilpotent (opCore (p : ℕ) G) := hnilp
  have : Group.IsNilpotent (∀ p : ps, opCore (p : ℕ) G) := Group.isNilpotent_pi
  exact Group.nilpotent_of_mulEquiv e
theorem zns [Finite G] {M : Subgroup G} [M.Normal] :
 (fitting ↥M).map M.subtype ≤ fitting G := by
  have : Finite ↥M := inferInstance
  have : Group.IsNilpotent ↥(fitting (↥M : Type _)) := fitting.isNilpotent
  have hNilp : Group.IsNilpotent ↥((fitting ↥M).map M.subtype) :=
    Group.nilpotent_of_mulEquiv (Subgroup.equivMapOfInjective (fitting ↥M) M.subtype
      M.subtype_injective)
  exact zcs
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
namespace IsPGroup
variable {p : ℕ} {G : Type*} [Group G]
open scoped Pointwise
private theorem zmz {p k : ℕ} [Fact p.Prime] (hk : 0 < k) :
 orderOf (Multiplicative.ofAdd ((p ^ (k - 1) : ℕ) : ZMod (p ^ k))) = p := by
  rw [orderOf_ofAdd_eq_addOrderOf]
  rw [ZMod.addOrderOf_coe (p ^ (k - 1)) (pow_ne_zero k (Fact.out : p.Prime).ne_zero)]
  rw [Nat.gcd_eq_right (pow_dvd_pow p (Nat.sub_le k 1))]
  have hpow : p ^ k = p ^ (k - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hpow]
  exact Nat.mul_div_right _ (pow_pos (Fact.out : p.Prime).pos _)
private theorem zhp {p n k : ℕ} [Fact p.Prime]
 (hn : n = p ^ k) (hk : 0 < k) :
 orderOf (Multiplicative.ofAdd ((p ^ (k - 1) : ℕ) : ZMod n)) = p := by
  subst n
  exact zmz (p := p) (k := k) hk
private theorem zoq
 {ι : Type*} [Subsingleton ι]
 {M : ι → Type*} [∀ i, Group (M i)] [∀ i, IsCyclic (M i)] :
 IsCyclic (∀ i, M i) := by
  by_cases hι : Nonempty ι
  · classical
    rcases hι with ⟨i⟩
    have : Unique ι := uniqueOfSubsingleton i
    let e : (∀ i, M i) ≃* M default :=
      { toEquiv := Equiv.piUnique M
        map_mul' := fun _ _ => rfl }
    exact e.isCyclic.mpr inferInstance
  · have : IsEmpty ι := ⟨fun i => hι ⟨i⟩⟩
    exact isCyclic_of_subsingleton
theorem zkn
 [Finite G] [IsMulCommutative G] [Fact p.Prime] (hG : IsPGroup p G)
 (hzbml : ∀ K L : Subgroup G, Nat.card K = p → Nat.card L = p → K = L) :
 IsCyclic G := by
  classical
  obtain ⟨ι, _, n, hn_gt, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  let T := (i : ι) → Multiplicative (ZMod (n i))
  have hn_pow : ∀ i : ι, ∃ k, n i = p ^ k := by
    intro i
    let gen : T := Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod (n i)))
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hG) (e.symm gen)
    refine ⟨k, ?_⟩
    have horder : orderOf (e.symm gen) = n i := by
      rw [← e.orderOf_eq (e.symm gen)]
      simp [gen, orderOf_piMulSingle, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    exact horder.symm.trans hk
  have hι_sub : Subsingleton ι := by
    by_contra hnot
    have : Nontrivial ι := not_subsingleton_iff_nontrivial.mp hnot
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    obtain ⟨ki, hki⟩ := hn_pow i
    obtain ⟨kj, hkj⟩ := hn_pow j
    have hki_pos : 0 < ki := by
      cases ki with
      | zero =>
          have : 1 < (1 : ℕ) := by simpa [hki] using hn_gt i
          omega
      | succ ki => exact Nat.succ_pos _
    have hkj_pos : 0 < kj := by
      cases kj with
      | zero =>
          have : 1 < (1 : ℕ) := by simpa [hkj] using hn_gt j
          omega
      | succ kj => exact Nat.succ_pos _
    let ai : Multiplicative (ZMod (n i)) :=
      Multiplicative.ofAdd ((p ^ (ki - 1) : ℕ) : ZMod (n i))
    let aj : Multiplicative (ZMod (n j)) :=
      Multiplicative.ofAdd ((p ^ (kj - 1) : ℕ) : ZMod (n j))
    have hai_order : orderOf ai = p := by
      simpa [ai] using
        zhp (p := p) (n := n i) (k := ki) hki hki_pos
    have haj_order : orderOf aj = p := by
      simpa [aj] using
        zhp (p := p) (n := n j) (k := kj) hkj hkj_pos
    let xi : T := Pi.mulSingle i ai
    let xj : T := Pi.mulSingle j aj
    have hxi_order : orderOf xi = p := by
      simpa [xi, hai_order] using
        (orderOf_piMulSingle
          (M := fun t : ι => Multiplicative (ZMod (n t))) (i := i) (g := ai))
    have hxj_order : orderOf xj = p := by
      simpa [xj, haj_order] using
        (orderOf_piMulSingle
          (M := fun t : ι => Multiplicative (ZMod (n t))) (i := j) (g := aj))
    let Xi : Subgroup G := Subgroup.zpowers (e.symm xi)
    let Xj : Subgroup G := Subgroup.zpowers (e.symm xj)
    have hzbjp : Nat.card Xi = p := by
      rw [show Xi = Subgroup.zpowers (e.symm xi) from rfl, Nat.card_zpowers]
      rw [← e.orderOf_eq (e.symm xi)]
      simpa using hxi_order
    have hzbjq : Nat.card Xj = p := by
      rw [show Xj = Subgroup.zpowers (e.symm xj) from rfl, Nat.card_zpowers]
      rw [← e.orderOf_eq (e.symm xj)]
      simpa using hxj_order
    have hXiXj : Xi = Xj := hzbml Xi Xj hzbjp hzbjq
    have hmem : e.symm xi ∈ Subgroup.zpowers (e.symm xj) := by
      have hmemXj : e.symm xi ∈ Xj := by
        rw [← hXiXj]
        exact Subgroup.mem_zpowers _
      simpa [Xj] using hmemXj
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hxi_eq : xi = xj ^ m := by
      have := congrArg e hm
      simpa using this.symm
    have hai_ne_one : ai ≠ 1 := by
      intro hai
      have hai_order_one : orderOf ai = 1 := by simp [hai]
      exact (Fact.out : p.Prime).ne_one (hai_order.symm.trans hai_order_one)
    apply hai_ne_one
    have hcoord := congrFun hxi_eq i
    have hxj_i : xj i = 1 := by
      simp [xj, hij]
    have hpow_i : (xj ^ m) i = 1 := by
      rw [Pi.pow_apply, hxj_i]
      simp
    calc
      ai = xi i := by simp [xi]
      _ = (xj ^ m) i := hcoord
      _ = 1 := hpow_i
  have htarget : IsCyclic T := by
    have : Subsingleton ι := hι_sub
    exact zoq
  exact e.isCyclic.mpr htarget
private theorem zod {H : Subgroup G} (hH : H ≤ Subgroup.center G) :
 H.Normal := by
  refine ⟨fun n hn g => ?_⟩
  have hn_center : n ∈ Subgroup.center G := hH hn
  have hgn : g * n = n * g := Subgroup.mem_center_iff.mp hn_center g
  have hconj : g * n * g⁻¹ = n := by
    calc
      g * n * g⁻¹ = n * g * g⁻¹ := by rw [hgn]
      _ = n := by simp
  rwa [hconj]
theorem zlp
 [Finite G] [Fact p.Prime] (hG : IsPGroup p G) [Nontrivial G] :
 ∃ Z : Subgroup G, Z ≤ Subgroup.center G ∧ Nat.card Z = p := by
  have hzro : Nontrivial (Subgroup.center G) := hG.center_nontrivial
  have hztb : 1 < Nat.card (Subgroup.center G) :=
    Finite.one_lt_card_iff_nontrivial.mpr hzro
  have hzxc : IsPGroup p (Subgroup.center G) := hG.to_subgroup _
  have hp_dvd_center : p ∣ Nat.card (Subgroup.center G) := by
    obtain ⟨n, hn⟩ := (IsPGroup.iff_card).mp hzxc
    rw [hn] at hztb ⊢
    have hn_pos : 0 < n := by
      cases n with
      | zero =>
          simp at hztb
      | succ n =>
          exact Nat.succ_pos n
    exact dvd_pow_self p hn_pos.ne'
  obtain ⟨z, hz_order⟩ :=
    exists_prime_orderOf_dvd_card' (G := Subgroup.center G) p hp_dvd_center
  let Z : Subgroup G := Subgroup.zpowers (z : G)
  have hzrz : Z ≤ Subgroup.center G := Subgroup.zpowers_le.mpr z.2
  have hztl : Nat.card Z = p := by
    rw [show Z = Subgroup.zpowers (z : G) from rfl, Nat.card_zpowers]
    exact (Subgroup.orderOf_coe z).trans hz_order
  exact ⟨Z, hzrz, hztl⟩
theorem zer
 [Finite G] [Fact p.Prime] (hG : IsPGroup p G)
 {K L : Subgroup G} (hzsr : Nat.card K = p) (hzxd : Nat.card L = p)
 (hKL_ne : K ≠ L) :
 ∃ E : Subgroup G, Od.GroupTheory.IsElementaryAbelian p E ∧ Nat.card E = p ^ 2 := by
  classical
  have : Nontrivial K := by
    apply Finite.one_lt_card_iff_nontrivial.mp
    rw [hzsr]
    exact (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk_ne⟩ := exists_ne (1 : K)
  have : Nontrivial G := ⟨⟨(k : G), 1, fun hk => hk_ne (Subtype.ext hk)⟩⟩
  obtain ⟨Z, hzrz, hztl⟩ := hG.zlp
  let U : Subgroup G := if Z = K then L else K
  have hztm : Nat.card U = p := by
    by_cases hZK : Z = K
    · simp [U, hZK, hzxd]
    · simp [U, hZK, hzsr]
  have hZU_ne : Z ≠ U := by
    by_cases hZK : Z = K
    · simp [U, hZK, hKL_ne]
    · simp [U, hZK]
  have hzbjr : Z ⊓ U = ⊥ := by
    have hzbjs : Nat.card (Z ⊓ U : Subgroup G) ∣ p := by
      rw [← hztm]
      exact Subgroup.card_dvd_of_le inf_le_right
    rcases (Nat.dvd_prime Fact.out).mp hzbjs with hztc | hztc
    · exact Subgroup.eq_bot_of_card_eq _ hztc
    · exfalso
      have hzbgo : Z ⊓ U = Z :=
        Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hztc, hztl])
      have hzbgp : Z ⊓ U = U :=
        Subgroup.eq_of_le_of_card_ge inf_le_right (by rw [hztc, hztm])
      exact hZU_ne (hzbgo.symm.trans hzbgp)
  have hzbqz : Z.Normal := zod hzrz
  let E : Subgroup G := Z ⊔ U
  have hzxe : Nat.card E = p ^ 2 := by
    have hcard := Subgroup.zz Z U
    rw [← Subgroup.normal_mul Z U, hzbjr, Subgroup.card_bot, hztl, hztm, mul_one] at hcard
    simpa [E, pow_two] using hcard
  have hE_set : (E : Set G) = (Z : Set G) * (U : Set G) := by
    simpa [E] using (Subgroup.normal_mul Z U)
  have hZ_pow : ∀ z ∈ Z, z ^ p = 1 := by
    intro z hz
    have hz_pow := pow_card_eq_one' (G := Z) (x := (⟨z, hz⟩ : Z))
    have hz_pow_coe := congrArg Subtype.val hz_pow
    simpa [hztl] using hz_pow_coe
  have hU_pow : ∀ u ∈ U, u ^ p = 1 := by
    intro u hu
    have hu_pow := pow_card_eq_one' (G := U) (x := (⟨u, hu⟩ : U))
    have hu_pow_coe := congrArg Subtype.val hu_pow
    simpa [hztm] using hu_pow_coe
  have hztn : ∀ z ∈ Z, ∀ g : G, z * g = g * z := by
    intro z hz g
    exact (Subgroup.mem_center_iff.mp (hzrz hz) g).symm
  have hzbmm : ∀ u₁ ∈ U, ∀ u₂ ∈ U, u₁ * u₂ = u₂ * u₁ := by
    have : IsCyclic U := isCyclic_of_prime_card hztm
    let : CommGroup U := IsCyclic.commGroup
    intro u₁ hu₁ u₂ hu₂
    have hcomm : (⟨u₁, hu₁⟩ : U) * ⟨u₂, hu₂⟩ = ⟨u₂, hu₂⟩ * ⟨u₁, hu₁⟩ :=
      mul_comm _ _
    exact congrArg Subtype.val hcomm
  refine ⟨E, ?_, hzxe⟩
  constructor
  · intro x y
    obtain ⟨zx, hzx, ux, hux, hx_prod⟩ : ∃ zx ∈ Z, ∃ ux ∈ U, zx * ux = (x : G) := by
      have hx_mem : (x : G) ∈ (Z : Set G) * (U : Set G) := by
        rw [← hE_set]
        exact x.2
      simpa only [Set.mem_mul, SetLike.mem_coe] using hx_mem
    obtain ⟨zy, hzy, uy, huy, hy_prod⟩ : ∃ zy ∈ Z, ∃ uy ∈ U, zy * uy = (y : G) := by
      have hy_mem : (y : G) ∈ (Z : Set G) * (U : Set G) := by
        rw [← hE_set]
        exact y.2
      simpa only [Set.mem_mul, SetLike.mem_coe] using hy_mem
    apply Subtype.ext
    change (x : G) * (y : G) = (y : G) * (x : G)
    rw [← hx_prod, ← hy_prod]
    have hux_zy : Commute ux zy := (hztn zy hzy ux).symm
    have hzx_zy : Commute zx zy := hztn zx hzx zy
    have hux_uy : Commute ux uy := hzbmm ux hux uy huy
    have hzx_uy : Commute zx uy := hztn zx hzx uy
    calc
      (zx * ux) * (zy * uy) = zx * ux * (zy * uy) := by rw [mul_assoc]
      _ = zx * zy * (ux * uy) := hux_zy.mul_mul_mul_comm zx uy
      _ = zy * zx * (uy * ux) := by rw [hzx_zy.eq, hux_uy.eq]
      _ = zy * uy * (zx * ux) := hzx_uy.mul_mul_mul_comm zy ux
      _ = (zy * uy) * (zx * ux) := by rw [mul_assoc]
  · intro x
    obtain ⟨z, hz, u, hu, hx_prod⟩ : ∃ z ∈ Z, ∃ u ∈ U, z * u = (x : G) := by
      have hx_mem : (x : G) ∈ (Z : Set G) * (U : Set G) := by
        rw [← hE_set]
        exact x.2
      simpa only [Set.mem_mul, SetLike.mem_coe] using hx_mem
    apply Subtype.ext
    change ((x : G) ^ p) = 1
    rw [← hx_prod]
    have hzu : Commute z u := hztn z hz u
    rw [hzu.mul_pow, hZ_pow z hz, hU_pow u hu, one_mul]
end IsPGroup
namespace Subgroup
variable {G : Type*} [Group G]
def IsElementaryAbelian (H : Subgroup G) (p : ℕ) : Prop :=
  Od.GroupTheory.IsElementaryAbelian p ↥H
theorem IsElementaryAbelian.map {p : ℕ} {N : Type*} [Group N] {H : Subgroup G}
 {f : G →* N} (hf : Function.Injective f) (hH : H.IsElementaryAbelian p) :
 (H.map f).IsElementaryAbelian p :=
  Od.GroupTheory.IsElementaryAbelian.of_mulEquiv
    (Subgroup.equivMapOfInjective H f hf) hH
theorem IsElementaryAbelian.zqx {p : ℕ} [Fact p.Prime] {H : Subgroup G}
 [Finite H] (hH : Nat.card H = p) :
 H.IsElementaryAbelian p := by
  have hHcyc : IsCyclic H := isCyclic_of_prime_card hH
  constructor
  · have : IsCyclic H := hHcyc
    let : CommGroup H := IsCyclic.commGroup
    intro x y
    exact mul_comm x y
  · intro x
    have hx := pow_card_eq_one' (G := H) (x := x)
    simpa [hH] using hx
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
theorem IsComplement'.zpe {N K U : Subgroup G} [N.Normal]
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
private theorem zon (N U : Subgroup G) :
 Function.Injective (subgroupOfInclToN N U) := by
  intro x y h
  exact Subtype.ext (Subtype.ext (congrArg (fun t : N => (t : G)) h))
instance subgroupOf_isSolvable_of_isSolvable (N U : Subgroup G) [Group.IsSolvable N] :
    Group.IsSolvable (N.subgroupOf U) :=
  Group.isSolvable_of_isSolvable_injective (zon N U)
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
private theorem zic {U K : Subgroup G} (hKU : K ≤ U) :
 (K.subgroupOf U).map U.subtype = K := by
  rw [subgroupOf, Subgroup.map_comap_eq, Subgroup.range_subtype, inf_of_le_right hKU]
omit [Finite G] in
private theorem zpx {U : Subgroup G} (n' : ↥U) :
 U.subtype.comp ((MulAut.conj n').toMonoidHom) =
 ((MulAut.conj (n'.val : G)).toMonoidHom).comp U.subtype := by
  ext ⟨x, hx⟩
  rfl
omit [Finite G] in
private theorem zkb {U : Subgroup G} (n' : ↥U) (K : Subgroup G)
 (hKU : K ≤ U) :
 ((K.subgroupOf U).map (MulAut.conj n').toMonoidHom).map U.subtype =
 K.map (MulAut.conj (n'.val : G)).toMonoidHom := by
  rw [Subgroup.map_map, zpx, ← Subgroup.map_map, zic hKU]
private theorem znc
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
  have hztw : Nat.card (N.subgroupOf U) ∣ Nat.card N :=
    Subgroup.card_comap_dvd_of_injective N U.subtype U.subtype_injective
  have hzbbe : (N.subgroupOf U).index ∣ N.index :=
    Subgroup.relIndex_dvd_index_of_normal N U
  have h_cop : Nat.Coprime (Nat.card (N.subgroupOf U)) (N.subgroupOf U).index :=
    (h1.coprime_dvd_left hztw).coprime_dvd_right hzbbe
  have h_solv : Group.IsSolvable (N.subgroupOf U) ∨ Group.IsSolvable (↥U ⧸ N.subgroupOf U) := by
    rcases hSolv with h | h
    · left; have := h; infer_instance
    · right; have := h; infer_instance
  have hK_U : IsComplement' (N.subgroupOf U) (K.subgroupOf U) := hK.zpe hKU
  have hK'_U : IsComplement' (N.subgroupOf U) (K'.subgroupOf U) := hK'.zpe hK'U
  obtain ⟨n', hn'_mem, hconj⟩ := ih ↥U hcard_lt h_cop h_solv hK_U hK'_U
  refine ⟨n'.val, hn'_mem, ?_⟩
  have hpush : ((K.subgroupOf U).map (MulAut.conj n').toMonoidHom).map U.subtype =
               (K'.subgroupOf U).map U.subtype := by rw [hconj]
  rw [zkb n' K hKU, zic hK'U] at hpush
  exact hpush
omit [Finite G] in
private theorem zqq {L : Subgroup G} [L.Normal] (g : G) :
 (QuotientGroup.mk' L).comp (MulAut.conj g).toMonoidHom =
 ((MulAut.conj (QuotientGroup.mk g : G ⧸ L)).toMonoidHom).comp (QuotientGroup.mk' L) := by
  ext x
  change (QuotientGroup.mk (g * x * g⁻¹) : G ⧸ L) =
       (QuotientGroup.mk g) * (QuotientGroup.mk x) * (QuotientGroup.mk g)⁻¹
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
private theorem zpq
 (h1 : Nat.Coprime (Nat.card N) N.index)
 (hSolv : Group.IsSolvable N ∨ Group.IsSolvable (G ⧸ N))
 (ih : IH G)
 {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K')
 {L : Subgroup G} [L.Normal] (hzrj : L ≠ ⊥) :
 ∃ g : G, g ∈ N ∧ (K.map (MulAut.conj g).toMonoidHom) ⊔ L = K' ⊔ L := by
  have hcard_lt := Subgroup.zkq hzrj
  have hzbjt : Nat.Coprime (Nat.card N) (Nat.card K) := by
    rw [show Nat.card K = N.index from hK.symm.index_eq_card.symm]
    exact h1
  have hzbgq : Nat.Coprime (Nat.card N) (Nat.card K') := by
    rw [show Nat.card K' = N.index from hK'.symm.index_eq_card.symm]
    exact h1
  have hK_q : IsComplement' (N.map (QuotientGroup.mk' L)) (K.map (QuotientGroup.mk' L)) :=
    hK.map_mk' hzbjt L
  have hK'_q : IsComplement' (N.map (QuotientGroup.mk' L)) (K'.map (QuotientGroup.mk' L)) :=
    hK'.map_mk' hzbgq L
  have hzbmn : Nat.Coprime (Nat.card (N.map (QuotientGroup.mk' L)))
                  (N.map (QuotientGroup.mk' L)).index :=
    (h1.coprime_dvd_left (Subgroup.card_map_dvd _ _)).coprime_dvd_right
      (N.index_map_dvd (QuotientGroup.mk'_surjective L))
  have hzbju : Group.IsSolvable (N.map (QuotientGroup.mk' L)) ∨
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
  obtain ⟨x, hx_mem, hx_conj⟩ := ih (G ⧸ L) hcard_lt hzbmn hzbju hK_q hK'_q
  obtain ⟨g, hg_N, hg_eq⟩ := Subgroup.mem_map.mp hx_mem
  refine ⟨g, hg_N, ?_⟩
  have key : (K.map (MulAut.conj g).toMonoidHom).map (QuotientGroup.mk' L) =
             K'.map (QuotientGroup.mk' L) := by
    rw [Subgroup.map_map, zqq, ← Subgroup.map_map]
    rw [show (QuotientGroup.mk g : G ⧸ L) = x from hg_eq]
    exact hx_conj
  have heq := (Subgroup.map_eq_map_iff (f := QuotientGroup.mk' L)).mp key
  rwa [QuotientGroup.ker_mk'] at heq
omit [Finite G] in
private theorem zfr
 {N L : Subgroup G} [N.Normal] [L.Normal] (hL_le : L ≤ N) (hL_ne : L ≠ ⊥)
 (hL_min : ∀ L' : Subgroup G, L'.Normal → L' ≤ L → L' ≠ ⊥ → L' = L)
 (hzrx : Group.IsSolvable N) : IsMulCommutative L := by
  have hzbrg : Group.IsSolvable N := hzrx
  have hzbmo : ⁅L, L⁆ ≤ L := Subgroup.commutator_le_self L
  have hzbbf : (⁅L, L⁆ : Subgroup G).Normal := Subgroup.commutator_normal L L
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
    have h_eq : (⁅L, L⁆ : Subgroup G) = L := hL_min _ hzbbf hzbmo h
    have hzbmp : Group.IsSolvable L := by
      have : Group.IsSolvable (L.subgroupOf N) := inferInstance
      let e := (subgroupOfEquivOfLe hL_le).symm
      exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
    have hzbdo : (⁅(⊤ : Subgroup ↥L), ⊤⁆ : Subgroup ↥L).map L.subtype = ⁅L, L⁆ := by
      rw [Subgroup.map_commutator, ← L.subtype.range_eq_map, Subgroup.range_subtype]
    have hzbbg : (⁅(⊤ : Subgroup ↥L), ⊤⁆ : Subgroup ↥L).map L.subtype = L.subtype.range := by
      rw [hzbdo, h_eq, Subgroup.range_subtype]
    have hzbdp : (⁅(⊤ : Subgroup ↥L), ⊤⁆ : Subgroup ↥L) = ⊤ := by
      have := Subgroup.map_eq_range_iff.mp hzbbg
      rw [show L.subtype.ker = ⊥ from L.ker_subtype] at this
      exact codisjoint_bot.mp this
    have hzbjv : ∀ n, derivedSeries L n = ⊤ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [derivedSeries_succ]; rw [ih]; exact hzbdp
    have : Nontrivial ↥L := (Subgroup.bot_or_nontrivial L).resolve_left hL_ne
    obtain ⟨n, hn⟩ := hzbmp.solvable
    rw [hzbjv] at hn
    exact bot_lt_top.ne' hn
omit [Finite G] in
private theorem zlv
 {L : Subgroup G} [Finite G] [L.Normal] [Group.IsSolvable L]
 (hL_ne : L ≠ ⊥)
 (hL_min : ∀ L' : Subgroup G, L'.Normal → L' ≤ L → L' ≠ ⊥ → L' = L) :
 ∃ p : ℕ, p.Prime ∧ IsPGroup p L := by
  have hzbcw : IsMulCommutative L :=
    zfr (N := L) le_rfl hL_ne hL_min inferInstance
  have hzbqt : Nontrivial L := (Subgroup.bot_or_nontrivial L).resolve_left hL_ne
  have hzbbh : 1 < Nat.card L := Finite.one_lt_card
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hzbbh.ne'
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
  have hzbmq : T.Characteristic := by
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
  have hzuq : T ≠ ⊥ := by
    intro hbot
    have hx_T : x ∈ T := hx_pow
    rw [hbot, Subgroup.mem_bot] at hx_T
    exact hx_ne_one hx_T
  have hzbdq : (T.map L.subtype).Normal := inferInstance
  have hTL_le : T.map L.subtype ≤ L := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  have hzbdr : T.map L.subtype ≠ ⊥ := by
    intro hbot
    have hT_eq : T = ⊥ := by
      have h : T.map L.subtype = (⊥ : Subgroup ↥L).map L.subtype := by
        rw [hbot, Subgroup.map_bot]
      exact Subgroup.map_injective L.subtype_injective h
    exact hzuq hT_eq
  have hTL_eq : T.map L.subtype = L := hL_min _ hzbdq hTL_le hzbdr
  have hT_top : T = ⊤ := by
    have hzbgr : (⊤ : Subgroup ↥L).map L.subtype = L := by
      rw [← L.subtype.range_eq_map, Subgroup.range_subtype]
    have hh : T.map L.subtype = (⊤ : Subgroup ↥L).map L.subtype := by
      rw [hzbgr, hTL_eq]
    exact Subgroup.map_injective L.subtype_injective hh
  intro x
  refine ⟨1, ?_⟩
  have hxT : x ∈ T := by rw [hT_top]; trivial
  change x ^ p = 1 at hxT
  rw [pow_one]
  exact hxT
omit [Finite G] [N.Normal] in
private theorem zin {K : Subgroup G} [N.Normal]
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
    have hzbmr :
        (MulOpposite.op (k⁻¹ : G)) • (⟨(K : Set G), hK.symm⟩ : N.LeftTransversal)
          = ⟨(K : Set G), hK.symm⟩ := Subtype.ext h_set
    exact congrArg Quotient.mk'' hzbmr
  have hzbbi : IsComplement' N (MulAction.stabilizer G αK) :=
    isComplement'_stabilizer_of_coprime hN
  have hzbjw : Nat.card K = N.index := hK.symm.index_eq_card.symm
  have hzbbj : Nat.card (MulAction.stabilizer G αK) = N.index :=
    hzbbi.symm.index_eq_card.symm
  have h_eq : Nat.card (MulAction.stabilizer G αK) = Nat.card K := by
    rw [hzbbj, ← hzbjw]
  exact (Subgroup.eq_of_le_of_card_ge hK_le h_eq.le).symm
omit [Finite G] in
private theorem zpy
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
  rw [zin hN hK' αK' hαK',
      zin hN hK αK hαK] at hstab
  exact hstab.symm
theorem zlm {N : Subgroup G} (hzrk : N.Normal) (hN : N ≠ ⊥) :
 ∃ L : Subgroup G, L.Normal ∧ L ≤ N ∧ L ≠ ⊥ ∧
 ∀ L' : Subgroup G, L'.Normal → L' ≤ L → L' ≠ ⊥ → L' = L := by
  let S : Set (Subgroup G) := {L | L.Normal ∧ L ≤ N ∧ L ≠ ⊥}
  have hS_fin : S.Finite := Set.toFinite S
  have hS_ne : S.Nonempty := ⟨N, hzrk, le_refl N, hN⟩
  obtain ⟨L, hL_min⟩ := hS_fin.exists_minimal hS_ne
  obtain ⟨⟨hzrw, hL_le, hL_ne⟩, hzbds⟩ := hL_min
  refine ⟨L, hzrw, hL_le, hL_ne, ?_⟩
  intro L' hzbdt hL'_le hL'_ne
  have hzbms : L' ∈ S := ⟨hzbdt, hL'_le.trans hL_le, hL'_ne⟩
  exact le_antisymm hL'_le (hzbds hzbms hL'_le)
private theorem step_caseA
 (h1 : Nat.Coprime (Nat.card N) N.index)
 (hzrx : Group.IsSolvable N)
 (ih : IH G)
 {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K') :
 ∃ n : G, n ∈ N ∧ K.map (MulAut.conj n).toMonoidHom = K' := by
  by_cases hN_bot : N = ⊥
  · subst hN_bot
    have hK_top : K = ⊤ := by
      have := hK.sup_eq_top
      rwa [bot_sup_eq] at this
    have hzxf : K' = ⊤ := by
      have := hK'.sup_eq_top
      rwa [bot_sup_eq] at this
    refine ⟨1, (⊥ : Subgroup G).one_mem, ?_⟩
    rw [hK_top, hzxf]
    ext x
    simp
  have hzxg : N.Normal := inferInstance
  obtain ⟨L, hzrw, hL_le, hzrj, hL_min⟩ :=
    zlm hzxg hN_bot
  have : L.Normal := hzrw
  have hzbcw : IsMulCommutative L :=
    zfr hL_le hzrj hL_min hzrx
  obtain ⟨g_f, hg_f_N, hztx⟩ :=
    zpq h1 (Or.inl hzrx) ih hK hK' hzrj
  have hzty : IsComplement' N (K.map (MulAut.conj g_f).toMonoidHom) := by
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
      have hzrn : g_f⁻¹ * x * g_f ∈ (N ⊔ K : Subgroup G) := by
        rw [hK.sup_eq_top]; trivial
      rw [mem_sup_of_normal_left] at hzrn
      obtain ⟨n', hn'_N, k', hk'_K, hnk'⟩ := hzrn
      have hzwm : N.Normal := inferInstance
      refine ⟨g_f * n' * g_f⁻¹, hzwm.conj_mem n' hn'_N g_f,
              g_f * k' * g_f⁻¹, ?_, ?_⟩
      · exact Subgroup.mem_map.mpr ⟨k', hk'_K, rfl⟩
      ·
        change g_f * n' * g_f⁻¹ * (g_f * k' * g_f⁻¹) = x
        have : g_f * n' * g_f⁻¹ * (g_f * k' * g_f⁻¹) = g_f * (n' * k') * g_f⁻¹ := by group
        rw [this, hnk']
        group
  by_cases hH_top : (K.map (MulAut.conj g_f).toMonoidHom) ⊔ L = ⊤
  ·
    have hzse : (K.map (MulAut.conj g_f).toMonoidHom) ⊓ L = ⊥ := by
      apply le_bot_iff.mp
      have h_KgN : (K.map (MulAut.conj g_f).toMonoidHom) ⊓ N = ⊥ := by
        rw [inf_comm]; exact hzty.disjoint.eq_bot
      calc (K.map (MulAut.conj g_f).toMonoidHom) ⊓ L
          ≤ (K.map (MulAut.conj g_f).toMonoidHom) ⊓ N := inf_le_inf_left _ hL_le
        _ = ⊥ := h_KgN
    have hzbdu : IsComplement' (K.map (MulAut.conj g_f).toMonoidHom) L := by
      apply isComplement'_of_disjoint_and_mul_eq_univ
      · rw [disjoint_iff]; exact hzse
      ·
        rw [Set.eq_univ_iff_forall]
        intro x
        have hx_top : x ∈ (K.map (MulAut.conj g_f).toMonoidHom ⊔ L : Subgroup G) := by
          rw [hH_top]; trivial
        rw [mem_sup_of_normal_right] at hx_top
        obtain ⟨k, hk, l, hl, hkl⟩ := hx_top
        exact ⟨k, hk, l, hl, hkl⟩
    have hzyz : Nat.card ↥L = Nat.card N := by
      have h1' : Nat.card (K.map (MulAut.conj g_f).toMonoidHom) * Nat.card ↥L = Nat.card G :=
        hzbdu.card_mul_card
      have h2' : Nat.card ↥N * Nat.card (K.map (MulAut.conj g_f).toMonoidHom) = Nat.card G :=
        hzty.card_mul_card
      have h_swap : Nat.card (K.map (MulAut.conj g_f).toMonoidHom) * Nat.card ↥N = Nat.card G := by
        rw [mul_comm]; exact h2'
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h1'.trans h_swap.symm)
    have hzbmt : L = N :=
      Subgroup.eq_of_le_of_card_ge hL_le hzyz.ge
    subst hzbmt
    exact zpy h1 hK hK'
  ·
    have hKgU : K.map (MulAut.conj g_f).toMonoidHom ≤
                K.map (MulAut.conj g_f).toMonoidHom ⊔ L := le_sup_left
    have hK'U : K' ≤ K.map (MulAut.conj g_f).toMonoidHom ⊔ L := by
      rw [hztx]; exact le_sup_left
    obtain ⟨n', hn'_N, h_conj⟩ :=
      znc h1 (Or.inl hzrx) ih hzty hK' hKgU hK'U hH_top
    refine ⟨n' * g_f, N.mul_mem hn'_N hg_f_N, ?_⟩
    rw [show (MulAut.conj (n' * g_f)).toMonoidHom =
          (MulAut.conj n').toMonoidHom.comp (MulAut.conj g_f).toMonoidHom from ?_,
        ← Subgroup.map_map]
    · exact h_conj
    · ext x
      change n' * g_f * x * (n' * g_f)⁻¹ = n' * (g_f * x * g_f⁻¹) * n'⁻¹
      group
omit [Finite G] in
theorem zlt {N K : Subgroup G} [N.Normal]
 (hK : IsComplement' N K) (g : G) :
 IsComplement' N (K.map (MulAut.conj g).toMonoidHom) := by
  have hzrk : N.Normal := inferInstance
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
        have := hzrk.conj_mem x hxN g⁻¹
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
    have hzrn : g⁻¹ * x * g ∈ (N ⊔ K : Subgroup G) := by
      rw [hK.sup_eq_top]; trivial
    rw [mem_sup_of_normal_left] at hzrn
    obtain ⟨n', hn'_N, k', hk'_K, hnk'⟩ := hzrn
    refine ⟨g * n' * g⁻¹, hzrk.conj_mem n' hn'_N g,
            g * k' * g⁻¹, ?_, ?_⟩
    · exact Subgroup.mem_map.mpr ⟨k', hk'_K, rfl⟩
    · change g * n' * g⁻¹ * (g * k' * g⁻¹) = x
      have hcalc : g * n' * g⁻¹ * (g * k' * g⁻¹) = g * (n' * k') * g⁻¹ := by group
      rw [hcalc, hnk']
      group
private theorem step_caseB
 (h1 : Nat.Coprime (Nat.card N) N.index)
 (hztz : Group.IsSolvable (G ⧸ N))
 (ih : IH G)
 {K K' : Subgroup G} (hK : IsComplement' N K) (hK' : IsComplement' N K') :
 ∃ n : G, n ∈ N ∧ K.map (MulAut.conj n).toMonoidHom = K' := by
  by_cases hN_top : N = ⊤
  · subst hN_top
    have hK_bot : K = ⊥ := by
      have h_inf : ⊤ ⊓ K = ⊥ := hK.disjoint.eq_bot
      rwa [top_inf_eq] at h_inf
    have hzbmu : K' = ⊥ := by
      have h_inf : ⊤ ⊓ K' = ⊥ := hK'.disjoint.eq_bot
      rwa [top_inf_eq] at h_inf
    refine ⟨1, (⊤ : Subgroup G).one_mem, ?_⟩
    rw [hK_bot, hzbmu]
    ext x
    simp [Subgroup.mem_bot]
  by_cases hN_bot : N = ⊥
  · subst hN_bot
    have hK_top : K = ⊤ := by
      have hsup := hK.sup_eq_top
      rwa [bot_sup_eq] at hsup
    have hzxf : K' = ⊤ := by
      have hsup := hK'.sup_eq_top
      rwa [bot_sup_eq] at hsup
    refine ⟨1, (⊥ : Subgroup G).one_mem, ?_⟩
    rw [hK_top, hzxf]
    ext x
    simp
  have hzbqm : Nontrivial (G ⧸ N) := by
    have h_idx : 1 < N.index := Subgroup.one_lt_index_of_ne_top hN_top
    have h_card : 1 < Nat.card (G ⧸ N) := h_idx
    exact Finite.one_lt_card_iff_nontrivial.mp h_card
  have hzzn : (⊤ : Subgroup (G ⧸ N)) ≠ ⊥ := by
    intro h_eq
    obtain ⟨a, b, hab⟩ := exists_pair_ne (G ⧸ N)
    have ha : a ∈ (⊤ : Subgroup (G ⧸ N)) := trivial
    have hb : b ∈ (⊤ : Subgroup (G ⧸ N)) := trivial
    rw [h_eq, Subgroup.mem_bot] at ha hb
    exact hab (ha.trans hb.symm)
  obtain ⟨M_bar, hzza, _, hzum, hzbdv⟩ :=
    zlm (N := (⊤ : Subgroup (G ⧸ N))) inferInstance hzzn
  have : M_bar.Normal := hzza
  let M : Subgroup G := M_bar.comap (QuotientGroup.mk' N)
  have hztd : M.Normal := M_bar.normal_comap (QuotientGroup.mk' N)
  have hzxh : N ≤ M := by
    intro n hn
    change (QuotientGroup.mk n : G ⧸ N) ∈ M_bar
    rw [(QuotientGroup.eq_one_iff n).mpr hn]
    exact M_bar.one_mem
  have hzrc : M ≠ ⊥ := fun hbot => hN_bot (le_bot_iff.mp (hzxh.trans hbot.le))
  have : Group.IsSolvable M_bar := inferInstance
  obtain ⟨p, hp_prime, hp_pgroup⟩ :=
    zlv (L := M_bar) hzum hzbdv
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨g_f, hg_f_N, hztx⟩ :=
    zpq h1 (Or.inr hztz) ih hK hK' hzrc
  set H := K.map (MulAut.conj g_f).toMonoidHom with hH_def
  have hzsb : IsComplement' N H := zlt hK g_f
  by_cases hzbcx : H ⊔ M = ⊤
  ·
    have hzbgs : M ≤ N ⊔ H := by
      rw [hzsb.sup_eq_top]; exact le_top
    have h_M_eq : M = N ⊔ (M ⊓ H) := by
      exact Subgroup.zhh hzxh hzbgs
    have hzbdw : (M ⊓ H : Subgroup G) ⊓ N = ⊥ := by
      have h_le : (M ⊓ H : Subgroup G) ⊓ N ≤ H ⊓ N := by
        intro x ⟨⟨_, hxH⟩, hxN⟩
        exact ⟨hxH, hxN⟩
      have hzbjx : (H : Subgroup G) ⊓ N = ⊥ := by
        rw [inf_comm]; exact hzsb.disjoint.eq_bot
      exact le_bot_iff.mp (h_le.trans hzbjx.le)
    have hzbdx : (M ⊓ H : Subgroup G) ⊔ N = M := by
      rw [sup_comm]; exact h_M_eq.symm
    have hzbgt : Nat.card (M ⊓ H : Subgroup G) * Nat.card N = Nat.card M := by
      have h_card := zz (M ⊓ H : Subgroup G) N
      rw [hzbdw, Subgroup.card_bot, mul_one] at h_card
      have hzvp : (↑(M ⊓ H : Subgroup G) * ↑N : Set G) = (↑M : Set G) := by
        rw [← Subgroup.mul_normal, hzbdx]
      rw [hzvp] at h_card
      exact h_card.symm
    have hzvq : Nat.card N * Nat.card M_bar = Nat.card M := by
      have hzbdy : M.index = M_bar.index :=
        M_bar.index_comap_of_surjective (QuotientGroup.mk'_surjective N)
      have hzzo : Nat.card ↥M * M.index = Nat.card G := M.card_mul_index
      have hzvr : Nat.card ↥M_bar * M_bar.index = N.index := by
        rw [show N.index = Nat.card (G ⧸ N) from rfl]
        exact M_bar.card_mul_index
      have hzzp : Nat.card ↥N * N.index = Nat.card G := N.card_mul_index
      have hzbbk : 0 < M.index :=
        Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      apply Nat.eq_of_mul_eq_mul_right hzbbk
      calc Nat.card N * Nat.card M_bar * M.index
          = Nat.card N * (Nat.card M_bar * M_bar.index) := by rw [hzbdy]; ring
        _ = Nat.card N * N.index := by rw [hzvr]
        _ = Nat.card G := hzzp
        _ = Nat.card M * M.index := hzzo.symm
    have hzur : Nat.card (M ⊓ H : Subgroup G) = Nat.card M_bar := by
      have hN_pos : 0 < Nat.card N := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_right hN_pos
      rw [hzbgt, mul_comm, hzvq]
    obtain ⟨k, hk_eq⟩ := hp_pgroup.exists_card_eq
    have hzte : Nat.card ↥(M ⊓ H : Subgroup G) = p ^ k := by
      rw [hzur, hk_eq]
    have hk_pos : 1 ≤ k := by
      by_contra h
      push Not at h
      interval_cases k
      rw [pow_zero] at hk_eq
      have hzbmv : Nontrivial M_bar :=
        (Subgroup.bot_or_nontrivial _).resolve_left hzum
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
      intro hzbmw
      have hzyf : p ∣ Nat.gcd (Nat.card N) N.index := Nat.dvd_gcd hzbmw hp_dvd_idx
      rw [h1] at hzyf
      exact hp_prime.one_lt.ne' (Nat.dvd_one.mp hzyf)
    have hzvs : Nat.card ↥N ≠ 0 := Nat.card_pos.ne'
    have hzua : Nat.card ↥M_bar ≠ 0 := Nat.card_pos.ne'
    have hzsn : (Nat.card ↥M).factorization p = k := by
      rw [← hzvq]
      rw [Nat.factorization_mul hzvs hzua]
      rw [Finsupp.add_apply]
      rw [Nat.factorization_eq_zero_of_not_dvd hp_not_dvd_N, zero_add]
      rw [hk_eq, hp_prime.factorization_pow, Finsupp.single_apply, if_pos rfl]
    have hzta :
        Nat.card ((M ⊓ H : Subgroup G).subgroupOf M) = Nat.card ↥(M ⊓ H : Subgroup G) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left : (M ⊓ H : Subgroup G) ≤ M)).toEquiv
    have hzub :
        Nat.card ((M ⊓ H : Subgroup G).subgroupOf M) = p ^ (Nat.card ↥M).factorization p := by
      rw [hzta, hzte, hzsn]
    have : Fact p.Prime := ⟨hp_prime⟩
    let P_H : Sylow p ↥M := Sylow.ofCard ((M ⊓ H : Subgroup G).subgroupOf M) hzub
    have hzbrh : K' ⊔ M = ⊤ := by rw [← hztx]; exact hzbcx
    have hzbdz : M ≤ N ⊔ K' := by rw [hK'.sup_eq_top]; exact le_top
    have hzbgu : M = N ⊔ (M ⊓ K') :=
      Subgroup.zhh hzxh hzbdz
    have hzbbl : (M ⊓ K' : Subgroup G) ⊓ N = ⊥ := by
      have h_le : (M ⊓ K' : Subgroup G) ⊓ N ≤ K' ⊓ N := by
        intro x ⟨⟨_, hxK'⟩, hxN⟩
        exact ⟨hxK', hxN⟩
      have hzbgv : (K' : Subgroup G) ⊓ N = ⊥ := by
        rw [inf_comm]; exact hK'.disjoint.eq_bot
      exact le_bot_iff.mp (h_le.trans hzbgv.le)
    have hzbbm : (M ⊓ K' : Subgroup G) ⊔ N = M := by
      rw [sup_comm]; exact hzbgu.symm
    have hzbea : Nat.card (M ⊓ K' : Subgroup G) * Nat.card N = Nat.card M := by
      have h_card := zz (M ⊓ K' : Subgroup G) N
      rw [hzbbl, Subgroup.card_bot, mul_one] at h_card
      have hzvp : (↑(M ⊓ K' : Subgroup G) * ↑N : Set G) = (↑M : Set G) := by
        rw [← Subgroup.mul_normal, hzbbm]
      rw [hzvp] at h_card
      exact h_card.symm
    have hzup : Nat.card (M ⊓ K' : Subgroup G) = Nat.card M_bar := by
      have hN_pos : 0 < Nat.card N := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_right hN_pos
      rw [hzbea, mul_comm, hzvq]
    have hzvt : Nat.card ↥(M ⊓ K' : Subgroup G) = p ^ k := by
      rw [hzup, hk_eq]
    have hzsv :
        Nat.card ((M ⊓ K' : Subgroup G).subgroupOf M) =
          Nat.card ↥(M ⊓ K' : Subgroup G) :=
      Nat.card_congr
        (Subgroup.subgroupOfEquivOfLe
          (inf_le_left : (M ⊓ K' : Subgroup G) ≤ M)).toEquiv
    have hzto :
        Nat.card ((M ⊓ K' : Subgroup G).subgroupOf M) = p ^ (Nat.card ↥M).factorization p := by
      rw [hzsv, hzvt, hzsn]
    let P_K' : Sylow p ↥M := Sylow.ofCard ((M ⊓ K' : Subgroup G).subgroupOf M) hzto
    obtain ⟨m_M, hzbgw⟩ : ∃ m_M : ↥M, m_M • P_K' = P_H :=
      MulAction.exists_smul_eq ↥M P_K' P_H
    let m : G := m_M.val
    have hm_M : m ∈ M := m_M.2
    have hzbbn :
        ((M ⊓ K' : Subgroup G).subgroupOf M).map (MulAut.conj m_M).toMonoidHom =
          (M ⊓ H : Subgroup G).subgroupOf M := by
      have h := congr_arg (Sylow.toSubgroup) hzbgw
      rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at h
      exact h
    have h_push : (M ⊓ K' : Subgroup G).map (MulAut.conj m).toMonoidHom = M ⊓ H := by
      have h_rhs : ((M ⊓ H : Subgroup G).subgroupOf M).map M.subtype = M ⊓ H :=
        zic (inf_le_left : (M ⊓ H : Subgroup G) ≤ M)
      have hzbjy :
          (((M ⊓ K' : Subgroup G).subgroupOf M).map (MulAut.conj m_M).toMonoidHom).map M.subtype =
            (M ⊓ K' : Subgroup G).map (MulAut.conj m).toMonoidHom :=
        zkb m_M (M ⊓ K' : Subgroup G)
          (inf_le_left : (M ⊓ K' : Subgroup G) ≤ M)
      rw [← h_rhs, ← hzbbn, hzbjy]
    set K'm : Subgroup G := K'.map (MulAut.conj m).toMonoidHom with hzbjz
    have hzzb : M ⊓ K'm = M ⊓ H := by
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
    have hL_eq : L = M ⊓ K'm := hzzb.symm
    have hzbmx : L ≤ H := inf_le_right
    have hzbra : L ≤ K'm := hL_eq ▸ inf_le_right
    have hzrj : L ≠ ⊥ := by
      intro hbot
      have h_card : Nat.card ↥L = 1 := by rw [hbot]; exact Subgroup.card_bot
      have : Nat.card ↥L = p ^ k := hzte
      rw [h_card] at this
      have : p ^ k = 1 := this.symm
      have hk_pos' := Nat.one_le_iff_ne_zero.mp hk_pos
      have hp_gt_one : 1 < p := hp_prime.one_lt
      exact absurd this (Nat.ne_of_gt (Nat.one_lt_pow hk_pos' hp_gt_one))
    have hzbka : H ≤ normalizer (L : Set G) := by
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
    have hzbeb : K'm ≤ normalizer (L : Set G) := by
      intro k hKmem
      rw [Subgroup.mem_normalizer_iff]
      intro x
      have : M.Normal := inferInstance
      constructor
      · intro hxL
        have hxL' : x ∈ (M ⊓ K'm : Subgroup G) := hL_eq ▸ hxL
        obtain ⟨hxM, hxK'm⟩ := hxL'
        have hzxi : (M ⊓ K'm : Subgroup G) = L := hL_eq.symm
        rw [← hzxi]
        refine ⟨(inferInstance : M.Normal).conj_mem _ hxM _, ?_⟩
        exact K'm.mul_mem (K'm.mul_mem hKmem hxK'm) (K'm.inv_mem hKmem)
      · intro hL
        have hL' : k * x * k⁻¹ ∈ (M ⊓ K'm : Subgroup G) := hL_eq ▸ hL
        obtain ⟨hcM, hcKm⟩ := hL'
        have hzxi : (M ⊓ K'm : Subgroup G) = L := hL_eq.symm
        rw [← hzxi]
        refine ⟨?_, ?_⟩
        · have : k⁻¹ * (k * x * k⁻¹) * k ∈ M := by
            have hin := (inferInstance : M.Normal).conj_mem (k * x * k⁻¹) hcM k⁻¹
            simpa [mul_assoc] using hin
          simpa [mul_assoc] using this
        · have : k⁻¹ * (k * x * k⁻¹) * k ∈ K'm :=
            K'm.mul_mem (K'm.mul_mem (K'm.inv_mem hKmem) hcKm) hKmem
          simpa [mul_assoc] using this
    have hzbec : IsComplement' N K'm := zlt hK' m
    by_cases hzbcy : normalizer (L : Set G) = ⊤
    ·
      have hzrw : L.Normal := by
        refine ⟨fun n hn g => ?_⟩
        have hg_mem : g ∈ normalizer (L : Set G) := by rw [hzbcy]; trivial
        exact (Subgroup.mem_normalizer_iff.mp hg_mem n).mp hn
      obtain ⟨g', hg'_N, hzbed⟩ :=
        zpq h1 (Or.inr hztz) ih hzsb hK' hzrj
      have hzbkb : L ≤ H.map (MulAut.conj g').toMonoidHom := by
        intro x hxL
        rw [Subgroup.mem_map]
        refine ⟨g'⁻¹ * x * g', ?_, ?_⟩
        ·
          have h_in_L : g'⁻¹ * x * g' ∈ L := by
            have := hzrw.conj_mem x hxL g'⁻¹
            simpa [mul_assoc] using this
          exact hzbmx h_in_L
        · change g' * (g'⁻¹ * x * g') * g'⁻¹ = x; group
      have hzbmy : (H.map (MulAut.conj g').toMonoidHom) ⊔ L =
          H.map (MulAut.conj g').toMonoidHom :=
        sup_eq_left.mpr hzbkb
      have hzbee : H.map (MulAut.conj g').toMonoidHom = K' ⊔ L := by
        rw [← hzbmy, hzbed]
      have hzbgx : K' ≤ H.map (MulAut.conj g').toMonoidHom := by
        rw [hzbee]; exact le_sup_left
      have hzbgy : IsComplement' N (H.map (MulAut.conj g').toMonoidHom) :=
        zlt hzsb g'
      have hzwn : Nat.card ↥K' = Nat.card ↥(H.map (MulAut.conj g').toMonoidHom) :=
        hK'.symm.index_eq_card.symm.trans hzbgy.symm.index_eq_card
      have hzbgz : K' = H.map (MulAut.conj g').toMonoidHom :=
        Subgroup.eq_of_le_of_card_ge hzbgx hzwn.symm.le
      refine ⟨g' * g_f, N.mul_mem hg'_N hg_f_N, ?_⟩
      have hcomp : (MulAut.conj (g' * g_f)).toMonoidHom =
            (MulAut.conj g').toMonoidHom.comp (MulAut.conj g_f).toMonoidHom := by
        ext x
        change g' * g_f * x * (g' * g_f)⁻¹ = g' * (g_f * x * g_f⁻¹) * g'⁻¹
        group
      rw [hcomp, ← Subgroup.map_map]
      exact hzbgz.symm
    ·
      obtain ⟨n', hn'_N, h_conj⟩ :=
        znc h1 (Or.inr hztz) ih hzsb hzbec hzbka hzbeb hzbcy
      have hzbmz : K.map (MulAut.conj (m⁻¹ * n' * g_f)).toMonoidHom = K' := by
        have h1 : K.map (MulAut.conj g_f).toMonoidHom = H := rfl
        have h2 : H.map (MulAut.conj n').toMonoidHom = K'm := h_conj
        have h3 : K'm.map (MulAut.conj m⁻¹).toMonoidHom = K' := by
          rw [hzbjz, Subgroup.map_map]
          have hzbef : (MulAut.conj m⁻¹).toMonoidHom.comp (MulAut.conj m).toMonoidHom =
              MonoidHom.id G := by
            ext x
            change m⁻¹ * (m * x * m⁻¹) * m⁻¹⁻¹ = x
            group
          rw [hzbef]
          ext; simp
        have hcomp : (MulAut.conj (m⁻¹ * n' * g_f)).toMonoidHom =
              (MulAut.conj m⁻¹).toMonoidHom.comp
                ((MulAut.conj n').toMonoidHom.comp (MulAut.conj g_f).toMonoidHom) := by
          ext x
          change m⁻¹ * n' * g_f * x * (m⁻¹ * n' * g_f)⁻¹ =
            m⁻¹ * (n' * (g_f * x * g_f⁻¹) * n'⁻¹) * m⁻¹⁻¹
          group
        rw [hcomp, ← Subgroup.map_map, ← Subgroup.map_map, h1, h2, h3]
      have hzwo : (m⁻¹ * n' * g_f) ∈ (N ⊔ K : Subgroup G) := by
        rw [hK.sup_eq_top]; trivial
      rw [mem_sup_of_normal_left] at hzwo
      obtain ⟨n_N, hn_N_N, k_K, hk_K_K, hg_decomp⟩ := hzwo
      refine ⟨n_N, hn_N_N, ?_⟩
      have hcomp_NK : (MulAut.conj (n_N * k_K)).toMonoidHom =
            (MulAut.conj n_N).toMonoidHom.comp (MulAut.conj k_K).toMonoidHom := by
        ext x
        change n_N * k_K * x * (n_N * k_K)⁻¹ = n_N * (k_K * x * k_K⁻¹) * n_N⁻¹
        group
      have hzbbo : K.map (MulAut.conj k_K).toMonoidHom = K := by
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
              rw [hzbbo]
        _ = K.map (MulAut.conj (n_N * k_K)).toMonoidHom := by
              rw [hcomp_NK, ← Subgroup.map_map]
        _ = K.map (MulAut.conj (m⁻¹ * n' * g_f)).toMonoidHom := by rw [hg_decomp]
        _ = K' := hzbmz
  ·
    have hHU : H ≤ H ⊔ M := le_sup_left
    have hK'U : K' ≤ H ⊔ M := by rw [hztx]; exact le_sup_left
    obtain ⟨n', hn'_N, h_conj⟩ :=
      znc h1 (Or.inr hztz) ih hzsb hK' hHU hK'U hzbcx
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
theorem IsComplement'.zmp {G : Type u} [Group G] [Finite G]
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
theorem zmt [Finite G] [Group.IsNilpotent G]
 (H : Subgroup G) : H.IsSubnormal := by
  classical
  induction hN : H.index using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    by_cases hHt : H = ⊤
    · rw [hHt]; exact Subgroup.IsSubnormal.top
    ·
      have hNC : NormalizerCondition G :=
        ((Group.isNilpotent_of_finite_tfae (G := G)).out 0 1).mp ‹_›
      have hHlt : H < ⊤ := lt_top_iff_ne_top.mpr hHt
      have hzbna : H < Subgroup.normalizer (H : Set G) := hNC H hHlt
      have hidx : (Subgroup.normalizer (H : Set G)).index < n := by
        rw [← hN]
        exact Subgroup.index_strictAnti hzbna
      have hSubnN : (Subgroup.normalizer (H : Set G)).IsSubnormal :=
        ih _ hidx _ rfl
      have hNorm : (H.subgroupOf (Subgroup.normalizer (H : Set G))).Normal :=
        (Subgroup.normal_subgroupOf_iff_le_normalizer
          (Subgroup.le_normalizer)).mpr le_rfl
      exact Subgroup.IsSubnormal.step _ _ Subgroup.le_normalizer hSubnN hNorm
theorem zed [Finite G] (N : Subgroup G) [N.Normal]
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
      obtain ⟨K, hKnorm, hKleN, hzbkc, hKne_N⟩ := hmin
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
      obtain ⟨M, hMmin, hMleK⟩ := ih K hKnorm hcard_K_le hzbkc
      exact ⟨M, hMmin, hMleK.trans hKleN⟩
end
end Od.Isaacs.Ch02
end
section
open scoped commutatorElement Pointwise
namespace Od.Isaacs.Ch04
variable {G : Type*} [Group G]
theorem zki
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
theorem znb :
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
theorem zla {G : Type*} [Group G]
 {M : Subgroup G} [Group.IsSolvable ↥M] (hM : Od.Isaacs.Ch02.IsMinimalNormal M) :
 ∀ x ∈ M, ∀ y ∈ M, x * y = y * x := by
  have hzrl : M.Normal := hM.1
  have hzrc : M ≠ ⊥ := hM.2.1
  have : Nontrivial ↥M := (Subgroup.nontrivial_iff_ne_bot M).mpr hzrc
  have hcomm_lt : ⁅M, M⁆ < M :=
    Od.Isaacs.Ch04.zki M
  have hzbbp : (⁅M, M⁆ : Subgroup G).Normal := inferInstance
  have hcomm_eq_bot : ⁅M, M⁆ = ⊥ := by
    rcases hM.2.2 ⁅M, M⁆ hzbbp hcomm_lt.le with h | h
    · exact h
    · exact absurd h hcomm_lt.ne
  intro x hx y hy
  have hcomm_xy : ⁅x, y⁆ ∈ ⁅M, M⁆ := Subgroup.commutator_mem_commutator hx hy
  rw [hcomm_eq_bot, Subgroup.mem_bot] at hcomm_xy
  exact commutatorElement_eq_one_iff_mul_comm.mp hcomm_xy
theorem zcd
 {M : Subgroup G} [Finite ↥M] [Group.IsSolvable ↥M]
 (hM : Od.Isaacs.Ch02.IsMinimalNormal M) :
 ∃ p : ℕ, p.Prime ∧ M.IsElementaryAbelian p := by
  have hzrl : M.Normal := hM.1
  have hzrc : M ≠ ⊥ := hM.2.1
  have habel := zla hM
  have hMcomm : IsMulCommutative ↥M :=
    ⟨⟨fun a b => Subtype.ext (habel a a.2 b b.2)⟩⟩
  have hMnt : Nontrivial ↥M := (Subgroup.nontrivial_iff_ne_bot M).mpr hzrc
  have hzbbq : 1 < Nat.card ↥M := Finite.one_lt_card
  obtain ⟨p, hp_prime, hp_dvd⟩ :=
    Nat.exists_prime_and_dvd hzbbq.ne'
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
  have hzbmq : T.Characteristic := by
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
  have hzuq : T ≠ ⊥ := by
    intro hbot
    have hx_T : x ∈ T := hx_pow
    rw [hbot, Subgroup.mem_bot] at hx_T
    exact hx_ne_one hx_T
  have hzbeg : (T.map M.subtype).Normal := inferInstance
  have hzvu : T.map M.subtype ≤ M := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  rcases hM.2.2 (T.map M.subtype) hzbeg hzvu with hzbnb | hTM_eq
  · exfalso
    have hzbha : T = ⊥ := by
      have : T.map M.subtype = (⊥ : Subgroup ↥M).map M.subtype := by
        rw [hzbnb, Subgroup.map_bot]
      exact Subgroup.map_injective M.subtype_injective this
    exact hzuq hzbha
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
theorem IsHallSubgroup.zqy [Finite G] {π : Set ℕ} {N : Subgroup G}
 [N.Normal] {H : Subgroup G} (hH : IsHallSubgroup π H) :
 IsHallSubgroup π (H.map (QuotientGroup.mk' N)) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    apply hH.1
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, hp.2.1.trans (Subgroup.card_map_dvd _ _), Nat.card_pos.ne'⟩
  · intro p hp
    apply hH.2
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1,
      hp.2.1.trans (H.index_map_dvd (QuotientGroup.mk'_surjective N)),
      Subgroup.index_ne_zero_of_finite⟩
theorem IsHallSubgroup.top_iff (π : Set ℕ) :
 IsHallSubgroup π (⊤ : Subgroup G) ↔ ∀ p ∈ (Nat.card G).primeFactors, p ∈ π := by
  unfold IsHallSubgroup
  rw [Subgroup.index_top, Subgroup.card_top, Nat.primeFactors_one]
  simp
theorem IsHallSubgroup.bot_iff (π : Set ℕ) :
 IsHallSubgroup π (⊥ : Subgroup G) ↔ ∀ p ∈ (Nat.card G).primeFactors, p ∉ π := by
  unfold IsHallSubgroup
  rw [Subgroup.index_bot, Subgroup.card_bot, Nat.primeFactors_one]
  simp
theorem IsHallSubgroup.zqh (π : Set ℕ) (h : Nat.card G = 1) :
 IsHallSubgroup π (⊥ : Subgroup G) := by
  rw [IsHallSubgroup.bot_iff]
  intro p hp
  rw [h, Nat.primeFactors_one] at hp
  exact absurd hp (Finset.notMem_empty p)
private theorem zqj : ∀ n : ℕ,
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
      · exact ⟨⊥, IsHallSubgroup.zqh π hG_one⟩
      ·
        have hzzc : Nontrivial G :=
          Finite.one_lt_card_iff_nontrivial.mp
            (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Nat.card_pos.ne', hG_one⟩)
        obtain ⟨M, hM, _⟩ :=
          Od.Isaacs.Ch02.zed (⊤ : Subgroup G) top_ne_bot
        have hzrl : M.Normal := hM.1
        have hzrc : M ≠ ⊥ := hM.2.1
        obtain ⟨_p, _hp_prime, _hp_elem⟩ := zcd hM
        have hzsm : Nontrivial ↥M := (Subgroup.nontrivial_iff_ne_bot M).mpr hzrc
        have hzsc : 2 ≤ Nat.card ↥M := Finite.one_lt_card
        have hquot_card : Nat.card (G ⧸ M) ≤ n := by
          have key : Nat.card G = Nat.card (G ⧸ M) * Nat.card M :=
            Subgroup.card_eq_card_quotient_mul_card_subgroup M
          have hQ_pos : 0 < Nat.card (G ⧸ M) := Nat.card_pos
          have h1 : Nat.card (G ⧸ M) * 2 ≤ Nat.card G := by
            rw [key]
            exact Nat.mul_le_mul_left _ hzsc
          omega
        have hzbrb : Group.IsSolvable (G ⧸ M) := inferInstance
        obtain ⟨Hbar, hHbar⟩ := ih (G ⧸ M) hquot_card π
        set H : Subgroup G := Subgroup.comap (QuotientGroup.mk' M) Hbar with hH_def
        have hzre : H.index = Hbar.index :=
          Hbar.index_comap_of_surjective (QuotientGroup.mk'_surjective (N := M))
        have hzzd : 0 < Hbar.index := Nat.pos_of_ne_zero
          (Subgroup.index_ne_zero_of_finite)
        have hzuc : Nat.card H = Nat.card Hbar * Nat.card ↥M := by
          have eq1 : Nat.card H * H.index = Nat.card G := Subgroup.card_mul_index H
          have eq2 : Nat.card Hbar * Hbar.index = Nat.card (G ⧸ M) :=
            Subgroup.card_mul_index Hbar
          have eq3 : Nat.card (G ⧸ M) * Nat.card ↥M = Nat.card G :=
            (Subgroup.card_eq_card_quotient_mul_card_subgroup M).symm
          have h_eq : Nat.card H * Hbar.index = (Nat.card Hbar * Nat.card ↥M) * Hbar.index := by
            calc Nat.card H * Hbar.index
                = Nat.card H * H.index := by rw [hzre]
              _ = Nat.card G := eq1
              _ = Nat.card (G ⧸ M) * Nat.card ↥M := eq3.symm
              _ = (Nat.card Hbar * Hbar.index) * Nat.card ↥M := by rw [eq2]
              _ = (Nat.card Hbar * Nat.card ↥M) * Hbar.index := by ring
          exact Nat.mul_right_cancel hzzd h_eq
        have hzus : ∃ k, Nat.card ↥M = _p ^ k := by
          have : Fact _p.Prime := ⟨_hp_prime⟩
          have hPG : IsPGroup _p ↥M := fun x => ⟨1, by
            rw [pow_one]
            exact _hp_elem.2 x⟩
          exact IsPGroup.iff_card.mp hPG
        have hzrp : ∀ q ∈ (Nat.card ↥M).primeFactors, q = _p := by
          obtain ⟨k, hk⟩ := hzus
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
            rw [hzuc] at hq_pf
            rw [Nat.mem_primeFactors] at hq_pf
            obtain ⟨hq_prime, hq_dvd, hq_ne0⟩ := hq_pf
            rcases hq_prime.dvd_mul.mp hq_dvd with hzbhb | h_in_M
            ·
              refine hHbar.1 q ?_
              exact Nat.mem_primeFactors.mpr ⟨hq_prime, hzbhb, Nat.card_pos.ne'⟩
            ·
              have hq_in_M_pf : q ∈ (Nat.card ↥M).primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hq_prime, h_in_M, Nat.card_pos.ne'⟩
              rw [hzrp q hq_in_M_pf]
              exact hp_pi
          ·
            rw [hzre]
            exact hHbar.2
        ·
          have hzxj : M ≤ H := QuotientGroup.le_comap_mk' M Hbar
          have hztf : Nat.card ↥(M.subgroupOf H) = Nat.card ↥M :=
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzxj).toEquiv
          have hzbeh : Disjoint (Nat.card ↥M).primeFactors (Nat.card Hbar).primeFactors := by
            rw [Finset.disjoint_left]
            intro q hq_M hq_Hbar
            exact hp_pi (hzrp q hq_M ▸ hHbar.1 q hq_Hbar)
          have hzvv : Nat.Coprime (Nat.card ↥M) (Nat.card Hbar) :=
            (Nat.disjoint_primeFactors Nat.card_pos.ne' Nat.card_pos.ne').mp hzbeh
          have hzbkd : (M.subgroupOf H).index = Nat.card Hbar := by
            have hzbcz : Nat.card ↥(M.subgroupOf H) * (M.subgroupOf H).index = Nat.card ↥H :=
              Subgroup.card_mul_index (M.subgroupOf H)
            rw [hztf, hzuc] at hzbcz
            have hM_pos : 0 < Nat.card ↥M := Nat.card_pos
            have : Nat.card ↥M * (M.subgroupOf H).index = Nat.card ↥M * Nat.card Hbar := by
              rw [hzbcz, mul_comm (Nat.card Hbar)]
            exact Nat.mul_left_cancel hM_pos this
          have hzzq : Nat.Coprime (Nat.card ↥(M.subgroupOf H)) (M.subgroupOf H).index := by
            rw [hztf, hzbkd]; exact hzvv
          have : (M.subgroupOf H).Normal := hzrl.subgroupOf H
          obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime hzzq
          have hzbke : K.index = Nat.card ↥(M.subgroupOf H) := hK.index_eq_card
          have hzsr : Nat.card ↥K = Nat.card Hbar := by
            have := hK.card_mul_card
            rw [hztf, hzuc] at this
            have hM_pos : 0 < Nat.card ↥M := Nat.card_pos
            have h_eq : Nat.card ↥M * Nat.card ↥K = Nat.card ↥M * Nat.card Hbar := by
              rw [this, mul_comm]
            exact Nat.mul_left_cancel hM_pos h_eq
          have hzbbr : Nat.card ↥(K.map H.subtype) = Nat.card Hbar := by
            rw [Subgroup.card_subtype, hzsr]
          have hzzr : (K.map H.subtype).index = Nat.card ↥M * Hbar.index := by
            rw [Subgroup.index_map, Subgroup.ker_subtype, sup_bot_eq, hzbke, hztf,
                Subgroup.range_subtype, hzre]
          refine ⟨K.map H.subtype, ?_, ?_⟩
          ·
            intro q hq_pf
            rw [hzbbr] at hq_pf
            exact hHbar.1 q hq_pf
          ·
            intro q hq_pf hq_pi
            rw [hzzr] at hq_pf
            rw [Nat.mem_primeFactors] at hq_pf
            obtain ⟨hq_prime, hq_dvd, _⟩ := hq_pf
            rcases hq_prime.dvd_mul.mp hq_dvd with h_in_M | hzzs
            ·
              have hq_in_M_pf : q ∈ (Nat.card ↥M).primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hq_prime, h_in_M, Nat.card_pos.ne'⟩
              have hq_eq_p : q = _p := hzrp q hq_in_M_pf
              rw [hq_eq_p] at hq_pi
              exact hp_pi hq_pi
            ·
              have hq_in_HbarIdx_pf : q ∈ Hbar.index.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨hq_prime, hzzs, Subgroup.index_ne_zero_of_finite⟩
              exact hHbar.2 q hq_in_HbarIdx_pf hq_pi
theorem zqw [Finite G] [Group.IsSolvable G] (π : Set ℕ) :
 ∃ H : Subgroup G, IsHallSubgroup π H :=
  zqj (Nat.card G) G le_rfl π
private theorem zql : ∀ n : ℕ,
 ∀ (G : Type*) [Group G] [Finite G] [Group.IsSolvable G],
 Nat.card G ≤ n → ∀ {π : Set ℕ} {H K : Subgroup G},
 IsHallSubgroup π H → IsHallSubgroup π K →
 ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K := by
  intro n
  induction n with
  | zero =>
    intro G _ _ _ hcard _ _ _ _ _
    exact absurd hcard (Nat.not_le_of_lt Nat.card_pos)
  | succ n ih =>
    intro G _ _ _ hcard π H K hH hK
    by_cases hsmall : Nat.card G ≤ n
    · exact ih G hsmall hH hK
    by_cases hG_one : Nat.card G = 1
    ·
      have : Subsingleton G := Nat.card_eq_one_iff_unique.mp hG_one |>.1
      refine ⟨1, ?_⟩
      apply Subgroup.ext
      intro x
      have hx : x = 1 := Subsingleton.elim x 1
      subst hx
      simp
    have hzzc : Nontrivial G :=
      Finite.one_lt_card_iff_nontrivial.mp
        (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Nat.card_pos.ne', hG_one⟩)
    obtain ⟨M, hM, _⟩ :=
      Od.Isaacs.Ch02.zed (⊤ : Subgroup G) top_ne_bot
    have hzrl : M.Normal := hM.1
    have hzrc : M ≠ ⊥ := hM.2.1
    obtain ⟨p, hp_prime, hp_elem⟩ := zcd hM
    have hp_fact : Fact p.Prime := ⟨hp_prime⟩
    have hzsm : Nontrivial ↥M := (Subgroup.nontrivial_iff_ne_bot M).mpr hzrc
    have hzsc : 2 ≤ Nat.card ↥M := Finite.one_lt_card
    have hquot_card : Nat.card (G ⧸ M) ≤ n := by
      have key : Nat.card G = Nat.card (G ⧸ M) * Nat.card ↥M :=
        Subgroup.card_eq_card_quotient_mul_card_subgroup M
      have h1 : Nat.card (G ⧸ M) * 2 ≤ Nat.card G := by
        rw [key]
        exact Nat.mul_le_mul_left _ hzsc
      omega
    have hzus : ∃ k, Nat.card ↥M = p ^ k := by
      have hPG : IsPGroup p ↥M := fun x => ⟨1, by rw [pow_one]; exact hp_elem.2 x⟩
      exact IsPGroup.iff_card.mp hPG
    have hzrp : ∀ q ∈ (Nat.card ↥M).primeFactors, q = p := by
      obtain ⟨k, hk⟩ := hzus
      intro q hq
      rw [hk, Nat.mem_primeFactors] at hq
      exact (Nat.prime_dvd_prime_iff_eq hq.1 hp_prime).mp (hq.1.dvd_of_dvd_pow hq.2.1)
    have hbar_hall : ∀ {S : Subgroup G}, IsHallSubgroup π S →
        IsHallSubgroup π (S.map (QuotientGroup.mk' M)) := by
      intro S hS
      refine ⟨?_, ?_⟩
      ·
        intro q hq
        apply hS.1
        rw [Nat.mem_primeFactors] at hq ⊢
        exact ⟨hq.1, hq.2.1.trans (Subgroup.card_map_dvd _ _), Nat.card_pos.ne'⟩
      ·
        intro q hq
        apply hS.2
        rw [Nat.mem_primeFactors] at hq ⊢
        exact ⟨hq.1,
          hq.2.1.trans (S.index_map_dvd (QuotientGroup.mk'_surjective M)),
          Subgroup.index_ne_zero_of_finite⟩
    have hzbbs := hbar_hall hH
    have hzbbt := hbar_hall hK
    have : Group.IsSolvable (G ⧸ M) := inferInstance
    obtain ⟨gbar, h_gbar⟩ := ih (G ⧸ M) hquot_card hzbbs hzbbt
    obtain ⟨g, hg_mk⟩ : ∃ g : G, (QuotientGroup.mk g : G ⧸ M) = gbar :=
      QuotientGroup.mk_surjective gbar
    have hzxk : (H.map (MulAut.conj g).toMonoidHom) ⊔ M = K ⊔ M := by
      have hzsw : (QuotientGroup.mk' M).comp (MulAut.conj g).toMonoidHom =
          ((MulAut.conj (QuotientGroup.mk g : G ⧸ M)).toMonoidHom).comp (QuotientGroup.mk' M) := by
        ext x
        change (QuotientGroup.mk (g * x * g⁻¹) : G ⧸ M) =
             (QuotientGroup.mk g) * (QuotientGroup.mk x) * (QuotientGroup.mk g)⁻¹
        rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      have hzbhc : (H.map (MulAut.conj g).toMonoidHom).map (QuotientGroup.mk' M) =
          K.map (QuotientGroup.mk' M) := by
        rw [Subgroup.map_map, hzsw, ← Subgroup.map_map, hg_mk]
        exact h_gbar
      have h_iff := (Subgroup.map_eq_map_iff (f := QuotientGroup.mk' M)).mp hzbhc
      rwa [QuotientGroup.ker_mk'] at h_iff
    by_cases hp_pi : p ∈ π
    ·
      have π_hall_max : ∀ {T : Subgroup G}, IsHallSubgroup π T →
          ∀ {S : Subgroup G}, (∀ q ∈ (Nat.card ↥S).primeFactors, q ∈ π) →
          Nat.card ↥S ∣ Nat.card ↥T := by
        intro T hT S hS_pi
        have hzyg : Nat.card ↥S ∣ Nat.card G := Subgroup.card_subgroup_dvd_card S
        have h_cop : Nat.Coprime (Nat.card ↥S) T.index := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
          rw [Nat.dvd_gcd_iff] at hq_dvd
          have hq_S_pf : q ∈ (Nat.card ↥S).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd.1, Nat.card_pos.ne'⟩
          have hq_idx_pf : q ∈ T.index.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd.2, Subgroup.index_ne_zero_of_finite⟩
          exact hT.2 q hq_idx_pf (hS_pi q hq_S_pf)
        have h_G_eq : Nat.card G = Nat.card ↥T * T.index := (Subgroup.card_mul_index T).symm
        rw [h_G_eq] at hzyg
        exact h_cop.dvd_of_dvd_mul_right hzyg
      have hM_pi : ∀ q ∈ (Nat.card ↥M).primeFactors, q ∈ π := fun q hq =>
        hzrp q hq ▸ hp_pi
      have hzxl : ∀ {S : Subgroup G}, IsHallSubgroup π S →
          ∀ q ∈ (Nat.card ↥(S ⊔ M : Subgroup G)).primeFactors, q ∈ π := by
        intro S hS q hq
        rw [Nat.mem_primeFactors] at hq
        obtain ⟨hq_prime, hq_dvd, _⟩ := hq
        have hzrg : Nat.card ↥(S ⊔ M : Subgroup G) * Nat.card ↥(S ⊓ M : Subgroup G)
            = Nat.card ↥S * Nat.card ↥M := by
          have h_hk := Subgroup.zz S M
          rwa [show (↑S * ↑M : Set G) = ↑(S ⊔ M : Subgroup G) from
            (Subgroup.mul_normal S M).symm] at h_hk
        have hzud : q ∣ Nat.card ↥S * Nat.card ↥M := by
          rw [← hzrg]; exact hq_dvd.mul_right _
        rcases (Nat.Prime.dvd_mul hq_prime).mp hzud with hS_dvd | hM_dvd
        · exact hS.1 q (Nat.mem_primeFactors.mpr ⟨hq_prime, hS_dvd, Nat.card_pos.ne'⟩)
        · exact hM_pi q (Nat.mem_primeFactors.mpr ⟨hq_prime, hM_dvd, Nat.card_pos.ne'⟩)
      have hzwp : ∀ {S : Subgroup G}, IsHallSubgroup π S → M ≤ S := by
        intro S hS
        have hzze : Nat.card ↥(S ⊔ M : Subgroup G) ∣ Nat.card ↥S :=
          π_hall_max hS (hzxl hS)
        have hzyh : S ≤ S ⊔ M := le_sup_left
        have hzbbu : Nat.card ↥S ≤ Nat.card ↥(S ⊔ M : Subgroup G) :=
          Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hzyh)
        have hzrg : Nat.card ↥(S ⊔ M : Subgroup G) = Nat.card ↥S :=
          Nat.le_antisymm (Nat.le_of_dvd Nat.card_pos hzze) hzbbu
        have hzbnc : (S ⊔ M : Subgroup G) = S :=
          (Subgroup.eq_of_le_of_card_ge hzyh hzrg.le).symm
        intro x hxM
        have : x ∈ (S ⊔ M : Subgroup G) := Subgroup.mem_sup_right hxM
        rwa [hzbnc] at this
      have hzxj : M ≤ H := hzwp hH
      have hzbnd : M ≤ K := hzwp hK
      have hzbkf : M ≤ H.map (MulAut.conj g).toMonoidHom := by
        intro x hxM
        rw [Subgroup.mem_map]
        refine ⟨g⁻¹ * x * g, ?_, by
          change g * (g⁻¹ * x * g) * g⁻¹ = x
          group⟩
        apply hzxj
        have := hzrl.conj_mem x hxM g⁻¹
        simpa using this
      have hzbkg : (H.map (MulAut.conj g).toMonoidHom) ⊔ M =
          H.map (MulAut.conj g).toMonoidHom := sup_eq_left.mpr hzbkf
      have hzbne : K ⊔ M = K := sup_eq_left.mpr hzbnd
      refine ⟨g, ?_⟩
      rw [← hzbkg, hzxk, hzbne]
    ·
      have hzse : ∀ {S : Subgroup G}, IsHallSubgroup π S →
          (S ⊓ M : Subgroup G) = ⊥ := by
        intro S hS
        apply Subgroup.eq_bot_of_card_eq
        have hzbnf : Nat.card ↥(S ⊓ M : Subgroup G) ∣ Nat.card ↥S :=
          Subgroup.card_dvd_of_le inf_le_left
        have hzbng : Nat.card ↥(S ⊓ M : Subgroup G) ∣ Nat.card ↥M :=
          Subgroup.card_dvd_of_le inf_le_right
        have h_cop : Nat.Coprime (Nat.card ↥S) (Nat.card ↥M) := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
          rw [Nat.dvd_gcd_iff] at hq_dvd
          have hq_S_pf : q ∈ (Nat.card ↥S).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd.1, Nat.card_pos.ne'⟩
          have hq_M_pf : q ∈ (Nat.card ↥M).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd.2, Nat.card_pos.ne'⟩
          exact hp_pi (hzrp q hq_M_pf ▸ hS.1 q hq_S_pf)
        have h := Nat.dvd_gcd hzbnf hzbng
        rw [h_cop] at h
        exact Nat.dvd_one.mp h
      set Hg : Subgroup G := H.map (MulAut.conj g).toMonoidHom with hzbro
      have hzbhd : Nat.card ↥Hg = Nat.card ↥H :=
        Nat.card_congr (Subgroup.equivMapOfInjective H _
          (MulEquiv.injective _)).toEquiv.symm
      have hzbei : Hg.index = H.index := Subgroup.index_map_equiv H (MulAut.conj g)
      have hzzt : IsHallSubgroup π Hg := by
        refine ⟨?_, ?_⟩
        · intro q hq
          apply hH.1
          rwa [hzbhd] at hq
        · intro q hq
          apply hH.2
          rwa [hzbei] at hq
      have hzut : (Hg ⊓ M : Subgroup G) = ⊥ := hzse hzzt
      have hzbbv : (K ⊓ M : Subgroup G) = ⊥ := hzse hK
      set HM : Subgroup G := Hg ⊔ M with hzbnh
      have hzue : M ≤ HM := le_sup_right
      have hzyi : Hg ≤ HM := le_sup_left
      have hzzu : K ≤ HM := hzxk.symm ▸ (le_sup_left : K ≤ K ⊔ M)
      have hzbqu : Finite ↥HM := inferInstance
      have hzbej : (M.subgroupOf HM).Normal :=
        Subgroup.normal_subgroupOf
      have hzvi : Nat.card ↥(M.subgroupOf HM) = Nat.card ↥M :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzue).toEquiv
      have hzbek : Subgroup.IsComplement' (M.subgroupOf HM) (Hg.subgroupOf HM) := by
        apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
        ·
          rw [disjoint_iff]
          ext ⟨x, hx⟩
          simp only [Subgroup.mem_inf, Subgroup.mem_subgroupOf, Subgroup.mem_bot,
                     Subtype.ext_iff, OneMemClass.coe_one]
          refine ⟨fun ⟨hxM, hxHg⟩ => ?_, fun h => by simp [h]⟩
          have : x ∈ (M ⊓ Hg : Subgroup G) := ⟨hxM, hxHg⟩
          rw [show (M ⊓ Hg : Subgroup G) = ⊥ by rw [inf_comm]; exact hzut,
            Subgroup.mem_bot] at this
          exact this
        ·
          rw [Set.eq_univ_iff_forall]
          rintro ⟨x, hx_HM⟩
          have hx_sup : x ∈ (Hg ⊔ M : Subgroup G) := hx_HM
          rw [Subgroup.mem_sup_of_normal_right] at hx_sup
          obtain ⟨h, hhHg, m, hmM, h_eq⟩ := hx_sup
          refine ⟨⟨h * m * h⁻¹, ?_⟩,
            Subgroup.mem_subgroupOf.mpr (hzrl.conj_mem m hmM h), ⟨h, ?_⟩,
            Subgroup.mem_subgroupOf.mpr hhHg, ?_⟩
          · exact hzue (hzrl.conj_mem m hmM h)
          · exact hzyi hhHg
          · ext
            change h * m * h⁻¹ * h = x
            rw [← h_eq]
            group
      have hzbhe : Subgroup.IsComplement' (M.subgroupOf HM) (K.subgroupOf HM) := by
        apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
        · rw [disjoint_iff]
          ext ⟨x, hx⟩
          simp only [Subgroup.mem_inf, Subgroup.mem_subgroupOf, Subgroup.mem_bot,
                     Subtype.ext_iff, OneMemClass.coe_one]
          refine ⟨fun ⟨hxM, hxK⟩ => ?_, fun h => by simp [h]⟩
          have : x ∈ (M ⊓ K : Subgroup G) := ⟨hxM, hxK⟩
          rw [show (M ⊓ K : Subgroup G) = ⊥ by rw [inf_comm]; exact hzbbv,
            Subgroup.mem_bot] at this
          exact this
        · rw [Set.eq_univ_iff_forall]
          rintro ⟨x, hx_HM⟩
          have hx_sup : x ∈ (K ⊔ M : Subgroup G) := by rw [← hzxk]; exact hx_HM
          rw [Subgroup.mem_sup_of_normal_right] at hx_sup
          obtain ⟨h, hhK, m, hmM, h_eq⟩ := hx_sup
          refine ⟨⟨h * m * h⁻¹, ?_⟩,
            Subgroup.mem_subgroupOf.mpr (hzrl.conj_mem m hmM h), ⟨h, ?_⟩,
            Subgroup.mem_subgroupOf.mpr hhK, ?_⟩
          · exact hzue (hzrl.conj_mem m hmM h)
          · exact hzzu hhK
          · ext
            change h * m * h⁻¹ * h = x
            rw [← h_eq]
            group
      have hzbda : Group.IsSolvable ↥(M.subgroupOf HM) := by
        have h_iso := Subgroup.subgroupOfEquivOfLe hzue
        exact Group.isSolvable_of_isSolvable_injective (f := h_iso.toMonoidHom) h_iso.injective
      have hzbhf : Nat.card ↥HM = Nat.card ↥Hg * Nat.card ↥M := by
        have h_hk := Subgroup.zz Hg M
        rw [show Hg ⊓ M = (⊥ : Subgroup G) from hzut, Subgroup.card_bot,
            mul_one] at h_hk
        have h_set : (↑Hg * ↑M : Set G) = (↑HM : Set G) := by
          rw [← Subgroup.mul_normal, ← hzbnh]
        rw [h_set] at h_hk
        omega
      have hzbel : (M.subgroupOf HM).index = Nat.card ↥Hg := by
        have h1 : Nat.card ↥(M.subgroupOf HM) * (M.subgroupOf HM).index = Nat.card ↥HM :=
          (M.subgroupOf HM).card_mul_index
        rw [hzvi, hzbhf] at h1
        have hM_pos : 0 < Nat.card ↥M := Nat.card_pos
        have h2 : Nat.card ↥M * (M.subgroupOf HM).index = Nat.card ↥M * Nat.card ↥Hg := by
          rw [h1]; ring
        exact Nat.eq_of_mul_eq_mul_left hM_pos h2
      have h_cop : Nat.Coprime (Nat.card ↥(M.subgroupOf HM)) (M.subgroupOf HM).index := by
        rw [hzvi, hzbel]
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
        rw [Nat.dvd_gcd_iff] at hq_dvd
        have hq_M_pf : q ∈ (Nat.card ↥M).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd.1, Nat.card_pos.ne'⟩
        have hq_Hg_pf : q ∈ (Nat.card ↥Hg).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd.2, Nat.card_pos.ne'⟩
        exact hp_pi (hzrp q hq_M_pf ▸ hzzt.1 q hq_Hg_pf)
      obtain ⟨n_HM, hn_HM_mem, hn_eq⟩ :=
        Subgroup.IsComplement'.zmp h_cop (Or.inl hzbda)
          hzbek hzbhe
      let m : G := n_HM.val
      have hm_M : m ∈ M := Subgroup.mem_subgroupOf.mp hn_HM_mem
      have hzbbw : Hg.map (MulAut.conj m).toMonoidHom = K := by
        have hzsw : HM.subtype.comp ((MulAut.conj n_HM).toMonoidHom) =
            ((MulAut.conj (n_HM.val : G)).toMonoidHom).comp HM.subtype := by
          ext ⟨x, hx⟩; rfl
        have h_lhs : (((Hg.subgroupOf HM).map (MulAut.conj n_HM).toMonoidHom).map
            HM.subtype) = Hg.map (MulAut.conj m).toMonoidHom := by
          rw [Subgroup.map_map, hzsw, ← Subgroup.map_map]
          congr 1
          rw [Subgroup.subgroupOf, Subgroup.map_comap_eq, Subgroup.range_subtype,
              inf_of_le_right hzyi]
        have h_rhs : ((K.subgroupOf HM).map HM.subtype) = K := by
          rw [Subgroup.subgroupOf, Subgroup.map_comap_eq, Subgroup.range_subtype,
              inf_of_le_right hzzu]
        have := congrArg (·.map HM.subtype) hn_eq
        rw [h_lhs, h_rhs] at this
        exact this
      refine ⟨m * g, ?_⟩
      have hcomp : (MulAut.conj (m * g)).toMonoidHom =
            (MulAut.conj m).toMonoidHom.comp (MulAut.conj g).toMonoidHom := by
        ext x
        change m * g * x * (m * g)⁻¹ = m * (g * x * g⁻¹) * m⁻¹
        group
      rw [hcomp, ← Subgroup.map_map]
      exact hzbbw
theorem hall_C [Finite G] [Group.IsSolvable G] {π : Set ℕ} {H K : Subgroup G}
 (hH : IsHallSubgroup π H) (hK : IsHallSubgroup π K) :
 ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K :=
  zql (Nat.card G) G le_rfl hH hK
end
end Od.Isaacs.Ch03
end
section
namespace Subgroup
variable {G : Type*} [Group G]
def IsPiSubgroup (π : Set ℕ) (N : Subgroup G) : Prop :=
  ∀ p ∈ (Nat.card N).primeFactors, p ∈ π
namespace IsPiSubgroup
variable {π : Set ℕ} {N M : Subgroup G}
@[simp] theorem bot : (⊥ : Subgroup G).IsPiSubgroup π := by
  intro p hp
  simp at hp
theorem mono {π₁ π₂ : Set ℕ} (h : π₁ ⊆ π₂) (hN : N.IsPiSubgroup π₁) :
 N.IsPiSubgroup π₂ :=
  fun p hp => h (hN p hp)
end IsPiSubgroup
theorem zni {G : Type*} [Group G] [Finite G] {π : Set ℕ} {p : ℕ}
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
theorem IsHallSubgroup.znf [Finite G] {π : Set ℕ} {H S : Subgroup G}
 (hH : IsHallSubgroup π H) (hS : Subgroup.IsPiGroup π S) :
 Nat.card S ∣ Nat.card H := by
  have hzzv : Nat.card S ∣ Nat.card G := Subgroup.card_subgroup_dvd_card S
  have hcop : Nat.Coprime (Nat.card S) H.index := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    rw [Nat.dvd_gcd_iff] at hq_dvd
    have hq_S_pf : q ∈ (Nat.card S).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd.1, Nat.card_pos.ne'⟩
    have hq_idx_pf : q ∈ H.index.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd.2, Subgroup.index_ne_zero_of_finite⟩
    exact hH.2 q hq_idx_pf (hS q hq_S_pf)
  have hG_eq : Nat.card G = Nat.card H * H.index := (Subgroup.card_mul_index H).symm
  rw [hG_eq] at hzzv
  exact hcop.dvd_of_dvd_mul_right hzzv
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
  have hzbni : φ h ∈ H.map φ.toMonoidHom := ⟨h, hh, rfl⟩
  exact le_iSup (fun K : {K : Subgroup G // K.Normal ∧ Subgroup.IsPiGroup π K} =>
    (K.val : Subgroup G)) ⟨H.map φ.toMonoidHom, hMapN, hMapPi⟩ hzbni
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
@[simp] theorem zfw (π : Set ℕ) (G : Type*) [Group G] :
    piFittingSeries π G 0 = ⊥ := rfl
theorem zcf (π : Set ℕ) (G : Type*) [Group G] (n : ℕ) :
    piFittingSeries π G (n + 1) =
      Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
        (oPiCore π (G ⧸ piFittingSeries π G n) ⊔
         oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n)) := rfl
theorem zmf (π : Set ℕ) (G : Type*) [Group G] (n : ℕ) :
 piFittingSeries π G n ≤ piFittingSeries π G (n + 1) := by
  intro g hg
  rw [zcf, Subgroup.mem_comap]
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
theorem zli {G : Type*} [Group G] (π : Set ℕ)
 {H : Subgroup G} [H.Normal] (hHpi : Subgroup.IsPiGroup π H)
 (hCore : oPiCore π G = ⊥) :
 H = ⊥ := by
  rw [eq_bot_iff, ← hCore]
  exact hHpi.le_oPiCore
theorem Nat.zi
 {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) {π : Set ℕ}
 (hnPi : ∀ p ∈ n.primeFactors, p ∈ π)
 (hmPi' : ∀ p ∈ m.primeFactors, p ∉ π) :
 Nat.Coprime n m := by
  rw [← Nat.disjoint_primeFactors hn hm, Finset.disjoint_left]
  intro p hp_n hp_m
  exact absurd (hnPi p hp_n) (hmPi' p hp_m)
theorem zos {G : Type*} [Group G] [Finite G] (π : Set ℕ)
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
theorem IsPiGroup.zls {H : Type*} [Group H] [Finite H]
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
theorem Subgroup.IsPiGroup.zqv {G : Type*} [Group G] [Finite G] {π : Set ℕ}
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
  have hzbem : Nat.card (↑H * ↑K : Set G) * Nat.card ↥(H ⊓ K)
      = Nat.card H * Nat.card K :=
    Subgroup.zz H K
  have hdvd : Nat.card ↥(H ⊔ K) ∣ Nat.card ↥H * Nat.card ↥K := by
    rw [hcard_eq]
    exact ⟨_, hzbem.symm⟩
  have hne : Nat.card ↥H * Nat.card ↥K ≠ 0 :=
    mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'
  have hsubset : (Nat.card ↥(H ⊔ K)).primeFactors
      ⊆ (Nat.card ↥H * Nat.card ↥K).primeFactors :=
    Nat.primeFactors_mono hdvd hne
  rw [Nat.primeFactors_mul Nat.card_pos.ne' Nat.card_pos.ne'] at hsubset
  rcases Finset.mem_union.mp (hsubset hp) with hpH | hpK
  · exact hH p hpH
  · exact hK p hpK
theorem Subgroup.IsPiGroup.zqt {G : Type*} [Group G] [Finite G] {π : Set ℕ}
 {N H : Subgroup G} [N.Normal] (hN : Subgroup.IsPiGroup π N)
 (hH : IsHallSubgroup π H) :
 N ≤ H := by
  have hzxl : Subgroup.IsPiGroup π (H ⊔ N : Subgroup G) := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    obtain ⟨hq_prime, hq_dvd, _⟩ := hq
    have hzrg : Nat.card ↥(H ⊔ N : Subgroup G) * Nat.card ↥(H ⊓ N : Subgroup G)
        = Nat.card ↥H * Nat.card ↥N := by
      have h_hk := Subgroup.zz H N
      rwa [show (↑H * ↑N : Set G) = ↑(H ⊔ N : Subgroup G) from
        (Subgroup.mul_normal H N).symm] at h_hk
    have hzud : q ∣ Nat.card ↥H * Nat.card ↥N := by
      rw [← hzrg]
      exact hq_dvd.mul_right _
    rcases hq_prime.dvd_mul.mp hzud with hH_dvd | hN_dvd
    · exact hH.1 q (Nat.mem_primeFactors.mpr ⟨hq_prime, hH_dvd, Nat.card_pos.ne'⟩)
    · exact hN q (Nat.mem_primeFactors.mpr ⟨hq_prime, hN_dvd, Nat.card_pos.ne'⟩)
  have hztw : Nat.card ↥(H ⊔ N : Subgroup G) ∣ Nat.card ↥H :=
    hH.znf hzxl
  have hzyj : H ≤ H ⊔ N := le_sup_left
  have hzbhg : Nat.card ↥H ≤ Nat.card ↥(H ⊔ N : Subgroup G) :=
    Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hzyj)
  have hzrg : Nat.card ↥(H ⊔ N : Subgroup G) = Nat.card ↥H :=
    Nat.le_antisymm (Nat.le_of_dvd Nat.card_pos hztw) hzbhg
  have hzbkh : (H ⊔ N : Subgroup G) = H :=
    (Subgroup.eq_of_le_of_card_ge hzyj hzrg.le).symm
  intro x hx
  have hx_sup : x ∈ (H ⊔ N : Subgroup G) := Subgroup.mem_sup_right hx
  rwa [hzbkh] at hx_sup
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
      exact ⟨inferInstance, Subgroup.IsPiGroup.zqv ha₁Pi ha₂Pi⟩
    · intro b _
      exact ⟨b.2.1, b.2.2⟩
  exact hgoal.2
theorem Subgroup.IsPiGroup.zmx
 {G : Type*} [Group G] [Finite G] {π : Set ℕ}
 {N : Subgroup G} [N.Normal] {K : Subgroup G}
 (hMap : Subgroup.IsPiGroup π (K.map (QuotientGroup.mk' N))) :
 ∀ p ∈ (Nat.card ((↥K) ⧸ (N.subgroupOf K))).primeFactors, p ∈ π := by
  intro p hp
  rw [Subgroup.zby N K] at hp
  exact hMap p hp
theorem zqg {π₁ π₂ : Set ℕ} (h : π₁ ⊆ π₂) (G : Type*) [Group G] :
 oPiCore π₁ G ≤ oPiCore π₂ G := by
  refine iSup_le ?_
  rintro ⟨H, hHN, hHpi⟩
  exact le_iSup (fun K : {K : Subgroup G // K.Normal ∧ Subgroup.IsPiGroup π₂ K} =>
    (K.val : Subgroup G)) ⟨H, hHN, fun p hp => h (hHpi p hp)⟩
theorem zkh
 {G : Type*} [Group G] [Finite G] [Nontrivial G] [Group.IsSolvable G] (π : Set ℕ) :
 oPiCore π G ≠ ⊥ ∨ oPiCore {p | p ∉ π} G ≠ ⊥ := by
  have hzbhh : (⊤ : Subgroup G) ≠ ⊥ := top_ne_bot
  obtain ⟨M, hMin, _⟩ :=
    Od.Isaacs.Ch02.zed _ hzbhh
  have hzzw : M.Normal := hMin.1
  have hzrc : M ≠ ⊥ := hMin.2.1
  obtain ⟨p, hp_prime, hElem⟩ := zcd hMin
  have hpFact : Fact p.Prime := ⟨hp_prime⟩
  have hzbhi : IsPGroup p ↥M := fun x => ⟨1, by
    rw [pow_one]; exact hElem.pow_eq_one x⟩
  obtain ⟨n, hn_card⟩ := (IsPGroup.iff_card (G := ↥M)).mp hzbhi
  have hMnt : Nontrivial ↥M := (Subgroup.nontrivial_iff_ne_bot M).mpr hzrc
  have hzwq : 1 < Nat.card ↥M := Finite.one_lt_card
  have hn_ne : n ≠ 0 := by
    intro h
    rw [h, pow_zero] at hn_card
    rw [hn_card] at hzwq
    exact absurd hzwq (lt_irrefl _)
  have hPF : (Nat.card ↥M).primeFactors = {p} := by
    rw [hn_card]
    exact Nat.primeFactors_prime_pow hn_ne hp_prime
  by_cases hp_pi : p ∈ π
  · left
    intro hbot
    have hzbnj : Subgroup.IsPiGroup π M := by
      intro q hq
      rw [hPF, Finset.mem_singleton] at hq
      exact hq ▸ hp_pi
    have hMle : M ≤ oPiCore π G :=
      le_iSup (fun K : {K : Subgroup G // K.Normal ∧ Subgroup.IsPiGroup π K} =>
        (K.val : Subgroup G)) ⟨M, hzzw, hzbnj⟩
    have : M = ⊥ := le_antisymm (hbot ▸ hMle) bot_le
    exact hzrc this
  · right
    intro hbot
    have hzbki : Subgroup.IsPiGroup {q | q ∉ π} M := by
      intro q hq
      rw [hPF, Finset.mem_singleton] at hq
      exact hq ▸ hp_pi
    have hMle : M ≤ oPiCore {q | q ∉ π} G :=
      le_iSup (fun K : {K : Subgroup G // K.Normal ∧ Subgroup.IsPiGroup {q | q ∉ π} K} =>
        (K.val : Subgroup G)) ⟨M, hzzw, hzbki⟩
    have : M = ⊥ := le_antisymm (hbot ▸ hMle) bot_le
    exact hzrc this
theorem oPiCore.zie {G H : Type*} [Group G] [Finite G] [Group H] (π : Set ℕ)
 (f : G →* H) (hf : Function.Surjective f) :
 (oPiCore π G).map f ≤ oPiCore π H := by
  rw [oPiCore, Subgroup.map_iSup]
  refine iSup_le ?_
  rintro ⟨K, hKN, hKpi⟩
  have hKmapN : (K.map f).Normal := hKN.map f hf
  have hzbnk : Subgroup.IsPiGroup π (K.map f) :=
    fun p hp => hKpi p (Nat.primeFactors_mono (K.card_map_dvd f) Nat.card_pos.ne' hp)
  exact Subgroup.IsPiGroup.le_oPiCore hzbnk
private theorem oPiCore.zol {G H : Type*} [Group G] [Group H]
 (π : Set ℕ) (e : G ≃* H) :
 (oPiCore π G).map (e : G →* H) ≤ oPiCore π H := by
  rw [oPiCore, Subgroup.map_le_iff_le_comap]
  refine iSup_le fun N => ?_
  rw [← Subgroup.map_le_iff_le_comap]
  have : (N.val.map (e : G →* H)).Normal := N.2.1.map _ e.surjective
  refine Subgroup.IsPiGroup.le_oPiCore fun q hq => N.2.2 q ?_
  rwa [Nat.card_congr (Subgroup.equivMapOfInjective N.val (e : G →* H) e.injective).toEquiv]
theorem oPiCore.zll {G H : Type*} [Group G] [Group H]
 (π : Set ℕ) (e : G ≃* H) :
 (oPiCore π G).map e = oPiCore π H := by
  refine le_antisymm (oPiCore.zol π e) ?_
  have h := Subgroup.map_mono (f := (e : G →* H)) (oPiCore.zol π e.symm)
  rwa [Subgroup.map_map,
    show ((e : G →* H).comp (e.symm : H →* G)) = MonoidHom.id H from by ext x; simp,
    Subgroup.map_id] at h
theorem oPiCore.zpv {G H : Type*} [Group G] [Group H] [Finite H] (π : Set ℕ)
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
theorem zoh {G : Type*} [Group G] [Finite G] (π : Set ℕ) :
 oPiCore π (G ⧸ oPiCore π G) = ⊥ := by
  let N : Subgroup G := oPiCore π G
  let q : G →* G ⧸ N := QuotientGroup.mk' N
  let Kbar : Subgroup (G ⧸ N) := oPiCore π (G ⧸ N)
  let K : Subgroup G := Kbar.comap q
  have hzrk : N.Normal := inferInstance
  have hztg : K.Normal := inferInstance
  have hzbdb : N ≤ K := by
    intro x hx
    change q x ∈ Kbar
    rw [show q x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact Kbar.one_mem
  have hK_map : K.map q = Kbar := by
    dsimp [K, q]
    exact Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) Kbar
  have hzbkj : Subgroup.IsPiGroup π (K.map q) := by
    rw [hK_map]
    exact oPiCore.isPiGroup π
  have hzbkk : Subgroup.IsPiGroup π (N.subgroupOf K) :=
    Subgroup.IsPiGroup.subgroupOf hzbdb (oPiCore.isPiGroup π)
  have hzbhj :
      ∀ p ∈ (Nat.card (↥K ⧸ N.subgroupOf K)).primeFactors, p ∈ π :=
    Subgroup.IsPiGroup.zmx hzbkj
  have hK_pi : Subgroup.IsPiGroup π K :=
    IsPiGroup.zls (N.subgroupOf K) hzbkk hzbhj
  have hzbnl : K ≤ N := hK_pi.le_oPiCore
  have hzbnm : K = N := le_antisymm hzbnl hzbdb
  have hzben : N.map q = ⊥ := by
    rw [Subgroup.map_eq_bot_iff N]
    dsimp [q]
    rw [QuotientGroup.ker_mk']
  calc
    Kbar = K.map q := hK_map.symm
    _ = N.map q := by rw [hzbnm]
    _ = ⊥ := hzben
theorem oPiCore.zrb {G : Type*} [Group G] [Finite G] (π : Set ℕ) :
 oPiCore π G ⊓ oPiCore {p | p ∉ π} G = ⊥ := by
  apply Disjoint.eq_bot
  apply Subgroup.disjoint_of_coprime_natCard
  exact Nat.zi
    Nat.card_pos.ne' Nat.card_pos.ne'
    (oPiCore.isPiGroup π) (oPiCore.isPiGroup _)
private theorem zoa {Q : Type*} [Group Q] [Finite Q] (π : Set ℕ)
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
    Nat.zi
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
private lemma zjz (π : Set ℕ) {G : Type*} [Group G] [Finite G]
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
    (Subgroup.zby F' S).symm
  have hKK' : (F.subgroupOf N).subgroupOf S ≤ F'.subgroupOf S := fun x hx => hF'_le hx
  have hzbeo : Nat.card (↥S ⧸ F'.subgroupOf S) ∣
      Nat.card (↥S ⧸ (F.subgroupOf N).subgroupOf S) := by
    apply Subgroup.card_dvd_of_surjective
      (QuotientGroup.map ((F.subgroupOf N).subgroupOf S) (F'.subgroupOf S) (MonoidHom.id ↥S)
        (fun x hx => by simpa using hKK' hx))
    apply QuotientGroup.map_surjective_of_surjective
    exact QuotientGroup.mk_surjective
  have hzvw : Nat.card (↥S ⧸ (F.subgroupOf N).subgroupOf S) = Nat.card (↥S ⧸ φ.ker) := by
    rw [hφ_ker]
  have hzbbx : Nat.card (↥S ⧸ φ.ker) = Nat.card ↥φ.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  have hzbby : Nat.card ↥φ.range ∣ Nat.card ↥(H.map (QuotientGroup.mk' F)) :=
    Subgroup.card_dvd_of_le hφ_range
  have hT_dvd : Nat.card ↥(S.map (QuotientGroup.mk' F')) ∣
      Nat.card ↥(H.map (QuotientGroup.mk' F)) := by
    calc Nat.card ↥(S.map (QuotientGroup.mk' F'))
        = Nat.card (↥S ⧸ F'.subgroupOf S) := h_T_eq
      _ ∣ Nat.card (↥S ⧸ (F.subgroupOf N).subgroupOf S) := hzbeo
      _ = Nat.card (↥S ⧸ φ.ker) := hzvw
      _ = Nat.card ↥φ.range := hzbbx
      _ ∣ Nat.card ↥(H.map (QuotientGroup.mk' F)) := hzbby
  exact hH_pi p (Nat.primeFactors_mono hT_dvd Nat.card_pos.ne' hp)
private theorem zoo (π : Set ℕ) (G : Type*) [Group G] [Finite G]
 (N : Subgroup G) [N.Normal] : ∀ n,
 (piFittingSeries π G n).map (QuotientGroup.mk' N) ≤ piFittingSeries π (G ⧸ N) n := by
  intro n
  induction n with
  | zero => simp [zfw, Subgroup.map_bot]
  | succ n ih =>
    intro x hx
    obtain ⟨g, hg, rfl⟩ := hx
    have hg' : (QuotientGroup.mk' (piFittingSeries π G n)) g ∈
        oPiCore π (G ⧸ piFittingSeries π G n) ⊔
        oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n) := by
      rw [zcf] at hg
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
    rw [zcf, Subgroup.mem_comap, hQ_eq]
    have hzbnn : (oPiCore π (G ⧸ piFittingSeries π G n) ⊔
        oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n)).map Q ≤
        oPiCore π ((G ⧸ N) ⧸ piFittingSeries π (G ⧸ N) n) ⊔
        oPiCore {p | p ∉ π} ((G ⧸ N) ⧸ piFittingSeries π (G ⧸ N) n) := by
      rw [Subgroup.map_sup]
      exact sup_le_sup (oPiCore.zie π Q hQsurj)
                       (oPiCore.zie {p | p ∉ π} Q hQsurj)
    exact hzbnn ⟨_, hg', rfl⟩
instance quotient_isPiSeparable (π : Set ℕ) (G : Type*) [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsPiSeparable π G] : IsPiSeparable π (G ⧸ N) where
  exists_top := by
    obtain ⟨n, hn⟩ := IsPiSeparable.exists_top (π := π) (G := G)
    refine ⟨n, ?_⟩
    have hmap := zoo π G N n
    rw [hn, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)] at hmap
    exact top_le_iff.mp hmap
private theorem znx (π : Set ℕ)
 (G : Type*) [Group G] [Finite G] (N : Subgroup G) : ∀ n,
 (piFittingSeries π G n).subgroupOf N ≤ piFittingSeries π N n := by
  intro n
  induction n with
  | zero =>
    rw [zfw, Subgroup.bot_subgroupOf, zfw]
  | succ n ih =>
    intro x hx
    have hzbqv : (piFittingSeries π G n).Normal := piFittingSeries.normal π G n
    have hzbqn : (piFittingSeries π N n).Normal := piFittingSeries.normal π N n
    rw [Subgroup.mem_subgroupOf, zcf, Subgroup.mem_comap] at hx
    obtain ⟨k₁, k₂, hsum, hk₁mem, hk₂mem⟩ :=
      zoa π (oPiCore.isPiGroup π) (oPiCore.isPiGroup _)
        (oPiCore.zrb π) hx
    rw [zcf, Subgroup.mem_comap]
    have hx_zpow : x = x^k₁ * x^k₂ := by
      rw [← zpow_add, hsum, zpow_one]
    rw [hx_zpow, map_mul]
    have hzbkl : piFittingSeries π G n ≤
        Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
          (oPiCore π (G ⧸ piFittingSeries π G n)) := by
      calc
        piFittingSeries π G n = (QuotientGroup.mk' (piFittingSeries π G n)).ker :=
          (QuotientGroup.ker_mk' _).symm
        _ ≤ Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
            (oPiCore π (G ⧸ piFittingSeries π G n)) :=
          Subgroup.ker_le_comap _ _
    have hzbhk : piFittingSeries π G n ≤
        Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
          (oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n)) := by
      calc
        piFittingSeries π G n = (QuotientGroup.mk' (piFittingSeries π G n)).ker :=
          (QuotientGroup.ker_mk' _).symm
        _ ≤ Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
            (oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n)) :=
          Subgroup.ker_le_comap _ _
    have hzzx : (Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
          (oPiCore π (G ⧸ piFittingSeries π G n))).map
          (QuotientGroup.mk' (piFittingSeries π G n)) =
        oPiCore π (G ⧸ piFittingSeries π G n) := by
      rw [Subgroup.map_comap_eq,
          MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)]
      exact top_inf_eq _
    have hzzf : (Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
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
      rw [hzzx]; exact oPiCore.isPiGroup π
    have hzbno : Subgroup.IsPiGroup {p | p ∉ π}
        ((Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
          (oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n))).map
          (QuotientGroup.mk' (piFittingSeries π G n))) := by
      rw [hzzf]; exact oPiCore.isPiGroup _
    have hT1 : ((Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
        (oPiCore π (G ⧸ piFittingSeries π G n))).subgroupOf N).map
        (QuotientGroup.mk' (piFittingSeries π N n)) ≤
        oPiCore π (↥N ⧸ piFittingSeries π N n) :=
      zjz π hzbkl hHπ_pi ih
    have hT2 : ((Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n))
        (oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n))).subgroupOf N).map
        (QuotientGroup.mk' (piFittingSeries π N n)) ≤
        oPiCore {p | p ∉ π} (↥N ⧸ piFittingSeries π N n) :=
      zjz {p | p ∉ π} hzbhk hzbno ih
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
theorem Subgroup.zno (π : Set ℕ)
 {G : Type*} [Group G] [Finite G] (N : Subgroup G) [IsPiSeparable π G] :
 IsPiSeparable π ↥N where
 exists_top := by
    obtain ⟨n, hn⟩ := IsPiSeparable.exists_top (π := π) (G := G)
    refine ⟨n, ?_⟩
    have hle := znx π G N n
    rw [hn, Subgroup.top_subgroupOf] at hle
    exact top_le_iff.mp hle
instance normalSubgroup_isPiSeparable (π : Set ℕ) (G : Type*) [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsPiSeparable π G] : IsPiSeparable π ↥N :=
  Subgroup.zno π N
theorem zkf (π : Set ℕ) {G : Type*} [Group G] (n : ℕ) :
 piFittingSeries π G n < piFittingSeries π G (n + 1) ↔
 (oPiCore π (G ⧸ piFittingSeries π G n) ⊔
 oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n)) ≠ ⊥ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · intro hzbhl
    apply ne_of_lt h
    rw [zcf, hzbhl]
    rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
  · refine lt_of_le_of_ne (zmf π G n) ?_
    intro h_eq
    apply h
    have hSurj : Function.Surjective (QuotientGroup.mk' (piFittingSeries π G n)) :=
      QuotientGroup.mk'_surjective _
    apply Subgroup.comap_injective hSurj
    rw [MonoidHom.comap_bot, QuotientGroup.ker_mk', ← zcf, h_eq]
end
end Od.Isaacs.Ch03
end
section
instance SemidirectProduct.finite {N G : Type*} [Group N] [Group G] [Finite N] [Finite G]
    {φ : G →* MulAut N} : Finite (N ⋊[φ] G) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm
theorem SemidirectProduct.znr
 {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N} :
 (SemidirectProduct.inl : N →* N ⋊[φ] G).range ⊔
 (SemidirectProduct.inr : G →* N ⋊[φ] G).range = ⊤ := by
  refine top_le_iff.mp fun x _ => ?_
  rw [← SemidirectProduct.inl_left_mul_inr_right x]
  exact Subgroup.mul_mem_sup ⟨x.left, rfl⟩ ⟨x.right, rfl⟩
open scoped commutatorElement in
theorem SemidirectProduct.zom
 {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N} (n : N) (g : G) :
 ⁅(SemidirectProduct.inl n : N ⋊[φ] G), (SemidirectProduct.inr g : N ⋊[φ] G)⁆ =
 SemidirectProduct.inl (n * (φ g) n⁻¹) := by
  rw [commutatorElement_def]
  ext <;> simp [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
                SemidirectProduct.inv_left, SemidirectProduct.inv_right, mul_assoc]
end
section
namespace Od.Isaacs.Ch03
open scoped Pointwise
section
variable {G : Type*} [Group G]
private theorem zeo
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
    exact (oPiCore.zpv π q hq_inj).trans (le_of_eq hbot)
  · rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
    exact bot_le
theorem zma
 {G : Type*} [Group G] [Finite G] (π : Set ℕ) [Nontrivial G] [IsPiSeparable π G] :
 (oPiCore π G ⊔ oPiCore {p | p ∉ π} G) ≠ ⊥ := by
  have hzbep : piFittingSeries π G 1 ≠ ⊥ := by
    intro hF1
    obtain ⟨n, hn⟩ := IsPiSeparable.exists_top (π := π) (G := G)
    have hzbhm : (oPiCore π (G ⧸ (⊥ : Subgroup G)) ⊔
        oPiCore {p | p ∉ π} (G ⧸ (⊥ : Subgroup G))) = ⊥ := by
      apply Subgroup.comap_injective (QuotientGroup.mk'_surjective (⊥ : Subgroup G))
      rw [MonoidHom.comap_bot, QuotientGroup.ker_mk']
      exact hF1
    have hzbhn : ∀ n, piFittingSeries π G n = ⊥ := by
      intro n
      induction n with
      | zero =>
        exact zfw π G
      | succ n ih =>
        let e : G ⧸ piFittingSeries π G n ≃* G ⧸ (⊥ : Subgroup G) :=
          QuotientGroup.quotientMulEquivOfEq ih
        let Sₙ : Subgroup (G ⧸ piFittingSeries π G n) :=
          oPiCore π (G ⧸ piFittingSeries π G n) ⊔
            oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n)
        have hzbnp : Sₙ.map e.toMonoidHom =
            oPiCore π (G ⧸ (⊥ : Subgroup G)) ⊔
              oPiCore {p | p ∉ π} (G ⧸ (⊥ : Subgroup G)) := by
          dsimp [Sₙ, e]
          rw [Subgroup.map_sup, oPiCore.zll π,
            oPiCore.zll {p | p ∉ π}]
        have hzbnq : Sₙ = ⊥ := by
          refine (Subgroup.map_eq_bot_iff_of_injective (f := e.toMonoidHom)
            (H := Sₙ) e.injective).mp ?_
          rw [hzbnp, hzbhm]
        rw [zcf]
        change Subgroup.comap (QuotientGroup.mk' (piFittingSeries π G n)) Sₙ = ⊥
        rw [hzbnq, MonoidHom.comap_bot, QuotientGroup.ker_mk', ih]
    have htop_bot : (⊤ : Subgroup G) = ⊥ := by
      rw [← hn, hzbhn n]
    exact top_ne_bot htop_bot
  have hF0_lt : piFittingSeries π G 0 < piFittingSeries π G 1 := by
    refine lt_of_le_of_ne (zmf π G 0) ?_
    intro hEq
    exact hzbep (by rw [← hEq, zfw])
  have hQsup0 :=
    (zkf π (G := G) 0).mp hF0_lt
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
  have hzbnr : oPiCore π (G ⧸ (⊥ : Subgroup G)) = ⊥ :=
    zeo π hπ_bot
  have hzbkm : oPiCore {p | p ∉ π} (G ⧸ (⊥ : Subgroup G)) = ⊥ :=
    zeo {p | p ∉ π} hπ'_bot
  exact hQsup (by rw [hzbnr, hzbkm, bot_sup_eq])
theorem zgo
 {G : Type*} [Group G] [Finite G] (π : Set ℕ) [Nontrivial G] [IsPiSeparable π G] :
 oPiCore π G ≠ ⊥ ∨ oPiCore {p | p ∉ π} G ≠ ⊥ := by
  have hsup := zma (G := G) π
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
      · have hzbeq : piFittingSeries π G n < ⊤ := lt_of_le_of_ne le_top h_top
        have : Nontrivial (G ⧸ piFittingSeries π G n) := by
          rw [QuotientGroup.nontrivial_iff]
          exact ne_of_lt hzbeq
        have : Group.IsSolvable (G ⧸ piFittingSeries π G n) := inferInstance
        have hOplus : oPiCore π (G ⧸ piFittingSeries π G n) ⊔
            oPiCore {p | p ∉ π} (G ⧸ piFittingSeries π G n) ≠ ⊥ := by
          rcases zkh (G := G ⧸ piFittingSeries π G n) π with
            hπ | hπ'
          · intro h; exact hπ (le_bot_iff.mp (h ▸ le_sup_left))
          · intro h; exact hπ' (le_bot_iff.mp (h ▸ le_sup_right))
        have hFn_lt : piFittingSeries π G n < piFittingSeries π G (n + 1) :=
          (zkf π n).mpr hOplus
        have hcard_lt : Nat.card (piFittingSeries π G n) <
            Nat.card (piFittingSeries π G (n + 1)) := by
          rcases lt_iff_le_and_ne.mp hFn_lt with ⟨hle, hne⟩
          refine lt_of_le_of_ne (Subgroup.card_le_of_le hle) ?_
          intro hcard_eq
          exact hne (Subgroup.eq_of_le_of_card_ge hle (le_of_eq hcard_eq.symm))
        apply ih (n + 1)
        omega
theorem Subgroup.zmq {G : Type*} [Group G]
 {B C : Subgroup G} [B.Normal] (hBC : B < C) :
 C.map (QuotientGroup.mk' B) ≠ ⊥ := by
  intro h
  have hCleB : C ≤ B := by
    intro c hc
    have hmem : (QuotientGroup.mk' B) c ∈ C.map (QuotientGroup.mk' B) := ⟨c, hc, rfl⟩
    rw [h, Subgroup.mem_bot] at hmem
    rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmem
  exact absurd hCleB (fun hCB => (lt_irrefl _) (hBC.trans_le hCB))
theorem zgx {G : Type*} [Group G] (π : Set ℕ)
 (hzrm : ¬ Subgroup.centralizer (oPiCore π G : Set G) ≤ oPiCore π G) :
 Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G <
 Subgroup.centralizer (oPiCore π G : Set G) := by
  refine lt_of_le_of_ne inf_le_left ?_
  intro h
  apply hzrm
  rw [show Subgroup.centralizer (oPiCore π G : Set G) =
       Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G from h.symm]
  exact inf_le_right
theorem zmo
 {G : Type*} [Group G] [Finite G] (π : Set ℕ)
 {K : Subgroup G} [K.Normal]
 (hKle : K ≤ Subgroup.centralizer (oPiCore π G : Set G))
 (hBle : Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G ≤ K)
 (hQpi : ∀ p ∈ (Nat.card ((↥K) ⧸
 (Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G).subgroupOf K)).primeFactors,
 p ∈ π)
 (hzbns : Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G < K) :
 False := by
  have hBpi : Subgroup.IsPiGroup π
      (Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G) :=
    Subgroup.IsPiGroup.le inf_le_right (oPiCore.isPiGroup π)
  have hzbnt : Subgroup.IsPiGroup π
      ((Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G).subgroupOf K) :=
    Subgroup.IsPiGroup.subgroupOf hBle hBpi
  have hKpi : Subgroup.IsPiGroup π K := fun p hp =>
    IsPiGroup.zls _ hzbnt hQpi p hp
  have hKle_B := zos π hKpi hKle
  exact absurd hKle_B (lt_irrefl _ ∘ hzbns.trans_le)
private theorem zpc
 {G : Type*} [Group G] [Finite G] (π : Set ℕ)
 (hzrm : ¬ Subgroup.centralizer (oPiCore π G : Set G) ≤ oPiCore π G)
 (hCπ : oPiCore π ↥((Subgroup.centralizer (oPiCore π G : Set G)).map
 (QuotientGroup.mk' (Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G))) ≠ ⊥) :
 False := by
  set O : Subgroup G := oPiCore π G with hO_def
  set C : Subgroup G := Subgroup.centralizer (O : Set G) with hC_def
  set B : Subgroup G := C ⊓ O with hB_def
  have hzyk : O.Normal := inferInstance
  have hzry : C.Normal := Subgroup.normal_centralizer
  have hzyl : B.Normal := by rw [hB_def]; infer_instance
  have hBC_lt : B < C := zgx π hzrm
  set CB : Subgroup (G ⧸ B) := C.map (QuotientGroup.mk' B) with hzbdc
  have hzwr : CB.Normal := hzry.map _ QuotientGroup.mk_surjective
  set K_quot : Subgroup ↥CB := oPiCore π ↥CB
  have hzbkn : K_quot.Normal := inferInstance
  have hzbko : K_quot.Characteristic := inferInstance
  set K_GB : Subgroup (G ⧸ B) := K_quot.map CB.subtype with hzbkp
  have hzbho : K_GB.Normal := inferInstance
  set K : Subgroup G := K_GB.comap (QuotientGroup.mk' B) with hK_def
  have hzbdd : K.Normal := inferInstance
  have hzuf : K_GB ≤ CB := by
    have hzxm : CB = (⊤ : Subgroup ↥CB).map CB.subtype := by
      rw [← MonoidHom.range_eq_map]; exact CB.range_subtype.symm
    rw [hzxm]; exact Subgroup.map_mono le_top
  have hKle_C : K ≤ C := Subgroup.zka inf_le_left hzuf
  have hBle_K : B ≤ K := by
    intro x hx
    simp only [hK_def, Subgroup.mem_comap]
    rw [show (QuotientGroup.mk' B) x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact K_GB.one_mem
  have hBK_lt : B < K := by
    refine lt_of_le_of_ne hBle_K ?_
    intro hBKeq
    apply hCπ
    have hzvx : K_GB = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, hxy⟩ := QuotientGroup.mk_surjective y
      rw [← hxy] at hy ⊢
      have hx_K : x ∈ K := Subgroup.mem_comap.mpr hy
      rw [← hBKeq] at hx_K
      exact (QuotientGroup.eq_one_iff x).mpr hx_K
    apply Subgroup.map_injective CB.subtype_injective
    rw [Subgroup.map_bot]
    exact hzvx
  have hQpi : ∀ p ∈ (Nat.card ((↥K) ⧸ (B.subgroupOf K))).primeFactors, p ∈ π := by
    intro p hp
    rw [Subgroup.zby B K] at hp
    have hzvy : K.map (QuotientGroup.mk' B) = K_GB :=
      Subgroup.map_comap_eq_self_of_surjective QuotientGroup.mk_surjective K_GB
    rw [hzvy] at hp
    have hcard : Nat.card ↥K_GB = Nat.card ↥K_quot :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective K_quot CB.subtype CB.subtype_injective).symm.toEquiv
    rw [hcard] at hp
    exact (oPiCore.isPiGroup (G := ↥CB) π) p hp
  exact zmo π hKle_C hBle_K hQpi hBK_lt
private theorem zov
 {G : Type*} [Group G] [Finite G] (π : Set ℕ)
 (hπ' : oPiCore {p | p ∉ π} G = ⊥)
 (hzrm : ¬ Subgroup.centralizer (oPiCore π G : Set G) ≤ oPiCore π G)
 (hCπ' : oPiCore {p | p ∉ π} ↥((Subgroup.centralizer (oPiCore π G : Set G)).map
 (QuotientGroup.mk' (Subgroup.centralizer (oPiCore π G : Set G) ⊓ oPiCore π G))) ≠ ⊥) :
 False := by
  set O : Subgroup G := oPiCore π G with hO_def
  set C : Subgroup G := Subgroup.centralizer (O : Set G) with hC_def
  set B : Subgroup G := C ⊓ O with hB_def
  have hzyk : O.Normal := inferInstance
  have hzry : C.Normal := Subgroup.normal_centralizer
  have hzyl : B.Normal := by rw [hB_def]; infer_instance
  have hBC_lt : B < C := zgx π hzrm
  set CB : Subgroup (G ⧸ B) := C.map (QuotientGroup.mk' B) with hzbdc
  have hzwr : CB.Normal := hzry.map _ QuotientGroup.mk_surjective
  set K_quot : Subgroup ↥CB := oPiCore {p | p ∉ π} ↥CB
  have hzbkn : K_quot.Normal := inferInstance
  have hzbko : K_quot.Characteristic := inferInstance
  set K_GB : Subgroup (G ⧸ B) := K_quot.map CB.subtype with hzbkp
  have hzbho : K_GB.Normal := inferInstance
  set K : Subgroup G := K_GB.comap (QuotientGroup.mk' B) with hK_def
  have hzbdd : K.Normal := inferInstance
  have hzuf : K_GB ≤ CB := by
    have hzxm : CB = (⊤ : Subgroup ↥CB).map CB.subtype := by
      rw [← MonoidHom.range_eq_map]; exact CB.range_subtype.symm
    rw [hzxm]; exact Subgroup.map_mono le_top
  have hKle_C : K ≤ C := Subgroup.zka inf_le_left hzuf
  have hBle_K : B ≤ K := by
    intro x hx
    simp only [hK_def, Subgroup.mem_comap]
    rw [show (QuotientGroup.mk' B) x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact K_GB.one_mem
  have hBK_lt : B < K := by
    refine lt_of_le_of_ne hBle_K ?_
    intro hBKeq
    apply hCπ'
    have hzvx : K_GB = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, hxy⟩ := QuotientGroup.mk_surjective y
      rw [← hxy] at hy ⊢
      have hx_K : x ∈ K := Subgroup.mem_comap.mpr hy
      rw [← hBKeq] at hx_K
      exact (QuotientGroup.eq_one_iff x).mpr hx_K
    apply Subgroup.map_injective CB.subtype_injective
    rw [Subgroup.map_bot]
    exact hzvx
  have hBpi : Subgroup.IsPiGroup π B :=
    Subgroup.IsPiGroup.le inf_le_right (oPiCore.isPiGroup π)
  have hzbkq : Subgroup.IsPiGroup π (B.subgroupOf K) :=
    Subgroup.IsPiGroup.subgroupOf hBle_K hBpi
  have hzuu : ∀ p ∈ (B.subgroupOf K).index.primeFactors, p ∉ π := by
    intro p hp
    have hindex_eq : (B.subgroupOf K).index = Nat.card ↥K_GB := by
      change Nat.card (↥K ⧸ (B.subgroupOf K)) = _
      rw [Subgroup.zby B K]
      have hzvy : K.map (QuotientGroup.mk' B) = K_GB :=
        Subgroup.map_comap_eq_self_of_surjective QuotientGroup.mk_surjective K_GB
      rw [hzvy]
    rw [hindex_eq] at hp
    have hcard : Nat.card ↥K_GB = Nat.card ↥K_quot :=
      Nat.card_congr
        (Subgroup.equivMapOfInjective K_quot CB.subtype CB.subtype_injective).symm.toEquiv
    rw [hcard] at hp
    exact (oPiCore.isPiGroup (G := ↥CB) {p | p ∉ π}) p hp
  have hzbnu : (B.subgroupOf K).Normal := inferInstance
  have hzbkr : Nat.Coprime (Nat.card ↥(B.subgroupOf K)) (B.subgroupOf K).index :=
    Nat.zi Nat.card_pos.ne'
      Subgroup.index_ne_zero_of_finite hzbkq hzuu
  obtain ⟨H', hzym⟩ :=
    Subgroup.exists_right_complement'_of_coprime (N := B.subgroupOf K) hzbkr
  have hzvo : ∀ n ∈ B.subgroupOf K, ∀ h ∈ H', n * h = h * n := by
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
  have hzbqw : H'.Normal := Subgroup.zoi hzym hzvo
  have hzzy : Nat.card ↥H' = (B.subgroupOf K).index := by
    have hzbbz : Nat.card ↥(B.subgroupOf K) * Nat.card ↥H' = Nat.card ↥K := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (Subgroup.IsComplement.equiv hzym).symm
    have hKcard : Nat.card ↥K =
        Nat.card (↥K ⧸ B.subgroupOf K) * Nat.card ↥(B.subgroupOf K) :=
      (B.subgroupOf K).card_eq_card_quotient_mul_card_subgroup
    have hpos : 0 < Nat.card ↥(B.subgroupOf K) := Nat.card_pos
    have heq : Nat.card ↥H' * Nat.card ↥(B.subgroupOf K) =
        (B.subgroupOf K).index * Nat.card ↥(B.subgroupOf K) := by
      rw [Nat.mul_comm (Nat.card ↥H') _, hzbbz, hKcard]
      change (B.subgroupOf K).index * Nat.card ↥(B.subgroupOf K) =
           (B.subgroupOf K).index * Nat.card ↥(B.subgroupOf K)
      rfl
    exact Nat.eq_of_mul_eq_mul_right hpos heq
  have hzbnv : Subgroup.IsPiGroup {p | p ∉ π} H' := by
    intro p hp
    rw [hzzy] at hp
    exact hzuu p hp
  have hH'_le : H' ≤ oPiCore {p | p ∉ π} ↥K := hzbnv.le_oPiCore
  have hzbmi : ((oPiCore {p | p ∉ π} ↥K).map K.subtype).Normal := inferInstance
  have hzzz : Subgroup.IsPiGroup {p | p ∉ π}
      ((oPiCore {p | p ∉ π} ↥K).map K.subtype) := by
    intro p hp
    have hcard : Nat.card ↥((oPiCore {p | p ∉ π} ↥K).map K.subtype) =
        Nat.card ↥(oPiCore {p | p ∉ π} ↥K) :=
      Nat.card_congr (Subgroup.equivMapOfInjective _ K.subtype K.subtype_injective).symm.toEquiv
    rw [hcard] at hp
    exact oPiCore.isPiGroup (G := ↥K) {p | p ∉ π} p hp
  have hzber : (oPiCore {p | p ∉ π} ↥K).map K.subtype = ⊥ :=
    zli {p | p ∉ π} hzzz hπ'
  have hzbca : oPiCore {p | p ∉ π} ↥K = ⊥ := by
    apply Subgroup.map_injective K.subtype_injective
    rw [Subgroup.map_bot]
    exact hzber
  have hzbnw : H' = ⊥ := le_bot_iff.mp (hH'_le.trans (le_of_eq hzbca))
  have hzbaa : B.subgroupOf K ≠ ⊤ := by
    intro hEq
    rw [Subgroup.subgroupOf_eq_top] at hEq
    exact absurd hEq (fun hKleB => (lt_irrefl _) (hBK_lt.trans_le hKleB))
  have hzbqo : 1 < Nat.card ↥H' := by
    rw [hzzy]
    exact Subgroup.one_lt_index_of_ne_top hzbaa
  have hzbqk : Nat.card ↥H' = 1 := by
    rw [hzbnw, Subgroup.card_bot]
  omega
theorem zqi [Finite G] (π : Set ℕ) [IsPiSeparable π G]
 (hπ' : oPiCore {p | p ∉ π} G = ⊥) :
 Subgroup.centralizer (oPiCore π G : Set G) ≤ oPiCore π G := by
  by_contra hzrm
  set O : Subgroup G := oPiCore π G with hO_def
  set C : Subgroup G := Subgroup.centralizer (O : Set G) with hC_def
  set B : Subgroup G := C ⊓ O with hB_def
  have hzyk : O.Normal := inferInstance
  have hzry : C.Normal := Subgroup.normal_centralizer
  have hzyl : B.Normal := by rw [hB_def]; infer_instance
  have hBC_lt : B < C := zgx π hzrm
  set CB : Subgroup (G ⧸ B) := C.map (QuotientGroup.mk' B) with hzbdc
  have hzbes : CB ≠ ⊥ := Subgroup.zmq hBC_lt
  have hzbnx : Nontrivial ↥CB := (Subgroup.nontrivial_iff_ne_bot CB).mpr hzbes
  have hzwr : CB.Normal := hzry.map _ QuotientGroup.mk_surjective
  have hzbjn : IsPiSeparable π (G ⧸ B) :=
    quotient_isPiSeparable π G B
  have hzbmj : IsPiSeparable π ↥CB :=
    normalSubgroup_isPiSeparable π (G ⧸ B) CB
  rcases zgo (G := ↥CB) π with
    hπCase | hπ'Case
  · exact zpc π hzrm hπCase
  · exact zov π hπ' hzrm hπ'Case
end
section
variable {G : Type*} [Group G]
def IsAInvariant {A : Type*} [Group A] (φ : A →* MulAut G) (H : Subgroup G) : Prop :=
  ∀ a : A, (φ a : MulAut G) • H = H
theorem IsAInvariant.smul_mem {A : Type*} [Group A] {φ : A →* MulAut G} {H : Subgroup G}
 (hH : IsAInvariant φ H) (a : A) {g : G} (hg : g ∈ H) : (φ a) g ∈ H := by
  have : (φ a) g ∈ (φ a) • H := ⟨g, hg, rfl⟩
  rwa [hH a] at this
theorem zn {A : Type*} [Group A] {φ : A →* MulAut G} {H : Subgroup G} :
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
theorem IsAInvariant.zpd {A : Type*} [Group A] {φ : A →* MulAut G} {H : Subgroup G}
 (hH : IsAInvariant φ H) (a : A) {g : G} (hg : g ∈ H) : (φ a)⁻¹ g ∈ H := by
  have hHinv : (φ a⁻¹) • H = H := hH a⁻¹
  rw [φ.map_inv] at hHinv
  have : (φ a)⁻¹ g ∈ (φ a)⁻¹ • H := ⟨g, hg, rfl⟩
  rwa [hHinv] at this
theorem IsAInvariant.top {A : Type*} [Group A] (φ : A →* MulAut G) :
    IsAInvariant φ (⊤ : Subgroup G) := fun a => by
  ext x
  simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_top]
theorem IsAInvariant.inf {A : Type*} [Group A] {φ : A →* MulAut G} {H K : Subgroup G}
    (hH : IsAInvariant φ H) (hK : IsAInvariant φ K) : IsAInvariant φ (H ⊓ K) := fun a => by
  rw [Subgroup.smul_inf, hH a, hK a]
theorem IsAInvariant.sup {A : Type*} [Group A] {φ : A →* MulAut G} {H K : Subgroup G}
    (hH : IsAInvariant φ H) (hK : IsAInvariant φ K) : IsAInvariant φ (H ⊔ K) := fun a => by
  rw [Subgroup.smul_sup, hH a, hK a]
theorem IsAInvariant.zqn {A : Type*} [Group A] (φ : A →* MulAut G)
    {H : Subgroup G} [hH : H.Characteristic] : IsAInvariant φ H := fun a => by
  change H.map (φ a).toMonoidHom = H
  exact (Subgroup.characteristic_iff_map_eq.mp hH) (φ a)
theorem IsAInvariant.derivedSeries {A : Type*} [Group A] (φ : A →* MulAut G) (n : ℕ) :
 IsAInvariant φ (derivedSeries G n) :=
  IsAInvariant.zqn φ
theorem IsAInvariant.zqs {A : Type*} [Group A] (φ : A →* MulAut G) :
 IsAInvariant φ (commutator G) := by
  rw [← derivedSeries_one]
  exact IsAInvariant.derivedSeries φ 1
theorem IsAInvariant.zpf {A : Type*} [Group A] {φ : A →* MulAut G}
    {S : Set G} (hS : ∀ a : A, (φ a) '' S = S) :
    IsAInvariant φ (Subgroup.closure S) := fun a => by
  change (Subgroup.closure S).map (φ a).toMonoidHom = Subgroup.closure S
  rw [MonoidHom.map_closure]
  congr 1
  exact hS a
theorem IsAInvariant.commutator {A : Type*} [Group A] {φ : A →* MulAut G} {H K : Subgroup G}
    (hH : IsAInvariant φ H) (hK : IsAInvariant φ K) :
    IsAInvariant φ ⁅H, K⁆ := fun a => by
  change ⁅H, K⁆.map (φ a).toMonoidHom = ⁅H, K⁆
  rw [Subgroup.map_commutator]
  rw [show H.map (φ a).toMonoidHom = H from hH a,
      show K.map (φ a).toMonoidHom = K from hK a]
theorem IsAInvariant.normalizer {A : Type*} [Group A] {φ : A →* MulAut G} {H : Subgroup G}
    (hH : IsAInvariant φ H) : IsAInvariant φ (Subgroup.normalizer H) := fun a => by
  change (Subgroup.normalizer H).map (φ a).toMonoidHom = Subgroup.normalizer H
  rw [Subgroup.map_normalizer_eq_of_bijective H (φ a).bijective,
      show H.map (φ a).toMonoidHom = H from hH a]
def IsAInvariant.restrict {A : Type*} [Group A] {φ : A →* MulAut G} {H : Subgroup G}
    (hH : IsAInvariant φ H) : A →* MulAut ↥H where
  toFun a := {
    toFun := fun h => ⟨(φ a) h.val, hH.smul_mem a h.property⟩
    invFun := fun h => ⟨(φ a)⁻¹ h.val, hH.zpd a h.property⟩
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
theorem IsAInvariant.zbe {A : Type*} [Group A] {φ : A →* MulAut G}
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
@[simp] lemma IsCompatibleMulAction.zkg
    [MulAction G Ω] [MulAction A Ω] (h : IsCompatibleMulAction φ Ω) (g : G) (ω : Ω) :
    letI := h.toMulAction
    (SemidirectProduct.inl g : SemidirectProduct G A φ) • ω = g • ω := by
  let := h.toMulAction
  change h.toPermHom (SemidirectProduct.inl g) ω = g • ω
  simp [IsCompatibleMulAction.toPermHom, SemidirectProduct.lift_inl]
@[simp] lemma IsCompatibleMulAction.zqb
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
private lemma zms {φ : A →* MulAut G} [Group.IsSolvable G] :
 Group.IsSolvable (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range :=
  Group.isSolvable_of_surjective (MonoidHom.rangeRestrict_surjective
    (SemidirectProduct.inl : G →* SemidirectProduct G A φ))
omit [Finite A] in
omit [Finite G] in
private lemma zjn
 {φ : A →* MulAut G} [Group.IsSolvable A] :
 Group.IsSolvable (SemidirectProduct G A φ ⧸
 (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range) := by
  have hzvw : (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range =
      (SemidirectProduct.rightHom : SemidirectProduct G A φ →* A).ker :=
    SemidirectProduct.range_inl_eq_ker_rightHom
  have h_iso1 : SemidirectProduct G A φ ⧸
      (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range ≃*
      SemidirectProduct G A φ ⧸
      (SemidirectProduct.rightHom : SemidirectProduct G A φ →* A).ker :=
    QuotientGroup.quotientMulEquivOfEq hzvw
  have h_iso2 :
      SemidirectProduct G A φ ⧸
        (SemidirectProduct.rightHom : SemidirectProduct G A φ →* A).ker ≃* A :=
    QuotientGroup.quotientKerEquivOfSurjective _ SemidirectProduct.rightHom_surjective
  let h_iso : A ≃* SemidirectProduct G A φ ⧸
      (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range :=
    (h_iso1.trans h_iso2).symm
  exact Group.isSolvable_of_surjective (f := h_iso.toMonoidHom) h_iso.surjective
omit [Finite A] in
private lemma zpa {φ : A →* MulAut G} :
 (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range.index = Nat.card A := by
  have hzbab : Nat.card (SemidirectProduct G A φ) = Nat.card G * Nat.card A :=
    SemidirectProduct.card
  have hzrs : Nat.card
      (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range = Nat.card G :=
    Nat.card_range_of_injective SemidirectProduct.inl_injective
  have key := Subgroup.card_mul_index
    (H := (SemidirectProduct.inl : G →* SemidirectProduct G A φ).range)
  rw [hzrs, hzbab] at key
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos key
theorem zdp
 {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
 (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G)
 {Ω : Type*} [MulAction G Ω] [MulAction A Ω] [Nonempty Ω]
 (h : IsCompatibleMulAction φ Ω) (hzsx : MulAction.IsPretransitive G Ω) :
 ∃ α : Ω, ∀ a : A, a • α = α := by
  let := h.toMulAction
  set α₀ : Ω := Classical.arbitrary Ω with hα₀_def
  set Γ := SemidirectProduct G A φ with hΓ_def
  set inlG : Subgroup Γ := (SemidirectProduct.inl : G →* Γ).range with hinlG_def
  set inrA : Subgroup Γ := (SemidirectProduct.inr : A →* Γ).range with hinrA_def
  set U : Subgroup Γ := MulAction.stabilizer Γ α₀ with hU_def
  have hinlG_normal : inlG.Normal := by
    rw [hinlG_def, SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance
  have hzyn : inlG.index = Nat.card A := zpa
  have hzrs : Nat.card inlG = Nat.card G := by
    rw [hinlG_def]; exact Nat.card_range_of_injective SemidirectProduct.inl_injective
  have hzxn : Nat.Coprime (Nat.card inlG) inlG.index := by
    rw [hzrs, hzyn]; exact hCop.symm
  have hzbet : Group.IsSolvable inlG ∨ Group.IsSolvable (Γ ⧸ inlG) := by
    rcases hSolv with hA | hG
    · exact Or.inr (zjn (φ := φ))
    · exact Or.inl (zms (φ := φ))
  have hzbks : U ⊔ inlG = ⊤ := by
    rw [eq_top_iff]; intro γ _
    obtain ⟨g, hg⟩ := hzsx.exists_smul_eq α₀ (γ • α₀)
    have h_eq : (SemidirectProduct.inl g : Γ) • α₀ = γ • α₀ := by
      rw [show ((SemidirectProduct.inl g : Γ) • α₀ : Ω) = g • α₀ from
        IsCompatibleMulAction.zkg h g α₀]
      exact hg
    have h_in_U : (SemidirectProduct.inl g : Γ)⁻¹ * γ ∈ U := by
      rw [hU_def, MulAction.mem_stabilizer_iff, mul_smul]
      rw [show (γ • α₀ : Ω) = (SemidirectProduct.inl g : Γ) • α₀ from h_eq.symm]
      rw [← mul_smul, inv_mul_cancel, one_smul]
    have hzbhp : (SemidirectProduct.inl g : Γ) ∈ inlG := ⟨g, rfl⟩
    have hzbkt : γ = (SemidirectProduct.inl g : Γ) * ((SemidirectProduct.inl g : Γ)⁻¹ * γ) := by
      group
    rw [hzbkt, sup_comm]
    exact Subgroup.mul_mem_sup hzbhp h_in_U
  have hzbeu : inlG.relIndex U = Nat.card A := by
    rw [← Subgroup.relIndex_sup_right (H := U) (K := inlG), hzbks,
        Subgroup.relIndex_top_right, hzyn]
  have hzuv : Nat.card (inlG.subgroupOf U) ∣ Nat.card G := by
    have h_iso : (inlG.subgroupOf U : Subgroup U) ≃* ((U ⊓ inlG).subgroupOf U) := by
      rw [Subgroup.inf_subgroupOf_left]
    have hzrg : Nat.card (inlG.subgroupOf U) = Nat.card (U ⊓ inlG : Subgroup Γ) := by
      rw [Nat.card_congr h_iso.toEquiv]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
    rw [hzrg, ← hzrs]
    exact Subgroup.card_dvd_of_le inf_le_right
  have hzun : (inlG.subgroupOf U).index = Nat.card A := by
    change inlG.relIndex U = Nat.card A
    exact hzbeu
  have hzws : Nat.Coprime (Nat.card (inlG.subgroupOf U)) (inlG.subgroupOf U).index := by
    rw [hzun]
    exact hCop.symm.coprime_dvd_left hzuv
  have hzbrc : Finite U := Subtype.finite
  obtain ⟨H_in_U, hzuo⟩ :=
    Subgroup.exists_right_complement'_of_coprime (N := inlG.subgroupOf U) hzws
  set H : Subgroup Γ := H_in_U.map U.subtype with hH_def
  have hzbku : Nat.card H = Nat.card A := by
    rw [hH_def, Subgroup.card_subtype]
    exact hzuo.symm.index_eq_card.symm.trans hzun
  have hzbkv : H ≤ U := by rintro x ⟨y, _, rfl⟩; exact y.property
  have hzzg : inlG.IsComplement' H := by
    rw [Subgroup.isComplement'_iff_card_mul_and_disjoint]
    refine ⟨?_, ?_⟩
    ·
      rw [hzrs, hzbku, hΓ_def, SemidirectProduct.card]
    ·
      rw [disjoint_iff]
      ext x
      simp only [Subgroup.mem_inf, Subgroup.mem_bot]
      refine ⟨?_, fun hx => by rw [hx]; exact ⟨Subgroup.one_mem _, Subgroup.one_mem _⟩⟩
      rintro ⟨hx_inlG, ⟨y, hy_in, rfl⟩⟩
      have hy_in_subof : y ∈ inlG.subgroupOf U := hx_inlG
      have hzvj : Disjoint (inlG.subgroupOf U) H_in_U := hzuo.disjoint
      rw [disjoint_iff] at hzvj
      have : y ∈ (inlG.subgroupOf U) ⊓ H_in_U := ⟨hy_in_subof, hy_in⟩
      rw [hzvj, Subgroup.mem_bot] at this
      rw [this]; rfl
  have hzbac : inlG.IsComplement' inrA := by
    rw [hinlG_def, hinrA_def]
    exact Od.Isaacs.Ch03.znb φ
  have hΓ_finite : Finite Γ := by rw [hΓ_def]; infer_instance
  obtain ⟨n, hn_in_inlG, hn_conj⟩ :=
    Subgroup.IsComplement'.zmp hzxn hzbet
      hzbac hzzg
  obtain ⟨g, rfl⟩ := hn_in_inlG
  refine ⟨g⁻¹ • α₀, ?_⟩
  intro a
  have hzbkw : (a • (g⁻¹ • α₀) : Ω) = ((SemidirectProduct.inr a : Γ) *
      (SemidirectProduct.inl g : Γ)⁻¹) • α₀ := by
    rw [mul_smul, ← map_inv,
        IsCompatibleMulAction.zkg h g⁻¹ α₀,
        IsCompatibleMulAction.zqb h a (g⁻¹ • α₀)]
  rw [hzbkw]
  have hzbhq : (SemidirectProduct.inr a : Γ) * (SemidirectProduct.inl g : Γ)⁻¹ =
      (SemidirectProduct.inl g : Γ)⁻¹ *
        ((SemidirectProduct.inl g : Γ) * (SemidirectProduct.inr a : Γ) *
          (SemidirectProduct.inl g : Γ)⁻¹) := by group
  rw [hzbhq, mul_smul]
  have hzbkx : (SemidirectProduct.inl g : Γ) * (SemidirectProduct.inr a : Γ) *
      (SemidirectProduct.inl g : Γ)⁻¹ ∈ H := by
    rw [← hn_conj]
    exact ⟨SemidirectProduct.inr a, ⟨a, rfl⟩, rfl⟩
  have hzbny : ((SemidirectProduct.inl g : Γ) * (SemidirectProduct.inr a : Γ) *
      (SemidirectProduct.inl g : Γ)⁻¹) • α₀ = α₀ :=
    hzbkv hzbkx
  rw [hzbny]
  rw [← map_inv, IsCompatibleMulAction.zkg h g⁻¹ α₀]
theorem zoe
 {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
 (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G)
 {Ω : Type*} [MulAction G Ω] [MulAction A Ω]
 (h : IsCompatibleMulAction φ Ω) (hzsx : MulAction.IsPretransitive G Ω)
 {α β : Ω} (hα : ∀ a : A, a • α = α) (hβ : ∀ a : A, a • β = β) :
 ∃ c : G, (∀ a : A, (φ a) c = c) ∧ c • α = β := by
  set H : Subgroup G := MulAction.stabilizer G β with hH_def
  have hH_inv : IsAInvariant φ H := by
    intro a
    ext g
    constructor
    · rintro ⟨g', hg'_in_H, rfl⟩
      change ((φ a) g') • β = β
      have hg' : g' • β = β := hg'_in_H
      have hcomp := h a g' β
      rw [hg', hβ a] at hcomp
      exact hcomp.symm
    · intro hg_in_H
      refine ⟨(φ a)⁻¹ g, ?_, by simp⟩
      change ((φ a)⁻¹ g) • β = β
      have hg : g • β = β := hg_in_H
      have hcomp := h a⁻¹ g β
      rw [hg, hβ a⁻¹] at hcomp
      have hphi : (φ a⁻¹ : MulAut G) = (φ a)⁻¹ := map_inv φ a
      rw [hphi] at hcomp
      exact hcomp.symm
  let X := { g : G // g • α = β }
  have hzbqp : Nonempty X := by
    obtain ⟨g, hg⟩ := hzsx.exists_smul_eq α β
    exact ⟨⟨g, hg⟩⟩
  let mulH : MulAction ↥H X := {
    smul := fun h x => ⟨h.val * x.val, by
      rw [mul_smul, x.property]
      exact h.property⟩
    one_smul := fun x => Subtype.ext (one_mul _)
    mul_smul := fun h₁ h₂ x => Subtype.ext (by
      change (h₁ * h₂).val * x.val = h₁.val * (h₂.val * x.val)
      rw [Subgroup.coe_mul, mul_assoc])
  }
  let mulA : MulAction A X := {
    smul := fun a x => ⟨(φ a) x.val, by
      have hcompat := h a x.val α
      rw [x.property] at hcompat
      rw [hα a] at hcompat
      rw [← hcompat, hβ a]⟩
    one_smul := fun x => Subtype.ext (by change (φ 1) x.val = x.val; simp)
    mul_smul := fun a b x => Subtype.ext (by
      change (φ (a * b)) x.val = (φ a) ((φ b) x.val)
      simp [map_mul])
  }
  have hcompat_X : IsCompatibleMulAction (hH_inv.restrict) X := by
    intro a h_elem x
    apply Subtype.ext
    change (φ a) (h_elem.val * x.val) = ((hH_inv.restrict a) h_elem).val * (φ a) x.val
    rw [map_mul]; rfl
  have hzbky : MulAction.IsPretransitive ↥H X := by
    constructor
    intro x₁ x₂
    have hx₁_inv : x₁.val⁻¹ • β = α :=
      ((smul_eq_iff_eq_inv_smul x₁.val).mp x₁.property).symm
    refine ⟨⟨x₂.val * x₁.val⁻¹, ?_⟩, ?_⟩
    · change (x₂.val * x₁.val⁻¹) • β = β
      rw [mul_smul, hx₁_inv, x₂.property]
    · apply Subtype.ext
      change (x₂.val * x₁.val⁻¹) * x₁.val = x₂.val
      rw [mul_assoc, inv_mul_cancel, mul_one]
  have hCop' : Nat.Coprime (Nat.card A) (Nat.card ↥H) :=
    hCop.coprime_dvd_right (Subgroup.card_subgroup_dvd_card H)
  have hSolv' : Group.IsSolvable A ∨ Group.IsSolvable ↥H := by
    rcases hSolv with hA | hG
    · exact Or.inl hA
    · have := hG; exact Or.inr inferInstance
  have hzbrd : Finite ↥H := Subtype.finite
  obtain ⟨x₀, hx₀_fix⟩ :=
    zdp (G := ↥H) (A := A) (φ := hH_inv.restrict)
      hCop' hSolv' (Ω := X) hcompat_X hzbky
  refine ⟨x₀.val, ?_, x₀.property⟩
  intro a
  have hfix : (a • x₀ : X) = x₀ := hx₀_fix a
  have h_eq : ((a • x₀ : X) : G) = (φ a) x₀.val := rfl
  rw [← h_eq, hfix]
end Glauberman
section AInvariantSylow
variable {A : Type*} [Group A] [Finite A] [Finite G]
theorem zme
 {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
 (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G) (p : ℕ) [Fact p.Prime] :
 ∃ P : Sylow p G, IsAInvariant φ (P : Subgroup G) := by
  let mdma : MulDistribMulAction A G := MulDistribMulAction.compHom G φ
  have hcompat : IsCompatibleMulAction φ (Sylow p G) := by
    intro a g P
    apply Sylow.ext
    show (a • (g • P) : Sylow p G).toSubgroup = ((φ a g) • (a • P)).toSubgroup
    rw [Sylow.pointwise_smul_def, Sylow.coe_subgroup_smul,
        Sylow.coe_subgroup_smul, Sylow.pointwise_smul_def]
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨(φ a) z, ⟨z, hz, rfl⟩, ?_⟩
      change MulAut.conj (φ a g) ((φ a) z) = (φ a) ((MulAut.conj g) z)
      simp [MulAut.conj_apply, map_mul, map_inv]
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨(MulAut.conj g) z, ⟨z, hz, rfl⟩, ?_⟩
      change (φ a) ((MulAut.conj g) z) = MulAut.conj (φ a g) ((φ a) z)
      simp [MulAut.conj_apply, map_mul, map_inv]
  have hzbqh : Nonempty (Sylow p G) := inferInstance
  have hzbqq : Finite (Sylow p G) := inferInstance
  have hzsx : MulAction.IsPretransitive G (Sylow p G) := Sylow.isPretransitive_of_finite
  obtain ⟨P, hP_fix⟩ :=
    zdp (G := G) (A := A) (φ := φ) hCop hSolv (Ω := Sylow p G)
      hcompat hzsx
  refine ⟨P, ?_⟩
  intro a
  have h_pt : a • P = P := hP_fix a
  have h_coe : ((a • P : Sylow p G) : Subgroup G) = ((P : Sylow p G) : Subgroup G) := by
    rw [h_pt]
  rw [Sylow.pointwise_smul_def] at h_coe
  change (φ a : MulAut G) • (P : Subgroup G) = (P : Subgroup G)
  exact h_coe
end AInvariantSylow
section CosetFixed
variable {A : Type*} [Group A] [Finite A] [Finite G]
theorem zhs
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
  have hzbkz : MulAction.IsPretransitive ↥N Ω := by
    constructor
    intro ω₁ ω₂
    obtain ⟨n₁, hn₁, hω₁_eq⟩ := ω₁.property
    obtain ⟨n₂, hn₂, hω₂_eq⟩ := ω₂.property
    refine ⟨⟨n₂⁻¹ * n₁, N.mul_mem (N.inv_mem hn₂) hn₁⟩, ?_⟩
    apply Subtype.ext
    change ω₁.val * (n₂⁻¹ * n₁)⁻¹ = ω₂.val
    rw [hω₁_eq, hω₂_eq, mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc n₁, mul_inv_cancel, one_mul]
  have hzbre : Finite ↥N := Subtype.finite
  obtain ⟨ω₀, hω₀_fix⟩ :=
    zdp (G := ↥N) (A := A) (φ := hN_inv.restrict)
      hCop hSolv (Ω := Ω) hcompat hzbkz
  refine ⟨ω₀.val, ω₀.property, ?_⟩
  intro a
  have := hω₀_fix a
  have h_eq : ((a • ω₀ : Ω) : G) = (φ a) ω₀.val := rfl
  rw [← h_eq, this]
theorem zel
 {φ : A →* MulAut G}
 {N : Subgroup G} [N.Normal]
 (hCop : Nat.Coprime (Nat.card A) (Nat.card ↥N))
 (hSolv : Group.IsSolvable A ∨ Group.IsSolvable ↥N)
 (hN_inv : IsAInvariant φ N) {g : G}
 (hg_fix : ∀ a : A, ∃ n ∈ N, φ a g = g * n) :
 ∃ c : G, (∀ a : A, (φ a) c = c) ∧ (∃ n ∈ N, c = g * n) := by
  obtain ⟨c, hc_coset, hc_fixed⟩ :=
    zhs hCop hSolv hN_inv hg_fix
  exact ⟨c, hc_fixed, hc_coset⟩
theorem zjt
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
  exact zel
    hCopN hSolvN hN_inv hg_fix
end CosetFixed
end Od.Isaacs.Ch04
end
section
namespace Od.Isaacs.Ch04
open scoped commutatorElement
variable {G : Type*} [Group G]
section
private lemma zpt (g a b : G) :
 g * ⁅a, b⁆ * g⁻¹ = ⁅g * a, b⁆ * ⁅b, g⁆ := by
  simp only [commutatorElement_def]
  group
theorem zgp (H K : Subgroup G) :
 H ≤ Subgroup.normalizer (⁅H, K⁆ : Subgroup G) := by
  have key : ∀ h ∈ H, ∀ x ∈ (⁅H, K⁆ : Subgroup G),
      h * x * h⁻¹ ∈ (⁅H, K⁆ : Subgroup G) := by
    intro h hh x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨h', hh', k, hk, rfl⟩
      rw [zpt]
      refine Subgroup.mul_mem _ ?_ ?_
      · exact Subgroup.commutator_mem_commutator (H.mul_mem hh hh') hk
      ·
        have hKH : ⁅k, h⁆ ∈ (⁅K, H⁆ : Subgroup G) :=
          Subgroup.commutator_mem_commutator hk hh
        rwa [Subgroup.commutator_comm] at hKH
    | one => simp
    | mul x y _ _ ihx ihy =>
      have eq : h * (x * y) * h⁻¹ = (h * x * h⁻¹) * (h * y * h⁻¹) := by group
      rw [eq]
      exact Subgroup.mul_mem _ ihx ihy
    | inv x _ ihx =>
      have eq : h * x⁻¹ * h⁻¹ = (h * x * h⁻¹)⁻¹ := by group
      rw [eq]
      exact Subgroup.inv_mem _ ihx
  intro h hh
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨key h hh x, fun hx => ?_⟩
  have hh_inv : h⁻¹ ∈ H := H.inv_mem hh
  have := key h⁻¹ hh_inv (h * x * h⁻¹) hx
  have eq : h⁻¹ * (h * x * h⁻¹) * h⁻¹⁻¹ = x := by group
  rwa [eq] at this
theorem zjf (H K : Subgroup G) :
 K ≤ Subgroup.normalizer (⁅H, K⁆ : Subgroup G) := by
  rw [Subgroup.commutator_comm]
  exact zgp K H
theorem znn {H K : Subgroup G} (hsup : H ⊔ K = ⊤) :
 (⁅H, K⁆ : Subgroup G).Normal := by
  refine Subgroup.normalizer_eq_top_iff.mp ?_
  rw [← top_le_iff, ← hsup]
  exact sup_le (zgp H K)
    (zjf H K)
theorem zbi {H K : Subgroup G}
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
theorem zio {G : Type*} [Group G] [Finite G]
 {p : ℕ} [Fact p.Prime] {H : Subgroup G} (hH : IsPGroup p H) :
 Od.Isaacs.Ch03.Subgroup.IsPiGroup ({p} : Set ℕ) H := by
  intro q hq
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (G := H)).mp hH
  rw [hn] at hq
  by_cases hn0 : n = 0
  · simp [hn0] at hq
  · rw [Nat.primeFactors_prime_pow hn0 Fact.out] at hq
    simpa using hq
theorem zdc {G : Type*} [Group G] [Finite G]
 {p : ℕ} [Fact p.Prime] {H : Subgroup G}
 (hH : Od.Isaacs.Ch03.Subgroup.IsPiGroup ({p} : Set ℕ) H) :
 IsPGroup p H := by
  rw [IsPGroup.iff_card]
  exact ⟨(Nat.card H).primeFactorsList.length,
    Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (fun {q} hq_prime hq_dvd => by
      have hq_pf : q ∈ (Nat.card H).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, Nat.card_pos.ne'⟩
      simpa using hH q hq_pf)⟩
theorem zke {G : Type*} [Group G] [Finite G]
 (p : ℕ) [Fact p.Prime] :
 Od.Isaacs.Ch03.oPiCore ({p} : Set ℕ) G =
 Od.Isaacs.Ch01.opCore p G := by
  apply le_antisymm
  · exact Od.Isaacs.Ch01.zmb
      (zdc (Od.Isaacs.Ch03.oPiCore.isPiGroup ({p} : Set ℕ)))
  · exact Od.Isaacs.Ch03.Subgroup.IsPiGroup.le_oPiCore
      (zio (Od.Isaacs.Ch01.zep p G))
def actionCommutator {A G : Type*} [Group A] [Group G] (φ : A →* MulAut G) : Subgroup G :=
  Subgroup.closure {x : G | ∃ g : G, ∃ a : A, x = g * (φ a) g⁻¹}
theorem _root_.Od.Isaacs.Ch03.IsAInvariant.actionCommutator
 {A G : Type*} [Group A] [Group G] (φ : A →* MulAut G) :
 Od.Isaacs.Ch03.IsAInvariant φ (actionCommutator φ) := by
  apply Od.Isaacs.Ch03.IsAInvariant.zpf
  intro b
  have key : ∀ g : G, ∀ a : A,
      (φ b) (g * (φ a) g⁻¹) = (φ b) g * (φ (b * a * b⁻¹)) ((φ b) g)⁻¹ := by
    intro g a
    rw [map_mul (φ b)]
    congr 1
    rw [show ((φ b) g)⁻¹ = (φ b) g⁻¹ from (map_inv (φ b) g).symm,
        show φ (b * a * b⁻¹) = (φ b) * (φ a) * (φ b)⁻¹ from by rw [map_mul, map_mul, map_inv],
        MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply_self]
  ext x
  refine ⟨?_, ?_⟩
  ·
    rintro ⟨_, ⟨g, a, rfl⟩, rfl⟩
    exact ⟨(φ b) g, b * a * b⁻¹, key g a⟩
  ·
    rintro ⟨g, a, rfl⟩
    refine ⟨(φ b)⁻¹ g * (φ (b⁻¹ * a * b)) ((φ b)⁻¹ g)⁻¹,
      ⟨(φ b)⁻¹ g, b⁻¹ * a * b, rfl⟩, ?_⟩
    rw [map_mul (φ b)]
    congr 1
    · exact MulAut.apply_inv_self (M := G) (φ b) g
    rw [show ((φ b)⁻¹ g)⁻¹ = (φ b)⁻¹ g⁻¹ from (map_inv ((φ b)⁻¹) g).symm,
        show φ (b⁻¹ * a * b) = (φ b)⁻¹ * (φ a) * (φ b) from by rw [map_mul, map_mul, map_inv],
        MulAut.mul_apply, MulAut.mul_apply, MulAut.apply_inv_self, MulAut.apply_inv_self]
theorem zoy
 {A G : Type*} [Group A] [Group G] (φ : A →* MulAut G) :
 (actionCommutator φ).map (SemidirectProduct.inl : G →* G ⋊[φ] A) =
 ⁅(SemidirectProduct.inl : G →* G ⋊[φ] A).range,
 (SemidirectProduct.inr : A →* G ⋊[φ] A).range⁆ := by
  rw [actionCommutator, MonoidHom.map_closure, Subgroup.commutator_def]
  congr 1
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨g, a, rfl⟩, rfl⟩
    refine ⟨SemidirectProduct.inl g, ⟨g, rfl⟩, SemidirectProduct.inr a, ⟨a, rfl⟩, ?_⟩
    exact SemidirectProduct.zom (φ := φ) g a
  · rintro ⟨_, ⟨g, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    refine ⟨g * (φ a) g⁻¹, ⟨g, a, rfl⟩, ?_⟩
    exact (SemidirectProduct.zom (φ := φ) g a).symm
instance actionCommutator.normal {A G : Type*} [Group A] [Group G] (φ : A →* MulAut G) :
    (actionCommutator φ).Normal := by
  refine Subgroup.Normal.of_map_injective
    (φ := (SemidirectProduct.inl : G →* G ⋊[φ] A)) SemidirectProduct.inl_injective ?_
  rw [zoy]
  exact znn SemidirectProduct.znr
theorem zmd {A G : Type*} [Group A] [Group G]
 (φ : A →* MulAut G) (N : Subgroup G) :
 actionCommutator φ ≤ N ↔ ∀ a : A, ∀ g : G, (φ a) g * g⁻¹ ∈ N := by
  constructor
  · intro h a g
    have h_gen : g * (φ a) g⁻¹ ∈ actionCommutator φ :=
      Subgroup.subset_closure ⟨g, a, rfl⟩
    have h_inv : (φ a) g * g⁻¹ = (g * (φ a) g⁻¹)⁻¹ := by
      rw [show (φ a) g⁻¹ = ((φ a) g)⁻¹ from map_inv (φ a) g]
      group
    rw [h_inv]
    exact Subgroup.inv_mem _ (h h_gen)
  · intro h
    rw [actionCommutator, Subgroup.closure_le]
    rintro _ ⟨g, a, rfl⟩
    have h_form : g * (φ a) g⁻¹ = ((φ a) g * g⁻¹)⁻¹ := by
      rw [show (φ a) g⁻¹ = ((φ a) g)⁻¹ from map_inv (φ a) g]
      group
    rw [h_form]
    exact Subgroup.inv_mem _ (h a g)
theorem zgt {A G : Type*} [Group A] [Group G]
 (φ : A →* MulAut G) (N : Subgroup G) :
 actionCommutator φ ≤ N ↔ ∀ a : A, ∀ g : G, g⁻¹ * (φ a) g ∈ N := by
  rw [zmd]
  constructor
  · intro h a x
    have h' := h a x⁻¹
    rw [show (φ a) x⁻¹ = ((φ a) x)⁻¹ from map_inv (φ a) x] at h'
    have h_eq : ((φ a) x)⁻¹ * x⁻¹⁻¹ = (x⁻¹ * (φ a) x)⁻¹ := by group
    rw [h_eq] at h'
    simpa using Subgroup.inv_mem _ h'
  · intro h a x
    have h' := h a x⁻¹
    rw [show (φ a) x⁻¹ = ((φ a) x)⁻¹ from map_inv (φ a) x] at h'
    have h_eq : x⁻¹⁻¹ * ((φ a) x)⁻¹ = ((φ a) x * x⁻¹)⁻¹ := by group
    rw [h_eq] at h'
    simpa using Subgroup.inv_mem _ h'
theorem zff {A G : Type*} [Group A] [Group G]
 (φ : A →* MulAut G) :
 actionCommutator φ = ⊥ ↔ ∀ a : A, ∀ g : G, (φ a) g = g := by
  rw [eq_bot_iff, zgt]
  refine ⟨fun h a g => ?_, fun h a g => ?_⟩
  · have hg := h a g
    rw [Subgroup.mem_bot, inv_mul_eq_one] at hg
    exact hg.symm
  · rw [Subgroup.mem_bot, h a g, inv_mul_cancel]
def _root_.Od.Isaacs.Ch03.IsAInvariant.toMulAutHom {A G : Type*} [Group A] [Group G]
    {φ : A →* MulAut G} {H : Subgroup G}
    (hH : Od.Isaacs.Ch03.IsAInvariant φ H) : A →* MulAut H where
  toFun a := {
    toFun := fun h => ⟨(φ a) h.val, hH.smul_mem a h.property⟩
    invFun := fun h => ⟨(φ a)⁻¹ h.val, hH.zpd a h.property⟩
    left_inv := fun h => Subtype.ext (by
      change (φ a)⁻¹ ((φ a) h.val) = h.val
      simp)
    right_inv := fun h => Subtype.ext (by
      change (φ a) ((φ a)⁻¹ h.val) = h.val
      simp)
    map_mul' := fun x y => Subtype.ext (map_mul (φ a) x.val y.val)
  }
  map_one' := by
    ext h
    change ((φ 1 : MulAut G) h.val) = h.val
    simp
  map_mul' a b := by
    ext h
    change ((φ (a * b) : MulAut G) h.val) = ((φ a) ((φ b) h.val))
    rw [map_mul]; rfl
theorem _root_.Od.Isaacs.Ch03.IsAInvariant.zjh
 {A G : Type*} [Group A] [Group G] {φ : A →* MulAut G}
 {H : Subgroup G} (hH : Od.Isaacs.Ch03.IsAInvariant φ H)
 {K : Subgroup H} [K.Characteristic] :
 Od.Isaacs.Ch03.IsAInvariant φ (K.map H.subtype) := by
  rw [Od.Isaacs.Ch03.zn]
  intro a x hx
  rcases hx with ⟨k, hk, rfl⟩
  let ψ : A →* MulAut H := Od.Isaacs.Ch03.IsAInvariant.toMulAutHom hH
  have hK_map : K.map (ψ a).toMonoidHom = K :=
    (Subgroup.characteristic_iff_map_eq.mp inferInstance) (ψ a)
  have hk' : (ψ a) k ∈ K := by
    have : (ψ a) k ∈ K.map (ψ a).toMonoidHom := ⟨k, hk, rfl⟩
    rwa [hK_map] at this
  exact ⟨(ψ a) k, hk', rfl⟩
noncomputable def _root_.Od.Isaacs.Ch03.IsAInvariant.quotientMulAutHom
    {A G : Type*} [Group A] [Group G] {φ : A →* MulAut G}
    {N : Subgroup G} [N.Normal]
    (hN : Od.Isaacs.Ch03.IsAInvariant φ N) : A →* MulAut (G ⧸ N) where
  toFun a := QuotientGroup.congr N N (φ a) (by
    change N.map (φ a).toMonoidHom = N
    exact hN a)
  map_one' := by
    ext q
    refine QuotientGroup.induction_on q ?_
    intro g
    simp
  map_mul' a b := by
    ext q
    refine QuotientGroup.induction_on q ?_
    intro g
    simp [map_mul]
@[simp] lemma _root_.Od.Isaacs.Ch03.IsAInvariant.zen
    {A G : Type*} [Group A] [Group G] {φ : A →* MulAut G}
    {N : Subgroup G} [N.Normal]
    (hN : Od.Isaacs.Ch03.IsAInvariant φ N) (a : A) (g : G) :
    (_root_.Od.Isaacs.Ch03.IsAInvariant.quotientMulAutHom hN a)
        (QuotientGroup.mk' N g) =
      QuotientGroup.mk' N ((φ a) g) := rfl
end
end Od.Isaacs.Ch04
end
section
namespace Od.Isaacs.Ch04
open scoped commutatorElement
variable {G : Type*} [Group G]
section
theorem zge
 {A G : Type*} [Group A] [Group G] [Finite A] [Finite G]
 {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
 (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G) :
 Subgroup.fixedPointsOfMulAut φ ⊔ actionCommutator φ = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hN_inv : Od.Isaacs.Ch03.IsAInvariant φ (actionCommutator φ) :=
    Od.Isaacs.Ch03.IsAInvariant.actionCommutator φ
  have hg_fix : ∀ a : A, ∃ n ∈ actionCommutator φ, (φ a) g = g * n := by
    intro a
    refine ⟨g⁻¹ * (φ a) g, ?_, ?_⟩
    · exact (zgt φ (actionCommutator φ)).mp le_rfl a g
    · group
  obtain ⟨c, hc_fix, ⟨n, hn_mem, hc_eq⟩⟩ :=
    zjt hCop hSolv hN_inv hg_fix
  have hc_mem : c ∈ Subgroup.fixedPointsOfMulAut φ := hc_fix
  have hg_eq : g = c * n⁻¹ := by rw [hc_eq]; group
  rw [hg_eq]
  exact Subgroup.mul_mem_sup hc_mem ((actionCommutator φ).inv_mem hn_mem)
end
end Od.Isaacs.Ch04
end
section
namespace Od.Isaacs.Ch04
open scoped commutatorElement
variable {G : Type*} [Group G]
section
theorem zft
 {A G : Type*} [Group A] [Group G] [Finite A] [Finite G]
 {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
 (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G)
 (h_triv : ∀ a : A, ∀ h ∈ actionCommutator φ, (φ a) h = h) :
 actionCommutator φ = ⊥ := by
  rw [zff]
  intro a g
  have h_top : g ∈ Subgroup.fixedPointsOfMulAut φ ⊔ actionCommutator φ := by
    rw [zge hCop hSolv]
    exact Subgroup.mem_top _
  rw [Subgroup.mem_sup_of_normal_right] at h_top
  obtain ⟨c, hc_fix, x, hx_ac, h_eq⟩ := h_top
  rw [← h_eq, map_mul, hc_fix a, h_triv a x hx_ac]
end
end Od.Isaacs.Ch04
end
section
namespace Od.Isaacs.Ch06
section
def IsFrobeniusAction (A N : Type*) [Group A] [Group N] [MulDistribMulAction A N] : Prop :=
  ∀ a : A, a ≠ 1 → ∀ n : N, n ≠ 1 → a • n ≠ n
variable {A N : Type*} [Group A] [Group N] [MulDistribMulAction A N]
namespace IsFrobeniusAction
theorem zox (h : IsFrobeniusAction A N) {a : A} (ha : a ≠ 1) :
 MulAction.fixedBy N a = {1} := by
  ext n
  simp only [MulAction.mem_fixedBy, Set.mem_singleton_iff]
  refine ⟨fun hn => ?_, ?_⟩
  · by_contra hne; exact h a ha n hne hn
  · rintro rfl; exact smul_one a
def zlr (M : Subgroup N)
    (hM : ∀ a : A, ∀ m ∈ M, a • m ∈ M) : MulDistribMulAction A M := by
  letI : SMul A M := ⟨fun a m => ⟨a • (m : N), hM a m m.2⟩⟩
  exact Subtype.coe_injective.mulDistribMulAction M.subtype (fun _ _ => rfl)
theorem actorSubgroup (h : IsFrobeniusAction A N) (B : Subgroup A) :
 IsFrobeniusAction B N := by
  intro b hb n hn hfix
  have hbA : (b : A) ≠ 1 := fun hbA => hb (Subtype.ext hbA)
  exact h (b : A) hbA n hn ((Subgroup.smul_def b n).symm.trans hfix)
def zir (M : Subgroup N) [M.Normal]
    (hM : ∀ a : A, ∀ m ∈ M, a • m ∈ M) (a : A) : MulAut (N ⧸ M) := by
  let f : N ⧸ M →* N ⧸ M :=
    QuotientGroup.map M M (MulDistribMulAction.toMulAut A N a).toMonoidHom
      (by
        intro m hm
        exact hM a m hm)
  let g : N ⧸ M →* N ⧸ M :=
    QuotientGroup.map M M (MulDistribMulAction.toMulAut A N a⁻¹).toMonoidHom
      (by
        intro m hm
        exact hM a⁻¹ m hm)
  exact MonoidHom.toMulEquiv f g
    (by
      ext n
      simp [f, g])
    (by
      ext n
      simp [f, g])
def zor (M : Subgroup N) [M.Normal]
    (hM : ∀ a : A, ∀ m ∈ M, a • m ∈ M) : A →* MulAut (N ⧸ M) where
  toFun := zir M hM
  map_one' := by
    ext q
    refine QuotientGroup.induction_on q ?_
    intro n
    simp [zir]
  map_mul' := by
    intro a b
    ext q
    refine QuotientGroup.induction_on q ?_
    intro n
    simp [zir, mul_smul]
def zdu (M : Subgroup N) [M.Normal]
    (hM : ∀ a : A, ∀ m ∈ M, a • m ∈ M) : MulDistribMulAction A (N ⧸ M) :=
  MulDistribMulAction.compHom (N ⧸ M) (zor M hM)
theorem zps [Fintype A] [Fintype N] (h : IsFrobeniusAction A N) :
 Fintype.card N ≡ 1 [MOD Fintype.card A] := by
  classical
  have : Fintype (MulAction.orbitRel.Quotient A N) := Quotient.fintype _
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group A N
  have h_one : Fintype.card (MulAction.fixedBy N (1 : A)) = Fintype.card N := by
    have h_eq : MulAction.fixedBy N (1 : A) = Set.univ := by
      ext n; simp
    calc Fintype.card (MulAction.fixedBy N (1 : A))
        = Fintype.card ((Set.univ : Set N) : Type _) :=
          Fintype.card_congr (Equiv.setCongr h_eq)
      _ = Fintype.card N := Fintype.card_congr (Equiv.Set.univ N)
  have hzbnz : ∀ a ∈ Finset.univ.erase (1 : A),
      Fintype.card (MulAction.fixedBy N a) = 1 := by
    intro a ha
    have ha_ne : a ≠ 1 := (Finset.mem_erase.mp ha).1
    have h_eq := zox h ha_ne
    calc Fintype.card (MulAction.fixedBy N a)
        = Fintype.card (({1} : Set N) : Type _) :=
          Fintype.card_congr (Equiv.setCongr h_eq)
      _ = 1 := by simp
  have hLHS : ∑ a : A, Fintype.card (MulAction.fixedBy N a)
            = Fintype.card N + (Fintype.card A - 1) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (1 : A)), h_one,
        Finset.sum_congr rfl hzbnz, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, add_comm]
  rw [hLHS] at hburn
  have : Nonempty (MulAction.orbitRel.Quotient A N) := ⟨⟦1⟧⟩
  set k := Fintype.card (MulAction.orbitRel.Quotient A N)
  set a := Fintype.card A
  set n := Fintype.card N
  have ha_pos : 0 < a := Fintype.card_pos
  have hn_pos : 0 < n := Fintype.card_pos
  have hk_pos : 0 < k := Fintype.card_pos
  have hdvd : a ∣ n - 1 := by
    refine ⟨k - 1, ?_⟩
    rw [mul_comm a (k - 1), tsub_mul, one_mul]
    omega
  exact ((Nat.modEq_iff_dvd' hn_pos).mpr hdvd).symm
theorem zqz [Fintype A] [Fintype N] (h : IsFrobeniusAction A N) :
 Nat.Coprime (Fintype.card N) (Fintype.card A) := by
  unfold Nat.Coprime
  rw [(zps h).gcd_eq, Nat.gcd_one_left]
end IsFrobeniusAction
end
end Od.Isaacs.Ch06
end
section
namespace Od.Isaacs.Ch06
section
def actionFixedPoints {A U : Type*} [Group A] [Group U]
    (φ : A →* MulAut U) (H : Subgroup A) : Subgroup U :=
  Subgroup.fixedPointsOfMulAut (φ.comp H.subtype)
@[simp]
theorem znh {A U : Type*} [Group A] [Group U]
 {φ : A →* MulAut U} {H : Subgroup A} {u : U} :
 u ∈ actionFixedPoints φ H ↔ ∀ h : H, (φ h) u = u :=
  Iff.rfl
def actionFixedBy {A U : Type*} [Group A] [Group U]
    (φ : A →* MulAut U) (a : A) : Subgroup U where
  carrier := {u | (φ a) u = u}
  one_mem' := map_one (φ a)
  mul_mem' := by
    intro u v hu hv
    change (φ a) (u * v) = u * v
    rw [map_mul, hu, hv]
  inv_mem' := by
    intro u hu
    change (φ a) u⁻¹ = u⁻¹
    rw [map_inv, hu]
@[simp]
theorem zht {A U : Type*} [Group A] [Group U]
 {φ : A →* MulAut U} {a : A} {u : U} :
 u ∈ actionFixedBy φ a ↔ (φ a) u = u :=
  Iff.rfl
theorem zfg
 {A U : Type*} [Group A] [Group U] (φ : A →* MulAut U) (a : A) :
 actionFixedBy φ a = actionFixedPoints φ (Subgroup.zpowers a) := by
  ext u
  constructor
  · intro hu h
    have hh : (h : A) ∈ Subgroup.closure ({a} : Set A) := by
      simpa [Subgroup.zpowers_eq_closure] using h.property
    refine Subgroup.closure_induction
      (p := fun b _ => (φ b) u = u) ?mem ?one ?mul ?inv hh
    · intro b hb
      rw [Set.mem_singleton_iff.mp hb]
      exact hu
    · simp
    · intro b c _ _ hb hc
      simp [map_mul, hc, hb]
    · intro b _ hb
      calc
        (φ b⁻¹) u = (φ b)⁻¹ u := by rw [map_inv]
        _ = (φ b)⁻¹ ((φ b) u) := by rw [hb]
        _ = u := by simp
  · intro hu
    exact hu ⟨a, Subgroup.mem_zpowers a⟩
def ze {A U : Type*} [Group A] [Group U]
    (φ : A →* MulAut U) : Subgroup U :=
  Subgroup.closure {u | ∃ a : A, a ≠ 1 ∧ u ∈ actionFixedBy φ a}
theorem zec
 {A U : Type*} [Group A] [Group U] {φ : A →* MulAut U} {a : A} (ha : a ≠ 1) :
 actionFixedBy φ a ≤ ze φ := by
  intro u hu
  exact Subgroup.subset_closure ⟨a, ha, hu⟩
theorem zbp
 {A U : Type*} [Group A] [Group U] {φ : A →* MulAut U} {L : Subgroup U} :
 ze φ ≤ L ↔
 ∀ a : A, a ≠ 1 → actionFixedBy φ a ≤ L := by
  constructor
  · intro h a ha
    exact (zec (φ := φ) ha).trans h
  · intro h
    rw [ze]
    exact (Subgroup.closure_le _).mpr (by
      rintro u ⟨a, ha, hu⟩
      exact h a ha hu)
theorem zga
 {A N : Type*} [Group A] [Group N] [MulDistribMulAction A N]
 {M : Subgroup N} [MulDistribMulAction A M]
 (hcompat : ∀ a : A, ∀ m : M, ((a • m : M) : N) = a • (m : N))
 (hMtop : ze (MulDistribMulAction.toMulAut A M) = ⊤) :
 M ≤ ze (MulDistribMulAction.toMulAut A N) := by
  let φM : A →* MulAut M := MulDistribMulAction.toMulAut A M
  let φN : A →* MulAut N := MulDistribMulAction.toMulAut A N
  let K : Subgroup N := ze φN
  intro n hn
  let m : M := ⟨n, hn⟩
  have hm : m ∈ ze φM := by
    rw [hMtop]
    exact Subgroup.mem_top m
  rw [ze] at hm
  have hmK : (m : N) ∈ K := by
    refine Subgroup.closure_induction
      (p := fun (x : M) _ => (x : N) ∈ K) ?mem ?one ?mul ?inv hm
    · rintro x ⟨a, ha, hx⟩
      have hxN : a • (x : N) = (x : N) := by
        have hx' := congrArg (fun y : M => (y : N)) hx
        simpa [φM, hcompat a x] using hx'
      exact Subgroup.subset_closure ⟨a, ha, by simpa [φN] using hxN⟩
    · simp [K]
    · intro x y _ _ hx hy
      exact K.mul_mem hx hy
    · intro x _ hx
      exact K.inv_mem hx
  change (m : N) ∈ K
  exact hmK
theorem zmi
 {A U : Type*} [Group A] [Group U] {φ : A →* MulAut U}
 {a b : A} (hab : a * b = b * a) :
 ∀ u ∈ actionFixedBy φ a, (φ b) u ∈ actionFixedBy φ a := by
  intro u hu
  calc
    (φ a) ((φ b) u) = (φ (a * b)) u := by simp [map_mul]
    _ = (φ (b * a)) u := by rw [hab]
    _ = (φ b) ((φ a) u) := by simp [map_mul]
    _ = (φ b) u := by rw [hu]
theorem zhb
 {A U : Type*} [Group A] [Group U] [IsMulCommutative A] (φ : A →* MulAut U) :
 ∀ b : A, ∀ u ∈ ze φ,
 (φ b) u ∈ ze φ := by
  intro b u hu
  rw [ze] at hu ⊢
  refine Subgroup.closure_induction
    (p := fun u _ => (φ b) u ∈
      Subgroup.closure {u | ∃ a : A, a ≠ 1 ∧ u ∈ actionFixedBy φ a})
    ?mem ?one ?mul ?inv hu
  · rintro u ⟨a, ha, hu⟩
    exact Subgroup.subset_closure
      ⟨a, ha, zmi (φ := φ)
        (‹IsMulCommutative A›.is_comm.comm a b) u hu⟩
  · simp
  · intro u v _ _ hu hv
    simpa [map_mul] using Subgroup.mul_mem _ hu hv
  · intro u _ hu
    simpa [map_inv] using Subgroup.inv_mem _ hu
theorem zkl
 {A N : Type*} [Group A] [Finite A] [Group N] [Finite N] [MulDistribMulAction A N]
 {M : Subgroup N} [M.Normal]
 (hM : ∀ a : A, ∀ m ∈ M, a • m ∈ M)
 (hCopAM : Nat.Coprime (Nat.card A) (Nat.card M))
 (hfixed : ∀ a : A, a ≠ 1 →
 actionFixedBy (MulDistribMulAction.toMulAut A N) a ≤ M) :
 @IsFrobeniusAction A (N ⧸ M) _ _
 (IsFrobeniusAction.zdu M hM) := by
  classical
  let : MulDistribMulAction A (N ⧸ M) :=
    IsFrobeniusAction.zdu M hM
  intro a ha q hq_ne hfix
  revert hq_ne hfix
  refine QuotientGroup.induction_on q ?_
  intro n hq_ne hfix
  let φ : A →* MulAut N := MulDistribMulAction.toMulAut A N
  let P : Subgroup A :=
    { carrier := {b | ∃ m ∈ M, φ b n = n * m}
      one_mem' := by
        refine ⟨1, M.one_mem, ?_⟩
        simp [φ]
      mul_mem' := by
        intro b c hb hc
        rcases hb with ⟨mb, hmb, hb⟩
        rcases hc with ⟨mc, hmc, hc⟩
        refine ⟨mb * (φ b) mc, M.mul_mem hmb (hM b mc hmc), ?_⟩
        calc
          φ (b * c) n = φ b (φ c n) := by
            change (b * c) • n = b • c • n
            rw [mul_smul]
          _ = φ b (n * mc) := by rw [hc]
          _ = φ b n * φ b mc := by simp
          _ = n * (mb * φ b mc) := by rw [hb]; group
      inv_mem' := by
        intro b hb
        rcases hb with ⟨m, hm, hb⟩
        refine ⟨((φ b⁻¹) m)⁻¹, M.inv_mem (hM b⁻¹ m hm), ?_⟩
        have hb' : n = φ b⁻¹ n * φ b⁻¹ m := by
          calc
            n = φ b⁻¹ (φ b n) := by simp [φ]
            _ = φ b⁻¹ (n * m) := by rw [hb]
            _ = φ b⁻¹ n * φ b⁻¹ m := by simp
        calc
          φ b⁻¹ n = (φ b⁻¹ n * φ b⁻¹ m) * (φ b⁻¹ m)⁻¹ := by group
          _ = n * (φ b⁻¹ m)⁻¹ := by rw [← hb'] }
  have haP : a ∈ P := by
    have hfix' : ((a • n : N) : N ⧸ M) = (n : N ⧸ M) := hfix
    have hdiv : (a • n) / n ∈ M := (QuotientGroup.eq_iff_div_mem (N := M)).mp hfix'
    have hMN : M.Normal := inferInstance
    have hm : n⁻¹ * (a • n) ∈ M := by
      rw [← hMN.mem_comm_iff]
      simpa [div_eq_mul_inv] using hdiv
    refine ⟨n⁻¹ * (a • n), hm, ?_⟩
    simp [φ]
  let C : Subgroup A := Subgroup.zpowers a
  let φC : C →* MulAut N := φ.comp C.subtype
  have hzboa : C ≤ P := Subgroup.zpowers_le.mpr haP
  have hzbla : Od.Isaacs.Ch03.IsAInvariant φC M := by
    rw [Od.Isaacs.Ch03.zn]
    intro c m hm
    exact hM (c : A) m hm
  have hCopCM : Nat.Coprime (Nat.card C) (Nat.card M) :=
    hCopAM.coprime_dvd_left (Subgroup.card_subgroup_dvd_card C)
  have : IsCyclic C := Subgroup.isCyclic_zpowers a
  let : CommGroup C := IsCyclic.commGroup
  have hSolvC : Group.IsSolvable C ∨ Group.IsSolvable M := Or.inl inferInstance
  have hg_fix_C : ∀ c : C, ∃ m ∈ M, φC c n = n * m := by
    intro c
    simpa [φC, P] using hzboa c.2
  obtain ⟨x, hx_fixed, hx_coset⟩ :=
    Od.Isaacs.Ch04.zel
      (A := C) (G := N) (φ := φC) hCopCM hSolvC hzbla hg_fix_C
  have hxM : x ∈ M :=
    hfixed a ha (by
      have := hx_fixed ⟨a, Subgroup.mem_zpowers a⟩
      simpa [φC, φ] using this)
  rcases hx_coset with ⟨m, hm, hx_eq⟩
  have hnM : n ∈ M := by
    have hxm : x * m⁻¹ ∈ M := M.mul_mem hxM (M.inv_mem hm)
    convert hxm using 1
    rw [hx_eq]
    group
  exact hq_ne ((QuotientGroup.eq_one_iff n).mpr hnM)
theorem zpg {G : Type*} [Group G] {K : Subgroup G}
 (hcomm : _root_.commutator G ≤ K) : K.Normal := by
  rw [_root_.commutator_def] at hcomm
  exact (Subgroup.commutator_top_left_le_iff (H := K)).mp
    ((Subgroup.commutator_mono le_rfl (show K ≤ (⊤ : Subgroup G) from le_top)).trans hcomm)
theorem znj
 {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
 (P : Sylow p G) {K : Subgroup G} (hpK : p ∣ K.index) :
 ¬ (P : Subgroup G) ≤ K := by
  intro hPK
  exact P.not_dvd_index (hpK.trans (Subgroup.index_dvd_of_le hPK))
theorem zdr
 {A N : Type*} [Group A] [Finite A] [Group N] [Finite N] [MulDistribMulAction A N]
 {K : Subgroup N} {p : ℕ} [Fact p.Prime]
 (hCop : Nat.Coprime (Nat.card A) (Nat.card N))
 (hSolv : Group.IsSolvable A ∨ Group.IsSolvable N)
 (hpK : p ∣ K.index)
 (hproper : ∀ P : Subgroup N,
 (∀ a : A, ∀ n ∈ P, a • n ∈ P) → P ≠ ⊤ → P ≤ K) :
 ∃ P : Sylow p N,
 Od.Isaacs.Ch03.IsAInvariant (MulDistribMulAction.toMulAut A N) (P : Subgroup N) ∧
 (P : Subgroup N) = ⊤ := by
  let φ : A →* MulAut N := MulDistribMulAction.toMulAut A N
  obtain ⟨P, hP_inv⟩ :=
    Od.Isaacs.Ch04.zme (G := N) (A := A) (φ := φ)
      hCop hSolv p
  refine ⟨P, hP_inv, ?_⟩
  by_contra hP_top
  have hzbob : ∀ a : A, ∀ n ∈ (P : Subgroup N), a • n ∈ (P : Subgroup N) := by
    rw [Od.Isaacs.Ch03.zn] at hP_inv
    intro a n hn
    simpa [φ] using hP_inv a n hn
  have hzboc : (P : Subgroup N) ≤ K :=
    hproper (P : Subgroup N) hzbob hP_top
  exact znj P hpK hzboc
theorem zid
 {A N : Type*} [Group A] [Group N] [Finite N] [Nontrivial N] [Group.IsSolvable N]
 [MulDistribMulAction A N] {K : Subgroup N}
 (hproper : ∀ P : Subgroup N,
 (∀ a : A, ∀ n ∈ P, a • n ∈ P) → P ≠ ⊤ → P ≤ K) :
 _root_.commutator N ≤ K := by
  let φ : A →* MulAut N := MulDistribMulAction.toMulAut A N
  have hcomm_inv : Od.Isaacs.Ch03.IsAInvariant φ (_root_.commutator N) :=
    Od.Isaacs.Ch03.IsAInvariant.zqs φ
  have hcomm_smul :
      ∀ a : A, ∀ n ∈ _root_.commutator N, a • n ∈ _root_.commutator N := by
    rw [Od.Isaacs.Ch03.zn] at hcomm_inv
    intro a n hn
    simpa [φ] using hcomm_inv a n hn
  exact hproper (_root_.commutator N) hcomm_smul
    (Group.IsSolvable.commutator_lt_top_of_nontrivial N).ne
end
end Od.Isaacs.Ch06
end
section
namespace Od.GroupTheory
private theorem znm
 {G : Type*} [Group G] [Finite G] {C F : Subgroup G} [C.Normal]
 (hzti : ¬ C ≤ F) :
 ∃ K : Subgroup G, K.Normal ∧ K ≤ C ∧ ¬ K ≤ F ∧
 ∀ K' : Subgroup G, K'.Normal → K' ≤ K → ¬ K' ≤ F → K ≤ K' := by
  classical
  let S : Set (Subgroup G) := {K | K.Normal ∧ K ≤ C ∧ ¬ K ≤ F}
  have hS_fin : S.Finite := Set.toFinite S
  have hztj : S.Nonempty := ⟨C, inferInstance, le_rfl, hzti⟩
  obtain ⟨K, hK_min⟩ := hS_fin.exists_minimal hztj
  obtain ⟨⟨hztg, hzss, hzsf⟩, hzbev⟩ := hK_min
  refine ⟨K, hztg, hzss, hzsf, ?_⟩
  intro K' hzwt hK'_le hzbad
  have hzbod : K' ∈ S := ⟨hzwt, hK'_le.trans hzss, hzbad⟩
  exact hzbev hzbod hK'_le
private theorem zjp
 {G : Type*} [Group G] {K F : Subgroup G}
 (hzss : K ≤ Subgroup.centralizer (F : Set G)) :
 (K ⊓ F).subgroupOf K ≤ Subgroup.center K := by
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro y
  apply Subtype.ext
  have hx_inf : (x : G) ∈ K ⊓ F := hx
  have hxF : (x : G) ∈ F := hx_inf.2
  have hyC : (y : G) ∈ Subgroup.centralizer (F : Set G) := hzss y.2
  exact (Subgroup.mem_centralizer_iff.mp hyC (x : G) hxF).symm
theorem zit
 {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] :
 Subgroup.centralizer ((Od.Isaacs.Ch01.fitting G : Subgroup G) : Set G) ≤
 Od.Isaacs.Ch01.fitting G := by
  classical
  set F : Subgroup G := Od.Isaacs.Ch01.fitting G with hF_def
  set C : Subgroup G := Subgroup.centralizer (F : Set G) with hC_def
  have hzbrf : F.Normal := by
    dsimp [F]
    infer_instance
  have hzry : C.Normal := by
    dsimp [C]
    exact Subgroup.normal_centralizer
  by_contra hzti
  obtain ⟨K, hztg, hzss, hzsf, hK_min⟩ :=
    znm (C := C) (F := F) hzti
  have hzboe : K.Normal := hztg
  have hzbhr : K ≠ ⊥ := by
    intro hK_bot
    apply hzsf
    rw [hK_bot]
    exact bot_le
  have hcomm_lt : ⁅K, K⁆ < K := Group.IsSolvable.commutator_lt_of_ne_bot hzbhr
  have hcomm_le_F : ⁅K, K⁆ ≤ F := by
    by_contra hcomm_not_le_F
    have hzbew : K ≤ ⁅K, K⁆ :=
      hK_min ⁅K, K⁆ inferInstance (Subgroup.commutator_le_left K K) hcomm_not_le_F
    exact hcomm_lt.not_ge hzbew
  let N : Subgroup K := (K ⊓ F).subgroupOf K
  have hzrk : N.Normal := by
    dsimp [N]
    infer_instance
  have hzbae : N ≤ Subgroup.center K := by
    dsimp [N]
    exact zjp hzss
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
    exact hzbae
  have hzbql : Group.IsNilpotent K :=
    Subgroup.isNilpotent_of_ker_le_center (QuotientGroup.mk' N) hker_le_center
  have hzzh : K ≤ Od.Isaacs.Ch01.fitting G :=
    Od.Isaacs.Ch01.zcs
  apply hzsf
  simpa [F, hF_def] using hzzh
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
theorem IsElementaryAbelian.zqf [Fact p.Prime] [Finite G]
    (h : IsElementaryAbelian p G) :
    letI : IsMulCommutative G := IsMulCommutative.of_comm h.comm
    letI := h.zmodModule
    Nat.log p (Nat.card G) = Module.finrank (ZMod p) (Additive G) := by
  let : IsMulCommutative G := IsMulCommutative.of_comm h.comm
  let := h.zmodModule
  rw [h.card_eq_pow_finrank, Nat.log_pow (Fact.out : p.Prime).one_lt]
end Bridge
variable (G : Type*) [Group G]
noncomputable def pRank (p : ℕ) : ℕ :=
  ⨆ A : {A : Subgroup G // A.IsElementaryAbelian p}, Nat.log p (Nat.card (A.val : Subgroup G))
noncomputable def rank : ℕ :=
  ⨆ p : {p : ℕ // p.Prime}, pRank G p.1
variable {G}
section Properties
variable {p : ℕ}
theorem zpl : (⊥ : Subgroup G).IsElementaryAbelian p :=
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
theorem zpw :
 Nonempty {A : Subgroup G // A.IsElementaryAbelian p} :=
  ⟨⟨⊥, zpl⟩⟩
theorem zpr [Finite G] :
    BddAbove (Set.range fun A : {A : Subgroup G // A.IsElementaryAbelian p} =>
      Nat.log p (Nat.card (A.val : Subgroup G))) := by
  refine ⟨Nat.log p (Nat.card G), ?_⟩
  rintro _ ⟨A, rfl⟩
  exact Nat.log_mono_right (Subgroup.card_le_card_group A.val)
theorem le_pRank [Finite G] (A : Subgroup G) (hA : A.IsElementaryAbelian p) :
 Nat.log p (Nat.card A) ≤ pRank G p :=
  le_ciSup zpr (⟨A, hA⟩ : {A : Subgroup G // A.IsElementaryAbelian p})
theorem znu [Finite G] {n : ℕ} :
 pRank G p ≤ n ↔ ∀ A : Subgroup G, A.IsElementaryAbelian p → Nat.log p (Nat.card A) ≤ n := by
  have := zpw (G := G) (p := p)
  rw [pRank, ciSup_le_iff zpr]
  constructor
  · intro h A hA
    exact h ⟨A, hA⟩
  · intro h A
    exact h A.val A.2
theorem zbr [Finite G] {n : ℕ}
 (hnpos : 0 < n) (hn : n ≤ pRank G p) :
 ∃ A : Subgroup G, A.IsElementaryAbelian p ∧ n ≤ Nat.log p (Nat.card A) := by
  by_contra hnone
  push Not at hnone
  have hrank_le : pRank G p ≤ n - 1 := by
    rw [znu]
    intro A hA
    have hlt : Nat.log p (Nat.card A) < n := hnone A hA
    omega
  omega
theorem zpj [Finite G] [Fact p.Prime] {n : ℕ} (A : Subgroup G)
 (hA : A.IsElementaryAbelian p) (hcard : Nat.card A = p ^ n) :
 n ≤ pRank G p := by
  have := le_pRank A hA
  rwa [hcard, Nat.log_pow (Fact.out : p.Prime).one_lt] at this
theorem IsElementaryAbelian.zqm [Finite G] [Fact p.Prime]
 (hG : IsElementaryAbelian p G) :
 Nat.log p (Nat.card G) ≤ pRank G p := by
  have : IsMulCommutative G := IsMulCommutative.of_comm hG.comm
  have htop : (⊤ : Subgroup G).IsElementaryAbelian p :=
    IsElementaryAbelian.of_mulEquiv Subgroup.topEquiv.symm hG
  refine zpj ⊤ htop ?_
  rw [Subgroup.card_top, hG.zqf]
  exact hG.card_eq_pow_finrank
theorem zng [Finite G] {H : Type*} [Group H] [Finite H]
 {f : H →* G} (hf : Function.Injective f) :
 pRank H p ≤ pRank G p := by
  rw [znu]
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
theorem zqp [Finite G] (hp : 2 ≤ p) :
 pRank G p ≤ Nat.log 2 (Nat.card G) := by
  rw [znu]
  intro A _
  calc
    Nat.log p (Nat.card A) ≤ Nat.log 2 (Nat.card A) :=
      Nat.log_anti_left (by norm_num) hp
    _ ≤ Nat.log 2 (Nat.card G) := Nat.log_mono_right (Subgroup.card_le_card_group A)
theorem zqe [Finite G] :
    BddAbove (Set.range fun p : {p : ℕ // p.Prime} => pRank G p.1) := by
  refine ⟨Nat.log 2 (Nat.card G), ?_⟩
  rintro _ ⟨p, rfl⟩
  exact zqp p.2.two_le
theorem zqd [Finite G] (p : ℕ) [Fact p.Prime] : pRank G p ≤ rank G :=
  le_ciSup zqe (⟨p, (Fact.out : p.Prime)⟩ : {p : ℕ // p.Prime})
theorem rank_le_iff [Finite G] {n : ℕ} :
 rank G ≤ n ↔ ∀ p : ℕ, p.Prime → pRank G p ≤ n := by
  have : Nonempty {p : ℕ // p.Prime} := ⟨⟨2, Nat.prime_two⟩⟩
  rw [rank, ciSup_le_iff zqe]
  constructor
  · intro h p hp
    exact h ⟨p, hp⟩
  · intro h p
    exact h p.1 p.2
theorem rank_le_of_injective [Finite G] {H : Type*} [Group H] [Finite H]
 {f : H →* G} (hf : Function.Injective f) :
 rank H ≤ rank G := by
  rw [rank_le_iff]
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  exact (zng hf).trans (zqd (G := G) p)
end Rank
end Od.GroupTheory
end
section
namespace Od.GroupTheory
open Od.Isaacs
variable {G : Type*} [Group G]
def derivedInG (H : Subgroup G) : Subgroup G :=
  (commutator ↥H).map H.subtype
def opiCoreInG (π : Set ℕ) (H : Subgroup G) : Subgroup G :=
  (Ch03.oPiCore π ↥H).map H.subtype
theorem zk (π : Set ℕ) (H : Subgroup G) : opiCoreInG π H ≤ H :=
  Subgroup.map_subtype_le _
theorem zle (π : Set ℕ) (H : Subgroup G) :
 Nat.card ↥(opiCoreInG π H) = Nat.card ↥(Ch03.oPiCore π ↥H) :=
  (Nat.card_congr (Subgroup.equivMapOfInjective _ H.subtype
    H.subtype_injective).toEquiv).symm
theorem zb [Finite G] (π : Set ℕ) (H : Subgroup G) :
 Subgroup.IsPiSubgroup π (opiCoreInG π H) := by
  intro r hr
  rw [zle] at hr
  exact Ch03.oPiCore.isPiGroup π r hr
theorem zr [Finite G] {π : Set ℕ}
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
theorem zdx [Finite G] {π : Set ℕ}
 {H K : Subgroup G} (hHpi : Subgroup.IsPiSubgroup π H)
 (hKpi : Subgroup.IsPiSubgroup πᶜ K) :
 H ⊓ K = ⊥ := by
  refine zr inf_le_left hHpi ?_
  intro r hr
  exact hKpi r
    (Nat.primeFactors_mono (Subgroup.card_dvd_of_le inf_le_right) Nat.card_pos.ne' hr)
theorem zkp [Finite G] {π : Set ℕ} {H : Subgroup G}
 (hHpi : Subgroup.IsPiSubgroup π H) :
 opiCoreInG πᶜ H = ⊥ :=
  zr
    (zk πᶜ H) hHpi (zb πᶜ H)
theorem zbf [Finite G]
 {π : Set ℕ} {H K : Subgroup G} (hHpi : Subgroup.IsPiSubgroup π H)
 (hKpi : Subgroup.IsPiSubgroup πᶜ K) :
 Nat.Coprime (Nat.card ↥H) (Nat.card ↥K) :=
  Od.Isaacs.Ch03.Nat.zi
    (π := π) Nat.card_pos.ne' Nat.card_pos.ne' hHpi hKpi
theorem zgc [Finite G]
 {π : Set ℕ} {H : Subgroup G} (hHpi : Subgroup.IsPiSubgroup π H)
 {x : G} (hxH : x ∈ H) (hxpi : Subgroup.IsPiSubgroup πᶜ (Subgroup.zpowers x)) :
 x = 1 := by
  have hZle : Subgroup.zpowers x ≤ H := Subgroup.zpowers_le.mpr hxH
  have hZbot : Subgroup.zpowers x = ⊥ :=
    zr hZle hHpi hxpi
  have hxZ : x ∈ Subgroup.zpowers x := Subgroup.mem_zpowers x
  rw [hZbot] at hxZ
  exact Subgroup.mem_bot.mp hxZ
theorem zgr [Finite G]
 {π : Set ℕ} {H : Subgroup G}
 (htriv : ∀ x : G, x ∈ H → Subgroup.IsPiSubgroup πᶜ (Subgroup.zpowers x) → x = 1) :
 Subgroup.IsPiSubgroup π H := by
  intro q hq
  by_contra hq_not_pi
  have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
  obtain ⟨x, hx_order⟩ :=
    exists_prime_orderOf_dvd_card' (G := ↥H) q (Nat.mem_primeFactors.mp hq).2.1
  have hxH : (x : G) ∈ H := x.2
  have hZpi : Subgroup.IsPiSubgroup πᶜ (Subgroup.zpowers (x : G)) := by
    intro r hr
    have hZcard : Nat.card ↥(Subgroup.zpowers (x : G)) = q := by
      rw [Nat.card_zpowers]
      exact (orderOf_injective H.subtype (Subgroup.subtype_injective H) x).trans hx_order
    have hrq : r = q := by
      rw [hZcard, Nat.Prime.primeFactors (Fact.out : q.Prime), Finset.mem_singleton] at hr
      exact hr
    rw [hrq]
    simpa using hq_not_pi
  have hx_one : (x : G) = 1 := htriv (x : G) hxH hZpi
  have hx_sub_one : x = 1 := Subtype.ext hx_one
  have hq_one : q = 1 := by
    rw [← hx_order, hx_sub_one, orderOf_one]
  exact (Fact.out : q.Prime).ne_one hq_one
theorem zhv [Finite G] {q : ℕ} [Fact q.Prime]
 {H : Subgroup G} (hH : IsPGroup q ↥H) : Subgroup.IsPiSubgroup {q} H :=
  Subgroup.zni hH rfl
theorem zbj [Finite G] {q : ℕ} [Fact q.Prime]
 {H : Subgroup G} (hH : Subgroup.IsPiSubgroup {q} H) : IsPGroup q ↥H :=
  IsPGroup.of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne'
    (fun {d} hd hdvd => Set.mem_singleton_iff.mp
      (hH d (Nat.mem_primeFactors.mpr ⟨hd, hdvd, Nat.card_pos.ne'⟩))))
theorem zjg [Finite G] {q : ℕ} [Fact q.Prime]
 (H : Subgroup G) : IsPGroup q ↥(opiCoreInG ({q} : Set ℕ) H) :=
  zbj (zb ({q} : Set ℕ) H)
theorem zf {π : Set ℕ} {H N : Subgroup G}
 (hNH : N ≤ H) (hNnorm : (N.subgroupOf H).Normal)
 (hNpi : Subgroup.IsPiSubgroup π N) :
 N ≤ opiCoreInG π H := by
  have := hNnorm
  have hzblb : Ch03.Subgroup.IsPiGroup π (N.subgroupOf H) := by
    intro r hr
    refine hNpi r ?_
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNH).toEquiv] at hr
  calc N = (N.subgroupOf H).map H.subtype :=
      (Subgroup.map_subgroupOf_eq_of_le hNH).symm
    _ ≤ (Ch03.oPiCore π ↥H).map H.subtype :=
        Subgroup.map_mono (Ch03.Subgroup.IsPiGroup.le_oPiCore hzblb)
    _ = opiCoreInG π H := rfl
theorem zh (π : Set ℕ) (H : Subgroup G) :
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
theorem zfl (π : Set ℕ) {A H : Subgroup G}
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
theorem zpu {H A : Subgroup G} {π : Set ℕ} {Q : Subgroup G} :
 Q ∈ hInvariant H A π ↔
 Q ≤ H ∧ A ≤ Subgroup.normalizer Q ∧ Subgroup.IsPiSubgroup π Q :=
  Iff.rfl
theorem zlq {H A : Subgroup G} {π : Set ℕ} {Q : Subgroup G}
 (hQ : Q ∈ hInvariant H A π) :
 A ≤ Subgroup.normalizer Q :=
  hQ.2.1
theorem zmc {H A : Subgroup G} {π : Set ℕ} {Q : Subgroup G}
 (hQ : Q ∈ hInvariant H A π) :
 Subgroup.IsPiSubgroup π Q :=
  hQ.2.2
theorem zdq {H A : Subgroup G} {π : Set ℕ} {Q : Subgroup G}
 (hQ : Q ∈ hInvariantStar H A π) :
 Q ∈ hInvariant H A π :=
  hQ.1
theorem zm {H A : Subgroup G} {π : Set ℕ} {Q : Subgroup G}
 (hQ : Q ∈ hInvariantStar H A π) :
 A ≤ Subgroup.normalizer Q :=
  hQ.1.2.1
theorem zl {H A : Subgroup G} {π : Set ℕ} {Q : Subgroup G}
 (hQ : Q ∈ hInvariantStar H A π) :
 Subgroup.IsPiSubgroup π Q :=
  hQ.1.2.2
theorem zgj {H A : Subgroup G} {π : Set ℕ} {Q Q' : Subgroup G}
 (hQ : Q ∈ hInvariantStar H A π) (hQ' : Q' ∈ hInvariant H A π) (hQQ' : Q ≤ Q') :
 Q' = Q :=
  hQ.2 Q' hQ' hQQ'
open scoped Pointwise
theorem zd {Q : Subgroup G} {a : G}
 (ha : a ∈ Subgroup.normalizer Q) : MulAut.conj a • Q = Q := by
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def, MulAut.conj_apply]
  exact ((Subgroup.mem_normalizer_iff.1 (inv_mem ha)) x).symm
theorem zj {Q : Subgroup G} {a : G}
 (h : MulAut.conj a • Q = Q) : a ∈ Subgroup.normalizer Q := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  have h1 := Subgroup.smul_mem_pointwise_smul_iff (a := MulAut.conj a) (S := Q) (x := y)
  rw [h, MulAut.smul_def, MulAut.conj_apply] at h1
  exact h1.symm
theorem zjm {A : Subgroup G} {π : Set ℕ} {Q : Subgroup G}
 (hQ : Q ∈ hInvariant ⊤ A π) {k : G} (hk : k ∈ Subgroup.centralizer (A : Set G)) :
 MulAut.conj k • Q ∈ hInvariant ⊤ A π := by
  obtain ⟨-, hQnorm, hQpi⟩ := hQ
  refine ⟨le_top, ?_, ?_⟩
  · intro a ha
    apply zj
    have hcomm : a * k = k * a := Subgroup.mem_centralizer_iff.mp hk a ha
    calc MulAut.conj a • MulAut.conj k • Q
        = MulAut.conj (a * k) • Q := by rw [smul_smul, ← map_mul]
      _ = MulAut.conj (k * a) • Q := by rw [hcomm]
      _ = MulAut.conj k • MulAut.conj a • Q := by rw [smul_smul, ← map_mul]
      _ = MulAut.conj k • Q := by
          rw [zd (hQnorm ha)]
  · have hcard : Nat.card ↥(MulAut.conj k • Q) = Nat.card ↥Q :=
      (Nat.card_congr (Subgroup.equivSMul (MulAut.conj k) Q).toEquiv).symm
    intro r hr
    rw [hcard] at hr
    exact hQpi r hr
theorem zne {A : Subgroup G} {π : Set ℕ} {Q : Subgroup G}
 (hQ : Q ∈ hInvariantStar ⊤ A π) {k : G} (hk : k ∈ Subgroup.centralizer (A : Set G)) :
 MulAut.conj k • Q ∈ hInvariantStar ⊤ A π := by
  obtain ⟨hQmem, hQmax⟩ := hQ
  refine ⟨zjm hQmem hk, ?_⟩
  intro Q' hQ' hle
  have h1 : MulAut.conj k⁻¹ • Q' ∈ hInvariant ⊤ A π :=
    zjm hQ' (inv_mem hk)
  have h2 : Q ≤ MulAut.conj k⁻¹ • Q' := by
    calc Q = MulAut.conj k⁻¹ • MulAut.conj k • Q := by
          rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      _ ≤ MulAut.conj k⁻¹ • Q' := by
          rw [Subgroup.pointwise_smul_le_pointwise_smul_iff]
          exact hle
  have h3 : MulAut.conj k⁻¹ • Q' = Q := hQmax _ h1 h2
  calc Q' = MulAut.conj k • MulAut.conj k⁻¹ • Q' := by
        rw [smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
    _ = MulAut.conj k • Q := by rw [h3]
theorem zdw [Finite G] {H A : Subgroup G} {π : Set ℕ} {Q : Subgroup G}
 (hQ : Q ∈ hInvariant H A π) :
 ∃ Qs ∈ hInvariantStar H A π, Q ≤ Qs := by
  obtain ⟨Qs, hQQs, hzbof, hzbog⟩ :=
    exists_maximal_ge_of_wellFoundedGT (· ∈ hInvariant H A π) Q hQ
  refine ⟨Qs, ⟨hzbof, ?_⟩, hQQs⟩
  intro Q' hQ' hle
  exact le_antisymm (hzbog hQ' hle) hle
end Od.GroupTheory
end
section
namespace Od.BG.Ch1.S01
open Od.Isaacs.Ch01
open Pointwise
theorem zih
 {G A : Type*} [Group G] [Finite G] [Group.IsSolvable G]
 [Group A] [Finite A] {φ : A →* MulAut G}
 (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
 (hzrt : Od.Isaacs.Ch01.fitting G ≤ Subgroup.fixedPointsOfMulAut φ) :
 Od.Isaacs.Ch04.actionCommutator φ = ⊥ := by
  classical
  set F : Subgroup G := Od.Isaacs.Ch01.fitting G with hF_def
  have hzbcb :
      Od.Isaacs.Ch04.actionCommutator φ ≤ Subgroup.centralizer (F : Set G) := by
    rw [Od.Isaacs.Ch04.zgt]
    intro a g
    rw [Subgroup.mem_centralizer_iff]
    intro f hf
    let x : G := g⁻¹ * (φ a) g
    change f * x = x * f
    have hgf : g * f * g⁻¹ ∈ F := by
      rw [hF_def]
      exact (Od.Isaacs.Ch01.fitting.normal G).conj_mem f hf g
    have hf_fix : (φ a) f = f :=
      Subgroup.zo.mp (hzrt hf) a
    have hfix : (φ a) (g * f * g⁻¹) = g * f * g⁻¹ :=
      Subgroup.zo.mp (hzrt hgf) a
    have hxconj : x * f * x⁻¹ = f := by
      calc
        x * f * x⁻¹ = g⁻¹ * (φ a) g * f * ((φ a) g)⁻¹ * g := by
          dsimp [x]
          group
        _ = g⁻¹ * (φ a) g * (φ a) f * ((φ a) g)⁻¹ * g := by rw [hf_fix]
        _ = g⁻¹ * (φ a) (g * f * g⁻¹) * g := by
          rw [map_mul, map_mul, map_inv]
          group
        _ = g⁻¹ * (g * f * g⁻¹) * g := by rw [hfix]
        _ = f := by group
    rw [mul_inv_eq_iff_eq_mul] at hxconj
    exact hxconj.symm
  have hzblc :
      Od.Isaacs.Ch04.actionCommutator φ ≤ F :=
    hzbcb.trans (by
      rw [hF_def]
      exact Od.GroupTheory.zit)
  have htriv :
      ∀ a : A, ∀ h ∈ Od.Isaacs.Ch04.actionCommutator φ, (φ a) h = h := by
    intro a h hh
    exact Subgroup.zo.mp (hzrt (hzblc hh)) a
  exact Od.Isaacs.Ch04.zft
    hCop (Or.inr inferInstance) htriv
end Od.BG.Ch1.S01
end
section
namespace Od.BG.Ch1.S01
open Od.Isaacs.Ch01
open Pointwise
section AInvariantHall
private abbrev HallSubgroups (π : Set ℕ) (G : Type*) [Group G] :=
  {H : Subgroup G // Od.Isaacs.Ch03.IsHallSubgroup π H}
private theorem zfh {G : Type*} [Group G] (φ : MulAut G) (H : Subgroup G) :
 φ • H = H.map (φ : G →* G) := by
  rw [Subgroup.pointwise_smul_def]
  rfl
private theorem zks {G : Type*} [Group G] [Finite G]
 {π : Set ℕ} {H : Subgroup G} (φ : MulAut G)
 (hH : Od.Isaacs.Ch03.IsHallSubgroup π H) :
 Od.Isaacs.Ch03.IsHallSubgroup π (φ • H) := by
  rw [zfh]
  refine ⟨?_, ?_⟩
  · have hcard :
        Nat.card ↥(H.map (φ : G →* G)) = Nat.card ↥H :=
      (Nat.card_congr (Subgroup.equivMapOfInjective H _ φ.injective).toEquiv).symm
    rw [hcard]
    exact hH.1
  · have hidx : (H.map (φ : G →* G)).index = H.index :=
      Subgroup.index_map_equiv H φ
    rw [hidx]
    exact hH.2
private instance hallSubgroupsMulAutAction {G : Type*} [Group G] [Finite G] (π : Set ℕ) :
    MulAction (MulAut G) (HallSubgroups π G) where
  smul φ H := ⟨φ • H.1, zks φ H.2⟩
  one_smul H := by
    apply Subtype.ext
    change (1 : MulAut G) • H.1 = H.1
    simp
  mul_smul φ ψ H := by
    apply Subtype.ext
    change (φ * ψ) • H.1 = φ • (ψ • H.1)
    simp [mul_smul]
private instance hallSubgroupsConjAction {G : Type*} [Group G] [Finite G] (π : Set ℕ) :
    MulAction G (HallSubgroups π G) :=
  MulAction.compHom (HallSubgroups π G) (MulAut.conj : G →* MulAut G)
private theorem zkc {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
 (π : Set ℕ) :
 MulAction.IsPretransitive G (HallSubgroups π G) := by
  constructor
  intro H K
  obtain ⟨g, hg⟩ :=
    Od.Isaacs.Ch03.hall_C (G := G) (π := π) H.2 K.2
  refine ⟨g, ?_⟩
  apply Subtype.ext
  change MulAut.conj g • H.1 = K.1
  rw [zfh]
  exact hg
theorem zpo {G A : Type*} [Group G] [Finite G] [Group.IsSolvable G]
 [Group A] [Finite A] {φ : A →* MulAut G}
 (hCop : Nat.Coprime (Nat.card A) (Nat.card G)) (π : Set ℕ) :
 ∃ H : Subgroup G, Od.Isaacs.Ch03.IsHallSubgroup π H ∧
 Od.Isaacs.Ch03.IsAInvariant φ H := by
  let Ω := HallSubgroups π G
  let : MulAction A Ω := MulAction.compHom Ω φ
  have hΩ_nonempty : Nonempty Ω := by
    obtain ⟨H, hH⟩ := Od.Isaacs.Ch03.zqw (G := G) π
    exact ⟨⟨H, hH⟩⟩
  have hcompat : Od.Isaacs.Ch04.IsCompatibleMulAction φ Ω := by
    intro a g H
    apply Subtype.ext
    change (φ a) • (MulAut.conj g • H.1) =
      MulAut.conj ((φ a) g) • ((φ a) • H.1)
    rw [← mul_smul, ← mul_smul]
    congr 1
    ext x
    simp [MulAut.conj_apply, map_mul, map_inv]
  obtain ⟨H, hH_fix⟩ :=
    Od.Isaacs.Ch04.zdp
      (G := G) (A := A) (φ := φ) hCop (Or.inr inferInstance)
      (Ω := Ω) hcompat (zkc π)
  refine ⟨H.1, H.2, ?_⟩
  intro a
  exact congrArg Subtype.val (hH_fix a)
theorem znq {G A : Type*} [Group G] [Finite G] [Group.IsSolvable G]
 [Group A] [Finite A] {φ : A →* MulAut G}
 (hCop : Nat.Coprime (Nat.card A) (Nat.card G)) {π : Set ℕ}
 {H K : Subgroup G}
 (hzboh : Od.Isaacs.Ch03.IsHallSubgroup π H)
 (hzboi : Od.Isaacs.Ch03.IsHallSubgroup π K)
 (hH_inv : Od.Isaacs.Ch03.IsAInvariant φ H)
 (hK_inv : Od.Isaacs.Ch03.IsAInvariant φ K) :
 ∃ c : G, (∀ a : A, (φ a) c = c) ∧ MulAut.conj c • H = K := by
  let Ω := HallSubgroups π G
  let : MulAction A Ω := MulAction.compHom Ω φ
  let HΩ : Ω := ⟨H, hzboh⟩
  let KΩ : Ω := ⟨K, hzboi⟩
  have hH_fix : ∀ a : A, a • HΩ = HΩ := by
    intro a
    apply Subtype.ext
    exact hH_inv a
  have hK_fix : ∀ a : A, a • KΩ = KΩ := by
    intro a
    apply Subtype.ext
    exact hK_inv a
  have hcompat : Od.Isaacs.Ch04.IsCompatibleMulAction φ Ω := by
    intro a g L
    apply Subtype.ext
    change (φ a) • (MulAut.conj g • L.1) =
      MulAut.conj ((φ a) g) • ((φ a) • L.1)
    rw [← mul_smul, ← mul_smul]
    congr 1
    ext x
    simp [MulAut.conj_apply, map_mul, map_inv]
  obtain ⟨c, hc_fix, hc_smul⟩ :=
    Od.Isaacs.Ch04.zoe
      (G := G) (A := A) (φ := φ) hCop (Or.inr inferInstance)
      (Ω := Ω) hcompat (zkc π)
      hH_fix hK_fix
  refine ⟨c, hc_fix, ?_⟩
  exact congrArg Subtype.val hc_smul
open Od.Isaacs.Ch03.IsAInvariant
  (quotientMulAutHom zen) in
private theorem zpz
 {G A : Type*} [Group G] [Group A] {φ : A →* MulAut G}
 {N : Subgroup G} [N.Normal] (hN : Od.Isaacs.Ch03.IsAInvariant φ N)
 {H : Subgroup G} (hH : Od.Isaacs.Ch03.IsAInvariant φ H) :
 Od.Isaacs.Ch03.IsAInvariant (quotientMulAutHom hN)
 (H.map (QuotientGroup.mk' N)) := by
  rw [Od.Isaacs.Ch03.zn]
  intro a q hq
  rw [Subgroup.mem_map] at hq ⊢
  obtain ⟨g, hg, rfl⟩ := hq
  exact ⟨(φ a) g, hH.smul_mem a hg, by rw [zen]⟩
open Od.Isaacs.Ch03.IsAInvariant
  (quotientMulAutHom zen) in
private theorem zpn
 {G A : Type*} [Group G] [Group A] {φ : A →* MulAut G}
 {N : Subgroup G} [N.Normal] (hN : Od.Isaacs.Ch03.IsAInvariant φ N)
 {Y : Subgroup (G ⧸ N)}
 (hY : Od.Isaacs.Ch03.IsAInvariant (quotientMulAutHom hN) Y) :
 Od.Isaacs.Ch03.IsAInvariant φ (Y.comap (QuotientGroup.mk' N)) := by
  rw [Od.Isaacs.Ch03.zn]
  intro a g hg
  rw [Subgroup.mem_comap] at hg ⊢
  rw [← zen]
  exact hY.smul_mem a hg
private theorem zef
 {G A : Type*} [Group G] [Group A] {φ : A →* MulAut G}
 {U H : Subgroup G} (hU : Od.Isaacs.Ch03.IsAInvariant φ U)
 (hH : Od.Isaacs.Ch03.IsAInvariant φ H) :
 Od.Isaacs.Ch03.IsAInvariant hU.restrict (H.subgroupOf U) := by
  rw [Od.Isaacs.Ch03.zn]
  intro a h hh
  rw [Subgroup.mem_subgroupOf] at hh ⊢
  rw [Od.Isaacs.Ch03.IsAInvariant.zbe]
  exact hH.smul_mem a hh
private theorem zkx
 {G A : Type*} [Group G] [Group A] {φ : A →* MulAut G}
 {U : Subgroup G} (hU : Od.Isaacs.Ch03.IsAInvariant φ U)
 {L : Subgroup U} (hL : Od.Isaacs.Ch03.IsAInvariant hU.restrict L) :
 Od.Isaacs.Ch03.IsAInvariant φ (L.map U.subtype) := by
  rw [Od.Isaacs.Ch03.zn]
  intro a x hx
  rw [Subgroup.mem_map] at hx ⊢
  obtain ⟨l, hl, rfl⟩ := hx
  exact ⟨(hU.restrict a) l, hL.smul_mem a hl,
    Od.Isaacs.Ch03.IsAInvariant.zbe hU a l⟩
private theorem zjv
 {G : Type*} [Group G] [Finite G] {π : Set ℕ} {H : Subgroup G} {L : Subgroup H}
 (hL : Od.Isaacs.Ch03.IsHallSubgroup π L)
 (hzre : ∀ p ∈ H.index.primeFactors, p ∉ π) :
 Od.Isaacs.Ch03.IsHallSubgroup π (L.map H.subtype) := by
  have hcard : Nat.card ↥(L.map H.subtype) = Nat.card ↥L :=
    (Nat.card_congr
      (Subgroup.equivMapOfInjective L H.subtype H.subtype_injective).toEquiv).symm
  have hindex : (L.map H.subtype).index = L.index * H.index := by
    have hpos : 0 < Nat.card ↥L := Nat.card_pos
    have hmul : Nat.card ↥L * (L.map H.subtype).index =
        Nat.card ↥L * (L.index * H.index) := by
      calc
        Nat.card ↥L * (L.map H.subtype).index
            = Nat.card ↥(L.map H.subtype) * (L.map H.subtype).index := by rw [hcard]
        _ = Nat.card G := Subgroup.card_mul_index (L.map H.subtype)
        _ = Nat.card H * H.index := (Subgroup.card_mul_index H).symm
        _ = (Nat.card ↥L * L.index) * H.index := by rw [Subgroup.card_mul_index L]
        _ = Nat.card ↥L * (L.index * H.index) := by ring
    exact Nat.mul_left_cancel hpos hmul
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [hcard] at hp
    exact hL.1 p hp
  · intro p hp hp_pi
    rw [hindex] at hp
    rw [Nat.mem_primeFactors] at hp
    obtain ⟨hp_prime, hp_dvd, _⟩ := hp
    rcases hp_prime.dvd_mul.mp hp_dvd with hp_L | hp_H
    · exact hL.2 p
        (Nat.mem_primeFactors.mpr ⟨hp_prime, hp_L, Subgroup.index_ne_zero_of_finite⟩) hp_pi
    · exact hzre p
        (Nat.mem_primeFactors.mpr ⟨hp_prime, hp_H, Subgroup.index_ne_zero_of_finite⟩) hp_pi
private theorem zqk
 {G : Type*} [Group G] [Finite G] {π : Set ℕ} {N K : Subgroup G} [N.Normal]
 (hK : Od.Isaacs.Ch03.Subgroup.IsPiGroup π K) :
 Od.Isaacs.Ch03.Subgroup.IsPiGroup π (K.map (QuotientGroup.mk' N)) := by
  intro p hp
  apply hK
  rw [Nat.mem_primeFactors] at hp ⊢
  exact ⟨hp.1, hp.2.1.trans (Subgroup.card_map_dvd _ _), Nat.card_pos.ne'⟩
private theorem znl
 {G : Type*} [Group G] [Finite G] {N : Subgroup G} [N.Normal] (hzsh : N ≠ ⊥) :
 Nat.card (G ⧸ N) < Nat.card G := by
  have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hzsh
  have hzbhs : 1 < Nat.card N := Finite.one_lt_card
  have hQ_pos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N]
  exact lt_mul_of_one_lt_right hQ_pos hzbhs
private theorem znd
 {G A : Type*} [Group G] [Finite G] [Group A] [Finite A]
 {N : Subgroup G} [N.Normal] (hCop : Nat.Coprime (Nat.card A) (Nat.card G)) :
 Nat.Coprime (Nat.card A) (Nat.card (G ⧸ N)) :=
  hCop.coprime_dvd_right (Subgroup.card_quotient_dvd_card N)
open Od.Isaacs.Ch03.IsAInvariant
  (quotientMulAutHom) in
private theorem zok
 {G A : Type*} [Group G] [Finite G] [Group A] {φ : A →* MulAut G}
 {π : Set ℕ} {K M : Subgroup G} [M.Normal]
 (hM_inv : Od.Isaacs.Ch03.IsAInvariant φ M)
 {Hbar : Subgroup (G ⧸ M)}
 (hzso : Od.Isaacs.Ch03.IsHallSubgroup π Hbar)
 (hzuw : Od.Isaacs.Ch03.IsAInvariant (quotientMulAutHom hM_inv) Hbar)
 (hzbcc : K.map (QuotientGroup.mk' M) ≤ Hbar) :
 ∃ H : Subgroup G,
 Od.Isaacs.Ch03.IsAInvariant φ H ∧ K ≤ H ∧
 (∀ p ∈ H.index.primeFactors, p ∉ π) ∧
 H = Hbar.comap (QuotientGroup.mk' M) := by
  let q : G →* G ⧸ M := QuotientGroup.mk' M
  let H : Subgroup G := Hbar.comap q
  refine ⟨H, ?_, ?_, ?_, rfl⟩
  · exact zpn hM_inv hzuw
  · intro k hk
    change q k ∈ Hbar
    exact hzbcc (by
      rw [Subgroup.mem_map]
      exact ⟨k, hk, rfl⟩)
  · have hindex : H.index = Hbar.index :=
      Hbar.index_comap_of_surjective (QuotientGroup.mk'_surjective (N := M))
    rw [hindex]
    exact hzso.2
private theorem zij
 {G A : Type*} [Group G] [Finite G] [Group A] [Finite A]
 {H : Subgroup G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G)) :
 Nat.Coprime (Nat.card A) (Nat.card H) :=
  hCop.coprime_dvd_right (Subgroup.card_subgroup_dvd_card H)
private theorem zmk
 {G A : Type*} [Group G] [Finite G] [Group A] {φ : A →* MulAut G}
 {π : Set ℕ} {K H : Subgroup G}
 (hH_inv : Od.Isaacs.Ch03.IsAInvariant φ H)
 (hzre : ∀ p ∈ H.index.primeFactors, p ∉ π)
 (hzst : K ≤ H) {L : Subgroup H}
 (hzxo : Od.Isaacs.Ch03.IsHallSubgroup π L)
 (hL_inv : Od.Isaacs.Ch03.IsAInvariant hH_inv.restrict L)
 (hzbcd : K.subgroupOf H ≤ L) :
 ∃ Lg : Subgroup G,
 Od.Isaacs.Ch03.IsHallSubgroup π Lg ∧
 Od.Isaacs.Ch03.IsAInvariant φ Lg ∧ K ≤ Lg := by
  refine ⟨L.map H.subtype, ?_, ?_, ?_⟩
  · exact zjv hzxo hzre
  · exact zkx hH_inv hL_inv
  · intro k hk
    rw [Subgroup.mem_map]
    refine ⟨⟨k, hzst hk⟩, ?_, rfl⟩
    exact hzbcd (by
      rw [Subgroup.mem_subgroupOf]
      exact hk)
private theorem znw
 {G A : Type*} [Group G] [Finite G] [Group A] {φ : A →* MulAut G}
 {π : Set ℕ} {K H : Subgroup G}
 (hH_inv : Od.Isaacs.Ch03.IsAInvariant φ H)
 (hzre : ∀ p ∈ H.index.primeFactors, p ∉ π)
 (hK_pi : Od.Isaacs.Ch03.Subgroup.IsPiGroup π K)
 (hK_inv : Od.Isaacs.Ch03.IsAInvariant φ K)
 (hzst : K ≤ H)
 (hIH_H : ∀ {Ksub : Subgroup H},
 Od.Isaacs.Ch03.Subgroup.IsPiGroup π Ksub →
 Od.Isaacs.Ch03.IsAInvariant hH_inv.restrict Ksub →
 ∃ L : Subgroup H,
 Od.Isaacs.Ch03.IsHallSubgroup π L ∧
 Od.Isaacs.Ch03.IsAInvariant hH_inv.restrict L ∧ Ksub ≤ L) :
 ∃ Lg : Subgroup G,
 Od.Isaacs.Ch03.IsHallSubgroup π Lg ∧
 Od.Isaacs.Ch03.IsAInvariant φ Lg ∧ K ≤ Lg := by
  let Ksub : Subgroup H := K.subgroupOf H
  have hzvz : Od.Isaacs.Ch03.Subgroup.IsPiGroup π Ksub :=
    Od.Isaacs.Ch03.Subgroup.IsPiGroup.subgroupOf hzst hK_pi
  have hzsi : Od.Isaacs.Ch03.IsAInvariant hH_inv.restrict Ksub :=
    zef hH_inv hK_inv
  obtain ⟨L, hzxo, hL_inv, hzbex⟩ := hIH_H hzvz hzsi
  exact zmk hH_inv hzre hzst
    hzxo hL_inv hzbex
private theorem zna
 {G A : Type*} [Group G] [Finite G] [Nontrivial G]
 [Group A] {φ : A →* MulAut G} :
 ∃ M : Subgroup G, M.Normal ∧ Od.Isaacs.Ch03.IsAInvariant φ M ∧ M ≠ ⊥ ∧
 ∀ N : Subgroup G, N.Normal → Od.Isaacs.Ch03.IsAInvariant φ N →
 N ≤ M → N ≠ ⊥ → M ≤ N := by
  classical
  let S : Set (Subgroup G) :=
    {N | N.Normal ∧ Od.Isaacs.Ch03.IsAInvariant φ N ∧ N ≠ ⊥}
  have hS_fin : S.Finite := Set.toFinite S
  have hztj : S.Nonempty :=
    ⟨⊤, inferInstance, Od.Isaacs.Ch03.IsAInvariant.top φ, top_ne_bot⟩
  obtain ⟨M, hM_min⟩ := hS_fin.exists_minimal hztj
  obtain ⟨⟨hztd, hM_inv, hzrc⟩, hzbey⟩ := hM_min
  refine ⟨M, hztd, hM_inv, hzrc, ?_⟩
  intro N hzrk hN_inv hN_le hzsh
  exact hzbey ⟨hzrk, hN_inv, hzsh⟩ hN_le
private theorem zix
 {G A : Type*} [Group G] [Finite G] [Group.IsSolvable G]
 [Group A] {φ : A →* MulAut G} {M : Subgroup G} [M.Normal]
 (hM_inv : Od.Isaacs.Ch03.IsAInvariant φ M)
 (hzrc : M ≠ ⊥)
 (hM_min : ∀ N : Subgroup G, N.Normal →
 Od.Isaacs.Ch03.IsAInvariant φ N → N ≤ M → N ≠ ⊥ → M ≤ N) :
 IsMulCommutative M := by
  have hcomm_lt : ⁅M, M⁆ < M := Group.IsSolvable.commutator_lt_of_ne_bot hzrc
  have hcomm_bot : (⁅M, M⁆ : Subgroup G) = ⊥ := by
    by_contra hcomm_ne_bot
    have hzbez : M ≤ ⁅M, M⁆ :=
      hM_min ⁅M, M⁆ (Subgroup.commutator_normal M M)
        (hM_inv.commutator hM_inv) hcomm_lt.le hcomm_ne_bot
    exact hcomm_lt.not_ge hzbez
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at hcomm_bot
  refine ⟨⟨fun x y => ?_⟩⟩
  have hx_cent : (x : G) ∈ Subgroup.centralizer M := hcomm_bot x.2
  rw [Subgroup.mem_centralizer_iff] at hx_cent
  exact Subtype.ext ((hx_cent y y.2).symm)
private theorem zib
 {G A : Type*} [Group G] [Finite G] [Group.IsSolvable G]
 [Group A] {φ : A →* MulAut G} {M : Subgroup G} [M.Normal]
 (hM_inv : Od.Isaacs.Ch03.IsAInvariant φ M)
 (hzrc : M ≠ ⊥)
 (hM_min : ∀ N : Subgroup G, N.Normal →
 Od.Isaacs.Ch03.IsAInvariant φ N → N ≤ M → N ≠ ⊥ → M ≤ N) :
 ∃ p : ℕ, p.Prime ∧ IsPGroup p M := by
  classical
  have hzbde : IsMulCommutative M :=
    zix hM_inv hzrc hM_min
  have hzxp : Nat.card M ≠ 1 := by
    intro hcard
    exact hzrc ((Subgroup.eq_bot_iff_card M).mpr hcard)
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hzxp
  have hpFact : Fact p.Prime := ⟨hp_prime⟩
  let P : Sylow p M := default
  have hzsg : (P : Subgroup M).Normal := Subgroup.normal_of_isMulCommutative (P : Subgroup M)
  have hzbrp : (P : Subgroup M).Characteristic :=
    Sylow.characteristic_of_normal P hzsg
  let Pmap : Subgroup G := (P : Subgroup M).map M.subtype
  have hzbaf : Pmap.Normal := by
    dsimp [Pmap]
    infer_instance
  have hzbht : Od.Isaacs.Ch03.IsAInvariant φ Pmap := by
    dsimp [Pmap]
    exact hM_inv.zjh
  have hzwu : Pmap ≤ M := by
    dsimp [Pmap]
    exact Subgroup.map_subtype_le (P : Subgroup M)
  have hzbhu : (P : Subgroup M) ≠ ⊥ := P.ne_bot_of_dvd_card hp_dvd
  have hzbag : Pmap ≠ ⊥ := by
    intro hbot
    apply hzbhu
    have hmap_bot : (P : Subgroup M).map M.subtype = ⊥ := by
      simpa [Pmap] using hbot
    exact (Subgroup.map_eq_bot_iff_of_injective _ M.subtype_injective).mp hmap_bot
  have hzbfa : M ≤ Pmap :=
    hM_min Pmap hzbaf hzbht hzwu hzbag
  have hzbfb : Pmap = M := le_antisymm hzwu hzbfa
  have hzbhv : (P : Subgroup M) = ⊤ := by
    apply (Subgroup.map_subtype_inj (H := M)).mp
    have htop_map : (⊤ : Subgroup M).map M.subtype = M := by
      rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
    calc
      (P : Subgroup M).map M.subtype = M := by simpa [Pmap] using hzbfb
      _ = (⊤ : Subgroup M).map M.subtype := htop_map.symm
  obtain ⟨n, hnP⟩ := (IsPGroup.iff_card (p := p) (G := P)).mp P.2
  have hcardM : Nat.card M = p ^ n := by
    have hcardP : Nat.card P = Nat.card M := by
      rw [hzbhv, Subgroup.card_top]
    rwa [← hcardP]
  exact ⟨p, hp_prime, (IsPGroup.iff_card (p := p) (G := M)).mpr ⟨n, hcardM⟩⟩
private theorem znk
 {G : Type*} [Group G] [Finite G] {H : Subgroup G} (hzbhw : H ≠ ⊤) :
 Nat.card H < Nat.card G := by
  have hindex_ne_one : H.index ≠ 1 := fun hidx => hzbhw (Subgroup.index_eq_one.mp hidx)
  have hindex_gt_one : 1 < H.index :=
    Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨Subgroup.index_ne_zero_of_finite, hindex_ne_one⟩
  calc
    Nat.card H < Nat.card H * H.index := lt_mul_of_one_lt_right Nat.card_pos hindex_gt_one
    _ = Nat.card G := Subgroup.card_mul_index H
private theorem zdn
 {G : Type*} [Group G] [Finite G] {π : Set ℕ} {H : Subgroup G}
 {p : ℕ} [Fact p.Prime] (hH : IsPGroup p H) (hpπ : p ∈ π) :
 Od.Isaacs.Ch03.Subgroup.IsPiGroup π H := by
  intro q hq
  have hsingle : q ∈ ({p} : Set ℕ) :=
    Od.Isaacs.Ch04.zio hH q hq
  rw [Set.mem_singleton_iff] at hsingle
  rw [hsingle]
  exact hpπ
private theorem zfd
 {G : Type*} [Group G] [Finite G] {π : Set ℕ} {K M : Subgroup G}
 {p : ℕ} [Fact p.Prime]
 (hK_pi : Od.Isaacs.Ch03.Subgroup.IsPiGroup π K)
 (hM_p : IsPGroup p M) (hp_not_pi : p ∉ π) :
 K ⊓ M = ⊥ := by
  apply Subgroup.eq_bot_of_card_eq
  have hM_pi' : Od.Isaacs.Ch03.Subgroup.IsPiGroup {q | q ∉ π} M :=
    zdn hM_p hp_not_pi
  have hdvdK : Nat.card ↥(K ⊓ M : Subgroup G) ∣ Nat.card K :=
    Subgroup.card_dvd_of_le inf_le_left
  have hdvdM : Nat.card ↥(K ⊓ M : Subgroup G) ∣ Nat.card M :=
    Subgroup.card_dvd_of_le inf_le_right
  have hcop : Nat.Coprime (Nat.card K) (Nat.card M) :=
    Od.Isaacs.Ch03.Nat.zi
      Nat.card_pos.ne' Nat.card_pos.ne' hK_pi hM_pi'
  have hdvd_gcd : Nat.card ↥(K ⊓ M : Subgroup G) ∣ Nat.gcd (Nat.card K) (Nat.card M) :=
    Nat.dvd_gcd hdvdK hdvdM
  rw [hcop] at hdvd_gcd
  exact Nat.dvd_one.mp hdvd_gcd
private theorem zea
 {G : Type*} [Group G] {U H M : Subgroup G}
 (hzxq : H ≤ U) (hzrr : M ≤ U) (hzboj : H ⊓ M = ⊥)
 (hmul : ∀ x ∈ U, ∃ m ∈ M, ∃ h ∈ H, m * h = x) :
 Subgroup.IsComplement' (M.subgroupOf U) (H.subgroupOf U) := by
  apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
  · rw [disjoint_iff]
    ext x
    simp only [Subgroup.mem_inf, Subgroup.mem_subgroupOf, Subgroup.mem_bot,
      Subtype.ext_iff, OneMemClass.coe_one]
    refine ⟨?_, fun hx => by simp [hx]⟩
    rintro ⟨hxM, hxH⟩
    have hx : (x : G) ∈ H ⊓ M := ⟨hxH, hxM⟩
    rw [hzboj, Subgroup.mem_bot] at hx
    exact hx
  · rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨m, hmM, h, hhH, hmh⟩ := hmul x x.2
    refine ⟨⟨m, hzrr hmM⟩, hmM, ⟨h, hzxq hhH⟩, hhH, ?_⟩
    ext
    exact hmh
private theorem zek
 {G : Type*} [Group G] [Finite G] {π : Set ℕ} {U H M : Subgroup G}
 (hzxq : H ≤ U) (hzrr : M ≤ U)
 (hH_pi : Od.Isaacs.Ch03.Subgroup.IsPiGroup π H)
 (hM_pi' : Od.Isaacs.Ch03.Subgroup.IsPiGroup {p | p ∉ π} M)
 (hComp : Subgroup.IsComplement' (M.subgroupOf U) (H.subgroupOf U)) :
 Od.Isaacs.Ch03.IsHallSubgroup π (H.subgroupOf U) := by
  refine ⟨?_, ?_⟩
  · exact Od.Isaacs.Ch03.Subgroup.IsPiGroup.subgroupOf hzxq hH_pi
  · have hzbhx :
        Od.Isaacs.Ch03.Subgroup.IsPiGroup {p | p ∉ π} (M.subgroupOf U) :=
      Od.Isaacs.Ch03.Subgroup.IsPiGroup.subgroupOf hzrr hM_pi'
    intro q hq hq_pi
    rw [hComp.index_eq_card] at hq
    exact hzbhx q hq hq_pi
private theorem zky
 {G A : Type*} [Group G] [Group A] {φ : A →* MulAut G}
 {H : Subgroup G} (hH : Od.Isaacs.Ch03.IsAInvariant φ H)
 {c : G} (hc : ∀ a : A, (φ a) c = c) :
 Od.Isaacs.Ch03.IsAInvariant φ (MulAut.conj c • H) := by
  rw [Od.Isaacs.Ch03.zn]
  intro a x hx
  rw [zfh] at hx ⊢
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨(φ a) y, hH.smul_mem a hy, ?_⟩
  simp [MulAut.conj_apply, map_mul, map_inv, hc a]
private theorem zow
 {G A : Type*} [Group G] [Finite G] [Group.IsSolvable G]
 [Group A] [Finite A] {φ : A →* MulAut G}
 (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
 {π : Set ℕ} {K M : Subgroup G} [M.Normal]
 (hzbhy : ¬ ∀ q ∈ (Nat.card G).primeFactors, q ∈ π)
 (hM_inv : Od.Isaacs.Ch03.IsAInvariant φ M)
 {p : ℕ} [Fact p.Prime] (hM_p : IsPGroup p M)
 (hquot_pi : ∀ q ∈ (Nat.card (G ⧸ M)).primeFactors, q ∈ π)
 (hK_pi : Od.Isaacs.Ch03.Subgroup.IsPiGroup π K)
 (hK_inv : Od.Isaacs.Ch03.IsAInvariant φ K) :
 ∃ L : Subgroup G,
 Od.Isaacs.Ch03.IsHallSubgroup π L ∧
 Od.Isaacs.Ch03.IsAInvariant φ L ∧ K ≤ L := by
  classical
  have hp_not_pi : p ∉ π := by
    intro hp_pi
    have hM_pi : Od.Isaacs.Ch03.Subgroup.IsPiGroup π M :=
      zdn hM_p hp_pi
    have hG_pi : Od.Isaacs.Ch03.IsPiGroup π G :=
      Od.Isaacs.Ch03.IsPiGroup.zls (N := M) hM_pi hquot_pi
    exact hzbhy hG_pi
  have hM_pi' : Od.Isaacs.Ch03.Subgroup.IsPiGroup {q | q ∉ π} M :=
    zdn hM_p hp_not_pi
  obtain ⟨Q, hzvf, hQ_inv⟩ := zpo hCop π
  have hzbld : Q ⊓ M = ⊥ :=
    zfd hzvf.1 hM_p hp_not_pi
  have hzbhz : Q.map (QuotientGroup.mk' M) = ⊤ := by
    have htop_pi :
        Od.Isaacs.Ch03.Subgroup.IsPiGroup π (⊤ : Subgroup (G ⧸ M)) := by
      intro q hq
      rw [Subgroup.card_top] at hq
      exact hquot_pi q hq
    have hzbfc :
        Od.Isaacs.Ch03.IsHallSubgroup π (Q.map (QuotientGroup.mk' M)) :=
      hzvf.zqy
    exact eq_top_iff.mpr
      (Od.Isaacs.Ch03.Subgroup.IsPiGroup.zqt htop_pi hzbfc)
  have hzbok : Q ⊔ M = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hgbar : (QuotientGroup.mk' M) g ∈ Q.map (QuotientGroup.mk' M) := by
      rw [hzbhz]
      trivial
    rw [Subgroup.mem_map] at hgbar
    obtain ⟨q, hqQ, hqeq⟩ := hgbar
    have hm : q⁻¹ * g ∈ M := by
      apply (QuotientGroup.eq_one_iff (N := M) (q⁻¹ * g)).mp
      change (QuotientGroup.mk' M) (q⁻¹ * g) = 1
      rw [map_mul, map_inv, hqeq, inv_mul_cancel]
    have hg : g = q * (q⁻¹ * g) := by group
    rw [hg]
    exact Subgroup.mul_mem_sup hqQ hm
  let U : Subgroup G := K ⊔ M
  have hzxr : K ≤ U := le_sup_left
  have hzrr : M ≤ U := le_sup_right
  have hU_inv : Od.Isaacs.Ch03.IsAInvariant φ U :=
    Od.Isaacs.Ch03.IsAInvariant.sup hK_inv hM_inv
  have hzble : K ⊓ M = ⊥ :=
    zfd hK_pi hM_p hp_not_pi
  have hzbol : Subgroup.IsComplement' (M.subgroupOf U) (K.subgroupOf U) := by
    refine zea hzxr hzrr hzble ?_
    intro x hxU
    have hx : (x : G) ∈ M ⊔ K := by
      rw [sup_comm]
      exact hxU
    rw [Subgroup.mem_sup_of_normal_left] at hx
    obtain ⟨m, hmM, k, hkK, hmk⟩ := hx
    exact ⟨m, hmM, k, hkK, hmk⟩
  have hzbfd : Od.Isaacs.Ch03.IsHallSubgroup π (K.subgroupOf U) :=
    zek hzxr hzrr hK_pi hM_pi' hzbol
  let QKU : Subgroup G := Q ⊓ U
  have hzyo : QKU ≤ U := inf_le_right
  have hzbom : Od.Isaacs.Ch03.Subgroup.IsPiGroup π QKU :=
    Od.Isaacs.Ch03.Subgroup.IsPiGroup.le inf_le_left hzvf.1
  have hzblf : Od.Isaacs.Ch03.IsAInvariant φ QKU :=
    Od.Isaacs.Ch03.IsAInvariant.inf hQ_inv hU_inv
  have hzbfe : QKU ⊓ M = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hxQM : x ∈ Q ⊓ M := ⟨hx.1.1, hx.2⟩
    rw [hzbld] at hxQM
    exact hxQM
  have hzbia : Subgroup.IsComplement' (M.subgroupOf U) (QKU.subgroupOf U) := by
    refine zea hzyo hzrr hzbfe ?_
    intro x hxU
    have hxQM : (x : G) ∈ Q ⊔ M := by
      rw [hzbok]
      trivial
    rw [Subgroup.mem_sup_of_normal_right] at hxQM
    obtain ⟨q, hqQ, m, hmM, hqm⟩ := hxQM
    have hqU : q ∈ U := by
      have hq_eq : q = (x : G) * m⁻¹ := by
        rw [← hqm]
        group
      rw [hq_eq]
      exact U.mul_mem hxU (U.inv_mem (hzrr hmM))
    have hm_conj : q * m * q⁻¹ ∈ M :=
      (inferInstance : M.Normal).conj_mem m hmM q
    refine ⟨q * m * q⁻¹, hm_conj, q, ⟨hqQ, hqU⟩, ?_⟩
    rw [← hqm]
    group
  have hzbah : Od.Isaacs.Ch03.IsHallSubgroup π (QKU.subgroupOf U) :=
    zek hzyo hzrr hzbom hM_pi'
      hzbia
  have hzsi : Od.Isaacs.Ch03.IsAInvariant hU_inv.restrict (K.subgroupOf U) :=
    zef hU_inv hK_inv
  have hzbce : Od.Isaacs.Ch03.IsAInvariant hU_inv.restrict (QKU.subgroupOf U) :=
    zef hU_inv hzblf
  have hCop_U : Nat.Coprime (Nat.card A) (Nat.card U) :=
    zij hCop
  obtain ⟨c, hc_fix, hc_conj⟩ :=
    znq (G := U) (A := A) (φ := hU_inv.restrict) hCop_U
      hzbah hzbfd hzbce hzsi
  let cG : G := c
  have hc_fix_G : ∀ a : A, (φ a) cG = cG := by
    intro a
    have h := congrArg Subtype.val (hc_fix a)
    simpa [cG, Od.Isaacs.Ch03.IsAInvariant.zbe] using h
  refine ⟨MulAut.conj cG • Q, ?_, ?_, ?_⟩
  · exact zks (MulAut.conj cG) hzvf
  · exact zky hQ_inv hc_fix_G
  · intro k hkK
    rw [zfh, Subgroup.mem_map]
    let kU : U := ⟨k, hzxr hkK⟩
    have hkU : kU ∈ K.subgroupOf U := by
      change (kU : G) ∈ K
      exact hkK
    have hkU_conj : kU ∈ MulAut.conj c • (QKU.subgroupOf U) := by
      rw [hc_conj]
      exact hkU
    rw [zfh, Subgroup.mem_map] at hkU_conj
    obtain ⟨y, hyQKU, hy_eq⟩ := hkU_conj
    refine ⟨(y : G), ?_, ?_⟩
    · have hyQKU_G : (y : G) ∈ QKU := hyQKU
      exact hyQKU_G.1
    · change (MulAut.conj cG) (y : G) = k
      simpa [cG] using congrArg Subtype.val hy_eq
open Od.Isaacs.Ch03.IsAInvariant
  (quotientMulAutHom) in
private theorem zjc :
 ∀ n : ℕ,
 ∀ (G A : Type*) [Group G] [Finite G] [Group.IsSolvable G]
 [Group A] [Finite A],
 Nat.card G ≤ n → ∀ {φ : A →* MulAut G}
 (_hCop : Nat.Coprime (Nat.card A) (Nat.card G))
 {π : Set ℕ} {K : Subgroup G},
 Od.Isaacs.Ch03.Subgroup.IsPiGroup π K →
 Od.Isaacs.Ch03.IsAInvariant φ K →
 ∃ H : Subgroup G,
 Od.Isaacs.Ch03.IsHallSubgroup π H ∧
 Od.Isaacs.Ch03.IsAInvariant φ H ∧ K ≤ H := by
  intro n
  induction n with
  | zero =>
      intro G A _ _ _ _ _ hcard φ _hCop π K hK_pi hK_inv
      have hpos : 0 < Nat.card G := Nat.card_pos
      omega
  | succ n ih =>
      intro G A _ _ _ _ _ hcard φ hCop π K hK_pi hK_inv
      by_cases hsmall : Nat.card G ≤ n
      · exact ih G A hsmall hCop hK_pi hK_inv
      by_cases hG_pi : ∀ p ∈ (Nat.card G).primeFactors, p ∈ π
      · refine ⟨⊤, ?_, Od.Isaacs.Ch03.IsAInvariant.top φ, le_top⟩
        exact (Od.Isaacs.Ch03.IsHallSubgroup.top_iff (G := G) π).mpr hG_pi
      have hzxs : Nat.card G ≠ 1 := by
        intro hcard_one
        exact hG_pi (by
          intro p hp
          rw [hcard_one, Nat.primeFactors_one] at hp
          simp at hp)
      have hzxt : 1 < Nat.card G :=
        Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Nat.card_pos.ne', hzxs⟩
      have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hzxt
      obtain ⟨M, hztd, hM_inv, hzrc, hM_min⟩ :=
        zna (G := G) (A := A) (φ := φ)
      have : M.Normal := hztd
      obtain ⟨p, hp_prime, hM_p⟩ :=
        zib hM_inv hzrc hM_min
      have : Fact p.Prime := ⟨hp_prime⟩
      have hquot_lt : Nat.card (G ⧸ M) < Nat.card G :=
        znl hzrc
      have hquot_le_n : Nat.card (G ⧸ M) ≤ n := by
        omega
      have hzblg :
          Od.Isaacs.Ch03.Subgroup.IsPiGroup π (K.map (QuotientGroup.mk' M)) :=
        zqk (N := M) hK_pi
      have hzbib :
          Od.Isaacs.Ch03.IsAInvariant
            (quotientMulAutHom hM_inv) (K.map (QuotientGroup.mk' M)) :=
        zpz hM_inv hK_inv
      have hzux : Nat.Coprime (Nat.card A) (Nat.card (G ⧸ M)) :=
        znd (N := M) hCop
      obtain ⟨Hbar, hzso, hzuw, hzblh⟩ :=
        ih (G ⧸ M) A hquot_le_n hzux hzblg hzbib
      obtain ⟨H, hH_inv, hzst, hzre, hH_eq⟩ :=
        zok hM_inv hzso hzuw hzblh
      by_cases hH_top : H = ⊤
      · have hzbic : Hbar = ⊤ := by
          apply eq_top_iff.mpr
          intro y hy
          obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (N := M) y
          have hgH : g ∈ H := by
            rw [hH_top]
            trivial
          rw [hH_eq] at hgH
          exact hgH
        have hquot_pi : ∀ q ∈ (Nat.card (G ⧸ M)).primeFactors, q ∈ π := by
          have htop_hall :
              Od.Isaacs.Ch03.IsHallSubgroup π (⊤ : Subgroup (G ⧸ M)) := by
            simpa [hzbic] using hzso
          exact (Od.Isaacs.Ch03.IsHallSubgroup.top_iff (G := G ⧸ M) π).mp
            htop_hall
        exact zow hCop hG_pi hM_inv hM_p hquot_pi hK_pi hK_inv
      · have hzbon : Nat.card H ≤ n := by
          have hH_lt : Nat.card H < Nat.card G :=
            znk hH_top
          omega
        have hCop_H : Nat.Coprime (Nat.card A) (Nat.card H) :=
          zij (H := H) hCop
        have hIH_H : ∀ {Ksub : Subgroup H},
            Od.Isaacs.Ch03.Subgroup.IsPiGroup π Ksub →
              Od.Isaacs.Ch03.IsAInvariant hH_inv.restrict Ksub →
              ∃ L : Subgroup H,
                Od.Isaacs.Ch03.IsHallSubgroup π L ∧
                  Od.Isaacs.Ch03.IsAInvariant hH_inv.restrict L ∧ Ksub ≤ L := by
          intro Ksub hzvz hzsi
          exact ih H A hzbon hCop_H hzvz hzsi
        exact znw hH_inv hzre hK_pi hK_inv hzst hIH_H
theorem zfu
 {G A : Type*} [Group G] [Finite G] [Group.IsSolvable G]
 [Group A] [Finite A] {φ : A →* MulAut G}
 (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
 {π : Set ℕ} {K : Subgroup G}
 (hK_pi : Od.Isaacs.Ch03.Subgroup.IsPiGroup π K)
 (hK_inv : Od.Isaacs.Ch03.IsAInvariant φ K) :
 ∃ H : Subgroup G,
 Od.Isaacs.Ch03.IsHallSubgroup π H ∧
 Od.Isaacs.Ch03.IsAInvariant φ H ∧ K ≤ H :=
  zjc (Nat.card G) G A le_rfl hCop hK_pi hK_inv
end AInvariantHall
end Od.BG.Ch1.S01
end
section
namespace Od.BG.Ch1.S01
open Od.Isaacs.Ch01
open Pointwise
theorem zjd
 {G : Type*} [Group G] [Finite G]
 {A : Type*} [Group A] [Finite A]
 {φ : A →* MulAut G} (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
 (hSolv : Group.IsSolvable A ∨ Group.IsSolvable G)
 {N : Subgroup G} [N.Normal]
 (hN_inv : Od.Isaacs.Ch03.IsAInvariant φ N)
 (hzbli : ∀ a : A, ∀ n ∈ N, (φ a) n = n)
 (hzbcf : ∀ a : A, ∀ g : G, ∃ x ∈ N, (φ a) g = g * x) :
 ∀ a : A, ∀ g : G, (φ a) g = g := by
  intro a g
  obtain ⟨c, hc_fix, hc_coset⟩ :=
    Od.Isaacs.Ch04.zjt hCop hSolv hN_inv
      (fun a' => hzbcf a' g)
  obtain ⟨n, hn_in, hc_eq⟩ := hc_coset
  have hg_eq : g = c * n⁻¹ := by rw [hc_eq]; group
  rw [hg_eq, map_mul, hc_fix a, map_inv, hzbli a n hn_in]
open Od.Isaacs.Ch03 (IsAInvariant) in
def restrictAction {A G : Type*} [Group A] [Group G] {φ : A →* MulAut G} {H : Subgroup G}
    (hH : IsAInvariant φ H) : A →* MulAut ↥H where
  toFun a :=
    { toFun := fun g => ⟨φ a g, hH.smul_mem a g.2⟩
      invFun := fun g => ⟨(φ a)⁻¹ g, hH.zpd a g.2⟩
      left_inv := fun g => Subtype.ext (MulAut.inv_apply_self G (φ a) g.1)
      right_inv := fun g => Subtype.ext (MulAut.apply_inv_self G (φ a) g.1)
      map_mul' := fun x y => Subtype.ext (map_mul (φ a) x.1 y.1) }
  map_one' := MulEquiv.ext fun g => Subtype.ext <| by
    change (φ 1) g.1 = g.1; rw [map_one, MulAut.one_apply]
  map_mul' a b := MulEquiv.ext fun g => Subtype.ext <| by
    change (φ (a * b)) g.1 = (φ a) ((φ b) g.1); rw [map_mul, MulAut.mul_apply]
open Od.Isaacs.Ch03 (IsAInvariant) in
@[simp]
theorem zkm {A G : Type*} [Group A] [Group G] {φ : A →* MulAut G}
    {H : Subgroup G} (hH : IsAInvariant φ H) (a : A) (g : ↥H) :
    (restrictAction hH a g : G) = φ a g := rfl
open Od.Isaacs.Ch03 (IsAInvariant) in
theorem zcy
 {A G : Type*} [Group A] [Finite A] [Group G] [Finite G] [Group.IsNilpotent G]
 {φ : A →* MulAut G}
 (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
 (hCC : Subgroup.centralizer (Subgroup.fixedPointsOfMulAut φ : Set G)
 ≤ Subgroup.fixedPointsOfMulAut φ) :
 ∀ a : A, ∀ g : G, (φ a) g = g := by
  set C := Subgroup.fixedPointsOfMulAut φ with hC
  have hC_inv : IsAInvariant φ C := by
    rw [Od.Isaacs.Ch03.zn]
    intro a g hg
    rw [hC, Subgroup.zo] at hg ⊢
    intro a'
    rw [hg a, hg a']
  have hzvg : IsAInvariant φ (Subgroup.normalizer (C : Set G)) := hC_inv.normalizer
  have hzbai : C ≤ Subgroup.normalizer (C : Set G) := Subgroup.le_normalizer
  have : (C.subgroupOf (Subgroup.normalizer (C : Set G))).Normal := Subgroup.normal_in_normalizer
  have hcardNC : Nat.card ↥(Subgroup.normalizer (C : Set G)) ∣ Nat.card G :=
    (Subgroup.normalizer (C : Set G)).card_subgroup_dvd_card
  have hCopNC : Nat.Coprime (Nat.card A) (Nat.card ↥(Subgroup.normalizer (C : Set G))) :=
    hCop.coprime_dvd_right hcardNC
  have : Group.IsSolvable G := inferInstance
  have hzbid : IsAInvariant (restrictAction hzvg)
      (C.subgroupOf (Subgroup.normalizer (C : Set G))) := by
    rw [Od.Isaacs.Ch03.zn]
    intro a x hx
    have hx' : (x : G) ∈ C := Subgroup.mem_subgroupOf.mp hx
    rw [Subgroup.mem_subgroupOf, zkm]
    exact hC_inv.smul_mem a hx'
  have hzbff : ∀ a : A, ∀ x ∈ C.subgroupOf (Subgroup.normalizer (C : Set G)),
      (restrictAction hzvg a) x = x := by
    intro a x hx
    rw [Subgroup.mem_subgroupOf] at hx
    apply Subtype.ext
    rw [zkm]
    exact (Subgroup.zo.mp hx) a
  have hzbie : ∀ a : A, ∀ x : ↥(Subgroup.normalizer (C : Set G)),
      ∃ y ∈ C.subgroupOf (Subgroup.normalizer (C : Set G)),
        (restrictAction hzvg a) x = x * y := by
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
        rw [hC, Subgroup.zo] at hyc; exact hyc a
      rw [map_mul, map_mul, map_inv] at hfix
      have hyfix : (φ a) y = y := by
        rw [hC, Subgroup.zo] at hy; exact hy a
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
    refine ⟨⟨g⁻¹ * (φ a) g, hzbai hyC⟩, ?_, ?_⟩
    · rw [Subgroup.mem_subgroupOf]; exact hyC
    · apply Subtype.ext
      rw [zkm]
      simp only [Subgroup.coe_mul]
      rw [← hg]; group
  have hzboo : ∀ a : A, ∀ x : ↥(Subgroup.normalizer (C : Set G)),
      (restrictAction hzvg a) x = x :=
    zjd hCopNC (Or.inr inferInstance)
      hzbid hzbff hzbie
  have hzblj : Subgroup.normalizer (C : Set G) ≤ C := by
    intro g hg
    rw [hC, Subgroup.zo]
    intro a
    exact congrArg Subtype.val (hzboo a ⟨g, hg⟩)
  have hNCeqC : Subgroup.normalizer (C : Set G) = C := le_antisymm hzblj hzbai
  have hC_top : C = ⊤ :=
    (normalizerCondition_iff_only_full_group_self_normalizing.mp
      Group.normalizerCondition_of_isNilpotent) C hNCeqC
  intro a g
  have hmem : g ∈ C := hC_top ▸ Subgroup.mem_top g
  rw [hC, Subgroup.zo] at hmem
  exact hmem a
end Od.BG.Ch1.S01
end
section
namespace Od.BG.Ch1.S01
open Od.Isaacs.Ch01
open Pointwise
theorem zeh
 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
 {T : Subgroup G} (hT : IsPGroup p T)
 {M : Subgroup G} (hM_p' : (Nat.card M).Coprime p) :
 T ⊓ M = ⊥ := by
  have hzbaj : T ⊓ M ≤ T := inf_le_left
  have hzvu : T ⊓ M ≤ M := inf_le_right
  have hzbfg : IsPGroup p (T ⊓ M : Subgroup G) :=
    hT.of_injective (Subgroup.inclusion hzbaj) (Subgroup.inclusion_injective hzbaj)
  have hcard_dvd : Nat.card (T ⊓ M : Subgroup G) ∣ Nat.card M :=
    Subgroup.card_dvd_of_le hzvu
  obtain ⟨k, hk⟩ := hzbfg.exists_card_eq
  rw [hk] at hcard_dvd
  have hcop_pow : ((p ^ k).Coprime (Nat.card M)) := (hM_p'.symm).pow_left k
  have hpow_eq_one : p ^ k = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop_pow dvd_rfl hcard_dvd
  rw [hpow_eq_one] at hk
  exact Subgroup.eq_bot_of_card_eq _ hk
theorem zew
 {G : Type*} [Group G] [Finite G]
 {T M : Subgroup G} [M.Normal] (h_disj : T ⊓ M = ⊥) :
 Nat.card (T ⊔ M : Subgroup G) = Nat.card T * Nat.card M := by
  have hzbop : M.subgroupOf T = ⊥ := by
    rw [Subgroup.subgroupOf_eq_bot, Subgroup.disjoint_def]
    intro x hxM hxT
    have hx_inf : x ∈ T ⊓ M := Subgroup.mem_inf.mpr ⟨hxT, hxM⟩
    rwa [h_disj, Subgroup.mem_bot] at hx_inf
  have hzbak : Nat.card (M.subgroupOf T) = 1 := by
    rw [hzbop]; exact Subgroup.card_bot
  have hzbal : Nat.card T = Nat.card (T ⧸ M.subgroupOf T) := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup (M.subgroupOf T)
    rw [hzbak, mul_one] at this
    exact this
  have h_iso := QuotientGroup.quotientInfEquivProdNormalQuotient T M
  have hzboq : Nat.card ((T ⊔ M : Subgroup G) ⧸ (M.subgroupOf (T ⊔ M))) = Nat.card T := by
    rw [hzbal]
    exact (Nat.card_congr h_iso.toEquiv).symm
  have hzxu : Nat.card (M.subgroupOf (T ⊔ M : Subgroup G)) = Nat.card M :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_right : M ≤ T ⊔ M)).toEquiv
  have h_card : Nat.card ↥(T ⊔ M : Subgroup G) =
      Nat.card ((T ⊔ M : Subgroup G) ⧸ (M.subgroupOf (T ⊔ M))) *
      Nat.card (M.subgroupOf (T ⊔ M : Subgroup G)) :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup _
  rw [h_card, hzboq, hzxu]
theorem zmu
 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
 {T : Subgroup G} (hT : IsPGroup p T) (M : Subgroup G) :
 Nat.card (T.subgroupOf (T ⊔ M)) = Nat.card T ∧
 IsPGroup p (T.subgroupOf (T ⊔ M : Subgroup G)) := by
  refine ⟨?_, ?_⟩
  · exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : T ≤ T ⊔ M)).toEquiv
  · exact hT.of_injective (Subgroup.subgroupOfEquivOfLe (le_sup_left : T ≤ T ⊔ M)).toMonoidHom
      (Subgroup.subgroupOfEquivOfLe (le_sup_left : T ≤ T ⊔ M)).injective
theorem zfm
 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
 {T : Subgroup G} (hT : IsPGroup p T)
 {M : Subgroup G} [_hM_norm : M.Normal] (hM_p' : (Nat.card M).Coprime p)
 {S : Subgroup G} (hS_le : S ≤ T ⊔ M) (hzbor : Nat.card S = Nat.card T)
 {Q : Subgroup ↥(T ⊔ M : Subgroup G)} (hzuy : IsPGroup p Q)
 (hzbam : S.subgroupOf (T ⊔ M) ≤ Q) :
 Q = S.subgroupOf (T ⊔ M) := by
  have hzvk : Nat.card (S.subgroupOf (T ⊔ M : Subgroup G)) = Nat.card T := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hS_le).toEquiv, hzbor]
  have h_disj : T ⊓ M = ⊥ := zeh hT hM_p'
  have hzwv : Nat.card (T ⊔ M : Subgroup G) = Nat.card T * Nat.card M :=
    zew h_disj
  obtain ⟨k, hk⟩ := hT.exists_card_eq
  obtain ⟨j, hj⟩ := hzuy.exists_card_eq
  have hQ_dvd : Nat.card Q ∣ Nat.card ↥(T ⊔ M : Subgroup G) :=
    Subgroup.card_subgroup_dvd_card Q
  rw [hzwv, hk, hj] at hQ_dvd
  have hp_cop : (p ^ j).Coprime (Nat.card M) := (hM_p'.symm).pow_left j
  have hpj_dvd_pk : p ^ j ∣ p ^ k := Nat.Coprime.dvd_of_dvd_mul_right hp_cop hQ_dvd
  have hcard_le : Nat.card (S.subgroupOf (T ⊔ M : Subgroup G)) ≤ Nat.card Q :=
    Subgroup.card_le_of_le hzbam
  rw [hzvk, hk, hj] at hcard_le
  have hk_le_j : k ≤ j := (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hcard_le
  have hj_le_k : j ≤ k :=
    (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp hpj_dvd_pk
  have hjk : j = k := le_antisymm hj_le_k hk_le_j
  symm
  apply Subgroup.eq_of_le_of_card_ge hzbam
  rw [hzvk, hk, hj, hjk]
theorem zjx
 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
 {T : Subgroup G} (hT : IsPGroup p T)
 {M : Subgroup G} [_hM_norm : M.Normal] (hM_p' : (Nat.card M).Coprime p)
 {Q : Subgroup ↥(T ⊔ M : Subgroup G)} (hzuy : IsPGroup p Q)
 (hzblk : T.subgroupOf (T ⊔ M) ≤ Q) :
 Q = T.subgroupOf (T ⊔ M) :=
  zfm hT hM_p' le_sup_left rfl hzuy hzblk
theorem zkd
 {G : Type*} [Group G] (T : Subgroup G) (M : Subgroup G) [M.Normal] :
 Subgroup.normalizer T ⊔ M ≤ Subgroup.normalizer (T ⊔ M : Subgroup G) :=
  sup_le Subgroup.normalizer_le_normalizer_sup_normal
    (le_sup_right.trans Subgroup.le_normalizer)
theorem zhz
 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
 {T : Subgroup G} (hT : IsPGroup p T)
 {M : Subgroup G} [hzbrq : M.Normal] (hM_p' : (Nat.card M).Coprime p) :
 Subgroup.normalizer (T ⊔ M : Subgroup G) = Subgroup.normalizer T ⊔ M := by
  apply le_antisymm _ (zkd T M)
  intro x hx
  have h_disj : T ⊓ M = ⊥ := zeh hT hM_p'
  have hzwv : Nat.card (T ⊔ M : Subgroup G) = Nat.card T * Nat.card M :=
    zew h_disj
  have hzwa : T ≤ (T ⊔ M : Subgroup G) := le_sup_left
  have hzbri : M ≤ (T ⊔ M : Subgroup G) := le_sup_right
  have hx_norm : ∀ s, s ∈ (T ⊔ M : Subgroup G) ↔ x * s * x⁻¹ ∈ T ⊔ M :=
    Subgroup.mem_normalizer_iff.mp hx
  let TSyl : Sylow p ↥(T ⊔ M : Subgroup G) :=
    ⟨T.subgroupOf (T ⊔ M),
     (zmu hT M).2,
     fun {Q} hQ hle => zjx hT hM_p' hQ hle⟩
  let T_x : Subgroup G := T.map (MulAut.conj x).toMonoidHom
  have hzbos : IsPGroup p T_x :=
    hT.of_equiv (Subgroup.equivMapOfInjective T _ (MulAut.conj x).injective)
  have hzyp : Nat.card T_x = Nat.card T :=
    (Nat.card_congr (Subgroup.equivMapOfInjective T _ (MulAut.conj x).injective).toEquiv).symm
  have hztp : T_x ≤ (T ⊔ M : Subgroup G) := by
    rintro a ⟨t, ht, hta⟩
    rw [← hta]
    change x * t * x⁻¹ ∈ T ⊔ M
    exact (hx_norm t).mp (hzwa ht)
  have hzbcg : IsPGroup p (T_x.subgroupOf (T ⊔ M : Subgroup G)) :=
    hzbos.of_injective (Subgroup.subgroupOfEquivOfLe hztp).toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hztp).injective
  have hzbqi : Nat.card (T_x.subgroupOf (T ⊔ M : Subgroup G)) = Nat.card T := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hztp).toEquiv, hzyp]
  let T_xSyl : Sylow p ↥(T ⊔ M : Subgroup G) :=
    ⟨T_x.subgroupOf (T ⊔ M),
     hzbcg,
     fun {Q} hQ_pg hzbfh =>
       zfm hT hM_p' hztp hzyp hQ_pg hzbfh⟩
  obtain ⟨y, hy⟩ := MulAction.exists_smul_eq (↥(T ⊔ M : Subgroup G)) TSyl T_xSyl
  have hy_carrier : (y • TSyl).toSubgroup = T_xSyl.toSubgroup := congrArg Sylow.toSubgroup hy
  have hzxv : MulAut.conj (y : G) • T = T_x := by
    have h1 : (y • TSyl).toSubgroup = MulAut.conj y • T.subgroupOf (T ⊔ M) := rfl
    have h2 : T_xSyl.toSubgroup = T_x.subgroupOf (T ⊔ M : Subgroup G) := rfl
    have h3 : MulAut.conj y • T.subgroupOf (T ⊔ M : Subgroup G) =
        (MulAut.conj (y : G) • T).subgroupOf (T ⊔ M : Subgroup G) :=
      Subgroup.conj_smul_subgroupOf hzwa y
    rw [h1, h2, h3] at hy_carrier
    have hzbch : MulAut.conj (y : G) • T ≤ (T ⊔ M : Subgroup G) := by
      rintro - ⟨t, ht, rfl⟩
      change (y : G) * t * (y : G)⁻¹ ∈ T ⊔ M
      exact (T ⊔ M).mul_mem ((T ⊔ M).mul_mem y.2 (hzwa ht)) ((T ⊔ M).inv_mem y.2)
    rw [Subgroup.subgroupOf_inj] at hy_carrier
    rwa [inf_of_le_left hzbch, inf_of_le_left hztp] at hy_carrier
  have hy_in_MT : (y : G) ∈ (M ⊔ T : Subgroup G) := by
    rw [sup_comm]; exact y.2
  obtain ⟨m, hm_M, t', ht'_T, hmt⟩ := Subgroup.mem_sup_of_normal_left.mp hy_in_MT
  have hzbci : MulAut.conj t' • T = T := by
    ext s
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, rfl⟩
      change t' * u * t'⁻¹ ∈ T
      exact T.mul_mem (T.mul_mem ht'_T hu) (T.inv_mem ht'_T)
    · intro hs
      refine ⟨t'⁻¹ * s * t', T.mul_mem (T.mul_mem (T.inv_mem ht'_T) hs) ht'_T, ?_⟩
      change t' * (t'⁻¹ * s * t') * t'⁻¹ = s
      group
  have hzuz : MulAut.conj (y : G) • T = MulAut.conj m • T := by
    rw [← hmt, map_mul, mul_smul, hzbci]
  have hzww : MulAut.conj m • T = T_x := hzuz.symm.trans hzxv
  have hzbfi : m⁻¹ * x ∈ Subgroup.normalizer T := by
    rw [Subgroup.mem_normalizer_iff]
    intro t
    refine ⟨?_, ?_⟩
    ·
      intro ht
      have hxtx_in_Tx : x * t * x⁻¹ ∈ T_x := ⟨t, ht, by simp [MulAut.conj_apply]⟩
      rw [← hzww] at hxtx_in_Tx
      obtain ⟨s, hs, hms⟩ := hxtx_in_Tx
      have hms_eq : m * s * m⁻¹ = x * t * x⁻¹ := by
        rw [← MulAut.conj_apply m s]; exact hms
      have h_eq : m⁻¹ * x * t * (m⁻¹ * x)⁻¹ = s := by
        have step : m⁻¹ * (x * t * x⁻¹) * m = s := by rw [← hms_eq]; group
        calc m⁻¹ * x * t * (m⁻¹ * x)⁻¹
            = m⁻¹ * (x * t * x⁻¹) * m := by group
          _ = s := step
      rw [h_eq]; exact hs
    ·
      intro hut
      set u := m⁻¹ * x * t * (m⁻¹ * x)⁻¹ with hu_def
      have hmum_eq_xtx : m * u * m⁻¹ = x * t * x⁻¹ := by rw [hu_def]; group
      have hmum_in_mT : m * u * m⁻¹ ∈ MulAut.conj m • T :=
        ⟨u, hut, by simp [MulAut.conj_apply]⟩
      rw [hzww, hmum_eq_xtx] at hmum_in_mT
      obtain ⟨s, hs, hxs⟩ := hmum_in_mT
      have hxs_eq : x * s * x⁻¹ = x * t * x⁻¹ := by
        rw [← MulAut.conj_apply x s]; exact hxs
      have h_st : s = t := mul_left_cancel (mul_right_cancel hxs_eq)
      rw [← h_st]; exact hs
  have h_x_eq : x = m * (m⁻¹ * x) := by group
  rw [h_x_eq]
  have hzbif : m * (m⁻¹ * x) ∈ (M : Subgroup G) ⊔ Subgroup.normalizer T :=
    Subgroup.mul_mem_sup hm_M hzbfi
  rwa [sup_comm] at hzbif
theorem zgg
 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
 {T : Subgroup G} (hT : IsPGroup p T)
 {M : Subgroup G} [M.Normal] (hM_p' : (Nat.card M).Coprime p) :
 (Subgroup.centralizer
 ((T.map (QuotientGroup.mk' M) : Subgroup (G ⧸ M)) : Set (G ⧸ M))).comap
 (QuotientGroup.mk' M)
 = Subgroup.centralizer (T : Set G) ⊔ M := by
  set f := QuotientGroup.mk' M with hf
  have hsurj : Function.Surjective f := QuotientGroup.mk'_surjective M
  have hker : f.ker = M := QuotientGroup.ker_mk' M
  have hdisj : T ⊓ M = ⊥ := zeh hT hM_p'
  apply le_antisymm
  ·
    intro x hx
    rw [Subgroup.mem_comap] at hx
    have hxN : x ∈ Subgroup.normalizer (T ⊔ M : Subgroup G) := by
      have hxn : f x ∈ Subgroup.normalizer (T.map f : Subgroup (G ⧸ M)) :=
        Subgroup.centralizer_le_normalizer _ hx
      have e1 : (T.map f).comap f = (T ⊔ M : Subgroup G) := by
        rw [Subgroup.comap_map_eq, hker]
      have e2 := Subgroup.comap_normalizer_eq_of_surjective (T.map f) hsurj
      have hmem : x ∈ (Subgroup.normalizer (T.map f : Subgroup (G ⧸ M))).comap f := by
        rw [Subgroup.mem_comap]; exact hxn
      rw [e2, e1] at hmem
      exact hmem
    rw [zhz hT hM_p', sup_comm] at hxN
    obtain ⟨m, hm, n, hn, hmn⟩ := Subgroup.mem_sup_of_normal_left.mp hxN
    have hfm : f m = 1 := MonoidHom.mem_ker.mp (by rw [hker]; exact hm)
    have hfn : f n = f x := by rw [← hmn, map_mul, hfm, one_mul]
    have hn_cent : n ∈ Subgroup.centralizer (T : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro t ht
      have htT : t ∈ T := SetLike.mem_coe.mp ht
      have hcomm : f n * f t = f t * f n := by
        have hft : (f t) ∈ (↑(T.map f) : Set (G ⧸ M)) :=
          SetLike.mem_coe.mpr (Subgroup.mem_map_of_mem f htT)
        rw [hfn]
        exact (Subgroup.mem_centralizer_iff.mp hx (f t) hft).symm
      have hcM : n * t * n⁻¹ * t⁻¹ ∈ M := by
        rw [← hker]
        refine MonoidHom.mem_ker.mpr ?_
        have : f n * f t * (f n)⁻¹ * (f t)⁻¹ = 1 := by rw [hcomm]; group
        simpa [map_mul, map_inv] using this
      have hcT : n * t * n⁻¹ * t⁻¹ ∈ T := by
        have hntn : n * t * n⁻¹ ∈ T := (Subgroup.mem_normalizer_iff.mp hn t).mp htT
        exact T.mul_mem hntn (T.inv_mem htT)
      have hc1 : n * t * n⁻¹ * t⁻¹ = 1 :=
        Subgroup.mem_bot.mp (hdisj ▸ Subgroup.mem_inf.mpr ⟨hcT, hcM⟩)
      have h1 : n * t * n⁻¹ = t := mul_inv_eq_one.mp hc1
      calc t * n = (n * t * n⁻¹) * n := by rw [h1]
        _ = n * t := by group
    rw [sup_comm]
    exact Subgroup.mem_sup_of_normal_left.mpr ⟨m, hm, n, hn_cent, hmn⟩
  ·
    rw [sup_le_iff]
    refine ⟨?_, ?_⟩
    · intro c hc
      rw [Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
      rintro h ⟨t, ht, rfl⟩
      rw [← map_mul, ← map_mul]
      exact congrArg f (Subgroup.mem_centralizer_iff.mp hc t ht)
    · intro μ hμ
      rw [Subgroup.mem_comap]
      have hμ1 : f μ = 1 := MonoidHom.mem_ker.mp (by rw [hker]; exact hμ)
      rw [hμ1]
      exact Subgroup.one_mem _
theorem zlw
 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
 (hp' : Od.Isaacs.Ch03.oPiCore {q | q ∉ ({p} : Set ℕ)} G = ⊥) :
 Subgroup.centralizer (Od.Isaacs.Ch03.oPiCore ({p} : Set ℕ) G : Set G) ≤
 Od.Isaacs.Ch03.oPiCore ({p} : Set ℕ) G :=
  Od.Isaacs.Ch03.zqi ({p} : Set ℕ) hp'
private theorem zhi
 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
 {R : Subgroup G} (hR : IsPGroup p R)
 {u : G} (huM : u ∈ Od.GroupTheory.opiCoreInG ({p} : Set ℕ)ᶜ
 (Subgroup.centralizer (R : Set G))) :
 u ∈ Subgroup.centralizer ((Od.Isaacs.Ch01.opCore p G : Subgroup G) : Set G) := by
  classical
  set M : Subgroup G := Od.GroupTheory.opiCoreInG ({p} : Set ℕ)ᶜ
    (Subgroup.centralizer (R : Set G)) with hM
  set T : Subgroup G := Od.Isaacs.Ch01.opCore p G with hT
  set RT : Subgroup G := R ⊔ T with hRT
  have huC : u ∈ Subgroup.centralizer (R : Set G) :=
    Od.GroupTheory.zk _ _ huM
  have hMp' : Nat.Coprime (Nat.card ↥M) p := by
    refine Od.Isaacs.Ch03.Nat.zi (π := ({p} : Set ℕ)ᶜ)
      Nat.card_pos.ne' (Fact.out : p.Prime).pos.ne' ?_ ?_
    · intro q hq
      rw [hM, Od.GroupTheory.zle] at hq
      exact Od.Isaacs.Ch03.oPiCore.isPiGroup (({p} : Set ℕ)ᶜ) q hq
    · intro q hq
      rw [Nat.Prime.primeFactors (Fact.out : p.Prime), Finset.mem_singleton] at hq
      simp [hq]
  have hu_cop : (orderOf u).Coprime p := by
    have hdvd : orderOf u ∣ Nat.card ↥M := by
      have h : orderOf (⟨u, huM⟩ : ↥M) ∣ Nat.card ↥M := orderOf_dvd_natCard _
      rwa [Subgroup.orderOf_mk] at h
    exact Nat.Coprime.coprime_dvd_left hdvd hMp'
  have hTnorm : T.Normal := by rw [hT]; exact Od.Isaacs.Ch01.opCore.normal p G
  have hRT_pg : IsPGroup p ↥RT :=
    hR.to_sup_of_normal_right (Od.Isaacs.Ch01.zep p G)
  have hzbig : RT ⊓ M = ⊥ := zeh hRT_pg hMp'
  have hu_norm_RT : u ∈ Subgroup.normalizer RT := by
    have huNR : u ∈ Subgroup.normalizer (R : Set G) :=
      Subgroup.centralizer_le_normalizer (R : Set G) huC
    rw [hRT]
    exact zkd R T (Subgroup.mem_sup_left huNR)
  have hzu_le : Subgroup.zpowers u ≤ Subgroup.normalizer RT :=
    Subgroup.zpowers_le.mpr hu_norm_RT
  set φ : ↥(Subgroup.zpowers u) →* MulAut ↥RT :=
    RT.normalizerMonoidHom.comp (Subgroup.inclusion hzu_le) with hφ
  have hφcoe : ∀ (a : ↥(Subgroup.zpowers u)) (g : ↥RT),
      ((φ a) g : G) = (a : G) * (g : G) * (a : G)⁻¹ := by
    intro a g; rw [hφ]; rfl
  have hzbih : R.subgroupOf RT ≤ Subgroup.fixedPointsOfMulAut φ := by
    intro g hg
    rw [Subgroup.mem_subgroupOf] at hg
    rw [Subgroup.zo]
    intro a
    refine Subtype.ext ?_
    rw [hφcoe]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp a.2
    have hgu : Commute (g : G) u := Subgroup.mem_centralizer_iff.mp huC (g : G) hg
    have hcomm : Commute (a : G) (g : G) := by rw [← hk]; exact (hgu.symm).zpow_left k
    rw [hcomm.eq, mul_assoc, mul_inv_cancel, mul_one]
  have hzban : Subgroup.centralizer ((R.subgroupOf RT : Subgroup ↥RT) : Set ↥RT)
      ≤ Subgroup.fixedPointsOfMulAut φ := by
    intro c hc
    rw [Subgroup.zo]
    intro a
    refine Subtype.ext ?_
    rw [hφcoe]
    have hc_cent_R : (c : G) ∈ Subgroup.centralizer (R : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro r hr
      have hr' : (⟨r, Subgroup.mem_sup_left hr⟩ : ↥RT) ∈ (R.subgroupOf RT : Subgroup ↥RT) := by
        rw [Subgroup.mem_subgroupOf]; exact hr
      have hcr := Subgroup.mem_centralizer_iff.mp hc ⟨r, Subgroup.mem_sup_left hr⟩ hr'
      exact congrArg Subtype.val hcr
    have hcomm_M : (c : G) * u * (c : G)⁻¹ * u⁻¹ ∈ M := by
      have hcu : (c : G) * u * (c : G)⁻¹ ∈ M :=
        ((Subgroup.mem_normalizer_iff.mp
          (Od.GroupTheory.zh _ _ hc_cent_R)) u).mp huM
      exact M.mul_mem hcu (M.inv_mem huM)
    have hcomm_RT : (c : G) * u * (c : G)⁻¹ * u⁻¹ ∈ RT := by
      have hucu : u * (c : G)⁻¹ * u⁻¹ ∈ RT :=
        ((Subgroup.mem_normalizer_iff.mp hu_norm_RT) (c : G)⁻¹).mp (RT.inv_mem c.2)
      have hrw : (c : G) * u * (c : G)⁻¹ * u⁻¹ = (c : G) * (u * (c : G)⁻¹ * u⁻¹) := by group
      rw [hrw]; exact RT.mul_mem c.2 hucu
    have hcomm1 : (c : G) * u * (c : G)⁻¹ * u⁻¹ = 1 :=
      Subgroup.mem_bot.mp (hzbig ▸ Subgroup.mem_inf.mpr ⟨hcomm_RT, hcomm_M⟩)
    have hcu_eq : u * (c : G) = (c : G) * u := by
      have h1 : (c : G) * u * (c : G)⁻¹ = u := mul_inv_eq_one.mp hcomm1
      calc u * (c : G) = ((c : G) * u * (c : G)⁻¹) * (c : G) := by rw [h1]
        _ = (c : G) * u := by group
    have hcu : Commute u (c : G) := hcu_eq
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp a.2
    have hac : Commute (a : G) (c : G) := by rw [← hk]; exact hcu.zpow_left k
    rw [hac.eq, mul_assoc, mul_inv_cancel, mul_one]
  have hCC : Subgroup.centralizer (Subgroup.fixedPointsOfMulAut φ : Set ↥RT)
      ≤ Subgroup.fixedPointsOfMulAut φ :=
    calc Subgroup.centralizer (Subgroup.fixedPointsOfMulAut φ : Set ↥RT)
        ≤ Subgroup.centralizer ((R.subgroupOf RT : Subgroup ↥RT) : Set ↥RT) :=
          Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr hzbih)
      _ ≤ Subgroup.fixedPointsOfMulAut φ := hzban
  have : Group.IsNilpotent ↥RT := hRT_pg.isNilpotent
  have hcop : Nat.Coprime (Nat.card ↥(Subgroup.zpowers u)) (Nat.card ↥RT) := by
    obtain ⟨n, hn⟩ := hRT_pg.exists_card_eq
    rw [Nat.card_zpowers, hn]
    exact hu_cop.pow_right n
  have htrivφ := zcy
    (A := ↥(Subgroup.zpowers u)) (G := ↥RT) (φ := φ) hcop hCC
  rw [Subgroup.mem_centralizer_iff]
  intro x hxT
  have hxRT : x ∈ RT := Subgroup.mem_sup_right hxT
  have h := htrivφ ⟨u, Subgroup.mem_zpowers u⟩ ⟨x, hxRT⟩
  have hco := congrArg Subtype.val h
  rw [hφcoe] at hco
  have hco' : u * x * u⁻¹ = x := hco
  have hux : u * x = x * u := by
    have hcg := congrArg (· * u) hco'; simpa [mul_assoc] using hcg
  exact hux.symm
theorem zhf
 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
 {R : Subgroup G} (hR : IsPGroup p R)
 (hbot : Od.Isaacs.Ch03.oPiCore ({p} : Set ℕ)ᶜ G = ⊥) :
 Od.GroupTheory.opiCoreInG ({p} : Set ℕ)ᶜ (Subgroup.centralizer (R : Set G)) = ⊥ := by
  set M : Subgroup G := Od.GroupTheory.opiCoreInG ({p} : Set ℕ)ᶜ
    (Subgroup.centralizer (R : Set G)) with hM
  set T : Subgroup G := Od.Isaacs.Ch01.opCore p G with hT
  have hzbot : M ≤ T := by
    have hzbll : M ≤ Subgroup.centralizer (T : Set G) := fun u hu =>
      zhi hR (hM ▸ hu)
    have hset : {q | q ∉ ({p} : Set ℕ)} = ({p} : Set ℕ)ᶜ := by ext q; simp
    have hHH := zlw (p := p) (G := G) (by rw [hset]; exact hbot)
    rw [Od.Isaacs.Ch04.zke, ← hT] at hHH
    exact hzbll.trans hHH
  have hMp' : Nat.Coprime (Nat.card ↥M) p := by
    refine Od.Isaacs.Ch03.Nat.zi (π := ({p} : Set ℕ)ᶜ)
      Nat.card_pos.ne' (Fact.out : p.Prime).pos.ne' ?_ ?_
    · intro q hq
      rw [hM, Od.GroupTheory.zle] at hq
      exact Od.Isaacs.Ch03.oPiCore.isPiGroup (({p} : Set ℕ)ᶜ) q hq
    · intro q hq
      rw [Nat.Prime.primeFactors (Fact.out : p.Prime), Finset.mem_singleton] at hq
      simp [hq]
  obtain ⟨n, hn⟩ := (Od.Isaacs.Ch01.zep p G).exists_card_eq
  have hdvd : Nat.card ↥M ∣ Nat.card ↥T := Subgroup.card_dvd_of_le hzbot
  rw [hT, hn] at hdvd
  have hcard1 : Nat.card ↥M = 1 := by
    have hg := Nat.gcd_eq_left hdvd
    rw [← hg]; exact hMp'.pow_right n
  exact (Subgroup.card_eq_one).mp hcard1
theorem zkj
 {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
 {R : Subgroup G} (hR : IsPGroup p R) :
 Od.GroupTheory.opiCoreInG ({p} : Set ℕ)ᶜ (Subgroup.centralizer (R : Set G)) ≤
 Od.Isaacs.Ch03.oPiCore ({p} : Set ℕ)ᶜ G := by
  set M : Subgroup G := Od.GroupTheory.opiCoreInG ({p} : Set ℕ)ᶜ
    (Subgroup.centralizer (R : Set G)) with hMdef
  set M₀ : Subgroup G := Od.Isaacs.Ch03.oPiCore ({p} : Set ℕ)ᶜ G with hM₀def
  have hzbrr : M₀.Normal := by rw [hM₀def]; infer_instance
  set f : G →* G ⧸ M₀ := QuotientGroup.mk' M₀ with hfdef
  have hsurj : Function.Surjective f := QuotientGroup.mk'_surjective M₀
  have hker : f.ker = M₀ := QuotientGroup.ker_mk' M₀
  have hM₀p' : Nat.Coprime (Nat.card ↥M₀) p := by
    refine Od.Isaacs.Ch03.Nat.zi
      (π := ({p} : Set ℕ)ᶜ) Nat.card_pos.ne' (Fact.out : p.Prime).pos.ne' ?_ ?_
    · intro q hq
      rw [hM₀def] at hq
      exact Od.Isaacs.Ch03.oPiCore.isPiGroup (({p} : Set ℕ)ᶜ) q hq
    · intro q hq
      rw [Nat.Prime.primeFactors (Fact.out : p.Prime), Finset.mem_singleton] at hq
      simp [hq]
  have hM₀map : M₀.map f = ⊥ := by rw [Subgroup.map_eq_bot_iff]; exact hker.ge
  set Cbar : Subgroup (G ⧸ M₀) := Subgroup.centralizer ((R.map f) : Set (G ⧸ M₀)) with hzbrj
  have hbrick1 : Cbar.comap f = Subgroup.centralizer (R : Set G) ⊔ M₀ :=
    zgg hR hM₀p'
  have hzbdf : Cbar = (Subgroup.centralizer (R : Set G)).map f := by
    have h := congrArg (Subgroup.map f) hbrick1
    rwa [Subgroup.map_comap_eq_self_of_surjective hsurj, Subgroup.map_sup, hM₀map,
      sup_bot_eq] at h
  set K : Subgroup (G ⧸ M₀) := M.map f with hKdef
  have hzbou : M ≤ Subgroup.centralizer (R : Set G) :=
    Od.GroupTheory.zk _ _
  have hKC : K ≤ Cbar := by rw [hKdef, hzbdf]; exact Subgroup.map_mono hzbou
  have hzxw : ∀ g ∈ Cbar, ∀ x ∈ K, g * x * g⁻¹ ∈ K := by
    intro g hg x hx
    rw [hzbdf] at hg
    obtain ⟨y, hy, rfl⟩ := hg
    rw [hKdef] at hx ⊢
    obtain ⟨m, hm, rfl⟩ := hx
    have hconj : y * m * y⁻¹ ∈ M :=
      (Subgroup.mem_normalizer_iff.mp
        (Od.GroupTheory.zh ({p} : Set ℕ)ᶜ
          (Subgroup.centralizer (R : Set G)) hy) m).mp hm
    have heq : f y * f m * (f y)⁻¹ = f (y * m * y⁻¹) := by rw [map_mul, map_mul, map_inv]
    rw [heq]
    exact Subgroup.mem_map_of_mem f hconj
  have hzbdd : (K.subgroupOf Cbar).Normal := by
    refine ⟨fun n hn g => ?_⟩
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    exact hzxw (g : G ⧸ M₀) g.2 (n : G ⧸ M₀) hn
  have hM_pi : Od.Isaacs.Ch03.Subgroup.IsPiGroup ({p} : Set ℕ)ᶜ M := by
    intro q hq
    rw [hMdef, Od.GroupTheory.zle] at hq
    exact Od.Isaacs.Ch03.oPiCore.isPiGroup (({p} : Set ℕ)ᶜ) q hq
  have hK_pi : Od.Isaacs.Ch03.Subgroup.IsPiGroup ({p} : Set ℕ)ᶜ K := by
    intro q hq
    have hdvd : Nat.card ↥K ∣ Nat.card ↥M := by rw [hKdef]; exact Subgroup.card_map_dvd _ _
    exact hM_pi q (Nat.primeFactors_mono hdvd Nat.card_pos.ne' hq)
  have hzzi : K.subgroupOf Cbar ≤ Od.Isaacs.Ch03.oPiCore ({p} : Set ℕ)ᶜ ↥Cbar :=
    (Od.Isaacs.Ch03.Subgroup.IsPiGroup.subgroupOf hKC hK_pi).le_oPiCore
  have hK_le : K ≤ Od.GroupTheory.opiCoreInG ({p} : Set ℕ)ᶜ Cbar := by
    intro x hx
    have hxCbar : x ∈ Cbar := hKC hx
    have hmem : (⟨x, hxCbar⟩ : ↥Cbar) ∈ Od.Isaacs.Ch03.oPiCore ({p} : Set ℕ)ᶜ ↥Cbar :=
      hzzi (by rw [Subgroup.mem_subgroupOf]; exact hx)
    change x ∈ (Od.Isaacs.Ch03.oPiCore ({p} : Set ℕ)ᶜ ↥Cbar).map Cbar.subtype
    exact Subgroup.mem_map.mpr ⟨⟨x, hxCbar⟩, hmem, rfl⟩
  have hbarbot : Od.Isaacs.Ch03.oPiCore ({p} : Set ℕ)ᶜ (G ⧸ M₀) = ⊥ :=
    Od.Isaacs.Ch03.zoh ({p} : Set ℕ)ᶜ
  have hzblm : Od.GroupTheory.opiCoreInG ({p} : Set ℕ)ᶜ Cbar = ⊥ :=
    zhf (hR.map f) hbarbot
  have hKbot : K = ⊥ := le_bot_iff.mp (hK_le.trans hzblm.le)
  have hMmap : M.map f = ⊥ := by rw [← hKdef]; exact hKbot
  rw [Subgroup.map_eq_bot_iff, hker] at hMmap
  exact hMmap
variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]
end Od.BG.Ch1.S01
end
section
open Finset
namespace Od.Isaacs.Ch06
theorem zgi
 {A U : Type*} [Group A] [Finite A] [CommGroup U] [Finite U] [Nontrivial U]
 [MulDistribMulAction A U]
 (hFrob : IsFrobeniusAction A U) {p : ℕ} (hp : p.Prime)
 (hElem : Od.GroupTheory.IsElementaryAbelian p A) (hCard : Nat.card A = p ^ 2) :
 False := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite U
  have hN : ∀ a : A, a ≠ 1 → ∀ v : U, ∏ i ∈ range p, a ^ i • v = 1 := by
    intro a ha v
    by_contra h
    refine hFrob a ha _ h ?_
    rw [Finset.smul_prod']
    have h1 := Finset.prod_range_succ (fun i => a ^ i • v) p
    rw [Finset.prod_range_succ', hElem.2 a, pow_zero] at h1
    refine (Finset.prod_congr rfl fun i _ => ?_).trans (mul_right_cancel h1)
    rw [smul_smul, ← pow_succ']
  have hnt : Nontrivial A := by
    rw [← Finite.one_lt_card_iff_nontrivial, hCard]
    exact Nat.one_lt_pow two_ne_zero hp.one_lt
  obtain ⟨t, ht⟩ := exists_ne (1 : A)
  have hot : orderOf t = p := orderOf_eq_prime (hElem.2 t) ht (hp := ⟨hp⟩)
  obtain ⟨s, hs⟩ : ∃ s : A, s ∉ Subgroup.zpowers t := by
    by_contra h
    push Not at h
    have h1 : Subgroup.zpowers t = ⊤ := top_unique fun x _ => h x
    have h2 := Nat.card_zpowers t
    rw [h1, Subgroup.card_top, hCard, hot] at h2
    have := hp.one_lt
    nlinarith
  have hpow : ∀ v : U, v ^ p = 1 := by
    intro v
    have h1 : ∏ i ∈ range p, ∏ k ∈ range p, (s * t ^ i) ^ k • v = 1 :=
      Finset.prod_eq_one fun i _ => hN _ (fun h => hs (by
        rw [eq_inv_of_mul_eq_one_left h]
        exact inv_mem (pow_mem (Subgroup.mem_zpowers t) i))) v
    rw [Finset.prod_comm, Finset.prod_eq_single_of_mem 0 (mem_range.2 hp.pos)] at h1
    · simpa using h1
    · intro k hk hk0
      have h2 := hN (t ^ k) (pow_ne_one_of_lt_orderOf hk0 (hot ▸ mem_range.1 hk)) v
      rw [← smul_one (s ^ k), ← h2, Finset.smul_prod']
      refine Finset.prod_congr rfl fun i _ => ?_
      have hc : Commute s (t ^ i) := hElem.1 _ _
      rw [hc.mul_pow, smul_smul, ← pow_mul, ← pow_mul, mul_comm i k]
  have hcop : ¬ p ∣ Nat.card U := by
    intro hd
    have h1 := hFrob.zps
    have h2 : p ∣ Fintype.card A := by
      rw [← Nat.card_eq_fintype_card, hCard]; exact dvd_pow_self p two_ne_zero
    rw [← Nat.card_eq_fintype_card (α := U)] at h1
    have h3 := (h1.of_dvd h2).symm.trans ((Nat.modEq_zero_iff_dvd).2 hd)
    exact hp.one_lt.ne' (Nat.dvd_one.1 ((Nat.modEq_zero_iff_dvd).1 h3))
  obtain ⟨v, hv⟩ := exists_ne (1 : U)
  have h1 := orderOf_dvd_of_pow_eq_one (hpow v)
  have h2 := orderOf_dvd_natCard v
  exact hv (orderOf_eq_one_iff.1 (Nat.eq_one_of_dvd_coprimes
    ((hp.coprime_iff_not_dvd).2 hcop) h1 h2))
end Od.Isaacs.Ch06
end
section
namespace Od.Isaacs.Ch06
open scoped IsMulCommutative
section
theorem zot
 {A : Type*} [Group A] [Finite A] [IsMulCommutative A]
 (hSylow : ∀ p : ℕ, p.Prime → ∀ P : Sylow p A, IsCyclic P) :
 IsCyclic A := by
  have : IsZGroup A := ⟨hSylow⟩
  exact inferInstance
end
section
theorem zdt
 {A U : Type*} [Group A] [Group U] [Finite U] [Nontrivial U]
 [MulDistribMulAction A U] (hFrob : IsFrobeniusAction A U)
 (B : Subgroup A) [Finite B] [Group.IsSolvable B] :
 ∃ M : Subgroup U, Nontrivial M ∧ IsMulCommutative M ∧
 ∀ b : B, ∀ m ∈ M, (b : A) • m ∈ M := by
  classical
  let φ : B →* MulAut U := MulDistribMulAction.toMulAut B U
  have hFrobB : IsFrobeniusAction B U := IsFrobeniusAction.actorSubgroup hFrob B
  have hCop : Nat.Coprime (Nat.card B) (Nat.card U) := by
    have : Fintype B := Fintype.ofFinite B
    have : Fintype U := Fintype.ofFinite U
    simpa only [Nat.card_eq_fintype_card] using
      (IsFrobeniusAction.zqz (A := B) (N := U) hFrobB).symm
  have hzbii : 1 < Nat.card U :=
    Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hzbii.ne'
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨R, hR_inv⟩ :=
    Od.Isaacs.Ch04.zme (G := U) (A := B) (φ := φ)
      hCop (Or.inl (inferInstance : Group.IsSolvable B)) p
  let M : Subgroup U := (Subgroup.center R).map (R : Subgroup U).subtype
  have hM_inv : Od.Isaacs.Ch03.IsAInvariant φ M := by
    simpa [M] using
      (Od.Isaacs.Ch03.IsAInvariant.zjh
        (φ := φ) hR_inv (K := Subgroup.center R))
  have hzbij : (R : Subgroup U) ≠ ⊥ := R.ne_bot_of_dvd_card hp_dvd
  have hzbqj : Nontrivial R :=
    (Subgroup.nontrivial_iff_ne_bot (R : Subgroup U)).mpr hzbij
  have hzro : Nontrivial (Subgroup.center R) :=
    R.isPGroup'.center_nontrivial
  have hzrc : M ≠ ⊥ := by
    dsimp [M]
    rw [Subgroup.map_eq_bot_iff_of_injective
      (H := Subgroup.center R) (R : Subgroup U).subtype_injective]
    exact (Subgroup.nontrivial_iff_ne_bot (Subgroup.center R)).mp hzro
  refine ⟨M, (Subgroup.nontrivial_iff_ne_bot M).mpr hzrc, ?_, ?_⟩
  · dsimp [M]
    infer_instance
  · intro b m hm
    simpa [φ, Subgroup.smul_def] using hM_inv.smul_mem b hm
theorem zcr
 {A U : Type*} [Group A] [Group U] [MulDistribMulAction A U]
 (hFrob : IsFrobeniusAction A U) (B : Subgroup A) [Finite B]
 {p : ℕ} (hp : p.Prime)
 (hElem : Od.GroupTheory.IsElementaryAbelian p B) (hCard : Nat.card B = p ^ 2)
 (M : Subgroup U) [Finite M] [Nontrivial M] [IsMulCommutative M]
 (hM : ∀ b : B, ∀ m ∈ M, (b : A) • m ∈ M) :
 False := by
  let : CommGroup M := inferInstance
  let : MulDistribMulAction B M := by
    letI : SMul B M := ⟨fun b m => ⟨(b : A) • (m : U), hM b m m.2⟩⟩
    exact Subtype.coe_injective.mulDistribMulAction M.subtype (fun _ _ => rfl)
  have hFrobM : IsFrobeniusAction B M := by
    intro b hb m hm hfix
    have hbA : (b : A) ≠ 1 := fun hbA => hb (Subtype.ext hbA)
    have hmU : (m : U) ≠ 1 := fun hmU => hm (Subtype.ext hmU)
    exact hFrob (b : A) hbA (m : U) hmU (Subtype.ext_iff.mp hfix)
  exact zgi hFrobM hp hElem hCard
theorem zcg
 {A U : Type*} [Group A] [Group U] [Finite U] [Nontrivial U]
 [MulDistribMulAction A U]
 (hFrob : IsFrobeniusAction A U) (B : Subgroup A) [Finite B]
 {p : ℕ} (hp : p.Prime)
 (hElem : Od.GroupTheory.IsElementaryAbelian p B) (hCard : Nat.card B = p ^ 2) :
 False := by
  have : IsMulCommutative B := ⟨⟨fun x y => hElem.comm x y⟩⟩
  let : CommGroup B := inferInstance
  have : Group.IsSolvable B := inferInstance
  obtain ⟨M, hzsm, hzbde, hM_inv⟩ :=
    zdt hFrob B
  have : Nontrivial M := hzsm
  have : IsMulCommutative M := hzbde
  exact
    zcr
      hFrob B hp hElem hCard M hM_inv
theorem zhq
 {A U : Type*} [Group A] [Finite A] [Group U] [Finite U] [Nontrivial U]
 [MulDistribMulAction A U]
 (hFrob : IsFrobeniusAction A U) {p : ℕ} [hp : Fact p.Prime] (P : Sylow p A) :
 ∀ K L : Subgroup P, Nat.card K = p → Nat.card L = p → K = L := by
  intro K L hzsr hzxd
  by_contra hKL_ne
  obtain ⟨E, hzbov, hzxe⟩ :=
    P.isPGroup'.zer
      hzsr hzxd hKL_ne
  exact
    zcg
      (A := P) (U := U) (IsFrobeniusAction.actorSubgroup hFrob (P : Subgroup A))
      E hp.out hzbov hzxe
theorem zhn
 {A U : Type*} [Group A] [Finite A] [Group U] [Finite U] [Nontrivial U]
 [MulDistribMulAction A U]
 (hFrob : IsFrobeniusAction A U) {p : ℕ} [Fact p.Prime]
 (P : Sylow p A) [IsMulCommutative P] :
 IsCyclic P :=
  P.isPGroup'.zkn
    (zhq hFrob P)
theorem zil
 {A U : Type*} [Group A] [Finite A] [IsMulCommutative A]
 [Group U] [Finite U] [Nontrivial U] [MulDistribMulAction A U]
 (hFrob : IsFrobeniusAction A U) :
 IsCyclic A := by
  exact zot (A := A) fun p hp P => by
    have : Fact p.Prime := ⟨hp⟩
    have : IsMulCommutative P := ⟨⟨fun x y => by
      ext
      exact mul_comm (x : A) (y : A)⟩⟩
    exact zhn hFrob P
theorem zfs
 {A N : Type*} [Group A] [Finite A] [IsMulCommutative A]
 [Group N] [Finite N] [Nontrivial N] [MulDistribMulAction A N]
 (hCop : Nat.Coprime (Nat.card A) (Nat.card N)) (hzsa : ¬ IsCyclic A)
 (hproper : ∀ P : Subgroup N,
 (∀ a : A, ∀ n ∈ P, a • n ∈ P) → P ≠ ⊤ →
 P ≤ ze (MulDistribMulAction.toMulAut A N)) :
 ze (MulDistribMulAction.toMulAut A N) = ⊤ := by
  classical
  let φ : A →* MulAut N := MulDistribMulAction.toMulAut A N
  let K : Subgroup N := ze φ
  change K = ⊤
  by_contra hzyq
  have hidx_gt : 1 < K.index := Subgroup.one_lt_index_of_ne_top hzyq
  obtain ⟨p, hp_prime, hp_dvd⟩ :=
    Nat.exists_prime_and_dvd (Nat.ne_of_gt hidx_gt)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hSolvA : Group.IsSolvable A := Group.isSolvable_of_comm fun a b : A => mul_comm a b
  obtain ⟨P, _hP_inv, hP_top⟩ :=
    zdr
      (A := A) (N := N) (K := K) (p := p) hCop (Or.inl hSolvA) hp_dvd
      (by simpa [K, φ] using hproper)
  have hzbik : IsPGroup p N := by
    have hzyr : IsPGroup p (P : Subgroup N) := P.isPGroup'
    rw [hP_top] at hzyr
    exact hzyr.of_equiv Subgroup.topEquiv
  have hzrx : Group.IsSolvable N := by
    have : Group.IsNilpotent N := hzbik.isNilpotent
    exact IsNilpotent.to_isSolvable
  let : Group.IsSolvable N := hzrx
  have hcomm : _root_.commutator N ≤ K :=
    zid (A := A) (N := N) (K := K)
      (by simpa [K, φ] using hproper)
  let : K.Normal := zpg hcomm
  have hK_inv : ∀ a : A, ∀ n ∈ K, a • n ∈ K := by
    simpa [K, φ] using zhb φ
  have hCopAK : Nat.Coprime (Nat.card A) (Nat.card K) :=
    hCop.coprime_dvd_right (Subgroup.card_subgroup_dvd_card K)
  have hfixed : ∀ a : A, a ≠ 1 → actionFixedBy φ a ≤ K := by
    intro a ha
    exact zec (φ := φ) ha
  let : MulDistribMulAction A (N ⧸ K) :=
    IsFrobeniusAction.zdu K hK_inv
  have : Nontrivial (N ⧸ K) := Subgroup.znz hzyq
  have hzbil : IsFrobeniusAction A (N ⧸ K) :=
    zkl (A := A) (N := N) (M := K)
      hK_inv hCopAK hfixed
  exact hzsa (zil hzbil)
universe uA uN
theorem zet
 {A : Type uA} {N : Type uN} [Group A] [Finite A] [IsMulCommutative A]
 [Group N] [Finite N] [Nontrivial N] [MulDistribMulAction A N]
 (hCop : Nat.Coprime (Nat.card A) (Nat.card N)) (hzsa : ¬ IsCyclic A) :
 ze (MulDistribMulAction.toMulAut A N) = ⊤ := by
  classical
  let motive : ℕ → Prop := fun n =>
    ∀ (N : Type uN) [Group N] [Finite N] [Nontrivial N] [MulDistribMulAction A N],
      Nat.card N = n →
      Nat.Coprime (Nat.card A) (Nat.card N) →
      ze (MulDistribMulAction.toMulAut A N) = ⊤
  have hmain : motive (Nat.card N) := by
    refine Nat.strong_induction_on (Nat.card N) ?_
    intro n ih N _ _ _ _ hcard hCopN
    refine zfs
      (A := A) (N := N) hCopN hzsa ?_
    intro M hM hzbim
    by_cases hzwx : Nontrivial M
    · let : Nontrivial M := hzwx
      let : MulDistribMulAction A M :=
        IsFrobeniusAction.zlr M hM
      have hzbao : Nat.card M < Nat.card N := by
        have h_dvd : Nat.card M ∣ Nat.card N := Subgroup.card_subgroup_dvd_card M
        have h_le : Nat.card M ≤ Nat.card N := Nat.le_of_dvd Nat.card_pos h_dvd
        have h_ne : Nat.card M ≠ Nat.card N := fun heq =>
          hzbim (Subgroup.eq_top_of_card_eq M heq)
        exact Nat.lt_of_le_of_ne h_le h_ne
      have hzbfj : Nat.card M < n := by
        simpa [hcard] using hzbao
      have hCopM : Nat.Coprime (Nat.card A) (Nat.card M) :=
        hCopN.coprime_dvd_right (Subgroup.card_subgroup_dvd_card M)
      have hMtop :
          ze (MulDistribMulAction.toMulAut A M) = ⊤ :=
        (ih (Nat.card M) hzbfj) M rfl hCopM
      exact
        zga
          (M := M) (by intro a m; rfl) hMtop
    · have : Subsingleton M := not_nontrivial_iff_subsingleton.mp hzwx
      intro n hn
      have hn_one : n = 1 := by
        have hsub : (⟨n, hn⟩ : M) = 1 := Subsingleton.elim _ _
        exact congrArg Subtype.val hsub
      rw [hn_one]
      exact Subgroup.one_mem _
  exact hmain N rfl hCop
theorem zhm
 {A : Type uA} {N : Type uN} [Group A] [Finite A] [IsMulCommutative A]
 [Group N] [Finite N] [MulDistribMulAction A N]
 (hCop : Nat.Coprime (Nat.card A) (Nat.card N)) (hzsa : ¬ IsCyclic A) :
 ze (MulDistribMulAction.toMulAut A N) = ⊤ := by
  by_cases hzwy : Nontrivial N
  · let : Nontrivial N := hzwy
    exact zet
      hCop hzsa
  · have : Subsingleton N := not_nontrivial_iff_subsingleton.mp hzwy
    rw [eq_top_iff]
    intro n _hn
    have hn_one : n = 1 := Subsingleton.elim n 1
    rw [hn_one]
    exact Subgroup.one_mem _
end
end Od.Isaacs.Ch06
end
section
namespace Od.GroupTheory
theorem zkv {Q : Type*} [Group Q] [Finite Q]
 [Group.IsSolvable Q] (hQ : Nontrivial Q) : ∃ N : Subgroup Q, N.Normal ∧ N.index.Prime := by
  obtain ⟨N, hNmem, hNmax⟩ :=
    Set.exists_max_image {N : Subgroup Q | N.Normal ∧ N < ⊤} (fun N : Subgroup Q => Nat.card ↥N)
      (Set.toFinite _) ⟨⊥, inferInstance, bot_lt_top⟩
  obtain ⟨hNnorm, hNlt⟩ := hNmem
  have := hNnorm
  refine ⟨N, hNnorm, ?_⟩
  have hsurj : Function.Surjective (QuotientGroup.mk' N) := QuotientGroup.mk'_surjective N
  have hntq : Nontrivial (Q ⧸ N) := by
    obtain ⟨x, _, hx⟩ := SetLike.exists_of_lt hNlt
    exact ⟨QuotientGroup.mk x, 1, by rw [Ne, QuotientGroup.eq_one_iff]; exact hx⟩
  have hsimple : IsSimpleGroup (Q ⧸ N) := by
    refine ⟨fun Nbar hNbar => ?_⟩
    set N' : Subgroup Q := Nbar.comap (QuotientGroup.mk' N) with hN'
    have : N'.Normal := hNbar.comap _
    have hNN' : N ≤ N' := by
      intro x hx
      rw [hN', Subgroup.mem_comap,
        show (QuotientGroup.mk' N) x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
      exact one_mem _
    have hmapeq : N'.map (QuotientGroup.mk' N) = Nbar := by
      rw [hN', Subgroup.map_comap_eq_self_of_surjective hsurj]
    rcases lt_or_eq_of_le (le_top : N' ≤ ⊤) with hN'lt | hN'top
    · left
      have hcard : Nat.card ↥N' ≤ Nat.card ↥N := hNmax N' ⟨inferInstance, hN'lt⟩
      have hN'eqN : N = N' := Subgroup.eq_of_le_of_card_ge hNN' hcard
      rw [← hmapeq, ← hN'eqN]
      simp [QuotientGroup.map_mk'_self]
    · right
      rw [← hmapeq, hN'top, Subgroup.map_top_of_surjective _ hsurj]
  have : IsMulCommutative (Q ⧸ N) := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr inferInstance⟩⟩
  rw [Subgroup.index_eq_card]
  exact Group.is_simple_iff_prime_card.mp hsimple
end Od.GroupTheory
end
section
namespace Subgroup
variable {G : Type*} [Group G]
instance instFiniteSubgroupOfFinite [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
end Subgroup
end
section
namespace Od.BG.Ch1.S01
open Od.Isaacs.Ch06
variable {A G : Type*} [Group A] [Group G]
def zbq (φ : A →* MulAut G) : Subgroup G :=
  Subgroup.closure {g | ∃ Y : Subgroup A, (∃ a : A, Y ⊔ Subgroup.zpowers a = ⊤) ∧
    ∀ y ∈ Y, φ y g = g}
theorem zko {φ : A →* MulAut G} {a : A}
 (ha : ∃ b : A, Subgroup.zpowers a ⊔ Subgroup.zpowers b = ⊤) :
 actionFixedBy φ a ≤ zbq φ := by
  intro g hg
  rw [zfg, znh] at hg
  exact Subgroup.subset_closure ⟨Subgroup.zpowers a, ha, fun y hy => hg ⟨y, hy⟩⟩
theorem zku {φ : A →* MulAut G} {Y : Subgroup A}
 (hY : ∃ a : A, Y ⊔ Subgroup.zpowers a = ⊤) {g : G} (hg : ∀ y ∈ Y, φ y g = g) :
 g ∈ zbq φ :=
  Subgroup.subset_closure ⟨Y, hY, hg⟩
theorem zcp [Finite A] [IsMulCommutative A]
 [Finite G] (φ : A →* MulAut G) (hCop : Nat.Coprime (Nat.card A) (Nat.card G))
 (hNC : ¬ IsCyclic A) :
 ze φ = ⊤ := by
  let : MulDistribMulAction A G := MulDistribMulAction.compHom G φ
  have hφ : MulDistribMulAction.toMulAut A G = φ := by ext a g; rfl
  rw [← hφ]
  exact zhm hCop hNC
theorem zez [IsMulCommutative A] (φ : A →* MulAut G) (a : A) :
 Od.Isaacs.Ch03.IsAInvariant φ (actionFixedBy φ a) := by
  rw [Od.Isaacs.Ch03.zn]
  intro b g hg
  rw [zht] at hg ⊢
  calc (φ a) ((φ b) g) = (φ (a * b)) g := by rw [map_mul, MulAut.mul_apply]
    _ = (φ (b * a)) g := by rw [mul_comm' a b]
    _ = (φ b) ((φ a) g) := by rw [map_mul, MulAut.mul_apply]
    _ = (φ b) g := by rw [hg]
theorem zoz [IsMulCommutative A] (φ : A →* MulAut G) (a : A)
 {x : A} (hx : x ∈ Subgroup.zpowers a) :
 (zez φ a).restrict x = 1 := by
  ext g
  change ((zez φ a).restrict x g : G) = (g : G)
  rw [Od.Isaacs.Ch03.IsAInvariant.zbe]
  have hg : (g : G) ∈ actionFixedPoints φ (Subgroup.zpowers a) := by
    rw [← zfg]; exact g.2
  exact (znh.mp hg) ⟨x, hx⟩
noncomputable def quotAction [IsMulCommutative A] (φ : A →* MulAut G) (a : A) :
    (A ⧸ Subgroup.zpowers a) →* MulAut ↥(actionFixedBy φ a) :=
  QuotientGroup.lift (Subgroup.zpowers a) (zez φ a).restrict
    (fun _x hx => zoz φ a hx)
theorem zpm [IsMulCommutative A] (φ : A →* MulAut G) (a : A) (z : A)
 (g : ↥(actionFixedBy φ a)) :
 ((quotAction φ a (QuotientGroup.mk z) g : ↥(actionFixedBy φ a)) : G) = φ z (g : G) := by
  change (((zez φ a).restrict z g : ↥(actionFixedBy φ a)) : G) = _
  exact Od.Isaacs.Ch03.IsAInvariant.zbe _ z g
universe uA uG
theorem ziu
 {A : Type uA} {G : Type uG} [Group A] [Finite A] [IsMulCommutative A]
 [Group G] [Finite G] (φ : A →* MulAut G)
 (hCop : Nat.Coprime (Nat.card A) (Nat.card G)) (hNC : ¬ IsCyclic A) :
 zbq φ = ⊤ := by
  classical
  suffices Key : ∀ n : ℕ, ∀ (A : Type uA) [Group A] [Finite A] [IsMulCommutative A]
      (G : Type uG) [Group G] [Finite G] (φ : A →* MulAut G),
      Nat.card A = n → Nat.Coprime (Nat.card A) (Nat.card G) → ¬ IsCyclic A →
      zbq φ = ⊤ by
    exact Key (Nat.card A) A G φ rfl hCop hNC
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A _ _ _ G _ _ φ hcard hCop hNC
    rw [eq_top_iff]
    calc (⊤ : Subgroup G)
        = ze φ :=
          (zcp φ hCop hNC).symm
      _ ≤ zbq φ := by
          rw [zbp]
          intro a ha
          by_cases hcyc : ∃ b : A, Subgroup.zpowers a ⊔ Subgroup.zpowers b = ⊤
          · exact zko hcyc
          ·
            have ha_bot : Subgroup.zpowers a ≠ ⊥ := by
              intro h; exact ha (by simpa [h] using Subgroup.mem_zpowers a)
            have hcomm_quot : IsMulCommutative (A ⧸ Subgroup.zpowers a) :=
              IsMulCommutative.of_comm (by
                intro x y
                induction x using QuotientGroup.induction_on with | _ x =>
                induction y using QuotientGroup.induction_on with | _ y =>
                rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mul_comm'])
            have hcard_quot : Nat.card (A ⧸ Subgroup.zpowers a) < n := by
              rw [← hcard]; exact Subgroup.zkq ha_bot
            have hzbln : ¬ IsCyclic (A ⧸ Subgroup.zpowers a) := by
              intro hc
              obtain ⟨gbar, hgbar⟩ := hc.exists_generator
              obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.zpowers a) gbar
              apply hcyc
              refine ⟨b, eq_top_iff.mpr (fun x _ => ?_)⟩
              obtain ⟨k, hk⟩ :=
                Subgroup.mem_zpowers_iff.mp (hgbar (QuotientGroup.mk' (Subgroup.zpowers a) x))
              have hmem : x * (b ^ k)⁻¹ ∈ Subgroup.zpowers a := by
                rw [← QuotientGroup.ker_mk' (Subgroup.zpowers a), MonoidHom.mem_ker, map_mul,
                  map_inv, map_zpow, hk, mul_inv_cancel]
              obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hmem
              have hx_eq : x = a ^ m * b ^ k := by rw [hm]; group
              rw [hx_eq]
              exact Subgroup.mul_mem _
                (Subgroup.mem_sup_left (Subgroup.mem_zpowers_iff.mpr ⟨m, rfl⟩))
                (Subgroup.mem_sup_right (Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩))
            have hzux : Nat.Coprime (Nat.card (A ⧸ Subgroup.zpowers a))
                (Nat.card ↥(actionFixedBy φ a)) :=
              (hCop.coprime_dvd_left (Subgroup.card_quotient_dvd_card _)).coprime_dvd_right
                (Subgroup.card_subgroup_dvd_card _)
            have hIH := ih (Nat.card (A ⧸ Subgroup.zpowers a)) hcard_quot
              (A ⧸ Subgroup.zpowers a) ↥(actionFixedBy φ a) (quotAction φ a) rfl hzux hzbln
            have hMmap : actionFixedBy φ a
                = (zbq (quotAction φ a)).map (actionFixedBy φ a).subtype := by
              rw [hIH, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
            rw [hMmap, zbq, MonoidHom.map_closure, Subgroup.closure_le]
            rintro _ ⟨m, ⟨Zbar, ⟨bbar, hbbar⟩, hZfix⟩, rfl⟩
            refine zku
              (Y := Zbar.comap (QuotientGroup.mk' (Subgroup.zpowers a))) ?_ ?_
            ·
              obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.zpowers a) bbar
              refine ⟨c, ?_⟩
              have hmap_eq :
                  (Zbar.comap (QuotientGroup.mk' (Subgroup.zpowers a)) ⊔ Subgroup.zpowers c).map
                    (QuotientGroup.mk' (Subgroup.zpowers a)) = ⊤ := by
                rw [Subgroup.map_sup,
                  Subgroup.map_comap_eq_self_of_surjective
                    (QuotientGroup.mk'_surjective (Subgroup.zpowers a)),
                  MonoidHom.map_zpowers]
                exact hbbar
              have hker_le : Subgroup.zpowers a
                  ≤ Zbar.comap (QuotientGroup.mk' (Subgroup.zpowers a)) ⊔ Subgroup.zpowers c := by
                have hkc : (QuotientGroup.mk' (Subgroup.zpowers a)).ker
                    ≤ Zbar.comap (QuotientGroup.mk' (Subgroup.zpowers a)) :=
                  Subgroup.ker_le_comap _ _
                rw [QuotientGroup.ker_mk'] at hkc
                exact le_sup_of_le_left hkc
              have hcm := Subgroup.comap_map_eq (QuotientGroup.mk' (Subgroup.zpowers a))
                (Zbar.comap (QuotientGroup.mk' (Subgroup.zpowers a)) ⊔ Subgroup.zpowers c)
              rw [hmap_eq, Subgroup.comap_top, QuotientGroup.ker_mk',
                sup_of_le_left hker_le] at hcm
              exact hcm.symm
            ·
              intro y hy
              have hfix := hZfix (QuotientGroup.mk' (Subgroup.zpowers a) y) (Subgroup.mem_comap.mp
                  hy)
              rw [QuotientGroup.mk'_apply] at hfix
              have hcompat := zpm φ a y m
              rw [hfix] at hcompat
              exact hcompat.symm
end Od.BG.Ch1.S01
end
section
namespace Od.BG.Ch1.S06
open Od.Isaacs
open scoped commutatorElement
variable {G : Type*} [Group G]
theorem zoj {K U : Subgroup G} [K.Normal]
 (hKU : K ⊔ U = ⊤) : commutator G ≤ K ⊔ ⁅U, U⁆ := by
  set q := QuotientGroup.mk' K with hq
  have hsurj : Function.Surjective q := QuotientGroup.mk'_surjective K
  have hkerq : q.ker = K := by rw [hq, QuotientGroup.ker_mk']
  have hmapK : K.map q = ⊥ := (Subgroup.map_eq_bot_iff K).mpr hkerq.ge
  have hmapU : U.map q = ⊤ := by
    have h := congrArg (Subgroup.map q) hKU
    rwa [Subgroup.map_sup, hmapK, bot_sup_eq, Subgroup.map_top_of_surjective _ hsurj] at h
  have hmapeq : (commutator G).map q = (K ⊔ ⁅U, U⁆).map q := by
    rw [map_commutator_eq, MonoidHom.range_eq_top_of_surjective _ hsurj, Subgroup.map_sup, hmapK,
      bot_sup_eq, Subgroup.map_commutator, hmapU]
  calc commutator G ≤ Subgroup.comap q ((commutator G).map q) := Subgroup.le_comap_map _ _
    _ = Subgroup.comap q ((K ⊔ ⁅U, U⁆).map q) := by rw [hmapeq]
    _ = K ⊔ ⁅U, U⁆ := Subgroup.comap_map_eq_self (by rw [hkerq]; exact le_sup_left)
end Od.BG.Ch1.S06
end
section
namespace Od.BG.Ch1.S06
open Od.Isaacs
open scoped commutatorElement
variable {G : Type*} [Group G]
section
open scoped Pointwise
variable [Finite G]
omit [Finite G] in
theorem zob [Group.IsSolvable G] {K U H : Subgroup G} [K.Normal]
 (hKU : K ⊔ U = ⊤) (hHU : H ≤ U)
 (hcop : Nat.Coprime (Nat.card H) (Nat.card K)) :
 H ⊓ commutator G = H ⊓ ⁅U, U⁆ := by
  refine le_antisymm (le_inf inf_le_left ?_)
    (inf_le_inf_left H (Subgroup.commutator_mono le_top le_top))
  intro d hd
  rw [Subgroup.mem_inf] at hd
  obtain ⟨hdH, hdC⟩ := hd
  have hdU : d ∈ U := hHU hdH
  have hdKU : d ∈ K ⊔ ⁅U, U⁆ := zoj hKU hdC
  rw [← SetLike.mem_coe, Subgroup.normal_mul] at hdKU
  obtain ⟨k, hkK, b, hbUU, hkb⟩ := hdKU
  have hbU : b ∈ U := Subgroup.commutator_le_self U hbUU
  have hkU : k ∈ U := by
    have hk_eq : k = d * b⁻¹ := by rw [← hkb]; group
    rw [hk_eq]; exact U.mul_mem hdU (U.inv_mem hbU)
  set φ := QuotientGroup.mk' (commutator ↥U) with hφ
  have hbcomm : (⟨b, hbU⟩ : ↥U) ∈ commutator ↥U := by
    rw [← Subgroup.map_subtype_commutator U] at hbUU
    obtain ⟨x, hx, hxb⟩ := hbUU
    have hxeq : x = ⟨b, hbU⟩ := Subtype.ext hxb
    rwa [hxeq] at hx
  have hφb : φ ⟨b, hbU⟩ = 1 := (QuotientGroup.eq_one_iff _).mpr hbcomm
  have hdkb : (⟨d, hdU⟩ : ↥U) = ⟨k, hkU⟩ * ⟨b, hbU⟩ := Subtype.ext hkb.symm
  have hφd : φ ⟨d, hdU⟩ = φ ⟨k, hkU⟩ := by rw [hdkb, map_mul, hφb, mul_one]
  have hord_d : orderOf (φ ⟨d, hdU⟩) ∣ Nat.card H := by
    refine (orderOf_map_dvd φ _).trans ?_
    rw [Subgroup.orderOf_mk]
    exact H.orderOf_dvd_natCard hdH
  have hord_k : orderOf (φ ⟨d, hdU⟩) ∣ Nat.card K := by
    rw [hφd]
    refine (orderOf_map_dvd φ _).trans ?_
    rw [Subgroup.orderOf_mk]
    exact K.orderOf_dvd_natCard hkK
  have hone : orderOf (φ ⟨d, hdU⟩) = 1 :=
    Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hord_d hord_k)
  have hdcomm : (⟨d, hdU⟩ : ↥U) ∈ commutator ↥U :=
    (QuotientGroup.eq_one_iff _).mp (orderOf_eq_one_iff.mp hone)
  rw [← Subgroup.map_subtype_commutator U]
  exact ⟨⟨d, hdU⟩, hdcomm, rfl⟩
theorem zlu {V : Subgroup G}
 (hVsolv : Group.IsSolvable ↥V) {π : Set ℕ} {H₁ H₂ : Subgroup G} (hH₁V : H₁ ≤ V) (hH₂V : H₂ ≤ V)
 (hH₁ : Ch03.IsHallSubgroup π (H₁.subgroupOf V))
 (hH₂ : Ch03.IsHallSubgroup π (H₂.subgroupOf V)) :
 ∃ w ∈ V, MulAut.conj w • H₁ = H₂ := by
  have := hVsolv
  obtain ⟨w, hw⟩ := Ch03.hall_C hH₁ hH₂
  refine ⟨(w : G), w.2, ?_⟩
  have hcomp : V.subtype.comp (MulAut.conj w).toMonoidHom
      = (MulAut.conj (w : G)).toMonoidHom.comp V.subtype := by
    ext x
    simp [MulAut.conj_apply]
  have h := congrArg (Subgroup.map V.subtype) hw
  rw [Subgroup.map_map, hcomp, ← Subgroup.map_map,
    Subgroup.map_subgroupOf_eq_of_le hH₁V, Subgroup.map_subgroupOf_eq_of_le hH₂V] at h
  rw [Subgroup.pointwise_smul_def]
  exact h
end
end Od.BG.Ch1.S06
end
section
namespace Od.BG.Ch2.S07
open Od.GroupTheory
open Od.Isaacs
open Od.Isaacs.Ch06 (actionFixedBy zht ze
  zbp)
open scoped Pointwise
variable {G : Type*} [Group G]
def primesOf (A : Subgroup G) : Set ℕ := {q | q ∈ (Nat.card ↥A).primeFactors}
def kSubgroup (A : Subgroup G) : Subgroup G :=
  opiCoreInG (primesOf A)ᶜ (Subgroup.centralizer (A : Set G))
def ConjTransitiveOn (K : Subgroup G) (S : Set (Subgroup G)) : Prop :=
  ∀ Q₁ ∈ S, ∀ Q₂ ∈ S, ∃ k ∈ K, MulAut.conj k • Q₁ = Q₂
theorem zjw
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
structure Hypothesis71 (A : Subgroup G) : Prop where
  ne_bot : A ≠ ⊥
  proper : A < ⊤
  generated_eq : ∀ X : Subgroup G, A ≤ X → X < ⊤ →
    sSup (hInvariant X A (primesOf A)ᶜ) = opiCoreInG (primesOf A)ᶜ X
def conjAction (A : Subgroup G) : ↥A →* MulAut G :=
  MulAut.conj.comp A.subtype
theorem zbb {A Q : Subgroup G} :
 Ch03.IsAInvariant (conjAction A) Q ↔ A ≤ Subgroup.normalizer Q := by
  constructor
  · intro h a ha
    exact zj (h ⟨a, ha⟩)
  · intro h a
    exact zd (h a.2)
theorem zlj (A : Subgroup G) :
 kSubgroup A ≤ Subgroup.centralizer (A : Set G) :=
  zk _ _
theorem zjb [Finite G] (A : Subgroup G) :
 Subgroup.IsPiSubgroup (primesOf A)ᶜ (kSubgroup A) :=
  zb _ _
theorem zex [Finite G] {A : Subgroup G}
 (hCpi : Subgroup.IsPiSubgroup (primesOf A) (Subgroup.centralizer (A : Set G))) :
 kSubgroup A = ⊥ :=
  zkp hCpi
theorem zfv [Finite G] (hG : IsMinimalSimpleOdd G)
 {A : Subgroup G} (hA : Hypothesis71 A) {c : G}
 (hc : c ∈ Subgroup.centralizer (A : Set G))
 (hc_pi' : Subgroup.IsPiSubgroup (primesOf A)ᶜ (Subgroup.zpowers c)) :
 c ∈ kSubgroup A := by
  classical
  set π' : Set ℕ := (primesOf A)ᶜ
  set C : Subgroup G := Subgroup.centralizer (A : Set G) with hC_def
  set X : Subgroup G := A ⊔ C with hX_def
  have hAX : A ≤ X := le_sup_left
  have hCX : C ≤ X := le_sup_right
  have hzbin : X < ⊤ := by
    have hX_le : X ≤ Subgroup.normalizer A := by
      exact sup_le Subgroup.le_normalizer (Subgroup.centralizer_le_normalizer _)
    rw [lt_top_iff_ne_top]
    intro hX_top
    have hnorm_top : Subgroup.normalizer (A : Set G) = ⊤ := by
      apply le_antisymm le_top
      rw [← hX_top]
      exact hX_le
    have hzbio : A.Normal := Subgroup.normalizer_eq_top_iff.mp hnorm_top
    rcases hG.simple.eq_bot_or_eq_top_of_normal A hzbio with h | h
    · exact hA.ne_bot h
    · exact hA.proper.ne h
  have hzc_mem : Subgroup.zpowers c ∈ hInvariant X A π' := by
    refine ⟨Subgroup.zpowers_le.mpr (hCX hc), ?_, hc_pi'⟩
    intro a ha
    refine Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.2 fun y hy => ?_)
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    have hac : Commute a c := Subgroup.mem_centralizer_iff.mp hc a ha
    exact (hac.zpow_right n).symm.eq
  have hc_O : c ∈ opiCoreInG π' X := by
    rw [← hA.generated_eq X hAX hzbin]
    exact le_sSup hzc_mem (Subgroup.mem_zpowers c)
  set W : Subgroup G := opiCoreInG π' X ⊓ C with hW_def
  have hzbow : W ≤ C := inf_le_right
  have hW_pi' : Subgroup.IsPiSubgroup π' W := by
    intro r hr
    refine zb π' X r ?_
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hr).1,
      dvd_trans (Nat.mem_primeFactors.mp hr).2.1
        (Subgroup.card_dvd_of_le inf_le_left), Nat.card_pos.ne'⟩
  have hzbfk : (W.subgroupOf C).Normal := by
    constructor
    intro n hn g
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    have hgO : (g : G) ∈ Subgroup.normalizer (opiCoreInG π' X) :=
      zh π' X (hCX g.2)
    constructor
    · exact (Subgroup.mem_normalizer_iff.mp hgO _).mp hn.1
    · exact C.mul_mem (C.mul_mem g.2 hn.2) (C.inv_mem g.2)
  have hzbox : W ≤ kSubgroup A :=
    zf hzbow hzbfk hW_pi'
  exact hzbox ⟨hc_O, hc⟩
theorem ziz (φ : MulAut G) (H : Subgroup G) :
 φ • H = H.map (φ : G →* G) := by
  rw [Subgroup.pointwise_smul_def]; rfl
theorem zik {A : Type*} [Group A]
 {φ : A →* MulAut G} {U H : Subgroup G} (hU : Ch03.IsAInvariant φ U)
 (hH : Ch03.IsAInvariant φ H) :
 Ch03.IsAInvariant hU.restrict (H.subgroupOf U) := by
  rw [Ch03.zn]
  intro a h hh
  rw [Subgroup.mem_subgroupOf] at hh ⊢
  rw [Ch03.IsAInvariant.zbe]
  exact hH.smul_mem a hh
theorem zhj {A : Type*} [Group A]
 {φ : A →* MulAut G} {U : Subgroup G} (hU : Ch03.IsAInvariant φ U)
 {L : Subgroup ↥U} (hL : Ch03.IsAInvariant hU.restrict L) :
 Ch03.IsAInvariant φ (L.map U.subtype) := by
  rw [Ch03.zn]
  intro a x hx
  rw [Subgroup.mem_map] at hx ⊢
  obtain ⟨l, hl, rfl⟩ := hx
  exact ⟨(hU.restrict a) l, hL.smul_mem a hl, Ch03.IsAInvariant.zbe hU a l⟩
theorem zfz [Finite G] {q : ℕ} [Fact q.Prime]
 {P Q : Subgroup G} (hP : IsPGroup q ↥P) (hQP : Q < P) :
 Q < P ⊓ Subgroup.normalizer Q := by
  classical
  have : Group.IsNilpotent ↥P := hP.isNilpotent
  have hNC : NormalizerCondition ↥P := Group.normalizerCondition_of_isNilpotent (G := ↥P)
  have hQ_le : Q ≤ P := le_of_lt hQP
  have hsub_lt_top : Q.subgroupOf P < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    rw [Subgroup.subgroupOf_eq_top] at htop
    exact (ne_of_lt hQP) (le_antisymm hQ_le htop)
  have hlt := hNC (Q.subgroupOf P) hsub_lt_top
  obtain ⟨t, ht_norm, ht_not⟩ := SetLike.exists_of_lt hlt
  rw [← Subgroup.subgroupOf_normalizer_eq hQ_le, Subgroup.mem_subgroupOf] at ht_norm
  rw [Subgroup.mem_subgroupOf] at ht_not
  refine lt_of_le_of_ne (le_inf hQ_le Subgroup.le_normalizer) ?_
  intro heq
  apply ht_not
  have hmem : (t : G) ∈ P ⊓ Subgroup.normalizer Q := ⟨t.2, ht_norm⟩
  rw [← heq] at hmem
  exact hmem
theorem zjs [Finite G] (hG : IsMinimalSimpleOdd G)
 {A : Subgroup G} {q : ℕ} [Fact q.Prime] {Q : Subgroup G}
 (hQ : Q ∈ hInvariantStar ⊤ A {q}) : Q < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro hQtop
  have hpi : Subgroup.IsPiSubgroup {q} (⊤ : Subgroup G) :=
    hQtop ▸ zl hQ
  have hpg : IsPGroup q ↥(⊤ : Subgroup G) :=
    Od.Isaacs.Ch04.zdc hpi
  have : Group.IsNilpotent ↥(⊤ : Subgroup G) := hpg.isNilpotent
  exact hG.notSolvable
    (Group.isSolvable_of_surjective (MonoidHom.range_eq_top.mp (Subgroup.range_subtype ⊤)))
theorem commonConstruction [Finite G] (hG : IsMinimalSimpleOdd G)
 {A : Subgroup G} (hA : Hypothesis71 A) {q : ℕ} [Fact q.Prime] (hq : q ∈ (primesOf A)ᶜ)
 {Q₁ Q₂ : Subgroup G} (hQ₁ : Q₁ ∈ hInvariantStar ⊤ A {q})
 (hQ₂ : Q₂ ∈ hInvariantStar ⊤ A {q})
 {H : Subgroup G} (hzrq : H < ⊤) (hAH : A ≤ H) :
 ∃ h ∈ kSubgroup A, ∃ Q₃ ∈ hInvariantStar ⊤ A {q},
 MulAut.conj h • Q₁ ∈ hInvariantStar ⊤ A {q} ∧
 (MulAut.conj h • Q₁) ⊓ H ≤ Q₃ ∧
 Q₂ ⊓ H ≤ Q₃ ∧
 Nat.card ↥((MulAut.conj h • Q₁) ⊓ H) = Nat.card ↥(Q₁ ⊓ H) := by
  classical
  set N : Subgroup G := opiCoreInG (primesOf A)ᶜ H with hN_def
  have hzbdg : N ≤ H := zk _ _
  have hN_lt : N < ⊤ := lt_of_le_of_lt hzbdg hzrq
  have hzrx : Group.IsSolvable ↥N := hG.zca N hN_lt
  have hN_inv : Ch03.IsAInvariant (conjAction A) N := by
    rw [zbb]
    exact le_trans hAH (zh (primesOf A)ᶜ H)
  have hCop : Nat.Coprime (Nat.card ↥A) (Nat.card ↥N) := by
    refine Od.Isaacs.Ch03.Nat.zi
      (π := primesOf A) Nat.card_pos.ne' Nat.card_pos.ne' (fun p hp => hp) (fun p hp => ?_)
    exact zb (primesOf A)ᶜ H p hp
  have hle_N : ∀ Q : Subgroup G, Q ∈ hInvariantStar ⊤ A {q} → H ⊓ Q ≤ N := by
    intro Q hQ
    have hpi_HQ : Subgroup.IsPiSubgroup ((primesOf A)ᶜ) (H ⊓ Q) := by
      refine Subgroup.IsPiSubgroup.mono (Set.singleton_subset_iff.mpr hq) ?_
      intro p hp
      exact (zl hQ) p (Nat.mem_primeFactors.mpr
        ⟨(Nat.mem_primeFactors.mp hp).1, dvd_trans (Nat.mem_primeFactors.mp hp).2.1
          (Subgroup.card_dvd_of_le inf_le_right), Nat.card_pos.ne'⟩)
    have hnorm_HQ : A ≤ Subgroup.normalizer (H ⊓ Q) := by
      intro a ha
      apply zj (Q := H ⊓ Q)
      rw [Subgroup.smul_inf, zd (Subgroup.le_normalizer (hAH ha)),
          zd (zm hQ ha)]
    have hmem : H ⊓ Q ∈ hInvariant H A ((primesOf A)ᶜ) := ⟨inf_le_left, hnorm_HQ, hpi_HQ⟩
    have h1 := le_sSup hmem
    rwa [hA.generated_eq H hAH hzrq] at h1
  have getR : ∀ Q : Subgroup G, Q ∈ hInvariantStar ⊤ A {q} →
      ∃ R : Subgroup ↥N, Ch03.IsHallSubgroup {q} R ∧ Ch03.IsAInvariant hN_inv.restrict R ∧
        (H ⊓ Q).subgroupOf N ≤ R := by
    intro Q hQ
    have hle := hle_N Q hQ
    have hpi_HQ : Subgroup.IsPiSubgroup {q} (H ⊓ Q) := by
      intro p hp
      exact (zl hQ) p (Nat.mem_primeFactors.mpr
        ⟨(Nat.mem_primeFactors.mp hp).1, dvd_trans (Nat.mem_primeFactors.mp hp).2.1
          (Subgroup.card_dvd_of_le inf_le_right), Nat.card_pos.ne'⟩)
    have hpi_sub : Ch03.Subgroup.IsPiGroup {q} ((H ⊓ Q).subgroupOf N) := by
      intro p hp
      apply hpi_HQ p
      rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv] at hp
    have hinv_HQ : Ch03.IsAInvariant (conjAction A) (H ⊓ Q) := by
      rw [zbb]
      intro a ha
      apply zj (Q := H ⊓ Q)
      rw [Subgroup.smul_inf, zd (Subgroup.le_normalizer (hAH ha)),
          zd (zm hQ ha)]
    have hinv_sub : Ch03.IsAInvariant hN_inv.restrict ((H ⊓ Q).subgroupOf N) :=
      zik hN_inv hinv_HQ
    exact Od.BG.Ch1.S01.zfu
      (G := ↥N) (A := ↥A) (φ := hN_inv.restrict) hCop hpi_sub hinv_sub
  obtain ⟨R₁', hzbip, hzblo, hzboy⟩ := getR Q₁ hQ₁
  obtain ⟨R₂', hzys, hzbap, hzboz⟩ := getR Q₂ hQ₂
  obtain ⟨c, hc_fix, hc_conj⟩ := Od.BG.Ch1.S01.znq
    (G := ↥N) (A := ↥A) (φ := hN_inv.restrict) hCop hzbip hzys hzblo hzbap
  have hc_mem_H : (c : G) ∈ H := hzbdg c.2
  have hc_norm_H : (c : G) ∈ Subgroup.normalizer H := Subgroup.le_normalizer hc_mem_H
  have hc_centralizer : (c : G) ∈ Subgroup.centralizer (A : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro a ha
    have hval := congrArg Subtype.val (hc_fix ⟨a, ha⟩)
    rw [Ch03.IsAInvariant.zbe] at hval
    simp only [conjAction, MonoidHom.comp_apply, Subgroup.coe_subtype, MulAut.conj_apply] at hval
    exact mul_inv_eq_iff_eq_mul.mp hval
  have hzc_le_N : Subgroup.zpowers (c : G) ≤ N := Subgroup.zpowers_le.mpr c.2
  have hc_pi' : Subgroup.IsPiSubgroup ((primesOf A)ᶜ) (Subgroup.zpowers (c : G)) := by
    intro p hp
    exact zb (primesOf A)ᶜ H p (Nat.mem_primeFactors.mpr
      ⟨(Nat.mem_primeFactors.mp hp).1, dvd_trans (Nat.mem_primeFactors.mp hp).2.1
        (Subgroup.card_dvd_of_le hzc_le_N), Nat.card_pos.ne'⟩)
  have hc_K : (c : G) ∈ kSubgroup A :=
    zfv hG hA hc_centralizer hc_pi'
  set R₂ : Subgroup G := R₂'.map N.subtype with hzvh
  have hR₂_pi : Subgroup.IsPiSubgroup {q} R₂ := by
    intro p hp
    rw [hzvh] at hp
    rw [← Nat.card_congr (Subgroup.equivMapOfInjective R₂' N.subtype
      N.subtype_injective).toEquiv] at hp
    exact hzys.1 p hp
  have hzblp : A ≤ Subgroup.normalizer R₂ := by
    rw [hzvh]
    exact zbb.mp (zhj hN_inv hzbap)
  obtain ⟨Q₃, hzblq, hzyt⟩ :=
    zdw (H := ⊤) (A := A) (π := {q}) ⟨le_top, hzblp, hR₂_pi⟩
  have hzbfl : H ⊓ Q₁ ≤ R₁'.map N.subtype := by
    have h1 : ((H ⊓ Q₁).subgroupOf N).map N.subtype ≤ R₁'.map N.subtype :=
      Subgroup.map_mono hzboy
    rwa [Subgroup.map_subgroupOf_eq_of_le (hle_N Q₁ hQ₁)] at h1
  have hzbfm : H ⊓ Q₂ ≤ R₂ := by
    have h1 : ((H ⊓ Q₂).subgroupOf N).map N.subtype ≤ R₂'.map N.subtype :=
      Subgroup.map_mono hzboz
    rw [Subgroup.map_subgroupOf_eq_of_le (hle_N Q₂ hQ₂)] at h1
    rw [hzvh]; exact h1
  have heq : (MulAut.conj (c : G) • Q₁) ⊓ H = MulAut.conj (c : G) • (Q₁ ⊓ H) := by
    rw [Subgroup.smul_inf, zd hc_norm_H]
  have htransport : MulAut.conj (c : G) • (R₁'.map N.subtype) = R₂ := by
    rw [hzvh, ← hc_conj, ziz, ziz, Subgroup.map_map,
        Subgroup.map_map]
    congr 1
  refine ⟨(c : G), hc_K, Q₃, hzblq,
    zne hQ₁ hc_centralizer, ?_, ?_, ?_⟩
  ·
    rw [heq]
    calc MulAut.conj (c : G) • (Q₁ ⊓ H)
        = MulAut.conj (c : G) • (H ⊓ Q₁) := by rw [inf_comm]
      _ ≤ MulAut.conj (c : G) • (R₁'.map N.subtype) := by
          rw [Subgroup.pointwise_smul_le_pointwise_smul_iff]; exact hzbfl
      _ = R₂ := htransport
      _ ≤ Q₃ := hzyt
  ·
    rw [inf_comm]; exact le_trans hzbfm hzyt
  ·
    rw [heq]
    exact (Nat.card_congr (Subgroup.equivSMul (MulAut.conj (c : G)) (Q₁ ⊓ H)).toEquiv).symm
theorem inductiveLemma [Finite G] (hG : IsMinimalSimpleOdd G)
 {A : Subgroup G} (hA : Hypothesis71 A) {q : ℕ} [Fact q.Prime] (hq : q ∈ (primesOf A)ᶜ)
 {Q₁ Q₂ : Subgroup G} (hQ₁ : Q₁ ∈ hInvariantStar ⊤ A {q})
 (hQ₂ : Q₂ ∈ hInvariantStar ⊤ A {q})
 (H : Subgroup G) (hzrq : H < ⊤) (hAH : A ≤ H)
 (hHQ₁ : H ⊓ Q₁ ≠ ⊥) (hHQ₂ : H ⊓ Q₂ ≠ ⊥) :
 ∃ k ∈ kSubgroup A, MulAut.conj k • Q₁ = Q₂ := by
  classical
  suffices key : ∀ n : ℕ, ∀ Q₁ Q₂ : Subgroup G, Q₁ ∈ hInvariantStar ⊤ A {q} →
      Q₂ ∈ hInvariantStar ⊤ A {q} → Nat.card G - Nat.card ↥(Q₁ ⊓ Q₂) = n →
      ∀ H : Subgroup G, H < ⊤ → A ≤ H → H ⊓ Q₁ ≠ ⊥ → H ⊓ Q₂ ≠ ⊥ →
      ∃ k ∈ kSubgroup A, MulAut.conj k • Q₁ = Q₂ by
    exact key _ Q₁ Q₂ hQ₁ hQ₂ rfl H hzrq hAH hHQ₁ hHQ₂
  have card_mono : ∀ {S T : Subgroup G}, S ≤ T → Nat.card ↥S ≤ Nat.card ↥T :=
    fun h => Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le h)
  have card_lt : ∀ {S T : Subgroup G}, S < T → Nat.card ↥S < Nat.card ↥T := by
    intro S T hST
    have h2 := Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr hST) (Set.toFinite _)
    rwa [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h2
  have card_inf_le : ∀ S T : Subgroup G, Nat.card ↥(S ⊓ T) ≤ Nat.card G :=
    fun S T => Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card _)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Q₁ Q₂ hQ₁ hQ₂ hmeasure H hzrq hAH hHQ₁ hHQ₂
    have applyIH : ∀ Q₁' Q₂' : Subgroup G, Q₁' ∈ hInvariantStar ⊤ A {q} →
        Q₂' ∈ hInvariantStar ⊤ A {q} →
        Nat.card ↥(Q₁ ⊓ Q₂) < Nat.card ↥(Q₁' ⊓ Q₂') →
        ∀ H' : Subgroup G, H' < ⊤ → A ≤ H' → H' ⊓ Q₁' ≠ ⊥ → H' ⊓ Q₂' ≠ ⊥ →
        ∃ k ∈ kSubgroup A, MulAut.conj k • Q₁' = Q₂' := by
      intro Q₁' Q₂' hQ₁' hQ₂' hgt H' hH'p hAH' hne1 hne2
      have hlt : Nat.card G - Nat.card ↥(Q₁' ⊓ Q₂') < n := by
        have hle := card_inf_le Q₁' Q₂'; omega
      exact ih _ hlt Q₁' Q₂' hQ₁' hQ₂' rfl H' hH'p hAH' hne1 hne2
    obtain ⟨h, hh_K, Q₃, hQ₃, hconjQ₁, hstep1, hstep2, hcard⟩ :=
      commonConstruction hG hA hq hQ₁ hQ₂ hzrq hAH
    have hne_conj : (MulAut.conj h • Q₁) ⊓ H ≠ ⊥ := by
      intro hbot
      have h1 : Q₁ ⊓ H = ⊥ := by
        apply Subgroup.card_eq_one.mp
        rw [← hcard, hbot]; exact Subgroup.card_eq_one.mpr rfl
      exact hHQ₁ (by rw [inf_comm]; exact h1)
    by_cases hQinf : Q₁ ⊓ Q₂ = ⊥
    ·
      have hbig1 : (MulAut.conj h • Q₁) ⊓ Q₃ ≠ ⊥ := by
        intro hb
        have hle : (MulAut.conj h • Q₁) ⊓ H ≤ (MulAut.conj h • Q₁) ⊓ Q₃ :=
          le_inf inf_le_left hstep1
        rw [hb, le_bot_iff] at hle; exact hne_conj hle
      have hHQ₃ : H ⊓ Q₃ ≠ ⊥ := by
        intro hb
        apply hHQ₂
        have h2 : Q₂ ⊓ H ≤ H ⊓ Q₃ := le_inf inf_le_right hstep2
        rw [hb, le_bot_iff] at h2; rw [inf_comm]; exact h2
      have hbig2 : Q₂ ⊓ Q₃ ≠ ⊥ := by
        intro hb
        apply hHQ₂
        have h2 : Q₂ ⊓ H ≤ Q₂ ⊓ Q₃ := le_inf inf_le_left hstep2
        rw [hb, le_bot_iff] at h2; rw [inf_comm]; exact h2
      have hmes1 : Nat.card ↥(Q₁ ⊓ Q₂) < Nat.card ↥((MulAut.conj h • Q₁) ⊓ Q₃) := by
        rw [hQinf, Subgroup.card_eq_one.mpr rfl]
        exact (Subgroup.one_lt_card_iff_ne_bot _).mpr hbig1
      have hmes2 : Nat.card ↥(Q₁ ⊓ Q₂) < Nat.card ↥(Q₃ ⊓ Q₂) := by
        rw [hQinf, Subgroup.card_eq_one.mpr rfl]
        refine (Subgroup.one_lt_card_iff_ne_bot _).mpr ?_
        rw [inf_comm]; exact hbig2
      obtain ⟨f, hf_K, hf_eq⟩ := applyIH (MulAut.conj h • Q₁) Q₃ hconjQ₁ hQ₃ hmes1
        H hzrq hAH (by rw [inf_comm]; exact hne_conj) hHQ₃
      obtain ⟨g, hg_K, hg_eq⟩ := applyIH Q₃ Q₂ hQ₃ hQ₂ hmes2 H hzrq hAH hHQ₃ hHQ₂
      refine ⟨g * f * h, (kSubgroup A).mul_mem ((kSubgroup A).mul_mem hg_K hf_K) hh_K, ?_⟩
      calc MulAut.conj (g * f * h) • Q₁
          = MulAut.conj g • (MulAut.conj f • (MulAut.conj h • Q₁)) := by
            rw [map_mul, map_mul, mul_smul, mul_smul]
        _ = MulAut.conj g • Q₃ := by rw [hf_eq]
        _ = Q₂ := hg_eq
    ·
      have hQ₁_lt : Q₁ < ⊤ := zjs hG hQ₁
      have hzbiq : Q₁ ⊓ Q₂ < ⊤ := lt_of_le_of_lt inf_le_left hQ₁_lt
      have hzwb : A ≤ Subgroup.normalizer ((Q₁ ⊓ Q₂ : Subgroup G) : Set G) := by
        intro a ha
        apply zj (Q := Q₁ ⊓ Q₂)
        rw [Subgroup.smul_inf,
            zd (zm hQ₁ ha),
            zd (zm hQ₂ ha)]
      have hNQ_lt : Subgroup.normalizer ((Q₁ ⊓ Q₂ : Subgroup G) : Set G) < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        have hnorm : (Q₁ ⊓ Q₂).Normal := Subgroup.normalizer_eq_top_iff.mp htop
        rcases hG.simple.eq_bot_or_eq_top_of_normal (Q₁ ⊓ Q₂) hnorm with hh | hh
        · exact hQinf hh
        · exact (ne_of_lt hzbiq) hh
      obtain ⟨h, hh_K, Q₃, hQ₃, hconjQ₁, hstep1, hstep2, hcard⟩ :=
        commonConstruction hG hA hq hQ₁ hQ₂ hNQ_lt hzwb
      set NQ : Subgroup G := Subgroup.normalizer ((Q₁ ⊓ Q₂ : Subgroup G) : Set G) with hzbpa
      have hzbaq : Q₁ ⊓ Q₂ ≤ NQ := Subgroup.le_normalizer
      have hzblr : Q₁ ⊓ Q₂ ≤ Q₁ ⊓ NQ := le_inf inf_le_left hzbaq
      have hzbls : Q₁ ⊓ Q₂ ≤ Q₂ ⊓ NQ := le_inf inf_le_right hzbaq
      have hcard1 : Nat.card ↥(Q₁ ⊓ NQ) ≤ Nat.card ↥((MulAut.conj h • Q₁) ⊓ Q₃) := by
        rw [← hcard]; exact card_mono (le_inf inf_le_left hstep1)
      have hcard2 : Nat.card ↥(Q₂ ⊓ NQ) ≤ Nat.card ↥(Q₂ ⊓ Q₃) :=
        card_mono (le_inf inf_le_left hstep2)
      have hPQ₁ : IsPGroup q ↥Q₁ :=
        Od.Isaacs.Ch04.zdc (zl hQ₁)
      have hPQ₂ : IsPGroup q ↥Q₂ :=
        Od.Isaacs.Ch04.zdc (zl hQ₂)
      by_cases hb1 : Nat.card ↥(Q₁ ⊓ Q₂) < Nat.card ↥((MulAut.conj h • Q₁) ⊓ Q₃) ∧
          Nat.card ↥(Q₁ ⊓ Q₂) < Nat.card ↥(Q₂ ⊓ Q₃)
      ·
        obtain ⟨hb1a, hb1b⟩ := hb1
        have hM₁_ne : Q₁ ⊓ NQ ≠ ⊥ := fun hb => hQinf (le_bot_iff.mp (hb ▸ hzblr))
        have hM₂_ne : Q₂ ⊓ NQ ≠ ⊥ := fun hb => hQinf (le_bot_iff.mp (hb ▸ hzbls))
        have hne_conjNQ : NQ ⊓ (MulAut.conj h • Q₁) ≠ ⊥ := by
          rw [inf_comm]
          intro hb
          apply hM₁_ne
          apply Subgroup.card_eq_one.mp
          rw [← hcard, hb]; exact Subgroup.card_eq_one.mpr rfl
        have hNQ_Q₃ : NQ ⊓ Q₃ ≠ ⊥ := by
          intro hb
          apply hM₂_ne
          have h2 : Q₂ ⊓ NQ ≤ NQ ⊓ Q₃ := le_inf inf_le_right hstep2
          rw [hb, le_bot_iff] at h2; exact h2
        have hNQ_Q₂ : NQ ⊓ Q₂ ≠ ⊥ := fun hb => hM₂_ne (by rw [inf_comm]; exact hb)
        obtain ⟨f, hf_K, hf_eq⟩ := applyIH (MulAut.conj h • Q₁) Q₃ hconjQ₁ hQ₃ hb1a
          NQ hNQ_lt hzwb hne_conjNQ hNQ_Q₃
        obtain ⟨g, hg_K, hg_eq⟩ := applyIH Q₃ Q₂ hQ₃ hQ₂
          (by rw [inf_comm Q₃ Q₂]; exact hb1b) NQ hNQ_lt hzwb hNQ_Q₃ hNQ_Q₂
        refine ⟨g * f * h, (kSubgroup A).mul_mem ((kSubgroup A).mul_mem hg_K hf_K) hh_K, ?_⟩
        calc MulAut.conj (g * f * h) • Q₁
            = MulAut.conj g • (MulAut.conj f • (MulAut.conj h • Q₁)) := by
              rw [map_mul, map_mul, mul_smul, mul_smul]
          _ = MulAut.conj g • Q₃ := by rw [hf_eq]
          _ = Q₂ := hg_eq
      ·
        rw [not_and_or, not_lt, not_lt] at hb1
        have hle12 : Q₁ ≤ Q₂ ∨ Q₂ ≤ Q₁ := by
          rcases hb1 with hb | hb
          · left
            rw [← inf_eq_left]
            by_contra hne
            have hlt : Q₁ ⊓ Q₂ < Q₁ := lt_of_le_of_ne inf_le_left hne
            have hlt2 : Q₁ ⊓ Q₂ < Q₁ ⊓ NQ := zfz hPQ₁ hlt
            have hgt := card_lt hlt2
            have hle' : Nat.card ↥(Q₁ ⊓ NQ) ≤ Nat.card ↥(Q₁ ⊓ Q₂) := le_trans hcard1 hb
            omega
          · right
            rw [← inf_eq_right]
            by_contra hne
            have hlt : Q₁ ⊓ Q₂ < Q₂ := lt_of_le_of_ne inf_le_right hne
            have hlt2 : Q₁ ⊓ Q₂ < Q₂ ⊓ NQ := zfz hPQ₂ hlt
            have hgt := card_lt hlt2
            have hle' : Nat.card ↥(Q₂ ⊓ NQ) ≤ Nat.card ↥(Q₁ ⊓ Q₂) := le_trans hcard2 hb
            omega
        have hQ₁Q₂ : Q₁ = Q₂ := by
          rcases hle12 with hle | hle
          · exact (zgj hQ₁ (zdq hQ₂) hle).symm
          · exact zgj hQ₂ (zdq hQ₁) hle
        exact ⟨1, one_mem _, by rw [hQ₁Q₂, map_one, one_smul]⟩
theorem zmr {B Q : Subgroup G}
 (hQ_inv : Ch03.IsAInvariant (conjAction B) Q) (x : ↥B) :
 actionFixedBy hQ_inv.restrict x
 = (Q ⊓ Subgroup.centralizer ({(x : G)} : Set G)).subgroupOf Q := by
  ext g
  rw [zht, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
  constructor
  · intro h
    refine ⟨g.2, Subgroup.mem_centralizer_iff.mpr (fun y hy => ?_)⟩
    rw [Set.mem_singleton_iff] at hy; subst hy
    have hval : ((hQ_inv.restrict x) g : G) = (g : G) := congrArg Subtype.val h
    rw [Ch03.IsAInvariant.zbe] at hval
    simp only [conjAction, MonoidHom.comp_apply, Subgroup.coe_subtype, MulAut.conj_apply] at hval
    exact mul_inv_eq_iff_eq_mul.mp hval
  · rintro ⟨-, hgC⟩
    apply Subtype.ext
    rw [Ch03.IsAInvariant.zbe]
    simp only [conjAction, MonoidHom.comp_apply, Subgroup.coe_subtype, MulAut.conj_apply]
    rw [Subgroup.mem_centralizer_iff.mp hgC (x : G) (Set.mem_singleton _)]; group
theorem zii [Finite G]
 {B Q : Subgroup G} [IsMulCommutative ↥B] (hBQ : B ≤ Subgroup.normalizer Q)
 (hB_nc : ¬ IsCyclic ↥B) (hCop : Nat.Coprime (Nat.card ↥B) (Nat.card ↥Q)) (hQ : Q ≠ ⊥) :
 ∃ x ∈ B, x ≠ (1 : G) ∧ Q ⊓ Subgroup.centralizer ({x} : Set G) ≠ ⊥ := by
  classical
  have hQ_inv : Ch03.IsAInvariant (conjAction B) Q := zbb.mpr hBQ
  have htop := Od.BG.Ch1.S01.zcp
    hQ_inv.restrict hCop hB_nc
  by_contra hcon
  have hle : ze hQ_inv.restrict ≤ ⊥ := by
    rw [zbp]
    intro x hx_ne
    rw [zmr]
    have hxbot : Q ⊓ Subgroup.centralizer ({(x : G)} : Set G) = ⊥ := by
      by_contra hne
      exact hcon ⟨(x : G), x.2, fun h => hx_ne (Subtype.ext (by rw [h]; rfl)), hne⟩
    rw [hxbot, Subgroup.bot_subgroupOf]
  rw [htop, top_le_iff] at hle
  have : Nontrivial ↥Q := (Subgroup.nontrivial_iff_ne_bot Q).mpr hQ
  exact bot_ne_top hle
theorem zhk [Finite G]
 {B Q : Subgroup G} [IsMulCommutative ↥B] (hBQ : B ≤ Subgroup.normalizer Q)
 (hB_nc : ¬ IsCyclic ↥B) (hCop : Nat.Coprime (Nat.card ↥B) (Nat.card ↥Q)) (hQ : Q ≠ ⊥) :
 ∃ Y : Subgroup G, Y ≤ B ∧ (∃ b ∈ B, Y ⊔ Subgroup.zpowers b = B) ∧
 Q ⊓ Subgroup.centralizer (Y : Set G) ≠ ⊥ := by
  classical
  have hQ_inv : Ch03.IsAInvariant (conjAction B) Q := zbb.mpr hBQ
  have htop := Od.BG.Ch1.S01.ziu
    hQ_inv.restrict hCop hB_nc
  by_contra hcon
  push Not at hcon
  have hle : Od.BG.Ch1.S01.zbq hQ_inv.restrict ≤ ⊥ := by
    rw [Od.BG.Ch1.S01.zbq, Subgroup.closure_le]
    rintro g ⟨Yb, ⟨b, hb⟩, hYfix⟩
    set Y : Subgroup G := Yb.map B.subtype with hYdef
    have hzbpb : ∃ b' ∈ B, Y ⊔ Subgroup.zpowers b' = B := by
      refine ⟨(b : G), b.2, ?_⟩
      have hzp : Subgroup.zpowers (b : G) = (Subgroup.zpowers b).map B.subtype :=
        (MonoidHom.map_zpowers B.subtype b).symm
      rw [hYdef, hzp, ← Subgroup.map_sup, hb, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    have hmemG : (g : G) ∈ Q ⊓ Subgroup.centralizer (Y : Set G) := by
      refine ⟨g.2, Subgroup.mem_centralizer_iff.mpr ?_⟩
      rintro y hy
      rw [hYdef, Subgroup.coe_map, Set.mem_image] at hy
      obtain ⟨yb, hyb, rfl⟩ := hy
      have hval : ((hQ_inv.restrict yb) g : G) = (g : G) := congrArg Subtype.val (hYfix yb hyb)
      rw [Ch03.IsAInvariant.zbe] at hval
      simp only [conjAction, MonoidHom.comp_apply, Subgroup.coe_subtype, MulAut.conj_apply] at hval
      exact mul_inv_eq_iff_eq_mul.mp hval
    rw [hcon Y (Subgroup.map_subtype_le _) hzbpb] at hmemG
    exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp hmemG))
  rw [htop, top_le_iff] at hle
  have : Nontrivial ↥Q := (Subgroup.nontrivial_iff_ne_bot Q).mpr hQ
  exact bot_ne_top hle
private theorem zou {H : Type*} [Group H] [Finite H] {n : ℕ}
 (hn : 0 < n) (h : n ≤ rank H) : ∃ p : ℕ, n ≤ pRank H p := by
  by_contra hcon
  push Not at hcon
  have : rank H ≤ n - 1 := by
    rw [rank_le_iff]; intro p; have := hcon p; omega
  omega
private theorem ziv [Finite G]
 {A : Subgroup G} {n : ℕ} (hn2 : 2 ≤ n) (hm : n ≤ rank ↥(Subgroup.center ↥A)) :
 ∃ (p : ℕ) (B : Subgroup G), B.IsElementaryAbelian p ∧ ¬ IsCyclic ↥B ∧
 n ≤ Nat.log p (Nat.card ↥B) ∧ B ≤ A ∧ B ≤ Subgroup.centralizer (A : Set G) := by
  classical
  set ZA : Subgroup G := (Subgroup.center ↥A).map A.subtype with hZA
  have hrankZA : n ≤ rank ↥ZA :=
    le_trans hm (rank_le_of_injective
      (f := (Subgroup.equivMapOfInjective (Subgroup.center ↥A) A.subtype
        A.subtype_injective).toMonoidHom)
      (Subgroup.equivMapOfInjective (Subgroup.center ↥A) A.subtype A.subtype_injective).injective)
  obtain ⟨p, hp_rank⟩ := zou (by omega) hrankZA
  obtain ⟨B₀, hB₀_ea, hzbpc⟩ :=
    zbr (by omega : 0 < n) hp_rank
  have hp2 : 2 ≤ p := by
    rcases Nat.lt_or_ge p 2 with hlt | hge
    · exfalso
      have h0 : pRank ↥ZA p ≤ 0 := by
        rw [znu]; intro A' _; rw [Nat.log_of_left_le_one (by omega)]
      omega
    · exact hge
  set B : Subgroup G := B₀.map ZA.subtype with hB
  have hB_ea : B.IsElementaryAbelian p := Subgroup.IsElementaryAbelian.map ZA.subtype_injective
      hB₀_ea
  have hlogB : n ≤ Nat.log p (Nat.card ↥B) := by
    rw [hB, Subgroup.card_map_of_injective ZA.subtype_injective]; exact hzbpc
  refine ⟨p, B, hB_ea, ?_, hlogB, le_trans (Subgroup.map_subtype_le _) (Subgroup.map_subtype_le _),
    ?_⟩
  ·
    intro hcyc
    have hexp : Monoid.exponent ↥B = Nat.card ↥B := hcyc.exponent_eq_card
    have hdvd : Monoid.exponent ↥B ∣ p := by
      rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]; exact hB_ea.pow_eq_one
    rw [hexp] at hdvd
    have hcard_le : Nat.card ↥B ≤ p := Nat.le_of_dvd (by omega) hdvd
    have hp_sq : p ^ 2 ≤ Nat.card ↥B :=
      (Nat.le_log_iff_pow_le (by omega) Nat.card_pos.ne').mp (le_trans hn2 hlogB)
    rw [pow_two] at hp_sq; nlinarith
  · refine le_trans (Subgroup.map_subtype_le _) ?_
    rintro _ ⟨c, hc, rfl⟩
    rw [Subgroup.mem_centralizer_iff]
    intro a ha
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hc ⟨a, ha⟩)
private theorem zpb [Finite G] {p : ℕ} (hp2 : 2 ≤ p) {B Y : Subgroup G}
 (hB_ea : B.IsElementaryAbelian p) (hlog : 3 ≤ Nat.log p (Nat.card ↥B))
 (hYB : Y ≤ B) {b : G} (hb : b ∈ B) (hsup : Y ⊔ Subgroup.zpowers b = B) :
 ¬ IsCyclic ↥Y := by
  classical
  have : IsMulCommutative ↥B := IsMulCommutative.of_comm hB_ea.1
  set Y' : Subgroup ↥B := Y.subgroupOf B with hY'
  set K : Subgroup ↥B := (Subgroup.zpowers b).subgroupOf B with hK
  have : Y'.Normal := Subgroup.normal_of_isMulCommutative _
  have hzple : Subgroup.zpowers b ≤ B := Subgroup.zpowers_le.mpr hb
  have hsup' : Y' ⊔ K = ⊤ := by
    apply Subgroup.map_injective B.subtype_injective
    rw [Subgroup.map_sup, hY', hK, Subgroup.map_subgroupOf_eq_of_le hYB,
      Subgroup.map_subgroupOf_eq_of_le hzple, hsup, ← MonoidHom.range_eq_map,
          Subgroup.range_subtype]
  have hKle : Nat.card ↥K ≤ p := by
    rw [hK, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzple).toEquiv, Nat.card_zpowers]
    refine Nat.le_of_dvd (by omega : 0 < p) (orderOf_dvd_of_pow_eq_one ?_)
    have hbp := congrArg Subtype.val (hB_ea.2 (⟨b, hb⟩ : ↥B)); simpa using hbp
  have hKmap : K.map (QuotientGroup.mk' Y') = ⊤ := by
    have h1 : (Y' ⊔ K).map (QuotientGroup.mk' Y') = ⊤ := by
      rw [hsup', Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective Y')]
    rwa [Subgroup.map_sup,
      (Subgroup.map_eq_bot_iff Y').mpr (le_of_eq (QuotientGroup.ker_mk' Y').symm),
      bot_sup_eq] at h1
  have hquot_le : Nat.card (↥B ⧸ Y') ≤ Nat.card ↥K :=
    Nat.card_le_card_of_surjective ((QuotientGroup.mk' Y').comp K.subtype) (by
      intro x
      obtain ⟨k, hk, hkx⟩ := hKmap ▸ Subgroup.mem_top x
      exact ⟨⟨k, hk⟩, hkx⟩)
  have hcardB : Nat.card ↥B ≤ Nat.card ↥K * Nat.card ↥Y := by
    have hzbpd : Nat.card ↥Y' = Nat.card ↥Y :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hYB).toEquiv
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup Y', hzbpd]
    exact Nat.mul_le_mul_right _ hquot_le
  intro hcyc
  have hY_ea : Y.IsElementaryAbelian p := by
    refine ⟨fun x y => Subtype.ext ?_, fun x => Subtype.ext ?_⟩
    · change (x : G) * (y : G) = (y : G) * (x : G)
      exact congrArg (Subtype.val : ↥B → G) (hB_ea.1 ⟨(x : G), hYB x.2⟩ ⟨(y : G), hYB y.2⟩)
    · change (x : G) ^ p = 1
      exact congrArg (Subtype.val : ↥B → G) (hB_ea.2 (⟨(x : G), hYB x.2⟩ : ↥B))
  have hYle : Nat.card ↥Y ≤ p := by
    have hdvd : Monoid.exponent ↥Y ∣ p := by
      rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]; exact hY_ea.2
    rw [← hcyc.exponent_eq_card]; exact Nat.le_of_dvd (by omega : 0 < p) hdvd
  have hp3 : p ^ 3 ≤ Nat.card ↥B :=
    (Nat.le_log_iff_pow_le (by omega : 1 < p) Nat.card_pos.ne').mp hlog
  have h1 : Nat.card ↥B ≤ p ^ 2 := by
    rw [pow_two]; exact le_trans hcardB (Nat.mul_le_mul hKle hYle)
  have h2 : p ^ 2 < p ^ 3 :=
    Nat.pow_lt_pow_right (by omega : 1 < p) (by norm_num)
  omega
theorem zof [Finite G] (hG : IsMinimalSimpleOdd G) {x : G}
 (hx : x ≠ (1 : G)) : Subgroup.centralizer ({x} : Set G) < ⊤ := by
  have hZbot : Subgroup.center G = ⊥ := by
    rcases hG.simple.eq_bot_or_eq_top_of_normal (Subgroup.center G) inferInstance with h | h
    · exact h
    · exact absurd (Group.isSolvable_of_comm fun a b =>
        (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top a) b).symm) hG.notSolvable
  rw [lt_top_iff_ne_top]
  intro htop
  refine hx (Subgroup.mem_bot.mp (hZbot ▸ ?_))
  rw [Subgroup.mem_center_iff]
  intro g
  exact (Subgroup.mem_centralizer_iff.mp (htop ▸ Subgroup.mem_top g) x (Set.mem_singleton x)).symm
theorem zhw [Finite G] (hG : IsMinimalSimpleOdd G)
 {A : Subgroup G} (hA : Hypothesis71 A) {q : ℕ} [Fact q.Prime] (hq : q ∈ (primesOf A)ᶜ)
 (hm : 3 ≤ rank ↥(Subgroup.center ↥A)) :
 ConjTransitiveOn (kSubgroup A) (hInvariantStar ⊤ A {q}) := by
  classical
  have hCop : ∀ {S Q : Subgroup G}, S ≤ A → Q ∈ hInvariantStar ⊤ A {q} →
      Nat.Coprime (Nat.card ↥S) (Nat.card ↥Q) := by
    intro S Q hSA hQ
    refine Od.Isaacs.Ch03.Nat.zi
      (π := primesOf A) Nat.card_pos.ne' Nat.card_pos.ne' (fun r hr => ?_) (fun r hr => ?_)
    · exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hr).1,
        dvd_trans (Nat.mem_primeFactors.mp hr).2.1 (Subgroup.card_dvd_of_le hSA), Nat.card_pos.ne'⟩
    · rw [Set.mem_singleton_iff.mp (zl hQ r hr)]; exact hq
  have hA_Cz : ∀ z : G, z ∈ Subgroup.centralizer (A : Set G) →
      A ≤ Subgroup.centralizer ({z} : Set G) := by
    intro z hz a ha
    rw [Subgroup.mem_centralizer_iff]
    rintro y hy; rw [Set.mem_singleton_iff] at hy; subst hy
    exact (Subgroup.mem_centralizer_iff.mp hz a ha).symm
  obtain ⟨p, B, hB_ea, hB_nc, hB_log, hBA, hzbpe⟩ :=
    ziv (n := 3) (by norm_num) hm
  have hp2 : 2 ≤ p := by
    by_contra h; push Not at h
    rw [Nat.log_of_left_le_one (by omega)] at hB_log; omega
  intro Q₁ hQ₁ Q₂ hQ₂
  by_cases hQ₁bot : Q₁ = ⊥
  · refine ⟨1, one_mem _, ?_⟩
    rw [map_one, one_smul]
    exact (hQ₁.2 Q₂ (zdq hQ₂) (by rw [hQ₁bot]; exact bot_le)).symm
  · have hQ₂bot : Q₂ ≠ ⊥ := fun h =>
      hQ₁bot ((hQ₂.2 Q₁ (zdq hQ₁) (by rw [h]; exact bot_le)).trans h)
    have : IsMulCommutative ↥B := IsMulCommutative.of_comm hB_ea.1
    obtain ⟨Y, hYB, ⟨b, hbB, hsup⟩, hYQ₁⟩ :=
      zhk
        (le_trans hBA (zm hQ₁)) hB_nc (hCop hBA hQ₁) hQ₁bot
    have hY_nc : ¬ IsCyclic ↥Y := zpb hp2 hB_ea hB_log hYB hbB hsup
    have : IsMulCommutative ↥Y :=
      IsMulCommutative.of_comm fun x y => Subtype.ext (by
        change (x : G) * (y : G) = (y : G) * (x : G)
        exact congrArg (Subtype.val : ↥B → G) (hB_ea.1 ⟨(x : G), hYB x.2⟩ ⟨(y : G), hYB y.2⟩))
    have hYA : Y ≤ A := le_trans hYB hBA
    obtain ⟨z, hzY, hz_ne, hzQ₂⟩ :=
      zii
        (le_trans hYA (zm hQ₂)) hY_nc (hCop hYA hQ₂) hQ₂bot
    have hHQ₁ : Subgroup.centralizer ({z} : Set G) ⊓ Q₁ ≠ ⊥ := by
      rw [inf_comm]
      refine fun h => hYQ₁ (le_bot_iff.mp ?_)
      rw [← h]
      exact le_inf inf_le_left (le_trans inf_le_right
        (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hzY)))
    obtain ⟨k, hk_K, hk_eq⟩ := inductiveLemma hG hA hq hQ₁ hQ₂
      (Subgroup.centralizer ({z} : Set G)) (zof hG hz_ne)
      (hA_Cz z (le_trans hYB hzbpe hzY)) hHQ₁ (by rw [inf_comm]; exact hzQ₂)
    exact ⟨k, hk_K, hk_eq⟩
theorem zfq [Finite G]
 (hG : IsMinimalSimpleOdd G) {A : Subgroup G} (hA : Hypothesis71 A)
 {q : ℕ} [Fact q.Prime] (hq : q ∈ (primesOf A)ᶜ)
 (hm : 3 ≤ rank ↥(Subgroup.center ↥A)) (hKbot : kSubgroup A = ⊥)
 {Q₁ Q₂ : Subgroup G} (hQ₁ : Q₁ ∈ hInvariantStar ⊤ A {q})
 (hQ₂ : Q₂ ∈ hInvariantStar ⊤ A {q}) :
 Q₁ = Q₂ :=
  zjw hKbot
    (zhw hG hA hq hm) hQ₁ hQ₂
theorem zej [Finite G]
 (hG : IsMinimalSimpleOdd G) {A : Subgroup G} (hA : Hypothesis71 A)
 {q : ℕ} [Fact q.Prime] (hq : q ∈ (primesOf A)ᶜ)
 (hm : 3 ≤ rank ↥(Subgroup.center ↥A))
 (hCpi : Subgroup.IsPiSubgroup (primesOf A) (Subgroup.centralizer (A : Set G)))
 {Q₁ Q₂ : Subgroup G} (hQ₁ : Q₁ ∈ hInvariantStar ⊤ A {q})
 (hQ₂ : Q₂ ∈ hInvariantStar ⊤ A {q}) :
 Q₁ = Q₂ :=
  zfq hG hA hq hm
    (zex hCpi) hQ₁ hQ₂
end Od.BG.Ch2.S07
end
section
namespace Od.BG.Ch2.S07
open Od.GroupTheory
open Od.Isaacs
open Od.Isaacs.Ch06 (actionFixedBy zht ze
  zbp)
open scoped Pointwise
variable {G : Type*} [Group G]
private theorem zlx {Q : Type*} [Group Q] {A' : Subgroup Q}
 (hA' : A'.IsSubnormal) (hlt : A' < ⊤) :
 ∃ B : Subgroup Q, A' ≤ B ∧ B < ⊤ ∧ B.Normal := by
  revert hlt
  induction hA' with
  | top => intro hlt; exact absurd rfl hlt.ne
  | step H K hle hSubn hN ih =>
    intro hlt
    rcases eq_or_lt_of_le (le_top : K ≤ ⊤) with hKtop | hKlt
    · refine ⟨H, le_refl _, hlt, ?_⟩
      subst hKtop
      exact Subgroup.normalizer_eq_top_iff.mp
        (top_le_iff.mp ((Subgroup.normal_subgroupOf_iff_le_normalizer le_top).mp hN))
    · obtain ⟨B, hKB, hBlt, hBnorm⟩ := ih hKlt
      exact ⟨B, hle.trans hKB, hBlt, hBnorm⟩
private theorem zra [Finite G] (hG : IsMinimalSimpleOdd G) {A P : Subgroup G}
 (hAP : A ≤ P) (hAlt : A < P) (hPlt : P < ⊤) (hAsub : (A.subgroupOf P).IsSubnormal) :
 ∃ B : Subgroup G, A ≤ B ∧ B < P ∧ (B.subgroupOf P).Normal ∧ (B.subgroupOf P).index.Prime := by
  have : Group.IsSolvable ↥P := hG.zca P hPlt
  have hA'lt : A.subgroupOf P < ⊤ := by
    rw [lt_top_iff_ne_top, Ne, Subgroup.subgroupOf_eq_top]
    exact fun h => hAlt.not_ge h
  obtain ⟨Bbar, hABbar, hzbpf, hzbir⟩ := zlx hAsub hA'lt
  have := hzbir
  have hnt : Nontrivial (↥P ⧸ Bbar) := by
    obtain ⟨x, _, hx⟩ := SetLike.exists_of_lt hzbpf
    exact ⟨QuotientGroup.mk x, 1, by rw [Ne, QuotientGroup.eq_one_iff]; exact hx⟩
  obtain ⟨Nbar, hzbis, hzwz⟩ :=
    Od.GroupTheory.zkv hnt
  set C : Subgroup ↥P := Nbar.comap (QuotientGroup.mk' Bbar) with hC
  have : C.Normal := hzbis.comap _
  have hBbarC : Bbar ≤ C := by
    intro x hx
    rw [hC, Subgroup.mem_comap,
      show (QuotientGroup.mk' Bbar) x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
    exact one_mem _
  have hzxx : C.index = Nbar.index :=
    Nbar.index_comap_of_surjective (QuotientGroup.mk'_surjective Bbar)
  have hCeq : (C.map P.subtype).subgroupOf P = C :=
    Subgroup.comap_map_eq_self_of_injective P.subtype_injective C
  refine ⟨C.map P.subtype, ?_, ?_, ?_, ?_⟩
  · have hAC : A.subgroupOf P ≤ C := hABbar.trans hBbarC
    have hA_eq : (A.subgroupOf P).map P.subtype = A := by
      rw [Subgroup.subgroupOf_map_subtype]; exact inf_eq_left.mpr hAP
    rw [← hA_eq]; exact Subgroup.map_mono hAC
  · refine lt_of_le_of_ne (Subgroup.map_subtype_le _) ?_
    intro hBP
    have : C = ⊤ := by rw [← hCeq, hBP, Subgroup.subgroupOf_self]
    rw [this, Subgroup.index_top] at hzxx
    exact hzwz.ne_one hzxx.symm
  · rw [hCeq]; infer_instance
  · rw [hCeq, hzxx]; exact hzwz
private theorem zjl [Finite G] (hG : IsMinimalSimpleOdd G)
 {A : Subgroup G} (hA : Hypothesis71 A) {P : Subgroup G} (hAP : A ≤ P) :
 Subgroup.centralizer (P : Set G) ⊓ kSubgroup A =
 opiCoreInG (primesOf A)ᶜ (Subgroup.centralizer (P : Set G)) := by
  set π' : Set ℕ := (primesOf A)ᶜ
  set CP : Subgroup G := Subgroup.centralizer (P : Set G) with hCP
  have hCPCA : CP ≤ Subgroup.centralizer (A : Set G) := by
    intro x hx
    rw [Subgroup.mem_centralizer_iff] at hx ⊢
    exact fun y hy => hx y (hAP hy)
  have hCPnK : CP ≤ Subgroup.normalizer (kSubgroup A) :=
    hCPCA.trans (zh _ _)
  apply le_antisymm
  · refine zf inf_le_left ?_ ?_
    · rw [Subgroup.normal_subgroupOf_iff_le_normalizer inf_le_left]
      intro x hx
      rw [Subgroup.mem_normalizer_iff]
      intro h
      have h1 := Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer hx) h
      have h2 := Subgroup.mem_normalizer_iff.mp (hCPnK hx) h
      constructor
      · rintro ⟨ha, hb⟩; exact ⟨h1.mp ha, h2.mp hb⟩
      · rintro ⟨ha, hb⟩; exact ⟨h1.mpr ha, h2.mpr hb⟩
    · intro r hr
      have hdvd : Nat.card ↥(CP ⊓ kSubgroup A) ∣ Nat.card ↥(kSubgroup A) :=
        Subgroup.card_dvd_of_le inf_le_right
      refine zjb A r ?_
      rw [Nat.mem_primeFactors] at hr ⊢
      exact ⟨hr.1, hr.2.1.trans hdvd, Nat.card_pos.ne'⟩
  · refine le_inf (zk _ _) ?_
    intro c hc
    refine zfv hG hA (hCPCA (zk _ _ hc)) ?_
    have hzle : Subgroup.zpowers c ≤ opiCoreInG π' CP := Subgroup.zpowers_le.mpr hc
    intro r hr
    refine zb π' CP r ?_
    have hdvd : Nat.card ↥(Subgroup.zpowers c) ∣ Nat.card ↥(opiCoreInG π' CP) :=
      Subgroup.card_dvd_of_le hzle
    rw [Nat.mem_primeFactors] at hr ⊢
    exact ⟨hr.1, hr.2.1.trans hdvd, Nat.card_pos.ne'⟩
private theorem zmv [Finite G] {A B P : Subgroup G}
 (hAB : A ≤ B) (hBP : B ≤ P) (hP : Subgroup.IsPiSubgroup (primesOf A) P) :
 primesOf B = primesOf A := by
  have hzblt : Nat.card ↥A ∣ Nat.card ↥B := Subgroup.card_dvd_of_le hAB
  have hzblu : Nat.card ↥B ∣ Nat.card ↥P := Subgroup.card_dvd_of_le hBP
  ext r
  constructor
  · intro hr
    have hrB : r ∈ (Nat.card ↥B).primeFactors := hr
    rw [Nat.mem_primeFactors] at hrB
    exact hP r (Nat.mem_primeFactors.mpr ⟨hrB.1, hrB.2.1.trans hzblu, Nat.card_pos.ne'⟩)
  · intro hr
    have hrA : r ∈ (Nat.card ↥A).primeFactors := hr
    rw [Nat.mem_primeFactors] at hrA
    exact Nat.mem_primeFactors.mpr ⟨hrA.1, hrA.2.1.trans hzblt, Nat.card_pos.ne'⟩
private theorem zqu [Finite G] {A B : Subgroup G} (hA : Hypothesis71 A)
 (hAB : A ≤ B) (hprimes : primesOf B = primesOf A) (hBne : B ≠ ⊥) (hBlt : B < ⊤) :
 Hypothesis71 B := by
  refine ⟨hBne, hBlt, ?_⟩
  intro X hBX hXlt
  rw [hprimes]
  have hAX : A ≤ X := hAB.trans hBX
  have hA_eq := hA.generated_eq X hAX hXlt
  refine le_antisymm ?_ ?_
  · rw [← hA_eq]
    refine sSup_le_sSup ?_
    intro Y hY
    exact ⟨hY.1, hAB.trans hY.2.1, hY.2.2⟩
  · exact le_sSup ⟨zk _ _, hBX.trans (zh _ _),
      zb _ _⟩
private theorem zpk [Finite G] {q : ℕ} [Fact q.Prime] {Q Q₁ : Subgroup G}
 (hQ₁ : IsPGroup q ↥Q₁) (hQQ₁ : Q ≤ Q₁) (hself : Q₁ ⊓ Subgroup.normalizer Q ≤ Q) :
 Q = Q₁ := by
  rcases eq_or_lt_of_le hQQ₁ with h | h
  · exact h
  · have hlt := zfz hQ₁ h
    have heq : Q₁ ⊓ Subgroup.normalizer Q = Q :=
      le_antisymm hself (le_inf hQQ₁ Subgroup.le_normalizer)
    rw [heq] at hlt
    exact absurd hlt (lt_irrefl Q)
private theorem znv [Finite G] {π : Set ℕ} {Q : Subgroup G}
 (hQpi : Subgroup.IsPiSubgroup π Q) :
 Q ≤ opiCoreInG π (Subgroup.normalizer Q) :=
  zf Subgroup.le_normalizer
    Subgroup.normal_in_normalizer hQpi
private theorem znp [Finite G] (π : Set ℕ) (φ : MulAut G) (H : Subgroup G) :
 φ • opiCoreInG π H = opiCoreInG π (φ • H) := by
  have hHmap : H.map (φ : G →* G) = φ • H := (ziz φ H).symm
  let e : ↥H ≃* ↥(φ • H) :=
    (Subgroup.equivMapOfInjective H (φ : G →* G) φ.injective).trans
      (MulEquiv.subgroupCongr hHmap)
  have hcomp : (φ • H).subtype.comp (e : ↥H →* ↥(φ • H)) = (φ : G →* G).comp H.subtype := by
    ext x; rfl
  calc φ • opiCoreInG π H
      = (opiCoreInG π H).map (φ : G →* G) := ziz φ _
    _ = ((Ch03.oPiCore π ↥H).map H.subtype).map (φ : G →* G) := rfl
    _ = (Ch03.oPiCore π ↥H).map ((φ : G →* G).comp H.subtype) := by rw [Subgroup.map_map]
    _ = (Ch03.oPiCore π ↥H).map ((φ • H).subtype.comp (e : ↥H →* ↥(φ • H))) := by rw [hcomp]
    _ = ((Ch03.oPiCore π ↥H).map (e : ↥H →* ↥(φ • H))).map (φ • H).subtype := by
        rw [← Subgroup.map_map]
    _ = (Ch03.oPiCore π ↥(φ • H)).map (φ • H).subtype := by
        rw [Ch03.oPiCore.zll]
    _ = opiCoreInG π (φ • H) := rfl
private theorem zlk {A : Subgroup G} {x : G}
 (hAeq : MulAut.conj x • A = A) :
 MulAut.conj x • Subgroup.centralizer (A : Set G) = Subgroup.centralizer (A : Set G) := by
  ext y
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_centralizer_iff,
    Subgroup.mem_centralizer_iff]
  have hAeq' : MulAut.conj x⁻¹ • A = A := by
    conv_lhs => rw [← hAeq]
    rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  have hconj : ((MulAut.conj x)⁻¹ • y) = x⁻¹ * y * x := by
    rw [← map_inv]
    simp only [MulAut.smul_def, MulAut.conj_apply, inv_inv]
  constructor
  · intro hy a ha
    have haxA : x⁻¹ * a * x ∈ A := by
      have hmem : MulAut.conj x⁻¹ a ∈ MulAut.conj x⁻¹ • A :=
        Subgroup.smul_mem_pointwise_smul_iff.mpr ha
      rw [hAeq'] at hmem
      simpa only [MulAut.conj_apply, inv_inv] using hmem
    have hc := hy (x⁻¹ * a * x) haxA
    rw [hconj] at hc
    have hkey : x⁻¹ * (a * y) * x = x⁻¹ * (y * a) * x := by
      calc x⁻¹ * (a * y) * x = (x⁻¹ * a * x) * (x⁻¹ * y * x) := by group
        _ = (x⁻¹ * y * x) * (x⁻¹ * a * x) := hc
        _ = x⁻¹ * (y * a) * x := by group
    exact mul_left_cancel (mul_right_cancel hkey)
  · intro hy a ha
    rw [hconj]
    have haxA : x * a * x⁻¹ ∈ A := by
      have hmem : MulAut.conj x a ∈ MulAut.conj x • A :=
        Subgroup.smul_mem_pointwise_smul_iff.mpr ha
      rw [hAeq] at hmem
      simpa only [MulAut.conj_apply] using hmem
    have hc := hy (x * a * x⁻¹) haxA
    calc a * (x⁻¹ * y * x) = x⁻¹ * ((x * a * x⁻¹) * y) * x := by group
      _ = x⁻¹ * (y * (x * a * x⁻¹)) * x := by rw [hc]
      _ = x⁻¹ * y * x * a := by group
private theorem zmw [Finite G] {A : Subgroup G} {x : G}
 (hx : x ∈ Subgroup.normalizer A) :
 MulAut.conj x • kSubgroup A = kSubgroup A := by
  rw [kSubgroup, znp,
    zlk (zd hx)]
private theorem zmy [Finite G] {π : Set ℕ} {P : Subgroup G} {x : G}
 (hx : x ∈ Subgroup.normalizer (P : Set G)) :
 MulAut.conj x • opiCoreInG π (Subgroup.centralizer (P : Set G))
 = opiCoreInG π (Subgroup.centralizer (P : Set G)) := by
  rw [znp,
    zlk (zd hx)]
private theorem zcv {S Q : Subgroup G} {g : G}
 (hS : S ≤ Subgroup.normalizer Q) :
 MulAut.conj g • S ≤ Subgroup.normalizer (MulAut.conj g • Q) := by
  intro y hy
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hy
  have hyN : (MulAut.conj g)⁻¹ • y ∈ Subgroup.normalizer Q := hS hy
  apply zj
  have hcval : ((MulAut.conj g)⁻¹ • y) = g⁻¹ * y * g := by
    rw [← map_inv, MulAut.smul_def, MulAut.conj_apply]; group
  have hyeq : MulAut.conj y • (MulAut.conj g • Q)
      = MulAut.conj g • (MulAut.conj ((MulAut.conj g)⁻¹ • y) • Q) := by
    rw [hcval, smul_smul, smul_smul, ← map_mul, ← map_mul]
    congr 2
    group
  rw [hyeq, zd hyN]
private theorem zpi (g : G) (Q : Subgroup G) :
 MulAut.conj g • Subgroup.normalizer (Q : Set G)
 = Subgroup.normalizer ((MulAut.conj g • Q : Subgroup G) : Set G) := by
  refine le_antisymm (zcv (le_refl _)) ?_
  have hback := zcv
    (S := Subgroup.normalizer ((MulAut.conj g • Q : Subgroup G) : Set G))
    (Q := MulAut.conj g • Q) (g := g⁻¹) (le_refl _)
  have hQ' : MulAut.conj g⁻¹ • (MulAut.conj g • Q) = Q := by
    rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  rw [hQ'] at hback
  intro y hy
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
  have hmem : MulAut.conj g⁻¹ • y
      ∈ MulAut.conj g⁻¹ • Subgroup.normalizer ((MulAut.conj g • Q : Subgroup G) : Set G) :=
    Subgroup.smul_mem_pointwise_smul_iff.mpr hy
  exact hback hmem
private theorem zji [Finite G] {A P : Subgroup G}
 (hPnA : P ≤ Subgroup.normalizer A) (hPK : P ⊓ kSubgroup A = ⊥)
 {c : G} (hcK : c ∈ kSubgroup A) (hcN : c ∈ Subgroup.normalizer P) :
 c ∈ Subgroup.centralizer (P : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  intro x hx
  have hxcx : x * c * x⁻¹ ∈ kSubgroup A := by
    have h := zmw (hPnA hx)
    have hmem : MulAut.conj x c ∈ MulAut.conj x • kSubgroup A :=
      Subgroup.smul_mem_pointwise_smul_iff.mpr hcK
    rw [h] at hmem
    simpa only [MulAut.conj_apply] using hmem
  have hcomm_K : x * c * x⁻¹ * c⁻¹ ∈ kSubgroup A :=
    (kSubgroup A).mul_mem hxcx ((kSubgroup A).inv_mem hcK)
  have hcomm_P : x * c * x⁻¹ * c⁻¹ ∈ P := by
    have hcxc : c * x⁻¹ * c⁻¹ ∈ P :=
      (Subgroup.mem_normalizer_iff.mp hcN x⁻¹).mp (P.inv_mem hx)
    have : x * c * x⁻¹ * c⁻¹ = x * (c * x⁻¹ * c⁻¹) := by group
    rw [this]; exact P.mul_mem hx hcxc
  have hcomm_one : x * c * x⁻¹ * c⁻¹ = 1 := by
    have : x * c * x⁻¹ * c⁻¹ ∈ P ⊓ kSubgroup A := Subgroup.mem_inf.mpr ⟨hcomm_P, hcomm_K⟩
    rw [hPK, Subgroup.mem_bot] at this
    exact this
  have : x * c = c * x := by
    have h2 : x * c * x⁻¹ = c := mul_inv_eq_one.mp hcomm_one
    calc x * c = (x * c * x⁻¹) * x := by group
      _ = c * x := by rw [h2]
  exact this
private theorem zgn {A : Subgroup G} {π : Set ℕ}
 {Q : Subgroup G} (hQ : Q ∈ hInvariant ⊤ A π) {g : G} (hgA : MulAut.conj g • A = A) :
 MulAut.conj g • Q ∈ hInvariant ⊤ A π := by
  obtain ⟨-, hQnorm, hQpi⟩ := hQ
  have hgA' : MulAut.conj g⁻¹ • A = A := by
    conv_lhs => rw [← hgA]
    rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  refine ⟨le_top, ?_, ?_⟩
  · intro a ha
    apply zj
    have ha' : g⁻¹ * a * g ∈ A := by
      have hmem : MulAut.conj g⁻¹ a ∈ MulAut.conj g⁻¹ • A :=
        Subgroup.smul_mem_pointwise_smul_iff.mpr ha
      rw [hgA'] at hmem
      simpa only [MulAut.conj_apply, inv_inv] using hmem
    calc MulAut.conj a • MulAut.conj g • Q
        = MulAut.conj (a * g) • Q := by rw [smul_smul, ← map_mul]
      _ = MulAut.conj (g * (g⁻¹ * a * g)) • Q := by group
      _ = MulAut.conj g • MulAut.conj (g⁻¹ * a * g) • Q := by rw [smul_smul, ← map_mul]
      _ = MulAut.conj g • Q := by
          rw [zd (hQnorm ha')]
  · have hcard : Nat.card ↥(MulAut.conj g • Q) = Nat.card ↥Q :=
      (Nat.card_congr (Subgroup.equivSMul (MulAut.conj g) Q).toEquiv).symm
    intro r hr
    rw [hcard] at hr
    exact hQpi r hr
private theorem zcm {A : Subgroup G} {π : Set ℕ}
 {Q : Subgroup G} (hQ : Q ∈ hInvariantStar ⊤ A π) {g : G} (hgA : MulAut.conj g • A = A) :
 MulAut.conj g • Q ∈ hInvariantStar ⊤ A π := by
  obtain ⟨hQmem, hQmax⟩ := hQ
  have hgA' : MulAut.conj g⁻¹ • A = A := by
    conv_lhs => rw [← hgA]
    rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  refine ⟨zgn hQmem hgA, ?_⟩
  intro Q' hQ' hle
  have h1 : MulAut.conj g⁻¹ • Q' ∈ hInvariant ⊤ A π :=
    zgn hQ' hgA'
  have h2 : Q ≤ MulAut.conj g⁻¹ • Q' := by
    calc Q = MulAut.conj g⁻¹ • MulAut.conj g • Q := by
          rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
      _ ≤ MulAut.conj g⁻¹ • Q' := by
          rw [Subgroup.pointwise_smul_le_pointwise_smul_iff]; exact hle
  have h3 : MulAut.conj g⁻¹ • Q' = Q := hQmax _ h1 h2
  calc Q' = MulAut.conj g • MulAut.conj g⁻¹ • Q' := by
        rw [smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
    _ = MulAut.conj g • Q := by rw [h3]
private theorem tp_c_main [Finite G] (hG : IsMinimalSimpleOdd G) {A : Subgroup G}
 (hA : Hypothesis71 A) {q : ℕ} [Fact q.Prime] (hq : q ∈ (primesOf A)ᶜ)
 {P : Subgroup G} (hAP : A ≤ P) (hP_pi : Subgroup.IsPiSubgroup (primesOf A) P)
 {Q : Subgroup G} (hQ : Q ∈ hInvariantStar ⊤ P {q}) (hQne : Q ≠ ⊥) :
 Q ∈ hInvariantStar ⊤ A {q} := by
  classical
  set π' : Set ℕ := (primesOf A)ᶜ with hπ'
  have hPnQ : P ≤ Subgroup.normalizer Q := zm hQ
  have hQpi : Subgroup.IsPiSubgroup {q} Q := zl hQ
  have hQpi' : Subgroup.IsPiSubgroup π' Q := hQpi.mono (Set.singleton_subset_iff.mpr hq)
  have hAnQ : A ≤ Subgroup.normalizer Q := hAP.trans hPnQ
  obtain ⟨Q₁, hztq, hQQ₁⟩ :=
    zdw (H := ⊤) (A := A) (π := {q}) ⟨le_top, hAnQ, hQpi⟩
  suffices hQeqQ₁ : Q = Q₁ by rw [hQeqQ₁]; exact hztq
  have hQlt : Q < ⊤ := zjs hG hQ
  have hNQ_lt : Subgroup.normalizer (Q : Set G) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have : Q.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases hG.simple.eq_bot_or_eq_top_of_normal Q inferInstance with h | h
    · exact hQne h
    · exact (ne_of_lt hQlt) h
  set NQ : Subgroup G := Subgroup.normalizer Q with hNQ
  set M : Subgroup G := opiCoreInG π' NQ with hMdef
  have hM_le : M ≤ NQ := zk _ _
  have hM_lt : M < ⊤ := lt_of_le_of_lt hM_le hNQ_lt
  have hzbda : Group.IsSolvable ↥M := hG.zca M hM_lt
  have hPnM : P ≤ Subgroup.normalizer M := hPnQ.trans (zh π' NQ)
  have hM_inv : Ch03.IsAInvariant (conjAction P) M := zbb.mpr hPnM
  have hCop : Nat.Coprime (Nat.card ↥P) (Nat.card ↥M) := by
    refine Od.Isaacs.Ch03.Nat.zi
      (π := primesOf A) Nat.card_pos.ne' Nat.card_pos.ne' (fun p hp => hP_pi p hp) (fun p hp => ?_)
    exact zb π' NQ p hp
  have hQM : Q ≤ M := znv hQpi'
  have hQ_inv : Ch03.IsAInvariant (conjAction P) Q := zbb.mpr hPnQ
  have hQM_pi : Ch03.Subgroup.IsPiGroup {q} (Q.subgroupOf M) := by
    intro p hp
    exact hQpi p (by rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQM).toEquiv] at hp)
  have hzbpg : Ch03.IsAInvariant hM_inv.restrict (Q.subgroupOf M) :=
    zik hM_inv hQ_inv
  obtain ⟨R, hzbdh, hR_inv, hR_ge⟩ :=
    Od.BG.Ch1.S01.zfu
      (G := ↥M) (A := ↥P) (φ := hM_inv.restrict) hCop hQM_pi hzbpg
  set R₂ : Subgroup G := R.map M.subtype with hR₂def
  have hR₂_pi : Subgroup.IsPiSubgroup {q} R₂ := by
    intro p hp
    rw [hR₂def, ← Nat.card_congr (Subgroup.equivMapOfInjective R M.subtype
      M.subtype_injective).toEquiv] at hp
    exact hzbdh.1 p hp
  have hzbph : P ≤ Subgroup.normalizer R₂ :=
    zbb.mp (zhj hM_inv hR_inv)
  have hQR₂ : Q ≤ R₂ := by
    rw [hR₂def]
    calc Q = (Q.subgroupOf M).map M.subtype := (Subgroup.map_subgroupOf_eq_of_le hQM).symm
      _ ≤ R.map M.subtype := Subgroup.map_mono hR_ge
  have hQeqR₂ : R₂ = Q := zgj hQ ⟨le_top, hzbph, hR₂_pi⟩ hQR₂
  have hnorm : A ≤ Subgroup.normalizer (Q₁ ⊓ NQ) := by
    intro a ha
    apply zj (Q := Q₁ ⊓ NQ)
    rw [Subgroup.smul_inf,
      zd (zm hztq ha),
      zd ((hAnQ.trans Subgroup.le_normalizer) ha)]
  have hzbit : Subgroup.IsPiSubgroup π' (Q₁ ⊓ NQ) := by
    intro p hp
    have hpq : p = q := Set.mem_singleton_iff.mp ((zl hztq) p
      (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
        (Nat.mem_primeFactors.mp hp).2.1.trans (Subgroup.card_dvd_of_le inf_le_left),
        Nat.card_pos.ne'⟩))
    rw [hpq]; exact hq
  have hzyu : Q₁ ⊓ NQ ≤ M := by
    have h1 := le_sSup (s := hInvariant NQ A π') (a := Q₁ ⊓ NQ)
      ⟨inf_le_right, hnorm, hzbit⟩
    rwa [hA.generated_eq NQ hAnQ hNQ_lt] at h1
  have h1 : Ch03.Subgroup.IsPiGroup {q} ((Q₁ ⊓ NQ).subgroupOf M) := by
    intro p hp
    have hp' : p ∈ (Nat.card ↥(Q₁ ⊓ NQ)).primeFactors := by
      rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzyu).toEquiv] at hp
    exact (zl hztq) p (Nat.mem_primeFactors.mpr
      ⟨(Nat.mem_primeFactors.mp hp').1, (Nat.mem_primeFactors.mp hp').2.1.trans
        (Subgroup.card_dvd_of_le inf_le_left), Nat.card_pos.ne'⟩)
  have hcard_dvd : Nat.card ↥(Q₁ ⊓ NQ) ∣ Nat.card ↥R := by
    have hd := hzbdh.znf h1
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzyu).toEquiv] at hd
  have hcardR_eq : Nat.card ↥R = Nat.card ↥Q := by
    rw [← hQeqR₂, hR₂def,
      Nat.card_congr (Subgroup.equivMapOfInjective R M.subtype M.subtype_injective).toEquiv]
  have hle1 : Nat.card ↥(Q₁ ⊓ NQ) ≤ Nat.card ↥Q := by
    rw [← hcardR_eq]; exact Nat.le_of_dvd Nat.card_pos hcard_dvd
  have hzbiu : Q ≤ Q₁ ⊓ NQ := le_inf hQQ₁ Subgroup.le_normalizer
  have heq : Q = Q₁ ⊓ NQ := Subgroup.eq_of_le_of_card_ge hzbiu hle1
  exact zpk
    (zbj (zl hztq)) hQQ₁
    (le_of_eq heq.symm)
private theorem zqc [Finite G] {A P : Subgroup G} {q : ℕ} [Fact q.Prime]
 {p : ℕ} [Fact p.Prime] (hPnA : ∀ x ∈ P, MulAut.conj x • A = A) {g : G} (hgP : g ∈ P)
 (hgpA : g ^ p ∈ A) (hsup : A ⊔ Subgroup.zpowers g = P)
 (hpdvd : ¬ p ∣ Nat.card ↥(hInvariantStar ⊤ A {q})) :
 ∃ Q ∈ hInvariantStar ⊤ A {q}, P ≤ Subgroup.normalizer Q := by
  classical
  set S : Set (Subgroup G) := hInvariantStar ⊤ A {q} with hS_def
  let smulFn : ↥P → ↥S → ↥S := fun x Q => ⟨MulAut.conj (x : G) • (Q : Subgroup G),
      zcm Q.2 (hPnA (x : G) x.2)⟩
  let act : MulAction ↥P ↥S :=
    { smul := smulFn
      one_smul := fun Q => by
        apply Subtype.ext
        change MulAut.conj ((1 : ↥P) : G) • (Q : Subgroup G) = (Q : Subgroup G)
        rw [Subgroup.coe_one, map_one, one_smul]
      mul_smul := fun x y Q => by
        apply Subtype.ext
        change MulAut.conj (((x * y : ↥P)) : G) • (Q : Subgroup G)
          = MulAut.conj ((x : G)) • MulAut.conj ((y : G)) • (Q : Subgroup G)
        rw [Subgroup.coe_mul, map_mul, mul_smul] }
  have hsmul_coe : ∀ (x : ↥P) (Q : ↥S),
      ((x • Q : ↥S) : Subgroup G) = MulAut.conj (x : G) • (Q : Subgroup G) := fun _ _ => rfl
  set σ : Equiv.Perm ↥S := MulAction.toPermHom ↥P ↥S ⟨g, hgP⟩ with hσ_def
  have hσp : σ ^ p = 1 := by
    rw [hσ_def, ← map_pow]
    apply Equiv.ext
    intro Q
    rw [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.one_apply]
    apply Subtype.ext
    rw [hsmul_coe, Subgroup.coe_pow]
    change MulAut.conj (g ^ p) • (Q : Subgroup G) = (Q : Subgroup G)
    exact zd
      ((zm Q.2) hgpA)
  have hzbpi : IsPGroup p ↥(Subgroup.zpowers σ) := by
    rcases (Nat.dvd_prime (Fact.out (p := p.Prime))).mp
      (orderOf_dvd_of_pow_eq_one hσp) with h | h
    · exact IsPGroup.of_card (n := 0) (by rw [Nat.card_zpowers, h, pow_zero])
    · exact IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, h, pow_one])
  have hmod := hzbpi.card_modEq_card_fixedPoints (α := ↥S)
  have hcard_ne : Nat.card (MulAction.fixedPoints ↥(Subgroup.zpowers σ) ↥S) ≠ 0 := by
    intro hzero
    apply hpdvd
    have hSeq : Nat.card ↥S = Nat.card ↥(hInvariantStar ⊤ A {q}) := by rw [hS_def]
    rw [hzero] at hmod
    rw [← hSeq]
    exact (Nat.modEq_zero_iff_dvd).mp hmod
  have hne : Nonempty (MulAction.fixedPoints ↥(Subgroup.zpowers σ) ↥S) :=
    (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hcard_ne)).1
  obtain ⟨Q, hQfix⟩ := hne.some
  have hσQ : (⟨σ, Subgroup.mem_zpowers σ⟩ : ↥(Subgroup.zpowers σ)) • Q = Q :=
    hQfix ⟨σ, Subgroup.mem_zpowers σ⟩
  have hσval : σ Q = Q := by
    rw [MulAction.subgroup_smul_def, Equiv.Perm.smul_def] at hσQ
    exact hσQ
  have h1 : (⟨g, hgP⟩ : ↥P) • Q = Q := by
    have hstep : (⟨g, hgP⟩ : ↥P) • Q = σ Q := by
      rw [hσ_def, MulAction.toPermHom_apply, MulAction.toPerm_apply]
    rw [hstep, hσval]
  have hgN : MulAut.conj g • (Q : Subgroup G) = (Q : Subgroup G) := by
    have h2 := congrArg (Subtype.val : ↥S → Subgroup G) h1
    rwa [hsmul_coe] at h2
  refine ⟨(Q : Subgroup G), Q.2, ?_⟩
  rw [← hsup, sup_le_iff]
  refine ⟨zm Q.2, ?_⟩
  rw [Subgroup.zpowers_le]
  exact zj hgN
private theorem zly [Finite G] {A P : Subgroup G} {q : ℕ}
 [Fact q.Prime] [hzwc : (A.subgroupOf P).Normal] (hAP : A ≤ P) {p : ℕ} (hp : p.Prime)
 (hindex : (A.subgroupOf P).index = p)
 (hpdvd : ¬ p ∣ Nat.card ↥(hInvariantStar ⊤ A {q})) :
 ∃ Q ∈ hInvariantStar ⊤ A {q}, P ≤ Subgroup.normalizer Q := by
  have : Fact p.Prime := ⟨hp⟩
  set Bbar : Subgroup ↥P := A.subgroupOf P with hBbar
  have hcardQ : Nat.card (↥P ⧸ Bbar) = p := by rw [← Subgroup.index_eq_card]; exact hindex
  have hcyc : IsCyclic (↥P ⧸ Bbar) := isCyclic_of_prime_card hcardQ
  obtain ⟨gbar, hgbar⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  obtain ⟨g', rfl⟩ := QuotientGroup.mk'_surjective Bbar gbar
  set g : G := (g' : G) with hg_def
  have hgP : g ∈ P := g'.2
  have hgpA : g ^ p ∈ A := by
    have hpow : (QuotientGroup.mk' Bbar g') ^ p = 1 := by
      rw [← hcardQ]; exact pow_card_eq_one'
    rw [← map_pow] at hpow
    have hmem : (g' ^ p) ∈ Bbar := (QuotientGroup.eq_one_iff _).mp hpow
    rw [hBbar, Subgroup.mem_subgroupOf] at hmem
    have hcoe : ((g' ^ p : ↥P) : G) = g ^ p := by rw [Subgroup.coe_pow]
    rwa [hcoe] at hmem
  have hsup : A ⊔ Subgroup.zpowers g = P := by
    have htop : Bbar ⊔ Subgroup.zpowers g' = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : QuotientGroup.mk' Bbar x ∈ Subgroup.zpowers (QuotientGroup.mk' Bbar g') := by
        rw [hgbar]; exact Subgroup.mem_top _
      rw [Subgroup.mem_zpowers_iff] at hx
      obtain ⟨n, hn⟩ := hx
      rw [← map_zpow] at hn
      have hmemB : x * (g' ^ n)⁻¹ ∈ Bbar := by
        rw [← QuotientGroup.eq_one_iff]
        rw [show ((x * (g' ^ n)⁻¹ : ↥P) : ↥P ⧸ Bbar) = QuotientGroup.mk' Bbar (x * (g' ^ n)⁻¹) from
          rfl, map_mul, map_inv, hn, mul_inv_cancel]
      have hx_eq : x = (x * (g' ^ n)⁻¹) * g' ^ n := by group
      rw [hx_eq]
      exact (Bbar ⊔ Subgroup.zpowers g').mul_mem (Subgroup.mem_sup_left hmemB)
        (Subgroup.mem_sup_right (Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩))
    apply le_antisymm
    · exact sup_le hAP ((Subgroup.zpowers_le).mpr hgP)
    · intro x hxP
      have hximg : (⟨x, hxP⟩ : ↥P) ∈ Bbar ⊔ Subgroup.zpowers g' := htop ▸ Subgroup.mem_top _
      rw [← SetLike.mem_coe, Subgroup.normal_mul, Set.mem_mul] at hximg
      obtain ⟨a, ha, z, hz, haz⟩ := hximg
      rw [SetLike.mem_coe, hBbar, Subgroup.mem_subgroupOf] at ha
      have hzG : (z : G) ∈ Subgroup.zpowers g := by
        rw [SetLike.mem_coe, Subgroup.mem_zpowers_iff] at hz
        obtain ⟨n, hn⟩ := hz
        have hzval : (z : G) = g ^ n := by rw [← hn, hg_def, Subgroup.coe_zpow]
        rw [hzval]
        exact Subgroup.mem_zpowers_iff.mpr ⟨n, rfl⟩
      have hxval : x = (a : G) * (z : G) := by
        have hc := congrArg (Subtype.val : ↥P → G) haz
        rw [Subgroup.coe_mul] at hc
        exact hc.symm
      rw [hxval]
      exact (A ⊔ Subgroup.zpowers g).mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hzG)
  have hPnA : ∀ x ∈ P, MulAut.conj x • A = A := fun x hx =>
    zd (Subgroup.le_normalizer_of_normal_subgroupOf hAP hx)
  exact zqc hPnA hgP hgpA hsup hpdvd
private theorem tp_b [Finite G] (hG : IsMinimalSimpleOdd G) {A : Subgroup G}
 (hA : Hypothesis71 A) {q : ℕ} [Fact q.Prime] (_hq : q ∈ (primesOf A)ᶜ)
 {P : Subgroup G} (hAP : A ≤ P) [hzwc : (A.subgroupOf P).Normal]
 (hP_pi : Subgroup.IsPiSubgroup (primesOf A) P) (_hPlt : P < ⊤)
 (htrans : ConjTransitiveOn (kSubgroup A) (hInvariantStar ⊤ A {q}))
 (hc_sub : hInvariantStar ⊤ P {q} ⊆ hInvariantStar ⊤ A {q}) :
 ConjTransitiveOn (opiCoreInG (primesOf A)ᶜ (Subgroup.centralizer (P : Set G)))
 (hInvariantStar ⊤ P {q}) := by
  classical
  set K : Subgroup G := kSubgroup A with hK_def
  have hPnA : P ≤ Subgroup.normalizer (A : Set G) := Subgroup.le_normalizer_of_normal_subgroupOf hAP
  have hKnA : K ≤ Subgroup.normalizer (A : Set G) :=
    (zlj A).trans (Subgroup.centralizer_le_normalizer _)
  have hK_pi' : Subgroup.IsPiSubgroup (primesOf A)ᶜ K := zjb A
  have hAne : A ≠ ⊥ := hA.ne_bot
  have hNA_lt : Subgroup.normalizer (A : Set G) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have : A.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases hG.simple.eq_bot_or_eq_top_of_normal A inferInstance with h | h
    · exact hAne h
    · exact (ne_of_lt hA.proper) h
  have hzyv : K ⊔ P < ⊤ := lt_of_le_of_lt (sup_le hKnA hPnA) hNA_lt
  have hzbqr : Group.IsSolvable ↥(K ⊔ P) := hG.zca _ hzyv
  have hPnK : P ≤ Subgroup.normalizer (K : Set G) :=
    fun x hx => zj (zmw (hPnA hx))
  have hzva : K ⊔ P ≤ Subgroup.normalizer (K : Set G) := sup_le Subgroup.le_normalizer hPnK
  have hKnorm : (K.subgroupOf (K ⊔ P)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer le_sup_left).mpr hzva
  have hCopPK : Nat.Coprime (Nat.card ↥P) (Nat.card ↥K) :=
    Od.Isaacs.Ch03.Nat.zi
      (π := primesOf A) Nat.card_pos.ne' Nat.card_pos.ne'
      (fun p hp => hP_pi p hp) (fun p hp => hK_pi' p hp)
  have hzbdi : P ⊓ K = ⊥ := by
    have h1 : Nat.card ↥(P ⊓ K) ∣ Nat.card ↥P := Subgroup.card_dvd_of_le inf_le_left
    have h2 : Nat.card ↥(P ⊓ K) ∣ Nat.card ↥K := Subgroup.card_dvd_of_le inf_le_right
    have : Nat.card ↥(P ⊓ K) = 1 :=
      Nat.dvd_one.mp (hCopPK.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
    exact Subgroup.card_eq_one.mp this
  have hpartA : opiCoreInG (primesOf A)ᶜ (Subgroup.centralizer (P : Set G))
      = Subgroup.centralizer (P : Set G) ⊓ K := (zjl hG hA hAP).symm
  rw [hpartA]
  intro Q₁ hQ₁ Q₂ hQ₂
  obtain ⟨k, hkK, hkeq⟩ := htrans Q₁ (hc_sub hQ₁) Q₂ (hc_sub hQ₂)
  have hPnQ₁ : P ≤ Subgroup.normalizer Q₁ := zm hQ₁
  have hPnQ₂ : P ≤ Subgroup.normalizer Q₂ := zm hQ₂
  have hP'nQ₂ : MulAut.conj k • P ≤ Subgroup.normalizer Q₂ := by
    rw [← hkeq]; exact zcv hPnQ₁
  set P' : Subgroup G := MulAut.conj k • P with hzxy
  set NQ₂ : Subgroup G := Subgroup.normalizer Q₂ with hzblv
  set V : Subgroup G := (K ⊔ P) ⊓ NQ₂ with hV_def
  set K' : Subgroup G := K ⊓ NQ₂ with hzbpj
  have hzbar : P' ≤ K ⊔ P := by
    rw [hzxy]
    intro y hy
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hy
    have hkmem : k ∈ K ⊔ P := Subgroup.mem_sup_left hkK
    have h := (K ⊔ P).mul_mem ((K ⊔ P).mul_mem hkmem (Subgroup.mem_sup_right hy)) (inv_mem hkmem)
    have heq : k * ((MulAut.conj k)⁻¹ • y) * k⁻¹ = y := by
      rw [← map_inv, MulAut.smul_def, MulAut.conj_apply]; group
    rwa [heq] at h
  have hzsu : P ≤ V := le_inf le_sup_right hPnQ₂
  have hzbas : P' ≤ V := le_inf hzbar hP'nQ₂
  have hzug : K' ≤ V := le_inf (le_trans inf_le_left le_sup_left) inf_le_right
  have hV_lt : V < ⊤ := lt_of_le_of_lt (le_trans inf_le_left (le_refl _)) hzyv
  have hzbpk : Group.IsSolvable ↥V := hG.zca V hV_lt
  have hzbpl : (↑(K ⊔ P) : Set G) = (K : Set G) * (P : Set G) :=
    Subgroup.coe_mul_of_right_le_normalizer_left K P hPnK
  have hV_eq : K' ⊔ P = V := by
    refine le_antisymm (sup_le hzug hzsu) ?_
    intro v hv
    rw [hV_def, Subgroup.mem_inf] at hv
    obtain ⟨hvKP, hvNQ₂⟩ := hv
    rw [← SetLike.mem_coe, hzbpl, Set.mem_mul] at hvKP
    obtain ⟨κ, hκK, s, hsP, hvκs⟩ := hvKP
    have hsNQ₂ : s ∈ NQ₂ := hPnQ₂ hsP
    have hκNQ₂ : κ ∈ NQ₂ := by
      have : κ = v * s⁻¹ := by rw [← hvκs]; group
      rw [this]; exact NQ₂.mul_mem hvNQ₂ (NQ₂.inv_mem hsNQ₂)
    have hκK' : κ ∈ K' := Subgroup.mem_inf.mpr ⟨hκK, hκNQ₂⟩
    rw [← hvκs]
    exact (K' ⊔ P).mul_mem (Subgroup.mem_sup_left hκK') (Subgroup.mem_sup_right hsP)
  have hzblw : K' ⊓ P = ⊥ := by
    rw [eq_bot_iff]
    refine le_trans (inf_le_inf_right P (inf_le_left : K' ≤ K)) ?_
    rw [inf_comm]; exact le_of_eq hzbdi
  have hVnK' : V ≤ Subgroup.normalizer (K' : Set G) := by
    intro v hv
    apply zj
    have hvNK : MulAut.conj v • K = K := by
      have : v ∈ K ⊔ P := (le_trans inf_le_left (le_refl (K ⊔ P))) hv
      exact zd (hzva this)
    have hvNQ₂ : v ∈ NQ₂ := (le_trans inf_le_right (le_refl NQ₂)) hv
    have hvNNQ₂ : MulAut.conj v • NQ₂ = NQ₂ := by
      have hvQ₂ : MulAut.conj v • Q₂ = Q₂ := zd hvNQ₂
      rw [hzblv, zpi, hvQ₂]
    rw [hzbpj, Subgroup.smul_inf, hvNK, hvNNQ₂]
  have hzwt : (K'.subgroupOf V).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hzug).mpr hVnK'
  have hdisj : Disjoint (K'.subgroupOf V) (P.subgroupOf V) := by
    rw [disjoint_iff]
    rw [show K'.subgroupOf V ⊓ P.subgroupOf V = (K' ⊓ P).subgroupOf V from
      (Subgroup.comap_inf K' P V.subtype).symm, hzblw, Subgroup.bot_subgroupOf]
  have hsup_top : K'.subgroupOf V ⊔ P.subgroupOf V = ⊤ := by
    rw [← Subgroup.subgroupOf_sup hzug hzsu, hV_eq, Subgroup.subgroupOf_self]
  have hcompl : Subgroup.IsComplement' (K'.subgroupOf V) (P.subgroupOf V) := by
    refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj ?_
    have hmul := Subgroup.normal_mul (K'.subgroupOf V) (P.subgroupOf V)
    rw [hsup_top] at hmul
    rw [← hmul]; rfl
  have hVcard : Nat.card ↥K' * Nat.card ↥P = Nat.card ↥V := by
    have h := hcompl.card_mul_card
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzug).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzsu).toEquiv] at h
  have hzbpm : Subgroup.IsPiSubgroup (primesOf A)ᶜ K' := fun p hp =>
    hK_pi' p (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,
      (Nat.mem_primeFactors.mp hp).2.1.trans (Subgroup.card_dvd_of_le inf_le_left),
      Nat.card_pos.ne'⟩)
  have mkHall : ∀ R : Subgroup G, R ≤ V → Nat.card ↥R = Nat.card ↥P →
      Ch03.IsHallSubgroup (primesOf A) (R.subgroupOf V) := by
    intro R hRV hRcard
    constructor
    · intro p hp
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRV).toEquiv, hRcard] at hp
      exact hP_pi p hp
    · intro p hp
      have hidx : (R.subgroupOf V).index = Nat.card ↥K' := by
        have hlag := Subgroup.card_mul_index (R.subgroupOf V)
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRV).toEquiv, hRcard, ← hVcard,
          mul_comm (Nat.card ↥K')] at hlag
        exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hlag
      rw [hidx] at hp
      exact hzbpm p hp
  have hzbpn : Ch03.IsHallSubgroup (primesOf A) (P.subgroupOf V) := mkHall P hzsu rfl
  have hzblx : Ch03.IsHallSubgroup (primesOf A) (P'.subgroupOf V) :=
    mkHall P' hzbas (by
      rw [hzxy, Nat.card_congr (Subgroup.equivSMul (MulAut.conj k) P).toEquiv])
  obtain ⟨w, hwV, hwconj⟩ :=
    Od.BG.Ch1.S06.zlu hzbpk hzbas hzsu hzblx
      hzbpn
  have hPnK' : P ≤ Subgroup.normalizer (K' : Set G) := hzsu.trans hVnK'
  have hw_mem : w ∈ (P : Set G) * (K' : Set G) := by
    have hVcoe : (V : Set G) = (P : Set G) * (K' : Set G) := by
      rw [← hV_eq, sup_comm]
      exact Subgroup.coe_mul_of_left_le_normalizer_right P K' hPnK'
    rw [← SetLike.mem_coe, hVcoe] at hwV
    exact hwV
  obtain ⟨s, hsP, κ, hκK', hwsκ⟩ := hw_mem
  simp only at hwsκ
  have hs : MulAut.conj s • P = P :=
    zd (Subgroup.le_normalizer hsP)
  have hs' : MulAut.conj s⁻¹ • P = P := by
    conv_lhs => rw [← hs]
    rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  have hκconj : MulAut.conj κ • P' = P := by
    have h1 : MulAut.conj s • (MulAut.conj κ • P') = P := by
      rw [smul_smul, ← map_mul, hwsκ]; exact hwconj
    have h2 : MulAut.conj s⁻¹ • (MulAut.conj s • (MulAut.conj κ • P'))
        = MulAut.conj s⁻¹ • P := congrArg _ h1
    rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul, hs'] at h2
    exact h2
  set c : G := κ * k with hc_def
  have hκK : κ ∈ K := (Subgroup.mem_inf.mp hκK').1
  have hκNQ₂ : κ ∈ NQ₂ := (Subgroup.mem_inf.mp hκK').2
  have hcK : c ∈ K := K.mul_mem hκK hkK
  have hcQ : MulAut.conj c • Q₁ = Q₂ := by
    rw [hc_def, map_mul, mul_smul, hkeq, zd hκNQ₂]
  have hcNP : c ∈ Subgroup.normalizer (P : Set G) := by
    apply zj
    rw [hc_def, map_mul, mul_smul, ← hzxy, hκconj]
  have hcCP : c ∈ Subgroup.centralizer (P : Set G) :=
    zji hPnA hzbdi hcK hcNP
  exact ⟨c, Subgroup.mem_inf.mpr ⟨hcCP, hcK⟩, hcQ⟩
private theorem tp_d [Finite G] (hG : IsMinimalSimpleOdd G) {A : Subgroup G}
 {q : ℕ} [Fact q.Prime] (_hq : q ∈ (primesOf A)ᶜ)
 {P : Subgroup G} (_hAP : A ≤ P) (hP_pi : Subgroup.IsPiSubgroup (primesOf A) P)
 (hPlt : P < ⊤) (hPne : P ≠ ⊥)
 (hb : ConjTransitiveOn (opiCoreInG (primesOf A)ᶜ (Subgroup.centralizer (P : Set G)))
 (hInvariantStar ⊤ P {q}))
 {Q : Subgroup G} (hQ : Q ∈ hInvariantStar ⊤ P {q}) :
 P ⊓ derivedInG (Subgroup.normalizer P) ≤ derivedInG (Subgroup.normalizer Q) ∧
 ∀ n : G, n ∈ Subgroup.normalizer P →
 ∃ c ∈ opiCoreInG (primesOf A)ᶜ (Subgroup.centralizer (P : Set G)),
 ∃ m ∈ Subgroup.normalizer P ⊓ Subgroup.normalizer Q, n = c * m := by
  classical
  set π' : Set ℕ := (primesOf A)ᶜ with hπ'
  set OC : Subgroup G := opiCoreInG π' (Subgroup.centralizer (P : Set G)) with hzbrs
  set NP : Subgroup G := Subgroup.normalizer (P : Set G) with hzbpo
  set NQ : Subgroup G := Subgroup.normalizer (Q : Set G) with hzbpa
  have hPnQ : P ≤ NQ := zm hQ
  have hzbiv : OC ≤ Subgroup.centralizer (P : Set G) := zk _ _
  have hzsj : OC ≤ NP := hzbiv.trans (Subgroup.centralizer_le_normalizer _)
  have hzwd : P ≤ NP := Subgroup.le_normalizer
  have hfact : ∀ n : G, n ∈ NP →
      ∃ c ∈ OC, ∃ m ∈ NP ⊓ NQ, n = c * m := by
    intro n hn
    have hnP : MulAut.conj n • P = P := zd hn
    have hnQmem : MulAut.conj n • Q ∈ hInvariantStar ⊤ P {q} :=
      zcm hQ hnP
    obtain ⟨c, hcOC, hcQeq⟩ := hb Q hQ (MulAut.conj n • Q) hnQmem
    refine ⟨c, hcOC, c⁻¹ * n, ?_, by group⟩
    have hcNP : c ∈ NP := hzsj hcOC
    have hmNP : c⁻¹ * n ∈ NP := NP.mul_mem (NP.inv_mem hcNP) hn
    have hmNQ : c⁻¹ * n ∈ NQ := by
      apply zj
      rw [map_mul, mul_smul, map_inv, ← hcQeq, inv_smul_smul]
    exact Subgroup.mem_inf.mpr ⟨hmNP, hmNQ⟩
  refine ⟨?_, hfact⟩
  have hNP_lt : NP < ⊤ := by
    rw [hzbpo, lt_top_iff_ne_top]
    intro htop
    have : P.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases hG.simple.eq_bot_or_eq_top_of_normal P inferInstance with h | h
    · exact hPne h
    · exact (ne_of_lt hPlt) h
  have hzbrk : Group.IsSolvable ↥NP := hG.zca NP hNP_lt
  have hOCnNP : NP ≤ Subgroup.normalizer (OC : Set G) := by
    intro x hx
    exact zj (zmy hx)
  have hzbqx : (OC.subgroupOf NP).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hzsj).mpr hOCnNP
  have hLU : OC ⊔ (NP ⊓ NQ) = NP := by
    refine le_antisymm (sup_le hzsj inf_le_left) ?_
    intro n hn
    obtain ⟨c, hcOC, m, hmNPNQ, hncm⟩ := hfact n hn
    rw [hncm]
    exact (OC ⊔ (NP ⊓ NQ)).mul_mem (Subgroup.mem_sup_left hcOC) (Subgroup.mem_sup_right hmNPNQ)
  have hKU : OC.subgroupOf NP ⊔ (NP ⊓ NQ).subgroupOf NP = ⊤ := by
    rw [← Subgroup.subgroupOf_sup hzsj inf_le_left, hLU, Subgroup.subgroupOf_self]
  have hcop : Nat.Coprime (Nat.card ↥(P.subgroupOf NP)) (Nat.card ↥(OC.subgroupOf NP)) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzwd).toEquiv,
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hzsj).toEquiv]
    refine Od.Isaacs.Ch03.Nat.zi
      (π := primesOf A) Nat.card_pos.ne' Nat.card_pos.ne' (fun p hp => hP_pi p hp) (fun p hp => ?_)
    exact zb π' (Subgroup.centralizer (P : Set G)) p hp
  have hHU : P.subgroupOf NP ≤ (NP ⊓ NQ).subgroupOf NP :=
    Subgroup.comap_mono (le_inf hzwd hPnQ)
  have h65 := Od.BG.Ch1.S06.zob
    (G := ↥NP) (K := OC.subgroupOf NP) (U := (NP ⊓ NQ).subgroupOf NP)
    (H := P.subgroupOf NP) hKU hHU hcop
  have hmap := congrArg (Subgroup.map NP.subtype) h65
  simp only [Subgroup.map_inf _ _ _ NP.subtype_injective, Subgroup.subgroupOf_map_subtype,
    Subgroup.map_subtype_commutator, Subgroup.map_commutator,
    inf_of_le_left hzwd] at hmap
  rw [show derivedInG NP = ⁅(NP : Subgroup G), NP⁆ from Subgroup.map_subtype_commutator NP, hmap]
  refine le_trans inf_le_right ?_
  rw [show derivedInG NQ = ⁅(NQ : Subgroup G), NQ⁆ from Subgroup.map_subtype_commutator NQ]
  exact Subgroup.commutator_mono (le_trans inf_le_left inf_le_right)
    (le_trans inf_le_left inf_le_right)
private theorem zop [Finite G] {A : Subgroup G} {q : ℕ}
 (htrans : ConjTransitiveOn (kSubgroup A) (hInvariantStar ⊤ A {q})) :
 Nat.card ↥(hInvariantStar ⊤ A {q}) ∣ Nat.card ↥(kSubgroup A) := by
  classical
  set S : Set (Subgroup G) := hInvariantStar ⊤ A {q} with hS_def
  set K : Subgroup G := kSubgroup A with hK_def
  have hkA : ∀ k : ↥K, MulAut.conj (k : G) • A = A := fun k =>
    zd
      ((Subgroup.centralizer_le_normalizer _) (zlj A k.2))
  let smulFn : ↥K → ↥S → ↥S := fun k Q => ⟨MulAut.conj (k : G) • (Q : Subgroup G),
    zcm Q.2 (hkA k)⟩
  let act : MulAction ↥K ↥S :=
    { smul := smulFn
      one_smul := fun Q => by
        apply Subtype.ext
        change MulAut.conj ((1 : ↥K) : G) • (Q : Subgroup G) = (Q : Subgroup G)
        rw [Subgroup.coe_one, map_one, one_smul]
      mul_smul := fun x y Q => by
        apply Subtype.ext
        change MulAut.conj (((x * y : ↥K)) : G) • (Q : Subgroup G)
          = MulAut.conj ((x : G)) • MulAut.conj ((y : G)) • (Q : Subgroup G)
        rw [Subgroup.coe_mul, map_mul, mul_smul] }
  have hsmul_coe : ∀ (k : ↥K) (Q : ↥S),
      ((k • Q : ↥S) : Subgroup G) = MulAut.conj (k : G) • (Q : Subgroup G) := fun _ _ => rfl
  have hpre : MulAction.IsPretransitive ↥K ↥S := by
    refine ⟨fun Q₁ Q₂ => ?_⟩
    obtain ⟨k, hkK, hkeq⟩ := htrans Q₁ Q₁.2 Q₂ Q₂.2
    refine ⟨⟨k, hkK⟩, ?_⟩
    apply Subtype.ext
    rw [hsmul_coe]; exact hkeq
  obtain ⟨Q₀⟩ : Nonempty ↥S := by
    have hbot_norm : (A : Subgroup G) ≤ Subgroup.normalizer ((⊥ : Subgroup G) : Set G) := by
      intro a _
      rw [Subgroup.mem_normalizer_iff]
      intro z
      simp only [Subgroup.mem_bot]
      constructor
      · rintro rfl; group
      · intro h
        have : z = a⁻¹ * 1 * a := by rw [← (h : a * z * a⁻¹ = 1)]; group
        simpa using this
    have hbot_mem : (⊥ : Subgroup G) ∈ hInvariant ⊤ A {q} :=
      ⟨le_top, hbot_norm, Subgroup.IsPiSubgroup.bot⟩
    obtain ⟨Qs, hQs, _⟩ := zdw hbot_mem
    exact ⟨⟨Qs, hQs⟩⟩
  have horb_univ : MulAction.orbit ↥K Q₀ = Set.univ :=
    MulAction.orbit_eq_univ (M := ↥K) (α := ↥S) Q₀
  have hcard_orbit : Nat.card ↥(MulAction.orbit ↥K Q₀) = Nat.card ↥S := by
    rw [horb_univ]; exact Nat.card_congr (Equiv.Set.univ ↥S)
  have hdvd : Nat.card ↥(MulAction.orbit ↥K Q₀) ∣ Nat.card ↥K := by
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer ↥K Q₀),
      ← Subgroup.index_eq_card]
    exact Subgroup.index_dvd_card _
  rw [hcard_orbit] at hdvd
  exact hdvd
private theorem tp_c_full [Finite G] (hG : IsMinimalSimpleOdd G) {A : Subgroup G}
 (hA : Hypothesis71 A) {q : ℕ} [Fact q.Prime] (hq : q ∈ (primesOf A)ᶜ)
 {P : Subgroup G} (hAP : A ≤ P) [hzwc : (A.subgroupOf P).Normal]
 (hP_pi : Subgroup.IsPiSubgroup (primesOf A) P) {p : ℕ} (hp : p.Prime)
 (hindex : (A.subgroupOf P).index = p)
 (htrans : ConjTransitiveOn (kSubgroup A) (hInvariantStar ⊤ A {q})) :
 hInvariantStar ⊤ P {q} ⊆ hInvariantStar ⊤ A {q} := by
  have hp_pi : p ∈ primesOf A := by
    refine hP_pi p (Nat.mem_primeFactors.mpr ⟨hp, ?_, Nat.card_pos.ne'⟩)
    have hdvd : (A.subgroupOf P).index ∣ Nat.card ↥P := by
      rw [← Subgroup.index_mul_card (A.subgroupOf P)]; exact Dvd.intro _ rfl
    rw [hindex] at hdvd; exact hdvd
  have hpdvd : ¬ p ∣ Nat.card ↥(hInvariantStar ⊤ A {q}) := by
    intro hpd
    have hdvdK : p ∣ Nat.card ↥(kSubgroup A) :=
      hpd.trans (zop htrans)
    exact (zjb A p (Nat.mem_primeFactors.mpr ⟨hp, hdvdK, Nat.card_pos.ne'⟩))
      hp_pi
  intro Q hQ
  by_cases hQbot : Q = ⊥
  ·
    subst hQbot
    obtain ⟨Q₀, hzbdj, hPnQ₀⟩ :=
      zly hAP hp hindex hpdvd
    have hzbiw : Q₀ ∈ hInvariant ⊤ P {q} :=
      ⟨le_top, hPnQ₀, zl hzbdj⟩
    have hbot_eq : Q₀ = ⊥ := zgj hQ hzbiw bot_le
    rw [← hbot_eq]; exact hzbdj
  · exact tp_c_main hG hA hq hAP hP_pi hQ hQbot
private theorem tp_base [Finite G] (hG : IsMinimalSimpleOdd G) {A : Subgroup G}
 (hA : Hypothesis71 A) {q : ℕ} [Fact q.Prime] (hq : q ∈ (primesOf A)ᶜ)
 {P : Subgroup G} (hAP : A ≤ P) [hzwc : (A.subgroupOf P).Normal]
 (hP_pi : Subgroup.IsPiSubgroup (primesOf A) P) (hPlt : P < ⊤) (hPne : P ≠ ⊥)
 {p : ℕ} (hp : p.Prime) (hindex : (A.subgroupOf P).index = p)
 (htrans : ConjTransitiveOn (kSubgroup A) (hInvariantStar ⊤ A {q})) :
 Subgroup.centralizer (P : Set G) ⊓ kSubgroup A =
 opiCoreInG (primesOf A)ᶜ (Subgroup.centralizer (P : Set G)) ∧
 ConjTransitiveOn (opiCoreInG (primesOf A)ᶜ (Subgroup.centralizer (P : Set G)))
 (hInvariantStar ⊤ P {q}) ∧
 hInvariantStar ⊤ P {q} ⊆ hInvariantStar ⊤ A {q} ∧
 (∀ Q ∈ hInvariantStar ⊤ P {q},
 P ⊓ derivedInG (Subgroup.normalizer P) ≤ derivedInG (Subgroup.normalizer Q) ∧
 ∀ n : G, n ∈ Subgroup.normalizer P →
 ∃ c ∈ opiCoreInG (primesOf A)ᶜ (Subgroup.centralizer (P : Set G)),
 ∃ m ∈ Subgroup.normalizer P ⊓ Subgroup.normalizer Q, n = c * m) := by
  have hcsub : hInvariantStar ⊤ P {q} ⊆ hInvariantStar ⊤ A {q} :=
    tp_c_full hG hA hq hAP hP_pi hp hindex htrans
  have hbpart : ConjTransitiveOn (opiCoreInG (primesOf A)ᶜ (Subgroup.centralizer (P : Set G)))
      (hInvariantStar ⊤ P {q}) :=
    tp_b hG hA hq hAP hP_pi hPlt htrans hcsub
  refine ⟨zjl hG hA hAP, hbpart, hcsub, ?_⟩
  intro Q hQ
  exact tp_d hG hq hAP hP_pi hPlt hPne hbpart hQ
theorem zph [Finite G] (hG : IsMinimalSimpleOdd G)
 {A : Subgroup G} (hA : Hypothesis71 A) {q : ℕ} [Fact q.Prime] (hq : q ∈ (primesOf A)ᶜ)
 (P : Subgroup G) (hzrh : P < ⊤) (hPpi : Subgroup.IsPiSubgroup (primesOf A) P)
 (hAP : A ≤ P) (hAsub : Subgroup.IsSubnormal (A.subgroupOf P))
 (htrans : ConjTransitiveOn (kSubgroup A) (hInvariantStar ⊤ A {q})) :
 Subgroup.centralizer (P : Set G) ⊓ kSubgroup A =
 opiCoreInG (primesOf A)ᶜ (Subgroup.centralizer (P : Set G)) ∧
 ConjTransitiveOn (opiCoreInG (primesOf A)ᶜ (Subgroup.centralizer (P : Set G)))
 (hInvariantStar ⊤ P {q}) ∧
 hInvariantStar ⊤ P {q} ⊆ hInvariantStar ⊤ A {q} ∧
 (∀ Q ∈ hInvariantStar ⊤ P {q},
 P ⊓ derivedInG (Subgroup.normalizer P) ≤ derivedInG (Subgroup.normalizer Q) ∧
 ∀ n : G, n ∈ Subgroup.normalizer P →
 ∃ c ∈ opiCoreInG (primesOf A)ᶜ (Subgroup.centralizer (P : Set G)),
 ∃ m ∈ Subgroup.normalizer P ⊓ Subgroup.normalizer Q, n = c * m) := by
  classical
  let Goal : Subgroup G → Subgroup G → Prop := fun A P =>
    Subgroup.centralizer (P : Set G) ⊓ kSubgroup A =
        opiCoreInG (primesOf A)ᶜ (Subgroup.centralizer (P : Set G)) ∧
    ConjTransitiveOn (opiCoreInG (primesOf A)ᶜ (Subgroup.centralizer (P : Set G)))
        (hInvariantStar ⊤ P {q}) ∧
    hInvariantStar ⊤ P {q} ⊆ hInvariantStar ⊤ A {q} ∧
    (∀ Q ∈ hInvariantStar ⊤ P {q},
      P ⊓ derivedInG (Subgroup.normalizer P) ≤ derivedInG (Subgroup.normalizer Q) ∧
      ∀ n : G, n ∈ Subgroup.normalizer P →
        ∃ c ∈ opiCoreInG (primesOf A)ᶜ (Subgroup.centralizer (P : Set G)),
          ∃ m ∈ Subgroup.normalizer P ⊓ Subgroup.normalizer Q, n = c * m)
  suffices key : ∀ n : ℕ, ∀ A : Subgroup G, Hypothesis71 A → q ∈ (primesOf A)ᶜ →
      ∀ P : Subgroup G, P < ⊤ → Subgroup.IsPiSubgroup (primesOf A) P → A ≤ P →
      Subgroup.IsSubnormal (A.subgroupOf P) →
      ConjTransitiveOn (kSubgroup A) (hInvariantStar ⊤ A {q}) →
      (A.subgroupOf P).index = n → Goal A P by
    exact key _ A hA hq P hzrh hPpi hAP hAsub htrans rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hA hq P hzrh hPpi hAP hAsub htrans hn
    have hAne : A ≠ ⊥ := hA.ne_bot
    have hPne : P ≠ ⊥ := fun h => hAne (le_bot_iff.mp (h ▸ hAP))
    by_cases hAeqP : A = P
    ·
      subst hAeqP
      refine ⟨zjl hG hA (le_refl A), ?_, ?_, ?_⟩
      ·
        rw [show opiCoreInG (primesOf A)ᶜ (Subgroup.centralizer (A : Set G)) = kSubgroup A from rfl]
        exact htrans
      · exact le_refl _
      · intro Q hQ
        refine ⟨?_, ?_⟩
        · exact tp_d hG hq (le_refl A) hPpi hzrh hPne
            (by rw [show opiCoreInG (primesOf A)ᶜ (Subgroup.centralizer (A : Set G))
              = kSubgroup A from rfl]; exact htrans) hQ |>.1
        · exact tp_d hG hq (le_refl A) hPpi hzrh hPne
            (by rw [show opiCoreInG (primesOf A)ᶜ (Subgroup.centralizer (A : Set G))
              = kSubgroup A from rfl]; exact htrans) hQ |>.2
    ·
      have hAltP : A < P := lt_of_le_of_ne hAP hAeqP
      obtain ⟨B, hAB, hBlt, hBnorm, hzbpp⟩ := zra hG hAP hAltP hzrh hAsub
      have := hBnorm
      have hBP : B ≤ P := le_of_lt hBlt
      have hBpi : Subgroup.IsPiSubgroup (primesOf A) B := fun r hr =>
        hPpi r (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hr).1,
          (Nat.mem_primeFactors.mp hr).2.1.trans (Subgroup.card_dvd_of_le hBP), Nat.card_pos.ne'⟩)
      have hprimesBA : primesOf B = primesOf A :=
        zmv hAB hBP hPpi
      by_cases hAeqB : A = B
      ·
        subst hAeqB
        have : (A.subgroupOf P).Normal := hBnorm
        exact tp_base hG hA hq hAP hPpi hzrh hPne
          (p := (A.subgroupOf P).index) hzbpp rfl htrans
      ·
        have hABlt : A < B := lt_of_le_of_ne hAB hAeqB
        have hzbat : B < ⊤ := lt_trans hBlt hzrh
        have hBne : B ≠ ⊥ := fun h => hAne (le_bot_iff.mp (h ▸ hAB))
        have hmul : (A.subgroupOf B).index * (B.subgroupOf P).index = (A.subgroupOf P).index := by
          have h := Subgroup.relIndex_mul_relIndex A B P hAB hBP
          simpa only [Subgroup.relIndex] using h
        have hzbrt : (A.subgroupOf B).index ≠ 0 := Subgroup.index_ne_zero_of_finite
        have hzbru : (B.subgroupOf P).index ≠ 0 := Subgroup.index_ne_zero_of_finite
        have hBA_gt : 1 < (A.subgroupOf B).index := by
          rcases Nat.lt_or_ge 1 (A.subgroupOf B).index with h | h
          · exact h
          · exfalso
            have : (A.subgroupOf B).index = 1 := by omega
            rw [Subgroup.index_eq_one, Subgroup.subgroupOf_eq_top] at this
            exact (ne_of_lt hABlt) (le_antisymm hAB this)
        have hPB_gt : 1 < (B.subgroupOf P).index := by
          rcases Nat.lt_or_ge 1 (B.subgroupOf P).index with h | h
          · exact h
          · exfalso
            have : (B.subgroupOf P).index = 1 := by omega
            rw [Subgroup.index_eq_one, Subgroup.subgroupOf_eq_top] at this
            exact (ne_of_lt hBlt) (le_antisymm hBP this)
        have hzbly : (A.subgroupOf B).index < n := by
          rw [← hn, ← hmul]
          exact lt_mul_of_one_lt_right (by omega) hPB_gt
        have hzblz : (B.subgroupOf P).index < n := by
          rw [← hn, ← hmul]
          exact lt_mul_of_one_lt_left (by omega) hBA_gt
        have hAsubB : (A.subgroupOf B).IsSubnormal := by
          have h := Subgroup.IsSubnormal.comap (Subgroup.inclusion hBP) hAsub
          rwa [Subgroup.comap_inclusion_subgroupOf hBP] at h
        have hBsubP : (B.subgroupOf P).IsSubnormal := (hBnorm).isSubnormal
        obtain ⟨_, hbAB, hcAB, _⟩ :=
          ih _ hzbly A hA hq B hzbat hBpi hAB hAsubB htrans rfl
        have hBhyp : Hypothesis71 B := zqu hA hAB hprimesBA hBne hzbat
        have hqB : q ∈ (primesOf B)ᶜ := by rw [hprimesBA]; exact hq
        have hPpiB : Subgroup.IsPiSubgroup (primesOf B) P := by rw [hprimesBA]; exact hPpi
        have htransB : ConjTransitiveOn (kSubgroup B) (hInvariantStar ⊤ B {q}) := by
          have heqK :
              kSubgroup B = opiCoreInG (primesOf A)ᶜ (Subgroup.centralizer (B : Set G)) := by
            rw [kSubgroup, hprimesBA]
          rw [heqK]; exact hbAB
        obtain ⟨_, hbBP, hcBP, hdBP⟩ :=
          ih _ hzblz B hBhyp hqB P hzrh hPpiB hBP hBsubP htransB rfl
        have hOCeq : opiCoreInG (primesOf B)ᶜ (Subgroup.centralizer (P : Set G))
            = opiCoreInG (primesOf A)ᶜ (Subgroup.centralizer (P : Set G)) := by rw [hprimesBA]
        refine ⟨zjl hG hA hAP, ?_, ?_, ?_⟩
        · rw [← hOCeq]; exact hbBP
        · exact fun Q hQ => hcAB (hcBP hQ)
        · intro Q hQ
          obtain ⟨hd1, hd2⟩ := hdBP Q hQ
          refine ⟨hd1, ?_⟩
          intro nn hnn
          obtain ⟨c, hc, m, hm, hcm⟩ := hd2 nn hnn
          exact ⟨c, hOCeq ▸ hc, m, hm, hcm⟩
end Od.BG.Ch2.S07
end
section
namespace Od.BG.Ch2.S07
open Od.GroupTheory
open Od.Isaacs
open Od.Isaacs.Ch06 (actionFixedBy zht ze
  zbp)
open scoped Pointwise
variable {G : Type*} [Group G]
theorem zlo [Finite G]
 {A X : Subgroup G} {π : Set ℕ} (hAX : A ≤ X)
 (hY : ∀ Y ∈ hInvariant X A π, Y ≤ opiCoreInG π X) :
 sSup (hInvariant X A π) = opiCoreInG π X := by
  refine le_antisymm (sSup_le hY) (le_sSup ?_)
  exact ⟨zk π X, hAX.trans (zh π X),
    zb π X⟩
private theorem zqa {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
 (π : Set ℕ) (φ : G₁ ≃* G₂) :
 (Ch03.oPiCore π G₁).map φ.toMonoidHom = Ch03.oPiCore π G₂ := by
  refine le_antisymm (Ch03.oPiCore.zie π φ.toMonoidHom φ.surjective) ?_
  intro h hh
  exact ⟨φ.symm h,
    Ch03.oPiCore.zie π φ.symm.toMonoidHom φ.symm.surjective ⟨h, hh, rfl⟩, by simp⟩
private theorem zoc [Finite G] {π : Set ℕ} {X K : Subgroup G}
 (hKX : K ≤ X) :
 opiCoreInG π K = (opiCoreInG π (K.subgroupOf X)).map X.subtype := by
  have hcomp : X.subtype.comp (K.subgroupOf X).subtype
      = K.subtype.comp (Subgroup.subgroupOfEquivOfLe hKX).toMonoidHom :=
    MonoidHom.ext fun _ => rfl
  calc opiCoreInG π K
      = ((Ch03.oPiCore π ↥(K.subgroupOf X)).map
            (Subgroup.subgroupOfEquivOfLe hKX).toMonoidHom).map K.subtype := by
        rw [zqa]; rfl
    _ = (Ch03.oPiCore π ↥(K.subgroupOf X)).map
            (K.subtype.comp (Subgroup.subgroupOfEquivOfLe hKX).toMonoidHom) := by
        rw [Subgroup.map_map]
    _ = (Ch03.oPiCore π ↥(K.subgroupOf X)).map (X.subtype.comp (K.subgroupOf X).subtype) := by
        rw [hcomp]
    _ = (opiCoreInG π (K.subgroupOf X)).map X.subtype := by
        rw [← Subgroup.map_map]; rfl
theorem zbx [Finite G] {p : ℕ} [Fact p.Prime]
 {X : Subgroup G} (hXsolv : Group.IsSolvable ↥X) {R : Subgroup G} (hRX : R ≤ X)
 (hRp : IsPGroup p R) :
 opiCoreInG ({p} : Set ℕ)ᶜ (Subgroup.centralizer (R : Set G) ⊓ X)
 ≤ opiCoreInG ({p} : Set ℕ)ᶜ X := by
  have := hXsolv
  have hR'p : IsPGroup p (R.subgroupOf X) := by
    obtain ⟨n, hn⟩ := hRp.exists_card_eq
    exact IsPGroup.of_card
      (by rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRX).toEquiv]; exact hn)
  have hbridge : (Subgroup.centralizer (R : Set G) ⊓ X).subgroupOf X
      = Subgroup.centralizer ((R.subgroupOf X : Subgroup ↥X) : Set ↥X) := by
    ext x
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf, Subgroup.mem_centralizer_iff,
      Subgroup.mem_centralizer_iff]
    constructor
    · rintro ⟨hc, -⟩ m hm
      rw [SetLike.mem_coe, Subgroup.mem_subgroupOf] at hm
      exact Subtype.ext (hc (m : G) hm)
    · intro hc
      refine ⟨?_, x.2⟩
      intro r hr
      exact congrArg Subtype.val
        (hc ⟨r, hRX hr⟩ (by rw [SetLike.mem_coe, Subgroup.mem_subgroupOf]; exact hr))
  have habs := Od.BG.Ch1.S01.zkj (G := ↥X) hR'p
  calc opiCoreInG ({p} : Set ℕ)ᶜ (Subgroup.centralizer (R : Set G) ⊓ X)
      = (opiCoreInG ({p} : Set ℕ)ᶜ
          ((Subgroup.centralizer (R : Set G) ⊓ X).subgroupOf X)).map X.subtype :=
        zoc inf_le_right
    _ = (opiCoreInG ({p} : Set ℕ)ᶜ
          (Subgroup.centralizer ((R.subgroupOf X : Subgroup ↥X) : Set ↥X))).map X.subtype := by
        rw [hbridge]
    _ ≤ (Ch03.oPiCore ({p} : Set ℕ)ᶜ ↥X).map X.subtype := Subgroup.map_mono habs
    _ = opiCoreInG ({p} : Set ℕ)ᶜ X := rfl
end Od.BG.Ch2.S07
end
section
namespace Od.BG.Ch2.S08
open Od.GroupTheory
open Od.Isaacs
open scoped Pointwise
variable {G : Type*} [Group G]
def fittingInG (M : Subgroup G) : Subgroup G :=
  (Ch01.fitting ↥M).map M.subtype
theorem zba (M : Subgroup G) : fittingInG M ≤ M :=
  Subgroup.map_subtype_le _
theorem zmm [Finite G] {q : ℕ} [Fact q.Prime]
 (M : Subgroup G) :
 opiCoreInG ({q} : Set ℕ) M ≤ fittingInG M := by
  rw [opiCoreInG, fittingInG]
  refine Subgroup.map_mono ?_
  rw [Od.Isaacs.Ch04.zke (G := ↥M) q]
  exact Ch01.zjk ⟨q, Fact.out⟩ ↥M
theorem zis [Finite G]
 {q : ℕ} [Fact q.Prime] {M Q : Subgroup G}
 (hQM : Q ≤ M) (hQnorm : (Q.subgroupOf M).Normal)
 (hQpi : Subgroup.IsPiSubgroup ({q} : Set ℕ) Q) :
 Q ≤ fittingInG M :=
  (zf hQM hQnorm hQpi).trans
    (zmm M)
def cFittingInG (M A0 : Subgroup G) : Subgroup G :=
  Subgroup.centralizer (A0 : Set G) ⊓ fittingInG M
theorem zdv (M : Subgroup G) :
 (fittingInG M).subgroupOf M = Ch01.fitting ↥M := by
  ext x
  rw [Subgroup.mem_subgroupOf, fittingInG, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, hy_eq⟩
    have hyx : y = x := Subtype.ext hy_eq
    rwa [← hyx]
  · intro hx
    exact ⟨x, hx, rfl⟩
theorem zje [Finite G] {M : Subgroup G}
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
        rwa [zdv M]
      exact Subgroup.mem_subgroupOf.mp hySub
    exact Subgroup.mem_centralizer_iff.mp hxC (y : G) hyF
  have hxF_M : (⟨x, hxM⟩ : ↥M) ∈ Ch01.fitting ↥M :=
    Od.GroupTheory.zit hxC_M
  have hxSub : (⟨x, hxM⟩ : ↥M) ∈ (fittingInG M).subgroupOf M := by
    rwa [zdv M]
  exact Subgroup.mem_subgroupOf.mp hxSub
theorem zfi [Finite G]
 {M : Subgroup G} {x : G} (hxF : x ∈ fittingInG M)
 (hxpi : Subgroup.IsPiSubgroup (Od.BG.Ch2.S07.primesOf (fittingInG M))ᶜ
 (Subgroup.zpowers x)) :
 x = 1 :=
  zgc
    (π := Od.BG.Ch2.S07.primesOf (fittingInG M)) (H := fittingInG M)
    (fun r hr => by simpa [Od.BG.Ch2.S07.primesOf] using hr) hxF hxpi
theorem zln (M : Subgroup G) :
 ((fittingInG M).subgroupOf M).Characteristic := by
  rw [zdv]
  exact Ch01.fitting.characteristic ↥M
theorem zgs (M : Subgroup G) :
 ((fittingInG M).subgroupOf M).Normal := by
  rw [zdv]
  exact Ch01.fitting.normal ↥M
theorem zfe {M : Subgroup G} {x : G} (hxM : x ∈ M) :
 x ∈ Subgroup.normalizer (fittingInG M : Set G) := by
  have hzvb : M ≤ Subgroup.normalizer (fittingInG M : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer (zba M)).mp
      (zgs M)
  exact hzvb hxM
theorem zkw {M : Subgroup G} {x : G} (hxM : x ∈ M) :
 Subgroup.zpowers x ≤ Subgroup.normalizer (fittingInG M : Set G) :=
  Subgroup.zpowers_le.mpr (zfe hxM)
def zcb {M : Subgroup G} {x : G} (hxM : x ∈ M) :
    ↥(Subgroup.zpowers x) →* MulAut ↥(fittingInG M) :=
  (fittingInG M).normalizerMonoidHom.comp
    (Subgroup.inclusion (zkw hxM))
theorem zgu {M : Subgroup G} {x : G} (hxM : x ∈ M)
 (a : ↥(Subgroup.zpowers x)) (f : ↥(fittingInG M)) :
 ((zcb hxM a) f : G) = (a : G) * (f : G) * (a : G)⁻¹ := by
  rw [zcb]
  rfl
theorem zlh {M : Subgroup G} {x : G} (hxM : x ∈ M) :
 Subgroup.fixedPointsOfMulAut (zcb hxM) =
 (Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
 (fittingInG M) := by
  ext f
  constructor
  · intro hf
    rw [Subgroup.mem_subgroupOf]
    refine ⟨?_, f.2⟩
    refine Subgroup.mem_centralizer_iff.mpr ?_
    intro y hy
    have hfix := Subgroup.zo.mp hf ⟨y, hy⟩
    have hfixG := congrArg Subtype.val hfix
    rw [zgu] at hfixG
    calc y * (f : G) = (y * (f : G) * y⁻¹) * y := by group
      _ = (f : G) * y := by rw [hfixG]
  · intro hf
    rw [Subgroup.zo]
    intro a
    apply Subtype.ext
    rw [zgu]
    have hfcent : (f : G) ∈ Subgroup.centralizer (Subgroup.zpowers x : Set G) :=
      (Subgroup.mem_subgroupOf.mp hf).1
    have hcomm : (a : G) * (f : G) = (f : G) * (a : G) :=
      Subgroup.mem_centralizer_iff.mp hfcent (a : G) a.2
    calc (a : G) * (f : G) * (a : G)⁻¹ = (f : G) * (a : G) * (a : G)⁻¹ := by rw [hcomm]
      _ = (f : G) := by group
theorem zcc
 [Finite G] {B N : Subgroup G} [Group.IsSolvable ↥N]
 (hBN : B ≤ Subgroup.normalizer (N : Set G))
 (hCop : Nat.Coprime (Nat.card ↥B) (Nat.card ↥N))
 (hBF : B ≤ Subgroup.centralizer (fittingInG N : Set G)) :
 B ≤ Subgroup.centralizer (N : Set G) := by
  let φ : ↥B →* MulAut ↥N :=
    N.normalizerMonoidHom.comp (Subgroup.inclusion hBN)
  have hφcoe : ∀ (b : ↥B) (n : ↥N),
      ((φ b) n : G) = (b : G) * (n : G) * (b : G)⁻¹ := by
    intro b n
    dsimp [φ]
    rfl
  have hzrt : Ch01.fitting ↥N ≤ Subgroup.fixedPointsOfMulAut φ := by
    intro f hf
    rw [Subgroup.zo]
    intro b
    refine Subtype.ext ?_
    rw [hφcoe]
    have hfG : (f : G) ∈ fittingInG N := by
      have hfSub : f ∈ (fittingInG N).subgroupOf N := by
        rwa [zdv N]
      exact Subgroup.mem_subgroupOf.mp hfSub
    have hcomm : Commute (f : G) (b : G) :=
      Subgroup.mem_centralizer_iff.mp (hBF b.2) (f : G) hfG
    rw [hcomm.symm.eq, mul_assoc, mul_inv_cancel, mul_one]
  have hzbpq : Od.Isaacs.Ch04.actionCommutator φ = ⊥ :=
    Od.BG.Ch1.S01.zih
      hCop hzrt
  have htriv : ∀ b : ↥B, ∀ n : ↥N, (φ b) n = n :=
    (Od.Isaacs.Ch04.zff φ).mp hzbpq
  intro b hb
  rw [Subgroup.mem_centralizer_iff]
  intro n hn
  have hval := congrArg Subtype.val (htriv ⟨b, hb⟩ ⟨n, hn⟩)
  rw [hφcoe] at hval
  exact (mul_inv_eq_iff_eq_mul.mp hval).symm
theorem zbg [Finite G] (M : Subgroup G) :
 Group.IsNilpotent ↥(fittingInG M) := by
  rw [fittingInG]
  have : Group.IsNilpotent ↥(Ch01.fitting ↥M) := Ch01.fitting.isNilpotent
  exact Group.nilpotent_of_mulEquiv (Subgroup.equivMapOfInjective (Ch01.fitting ↥M)
    M.subtype M.subtype_injective)
theorem zfc {N : Subgroup G} {x : G}
 (hxN : x ∈ Subgroup.normalizer (N : Set G)) :
 x ∈ Subgroup.normalizer (fittingInG N : Set G) := by
  have hforward : ∀ {z : G}, z ∈ Subgroup.normalizer (N : Set G) →
      ∀ y : G, y ∈ fittingInG N → z * y * z⁻¹ ∈ fittingInG N := by
    intro z hz y hy
    have hyN : y ∈ N := zba N hy
    let φ : MulAut ↥N := N.normalizerMonoidHom ⟨z, hz⟩
    have hchar : ((fittingInG N).subgroupOf N).map (φ : ↥N →* ↥N) =
        (fittingInG N).subgroupOf N :=
      Subgroup.characteristic_iff_map_eq.mp (zln N) φ
    have hySub : (⟨y, hyN⟩ : ↥N) ∈ (fittingInG N).subgroupOf N := by
      simpa [Subgroup.mem_subgroupOf] using hy
    have hmap : φ ⟨y, hyN⟩ ∈ ((fittingInG N).subgroupOf N).map (φ : ↥N →* ↥N) := by
      rw [Subgroup.mem_map]
      exact ⟨⟨y, hyN⟩, hySub, rfl⟩
    rw [hchar] at hmap
    have hmem : ((φ ⟨y, hyN⟩ : ↥N) : G) ∈ fittingInG N := by
      exact Subgroup.mem_subgroupOf.mp hmap
    simpa [φ] using hmem
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · exact hforward hxN y
  · intro hy
    have hxN_inv : x⁻¹ ∈ Subgroup.normalizer (N : Set G) :=
      (Subgroup.normalizer (N : Set G)).inv_mem hxN
    have hback : x⁻¹ * (x * y * x⁻¹) * (x⁻¹)⁻¹ ∈ fittingInG N :=
      hforward hxN_inv (x * y * x⁻¹) hy
    have hEq : x⁻¹ * (x * y * x⁻¹) * x = y := by group
    simpa [hEq] using hback
theorem zjy [Finite G] {N H : Subgroup G}
 (hNH : N ≤ H) (hHN : H ≤ Subgroup.normalizer (N : Set G)) :
 fittingInG N ≤ fittingInG H := by
  have hFN_H : fittingInG N ≤ H := (zba N).trans hNH
  have hzbfn : ((fittingInG N).subgroupOf H).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hFN_H]
    intro x hx
    exact zfc (hHN hx)
  have hzbfo : Group.IsNilpotent ↥((fittingInG N).subgroupOf H) := by
    have : Group.IsNilpotent ↥(fittingInG N) := zbg N
    exact Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hFN_H).symm
  have hzbau : (fittingInG N).subgroupOf H ≤ Ch01.fitting ↥H := by
    have : ((fittingInG N).subgroupOf H).Normal := hzbfn
    have : Group.IsNilpotent ↥((fittingInG N).subgroupOf H) := hzbfo
    exact Ch01.zcs
  calc fittingInG N = ((fittingInG N).subgroupOf H).map H.subtype :=
        (Subgroup.map_subgroupOf_eq_of_le hFN_H).symm
    _ ≤ (Ch01.fitting ↥H).map H.subtype := Subgroup.map_mono hzbau
    _ = fittingInG H := rfl
theorem zbm
 [Finite G] {p : ℕ} [Fact p.Prime] (H : Subgroup G) :
 fittingInG (opiCoreInG ({p} : Set ℕ)ᶜ H) ≤
 opiCoreInG ({p} : Set ℕ)ᶜ (fittingInG H) := by
  let N : Subgroup G := opiCoreInG ({p} : Set ℕ)ᶜ H
  change fittingInG N ≤ opiCoreInG ({p} : Set ℕ)ᶜ (fittingInG H)
  have hN_H : N ≤ H := by
    dsimp [N]
    exact zk ({p} : Set ℕ)ᶜ H
  have hzth : H ≤ Subgroup.normalizer (N : Set G) := by
    dsimp [N]
    exact zh ({p} : Set ℕ)ᶜ H
  have hFN_FH : fittingInG N ≤ fittingInG H :=
    zjy hN_H hzth
  have hzbcj : ((fittingInG N).subgroupOf (fittingInG H)).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hFN_FH]
    intro x hx
    have hxH : x ∈ H := zba H hx
    exact zfc (hzth hxH)
  have hFN_pi : Subgroup.IsPiSubgroup ({p} : Set ℕ)ᶜ (fittingInG N) := by
    intro r hr
    exact zb ({p} : Set ℕ)ᶜ H r
      (Nat.primeFactors_mono (Subgroup.card_dvd_of_le (zba N))
        Nat.card_pos.ne' hr)
  exact zf hFN_FH hzbcj hFN_pi
end Od.BG.Ch2.S08
end
section
namespace Od.BG.Ch2.S08
open Od.GroupTheory
open Od.Isaacs
open scoped Pointwise
variable {G : Type*} [Group G]
theorem zjj [Finite G]
 {H : Subgroup G} [Group.IsSolvable ↥H] :
 opiCoreInG (Od.BG.Ch2.S07.primesOf (fittingInG H))ᶜ H = ⊥ := by
  classical
  let σ : Set ℕ := Od.BG.Ch2.S07.primesOf (fittingInG H)
  let N : Subgroup G := opiCoreInG σᶜ H
  suffices N = ⊥ by simpa [N, σ]
  by_contra hzsh
  have hNH : N ≤ H := by
    dsimp [N]
    exact zk σᶜ H
  let NH : Subgroup H := N.subgroupOf H
  have hzbqy : NH.Normal := by
    dsimp [NH]
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer hNH).mpr (by
      dsimp [N]
      exact zh σᶜ H)
  have hzbfp : NH ≠ ⊥ := by
    intro hbot
    apply hzsh
    have hmap : NH.map H.subtype = N := by
      dsimp [NH]
      exact Subgroup.map_subgroupOf_eq_of_le hNH
    rw [← hmap, hbot, Subgroup.map_bot]
  have hzbpr : Nontrivial ↥NH :=
    (Subgroup.nontrivial_iff_ne_bot NH).mpr hzbfp
  have hztk : Ch01.fitting ↥NH ≠ ⊥ :=
    Ch01.zkr ↥NH
  let FNH : Subgroup H := (Ch01.fitting ↥NH).map NH.subtype
  have hztk : FNH ≠ ⊥ := by
    intro hbot
    apply hztk
    exact (Subgroup.map_eq_bot_iff_of_injective (Ch01.fitting ↥NH)
      NH.subtype_injective).mp hbot
  let B : Subgroup G := FNH.map H.subtype
  have hzvc : B ≠ ⊥ := by
    intro hbot
    apply hztk
    exact (Subgroup.map_eq_bot_iff_of_injective FNH H.subtype_injective).mp hbot
  have hzwe : FNH ≤ Ch01.fitting ↥H := by
    dsimp [FNH]
    exact Ch01.zns
  have hzxz : B ≤ fittingInG H := by
    dsimp [B, fittingInG]
    exact Subgroup.map_mono hzwe
  have hzbfq : FNH ≤ NH := by
    dsimp [FNH]
    exact Subgroup.map_subtype_le _
  have hzbps : B ≤ N := by
    dsimp [B]
    calc FNH.map H.subtype
        ≤ NH.map H.subtype := Subgroup.map_mono hzbfq
      _ = N := by
        dsimp [NH]
        exact Subgroup.map_subgroupOf_eq_of_le hNH
  have hzbck : Subgroup.IsPiSubgroup σᶜ N := by
    dsimp [N]
    exact zb σᶜ H
  have hzbcl : Subgroup.IsPiSubgroup σᶜ B := by
    intro r hr
    exact hzbck r
      (Nat.primeFactors_mono (Subgroup.card_dvd_of_le hzbps) Nat.card_pos.ne' hr)
  have hzsy : Subgroup.IsPiSubgroup σ (fittingInG H) := by
    intro r hr
    simpa [σ, Od.BG.Ch2.S07.primesOf] using hr
  have hB_bot : B = ⊥ :=
    zr hzxz hzsy
      hzbcl
  exact hzvc hB_bot
theorem zhu [Finite G]
 (π : Set ℕ) (H : Subgroup G) :
 ⁅opiCoreInG π H, opiCoreInG πᶜ H⁆ = ⊥ := by
  have hleft : ⁅opiCoreInG π H, opiCoreInG πᶜ H⁆ ≤ opiCoreInG π H :=
    Od.Isaacs.Ch04.zbi
      ((zk πᶜ H).trans (zh π H))
  have hright : ⁅opiCoreInG π H, opiCoreInG πᶜ H⁆ ≤ opiCoreInG πᶜ H := by
    rw [Subgroup.commutator_comm]
    exact Od.Isaacs.Ch04.zbi
      ((zk π H).trans (zh πᶜ H))
  have hinf : opiCoreInG π H ⊓ opiCoreInG πᶜ H = ⊥ :=
    zdx
      (zb π H)
      (zb πᶜ H)
  exact le_bot_iff.mp (by
    rw [← hinf]
    exact le_inf hleft hright)
theorem zcz [Finite G]
 (π : Set ℕ) (H : Subgroup G) :
 ((opiCoreInG π (fittingInG H)).subgroupOf H).Normal := by
  have hNH : opiCoreInG π (fittingInG H) ≤ H :=
    (zk π (fittingInG H)).trans (zba H)
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer hNH]
  have hzbix : H ≤ Subgroup.normalizer (fittingInG H : Set G) := by
    intro x hx
    exact zfe hx
  exact zfl π hzbix
theorem zho [Finite G]
 (π : Set ℕ) (H : Subgroup G) :
 opiCoreInG π (fittingInG H) ≤ opiCoreInG π H := by
  have hNH : opiCoreInG π (fittingInG H) ≤ H :=
    (zk π (fittingInG H)).trans (zba H)
  exact zf hNH
    (zcz π H)
    (zb π (fittingInG H))
theorem zqr [Finite G] {π ρ : Set ℕ}
 (hπρ : π ⊆ ρ) (H : Subgroup G) :
 opiCoreInG π H ≤ opiCoreInG ρ H := by
  rw [opiCoreInG, opiCoreInG]
  exact Subgroup.map_mono (Ch03.zqg hπρ ↥H)
theorem zv [Finite G]
 {p : ℕ} [Fact p.Prime] {K P : Subgroup G}
 (hKnilp : Group.IsNilpotent ↥K)
 (hPK : P ≤ K) (hPp : IsPGroup p ↥P) :
 P ≤ opiCoreInG ({p} : Set ℕ) K := by
  have : Group.IsNilpotent ↥K := hKnilp
  have hzbpt : IsPGroup p ↥(P.subgroupOf K) := by
    obtain ⟨n, hn⟩ := hPp.exists_card_eq
    exact IsPGroup.of_card (by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPK).toEquiv]
      exact hn)
  obtain ⟨S, hPS⟩ := hzbpt.exists_le_sylow
  have hzbrl : (S : Subgroup ↥K).Normal := Ch01.Sylow.zdo S
  have hSpi : Ch03.Subgroup.IsPiGroup ({p} : Set ℕ) (S : Subgroup ↥K) := by
    intro r hr
    exact (zhv (G := ↥K) S.isPGroup') r hr
  have hzbma : (S : Subgroup ↥K) ≤ Ch03.oPiCore ({p} : Set ℕ) ↥K :=
    hSpi.le_oPiCore
  calc P = (P.subgroupOf K).map K.subtype :=
        (Subgroup.map_subgroupOf_eq_of_le hPK).symm
    _ ≤ (S : Subgroup ↥K).map K.subtype := Subgroup.map_mono hPS
    _ ≤ opiCoreInG ({p} : Set ℕ) K := Subgroup.map_mono hzbma
theorem zhe [Finite G] {K X : Subgroup G}
 (hKnilp : Group.IsNilpotent ↥K)
 (hSyl : ∀ r : (Nat.card ↥K).primeFactors,
 ((default : Sylow (r : ℕ) ↥K) : Subgroup ↥K).map K.subtype ≤ X) :
 K ≤ X := by
  have : Group.IsNilpotent ↥K := hKnilp
  have htop_map : (⊤ : Subgroup ↥K).map K.subtype = K := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  rw [← htop_map, ← Ch01.zdf ↥K, Subgroup.map_iSup]
  exact iSup_le hSyl
theorem zcj [Finite G]
 {q : ℕ} [Fact q.Prime] {M A0 : Subgroup G} :
 opiCoreInG ({q} : Set ℕ) (cFittingInG M A0) ≤
 opiCoreInG ({q} : Set ℕ) (fittingInG M) := by
  have hcore_le_F : opiCoreInG ({q} : Set ℕ) (cFittingInG M A0) ≤ fittingInG M :=
    (zk ({q} : Set ℕ) (cFittingInG M A0)).trans (by
      dsimp [cFittingInG]
      exact inf_le_right)
  exact zv
    (zbg M) hcore_le_F
    (zjg (cFittingInG M A0))
theorem zde
 [Finite G] {q r : ℕ} [Fact q.Prime] [Fact r.Prime] {M A0 : Subgroup G}
 (hqr : q ≠ r) :
 opiCoreInG ({r} : Set ℕ) (cFittingInG M A0) ≤ opiCoreInG ({q} : Set ℕ)ᶜ M := by
  have hArF : opiCoreInG ({r} : Set ℕ) (cFittingInG M A0) ≤
      opiCoreInG ({r} : Set ℕ) (fittingInG M) :=
    zcj
  have hArM : opiCoreInG ({r} : Set ℕ) (cFittingInG M A0) ≤
      opiCoreInG ({r} : Set ℕ) M :=
    hArF.trans (zho ({r} : Set ℕ) M)
  have hsubset : ({r} : Set ℕ) ⊆ ({q} : Set ℕ)ᶜ := by
    intro s hs hsq
    rw [Set.mem_singleton_iff] at hs hsq
    exact hqr (hsq.symm.trans hs)
  exact hArM.trans (zqr hsubset M)
theorem ziw [Finite G]
 (π : Set ℕ) (H : Subgroup G) :
 ⁅opiCoreInG π (fittingInG H), opiCoreInG πᶜ H⁆ = ⊥ := by
  have hD_le : opiCoreInG π (fittingInG H) ≤ opiCoreInG π H :=
    zho π H
  have hbig_bot : ⁅opiCoreInG π H, opiCoreInG πᶜ H⁆ ≤ ⊥ := by
    rw [zhu π H]
  exact le_bot_iff.mp ((Subgroup.commutator_mono hD_le le_rfl).trans hbig_bot)
theorem zbk [Finite G]
 (π : Set ℕ) {H K : Subgroup G}
 (hK : K ≤ opiCoreInG πᶜ H) :
 opiCoreInG π (fittingInG H) ≤ Subgroup.centralizer (K : Set G) := by
  rw [← Subgroup.commutator_eq_bot_iff_le_centralizer]
  have hcomm_le :
      ⁅opiCoreInG π (fittingInG H), K⁆ ≤
        ⁅opiCoreInG π (fittingInG H), opiCoreInG πᶜ H⁆ :=
    Subgroup.commutator_mono le_rfl hK
  have hbig_bot :
      ⁅opiCoreInG π (fittingInG H), opiCoreInG πᶜ H⁆ ≤ ⊥ := by
    rw [ziw π H]
  exact le_bot_iff.mp (hcomm_le.trans hbig_bot)
theorem zgw [Finite G]
 {M : Subgroup G} {x : G} (hxM : x ∈ M)
 (hcop : Nat.Coprime (Nat.card ↥(Subgroup.zpowers x)) (Nat.card ↥(fittingInG M)))
 (hCC :
 Subgroup.centralizer
 ((Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
 (fittingInG M) : Set ↥(fittingInG M))
 ≤ (Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
 (fittingInG M)) :
 ∀ a : ↥(Subgroup.zpowers x), ∀ f : ↥(fittingInG M),
 (zcb hxM a) f = f := by
  have : Group.IsNilpotent ↥(fittingInG M) := zbg M
  have hzbiy : Subgroup.centralizer
      (Subgroup.fixedPointsOfMulAut (zcb hxM) : Set ↥(fittingInG M))
      ≤ Subgroup.fixedPointsOfMulAut (zcb hxM) := by
    rw [zlh hxM]
    exact hCC
  exact Od.BG.Ch1.S01.zcy
    (A := ↥(Subgroup.zpowers x)) (G := ↥(fittingInG M))
    (φ := zcb hxM) hcop hzbiy
theorem zhr {M : Subgroup G} {x : G}
 (hxM : x ∈ M)
 (htriv : ∀ a : ↥(Subgroup.zpowers x), ∀ f : ↥(fittingInG M),
 (zcb hxM a) f = f) :
 x ∈ Subgroup.centralizer (fittingInG M : Set G) := by
  refine Subgroup.mem_centralizer_iff.mpr ?_
  intro y hy
  let a : ↥(Subgroup.zpowers x) := ⟨x, Subgroup.mem_zpowers x⟩
  let f : ↥(fittingInG M) := ⟨y, hy⟩
  have hfix := htriv a f
  have hfixG := congrArg Subtype.val hfix
  rw [zgu] at hfixG
  have hcomm : x * y = y * x := by
    calc x * y = (x * y * x⁻¹) * x := by group
      _ = y * x := by rw [hfixG]
  exact hcomm.symm
theorem zhd [Finite G]
 {M : Subgroup G} {x : G} (hxM : x ∈ M)
 (hcop : Nat.Coprime (Nat.card ↥(Subgroup.zpowers x)) (Nat.card ↥(fittingInG M)))
 (hCC :
 Subgroup.centralizer
 ((Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
 (fittingInG M) : Set ↥(fittingInG M))
 ≤ (Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
 (fittingInG M)) :
 x ∈ Subgroup.centralizer (fittingInG M : Set G) :=
  zhr hxM
    (zgw hxM hcop hCC)
theorem zjq [Finite G]
 {M : Subgroup G} [Group.IsSolvable ↥M] {x : G} (hxM : x ∈ M)
 (hcop : Nat.Coprime (Nat.card ↥(Subgroup.zpowers x)) (Nat.card ↥(fittingInG M)))
 (hCC :
 Subgroup.centralizer
 ((Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
 (fittingInG M) : Set ↥(fittingInG M))
 ≤ (Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
 (fittingInG M)) :
 x ∈ fittingInG M := by
  exact zje hxM
    (zhd hxM hcop hCC)
theorem zfj [Finite G]
 {M : Subgroup G} {x : G}
 (hxpi : Subgroup.IsPiSubgroup (Od.BG.Ch2.S07.primesOf (fittingInG M))ᶜ
 (Subgroup.zpowers x)) :
 Nat.Coprime (Nat.card ↥(Subgroup.zpowers x)) (Nat.card ↥(fittingInG M)) :=
  (zbf
    (π := Od.BG.Ch2.S07.primesOf (fittingInG M)) (H := fittingInG M)
    (K := Subgroup.zpowers x)
    (fun r hr => by simpa [Od.BG.Ch2.S07.primesOf] using hr) hxpi).symm
theorem zfb [Finite G]
 {M : Subgroup G} [Group.IsSolvable ↥M] {x : G} (hxM : x ∈ M)
 (hCC :
 Subgroup.centralizer
 ((Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
 (fittingInG M) : Set ↥(fittingInG M))
 ≤ (Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
 (fittingInG M))
 (hxpi : Subgroup.IsPiSubgroup (Od.BG.Ch2.S07.primesOf (fittingInG M))ᶜ
 (Subgroup.zpowers x)) :
 x = 1 :=
  zfi
    (zjq hxM
      (zfj hxpi) hCC) hxpi
theorem zfp [Finite G]
 {M A0 : Subgroup G} [Group.IsSolvable ↥M]
 (hCentM : Subgroup.centralizer (cFittingInG M A0 : Set G) ≤ M)
 (hCC : ∀ {x : G}, x ∈ Subgroup.centralizer (cFittingInG M A0 : Set G) →
 Subgroup.IsPiSubgroup (Od.BG.Ch2.S07.primesOf (fittingInG M))ᶜ
 (Subgroup.zpowers x) →
 Subgroup.centralizer
 ((Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
 (fittingInG M) : Set ↥(fittingInG M))
 ≤ (Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
 (fittingInG M)) :
 Subgroup.IsPiSubgroup (Od.BG.Ch2.S07.primesOf (fittingInG M))
 (Subgroup.centralizer (cFittingInG M A0 : Set G)) := by
  refine zgr ?_
  intro x hxC hxpi
  exact zfb
    (hCentM hxC) (hCC hxC hxpi) hxpi
def centerFittingInG (M : Subgroup G) : Subgroup G :=
  (Subgroup.center ↥(fittingInG M)).map (fittingInG M).subtype
theorem zdj (M : Subgroup G) :
 centerFittingInG M ≤ fittingInG M :=
  Subgroup.map_subtype_le _
theorem zkz (M : Subgroup G) :
 centerFittingInG M ≤ M :=
  (zdj M).trans (zba M)
theorem zjr (M : Subgroup G) :
 fittingInG M ≤ Subgroup.centralizer (centerFittingInG M : Set G) := by
  intro x hx
  rw [Subgroup.mem_centralizer_iff]
  intro z hz
  obtain ⟨zc, hzc, hzc_eq⟩ := hz
  have hzc_eqG : (zc : G) = z := hzc_eq
  have hcomm :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp hzc ⟨x, hx⟩)
  simpa [hzc_eqG] using hcomm.symm
theorem zif (M : Subgroup G) :
 IsMulCommutative ↥(centerFittingInG M) := by
  rw [centerFittingInG]
  exact Subgroup.map_isMulCommutative (Subgroup.center ↥(fittingInG M))
    (fittingInG M).subtype
theorem zbc [Finite G]
 {q : ℕ} [Fact q.Prime] {M : Subgroup G}
 (hq : q ∈ (Nat.card ↥(fittingInG M)).primeFactors) :
 q ∈ (Nat.card ↥(centerFittingInG M)).primeFactors := by
  have : Group.IsNilpotent ↥(fittingInG M) := zbg M
  rw [centerFittingInG, Subgroup.card_map_of_injective (fittingInG M).subtype_injective]
  exact Ch01.zlc hq
theorem zmg (M : Subgroup G) :
 ((centerFittingInG M).subgroupOf M).Normal := by
  let F : Subgroup G := fittingInG M
  let Z : Subgroup G := centerFittingInG M
  have hZF : Z ≤ F := by
    dsimp [Z]
    exact zdj M
  have hZM : Z ≤ M := by
    dsimp [Z]
    exact zkz M
  have hzyw : M ≤ Subgroup.normalizer (F : Set G) := by
    dsimp [F]
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer (zba M)).mp
      (zgs M)
  have hconj_mem : ∀ m ∈ M, ∀ z ∈ Z, m * z * m⁻¹ ∈ Z := by
    intro m hm z hz
    have hzF : z ∈ F := hZF hz
    have hconjF : m * z * m⁻¹ ∈ F :=
      (Subgroup.mem_normalizer_iff.mp (hzyw hm) z).mp hzF
    obtain ⟨zc, hzc, hzc_eq⟩ := hz
    have hzc_eqG : (zc : G) = z := hzc_eq
    refine ⟨⟨m * z * m⁻¹, hconjF⟩, ?_, rfl⟩
    refine Subgroup.mem_center_iff.mpr ?_
    intro y
    apply Subtype.ext
    have hyF : (y : G) ∈ F := y.2
    have hyPrimeF : m⁻¹ * (y : G) * m ∈ F := by
      have hm_inv : m⁻¹ ∈ M := M.inv_mem hm
      simpa using (Subgroup.mem_normalizer_iff.mp (hzyw hm_inv) (y : G)).mp hyF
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
theorem zs (q : ℕ) (M : Subgroup G) :
 za q M ≤ centerFittingInG M :=
  zk ({q} : Set ℕ) (centerFittingInG M)
theorem zbz (q : ℕ) (M : Subgroup G) :
 za q M ≤ M :=
  (zs q M).trans (zkz M)
theorem zbh (q : ℕ) (M : Subgroup G) :
 ((za q M).subgroupOf M).Normal := by
  have hOM : za q M ≤ M := zbz q M
  rw [Subgroup.normal_subgroupOf_iff_le_normalizer hOM]
  have hMZ : M ≤ Subgroup.normalizer (centerFittingInG M : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer (zkz M)).mp
      (zmg M)
  exact zfl ({q} : Set ℕ) hMZ
theorem zcn [Finite G]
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
  have hztn : IsMulCommutative ↥Z := by
    dsimp [Z]
    exact zif M
  have hNZ : N ≤ Z := by
    dsimp [N]
    exact Subgroup.map_subtype_le _
  have hNnorm : (N.subgroupOf Z).Normal :=
    Subgroup.normal_of_isMulCommutative (N.subgroupOf Z)
  have hNpi : Subgroup.IsPiSubgroup ({q} : Set ℕ) N := by
    dsimp [N]
    exact zhv (P.isPGroup'.map Z.subtype)
  have hNle : N ≤ za q M := by
    dsimp [za, Z]
    exact zf hNZ hNnorm hNpi
  intro hcore_bot
  apply hN_ne
  exact le_bot_iff.mp (by rw [← hcore_bot]; exact hNle)
theorem zg [Finite G]
 {q : ℕ} [Fact q.Prime] {M : Subgroup G}
 (hq : q ∈ (Nat.card ↥(fittingInG M)).primeFactors) :
 za q M ≠ ⊥ :=
  zcn
    (zbc hq)
theorem zei {M A₀ : Subgroup G}
 (hA₀F : A₀ ≤ fittingInG M) :
 centerFittingInG M ≤ Subgroup.centralizer (A₀ : Set G) ⊓ fittingInG M := by
  refine le_inf ?_ (zdj M)
  intro z hz
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  obtain ⟨zc, hzc, hzc_eq⟩ := hz
  have hzc_eqG : (zc : G) = z := hzc_eq
  have hcomm :=
    congrArg Subtype.val (Subgroup.mem_center_iff.mp hzc ⟨y, hA₀F hy⟩)
  simpa [hzc_eqG] using hcomm
theorem zgk [Finite G]
 {M A₀ : Subgroup G} (hA₀F : A₀ ≤ fittingInG M) {q : ℕ} :
 q ∈ (Nat.card ↥(Subgroup.centralizer (A₀ : Set G) ⊓ fittingInG M)).primeFactors ↔
 q ∈ (Nat.card ↥(fittingInG M)).primeFactors := by
  constructor
  · intro hq
    exact Nat.primeFactors_mono
      (Subgroup.card_dvd_of_le
        (inf_le_right : Subgroup.centralizer (A₀ : Set G) ⊓ fittingInG M ≤ fittingInG M))
      Nat.card_pos.ne' hq
  · intro hqF
    have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hqF⟩
    have hqZ : q ∈ (Nat.card ↥(centerFittingInG M)).primeFactors :=
      zbc hqF
    exact Nat.primeFactors_mono
      (Subgroup.card_dvd_of_le (zei hA₀F))
      Nat.card_pos.ne' hqZ
theorem zq [Finite G]
 {M A₀ : Subgroup G} (hA₀F : A₀ ≤ fittingInG M) :
 Od.BG.Ch2.S07.primesOf
 (Subgroup.centralizer (A₀ : Set G) ⊓ fittingInG M) =
 Od.BG.Ch2.S07.primesOf (fittingInG M) := by
  ext q
  exact zgk hA₀F
def isMaxElemAbelianIn (p : ℕ) (A₀ H : Subgroup G) : Prop :=
  A₀.IsElementaryAbelian p ∧ A₀ ≤ H ∧
    ∀ B : Subgroup G, B.IsElementaryAbelian p → B ≤ H → A₀ ≤ B → B = A₀
theorem zbd {p : ℕ} {A₀ H : Subgroup G}
 (hA₀ : isMaxElemAbelianIn p A₀ H) :
 A₀ ≤ H :=
  hA₀.2.1
theorem zdl {p : ℕ} {M A₀ : Subgroup G}
 (hA₀ : isMaxElemAbelianIn p A₀ (fittingInG M)) :
 A₀ ≤ Subgroup.centralizer (A₀ : Set G) ⊓ fittingInG M := by
  refine le_inf ?_ (zbd hA₀)
  intro x hx
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  exact congrArg Subtype.val (hA₀.1.comm ⟨y, hy⟩ ⟨x, hx⟩)
theorem zcx
 [Finite G] {p : ℕ} [Fact p.Prime] {M A0 : Subgroup G}
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M)) :
 opiCoreInG ({p} : Set ℕ)ᶜ (fittingInG M) ≤
 opiCoreInG ({p} : Set ℕ)ᶜ (cFittingInG M A0) := by
  let K : Subgroup G := opiCoreInG ({p} : Set ℕ)ᶜ (fittingInG M)
  change K ≤ opiCoreInG ({p} : Set ℕ)ᶜ (cFittingInG M A0)
  have hzbfr : A0 ≤ opiCoreInG ({p} : Set ℕ) (fittingInG M) :=
    zv
      (zbg M) (zbd hA0)
      hA0.1.isPGroup
  have hzbcm : opiCoreInG ({p} : Set ℕ) (fittingInG M) ≤
      Subgroup.centralizer (K : Set G) := by
    dsimp [K]
    rw [← Subgroup.commutator_eq_bot_iff_le_centralizer]
    exact zhu ({p} : Set ℕ) (fittingInG M)
  have hzbfs : K ≤ Subgroup.centralizer (A0 : Set G) := by
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro a ha
    exact (Subgroup.mem_centralizer_iff.mp (hzbcm (hzbfr ha)) x hx).symm
  have hK_A : K ≤ cFittingInG M A0 := by
    refine le_inf hzbfs ?_
    dsimp [K]
    exact zk ({p} : Set ℕ)ᶜ (fittingInG M)
  have hzbiz : (K.subgroupOf (cFittingInG M A0)).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hK_A]
    have hztr : cFittingInG M A0 ≤ fittingInG M := by
      dsimp [cFittingInG]
      exact inf_le_right
    have hzbja : fittingInG M ≤ Subgroup.normalizer (K : Set G) := by
      dsimp [K]
      exact zh ({p} : Set ℕ)ᶜ (fittingInG M)
    exact hztr.trans hzbja
  have hK_pi : Subgroup.IsPiSubgroup ({p} : Set ℕ)ᶜ K := by
    dsimp [K]
    exact zb ({p} : Set ℕ)ᶜ (fittingInG M)
  exact zf hK_A hzbiz hK_pi
theorem zey
 {M A0 : Subgroup G} {x : G}
 (hxC : x ∈ Subgroup.centralizer (cFittingInG M A0 : Set G)) :
 cFittingInG M A0 ≤ Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M := by
  intro a haA
  have haA_saved : a ∈ cFittingInG M A0 := haA
  rw [cFittingInG, Subgroup.mem_inf] at haA
  refine ⟨?_, haA.2⟩
  refine Subgroup.mem_centralizer_iff.mpr ?_
  intro y hy
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  have hcomm_eq : (a : G) * x = x * (a : G) :=
    Subgroup.mem_centralizer_iff.mp hxC (a : G) haA_saved
  have hcomm : Commute (a : G) x := hcomm_eq
  exact (hcomm.symm.zpow_left n).eq
theorem zev
 {p : ℕ} {M A0 : Subgroup G} {x : G}
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hxC : x ∈ Subgroup.centralizer (cFittingInG M A0 : Set G)) :
 Subgroup.centralizer
 ((Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
 (fittingInG M) : Set ↥(fittingInG M))
 ≤ (Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M).subgroupOf
 (fittingInG M) := by
  let C : Subgroup G := Subgroup.centralizer (Subgroup.zpowers x : Set G) ⊓ fittingInG M
  have hzbdk : cFittingInG M A0 ≤ C := by
    dsimp [C]
    exact zey hxC
  have hA0A : A0 ≤ Subgroup.centralizer (A0 : Set G) ⊓ fittingInG M :=
    zdl hA0
  intro y hy
  rw [Subgroup.mem_subgroupOf]
  have hyA : (y : G) ∈ cFittingInG M A0 := by
    rw [cFittingInG, Subgroup.mem_inf]
    refine ⟨?_, y.2⟩
    refine Subgroup.mem_centralizer_iff.mpr ?_
    intro a0 ha0
    let a0F : ↥(fittingInG M) := ⟨a0, (hA0A ha0).2⟩
    have ha0C : a0F ∈ C.subgroupOf (fittingInG M) := by
      rw [Subgroup.mem_subgroupOf]
      exact hzbdk (by simpa [cFittingInG] using (hA0A ha0).1)
    have hcommF := Subgroup.mem_centralizer_iff.mp hy a0F ha0C
    exact congrArg Subtype.val hcommF
  exact hzbdk hyA
theorem zes [Finite G]
 {p : ℕ} {M A0 : Subgroup G} [Group.IsSolvable ↥M]
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hCentM : Subgroup.centralizer (cFittingInG M A0 : Set G) ≤ M) :
 Subgroup.IsPiSubgroup (Od.BG.Ch2.S07.primesOf (fittingInG M))
 (Subgroup.centralizer (cFittingInG M A0 : Set G)) :=
  zfp hCentM
    (fun hxC _hxpi =>
      zev hA0 hxC)
theorem zia {p : ℕ} {A₀ H B : Subgroup G}
 (hA₀ : isMaxElemAbelianIn p A₀ H) (hB : B.IsElementaryAbelian p) (hBH : B ≤ H)
 (hA₀B : A₀ ≤ B) :
 B = A₀ :=
  hA₀.2.2 B hB hBH hA₀B
theorem zgq [Finite G]
 {p : ℕ} [Fact p.Prime] {M A₀ : Subgroup G}
 (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hA₀ : isMaxElemAbelianIn p A₀ (fittingInG M)) :
 A₀ ≠ ⊥ := by
  intro hzbdl
  have hp_dvd : p ∣ Nat.card ↥(fittingInG M) := (Nat.mem_primeFactors.mp hp).2.1
  obtain ⟨x, hx_order⟩ :=
    exists_prime_orderOf_dvd_card' (G := ↥(fittingInG M)) p hp_dvd
  let B₀ : Subgroup ↥(fittingInG M) := Subgroup.zpowers x
  let B : Subgroup G := B₀.map (fittingInG M).subtype
  have hzya : Nat.card B = p := by
    rw [show B = B₀.map (fittingInG M).subtype from rfl,
      Subgroup.card_map_of_injective (fittingInG M).subtype_injective,
      show B₀ = Subgroup.zpowers x from rfl, Nat.card_zpowers, hx_order]
  have hzbpu : B.IsElementaryAbelian p := Subgroup.IsElementaryAbelian.zqx hzya
  have hzbpv : B ≤ fittingInG M := by
    exact Subgroup.map_subtype_le B₀
  have hzbmb : A₀ ≤ B := by
    rw [hzbdl]
    exact bot_le
  have hzbmc : B = A₀ :=
    zia hA₀ hzbpu hzbpv hzbmb
  have hzvc : B ≠ ⊥ := by
    intro hB_bot
    have hp_one : p = 1 := by
      rw [hB_bot, Subgroup.card_bot] at hzya
      exact hzya.symm
    exact (Fact.out : p.Prime).ne_one hp_one
  exact hzvc (hzbmc.trans hzbdl)
theorem zha [Finite G]
 {p : ℕ} [Fact p.Prime] {M A₀ : Subgroup G}
 (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hA₀ : isMaxElemAbelianIn p A₀ (fittingInG M)) :
 Subgroup.centralizer (A₀ : Set G) ⊓ fittingInG M ≠ ⊥ := by
  have hA₀_ne : A₀ ≠ ⊥ :=
    zgq hp hA₀
  have hA₀_le :
      A₀ ≤ Subgroup.centralizer (A₀ : Set G) ⊓ fittingInG M :=
    zdl hA₀
  intro hbot
  apply hA₀_ne
  exact le_bot_iff.mp (by simpa [hbot] using hA₀_le)
theorem zny (M A0 : Subgroup G) :
 A0.subgroupOf (Subgroup.centralizer (A0 : Set G) ⊓ fittingInG M) ≤
 Subgroup.center ↥(Subgroup.centralizer (A0 : Set G) ⊓ fittingInG M) := by
  let A : Subgroup G := Subgroup.centralizer (A0 : Set G) ⊓ fittingInG M
  change A0.subgroupOf A ≤ Subgroup.center ↥A
  intro x hx
  rw [Subgroup.mem_center_iff]
  intro y
  apply Subtype.ext
  rw [Subgroup.mem_subgroupOf] at hx
  have hycent : (y : G) ∈ Subgroup.centralizer (A0 : Set G) := y.2.1
  exact (Subgroup.mem_centralizer_iff.mp hycent (x : G) hx).symm
theorem zbw [Finite G]
 {p : ℕ} {M A0 : Subgroup G}
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hm : 3 ≤ rank ↥A0) :
 3 ≤ rank ↥(Subgroup.center ↥(Subgroup.centralizer (A0 : Set G) ⊓ fittingInG M)) := by
  let A : Subgroup G := Subgroup.centralizer (A0 : Set G) ⊓ fittingInG M
  have hA0A : A0 ≤ A := by
    dsimp [A]
    exact zdl hA0
  have hzwf : A0.subgroupOf A ≤ Subgroup.center ↥A := by
    dsimp [A]
    exact zny M A0
  have hsub_rank : rank ↥(A0.subgroupOf A) ≤ rank ↥(Subgroup.center ↥A) :=
    rank_le_of_injective (Subgroup.inclusion_injective hzwf)
  have hzxa : rank ↥A0 ≤ rank ↥(A0.subgroupOf A) :=
    rank_le_of_injective
      (f := (Subgroup.subgroupOfEquivOfLe hA0A).symm.toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hA0A).symm.injective
  exact hm.trans (hzxa.trans hsub_rank)
theorem zbo [Finite G] (hG : IsMinimalSimpleOdd G)
 {M L : Subgroup G} (hM : M ∈ maximalSubgroups G) (hLM : (L.subgroupOf M).Normal)
 (hLne : L ≠ ⊥) (hLleM : L ≤ M) :
 Subgroup.normalizer (L : Set G) = M := by
  have : IsSimpleGroup G := hG.simple
  have hMco : IsCoatom M := zcu.mp hM
  have hMleN : M ≤ Subgroup.normalizer (L : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hLleM).mp hLM
  have hNne : Subgroup.normalizer (L : Set G) ≠ ⊤ := by
    intro hNtop
    have hzbmd : L.Normal := Subgroup.normalizer_eq_top_iff.mp hNtop
    rcases hzbmd.eq_bot_or_eq_top with hLbot | hLtop
    · exact hLne hLbot
    · have htop_le_M : ⊤ ≤ M := by
        rw [← hLtop]
        exact hLleM
      exact hMco.lt_top.ne (eq_top_iff.mpr htop_le_M)
  have hNleM : Subgroup.normalizer (L : Set G) ≤ M :=
    (isCoatom_iff_ge_of_le.mp hMco).2 _ hNne hMleN
  exact le_antisymm hNleM hMleN
theorem zfx [Finite G]
 (hG : IsMinimalSimpleOdd G) {q : ℕ} [Fact q.Prime]
 {M Q : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hMQ : M ≤ Subgroup.normalizer (Q : Set G))
 (hQne : Q ≠ ⊥) (hQpi : Subgroup.IsPiSubgroup ({q} : Set ℕ) Q) :
 Q ≤ M := by
  by_contra hzbme
  have hMco : IsCoatom M := zcu.mp hM
  have hMQtop : M ⊔ Q = ⊤ := by
    rcases hMco.le_iff.mp (le_sup_left : M ≤ M ⊔ Q) with htop | hsup_eq
    · exact htop
    · exfalso
      apply hzbme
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
      Od.GroupTheory.zbj hQpi
    have hGp : IsPGroup q G :=
      (hQtop ▸ hQp : IsPGroup q ↥(⊤ : Subgroup G)).of_surjective
        (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toMonoidHom
        Subgroup.topEquiv.surjective
    have : Group.IsNilpotent G := hGp.isNilpotent
    exact hG.notSolvable inferInstance
theorem zu [Finite G]
 (hG : IsMinimalSimpleOdd G) {q : ℕ} {M : Subgroup G}
 (hM : M ∈ maximalSubgroups G) (hO_ne : za q M ≠ ⊥) :
 Subgroup.normalizer (za q M : Set G) = M :=
  zbo hG hM
    (zbh q M) hO_ne (zbz q M)
theorem zbt [Finite G]
 (hG : IsMinimalSimpleOdd G) {q : ℕ} {M B : Subgroup G}
 (hM : M ∈ maximalSubgroups G) (hO_ne : za q M ≠ ⊥)
 (hOB : za q M ≤ B) :
 Subgroup.centralizer (B : Set G) ≤ M := by
  have hcent_le_norm :
      Subgroup.centralizer (B : Set G) ≤
        Subgroup.normalizer (za q M : Set G) :=
    (Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr hOB)).trans
      (Subgroup.centralizer_le_normalizer (za q M : Set G))
  simpa [zu hG hM hO_ne]
    using hcent_le_norm
theorem zdz [Finite G]
 (hG : IsMinimalSimpleOdd G) {q : ℕ} [Fact q.Prime] {M B : Subgroup G}
 (hM : M ∈ maximalSubgroups G) (hq : q ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hOB : za q M ≤ B) :
 Subgroup.centralizer (B : Set G) ≤ M :=
  zbt hG hM
    (zg hq) hOB
theorem zgm [Finite G]
 (hG : IsMinimalSimpleOdd G) {q : ℕ} {M A₀ : Subgroup G}
 (hM : M ∈ maximalSubgroups G) (hA₀F : A₀ ≤ fittingInG M)
 (hO_ne : za q M ≠ ⊥) :
 Subgroup.centralizer ((Subgroup.centralizer (A₀ : Set G) ⊓ fittingInG M : Subgroup G) : Set G)
 ≤ M := by
  let A : Subgroup G := Subgroup.centralizer (A₀ : Set G) ⊓ fittingInG M
  have hzbpw : za q M ≤ A :=
    (zs q M).trans
      (zei hA₀F)
  have hcent_le_norm :
      Subgroup.centralizer (A : Set G) ≤
        Subgroup.normalizer (za q M : Set G) := by
    exact (Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr hzbpw)).trans
      (Subgroup.centralizer_le_normalizer (za q M : Set G))
  simpa [A, zu hG hM hO_ne]
    using hcent_le_norm
theorem zfy [Finite G]
 (hG : IsMinimalSimpleOdd G) {q : ℕ} [Fact q.Prime] {M A0 : Subgroup G}
 (hM : M ∈ maximalSubgroups G) (hA0F : A0 ≤ fittingInG M)
 (hq : q ∈ (Nat.card ↥(centerFittingInG M)).primeFactors) :
 Subgroup.centralizer ((Subgroup.centralizer (A0 : Set G) ⊓ fittingInG M : Subgroup G) : Set G)
 ≤ M :=
  zgm hG hM hA0F
    (zcn hq)
theorem zhg [Finite G]
 (hG : IsMinimalSimpleOdd G) {q : ℕ} [Fact q.Prime] {M A0 : Subgroup G}
 (hM : M ∈ maximalSubgroups G) (hA0F : A0 ≤ fittingInG M)
 (hq : q ∈ (Nat.card ↥(fittingInG M)).primeFactors) :
 Subgroup.centralizer ((Subgroup.centralizer (A0 : Set G) ⊓ fittingInG M : Subgroup G) : Set G)
 ≤ M :=
  zfy hG hM hA0F
    (zbc hq)
private theorem zgz {H : Type*} [Group H] [Finite H]
 {p : ℕ} [Fact p.Prime] (hHnot : ¬ IsPGroup p H) :
 ∃ q, q ∈ (Nat.card H).primeFactors ∧ q ≠ p := by
  by_contra h
  apply hHnot
  rw [IsPGroup.iff_card]
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' ?_⟩
  intro q hq_prime hq_dvd
  by_contra hq_ne
  exact h ⟨q, Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, Nat.card_pos.ne'⟩, hq_ne⟩
theorem zbs {H : Type*}
 [Group H] [Finite H] {p : ℕ} [Fact p.Prime]
 (hp : p ∈ (Nat.card H).primeFactors) (hHnot : ¬ IsPGroup p H) (q : ℕ) :
 ∃ r, r ∈ (Nat.card H).primeFactors ∧ r ≠ q := by
  by_cases hqp : q = p
  · obtain ⟨r, hr, hrp⟩ := zgz hHnot
    exact ⟨r, hr, fun hrq => hrp (hrq.trans hqp)⟩
  · exact ⟨p, hp, fun hpq => hqp hpq.symm⟩
theorem zeb [Finite G]
 (hG : IsMinimalSimpleOdd G) {p : ℕ} [Fact p.Prime] {M A0 : Subgroup G}
 (hM : M ∈ maximalSubgroups G) (hA0F : A0 ≤ fittingInG M)
 (hFnp : ¬ IsPGroup p ↥(fittingInG M)) :
 Subgroup.centralizer ((Subgroup.centralizer (A0 : Set G) ⊓ fittingInG M : Subgroup G) : Set G)
 ≤ M := by
  obtain ⟨q, hqF, _⟩ := zgz hFnp
  have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hqF⟩
  exact zhg hG hM hA0F hqF
theorem zbl [Finite G]
 (hG : IsMinimalSimpleOdd G) {p : ℕ} [Fact p.Prime] {M A0 : Subgroup G}
 (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hFnp : ¬ IsPGroup p ↥(fittingInG M)) :
 Subgroup.IsPiSubgroup (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))
 (Subgroup.centralizer (cFittingInG M A0 : Set G)) := by
  have : Group.IsSolvable ↥M := hG.zcl hM
  have hA0F : A0 ≤ fittingInG M := zbd hA0
  have hzrd :
      Od.BG.Ch2.S07.primesOf (cFittingInG M A0) =
        Od.BG.Ch2.S07.primesOf (fittingInG M) := by
    dsimp [cFittingInG]
    exact zq hA0F
  have hCentM : Subgroup.centralizer (cFittingInG M A0 : Set G) ≤ M :=
    zeb hG hM hA0F hFnp
  rw [hzrd]
  exact zes hA0 hCentM
theorem zjo [Finite G]
 (hG : IsMinimalSimpleOdd G) {p : ℕ} [Fact p.Prime] {M A0 : Subgroup G}
 (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hFnp : ¬ IsPGroup p ↥(fittingInG M)) :
 Od.BG.Ch2.S07.kSubgroup (cFittingInG M A0) = ⊥ :=
  Od.BG.Ch2.S07.zex
    (zbl hG hM hA0 hFnp)
theorem zgy [Finite G] {π : Set ℕ}
 {A H X Y : Subgroup G} (hHpi : Subgroup.IsPiSubgroup π H)
 (hY : Y ∈ hInvariant X A πᶜ) :
 Y ⊓ H = ⊥ := by
  have hHY : H ⊓ Y = ⊥ :=
    zdx hHpi (zmc hY)
  simpa [inf_comm] using hHY
theorem zfn [Finite G]
 {A X Y : Subgroup G}
 (hCpi : Subgroup.IsPiSubgroup (Od.BG.Ch2.S07.primesOf A)
 (Subgroup.centralizer (A : Set G)))
 (hY : Y ∈ hInvariant X A (Od.BG.Ch2.S07.primesOf A)ᶜ) :
 Y ⊓ Subgroup.centralizer (A : Set G) = ⊥ :=
  zgy hCpi hY
theorem zgb [Finite G]
 (hG : IsMinimalSimpleOdd G) {p : ℕ} [Fact p.Prime] {M A0 X Y : Subgroup G}
 (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hFnp : ¬ IsPGroup p ↥(fittingInG M))
 (hY : Y ∈ hInvariant X (cFittingInG M A0)
 (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ) :
 Y ⊓ Subgroup.centralizer (cFittingInG M A0 : Set G) = ⊥ :=
  zfn
    (zbl hG hM hA0 hFnp) hY
theorem zja [Finite G]
 {p : ℕ} {M A0 X Y : Subgroup G}
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hY : Y ∈ hInvariant X (cFittingInG M A0)
 (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ) :
 Y ⊓ fittingInG M = ⊥ := by
  have hA0F : A0 ≤ fittingInG M := zbd hA0
  have hzrd :
      Od.BG.Ch2.S07.primesOf (cFittingInG M A0) =
        Od.BG.Ch2.S07.primesOf (fittingInG M) := by
    dsimp [cFittingInG]
    exact zq hA0F
  have hFpi : Subgroup.IsPiSubgroup
      (Od.BG.Ch2.S07.primesOf (cFittingInG M A0)) (fittingInG M) := by
    rw [hzrd]
    intro r hr
    simpa [Od.BG.Ch2.S07.primesOf] using hr
  exact zgy hFpi hY
theorem zdd
 [Finite G] (hG : IsMinimalSimpleOdd G) {p q : ℕ} [Fact q.Prime]
 {M A0 X Y : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hq : q ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hY : Y ∈ hInvariant X (cFittingInG M A0)
 (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ) :
 Subgroup.centralizer (za q M : Set G) ⊓ Y ≤
 Subgroup.centralizer (cFittingInG M A0 : Set G) := by
  let A : Subgroup G := cFittingInG M A0
  let C : Subgroup G := Subgroup.centralizer (za q M : Set G) ⊓ Y
  change C ≤ Subgroup.centralizer (A : Set G)
  rw [← Subgroup.commutator_eq_bot_iff_le_centralizer]
  have hzbpx : C ≤ M := by
    dsimp [C]
    exact inf_le_left.trans
      (zdz
        hG hM hq le_rfl)
  have hztr : A ≤ fittingInG M := by
    dsimp [A, cFittingInG]
    exact inf_le_right
  have hzvb : M ≤ Subgroup.normalizer (fittingInG M : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer (zba M)).mp
      (zgs M)
  have hzbjb : C ≤ Subgroup.normalizer (fittingInG M : Set G) :=
    hzbpx.trans hzvb
  have hcomm_le_Y : ⁅C, A⁆ ≤ Y := by
    have hYA : ⁅Y, A⁆ ≤ Y :=
      Od.Isaacs.Ch04.zbi (zlq hY)
    exact (Subgroup.commutator_mono (by dsimp [C]; exact inf_le_right) le_rfl).trans hYA
  have hcomm_le_F : ⁅C, A⁆ ≤ fittingInG M := by
    rw [Subgroup.commutator_comm C A]
    exact (Subgroup.commutator_mono hztr le_rfl).trans
      (Od.Isaacs.Ch04.zbi hzbjb)
  have hcomm_le_YF : ⁅C, A⁆ ≤ Y ⊓ fittingInG M := by
    intro x hx
    exact ⟨hcomm_le_Y hx, hcomm_le_F hx⟩
  exact le_bot_iff.mp (by
    rw [← zja hA0 hY]
    exact hcomm_le_YF)
theorem zeg
 [Finite G] (hG : IsMinimalSimpleOdd G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
 {M A0 X Y : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hFnp : ¬ IsPGroup p ↥(fittingInG M))
 (hq : q ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hY : Y ∈ hInvariant X (cFittingInG M A0)
 (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ) :
 Subgroup.centralizer (za q M : Set G) ⊓ Y = ⊥ := by
  have hzbft :=
    zdd
      hG hM hA0 hq hY
  have hzbcn :=
    zgb hG hM hA0 hFnp hY
  exact le_bot_iff.mp (by
    rw [← hzbcn]
    exact le_inf inf_le_right hzbft)
theorem zim [Finite G]
 {B Y : Subgroup G} [Group.IsSolvable ↥B] (hBY : B ≤ Subgroup.normalizer Y)
 (hcop : Nat.Coprime (Nat.card ↥B) (Nat.card ↥Y))
 (hfixed : Y ⊓ Subgroup.centralizer (B : Set G) = ⊥) :
 Y ≤ ⁅B, Y⁆ := by
  classical
  have hY_inv : Ch03.IsAInvariant (Od.BG.Ch2.S07.conjAction B) Y :=
    Od.BG.Ch2.S07.zbb.mpr hBY
  have htop := Od.Isaacs.Ch04.zge
    (φ := hY_inv.restrict) hcop (Or.inl inferInstance)
  rw [← Subgroup.subgroupOf_eq_top, eq_top_iff, ← htop, sup_le_iff]
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [Subgroup.mem_subgroupOf]
    have hx_fixed : (x : G) ∈ Y ⊓ Subgroup.centralizer (B : Set G) := by
      refine Subgroup.mem_inf.mpr ⟨x.2, ?_⟩
      rw [Subgroup.mem_centralizer_iff]
      intro b hb
      have hval := congrArg Subtype.val
        (Subgroup.zo.mp hx ⟨b, hb⟩)
      rw [Ch03.IsAInvariant.zbe] at hval
      simp only [Od.BG.Ch2.S07.conjAction, MonoidHom.comp_apply,
        Subgroup.coe_subtype, MulAut.conj_apply] at hval
      exact mul_inv_eq_iff_eq_mul.mp hval
    have hx_one : (x : G) = 1 := by
      simpa [hfixed] using hx_fixed
    rw [hx_one]
    exact Subgroup.one_mem _
  · rw [Od.Isaacs.Ch04.zmd]
    intro a g
    rw [Subgroup.mem_subgroupOf]
    have hgen : (((hY_inv.restrict a) g * g⁻¹ : ↥Y) : G)
        = (a : G) * (g : G) * (a : G)⁻¹ * (g : G)⁻¹ := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Ch03.IsAInvariant.zbe]
      simp only [Od.BG.Ch2.S07.conjAction, MonoidHom.comp_apply,
        Subgroup.coe_subtype, MulAut.conj_apply]
    rw [hgen]
    exact Subgroup.commutator_mem_commutator a.2 g.2
theorem zmn (q : ℕ) (M : Subgroup G) :
 Group.IsSolvable ↥(za q M) := by
  have : IsMulCommutative ↥(centerFittingInG M) := zif M
  exact Group.isSolvable_of_comm fun a b => by
    apply Subtype.ext
    exact setLike_mul_comm
      (zs q M a.2)
      (zs q M b.2)
theorem zt {p q : ℕ} {M A0 : Subgroup G}
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M)) :
 za q M ≤ cFittingInG M A0 :=
  (zs q M).trans
    (zei (zbd hA0))
theorem zgf
 [Finite G] {p q : ℕ} {M A0 : Subgroup G}
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M)) :
 za q M ≤ opiCoreInG ({q} : Set ℕ) (cFittingInG M A0) := by
  have hBA : za q M ≤ cFittingInG M A0 :=
    zt (q := q) hA0
  have hBnorm : ((za q M).subgroupOf (cFittingInG M A0)).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hBA]
    have hzts : cFittingInG M A0 ≤ M := by
      dsimp [cFittingInG]
      exact inf_le_right.trans (zba M)
    have hzvd : M ≤ Subgroup.normalizer (za q M : Set G) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer (zbz q M)).mp
        (zbh q M)
    exact hzts.trans hzvd
  have hBpi_q : Subgroup.IsPiSubgroup ({q} : Set ℕ) (za q M) := by
    dsimp [za]
    exact zb ({q} : Set ℕ) (centerFittingInG M)
  exact zf hBA hBnorm hBpi_q
theorem zee
 [Finite G] {p q r : ℕ} {M A0 : Subgroup G}
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M)) (hqr : q ≠ r) :
 za r M ≤ opiCoreInG ({q} : Set ℕ)ᶜ (cFittingInG M A0) := by
  have hBA : za r M ≤ cFittingInG M A0 :=
    zt (q := r) hA0
  have hBnorm : ((za r M).subgroupOf (cFittingInG M A0)).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hBA]
    have hzts : cFittingInG M A0 ≤ M := by
      dsimp [cFittingInG]
      exact inf_le_right.trans (zba M)
    have hzvd : M ≤ Subgroup.normalizer (za r M : Set G) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer (zbz r M)).mp
        (zbh r M)
    exact hzts.trans hzvd
  have hBpi_r : Subgroup.IsPiSubgroup ({r} : Set ℕ) (za r M) := by
    dsimp [za]
    exact zb ({r} : Set ℕ) (centerFittingInG M)
  have hzbco : Subgroup.IsPiSubgroup ({q} : Set ℕ)ᶜ (za r M) := by
    refine hBpi_r.mono ?_
    intro s hs hsq
    rw [Set.mem_singleton_iff] at hs hsq
    exact hqr (hsq.symm.trans hs)
  exact zf hBA hBnorm hzbco
theorem zeq
 [Finite G] (hG : IsMinimalSimpleOdd G) {p q r : ℕ} {M A0 : Subgroup G}
 (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hr : r ∈ (Nat.card ↥(fittingInG M)).primeFactors) (hqr : q ≠ r) :
 Subgroup.centralizer (opiCoreInG ({q} : Set ℕ)ᶜ (cFittingInG M A0) : Set G) ≤ M := by
  have : Fact r.Prime := ⟨Nat.prime_of_mem_primeFactors hr⟩
  exact zbt hG hM
    (zg hr)
    (zee hA0 hqr)
theorem zdi
 [Finite G] (hG : IsMinimalSimpleOdd G) {p q : ℕ} [Fact p.Prime]
 {M A0 : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hFnp : ¬ IsPGroup p ↥(fittingInG M))
 (_hq : q ∈ (Nat.card ↥(fittingInG M)).primeFactors) :
 Subgroup.centralizer (opiCoreInG ({q} : Set ℕ)ᶜ (cFittingInG M A0) : Set G) ≤ M := by
  obtain ⟨r, hr, hrq⟩ :=
    zbs
      (H := ↥(fittingInG M)) hp hFnp q
  exact zeq
    hG hM hA0 hr (fun hqr => hrq hqr.symm)
theorem zco
 [Finite G] (hG : IsMinimalSimpleOdd G) {p q : ℕ} [Fact p.Prime]
 {M A0 H : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hFnp : ¬ IsPGroup p ↥(fittingInG M))
 (hq : q ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hcore : opiCoreInG ({q} : Set ℕ)ᶜ (cFittingInG M A0) ≤
 opiCoreInG ({q} : Set ℕ)ᶜ H) :
 opiCoreInG ({q} : Set ℕ) (fittingInG H) ≤ M := by
  have hcent :
      opiCoreInG ({q} : Set ℕ) (fittingInG H) ≤
        Subgroup.centralizer
          (opiCoreInG ({q} : Set ℕ)ᶜ (cFittingInG M A0) : Set G) :=
    zbk ({q} : Set ℕ) hcore
  exact hcent.trans
    (zdi
      hG hM hp hA0 hFnp hq)
theorem zhx
 {p q : ℕ} {M A0 X Y : Subgroup G}
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hY : Y ∈ hInvariant X (cFittingInG M A0)
 (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ) :
 za q M ≤ Subgroup.normalizer Y :=
  (zt (q := q) hA0).trans
    (zlq hY)
end Od.BG.Ch2.S08
end
section
namespace Od.BG.Ch2.S08
open Od.GroupTheory
open Od.Isaacs
open scoped Pointwise
variable {G : Type*} [Group G]
theorem zgv [Finite G]
 {p q : ℕ} [Fact q.Prime] {M A0 : Subgroup G}
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hq : q ∈ (Nat.card ↥(fittingInG M)).primeFactors) :
 Subgroup.IsPiSubgroup (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))
 (za q M) := by
  have hA0F : A0 ≤ fittingInG M := zbd hA0
  have hzrd :
      Od.BG.Ch2.S07.primesOf (cFittingInG M A0) =
        Od.BG.Ch2.S07.primesOf (fittingInG M) := by
    dsimp [cFittingInG]
    exact zq hA0F
  have hBq : Subgroup.IsPiSubgroup ({q} : Set ℕ) (za q M) := by
    dsimp [za]
    exact zb ({q} : Set ℕ) (centerFittingInG M)
  intro r hr
  have hrq : r ∈ ({q} : Set ℕ) := hBq r hr
  rw [Set.mem_singleton_iff] at hrq
  rw [hrq, hzrd]
  simpa [Od.BG.Ch2.S07.primesOf] using hq
theorem ziq [Finite G]
 {p q : ℕ} [Fact q.Prime] {M A0 X Y : Subgroup G}
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hq : q ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hY : Y ∈ hInvariant X (cFittingInG M A0)
 (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ) :
 Nat.Coprime (Nat.card ↥(za q M)) (Nat.card ↥Y) :=
  zbf
    (zgv hA0 hq)
    (zmc hY)
theorem zfo
 [Finite G] (hG : IsMinimalSimpleOdd G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
 {M A0 X Y : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hFnp : ¬ IsPGroup p ↥(fittingInG M))
 (hq : q ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hY : Y ∈ hInvariant X (cFittingInG M A0)
 (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ) :
 Y ≤ ⁅za q M, Y⁆ := by
  have hfixed : Y ⊓
      Subgroup.centralizer (za q M : Set G) = ⊥ := by
    simpa [inf_comm] using
      zeg
        hG hM hA0 hFnp hq hY
  have : Group.IsSolvable ↥(za q M) :=
    zmn q M
  exact zim
    (zhx (q := q) hA0 hY)
    (ziq hA0 hq hY) hfixed
theorem zw
 [Finite G] {q : ℕ} [Fact q.Prime] {R X : Subgroup G}
 (hRX : R ≤ X) (hRpi : Subgroup.IsPiSubgroup ({q} : Set ℕ) R) :
 opiCoreInG ({q} : Set ℕ)ᶜ (Subgroup.normalizer (R : Set G) ⊓ X) ≤
 opiCoreInG ({q} : Set ℕ)ᶜ (Subgroup.centralizer (R : Set G) ⊓ X) := by
  let N : Subgroup G := Subgroup.normalizer (R : Set G) ⊓ X
  let C : Subgroup G := Subgroup.centralizer (R : Set G) ⊓ X
  let K : Subgroup G := opiCoreInG ({q} : Set ℕ)ᶜ N
  have hKN : K ≤ N := zk ({q} : Set ℕ)ᶜ N
  have hKX : K ≤ X := hKN.trans inf_le_right
  have hzbjc : K ≤ Subgroup.normalizer (R : Set G) := hKN.trans inf_le_left
  have hRN : R ≤ N := by
    intro r hr
    exact ⟨Subgroup.le_normalizer hr, hRX hr⟩
  have hzyx : N ≤ Subgroup.normalizer (K : Set G) := by
    dsimp [K]
    exact zh ({q} : Set ℕ)ᶜ N
  have hzbjd : R ≤ Subgroup.normalizer (K : Set G) := hRN.trans hzyx
  have hcomm_le_K : ⁅K, R⁆ ≤ K :=
    Od.Isaacs.Ch04.zbi hzbjd
  have hcomm_le_R : ⁅K, R⁆ ≤ R := by
    rw [Subgroup.commutator_comm K R]
    exact Od.Isaacs.Ch04.zbi hzbjc
  have hKpi : Subgroup.IsPiSubgroup ({q} : Set ℕ)ᶜ K := by
    dsimp [K]
    exact zb ({q} : Set ℕ)ᶜ N
  have hcomm_pi : Subgroup.IsPiSubgroup ({q} : Set ℕ)ᶜ ⁅K, R⁆ := by
    intro s hs
    exact hKpi s
      (Nat.primeFactors_mono (Subgroup.card_dvd_of_le hcomm_le_K) Nat.card_pos.ne' hs)
  have hcomm_bot : ⁅K, R⁆ = ⊥ :=
    zr hcomm_le_R hRpi hcomm_pi
  have hzbpy : K ≤ Subgroup.centralizer (R : Set G) := by
    rw [← Subgroup.commutator_eq_bot_iff_le_centralizer]
    exact hcomm_bot
  have hKC : K ≤ C := by
    intro x hx
    exact ⟨hzbpy hx, hKX hx⟩
  have hzbpz : C ≤ N := by
    intro x hx
    exact ⟨Subgroup.centralizer_le_normalizer (R : Set G) hx.1, hx.2⟩
  have hzbqa : (K.subgroupOf C).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hKC]
    exact hzbpz.trans hzyx
  exact zf hKC hzbqa hKpi
theorem zbn
 [Finite G] (hG : IsMinimalSimpleOdd G) {p q r : ℕ}
 [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] {M A0 X : Subgroup G}
 (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hXsolv : Group.IsSolvable ↥X)
 (hAX : cFittingInG M A0 ≤ X)
 (hq : q ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hr : r ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hqr : q ≠ r) :
 za r M ≤ opiCoreInG ({q} : Set ℕ)ᶜ X := by
  let Rq : Subgroup G := za q M
  let Br : Subgroup G := za r M
  let Nq : Subgroup G := Subgroup.normalizer (Rq : Set G) ⊓ X
  have hRqX : Rq ≤ X :=
    (zt (q := q) hA0).trans hAX
  have hBrX : Br ≤ X :=
    (zt (q := r) hA0).trans hAX
  have hRqpi : Subgroup.IsPiSubgroup ({q} : Set ℕ) Rq := by
    dsimp [Rq, za]
    exact zb ({q} : Set ℕ) (centerFittingInG M)
  have hzbqb : Subgroup.IsPiSubgroup ({r} : Set ℕ) Br := by
    dsimp [Br, za]
    exact zb ({r} : Set ℕ) (centerFittingInG M)
  have hzbav : Subgroup.IsPiSubgroup ({q} : Set ℕ)ᶜ Br := by
    refine hzbqb.mono ?_
    intro s hs hsq
    rw [Set.mem_singleton_iff] at hs hsq
    exact hqr (hsq.symm.trans hs)
  have hzuh : Subgroup.normalizer (Rq : Set G) = M := by
    dsimp [Rq]
    exact zu hG hM
      (zg hq)
  have hBrNq : Br ≤ Nq := by
    refine le_inf ?_ hBrX
    intro x hx
    simpa [hzuh] using zbz r M hx
  have hzbje : (Br.subgroupOf Nq).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hBrNq]
    have hzui : Nq ≤ M := by
      intro x hx
      simpa [hzuh] using hx.1
    have hzzj : Subgroup.normalizer (Br : Set G) = M := by
      dsimp [Br]
      exact zu hG hM
        (zg hr)
    have hzbfu : M ≤ Subgroup.normalizer (Br : Set G) := by
      rw [hzzj]
    exact hzui.trans hzbfu
  have hzyb : Br ≤ opiCoreInG ({q} : Set ℕ)ᶜ Nq :=
    zf hBrNq hzbje hzbav
  have hcore_Nq_le_core_CX :
      opiCoreInG ({q} : Set ℕ)ᶜ Nq ≤
        opiCoreInG ({q} : Set ℕ)ᶜ (Subgroup.centralizer (Rq : Set G) ⊓ X) := by
    dsimp [Nq]
    exact zw hRqX hRqpi
  have hRqP : IsPGroup q ↥Rq :=
    Od.GroupTheory.zbj hRqpi
  have hcore_CX_le_core_X :
      opiCoreInG ({q} : Set ℕ)ᶜ (Subgroup.centralizer (Rq : Set G) ⊓ X) ≤
        opiCoreInG ({q} : Set ℕ)ᶜ X :=
    Od.BG.Ch2.S07.zbx hXsolv hRqX hRqP
  exact hzyb.trans (hcore_Nq_le_core_CX.trans hcore_CX_le_core_X)
theorem zbu
 [Finite G] (hG : IsMinimalSimpleOdd G) {p q r : ℕ}
 [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] {M A0 X : Subgroup G}
 (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hXsolv : Group.IsSolvable ↥X)
 (hAX : cFittingInG M A0 ≤ X)
 (hq : q ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hqr : q ≠ r) :
 opiCoreInG ({r} : Set ℕ) (cFittingInG M A0) ≤ opiCoreInG ({q} : Set ℕ)ᶜ X := by
  let Rq : Subgroup G := za q M
  let Ar : Subgroup G := opiCoreInG ({r} : Set ℕ) (cFittingInG M A0)
  let Nq : Subgroup G := Subgroup.normalizer (Rq : Set G) ⊓ X
  have hRqX : Rq ≤ X :=
    (zt (q := q) hA0).trans hAX
  have hRqpi : Subgroup.IsPiSubgroup ({q} : Set ℕ) Rq := by
    dsimp [Rq, za]
    exact zb ({q} : Set ℕ) (centerFittingInG M)
  have hzuh : Subgroup.normalizer (Rq : Set G) = M := by
    dsimp [Rq]
    exact zu hG hM
      (zg hq)
  have hzui : Nq ≤ M := by
    intro x hx
    simpa [hzuh] using hx.1
  have hArX : Ar ≤ X :=
    (zk ({r} : Set ℕ) (cFittingInG M A0)).trans hAX
  have hArF : Ar ≤ fittingInG M := by
    dsimp [Ar]
    exact zcj.trans
      (zk ({r} : Set ℕ) (fittingInG M))
  have hzbcp : Ar ≤ Subgroup.centralizer (Rq : Set G) := by
    intro x hx
    have hxF : x ∈ fittingInG M := hArF hx
    have hxC := zjr M hxF
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    exact Subgroup.mem_centralizer_iff.mp hxC y
      (zs q M hy)
  have hArNq : Ar ≤ Nq := by
    refine le_inf ?_ hArX
    exact hzbcp.trans (Subgroup.centralizer_le_normalizer (Rq : Set G))
  let L : Subgroup G := opiCoreInG ({q} : Set ℕ)ᶜ M ⊓ Nq
  have hArOqM : Ar ≤ opiCoreInG ({q} : Set ℕ)ᶜ M := by
    dsimp [Ar]
    exact zde
      hqr
  have hArL : Ar ≤ L := le_inf hArOqM hArNq
  have hLNq : L ≤ Nq := inf_le_right
  have hLnorm : (L.subgroupOf Nq).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hLNq]
    intro x hx
    rw [Subgroup.mem_normalizer_iff]
    intro y
    constructor
    · intro hy
      have hyInf : y ∈ opiCoreInG ({q} : Set ℕ)ᶜ M ⊓ Nq := by simpa [L] using hy
      have hxM : x ∈ M := hzui hx
      have hnormO :=
        Subgroup.mem_normalizer_iff.mp
          (zh ({q} : Set ℕ)ᶜ M hxM) y
      have hnormN := Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer hx) y
      simpa [L] using Subgroup.mem_inf.mpr ⟨hnormO.mp hyInf.1, hnormN.mp hyInf.2⟩
    · intro hy
      have hyInf : x * y * x⁻¹ ∈ opiCoreInG ({q} : Set ℕ)ᶜ M ⊓ Nq := by
        simpa [L] using hy
      have hxM : x ∈ M := hzui hx
      have hnormO :=
        Subgroup.mem_normalizer_iff.mp
          (zh ({q} : Set ℕ)ᶜ M hxM) y
      have hnormN := Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer hx) y
      simpa [L] using Subgroup.mem_inf.mpr ⟨hnormO.mpr hyInf.1, hnormN.mpr hyInf.2⟩
  have hLpi : Subgroup.IsPiSubgroup ({q} : Set ℕ)ᶜ L := by
    intro s hs
    exact zb ({q} : Set ℕ)ᶜ M s
      (Nat.primeFactors_mono (Subgroup.card_dvd_of_le (inf_le_left : L ≤ _))
        Nat.card_pos.ne' hs)
  have hzbfv : L ≤ opiCoreInG ({q} : Set ℕ)ᶜ Nq :=
    zf hLNq hLnorm hLpi
  have hzbcq : Ar ≤ opiCoreInG ({q} : Set ℕ)ᶜ Nq := hArL.trans hzbfv
  have hcore_Nq_le_core_CX :
      opiCoreInG ({q} : Set ℕ)ᶜ Nq ≤
        opiCoreInG ({q} : Set ℕ)ᶜ (Subgroup.centralizer (Rq : Set G) ⊓ X) := by
    dsimp [Nq]
    exact zw hRqX hRqpi
  have hRqP : IsPGroup q ↥Rq :=
    Od.GroupTheory.zbj hRqpi
  have hcore_CX_le_core_X :
      opiCoreInG ({q} : Set ℕ)ᶜ (Subgroup.centralizer (Rq : Set G) ⊓ X) ≤
        opiCoreInG ({q} : Set ℕ)ᶜ X :=
    Od.BG.Ch2.S07.zbx hXsolv hRqX hRqP
  exact hzbcq.trans (hcore_Nq_le_core_CX.trans hcore_CX_le_core_X)
theorem zbv
 [Finite G] (hG : IsMinimalSimpleOdd G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
 {M A0 H : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hHsolv : Group.IsSolvable ↥H)
 (hAH : cFittingInG M A0 ≤ H)
 (hq : q ∈ (Nat.card ↥(fittingInG M)).primeFactors) :
 opiCoreInG ({q} : Set ℕ)ᶜ (cFittingInG M A0) ≤ opiCoreInG ({q} : Set ℕ)ᶜ H := by
  let A : Subgroup G := cFittingInG M A0
  let K : Subgroup G := opiCoreInG ({q} : Set ℕ)ᶜ A
  have hztr : A ≤ fittingInG M := by
    dsimp [A, cFittingInG]
    exact inf_le_right
  have hzbdm : Group.IsNilpotent ↥A := by
    have : Group.IsNilpotent ↥(fittingInG M) := zbg M
    exact Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hztr)
  have hzyc : Group.IsNilpotent ↥K := by
    have hK_A : K ≤ A := by
      dsimp [K]
      exact zk ({q} : Set ℕ)ᶜ A
    have : Group.IsNilpotent ↥A := hzbdm
    exact Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hK_A)
  refine zhe hzyc ?_
  intro r
  have : Fact (r : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors r.2⟩
  let S : Subgroup G := ((default : Sylow (r : ℕ) ↥K) : Subgroup ↥K).map K.subtype
  have hzyd : S ≤ K := by
    dsimp [S]
    exact Subgroup.map_subtype_le _
  have hzbqc : S ≤ A := hzyd.trans (by
    dsimp [K]
    exact zk ({q} : Set ℕ)ᶜ A)
  have hS_p : IsPGroup (r : ℕ) ↥S := by
    dsimp [S]
    exact (default : Sylow (r : ℕ) ↥K).isPGroup'.map K.subtype
  have hzbjf : S ≤ opiCoreInG ({(r : ℕ)} : Set ℕ) A :=
    zv hzbdm hzbqc hS_p
  have hr_not_q : q ≠ (r : ℕ) := by
    have hKpi : Subgroup.IsPiSubgroup ({q} : Set ℕ)ᶜ K := by
      dsimp [K]
      exact zb ({q} : Set ℕ)ᶜ A
    have hrcomp : (r : ℕ) ∈ ({q} : Set ℕ)ᶜ := hKpi (r : ℕ) r.2
    intro hqr
    exact hrcomp (by simp [hqr])
  exact hzbjf.trans (by
    dsimp [A]
    exact zbu
      hG hM hA0 hHsolv hAH hq hr_not_q)
theorem zck
 [Finite G] (hG : IsMinimalSimpleOdd G) {p : ℕ} [Fact p.Prime]
 {M A0 H : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hHsolv : Group.IsSolvable ↥H)
 (hAH : cFittingInG M A0 ≤ H)
 (hzrd : Od.BG.Ch2.S07.primesOf (fittingInG H) =
 Od.BG.Ch2.S07.primesOf (fittingInG M)) :
 opiCoreInG ({p} : Set ℕ) (cFittingInG M A0) ≤
 Subgroup.centralizer (opiCoreInG ({p} : Set ℕ)ᶜ (fittingInG H) : Set G) := by
  let Ap : Subgroup G := opiCoreInG ({p} : Set ℕ) (cFittingInG M A0)
  let K : Subgroup G := opiCoreInG ({p} : Set ℕ)ᶜ (fittingInG H)
  have hzzk : K ≤ Subgroup.centralizer (Ap : Set G) := by
    have hzwg : K ≤ fittingInG H := by
      dsimp [K]
      exact zk ({p} : Set ℕ)ᶜ (fittingInG H)
    have hzyc : Group.IsNilpotent ↥K := by
      have : Group.IsNilpotent ↥(fittingInG H) := zbg H
      exact Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hzwg)
    refine zhe hzyc ?_
    intro r
    have : Fact (r : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors r.2⟩
    let S : Subgroup G := ((default : Sylow (r : ℕ) ↥K) : Subgroup ↥K).map K.subtype
    have hzyd : S ≤ K := by
      dsimp [S]
      exact Subgroup.map_subtype_le _
    have hzbmf : S ≤ fittingInG H := hzyd.trans hzwg
    have hS_p : IsPGroup (r : ℕ) ↥S := by
      dsimp [S]
      exact (default : Sylow (r : ℕ) ↥K).isPGroup'.map K.subtype
    have hzbfw : S ≤ opiCoreInG ({(r : ℕ)} : Set ℕ) (fittingInG H) :=
      zv
        (zbg H) hzbmf hS_p
    have hrFH : (r : ℕ) ∈ (Nat.card ↥(fittingInG H)).primeFactors :=
      Nat.primeFactors_mono (Subgroup.card_dvd_of_le hzwg) Nat.card_pos.ne' r.2
    have hrFM_primes : (r : ℕ) ∈ Od.BG.Ch2.S07.primesOf (fittingInG M) := by
      rw [← hzrd]
      exact hrFH
    have hKpi : Subgroup.IsPiSubgroup ({p} : Set ℕ)ᶜ K := by
      dsimp [K]
      exact zb ({p} : Set ℕ)ᶜ (fittingInG H)
    have hr_not_p : (r : ℕ) ≠ p := by
      have hrcomp : (r : ℕ) ∈ ({p} : Set ℕ)ᶜ := hKpi (r : ℕ) r.2
      intro hrp
      exact hrcomp (by simp [hrp])
    have hzwh : Ap ≤ opiCoreInG ({(r : ℕ)} : Set ℕ)ᶜ H := by
      dsimp [Ap]
      exact zbu
        (p := p) (q := (r : ℕ)) (r := p) hG hM hA0 hHsolv hAH hrFM_primes hr_not_p
    have hzzl :
        opiCoreInG ({(r : ℕ)} : Set ℕ) (fittingInG H) ≤
          Subgroup.centralizer (Ap : Set G) :=
      zbk
        ({(r : ℕ)} : Set ℕ) hzwh
    exact hzbfw.trans hzzl
  change Ap ≤ Subgroup.centralizer (K : Set G)
  intro x hx
  refine Subgroup.mem_centralizer_iff.mpr ?_
  intro y hy
  exact (Subgroup.mem_centralizer_iff.mp (hzzk hy) x hx).symm
theorem zdm
 [Finite G] (hG : IsMinimalSimpleOdd G) {p : ℕ} [Fact p.Prime]
 {M A0 H : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hHsolv : Group.IsSolvable ↥H)
 (hAH : cFittingInG M A0 ≤ H)
 (hzrd : Od.BG.Ch2.S07.primesOf (fittingInG H) =
 Od.BG.Ch2.S07.primesOf (fittingInG M)) :
 opiCoreInG ({p} : Set ℕ) (cFittingInG M A0) ≤
 Subgroup.centralizer (opiCoreInG ({p} : Set ℕ)ᶜ H : Set G) := by
  let Ap : Subgroup G := opiCoreInG ({p} : Set ℕ) (cFittingInG M A0)
  let N : Subgroup G := opiCoreInG ({p} : Set ℕ)ᶜ H
  change Ap ≤ Subgroup.centralizer (N : Set G)
  have hN_H : N ≤ H := by
    dsimp [N]
    exact zk ({p} : Set ℕ)ᶜ H
  have hzth : H ≤ Subgroup.normalizer (N : Set G) := by
    dsimp [N]
    exact zh ({p} : Set ℕ)ᶜ H
  have hzbcr : Ap ≤ Subgroup.centralizer (fittingInG N : Set G) := by
    have hzbaw : Ap ≤
        Subgroup.centralizer (opiCoreInG ({p} : Set ℕ)ᶜ (fittingInG H) : Set G) := by
      dsimp [Ap]
      exact
        zck
          hG hM hA0 hHsolv hAH hzrd
    have hzbfx : fittingInG N ≤ opiCoreInG ({p} : Set ℕ)ᶜ (fittingInG H) := by
      dsimp [N]
      exact zbm H
    intro a ha
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    exact Subgroup.mem_centralizer_iff.mp (hzbaw ha) y (hzbfx hy)
  have hAp_H : Ap ≤ H := by
    dsimp [Ap]
    exact (zk ({p} : Set ℕ) (cFittingInG M A0)).trans hAH
  have hzbfy : Ap ≤ Subgroup.normalizer (N : Set G) := hAp_H.trans hzth
  have hAp_pi : Subgroup.IsPiSubgroup ({p} : Set ℕ) Ap := by
    dsimp [Ap]
    exact zb ({p} : Set ℕ) (cFittingInG M A0)
  have hN_pi : Subgroup.IsPiSubgroup ({p} : Set ℕ)ᶜ N := by
    dsimp [N]
    exact zb ({p} : Set ℕ)ᶜ H
  have hCop : Nat.Coprime (Nat.card ↥Ap) (Nat.card ↥N) :=
    zbf hAp_pi hN_pi
  have : Group.IsSolvable ↥H := hHsolv
  have hNsolv : Group.IsSolvable ↥N :=
    Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hN_H)
      (Subgroup.inclusion_injective hN_H)
  exact zcc
    hzbfy hCop hzbcr
end Od.BG.Ch2.S08
end
section
namespace Od.BG.Ch2.S08
open Od.GroupTheory
open Od.Isaacs
open scoped Pointwise
variable {G : Type*} [Group G]
theorem zem
 [Finite G] (hG : IsMinimalSimpleOdd G) {p : ℕ} [Fact p.Prime]
 {M A0 H : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hHsolv : Group.IsSolvable ↥H)
 (hAH : cFittingInG M A0 ≤ H)
 (hzrd : Od.BG.Ch2.S07.primesOf (fittingInG H) =
 Od.BG.Ch2.S07.primesOf (fittingInG M)) :
 opiCoreInG ({p} : Set ℕ)ᶜ H ≤ M := by
  let Ap : Subgroup G := opiCoreInG ({p} : Set ℕ) (cFittingInG M A0)
  let N : Subgroup G := opiCoreInG ({p} : Set ℕ)ᶜ H
  change N ≤ M
  have hzbfz : N ≤ Subgroup.centralizer (Ap : Set G) := by
    have hzbga : Ap ≤ Subgroup.centralizer (N : Set G) := by
      dsimp [Ap, N]
      exact zdm
        hG hM hA0 hHsolv hAH hzrd
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    exact (Subgroup.mem_centralizer_iff.mp (hzbga hy) x hx).symm
  have hzbax : Subgroup.centralizer (Ap : Set G) ≤ M := by
    have hOp_ne : za p M ≠ ⊥ :=
      zg hp
    have hzbjg : za p M ≤ Ap := by
      dsimp [Ap]
      exact zgf hA0
    exact zbt hG hM hOp_ne hzbjg
  exact hzbfz.trans hzbax
theorem zdk
 [Finite G] (hG : IsMinimalSimpleOdd G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
 {M A0 H : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hFnp : ¬ IsPGroup p ↥(fittingInG M))
 (hHsolv : Group.IsSolvable ↥H)
 (hAH : cFittingInG M A0 ≤ H)
 (hq : q ∈ (Nat.card ↥(fittingInG M)).primeFactors) :
 opiCoreInG ({q} : Set ℕ) (fittingInG H) ≤ M := by
  exact
    zco
      hG hM hp hA0 hFnp hq
      (zbv
        hG hM hA0 hHsolv hAH hq)
theorem zdy
 [Finite G] (hG : IsMinimalSimpleOdd G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
 {M A0 X Y : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hXsolv : Group.IsSolvable ↥X)
 (hAX : cFittingInG M A0 ≤ X)
 (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hFnp : ¬ IsPGroup p ↥(fittingInG M))
 (hq : q ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hY : Y ∈ hInvariant X (cFittingInG M A0)
 (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ) :
 Y ≤ opiCoreInG ({q} : Set ℕ)ᶜ X := by
  obtain ⟨r, hr, hrq⟩ :=
    zbs
      (H := ↥(fittingInG M)) hp hFnp q
  have : Fact r.Prime := ⟨(Nat.mem_primeFactors.mp hr).1⟩
  let Br : Subgroup G := za r M
  have hzbqd : Y ≤ ⁅Br, Y⁆ := by
    dsimp [Br]
    exact zfo
      hG hM hA0 hFnp hr hY
  have hzwi : Br ≤ opiCoreInG ({q} : Set ℕ)ᶜ X := by
    dsimp [Br]
    exact zbn
      hG hM hA0 hXsolv hAX hq hr (fun hqr => hrq hqr.symm)
  have hY_X : Y ≤ X := hY.1
  have hzbay : Y ≤ Subgroup.normalizer (opiCoreInG ({q} : Set ℕ)ᶜ X : Set G) :=
    hY_X.trans (zh ({q} : Set ℕ)ᶜ X)
  have hcomm_core : ⁅Br, Y⁆ ≤ opiCoreInG ({q} : Set ℕ)ᶜ X :=
    (Subgroup.commutator_mono hzwi le_rfl).trans
      (Od.Isaacs.Ch04.zbi hzbay)
  exact hzbqd.trans hcomm_core
theorem zch
 [Finite G] {π : Set ℕ} {X Y : Subgroup G} (hYX : Y ≤ X)
 (hYq : ∀ q, q ∈ π → Y ≤ opiCoreInG ({q} : Set ℕ)ᶜ X) :
 Y ≤ opiCoreInG πᶜ X := by
  let K : Subgroup G :=
    X ⊓ ⨅ q : {q : ℕ // q ∈ π}, opiCoreInG ({q.1} : Set ℕ)ᶜ X
  have hYK : Y ≤ K := by
    refine le_inf hYX ?_
    refine le_iInf ?_
    intro q
    exact hYq q.1 q.2
  have hKX : K ≤ X := inf_le_left
  have hKnorm : (K.subgroupOf X).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hKX]
    intro x hx
    rw [Subgroup.mem_normalizer_iff]
    intro y
    have hnormX := Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer hx) y
    constructor
    · intro hy
      simp only [K, Subgroup.mem_inf, Subgroup.mem_iInf] at hy ⊢
      refine ⟨hnormX.mp hy.1, ?_⟩
      intro q
      have hnormCore :=
        Subgroup.mem_normalizer_iff.mp
          (zh ({q.1} : Set ℕ)ᶜ X hx) y
      exact hnormCore.mp (hy.2 q)
    · intro hy
      simp only [K, Subgroup.mem_inf, Subgroup.mem_iInf] at hy ⊢
      refine ⟨hnormX.mpr hy.1, ?_⟩
      intro q
      have hnormCore :=
        Subgroup.mem_normalizer_iff.mp
          (zh ({q.1} : Set ℕ)ᶜ X hx) y
      exact hnormCore.mpr (hy.2 q)
  have hKpi : Subgroup.IsPiSubgroup πᶜ K := by
    intro s hs hsπ
    have hzbaz : K ≤ opiCoreInG ({s} : Set ℕ)ᶜ X := by
      dsimp [K]
      exact inf_le_right.trans
        (iInf_le (fun q : {q : ℕ // q ∈ π} =>
          opiCoreInG ({q.1} : Set ℕ)ᶜ X) ⟨s, hsπ⟩)
    have hs_core : s ∈ ({s} : Set ℕ)ᶜ :=
      zb ({s} : Set ℕ)ᶜ X s
        (Nat.primeFactors_mono (Subgroup.card_dvd_of_le hzbaz)
          Nat.card_pos.ne' hs)
    exact hs_core (by simp)
  exact hYK.trans (zf hKX hKnorm hKpi)
theorem zhl
 [Finite G] (hG : IsMinimalSimpleOdd G) {p : ℕ} [Fact p.Prime]
 {M A0 X : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hXsolv : Group.IsSolvable ↥X)
 (hAX : cFittingInG M A0 ≤ X)
 {σ : Set ℕ}
 (hσπ : σ ⊆ Od.BG.Ch2.S07.primesOf (fittingInG M))
 (hOσ : opiCoreInG σᶜ X = ⊥) :
 Od.BG.Ch2.S07.primesOf (fittingInG M) ⊆ σ := by
  intro r hrπ
  by_contra hrσ
  have hrF : r ∈ (Nat.card ↥(fittingInG M)).primeFactors := by
    simpa [Od.BG.Ch2.S07.primesOf] using hrπ
  have : Fact r.Prime := ⟨(Nat.mem_primeFactors.mp hrF).1⟩
  have hBrX : za r M ≤ X :=
    (zt (q := r) hA0).trans hAX
  have hzwi : za r M ≤ opiCoreInG σᶜ X := by
    refine zch hBrX ?_
    intro q hqσ
    have hqπ : q ∈ Od.BG.Ch2.S07.primesOf (fittingInG M) := hσπ hqσ
    have hqF : q ∈ (Nat.card ↥(fittingInG M)).primeFactors := by
      simpa [Od.BG.Ch2.S07.primesOf] using hqπ
    have : Fact q.Prime := ⟨(Nat.mem_primeFactors.mp hqF).1⟩
    have hqr : q ≠ r := by
      intro hqr
      exact hrσ (by simpa [hqr] using hqσ)
    exact zbn
      hG hM hA0 hXsolv hAX hqF hrF hqr
  have hzbqe : za r M = ⊥ :=
    le_bot_iff.mp (by
      rw [← hOσ]
      exact hzwi)
  exact (zg hrF) hzbqe
theorem zfa
 [Finite G] (hG : IsMinimalSimpleOdd G) {p : ℕ} [Fact p.Prime]
 {M A0 X Y : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hXsolv : Group.IsSolvable ↥X)
 (hAX : cFittingInG M A0 ≤ X)
 (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hFnp : ¬ IsPGroup p ↥(fittingInG M))
 (hY : Y ∈ hInvariant X (cFittingInG M A0)
 (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ) :
 Y ≤ opiCoreInG (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ X := by
  have hA0F : A0 ≤ fittingInG M := zbd hA0
  have hzrd :
      Od.BG.Ch2.S07.primesOf (cFittingInG M A0) =
        Od.BG.Ch2.S07.primesOf (fittingInG M) := by
    dsimp [cFittingInG]
    exact zq hA0F
  refine zch hY.1 ?_
  intro q hqA
  have hqF_primes : q ∈ Od.BG.Ch2.S07.primesOf (fittingInG M) := by
    simpa [hzrd] using hqA
  have hqF : q ∈ (Nat.card ↥(fittingInG M)).primeFactors := by
    simpa [Od.BG.Ch2.S07.primesOf] using hqF_primes
  have : Fact q.Prime := ⟨(Nat.mem_primeFactors.mp hqF).1⟩
  exact zdy
    hG hM hA0 hXsolv hAX hp hFnp hqF hY
theorem zlb
 [Finite G] (hG : IsMinimalSimpleOdd G) {p : ℕ} [Fact p.Prime]
 {M A0 : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hFnp : ¬ IsPGroup p ↥(fittingInG M)) :
 Od.BG.Ch2.S07.Hypothesis71 (cFittingInG M A0) := by
  refine ⟨?_, ?_, ?_⟩
  · exact zha hp hA0
  · exact lt_of_le_of_lt (inf_le_right.trans (zba M))
      (zcu.mp hM).lt_top
  · intro X hAX hXlt
    refine Od.BG.Ch2.S07.zlo hAX ?_
    intro Y hY
    exact zfa
      hG hM hA0 (hG.zca X hXlt) hAX hp hFnp hY
theorem zld [Finite G]
 (hG : IsMinimalSimpleOdd G) {p q : ℕ} [Fact q.Prime] {M A0 : Subgroup G}
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hm : 3 ≤ rank ↥A0)
 (hA : Od.BG.Ch2.S07.Hypothesis71 (cFittingInG M A0))
 (hq : q ∈ (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ) :
 Od.BG.Ch2.S07.ConjTransitiveOn
 (Od.BG.Ch2.S07.kSubgroup (cFittingInG M A0))
 (hInvariantStar ⊤ (cFittingInG M A0) {q}) :=
  Od.BG.Ch2.S07.zhw hG hA hq (by
    dsimp [cFittingInG]
    exact zbw hA0 hm)
theorem ziy [Finite G] {M A0 : Subgroup G} :
 ((cFittingInG M A0).subgroupOf (fittingInG M)).IsSubnormal := by
  have : Group.IsNilpotent ↥(fittingInG M) := zbg M
  exact Od.Isaacs.Ch02.zmt _
theorem zda [Finite G]
 (hG : IsMinimalSimpleOdd G) {p q : ℕ} [Fact q.Prime] {M A0 : Subgroup G}
 (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hm : 3 ≤ rank ↥A0)
 (hA : Od.BG.Ch2.S07.Hypothesis71 (cFittingInG M A0))
 (hq : q ∈ (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ) :
 Subgroup.centralizer (fittingInG M : Set G) ⊓
 Od.BG.Ch2.S07.kSubgroup (cFittingInG M A0) =
 opiCoreInG (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ
 (Subgroup.centralizer (fittingInG M : Set G)) ∧
 Od.BG.Ch2.S07.ConjTransitiveOn
 (opiCoreInG (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ
 (Subgroup.centralizer (fittingInG M : Set G)))
 (hInvariantStar ⊤ (fittingInG M) {q}) ∧
 hInvariantStar ⊤ (fittingInG M) {q} ⊆
 hInvariantStar ⊤ (cFittingInG M A0) {q} ∧
 (∀ Q ∈ hInvariantStar ⊤ (fittingInG M) {q},
 fittingInG M ⊓ derivedInG (Subgroup.normalizer (fittingInG M)) ≤
 derivedInG (Subgroup.normalizer Q) ∧
 ∀ n : G, n ∈ Subgroup.normalizer (fittingInG M) →
 ∃ c ∈ opiCoreInG (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ
 (Subgroup.centralizer (fittingInG M : Set G)),
 ∃ m ∈ Subgroup.normalizer (fittingInG M) ⊓ Subgroup.normalizer Q, n = c * m) := by
  have hA0F : A0 ≤ fittingInG M := zbd hA0
  have hzrd :
      Od.BG.Ch2.S07.primesOf (cFittingInG M A0) =
        Od.BG.Ch2.S07.primesOf (fittingInG M) := by
    dsimp [cFittingInG]
    exact zq hA0F
  have hzrh : fittingInG M < ⊤ :=
    lt_of_le_of_lt (zba M) (zcu.mp hM).lt_top
  have hPpi : Subgroup.IsPiSubgroup
      (Od.BG.Ch2.S07.primesOf (cFittingInG M A0)) (fittingInG M) := by
    rw [hzrd]
    intro r hr
    simpa [Od.BG.Ch2.S07.primesOf] using hr
  have hAP : cFittingInG M A0 ≤ fittingInG M := by
    dsimp [cFittingInG]
    exact inf_le_right
  exact Od.BG.Ch2.S07.zph hG hA hq (fittingInG M)
    hzrh hPpi hAP ziy
    (zld hG hA0 hm hA hq)
theorem znt {M A0 : Subgroup G}
 (hM : M ∈ maximalSubgroups G) :
 Subgroup.centralizer (A0 : Set G) ⊓ fittingInG M < ⊤ :=
  lt_of_le_of_lt (inf_le_right.trans (zba M))
    (zcu.mp hM).lt_top
theorem zdg
 [Finite G] (hG : IsMinimalSimpleOdd G) {p q : ℕ} [Fact q.Prime]
 {M A0 : Subgroup G} (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hm : 3 ≤ rank ↥A0)
 (hA : Od.BG.Ch2.S07.Hypothesis71 (cFittingInG M A0))
 (hq : q ∈ (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ)
 (hCpi : Subgroup.IsPiSubgroup (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))
 (Subgroup.centralizer (cFittingInG M A0 : Set G)))
 {Q₁ Q₂ : Subgroup G} (hQ₁ : Q₁ ∈ hInvariantStar ⊤ (cFittingInG M A0) {q})
 (hQ₂ : Q₂ ∈ hInvariantStar ⊤ (cFittingInG M A0) {q}) :
 Q₁ = Q₂ :=
  Od.BG.Ch2.S07.zej
    hG hA hq (by
      dsimp [cFittingInG]
      exact zbw hA0 hm) hCpi hQ₁ hQ₂
theorem zfk
 [Finite G] (hG : IsMinimalSimpleOdd G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
 {M A0 : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hm : 3 ≤ rank ↥A0)
 (hFnp : ¬ IsPGroup p ↥(fittingInG M))
 (hA : Od.BG.Ch2.S07.Hypothesis71 (cFittingInG M A0))
 (hq : q ∈ (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ)
 {Q₁ Q₂ : Subgroup G} (hQ₁ : Q₁ ∈ hInvariantStar ⊤ (cFittingInG M A0) {q})
 (hQ₂ : Q₂ ∈ hInvariantStar ⊤ (cFittingInG M A0) {q}) :
 Q₁ = Q₂ :=
  zdg
    hG hA0 hm hA hq
    (zbl hG hM hA0 hFnp) hQ₁ hQ₂
theorem zeu
 [Finite G] (hG : IsMinimalSimpleOdd G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
 {M A0 Q : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hm : 3 ≤ rank ↥A0)
 (hFnp : ¬ IsPGroup p ↥(fittingInG M))
 (hA : Od.BG.Ch2.S07.Hypothesis71 (cFittingInG M A0))
 (hq : q ∈ (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ)
 (hQ : Q ∈ hInvariantStar ⊤ (fittingInG M) {q}) :
 Subgroup.normalizer (fittingInG M : Set G) ≤ Subgroup.normalizer (Q : Set G) := by
  have hprop := zda
    hG hM hA0 hm hA hq
  have hKbot :
      Od.BG.Ch2.S07.kSubgroup (cFittingInG M A0) = ⊥ :=
    zjo hG hM hA0 hFnp
  have hopi_bot :
      opiCoreInG (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ
        (Subgroup.centralizer (fittingInG M : Set G)) = ⊥ := by
    have hfirst := hprop.1
    rw [hKbot, inf_bot_eq] at hfirst
    exact hfirst.symm
  intro n hn
  obtain ⟨c, hc, m, hmN, hn_eq⟩ := (hprop.2.2.2 Q hQ).2 n hn
  have hc_one : c = 1 := by
    have hc_bot : c ∈ (⊥ : Subgroup G) := by
      rwa [hopi_bot] at hc
    exact Subgroup.mem_bot.mp hc_bot
  have hmQ : m ∈ Subgroup.normalizer (Q : Set G) := hmN.2
  rw [hn_eq, hc_one, one_mul]
  exact hmQ
theorem zce
 [Finite G] (hG : IsMinimalSimpleOdd G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
 {M A0 Q : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hm : 3 ≤ rank ↥A0)
 (hFnp : ¬ IsPGroup p ↥(fittingInG M))
 (hA : Od.BG.Ch2.S07.Hypothesis71 (cFittingInG M A0))
 (hq : q ∈ (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ)
 (hQ : Q ∈ hInvariantStar ⊤ (fittingInG M) {q}) :
 M ≤ Subgroup.normalizer (Q : Set G) := by
  intro x hxM
  exact zeu
    hG hM hA0 hm hFnp hA hq hQ (zfe hxM)
theorem zkt
 [Finite G] (hG : IsMinimalSimpleOdd G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
 {M A0 Q : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hm : 3 ≤ rank ↥A0)
 (hFnp : ¬ IsPGroup p ↥(fittingInG M))
 (hA : Od.BG.Ch2.S07.Hypothesis71 (cFittingInG M A0))
 (hq : q ∈ (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ)
 (hQ : Q ∈ hInvariantStar ⊤ (fittingInG M) {q}) (hQne : Q ≠ ⊥) :
 Q ≤ M :=
  zfx hG hM
    (zce
      hG hM hA0 hm hFnp hA hq hQ)
    hQne (zl hQ)
theorem zju
 [Finite G] (hG : IsMinimalSimpleOdd G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
 {M A0 Q : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hm : 3 ≤ rank ↥A0)
 (hFnp : ¬ IsPGroup p ↥(fittingInG M))
 (hA : Od.BG.Ch2.S07.Hypothesis71 (cFittingInG M A0))
 (hq : q ∈ (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ)
 (hQ : Q ∈ hInvariantStar ⊤ (fittingInG M) {q}) (hQne : Q ≠ ⊥) :
 Q ≤ fittingInG M := by
  have hQM : Q ≤ M :=
    zkt hG hM hA0 hm hFnp hA hq hQ hQne
  have hMQ : M ≤ Subgroup.normalizer (Q : Set G) :=
    zce
      hG hM hA0 hm hFnp hA hq hQ
  have hQnorm : (Q.subgroupOf M).Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer hMQ
  exact zis hQM hQnorm
    (zl hQ)
theorem zig
 [Finite G] (hG : IsMinimalSimpleOdd G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
 {M A0 Q : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hm : 3 ≤ rank ↥A0)
 (hFnp : ¬ IsPGroup p ↥(fittingInG M))
 (hA : Od.BG.Ch2.S07.Hypothesis71 (cFittingInG M A0))
 (hq : q ∈ (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ)
 (hQ : Q ∈ hInvariantStar ⊤ (fittingInG M) {q}) :
 Q = ⊥ := by
  by_cases hQbot : Q = ⊥
  · exact hQbot
  have hQleF : Q ≤ fittingInG M :=
    zju hG hM hA0 hm hFnp hA hq hQ hQbot
  have hA0F : A0 ≤ fittingInG M := zbd hA0
  have hzrd :
      Od.BG.Ch2.S07.primesOf (cFittingInG M A0) =
        Od.BG.Ch2.S07.primesOf (fittingInG M) := by
    dsimp [cFittingInG]
    exact zq hA0F
  have hFpi : Subgroup.IsPiSubgroup
      (Od.BG.Ch2.S07.primesOf (cFittingInG M A0)) (fittingInG M) := by
    rw [hzrd]
    intro r hr
    simpa [Od.BG.Ch2.S07.primesOf] using hr
  have hzbgb : Subgroup.IsPiSubgroup
      (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ Q := by
    intro r hr
    have hrq : r = q := Set.mem_singleton_iff.mp ((zl hQ) r hr)
    rw [hrq]
    exact hq
  exact zr hQleF hFpi hzbgb
theorem zhy
 [Finite G] (hG : IsMinimalSimpleOdd G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
 {M A0 Q : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hm : 3 ≤ rank ↥A0)
 (hFnp : ¬ IsPGroup p ↥(fittingInG M))
 (hA : Od.BG.Ch2.S07.Hypothesis71 (cFittingInG M A0))
 (hq : q ∈ (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ)
 (hQ : Q ∈ hInvariantStar ⊤ (cFittingInG M A0) {q}) :
 Q = ⊥ := by
  have hzbmg : (⊥ : Subgroup G) ∈ hInvariant ⊤ (fittingInG M) {q} := by
    rw [zpu]
    refine ⟨bot_le, ?_, ?_⟩
    · intro x _
      rw [Subgroup.mem_normalizer_iff]
      intro y
      simp
    · intro r hr
      rw [Subgroup.card_bot] at hr
      simp at hr
  obtain ⟨R, hRstar, _hBotR⟩ := zdw hzbmg
  have hRbot : R = ⊥ :=
    zig hG hM hA0 hm hFnp hA hq hRstar
  have hprop := zda
    hG hM hA0 hm hA hq
  have hzbqf : R ∈ hInvariantStar ⊤ (cFittingInG M A0) {q} := hprop.2.2.1 hRstar
  have hQR : Q = R :=
    zfk
      hG hM hA0 hm hFnp hA hq hQ hzbqf
  exact hQR.trans hRbot
theorem zip
 [Finite G] (hG : IsMinimalSimpleOdd G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
 {M A0 Q : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hm : 3 ≤ rank ↥A0)
 (hFnp : ¬ IsPGroup p ↥(fittingInG M))
 (hA : Od.BG.Ch2.S07.Hypothesis71 (cFittingInG M A0))
 (hq : q ∈ (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ)
 (hQ : Q ∈ hInvariant ⊤ (cFittingInG M A0) {q}) :
 Q = ⊥ := by
  obtain ⟨R, hRstar, hQR⟩ := zdw hQ
  have hRbot : R = ⊥ :=
    zhy hG hM hA0 hm hFnp hA hq hRstar
  exact le_bot_iff.mp (by simpa [hRbot] using hQR)
theorem zgd
 [Finite G] (hG : IsMinimalSimpleOdd G) {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
 {M A0 H : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hm : 3 ≤ rank ↥A0)
 (hFnp : ¬ IsPGroup p ↥(fittingInG M))
 (hA : Od.BG.Ch2.S07.Hypothesis71 (cFittingInG M A0))
 (hq : q ∈ (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ)
 (hAH : cFittingInG M A0 ≤ H) :
 opiCoreInG ({q} : Set ℕ) H = ⊥ := by
  have hQ : opiCoreInG ({q} : Set ℕ) H ∈ hInvariant ⊤ (cFittingInG M A0) {q} := by
    rw [zpu]
    exact ⟨le_top,
      hAH.trans (zh ({q} : Set ℕ) H),
      zb ({q} : Set ℕ) H⟩
  exact zip hG hM hA0 hm hFnp hA hq hQ
theorem zgh [Finite G]
 {q : ℕ} [Fact q.Prime] {H : Subgroup G}
 (hq : q ∈ (Nat.card ↥(fittingInG H)).primeFactors) :
 opiCoreInG ({q} : Set ℕ) H ≠ ⊥ := by
  have hZne : za q H ≠ ⊥ :=
    zg hq
  have hZpi : Subgroup.IsPiSubgroup ({q} : Set ℕ) (za q H) := by
    dsimp [za]
    exact zb ({q} : Set ℕ) (centerFittingInG H)
  have hZleO : za q H ≤ opiCoreInG ({q} : Set ℕ) H :=
    zf (zbz q H)
      (zbh q H) hZpi
  intro hObot
  apply hZne
  exact le_bot_iff.mp (by
    rw [← hObot]
    exact hZleO)
theorem zci [Finite G]
 {q : ℕ} [Fact q.Prime] {H : Subgroup G}
 (hq : q ∈ (Nat.card ↥(fittingInG H)).primeFactors) :
 opiCoreInG ({q} : Set ℕ) (fittingInG H) ≠ ⊥ := by
  have hZne : za q H ≠ ⊥ :=
    zg hq
  have hZleF : za q H ≤ fittingInG H :=
    (zs q H).trans
      (zdj H)
  have hzbqg : ((za q H).subgroupOf (fittingInG H)).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hZleF]
    have hzbjh : H ≤ Subgroup.normalizer (za q H : Set G) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer (zbz q H)).mp
        (zbh q H)
    exact (zba H).trans hzbjh
  have hZpi : Subgroup.IsPiSubgroup ({q} : Set ℕ) (za q H) := by
    dsimp [za]
    exact zb ({q} : Set ℕ) (centerFittingInG H)
  have hZleO : za q H ≤
      opiCoreInG ({q} : Set ℕ) (fittingInG H) :=
    zf hZleF hzbqg hZpi
  intro hObot
  apply hZne
  exact le_bot_iff.mp (by
    rw [← hObot]
    exact hZleO)
theorem zct
 [Finite G] (hG : IsMinimalSimpleOdd G) {p : ℕ} [Fact p.Prime]
 {M A0 H : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hHsolv : Group.IsSolvable ↥H)
 (hAH : cFittingInG M A0 ≤ H)
 (hDpM : opiCoreInG ({p} : Set ℕ) (fittingInG H) ≤ M) :
 opiCoreInG ({p} : Set ℕ) (fittingInG H) ≤
 Subgroup.centralizer (opiCoreInG ({p} : Set ℕ)ᶜ M : Set G) := by
  let Dp : Subgroup G := opiCoreInG ({p} : Set ℕ) (fittingInG H)
  let N : Subgroup G := opiCoreInG ({p} : Set ℕ)ᶜ M
  change Dp ≤ Subgroup.centralizer (N : Set G)
  have hzbgc : opiCoreInG ({p} : Set ℕ)ᶜ (fittingInG M) ≤
      opiCoreInG ({p} : Set ℕ)ᶜ (cFittingInG M A0) :=
    zcx
      hA0
  have hzbji : opiCoreInG ({p} : Set ℕ)ᶜ (cFittingInG M A0) ≤
      opiCoreInG ({p} : Set ℕ)ᶜ H :=
    zbv
      hG hM hA0 hHsolv hAH hp
  have hzbgd : opiCoreInG ({p} : Set ℕ)ᶜ (fittingInG M) ≤
      opiCoreInG ({p} : Set ℕ)ᶜ H :=
    hzbgc.trans hzbji
  have hzbba : Dp ≤
      Subgroup.centralizer (opiCoreInG ({p} : Set ℕ)ᶜ (fittingInG M) : Set G) := by
    dsimp [Dp]
    exact zbk
      ({p} : Set ℕ) hzbgd
  have hN_M : N ≤ M := by
    dsimp [N]
    exact zk ({p} : Set ℕ)ᶜ M
  have hzbge : Dp ≤ Subgroup.normalizer (N : Set G) := by
    dsimp [N]
    exact hDpM.trans (zh ({p} : Set ℕ)ᶜ M)
  have hDp_pi : Subgroup.IsPiSubgroup ({p} : Set ℕ) Dp := by
    dsimp [Dp]
    exact zb ({p} : Set ℕ) (fittingInG H)
  have hN_pi : Subgroup.IsPiSubgroup ({p} : Set ℕ)ᶜ N := by
    dsimp [N]
    exact zb ({p} : Set ℕ)ᶜ M
  have hCop : Nat.Coprime (Nat.card ↥Dp) (Nat.card ↥N) :=
    zbf hDp_pi hN_pi
  have hMsolv : Group.IsSolvable ↥M := hG.zcl hM
  have hNsolv : Group.IsSolvable ↥N :=
    Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hN_M)
      (Subgroup.inclusion_injective hN_M)
  have hzbgf : fittingInG N ≤ opiCoreInG ({p} : Set ℕ)ᶜ (fittingInG M) := by
    dsimp [N]
    exact zbm M
  have hzbcs : Dp ≤ Subgroup.centralizer (fittingInG N : Set G) := by
    intro d hd
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    exact Subgroup.mem_centralizer_iff.mp (hzbba hd) y (hzbgf hy)
  exact zcc
    hzbge hCop hzbcs
theorem zds
 [Finite G] (hG : IsMinimalSimpleOdd G) {p : ℕ} [Fact p.Prime]
 {M A0 H : Subgroup G} (hM : M ∈ maximalSubgroups G) (hH : H ∈ maximalSubgroups G)
 (hpM : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hpH : p ∈ (Nat.card ↥(fittingInG H)).primeFactors)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hHsolv : Group.IsSolvable ↥H)
 (hAH : cFittingInG M A0 ≤ H)
 (hDpM : opiCoreInG ({p} : Set ℕ) (fittingInG H) ≤ M) :
 opiCoreInG ({p} : Set ℕ)ᶜ M ≤ H := by
  let Dp : Subgroup G := opiCoreInG ({p} : Set ℕ) (fittingInG H)
  let K : Subgroup G := opiCoreInG ({p} : Set ℕ)ᶜ M
  change K ≤ H
  have hDp_H : Dp ≤ H := by
    dsimp [Dp]
    exact (zk ({p} : Set ℕ) (fittingInG H)).trans (zba H)
  have hzuj : (Dp.subgroupOf H).Normal := by
    dsimp [Dp]
    exact zcz ({p} : Set ℕ) H
  have hDp_ne : Dp ≠ ⊥ := by
    dsimp [Dp]
    exact zci hpH
  have hzrf : Subgroup.normalizer (Dp : Set G) = H :=
    zbo hG hH hzuj hDp_ne hDp_H
  have hzbgg : Dp ≤ Subgroup.centralizer (K : Set G) := by
    dsimp [Dp, K]
    exact zct
      hG hM hpM hA0 hHsolv hAH hDpM
  have hzbgh : K ≤ Subgroup.centralizer (Dp : Set G) := by
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro d hd
    exact (Subgroup.mem_centralizer_iff.mp (hzbgg hd) x hx).symm
  exact hzbgh.trans (by
    simpa [hzrf] using Subgroup.centralizer_le_normalizer (Dp : Set G))
theorem zdb
 [Finite G] (hG : IsMinimalSimpleOdd G) {p : ℕ} [Fact p.Prime]
 {M A0 H : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hHsolv : Group.IsSolvable ↥H)
 (hAH : cFittingInG M A0 ≤ H)
 (hOMH : opiCoreInG ({p} : Set ℕ)ᶜ M ≤ H) :
 opiCoreInG ({p} : Set ℕ)ᶜ M ≤ opiCoreInG ({p} : Set ℕ)ᶜ H := by
  let R : Subgroup G := za p M
  let K : Subgroup G := opiCoreInG ({p} : Set ℕ)ᶜ M
  let NH : Subgroup G := Subgroup.normalizer (R : Set G) ⊓ H
  let CH : Subgroup G := Subgroup.centralizer (R : Set G) ⊓ H
  change K ≤ opiCoreInG ({p} : Set ℕ)ᶜ H
  have hR_H : R ≤ H := by
    dsimp [R]
    exact (zt (q := p) hA0).trans hAH
  have hR_pi : Subgroup.IsPiSubgroup ({p} : Set ℕ) R := by
    dsimp [R, za]
    exact zb ({p} : Set ℕ) (centerFittingInG M)
  have hR_ne : R ≠ ⊥ := by
    dsimp [R]
    exact zg hp
  have hzsk : Subgroup.normalizer (R : Set G) = M := by
    dsimp [R]
    exact zu hG hM hR_ne
  have hK_NH : K ≤ NH := by
    intro x hx
    refine ⟨?_, hOMH hx⟩
    have hxM : x ∈ M := by
      dsimp [K] at hx
      exact zk ({p} : Set ℕ)ᶜ M hx
    simpa [hzsk] using hxM
  have hzbgi : (K.subgroupOf NH).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hK_NH]
    intro x hx
    have hxM : x ∈ M := by
      have hxN : x ∈ Subgroup.normalizer (R : Set G) := hx.1
      simpa [hzsk] using hxN
    dsimp [K]
    exact zh ({p} : Set ℕ)ᶜ M hxM
  have hK_pi : Subgroup.IsPiSubgroup ({p} : Set ℕ)ᶜ K := by
    dsimp [K]
    exact zb ({p} : Set ℕ)ᶜ M
  have hzbjj : K ≤ opiCoreInG ({p} : Set ℕ)ᶜ NH :=
    zf hK_NH hzbgi hK_pi
  have hzbct : opiCoreInG ({p} : Set ℕ)ᶜ NH ≤ opiCoreInG ({p} : Set ℕ)ᶜ CH := by
    dsimp [NH, CH]
    exact zw hR_H hR_pi
  have hR_p : IsPGroup p ↥R :=
    Od.GroupTheory.zbj hR_pi
  have hzbgj : opiCoreInG ({p} : Set ℕ)ᶜ CH ≤ opiCoreInG ({p} : Set ℕ)ᶜ H := by
    dsimp [CH]
    exact Od.BG.Ch2.S07.zbx
      hHsolv hR_H hR_p
  exact hzbjj.trans (hzbct.trans hzbgj)
theorem zcq
 [Finite G] (hG : IsMinimalSimpleOdd G) {p : ℕ} [Fact p.Prime]
 {M H : Subgroup G} (hM : M ∈ maximalSubgroups G) (hH : H ∈ maximalSubgroups G)
 (hpH : p ∈ (Nat.card ↥(fittingInG H)).primeFactors)
 (hzbmh : fittingInG H ≤ M)
 (hzsd : opiCoreInG ({p} : Set ℕ)ᶜ H ≤ M) :
 opiCoreInG ({p} : Set ℕ)ᶜ H ≤ opiCoreInG ({p} : Set ℕ)ᶜ M := by
  let Dp : Subgroup G := opiCoreInG ({p} : Set ℕ) (fittingInG H)
  let K : Subgroup G := opiCoreInG ({p} : Set ℕ)ᶜ H
  let NM : Subgroup G := Subgroup.normalizer (Dp : Set G) ⊓ M
  let CM : Subgroup G := Subgroup.centralizer (Dp : Set G) ⊓ M
  change K ≤ opiCoreInG ({p} : Set ℕ)ᶜ M
  have hDp_H : Dp ≤ H := by
    dsimp [Dp]
    exact (zk ({p} : Set ℕ) (fittingInG H)).trans (zba H)
  have hzuj : (Dp.subgroupOf H).Normal := by
    dsimp [Dp]
    exact zcz ({p} : Set ℕ) H
  have hDp_ne : Dp ≠ ⊥ := by
    dsimp [Dp]
    exact zci hpH
  have hzrf : Subgroup.normalizer (Dp : Set G) = H :=
    zbo hG hH hzuj hDp_ne hDp_H
  have hzbbb : K ≤ NM := by
    intro x hx
    refine ⟨?_, hzsd hx⟩
    have hxH : x ∈ H := by
      dsimp [K] at hx
      exact zk ({p} : Set ℕ)ᶜ H hx
    simpa [hzrf] using hxH
  have hzbgk : (K.subgroupOf NM).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hzbbb]
    intro x hx
    have hxH : x ∈ H := by
      have hxN : x ∈ Subgroup.normalizer (Dp : Set G) := hx.1
      simpa [hzrf] using hxN
    dsimp [K]
    exact zh ({p} : Set ℕ)ᶜ H hxH
  have hK_pi : Subgroup.IsPiSubgroup ({p} : Set ℕ)ᶜ K := by
    dsimp [K]
    exact zb ({p} : Set ℕ)ᶜ H
  have hzbjk : K ≤ opiCoreInG ({p} : Set ℕ)ᶜ NM :=
    zf hzbbb hzbgk hK_pi
  have hDp_M : Dp ≤ M := by
    dsimp [Dp]
    exact (zk ({p} : Set ℕ) (fittingInG H)).trans hzbmh
  have hDp_pi : Subgroup.IsPiSubgroup ({p} : Set ℕ) Dp := by
    dsimp [Dp]
    exact zb ({p} : Set ℕ) (fittingInG H)
  have hzbcu : opiCoreInG ({p} : Set ℕ)ᶜ NM ≤ opiCoreInG ({p} : Set ℕ)ᶜ CM := by
    dsimp [NM, CM]
    exact zw hDp_M hDp_pi
  have hMsolv : Group.IsSolvable ↥M := hG.zcl hM
  have hDp_p : IsPGroup p ↥Dp := by
    dsimp [Dp]
    exact zjg (fittingInG H)
  have hzbgl : opiCoreInG ({p} : Set ℕ)ᶜ CM ≤ opiCoreInG ({p} : Set ℕ)ᶜ M := by
    dsimp [CM]
    exact Od.BG.Ch2.S07.zbx
      hMsolv hDp_M hDp_p
  exact hzbjk.trans (hzbcu.trans hzbgl)
theorem zcw
 [Finite G] (hG : IsMinimalSimpleOdd G) {p : ℕ} [Fact p.Prime]
 {M A0 H : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hm : 3 ≤ rank ↥A0)
 (hFnp : ¬ IsPGroup p ↥(fittingInG M))
 (hA : Od.BG.Ch2.S07.Hypothesis71 (cFittingInG M A0))
 (hAH : cFittingInG M A0 ≤ H) :
 Od.BG.Ch2.S07.primesOf (fittingInG H) ⊆
 Od.BG.Ch2.S07.primesOf (cFittingInG M A0) := by
  intro q hqF
  have hqF_mem : q ∈ (Nat.card ↥(fittingInG H)).primeFactors := by
    simpa [Od.BG.Ch2.S07.primesOf] using hqF
  have : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hqF_mem⟩
  by_contra hqA
  have hqcomp : q ∈ (Od.BG.Ch2.S07.primesOf (cFittingInG M A0))ᶜ := hqA
  have hObot : opiCoreInG ({q} : Set ℕ) H = ⊥ :=
    zgd
      hG hM hA0 hm hFnp hA hqcomp hAH
  exact zgh hqF_mem hObot
theorem zdh
 [Finite G] (hG : IsMinimalSimpleOdd G) {p : ℕ} [Fact p.Prime]
 {M A0 H : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hm : 3 ≤ rank ↥A0)
 (hFnp : ¬ IsPGroup p ↥(fittingInG M))
 (hA : Od.BG.Ch2.S07.Hypothesis71 (cFittingInG M A0))
 (hAH : cFittingInG M A0 ≤ H) :
 Subgroup.IsPiSubgroup (Od.BG.Ch2.S07.primesOf (fittingInG M))
 (fittingInG H) := by
  have hA0F : A0 ≤ fittingInG M := zbd hA0
  have hzrd :
      Od.BG.Ch2.S07.primesOf (cFittingInG M A0) =
        Od.BG.Ch2.S07.primesOf (fittingInG M) := by
    dsimp [cFittingInG]
    exact zq hA0F
  rw [← hzrd]
  exact zcw
    hG hM hA0 hm hFnp hA hAH
theorem zgl
 [Finite G] (hG : IsMinimalSimpleOdd G) {p : ℕ} [Fact p.Prime]
 {M A0 H : Subgroup G} (hM : M ∈ maximalSubgroups G)
 (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 (hA0 : isMaxElemAbelianIn p A0 (fittingInG M))
 (hm : 3 ≤ rank ↥A0)
 (hFnp : ¬ IsPGroup p ↥(fittingInG M))
 (hAH : cFittingInG M A0 ≤ H) :
 Subgroup.IsPiSubgroup (Od.BG.Ch2.S07.primesOf (fittingInG M))
 (fittingInG H) :=
  zdh
    hG hM hA0 hm hFnp
    (zlb hG hM hp hA0 hFnp) hAH
theorem zkk [Finite G] (hG : IsMinimalSimpleOdd G)
 {M : Subgroup G} (hM : M ∈ maximalSubgroups G) {p : ℕ} [Fact p.Prime]
 (hp : p ∈ (Nat.card ↥(fittingInG M)).primeFactors)
 {A₀ : Subgroup G} (hA₀ : isMaxElemAbelianIn p A₀ (fittingInG M))
 (hm : 3 ≤ rank ↥A₀)
 (hFnp : ¬ IsPGroup p ↥(fittingInG M)) :
 IsUniquelyMaximal (Subgroup.centralizer (A₀ : Set G) ⊓ fittingInG M) := by
  let A : Subgroup G := Subgroup.centralizer (A₀ : Set G) ⊓ fittingInG M
  change IsUniquelyMaximal A
  have hA0F : A₀ ≤ fittingInG M := zbd hA₀
  have hzts : A ≤ M := by
    dsimp [A]
    exact inf_le_right.trans (zba M)
  have hzbjl : A < ⊤ := by
    dsimp [A]
    exact znt hM
  have hA_ne : A ≠ ⊥ := by
    dsimp [A]
    exact zha hp hA₀
  have hzbrm :
      Od.BG.Ch2.S07.primesOf A = Od.BG.Ch2.S07.primesOf (fittingInG M) := by
    dsimp [A]
    exact zq hA0F
  have hzbjo : Subgroup.centralizer (A : Set G) ≤ M := by
    dsimp [A]
    exact zeb hG hM hA0F hFnp
  have hCpi : Subgroup.IsPiSubgroup (Od.BG.Ch2.S07.primesOf A)
      (Subgroup.centralizer (A : Set G)) := by
    dsimp [A]
    exact zbl hG hM hA₀ hFnp
  have hzbqs : 3 ≤ rank ↥(Subgroup.center ↥A) := by
    dsimp [A]
    exact zbw hA₀ hm
  refine IsUniquelyMaximal.zqo hzbjl hM hzts ?_
  intro H hH hAH
  have hHco : IsCoatom H := hH
  have hH_mem : H ∈ maximalSubgroups G := zcu.mpr hH
  have hzri : cFittingInG M A₀ ≤ H := by
    dsimp [A] at hAH
    exact hAH
  have hzsy : Subgroup.IsPiSubgroup
      (Od.BG.Ch2.S07.primesOf (fittingInG M)) (fittingInG H) :=
    zgl
      hG hM hp hA₀ hm hFnp hzri
  have hzrv : Od.BG.Ch2.S07.primesOf (fittingInG H) ⊆
      Od.BG.Ch2.S07.primesOf (fittingInG M) := by
    intro q hq
    exact hzsy q (by simpa [Od.BG.Ch2.S07.primesOf] using hq)
  have hzru : Group.IsSolvable ↥H := hG.zca H hHco.lt_top
  have hzsl :
      opiCoreInG (Od.BG.Ch2.S07.primesOf (fittingInG H))ᶜ H = ⊥ :=
    zjj
  have hzuk :
      opiCoreInG (Od.BG.Ch2.S07.primesOf (fittingInG M))ᶜ H ≤
        opiCoreInG (Od.BG.Ch2.S07.primesOf (fittingInG H))ᶜ H := by
    rw [opiCoreInG, opiCoreInG]
    refine Subgroup.map_mono (Ch03.zqg ?_ ↥H)
    intro q hq_not_pi hq_sigma
    exact hq_not_pi (hzrv hq_sigma)
  have hzbmk :
      opiCoreInG (Od.BG.Ch2.S07.primesOf (fittingInG M))ᶜ H = ⊥ := by
    exact le_bot_iff.mp (by rw [← hzsl]; exact hzuk)
  have hzwj : Od.BG.Ch2.S07.primesOf (fittingInG M) ⊆
      Od.BG.Ch2.S07.primesOf (fittingInG H) :=
    zhl
      hG hM hA₀ hzru hzri hzrv hzsl
  have hzsz : Od.BG.Ch2.S07.primesOf (fittingInG H) =
      Od.BG.Ch2.S07.primesOf (fittingInG M) :=
    Set.Subset.antisymm hzrv hzwj
  have hztt : fittingInG H ≤ M := by
    have hzbbc : Group.IsNilpotent ↥(fittingInG H) := zbg H
    refine zhe hzbbc ?_
    intro r
    have : Fact (r : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors r.2⟩
    let S : Subgroup G := ((default : Sylow (r : ℕ) ↥(fittingInG H)) :
      Subgroup ↥(fittingInG H)).map (fittingInG H).subtype
    have hzbgm : S ≤ opiCoreInG ({(r : ℕ)} : Set ℕ) (fittingInG H) := by
      dsimp [S]
      exact zv
        hzbbc (Subgroup.map_subtype_le _)
        ((default : Sylow (r : ℕ) ↥(fittingInG H)).isPGroup'.map
          (fittingInG H).subtype)
    have hrFH : (r : ℕ) ∈ (Nat.card ↥(fittingInG H)).primeFactors := r.2
    have hrFM_primes : (r : ℕ) ∈ Od.BG.Ch2.S07.primesOf (fittingInG M) := by
      rw [← hzsz]
      exact hrFH
    have hrFM : (r : ℕ) ∈ (Nat.card ↥(fittingInG M)).primeFactors := hrFM_primes
    exact hzbgm.trans
      (zdk
        hG hM hp hA₀ hFnp hzru hzri hrFM)
  have hzsd : opiCoreInG ({p} : Set ℕ)ᶜ H ≤ M :=
    zem
      hG hM hp hA₀ hzru hzri hzsz
  have hpFittingH : p ∈ (Nat.card ↥(fittingInG H)).primeFactors := by
    have hpFH_primes : p ∈ Od.BG.Ch2.S07.primesOf (fittingInG H) := by
      rw [hzsz]
      exact hp
    simpa [Od.BG.Ch2.S07.primesOf] using hpFH_primes
  have hztu : opiCoreInG ({p} : Set ℕ)ᶜ H ≤
      opiCoreInG ({p} : Set ℕ)ᶜ M :=
    zcq
      hG hM hH_mem hpFittingH hztt hzsd
  have hzbjm : opiCoreInG ({p} : Set ℕ) (fittingInG H) ≤ M :=
    (zk ({p} : Set ℕ) (fittingInG H)).trans hztt
  have hzye : opiCoreInG ({p} : Set ℕ)ᶜ M ≤ H :=
    zds
      hG hM hH_mem hp hpFittingH hA₀ hzru hzri hzbjm
  have hztv : opiCoreInG ({p} : Set ℕ)ᶜ M ≤
      opiCoreInG ({p} : Set ℕ)ᶜ H :=
    zdb
      hG hM hp hA₀ hzru hzri hzye
  have hzvl : opiCoreInG ({p} : Set ℕ)ᶜ H =
      opiCoreInG ({p} : Set ℕ)ᶜ M :=
    le_antisymm hztu hztv
  obtain ⟨r, hrFM, hrp⟩ :=
    zbs
      (H := ↥(fittingInG M)) hp hFnp p
  have hzbrv : Fact r.Prime := ⟨Nat.prime_of_mem_primeFactors hrFM⟩
  have hBr_ne : za r M ≠ ⊥ :=
    zg hrFM
  have hzxb : za r M ≤
      opiCoreInG ({p} : Set ℕ)ᶜ M :=
    zbn
      hG hM hA₀ (hG.zcl hM) (by
        dsimp [cFittingInG]
        exact inf_le_right.trans (zba M)) hp hrFM (fun hpr => hrp hpr.symm)
  have hzve : opiCoreInG ({p} : Set ℕ)ᶜ M ≠ ⊥ := by
    intro hbot
    exact hBr_ne (le_bot_iff.mp (by
      rw [← hbot]
      exact hzxb))
  have hzbbd : opiCoreInG ({p} : Set ℕ)ᶜ H ≠ ⊥ := by
    rw [hzvl]
    exact hzve
  have hzvm : opiCoreInG ({p} : Set ℕ)ᶜ H ≤ H :=
    zk ({p} : Set ℕ)ᶜ H
  have hzwk : ((opiCoreInG ({p} : Set ℕ)ᶜ H).subgroupOf H).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hzvm]
    exact zh ({p} : Set ℕ)ᶜ H
  have hzsp :
      Subgroup.normalizer (opiCoreInG ({p} : Set ℕ)ᶜ H : Set G) = H :=
    zbo hG hH_mem hzwk
      hzbbd hzvm
  have hzvn : opiCoreInG ({p} : Set ℕ)ᶜ M ≤ M :=
    zk ({p} : Set ℕ)ᶜ M
  have hzwl : ((opiCoreInG ({p} : Set ℕ)ᶜ M).subgroupOf M).Normal := by
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer hzvn]
    exact zh ({p} : Set ℕ)ᶜ M
  have hzsq :
      Subgroup.normalizer (opiCoreInG ({p} : Set ℕ)ᶜ M : Set G) = M :=
    zbo hG hM hzwl
      hzve hzvn
  calc
    H = Subgroup.normalizer (opiCoreInG ({p} : Set ℕ)ᶜ H : Set G) :=
      hzsp.symm
    _ = Subgroup.normalizer (opiCoreInG ({p} : Set ℕ)ᶜ M : Set G) := by
      rw [hzvl]
    _ = M := hzsq
end Od.BG.Ch2.S08
end
section
namespace Od.BG.Ch2.S09
open Od.GroupTheory
open Od.Isaacs
open scoped Pointwise
variable {G : Type*} [Group G]
theorem zml {H : Type*} [Group H] [Finite H]
 {p : ℕ} [Fact p.Prime] (hpos : 0 < pRank H p) :
 p ∈ (Nat.card H).primeFactors := by
  obtain ⟨E, hEea, hElog⟩ :=
    zbr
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
private theorem zmh [Finite G] {p : ℕ}
 {E H : Subgroup G} (hE : E.IsElementaryAbelian p) (hEH : E ≤ H) :
 ∃ A₀ : Subgroup G, E ≤ A₀ ∧ S08.isMaxElemAbelianIn p A₀ H := by
  obtain ⟨A₀, hEA₀, hA₀max⟩ :=
    Finite.exists_le_maximal
      (p := fun A₀ : Subgroup G => A₀.IsElementaryAbelian p ∧ A₀ ≤ H) ⟨hE, hEH⟩
  refine ⟨A₀, hEA₀, hA₀max.1.1, hA₀max.1.2, ?_⟩
  intro B hB hBH hA₀B
  exact le_antisymm (hA₀max.2 ⟨hB, hBH⟩ hA₀B) hA₀B
theorem zhc [Finite G]
 {p : ℕ} [Fact p.Prime] {H : Subgroup G} (h3 : 3 ≤ pRank ↥H p) :
 ∃ A₀ : Subgroup G, S08.isMaxElemAbelianIn p A₀ H ∧ 3 ≤ rank ↥A₀ ∧
  p ^ 3 ≤ Nat.card A₀ := by
  obtain ⟨E, hEea, hElog⟩ :=
    zbr
      (G := ↥H) (p := p) (n := 3) (by norm_num) h3
  let EG : Subgroup G := E.map H.subtype
  have hEG_ea : EG.IsElementaryAbelian p := by
    change (E.map H.subtype).IsElementaryAbelian p
    exact Subgroup.IsElementaryAbelian.map H.subtype_injective hEea
  have hEGH : EG ≤ H := by
    change E.map H.subtype ≤ H
    exact Subgroup.map_subtype_le E
  obtain ⟨A₀, hEGA₀, hA₀max⟩ := zmh hEG_ea hEGH
  have hEGlog : 3 ≤ Nat.log p (Nat.card EG) := by
    change 3 ≤ Nat.log p (Nat.card (E.map H.subtype))
    rw [Subgroup.card_map_of_injective H.subtype_injective]
    exact hElog
  have h3EG : 3 ≤ pRank ↥EG p := hEGlog.trans hEG_ea.zqm
  have h3A₀p : 3 ≤ pRank ↥A₀ p :=
    h3EG.trans
      (zng (f := Subgroup.inclusion hEGA₀)
        (Subgroup.inclusion_injective hEGA₀))
  exact ⟨A₀, hA₀max, h3A₀p.trans (zqd (G := ↥A₀) p),
    (Nat.pow_le_of_le_log Nat.card_pos.ne' hEGlog).trans (Subgroup.card_le_of_le hEGA₀)⟩
end Od.BG.Ch2.S09
end
section
open Subgroup Od.GroupTheory Od.BG Od.Isaacs Od.BG.Ch2
namespace Od.Final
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
  exact map_mono Ch01.zcs
theorem finalN (S : Type) [Group S] [Finite S] [IsSimpleGroup S] (hodd : Odd (Nat.card S))
    (hsol : ∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) (hnc : ∃ a b : S, a * b ≠ b * a) :
∀ (M N : Subgroup S) (p : ℕ) (E : Subgroup S), IsCoatom M → N ≤ M →
    M ≤ normalizer (N : Set S) → Group.IsNilpotent N → p.Prime → E ≤ N →
    (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) → p ^ 3 ≤ Nat.card E →
    (∃ F : Subgroup S, F ≤ M ∧ M ≤ normalizer (F : Set S) ∧ Group.IsNilpotent F ∧
      ¬ IsPGroup p F) →
    ∃ U F D : Subgroup S, U ≤ F ∧ F ≤ M ∧ M ≤ normalizer (F : Set S) ∧ Group.IsNilpotent F ∧
      (∃! L : Subgroup S, IsCoatom L ∧ U ≤ L) ∧ (∀ a ∈ D, ∀ b ∈ D, a * b = b * a) ∧
      (∀ a ∈ D, a ^ p = 1) ∧ p ^ 3 ≤ Nat.card D ∧ ∀ u ∈ U, ∀ d ∈ D, d * u = u * d := by
  intro M N p E hM hNM hMN hN hp hEN h1 h2 h3 hF
  have : Fact p.Prime := ⟨hp⟩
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
  have hr := lt_cube hp (hEN.trans (le_fit hNM hMN hN)) h1 h2 h3
  have hpF : p ∈ (Nat.card ↥(S08.fittingInG M)).primeFactors :=
    S09.zml (by omega)
  obtain ⟨A₀, hA, hA2, hA3⟩ :=
    S09.zhc (H := S08.fittingInG M) hr
  obtain ⟨F, hFM, hMF, hFn, hFp⟩ := hF
  exact ⟨S08.cFittingInG M A₀, _, A₀, inf_le_right, S08.zba M, hnorm, hnil,
    (S08.zkk hG hM hpF hA hA2
      (fun h => hFp (h.to_le (le_fit hFM hMF hFn)))).2,
    fun a ha b hb => congrArg Subtype.val (hA.1.1 ⟨a, ha⟩ ⟨b, hb⟩),
    fun a ha => congrArg Subtype.val (hA.1.2 ⟨a, ha⟩), hA3,
    fun u hu d hd => mem_centralizer_iff.1 hu.1 d hd⟩
end Od.Final
end

theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro S _ _ _ hodd hsol hnc _
  exact Od.Final.finalN S hodd hsol hnc
