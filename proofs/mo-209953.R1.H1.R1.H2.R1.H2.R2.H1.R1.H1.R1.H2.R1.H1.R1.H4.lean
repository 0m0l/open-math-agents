import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Theorem C of Bender and Glauberman

Theorem C of Appendix C in H. Bender and G. Glauberman, *Local Analysis for the Odd Order
Theorem*: the field configuration for the primes `p` and `q` gives `p ≤ q`. The argument is due
to T. Peterfalvi, in the form given by W. Carlip and W. Wheeler.

Sources of this file:

* The namespace `AppC` is adapted from the Lean library https://github.com/yawara/odd-order,
  commit 20a6fccbb63c0b138acda9f7fafd798c42f9441b, files `OddOrder/BG/AppC_NormSetBasic`,
  `AppC_NormSet`, `AppC_HypothesisB`, `AppC_FrobeniusBasics` and `AppC_LemmaC3_*`, and the lemma
  `card_HK_mul_card_inf_eq_card_mul_card` is from `OddOrder/Mathlib/Subgroup`.
  Copyright (c) 2026 Yawara Ishida. Released under the Apache License 2.0. Author: Yawara Ishida.
  Changes: comments removed, imports merged, names shortened.
* New here: Lemma C.2 for `4 ≤ q` by Jacobi sums (`norm_pairs`, `two_le_card`), the coprime action
  lemmas for a commutative group, and the passage from the elementary statement (`final`).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H4

section
open Finset
theorem norm_pairs {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {K : Type} [Field K] [Fintype K]
    [DecidableEq K] [Algebra (ZMod p) K] (hc : p ^ 4 ≤ Fintype.card K) (c : (ZMod p)ˣ) :
    2 ≤ (univ.filter fun x : K => Algebra.norm (ZMod p) x = c ∧
      Algebra.norm (ZMod p) (1 - x) = c).card := by
  classical
  set T := univ.filter fun x : K => Algebra.norm (ZMod p) x = c ∧
      Algebra.norm (ZMod p) (1 - x) = c with hT
  have hp : p.Prime := Fact.out
  let D := DirichletCharacter ℂ p
  let L : D → MulChar K ℂ := fun χ => MulChar.ofUnitHom
    ((MulChar.toUnitHom χ).comp (Units.map (Algebra.norm (ZMod p) (S := K))))
  have hL : ∀ χ x, L χ x = χ (Algebra.norm (ZMod p) x) := by
    intro χ x
    by_cases hx : x = 0
    · subst hx
      rw [Algebra.norm_zero, MulChar.map_zero, MulChar.map_zero]
    · have h := MulChar.ofUnitHom_coe ((MulChar.toUnitHom χ).comp
        (Units.map (Algebra.norm (ZMod p) (S := K)))) (Units.mk0 x hx)
      rw [Units.val_mk0] at h
      refine h.trans ?_
      rw [MonoidHom.comp_apply, MulChar.coe_toUnitHom]
      rfl
  have hLmul1 : L 1 = 1 := by
    ext x
    rw [hL, MulChar.one_apply_coe, MulChar.one_apply (x.isUnit.map (Algebra.norm (ZMod p)))]
  have hL1 : ∀ χ, L χ = 1 → χ = 1 := by
    intro χ h
    ext a
    obtain ⟨x, hx⟩ := FiniteField.unitsMap_norm_surjective (ZMod p) K a
    have h2 := hL χ x
    rw [h, MulChar.one_apply_coe] at h2
    rw [MulChar.one_apply_coe, h2, ← hx]
    rfl
  set s : ℝ := Real.sqrt (Fintype.card K) with hs
  have hs2 : s ^ 2 = Fintype.card K := Real.sq_sqrt (Nat.cast_nonneg _)
  have hsp : (p : ℝ) ^ 2 ≤ s := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]; exact_mod_cast hc
  have hp3' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hs1 : 1 ≤ s := by nlinarith
  have hstar : ∀ χ ψ : MulChar K ℂ, jacobiSum χ⁻¹ ψ⁻¹ = star (jacobiSum χ ψ) := by
    intro χ ψ
    simp only [jacobiSum, star_sum, star_mul', MulChar.star_apply']
  have hJ : ∀ χ ψ : D, (χ, ψ) ≠ (1, 1) → ‖jacobiSum (L χ) (L ψ)‖ ≤ s := by
    intro χ ψ hne
    by_cases h1 : χ = 1
    · have h2 : L ψ ≠ 1 := fun h => hne (by rw [h1, hL1 ψ h])
      rw [h1, hLmul1, jacobiSum_one_nontrivial h2]
      simpa using hs1
    by_cases h2 : ψ = 1
    · rw [h2, hLmul1, jacobiSum_comm, jacobiSum_one_nontrivial fun h => h1 (hL1 χ h)]
      simpa using hs1
    have h1' : L χ ≠ 1 := fun h => h1 (hL1 χ h)
    have h2' : L ψ ≠ 1 := fun h => h2 (hL1 ψ h)
    by_cases h3 : L χ * L ψ = 1
    · rw [eq_inv_of_mul_eq_one_right h3, jacobiSum_nontrivial_inv h1', norm_neg, hL]
      exact (DirichletCharacter.norm_le_one χ _).trans hs1
    · have hch : ringChar ℂ ≠ ringChar K := by
        have : CharP K p := by
          rw [← Algebra.charP_iff (ZMod p) K p]; exact ZMod.charP p
        rw [ringChar.eq K p, ringChar.eq ℂ 0]
        exact hp.ne_zero.symm
      have h := jacobiSum_mul_jacobiSum_inv hch h1' h2' h3
      rw [hstar] at h
      have h4 := congrArg norm h
      rw [norm_mul, norm_star, Complex.norm_natCast, ← pow_two, ← hs2] at h4
      nlinarith [norm_nonneg (jacobiSum (L χ) (L ψ))]
  have hsum : ∀ a : ZMod p, ∑ χ : D, χ (c⁻¹ : (ZMod p)ˣ) * χ a =
      if a = c then ((p - 1 : ℕ) : ℂ) else 0 := by
    intro a
    have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ c.isUnit a
    rw [Nat.totient_prime hp] at h
    rw [← ZMod.inv_coe_unit, h]
    exact if_congr eq_comm rfl rfl
  have hmain : ((p - 1 : ℕ) : ℂ) ^ 2 * T.card = ∑ z : D × D,
      (z.1 (c⁻¹ : (ZMod p)ˣ) * z.2 (c⁻¹ : (ZMod p)ˣ)) * jacobiSum (L z.1) (L z.2) := by
    have h : ∀ z : D × D, (z.1 (c⁻¹ : (ZMod p)ˣ) * z.2 (c⁻¹ : (ZMod p)ˣ)) *
        jacobiSum (L z.1) (L z.2) = ∑ x : K,
          (z.1 (c⁻¹ : (ZMod p)ˣ) * z.1 (Algebra.norm (ZMod p) x)) *
          (z.2 (c⁻¹ : (ZMod p)ˣ) * z.2 (Algebra.norm (ZMod p) (1 - x))) := by
      intro z
      rw [jacobiSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hL, hL]; ring
    simp only [h]
    rw [Finset.sum_comm]
    have h2 : ∀ x : K, ∑ z : D × D,
          (z.1 (c⁻¹ : (ZMod p)ˣ) * z.1 (Algebra.norm (ZMod p) x)) *
          (z.2 (c⁻¹ : (ZMod p)ˣ) * z.2 (Algebra.norm (ZMod p) (1 - x))) =
        if Algebra.norm (ZMod p) x = c ∧ Algebra.norm (ZMod p) (1 - x) = c
          then ((p - 1 : ℕ) : ℂ) ^ 2 else 0 := by
      intro x
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      rw [hsum, hsum]
      by_cases h1 : Algebra.norm (ZMod p) x = c <;>
      by_cases h2 : Algebra.norm (ZMod p) (1 - x) = c <;> simp [h1, h2, pow_two]
    simp only [h2]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcardD : Fintype.card D = p - 1 := by
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity,
      Nat.totient_prime hp]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((1, 1) : D × D))] at hmain
  set R := ∑ z ∈ univ.erase ((1, 1) : D × D),
      (z.1 (c⁻¹ : (ZMod p)ˣ) * z.2 (c⁻¹ : (ZMod p)ˣ)) * jacobiSum (L z.1) (L z.2) with hR
  have hRn : ‖R‖ ≤ (((p : ℝ) - 1) ^ 2 - 1) * s := by
    have h : ‖R‖ ≤ ∑ z ∈ univ.erase ((1, 1) : D × D), s := by
      refine norm_sum_le_of_le _ fun z hz => ?_
      rw [norm_mul, norm_mul, DirichletCharacter.unit_norm_eq_one,
        DirichletCharacter.unit_norm_eq_one, one_mul, one_mul]
      exact hJ z.1 z.2 (Finset.ne_of_mem_erase hz)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_prod, hcardD, nsmul_eq_mul] at h
    refine h.trans (le_of_eq ?_)
    have h5 : 1 ≤ (p - 1) * (p - 1) := Nat.mul_pos (by omega) (by omega)
    rw [Nat.cast_sub h5, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p)]
    push_cast; ring
  have h11 : ((1 : D) (c⁻¹ : (ZMod p)ˣ) * (1 : D) (c⁻¹ : (ZMod p)ˣ)) *
      jacobiSum (L 1) (L 1) = (Fintype.card K : ℂ) - 2 := by
    rw [hLmul1, jacobiSum_one_one, MulChar.one_apply_coe]; ring
  dsimp only at hmain
  rw [h11] at hmain
  by_contra hlt
  have hT1 : (T.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : T.card ≤ 1)
  have hRe : R = (((((p : ℝ) - 1) ^ 2 * T.card - (s ^ 2 - 2) : ℝ)) : ℂ) := by
    rw [hs2]
    rw [Nat.cast_sub (by omega : 1 ≤ p)] at hmain
    push_cast at hmain ⊢
    linear_combination -hmain
  rw [hRe, Complex.norm_real, Real.norm_eq_abs] at hRn
  have h6 := (abs_le.mp hRn).1
  have h7 : ((p : ℝ) - 1) ^ 2 * T.card ≤ ((p : ℝ) - 1) ^ 2 := by
    nlinarith [sq_nonneg ((p : ℝ) - 1)]
  have h8 : 0 ≤ (s - (p : ℝ) ^ 2) * s := mul_nonneg (by linarith) (by linarith)
  nlinarith

theorem two_le_card {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {q : ℕ} (hq : 4 ≤ q) :
    ∃ a : GaloisField p q, a ≠ 1 ∧ Algebra.norm (ZMod p) a = 1 ∧
      Algebra.norm (ZMod p) (2 - a) = 1 := by
  classical
  have hp : p.Prime := Fact.out
  let _ := Fintype.ofFinite (GaloisField p q)
  have hch : CharP (GaloisField p q) p := by
    rw [← Algebra.charP_iff (ZMod p) (GaloisField p q) p]; exact ZMod.charP p
  have h2 : (2 : GaloisField p q) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : GaloisField p q) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (GaloisField p q) p] at h'
    exact absurd (Nat.le_of_dvd (by norm_num) h') (by omega)
  have hc : p ^ 4 ≤ Fintype.card (GaloisField p q) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p q (by omega)]
    exact Nat.pow_le_pow_right hp.pos hq
  let c : (ZMod p)ˣ := (Units.map (Algebra.norm (ZMod p) (S := GaloisField p q))
    (Units.mk0 2 h2))⁻¹
  have hcm : Algebra.norm (ZMod p) (2 : GaloisField p q) * (c : ZMod p) = 1 :=
    (Units.map (Algebra.norm (ZMod p) (S := GaloisField p q)) (Units.mk0 2 h2)).mul_inv
  have h := norm_pairs hp3 hc c
  obtain ⟨x, hx, hxne⟩ := Finset.exists_mem_ne (Nat.lt_of_succ_le h) (2⁻¹ : GaloisField p q)
  obtain ⟨hx1, hx2⟩ := (Finset.mem_filter.mp hx).2
  refine ⟨2 * x, fun h => hxne (eq_inv_of_mul_eq_one_right h), ?_, ?_⟩
  · rw [map_mul, hx1, hcm]
  · rw [show (2 : GaloisField p q) - 2 * x = 2 * (1 - x) by ring, map_mul, hx2, hcm]

end

/-! ### Coprime action on a commutative group -/

section Coprime

/-- Fixed points of an action by automorphisms. -/
def fixedPointsOfMulAut {A G : Type*} [Group A] [Group G] (φ : A →* MulAut G) :
    Subgroup G where
  carrier := {g | ∀ a : A, (φ a) g = g}
  one_mem' := fun a => map_one (φ a)
  mul_mem' := fun {x y} hx hy a => by rw [map_mul, hx, hy]
  inv_mem' := fun {x} hx a => by rw [map_inv, hx]

theorem mem_fixedPointsOfMulAut {A G : Type*} [Group A] [Group G]
    {φ : A →* MulAut G} {g : G} :
    g ∈ fixedPointsOfMulAut φ ↔ ∀ a : A, (φ a) g = g := Iff.rfl

/-- The subgroup generated by the elements `g * (φ a) g⁻¹`. -/
def actionCommutator {A G : Type*} [Group A] [Group G] (φ : A →* MulAut G) : Subgroup G :=
  Subgroup.closure {x : G | ∃ g : G, ∃ a : A, x = g * (φ a) g⁻¹}

theorem actionCommutator_smul_mem {A G : Type*} [Group A] [Group G] (φ : A →* MulAut G) (b : A)
    {x : G} (hx : x ∈ actionCommutator φ) : (φ b) x ∈ actionCommutator φ := by
  have h : actionCommutator φ ≤ (actionCommutator φ).comap (φ b).toMonoidHom := by
    rw [actionCommutator, Subgroup.closure_le]
    rintro _ ⟨g, a, rfl⟩
    refine Subgroup.subset_closure ⟨(φ b) g, b * a * b⁻¹, ?_⟩
    change (φ b) (g * (φ a) g⁻¹) = _
    have h1 : ∀ z, (φ (b * a * b⁻¹)) ((φ b) z) = (φ b) ((φ a) z) := fun z => by
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, MulAut.mul_apply]
    rw [← map_inv (φ b) g, h1, map_mul (φ b)]
  exact h hx

variable {A G : Type*} [Group A] [CommGroup G] [Finite A] [Finite G]

/-- An element whose power of order prime to the group order is in `H` is in `H`. -/
theorem mem_of_pow_card_mem (hc : Nat.Coprime (Nat.card A) (Nat.card G)) {H : Subgroup G} {g : G}
    (h : g ^ Nat.card A ∈ H) : g ∈ H := by
  have h1 : (Nat.card A).Coprime (orderOf g) := hc.coprime_dvd_right (orderOf_dvd_natCard g)
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime h1
  rw [← hm]
  exact H.pow_mem h m

theorem fixedPoints_sup_actionCommutator_eq_top {φ : A →* MulAut G}
    (hc : Nat.Coprime (Nat.card A) (Nat.card G)) :
    fixedPointsOfMulAut φ ⊔ actionCommutator φ = ⊤ := by
  classical
  let _ := Fintype.ofFinite A
  rw [eq_top_iff]
  intro g _
  refine mem_of_pow_card_mem hc ?_
  have h : g ^ Nat.card A = (∏ a : A, (φ a) g) * ∏ a : A, g * (φ a) g⁻¹ := by
    rw [← Finset.prod_mul_distrib, Nat.card_eq_fintype_card, ← Finset.card_univ,
      ← Finset.prod_const]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_inv, mul_comm g, mul_inv_cancel_left]
  rw [h]
  refine mul_mem (Subgroup.mem_sup_left fun b => ?_)
    (Subgroup.mem_sup_right (Subgroup.prod_mem _ fun a _ => Subgroup.subset_closure ⟨g, a, rfl⟩))
  rw [map_prod]
  refine Fintype.prod_bijective _ (Group.mulLeft_bijective b) _ _ fun a => ?_
  rw [map_mul]; rfl

theorem fixedPoints_inf_actionCommutator_eq_bot_of_abelian (φ : A →* MulAut G)
    (hc : Nat.Coprime (Nat.card A) (Nat.card G)) :
    fixedPointsOfMulAut φ ⊓ actionCommutator φ = ⊥ := by
  classical
  let _ := Fintype.ofFinite A
  rw [eq_bot_iff]
  rintro x ⟨hx1, hx2⟩
  refine mem_of_pow_card_mem hc ?_
  let N : G →* G := ∏ a : A, (φ a).toMonoidHom
  have hN : ∀ g, N g = ∏ a : A, (φ a) g := fun g => by
    simp only [N, MonoidHom.finsetProd_apply]; rfl
  have h : actionCommutator φ ≤ N.ker := by
    rw [actionCommutator, Subgroup.closure_le]
    rintro _ ⟨g, a, rfl⟩
    change N _ = 1
    have h2 : N ((φ a) g⁻¹) = N g⁻¹ := by
      rw [hN, hN]
      refine Fintype.prod_bijective _ (Group.mulRight_bijective a) _ _ fun b => ?_
      rw [map_mul]; rfl
    rw [map_mul, h2, ← map_mul, mul_inv_cancel, map_one]
  have h3 : N x = 1 := h hx2
  rw [hN, Finset.prod_congr rfl fun a _ => hx1 a, Finset.prod_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card] at h3
  exact h3

end Coprime

open Subgroup in
open scoped Pointwise in
/-- The product formula for two subgroups. -/
theorem card_HK_mul_card_inf_eq_card_mul_card {G : Type*} [Group G] (H K : Subgroup G) :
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

section
namespace AppC.NormSet

open scoped Pointwise

open Polynomial Finset

variable (p q : ℕ)

noncomputable def normN [Fact p.Prime] (x : GaloisField p q) : GaloisField p q :=
  ∏ i ∈ Finset.range q, x ^ (p ^ i)

def normSetE [Fact p.Prime] : Set (GaloisField p q) :=
  {a | normN p q a = 1 ∧ normN p q (2 - a) = 1}

@[simp] lemma normN_one [Fact p.Prime] : normN p q (1 : GaloisField p q) = 1 := by
  simp [normN]

lemma normN_mul [Fact p.Prime] (x y : GaloisField p q) :
    normN p q (x * y) = normN p q x * normN p q y := by
  simp only [normN, mul_pow, Finset.prod_mul_distrib]

lemma normN_eq_algebraMap_norm [Fact p.Prime] (hq : q ≠ 0) (x : GaloisField p q) :
    normN p q x = algebraMap (ZMod p) (GaloisField p q) (Algebra.norm (ZMod p) x) := by
  simpa [normN, GaloisField.finrank p hq, Nat.card_zmod]
    using (FiniteField.algebraMap_norm_eq_prod_pow
      (ZMod p) (GaloisField p q) x).symm

noncomputable def normOneUnits [Fact p.Prime] : Subgroup (GaloisField p q)ˣ :=
  (Units.map (Algebra.norm (ZMod p) (S := GaloisField p q))).ker

noncomputable def primeFieldUnits [Fact p.Prime] : Subgroup (GaloisField p q)ˣ :=
  (Units.map ((algebraMap (ZMod p) (GaloisField p q)).toMonoidHom)).range

lemma mem_normOneUnits_iff_normN [Fact p.Prime] (hq : q ≠ 0)
    (u : (GaloisField p q)ˣ) :
    u ∈ normOneUnits p q ↔ normN p q (u : GaloisField p q) = 1 := by
  constructor
  · intro hu
    have hbase : Algebra.norm (ZMod p) (u : GaloisField p q) = 1 :=
      congrArg Units.val hu
    rw [normN_eq_algebraMap_norm p q hq, hbase, map_one]
  · intro hu
    ext
    apply (algebraMap (ZMod p) (GaloisField p q)).injective
    change algebraMap (ZMod p) (GaloisField p q)
        (Algebra.norm (ZMod p) (u : GaloisField p q)) =
      algebraMap (ZMod p) (GaloisField p q) (1 : ZMod p)
    rw [← normN_eq_algebraMap_norm p q hq, hu, map_one]

theorem normOneUnits_card [Fact p.Prime] (hq : q ≠ 0) :
    Nat.card (normOneUnits p q) = (p ^ q - 1) / (p - 1) := by
  classical
  let f : (GaloisField p q)ˣ →* (ZMod p)ˣ :=
    Units.map (Algebra.norm (ZMod p) (S := GaloisField p q))
  have hf_surj : Function.Surjective f :=
    FiniteField.unitsMap_norm_surjective (ZMod p) (GaloisField p q)
  have hker : normOneUnits p q = f.ker := rfl
  have hcod : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  have hdom : Nat.card (GaloisField p q)ˣ = p ^ q - 1 := by
    rw [Nat.card_units, GaloisField.card p q hq]
  have hindex : f.ker.index = p - 1 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf_surj, Subgroup.card_top, hcod]
  have hmul : Nat.card (normOneUnits p q) * (p - 1) = p ^ q - 1 := by
    rw [hker, ← hindex, f.ker.card_mul_index, hdom]
  exact Nat.eq_div_of_mul_eq_right (ne_of_gt (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt))
    (by simpa [mul_comm] using hmul)

theorem unitsMap_norm_primeFieldUnit [Fact p.Prime] (hq : q ≠ 0) (b : (ZMod p)ˣ) :
    Units.map (Algebra.norm (ZMod p) (S := GaloisField p q))
        (Units.map ((algebraMap (ZMod p) (GaloisField p q)).toMonoidHom) b) = b ^ q := by
  ext
  simp [Algebra.norm_algebraMap, GaloisField.finrank p hq]

lemma two_sub_mem_normSetE [Fact p.Prime] {a : GaloisField p q}
    (ha : a ∈ normSetE p q) : (2 - a) ∈ normSetE p q := by
  refine ⟨ha.2, ?_⟩
  rw [show (2 : GaloisField p q) - (2 - a) = a by ring]
  exact ha.1

lemma one_mem_normSetE [Fact p.Prime] : (1 : GaloisField p q) ∈ normSetE p q := by
  refine ⟨normN_one p q, ?_⟩
  rw [show (2 : GaloisField p q) - 1 = 1 by ring]
  exact normN_one p q

lemma exists_mem_normSetE_ne_one [Fact p.Prime]
    (hcard : 2 ≤ (normSetE p q).ncard) :
    ∃ a ∈ normSetE p q, a ≠ 1 := by
  by_contra h
  push Not at h
  have hsub : normSetE p q ⊆ {1} := fun a ha => h a ha
  have hle : (normSetE p q).ncard ≤ ({1} : Set (GaloisField p q)).ncard :=
    Set.ncard_le_ncard hsub (Set.finite_singleton 1)
  rw [Set.ncard_singleton] at hle
  omega

theorem conditionA_iff_not_dvd (hp : 2 ≤ p) (hq : q.Prime) :
    Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1) ↔ ¬ q ∣ (p - 1) := by

  have hsum : (p ^ q - 1) / (p - 1) = ∑ k ∈ Finset.range q, p ^ k :=
    (Nat.geomSum_eq hp q).symm

  have hp1 : (p : ZMod (p - 1)) = 1 := by
    have hcast : (p : ZMod (p - 1)) = ((p - 1) + 1 : ℕ) := by congr 1; omega
    rw [hcast, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]

  have hsumcast : ((∑ k ∈ Finset.range q, p ^ k : ℕ) : ZMod (p - 1)) = (q : ZMod (p - 1)) := by
    push_cast
    rw [hp1]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

  have hcop : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1) ↔ Nat.Coprime q (p - 1) := by
    rw [hsum, ← ZMod.isUnit_iff_coprime, ← ZMod.isUnit_iff_coprime, hsumcast]
  rw [hcop]
  exact hq.coprime_iff_not_dvd

theorem zmodUnits_pow_surjective_of_conditionA [Fact p.Prime] (hq : q.Prime)
    (hA : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1)) :
    Function.Surjective (fun b : (ZMod p)ˣ => b ^ q) := by
  classical
  have hnot : ¬ q ∣ (p - 1) :=
    (conditionA_iff_not_dvd p q (Fact.out : p.Prime).two_le hq).mp hA
  have hcop : Nat.Coprime (p - 1) q :=
    ((hq.coprime_iff_not_dvd).mpr hnot).symm
  have hgcd : (Nat.card (ZMod p)ˣ).gcd q = 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
    exact hcop
  have hindex : (powMonoidHom q : (ZMod p)ˣ →* (ZMod p)ˣ).range.index = 1 := by
    rw [IsCyclic.index_powMonoidHom_range, hgcd]
  have htop : (powMonoidHom q : (ZMod p)ˣ →* (ZMod p)ˣ).range = ⊤ :=
    Subgroup.index_eq_one.mp hindex
  intro x
  have hx : x ∈ (powMonoidHom q : (ZMod p)ˣ →* (ZMod p)ˣ).range := by
    rw [htop]
    exact trivial
  rcases hx with ⟨b, rfl⟩
  exact ⟨b, rfl⟩

theorem exists_primeFieldUnit_mul_normOne [Fact p.Prime] (hq : q.Prime)
    (hA : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1))
    (x : (GaloisField p q)ˣ) :
    ∃ b : (ZMod p)ˣ, ∃ u : normOneUnits p q,
      x = Units.map ((algebraMap (ZMod p) (GaloisField p q)).toMonoidHom) b *
        (u : (GaloisField p q)ˣ) := by
  classical
  let normMap : (GaloisField p q)ˣ →* (ZMod p)ˣ :=
    Units.map (Algebra.norm (ZMod p) (S := GaloisField p q))
  obtain ⟨b, hb⟩ := zmodUnits_pow_surjective_of_conditionA p q hq hA (normMap x)
  let bF : (GaloisField p q)ˣ :=
    Units.map ((algebraMap (ZMod p) (GaloisField p q)).toMonoidHom) b
  let uUnit : (GaloisField p q)ˣ := bF⁻¹ * x
  have hu_mem : uUnit ∈ normOneUnits p q := by
    change normMap uUnit = 1
    calc
      normMap uUnit = (normMap bF)⁻¹ * normMap x := by simp [uUnit, bF]
      _ = (b ^ q)⁻¹ * normMap x := by rw [unitsMap_norm_primeFieldUnit p q hq.ne_zero b]
      _ = 1 := by rw [← hb]; simp
  refine ⟨b, ⟨uUnit, hu_mem⟩, ?_⟩
  simp [uUnit, bF]

theorem primeFieldUnits_inf_normOneUnits_eq_bot [Fact p.Prime] (hq : q.Prime)
    (hA : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1)) :
    primeFieldUnits p q ⊓ normOneUnits p q = ⊥ := by
  classical
  ext x
  constructor
  · intro hx
    rw [Subgroup.mem_bot]
    have hxmem : x ∈ primeFieldUnits p q ∧ x ∈ normOneUnits p q := by
      simpa using hx
    rcases hxmem.1 with ⟨b, hb⟩
    let normMap : (GaloisField p q)ˣ →* (ZMod p)ˣ :=
      Units.map (Algebra.norm (ZMod p) (S := GaloisField p q))
    have hnorm : normMap x = 1 := by
      simpa [normMap, normOneUnits] using hxmem.2
    have hbq : b ^ q = 1 := by
      rw [← unitsMap_norm_primeFieldUnit p q hq.ne_zero b, hb]
      exact hnorm
    have hsurj := zmodUnits_pow_surjective_of_conditionA p q hq hA
    have hinj : Function.Injective (fun b : (ZMod p)ˣ => b ^ q) :=
      (Finite.injective_iff_surjective).mpr hsurj
    have hb1 : b = 1 := hinj (by simpa using hbq)
    rw [hb1] at hb
    simpa using hb.symm
  · intro hx
    rw [Subgroup.mem_bot] at hx
    rw [hx]
    exact Subgroup.one_mem _

theorem exists_normOne_mul_primeFieldUnit_mul_eq [Fact p.Prime] (hq : q.Prime)
    (hA : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1))
    {s x : GaloisField p q} (hs : s ≠ 0) (hx : x ≠ 0) :
    ∃ b : (ZMod p)ˣ, ∃ u : normOneUnits p q,
      x = (((u : (GaloisField p q)ˣ) : GaloisField p q) *
        ((algebraMap (ZMod p) (GaloisField p q) (b : ZMod p)) * s)) := by
  let F := GaloisField p q
  let emb : ZMod p →+* F := algebraMap (ZMod p) F
  let xOverS : Fˣ := Units.mk0 (x / s) (div_ne_zero hx hs)
  obtain ⟨b, u, hxu⟩ := exists_primeFieldUnit_mul_normOne p q hq hA xOverS
  refine ⟨b, u, ?_⟩
  let uval : F := ((u : Fˣ) : F)
  have hval : x / s = emb (b : ZMod p) * uval := by
    change (xOverS : F) = emb (b : ZMod p) * uval
    simpa [xOverS, emb, uval] using congrArg (fun z : Fˣ => (z : F)) hxu
  calc
    x = (x / s) * s := by rw [div_mul_cancel₀ _ hs]
    _ = (emb (b : ZMod p) * uval) * s := by rw [hval]
    _ = uval * (emb (b : ZMod p) * s) := by ring

theorem exists_normOne_mul_primeLine_eq [Fact p.Prime] (hq : q.Prime)
    (hA : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1))
    {s x : GaloisField p q} (hs : s ≠ 0) :
    ∃ c : ZMod p, ∃ u : normOneUnits p q,
      x = (((u : (GaloisField p q)ˣ) : GaloisField p q) *
        ((algebraMap (ZMod p) (GaloisField p q) c) * s)) := by
  by_cases hx : x = 0
  · refine ⟨0, 1, ?_⟩
    simp [hx]
  · obtain ⟨b, u, h⟩ :=
      exists_normOne_mul_primeFieldUnit_mul_eq p q hq hA (s := s) (x := x) hs hx
    exact ⟨(b : ZMod p), u, h⟩

theorem normOneUnits_invariant_submodule_eq_top_of_ne_bot [Fact p.Prime] (hq : q.Prime)
    (hA : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1))
    (W : Submodule (ZMod p) (GaloisField p q))
    (hU : ∀ u : normOneUnits p q, ∀ x : GaloisField p q, x ∈ W →
      (((u : (GaloisField p q)ˣ) : GaloisField p q) * x) ∈ W)
    (hne : W ≠ ⊥) :
    W = ⊤ := by
  classical
  obtain ⟨s, hsW, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  apply Submodule.eq_top_iff'.mpr
  intro x
  obtain ⟨c, u, hx⟩ := exists_normOne_mul_primeLine_eq p q hq hA (s := s) (x := x) hs0
  rw [hx]
  exact hU u ((algebraMap (ZMod p) (GaloisField p q) c) * s) (by
    simpa [Algebra.smul_def] using W.smul_mem c hsW)

theorem normOneUnits_eq_one_of_mem_primeFieldUnits [Fact p.Prime] (hq : q.Prime)
    (hA : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1))
    (u : normOneUnits p q) (hu : (u : (GaloisField p q)ˣ) ∈ primeFieldUnits p q) :
    u = 1 := by
  have hx : (u : (GaloisField p q)ˣ) ∈ primeFieldUnits p q ⊓ normOneUnits p q := by
    exact ⟨hu, u.property⟩
  rw [primeFieldUnits_inf_normOneUnits_eq_bot p q hq hA] at hx
  exact Subtype.ext hx

theorem normOneUnits_eq_one_of_primeLine_relation [Fact p.Prime] (hq : q.Prime)
    (hA : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1))
    {s : GaloisField p q} (hs : s ≠ 0) {c d : ZMod p} (hc : c ≠ 0) (hd : d ≠ 0)
    (u : normOneUnits p q)
    (h : (algebraMap (ZMod p) (GaloisField p q) c) * s +
        (((u : (GaloisField p q)ˣ) : GaloisField p q) *
          ((algebraMap (ZMod p) (GaloisField p q) d) * s)) = 0) :
    u = 1 := by
  let F := GaloisField p q
  let emb : ZMod p →+* F := algebraMap (ZMod p) F
  let uval : F := ((u : Fˣ) : F)
  have hfactor : (emb c + uval * emb d) * s = 0 := by
    change (emb c) * s + uval * ((emb d) * s) = 0 at h
    rw [add_mul, mul_assoc]
    exact h
  have hcoef : emb c + uval * emb d = 0 := by
    exact (mul_eq_zero.mp hfactor).resolve_right hs
  have hdF : emb d ≠ 0 := by
    exact (map_ne_zero emb).2 hd
  have hmul : uval * emb d = - emb c := by
    rw [add_comm] at hcoef
    exact eq_neg_of_add_eq_zero_left hcoef
  have huval : uval = - emb c / emb d := by
    calc
      uval = (uval * emb d) / emb d := by rw [mul_div_cancel_right₀ _ hdF]
      _ = - emb c / emb d := by rw [hmul]
  have hbne : -c / d ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr hc) hd
  let b : (ZMod p)ˣ := Units.mk0 (-c / d) hbne
  have hbmap : Units.map emb.toMonoidHom b = (u : Fˣ) := by
    apply Units.ext
    change emb (-c / d) = uval
    rw [huval]
    simp [emb]
  have hu_prime : (u : Fˣ) ∈ primeFieldUnits p q := by
    exact ⟨b, hbmap⟩
  exact normOneUnits_eq_one_of_mem_primeFieldUnits p q hq hA u hu_prime

theorem generatorRelation_step2_primeLine [Fact p.Prime] (hq : q.Prime)
    (hA : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1))
    {s : GaloisField p q} (hs : s ≠ 0) (c d : ZMod p) (u : normOneUnits p q)
    (h : (algebraMap (ZMod p) (GaloisField p q) c) * s +
        (((u : (GaloisField p q)ˣ) : GaloisField p q) *
          ((algebraMap (ZMod p) (GaloisField p q) d) * s)) = 0) :
    (c = 0 ∧ d = 0) ∨ (u = 1 ∧ c + d = 0) := by
  let F := GaloisField p q
  let emb : ZMod p →+* F := algebraMap (ZMod p) F
  by_cases hc : c = 0
  · left
    refine ⟨hc, ?_⟩
    subst c
    have hmul : (((u : Fˣ) : F) * (emb d * s)) = 0 := by
      simp only [map_zero, zero_mul, zero_add] at h
      exact h
    have huds : emb d * s = 0 := by
      exact (mul_eq_zero.mp hmul).resolve_left (Units.ne_zero (u : Fˣ))
    have hdemb : emb d = 0 := by
      exact (mul_eq_zero.mp huds).resolve_right hs
    by_contra hd
    exact (map_ne_zero emb).2 hd hdemb
  · by_cases hd : d = 0
    · exfalso
      subst d
      have hmul : (emb c) * s = 0 := by
        simpa [emb] using h
      have hcemb : emb c = 0 := by
        exact (mul_eq_zero.mp hmul).resolve_right hs
      exact (map_ne_zero emb).2 hc hcemb
    · right
      have hu1 := normOneUnits_eq_one_of_primeLine_relation p q hq hA hs hc hd u h
      refine ⟨hu1, ?_⟩
      subst hu1
      have hsum_mul : (emb (c + d)) * s = 0 := by
        change emb c * s + ((1 : Fˣ) : F) * (emb d * s) = 0 at h
        simpa [emb, map_add, add_mul] using h
      have hsum_emb : emb (c + d) = 0 := by
        exact (mul_eq_zero.mp hsum_mul).resolve_right hs
      by_contra hsum
      exact (map_ne_zero emb).2 hsum hsum_emb

lemma pow_p_natCast_two [Fact p.Prime] :
    (2 : GaloisField p q) ^ p = 2 := by
  simpa [frobenius_def] using
    (map_natCast (frobenius (GaloisField p q) p) 2)

theorem normN_pow_p [Fact p.Prime] (hq : q ≠ 0) (a : GaloisField p q) :
    normN p q (a ^ p) = (normN p q a) ^ p := by
  rw [normN_eq_algebraMap_norm p q hq, normN_eq_algebraMap_norm p q hq]
  rw [← map_pow]
  rw [← (Algebra.norm (ZMod p) (S := GaloisField p q)).map_pow a p]

theorem two_sub_pow_p [Fact p.Prime] (a : GaloisField p q) :
    ((2 : GaloisField p q) - a) ^ p = (2 : GaloisField p q) - a ^ p := by
  have h := map_sub (frobenius (GaloisField p q) p) (2 : GaloisField p q) a
  simpa [frobenius_def, pow_p_natCast_two p q] using h

lemma add_pow_p [Fact p.Prime] (a b : GaloisField p q) :
    a ^ p + b ^ p = (a + b) ^ p := by
  have h := map_add (frobenius (GaloisField p q) p) a b
  simpa [frobenius_def] using h.symm

theorem normSetE_pow_p [Fact p.Prime] (hq : q ≠ 0) {a : GaloisField p q}
    (ha : a ∈ normSetE p q) :
    a ^ p ∈ normSetE p q := by
  constructor
  · rw [normN_pow_p p q hq, ha.1, one_pow]
  · rw [← two_sub_pow_p p q a, normN_pow_p p q hq, ha.2, one_pow]

theorem normSetE_frobenius_pair [Fact p.Prime] (hq : q ≠ 0)
    {a b : GaloisField p q} (ha : a ∈ normSetE p q) (hb : b ∈ normSetE p q)
    (hsum : a + b = 2) :
    a ^ p ∈ normSetE p q ∧ b ^ p ∈ normSetE p q ∧ a ^ p + b ^ p = 2 := by
  refine ⟨normSetE_pow_p p q hq ha, normSetE_pow_p p q hq hb, ?_⟩
  rw [add_pow_p p q, hsum, pow_p_natCast_two p q]

theorem normOneUnits_eq_one_of_pow_sub_one_eq_one [Fact p.Prime] (hq : q.Prime)
    (hA : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1))
    (u : normOneUnits p q) (hu : u ^ (p - 1) = 1) :
    u = 1 := by
  have hcard : Nat.card (normOneUnits p q) = (p ^ q - 1) / (p - 1) :=
    normOneUnits_card p q hq.ne_zero
  have horder_card : orderOf u ∣ (p ^ q - 1) / (p - 1) := by
    simpa [hcard] using orderOf_dvd_natCard u
  have horder_p : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu
  have horder_one : orderOf u = 1 :=
    Nat.eq_one_of_dvd_coprimes hA horder_card horder_p
  exact orderOf_eq_one_iff.mp horder_one

def twistedInv {α : Type*} [Group α] (φ : MulAut α) (x : α) : α := φ x⁻¹

@[simp] lemma twistedInv_twistedInv {α : Type*} [Group α] (φ : MulAut α)
    (x : α) :
    twistedInv φ (twistedInv φ x) = (φ ^ 2) x := by
  simp [twistedInv, pow_two]

lemma iterate_twistedInv_odd {α : Type*} [Group α] (φ : MulAut α) (n : ℕ)
    (x : α) :
    Nat.iterate (twistedInv φ) (2 * n + 1) x = (φ ^ (2 * n + 1)) x⁻¹ := by
  induction n with
  | zero =>
      simp [twistedInv]
  | succ n ih =>
      rw [show 2 * (n + 1) + 1 = 2 + (2 * n + 1) by omega]
      rw [Function.iterate_add_apply]
      rw [show
          Nat.iterate (twistedInv φ) 2 (Nat.iterate (twistedInv φ) (2 * n + 1) x) =
            twistedInv φ (twistedInv φ (Nat.iterate (twistedInv φ) (2 * n + 1) x)) by
        rfl]
      rw [twistedInv_twistedInv, ih]
      simp [pow_add, pow_two]

theorem inv_mem_of_twistedInv_step {α : Type*} [Group α] (φ : MulAut α) (S : Set α)
    {p : ℕ} (hpodd : Odd p) (hφp : φ ^ p = 1)
    (hstep : ∀ x : α, x ∈ S → twistedInv φ x ∈ S) :
    ∀ x : α, x ∈ S → x⁻¹ ∈ S := by
  intro x hx
  rcases hpodd with ⟨n, hp⟩
  have hiter_mem_all :
      ∀ m (x : α), x ∈ S → Nat.iterate (twistedInv φ) m x ∈ S := by
    intro m
    induction m with
    | zero => intro x hx; simpa using hx
    | succ m ih =>
        intro x hx
        change Nat.iterate (twistedInv φ) m (twistedInv φ x) ∈ S
        exact ih (twistedInv φ x) (hstep x hx)
  have hiter_mem : Nat.iterate (twistedInv φ) p x ∈ S := hiter_mem_all p x hx
  subst p
  rw [iterate_twistedInv_odd φ n x] at hiter_mem
  simpa [hφp] using hiter_mem

abbrev additiveFieldGroup [Fact p.Prime] := Multiplicative (GaloisField p q)

noncomputable def normOneMulAction [Fact p.Prime] :
    normOneUnits p q →* MulAut (additiveFieldGroup p q) :=
  (MulAutMultiplicative (GaloisField p q)).symm.toMonoidHom.comp
    ((AddAut.mulLeft :
        (GaloisField p q)ˣ →* Multiplicative (AddAut (GaloisField p q))).comp
      (normOneUnits p q).subtype)

abbrev normOneFrobeniusGroup [Fact p.Prime] :=
  additiveFieldGroup p q ⋊[normOneMulAction p q] normOneUnits p q

theorem normOneUnits_card_gt_one [Fact p.Prime] (hq : 1 < q) :
    1 < Nat.card (normOneUnits p q) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq0 : q ≠ 0 := by omega
  rw [normOneUnits_card p q hq0, ← Nat.geomSum_eq hp2 q]
  have hrange : Finset.range 2 ⊆ Finset.range q := by
    intro k hk
    exact Finset.mem_range.mpr (by
      have hk2 : k < 2 := Finset.mem_range.mp hk
      omega)
  have hle :
      (∑ k ∈ Finset.range 2, p ^ k) ≤ ∑ k ∈ Finset.range q, p ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg hrange
      (fun _ _ _ => Nat.zero_le _)
  have htwo : 1 < (∑ k ∈ Finset.range 2, p ^ k) := by
    simp
    omega
  exact htwo.trans_le hle

noncomputable def normOneFrobeniusKernel [Fact p.Prime] :
    Subgroup (normOneFrobeniusGroup p q) :=
  (SemidirectProduct.inl : additiveFieldGroup p q →* normOneFrobeniusGroup p q).range

noncomputable def normOneFrobeniusComplement [Fact p.Prime] :
    Subgroup (normOneFrobeniusGroup p q) :=
  (SemidirectProduct.inr : normOneUnits p q →* normOneFrobeniusGroup p q).range

@[simp] theorem normOneMulAction_apply [Fact p.Prime] (u : normOneUnits p q)
    (s : GaloisField p q) :
    ((normOneMulAction p q u) (Multiplicative.ofAdd s)).toAdd =
      ((u : (GaloisField p q)ˣ) : GaloisField p q) * s := by
  rfl

theorem normOneFrobenius_conj_inl [Fact p.Prime] (u : normOneUnits p q)
    (s : GaloisField p q) :
    (SemidirectProduct.inr u : normOneFrobeniusGroup p q) *
        SemidirectProduct.inl (Multiplicative.ofAdd s) * SemidirectProduct.inr u⁻¹ =
      SemidirectProduct.inl
        (Multiplicative.ofAdd (((u : (GaloisField p q)ˣ) : GaloisField p q) * s)) := by
  rw [← SemidirectProduct.inl_aut, SemidirectProduct.inl_inj]
  exact Multiplicative.toAdd.injective (normOneMulAction_apply p q u s)

theorem normOneFrobenius_exists_inr_primeLine_inr [Fact p.Prime]
    (hq : q.Prime)
    (hA : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1))
    {s : GaloisField p q} (hs : s ≠ 0) (g : normOneFrobeniusGroup p q) :
    ∃ c : ZMod p, ∃ u v : normOneUnits p q,
      g = (SemidirectProduct.inr u : normOneFrobeniusGroup p q) *
        SemidirectProduct.inl
          (Multiplicative.ofAdd ((algebraMap (ZMod p) (GaloisField p q) c) * s)) *
        SemidirectProduct.inr v := by
  obtain ⟨c, u, hx⟩ :=
    exists_normOne_mul_primeLine_eq p q hq hA (s := s) (x := g.left.toAdd) hs
  refine ⟨c, u, u⁻¹ * g.right, ?_⟩
  let y : GaloisField p q := (algebraMap (ZMod p) (GaloisField p q) c) * s
  have hleft :
      (SemidirectProduct.inl g.left : normOneFrobeniusGroup p q) =
        (SemidirectProduct.inr u : normOneFrobeniusGroup p q) *
          SemidirectProduct.inl (Multiplicative.ofAdd y) * SemidirectProduct.inr u⁻¹ := by
    rw [normOneFrobenius_conj_inl p q u y]
    simp [y, ofAdd_toAdd, ← hx]
  calc
    g = (SemidirectProduct.inl g.left : normOneFrobeniusGroup p q) *
          SemidirectProduct.inr g.right := (SemidirectProduct.inl_left_mul_inr_right g).symm
    _ = ((SemidirectProduct.inr u : normOneFrobeniusGroup p q) *
          SemidirectProduct.inl (Multiplicative.ofAdd y) * SemidirectProduct.inr u⁻¹) *
          SemidirectProduct.inr g.right := by rw [hleft]
    _ = (SemidirectProduct.inr u : normOneFrobeniusGroup p q) *
          SemidirectProduct.inl (Multiplicative.ofAdd y) *
          SemidirectProduct.inr (u⁻¹ * g.right) := by
      simp [mul_assoc]

theorem normOneFrobenius_generatorRelation_step2_primeLine [Fact p.Prime]
    (hq : q.Prime)
    (hA : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1))
    {s : GaloisField p q} (hs : s ≠ 0) {c d : ZMod p} (u : normOneUnits p q)
    (hmem :
      ((SemidirectProduct.inl
          (Multiplicative.ofAdd ((algebraMap (ZMod p) (GaloisField p q) c) * s)) :
            normOneFrobeniusGroup p q) *
        SemidirectProduct.inr u *
        SemidirectProduct.inl
          (Multiplicative.ofAdd ((algebraMap (ZMod p) (GaloisField p q) d) * s))) ∈
      (SemidirectProduct.inr : normOneUnits p q →* normOneFrobeniusGroup p q).range) :
    (c = 0 ∧ d = 0) ∨ (u = 1 ∧ c + d = 0) := by
  let x : GaloisField p q := (algebraMap (ZMod p) (GaloisField p q) c) * s
  let y : GaloisField p q := (algebraMap (ZMod p) (GaloisField p q) d) * s
  obtain ⟨v, hv⟩ := hmem
  have hleft : x + (((u : (GaloisField p q)ˣ) : GaloisField p q) * y) = 0 := by
    have hcongr := congrArg (fun g : normOneFrobeniusGroup p q => g.left.toAdd) hv
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, map_one, one_mul, mul_one, toAdd_mul, toAdd_ofAdd,
      normOneMulAction_apply] at hcongr
    simpa [x, y, add_comm] using hcongr.symm
  exact generatorRelation_step2_primeLine p q hq hA hs (c := c) (d := d) u
    (by simpa [x, y] using hleft)

theorem normOneFrobenius_normN_two_mul_sub_one_of_first_k_three_decomposition
    [Fact p.Prime] (hq : q ≠ 0) (w u₁ v₁ : normOneUnits p q)
    (hdec :
      (SemidirectProduct.inl
          (Multiplicative.ofAdd (1 : GaloisField p q)) : normOneFrobeniusGroup p q) *
          SemidirectProduct.inr w *
        SemidirectProduct.inl
          (Multiplicative.ofAdd (-(2 : GaloisField p q))) =
      (SemidirectProduct.inr u₁ : normOneFrobeniusGroup p q) *
        SemidirectProduct.inl
          (Multiplicative.ofAdd (-(1 : GaloisField p q))) *
          SemidirectProduct.inr v₁) :
    normN p q
      ((2 : GaloisField p q) *
          (((w : normOneUnits p q) : (GaloisField p q)ˣ) : GaloisField p q) - 1) = 1 := by
  let F := GaloisField p q
  let H := normOneFrobeniusGroup p q
  let wF : F := (((w : normOneUnits p q) : (GaloisField p q)ˣ) : F)
  let u₁F : F := (((u₁ : normOneUnits p q) : (GaloisField p q)ˣ) : F)
  have hleft := congrArg (fun g : H => g.left.toAdd) hdec
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl,
    SemidirectProduct.left_inr, SemidirectProduct.right_inr, map_one, one_mul, mul_one,
    toAdd_mul, toAdd_ofAdd, normOneMulAction_apply] at hleft
  have hleft' : (1 : F) - 2 * wF = -u₁F := by
    simpa [F, wF, u₁F, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using hleft
  have hu₁F : u₁F = (2 : F) * wF - 1 := by
    calc
      u₁F = -(-u₁F) := by ring
      _ = -((1 : F) - 2 * wF) := by rw [← hleft']
      _ = (2 : F) * wF - 1 := by ring
  rw [show ((2 : GaloisField p q) *
        (((w : normOneUnits p q) : (GaloisField p q)ˣ) : GaloisField p q) - 1) =
        (((u₁ : normOneUnits p q) : (GaloisField p q)ˣ) : GaloisField p q) by
      simpa [F, wF, u₁F] using hu₁F.symm]
  exact (mem_normOneUnits_iff_normN p q hq (u₁ : (GaloisField p q)ˣ)).mp u₁.property

noncomputable def normOneFrobeniusSubspaceKernel [Fact p.Prime]
    (W : Submodule (ZMod p) (GaloisField p q)) :
    Subgroup (normOneFrobeniusGroup p q) :=
  W.toAddSubgroup.toSubgroup.map
    (SemidirectProduct.inl : additiveFieldGroup p q →* normOneFrobeniusGroup p q)

@[simp] theorem mem_normOneFrobeniusSubspaceKernel_inl [Fact p.Prime]
    (W : Submodule (ZMod p) (GaloisField p q)) (s : GaloisField p q) :
    (SemidirectProduct.inl (Multiplicative.ofAdd s) : normOneFrobeniusGroup p q) ∈
      normOneFrobeniusSubspaceKernel p q W ↔ s ∈ W := by
  unfold normOneFrobeniusSubspaceKernel
  constructor
  · intro h
    rcases h with ⟨x, hxW, hx⟩
    have hx' : x = Multiplicative.ofAdd s := SemidirectProduct.inl_injective hx
    simpa [hx'] using hxW
  · intro hs
    exact ⟨Multiplicative.ofAdd s, by simpa using hs, rfl⟩

noncomputable def normOneFrobeniusKernelPreimageAddSubgroup [Fact p.Prime]
    (X : Subgroup (normOneFrobeniusGroup p q)) : AddSubgroup (GaloisField p q) where
  carrier := {s | (SemidirectProduct.inl (Multiplicative.ofAdd s) : normOneFrobeniusGroup p q) ∈ X}
  zero_mem' := by
    simp
  add_mem' := by
    intro a b ha hb
    have hmul := X.mul_mem ha hb
    simpa [← map_mul, ofAdd_add] using hmul
  neg_mem' := by
    intro a ha
    have hinv := X.inv_mem ha
    simpa using hinv

noncomputable def normOneFrobeniusKernelPreimageSubmodule [Fact p.Prime]
    (X : Subgroup (normOneFrobeniusGroup p q)) : Submodule (ZMod p) (GaloisField p q) :=
  AddSubgroup.toZModSubmodule (n := p) (normOneFrobeniusKernelPreimageAddSubgroup p q X)

@[simp] theorem mem_normOneFrobeniusKernelPreimageSubmodule [Fact p.Prime]
    (X : Subgroup (normOneFrobeniusGroup p q)) (s : GaloisField p q) :
    s ∈ normOneFrobeniusKernelPreimageSubmodule p q X ↔
      (SemidirectProduct.inl (Multiplicative.ofAdd s) : normOneFrobeniusGroup p q) ∈ X := by
  rfl

theorem normOneFrobeniusKernelPreimageSubmodule_invariant_of_inr_range_le [Fact p.Prime]
    (X : Subgroup (normOneFrobeniusGroup p q))
    (hUle : (SemidirectProduct.inr : normOneUnits p q →* normOneFrobeniusGroup p q).range ≤ X) :
    ∀ u : normOneUnits p q, ∀ x : GaloisField p q,
      x ∈ normOneFrobeniusKernelPreimageSubmodule p q X →
        (((u : (GaloisField p q)ˣ) : GaloisField p q) * x) ∈
          normOneFrobeniusKernelPreimageSubmodule p q X := by
  intro u x hx
  have hu : (SemidirectProduct.inr u : normOneFrobeniusGroup p q) ∈ X := hUle ⟨u, rfl⟩
  have hxX :
      (SemidirectProduct.inl (Multiplicative.ofAdd x) : normOneFrobeniusGroup p q) ∈ X := by
    simpa using hx
  have huinv : (SemidirectProduct.inr u⁻¹ : normOneFrobeniusGroup p q) ∈ X := by
    simpa using X.inv_mem hu
  have hconj :
      (SemidirectProduct.inr u : normOneFrobeniusGroup p q) *
          SemidirectProduct.inl (Multiplicative.ofAdd x) * SemidirectProduct.inr u⁻¹ ∈ X := by
    exact X.mul_mem (X.mul_mem hu hxX) huinv
  rw [normOneFrobenius_conj_inl p q u x] at hconj
  simpa using hconj

theorem normOneFrobeniusKernelPreimageSubmodule_ne_bot_of_exists_inl [Fact p.Prime]
    (X : Subgroup (normOneFrobeniusGroup p q))
    (hker : ∃ s : GaloisField p q, s ≠ 0 ∧
      (SemidirectProduct.inl (Multiplicative.ofAdd s) : normOneFrobeniusGroup p q) ∈ X) :
    normOneFrobeniusKernelPreimageSubmodule p q X ≠ ⊥ := by
  rcases hker with ⟨s, hs0, hsX⟩
  intro hbot
  have hsW : s ∈ normOneFrobeniusKernelPreimageSubmodule p q X := hsX
  rw [hbot] at hsW
  exact hs0 hsW

theorem normOneFrobeniusSubgroup_eq_top_of_inr_range_le_of_exists_inl
    [Fact p.Prime] (hq : q.Prime)
    (hA : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1))
    (X : Subgroup (normOneFrobeniusGroup p q))
    (hUle : (SemidirectProduct.inr : normOneUnits p q →* normOneFrobeniusGroup p q).range ≤ X)
    (hker : ∃ s : GaloisField p q, s ≠ 0 ∧
      (SemidirectProduct.inl (Multiplicative.ofAdd s) : normOneFrobeniusGroup p q) ∈ X) :
    X = ⊤ := by
  classical
  let W := normOneFrobeniusKernelPreimageSubmodule p q X
  have hU : ∀ u : normOneUnits p q, ∀ x : GaloisField p q, x ∈ W →
      (((u : (GaloisField p q)ˣ) : GaloisField p q) * x) ∈ W := by
    simpa [W] using normOneFrobeniusKernelPreimageSubmodule_invariant_of_inr_range_le p q X hUle
  have hne : W ≠ ⊥ := by
    simpa [W] using normOneFrobeniusKernelPreimageSubmodule_ne_bot_of_exists_inl p q X hker
  have hWtop := normOneUnits_invariant_submodule_eq_top_of_ne_bot p q hq hA W hU hne
  apply le_antisymm le_top
  intro g _
  rw [← SemidirectProduct.inl_left_mul_inr_right g]
  have hleft : (SemidirectProduct.inl g.left : normOneFrobeniusGroup p q) ∈ X := by
    have hgW : g.left.toAdd ∈ W := by
      rw [hWtop]
      simp
    simpa [W, ofAdd_toAdd] using hgW
  have hright : (SemidirectProduct.inr g.right : normOneFrobeniusGroup p q) ∈ X :=
    hUle ⟨g.right, rfl⟩
  exact X.mul_mem hleft hright

theorem normOneFrobeniusSubgroup_eq_top_of_inr_range_le_of_ne_inr_range
    [Fact p.Prime] (hq : q.Prime)
    (hA : Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1))
    (X : Subgroup (normOneFrobeniusGroup p q))
    (hUle : (SemidirectProduct.inr : normOneUnits p q →* normOneFrobeniusGroup p q).range ≤ X)
    (hne : X ≠
      (SemidirectProduct.inr : normOneUnits p q →* normOneFrobeniusGroup p q).range) :
    X = ⊤ := by
  classical
  let U : Subgroup (normOneFrobeniusGroup p q) :=
    (SemidirectProduct.inr : normOneUnits p q →* normOneFrobeniusGroup p q).range
  have hnot_le : ¬ X ≤ U := by
    intro hXle
    exact hne (le_antisymm hXle hUle)
  change ¬ ∀ g, g ∈ X → g ∈ U at hnot_le
  rw [not_forall] at hnot_le
  obtain ⟨g, hg⟩ := hnot_le
  obtain ⟨hgX, hgU⟩ := Classical.not_imp.mp hg
  have hgleft_ne : g.left.toAdd ≠ 0 := by
    intro hzero
    apply hgU
    refine ⟨g.right, ?_⟩
    rw [← SemidirectProduct.inl_left_mul_inr_right g]
    rw [← ofAdd_toAdd g.left, hzero]
    simp
  have hright : (SemidirectProduct.inr g.right : normOneFrobeniusGroup p q) ∈ X :=
    hUle ⟨g.right, rfl⟩
  have hleftX : (SemidirectProduct.inl g.left : normOneFrobeniusGroup p q) ∈ X := by
    have hprod :
        g * (SemidirectProduct.inr g.right : normOneFrobeniusGroup p q)⁻¹ ∈ X :=
      X.mul_mem hgX (X.inv_mem hright)
    have hprod_eq :
        g * (SemidirectProduct.inr g.right : normOneFrobeniusGroup p q)⁻¹ =
          SemidirectProduct.inl g.left := by
      simpa [SemidirectProduct.inl_left_mul_inr_right g] using
        (mul_inv_cancel_right
          (SemidirectProduct.inl g.left : normOneFrobeniusGroup p q)
          (SemidirectProduct.inr g.right : normOneFrobeniusGroup p q))
    rwa [hprod_eq] at hprod
  refine normOneFrobeniusSubgroup_eq_top_of_inr_range_le_of_exists_inl
    p q hq hA X hUle ?_
  exact ⟨g.left.toAdd, hgleft_ne, by simpa [ofAdd_toAdd] using hleftX⟩

end AppC.NormSet

end

section
namespace AppC.NormSet

open scoped Pointwise

open Polynomial Finset

variable (p q : ℕ)

lemma normN_zero [Fact p.Prime] (hq : 0 < q) :
    normN p q (0 : GaloisField p q) = 0 := by
  simp only [normN]
  exact Finset.prod_eq_zero (Finset.mem_range.mpr hq) (by simp)

lemma ne_zero_of_mem_normSetE [Fact p.Prime] (hq : 0 < q) {a : GaloisField p q}
    (ha : a ∈ normSetE p q) : a ≠ 0 := by
  intro h
  have := ha.1
  rw [h, normN_zero p q hq] at this
  exact zero_ne_one this

lemma two_sub_ne_zero_of_mem_normSetE [Fact p.Prime] (hq : 0 < q) {a : GaloisField p q}
    (ha : a ∈ normSetE p q) : (2 : GaloisField p q) - a ≠ 0 := by
  intro h
  have := ha.2
  rw [h, normN_zero p q hq] at this
  exact zero_ne_one this

noncomputable def normOneUnitOfMemNormSetE [Fact p.Prime] (hq : 0 < q)
    {a : GaloisField p q} (ha : a ∈ normSetE p q) : normOneUnits p q :=
  let u : (GaloisField p q)ˣ := Units.mk0 a (ne_zero_of_mem_normSetE p q hq ha)
  ⟨u, (mem_normOneUnits_iff_normN p q hq.ne' u).mpr ha.1⟩

@[simp] theorem normOneUnitOfMemNormSetE_coe [Fact p.Prime] (hq : 0 < q)
    {a : GaloisField p q} (ha : a ∈ normSetE p q) :
    (((normOneUnitOfMemNormSetE p q hq ha : normOneUnits p q) :
        (GaloisField p q)ˣ) : GaloisField p q) = a := by
  rfl

noncomputable def normOnePairOfMemNormSetE [Fact p.Prime] (hq : 0 < q)
    {a : GaloisField p q} (ha : a ∈ normSetE p q) :
    normOneUnits p q × normOneUnits p q :=
  (normOneUnitOfMemNormSetE p q hq ha,
    normOneUnitOfMemNormSetE p q hq (two_sub_mem_normSetE p q ha))

@[simp] theorem normOnePairOfMemNormSetE_fst_coe [Fact p.Prime] (hq : 0 < q)
    {a : GaloisField p q} (ha : a ∈ normSetE p q) :
    ((((normOnePairOfMemNormSetE p q hq ha).1 : normOneUnits p q) :
        (GaloisField p q)ˣ) : GaloisField p q) = a := by
  rfl

@[simp] theorem normOnePairOfMemNormSetE_snd_coe [Fact p.Prime] (hq : 0 < q)
    {a : GaloisField p q} (ha : a ∈ normSetE p q) :
    ((((normOnePairOfMemNormSetE p q hq ha).2 : normOneUnits p q) :
        (GaloisField p q)ˣ) : GaloisField p q) = (2 : GaloisField p q) - a := by
  rfl

lemma normN_inv [Fact p.Prime] (a : GaloisField p q) :
    normN p q a⁻¹ = (normN p q a)⁻¹ := by
  simp [normN, inv_pow, Finset.prod_inv_distrib]

def normSetETwistedNormOneStep [Fact p.Prime] (φ : MulAut (normOneUnits p q)) : Prop :=
  ∀ u : normOneUnits p q,
    (((u : normOneUnits p q) : (GaloisField p q)ˣ) : GaloisField p q) ∈ normSetE p q →
      (((twistedInv φ u : normOneUnits p q) : (GaloisField p q)ˣ) :
          GaloisField p q) ∈ normSetE p q

theorem normSetE_eq_inv_of_twisted_normOne_step [Fact p.Prime] (hq : 0 < q)
    (hpodd : Odd p) (φ : MulAut (normOneUnits p q)) (hφp : φ ^ p = 1)
    (hstep : normSetETwistedNormOneStep p q φ) :
    normSetE p q = (normSetE p q)⁻¹ := by
  classical
  let EUnits : Set (normOneUnits p q) :=
    {u | (((u : normOneUnits p q) : (GaloisField p q)ˣ) : GaloisField p q) ∈
      normSetE p q}
  have hinv_units : ∀ u : normOneUnits p q, u ∈ EUnits → u⁻¹ ∈ EUnits := by
    exact inv_mem_of_twistedInv_step φ EUnits hpodd hφp hstep
  ext a
  constructor
  · intro ha
    rw [Set.mem_inv]
    let u0 : (GaloisField p q)ˣ := Units.mk0 a (ne_zero_of_mem_normSetE p q hq ha)
    have hu0 : u0 ∈ normOneUnits p q := by
      rw [mem_normOneUnits_iff_normN p q hq.ne' u0]
      simpa [u0] using ha.1
    let u : normOneUnits p q := ⟨u0, hu0⟩
    have hu : u ∈ EUnits := by
      simpa [EUnits, u, u0] using ha
    have hui := hinv_units u hu
    simpa [EUnits, u, u0] using hui
  · intro ha
    rw [Set.mem_inv] at ha
    let u0 : (GaloisField p q)ˣ := Units.mk0 a⁻¹ (ne_zero_of_mem_normSetE p q hq ha)
    have hu0 : u0 ∈ normOneUnits p q := by
      rw [mem_normOneUnits_iff_normN p q hq.ne' u0]
      simpa [u0] using ha.1
    let u : normOneUnits p q := ⟨u0, hu0⟩
    have hu : u ∈ EUnits := by
      simpa [EUnits, u, u0] using ha
    have hui := hinv_units u hu
    simpa [EUnits, u, u0] using hui

lemma inv_mem_normSetE_of_normN_two_mul_sub_one [Fact p.Prime] (hq : 0 < q)
    {a : GaloisField p q} (ha : a ∈ normSetE p q)
    (hrel : normN p q ((2 : GaloisField p q) * a - 1) = 1) :
    a⁻¹ ∈ normSetE p q := by
  have ha0 : a ≠ 0 := ne_zero_of_mem_normSetE p q hq ha
  refine ⟨?_, ?_⟩
  · rw [normN_inv, ha.1, inv_one]
  · have hcalc :
        (2 : GaloisField p q) - a⁻¹ = a⁻¹ * ((2 : GaloisField p q) * a - 1) := by
      field_simp [ha0]
    rw [hcalc, normN_mul, normN_inv, ha.1, inv_one, one_mul, hrel]

theorem normSetE_eq_inv_of_forall_normN_two_mul_sub_one [Fact p.Prime] (hq : 0 < q)
    (hrel : ∀ a : GaloisField p q, a ∈ normSetE p q →
      normN p q ((2 : GaloisField p q) * a - 1) = 1) :
    normSetE p q = (normSetE p q)⁻¹ := by
  ext a
  constructor
  · intro ha
    rw [Set.mem_inv]
    exact inv_mem_normSetE_of_normN_two_mul_sub_one p q hq ha (hrel a ha)
  · intro ha
    rw [Set.mem_inv] at ha
    simpa using inv_mem_normSetE_of_normN_two_mul_sub_one p q hq ha (hrel a⁻¹ ha)

theorem forall_normN_two_mul_sub_one_of_normSetE_eq_inv [Fact p.Prime] (hq : 0 < q)
    (hEinv : normSetE p q = (normSetE p q)⁻¹) :
    ∀ a : GaloisField p q, a ∈ normSetE p q →
      normN p q ((2 : GaloisField p q) * a - 1) = 1 := by
  intro a ha
  have ha0 : a ≠ 0 := ne_zero_of_mem_normSetE p q hq ha
  have hainv : a⁻¹ ∈ normSetE p q := by
    have ha_invset : a ∈ (normSetE p q)⁻¹ := by
      rw [← hEinv]
      exact ha
    rwa [Set.mem_inv] at ha_invset
  have hcalc :
      (2 : GaloisField p q) * a - 1 = a * ((2 : GaloisField p q) - a⁻¹) := by
    field_simp [ha0]
  rw [hcalc, normN_mul, ha.1, hainv.2, one_mul]

theorem forall_normN_two_mul_sub_one_of_twisted_normOne_step [Fact p.Prime] (hq : 0 < q)
    (hpodd : Odd p) (φ : MulAut (normOneUnits p q)) (hφp : φ ^ p = 1)
    (hstep : normSetETwistedNormOneStep p q φ) :
    ∀ a : GaloisField p q, a ∈ normSetE p q →
      normN p q ((2 : GaloisField p q) * a - 1) = 1 := by
  exact forall_normN_two_mul_sub_one_of_normSetE_eq_inv p q hq
    (normSetE_eq_inv_of_twisted_normOne_step p q hq hpodd φ hφp hstep)

noncomputable def dSeq [Fact p.Prime] (a : GaloisField p q) (k : ℕ) : GaloisField p q :=
  (k : GaloisField p q) + 1 - (k : GaloisField p q) * a

@[simp] lemma dSeq_zero [Fact p.Prime] (a : GaloisField p q) : dSeq p q a 0 = 1 := by
  simp [dSeq]

lemma dSeq_one [Fact p.Prime] (a : GaloisField p q) : dSeq p q a 1 = 2 - a := by
  simp only [dSeq, Nat.cast_one, one_mul]; ring

lemma dSeq_recurrence [Fact p.Prime] (a : GaloisField p q) (k : ℕ) :
    dSeq p q a (k + 2) = 2 * dSeq p q a (k + 1) - dSeq p q a k := by
  simp only [dSeq]
  push_cast
  ring

noncomputable def tauIter [Fact p.Prime] (a : GaloisField p q) (k : ℕ) : GaloisField p q :=
  Nat.rec a (fun _ prev => (2 - prev)⁻¹) k

@[simp] lemma tauIter_zero [Fact p.Prime] (a : GaloisField p q) : tauIter p q a 0 = a := rfl

lemma tauIter_succ [Fact p.Prime] (a : GaloisField p q) (k : ℕ) :
    tauIter p q a (k + 1) = (2 - tauIter p q a k)⁻¹ := rfl

lemma tauIter_mem [Fact p.Prime] {a : GaloisField p q}
    (hEinv : normSetE p q = (normSetE p q)⁻¹) (ha : a ∈ normSetE p q) :
    ∀ k, tauIter p q a k ∈ normSetE p q := by
  intro k
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    rw [tauIter_succ]
    have h2 : (2 - tauIter p q a k) ∈ normSetE p q := two_sub_mem_normSetE p q ih
    rw [hEinv] at h2
    rwa [Set.mem_inv] at h2

lemma tauIter_eq_dSeq_div [Fact p.Prime] (hq : 0 < q) {a : GaloisField p q}
    (hEinv : normSetE p q = (normSetE p q)⁻¹) (ha : a ∈ normSetE p q) :
    ∀ k, dSeq p q a (k + 1) ≠ 0 ∧
      tauIter p q a (k + 1) = dSeq p q a k / dSeq p q a (k + 1) := by
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [dSeq_one]; exact two_sub_ne_zero_of_mem_normSetE p q hq ha
    · rw [tauIter_succ, tauIter_zero, dSeq_zero, dSeq_one, one_div]
  | succ k ih =>
    obtain ⟨hd1, htau⟩ := ih
    have hmem : tauIter p q a (k + 1) ∈ normSetE p q := tauIter_mem p q hEinv ha (k + 1)
    have hne : (2 : GaloisField p q) - tauIter p q a (k + 1) ≠ 0 :=
      two_sub_ne_zero_of_mem_normSetE p q hq hmem
    have hkey : (2 : GaloisField p q) - tauIter p q a (k + 1)
        = dSeq p q a (k + 2) / dSeq p q a (k + 1) := by
      rw [htau, dSeq_recurrence]
      field_simp
    refine ⟨?_, ?_⟩
    · intro hcontra
      apply hne
      rw [hkey, hcontra, zero_div]
    · rw [tauIter_succ, hkey, inv_div]

lemma tauIter_mul_dSeq [Fact p.Prime] (hq : 0 < q) {a : GaloisField p q}
    (hEinv : normSetE p q = (normSetE p q)⁻¹) (ha : a ∈ normSetE p q) (k : ℕ) :
    tauIter p q a (k + 1) * dSeq p q a (k + 1) = dSeq p q a k := by
  obtain ⟨hd1, htau⟩ := tauIter_eq_dSeq_div p q hq hEinv ha k
  rw [htau, div_mul_cancel₀ _ hd1]

lemma normN_dSeq_eq_one [Fact p.Prime] (hq : 0 < q) {a : GaloisField p q}
    (hEinv : normSetE p q = (normSetE p q)⁻¹) (ha : a ∈ normSetE p q) :
    ∀ k, normN p q (dSeq p q a k) = 1 := by
  intro k
  induction k with
  | zero => rw [dSeq_zero]; exact normN_one p q
  | succ k ih =>
    have hmul := tauIter_mul_dSeq p q hq hEinv ha k
    have h1 : normN p q (tauIter p q a (k + 1)) = 1 := (tauIter_mem p q hEinv ha (k + 1)).1
    have hcong := congrArg (normN p q) hmul
    rw [normN_mul, h1, one_mul] at hcong
    rw [hcong]; exact ih

lemma natCast_pow_pPow [Fact p.Prime] (k i : ℕ) :
    ((k : GaloisField p q)) ^ (p ^ i) = (k : GaloisField p q) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih]
    have hk : ((k : ℕ) : GaloisField p q)
        = algebraMap (ZMod p) (GaloisField p q) (k : ZMod p) := (map_natCast _ k).symm
    rw [hk, ← map_pow, ZMod.pow_card]

theorem lemmaC1 [Fact p.Prime] (hq : q.Prime)
    (hEinv : normSetE p q = (normSetE p q)⁻¹)
    (hcard : 2 ≤ (normSetE p q).ncard) :
    p ≤ q := by
  classical

  obtain ⟨a, ha, hane⟩ := exists_mem_normSetE_ne_one p q hcard
  have h1a : (1 : GaloisField p q) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hane)
  have : CharP (GaloisField p q) p := by
    rw [← Algebra.charP_iff (ZMod p) (GaloisField p q) p]; exact ZMod.charP p

  set P : (GaloisField p q)[X] :=
    (∏ i ∈ Finset.range q, (C ((1 - a) ^ (p ^ i)) * X + C 1)) - C 1 with hP_def
  have hcne : ∀ i, ((1 - a) ^ (p ^ i) : GaloisField p q) ≠ 0 := fun i => pow_ne_zero _ h1a
  have hfac_ne : ∀ i ∈ Finset.range q,
      (C ((1 - a) ^ (p ^ i)) * X + C 1 : (GaloisField p q)[X]) ≠ 0 := by
    intro i _ hz
    have hd1 := natDegree_linear (a := (1 - a) ^ (p ^ i)) (b := (1 : GaloisField p q)) (hcne i)
    rw [hz, natDegree_zero] at hd1
    exact one_ne_zero hd1.symm

  have hdeg : P.natDegree = q := by
    rw [hP_def, natDegree_sub_C, natDegree_prod _ _ hfac_ne,
      Finset.sum_congr rfl (fun i _ => natDegree_linear (b := (1 : GaloisField p q)) (hcne i)),
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

  have hPne : P ≠ 0 := by
    intro hz
    have h0 := hdeg
    rw [hz, natDegree_zero] at h0
    have := hq.pos
    omega

  have heval : ∀ k : ℕ, P.eval ((k : ℕ) : GaloisField p q) = 0 := by
    intro k
    rw [hP_def, eval_sub, eval_C, eval_prod]
    have hprod : ∏ i ∈ Finset.range q,
        (C ((1 - a) ^ (p ^ i)) * X + C 1 : (GaloisField p q)[X]).eval ((k : ℕ) : GaloisField p q)
          = 1 := by
      have hstep : ∀ i ∈ Finset.range q,
          (C ((1 - a) ^ (p ^ i)) * X + C 1 : (GaloisField p q)[X]).eval
            ((k : ℕ) : GaloisField p q)
            = ((1 - a) * ((k : ℕ) : GaloisField p q) + 1) ^ (p ^ i) := by
        intro i _
        simp only [eval_add, eval_mul, eval_C, eval_X]
        rw [add_pow_char_pow, mul_pow, one_pow, natCast_pow_pPow]
      rw [Finset.prod_congr rfl hstep, ← normN]
      have hd : (1 - a) * ((k : ℕ) : GaloisField p q) + 1 = dSeq p q a k := by
        rw [dSeq]; ring
      rw [hd]
      exact normN_dSeq_eq_one p q hq.pos hEinv ha k
    rw [hprod]; ring

  have hinj : Set.InjOn ((Nat.cast : ℕ → GaloisField p q))
      (↑(Finset.range p)) := by
    rw [Finset.coe_range]; exact CharP.natCast_injOn_Iio (GaloisField p q) p
  have hScard : ((Finset.range p).image ((Nat.cast : ℕ → GaloisField p q))).card = p := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hSsub : (Finset.range p).image ((Nat.cast : ℕ → GaloisField p q))
      ⊆ P.roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨k, _, rfl⟩ := hx
    rw [Multiset.mem_toFinset, mem_roots']
    exact ⟨hPne, heval k⟩
  calc p = ((Finset.range p).image ((Nat.cast : ℕ → GaloisField p q))).card := hScard.symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hSsub
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ = q := hdeg

lemma exists_rootFree_cubic [Fact p.Prime] (hpodd : Odd p) :
    ∃ c : ZMod p, ∀ x : ZMod p, x * (x - 2) * (x - c) + (x - 1) ≠ 0 := by
  have h3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    rcases hpodd with ⟨k, hk⟩; omega
  have : NeZero p := ⟨by omega⟩
  have h02 : (0 : ZMod p) ≠ 2 := by
    intro h
    have h2cast : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h.symm
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h2cast
    have := Nat.le_of_dvd (by norm_num) h2cast
    omega
  by_contra hcon
  push Not at hcon
  choose g hg using hcon

  have hg0 : ∀ c, g c ≠ 0 := by
    intro c h
    have hgc := hg c; rw [h] at hgc
    exact one_ne_zero (by linear_combination -hgc)
  have hg2 : ∀ c, g c ≠ 2 := by
    intro c h
    have hgc := hg c; rw [h] at hgc
    exact one_ne_zero (by linear_combination hgc)

  have hinj : Function.Injective g := by
    intro c1 c2 h
    have e1 := hg c1
    have e2 := hg c2
    rw [h] at e1
    have hdne : g c2 * (g c2 - 2) ≠ 0 := mul_ne_zero (hg0 c2) (sub_ne_zero.mpr (hg2 c2))
    have hfactor : g c2 * (g c2 - 2) * (g c2 - c1) = g c2 * (g c2 - 2) * (g c2 - c2) := by
      linear_combination e1 - e2
    have hsub := mul_left_cancel₀ hdne hfactor
    linear_combination -hsub

  have himg : Finset.univ.image g ⊆ (Finset.univ : Finset (ZMod p)) \ {0, 2} := by
    intro y hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨c, rfl⟩ := hy
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    exact ⟨hg0 c, hg2 c⟩
  have hc1 : (Finset.univ.image g).card = p := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]
  have hcard02 : ({0, 2} : Finset (ZMod p)).card = 2 := Finset.card_pair h02
  have hdisj : Disjoint (Finset.univ.image g) ({0, 2} : Finset (ZMod p)) := by
    rw [Finset.disjoint_left]
    intro a ha ha2
    have := himg ha
    rw [Finset.mem_sdiff] at this
    exact this.2 ha2
  have key : (Finset.univ.image g).card + ({0, 2} : Finset (ZMod p)).card ≤ p :=
    calc (Finset.univ.image g).card + ({0, 2} : Finset (ZMod p)).card
        = (Finset.univ.image g ∪ {0, 2}).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = p := by rw [Finset.card_univ, ZMod.card]
  rw [hc1, hcard02] at key
  omega

noncomputable def fCubic (c : ZMod p) : (ZMod p)[X] :=
  X * (X - C 2) * (X - C c) + (X - C 1)

lemma fCubic_eval (c x : ZMod p) :
    (fCubic p c).eval x = x * (x - 2) * (x - c) + (x - 1) := by
  simp [fCubic]

lemma fCubic_natDegree [Fact p.Prime] (c : ZMod p) : (fCubic p c).natDegree = 3 := by
  unfold fCubic
  compute_degree!

lemma fCubic_irreducible [Fact p.Prime] (c : ZMod p)
    (h : ∀ x : ZMod p, x * (x - 2) * (x - c) + (x - 1) ≠ 0) :
    Irreducible (fCubic p c) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [Finset.mem_Icc, fCubic_natDegree]; omega
  · intro x hx
    rw [IsRoot, fCubic_eval] at hx
    exact h x hx

lemma exists_root_fCubic [Fact p.Prime] (c : ZMod p) (hirr : Irreducible (fCubic p c)) :
    ∃ a : GaloisField p 3, (Polynomial.aeval a) (fCubic p c) = 0 := by
  have : Fact (Irreducible (fCubic p c)) := ⟨hirr⟩
  have : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  have hne : fCubic p c ≠ 0 := hirr.ne_zero
  have : FiniteDimensional (ZMod p) (AdjoinRoot (fCubic p c)) :=
    (AdjoinRoot.powerBasis hne).basis.finiteDimensional_of_finite
  have : Finite (AdjoinRoot (fCubic p c)) := Module.finite_of_finite (ZMod p)
  have : Fintype (AdjoinRoot (fCubic p c)) := Fintype.ofFinite _
  have hfr : Module.finrank (ZMod p) (AdjoinRoot (fCubic p c)) = 3 := by
    rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim, fCubic_natDegree]
  have hcard : Nat.card (AdjoinRoot (fCubic p c)) = p ^ 3 := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), hfr, ZMod.card]
  let e := GaloisField.algEquivGaloisField p 3 hcard
  refine ⟨e (AdjoinRoot.root (fCubic p c)), ?_⟩
  rw [Polynomial.aeval_algHom_apply]
  have hr : (Polynomial.aeval (AdjoinRoot.root (fCubic p c))) (fCubic p c) = 0 := by
    rw [Polynomial.aeval_def, AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.eval₂_root (fCubic p c)
  rw [hr, map_zero]

lemma aeval_pow_p [Fact p.Prime] (a : GaloisField p q) (f : (ZMod p)[X]) :
    (Polynomial.aeval a f) ^ p = Polynomial.aeval (a ^ p) f := by
  have : CharP (GaloisField p q) p := by
    rw [← Algebra.charP_iff (ZMod p) (GaloisField p q) p]; exact ZMod.charP p
  have key : (frobenius (GaloisField p q) p).comp (Polynomial.aeval (R := ZMod p) a).toRingHom
      = (Polynomial.aeval (R := ZMod p) (a ^ p)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro b
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_C, frobenius_def]
      rw [← map_pow, ZMod.pow_card]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_X, frobenius_def]
  have h := RingHom.congr_fun key f
  simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, frobenius_def]
    using h

lemma root_not_mem_range [Fact p.Prime] {c : ZMod p} {a : GaloisField p 3}
    (hroot : (Polynomial.aeval a) (fCubic p c) = 0)
    (hrf : ∀ x : ZMod p, x * (x - 2) * (x - c) + (x - 1) ≠ 0) :
    a ∉ Set.range (algebraMap (ZMod p) (GaloisField p 3)) := by
  rintro ⟨b, rfl⟩
  refine hrf b ?_
  rw [← fCubic_eval, ← Polynomial.coe_aeval_eq_eval]
  exact (Polynomial.aeval_algebraMap_eq_zero_iff_of_injective
    (algebraMap (ZMod p) (GaloisField p 3)).injective).mp hroot

lemma mem_range_of_pow_p_eq_self [Fact p.Prime] {x : GaloisField p q} (hx : x ^ p = x) :
    x ∈ Set.range (algebraMap (ZMod p) (GaloisField p q)) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  set f : (GaloisField p q)[X] := X ^ p - X with hf
  have hfne : f ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ (Fact.out : p.Prime).one_lt
  have hfdeg : f.natDegree = p :=
    FiniteField.X_pow_card_sub_X_natDegree_eq _ (Fact.out : p.Prime).one_lt
  have hsub : (Finset.univ.image (algebraMap (ZMod p) (GaloisField p q))) ⊆ f.roots.toFinset := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨b, _, rfl⟩ := hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hfne, Polynomial.IsRoot, hf]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← map_pow, ZMod.pow_card, sub_self]
  have hxroot : x ∈ f.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hfne, Polynomial.IsRoot, hf]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hx, sub_self]
  have hcardimg : (Finset.univ.image (algebraMap (ZMod p) (GaloisField p q))).card = p := by
    rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) (GaloisField p q)).injective,
      Finset.card_univ, ZMod.card]
  have hcardroots : f.roots.toFinset.card ≤ p :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans_eq hfdeg)
  have heq : Finset.univ.image (algebraMap (ZMod p) (GaloisField p q)) = f.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcardimg]; exact hcardroots)
  rw [← heq, Finset.mem_image] at hxroot
  obtain ⟨b, _, hb⟩ := hxroot
  exact ⟨b, hb⟩

lemma fCubic_monic [Fact p.Prime] (c : ZMod p) : (fCubic p c).Monic := by
  unfold fCubic; monicity!

lemma normN_three [Fact p.Prime] (a : GaloisField p 3) :
    normN p 3 a = a * a ^ p * a ^ (p ^ 2) := by
  rw [normN, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one]
  simp only [pow_zero, pow_one]

lemma exists_mem_normSetE_three [Fact p.Prime] (hpodd : Odd p) :
    ∃ a : GaloisField p 3, a ∈ normSetE p 3 ∧ a ≠ 1 := by
  classical
  obtain ⟨c, hrf⟩ := exists_rootFree_cubic p hpodd
  have hirr := fCubic_irreducible p c hrf
  obtain ⟨a, hroot⟩ := exists_root_fCubic p c hirr
  have ha_notmem := root_not_mem_range p hroot hrf
  have : Fintype (GaloisField p 3) := Fintype.ofFinite _
  have : CharP (GaloisField p 3) p := by
    rw [← Algebra.charP_iff (ZMod p) (GaloisField p 3) p]; exact ZMod.charP p
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).pos.ne'

  have hpow3 : a ^ (p ^ 3) = a := by
    have hc3 : Fintype.card (GaloisField p 3) = p ^ 3 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p 3 (by norm_num)]
    rw [← hc3]; exact FiniteField.pow_card a
  have hb1 : a ^ (p ^ 2) = (a ^ p) ^ p := by rw [← pow_mul, pow_two]
  have hb2p : (a ^ (p ^ 2)) ^ p = a := by
    rw [← pow_mul, show p ^ 2 * p = p ^ 3 from by ring, hpow3]

  have hd01 : a ^ p ≠ a := fun h => ha_notmem (mem_range_of_pow_p_eq_self p 3 h)
  have hd02 : a ^ (p ^ 2) ≠ a := fun h => hd01 (by have := hb2p; rwa [h] at this)
  have hd12 : a ^ p ≠ a ^ (p ^ 2) := fun h => hd02 (by
    calc a ^ (p ^ 2) = (a ^ p) ^ p := hb1
      _ = (a ^ (p ^ 2)) ^ p := by rw [h]
      _ = a := hb2p)

  set g : (GaloisField p 3)[X] := (fCubic p c).map (algebraMap (ZMod p) (GaloisField p 3)) with hg
  have hgeval : ∀ x : GaloisField p 3, g.eval x = (Polynomial.aeval x) (fCubic p c) := by
    intro x; rw [hg, Polynomial.eval_map, ← Polynomial.aeval_def]
  have hgmonic : g.Monic := (fCubic_monic p c).map _
  have hgne : g ≠ 0 := hgmonic.ne_zero
  have hgdeg : g.natDegree = 3 := by rw [hg, (fCubic_monic p c).natDegree_map, fCubic_natDegree]
  have haevalp : (Polynomial.aeval (a ^ p)) (fCubic p c) = 0 := by
    rw [← aeval_pow_p, hroot, zero_pow hp0]
  have haevalp2 : (Polynomial.aeval (a ^ (p ^ 2))) (fCubic p c) = 0 := by
    rw [hb1, ← aeval_pow_p, haevalp, zero_pow hp0]
  have hra : g.eval a = 0 := by rw [hgeval]; exact hroot
  have hrap : g.eval (a ^ p) = 0 := by rw [hgeval]; exact haevalp
  have hrap2 : g.eval (a ^ (p ^ 2)) = 0 := by rw [hgeval]; exact haevalp2

  set s : Multiset (GaloisField p 3) := {a, a ^ p, a ^ (p ^ 2)} with hs
  have hs_card : s.card = 3 := rfl
  have hs_nodup : s.Nodup := by
    simp only [hs, Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons,
      Multiset.mem_singleton, Multiset.nodup_singleton, not_or, and_true]
    exact ⟨⟨fun h => hd01 h.symm, fun h => hd02 h.symm⟩, fun h => hd12 h⟩
  have hs_le : s ≤ g.roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ s
    · rw [Multiset.count_eq_one_of_mem hs_nodup hx]
      refine Multiset.one_le_count_iff_mem.mpr ?_
      rw [Polynomial.mem_roots hgne]
      simp only [hs, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hra
      · exact hrap
      · exact hrap2
    · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
  have hcard_le : g.roots.card ≤ s.card := by
    rw [hs_card]; exact (Polynomial.card_roots' g).trans_eq hgdeg
  have hgroots : g.roots = s := (Multiset.eq_of_le_of_card_le hs_le hcard_le).symm
  have hgprod : g = (s.map (fun r => X - C r)).prod := by
    rw [← hgroots]
    exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hgmonic
      (by rw [hgroots, hs_card]; exact hgdeg.symm)).symm

  have hprodeval : ∀ x : GaloisField p 3,
      g.eval x = (x - a) * (x - a ^ p) * (x - a ^ (p ^ 2)) := by
    intro x
    rw [hgprod, hs]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    ring
  have h2pow : (2 : GaloisField p 3) ^ p = 2 := by
    rw [show (2 : GaloisField p 3) = algebraMap (ZMod p) (GaloisField p 3) 2 from
      (map_ofNat _ 2).symm, ← map_pow, ZMod.pow_card]
  have hfc0 : (fCubic p c).eval 0 = -1 := by rw [fCubic_eval]; ring
  have hfc2 : (fCubic p c).eval 2 = 1 := by rw [fCubic_eval]; ring
  have hN_a : normN p 3 a = 1 := by
    have h0 : g.eval 0 = -1 := by
      rw [hgeval,
        show (0 : GaloisField p 3) = algebraMap (ZMod p) (GaloisField p 3) 0 from
          (map_zero _).symm,
        Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, hfc0, map_neg, map_one]
    rw [hprodeval] at h0
    rw [normN_three]
    linear_combination -h0
  have hN_2a : normN p 3 (2 - a) = 1 := by
    have h2 : g.eval 2 = 1 := by
      rw [hgeval,
        show (2 : GaloisField p 3) = algebraMap (ZMod p) (GaloisField p 3) 2 from
          (map_ofNat _ 2).symm,
        Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval, hfc2, map_one]
    rw [hprodeval] at h2
    rw [normN_three]
    have e1 : (2 - a) ^ p = 2 - a ^ p := by rw [sub_pow_char, h2pow]
    have e2 : (2 - a) ^ (p ^ 2) = 2 - a ^ (p ^ 2) := by
      have hpp : (2 - a) ^ (p ^ 2) = ((2 - a) ^ p) ^ p := by rw [← pow_mul, pow_two]
      rw [hpp, e1, sub_pow_char, h2pow, ← hb1]
    rw [e1, e2]
    linear_combination h2
  exact ⟨a, ⟨hN_a, hN_2a⟩, fun h => ha_notmem ⟨1, by rw [h]; simp⟩⟩

theorem normSetE_ncard_ge_two_of_eq_three [Fact p.Prime] (hpodd : Odd p) :
    2 ≤ (normSetE p 3).ncard := by
  obtain ⟨a, ha, hane⟩ := exists_mem_normSetE_three p hpodd
  have hsub : ({1, a} : Set (GaloisField p 3)) ⊆ normSetE p 3 := by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨one_mem_normSetE p 3, ha⟩
  calc
    (2 : ℕ) = ({1, a} : Set (GaloisField p 3)).ncard :=
      (Set.ncard_pair (Ne.symm hane)).symm
    _ ≤ (normSetE p 3).ncard := Set.ncard_le_ncard hsub (normSetE p 3).toFinite

end AppC.NormSet

end

section
namespace AppC

open scoped Pointwise

def conditionA (p q : ℕ) : Prop :=
  Nat.Coprime ((p ^ q - 1) / (p - 1)) (p - 1)

noncomputable def primeLine (p q : ℕ) [Fact p.Prime] :
    Subgroup (NormSet.normOneFrobeniusGroup p q) :=
  NormSet.normOneFrobeniusSubspaceKernel p q
    (Submodule.span (ZMod p) ({(1 : GaloisField p q)} : Set (GaloisField p q)))

theorem card_span_singleton_one (p q : ℕ) [Fact p.Prime] :
    Nat.card (Submodule.span (ZMod p) ({(1 : GaloisField p q)} : Set (GaloisField p q))) = p := by
  have hinj : Function.Injective
      (LinearMap.toSpanSingleton (ZMod p) (GaloisField p q) 1) := by
    intro a b hab
    have : (algebraMap (ZMod p) (GaloisField p q)) a =
        (algebraMap (ZMod p) (GaloisField p q)) b := by
      simpa [LinearMap.toSpanSingleton_apply, Algebra.smul_def] using hab
    exact FaithfulSMul.algebraMap_injective (ZMod p) (GaloisField p q) this
  rw [LinearMap.span_singleton_eq_range]
  have : Nat.card (LinearMap.range (LinearMap.toSpanSingleton (ZMod p) (GaloisField p q) 1)) =
      Nat.card (ZMod p) := (Nat.card_congr (Equiv.ofInjective _ hinj)).symm
  rw [this, Nat.card_eq_fintype_card, ZMod.card]

theorem card_primeLine (p q : ℕ) [Fact p.Prime] : Nat.card (primeLine p q) = p := by
  rw [primeLine, NormSet.normOneFrobeniusSubspaceKernel,
    Subgroup.card_map_of_injective SemidirectProduct.inl_injective]
  exact card_span_singleton_one p q

noncomputable def primeLineElement (p q : ℕ) [Fact p.Prime] (c : ZMod p) :
    NormSet.normOneFrobeniusGroup p q :=
  SemidirectProduct.inl (Multiplicative.ofAdd (algebraMap (ZMod p) (GaloisField p q) c))

noncomputable def primeLineGenerator (p q : ℕ) [Fact p.Prime] :
    NormSet.normOneFrobeniusGroup p q :=
  SemidirectProduct.inl (Multiplicative.ofAdd (1 : GaloisField p q))

structure HypothesisBAbstract (p q : ℕ) [Fact p.Prime] (G : Type*) [Group G] where

  sigma : NormSet.normOneFrobeniusGroup p q →* G

  sigma_injective : Function.Injective sigma

  Q : Subgroup G

  Q_finite : Finite Q

  Q_commutative : IsMulCommutative Q

  Q_pPrime : ¬ p ∣ Nat.card Q

  y : G

  y_mem_Q : y ∈ Q

  primeLine_normalizes_Q :
    (primeLine p q).map sigma ≤ Subgroup.normalizer (Q : Set G)

  primeLine_conj_normalizes_U :
    MulAut.conj y • ((primeLine p q).map sigma) ≤
      Subgroup.normalizer
        (((NormSet.normOneFrobeniusComplement p q).map sigma : Subgroup G) : Set G)

section Data

variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

structure FieldNormalizerData (p q : ℕ) [Fact p.Prime] (G : Type*) [Group G]
    extends HypothesisBAbstract p q G where

  P : Subgroup G

  U : Subgroup G

  W2 : Subgroup G

  sigma_P_eq_P : (NormSet.normOneFrobeniusKernel p q).map sigma = P

  sigma_U_eq_U : (NormSet.normOneFrobeniusComplement p q).map sigma = U

  sigma_P0_eq_W2 : (primeLine p q).map sigma = W2

  q_prime : q.Prime

  p_odd : Odd p

  cyclotomic_coprime : conditionA p q

namespace FieldNormalizerData

theorem W2_normalizes_Q (data : FieldNormalizerData p q G) :
    data.W2 ≤ Subgroup.normalizer (data.Q : Set G) := by
  rw [← data.sigma_P0_eq_W2]
  exact data.primeLine_normalizes_Q

theorem zmod_two_ne_zero (data : FieldNormalizerData p q G) : (2 : ZMod p) ≠ 0 := by
  intro hzero
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hdvd : (p : ℕ) ∣ 2 := by
    have h : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast hzero
    exact (ZMod.natCast_eq_zero_iff 2 p).mp h
  have hple : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have h2 : p = 2 := le_antisymm hple (Fact.out : p.Prime).two_le
  rcases data.p_odd with ⟨k, hk⟩
  omega

theorem card_W2 (data : FieldNormalizerData p q G) : Nat.card data.W2 = p := by
  rw [← data.sigma_P0_eq_W2, Subgroup.card_map_of_injective data.sigma_injective]
  exact card_primeLine p q

theorem eq_one_of_mem_Q_of_pow_p_eq_one (data : FieldNormalizerData p q G)
    {x : G} (hx : x ∈ data.Q) (hxp : x ^ p = 1) : x = 1 := by
  have := data.Q_finite
  have hord : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one hxp
  rcases (Nat.Prime.eq_one_or_self_of_dvd (Fact.out : p.Prime) _ hord) with h1 | hp
  · exact orderOf_eq_one_iff.mp h1
  · exfalso
    refine data.Q_pPrime ?_
    have hsub : orderOf (⟨x, hx⟩ : data.Q) = orderOf x :=
      (orderOf_injective data.Q.subtype Subtype.val_injective ⟨x, hx⟩).symm
    have : orderOf (⟨x, hx⟩ : data.Q) ∣ Nat.card data.Q := orderOf_dvd_natCard _
    rw [hsub, hp] at this
    exact this

theorem W2_conj_y_normalizes_U (data : FieldNormalizerData p q G) :
    MulAut.conj data.y • data.W2 ≤ Subgroup.normalizer (data.U : Set G) := by
  rw [← data.sigma_P0_eq_W2, ← data.sigma_U_eq_U]
  exact data.primeLine_conj_normalizes_U

end FieldNormalizerData

noncomputable def HypothesisBAbstract.toFieldNormalizerData (hb : HypothesisBAbstract p q G)
    (hq : q.Prime) (hp_odd : Odd p) (hA : conditionA p q) : FieldNormalizerData p q G where
  toHypothesisBAbstract := hb
  P := (NormSet.normOneFrobeniusKernel p q).map hb.sigma
  U := (NormSet.normOneFrobeniusComplement p q).map hb.sigma
  W2 := (primeLine p q).map hb.sigma
  sigma_P_eq_P := rfl
  sigma_U_eq_U := rfl
  sigma_P0_eq_W2 := rfl
  q_prime := hq
  p_odd := hp_odd
  cyclotomic_coprime := hA

end Data

end AppC

end

section
namespace AppC

theorem normOneFrobeniusKernel_sup_complement_eq_top (p q : ℕ) [Fact p.Prime] :
    NormSet.normOneFrobeniusKernel p q ⊔ NormSet.normOneFrobeniusComplement p q = ⊤ := by
  apply le_antisymm le_top
  intro g _
  rw [← SemidirectProduct.inl_left_mul_inr_right g]
  exact Subgroup.mul_mem_sup ⟨g.left, rfl⟩ ⟨g.right, rfl⟩

theorem primeLineElement_mem (p q : ℕ) [Fact p.Prime]
    (c : ZMod p) :
    primeLineElement p q c ∈ primeLine p q := by
  dsimp [primeLineElement, primeLine, AppC.primeLine]
  rw [AppC.NormSet.mem_normOneFrobeniusSubspaceKernel_inl]
  have h1 : (1 : GaloisField p q) ∈
      Submodule.span (ZMod p)
        ({(1 : GaloisField p q)} :
          Set (GaloisField p q)) :=
    Submodule.subset_span (by simp)
  simpa [Algebra.smul_def] using
    (Submodule.smul_mem
      (Submodule.span (ZMod p)
        ({(1 : GaloisField p q)} :
          Set (GaloisField p q))) c h1)

theorem primeLineElement_neg (p q : ℕ) [Fact p.Prime]
    (c : ZMod p) :
    primeLineElement p q (-c) =
      (primeLineElement p q c)⁻¹ := by
  simp [primeLineElement]

theorem primeLineElement_one (p q : ℕ) [Fact p.Prime] :
    primeLineElement p q 1 = primeLineGenerator p q := by
  simp [primeLineElement, primeLineGenerator]

theorem primeLineGenerator_mem (p q : ℕ) [Fact p.Prime] :
    primeLineGenerator p q ∈ primeLine p q := by
  dsimp [primeLineGenerator, primeLine, AppC.primeLine]
  rw [AppC.NormSet.mem_normOneFrobeniusSubspaceKernel_inl]
  exact Submodule.subset_span (by simp)

theorem primeLineGenerator_ne_one (p q : ℕ) [Fact p.Prime] :
    primeLineGenerator p q ≠ 1 := by
  intro h
  have hfield : (1 : GaloisField p q) = 0 :=
    ofAdd_eq_one.mp (SemidirectProduct.inl_inj.mp h)
  exact one_ne_zero hfield


theorem primeLineGenerator_pow_p (p q : ℕ) [Fact p.Prime] :
    (primeLineGenerator p q) ^ p = 1 := by
  have : CharP (GaloisField p q) p := by
    rw [← Algebra.charP_iff (ZMod p) (GaloisField p q)
      p]
    exact ZMod.charP p
  dsimp [primeLineGenerator]
  let inlHom :
      AppC.NormSet.additiveFieldGroup p q →*
        NormSet.normOneFrobeniusGroup p q := SemidirectProduct.inl
  rw [← map_pow inlHom, ← map_one inlHom, SemidirectProduct.inl_inj]
  rw [← ofAdd_nsmul]
  congr
  simp

theorem exists_normOneUnit_ne_one (p q : ℕ) [Fact p.Prime] (hq : 1 < q) :
    ∃ u : NormSet.normOneUnits p q, u ≠ 1 := by
  have : Nontrivial (NormSet.normOneUnits p q) :=
    Finite.one_lt_card_iff_nontrivial.mp (NormSet.normOneUnits_card_gt_one p q hq)
  exact exists_ne 1

theorem normOneUnits_card_coprime_p (p q : ℕ) [Fact p.Prime] (hq : q ≠ 0) :
    Nat.Coprime p (Nat.card (NormSet.normOneUnits p q)) := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  rw [NormSet.normOneUnits_card p q hq, ← Nat.geomSum_eq hp2 q]
  have hsum :
      (∑ k ∈ Finset.range q, p ^ k) =
        (∑ k ∈ Finset.range (q - 1), p ^ (k + 1)) + 1 := by
    rw [show q = (q - 1) + 1 by omega]
    rw [Finset.sum_range_succ']
    simp
  rw [hsum, add_comm]
  have hdiv : p ∣ ∑ k ∈ Finset.range (q - 1), p ^ (k + 1) :=
    Finset.dvd_sum fun k _ => dvd_pow_self p (Nat.succ_ne_zero k)
  rw [Nat.coprime_add_iff_left hdiv]
  exact Nat.coprime_one_right p

theorem normOneFrobeniusKernel_pow_p_eq_one (p q : ℕ) [Fact p.Prime]
    {x : NormSet.normOneFrobeniusGroup p q} (hx : x ∈ NormSet.normOneFrobeniusKernel p q) :
    x ^ p = 1 := by
  have : CharP (GaloisField p q) p := by
    rw [← Algebra.charP_iff (ZMod p) (GaloisField p q) p]
    exact ZMod.charP p
  rcases hx with ⟨a, rfl⟩
  let inlHom :
      NormSet.additiveFieldGroup p q →* NormSet.normOneFrobeniusGroup p q :=
    SemidirectProduct.inl
  rw [← map_pow inlHom, ← map_one inlHom, SemidirectProduct.inl_inj]
  rw [← ofAdd_toAdd a, ← ofAdd_nsmul]
  congr
  simp

theorem normOneFrobeniusGroup_right_eq_one_of_pow_p_eq_one (p q : ℕ) [Fact p.Prime]
    (hq : q ≠ 0) (x : NormSet.normOneFrobeniusGroup p q) (hx : x ^ p = 1) :
    (SemidirectProduct.rightHom x : NormSet.normOneUnits p q) = 1 := by
  have hright_pow :
      (SemidirectProduct.rightHom x : NormSet.normOneUnits p q) ^ p = 1 := by
    have h := congrArg
      (SemidirectProduct.rightHom :
        NormSet.normOneFrobeniusGroup p q →* NormSet.normOneUnits p q) hx
    rw [map_pow] at h
    simpa using h
  have horder_p :
      orderOf (SemidirectProduct.rightHom x : NormSet.normOneUnits p q) ∣ p :=
    orderOf_dvd_of_pow_eq_one hright_pow
  have horder_card :
      orderOf (SemidirectProduct.rightHom x : NormSet.normOneUnits p q) ∣
        Nat.card (NormSet.normOneUnits p q) :=
    orderOf_dvd_natCard (SemidirectProduct.rightHom x : NormSet.normOneUnits p q)
  have horder_one :
      orderOf (SemidirectProduct.rightHom x : NormSet.normOneUnits p q) = 1 :=
    Nat.eq_one_of_dvd_coprimes (normOneUnits_card_coprime_p p q hq) horder_p horder_card
  exact orderOf_eq_one_iff.mp horder_one

theorem normOneFrobeniusGroup_mem_kernel_of_pow_p_eq_one (p q : ℕ) [Fact p.Prime]
    (hq : q ≠ 0) (x : NormSet.normOneFrobeniusGroup p q) (hx : x ^ p = 1) :
    x ∈ NormSet.normOneFrobeniusKernel p q := by
  have hright := normOneFrobeniusGroup_right_eq_one_of_pow_p_eq_one p q hq x hx
  have hright' : x.right = 1 := by
    simpa [SemidirectProduct.rightHom_eq_right] using hright
  refine ⟨x.left, ?_⟩
  calc
    SemidirectProduct.inl x.left =
        (SemidirectProduct.inl x.left : NormSet.normOneFrobeniusGroup p q) * 1 := by simp
    _ = (SemidirectProduct.inl x.left : NormSet.normOneFrobeniusGroup p q) *
        SemidirectProduct.inr x.right := by rw [hright']; simp
    _ = x := SemidirectProduct.inl_left_mul_inr_right x

noncomputable def additiveFrobeniusHom (p q : ℕ) [Fact p.Prime] :
    NormSet.additiveFieldGroup p q →* NormSet.additiveFieldGroup p q where
  toFun x := Multiplicative.ofAdd (x.toAdd ^ p)
  map_one' := by
    apply Multiplicative.toAdd.injective
    simp [(Fact.out : Nat.Prime p).ne_zero]
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    exact (AppC.NormSet.add_pow_p
      p q x.toAdd y.toAdd).symm

noncomputable def normOneUnitsFrobeniusHom (p q : ℕ) [Fact p.Prime] :
    NormSet.normOneUnits p q →* NormSet.normOneUnits p q where
  toFun u := u ^ p
  map_one' := by simp
  map_mul' u v := by
    rw [mul_pow]

noncomputable def frobeniusHom (p q : ℕ) [Fact p.Prime] :
    NormSet.normOneFrobeniusGroup p q →* NormSet.normOneFrobeniusGroup p q :=
  SemidirectProduct.map
    (additiveFrobeniusHom p q)
    (normOneUnitsFrobeniusHom p q)
    (by
      intro u
      ext x
      apply Multiplicative.toAdd.injective
      change (((u : (GaloisField p q)ˣ) :
              GaloisField p q) * x) ^ p =
            (((u ^ p : NormSet.normOneUnits p q) :
                  (GaloisField p q)ˣ) :
                GaloisField p q) * x ^ p
      simpa [map_pow] using
        (mul_pow (((u : (GaloisField p q)ˣ) :
          GaloisField p q)) x p))

@[simp]
theorem frobeniusHom_inl (p q : ℕ) [Fact p.Prime]
    (x : NormSet.additiveFieldGroup p q) :
    frobeniusHom p q (SemidirectProduct.inl x) =
      SemidirectProduct.inl (Multiplicative.ofAdd (x.toAdd ^ p)) := by
  simp [frobeniusHom, additiveFrobeniusHom]

@[simp]
theorem frobeniusHom_inr (p q : ℕ) [Fact p.Prime]
    (u : NormSet.normOneUnits p q) :
    frobeniusHom p q
        (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q) =
      SemidirectProduct.inr (u ^ p) := by
  simp [frobeniusHom, normOneUnitsFrobeniusHom]

theorem frobeniusHom_primeLineElement (p q : ℕ) [Fact p.Prime] (c : ZMod p) :
    frobeniusHom p q (primeLineElement p q c) = primeLineElement p q c := by
  rw [primeLineElement, frobeniusHom_inl, SemidirectProduct.inl_inj]
  change (algebraMap (ZMod p) (GaloisField p q) c) ^ p =
    algebraMap (ZMod p) (GaloisField p q) c
  rw [← map_pow, ZMod.pow_card]

theorem frobeniusHom_primeLineGenerator (p q : ℕ) [Fact p.Prime] :
    frobeniusHom p q (primeLineGenerator p q) = primeLineGenerator p q := by
  simpa [primeLineElement_one] using frobeniusHom_primeLineElement p q 1

end AppC

end

section
namespace AppC

open scoped Pointwise

def normSetGeneratorRelation (p q : ℕ) [Fact p.Prime] : Prop :=
  ∀ a : GaloisField p q, a ∈ NormSet.normSetE p q →
    NormSet.normN p q ((2 : GaloisField p q) * a - 1) = 1

def normSetTwistedNormOneStep (p q : ℕ) [Fact p.Prime] : Prop :=
  ∃ φ : MulAut (NormSet.normOneUnits p q),
    φ ^ p = 1 ∧ NormSet.normSetETwistedNormOneStep p q φ

theorem normSetGeneratorRelation_of_twisted_normOne_step (p q : ℕ) [Fact p.Prime] (hq : 0 < q)
    (hp_odd : Odd p) :
    normSetTwistedNormOneStep p q → normSetGeneratorRelation p q := by
  rintro ⟨φ, hφp, hstep⟩
  exact NormSet.forall_normN_two_mul_sub_one_of_twisted_normOne_step p q hq hp_odd φ hφp hstep

variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

namespace FieldNormalizerData

noncomputable def s (data : FieldNormalizerData p q G) : G :=
  data.sigma (primeLineGenerator p q)

theorem s_mem_W2 (data : FieldNormalizerData p q G) :
    data.s ∈ data.W2 := by
  rw [← data.sigma_P0_eq_W2]
  exact ⟨primeLineGenerator p q,
    primeLineGenerator_mem p q, rfl⟩

theorem s_mem_P (data : FieldNormalizerData p q G) :
    data.s ∈ data.P := by
  rw [← data.sigma_P_eq_P]
  refine ⟨primeLineGenerator p q, ?_, rfl⟩
  dsimp [primeLineGenerator, NormSet.normOneFrobeniusKernel]
  exact ⟨Multiplicative.ofAdd (1 : GaloisField p q), rfl⟩

theorem s_zpow_mem_P (data : FieldNormalizerData p q G)
    (n : ℤ) :
    data.s ^ n ∈ data.P :=
  data.P.zpow_mem data.s_mem_P n

theorem s_zpow_mem_P_sup_U (data : FieldNormalizerData p q G) (n : ℤ) :
    data.s ^ n ∈ data.P ⊔ data.U :=
  (le_sup_left : data.P ≤ data.P ⊔ data.U) (data.s_zpow_mem_P n)

theorem s_zpow_eq_primeLineElement (data : FieldNormalizerData p q G) (n : ℤ) :
    data.s ^ n =
      data.sigma (primeLineElement p q (n : ZMod p)) := by
  calc
    data.s ^ n = data.sigma ((primeLineGenerator p q) ^ n) := by
      rw [s, map_zpow]
    _ = data.sigma (primeLineElement p q (n : ZMod p)) := by
      congr 1
      dsimp [primeLineElement, primeLineGenerator]
      rw [← map_zpow (SemidirectProduct.inl :
        NormSet.additiveFieldGroup p q →*
          NormSet.normOneFrobeniusGroup p q)]
      rw [SemidirectProduct.inl_inj]
      rw [← ofAdd_zsmul]
      congr 1
      simp [zsmul_eq_mul]

theorem s_zpow_neg_two_eq_primeLineElement_neg_two
    (data : FieldNormalizerData p q G) :
    data.s ^ (-2 : ℤ) =
      data.sigma (primeLineElement p q (-2 : ZMod p)) := by
  dsimp [s, primeLineElement, primeLineGenerator]
  let F := GaloisField p q
  let H := NormSet.normOneFrobeniusGroup p q
  have hpow_two :
      (SemidirectProduct.inl (Multiplicative.ofAdd (1 : F)) : H) ^ 2 =
        SemidirectProduct.inl (Multiplicative.ofAdd (2 : F)) := by
    rw [pow_two, ← map_mul (SemidirectProduct.inl :
      NormSet.additiveFieldGroup p q →* H)]
    congr
    apply Multiplicative.toAdd.injective
    change (1 : F) + 1 = 2
    ring
  have hneg_two :
      (algebraMap (ZMod p) F (-2 : ZMod p)) = -(2 : F) := by
    simp only [map_neg, map_ofNat]
  rw [← map_zpow]
  congr
  rw [zpow_neg, hneg_two]
  change ((SemidirectProduct.inl (Multiplicative.ofAdd (1 : F)) : H) ^ 2)⁻¹ =
    SemidirectProduct.inl (Multiplicative.ofAdd (-(2 : F)))
  have hpow_two_inv := congrArg Inv.inv hpow_two
  exact hpow_two_inv.trans (by simp [F])

theorem s_ne_one (data : FieldNormalizerData p q G) :
    data.s ≠ 1 := by
  intro hs
  exact primeLineGenerator_ne_one p q
    (data.sigma_injective (by simpa [s] using hs))

theorem s_pow_p_eq_one (data : FieldNormalizerData p q G) :
    data.s ^ p = 1 := by
  simpa [s] using congrArg data.sigma (primeLineGenerator_pow_p p q)

theorem s_orderOf_eq_p (data : FieldNormalizerData p q G) :
    orderOf data.s = p := by
  have hdiv : orderOf data.s ∣ p :=
    orderOf_dvd_of_pow_eq_one data.s_pow_p_eq_one
  rcases (Fact.out : Nat.Prime p).eq_one_or_self_of_dvd (orderOf data.s) hdiv with h | h
  · exact False.elim (data.s_ne_one (orderOf_eq_one_iff.mp h))
  · exact h

instance finite_W2 (data : FieldNormalizerData p q G) : Finite data.W2 :=
  Nat.finite_of_card_ne_zero (by rw [data.card_W2]; exact (Fact.out : Nat.Prime p).ne_zero)

instance finite_Q (data : FieldNormalizerData p q G) : Finite data.Q := data.Q_finite

theorem setFinite_W2 (data : FieldNormalizerData p q G) : (↑data.W2 : Set G).Finite :=
  Set.finite_coe_iff.mp (finite_W2 data)

theorem setFinite_Q (data : FieldNormalizerData p q G) : (↑data.Q : Set G).Finite :=
  Set.finite_coe_iff.mp (finite_Q data)

theorem setFinite_W2_sup_Q (data : FieldNormalizerData p q G) :
    ((data.W2 ⊔ data.Q : Subgroup G) : Set G).Finite := by
  rw [Subgroup.coe_mul_of_left_le_normalizer_right data.W2 data.Q data.W2_normalizes_Q]
  exact data.setFinite_W2.mul data.setFinite_Q

instance finite_W2_sup_Q (data : FieldNormalizerData p q G) :
    Finite ↥(data.W2 ⊔ data.Q) := data.setFinite_W2_sup_Q.to_subtype

theorem W2_eq_zpowers_s (data : FieldNormalizerData p q G) :
    data.W2 = Subgroup.zpowers data.s := by
  have hsle : Subgroup.zpowers data.s ≤ data.W2 :=
    Subgroup.zpowers_le.mpr data.s_mem_W2
  have hcard : Nat.card ↥data.W2 ≤ Nat.card ↥(Subgroup.zpowers data.s) := by
    rw [Nat.card_zpowers, data.s_orderOf_eq_p, data.card_W2]
  exact (Subgroup.eq_of_le_of_card_ge hsle hcard).symm

theorem W2_le_P (data : FieldNormalizerData p q G) :
    data.W2 ≤ data.P := by
  rw [data.W2_eq_zpowers_s]
  exact Subgroup.zpowers_le.mpr data.s_mem_P

theorem W2_isPGroup (data : FieldNormalizerData p q G) :
    IsPGroup p data.W2 := by
  rw [IsPGroup.iff_card]
  exact ⟨1, by rw [pow_one]; exact data.card_W2⟩

theorem s_normalizes_Q (data : FieldNormalizerData p q G) :
    data.s ∈ Subgroup.normalizer (data.Q : Set G) :=
  data.W2_normalizes_Q data.s_mem_W2

noncomputable def normOneUnitsToU (data : FieldNormalizerData p q G) :
    NormSet.normOneUnits p q →* data.U :=
  { toFun := fun u =>
      ⟨data.sigma (SemidirectProduct.inr u), by
        rw [← data.sigma_U_eq_U]
        exact ⟨SemidirectProduct.inr u, ⟨u, rfl⟩, rfl⟩⟩
    map_one' := by
      ext
      simp
    map_mul' := by
      intro u v
      ext
      simp }

theorem normOneUnitsToU_injective (data : FieldNormalizerData p q G) :
    Function.Injective data.normOneUnitsToU := by
  intro u v h
  have hsig : data.sigma (SemidirectProduct.inr u) = data.sigma (SemidirectProduct.inr v) :=
    congrArg Subtype.val h
  exact SemidirectProduct.inr_injective (data.sigma_injective hsig)

theorem normOneUnitsToU_surjective (data : FieldNormalizerData p q G) :
    Function.Surjective data.normOneUnitsToU := by
  intro u
  have hu : (u : G) ∈ (NormSet.normOneFrobeniusComplement p q).map data.sigma := by
    rw [data.sigma_U_eq_U]
    exact u.property
  rcases hu with ⟨x, hxU, hx⟩
  rcases hxU with ⟨u0, rfl⟩
  refine ⟨u0, ?_⟩
  ext
  exact hx

noncomputable def normOneUnitsEquivU (data : FieldNormalizerData p q G) :
    NormSet.normOneUnits p q ≃* data.U :=
  MulEquiv.ofBijective data.normOneUnitsToU
    ⟨data.normOneUnitsToU_injective, data.normOneUnitsToU_surjective⟩

theorem P_sup_U_eq_sigma_top (data : FieldNormalizerData p q G) :
    data.P ⊔ data.U =
      (⊤ : Subgroup (NormSet.normOneFrobeniusGroup p q)).map data.sigma := by
  calc
    data.P ⊔ data.U =
        (NormSet.normOneFrobeniusKernel p q).map data.sigma ⊔
          (NormSet.normOneFrobeniusComplement p q).map data.sigma := by
      rw [data.sigma_P_eq_P, data.sigma_U_eq_U]
    _ = (NormSet.normOneFrobeniusKernel p q ⊔
          NormSet.normOneFrobeniusComplement p q).map data.sigma := by
      rw [Subgroup.map_sup]
    _ = (⊤ : Subgroup (NormSet.normOneFrobeniusGroup p q)).map data.sigma := by
      rw [normOneFrobeniusKernel_sup_complement_eq_top p q]

theorem P_pow_p_eq_one (data : FieldNormalizerData p q G)
    {x : G} (hx : x ∈ data.P) :
    x ^ p = 1 := by
  rw [← data.sigma_P_eq_P] at hx
  rcases hx with ⟨h, hhK, hh⟩
  have hhpow := normOneFrobeniusKernel_pow_p_eq_one p q hhK
  calc
    x ^ p = (data.sigma h) ^ p := by rw [hh]
    _ = data.sigma (h ^ p) := by rw [map_pow]
    _ = 1 := by rw [hhpow, map_one]

theorem mem_P_of_mem_P_sup_U_of_pow_p_eq_one
    (data : FieldNormalizerData p q G)
    {x : G} (hxPU : x ∈ data.P ⊔ data.U) (hxp : x ^ p = 1) :
    x ∈ data.P := by
  have hxrange : x ∈ (⊤ : Subgroup (NormSet.normOneFrobeniusGroup p q)).map data.sigma := by
    rwa [← data.P_sup_U_eq_sigma_top]
  rcases hxrange with ⟨h, _hhtop, hh⟩
  have hhp : h ^ p = 1 := data.sigma_injective (by
    calc
      data.sigma (h ^ p) = (data.sigma h) ^ p := by rw [map_pow]
      _ = x ^ p := by rw [hh]
      _ = 1 := hxp
      _ = data.sigma 1 := by rw [map_one])
  have hhK := normOneFrobeniusGroup_mem_kernel_of_pow_p_eq_one p q data.q_prime.ne_zero h hhp
  rw [← data.sigma_P_eq_P]
  exact ⟨h, hhK, hh⟩

theorem normalizer_P_sup_U_le_normalizer_P
    (data : FieldNormalizerData p q G) :
    Subgroup.normalizer ((data.P ⊔ data.U : Subgroup G) : Set G) ≤
      Subgroup.normalizer (data.P : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff] at hg ⊢
  intro x
  constructor
  · intro hxP
    have hxPU : x ∈ data.P ⊔ data.U := (le_sup_left : data.P ≤
      data.P ⊔ data.U) hxP
    have hconjPU : g * x * g⁻¹ ∈ data.P ⊔ data.U := (hg x).mp hxPU
    have hxpow : x ^ p = 1 := data.P_pow_p_eq_one hxP
    have hconjpow : (g * x * g⁻¹) ^ p = 1 := by
      have h := congrArg (MulAut.conj g) hxpow
      rw [map_pow] at h
      simpa [MulAut.conj_apply] using h
    exact data.mem_P_of_mem_P_sup_U_of_pow_p_eq_one hconjPU hconjpow
  · intro hxconjP
    have hconjPU : g * x * g⁻¹ ∈ data.P ⊔ data.U :=
      (le_sup_left : data.P ≤ data.P ⊔ data.U) hxconjP
    have hxPU : x ∈ data.P ⊔ data.U := (hg x).mpr hconjPU
    have hconjpow : (g * x * g⁻¹) ^ p = 1 := data.P_pow_p_eq_one hxconjP
    have hxpow : x ^ p = 1 := by
      have h := congrArg (MulAut.conj g⁻¹) hconjpow
      rw [map_pow] at h
      have hback : MulAut.conj g⁻¹ (g * x * g⁻¹) = x := by
        simp
        group
      rw [hback] at h
      simpa [MulAut.conj_apply] using h
    exact data.mem_P_of_mem_P_sup_U_of_pow_p_eq_one hxPU hxpow

theorem subgroup_eq_P_sup_U_of_U_le_of_le_P_sup_U_of_ne_U
    (data : FieldNormalizerData p q G) {X : Subgroup G}
    (hUle : data.U ≤ X) (hXle : X ≤ data.P ⊔ data.U)
    (hne : X ≠ data.U) :
    X = data.P ⊔ data.U := by
  let XH : Subgroup (NormSet.normOneFrobeniusGroup p q) := X.comap data.sigma
  have hXrange : X ≤ data.sigma.range := by
    intro x hx
    have hxPU : x ∈ data.P ⊔ data.U := hXle hx
    rw [data.P_sup_U_eq_sigma_top] at hxPU
    simpa using hxPU
  have hUleH : NormSet.normOneFrobeniusComplement p q ≤ XH := by
    intro g hg
    have hgU : data.sigma g ∈ data.U := by
      rw [← data.sigma_U_eq_U]
      exact ⟨g, hg, rfl⟩
    exact hUle hgU
  have hUleH' :
      (SemidirectProduct.inr : NormSet.normOneUnits p q →*
        NormSet.normOneFrobeniusGroup p q).range ≤ XH := by
    simpa [NormSet.normOneFrobeniusComplement,
      NormSet.normOneFrobeniusComplement] using hUleH
  have hneH : XH ≠ NormSet.normOneFrobeniusComplement p q := by
    intro hXH
    apply hne
    have hmapX : XH.map data.sigma = X := Subgroup.map_comap_eq_self hXrange
    calc
      X = XH.map data.sigma := hmapX.symm
      _ = (NormSet.normOneFrobeniusComplement p q).map data.sigma := by rw [hXH]
      _ = data.U := data.sigma_U_eq_U
  have htopH : XH = ⊤ :=
    NormSet.normOneFrobeniusSubgroup_eq_top_of_inr_range_le_of_ne_inr_range
      (p := p) (q := q) data.q_prime data.cyclotomic_coprime
      XH hUleH'
      (by simpa [NormSet.normOneFrobeniusComplement,
        NormSet.normOneFrobeniusComplement] using hneH)
  have hmapX : XH.map data.sigma = X := Subgroup.map_comap_eq_self hXrange
  calc
    X = XH.map data.sigma := hmapX.symm
    _ = (⊤ : Subgroup (NormSet.normOneFrobeniusGroup p q)).map data.sigma := by rw [htopH]
    _ = data.P ⊔ data.U := data.P_sup_U_eq_sigma_top.symm

theorem exists_normOne_primeLine_normOne (data : FieldNormalizerData p q G)
    (g : NormSet.normOneFrobeniusGroup p q) :
    ∃ c : ZMod p, ∃ u v : NormSet.normOneUnits p q,
      g = (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q) *
        primeLineElement p q c * SemidirectProduct.inr v := by
  simpa [primeLineElement] using
    NormSet.normOneFrobenius_exists_inr_primeLine_inr
      (p := p) (q := q) data.q_prime data.cyclotomic_coprime
      (s := (1 : GaloisField p q)) one_ne_zero g

theorem exists_sigma_normOne_primeLine_normOne_of_mem_PU
    (data : FieldNormalizerData p q G)
    {x : G} (hx : x ∈ data.P ⊔ data.U) :
    ∃ c : ZMod p, ∃ u v : NormSet.normOneUnits p q,
      x = data.sigma (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q) *
        data.sigma (primeLineElement p q c) *
          data.sigma (SemidirectProduct.inr v : NormSet.normOneFrobeniusGroup p q) := by
  have hxmap : x ∈ (⊤ : Subgroup (NormSet.normOneFrobeniusGroup p q)).map data.sigma := by
    rw [← data.P_sup_U_eq_sigma_top]
    exact hx
  rcases hxmap with ⟨g, _hg_top, hg⟩
  rcases data.exists_normOne_primeLine_normOne g with ⟨c, u, v, hgdec⟩
  refine ⟨c, u, v, ?_⟩
  calc
    x = data.sigma g := hg.symm
    _ = data.sigma ((SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q) *
        primeLineElement p q c * SemidirectProduct.inr v) := by
      rw [hgdec]
    _ = data.sigma (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q) *
        data.sigma (primeLineElement p q c) *
          data.sigma (SemidirectProduct.inr v : NormSet.normOneFrobeniusGroup p q) := by
      simp [map_mul]

theorem generatorRelation_step2_primeLine (data : FieldNormalizerData p q G) {c d : ZMod p}
    (u : NormSet.normOneUnits p q)
    (hmem : (primeLineElement p q c *
        (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q) *
          primeLineElement p q d) ∈ NormSet.normOneFrobeniusComplement p q) :
    (c = 0 ∧ d = 0) ∨ (u = 1 ∧ c + d = 0) := by
  have hmem_original :
      ((SemidirectProduct.inl
          (Multiplicative.ofAdd
            ((algebraMap (ZMod p) (GaloisField p q) c) *
              (1 : GaloisField p q))) : NormSet.normOneFrobeniusGroup p q) *
        SemidirectProduct.inr u *
          SemidirectProduct.inl
            (Multiplicative.ofAdd
              ((algebraMap (ZMod p) (GaloisField p q) d) *
                (1 : GaloisField p q)))) ∈
        (SemidirectProduct.inr : NormSet.normOneUnits p q →*
          NormSet.normOneFrobeniusGroup p q).range := by
    simpa [primeLineElement, NormSet.normOneFrobeniusComplement,
      NormSet.normOneFrobeniusComplement] using hmem
  exact
    NormSet.normOneFrobenius_generatorRelation_step2_primeLine
      (p := p) (q := q) data.q_prime data.cyclotomic_coprime
      (s := (1 : GaloisField p q)) one_ne_zero
      (c := c) (d := d) u hmem_original

theorem generatorRelation_step2_primeLine_of_sigma_mem_U
    (data : FieldNormalizerData p q G)
    {c d : ZMod p} (u : NormSet.normOneUnits p q)
    (hmem : data.sigma (primeLineElement p q c) *
        data.sigma (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q) *
          data.sigma (primeLineElement p q d) ∈ data.U) :
    (c = 0 ∧ d = 0) ∨ (u = 1 ∧ c + d = 0) := by
  have hmem_map : data.sigma (primeLineElement p q c) *
        data.sigma (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q) *
          data.sigma (primeLineElement p q d) ∈
      (NormSet.normOneFrobeniusComplement p q).map data.sigma := by
    rwa [data.sigma_U_eq_U]
  rcases hmem_map with ⟨g, hgU, hg⟩
  let prodH : NormSet.normOneFrobeniusGroup p q :=
    primeLineElement p q c *
      (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q) *
        primeLineElement p q d
  have hprod_sigma : data.sigma prodH =
      data.sigma (primeLineElement p q c) *
        data.sigma (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q) *
          data.sigma (primeLineElement p q d) := by
    simp [prodH, map_mul]
  have hg_eq : g = prodH := data.sigma_injective (by
    rw [hg, hprod_sigma])
  have hmemH : prodH ∈ NormSet.normOneFrobeniusComplement p q := by
    simpa [← hg_eq] using hgU
  exact data.generatorRelation_step2_primeLine u hmemH

theorem s_not_normalizes_U (data : FieldNormalizerData p q G) :
    data.s ∉ Subgroup.normalizer (data.U : Set G) := by
  intro hsN
  rcases exists_normOneUnit_ne_one p q data.q_prime.one_lt with ⟨u, hu_ne⟩
  have huU :
      data.sigma (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q) ∈
        data.U := by
    rw [← data.sigma_U_eq_U]
    exact ⟨SemidirectProduct.inr u, ⟨u, rfl⟩, rfl⟩
  have hconjU :
      data.s *
          data.sigma (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q) *
            data.s⁻¹ ∈ data.U :=
    (Subgroup.mem_normalizer_iff.mp hsN
      (data.sigma (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q))).mp huU
  have hsigma_inv :
      data.sigma (primeLineElement p q (-1)) = data.s⁻¹ := by
    rw [primeLineElement_neg p q (1 : ZMod p)]
    simp [s, primeLineElement_one]
  have hmem_step :
      data.sigma (primeLineElement p q 1) *
          data.sigma (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q) *
            data.sigma (primeLineElement p q (-1)) ∈ data.U := by
    simpa [s, primeLineElement_one, hsigma_inv] using hconjU
  have hstep :=
    data.generatorRelation_step2_primeLine_of_sigma_mem_U
      (c := (1 : ZMod p)) (d := (-1 : ZMod p)) u hmem_step
  rcases hstep with hzero | hone
  · have h1_ne_zero : (1 : ZMod p) ≠ 0 := one_ne_zero
    exact h1_ne_zero hzero.1
  · exact hu_ne hone.1

end FieldNormalizerData

end AppC

end

section
namespace AppC

open scoped Pointwise
open scoped BigOperators

variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

namespace FieldNormalizerData

theorem W2_not_le_normalizer_U (data : FieldNormalizerData p q G) :
    ¬ data.W2 ≤ Subgroup.normalizer (data.U : Set G) := by
  intro hW2
  exact data.s_not_normalizes_U (hW2 data.s_mem_W2)

theorem normOneUnitsEquivU_apply_coe (data : FieldNormalizerData p q G)
    (u : NormSet.normOneUnits p q) :
    (data.normOneUnitsEquivU u : G) = data.sigma (SemidirectProduct.inr u) := by
  rfl

noncomputable def P1 (data : FieldNormalizerData p q G) :
    Subgroup G :=
  MulAut.conj data.y • data.W2

noncomputable def t (data : FieldNormalizerData p q G) : G :=
  MulAut.conj data.y data.s

theorem t_mem_P1 (data : FieldNormalizerData p q G) :
    data.t ∈ data.P1 := by
  dsimp [P1, t]
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  convert data.s_mem_W2 using 1
  simp
  group

theorem t_ne_one (data : FieldNormalizerData p q G) :
    data.t ≠ 1 := by
  intro ht
  exact data.s_ne_one ((MulAut.conj data.y).injective (by simpa [t] using ht))

theorem t_pow_p_eq_one (data : FieldNormalizerData p q G) :
    data.t ^ p = 1 := by
  simpa [t, map_pow] using congrArg (MulAut.conj data.y) data.s_pow_p_eq_one

theorem t_orderOf_eq_p (data : FieldNormalizerData p q G) :
    orderOf data.t = p := by
  have hdiv : orderOf data.t ∣ p :=
    orderOf_dvd_of_pow_eq_one data.t_pow_p_eq_one
  rcases (Fact.out : Nat.Prime p).eq_one_or_self_of_dvd (orderOf data.t) hdiv with h | h
  · exact False.elim (data.t_ne_one (orderOf_eq_one_iff.mp h))
  · exact h

theorem P1_eq_zpowers_t (data : FieldNormalizerData p q G) :
    data.P1 = Subgroup.zpowers data.t := by
  rw [P1, data.W2_eq_zpowers_s, Subgroup.pointwise_smul_def]
  simp [t]

instance finite_P1 (data : FieldNormalizerData p q G) : Finite data.P1 :=
  Nat.finite_of_card_ne_zero (by
    rw [data.P1_eq_zpowers_t, Nat.card_zpowers, data.t_orderOf_eq_p]
    exact (Fact.out : Nat.Prime p).ne_zero)

theorem P1_isPGroup (data : FieldNormalizerData p q G) :
    IsPGroup p data.P1 := by
  rw [IsPGroup.iff_card]
  exact ⟨1, by rw [data.P1_eq_zpowers_t, Nat.card_zpowers, data.t_orderOf_eq_p, pow_one]⟩

theorem t_mem_Q_sup_W2 (data : FieldNormalizerData p q G) :
    data.t ∈ data.Q ⊔ data.W2 := by
  have hy_inv : data.y⁻¹ ∈ data.Q := inv_mem data.y_mem_Q
  have hsy : data.s * data.y⁻¹ * data.s⁻¹ ∈ data.Q := by
    simpa using (Subgroup.mem_normalizer_iff.mp data.s_normalizes_Q data.y⁻¹).mp hy_inv
  have hq : data.y * data.s * data.y⁻¹ * data.s⁻¹ ∈ data.Q := by
    simpa [mul_assoc] using mul_mem data.y_mem_Q hsy
  have hprod : (data.y * data.s * data.y⁻¹ * data.s⁻¹) * data.s ∈
      data.Q ⊔ data.W2 := by
    exact mul_mem
      ((le_sup_left : data.Q ≤ data.Q ⊔ data.W2) hq)
      ((le_sup_right : data.W2 ≤ data.Q ⊔ data.W2) data.s_mem_W2)
  convert hprod using 1
  dsimp [t]
  group

theorem P1_le_Q_sup_W2 (data : FieldNormalizerData p q G) :
    data.P1 ≤ data.Q ⊔ data.W2 := by
  rw [data.P1_eq_zpowers_t]
  exact Subgroup.zpowers_le.mpr data.t_mem_Q_sup_W2

theorem P1_le_W2_sup_Q (data : FieldNormalizerData p q G) :
    data.P1 ≤ data.W2 ⊔ data.Q := by
  intro x hx
  have hx' := data.P1_le_Q_sup_W2 hx
  simpa [sup_comm] using hx'

theorem t_mem_of_t_sq_mem (data : FieldNormalizerData p q G)
    {N : Subgroup G} (ht2 : data.t ^ 2 ∈ N) :
    data.t ∈ N := by
  rcases data.p_odd with ⟨k, hp⟩
  have ht_pow : (data.t ^ 2) ^ (k + 1) = data.t := by
    calc
      (data.t ^ 2) ^ (k + 1) = data.t ^ (2 * (k + 1)) := by rw [pow_mul]
      _ = data.t ^ (p + 1) := by
        congr 1
        omega
      _ = data.t := by
        rw [pow_succ, data.t_pow_p_eq_one, one_mul]
  simpa [ht_pow] using N.pow_mem ht2 (k + 1)

theorem P1_le_normalizer_P_of_t_sq_mem
    (data : FieldNormalizerData p q G)
    (ht2 : data.t ^ 2 ∈ Subgroup.normalizer (data.P : Set G)) :
    data.P1 ≤ Subgroup.normalizer (data.P : Set G) := by
  rw [data.P1_eq_zpowers_t]
  exact Subgroup.zpowers_le.mpr (data.t_mem_of_t_sq_mem ht2)

theorem P1_normalizes_U (data : FieldNormalizerData p q G) :
    data.P1 ≤ Subgroup.normalizer (data.U : Set G) := by
  simpa [P1] using data.W2_conj_y_normalizes_U

theorem P1_ne_W2 (data : FieldNormalizerData p q G) :
    data.P1 ≠ data.W2 := by
  intro hP1
  exact data.W2_not_le_normalizer_U (by
    intro x hxW2
    exact data.P1_normalizes_U (by simpa [hP1] using hxW2))

theorem t_normalizes_U (data : FieldNormalizerData p q G) :
    data.t ∈ Subgroup.normalizer (data.U : Set G) :=
  data.P1_normalizes_U data.t_mem_P1

theorem t_pow_normalizes_U (data : FieldNormalizerData p q G) (n : ℕ) :
    data.t ^ n ∈ Subgroup.normalizer (data.U : Set G) :=
  pow_mem data.t_normalizes_U n

theorem P_sup_U_inf_conj_eq_U_or_eq_P_sup_U_of_normalizes_U
    (data : FieldNormalizerData p q G) {g : G}
    (hgU : g ∈ Subgroup.normalizer (data.U : Set G)) :
    (data.P ⊔ data.U) ⊓
        (MulAut.conj g • (data.P ⊔ data.U)) = data.U ∨
      (data.P ⊔ data.U) ⊓
        (MulAut.conj g • (data.P ⊔ data.U)) = data.P ⊔ data.U := by
  let X : Subgroup G :=
    (data.P ⊔ data.U) ⊓ (MulAut.conj g • (data.P ⊔ data.U))
  have hUle : data.U ≤ X := by
    intro u hu
    refine ⟨(le_sup_right : data.U ≤ data.P ⊔ data.U) hu, ?_⟩
    have hU_image : MulAut.conj g '' (data.U : Set G) = data.U :=
      Subgroup.mem_normalizer_iff_conj_image_eq.mp hgU
    have hu_image : u ∈ MulAut.conj g '' (data.U : Set G) := by
      rw [hU_image]
      exact hu
    rcases hu_image with ⟨u0, hu0, hu0_eq⟩
    have hu0_PU : u0 ∈ data.P ⊔ data.U :=
      (le_sup_right : data.U ≤ data.P ⊔ data.U) hu0
    rw [← hu0_eq]
    exact Set.smul_mem_smul_set hu0_PU
  by_cases hX : X = data.U
  · left
    exact hX
  · right
    exact data.subgroup_eq_P_sup_U_of_U_le_of_le_P_sup_U_of_ne_U hUle inf_le_left hX

noncomputable def tConjUAut (data : FieldNormalizerData p q G) : MulAut data.U :=
  data.U.normalizerMonoidHom ⟨data.t, data.t_normalizes_U⟩

theorem tConjUAut_apply_coe (data : FieldNormalizerData p q G) (u : data.U) :
    (data.tConjUAut u : G) = data.t * (u : G) * data.t⁻¹ := by
  rfl

theorem tConjUAut_pow_p_eq_one (data : FieldNormalizerData p q G) : data.tConjUAut ^ p = 1 := by
  have ht_norm :
      (⟨data.t, data.t_normalizes_U⟩ : Subgroup.normalizer (data.U : Set G)) ^
          p = 1 := by
    ext
    exact data.t_pow_p_eq_one
  rw [tConjUAut, ← map_pow, ht_norm, map_one]

noncomputable def tConjNormOneUnitsAut (data : FieldNormalizerData p q G)
    : MulAut (NormSet.normOneUnits p q) :=
  (MulAut.congr data.normOneUnitsEquivU).symm data.tConjUAut

theorem tConjNormOneUnitsAut_pow_p_eq_one (data : FieldNormalizerData p q G)
    : data.tConjNormOneUnitsAut ^ p = 1 := by
  rw [tConjNormOneUnitsAut,
    ← map_pow ((MulAut.congr data.normOneUnitsEquivU).symm) data.tConjUAut p,
    data.tConjUAut_pow_p_eq_one, map_one]

theorem normOneUnitsEquivU_tConjNormOneUnitsAut (data : FieldNormalizerData p q G)
    (u : NormSet.normOneUnits p q) :
    data.normOneUnitsEquivU (data.tConjNormOneUnitsAut u) =
      data.tConjUAut (data.normOneUnitsEquivU u) := by
  simp [tConjNormOneUnitsAut]

theorem normOneUnitsEquivU_tConjNormOneUnitsAut_apply_coe
    (data : FieldNormalizerData p q G)
    (u : NormSet.normOneUnits p q) :
    (data.normOneUnitsEquivU (data.tConjNormOneUnitsAut u) : G) =
      data.t * data.sigma (SemidirectProduct.inr u) * data.t⁻¹ := by
  calc
    (data.normOneUnitsEquivU (data.tConjNormOneUnitsAut u) : G) =
        (data.tConjUAut (data.normOneUnitsEquivU u) : G) := by
      rw [data.normOneUnitsEquivU_tConjNormOneUnitsAut]
    _ = data.t * (data.normOneUnitsEquivU u : G) * data.t⁻¹ :=
      data.tConjUAut_apply_coe (data.normOneUnitsEquivU u)
    _ = data.t * data.sigma (SemidirectProduct.inr u) * data.t⁻¹ := by
      rw [data.normOneUnitsEquivU_apply_coe]

theorem normOneUnitsEquivU_tConjNormOneUnitsAut_pow_apply_coe
    (data : FieldNormalizerData p q G)
    (n : ℕ) (u : NormSet.normOneUnits p q) :
    (data.normOneUnitsEquivU ((data.tConjNormOneUnitsAut ^ n) u) : G) =
      data.t ^ n * data.sigma (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q) *
        (data.t ^ n)⁻¹ := by
  induction n with
  | zero =>
      simp [data.normOneUnitsEquivU_apply_coe]
  | succ n ih =>
      calc
        (data.normOneUnitsEquivU ((data.tConjNormOneUnitsAut ^ (n + 1)) u) : G) =
            data.t *
                (data.normOneUnitsEquivU ((data.tConjNormOneUnitsAut ^ n) u) : G) *
              data.t⁻¹ := by
          rw [pow_succ']
          exact data.normOneUnitsEquivU_tConjNormOneUnitsAut_apply_coe
            ((data.tConjNormOneUnitsAut ^ n) u)
        _ = data.t *
              (data.t ^ n *
                data.sigma (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q) *
                  (data.t ^ n)⁻¹) *
            data.t⁻¹ := by
          rw [ih]
        _ = data.t ^ (n + 1) *
              data.sigma (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q) *
                (data.t ^ (n + 1))⁻¹ := by
          group

theorem t_pow_conj_sigma_inr_eq_sigma_inr_tConjNormOneUnitsAut_pow
    (data : FieldNormalizerData p q G)
    (n : ℕ) (u : NormSet.normOneUnits p q) :
    data.t ^ n * data.sigma (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q) *
        (data.t ^ n)⁻¹ =
      data.sigma
        (SemidirectProduct.inr ((data.tConjNormOneUnitsAut ^ n) u) :
          NormSet.normOneFrobeniusGroup p q) := by
  rw [← data.normOneUnitsEquivU_apply_coe ((data.tConjNormOneUnitsAut ^ n) u)]
  exact (data.normOneUnitsEquivU_tConjNormOneUnitsAut_pow_apply_coe n u).symm

theorem normN_two_mul_sub_one_of_sigma_first_k_three_decomposition
    (data : FieldNormalizerData p q G)
    (w u₁ v₁ : NormSet.normOneUnits p q)
    (hdec : data.s *
          data.sigma (SemidirectProduct.inr w : NormSet.normOneFrobeniusGroup p q) *
        data.s ^ (-2 : ℤ) =
      data.sigma (SemidirectProduct.inr u₁ : NormSet.normOneFrobeniusGroup p q) *
        data.sigma (primeLineElement p q (-1 : ZMod p)) *
          data.sigma (SemidirectProduct.inr v₁ : NormSet.normOneFrobeniusGroup p q)) :
    NormSet.normN p q
      ((2 : GaloisField p q) *
          (((w : NormSet.normOneUnits p q) :
              (GaloisField p q)ˣ) :
              GaloisField p q) - 1) = 1 := by
  let F := GaloisField p q
  let H := NormSet.normOneFrobeniusGroup p q
  have hline_neg_one :
      primeLineElement p q (-1 : ZMod p) =
        (SemidirectProduct.inl (Multiplicative.ofAdd (-(1 : F))) : H) := by
    simp [primeLineElement, F]
  have hline_neg_two :
      primeLineElement p q (-2 : ZMod p) =
        (SemidirectProduct.inl (Multiplicative.ofAdd (-(2 : F))) : H) := by
    simp [primeLineElement, F, map_neg, map_ofNat]
  have hσ :
      data.sigma
          ((SemidirectProduct.inl (Multiplicative.ofAdd (1 : F)) : H) *
              SemidirectProduct.inr w *
            SemidirectProduct.inl (Multiplicative.ofAdd (-(2 : F)))) =
        data.sigma
          ((SemidirectProduct.inr u₁ : H) *
            SemidirectProduct.inl (Multiplicative.ofAdd (-(1 : F))) *
              SemidirectProduct.inr v₁) := by
    calc
      data.sigma
          ((SemidirectProduct.inl (Multiplicative.ofAdd (1 : F)) : H) *
              SemidirectProduct.inr w *
            SemidirectProduct.inl (Multiplicative.ofAdd (-(2 : F)))) =
          data.s * data.sigma (SemidirectProduct.inr w : H) * data.s ^ (-2 : ℤ) := by
        have hs :
            data.s =
              data.sigma
                (SemidirectProduct.inl (Multiplicative.ofAdd (1 : F)) : H) := by
          simp [FieldNormalizerData.s, primeLineGenerator, F]
        have hsneg_two :
            data.s ^ (-2 : ℤ) =
              data.sigma
                (SemidirectProduct.inl (Multiplicative.ofAdd (-(2 : F))) : H) := by
          simpa [hline_neg_two] using data.s_zpow_neg_two_eq_primeLineElement_neg_two
        rw [map_mul, map_mul, hsneg_two, hs]
      _ = data.sigma (SemidirectProduct.inr u₁ : H) *
            data.sigma (primeLineElement p q (-1 : ZMod p)) *
              data.sigma (SemidirectProduct.inr v₁ : H) := by
        exact hdec
      _ = data.sigma
          ((SemidirectProduct.inr u₁ : H) *
            SemidirectProduct.inl (Multiplicative.ofAdd (-(1 : F))) *
              SemidirectProduct.inr v₁) := by
        simp [map_mul, hline_neg_one]
  have hH := data.sigma_injective hσ
  simpa [F] using
    NormSet.normOneFrobenius_normN_two_mul_sub_one_of_first_k_three_decomposition
      (p := p) (q := q) data.q_prime.ne_zero w u₁ v₁ hH

theorem t_normalizes_Q (data : FieldNormalizerData p q G) :
    data.t ∈ Subgroup.normalizer (data.Q : Set G) := by
  have hyN : data.y ∈ Subgroup.normalizer (data.Q : Set G) :=
    Subgroup.le_normalizer data.y_mem_Q
  dsimp [t]
  exact mul_mem (mul_mem hyN data.s_normalizes_Q) (inv_mem hyN)

theorem s_inv_mul_t_mem_Q (data : FieldNormalizerData p q G) :
    data.s⁻¹ * data.t ∈ data.Q := by
  have hsN_inv : data.s⁻¹ ∈ Subgroup.normalizer (data.Q : Set G) :=
    inv_mem data.s_normalizes_Q
  have hconj_y : data.s⁻¹ * data.y * data.s ∈ data.Q := by
    simpa using (Subgroup.mem_normalizer_iff.mp hsN_inv data.y).mp data.y_mem_Q
  have hy_inv : data.y⁻¹ ∈ data.Q := inv_mem data.y_mem_Q
  dsimp [t]
  simpa [mul_assoc] using mul_mem hconj_y hy_inv

private theorem inv_pow_mul_pow_mem_of_inv_mul_mem {H : Subgroup G} {a b : G}
    (haN : a ∈ Subgroup.normalizer (H : Set G)) (hrel : a⁻¹ * b ∈ H) :
    ∀ n : ℕ, (a⁻¹) ^ n * b ^ n ∈ H := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have haN_inv : a⁻¹ ∈ Subgroup.normalizer (H : Set G) := inv_mem haN
      have hconj : a⁻¹ * ((a⁻¹) ^ n * b ^ n) * a ∈ H := by
        simpa using (Subgroup.mem_normalizer_iff.mp haN_inv ((a⁻¹) ^ n * b ^ n)).mp ih
      have hprod : (a⁻¹ * ((a⁻¹) ^ n * b ^ n) * a) * (a⁻¹ * b) ∈ H :=
        mul_mem hconj hrel
      convert hprod using 1
      group

theorem s_inv_pow_mul_t_pow_mem_Q (data : FieldNormalizerData p q G) (n : ℕ) :
    (data.s⁻¹) ^ n * data.t ^ n ∈ data.Q :=
  inv_pow_mul_pow_mem_of_inv_mul_mem data.s_normalizes_Q data.s_inv_mul_t_mem_Q n

theorem Q_mul_comm (data : FieldNormalizerData p q G)
    {x y : G} (hx : x ∈ data.Q) (hy : y ∈ data.Q) :
    x * y = y * x := by
  have := data.Q_commutative
  exact setLike_mul_comm (s := data.Q) hx hy

theorem W2_sup_Q_le_normalizer_Q (data : FieldNormalizerData p q G) :
    data.W2 ⊔ data.Q ≤ Subgroup.normalizer (data.Q : Set G) :=
  sup_le data.W2_normalizes_Q Subgroup.le_normalizer

theorem Q_subgroupOf_W2_sup_Q_normal (data : FieldNormalizerData p q G) :
    (data.Q.subgroupOf (data.W2 ⊔ data.Q)).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer data.W2_sup_Q_le_normalizer_Q

theorem W2_pow_p_eq_one (data : FieldNormalizerData p q G)
    {x : G} (hx : x ∈ data.W2) :
    x ^ p = 1 := by
  have : Finite data.W2 := Nat.finite_of_card_ne_zero (by
    rw [data.card_W2]
    exact (Fact.out : Nat.Prime p).ne_zero)
  have hxpow := pow_card_eq_one' (G := data.W2) (x := (⟨x, hx⟩ : data.W2))
  have hxpow_coe := congrArg Subtype.val hxpow
  simpa [data.card_W2] using hxpow_coe

theorem P_inf_Q_eq_bot (data : FieldNormalizerData p q G) :
    data.P ⊓ data.Q = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  have hxp : x ^ p = 1 := data.P_pow_p_eq_one hx.1
  simpa [Subgroup.mem_bot] using data.eq_one_of_mem_Q_of_pow_p_eq_one hx.2 hxp

theorem P_inf_W2_sup_Q_eq_W2 (data : FieldNormalizerData p q G) :
    data.P ⊓ (data.W2 ⊔ data.Q) = data.W2 := by
  let H : Subgroup G := data.W2 ⊔ data.Q
  apply le_antisymm
  · intro x hx
    have hxP : x ∈ data.P := hx.1
    have hxH : x ∈ H := hx.2
    have : (data.Q.subgroupOf H).Normal := data.Q_subgroupOf_W2_sup_Q_normal
    have hmem : (⟨x, hxH⟩ : H) ∈
        data.W2.subgroupOf H ⊔ data.Q.subgroupOf H := by
      rw [← Subgroup.subgroupOf_sup (le_sup_left : data.W2 ≤ H)
        (le_sup_right : data.Q ≤ H), Subgroup.subgroupOf_self]
      exact Subgroup.mem_top _
    rw [Subgroup.mem_sup_of_normal_right] at hmem
    obtain ⟨⟨w, _hwH⟩, hw, ⟨q, _hqH⟩, hq, heq⟩ := hmem
    have hxeq : x = w * q := (congrArg Subtype.val heq).symm
    have hwW2 : w ∈ data.W2 := hw
    have hqQ : q ∈ data.Q := hq
    have hqP : q ∈ data.P := by
      have : w⁻¹ * x ∈ data.P :=
        data.P.mul_mem (data.P.inv_mem (data.W2_le_P hwW2)) hxP
      rwa [hxeq, ← mul_assoc, inv_mul_cancel, one_mul] at this
    have hq_one : q = 1 := by
      have : q ∈ data.P ⊓ data.Q := ⟨hqP, hqQ⟩
      rw [data.P_inf_Q_eq_bot, Subgroup.mem_bot] at this
      exact this
    rw [hxeq, hq_one, mul_one]
    exact hwW2
  · exact le_inf data.W2_le_P le_sup_left

theorem P1_le_normalizer_W2_of_le_normalizer_P
    (data : FieldNormalizerData p q G)
    (hP1P : data.P1 ≤ Subgroup.normalizer (data.P : Set G)) :
    data.P1 ≤ Subgroup.normalizer (data.W2 : Set G) := by
  let H : Subgroup G := data.W2 ⊔ data.Q
  intro x hxP1
  have hxNP : x ∈ Subgroup.normalizer (data.P : Set G) := hP1P hxP1
  have hxH : x ∈ H := data.P1_le_W2_sup_Q hxP1
  have hxNH : x ∈ Subgroup.normalizer (H : Set G) := Subgroup.le_normalizer hxH
  rw [Subgroup.mem_normalizer_iff] at hxNP hxNH ⊢
  intro y
  constructor
  · intro hyW2
    have hyInf : y ∈ data.P ⊓ H := by
      rw [data.P_inf_W2_sup_Q_eq_W2]
      exact hyW2
    rw [← data.P_inf_W2_sup_Q_eq_W2]
    exact ⟨(hxNP y).mp hyInf.1, (hxNH y).mp hyInf.2⟩
  · intro hconjW2
    have hconjInf : x * y * x⁻¹ ∈ data.P ⊓ H := by
      rw [data.P_inf_W2_sup_Q_eq_W2]
      exact hconjW2
    rw [← data.P_inf_W2_sup_Q_eq_W2]
    exact ⟨(hxNP y).mpr hconjInf.1, (hxNH y).mpr hconjInf.2⟩

theorem W2_inf_Q_eq_bot (data : FieldNormalizerData p q G) :
    data.W2 ⊓ data.Q = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  have hxW2 : x ∈ data.W2 := hx.1
  have hxQ : x ∈ data.Q := hx.2
  have hxp : x ^ p = 1 := data.W2_pow_p_eq_one hxW2
  simpa [Subgroup.mem_bot] using data.eq_one_of_mem_Q_of_pow_p_eq_one hxQ hxp

theorem W2_card_coprime_Q_card (data : FieldNormalizerData p q G) :
    Nat.Coprime (Nat.card ↥data.W2) (Nat.card ↥data.Q) := by
  rw [data.card_W2]
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : Nat.Prime p)).mpr data.Q_pPrime

theorem P1_eq_W2_of_le_normalizer_W2
    (data : FieldNormalizerData p q G)
    (hP1W2 : data.P1 ≤ Subgroup.normalizer (data.W2 : Set G)) :
    data.P1 = data.W2 := by
  let R : Subgroup G := data.W2 ⊔ data.P1
  let H : Subgroup G := data.W2 ⊔ data.Q
  have hR_p : IsPGroup p R := by
    exact IsPGroup.to_sup_of_normal_left' data.W2_isPGroup data.P1_isPGroup hP1W2
  have hW2_le_R : data.W2 ≤ R := le_sup_left
  have hR_le_H : R ≤ H := sup_le le_sup_left data.P1_le_W2_sup_Q
  have : Finite ↥R := (data.setFinite_W2_sup_Q.subset hR_le_H).to_subtype
  obtain ⟨k, hR_card⟩ := (IsPGroup.iff_card (p := p) (G := R)).mp hR_p
  have hW2_card_le_R : Nat.card ↥data.W2 ≤ Nat.card ↥R :=
    Subgroup.card_le_of_le hW2_le_R
  have hk_pos : 0 < k := by
    by_contra hk
    have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    have hp_le_one : p ≤ 1 := by
      simpa [hR_card, hk0, pow_zero, ← data.card_W2] using hW2_card_le_R
    exact (not_lt_of_ge hp_le_one) (Fact.out : Nat.Prime p).one_lt
  have hR_dvd_H : Nat.card ↥R ∣ Nat.card ↥H := Subgroup.card_dvd_of_le hR_le_H
  have hH_card : Nat.card ↥H = p * Nat.card ↥data.Q := by
    have hcard := card_HK_mul_card_inf_eq_card_mul_card data.W2 data.Q
    have hcarrier : (↑H : Set G) = (↑data.W2 * ↑data.Q : Set G) := by
      simpa [H] using
        Subgroup.coe_mul_of_left_le_normalizer_right
          data.W2 data.Q data.W2_normalizes_Q
    rw [data.W2_inf_Q_eq_bot, Subgroup.card_bot, mul_one,
      data.card_W2, ← hcarrier] at hcard
    simpa [H, Nat.card_coe_set_eq] using hcard
  have hpk_dvd : p ^ k ∣ p * Nat.card ↥data.Q := by
    simpa [hR_card, hH_card] using hR_dvd_H
  have hQ_coprime_p : Nat.Coprime (Nat.card ↥data.Q) p := by
    simpa [← data.card_W2] using (data.W2_card_coprime_Q_card).symm
  have hpk_coprime_Q : Nat.Coprime (p ^ k) (Nat.card ↥data.Q) :=
    hQ_coprime_p.symm.pow_left k
  have hpk_dvd_p : p ^ k ∣ p :=
    Nat.Coprime.dvd_of_dvd_mul_right hpk_coprime_Q hpk_dvd
  have hk_le_one : k ≤ 1 := by
    exact (Nat.pow_dvd_pow_iff_le_right (Fact.out : Nat.Prime p).one_lt).mp
      (by simpa [pow_one] using hpk_dvd_p)
  have hk_eq_one : k = 1 := le_antisymm hk_le_one (Nat.succ_le_of_lt hk_pos)
  have hR_card_eq_W2 : Nat.card ↥R = Nat.card ↥data.W2 := by
    rw [hR_card, hk_eq_one, pow_one, data.card_W2]
  have hW2_eq_R : data.W2 = R := by
    exact Subgroup.eq_of_le_of_card_ge hW2_le_R (by rw [hR_card_eq_W2])
  have hP1_le_W2 : data.P1 ≤ data.W2 := by
    intro x hx
    have hxR : x ∈ R := (le_sup_right : data.P1 ≤ R) hx
    simpa [hW2_eq_R] using hxR
  have hP1_card : Nat.card ↥data.P1 = p := by
    rw [data.P1_eq_zpowers_t, Nat.card_zpowers, data.t_orderOf_eq_p]
  exact Subgroup.eq_of_le_of_card_ge hP1_le_W2 (by
    rw [data.card_W2, hP1_card])

noncomputable def w2ConjQAut (data : FieldNormalizerData p q G) :
    ↥data.W2 →* MulAut ↥data.Q :=
  (Subgroup.normalizerMonoidHom (H := data.Q)).comp
    (Subgroup.inclusion data.W2_normalizes_Q)

theorem w2ConjQAut_fixedPoints_inf_actionCommutator_eq_bot
    (data : FieldNormalizerData p q G) :
    fixedPointsOfMulAut data.w2ConjQAut ⊓
      actionCommutator data.w2ConjQAut = ⊥ := by
  have := data.Q_commutative
  let : CommGroup ↥data.Q :=
    { (inferInstance : Group ↥data.Q) with
      mul_comm := fun a b => Subtype.ext (setLike_mul_comm (s := data.Q) a.2 b.2) }
  exact fixedPoints_inf_actionCommutator_eq_bot_of_abelian
    data.w2ConjQAut data.W2_card_coprime_Q_card

theorem w2ConjQAut_eq_one_of_mem_actionCommutator_of_fixed
    (data : FieldNormalizerData p q G)
    {x : ↥data.Q}
    (hx : x ∈ actionCommutator data.w2ConjQAut)
    (hfix : ∀ w : ↥data.W2, data.w2ConjQAut w x = x) :
    x = 1 := by
  have hmem : x ∈ fixedPointsOfMulAut data.w2ConjQAut ⊓
      actionCommutator data.w2ConjQAut :=
    ⟨mem_fixedPointsOfMulAut.mpr hfix, hx⟩
  rw [data.w2ConjQAut_fixedPoints_inf_actionCommutator_eq_bot] at hmem
  simpa using hmem

theorem w2ConjQAut_apply_coe (data : FieldNormalizerData p q G)
    (w : ↥data.W2) (x : ↥data.Q) :
    ((data.w2ConjQAut w x : ↥data.Q) : G) = (w : G) * (x : G) * (w : G)⁻¹ := rfl

theorem exists_yD_mem_actionCommutator_conj_s_eq_t
    (data : FieldNormalizerData p q G) :
    ∃ yD : ↥data.Q,
      yD ∈ actionCommutator data.w2ConjQAut ∧
        MulAut.conj (yD : G) data.s = data.t := by
  have := data.Q_commutative
  let : CommGroup ↥data.Q :=
    { (inferInstance : Group ↥data.Q) with
      mul_comm := fun a b => Subtype.ext (setLike_mul_comm (s := data.Q) a.2 b.2) }
  have hsup : actionCommutator data.w2ConjQAut ⊔
      fixedPointsOfMulAut data.w2ConjQAut = ⊤ := by
    rw [sup_comm]
    exact fixedPoints_sup_actionCommutator_eq_top
      data.W2_card_coprime_Q_card
  have hmem : (⟨data.y, data.y_mem_Q⟩ : ↥data.Q) ∈
      actionCommutator data.w2ConjQAut ⊔
        fixedPointsOfMulAut data.w2ConjQAut := by
    rw [hsup]; exact Subgroup.mem_top _
  rw [Subgroup.mem_sup] at hmem
  obtain ⟨yD, hyD, yC, hyC, hyDyC⟩ := hmem
  refine ⟨yD, hyD, ?_⟩
  have hyC_s : (yC : G) * data.s = data.s * (yC : G) := by
    have hfix := mem_fixedPointsOfMulAut.mp hyC ⟨data.s, data.s_mem_W2⟩
    have hcoe := congrArg (Subtype.val) hfix
    rw [data.w2ConjQAut_apply_coe] at hcoe
    exact (mul_inv_eq_iff_eq_mul.mp hcoe).symm
  have hconj_raw : (yC : G) * data.s * (yC : G)⁻¹ = data.s := by
    rw [hyC_s]; group
  have hy_coe : (data.y : G) = (yD : G) * (yC : G) := by
    have h := congrArg (Subtype.val) hyDyC
    simpa using h.symm
  change MulAut.conj (yD : G) data.s = MulAut.conj data.y data.s
  rw [MulAut.conj_apply, MulAut.conj_apply, hy_coe, mul_inv_rev,
    show (yD : G) * (yC : G) * data.s * ((yC : G)⁻¹ * (yD : G)⁻¹)
        = (yD : G) * ((yC : G) * data.s * (yC : G)⁻¹) * (yD : G)⁻¹ by group,
    hconj_raw]

theorem t_inv_mul_s_mem_Q (data : FieldNormalizerData p q G) :
    data.t⁻¹ * data.s ∈ data.Q := by
  simpa using inv_mem data.s_inv_mul_t_mem_Q

theorem t_inv_pow_mul_s_pow_mem_Q (data : FieldNormalizerData p q G) (n : ℕ) :
    (data.t⁻¹) ^ n * data.s ^ n ∈ data.Q :=
  inv_pow_mul_pow_mem_of_inv_mul_mem data.t_normalizes_Q data.t_inv_mul_s_mem_Q n

end FieldNormalizerData

end AppC

end

section
namespace AppC

open scoped Pointwise
open scoped BigOperators

variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

namespace FieldNormalizerData

section Step4

noncomputable def sScalar (data : FieldNormalizerData p q G)
    (x : GaloisField p q) : G :=
  data.sigma (SemidirectProduct.inl (Multiplicative.ofAdd x))

theorem sScalar_mul (data : FieldNormalizerData p q G)
    (x y : GaloisField p q) :
    data.sScalar x * data.sScalar y = data.sScalar (x + y) := by
  rw [sScalar, sScalar, sScalar, ← map_mul data.sigma,
    ← map_mul (SemidirectProduct.inl :
      NormSet.additiveFieldGroup p q →*
        NormSet.normOneFrobeniusGroup p q),
    ← ofAdd_add]

theorem s_eq_sScalar_one (data : FieldNormalizerData p q G) :
    data.s = data.sScalar 1 := by
  rw [sScalar, FieldNormalizerData.s, primeLineGenerator]

def unitVal (a : NormSet.normOneUnits p q) :
    GaloisField p q :=
  ((a : (GaloisField p q)ˣ) : GaloisField p q)

theorem unitVal_inv (a : NormSet.normOneUnits p q) :
    unitVal a⁻¹ = (unitVal a)⁻¹ := by
  simp [unitVal]

theorem unitVal_ne_zero (a : NormSet.normOneUnits p q) :
    unitVal a ≠ 0 := by
  simp [unitVal]

theorem sScalar_conj (data : FieldNormalizerData p q G)
    (a : NormSet.normOneUnits p q) (x : GaloisField p q) :
    (data.sigma (SemidirectProduct.inr a))⁻¹ * data.sScalar x *
        data.sigma (SemidirectProduct.inr a) =
      data.sScalar (unitVal a⁻¹ * x) := by
  rw [sScalar, sScalar, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  rw [← map_inv]
  have h := NormSet.normOneFrobenius_conj_inl
    (p := p) (q := q) a⁻¹ x
  rw [inv_inv] at h
  exact h

theorem sScalar_inv (data : FieldNormalizerData p q G)
    (x : GaloisField p q) :
    (data.sScalar x)⁻¹ = data.sScalar (-x) := by
  rw [sScalar, sScalar, ← map_inv, ← map_inv, ← ofAdd_neg]

theorem s_inv_eq_sScalar_neg_one (data : FieldNormalizerData p q G) :
    data.s⁻¹ = data.sScalar (-1) := by
  rw [s_eq_sScalar_one, sScalar_inv]

theorem s_sq_eq_sScalar_two (data : FieldNormalizerData p q G) :
    data.s ^ 2 = data.sScalar 2 := by
  rw [s_eq_sScalar_one, pow_two, sScalar_mul]
  congr 1
  norm_num

theorem sigma_primeLineElement_eq_sScalar (data : FieldNormalizerData p q G) (c : ZMod p) :
    data.sigma (primeLineElement p q c) =
      data.sScalar
        (algebraMap (ZMod p) (GaloisField p q) c) := by
  rw [sScalar, primeLineElement]

theorem sScalar_neg_one_eq_sigma_primeLineElement (data : FieldNormalizerData p q G) :
    data.sScalar (-1) =
      data.sigma (primeLineElement p q (-1 : ZMod p)) := by
  rw [sigma_primeLineElement_eq_sScalar]
  congr 1
  push_cast
  ring

theorem sBGConj_mul_sBGConj (data : FieldNormalizerData p q G)
    (a b : NormSet.normOneUnits p q)
    (hab : unitVal a⁻¹ + unitVal b⁻¹ = 2) :
    ((data.sigma (SemidirectProduct.inr a))⁻¹ * data.s *
          data.sigma (SemidirectProduct.inr a)) *
        ((data.sigma (SemidirectProduct.inr b))⁻¹ * data.s *
          data.sigma (SemidirectProduct.inr b)) =
      data.s ^ 2 := by
  have ha : (data.sigma (SemidirectProduct.inr a))⁻¹ * data.s *
      data.sigma (SemidirectProduct.inr a) = data.sScalar (unitVal a⁻¹) := by
    rw [s_eq_sScalar_one, sScalar_conj, mul_one]
  have hb : (data.sigma (SemidirectProduct.inr b))⁻¹ * data.s *
      data.sigma (SemidirectProduct.inr b) = data.sScalar (unitVal b⁻¹) := by
    rw [s_eq_sScalar_one, sScalar_conj, mul_one]
  rw [ha, hb, sScalar_mul, hab, s_sq_eq_sScalar_two]

theorem relationC2 (data : FieldNormalizerData p q G)
    (a b : NormSet.normOneUnits p q)
    (hab : unitVal a⁻¹ + unitVal b⁻¹ = 2) :
    data.s ^ (-2 : ℤ) *
        (((data.sigma (SemidirectProduct.inr a))⁻¹ * data.s *
            data.sigma (SemidirectProduct.inr a)) *
          ((data.sigma (SemidirectProduct.inr b))⁻¹ * data.s *
            data.sigma (SemidirectProduct.inr b))) = 1 := by
  rw [data.sBGConj_mul_sBGConj a b hab, zpow_neg, zpow_two, ← pow_two,
    inv_mul_cancel]

theorem exists_companion_of_unitVal_inv_mem_normSetE (data : FieldNormalizerData p q G)
    {a : NormSet.normOneUnits p q}
    (ha : unitVal a⁻¹ ∈ NormSet.normSetE p q) :
    ∃ b : NormSet.normOneUnits p q,
      unitVal a⁻¹ + unitVal b⁻¹ = 2 ∧
        unitVal b⁻¹ ∈ NormSet.normSetE p q := by
  have hq : 0 < q := data.q_prime.pos
  have ha2 : (2 - unitVal a⁻¹) ∈
      NormSet.normSetE p q :=
    NormSet.two_sub_mem_normSetE p q ha
  have hval : unitVal
      ((NormSet.normOneUnitOfMemNormSetE
        p q hq ha2)⁻¹)⁻¹ = 2 - unitVal a⁻¹ := by
    rw [inv_inv]
    simp only [unitVal]
    exact NormSet.normOneUnitOfMemNormSetE_coe
      p q hq ha2
  refine ⟨(NormSet.normOneUnitOfMemNormSetE
      p q hq ha2)⁻¹, ?_, ?_⟩
  · rw [hval]; ring
  · rw [hval]; exact ha2

theorem unitVal_inv_mem_normSetE_of_sigma_first_k_three_decomposition
    (data : FieldNormalizerData p q G)
    (W u₁ v₁ : NormSet.normOneUnits p q)
    (hdec : data.s * data.sigma (SemidirectProduct.inr W) * data.s ^ (-2 : ℤ) =
      data.sigma (SemidirectProduct.inr u₁) *
        data.sigma (primeLineElement p q (-1 : ZMod p)) *
          data.sigma (SemidirectProduct.inr v₁)) :
    (unitVal W)⁻¹ ∈ NormSet.normSetE p q := by
  have hN :
      NormSet.normN p q
        ((2 : GaloisField p q) * unitVal W - 1) = 1 :=
    data.normN_two_mul_sub_one_of_sigma_first_k_three_decomposition W u₁ v₁ hdec
  have hWnorm :
      NormSet.normN p q (unitVal W) = 1 :=
    (NormSet.mem_normOneUnits_iff_normN p q
      data.q_prime.ne_zero (W : (GaloisField p q)ˣ)).mp W.property
  have hW0 : unitVal W ≠ 0 := unitVal_ne_zero W
  refine ⟨?_, ?_⟩
  · rw [NormSet.normN_inv, hWnorm, inv_one]
  · have hcalc :
        (2 : GaloisField p q) - (unitVal W)⁻¹ =
          (unitVal W)⁻¹ * ((2 : GaloisField p q) * unitVal W - 1) := by
      field_simp
    rw [hcalc, NormSet.normN_mul,
      NormSet.normN_inv, hWnorm, inv_one, one_mul, hN]

theorem t_inv_pow_conj_sigma_inr_eq_sigma_inr_tConjNormOneUnitsAut_pow_inv
    (data : FieldNormalizerData p q G)
    (n : ℕ) (u : NormSet.normOneUnits p q) :
    (data.t ^ n)⁻¹ *
        data.sigma (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q) *
        data.t ^ n =
      data.sigma
        (SemidirectProduct.inr ((data.tConjNormOneUnitsAut ^ n)⁻¹ u) :
          NormSet.normOneFrobeniusGroup p q) := by
  have hself : (data.tConjNormOneUnitsAut ^ n) ((data.tConjNormOneUnitsAut ^ n)⁻¹ u) = u := by
    simp
  have h := data.t_pow_conj_sigma_inr_eq_sigma_inr_tConjNormOneUnitsAut_pow n
    ((data.tConjNormOneUnitsAut ^ n)⁻¹ u)
  rw [hself] at h
  rw [← h]; group

theorem s_zpow_mul_sigma_inr_mul_s_zpow_mem_P_sup_U
    (data : FieldNormalizerData p q G)
    (m r : ℤ) (w : NormSet.normOneUnits p q) :
    data.s ^ m *
          data.sigma (SemidirectProduct.inr w : NormSet.normOneFrobeniusGroup p q) *
        data.s ^ r ∈ data.P ⊔ data.U := by
  have hm : data.s ^ m ∈ data.P ⊔ data.U := data.s_zpow_mem_P_sup_U m
  have hmidU :
      data.sigma (SemidirectProduct.inr w : NormSet.normOneFrobeniusGroup p q) ∈
        data.U := by
    rw [← data.sigma_U_eq_U]
    exact ⟨SemidirectProduct.inr w, ⟨w, rfl⟩, rfl⟩
  have hmid :
      data.sigma (SemidirectProduct.inr w : NormSet.normOneFrobeniusGroup p q) ∈
        data.P ⊔ data.U :=
    (le_sup_right : data.U ≤ data.P ⊔ data.U) hmidU
  have hr : data.s ^ r ∈ data.P ⊔ data.U := data.s_zpow_mem_P_sup_U r
  exact (data.P ⊔ data.U).mul_mem
    ((data.P ⊔ data.U).mul_mem hm hmid) hr

theorem exists_step4_sigma_inr_decomposition
    (data : FieldNormalizerData p q G)
    (m r : ℤ) (w : NormSet.normOneUnits p q) :
    ∃ c : ZMod p, ∃ u v : NormSet.normOneUnits p q,
      data.s ^ m *
            data.sigma (SemidirectProduct.inr w : NormSet.normOneFrobeniusGroup p q) *
          data.s ^ r =
        data.sigma (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q) *
          data.sigma (primeLineElement p q c) *
            data.sigma (SemidirectProduct.inr v : NormSet.normOneFrobeniusGroup p q) :=
  data.exists_sigma_normOne_primeLine_normOne_of_mem_PU
    (data.s_zpow_mul_sigma_inr_mul_s_zpow_mem_P_sup_U m r w)

theorem right_component_of_step4_sigma_inr_decomposition
    (data : FieldNormalizerData p q G)
    (m r : ℤ) (w u₁ v₁ : NormSet.normOneUnits p q) (c : ZMod p)
    (hdec : data.s ^ m *
          data.sigma (SemidirectProduct.inr w : NormSet.normOneFrobeniusGroup p q) *
        data.s ^ r =
      data.sigma (SemidirectProduct.inr u₁ : NormSet.normOneFrobeniusGroup p q) *
        data.sigma (primeLineElement p q c) *
          data.sigma (SemidirectProduct.inr v₁ : NormSet.normOneFrobeniusGroup p q)) :
    w = u₁ * v₁ := by
  have hmP : data.s ^ m ∈ data.P := data.s_zpow_mem_P m
  rw [← data.sigma_P_eq_P] at hmP
  rcases hmP with ⟨pm, hpmP, hpm⟩
  have hrP : data.s ^ r ∈ data.P := data.s_zpow_mem_P r
  rw [← data.sigma_P_eq_P] at hrP
  rcases hrP with ⟨pr, hprP, hpr⟩
  have hpm_right : SemidirectProduct.rightHom pm = 1 := by
    rcases hpmP with ⟨x, rfl⟩
    simp
  have hpr_right : SemidirectProduct.rightHom pr = 1 := by
    rcases hprP with ⟨x, rfl⟩
    simp
  have hline_right :
      SemidirectProduct.rightHom (primeLineElement p q c) = 1 := by
    simp [primeLineElement]
  have hσ :
      data.sigma (pm * (SemidirectProduct.inr w : NormSet.normOneFrobeniusGroup p q) * pr) =
        data.sigma
          ((SemidirectProduct.inr u₁ : NormSet.normOneFrobeniusGroup p q) *
            primeLineElement p q c * SemidirectProduct.inr v₁) := by
    calc
      data.sigma (pm * (SemidirectProduct.inr w : NormSet.normOneFrobeniusGroup p q) * pr) =
          data.s ^ m *
              data.sigma (SemidirectProduct.inr w : NormSet.normOneFrobeniusGroup p q) *
            data.s ^ r := by
        simp [map_mul, hpm, hpr]
      _ = data.sigma (SemidirectProduct.inr u₁ : NormSet.normOneFrobeniusGroup p q) *
            data.sigma (primeLineElement p q c) *
              data.sigma (SemidirectProduct.inr v₁ : NormSet.normOneFrobeniusGroup p q) := hdec
      _ = data.sigma
          ((SemidirectProduct.inr u₁ : NormSet.normOneFrobeniusGroup p q) *
            primeLineElement p q c * SemidirectProduct.inr v₁) := by
        simp [map_mul]
  have hH := data.sigma_injective hσ
  have hright := congrArg (SemidirectProduct.rightHom :
      NormSet.normOneFrobeniusGroup p q →* NormSet.normOneUnits p q) hH
  simpa [map_mul, hpm_right, hpr_right, hline_right, mul_assoc] using hright

theorem frobenius_step4_sigma_inr_decomposition
    (data : FieldNormalizerData p q G)
    (m r : ℤ) (w u v : NormSet.normOneUnits p q) (c : ZMod p)
    (hdec : data.s ^ m *
          data.sigma (SemidirectProduct.inr w : NormSet.normOneFrobeniusGroup p q) *
        data.s ^ r =
      data.sigma (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q) *
        data.sigma (primeLineElement p q c) *
          data.sigma (SemidirectProduct.inr v : NormSet.normOneFrobeniusGroup p q)) :
    data.s ^ m *
          data.sigma (SemidirectProduct.inr (w ^ p) :
            NormSet.normOneFrobeniusGroup p q) *
        data.s ^ r =
      data.sigma (SemidirectProduct.inr (u ^ p) :
          NormSet.normOneFrobeniusGroup p q) *
        data.sigma (primeLineElement p q c) *
          data.sigma (SemidirectProduct.inr (v ^ p) :
            NormSet.normOneFrobeniusGroup p q) := by
  let g := primeLineGenerator p q
  let W : NormSet.normOneFrobeniusGroup p q := SemidirectProduct.inr w
  let U : NormSet.normOneFrobeniusGroup p q := SemidirectProduct.inr u
  let V : NormSet.normOneFrobeniusGroup p q := SemidirectProduct.inr v
  let S : NormSet.normOneFrobeniusGroup p q := primeLineElement p q c
  have hleft_sigma :
      data.sigma (g ^ m * W * g ^ r) =
        data.s ^ m * data.sigma W * data.s ^ r := by
    rw [map_mul, map_mul, map_zpow, map_zpow]
    rfl
  have hright_sigma :
      data.sigma (U * S * V) = data.sigma U * data.sigma S * data.sigma V := by
    rw [map_mul, map_mul]
  have hH : g ^ m * W * g ^ r = U * S * V := by
    apply data.sigma_injective
    calc
      data.sigma (g ^ m * W * g ^ r) =
          data.s ^ m * data.sigma W * data.s ^ r := hleft_sigma
      _ = data.sigma U * data.sigma S * data.sigma V := hdec
      _ = data.sigma (U * S * V) := hright_sigma.symm
  have hpowH := congrArg (frobeniusHom p q) hH
  have hpowH' :
      g ^ m * (SemidirectProduct.inr (w ^ p) : NormSet.normOneFrobeniusGroup p q) *
          g ^ r =
        (SemidirectProduct.inr (u ^ p) : NormSet.normOneFrobeniusGroup p q) *
          primeLineElement p q c *
            (SemidirectProduct.inr (v ^ p) : NormSet.normOneFrobeniusGroup p q) := by
    simpa [W, U, V, S, g, map_mul, map_pow,
      frobeniusHom_primeLineGenerator,
      frobeniusHom_inr,
      frobeniusHom_primeLineElement] using hpowH
  have hleft_pow_sigma :
      data.sigma
          (g ^ m *
            (SemidirectProduct.inr (w ^ p) : NormSet.normOneFrobeniusGroup p q) *
              g ^ r) =
        data.s ^ m *
          data.sigma (SemidirectProduct.inr (w ^ p) :
            NormSet.normOneFrobeniusGroup p q) *
            data.s ^ r := by
    rw [map_mul, map_mul, map_zpow, map_zpow]
    rfl
  have hright_pow_sigma :
      data.sigma
          ((SemidirectProduct.inr (u ^ p) : NormSet.normOneFrobeniusGroup p q) *
            primeLineElement p q c *
              (SemidirectProduct.inr (v ^ p) : NormSet.normOneFrobeniusGroup p q)) =
        data.sigma (SemidirectProduct.inr (u ^ p) : NormSet.normOneFrobeniusGroup p q) *
          data.sigma (primeLineElement p q c) *
            data.sigma (SemidirectProduct.inr (v ^ p) :
              NormSet.normOneFrobeniusGroup p q) := by
    rw [map_mul, map_mul]
  calc
    data.s ^ m *
          data.sigma (SemidirectProduct.inr (w ^ p) :
            NormSet.normOneFrobeniusGroup p q) *
        data.s ^ r =
        data.sigma
          (g ^ m *
            (SemidirectProduct.inr (w ^ p) : NormSet.normOneFrobeniusGroup p q) *
              g ^ r) := hleft_pow_sigma.symm
    _ = data.sigma
          ((SemidirectProduct.inr (u ^ p) : NormSet.normOneFrobeniusGroup p q) *
            primeLineElement p q c *
              (SemidirectProduct.inr (v ^ p) :
                NormSet.normOneFrobeniusGroup p q)) := by
      rw [hpowH']
    _ = data.sigma (SemidirectProduct.inr (u ^ p) :
          NormSet.normOneFrobeniusGroup p q) *
        data.sigma (primeLineElement p q c) *
          data.sigma (SemidirectProduct.inr (v ^ p) :
            NormSet.normOneFrobeniusGroup p q) := hright_pow_sigma

noncomputable def step4M1 (data : FieldNormalizerData p q G)
    (a : NormSet.normOneUnits p q) : G :=
  data.s *
      ((data.t⁻¹) ^ 3 * (data.sigma (SemidirectProduct.inr a))⁻¹ * data.t ^ 3) *
    (data.s⁻¹) ^ 2

noncomputable def step4M2 (data : FieldNormalizerData p q G)
    (a b : NormSet.normOneUnits p q) : G :=
  data.s ^ 3 *
      ((data.t⁻¹) ^ 2 *
        (data.sigma (SemidirectProduct.inr a) *
          (data.sigma (SemidirectProduct.inr b))⁻¹) * data.t ^ 2) *
    data.s⁻¹

noncomputable def step4M3 (data : FieldNormalizerData p q G)
    (b : NormSet.normOneUnits p q) : G :=
  data.s ^ 2 *
      (data.t⁻¹ * data.sigma (SemidirectProduct.inr b) * data.t) *
    (data.s⁻¹) ^ 3

end Step4

end FieldNormalizerData

end AppC

end

section
namespace AppC

open scoped Pointwise
open scoped BigOperators

variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

namespace FieldNormalizerData

section Step4

theorem connectorC4_one (data : FieldNormalizerData p q G) :
    (data.s⁻¹) ^ 3 * data.t ^ 2 * data.s =
      data.t⁻¹ * (data.s⁻¹) ^ 2 * data.t ^ 3 :=
  calc
    (data.s⁻¹) ^ 3 * data.t ^ 2 * data.s
        = ((data.s⁻¹) ^ 3 * data.t ^ 3) * (data.t⁻¹ * data.s) := by group
    _ = (data.t⁻¹ * data.s) * ((data.s⁻¹) ^ 3 * data.t ^ 3) :=
          data.Q_mul_comm (data.s_inv_pow_mul_t_pow_mem_Q 3) data.t_inv_mul_s_mem_Q
    _ = data.t⁻¹ * (data.s⁻¹) ^ 2 * data.t ^ 3 := by group

theorem connectorC4_two (data : FieldNormalizerData p q G) :
    (data.s⁻¹) ^ 2 * data.t⁻¹ * data.s ^ 3 =
      (data.t⁻¹) ^ 3 * data.s * data.t ^ 2 :=
  calc
    (data.s⁻¹) ^ 2 * data.t⁻¹ * data.s ^ 3
        = ((data.s⁻¹) ^ 2 * data.t ^ 2) * ((data.t⁻¹) ^ 3 * data.s ^ 3) := by group
    _ = ((data.t⁻¹) ^ 3 * data.s ^ 3) * ((data.s⁻¹) ^ 2 * data.t ^ 2) :=
          data.Q_mul_comm (data.s_inv_pow_mul_t_pow_mem_Q 2)
            (data.t_inv_pow_mul_s_pow_mem_Q 3)
    _ = (data.t⁻¹) ^ 3 * data.s * data.t ^ 2 := by group

theorem connectorC4_three (data : FieldNormalizerData p q G) :
    data.s⁻¹ * data.t⁻¹ * data.s ^ 2 =
      (data.t⁻¹) ^ 2 * data.s * data.t :=
  calc
    data.s⁻¹ * data.t⁻¹ * data.s ^ 2
        = (data.s⁻¹ * data.t) * ((data.t⁻¹) ^ 2 * data.s ^ 2) := by group
    _ = ((data.t⁻¹) ^ 2 * data.s ^ 2) * (data.s⁻¹ * data.t) :=
          data.Q_mul_comm data.s_inv_mul_t_mem_Q (data.t_inv_pow_mul_s_pow_mem_Q 2)
    _ = (data.t⁻¹) ^ 2 * data.s * data.t := by group

theorem relationC4 (data : FieldNormalizerData p q G)
    (a b : NormSet.normOneUnits p q)
    (hab : unitVal a⁻¹ + unitVal b⁻¹ = 2) :
    (data.s⁻¹) ^ 3 * data.t ^ 2 *
        (data.s *
            ((data.t⁻¹) ^ 3 * (data.sigma (SemidirectProduct.inr a))⁻¹ * data.t ^ 3) *
          (data.s⁻¹) ^ 2) *
      data.t⁻¹ *
        (data.s ^ 3 *
            ((data.t⁻¹) ^ 2 *
              (data.sigma (SemidirectProduct.inr a) *
                (data.sigma (SemidirectProduct.inr b))⁻¹) * data.t ^ 2) *
          data.s⁻¹) *
      data.t⁻¹ *
        (data.s ^ 2 *
            (data.t⁻¹ * data.sigma (SemidirectProduct.inr b) * data.t) *
          (data.s⁻¹) ^ 3) *
      data.s ^ 3 = 1 := by
  have hC2 := data.relationC2 a b hab
  calc
    (data.s⁻¹) ^ 3 * data.t ^ 2 *
          (data.s *
              ((data.t⁻¹) ^ 3 * (data.sigma (SemidirectProduct.inr a))⁻¹ * data.t ^ 3) *
            (data.s⁻¹) ^ 2) *
        data.t⁻¹ *
          (data.s ^ 3 *
              ((data.t⁻¹) ^ 2 *
                (data.sigma (SemidirectProduct.inr a) *
                  (data.sigma (SemidirectProduct.inr b))⁻¹) * data.t ^ 2) *
            data.s⁻¹) *
        data.t⁻¹ *
          (data.s ^ 2 *
              (data.t⁻¹ * data.sigma (SemidirectProduct.inr b) * data.t) *
            (data.s⁻¹) ^ 3) *
        data.s ^ 3
        = ((data.s⁻¹) ^ 3 * data.t ^ 2 * data.s) *
              ((data.t⁻¹) ^ 3 * (data.sigma (SemidirectProduct.inr a))⁻¹ * data.t ^ 3) *
              ((data.s⁻¹) ^ 2 * data.t⁻¹ * data.s ^ 3) *
              ((data.t⁻¹) ^ 2 *
                (data.sigma (SemidirectProduct.inr a) *
                  (data.sigma (SemidirectProduct.inr b))⁻¹) * data.t ^ 2) *
              (data.s⁻¹ * data.t⁻¹ * data.s ^ 2) *
              (data.t⁻¹ * data.sigma (SemidirectProduct.inr b) * data.t) := by
        group
    _ = (data.t⁻¹ * (data.s⁻¹) ^ 2 * data.t ^ 3) *
              ((data.t⁻¹) ^ 3 * (data.sigma (SemidirectProduct.inr a))⁻¹ * data.t ^ 3) *
              ((data.t⁻¹) ^ 3 * data.s * data.t ^ 2) *
              ((data.t⁻¹) ^ 2 *
                (data.sigma (SemidirectProduct.inr a) *
                  (data.sigma (SemidirectProduct.inr b))⁻¹) * data.t ^ 2) *
              ((data.t⁻¹) ^ 2 * data.s * data.t) *
              (data.t⁻¹ * data.sigma (SemidirectProduct.inr b) * data.t) := by
        rw [data.connectorC4_one, data.connectorC4_two, data.connectorC4_three]
    _ = data.t⁻¹ *
          (data.s ^ (-2 : ℤ) *
            (((data.sigma (SemidirectProduct.inr a))⁻¹ * data.s *
                data.sigma (SemidirectProduct.inr a)) *
              ((data.sigma (SemidirectProduct.inr b))⁻¹ * data.s *
                data.sigma (SemidirectProduct.inr b)))) *
          data.t := by
        group
    _ = data.t⁻¹ * 1 * data.t := by rw [hC2]
    _ = 1 := by group

theorem step4M1_eq_sigma_inr
    (data : FieldNormalizerData p q G)
    (a : NormSet.normOneUnits p q) :
    data.step4M1 a =
      data.s *
          data.sigma
            (SemidirectProduct.inr ((data.tConjNormOneUnitsAut ^ 3)⁻¹ a⁻¹) :
              NormSet.normOneFrobeniusGroup p q) *
        data.s ^ (-2 : ℤ) := by
  unfold step4M1
  rw [← data.t_inv_pow_conj_sigma_inr_eq_sigma_inr_tConjNormOneUnitsAut_pow_inv
    3 a⁻¹]
  simp [map_inv]

theorem step4M2_eq_sigma_inr
    (data : FieldNormalizerData p q G)
    (a b : NormSet.normOneUnits p q) :
    data.step4M2 a b =
      data.s ^ (3 : ℤ) *
          data.sigma
            (SemidirectProduct.inr ((data.tConjNormOneUnitsAut ^ 2)⁻¹ (a * b⁻¹)) :
              NormSet.normOneFrobeniusGroup p q) *
        data.s ^ (-1 : ℤ) := by
  unfold step4M2
  rw [← data.t_inv_pow_conj_sigma_inr_eq_sigma_inr_tConjNormOneUnitsAut_pow_inv
    2 (a * b⁻¹)]
  simp [map_mul, map_inv]

theorem step4M3_eq_sigma_inr
    (data : FieldNormalizerData p q G)
    (b : NormSet.normOneUnits p q) :
    data.step4M3 b =
      data.s ^ (2 : ℤ) *
          data.sigma
            (SemidirectProduct.inr ((data.tConjNormOneUnitsAut ^ 1)⁻¹ b) :
              NormSet.normOneFrobeniusGroup p q) *
        data.s ^ (-3 : ℤ) := by
  unfold step4M3
  rw [← data.t_inv_pow_conj_sigma_inr_eq_sigma_inr_tConjNormOneUnitsAut_pow_inv 1 b]
  group

theorem relationC4_step4M (data : FieldNormalizerData p q G)
    (a b : NormSet.normOneUnits p q)
    (hab : unitVal a⁻¹ + unitVal b⁻¹ = 2) :
    (data.s⁻¹) ^ 3 * data.t ^ 2 * data.step4M1 a *
      data.t⁻¹ * data.step4M2 a b * data.t⁻¹ * data.step4M3 b *
        data.s ^ 3 = 1 := by
  simpa [step4M1, step4M2, step4M3] using data.relationC4 a b hab

structure Step4C5NormalForms (data : FieldNormalizerData p q G)
    (a b : NormSet.normOneUnits p q) where
  c1 : ZMod p
  c2 : ZMod p
  c3 : ZMod p
  u1 : NormSet.normOneUnits p q
  v1 : NormSet.normOneUnits p q
  u2 : NormSet.normOneUnits p q
  v2 : NormSet.normOneUnits p q
  u3 : NormSet.normOneUnits p q
  v3 : NormSet.normOneUnits p q
  hM1 :
    data.step4M1 a =
      data.sigma (SemidirectProduct.inr u1 : NormSet.normOneFrobeniusGroup p q) *
        data.sigma (primeLineElement p q c1) *
          data.sigma (SemidirectProduct.inr v1 : NormSet.normOneFrobeniusGroup p q)
  hM2 :
    data.step4M2 a b =
      data.sigma (SemidirectProduct.inr u2 : NormSet.normOneFrobeniusGroup p q) *
        data.sigma (primeLineElement p q c2) *
          data.sigma (SemidirectProduct.inr v2 : NormSet.normOneFrobeniusGroup p q)
  hM3 :
    data.step4M3 b =
      data.sigma (SemidirectProduct.inr u3 : NormSet.normOneFrobeniusGroup p q) *
        data.sigma (primeLineElement p q c3) *
          data.sigma (SemidirectProduct.inr v3 : NormSet.normOneFrobeniusGroup p q)
  right1 : (data.tConjNormOneUnitsAut ^ 3)⁻¹ a⁻¹ = u1 * v1
  right2 : (data.tConjNormOneUnitsAut ^ 2)⁻¹ (a * b⁻¹) = u2 * v2
  right3 : (data.tConjNormOneUnitsAut ^ 1)⁻¹ b = u3 * v3

theorem exists_step4C5NormalForms
    (data : FieldNormalizerData p q G)
    (a b : NormSet.normOneUnits p q) :
    Nonempty (Step4C5NormalForms data a b) := by
  rcases data.exists_step4_sigma_inr_decomposition
      (m := (1 : ℤ)) (r := (-2 : ℤ))
      (w := (data.tConjNormOneUnitsAut ^ 3)⁻¹ a⁻¹) with
    ⟨c1, u1, v1, h1⟩
  rcases data.exists_step4_sigma_inr_decomposition
      (m := (3 : ℤ)) (r := (-1 : ℤ))
      (w := (data.tConjNormOneUnitsAut ^ 2)⁻¹ (a * b⁻¹)) with
    ⟨c2, u2, v2, h2⟩
  rcases data.exists_step4_sigma_inr_decomposition
      (m := (2 : ℤ)) (r := (-3 : ℤ))
      (w := (data.tConjNormOneUnitsAut ^ 1)⁻¹ b) with
    ⟨c3, u3, v3, h3⟩
  exact ⟨{
    c1 := c1
    c2 := c2
    c3 := c3
    u1 := u1
    v1 := v1
    u2 := u2
    v2 := v2
    u3 := u3
    v3 := v3
    hM1 := by
      rw [data.step4M1_eq_sigma_inr]
      simpa using h1
    hM2 := by
      rw [data.step4M2_eq_sigma_inr]
      simpa using h2
    hM3 := by
      rw [data.step4M3_eq_sigma_inr]
      simpa using h3
    right1 :=
      data.right_component_of_step4_sigma_inr_decomposition
        (m := (1 : ℤ)) (r := (-2 : ℤ))
        (w := (data.tConjNormOneUnitsAut ^ 3)⁻¹ a⁻¹)
        (u₁ := u1) (v₁ := v1) (c := c1) h1
    right2 :=
      data.right_component_of_step4_sigma_inr_decomposition
        (m := (3 : ℤ)) (r := (-1 : ℤ))
        (w := (data.tConjNormOneUnitsAut ^ 2)⁻¹ (a * b⁻¹))
        (u₁ := u2) (v₁ := v2) (c := c2) h2
    right3 :=
      data.right_component_of_step4_sigma_inr_decomposition
        (m := (2 : ℤ)) (r := (-3 : ℤ))
        (w := (data.tConjNormOneUnitsAut ^ 1)⁻¹ b)
        (u₁ := u3) (v₁ := v3) (c := c3) h3
  }⟩

namespace Step4C5NormalForms

noncomputable def factor1 {data : FieldNormalizerData p q G}
    {a b : NormSet.normOneUnits p q} (forms : Step4C5NormalForms data a b) : G :=
  data.sigma (SemidirectProduct.inr forms.u1 : NormSet.normOneFrobeniusGroup p q) *
    data.sigma (primeLineElement p q forms.c1) *
      data.sigma (SemidirectProduct.inr forms.v1 : NormSet.normOneFrobeniusGroup p q)

noncomputable def factor2 {data : FieldNormalizerData p q G}
    {a b : NormSet.normOneUnits p q} (forms : Step4C5NormalForms data a b) : G :=
  data.sigma (SemidirectProduct.inr forms.u2 : NormSet.normOneFrobeniusGroup p q) *
    data.sigma (primeLineElement p q forms.c2) *
      data.sigma (SemidirectProduct.inr forms.v2 : NormSet.normOneFrobeniusGroup p q)

noncomputable def factor3 {data : FieldNormalizerData p q G}
    {a b : NormSet.normOneUnits p q} (forms : Step4C5NormalForms data a b) : G :=
  data.sigma (SemidirectProduct.inr forms.u3 : NormSet.normOneFrobeniusGroup p q) *
    data.sigma (primeLineElement p q forms.c3) *
      data.sigma (SemidirectProduct.inr forms.v3 : NormSet.normOneFrobeniusGroup p q)

theorem hM1_frobenius
    {data : FieldNormalizerData p q G}
    {a b : NormSet.normOneUnits p q} (forms : Step4C5NormalForms data a b) :
    data.step4M1 (a ^ p) =
      data.sigma (SemidirectProduct.inr (forms.u1 ^ p) :
          NormSet.normOneFrobeniusGroup p q) *
        data.sigma (primeLineElement p q forms.c1) *
          data.sigma (SemidirectProduct.inr (forms.v1 ^ p) :
            NormSet.normOneFrobeniusGroup p q) := by
  have hneutral :
      data.s ^ (1 : ℤ) *
            data.sigma
              (SemidirectProduct.inr ((data.tConjNormOneUnitsAut ^ 3)⁻¹ a⁻¹) :
                NormSet.normOneFrobeniusGroup p q) *
          data.s ^ (-2 : ℤ) =
        data.sigma (SemidirectProduct.inr forms.u1 : NormSet.normOneFrobeniusGroup p q) *
          data.sigma (primeLineElement p q forms.c1) *
            data.sigma (SemidirectProduct.inr forms.v1 : NormSet.normOneFrobeniusGroup p q) := by
    have h := forms.hM1
    rw [data.step4M1_eq_sigma_inr] at h
    simpa using h
  have hpow := data.frobenius_step4_sigma_inr_decomposition
    (m := (1 : ℤ)) (r := (-2 : ℤ))
    (w := (data.tConjNormOneUnitsAut ^ 3)⁻¹ a⁻¹)
    (u := forms.u1) (v := forms.v1) (c := forms.c1) hneutral
  rw [data.step4M1_eq_sigma_inr]
  simpa [map_pow, map_inv] using hpow

theorem hM2_frobenius
    {data : FieldNormalizerData p q G}
    {a b : NormSet.normOneUnits p q} (forms : Step4C5NormalForms data a b) :
    data.step4M2 (a ^ p) (b ^ p) =
      data.sigma (SemidirectProduct.inr (forms.u2 ^ p) :
          NormSet.normOneFrobeniusGroup p q) *
        data.sigma (primeLineElement p q forms.c2) *
          data.sigma (SemidirectProduct.inr (forms.v2 ^ p) :
            NormSet.normOneFrobeniusGroup p q) := by
  have hneutral :
      data.s ^ (3 : ℤ) *
            data.sigma
              (SemidirectProduct.inr
                ((data.tConjNormOneUnitsAut ^ 2)⁻¹ (a * b⁻¹)) :
                NormSet.normOneFrobeniusGroup p q) *
          data.s ^ (-1 : ℤ) =
        data.sigma (SemidirectProduct.inr forms.u2 : NormSet.normOneFrobeniusGroup p q) *
          data.sigma (primeLineElement p q forms.c2) *
            data.sigma (SemidirectProduct.inr forms.v2 : NormSet.normOneFrobeniusGroup p q) := by
    have h := forms.hM2
    rw [data.step4M2_eq_sigma_inr] at h
    simpa using h
  have hpow := data.frobenius_step4_sigma_inr_decomposition
    (m := (3 : ℤ)) (r := (-1 : ℤ))
    (w := (data.tConjNormOneUnitsAut ^ 2)⁻¹ (a * b⁻¹))
    (u := forms.u2) (v := forms.v2) (c := forms.c2) hneutral
  rw [data.step4M2_eq_sigma_inr]
  simpa [map_pow, map_mul, map_inv, mul_pow] using hpow

theorem hM3_frobenius
    {data : FieldNormalizerData p q G}
    {a b : NormSet.normOneUnits p q} (forms : Step4C5NormalForms data a b) :
    data.step4M3 (b ^ p) =
      data.sigma (SemidirectProduct.inr (forms.u3 ^ p) :
          NormSet.normOneFrobeniusGroup p q) *
        data.sigma (primeLineElement p q forms.c3) *
          data.sigma (SemidirectProduct.inr (forms.v3 ^ p) :
            NormSet.normOneFrobeniusGroup p q) := by
  have hneutral :
      data.s ^ (2 : ℤ) *
            data.sigma
              (SemidirectProduct.inr ((data.tConjNormOneUnitsAut ^ 1)⁻¹ b) :
                NormSet.normOneFrobeniusGroup p q) *
          data.s ^ (-3 : ℤ) =
        data.sigma (SemidirectProduct.inr forms.u3 : NormSet.normOneFrobeniusGroup p q) *
          data.sigma (primeLineElement p q forms.c3) *
            data.sigma (SemidirectProduct.inr forms.v3 : NormSet.normOneFrobeniusGroup p q) := by
    have h := forms.hM3
    rw [data.step4M3_eq_sigma_inr] at h
    simpa using h
  have hpow := data.frobenius_step4_sigma_inr_decomposition
    (m := (2 : ℤ)) (r := (-3 : ℤ))
    (w := (data.tConjNormOneUnitsAut ^ 1)⁻¹ b)
    (u := forms.u3) (v := forms.v3) (c := forms.c3) hneutral
  rw [data.step4M3_eq_sigma_inr]
  simpa [map_pow] using hpow

noncomputable def frobenius
    {data : FieldNormalizerData p q G}
    {a b : NormSet.normOneUnits p q} (forms : Step4C5NormalForms data a b) :
    Step4C5NormalForms data (a ^ p) (b ^ p) where
  c1 := forms.c1
  c2 := forms.c2
  c3 := forms.c3
  u1 := forms.u1 ^ p
  v1 := forms.v1 ^ p
  u2 := forms.u2 ^ p
  v2 := forms.v2 ^ p
  u3 := forms.u3 ^ p
  v3 := forms.v3 ^ p
  hM1 := forms.hM1_frobenius
  hM2 := forms.hM2_frobenius
  hM3 := forms.hM3_frobenius
  right1 := by
    have h := congrArg (fun x => x ^ p) forms.right1
    simpa [map_pow, map_inv, mul_pow] using h
  right2 := by
    have h := congrArg (fun x => x ^ p) forms.right2
    simpa [map_pow, map_mul, map_inv, mul_pow] using h
  right3 := by
    have h := congrArg (fun x => x ^ p) forms.right3
    simpa [map_pow, mul_pow] using h

end Step4C5NormalForms

theorem relationC4_step4C5NormalForms
    (data : FieldNormalizerData p q G)
    {a b : NormSet.normOneUnits p q}
    (hab : unitVal a⁻¹ + unitVal b⁻¹ = 2)
    (forms : Step4C5NormalForms data a b) :
    (data.s⁻¹) ^ 3 * data.t ^ 2 * forms.factor1 *
      data.t⁻¹ * forms.factor2 * data.t⁻¹ * forms.factor3 * data.s ^ 3 = 1 := by
  have h := data.relationC4_step4M a b hab
  rw [forms.hM1, forms.hM2, forms.hM3] at h
  simpa [Step4C5NormalForms.factor1, Step4C5NormalForms.factor2,
    Step4C5NormalForms.factor3] using h

theorem relationC7_seed
    (data : FieldNormalizerData p q G)
    {a b : NormSet.normOneUnits p q}
    (hab : unitVal a⁻¹ + unitVal b⁻¹ = 2)
    (forms : Step4C5NormalForms data a b) :
    data.t ^ 2 * forms.factor1 * data.t⁻¹ * forms.factor2 * data.t⁻¹ * forms.factor3 =
      1 := by
  have h := data.relationC4_step4C5NormalForms hab forms
  calc
    data.t ^ 2 * forms.factor1 * data.t⁻¹ * forms.factor2 * data.t⁻¹ * forms.factor3 =
        data.s ^ 3 *
          ((data.s⁻¹) ^ 3 * data.t ^ 2 * forms.factor1 * data.t⁻¹ * forms.factor2 *
            data.t⁻¹ * forms.factor3 * data.s ^ 3) * (data.s ^ 3)⁻¹ := by
      group
    _ = data.s ^ 3 * 1 * (data.s ^ 3)⁻¹ := by rw [h]
    _ = 1 := by group

namespace Step4C5NormalForms

noncomputable def w1 {data : FieldNormalizerData p q G}
    {a b : NormSet.normOneUnits p q} (forms : Step4C5NormalForms data a b) :
    NormSet.normOneUnits p q :=
  data.tConjNormOneUnitsAut forms.v2 * forms.u3

noncomputable def w2 {data : FieldNormalizerData p q G}
    {a b : NormSet.normOneUnits p q} (forms : Step4C5NormalForms data a b) :
    NormSet.normOneUnits p q :=
  forms.v3 * (data.tConjNormOneUnitsAut ^ 2) forms.u1

noncomputable def w3 {data : FieldNormalizerData p q G}
    {a b : NormSet.normOneUnits p q} (forms : Step4C5NormalForms data a b) :
    NormSet.normOneUnits p q :=
  forms.v1 * (data.tConjNormOneUnitsAut ^ 1)⁻¹ forms.u2

theorem frobenius_w1
    {data : FieldNormalizerData p q G}
    {a b : NormSet.normOneUnits p q} (forms : Step4C5NormalForms data a b) :
    forms.frobenius.w1 = forms.w1 ^ p := by
  simp [frobenius, w1, map_pow, mul_pow]

theorem frobenius_w2
    {data : FieldNormalizerData p q G}
    {a b : NormSet.normOneUnits p q} (forms : Step4C5NormalForms data a b) :
    forms.frobenius.w2 = forms.w2 ^ p := by
  simp [frobenius, w2, map_pow, mul_pow]

theorem frobenius_w3
    {data : FieldNormalizerData p q G}
    {a b : NormSet.normOneUnits p q} (forms : Step4C5NormalForms data a b) :
    forms.frobenius.w3 = forms.w3 ^ p := by
  simp [frobenius, w3, map_pow, mul_pow]

theorem sigma_inr_w1 {data : FieldNormalizerData p q G}
    {a b : NormSet.normOneUnits p q} (forms : Step4C5NormalForms data a b) :
    data.sigma (SemidirectProduct.inr forms.w1 : NormSet.normOneFrobeniusGroup p q) =
      data.t * data.sigma (SemidirectProduct.inr forms.v2 : NormSet.normOneFrobeniusGroup p q) *
        data.t⁻¹ *
          data.sigma (SemidirectProduct.inr forms.u3 : NormSet.normOneFrobeniusGroup p q) := by
  unfold Step4C5NormalForms.w1
  simp only [map_mul]
  have hφ :
      data.sigma
          (SemidirectProduct.inr (data.tConjNormOneUnitsAut forms.v2) :
            NormSet.normOneFrobeniusGroup p q) =
        data.t * data.sigma (SemidirectProduct.inr forms.v2 : NormSet.normOneFrobeniusGroup p q) *
          data.t⁻¹ := by
    simpa using
      (data.t_pow_conj_sigma_inr_eq_sigma_inr_tConjNormOneUnitsAut_pow 1 forms.v2).symm
  rw [hφ]

theorem sigma_inr_w2 {data : FieldNormalizerData p q G}
    {a b : NormSet.normOneUnits p q} (forms : Step4C5NormalForms data a b) :
    data.sigma (SemidirectProduct.inr forms.w2 : NormSet.normOneFrobeniusGroup p q) =
      data.sigma (SemidirectProduct.inr forms.v3 : NormSet.normOneFrobeniusGroup p q) *
        data.t ^ 2 *
          data.sigma (SemidirectProduct.inr forms.u1 : NormSet.normOneFrobeniusGroup p q) *
            (data.t ^ 2)⁻¹ := by
  unfold Step4C5NormalForms.w2
  simp only [map_mul]
  rw [← data.t_pow_conj_sigma_inr_eq_sigma_inr_tConjNormOneUnitsAut_pow 2 forms.u1]
  group

theorem sigma_inr_w3 {data : FieldNormalizerData p q G}
    {a b : NormSet.normOneUnits p q} (forms : Step4C5NormalForms data a b) :
    data.sigma (SemidirectProduct.inr forms.w3 : NormSet.normOneFrobeniusGroup p q) =
      data.sigma (SemidirectProduct.inr forms.v1 : NormSet.normOneFrobeniusGroup p q) *
        data.t⁻¹ * data.sigma (SemidirectProduct.inr forms.u2 : NormSet.normOneFrobeniusGroup p q) *
          data.t := by
  unfold Step4C5NormalForms.w3
  simp only [map_mul]
  rw [← data.t_inv_pow_conj_sigma_inr_eq_sigma_inr_tConjNormOneUnitsAut_pow_inv 1 forms.u2]
  group

theorem c1_ne_zero {data : FieldNormalizerData p q G}
    {a b : NormSet.normOneUnits p q} (forms : Step4C5NormalForms data a b) :
    forms.c1 ≠ 0 := by
  intro hc1
  have hu1 :
      data.sigma (SemidirectProduct.inr forms.u1 : NormSet.normOneFrobeniusGroup p q) ∈
        data.U := by
    rw [← data.sigma_U_eq_U]
    exact ⟨SemidirectProduct.inr forms.u1, ⟨forms.u1, rfl⟩, rfl⟩
  have hv1 :
      data.sigma (SemidirectProduct.inr forms.v1 : NormSet.normOneFrobeniusGroup p q) ∈
        data.U := by
    rw [← data.sigma_U_eq_U]
    exact ⟨SemidirectProduct.inr forms.v1, ⟨forms.v1, rfl⟩, rfl⟩
  have hM1U : data.step4M1 a ∈ data.U := by
    rw [forms.hM1, hc1]
    simpa [primeLineElement, mul_assoc] using data.U.mul_mem hu1 hv1
  have hM1_step :
      data.sigma (primeLineElement p q (1 : ZMod p)) *
          data.sigma
            (SemidirectProduct.inr ((data.tConjNormOneUnitsAut ^ 3)⁻¹ a⁻¹) :
              NormSet.normOneFrobeniusGroup p q) *
        data.sigma (primeLineElement p q (-2 : ZMod p)) ∈
          data.U := by
    have h := hM1U
    rw [data.step4M1_eq_sigma_inr] at h
    have hs_one :
        data.s =
          data.sigma (primeLineElement p q (1 : ZMod p)) := by
      simp [FieldNormalizerData.s, primeLineElement_one]
    have hs_neg_two :
        data.s ^ (-2 : ℤ) =
          data.sigma
            (primeLineElement p q (-2 : ZMod p)) := by
      simpa using data.s_zpow_eq_primeLineElement (-2 : ℤ)
    rw [hs_neg_two] at h
    rw [hs_one] at h
    simpa [mul_assoc] using h
  have hstep := data.generatorRelation_step2_primeLine_of_sigma_mem_U
    (c := (1 : ZMod p)) (d := (-2 : ZMod p))
    ((data.tConjNormOneUnitsAut ^ 3)⁻¹ a⁻¹) hM1_step
  rcases hstep with hzero | hone
  · exact one_ne_zero hzero.1
  · have hsum : (1 : ZMod p) + -2 = (-1 : ZMod p) := by
      ring
    have hneg : (-1 : ZMod p) = 0 := by
      simpa [hsum] using hone.2
    exact one_ne_zero (neg_eq_zero.mp hneg)

theorem c3_ne_zero {data : FieldNormalizerData p q G}
    {a b : NormSet.normOneUnits p q} (forms : Step4C5NormalForms data a b) :
    forms.c3 ≠ 0 := by
  intro hc3
  have hu3 :
      data.sigma (SemidirectProduct.inr forms.u3 : NormSet.normOneFrobeniusGroup p q) ∈
        data.U := by
    rw [← data.sigma_U_eq_U]
    exact ⟨SemidirectProduct.inr forms.u3, ⟨forms.u3, rfl⟩, rfl⟩
  have hv3 :
      data.sigma (SemidirectProduct.inr forms.v3 : NormSet.normOneFrobeniusGroup p q) ∈
        data.U := by
    rw [← data.sigma_U_eq_U]
    exact ⟨SemidirectProduct.inr forms.v3, ⟨forms.v3, rfl⟩, rfl⟩
  have hM3U : data.step4M3 b ∈ data.U := by
    rw [forms.hM3, hc3]
    simpa [primeLineElement, mul_assoc] using data.U.mul_mem hu3 hv3
  have hM3_step :
      data.sigma (primeLineElement p q (2 : ZMod p)) *
          data.sigma
            (SemidirectProduct.inr ((data.tConjNormOneUnitsAut ^ 1)⁻¹ b) :
              NormSet.normOneFrobeniusGroup p q) *
        data.sigma (primeLineElement p q (-3 : ZMod p)) ∈
          data.U := by
    have h := hM3U
    rw [data.step4M3_eq_sigma_inr] at h
    have hs_two :
        data.s ^ (2 : ℤ) =
          data.sigma (primeLineElement p q (2 : ZMod p)) := by
      simpa using data.s_zpow_eq_primeLineElement (2 : ℤ)
    have hs_neg_three :
        data.s ^ (-3 : ℤ) =
          data.sigma
            (primeLineElement p q (-3 : ZMod p)) := by
      simpa using data.s_zpow_eq_primeLineElement (-3 : ℤ)
    rw [hs_two, hs_neg_three] at h
    simpa [mul_assoc] using h
  have hstep := data.generatorRelation_step2_primeLine_of_sigma_mem_U
    (c := (2 : ZMod p)) (d := (-3 : ZMod p))
    ((data.tConjNormOneUnitsAut ^ 1)⁻¹ b) hM3_step
  rcases hstep with hzero | hone
  · exact data.zmod_two_ne_zero hzero.1
  · have hsum : (2 : ZMod p) + -3 = (-1 : ZMod p) := by
      ring
    have hneg : (-1 : ZMod p) = 0 := by
      simpa [hsum] using hone.2
    exact one_ne_zero (neg_eq_zero.mp hneg)

end Step4C5NormalForms

theorem relationC7
    (data : FieldNormalizerData p q G)
    {a b : NormSet.normOneUnits p q}
    (hab : unitVal a⁻¹ + unitVal b⁻¹ = 2)
    (forms : Step4C5NormalForms data a b) :
    data.t⁻¹ * data.sigma (primeLineElement p q forms.c2) * data.t⁻¹ =
      (data.sigma (SemidirectProduct.inr forms.w1 : NormSet.normOneFrobeniusGroup p q) *
        data.sigma (primeLineElement p q forms.c3) *
          data.sigma (SemidirectProduct.inr forms.w2 : NormSet.normOneFrobeniusGroup p q) *
            data.t ^ 2 * data.sigma (primeLineElement p q forms.c1) *
              data.sigma
                (SemidirectProduct.inr forms.w3 : NormSet.normOneFrobeniusGroup p q))⁻¹ := by
  let U1 := data.sigma (SemidirectProduct.inr forms.u1 : NormSet.normOneFrobeniusGroup p q)
  let V1 := data.sigma (SemidirectProduct.inr forms.v1 : NormSet.normOneFrobeniusGroup p q)
  let U2 := data.sigma (SemidirectProduct.inr forms.u2 : NormSet.normOneFrobeniusGroup p q)
  let V2 := data.sigma (SemidirectProduct.inr forms.v2 : NormSet.normOneFrobeniusGroup p q)
  let U3 := data.sigma (SemidirectProduct.inr forms.u3 : NormSet.normOneFrobeniusGroup p q)
  let V3 := data.sigma (SemidirectProduct.inr forms.v3 : NormSet.normOneFrobeniusGroup p q)
  let S1 := data.sigma (primeLineElement p q forms.c1)
  let S2 := data.sigma (primeLineElement p q forms.c2)
  let S3 := data.sigma (primeLineElement p q forms.c3)
  let W1 := data.sigma (SemidirectProduct.inr forms.w1 : NormSet.normOneFrobeniusGroup p q)
  let W2 := data.sigma (SemidirectProduct.inr forms.w2 : NormSet.normOneFrobeniusGroup p q)
  let W3 := data.sigma (SemidirectProduct.inr forms.w3 : NormSet.normOneFrobeniusGroup p q)
  have hseed :
      data.t ^ 2 * U1 * S1 * V1 * data.t⁻¹ * U2 * S2 * V2 * data.t⁻¹ * U3 * S3 * V3 =
        1 := by
    have h := data.relationC7_seed hab forms
    simpa [Step4C5NormalForms.factor1, Step4C5NormalForms.factor2,
      Step4C5NormalForms.factor3, U1, V1, U2, V2, U3, V3, S1, S2, S3, mul_assoc]
      using h
  have hw1_t : data.t⁻¹ * W1 = V2 * data.t⁻¹ * U3 := by
    dsimp [W1, V2, U3]
    rw [forms.sigma_inr_w1]
    group
  have hw2_t : W2 * data.t ^ 2 = V3 * data.t ^ 2 * U1 := by
    dsimp [W2, V3, U1]
    rw [forms.sigma_inr_w2]
    group
  have hw3_t : W3 * data.t⁻¹ = V1 * data.t⁻¹ * U2 := by
    dsimp [W3, V1, U2]
    rw [forms.sigma_inr_w3]
    group
  have hword :
      data.t ^ 2 * U1 * S1 * W3 * (data.t⁻¹ * S2 * data.t⁻¹) * W1 * S3 * V3 =
        1 := by
    calc
      data.t ^ 2 * U1 * S1 * W3 * (data.t⁻¹ * S2 * data.t⁻¹) * W1 * S3 * V3 =
          data.t ^ 2 * U1 * S1 * (W3 * data.t⁻¹) * S2 *
            (data.t⁻¹ * W1) * S3 * V3 := by
        group
      _ = data.t ^ 2 * U1 * S1 * (V1 * data.t⁻¹ * U2) * S2 *
            (V2 * data.t⁻¹ * U3) * S3 * V3 := by
        rw [hw3_t, hw1_t]
      _ = data.t ^ 2 * U1 * S1 * V1 * data.t⁻¹ * U2 * S2 * V2 * data.t⁻¹ * U3 * S3 * V3 := by
        group
      _ = 1 := hseed
  have hwordPrime :
      (data.t ^ 2 * U1 * S1 * W3) * (data.t⁻¹ * S2 * data.t⁻¹) *
          (W1 * S3 * V3) = 1 := by
    simpa [mul_assoc] using hword
  have hmain : data.t⁻¹ * S2 * data.t⁻¹ =
      (W1 * S3 * W2 * data.t ^ 2 * S1 * W3)⁻¹ := by
    calc
      data.t⁻¹ * S2 * data.t⁻¹ =
          (data.t ^ 2 * U1 * S1 * W3)⁻¹ *
            ((data.t ^ 2 * U1 * S1 * W3) * (data.t⁻¹ * S2 * data.t⁻¹) *
              (W1 * S3 * V3)) * (W1 * S3 * V3)⁻¹ := by
        group
      _ = (data.t ^ 2 * U1 * S1 * W3)⁻¹ * 1 * (W1 * S3 * V3)⁻¹ := by
        rw [hwordPrime]
      _ = ((W1 * S3 * V3) * (data.t ^ 2 * U1 * S1 * W3))⁻¹ := by
        group
      _ = (W1 * S3 * W2 * data.t ^ 2 * S1 * W3)⁻¹ := by
        have hD : W1 * S3 * W2 * data.t ^ 2 * S1 * W3 =
            (W1 * S3 * V3) * (data.t ^ 2 * U1 * S1 * W3) := by
          calc
            W1 * S3 * W2 * data.t ^ 2 * S1 * W3 =
                W1 * S3 * (W2 * data.t ^ 2) * S1 * W3 := by
              group
            _ = W1 * S3 * (V3 * data.t ^ 2 * U1) * S1 * W3 := by
              rw [hw2_t]
            _ = (W1 * S3 * V3) * (data.t ^ 2 * U1 * S1 * W3) := by
              group
        rw [← hD]
  simpa [S1, S2, S3, W1, W2, W3, mul_assoc] using hmain

theorem unitVal_inv_frobenius_pair (hq : q ≠ 0)
    {a b : NormSet.normOneUnits p q}
    (ha : unitVal a⁻¹ ∈ NormSet.normSetE p q)
    (hb : unitVal b⁻¹ ∈ NormSet.normSetE p q)
    (hab : unitVal a⁻¹ + unitVal b⁻¹ = 2) :
    unitVal (a ^ p)⁻¹ ∈ NormSet.normSetE p q ∧
      unitVal (b ^ p)⁻¹ ∈ NormSet.normSetE p q ∧
        unitVal (a ^ p)⁻¹ + unitVal (b ^ p)⁻¹ = 2 := by
  have hpair := NormSet.normSetE_frobenius_pair
    p q hq ha hb hab
  simpa [unitVal, map_pow] using hpair

end Step4

end FieldNormalizerData

end AppC

end

section
namespace AppC

open scoped Pointwise
open scoped BigOperators

variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

namespace FieldNormalizerData

section Step4

local instance factPPrimeStep4Split : Fact p.Prime :=
  ⟨(Fact.out : Nat.Prime p)⟩

theorem relationC9_w3_mem_P_sup_U_and_conj
    (data : FieldNormalizerData p q G)
    {a b : NormSet.normOneUnits p q}
    (ha : unitVal a⁻¹ ∈ NormSet.normSetE p q)
    (hb : unitVal b⁻¹ ∈ NormSet.normSetE p q)
    (hab : unitVal a⁻¹ + unitVal b⁻¹ = 2)
    (forms : Step4C5NormalForms data a b) :
    let S1 := data.sigma (primeLineElement p q forms.c1)
    let W3pow := data.sigma
      (SemidirectProduct.inr (forms.w3 ^ (p - 1)) :
        NormSet.normOneFrobeniusGroup p q)
    S1 * W3pow * S1⁻¹ ∈ data.P ⊔ data.U ∧
      data.t ^ 2 * (S1 * W3pow * S1⁻¹) * (data.t ^ 2)⁻¹ ∈
        data.P ⊔ data.U := by
  classical
  dsimp only
  let PU : Subgroup G := data.P ⊔ data.U
  let S1 := data.sigma (primeLineElement p q forms.c1)
  let S2 := data.sigma (primeLineElement p q forms.c2)
  let S3 := data.sigma (primeLineElement p q forms.c3)
  let W1 := data.sigma (SemidirectProduct.inr forms.w1 : NormSet.normOneFrobeniusGroup p q)
  let W2 := data.sigma (SemidirectProduct.inr forms.w2 : NormSet.normOneFrobeniusGroup p q)
  let W3 := data.sigma (SemidirectProduct.inr forms.w3 : NormSet.normOneFrobeniusGroup p q)
  let W1p := data.sigma
    (SemidirectProduct.inr (forms.w1 ^ p) : NormSet.normOneFrobeniusGroup p q)
  let W2p := data.sigma
    (SemidirectProduct.inr (forms.w2 ^ p) : NormSet.normOneFrobeniusGroup p q)
  let W3p := data.sigma
    (SemidirectProduct.inr (forms.w3 ^ p) : NormSet.normOneFrobeniusGroup p q)
  let W3pow := data.sigma
    (SemidirectProduct.inr (forms.w3 ^ (p - 1)) :
      NormSet.normOneFrobeniusGroup p q)
  let A := W1 * S3 * W2
  let Ap := W1p * S3 * W2p
  let X := S1 * W3pow * S1⁻¹
  have hpow_pair := unitVal_inv_frobenius_pair data.q_prime.ne_zero ha hb hab
  have hC7 := data.relationC7 hab forms
  have hC7p := data.relationC7 hpow_pair.2.2 forms.frobenius
  have hC7' :
      data.t⁻¹ * S2 * data.t⁻¹ = (A * data.t ^ 2 * S1 * W3)⁻¹ := by
    simpa [A, S1, S2, S3, W1, W2, W3, mul_assoc] using hC7
  have hC7p' :
      data.t⁻¹ * S2 * data.t⁻¹ = (Ap * data.t ^ 2 * S1 * W3p)⁻¹ := by
    have hC7p0 := hC7p
    rw [forms.frobenius_w1, forms.frobenius_w2, forms.frobenius_w3] at hC7p0
    simpa [Ap, S1, S2, S3, W1p, W2p, W3p,
      Step4C5NormalForms.frobenius, mul_assoc] using hC7p0
  have hword : A * data.t ^ 2 * S1 * W3 = Ap * data.t ^ 2 * S1 * W3p := by
    have hinv : (A * data.t ^ 2 * S1 * W3)⁻¹ =
        (Ap * data.t ^ 2 * S1 * W3p)⁻¹ := hC7'.symm.trans hC7p'
    exact inv_inj.mp hinv
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hp_eq : p = p - 1 + 1 :=
    (Nat.succ_pred_eq_of_pos hp_pos).symm
  have hW3_pow_mul_inv : W3 ^ p * W3⁻¹ = W3 ^ (p - 1) := by
    conv_lhs =>
      lhs
      rw [hp_eq]
    rw [pow_succ]
    group
  have hW3p_eq : W3p = W3 ^ p := by
    simp [W3p, W3, map_pow]
  have hW3pow_eq : W3pow = W3 ^ (p - 1) := by
    simp [W3pow, W3, map_pow]
  have hW3p_mul_inv : W3p * W3⁻¹ = W3pow := by
    calc
      W3p * W3⁻¹ = W3 ^ p * W3⁻¹ := by rw [hW3p_eq]
      _ = W3 ^ (p - 1) := hW3_pow_mul_inv
      _ = W3pow := hW3pow_eq.symm
  have hApA : Ap⁻¹ * A = data.t ^ 2 * X * (data.t ^ 2)⁻¹ := by
    calc
      Ap⁻¹ * A = Ap⁻¹ * (A * data.t ^ 2 * S1 * W3) * W3⁻¹ * S1⁻¹ *
          (data.t ^ 2)⁻¹ := by
        group
      _ = Ap⁻¹ * (Ap * data.t ^ 2 * S1 * W3p) * W3⁻¹ * S1⁻¹ *
          (data.t ^ 2)⁻¹ := by
        rw [hword]
      _ = data.t ^ 2 * S1 * (W3p * W3⁻¹) * S1⁻¹ *
          (data.t ^ 2)⁻¹ := by
        group
      _ = data.t ^ 2 * S1 * W3pow * S1⁻¹ * (data.t ^ 2)⁻¹ := by
        rw [hW3p_mul_inv]
      _ = data.t ^ 2 * X * (data.t ^ 2)⁻¹ := by
        simp [X]
        group
  have hA_mem : A ∈ PU := by
    change A ∈ data.P ⊔ data.U
    rw [data.P_sup_U_eq_sigma_top]
    refine ⟨(SemidirectProduct.inr forms.w1 : NormSet.normOneFrobeniusGroup p q) *
        primeLineElement p q forms.c3 * SemidirectProduct.inr forms.w2,
      trivial, ?_⟩
    simp [A, W1, W2, S3, map_mul]
  have hAp_mem : Ap ∈ PU := by
    change Ap ∈ data.P ⊔ data.U
    rw [data.P_sup_U_eq_sigma_top]
    refine ⟨(SemidirectProduct.inr (forms.w1 ^ p) :
          NormSet.normOneFrobeniusGroup p q) *
        primeLineElement p q forms.c3 *
          SemidirectProduct.inr (forms.w2 ^ p), trivial, ?_⟩
    simp [Ap, W1p, W2p, S3, map_mul]
  have hX_mem : X ∈ PU := by
    change X ∈ data.P ⊔ data.U
    rw [data.P_sup_U_eq_sigma_top]
    refine ⟨primeLineElement p q forms.c1 *
        (SemidirectProduct.inr (forms.w3 ^ (p - 1)) :
          NormSet.normOneFrobeniusGroup p q) *
          (primeLineElement p q forms.c1)⁻¹, trivial, ?_⟩
    simp [X, S1, W3pow, map_mul, map_inv]
  have hconj_mem : data.t ^ 2 * X * (data.t ^ 2)⁻¹ ∈ PU := by
    have hleft : Ap⁻¹ * A ∈ PU := PU.mul_mem (PU.inv_mem hAp_mem) hA_mem
    rwa [hApA] at hleft
  exact ⟨by simpa [PU, X, S1, W3pow] using hX_mem,
    by simpa [PU, X, S1, W3pow] using hconj_mem⟩

theorem relationC9_w3_word
    (data : FieldNormalizerData p q G)
    {a b : NormSet.normOneUnits p q}
    (ha : unitVal a⁻¹ ∈ NormSet.normSetE p q)
    (hb : unitVal b⁻¹ ∈ NormSet.normSetE p q)
    (hab : unitVal a⁻¹ + unitVal b⁻¹ = 2)
    (forms : Step4C5NormalForms data a b) :
    let S1 := data.sigma (primeLineElement p q forms.c1)
    let S3 := data.sigma (primeLineElement p q forms.c3)
    let W1 := data.sigma (SemidirectProduct.inr forms.w1 : NormSet.normOneFrobeniusGroup p q)
    let W2 := data.sigma (SemidirectProduct.inr forms.w2 : NormSet.normOneFrobeniusGroup p q)
    let W1p := data.sigma
      (SemidirectProduct.inr (forms.w1 ^ p) : NormSet.normOneFrobeniusGroup p q)
    let W2p := data.sigma
      (SemidirectProduct.inr (forms.w2 ^ p) : NormSet.normOneFrobeniusGroup p q)
    let W3pow := data.sigma
      (SemidirectProduct.inr (forms.w3 ^ (p - 1)) :
        NormSet.normOneFrobeniusGroup p q)
    (data.t ^ 2)⁻¹ * (W2p⁻¹ * S3⁻¹ * W1p⁻¹ * W1 * S3 * W2) * data.t ^ 2 =
      S1 * W3pow * S1⁻¹ := by
  classical
  dsimp only
  let S1 := data.sigma (primeLineElement p q forms.c1)
  let S2 := data.sigma (primeLineElement p q forms.c2)
  let S3 := data.sigma (primeLineElement p q forms.c3)
  let W1 := data.sigma (SemidirectProduct.inr forms.w1 : NormSet.normOneFrobeniusGroup p q)
  let W2 := data.sigma (SemidirectProduct.inr forms.w2 : NormSet.normOneFrobeniusGroup p q)
  let W3 := data.sigma (SemidirectProduct.inr forms.w3 : NormSet.normOneFrobeniusGroup p q)
  let W1p := data.sigma
    (SemidirectProduct.inr (forms.w1 ^ p) : NormSet.normOneFrobeniusGroup p q)
  let W2p := data.sigma
    (SemidirectProduct.inr (forms.w2 ^ p) : NormSet.normOneFrobeniusGroup p q)
  let W3p := data.sigma
    (SemidirectProduct.inr (forms.w3 ^ p) : NormSet.normOneFrobeniusGroup p q)
  let W3pow := data.sigma
    (SemidirectProduct.inr (forms.w3 ^ (p - 1)) :
      NormSet.normOneFrobeniusGroup p q)
  let A := W1 * S3 * W2
  let Ap := W1p * S3 * W2p
  let X := S1 * W3pow * S1⁻¹
  have hpow_pair := unitVal_inv_frobenius_pair data.q_prime.ne_zero ha hb hab
  have hC7 := data.relationC7 hab forms
  have hC7p := data.relationC7 hpow_pair.2.2 forms.frobenius
  have hC7' :
      data.t⁻¹ * S2 * data.t⁻¹ = (A * data.t ^ 2 * S1 * W3)⁻¹ := by
    simpa [A, S1, S2, S3, W1, W2, W3, mul_assoc] using hC7
  have hC7p' :
      data.t⁻¹ * S2 * data.t⁻¹ = (Ap * data.t ^ 2 * S1 * W3p)⁻¹ := by
    have hC7p0 := hC7p
    rw [forms.frobenius_w1, forms.frobenius_w2, forms.frobenius_w3] at hC7p0
    simpa [Ap, S1, S2, S3, W1p, W2p, W3p,
      Step4C5NormalForms.frobenius, mul_assoc] using hC7p0
  have hword : A * data.t ^ 2 * S1 * W3 = Ap * data.t ^ 2 * S1 * W3p := by
    have hinv : (A * data.t ^ 2 * S1 * W3)⁻¹ =
        (Ap * data.t ^ 2 * S1 * W3p)⁻¹ := hC7'.symm.trans hC7p'
    exact inv_inj.mp hinv
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hp_eq : p = p - 1 + 1 :=
    (Nat.succ_pred_eq_of_pos hp_pos).symm
  have hW3_pow_mul_inv : W3 ^ p * W3⁻¹ = W3 ^ (p - 1) := by
    conv_lhs =>
      lhs
      rw [hp_eq]
    rw [pow_succ]
    group
  have hW3p_eq : W3p = W3 ^ p := by
    simp [W3p, W3, map_pow]
  have hW3pow_eq : W3pow = W3 ^ (p - 1) := by
    simp [W3pow, W3, map_pow]
  have hW3p_mul_inv : W3p * W3⁻¹ = W3pow := by
    calc
      W3p * W3⁻¹ = W3 ^ p * W3⁻¹ := by rw [hW3p_eq]
      _ = W3 ^ (p - 1) := hW3_pow_mul_inv
      _ = W3pow := hW3pow_eq.symm
  have hApA : Ap⁻¹ * A = data.t ^ 2 * X * (data.t ^ 2)⁻¹ := by
    calc
      Ap⁻¹ * A = Ap⁻¹ * (A * data.t ^ 2 * S1 * W3) * W3⁻¹ * S1⁻¹ *
          (data.t ^ 2)⁻¹ := by
        group
      _ = Ap⁻¹ * (Ap * data.t ^ 2 * S1 * W3p) * W3⁻¹ * S1⁻¹ *
          (data.t ^ 2)⁻¹ := by
        rw [hword]
      _ = data.t ^ 2 * S1 * (W3p * W3⁻¹) * S1⁻¹ *
          (data.t ^ 2)⁻¹ := by
        group
      _ = data.t ^ 2 * S1 * W3pow * S1⁻¹ * (data.t ^ 2)⁻¹ := by
        rw [hW3p_mul_inv]
      _ = data.t ^ 2 * X * (data.t ^ 2)⁻¹ := by
        simp [X]
        group
  have hleft : W2p⁻¹ * S3⁻¹ * W1p⁻¹ * W1 * S3 * W2 = Ap⁻¹ * A := by
    simp [A, Ap]
    group
  calc
    (data.t ^ 2)⁻¹ * (W2p⁻¹ * S3⁻¹ * W1p⁻¹ * W1 * S3 * W2) *
        data.t ^ 2 =
        (data.t ^ 2)⁻¹ * (Ap⁻¹ * A) * data.t ^ 2 := by
      rw [hleft]
    _ = X := by
      rw [hApA]
      group

theorem relationC9_w1_w2_pow_sub_one_eq_one_of_w3_eq_one
    (data : FieldNormalizerData p q G)
    {a b : NormSet.normOneUnits p q}
    (ha : unitVal a⁻¹ ∈ NormSet.normSetE p q)
    (hb : unitVal b⁻¹ ∈ NormSet.normSetE p q)
    (hab : unitVal a⁻¹ + unitVal b⁻¹ = 2)
    (forms : Step4C5NormalForms data a b)
    (hc3 : forms.c3 ≠ 0) (hw3 : forms.w3 = 1) :
    forms.w1 ^ (p - 1) = 1 ∧ forms.w2 ^ (p - 1) = 1 := by
  classical
  let S1 := data.sigma (primeLineElement p q forms.c1)
  let S3 := data.sigma (primeLineElement p q forms.c3)
  let W1 := data.sigma (SemidirectProduct.inr forms.w1 : NormSet.normOneFrobeniusGroup p q)
  let W2 := data.sigma (SemidirectProduct.inr forms.w2 : NormSet.normOneFrobeniusGroup p q)
  let W1p := data.sigma
    (SemidirectProduct.inr (forms.w1 ^ p) : NormSet.normOneFrobeniusGroup p q)
  let W2p := data.sigma
    (SemidirectProduct.inr (forms.w2 ^ p) : NormSet.normOneFrobeniusGroup p q)
  let W3pow := data.sigma
    (SemidirectProduct.inr (forms.w3 ^ (p - 1)) :
      NormSet.normOneFrobeniusGroup p q)
  let U1 := (forms.w1 ^ p)⁻¹ * forms.w1
  let L := W2p⁻¹ * S3⁻¹ * W1p⁻¹ * W1 * S3 * W2
  have hC9 := data.relationC9_w3_word ha hb hab forms
  have hC9' : (data.t ^ 2)⁻¹ * L * data.t ^ 2 = S1 * W3pow * S1⁻¹ := by
    simpa [S1, S3, W1, W2, W1p, W2p, W3pow, L, mul_assoc] using hC9
  have hW3pow_one : W3pow = 1 := by
    simp [W3pow, hw3]
  have hL_one : L = 1 := by
    have hconj : (data.t ^ 2)⁻¹ * L * data.t ^ 2 = 1 := by
      simpa [hW3pow_one] using hC9'
    calc
      L = data.t ^ 2 * ((data.t ^ 2)⁻¹ * L * data.t ^ 2) * (data.t ^ 2)⁻¹ := by
        group
      _ = 1 := by
        rw [hconj]
        group
  have hU1_sigma : data.sigma (SemidirectProduct.inr U1 : NormSet.normOneFrobeniusGroup p q) =
      W1p⁻¹ * W1 := by
    simp [U1, W1p, W1, map_mul, map_inv]
  have hS3_inv : data.sigma (primeLineElement p q (-forms.c3)) = S3⁻¹ := by
    calc
      data.sigma (primeLineElement p q (-forms.c3)) =
          data.sigma ((primeLineElement p q forms.c3)⁻¹) := by
        rw [primeLineElement_neg]
      _ = S3⁻¹ := by
        simp [S3]
  have hW2p_mem : W2p ∈ data.U := by
    rw [← data.sigma_U_eq_U]
    exact ⟨SemidirectProduct.inr (forms.w2 ^ p),
      ⟨forms.w2 ^ p, rfl⟩, rfl⟩
  have hW2_mem : W2 ∈ data.U := by
    rw [← data.sigma_U_eq_U]
    exact ⟨SemidirectProduct.inr forms.w2, ⟨forms.w2, rfl⟩, rfl⟩
  have hW2_ratio_mem : W2p * W2⁻¹ ∈ data.U :=
    data.U.mul_mem hW2p_mem (data.U.inv_mem hW2_mem)
  have hL' : W2p⁻¹ * (S3⁻¹ * W1p⁻¹ * W1 * S3) * W2 = 1 := by
    simpa [L, mul_assoc] using hL_one
  have hmid_eq : S3⁻¹ * W1p⁻¹ * W1 * S3 = W2p * W2⁻¹ := by
    calc
      S3⁻¹ * W1p⁻¹ * W1 * S3 =
          W2p * (W2p⁻¹ * (S3⁻¹ * W1p⁻¹ * W1 * S3) * W2) * W2⁻¹ := by
        group
      _ = W2p * 1 * W2⁻¹ := by
        rw [hL']
      _ = W2p * W2⁻¹ := by
        group
  have hmid_mem : S3⁻¹ * W1p⁻¹ * W1 * S3 ∈ data.U := by
    rw [hmid_eq]
    exact hW2_ratio_mem
  have hmem_step : data.sigma (primeLineElement p q (-forms.c3)) *
        data.sigma (SemidirectProduct.inr U1 : NormSet.normOneFrobeniusGroup p q) *
          data.sigma (primeLineElement p q forms.c3) ∈ data.U := by
    simpa [hS3_inv, hU1_sigma, S3, mul_assoc] using hmid_mem
  have hstep := data.generatorRelation_step2_primeLine_of_sigma_mem_U
    (c := -forms.c3) (d := forms.c3) U1 hmem_step
  have hU1_one : U1 = 1 := by
    rcases hstep with hzero | hone
    · have hc3_zero : forms.c3 = 0 := by
        simpa using (neg_eq_zero.mp hzero.1)
      exact False.elim (hc3 hc3_zero)
    · exact hone.1
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have hU1_one' : (forms.w1 ^ p)⁻¹ * forms.w1 = 1 := by
    simpa [U1] using hU1_one
  have hw1p_eq : forms.w1 ^ p = forms.w1 := by
    calc
      forms.w1 ^ p = forms.w1 ^ p * 1 := by simp
      _ = forms.w1 ^ p * ((forms.w1 ^ p)⁻¹ * forms.w1) := by
        rw [hU1_one']
      _ = forms.w1 := by
        group
  have hw1 : forms.w1 ^ (p - 1) = 1 := by
    have hpow : forms.w1 ^ (p - 1) * forms.w1 = forms.w1 ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hp_pos)]
    calc
      forms.w1 ^ (p - 1) =
          (forms.w1 ^ (p - 1) * forms.w1) * forms.w1⁻¹ := by
        group
      _ = forms.w1 ^ p * forms.w1⁻¹ := by
        rw [hpow]
      _ = forms.w1 * forms.w1⁻¹ := by
        rw [hw1p_eq]
      _ = 1 := by
        group
  have hW1_ratio_one : W1p⁻¹ * W1 = 1 := by
    rw [← hU1_sigma, hU1_one]
    simp
  have hW2_ratio_one : W2p⁻¹ * W2 = 1 := by
    calc
      W2p⁻¹ * W2 = W2p⁻¹ * S3⁻¹ * (W1p⁻¹ * W1) * S3 * W2 := by
        rw [hW1_ratio_one]
        group
      _ = 1 := by
        simpa [L, mul_assoc] using hL_one
  have hW2p_eq : W2p = W2 := by
    calc
      W2p = W2p * 1 := by simp
      _ = W2p * (W2p⁻¹ * W2) := by
        rw [hW2_ratio_one]
      _ = W2 := by
        group
  have hw2p_eq : forms.w2 ^ p = forms.w2 := by
    have hinr : (SemidirectProduct.inr (forms.w2 ^ p) :
          NormSet.normOneFrobeniusGroup p q) = SemidirectProduct.inr forms.w2 :=
      data.sigma_injective (by simpa [W2p, W2] using hW2p_eq)
    exact (SemidirectProduct.inr_inj.mp hinr)
  have hw2 : forms.w2 ^ (p - 1) = 1 := by
    have hpow : forms.w2 ^ (p - 1) * forms.w2 = forms.w2 ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hp_pos)]
    calc
      forms.w2 ^ (p - 1) =
          (forms.w2 ^ (p - 1) * forms.w2) * forms.w2⁻¹ := by
        group
      _ = forms.w2 ^ p * forms.w2⁻¹ := by
        rw [hpow]
      _ = forms.w2 * forms.w2⁻¹ := by
        rw [hw2p_eq]
      _ = 1 := by
        group
  exact ⟨hw1, hw2⟩

theorem normOneUnit_eq_one_of_pow_sub_one_eq_one
    (data : FieldNormalizerData p q G)
    (u : NormSet.normOneUnits p q) (hu : u ^ (p - 1) = 1) :
    u = 1 :=
  NormSet.normOneUnits_eq_one_of_pow_sub_one_eq_one
    p q data.q_prime data.cyclotomic_coprime u hu

namespace Step4C5NormalForms

theorem w_eq_one_of_pow_sub_one_eq_one
    {data : FieldNormalizerData p q G}
    {a b : NormSet.normOneUnits p q} (forms : Step4C5NormalForms data a b)
    (hw1 : forms.w1 ^ (p - 1) = 1)
    (hw2 : forms.w2 ^ (p - 1) = 1)
    (hw3 : forms.w3 ^ (p - 1) = 1) :
    forms.w1 = 1 ∧ forms.w2 = 1 ∧ forms.w3 = 1 :=
  ⟨data.normOneUnit_eq_one_of_pow_sub_one_eq_one forms.w1 hw1,
    data.normOneUnit_eq_one_of_pow_sub_one_eq_one forms.w2 hw2,
    data.normOneUnit_eq_one_of_pow_sub_one_eq_one forms.w3 hw3⟩

end Step4C5NormalForms

theorem relationC10_of_w_eq_one
    (data : FieldNormalizerData p q G)
    {a b : NormSet.normOneUnits p q}
    (hab : unitVal a⁻¹ + unitVal b⁻¹ = 2)
    (forms : Step4C5NormalForms data a b)
    (hw1 : forms.w1 = 1) (hw2 : forms.w2 = 1) (hw3 : forms.w3 = 1) :
    data.t ^ 2 * data.sigma (primeLineElement p q forms.c1) *
        data.t⁻¹ * data.sigma (primeLineElement p q forms.c2) *
          data.t⁻¹ * data.sigma (primeLineElement p q forms.c3) = 1 := by
  let S1 := data.sigma (primeLineElement p q forms.c1)
  let S2 := data.sigma (primeLineElement p q forms.c2)
  let S3 := data.sigma (primeLineElement p q forms.c3)
  have hC7 := data.relationC7 hab forms
  rw [hw1, hw2, hw3] at hC7
  simp only [map_one, one_mul, mul_one] at hC7
  calc
    data.t ^ 2 * S1 * data.t⁻¹ * S2 * data.t⁻¹ * S3 =
        data.t ^ 2 * S1 * (data.t⁻¹ * S2 * data.t⁻¹) * S3 := by
      group
    _ = data.t ^ 2 * S1 * (S3 * data.t ^ 2 * S1)⁻¹ * S3 := by
      rw [hC7]
    _ = 1 := by group

theorem relationC9_w_eq_one_and_relationC10_of_w3_step3_mem_U
    (data : FieldNormalizerData p q G)
    {a b : NormSet.normOneUnits p q}
    (ha : unitVal a⁻¹ ∈ NormSet.normSetE p q)
    (hb : unitVal b⁻¹ ∈ NormSet.normSetE p q)
    (hab : unitVal a⁻¹ + unitVal b⁻¹ = 2)
    (forms : Step4C5NormalForms data a b)
    (hc1 : forms.c1 ≠ 0) (hc3 : forms.c3 ≠ 0)
    (hw3U :
      data.sigma (primeLineElement p q forms.c1) *
          data.sigma
            (SemidirectProduct.inr (forms.w3 ^ (p - 1)) :
              NormSet.normOneFrobeniusGroup p q) *
            (data.sigma (primeLineElement p q forms.c1))⁻¹ ∈ data.U) :
    forms.w1 = 1 ∧ forms.w2 = 1 ∧ forms.w3 = 1 ∧
      data.t ^ 2 * data.sigma (primeLineElement p q forms.c1) *
        data.t⁻¹ * data.sigma (primeLineElement p q forms.c2) *
          data.t⁻¹ * data.sigma (primeLineElement p q forms.c3) = 1 := by
  classical
  let S1 := data.sigma (primeLineElement p q forms.c1)
  let W3pow := data.sigma
    (SemidirectProduct.inr (forms.w3 ^ (p - 1)) :
      NormSet.normOneFrobeniusGroup p q)
  let U3 := forms.w3 ^ (p - 1)
  have hS1_inv :
      data.sigma (primeLineElement p q (-forms.c1)) = S1⁻¹ := by
    calc
      data.sigma (primeLineElement p q (-forms.c1)) =
          data.sigma ((primeLineElement p q forms.c1)⁻¹) := by
        rw [primeLineElement_neg]
      _ = S1⁻¹ := by
        simp [S1]
  have hU3_sigma :
      data.sigma (SemidirectProduct.inr U3 : NormSet.normOneFrobeniusGroup p q) =
        W3pow := by
    simp [U3, W3pow]
  have hmem_step :
      data.sigma (primeLineElement p q forms.c1) *
          data.sigma (SemidirectProduct.inr U3 : NormSet.normOneFrobeniusGroup p q) *
            data.sigma (primeLineElement p q (-forms.c1)) ∈ data.U := by
    simpa [S1, W3pow, U3, hS1_inv, hU3_sigma, mul_assoc] using hw3U
  have hstep := data.generatorRelation_step2_primeLine_of_sigma_mem_U
    (c := forms.c1) (d := -forms.c1) U3 hmem_step
  have hU3_one : U3 = 1 := by
    rcases hstep with hzero | hone
    · exact False.elim (hc1 hzero.1)
    · exact hone.1
  have hw3_pow : forms.w3 ^ (p - 1) = 1 := by
    simpa [U3] using hU3_one
  have hw3 : forms.w3 = 1 :=
    data.normOneUnit_eq_one_of_pow_sub_one_eq_one forms.w3 hw3_pow
  have h12 :=
    data.relationC9_w1_w2_pow_sub_one_eq_one_of_w3_eq_one ha hb hab forms hc3 hw3
  have hwords := forms.w_eq_one_of_pow_sub_one_eq_one h12.1 h12.2 hw3_pow
  have hC10 := data.relationC10_of_w_eq_one hab forms hwords.1 hwords.2.1 hwords.2.2
  exact ⟨hwords.1, hwords.2.1, hwords.2.2, hC10⟩

theorem relationC9_w_eq_one_and_relationC10_of_w3_step3_inf_eq_U
    (data : FieldNormalizerData p q G)
    {a b : NormSet.normOneUnits p q}
    (ha : unitVal a⁻¹ ∈ NormSet.normSetE p q)
    (hb : unitVal b⁻¹ ∈ NormSet.normSetE p q)
    (hab : unitVal a⁻¹ + unitVal b⁻¹ = 2)
    (forms : Step4C5NormalForms data a b)
    (hc1 : forms.c1 ≠ 0) (hc3 : forms.c3 ≠ 0)
    (hstep3 :
      (data.P ⊔ data.U) ⊓
          (MulAut.conj ((data.t ^ 2)⁻¹) • (data.P ⊔ data.U)) = data.U) :
    forms.w1 = 1 ∧ forms.w2 = 1 ∧ forms.w3 = 1 ∧
      data.t ^ 2 * data.sigma (primeLineElement p q forms.c1) *
        data.t⁻¹ * data.sigma (primeLineElement p q forms.c2) *
          data.t⁻¹ * data.sigma (primeLineElement p q forms.c3) = 1 := by
  classical
  let PU : Subgroup G := data.P ⊔ data.U
  let S1 := data.sigma (primeLineElement p q forms.c1)
  let W3pow := data.sigma
    (SemidirectProduct.inr (forms.w3 ^ (p - 1)) :
      NormSet.normOneFrobeniusGroup p q)
  let X := S1 * W3pow * S1⁻¹
  have hC9 := data.relationC9_w3_mem_P_sup_U_and_conj ha hb hab forms
  have hX_PU : X ∈ PU := by
    simpa [PU, X, S1, W3pow] using hC9.1
  have hX_conj_PU : data.t ^ 2 * X * (data.t ^ 2)⁻¹ ∈ PU := by
    simpa [PU, X, S1, W3pow] using hC9.2
  have hX_smul : X ∈ MulAut.conj ((data.t ^ 2)⁻¹) • PU := by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    have hsmul : ((MulAut.conj ((data.t ^ 2)⁻¹))⁻¹ • X) =
        data.t ^ 2 * X * (data.t ^ 2)⁻¹ := by
      rw [show ((MulAut.conj ((data.t ^ 2)⁻¹))⁻¹ • X) =
          (MulAut.conj ((data.t ^ 2)⁻¹))⁻¹ X from rfl,
        MulAut.conj_inv_apply]
      group
    rwa [hsmul]
  have hX_inf : X ∈ PU ⊓ (MulAut.conj ((data.t ^ 2)⁻¹) • PU) := ⟨hX_PU, hX_smul⟩
  have hX_U : X ∈ data.U := by
    have hX_inf' : X ∈ (data.P ⊔ data.U) ⊓
        (MulAut.conj ((data.t ^ 2)⁻¹) • (data.P ⊔ data.U)) := by
      simpa [PU] using hX_inf
    rwa [hstep3] at hX_inf'
  exact data.relationC9_w_eq_one_and_relationC10_of_w3_step3_mem_U
    ha hb hab forms hc1 hc3 (by simpa [X, S1, W3pow] using hX_U)

theorem relationC9_w_eq_one_and_relationC10_or_step3_inf_eq_P_sup_U
    (data : FieldNormalizerData p q G)
    {a b : NormSet.normOneUnits p q}
    (ha : unitVal a⁻¹ ∈ NormSet.normSetE p q)
    (hb : unitVal b⁻¹ ∈ NormSet.normSetE p q)
    (hab : unitVal a⁻¹ + unitVal b⁻¹ = 2)
    (forms : Step4C5NormalForms data a b)
    (hc1 : forms.c1 ≠ 0) (hc3 : forms.c3 ≠ 0) :
    (forms.w1 = 1 ∧ forms.w2 = 1 ∧ forms.w3 = 1 ∧
      data.t ^ 2 * data.sigma (primeLineElement p q forms.c1) *
        data.t⁻¹ * data.sigma (primeLineElement p q forms.c2) *
          data.t⁻¹ * data.sigma (primeLineElement p q forms.c3) = 1) ∨
      (data.P ⊔ data.U) ⊓
          (MulAut.conj ((data.t ^ 2)⁻¹) • (data.P ⊔ data.U)) =
        data.P ⊔ data.U := by
  classical
  have ht2_norm : data.t ^ 2 ∈ Subgroup.normalizer (data.U : Set G) :=
    data.t_pow_normalizes_U 2
  have ht2_inv_norm : (data.t ^ 2)⁻¹ ∈ Subgroup.normalizer (data.U : Set G) :=
    (Subgroup.normalizer (data.U : Set G)).inv_mem ht2_norm
  have hstep3 := data.P_sup_U_inf_conj_eq_U_or_eq_P_sup_U_of_normalizes_U ht2_inv_norm
  rcases hstep3 with hU | hPU
  · left
    exact data.relationC9_w_eq_one_and_relationC10_of_w3_step3_inf_eq_U
      ha hb hab forms hc1 hc3 hU
  · right
    exact hPU

theorem step3_badBranch_t_sq_conj_mem_P_sup_U
    (data : FieldNormalizerData p q G)
    (hbad :
      (data.P ⊔ data.U) ⊓
          (MulAut.conj ((data.t ^ 2)⁻¹) • (data.P ⊔ data.U)) =
        data.P ⊔ data.U) :
    ∀ ⦃x : G⦄, x ∈ data.P ⊔ data.U →
      data.t ^ 2 * x * (data.t ^ 2)⁻¹ ∈ data.P ⊔ data.U := by
  classical
  let PU : Subgroup G := data.P ⊔ data.U
  intro x hx
  have hx_inf : x ∈ PU ⊓ (MulAut.conj ((data.t ^ 2)⁻¹) • PU) := by
    rw [hbad]
    simpa [PU] using hx
  have hx_smul : x ∈ MulAut.conj ((data.t ^ 2)⁻¹) • PU := hx_inf.2
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hx_smul
  have hsmul : ((MulAut.conj ((data.t ^ 2)⁻¹))⁻¹ • x) =
      data.t ^ 2 * x * (data.t ^ 2)⁻¹ := by
    rw [show ((MulAut.conj ((data.t ^ 2)⁻¹))⁻¹ • x) =
        (MulAut.conj ((data.t ^ 2)⁻¹))⁻¹ x from rfl,
      MulAut.conj_inv_apply]
    group
  rw [hsmul] at hx_smul
  simpa [PU] using hx_smul

theorem step3_badBranch_t_sq_normalizes_P_sup_U
    (data : FieldNormalizerData p q G)
    (hbad :
      (data.P ⊔ data.U) ⊓
          (MulAut.conj ((data.t ^ 2)⁻¹) • (data.P ⊔ data.U)) =
        data.P ⊔ data.U) :
    data.t ^ 2 ∈ Subgroup.normalizer ((data.P ⊔ data.U : Subgroup G) : Set G) := by
  classical
  let PU : Subgroup G := data.P ⊔ data.U
  let g : G := data.t ^ 2
  have hinc : ∀ ⦃x : G⦄, x ∈ PU → g * x * g⁻¹ ∈ PU := by
    intro x hx
    simpa [g, PU] using data.step3_badBranch_t_sq_conj_mem_P_sup_U hbad hx
  have hgpow : g ^ p = 1 := by
    calc
      g ^ p = (data.t ^ 2) ^ p := by rfl
      _ = data.t ^ (2 * p) := by rw [pow_mul]
      _ = data.t ^ (p * 2) := by rw [Nat.mul_comm]
      _ = (data.t ^ p) ^ 2 := by rw [pow_mul]
      _ = 1 := by rw [data.t_pow_p_eq_one, one_pow]
  have hiter : ∀ (n : ℕ) ⦃x : G⦄, x ∈ PU → g ^ n * x * (g ^ n)⁻¹ ∈ PU := by
    intro n
    induction n with
    | zero =>
        intro x hx
        simpa using hx
    | succ n ih =>
        intro x hx
        have hn := ih hx
        have h := hinc hn
        simpa [pow_succ', mul_assoc] using h
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have g_inv_eq : g⁻¹ = g ^ (p - 1) := by
    have hmul : g ^ (p - 1) * g = 1 := by
      calc
        g ^ (p - 1) * g = g ^ ((p - 1) + 1) := by
          rw [pow_succ]
        _ = g ^ p := by
          rw [Nat.sub_one_add_one_eq_of_pos hp_pos]
        _ = 1 := hgpow
    exact inv_eq_of_mul_eq_one_left hmul
  have hinv_inc : ∀ ⦃x : G⦄, x ∈ PU → g⁻¹ * x * (g⁻¹)⁻¹ ∈ PU := by
    intro x hx
    have h := hiter (p - 1) hx
    simpa [g_inv_eq] using h
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    exact hinc hx
  · intro hx
    have hpre := hinv_inc (x := g * x * g⁻¹) hx
    convert hpre using 1
    group

theorem step3_badBranch_t_sq_normalizes_P
    (data : FieldNormalizerData p q G)
    (hbad :
      (data.P ⊔ data.U) ⊓
          (MulAut.conj ((data.t ^ 2)⁻¹) • (data.P ⊔ data.U)) =
        data.P ⊔ data.U) :
    data.t ^ 2 ∈ Subgroup.normalizer (data.P : Set G) :=
  data.normalizer_P_sup_U_le_normalizer_P
    (data.step3_badBranch_t_sq_normalizes_P_sup_U hbad)

theorem step3_badBranch_P1_le_normalizer_P
    (data : FieldNormalizerData p q G)
    (hbad :
      (data.P ⊔ data.U) ⊓
          (MulAut.conj ((data.t ^ 2)⁻¹) • (data.P ⊔ data.U)) =
        data.P ⊔ data.U) :
    data.P1 ≤ Subgroup.normalizer (data.P : Set G) :=
  data.P1_le_normalizer_P_of_t_sq_mem
    (data.step3_badBranch_t_sq_normalizes_P hbad)

theorem step3_badBranch_P1_le_normalizer_W2
    (data : FieldNormalizerData p q G)
    (hbad :
      (data.P ⊔ data.U) ⊓
          (MulAut.conj ((data.t ^ 2)⁻¹) • (data.P ⊔ data.U)) =
        data.P ⊔ data.U) :
    data.P1 ≤ Subgroup.normalizer (data.W2 : Set G) :=
  data.P1_le_normalizer_W2_of_le_normalizer_P
    (data.step3_badBranch_P1_le_normalizer_P hbad)

theorem step3_badBranch_false
    (data : FieldNormalizerData p q G)
    (hbad :
      (data.P ⊔ data.U) ⊓
          (MulAut.conj ((data.t ^ 2)⁻¹) • (data.P ⊔ data.U)) =
        data.P ⊔ data.U) :
    False :=
  data.P1_ne_W2
    (data.P1_eq_W2_of_le_normalizer_W2
      (data.step3_badBranch_P1_le_normalizer_W2 hbad))

theorem relationC9_w_eq_one_and_relationC10_of_c6
    (data : FieldNormalizerData p q G)
    {a b : NormSet.normOneUnits p q}
    (ha : unitVal a⁻¹ ∈ NormSet.normSetE p q)
    (hb : unitVal b⁻¹ ∈ NormSet.normSetE p q)
    (hab : unitVal a⁻¹ + unitVal b⁻¹ = 2)
    (forms : Step4C5NormalForms data a b)
    (hc1 : forms.c1 ≠ 0) (hc3 : forms.c3 ≠ 0) :
    forms.w1 = 1 ∧ forms.w2 = 1 ∧ forms.w3 = 1 ∧
      data.t ^ 2 * data.sigma (primeLineElement p q forms.c1) *
        data.t⁻¹ * data.sigma (primeLineElement p q forms.c2) *
          data.t⁻¹ * data.sigma (primeLineElement p q forms.c3) = 1 := by
  rcases data.relationC9_w_eq_one_and_relationC10_or_step3_inf_eq_P_sup_U
      ha hb hab forms hc1 hc3 with hC10 | hbad
  · exact hC10
  · exact False.elim (data.step3_badBranch_false hbad)

theorem relationC9_w_eq_one_and_relationC10
    (data : FieldNormalizerData p q G)
    {a b : NormSet.normOneUnits p q}
    (ha : unitVal a⁻¹ ∈ NormSet.normSetE p q)
    (hb : unitVal b⁻¹ ∈ NormSet.normSetE p q)
    (hab : unitVal a⁻¹ + unitVal b⁻¹ = 2)
    (forms : Step4C5NormalForms data a b) :
    forms.w1 = 1 ∧ forms.w2 = 1 ∧ forms.w3 = 1 ∧
      data.t ^ 2 * data.sigma (primeLineElement p q forms.c1) *
        data.t⁻¹ * data.sigma (primeLineElement p q forms.c2) *
          data.t⁻¹ * data.sigma (primeLineElement p q forms.c3) = 1 :=
  data.relationC9_w_eq_one_and_relationC10_of_c6
    ha hb hab forms forms.c1_ne_zero forms.c3_ne_zero

def Step4Capstone (data : FieldNormalizerData p q G) : Prop :=
  ∀ a : NormSet.normOneUnits p q,
    unitVal a⁻¹ ∈ NormSet.normSetE p q →
      ∃ u₁ v₁ : NormSet.normOneUnits p q,
        data.s *
            data.sigma
              (SemidirectProduct.inr ((data.tConjNormOneUnitsAut ^ 3)⁻¹ a⁻¹)) *
          data.s ^ (-2 : ℤ) =
        data.sigma (SemidirectProduct.inr u₁) *
          data.sigma (primeLineElement p q (-1 : ZMod p)) *
            data.sigma (SemidirectProduct.inr v₁)

theorem normSetETwistedNormOneStep_tConj_pow_three_inv_of_capstone
    (data : FieldNormalizerData p q G)
    (hcap : data.Step4Capstone) :
    NormSet.normSetETwistedNormOneStep
      (p := p) (q := q) (data.tConjNormOneUnitsAut ^ 3)⁻¹ := by
  intro u hu
  have hcond : unitVal (u⁻¹)⁻¹ ∈
      NormSet.normSetE p q := by
    rw [inv_inv]; exact hu
  obtain ⟨u₁, v₁, hdec⟩ := hcap u⁻¹ hcond
  have hext := data.unitVal_inv_mem_normSetE_of_sigma_first_k_three_decomposition
    ((data.tConjNormOneUnitsAut ^ 3)⁻¹ (u⁻¹)⁻¹) u₁ v₁ hdec
  rw [inv_inv, ← unitVal_inv, ← map_inv] at hext
  rw [NormSet.twistedInv]
  exact hext

theorem normSetTwistedNormOneStep_of_capstone (data : FieldNormalizerData p q G)
    (hcap : data.Step4Capstone) :
    normSetTwistedNormOneStep p q := by
  refine ⟨(data.tConjNormOneUnitsAut ^ 3)⁻¹, ?_,
    data.normSetETwistedNormOneStep_tConj_pow_three_inv_of_capstone hcap⟩
  rw [inv_pow, ← pow_mul, mul_comm, pow_mul, data.tConjNormOneUnitsAut_pow_p_eq_one,
    one_pow, inv_one]

theorem normSetGeneratorRelation_of_capstone (data : FieldNormalizerData p q G)
    (hcap : data.Step4Capstone) :
    normSetGeneratorRelation p q :=
  normSetGeneratorRelation_of_twisted_normOne_step p q
    data.q_prime.pos data.p_odd (data.normSetTwistedNormOneStep_of_capstone hcap)

end Step4

end FieldNormalizerData

end AppC

end

section
namespace AppC

open scoped Pointwise
open scoped BigOperators

variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

namespace FieldNormalizerData

section Step4

local instance factPPrimeStep4'' : Fact p.Prime :=
  ⟨(Fact.out : Nat.Prime p)⟩

theorem sigma_primeLineElement_mem_W2 (data : FieldNormalizerData p q G) (c : ZMod p) :
    data.sigma (primeLineElement p q c) ∈ data.W2 := by
  rw [← data.sigma_P0_eq_W2]
  exact Subgroup.mem_map_of_mem _ (primeLineElement_mem p q c)

theorem sigma_primeLineElement_commute (data : FieldNormalizerData p q G) (c d : ZMod p) :
    Commute (data.sigma (primeLineElement p q c))
      (data.sigma (primeLineElement p q d)) := by
  rw [Commute, SemiconjBy, sigma_primeLineElement_eq_sScalar,
    sigma_primeLineElement_eq_sScalar, sScalar_mul, sScalar_mul, add_comm]

theorem s_commute_sigma_primeLineElement (data : FieldNormalizerData p q G) (c : ZMod p) :
    Commute data.s (data.sigma (primeLineElement p q c)) := by
  have h := data.sigma_primeLineElement_commute 1 c
  rwa [show data.sigma (primeLineElement p q 1) = data.s by
    rw [primeLineElement_one, FieldNormalizerData.s]] at h

theorem step4_sigma_primeLine_prod_eq_one (data : FieldNormalizerData p q G) {c1 c2 c3 : ZMod p}
    (hC10 : data.t ^ 2 * data.sigma (primeLineElement p q c1) *
        data.t⁻¹ * data.sigma (primeLineElement p q c2) *
          data.t⁻¹ * data.sigma (primeLineElement p q c3) = 1) :
    data.sigma (primeLineElement p q c1) *
        data.sigma (primeLineElement p q c2) *
          data.sigma (primeLineElement p q c3) = 1 := by
  set s1 := data.sigma (primeLineElement p q c1) with hs1def
  set s2 := data.sigma (primeLineElement p q c2) with hs2def
  set s3 := data.sigma (primeLineElement p q c3) with hs3def

  have hs1W : s1 ∈ data.W2 := data.sigma_primeLineElement_mem_W2 c1
  have hs2W : s2 ∈ data.W2 := data.sigma_primeLineElement_mem_W2 c2
  have hs3W : s3 ∈ data.W2 := data.sigma_primeLineElement_mem_W2 c3
  have hprodW : s1 * s2 * s3 ∈ data.W2 := mul_mem (mul_mem hs1W hs2W) hs3W

  set σ1 := data.y⁻¹ * s1 * data.y with hσ1def
  set σ2 := data.y⁻¹ * s2 * data.y with hσ2def
  set σ3 := data.y⁻¹ * s3 * data.y with hσ3def

  have hyt2 : data.y⁻¹ * data.t ^ 2 * data.y = data.s ^ 2 := by
    rw [FieldNormalizerData.t, MulAut.conj_apply, pow_two, pow_two]; group
  have hyti : data.y⁻¹ * data.t⁻¹ * data.y = data.s⁻¹ := by
    rw [FieldNormalizerData.t, MulAut.conj_apply]; group
  have hconj : data.s ^ 2 * σ1 * data.s⁻¹ * σ2 * data.s⁻¹ * σ3 = 1 := by
    rw [← hyt2, ← hyti, hσ1def, hσ2def, hσ3def,
      show data.y⁻¹ * data.t ^ 2 * data.y * (data.y⁻¹ * s1 * data.y) *
            (data.y⁻¹ * data.t⁻¹ * data.y) * (data.y⁻¹ * s2 * data.y) *
            (data.y⁻¹ * data.t⁻¹ * data.y) * (data.y⁻¹ * s3 * data.y) =
          data.y⁻¹ * (data.t ^ 2 * s1 * data.t⁻¹ * s2 * data.t⁻¹ * s3) * data.y from by group,
      hC10, mul_one, inv_mul_cancel]

  have hQconj : ∀ g ∈ data.W2, ∀ x ∈ data.Q, g * x * g⁻¹ ∈ data.Q :=
    fun g hg x hx => (Subgroup.mem_normalizer_iff.mp (data.W2_normalizes_Q hg) x).mp hx
  set q1 := σ1 * s1⁻¹ with hq1def
  set q2 := σ2 * s2⁻¹ with hq2def
  set q3 := σ3 * s3⁻¹ with hq3def
  have hq1Q : q1 ∈ data.Q := by
    rw [show q1 = data.y⁻¹ * (s1 * data.y * s1⁻¹) from by rw [hq1def, hσ1def]; group]
    exact mul_mem (inv_mem data.y_mem_Q) (hQconj s1 hs1W data.y data.y_mem_Q)
  have hq2Q : q2 ∈ data.Q := by
    rw [show q2 = data.y⁻¹ * (s2 * data.y * s2⁻¹) from by rw [hq2def, hσ2def]; group]
    exact mul_mem (inv_mem data.y_mem_Q) (hQconj s2 hs2W data.y data.y_mem_Q)
  have hq3Q : q3 ∈ data.Q := by
    rw [show q3 = data.y⁻¹ * (s3 * data.y * s3⁻¹) from by rw [hq3def, hσ3def]; group]
    exact mul_mem (inv_mem data.y_mem_Q) (hQconj s3 hs3W data.y data.y_mem_Q)

  have hsN : data.s ∈ Subgroup.normalizer (data.Q : Set G) := data.s_normalizes_Q
  have hs1N : s1 ∈ Subgroup.normalizer (data.Q : Set G) := data.W2_normalizes_Q hs1W
  have hs2N : s2 ∈ Subgroup.normalizer (data.Q : Set G) := data.W2_normalizes_Q hs2W

  set Q1 := data.s ^ 2 * q1 * (data.s ^ 2)⁻¹ with hQ1def
  set Q2 := data.s ^ 2 * s1 * data.s⁻¹ * q2 * (data.s ^ 2 * s1 * data.s⁻¹)⁻¹ with hQ2def
  set Q3 := data.s ^ 2 * s1 * data.s⁻¹ * s2 * data.s⁻¹ * q3 *
    (data.s ^ 2 * s1 * data.s⁻¹ * s2 * data.s⁻¹)⁻¹ with hQ3def
  have hQ1Q : Q1 ∈ data.Q :=
    (Subgroup.mem_normalizer_iff.mp (pow_mem hsN 2) q1).mp hq1Q
  have hQ2Q : Q2 ∈ data.Q :=
    (Subgroup.mem_normalizer_iff.mp
      (mul_mem (mul_mem (pow_mem hsN 2) hs1N) (inv_mem hsN)) q2).mp hq2Q
  have hQ3Q : Q3 ∈ data.Q :=
    (Subgroup.mem_normalizer_iff.mp
      (mul_mem (mul_mem (mul_mem (mul_mem (pow_mem hsN 2) hs1N) (inv_mem hsN)) hs2N)
        (inv_mem hsN)) q3).mp hq3Q

  have hfactor : data.s ^ 2 * σ1 * data.s⁻¹ * σ2 * data.s⁻¹ * σ3 =
      Q1 * Q2 * Q3 * (data.s ^ 2 * s1 * data.s⁻¹ * s2 * data.s⁻¹ * s3) := by
    rw [hQ1def, hQ2def, hQ3def,
      show σ1 = q1 * s1 by rw [hq1def]; group,
      show σ2 = q2 * s2 by rw [hq2def]; group,
      show σ3 = q3 * s3 by rw [hq3def]; group]
    group

  have hcollapse : data.s ^ 2 * s1 * data.s⁻¹ * s2 * data.s⁻¹ * s3 = s1 * s2 * s3 := by
    have h1 : Commute (data.s ^ 2) s1 := (data.s_commute_sigma_primeLineElement c1).pow_left 2
    have h2 : Commute data.s s2 := data.s_commute_sigma_primeLineElement c2
    rw [h1.eq]
    rw [show s1 * data.s ^ 2 * data.s⁻¹ = s1 * data.s by group,
      show s1 * data.s * s2 = s1 * (data.s * s2) by group, h2.eq,
      show s1 * (s2 * data.s) * data.s⁻¹ = s1 * s2 by group]
  rw [hcollapse] at hfactor

  have hprodQ : s1 * s2 * s3 ∈ data.Q := by
    have hQ0 : Q1 * Q2 * Q3 ∈ data.Q := mul_mem (mul_mem hQ1Q hQ2Q) hQ3Q
    have hone : Q1 * Q2 * Q3 * (s1 * s2 * s3) = 1 := by rw [← hfactor, hconj]
    have hmem : (Q1 * Q2 * Q3)⁻¹ ∈ data.Q := inv_mem hQ0
    rwa [inv_eq_of_mul_eq_one_right hone] at hmem
  have : s1 * s2 * s3 ∈ data.W2 ⊓ data.Q := ⟨hprodW, hprodQ⟩
  rw [data.W2_inf_Q_eq_bot] at this
  simpa using this

theorem zpow_apply_fixed {M : Type*} [Group M] (f : MulAut M) {z : M} (hf : f z = z)
    (m : ℤ) : (f ^ m) z = z := by
  have hfinv : (f⁻¹) z = z := by
    have h1 : (f⁻¹ * f) z = z := by rw [inv_mul_cancel]; rfl
    rwa [MulAut.mul_apply, hf] at h1
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, MulAut.mul_apply, hf, ih]
  | pred k ih => rw [zpow_sub_one, MulAut.mul_apply, hfinv, ih]

theorem w2ConjQAut_eq_one_of_mem_actionCommutator_of_s_fixed
    (data : FieldNormalizerData p q G) {x : ↥data.Q}
    (hx : x ∈ actionCommutator data.w2ConjQAut)
    (hsfix : data.w2ConjQAut ⟨data.s, data.s_mem_W2⟩ x = x) :
    x = 1 := by
  apply data.w2ConjQAut_eq_one_of_mem_actionCommutator_of_fixed hx
  intro w
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (⟨data.s, data.s_mem_W2⟩ : ↥data.W2) ^ n = w := by
    have hwz : (w : G) ∈ Subgroup.zpowers data.s := by
      rw [← data.W2_eq_zpowers_s]; exact w.2
    obtain ⟨n, hn⟩ := hwz
    exact ⟨n, Subtype.ext (by rw [SubgroupClass.coe_zpow]; exact hn)⟩
  rw [← hn, map_zpow]
  exact zpow_apply_fixed _ hsfix n

theorem step4_relation_5076 (data : FieldNormalizerData p q G) {c1 c2 c3 : ZMod p}
    (hC10 : data.t ^ 2 * data.sigma (primeLineElement p q c1) *
        data.t⁻¹ * data.sigma (primeLineElement p q c2) *
          data.t⁻¹ * data.sigma (primeLineElement p q c3) = 1) :
    ∃ yc : G, data.t = yc⁻¹ * data.s * yc ∧
      data.sigma (primeLineElement p q c1) *
          (yc⁻¹ * (data.sigma (primeLineElement p q c1))⁻¹ * yc) * data.t⁻¹ =
        data.t⁻¹ * (yc⁻¹ * (data.sigma (primeLineElement p q c3))⁻¹ * yc) *
          data.sigma (primeLineElement p q c3) := by
  classical
  have := data.Q_commutative
  let : CommGroup ↥data.Q :=
    { (inferInstance : Group ↥data.Q) with
      mul_comm := fun a b => Subtype.ext (setLike_mul_comm (s := data.Q) a.2 b.2) }
  set s1 := data.sigma (primeLineElement p q c1) with hs1def
  set s2 := data.sigma (primeLineElement p q c2) with hs2def
  set s3 := data.sigma (primeLineElement p q c3) with hs3def
  have hs1W : s1 ∈ data.W2 := data.sigma_primeLineElement_mem_W2 c1
  have hs3W : s3 ∈ data.W2 := data.sigma_primeLineElement_mem_W2 c3

  have hs123 : s1 * s2 * s3 = 1 := data.step4_sigma_primeLine_prod_eq_one hC10
  have h12 : s1 * s2 = s3⁻¹ := eq_inv_of_mul_eq_one_left hs123
  have hs2eq : s2 = s1⁻¹ * s3⁻¹ := by rw [← h12]; group

  obtain ⟨yD, hyD_mem, hyD_conj⟩ := data.exists_yD_mem_actionCommutator_conj_s_eq_t
  set Yq : ↥data.Q := yD⁻¹ with hYqdef
  have hYq_mem : Yq ∈ actionCommutator data.w2ConjQAut := inv_mem hyD_mem
  set yc : G := (Yq : G) with hycdef
  have hyc_eq : yc = (yD : G)⁻¹ := by rw [hycdef, hYqdef, InvMemClass.coe_inv]
  have hty : data.t = yc⁻¹ * data.s * yc := by
    rw [hyc_eq, inv_inv, ← hyD_conj, MulAut.conj_apply]
  refine ⟨yc, hty, ?_⟩

  set sW : ↥data.W2 := ⟨data.s, data.s_mem_W2⟩ with hsWdef
  set s1W : ↥data.W2 := ⟨s1, hs1W⟩ with hs1Wdef
  set s3W : ↥data.W2 := ⟨s3, hs3W⟩ with hs3Wdef
  have hsW_coe : (sW : G) = data.s := rfl
  have hs1W_coe : (s1W : G) = s1 := rfl
  have hs3W_coe : (s3W : G) = s3 := rfl

  set YB : ↥data.Q :=
    (data.w2ConjQAut s3W⁻¹ Yq)⁻¹ * data.w2ConjQAut sW Yq *
      (data.w2ConjQAut (sW * s1W) Yq)⁻¹ * Yq with hYBdef
  have hYB_mem : YB ∈ actionCommutator data.w2ConjQAut := by
    rw [hYBdef]
    exact mul_mem (mul_mem (mul_mem (inv_mem (actionCommutator_smul_mem data.w2ConjQAut _ hYq_mem))
      (actionCommutator_smul_mem data.w2ConjQAut _ hYq_mem)) (inv_mem (actionCommutator_smul_mem data.w2ConjQAut _ hYq_mem))) hYq_mem

  have hYB_coe : (YB : G) =
      (s3⁻¹ * yc * s3)⁻¹ * (data.s * yc * data.s⁻¹) *
        (data.s * s1 * yc * s1⁻¹ * data.s⁻¹)⁻¹ * yc := by
    rw [hYBdef]
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv, data.w2ConjQAut_apply_coe,
      hsW_coe, hs1W_coe, hs3W_coe, hycdef]
    group

  set starQ : ↥data.Q :=
    Yq⁻¹ * data.w2ConjQAut (sW * sW) Yq * (data.w2ConjQAut (sW * (sW * s1W)) Yq)⁻¹ *
      data.w2ConjQAut (sW * s1W) Yq * (data.w2ConjQAut (sW * s3W⁻¹) Yq)⁻¹ *
        data.w2ConjQAut s3W⁻¹ Yq with hstarQdef

  have hstarQ_coe : (starQ : G) =
      data.t ^ 2 * s1 * data.t⁻¹ * s2 * data.t⁻¹ * s3 := by
    have hc1 : Commute data.s s1 := data.s_commute_sigma_primeLineElement c1
    have hc3 : Commute data.s s3 := data.s_commute_sigma_primeLineElement c3
    have ht2 : data.t ^ 2 = yc⁻¹ * (data.s * data.s) * yc := by rw [hty, pow_two]; group
    have hti : data.t⁻¹ = yc⁻¹ * data.s⁻¹ * yc := by rw [hty]; group

    have hSC : (starQ : G) =
        (yc⁻¹ * (data.s * data.s) * yc) *
          (data.s⁻¹ * data.s⁻¹ * data.s * data.s * s1) *
          (yc⁻¹ * s1⁻¹ * data.s⁻¹ * data.s⁻¹ * data.s * s1 * yc) *
          (s1⁻¹ * data.s⁻¹ * data.s * s3⁻¹) *
          (yc⁻¹ * s3 * data.s⁻¹ * s3⁻¹ * yc) * s3 := by
      rw [hstarQdef]
      simp only [Subgroup.coe_mul, InvMemClass.coe_inv, data.w2ConjQAut_apply_coe,
        hsW_coe, hs1W_coe, hs3W_coe, hycdef]
      group

    have e3 : s1⁻¹ * data.s⁻¹ * data.s⁻¹ * data.s * s1 = data.s⁻¹ := by
      rw [show s1⁻¹ * data.s⁻¹ * data.s⁻¹ * data.s * s1 = s1⁻¹ * data.s⁻¹ * s1 from by group,
        mul_assoc, (hc1.inv_left).eq]; group
    have e5 : s3 * data.s⁻¹ * s3⁻¹ = data.s⁻¹ := by
      rw [(hc3.inv_left.eq).symm]; group
    rw [hSC, ht2, hti, hs2eq,
      show data.s⁻¹ * data.s⁻¹ * data.s * data.s * s1 = s1 from by group,
      show yc⁻¹ * s1⁻¹ * data.s⁻¹ * data.s⁻¹ * data.s * s1 * yc =
          yc⁻¹ * (s1⁻¹ * data.s⁻¹ * data.s⁻¹ * data.s * s1) * yc from by group,
      e3,
      show s1⁻¹ * data.s⁻¹ * data.s * s3⁻¹ = s1⁻¹ * s3⁻¹ from by group,
      show yc⁻¹ * s3 * data.s⁻¹ * s3⁻¹ * yc = yc⁻¹ * (s3 * data.s⁻¹ * s3⁻¹) * yc from by group,
      e5]
  have hstarQ1 : starQ = 1 := by
    apply Subtype.ext
    rw [hstarQ_coe, hC10, OneMemClass.coe_one]

  have hA : data.w2ConjQAut sW YB * YB⁻¹ = starQ := by
    have hadd : (Additive.ofMul (data.w2ConjQAut sW YB * YB⁻¹) :
        Additive ↥data.Q) = Additive.ofMul starQ := by
      rw [hYBdef, hstarQdef]
      simp only [map_mul, map_inv, MulAut.mul_apply, mul_inv_rev, inv_inv, ofMul_mul,
        ofMul_inv]
      abel
    exact Additive.ofMul.injective hadd
  have hβfix : data.w2ConjQAut sW YB = YB :=
    mul_inv_eq_one.mp (by rw [hA]; exact hstarQ1)
  have hYB1 : YB = 1 :=
    data.w2ConjQAut_eq_one_of_mem_actionCommutator_of_s_fixed hYB_mem hβfix

  have hR1 : (s3⁻¹ * yc * s3)⁻¹ * (data.s * yc * data.s⁻¹) *
      (data.s * s1 * yc * s1⁻¹ * data.s⁻¹)⁻¹ * yc = 1 := by
    rw [← hYB_coe, hYB1, OneMemClass.coe_one]
  have hW : s3⁻¹ * (yc⁻¹ * s3 * yc) * (yc⁻¹ * data.s * yc) * s1 *
      (yc⁻¹ * s1⁻¹ * yc) * (yc⁻¹ * data.s⁻¹ * yc) = 1 := by
    rw [show s3⁻¹ * (yc⁻¹ * s3 * yc) * (yc⁻¹ * data.s * yc) * s1 *
          (yc⁻¹ * s1⁻¹ * yc) * (yc⁻¹ * data.s⁻¹ * yc) =
        (s3⁻¹ * yc * s3)⁻¹ * (data.s * yc * data.s⁻¹) *
          (data.s * s1 * yc * s1⁻¹ * data.s⁻¹)⁻¹ * yc from by group]
    exact hR1
  rw [hty, ← mul_inv_eq_one,
    show s1 * (yc⁻¹ * s1⁻¹ * yc) * (yc⁻¹ * data.s * yc)⁻¹ *
        ((yc⁻¹ * data.s * yc)⁻¹ * (yc⁻¹ * s3⁻¹ * yc) * s3)⁻¹ =
      (s3⁻¹ * (yc⁻¹ * s3 * yc) * (yc⁻¹ * data.s * yc))⁻¹ *
        (s3⁻¹ * (yc⁻¹ * s3 * yc) * (yc⁻¹ * data.s * yc) * s1 *
          (yc⁻¹ * s1⁻¹ * yc) * (yc⁻¹ * data.s⁻¹ * yc)) *
        (s3⁻¹ * (yc⁻¹ * s3 * yc) * (yc⁻¹ * data.s * yc)) from by group,
    hW, mul_one, inv_mul_cancel]

theorem conj_mem_P_sup_U_of_inf_conj_eq (data : FieldNormalizerData p q G) {g : G}
    (hbad : (data.P ⊔ data.U) ⊓
        (MulAut.conj g⁻¹ • (data.P ⊔ data.U)) = data.P ⊔ data.U) :
    ∀ ⦃x : G⦄, x ∈ data.P ⊔ data.U → g * x * g⁻¹ ∈ data.P ⊔ data.U := by
  intro x hx
  have hx_inf : x ∈ (data.P ⊔ data.U) ⊓
      (MulAut.conj g⁻¹ • (data.P ⊔ data.U)) := by rw [hbad]; exact hx
  have hx_smul : x ∈ MulAut.conj g⁻¹ • (data.P ⊔ data.U) := hx_inf.2
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hx_smul
  have hsmul : ((MulAut.conj g⁻¹)⁻¹ • x) = g * x * g⁻¹ := by
    rw [show ((MulAut.conj g⁻¹)⁻¹ • x) = (MulAut.conj g⁻¹)⁻¹ x from rfl,
      MulAut.conj_inv_apply]; group
  rwa [hsmul] at hx_smul

theorem mem_normalizer_P_sup_U_of_conj_of_pow (data : FieldNormalizerData p q G) {g : G}
    (hconj : ∀ ⦃x : G⦄, x ∈ data.P ⊔ data.U → g * x * g⁻¹ ∈ data.P ⊔ data.U)
    (hgp : g ^ p = 1) :
    g ∈ Subgroup.normalizer ((data.P ⊔ data.U : Subgroup G) : Set G) := by
  classical
  let PU : Subgroup G := data.P ⊔ data.U
  have hiter : ∀ (n : ℕ) ⦃x : G⦄, x ∈ PU → g ^ n * x * (g ^ n)⁻¹ ∈ PU := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih => intro x hx; simpa [pow_succ', mul_assoc] using hconj (ih hx)
  have hp_pos : 0 < p := (Fact.out : Nat.Prime p).pos
  have g_inv_eq : g⁻¹ = g ^ (p - 1) := by
    have hmul : g ^ (p - 1) * g = 1 := by
      rw [← pow_succ, Nat.sub_one_add_one_eq_of_pos hp_pos, hgp]
    exact inv_eq_of_mul_eq_one_left hmul
  have hinv_inc : ∀ ⦃x : G⦄, x ∈ PU → g⁻¹ * x * (g⁻¹)⁻¹ ∈ PU := by
    intro x hx
    simpa [g_inv_eq] using hiter (p - 1) hx
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨fun hx => hconj hx, fun hx => ?_⟩
  have hpre := hinv_inc (x := g * x * g⁻¹) hx
  convert hpre using 1; group

theorem step3_inf_conj_eq_U_of_mem_P1 (data : FieldNormalizerData p q G) {g : G}
    (hg : g ∈ data.P1) (hg1 : g ≠ 1) :
    (data.P ⊔ data.U) ⊓ (MulAut.conj g⁻¹ • (data.P ⊔ data.U)) =
      data.U := by
  rcases data.P_sup_U_inf_conj_eq_U_or_eq_P_sup_U_of_normalizes_U
      (inv_mem (data.P1_normalizes_U hg)) with hU | hPU
  · exact hU
  · exfalso
    have hgp : g ^ p = 1 := by
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (data.P1_eq_zpowers_t ▸ hg)
      rw [← hn, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        data.t_pow_p_eq_one, one_zpow]
    have hgP : g ∈ Subgroup.normalizer (data.P : Set G) :=
      data.normalizer_P_sup_U_le_normalizer_P
        (data.mem_normalizer_P_sup_U_of_conj_of_pow
          (data.conj_mem_P_sup_U_of_inf_conj_eq hPU) hgp)
    have horder : orderOf g = p := by
      rcases ((Fact.out : Nat.Prime p).eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hgp))
        with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) hg1
      · exact h
    have hP1g : data.P1 = Subgroup.zpowers g := by
      refine (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hg) ?_).symm
      rw [Nat.card_zpowers, horder, data.P1_eq_zpowers_t, Nat.card_zpowers,
        data.t_orderOf_eq_p]
    exact data.P1_ne_W2 (data.P1_eq_W2_of_le_normalizer_W2
      (data.P1_le_normalizer_W2_of_le_normalizer_P
        (hP1g ▸ Subgroup.zpowers_le.mpr hgP)))

theorem step4_sigma_primeLine_eq_s_inv (data : FieldNormalizerData p q G)
    {c1 c3 : ZMod p}
    (hc1 : c1 ≠ 0) (_hc3 : c3 ≠ 0) (yc : G) (hty : data.t = yc⁻¹ * data.s * yc)
    (hrel : data.sigma (primeLineElement p q c1) *
        (yc⁻¹ * (data.sigma (primeLineElement p q c1))⁻¹ * yc) * data.t⁻¹ =
      data.t⁻¹ * (yc⁻¹ * (data.sigma (primeLineElement p q c3))⁻¹ * yc) *
        data.sigma (primeLineElement p q c3)) :
    data.sigma (primeLineElement p q c1) = data.s⁻¹ := by
  classical
  set s1 := data.sigma (primeLineElement p q c1) with hs1def
  set s3 := data.sigma (primeLineElement p q c3) with hs3def
  have hs1W : s1 ∈ data.W2 := data.sigma_primeLineElement_mem_W2 c1
  have hs3W : s3 ∈ data.W2 := data.sigma_primeLineElement_mem_W2 c3

  have hconj_zpow : ∀ n : ℤ, (yc⁻¹ * data.s * yc) ^ n = yc⁻¹ * data.s ^ n * yc := by
    intro n
    rw [show yc⁻¹ * data.s * yc = MulAut.conj yc⁻¹ data.s from by
      rw [MulAut.conj_apply, inv_inv], ← map_zpow, MulAut.conj_apply, inv_inv]
  have hmem_W2_P1 : ∀ w ∈ data.W2, yc⁻¹ * w * yc ∈ data.P1 := by
    intro w hw
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (data.W2_eq_zpowers_s ▸ hw)
    rw [data.P1_eq_zpowers_t, Subgroup.mem_zpowers_iff]
    exact ⟨n, by rw [hty, hconj_zpow, hn]⟩
  have ht1_P1 : yc⁻¹ * s1 * yc ∈ data.P1 := hmem_W2_P1 s1 hs1W
  by_contra hne

  set g : G := (yc⁻¹ * s1 * yc)⁻¹ * data.t⁻¹ with hgdef
  have hg_P1 : g ∈ data.P1 := mul_mem (inv_mem ht1_P1) (inv_mem data.t_mem_P1)
  have hg1 : g ≠ 1 := by
    intro hg0
    apply hne
    have ht1eq : yc⁻¹ * s1 * yc = data.t⁻¹ :=
      inv_injective (eq_inv_of_mul_eq_one_left (hgdef ▸ hg0))
    have h2 : yc⁻¹ * s1 * yc = yc⁻¹ * data.s⁻¹ * yc := by rw [ht1eq, hty]; group
    exact mul_left_cancel (mul_right_cancel h2)

  obtain ⟨u, hu_ne⟩ := exists_normOneUnit_ne_one p q data.q_prime.one_lt
  set U_elt := data.sigma (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q)
    with hUdef
  have hU_elt : U_elt ∈ data.U := by
    rw [hUdef, ← data.sigma_U_eq_U]
    exact ⟨SemidirectProduct.inr u, ⟨u, rfl⟩, rfl⟩

  have hs1g : s1 * g = data.t⁻¹ * (yc⁻¹ * s3⁻¹ * yc) * s3 := by
    rw [hgdef,
      show s1 * ((yc⁻¹ * s1 * yc)⁻¹ * data.t⁻¹) =
        s1 * (yc⁻¹ * s1⁻¹ * yc) * data.t⁻¹ from by group]
    exact hrel

  set v : G := (s1 * g)⁻¹ * U_elt * (s1 * g) with hvdef

  have hconjU : ∀ h : G, h ∈ Subgroup.normalizer (data.U : Set G) →
      ∀ x : G, x ∈ data.U → h * x * h⁻¹ ∈ data.U :=
    fun h hh x hx => (Subgroup.mem_normalizer_iff.mp hh x).mp hx

  have hv_conj : v ∈ MulAut.conj g⁻¹ • (data.P ⊔ data.U) := by
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    have heq : (MulAut.conj g⁻¹)⁻¹ • v = s1⁻¹ * U_elt * s1 := by
      rw [show (MulAut.conj g⁻¹)⁻¹ • v = (MulAut.conj g⁻¹)⁻¹ v from rfl,
        MulAut.conj_inv_apply, hvdef]; group
    rw [heq]
    exact mul_mem (mul_mem (Subgroup.mem_sup_left (data.W2_le_P (inv_mem hs1W)))
      (Subgroup.mem_sup_right hU_elt)) (Subgroup.mem_sup_left (data.W2_le_P hs1W))

  have hv_PU : v ∈ data.P ⊔ data.U := by
    have hvrw : v = s3⁻¹ * ((yc⁻¹ * s3⁻¹ * yc)⁻¹ *
        (data.t * U_elt * data.t⁻¹) * (yc⁻¹ * s3⁻¹ * yc)) * s3 := by
      rw [hvdef, hs1g]; group
    rw [hvrw]
    have h1 : data.t * U_elt * data.t⁻¹ ∈ data.U :=
      hconjU data.t data.t_normalizes_U U_elt hU_elt
    have ht3i_N : (yc⁻¹ * s3⁻¹ * yc) ∈ Subgroup.normalizer (data.U : Set G) :=
      data.P1_normalizes_U (hmem_W2_P1 s3⁻¹ (inv_mem hs3W))
    have h2 : (yc⁻¹ * s3⁻¹ * yc)⁻¹ * (data.t * U_elt * data.t⁻¹) *
        ((yc⁻¹ * s3⁻¹ * yc)⁻¹)⁻¹ ∈ data.U :=
      hconjU _ (inv_mem ht3i_N) _ h1
    rw [inv_inv] at h2
    exact mul_mem (mul_mem (Subgroup.mem_sup_left (data.W2_le_P (inv_mem hs3W)))
      (Subgroup.mem_sup_right h2)) (Subgroup.mem_sup_left (data.W2_le_P hs3W))

  have hv_U : v ∈ data.U := by
    have hstep3 := data.step3_inf_conj_eq_U_of_mem_P1 hg_P1 hg1
    rw [← hstep3]; exact ⟨hv_PU, hv_conj⟩

  have hu_s1 : s1⁻¹ * U_elt * s1 ∈ data.U := by
    have hconj_v : g * v * g⁻¹ = s1⁻¹ * U_elt * s1 := by rw [hvdef]; group
    rw [← hconj_v]
    exact hconjU g (data.P1_normalizes_U hg_P1) v hv_U

  have hmem_step : data.sigma (primeLineElement p q (-c1)) *
      data.sigma (SemidirectProduct.inr u : NormSet.normOneFrobeniusGroup p q) *
        data.sigma (primeLineElement p q c1) ∈ data.U := by
    rw [primeLineElement_neg, map_inv]
    exact hu_s1
  rcases data.generatorRelation_step2_primeLine_of_sigma_mem_U
    (c := -c1) (d := c1) u hmem_step with hzero | hone
  · exact hc1 hzero.2
  · exact hu_ne hone.1

theorem step4Capstone (data : FieldNormalizerData p q G) : data.Step4Capstone := by
  intro a ha
  obtain ⟨b, hab, hb⟩ := data.exists_companion_of_unitVal_inv_mem_normSetE ha
  obtain ⟨forms⟩ := data.exists_step4C5NormalForms a b
  have hC10 := (data.relationC9_w_eq_one_and_relationC10 ha hb hab forms).2.2.2
  obtain ⟨yc, hty, h5076⟩ := data.step4_relation_5076 hC10
  have hs1 : data.sigma (primeLineElement p q forms.c1) = data.s⁻¹ :=
    data.step4_sigma_primeLine_eq_s_inv forms.c1_ne_zero forms.c3_ne_zero yc hty h5076
  refine ⟨forms.u1, forms.v1, ?_⟩
  rw [← data.step4M1_eq_sigma_inr, forms.hM1, hs1,
    ← data.sScalar_neg_one_eq_sigma_primeLineElement, ← data.s_inv_eq_sScalar_neg_one]

theorem normSetGeneratorRelation_of_hypothesisB (data : FieldNormalizerData p q G) :
    normSetGeneratorRelation p q :=
  data.normSetGeneratorRelation_of_capstone data.step4Capstone

end Step4

end FieldNormalizerData

end AppC

end

section
open _root_.Subgroup AppC
theorem lemmaC2' {p q : ℕ} [Fact p.Prime] (hp : Odd p) (hq : q.Prime) (hqo : Odd q) :
    2 ≤ (NormSet.normSetE p q).ncard := by
  have hp2 := (Fact.out : p.Prime).two_le
  rcases eq_or_ne q 3 with rfl | hq3
  · exact NormSet.normSetE_ncard_ge_two_of_eq_three p hp
  · have h3 : 3 ≤ p := by obtain ⟨k, hk⟩ := hp; omega
    have h4 : 4 ≤ q := by obtain ⟨k, hk⟩ := hqo; have := hq.two_le; omega
    obtain ⟨a, hane, h1, h2⟩ := two_le_card (p := p) h3 h4
    have ha : a ∈ NormSet.normSetE p q := by
      refine ⟨?_, ?_⟩
      · rw [NormSet.normN_eq_algebraMap_norm p q hq.ne_zero, h1, map_one]
      · rw [NormSet.normN_eq_algebraMap_norm p q hq.ne_zero, h2, map_one]
    have hsub : ({1, a} : Set (GaloisField p q)) ⊆ NormSet.normSetE p q := by
      rw [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨NormSet.one_mem_normSetE p q, ha⟩
    rw [← Set.ncard_pair hane.symm]
    exact Set.ncard_le_ncard hsub (NormSet.normSetE p q).toFinite

theorem even_case {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hA : ((p ^ q - 1) / (p - 1)).Coprime (p - 1)) (hno : ¬ (Odd p ∧ Odd q)) : p ≤ q := by
  rcases hp.eq_two_or_odd' with rfl | hpodd
  · exact hq.two_le
  · exfalso
    have hq2 : q = 2 := by
      by_contra h
      exact hno ⟨hpodd, hq.odd_of_ne_two h⟩
    subst hq2
    have hp2 := hp.two_le
    have hdiv : (p ^ 2 - 1) / (p - 1) = p + 1 := by
      have := Nat.sq_sub_sq p 1
      rw [one_pow] at this
      rw [this]; exact Nat.mul_div_cancel _ (by omega)
    rw [hdiv] at hA
    have h := Nat.dvd_gcd (show 2 ∣ p + 1 by obtain ⟨k, hk⟩ := hpodd; omega)
      (show 2 ∣ p - 1 by obtain ⟨k, hk⟩ := hpodd; omega)
    rw [hA] at h
    omega

theorem final_aux : ∀ (S : Type) [Group S] [Finite S] (p q : ℕ) [Fact p.Prime], q.Prime →
    ((p ^ q - 1) / (p - 1)).Coprime (p - 1) →
    ∀ (α : Multiplicative (GaloisField p q) →* S)
      (β : NormSet.normOneUnits p q →* S)
      (Q : Subgroup S) (y : S), Function.Injective α → Function.Injective β →
      (∀ u x, β u * α (Multiplicative.ofAdd x) * (β u)⁻¹ =
        α (Multiplicative.ofAdd ((u : (GaloisField p q)ˣ) * x))) →
      (∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a) → ¬ p ∣ Nat.card Q → y ∈ Q →
      (∀ c : ZMod p, α (Multiplicative.ofAdd (algebraMap _ _ c)) ∈ normalizer (Q : Set S)) →
      (∀ c : ZMod p, y * α (Multiplicative.ofAdd (algebraMap _ _ c)) * y⁻¹ ∈
        normalizer (β.range : Set S)) →
      p ≤ q := by
  intro S _ _ p q _ hq hA α β Q y hα hβ hact hQ hpQ hy hn1 hn2
  have hp : p.Prime := Fact.out
  by_cases hodd : Odd p ∧ Odd q
  swap
  · exact even_case hp hq hA hodd
  have hcomp : ∀ u : NormSet.normOneUnits p q,
      α.comp (NormSet.normOneMulAction p q u).toMonoidHom =
        (MulAut.conj (β u)).toMonoidHom.comp α := by
    intro u
    refine MonoidHom.ext fun x => ?_
    exact (hact u (Multiplicative.toAdd x)).symm
  let σ : NormSet.normOneFrobeniusGroup p q →* S := SemidirectProduct.lift α β hcomp
  have hch : CharP (GaloisField p q) p := by
    rw [← Algebra.charP_iff (ZMod p) (GaloisField p q) p]; exact ZMod.charP p
  have hσ : Function.Injective σ := by
    rw [injective_iff_map_eq_one]
    intro g hg
    have h1 : α g.left * β g.right = 1 := hg
    have h2 : β g.right ^ p = 1 := by
      rw [eq_inv_of_mul_eq_one_right h1, inv_pow, ← map_pow]
      have : g.left ^ p = 1 := by
        have h0 : p • Multiplicative.toAdd g.left = 0 := by
          rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
        exact h0
      rw [this, map_one, inv_one]
    have h3 : g.right ^ p = 1 := hβ (by rw [map_pow, h2, map_one])
    have h4 : g.right = 1 := by
      have hd := orderOf_dvd_of_pow_eq_one h3
      have hd2 := orderOf_dvd_natCard g.right
      rcases (Nat.dvd_prime hp).mp hd with h | h
      · exact orderOf_eq_one_iff.mp h
      · exfalso
        have hcard : Nat.card (NormSet.normOneUnits p q) = (p ^ q - 1) / (p - 1) :=
          NormSet.normOneUnits_card p q hq.ne_zero
        have hd3 : p ∣ p ^ q - 1 := by
          have h5 : p - 1 ∣ p ^ q - 1 := by simpa using Nat.sub_dvd_pow_sub_pow p 1 q
          rw [h] at hd2
          exact (hd2.trans hcard.dvd).trans (Nat.div_dvd_of_dvd h5)
        have h6 : p ∣ p ^ q := dvd_pow_self p hq.ne_zero
        have h7 := (Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ hp.pos) h6).mp hd3
        exact hp.one_lt.ne' (Nat.dvd_one.mp h7)
    rw [h4, map_one, mul_one] at h1
    exact SemidirectProduct.ext (hα (h1.trans (map_one α).symm)) h4
  have hline : ∀ g ∈ (primeLine p q).map σ, ∃ c : ZMod p,
      g = α (Multiplicative.ofAdd (algebraMap _ _ c)) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show Multiplicative.toAdd x ∈ _ from hx)
    refine ⟨c, ?_⟩
    have hc' : algebraMap (ZMod p) (GaloisField p q) c = Multiplicative.toAdd x := by
      rw [← hc, Algebra.smul_def, mul_one]
    rw [hc']
    exact SemidirectProduct.lift_inl ..
  have hU : (NormSet.normOneFrobeniusComplement p q).map σ = β.range := by
    rw [NormSet.normOneFrobeniusComplement, MonoidHom.map_range]
    exact congrArg MonoidHom.range (SemidirectProduct.lift_comp_inr (h := hcomp))
  let hb : HypothesisBAbstract p q S :=
    { sigma := σ
      sigma_injective := hσ
      Q := Q
      Q_finite := inferInstance
      Q_commutative := ⟨⟨fun a b => Subtype.ext (hQ a a.2 b b.2)⟩⟩
      Q_pPrime := hpQ
      y := y
      y_mem_Q := hy
      primeLine_normalizes_Q := by
        intro g hg
        obtain ⟨c, rfl⟩ := hline g hg
        exact hn1 c
      primeLine_conj_normalizes_U := by
        rw [hU]
        intro g hg
        obtain ⟨h, hh, rfl⟩ := hg
        obtain ⟨c, rfl⟩ := hline h hh
        exact hn2 c }
  have hrel := (hb.toFieldNormalizerData hq hodd.1 hA).normSetGeneratorRelation_of_hypothesisB
  exact NormSet.lemmaC1 p q hq
    (NormSet.normSetE_eq_inv_of_forall_normN_two_mul_sub_one p q hq.pos hrel)
    (lemmaC2' hodd.1 hq hodd.2)

theorem final : ∀ (S : Type) [Group S] [Finite S] (p q : ℕ) [Fact p.Prime], q.Prime →
    ((p ^ q - 1) / (p - 1)).Coprime (p - 1) →
    ∀ (α : Multiplicative (GaloisField p q) →* S)
      (β : (Units.map (Algebra.norm (ZMod p) (S := GaloisField p q))).ker →* S)
      (Q : Subgroup S) (y : S), Function.Injective α → Function.Injective β →
      (∀ u x, β u * α (Multiplicative.ofAdd x) * (β u)⁻¹ =
        α (Multiplicative.ofAdd ((u : (GaloisField p q)ˣ) * x))) →
      (∀ a ∈ Q, ∀ b ∈ Q, a * b = b * a) → ¬ p ∣ Nat.card Q → y ∈ Q →
      (∀ c : ZMod p, α (Multiplicative.ofAdd (algebraMap _ _ c)) ∈ normalizer (Q : Set S)) →
      (∀ c : ZMod p, y * α (Multiplicative.ofAdd (algebraMap _ _ c)) * y⁻¹ ∈
        normalizer (β.range : Set S)) →
      p ≤ q := fun S _ _ p q _ hq hA α β Q y hα hβ hact hQ hpQ hy hn1 hn2 =>
  final_aux S p q hq hA α β Q y hα hβ hact hQ hpQ hy hn1 hn2

end

end OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H4

theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1.H4 :=
  OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H1_R1_H4.final
