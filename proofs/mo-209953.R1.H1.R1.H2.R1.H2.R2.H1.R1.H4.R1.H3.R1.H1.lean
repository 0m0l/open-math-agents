import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Subgroup MulAction

namespace OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1_H1

open OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1 (perm_injective not_comm index_ge sylow_data)
open OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1 hiding H1 H2 main

section Main

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

/-- Sylow data in an arbitrary finite group. -/
theorem sylow_gen {A : Type*} [Group A] [Finite A] {p : ℕ} (hp : p.Prime) (x : A)
    (hx : orderOf x = p) (h2 : ¬ p ^ 2 ∣ Nat.card A) :
    ∃ e n : ℕ, e ∣ p - 1 ∧ n % p = 1 ∧ Nat.card (centralizer {x}) * e * n = Nat.card A ∧
      (e = 1 → ∃ M : Subgroup A, M.Normal ∧ Nat.card M * p = Nat.card A) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcx : Nat.card (zpowers x) = p := by rw [Nat.card_zpowers, hx]
  have hd : p ∣ Nat.card A := hx ▸ orderOf_dvd_natCard x
  have hfac : (Nat.card A).factorization p = 1 := by
    have h1 := (hp.dvd_iff_one_le_factorization Nat.card_pos.ne').mp hd
    have h3 := mt (hp.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr h2
    omega
  let P : Sylow p A := Sylow.ofCard (zpowers x) (by rw [hcx, hfac, pow_one])
  have hP : (P : Subgroup A) = zpowers x := rfl
  have hcent : centralizer ((zpowers x : Subgroup A) : Set A) = centralizer {x} := by
    ext g
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_iff]
    constructor
    · intro h; exact (h x (Subgroup.mem_zpowers x)).symm
    · rintro h y ⟨k, rfl⟩
      exact ((show Commute g x from h).zpow_right k).symm
  have hle : centralizer {x} ≤ normalizer (zpowers x : Set A) := by
    rw [← hcent]; exact Subgroup.centralizer_le_normalizer _
  refine ⟨(centralizer {x}).relIndex (normalizer (zpowers x : Set A)),
    (normalizer (zpowers x : Set A)).index, ?_, ?_, ?_, ?_⟩
  · have key := card_dvd_of_injective _
      (QuotientGroup.kerLift_injective (zpowers x).normalizerMonoidHom)
    rw [normalizerMonoidHom_ker, ← index, ← relIndex, hcent, IsCyclic.card_mulAut, hcx,
      Nat.totient_prime hp] at key
    exact key
  · have h1 := card_sylow_modEq_one p A
    rw [P.card_eq_index_normalizer] at h1
    have h3 : 1 % p = 1 := Nat.mod_eq_of_lt hp.one_lt
    exact (show (normalizer (zpowers x : Set A)).index % p = 1 % p from h1).trans h3
  · have := Subgroup.relIndex_mul_relIndex ⊥ _ _ bot_le hle
    rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left] at this
    rw [this, Subgroup.card_mul_index]
  · intro h
    have hNC : normalizer ((P : Subgroup A) : Set A) ≤ centralizer ((P : Subgroup A) : Set A) := by
      rw [hP, hcent]; exact Subgroup.relIndex_eq_one.mp h
    have hc := MonoidHom.ker_transferSylow_isComplement' P hNC
    refine ⟨(MonoidHom.transferSylow P hNC).ker, inferInstance, ?_⟩
    have := hc.card_mul_card
    rwa [show Nat.card (P : Subgroup A) = p from hcx] at this


/-- Elements of order 5 have centralizers of the same order. -/
theorem cent_card (hG : Nat.card G = 20160) [Fact (Nat.Prime 5)] (x x' : G) (hx : orderOf x = 5)
    (hx' : orderOf x' = 5) : Nat.card (centralizer {x'}) = Nat.card (centralizer {x}) := by
  obtain ⟨-, -, -, -, -, -, P, hP, -⟩ := setup hG x hx
  obtain ⟨-, -, -, -, -, -, P', hP', -⟩ := setup hG x' hx'
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P P'
  have h1 : g * x * g⁻¹ ∈ zpowers x' := by
    rw [← hP', ← hg]
    exact ⟨x, by change x ∈ (P : Subgroup G); rw [hP]; exact Subgroup.mem_zpowers x, rfl⟩
  have h2 : zpowers (g * x * g⁻¹) = zpowers x' := by
    apply Subgroup.eq_of_le_of_card_ge (by rwa [Subgroup.zpowers_le])
    rw [Nat.card_zpowers, Nat.card_zpowers, hx', show g * x * g⁻¹ = MulAut.conj g x from rfl,
      MulEquiv.orderOf_eq, hx]
  have h3 : centralizer {x'} = (centralizer {x}).map (MulAut.conj g).toMonoidHom := by
    ext u
    rw [Subgroup.mem_centralizer_singleton_iff]
    constructor
    · intro hu
      refine ⟨g⁻¹ * u * g, ?_, ?_⟩
      · obtain ⟨j, hj⟩ := h1
        have h4 : Commute u (g * x * g⁻¹) := by
          rw [← hj]; exact (show Commute u x' from hu).zpow_right j
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        calc g⁻¹ * u * g * x = g⁻¹ * (u * (g * x * g⁻¹)) * g := by group
          _ = g⁻¹ * ((g * x * g⁻¹) * u) * g := by rw [h4.eq]
          _ = x * (g⁻¹ * u * g) := by group
      · change g * (g⁻¹ * u * g) * g⁻¹ = u
        group
    · rintro ⟨v, hv, rfl⟩
      have hv' : Commute v x := Subgroup.mem_centralizer_singleton_iff.mp hv
      have h5 : x' ∈ zpowers (g * x * g⁻¹) := by rw [h2]; exact Subgroup.mem_zpowers x'
      obtain ⟨j, hj⟩ := h5
      have h6 : Commute (g * v * g⁻¹) (g * x * g⁻¹) := by
        change g * v * g⁻¹ * (g * x * g⁻¹) = g * x * g⁻¹ * (g * v * g⁻¹)
        calc g * v * g⁻¹ * (g * x * g⁻¹) = g * (v * x) * g⁻¹ := by group
          _ = g * (x * v) * g⁻¹ := by rw [hv'.eq]
          _ = g * x * g⁻¹ * (g * v * g⁻¹) := by group
      have h7 := h6.zpow_right j
      change Commute (g * v * g⁻¹) x'
      rw [← hj]; exact h7
  rw [h3]
  exact (Nat.card_congr ((centralizer {x}).equivMapOfInjective _
    (MulAut.conj g).injective).toEquiv).symm

omit [IsSimpleGroup G] in
/-- An element of order 5 that normalizes a subgroup of order 9 centralizes it. -/
theorem nine [Fact (Nat.Prime 5)] (x : G) (hx : orderOf x = 5) (R : Subgroup G)
    (hR : Nat.card R = 9) (hn : x ∈ normalizer (R : Set G)) : 9 ∣ Nat.card (centralizer {x}) := by
  let act : MulAction (zpowers x) R :=
    { smul := fun g r => ⟨(g : G) * r * (g : G)⁻¹, (Subgroup.mem_normalizer_iff.mp
        ((Subgroup.zpowers_le.mpr hn) g.2) r).mp r.2⟩
      one_smul := fun r => Subtype.ext (by
        change ((1 : zpowers x) : G) * r * ((1 : zpowers x) : G)⁻¹ = r; simp)
      mul_smul := fun a b r => Subtype.ext (by
        change ((a * b : zpowers x) : G) * r * ((a * b : zpowers x) : G)⁻¹ =
          a * (b * r * (b : G)⁻¹) * (a : G)⁻¹
        push_cast; group) }
  have hpg : IsPGroup 5 (zpowers x) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
  have h1 := hpg.card_modEq_card_fixedPoints R
  rw [hR] at h1
  let F : Subgroup G := R ⊓ centralizer {x}
  have h2 : Nat.card (fixedPoints (zpowers x) R) ≤ Nat.card F := by
    apply Nat.card_le_card_of_injective (fun r : fixedPoints (zpowers x) R =>
      (⟨r.1.1, r.1.2, Subgroup.mem_centralizer_singleton_iff.mpr (by
        have h3 : x * r.1.1 * x⁻¹ = r.1.1 :=
          congrArg Subtype.val (r.2 ⟨x, Subgroup.mem_zpowers x⟩)
        exact (mul_inv_eq_iff_eq_mul.mp h3).symm)⟩ : F))
    intro a b h
    exact Subtype.ext (Subtype.ext (congrArg (fun f : F => (f : G)) h))
  have h4 : Nat.card F ∣ 9 := hR ▸ Subgroup.card_dvd_of_le inf_le_left
  have h5 : 9 % 5 = Nat.card (fixedPoints (zpowers x) R) % 5 := h1
  have h6 : Nat.card F = 9 := by
    have h7 : Nat.card F ≤ 9 := Nat.le_of_dvd (by norm_num) h4
    have h8 : 4 ≤ Nat.card F := by omega
    interval_cases hF : Nat.card F <;> omega
  rw [← h6]
  exact Subgroup.card_dvd_of_le inf_le_right

/-- No subgroup of order 180 contains the centralizer of `x` if that centralizer has order 30. -/
theorem no_180 (hG : Nat.card G = 20160) [Fact (Nat.Prime 5)] (x : G) (hx : orderOf x = 5)
    (hc : Nat.card (centralizer {x}) = 30) (A : Subgroup G) (hA : Nat.card A = 180)
    (hxA : x ∈ A) (hcA : 30 ∣ Nat.card (centralizer {(⟨x, hxA⟩ : A)})) : False := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨e, n, he, hn, hen, hM⟩ := sylow_gen (p := 5) (by norm_num) (⟨x, hxA⟩ : A)
    (by rw [← Subgroup.orderOf_coe]; exact hx) (by rw [hA]; norm_num)
  obtain ⟨j, hj⟩ := hcA
  rw [hj, hA] at hen
  have hjen : j * e * n = 6 := by
    have : 30 * j * e * n = 30 * (j * e * n) := by ring
    omega
  have he1 : e = 1 := by
    have hn6 : n ∣ 6 := ⟨j * e, by rw [← hjen]; ring⟩
    have he6 : e ∣ 6 := ⟨j * n, by rw [← hjen]; ring⟩
    have hn' : n ≤ 6 := Nat.le_of_dvd (by norm_num) hn6
    have he' : e ≤ 4 := Nat.le_of_dvd (by norm_num) he
    have hj6 : j ≤ 6 := Nat.le_of_dvd (by norm_num) ⟨e * n, by rw [← hjen]; ring⟩
    have hj' : j * 30 ∣ 30 := by
      have h1 : Nat.card (centralizer {(⟨x, hxA⟩ : A)}) ∣ Nat.card (centralizer {x}) := by
        apply Subgroup.card_dvd_of_injective
          (((A.subtype).comp (centralizer {(⟨x, hxA⟩ : A)}).subtype).codRestrict
            (centralizer {x}) (fun u => Subgroup.mem_centralizer_singleton_iff.mpr
              (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp u.2))))
        intro a b h
        exact Subtype.ext (Subtype.ext (congrArg (fun f : centralizer {x} => (f : G)) h))
      rw [hj, hc] at h1
      rwa [mul_comm]
    have hj1 : j = 1 := by
      have := Nat.le_of_dvd (by norm_num) hj'
      have : j ≠ 0 := by rintro rfl; simp at hjen
      omega
    subst hj1
    interval_cases n <;> omega
  obtain ⟨M, hMn, hMc⟩ := hM he1
  have hM36 : Nat.card M = 36 := by omega
  let R : Sylow 3 M := default
  have hR9 : Nat.card R = 9 := by
    rw [R.card_eq_multiplicity, hM36, show (36 : ℕ) = 3 ^ 2 * 4 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization_pow (by norm_num)]
    have : (4 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
    simp [this]
  have hfr := Sylow.normalizer_sup_eq_top R
  let R' : Subgroup A := (R : Subgroup M).map M.subtype
  have h5 : 5 ∣ Nat.card (normalizer (R' : Set A)) := by
    have h1 : M.index = 5 := by
      have := M.card_mul_index
      rw [hA, hM36] at this; omega
    have h4 : M.relIndex (normalizer (R' : Set A) ⊔ M) = M.relIndex (normalizer (R' : Set A)) :=
      Subgroup.relIndex_sup_right _ _
    rw [show normalizer (R' : Set A) ⊔ M = ⊤ from hfr, Subgroup.relIndex_top_right, h1] at h4
    rw [h4]; exact Subgroup.relIndex_dvd_card _ _
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := normalizer (R' : Set A)) 5 h5
  rw [← Subgroup.orderOf_coe] at hy
  have hR'9 : Nat.card R' = 9 := by
    rw [← hR9]
    exact (Nat.card_congr ((R : Subgroup M).equivMapOfInjective _ M.subtype_injective).toEquiv).symm
  have h7 := nine (y : A) hy R' hR'9 y.2
  have h8 : Nat.card (centralizer {(y : A)}) ∣ Nat.card (centralizer {((y : A) : G)}) := by
    apply Subgroup.card_dvd_of_injective
      (((A.subtype).comp (centralizer {(y : A)}).subtype).codRestrict
        (centralizer {((y : A) : G)}) (fun u => Subgroup.mem_centralizer_singleton_iff.mpr
          (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp u.2))))
    intro a b h
    exact Subtype.ext (Subtype.ext (congrArg (fun f : centralizer {((y : A) : G)} => (f : G)) h))
  have h9 := h7.trans h8
  rw [cent_card hG x _ hx (by rw [Subgroup.orderOf_coe]; exact hy), hc] at h9
  revert h9; decide

/-- Case one: an involution commutes with `x` and with `z`. -/
theorem case_one (hG : Nat.card G = 20160) (x z w : G) (hx : orderOf x = 5) (hz : orderOf z = 3)
    (hw : orderOf w = 2) (hxz : x * z = z * x) (hwx : w * x = x * w)
    (hc : Nat.card (centralizer {x}) = 30)
    (h360 : Nat.card (normalizer (zpowers z : Set G)) = 360)
    (hle : normalizer (zpowers x : Set G) ≤ normalizer (zpowers z : Set G)) (hwz : w * z = z * w) :
    False := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  obtain ⟨e0, he0, hn, hn8, hcard, hS, P, hP, hfix⟩ := setup hG x hx
  have hXN : Nat.card (Sylow 5 G) = (normalizer (zpowers x : Set G)).index := by
    have h : (P : Set G) = (zpowers x : Set G) := congrArg (fun K : Subgroup G => (K : Set G)) hP
    rw [P.card_eq_index_normalizer, h]
  have h336 : Nat.card (Sylow 5 G) = 336 := by
    rw [hc] at hcard; rcases he0 with rfl | rfl <;> omega
  let N : Subgroup G := normalizer (zpowers x : Set G)
  let H : Subgroup G := normalizer (zpowers z : Set G)
  have hx5 : x ^ 5 = 1 := hx ▸ pow_orderOf_eq_one x
  have hz3 : z ^ 3 = 1 := hz ▸ pow_orderOf_eq_one z
  have hw2 : w * w = 1 := by rw [← pow_two, ← hw, pow_orderOf_eq_one]
  have cxz : Commute x z := hxz
  have cwx : Commute w x := hwx
  have cwz : Commute w z := hwz
  have hxN : x ∈ N := Subgroup.le_normalizer (Subgroup.mem_zpowers x)
  have hxH : x ∈ H := hle hxN
  -- the centralizer of `x`
  let C : Subgroup G := centralizer {x}
  have memC : ∀ u, u ∈ C ↔ u * x = x * u := fun u => Subgroup.mem_centralizer_singleton_iff
  have hxC : x ∈ C := (memC x).mpr rfl
  have hzC : z ∈ C := (memC z).mpr hxz.symm
  have hwC : w ∈ C := (memC w).mpr hwx
  let a : C := ⟨x * z, mul_mem hxC hzC⟩
  have ha : orderOf a = 15 := by
    rw [← Subgroup.orderOf_coe]
    change orderOf (x * z) = 15
    rw [cxz.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hz]; norm_num), hx, hz]
  have hai : (zpowers a).index = 2 := by
    have := (zpowers a).card_mul_index
    rw [Nat.card_zpowers, ha, show Nat.card C = 30 from hc] at this
    omega
  have hxz15 : (x * z) ^ 15 = 1 := by
    have h1 : orderOf (x * z) = 15 := by rw [← ha, ← Subgroup.orderOf_coe]
    rw [← h1, pow_orderOf_eq_one]
  have hwa : (⟨w, hwC⟩ : C) ∉ zpowers a := by
    rintro ⟨j, hj⟩
    have h1 : (x * z) ^ j = w := congrArg Subtype.val hj
    have h2 : w ^ 15 = 1 := by
      rw [← h1, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hxz15, one_zpow]
    have h3 : orderOf w ∣ 15 := orderOf_dvd_of_pow_eq_one h2
    rw [hw] at h3; omega
  have descC : ∀ u ∈ C, ∃ j : ℤ, u = (x * z) ^ j ∨ u = (x * z) ^ j * w := by
    intro u hu
    by_cases h : (⟨u, hu⟩ : C) ∈ zpowers a
    · obtain ⟨j, hj⟩ := h
      exact ⟨j, Or.inl (congrArg Subtype.val hj).symm⟩
    · have h1 : (⟨u, hu⟩ : C) * ⟨w, hwC⟩ ∈ zpowers a :=
        (Subgroup.mul_mem_iff_of_index_two hai).mpr ⟨fun h' => absurd h' h, fun h' => absurd h' hwa⟩
      obtain ⟨j, hj⟩ := h1
      have h2 : (x * z) ^ j = u * w := congrArg Subtype.val hj
      refine ⟨j, Or.inr ?_⟩
      rw [h2, mul_assoc, hw2, mul_one]
  have cw : ∀ u ∈ C, Commute u w := by
    intro u hu
    have h1 : ∀ j : ℤ, Commute ((x * z) ^ j) w := fun j =>
      ((cwx.mul_right cwz).zpow_right j).symm
    obtain ⟨j, h | h⟩ := descC u hu
    · rw [h]; exact h1 j
    · rw [h]; exact (h1 j).mul_left (Commute.refl w)
  have cz : ∀ u ∈ C, Commute u z := by
    intro u hu
    have h1 : ∀ j : ℤ, Commute ((x * z) ^ j) z := fun j => (cxz.mul_left (Commute.refl z)).zpow_left j
    obtain ⟨j, h | h⟩ := descC u hu
    · rw [h]; exact h1 j
    · rw [h]; exact (h1 j).mul_left cwz
  have inv_unique : ∀ u ∈ C, u * u = 1 → u ≠ 1 → u = w := by
    intro u hu hu2 hu1
    have key : ∀ j : ℤ, (x * z) ^ j * (x * z) ^ j = 1 → (x * z) ^ j = 1 := by
      intro j hj
      have h2 : ((x * z) ^ j) ^ 15 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hxz15, one_zpow]
      have h3 : ((x * z) ^ j) ^ 2 = 1 := by rw [pow_two]; exact hj
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by norm_num : Nat.Coprime 15 2)
        (orderOf_dvd_of_pow_eq_one h2) (orderOf_dvd_of_pow_eq_one h3))
    obtain ⟨j, h | h⟩ := descC u hu
    · exact absurd (h.trans (key j (h ▸ hu2))) hu1
    · have h1 : Commute ((x * z) ^ j) w := ((cwx.mul_right cwz).zpow_right j).symm
      have h2 : (x * z) ^ j * (x * z) ^ j = 1 := by
        calc (x * z) ^ j * (x * z) ^ j = ((x * z) ^ j * (x * z) ^ j) * (w * w) := by
              rw [hw2, mul_one]
          _ = ((x * z) ^ j * w) * ((x * z) ^ j * w) := h1.mul_mul_mul_comm _ _
          _ = 1 := by rw [← h]; exact hu2
      rw [h, key j h2, one_mul]
  have three_unique : ∀ u ∈ C, u ^ 3 = 1 → u ∈ zpowers z := by
    intro u hu hu3
    have h10 : (x * z) ^ 10 = z := by
      rw [cxz.mul_pow]
      calc x ^ 10 * z ^ 10 = (x ^ 5) ^ 2 * ((z ^ 3) ^ 3 * z) := by group
        _ = z := by rw [hx5, hz3, one_pow, one_pow, one_mul, one_mul]
    have hu10 : u ^ 10 = u := by
      calc u ^ 10 = (u ^ 3) ^ 3 * u := by group
        _ = u := by rw [hu3, one_pow, one_mul]
    have hw10 : w ^ 10 = 1 := by
      calc w ^ 10 = (w * w) ^ 5 := by rw [← pow_two, ← pow_mul]
        _ = 1 := by rw [hw2, one_pow]
    have h1 : ∀ j : ℤ, ((x * z) ^ j) ^ 10 = z ^ j := by
      intro j
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h10]
    obtain ⟨j, h | h⟩ := descC u hu
    · exact ⟨j, by change z ^ j = u; rw [← h1 j, ← h, hu10]⟩
    · refine ⟨j, ?_⟩
      have h2 : Commute ((x * z) ^ j) w := ((cwx.mul_right cwz).zpow_right j).symm
      change z ^ j = u
      rw [← hu10, h, h2.mul_pow, hw10, mul_one, h1 j]
  -- the six Sylow 5-subgroups in `H`
  let O := orbit H P
  have hNc : Nat.card N = 60 := by
    have := N.card_mul_index
    rw [← hXN, h336, hG] at this; omega
  have hstab : ∀ g : G, g • P = P ↔ g ∈ N := by
    intro g
    have h : (P : Set G) = (zpowers x : Set G) := congrArg (fun K : Subgroup G => (K : Set G)) hP
    rw [Sylow.smul_eq_iff_mem_normalizer, h]
  have hO : Nat.card O = 6 := by
    have h1 := (stabilizer H P).card_mul_index
    have h2 : Nat.card (stabilizer H P) = 60 := by
      rw [← hNc]
      apply Nat.card_congr
      exact
        { toFun := fun g => ⟨g.1.1, (hstab _).mp g.2⟩
          invFun := fun g => ⟨⟨g.1, hle g.2⟩, (hstab _).mpr g.2⟩
          left_inv := fun g => rfl
          right_inv := fun g => rfl }
    rw [h2, show Nat.card H = 360 from h360] at h1
    have h3 : (stabilizer H P).index = Nat.card O :=
      (Nat.card_congr (orbitEquivQuotientStabilizer H P)).symm
    omega
  have hxP : x • P = P := (hstab x).mpr hxN
  let xH : H := ⟨x, hxH⟩
  let o : O := ⟨P, mem_orbit_self P⟩
  have hxo : ∀ q : O, xH • q = q → q = o := fun q hq =>
    Subtype.ext (hfix q.1 (congrArg Subtype.val hq))
  -- elements that commute with `x` and have order prime to 5 act trivially
  have trivO : ∀ u : H, (u : G) ∈ C → (∃ n : ℕ, Nat.Coprime n 5 ∧ (u : G) ^ n = 1) →
      ∀ q : O, u • q = q := by
    rintro u hu ⟨n, hn5, hun⟩ q
    have cux : Commute (u : G) x := (memC _).mp hu
    have huP : (u : G) • P = P := by
      apply hfix; rw [smul_smul, ← cux.eq, ← smul_smul, hxP]
    by_cases hq : q = o
    · rw [hq]; exact Subtype.ext huP
    have hreach : ∃ i : ℕ, xH ^ i • q = u • q := by
      let f : Option (Fin 5) → O := fun i => i.elim o (fun i => xH ^ i.1 • q)
      have hpw : ∀ d : ℕ, 0 < d → d < 5 → xH ^ d • q ≠ q := by
        intro d h0 h5 h
        apply hq; apply hxo
        have h1 : xH ^ d ∈ stabilizer H q := h
        have hx5' : xH ^ 5 = 1 := Subtype.ext hx5
        have h2 : ∃ k, xH = (xH ^ d) ^ k := by
          interval_cases d
          · exact ⟨1, by simp⟩
          · exact ⟨3, by rw [← pow_mul, show 2 * 3 = 5 + 1 by norm_num, pow_add, hx5']; simp⟩
          · exact ⟨2, by rw [← pow_mul, show 3 * 2 = 5 + 1 by norm_num, pow_add, hx5']; simp⟩
          · exact ⟨4, by rw [← pow_mul, show 4 * 4 = 5 * 3 + 1 by norm_num, pow_add, pow_mul, hx5']; simp⟩
        obtain ⟨k, hk⟩ := h2
        have h3 : xH ∈ stabilizer H q := by
          have := Subgroup.pow_mem _ h1 k
          rwa [← hk] at this
        exact h3
      have hxoo : ∀ i : ℕ, xH ^ i • o = o := fun i =>
        Subgroup.pow_mem (stabilizer H o) (show xH ∈ stabilizer H o from Subtype.ext hxP) i
      have hlt : ∀ i j : Fin 5, i < j → xH ^ i.1 • q ≠ xH ^ j.1 • q := by
        intro i j hij h
        have h2 : j.1 = i.1 + (j.1 - i.1) := by have := Fin.lt_def.mp hij; omega
        rw [h2, pow_add, mul_smul] at h
        exact hpw (j.1 - i.1) (by have := Fin.lt_def.mp hij; omega) (by omega)
          (smul_left_cancel _ h).symm
      have hf : Function.Injective f := by
        rintro (_ | i) (_ | j) h
        · rfl
        · exfalso; apply hq
          have h1 : o = xH ^ j.1 • q := h
          rw [← hxoo j.1] at h1; exact (smul_left_cancel _ h1).symm
        · exfalso; apply hq
          have h1 : xH ^ i.1 • q = o := h
          rw [← hxoo i.1] at h1; exact smul_left_cancel _ h1
        · have h1 : xH ^ i.1 • q = xH ^ j.1 • q := h
          rcases lt_trichotomy i j with h2 | h2 | h2
          · exact absurd h1 (hlt i j h2)
          · rw [h2]
          · exact absurd h1.symm (hlt j i h2)
      have hb := (Nat.bijective_iff_injective_and_card f).mpr ⟨hf, by
        rw [hO, Nat.card_eq_fintype_card]; rfl⟩
      obtain ⟨i, hi⟩ := hb.2 (u • q)
      cases i with
      | none =>
        exfalso; apply hq
        have h1 : o = u • q := hi
        have h2 : u • o = o := Subtype.ext huP
        rw [← h2] at h1; exact (smul_left_cancel _ h1).symm
      | some i => exact ⟨i.1, hi⟩
    obtain ⟨i, hi⟩ := hreach
    have cu : Commute u xH := Subtype.ext cux
    have h1 : ∀ k : ℕ, u ^ k • q = (xH ^ i) ^ k • q := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_smul, ih, ← mul_smul, ((cu.pow_right i).pow_right k).eq, mul_smul, ← hi,
          ← mul_smul, ← pow_succ]
    have h2 : (xH ^ i) ^ n ∈ stabilizer H q := by
      change (xH ^ i) ^ n • q = q
      rw [← h1, show u ^ n = 1 from Subtype.ext hun, one_smul]
    have h3 : (xH ^ i) ^ 5 ∈ stabilizer H q := by
      rw [← pow_mul, mul_comm, pow_mul, show xH ^ 5 = 1 from Subtype.ext hx5, one_pow]
      exact one_mem _
    have h4 : (xH ^ i) ^ (Nat.gcd n 5) ∈ stabilizer H q := by
      rw [← zpow_natCast, Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul]
      exact mul_mem (Subgroup.zpow_mem _ (by rw [zpow_natCast]; exact h2) _)
        (Subgroup.zpow_mem _ (by rw [zpow_natCast]; exact h3) _)
    rw [hn5, pow_one] at h4
    rw [← hi]; exact h4
  -- elements that act trivially commute with `x`
  let ker : Subgroup H := (MulAction.toPermHom H O).ker
  have memker : ∀ u : H, u ∈ ker ↔ ∀ q : O, u • q = q := by
    intro u
    rw [MonoidHom.mem_ker, Equiv.Perm.ext_iff]; exact Iff.rfl
  have hxker : ∀ k : ℤ, xH ^ k ∈ ker → x ^ k = 1 := by
    intro k hk
    by_contra hne
    have hord : orderOf (x ^ k) = 5 := by
      have h1 : orderOf (x ^ k) ∣ 5 := orderOf_dvd_of_pow_eq_one (by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx5, one_zpow])
      rcases (Nat.dvd_prime (by norm_num)).mp h1 with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) hne
      · exact h
    have h2 : zpowers (x ^ k) = zpowers x := by
      apply Subgroup.eq_of_le_of_card_ge
      · rw [Subgroup.zpowers_le]; exact ⟨k, rfl⟩
      · rw [Nat.card_zpowers, Nat.card_zpowers, hord, hx]
    obtain ⟨j, hj⟩ : x ∈ zpowers (x ^ k) := h2 ▸ Subgroup.mem_zpowers x
    have h3 : xH ∈ ker := by
      have h4 : xH = (xH ^ k) ^ j := Subtype.ext hj.symm
      rw [h4]; exact Subgroup.zpow_mem _ hk j
    have h5 : ∀ q : O, q = o := fun q => hxo q ((memker xH).mp h3 q)
    have : Nat.card O = 1 := Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun a b => (h5 a).trans (h5 b).symm⟩, ⟨o⟩⟩
    omega
  have kerC : ∀ u : H, u ∈ ker → (u : G) ∈ C := by
    intro u hu
    have h1 : (u : G) ∈ N := (hstab _).mp (congrArg Subtype.val ((memker u).mp hu o))
    have h2 : (u : G) * x * (u : G)⁻¹ ∈ zpowers x :=
      (Subgroup.mem_normalizer_iff.mp h1 x).mp (Subgroup.mem_zpowers x)
    obtain ⟨k, hk⟩ := h2
    have hk' : x ^ k = u * x * (u : G)⁻¹ := hk
    have h3 : xH ^ (k - 1) ∈ ker := by
      have h4 : xH ^ (k - 1) = u * (xH * u⁻¹ * xH⁻¹) := by
        apply Subtype.ext
        change x ^ (k - 1) = u * (x * (u : G)⁻¹ * x⁻¹)
        rw [zpow_sub_one, hk']; group
      rw [h4]
      exact mul_mem hu ((inferInstance : ker.Normal).conj_mem _ (inv_mem hu) xH)
    have h5 := hxker _ h3
    rw [zpow_sub_one, hk'] at h5
    rw [memC]
    have h6 := mul_inv_eq_one.mp h5
    exact mul_inv_eq_iff_eq_mul.mp h6
  -- `w` is central in `H`
  have hwH : w ∈ H := hle (Subgroup.centralizer_le_normalizer _ (by
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨j, rfl⟩
    exact (cwx.zpow_right j).eq.symm))
  have hzH : z ∈ H := Subgroup.le_normalizer (Subgroup.mem_zpowers z)
  have hw1 : w ≠ 1 := by rintro rfl; rw [orderOf_one] at hw; omega
  have hHw : H ≤ centralizer {w} := by
    intro h hh
    have h1 : (⟨w, hwH⟩ : H) ∈ ker := (memker _).mpr
      (trivO ⟨w, hwH⟩ hwC ⟨2, by norm_num, by rw [pow_two]; exact hw2⟩)
    have h2 := kerC _ ((inferInstance : ker.Normal).conj_mem _ h1 ⟨h, hh⟩)
    have h3 : h * w * h⁻¹ = w := by
      apply inv_unique _ h2
      · calc h * w * h⁻¹ * (h * w * h⁻¹) = h * (w * w) * h⁻¹ := by group
          _ = 1 := by rw [hw2]; group
      · intro h4
        apply hw1
        have h4' : h * w * h⁻¹ = 1 := h4
        calc w = h⁻¹ * (h * w * h⁻¹) * h := by group
          _ = 1 := by rw [h4']; group
    exact Subgroup.mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h3)
  -- index-2 subgroups of `H` do not contain the centralizer of `x`
  have no2 : ∀ A : Subgroup H, C.subgroupOf H ≤ A → A.index ≠ 2 := by
    intro A hCA hA2
    let A' : Subgroup G := A.map H.subtype
    have hA' : Nat.card A' = 180 := by
      have h1 : Nat.card A' = Nat.card A :=
        (Nat.card_congr (A.equivMapOfInjective _ H.subtype_injective).toEquiv).symm
      have h2 := A.card_mul_index
      rw [hA2, show Nat.card H = 360 from h360] at h2
      omega
    have hCH : ∀ u ∈ C, u ∈ H := fun u hu => by
      apply hle
      apply Subgroup.centralizer_le_normalizer
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨j, rfl⟩
      exact ((show Commute u x from (memC u).mp hu).zpow_right j).eq.symm
    have hCA' : ∀ u ∈ C, u ∈ A' := fun u hu => ⟨⟨u, hCH u hu⟩, hCA hu, rfl⟩
    refine no_180 hG x hx hc A' hA' (hCA' x hxC) ?_
    rw [← hc]
    apply Subgroup.card_dvd_of_injective
      ({ toFun := fun u => ⟨⟨u, hCA' u u.2⟩, Subgroup.mem_centralizer_singleton_iff.mpr
          (Subtype.ext ((memC u).mp u.2))⟩
         map_one' := rfl
         map_mul' := fun _ _ => rfl } : C →* centralizer {(⟨x, hCA' x hxC⟩ : A')})
    intro a b h
    exact Subtype.ext (congrArg (fun f : centralizer {(⟨x, hCA' x hxC⟩ : A')} => ((f : A') : G)) h)
  -- `z` is central in `H`
  have hzc : ∀ h ∈ H, Commute h z := by
    let A : Subgroup H := (centralizer {z}).subgroupOf H
    have hCA : C.subgroupOf H ≤ A := fun u hu =>
      Subgroup.mem_centralizer_singleton_iff.mpr (cz u hu)
    by_cases hA : A = ⊤
    · intro h hh
      have : (⟨h, hh⟩ : H) ∈ A := hA ▸ Subgroup.mem_top _
      exact Subgroup.mem_centralizer_singleton_iff.mp this
    · exfalso
      apply no2 A hCA
      rw [Subgroup.index_eq_two_iff]
      obtain ⟨t, ht⟩ : ∃ t : H, t ∉ A := by
        by_contra! h; exact hA (eq_top_iff.mpr fun u _ => h u)
      have dich : ∀ u : H, u ∈ A ∨ (u : G) * z * (u : G)⁻¹ = z⁻¹ := by
        intro u
        rcases fix_or_inv z u hz ((Subgroup.mem_normalizer_iff.mp u.2 z).mp
          (Subgroup.mem_zpowers z)) with h | h
        · exact Or.inl (Subgroup.mem_centralizer_singleton_iff.mpr h)
        · exact Or.inr h
      have hzz : z⁻¹ ≠ z := by
        intro h
        have h1 : z ^ 2 = 1 := by rw [pow_two]; nth_rewrite 1 [← h]; exact inv_mul_cancel z
        have := orderOf_dvd_of_pow_eq_one h1
        rw [hz] at this; omega
      have htt := (dich t).resolve_left ht
      refine ⟨t, fun u => ?_⟩
      have memA : ∀ v : H, v ∈ A ↔ (v : G) * z * (v : G)⁻¹ = z := fun v =>
        Subgroup.mem_centralizer_singleton_iff.trans mul_inv_eq_iff_eq_mul.symm
      have hmul : ((u * t : H) : G) * z * ((u * t : H) : G)⁻¹ = ((u : G) * z * (u : G)⁻¹)⁻¹ := by
        calc ((u * t : H) : G) * z * ((u * t : H) : G)⁻¹
            = u * (t * z * (t : G)⁻¹) * (u : G)⁻¹ := by push_cast; group
          _ = _ := by rw [htt]; group
      rcases dich u with h | h
      · right
        refine ⟨h, fun h' => hzz ?_⟩
        rw [memA] at h h'
        rw [hmul, h] at h'; exact h'
      · left
        refine ⟨?_, fun h' => hzz ?_⟩
        · rw [memA, hmul, h, inv_inv]
        · rw [memA, h] at h'; exact h'
  -- the centralizer of `w` is `H`
  have hHt : H ≠ ⊤ := by
    intro h
    have h1 : Nat.card H = 360 := h360
    rw [h, Subgroup.card_top, hG] at h1; omega
  have hwt : centralizer {w} ≠ ⊤ := by
    intro h
    have h1 : w ∈ center G := by
      rw [Subgroup.mem_center_iff]; intro g
      exact Subgroup.mem_centralizer_singleton_iff.mp (h ▸ Subgroup.mem_top g)
    rcases (inferInstance : (center G).Normal).eq_bot_or_eq_top with hb | ht
    · rw [hb] at h1; exact hw1 (Subgroup.mem_bot.mp h1)
    · exact not_comm hG ⟨⟨fun a b => (Subgroup.mem_center_iff.mp (ht ▸ Subgroup.mem_top b) a)⟩⟩
  have hHi : H.index = 56 := by
    have := H.card_mul_index
    rw [show Nat.card H = 360 from h360, hG] at this; omega
  have hwi : (centralizer {w}).index = 56 := by
    have h1 := index_ge hG _ hwt
    have h2 := index_mod hS x hx _ (hle.trans hHw)
    have h3 : (centralizer {w}).index ∣ 56 := hHi ▸ Subgroup.index_dvd_of_le hHw
    have key : ∀ i ∈ Nat.divisors 56, 8 ≤ i → i % 5 = 1 → i = 56 := by decide +kernel
    exact key _ (Nat.mem_divisors.mpr ⟨h3, by norm_num⟩) h1 h2
  have hwEq : H = centralizer {w} := by
    apply Subgroup.eq_of_le_of_card_ge hHw
    have h1 := (centralizer {w}).card_mul_index
    rw [hwi, hG] at h1
    rw [show Nat.card H = 360 from h360]; omega
  have memH : ∀ h : G, h ∈ H ↔ h * w = w * h := fun h => by
    rw [hwEq]; exact Subgroup.mem_centralizer_singleton_iff
  -- another conjugate of `w` in `H`
  obtain ⟨m, a1, a2, a3, a4, a5⟩ := inv_count hG hS x hx H hle hHt w hw cwx
  rw [hHi] at a3
  obtain ⟨g, hgH, hgw⟩ : ∃ g : G, g ∉ H ∧ g⁻¹ * w * g ∈ H := by
    have h1 : 1 < Nat.card {q : G ⧸ H // w • q = q} := by
      by_contra h
      have : Nat.card {q : G ⧸ H // w • q = q} = 1 := by omega
      omega
    have h2 := Finite.one_lt_card_iff_nontrivial.mp h1
    obtain ⟨q, hq⟩ := exists_ne (⟨((1 : G) : G ⧸ H), a5⟩ : {q : G ⧸ H // w • q = q})
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective q.1
    refine ⟨g, ?_, ?_⟩
    · intro h
      apply hq; apply Subtype.ext
      rw [← hg]; exact QuotientGroup.eq.mpr (by simpa using inv_mem h)
    · have h3 : ((w * g : G) : G ⧸ H) = (g : G ⧸ H) := by
        have := q.2; rw [← hg] at this; exact this
      have h4 := H.inv_mem (QuotientGroup.eq.mp h3)
      simpa [mul_assoc] using h4
  have conj_comm : ∀ u v : G, Commute (g⁻¹ * u * g) (g⁻¹ * v * g) → Commute u v := by
    intro u v h
    calc u * v = g * ((g⁻¹ * u * g) * (g⁻¹ * v * g)) * g⁻¹ := by group
      _ = g * ((g⁻¹ * v * g) * (g⁻¹ * u * g)) * g⁻¹ := by rw [h.eq]
      _ = v * u := by group
  have hw'z : Commute (g⁻¹ * w * g) z := hzc _ hgw
  have hgzH : g * z * g⁻¹ ∈ H := by
    rw [memH]
    have h1 : Commute (g⁻¹ * w * g) (g⁻¹ * (g * z * g⁻¹) * g) := by
      have : g⁻¹ * (g * z * g⁻¹) * g = z := by group
      rw [this]; exact hw'z
    exact (conj_comm _ _ h1).symm
  have hz'H : g⁻¹ * z * g ∈ H := by
    rw [memH]
    have h1 := hzc _ hgzH
    have h2 : Commute z (g⁻¹ * z * g) := by
      calc z * (g⁻¹ * z * g) = g⁻¹ * ((g * z * g⁻¹) * z) * g := by group
        _ = g⁻¹ * (z * (g * z * g⁻¹)) * g := by rw [h1.eq]
        _ = g⁻¹ * z * g * z := by group
    have h3 : g⁻¹ * z * g ∈ H := by
      apply Subgroup.centralizer_le_normalizer
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨j, rfl⟩
      exact h2.zpow_left j
    exact (memH _).mp h3
  let w' : H := ⟨g⁻¹ * w * g, hgw⟩
  let z' : H := ⟨g⁻¹ * z * g, hz'H⟩
  have hw'2 : w' * w' = 1 := Subtype.ext (by
    change g⁻¹ * w * g * (g⁻¹ * w * g) = 1
    calc g⁻¹ * w * g * (g⁻¹ * w * g) = g⁻¹ * (w * w) * g := by group
      _ = 1 := by rw [hw2]; group)
  have hz'3 : z' ^ 3 = 1 := Subtype.ext (by
    change (g⁻¹ * z * g) ^ 3 = 1
    calc (g⁻¹ * z * g) ^ 3 = g⁻¹ * z ^ 3 * g := by
          simp only [pow_succ, pow_zero, one_mul]; group
      _ = 1 := by rw [hz3]; group)
  have cwz' : Commute w' z' := Subtype.ext (by
    change g⁻¹ * w * g * (g⁻¹ * z * g) = g⁻¹ * z * g * (g⁻¹ * w * g)
    calc g⁻¹ * w * g * (g⁻¹ * z * g) = g⁻¹ * (w * z) * g := by group
      _ = g⁻¹ * (z * w) * g := by rw [hwz]
      _ = _ := by group)
  have hw'ne : (w' : G) ≠ w := by
    intro h
    apply hgH; rw [memH]
    have h1 : g⁻¹ * w * g = w := h
    calc g * w = g * (g⁻¹ * w * g) := by rw [h1]
      _ = w * g := by group
  have hw'1 : (w' : G) ≠ 1 := by
    intro h
    apply hw1
    have h1 : g⁻¹ * w * g = 1 := h
    calc w = g * (g⁻¹ * w * g) * g⁻¹ := by group
      _ = 1 := by rw [h1]; group
  -- `z'` has no fixed point
  have hz'f : ∀ q : O, z' • q ≠ q := by
    rintro ⟨q, h, rfl⟩ hq
    have h1 : (z' : G) • (h : G) • P = (h : G) • P := congrArg Subtype.val hq
    have h2 : ((h : G)⁻¹ * z' * h) • P = P := by
      rw [mul_smul, mul_smul, h1, inv_smul_smul]
    have h3 : ((h : G)⁻¹ * z' * h) ^ 3 = 1 := by
      have h4 : ((z' : G)) ^ 3 = 1 := congrArg Subtype.val hz'3
      calc ((h : G)⁻¹ * z' * h) ^ 3 = (h : G)⁻¹ * (z' : G) ^ 3 * h := by
            simp only [pow_succ, pow_zero, one_mul]; group
        _ = 1 := by rw [h4]; group
    have h5 : ((h : G)⁻¹ * z' * h) ∈ C := by
      have h6 : (P : Subgroup G) ≤ centralizer {(h : G)⁻¹ * z' * h} := by
        apply le_centralizer_of_fix _ _ P (hS P) h2
        exact Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one h3) (by norm_num)
      have h7 : x ∈ (P : Subgroup G) := hP ▸ Subgroup.mem_zpowers x
      exact (memC _).mpr (Subgroup.mem_centralizer_singleton_iff.mp (h6 h7)).symm
    obtain ⟨j, hj⟩ := three_unique _ h5 h3
    have hj' : z ^ j = (h : G)⁻¹ * z' * h := hj
    have h8 : (z' : G) = z ^ j := by
      calc (z' : G) = h * ((h : G)⁻¹ * z' * h) * (h : G)⁻¹ := by group
        _ = h * z ^ j * (h : G)⁻¹ := by rw [hj']
        _ = z ^ j := by rw [((hzc h h.2).zpow_right j).eq]; group
    have h9 : g⁻¹ * z * g = z ^ j := h8
    apply hgH
    have h10 : g⁻¹ ∈ H := by
      apply mem_norm
      rintro _ ⟨i, rfl⟩
      change g⁻¹ * z ^ i * g⁻¹⁻¹ ∈ _
      rw [← conj_zpow, inv_inv, h9, ← zpow_mul]; exact ⟨j * i, rfl⟩
    exact (inv_mem_iff.mp h10)
  -- `w'` has no fixed point
  have hOf := Fintype.ofFinite O
  have hO' : Fintype.card O = 6 := by rw [← Nat.card_eq_fintype_card]; exact hO
  have hw'f : ∀ q : O, w' • q ≠ q := by
    intro q hq
    have hc1 : ∀ r : O, w' • r = r → w' • z' • r = z' • r := by
      intro r hr; rw [← mul_smul, cwz'.eq, mul_smul, hr]
    have hall : ∀ r : O, w' • r = r := by
      by_contra! h
      obtain ⟨r, hr⟩ := h
      -- the two orbits of `z'` cover the six points
      have hzz : ∀ s : O, z' • z' • z' • s = s := by
        intro s; rw [← mul_smul, ← mul_smul, ← pow_two, ← pow_succ, hz'3, one_smul]
      have hz2 : ∀ s : O, z' • z' • s ≠ s := by
        intro s h1
        apply hz'f s
        have h2 := hzz s
        rw [h1] at h2; exact h2
      have hr1 : w' • z' • r ≠ z' • r := by
        intro h1
        apply hr
        have := hc1 _ (hc1 _ h1)
        rwa [hzz] at this
      have hr2 : w' • z' • z' • r ≠ z' • z' • r := by
        intro h1
        apply hr
        have := hc1 _ h1
        rwa [hzz] at this
      have hq1 := hc1 _ hq
      have hq2 := hc1 _ hq1
      have hne : ∀ s t : O, w' • s = s → w' • t ≠ t → s ≠ t := by
        rintro s t h1 h2 rfl; exact h2 h1
      have hcard6 : ({q, z' • q, z' • z' • q, r, z' • r, z' • z' • r} : Finset O).card = 6 := by
        have e1 : ∀ s : O, s ≠ z' • s := fun s h => hz'f s h.symm
        have e2 : ∀ s : O, s ≠ z' • z' • s := fun s h => hz2 s h.symm
        have e3 : ∀ s : O, z' • s ≠ z' • z' • s := fun s h => hz'f _ h.symm
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using e3 r
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨e1 r, e2 r⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne _ _ hq2 hr, hne _ _ hq2 hr1, hne _ _ hq2 hr2⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨e3 q, hne _ _ hq1 hr, hne _ _ hq1 hr1, hne _ _ hq1 hr2⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨e1 q, e2 q, hne _ _ hq hr, hne _ _ hq hr1, hne _ _ hq hr2⟩
      have huniv := Finset.eq_univ_of_card _ (hcard6.trans hO'.symm)
      have hmem : w' • r ∈ ({q, z' • q, z' • z' • q, r, z' • r, z' • z' • r} : Finset O) := by
        rw [huniv]; exact Finset.mem_univ _
      have hww : w' • w' • r = r := by rw [← mul_smul, hw'2, one_smul]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h1 | h1 | h1 | h1 | h1
      · rw [h1, hq] at hww; exact hne _ _ hq hr hww
      · rw [h1, hq1] at hww; exact hne _ _ hq1 hr hww
      · rw [h1, hq2] at hww; exact hne _ _ hq2 hr hww
      · exact hr h1
      · rw [h1, ← mul_smul, cwz'.eq, mul_smul, h1] at hww
        exact hz2 r hww
      · rw [h1, ← mul_smul, cwz'.eq, mul_smul, ← mul_smul w' z', cwz'.eq, mul_smul, h1, hzz] at hww
        exact hz'f r hww
    have h1 := kerC w' ((memker w').mpr hall)
    exact hw'ne (inv_unique _ h1 (congrArg Subtype.val hw'2) hw'1)
  -- the sign of the action on six points
  let f : H →* ℤˣ := Equiv.Perm.sign.comp (MulAction.toPermHom H O)
  have hfw : f w' ≠ 1 := by
    intro h
    have h1 : orderOf (MulAction.toPermHom H O w') = 2 := by
      apply orderOf_eq_prime
      · rw [← map_pow, pow_two, hw'2, map_one]
      · intro h2
        exact hw'f o (by have := DFunLike.congr_fun h2 o; exact this)
    have h2 := four_dvd _ h1 h
    have h3 : (MulAction.toPermHom H O w').support = Finset.univ := by
      ext q
      simp only [Equiv.Perm.mem_support, Finset.mem_univ, iff_true]
      exact hw'f q
    rw [h3, Finset.card_univ, hO'] at h2
    omega
  apply no2 f.ker
  · intro u hu
    have hsq : ∀ v : H, ∀ n : ℕ, Odd n → v ^ n = 1 → f v = 1 := by
      intro v n hn hv
      have h1 : f v ^ n = 1 := by rw [← map_pow, hv, map_one]
      rcases Int.units_eq_one_or (f v) with h2 | h2
      · exact h2
      · rw [h2, hn.neg_one_pow] at h1; exact absurd h1 (by decide)
    have hf1 : f ⟨x * z, mul_mem hxH hzH⟩ = 1 :=
      hsq _ 15 (by decide) (Subtype.ext hxz15)
    have hf2 : f ⟨w, hwH⟩ = 1 := by
      have h1 : (⟨w, hwH⟩ : H) ∈ ker := (memker _).mpr
        (trivO ⟨w, hwH⟩ hwC ⟨2, by norm_num, by rw [pow_two]; exact hw2⟩)
      change Equiv.Perm.sign (MulAction.toPermHom H O ⟨w, hwH⟩) = 1
      rw [MonoidHom.mem_ker.mp h1, map_one]
    rw [MonoidHom.mem_ker]
    obtain ⟨j, h | h⟩ := descC u hu
    · have : u = (⟨x * z, mul_mem hxH hzH⟩ : H) ^ j := Subtype.ext h
      rw [this, map_zpow, hf1, one_zpow]
    · have : u = (⟨x * z, mul_mem hxH hzH⟩ : H) ^ j * ⟨w, hwH⟩ := Subtype.ext h
      rw [this, map_mul, map_zpow, hf1, one_zpow, hf2, one_mul]
  · rw [Subgroup.index_ker]
    have h1 : f.range = ⊤ := by
      rw [MonoidHom.range_eq_top]
      intro u
      rcases Int.units_eq_one_or u with h | h
      · exact ⟨1, by rw [h, map_one]⟩
      · exact ⟨w', by rw [h]; exact (Int.units_eq_one_or _).resolve_left hfw⟩
    rw [h1, Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_units_int]

end Main

end OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1.H1 := by
  intro S _ _ _ hG x z w hx hz hw hxz hwx hc h360 hle hwz
  exact OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1_H1.case_one hG x z w hx hz hw hxz hwx hc h360 hle hwz
