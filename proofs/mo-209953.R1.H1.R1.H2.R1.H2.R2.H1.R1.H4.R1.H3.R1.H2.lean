import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Subgroup MulAction

namespace OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1_H2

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

/-- An element of the centralizer of `x` of order prime to 5 is moved into that centralizer by
every element of `H`. -/
theorem conj_cent (hG : Nat.card G = 20160) (x : G) (hx : orderOf x = 5) (H : Subgroup G)
    (hle : normalizer (zpowers x : Set G) ≤ H) (h360 : Nat.card H = 360)
    (hc : Nat.card (centralizer {x}) = 30) (u h : G) (hu : u ∈ centralizer {x})
    (n : ℕ) (hn5 : Nat.Coprime n 5) (hun : u ^ n = 1) (hh : h ∈ H) :
    h * u * h⁻¹ ∈ centralizer {x} := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨e0, he0, hn, hn8, hcard, hS, P, hP, hfix⟩ := setup hG x hx
  have hXN : Nat.card (Sylow 5 G) = (normalizer (zpowers x : Set G)).index := by
    have h : (P : Set G) = (zpowers x : Set G) := congrArg (fun K : Subgroup G => (K : Set G)) hP
    rw [P.card_eq_index_normalizer, h]
  have h336 : Nat.card (Sylow 5 G) = 336 := by
    rw [hc] at hcard; rcases he0 with rfl | rfl <;> omega
  let N : Subgroup G := normalizer (zpowers x : Set G)
  have hx5 : x ^ 5 = 1 := hx ▸ pow_orderOf_eq_one x
  have hxN : x ∈ N := Subgroup.le_normalizer (Subgroup.mem_zpowers x)
  have hxH : x ∈ H := hle hxN
  let C : Subgroup G := centralizer {x}
  have memC : ∀ u, u ∈ C ↔ u * x = x * u := fun u => Subgroup.mem_centralizer_singleton_iff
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
  have huH : u ∈ H := hle (Subgroup.centralizer_le_normalizer _ (by
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨j, rfl⟩
    exact ((show Commute u x from (memC u).mp hu).zpow_right j).eq.symm))
  have h1 : (⟨u, huH⟩ : H) ∈ ker := (memker _).mpr (trivO ⟨u, huH⟩ hu ⟨n, hn5, hun⟩)
  exact kerC _ ((inferInstance : ker.Normal).conj_mem _ h1 ⟨h, hh⟩)

omit [IsSimpleGroup G] in
/-- Two independent commuting elements of prime order `p` give a subgroup of order `p ^ 2`. -/
theorem sq_dvd {p : ℕ} (hp : p.Prime) (a b : G) (ha : orderOf a = p) (hb : orderOf b = p)
    (hab : Commute a b) (hn : a ∉ zpowers b) (A : Subgroup G) (haA : a ∈ A) (hbA : b ∈ A) :
    p * p ∣ Nat.card A := by
  have hcomm : ∀ (m : zpowers a) (n : zpowers b), Commute ((zpowers a).subtype m)
      ((zpowers b).subtype n) := by
    rintro ⟨_, i, rfl⟩ ⟨_, j, rfl⟩
    exact hab.zpow_zpow i j
  let f : zpowers a × zpowers b →* G := MonoidHom.noncommCoprod _ _ hcomm
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨m, n⟩ h
    have h1 : (m : G) * n = 1 := h
    have h2 : (m : G) = (n : G)⁻¹ := eq_inv_of_mul_eq_one_left h1
    have hm : (m : G) = 1 := by
      by_contra hne
      have : Fact p.Prime := ⟨hp⟩
      have h3 : Nat.card (zpowers a) = p := by rw [Nat.card_zpowers, ha]
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_prime_card h3
        (g := m) (g' := ⟨a, Subgroup.mem_zpowers a⟩) (fun h => hne (congrArg Subtype.val h)))
      apply hn
      have h4 : (m : G) ^ k = a := congrArg Subtype.val hk
      rw [← h4, h2]
      exact Subgroup.zpow_mem _ (inv_mem n.2) k
    have hn1 : (n : G) = 1 := by rw [hm, one_mul] at h1; exact h1
    exact Prod.ext (Subtype.ext hm) (Subtype.ext hn1)
  have hfA : ∀ q, f q ∈ A := by
    rintro ⟨m, n⟩
    exact mul_mem ((Subgroup.zpowers_le.mpr haA) m.2) ((Subgroup.zpowers_le.mpr hbA) n.2)
  have h1 := Subgroup.card_dvd_of_injective (f.codRestrict A hfA)
    (fun a b h => hf (congrArg Subtype.val h))
  rwa [Nat.card_prod, Nat.card_zpowers, Nat.card_zpowers, ha, hb] at h1

omit [Finite G] [IsSimpleGroup G] in
theorem cent_inf (A : Subgroup G) (a : G) (ha : a ∈ A) :
    Nat.card (centralizer {(⟨a, ha⟩ : A)}) = Nat.card (A ⊓ centralizer {a} : Subgroup G) := by
  apply Nat.card_congr
  exact
    { toFun := fun u => ⟨u.1.1, u.1.2, Subgroup.mem_centralizer_singleton_iff.mpr
        (congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp u.2))⟩
      invFun := fun u => ⟨⟨u.1, u.2.1⟩, Subgroup.mem_centralizer_singleton_iff.mpr
        (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp u.2.2))⟩
      left_inv := fun u => rfl
      right_inv := fun u => rfl }

/-- In a group of order 20 all elements of order 5 lie in one subgroup. -/
theorem five_twenty {A : Type*} [Group A] [Finite A] (hA : Nat.card A = 20) (a b : A)
    (ha : orderOf a = 5) (hb : orderOf b = 5) : b ∈ zpowers a := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h5 : ∀ Q : Sylow 5 A, Nat.card Q = 5 := by
    intro Q
    rw [Q.card_eq_multiplicity, hA, show (20 : ℕ) = 5 ^ 1 * 4 by norm_num,
      Nat.factorization_mul (by norm_num) (by norm_num), Nat.Prime.factorization_pow (by norm_num)]
    have : (4 : ℕ).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
    simp [this]
  have syl : ∀ c : A, orderOf c = 5 → ∃ Q : Sylow 5 A, (Q : Subgroup A) = zpowers c := by
    intro c hc
    have hp : IsPGroup 5 (zpowers c) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hc, pow_one])
    obtain ⟨Q, hQ⟩ := hp.exists_le_sylow
    exact ⟨Q, (Subgroup.eq_of_le_of_card_ge hQ (by
      rw [Nat.card_zpowers, hc]; exact (h5 Q).le)).symm⟩
  obtain ⟨P, hP⟩ := syl a ha
  obtain ⟨Q, hQ⟩ := syl b hb
  have h1 : Nat.card (Sylow 5 A) = 1 := by
    have h2 : Nat.card (Sylow 5 A) % 5 = 1 := card_sylow_modEq_one 5 A
    have h3 := P.card_dvd_index
    have h4 := (P : Subgroup A).card_mul_index
    rw [show Nat.card (P : Subgroup A) = 5 from h5 P, hA] at h4
    have h6 : (P : Subgroup A).index = 4 := by omega
    rw [h6] at h3
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  have h2 := (Nat.card_eq_one_iff_unique.mp h1).1.elim P Q
  rw [← hP, h2, hQ]; exact Subgroup.mem_zpowers b

theorem comm3 (z u : G) (hz : orderOf z = 3) (hu : u ^ 3 = 1)
    (h : u ∈ normalizer (zpowers z : Set G)) : Commute u z := by
  rcases fix_or_inv z u hz ((Subgroup.mem_normalizer_iff.mp h z).mp
    (Subgroup.mem_zpowers z)) with h1 | h1
  · exact h1
  · exfalso
    have h2 : u * z⁻¹ * u⁻¹ = z := by
      have : u * z⁻¹ * u⁻¹ = (u * z * u⁻¹)⁻¹ := by group
      rw [this, h1, inv_inv]
    have h3 : z = z⁻¹ := by
      calc z = u ^ 3 * z * (u ^ 3)⁻¹ := by rw [hu]; group
        _ = u * (u * (u * z * u⁻¹) * u⁻¹) * u⁻¹ := by
            simp only [pow_succ, pow_zero, one_mul]; group
        _ = z⁻¹ := by rw [h1, h2, h1]
    have h4 : z ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [h3]; exact mul_inv_cancel z
    have := orderOf_dvd_of_pow_eq_one h4
    rw [hz] at this; omega

theorem mem_of_sq {p : ℕ} (hp : p.Prime) (a b : G) (ha : a ^ p = 1) (hb : orderOf b = p)
    (hab : Commute a b) (A : Subgroup G) (haA : a ∈ A) (hbA : b ∈ A)
    (hd : ¬ p * p ∣ Nat.card A) : a ∈ zpowers b := by
  by_contra hn
  have h1 : a ≠ 1 := by rintro rfl; exact hn (one_mem _)
  have : Fact p.Prime := ⟨hp⟩
  exact hd (sq_dvd hp a b (orderOf_eq_prime ha h1) hb hab hn A haA hbA)

def Tri (x z w : G) : Prop := orderOf x = 5 ∧ orderOf z = 3 ∧ orderOf w = 2 ∧ Commute x z ∧
  Commute w x ∧ w * z * w⁻¹ = z⁻¹

theorem ord_conj (g u : G) : orderOf (g * u * g⁻¹) = orderOf u :=
  orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective u

theorem com_conj (g u v : G) (h : Commute u v) : Commute (g * u * g⁻¹) (g * v * g⁻¹) :=
  h.map (MulAut.conj g)

theorem tri_conj (x z w g : G) (h : Tri x z w) :
    Tri (g * x * g⁻¹) (g * z * g⁻¹) (g * w * g⁻¹) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨by rw [ord_conj, h1], by rw [ord_conj, h2], by rw [ord_conj, h3], com_conj _ _ _ h4,
    com_conj _ _ _ h5, ?_⟩
  calc g * w * g⁻¹ * (g * z * g⁻¹) * (g * w * g⁻¹)⁻¹ = g * (w * z * w⁻¹) * g⁻¹ := by group
    _ = (g * z * g⁻¹)⁻¹ := by rw [h6]; group

theorem norm_of_comm (c z : G) (h : Commute c z) : c ∈ normalizer (zpowers z : Set G) :=
  Subgroup.centralizer_le_normalizer _ (by
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨j, rfl⟩
    exact (h.zpow_right j).eq.symm)

theorem five_norm (hG : Nat.card G = 20160)
    (h30 : ∀ x : G, orderOf x = 5 → Nat.card (centralizer {x}) = 30) (x z : G)
    (hx : orderOf x = 5) (hz : orderOf z = 3) (hxz : Commute x z) :
    normalizer (zpowers x : Set G) ≤ normalizer (zpowers z : Set G) ∧
      Nat.card (normalizer (zpowers z : Set G)) = 360 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  obtain ⟨e0, he0, hn, hn8, hcard, hS, P, hP, hfix⟩ := setup hG x hx
  have hXN : Nat.card (Sylow 5 G) = (normalizer (zpowers x : Set G)).index := by
    have h : (P : Set G) = (zpowers x : Set G) := congrArg (fun K : Subgroup G => (K : Set G)) hP
    rw [P.card_eq_index_normalizer, h]
  have h336 : Nat.card (Sylow 5 G) = 336 := by
    rw [h30 x hx] at hcard; rcases he0 with rfl | rfl <;> omega
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := centralizer {x}) 2
    (by rw [h30 x hx]; norm_num)
  exact thirty hG hS x z w hx hz (by rw [Subgroup.orderOf_coe]; exact hw) hxz
    (Subgroup.mem_centralizer_singleton_iff.mp w.2) (h30 x hx) h336 hXN

theorem comm5 (hG : Nat.card G = 20160)
    (h30 : ∀ x : G, orderOf x = 5 → Nat.card (centralizer {x}) = 30) (x z s : G)
    (hx : orderOf x = 5) (hz : orderOf z = 3) (hs : s ^ 3 = 1) (hxz : Commute x z)
    (hxs : Commute x s) : s ∈ zpowers z := by
  have h1 := (five_norm hG h30 x z hx hz hxz).1 (norm_of_comm s x hxs.symm)
  exact mem_of_sq (by norm_num) s z hs hz (comm3 z s hz hs h1) (centralizer {x})
    (Subgroup.mem_centralizer_singleton_iff.mpr hxs.symm.eq)
    (Subgroup.mem_centralizer_singleton_iff.mpr hxz.symm.eq) (by rw [h30 x hx]; norm_num)

theorem decomp (hG : Nat.card G = 20160)
    (h30 : ∀ x : G, orderOf x = 5 → Nat.card (centralizer {x}) = 30) (x z w c : G)
    (h : Tri x z w) (hc : Commute c z) : ∃ i : ℕ, Commute (z ^ i * c) w := by
  obtain ⟨hx, hz, hw, hxz, hwx, hwz⟩ := h
  have hz3 : z ^ 3 = 1 := hz ▸ pow_orderOf_eq_one z
  have hw2 : w ^ 2 = 1 := hw ▸ pow_orderOf_eq_one w
  have hww : w * w = 1 := by rw [← pow_two]; exact hw2
  obtain ⟨hle, h360⟩ := five_norm hG h30 x z hx hz hxz
  have ht := conj_cent hG x hx _ hle h360 (h30 x hx) w c
    (Subgroup.mem_centralizer_singleton_iff.mpr hwx.eq) 2 (by norm_num) hw2 (norm_of_comm c z hc)
  obtain ⟨t, htd⟩ : ∃ t, t = c * w * c⁻¹ := ⟨_, rfl⟩
  rw [← htd] at ht
  have htt : t * t = 1 := by
    rw [htd]; calc c * w * c⁻¹ * (c * w * c⁻¹) = c * (w * w) * c⁻¹ := by group
      _ = 1 := by rw [hww]; group
  have htx : Commute t x := Subgroup.mem_centralizer_singleton_iff.mp ht
  have hsw : SemiconjBy w z z⁻¹ := by
    change w * z = z⁻¹ * w
    rw [← hwz]; group
  have hst : SemiconjBy t z z⁻¹ := by
    rw [htd]
    exact (SemiconjBy.mul_left (show SemiconjBy c z⁻¹ z⁻¹ from hc.inv_right) hsw).mul_left
      (show SemiconjBy c⁻¹ z z from hc.inv_left)
  obtain ⟨q, hqd⟩ : ∃ q, q = t * w := ⟨_, rfl⟩
  have hqz : Commute q z := by
    have h1 : SemiconjBy t z⁻¹ z := by have := hst.inv_right; rwa [inv_inv] at this
    rw [hqd]; exact h1.mul_left hsw
  have hqx : Commute q x := by rw [hqd]; exact htx.mul_left hwx
  have hwq : w * q * w⁻¹ = q⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [hqd]
    calc t * w * (w * (t * w) * w⁻¹) = t * (w * w) * t := by group
      _ = 1 := by rw [hww, mul_one, htt]
  have hwqn : ∀ n : ℕ, w * q ^ n * w⁻¹ = (q ^ n)⁻¹ := by
    intro n; rw [← conj_pow, hwq, inv_pow]
  have hqC : ∀ n : ℕ, q ^ n ∈ centralizer {x} := fun n =>
    Subgroup.mem_centralizer_singleton_iff.mpr (hqx.pow_left n).eq
  have hq30 : q ^ 30 = 1 := by
    have h1 : (⟨q, by simpa using hqC 1⟩ : centralizer {x}) ^ 30 = 1 := by
      rw [← h30 x hx]; exact pow_card_eq_one'
    exact congrArg Subtype.val h1
  have hq15 : q ^ 15 = 1 := by
    have h1 : (q ^ 15) ^ 2 = 1 := by rw [← pow_mul]; exact hq30
    have h2 : Commute (q ^ 15) w := by
      have h3 := hwqn 15
      have h4 : (q ^ 15)⁻¹ = q ^ 15 := by
        rw [inv_eq_iff_mul_eq_one, ← pow_two]; exact h1
      rw [h4] at h3
      exact (mul_inv_eq_iff_eq_mul.mp h3).symm
    have h5 := mem_of_sq (by norm_num) (q ^ 15) w h1 hw h2 (centralizer {x}) (hqC 15)
      (Subgroup.mem_centralizer_singleton_iff.mpr hwx.eq) (by rw [h30 x hx]; norm_num)
    obtain ⟨j, hj⟩ := (mem_powers_iff_mem_zpowers).mpr h5
    have hj' : w ^ j = q ^ 15 := hj
    rcases Nat.even_or_odd' j with ⟨k, hk | hk⟩
    · rw [← hj', hk, pow_mul, hw2, one_pow]
    · exfalso
      have h6 : w = q ^ 15 := by rw [← hj', hk, pow_add, pow_mul, hw2, one_pow, one_mul, pow_one]
      have h7 : Commute w z := by rw [h6]; exact hqz.pow_left 15
      have h8 : z = z⁻¹ := by
        rw [← hwz, h7.eq]; group
      have h9 : z ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [h8]; exact mul_inv_cancel z
      have := orderOf_dvd_of_pow_eq_one h9
      rw [hz] at this; omega
  have hq3 : q ^ 3 = 1 := by
    have h1 := mem_of_sq (by norm_num) (q ^ 6) x (by rw [← pow_mul]; exact hq30) hx
      (hqx.pow_left 6) (centralizer {x}) (hqC 6) (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
      (by rw [h30 x hx]; norm_num)
    obtain ⟨j, hj⟩ := h1
    have hj' : x ^ j = q ^ 6 := hj
    have h2 : Commute w (q ^ 6) := by rw [← hj']; exact hwx.zpow_right j
    have h3 := hwqn 6
    rw [h2.eq, mul_inv_cancel_right] at h3
    have h4 : q ^ 12 = 1 := by
      have : q ^ 12 = q ^ 6 * q ^ 6 := by rw [← pow_add]
      rw [this]; nth_rewrite 2 [h3]; exact mul_inv_cancel _
    have h5 : q ^ 15 = q ^ 12 * q ^ 3 := by rw [← pow_add]
    rw [hq15, h4, one_mul] at h5; exact h5.symm
  obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers).mpr
    (comm5 hG h30 x z q hx hz hq3 hxz hqx.symm)
  have hi' : z ^ i = q := hi
  refine ⟨i, ?_⟩
  have ha : c * w = t * c := by rw [htd]; group
  have hb : t = z ^ i * w := by rw [hi', hqd, mul_assoc, hww, mul_one]
  have hcc : w * z ^ i = (z ^ i)⁻¹ * w := by
    have := (hsw.pow_right i).eq; rwa [inv_pow] at this
  have hd : z ^ i * z ^ i = (z ^ i)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, ← pow_add, show i + i + i = 3 * i by ring, pow_mul, hz3, one_pow]
  calc z ^ i * c * w = z ^ i * (c * w) := mul_assoc _ _ _
    _ = (z ^ i * z ^ i) * w * c := by rw [ha, hb]; simp only [mul_assoc]
    _ = w * z ^ i * c := by rw [hd, hcc]
    _ = w * (z ^ i * c) := mul_assoc _ _ _

noncomputable def cz (z : G) (q : G ⧸ normalizer (zpowers z : Set G)) : G :=
  q.out * z * q.out⁻¹

theorem fix_mem (H : Subgroup G) (u : G) (p : G ⧸ H) : u • p = p ↔ p.out⁻¹ * u * p.out ∈ H := by
  constructor
  · intro h
    have h2 : u • ((p.out : G) : G ⧸ H) = ((p.out : G) : G ⧸ H) := by
      rw [QuotientGroup.out_eq']; exact h
    have h3 := H.inv_mem (QuotientGroup.eq.mp (show ((u * p.out : G) : G ⧸ H) = _ from h2))
    simpa [mul_assoc] using h3
  · intro h
    have h2 : ((u * p.out : G) : G ⧸ H) = ((p.out : G) : G ⧸ H) :=
      QuotientGroup.eq.mpr (by simpa [mul_assoc] using H.inv_mem h)
    have h3 : u • ((p.out : G) : G ⧸ H) = ((p.out : G) : G ⧸ H) := h2
    rwa [QuotientGroup.out_eq'] at h3

theorem fix_com (z : G) (hz : orderOf z = 3) (u : G) (hu : u ^ 3 = 1)
    (p : G ⧸ normalizer (zpowers z : Set G)) : u • p = p ↔ Commute u (cz z p) := by
  rw [fix_mem]
  constructor
  · intro h
    have h1 := comm3 z _ hz (by
      have := conj_pow (i := 3) (a := p.out⁻¹) (b := u)
      rw [inv_inv] at this; rw [this, hu]; group) h
    have h2 := com_conj p.out _ _ h1
    have h3 : p.out * (p.out⁻¹ * u * p.out) * p.out⁻¹ = u := by group
    rwa [h3] at h2
  · intro h
    apply norm_of_comm
    have h2 := com_conj p.out⁻¹ _ _ h
    have h3 : p.out⁻¹ * (cz z p) * p.out⁻¹⁻¹ = z := by unfold cz; group
    rw [h3, inv_inv] at h2; exact h2

theorem cz_eq (z : G) (p q : G ⧸ normalizer (zpowers z : Set G))
    (h : cz z p ∈ zpowers (cz z q)) : p = q := by
  obtain ⟨j, hj⟩ := h
  have hj' : (q.out * z * q.out⁻¹) ^ j = p.out * z * p.out⁻¹ := hj
  rw [conj_zpow] at hj'
  have h1 : q.out⁻¹ * p.out ∈ normalizer (zpowers z : Set G) := by
    apply mem_norm
    rintro _ ⟨k, rfl⟩
    have h2 : q.out⁻¹ * p.out * z * (q.out⁻¹ * p.out)⁻¹ = z ^ j := by
      calc _ = q.out⁻¹ * (p.out * z * p.out⁻¹) * q.out := by group
        _ = z ^ j := by rw [← hj']; group
    change q.out⁻¹ * p.out * z ^ k * (q.out⁻¹ * p.out)⁻¹ ∈ _
    rw [← conj_zpow, h2]
    exact Subgroup.zpow_mem _ (Subgroup.zpow_mem _ (Subgroup.mem_zpowers z) j) k
  have h3 := QuotientGroup.eq.mpr h1
  rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h3
  exact h3.symm

theorem cz_ord (z : G) (hz : orderOf z = 3) (q : G ⧸ normalizer (zpowers z : Set G)) :
    orderOf (cz z q) = 3 := (ord_conj _ _).trans hz

theorem cz_three (z : G) (hz : orderOf z = 3) (q : G ⧸ normalizer (zpowers z : Set G)) :
    cz z q ^ 3 = 1 := by
  have h := pow_orderOf_eq_one (cz z q)
  rwa [cz_ord z hz q] at h

theorem fixcard (y : G) {Y : Type*} [MulAction G Y] :
    Nat.card (fixedPoints (zpowers y) Y) = Nat.card {p : Y // y • p = p} := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  constructor
  · intro h; exact h ⟨y, Subgroup.mem_zpowers y⟩
  · rintro h ⟨_, k, rfl⟩
    exact Subgroup.zpow_mem (stabilizer G p) (show y ∈ stabilizer G p from h) k

theorem fifty_six (hG : Nat.card G = 20160)
    (h30 : ∀ x : G, orderOf x = 5 → Nat.card (centralizer {x}) = 30) (x z w : G)
    (h : Tri x z w) : Nat.card (G ⧸ normalizer (zpowers z : Set G)) = 56 := by
  have h1 := (normalizer (zpowers z : Set G)).card_mul_index
  rw [(five_norm hG h30 x z h.1 h.2.1 h.2.2.2.1).2, hG] at h1
  change (normalizer (zpowers z : Set G)).index = 56
  omega

theorem eleven (hG : Nat.card G = 20160)
    (h30 : ∀ x : G, orderOf x = 5 → Nat.card (centralizer {x}) = 30) (x z w : G)
    (h : Tri x z w) (q : G ⧸ normalizer (zpowers z : Set G)) :
    11 ≤ Nat.card {p : G ⧸ normalizer (zpowers z : Set G) // cz z q • p = p} := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hz := h.2.1
  have h56 := fifty_six hG h30 x z w h
  have hT := tri_conj x z w q.out h
  have hy := cz_ord z hz q
  obtain ⟨x', hxd⟩ : ∃ x', x' = q.out * x * q.out⁻¹ := ⟨_, rfl⟩
  have hx' : orderOf x' = 5 := by rw [hxd]; exact hT.1
  have hc : Commute (cz z q) x' := by rw [hxd]; exact hT.2.2.2.1.symm
  have h3 : IsPGroup 3 (zpowers (cz z q)) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hy, pow_one])
  have h4 : Nat.card (G ⧸ normalizer (zpowers z : Set G)) ≡
      Nat.card {p : G ⧸ normalizer (zpowers z : Set G) // cz z q • p = p} [MOD 3] := by
    rw [← fixcard]; exact h3.card_modEq_card_fixedPoints _
  rw [h56] at h4
  let actx : MulAction (zpowers x') {p : G ⧸ normalizer (zpowers z : Set G) // cz z q • p = p} :=
    { smul := fun g p => ⟨(g : G) • p.1, by
        have hcg : Commute (cz z q) (g : G) := by
          obtain ⟨_, k, rfl⟩ := g; exact hc.zpow_right k
        rw [smul_smul, hcg.eq, ← smul_smul, p.2]⟩
      one_smul := fun p => Subtype.ext (one_smul G p.1)
      mul_smul := fun a b p => Subtype.ext (mul_smul (a : G) (b : G) p.1) }
  have hpg : IsPGroup 5 (zpowers x') :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx', pow_one])
  have h6 := hpg.card_modEq_card_fixedPoints
    {p : G ⧸ normalizer (zpowers z : Set G) // cz z q • p = p}
  have hzq : cz z q • q = q := (fix_com z hz _ (cz_three z hz q) q).mpr (Commute.refl _)
  have hxq : x' • q = q := by
    rw [fix_mem, hxd]
    have h7 : q.out⁻¹ * (q.out * x * q.out⁻¹) * q.out = x := by group
    rw [h7]; exact norm_of_comm x z h.2.2.2.1
  have huniq : ∀ p, x' • p = p → p = q := by
    intro p hp
    have h7 := (fix_mem _ x' p).mp hp
    have h8 : Commute (p.out⁻¹ * x' * p.out) z := by
      have h9 : (p.out⁻¹ * x' * p.out) ^ 5 = 1 := by
        have := conj_pow (i := 5) (a := p.out⁻¹) (b := x')
        rw [inv_inv] at this
        rw [this, ← hx', pow_orderOf_eq_one]; group
      rcases fix_or_inv z _ hz ((Subgroup.mem_normalizer_iff.mp h7 z).mp
        (Subgroup.mem_zpowers z)) with h1 | h1
      · exact h1
      · obtain ⟨u, hu⟩ : ∃ u, u = p.out⁻¹ * x' * p.out := ⟨_, rfl⟩
        rw [← hu] at h1 h9 ⊢
        have h2 : SemiconjBy u z z⁻¹ := by change u * z = z⁻¹ * u; rw [← h1]; group
        have h2' : SemiconjBy u z⁻¹ z := by have := h2.inv_right; rwa [inv_inv] at this
        have h5 : Commute (u * u) z := h2'.mul_left h2
        have h6 : u = (u * u) ^ 3 := by
          calc u = u ^ 5 * u := by rw [h9, one_mul]
            _ = (u * u) ^ 3 := by rw [← pow_two, ← pow_mul, ← pow_succ]
        rw [h6]; exact h5.pow_left 3
    have h9 := com_conj p.out _ _ h8
    have h10 : p.out * (p.out⁻¹ * x' * p.out) * p.out⁻¹ = x' := by group
    rw [h10] at h9
    exact cz_eq z p q (comm5 hG h30 x' (cz z q) (cz z p) hx' hy (cz_three z hz p) hc.symm h9)
  have h7 : Nat.card (fixedPoints (zpowers x')
      {p : G ⧸ normalizer (zpowers z : Set G) // cz z q • p = p}) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨⟨⟨q, hzq⟩, ?_⟩⟩⟩
    · apply Subtype.ext; apply Subtype.ext
      have ha := congrArg Subtype.val (a.2 ⟨x', Subgroup.mem_zpowers x'⟩)
      have hb := congrArg Subtype.val (b.2 ⟨x', Subgroup.mem_zpowers x'⟩)
      exact (huniq _ ha).trans (huniq _ hb).symm
    · rintro ⟨_, k, rfl⟩
      exact Subtype.ext (Subgroup.zpow_mem (stabilizer G q) hxq k)
  rw [h7] at h6
  unfold Nat.ModEq at h4 h6
  omega

theorem pcard (hG : Nat.card G = 20160) (Q : Subgroup G) (hQ : IsPGroup 3 Q) :
    Nat.card Q ∣ 9 := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hQ
  have h1 : 3 ^ n ∣ 20160 := by rw [← hn, ← hG]; exact Q.card_subgroup_dvd_card
  have h2 : n ≤ 2 := by
    by_contra! h
    have := (Nat.pow_dvd_pow 3 (show 3 ≤ n from h)).trans h1
    norm_num at this
  rw [hn]; exact Nat.pow_dvd_pow 3 h2

/-- Three different conjugates of `⟨z⟩` do not commute pairwise. -/
theorem no_tri (hG : Nat.card G = 20160)
    (h30 : ∀ x : G, orderOf x = 5 → Nat.card (centralizer {x}) = 30) (x z w : G)
    (h : Tri x z w) (q1 q2 q3 : G ⧸ normalizer (zpowers z : Set G)) (h12 : q1 ≠ q2)
    (h13 : q1 ≠ q3) (h23 : q2 ≠ q3) (c12 : Commute (cz z q1) (cz z q2))
    (c13 : Commute (cz z q1) (cz z q3)) (c23 : Commute (cz z q2) (cz z q3)) : False := by
  classical
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hz := h.2.1
  have h56 := fifty_six hG h30 x z w h
  have hp : ∀ q, IsPGroup 3 (zpowers (cz z q)) := fun q =>
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, cz_ord z hz q, pow_one])
  let R : Subgroup G := zpowers (cz z q1) ⊔ zpowers (cz z q2)
  have hR : IsPGroup 3 R := IsPGroup.to_sup_of_normal_left' (hp q1) (hp q2)
    (by rw [Subgroup.zpowers_le]; exact norm_of_comm _ _ c12.symm)
  have m1 : cz z q1 ∈ R := (le_sup_left : _ ≤ R) (Subgroup.mem_zpowers _)
  have m2 : cz z q2 ∈ R := (le_sup_right : _ ≤ R) (Subgroup.mem_zpowers _)
  have hR9 : Nat.card R = 9 := Nat.dvd_antisymm (pcard hG R hR)
    (sq_dvd (by norm_num) _ _ (cz_ord z hz q1) (cz_ord z hz q2) c12
      (fun h => h12 (cz_eq z _ _ h)) R m1 m2)
  have hfixR : ∀ p, (∀ r : R, r • p = p) ↔ Commute (cz z q1) (cz z p) ∧ Commute (cz z q2) (cz z p) := by
    intro p
    rw [← fix_com z hz _ (cz_three z hz q1), ← fix_com z hz _ (cz_three z hz q2)]
    constructor
    · intro h; exact ⟨h ⟨_, m1⟩, h ⟨_, m2⟩⟩
    · rintro ⟨h1, h2⟩ r
      have h3 : R ≤ stabilizer G p := by
        apply sup_le <;> rw [Subgroup.zpowers_le]
        · exact h1
        · exact h2
      exact h3 r.2
  let F := fixedPoints R (G ⧸ normalizer (zpowers z : Set G))
  have hmod : Nat.card (G ⧸ normalizer (zpowers z : Set G)) ≡ Nat.card F [MOD 3] :=
    hR.card_modEq_card_fixedPoints _
  have hlow : 3 ≤ Nat.card F := by
    let f : Fin 3 → F := ![⟨q1, (hfixR q1).mpr ⟨Commute.refl _, c12.symm⟩⟩,
      ⟨q2, (hfixR q2).mpr ⟨c12, Commute.refl _⟩⟩, ⟨q3, (hfixR q3).mpr ⟨c13, c23⟩⟩]
    have hf : Function.Injective f := by
      intro i j hij
      have := congrArg Subtype.val hij
      fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [f] at this; tauto)
    have := Nat.card_le_card_of_injective f hf
    simpa using this
  have hin : ∀ p : F, cz z p.1 ∈ R := by
    intro p
    obtain ⟨h1, h2⟩ := (hfixR p.1).mp p.2
    have h3 : R ≤ centralizer {cz z p.1} := by
      apply sup_le <;> rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_singleton_iff]
      · exact h1
      · exact h2
    have h4 : IsPGroup 3 (R ⊔ zpowers (cz z p.1) : Subgroup G) :=
      IsPGroup.to_sup_of_normal_left' hR (hp p.1) (by
        rw [Subgroup.zpowers_le]
        apply mem_norm
        intro d hd
        have h5 : d * cz z p.1 = cz z p.1 * d := Subgroup.mem_centralizer_singleton_iff.mp (h3 hd)
        rw [← h5, mul_inv_cancel_right]; exact hd)
    have h5 := Subgroup.eq_of_le_of_card_ge (le_sup_left : R ≤ R ⊔ zpowers (cz z p.1)) (by
      rw [hR9]; exact Nat.le_of_dvd (by norm_num) (pcard hG _ h4))
    rw [h5]
    exact (le_sup_right : _ ≤ R ⊔ zpowers (cz z p.1)) (Subgroup.mem_zpowers _)
  have hne1 : ∀ p, cz z p ≠ 1 := fun p h => by
    have := cz_ord z hz p; rw [h, orderOf_one] at this; omega
  have hinv : ∀ p, cz z p ≠ (cz z p)⁻¹ := fun p h => by
    have h9 : cz z p ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [h]; exact mul_inv_cancel _
    have := orderOf_dvd_of_pow_eq_one h9
    rw [cz_ord z hz p] at this; omega
  let f : Option (F × Bool) → R := fun o => o.elim 1 (fun a =>
    if a.2 then ⟨cz z a.1.1, hin a.1⟩ else ⟨cz z a.1.1, hin a.1⟩⁻¹)
  have hf : Function.Injective f := by
    rintro (_ | ⟨p, b⟩) (_ | ⟨p', b'⟩) hij
    · rfl
    · exfalso
      have h1 := congrArg Subtype.val hij
      cases b' <;> simp [f] at h1 <;> exact hne1 _ (by first | exact h1 | exact h1.symm)
    · exfalso
      have h1 := congrArg Subtype.val hij
      cases b <;> simp [f] at h1 <;> exact hne1 _ (by first | exact h1 | exact h1.symm)
    · have h1 := congrArg Subtype.val hij
      have key : cz z p.1 ∈ zpowers (cz z p'.1) := by
        cases b <;> cases b' <;> simp [f] at h1
        · rw [h1]; exact Subgroup.mem_zpowers _
        · rw [← h1]; exact inv_mem_iff.mp (Subgroup.mem_zpowers _)
        · rw [h1]; exact inv_mem (Subgroup.mem_zpowers _)
        · rw [h1]; exact Subgroup.mem_zpowers _
      have h2 : p = p' := Subtype.ext (cz_eq z _ _ key)
      subst h2
      cases b <;> cases b' <;> simp [f] at h1
      · rfl
      · exact absurd h1.symm (hinv _)
      · exact absurd h1 (hinv _)
      · rfl
  have hup := Nat.card_le_card_of_injective f hf
  rw [Finite.card_option, Nat.card_prod, hR9, Nat.card_eq_fintype_card (α := Bool),
    Fintype.card_bool] at hup
  rw [h56] at hmod
  unfold Nat.ModEq at hmod
  omega

theorem cz_smul (z : G) (hz : orderOf z = 3) (g : G) (p : G ⧸ normalizer (zpowers z : Set G)) :
    cz z (g • p) = g * cz z p * g⁻¹ ∨ cz z (g • p) = (g * cz z p * g⁻¹)⁻¹ := by
  have h1 : ((g * p.out : G) : G ⧸ normalizer (zpowers z : Set G)) = (((g • p).out : G) : _) := by
    rw [QuotientGroup.out_eq']
    have : g • ((p.out : G) : G ⧸ normalizer (zpowers z : Set G)) = g • p := by
      rw [QuotientGroup.out_eq']
    exact this
  have h2 := QuotientGroup.eq.mp h1
  obtain ⟨b, hb⟩ : ∃ b, b = (g • p).out := ⟨_, rfl⟩
  have h4 : cz z (g • p) = (g * p.out) * (((g * p.out)⁻¹ * b) * z * ((g * p.out)⁻¹ * b)⁻¹) *
      (g * p.out)⁻¹ := by unfold cz; rw [← hb]; group
  rw [← hb] at h2
  rcases fix_or_inv z _ hz ((Subgroup.mem_normalizer_iff.mp h2 z).mp
    (Subgroup.mem_zpowers z)) with h3 | h3
  · left; rw [h4, mul_inv_eq_of_eq_mul h3]; unfold cz; group
  · right; rw [h4, h3]; unfold cz; group

/-- The involution attached to one conjugate commutes with every neighbour. -/
theorem inv_comm (hG : Nat.card G = 20160)
    (h30 : ∀ x : G, orderOf x = 5 → Nat.card (centralizer {x}) = 30) (x z w : G)
    (h : Tri x z w) (q p : G ⧸ normalizer (zpowers z : Set G)) (hqp : q ≠ p)
    (hc : Commute (cz z q) (cz z p)) : Commute (q.out * w * q.out⁻¹) (cz z p) := by
  have hz := h.2.1
  have hT := tri_conj x z w q.out h
  obtain ⟨v, hv⟩ : ∃ v, v = q.out * w * q.out⁻¹ := ⟨_, rfl⟩
  have hT' : Tri (q.out * x * q.out⁻¹) (cz z q) v := by rw [hv]; exact hT
  rw [← hv]
  obtain ⟨i, hi⟩ := decomp hG h30 _ _ _ (cz z p) hT' hc.symm
  have hvy := hT'.2.2.2.2.2
  obtain ⟨t, ht⟩ : ∃ t, t = v * cz z p * v⁻¹ := ⟨_, rfl⟩
  have hyi : v * (cz z q ^ i)⁻¹ * v⁻¹ = cz z q ^ i := by
    have h1 : v * (cz z q ^ i)⁻¹ * v⁻¹ = ((v * cz z q * v⁻¹) ^ i)⁻¹ := by
      rw [conj_pow]; group
    rw [h1, hvy, inv_pow, inv_inv]
  have ht2 : t = cz z q ^ i * (cz z q ^ i * cz z p) := by
    calc t = (v * (cz z q ^ i)⁻¹ * v⁻¹) * (v * (cz z q ^ i * cz z p) * v⁻¹) := by rw [ht]; group
      _ = _ := by rw [hyi, hi.symm.eq, mul_inv_cancel_right]
  have hci : Commute (cz z q ^ i) (cz z p) := hc.pow_left i
  have hts : Commute (cz z p) t := by
    rw [ht2]
    exact (hci.symm).mul_right ((hci.symm).mul_right (Commute.refl _))
  have hyt : Commute (cz z q) t := by
    rw [ht2]
    exact ((Commute.refl _).pow_right i).mul_right (((Commute.refl _).pow_right i).mul_right hc)
  have hs3 := cz_three z hz p
  by_contra hne
  rcases eq_or_ne p (v • p) with hp | hp
  · rcases cz_smul z hz v p with h1 | h1
    · rw [← hp, ← ht] at h1
      apply hne
      rw [ht] at h1
      exact (mul_inv_eq_iff_eq_mul.mp h1.symm)
    · rw [← hp, ← ht, ht2] at h1
      apply hqp
      have h2 : cz z q ^ i * cz z q ^ i = cz z p := by
        have h3 : cz z q ^ i * (cz z q ^ i * cz z p) = (cz z p)⁻¹ := by
          nth_rewrite 2 [h1]; rw [inv_inv]
        have h4 : cz z q ^ i * cz z q ^ i = (cz z p)⁻¹ * (cz z p)⁻¹ :=
          eq_mul_inv_of_mul_eq (by rw [mul_assoc]; exact h3)
        rw [h4]
        calc (cz z p)⁻¹ * (cz z p)⁻¹ = (cz z p ^ 3)⁻¹ * cz z p := by
              simp only [pow_succ, pow_zero, one_mul]; group
          _ = cz z p := by rw [hs3, inv_one, one_mul]
      have h5 : cz z p ∈ zpowers (cz z q) := by
        rw [← h2]
        exact mul_mem (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) i)
          (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) i)
      exact (cz_eq z _ _ h5).symm
  · rcases eq_or_ne q (v • p) with hq | hq
    · have h1 : t ∈ zpowers (cz z q) := by
        rcases cz_smul z hz v p with h2 | h2
        · rw [← hq, ← ht] at h2; rw [← h2]; exact Subgroup.mem_zpowers _
        · rw [← hq, ← ht] at h2
          have : t = (cz z q)⁻¹ := by rw [h2, inv_inv]
          rw [this]; exact inv_mem (Subgroup.mem_zpowers _)
      have hyz : cz z q ^ i ∈ zpowers (cz z q) := Subgroup.pow_mem _ (Subgroup.mem_zpowers _) i
      rw [ht2] at h1
      have h5 := (Subgroup.mul_mem_cancel_left _ hyz).mp ((Subgroup.mul_mem_cancel_left _ hyz).mp h1)
      exact hqp (cz_eq z _ _ h5).symm
    · have h1 : ∀ u, Commute u t → Commute u (cz z (v • p)) := by
        intro u hu
        rcases cz_smul z hz v p with h2 | h2
        · rw [h2, ← ht]; exact hu
        · rw [h2, ← ht]; exact hu.inv_right
      exact no_tri hG h30 x z w h q p (v • p) hqp hq hp hc (h1 _ hyt) (h1 _ hts)

/-- Two different neighbours of one conjugate have no second common neighbour. -/
theorem no_square (hG : Nat.card G = 20160)
    (h30 : ∀ x : G, orderOf x = 5 → Nat.card (centralizer {x}) = 30) (x z w : G)
    (h : Tri x z w) (a b b' s : G ⧸ normalizer (zpowers z : Set G)) (hab : a ≠ b) (hab' : a ≠ b')
    (hbb : b ≠ b') (hsa : s ≠ a) (hsb : s ≠ b) (hsb' : s ≠ b')
    (cab : Commute (cz z a) (cz z b)) (cab' : Commute (cz z a) (cz z b'))
    (csb : Commute (cz z s) (cz z b)) (csb' : Commute (cz z s) (cz z b')) : False := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hz := h.2.1
  have cas : ¬ Commute (cz z a) (cz z s) := fun hc =>
    no_tri hG h30 x z w h a b s hab hsa.symm hsb.symm cab hc csb.symm
  have cbb : ¬ Commute (cz z b') (cz z b) := fun hc =>
    no_tri hG h30 x z w h a b b' hab hab' hbb cab cab' hc.symm
  have hTa := tri_conj x z w a.out h
  have hTb := tri_conj x z w b.out h
  have ca := inv_comm hG h30 x z w h b a hab.symm cab.symm
  have cs := inv_comm hG h30 x z w h b s hsb.symm csb.symm
  obtain ⟨v, hv⟩ : ∃ v, v = b.out * w * b.out⁻¹ := ⟨_, rfl⟩
  have hTb' : Tri (b.out * x * b.out⁻¹) (cz z b) v := by rw [hv]; exact hTb
  rw [← hv] at ca cs
  let M : Subgroup G := centralizer {cz z a} ⊓ centralizer {cz z s}
  have memM : ∀ u, Commute u (cz z a) → Commute u (cz z s) → u ∈ M := fun u h1 h2 =>
    ⟨Subgroup.mem_centralizer_singleton_iff.mpr h1.eq,
      Subgroup.mem_centralizer_singleton_iff.mpr h2.eq⟩
  have Mc : ∀ u ∈ M, Commute u (cz z a) ∧ Commute u (cz z s) := fun u hu =>
    ⟨Subgroup.mem_centralizer_singleton_iff.mp hu.1, Subgroup.mem_centralizer_singleton_iff.mp hu.2⟩
  have hbM : cz z b ∈ M := memM _ cab.symm csb.symm
  have hbM' : cz z b' ∈ M := memM _ cab'.symm csb'.symm
  have hvM : v ∈ M := memM _ ca cs
  have h5 : ¬ 5 ∣ Nat.card M := by
    intro hd
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := M) 5 hd
    obtain ⟨h1, h2⟩ := Mc u u.2
    have h3 := comm5 hG h30 u (cz z a) (cz z s) (by rw [Subgroup.orderOf_coe]; exact hu)
      (cz_ord z hz a) (cz_three z hz s) h1 h2
    obtain ⟨k, hk⟩ := h3
    apply cas
    rw [← hk]; exact (Commute.refl _).zpow_right k
  have six : ∀ S : Subgroup G, cz z b ∈ S → v ∈ S → 6 ∣ Nat.card S := by
    intro S h1 h2
    have h3 : 3 ∣ Nat.card S := by
      rw [← cz_ord z hz b]; exact Subgroup.orderOf_dvd_natCard S h1
    have h4 : 2 ∣ Nat.card S := by
      rw [← hTb'.2.2.1]; exact Subgroup.orderOf_dvd_natCard S h2
    omega
  have h6 := six M hbM hvM
  let D : Subgroup G := centralizer {cz z a}
  have hxa := hTa.2.2.2.1
  have hD5 : 5 ∣ Nat.card D := by
    rw [← hTa.1]
    exact Subgroup.orderOf_dvd_natCard D (Subgroup.mem_centralizer_singleton_iff.mpr hxa.eq)
  have hDN : D ≤ normalizer (zpowers (cz z a) : Set G) := fun u hu =>
    norm_of_comm u _ (Subgroup.mem_centralizer_singleton_iff.mp hu)
  have h360 := (five_norm hG h30 _ (cz z a) hTa.1 (cz_ord z hz a) hxa).2
  have hD1 : Nat.card D ∣ 360 := h360 ▸ Subgroup.card_dvd_of_le hDN
  have hD2 : Nat.card D ≠ 360 := by
    intro hD
    have h1 := Subgroup.eq_of_le_of_card_ge hDN (by rw [h360, hD])
    have hi : a.out * w * a.out⁻¹ * cz z a * (a.out * w * a.out⁻¹)⁻¹ = (cz z a)⁻¹ := hTa.2.2.2.2.2
    have h2 : a.out * w * a.out⁻¹ ∈ normalizer (zpowers (cz z a) : Set G) := by
      apply mem_norm
      rintro _ ⟨k, rfl⟩
      change _ * cz z a ^ k * _ ∈ _
      rw [← conj_zpow, hi]
      exact Subgroup.zpow_mem _ (inv_mem (Subgroup.mem_zpowers _)) k
    rw [← h1] at h2
    have h3 : a.out * w * a.out⁻¹ * cz z a = cz z a * (a.out * w * a.out⁻¹) :=
      Subgroup.mem_centralizer_singleton_iff.mp h2
    rw [h3, mul_inv_cancel_right] at hi
    have h9 : cz z a ^ 2 = 1 := by rw [pow_two]; nth_rewrite 2 [hi]; exact mul_inv_cancel _
    have := orderOf_dvd_of_pow_eq_one h9
    rw [cz_ord z hz a] at this; omega
  have hMD : Nat.card M * 3 ∣ Nat.card D := by
    have hcomm : ∀ (m : M) (n : zpowers (cz z a)), Commute (M.subtype m)
        ((zpowers (cz z a)).subtype n) := by
      rintro ⟨m, hm⟩ ⟨_, j, rfl⟩
      exact (Mc m hm).1.zpow_right j
    let f : M × zpowers (cz z a) →* G := MonoidHom.noncommCoprod _ _ hcomm
    have hf : Function.Injective f := by
      rw [injective_iff_map_eq_one]
      rintro ⟨m, n⟩ h
      have h1 : (m : G) * n = 1 := h
      have h2 : (n : G) = (m : G)⁻¹ := eq_inv_of_mul_eq_one_right h1
      have hn : (n : G) = 1 := by
        by_contra hne
        have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
        have h3 : Nat.card (zpowers (cz z a)) = 3 := by rw [Nat.card_zpowers, cz_ord z hz a]
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_of_prime_card h3
          (g := n) (g' := ⟨cz z a, Subgroup.mem_zpowers _⟩) (fun h => hne (congrArg Subtype.val h)))
        have h4 : (n : G) ^ k = cz z a := congrArg Subtype.val hk
        apply cas
        rw [← h4, h2]
        exact ((Mc m m.2).2.inv_left).zpow_left k
      have hm : (m : G) = 1 := by rw [hn, mul_one] at h1; exact h1
      exact Prod.ext (Subtype.ext hm) (Subtype.ext hn)
    have hfA : ∀ q, f q ∈ D := by
      rintro ⟨m, n⟩
      exact mul_mem m.2.1 ((Subgroup.zpowers_le.mpr
        (Subgroup.mem_centralizer_singleton_iff.mpr rfl : cz z a ∈ D)) n.2)
    have h1 := Subgroup.card_dvd_of_injective (f.codRestrict D hfA)
      (fun a b h => hf (congrArg Subtype.val h))
    rwa [Nat.card_prod, Nat.card_zpowers, cz_ord z hz a] at h1
  have hM12 : Nat.card M = 6 ∨ Nat.card M = 12 := by
    obtain ⟨m, hm⟩ := h6
    obtain ⟨d, hd⟩ := hMD
    obtain ⟨e, he⟩ := hD1
    rw [hm] at h5 hd
    generalize Nat.card D = D' at *
    have h1 : m * (d * e) = 20 := by
      rw [hd] at he
      have : 6 * m * 3 * d * e = 18 * (m * (d * e)) := by ring
      omega
    have h2 : m ∣ 20 := ⟨_, h1.symm⟩
    have h3 : m ≤ 20 := Nat.le_of_dvd (by norm_num) h2
    rw [hm]
    interval_cases m <;> try omega
    exfalso
    have h4 : d ∣ 5 := ⟨e, by omega⟩
    rcases (Nat.dvd_prime (by norm_num)).mp h4 with h6 | h6 <;> subst h6 <;> omega
  let S : Subgroup G := normalizer (zpowers (cz z b) : Set G) ⊓ M
  have hvS : v ∈ S := ⟨by
    apply mem_norm
    rintro _ ⟨k, rfl⟩
    change v * cz z b ^ k * v⁻¹ ∈ _
    rw [← conj_zpow, hTb'.2.2.2.2.2]
    exact Subgroup.zpow_mem _ (inv_mem (Subgroup.mem_zpowers _)) k, hvM⟩
  have hS6 := six S ⟨Subgroup.le_normalizer (Subgroup.mem_zpowers _), hbM⟩ hvS
  have hSc : Nat.card (S.subgroupOf M) = Nat.card S :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : S ≤ M)).toEquiv
  have hidx := (S.subgroupOf M).card_mul_index
  rw [hSc] at hidx
  have hi12 : (S.subgroupOf M).index = 1 ∨ (S.subgroupOf M).index = 2 := by
    obtain ⟨m, hm⟩ := hS6
    rw [hm] at hidx
    generalize (S.subgroupOf M).index = i at *
    have h1 : 6 * m * i = 6 * (m * i) := by ring
    rw [h1] at hidx
    have h2 : i ∣ 2 := by
      rcases hM12 with h3 | h3 <;> rw [h3] at hidx
      · exact ⟨2 * m, by have : i * (2 * m) = 2 * (m * i) := by ring
                         omega⟩
      · exact ⟨m, by rw [mul_comm]; omega⟩
    exact (Nat.dvd_prime Nat.prime_two).mp h2
  have hfin : (⟨cz z b', hbM'⟩ : M) ∈ S.subgroupOf M := by
    rcases hi12 with h1 | h1
    · rw [Subgroup.index_eq_one.mp h1]; exact Subgroup.mem_top _
    · obtain ⟨u, hu⟩ : ∃ u : M, u = ⟨cz z b', hbM'⟩ := ⟨_, rfl⟩
      rw [← hu]
      have h2 := Subgroup.mul_self_mem_of_index_two h1 u
      have h3 : u ^ 3 = 1 := by rw [hu]; exact Subtype.ext (cz_three z hz b')
      have h4 : u = (u * u) * (u * u) := by
        calc u = u ^ 3 * u := by rw [h3, one_mul]
          _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [h4]; exact mul_mem h2 h2
  have h7 : cz z b' ∈ S := Subgroup.mem_subgroupOf.mp hfin
  exact cbb (comm3 _ _ (cz_ord z hz b) (cz_three z hz b') h7.1)

theorem case_two (hG : Nat.card G = 20160) (x z w : G) (hx : orderOf x = 5) (hz : orderOf z = 3)
    (hw : orderOf w = 2) (hxz : x * z = z * x) (hwx : w * x = x * w)
    (hc : Nat.card (centralizer {x}) = 30) (hwz : w * z * w⁻¹ = z⁻¹) : False := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h30 : ∀ x : G, orderOf x = 5 → Nat.card (centralizer {x}) = 30 := fun x' hx' =>
    (cent_card hG x x' hx hx').trans hc
  have h : Tri x z w := ⟨hx, hz, hw, hxz, hwx, hwz⟩
  have h56 := fifty_six hG h30 x z w h
  have hel := eleven hG h30 x z w h
  have hYf := Fintype.ofFinite (G ⧸ normalizer (zpowers z : Set G))
  let A : G ⧸ normalizer (zpowers z : Set G) → Finset (G ⧸ normalizer (zpowers z : Set G)) :=
    fun q => (Finset.univ.filter (fun p => cz z q • p = p)).erase q
  have hA : ∀ q, 10 ≤ (A q).card := by
    intro q
    have h1 := hel q
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    have h2 := Finset.pred_card_le_card_erase (s := Finset.univ.filter (fun p => cz z q • p = p))
      (a := q)
    change 10 ≤ ((Finset.univ.filter (fun p => cz z q • p = p)).erase q).card
    omega
  have memA : ∀ q p, p ∈ A q → p ≠ q ∧ Commute (cz z q) (cz z p) := by
    intro q p hp
    have h1 := Finset.mem_erase.mp hp
    exact ⟨h1.1, (fix_com z hz _ (cz_three z hz q) p).mp (Finset.mem_filter.mp h1.2).2⟩
  let a : G ⧸ normalizer (zpowers z : Set G) := ((1 : G) : _)
  have hdis : ∀ b ∈ A a, ∀ b' ∈ A a, b ≠ b' → Disjoint ((A b).erase a) ((A b').erase a) := by
    intro b hb b' hb' hbb
    rw [Finset.disjoint_left]
    intro s hs hs'
    obtain ⟨h1, h2⟩ := memA a b hb
    obtain ⟨h3, h4⟩ := memA a b' hb'
    have h5 := Finset.mem_erase.mp hs
    have h6 := Finset.mem_erase.mp hs'
    obtain ⟨h7, h8⟩ := memA b s h5.2
    obtain ⟨h9, h10⟩ := memA b' s h6.2
    exact no_square hG h30 x z w h a b b' s h1.symm h3.symm hbb h5.1 h7 h9 h2 h4 h8.symm h10.symm
  have hcard := Finset.card_biUnion hdis
  have hsum : (A a).card • 9 ≤ ∑ b ∈ A a, ((A b).erase a).card := by
    apply Finset.card_nsmul_le_sum
    intro b _
    have h1 := hA b
    have h2 := Finset.pred_card_le_card_erase (s := A b) (a := a)
    omega
  have hle : ((A a).biUnion fun b => (A b).erase a).card ≤ 56 := by
    rw [← h56, Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
  rw [smul_eq_mul] at hsum
  have h1 := hA a
  omega

end Main

end OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1.H2 := by
  intro S _ _ _ hG x z w hx hz hw hxz hwx hc h360 hle hwz
  exact OMA.P_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H4_R1_H3_R1_H2.case_two hG x z w hx hz hw hxz hwx hc hwz
