import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @leonardofz (PR #353528), original proof in the Green 5 reduction.
-- Adapted to the same Fitting subgroup implication in the MO 209953 reduction.
-- The import and theorem target changed. All underlying arguments are retained.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8120cba7b662e7f313d5a6466fb673872870c0aa/proofs/Green5.green_5.variants.kedlaya.R2.H2.R1.H2.R1.H2.R1.H1.lean

/-!
# Odd-Order Solvable Groups with Fitting p-Rank at Most 2

Proof of Green5.green_5.variants.kedlaya.R2.H2.R1.H2.R1.H2.R1.H1:
if G is a finite solvable group of odd order whose Fitting subgroup F has no
elementary abelian subgroup of order p^3 for any prime p, then commutator G <= F.
-/

-- Problem: Green5.green_5.variants.kedlaya.R2.H2.R1.H2.R1.H2.R1.H1
-- Credit: @leonardofz

open Subgroup
open scoped commutatorElement

namespace OMA.Green5R2H1

/- ### Part 0: Elementary group-theoretic and odd-order helpers -/

lemma odd_card_subgroup {G : Type*} [Group G] [Finite G] (hG : Odd (Nat.card G))
    (H : Subgroup G) : Odd (Nat.card H) :=
  hG.of_dvd_nat (Subgroup.card_subgroup_dvd_card H)

lemma odd_card_quotient {G : Type*} [Group G] [Finite G] (hG : Odd (Nat.card G))
    (N : Subgroup G) [N.Normal] : Odd (Nat.card (G ⧸ N)) := by
  have hmul : Nat.card (G ⧸ N) * Nat.card N = Nat.card G := by
    rw [mul_comm]
    exact Subgroup.card_mul_index N
  exact hG.of_dvd_nat ⟨Nat.card N, hmul.symm⟩

lemma odd_card_range {G H : Type*} [Group G] [Group H] [Finite G] (hG : Odd (Nat.card G))
    (f : G →* H) : Odd (Nat.card f.range) := by
  have heq : Nat.card (G ⧸ f.ker) = Nat.card f.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv
  rw [← heq]
  exact odd_card_quotient hG f.ker

lemma pow_natCard_eq_one {G : Type*} [Group G] [Finite G] (x : G) :
    x ^ Nat.card G = 1 := by
  have := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card]
  exact pow_card_eq_one

lemma hom_to_intUnits_eq_one_of_odd {G : Type*} [Group G] [Finite G]
    (hG : Odd (Nat.card G)) (f : G →* ℤˣ) (x : G) : f x = 1 := by
  have hpow : (f x) ^ Nat.card G = 1 := by
    rw [← map_pow, pow_natCard_eq_one, map_one]
  rcases Int.units_eq_one_or (f x) with h | h
  · exact h
  · rw [h] at hpow
    rcases hG with ⟨k, hk⟩
    rw [hk] at hpow
    have : (-1 : ℤˣ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [this] at hpow
    exact absurd hpow (by decide)

lemma normal_map_subtype_of_char {G : Type*} [Group G] {N : Subgroup G} [hN : N.Normal]
    {A : Subgroup N} [hA : A.Characteristic] : (A.map N.subtype).Normal := by
  constructor
  rintro _ ⟨a, ha, rfl⟩ g
  let e : MulAut N :=
    { toFun := fun x => ⟨g * x.1 * g⁻¹, hN.conj_mem x.1 x.2 g⟩
      invFun := fun x => ⟨g⁻¹ * x.1 * g, by simpa using hN.conj_mem x.1 x.2 g⁻¹⟩
      left_inv := fun x => by ext; change g⁻¹ * (g * x.1 * g⁻¹) * g = x.1; group
      right_inv := fun x => by ext; change g * (g⁻¹ * x.1 * g) * g⁻¹ = x.1; group
      map_mul' := fun x y => by
        ext; change g * (x.1 * y.1) * g⁻¹ = (g * x.1 * g⁻¹) * (g * y.1 * g⁻¹); group }
  have he : e a ∈ A := by
    have h := (Subgroup.characteristic_iff_comap_eq.mp hA) e⁻¹
    have hmem : e a ∈ A.comap e⁻¹.toMonoidHom := by simpa using ha
    rwa [h] at hmem
  exact ⟨e a, he, rfl⟩

lemma exists_nontrivial_char_abelian_of_solvable {G : Type*} [Group G] [Finite G]
    [hSolv : Group.IsSolvable G] (hG : Nontrivial G) :
    ∃ A : Subgroup G, A.Characteristic ∧ A ≠ ⊥ ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  classical
  have h0 : derivedSeries G 0 ≠ ⊥ := by
    rw [derivedSeries_zero]
    intro h
    obtain ⟨x, y, hxy⟩ := hG
    have hx : x ∈ (⊥ : Subgroup G) := h ▸ mem_top x
    have hy : y ∈ (⊥ : Subgroup G) := h ▸ mem_top y
    simp only [mem_bot] at hx hy
    exact hxy (hx.trans hy.symm)
  obtain ⟨k, hk⟩ := hSolv.solvable
  have hex : ∃ n, derivedSeries G n = ⊥ := ⟨k, hk⟩
  let m := Nat.find hex
  have hm_eq : derivedSeries G m = ⊥ := Nat.find_spec hex
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact absurd (h ▸ hm_eq) h0
    · exact h
  have hprev_ne : derivedSeries G (m - 1) ≠ ⊥ := Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos)
  refine ⟨derivedSeries G (m - 1), inferInstance, hprev_ne, ?_⟩
  intro a ha b hb
  have hcomm : ⁅a, b⁆ ∈ derivedSeries G m := by
    have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
    rw [hm1, derivedSeries_succ]
    exact Subgroup.commutator_mem_commutator ha hb
  rw [hm_eq, mem_bot, commutatorElement_def] at hcomm
  have h1 : a * b * a⁻¹ * b⁻¹ * b * a = 1 * b * a := by rw [hcomm]
  simpa [mul_assoc] using h1

lemma exists_nontrivial_normal_abelian_le {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {N : Subgroup G} [N.Normal] (hN : N ≠ ⊥) :
    ∃ A : Subgroup G, A.Normal ∧ A ≤ N ∧ A ≠ ⊥ ∧ ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  have : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hN
  obtain ⟨A₀, hchar, hne, hab⟩ := exists_nontrivial_char_abelian_of_solvable (G := N) this
  have : A₀.Characteristic := hchar
  refine ⟨A₀.map N.subtype, normal_map_subtype_of_char, Subgroup.map_subtype_le A₀, ?_, ?_⟩
  · intro hbot
    apply hne
    ext x
    simp only [mem_bot]
    constructor
    · intro hx
      have : (x : G) ∈ A₀.map N.subtype := ⟨x, hx, rfl⟩
      rw [hbot, mem_bot] at this
      exact Subtype.ext this
    · rintro rfl
      exact A₀.one_mem
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact congrArg Subtype.val (hab a ha b hb)

/-- A group `A` whose commutators are central in `A` is nilpotent (of class ≤ 2). -/
lemma isNilpotent_of_commutator_central {A : Type*} [Group A]
    (h : ∀ a b c : A, Commute (a * b * a⁻¹ * b⁻¹) c) : Group.IsNilpotent A := by
  refine ⟨⟨2, ?_⟩⟩
  rw [eq_top_iff]
  intro a _
  rw [Subgroup.mem_upperCentralSeries_succ_iff]
  intro b
  rw [Subgroup.mem_upperCentralSeries_succ_iff]
  intro c
  rw [Subgroup.upperCentralSeries_zero, mem_bot, commutatorElement_def, commutatorElement_def]
  have hc := h a b c
  calc (a * b * a⁻¹ * b⁻¹) * c * (a * b * a⁻¹ * b⁻¹)⁻¹ * c⁻¹
      = c * (a * b * a⁻¹ * b⁻¹) * (a * b * a⁻¹ * b⁻¹)⁻¹ * c⁻¹ := by rw [hc.eq]
    _ = 1 := by group

/-- A nontrivial normal subgroup of a finite p-group meets the center nontrivially. -/
lemma normal_inf_center_ne_bot_of_isPGroup {p : ℕ} [Fact p.Prime] {Q : Type*} [Group Q] [Finite Q]
    (hQ : IsPGroup p Q) {K : Subgroup Q} [hKnorm : K.Normal] (hK : K ≠ ⊥) :
    K ⊓ Subgroup.center Q ≠ ⊥ := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite K
  let _instAct : MulAction Q K :=
    { smul := fun g k => ⟨g * k.1 * g⁻¹, hKnorm.conj_mem k.1 k.2 g⟩
      one_smul := fun k => by ext; change 1 * k.1 * 1⁻¹ = k.1; group
      mul_smul := fun g h k => by
        ext; change (g * h) * k.1 * (g * h)⁻¹ = g * (h * k.1 * h⁻¹) * g⁻¹; group }
  have hmod : Nat.card (MulAction.fixedPoints Q K) ≡ Nat.card K [MOD p] :=
    hQ.card_modEq_card_fixedPoints K |>.symm
  have hKcard : p ∣ Nat.card K := by
    have hKp : IsPGroup p K := hQ.to_subgroup K
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hKp
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · exfalso
      rw [pow_zero] at hn
      apply hK
      rw [eq_bot_iff]
      intro x hx
      rw [mem_bot]
      have hsub : Subsingleton K := (Nat.card_eq_one_iff_unique.mp hn).1
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : K) 1)
    · rw [hn]
      exact dvd_pow_self p hnpos.ne'
  have hfix_dvd : p ∣ Nat.card (MulAction.fixedPoints Q K) :=
    Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hKcard))
  have h1fix : (1 : K) ∈ MulAction.fixedPoints Q K := by
    intro g
    ext
    change g * (1 : Q) * g⁻¹ = 1
    group
  have hfix_pos : 0 < Nat.card (MulAction.fixedPoints Q K) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨1, h1fix⟩⟩, inferInstance⟩
  have hfix_ge : p ≤ Nat.card (MulAction.fixedPoints Q K) :=
    Nat.le_of_dvd hfix_pos hfix_dvd
  have hfix_gt1 : 1 < Nat.card (MulAction.fixedPoints Q K) :=
    lt_of_lt_of_le (Fact.out : p.Prime).one_lt hfix_ge
  have hnt : Nontrivial (MulAction.fixedPoints Q K) :=
    Finite.one_lt_card_iff_nontrivial.mp hfix_gt1
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := hnt
  have hne : a ≠ 1 ∨ b ≠ 1 := by
    by_contra h
    push Not at h
    exact hab (Subtype.ext (h.1.trans h.2.symm))
  have hmemZ : ∀ x : K, x ∈ MulAction.fixedPoints Q K → x.1 ∈ K ⊓ Subgroup.center Q := by
    intro x hx
    refine ⟨x.2, Subgroup.mem_center_iff.mpr fun g => ?_⟩
    have hg := congrArg Subtype.val (hx g)
    change g * x.1 * g⁻¹ = x.1 at hg
    calc g * x.1 = (g * x.1 * g⁻¹) * g := by group
      _ = x.1 * g := by rw [hg]
  intro hbot
  rcases hne with ha1 | hb1
  · have hmem := hmemZ a ha
    rw [hbot, mem_bot] at hmem
    exact ha1 (Subtype.ext hmem)
  · have hmem := hmemZ b hb
    rw [hbot, mem_bot] at hmem
    exact hb1 (Subtype.ext hmem)

/- ### Part 1: Fitting's Lemma (`C_G(F) ≤ F`) -/

lemma centralizer_le_fitting {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    (F : Subgroup G) [F.Normal]
    (hFmax : ∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F) :
    Subgroup.centralizer (F : Set G) ≤ F := by
  set C := Subgroup.centralizer (F : Set G)
  have hCnorm : C.Normal := Subgroup.normal_centralizer
  by_contra hnot
  set Q := G ⧸ F
  set π := QuotientGroup.mk' F
  set K := C.map π
  have hKnorm : K.Normal := hCnorm.map π (QuotientGroup.mk'_surjective F)
  have hK : K ≠ ⊥ := by
    intro hbot
    apply hnot
    intro c hc
    have hmem : π c ∈ K := ⟨c, hc, rfl⟩
    rw [hbot, mem_bot] at hmem
    exact (QuotientGroup.eq_one_iff c).mp hmem
  obtain ⟨A₀, hA₀norm, hA₀le, hA₀ne, hA₀ab⟩ := exists_nontrivial_normal_abelian_le hK
  set A : Subgroup G := C ⊓ A₀.comap π
  have hAnorm : A.Normal := Subgroup.normal_inf_normal C (A₀.comap π)
  have hAnil : Group.IsNilpotent A := by
    apply isNilpotent_of_commutator_central
    intro a b c
    have habF : (a : G) * (b : G) * (a : G)⁻¹ * (b : G)⁻¹ ∈ F := by
      rw [← QuotientGroup.eq_one_iff]
      have ha₀ : π a ∈ A₀ := a.2.2
      have hb₀ : π b ∈ A₀ := b.2.2
      have hmul := hA₀ab (π a) ha₀ (π b) hb₀
      change π ((a : G) * (b : G) * (a : G)⁻¹ * (b : G)⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      calc π a * π b * (π a)⁻¹ * (π b)⁻¹ = π b * π a * (π a)⁻¹ * (π b)⁻¹ := by rw [hmul]
        _ = 1 := by group
    have hcC : (c : G) ∈ C := c.2.1
    change a * b * a⁻¹ * b⁻¹ * c = c * (a * b * a⁻¹ * b⁻¹)
    apply Subtype.ext
    have hcomm := (Subgroup.mem_centralizer_iff.mp hcC) _ habF
    simpa [Subgroup.coe_mul, Subgroup.coe_inv] using hcomm
  have hAleF : A ≤ F := hFmax A hAnorm hAnil
  have hA₀bot : A₀ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨c, hcC, rfl⟩ := hA₀le hx
    have hcA : c ∈ A := ⟨hcC, hx⟩
    have hcF : c ∈ F := hAleF hcA
    rw [mem_bot]
    exact (QuotientGroup.eq_one_iff c).mpr hcF
  exact hA₀ne hA₀bot

/- ### Part 2: Helpers for p-groups -/

lemma isPGroup_orderOf_eq_pow {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hP : IsPGroup p G) (x : G) : ∃ k : ℕ, orderOf x = p ^ k := by
  obtain ⟨n, hn⟩ := hP x
  have hdvd : orderOf x ∣ p ^ n := orderOf_dvd_of_pow_eq_one hn
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Fact.out).mp hdvd
  exact ⟨k, hk⟩

lemma isPGroup_of_no_coprime_order {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (h : ∀ x : G, (orderOf x).Coprime p → x = 1) : IsPGroup p G := by
  intro x
  have hpos : 0 < orderOf x := orderOf_pos x
  set k := (orderOf x).factorization p
  set m := orderOf x / p ^ k
  have hdvd : p ^ k ∣ orderOf x := Nat.ordProj_dvd (orderOf x) p
  have hmul : p ^ k * m = orderOf x := Nat.mul_div_cancel' hdvd
  have hcop : m.Coprime p := by
    have hndvd : ¬ p ∣ m := by
      intro hp
      have hp1 : p ^ (k + 1) ∣ orderOf x := by
        rw [pow_succ, ← hmul]
        exact mul_dvd_mul_left (p ^ k) hp
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Fact.out hpos.ne').mp hp1
      omega
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hndvd |>.symm
  have hord : orderOf (x ^ p ^ k) = m := by
    rw [orderOf_pow' x (pow_pos (Fact.out : p.Prime).pos k).ne']
    have hgcd : Nat.gcd (orderOf x) (p ^ k) = p ^ k := Nat.gcd_eq_right hdvd
    rw [hgcd]
  have hxpk : x ^ p ^ k = 1 := h (x ^ p ^ k) (hord ▸ hcop)
  exact ⟨k, hxpk⟩

/- ### Part 3: Thompson's Critical Subgroup -/

lemma class_two_pow_mul {G : Type*} [Group G] {x y z : G}
    (hxz : Commute x z) (hyz : Commute y z) (hyx : y * x = z * x * y) :
    ∀ k : ℕ, (x * y) ^ k = x ^ k * y ^ k * z ^ (k * (k - 1) / 2) := by
  have hykx : ∀ k : ℕ, y ^ k * x = z ^ k * x * y ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc y ^ (k + 1) * x = y ^ k * (y * x) := by rw [pow_succ]; group
        _ = y ^ k * (z * x * y) := by rw [hyx]
        _ = z * (y ^ k * x) * y := by
            have hykz : Commute (y ^ k) z := hyz.pow_left k
            calc y ^ k * (z * x * y) = (y ^ k * z) * x * y := by group
              _ = (z * y ^ k) * x * y := by rw [hykz.eq]
              _ = z * (y ^ k * x) * y := by group
        _ = z * (z ^ k * x * y ^ k) * y := by rw [ih]
        _ = z ^ (k + 1) * x * y ^ (k + 1) := by rw [pow_succ', pow_succ]; group
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hdiv : k * (k - 1) / 2 + k = (k + 1) * k / 2 := by
      cases k with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel]
        have h1 : (n + 1) * n / 2 + (n + 1) = ((n + 1) * n + 2 * (n + 1)) / 2 := by
          rw [Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
        rw [h1]
        congr 1
        ring
    have hzcomm_x : Commute (z ^ (k * (k - 1) / 2)) x := (hxz.symm).pow_left _
    have hzcomm_y : Commute (z ^ (k * (k - 1) / 2)) y := (hyz.symm).pow_left _
    have hzk_comm_x : Commute (z ^ k) (x ^ k) := (hxz.symm).pow_left _ |>.pow_right _
    calc (x * y) ^ (k + 1) = (x * y) ^ k * (x * y) := pow_succ _ _
      _ = x ^ k * y ^ k * z ^ (k * (k - 1) / 2) * (x * y) := by rw [ih]
      _ = x ^ k * (y ^ k * x) * y * z ^ (k * (k - 1) / 2) := by
          calc x ^ k * y ^ k * z ^ (k * (k - 1) / 2) * (x * y)
              = x ^ k * y ^ k * (z ^ (k * (k - 1) / 2) * x) * y := by group
            _ = x ^ k * y ^ k * (x * z ^ (k * (k - 1) / 2)) * y := by rw [hzcomm_x.eq]
            _ = x ^ k * (y ^ k * x) * (z ^ (k * (k - 1) / 2) * y) := by group
            _ = x ^ k * (y ^ k * x) * (y * z ^ (k * (k - 1) / 2)) := by rw [hzcomm_y.eq]
            _ = x ^ k * (y ^ k * x) * y * z ^ (k * (k - 1) / 2) := by group
      _ = x ^ k * (z ^ k * x * y ^ k) * y * z ^ (k * (k - 1) / 2) := by rw [hykx k]
      _ = (x ^ k * z ^ k) * x * (y ^ k * y) * z ^ (k * (k - 1) / 2) := by group
      _ = (z ^ k * x ^ k) * x * (y ^ k * y) * z ^ (k * (k - 1) / 2) := by rw [hzk_comm_x.symm.eq]
      _ = z ^ k * x ^ (k + 1) * y ^ (k + 1) * z ^ (k * (k - 1) / 2) := by
          rw [pow_succ, pow_succ]; group
      _ = x ^ (k + 1) * y ^ (k + 1) * z ^ k * z ^ (k * (k - 1) / 2) := by
          have h1 : Commute (z ^ k) (x ^ (k + 1)) := (hxz.symm).pow_left _ |>.pow_right _
          have h2 : Commute (z ^ k) (y ^ (k + 1)) := (hyz.symm).pow_left _ |>.pow_right _
          calc z ^ k * x ^ (k + 1) * y ^ (k + 1) * z ^ (k * (k - 1) / 2)
              = (z ^ k * x ^ (k + 1)) * y ^ (k + 1) * z ^ (k * (k - 1) / 2) := by group
            _ = (x ^ (k + 1) * z ^ k) * y ^ (k + 1) * z ^ (k * (k - 1) / 2) := by rw [h1.eq]
            _ = x ^ (k + 1) * (z ^ k * y ^ (k + 1)) * z ^ (k * (k - 1) / 2) := by group
            _ = x ^ (k + 1) * (y ^ (k + 1) * z ^ k) * z ^ (k * (k - 1) / 2) := by rw [h2.eq]
            _ = x ^ (k + 1) * y ^ (k + 1) * z ^ k * z ^ (k * (k - 1) / 2) := by group
      _ = x ^ (k + 1) * y ^ (k + 1) * z ^ (k * (k - 1) / 2 + k) := by
          rw [mul_assoc, ← pow_add, Nat.add_comm k (k * (k - 1) / 2)]
      _ = x ^ (k + 1) * y ^ (k + 1) * z ^ ((k + 1) * k / 2) := by
          rw [hdiv]

lemma comm_pow_right_of_central {G : Type*} [Group G] {x y z : G}
    (_hxz : Commute x z) (hyz : Commute y z) (hxy : x * y = z * y * x) :
    ∀ k : ℕ, x * y ^ k = z ^ k * y ^ k * x := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc x * y ^ (k + 1) = (x * y ^ k) * y := by rw [pow_succ]; group
      _ = (z ^ k * y ^ k * x) * y := by rw [ih]
      _ = z ^ k * y ^ k * (x * y) := by group
      _ = z ^ k * y ^ k * (z * y * x) := by rw [hxy]
      _ = z ^ k * (y ^ k * z) * y * x := by group
      _ = z ^ k * (z * y ^ k) * y * x := by rw [(hyz.pow_left k).eq]
      _ = z ^ (k + 1) * y ^ (k + 1) * x := by rw [pow_succ, pow_succ]; group

lemma thompson_critical_subgroup {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) :
    ∃ C : Subgroup P, C.Characteristic ∧
      (∀ g : P, ∀ c ∈ C, g * c * g⁻¹ * c⁻¹ ∈ C ⊓ Subgroup.centralizer (C : Set P)) ∧
      Subgroup.centralizer (C : Set P) ≤ C := by
  classical
  let Good (C : Subgroup P) : Prop :=
    C.Characteristic ∧
      ∀ g : P, ∀ c ∈ C, g * c * g⁻¹ * c⁻¹ ∈ C ⊓ Subgroup.centralizer (C : Set P)
  have hbot : Good ⊥ := by
    refine ⟨inferInstance, fun g c hc => ?_⟩
    rw [mem_bot] at hc
    subst hc
    simp
  have := Fintype.ofFinite (Subgroup P)
  let S : Finset (Subgroup P) := Finset.univ.filter Good
  have hS : S.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbot⟩⟩
  obtain ⟨C, hCS, hCmax⟩ := S.exists_max_image (fun H => Nat.card H) hS
  have hCgood : Good C := (Finset.mem_filter.mp hCS).2
  have hCchar : C.Characteristic := hCgood.1
  refine ⟨C, hCgood.1, hCgood.2, ?_⟩
  by_contra hnot
  set Z : Subgroup P := C ⊓ Subgroup.centralizer (C : Set P)
  have hCentChar : (Subgroup.centralizer (C : Set P)).Characteristic := by
    rw [Subgroup.characteristic_iff_comap_eq]
    intro e
    ext x
    simp only [Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
    constructor
    · intro hx c hc
      have hce : e c ∈ C := by
        have h := C.characteristic_iff_comap_eq.mp hCchar e⁻¹
        have hmem : e c ∈ C.comap e⁻¹.toMonoidHom := by simpa using hc
        rwa [h] at hmem
      have h1 := hx (e c) hce
      apply e.injective
      simpa [map_mul] using h1
    · intro hx c hc
      have hce : e⁻¹ c ∈ C := by
        have h := C.characteristic_iff_comap_eq.mp hCchar e
        have hmem : e⁻¹ c ∈ C.comap e.toMonoidHom := by simpa using hc
        rwa [h] at hmem
      have h1 := congrArg e (hx (e⁻¹ c) hce)
      simpa [map_mul] using h1
  have hZchar : Z.Characteristic := inferInstance
  have hZnorm : Z.Normal := inferInstance
  set π := QuotientGroup.mk' Z
  set Q := P ⧸ Z
  have hQ : IsPGroup p Q := hP.to_quotient Z
  set K : Subgroup Q := (Subgroup.centralizer (C : Set P)).map π
  have hCentNorm : (Subgroup.centralizer (C : Set P)).Normal := inferInstance
  have hKnorm : K.Normal := hCentNorm.map π (QuotientGroup.mk'_surjective Z)
  have hKne : K ≠ ⊥ := by
    intro hKbot
    apply hnot
    intro x hx
    have hmem : π x ∈ K := ⟨x, hx, rfl⟩
    rw [hKbot, mem_bot] at hmem
    exact ((QuotientGroup.eq_one_iff x).mp hmem).1
  have hKZ : K ⊓ Subgroup.center Q ≠ ⊥ := normal_inf_center_ne_bot_of_isPGroup hQ hKne
  set A : Subgroup P :=
    Subgroup.centralizer (C : Set P) ⊓ (Subgroup.center Q).comap π
  have hAchar : A.Characteristic := by
    rw [Subgroup.characteristic_iff_comap_eq]
    intro e
    ext x
    simp only [A, Subgroup.mem_inf, Subgroup.mem_comap]
    have heC : e x ∈ Subgroup.centralizer (C : Set P) ↔ x ∈ Subgroup.centralizer (C : Set P) := by
      have h := (Subgroup.characteristic_iff_comap_eq.mp hCentChar) e
      exact SetLike.ext_iff.mp h x
    constructor
    · rintro ⟨hx1, hx2⟩
      refine ⟨heC.mp hx1, Subgroup.mem_center_iff.mpr fun q => ?_⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z q
      have h1 : π (e g) * π (e x) = π (e x) * π (e g) :=
        (Subgroup.mem_center_iff.mp hx2) (π (e g))
      have hcomm : e g * e x * (e g)⁻¹ * (e x)⁻¹ ∈ Z := by
        rw [← QuotientGroup.eq_one_iff]
        change π (e g * e x * (e g)⁻¹ * (e x)⁻¹) = 1
        rw [map_mul, map_mul, map_mul, map_inv, map_inv]
        calc π (e g) * π (e x) * (π (e g))⁻¹ * (π (e x))⁻¹
            = π (e x) * π (e g) * (π (e g))⁻¹ * (π (e x))⁻¹ := by rw [h1]
          _ = 1 := by group
      have hcomm' : g * x * g⁻¹ * x⁻¹ ∈ Z := by
        have h := (Subgroup.characteristic_iff_comap_eq.mp hZchar) e
        have hmem : g * x * g⁻¹ * x⁻¹ ∈ Z.comap e.toMonoidHom := by
          simpa [map_mul, map_inv] using hcomm
        rwa [h] at hmem
      have h2 := (QuotientGroup.eq_one_iff _).mpr hcomm'
      change π (g * x * g⁻¹ * x⁻¹) = 1 at h2
      rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h2
      calc π g * π x = (π g * π x * (π g)⁻¹ * (π x)⁻¹) * π x * π g := by group
        _ = 1 * π x * π g := by rw [h2]
        _ = π x * π g := by group
    · rintro ⟨hx1, hx2⟩
      refine ⟨heC.mpr hx1, Subgroup.mem_center_iff.mpr fun q => ?_⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z q
      have h1 := (Subgroup.mem_center_iff.mp hx2) (π (e⁻¹ g))
      have hcomm : e⁻¹ g * x * (e⁻¹ g)⁻¹ * x⁻¹ ∈ Z := by
        rw [← QuotientGroup.eq_one_iff]
        change π (e⁻¹ g * x * (e⁻¹ g)⁻¹ * x⁻¹) = 1
        rw [map_mul, map_mul, map_mul, map_inv, map_inv]
        calc π (e⁻¹ g) * π x * (π (e⁻¹ g))⁻¹ * (π x)⁻¹
            = π x * π (e⁻¹ g) * (π (e⁻¹ g))⁻¹ * (π x)⁻¹ := by rw [h1]
          _ = 1 := by group
      have hcomm' : g * e x * g⁻¹ * (e x)⁻¹ ∈ Z := by
        have h := (Subgroup.characteristic_iff_comap_eq.mp hZchar) e⁻¹
        have hmem : g * e x * g⁻¹ * (e x)⁻¹ ∈ Z.comap e⁻¹.toMonoidHom := by
          simpa [map_mul, map_inv] using hcomm
        rwa [h] at hmem
      have h2 := (QuotientGroup.eq_one_iff _).mpr hcomm'
      change π (g * e x * g⁻¹ * (e x)⁻¹) = 1 at h2
      rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h2
      calc π g * π (e x) = (π g * π (e x) * (π g)⁻¹ * (π (e x))⁻¹) * π (e x) * π g := by group
        _ = 1 * π (e x) * π g := by rw [h2]
        _ = π (e x) * π g := by group
  set C' : Subgroup P := C ⊔ A
  have hC'char : C'.Characteristic := inferInstance
  have hZleC' : Z ≤ C' ⊓ Subgroup.centralizer (C' : Set P) := by
    intro z hz
    refine ⟨Subgroup.mem_sup_left hz.1, ?_⟩
    change z ∈ Subgroup.centralizer (C' : Set P)
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    have hx' : x ∈ Subgroup.closure ((C : Set P) ∪ (A : Set P)) := by
      rwa [← Subgroup.sup_eq_closure]
    refine Subgroup.closure_induction (p := fun u _ => u * z = z * u) ?_ ?_ ?_ ?_ hx'
    · rintro u (hc | ha)
      · exact (Subgroup.mem_centralizer_iff.mp hz.2) u hc
      · exact ((Subgroup.mem_centralizer_iff.mp ha.1) z hz.1).symm
    · simp
    · intro u v _ _ hu hv
      calc u * v * z = u * (v * z) := by group
        _ = u * (z * v) := by rw [hv]
        _ = (u * z) * v := by group
        _ = (z * u) * v := by rw [hu]
        _ = z * (u * v) := by group
    · intro u _ hu
      calc u⁻¹ * z = u⁻¹ * (z * u) * u⁻¹ := by group
        _ = u⁻¹ * (u * z) * u⁻¹ := by rw [hu]
        _ = z * u⁻¹ := by group
  have hC'good : Good C' := by
    refine ⟨hC'char, fun g x hx => ?_⟩
    have hcommA : ∀ a ∈ A, g * a * g⁻¹ * a⁻¹ ∈ Z := by
      intro a ha
      rw [← QuotientGroup.eq_one_iff]
      change π (g * a * g⁻¹ * a⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      have hc : π g * π a = π a * π g := (Subgroup.mem_center_iff.mp ha.2) (π g)
      calc π g * π a * (π g)⁻¹ * (π a)⁻¹ = π a * π g * (π g)⁻¹ * (π a)⁻¹ := by rw [hc]
        _ = 1 := by group
    have hcommZ : ∀ u ∈ C', g * u * g⁻¹ * u⁻¹ ∈ Z := by
      intro u hu
      have hu' : u ∈ Subgroup.closure ((C : Set P) ∪ (A : Set P)) := by
        rwa [← Subgroup.sup_eq_closure]
      refine Subgroup.closure_induction (p := fun u _ => g * u * g⁻¹ * u⁻¹ ∈ Z) ?_ ?_ ?_ ?_ hu'
      · rintro u (hc | ha)
        · exact hCgood.2 g u hc
        · exact hcommA u ha
      · simp
      · intro u v hu hv ihu ihv
        have huC' : u ∈ C' := by
          change u ∈ C ⊔ A
          rwa [Subgroup.sup_eq_closure]
        have hstep : g * (u * v) * g⁻¹ * (u * v)⁻¹ =
            (g * u * g⁻¹ * u⁻¹) * (u * (g * v * g⁻¹ * v⁻¹) * u⁻¹) := by group
        rw [hstep]
        have hconj : u * (g * v * g⁻¹ * v⁻¹) * u⁻¹ = g * v * g⁻¹ * v⁻¹ := by
          have hzC' : g * v * g⁻¹ * v⁻¹ ∈ Subgroup.centralizer (C' : Set P) := (hZleC' ihv).2
          have hu'' : u * (g * v * g⁻¹ * v⁻¹) = (g * v * g⁻¹ * v⁻¹) * u :=
            (Subgroup.mem_centralizer_iff.mp hzC') u huC'
          calc u * (g * v * g⁻¹ * v⁻¹) * u⁻¹ = (g * v * g⁻¹ * v⁻¹) * u * u⁻¹ := by rw [hu'']
            _ = g * v * g⁻¹ * v⁻¹ := by group
        rw [hconj]
        exact Z.mul_mem ihu ihv
      · intro u hu ihu
        have huC' : u ∈ C' := by
          change u ∈ C ⊔ A
          rwa [Subgroup.sup_eq_closure]
        have hstep : g * u⁻¹ * g⁻¹ * (u⁻¹)⁻¹ = u⁻¹ * (g * u * g⁻¹ * u⁻¹)⁻¹ * u := by group
        rw [hstep]
        have hzC' : (g * u * g⁻¹ * u⁻¹)⁻¹ ∈ Subgroup.centralizer (C' : Set P) :=
          (hZleC' (Z.inv_mem ihu)).2
        have hu'' : u⁻¹ * (g * u * g⁻¹ * u⁻¹)⁻¹ = (g * u * g⁻¹ * u⁻¹)⁻¹ * u⁻¹ :=
          (Subgroup.mem_centralizer_iff.mp hzC') u⁻¹ (C'.inv_mem huC')
        have hconj : u⁻¹ * (g * u * g⁻¹ * u⁻¹)⁻¹ * u = (g * u * g⁻¹ * u⁻¹)⁻¹ := by
          calc u⁻¹ * (g * u * g⁻¹ * u⁻¹)⁻¹ * u = (g * u * g⁻¹ * u⁻¹)⁻¹ * u⁻¹ * u := by rw [hu'']
            _ = (g * u * g⁻¹ * u⁻¹)⁻¹ := by group
        rw [hconj]
        exact Z.inv_mem ihu
    exact hZleC' (hcommZ x hx)
  have hC_lt : C < C' := by
    rw [lt_iff_le_and_ne]
    refine ⟨le_sup_left, fun heq => ?_⟩
    apply hKZ
    rw [eq_bot_iff]
    intro q hq
    obtain ⟨a, haC, rfl⟩ := hq.1
    have haA : a ∈ A := ⟨haC, hq.2⟩
    have haC' : a ∈ C := heq ▸ Subgroup.mem_sup_right haA
    rw [mem_bot]
    exact (QuotientGroup.eq_one_iff a).mpr ⟨haC', haC⟩
  have hcard_lt : Nat.card C < Nat.card C' := by
    have := Fintype.ofFinite C
    have := Fintype.ofFinite C'
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hC_lt)
  have hle := hCmax C' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC'good⟩)
  omega

/- ### Part 4: Ω₁(C) and Coprime Action Faithfulness -/

lemma odd_prime_mul_pred_div_two {p : ℕ} (hp : Odd p) :
    p * (p - 1) / 2 = p * ((p - 1) / 2) := by
  rcases hp with ⟨k, rfl⟩
  have h1 : 2 * k + 1 - 1 = 2 * k := by omega
  rw [h1]
  have h2 : (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) := by ring
  rw [h2, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2), Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

/-- `Ω₁(C)` as a characteristic subgroup of `P` when `C` is class ≤ 2 and `p` is odd. -/
def omegaSub {p : ℕ} (hp_odd : Odd p) {P : Type*} [Group P]
    (C : Subgroup P)
    (hComm : ∀ g : P, ∀ c ∈ C, g * c * g⁻¹ * c⁻¹ ∈ C ⊓ Subgroup.centralizer (C : Set P)) :
    Subgroup P where
  carrier := {x : P | x ∈ C ∧ x ^ p = 1}
  one_mem' := ⟨C.one_mem, one_pow p⟩
  mul_mem' := by
    rintro x y ⟨hxC, hxp⟩ ⟨hyC, hyp⟩
    refine ⟨C.mul_mem hxC hyC, ?_⟩
    set z := y * x * y⁻¹ * x⁻¹
    have hzZ : z ∈ C ⊓ Subgroup.centralizer (C : Set P) := hComm y x hxC
    have hxz : Commute x z := (Subgroup.mem_centralizer_iff.mp hzZ.2) x hxC
    have hyz : Commute y z := (Subgroup.mem_centralizer_iff.mp hzZ.2) y hyC
    have hyx : y * x = z * x * y := by simp only [z]; group
    have hzp : z ^ p = 1 := by
      have h1 := comm_pow_right_of_central hyz hxz hyx p
      rw [hxp, mul_one, mul_one] at h1
      exact mul_right_cancel (b := y) (by simpa [one_mul] using h1.symm)
    rw [class_two_pow_mul hxz hyz hyx p, hxp, hyp, odd_prime_mul_pred_div_two hp_odd,
      pow_mul, hzp, one_pow, mul_one, mul_one]
  inv_mem' := by
    rintro x ⟨hxC, hxp⟩
    exact ⟨C.inv_mem hxC, by rw [inv_pow, hxp, inv_one]⟩

@[simp]
lemma mem_omegaSub {p : ℕ} (hp_odd : Odd p) {P : Type*} [Group P]
    (C : Subgroup P)
    (hComm : ∀ g : P, ∀ c ∈ C, g * c * g⁻¹ * c⁻¹ ∈ C ⊓ Subgroup.centralizer (C : Set P))
    {x : P} :
    x ∈ omegaSub hp_odd C hComm ↔ x ∈ C ∧ x ^ p = 1 := by
  rfl

lemma omegaSub_characteristic {p : ℕ} (hp_odd : Odd p) {P : Type*} [Group P]
    (C : Subgroup P) [hCchar : C.Characteristic]
    (hComm : ∀ g : P, ∀ c ∈ C, g * c * g⁻¹ * c⁻¹ ∈ C ⊓ Subgroup.centralizer (C : Set P)) :
    (omegaSub hp_odd C hComm).Characteristic := by
  rw [Subgroup.characteristic_iff_comap_eq]
  intro e
  ext x
  simp only [Subgroup.mem_comap, mem_omegaSub]
  have heC : e x ∈ C ↔ x ∈ C :=
    SetLike.ext_iff.mp ((Subgroup.characteristic_iff_comap_eq.mp hCchar) e) x
  change (e x ∈ C ∧ (e x) ^ p = 1) ↔ (x ∈ C ∧ x ^ p = 1)
  rw [heC, ← map_pow, map_eq_one_iff e e.injective]

lemma aut_fix_of_mul_fix {p : ℕ} [Fact p.Prime] {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup p P) (σ : MulAut P) (hcop : (orderOf σ).Coprime p)
    {x u : P} (hstep : σ x = x * u) (hu : σ u = u) : u = 1 := by
  have hpow : ∀ r : ℕ, (σ ^ r) x = x * u ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, hstep, map_pow, hu, pow_succ', mul_assoc]
  have h1 : (σ ^ orderOf σ) x = x := by rw [pow_orderOf_eq_one]; rfl
  rw [hpow (orderOf σ)] at h1
  have hu1 : u ^ orderOf σ = 1 := mul_left_cancel (a := x) (by simpa [mul_one] using h1)
  obtain ⟨k, hk⟩ := hP u
  have hdvd1 : orderOf u ∣ orderOf σ := orderOf_dvd_of_pow_eq_one hu1
  have hdvd2 : orderOf u ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk
  have hcopk : (orderOf σ).Coprime (p ^ k) := hcop.pow_right k
  have hdvd_gcd : orderOf u ∣ Nat.gcd (orderOf σ) (p ^ k) := Nat.dvd_gcd hdvd1 hdvd2
  rw [hcopk.gcd_eq_one, Nat.dvd_one] at hdvd_gcd
  exact orderOf_eq_one_iff.mp hdvd_gcd

lemma coprime_aut_eq_one_of_eqOn_omega {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    {P : Type*} [Group P] [Finite P] (hP : IsPGroup p P)
    (C : Subgroup P) [hCchar : C.Characteristic]
    (hComm : ∀ g : P, ∀ c ∈ C, g * c * g⁻¹ * c⁻¹ ∈ C ⊓ Subgroup.centralizer (C : Set P))
    (hCent : Subgroup.centralizer (C : Set P) ≤ C)
    (σ : MulAut P) (hcop : (orderOf σ).Coprime p)
    (hfix : ∀ x ∈ omegaSub hp_odd C hComm, σ x = x) :
    σ = 1 := by
  set Z : Subgroup P := C ⊓ Subgroup.centralizer (C : Set P)
  have hσC : ∀ c ∈ C, σ c ∈ C := by
    intro c hc
    have h := (Subgroup.characteristic_iff_comap_eq.mp hCchar) σ⁻¹
    have hmem : σ c ∈ C.comap σ⁻¹.toMonoidHom := by simpa using hc
    rwa [h] at hmem
  have hσZ : ∀ z ∈ Z, σ z ∈ Z := by
    intro z hz
    refine ⟨hσC z hz.1, ?_⟩
    change σ z ∈ Subgroup.centralizer (C : Set P)
    rw [Subgroup.mem_centralizer_iff]
    intro c hc
    have hc' : σ⁻¹ c ∈ C := by
      have h := (Subgroup.characteristic_iff_comap_eq.mp hCchar) σ
      have hmem : σ⁻¹ c ∈ C.comap σ.toMonoidHom := by simpa using hc
      rwa [h] at hmem
    have h1 := congrArg σ ((Subgroup.mem_centralizer_iff.mp hz.2) (σ⁻¹ c) hc')
    simpa [map_mul] using h1
  -- Step 1: σ fixes Z
  have hfixZ : ∀ z ∈ Z, σ z = z := by
    intro z
    induction hord : orderOf z using Nat.strong_induction_on generalizing z with
    | h m ih =>
      intro hz
      obtain ⟨k, hk⟩ := isPGroup_orderOf_eq_pow hP z
      rw [hk] at hord
      rcases k with _ | _ | k
      · have hz1 : z = 1 := orderOf_eq_one_iff.mp (by simpa using hk)
        rw [hz1, map_one]
      · have hzp : z ^ p = 1 := by rw [← pow_one p, ← hk, pow_orderOf_eq_one]
        exact hfix z ((mem_omegaSub hp_odd C hComm).mpr ⟨hz.1, hzp⟩)
      · have hzp_ord : orderOf (z ^ p) = p ^ (k + 1) := by
          rw [orderOf_pow' z (Fact.out : p.Prime).ne_zero, hk]
          have hdvd : p ∣ p ^ (k + 1 + 1) := dvd_pow_self p (by omega)
          rw [Nat.gcd_eq_right hdvd, pow_succ, Nat.mul_div_cancel _ (Fact.out : p.Prime).pos]
        have hlt : p ^ (k + 1) < m := by
          rw [← hord]
          exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)
        have hfix_zp : σ (z ^ p) = z ^ p := ih _ hlt (z ^ p) hzp_ord (Z.pow_mem hz p)
        set u := z⁻¹ * σ z
        have huZ : u ∈ Z := Z.mul_mem (Z.inv_mem hz) (hσZ z hz)
        have hcomm_zu : Commute z⁻¹ (σ z) :=
          (show Commute z (σ z) from ((Subgroup.mem_centralizer_iff.mp hz.2) (σ z) (hσC z hz.1)).symm).inv_left
        have hup : u ^ p = 1 := by
          rw [hcomm_zu.mul_pow, inv_pow, ← map_pow, hfix_zp, inv_mul_cancel]
        have hfix_u : σ u = u := hfix u ((mem_omegaSub hp_odd C hComm).mpr ⟨huZ.1, hup⟩)
        have hu1 : u = 1 := aut_fix_of_mul_fix hP σ hcop (x := z) (by simp [u]) hfix_u
        calc σ z = z * u := by simp [u]
          _ = z := by rw [hu1, mul_one]
  -- Step 2: σ fixes C
  have hfixC : ∀ c ∈ C, σ c = c := by
    intro c
    induction hord : orderOf c using Nat.strong_induction_on generalizing c with
    | h m ih =>
      intro hc
      obtain ⟨k, hk⟩ := isPGroup_orderOf_eq_pow hP c
      rw [hk] at hord
      rcases k with _ | _ | k
      · have hc1 : c = 1 := orderOf_eq_one_iff.mp (by simpa using hk)
        rw [hc1, map_one]
      · have hcp : c ^ p = 1 := by rw [← pow_one p, ← hk, pow_orderOf_eq_one]
        exact hfix c ((mem_omegaSub hp_odd C hComm).mpr ⟨hc, hcp⟩)
      · have hcp_ord : orderOf (c ^ p) = p ^ (k + 1) := by
          rw [orderOf_pow' c (Fact.out : p.Prime).ne_zero, hk]
          have hdvd : p ∣ p ^ (k + 1 + 1) := dvd_pow_self p (by omega)
          rw [Nat.gcd_eq_right hdvd, pow_succ, Nat.mul_div_cancel _ (Fact.out : p.Prime).pos]
        have hlt : p ^ (k + 1) < m := by
          rw [← hord]
          exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)
        have hfix_cp : σ (c ^ p) = c ^ p := ih _ hlt (c ^ p) hcp_ord (C.pow_mem hc p)
        set u := c⁻¹ * σ c
        have huC : u ∈ C := C.mul_mem (C.inv_mem hc) (hσC c hc)
        set w := σ c * c * (σ c)⁻¹ * c⁻¹
        have hwZ : w ∈ Z := hComm (σ c) c hc
        have hcw : Commute c w := (Subgroup.mem_centralizer_iff.mp hwZ.2) c hc
        have hσcw : Commute (σ c) w := (Subgroup.mem_centralizer_iff.mp hwZ.2) (σ c) (hσC c hc)
        have huw : Commute u w := (Subgroup.mem_centralizer_iff.mp hwZ.2) u huC
        have hσc_c : σ c * c = w * c * σ c := by simp only [w]; group
        have hwp : w ^ p = 1 := by
          have h1 := comm_pow_right_of_central hσcw hcw hσc_c p
          have h2 : σ c * c ^ p = c ^ p * σ c := by
            rw [← hfix_cp, map_pow]
            exact Commute.pow_right (Commute.refl (σ c)) p
          rw [h2] at h1
          have h3 : c ^ p = w ^ p * c ^ p := mul_right_cancel h1
          exact mul_right_cancel (b := c ^ p) (by simpa [one_mul] using h3.symm)
        have huc : u * c = w * c * u := by
          have hcw_eq : c⁻¹ * w = w * c⁻¹ := hcw.inv_left.eq
          calc u * c = c⁻¹ * (σ c * c) := by simp only [u]; group
            _ = c⁻¹ * (w * c * σ c) := by rw [hσc_c]
            _ = (c⁻¹ * w) * c * σ c := by group
            _ = (w * c⁻¹) * c * σ c := by rw [hcw_eq]
            _ = w * c * (c⁻¹ * σ c) := by group
            _ = w * c * u := rfl
        have hup : u ^ p = 1 := by
          have h1 : (c * u) ^ p = c ^ p := by
            have hcu : c * u = σ c := by simp [u]
            rw [hcu, ← map_pow, hfix_cp]
          rw [class_two_pow_mul hcw huw huc p, odd_prime_mul_pred_div_two hp_odd,
            pow_mul, hwp, one_pow, mul_one] at h1
          exact mul_left_cancel (a := c ^ p) (by simpa [mul_one] using h1)
        have hfix_u : σ u = u := hfix u ((mem_omegaSub hp_odd C hComm).mpr ⟨huC, hup⟩)
        have hu1 : u = 1 := aut_fix_of_mul_fix hP σ hcop (x := c) (by simp [u]) hfix_u
        calc σ c = c * u := by simp [u]
          _ = c := by rw [hu1, mul_one]
  -- Step 3: σ fixes all of P
  ext g
  set u := g⁻¹ * σ g
  have huCent : u ∈ Subgroup.centralizer (C : Set P) := by
    rw [Subgroup.mem_centralizer_iff]
    intro c hc
    have hgcZ : g * c * g⁻¹ * c⁻¹ ∈ Z := hComm g c hc
    have h1 := hfixZ _ hgcZ
    simp only [map_mul, map_inv, hfixC c hc] at h1
    have h2 : σ g * c * (σ g)⁻¹ = g * c * g⁻¹ := by
      calc σ g * c * (σ g)⁻¹ = (σ g * c * (σ g)⁻¹ * c⁻¹) * c := by group
        _ = (g * c * g⁻¹ * c⁻¹) * c := by rw [h1]
        _ = g * c * g⁻¹ := by group
    calc c * u = c * (g⁻¹ * σ g) := rfl
      _ = g⁻¹ * (g * c * g⁻¹) * σ g := by group
      _ = g⁻¹ * (σ g * c * (σ g)⁻¹) * σ g := by rw [h2]
      _ = (g⁻¹ * σ g) * c := by group
      _ = u * c := rfl
  have huC : u ∈ C := hCent huCent
  have hu1 : u = 1 := aut_fix_of_mul_fix hP σ hcop (x := g) (by simp [u]) (hfixC u huC)
  calc σ g = g * u := by simp [u]
    _ = g := by rw [hu1, mul_one]

/- ### Part 5: Reduction to an Elementary Abelian Group `V` of Order `< p ^ 3` -/

lemma ab_sup_zpowers {G : Type*} [Group G] (H : Subgroup G) (x : G)
    (hHab : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a)
    (hxH : ∀ a ∈ H, a * x = x * a) :
    ∀ a ∈ H ⊔ Subgroup.zpowers x, ∀ b ∈ H ⊔ Subgroup.zpowers x, a * b = b * a := by
  have hx_zpow : ∀ a ∈ H, ∀ n : ℤ, a * x ^ n = x ^ n * a := fun a ha n =>
    (Commute.zpow_right (hxH a ha) n).eq
  have hcomm_gen : ∀ u ∈ (H : Set G) ∪ (Subgroup.zpowers x : Set G),
      ∀ v ∈ (H : Set G) ∪ (Subgroup.zpowers x : Set G), u * v = v * u := by
    rintro u (hu | ⟨m, rfl⟩) v (hv | ⟨n, rfl⟩)
    · exact hHab u hu v hv
    · exact hx_zpow u hu n
    · exact (hx_zpow v hv m).symm
    · exact (Commute.zpow_zpow_self x m n).eq
  intro a ha b hb
  rw [Subgroup.sup_eq_closure] at ha hb
  refine Subgroup.closure_induction (p := fun u _ => u * b = b * u) ?_ ?_ ?_ ?_ ha
  · intro u hu
    refine Subgroup.closure_induction (p := fun v _ => u * v = v * u) ?_ ?_ ?_ ?_ hb
    · intro v hv; exact hcomm_gen u hu v hv
    · simp
    · intro v1 v2 _ _ hv1 hv2
      calc u * (v1 * v2) = (u * v1) * v2 := by group
        _ = (v1 * u) * v2 := by rw [hv1]
        _ = v1 * (u * v2) := by group
        _ = v1 * (v2 * u) := by rw [hv2]
        _ = v1 * v2 * u := by group
    · intro v _ hv
      calc u * v⁻¹ = v⁻¹ * (v * u) * v⁻¹ := by group
        _ = v⁻¹ * (u * v) * v⁻¹ := by rw [hv]
        _ = v⁻¹ * u := by group
  · simp
  · intro u1 u2 _ _ hu1 hu2
    calc u1 * u2 * b = u1 * (u2 * b) := by group
      _ = u1 * (b * u2) := by rw [hu2]
      _ = (u1 * b) * u2 := by group
      _ = (b * u1) * u2 := by rw [hu1]
      _ = b * (u1 * u2) := by group
  · intro u _ hu
    calc u⁻¹ * b = u⁻¹ * (b * u) * u⁻¹ := by group
      _ = u⁻¹ * (u * b) * u⁻¹ := by rw [hu]
      _ = b * u⁻¹ := by group

lemma card_lt_cube_of_nonabelian_omega {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    {P : Type*} [Group P] [Finite P] (hP : IsPGroup p P)
    (hRank : ∀ E : Subgroup P, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
      (∀ a ∈ E, a ^ p = 1) → Nat.card E < p ^ 3)
    (C : Subgroup P)
    (hComm : ∀ g : P, ∀ c ∈ C, g * c * g⁻¹ * c⁻¹ ∈ C ⊓ Subgroup.centralizer (C : Set P))
    (hNonAb : ¬ omegaSub hp_odd C hComm ≤ Subgroup.centralizer (omegaSub hp_odd C hComm : Set P)) :
    let Ω := omegaSub hp_odd C hComm
    let ZΩ := Ω ⊓ Subgroup.centralizer (Ω : Set P)
    Nat.card ZΩ = p ∧ Nat.card (Ω ⧸ ZΩ.subgroupOf Ω) < p ^ 3 := by
  intro Ω ZΩ
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hΩ_ne : Ω ≠ ⊥ := by
    intro hbot
    apply hNonAb
    change Ω ≤ Subgroup.centralizer (Ω : Set P)
    rw [hbot]
    exact bot_le
  have hΩ_p : IsPGroup p Ω := hP.to_subgroup Ω
  have hZΩ_le_Ω : ZΩ ≤ Ω := inf_le_left
  have hZΩ_ab : ∀ a ∈ ZΩ, ∀ b ∈ ZΩ, a * b = b * a := fun a ha b hb =>
    ((Subgroup.mem_centralizer_iff.mp ha.2) b hb.1).symm
  have hZΩ_ne : ZΩ ≠ ⊥ := by
    have hZ : Subgroup.center Ω ≠ ⊥ := by
      have htop : (⊤ : Subgroup Ω) ≠ ⊥ := by
        intro h
        apply hΩ_ne
        rw [eq_bot_iff]
        intro x hx
        rw [mem_bot]
        have : (⟨x, hx⟩ : Ω) ∈ (⊥ : Subgroup Ω) := h ▸ mem_top _
        exact congrArg Subtype.val (mem_bot.mp this)
      have hinf := normal_inf_center_ne_bot_of_isPGroup hΩ_p htop
      simpa using hinf
    intro hbot
    apply hZ
    rw [eq_bot_iff]
    rintro ⟨x, hx⟩ hxZ
    rw [mem_bot]
    apply Subtype.ext
    have hxZΩ : x ∈ ZΩ := by
      refine ⟨hx, ?_⟩
      change x ∈ Subgroup.centralizer (Ω : Set P)
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      exact congrArg Subtype.val ((Subgroup.mem_center_iff.mp hxZ) ⟨y, hy⟩)
    rw [hbot, mem_bot] at hxZΩ
    exact hxZΩ
  obtain ⟨x0, hx0Ω, hx0nZ⟩ : ∃ x ∈ Ω, x ∉ ZΩ := by
    by_contra h
    push Not at h
    apply hNonAb
    intro x hx
    exact (h x hx).2
  have hcardZΩ : Nat.card ZΩ = p := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (hP.to_subgroup ZΩ)
    rcases k with _ | _ | k
    · exfalso
      rw [pow_zero] at hk
      apply hZΩ_ne
      rw [eq_bot_iff]
      intro x hx
      rw [mem_bot]
      have hsub : Subsingleton ZΩ := (Nat.card_eq_one_iff_unique.mp hk).1
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ZΩ) 1)
    · simpa using hk
    · exfalso
      set E := ZΩ ⊔ Subgroup.zpowers x0
      have hEle : E ≤ Ω := sup_le hZΩ_le_Ω (Subgroup.zpowers_le.mpr hx0Ω)
      have hEab : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a :=
        ab_sup_zpowers ZΩ x0 hZΩ_ab (fun a ha => ((Subgroup.mem_centralizer_iff.mp ha.2) x0 hx0Ω).symm)
      have hElt : Nat.card E < p ^ 3 :=
        hRank E hEab (fun a ha => ((mem_omegaSub hp_odd C hComm).mp (hEle ha)).2)
      have hZ_lt_E : ZΩ < E :=
        lt_iff_le_and_ne.mpr ⟨le_sup_left, fun heq => hx0nZ (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers x0))⟩
      have hZ_lt_card : Nat.card ZΩ < Nat.card E := by
        have := Fintype.ofFinite ZΩ
        have := Fintype.ofFinite E
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hZ_lt_E)
      obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hP.to_subgroup E)
      rw [hk, hm] at hZ_lt_card
      have hm_gt : k + 2 < m := (Nat.pow_lt_pow_iff_right hp_gt1).mp hZ_lt_card
      have h3le : p ^ 3 ≤ p ^ m := Nat.pow_le_pow_right hp_pos (by omega)
      omega
  refine ⟨hcardZΩ, ?_⟩
  by_contra hge
  push Not at hge
  have hZΩ_norm : (ZΩ.subgroupOf Ω).Normal := by
    constructor
    rintro ⟨z, hz⟩ hz' ⟨g, hg⟩
    change g * z * g⁻¹ ∈ ZΩ
    have hcomm : g * z = z * g := (Subgroup.mem_centralizer_iff.mp hz'.2) g hg
    have heq : g * z * g⁻¹ = z := by rw [hcomm]; group
    rwa [heq]
  have hcard_mul : Nat.card (Ω ⧸ ZΩ.subgroupOf Ω) * Nat.card (ZΩ.subgroupOf Ω) = Nat.card Ω := by
    rw [mul_comm]
    exact Subgroup.card_mul_index (ZΩ.subgroupOf Ω)
  have hcard_sub : Nat.card (ZΩ.subgroupOf Ω) = Nat.card ZΩ := by
    refine Nat.card_congr
      { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
        invFun := fun ⟨x, hx⟩ => ⟨⟨x, hZΩ_le_Ω hx⟩, hx⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hcardΩ_ge : p ^ 4 ≤ Nat.card Ω := by
    rw [← hcard_mul, hcard_sub, hcardZΩ, show p ^ 4 = p ^ 3 * p by ring]
    exact Nat.mul_le_mul_right p hge
  have hcomm_in_ZΩ : ∀ y : Ω, x0 * y.1 * x0⁻¹ * y.1⁻¹ ∈ ZΩ := by
    intro y
    have hyC : y.1 ∈ C := ((mem_omegaSub hp_odd C hComm).mp y.2).1
    have hyp : y.1 ^ p = 1 := ((mem_omegaSub hp_odd C hComm).mp y.2).2
    have hx0C : x0 ∈ C := ((mem_omegaSub hp_odd C hComm).mp hx0Ω).1
    have h1 := hComm x0 y.1 hyC
    have hcomm_mem : x0 * y.1 * x0⁻¹ * y.1⁻¹ ∈ Ω := by
      rw [mem_omegaSub]
      refine ⟨h1.1, ?_⟩
      set z := x0 * y.1 * x0⁻¹ * y.1⁻¹
      have hx0z : Commute x0 z := (Subgroup.mem_centralizer_iff.mp h1.2) x0 hx0C
      have hyz : Commute y.1 z := (Subgroup.mem_centralizer_iff.mp h1.2) y.1 hyC
      have hx0y : x0 * y.1 = z * y.1 * x0 := by simp only [z]; group
      have h2 := comm_pow_right_of_central hx0z hyz hx0y p
      rw [hyp, mul_one, mul_one] at h2
      exact mul_right_cancel (b := x0) (by simpa [one_mul] using h2.symm)
    refine ⟨hcomm_mem, ?_⟩
    change x0 * y.1 * x0⁻¹ * y.1⁻¹ ∈ Subgroup.centralizer (Ω : Set P)
    rw [Subgroup.mem_centralizer_iff]
    intro u hu
    exact (Subgroup.mem_centralizer_iff.mp h1.2) u ((mem_omegaSub hp_odd C hComm).mp hu).1
  let φ : Ω →* ZΩ :=
    { toFun := fun y => ⟨x0 * y.1 * x0⁻¹ * y.1⁻¹, hcomm_in_ZΩ y⟩
      map_one' := by ext; simp
      map_mul' := fun y1 y2 => by
        ext
        show x0 * (y1.1 * y2.1) * x0⁻¹ * (y1.1 * y2.1)⁻¹ =
          (x0 * y1.1 * x0⁻¹ * y1.1⁻¹) * (x0 * y2.1 * x0⁻¹ * y2.1⁻¹)
        have hstep : x0 * (y1.1 * y2.1) * x0⁻¹ * (y1.1 * y2.1)⁻¹ =
            (x0 * y1.1 * x0⁻¹ * y1.1⁻¹) * (y1.1 * (x0 * y2.1 * x0⁻¹ * y2.1⁻¹) * y1.1⁻¹) := by group
        rw [hstep]
        have hcy : y1.1 * (x0 * y2.1 * x0⁻¹ * y2.1⁻¹) = (x0 * y2.1 * x0⁻¹ * y2.1⁻¹) * y1.1 :=
          (Subgroup.mem_centralizer_iff.mp (hcomm_in_ZΩ y2).2) y1.1 y1.2
        calc (x0 * y1.1 * x0⁻¹ * y1.1⁻¹) * (y1.1 * (x0 * y2.1 * x0⁻¹ * y2.1⁻¹) * y1.1⁻¹)
            = (x0 * y1.1 * x0⁻¹ * y1.1⁻¹) * ((x0 * y2.1 * x0⁻¹ * y2.1⁻¹) * y1.1 * y1.1⁻¹) := by rw [hcy]
          _ = (x0 * y1.1 * x0⁻¹ * y1.1⁻¹) * (x0 * y2.1 * x0⁻¹ * y2.1⁻¹) := by group }
  have hker_card_ge : p ^ 3 ≤ Nat.card φ.ker := by
    have h1 : Nat.card (Ω ⧸ φ.ker) * Nat.card φ.ker = Nat.card Ω := by
      rw [mul_comm]; exact Subgroup.card_mul_index φ.ker
    have h2 : Nat.card (Ω ⧸ φ.ker) = Nat.card φ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    have h3 : Nat.card φ.range ≤ p := by
      rw [← hcardZΩ]
      exact Subgroup.card_le_card_group φ.range
    rw [h2] at h1
    nlinarith [show p ^ 4 = p * p ^ 3 by ring]
  set K := ZΩ ⊔ Subgroup.zpowers x0
  have hKleΩ : K ≤ Ω := sup_le hZΩ_le_Ω (Subgroup.zpowers_le.mpr hx0Ω)
  have hKab : ∀ a ∈ K, ∀ b ∈ K, a * b = b * a :=
    ab_sup_zpowers ZΩ x0 hZΩ_ab (fun a ha => ((Subgroup.mem_centralizer_iff.mp ha.2) x0 hx0Ω).symm)
  have hKcard : Nat.card K = p ^ 2 := by
    have hKlt : Nat.card K < p ^ 3 :=
      hRank K hKab (fun a ha => ((mem_omegaSub hp_odd C hComm).mp (hKleΩ ha)).2)
    have hZ_lt_K : ZΩ < K :=
      lt_iff_le_and_ne.mpr ⟨le_sup_left, fun heq => hx0nZ (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers x0))⟩
    have hZ_lt_card : Nat.card ZΩ < Nat.card K := by
      have := Fintype.ofFinite ZΩ
      have := Fintype.ofFinite K
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hZ_lt_K)
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hP.to_subgroup K)
    rw [hcardZΩ, hm] at hZ_lt_card
    rw [hm] at hKlt
    have hm1 : 1 < m := (Nat.pow_lt_pow_iff_right hp_gt1).mp (by simpa using hZ_lt_card)
    have hm3 : m < 3 := (Nat.pow_lt_pow_iff_right hp_gt1).mp hKlt
    have hm2 : m = 2 := by omega
    rw [hm, hm2]
  set M := φ.ker.map Ω.subtype
  have hMcard : Nat.card M = Nat.card φ.ker :=
    Nat.card_congr (Equiv.ofBijective (fun x : φ.ker => (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : M))
      ⟨fun a b hab => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hab)),
       fun ⟨_, ⟨y, hy, rfl⟩⟩ => ⟨⟨y, hy⟩, rfl⟩⟩).symm
  have hKleM : K ≤ M := by
    refine sup_le ?_ (Subgroup.zpowers_le.mpr ?_)
    · intro z hz
      refine ⟨⟨z, hZΩ_le_Ω hz⟩, ?_, rfl⟩
      show φ ⟨z, hZΩ_le_Ω hz⟩ = 1
      ext
      show x0 * z * x0⁻¹ * z⁻¹ = 1
      have hxz : x0 * z = z * x0 := (Subgroup.mem_centralizer_iff.mp hz.2) x0 hx0Ω
      rw [hxz]; group
    · refine ⟨⟨x0, hx0Ω⟩, ?_, rfl⟩
      show φ ⟨x0, hx0Ω⟩ = 1
      ext
      show x0 * x0 * x0⁻¹ * x0⁻¹ = 1
      group
  obtain ⟨y0, hy0M, hy0nK⟩ : ∃ y ∈ M, y ∉ K := by
    by_contra h
    push Not at h
    have hMleK : M ≤ K := h
    have hcard_le : Nat.card M ≤ Nat.card K := by
      have := Fintype.ofFinite M
      have := Fintype.ofFinite K
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Set.card_le_card hMleK
    rw [hMcard, hKcard] at hcard_le
    have hlt : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp_gt1 (by norm_num)
    omega
  obtain ⟨⟨y0', hy0Ω⟩, hy0ker, rfl⟩ := hy0M
  have hy0_comm_x0 : x0 * y0' = y0' * x0 := by
    have h1 : x0 * y0' * x0⁻¹ * y0'⁻¹ = 1 := congrArg Subtype.val hy0ker
    calc x0 * y0' = (x0 * y0' * x0⁻¹ * y0'⁻¹) * y0' * x0 := by group
      _ = 1 * y0' * x0 := by rw [h1]
      _ = y0' * x0 := by group
  have hy0_comm_K : ∀ a ∈ K, a * y0' = y0' * a := by
    intro a ha
    rw [show K = Subgroup.closure ((ZΩ : Set P) ∪ (Subgroup.zpowers x0 : Set P)) from
      Subgroup.sup_eq_closure ZΩ (Subgroup.zpowers x0)] at ha
    refine Subgroup.closure_induction (p := fun u _ => u * y0' = y0' * u) ?_ ?_ ?_ ?_ ha
    · rintro u (hu | ⟨m, rfl⟩)
      · exact ((Subgroup.mem_centralizer_iff.mp hu.2) y0' hy0Ω).symm
      · exact (Commute.zpow_left hy0_comm_x0 m).eq
    · simp
    · intro u v _ _ hu hv
      calc u * v * y0' = u * (v * y0') := by group
        _ = u * (y0' * v) := by rw [hv]
        _ = (u * y0') * v := by group
        _ = (y0' * u) * v := by rw [hu]
        _ = y0' * (u * v) := by group
    · intro u _ hu
      calc u⁻¹ * y0' = u⁻¹ * (y0' * u) * u⁻¹ := by group
        _ = u⁻¹ * (u * y0') * u⁻¹ := by rw [hu]
        _ = y0' * u⁻¹ := by group
  set E := K ⊔ Subgroup.zpowers y0'
  have hEleΩ : E ≤ Ω := sup_le hKleΩ (Subgroup.zpowers_le.mpr hy0Ω)
  have hEab : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a := ab_sup_zpowers K y0' hKab hy0_comm_K
  have hElt : Nat.card E < p ^ 3 :=
    hRank E hEab (fun a ha => ((mem_omegaSub hp_odd C hComm).mp (hEleΩ ha)).2)
  have hK_lt_E : K < E :=
    lt_iff_le_and_ne.mpr ⟨le_sup_left, fun heq => hy0nK (heq ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers y0'))⟩
  have hK_lt_card : Nat.card K < Nat.card E := by
    have := Fintype.ofFinite K
    have := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hK_lt_E)
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hP.to_subgroup E)
  rw [hKcard, hm] at hK_lt_card
  rw [hm] at hElt
  have hm_gt : 2 < m := (Nat.pow_lt_pow_iff_right hp_gt1).mp hK_lt_card
  have hm_lt : m < 3 := (Nat.pow_lt_pow_iff_right hp_gt1).mp hElt
  omega

end OMA.Green5R2H1


namespace OMA.Green5R2H1.GL2
open Matrix

lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp_odd : Odd p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
  have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp2 : p = 2 := le_antisymm hle hge
  subst hp2
  rcases hp_odd with ⟨k, hk⟩
  omega

lemma hom_to_intUnits_eq_one_of_odd {G : Type*} [Group G] [Finite G]
    (hG : Odd (Nat.card G)) (f : G →* ℤˣ) (x : G) : f x = 1 := by
  have hpow : (f x) ^ Nat.card G = 1 := by
    have := Fintype.ofFinite G
    rw [← map_pow, Nat.card_eq_fintype_card, pow_card_eq_one, map_one]
  rcases Int.units_eq_one_or (f x) with h | h
  · exact h
  · rw [h] at hpow
    rcases hG with ⟨k, hk⟩
    rw [hk] at hpow
    have : (-1 : ℤˣ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [this] at hpow
    exact absurd hpow (by decide)

lemma smul_one_mulVec {K : Type*} [Field K] (c : K) (v : Fin 2 → K) :
    (c • (1 : Matrix (Fin 2) (Fin 2) K)).mulVec v = c • v := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]

lemma comm_eq_lin_comb {K : Type*} [Field K] (a m : Matrix (Fin 2) (Fin 2) K)
    (hns : ¬ ∃ c : K, a = c • 1) (hcomm : m * a = a * m) :
    ∃ c0 c1 : K, m = c0 • (1 : Matrix (Fin 2) (Fin 2) K) + c1 • a := by
  have e00 : (m * a) 0 0 = (a * m) 0 0 := congrFun (congrFun hcomm 0) 0
  have e01 : (m * a) 0 1 = (a * m) 0 1 := congrFun (congrFun hcomm 0) 1
  have e10 : (m * a) 1 0 = (a * m) 1 0 := congrFun (congrFun hcomm 1) 0
  have e11 : (m * a) 1 1 = (a * m) 1 1 := congrFun (congrFun hcomm 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e00 e01 e10 e11
  by_cases h01 : a 0 1 ≠ 0
  · refine ⟨m 1 1 - (m 0 1 / a 0 1) * a 1 1, m 0 1 / a 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.zero_eta, Fin.mk_one, ite_true, ite_false, mul_one, mul_zero,
      Fin.isValue, zero_ne_one, one_ne_zero, zero_add]
    · field_simp [h01]; linear_combination e01
    · field_simp [h01]
    · field_simp [h01]; linear_combination -e00
    · ring
  · push Not at h01
    by_cases h10 : a 1 0 ≠ 0
    · refine ⟨m 0 0 - (m 1 0 / a 1 0) * a 0 0, m 1 0 / a 1 0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.zero_eta, Fin.mk_one, ite_true, ite_false, mul_one, mul_zero,
        Fin.isValue, zero_ne_one, one_ne_zero, zero_add]
      · ring
      · rw [h01] at e00 ⊢; field_simp [h10]; linear_combination e00
      · field_simp [h10]
      · field_simp [h10]; linear_combination e10
    · push Not at h10
      have hdiag : a 0 0 ≠ a 1 1 := by
        intro heq
        apply hns
        refine ⟨a 0 0, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h01, h10, heq]
      have hsub : a 0 0 - a 1 1 ≠ 0 := sub_ne_zero.mpr hdiag
      have hm01 : m 0 1 = 0 := by
        rw [h01] at e01
        have : m 0 1 * (a 1 1 - a 0 0) = 0 := by linear_combination e01
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exact absurd (sub_eq_zero.mp h).symm hdiag
      have hm10 : m 1 0 = 0 := by
        rw [h10] at e10
        have : m 1 0 * (a 0 0 - a 1 1) = 0 := by linear_combination e10
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exact absurd h hsub
      refine ⟨(m 1 1 * a 0 0 - m 0 0 * a 1 1) / (a 0 0 - a 1 1),
        (m 0 0 - m 1 1) / (a 0 0 - a 1 1), ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.zero_eta, Fin.mk_one, ite_true, ite_false, mul_one, mul_zero,
        Fin.isValue, zero_ne_one, one_ne_zero, zero_add]
      · field_simp [hsub]; ring
      · rw [h01, hm01]; ring
      · rw [h10, hm10]; ring
      · field_simp [hsub]; ring

lemma disc_ne_zero_of_no_eigenvec {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (a : Matrix (Fin 2) (Fin 2) K)
    (hno : ∀ v : Fin 2 → K, v ≠ 0 → ∀ c : K, a.mulVec v ≠ c • v) :
    a.trace ^ 2 - 4 * a.det ≠ 0 := by
  intro hdisc
  set t := a.trace / 2
  have ht2 : 2 * t = a.trace := mul_div_cancel₀ a.trace h2
  have hdet0 : (a - t • (1 : Matrix (Fin 2) (Fin 2) K)).det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.isValue, ite_true, ite_false, mul_one, mul_zero, sub_zero, zero_ne_one, one_ne_zero]
    rw [Matrix.trace_fin_two] at hdisc ht2
    rw [Matrix.det_fin_two] at hdisc
    have h4 : (2 * t) ^ 2 = (a 0 0 + a 1 1) ^ 2 := by rw [ht2]
    have h4' : 4 * (t ^ 2 - t * (a 0 0 + a 1 1) + (a 0 0 * a 1 1 - a 0 1 * a 1 0)) = 0 := by
      linear_combination -hdisc + h4 - 2 * (a 0 0 + a 1 1) * ht2
    have h4ne : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    have hq : t ^ 2 - t * (a 0 0 + a 1 1) + (a 0 0 * a 1 1 - a 0 1 * a 1 0) = 0 :=
      (mul_eq_zero.mp h4').resolve_left h4ne
    linear_combination hq
  set b := a - t • (1 : Matrix (Fin 2) (Fin 2) K)
  have hb_mul : ∀ v : Fin 2 → K, b.mulVec v = 0 → a.mulVec v = t • v := by
    intro v hv
    change (a - t • (1 : Matrix (Fin 2) (Fin 2) K)).mulVec v = 0 at hv
    rw [Matrix.sub_mulVec, smul_one_mulVec] at hv
    exact sub_eq_zero.mp hv
  rw [Matrix.det_fin_two] at hdet0
  by_cases h0 : b 0 0 = 0 ∧ b 0 1 = 0
  · by_cases h1 : b 1 0 = 0 ∧ b 1 1 = 0
    · apply hno ![1, 0] (by intro h; have := congrFun h 0; simp at this) t
      apply hb_mul
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2, h1.1, h1.2]
    · apply hno ![b 1 1, -b 1 0]
      · intro h
        apply h1
        have h'0 := congrFun h 0
        have h'1 := congrFun h 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
          neg_eq_zero] at h'0 h'1
        exact ⟨h'1, h'0⟩
      · apply hb_mul
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2]
        ring
  · apply hno ![b 0 1, -b 0 0]
    · intro h
      apply h0
      have h'0 := congrFun h 0
      have h'1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply,
        neg_eq_zero] at h'0 h'1
      exact ⟨h'1, h'0⟩
    · apply hb_mul
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · ring
      · linear_combination -hdet0

lemma exists_gl_first_col {K : Type*} [Field K] {v : Fin 2 → K} (hv : v ≠ 0) :
    ∃ P : GL (Fin 2) K, P.1.mulVec ![1, 0] = v := by
  by_cases h0 : v 0 ≠ 0
  · let M : Matrix (Fin 2) (Fin 2) K := ![![v 0, 0], ![v 1, 1]]
    have hdet : M.det ≠ 0 := by
      rw [Matrix.det_fin_two]; simp [M, h0]
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, ?_⟩
    change M.mulVec ![1, 0] = v
    ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · push Not at h0
    have h1 : v 1 ≠ 0 := by
      intro h1
      apply hv
      ext i; fin_cases i <;> simp [h0, h1]
    let M : Matrix (Fin 2) (Fin 2) K := ![![v 0, 1], ![v 1, 0]]
    have hdet : M.det ≠ 0 := by
      rw [Matrix.det_fin_two]; simp [M, h0, h1]
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, ?_⟩
    change M.mulVec ![1, 0] = v
    ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma isPGroup_commutator_of_upperTri {p : ℕ} [Fact p.Prime]
    (X : Subgroup (GL (Fin 2) (ZMod p)))
    (hU : ∀ g ∈ X, g.1 1 0 = 0) :
    IsPGroup p (_root_.commutator X) := by
  have hdiag : ∀ g ∈ X, g.1 0 0 ≠ 0 ∧ g.1 1 1 ≠ 0 := by
    intro g hg
    have hdet : g.1.det ≠ 0 := Units.ne_zero (Matrix.GeneralLinearGroup.det g)
    rw [Matrix.det_fin_two, hU g hg, mul_zero, sub_zero] at hdet
    exact mul_ne_zero_iff.mp hdet
  let φ : X →* (ZMod p)ˣ × (ZMod p)ˣ :=
    { toFun := fun g =>
        (Units.mk0 (g.1.1 0 0) (hdiag g.1 g.2).1, Units.mk0 (g.1.1 1 1) (hdiag g.1 g.2).2)
      map_one' := by ext <;> simp
      map_mul' := fun g h => by
        ext
        · change (g.1.1 * h.1.1) 0 0 = g.1.1 0 0 * h.1.1 0 0
          simp [Matrix.mul_apply, Fin.sum_univ_two, hU h.1 h.2]
        · change (g.1.1 * h.1.1) 1 1 = g.1.1 1 1 * h.1.1 1 1
          simp [Matrix.mul_apply, Fin.sum_univ_two, hU g.1 g.2] }
  have hcomm_le : _root_.commutator X ≤ φ.ker := by
    change ⁅(⊤ : Subgroup X), ⊤⁆ ≤ φ.ker
    rw [Subgroup.commutator_le]
    intro a _ b _
    change φ (a * b * a⁻¹ * b⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    rw [mul_comm (φ a) (φ b)]
    group
  intro ⟨x, hx⟩
  have hxker : x ∈ φ.ker := hcomm_le hx
  have hx00 : x.1.1 0 0 = 1 := congrArg (fun u => (u.1 : ZMod p)) hxker
  have hx11 : x.1.1 1 1 = 1 := congrArg (fun u => (u.2 : ZMod p)) hxker
  have hx10 : x.1.1 1 0 = 0 := hU x.1 x.2
  refine ⟨1, ?_⟩
  rw [pow_one]
  apply Subtype.ext; apply Subtype.ext; apply Units.ext
  change (x.1.1) ^ p = 1
  have hpow : ∀ k : ℕ, (x.1.1) ^ k = !![1, (k : ZMod p) * x.1.1 0 1; 0, 1] := by
    intro k
    induction k with
    | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hx00, hx11, hx10]
      ring
  rw [hpow p, ZMod.natCast_self, zero_mul]
  ext i j; fin_cases i <;> fin_cases j <;> simp

lemma upper_scalar_pow {K : Type*} [CommRing K] (c d : K) :
    ∀ k : ℕ, (!![c, d; 0, c] : Matrix (Fin 2) (Fin 2) K) ^ k =
      !![c ^ k, (k : K) * c ^ (k - 1) * d; 0, c ^ k] := by
  intro k
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · rw [pow_succ]
    · cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [pow_succ]
        ring
    · rw [pow_succ]

lemma gl2_case_scalar_ab {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (X A : Subgroup (GL (Fin 2) (ZMod p))) [Group.IsSolvable X]
    (hXodd : Odd (Nat.card X))
    (hAleX : A ≤ X) (hAnorm : ∀ g ∈ X, ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (hAmax : ∀ B : Subgroup (GL (Fin 2) (ZMod p)),
      B ≤ X → (∀ g ∈ X, ∀ b ∈ B, g * b * g⁻¹ ∈ B) → (∀ b1 ∈ B, ∀ b2 ∈ B, b1 * b2 = b2 * b1) →
      Nat.card B ≤ Nat.card A)
    (hAscalar : ∀ a ∈ A, ∃ c : ZMod p, a.1 = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    X ≤ A := by
  classical
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp_odd
  by_contra hXA
  set A' : Subgroup X := A.subgroupOf X
  have hA'norm : A'.Normal := by
    constructor
    rintro ⟨a, haX⟩ ha' ⟨g, hgX⟩
    exact hAnorm g hgX a ha'
  set π := QuotientGroup.mk' A'
  have hnt : Nontrivial (X ⧸ A') := by
    obtain ⟨x, hxX, hxnA⟩ : ∃ x ∈ X, x ∉ A := by
      by_contra h; push Not at h; exact hXA h
    refine ⟨⟨π ⟨x, hxX⟩, 1, fun h => ?_⟩⟩
    exact hxnA ((QuotientGroup.eq_one_iff (⟨x, hxX⟩ : X)).mp h)
  have h0 : derivedSeries (X ⧸ A') 0 ≠ ⊥ := by
    rw [derivedSeries_zero]
    intro h
    obtain ⟨x, y, hxy⟩ := hnt
    have hx : x ∈ (⊥ : Subgroup (X ⧸ A')) := h ▸ mem_top x
    have hy : y ∈ (⊥ : Subgroup (X ⧸ A')) := h ▸ mem_top y
    simp only [mem_bot] at hx hy
    exact hxy (hx.trans hy.symm)
  obtain ⟨k, hk⟩ := (inferInstance : Group.IsSolvable (X ⧸ A')).solvable
  have hex : ∃ n, derivedSeries (X ⧸ A') n = ⊥ := ⟨k, hk⟩
  obtain ⟨m, hm_eq, hm_min⟩ :
      ∃ m, derivedSeries (X ⧸ A') m = ⊥ ∧ ∀ j < m, derivedSeries (X ⧸ A') j ≠ ⊥ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact absurd (h ▸ hm_eq) h0
    · exact h
  have hprev_ne : derivedSeries (X ⧸ A') (m - 1) ≠ ⊥ :=
    hm_min (m - 1) (Nat.sub_lt hm_pos Nat.one_pos)
  set B₀ : Subgroup (X ⧸ A') := derivedSeries (X ⧸ A') (m - 1)
  have hB₀norm : B₀.Normal := inferInstance
  have hB₀ab : ∀ u ∈ B₀, ∀ w ∈ B₀, u * w = w * u := by
    intro u hu w hw
    have hcomm : ⁅u, w⁆ ∈ derivedSeries (X ⧸ A') m := by
      rw [show m = (m - 1) + 1 from (Nat.sub_add_cancel hm_pos).symm, derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator hu hw
    rw [hm_eq, mem_bot, commutatorElement_def] at hcomm
    calc u * w = (u * w * u⁻¹ * w⁻¹) * w * u := by group
      _ = 1 * w * u := by rw [hcomm]
      _ = w * u := by group
  set B' : Subgroup X := B₀.comap π
  set B : Subgroup (GL (Fin 2) (ZMod p)) := B'.map X.subtype
  have hBleX : B ≤ X := Subgroup.map_subtype_le B'
  have hAleB : A ≤ B := by
    intro a ha
    refine ⟨⟨a, hAleX ha⟩, ?_, rfl⟩
    change π ⟨a, hAleX ha⟩ ∈ B₀
    have h1 : π ⟨a, hAleX ha⟩ = 1 :=
      (QuotientGroup.eq_one_iff (⟨a, hAleX ha⟩ : X)).mpr ha
    rw [h1]
    exact B₀.one_mem
  have hBnorm : ∀ g ∈ X, ∀ b ∈ B, g * b * g⁻¹ ∈ B := by
    intro g hg b hb
    rw [Subgroup.mem_map] at hb ⊢
    rcases hb with ⟨bX, hbX, rfl⟩
    let gX : X := ⟨g, hg⟩
    refine ⟨gX * bX * gX⁻¹, ?_, ?_⟩
    · change π (gX * bX * gX⁻¹) ∈ B₀
      rw [map_mul, map_mul, map_inv]
      exact hB₀norm.conj_mem _ hbX _
    · simp only [Subgroup.coe_subtype, Subgroup.coe_mul, InvMemClass.coe_inv, gX]
  have hBab : ∀ b1 ∈ B, ∀ b2 ∈ B, b1 * b2 = b2 * b1 := by
    rintro _ ⟨b1, hb1, rfl⟩ _ ⟨b2, hb2, rfl⟩
    have hcommA : (b1 * b2 * b1⁻¹ * b2⁻¹ : X) ∈ A' := by
      rw [← QuotientGroup.eq_one_iff]
      change π (b1 * b2 * b1⁻¹ * b2⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      have h1 : π b1 * π b2 = π b2 * π b1 := hB₀ab (π b1) hb1 (π b2) hb2
      rw [h1]
      group
    obtain ⟨c, hc⟩ := hAscalar (b1 * b2 * b1⁻¹ * b2⁻¹ : X).1 hcommA
    have hdet1 : (b1.1 * b2.1 * b1.1⁻¹ * b2.1⁻¹).1.det = 1 := by
      have h1 : Matrix.GeneralLinearGroup.det (b1.1 * b2.1 * b1.1⁻¹ * b2.1⁻¹) = 1 := by
        simp only [map_mul, map_inv]
        rw [mul_comm (Matrix.GeneralLinearGroup.det b1.1)]
        group
      exact congrArg Units.val h1
    have hc2 : c ^ 2 = 1 := by
      have hc' : (b1.1 * b2.1 * b1.1⁻¹ * b2.1⁻¹).1 = c • 1 := hc
      rw [hc', Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet1
      exact hdet1
    have hc_eq : c = 1 := by
      rcases sq_eq_one_iff.mp hc2 with rfl | rfl
      · rfl
      · exfalso
        set u : X := b1 * b2 * b1⁻¹ * b2⁻¹
        have hu_sq : u ^ 2 = 1 := by
          apply Subtype.ext; apply Units.ext
          change u.1.1 ^ 2 = 1
          have hu1 : u.1.1 = (-1 : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := hc
          rw [hu1, sq, smul_mul_smul_comm, mul_one]
          simp
        have hu_ne : u ≠ 1 := by
          intro hu1
          have h1 : u.1.1 = 1 := congrArg (fun z : X => z.1.1) hu1
          rw [hc] at h1
          have h00 := congrFun (congrFun h1 0) 0
          simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
          exact h2 (by linear_combination -h00)
        have hpow_odd : u ^ Nat.card X = 1 := by
          have := Fintype.ofFinite X
          rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
        rcases hXodd with ⟨r, hr⟩
        rw [hr, pow_succ, pow_mul, hu_sq, one_pow, one_mul] at hpow_odd
        exact hu_ne hpow_odd
    have hcomm1 : b1.1 * b2.1 * b1.1⁻¹ * b2.1⁻¹ = 1 := by
      apply Units.ext
      change (b1.1 * b2.1 * b1.1⁻¹ * b2.1⁻¹).1 = 1
      have hc' : (b1.1 * b2.1 * b1.1⁻¹ * b2.1⁻¹).1 = c • 1 := hc
      rw [hc', hc_eq, one_smul]
    calc b1.1 * b2.1 = (b1.1 * b2.1 * b1.1⁻¹ * b2.1⁻¹) * b2.1 * b1.1 := by group
      _ = 1 * b2.1 * b1.1 := by rw [hcomm1]
      _ = b2.1 * b1.1 := by group
  have hAltB : A < B := by
    rw [lt_iff_le_and_ne]
    refine ⟨hAleB, fun heq => ?_⟩
    apply hprev_ne
    rw [eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective A' q
    have hxB : x.1 ∈ B := ⟨x, hq, rfl⟩
    have hxA : x.1 ∈ A := heq ▸ hxB
    rw [mem_bot]
    exact (QuotientGroup.eq_one_iff x).mpr hxA
  have hcard_lt : Nat.card A < Nat.card B := by
    have := Fintype.ofFinite A
    have := Fintype.ofFinite B
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hAltB)
  have hle := hAmax B hBleX hBnorm hBab
  omega

lemma gl2_case_upper_nonscalar {p : ℕ} [Fact p.Prime]
    (X' A' : Subgroup (GL (Fin 2) (ZMod p)))
    (hX'odd : Odd (Nat.card X'))
    (hA'_upper : ∀ u ∈ A', u.1 1 0 = 0)
    (hA'_norm : ∀ g ∈ X', ∀ u ∈ A', g * u * g⁻¹ ∈ A')
    (hA'_ab : ∀ u ∈ A', ∀ w ∈ A', u * w = w * u)
    (a' : GL (Fin 2) (ZMod p)) (ha'A : a' ∈ A')
    (ha'_ns : ¬ ∃ c : ZMod p, a'.1 = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    ∃ w : Fin 2 → ZMod p, w ≠ 0 ∧ ∀ g ∈ X', ∃ c : ZMod p, g.1.mulVec w = c • w := by
  classical
  have ha'10 : a'.1 1 0 = 0 := hA'_upper a' ha'A
  by_cases hdiag_eq : a'.1 0 0 = a'.1 1 1
  · have ha'01 : a'.1 0 1 ≠ 0 := by
      intro h01
      apply ha'_ns
      refine ⟨a'.1 0 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha'10, h01, hdiag_eq]
    have hA'_diag : ∀ u ∈ A', u.1 0 0 = u.1 1 1 := by
      intro u hu
      have hcomm : u.1 * a'.1 = a'.1 * u.1 := congrArg Units.val (hA'_ab u hu a' ha'A)
      have e01 := congrFun (congrFun hcomm 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hdiag_eq] at e01
      have : (u.1 0 0 - u.1 1 1) * a'.1 0 1 = 0 := by linear_combination e01
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right ha'01)
    set b := a' ^ (p - 1)
    have hbA' : b ∈ A' := A'.pow_mem ha'A (p - 1)
    have ha'00_ne : a'.1 0 0 ≠ 0 := by
      have hdet : a'.1.det ≠ 0 := Units.ne_zero (Matrix.GeneralLinearGroup.det a')
      rw [Matrix.det_fin_two, ha'10, ← hdiag_eq] at hdet
      intro h0; rw [h0] at hdet; simp at hdet
    have ha'_mat : a'.1 = !![a'.1 0 0, a'.1 0 1; 0, a'.1 0 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha'10, hdiag_eq]
    have hb_mat : b.1 = !![1, ((p - 1 : ℕ) : ZMod p) * (a'.1 0 0) ^ (p - 2) * a'.1 0 1; 0, 1] := by
      have h1 : b.1 = a'.1 ^ (p - 1) := rfl
      rw [h1]
      conv_lhs => rw [ha'_mat]
      rw [upper_scalar_pow]
      have hfermat : (a'.1 0 0) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha'00_ne
      rw [hfermat, show p - 1 - 1 = p - 2 by omega]
    have hb01_ne : b.1 0 1 ≠ 0 := by
      rw [hb_mat]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hp1_ne : ((p - 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h
        have hdvd : p ∣ p - 1 := (ZMod.natCast_eq_zero_iff (p - 1) p).mp h
        have hp1_pos : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
        have hle := Nat.le_of_dvd hp1_pos hdvd
        omega
      exact mul_ne_zero (mul_ne_zero hp1_ne (pow_ne_zero _ ha'00_ne)) ha'01
    have hbp : b ^ p = 1 := by
      apply Units.ext
      change b.1 ^ p = 1
      rw [hb_mat, upper_scalar_pow]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    refine ⟨![1, 0], by intro h; have := congrFun h 0; simp at this, fun g hg => ?_⟩
    set u := g⁻¹ * b * g
    have huA' : u ∈ A' := by
      have := hA'_norm g⁻¹ (X'.inv_mem hg) b hbA'
      simpa [u] using this
    have hup : u ^ p = 1 := by
      have h1 : (g⁻¹ * b * g) ^ p = g⁻¹ * b ^ p * g := by
        simpa [MulAut.conj_apply] using (map_pow (MulAut.conj g⁻¹) b p).symm
      rw [show u = g⁻¹ * b * g from rfl, h1, hbp]; group
    have hu_mat : u.1 = !![u.1 0 0, u.1 0 1; 0, u.1 0 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hA'_upper u huA', hA'_diag u huA']
    have hu00 : u.1 0 0 = 1 := by
      have h1 : (u.1 ^ p) 0 0 = 1 := by
        have hup' : u.1 ^ p = 1 := congrArg Units.val hup
        rw [hup']; simp
      conv_lhs at h1 => rw [hu_mat, upper_scalar_pow]
      simp only [Matrix.of_apply, Matrix.cons_val_zero] at h1
      simpa [ZMod.pow_card] using h1
    have hu_fix : u.1.mulVec ![1, 0] = ![1, 0] := by
      rw [hu_mat]
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu00]
    have hb_fix : b.1.mulVec (g.1.mulVec ![1, 0]) = g.1.mulVec ![1, 0] := by
      have h1 := congrArg (g.1.mulVec) hu_fix
      change g.1.mulVec ((g⁻¹.1 * b.1 * g.1).mulVec ![1, 0]) = g.1.mulVec ![1, 0] at h1
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        show g.1 * g⁻¹.1 = 1 from Units.mul_inv g, Matrix.one_mul,
        ← Matrix.mulVec_mulVec] at h1
      exact h1
    have h0 := congrFun hb_fix 0
    conv_lhs at h0 => rw [hb_mat]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, add_zero, one_mul] at h0
    have hmul0 : ((p - 1 : ℕ) : ZMod p) * (a'.1 0 0) ^ (p - 2) * a'.1 0 1 * g.1 1 0 = 0 := by
      linear_combination h0
    have hb01_eq : ((p - 1 : ℕ) : ZMod p) * (a'.1 0 0) ^ (p - 2) * a'.1 0 1 = b.1 0 1 := by
      rw [hb_mat]; simp
    rw [hb01_eq] at hmul0
    have hg10 : g.1 1 0 = 0 := (mul_eq_zero.mp hmul0).resolve_left hb01_ne
    refine ⟨g.1 0 0, ?_⟩
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg10]
  · set l1 := a'.1 0 0
    set l2 := a'.1 1 1
    set r := a'.1 0 1
    have hdiff : l2 - l1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hdiag_eq)
    let Qmat : Matrix (Fin 2) (Fin 2) (ZMod p) := !![1, r; 0, l2 - l1]
    have hQdet : Qmat.det ≠ 0 := by rw [Matrix.det_fin_two]; simp [Qmat, hdiff]
    obtain ⟨Q, hQval⟩ : ∃ Q : GL (Fin 2) (ZMod p), Q.1 = Qmat :=
      ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero Qmat hQdet, rfl⟩
    let conjQ : GL (Fin 2) (ZMod p) ≃* GL (Fin 2) (ZMod p) := MulAut.conj Q⁻¹
    let X2 := X'.map conjQ.toMonoidHom
    let A2 := A'.map conjQ.toMonoidHom
    set a2 := conjQ a'
    have ha2_diag : a2.1 = !![l1, 0; 0, l2] := by
      have h1 : Q.1 * !![l1, 0; 0, l2] = a'.1 * Q.1 := by
        rw [hQval]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Qmat, Matrix.mul_apply, Fin.sum_univ_two, ha'10, l1, l2, r] <;> ring
      change Q⁻¹.1 * a'.1 * Q.1 = !![l1, 0; 0, l2]
      rw [Matrix.mul_assoc, ← h1, ← Matrix.mul_assoc,
        show Q⁻¹.1 * Q.1 = 1 from Units.inv_mul Q, Matrix.one_mul]
    have hA2_diag : ∀ u ∈ A2, u.1 0 1 = 0 ∧ u.1 1 0 = 0 := by
      rintro _ ⟨u, hu, rfl⟩
      have hcomm : (conjQ u).1 * a2.1 = a2.1 * (conjQ u).1 := by
        have h := congrArg (fun z => (conjQ z).1) (hA'_ab u hu a' ha'A)
        simpa [a2, map_mul] using h
      have e01 := congrFun (congrFun hcomm 0) 1
      have e10 := congrFun (congrFun hcomm 1) 0
      rw [ha2_diag] at e01 e10
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, zero_mul, add_zero, zero_add] at e01 e10
      constructor
      · have : (conjQ u).1 0 1 * (l2 - l1) = 0 := by linear_combination e01
        exact (mul_eq_zero.mp this).resolve_right hdiff
      · have : (conjQ u).1 1 0 * (l2 - l1) = 0 := by linear_combination -e10
        exact (mul_eq_zero.mp this).resolve_right hdiff
    have hX2_dich : ∀ g ∈ X2, (g.1 0 1 = 0 ∧ g.1 1 0 = 0) ∨ (g.1 0 0 = 0 ∧ g.1 1 1 = 0) := by
      rintro _ ⟨g, hg, rfl⟩
      set y := conjQ g * a2 * (conjQ g)⁻¹
      have hyA2 : y ∈ A2 := by
        refine ⟨g * a' * g⁻¹, hA'_norm g hg a' ha'A, ?_⟩
        simp [y, a2, map_mul, map_inv]
      have ⟨hy01, hy10⟩ := hA2_diag y hyA2
      have htr : y.1.trace = a2.1.trace := by
        change ((conjQ g).1 * a2.1 * (conjQ g)⁻¹.1).trace = a2.1.trace
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          show (conjQ g)⁻¹.1 * (conjQ g).1 = 1 from Units.inv_mul _, Matrix.one_mul]
      have hdet : y.1.det = a2.1.det := by
        change ((conjQ g).1 * a2.1 * (conjQ g)⁻¹.1).det = a2.1.det
        rw [Matrix.det_mul, Matrix.det_mul, mul_comm _ a2.1.det, mul_assoc,
          ← Matrix.det_mul, show (conjQ g).1 * (conjQ g)⁻¹.1 = 1 from Units.mul_inv _,
          Matrix.det_one, mul_one]
      rw [ha2_diag, Matrix.trace_fin_two, Matrix.trace_fin_two] at htr
      rw [ha2_diag, Matrix.det_fin_two, Matrix.det_fin_two, hy01, hy10] at hdet
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
        sub_zero] at htr hdet
      have hquad : (y.1 0 0 - l1) * (y.1 0 0 - l2) = 0 := by
        linear_combination -hdet + (y.1 0 0) * htr
      have hga : (conjQ g).1 * a2.1 = y.1 * (conjQ g).1 := by
        change (conjQ g).1 * a2.1 = ((conjQ g).1 * a2.1 * (conjQ g)⁻¹.1) * (conjQ g).1
        rw [Matrix.mul_assoc, show (conjQ g)⁻¹.1 * (conjQ g).1 = 1 from Units.inv_mul _,
          Matrix.mul_one]
      rcases mul_eq_zero.mp hquad with h1 | h2'
      · left
        have hy00 : y.1 0 0 = l1 := sub_eq_zero.mp h1
        have hy11 : y.1 1 1 = l2 := by linear_combination htr - hy00
        have e01 := congrFun (congrFun hga 0) 1
        have e10 := congrFun (congrFun hga 1) 0
        rw [ha2_diag] at e01 e10
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, hy01, hy10, hy00, hy11,
          mul_zero, zero_mul, add_zero, zero_add] at e01 e10
        exact ⟨(mul_eq_zero.mp (by linear_combination e01 : (conjQ g).1 0 1 * (l2 - l1) = 0)).resolve_right hdiff,
          (mul_eq_zero.mp (by linear_combination -e10 : (conjQ g).1 1 0 * (l2 - l1) = 0)).resolve_right hdiff⟩
      · right
        have hy00 : y.1 0 0 = l2 := sub_eq_zero.mp h2'
        have hy11 : y.1 1 1 = l1 := by linear_combination htr - hy00
        have e00 := congrFun (congrFun hga 0) 0
        have e11 := congrFun (congrFun hga 1) 1
        rw [ha2_diag] at e00 e11
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, hy01, hy10, hy00, hy11,
          mul_zero, zero_mul, add_zero, zero_add] at e00 e11
        exact ⟨(mul_eq_zero.mp (by linear_combination -e00 : (conjQ g).1 0 0 * (l2 - l1) = 0)).resolve_right hdiff,
          (mul_eq_zero.mp (by linear_combination e11 : (conjQ g).1 1 1 * (l2 - l1) = 0)).resolve_right hdiff⟩
    have hX2_nz : ∀ g ∈ X2, g.1 0 0 ≠ 0 ↔ g.1 0 1 = 0 := by
      intro g hg
      have hdet : g.1.det ≠ 0 := Units.ne_zero (Matrix.GeneralLinearGroup.det g)
      rw [Matrix.det_fin_two] at hdet
      rcases hX2_dich g hg with ⟨h01, h10⟩ | ⟨h00, h11⟩
      · rw [h01, h10] at hdet; simp only [mul_zero, sub_zero] at hdet
        exact ⟨fun _ => h01, fun _ => (mul_ne_zero_iff.mp hdet).1⟩
      · rw [h00, h11] at hdet; simp only [zero_mul, zero_sub, neg_ne_zero] at hdet
        exact ⟨fun h => absurd h00 h, fun h => absurd h (mul_ne_zero_iff.mp hdet).1⟩
    let sgn : X2 →* ℤˣ :=
      { toFun := fun g => if g.1.1 0 1 = 0 then 1 else -1
        map_one' := by simp
        map_mul' := fun g h => by
          rcases hX2_dich g.1 g.2 with ⟨hg01, hg10⟩ | ⟨hg00, hg11⟩ <;>
          rcases hX2_dich h.1 h.2 with ⟨hh01, hh10⟩ | ⟨hh00, hh11⟩
          · have hgh : (g.1.1 * h.1.1) 0 1 = 0 := by
              simp [Matrix.mul_apply, Fin.sum_univ_two, hg01, hh01]
            simp [hg01, hh01, hgh]
          · have hg00_ne : g.1.1 0 0 ≠ 0 := (hX2_nz g.1 g.2).mpr hg01
            have hh01_ne : h.1.1 0 1 ≠ 0 := fun z => ((hX2_nz h.1 h.2).mpr z) hh00
            have hgh : (g.1.1 * h.1.1) 0 1 ≠ 0 := by
              simp [Matrix.mul_apply, Fin.sum_univ_two, hg01, hh11, mul_ne_zero hg00_ne hh01_ne]
            simp [hg01, hh01_ne, hgh]
          · have hg01_ne : g.1.1 0 1 ≠ 0 := fun z => ((hX2_nz g.1 g.2).mpr z) hg00
            have hh11_ne : h.1.1 1 1 ≠ 0 := by
              have hdet : h.1.1.det ≠ 0 := Units.ne_zero (Matrix.GeneralLinearGroup.det h.1)
              rw [Matrix.det_fin_two, hh01, hh10] at hdet
              simp only [mul_zero, sub_zero] at hdet
              exact (mul_ne_zero_iff.mp hdet).2
            have hgh : (g.1.1 * h.1.1) 0 1 ≠ 0 := by
              simp [Matrix.mul_apply, Fin.sum_univ_two, hg00, hh01, mul_ne_zero hg01_ne hh11_ne]
            simp [hg01_ne, hh01, hgh]
          · have hg01_ne : g.1.1 0 1 ≠ 0 := fun z => ((hX2_nz g.1 g.2).mpr z) hg00
            have hh01_ne : h.1.1 0 1 ≠ 0 := fun z => ((hX2_nz h.1 h.2).mpr z) hh00
            have hgh : (g.1.1 * h.1.1) 0 1 = 0 := by
              simp [Matrix.mul_apply, Fin.sum_univ_two, hg00, hh11]
            simp [hg01_ne, hh01_ne, hgh] }
    have hX2odd : Odd (Nat.card X2) := by
      have heq : Nat.card X2 = Nat.card X' := by
        refine Nat.card_congr
          { toFun := fun ⟨y, hy⟩ => ⟨conjQ.symm y, by
              rcases hy with ⟨x, hx, rfl⟩
              simpa using hx⟩
            invFun := fun ⟨x, hx⟩ => ⟨conjQ x, ⟨x, hx, rfl⟩⟩
            left_inv := fun ⟨y, _⟩ => Subtype.ext (conjQ.apply_symm_apply y)
            right_inv := fun ⟨x, _⟩ => Subtype.ext (conjQ.symm_apply_apply x) }
      rw [heq]; exact hX'odd
    refine ⟨Q.1.mulVec ![1, 0], ?_, fun g hg => ?_⟩
    · intro h0
      have h1 := congrArg (Q⁻¹.1.mulVec) h0
      rw [Matrix.mulVec_mulVec, show Q⁻¹.1 * Q.1 = 1 from Units.inv_mul Q,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      have := congrFun h1 0; simp at this
    · have hs : sgn ⟨conjQ g, ⟨g, hg, rfl⟩⟩ = 1 :=
        hom_to_intUnits_eq_one_of_odd hX2odd sgn ⟨conjQ g, ⟨g, hg, rfl⟩⟩
      have h01 : (conjQ g).1 0 1 = 0 := by
        by_contra hne
        simp [sgn, hne] at hs
      have h10 : (conjQ g).1 1 0 = 0 := by
        rcases hX2_dich (conjQ g) ⟨g, hg, rfl⟩ with ⟨_, h10⟩ | ⟨h00, _⟩
        · exact h10
        · exact absurd h00 ((hX2_nz _ ⟨g, hg, rfl⟩).mpr h01)
      refine ⟨(conjQ g).1 0 0, ?_⟩
      have hmul : (conjQ g).1.mulVec ![1, 0] = (conjQ g).1 0 0 • ![1, 0] := by
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10]
      have h1 := congrArg (Q.1.mulVec) hmul
      change Q.1.mulVec ((Q⁻¹.1 * g.1 * Q.1).mulVec ![1, 0]) = Q.1.mulVec _ at h1
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        show Q.1 * Q⁻¹.1 = 1 from Units.mul_inv Q, Matrix.one_mul,
        Matrix.mulVec_smul, ← Matrix.mulVec_mulVec] at h1
      exact h1

lemma gl2_case_irred_ab {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (X A : Subgroup (GL (Fin 2) (ZMod p)))
    (hXodd : Odd (Nat.card X))
    (hAnorm : ∀ g ∈ X, ∀ a ∈ A, g * a * g⁻¹ ∈ A)
    (hAab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hAred : ¬ ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ a ∈ A, ∃ c : ZMod p, a.1.mulVec v = c • v) :
    ∀ x ∈ X, ∀ y ∈ X, x * y = y * x := by
  classical
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp_odd
  obtain ⟨a, haA, ha_ns⟩ : ∃ a ∈ A, ¬ ∃ c : ZMod p, a.1 = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    by_contra h
    push Not at h
    apply hAred
    refine ⟨![1, 0], by intro h0; have := congrFun h0 0; simp at this, fun a ha => ?_⟩
    obtain ⟨c, hc⟩ := h a ha
    exact ⟨c, by rw [hc, smul_one_mulVec]⟩
  have ha_no_eig : ∀ v : Fin 2 → ZMod p, v ≠ 0 → ∀ c : ZMod p, a.1.mulVec v ≠ c • v := by
    intro v hv c hveig
    apply hAred
    refine ⟨v, hv, fun b hb => ?_⟩
    obtain ⟨c0, c1, hbc⟩ := comm_eq_lin_comb a.1 b.1 ha_ns (congrArg Units.val (hAab b hb a haA))
    refine ⟨c0 + c1 * c, ?_⟩
    rw [hbc, Matrix.add_mulVec, smul_one_mulVec, Matrix.smul_mulVec, hveig, smul_smul, ← add_smul]
  have hdisc : a.1.trace ^ 2 - 4 * a.1.det ≠ 0 := disc_ne_zero_of_no_eigenvec h2 a.1 ha_no_eig
  have hconj_dich : ∀ x ∈ X, (x * a * x⁻¹ = a) ∨
      ((x * a * x⁻¹).1 = a.1.trace • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) - a.1) := by
    intro x hx
    set y := x * a * x⁻¹
    have hyA : y ∈ A := hAnorm x hx a haA
    obtain ⟨c0, c1, hy_eq⟩ := comm_eq_lin_comb a.1 y.1 ha_ns (congrArg Units.val (hAab y hyA a haA))
    have htr : y.1.trace = a.1.trace := by
      change (x.1 * a.1 * x⁻¹.1).trace = a.1.trace
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        show x⁻¹.1 * x.1 = 1 from Units.inv_mul x, Matrix.one_mul]
    have hdet : y.1.det = a.1.det := by
      change (x.1 * a.1 * x⁻¹.1).det = a.1.det
      rw [Matrix.det_mul, Matrix.det_mul, mul_comm _ a.1.det, mul_assoc,
        ← Matrix.det_mul, show x.1 * x⁻¹.1 = 1 from Units.mul_inv x,
        Matrix.det_one, mul_one]
    have htr_lin : y.1.trace = 2 * c0 + c1 * a.1.trace := by
      rw [hy_eq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul, smul_eq_mul]
      ring
    have hdet_lin : y.1.det = c0 ^ 2 + c0 * c1 * a.1.trace + c1 ^ 2 * a.1.det := by
      rw [hy_eq, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fin.isValue, ite_true, ite_false, mul_one, mul_zero, zero_ne_one, one_ne_zero]
      ring
    have h2c0 : 2 * c0 = (1 - c1) * a.1.trace := by
      linear_combination htr - htr_lin
    have h4det : (1 - c1 ^ 2) * (a.1.trace ^ 2 - 4 * a.1.det) = 0 := by
      have h1 : 4 * (y.1.det - a.1.det) = 0 := by rw [hdet]; ring
      rw [hdet_lin] at h1
      linear_combination h1 - (2 * c0 + (1 + c1) * a.1.trace) * h2c0
    have hc1sq : c1 ^ 2 = 1 := by
      have := (mul_eq_zero.mp h4det).resolve_right hdisc
      linear_combination -this
    rcases sq_eq_one_iff.mp hc1sq with rfl | rfl
    · left
      have hc0 : c0 = 0 := by
        have : 2 * c0 = 0 := by simpa using h2c0
        exact (mul_eq_zero.mp this).resolve_left h2
      apply Units.ext
      rw [hy_eq, hc0, zero_smul, zero_add, one_smul]
    · right
      have hc0 : c0 = a.1.trace := by
        have : 2 * (c0 - a.1.trace) = 0 := by linear_combination h2c0
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2)
      rw [hy_eq, hc0, neg_one_smul, sub_eq_add_neg]
  have hne_conj : a.1 ≠ a.1.trace • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) - a.1 := by
    intro h
    apply ha_ns
    refine ⟨a.1.trace / 2, ?_⟩
    have h2a : (2 : ZMod p) • a.1 = a.1.trace • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      ext i j
      have hij := congrFun (congrFun h i) j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
      linear_combination hij
    have hinv := congrArg (fun M => (2 : ZMod p)⁻¹ • M) h2a
    rw [smul_smul, inv_mul_cancel₀ h2, one_smul, smul_smul, inv_mul_eq_div] at hinv
    exact hinv
  let sgn : X →* ℤˣ :=
    { toFun := fun x => if x.1 * a * x.1⁻¹ = a then 1 else -1
      map_one' := by simp
      map_mul' := fun x y => by
        have hxy_conj : (x.1 * y.1) * a * (x.1 * y.1)⁻¹ = x.1 * (y.1 * a * y.1⁻¹) * x.1⁻¹ := by
          group
        rcases hconj_dich x.1 x.2 with hx1 | hx2 <;>
        rcases hconj_dich y.1 y.2 with hy1 | hy2
        · have h1 : (x.1 * y.1) * a * (x.1 * y.1)⁻¹ = a := by rw [hxy_conj, hy1, hx1]
          change (if (x.1 * y.1) * a * (x.1 * y.1)⁻¹ = a then (1 : ℤˣ) else -1) =
            (if x.1 * a * x.1⁻¹ = a then 1 else -1) * (if y.1 * a * y.1⁻¹ = a then 1 else -1)
          simp only [hx1, hy1, h1, ite_true, mul_one]
        · have hne_y : y.1 * a * y.1⁻¹ ≠ a := fun h => hne_conj (by rw [← hy2, h])
          have hxy_mat : ((x.1 * y.1) * a * (x.1 * y.1)⁻¹).1 =
              a.1.trace • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) - a.1 := by
            have h1 : ((x.1 * y.1) * a * (x.1 * y.1)⁻¹).1 = x.1.1 * (y.1 * a * y.1⁻¹).1 * x.1⁻¹.1 := by
              rw [hxy_conj]; rfl
            rw [h1, hy2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
              Matrix.smul_mul, show x.1.1 * x.1⁻¹.1 = 1 from Units.mul_inv x.1]
            have hx1' : x.1.1 * a.1 * x.1⁻¹.1 = a.1 := congrArg Units.val hx1
            rw [hx1']
          have hne_xy : (x.1 * y.1) * a * (x.1 * y.1)⁻¹ ≠ a := fun h => hne_conj (by rw [← hxy_mat, h])
          change (if (x.1 * y.1) * a * (x.1 * y.1)⁻¹ = a then (1 : ℤˣ) else -1) =
            (if x.1 * a * x.1⁻¹ = a then 1 else -1) * (if y.1 * a * y.1⁻¹ = a then 1 else -1)
          simp only [hx1, hne_y, hne_xy, ite_true, ite_false, one_mul]
        · have hne_x : x.1 * a * x.1⁻¹ ≠ a := fun h => hne_conj (by rw [← hx2, h])
          have hne_xy : (x.1 * y.1) * a * (x.1 * y.1)⁻¹ ≠ a := by
            rw [hxy_conj, hy1]; exact hne_x
          change (if (x.1 * y.1) * a * (x.1 * y.1)⁻¹ = a then (1 : ℤˣ) else -1) =
            (if x.1 * a * x.1⁻¹ = a then 1 else -1) * (if y.1 * a * y.1⁻¹ = a then 1 else -1)
          simp only [hne_x, hy1, hne_xy, ite_true, ite_false, mul_one]
        · have hne_x : x.1 * a * x.1⁻¹ ≠ a := fun h => hne_conj (by rw [← hx2, h])
          have hne_y : y.1 * a * y.1⁻¹ ≠ a := fun h => hne_conj (by rw [← hy2, h])
          have h1 : (x.1 * y.1) * a * (x.1 * y.1)⁻¹ = a := by
            apply Units.ext
            have h2' : ((x.1 * y.1) * a * (x.1 * y.1)⁻¹).1 = x.1.1 * (y.1 * a * y.1⁻¹).1 * x.1⁻¹.1 := by
              rw [hxy_conj]; rfl
            rw [h2', hy2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
              Matrix.smul_mul, show x.1.1 * x.1⁻¹.1 = 1 from Units.mul_inv x.1]
            change a.1.trace • 1 - (x.1 * a * x.1⁻¹).1 = a.1
            rw [hx2]; abel
          change (if (x.1 * y.1) * a * (x.1 * y.1)⁻¹ = a then (1 : ℤˣ) else -1) =
            (if x.1 * a * x.1⁻¹ = a then 1 else -1) * (if y.1 * a * y.1⁻¹ = a then 1 else -1)
          simp only [hne_x, hne_y, h1, ite_true, ite_false, mul_neg, neg_neg, mul_one] }
  have hall_comm_a : ∀ x ∈ X, x.1 * a.1 = a.1 * x.1 := by
    intro x hx
    have hs : sgn ⟨x, hx⟩ = 1 := hom_to_intUnits_eq_one_of_odd hXodd sgn ⟨x, hx⟩
    have hxa : x * a * x⁻¹ = a := by
      by_contra hne
      simp [sgn, hne] at hs
    have h1 : x * a = a * x := by
      calc x * a = (x * a * x⁻¹) * x := by group
        _ = a * x := by rw [hxa]
    exact congrArg Units.val h1
  intro x hx y hy
  obtain ⟨c0, c1, hx_eq⟩ := comm_eq_lin_comb a.1 x.1 ha_ns (hall_comm_a x hx)
  obtain ⟨d0, d1, hy_eq⟩ := comm_eq_lin_comb a.1 y.1 ha_ns (hall_comm_a y hy)
  apply Units.ext
  change x.1 * y.1 = y.1 * x.1
  rw [hx_eq, hy_eq]
  ext i j
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

lemma isPGroup_commutator_gl2 {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    (X : Subgroup (GL (Fin 2) (ZMod p))) [Group.IsSolvable X]
    (hXodd : Odd (Nat.card X)) :
    IsPGroup p (_root_.commutator X) := by
  classical
  by_cases hred : ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ g ∈ X, ∃ c : ZMod p, g.1.mulVec v = c • v
  · obtain ⟨v, hv, heig⟩ := hred
    obtain ⟨P, hP⟩ := exists_gl_first_col hv
    let conjP : GL (Fin 2) (ZMod p) ≃* GL (Fin 2) (ZMod p) := MulAut.conj P⁻¹
    let Y : Subgroup (GL (Fin 2) (ZMod p)) := X.map conjP.toMonoidHom
    have hY_upper : ∀ y ∈ Y, y.1 1 0 = 0 := by
      rintro _ ⟨g, hg, rfl⟩
      obtain ⟨c, hc⟩ := heig g hg
      have hmul : (conjP g).1.mulVec ![1, 0] = c • ![1, 0] := by
        change (P⁻¹.1 * g.1 * P.1).mulVec ![1, 0] = c • ![1, 0]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP, hc,
          Matrix.mulVec_smul]
        have hinv : P⁻¹.1.mulVec v = ![1, 0] := by
          rw [← hP, Matrix.mulVec_mulVec]
          have : P⁻¹.1 * P.1 = 1 := Units.inv_mul P
          rw [this, Matrix.one_mulVec]
        rw [hinv]
      have h1 := congrFun hmul 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
    have hYp : IsPGroup p (_root_.commutator Y) := isPGroup_commutator_of_upperTri Y hY_upper
    let eXY : X ≃* Y :=
      { toFun := fun g => ⟨conjP g.1, ⟨g.1, g.2, rfl⟩⟩
        invFun := fun y => ⟨conjP.symm y.1, by
          rcases y.2 with ⟨g, hg, hgy⟩
          have : conjP.symm y.1 = g := by rw [← hgy]; exact conjP.symm_apply_apply g
          rwa [this]⟩
        left_inv := fun g => Subtype.ext (conjP.symm_apply_apply g.1)
        right_inv := fun y => Subtype.ext (conjP.apply_symm_apply y.1)
        map_mul' := fun a b => Subtype.ext (map_mul conjP a.1 b.1) }
    have hmap_comm : ∀ x : X, x ∈ _root_.commutator X → eXY x ∈ _root_.commutator Y := by
      have hle : _root_.commutator X ≤ (_root_.commutator Y).comap eXY.toMonoidHom := by
        change ⁅(⊤ : Subgroup X), ⊤⁆ ≤ (_root_.commutator Y).comap eXY.toMonoidHom
        rw [Subgroup.commutator_le]
        intro a _ b _
        change eXY ⁅a, b⁆ ∈ ⁅(⊤ : Subgroup Y), (⊤ : Subgroup Y)⁆
        have h1 : eXY ⁅a, b⁆ = ⁅eXY a, eXY b⁆ := by
          simp only [commutatorElement_def, map_mul, map_inv]
        rw [h1]
        exact Subgroup.commutator_mem_commutator
          (show eXY a ∈ (⊤ : Subgroup Y) from trivial)
          (show eXY b ∈ (⊤ : Subgroup Y) from trivial)
      exact fun x hx => hle hx
    intro x
    obtain ⟨k, hk⟩ := hYp ⟨eXY x.1, hmap_comm x.1 x.2⟩
    refine ⟨k, ?_⟩
    apply Subtype.ext
    apply eXY.injective
    have hk' : (eXY x.1) ^ p ^ k = 1 := congrArg Subtype.val hk
    simpa [map_pow] using hk'
  · let IsAbNorm (A : Subgroup (GL (Fin 2) (ZMod p))) : Prop :=
      A ≤ X ∧ (∀ g ∈ X, ∀ a ∈ A, g * a * g⁻¹ ∈ A) ∧ (∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    have hbot : IsAbNorm ⊥ := ⟨bot_le, fun _ _ a ha => by rw [mem_bot] at ha; subst ha; simp,
      fun a ha b hb => by rw [mem_bot] at ha hb; subst ha hb; simp⟩
    have := Fintype.ofFinite (Subgroup (GL (Fin 2) (ZMod p)))
    let S := Finset.univ.filter IsAbNorm
    have hS : S.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbot⟩⟩
    obtain ⟨A, hAS, hAmax⟩ := S.exists_max_image (fun H => Nat.card H) hS
    have ⟨hAleX, hAnorm, hAab⟩ := (Finset.mem_filter.mp hAS).2
    by_cases hAred : ∃ v : Fin 2 → ZMod p, v ≠ 0 ∧ ∀ a ∈ A, ∃ c : ZMod p, a.1.mulVec v = c • v
    · obtain ⟨v, hv, hAeig⟩ := hAred
      by_cases hAscalar : ∀ a ∈ A, ∃ c : ZMod p, a.1 = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))
      · exfalso
        have hXA : X ≤ A := gl2_case_scalar_ab hp_odd X A hXodd hAleX hAnorm
          (fun B h1 h2 h3 => hAmax B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h1, h2, h3⟩⟩))
          hAscalar
        apply hred
        refine ⟨![1, 0], by intro h; have := congrFun h 0; simp at this, fun g hg => ?_⟩
        obtain ⟨c, hc⟩ := hAscalar g (hXA hg)
        exact ⟨c, by rw [hc, smul_one_mulVec]⟩
      · exfalso
        push Not at hAscalar
        obtain ⟨a, haA, ha_ns⟩ := hAscalar
        obtain ⟨P, hP⟩ := exists_gl_first_col hv
        let conjP : GL (Fin 2) (ZMod p) ≃* GL (Fin 2) (ZMod p) := MulAut.conj P⁻¹
        let X' : Subgroup (GL (Fin 2) (ZMod p)) := X.map conjP.toMonoidHom
        let A' : Subgroup (GL (Fin 2) (ZMod p)) := A.map conjP.toMonoidHom
        have hA'_upper : ∀ u ∈ A', u.1 1 0 = 0 := by
          rintro _ ⟨u, huA, rfl⟩
          obtain ⟨c, hc⟩ := hAeig u huA
          have hmul : (conjP u).1.mulVec ![1, 0] = c • ![1, 0] := by
            change (P⁻¹.1 * u.1 * P.1).mulVec ![1, 0] = c • ![1, 0]
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP, hc,
              Matrix.mulVec_smul]
            have hinv : P⁻¹.1.mulVec v = ![1, 0] := by
              rw [← hP, Matrix.mulVec_mulVec]
              have : P⁻¹.1 * P.1 = 1 := Units.inv_mul P
              rw [this, Matrix.one_mulVec]
            rw [hinv]
          have h1 := congrFun hmul 1
          simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
        have hX'_odd : Odd (Nat.card X') := by
          have heq : Nat.card X' = Nat.card X := by
            refine Nat.card_congr
              { toFun := fun ⟨y, hy⟩ => ⟨conjP.symm y, by rcases hy with ⟨x, hx, rfl⟩; simpa using hx⟩
                invFun := fun ⟨x, hx⟩ => ⟨conjP x, ⟨x, hx, rfl⟩⟩
                left_inv := fun ⟨y, _⟩ => Subtype.ext (conjP.apply_symm_apply y)
                right_inv := fun ⟨x, _⟩ => Subtype.ext (conjP.symm_apply_apply x) }
          rw [heq]; exact hXodd
        have hA'_norm : ∀ g ∈ X', ∀ u ∈ A', g * u * g⁻¹ ∈ A' := by
          rintro _ ⟨g, hg, rfl⟩ _ ⟨u, hu, rfl⟩
          refine ⟨g * u * g⁻¹, hAnorm g hg u hu, ?_⟩
          simp [map_mul, map_inv]
        have hA'_ab : ∀ u ∈ A', ∀ w ∈ A', u * w = w * u := by
          rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
          rw [← map_mul, ← map_mul, hAab u hu w hw]
        have ha'_ns : ¬ ∃ c : ZMod p, (conjP a).1 = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
          rintro ⟨c, hc⟩
          apply ha_ns c
          have h1 : P.1 * (conjP a).1 * P⁻¹.1 = P.1 * (c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) * P⁻¹.1 := by
            rw [hc]
          have h2' : P.1 * (conjP a).1 * P⁻¹.1 = a.1 := by
            change P.1 * (P⁻¹.1 * a.1 * P.1) * P⁻¹.1 = a.1
            rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, show P.1 * P⁻¹.1 = 1 from Units.mul_inv P,
              Matrix.one_mul, Matrix.mul_assoc, show P.1 * P⁻¹.1 = 1 from Units.mul_inv P,
              Matrix.mul_one]
          rw [h2', Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
            show P.1 * P⁻¹.1 = 1 from Units.mul_inv P] at h1
          exact h1
        obtain ⟨w, hw, hweig⟩ := gl2_case_upper_nonscalar X' A' hX'_odd hA'_upper hA'_norm hA'_ab
          (conjP a) ⟨a, haA, rfl⟩ ha'_ns
        apply hred
        refine ⟨P.1.mulVec w, ?_, fun g hg => ?_⟩
        · intro h0
          apply hw
          have h1 := congrArg (P⁻¹.1.mulVec) h0
          rw [Matrix.mulVec_mulVec, show P⁻¹.1 * P.1 = 1 from Units.inv_mul P,
            Matrix.one_mulVec, Matrix.mulVec_zero] at h1
          exact h1
        · obtain ⟨c, hc⟩ := hweig (conjP g) ⟨g, hg, rfl⟩
          refine ⟨c, ?_⟩
          have h1 := congrArg (P.1.mulVec) hc
          change P.1.mulVec ((P⁻¹.1 * g.1 * P.1).mulVec w) = P.1.mulVec (c • w) at h1
          rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            show P.1 * P⁻¹.1 = 1 from Units.mul_inv P, Matrix.one_mul,
            Matrix.mulVec_smul, ← Matrix.mulVec_mulVec] at h1
          exact h1
    · have hXab := gl2_case_irred_ab hp_odd X A hXodd hAnorm hAab hAred
      intro ⟨x, hx⟩
      have hx1 : x = 1 := by
        have hbot : _root_.commutator X = ⊥ := by
          rw [eq_bot_iff]
          change ⁅(⊤ : Subgroup X), ⊤⁆ ≤ ⊥
          rw [Subgroup.commutator_le]
          intro a _ b _
          rw [mem_bot, commutatorElement_def]
          have hab : a * b = b * a := Subtype.ext (hXab a.1 a.2 b.1 b.2)
          calc a * b * a⁻¹ * b⁻¹ = b * a * a⁻¹ * b⁻¹ := by rw [hab]
            _ = 1 := by group
        rw [hbot, mem_bot] at hx
        exact hx
      refine ⟨0, ?_⟩
      apply Subtype.ext
      simpa using hx1

end OMA.Green5R2H1.GL2

namespace OMA.Green5R2H1
open scoped Pointwise

/- ### Part 6b: Elementary Abelian Groups of Order `< p ^ 3` -/

lemma derivedSeries_map_le {A B : Type*} [Group A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) :
    ∀ n : ℕ, derivedSeries B n ≤ (derivedSeries A n).map f := by
  intro n
  induction n with
  | zero =>
    rw [derivedSeries_zero, derivedSeries_zero]
    intro b _
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨a, mem_top a, rfl⟩
  | succ n ih =>
    rw [derivedSeries_succ, derivedSeries_succ, Subgroup.commutator_le]
    intro b1 hb1 b2 hb2
    obtain ⟨a1, ha1, rfl⟩ := ih hb1
    obtain ⟨a2, ha2, rfl⟩ := ih hb2
    refine ⟨⁅a1, a2⁆, Subgroup.commutator_mem_commutator ha1 ha2, ?_⟩
    simp only [commutatorElement_def, map_mul, map_inv]

lemma solvable_of_surjective {A B : Type*} [Group A] [Group B] [hA : Group.IsSolvable A]
    (f : A →* B) (hf : Function.Surjective f) : Group.IsSolvable B := by
  obtain ⟨n, hn⟩ := hA.solvable
  refine ⟨⟨n, ?_⟩⟩
  rw [eq_bot_iff]
  intro b hb
  obtain ⟨a, ha, rfl⟩ := derivedSeries_map_le f hf n hb
  rw [hn] at ha
  rw [SetLike.mem_coe, mem_bot] at ha
  rw [ha, map_one, mem_bot]

lemma isPGroup_commutator_of_ker_and_range {p : ℕ} [Fact p.Prime]
    {H K : Type*} [Group H] [Group K]
    (ψ : H →* K)
    (hker : IsPGroup p ψ.ker)
    (hrange : IsPGroup p (_root_.commutator ψ.range)) :
    IsPGroup p (_root_.commutator H) := by
  have hmap : ∀ x : H, x ∈ _root_.commutator H → ψ.rangeRestrict x ∈ _root_.commutator ψ.range := by
    have hle : _root_.commutator H ≤ (_root_.commutator ψ.range).comap ψ.rangeRestrict := by
      change ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ ≤ _
      rw [Subgroup.commutator_le]
      intro a _ b _
      change ψ.rangeRestrict ⁅a, b⁆ ∈ ⁅(⊤ : Subgroup ψ.range), (⊤ : Subgroup ψ.range)⁆
      have h1 : ψ.rangeRestrict ⁅a, b⁆ = ⁅ψ.rangeRestrict a, ψ.rangeRestrict b⁆ := by
        simp only [commutatorElement_def, map_mul, map_inv]
      rw [h1]
      exact Subgroup.commutator_mem_commutator
        (show ψ.rangeRestrict a ∈ (⊤ : Subgroup ψ.range) from trivial)
        (show ψ.rangeRestrict b ∈ (⊤ : Subgroup ψ.range) from trivial)
    exact fun x hx => hle hx
  intro ⟨x, hx⟩
  obtain ⟨k, hk⟩ := hrange ⟨ψ.rangeRestrict x, hmap x hx⟩
  have hxk : x ^ p ^ k ∈ ψ.ker := by
    change ψ (x ^ p ^ k) = 1
    have hk' : (ψ.rangeRestrict x) ^ p ^ k = 1 := congrArg Subtype.val hk
    have h1 : ψ (x ^ p ^ k) = (ψ.rangeRestrict x ^ p ^ k).1 := by
      rw [map_pow]; simp
    rw [h1, hk']; rfl
  obtain ⟨m, hm⟩ := hker ⟨x ^ p ^ k, hxk⟩
  refine ⟨k + m, ?_⟩
  apply Subtype.ext
  have hm' : (x ^ p ^ k) ^ p ^ m = 1 := congrArg Subtype.val hm
  simpa [pow_add, pow_mul] using hm'

lemma cyclic_of_card_eq_prime {p : ℕ} [Fact p.Prime] {V : Type*} [Group V] [Finite V]
    (hcard : Nat.card V = p) {g : V} (hg : g ≠ 1) :
    ∀ x : V, ∃ k : ℕ, x = g ^ k := by
  have := Fintype.ofFinite V
  have hord : orderOf g = p := by
    have hdvd : orderOf g ∣ p := hcard ▸ orderOf_dvd_natCard g
    rcases (Nat.dvd_prime Fact.out).mp hdvd with h1 | hp
    · exact absurd (orderOf_eq_one_iff.mp h1) hg
    · exact hp
  let φ : Fin p → V := fun i => g ^ i.val
  have hinj : Function.Injective φ := by
    intro i j hij
    change g ^ i.val = g ^ j.val at hij
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : g ^ (j.val - i.val) = 1 := by
        have h1 : g ^ i.val * g ^ (j.val - i.val) = g ^ i.val := by
          rw [← pow_add, Nat.add_sub_of_le hlt.le, ← hij]
        exact mul_left_cancel (a := g ^ i.val) (by simpa [mul_one] using h1)
      have hdvd : p ∣ j.val - i.val := by
        have h := orderOf_dvd_of_pow_eq_one hpow
        rwa [hord] at h
      have hpos : 0 < j.val - i.val := Nat.sub_pos_of_lt hlt
      have hle := Nat.le_of_dvd hpos hdvd
      omega
    · have hpow : g ^ (i.val - j.val) = 1 := by
        have h1 : g ^ j.val * g ^ (i.val - j.val) = g ^ j.val := by
          rw [← pow_add, Nat.add_sub_of_le hgt.le, hij]
        exact mul_left_cancel (a := g ^ j.val) (by simpa [mul_one] using h1)
      have hdvd : p ∣ i.val - j.val := by
        have h := orderOf_dvd_of_pow_eq_one hpow
        rwa [hord] at h
      have hpos : 0 < i.val - j.val := Nat.sub_pos_of_lt hgt
      have hle := Nat.le_of_dvd hpos hdvd
      omega
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hinj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]⟩
  intro x
  obtain ⟨i, hi⟩ := hbij.2 x
  exact ⟨i.val, hi.symm⟩

lemma isPGroup_commutator_of_elemAb_lt_cube {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    {V : Type*} [Group V] [Finite V]
    (hVab : ∀ a b : V, a * b = b * a)
    (hVexp : ∀ a : V, a ^ p = 1)
    (hVlt : Nat.card V < p ^ 3)
    (H : Subgroup (MulAut V)) [Group.IsSolvable H] (hHodd : Odd (Nat.card H)) :
    IsPGroup p (_root_.commutator H) := by
  have := Fintype.ofFinite V
  have hVp : IsPGroup p V := fun v => ⟨1, by simpa using hVexp v⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hVp
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hn_lt : n < 3 := (Nat.pow_lt_pow_iff_right hp_gt1).mp (hn ▸ hVlt)
  have hbot_p : ∀ hcomm_eq : _root_.commutator H = ⊥, IsPGroup p (_root_.commutator H) := by
    intro hbot ⟨x, hx⟩
    rw [hbot, mem_bot] at hx
    refine ⟨0, ?_⟩
    apply Subtype.ext
    simpa using hx
  rcases n with _ | _ | _ | _
  · apply hbot_p
    rw [pow_zero] at hn
    have hsub : Subsingleton V := (Nat.card_eq_one_iff_unique.mp hn).1
    rw [eq_bot_iff]
    change ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ ≤ ⊥
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [mem_bot, commutatorElement_def]
    have hab : a = b := Subtype.ext (by ext v; exact Subsingleton.elim _ _)
    subst hab; group
  · apply hbot_p
    rw [pow_one] at hn
    have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (hn.symm ▸ hp_gt1)
    obtain ⟨g, hg⟩ : ∃ g : V, g ≠ 1 := by
      obtain ⟨x, y, hxy⟩ := hnt
      by_cases hx : x = 1
      · exact ⟨y, fun hy => hxy (hx.trans hy.symm)⟩
      · exact ⟨x, hx⟩
    have hcyc : ∀ x : V, ∃ k : ℕ, x = g ^ k := cyclic_of_card_eq_prime hn hg
    have haut_ab : ∀ σ τ : MulAut V, σ * τ = τ * σ := by
      intro σ τ
      obtain ⟨a, ha⟩ := hcyc (σ g)
      obtain ⟨b, hb⟩ := hcyc (τ g)
      ext x
      obtain ⟨k, rfl⟩ := hcyc x
      change σ (τ (g ^ k)) = τ (σ (g ^ k))
      rw [map_pow, map_pow, map_pow, map_pow, ha, hb, map_pow, map_pow, ha, hb]
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      congr 1; ring
    rw [eq_bot_iff]
    change ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ ≤ ⊥
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [mem_bot, commutatorElement_def]
    have hab : a * b = b * a := Subtype.ext (haut_ab a.1 b.1)
    calc a * b * a⁻¹ * b⁻¹ = b * a * a⁻¹ * b⁻¹ := by rw [hab]
      _ = 1 := by group
  · have hn2 : Nat.card V = p ^ 2 := hn
    have hpow_mod : ∀ (x : V) (m : ℕ), x ^ (m % p) = x ^ m := by
      intro x m
      conv_rhs => rw [← Nat.div_add_mod m p]
      rw [pow_add, pow_mul, hVexp x, one_pow, one_mul]
    have hnt : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by
      rw [hn2]; nlinarith)
    obtain ⟨e0, he0⟩ : ∃ g : V, g ≠ 1 := by
      obtain ⟨x, y, hxy⟩ := hnt
      by_cases hx : x = 1
      · exact ⟨y, fun hy => hxy (hx.trans hy.symm)⟩
      · exact ⟨x, hx⟩
    have he0_ord : orderOf e0 = p := by
      have hdvd : orderOf e0 ∣ p := orderOf_dvd_of_pow_eq_one (hVexp e0)
      rcases (Nat.dvd_prime Fact.out).mp hdvd with h1 | hp
      · exact absurd (orderOf_eq_one_iff.mp h1) he0
      · exact hp
    have hnot_surj : ¬ Function.Surjective (fun i : Fin p => e0 ^ i.val) := by
      intro hsurj
      have hle := Fintype.card_le_of_surjective _ hsurj
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hn2] at hle
      nlinarith
    obtain ⟨e1, he1⟩ : ∃ e1 : V, ∀ i : Fin p, e0 ^ i.val ≠ e1 := by
      unfold Function.Surjective at hnot_surj
      push Not at hnot_surj
      exact hnot_surj
    let f : (Fin 2 → ZMod p) → V := fun v => e0 ^ (v 0).val * e1 ^ (v 1).val
    have hpow_add_zmod : ∀ (x : V) (a b : ZMod p), x ^ (a + b).val = x ^ a.val * x ^ b.val := by
      intro x a b
      rw [ZMod.val_add, hpow_mod, pow_add]
    have hpow_mul_zmod : ∀ (x : V) (c a : ZMod p), x ^ (c * a).val = (x ^ a.val) ^ c.val := by
      intro x c a
      rw [ZMod.val_mul, hpow_mod, mul_comm, pow_mul]
    have hf_add : ∀ v w : Fin 2 → ZMod p, f (v + w) = f v * f w := by
      intro v w
      change e0 ^ (v 0 + w 0).val * e1 ^ (v 1 + w 1).val =
        (e0 ^ (v 0).val * e1 ^ (v 1).val) * (e0 ^ (w 0).val * e1 ^ (w 1).val)
      rw [hpow_add_zmod, hpow_add_zmod]
      calc e0 ^ (v 0).val * e0 ^ (w 0).val * (e1 ^ (v 1).val * e1 ^ (w 1).val)
          = e0 ^ (v 0).val * (e0 ^ (w 0).val * e1 ^ (v 1).val) * e1 ^ (w 1).val := by group
        _ = e0 ^ (v 0).val * (e1 ^ (v 1).val * e0 ^ (w 0).val) * e1 ^ (w 1).val := by
            rw [hVab (e0 ^ (w 0).val) (e1 ^ (v 1).val)]
        _ = (e0 ^ (v 0).val * e1 ^ (v 1).val) * (e0 ^ (w 0).val * e1 ^ (w 1).val) := by group
    have hf_smul : ∀ (c : ZMod p) (v : Fin 2 → ZMod p), f (c • v) = (f v) ^ c.val := by
      intro c v
      change e0 ^ (c * v 0).val * e1 ^ (c * v 1).val = (e0 ^ (v 0).val * e1 ^ (v 1).val) ^ c.val
      rw [hpow_mul_zmod, hpow_mul_zmod]
      exact (Commute.mul_pow (hVab _ _) c.val).symm
    have hf_zero : f 0 = 1 := by simp [f]
    have hf_inj : Function.Injective f := by
      intro v w hvw
      have hdiff : f (v - w) = 1 := by
        have h1 : f (v - w) * f w = f v := by rw [← hf_add, sub_add_cancel]
        rw [hvw] at h1
        exact mul_right_cancel (b := f w) (by simpa [one_mul] using h1)
      set u := v - w
      have hu1 : u 1 = 0 := by
        by_contra hne
        have hprod : e0 ^ (u 0).val * e1 ^ (u 1).val = 1 := hdiff
        have he1_pow : e1 ^ (u 1).val = e0 ^ (-u 0).val := by
          have h0 : e0 ^ (u 0).val * e0 ^ (-u 0).val = 1 := by
            rw [← hpow_add_zmod, add_neg_cancel, ZMod.val_zero, pow_zero]
          exact mul_left_cancel (a := e0 ^ (u 0).val) (hprod.trans h0.symm)
        have h1 : e1 = e0 ^ ((u 1)⁻¹ * (-u 0)).val := by
          have hinv : (u 1)⁻¹ * u 1 = 1 := inv_mul_cancel₀ hne
          calc e1 = e1 ^ (1 : ZMod p).val := by simp [ZMod.val_one]
            _ = e1 ^ ((u 1)⁻¹ * u 1).val := by rw [hinv]
            _ = (e1 ^ (u 1).val) ^ (u 1)⁻¹.val := hpow_mul_zmod e1 (u 1)⁻¹ (u 1)
            _ = (e0 ^ (-u 0).val) ^ (u 1)⁻¹.val := by rw [he1_pow]
            _ = e0 ^ ((u 1)⁻¹ * (-u 0)).val := (hpow_mul_zmod e0 (u 1)⁻¹ (-u 0)).symm
        exact he1 ⟨((u 1)⁻¹ * (-u 0)).val, ZMod.val_lt _⟩ h1.symm
      have hu0 : u 0 = 0 := by
        have h0 : e0 ^ (u 0).val = 1 := by
          have : e0 ^ (u 0).val * e1 ^ (u 1).val = 1 := hdiff
          simpa [hu1] using this
        have hdvd : p ∣ (u 0).val := by
          have h := orderOf_dvd_of_pow_eq_one h0
          rwa [he0_ord] at h
        have hlt : (u 0).val < p := ZMod.val_lt (u 0)
        have hval0 : (u 0).val = 0 := by
          rcases Nat.eq_zero_or_pos (u 0).val with h | hpos
          · exact h
          · have := Nat.le_of_dvd hpos hdvd; omega
        exact (ZMod.val_eq_zero (u 0)).mp hval0
      ext i
      fin_cases i
      · exact sub_eq_zero.mp hu0
      · exact sub_eq_zero.mp hu1
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hf_inj, by
          rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← Nat.card_eq_fintype_card, hn]⟩
    let e : (Fin 2 → ZMod p) ≃ V := Equiv.ofBijective f hf_bij
    have he_add : ∀ v w : Fin 2 → ZMod p, e (v + w) = e v * e w := hf_add
    have he_smul : ∀ (c : ZMod p) (v : Fin 2 → ZMod p), e (c • v) = (e v) ^ c.val := hf_smul
    let M : MulAut V → Matrix (Fin 2) (Fin 2) (ZMod p) :=
      fun σ i j => e.symm (σ (e (Pi.single j 1))) i
    have hM_mulVec : ∀ (σ : MulAut V) (v : Fin 2 → ZMod p), e ((M σ).mulVec v) = σ (e v) := by
      intro σ v
      have hv_decomp : v = v 0 • Pi.single (0 : Fin 2) (1 : ZMod p) +
          v 1 • Pi.single (1 : Fin 2) (1 : ZMod p) := by
        ext i; fin_cases i <;> simp
      have hMv : (M σ).mulVec v =
          v 0 • e.symm (σ (e (Pi.single 0 1))) + v 1 • e.symm (σ (e (Pi.single 1 1))) := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, M]
        ring
      rw [hMv, he_add, he_smul, he_smul, e.apply_symm_apply, e.apply_symm_apply]
      conv_rhs => rw [hv_decomp, he_add, he_smul, he_smul]
      rw [map_mul, map_pow, map_pow]
    have hM_one : M 1 = 1 := by
      ext i j
      have h1 := hM_mulVec 1 (Pi.single j 1)
      have h2 : (M 1).mulVec (Pi.single j 1) = Pi.single j 1 := e.injective (by simpa using h1)
      have h3 := congrFun h2 i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply, Pi.single_apply] using h3
    have hM_mul : ∀ σ τ : MulAut V, M (σ * τ) = M σ * M τ := by
      intro σ τ
      ext i j
      have h1 : e ((M (σ * τ)).mulVec (Pi.single j 1)) = e ((M σ * M τ).mulVec (Pi.single j 1)) := by
        rw [hM_mulVec, ← Matrix.mulVec_mulVec, hM_mulVec, hM_mulVec]; rfl
      have h2 := congrFun (e.injective h1) i
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Pi.single_apply] using h2
    let Ψ : MulAut V →* GL (Fin 2) (ZMod p) :=
      { toFun := fun σ => ⟨M σ, M σ⁻¹, by rw [← hM_mul, mul_inv_cancel, hM_one],
          by rw [← hM_mul, inv_mul_cancel, hM_one]⟩
        map_one' := by apply Units.ext; exact hM_one
        map_mul' := fun σ τ => by apply Units.ext; exact hM_mul σ τ }
    have hΨ_inj : Function.Injective Ψ := by
      intro σ τ hστ
      have hM_eq : M σ = M τ := congrArg Units.val hστ
      ext x
      have h1 := hM_mulVec σ (e.symm x)
      have h2 := hM_mulVec τ (e.symm x)
      rw [hM_eq] at h1
      simpa [e.apply_symm_apply] using h1.symm.trans h2
    let X : Subgroup (GL (Fin 2) (ZMod p)) := H.map Ψ
    let eHX : H ≃* X :=
      { toFun := fun σ => ⟨Ψ σ.1, ⟨σ.1, σ.2, rfl⟩⟩
        invFun := fun x => ⟨(Classical.choose x.2), (Classical.choose_spec x.2).1⟩
        left_inv := fun σ => by
          apply Subtype.ext
          apply hΨ_inj
          exact (Classical.choose_spec (⟨σ.1, σ.2, rfl⟩ : Ψ σ.1 ∈ X)).2
        right_inv := fun x => by
          apply Subtype.ext
          exact (Classical.choose_spec x.2).2
        map_mul' := fun a b => Subtype.ext (map_mul Ψ a.1 b.1) }
    have hXsolv : Group.IsSolvable X := solvable_of_surjective eHX.toMonoidHom eHX.surjective
    have hXodd : Odd (Nat.card X) := by
      rw [← Nat.card_congr eHX.toEquiv]; exact hHodd
    have hXp : IsPGroup p (_root_.commutator X) := GL2.isPGroup_commutator_gl2 hp_odd X hXodd
    have hmap_comm : ∀ x : H, x ∈ _root_.commutator H → eHX x ∈ _root_.commutator X := by
      have hle : _root_.commutator H ≤ (_root_.commutator X).comap eHX.toMonoidHom := by
        change ⁅(⊤ : Subgroup H), (⊤ : Subgroup H)⁆ ≤ _
        rw [Subgroup.commutator_le]
        intro a _ b _
        change eHX ⁅a, b⁆ ∈ ⁅(⊤ : Subgroup X), (⊤ : Subgroup X)⁆
        have h1 : eHX ⁅a, b⁆ = ⁅eHX a, eHX b⁆ := by
          simp only [commutatorElement_def, map_mul, map_inv]
        rw [h1]
        exact Subgroup.commutator_mem_commutator
          (show eHX a ∈ (⊤ : Subgroup X) from trivial)
          (show eHX b ∈ (⊤ : Subgroup X) from trivial)
      exact fun x hx => hle hx
    intro x
    obtain ⟨k, hk⟩ := hXp ⟨eHX x.1, hmap_comm x.1 x.2⟩
    refine ⟨k, ?_⟩
    apply Subtype.ext
    apply eHX.injective
    have hk' : (eHX x.1) ^ p ^ k = 1 := congrArg Subtype.val hk
    simpa [map_pow] using hk'
  · omega

/- ### Part 6c: Odd-Order Solvable Automorphism Groups of Finite `p`-Groups of Rank `≤ 2` -/

lemma isPGroup_commutator_aut_pGroup {p : ℕ} [Fact p.Prime] (hp_odd : Odd p)
    {P : Type*} [Group P] [Finite P] (hP : IsPGroup p P)
    (hRank : ∀ E : Subgroup P, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
      (∀ a ∈ E, a ^ p = 1) → Nat.card E < p ^ 3)
    (H : Subgroup (MulAut P)) [Group.IsSolvable H] (hHodd : Odd (Nat.card H)) :
    IsPGroup p (_root_.commutator H) := by
  obtain ⟨C, hCchar, hComm, hCent⟩ := thompson_critical_subgroup hP
  have : C.Characteristic := hCchar
  set Ω := omegaSub hp_odd C hComm
  have hΩchar : Ω.Characteristic := omegaSub_characteristic hp_odd C hComm
  have hσΩ : ∀ (σ : MulAut P) (x : P), x ∈ Ω → σ x ∈ Ω := by
    intro σ x hx
    have h := (Subgroup.characteristic_iff_comap_eq.mp hΩchar) σ⁻¹
    have hmem : σ x ∈ Ω.comap σ⁻¹.toMonoidHom := by simpa using hx
    rwa [h] at hmem
  let resΩ : H →* MulAut Ω :=
    { toFun := fun σ =>
        { toFun := fun x => ⟨σ.1 x.1, hσΩ σ.1 x.1 x.2⟩
          invFun := fun x => ⟨σ.1⁻¹ x.1, hσΩ σ.1⁻¹ x.1 x.2⟩
          left_inv := fun x => Subtype.ext (σ.1.symm_apply_apply x.1)
          right_inv := fun x => Subtype.ext (σ.1.apply_symm_apply x.1)
          map_mul' := fun x y => Subtype.ext (map_mul σ.1 x.1 y.1) }
      map_one' := by ext x; rfl
      map_mul' := fun σ τ => by ext x; rfl }
  by_cases hAb : Ω ≤ Subgroup.centralizer (Ω : Set P)
  · have hΩab : ∀ a b : Ω, a * b = b * a := fun a b =>
      Subtype.ext (((Subgroup.mem_centralizer_iff.mp (hAb a.2)) b.1 b.2).symm)
    have hΩexp : ∀ a : Ω, a ^ p = 1 := fun a =>
      Subtype.ext (by
        change a.1 ^ p = 1
        exact ((mem_omegaSub hp_odd C hComm).mp a.2).2)
    have hΩlt : Nat.card Ω < p ^ 3 :=
      hRank Ω (fun a ha b hb => ((Subgroup.mem_centralizer_iff.mp (hAb ha)) b hb).symm)
        (fun a ha => ((mem_omegaSub hp_odd C hComm).mp ha).2)
    have hRsolv : Group.IsSolvable resΩ.range :=
      solvable_of_surjective resΩ.rangeRestrict resΩ.rangeRestrict_surjective
    have hRodd : Odd (Nat.card resΩ.range) := odd_card_range hHodd resΩ
    have hrange : IsPGroup p (_root_.commutator resΩ.range) :=
      isPGroup_commutator_of_elemAb_lt_cube hp_odd hΩab hΩexp hΩlt resΩ.range hRodd
    have hker : IsPGroup p resΩ.ker := by
      apply isPGroup_of_no_coprime_order
      intro ⟨σ, hσker⟩ hcop
      apply Subtype.ext; apply Subtype.ext
      have hord_eq : orderOf σ.1 = orderOf (⟨σ, hσker⟩ : resΩ.ker) :=
        (orderOf_injective H.subtype Subtype.val_injective σ).trans
          (orderOf_injective resΩ.ker.subtype Subtype.val_injective ⟨σ, hσker⟩)
      have hcop' : (orderOf σ.1).Coprime p := hord_eq ▸ hcop
      have hfix : ∀ x ∈ Ω, σ.1 x = x := by
        intro x hx
        have h1 : resΩ σ ⟨x, hx⟩ = ⟨x, hx⟩ := by rw [hσker]; rfl
        exact congrArg Subtype.val h1
      exact coprime_aut_eq_one_of_eqOn_omega hp_odd hP C hComm hCent σ.1 hcop' hfix
    exact isPGroup_commutator_of_ker_and_range resΩ hker hrange
  · set ZΩ := Ω ⊓ Subgroup.centralizer (Ω : Set P)
    have hZΩ_le_Ω : ZΩ ≤ Ω := inf_le_left
    have ⟨hcardZΩ, hcardV⟩ := card_lt_cube_of_nonabelian_omega hp_odd hP hRank C hComm hAb
    have hZΩ_norm : (ZΩ.subgroupOf Ω).Normal := by
      constructor
      rintro ⟨z, hz⟩ hz' ⟨g, hg⟩
      change g * z * g⁻¹ ∈ ZΩ
      have hcomm : g * z = z * g := (Subgroup.mem_centralizer_iff.mp hz'.2) g hg
      have heq : g * z * g⁻¹ = z := by rw [hcomm]; group
      rwa [heq]
    have hcomm_in_ZΩ : ∀ a b : Ω, a.1 * b.1 * a.1⁻¹ * b.1⁻¹ ∈ ZΩ := by
      intro a b
      have haC : a.1 ∈ C := ((mem_omegaSub hp_odd C hComm).mp a.2).1
      have hbC : b.1 ∈ C := ((mem_omegaSub hp_odd C hComm).mp b.2).1
      have hbp : b.1 ^ p = 1 := ((mem_omegaSub hp_odd C hComm).mp b.2).2
      have h1 := hComm a.1 b.1 hbC
      have hmemΩ : a.1 * b.1 * a.1⁻¹ * b.1⁻¹ ∈ Ω := by
        rw [mem_omegaSub]
        refine ⟨h1.1, ?_⟩
        set z := a.1 * b.1 * a.1⁻¹ * b.1⁻¹
        have haz : Commute a.1 z := (Subgroup.mem_centralizer_iff.mp h1.2) a.1 haC
        have hbz : Commute b.1 z := (Subgroup.mem_centralizer_iff.mp h1.2) b.1 hbC
        have hab : a.1 * b.1 = z * b.1 * a.1 := by simp only [z]; group
        have h2 := comm_pow_right_of_central haz hbz hab p
        rw [hbp, mul_one, mul_one] at h2
        exact mul_right_cancel (b := a.1) (by simpa [one_mul] using h2.symm)
      refine ⟨hmemΩ, ?_⟩
      change a.1 * b.1 * a.1⁻¹ * b.1⁻¹ ∈ Subgroup.centralizer (Ω : Set P)
      rw [Subgroup.mem_centralizer_iff]
      intro u hu
      exact (Subgroup.mem_centralizer_iff.mp h1.2) u ((mem_omegaSub hp_odd C hComm).mp hu).1
    let N := ZΩ.subgroupOf Ω
    set V := Ω ⧸ N
    have hVab : ∀ u v : V, u * v = v * u := by
      intro u v
      refine QuotientGroup.induction_on u fun a => QuotientGroup.induction_on v fun b => ?_
      have hcommN : a * b * a⁻¹ * b⁻¹ ∈ N := hcomm_in_ZΩ a b
      have h1 : QuotientGroup.mk' N (a * b * a⁻¹ * b⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr hcommN
      rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
      change QuotientGroup.mk' N a * QuotientGroup.mk' N b =
        QuotientGroup.mk' N b * QuotientGroup.mk' N a
      calc QuotientGroup.mk' N a * QuotientGroup.mk' N b
          = (QuotientGroup.mk' N a * QuotientGroup.mk' N b *
              (QuotientGroup.mk' N a)⁻¹ * (QuotientGroup.mk' N b)⁻¹) *
              QuotientGroup.mk' N b * QuotientGroup.mk' N a := by group
        _ = 1 * QuotientGroup.mk' N b * QuotientGroup.mk' N a := by rw [h1]
        _ = QuotientGroup.mk' N b * QuotientGroup.mk' N a := by group
    have hVexp : ∀ u : V, u ^ p = 1 := by
      intro u
      refine QuotientGroup.induction_on u fun a => ?_
      change QuotientGroup.mk' N a ^ p = 1
      rw [← map_pow]
      have hap : a ^ p = 1 := Subtype.ext (by
        change a.1 ^ p = 1
        exact ((mem_omegaSub hp_odd C hComm).mp a.2).2)
      rw [hap, map_one]
    have hres_pres_N : ∀ (σ : H), N ≤ N.comap (resΩ σ).toMonoidHom := by
      intro σ z hz
      refine ⟨hσΩ σ.1 z.1 hz.1, ?_⟩
      change σ.1 z.1 ∈ Subgroup.centralizer (Ω : Set P)
      rw [Subgroup.mem_centralizer_iff]
      intro u hu
      have hu' : σ.1⁻¹ u ∈ Ω := hσΩ σ.1⁻¹ u hu
      have h1 := congrArg σ.1 ((Subgroup.mem_centralizer_iff.mp hz.2) (σ.1⁻¹ u) hu')
      simpa [map_mul] using h1
    let ψ : H →* MulAut V :=
      { toFun := fun σ =>
          { toFun := QuotientGroup.map N N (resΩ σ).toMonoidHom (hres_pres_N σ)
            invFun := QuotientGroup.map N N (resΩ σ⁻¹).toMonoidHom (hres_pres_N σ⁻¹)
            left_inv := fun u => QuotientGroup.induction_on u fun a => by
              change QuotientGroup.mk' N (resΩ σ⁻¹ (resΩ σ a)) = QuotientGroup.mk' N a
              have h1 : resΩ σ⁻¹ (resΩ σ a) = a := Subtype.ext (σ.1.symm_apply_apply a.1)
              rw [h1]
            right_inv := fun u => QuotientGroup.induction_on u fun a => by
              change QuotientGroup.mk' N (resΩ σ (resΩ σ⁻¹ a)) = QuotientGroup.mk' N a
              have h1 : resΩ σ (resΩ σ⁻¹ a) = a := Subtype.ext (σ.1.apply_symm_apply a.1)
              rw [h1]
            map_mul' := fun u v => map_mul _ u v }
        map_one' := by
          ext u
          refine QuotientGroup.induction_on u fun a => ?_
          change QuotientGroup.mk' N (resΩ 1 a) = QuotientGroup.mk' N a
          rw [map_one]; rfl
        map_mul' := fun σ τ => by
          ext u
          refine QuotientGroup.induction_on u fun a => ?_
          change QuotientGroup.mk' N (resΩ (σ * τ) a) = QuotientGroup.mk' N (resΩ σ (resΩ τ a))
          rw [map_mul]; rfl }
    have hRsolv : Group.IsSolvable ψ.range :=
      solvable_of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
    have hRodd : Odd (Nat.card ψ.range) := odd_card_range hHodd ψ
    have hrange : IsPGroup p (_root_.commutator ψ.range) :=
      isPGroup_commutator_of_elemAb_lt_cube hp_odd hVab hVexp hcardV ψ.range hRodd
    have hker : IsPGroup p ψ.ker := by
      apply isPGroup_of_no_coprime_order
      intro ⟨σ, hσker⟩ hcop
      apply Subtype.ext; apply Subtype.ext
      have hord_eq : orderOf σ.1 = orderOf (⟨σ, hσker⟩ : ψ.ker) :=
        (orderOf_injective H.subtype Subtype.val_injective σ).trans
          (orderOf_injective ψ.ker.subtype Subtype.val_injective ⟨σ, hσker⟩)
      have hcop' : (orderOf σ.1).Coprime p := hord_eq ▸ hcop
      have hdiff_ZΩ : ∀ x ∈ Ω, x⁻¹ * σ.1 x ∈ ZΩ := by
        intro x hx
        have h1 : ψ σ (QuotientGroup.mk' N ⟨x, hx⟩) = QuotientGroup.mk' N ⟨x, hx⟩ := by
          rw [hσker]; rfl
        change QuotientGroup.mk' N (resΩ σ ⟨x, hx⟩) = QuotientGroup.mk' N ⟨x, hx⟩ at h1
        have h2 : QuotientGroup.mk' N (⟨x, hx⟩⁻¹ * resΩ σ ⟨x, hx⟩) = 1 := by
          rw [map_mul, map_inv, h1, inv_mul_cancel]
        have h3 : (⟨x, hx⟩ : Ω)⁻¹ * resΩ σ ⟨x, hx⟩ ∈ N := (QuotientGroup.eq_one_iff _).mp h2
        exact h3
      obtain ⟨a, haΩ, b, hbΩ, hab_ne⟩ : ∃ a ∈ Ω, ∃ b ∈ Ω, a * b * a⁻¹ * b⁻¹ ≠ 1 := by
        by_contra h
        push Not at h
        apply hAb
        intro a ha
        rw [Subgroup.mem_centralizer_iff]
        intro b hb
        have h1 := h b hb a ha
        calc b * a = (b * a * b⁻¹ * a⁻¹) * a * b := by group
          _ = 1 * a * b := by rw [h1]
          _ = a * b := by group
      set z0 : ZΩ := ⟨a * b * a⁻¹ * b⁻¹, hcomm_in_ZΩ ⟨a, haΩ⟩ ⟨b, hbΩ⟩⟩
      have hz0_ne : z0 ≠ 1 := fun h => hab_ne (congrArg Subtype.val h)
      have hfix_z0 : σ.1 z0.1 = z0.1 := by
        set u := a⁻¹ * σ.1 a
        set w := b⁻¹ * σ.1 b
        have huZ : u ∈ ZΩ := hdiff_ZΩ a haΩ
        have hwZ : w ∈ ZΩ := hdiff_ZΩ b hbΩ
        have hσa : σ.1 a = a * u := by simp [u]
        have hσb : σ.1 b = b * w := by simp [w]
        have hcomm_u : ∀ y ∈ Ω, y * u = u * y := fun y hy =>
          (Subgroup.mem_centralizer_iff.mp huZ.2) y hy
        have hcomm_w : ∀ y ∈ Ω, y * w = w * y := fun y hy =>
          (Subgroup.mem_centralizer_iff.mp hwZ.2) y hy
        change σ.1 (a * b * a⁻¹ * b⁻¹) = a * b * a⁻¹ * b⁻¹
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, hσa, hσb, mul_inv_rev a u, mul_inv_rev b w]
        have hbu : b * u = u * b := hcomm_u b hbΩ
        have haw : a * w = w * a := hcomm_w a haΩ
        have huw : u * w = w * u := hcomm_w u huZ.1
        have hinv_a_w : a⁻¹ * w = w * a⁻¹ := by
          calc a⁻¹ * w = a⁻¹ * (w * a) * a⁻¹ := by group
            _ = a⁻¹ * (a * w) * a⁻¹ := by rw [haw]
            _ = w * a⁻¹ := by group
        have hinv_b_u : b⁻¹ * u = u * b⁻¹ := by
          calc b⁻¹ * u = b⁻¹ * (u * b) * b⁻¹ := by group
            _ = b⁻¹ * (b * u) * b⁻¹ := by rw [hbu]
            _ = u * b⁻¹ := by group
        calc a * u * (b * w) * (u⁻¹ * a⁻¹) * (w⁻¹ * b⁻¹)
            = a * (u * b) * w * u⁻¹ * a⁻¹ * w⁻¹ * b⁻¹ := by group
          _ = a * (b * u) * w * u⁻¹ * a⁻¹ * w⁻¹ * b⁻¹ := by rw [← hbu]
          _ = a * b * (u * w) * u⁻¹ * a⁻¹ * w⁻¹ * b⁻¹ := by group
          _ = a * b * (w * u) * u⁻¹ * a⁻¹ * w⁻¹ * b⁻¹ := by rw [huw]
          _ = a * b * (w * a⁻¹) * w⁻¹ * b⁻¹ := by group
          _ = a * b * (a⁻¹ * w) * w⁻¹ * b⁻¹ := by rw [← hinv_a_w]
          _ = a * b * a⁻¹ * b⁻¹ := by group
      have hfixZΩ : ∀ z ∈ ZΩ, σ.1 z = z := by
        intro z hz
        obtain ⟨k, hk⟩ := cyclic_of_card_eq_prime hcardZΩ hz0_ne ⟨z, hz⟩
        have hzk : z = z0.1 ^ k := by simpa using congrArg Subtype.val hk
        rw [hzk, map_pow, hfix_z0]
      have hfixΩ : ∀ x ∈ Ω, σ.1 x = x := by
        intro x hx
        set u := x⁻¹ * σ.1 x
        have huZ : u ∈ ZΩ := hdiff_ZΩ x hx
        have hu1 : u = 1 := aut_fix_of_mul_fix hP σ.1 hcop' (x := x) (by simp [u]) (hfixZΩ u huZ)
        calc σ.1 x = x * u := by simp [u]
          _ = x := by rw [hu1, mul_one]
      exact coprime_aut_eq_one_of_eqOn_omega hp_odd hP C hComm hCent σ.1 hcop' hfixΩ
    exact isPGroup_commutator_of_ker_and_range ψ hker hrange

/- ### Part 7: Final Assembly of `H1` -/

lemma sylow_eq_of_normal {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P Q : Sylow p G) [hP : (P : Subgroup G).Normal] : Q = P := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
  exact Sylow.smul_eq_iff_mem_normalizer.mpr
    (Subgroup.normalizer_eq_top_iff.mpr hP ▸ Subgroup.mem_top g)

lemma normal_pSubgroup_le_sylow {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {N : Subgroup G} [hN : N.Normal] (hNp : IsPGroup p N) (S : Sylow p G) :
    N ≤ S := by
  obtain ⟨Q, hNQ⟩ := hNp.exists_le_sylow
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G Q S
  intro x hx
  have hgx : g⁻¹ * x * g ∈ N := by simpa using hN.conj_mem x hx g⁻¹
  have hq : g⁻¹ * x * g ∈ (Q : Subgroup G) := hNQ hgx
  have hcoe := Sylow.coe_smul (g := g) (P := Q)
  change x ∈ ((g • Q : Sylow p G) : Set G)
  rw [hcoe]
  exact ⟨g⁻¹ * x * g, hq, by simp [MulAut.conj_apply]; group⟩

lemma isPGroup_pow_mem_normal_sylow {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) [hP : (P : Subgroup G).Normal] {x : G} (hx : ∃ k : ℕ, x ^ p ^ k = 1) :
    x ∈ P := by
  have hz : IsPGroup p (Subgroup.zpowers x) := by
    rintro ⟨_, ⟨n, rfl⟩⟩
    obtain ⟨k, hk⟩ := hx
    refine ⟨k, ?_⟩
    apply Subtype.ext
    change (x ^ n) ^ p ^ k = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hk, one_zpow]
  obtain ⟨Q, hQ⟩ := hz.exists_le_sylow
  rw [sylow_eq_of_normal P Q] at hQ
  exact hQ (Subgroup.mem_zpowers x)

lemma commute_of_commute_prime_pow {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (d : G)
    (hprime : ∀ (p : ℕ), p.Prime → ∀ y ∈ H, (∃ k : ℕ, y ^ p ^ k = 1) → d * y = y * d) :
    ∀ y ∈ H, d * y = y * d := by
  intro y
  induction hord : orderOf y using Nat.strong_induction_on generalizing y with
  | h m ih =>
    intro hy
    by_cases hm1 : m = 1
    · have hy1 : y = 1 := orderOf_eq_one_iff.mp (hord.trans hm1)
      rw [hy1, mul_one, one_mul]
    · have hm_pos : 0 < m := hord ▸ orderOf_pos y
      have hm_gt1 : 1 < m := by omega
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have : Fact p.Prime := ⟨hp⟩
      set a := m.factorization p
      set b := m / p ^ a
      have ha_pos : 0 < a := Nat.Prime.factorization_pos_of_dvd hp hm_pos.ne' hpm
      have hpa_dvd : p ^ a ∣ m := Nat.ordProj_dvd m p
      have hmul : p ^ a * b = m := Nat.mul_div_cancel' hpa_dvd
      have hndvd : ¬ p ∣ b := by
        intro hpb
        have hpa1 : p ^ (a + 1) ∣ m := by
          rw [pow_succ, ← hmul]; exact mul_dvd_mul_left (p ^ a) hpb
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp hm_pos.ne').mp hpa1
        omega
      have hcop : (p ^ a).Coprime b :=
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr hndvd).pow_left a
      have hbez : ((p ^ a : ℕ) : ℤ) * Nat.gcdA (p ^ a) b + (b : ℤ) * Nat.gcdB (p ^ a) b = 1 := by
        have h := Nat.gcd_eq_gcd_ab (p ^ a) b
        rw [hcop.gcd_eq_one] at h
        exact h.symm
      set u := Nat.gcdA (p ^ a) b
      set v := Nat.gcdB (p ^ a) b
      set y1 := (y ^ b) ^ v
      set y2 := (y ^ p ^ a) ^ u
      have hy_eq : y = y2 * y1 := by
        calc y = y ^ (1 : ℤ) := (zpow_one y).symm
          _ = y ^ (((p ^ a : ℕ) : ℤ) * u + (b : ℤ) * v) := by rw [hbez]
          _ = y ^ (((p ^ a : ℕ) : ℤ) * u) * y ^ ((b : ℤ) * v) := zpow_add y _ _
          _ = (y ^ p ^ a) ^ u * (y ^ b) ^ v := by rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
      have hy1_mem : y1 ∈ H := H.zpow_mem (H.pow_mem hy b) v
      have hy1_pow : y1 ^ p ^ a = 1 := by
        change ((y ^ b) ^ v) ^ p ^ a = 1
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← pow_mul, mul_comm,
          hmul, ← hord, pow_orderOf_eq_one, one_zpow]
      have hd_y1 : d * y1 = y1 * d := hprime p hp y1 hy1_mem ⟨a, hy1_pow⟩
      have hy2_mem : y2 ∈ H := H.zpow_mem (H.pow_mem hy (p ^ a)) u
      have hy2_ord_le : orderOf y2 ≤ b := by
        have hpow_b : y2 ^ b = 1 := by
          change ((y ^ p ^ a) ^ u) ^ b = 1
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← pow_mul,
            hmul, ← hord, pow_orderOf_eq_one, one_zpow]
        have hb_pos : 0 < b := by
          rcases Nat.eq_zero_or_pos b with hb0 | hpos
          · rw [hb0, mul_zero] at hmul; omega
          · exact hpos
        exact Nat.le_of_dvd hb_pos (orderOf_dvd_of_pow_eq_one hpow_b)
      have hpa_gt1 : 1 < p ^ a := one_lt_pow₀ hp.one_lt ha_pos.ne'
      have hy2_lt : orderOf y2 < m := by
        have hb_lt : b < m := by
          rw [← hmul]
          have hb_pos : 0 < b := by
            rcases Nat.eq_zero_or_pos b with hb0 | hpos
            · rw [hb0, mul_zero] at hmul; omega
            · exact hpos
          exact lt_mul_of_one_lt_left hb_pos hpa_gt1
        exact lt_of_le_of_lt hy2_ord_le hb_lt
      have hd_y2 : d * y2 = y2 * d := ih (orderOf y2) hy2_lt y2 rfl hy2_mem
      rw [hy_eq]
      calc d * (y2 * y1) = (d * y2) * y1 := by group
        _ = (y2 * d) * y1 := by rw [hd_y2]
        _ = y2 * (d * y1) := by group
        _ = y2 * (y1 * d) := by rw [hd_y1]
        _ = y2 * y1 * d := by group

lemma main_theorem_H1 :
    ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G →
      ∀ F : Subgroup G, F.Normal → Group.IsNilpotent F →
      (∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F) →
      (∀ (p : ℕ) (E : Subgroup G), p.Prime → E ≤ F → (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
        (∀ a ∈ E, a ^ p = 1) → Nat.card E < p ^ 3) →
      _root_.commutator G ≤ F := by
  intro G _ _ hGodd hGsolv F hFnorm hFnil hFmax hRankF
  have : F.Normal := hFnorm
  have : Group.IsSolvable G := hGsolv
  have : Group.IsNilpotent F := hFnil
  have hFnil_sylow : ∀ (p : ℕ), Fact p.Prime → ∀ (P : Sylow p F), (P : Subgroup F).Normal :=
    ((Group.isNilpotent_of_finite_tfae (G := F)).out 0 3 (by rfl) (by rfl)).mp hFnil
  set D : Subgroup G := _root_.commutator G
  have hDnorm : D.Normal := inferInstance
  -- Step 1: Every d ∈ D of order coprime to p centralizes every p-element y ∈ F.
  have hcomm_p_elem : ∀ (p : ℕ), p.Prime → ∀ y ∈ F, (∃ k : ℕ, y ^ p ^ k = 1) →
      ∀ d ∈ D, (orderOf d).Coprime p → d * y = y * d := by
    intro p hp y hyF hy_pow d hdD hd_cop
    have : Fact p.Prime := ⟨hp⟩
    by_cases hp2 : p = 2
    · subst hp2
      obtain ⟨k, hk⟩ := hy_pow
      have hdvd1 : orderOf y ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hk
      have hdvd2 : orderOf y ∣ Nat.card G := orderOf_dvd_natCard y
      have hcop : (2 ^ k).Coprime (Nat.card G) :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
          (fun h2 => by rcases hGodd with ⟨m, hm⟩; omega)).pow_left k
      have hdvd_gcd : orderOf y ∣ Nat.gcd (2 ^ k) (Nat.card G) := Nat.dvd_gcd hdvd1 hdvd2
      rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd_gcd
      have hy1 : y = 1 := orderOf_eq_one_iff.mp hdvd_gcd
      rw [hy1, mul_one, one_mul]
    · have hp_odd : Odd p := hp.odd_of_ne_two hp2
      obtain ⟨P_sy⟩ : Nonempty (Sylow p F) := inferInstance
      have hP_normF : (P_sy : Subgroup F).Normal := hFnil_sylow p ⟨hp⟩ P_sy
      have : (P_sy : Subgroup F).Normal := hP_normF
      set P : Subgroup G := (P_sy : Subgroup F).map F.subtype
      have hyP : y ∈ P := by
        refine ⟨⟨y, hyF⟩, isPGroup_pow_mem_normal_sylow P_sy ?_, rfl⟩
        obtain ⟨k, hk⟩ := hy_pow
        exact ⟨k, Subtype.ext hk⟩
      have hP_normG : P.Normal := by
        constructor
        rintro _ ⟨x, hxP, rfl⟩ g
        refine ⟨⟨g * x.1 * g⁻¹, hFnorm.conj_mem x.1 x.2 g⟩, ?_, rfl⟩
        apply isPGroup_pow_mem_normal_sylow P_sy
        obtain ⟨k, hk⟩ := P_sy.2 ⟨x, hxP⟩
        refine ⟨k, Subtype.ext ?_⟩
        change (g * x.1 * g⁻¹) ^ p ^ k = 1
        have h1 : (g * x.1 * g⁻¹) ^ p ^ k = g * x.1 ^ p ^ k * g⁻¹ := by simp
        have hxk : x.1 ^ p ^ k = 1 := congrArg (fun z : P_sy => z.1.1) hk
        rw [h1, hxk]; group
      have hPp : IsPGroup p P := by
        rintro ⟨_, ⟨x, hxP, rfl⟩⟩
        obtain ⟨k, hk⟩ := P_sy.2 ⟨x, hxP⟩
        refine ⟨k, Subtype.ext ?_⟩
        exact congrArg (fun z : P_sy => z.1.1) hk
      have hRankP : ∀ E : Subgroup P, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
          (∀ a ∈ E, a ^ p = 1) → Nat.card E < p ^ 3 := by
        intro E hEab hEexp
        have hcard_eq : Nat.card (E.map P.subtype) = Nat.card E :=
          Nat.card_congr (Equiv.ofBijective (fun x : E => (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : E.map P.subtype))
            ⟨fun a b hab => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hab)),
             fun ⟨_, ⟨x, hx, rfl⟩⟩ => ⟨⟨x, hx⟩, rfl⟩⟩).symm
        rw [← hcard_eq]
        apply hRankF p (E.map P.subtype) hp
        · exact (Subgroup.map_subtype_le E).trans (Subgroup.map_subtype_le (P_sy : Subgroup F))
        · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
          exact congrArg (fun z : P => z.1) (hEab a ha b hb)
        · rintro _ ⟨a, ha, rfl⟩
          exact congrArg (fun z : P => z.1) (hEexp a ha)
      let φ : G →* MulAut P :=
        { toFun := fun g =>
            { toFun := fun x => ⟨g * x.1 * g⁻¹, hP_normG.conj_mem x.1 x.2 g⟩
              invFun := fun x => ⟨g⁻¹ * x.1 * g, by simpa using hP_normG.conj_mem x.1 x.2 g⁻¹⟩
              left_inv := fun x => by ext; change g⁻¹ * (g * x.1 * g⁻¹) * g = x.1; group
              right_inv := fun x => by ext; change g * (g⁻¹ * x.1 * g) * g⁻¹ = x.1; group
              map_mul' := fun x y => by
                ext; change g * (x.1 * y.1) * g⁻¹ = (g * x.1 * g⁻¹) * (g * y.1 * g⁻¹); group }
          map_one' := by ext x; change 1 * x.1 * 1⁻¹ = x.1; group
          map_mul' := fun g h => by
            ext x; change (g * h) * x.1 * (g * h)⁻¹ = g * (h * x.1 * h⁻¹) * g⁻¹; group }
      have hRsolv : Group.IsSolvable φ.range :=
        solvable_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
      have hRodd : Odd (Nat.card φ.range) := odd_card_range hGodd φ
      have hcomm_p : IsPGroup p (_root_.commutator φ.range) :=
        isPGroup_commutator_aut_pGroup hp_odd hPp hRankP φ.range hRodd
      have hφd_in_comm : φ.rangeRestrict d ∈ _root_.commutator φ.range := by
        have hle : D ≤ (_root_.commutator φ.range).comap φ.rangeRestrict := by
          change ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ _
          rw [Subgroup.commutator_le]
          intro a _ b _
          change φ.rangeRestrict ⁅a, b⁆ ∈ ⁅(⊤ : Subgroup φ.range), (⊤ : Subgroup φ.range)⁆
          have h1 : φ.rangeRestrict ⁅a, b⁆ = ⁅φ.rangeRestrict a, φ.rangeRestrict b⁆ := by
            simp only [commutatorElement_def, map_mul, map_inv]
          rw [h1]
          exact Subgroup.commutator_mem_commutator
            (show φ.rangeRestrict a ∈ (⊤ : Subgroup φ.range) from trivial)
            (show φ.rangeRestrict b ∈ (⊤ : Subgroup φ.range) from trivial)
        exact hle hdD
      obtain ⟨k, hk⟩ := hcomm_p ⟨φ.rangeRestrict d, hφd_in_comm⟩
      have hφd_pk : (φ d) ^ p ^ k = 1 := by
        have hk' : (φ.rangeRestrict d) ^ p ^ k = 1 := congrArg Subtype.val hk
        have h1 : (φ d) ^ p ^ k = ((φ.rangeRestrict d) ^ p ^ k).1 := by simp
        rw [h1, hk']; rfl
      have hφd_ord_dvd1 : orderOf (φ d) ∣ p ^ k := orderOf_dvd_of_pow_eq_one hφd_pk
      have hφd_ord_dvd2 : orderOf (φ d) ∣ orderOf d := orderOf_map_dvd φ d
      have hdvd_gcd : orderOf (φ d) ∣ Nat.gcd (orderOf d) (p ^ k) :=
        Nat.dvd_gcd hφd_ord_dvd2 hφd_ord_dvd1
      rw [(hd_cop.pow_right k).gcd_eq_one, Nat.dvd_one] at hdvd_gcd
      have hφd1 : φ d = 1 := orderOf_eq_one_iff.mp hdvd_gcd
      have hconj : d * y * d⁻¹ = y := by
        have h1 : φ d ⟨y, hyP⟩ = ⟨y, hyP⟩ := by rw [hφd1]; rfl
        exact congrArg Subtype.val h1
      calc d * y = (d * y * d⁻¹) * d := by group
        _ = y * d := by rw [hconj]
  -- Step 2: Every q-element of D commutes with every element of F of order coprime to q.
  have hcomm_coprime_F : ∀ (q : ℕ), q.Prime → ∀ d ∈ D, (∃ k : ℕ, d ^ q ^ k = 1) →
      ∀ y ∈ F, (orderOf y).Coprime q → d * y = y * d := by
    intro q hq d hdD hdq y hyF hy_cop
    set H_y := Subgroup.zpowers y
    have hH_le_F : H_y ≤ F := Subgroup.zpowers_le.mpr hyF
    refine commute_of_commute_prime_pow H_y d (fun p hp z hz hz_pow => ?_) y (Subgroup.mem_zpowers y)
    have hzF : z ∈ F := hH_le_F hz
    by_cases hpdq : p = q
    · subst hpdq
      obtain ⟨k, hk⟩ := hz_pow
      have hord_z_dvd_y : orderOf z ∣ orderOf y := by
        rcases hz with ⟨n, rfl⟩
        have hpow : (y ^ n) ^ orderOf y = 1 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
            pow_orderOf_eq_one, one_zpow]
        exact orderOf_dvd_of_pow_eq_one hpow
      have hord_z_dvd_pk : orderOf z ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk
      have hdvd_gcd : orderOf z ∣ Nat.gcd (orderOf y) (p ^ k) :=
        Nat.dvd_gcd hord_z_dvd_y hord_z_dvd_pk
      rw [(hy_cop.pow_right k).gcd_eq_one, Nat.dvd_one] at hdvd_gcd
      have hz1 : z = 1 := orderOf_eq_one_iff.mp hdvd_gcd
      rw [hz1, mul_one, one_mul]
    · have hd_cop_p : (orderOf d).Coprime p := by
        obtain ⟨k, hk⟩ := hdq
        have hdvd : orderOf d ∣ q ^ k := orderOf_dvd_of_pow_eq_one hk
        have hcop_qp : (q ^ k).Coprime p :=
          ((Nat.coprime_primes hq hp).mpr (Ne.symm hpdq)).pow_left k
        exact hcop_qp.coprime_dvd_left hdvd
      exact hcomm_p_elem p hp z hzF hz_pow d hdD hd_cop_p
  -- Step 3: Commutator of an r-element and a q-element of D (r ≠ q) lies in F.
  have hcomm_in_F : ∀ (r q : ℕ), r.Prime → q.Prime → r ≠ q →
      ∀ d ∈ D, (∃ k : ℕ, d ^ r ^ k = 1) →
      ∀ s ∈ D, (∃ m : ℕ, s ^ q ^ m = 1) →
      d * s * d⁻¹ * s⁻¹ ∈ F := by
    intro r q hr hq hrq d hdD ⟨k, hdk⟩ s hsD ⟨m, hsm⟩
    apply centralizer_le_fitting F hFmax
    rw [Subgroup.mem_centralizer_iff]
    intro y hyF
    refine (commute_of_commute_prime_pow F (d * s * d⁻¹ * s⁻¹) (fun p hp z hzF hz_pow => ?_) y hyF).symm
    by_cases hpr : p = r
    · subst hpr
      have hq_cop_p : (orderOf s).Coprime p :=
        (((Nat.coprime_primes hq hr).mpr hrq.symm).pow_left m).coprime_dvd_left
          (orderOf_dvd_of_pow_eq_one hsm)
      have hdsd_mem : d * s * d⁻¹ ∈ D := hDnorm.conj_mem s hsD d
      have hdsd_pow : (d * s * d⁻¹) ^ q ^ m = 1 := by
        have h1 : (d * s * d⁻¹) ^ q ^ m = d * s ^ q ^ m * d⁻¹ := by simp
        rw [h1, hsm]; group
      have hdsd_cop : (orderOf (d * s * d⁻¹)).Coprime p :=
        (((Nat.coprime_primes hq hr).mpr hrq.symm).pow_left m).coprime_dvd_left
          (orderOf_dvd_of_pow_eq_one hdsd_pow)
      have hc1 : (d * s * d⁻¹) * z = z * (d * s * d⁻¹) :=
        hcomm_p_elem p hp z hzF hz_pow (d * s * d⁻¹) hdsd_mem hdsd_cop
      have hc2 : s * z = z * s := hcomm_p_elem p hp z hzF hz_pow s hsD hq_cop_p
      have hc2_inv : s⁻¹ * z = z * s⁻¹ := by
        calc s⁻¹ * z = s⁻¹ * (z * s) * s⁻¹ := by group
          _ = s⁻¹ * (s * z) * s⁻¹ := by rw [hc2]
          _ = z * s⁻¹ := by group
      calc d * s * d⁻¹ * s⁻¹ * z = (d * s * d⁻¹) * (s⁻¹ * z) := by group
        _ = (d * s * d⁻¹) * (z * s⁻¹) := by rw [hc2_inv]
        _ = ((d * s * d⁻¹) * z) * s⁻¹ := by group
        _ = (z * (d * s * d⁻¹)) * s⁻¹ := by rw [hc1]
        _ = z * (d * s * d⁻¹ * s⁻¹) := by group
    · have hd_cop_p : (orderOf d).Coprime p :=
        (((Nat.coprime_primes hr hp).mpr (Ne.symm hpr)).pow_left k).coprime_dvd_left
          (orderOf_dvd_of_pow_eq_one hdk)
      have hsd_mem : s * d⁻¹ * s⁻¹ ∈ D := hDnorm.conj_mem d⁻¹ (D.inv_mem hdD) s
      have hsd_pow : (s * d⁻¹ * s⁻¹) ^ r ^ k = 1 := by
        have h1 : (s * d⁻¹ * s⁻¹) ^ r ^ k = s * (d⁻¹) ^ r ^ k * s⁻¹ := by simp
        rw [h1, inv_pow, hdk, inv_one]; group
      have hsd_cop : (orderOf (s * d⁻¹ * s⁻¹)).Coprime p :=
        (((Nat.coprime_primes hr hp).mpr (Ne.symm hpr)).pow_left k).coprime_dvd_left
          (orderOf_dvd_of_pow_eq_one hsd_pow)
      have hc1 : d * z = z * d := hcomm_p_elem p hp z hzF hz_pow d hdD hd_cop_p
      have hc2 : (s * d⁻¹ * s⁻¹) * z = z * (s * d⁻¹ * s⁻¹) :=
        hcomm_p_elem p hp z hzF hz_pow (s * d⁻¹ * s⁻¹) hsd_mem hsd_cop
      calc d * s * d⁻¹ * s⁻¹ * z = d * ((s * d⁻¹ * s⁻¹) * z) := by group
        _ = d * (z * (s * d⁻¹ * s⁻¹)) := by rw [hc2]
        _ = (d * z) * (s * d⁻¹ * s⁻¹) := by group
        _ = (z * d) * (s * d⁻¹ * s⁻¹) := by rw [hc1]
        _ = z * (d * s * d⁻¹ * s⁻¹) := by group
  -- Step 4: Every Sylow q-subgroup S of D is normal in D, hence D is nilpotent, hence D ≤ F.
  have hDnil : Group.IsNilpotent D := by
    refine ((Group.isNilpotent_of_finite_tfae (G := D)).out 0 3 (by rfl) (by rfl)).mpr ?_
    intro q hqFact S
    have hq : q.Prime := hqFact.out
    have : Fact q.Prime := hqFact
    set N : Subgroup D := Subgroup.normalizer (S : Subgroup D)
    -- First show P_q ∩ D ≤ S
    obtain ⟨Pq_sy⟩ : Nonempty (Sylow q F) := inferInstance
    have hPq_normF : (Pq_sy : Subgroup F).Normal := hFnil_sylow q hqFact Pq_sy
    have : (Pq_sy : Subgroup F).Normal := hPq_normF
    set PqG : Subgroup G := (Pq_sy : Subgroup F).map F.subtype
    have hPqG_normG : PqG.Normal := by
      constructor
      rintro _ ⟨x, hxP, rfl⟩ g
      refine ⟨⟨g * x.1 * g⁻¹, hFnorm.conj_mem x.1 x.2 g⟩, ?_, rfl⟩
      apply isPGroup_pow_mem_normal_sylow Pq_sy
      obtain ⟨k, hk⟩ := Pq_sy.2 ⟨x, hxP⟩
      refine ⟨k, Subtype.ext ?_⟩
      change (g * x.1 * g⁻¹) ^ q ^ k = 1
      have h1 : (g * x.1 * g⁻¹) ^ q ^ k = g * x.1 ^ q ^ k * g⁻¹ := by simp
      have hxk : x.1 ^ q ^ k = 1 := congrArg (fun z : Pq_sy => z.1.1) hk
      rw [h1, hxk]; group
    set PqD : Subgroup D := PqG.subgroupOf D
    have hPqD_norm : PqD.Normal := by
      constructor
      intro x hx g
      exact hPqG_normG.conj_mem x.1 hx g.1
    have hPqD_p : IsPGroup q PqD := by
      rintro ⟨x, ⟨y, hyP, hyx⟩⟩
      obtain ⟨k, hk⟩ := Pq_sy.2 ⟨y, hyP⟩
      refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
      change x.1 ^ q ^ k = 1
      change y.1 = x.1 at hyx
      rw [← hyx]
      exact congrArg (fun z : Pq_sy => z.1.1) hk
    have hPqD_le_S : PqD ≤ S := normal_pSubgroup_le_sylow hPqD_p S
    -- Next show that for every prime r and some R : Sylow r D, R ≤ N.
    have hsy_le_N : ∀ (r : ℕ) [Fact r.Prime], ∃ R : Sylow r D, (R : Subgroup D) ≤ N := by
      intro r hrFact
      have hr : r.Prime := hrFact.out
      by_cases hrq : r = q
      · subst hrq
        exact ⟨S, Subgroup.le_normalizer⟩
      · obtain ⟨R⟩ : Nonempty (Sylow r D) := inferInstance
        refine ⟨R, fun d hdR => ?_⟩
        rw [Subgroup.mem_normalizer_iff]
        intro s
        have hconj_in : ∀ (d' : D), d' ∈ R → ∀ (s' : D), s' ∈ (S : Subgroup D) →
            d' * s' * d'⁻¹ ∈ (S : Subgroup D) := by
          intro d' hd' s' hs'
          obtain ⟨k, hk⟩ := R.2 ⟨d', hd'⟩
          obtain ⟨m, hm⟩ := S.2 ⟨s', hs'⟩
          have hd'pow : d'.1 ^ r ^ k = 1 := congrArg (fun z : R => z.1.1) hk
          have hs'pow : s'.1 ^ q ^ m = 1 := congrArg (fun z : S => z.1.1) hm
          set f : G := d'.1 * s'.1 * d'.1⁻¹ * s'.1⁻¹
          have hfF : f ∈ F := hcomm_in_F r q hr hq hrq d'.1 d'.2 ⟨k, hd'pow⟩ s'.1 s'.2 ⟨m, hs'pow⟩
          have hfD : f ∈ D := D.mul_mem (D.mul_mem (D.mul_mem d'.2 s'.2) (D.inv_mem d'.2)) (D.inv_mem s'.2)
          -- Split f = f2 * f1 into q'-part f2 and q-part f1
          set a := (orderOf f).factorization q
          set b := orderOf f / q ^ a
          have hqa_dvd : q ^ a ∣ orderOf f := Nat.ordProj_dvd (orderOf f) q
          have hmul : q ^ a * b = orderOf f := Nat.mul_div_cancel' hqa_dvd
          have hndvd : ¬ q ∣ b := by
            intro hqb
            have hqa1 : q ^ (a + 1) ∣ orderOf f := by
              rw [pow_succ, ← hmul]; exact mul_dvd_mul_left (q ^ a) hqb
            have hle := (Nat.Prime.pow_dvd_iff_le_factorization hq (orderOf_pos f).ne').mp hqa1
            omega
          have hcop : (q ^ a).Coprime b :=
            ((Nat.Prime.coprime_iff_not_dvd hq).mpr hndvd).pow_left a
          have hbez : ((q ^ a : ℕ) : ℤ) * Nat.gcdA (q ^ a) b + (b : ℤ) * Nat.gcdB (q ^ a) b = 1 := by
            have h := Nat.gcd_eq_gcd_ab (q ^ a) b
            rw [hcop.gcd_eq_one] at h
            exact h.symm
          set u := Nat.gcdA (q ^ a) b
          set v := Nat.gcdB (q ^ a) b
          set f1 := (f ^ b) ^ v
          set f2 := (f ^ q ^ a) ^ u
          have hf_eq : f = f2 * f1 := by
            calc f = f ^ (1 : ℤ) := (zpow_one f).symm
              _ = f ^ (((q ^ a : ℕ) : ℤ) * u + (b : ℤ) * v) := by rw [hbez]
              _ = f ^ (((q ^ a : ℕ) : ℤ) * u) * f ^ ((b : ℤ) * v) := zpow_add f _ _
              _ = (f ^ q ^ a) ^ u * (f ^ b) ^ v := by
                  rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
          have hf1F : f1 ∈ F := F.zpow_mem (F.pow_mem hfF b) v
          have hf1D : f1 ∈ D := D.zpow_mem (D.pow_mem hfD b) v
          have hf1_pow : f1 ^ q ^ a = 1 := by
            change ((f ^ b) ^ v) ^ q ^ a = 1
            rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← pow_mul, mul_comm,
              hmul, pow_orderOf_eq_one, one_zpow]
          have hf1_in_S : (⟨f1, hf1D⟩ : D) ∈ (S : Subgroup D) := by
            apply hPqD_le_S
            refine ⟨⟨f1, hf1F⟩, isPGroup_pow_mem_normal_sylow Pq_sy ⟨a, Subtype.ext hf1_pow⟩, rfl⟩
          have hf1s_in_S : (⟨f1, hf1D⟩ : D) * s' ∈ (S : Subgroup D) := S.mul_mem hf1_in_S hs'
          obtain ⟨t, ht⟩ := S.2 ⟨⟨f1, hf1D⟩ * s', hf1s_in_S⟩
          have hf1s_pow : (f1 * s'.1) ^ q ^ t = 1 := congrArg (fun z : S => z.1.1) ht
          have hf2F : f2 ∈ F := F.zpow_mem (F.pow_mem hfF (q ^ a)) u
          have hf2_pow_b : f2 ^ b = 1 := by
            change ((f ^ q ^ a) ^ u) ^ b = 1
            rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← pow_mul,
              hmul, pow_orderOf_eq_one, one_zpow]
          have hf2_cop : (orderOf f2).Coprime q :=
            ((Nat.Prime.coprime_iff_not_dvd hq).mpr hndvd).symm.coprime_dvd_left
              (orderOf_dvd_of_pow_eq_one hf2_pow_b)
          have hs'_comm_f2 : s'.1 * f2 = f2 * s'.1 :=
            hcomm_coprime_F q hq s'.1 s'.2 ⟨m, hs'pow⟩ f2 hf2F hf2_cop
          have hf1_comm_f2 : f1 * f2 = f2 * f1 := by
            change (f ^ b) ^ v * (f ^ q ^ a) ^ u = (f ^ q ^ a) ^ u * (f ^ b) ^ v
            rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
            exact (Commute.zpow_zpow_self f _ _).eq
          have hf1s_comm_f2 : (f1 * s'.1) * f2 = f2 * (f1 * s'.1) := by
            calc f1 * s'.1 * f2 = f1 * (s'.1 * f2) := by group
              _ = f1 * (f2 * s'.1) := by rw [hs'_comm_f2]
              _ = (f1 * f2) * s'.1 := by group
              _ = (f2 * f1) * s'.1 := by rw [hf1_comm_f2]
              _ = f2 * (f1 * s'.1) := by group
          have hconj_eq : d'.1 * s'.1 * d'.1⁻¹ = f2 * (f1 * s'.1) := by
            calc d'.1 * s'.1 * d'.1⁻¹ = f * s'.1 := by simp only [f]; group
              _ = (f2 * f1) * s'.1 := by rw [hf_eq]
              _ = f2 * (f1 * s'.1) := by group
          have hconj_pow : (d'.1 * s'.1 * d'.1⁻¹) ^ q ^ m = 1 := by
            have h1 : (d'.1 * s'.1 * d'.1⁻¹) ^ q ^ m = d'.1 * s'.1 ^ q ^ m * d'.1⁻¹ := by simp
            rw [h1, hs'pow]; group
          have hconj_comm_f1s : Commute (d'.1 * s'.1 * d'.1⁻¹) (f1 * s'.1)⁻¹ := by
            have hc : Commute (d'.1 * s'.1 * d'.1⁻¹) (f1 * s'.1) := by
              change (d'.1 * s'.1 * d'.1⁻¹) * (f1 * s'.1) = (f1 * s'.1) * (d'.1 * s'.1 * d'.1⁻¹)
              rw [hconj_eq]
              calc f2 * (f1 * s'.1) * (f1 * s'.1) = (f2 * (f1 * s'.1)) * (f1 * s'.1) := rfl
                _ = ((f1 * s'.1) * f2) * (f1 * s'.1) := by rw [← hf1s_comm_f2]
                _ = (f1 * s'.1) * (f2 * (f1 * s'.1)) := by group
            exact hc.inv_right
          have hf2_pow_q : f2 ^ q ^ (m + t) = 1 := by
            have hf2_eq : f2 = (d'.1 * s'.1 * d'.1⁻¹) * (f1 * s'.1)⁻¹ := by
              rw [hconj_eq]; group
            rw [hf2_eq, hconj_comm_f1s.mul_pow, inv_pow]
            have h1 : (d'.1 * s'.1 * d'.1⁻¹) ^ q ^ (m + t) = 1 := by
              rw [pow_add, pow_mul, hconj_pow, one_pow]
            have h2 : (f1 * s'.1) ^ q ^ (m + t) = 1 := by
              rw [add_comm, pow_add, pow_mul, hf1s_pow, one_pow]
            rw [h1, h2, inv_one, mul_one]
          have hf2_eq1 : f2 = 1 := by
            have hdvd1 : orderOf f2 ∣ q ^ (m + t) := orderOf_dvd_of_pow_eq_one hf2_pow_q
            have hdvd_gcd : orderOf f2 ∣ Nat.gcd (orderOf f2) (q ^ (m + t)) :=
              Nat.dvd_gcd dvd_rfl hdvd1
            rw [(hf2_cop.pow_right (m + t)).gcd_eq_one, Nat.dvd_one] at hdvd_gcd
            exact orderOf_eq_one_iff.mp hdvd_gcd
          have hfinal : d' * s' * d'⁻¹ = ⟨f1, hf1D⟩ * s' := by
            apply Subtype.ext
            change d'.1 * s'.1 * d'.1⁻¹ = f1 * s'.1
            rw [hconj_eq, hf2_eq1, one_mul]
          rw [hfinal]
          exact hf1s_in_S
        constructor
        · intro hs
          exact hconj_in d hdR s hs
        · intro hds
          have h1 := hconj_in d⁻¹ (R.inv_mem hdR) (d * s * d⁻¹) hds
          have heq : d⁻¹ * (d * s * d⁻¹) * (d⁻¹)⁻¹ = s := by group
          rwa [heq] at h1
    -- Since N contains a Sylow r-subgroup for every prime r, Nat.card N = Nat.card D, so N = ⊤.
    have hcard_eq : Nat.card N = Nat.card D := by
      have hdvd_ND : Nat.card N ∣ Nat.card D := Subgroup.card_subgroup_dvd_card N
      have hD_pos : 0 < Nat.card D := Nat.card_pos
      have hN_pos : 0 < Nat.card N := Nat.card_pos
      have hdvd_DN : Nat.card D ∣ Nat.card N := by
        rw [Nat.dvd_iff_prime_pow_dvd_dvd]
        intro r k hr hpk
        have : Fact r.Prime := ⟨hr⟩
        obtain ⟨R, hRN⟩ := hsy_le_N r
        have hR_card : Nat.card (R : Subgroup D) = r ^ (Nat.card D).factorization r :=
          Sylow.card_eq_multiplicity R
        have hR_dvd_N : Nat.card (R : Subgroup D) ∣ Nat.card N :=
          Subgroup.card_dvd_of_le hRN
        have hk_le : k ≤ (Nat.card D).factorization r :=
          (Nat.Prime.pow_dvd_iff_le_factorization hr hD_pos.ne').mp hpk
        exact (pow_dvd_pow r hk_le).trans (hR_card ▸ hR_dvd_N)
      exact Nat.dvd_antisymm hdvd_ND hdvd_DN
    have hNtop : N = ⊤ := by
      have := Fintype.ofFinite D
      have := Fintype.ofFinite N
      have := Fintype.ofFinite (⊤ : Subgroup D)
      rw [eq_top_iff]
      by_contra hnot
      have hlt : N < ⊤ := lt_top_iff_ne_top.mpr (fun h => hnot (le_of_eq h.symm))
      have hcard_lt : Nat.card N < Nat.card (⊤ : Subgroup D) := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hlt)
      have htop_card : Nat.card (⊤ : Subgroup D) = Nat.card D :=
        Nat.card_congr Subgroup.topEquiv.toEquiv
      omega
    exact Subgroup.normalizer_eq_top_iff.mp hNtop
  exact hFmax D hDnorm hDnil

end OMA.Green5R2H1

theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.H1 :=
  OMA.Green5R2H1.main_theorem_H1
