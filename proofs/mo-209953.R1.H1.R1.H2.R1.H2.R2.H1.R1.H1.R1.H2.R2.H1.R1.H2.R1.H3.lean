import OMAReductions.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @leonardofz, PR #353778, for the proof of the Green 5 step.
-- Adapted Bender–Glauberman Theorem 9.1 to the matching MO 209953 target.
-- The import and conclusion are retargeted. The original argument is preserved.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/93dd236f750e900c4de95ba02f25360653e71b91/proofs/Green5.green_5.variants.kedlaya.R2.H2.R1.H2.R1.H2.R1.H3.lean

/-!
# Bender-Glauberman Theorem 9.1 (Uniqueness from Coprime Containment)

Proof of Green5.green_5.variants.kedlaya.R2.H2.R1.H2.R1.H2.R1.H3:
in a minimal simple group S of odd order, if M is a maximal subgroup containing an
elementary abelian p-subgroup B of order >= p^2 and every B-invariant p'-subgroup of S
lies in M, then M is the unique maximal subgroup containing B.
-/

-- Problem: Green5.green_5.variants.kedlaya.R2.H2.R1.H2.R1.H2.R1.H3
-- Credit: @leonardofz

open Subgroup
open scoped commutatorElement Pointwise

namespace OMA.Green5R2H3

/- ### Part 1: Sylow, Nilpotency, and Fitting Subgroup -/

lemma isNilpotent_iff_sylow_normal {G : Type*} [Group G] [Finite G] :
    Group.IsNilpotent G ↔ ∀ (p : ℕ), Fact p.Prime → ∀ (P : Sylow p G), (P : Subgroup G).Normal :=
  (Group.isNilpotent_of_finite_tfae (G := G)).out 0 3 (by rfl) (by rfl)

lemma normalizerCondition_of_isNilpotent {G : Type*} [Group G] [Finite G] (h : Group.IsNilpotent G) :
    NormalizerCondition G :=
  ((Group.isNilpotent_of_finite_tfae (G := G)).out 0 1 (by rfl) (by rfl)).mp h

lemma isNilpotent_of_mulEquiv {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (hA : Group.IsNilpotent A) (e : A ≃* B) : Group.IsNilpotent B := by
  rw [isNilpotent_iff_sylow_normal]
  intro p hp P
  have : Fact p.Prime := hp
  set Q_sub : Subgroup A := (P : Subgroup B).comap e.toMonoidHom
  have hQp : IsPGroup p Q_sub := by
    rintro ⟨a, ha⟩
    obtain ⟨k, hk⟩ := P.2 ⟨e a, ha⟩
    refine ⟨k, Subtype.ext (e.injective ?_)⟩
    change e (a ^ p ^ k) = e 1
    rw [map_pow, map_one]
    exact congrArg Subtype.val hk
  obtain ⟨Q, hQle⟩ := hQp.exists_le_sylow
  have hQnorm : (Q : Subgroup A).Normal := isNilpotent_iff_sylow_normal.mp hA p hp Q
  have hQeq : Q_sub = Q := by
    apply Subgroup.eq_of_le_of_card_ge hQle
    have h1 : Nat.card Q_sub = Nat.card (P : Subgroup B) :=
      Nat.card_congr (Equiv.ofBijective (fun x : Q_sub => (⟨e x.1, x.2⟩ : P))
        ⟨fun x y h => Subtype.ext (e.injective (congrArg Subtype.val h)),
         fun y => ⟨⟨e.symm y.1, show e (e.symm y.1) ∈ (P : Subgroup B) by simp [y.2]⟩,
           Subtype.ext (by simp)⟩⟩)
    rw [h1, Sylow.card_eq_multiplicity P, Sylow.card_eq_multiplicity Q, Nat.card_congr e.toEquiv]
  constructor
  intro b hb g
  have h1 := hQnorm.conj_mem (e.symm b)
    (hQeq ▸ (show e (e.symm b) ∈ (P : Subgroup B) by simp [hb])) (e.symm g)
  rw [← hQeq] at h1
  have h2 : e (e.symm g * e.symm b * (e.symm g)⁻¹) ∈ (P : Subgroup B) := h1
  simpa using h2

lemma sylow_eq_of_normal {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P Q : Sylow p G) [hP : (P : Subgroup G).Normal] : Q = P := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
  exact Sylow.smul_eq_iff_mem_normalizer.mpr
    (Subgroup.normalizer_eq_top_iff.mpr hP ▸ Subgroup.mem_top g)

lemma isPGroup_pow_mem_normal_sylow {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) [hP : (P : Subgroup G).Normal] {x : G} (hx : ∃ k : ℕ, x ^ p ^ k = 1) :
    x ∈ P := by
  have hz : IsPGroup p (Subgroup.zpowers x) := by
    rintro ⟨_, ⟨n, rfl⟩⟩
    obtain ⟨k, hk⟩ := hx
    refine ⟨k, Subtype.ext ?_⟩
    change (x ^ n) ^ p ^ k = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hk, one_zpow]
  obtain ⟨Q, hQ⟩ := hz.exists_le_sylow
  rw [sylow_eq_of_normal P Q] at hQ
  exact hQ (Subgroup.mem_zpowers x)

lemma normal_map_sylow_of_nilpotent {G : Type*} [Group G] [Finite G]
    {N : Subgroup G} [hN : N.Normal] (hNnil : Group.IsNilpotent N)
    {p : ℕ} [hp : Fact p.Prime] (P : Sylow p N) :
    ((P : Subgroup N).map N.subtype).Normal := by
  have hPnorm : (P : Subgroup N).Normal :=
    isNilpotent_iff_sylow_normal.mp hNnil p hp P
  have : (P : Subgroup N).Normal := hPnorm
  constructor
  rintro _ ⟨x, hxP, rfl⟩ g
  refine ⟨⟨g * x.1 * g⁻¹, hN.conj_mem x.1 x.2 g⟩, ?_, rfl⟩
  apply isPGroup_pow_mem_normal_sylow P
  obtain ⟨k, hk⟩ := P.2 ⟨x, hxP⟩
  refine ⟨k, Subtype.ext ?_⟩
  change (g * x.1 * g⁻¹) ^ p ^ k = 1
  have h1 : (g * x.1 * g⁻¹) ^ p ^ k = g * x.1 ^ p ^ k * g⁻¹ := by simp
  have hxk : x.1 ^ p ^ k = 1 := congrArg (fun z : P => z.1.1) hk
  rw [h1, hxk]; group

lemma card_sup_dvd_mul_of_normal {G : Type*} [Group G] [Finite G]
    (A B : Subgroup G) [hA : A.Normal] :
    Nat.card (A ⊔ B : Subgroup G) ∣ Nat.card A * Nat.card B := by
  have hmem : ∀ x ∈ A ⊔ B, ∃ a ∈ A, ∃ b ∈ B, a * b = x := by
    intro x hx
    exact Subgroup.mem_sup_of_normal_left.mp hx
  set K : Subgroup B := A.subgroupOf B
  have hKnorm : K.Normal := by
    constructor
    intro x hx b
    exact hA.conj_mem x.1 hx b.1
  set A' : Subgroup (A ⊔ B : Subgroup G) := A.subgroupOf (A ⊔ B)
  have hA'norm : A'.Normal := by
    constructor
    intro x hx g
    exact hA.conj_mem x.1 hx g.1
  let φ : B →* (A ⊔ B : Subgroup G) ⧸ A' :=
    (QuotientGroup.mk' A').comp (Subgroup.inclusion le_sup_right)
  have hφ_surj : Function.Surjective φ := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk'_surjective A' q
    obtain ⟨a, ha, b, hb, rfl⟩ := hmem x hx
    refine ⟨⟨b, hb⟩, ?_⟩
    change (QuotientGroup.mk (⟨b, Subgroup.mem_sup_right hb⟩ : (A ⊔ B : Subgroup G)) :
      (A ⊔ B : Subgroup G) ⧸ A') = QuotientGroup.mk (⟨a * b, hx⟩ : (A ⊔ B : Subgroup G))
    rw [QuotientGroup.eq]
    change b⁻¹ * (a * b) ∈ A
    have h1 := hA.conj_mem a ha b⁻¹
    simpa [mul_assoc] using h1
  have hcard_q : Nat.card ((A ⊔ B : Subgroup G) ⧸ A') ∣ Nat.card B := by
    have h1 : Nat.card (B ⧸ φ.ker) = Nat.card ((A ⊔ B : Subgroup G) ⧸ A') :=
      Nat.card_congr ((QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv)
    rw [← h1]
    exact ⟨Nat.card φ.ker, (Subgroup.card_mul_index φ.ker).symm.trans (mul_comm _ _)⟩
  have hcard_A' : Nat.card A' = Nat.card A :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : A ≤ A ⊔ B)).toEquiv
  have hmul : Nat.card (A ⊔ B : Subgroup G) =
      Nat.card A' * Nat.card ((A ⊔ B : Subgroup G) ⧸ A') := by
    exact (Subgroup.card_mul_index A').symm
  rw [hmul, hcard_A']
  exact mul_dvd_mul_left (Nat.card A) hcard_q

lemma isNilpotent_sup_of_normal {G : Type*} [Group G] [Finite G]
    (N1 N2 : Subgroup G) [hN1 : N1.Normal] [hN2 : N2.Normal]
    (h1 : Group.IsNilpotent N1) (h2 : Group.IsNilpotent N2) :
    Group.IsNilpotent (N1 ⊔ N2 : Subgroup G) := by
  refine ((Group.isNilpotent_of_finite_tfae (G := (N1 ⊔ N2 : Subgroup G))).out 0 3 (by rfl) (by rfl)).mpr ?_
  intro q hqFact S
  have hq : q.Prime := hqFact.out
  have : Fact q.Prime := hqFact
  obtain ⟨Q1⟩ : Nonempty (Sylow q N1) := inferInstance
  obtain ⟨Q2⟩ : Nonempty (Sylow q N2) := inferInstance
  set Q1G : Subgroup G := (Q1 : Subgroup N1).map N1.subtype
  set Q2G : Subgroup G := (Q2 : Subgroup N2).map N2.subtype
  have hQ1G_norm : Q1G.Normal := normal_map_sylow_of_nilpotent h1 Q1
  have hQ2G_norm : Q2G.Normal := normal_map_sylow_of_nilpotent h2 Q2
  have hQ1G_p : IsPGroup q Q1G := by
    rintro ⟨_, ⟨x, hx, rfl⟩⟩
    obtain ⟨k, hk⟩ := Q1.2 ⟨x, hx⟩
    exact ⟨k, Subtype.ext (congrArg (fun z : Q1 => z.1.1) hk)⟩
  have hQ2G_p : IsPGroup q Q2G := by
    rintro ⟨_, ⟨x, hx, rfl⟩⟩
    obtain ⟨k, hk⟩ := Q2.2 ⟨x, hx⟩
    exact ⟨k, Subtype.ext (congrArg (fun z : Q2 => z.1.1) hk)⟩
  set QG : Subgroup G := Q1G ⊔ Q2G
  have hQG_le : QG ≤ N1 ⊔ N2 := sup_le ((Subgroup.map_subtype_le _).trans le_sup_left)
    ((Subgroup.map_subtype_le _).trans le_sup_right)
  have hQG_norm : QG.Normal := inferInstance
  set Q : Subgroup (N1 ⊔ N2 : Subgroup G) := QG.subgroupOf (N1 ⊔ N2)
  have hQ_norm : Q.Normal := by
    constructor
    intro x hx g
    exact hQG_norm.conj_mem x.1 hx g.1
  have hQ_p : IsPGroup q Q := by
    rw [IsPGroup.iff_card]
    have hcard_Q : Nat.card Q = Nat.card QG :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hQG_le).toEquiv
    rw [hcard_Q]
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hQ1G_p
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hQ2G_p
    have hdvd : Nat.card QG ∣ q ^ (a + b) := by
      rw [pow_add, ← ha, ← hb]
      exact card_sup_dvd_mul_of_normal Q1G Q2G
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hq).mp hdvd
    exact ⟨k, hk⟩
  -- Show the quotient (N1 ⊔ N2) ⧸ Q has order coprime to q
  set π := QuotientGroup.mk' Q
  set H := (N1 ⊔ N2 : Subgroup G) ⧸ Q
  set A1 : Subgroup H := (N1.subgroupOf (N1 ⊔ N2)).map π
  set A2 : Subgroup H := (N2.subgroupOf (N1 ⊔ N2)).map π
  have hN1_norm_sup : (N1.subgroupOf (N1 ⊔ N2)).Normal := by
    constructor; intro x hx g; exact hN1.conj_mem x.1 hx g.1
  have hA1_norm : A1.Normal := hN1_norm_sup.map π (QuotientGroup.mk'_surjective Q)
  have hA1_cop : ¬ q ∣ Nat.card A1 := by
    have hQ1_norm : (Q1 : Subgroup N1).Normal :=
      isNilpotent_iff_sylow_normal.mp h1 q hqFact Q1
    have : (Q1 : Subgroup N1).Normal := hQ1_norm
    let f1 : N1 →* A1 :=
      { toFun := fun x => ⟨π ⟨x.1, Subgroup.mem_sup_left x.2⟩,
          ⟨⟨x.1, Subgroup.mem_sup_left x.2⟩, x.2, rfl⟩⟩
        map_one' := by apply Subtype.ext; exact map_one π
        map_mul' := fun x y => Subtype.ext (by
          exact map_mul π ⟨x.1, Subgroup.mem_sup_left x.2⟩ ⟨y.1, Subgroup.mem_sup_left y.2⟩) }
    have hf1_surj : Function.Surjective f1 := by
      rintro ⟨_, ⟨⟨x, hx⟩, hx1, rfl⟩⟩
      exact ⟨⟨x, hx1⟩, rfl⟩
    have hQ1_le_ker : (Q1 : Subgroup N1) ≤ f1.ker := by
      intro x hx
      change f1 x = 1
      apply Subtype.ext
      change π ⟨x.1, Subgroup.mem_sup_left x.2⟩ = 1
      exact (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.mem_sup_left (⟨x, hx, rfl⟩ : x.1 ∈ Q1G))
    have hcard_dvd : Nat.card A1 ∣ Nat.card (N1 ⧸ (Q1 : Subgroup N1)) := by
      have hker_card : Nat.card (N1 ⧸ f1.ker) = Nat.card A1 :=
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f1 hf1_surj).toEquiv
      rw [← hker_card]
      have h1' : Nat.card (N1 ⧸ f1.ker) * Nat.card f1.ker = Nat.card N1 := by
        rw [mul_comm]; exact Subgroup.card_mul_index f1.ker
      have h2' : Nat.card (N1 ⧸ (Q1 : Subgroup N1)) * Nat.card (Q1 : Subgroup N1) = Nat.card N1 := by
        rw [mul_comm]; exact Subgroup.card_mul_index (Q1 : Subgroup N1)
      obtain ⟨t, ht⟩ := Subgroup.card_dvd_of_le hQ1_le_ker
      refine ⟨t, ?_⟩
      have hpos : 0 < Nat.card (Q1 : Subgroup N1) := Nat.card_pos
      have hmul' : Nat.card (N1 ⧸ (Q1 : Subgroup N1)) * Nat.card (Q1 : Subgroup N1) =
          (Nat.card (N1 ⧸ f1.ker) * t) * Nat.card (Q1 : Subgroup N1) := by
        rw [h2', ← h1', ht]; ring
      exact Nat.eq_of_mul_eq_mul_right hpos hmul'
    have hnot : ¬ q ∣ Nat.card (N1 ⧸ (Q1 : Subgroup N1)) := by
      have hmul' : Nat.card (Q1 : Subgroup N1) * Nat.card (N1 ⧸ (Q1 : Subgroup N1)) = Nat.card N1 :=
        Subgroup.card_mul_index (Q1 : Subgroup N1)
      have hQ1card : Nat.card (Q1 : Subgroup N1) = q ^ (Nat.card N1).factorization q :=
        Sylow.card_eq_multiplicity Q1
      intro hq_dvd
      have hdvd' : q ^ ((Nat.card N1).factorization q + 1) ∣ Nat.card N1 := by
        rw [pow_succ, ← hQ1card, ← hmul']
        exact mul_dvd_mul_left _ hq_dvd
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hq (Nat.card_pos (α := N1)).ne').mp hdvd'
      omega
    exact fun hq' => hnot (hq'.trans hcard_dvd)
  have hA2_cop : ¬ q ∣ Nat.card A2 := by
    have hQ2_norm : (Q2 : Subgroup N2).Normal :=
      isNilpotent_iff_sylow_normal.mp h2 q hqFact Q2
    have : (Q2 : Subgroup N2).Normal := hQ2_norm
    let f2 : N2 →* A2 :=
      { toFun := fun x => ⟨π ⟨x.1, Subgroup.mem_sup_right x.2⟩,
          ⟨⟨x.1, Subgroup.mem_sup_right x.2⟩, x.2, rfl⟩⟩
        map_one' := by apply Subtype.ext; exact map_one π
        map_mul' := fun x y => Subtype.ext (by
          exact map_mul π ⟨x.1, Subgroup.mem_sup_right x.2⟩ ⟨y.1, Subgroup.mem_sup_right y.2⟩) }
    have hf2_surj : Function.Surjective f2 := by
      rintro ⟨_, ⟨⟨x, hx⟩, hx2, rfl⟩⟩
      exact ⟨⟨x, hx2⟩, rfl⟩
    have hQ2_le_ker : (Q2 : Subgroup N2) ≤ f2.ker := by
      intro x hx
      change f2 x = 1
      apply Subtype.ext
      change π ⟨x.1, Subgroup.mem_sup_right x.2⟩ = 1
      exact (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.mem_sup_right (⟨x, hx, rfl⟩ : x.1 ∈ Q2G))
    have hcard_dvd : Nat.card A2 ∣ Nat.card (N2 ⧸ (Q2 : Subgroup N2)) := by
      have hker_card : Nat.card (N2 ⧸ f2.ker) = Nat.card A2 :=
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f2 hf2_surj).toEquiv
      rw [← hker_card]
      have h1' : Nat.card (N2 ⧸ f2.ker) * Nat.card f2.ker = Nat.card N2 := by
        rw [mul_comm]; exact Subgroup.card_mul_index f2.ker
      have h2' : Nat.card (N2 ⧸ (Q2 : Subgroup N2)) * Nat.card (Q2 : Subgroup N2) = Nat.card N2 := by
        rw [mul_comm]; exact Subgroup.card_mul_index (Q2 : Subgroup N2)
      obtain ⟨t, ht⟩ := Subgroup.card_dvd_of_le hQ2_le_ker
      refine ⟨t, ?_⟩
      have hpos : 0 < Nat.card (Q2 : Subgroup N2) := Nat.card_pos
      have hmul' : Nat.card (N2 ⧸ (Q2 : Subgroup N2)) * Nat.card (Q2 : Subgroup N2) =
          (Nat.card (N2 ⧸ f2.ker) * t) * Nat.card (Q2 : Subgroup N2) := by
        rw [h2', ← h1', ht]; ring
      exact Nat.eq_of_mul_eq_mul_right hpos hmul'
    have hnot : ¬ q ∣ Nat.card (N2 ⧸ (Q2 : Subgroup N2)) := by
      have hmul' : Nat.card (Q2 : Subgroup N2) * Nat.card (N2 ⧸ (Q2 : Subgroup N2)) = Nat.card N2 :=
        Subgroup.card_mul_index (Q2 : Subgroup N2)
      have hQ2card : Nat.card (Q2 : Subgroup N2) = q ^ (Nat.card N2).factorization q :=
        Sylow.card_eq_multiplicity Q2
      intro hq_dvd
      have hdvd' : q ^ ((Nat.card N2).factorization q + 1) ∣ Nat.card N2 := by
        rw [pow_succ, ← hQ2card, ← hmul']
        exact mul_dvd_mul_left _ hq_dvd
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hq (Nat.card_pos (α := N2)).ne').mp hdvd'
      omega
    exact fun hq' => hnot (hq'.trans hcard_dvd)
  have hA1A2_top : A1 ⊔ A2 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk'_surjective Q x
    obtain ⟨n1, hn1, n2, hn2, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
    have heq : (⟨n1 * n2, hg⟩ : (N1 ⊔ N2 : Subgroup G)) =
        ⟨n1, Subgroup.mem_sup_left hn1⟩ * ⟨n2, Subgroup.mem_sup_right hn2⟩ := rfl
    rw [heq, map_mul]
    exact mul_mem (Subgroup.mem_sup_left ⟨⟨n1, Subgroup.mem_sup_left hn1⟩, hn1, rfl⟩)
      (Subgroup.mem_sup_right ⟨⟨n2, Subgroup.mem_sup_right hn2⟩, hn2, rfl⟩)
  have hH_cop : ¬ q ∣ Nat.card H := by
    have hdvd : Nat.card (A1 ⊔ A2 : Subgroup H) ∣ Nat.card A1 * Nat.card A2 :=
      card_sup_dvd_mul_of_normal A1 A2
    rw [hA1A2_top, Subgroup.card_top] at hdvd
    intro hqH
    rcases hq.dvd_mul.mp (hqH.trans hdvd) with hq1 | hq2
    · exact hA1_cop hq1
    · exact hA2_cop hq2
  have hS_le_Q : (S : Subgroup (N1 ⊔ N2 : Subgroup G)) ≤ Q := by
    intro x hx
    rw [← QuotientGroup.eq_one_iff]
    obtain ⟨k, hk⟩ := S.2 ⟨x, hx⟩
    have hpow : (π x) ^ q ^ k = 1 := by
      rw [← map_pow]
      have hk' : x ^ q ^ k = 1 := congrArg Subtype.val hk
      rw [hk', map_one]
    have hdvd1 : orderOf (π x) ∣ q ^ k := orderOf_dvd_of_pow_eq_one hpow
    have hdvd2 : orderOf (π x) ∣ Nat.card H := orderOf_dvd_natCard (π x)
    have hcop : (q ^ k).Coprime (Nat.card H) :=
      ((Nat.Prime.coprime_iff_not_dvd hq).mpr hH_cop).pow_left k
    have hdvd_gcd : orderOf (π x) ∣ Nat.gcd (q ^ k) (Nat.card H) := Nat.dvd_gcd hdvd1 hdvd2
    rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd_gcd
    exact orderOf_eq_one_iff.mp hdvd_gcd
  have hS_eq_Q : (S : Subgroup (N1 ⊔ N2 : Subgroup G)) = Q := by
    obtain ⟨S', hQS'⟩ := hQ_p.exists_le_sylow
    have hcard_le : Nat.card Q ≤ Nat.card (S : Subgroup (N1 ⊔ N2 : Subgroup G)) := by
      have h1' : Nat.card (S : Subgroup (N1 ⊔ N2 : Subgroup G)) =
          Nat.card (S' : Subgroup (N1 ⊔ N2 : Subgroup G)) := by
        rw [Sylow.card_eq_multiplicity S, Sylow.card_eq_multiplicity S']
      rw [h1']
      exact Subgroup.card_le_of_le hQS'
    exact Subgroup.eq_of_le_of_card_ge hS_le_Q hcard_le
  rwa [hS_eq_Q]

lemma exists_fitting {G : Type*} [Group G] [Finite G] :
    ∃ F : Subgroup G, F.Normal ∧ Group.IsNilpotent F ∧
      ∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F := by
  classical
  have := Fintype.ofFinite (Subgroup G)
  let Good (N : Subgroup G) : Prop := N.Normal ∧ Group.IsNilpotent N
  let S := Finset.univ.filter Good
  have hS : S.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance, inferInstance⟩⟩
  obtain ⟨F, hFS, hFmax⟩ := S.exists_max_image (fun H => Nat.card H) hS
  have ⟨hFn, hFnil⟩ := (Finset.mem_filter.mp hFS).2
  have : F.Normal := hFn
  refine ⟨F, hFn, hFnil, fun N hNn hNnil => ?_⟩
  have : N.Normal := hNn
  have hsup_good : Good (F ⊔ N) := ⟨inferInstance, isNilpotent_sup_of_normal F N hFnil hNnil⟩
  have hle_card : Nat.card (F ⊔ N : Subgroup G) ≤ Nat.card F :=
    hFmax (F ⊔ N) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsup_good⟩)
  have heq : F = F ⊔ N := Subgroup.eq_of_le_of_card_ge le_sup_left hle_card
  exact heq ▸ le_sup_right

lemma fitting_ne_bot_of_solvable {G : Type*} [Group G] [Finite G]
    [hSolv : Group.IsSolvable G] (hG : Nontrivial G)
    {F : Subgroup G} (hFmax : ∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F) :
    F ≠ ⊥ := by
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
  obtain ⟨m, hm_eq, hm_min⟩ :
      ∃ m, derivedSeries G m = ⊥ ∧ ∀ j < m, derivedSeries G j ≠ ⊥ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact absurd (h ▸ hm_eq) h0
    · exact h
  set A := derivedSeries G (m - 1)
  have hAne : A ≠ ⊥ := hm_min (m - 1) (Nat.sub_lt hm_pos Nat.one_pos)
  have hAab : ∀ a b : A, a * b = b * a := by
    intro a b
    apply Subtype.ext
    have hcomm : ⁅a.1, b.1⁆ ∈ derivedSeries G m := by
      rw [show m = (m - 1) + 1 from (Nat.sub_add_cancel hm_pos).symm, derivedSeries_succ]
      exact Subgroup.commutator_mem_commutator a.2 b.2
    rw [hm_eq, mem_bot, commutatorElement_def] at hcomm
    calc a.1 * b.1 = (a.1 * b.1 * a.1⁻¹ * b.1⁻¹) * b.1 * a.1 := by group
      _ = 1 * b.1 * a.1 := by rw [hcomm]
      _ = b.1 * a.1 := by group
  have hAnil : Group.IsNilpotent A := by
    let : CommGroup A := { (inferInstance : Group A) with mul_comm := hAab }
    infer_instance
  have hAleF : A ≤ F := hFmax A inferInstance hAnil
  intro hFbot
  exact hAne (le_bot_iff.mp (hFbot ▸ hAleF))

/- ### Part 2: `O_p(F)` and `O_{p'}(F)` for Finite Nilpotent `F` -/

lemma nilpotent_Op_and_Op' {G : Type*} [Group G] [Finite G]
    (hG : Group.IsNilpotent G) {p : ℕ} (hp : p.Prime) :
    ∃ (Op Op' : Subgroup G),
      Op.Characteristic ∧ Op'.Characteristic ∧
      IsPGroup p Op ∧ ¬ p ∣ Nat.card Op' ∧
      Op ⊔ Op' = ⊤ ∧
      (∀ x ∈ Op, ∀ y ∈ Op', x * y = y * x) ∧
      (∀ x : G, (∃ k : ℕ, x ^ p ^ k = 1) → x ∈ Op) ∧
      (∀ x : G, (orderOf x).Coprime p → x ∈ Op') := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P_sy⟩ : Nonempty (Sylow p G) := inferInstance
  set Op : Subgroup G := (P_sy : Subgroup G)
  have hOp_norm : Op.Normal :=
    isNilpotent_iff_sylow_normal.mp hG p ⟨hp⟩ P_sy
  have : Op.Normal := hOp_norm
  have hOp_mem : ∀ x : G, (∃ k : ℕ, x ^ p ^ k = 1) → x ∈ Op :=
    fun x hx => isPGroup_pow_mem_normal_sylow P_sy hx
  have hOp_char : Op.Characteristic := by
    rw [Subgroup.characteristic_iff_comap_eq]
    intro e
    ext x
    simp only [Subgroup.mem_comap]
    constructor
    · intro hx
      obtain ⟨k, hk⟩ := P_sy.2 ⟨e x, hx⟩
      apply hOp_mem
      refine ⟨k, e.injective ?_⟩
      rw [map_pow, map_one]
      exact congrArg Subtype.val hk
    · intro hx
      obtain ⟨k, hk⟩ := P_sy.2 ⟨x, hx⟩
      apply hOp_mem
      refine ⟨k, ?_⟩
      rw [← map_pow]
      have hk' : x ^ p ^ k = 1 := congrArg Subtype.val hk
      rw [hk', map_one]
  -- Define Op' as the maximum-cardinality normal p'-subgroup of G
  have := Fintype.ofFinite (Subgroup G)
  let Good (K : Subgroup G) : Prop := K.Normal ∧ ¬ p ∣ Nat.card K
  let S := Finset.univ.filter Good
  have hS : S.Nonempty := ⟨⊥, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance, by
    rw [Subgroup.card_bot]; exact hp.not_dvd_one⟩⟩
  obtain ⟨Op', hOp'S, hOp'max⟩ := S.exists_max_image (fun H => Nat.card H) hS
  have ⟨hOp'_norm, hOp'_cop⟩ := (Finset.mem_filter.mp hOp'S).2
  have : Op'.Normal := hOp'_norm
  have hOp'_contains : ∀ K : Subgroup G, K.Normal → ¬ p ∣ Nat.card K → K ≤ Op' := by
    intro K hKn hKc
    have : K.Normal := hKn
    have hsup_cop : ¬ p ∣ Nat.card (Op' ⊔ K : Subgroup G) := by
      intro hp_dvd
      have hdvd := card_sup_dvd_mul_of_normal Op' K
      rcases hp.dvd_mul.mp (hp_dvd.trans hdvd) with h1 | h2
      · exact hOp'_cop h1
      · exact hKc h2
    have hle := hOp'max (Op' ⊔ K) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, inferInstance, hsup_cop⟩)
    have heq : Op' = Op' ⊔ K := Subgroup.eq_of_le_of_card_ge le_sup_left hle
    exact heq ▸ le_sup_right
  have hOp_inf_Op' : Op ⊓ Op' = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hx1, hx2⟩
    rw [mem_bot]
    obtain ⟨k, hk⟩ := P_sy.2 ⟨x, hx1⟩
    have hpow : x ^ p ^ k = 1 := congrArg Subtype.val hk
    have hdvd1 : orderOf x ∣ p ^ k := orderOf_dvd_of_pow_eq_one hpow
    have hdvd2 : orderOf x ∣ Nat.card Op' := by
      have h1 : orderOf x = orderOf (⟨x, hx2⟩ : Op') :=
        orderOf_injective Op'.subtype Subtype.val_injective ⟨x, hx2⟩
      rw [h1]; exact orderOf_dvd_natCard (⟨x, hx2⟩ : Op')
    have hcop : (p ^ k).Coprime (Nat.card Op') :=
      ((Nat.Prime.coprime_iff_not_dvd hp).mpr hOp'_cop).pow_left k
    have hdvd_gcd : orderOf x ∣ Nat.gcd (p ^ k) (Nat.card Op') := Nat.dvd_gcd hdvd1 hdvd2
    rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd_gcd
    exact orderOf_eq_one_iff.mp hdvd_gcd
  have hcomm : ∀ x ∈ Op, ∀ y ∈ Op', x * y = y * x := by
    intro x hx y hy
    have hmem : x * y * x⁻¹ * y⁻¹ ∈ Op ⊓ Op' := by
      refine ⟨?_, ?_⟩
      · have h1 := hOp_norm.conj_mem x⁻¹ (Op.inv_mem hx) y
        have h2 := Op.mul_mem hx h1
        have heq : x * (y * x⁻¹ * y⁻¹) = x * y * x⁻¹ * y⁻¹ := by group
        rwa [heq] at h2
      · have h1 := hOp'_norm.conj_mem y hy x
        have h2 := Op'.mul_mem h1 (Op'.inv_mem hy)
        exact h2
    rw [hOp_inf_Op', mem_bot] at hmem
    calc x * y = (x * y * x⁻¹ * y⁻¹) * y * x := by group
      _ = 1 * y * x := by rw [hmem]
      _ = y * x := by group
  have hsup_top : Op ⊔ Op' = ⊤ := by
    have hcard_eq : Nat.card (Op ⊔ Op' : Subgroup G) = Nat.card G := by
      have hdvd1 : Nat.card (Op ⊔ Op' : Subgroup G) ∣ Nat.card G :=
        Subgroup.card_subgroup_dvd_card _
      have hdvd2 : Nat.card G ∣ Nat.card (Op ⊔ Op' : Subgroup G) := by
        rw [Nat.dvd_iff_prime_pow_dvd_dvd]
        intro q k hq hqk
        have : Fact q.Prime := ⟨hq⟩
        obtain ⟨Q⟩ : Nonempty (Sylow q G) := inferInstance
        have hQ_norm : (Q : Subgroup G).Normal :=
          isNilpotent_iff_sylow_normal.mp hG q ⟨hq⟩ Q
        have hQ_card : Nat.card (Q : Subgroup G) = q ^ (Nat.card G).factorization q :=
          Sylow.card_eq_multiplicity Q
        have hk_le : k ≤ (Nat.card G).factorization q :=
          (Nat.Prime.pow_dvd_iff_le_factorization hq (Nat.card_pos (α := G)).ne').mp hqk
        have hQ_le : (Q : Subgroup G) ≤ Op ⊔ Op' := by
          by_cases hqp : q = p
          · subst hqp
            rw [sylow_eq_of_normal P_sy Q]
            exact le_sup_left
          · have hQ_cop : ¬ p ∣ Nat.card (Q : Subgroup G) := by
              rw [hQ_card]
              intro hpdvd
              have := hp.dvd_of_dvd_pow hpdvd
              exact hqp ((Nat.dvd_prime hq).mp this |>.resolve_left hp.ne_one).symm
            exact (hOp'_contains Q hQ_norm hQ_cop).trans le_sup_right
        exact (pow_dvd_pow q hk_le).trans (hQ_card ▸ Subgroup.card_dvd_of_le hQ_le)
      exact Nat.dvd_antisymm hdvd1 hdvd2
    have := Fintype.ofFinite G
    have := Fintype.ofFinite (Op ⊔ Op' : Subgroup G)
    have := Fintype.ofFinite (⊤ : Subgroup G)
    apply Subgroup.eq_of_le_of_card_ge le_top
    rw [Subgroup.card_top, hcard_eq]
  have hOp'_mem : ∀ x : G, (orderOf x).Coprime p → x ∈ Op' := by
    intro x hx
    have hx_sup : x ∈ Op ⊔ Op' := hsup_top ▸ mem_top x
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx_sup
    have hab : Commute a b := hcomm a ha b hb
    obtain ⟨k, hk⟩ := P_sy.2 ⟨a, ha⟩
    have ha_pow : a ^ p ^ k = 1 := congrArg Subtype.val hk
    have ha1 : a = 1 := by
      have h1 : (a * b) ^ orderOf (a * b) = 1 := pow_orderOf_eq_one _
      rw [hab.mul_pow] at h1
      have ha_ord : a ^ orderOf (a * b) ∈ Op ⊓ Op' := by
        refine ⟨Op.pow_mem ha _, ?_⟩
        have heq : a ^ orderOf (a * b) = (b ^ orderOf (a * b))⁻¹ :=
          eq_inv_of_mul_eq_one_left h1
        rw [heq]; exact Op'.inv_mem (Op'.pow_mem hb _)
      rw [hOp_inf_Op', mem_bot] at ha_ord
      have hdvd1 : orderOf a ∣ orderOf (a * b) := orderOf_dvd_of_pow_eq_one ha_ord
      have hdvd2 : orderOf a ∣ p ^ k := orderOf_dvd_of_pow_eq_one ha_pow
      have hcop : (orderOf (a * b)).Coprime (p ^ k) := hx.pow_right k
      have hdvd_gcd : orderOf a ∣ Nat.gcd (orderOf (a * b)) (p ^ k) := Nat.dvd_gcd hdvd1 hdvd2
      rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd_gcd
      exact orderOf_eq_one_iff.mp hdvd_gcd
    simpa [ha1] using hb
  have hOp'_char : Op'.Characteristic := by
    rw [Subgroup.characteristic_iff_comap_eq]
    intro e
    ext x
    simp only [Subgroup.mem_comap]
    have hord : orderOf (e x) = orderOf x := orderOf_injective e.toMonoidHom e.injective x
    constructor
    · intro hx
      apply hOp'_mem
      rw [← hord]
      have hdvd : orderOf (e x) ∣ Nat.card Op' := by
        have h1 : orderOf (e x) = orderOf (⟨e x, hx⟩ : Op') :=
          orderOf_injective Op'.subtype Subtype.val_injective ⟨e x, hx⟩
        rw [h1]; exact orderOf_dvd_natCard (⟨e x, hx⟩ : Op')
      exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hOp'_cop).symm.coprime_dvd_left hdvd
    · intro hx
      apply hOp'_mem
      change (orderOf (e x)).Coprime p
      rw [hord]
      have hdvd : orderOf x ∣ Nat.card Op' := by
        have h1 : orderOf x = orderOf (⟨x, hx⟩ : Op') :=
          orderOf_injective Op'.subtype Subtype.val_injective ⟨x, hx⟩
        rw [h1]; exact orderOf_dvd_natCard (⟨x, hx⟩ : Op')
      exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hOp'_cop).symm.coprime_dvd_left hdvd
  exact ⟨Op, Op', hOp_char, hOp'_char, P_sy.2, hOp'_cop, hsup_top, hcomm, hOp_mem, hOp'_mem⟩

/- ### Part 3: Transfer-Based Normal Hall `p'`-Subgroup with Central Sylow `p`-Subgroup -/

lemma exists_normal_hall_p'_of_central_sylow {J : Type*} [Group J] [Finite J]
    {p : ℕ} (hp : p.Prime) (Z : Subgroup J)
    (hZcent : Z ≤ Subgroup.center J) (hZp : IsPGroup p Z)
    (hidx : ¬ p ∣ Nat.card (J ⧸ Z)) :
    ∃ K : Subgroup J, K.Normal ∧ ¬ p ∣ Nat.card K ∧
      ∀ x : J, (orderOf x).Coprime p → x ∈ K := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hZnorm : Z.Normal := by
    constructor
    intro z hz g
    have hcomm : g * z = z * g := Subgroup.mem_center_iff.mp (hZcent hz) g
    have heq : g * z * g⁻¹ = z := by rw [hcomm]; group
    rwa [heq]
  let : CommGroup Z :=
    { (inferInstance : Group Z) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp (hZcent b.2) a.1) }
  have := Fintype.ofFinite (J ⧸ Z)
  set π := QuotientGroup.mk' Z
  let rep : (J ⧸ Z) → J := fun q => Quotient.out q
  have hrep : ∀ q : J ⧸ Z, π (rep q) = q := fun q => Quotient.out_eq q
  let act : J → (J ⧸ Z) → (J ⧸ Z) := fun g q => π g * q
  have hact_bij : ∀ g : J, Function.Bijective (act g) := fun g =>
    ⟨fun q1 q2 h => mul_left_cancel h, fun q => ⟨(π g)⁻¹ * q, by simp [act]⟩⟩
  have hz_mem : ∀ (g : J) (q : J ⧸ Z), (rep (act g q))⁻¹ * (g * rep q) ∈ Z := by
    intro g q
    rw [← QuotientGroup.eq_one_iff]
    change π ((rep (act g q))⁻¹ * (g * rep q)) = 1
    rw [map_mul, map_inv, map_mul, hrep, hrep]
    simp [act]
  let z : J → (J ⧸ Z) → Z := fun g q => ⟨(rep (act g q))⁻¹ * (g * rep q), hz_mem g q⟩
  have hz_mul : ∀ (g h : J) (q : J ⧸ Z), z (g * h) q = z g (act h q) * z h q := by
    intro g h q
    apply Subtype.ext
    have hact_mul : act (g * h) q = act g (act h q) := by
      simp only [act, map_mul, mul_assoc]
    have h1 : h * rep q = rep (act h q) * (z h q).1 := by
      simp only [z]; group
    have h2 : g * rep (act h q) = rep (act g (act h q)) * (z g (act h q)).1 := by
      simp only [z]; group
    change (rep (act (g * h) q))⁻¹ * ((g * h) * rep q) = (z g (act h q)).1 * (z h q).1
    rw [hact_mul, mul_assoc g, h1, ← mul_assoc g, h2]
    group
  let τ : J →* Z :=
    { toFun := fun g => ∏ q : J ⧸ Z, z g q
      map_one' := by
        have h1 : ∀ q : J ⧸ Z, z 1 q = 1 := fun q => Subtype.ext (by
          change (rep (act 1 q))⁻¹ * (1 * rep q) = 1
          have : act 1 q = q := by simp [act]
          rw [this]; group)
        simp [h1]
      map_mul' := fun g h => by
        simp only [hz_mul]
        rw [Finset.prod_mul_distrib]
        congr 1
        let e : (J ⧸ Z) ≃ (J ⧸ Z) := Equiv.ofBijective (act h) (hact_bij h)
        exact Fintype.prod_equiv e (fun q => z g (act h q)) (fun q => z g q) (fun _ => rfl) }
  have hτ_Z : ∀ x : Z, τ x.1 = x ^ Fintype.card (J ⧸ Z) := by
    intro x
    have hzx : ∀ q : J ⧸ Z, z x.1 q = x := by
      intro q
      apply Subtype.ext
      have hactx : act x.1 q = q := by
        have hx1 : π x.1 = 1 := (QuotientGroup.eq_one_iff x.1).mpr x.2
        simp [act, hx1]
      change (rep (act x.1 q))⁻¹ * (x.1 * rep q) = x.1
      rw [hactx]
      have hcomm : x.1 * rep q = rep q * x.1 := (Subgroup.mem_center_iff.mp (hZcent x.2) (rep q)).symm
      rw [hcomm]; group
    change ∏ q : J ⧸ Z, z x.1 q = x ^ Fintype.card (J ⧸ Z)
    simp [hzx]
  set m := Fintype.card (J ⧸ Z)
  have hm_cop : m.Coprime p := by
    rw [show m = Nat.card (J ⧸ Z) from (Nat.card_eq_fintype_card).symm]
    exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hidx).symm
  have hτ_surj : Function.Surjective τ := by
    have hinj : Function.Injective (fun x : Z => x ^ m) := by
      intro a b hab
      have hab' : a ^ m = b ^ m := hab
      have h1 : (a * b⁻¹) ^ m = 1 := by
        rw [mul_pow, inv_pow, hab', mul_inv_cancel]
      obtain ⟨k, hk⟩ := hZp (a * b⁻¹)
      have hdvd1 : orderOf (a * b⁻¹) ∣ m := orderOf_dvd_of_pow_eq_one h1
      have hdvd2 : orderOf (a * b⁻¹) ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk
      have hdvd_gcd : orderOf (a * b⁻¹) ∣ Nat.gcd m (p ^ k) := Nat.dvd_gcd hdvd1 hdvd2
      rw [(hm_cop.pow_right k).gcd_eq_one, Nat.dvd_one] at hdvd_gcd
      have h2 : a * b⁻¹ = 1 := orderOf_eq_one_iff.mp hdvd_gcd
      exact mul_inv_eq_one.mp h2
    have hsurj_pow : Function.Surjective (fun x : Z => x ^ m) :=
      (Finite.injective_iff_bijective.mp hinj).2
    intro y
    obtain ⟨x, hx⟩ := hsurj_pow y
    exact ⟨x.1, (hτ_Z x).trans hx⟩
  refine ⟨τ.ker, inferInstance, ?_, ?_⟩
  · have hker_q : Nat.card (J ⧸ τ.ker) = Nat.card Z :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective τ hτ_surj).toEquiv
    have hmul1 : Nat.card τ.ker * Nat.card Z = Nat.card J := by
      rw [← hker_q]; exact Subgroup.card_mul_index τ.ker
    have hmul2 : Nat.card (J ⧸ Z) * Nat.card Z = Nat.card J := by
      rw [mul_comm]; exact Subgroup.card_mul_index Z
    have hcard_eq : Nat.card τ.ker = Nat.card (J ⧸ Z) :=
      Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Z)) (hmul1.trans hmul2.symm)
    rwa [hcard_eq]
  · intro x hxcop
    change τ x = 1
    obtain ⟨k, hk⟩ := hZp (τ x)
    have hdvd1 : orderOf (τ x) ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk
    have hdvd2 : orderOf (τ x) ∣ orderOf x := orderOf_map_dvd τ x
    have hdvd_gcd : orderOf (τ x) ∣ Nat.gcd (orderOf x) (p ^ k) := Nat.dvd_gcd hdvd2 hdvd1
    rw [(hxcop.pow_right k).gcd_eq_one, Nat.dvd_one] at hdvd_gcd
    exact orderOf_eq_one_iff.mp hdvd_gcd

lemma exists_normal_hall_p'_of_comm_le {C : Type*} [Group C] [Finite C]
    {p : ℕ} (hp : p.Prime) (Z Q : Subgroup C)
    (hZcent : Z ≤ Subgroup.center C) (hZp : IsPGroup p Z)
    (hQcop : ¬ p ∣ Nat.card Q)
    (hcomm : _root_.commutator C ≤ Z ⊔ Q) :
    ∃ K : Subgroup C, K.Characteristic ∧ ¬ p ∣ Nat.card K ∧
      ∀ x : C, (orderOf x).Coprime p → x ∈ K := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hZnorm : Z.Normal := by
    constructor
    intro z hz g
    have hcomm' : g * z = z * g := Subgroup.mem_center_iff.mp (hZcent hz) g
    have heq : g * z * g⁻¹ = z := by rw [hcomm']; group
    rwa [heq]
  set πZ := QuotientGroup.mk' Z
  set Cbar := C ⧸ Z
  set Dbar := _root_.commutator Cbar
  have hDbar_le : Dbar ≤ Q.map πZ := by
    change ⁅(⊤ : Subgroup Cbar), (⊤ : Subgroup Cbar)⁆ ≤ Q.map πZ
    rw [Subgroup.commutator_le]
    intro a _ b _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective Z b
    have hxy : ⁅x, y⁆ ∈ Z ⊔ Q := hcomm (Subgroup.commutator_mem_commutator
      (show x ∈ (⊤ : Subgroup C) from trivial) (show y ∈ (⊤ : Subgroup C) from trivial))
    obtain ⟨z, hz, q, hq, heq⟩ := Subgroup.mem_sup_of_normal_left.mp hxy
    refine ⟨q, hq, ?_⟩
    have h1 : πZ ⁅x, y⁆ = ⁅πZ x, πZ y⁆ := by simp [commutatorElement_def]
    have hz1 : πZ z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
    rw [← h1, ← heq, map_mul, hz1, one_mul]
  have hDbar_cop : ¬ p ∣ Nat.card Dbar := by
    have hdvd1 : Nat.card Dbar ∣ Nat.card (Q.map πZ) := Subgroup.card_dvd_of_le hDbar_le
    have hdvd2 : Nat.card (Q.map πZ) ∣ Nat.card Q := by
      let f : Q →* Q.map πZ :=
        { toFun := fun x => ⟨πZ x.1, ⟨x.1, x.2, rfl⟩⟩
          map_one' := by apply Subtype.ext; exact map_one πZ
          map_mul' := fun x y => by apply Subtype.ext; exact map_mul πZ x.1 y.1 }
      have hf_surj : Function.Surjective f := by
        rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
      have hcard : Nat.card (Q ⧸ f.ker) = Nat.card (Q.map πZ) :=
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
      rw [← hcard]
      exact ⟨Nat.card f.ker, (Subgroup.card_mul_index f.ker).symm.trans (mul_comm _ _)⟩
    exact fun h => hQcop (h.trans (hdvd1.trans hdvd2))
  set A := Cbar ⧸ Dbar
  set πD := QuotientGroup.mk' Dbar
  have hA_ab : ∀ u v : A, u * v = v * u := by
    intro u v
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective Dbar u
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective Dbar v
    have h1 : πD ⁅a, b⁆ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.commutator_mem_commutator
        (show a ∈ (⊤ : Subgroup Cbar) from trivial) (show b ∈ (⊤ : Subgroup Cbar) from trivial))
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv] at h1
    calc πD a * πD b = (πD a * πD b * (πD a)⁻¹ * (πD b)⁻¹) * πD b * πD a := by group
      _ = 1 * πD b * πD a := by rw [h1]
      _ = πD b * πD a := by group
  let : CommGroup A := { (inferInstance : Group A) with mul_comm := hA_ab }
  -- Define A_p' = {u : A | (orderOf u).Coprime p}
  let Ap' : Subgroup A :=
    { carrier := {u : A | (orderOf u).Coprime p}
      one_mem' := by simp
      mul_mem' := fun {u v} hu hv => by
        have hpow : (u * v) ^ (orderOf u * orderOf v) = 1 := by
          rw [mul_pow, pow_mul, pow_orderOf_eq_one, one_pow, one_mul,
            mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
        exact (hu.mul_left hv).coprime_dvd_left (orderOf_dvd_of_pow_eq_one hpow)
      inv_mem' := fun {u} hu => by rwa [Set.mem_ofPred_eq, orderOf_inv] }
  have hAp'_cop : ¬ p ∣ Nat.card Ap' := by
    intro hpA
    have := Fintype.ofFinite Ap'
    rw [Nat.card_eq_fintype_card] at hpA
    obtain ⟨⟨u, hu⟩, huord⟩ := exists_prime_orderOf_dvd_card p hpA
    have hord_u : orderOf u = p := by
      have h1 : orderOf u = orderOf (⟨u, hu⟩ : Ap') :=
        orderOf_injective Ap'.subtype Subtype.val_injective ⟨u, hu⟩
      rw [h1, huord]
    have hcop : (orderOf u).Coprime p := hu
    rw [hord_u] at hcop
    have hp1 : p = 1 :=
      Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) (dvd_refl p))
    exact hp.ne_one hp1
  set Jbar : Subgroup Cbar := Ap'.comap πD
  have hJbar_cop : ¬ p ∣ Nat.card Jbar := by
    set D' : Subgroup Jbar := Dbar.subgroupOf Jbar
    have hD'norm : D'.Normal := by
      constructor; intro x hx g; exact (inferInstance : Dbar.Normal).conj_mem x.1 hx g.1
    have hD_le_Jbar : Dbar ≤ Jbar := by
      intro x hx
      change πD x ∈ Ap'
      have hx1 : πD x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      rw [hx1]
      exact Ap'.one_mem
    have hD'_card : Nat.card D' = Nat.card Dbar :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hD_le_Jbar).toEquiv
    let f : Jbar →* Ap' :=
      { toFun := fun x => ⟨πD x.1, x.2⟩
        map_one' := by apply Subtype.ext; exact map_one πD
        map_mul' := fun x y => by apply Subtype.ext; exact map_mul πD x.1 y.1 }
    have hf_surj : Function.Surjective f := by
      intro ⟨u, hu⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Dbar u
      exact ⟨⟨x, hu⟩, rfl⟩
    have hf_ker : f.ker = D' := by
      ext ⟨x, hx⟩
      simp only [MonoidHom.mem_ker, f]
      change (⟨πD x, hx⟩ : Ap') = 1 ↔ x ∈ Dbar
      rw [Subtype.ext_iff]
      exact QuotientGroup.eq_one_iff x
    have hq_card : Nat.card (Jbar ⧸ D') = Nat.card Ap' := by
      rw [← hf_ker]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
    have hmul : Nat.card D' * Nat.card (Jbar ⧸ D') = Nat.card Jbar := Subgroup.card_mul_index D'
    rw [hD'_card, hq_card] at hmul
    intro hpJ
    rw [← hmul] at hpJ
    rcases hp.dvd_mul.mp hpJ with h1 | h2
    · exact hDbar_cop h1
    · exact hAp'_cop h2
  set J : Subgroup C := Jbar.comap πZ
  have hZ_le_J : Z ≤ J := by
    intro z hz
    change πZ z ∈ Jbar
    have hz1 : πZ z = 1 := (QuotientGroup.eq_one_iff z).mpr hz
    rw [hz1]
    exact Jbar.one_mem
  set Z' : Subgroup J := Z.subgroupOf J
  have hZ'_cent : Z' ≤ Subgroup.center J := by
    intro ⟨z, _⟩ hz
    rw [Subgroup.mem_center_iff]
    intro ⟨g, _⟩
    exact Subtype.ext (Subgroup.mem_center_iff.mp (hZcent hz) g)
  have hZ'_p : IsPGroup p Z' := by
    rintro ⟨⟨z, _⟩, hz⟩
    obtain ⟨k, hk⟩ := hZp ⟨z, hz⟩
    have hk' : z ^ p ^ k = 1 := congrArg Subtype.val hk
    exact ⟨k, Subtype.ext (Subtype.ext hk')⟩
  have hZ'_norm : Z'.Normal := by
    constructor; intro x hx g; exact hZnorm.conj_mem x.1 hx g.1
  have hJ_idx : ¬ p ∣ Nat.card (J ⧸ Z') := by
    let f : J →* Jbar :=
      { toFun := fun x => ⟨πZ x.1, x.2⟩
        map_one' := by apply Subtype.ext; exact map_one πZ
        map_mul' := fun x y => by apply Subtype.ext; exact map_mul πZ x.1 y.1 }
    have hf_surj : Function.Surjective f := by
      intro ⟨u, hu⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z u
      exact ⟨⟨x, hu⟩, rfl⟩
    have hf_ker : f.ker = Z' := by
      ext ⟨x, hx⟩
      simp only [MonoidHom.mem_ker, f]
      change (⟨πZ x, hx⟩ : Jbar) = 1 ↔ x ∈ Z
      rw [Subtype.ext_iff]
      exact QuotientGroup.eq_one_iff x
    have hcard_eq : Nat.card (J ⧸ Z') = Nat.card Jbar := by
      rw [← hf_ker]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
    rwa [hcard_eq]
  obtain ⟨KJ, _, hKJ_cop, hKJ_mem⟩ :=
    exists_normal_hall_p'_of_central_sylow hp Z' hZ'_cent hZ'_p hJ_idx
  set K : Subgroup C := KJ.map J.subtype
  have hK_card : Nat.card K = Nat.card KJ :=
    Subgroup.card_map_of_injective J.subtype_injective
  have hK_cop : ¬ p ∣ Nat.card K := hK_card ▸ hKJ_cop
  have hK_mem : ∀ x : C, (orderOf x).Coprime p → x ∈ K := by
    intro x hx
    have hxJ : x ∈ J := by
      change πD (πZ x) ∈ Ap'
      have hdvd1 : orderOf (πD (πZ x)) ∣ orderOf (πZ x) := orderOf_map_dvd πD (πZ x)
      have hdvd2 : orderOf (πZ x) ∣ orderOf x := orderOf_map_dvd πZ x
      exact hx.coprime_dvd_left (hdvd1.trans hdvd2)
    refine ⟨⟨x, hxJ⟩, hKJ_mem ⟨x, hxJ⟩ ?_, rfl⟩
    have hord : orderOf x = orderOf (⟨x, hxJ⟩ : J) :=
      orderOf_injective J.subtype Subtype.val_injective ⟨x, hxJ⟩
    rwa [← hord]
  have hK_char : K.Characteristic := by
    rw [Subgroup.characteristic_iff_comap_eq]
    intro e
    ext x
    simp only [Subgroup.mem_comap]
    have hord : orderOf (e x) = orderOf x := orderOf_injective e.toMonoidHom e.injective x
    constructor
    · intro hx
      apply hK_mem
      rw [← hord]
      have hdvd : orderOf (e x) ∣ Nat.card K := by
        have h1 : orderOf (e x) = orderOf (⟨e x, hx⟩ : K) :=
          orderOf_injective K.subtype Subtype.val_injective ⟨e x, hx⟩
        rw [h1]; exact orderOf_dvd_natCard (⟨e x, hx⟩ : K)
      exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hK_cop).symm.coprime_dvd_left hdvd
    · intro hx
      apply hK_mem
      change (orderOf (e x)).Coprime p
      rw [hord]
      have hdvd : orderOf x ∣ Nat.card K := by
        have h1 : orderOf x = orderOf (⟨x, hx⟩ : K) :=
          orderOf_injective K.subtype Subtype.val_injective ⟨x, hx⟩
        rw [h1]; exact orderOf_dvd_natCard (⟨x, hx⟩ : K)
      exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hK_cop).symm.coprime_dvd_left hdvd
  exact ⟨K, hK_char, hK_cop, hK_mem⟩

/- ### Part 4: Simple-Group Normalizer Helpers and Master Lemma 2 -/

lemma normalizer_eq_of_isCoatom {S : Type*} [Group S] [IsSimpleGroup S]
    {M K : Subgroup S} (hM : IsCoatom M) (hKM : K ≤ M) (hKne : K ≠ ⊥)
    (hMnK : M ≤ Subgroup.normalizer (K : Set S)) :
    Subgroup.normalizer (K : Set S) = M := by
  rcases hMnK.eq_or_lt with h | h
  · exact h.symm
  · exfalso
    have htop : Subgroup.normalizer (K : Set S) = ⊤ := hM.2 _ h
    have hKnorm : K.Normal := Subgroup.normalizer_eq_top_iff.mp htop
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K hKnorm with hbot | hKtop
    · exact hKne hbot
    · exact hM.1 (top_unique (hKtop ▸ hKM))

lemma normalizer_self_eq_of_isCoatom {S : Type*} [Group S] [IsSimpleGroup S]
    {M : Subgroup S} (hM : IsCoatom M) (hMne : M ≠ ⊥) :
    Subgroup.normalizer (M : Set S) = M :=
  normalizer_eq_of_isCoatom hM le_rfl hMne Subgroup.le_normalizer

lemma conj_subgroup_card {S : Type*} [Group S] (g : S) (K : Subgroup S) :
    Nat.card (K.map (MulAut.conj g).toMonoidHom) = Nat.card K :=
  Subgroup.card_map_of_injective (MulAut.conj g).injective

lemma conj_le_normalizer_iff {S : Type*} [Group S] (g : S) (B K : Subgroup S) :
    B ≤ Subgroup.normalizer (K.map (MulAut.conj g⁻¹).toMonoidHom : Set S) ↔
    B.map (MulAut.conj g).toMonoidHom ≤ Subgroup.normalizer (K : Set S) := by
  have hmem : ∀ x : S, x ∈ K.map (MulAut.conj g⁻¹).toMonoidHom ↔ g * x * g⁻¹ ∈ K := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      have heq : g * (g⁻¹ * y * g⁻¹⁻¹) * g⁻¹ = y := by group
      rwa [heq]
    · intro hx
      refine ⟨g * x * g⁻¹, hx, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
  constructor
  · rintro h _ ⟨b, hb, rfl⟩
    change (MulAut.conj g) b ∈ Subgroup.normalizer (K : Set S)
    rw [Subgroup.mem_normalizer_iff]
    intro k
    have hb' := (Subgroup.mem_normalizer_iff.mp (h hb)) (g⁻¹ * k * g)
    rw [hmem, hmem] at hb'
    have heq1 : g * (g⁻¹ * k * g) * g⁻¹ = k := by group
    have heq2 : g * (b * (g⁻¹ * k * g) * b⁻¹) * g⁻¹ =
        (g * b * g⁻¹) * k * (g * b * g⁻¹)⁻¹ := by group
    rw [heq1, heq2] at hb'
    simpa [MulAut.conj_apply] using hb'
  · intro h b hb
    rw [Subgroup.mem_normalizer_iff]
    intro x
    have hb' := (Subgroup.mem_normalizer_iff.mp (h ⟨b, hb, rfl⟩)) (g * x * g⁻¹)
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hb'
    rw [hmem, hmem]
    have heq : (g * b * g⁻¹) * (g * x * g⁻¹) * (g * b * g⁻¹)⁻¹ = g * (b * x * b⁻¹) * g⁻¹ := by
      group
    rwa [heq] at hb'

lemma normal_map_of_characteristic {S : Type*} [Group S] {M K : Subgroup S}
    (_hKM : K ≤ M) (hMnK : M ≤ Subgroup.normalizer (K : Set S))
    {H : Subgroup K} (hHchar : H.Characteristic) :
    M ≤ Subgroup.normalizer (H.map K.subtype : Set S) := by
  intro m hm
  rw [Subgroup.mem_normalizer_iff]
  have hmk : ∀ k ∈ K, m * k * m⁻¹ ∈ K := fun k hk => (Subgroup.mem_normalizer_iff.mp (hMnK hm) k).mp hk
  have hmki : ∀ k ∈ K, m⁻¹ * k * m ∈ K := fun k hk => by
    have h1 := (Subgroup.mem_normalizer_iff.mp (hMnK (M.inv_mem hm)) k).mp hk
    simpa using h1
  let e : MulAut K :=
    { toFun := fun x => ⟨m * x.1 * m⁻¹, hmk x.1 x.2⟩
      invFun := fun x => ⟨m⁻¹ * x.1 * m, hmki x.1 x.2⟩
      left_inv := fun x => Subtype.ext (by change m⁻¹ * (m * x.1 * m⁻¹) * m = x.1; group)
      right_inv := fun x => Subtype.ext (by change m * (m⁻¹ * x.1 * m) * m⁻¹ = x.1; group)
      map_mul' := fun x y => Subtype.ext (by
        change m * (x.1 * y.1) * m⁻¹ = (m * x.1 * m⁻¹) * (m * y.1 * m⁻¹); group) }
  intro x
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨e a, ?_, rfl⟩
    have h := (Subgroup.characteristic_iff_comap_eq.mp hHchar) e⁻¹
    have hmem : e a ∈ H.comap e⁻¹.toMonoidHom := by simpa using ha
    rwa [h] at hmem
  · rintro ⟨a, ha, hax⟩
    refine ⟨e⁻¹ a, ?_, ?_⟩
    · have h := (Subgroup.characteristic_iff_comap_eq.mp hHchar) e
      have hmem : e⁻¹ a ∈ H.comap e.toMonoidHom := by simpa using ha
      rwa [h] at hmem
    · change m⁻¹ * a.1 * m = x
      change a.1 = m * x * m⁻¹ at hax
      rw [hax]; group

lemma master_normalizer_sylow_le {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hSodd : Odd (Nat.card S))
    (hSsolv : ∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K)
    (hH1 : ∀ (G : Type) [Group G] [Finite G], Odd (Nat.card G) → Group.IsSolvable G →
      ∀ F : Subgroup G, F.Normal → Group.IsNilpotent F →
      (∀ N : Subgroup G, N.Normal → Group.IsNilpotent N → N ≤ F) →
      (∀ (p : ℕ) (E : Subgroup G), p.Prime → E ≤ F → (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
        (∀ a ∈ E, a ^ p = 1) → Nat.card E < p ^ 3) →
      _root_.commutator G ≤ F)
    (hUniqueRank3 : ∀ (M N : Subgroup S) (p : ℕ) (E : Subgroup S), IsCoatom M → N ≤ M →
      M ≤ Subgroup.normalizer (N : Set S) → Group.IsNilpotent N → p.Prime → E ≤ N →
      (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) → (∀ a ∈ E, a ^ p = 1) → p ^ 3 ≤ Nat.card E →
      ∃ U F : Subgroup S, U ≤ F ∧ F ≤ M ∧ M ≤ Subgroup.normalizer (F : Set S) ∧ Group.IsNilpotent F ∧
        ∃! L : Subgroup S, IsCoatom L ∧ U ≤ L)
    {M : Subgroup S} (hM : IsCoatom M) {p : ℕ} (hp : p.Prime)
    {B : Subgroup S} (hBM : B ≤ M) (_hBp : ∀ a ∈ B, a ^ p = 1) (hBcard : p ^ 2 ≤ Nat.card B)
    (h_p' : ∀ K : Subgroup S, B ≤ Subgroup.normalizer (K : Set S) → ¬ p ∣ Nat.card K → K ≤ M)
    (P_M : Subgroup S) (hPM_le : P_M ≤ M) (hB_le_PM : B ≤ P_M)
    (hPM_sylow : IsPGroup p P_M ∧ ¬ p ∣ Nat.card M / Nat.card P_M) :
    Subgroup.normalizer (P_M : Set S) ≤ M := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hMsolv : Group.IsSolvable M := hSsolv M hM.1
  have hModd : Odd (Nat.card M) := hSodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card M)
  have hBne : B ≠ ⊥ := by
    intro hbot
    rw [hbot, Subgroup.card_bot] at hBcard
    have := Nat.one_lt_pow two_ne_zero hp.one_lt
    omega
  have hMne : M ≠ ⊥ := fun h => hBne (le_bot_iff.mp (h ▸ hBM))
  have hMnt : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot M).mpr hMne
  obtain ⟨FM_sub, hFM_norm, hFM_nil, hFM_max⟩ := exists_fitting (G := M)
  have hFM_ne : FM_sub ≠ ⊥ := fitting_ne_bot_of_solvable hMnt hFM_max
  obtain ⟨OpM_in, Op'M_in, hOpM_char, hOp'M_char, hOpM_p, hOp'M_cop, hFM_sup, hFM_comm,
    hOpM_mem, hOp'M_mem⟩ := nilpotent_Op_and_Op' hFM_nil hp
  set FM : Subgroup S := FM_sub.map M.subtype
  set OpM : Subgroup S := (OpM_in.map FM_sub.subtype).map M.subtype
  set Op'M : Subgroup S := (Op'M_in.map FM_sub.subtype).map M.subtype
  have hFM_le_M : FM ≤ M := Subgroup.map_subtype_le FM_sub
  have hMnFM : M ≤ Subgroup.normalizer (FM : Set S) := by
    intro m hm
    rw [Subgroup.mem_normalizer_iff]
    intro x
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨⟨m, hm⟩ * a * ⟨m, hm⟩⁻¹, hFM_norm.conj_mem a ha ⟨m, hm⟩, rfl⟩
    · rintro ⟨a, ha, hax⟩
      refine ⟨⟨m, hm⟩⁻¹ * a * ⟨m, hm⟩, by simpa using hFM_norm.conj_mem a ha ⟨m, hm⟩⁻¹, ?_⟩
      change m⁻¹ * a.1 * m = x
      change a.1 = m * x * m⁻¹ at hax
      rw [hax]; group
  have hOpM_le_FM : OpM ≤ FM := Subgroup.map_mono (Subgroup.map_subtype_le OpM_in)
  have hOp'M_le_FM : Op'M ≤ FM := Subgroup.map_mono (Subgroup.map_subtype_le Op'M_in)
  have hOpM_le_M : OpM ≤ M := hOpM_le_FM.trans hFM_le_M
  have hOp'M_le_M : Op'M ≤ M := hOp'M_le_FM.trans hFM_le_M
  have hMnOpM : M ≤ Subgroup.normalizer (OpM : Set S) := by
    intro m hm
    rw [Subgroup.mem_normalizer_iff]
    let e : MulAut FM_sub :=
      { toFun := fun x => ⟨⟨m, hm⟩ * x.1 * ⟨m, hm⟩⁻¹, hFM_norm.conj_mem x.1 x.2 ⟨m, hm⟩⟩
        invFun := fun x => ⟨⟨m, hm⟩⁻¹ * x.1 * ⟨m, hm⟩, by simpa using hFM_norm.conj_mem x.1 x.2 ⟨m, hm⟩⁻¹⟩
        left_inv := fun x => Subtype.ext (Subtype.ext (by change m⁻¹ * (m * x.1.1 * m⁻¹) * m = x.1.1; group))
        right_inv := fun x => Subtype.ext (Subtype.ext (by change m * (m⁻¹ * x.1.1 * m) * m⁻¹ = x.1.1; group))
        map_mul' := fun x y => Subtype.ext (Subtype.ext (by
          change m * (x.1.1 * y.1.1) * m⁻¹ = (m * x.1.1 * m⁻¹) * (m * y.1.1 * m⁻¹); group)) }
    intro x
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨(e a).1, ⟨e a, ?_, rfl⟩, rfl⟩
      have h := (Subgroup.characteristic_iff_comap_eq.mp hOpM_char) e⁻¹
      have hmem : e a ∈ OpM_in.comap e⁻¹.toMonoidHom := by simpa using ha
      rwa [h] at hmem
    · rintro ⟨_, ⟨a, ha, rfl⟩, hax⟩
      refine ⟨(e⁻¹ a).1, ⟨e⁻¹ a, ?_, rfl⟩, ?_⟩
      · have h := (Subgroup.characteristic_iff_comap_eq.mp hOpM_char) e
        have hmem : e⁻¹ a ∈ OpM_in.comap e.toMonoidHom := by simpa using ha
        rwa [h] at hmem
      · change m⁻¹ * a.1.1 * m = x
        change a.1.1 = m * x * m⁻¹ at hax
        rw [hax]; group
  have hMnOp'M : M ≤ Subgroup.normalizer (Op'M : Set S) := by
    intro m hm
    rw [Subgroup.mem_normalizer_iff]
    let e : MulAut FM_sub :=
      { toFun := fun x => ⟨⟨m, hm⟩ * x.1 * ⟨m, hm⟩⁻¹, hFM_norm.conj_mem x.1 x.2 ⟨m, hm⟩⟩
        invFun := fun x => ⟨⟨m, hm⟩⁻¹ * x.1 * ⟨m, hm⟩, by simpa using hFM_norm.conj_mem x.1 x.2 ⟨m, hm⟩⁻¹⟩
        left_inv := fun x => Subtype.ext (Subtype.ext (by change m⁻¹ * (m * x.1.1 * m⁻¹) * m = x.1.1; group))
        right_inv := fun x => Subtype.ext (Subtype.ext (by change m * (m⁻¹ * x.1.1 * m) * m⁻¹ = x.1.1; group))
        map_mul' := fun x y => Subtype.ext (Subtype.ext (by
          change m * (x.1.1 * y.1.1) * m⁻¹ = (m * x.1.1 * m⁻¹) * (m * y.1.1 * m⁻¹); group)) }
    intro x
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨(e a).1, ⟨e a, ?_, rfl⟩, rfl⟩
      have h := (Subgroup.characteristic_iff_comap_eq.mp hOp'M_char) e⁻¹
      have hmem : e a ∈ Op'M_in.comap e⁻¹.toMonoidHom := by simpa using ha
      rwa [h] at hmem
    · rintro ⟨_, ⟨a, ha, rfl⟩, hax⟩
      refine ⟨(e⁻¹ a).1, ⟨e⁻¹ a, ?_, rfl⟩, ?_⟩
      · have h := (Subgroup.characteristic_iff_comap_eq.mp hOp'M_char) e
        have hmem : e⁻¹ a ∈ Op'M_in.comap e.toMonoidHom := by simpa using ha
        rwa [h] at hmem
      · change m⁻¹ * a.1.1 * m = x
        change a.1.1 = m * x * m⁻¹ at hax
        rw [hax]; group
  -- Show OpM ≤ P_M (since OpM is a normal p-subgroup of M and P_M is a Sylow p-subgroup of M)
  have hOpM_le_PM : OpM ≤ P_M := by
    set PM_in : Subgroup M := P_M.subgroupOf M
    have hPM_in_p : IsPGroup p PM_in := by
      rintro ⟨x, hx⟩
      obtain ⟨k, hk⟩ := hPM_sylow.1 ⟨x.1, hx⟩
      have hk' : x.1 ^ p ^ k = 1 := congrArg Subtype.val hk
      exact ⟨k, Subtype.ext (Subtype.ext hk')⟩
    have hPM_in_card : Nat.card PM_in = Nat.card P_M :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPM_le).toEquiv
    obtain ⟨S_M, hPM_le_SM⟩ := hPM_in_p.exists_le_sylow
    have hPM_eq_SM : PM_in = S_M := by
      apply Subgroup.eq_of_le_of_card_ge hPM_le_SM
      have h1 : Nat.card (S_M : Subgroup M) = p ^ (Nat.card M).factorization p :=
        Sylow.card_eq_multiplicity S_M
      obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hPM_in_p
      rw [h1, ha]
      have hdvd : p ^ a ∣ Nat.card M := ha ▸ Subgroup.card_subgroup_dvd_card PM_in
      have hle_a : (Nat.card M).factorization p ≤ a := by
        by_contra hlt
        push Not at hlt
        have hpa1 : p ^ (a + 1) ∣ Nat.card M :=
          (pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd (Nat.card M) p)
        have hdiv : p ∣ Nat.card M / p ^ a := by
          rw [pow_succ] at hpa1
          obtain ⟨t, ht⟩ := hpa1
          refine ⟨t, ?_⟩
          rw [ht, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hp.pos a)]
        rw [← ha, hPM_in_card] at hdiv
        exact hPM_sylow.2 hdiv
      exact Nat.pow_le_pow_right hp.pos hle_a
    set OpM_in_M : Subgroup M := OpM.subgroupOf M
    have hOpM_in_M_norm : OpM_in_M.Normal := by
      constructor; intro x hx g; exact (Subgroup.mem_normalizer_iff.mp (hMnOpM g.2) x.1).mp hx
    have hOpM_in_M_p : IsPGroup p OpM_in_M := by
      rintro ⟨x, ⟨_, ⟨y, hy, rfl⟩, hyx⟩⟩
      obtain ⟨k, hk⟩ := hOpM_p ⟨y, hy⟩
      refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
      change x.1 ^ p ^ k = 1
      change y.1.1 = x.1 at hyx
      rw [← hyx]
      exact congrArg (fun z : OpM_in => z.1.1.1) hk
    obtain ⟨Q_M, hOp_le_QM⟩ := hOpM_in_M_p.exists_le_sylow
    obtain ⟨m, rfl⟩ := MulAction.exists_smul_eq M Q_M S_M
    intro x hx
    have hxm : (⟨x, hOpM_le_M hx⟩ : M) ∈ OpM_in_M := hx
    have hgx : m⁻¹ * ⟨x, hOpM_le_M hx⟩ * m ∈ (Q_M : Subgroup M) :=
      hOp_le_QM (by simpa using hOpM_in_M_norm.conj_mem _ hxm m⁻¹)
    have hcoe := Sylow.coe_smul (g := m) (P := Q_M)
    have hmem_SM : (⟨x, hOpM_le_M hx⟩ : M) ∈ ((m • Q_M : Sylow p M) : Set M) := by
      rw [hcoe]
      exact ⟨m⁻¹ * ⟨x, hOpM_le_M hx⟩ * m, hgx, by simp [MulAut.conj_apply]; group⟩
    have hmem_PM : (⟨x, hOpM_le_M hx⟩ : M) ∈ PM_in := hPM_eq_SM ▸ hmem_SM
    exact hmem_PM
  -- Now take g ∈ normalizer P_M and prove g ∈ M
  intro g hg
  have hBg_le_M : B.map (MulAut.conj g).toMonoidHom ≤ M := by
    rintro _ ⟨b, hb, rfl⟩
    exact hPM_le ((Subgroup.mem_normalizer_iff.mp hg b).mp (hB_le_PM hb))
  -- Case split on whether FM has some prime q of rank >= 3
  by_cases hRank3 : ∃ (q : ℕ) (E : Subgroup S), q.Prime ∧ E ≤ FM ∧
      (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧ (∀ a ∈ E, a ^ q = 1) ∧ q ^ 3 ≤ Nat.card E
  · obtain ⟨q, E, hq, hE_le, hE_ab, hE_exp, hE_card⟩ := hRank3
    have hFM_nil_S : Group.IsNilpotent FM := by
      let e : FM_sub ≃* FM :=
        { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y => ⟨⟨y.1, hFM_le_M y.2⟩, by
            rcases y.2 with ⟨a, ha, hay⟩
            have : (⟨y.1, hFM_le_M y.2⟩ : M) = a := Subtype.ext hay.symm
            rwa [this]⟩
          left_inv := fun x => Subtype.ext (Subtype.ext rfl)
          right_inv := fun y => Subtype.ext rfl
          map_mul' := fun _ _ => Subtype.ext rfl }
      exact isNilpotent_of_mulEquiv hFM_nil e
    obtain ⟨U, F1, hUF1, hF1M, hMnF1, hF1nil, hUuniq⟩ :=
      hUniqueRank3 M FM q E hM hFM_le_M hMnFM hFM_nil_S hq hE_le hE_ab hE_exp hE_card
    have hF1_le_FM : F1 ≤ FM := by
      have hF1_sub_norm : (F1.subgroupOf M).Normal := by
        constructor; intro x hx m; exact (Subgroup.mem_normalizer_iff.mp (hMnF1 m.2) x.1).mp hx
      have hF1_sub_nil : Group.IsNilpotent (F1.subgroupOf M) := by
        let e : F1 ≃* F1.subgroupOf M :=
          { toFun := fun x => ⟨⟨x.1, hF1M x.2⟩, x.2⟩
            invFun := fun y => ⟨y.1.1, y.2⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
        exact isNilpotent_of_mulEquiv hF1nil e
      have hle := hFM_max (F1.subgroupOf M) hF1_sub_norm hF1_sub_nil
      intro x hx
      exact ⟨⟨x, hF1M hx⟩, hle hx, rfl⟩
    -- Decompose F1 = Op(F1) ⊔ Op'(F1) and show F1^{g⁻¹} ≤ M
    obtain ⟨Op1, Op'1, _, hOp'1_char, hOp1_p, hOp'1_cop, hF1_sup, _, _, _⟩ :=
      nilpotent_Op_and_Op' hF1nil hp
    set Op1S : Subgroup S := Op1.map F1.subtype
    set Op'1S : Subgroup S := Op'1.map F1.subtype
    have hOp1S_le_OpM : Op1S ≤ OpM := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨k, hk⟩ := hOp1_p ⟨x, hx⟩
      have hxFM : x.1 ∈ FM := hF1_le_FM x.2
      obtain ⟨a, ha, hax⟩ := hxFM
      refine ⟨a, ⟨⟨a, ha⟩, hOpM_mem ⟨a, ha⟩ ⟨k, Subtype.ext (Subtype.ext ?_)⟩, rfl⟩, hax⟩
      change a.1 ^ p ^ k = 1
      change a.1 = x.1 at hax
      rw [hax]
      exact congrArg (fun z : Op1 => z.1.1) hk
    have hOp1_conj_M : Op1S.map (MulAut.conj g⁻¹).toMonoidHom ≤ M := by
      rintro _ ⟨x, hx, rfl⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      have hxPM : x ∈ P_M := hOpM_le_PM (hOp1S_le_OpM hx)
      have hxPM' : g⁻¹ * x * g⁻¹⁻¹ ∈ P_M :=
        (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hg) x).mp hxPM
      exact hPM_le hxPM'
    have hMnOp'1S : M ≤ Subgroup.normalizer (Op'1S : Set S) :=
      normal_map_of_characteristic hF1M hMnF1 hOp'1_char
    have hOp'1_conj_M : Op'1S.map (MulAut.conj g⁻¹).toMonoidHom ≤ M := by
      apply h_p'
      · rw [conj_le_normalizer_iff]
        exact hBg_le_M.trans hMnOp'1S
      · rw [conj_subgroup_card, Subgroup.card_map_of_injective F1.subtype_injective]
        exact hOp'1_cop
    have hF1_conj_M : F1.map (MulAut.conj g⁻¹).toMonoidHom ≤ M := by
      rintro _ ⟨x, hx, rfl⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      have hx_sup : (⟨x, hx⟩ : F1) ∈ Op1 ⊔ Op'1 := hF1_sup ▸ mem_top _
      obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_left.mp hx_sup
      have h1 : g⁻¹ * a.1 * g⁻¹⁻¹ ∈ M := by
        simpa [MulAut.conj_apply] using hOp1_conj_M ⟨a.1, ⟨a, ha, rfl⟩, rfl⟩
      have h2 : g⁻¹ * b.1 * g⁻¹⁻¹ ∈ M := by
        simpa [MulAut.conj_apply] using hOp'1_conj_M ⟨b.1, ⟨b, hb, rfl⟩, rfl⟩
      have hmul := M.mul_mem h1 h2
      have heq : (g⁻¹ * a.1 * g⁻¹⁻¹) * (g⁻¹ * b.1 * g⁻¹⁻¹) = g⁻¹ * x * g⁻¹⁻¹ := by
        have hab' : a.1 * b.1 = x := congrArg Subtype.val hab
        rw [← hab']; group
      rwa [← heq]
    have hU_le_Mg : U ≤ M.map (MulAut.conj g).toMonoidHom := by
      intro u hu
      have hu' : g⁻¹ * u * g⁻¹⁻¹ ∈ M := by
        simpa [MulAut.conj_apply] using hF1_conj_M ⟨u, hUF1 hu, rfl⟩
      refine ⟨g⁻¹ * u * g⁻¹⁻¹, hu', ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
    have hMg_coat : IsCoatom (M.map (MulAut.conj g).toMonoidHom) :=
      ((MulAut.conj g).mapSubgroup.isCoatom_iff M).mpr hM
    obtain ⟨L0, _, hL0uniq⟩ := hUuniq
    have hM_eq_L0 : M = L0 := hL0uniq M ⟨hM, hUF1.trans hF1M⟩
    have hMg_eq_L0 : M.map (MulAut.conj g).toMonoidHom = L0 := hL0uniq _ ⟨hMg_coat, hU_le_Mg⟩
    have hMg_eq_M : M.map (MulAut.conj g).toMonoidHom = M := hMg_eq_L0.trans hM_eq_L0.symm
    have hg_norm : g ∈ Subgroup.normalizer (M : Set S) := by
      rw [Subgroup.mem_normalizer_iff]
      intro x
      constructor
      · intro hx
        rw [← hMg_eq_M]
        exact ⟨x, hx, by simp [MulAut.conj_apply]⟩
      · intro hgx
        rw [← hMg_eq_M] at hgx
        rcases hgx with ⟨y, hy, hyx⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hyx
        have heq : y = x := mul_left_cancel (mul_right_cancel hyx)
        rwa [← heq]
    rwa [normalizer_self_eq_of_isCoatom hM hMne] at hg_norm
  · -- Case 2: FM has q-rank <= 2 for every prime q -> apply hH1 to M
    push Not at hRank3
    have hMcomm : _root_.commutator M ≤ FM_sub := by
      apply hH1 M hModd hMsolv FM_sub hFM_norm hFM_nil hFM_max
      intro q E hq hE_le hE_ab hE_exp
      by_contra hge
      push Not at hge
      have hcard_eq : Nat.card (E.map M.subtype) = Nat.card E :=
        Subgroup.card_map_of_injective M.subtype_injective
      have h1 := hRank3 q (E.map M.subtype) hq (Subgroup.map_mono hE_le)
        (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact congrArg Subtype.val (hE_ab a ha b hb))
        (by rintro _ ⟨a, ha, rfl⟩; exact congrArg Subtype.val (hE_exp a ha))
      omega
    by_cases hOp'bot : Op'M = ⊥
    · -- Subcase 2a: Op'M = ⊥ -> commutator M ≤ OpM ≤ P_M -> P_M ◁ M -> N_S(P_M) = M
      have hPM_norm_M : M ≤ Subgroup.normalizer (P_M : Set S) := by
        intro m hm
        rw [Subgroup.mem_normalizer_iff]
        have hconj_in : ∀ (m' : S), m' ∈ M → ∀ x ∈ P_M, m' * x * m'⁻¹ ∈ P_M := by
          intro m' hm' x hx
          have hcomm_mem : (⟨m', hm'⟩ : M) * ⟨x, hPM_le hx⟩ * ⟨m', hm'⟩⁻¹ * ⟨x, hPM_le hx⟩⁻¹ ∈ FM_sub := by
            apply hMcomm
            exact Subgroup.commutator_mem_commutator
              (show (⟨m', hm'⟩ : M) ∈ (⊤ : Subgroup M) from trivial)
              (show (⟨x, hPM_le hx⟩ : M) ∈ (⊤ : Subgroup M) from trivial)
          have hcomm_in_OpM : m' * x * m'⁻¹ * x⁻¹ ∈ OpM := by
            set c : FM_sub := ⟨⟨m', hm'⟩ * ⟨x, hPM_le hx⟩ * ⟨m', hm'⟩⁻¹ * ⟨x, hPM_le hx⟩⁻¹, hcomm_mem⟩
            have hc_sup : c ∈ OpM_in ⊔ Op'M_in := hFM_sup ▸ mem_top c
            obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_left.mp hc_sup
            have hb1 : b.1.1 = 1 := by
              have : b.1.1 ∈ Op'M := ⟨b.1, ⟨b, hb, rfl⟩, rfl⟩
              rw [hOp'bot, mem_bot] at this
              exact this
            have hc_eq : m' * x * m'⁻¹ * x⁻¹ = a.1.1 := by
              have h1 := congrArg (fun z : FM_sub => z.1.1) hab
              change a.1.1 * b.1.1 = m' * x * m'⁻¹ * x⁻¹ at h1
              rw [hb1, mul_one] at h1
              exact h1.symm
            rw [hc_eq]
            exact ⟨a.1, ⟨a, ha, rfl⟩, rfl⟩
          have hmul := P_M.mul_mem (hOpM_le_PM hcomm_in_OpM) hx
          have heq : (m' * x * m'⁻¹ * x⁻¹) * x = m' * x * m'⁻¹ := by group
          rwa [heq] at hmul
        intro x
        constructor
        · exact hconj_in m hm x
        · intro hmx
          have h1 := hconj_in m⁻¹ (M.inv_mem hm) (m * x * m⁻¹) hmx
          have heq : m⁻¹ * (m * x * m⁻¹) * (m⁻¹)⁻¹ = x := by group
          rwa [heq] at h1
      have hPM_ne : P_M ≠ ⊥ := fun h => hBne (le_bot_iff.mp (h ▸ hB_le_PM))
      rw [normalizer_eq_of_isCoatom hM hPM_le hPM_ne hPM_norm_M] at hg
      exact hg
    · -- Subcase 2b: Op'M ≠ ⊥ -> C = C_M(OpM) has characteristic Hall p'-subgroup K ≥ Op'M
      set C : Subgroup S := Subgroup.centralizer (OpM : Set S) ⊓ M
      have hCM : C ≤ M := inf_le_right
      have hMnC : M ≤ Subgroup.normalizer (C : Set S) := by
        intro m hm
        rw [Subgroup.mem_normalizer_iff]
        have hconj : ∀ m' ∈ M, ∀ c ∈ C, m' * c * m'⁻¹ ∈ C := by
          intro m' hm' c ⟨hcZ, hcM⟩
          refine ⟨?_, M.mul_mem (M.mul_mem hm' hcM) (M.inv_mem hm')⟩
          change m' * c * m'⁻¹ ∈ Subgroup.centralizer (OpM : Set S)
          rw [Subgroup.mem_centralizer_iff]
          intro y hy
          have hy' : m'⁻¹ * y * m' ∈ OpM := by
            have := (Subgroup.mem_normalizer_iff.mp (hMnOpM (M.inv_mem hm')) y).mp hy
            simpa using this
          have h1 := (Subgroup.mem_centralizer_iff.mp hcZ) (m'⁻¹ * y * m') hy'
          calc y * (m' * c * m'⁻¹) = m' * ((m'⁻¹ * y * m') * c) * m'⁻¹ := by group
            _ = m' * (c * (m'⁻¹ * y * m')) * m'⁻¹ := by rw [h1]
            _ = (m' * c * m'⁻¹) * y := by group
        intro c
        constructor
        · exact hconj m hm c
        · intro hmc
          have h1 := hconj m⁻¹ (M.inv_mem hm) (m * c * m⁻¹) hmc
          have heq : m⁻¹ * (m * c * m⁻¹) * (m⁻¹)⁻¹ = c := by group
          rwa [heq] at h1
      set ZC : Subgroup C := OpM.subgroupOf C
      set QC : Subgroup C := Op'M.subgroupOf C
      have hZC_cent : ZC ≤ Subgroup.center C := by
        intro z hz
        rw [Subgroup.mem_center_iff]
        intro c
        exact Subtype.ext ((Subgroup.mem_centralizer_iff.mp c.2.1) z.1 hz).symm
      have hZC_p : IsPGroup p ZC := by
        rintro ⟨x, ⟨_, ⟨y, hy, rfl⟩, hyx⟩⟩
        obtain ⟨k, hk⟩ := hOpM_p ⟨y, hy⟩
        refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
        change x.1 ^ p ^ k = 1
        change y.1.1 = x.1 at hyx
        rw [← hyx]
        exact congrArg (fun z : OpM_in => z.1.1.1) hk
      have hOp'M_le_C : Op'M ≤ C := by
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨?_, y.1.2⟩
        change y.1.1 ∈ Subgroup.centralizer (OpM : Set S)
        rw [Subgroup.mem_centralizer_iff]
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact congrArg (fun z : FM_sub => z.1.1) (hFM_comm x hx y hy)
      have hQC_cop : ¬ p ∣ Nat.card QC := by
        have h1 : Nat.card QC = Nat.card Op'M :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe hOp'M_le_C).toEquiv
        have h2 : Nat.card Op'M = Nat.card Op'M_in := by
          rw [Subgroup.card_map_of_injective M.subtype_injective,
            Subgroup.card_map_of_injective FM_sub.subtype_injective]
        rw [h1, h2]
        exact hOp'M_cop
      have hC_comm : _root_.commutator C ≤ ZC ⊔ QC := by
        change ⁅(⊤ : Subgroup C), (⊤ : Subgroup C)⁆ ≤ ZC ⊔ QC
        rw [Subgroup.commutator_le]
        intro a _ b _
        have hmem_FM : (⟨a.1, a.2.2⟩ : M) * ⟨b.1, b.2.2⟩ * (⟨a.1, a.2.2⟩ : M)⁻¹ *
            (⟨b.1, b.2.2⟩ : M)⁻¹ ∈ FM_sub :=
          hMcomm (Subgroup.commutator_mem_commutator
            (show (⟨a.1, a.2.2⟩ : M) ∈ (⊤ : Subgroup M) from trivial)
            (show (⟨b.1, b.2.2⟩ : M) ∈ (⊤ : Subgroup M) from trivial))
        set w : FM_sub := ⟨⟨a.1, a.2.2⟩ * ⟨b.1, b.2.2⟩ * (⟨a.1, a.2.2⟩ : M)⁻¹ *
          (⟨b.1, b.2.2⟩ : M)⁻¹, hmem_FM⟩
        have hw_sup : w ∈ OpM_in ⊔ Op'M_in := hFM_sup ▸ mem_top w
        obtain ⟨u, hu, v, hv, huv⟩ := Subgroup.mem_sup_of_normal_left.mp hw_sup
        have hvC : v.1.1 ∈ C := hOp'M_le_C ⟨v.1, ⟨v, hv, rfl⟩, rfl⟩
        have hwC : w.1.1 ∈ C := (⁅a, b⁆ : C).2
        have huC : u.1.1 ∈ C := by
          have h1 : u.1.1 * v.1.1 = w.1.1 := congrArg (fun z : FM_sub => z.1.1) huv
          have h2 : u.1.1 = w.1.1 * (v.1.1)⁻¹ := by rw [← h1]; group
          rw [h2]; exact C.mul_mem hwC (C.inv_mem hvC)
        have h1 : (⁅a, b⁆ : C) = ⟨u.1.1, huC⟩ * ⟨v.1.1, hvC⟩ := by
          apply Subtype.ext
          exact (congrArg (fun z : FM_sub => z.1.1) huv).symm
        rw [h1]
        exact mul_mem (Subgroup.mem_sup_left ⟨u.1, ⟨u, hu, rfl⟩, rfl⟩)
          (Subgroup.mem_sup_right ⟨v.1, ⟨v, hv, rfl⟩, rfl⟩)
      obtain ⟨KC, hKC_char, hKC_cop, hKC_mem⟩ :=
        exists_normal_hall_p'_of_comm_le hp ZC QC hZC_cent hZC_p hQC_cop hC_comm
      set K : Subgroup S := KC.map C.subtype
      have hK_le_M : K ≤ M := (Subgroup.map_subtype_le KC).trans hCM
      have hMnK : M ≤ Subgroup.normalizer (K : Set S) :=
        normal_map_of_characteristic hCM hMnC hKC_char
      have hK_cop : ¬ p ∣ Nat.card K := by
        rw [Subgroup.card_map_of_injective C.subtype_injective]; exact hKC_cop
      have hOp'M_le_K : Op'M ≤ K := by
        intro x hx
        have hxC : x ∈ C := hOp'M_le_C hx
        refine ⟨⟨x, hxC⟩, hKC_mem ⟨x, hxC⟩ ?_, rfl⟩
        have hord_eq : orderOf (⟨x, hxC⟩ : C) = orderOf (⟨x, hx⟩ : Op'M) := by
          have h1 : orderOf x = orderOf (⟨x, hxC⟩ : C) :=
            orderOf_injective C.subtype Subtype.val_injective ⟨x, hxC⟩
          have h2 : orderOf x = orderOf (⟨x, hx⟩ : Op'M) :=
            orderOf_injective Op'M.subtype Subtype.val_injective ⟨x, hx⟩
          exact h1.symm.trans h2
        rw [hord_eq]
        have hdvd : orderOf (⟨x, hx⟩ : Op'M) ∣ Nat.card Op'M := orderOf_dvd_natCard _
        have hOp'M_cop' : ¬ p ∣ Nat.card Op'M := by
          rw [Subgroup.card_map_of_injective M.subtype_injective,
            Subgroup.card_map_of_injective FM_sub.subtype_injective]
          exact hOp'M_cop
        exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hOp'M_cop').symm.coprime_dvd_left hdvd
      have hKne : K ≠ ⊥ := fun h => hOp'bot (le_bot_iff.mp (h ▸ hOp'M_le_K))
      -- Show K^{g⁻¹} ≤ M (by h_p') and K^{g⁻¹} ≤ C (since P_M normalizes K^{g⁻¹})
      set Kg : Subgroup S := K.map (MulAut.conj g⁻¹).toMonoidHom
      have hKg_le_M : Kg ≤ M := by
        apply h_p'
        · rw [conj_le_normalizer_iff]
          exact hBg_le_M.trans hMnK
        · rw [conj_subgroup_card]; exact hK_cop
      have hPM_norm_Kg : P_M ≤ Subgroup.normalizer (Kg : Set S) := by
        rw [conj_le_normalizer_iff]
        have hPMg : P_M.map (MulAut.conj g).toMonoidHom ≤ M := by
          rintro _ ⟨x, hx, rfl⟩
          exact hPM_le ((Subgroup.mem_normalizer_iff.mp hg x).mp hx)
        exact hPMg.trans hMnK
      have hKg_le_C : Kg ≤ C := by
        intro k hk
        refine ⟨?_, hKg_le_M hk⟩
        change k ∈ Subgroup.centralizer (OpM : Set S)
        rw [Subgroup.mem_centralizer_iff]
        intro x hx
        have hcomm_mem : x * k * x⁻¹ * k⁻¹ ∈ OpM ⊓ Kg := by
          refine ⟨?_, ?_⟩
          · have h1 := (Subgroup.mem_normalizer_iff.mp (hMnOpM (hKg_le_M hk)) x⁻¹).mp (OpM.inv_mem hx)
            have h2 := OpM.mul_mem hx h1
            have heq : x * (k * x⁻¹ * k⁻¹) = x * k * x⁻¹ * k⁻¹ := by group
            rwa [heq] at h2
          · have h1 := (Subgroup.mem_normalizer_iff.mp (hPM_norm_Kg (hOpM_le_PM hx)) k).mp hk
            exact Kg.mul_mem h1 (Kg.inv_mem hk)
        have hinf_bot : OpM ⊓ Kg = ⊥ := by
          rw [eq_bot_iff]
          intro u ⟨hu1, hu2⟩
          rw [mem_bot]
          have hOpM_p' : IsPGroup p OpM := by
            rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩⟩
            obtain ⟨r, hr⟩ := hOpM_p ⟨y, hy⟩
            exact ⟨r, Subtype.ext (congrArg (fun z : OpM_in => z.1.1.1) hr)⟩
          obtain ⟨r, hr⟩ := hOpM_p' ⟨u, hu1⟩
          have hdvd1 : orderOf u ∣ p ^ r := orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hr)
          have hdvd2 : orderOf u ∣ Nat.card Kg := by
            have h1 : orderOf u = orderOf (⟨u, hu2⟩ : Kg) :=
              orderOf_injective Kg.subtype Subtype.val_injective ⟨u, hu2⟩
            rw [h1]; exact orderOf_dvd_natCard _
          have hKg_cop : ¬ p ∣ Nat.card Kg := by rw [conj_subgroup_card]; exact hK_cop
          have hcop : (p ^ r).Coprime (Nat.card Kg) :=
            ((Nat.Prime.coprime_iff_not_dvd hp).mpr hKg_cop).pow_left r
          have hdvd_gcd : orderOf u ∣ Nat.gcd (p ^ r) (Nat.card Kg) := Nat.dvd_gcd hdvd1 hdvd2
          rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd_gcd
          exact orderOf_eq_one_iff.mp hdvd_gcd
        rw [hinf_bot, mem_bot] at hcomm_mem
        calc x * k = (x * k * x⁻¹ * k⁻¹) * k * x := by group
          _ = 1 * k * x := by rw [hcomm_mem]
          _ = k * x := by group
      have hKg_le_K : Kg ≤ K := by
        intro k hk
        have hkC : k ∈ C := hKg_le_C hk
        refine ⟨⟨k, hkC⟩, hKC_mem ⟨k, hkC⟩ ?_, rfl⟩
        have hord_eq : orderOf (⟨k, hkC⟩ : C) = orderOf (⟨k, hk⟩ : Kg) := by
          have h1 : orderOf k = orderOf (⟨k, hkC⟩ : C) :=
            orderOf_injective C.subtype Subtype.val_injective ⟨k, hkC⟩
          have h2 : orderOf k = orderOf (⟨k, hk⟩ : Kg) :=
            orderOf_injective Kg.subtype Subtype.val_injective ⟨k, hk⟩
          exact h1.symm.trans h2
        rw [hord_eq]
        have hKg_cop : ¬ p ∣ Nat.card Kg := by rw [conj_subgroup_card]; exact hK_cop
        exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hKg_cop).symm.coprime_dvd_left
          (orderOf_dvd_natCard _)
      have hKg_eq_K : Kg = K :=
        Subgroup.eq_of_le_of_card_ge hKg_le_K (le_of_eq (conj_subgroup_card g⁻¹ K).symm)
      have hg_norm : g ∈ Subgroup.normalizer (K : Set S) := by
        rw [Subgroup.mem_normalizer_iff]
        intro x
        constructor
        · intro hx
          rw [← hKg_eq_K] at hx
          rcases hx with ⟨y, hy, hyx⟩
          simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hyx
          have heq : g * x * g⁻¹ = y := by rw [← hyx]; group
          rwa [heq]
        · intro hgx
          have hmem : x ∈ Kg := ⟨g * x * g⁻¹, hgx, by
            simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩
          rwa [hKg_eq_K] at hmem
      rwa [normalizer_eq_of_isCoatom hM hK_le_M hKne hMnK] at hg_norm

/- ### Part 5: Final Assembly of Theorem 9.1 (`H3`) -/

lemma normalizer_strict_of_pGroup_lt {S : Type*} [Group S] [Finite S] {p : ℕ} (hp : p.Prime)
    {R P : Subgroup S} (hP : IsPGroup p P) (hRP : R < P) :
    R < P ⊓ Subgroup.normalizer (R : Set S) := by
  have : Fact p.Prime := ⟨hp⟩
  have hPnil : Group.IsNilpotent P := hP.isNilpotent
  have hRP_sub : R.subgroupOf P < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hRP.ne
    apply le_antisymm hRP.le
    intro x hx
    have : (⟨x, hx⟩ : P) ∈ R.subgroupOf P := htop ▸ mem_top _
    exact this
  have hnorm_gt : R.subgroupOf P < Subgroup.normalizer (R.subgroupOf P : Set P) :=
    normalizerCondition_of_isNilpotent hPnil (R.subgroupOf P) hRP_sub
  obtain ⟨⟨x, hxP⟩, hxnorm, hxnR⟩ := SetLike.not_le_iff_exists.mp hnorm_gt.not_ge
  rw [lt_iff_le_and_ne]
  refine ⟨le_inf hRP.le Subgroup.le_normalizer, fun heq => hxnR ?_⟩
  have hx_in : x ∈ P ⊓ Subgroup.normalizer (R : Set S) := by
    refine ⟨hxP, ?_⟩
    change x ∈ Subgroup.normalizer (R : Set S)
    rw [Subgroup.mem_normalizer_iff]
    intro r
    constructor
    · intro hr
      exact (Subgroup.mem_normalizer_iff.mp hxnorm ⟨r, hRP.le hr⟩).mp hr
    · intro hxr
      have h1 : x * r * x⁻¹ ∈ P := hRP.le hxr
      have hrP : r ∈ P := by
        have heq' : r = x⁻¹ * (x * r * x⁻¹) * x := by group
        rw [heq']; exact P.mul_mem (P.mul_mem (P.inv_mem hxP) h1) hxP
      exact (Subgroup.mem_normalizer_iff.mp hxnorm ⟨r, hrP⟩).mpr hxr
  rw [← heq] at hx_in
  exact hx_in

lemma main_theorem_H3 :
    OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.H3 := by
  classical
  intro S _ _ _ hSodd hSsolv _ _ hH1 hUniqueRank3 M p B hM hp hBM hBcomm hBp hBcard h_p'
  have : Fact p.Prime := ⟨hp⟩
  have hBne : B ≠ ⊥ := by
    intro hbot
    rw [hbot, Subgroup.card_bot] at hBcard
    have := Nat.one_lt_pow two_ne_zero hp.one_lt
    omega
  have hBp_grp : IsPGroup p B := fun b => ⟨1, Subtype.ext (by simpa using hBp b.1 b.2)⟩
  refine ⟨M, ⟨hM, hBM⟩, ?_⟩
  by_contra hnot_uniq
  push Not at hnot_uniq
  -- Pick L ≠ M maximal containing B maximizing |(L ⊓ M)|_p
  have := Fintype.ofFinite (Subgroup S)
  let Bad (L : Subgroup S) : Prop := IsCoatom L ∧ B ≤ L ∧ L ≠ M
  let BadSet := Finset.univ.filter Bad
  have hBadSet_ne : BadSet.Nonempty := by
    obtain ⟨L, ⟨hL, hBL⟩, hLne⟩ := hnot_uniq
    exact ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL, hBL, hLne⟩⟩
  obtain ⟨L, hLS, hLmax⟩ := BadSet.exists_max_image
    (fun H => (Nat.card (H ⊓ M : Subgroup S)).factorization p) hBadSet_ne
  have ⟨hL, hBL, hLne⟩ := (Finset.mem_filter.mp hLS).2
  -- Helper: any L' with P_L' ≤ M and N_S(P_L') ≤ M forces L' = M
  have hFrattini : ∀ (L' : Subgroup S), IsCoatom L' → B ≤ L' →
      ∀ (PL' : Subgroup S), PL' ≤ L' → PL' ≤ M →
      (IsPGroup p PL' ∧ ¬ p ∣ Nat.card L' / Nat.card PL') →
      Subgroup.normalizer (PL' : Set S) ≤ M → L' = M := by
    intro L' hL' hBL' PL' hPL'_L' hPL'_M hPL'_sy hNPL'_M
    have hL'solv : Group.IsSolvable L' := hSsolv L' hL'.1
    have hL'odd : Odd (Nat.card L') := hSodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card L')
    obtain ⟨FL_sub, hFL_norm, hFL_nil, hFL_max⟩ := exists_fitting (G := L')
    obtain ⟨OpL_in, Op'L_in, hOpL_char, hOp'L_char, hOpL_p, hOp'L_cop, hFL_sup, _, _, _⟩ :=
      nilpotent_Op_and_Op' hFL_nil hp
    set FL : Subgroup S := FL_sub.map L'.subtype
    set OpL : Subgroup S := (OpL_in.map FL_sub.subtype).map L'.subtype
    set Op'L : Subgroup S := (Op'L_in.map FL_sub.subtype).map L'.subtype
    have hFL_le_L' : FL ≤ L' := Subgroup.map_subtype_le FL_sub
    have hL'nFL : L' ≤ Subgroup.normalizer (FL : Set S) := by
      intro x hx
      rw [Subgroup.mem_normalizer_iff]
      intro y
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨x, hx⟩ * a * ⟨x, hx⟩⁻¹, hFL_norm.conj_mem a ha ⟨x, hx⟩, rfl⟩
      · rintro ⟨a, ha, hay⟩
        refine ⟨⟨x, hx⟩⁻¹ * a * ⟨x, hx⟩, by simpa using hFL_norm.conj_mem a ha ⟨x, hx⟩⁻¹, ?_⟩
        change x⁻¹ * a.1 * x = y
        change a.1 = x * y * x⁻¹ at hay
        rw [hay]; group
    have hL'nOpL : L' ≤ Subgroup.normalizer (OpL : Set S) := by
      intro x hx
      rw [Subgroup.mem_normalizer_iff]
      let e : MulAut FL_sub :=
        { toFun := fun a => ⟨⟨x, hx⟩ * a.1 * ⟨x, hx⟩⁻¹, hFL_norm.conj_mem a.1 a.2 ⟨x, hx⟩⟩
          invFun := fun a => ⟨⟨x, hx⟩⁻¹ * a.1 * ⟨x, hx⟩, by simpa using hFL_norm.conj_mem a.1 a.2 ⟨x, hx⟩⁻¹⟩
          left_inv := fun a => Subtype.ext (Subtype.ext (by change x⁻¹ * (x * a.1.1 * x⁻¹) * x = a.1.1; group))
          right_inv := fun a => Subtype.ext (Subtype.ext (by change x * (x⁻¹ * a.1.1 * x) * x⁻¹ = a.1.1; group))
          map_mul' := fun a b => Subtype.ext (Subtype.ext (by
            change x * (a.1.1 * b.1.1) * x⁻¹ = (x * a.1.1 * x⁻¹) * (x * b.1.1 * x⁻¹); group)) }
      intro y
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        refine ⟨(e a).1, ⟨e a, ?_, rfl⟩, rfl⟩
        have h := (Subgroup.characteristic_iff_comap_eq.mp hOpL_char) e⁻¹
        have hmem : e a ∈ OpL_in.comap e⁻¹.toMonoidHom := by simpa using ha
        rwa [h] at hmem
      · rintro ⟨_, ⟨a, ha, rfl⟩, hay⟩
        refine ⟨(e⁻¹ a).1, ⟨e⁻¹ a, ?_, rfl⟩, ?_⟩
        · have h := (Subgroup.characteristic_iff_comap_eq.mp hOpL_char) e
          have hmem : e⁻¹ a ∈ OpL_in.comap e.toMonoidHom := by simpa using ha
          rwa [h] at hmem
        · change x⁻¹ * a.1.1 * x = y
          change a.1.1 = x * y * x⁻¹ at hay
          rw [hay]; group
    have hL'nOp'L : L' ≤ Subgroup.normalizer (Op'L : Set S) := by
      intro x hx
      rw [Subgroup.mem_normalizer_iff]
      let e : MulAut FL_sub :=
        { toFun := fun a => ⟨⟨x, hx⟩ * a.1 * ⟨x, hx⟩⁻¹, hFL_norm.conj_mem a.1 a.2 ⟨x, hx⟩⟩
          invFun := fun a => ⟨⟨x, hx⟩⁻¹ * a.1 * ⟨x, hx⟩, by simpa using hFL_norm.conj_mem a.1 a.2 ⟨x, hx⟩⁻¹⟩
          left_inv := fun a => Subtype.ext (Subtype.ext (by change x⁻¹ * (x * a.1.1 * x⁻¹) * x = a.1.1; group))
          right_inv := fun a => Subtype.ext (Subtype.ext (by change x * (x⁻¹ * a.1.1 * x) * x⁻¹ = a.1.1; group))
          map_mul' := fun a b => Subtype.ext (Subtype.ext (by
            change x * (a.1.1 * b.1.1) * x⁻¹ = (x * a.1.1 * x⁻¹) * (x * b.1.1 * x⁻¹); group)) }
      intro y
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        refine ⟨(e a).1, ⟨e a, ?_, rfl⟩, rfl⟩
        have h := (Subgroup.characteristic_iff_comap_eq.mp hOp'L_char) e⁻¹
        have hmem : e a ∈ Op'L_in.comap e⁻¹.toMonoidHom := by simpa using ha
        rwa [h] at hmem
      · rintro ⟨_, ⟨a, ha, rfl⟩, hay⟩
        refine ⟨(e⁻¹ a).1, ⟨e⁻¹ a, ?_, rfl⟩, ?_⟩
        · have h := (Subgroup.characteristic_iff_comap_eq.mp hOp'L_char) e
          have hmem : e⁻¹ a ∈ Op'L_in.comap e.toMonoidHom := by simpa using ha
          rwa [h] at hmem
        · change x⁻¹ * a.1.1 * x = y
          change a.1.1 = x * y * x⁻¹ at hay
          rw [hay]; group
    have hOp'L_le_M : Op'L ≤ M := by
      apply h_p'
      · exact hBL'.trans hL'nOp'L
      · rw [Subgroup.card_map_of_injective L'.subtype_injective,
          Subgroup.card_map_of_injective FL_sub.subtype_injective]
        exact hOp'L_cop
    -- OpL ≤ PL' (since OpL is a normal p-subgroup of L' and PL' is Sylow p of L')
    have hOpL_le_PL' : OpL ≤ PL' := by
      set PL'_in : Subgroup L' := PL'.subgroupOf L'
      have hPL'_in_p : IsPGroup p PL'_in := by
        rintro ⟨x, hx⟩
        obtain ⟨k, hk⟩ := hPL'_sy.1 ⟨x.1, hx⟩
        have hk' : x.1 ^ p ^ k = 1 := congrArg Subtype.val hk
        exact ⟨k, Subtype.ext (Subtype.ext hk')⟩
      have hPL'_in_card : Nat.card PL'_in = Nat.card PL' :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPL'_L').toEquiv
      obtain ⟨SL, hPL'_le_SL⟩ := hPL'_in_p.exists_le_sylow
      have hPL'_eq_SL : PL'_in = SL := by
        apply Subgroup.eq_of_le_of_card_ge hPL'_le_SL
        have h1 : Nat.card (SL : Subgroup L') = p ^ (Nat.card L').factorization p :=
          Sylow.card_eq_multiplicity SL
        obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hPL'_in_p
        rw [h1, ha]
        have hle_a : (Nat.card L').factorization p ≤ a := by
          by_contra hlt
          push Not at hlt
          have hpa1 : p ^ (a + 1) ∣ Nat.card L' :=
            (pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd (Nat.card L') p)
          have hdiv : p ∣ Nat.card L' / p ^ a := by
            rw [pow_succ] at hpa1
            obtain ⟨t, ht⟩ := hpa1
            exact ⟨t, by rw [ht, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hp.pos a)]⟩
          rw [← ha, hPL'_in_card] at hdiv
          exact hPL'_sy.2 hdiv
        exact Nat.pow_le_pow_right hp.pos hle_a
      set OpL_in_L' : Subgroup L' := OpL.subgroupOf L'
      have hOpL_in_L'_norm : OpL_in_L'.Normal := by
        constructor; intro x hx g; exact (Subgroup.mem_normalizer_iff.mp (hL'nOpL g.2) x.1).mp hx
      have hOpL_in_L'_p : IsPGroup p OpL_in_L' := by
        rintro ⟨x, ⟨_, ⟨y, hy, rfl⟩, hyx⟩⟩
        obtain ⟨k, hk⟩ := hOpL_p ⟨y, hy⟩
        refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
        change x.1 ^ p ^ k = 1
        change y.1.1 = x.1 at hyx
        rw [← hyx]
        exact congrArg (fun z : OpL_in => z.1.1.1) hk
      obtain ⟨QL, hOp_le_QL⟩ := hOpL_in_L'_p.exists_le_sylow
      obtain ⟨m, rfl⟩ := MulAction.exists_smul_eq L' QL SL
      intro x hx
      have hxL' : x ∈ L' := (Subgroup.map_subtype_le _ (Subgroup.map_mono (Subgroup.map_subtype_le _) hx))
      have hgx : m⁻¹ * ⟨x, hxL'⟩ * m ∈ (QL : Subgroup L') :=
        hOp_le_QL (by simpa using hOpL_in_L'_norm.conj_mem _ hx m⁻¹)
      have hcoe := Sylow.coe_smul (g := m) (P := QL)
      have hmem_SL : (⟨x, hxL'⟩ : L') ∈ ((m • QL : Sylow p L') : Set L') := by
        rw [hcoe]
        exact ⟨m⁻¹ * ⟨x, hxL'⟩ * m, hgx, by simp [MulAut.conj_apply]; group⟩
      have hmem_PL' : (⟨x, hxL'⟩ : L') ∈ PL'_in := hPL'_eq_SL ▸ hmem_SL
      exact hmem_PL'
    have hFL_le_M : FL ≤ M := by
      rintro _ ⟨x, hx, rfl⟩
      have hx_sup : (⟨x, hx⟩ : FL_sub) ∈ OpL_in ⊔ Op'L_in := hFL_sup ▸ mem_top _
      obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_left.mp hx_sup
      have haM : a.1.1 ∈ M := hPL'_M (hOpL_le_PL' ⟨a.1, ⟨a, ha, rfl⟩, rfl⟩)
      have hbM : b.1.1 ∈ M := hOp'L_le_M ⟨b.1, ⟨b, hb, rfl⟩, rfl⟩
      have heq : a.1.1 * b.1.1 = x.1 := congrArg (fun z : FL_sub => z.1.1) hab
      change x.1 ∈ M
      rw [← heq]
      exact M.mul_mem haM hbM
    -- If FL has rank >= 3 for some q, hUniqueRank3 gives L' = M directly
    by_cases hRank3 : ∃ (q : ℕ) (E : Subgroup S), q.Prime ∧ E ≤ FL ∧
        (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) ∧ (∀ a ∈ E, a ^ q = 1) ∧ q ^ 3 ≤ Nat.card E
    · obtain ⟨q, E, hq, hE_le, hE_ab, hE_exp, hE_card⟩ := hRank3
      have hFL_nil_S : Group.IsNilpotent FL := by
        let e : FL_sub ≃* FL :=
          { toFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
            invFun := fun y => ⟨⟨y.1, hFL_le_L' y.2⟩, by
              rcases y.2 with ⟨a, ha, hay⟩
              have : (⟨y.1, hFL_le_L' y.2⟩ : L') = a := Subtype.ext hay.symm
              rwa [this]⟩
            left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
            right_inv := fun _ => Subtype.ext rfl
            map_mul' := fun _ _ => Subtype.ext rfl }
        exact isNilpotent_of_mulEquiv hFL_nil e
      obtain ⟨U, F1, hUF1, hF1L', hL'nF1, hF1nil, hUuniq⟩ :=
        hUniqueRank3 L' FL q E hL' hFL_le_L' hL'nFL hFL_nil_S hq hE_le hE_ab hE_exp hE_card
      have hF1_le_FL : F1 ≤ FL := by
        have hF1_sub_norm : (F1.subgroupOf L').Normal := by
          constructor; intro x hx g; exact (Subgroup.mem_normalizer_iff.mp (hL'nF1 g.2) x.1).mp hx
        have hF1_sub_nil : Group.IsNilpotent (F1.subgroupOf L') := by
          let e : F1 ≃* F1.subgroupOf L' :=
            { toFun := fun x => ⟨⟨x.1, hF1L' x.2⟩, x.2⟩
              invFun := fun y => ⟨y.1.1, y.2⟩
              left_inv := fun _ => Subtype.ext rfl
              right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
              map_mul' := fun _ _ => Subtype.ext (Subtype.ext rfl) }
          exact isNilpotent_of_mulEquiv hF1nil e
        have hle := hFL_max (F1.subgroupOf L') hF1_sub_norm hF1_sub_nil
        intro x hx; exact ⟨⟨x, hF1L' hx⟩, hle hx, rfl⟩
      obtain ⟨L0, _, hL0uniq⟩ := hUuniq
      exact (hL0uniq L' ⟨hL', hUF1.trans hF1L'⟩).trans
        (hL0uniq M ⟨hM, hUF1.trans (hF1_le_FL.trans hFL_le_M)⟩).symm
    · -- Otherwise hH1 gives commutator L' ≤ FL, so N := PL' ⊔ Op'L ◁ L', Frattini gives L' ≤ M
      push Not at hRank3
      have hL'comm : _root_.commutator L' ≤ FL_sub := by
        apply hH1 L' hL'odd hL'solv FL_sub hFL_norm hFL_nil hFL_max
        intro q E hq hE_le hE_ab hE_exp
        by_contra hge
        push Not at hge
        have hcard_eq : Nat.card (E.map L'.subtype) = Nat.card E :=
          Subgroup.card_map_of_injective L'.subtype_injective
        have h1 := hRank3 q (E.map L'.subtype) hq (Subgroup.map_mono hE_le)
          (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact congrArg Subtype.val (hE_ab a ha b hb))
          (by rintro _ ⟨a, ha, rfl⟩; exact congrArg Subtype.val (hE_exp a ha))
        omega
      set N : Subgroup S := PL' ⊔ Op'L
      have hOp'L_le_L' : Op'L ≤ L' := (Subgroup.map_mono (Subgroup.map_subtype_le _)).trans hFL_le_L'
      have hN_le_L' : N ≤ L' := sup_le hPL'_L' hOp'L_le_L'
      have hFL_le_N : FL ≤ N := by
        rintro _ ⟨x, hx, rfl⟩
        have hx_sup : (⟨x, hx⟩ : FL_sub) ∈ OpL_in ⊔ Op'L_in := hFL_sup ▸ mem_top _
        obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_left.mp hx_sup
        have haN : a.1.1 ∈ N := Subgroup.mem_sup_left (hOpL_le_PL' ⟨a.1, ⟨a, ha, rfl⟩, rfl⟩)
        have hbN : b.1.1 ∈ N := Subgroup.mem_sup_right ⟨b.1, ⟨b, hb, rfl⟩, rfl⟩
        have heq : a.1.1 * b.1.1 = x.1 := congrArg (fun z : FL_sub => z.1.1) hab
        change x.1 ∈ N
        rw [← heq]; exact N.mul_mem haN hbN
      have hL'nN : L' ≤ Subgroup.normalizer (N : Set S) := by
        intro x hx
        rw [Subgroup.mem_normalizer_iff]
        have hconj : ∀ x' ∈ L', ∀ y ∈ N, x' * y * x'⁻¹ ∈ N := by
          intro x' hx' y hy
          have hcm : (⟨x', hx'⟩ : L') * ⟨y, hN_le_L' hy⟩ * (⟨x', hx'⟩ : L')⁻¹ *
              (⟨y, hN_le_L' hy⟩ : L')⁻¹ ∈ FL_sub :=
            hL'comm (Subgroup.commutator_mem_commutator
              (show (⟨x', hx'⟩ : L') ∈ (⊤ : Subgroup L') from trivial)
              (show (⟨y, hN_le_L' hy⟩ : L') ∈ (⊤ : Subgroup L') from trivial))
          have hcmN : x' * y * x'⁻¹ * y⁻¹ ∈ N := hFL_le_N ⟨_, hcm, rfl⟩
          have h1 := N.mul_mem hcmN hy
          have heq : (x' * y * x'⁻¹ * y⁻¹) * y = x' * y * x'⁻¹ := by group
          rwa [heq] at h1
        intro y
        constructor
        · exact hconj x hx y
        · intro hxy
          have h1 := hconj x⁻¹ (L'.inv_mem hx) (x * y * x⁻¹) hxy
          have heq : x⁻¹ * (x * y * x⁻¹) * (x⁻¹)⁻¹ = y := by group
          rwa [heq] at h1
      -- Frattini: every g ∈ L' lies in Op'L * N_{L'}(PL') ≤ M
      have hL'_le_M : L' ≤ M := by
        intro g hg
        set PL'_N : Subgroup N := PL'.subgroupOf N
        have hPL'_N_p : IsPGroup p PL'_N := by
          rintro ⟨x, hx⟩
          obtain ⟨k, hk⟩ := hPL'_sy.1 ⟨x.1, hx⟩
          have hk' : x.1 ^ p ^ k = 1 := congrArg Subtype.val hk
          exact ⟨k, Subtype.ext (Subtype.ext hk')⟩
        have hPL'_N_card : Nat.card PL'_N = Nat.card PL' :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : PL' ≤ N)).toEquiv
        obtain ⟨SN, hPL'_le_SN⟩ := hPL'_N_p.exists_le_sylow
        have hPL'_eq_SN : PL'_N = SN := by
          apply Subgroup.eq_of_le_of_card_ge hPL'_le_SN
          have h1 : Nat.card (SN : Subgroup N) = p ^ (Nat.card N).factorization p :=
            Sylow.card_eq_multiplicity SN
          obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hPL'_N_p
          rw [h1, ha]
          have hle_a : (Nat.card N).factorization p ≤ a := by
            have hN_dvd : Nat.card N ∣ Nat.card L' := Subgroup.card_dvd_of_le hN_le_L'
            have hfac_le : (Nat.card N).factorization p ≤ (Nat.card L').factorization p :=
              (Nat.factorization_le_iff_dvd (Nat.card_pos (α := N)).ne'
                (Nat.card_pos (α := L')).ne').mpr hN_dvd p
            by_contra hlt
            push Not at hlt
            have hpa1 : p ^ (a + 1) ∣ Nat.card L' :=
              (pow_dvd_pow p (by omega)).trans (Nat.ordProj_dvd (Nat.card L') p)
            have hdiv : p ∣ Nat.card L' / p ^ a := by
              rw [pow_succ] at hpa1
              obtain ⟨t, ht⟩ := hpa1
              exact ⟨t, by rw [ht, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hp.pos a)]⟩
            rw [← ha, hPL'_N_card] at hdiv
            exact hPL'_sy.2 hdiv
          exact Nat.pow_le_pow_right hp.pos hle_a
        -- Conjugate PL'_N by g (which acts on N)
        set PL'g : Subgroup S := PL'.map (MulAut.conj g).toMonoidHom
        have hPL'g_le_N : PL'g ≤ N := by
          rintro _ ⟨x, hx, rfl⟩
          simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
          exact (Subgroup.mem_normalizer_iff.mp (hL'nN hg) x).mp (Subgroup.mem_sup_left hx)
        set PL'g_N : Subgroup N := PL'g.subgroupOf N
        have hPL'g_N_p : IsPGroup p PL'g_N := by
          rintro ⟨x, ⟨y, hy, hyx⟩⟩
          simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hyx
          obtain ⟨k, hk⟩ := hPL'_sy.1 ⟨y, hy⟩
          have hk' : y ^ p ^ k = 1 := congrArg Subtype.val hk
          refine ⟨k, Subtype.ext (Subtype.ext ?_)⟩
          change x.1 ^ p ^ k = 1
          change g * y * g⁻¹ = x.1 at hyx
          rw [← hyx]
          have h1 : (g * y * g⁻¹) ^ p ^ k = g * y ^ p ^ k * g⁻¹ := by simp
          rw [h1, hk']; group
        obtain ⟨SN2, hPL'g_le_SN2⟩ := hPL'g_N_p.exists_le_sylow
        have hPL'g_eq_SN2 : PL'g_N = SN2 := by
          apply Subgroup.eq_of_le_of_card_ge hPL'g_le_SN2
          have h1 : Nat.card (SN2 : Subgroup N) = Nat.card (SN : Subgroup N) := by
            rw [Sylow.card_eq_multiplicity SN2, Sylow.card_eq_multiplicity SN]
          rw [h1, ← hPL'_eq_SN, hPL'_N_card]
          have h2 : Nat.card PL'g_N = Nat.card PL'g :=
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPL'g_le_N).toEquiv
          rw [h2, conj_subgroup_card]
        obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N SN SN2
        -- Write n.1 = f * x with f ∈ Op'L and x ∈ PL'
        have hn_mem : n.1 ∈ Op'L ⊔ PL' := by rw [sup_comm]; exact n.2
        have hOp'L_norm_N : (Op'L.subgroupOf N).Normal := by
          constructor; intro a ha b; exact (Subgroup.mem_normalizer_iff.mp (hL'nOp'L (hN_le_L' b.2)) a.1).mp ha
        have hn_split : ∃ f ∈ Op'L, ∃ x ∈ PL', f * x = n.1 := by
          have hn' : n.1 ∈ (Op'L.subgroupOf N ⊔ PL'.subgroupOf N).map N.subtype := by
            have h1 : n ∈ Op'L.subgroupOf N ⊔ PL'.subgroupOf N := by
              have h2 : (Op'L.subgroupOf N ⊔ PL'.subgroupOf N).map N.subtype = Op'L ⊔ PL' := by
                rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le (le_sup_right : Op'L ≤ N),
                  Subgroup.map_subgroupOf_eq_of_le (le_sup_left : PL' ≤ N)]
              rw [← h2] at hn_mem
              rcases hn_mem with ⟨m, hm, hmn⟩
              have : m = n := Subtype.ext hmn
              rwa [← this]
            exact ⟨n, h1, rfl⟩
          rcases hn' with ⟨m, hm, hmn⟩
          obtain ⟨a, ha, b, hb, hab⟩ := Subgroup.mem_sup_of_normal_left.mp hm
          exact ⟨a.1, ha, b.1, hb, by rw [← hmn, ← hab]; rfl⟩
        obtain ⟨f, hf, x, hx, hfx⟩ := hn_split
        -- Show f⁻¹ * g ∈ normalizer PL'
        have hfg_norm : f⁻¹ * g ∈ Subgroup.normalizer (PL' : Set S) := by
          have hPL'g_eq_n : ∀ u : S, u ∈ PL' ↔ g * u * g⁻¹ ∈ PL'g := fun u =>
            ⟨fun hu => ⟨u, hu, by simp [MulAut.conj_apply]⟩, by
              rintro ⟨v, hv, hvu⟩
              simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hvu
              have : v = u := mul_left_cancel (mul_right_cancel hvu)
              rwa [← this]⟩
          have hconj_n : ∀ u ∈ PL', n.1 * u * n.1⁻¹ ∈ PL'g := by
            intro u hu
            have huSN : (⟨u, Subgroup.mem_sup_left hu⟩ : N) ∈ (SN : Subgroup N) := hPL'_eq_SN ▸ hu
            have hcoe := Sylow.coe_smul (g := n) (P := SN)
            have hmem : n * ⟨u, Subgroup.mem_sup_left hu⟩ * n⁻¹ ∈ ((n • SN : Sylow p N) : Set N) := by
              rw [hcoe]
              exact ⟨⟨u, Subgroup.mem_sup_left hu⟩, huSN, by simp [MulAut.conj_apply]⟩
            rw [hn] at hmem
            have hmem2 : n * ⟨u, Subgroup.mem_sup_left hu⟩ * n⁻¹ ∈ PL'g_N := hPL'g_eq_SN2.symm ▸ hmem
            exact hmem2
          have hconj_n_inv : ∀ u ∈ PL'g, n.1⁻¹ * u * n.1 ∈ PL' := by
            intro u hu
            have huSN2 : (⟨u, hPL'g_le_N hu⟩ : N) ∈ (SN2 : Subgroup N) := hPL'g_eq_SN2 ▸ hu
            rw [← hn] at huSN2
            have hcoe := Sylow.coe_smul (g := n) (P := SN)
            have hu' : (⟨u, hPL'g_le_N hu⟩ : N) ∈ MulAut.conj n • (SN : Set N) := hcoe ▸ huSN2
            rcases hu' with ⟨v, hv, hvn⟩
            have hv' : v = n⁻¹ * ⟨u, hPL'g_le_N hu⟩ * n := by
              have h1 : n * v * n⁻¹ = ⟨u, hPL'g_le_N hu⟩ := hvn
              rw [← h1]; group
            have hvPL' : v ∈ PL'_N := hPL'_eq_SN.symm ▸ hv
            rw [hv'] at hvPL'
            exact hvPL'
          rw [Subgroup.mem_normalizer_iff]
          intro u
          constructor
          · intro hu
            have h1 : g * u * g⁻¹ ∈ PL'g := ⟨u, hu, by simp [MulAut.conj_apply]⟩
            have h2 : n.1⁻¹ * (g * u * g⁻¹) * n.1 ∈ PL' := hconj_n_inv _ h1
            have h3 := PL'.mul_mem (PL'.mul_mem hx h2) (PL'.inv_mem hx)
            have heq : x * (n.1⁻¹ * (g * u * g⁻¹) * n.1) * x⁻¹ =
                (f⁻¹ * g) * u * (f⁻¹ * g)⁻¹ := by
              rw [← hfx]; group
            rwa [heq] at h3
          · intro hgu
            have h1 : x⁻¹ * ((f⁻¹ * g) * u * (f⁻¹ * g)⁻¹) * x ∈ PL' :=
              PL'.mul_mem (PL'.mul_mem (PL'.inv_mem hx) hgu) hx
            have h2 := hconj_n _ h1
            have heq : n.1 * (x⁻¹ * ((f⁻¹ * g) * u * (f⁻¹ * g)⁻¹) * x) * n.1⁻¹ =
                g * u * g⁻¹ := by
              rw [← hfx]; group
            rw [heq] at h2
            exact (hPL'g_eq_n u).mpr h2
        have hfg_M : f⁻¹ * g ∈ M := hNPL'_M hfg_norm
        have hf_M : f ∈ M := hOp'L_le_M hf
        have h1 := M.mul_mem hf_M hfg_M
        simpa [mul_assoc] using h1
      rcases hL'_le_M.eq_or_lt with h | h
      · exact h
      · exfalso
        exact hM.1 (hL'.2 M h)
  -- Pick Sylow p-subgroup R of L ⊓ M containing B
  have hB_le_LM : B ≤ L ⊓ M := le_inf hBL hBM
  have hB_in_LM_p : IsPGroup p (B.subgroupOf (L ⊓ M : Subgroup S)) := by
    rintro ⟨x, hx⟩; exact ⟨1, Subtype.ext (Subtype.ext (by simpa using hBp x.1 hx))⟩
  obtain ⟨R_sy, hB_le_Rsy⟩ := hB_in_LM_p.exists_le_sylow
  set R : Subgroup S := (R_sy : Subgroup (L ⊓ M : Subgroup S)).map (L ⊓ M : Subgroup S).subtype
  have hB_le_R : B ≤ R := fun b hb => ⟨⟨b, hB_le_LM hb⟩, hB_le_Rsy hb, rfl⟩
  have hR_le_L : R ≤ L := (Subgroup.map_subtype_le _).trans inf_le_left
  have hR_le_M : R ≤ M := (Subgroup.map_subtype_le _).trans inf_le_right
  have hR_p : IsPGroup p R := by
    rintro ⟨_, ⟨x, hx, rfl⟩⟩
    obtain ⟨k, hk⟩ := R_sy.2 ⟨x, hx⟩
    exact ⟨k, Subtype.ext (congrArg (fun z : R_sy => z.1.1) hk)⟩
  have hR_card : Nat.card R = p ^ (Nat.card (L ⊓ M : Subgroup S)).factorization p := by
    rw [Subgroup.card_map_of_injective (L ⊓ M : Subgroup S).subtype_injective]
    exact Sylow.card_eq_multiplicity R_sy
  -- Extend R to Sylow p-subgroups P_M of M and P_L of L
  have hR_in_M_p : IsPGroup p (R.subgroupOf M) := by
    rintro ⟨x, hx⟩; obtain ⟨k, hk⟩ := hR_p ⟨x.1, hx⟩
    have hk' : x.1 ^ p ^ k = 1 := congrArg Subtype.val hk
    exact ⟨k, Subtype.ext (Subtype.ext hk')⟩
  obtain ⟨PM_sy, hR_le_PMsy⟩ := hR_in_M_p.exists_le_sylow
  set P_M : Subgroup S := (PM_sy : Subgroup M).map M.subtype
  have hR_le_PM : R ≤ P_M := fun r hr => ⟨⟨r, hR_le_M hr⟩, hR_le_PMsy hr, rfl⟩
  have hPM_le_M : P_M ≤ M := Subgroup.map_subtype_le _
  have hPM_sy : IsPGroup p P_M ∧ ¬ p ∣ Nat.card M / Nat.card P_M := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩⟩
      obtain ⟨k, hk⟩ := PM_sy.2 ⟨x, hx⟩
      exact ⟨k, Subtype.ext (congrArg (fun z : PM_sy => z.1.1) hk)⟩
    · rw [Subgroup.card_map_of_injective M.subtype_injective, Sylow.card_eq_multiplicity PM_sy]
      intro hp_dvd
      have hpa1 : p ^ ((Nat.card M).factorization p + 1) ∣ Nat.card M := by
        rw [pow_succ]
        have h1 := Nat.mul_div_cancel' (Nat.ordProj_dvd (Nat.card M) p)
        conv_rhs => rw [← h1]
        exact mul_dvd_mul_left _ hp_dvd
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp (Nat.card_pos (α := M)).ne').mp hpa1
      omega
  have hR_in_L_p : IsPGroup p (R.subgroupOf L) := by
    rintro ⟨x, hx⟩; obtain ⟨k, hk⟩ := hR_p ⟨x.1, hx⟩
    have hk' : x.1 ^ p ^ k = 1 := congrArg Subtype.val hk
    exact ⟨k, Subtype.ext (Subtype.ext hk')⟩
  obtain ⟨PL_sy, hR_le_PLsy⟩ := hR_in_L_p.exists_le_sylow
  set P_L : Subgroup S := (PL_sy : Subgroup L).map L.subtype
  have hR_le_PL : R ≤ P_L := fun r hr => ⟨⟨r, hR_le_L hr⟩, hR_le_PLsy hr, rfl⟩
  have hPL_le_L : P_L ≤ L := Subgroup.map_subtype_le _
  have hPL_sy : IsPGroup p P_L ∧ ¬ p ∣ Nat.card L / Nat.card P_L := by
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩⟩
      obtain ⟨k, hk⟩ := PL_sy.2 ⟨x, hx⟩
      exact ⟨k, Subtype.ext (congrArg (fun z : PL_sy => z.1.1) hk)⟩
    · rw [Subgroup.card_map_of_injective L.subtype_injective, Sylow.card_eq_multiplicity PL_sy]
      intro hp_dvd
      have hpa1 : p ^ ((Nat.card L).factorization p + 1) ∣ Nat.card L := by
        rw [pow_succ]
        have h1 := Nat.mul_div_cancel' (Nat.ordProj_dvd (Nat.card L) p)
        conv_rhs => rw [← h1]
        exact mul_dvd_mul_left _ hp_dvd
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp (Nat.card_pos (α := L)).ne').mp hpa1
      omega
  -- Claim 1 (Master Lemma 2): N_S(P_M) ≤ M
  have hNPM_M : Subgroup.normalizer (P_M : Set S) ≤ M :=
    master_normalizer_sylow_le hSodd hSsolv hH1 hUniqueRank3 hM hp hBM hBp hBcard h_p'
      P_M hPM_le_M (hB_le_R.trans hR_le_PM) hPM_sy
  -- Claim 2: R = P_M
  have hR_eq_PM : R = P_M := by
    by_contra hne
    have hR_lt_PM : R < P_M := lt_of_le_of_ne hR_le_PM hne
    have hR_lt_norm : R < P_M ⊓ Subgroup.normalizer (R : Set S) :=
      normalizer_strict_of_pGroup_lt hp hPM_sy.1 hR_lt_PM
    have hRne : R ≠ ⊥ := fun h => hBne (le_bot_iff.mp (h ▸ hB_le_R))
    have hR_not_top : R ≠ ⊤ := fun h => hM.1 (top_unique (h ▸ hR_le_M))
    have hNR_not_top : Subgroup.normalizer (R : Set S) ≠ ⊤ := by
      intro htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R (Subgroup.normalizer_eq_top_iff.mp htop) with h | h
      · exact hRne h
      · exact hR_not_top h
    obtain ⟨L', hL', hNR_le_L'⟩ :=
      (eq_top_or_exists_le_coatom (Subgroup.normalizer (R : Set S))).resolve_left hNR_not_top
    have hL'_eq_M : L' = M := by
      by_contra hL'ne
      have hBL' : B ≤ L' := hB_le_R.trans (Subgroup.le_normalizer.trans hNR_le_L')
      have hle_fac := hLmax L' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL', hBL', hL'ne⟩)
      set T : Subgroup S := P_M ⊓ Subgroup.normalizer (R : Set S)
      have hT_le_L'M : T ≤ L' ⊓ M :=
        le_inf (inf_le_right.trans hNR_le_L') (inf_le_left.trans hPM_le_M)
      have hT_p : IsPGroup p T := hPM_sy.1.to_subgroup (T.subgroupOf P_M) |>.of_equiv
        (Subgroup.subgroupOfEquivOfLe (inf_le_left : T ≤ P_M))
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hT_p
      have hR_lt_T : Nat.card R < Nat.card T := by
        have := Fintype.ofFinite R
        have := Fintype.ofFinite T
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hR_lt_norm)
      rw [hR_card, hk] at hR_lt_T
      have hlt_k : (Nat.card (L ⊓ M : Subgroup S)).factorization p < k :=
        (Nat.pow_lt_pow_iff_right hp.one_lt).mp hR_lt_T
      have hk_le : k ≤ (Nat.card (L' ⊓ M : Subgroup S)).factorization p := by
        have hdvd : p ^ k ∣ Nat.card (L' ⊓ M : Subgroup S) :=
          hk ▸ Subgroup.card_dvd_of_le hT_le_L'M
        exact (Nat.Prime.pow_dvd_iff_le_factorization hp (Nat.card_pos).ne').mp hdvd
      omega
    have hNR_M : Subgroup.normalizer (R : Set S) ≤ M := hL'_eq_M ▸ hNR_le_L'
    -- Force R = P_L
    have hR_eq_PL : R = P_L := by
      by_contra hneL
      have hR_lt_PL : R < P_L := lt_of_le_of_ne hR_le_PL hneL
      have hR_lt_nPL : R < P_L ⊓ Subgroup.normalizer (R : Set S) :=
        normalizer_strict_of_pGroup_lt hp hPL_sy.1 hR_lt_PL
      set T : Subgroup S := P_L ⊓ Subgroup.normalizer (R : Set S)
      have hT_le_LM : T ≤ L ⊓ M :=
        le_inf (inf_le_left.trans hPL_le_L) (inf_le_right.trans hNR_M)
      have hT_p : IsPGroup p T := hPL_sy.1.to_subgroup (T.subgroupOf P_L) |>.of_equiv
        (Subgroup.subgroupOfEquivOfLe (inf_le_left : T ≤ P_L))
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hT_p
      have hR_lt_T : Nat.card R < Nat.card T := by
        have := Fintype.ofFinite R
        have := Fintype.ofFinite T
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hR_lt_nPL)
      rw [hR_card, hk] at hR_lt_T
      have hlt_k : (Nat.card (L ⊓ M : Subgroup S)).factorization p < k :=
        (Nat.pow_lt_pow_iff_right hp.one_lt).mp hR_lt_T
      have hk_le : k ≤ (Nat.card (L ⊓ M : Subgroup S)).factorization p :=
        (Nat.Prime.pow_dvd_iff_le_factorization hp (Nat.card_pos).ne').mp
          (hk ▸ Subgroup.card_dvd_of_le hT_le_LM)
      omega
    exact hLne (hFrattini L hL hBL P_L hPL_le_L (hR_eq_PL ▸ hR_le_M) hPL_sy (hR_eq_PL ▸ hNR_M))
  -- Claim 3: P_M = P_L (otherwise N_{P_L}(P_M) > P_M lies in M via Master Lemma 2!)
  have hPM_eq_PL : P_M = P_L := by
    by_contra hne
    have hPM_lt_PL : P_M < P_L := lt_of_le_of_ne (hR_eq_PM ▸ hR_le_PL) hne
    have hPM_lt_n : P_M < P_L ⊓ Subgroup.normalizer (P_M : Set S) :=
      normalizer_strict_of_pGroup_lt hp hPL_sy.1 hPM_lt_PL
    set T : Subgroup S := P_L ⊓ Subgroup.normalizer (P_M : Set S)
    have hT_le_M : T ≤ M := inf_le_right.trans hNPM_M
    have hT_p : IsPGroup p T := hPL_sy.1.to_subgroup (T.subgroupOf P_L) |>.of_equiv
      (Subgroup.subgroupOfEquivOfLe (inf_le_left : T ≤ P_L))
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hT_p
    have hPM_card : Nat.card P_M = p ^ (Nat.card M).factorization p := by
      rw [Subgroup.card_map_of_injective M.subtype_injective]
      exact Sylow.card_eq_multiplicity PM_sy
    have hPM_lt_T : Nat.card P_M < Nat.card T := by
      have := Fintype.ofFinite P_M
      have := Fintype.ofFinite T
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Set.card_lt_card (SetLike.coe_ssubset_coe.mpr hPM_lt_n)
    rw [hPM_card, hk] at hPM_lt_T
    have hlt_k : (Nat.card M).factorization p < k :=
      (Nat.pow_lt_pow_iff_right hp.one_lt).mp hPM_lt_T
    have hk_le : k ≤ (Nat.card M).factorization p :=
      (Nat.Prime.pow_dvd_iff_le_factorization hp (Nat.card_pos (α := M)).ne').mp
        (hk ▸ Subgroup.card_dvd_of_le hT_le_M)
    omega
  -- Final contradiction via Frattini on L with P_L = P_M
  exact hLne (hFrattini L hL hBL P_L hPL_le_L (hPM_eq_PL ▸ hPM_le_M) hPL_sy (hPM_eq_PL ▸ hNPM_M))

end OMA.Green5R2H3

theorem OMA.solution : OMA.R_mo_209953_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1.H3 :=
  OMA.Green5R2H3.main_theorem_H3
