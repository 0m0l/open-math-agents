import OMAReductions.R_mo_316709_R1_H2_R1
import Mathlib

/-! Proof of `OMA.R_mo_316709_R1_H2_R1.H1`: Wan-Jie Zhu's theorem (Sun's disjoint cosets
conjecture for `k = 3` and `k = 4` in finite groups).

For any two disjoint left cosets `a H` and `b K` in a finite group `G`, the product-set
formula `|H K| * gcd([G:H], [G:K]) = m * |G|` with `1 ≤ m < gcd([G:H], [G:K])` forces
`gcd ≥ 2`. When `k = 3` and all pairwise gcds equal `2`, coprime relative indices force
all six products `H_i H_j` to coincide with a single index-`2` subgroup `N`, yielding a
pigeonhole contradiction. When `k = 4`, the `k = 3` bound forces all six pairwise gcds to
equal `3`, so `[G : H_i] = 3 e_i` with `e_0, e_1, e_2, e_3` pairwise coprime. Picking three
indices `u, v, w` with odd `e_u, e_v, e_w` and pairing `(H, a)` with its conjugate family
`(L, a⁻¹)` (`L_i = a_i H_i a_i⁻¹`), every pair has `m_H = 1 ∨ m_L = 1`, yet neither family
can have two `m = 1` edges on `{u, v, w}` (by the index-`3` subgroup killer for three `m = 1`
edges and the odd-vertex coprime-product cherry killer for two `m = 1` edges and one
`m = 2` edge). -/

namespace OMA.P_mo_316709_R1_H2_R1_H1

open scoped Pointwise

private def mulSet {G : Type*} [Group G] (H K : Subgroup G) : Set G :=
  (H : Set G) * (K : Set G)

private lemma mem_mulSet {G : Type*} [Group G] {H K : Subgroup G} {x : G} :
    x ∈ mulSet H K ↔ ∃ h ∈ H, ∃ k ∈ K, h * k = x := by
  simp [mulSet, Set.mem_mul]

private lemma inv_mem_mulSet {G : Type*} [Group G] {H K : Subgroup G} {x : G} :
    x⁻¹ ∈ mulSet H K ↔ x ∈ mulSet K H := by
  simp only [mem_mulSet]
  constructor
  · rintro ⟨h, hh, k, hk, hhk⟩
    refine ⟨k⁻¹, K.inv_mem hk, h⁻¹, H.inv_mem hh, ?_⟩
    have := congrArg Inv.inv hhk
    simpa [mul_inv_rev] using this
  · rintro ⟨k, hk, h, hh, hkh⟩
    refine ⟨h⁻¹, H.inv_mem hh, k⁻¹, K.inv_mem hk, ?_⟩
    have := congrArg Inv.inv hkh
    simpa [mul_inv_rev] using this

private lemma notMem_mulSet_of_disjoint {G : Type*} [Group G] {H K : Subgroup G} {a b : G}
    (hdisj : Disjoint (a • (H : Set G)) (b • (K : Set G))) :
    a⁻¹ * b ∉ mulSet H K := by
  rw [mem_mulSet]
  rintro ⟨h, hh, k, hk, hEq⟩
  have hmem1 : a * h ∈ a • (H : Set G) := ⟨h, hh, rfl⟩
  have hmem2 : a * h ∈ b • (K : Set G) := by
    refine ⟨k⁻¹, K.inv_mem hk, ?_⟩
    change b * k⁻¹ = a * h
    have h1 : b = a * (h * k) := by rw [hEq, mul_inv_cancel_left]
    rw [h1]
    group
  exact Set.disjoint_left.mp hdisj hmem1 hmem2

private lemma card_mulSet_mul_inf {G : Type*} [Group G] [Finite G] (H K : Subgroup G) :
    Nat.card (mulSet H K) * Nat.card (H ⊓ K : Subgroup G) = Nat.card H * Nat.card K := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  simp only [Nat.card_eq_fintype_card]
  let f : ↥H × ↥K → ↥(mulSet H K) :=
    fun p => ⟨p.1.1 * p.2.1, mem_mulSet.mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
  have hfib : ∀ y : ↥(mulSet H K),
      (Finset.univ.filter fun p : ↥H × ↥K => f p = y).card =
        Fintype.card ↥(H ⊓ K : Subgroup G) := by
    intro y
    obtain ⟨h0, hh0, k0, hk0, hy⟩ := mem_mulSet.mp y.2
    rw [← Finset.card_univ]
    refine Finset.card_bij'
      (fun (p : ↥H × ↥K) (hp : p ∈ Finset.univ.filter fun p : ↥H × ↥K => f p = y) =>
        (⟨h0⁻¹ * p.1.1, by
          have hfp : p.1.1 * p.2.1 = h0 * k0 :=
            (congrArg Subtype.val (Finset.mem_filter.mp hp).2).trans hy.symm
          have hmemK : h0⁻¹ * p.1.1 = k0 * p.2.1⁻¹ := by
            have h1 := congrArg (fun z => h0⁻¹ * z * p.2.1⁻¹) hfp
            simpa [mul_assoc] using h1
          exact ⟨H.mul_mem (H.inv_mem hh0) p.1.2,
            hmemK.symm ▸ K.mul_mem hk0 (K.inv_mem p.2.2)⟩⟩ : ↥(H ⊓ K : Subgroup G)))
      (fun (t : ↥(H ⊓ K : Subgroup G)) (_ : t ∈ Finset.univ) =>
        (⟨h0 * t.1, H.mul_mem hh0 t.2.1⟩, ⟨t.1⁻¹ * k0, K.mul_mem (K.inv_mem t.2.2) hk0⟩))
      (fun _ _ => Finset.mem_univ _)
      (fun t _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (by
        change h0 * t.1 * (t.1⁻¹ * k0) = y.1
        rw [mul_assoc, ← mul_assoc t.1, mul_inv_cancel, one_mul, hy])⟩)
      (fun p hp => by
        have hfp : p.1.1 * p.2.1 = h0 * k0 :=
          (congrArg Subtype.val (Finset.mem_filter.mp hp).2).trans hy.symm
        apply Prod.ext
        · exact Subtype.ext (by simp)
        · apply Subtype.ext
          change (h0⁻¹ * p.1.1)⁻¹ * k0 = p.2.1
          have h1 := congrArg (fun z => p.1.1⁻¹ * z) hfp
          simp only [inv_mul_cancel_left] at h1
          rw [mul_inv_rev, inv_inv, mul_assoc, ← h1])
      (fun t _ => Subtype.ext (by simp))
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (↥H × ↥K))) (t := (Finset.univ : Finset ↥(mulSet H K)))
    (f := f) (fun _ _ => Finset.mem_univ _)
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod] at hsum
  exact hsum.symm

/-- Exact product-set cardinality and relative-index formula via `m := [G : H ⊓ K] / lcm([G:H], [G:K])`. -/
private lemma mulSet_card_and_relIndex {G : Type*} [Group G] [Finite G] (H K : Subgroup G) :
    ∃ m : ℕ, 1 ≤ m ∧
      Nat.card (mulSet H K) * Nat.gcd H.index K.index = m * Nat.card G ∧
      (H ⊓ K).relIndex H * Nat.gcd H.index K.index = m * K.index := by
  have hposG : 0 < Nat.card G := Nat.card_pos
  have hposH : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hposK : 0 < K.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hposHK : 0 < (H ⊓ K).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hposInf : 0 < Nat.card (H ⊓ K : Subgroup G) := Nat.card_pos
  have hdvdH : H.index ∣ (H ⊓ K).index := Subgroup.index_dvd_of_le inf_le_left
  have hdvdK : K.index ∣ (H ⊓ K).index := Subgroup.index_dvd_of_le inf_le_right
  have hdvdL : Nat.lcm H.index K.index ∣ (H ⊓ K).index := Nat.lcm_dvd hdvdH hdvdK
  rcases hdvdL with ⟨m, hm⟩
  have hposL : 0 < Nat.lcm H.index K.index := Nat.lcm_pos hposH hposK
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hm
    omega
  have hgl : Nat.gcd H.index K.index * Nat.lcm H.index K.index = H.index * K.index :=
    Nat.gcd_mul_lcm H.index K.index
  have hcard : Nat.card (mulSet H K) * Nat.gcd H.index K.index = m * Nat.card G := by
    have hbig : (Nat.card (mulSet H K) * Nat.gcd H.index K.index) *
          (Nat.card (H ⊓ K : Subgroup G) * Nat.lcm H.index K.index) =
        (m * Nat.card G) * (Nat.card (H ⊓ K : Subgroup G) * Nat.lcm H.index K.index) := by
      calc (Nat.card (mulSet H K) * Nat.gcd H.index K.index) *
            (Nat.card (H ⊓ K : Subgroup G) * Nat.lcm H.index K.index)
          = (Nat.card (mulSet H K) * Nat.card (H ⊓ K : Subgroup G)) *
              (Nat.gcd H.index K.index * Nat.lcm H.index K.index) := by ring
        _ = (Nat.card H * Nat.card K) * (H.index * K.index) := by
            rw [card_mulSet_mul_inf, hgl]
        _ = (H.index * Nat.card H) * (K.index * Nat.card K) := by ring
        _ = Nat.card G * Nat.card G := by
            rw [H.index_mul_card, K.index_mul_card]
        _ = ((H ⊓ K).index * Nat.card (H ⊓ K : Subgroup G)) * Nat.card G := by
            rw [(H ⊓ K).index_mul_card]
        _ = ((Nat.lcm H.index K.index * m) * Nat.card (H ⊓ K : Subgroup G)) * Nat.card G := by
            rw [hm]
        _ = (m * Nat.card G) * (Nat.card (H ⊓ K : Subgroup G) * Nat.lcm H.index K.index) := by ring
    exact Nat.mul_right_cancel (Nat.mul_pos hposInf hposL) hbig
  have hrel : (H ⊓ K).relIndex H * Nat.gcd H.index K.index = m * K.index := by
    have hmul : (H ⊓ K).relIndex H * H.index = (H ⊓ K).index :=
      Subgroup.relIndex_mul_index inf_le_left
    have hbig : ((H ⊓ K).relIndex H * Nat.gcd H.index K.index) * H.index =
        (m * K.index) * H.index := by
      calc ((H ⊓ K).relIndex H * Nat.gcd H.index K.index) * H.index
          = ((H ⊓ K).relIndex H * H.index) * Nat.gcd H.index K.index := by ring
        _ = (Nat.lcm H.index K.index * m) * Nat.gcd H.index K.index := by rw [hmul, hm]
        _ = m * (Nat.gcd H.index K.index * Nat.lcm H.index K.index) := by ring
        _ = m * (H.index * K.index) := by rw [hgl]
        _ = (m * K.index) * H.index := by ring
    exact Nat.mul_right_cancel hposH hbig
  exact ⟨m, hm_pos, hcard, hrel⟩

private lemma mulSet_eq_univ_of_coprime {G : Type*} [Group G] [Finite G] (H K : Subgroup G)
    (hcop : Nat.Coprime H.index K.index) : mulSet H K = Set.univ := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  obtain ⟨m, hm, hcard, _⟩ := mulSet_card_and_relIndex H K
  rw [hcop.gcd_eq_one, mul_one] at hcard
  have hle : Nat.card (mulSet H K) ≤ Nat.card G := by
    simpa [Nat.card_eq_fintype_card] using Fintype.card_subtype_le (fun x : G => x ∈ mulSet H K)
  have hposG : 0 < Nat.card G := Nat.card_pos
  have heq : Nat.card (mulSet H K) = Nat.card G := by nlinarith
  have hfin : (mulSet H K).toFinset.card = (Finset.univ : Finset G).card := by
    simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using heq
  have hset : (mulSet H K).toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ hfin
  ext x
  simp only [Set.mem_univ, iff_true]
  exact Set.mem_toFinset.mp (hset.symm ▸ Finset.mem_univ x)

private lemma two_le_gcd_of_disjoint {G : Type*} [Group G] [Finite G] {H K : Subgroup G} {a b : G}
    (hdisj : Disjoint (a • (H : Set G)) (b • (K : Set G))) :
    2 ≤ Nat.gcd H.index K.index := by
  by_contra hlt
  have hpos : 0 < Nat.gcd H.index K.index :=
    Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
  have h1 : Nat.gcd H.index K.index = 1 := by omega
  have huniv := mulSet_eq_univ_of_coprime H K h1
  exact notMem_mulSet_of_disjoint hdisj (huniv.symm ▸ Set.mem_univ _)

private lemma card_mulSet_lt_card {G : Type*} [Group G] [Finite G] {H K : Subgroup G} {a b : G}
    (hdisj : Disjoint (a • (H : Set G)) (b • (K : Set G))) :
    Nat.card (mulSet H K) < Nat.card G := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  have hnot := notMem_mulSet_of_disjoint hdisj
  have hss : (mulSet H K).toFinset ⊂ Finset.univ := by
    rw [Finset.ssubset_univ_iff]
    intro heq
    have hmem : a⁻¹ * b ∈ (mulSet H K).toFinset := heq.symm ▸ Finset.mem_univ _
    exact hnot (Set.mem_toFinset.mp hmem)
  have hlt := Finset.card_lt_card hss
  simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using hlt

private lemma subgroup_eq_mul_of_coprime_relIndex {G : Type*} [Group G] [Finite G]
    {H A B : Subgroup G} (hA : A ≤ H) (hB : B ≤ H)
    (hcop : Nat.Coprime (A.relIndex H) (B.relIndex H)) :
    ∀ h ∈ H, ∃ x ∈ A, ∃ y ∈ B, x * y = h := by
  intro h hh
  have huniv : mulSet (A.subgroupOf H) (B.subgroupOf H) = Set.univ :=
    mulSet_eq_univ_of_coprime (A.subgroupOf H) (B.subgroupOf H) hcop
  have hmem : (⟨h, hh⟩ : ↥H) ∈ mulSet (A.subgroupOf H) (B.subgroupOf H) :=
    huniv.symm ▸ Set.mem_univ _
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_mulSet.mp hmem
  exact ⟨x.1, hx, y.1, hy, congrArg Subtype.val hxy⟩

private lemma mulSet_subset_of_coprime_relIndex {G : Type*} [Group G] [Finite G]
    {H K1 K2 : Subgroup G}
    (hcop : Nat.Coprime ((H ⊓ K2).relIndex H) ((H ⊓ K1).relIndex H)) :
    mulSet H K1 ⊆ mulSet K2 K1 := by
  intro x hx
  obtain ⟨h, hh, k1, hk1, rfl⟩ := mem_mulSet.mp hx
  obtain ⟨b, hb, a, ha, hba⟩ :=
    subgroup_eq_mul_of_coprime_relIndex inf_le_left inf_le_left hcop h hh
  refine mem_mulSet.mpr ⟨b, hb.2, a * k1, K1.mul_mem ha.2 hk1, ?_⟩
  rw [← mul_assoc, hba]

private lemma eq_of_subset_of_card_eq {G : Type*} [Finite G] {S T : Set G}
    (hsub : S ⊆ T) (hcard : Nat.card S = Nat.card T) : S = T := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  have hfin_sub : S.toFinset ⊆ T.toFinset := Set.toFinset_subset_toFinset.mpr hsub
  have hfin_card : S.toFinset.card = T.toFinset.card := by
    simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using hcard
  have hfin_eq : S.toFinset = T.toFinset := Finset.eq_of_subset_of_card_le hfin_sub hfin_card.ge
  ext x
  simpa using Finset.ext_iff.mp hfin_eq x

/-- If three subgroups have indices `g * e_i` with `e_0, e_1, e_2` pairwise coprime and all
three products `H_i H_j` have size `|G| / g`, then all six products coincide with a single
subgroup `N` of index `g` containing `H_0, H_1, H_2`. -/
private lemma exists_subgroup_of_triple_m1 {G : Type*} [Group G] [Finite G]
    (g : ℕ) (hg : 0 < g) (H0 H1 H2 : Subgroup G) (e0 e1 e2 : ℕ)
    (hi0 : H0.index = g * e0) (hi1 : H1.index = g * e1) (hi2 : H2.index = g * e2)
    (h01 : Nat.Coprime e0 e1) (h02 : Nat.Coprime e0 e2) (h12 : Nat.Coprime e1 e2)
    (hm01 : Nat.card (mulSet H0 H1) * g = Nat.card G)
    (hm02 : Nat.card (mulSet H0 H2) * g = Nat.card G)
    (hm12 : Nat.card (mulSet H1 H2) * g = Nat.card G) :
    ∃ N : Subgroup G, N.index = g ∧ H0 ≤ N ∧ H1 ≤ N ∧ H2 ≤ N ∧
      (N : Set G) = mulSet H0 H1 ∧ (N : Set G) = mulSet H0 H2 ∧ (N : Set G) = mulSet H1 H2 := by
  have hposG : 0 < Nat.card G := Nat.card_pos
  have hrel : ∀ (A B : Subgroup G) (ea eb : ℕ),
      A.index = g * ea → B.index = g * eb → Nat.Coprime ea eb →
      Nat.card (mulSet A B) * g = Nat.card G → (A ⊓ B).relIndex A = eb := by
    intro A B ea eb hA hB hcop hAB
    have hgcd : Nat.gcd A.index B.index = g := by
      rw [hA, hB, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
    obtain ⟨m, _, hcard, hrel'⟩ := mulSet_card_and_relIndex A B
    rw [hgcd] at hcard hrel'
    have hm1 : m = 1 := by
      have : m * Nat.card G = 1 * Nat.card G := by linarith
      exact Nat.mul_right_cancel hposG this
    rw [hm1, one_mul, hB] at hrel'
    exact Nat.mul_right_cancel hg (by linarith)
  have hcard_swap : ∀ A B : Subgroup G, Nat.card (mulSet A B) = Nat.card (mulSet B A) := by
    intro A B
    exact Nat.card_congr
      { toFun := fun x => ⟨x.1⁻¹, inv_mem_mulSet.mp (by simpa using x.2)⟩
        invFun := fun x => ⟨x.1⁻¹, inv_mem_mulSet.mp (by simpa using x.2)⟩
        left_inv := fun x => Subtype.ext (inv_inv x.1)
        right_inv := fun x => Subtype.ext (inv_inv x.1) }
  have hm10 : Nat.card (mulSet H1 H0) * g = Nat.card G := by rw [hcard_swap]; exact hm01
  have hm20 : Nat.card (mulSet H2 H0) * g = Nat.card G := by rw [hcard_swap]; exact hm02
  have hm21 : Nat.card (mulSet H2 H1) * g = Nat.card G := by rw [hcard_swap]; exact hm12
  have hr01 : (H0 ⊓ H1).relIndex H0 = e1 := hrel H0 H1 e0 e1 hi0 hi1 h01 hm01
  have hr02 : (H0 ⊓ H2).relIndex H0 = e2 := hrel H0 H2 e0 e2 hi0 hi2 h02 hm02
  have hr10 : (H1 ⊓ H0).relIndex H1 = e0 := hrel H1 H0 e1 e0 hi1 hi0 h01.symm hm10
  have hr12 : (H1 ⊓ H2).relIndex H1 = e2 := hrel H1 H2 e1 e2 hi1 hi2 h12 hm12
  have hr20 : (H2 ⊓ H0).relIndex H2 = e0 := hrel H2 H0 e2 e0 hi2 hi0 h02.symm hm20
  have hr21 : (H2 ⊓ H1).relIndex H2 = e1 := hrel H2 H1 e2 e1 hi2 hi1 h12.symm hm21
  have hsub01 : mulSet H0 H1 ⊆ mulSet H2 H1 :=
    mulSet_subset_of_coprime_relIndex (by rw [hr02, hr01]; exact h12.symm)
  have heq_01_21 : mulSet H0 H1 = mulSet H2 H1 :=
    eq_of_subset_of_card_eq hsub01 (Nat.mul_right_cancel hg (hm01.trans hm21.symm))
  have hsub12 : mulSet H1 H2 ⊆ mulSet H0 H2 :=
    mulSet_subset_of_coprime_relIndex (by rw [hr10, hr12]; exact h02)
  have heq_12_02 : mulSet H1 H2 = mulSet H0 H2 :=
    eq_of_subset_of_card_eq hsub12 (Nat.mul_right_cancel hg (hm12.trans hm02.symm))
  have hsub20 : mulSet H2 H0 ⊆ mulSet H1 H0 :=
    mulSet_subset_of_coprime_relIndex (by rw [hr21, hr20]; exact h01.symm)
  have heq_20_10 : mulSet H2 H0 = mulSet H1 H0 :=
    eq_of_subset_of_card_eq hsub20 (Nat.mul_right_cancel hg (hm20.trans hm10.symm))
  have hinv_eq : ∀ {A B C D : Subgroup G}, mulSet A B = mulSet C D → mulSet B A = mulSet D C := by
    intro A B C D h
    ext x
    rw [← inv_mem_mulSet (H := A) (K := B), ← inv_mem_mulSet (H := C) (K := D), h]
  have heq_10_12 : mulSet H1 H0 = mulSet H1 H2 := hinv_eq heq_01_21
  have heq_21_20 : mulSet H2 H1 = mulSet H2 H0 := hinv_eq heq_12_02
  have heq_01_10 : mulSet H0 H1 = mulSet H1 H0 :=
    heq_01_21.trans (heq_21_20.trans heq_20_10)
  have heq_01_12 : mulSet H0 H1 = mulSet H1 H2 := heq_01_10.trans heq_10_12
  have heq_01_02 : mulSet H0 H1 = mulSet H0 H2 := heq_01_12.trans heq_12_02
  let N : Subgroup G :=
    { carrier := mulSet H0 H1
      one_mem' := mem_mulSet.mpr ⟨1, H0.one_mem, 1, H1.one_mem, one_mul 1⟩
      mul_mem' := by
        intro x y hx hy
        obtain ⟨a0, ha0, a1, ha1, rfl⟩ := mem_mulSet.mp hx
        obtain ⟨b0, hb0, b1, hb1, rfl⟩ := mem_mulSet.mp hy
        have hmid : a1 * b0 ∈ mulSet H0 H1 := by
          rw [heq_01_10]
          exact mem_mulSet.mpr ⟨a1, ha1, b0, hb0, rfl⟩
        obtain ⟨c0, hc0, c1, hc1, hc⟩ := mem_mulSet.mp hmid
        refine mem_mulSet.mpr ⟨a0 * c0, H0.mul_mem ha0 hc0, c1 * b1, H1.mul_mem hc1 hb1, ?_⟩
        calc a0 * c0 * (c1 * b1) = a0 * (c0 * c1) * b1 := by group
          _ = a0 * (a1 * b0) * b1 := by rw [hc]
          _ = a0 * a1 * (b0 * b1) := by group
      inv_mem' := by
        intro x hx
        rw [inv_mem_mulSet]
        rwa [← heq_01_10] }
  have hN_idx : N.index = g := by
    have h1 : N.index * Nat.card N = g * Nat.card N := by
      rw [N.index_mul_card, mul_comm g]
      exact hm01.symm
    exact Nat.mul_right_cancel Nat.card_pos h1
  have hH0 : H0 ≤ N := fun h hh => mem_mulSet.mpr ⟨h, hh, 1, H1.one_mem, mul_one h⟩
  have hH1 : H1 ≤ N := fun h hh => mem_mulSet.mpr ⟨1, H0.one_mem, h, hh, one_mul h⟩
  have hH2 : H2 ≤ N := fun h hh => by
    change h ∈ mulSet H0 H1
    rw [heq_01_21]
    exact mem_mulSet.mpr ⟨h, hh, 1, H1.one_mem, mul_one h⟩
  exact ⟨N, hN_idx, hH0, hH1, hH2, rfl, heq_01_02, heq_01_12⟩

/-- Sun's conjecture for `k = 3` in finite groups. -/
private lemma case_k3 {G : Type*} [Group G] [Finite G]
    (H : Fin 3 → Subgroup G) (a : Fin 3 → G)
    (hdisj : Pairwise fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) :
    ∃ i j : Fin 3, i < j ∧ 3 ≤ Nat.gcd (H i).index (H j).index := by
  by_contra hno
  push Not at hno
  have hgcd2 : ∀ i j : Fin 3, i ≠ j → Nat.gcd (H i).index (H j).index = 2 := by
    intro i j hij
    have hge := two_le_gcd_of_disjoint (hdisj hij)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := hno i j hlt; omega
    · have := hno j i hgt; rw [Nat.gcd_comm] at this; omega
  have hdvd2 : ∀ i : Fin 3, 2 ∣ (H i).index := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, i ≠ j := by
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    rw [← hgcd2 i j hj]
    exact Nat.gcd_dvd_left _ _
  let e : Fin 3 → ℕ := fun i => (H i).index / 2
  have he_eq : ∀ i : Fin 3, (H i).index = 2 * e i := fun i =>
    (Nat.mul_div_cancel' (hdvd2 i)).symm
  have he_cop : ∀ i j : Fin 3, i ≠ j → Nat.Coprime (e i) (e j) := by
    intro i j hij
    have h := hgcd2 i j hij
    rw [he_eq i, he_eq j, Nat.gcd_mul_left] at h
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) (by omega)
  have hm1 : ∀ i j : Fin 3, i ≠ j → Nat.card (mulSet (H i) (H j)) * 2 = Nat.card G := by
    intro i j hij
    obtain ⟨m, hm, hcard, _⟩ := mulSet_card_and_relIndex (H i) (H j)
    rw [hgcd2 i j hij] at hcard
    have hlt := card_mulSet_lt_card (hdisj hij)
    have hm1' : m = 1 := by nlinarith
    rw [hm1', one_mul] at hcard
    exact hcard
  obtain ⟨N, hN_idx, _, _, _, hN01, hN02, hN12⟩ :=
    exists_subgroup_of_triple_m1 2 (by norm_num) (H 0) (H 1) (H 2) (e 0) (e 1) (e 2)
      (he_eq 0) (he_eq 1) (he_eq 2)
      (he_cop 0 1 (by decide)) (he_cop 0 2 (by decide)) (he_cop 1 2 (by decide))
      (hm1 0 1 (by decide)) (hm1 0 2 (by decide)) (hm1 1 2 (by decide))
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  have hcardQ : Fintype.card (G ⧸ N) < Fintype.card (Fin 3) := by
    rw [← Nat.card_eq_fintype_card, Fintype.card_fin]
    change N.index < 3
    omega
  obtain ⟨i, j, hij, hq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin 3 => (a i : G ⧸ N)) hcardQ
  have hmemN : (a i)⁻¹ * a j ∈ N := QuotientGroup.eq.mp hq
  have hmem_mul : (a i)⁻¹ * a j ∈ mulSet (H i) (H j) := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hN01 ▸ hmemN
    · exact hN02 ▸ hmemN
    · rw [← inv_mem_mulSet]; exact hN01 ▸ (N.inv_mem hmemN)
    · exact absurd rfl hij
    · exact hN12 ▸ hmemN
    · rw [← inv_mem_mulSet]; exact hN02 ▸ (N.inv_mem hmemN)
    · rw [← inv_mem_mulSet]; exact hN12 ▸ (N.inv_mem hmemN)
    · exact absurd rfl hij
  exact notMem_mulSet_of_disjoint (hdisj hij) hmem_mul

/-- Index-3 `m = 1` triangle killer for 4 pairwise disjoint cosets. -/
private lemma no_triple_m1_k4 {G : Type*} [Group G] [Finite G]
    (H : Fin 4 → Subgroup G) (a : Fin 4 → G)
    (hdisj : Pairwise fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G)))
    (e : Fin 4 → ℕ) (he_eq : ∀ i, (H i).index = 3 * e i)
    (he_cop : ∀ i j, i ≠ j → Nat.Coprime (e i) (e j))
    (u v w r : Fin 4) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hur : u ≠ r) (hvr : v ≠ r) (hwr : w ≠ r)
    (hmuv : Nat.card (mulSet (H u) (H v)) * 3 = Nat.card G)
    (hmuw : Nat.card (mulSet (H u) (H w)) * 3 = Nat.card G)
    (hmvw : Nat.card (mulSet (H v) (H w)) * 3 = Nat.card G) : False := by
  obtain ⟨N, hN_idx, hHu, hHv, hHw, hNuv, hNuw, hNvw⟩ :=
    exists_subgroup_of_triple_m1 3 (by norm_num) (H u) (H v) (H w) (e u) (e v) (e w)
      (he_eq u) (he_eq v) (he_eq w) (he_cop u v huv) (he_cop u w huw) (he_cop v w hvw)
      hmuv hmuw hmvw
  classical
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype (G ⧸ N) := Fintype.ofFinite (G ⧸ N)
  let idx3 : Fin 3 → Fin 4
    | 0 => u
    | 1 => v
    | 2 => w
  have hidx3_inj : Function.Injective idx3 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [idx3] at hij ⊢
    · exact absurd hij huv
    · exact absurd hij huw
    · exact absurd hij.symm huv
    · exact absurd hij hvw
    · exact absurd hij.symm huw
    · exact absurd hij.symm hvw
  let qmap : Fin 3 → G ⧸ N := fun i => (a (idx3 i) : G ⧸ N)
  have hqmap_inj : Function.Injective qmap := by
    intro i j hij
    by_contra hne
    have hmemN : (a (idx3 i))⁻¹ * a (idx3 j) ∈ N := QuotientGroup.eq.mp hij
    have hmem_mul : (a (idx3 i))⁻¹ * a (idx3 j) ∈ mulSet (H (idx3 i)) (H (idx3 j)) := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hne
      · exact hNuv ▸ hmemN
      · exact hNuw ▸ hmemN
      · rw [← inv_mem_mulSet]; exact hNuv ▸ (N.inv_mem hmemN)
      · exact absurd rfl hne
      · exact hNvw ▸ hmemN
      · rw [← inv_mem_mulSet]; exact hNuw ▸ (N.inv_mem hmemN)
      · rw [← inv_mem_mulSet]; exact hNvw ▸ (N.inv_mem hmemN)
      · exact absurd rfl hne
    exact notMem_mulSet_of_disjoint (hdisj (hidx3_inj.ne hne)) hmem_mul
  have hqmap_bij : Function.Bijective qmap := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hqmap_inj, ?_⟩
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    exact hN_idx.symm
  -- Compute c := (H r ⊓ N).relIndex (H r) ∈ {1, 2, 3}
  let c : ℕ := (H r ⊓ N).relIndex (H r)
  have hc_pos : 1 ≤ c := by
    have h0 : (H r ⊓ N).relIndex (H r) ≠ 0 := by
      have hmul := Subgroup.relIndex_mul_index (H := H r ⊓ N) (K := H r) inf_le_left
      have hpos : 0 < (H r ⊓ N).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      intro h0'; rw [h0', zero_mul] at hmul; omega
    omega
  have hc_le3 : c ≤ 3 := by
    have h1 : Nat.card (mulSet (H r) N) * Nat.card (H r ⊓ N : Subgroup G) =
        Nat.card (H r) * Nat.card N := card_mulSet_mul_inf (H r) N
    have h2 : c * Nat.card (H r ⊓ N : Subgroup G) = Nat.card (H r) := by
      have hsub := ((H r ⊓ N).subgroupOf (H r)).index_mul_card
      have hcard_eq : Nat.card ((H r ⊓ N).subgroupOf (H r)) = Nat.card (H r ⊓ N : Subgroup G) :=
        Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [← hcard_eq]
      exact hsub
    have h3 : Nat.card (mulSet (H r) N) = c * Nat.card N := by
      have hmul : Nat.card (mulSet (H r) N) * Nat.card (H r ⊓ N : Subgroup G) =
          (c * Nat.card N) * Nat.card (H r ⊓ N : Subgroup G) := by
        rw [h1, ← h2]; ring
      exact Nat.mul_right_cancel Nat.card_pos hmul
    have hleG : Nat.card (mulSet (H r) N) ≤ Nat.card G := by
      simpa [Nat.card_eq_fintype_card] using Fintype.card_subtype_le (fun x : G => x ∈ mulSet (H r) N)
    have hG3 : Nat.card G = 3 * Nat.card N := by
      rw [← N.index_mul_card, hN_idx]
    have hposN : 0 < Nat.card N := Nat.card_pos
    nlinarith
  -- Compute (H r ⊓ N).relIndex N = c * e r
  have hrel_rN : (H r ⊓ N).relIndex N = c * e r := by
    have h1 : (H r ⊓ N).relIndex N * N.index = (H r ⊓ N).index :=
      Subgroup.relIndex_mul_index inf_le_right
    have h2 : c * (H r).index = (H r ⊓ N).index :=
      Subgroup.relIndex_mul_index inf_le_left
    rw [hN_idx] at h1
    rw [he_eq r] at h2
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) (by linarith)
  -- Relative index of H (idx3 i) in N is e (idx3 i)
  have hsubN : ∀ i : Fin 3, H (idx3 i) ≤ N := fun i => by
    fin_cases i
    · exact hHu
    · exact hHv
    · exact hHw
  have hrel_iN : ∀ i : Fin 3, (H (idx3 i)).relIndex N = e (idx3 i) := by
    intro i
    have h1 : (H (idx3 i)).relIndex N * N.index = (H (idx3 i)).index :=
      Subgroup.relIndex_mul_index (hsubN i)
    rw [hN_idx, he_eq (idx3 i)] at h1
    omega
  -- Map from H r ⧸ ((H r ⊓ N).subgroupOf (H r)) into G ⧸ N via h ↦ (a r * h : G ⧸ N)
  let Qr := ↥(H r) ⧸ ((H r ⊓ N).subgroupOf (H r))
  letI : Fintype Qr := Fintype.ofFinite Qr
  let φ : Qr → G ⧸ N := Quotient.lift (fun h : ↥(H r) => (a r * h.1 : G ⧸ N)) (by
    intro h1 h2 hrel
    have hmem : h1⁻¹ * h2 ∈ (H r ⊓ N).subgroupOf (H r) := QuotientGroup.leftRel_apply.mp hrel
    exact QuotientGroup.eq.mpr (by
      have hN : (h1.1)⁻¹ * h2.1 ∈ N := hmem.2
      simpa [mul_assoc] using hN))
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    refine Quotient.inductionOn₂ x y (fun h1 h2 h => ?_) hxy
    have hN : (a r * h1.1)⁻¹ * (a r * h2.1) ∈ N := QuotientGroup.eq.mp h
    have hN' : h1.1⁻¹ * h2.1 ∈ N := by simpa [mul_assoc] using hN
    exact QuotientGroup.eq.mpr ⟨(H r).mul_mem ((H r).inv_mem h1.2) h2.2, hN'⟩
  -- Pull back image of φ along qmap to get T ⊆ Fin 3 of size c
  let eQ : Fin 3 ≃ G ⧸ N := Equiv.ofBijective qmap hqmap_bij
  let T : Finset (Fin 3) := Finset.univ.image (fun x : Qr => eQ.symm (φ x))
  have hT_card : T.card = c := by
    change (Finset.univ.image (eQ.symm ∘ φ)).card = c
    rw [Finset.card_image_of_injective _ (eQ.symm.injective.comp hφ_inj), Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    rfl
  -- Find i ∈ T such that Nat.Coprime (e (idx3 i)) (c * e r)
  have hex_i : ∃ i ∈ T, Nat.Coprime (e (idx3 i)) (c * e r) := by
    have hcop_r : ∀ i : Fin 3, Nat.Coprime (e (idx3 i)) (e r) := fun i => by
      apply he_cop
      fin_cases i
      · exact hur
      · exact hvr
      · exact hwr
    have hci : c = 1 ∨ c = 2 ∨ c = 3 := by omega
    rcases hci with hc1 | hc2 | hc3
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      exact ⟨i, hi, by rw [hc1, one_mul]; exact hcop_r i⟩
    · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
      have hcop_ij : Nat.Coprime (e (idx3 i)) (e (idx3 j)) := he_cop _ _ (hidx3_inj.ne hij)
      have hnotboth : ¬ (2 ∣ e (idx3 i) ∧ 2 ∣ e (idx3 j)) := fun ⟨d1, d2⟩ => by
        have hd := Nat.dvd_gcd d1 d2
        rw [hcop_ij.gcd_eq_one] at hd
        omega
      by_cases d1 : 2 ∣ e (idx3 i)
      · have d2 : ¬ 2 ∣ e (idx3 j) := fun h => hnotboth ⟨d1, h⟩
        have hcop2 : Nat.Coprime (e (idx3 j)) 2 :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr d2).symm
        exact ⟨j, hj, by rw [hc2]; exact hcop2.mul_right (hcop_r j)⟩
      · have hcop2 : Nat.Coprime (e (idx3 i)) 2 :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr d1).symm
        exact ⟨i, hi, by rw [hc2]; exact hcop2.mul_right (hcop_r i)⟩
    · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
      have hcop_ij : Nat.Coprime (e (idx3 i)) (e (idx3 j)) := he_cop _ _ (hidx3_inj.ne hij)
      have hnotboth : ¬ (3 ∣ e (idx3 i) ∧ 3 ∣ e (idx3 j)) := fun ⟨d1, d2⟩ => by
        have hd := Nat.dvd_gcd d1 d2
        rw [hcop_ij.gcd_eq_one] at hd
        omega
      by_cases d1 : 3 ∣ e (idx3 i)
      · have d2 : ¬ 3 ∣ e (idx3 j) := fun h => hnotboth ⟨d1, h⟩
        have hcop3 : Nat.Coprime (e (idx3 j)) 3 :=
          (Nat.prime_three.coprime_iff_not_dvd.mpr d2).symm
        exact ⟨j, hj, by rw [hc3]; exact hcop3.mul_right (hcop_r j)⟩
      · have hcop3 : Nat.Coprime (e (idx3 i)) 3 :=
          (Nat.prime_three.coprime_iff_not_dvd.mpr d1).symm
        exact ⟨i, hi, by rw [hc3]; exact hcop3.mul_right (hcop_r i)⟩
  obtain ⟨i, hiT, hcop_ir⟩ := hex_i
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hiT
  have hφx : φ x = qmap i := by
    have := congrArg eQ hx
    simpa [eQ] using this
  obtain ⟨h, rfl⟩ := Quotient.exists_rep x
  have hmemN : (a (idx3 i))⁻¹ * (a r * h.1) ∈ N := QuotientGroup.eq.mp hφx.symm
  have hcop_sub : Nat.Coprime ((H (idx3 i)).relIndex N) ((H r ⊓ N).relIndex N) := by
    rw [hrel_iN i, hrel_rN]; exact hcop_ir
  obtain ⟨x1, hx1, y1, hy1, hxy⟩ :=
    subgroup_eq_mul_of_coprime_relIndex (hsubN i) inf_le_right hcop_sub _ hmemN
  have hmem1 : a (idx3 i) * x1 ∈ a (idx3 i) • (H (idx3 i) : Set G) := ⟨x1, hx1, rfl⟩
  have hmem2 : a (idx3 i) * x1 ∈ a r • (H r : Set G) := by
    refine ⟨h.1 * y1⁻¹, (H r).mul_mem h.2 ((H r).inv_mem hy1.1), ?_⟩
    have h1 := congrArg (fun z => a (idx3 i) * z * y1⁻¹) hxy
    simpa [mul_assoc] using h1.symm
  have hne_ir : idx3 i ≠ r := by
    fin_cases i
    · exact hur
    · exact hvr
    · exact hwr
  exact Set.disjoint_left.mp (hdisj hne_ir) hmem1 hmem2

/-- Odd-vertex cherry killer: if `z` has odd `e_z`, `m(x, z) = 1`, `m(y, z) = 1`,
then `m(x, y)` cannot equal `2`. -/
private lemma no_cherry_odd {G : Type*} [Group G] [Finite G]
    (Hx Hy Hz : Subgroup G) (ex ey ez : ℕ)
    (hix : Hx.index = 3 * ex) (hiy : Hy.index = 3 * ey) (hiz : Hz.index = 3 * ez)
    (hxy : Nat.Coprime ex ey) (hxz : Nat.Coprime ex ez) (hyz : Nat.Coprime ey ez)
    (hodd : ¬ 2 ∣ ez)
    (hmxz : Nat.card (mulSet Hx Hz) * 3 = Nat.card G)
    (hmyz : Nat.card (mulSet Hz Hy) * 3 = Nat.card G)
    (hmxy : Nat.card (mulSet Hx Hy) * 3 = 2 * Nat.card G) : False := by
  have hposG : 0 < Nat.card G := Nat.card_pos
  have hrel_xz : (Hx ⊓ Hz).relIndex Hx = ez := by
    have hgcd : Nat.gcd Hx.index Hz.index = 3 := by
      rw [hix, hiz, Nat.gcd_mul_left, hxz.gcd_eq_one, mul_one]
    obtain ⟨m, _, hcard, hrel⟩ := mulSet_card_and_relIndex Hx Hz
    rw [hgcd] at hcard hrel
    have hm1 : m = 1 := Nat.mul_right_cancel hposG (by linarith)
    rw [hm1, one_mul, hiz] at hrel
    omega
  have hrel_xy : (Hx ⊓ Hy).relIndex Hx = 2 * ey := by
    have hgcd : Nat.gcd Hx.index Hy.index = 3 := by
      rw [hix, hiy, Nat.gcd_mul_left, hxy.gcd_eq_one, mul_one]
    obtain ⟨m, _, hcard, hrel⟩ := mulSet_card_and_relIndex Hx Hy
    rw [hgcd] at hcard hrel
    have hm2 : m = 2 := Nat.mul_right_cancel hposG (by linarith)
    rw [hm2, hiy] at hrel
    omega
  have hcop : Nat.Coprime ((Hx ⊓ Hz).relIndex Hx) ((Hx ⊓ Hy).relIndex Hx) := by
    rw [hrel_xz, hrel_xy]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm.mul_right hyz.symm
  have hsub : mulSet Hx Hy ⊆ mulSet Hz Hy := mulSet_subset_of_coprime_relIndex hcop
  classical
  letI : Fintype G := Fintype.ofFinite G
  have hle : Nat.card (mulSet Hx Hy) ≤ Nat.card (mulSet Hz Hy) := by
    have h := Finset.card_le_card (Set.toFinset_subset_toFinset.mpr hsub)
    simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using h
  nlinarith

/-- On an odd triple `(u, v, w)` inside 4 pairwise disjoint cosets with `gcd = 3`,
at most ONE of the three pairs `(u, v), (u, w), (v, w)` can have `m = 1`. -/
private lemma at_most_one_m1_on_odd_triple {G : Type*} [Group G] [Finite G]
    (H : Fin 4 → Subgroup G) (a : Fin 4 → G)
    (hdisj : Pairwise fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G)))
    (e : Fin 4 → ℕ) (he_eq : ∀ i, (H i).index = 3 * e i)
    (he_cop : ∀ i j, i ≠ j → Nat.Coprime (e i) (e j))
    (u v w r : Fin 4) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hur : u ≠ r) (hvr : v ≠ r) (hwr : w ≠ r)
    (hou : ¬ 2 ∣ e u) (hov : ¬ 2 ∣ e v) (how : ¬ 2 ∣ e w) :
    let m1 (x y : Fin 4) : Prop := Nat.card (mulSet (H x) (H y)) * 3 = Nat.card G
    ¬ (m1 u v ∧ m1 u w) ∧ ¬ (m1 u v ∧ m1 v w) ∧ ¬ (m1 u w ∧ m1 v w) := by
  have hm12 : ∀ x y : Fin 4, x ≠ y →
      Nat.card (mulSet (H x) (H y)) * 3 = Nat.card G ∨
      Nat.card (mulSet (H x) (H y)) * 3 = 2 * Nat.card G := by
    intro x y hxy
    have hgcd : Nat.gcd (H x).index (H y).index = 3 := by
      rw [he_eq x, he_eq y, Nat.gcd_mul_left, (he_cop x y hxy).gcd_eq_one, mul_one]
    obtain ⟨m, hm, hcard, _⟩ := mulSet_card_and_relIndex (H x) (H y)
    rw [hgcd] at hcard
    have hlt := card_mulSet_lt_card (hdisj hxy)
    have hposG : 0 < Nat.card G := Nat.card_pos
    have hm_le2 : m ≤ 2 := by nlinarith
    have hm1_or_2 : m = 1 ∨ m = 2 := by omega
    rcases hm1_or_2 with rfl | rfl
    · left; simpa using hcard
    · right; exact hcard
  have hswap : ∀ x y : Fin 4, Nat.card (mulSet (H x) (H y)) = Nat.card (mulSet (H y) (H x)) := by
    intro x y
    exact Nat.card_congr
      { toFun := fun z => ⟨z.1⁻¹, inv_mem_mulSet.mp (by simpa using z.2)⟩
        invFun := fun z => ⟨z.1⁻¹, inv_mem_mulSet.mp (by simpa using z.2)⟩
        left_inv := fun z => Subtype.ext (inv_inv z.1)
        right_inv := fun z => Subtype.ext (inv_inv z.1) }
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h1, h2⟩
    rcases hm12 v w hvw with h3 | h3
    · exact no_triple_m1_k4 H a hdisj e he_eq he_cop u v w r huv huw hvw hur hvr hwr h1 h2 h3
    · exact no_cherry_odd (H v) (H w) (H u) (e v) (e w) (e u)
        (he_eq v) (he_eq w) (he_eq u) (he_cop v w hvw) (he_cop v u huv.symm) (he_cop w u huw.symm)
        hou (by rw [hswap]; exact h1) h2 h3
  · rintro ⟨h1, h3⟩
    rcases hm12 u w huw with h2 | h2
    · exact no_triple_m1_k4 H a hdisj e he_eq he_cop u v w r huv huw hvw hur hvr hwr h1 h2 h3
    · exact no_cherry_odd (H u) (H w) (H v) (e u) (e w) (e v)
        (he_eq u) (he_eq w) (he_eq v) (he_cop u w huw) (he_cop u v huv) (he_cop w v hvw.symm)
        hov h1 h3 h2
  · rintro ⟨h2, h3⟩
    rcases hm12 u v huv with h1 | h1
    · exact no_triple_m1_k4 H a hdisj e he_eq he_cop u v w r huv huw hvw hur hvr hwr h1 h2 h3
    · exact no_cherry_odd (H u) (H v) (H w) (e u) (e v) (e w)
        (he_eq u) (he_eq v) (he_eq w) (he_cop u v huv) (he_cop u w huw) (he_cop v w hvw)
        how h2 (by rw [hswap]; exact h3) h1

/-- Sun's conjecture for `k = 4` in finite groups. -/
private lemma case_k4 {G : Type*} [Group G] [Finite G]
    (H : Fin 4 → Subgroup G) (a : Fin 4 → G)
    (hdisj : Pairwise fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))) :
    ∃ i j : Fin 4, i < j ∧ 4 ≤ Nat.gcd (H i).index (H j).index := by
  by_contra hno
  push Not at hno
  have hgcd23 : ∀ i j : Fin 4, i ≠ j →
      Nat.gcd (H i).index (H j).index = 2 ∨ Nat.gcd (H i).index (H j).index = 3 := by
    intro i j hij
    have hge := two_le_gcd_of_disjoint (hdisj hij)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have := hno i j hlt; omega
    · have := hno j i hgt; rw [Nat.gcd_comm] at this; omega
  -- At most 2 indices can have even index (otherwise case_k3 fails on those 3)
  have hno_three_even : ∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
      ¬ (2 ∣ (H i).index ∧ 2 ∣ (H j).index ∧ 2 ∣ (H l).index) := by
    intro i j l hij hil hjl ⟨di, dj, dl⟩
    let f : Fin 3 → Fin 4
      | 0 => i
      | 1 => j
      | 2 => l
    have hfinj : Function.Injective f := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp [f] at hxy ⊢
      · exact absurd hxy hij
      · exact absurd hxy hil
      · exact absurd hxy.symm hij
      · exact absurd hxy hjl
      · exact absurd hxy.symm hil
      · exact absurd hxy.symm hjl
    have hsub_disj : Pairwise fun x y : Fin 3 =>
        Disjoint (a (f x) • (H (f x) : Set G)) (a (f y) • (H (f y) : Set G)) :=
      fun _ _ hne => hdisj (hfinj.ne hne)
    obtain ⟨x, y, hxy, h3⟩ := case_k3 (fun t => H (f t)) (fun t => a (f t)) hsub_disj
    have h2 : 2 ∣ Nat.gcd (H (f x)).index (H (f y)).index := by
      apply Nat.dvd_gcd
      · fin_cases x <;> assumption
      · fin_cases y <;> assumption
    have h23 := hgcd23 (f x) (f y) (hfinj.ne (ne_of_lt hxy))
    omega
  -- Hence there exist two distinct indices u0 ≠ v0 with odd index, forcing 3 ∣ index for all i
  have htwo_odd : ∃ u0 v0 : Fin 4, u0 ≠ v0 ∧ ¬ 2 ∣ (H u0).index ∧ ¬ 2 ∣ (H v0).index := by
    let Ev : Finset (Fin 4) := Finset.univ.filter fun i => 2 ∣ (H i).index
    have hEv_le : Ev.card ≤ 2 := by
      by_contra hgt
      have h3 : 2 < Ev.card := by omega
      obtain ⟨i, hi, j, hj, l, hl, hij, hil, hjl⟩ := Finset.two_lt_card.mp h3
      exact hno_three_even i j l hij hil hjl
        ⟨(Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hl).2⟩
    let Odd : Finset (Fin 4) := Finset.univ \ Ev
    have hOdd_card : Odd.card = 4 - Ev.card := by
      simp [Odd, Finset.card_sdiff]
    have hOdd_gt : 1 < Odd.card := by omega
    obtain ⟨u0, hu0, v0, hv0, huv0⟩ := Finset.one_lt_card.mp hOdd_gt
    have hu0' : ¬ 2 ∣ (H u0).index := fun h =>
      (Finset.mem_sdiff.mp hu0).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hv0' : ¬ 2 ∣ (H v0).index := fun h =>
      (Finset.mem_sdiff.mp hv0).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact ⟨u0, v0, huv0, hu0', hv0'⟩
  obtain ⟨u0, v0, huv0, hu0_odd, hv0_odd⟩ := htwo_odd
  have hdvd3 : ∀ x : Fin 4, 3 ∣ (H x).index := by
    intro x
    by_cases hxu : x = u0
    · rw [hxu]
      rcases hgcd23 u0 v0 huv0 with h2 | h3
      · exfalso; exact hu0_odd (h2 ▸ Nat.gcd_dvd_left _ _)
      · exact h3 ▸ Nat.gcd_dvd_left _ _
    · rcases hgcd23 x u0 hxu with h2 | h3
      · exfalso; exact hu0_odd (h2 ▸ Nat.gcd_dvd_right _ _)
      · exact h3 ▸ Nat.gcd_dvd_left _ _
  have hgcd3 : ∀ i j : Fin 4, i ≠ j → Nat.gcd (H i).index (H j).index = 3 := by
    intro i j hij
    have h3 : 3 ∣ Nat.gcd (H i).index (H j).index := Nat.dvd_gcd (hdvd3 i) (hdvd3 j)
    rcases hgcd23 i j hij with h2 | h3'
    · omega
    · exact h3'
  let e : Fin 4 → ℕ := fun i => (H i).index / 3
  have he_eq : ∀ i : Fin 4, (H i).index = 3 * e i := fun i =>
    (Nat.mul_div_cancel' (hdvd3 i)).symm
  have he_cop : ∀ i j : Fin 4, i ≠ j → Nat.Coprime (e i) (e j) := by
    intro i j hij
    have h := hgcd3 i j hij
    rw [he_eq i, he_eq j, Nat.gcd_mul_left] at h
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) (by omega)
  -- Define conjugate family L_i = a_i H_i a_i⁻¹ with cosets a_i⁻¹ • L_i = (a_i • H_i)⁻¹
  let L : Fin 4 → Subgroup G := fun i => Subgroup.map (MulAut.conj (a i)).toMonoidHom (H i)
  have hL_mem : ∀ (i : Fin 4) (x : G), x ∈ L i ↔ (a i)⁻¹ * x * a i ∈ H i := by
    intro i x
    simp only [L, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨h, hh, rfl⟩
      simpa [mul_assoc] using hh
    · intro hx
      refine ⟨(a i)⁻¹ * x * a i, hx, ?_⟩
      group
  have hL_idx : ∀ i : Fin 4, (L i).index = 3 * e i := by
    intro i
    rw [← he_eq i]
    exact (Subgroup.index_map_equiv (H i) (MulAut.conj (a i))).trans rfl
  have hL_disj : Pairwise fun i j =>
      Disjoint ((a i)⁻¹ • (L i : Set G)) ((a j)⁻¹ • (L j : Set G)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    obtain ⟨yi, hyi, hxei⟩ := hxi
    obtain ⟨yj, hyj, hxej⟩ := hxj
    have hx_inv_i : x⁻¹ ∈ a i • (H i : Set G) := by
      change (a i)⁻¹ * yi = x at hxei
      have h1 : (a i)⁻¹ * yi * a i ∈ H i := (hL_mem i yi).mp hyi
      have h2 : (a i)⁻¹ * x⁻¹ ∈ H i := by
        have hxi' : yi = a i * x := by rw [← hxei, mul_inv_cancel_left]
        rw [hxi', inv_mul_cancel_left] at h1
        have hinv := (H i).inv_mem h1
        simpa [mul_inv_rev] using hinv
      exact ⟨(a i)⁻¹ * x⁻¹, h2, by change a i * ((a i)⁻¹ * x⁻¹) = x⁻¹; simp⟩
    have hx_inv_j : x⁻¹ ∈ a j • (H j : Set G) := by
      change (a j)⁻¹ * yj = x at hxej
      have h1 : (a j)⁻¹ * yj * a j ∈ H j := (hL_mem j yj).mp hyj
      have h2 : (a j)⁻¹ * x⁻¹ ∈ H j := by
        have hxj' : yj = a j * x := by rw [← hxej, mul_inv_cancel_left]
        rw [hxj', inv_mul_cancel_left] at h1
        have hinv := (H j).inv_mem h1
        simpa [mul_inv_rev] using hinv
      exact ⟨(a j)⁻¹ * x⁻¹, h2, by change a j * ((a j)⁻¹ * x⁻¹) = x⁻¹; simp⟩
    exact Set.disjoint_left.mp (hdisj hij) hx_inv_i hx_inv_j
  -- Key sum bound: |H_i H_j| + |L_i L_j| ≤ |G|, forcing m_H = 1 ∨ m_L = 1 on every pair
  have hm_or : ∀ i j : Fin 4, i ≠ j →
      Nat.card (mulSet (H i) (H j)) * 3 = Nat.card G ∨
      Nat.card (mulSet (L i) (L j)) * 3 = Nat.card G := by
    intro i j hij
    let Sij : Set G := {y : G | ∃ h ∈ H i, ∃ k ∈ H j, h * ((a i)⁻¹ * a j) * k = y}
    have hcard_L : Nat.card (mulSet (L i) (L j)) = Nat.card Sij := by
      refine Nat.card_congr
        { toFun := fun z => ⟨(a i)⁻¹ * z.1 * a j, by
            obtain ⟨l1, hl1, l2, hl2, hz⟩ := mem_mulSet.mp z.2
            refine ⟨(a i)⁻¹ * l1 * a i, (hL_mem i l1).mp hl1,
              (a j)⁻¹ * l2 * a j, (hL_mem j l2).mp hl2, ?_⟩
            rw [← hz]; group⟩
          invFun := fun y => ⟨a i * y.1 * (a j)⁻¹, by
            obtain ⟨h, hh, k, hk, hy⟩ := y.2
            refine mem_mulSet.mpr ⟨a i * h * (a i)⁻¹,
              (hL_mem i _).mpr (by simpa [mul_assoc] using hh),
              a j * k * (a j)⁻¹,
              (hL_mem j _).mpr (by simpa [mul_assoc] using hk), ?_⟩
            rw [← hy]; group⟩
          left_inv := fun z => Subtype.ext (by group)
          right_inv := fun y => Subtype.ext (by group) }
    have hdisj_S : Disjoint (mulSet (H i) (H j)) Sij := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      obtain ⟨h1, hh1, k1, hk1, heq1⟩ := mem_mulSet.mp hy1
      obtain ⟨h2, hh2, k2, hk2, heq2⟩ := hy2
      have hbad : (a i)⁻¹ * a j ∈ mulSet (H i) (H j) := by
        refine mem_mulSet.mpr ⟨h2⁻¹ * h1, (H i).mul_mem ((H i).inv_mem hh2) hh1,
          k1 * k2⁻¹, (H j).mul_mem hk1 ((H j).inv_mem hk2), ?_⟩
        have hEq : h2 * ((a i)⁻¹ * a j) * k2 = h1 * k1 := heq2.trans heq1.symm
        have h1' := congrArg (fun z => h2⁻¹ * z * k2⁻¹) hEq
        simpa [mul_assoc] using h1'.symm
      exact notMem_mulSet_of_disjoint (hdisj hij) hbad
    classical
    letI : Fintype G := Fintype.ofFinite G
    have hsum_le : Nat.card (mulSet (H i) (H j)) + Nat.card (mulSet (L i) (L j)) ≤ Nat.card G := by
      rw [hcard_L]
      have hd : Disjoint (mulSet (H i) (H j)).toFinset Sij.toFinset :=
        Set.disjoint_toFinset.mpr hdisj_S
      have hle : ((mulSet (H i) (H j)).toFinset ∪ Sij.toFinset).card ≤ (Finset.univ : Finset G).card :=
        Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hd] at hle
      simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using hle
    obtain ⟨mH, hmH_pos, hmH_eq, _⟩ := mulSet_card_and_relIndex (H i) (H j)
    obtain ⟨mL, hmL_pos, hmL_eq, _⟩ := mulSet_card_and_relIndex (L i) (L j)
    have hgcdH : Nat.gcd (H i).index (H j).index = 3 := hgcd3 i j hij
    have hgcdL : Nat.gcd (L i).index (L j).index = 3 := by
      rw [hL_idx i, hL_idx j, Nat.gcd_mul_left, (he_cop i j hij).gcd_eq_one, mul_one]
    rw [hgcdH] at hmH_eq
    rw [hgcdL] at hmL_eq
    have hposG : 0 < Nat.card G := Nat.card_pos
    have hm_sum : mH + mL ≤ 3 := by nlinarith
    have hor : mH = 1 ∨ mL = 1 := by omega
    rcases hor with h1 | h1
    · left; rw [h1, one_mul] at hmH_eq; exact hmH_eq
    · right; rw [h1, one_mul] at hmL_eq; exact hmL_eq
  -- Pick three indices u, v, w with odd e (since e_i are pairwise coprime, at most one is even)
  have hodd_triple : ∃ u v w r : Fin 4,
      u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ u ≠ r ∧ v ≠ r ∧ w ≠ r ∧
      ¬ 2 ∣ e u ∧ ¬ 2 ∣ e v ∧ ¬ 2 ∣ e w := by
    have hnot2 : ∀ x y : Fin 4, x ≠ y → ¬ (2 ∣ e x ∧ 2 ∣ e y) := fun x y hxy ⟨d1, d2⟩ => by
      have hd := Nat.dvd_gcd d1 d2
      rw [(he_cop x y hxy).gcd_eq_one] at hd
      omega
    by_cases h0 : 2 ∣ e 0
    · exact ⟨1, 2, 3, 0, by decide, by decide, by decide, by decide, by decide, by decide,
        fun h => hnot2 0 1 (by decide) ⟨h0, h⟩,
        fun h => hnot2 0 2 (by decide) ⟨h0, h⟩,
        fun h => hnot2 0 3 (by decide) ⟨h0, h⟩⟩
    · by_cases h1 : 2 ∣ e 1
      · exact ⟨0, 2, 3, 1, by decide, by decide, by decide, by decide, by decide, by decide,
          h0, fun h => hnot2 1 2 (by decide) ⟨h1, h⟩,
          fun h => hnot2 1 3 (by decide) ⟨h1, h⟩⟩
      · by_cases h2 : 2 ∣ e 2
        · exact ⟨0, 1, 3, 2, by decide, by decide, by decide, by decide, by decide, by decide,
            h0, h1, fun h => hnot2 2 3 (by decide) ⟨h2, h⟩⟩
        · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide,
            h0, h1, h2⟩
  obtain ⟨u, v, w, r, huv, huw, hvw, hur, hvr, hwr, hou, hov, how⟩ := hodd_triple
  have hH_bad := at_most_one_m1_on_odd_triple H a hdisj e he_eq he_cop
    u v w r huv huw hvw hur hvr hwr hou hov how
  have hL_bad := at_most_one_m1_on_odd_triple L (fun i => (a i)⁻¹) hL_disj e hL_idx he_cop
    u v w r huv huw hvw hur hvr hwr hou hov how
  have hor1 := hm_or u v huv
  have hor2 := hm_or u w huw
  have hor3 := hm_or v w hvw
  rcases hor1 with h1 | h1 <;> rcases hor2 with h2 | h2 <;> rcases hor3 with h3 | h3
  · exact hH_bad.1 ⟨h1, h2⟩
  · exact hH_bad.1 ⟨h1, h2⟩
  · exact hH_bad.2.1 ⟨h1, h3⟩
  · exact hL_bad.2.2 ⟨h2, h3⟩
  · exact hH_bad.2.2 ⟨h2, h3⟩
  · exact hL_bad.2.1 ⟨h1, h3⟩
  · exact hL_bad.1 ⟨h1, h2⟩
  · exact hL_bad.1 ⟨h1, h2⟩

theorem proof_H1 : OMA.R_mo_316709_R1_H2_R1.H1 := by
  intro G _ _ k hk1 hk2 H a hdisj
  have hk34 : k = 3 ∨ k = 4 := by omega
  rcases hk34 with rfl | rfl
  · exact case_k3 H a hdisj
  · exact case_k4 H a hdisj

end OMA.P_mo_316709_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_316709_R1_H2_R1.H1 :=
  OMA.P_mo_316709_R1_H2_R1_H1.proof_H1
