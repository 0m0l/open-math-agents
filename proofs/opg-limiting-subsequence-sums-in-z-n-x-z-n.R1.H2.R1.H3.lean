import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1
import Mathlib

open Finset DirectSum
open scoped Pointwise

namespace H3Proof

open OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n

/-- Subsequence sums restricted to a finset of indices -/
def subseqSumsOn {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    (S : Finset ι) (a : ι → G) : Finset G :=
  (S.powerset.filter Finset.Nonempty).image fun I => ∑ i ∈ I, a i

lemma subseqSums_eq_subseqSumsOn {G : Type*} [AddCommMonoid G] [DecidableEq G] {ℓ : ℕ}
    (a : Fin ℓ → G) : subseqSums a = subseqSumsOn Finset.univ a := rfl

lemma mem_subseqSums_iff {G : Type*} [AddCommMonoid G] [DecidableEq G] {ℓ : ℕ}
    (a : Fin ℓ → G) (x : G) :
    x ∈ subseqSums a ↔ ∃ I : Finset (Fin ℓ), I.Nonempty ∧ ∑ i ∈ I, a i = x := by
  simp [subseqSums]

lemma mem_subseqSumsOn_iff {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    (S : Finset ι) (a : ι → G) (x : G) :
    x ∈ subseqSumsOn S a ↔ ∃ I ⊆ S, I.Nonempty ∧ ∑ i ∈ I, a i = x := by
  simp [subseqSumsOn, and_assoc]

lemma subseqSumsOn_mono {ι G : Type*} [AddCommMonoid G] [DecidableEq G]
    {S T : Finset ι} (hST : S ⊆ T) (a : ι → G) :
    subseqSumsOn S a ⊆ subseqSumsOn T a := by
  intro x hx
  rw [mem_subseqSumsOn_iff] at hx ⊢
  rcases hx with ⟨I, hIS, hne, rfl⟩
  exact ⟨I, hIS.trans hST, hne, rfl⟩

/-- Prefix sums give at least k distinct subsequence sums for any zero-free sequence of length k -/
lemma card_subseqSums_ge_length {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    (a : Fin k → G) (h0 : 0 ∉ subseqSums a) : k ≤ (subseqSums a).card := by
  let f : Fin k → G := fun m => ∑ i ∈ Finset.univ.filter (fun j : Fin k => j.1 ≤ m.1), a i
  have hf_mem : ∀ m : Fin k, f m ∈ subseqSums a := by
    intro m
    rw [mem_subseqSums_iff]
    exact ⟨Finset.univ.filter (fun j : Fin k => j.1 ≤ m.1), ⟨m, by simp⟩, rfl⟩
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ heq
    by_contra hne
    have hlt : ∀ p q : Fin k, p.1 < q.1 → f p ≠ f q := by
      intro p q hpq hfpq
      let I₁ := Finset.univ.filter (fun j : Fin k => j.1 ≤ p.1)
      let I₂ := Finset.univ.filter (fun j : Fin k => j.1 ≤ q.1)
      have hsub : I₁ ⊆ I₂ := by
        intro j hj
        simp only [I₁, I₂, mem_filter, mem_univ, true_and] at hj ⊢
        omega
      have hne_diff : (I₂ \ I₁).Nonempty := by
        refine ⟨q, mem_sdiff.mpr ?_⟩
        simp only [I₁, I₂, mem_filter, mem_univ, true_and, not_le]
        exact ⟨le_rfl, hpq⟩
      have hsum : ∑ i ∈ I₂ \ I₁, a i = 0 := by
        have h1 : ∑ i ∈ I₂ \ I₁, a i + ∑ i ∈ I₁, a i = ∑ i ∈ I₂, a i :=
          Finset.sum_sdiff hsub
        have h2 : ∑ i ∈ I₁, a i = ∑ i ∈ I₂, a i := hfpq
        rw [h2] at h1
        simpa using h1
      exact h0 ((mem_subseqSums_iff a 0).mpr ⟨I₂ \ I₁, hne_diff, hsum⟩)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hlt m₁ m₂ h heq
    · exact hlt m₂ m₁ h heq.symm
  calc k = (Finset.univ : Finset (Fin k)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (subseqSums a).card := Finset.card_le_card (by
        intro x hx
        rcases mem_image.mp hx with ⟨m, _, rfl⟩
        exact hf_mem m)

lemma card_subseqSumsOn_ge_card {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [DecidableEq G]
    (S : Finset ι) (a : ι → G) (h0 : 0 ∉ subseqSumsOn S a) :
    S.card ≤ (subseqSumsOn S a).card := by
  let e := S.equivFin
  let b : Fin S.card → G := fun i => a (e.symm i).1
  have hsub : subseqSums b = subseqSumsOn S a := by
    ext x
    rw [mem_subseqSums_iff, mem_subseqSumsOn_iff]
    constructor
    · rintro ⟨I, hne, rfl⟩
      refine ⟨I.image (fun i => (e.symm i).1), ?_, hne.image _, ?_⟩
      · intro y hy
        rcases mem_image.mp hy with ⟨i, _, rfl⟩
        exact (e.symm i).2
      · rw [Finset.sum_image]
        intro i _ j _ hij
        exact e.symm.injective (Subtype.ext hij)
    · rintro ⟨I, hIS, hne, rfl⟩
      let J : Finset (Fin S.card) := (I.attach.image fun x => e ⟨x.1, hIS x.2⟩)
      refine ⟨J, ?_, ?_⟩
      · rcases hne with ⟨y, hy⟩
        exact ⟨e ⟨y, hIS hy⟩, mem_image.mpr ⟨⟨y, hy⟩, mem_attach _ _, rfl⟩⟩
      · rw [Finset.sum_image]
        · simp only [b, Equiv.symm_apply_apply]
          exact Finset.sum_attach I a
        · intro x _ y _ hxy
          have hsub_eq : (⟨x.1, hIS x.2⟩ : S) = ⟨y.1, hIS y.2⟩ := e.injective hxy
          exact Subtype.ext (congrArg (Subtype.val : S → ι) hsub_eq)
  rw [← hsub]
  exact card_subseqSums_ge_length b (hsub.symm ▸ h0)

/-- Trivial Davenport bound for any finite group: zero-free sequence has length < |G| -/
lemma length_lt_card_of_zero_free {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {k : ℕ} (a : Fin k → G) (h0 : 0 ∉ subseqSums a) : k < Fintype.card G := by
  have h1 : k ≤ (subseqSums a).card := card_subseqSums_ge_length a h0
  have h2 : (subseqSums a).card < Fintype.card G := by
    have hsub : subseqSums a ⊆ Finset.univ.erase 0 := by
      intro x hx
      exact mem_erase.mpr ⟨fun h => h0 (h ▸ hx), mem_univ x⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ] at hle
    have hpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
    omega
  omega

/-- Equiv preserves subseqSums -/
lemma subseqSums_comp_addEquiv {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    [DecidableEq G] [DecidableEq H] {k : ℕ} (e : G ≃+ H) (a : Fin k → G) :
    subseqSums (e ∘ a) = (subseqSums a).image e := by
  ext y
  simp only [mem_subseqSums_iff, mem_image, Function.comp_apply]
  constructor
  · rintro ⟨I, hne, hsum⟩
    refine ⟨∑ i ∈ I, a i, ⟨I, hne, rfl⟩, ?_⟩
    rw [map_sum, hsum]
  · rintro ⟨x, ⟨I, hne, rfl⟩, rfl⟩
    exact ⟨I, hne, (map_sum e a I).symm⟩

lemma zero_notMem_subseqSums_comp_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq G] [DecidableEq H] {k : ℕ} (e : G ≃+ H) (a : Fin k → G) :
    0 ∉ subseqSums (e ∘ a) ↔ 0 ∉ subseqSums a := by
  rw [subseqSums_comp_addEquiv, mem_image]
  constructor
  · intro h h0
    exact h ⟨0, h0, map_zero e⟩
  · intro h ⟨x, hx, hex⟩
    have hx0 : x = 0 := e.injective (hex.trans (map_zero e).symm)
    exact h (hx0 ▸ hx)

lemma card_subseqSums_comp_addEquiv {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    [DecidableEq G] [DecidableEq H] {k : ℕ} (e : G ≃+ H) (a : Fin k → G) :
    (subseqSums (e ∘ a)).card = (subseqSums a).card := by
  rw [subseqSums_comp_addEquiv, Finset.card_image_of_injective _ e.injective]

/-- Restricting a sequence to an AddSubgroup containing its range -/
lemma subseqSums_restrict {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    (H : AddSubgroup G) (a : Fin k → G) (ha : ∀ i, a i ∈ H) :
    (subseqSums (fun i => (⟨a i, ha i⟩ : H))).image Subtype.val = subseqSums a := by
  ext y
  simp only [mem_image, mem_subseqSums_iff]
  constructor
  · rintro ⟨x, ⟨I, hne, rfl⟩, rfl⟩
    exact ⟨I, hne, by simp⟩
  · rintro ⟨I, hne, rfl⟩
    exact ⟨∑ i ∈ I, (⟨a i, ha i⟩ : H), ⟨I, hne, rfl⟩, by simp⟩

lemma zero_notMem_subseqSums_snoc {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    (a : Fin k → G) (y : G) (h0 : 0 ∉ subseqSums a) (hy0 : y ≠ 0) (hy : y ∉ subseqSums a) :
    0 ∉ subseqSums (Fin.snoc (α := fun _ => G) a (-y)) := by
  intro h
  rw [mem_subseqSums_iff] at h
  rcases h with ⟨I, hne, hsum⟩
  by_cases hlast : Fin.last k ∈ I
  · let J : Finset (Fin k) := Finset.univ.filter fun j => j.castSucc ∈ I
    have hsplit : ∑ i ∈ I, Fin.snoc (α := fun _ => G) a (-y) i = (∑ j ∈ J, a j) + (-y) := by
      rw [← Finset.add_sum_erase _ _ hlast, Fin.snoc_last, add_comm]
      congr 1
      have himg : I.erase (Fin.last k) = J.image Fin.castSucc := by
        ext x
        simp only [mem_erase, mem_image, J, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hne', hx⟩
          obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne'
          exact ⟨j, hx, rfl⟩
        · rintro ⟨j, hj, rfl⟩
          exact ⟨Fin.castSucc_ne_last j, hj⟩
      rw [himg, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective k h)]
      apply Finset.sum_congr rfl
      intro j _
      simp [Fin.snoc_castSucc]
    rw [hsplit] at hsum
    by_cases hJ : J.Nonempty
    · have hy_eq : ∑ j ∈ J, a j = y := by
        have := eq_neg_of_add_eq_zero_left hsum
        simpa using this
      exact hy ((mem_subseqSums_iff a y).mpr ⟨J, hJ, hy_eq⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hJ, Finset.sum_empty, zero_add, neg_eq_zero] at hsum
      exact hy0 hsum
  · let J : Finset (Fin k) := Finset.univ.filter fun j => j.castSucc ∈ I
    have himg : I = J.image Fin.castSucc := by
      ext x
      simp only [mem_image, J, mem_filter, mem_univ, true_and]
      constructor
      · intro hx
        have hne' : x ≠ Fin.last k := fun he => hlast (he ▸ hx)
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hne'
        exact ⟨j, hx, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact hj
    have hJ : J.Nonempty := by
      rcases hne with ⟨x, hx⟩
      rw [himg, mem_image] at hx
      rcases hx with ⟨j, hj, _⟩
      exact ⟨j, hj⟩
    rw [himg, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective k h)] at hsum
    have hsum' : ∑ j ∈ J, a j = 0 := by
      simpa [Fin.snoc_castSucc] using hsum
    exact h0 ((mem_subseqSums_iff a 0).mpr ⟨J, hJ, hsum'⟩)

/-- Dropping index i: Sigma(S \ {g_i}) is contained in A and in A - g_i -/
lemma subseqSums_succAbove_subset_inter {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    (a : Fin (k + 1) → G) (i : Fin (k + 1)) :
    subseqSums (a ∘ i.succAbove) ⊆ ((-a i) +ᵥ subseqSums a) ∩ subseqSums a := by
  intro x hx
  rw [mem_subseqSums_iff] at hx
  rcases hx with ⟨I, hne, rfl⟩
  have h1 : (∑ j ∈ I, a (i.succAbove j)) ∈ subseqSums a := by
    rw [mem_subseqSums_iff]
    refine ⟨I.image i.succAbove, hne.image _, ?_⟩
    rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]
  have h2 : (∑ j ∈ I, a (i.succAbove j)) ∈ (-a i) +ᵥ subseqSums a := by
    rw [Finset.mem_vadd_finset]
    refine ⟨a i + ∑ j ∈ I, a (i.succAbove j), ?_, ?_⟩
    · rw [mem_subseqSums_iff]
      have hnotmem : i ∉ I.image i.succAbove := by
        simp only [mem_image, not_exists, not_and]
        intro j _
        exact i.succAbove_ne j
      refine ⟨insert i (I.image i.succAbove), Finset.insert_nonempty _ _, ?_⟩
      rw [Finset.sum_insert hnotmem, Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]
    · simp only [vadd_eq_add]; abel
  exact mem_inter.mpr ⟨h2, h1⟩

/-- Translation boundary identity |(x +ᵥ A) \ A| = |A| - |(x +ᵥ A) ∩ A| -/
lemma card_vadd_sdiff_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (x : G) :
    ((x +ᵥ A) \ A).card = A.card - ((x +ᵥ A) ∩ A).card := by
  have h := Finset.card_sdiff_add_card_inter (x +ᵥ A) A
  rw [Finset.card_vadd_finset] at h
  omega

lemma card_vadd_sdiff_neg_eq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (x : G) :
    ((x +ᵥ A) \ A).card = (((-x) +ᵥ A) \ A).card := by
  rw [card_vadd_sdiff_eq, card_vadd_sdiff_eq]
  congr 1
  have h : ((-x) +ᵥ ((x +ᵥ A) ∩ A)) = A ∩ ((-x) +ᵥ A) := by
    ext y
    simp only [Finset.mem_vadd_finset, mem_inter]
    constructor
    · rintro ⟨_, ⟨⟨w, hw, rfl⟩, hz⟩, rfl⟩
      refine ⟨?_, ⟨x +ᵥ w, hz, rfl⟩⟩
      simpa [vadd_eq_add] using hw
    · rintro ⟨hy, ⟨w, hw, rfl⟩⟩
      refine ⟨w, ⟨⟨(-x) + w, ?_, ?_⟩, hw⟩, rfl⟩
      · simpa [vadd_eq_add] using hy
      · simp [vadd_eq_add]
  rw [← Finset.card_vadd_finset (-x) ((x +ᵥ A) ∩ A), h, Finset.inter_comm]

lemma card_vadd_sdiff_le_sub_succAbove {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    (a : Fin (k + 1) → G) (i : Fin (k + 1)) :
    ((a i +ᵥ subseqSums a) \ subseqSums a).card ≤
      (subseqSums a).card - (subseqSums (a ∘ i.succAbove)).card := by
  rw [card_vadd_sdiff_neg_eq, card_vadd_sdiff_eq]
  exact Nat.sub_le_sub_left (Finset.card_le_card (subseqSums_succAbove_subset_inter a i)) _

/-! ### Section 2: Rank <= 2 finite abelian groups and Structure Theorem -/

/-- A finite abelian group has rank at most 2 if for every prime p, its p-torsion has size <= p^2 -/
def HasRankLeTwo (G : Type*) [AddCommGroup G] [Fintype G] : Prop :=
  ∀ p : ℕ, p.Prime → Nat.card {x : G // p • x = 0} ≤ p ^ 2

noncomputable def coExp (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  Fintype.card G / AddMonoid.exponent G

lemma hasRankLeTwo_of_addEquiv {G H : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (e : G ≃+ H) (hG : HasRankLeTwo G) : HasRankLeTwo H := by
  intro p hp
  let e' : {x : G // p • x = 0} ≃ {y : H // p • y = 0} :=
    { toFun := fun x => ⟨e x.1, by rw [← map_nsmul, x.2, map_zero]⟩
      invFun := fun y => ⟨e.symm y.1, by rw [← map_nsmul, y.2, map_zero]⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1) }
  rw [← Nat.card_congr e']
  exact hG p hp

lemma hasRankLeTwo_subgroup {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : HasRankLeTwo G) (H : AddSubgroup G) [Fintype H] : HasRankLeTwo H := by
  intro p hp
  let f : {x : H // p • x = 0} → {x : G // p • x = 0} :=
    fun x => ⟨x.1.1, by
      have := congrArg Subtype.val x.2
      simpa using this⟩
  have hf : Function.Injective f := by
    intro x y hxy
    have hv : x.1.1 = y.1.1 := congrArg (Subtype.val : {x : G // p • x = 0} → G) hxy
    exact Subtype.ext (Subtype.ext hv)
  exact (Nat.card_le_card_of_injective f hf).trans (hG p hp)

/-- For any finite abelian group G and natural number m, |G[m]| = |G / mG| -/
lemma card_torsion_eq_card_quot_nsmul {G : Type*} [AddCommGroup G] [Fintype G] (m : ℕ) :
    Nat.card {x : G // m • x = 0} =
      Nat.card (G ⧸ (nsmulAddMonoidHom m : G →+ G).range) := by
  let φ : G →+ G := nsmulAddMonoidHom m
  have h1 : Nat.card G = Nat.card φ.range * Nat.card φ.ker := by
    have hq := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
    have he : (G ⧸ φ.ker) ≃+ φ.range := QuotientAddGroup.quotientKerEquivRange φ
    rw [Nat.card_congr he.toEquiv] at hq
    exact hq
  have h2 : Nat.card G = Nat.card (G ⧸ φ.range) * Nat.card φ.range :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.range
  have hpos : 0 < Nat.card φ.range := Nat.card_pos
  have hker : Nat.card φ.ker = Nat.card (G ⧸ φ.range) := by
    rw [mul_comm] at h2
    exact Nat.eq_of_mul_eq_mul_left hpos (h1.symm.trans h2)
  have hker2 : Nat.card {x : G // m • x = 0} = Nat.card φ.ker := by
    refine Nat.card_congr ?_
    exact
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact hker2.trans hker

lemma hasRankLeTwo_quotient {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : HasRankLeTwo G) (K : AddSubgroup G) [Fintype (G ⧸ K)] :
    HasRankLeTwo (G ⧸ K) := by
  intro p hp
  rw [card_torsion_eq_card_quot_nsmul]
  let π : G →+ G ⧸ K := QuotientAddGroup.mk' K
  let qK : (G ⧸ K) →+ (G ⧸ K) ⧸ (nsmulAddMonoidHom p : (G ⧸ K) →+ (G ⧸ K)).range :=
    QuotientAddGroup.mk' _
  let comp : G →+ (G ⧸ K) ⧸ (nsmulAddMonoidHom p : (G ⧸ K) →+ (G ⧸ K)).range := qK.comp π
  have hsurj : Function.Surjective comp :=
    (QuotientAddGroup.mk'_surjective _).comp (QuotientAddGroup.mk'_surjective K)
  have hle : (nsmulAddMonoidHom p : G →+ G).range ≤ comp.ker := by
    rintro _ ⟨x, rfl⟩
    change qK (π (p • x)) = 0
    rw [map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨π x, rfl⟩
  let f : G ⧸ (nsmulAddMonoidHom p : G →+ G).range →+
      (G ⧸ K) ⧸ (nsmulAddMonoidHom p : (G ⧸ K) →+ (G ⧸ K)).range :=
    QuotientAddGroup.lift _ comp hle
  have hf_surj : Function.Surjective f := by
    intro y
    rcases hsurj y with ⟨x, rfl⟩
    exact ⟨QuotientAddGroup.mk x, rfl⟩
  have hle_card : Nat.card ((G ⧸ K) ⧸ (nsmulAddMonoidHom p : (G ⧸ K) →+ (G ⧸ K)).range) ≤
      Nat.card (G ⧸ (nsmulAddMonoidHom p : G →+ G).range) :=
    Nat.card_le_card_of_surjective f hf_surj
  rw [← card_torsion_eq_card_quot_nsmul (G := G)] at hle_card
  exact hle_card.trans (hG p hp)

lemma card_torsion_zmod (n p : ℕ) [NeZero n] (hp : p.Prime) :
    Nat.card {x : ZMod n // p • x = 0} ≤ p := by
  classical
  have hle : Fintype.card {x : ZMod n // p • x = 0} ≤ Nat.gcd p n := by
    let S := Finset.univ.filter (fun x : ZMod n => p • x = 0)
    have hcard : Fintype.card {x : ZMod n // p • x = 0} = S.card := Fintype.card_subtype _
    rw [hcard]
    let d := Nat.gcd p n
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n hp.pos
    have hd_dvd_n : d ∣ n := Nat.gcd_dvd_right p n
    have hsub : S ⊆ (Finset.range d).image (fun k => ((k * (n / d) : ℕ) : ZMod n)) := by
      intro x hx
      simp only [S, mem_filter, mem_univ, true_and] at hx
      set m := x.val with hm_def
      have hm_lt : m < n := ZMod.val_lt x
      have h1 : n ∣ p * m := by
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [Nat.cast_mul, hm_def, ZMod.natCast_zmod_val] using hx
      have h2 : (n / d) ∣ (p / d) * m := by
        have hmul_eq : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd_n
        have hmul_p : d * (p / d) = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p n)
        have h1' : d * (n / d) ∣ d * ((p / d) * m) := by
          rw [hmul_eq, ← mul_assoc, hmul_p]
          exact h1
        exact (Nat.mul_dvd_mul_iff_left hd_pos).mp h1'
      have hcop : Nat.Coprime (n / d) (p / d) :=
        (Nat.coprime_div_gcd_div_gcd hd_pos).symm
      have hdvd : (n / d) ∣ m := hcop.dvd_of_dvd_mul_left h2
      rcases hdvd with ⟨k, hk⟩
      have hlt : k < d := by
        have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd_dvd_n) hd_pos
        have hmul_eq : (n / d) * d = n := Nat.div_mul_cancel hd_dvd_n
        have hlt' : (n / d) * k < (n / d) * d := by rw [← hk, hmul_eq]; exact hm_lt
        exact Nat.lt_of_mul_lt_mul_left hlt'
      rw [mem_image]
      refine ⟨k, mem_range.mpr hlt, ?_⟩
      rw [mul_comm, ← hk, hm_def, ZMod.natCast_zmod_val]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [d]))
  rw [Nat.card_eq_fintype_card]
  exact hle.trans (Nat.gcd_le_left n hp.pos)

lemma hasRankLeTwo_zmod_prod (n : ℕ) [NeZero n] : HasRankLeTwo (ZMod n × ZMod n) := by
  intro p hp
  let e : {x : ZMod n × ZMod n // p • x = 0} ≃
      {x : ZMod n // p • x = 0} × {y : ZMod n // p • y = 0} :=
    { toFun := fun x => (⟨x.1.1, by simpa using congrArg Prod.fst x.2⟩,
                         ⟨x.1.2, by simpa using congrArg Prod.snd x.2⟩)
      invFun := fun xy => ⟨(xy.1.1, xy.2.1), by ext <;> [exact xy.1.2; exact xy.2.2]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, sq]
  exact Nat.mul_le_mul (card_torsion_zmod n p hp) (card_torsion_zmod n p hp)

/-- p-torsion of ZMod (p ^ k) has card >= p when k >= 1 -/
lemma prime_le_card_torsion_zmod_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    p ≤ Nat.card {x : ZMod (p ^ k) // p • x = 0} := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let f : Fin p → {x : ZMod (p ^ k) // p • x = 0} := fun j =>
    ⟨((j.1 * p ^ (k - 1) : ℕ) : ZMod (p ^ k)), by
      rw [nsmul_eq_mul, ← Nat.cast_mul]
      have hdvd : p ^ k ∣ p * (j.1 * p ^ (k - 1)) := by
        refine ⟨j.1, ?_⟩
        calc p * (j.1 * p ^ (k - 1)) = (p * p ^ (k - 1)) * j.1 := by ring
          _ = p ^ k * j.1 := by rw [← pow_succ', Nat.sub_add_cancel hk]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd⟩
  have hf : Function.Injective f := by
    intro j₁ j₂ h
    have hval := congrArg (fun z => z.1.val) h
    have hlt : ∀ j : Fin p, j.1 * p ^ (k - 1) < p ^ k := by
      intro j
      calc j.1 * p ^ (k - 1) < p * p ^ (k - 1) :=
            Nat.mul_lt_mul_of_pos_right j.2 (pow_pos hp.pos _)
        _ = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
    simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt j₁), Nat.mod_eq_of_lt (hlt j₂)] at hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hval)
  simpa using Nat.card_le_card_of_injective f hf

/-- Combining two coprime pairs ZMod d1 x ZMod e1 and ZMod d2 x ZMod e2 -/
def zmodProdCombine {d₁ e₁ d₂ e₂ : ℕ} (hd : d₁.Coprime d₂) (he : e₁.Coprime e₂) :
    (ZMod d₁ × ZMod e₁) × (ZMod d₂ × ZMod e₂) ≃+ ZMod (d₁ * d₂) × ZMod (e₁ * e₂) :=
  ((AddEquiv.prodProdProdComm (ZMod d₁) (ZMod e₁) (ZMod d₂) (ZMod e₂)).trans
    ((ZMod.chineseRemainder hd).toAddEquiv.symm.prodCongr
      (ZMod.chineseRemainder he).toAddEquiv.symm))

/-- Structure theorem: any finite abelian group of rank <= 2 is isomorphic to ZMod d x ZMod e with d | e -/
theorem rankLeTwo_structure (G : Type*) [AddCommGroup G] [Fintype G] (hG : HasRankLeTwo G) :
    ∃ d e : ℕ, 1 ≤ d ∧ 1 ≤ e ∧ d ∣ e ∧ Nonempty (G ≃+ ZMod d × ZMod e) := by
  classical
  obtain ⟨ι, hι, p, hp, k, ⟨eG⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let ι' := {i : ι // 1 ≤ k i}
  have : ∀ i : ι', NeZero (p i.1 ^ k i.1) := fun i => ⟨pow_ne_zero _ (hp i.1).ne_zero⟩
  have h1 : ∀ i : ι, ¬ (1 ≤ k i) → Subsingleton (ZMod (p i ^ k i)) := by
    intro i hi
    have hk0 : k i = 0 := by omega
    rw [hk0, pow_zero]
    infer_instance
  let e1 : (⨁ i : ι, ZMod (p i ^ k i)) ≃+ ((i : ι') → ZMod (p i.1 ^ k i.1)) :=
    { toFun := fun x i => x i.1
      invFun := fun y =>
        (DirectSum.addEquivProd _).symm (fun i => if h : 1 ≤ k i then y ⟨i, h⟩ else 0)
      left_inv := fun x => by
        apply DirectSum.ext
        intro i
        have happly : ∀ f : (i : ι) → ZMod (p i ^ k i),
            ((DirectSum.addEquivProd _).symm f) i = f i := fun f =>
          congrFun ((DirectSum.addEquivProd _).apply_symm_apply f) i
        rw [happly]
        split_ifs with h
        · rfl
        · exact @Subsingleton.elim _ (h1 i h) _ _
      right_inv := fun y => by
        funext ⟨i, hi⟩
        have happly : ∀ f : (i : ι) → ZMod (p i ^ k i),
            ((DirectSum.addEquivProd (fun i : ι => ZMod (p i ^ k i))).symm f) i = f i := fun f =>
          congrFun ((DirectSum.addEquivProd (fun i : ι => ZMod (p i ^ k i))).apply_symm_apply f) i
        change ((DirectSum.addEquivProd (fun i : ι => ZMod (p i ^ k i))).symm
          (fun j => if h : 1 ≤ k j then y ⟨j, h⟩ else 0)) i = y ⟨i, hi⟩
        rw [happly]
        simp [hi]
      map_add' := fun x y => by
        funext ⟨i, hi⟩
        simp }
  let eTot : G ≃+ ((i : ι') → ZMod (p i.1 ^ k i.1)) := eG.trans e1
  have hR : HasRankLeTwo ((i : ι') → ZMod (p i.1 ^ k i.1)) := hasRankLeTwo_of_addEquiv eTot hG
  have hle2 : ∀ q : ℕ, q.Prime → (Finset.univ.filter fun i : ι' => p i.1 = q).card ≤ 2 := by
    intro q hq
    let S := Finset.univ.filter fun i : ι' => p i.1 = q
    change S.card ≤ 2
    have hpow : q ^ S.card ≤ Nat.card {x : (i : ι') → ZMod (p i.1 ^ k i.1) // q • x = 0} := by
      let emb : ((i : S) → {z : ZMod (p i.1.1 ^ k i.1.1) // q • z = 0}) →
          {x : (i : ι') → ZMod (p i.1 ^ k i.1) // q • x = 0} := fun f =>
        ⟨fun i => if h : i ∈ S then (f ⟨i, h⟩).1 else 0, by
          funext i
          simp only [Pi.smul_apply, Pi.zero_apply]
          split_ifs with h
          · exact (f ⟨i, h⟩).2
          · simp⟩
      have hemb : Function.Injective emb := by
        intro f₁ f₂ heq
        funext ⟨i, hi⟩
        have := congrFun (congrArg Subtype.val heq) i
        simp only [emb, hi, dite_true] at this
        exact Subtype.ext this
      have hcard := Nat.card_le_card_of_injective emb hemb
      rw [Nat.card_pi] at hcard
      calc q ^ S.card = ∏ _i : S, q := by simp
        _ ≤ ∏ i : S, Nat.card {z : ZMod (p i.1.1 ^ k i.1.1) // q • z = 0} := by
            apply Finset.prod_le_prod'
            intro i _
            have hpi : p i.1.1 = q := (mem_filter.mp i.2).2
            rw [hpi]
            exact prime_le_card_torsion_zmod_pow hq i.1.2
        _ ≤ _ := hcard
    have hle_sq : q ^ S.card ≤ q ^ 2 := hpow.trans (hR q hq)
    by_contra hgt
    have h3 : 3 ≤ S.card := by omega
    have hq3 : q ^ 3 ≤ q ^ S.card := Nat.pow_le_pow_right hq.pos h3
    have hlt : q ^ 2 < q ^ 3 := Nat.pow_lt_pow_right hq.one_lt (by omega)
    omega
  let P : Finset ℕ := Finset.univ.image fun i : ι' => p i.1
  have hP_prime : ∀ q ∈ P, q.Prime := by
    intro q hq
    rcases mem_image.mp hq with ⟨i, _, rfl⟩
    exact hp i.1
  suffices hQ : ∀ Q : Finset ℕ, Q ⊆ P →
      ∃ d e : ℕ, 1 ≤ d ∧ 1 ≤ e ∧ d ∣ e ∧ (∀ r : ℕ, r.Prime → r ∣ e → r ∈ Q) ∧
        Nonempty (((i : {i : ι' // p i.1 ∈ Q}) → ZMod (p i.1.1 ^ k i.1.1)) ≃+ ZMod d × ZMod e) by
    obtain ⟨d, e, hd, he, hde, _, ⟨eQ⟩⟩ := hQ P Subset.rfl
    let eAll : ((i : ι') → ZMod (p i.1 ^ k i.1)) ≃+
        ((i : {i : ι' // p i.1 ∈ P}) → ZMod (p i.1.1 ^ k i.1.1)) :=
      { toFun := fun f i => f i.1
        invFun := fun g i => g ⟨i, mem_image.mpr ⟨i, mem_univ i, rfl⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    exact ⟨d, e, hd, he, hde, ⟨(eTot.trans eAll).trans eQ⟩⟩
  intro Q
  induction Q using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨1, 1, le_rfl, le_rfl, dvd_refl 1, ?_, ⟨?_⟩⟩
    · intro r hr h1
      exact absurd (Nat.le_of_dvd zero_lt_one h1) (not_le.mpr hr.one_lt)
    · exact
        { toFun := fun _ => (0, 0)
          invFun := fun _ i => False.elim (Finset.notMem_empty _ i.2)
          left_inv := fun _ => by funext i; exact False.elim (Finset.notMem_empty _ i.2)
          right_inv := fun ⟨_, _⟩ => by ext <;> exact Subsingleton.elim _ _
          map_add' := fun _ _ => by simp }
  | insert q Q hqQ ih =>
    intro hsub
    have hqP : q ∈ P := hsub (mem_insert_self q Q)
    have hq_prime : q.Prime := hP_prime q hqP
    have hQsub : Q ⊆ P := (Finset.subset_insert q Q).trans hsub
    obtain ⟨d₁, e₁, hd₁, he₁, hde₁, hfac₁, ⟨eQ⟩⟩ := ih hQsub
    let Sq := Finset.univ.filter fun i : ι' => p i.1 = q
    have hSq_le : Sq.card ≤ 2 := hle2 q hq_prime
    have hq_fiber : ∃ a b : ℕ, a ≤ b ∧
        Nonempty (((i : {i : ι' // p i.1 = q}) → ZMod (p i.1.1 ^ k i.1.1)) ≃+
          ZMod (q ^ a) × ZMod (q ^ b)) := by
      have hcard_eq : Fintype.card {i : ι' // p i.1 = q} = Sq.card := Fintype.card_subtype _
      rcases Nat.le_succ_iff.mp (hcard_eq ▸ hSq_le) with hle1 | hcard2
      · rcases Nat.le_succ_iff.mp hle1 with hcard0 | hcard1
        · have h0 : Fintype.card {i : ι' // p i.1 = q} = 0 := Nat.le_zero.mp hcard0
          have : IsEmpty {i : ι' // p i.1 = q} := Fintype.card_eq_zero_iff.mp h0
          refine ⟨0, 0, le_rfl, ⟨?_⟩⟩
          have hsub0 : Subsingleton (ZMod (q ^ 0)) := by rw [pow_zero]; infer_instance
          exact
            { toFun := fun _ => (0, 0)
              invFun := fun _ i => isEmptyElim i
              left_inv := fun _ => by funext i; exact isEmptyElim i
              right_inv := fun ⟨_, _⟩ => by ext <;> exact @Subsingleton.elim _ hsub0 _ _
              map_add' := fun _ _ => by ext <;> exact @Subsingleton.elim _ hsub0 _ _ }
        · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard1
          refine ⟨0, k i₀.1.1, Nat.zero_le _, ⟨?_⟩⟩
          have hsub0 : Subsingleton (ZMod (q ^ 0)) := by rw [pow_zero]; infer_instance
          have heq : p i₀.1.1 ^ k i₀.1.1 = q ^ k i₀.1.1 := by rw [i₀.2]
          exact
            { toFun := fun f => (0, (ZMod.ringEquivCongr heq).toAddEquiv (f i₀))
              invFun := fun z i =>
                (hi₀ i).symm ▸ (ZMod.ringEquivCongr heq).toAddEquiv.symm z.2
              left_inv := fun f => by
                funext i
                have hi := hi₀ i
                subst hi
                simp
              right_inv := fun ⟨_, _⟩ => by
                ext
                · exact @Subsingleton.elim _ hsub0 _ _
                · simp
              map_add' := fun f g => by
                ext
                · exact @Subsingleton.elim _ hsub0 _ _
                · exact map_add (ZMod.ringEquivCongr heq).toAddEquiv (f i₀) (g i₀) }
      · have hcard2' : (Finset.univ : Finset {i : ι' // p i.1 = q}).card = 2 := by
          simpa using hcard2
        obtain ⟨i₁, i₂, hne, huniv⟩ := Finset.card_eq_two.mp hcard2'
        have hall : ∀ w : {i : ι' // p i.1 = q}, w = i₁ ∨ w = i₂ := by
          intro w
          have hw : w ∈ ({i₁, i₂} : Finset _) := huniv ▸ mem_univ w
          simpa using hw
        have hswap : ∃ u v : {i : ι' // p i.1 = q}, u ≠ v ∧ (∀ w, w = u ∨ w = v) ∧
            k u.1.1 ≤ k v.1.1 := by
          rcases le_total (k i₁.1.1) (k i₂.1.1) with hle | hle
          · exact ⟨i₁, i₂, hne, hall, hle⟩
          · exact ⟨i₂, i₁, hne.symm, fun w => (hall w).symm, hle⟩
        rcases hswap with ⟨u, v, huv, huv_all, huv_le⟩
        refine ⟨k u.1.1, k v.1.1, huv_le, ⟨?_⟩⟩
        have hu : p u.1.1 ^ k u.1.1 = q ^ k u.1.1 := by rw [u.2]
        have hv : p v.1.1 ^ k v.1.1 = q ^ k v.1.1 := by rw [v.2]
        exact
          { toFun := fun f =>
              ((ZMod.ringEquivCongr hu).toAddEquiv (f u),
               (ZMod.ringEquivCongr hv).toAddEquiv (f v))
            invFun := fun z w =>
              if h : w = u then h ▸ (ZMod.ringEquivCongr hu).toAddEquiv.symm z.1
              else
                have h2 : w = v := (huv_all w).resolve_left h
                h2 ▸ (ZMod.ringEquivCongr hv).toAddEquiv.symm z.2
            left_inv := fun f => by
              funext w
              rcases huv_all w with rfl | rfl
              · simp
              · simp [huv.symm]
            right_inv := fun ⟨_, _⟩ => by
              ext
              · simp
              · simp [huv.symm]
            map_add' := fun f g => by
              ext <;> simp [map_add] }
    obtain ⟨a, b, hab, ⟨eq_fib⟩⟩ := hq_fiber
    have hcop_q_e1 : Nat.Coprime e₁ q := by
      rw [Nat.coprime_comm]
      exact hq_prime.coprime_iff_not_dvd.mpr fun h => hqQ (hfac₁ q hq_prime h)
    have hcop_e : Nat.Coprime e₁ (q ^ b) := hcop_q_e1.pow_right b
    have hcop_d : Nat.Coprime d₁ (q ^ a) :=
      (hcop_q_e1.coprime_dvd_left hde₁).pow_right a
    let eSplit : ((i : {i : ι' // p i.1 ∈ insert q Q}) → ZMod (p i.1.1 ^ k i.1.1)) ≃+
        ((i : {i : ι' // p i.1 ∈ Q}) → ZMod (p i.1.1 ^ k i.1.1)) ×
        ((i : {i : ι' // p i.1 = q}) → ZMod (p i.1.1 ^ k i.1.1)) :=
      { toFun := fun f =>
          (fun i => f ⟨i.1, mem_insert_of_mem i.2⟩,
           fun i => f ⟨i.1, mem_insert.mpr (Or.inl i.2)⟩)
        invFun := fun fg i =>
          if h : p i.1.1 = q then fg.2 ⟨i.1, h⟩
          else fg.1 ⟨i.1, (mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun f => by
          funext ⟨i, hi⟩
          dsimp
          split_ifs with h <;> rfl
        right_inv := fun ⟨f, g⟩ => by
          ext i
          · dsimp
            have hne : p i.1.1 ≠ q := fun he => hqQ (he ▸ i.2)
            simp [hne]
          · dsimp
            simp [i.2]
        map_add' := fun _ _ => rfl }
    refine ⟨d₁ * q ^ a, e₁ * q ^ b, Nat.mul_pos hd₁ (pow_pos hq_prime.pos _),
      Nat.mul_pos he₁ (pow_pos hq_prime.pos _),
      mul_dvd_mul hde₁ (Nat.pow_dvd_pow q hab), ?_, ⟨?_⟩⟩
    · intro r hr hrdvd
      rcases hr.dvd_mul.mp hrdvd with h1 | h2
      · exact mem_insert_of_mem (hfac₁ r hr h1)
      · have hrq : r ∣ q := hr.dvd_of_dvd_pow h2
        have hreq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq_prime).mp hrq
        exact mem_insert.mpr (Or.inl hreq)
    · exact (eSplit.trans (eQ.prodCongr eq_fib)).trans (zmodProdCombine hcop_d hcop_e)

lemma addEquiv_exponent_eq {G H : Type*} [AddCommGroup G] [AddCommGroup H] (e : G ≃+ H) :
    AddMonoid.exponent G = AddMonoid.exponent H := by
  apply Nat.dvd_antisymm
  · exact AddMonoidHom.exponent_dvd (f := e.symm.toAddMonoidHom) e.symm.surjective
  · exact AddMonoidHom.exponent_dvd (f := e.toAddMonoidHom) e.surjective

/-- Properties of G ≃+ ZMod d × ZMod e with 1 ≤ d, 1 ≤ e, d ∣ e -/
lemma card_and_exponent_of_zmod_prod {G : Type*} [AddCommGroup G] [Fintype G]
    {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (hde : d ∣ e) (eqv : G ≃+ ZMod d × ZMod e) :
    Fintype.card G = d * e ∧ AddMonoid.exponent G = e ∧ coExp G = d := by
  have : NeZero d := ⟨by omega⟩
  have : NeZero e := ⟨by omega⟩
  have hcard : Fintype.card G = d * e := by
    rw [Fintype.card_congr eqv.toEquiv, Fintype.card_prod, ZMod.card, ZMod.card]
  have hexp_zmod : ∀ m : ℕ, [NeZero m] → AddMonoid.exponent (ZMod m) = m := by
    intro m _
    have h1 : AddMonoid.exponent (ZMod m) ∣ m :=
      AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x => by
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have h2 : m ∣ AddMonoid.exponent (ZMod m) := by
      have hord := AddMonoid.addOrder_dvd_exponent (1 : ZMod m)
      rwa [ZMod.addOrderOf_one m] at hord
    exact Nat.dvd_antisymm h1 h2
  have hexp : AddMonoid.exponent G = e := by
    rw [addEquiv_exponent_eq eqv, AddMonoid.exponent_prod, hexp_zmod d, hexp_zmod e]
    exact Nat.lcm_eq_right hde
  have hco : coExp G = d := by
    rw [coExp, hcard, hexp, Nat.mul_div_cancel d (by omega : 0 < e)]
  exact ⟨hcard, hexp, hco⟩

lemma rankLeTwo_params {G : Type*} [AddCommGroup G] [Fintype G] (hG : HasRankLeTwo G) :
    1 ≤ coExp G ∧ 1 ≤ AddMonoid.exponent G ∧ coExp G ∣ AddMonoid.exponent G ∧
      Fintype.card G = coExp G * AddMonoid.exponent G ∧
      Nonempty (G ≃+ ZMod (coExp G) × ZMod (AddMonoid.exponent G)) := by
  obtain ⟨d, e, hd, he, hde, ⟨eqv⟩⟩ := rankLeTwo_structure G hG
  obtain ⟨hcard, hexp, hco⟩ := card_and_exponent_of_zmod_prod hd he hde eqv
  rw [hco, hexp]
  exact ⟨hd, he, hde, hcard, ⟨eqv⟩⟩

/-- For any cyclic subgroup K of G, |K| ≤ exp(G) and coExp(G) ≤ |G / K| -/
lemma card_cyclic_le_exponent {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : HasRankLeTwo G) (K : AddSubgroup G) [Fintype K] (hK : IsAddCyclic K) :
    Fintype.card K ≤ AddMonoid.exponent G := by
  obtain ⟨_, he, _, _, _⟩ := rankLeTwo_params hG
  obtain ⟨⟨g, hg⟩, hgen⟩ := hK
  have hdvd : addOrderOf g ∣ AddMonoid.exponent G := AddMonoid.addOrder_dvd_exponent g
  have hcard : Fintype.card K = addOrderOf g := by
    have hK_eq : K = AddSubgroup.zmultiples g := by
      ext x
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := hgen ⟨x, hx⟩
        exact ⟨n, congrArg Subtype.val hn⟩
      · rintro ⟨n, rfl⟩
        exact K.zsmul_mem hg n
    have he1 : Fintype.card K = Nat.card K := (Nat.card_eq_fintype_card).symm
    rw [he1, hK_eq, Nat.card_zmultiples]
  rw [hcard]
  exact Nat.le_of_dvd (by omega) hdvd

lemma coExp_le_card_quotient_of_cyclic {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : HasRankLeTwo G) (K : AddSubgroup G) [Fintype K] [Fintype (G ⧸ K)]
    (hK : IsAddCyclic K) :
    coExp G ≤ Fintype.card (G ⧸ K) := by
  obtain ⟨_, _, _, hcard, _⟩ := rankLeTwo_params hG
  have hK_le : Fintype.card K ≤ AddMonoid.exponent G := card_cyclic_le_exponent hG K hK
  have hlag : Fintype.card G = Fintype.card (G ⧸ K) * Fintype.card K := by
    simpa [Nat.card_eq_fintype_card] using AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
  have hK_pos : 0 < Fintype.card K := Fintype.card_pos_iff.mpr ⟨0⟩
  have h1 : coExp G * Fintype.card K ≤ Fintype.card (G ⧸ K) * Fintype.card K := by
    calc coExp G * Fintype.card K ≤ coExp G * AddMonoid.exponent G :=
          Nat.mul_le_mul_left _ hK_le
      _ = Fintype.card G := hcard.symm
      _ = Fintype.card (G ⧸ K) * Fintype.card K := hlag
  exact Nat.le_of_mul_le_mul_right h1 hK_pos

/-- Quotient by an element of order 2 when coExp G >= 3 is still non-cyclic (coExp >= 2) -/
lemma coExp_quot_order_two_ge_two {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : HasRankLeTwo G) (hco : 3 ≤ coExp G) (g : G) (hg : addOrderOf g = 2)
    [Fintype (G ⧸ AddSubgroup.zmultiples g)] :
    2 ≤ coExp (G ⧸ AddSubgroup.zmultiples g) := by
  let K := AddSubgroup.zmultiples g
  have hGq : HasRankLeTwo (G ⧸ K) := hasRankLeTwo_quotient hG K
  obtain ⟨_, he, _, hcardG, _⟩ := rankLeTwo_params hG
  obtain ⟨hdq, _, _, hcardQ, _⟩ := rankLeTwo_params hGq
  have hK_card : Nat.card K = 2 := by rw [Nat.card_zmultiples, hg]
  have hlag : Fintype.card G = Fintype.card (G ⧸ K) * 2 := by
    have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
    rw [hK_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    exact h
  have hexp_le : AddMonoid.exponent (G ⧸ K) ≤ AddMonoid.exponent G := by
    have hdvd : AddMonoid.exponent (G ⧸ K) ∣ AddMonoid.exponent G :=
      AddMonoidHom.exponent_dvd (QuotientAddGroup.mk'_surjective K)
    exact Nat.le_of_dvd (by omega) hdvd
  change 2 ≤ coExp (G ⧸ K)
  by_contra hlt
  have hq1 : coExp (G ⧸ K) = 1 := by omega
  rw [hq1, one_mul] at hcardQ
  have h1 : 3 * AddMonoid.exponent G ≤ Fintype.card G := by
    rw [hcardG]; exact Nat.mul_le_mul_right _ hco
  have h2 : Fintype.card G ≤ 2 * AddMonoid.exponent G := by
    rw [hlag, hcardQ, mul_comm]; exact Nat.mul_le_mul_left 2 hexp_le
  omega

/-! ### Section 3: Davenport constant D(ZMod d x ZMod e) <= d + e - 1 -/

section Davenport

private noncomputable def cwPoly {p : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ZMod p) :
    MvPolynomial s (ZMod p) :=
  ∑ i : s, MvPolynomial.C (c i.1) * MvPolynomial.X i ^ (p - 1)

private lemma totalDegree_cwPoly {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (c : ι → ZMod p) : (cwPoly s c).totalDegree ≤ p - 1 := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  calc (MvPolynomial.C (c i.1) * MvPolynomial.X i ^ (p - 1)).totalDegree
      ≤ (MvPolynomial.C (c i.1)).totalDegree + (MvPolynomial.X i ^ (p - 1)).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 0 + (p - 1) := by
        rw [MvPolynomial.totalDegree_C]
        exact Nat.add_le_add_left (MvPolynomial.totalDegree_X_pow _ _).le 0
    _ = p - 1 := zero_add _

private lemma eval_cwPoly_zero {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι)
    (c : ι → ZMod p) : MvPolynomial.eval 0 (cwPoly s c) = 0 := by
  simp [cwPoly, map_sum, map_pow, hp.one_lt, tsub_eq_zero_iff_le]

private lemma eval_cwPoly {p : ℕ} [Fact p.Prime] {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ι → ZMod p) (x : s → ZMod p) :
    MvPolynomial.eval x (cwPoly s c) = ∑ i ∈ Finset.univ.filter (fun i : s => x i ≠ 0), c i.1 := by
  classical
  have : NeZero p := inferInstance
  simp only [cwPoly, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    ZMod.pow_card_sub_one, mul_ite, mul_zero, mul_one]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Chevalley-Warning: D(ZMod p x ZMod p) <= 2p - 1 for prime p -/
lemma davenport_zmod_prime_sq {p : ℕ} (hp : p.Prime) {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (a : ι → ZMod p × ZMod p) (hs : s.card = 2 * p - 1) :
    ∃ t ⊆ s, t.Nonempty ∧ ∑ i ∈ t, a i = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let g₁ := cwPoly s (fun i => (a i).1)
  let g₂ := cwPoly s (fun i => (a i).2)
  set N := Fintype.card {x : s → ZMod p // MvPolynomial.eval x g₁ = 0 ∧ MvPolynomial.eval x g₂ = 0}
  let zero_sol : {x : s → ZMod p // MvPolynomial.eval x g₁ = 0 ∧ MvPolynomial.eval x g₂ = 0} :=
    ⟨0, eval_cwPoly_zero hp s _, eval_cwPoly_zero hp s _⟩
  have hN₀ : 0 < N := @Fintype.card_pos _ _ ⟨zero_sol⟩
  have hdeg : g₁.totalDegree + g₂.totalDegree < Fintype.card s := by
    have hcard : Fintype.card s = 2 * p - 1 := by simp [hs]
    have h1 : g₁.totalDegree ≤ p - 1 := totalDegree_cwPoly s (fun i => (a i).1)
    have h2 : g₂.totalDegree ≤ p - 1 := totalDegree_cwPoly s (fun i => (a i).2)
    have hp2 := hp.two_le
    omega
  have hpN : p ∣ N := char_dvd_card_solutions_of_add_lt p hdeg
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card
    (hp.one_lt.trans_le (Nat.le_of_dvd hN₀ hpN)) zero_sol
  let F := Finset.univ.filter fun i : s => x.1 i ≠ 0
  let t : Finset ι := F.image Subtype.val
  refine ⟨t, ?_, ?_, ?_⟩
  · intro y hy; rcases mem_image.mp hy with ⟨i, _, rfl⟩; exact i.2
  · have hne : ∃ i : s, x.1 i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (Subtype.ext (funext hall))
    rcases hne with ⟨i, hi⟩
    exact ⟨i.1, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩⟩
  · have h0 := x.2.1
    have h1 := x.2.2
    rw [eval_cwPoly] at h0 h1
    ext
    · simp only [Prod.fst_sum, Prod.fst_zero, t]
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      exact h0
    · simp only [Prod.snd_sum, Prod.snd_zero, t]
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      exact h1

private noncomputable def etaFin3 {p : ℕ} {ι : Type*} (s₀ : Finset ι)
    (a : ι → ZMod p × ZMod p) (j : Fin 3) : MvPolynomial s₀ (ZMod p) :=
  match j with
  | ⟨0, _⟩ => cwPoly s₀ (fun i => (a i).1)
  | ⟨1, _⟩ => cwPoly s₀ (fun i => (a i).2)
  | ⟨2, _⟩ => cwPoly s₀ (fun _ => 1)

/-- Chevalley-Warning + splitting: eta(ZMod p x ZMod p) <= 3p - 2 for prime p -/
lemma eta_zmod_prime_sq {p : ℕ} (hp : p.Prime) {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (a : ι → ZMod p × ZMod p) (hs : 3 * p - 2 ≤ s.card) :
    ∃ t ⊆ s, t.Nonempty ∧ t.card ≤ p ∧ ∑ i ∈ t, a i = 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨s₀, hs₀s, hs₀card⟩ := Finset.exists_subset_card_eq hs
  let f := etaFin3 s₀ a
  have hsum_deg : ∑ j ∈ (Finset.univ : Finset (Fin 3)), (f j).totalDegree < Fintype.card s₀ := by
    have hcard : Fintype.card s₀ = 3 * p - 2 := by simp [hs₀card]
    rw [hcard, Fin.sum_univ_three]
    have h0 : (f 0).totalDegree ≤ p - 1 := totalDegree_cwPoly s₀ (fun i => (a i).1)
    have h1 : (f 1).totalDegree ≤ p - 1 := totalDegree_cwPoly s₀ (fun i => (a i).2)
    have h2 : (f 2).totalDegree ≤ p - 1 := totalDegree_cwPoly s₀ (fun _ => 1)
    have hp2 := hp.two_le
    omega
  have hpN_raw := char_dvd_card_solutions_of_sum_lt (s := Finset.univ) (f := f) p hsum_deg
  let zero_sol : {x : s₀ → ZMod p // ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      MvPolynomial.eval x (f j) = 0} :=
    ⟨0, fun j _ => by
      fin_cases j
      · exact eval_cwPoly_zero hp s₀ (fun i => (a i).1)
      · exact eval_cwPoly_zero hp s₀ (fun i => (a i).2)
      · exact eval_cwPoly_zero hp s₀ (fun _ => 1)⟩
  have hN₀ : 0 < Fintype.card {x : s₀ → ZMod p // ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      MvPolynomial.eval x (f j) = 0} := @Fintype.card_pos _ _ ⟨zero_sol⟩
  have hpN : p ∣ Fintype.card {x : s₀ → ZMod p // ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      MvPolynomial.eval x (f j) = 0} := by
    convert hpN_raw
  obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card
    (hp.one_lt.trans_le (Nat.le_of_dvd hN₀ hpN)) zero_sol
  let F := Finset.univ.filter fun i : s₀ => x.1 i ≠ 0
  let t : Finset ι := F.image Subtype.val
  have ht_sub : t ⊆ s₀ := by
    intro y hy; rcases mem_image.mp hy with ⟨i, _, rfl⟩; exact i.2
  have ht_ne : t.Nonempty := by
    have hne : ∃ i : s₀, x.1 i ≠ 0 := by
      by_contra hall; push Not at hall; exact hx (Subtype.ext (funext hall))
    rcases hne with ⟨i, hi⟩
    exact ⟨i.1, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩⟩
  have ht_card : t.card = F.card := Finset.card_image_of_injective F Subtype.val_injective
  have ht_sum : ∑ i ∈ t, a i = 0 := by
    have h0 : MvPolynomial.eval x.1 (cwPoly s₀ (fun i => (a i).1)) = 0 := x.2 0 (mem_univ _)
    have h1 : MvPolynomial.eval x.1 (cwPoly s₀ (fun i => (a i).2)) = 0 := x.2 1 (mem_univ _)
    rw [eval_cwPoly] at h0 h1
    ext
    · simp only [Prod.fst_sum, Prod.fst_zero, t]
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      exact h0
    · simp only [Prod.snd_sum, Prod.snd_zero, t]
      rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      exact h1
  have hp_dvd_card : p ∣ t.card := by
    rw [ht_card, ← CharP.cast_eq_zero_iff (ZMod p)]
    have h2 : MvPolynomial.eval x.1 (cwPoly s₀ (fun _ => (1 : ZMod p))) = 0 := x.2 2 (mem_univ _)
    rw [eval_cwPoly] at h2
    simpa [F] using h2
  have ht_le : t.card ≤ 3 * p - 2 := (Finset.card_le_card ht_sub).trans hs₀card.le
  rcases hp_dvd_card with ⟨m, hm⟩
  have hm_pos : 1 ≤ m := by
    have h1 := ht_ne.card_pos
    by_contra hm0
    have hm0' : m = 0 := by omega
    rw [hm0', mul_zero] at hm
    omega
  have hm_le : m ≤ 2 := by
    by_contra hm3
    have h3m : 3 ≤ m := by omega
    have hmul : 3 * p ≤ p * m := by nlinarith
    have hp2 := hp.two_le
    omega
  rcases Nat.le_succ_iff.mp hm_le with hm1 | hm2
  · have : m = 1 := by omega
    refine ⟨t, ht_sub.trans hs₀s, ht_ne, ?_, ht_sum⟩
    rw [hm, this, mul_one]
  · have hcard2p : t.card = 2 * p := by rw [hm, hm2, mul_comm]
    rcases ht_ne with ⟨u, hu⟩
    have herase_card : (t.erase u).card = 2 * p - 1 := by
      rw [Finset.card_erase_of_mem hu, hcard2p]
    obtain ⟨t₁, ht₁_sub, ht₁_ne, ht₁_sum⟩ := davenport_zmod_prime_sq hp a herase_card
    have ht₁_t : t₁ ⊆ t := ht₁_sub.trans (Finset.erase_subset u t)
    have ht₂_ne : (t \ t₁).Nonempty :=
      ⟨u, mem_sdiff.mpr ⟨hu, fun h => (Finset.notMem_erase u t) (ht₁_sub h)⟩⟩
    have ht₂_sum : ∑ i ∈ t \ t₁, a i = 0 := by
      have h1 := Finset.sum_sdiff ht₁_t (f := a)
      rw [ht₁_sum, ht_sum, add_zero] at h1
      exact h1
    have hcards : t₁.card + (t \ t₁).card = 2 * p := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card ht₁_t, hcard2p]
    by_cases hle : t₁.card ≤ p
    · exact ⟨t₁, ht₁_t.trans (ht_sub.trans hs₀s), ht₁_ne, hle, ht₁_sum⟩
    · refine ⟨t \ t₁, (Finset.sdiff_subset.trans ht_sub).trans hs₀s, ht₂_ne, ?_, ht₂_sum⟩
      omega

/-- Davenport constant of ZMod d x ZMod e (with d | e) is at most d + e - 1 -/
theorem davenport_zmod_prod : ∀ d e : ℕ, 1 ≤ d → 1 ≤ e → d ∣ e →
    ∀ {ι : Type*} [DecidableEq ι] {s : Finset ι} (a : ι → ZMod d × ZMod e),
      d + e - 1 ≤ s.card → ∃ t ⊆ s, t.Nonempty ∧ ∑ i ∈ t, a i = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro e hd he hde ι _ s a hs
    by_cases hd1 : d = 1
    · subst hd1
      have : NeZero e := ⟨by omega⟩
      by_contra hnone
      push Not at hnone
      have h0 : 0 ∉ subseqSumsOn s a := by
        rw [mem_subseqSumsOn_iff]
        rintro ⟨t, hts, hne, hsum⟩
        exact hnone t hts hne hsum
      have hle := card_subseqSumsOn_ge_card s a h0
      have hlt : (subseqSumsOn s a).card < Fintype.card (ZMod 1 × ZMod e) := by
        have hsub : subseqSumsOn s a ⊆ Finset.univ.erase 0 := by
          intro x hx; exact mem_erase.mpr ⟨fun h => h0 (h ▸ hx), mem_univ x⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ] at hc
        have hpos : 0 < Fintype.card (ZMod 1 × ZMod e) := Fintype.card_pos_iff.mpr ⟨0⟩
        omega
      have hcard : Fintype.card (ZMod 1 × ZMod e) = e := by simp
      omega
    · have hd2 : 2 ≤ d := by omega
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
      rcases hpd with ⟨d', hd_eq⟩
      have hpe : p ∣ e := dvd_trans ⟨d', hd_eq⟩ hde
      rcases hpe with ⟨e', he_eq⟩
      have hd'_pos : 1 ≤ d' := by
        by_contra h; have : d' = 0 := by omega
        rw [this, mul_zero] at hd_eq; omega
      have he'_pos : 1 ≤ e' := by
        by_contra h; have : e' = 0 := by omega
        rw [this, mul_zero] at he_eq; omega
      have hd'e' : d' ∣ e' := by
        rw [hd_eq, he_eq] at hde
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hde
      have hd'_lt : d' < d := by
        have hp2 := hp.two_le
        nlinarith
      let φ₁ : ZMod d →+ ZMod p := (ZMod.castHom ⟨d', hd_eq⟩ (ZMod p)).toAddMonoidHom
      let φ₂ : ZMod e →+ ZMod p := (ZMod.castHom ⟨e', he_eq⟩ (ZMod p)).toAddMonoidHom
      let φ : ZMod d × ZMod e →+ ZMod p × ZMod p := φ₁.prodMap φ₂
      let r := d' + e' - 1
      have hpull : ∀ m ≤ r - 1, ∃ 𝒜 : Finset (Finset ι), 𝒜.card = m ∧
          (𝒜 : Set (Finset ι)).Pairwise Disjoint ∧
          ∀ t ∈ 𝒜, t ⊆ s ∧ t.Nonempty ∧ t.card ≤ p ∧ φ (∑ i ∈ t, a i) = 0 := by
        intro m
        induction m with
        | zero => intro _; exact ⟨∅, by simp⟩
        | succ m ihm =>
          intro hm
          obtain ⟨𝒜, h𝒜c, h𝒜d, h𝒜⟩ := ihm (Nat.le_of_succ_le hm)
          have hrem : 3 * p - 2 ≤ (s \ 𝒜.biUnion id).card := by
            have hbi : (𝒜.biUnion id).card ≤ m * p := by
              calc (𝒜.biUnion id).card ≤ ∑ t ∈ 𝒜, t.card := Finset.card_biUnion_le
                _ ≤ ∑ _t ∈ 𝒜, p := Finset.sum_le_sum fun t ht => (h𝒜 t ht).2.2.1
                _ = m * p := by simp [h𝒜c]
            have hle_sdiff : s.card - (𝒜.biUnion id).card ≤ (s \ 𝒜.biUnion id).card :=
              Finset.le_card_sdiff _ _
            have hlen : p * (d' + e') - 1 ≤ s.card := by
              rw [mul_add, ← hd_eq, ← he_eq]; exact hs
            have hp2 := hp.two_le
            have h3 : 3 ≤ d' + e' - m := by omega
            have hmul : 3 * p ≤ (d' + e' - m) * p := Nat.mul_le_mul_right p h3
            have hsub_mul : (d' + e' - m) * p = p * (d' + e') - m * p := by
              rw [Nat.sub_mul, mul_comm (d' + e') p]
            omega
          obtain ⟨t₀, ht₀_sub, ht₀_ne, ht₀_le, ht₀_sum⟩ := eta_zmod_prime_sq hp (φ ∘ a) hrem
          have ht₀_notMem : t₀ ∉ 𝒜 := by
            intro hmem
            rcases ht₀_ne with ⟨x, hx⟩
            have hx1 : x ∉ 𝒜.biUnion id := (mem_sdiff.mp (ht₀_sub hx)).2
            exact hx1 (mem_biUnion.mpr ⟨t₀, hmem, hx⟩)
          refine ⟨𝒜.cons t₀ ht₀_notMem, by rw [card_cons, h𝒜c], ?_, ?_⟩
          · simp only [cons_eq_insert, coe_insert, Set.pairwise_insert_of_symm, mem_coe, ne_eq]
            exact ⟨h𝒜d, fun t ht _ =>
              Finset.sdiff_disjoint.mono ht₀_sub (Finset.subset_biUnion_of_mem id ht)⟩
          · simp only [cons_eq_insert, mem_insert, forall_eq_or_imp]
            refine ⟨⟨ht₀_sub.trans Finset.sdiff_subset, ht₀_ne, ht₀_le, ?_⟩, h𝒜⟩
            simpa [map_sum] using ht₀_sum
      obtain ⟨𝒜, h𝒜c, h𝒜d, h𝒜⟩ := hpull (r - 1) le_rfl
      have hrem_last : 2 * p - 1 ≤ (s \ 𝒜.biUnion id).card := by
        have hbi : (𝒜.biUnion id).card ≤ (r - 1) * p := by
          calc (𝒜.biUnion id).card ≤ ∑ t ∈ 𝒜, t.card := Finset.card_biUnion_le
            _ ≤ ∑ _t ∈ 𝒜, p := Finset.sum_le_sum fun t ht => (h𝒜 t ht).2.2.1
            _ = (r - 1) * p := by simp [h𝒜c]
        have hle_sdiff : s.card - (𝒜.biUnion id).card ≤ (s \ 𝒜.biUnion id).card :=
          Finset.le_card_sdiff _ _
        have hlen : p * (d' + e') - 1 ≤ s.card := by
          rw [mul_add, ← hd_eq, ← he_eq]; exact hs
        have hsub_mul : (d' + e' - (r - 1)) * p = p * (d' + e') - (r - 1) * p := by
          rw [Nat.sub_mul, mul_comm (d' + e') p]
        have h2 : d' + e' - (r - 1) = 2 := by omega
        rw [h2] at hsub_mul
        omega
      obtain ⟨s_last, hs_last_sub, hs_last_card⟩ := Finset.exists_subset_card_eq hrem_last
      obtain ⟨t_last, ht_last_sub, ht_last_ne, ht_last_sum⟩ :=
        davenport_zmod_prime_sq hp (φ ∘ a) hs_last_card
      have ht_last_sdiff : t_last ⊆ s \ 𝒜.biUnion id := ht_last_sub.trans hs_last_sub
      have ht_last_notMem : t_last ∉ 𝒜 := by
        intro hmem
        rcases ht_last_ne with ⟨x, hx⟩
        exact (mem_sdiff.mp (ht_last_sdiff hx)).2 (mem_biUnion.mpr ⟨t_last, hmem, hx⟩)
      let ℬ : Finset (Finset ι) := 𝒜.cons t_last ht_last_notMem
      have hℬ_card : ℬ.card = d' + e' - 1 := by
        rw [card_cons, h𝒜c]; omega
      have hℬ_disj : (ℬ : Set (Finset ι)).Pairwise Disjoint := by
        simp only [ℬ, cons_eq_insert, coe_insert, Set.pairwise_insert_of_symm, mem_coe, ne_eq]
        exact ⟨h𝒜d, fun t ht _ =>
          Finset.sdiff_disjoint.mono ht_last_sdiff (Finset.subset_biUnion_of_mem id ht)⟩
      have hℬ_prop : ∀ t ∈ ℬ, t ⊆ s ∧ t.Nonempty ∧ φ (∑ i ∈ t, a i) = 0 := by
        intro t ht
        simp only [ℬ, cons_eq_insert, mem_insert] at ht
        rcases ht with rfl | ht
        · exact ⟨ht_last_sdiff.trans Finset.sdiff_subset, ht_last_ne,
            by simpa [map_sum] using ht_last_sum⟩
        · exact ⟨(h𝒜 t ht).1, (h𝒜 t ht).2.1, (h𝒜 t ht).2.2.2⟩
      have : NeZero d := ⟨by omega⟩
      have : NeZero e := ⟨by omega⟩
      have : NeZero d' := ⟨by omega⟩
      have : NeZero e' := ⟨by omega⟩
      let lift1 : ZMod d' →+ ZMod d :=
        { toFun := fun x => ((p * x.val : ℕ) : ZMod d)
          map_zero' := by simp
          map_add' := fun x y => by
            have h1 : (x + y).val = (x.val + y.val) % d' := ZMod.val_add x y
            rw [h1, ← Nat.cast_add, ← mul_add]
            rw [ZMod.natCast_eq_natCast_iff']
            have hmod : p * ((x.val + y.val) % d') % (p * d') = p * (x.val + y.val) % (p * d') := by
              rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
            rw [hd_eq]
            exact hmod }
      let lift2 : ZMod e' →+ ZMod e :=
        { toFun := fun x => ((p * x.val : ℕ) : ZMod e)
          map_zero' := by simp
          map_add' := fun x y => by
            have h1 : (x + y).val = (x.val + y.val) % e' := ZMod.val_add x y
            rw [h1, ← Nat.cast_add, ← mul_add]
            rw [ZMod.natCast_eq_natCast_iff']
            have hmod : p * ((x.val + y.val) % e') % (p * e') = p * (x.val + y.val) % (p * e') := by
              rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
            rw [he_eq]
            exact hmod }
      let lift : ZMod d' × ZMod e' →+ ZMod d × ZMod e := lift1.prodMap lift2
      have hsurj_ker : ∀ z : ZMod d × ZMod e, φ z = 0 → ∃ w : ZMod d' × ZMod e', lift w = z := by
        rintro ⟨z₁, z₂⟩ hz
        have hz1 : φ₁ z₁ = 0 := congrArg Prod.fst hz
        have hz2 : φ₂ z₂ = 0 := congrArg Prod.snd hz
        have hpz1 : p ∣ z₁.val := by
          rw [← ZMod.natCast_eq_zero_iff]
          have hcast : ((z₁.val : ℕ) : ZMod p) = φ₁ z₁ := by
            have := map_natCast (ZMod.castHom ⟨d', hd_eq⟩ (ZMod p)) z₁.val
            rw [ZMod.natCast_zmod_val] at this
            exact this.symm
          rw [hcast, hz1]
        have hpz2 : p ∣ z₂.val := by
          rw [← ZMod.natCast_eq_zero_iff]
          have hcast : ((z₂.val : ℕ) : ZMod p) = φ₂ z₂ := by
            have := map_natCast (ZMod.castHom ⟨e', he_eq⟩ (ZMod p)) z₂.val
            rw [ZMod.natCast_zmod_val] at this
            exact this.symm
          rw [hcast, hz2]
        rcases hpz1 with ⟨q₁, hq₁⟩
        rcases hpz2 with ⟨q₂, hq₂⟩
        have hq1_lt : q₁ < d' := by
          have := ZMod.val_lt z₁; rw [hq₁, hd_eq] at this
          exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
        have hq2_lt : q₂ < e' := by
          have := ZMod.val_lt z₂; rw [hq₂, he_eq] at this
          exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
        refine ⟨((q₁ : ZMod d'), (q₂ : ZMod e')), ?_⟩
        ext
        · change ((p * ((q₁ : ZMod d').val) : ℕ) : ZMod d) = z₁
          rw [ZMod.val_natCast_of_lt hq1_lt, ← hq₁, ZMod.natCast_zmod_val]
        · change ((p * ((q₂ : ZMod e').val) : ℕ) : ZMod e) = z₂
          rw [ZMod.val_natCast_of_lt hq2_lt, ← hq₂, ZMod.natCast_zmod_val]
      let b : Finset ι → ZMod d' × ZMod e' := fun t =>
        if h : φ (∑ i ∈ t, a i) = 0 then (hsurj_ker _ h).choose else 0
      have hb_spec : ∀ t ∈ ℬ, lift (b t) = ∑ i ∈ t, a i := by
        intro t ht
        have h0 := (hℬ_prop t ht).2.2
        simp only [b, h0, dite_true]
        exact (hsurj_ker _ h0).choose_spec
      obtain ⟨𝒞, h𝒞_sub, h𝒞_ne, h𝒞_sum⟩ :=
        ih d' hd'_lt e' hd'_pos he'_pos hd'e' b (le_of_eq hℬ_card.symm)
      refine ⟨𝒞.biUnion (fun x => x), ?_, ?_, ?_⟩
      · exact Finset.biUnion_subset.mpr fun t ht => (hℬ_prop t (h𝒞_sub ht)).1
      · rcases h𝒞_ne with ⟨t, ht⟩
        rcases (hℬ_prop t (h𝒞_sub ht)).2.1 with ⟨x, hx⟩
        exact ⟨x, mem_biUnion.mpr ⟨t, ht, hx⟩⟩
      · rw [Finset.sum_biUnion (hℬ_disj.mono h𝒞_sub)]
        calc ∑ t ∈ 𝒞, ∑ i ∈ t, a i = ∑ t ∈ 𝒞, lift (b t) :=
              Finset.sum_congr rfl fun t ht => (hb_spec t (h𝒞_sub ht)).symm
          _ = lift (∑ t ∈ 𝒞, b t) := (map_sum lift b 𝒞).symm
          _ = lift 0 := by rw [h𝒞_sum]
          _ = 0 := map_zero lift

lemma davenport_rankLeTwo {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : HasRankLeTwo G) {k : ℕ} (a : Fin k → G) (h0 : 0 ∉ subseqSums a) :
    k + 1 < coExp G + AddMonoid.exponent G := by
  obtain ⟨hd, he, hde, _, ⟨eqv⟩⟩ := rankLeTwo_params hG
  by_contra hge
  have hle : coExp G + AddMonoid.exponent G - 1 ≤ (Finset.univ : Finset (Fin k)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨t, _, hne, hsum⟩ := davenport_zmod_prod (coExp G) (AddMonoid.exponent G) hd he hde
    (eqv ∘ a) hle
  have h0' : 0 ∈ subseqSums (eqv ∘ a) := (mem_subseqSums_iff _ 0).mpr ⟨t, hne, hsum⟩
  exact (zero_notMem_subseqSums_comp_addEquiv eqv a).mpr h0 h0'

end Davenport

/-! ### Section 4: Pixton-Yuan Boundary Lemmas (Lemmas 2.7, 2.8, 2.9) -/

section Boundary

/-- Lemma 2.7 (Pixton Lemma 4.3): For generating X ⊆ G \ {0} and nonempty proper A ⊂ G,
    |X| ≤ ∑_{x ∈ X} |(x +ᵥ A) \ A|. -/
lemma sum_card_vadd_sdiff_ge {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X A : Finset G) (h0 : 0 ∉ X) (hgen : AddSubgroup.closure (X : Set G) = ⊤)
    (hne : A.Nonempty) (hproper : A ≠ Finset.univ) :
    X.card ≤ ∑ x ∈ X, ((x +ᵥ A) \ A).card := by
  classical
  let H : AddSubgroup G :=
    { carrier := {g : G | g +ᵥ A = A}
      zero_mem' := zero_vadd G A
      add_mem' := fun {g₁ g₂} h₁ h₂ => by
        change (g₁ + g₂) +ᵥ A = A
        rw [add_vadd, h₂, h₁]
      neg_mem' := fun {g} hg => by
        change (-g) +ᵥ A = A
        calc (-g) +ᵥ A = (-g) +ᵥ (g +ᵥ A) := by rw [hg]
          _ = ((-g) + g) +ᵥ A := (add_vadd _ _ _).symm
          _ = A := by rw [neg_add_cancel, zero_vadd] }
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    rcases hne with ⟨a, ha⟩
    have hex : ∃ b : G, b ∉ A := by
      by_contra hall
      push Not at hall
      exact hproper (Finset.eq_univ_iff_forall.mpr hall)
    rcases hex with ⟨b, hb⟩
    have hmem : b - a ∈ H := htop ▸ trivial
    have hstab : (b - a) +ᵥ A = A := hmem
    have hbA : b ∈ (b - a) +ᵥ A := by
      rw [Finset.mem_vadd_finset]
      exact ⟨a, ha, by simp [vadd_eq_add]⟩
    rw [hstab] at hbA
    exact hb hbA
  let Xout := X.filter (fun x => x ∉ H)
  let Xin := X.filter (fun x => x ∈ H)
  have hXout_ne : Xout.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub : (X : Set G) ⊆ (H : Set G) := by
      intro x hx
      by_contra hxH
      have : x ∈ Xout := mem_filter.mpr ⟨hx, hxH⟩
      rw [hemp] at this
      exact Finset.notMem_empty _ this
    have htop_le : (⊤ : AddSubgroup G) ≤ H := by
      rw [← hgen]
      exact (AddSubgroup.closure_le H).mpr hsub
    exact hH_ne_top (top_unique htop_le)
  have hXin_le : Xin.card ≤ Fintype.card H - 1 := by
    let Hfin : Finset G := Finset.univ.filter (fun g : G => g ∈ H)
    have hHcard : Fintype.card H = Hfin.card := Fintype.card_subtype _
    have hsub : Xin ⊆ Hfin.erase 0 := by
      intro x hx
      rcases mem_filter.mp hx with ⟨hxX, hxH⟩
      exact mem_erase.mpr ⟨fun he => h0 (he ▸ hxX), mem_filter.mpr ⟨mem_univ _, hxH⟩⟩
    have h0H : (0 : G) ∈ Hfin := mem_filter.mpr ⟨mem_univ _, H.zero_mem⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem h0H, ← hHcard] at hc
    exact hc
  have hbound_out : ∀ x ∈ Xout, Fintype.card H ≤ ((x +ᵥ A) \ A).card := by
    intro x hx
    have hxH : x ∉ H := (mem_filter.mp hx).2
    have hdiff_ne : ((x +ᵥ A) \ A).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
      have heq : x +ᵥ A = A :=
        Finset.eq_of_subset_of_card_le hemp (by rw [Finset.card_vadd_finset])
      exact hxH heq
    rcases hdiff_ne with ⟨y₀, hy₀⟩
    rcases mem_sdiff.mp hy₀ with ⟨hy₀1, hy₀2⟩
    let emb : H → G := fun h => h.1 + y₀
    have hemb_inj : Function.Injective emb := fun h₁ h₂ heq =>
      Subtype.ext (add_right_cancel heq)
    have hemb_mem : ∀ h : H, emb h ∈ (x +ᵥ A) \ A := by
      intro h
      have hh : h.1 +ᵥ A = A := h.2
      refine mem_sdiff.mpr ⟨?_, ?_⟩
      · rcases Finset.mem_vadd_finset.mp hy₀1 with ⟨a, ha, rfl⟩
        rw [Finset.mem_vadd_finset]
        have ha' : h.1 + a ∈ A := by
          rw [← hh, Finset.mem_vadd_finset]
          exact ⟨a, ha, rfl⟩
        refine ⟨h.1 + a, ha', ?_⟩
        simp only [emb, vadd_eq_add]; abel
      · intro hyA
        have hneg : (-h.1) +ᵥ A = A := H.neg_mem h.2
        have : y₀ ∈ (-h.1) +ᵥ A := by
          rw [Finset.mem_vadd_finset]
          exact ⟨h.1 + y₀, hyA, by simp [vadd_eq_add]⟩
        rw [hneg] at this
        exact hy₀2 this
    calc Fintype.card H = (Finset.univ.image emb).card := by
            rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ]
      _ ≤ ((x +ᵥ A) \ A).card := Finset.card_le_card (by
            intro z hz; rcases mem_image.mp hz with ⟨h, _, rfl⟩; exact hemb_mem h)
  have hsum : Xout.card * Fintype.card H ≤ ∑ x ∈ X, ((x +ᵥ A) \ A).card := by
    calc Xout.card * Fintype.card H = ∑ _x ∈ Xout, Fintype.card H := by simp
      _ ≤ ∑ x ∈ Xout, ((x +ᵥ A) \ A).card := Finset.sum_le_sum hbound_out
      _ ≤ ∑ x ∈ X, ((x +ᵥ A) \ A).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ X)
  have hpart : Xout.card + Xin.card = X.card := by
    rw [add_comm]
    exact Finset.card_filter_add_card_filter_not (s := X) (p := fun x => x ∈ H)
  have hXout_pos : 1 ≤ Xout.card := hXout_ne.card_pos
  have hH_pos : 1 ≤ Fintype.card H := Fintype.card_pos_iff.mpr ⟨0⟩
  have hXin_lt : Xin.card + 1 ≤ Fintype.card H := by omega
  nlinarith

/-- Lemma 2.8 (Pixton Lemma 4.4): Layer-cake sum bound for f : G → ℕ -/
lemma sum_natSub_ge {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (X : Finset G) (h0 : 0 ∉ X) (hgen : AddSubgroup.closure (X : Set G) = ⊤)
    (f : G → ℕ) (g_min g_max : G) :
    (f g_max - f g_min) * X.card ≤ ∑ x ∈ X, ∑ g : G, (f (g + x) - f g) := by
  classical
  let T := Finset.Ioc (f g_min) (f g_max)
  have hT_card : T.card = f g_max - f g_min := Nat.card_Ioc (f g_min) (f g_max)
  have hstep : ∀ t ∈ T, X.card ≤ ∑ x ∈ X,
      (Finset.univ.filter fun g : G => t ≤ f (g + x) ∧ ¬ t ≤ f g).card := by
    intro t ht
    rcases Finset.mem_Ioc.mp ht with ⟨hgt, hle⟩
    let At := Finset.univ.filter fun g : G => t ≤ f g
    have hne : At.Nonempty := ⟨g_max, mem_filter.mpr ⟨mem_univ _, hle⟩⟩
    have hprop : At ≠ Finset.univ := by
      intro heq
      have : g_min ∈ At := heq ▸ mem_univ g_min
      have := (mem_filter.mp this).2
      omega
    have h27 := sum_card_vadd_sdiff_ge X At h0 hgen hne hprop
    refine h27.trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro x _
    rw [card_vadd_sdiff_neg_eq]
    congr 1
    ext g
    simp only [mem_sdiff, Finset.mem_vadd_finset, At, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hng⟩
      refine ⟨?_, hng⟩
      simpa [vadd_eq_add] using hy
    · rintro ⟨h1, h2⟩
      exact ⟨⟨g + x, h1, by simp [vadd_eq_add]⟩, h2⟩
  calc (f g_max - f g_min) * X.card
      = ∑ _t ∈ T, X.card := by simp [hT_card]
    _ ≤ ∑ t ∈ T, ∑ x ∈ X, (Finset.univ.filter fun g : G => t ≤ f (g + x) ∧ ¬ t ≤ f g).card :=
        Finset.sum_le_sum hstep
    _ = ∑ x ∈ X, ∑ t ∈ T, ∑ g : G, if (t ≤ f (g + x) ∧ ¬ t ≤ f g) then 1 else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.card_filter]
    _ = ∑ x ∈ X, ∑ g : G, ∑ t ∈ T, if (t ≤ f (g + x) ∧ ¬ t ≤ f g) then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
    _ ≤ ∑ x ∈ X, ∑ g : G, (f (g + x) - f g) := by
        apply Finset.sum_le_sum; intro x _
        apply Finset.sum_le_sum; intro g _
        rw [← Finset.card_filter]
        have hsub : T.filter (fun t => t ≤ f (g + x) ∧ ¬ t ≤ f g) ⊆
            Finset.Ioc (f g) (f (g + x)) := by
          intro t ht
          rcases mem_filter.mp ht with ⟨_, h1, h2⟩
          exact Finset.mem_Ioc.mpr ⟨by omega, h1⟩
        exact (Finset.card_le_card hsub).trans (le_of_eq (Nat.card_Ioc _ _))

/-- Complement preserves |(x +ᵥ A) \ A| -/
lemma card_vadd_sdiff_compl {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (x : G) :
    ((x +ᵥ (Finset.univ \ A)) \ (Finset.univ \ A)).card = ((x +ᵥ A) \ A).card := by
  have heq : (x +ᵥ (Finset.univ \ A)) \ (Finset.univ \ A) = A \ (x +ᵥ A) := by
    ext y
    simp only [mem_sdiff, Finset.mem_vadd_finset, mem_univ, true_and, not_not]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hyA⟩
      refine ⟨hyA, ?_⟩
      rintro ⟨w, hw, hzw⟩
      have : z = w := add_left_cancel hzw.symm
      exact hz (this ▸ hw)
    · rintro ⟨hyA, hny⟩
      refine ⟨⟨(-x) + y, ?_, by simp [vadd_eq_add]⟩, hyA⟩
      intro hmem
      exact hny ⟨(-x) + y, hmem, by simp [vadd_eq_add]⟩
  rw [heq]
  have h1 : (A \ (x +ᵥ A)).card + (A ∩ (x +ᵥ A)).card = A.card :=
    Finset.card_sdiff_add_card_inter A (x +ᵥ A)
  have h2 : ((x +ᵥ A) \ A).card + ((x +ᵥ A) ∩ A).card = A.card := by
    have := Finset.card_sdiff_add_card_inter (x +ᵥ A) A
    rwa [Finset.card_vadd_finset] at this
  rw [Finset.inter_comm] at h1
  omega

/-- Lemma 2.9 (Yuan 2009): Boundary bound implies min(|A|, |G \ A|) <= m^2 -/
lemma min_card_le_sq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (m : ℕ) (hm : 1 ≤ m) (X Y A : Finset G)
    (h0 : 0 ∉ X) (hgen : AddSubgroup.closure (X : Set G) = ⊤) (hYX : Y ⊆ X)
    (hbd : ∀ x ∈ X, ((x +ᵥ A) \ A).card ≤ m)
    (H : AddSubgroup G) [Fintype H] [Fintype (G ⧸ H)]
    (hH_def : H = AddSubgroup.closure (Y : Set G))
    (hH_card : m + 1 ≤ Fintype.card H)
    (hQ_card : m + 1 ≤ Fintype.card (G ⧸ H)) :
    min A.card (Finset.univ \ A).card ≤ m * m := by
  classical
  let π : G →+ G ⧸ H := QuotientAddGroup.mk' H
  have hπ_zero : ∀ h : H, π h.1 = 0 := fun h => (QuotientAddGroup.eq_zero_iff h.1).mpr h.2
  -- Helper: prove B.card ≤ m^2 whenever B satisfies the boundary bound AND every coset has < |H| elements
  have hcore : ∀ B : Finset G,
      (∀ x ∈ X, ((x +ᵥ B) \ B).card ≤ m) →
      (∀ g : G ⧸ H, (B.filter fun a => π a = g).card < Fintype.card H) →
      (∀ g₁ g₂ : G ⧸ H, (B.filter fun a => π a = g₁).card - (B.filter fun a => π a = g₂).card ≤ m) →
      B.card ≤ m * m := by
    intro B hB_bd hB_lt hB_osc
    let f : G ⧸ H → ℕ := fun g => (B.filter fun a => π a = g).card
    let supp := Finset.univ.filter fun g : G ⧸ H => 0 < f g
    -- Y_H generates H
    let YH : Finset H := Finset.univ.filter fun h : H => h.1 ∈ Y
    have hYH_0 : (0 : H) ∉ YH := by
      intro hmem
      exact h0 (hYX (mem_filter.mp hmem).2)
    have hYH_gen : AddSubgroup.closure (YH : Set H) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨x, hx⟩ _
      have hx' : x ∈ AddSubgroup.closure (Y : Set G) := hH_def ▸ hx
      have hmap : (AddSubgroup.closure (YH : Set H)).map H.subtype = AddSubgroup.closure (Y : Set G) := by
        rw [AddMonoidHom.map_closure]
        congr 1
        ext z
        simp only [Set.mem_image, Finset.mem_coe, YH, mem_filter, mem_univ, true_and,
          AddSubgroup.coe_subtype]
        constructor
        · rintro ⟨⟨w, _⟩, hw, rfl⟩; exact hw
        · intro hz
          have hzH : z ∈ H := hH_def ▸ AddSubgroup.subset_closure hz
          exact ⟨⟨z, hzH⟩, hz, rfl⟩
      rw [← hmap] at hx'
      rcases hx' with ⟨⟨w, hw⟩, hw_mem, hwx⟩
      have heq : (⟨w, hw⟩ : H) = ⟨x, hx⟩ := Subtype.ext hwx
      exact heq ▸ hw_mem
    have hYH_ne : YH.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have htop : (⊤ : AddSubgroup H) = ⊥ := by
        rw [← hYH_gen, hemp, Finset.coe_empty, AddSubgroup.closure_empty]
      have hle1 : Fintype.card H ≤ 1 := by
        have hsub : ∀ x y : H, x = y := by
          intro x y
          have hx0 : x ∈ (⊥ : AddSubgroup H) := htop ▸ trivial
          have hy0 : y ∈ (⊥ : AddSubgroup H) := htop ▸ trivial
          rw [AddSubgroup.mem_bot] at hx0 hy0
          rw [hx0, hy0]
        have : Subsingleton H := ⟨hsub⟩
        exact Fintype.card_le_one_iff_subsingleton.mpr this
      omega
    -- For each g ∈ supp, apply Lemma 2.7 in H
    have hper_g : ∀ g ∈ supp, YH.card ≤ ∑ y ∈ YH,
        (((y.1 +ᵥ B) \ B).filter fun a => π a = g).card := by
      intro g hg
      have hfg_pos : 0 < f g := (mem_filter.mp hg).2
      have hfg_lt : f g < Fintype.card H := hB_lt g
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective H g
      change 0 < f (π r) at hfg_pos
      change f (π r) < Fintype.card H at hfg_lt
      let Bg : Finset H := Finset.univ.filter fun h : H => r + h.1 ∈ B
      have hBg_card : Bg.card = f (π r) := by
        refine Finset.card_bij (fun h _ => r + h.1) ?_ ?_ ?_
        · intro h hh
          refine mem_filter.mpr ⟨(mem_filter.mp hh).2, ?_⟩
          rw [map_add, hπ_zero h, add_zero]
        · intro h₁ _ h₂ _ heq
          exact Subtype.ext (add_left_cancel heq)
        · intro a ha
          rcases mem_filter.mp ha with ⟨haB, haπ⟩
          have hsub : a - r ∈ H := by
            rw [← QuotientAddGroup.eq_zero_iff]
            change π (a - r) = 0
            rw [map_sub, haπ, sub_self]
          exact ⟨⟨a - r, hsub⟩, mem_filter.mpr ⟨mem_univ _, by simpa [add_sub_cancel] using haB⟩,
            add_sub_cancel r a⟩
      have hBg_ne : Bg.Nonempty := Finset.card_pos.mp (hBg_card ▸ hfg_pos)
      have hBg_prop : Bg ≠ Finset.univ := by
        intro heq
        have : Bg.card = Fintype.card H := by rw [heq, Finset.card_univ]
        omega
      have h27 := sum_card_vadd_sdiff_ge YH Bg hYH_0 hYH_gen hBg_ne hBg_prop
      refine h27.trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro y _
      refine Finset.card_bij (fun h _ => r + h.1) ?_ ?_ ?_
      · intro h hh
        rcases mem_sdiff.mp hh with ⟨h1, h2⟩
        rcases Finset.mem_vadd_finset.mp h1 with ⟨w, hw, rfl⟩
        have hwB : r + w.1 ∈ B := (mem_filter.mp hw).2
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
        · rw [Finset.mem_vadd_finset]
          exact ⟨r + w.1, hwB, by simp only [vadd_eq_add, AddSubgroup.coe_add]; abel⟩
        · intro hmem
          exact h2 (mem_filter.mpr ⟨mem_univ _, hmem⟩)
        · change π (r + (y +ᵥ w).1) = π r
          rw [map_add, hπ_zero (y +ᵥ w), add_zero]
      · intro h₁ _ h₂ _ heq
        exact Subtype.ext (add_left_cancel heq)
      · intro a ha
        rcases mem_filter.mp ha with ⟨ha_diff, haπ⟩
        rcases mem_sdiff.mp ha_diff with ⟨ha1, ha2⟩
        rcases Finset.mem_vadd_finset.mp ha1 with ⟨b, hbB, rfl⟩
        have hsub : (y.1 +ᵥ b) - r ∈ H := by
          rw [← QuotientAddGroup.eq_zero_iff]
          change π ((y.1 +ᵥ b) - r) = 0
          rw [map_sub, haπ, sub_self]
        have hbsub : b - r ∈ H := by
          have : b - r = ((y.1 +ᵥ b) - r) - y.1 := by simp [vadd_eq_add]; abel
          rw [this]
          exact H.sub_mem hsub y.2
        refine ⟨⟨(y.1 +ᵥ b) - r, hsub⟩, mem_sdiff.mpr ⟨?_, ?_⟩, add_sub_cancel r _⟩
        · rw [Finset.mem_vadd_finset]
          refine ⟨⟨b - r, hbsub⟩, mem_filter.mpr ⟨mem_univ _, by simpa [add_sub_cancel] using hbB⟩, ?_⟩
          apply Subtype.ext
          simp only [vadd_eq_add, AddSubgroup.coe_add]; abel
        · intro hmem
          have : r + ((y.1 +ᵥ b) - r) ∈ B := (mem_filter.mp hmem).2
          rw [add_sub_cancel] at this
          exact ha2 this
    have hsupp_mul : supp.card * YH.card ≤ m * YH.card := by
      calc supp.card * YH.card = ∑ _g ∈ supp, YH.card := by simp
        _ ≤ ∑ g ∈ supp, ∑ y ∈ YH, (((y.1 +ᵥ B) \ B).filter fun a => π a = g).card :=
            Finset.sum_le_sum hper_g
        _ = ∑ y ∈ YH, ∑ g ∈ supp, (((y.1 +ᵥ B) \ B).filter fun a => π a = g).card :=
            Finset.sum_comm
        _ ≤ ∑ y ∈ YH, ∑ g : G ⧸ H, (((y.1 +ᵥ B) \ B).filter fun a => π a = g).card := by
            apply Finset.sum_le_sum; intro y _
            exact Finset.sum_le_sum_of_subset (Finset.subset_univ supp)
        _ = ∑ y ∈ YH, ((y.1 +ᵥ B) \ B).card := by
            apply Finset.sum_congr rfl; intro y _
            exact Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _) |>.symm
        _ ≤ ∑ _y ∈ YH, m := by
            apply Finset.sum_le_sum; intro y hy
            exact hB_bd y.1 (hYX (mem_filter.mp hy).2)
        _ = m * YH.card := by simp [mul_comm]
    have hsupp_le : supp.card ≤ m := Nat.le_of_mul_le_mul_right hsupp_mul hYH_ne.card_pos
    -- Since |G / H| >= m + 1 > supp.card, some g₀ has f g₀ = 0
    have hex0 : ∃ g₀ : G ⧸ H, f g₀ = 0 := by
      by_contra hall
      push Not at hall
      have hsupp_eq : supp = Finset.univ := by
        ext g
        simp only [supp, mem_filter, mem_univ, true_and, iff_true]
        exact Nat.pos_of_ne_zero (hall g)
      have hcard_eq : supp.card = Fintype.card (G ⧸ H) := by rw [hsupp_eq, Finset.card_univ]
      omega
    rcases hex0 with ⟨g₀, hg₀⟩
    have hf_le : ∀ g : G ⧸ H, f g ≤ m := by
      intro g
      have hosc' : f g - f g₀ ≤ m := hB_osc g g₀
      omega
    calc B.card = ∑ g : G ⧸ H, f g := Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
      _ = ∑ g ∈ supp, f g := by
          symm
          apply Finset.sum_subset (Finset.subset_univ supp)
          intro g _ hgn
          simp only [supp, mem_filter, mem_univ, true_and, not_lt, Nat.le_zero] at hgn
          exact hgn
      _ ≤ ∑ _g ∈ supp, m := Finset.sum_le_sum (fun g _ => hf_le g)
      _ = supp.card * m := by simp
      _ ≤ m * m := Nat.mul_le_mul_right m hsupp_le
  -- Now prove oscillation bound f g_max - f g_min ≤ m for A using Z = (X.image π).erase 0
  let f : G ⧸ H → ℕ := fun g => (A.filter fun a => π a = g).card
  let Z : Finset (G ⧸ H) := (X.image π).erase 0
  have hZ0 : (0 : G ⧸ H) ∉ Z := Finset.notMem_erase _ _
  have hZgen : AddSubgroup.closure (Z : Set (G ⧸ H)) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H q
    have hx : x ∈ AddSubgroup.closure (X : Set G) := hgen ▸ trivial
    have hmap : (AddSubgroup.closure (X : Set G)).map π ≤ AddSubgroup.closure (Z : Set (G ⧸ H)) := by
      rw [AddMonoidHom.map_closure, AddSubgroup.closure_le]
      rintro _ ⟨w, hw, rfl⟩
      by_cases h0w : π w = 0
      · rw [h0w]; exact AddSubgroup.zero_mem _
      · exact AddSubgroup.subset_closure (mem_erase.mpr ⟨h0w, mem_image.mpr ⟨w, hw, rfl⟩⟩)
    exact hmap ⟨x, hx, rfl⟩
  have hZne : Z.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have htop : (⊤ : AddSubgroup (G ⧸ H)) = ⊥ := by
      rw [← hZgen, hemp, Finset.coe_empty, AddSubgroup.closure_empty]
    have hle1 : Fintype.card (G ⧸ H) ≤ 1 := by
      have : Subsingleton (G ⧸ H) := ⟨fun x y => by
        have hx : x ∈ (⊥ : AddSubgroup (G ⧸ H)) := htop ▸ trivial
        have hy : y ∈ (⊥ : AddSubgroup (G ⧸ H)) := htop ▸ trivial
        rw [AddSubgroup.mem_bot] at hx hy; rw [hx, hy]⟩
      exact Fintype.card_le_one_iff_subsingleton.mpr this
    omega
  have hQ_ne : (Finset.univ : Finset (G ⧸ H)).Nonempty := ⟨0, mem_univ 0⟩
  obtain ⟨g_min, _, hg_min⟩ := Finset.exists_min_image Finset.univ f hQ_ne
  obtain ⟨g_max, _, hg_max⟩ := Finset.exists_max_image Finset.univ f hQ_ne
  have hosc_mul : (f g_max - f g_min) * Z.card ≤ m * Z.card := by
    have h28 := sum_natSub_ge Z hZ0 hZgen f g_min g_max
    refine h28.trans ?_
    calc ∑ z ∈ Z, ∑ g : G ⧸ H, (f (g + z) - f g)
        ≤ ∑ _z ∈ Z, m := by
          apply Finset.sum_le_sum
          intro z hz
          rcases mem_image.mp (Finset.mem_of_mem_erase hz) with ⟨x, hxX, rfl⟩
          have hper : ∀ g : G ⧸ H, f (g + π x) - f g ≤
              ((((-x) +ᵥ A) \ A).filter fun a => π a = g).card := by
            intro g
            have hshift : f (g + π x) = (((-x) +ᵥ A).filter fun a => π a = g).card := by
              refine Finset.card_bij (fun a _ => (-x) + a) ?_ ?_ ?_
              · intro a ha
                rcases mem_filter.mp ha with ⟨haA, haπ⟩
                refine mem_filter.mpr ⟨Finset.mem_vadd_finset.mpr ⟨a, haA, rfl⟩, ?_⟩
                rw [map_add, map_neg, haπ]; abel
              · intro a₁ _ a₂ _ heq; exact add_left_cancel heq
              · intro b hb
                rcases mem_filter.mp hb with ⟨hbv, hbπ⟩
                rcases Finset.mem_vadd_finset.mp hbv with ⟨a, haA, rfl⟩
                refine ⟨a, mem_filter.mpr ⟨haA, ?_⟩, rfl⟩
                have : π (-x) + π a = g := by simpa [vadd_eq_add, map_add] using hbπ
                rw [map_neg] at this
                calc π a = (π a + (-π x)) + π x := by abel
                  _ = (-π x + π a) + π x := by abel
                  _ = g + π x := by rw [this]
            rw [hshift]
            have hcard_le : (((-x) +ᵥ A).filter fun a => π a = g).card -
                (A.filter fun a => π a = g).card ≤
                ((((-x) +ᵥ A).filter fun a => π a = g) \ (A.filter fun a => π a = g)).card :=
              Finset.le_card_sdiff _ _
            have hsdiff_eq : (((-x) +ᵥ A).filter fun a => π a = g) \ (A.filter fun a => π a = g) =
                (((-x) +ᵥ A) \ A).filter fun a => π a = g := by
              ext a; simp only [mem_sdiff, mem_filter]; tauto
            rw [hsdiff_eq] at hcard_le
            exact hcard_le
          calc ∑ g : G ⧸ H, (f (g + π x) - f g)
              ≤ ∑ g : G ⧸ H, ((((-x) +ᵥ A) \ A).filter fun a => π a = g).card :=
                Finset.sum_le_sum (fun g _ => hper g)
            _ = (((-x) +ᵥ A) \ A).card :=
                (Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)).symm
            _ = ((x +ᵥ A) \ A).card := (card_vadd_sdiff_neg_eq A x).symm
            _ ≤ m := hbd x hxX
      _ = m * Z.card := by simp [mul_comm]
  have hosc : f g_max - f g_min ≤ m := Nat.le_of_mul_le_mul_right hosc_mul hZne.card_pos
  -- Each coset has size |H|
  have hcoset_card : ∀ g : G ⧸ H, (Finset.univ.filter fun a : G => π a = g).card = Fintype.card H := by
    intro g
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk'_surjective H g
    symm
    refine Finset.card_bij (fun h _ => r + h.1) ?_ ?_ ?_
    · intro h _
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change π (r + h.1) = π r
      rw [map_add, hπ_zero h, add_zero]
    · intro h₁ _ h₂ _ heq; exact Subtype.ext (add_left_cancel heq)
    · intro a ha
      have haπ : π a = π r := (mem_filter.mp ha).2
      have hsub : a - r ∈ H := by
        rw [← QuotientAddGroup.eq_zero_iff]
        change π (a - r) = 0; rw [map_sub, haπ, sub_self]
      exact ⟨⟨a - r, hsub⟩, mem_univ _, add_sub_cancel r a⟩
  have hf_le_H : ∀ g : G ⧸ H, f g ≤ Fintype.card H := by
    intro g
    rw [← hcoset_card g]
    exact Finset.card_le_card (fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩)
  by_cases hlt : f g_max < Fintype.card H
  · have hA : A.card ≤ m * m := hcore A hbd
      (fun g => lt_of_le_of_lt (hg_max g (mem_univ g)) hlt)
      (fun g₁ g₂ => by
        change f g₁ - f g₂ ≤ m
        have h1 := hg_max g₁ (mem_univ g₁)
        have h2 := hg_min g₂ (mem_univ g₂)
        omega)
    exact (min_le_left _ _).trans hA
  · -- f g_max = |H|, so f g_min >= |H| - m >= 1, so complement A' has f'(g) = |H| - f(g) < |H|
    have hfg_min_pos : 1 ≤ f g_min := by
      have := hf_le_H g_max
      omega
    let A' := Finset.univ \ A
    have hf'_eq : ∀ g : G ⧸ H, (A'.filter fun a => π a = g).card = Fintype.card H - f g := by
      intro g
      have hdisj : Disjoint (A'.filter fun a => π a = g) (A.filter fun a => π a = g) := by
        rw [Finset.disjoint_left]
        intro a h1 h2
        exact (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
      have hunion : (A'.filter fun a => π a = g) ∪ (A.filter fun a => π a = g) =
          Finset.univ.filter fun a : G => π a = g := by
        ext a; simp only [mem_union, mem_filter, A', mem_sdiff, mem_univ, true_and]; tauto
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, hcoset_card g] at hc
      change Fintype.card H = (A'.filter fun a => π a = g).card + f g at hc
      omega
    have hA' : A'.card ≤ m * m := hcore A'
      (fun x hx => by rw [card_vadd_sdiff_compl]; exact hbd x hx)
      (fun g => by
        rw [hf'_eq g]
        have h1 := hg_min g (mem_univ g)
        have h2 := hf_le_H g
        omega)
      (fun g₁ g₂ => by
        rw [hf'_eq g₁, hf'_eq g₂]
        have h1 := hg_max g₁ (mem_univ g₁)
        have h2 := hg_min g₁ (mem_univ g₁)
        have h3 := hg_max g₂ (mem_univ g₂)
        have h4 := hg_min g₂ (mem_univ g₂)
        have h5 := hf_le_H g₁
        have h6 := hf_le_H g₂
        omega)
    exact (min_le_right _ _).trans hA'

end Boundary

/-! ### Section 5: The single small case G = ZMod 5 x ZMod 5, length 7 -/

section ZMod5Sq

/-- 64-case finite lemma: any triple of nonzero elements in ZMod 5 with at least one in {1,4}
    and at least one in {2,3} has nonempty subset sums covering {1,2,3,4}. -/
private lemma zmod5_pair_triple_cover (a b c : ZMod 5)
    (ha : a = 1 ∨ a = 4) (hb : b = 2 ∨ b = 3) (hc : c ≠ 0) (x : ZMod 5) (hx : x ≠ 0) :
    x = a ∨ x = b ∨ x = c ∨ x = a + b ∨ x = a + c ∨ x = b + c ∨ x = a + b + c := by
  have hcases : ∀ y : ZMod 5, y ≠ 0 → y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by
    intro y hy; fin_cases y
    · exact absurd rfl hy
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hcases c hc with rfl | rfl | rfl | rfl <;>
    rcases hcases x hx with rfl | rfl | rfl | rfl <;> decide

private lemma zmod5_triple_cover :
    ∀ u v w : ZMod 5, u ≠ 0 → v ≠ 0 → w ≠ 0 →
      (u = 1 ∨ u = 4 ∨ v = 1 ∨ v = 4 ∨ w = 1 ∨ w = 4) →
      (u = 2 ∨ u = 3 ∨ v = 2 ∨ v = 3 ∨ w = 2 ∨ w = 3) →
      ∀ x : ZMod 5, x ≠ 0 →
        x = u ∨ x = v ∨ x = w ∨ x = u + v ∨ x = u + w ∨ x = v + w ∨ x = u + v + w := by
  intro u v w hu hv hw h14 h23 x hx
  have h1 : (u = 1 ∨ u = 4) ∨ (v = 1 ∨ v = 4) ∨ (w = 1 ∨ w = 4) := by
    rcases h14 with h | h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have h2 : (u = 2 ∨ u = 3) ∨ (v = 2 ∨ v = 3) ∨ (w = 2 ∨ w = 3) := by
    rcases h23 with h | h | h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hdisj : ∀ z : ZMod 5, (z = 1 ∨ z = 4) → (z = 2 ∨ z = 3) → False := by
    intro z h1' h2'; rcases h1' with rfl | rfl <;> rcases h2' with h | h <;> revert h <;> decide
  rcases h1 with hu1 | hv1 | hw1 <;> rcases h2 with hu2 | hv2 | hw2
  · exact False.elim (hdisj u hu1 hu2)
  · exact zmod5_pair_triple_cover u v w hu1 hv2 hw x hx
  · have := zmod5_pair_triple_cover u w v hu1 hw2 hv x hx
    rcases this with h | h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, add_comm]))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; abel))))))
  · have := zmod5_pair_triple_cover v u w hv1 hu2 hw x hx
    rcases this with h | h | h | h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, add_comm]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; abel))))))
  · exact False.elim (hdisj v hv1 hv2)
  · have := zmod5_pair_triple_cover v w u hv1 hw2 hu x hx
    rcases this with h | h | h | h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, add_comm]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, add_comm])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; abel))))))
  · have := zmod5_pair_triple_cover w u v hw1 hu2 hv x hx
    rcases this with h | h | h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, add_comm])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, add_comm]))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; abel))))))
  · have := zmod5_pair_triple_cover w v u hw1 hv2 hu x hx
    rcases this with h | h | h | h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, add_comm]))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, add_comm])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [h, add_comm]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [h]; abel))))))
  · exact False.elim (hdisj w hw1 hw2)

/-- 5-tuple lemma in ZMod 5: any 5 nonzero elements with multiplicity <= 2 contain an opposite pair
    whose complement has nonempty subset sums covering all of ZMod 5 \ {0}. -/
private lemma zmod5_five_tuple (c : Fin 5 → ZMod 5) (h0 : ∀ i, c i ≠ 0)
    (hmul : ∀ v : ZMod 5, (Finset.univ.filter fun i => c i = v).card ≤ 2) :
    ∃ i j : Fin 5, i ≠ j ∧ c i + c j = 0 ∧
      ∀ x : ZMod 5, x ≠ 0 → ∃ I ⊆ (Finset.univ.erase i).erase j,
        I.Nonempty ∧ ∑ k ∈ I, c k = x := by
  let S1 := Finset.univ.filter fun i : Fin 5 => c i = 1
  let S4 := Finset.univ.filter fun i : Fin 5 => c i = 4
  let S2 := Finset.univ.filter fun i : Fin 5 => c i = 2
  let S3 := Finset.univ.filter fun i : Fin 5 => c i = 3
  have hsum5 : S1.card + S4.card + S2.card + S3.card = 5 := by
    have hdisj14 : Disjoint S1 S4 := by
      rw [Finset.disjoint_left]; intro i h1 h4
      have hc1 : c i = 1 := (mem_filter.mp h1).2
      have hc4 : c i = 4 := (mem_filter.mp h4).2
      rw [hc1] at hc4; revert hc4; decide
    have hdisj23 : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]; intro i h2 h3
      have hc2 : c i = 2 := (mem_filter.mp h2).2
      have hc3 : c i = 3 := (mem_filter.mp h3).2
      rw [hc2] at hc3; revert hc3; decide
    have hdisjA : Disjoint (S1 ∪ S4) (S2 ∪ S3) := by
      rw [Finset.disjoint_left]; intro i hA hB
      simp only [mem_union, S1, S4, S2, S3, mem_filter, mem_univ, true_and] at hA hB
      rcases hA with h | h <;> rcases hB with h' | h' <;> rw [h] at h' <;> revert h' <;> decide
    have hunion : (S1 ∪ S4) ∪ (S2 ∪ S3) = Finset.univ := by
      ext i
      simp only [mem_union, S1, S4, S2, S3, mem_filter, mem_univ, true_and, iff_true]
      have hi := h0 i
      generalize c i = z at hi
      revert z hi; decide
    have hc := Finset.card_union_of_disjoint hdisjA
    rw [Finset.card_union_of_disjoint hdisj14, Finset.card_union_of_disjoint hdisj23,
      hunion, Finset.card_univ, Fintype.card_fin] at hc
    omega
  have h1le : S1.card ≤ 2 := hmul 1
  have h4le : S4.card ≤ 2 := hmul 4
  have h2le : S2.card ≤ 2 := hmul 2
  have h3le : S3.card ≤ 2 := hmul 3
  -- Helper: given i ≠ j with c i + c j = 0, if remaining 3 elements hit both {1,4} and {2,3}, done!
  have hfrom_pair : ∀ i j : Fin 5, i ≠ j → c i + c j = 0 →
      (∃ k ∈ (Finset.univ.erase i).erase j, c k = 1 ∨ c k = 4) →
      (∃ k ∈ (Finset.univ.erase i).erase j, c k = 2 ∨ c k = 3) →
      ∃ i j : Fin 5, i ≠ j ∧ c i + c j = 0 ∧
        ∀ x : ZMod 5, x ≠ 0 → ∃ I ⊆ (Finset.univ.erase i).erase j,
          I.Nonempty ∧ ∑ k ∈ I, c k = x := by
    intro i j hij hadd hhit14 hhit23
    let R := (Finset.univ.erase i).erase j
    have hRcard : R.card = 3 := by
      rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hij.symm, mem_univ _⟩),
          Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
    obtain ⟨p, q, r, hpq, hpr, hqr, hReq⟩ := Finset.card_eq_three.mp hRcard
    have hpR : p ∈ R := hReq ▸ by simp
    have hqR : q ∈ R := hReq ▸ by simp
    have hrR : r ∈ R := hReq ▸ by simp
    have h14 : c p = 1 ∨ c p = 4 ∨ c q = 1 ∨ c q = 4 ∨ c r = 1 ∨ c r = 4 := by
      rcases hhit14 with ⟨k, hk, hck⟩
      have hk' : k ∈ R := hk
      rw [hReq] at hk'
      simp only [mem_insert, mem_singleton] at hk'
      rcases hk' with rfl | rfl | rfl <;> rcases hck with h | h <;> simp [h]
    have h23 : c p = 2 ∨ c p = 3 ∨ c q = 2 ∨ c q = 3 ∨ c r = 2 ∨ c r = 3 := by
      rcases hhit23 with ⟨k, hk, hck⟩
      have hk' : k ∈ R := hk
      rw [hReq] at hk'
      simp only [mem_insert, mem_singleton] at hk'
      rcases hk' with rfl | rfl | rfl <;> rcases hck with h | h <;> simp [h]
    refine ⟨i, j, hij, hadd, ?_⟩
    intro x hx
    have hcov := zmod5_triple_cover (c p) (c q) (c r) (h0 p) (h0 q) (h0 r) h14 h23 x hx
    rcases hcov with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨{p}, Finset.singleton_subset_iff.mpr hpR, ⟨p, by simp⟩, by simp⟩
    · exact ⟨{q}, Finset.singleton_subset_iff.mpr hqR, ⟨q, by simp⟩, by simp⟩
    · exact ⟨{r}, Finset.singleton_subset_iff.mpr hrR, ⟨r, by simp⟩, by simp⟩
    · exact ⟨{p, q}, Finset.insert_subset hpR (Finset.singleton_subset_iff.mpr hqR), ⟨p, by simp⟩,
        by rw [Finset.sum_pair hpq]⟩
    · exact ⟨{p, r}, Finset.insert_subset hpR (Finset.singleton_subset_iff.mpr hrR), ⟨p, by simp⟩,
        by rw [Finset.sum_pair hpr]⟩
    · exact ⟨{q, r}, Finset.insert_subset hqR (Finset.singleton_subset_iff.mpr hrR), ⟨q, by simp⟩,
        by rw [Finset.sum_pair hqr]⟩
    · refine ⟨{p, q, r}, Finset.insert_subset hpR (Finset.insert_subset hqR
        (Finset.singleton_subset_iff.mpr hrR)), ⟨p, by simp⟩, ?_⟩
      rw [Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_pair hqr, add_assoc]
  by_cases hA : 3 ≤ S1.card + S4.card
  · have h1pos : 0 < S1.card := by omega
    have h4pos : 0 < S4.card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp h1pos
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h4pos
    have hci : c i = 1 := (mem_filter.mp hi).2
    have hcj : c j = 4 := (mem_filter.mp hj).2
    have hij : i ≠ j := by intro he; rw [he, hcj] at hci; revert hci; decide
    have hhit14 : ∃ k ∈ (Finset.univ.erase i).erase j, c k = 1 ∨ c k = 4 := by
      have hsub : ((S1 ∪ S4).erase i).erase j ⊆ (Finset.univ.erase i).erase j :=
        Finset.erase_subset_erase _ (Finset.erase_subset_erase _ (Finset.subset_univ _))
      have hcard_pos : 0 < (((S1 ∪ S4).erase i).erase j).card := by
        have hdisj14 : Disjoint S1 S4 := by
          rw [Finset.disjoint_left]; intro k h1 h4
          have c1 := (mem_filter.mp h1).2; have c4 := (mem_filter.mp h4).2
          rw [c1] at c4; revert c4; decide
        have hiU : i ∈ S1 ∪ S4 := mem_union_left _ hi
        have hjU : j ∈ (S1 ∪ S4).erase i := mem_erase.mpr ⟨hij.symm, mem_union_right _ hj⟩
        rw [Finset.card_erase_of_mem hjU, Finset.card_erase_of_mem hiU,
          Finset.card_union_of_disjoint hdisj14]
        omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard_pos
      have hkU : k ∈ S1 ∪ S4 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
      refine ⟨k, hsub hk, ?_⟩
      simp only [mem_union, S1, S4, mem_filter, mem_univ, true_and] at hkU
      exact hkU
    have hhit23 : ∃ k ∈ (Finset.univ.erase i).erase j, c k = 2 ∨ c k = 3 := by
      have hpos23 : 0 < (S2 ∪ S3).card := by
        have hdisj23 : Disjoint S2 S3 := by
          rw [Finset.disjoint_left]; intro k h2 h3
          have c2 := (mem_filter.mp h2).2; have c3 := (mem_filter.mp h3).2
          rw [c2] at c3; revert c3; decide
        rw [Finset.card_union_of_disjoint hdisj23]; omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos23
      simp only [mem_union, S2, S3, mem_filter, mem_univ, true_and] at hk
      have hki : k ≠ i := by
        intro he; subst he; rcases hk with h | h <;> rw [hci] at h <;> revert h <;> decide
      have hkj : k ≠ j := by
        intro he; subst he; rcases hk with h | h <;> rw [hcj] at h <;> revert h <;> decide
      exact ⟨k, mem_erase.mpr ⟨hkj, mem_erase.mpr ⟨hki, mem_univ _⟩⟩, hk⟩
    exact hfrom_pair i j hij (by rw [hci, hcj]; decide) hhit14 hhit23
  · have hB : 3 ≤ S2.card + S3.card := by omega
    have h2pos : 0 < S2.card := by omega
    have h3pos : 0 < S3.card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp h2pos
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h3pos
    have hci : c i = 2 := (mem_filter.mp hi).2
    have hcj : c j = 3 := (mem_filter.mp hj).2
    have hij : i ≠ j := by intro he; rw [he, hcj] at hci; revert hci; decide
    have hhit23 : ∃ k ∈ (Finset.univ.erase i).erase j, c k = 2 ∨ c k = 3 := by
      have hsub : ((S2 ∪ S3).erase i).erase j ⊆ (Finset.univ.erase i).erase j :=
        Finset.erase_subset_erase _ (Finset.erase_subset_erase _ (Finset.subset_univ _))
      have hcard_pos : 0 < (((S2 ∪ S3).erase i).erase j).card := by
        have hdisj23 : Disjoint S2 S3 := by
          rw [Finset.disjoint_left]; intro k h2 h3
          have c2 := (mem_filter.mp h2).2; have c3 := (mem_filter.mp h3).2
          rw [c2] at c3; revert c3; decide
        have hiU : i ∈ S2 ∪ S3 := mem_union_left _ hi
        have hjU : j ∈ (S2 ∪ S3).erase i := mem_erase.mpr ⟨hij.symm, mem_union_right _ hj⟩
        rw [Finset.card_erase_of_mem hjU, Finset.card_erase_of_mem hiU,
          Finset.card_union_of_disjoint hdisj23]
        omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard_pos
      have hkU : k ∈ S2 ∪ S3 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)
      refine ⟨k, hsub hk, ?_⟩
      simp only [mem_union, S2, S3, mem_filter, mem_univ, true_and] at hkU
      exact hkU
    have hhit14 : ∃ k ∈ (Finset.univ.erase i).erase j, c k = 1 ∨ c k = 4 := by
      have hpos14 : 0 < (S1 ∪ S4).card := by
        have hdisj14 : Disjoint S1 S4 := by
          rw [Finset.disjoint_left]; intro k h1 h4
          have c1 := (mem_filter.mp h1).2; have c4 := (mem_filter.mp h4).2
          rw [c1] at c4; revert c4; decide
        rw [Finset.card_union_of_disjoint hdisj14]; omega
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos14
      simp only [mem_union, S1, S4, mem_filter, mem_univ, true_and] at hk
      have hki : k ≠ i := by
        intro he; subst he; rcases hk with h | h <;> rw [hci] at h <;> revert h <;> decide
      have hkj : k ≠ j := by
        intro he; subst he; rcases hk with h | h <;> rw [hcj] at h <;> revert h <;> decide
      exact ⟨k, mem_erase.mpr ⟨hkj, mem_erase.mpr ⟨hki, mem_univ _⟩⟩, hk⟩
    exact hfrom_pair i j hij (by rw [hci, hcj]; decide) hhit14 hhit23

/-- Iterated Cauchy-Davenport in ZMod 5: m nonzero elements give at least min 5 (m + 1) subset sums
    (including 0) -/
private lemma zmod5_subset_sums_card {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (c : ι → ZMod 5) (hc : ∀ i ∈ S, c i ≠ 0) :
    min 5 (S.card + 1) ≤ (insert 0 (subseqSumsOn S c)).card := by
  induction S using Finset.induction_on with
  | empty => simp [subseqSumsOn]
  | insert x S hx ih =>
    have hcS : ∀ i ∈ S, c i ≠ 0 := fun i hi => hc i (mem_insert_of_mem hi)
    have hih := ih hcS
    have hcx : c x ≠ 0 := hc x (mem_insert_self x S)
    let A := insert 0 (subseqSumsOn S c)
    let B : Finset (ZMod 5) := {0, c x}
    have hA_ne : A.Nonempty := ⟨0, mem_insert_self _ _⟩
    have hB_ne : B.Nonempty := ⟨0, by simp [B]⟩
    have hB_card : B.card = 2 := Finset.card_pair hcx.symm
    have hsub : A + B ⊆ insert 0 (subseqSumsOn (insert x S) c) := by
      intro z hz
      rcases Finset.mem_add.mp hz with ⟨a, ha, b, hb, rfl⟩
      simp only [B, mem_insert, mem_singleton] at hb
      rcases mem_insert.mp ha with rfl | ha'
      · rcases hb with rfl | rfl
        · exact mem_insert_self _ _
        · rw [zero_add]
          exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
            ⟨{x}, by simp, ⟨x, by simp⟩, by simp⟩)
      · rcases (mem_subseqSumsOn_iff _ _ _).mp ha' with ⟨I, hIS, hIne, rfl⟩
        rcases hb with rfl | rfl
        · rw [add_zero]
          exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
            ⟨I, hIS.trans (Finset.subset_insert _ _), hIne, rfl⟩)
        · have hxI : x ∉ I := fun h => hx (hIS h)
          refine mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
            ⟨insert x I, Finset.insert_subset_insert x hIS, Finset.insert_nonempty _ _, ?_⟩)
          rw [Finset.sum_insert hxI, add_comm]
    have hcd := ZMod.cauchy_davenport (by decide : Nat.Prime 5) hA_ne hB_ne
    have hle := hcd.trans (Finset.card_le_card hsub)
    rw [hB_card] at hle
    dsimp only [A] at hle
    rw [Finset.card_insert_of_notMem hx]
    omega

private def zmod5Dirs : Finset (ZMod 5 × ZMod 5) :=
  {(0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4)}

private lemma zmod5Dirs_card : zmod5Dirs.card = 6 := by decide

private lemma zmod5Dirs_nz : ∀ d ∈ zmod5Dirs, d ≠ 0 := by
  intro d hd
  simp only [zmod5Dirs, mem_insert, mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma zmod5Dirs_mem_one (u : ZMod 5) : (1, u) ∈ zmod5Dirs := by
  fin_cases u <;> decide

private lemma zmod5_eq_zero_or_mem_dirs (v : ZMod 5 × ZMod 5) (hv : v ≠ 0) :
    ∃ d ∈ zmod5Dirs, ∃ t : ZMod 5, v = t • d := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rcases v with ⟨x, y⟩
  by_cases hx : x = 0
  · refine ⟨(0, 1), by simp [zmod5Dirs], y, ?_⟩
    ext <;> simp [hx]
  · refine ⟨(1, x⁻¹ * y), zmod5Dirs_mem_one _, x, ?_⟩
    ext
    · simp
    · simp [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hx]

set_option maxHeartbeats 400000 in
/-- Key special case: every zero-free sequence of length 7 in ZMod 5 x ZMod 5 has >= 19 sums -/
theorem zmod5_sq_len7 (a : Fin 7 → ZMod 5 × ZMod 5) (h0 : 0 ∉ subseqSums a) :
    19 ≤ (subseqSums a).card := by
  classical
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let dirs := zmod5Dirs
  have hdirs_ne : dirs.Nonempty := ⟨(0, 1), by simp [dirs, zmod5Dirs]⟩
  have hdirs_card : dirs.card = 6 := zmod5Dirs_card
  have hdirs_nz : ∀ d ∈ dirs, d ≠ 0 := zmod5Dirs_nz
  have hcover := zmod5_eq_zero_or_mem_dirs
  let lineOf (d : ZMod 5 × ZMod 5) : Finset (Fin 7) :=
    Finset.univ.filter fun i : Fin 7 => ∃ t : ZMod 5, a i = t • d
  obtain ⟨d₀, hd₀_mem, hd₀_max⟩ := Finset.exists_max_image dirs (fun d => (lineOf d).card) hdirs_ne
  let S₁ := lineOf d₀
  let S₂ := Finset.univ \ S₁
  have hS1_ge2 : 2 ≤ S₁.card := by
    by_contra hlt
    have hle1 : ∀ d ∈ dirs, (lineOf d).card ≤ 1 := fun d hd => by
      have h1 : (lineOf d).card ≤ S₁.card := hd₀_max d hd
      omega
    have hcov : (Finset.univ : Finset (Fin 7)) ⊆ dirs.biUnion lineOf := by
      intro i _
      have hai : a i ≠ 0 := fun h => h0 ((mem_subseqSums_iff a 0).mpr ⟨{i}, ⟨i, by simp⟩, by simpa using h⟩)
      obtain ⟨d, hd, t, ht⟩ := hcover (a i) hai
      exact mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨mem_univ _, t, ht⟩⟩
    have hc : 7 ≤ (dirs.biUnion lineOf).card := by
      have := Finset.card_le_card hcov
      simpa using this
    have hbi : (dirs.biUnion lineOf).card ≤ 6 := by
      calc (dirs.biUnion lineOf).card ≤ ∑ d ∈ dirs, (lineOf d).card := Finset.card_biUnion_le
        _ ≤ ∑ _d ∈ dirs, 1 := Finset.sum_le_sum hle1
        _ = 6 := by simp [hdirs_card]
    omega
  -- Linear form π : ZMod 5 x ZMod 5 →+ ZMod 5 with ker π = ZMod 5 • d₀
  let π : ZMod 5 × ZMod 5 →+ ZMod 5 :=
    { toFun := fun p => d₀.2 * p.1 - d₀.1 * p.2
      map_zero' := by simp
      map_add' := fun p q => by simp; ring }
  have hker_iff : ∀ p : ZMod 5 × ZMod 5, π p = 0 ↔ ∃ t : ZMod 5, p = t • d₀ := by
    intro ⟨x, y⟩
    have hd₀_nz : d₀ ≠ 0 := hdirs_nz d₀ hd₀_mem
    constructor
    · intro h
      change d₀.2 * x - d₀.1 * y = 0 at h
      have heq : d₀.2 * x = d₀.1 * y := sub_eq_zero.mp h
      by_cases h1 : d₀.1 = 0
      · have h2 : d₀.2 ≠ 0 := by intro h2; exact hd₀_nz (Prod.ext h1 h2)
        have hx0 : x = 0 := by
          rw [h1, zero_mul] at heq
          exact (mul_eq_zero.mp heq).resolve_left h2
        refine ⟨y * d₀.2⁻¹, ?_⟩
        ext
        · simp [hx0, h1]
        · simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ h2]
      · refine ⟨x * d₀.1⁻¹, ?_⟩
        ext
        · simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ h1]
        · simp only [Prod.smul_snd, smul_eq_mul]
          calc y = d₀.1⁻¹ * (d₀.1 * y) := by rw [← mul_assoc, inv_mul_cancel₀ h1, one_mul]
            _ = d₀.1⁻¹ * (d₀.2 * x) := by rw [← heq]
            _ = x * d₀.1⁻¹ * d₀.2 := by ring
    · rintro ⟨t, h⟩
      have hx : x = t * d₀.1 := congrArg Prod.fst h
      have hy : y = t * d₀.2 := congrArg Prod.snd h
      change d₀.2 * x - d₀.1 * y = 0
      rw [hx, hy]; ring
  have hS1_mem : ∀ i : Fin 7, i ∈ S₁ ↔ π (a i) = 0 := fun i => by
    simp only [S₁, lineOf, mem_filter, mem_univ, true_and, hker_iff]
  have hS2_nz : ∀ i ∈ S₂, π (a i) ≠ 0 := by
    intro i hi hzero
    exact (mem_sdiff.mp hi).2 ((hS1_mem i).mpr hzero)
  have hS1_add_S2 : S₁.card + S₂.card = 7 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₁)
    rw [add_comm, Finset.card_univ, Fintype.card_fin] at this
    exact this
  -- Zero-free on S1 and S2
  have h0_S1 : 0 ∉ subseqSumsOn S₁ a := fun h => h0 (subseqSumsOn_mono (Finset.subset_univ S₁) a h)
  have h0_S2 : 0 ∉ subseqSumsOn S₂ a := fun h => h0 (subseqSumsOn_mono (Finset.subset_univ S₂) a h)
  -- Coordinate along the line L = ker π: map L -> ZMod 5 injectively via t ↦ t • d₀
  have hline_inj : Function.Injective (fun t : ZMod 5 => t • d₀) := by
    intro t₁ t₂ heq
    have hd₀_nz : d₀ ≠ 0 := hdirs_nz d₀ hd₀_mem
    by_cases h1 : d₀.1 = 0
    · have h2 : d₀.2 ≠ 0 := fun h2 => hd₀_nz (Prod.ext h1 h2)
      have := congrArg Prod.snd heq
      simp only [Prod.smul_snd, smul_eq_mul] at this
      exact mul_right_cancel₀ h2 this
    · have := congrArg Prod.fst heq
      simp only [Prod.smul_fst, smul_eq_mul] at this
      exact mul_right_cancel₀ h1 this
  -- Pull back any finite set inside ker π to a Finset (ZMod 5) of the same card
  -- Key Cauchy-Davenport lemma for a coset fiber j ∈ ZMod 5:
  -- For j ≠ 0: if B_j = (subseqSumsOn S₂ a).filter (π · = j) is nonempty, then
  -- |(subseqSums a).filter (π · = j)| ≥ min 5 (|B_j| + |subseqSumsOn S₁ a|)
  -- For j = 0: |(subseqSums a).filter (π · = 0)| ≥ min 4 (|B_0| + |subseqSumsOn S₁ a|)
  -- (and always ≥ |subseqSumsOn S₁ a|)
  let A_fib (j : ZMod 5) : Finset (ZMod 5 × ZMod 5) := (subseqSums a).filter fun x => π x = j
  let B_fib (j : ZMod 5) : Finset (ZMod 5 × ZMod 5) := (subseqSumsOn S₂ a).filter fun x => π x = j
  have hsum_A : (subseqSums a).card = ∑ j : ZMod 5, (A_fib j).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  let U1 : Finset (ZMod 5) := Finset.univ.filter fun t : ZMod 5 =>
    t • d₀ ∈ insert 0 (subseqSumsOn S₁ a)
  have hU1_card : U1.card = (subseqSumsOn S₁ a).card + 1 := by
    have hbij : U1.card = (insert 0 (subseqSumsOn S₁ a)).card := by
      refine Finset.card_bij (fun t _ => t • d₀) (fun t ht => (mem_filter.mp ht).2)
        (fun _ _ _ _ h => hline_inj h) ?_
      intro x hx
      have hxπ : π x = 0 := by
        rcases mem_insert.mp hx with rfl | hx'
        · exact map_zero π
        · rcases (mem_subseqSumsOn_iff _ _ _).mp hx' with ⟨I, hIS1, _, rfl⟩
          rw [map_sum]
          exact Finset.sum_eq_zero fun i hi => (hS1_mem i).mp (hIS1 hi)
      obtain ⟨t, rfl⟩ := (hker_iff x).mp hxπ
      exact ⟨t, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
    rw [hbij, Finset.card_insert_of_notMem h0_S1]
  have hU1_ne : U1.Nonempty := ⟨0, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
  have hS1_le4 : S₁.card ≤ 4 := by
    have h1 := card_subseqSumsOn_ge_card S₁ a h0_S1
    have h2 : U1.card ≤ 5 := (Finset.card_le_univ U1).trans (by simp)
    omega
  -- For any nonempty fiber B_fib j (j ≠ 0), |A_fib j| ≥ min 5 (|B_fib j| + |subseqSumsOn S₁ a|)
  have hCD_nz : ∀ j : ZMod 5, (B_fib j).Nonempty →
      min 5 ((B_fib j).card + (subseqSumsOn S₁ a).card) ≤ (A_fib j).card := by
    intro j ⟨b₀, hb₀⟩
    have hb₀π : π b₀ = j := (mem_filter.mp hb₀).2
    let V : Finset (ZMod 5) := Finset.univ.filter fun t : ZMod 5 => b₀ + t • d₀ ∈ B_fib j
    have hV_card : V.card = (B_fib j).card := by
      refine Finset.card_bij (fun t _ => b₀ + t • d₀) (fun t ht => (mem_filter.mp ht).2)
        (fun t₁ _ t₂ _ h => hline_inj (add_left_cancel h)) ?_
      intro b hb
      have hdiff : π (b - b₀) = 0 := by
        rw [map_sub, (mem_filter.mp hb).2, hb₀π, sub_self]
      obtain ⟨t, ht⟩ := (hker_iff (b - b₀)).mp hdiff
      have hbeq : b = b₀ + t • d₀ := by
        have := congrArg (b₀ + ·) ht; simpa using this
      exact ⟨t, mem_filter.mpr ⟨mem_univ _, hbeq ▸ hb⟩, hbeq.symm⟩
    have hV_ne : V.Nonempty := Finset.card_pos.mp (by rw [hV_card]; exact Finset.Nonempty.card_pos ⟨b₀, hb₀⟩)
    have hcd := ZMod.cauchy_davenport (by decide : Nat.Prime 5) hV_ne hU1_ne
    have hmap_sub : (V + U1).image (fun t => b₀ + t • d₀) ⊆ A_fib j := by
      intro z hz
      rcases mem_image.mp hz with ⟨s, hs, rfl⟩
      rcases Finset.mem_add.mp hs with ⟨v, hv, u, hu, rfl⟩
      have hbv : b₀ + v • d₀ ∈ B_fib j := (mem_filter.mp hv).2
      rcases mem_filter.mp hbv with ⟨hbv_sum, hbv_π⟩
      rcases (mem_subseqSumsOn_iff _ _ _).mp hbv_sum with ⟨I₂, hI2, hI2_ne, hI2_eq⟩
      have hu_mem : u • d₀ ∈ insert 0 (subseqSumsOn S₁ a) := (mem_filter.mp hu).2
      have hπz : π (b₀ + (v + u) • d₀) = j := by
        rw [add_smul, ← add_assoc, map_add, hbv_π, (hker_iff _).mpr ⟨u, rfl⟩, add_zero]
      refine mem_filter.mpr ⟨?_, hπz⟩
      rcases mem_insert.mp hu_mem with hu0 | hu'
      · rw [add_smul, ← add_assoc, hu0, add_zero, ← hI2_eq]
        exact (mem_subseqSums_iff a _).mpr ⟨I₂, hI2_ne, rfl⟩
      · rcases (mem_subseqSumsOn_iff _ _ _).mp hu' with ⟨I₁, hI1, _, hI1_eq⟩
        have hdisj : Disjoint I₁ I₂ := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          exact (mem_sdiff.mp (hI2 hi2)).2 (hI1 hi1)
        refine (mem_subseqSums_iff a _).mpr ⟨I₁ ∪ I₂, hI2_ne.mono Finset.subset_union_right, ?_⟩
        rw [Finset.sum_union hdisj, hI1_eq, hI2_eq, add_smul]; abel
    have hinj : Function.Injective (fun t : ZMod 5 => b₀ + t • d₀) :=
      fun t₁ t₂ h => hline_inj (add_left_cancel h)
    have hcard_le : (V + U1).card ≤ (A_fib j).card := by
      rw [← Finset.card_image_of_injective (V + U1) hinj]
      exact Finset.card_le_card hmap_sub
    have := hcd.trans hcard_le
    rw [hV_card, hU1_card] at this
    omega
  -- Also for j = 0: |A_fib 0| >= |subseqSumsOn S₁ a|, and if B_fib 0 nonempty, |A_fib 0| + 1 >= min 5 (|B_fib 0| + |subseqSumsOn S₁ a| + 1)
  have hA0_ge : (subseqSumsOn S₁ a).card ≤ (A_fib 0).card := by
    apply Finset.card_le_card
    intro x hx
    refine mem_filter.mpr ⟨subseqSumsOn_mono (Finset.subset_univ S₁) a hx, ?_⟩
    rcases (mem_subseqSumsOn_iff _ _ _).mp hx with ⟨I, hIS1, _, rfl⟩
    rw [map_sum]
    exact Finset.sum_eq_zero fun i hi => (hS1_mem i).mp (hIS1 hi)
  have hA0_cd : min 5 ((B_fib 0).card + (subseqSumsOn S₁ a).card + 1) ≤ (A_fib 0).card + 1 := by
    let V0 : Finset (ZMod 5) := Finset.univ.filter fun t : ZMod 5 => t • d₀ ∈ insert 0 (B_fib 0)
    have h0_not_B0 : (0 : ZMod 5 × ZMod 5) ∉ B_fib 0 := fun h => h0_S2 (mem_filter.mp h).1
    have hV0_card : V0.card = (B_fib 0).card + 1 := by
      have hbij : V0.card = (insert 0 (B_fib 0)).card := by
        refine Finset.card_bij (fun t _ => t • d₀) (fun t ht => (mem_filter.mp ht).2)
          (fun _ _ _ _ h => hline_inj h) ?_
        intro x hx
        have hxπ : π x = 0 := by
          rcases mem_insert.mp hx with rfl | hx'
          · exact map_zero π
          · exact (mem_filter.mp hx').2
        obtain ⟨t, rfl⟩ := (hker_iff x).mp hxπ
        exact ⟨t, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩
      rw [hbij, Finset.card_insert_of_notMem h0_not_B0]
    have hV0_ne : V0.Nonempty := ⟨0, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
    have hcd := ZMod.cauchy_davenport (by decide : Nat.Prime 5) hV0_ne hU1_ne
    have hsub : (V0 + U1).image (fun t => t • d₀) ⊆ insert 0 (A_fib 0) := by
      intro z hz
      rcases mem_image.mp hz with ⟨s, hs, rfl⟩
      rcases Finset.mem_add.mp hs with ⟨v, hv, u, hu, rfl⟩
      have hv_mem : v • d₀ ∈ insert 0 (B_fib 0) := (mem_filter.mp hv).2
      have hu_mem : u • d₀ ∈ insert 0 (subseqSumsOn S₁ a) := (mem_filter.mp hu).2
      rcases mem_insert.mp hv_mem with hv0 | hv'
      · rcases mem_insert.mp hu_mem with hu0 | hu'
        · rw [add_smul, hv0, hu0, add_zero]; exact mem_insert_self _ _
        · rw [add_smul, hv0, zero_add]
          refine mem_insert_of_mem (mem_filter.mpr ⟨subseqSumsOn_mono (Finset.subset_univ S₁) a hu', ?_⟩)
          exact (hker_iff _).mpr ⟨u, rfl⟩
      · rcases (mem_subseqSumsOn_iff _ _ _).mp (mem_filter.mp hv').1 with ⟨I₂, hI2, hI2_ne, hI2_eq⟩
        rcases mem_insert.mp hu_mem with hu0 | hu'
        · rw [add_smul, hu0, add_zero]
          exact mem_insert_of_mem (mem_filter.mpr
            ⟨(mem_subseqSums_iff a _).mpr ⟨I₂, hI2_ne, hI2_eq⟩, (hker_iff _).mpr ⟨v, rfl⟩⟩)
        · rcases (mem_subseqSumsOn_iff _ _ _).mp hu' with ⟨I₁, hI1, _, hI1_eq⟩
          have hdisj : Disjoint I₁ I₂ := by
            rw [Finset.disjoint_left]; intro i hi1 hi2
            exact (mem_sdiff.mp (hI2 hi2)).2 (hI1 hi1)
          refine mem_insert_of_mem (mem_filter.mpr ⟨?_, (hker_iff _).mpr ⟨v + u, rfl⟩⟩)
          refine (mem_subseqSums_iff a _).mpr ⟨I₁ ∪ I₂, hI2_ne.mono Finset.subset_union_right, ?_⟩
          rw [Finset.sum_union hdisj, hI1_eq, hI2_eq, add_smul, add_comm]
    have h0_not_A0 : (0 : ZMod 5 × ZMod 5) ∉ A_fib 0 := fun h => h0 (mem_filter.mp h).1
    have hle : (V0 + U1).card ≤ (A_fib 0).card + 1 := by
      rw [← Finset.card_insert_of_notMem h0_not_A0, ← Finset.card_image_of_injective (V0 + U1) hline_inj]
      exact Finset.card_le_card hsub
    have := hcd.trans hle
    rw [hV0_card, hU1_card] at this
    omega
  -- Split on |S₁| ∈ {2, 3, 4}
  have hS1_cases : S₁.card = 4 ∨ S₁.card = 3 ∨ S₁.card = 2 := by omega
  rcases hS1_cases with h4 | h3 | h2
  · -- Case |S₁| = 4, |S₂| = 3
    have hSig1 : (subseqSumsOn S₁ a).card = 4 := by
      have h1 := card_subseqSumsOn_ge_card S₁ a h0_S1
      have h2 : U1.card ≤ 5 := (Finset.card_le_univ U1).trans (by simp)
      omega
    have hS2_card : S₂.card = 3 := by omega
    -- π(S₂) is zero-free in ZMod 5 (since Σ(S₁) = ker π \ {0})
    have h0_πS2 : 0 ∉ subseqSumsOn S₂ (π ∘ a) := by
      intro hmem
      rcases (mem_subseqSumsOn_iff _ _ _).mp hmem with ⟨I₂, hI2, hI2_ne, hsum⟩
      have hπ : π (∑ i ∈ I₂, a i) = 0 := by simpa [map_sum] using hsum
      have hx_nz : ∑ i ∈ I₂, a i ≠ 0 := fun he =>
        h0_S2 ((mem_subseqSumsOn_iff _ _ _).mpr ⟨I₂, hI2, hI2_ne, he⟩)
      -- Since U1.card = 5, U1 = univ, so -(∑ I₂) ∈ subseqSumsOn S₁ a
      have hU1_univ : U1 = Finset.univ := Finset.eq_univ_of_card U1 (by simp [hU1_card, hSig1])
      obtain ⟨t, ht⟩ := (hker_iff (-(∑ i ∈ I₂, a i))).mp (by rw [map_neg, hπ, neg_zero])
      have ht_U1 : t ∈ U1 := hU1_univ ▸ mem_univ t
      have ht_mem : t • d₀ ∈ insert 0 (subseqSumsOn S₁ a) := (mem_filter.mp ht_U1).2
      rw [← ht] at ht_mem
      have hneg_mem : -(∑ i ∈ I₂, a i) ∈ subseqSumsOn S₁ a := by
        rcases mem_insert.mp ht_mem with h | h
        · exact absurd (neg_eq_zero.mp h) hx_nz
        · exact h
      rcases (mem_subseqSumsOn_iff _ _ _).mp hneg_mem with ⟨I₁, hI1, _, hI1_eq⟩
      have hdisj : Disjoint I₁ I₂ := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        exact (mem_sdiff.mp (hI2 hi2)).2 (hI1 hi1)
      have hzero : ∑ i ∈ I₁ ∪ I₂, a i = 0 := by
        rw [Finset.sum_union hdisj, hI1_eq, neg_add_cancel]
      exact h0 ((mem_subseqSums_iff a 0).mpr ⟨I₁ ∪ I₂, hI2_ne.mono Finset.subset_union_right, hzero⟩)
    have hπ_card : 3 ≤ (subseqSumsOn S₂ (π ∘ a)).card := by
      have := card_subseqSumsOn_ge_card S₂ (π ∘ a) h0_πS2
      omega
    have hne_fib : ∀ j ∈ subseqSumsOn S₂ (π ∘ a), (B_fib j).Nonempty := by
      intro j hj
      rcases (mem_subseqSumsOn_iff _ _ _).mp hj with ⟨I₂, hI2, hI2_ne, hsum⟩
      refine ⟨∑ i ∈ I₂, a i, mem_filter.mpr ⟨(mem_subseqSumsOn_iff _ _ _).mpr ⟨I₂, hI2, hI2_ne, rfl⟩, ?_⟩⟩
      simpa [map_sum] using hsum
    have hsum_le : (A_fib 0).card + ∑ j ∈ subseqSumsOn S₂ (π ∘ a), (A_fib j).card ≤ (subseqSums a).card := by
      rw [hsum_A]
      have hsub : insert 0 (subseqSumsOn S₂ (π ∘ a)) ⊆ Finset.univ := Finset.subset_univ _
      have := Finset.sum_le_sum_of_subset (f := fun j => (A_fib j).card) hsub
      rwa [Finset.sum_insert h0_πS2] at this
    have hfib5 : ∀ j ∈ subseqSumsOn S₂ (π ∘ a), 5 ≤ (A_fib j).card := by
      intro j hj
      have hne := hne_fib j hj
      have hcd := hCD_nz j hne
      have hpos := hne.card_pos
      omega
    have hsum_nz : 3 * 5 ≤ ∑ j ∈ subseqSumsOn S₂ (π ∘ a), (A_fib j).card := by
      calc 3 * 5 ≤ (subseqSumsOn S₂ (π ∘ a)).card * 5 := Nat.mul_le_mul_right 5 hπ_card
        _ = ∑ _j ∈ subseqSumsOn S₂ (π ∘ a), 5 := by simp
        _ ≤ ∑ j ∈ subseqSumsOn S₂ (π ∘ a), (A_fib j).card := Finset.sum_le_sum hfib5
    omega
  · -- Case |S₁| = 3, |S₂| = 4
    have hSig1 : 3 ≤ (subseqSumsOn S₁ a).card := by
      have := card_subseqSumsOn_ge_card S₁ a h0_S1; omega
    have hS2_card : S₂.card = 4 := by omega
    have hcov5 : 5 ≤ (insert 0 (subseqSumsOn S₂ (π ∘ a))).card := by
      have := zmod5_subset_sums_card S₂ (π ∘ a) hS2_nz
      rw [hS2_card] at this
      exact this
    have huniv : insert 0 (subseqSumsOn S₂ (π ∘ a)) = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _ |>.trans (by simp)) hcov5)
    have hfib4 : ∀ j : ZMod 5, j ≠ 0 → 4 ≤ (A_fib j).card := by
      intro j hj
      have hjmem : j ∈ subseqSumsOn S₂ (π ∘ a) := by
        have : j ∈ insert 0 (subseqSumsOn S₂ (π ∘ a)) := huniv ▸ mem_univ j
        exact (mem_insert.mp this).resolve_left hj
      rcases (mem_subseqSumsOn_iff _ _ _).mp hjmem with ⟨I₂, hI2, hI2_ne, hsum⟩
      have hne : (B_fib j).Nonempty :=
        ⟨∑ i ∈ I₂, a i, mem_filter.mpr ⟨(mem_subseqSumsOn_iff _ _ _).mpr ⟨I₂, hI2, hI2_ne, rfl⟩,
          by simpa [map_sum] using hsum⟩⟩
      have hcd := hCD_nz j hne
      have hpos := hne.card_pos
      omega
    rw [hsum_A, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod 5))]
    have hsum_nz : 4 * 4 ≤ ∑ j ∈ Finset.univ.erase (0 : ZMod 5), (A_fib j).card := by
      calc 4 * 4 = ∑ _j ∈ (Finset.univ.erase (0 : ZMod 5)), 4 := by simp
        _ ≤ ∑ j ∈ Finset.univ.erase (0 : ZMod 5), (A_fib j).card :=
            Finset.sum_le_sum fun j hj => hfib4 j (Finset.ne_of_mem_erase hj)
    omega
  · -- Case |S₁| = 2, |S₂| = 5
    have hS2_card : S₂.card = 5 := by omega
    -- Every nonzero coset j has B_fib j nonempty (by Cauchy-Davenport on S₂ of size 5)
    have hcov5 : insert 0 (subseqSumsOn S₂ (π ∘ a)) = Finset.univ := by
      have h := zmod5_subset_sums_card S₂ (π ∘ a) hS2_nz
      rw [hS2_card] at h
      have hle5 : (insert 0 (subseqSumsOn S₂ (π ∘ a))).card ≤ 5 :=
        (Finset.card_le_univ _).trans (by simp)
      exact Finset.eq_univ_of_card _ (by simp only [ZMod.card]; omega)
    have hB_ne_nz : ∀ j : ZMod 5, j ≠ 0 → (B_fib j).Nonempty := by
      intro j hj
      have hjmem : j ∈ subseqSumsOn S₂ (π ∘ a) :=
        (mem_insert.mp (hcov5 ▸ mem_univ j)).resolve_left hj
      rcases (mem_subseqSumsOn_iff _ _ _).mp hjmem with ⟨I₂, hI2, hI2_ne, hsum⟩
      exact ⟨∑ i ∈ I₂, a i, mem_filter.mpr ⟨(mem_subseqSumsOn_iff _ _ _).mpr ⟨I₂, hI2, hI2_ne, rfl⟩,
        by simpa [map_sum] using hsum⟩⟩
    -- Check if |subseqSumsOn S₁ a| ≥ 3 (i.e. the two elements of S₁ are distinct)
    by_cases hSig1_ge3 : 3 ≤ (subseqSumsOn S₁ a).card
    · rw [hsum_A, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod 5))]
      have hsum_nz : 4 * 4 ≤ ∑ j ∈ Finset.univ.erase (0 : ZMod 5), (A_fib j).card := by
        calc 4 * 4 = ∑ _j ∈ (Finset.univ.erase (0 : ZMod 5)), 4 := by simp
          _ ≤ ∑ j ∈ Finset.univ.erase (0 : ZMod 5), (A_fib j).card := by
              apply Finset.sum_le_sum; intro j hj
              have hne := hB_ne_nz j (Finset.ne_of_mem_erase hj)
              have hcd := hCD_nz j hne
              have hpos := hne.card_pos
              omega
      omega
    · have hSig1_ge2 : 2 ≤ (subseqSumsOn S₁ a).card := by
        have := card_subseqSumsOn_ge_card S₁ a h0_S1; omega
      -- Also B_fib 0 is nonempty because |S₂| = 5 = |ZMod 5| so π(S₂) cannot be zero-free
      have hB0_ne : (B_fib 0).Nonempty := by
        by_contra hemp
        have h0_πS2 : 0 ∉ subseqSumsOn S₂ (π ∘ a) := by
          intro hmem
          rcases (mem_subseqSumsOn_iff _ _ _).mp hmem with ⟨I₂, hI2, hI2_ne, hsum⟩
          exact hemp ⟨∑ i ∈ I₂, a i, mem_filter.mpr
            ⟨(mem_subseqSumsOn_iff _ _ _).mpr ⟨I₂, hI2, hI2_ne, rfl⟩, by simpa [map_sum] using hsum⟩⟩
        have hle := card_subseqSumsOn_ge_card S₂ (π ∘ a) h0_πS2
        have hlt : (subseqSumsOn S₂ (π ∘ a)).card ≤ 4 := by
          have hsub : subseqSumsOn S₂ (π ∘ a) ⊆ Finset.univ.erase 0 :=
            fun x hx => mem_erase.mpr ⟨fun h => h0_πS2 (h ▸ hx), mem_univ _⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card] at hc
          exact hc
        omega
      -- Every j has |A_fib j| ≥ 3, and if |B_fib j| ≥ 2 then |A_fib j| ≥ 4!
      have hA_ge3 : ∀ j : ZMod 5, 3 ≤ (A_fib j).card := by
        intro j
        by_cases hj : j = 0
        · subst hj
          have hpos := hB0_ne.card_pos
          omega
        · have hne := hB_ne_nz j hj
          have hcd := hCD_nz j hne
          have hpos := hne.card_pos
          omega
      have hA_ge4 : ∀ j : ZMod 5, 2 ≤ (B_fib j).card → 4 ≤ (A_fib j).card := by
        intro j hBj
        by_cases hj : j = 0
        · subst hj; omega
        · have hne : (B_fib j).Nonempty := Finset.card_pos.mp (by omega)
          have hcd := hCD_nz j hne
          omega
      -- Subcase 1: exists i ≠ j in S₂ with π(a i) = π(a j) and a i ≠ a j
      by_cases hex_pair : ∃ i ∈ S₂, ∃ j ∈ S₂, i ≠ j ∧ π (a i) = π (a j) ∧ a i ≠ a j
      · rcases hex_pair with ⟨i, hi, j, hj, hij, hπeq, hane⟩
        let S₃ := (S₂.erase i).erase j
        have hS3_card : S₃.card = 3 := by
          rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hij.symm, hj⟩),
              Finset.card_erase_of_mem hi, hS2_card]
        let U := (insert 0 (subseqSumsOn S₃ (π ∘ a))).image (fun s => π (a i) + s)
        have hU_card : 4 ≤ U.card := by
          rw [Finset.card_image_of_injective _ (add_right_injective (π (a i)))]
          have hcd := zmod5_subset_sums_card S₃ (π ∘ a)
            (fun k hk => hS2_nz k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk)))
          rw [hS3_card] at hcd
          omega
        have hU_ge2 : ∀ u ∈ U, 2 ≤ (B_fib u).card := by
          intro u hu
          rcases mem_image.mp hu with ⟨s, hs, rfl⟩
          rcases mem_insert.mp hs with rfl | hs'
          · rw [add_zero]
            have hsub : ({a i, a j} : Finset _) ⊆ B_fib (π (a i)) := by
              intro x hx
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact mem_filter.mpr ⟨(mem_subseqSumsOn_iff _ _ _).mpr ⟨{i}, by simp [hi], ⟨i, by simp⟩, by simp⟩, rfl⟩
              · exact mem_filter.mpr ⟨(mem_subseqSumsOn_iff _ _ _).mpr ⟨{j}, by simp [hj], ⟨j, by simp⟩, by simp⟩, hπeq.symm⟩
            calc 2 = ({a i, a j} : Finset _).card := (Finset.card_pair hane).symm
              _ ≤ (B_fib (π (a i))).card := Finset.card_le_card hsub
          · rcases (mem_subseqSumsOn_iff _ _ _).mp hs' with ⟨I, hIS3, _, hIsum⟩
            have hiI : i ∉ I := fun h => (Finset.notMem_erase i S₂) (Finset.mem_of_mem_erase (hIS3 h))
            have hjI : j ∉ I := fun h => (Finset.notMem_erase j (S₂.erase i)) (hIS3 h)
            have hIS2 : I ⊆ S₂ := hIS3.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
            let x₁ := a i + ∑ k ∈ I, a k
            let x₂ := a j + ∑ k ∈ I, a k
            have hx12 : x₁ ≠ x₂ := fun h => hane (add_right_cancel h)
            have hx1 : x₁ ∈ B_fib (π (a i) + s) := by
              refine mem_filter.mpr ⟨(mem_subseqSumsOn_iff _ _ _).mpr
                ⟨insert i I, Finset.insert_subset hi hIS2, Finset.insert_nonempty _ _, by rw [Finset.sum_insert hiI]⟩, ?_⟩
              simp only [x₁, map_add, map_sum]; rw [← hIsum]; rfl
            have hx2 : x₂ ∈ B_fib (π (a i) + s) := by
              refine mem_filter.mpr ⟨(mem_subseqSumsOn_iff _ _ _).mpr
                ⟨insert j I, Finset.insert_subset hj hIS2, Finset.insert_nonempty _ _, by rw [Finset.sum_insert hjI]⟩, ?_⟩
              simp only [x₂, map_add, map_sum]; rw [hπeq, ← hIsum]; rfl
            have hsub : ({x₁, x₂} : Finset _) ⊆ B_fib (π (a i) + s) := by
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            calc 2 = ({x₁, x₂} : Finset _).card := (Finset.card_pair hx12).symm
              _ ≤ (B_fib (π (a i) + s)).card := Finset.card_le_card hsub
        -- ∑_{j} |A_fib j| = ∑_{j ∈ U} |A_fib j| + ∑_{j ∉ U} |A_fib j| >= 4*|U| + 3*(5 - |U|) = 15 + |U| >= 19!
        rw [hsum_A]
        have hpart : ∑ j : ZMod 5, (A_fib j).card =
            (∑ j ∈ U, (A_fib j).card) + ∑ j ∈ Finset.univ \ U, (A_fib j).card := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ U)]
        rw [hpart]
        have h1 : U.card * 4 ≤ ∑ j ∈ U, (A_fib j).card := by
          calc U.card * 4 = ∑ _j ∈ U, 4 := by simp
            _ ≤ ∑ j ∈ U, (A_fib j).card := Finset.sum_le_sum fun j hj => hA_ge4 j (hU_ge2 j hj)
        have h2 : (Finset.univ \ U).card * 3 ≤ ∑ j ∈ Finset.univ \ U, (A_fib j).card := by
          calc (Finset.univ \ U).card * 3 = ∑ _j ∈ Finset.univ \ U, 3 := by simp
            _ ≤ ∑ j ∈ Finset.univ \ U, (A_fib j).card := Finset.sum_le_sum fun j _ => hA_ge3 j
        have hcard_sum : U.card + (Finset.univ \ U).card = 5 := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
          rw [add_comm, Finset.card_univ, ZMod.card] at this
          exact this
        omega
      · -- Subcase 2: whenever i, j ∈ S₂ have π(a i) = π(a j), we have a i = a j.
        push Not at hex_pair
        let e5 : S₂ ≃ Fin 5 := S₂.equivFinOfCardEq hS2_card
        let c : Fin 5 → ZMod 5 := fun k => π (a (e5.symm k).1)
        have hc0 : ∀ k : Fin 5, c k ≠ 0 := fun k => hS2_nz (e5.symm k).1 (e5.symm k).2
        have hcmul : ∀ v : ZMod 5, (Finset.univ.filter fun k : Fin 5 => c k = v).card ≤ 2 := by
          intro v
          by_cases hemp : (Finset.univ.filter fun k : Fin 5 => c k = v).Nonempty
          · rcases hemp with ⟨k₀, hk₀⟩
            have hck₀ : c k₀ = v := (mem_filter.mp hk₀).2
            let i₀ := (e5.symm k₀).1
            have hi₀_nz : a i₀ ≠ 0 := fun h =>
              h0 ((mem_subseqSums_iff a 0).mpr ⟨{i₀}, ⟨i₀, by simp⟩, by simpa using h⟩)
            obtain ⟨d, hd_mem, t, ht⟩ := hcover (a i₀) hi₀_nz
            have hsub_line : ((Finset.univ.filter fun k : Fin 5 => c k = v).image
                (fun k => (e5.symm k).1)) ⊆ lineOf d := by
              intro idx hidx
              rcases mem_image.mp hidx with ⟨k, hk, rfl⟩
              have hck : c k = v := (mem_filter.mp hk).2
              have hπeq : π (a (e5.symm k).1) = π (a i₀) := hck.trans hck₀.symm
              have haeq : a (e5.symm k).1 = a i₀ := by
                by_cases he : (e5.symm k).1 = i₀
                · rw [he]
                · exact hex_pair (e5.symm k).1 (e5.symm k).2 i₀ (e5.symm k₀).2 he hπeq
              exact mem_filter.mpr ⟨mem_univ _, t, haeq.trans ht⟩
            have hinj : Function.Injective (fun k : Fin 5 => (e5.symm k).1) :=
              fun k₁ k₂ h => e5.symm.injective (Subtype.ext h)
            calc (Finset.univ.filter fun k : Fin 5 => c k = v).card
                = ((Finset.univ.filter fun k : Fin 5 => c k = v).image (fun k => (e5.symm k).1)).card :=
                  (Finset.card_image_of_injective _ hinj).symm
              _ ≤ (lineOf d).card := Finset.card_le_card hsub_line
              _ ≤ S₁.card := hd₀_max d hd_mem
              _ = 2 := h2
          · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.card_empty]; omega
        obtain ⟨k₁, k₂, hk12, hcadd, hcov_rem⟩ := zmod5_five_tuple c hc0 hcmul
        let i₁ := (e5.symm k₁).1
        let i₂ := (e5.symm k₂).1
        have hi12 : i₁ ≠ i₂ := fun h => hk12 (e5.symm.injective (Subtype.ext h))
        let t_elt := a i₁ + a i₂
        have ht_nz : t_elt ≠ 0 := by
          intro hzero
          have hpair : ∑ idx ∈ ({i₁, i₂} : Finset (Fin 7)), a idx = 0 := by
            rw [Finset.sum_pair hi12]; exact hzero
          exact h0 ((mem_subseqSums_iff a 0).mpr ⟨{i₁, i₂}, ⟨i₁, by simp⟩, hpair⟩)
        have ht_π : π t_elt = 0 := by
          change π (a i₁ + a i₂) = 0; rw [map_add]; exact hcadd
        -- For every nonzero x ∈ ZMod 5, |B_fib x| ≥ 2 (using s and s + t_elt)
        have hB_ge2_nz : ∀ x : ZMod 5, x ≠ 0 → 2 ≤ (B_fib x).card := by
          intro x hx
          obtain ⟨J, hJ_sub, hJ_ne, hJ_sum⟩ := hcov_rem x hx
          let I : Finset (Fin 7) := J.image (fun k => (e5.symm k).1)
          have hinj : Function.Injective (fun k : Fin 5 => (e5.symm k).1) :=
            fun k₁' k₂' h => e5.symm.injective (Subtype.ext h)
          have hI_S2 : I ⊆ S₂ := by
            intro idx hidx; rcases mem_image.mp hidx with ⟨k, _, rfl⟩; exact (e5.symm k).2
          have hI_ne : I.Nonempty := hJ_ne.image _
          have hi1I : i₁ ∉ I := by
            intro hmem
            rcases mem_image.mp hmem with ⟨k, hk, heq⟩
            have hk_eq : k = k₁ := hinj heq
            exact (Finset.notMem_erase k₁ Finset.univ) (Finset.mem_of_mem_erase (hJ_sub (hk_eq ▸ hk)))
          have hi2I : i₂ ∉ I := by
            intro hmem
            rcases mem_image.mp hmem with ⟨k, hk, heq⟩
            have hk_eq : k = k₂ := hinj heq
            exact (Finset.notMem_erase k₂ (Finset.univ.erase k₁)) (hJ_sub (hk_eq ▸ hk))
          let s := ∑ idx ∈ I, a idx
          have hs_π : π s = x := by
            simp only [s, I, map_sum, Finset.sum_image (fun _ _ _ _ h => hinj h)]
            exact hJ_sum
          have hs_mem : s ∈ B_fib x :=
            mem_filter.mpr ⟨(mem_subseqSumsOn_iff _ _ _).mpr ⟨I, hI_S2, hI_ne, rfl⟩, hs_π⟩
          have hst_mem : s + t_elt ∈ B_fib x := by
            have hdisj : Disjoint ({i₁, i₂} : Finset (Fin 7)) I := by
              rw [Finset.disjoint_left]; intro idx hidx
              simp only [mem_insert, mem_singleton] at hidx
              rcases hidx with rfl | rfl <;> assumption
            have hsub_u : ({i₁, i₂} : Finset (Fin 7)) ∪ I ⊆ S₂ :=
              Finset.union_subset
                (Finset.insert_subset (e5.symm k₁).2 (Finset.singleton_subset_iff.mpr (e5.symm k₂).2))
                hI_S2
            have hsum_u : ∑ idx ∈ ({i₁, i₂} : Finset (Fin 7)) ∪ I, a idx = s + t_elt := by
              rw [Finset.sum_union hdisj, Finset.sum_pair hi12, add_comm]
            refine mem_filter.mpr ⟨(mem_subseqSumsOn_iff _ _ _).mpr
              ⟨{i₁, i₂} ∪ I, hsub_u, hI_ne.mono Finset.subset_union_right, hsum_u⟩, ?_⟩
            rw [map_add, hs_π, ht_π, add_zero]
          have hne : s ≠ s + t_elt := fun h => ht_nz (by simpa using h.symm)
          have hsub : ({s, s + t_elt} : Finset _) ⊆ B_fib x := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          calc 2 = ({s, s + t_elt} : Finset _).card := (Finset.card_pair hne).symm
            _ ≤ (B_fib x).card := Finset.card_le_card hsub
        rw [hsum_A, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod 5))]
        have h0_3 : 3 ≤ (A_fib 0).card := hA_ge3 0
        have hsum_nz : 4 * 4 ≤ ∑ j ∈ Finset.univ.erase (0 : ZMod 5), (A_fib j).card := by
          calc 4 * 4 = ∑ _j ∈ Finset.univ.erase (0 : ZMod 5), 4 := by simp
            _ ≤ ∑ j ∈ Finset.univ.erase (0 : ZMod 5), (A_fib j).card :=
                Finset.sum_le_sum fun j hj => hA_ge4 j (hB_ge2_nz j (Finset.ne_of_mem_erase hj))
        omega

end ZMod5Sq

/-! ### Section 6: Coset Lemmas, Theorem B, Theorem 1.1, Theorem 1.2, and Main H3 -/

section MainTheorems

/-- Helper 6.1: If a i ∉ ⟨a ∘ i.succAbove⟩, then |Σ(a)| ≥ 2|Σ(a')| + 1 -/
lemma card_subseqSums_ge_of_notMem_closure {G : Type*} [AddCommGroup G] [DecidableEq G] {k : ℕ}
    (a : Fin (k + 1) → G) (i : Fin (k + 1)) (h0 : 0 ∉ subseqSums a)
    (hnot : a i ∉ AddSubgroup.closure (Set.range (a ∘ i.succAbove))) :
    2 * (subseqSums (a ∘ i.succAbove)).card + 1 ≤ (subseqSums a).card := by
  let a' := a ∘ i.succAbove
  let H' := AddSubgroup.closure (Set.range a')
  have hsub1 : subseqSums a' ⊆ subseqSums a := by
    intro x hx
    rcases (mem_subseqSums_iff a' x).mp hx with ⟨I, hne, rfl⟩
    refine (mem_subseqSums_iff a _).mpr ⟨I.image i.succAbove, hne.image _, ?_⟩
    rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]
    rfl
  have hsub2 : a i +ᵥ insert 0 (subseqSums a') ⊆ subseqSums a := by
    intro x hx
    rcases Finset.mem_vadd_finset.mp hx with ⟨y, hy, rfl⟩
    rcases mem_insert.mp hy with rfl | hy'
    · refine (mem_subseqSums_iff a _).mpr ⟨{i}, ⟨i, by simp⟩, by simp [vadd_eq_add]⟩
    · rcases (mem_subseqSums_iff a' y).mp hy' with ⟨I, _, rfl⟩
      have hi_not : i ∉ I.image i.succAbove := by
        simp only [mem_image, not_exists, not_and]
        intro j _; exact i.succAbove_ne j
      refine (mem_subseqSums_iff a _).mpr
        ⟨insert i (I.image i.succAbove), Finset.insert_nonempty _ _, ?_⟩
      rw [Finset.sum_insert hi_not, Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]
      rfl
  have hmemH' : ∀ x ∈ insert 0 (subseqSums a'), x ∈ H' := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx'
    · exact H'.zero_mem
    · rcases (mem_subseqSums_iff a' x).mp hx' with ⟨I, _, rfl⟩
      exact H'.sum_mem fun j _ => AddSubgroup.subset_closure ⟨j, rfl⟩
  have hdisj : Disjoint (subseqSums a') (a i +ᵥ insert 0 (subseqSums a')) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_vadd_finset.mp hx2 with ⟨y, hy, hxy⟩
    have hxH : x ∈ H' := hmemH' x (mem_insert_of_mem hx1)
    have hyH : y ∈ H' := hmemH' y hy
    have hai : a i = x - y := by rw [← hxy]; simp [vadd_eq_add]
    exact hnot (hai ▸ H'.sub_mem hxH hyH)
  have h0' : 0 ∉ subseqSums a' := fun h => h0 (hsub1 h)
  calc 2 * (subseqSums a').card + 1
      = (subseqSums a').card + ((subseqSums a').card + 1) := by omega
    _ = (subseqSums a').card + (a i +ᵥ insert 0 (subseqSums a')).card := by
        rw [Finset.card_vadd_finset, Finset.card_insert_of_notMem h0']
    _ = (subseqSums a' ∪ (a i +ᵥ insert 0 (subseqSums a'))).card :=
        (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (subseqSums a).card := Finset.card_le_card (Finset.union_subset hsub1 hsub2)

/-- Helper 6.2: Quotient by an element of order 2 -/
lemma order_two_quotient_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {k : ℕ}
    (a : Fin (k + 1) → G) (i : Fin (k + 1)) (h0 : 0 ∉ subseqSums a)
    (hgen : AddSubgroup.closure (Set.range a) = ⊤) (hord : addOrderOf (a i) = 2)
    [DecidableEq (G ⧸ AddSubgroup.zmultiples (a i))]
    [Fintype (G ⧸ AddSubgroup.zmultiples (a i))] :
    let K := AddSubgroup.zmultiples (a i)
    let a_bar : Fin k → G ⧸ K := QuotientAddGroup.mk' K ∘ a ∘ i.succAbove
    0 ∉ subseqSums a_bar ∧ AddSubgroup.closure (Set.range a_bar) = ⊤ ∧
      2 * (subseqSums a_bar).card + 1 ≤ (subseqSums a).card := by
  classical
  let K := AddSubgroup.zmultiples (a i)
  let π : G →+ G ⧸ K := QuotientAddGroup.mk' K
  let a' := a ∘ i.succAbove
  let a_bar : Fin k → G ⧸ K := π ∘ a'
  have hai_nz : a i ≠ 0 := by
    intro h; rw [h, addOrderOf_zero] at hord; omega
  have h2ai : a i + a i = 0 := by
    have h := addOrderOf_nsmul_eq_zero (a i)
    rw [hord, two_nsmul] at h
    exact h
  have hK_elems : ∀ x ∈ K, x = 0 ∨ x = a i := by
    intro x hx
    rcases hx with ⟨m, rfl⟩
    have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
    have hdiv : m = 2 * (m / 2) + m % 2 := by omega
    have h2m : (2 * (m / 2)) • a i = 0 := by
      rw [mul_comm, mul_zsmul, two_zsmul, h2ai, smul_zero]
    change m • a i = 0 ∨ m • a i = a i
    rw [hdiv, add_zsmul, h2m, zero_add]
    rcases hm with h | h <;> rw [h]
    · left; simp
    · right; simp
  have h0_bar : 0 ∉ subseqSums a_bar := by
    intro hmem
    rcases (mem_subseqSums_iff a_bar 0).mp hmem with ⟨I, hne, hsum⟩
    have hπ : π (∑ j ∈ I, a' j) = 0 := by simpa [a_bar, map_sum] using hsum
    have hmemK : (∑ j ∈ I, a' j) ∈ K := (QuotientAddGroup.eq_zero_iff _).mp hπ
    have hi_not : i ∉ I.image i.succAbove := by
      simp only [mem_image, not_exists, not_and]
      intro j _; exact i.succAbove_ne j
    rcases hK_elems _ hmemK with hzero | heq
    · apply h0
      refine (mem_subseqSums_iff a 0).mpr ⟨I.image i.succAbove, hne.image _, ?_⟩
      rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]
      exact hzero
    · apply h0
      refine (mem_subseqSums_iff a 0).mpr ⟨insert i (I.image i.succAbove), Finset.insert_nonempty _ _, ?_⟩
      rw [Finset.sum_insert hi_not, Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]
      change a i + ∑ j ∈ I, a' j = 0
      rw [heq, h2ai]
  have hgen_bar : AddSubgroup.closure (Set.range a_bar) = ⊤ := by
    rw [eq_top_iff]
    intro q _
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective K q
    have hx : x ∈ AddSubgroup.closure (Set.range a) := hgen ▸ trivial
    have hmap : (AddSubgroup.closure (Set.range a)).map π ≤ AddSubgroup.closure (Set.range a_bar) := by
      rw [AddMonoidHom.map_closure, AddSubgroup.closure_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      by_cases hji : j = i
      · subst hji
        have : π (a j) = 0 := (QuotientAddGroup.eq_zero_iff (a j)).mpr (AddSubgroup.mem_zmultiples (a j))
        rw [this]; exact AddSubgroup.zero_mem _
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
        exact AddSubgroup.subset_closure ⟨m, rfl⟩
    exact hmap ⟨x, hx, rfl⟩
  have hcard : 2 * (subseqSums a_bar).card + 1 ≤ (subseqSums a).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x => π x) (t := Finset.univ) (fun _ _ => mem_univ _)]
    have hsub : insert 0 (subseqSums a_bar) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_le := Finset.sum_le_sum_of_subset
      (f := fun c : G ⧸ K => ((subseqSums a).filter fun x => π x = c).card) hsub
    rw [Finset.sum_insert h0_bar] at hsum_le
    have h0_ge1 : 1 ≤ ((subseqSums a).filter fun x => π x = 0).card := by
      apply Finset.card_pos.mpr
      refine ⟨a i, mem_filter.mpr ⟨(mem_subseqSums_iff a _).mpr ⟨{i}, ⟨i, by simp⟩, by simp⟩, ?_⟩⟩
      exact (QuotientAddGroup.eq_zero_iff (a i)).mpr (AddSubgroup.mem_zmultiples (a i))
    have hnz_ge2 : ∀ c ∈ subseqSums a_bar, 2 ≤ ((subseqSums a).filter fun x => π x = c).card := by
      intro c hc
      rcases (mem_subseqSums_iff a_bar c).mp hc with ⟨I, hne, hsum⟩
      let x := ∑ j ∈ I, a' j
      have hi_not : i ∉ I.image i.succAbove := by
        simp only [mem_image, not_exists, not_and]
        intro j _; exact i.succAbove_ne j
      have hx_mem : x ∈ subseqSums a := by
        refine (mem_subseqSums_iff a x).mpr ⟨I.image i.succAbove, hne.image _, ?_⟩
        rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]
        rfl
      have hxai_mem : x + a i ∈ subseqSums a := by
        refine (mem_subseqSums_iff a (x + a i)).mpr
          ⟨insert i (I.image i.succAbove), Finset.insert_nonempty _ _, ?_⟩
        rw [Finset.sum_insert hi_not, Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h),
          add_comm]
        rfl
      have hxπ : π x = c := by simpa [x, a_bar, map_sum] using hsum
      have hπai : π (a i) = 0 :=
        (QuotientAddGroup.eq_zero_iff (a i)).mpr (AddSubgroup.mem_zmultiples (a i))
      have hxaiπ : π (x + a i) = c := by
        rw [map_add, hxπ, hπai, add_zero]
      have hne_pair : x ≠ x + a i := fun h => hai_nz (by simpa using h.symm)
      have hpair_sub : ({x, x + a i} : Finset G) ⊆ (subseqSums a).filter fun z => π z = c := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_filter.mpr ⟨hx_mem, hxπ⟩
        · exact mem_filter.mpr ⟨hxai_mem, hxaiπ⟩
      calc 2 = ({x, x + a i} : Finset G).card := (Finset.card_pair hne_pair).symm
        _ ≤ ((subseqSums a).filter fun z => π z = c).card := Finset.card_le_card hpair_sub
    have hsum_bar : (subseqSums a_bar).card * 2 ≤
        ∑ c ∈ subseqSums a_bar, ((subseqSums a).filter fun x => π x = c).card := by
      calc (subseqSums a_bar).card * 2 = ∑ _c ∈ subseqSums a_bar, 2 := by simp
        _ ≤ _ := Finset.sum_le_sum hnz_ge2
    omega
  exact ⟨h0_bar, hgen_bar, hcard⟩

/-- Helper 6.3: Coset lower bound when partitioning indices into S_in (in K) and S_out (outside K) -/
lemma card_subseqSums_ge_of_coset_split {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {k : ℕ} (a : Fin k → G) (h0 : 0 ∉ subseqSums a)
    (K : AddSubgroup G) [DecidablePred (· ∈ K)] [DecidableEq (G ⧸ K)] [Fintype (G ⧸ K)] :
    let S_in := Finset.univ.filter fun i : Fin k => a i ∈ K
    let S_out := Finset.univ.filter fun i : Fin k => a i ∉ K
    let π : G →+ G ⧸ K := QuotientAddGroup.mk' K
    let R : Finset (G ⧸ K) := insert 0 (subseqSumsOn S_out (π ∘ a))
    S_in.card + (R.card - 1) * (S_in.card + 1) ≤ (subseqSums a).card := by
  classical
  let S_in := Finset.univ.filter fun i : Fin k => a i ∈ K
  let S_out := Finset.univ.filter fun i : Fin k => a i ∉ K
  let π : G →+ G ⧸ K := QuotientAddGroup.mk' K
  let R : Finset (G ⧸ K) := insert 0 (subseqSumsOn S_out (π ∘ a))
  have h0_in : 0 ∉ subseqSumsOn S_in a := fun h => h0 (subseqSumsOn_mono (Finset.subset_univ S_in) a h)
  have hin_ge : S_in.card ≤ (subseqSumsOn S_in a).card := card_subseqSumsOn_ge_card S_in a h0_in
  have hfib0 : S_in.card ≤ ((subseqSums a).filter fun x => π x = 0).card := by
    refine hin_ge.trans (Finset.card_le_card ?_)
    intro x hx
    refine mem_filter.mpr ⟨subseqSumsOn_mono (Finset.subset_univ S_in) a hx, ?_⟩
    rcases (mem_subseqSumsOn_iff _ _ _).mp hx with ⟨I, hIS, _, rfl⟩
    exact (QuotientAddGroup.eq_zero_iff _).mpr (K.sum_mem fun i hi => (mem_filter.mp (hIS hi)).2)
  have hfib_nz : ∀ c ∈ R.erase 0, S_in.card + 1 ≤ ((subseqSums a).filter fun x => π x = c).card := by
    intro c hc
    have hcnz : c ≠ 0 := Finset.ne_of_mem_erase hc
    have hc_mem : c ∈ subseqSumsOn S_out (π ∘ a) :=
      (mem_insert.mp (Finset.mem_of_mem_erase hc)).resolve_left hcnz
    rcases (mem_subseqSumsOn_iff _ _ _).mp hc_mem with ⟨J, hJ_out, hJ_ne, hJ_sum⟩
    let sJ := ∑ j ∈ J, a j
    have hsJ_π : π sJ = c := by simpa [sJ, map_sum] using hJ_sum
    have hsub : sJ +ᵥ insert 0 (subseqSumsOn S_in a) ⊆ (subseqSums a).filter fun x => π x = c := by
      intro x hx
      rcases Finset.mem_vadd_finset.mp hx with ⟨y, hy, rfl⟩
      rcases mem_insert.mp hy with rfl | hy'
      · refine mem_filter.mpr ⟨?_, by simp [vadd_eq_add, hsJ_π]⟩
        exact (mem_subseqSums_iff a _).mpr ⟨J, hJ_ne, by simp [sJ, vadd_eq_add]⟩
      · rcases (mem_subseqSumsOn_iff _ _ _).mp hy' with ⟨I, hI_in, _, rfl⟩
        have hdisj : Disjoint J I := by
          rw [Finset.disjoint_left]; intro idx hJidx hIidx
          exact (mem_filter.mp (hJ_out hJidx)).2 (mem_filter.mp (hI_in hIidx)).2
        have hπI : π (∑ i ∈ I, a i) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr (K.sum_mem fun i hi => (mem_filter.mp (hI_in hi)).2)
        refine mem_filter.mpr ⟨?_, by simp [vadd_eq_add, map_add, hsJ_π, hπI]⟩
        refine (mem_subseqSums_iff a _).mpr ⟨J ∪ I, hJ_ne.mono Finset.subset_union_left, ?_⟩
        rw [Finset.sum_union hdisj]; rfl
    calc S_in.card + 1 ≤ (subseqSumsOn S_in a).card + 1 := Nat.add_le_add_right hin_ge 1
      _ = (sJ +ᵥ insert 0 (subseqSumsOn S_in a)).card := by
          rw [Finset.card_vadd_finset, Finset.card_insert_of_notMem h0_in]
      _ ≤ ((subseqSums a).filter fun x => π x = c).card := Finset.card_le_card hsub
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => π x) (t := Finset.univ) (fun _ _ => mem_univ _)]
  have hsum_le := Finset.sum_le_sum_of_subset
    (f := fun c : G ⧸ K => ((subseqSums a).filter fun x => π x = c).card) (Finset.subset_univ R)
  have h0R : (0 : G ⧸ K) ∈ R := mem_insert_self _ _
  rw [← Finset.add_sum_erase _ _ h0R] at hsum_le
  have hsum_nz : (R.erase 0).card * (S_in.card + 1) ≤
      ∑ c ∈ R.erase 0, ((subseqSums a).filter fun x => π x = c).card := by
    calc (R.erase 0).card * (S_in.card + 1) = ∑ _c ∈ R.erase 0, (S_in.card + 1) := by simp
      _ ≤ _ := Finset.sum_le_sum hfib_nz
  rw [Finset.card_erase_of_mem h0R] at hsum_nz
  change S_in.card + (R.card - 1) * (S_in.card + 1) ≤ ∑ c : G ⧸ K, ((subseqSums a).filter fun x => π x = c).card
  omega

/-- Helper 6.4: 2 nonzero generators of a group Q with |Q| >= 3 give >= 3 subset sums -/
lemma coset_sum_two_ge_three {Q : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    (hQ : 3 ≤ Fintype.card Q) (x y : Q) (hx : x ≠ 0) (hy : y ≠ 0)
    (hgen : AddSubgroup.closure ({x, y} : Set Q) = ⊤) :
    3 ≤ ({0, x, y, x + y} : Finset Q).card := by
  let R : Finset Q := {0, x, y, x + y}
  by_contra hlt
  have hsub2 : ({0, x} : Finset Q) ⊆ R := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp [R]
  have hcard2 : ({0, x} : Finset Q).card = 2 := Finset.card_pair hx.symm
  have hReq : R = {0, x} := Finset.eq_of_subset_of_card_le hsub2 (by change ¬ 3 ≤ R.card at hlt; omega) |>.symm
  have hy_mem : y ∈ ({0, x} : Finset Q) := hReq ▸ (by simp [R])
  have hyx : y = x := by
    simp only [mem_insert, mem_singleton] at hy_mem
    exact hy_mem.resolve_left hy
  have hxy_mem : x + y ∈ ({0, x} : Finset Q) := hReq ▸ (by simp [R])
  rw [hyx] at hxy_mem
  have h2x : x + x = 0 := by
    simp only [mem_insert, mem_singleton] at hxy_mem
    rcases hxy_mem with h | h
    · exact h
    · exact absurd (by simpa using h) hx
  -- Every element of Q lies in {0, x}
  let H : AddSubgroup Q :=
    { carrier := ({0, x} : Set Q)
      zero_mem' := by simp
      add_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp [h2x]
      neg_mem' := by
        rintro a (rfl | rfl)
        · simp
        · right; exact neg_eq_iff_add_eq_zero.mpr h2x }
  have htop : (⊤ : AddSubgroup Q) ≤ H := by
    rw [← hgen]
    exact (AddSubgroup.closure_le H).mpr (by intro z hz; rcases hz with rfl | rfl <;> simp [H, hyx])
  have huniv : (Finset.univ : Finset Q) ⊆ {0, x} := by
    intro q _
    have hq : q ∈ H := htop trivial
    rcases hq with rfl | rfl <;> simp
  have hle2 : Fintype.card Q ≤ 2 := by
    rw [← Finset.card_univ]
    exact (Finset.card_le_card huniv).trans hcard2.le
  omega

/-- Helper 6.5: 3 nonzero generators of a group Q with |Q| >= 4 give >= 4 subset sums -/
lemma coset_sum_three_ge_four {Q : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    (hQ : 4 ≤ Fintype.card Q) (x y z : Q) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hgen : AddSubgroup.closure ({x, y, z} : Set Q) = ⊤) :
    4 ≤ ({0, x, y, z, x + y, x + z, y + z, x + y + z} : Finset Q).card := by
  let R : Finset Q := {0, x, y, z, x + y, x + z, y + z, x + y + z}
  -- Helper: if some u has 2u = 0 and {x,y,z} ⊆ {0, u}, contradiction with |Q| >= 4
  have hord2_contra : ∀ u : Q, u + u = 0 →
      (x = 0 ∨ x = u) → (y = 0 ∨ y = u) → (z = 0 ∨ z = u) → False := by
    intro u h2u hx' hy' hz'
    let H : AddSubgroup Q :=
      { carrier := ({0, u} : Set Q)
        zero_mem' := by simp
        add_mem' := by rintro a b (rfl | rfl) (rfl | rfl) <;> simp [h2u]
        neg_mem' := by
          rintro a (rfl | rfl)
          · simp
          · right; exact neg_eq_iff_add_eq_zero.mpr h2u }
    have htop : (⊤ : AddSubgroup Q) ≤ H := by
      rw [← hgen]
      exact (AddSubgroup.closure_le H).mpr (by
        intro w hw; rcases hw with rfl | rfl | rfl <;> assumption)
    have huniv : (Finset.univ : Finset Q) ⊆ {0, u} := by
      intro q _
      have hq : q ∈ H := htop trivial
      rcases hq with rfl | rfl <;> simp
    have hle2 : Fintype.card Q ≤ 2 := by
      rw [← Finset.card_univ]
      exact (Finset.card_le_card huniv).trans (Finset.card_le_two)
    omega
  -- Helper: if some u has 3u = 0 and {x,y,z} ⊆ {0, u, u+u}, contradiction with |Q| >= 4
  have hord3_contra : ∀ u : Q, u + u + u = 0 →
      (x = 0 ∨ x = u ∨ x = u + u) → (y = 0 ∨ y = u ∨ y = u + u) → (z = 0 ∨ z = u ∨ z = u + u) →
      False := by
    intro u h3u hx' hy' hz'
    let H : AddSubgroup Q :=
      { carrier := ({0, u, u + u} : Set Q)
        zero_mem' := by simp
        add_mem' := by
          rintro a b (rfl | rfl | rfl) (rfl | rfl | rfl)
          · simp
          · simp
          · simp
          · simp
          · simp
          · left; rw [← add_assoc]; exact h3u
          · simp
          · left; exact h3u
          · right; left; calc (u + u) + (u + u) = (u + u + u) + u := by abel
              _ = u := by rw [h3u, zero_add]
        neg_mem' := by
          rintro a (rfl | rfl | rfl)
          · simp
          · right; right; exact neg_eq_iff_add_eq_zero.mpr (by rw [← add_assoc]; exact h3u)
          · right; left; exact neg_eq_iff_add_eq_zero.mpr h3u }
    have htop : (⊤ : AddSubgroup Q) ≤ H := by
      rw [← hgen]
      exact (AddSubgroup.closure_le H).mpr (by
        intro w hw; rcases hw with rfl | rfl | rfl <;> assumption)
    have huniv : (Finset.univ : Finset Q) ⊆ {0, u, u + u} := by
      intro q _
      have hq : q ∈ H := htop trivial
      rcases hq with rfl | rfl | rfl <;> simp
    have hle3 : Fintype.card Q ≤ 3 := by
      rw [← Finset.card_univ]
      exact (Finset.card_le_card huniv).trans (Finset.card_le_three)
    omega
  by_contra hlt
  change ¬ 4 ≤ R.card at hlt
  have h0x : ({0, x} : Finset Q) ⊆ R := by
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [R]
  have hR_ge2 : 2 ≤ R.card := by
    calc 2 = ({0, x} : Finset Q).card := (Finset.card_pair hx.symm).symm
      _ ≤ R.card := Finset.card_le_card h0x
  have hR_cases : R.card = 2 ∨ R.card = 3 := by omega
  rcases hR_cases with hR2 | hR3
  · have hReq : R = {0, x} :=
      (Finset.eq_of_subset_of_card_le h0x (by rw [hR2, Finset.card_pair hx.symm])).symm
    have hyx : y = x := by
      have : y ∈ ({0, x} : Finset Q) := hReq ▸ (by simp [R])
      exact (by simpa using this : y = 0 ∨ y = x).resolve_left hy
    have hzx : z = x := by
      have : z ∈ ({0, x} : Finset Q) := hReq ▸ (by simp [R])
      exact (by simpa using this : z = 0 ∨ z = x).resolve_left hz
    have h2x : x + x = 0 := by
      have : x + y ∈ ({0, x} : Finset Q) := hReq ▸ (by simp [R])
      rw [hyx] at this
      rcases (by simpa using this : x + x = 0 ∨ x + x = x) with h | h
      · exact h
      · exact absurd (by simpa using h) hx
    exact hord2_contra x h2x (Or.inr rfl) (Or.inr hyx) (Or.inr hzx)
  · -- R.card = 3: R = {0, u, v} with 0, u, v pairwise distinct
    have h0R : (0 : Q) ∈ R := by simp [R]
    have herase2 : (R.erase 0).card = 2 := by rw [Finset.card_erase_of_mem h0R, hR3]
    obtain ⟨u, v, huv, herase_eq⟩ := Finset.card_eq_two.mp herase2
    have hReq : R = {0, u, v} := by
      rw [← Finset.insert_erase h0R, herase_eq]
    have hu0 : u ≠ 0 := by
      have : u ∈ R.erase 0 := herase_eq ▸ by simp
      exact Finset.ne_of_mem_erase this
    have hv0 : v ≠ 0 := by
      have : v ∈ R.erase 0 := herase_eq ▸ by simp
      exact Finset.ne_of_mem_erase this
    have hmem_uv : ∀ w : Q, w ∈ R → w ≠ 0 → w = u ∨ w = v := by
      intro w hw hw0
      rw [hReq] at hw
      simp only [mem_insert, mem_singleton] at hw
      exact hw.resolve_left hw0
    -- Helper: when two of x,y,z equal a and the third equals b (with R = {0, a, b}), contradiction!
    have hpair : ∀ a b : Q, a ≠ 0 → b ≠ 0 → a ≠ b → R = {0, a, b} →
        a + a ∈ R → a + b ∈ R →
        (x = a ∨ x = b) → (y = a ∨ y = b) → (z = a ∨ z = b) → False := by
      intro a b ha0 hb0 hab hRab h2a hab_mem hx' hy' hz'
      have h2a_mem : a + a = 0 ∨ a + a = a ∨ a + a = b := by
        rw [hRab] at h2a; simpa using h2a
      rcases h2a_mem with h2a0 | h2aa | h2ab
      · rw [hRab] at hab_mem
        rcases (by simpa using hab_mem : a + b = 0 ∨ a + b = a ∨ a + b = b) with h1 | h2 | h3
        · have hba : b = a := by
            calc b = (a + a) + b := by rw [h2a0, zero_add]
              _ = a + (a + b) := add_assoc _ _ _
              _ = a := by rw [h1, add_zero]
          exact hab hba.symm
        · exact hb0 (by simpa using h2)
        · exact ha0 (by simpa using h3)
      · exact ha0 (by simpa using h2aa)
      · have h3a : a + a + a = 0 := by
          rw [hRab, ← h2ab] at hab_mem
          have hdisj : a + (a + a) = 0 ∨ a + a = 0 ∨ a = 0 := by simpa using hab_mem
          rcases hdisj with h1 | h2 | h3
          · rw [add_assoc]; exact h1
          · exact absurd (h2ab ▸ h2) hb0
          · exact absurd h3 ha0
        exact hord3_contra a h3a
          (by rcases hx' with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (h.trans h2ab.symm)))
          (by rcases hy' with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (h.trans h2ab.symm)))
          (by rcases hz' with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (h.trans h2ab.symm)))
    have hxuv : x = u ∨ x = v := hmem_uv x (by simp [R]) hx
    have hyuv : y = u ∨ y = v := hmem_uv y (by simp [R]) hy
    have hzuv : z = u ∨ z = v := hmem_uv z (by simp [R]) hz
    have hRvu : R = {0, v, u} := by
      rw [hReq]; ext w; simp only [mem_insert, mem_singleton]; exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
    have hcase_eq : ∀ a b : Q, a ≠ 0 → b ≠ 0 → a ≠ b → R = {0, a, b} →
        x = a → y = a → z = a → False := by
      intro a b ha0 hb0 hab hRab hx' hy' hz'
      have h2a : a + a ∈ R := by
        have h : x + y ∈ R := by simp [R]
        rwa [hx', hy'] at h
      rw [hRab] at h2a
      rcases (by simpa using h2a : a + a = 0 ∨ a + a = a ∨ a + a = b) with h1 | h2 | h3
      · exact hord2_contra a h1 (Or.inr hx') (Or.inr hy') (Or.inr hz')
      · exact ha0 (by simpa using h2)
      · have h3a : a + a + a ∈ R := by
          have h : x + y + z ∈ R := by simp [R]
          rwa [hx', hy', hz'] at h
        rw [hRab, ← h3] at h3a
        have hdisj : a + a + a = 0 ∨ a + a = 0 ∨ a = 0 := by simpa [add_assoc] using h3a
        rcases hdisj with k1 | k2 | k3
        · exact hord3_contra a k1 (Or.inr (Or.inl hx')) (Or.inr (Or.inl hy')) (Or.inr (Or.inl hz'))
        · exact hb0 (h3 ▸ k2)
        · exact ha0 k3
    rcases hxuv with hx1 | hx2 <;> rcases hyuv with hy1 | hy2 <;> rcases hzuv with hz1 | hz2
    · exact hcase_eq u v hu0 hv0 huv hReq hx1 hy1 hz1
    · exact hpair u v hu0 hv0 huv hReq
        (by have h : x + y ∈ R := by simp [R]
            rwa [hx1, hy1] at h)
        (by have h : x + z ∈ R := by simp [R]
            rwa [hx1, hz2] at h)
        (Or.inl hx1) (Or.inl hy1) (Or.inr hz2)
    · exact hpair u v hu0 hv0 huv hReq
        (by have h : x + z ∈ R := by simp [R]
            rwa [hx1, hz1] at h)
        (by have h : x + y ∈ R := by simp [R]
            rwa [hx1, hy2] at h)
        (Or.inl hx1) (Or.inr hy2) (Or.inl hz1)
    · exact hpair v u hv0 hu0 huv.symm hRvu
        (by have h : y + z ∈ R := by simp [R]
            rwa [hy2, hz2] at h)
        (by have h : x + y ∈ R := by simp [R]
            rw [hx1, hy2, add_comm] at h; exact h)
        (Or.inr hx1) (Or.inl hy2) (Or.inl hz2)
    · exact hpair u v hu0 hv0 huv hReq
        (by have h : y + z ∈ R := by simp [R]
            rwa [hy1, hz1] at h)
        (by have h : x + y ∈ R := by simp [R]
            rw [hx2, hy1, add_comm] at h; exact h)
        (Or.inr hx2) (Or.inl hy1) (Or.inl hz1)
    · exact hpair v u hv0 hu0 huv.symm hRvu
        (by have h : x + z ∈ R := by simp [R]
            rwa [hx2, hz2] at h)
        (by have h : x + y ∈ R := by simp [R]
            rwa [hx2, hy1] at h)
        (Or.inl hx2) (Or.inr hy1) (Or.inl hz2)
    · exact hpair v u hv0 hu0 huv.symm hRvu
        (by have h : x + y ∈ R := by simp [R]
            rwa [hx2, hy2] at h)
        (by have h : x + z ∈ R := by simp [R]
            rwa [hx2, hz1] at h)
        (Or.inl hx2) (Or.inl hy2) (Or.inr hz1)
    · exact hcase_eq v u hv0 hu0 huv.symm hRvu hx2 hy2 hz2

def Bad1 {G : Type*} [AddCommGroup G] {k : ℕ} (a : Fin k → G) : Prop :=
  ∃ K : AddSubgroup G, IsAddCyclic K ∧ Nat.card {i : Fin k // a i ∉ K} ≤ 1

def Bad2 {G : Type*} [AddCommGroup G] {k : ℕ} (a : Fin k → G) : Prop :=
  ∃ K : AddSubgroup G, IsAddCyclic K ∧ Nat.card {i : Fin k // a i ∉ K} ≤ 2

private lemma isAddCyclic_zmultiples_aux {G : Type*} [AddCommGroup G] (g : G) :
    IsAddCyclic (AddSubgroup.zmultiples g) := by
  refine ⟨⟨g, AddSubgroup.mem_zmultiples g⟩, ?_⟩
  rintro ⟨_, ⟨m, rfl⟩⟩
  exact ⟨m, Subtype.ext rfl⟩

private lemma addOrderOf_ge_two {G : Type*} [AddCommGroup G] [Fintype G] {g : G} (hg : g ≠ 0) :
    2 ≤ addOrderOf g := by
  have hpos : 0 < addOrderOf g := by
    rw [← Nat.card_zmultiples]
    exact Nat.card_pos
  have hne1 : addOrderOf g ≠ 1 := by
    intro h1
    have h0 := addOrderOf_nsmul_eq_zero g
    rw [h1, one_nsmul] at h0
    exact hg h0
  omega

private lemma isAddCyclic_of_coExp_eq_one {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : HasRankLeTwo G) (h1 : coExp G = 1) : IsAddCyclic G := by
  obtain ⟨_, _, _, _, ⟨eqv⟩⟩ := rankLeTwo_params hG
  rw [h1] at eqv
  have hcyc1 : IsAddCyclic (ZMod 1 × ZMod (AddMonoid.exponent G)) := by
    refine ⟨(0, 1), ?_⟩
    rintro ⟨x, y⟩; refine ⟨y.val, ?_⟩
    ext
    · exact Subsingleton.elim _ _
    · simp
  obtain ⟨g₀, hg₀⟩ := hcyc1
  refine ⟨eqv.symm g₀, fun y => ?_⟩
  obtain ⟨m, hm⟩ := hg₀ (eqv y)
  refine ⟨m, ?_⟩
  dsimp only at hm ⊢
  rw [← map_zsmul, hm, eqv.symm_apply_apply]

private lemma closure_range_restrict {G : Type*} [AddCommGroup G] {k : ℕ} (a : Fin k → G) :
    let H := AddSubgroup.closure (Set.range a)
    let aH : Fin k → H := fun j => ⟨a j, AddSubgroup.subset_closure ⟨j, rfl⟩⟩
    AddSubgroup.closure (Set.range aH) = ⊤ := by
  intro H aH
  rw [eq_top_iff]; rintro ⟨x, hx⟩ _
  have hmap : (AddSubgroup.closure (Set.range aH)).map H.subtype = H := by
    rw [AddMonoidHom.map_closure]; congr 1; ext z; simp [aH]
  rw [← hmap] at hx
  rcases hx with ⟨w, hw, hwx⟩
  have heq : w = ⟨x, hx⟩ := Subtype.ext hwx
  exact heq ▸ hw

/-- Theorem B (Olson-White / Yuan): Any zero-free generating sequence of length k >= 2 in a
    non-cyclic rank-2 finite abelian group has >= 2k - 1 nonempty subsequence sums. -/
theorem theorem_B : ∀ k : ℕ, 2 ≤ k →
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      HasRankLeTwo G → 2 ≤ coExp G →
      ∀ (a : Fin k → G), 0 ∉ subseqSums a → AddSubgroup.closure (Set.range a) = ⊤ →
        2 * k - 1 ≤ (subseqSums a).card := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hk G _ _ _ hG hco a h0 hgen
    classical
    by_cases hk1 : k = 1
    · subst hk1
      have hne0 : a 0 ≠ 0 := fun h => h0 ((mem_subseqSums_iff a 0).mpr ⟨{0}, ⟨0, by simp⟩, by simpa using h⟩)
      have hne1 : a 1 ≠ 0 := fun h => h0 ((mem_subseqSums_iff a 0).mpr ⟨{1}, ⟨1, by simp⟩, by simpa using h⟩)
      have h01 : a 0 ≠ a 1 := by
        intro heq
        have hcyc : IsAddCyclic (⊤ : AddSubgroup G) := by
          refine ⟨⟨a 0, trivial⟩, ?_⟩
          rintro ⟨x, _⟩
          have hx : x ∈ AddSubgroup.closure (Set.range a) := hgen ▸ trivial
          have hsub : AddSubgroup.closure (Set.range a) ≤ AddSubgroup.zmultiples (a 0) := by
            rw [AddSubgroup.closure_le]
            rintro _ ⟨j, rfl⟩
            fin_cases j
            · exact AddSubgroup.mem_zmultiples (a 0)
            · change a 1 ∈ AddSubgroup.zmultiples (a 0)
              rw [← heq]; exact AddSubgroup.mem_zmultiples (a 0)
          rcases hsub hx with ⟨m, hm⟩
          exact ⟨m, Subtype.ext hm⟩
        have hle := coExp_le_card_quotient_of_cyclic hG (⊤ : AddSubgroup G) hcyc
        have hsub_q : Subsingleton (G ⧸ (⊤ : AddSubgroup G)) := ⟨fun x y => by
          obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
          obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
          exact QuotientAddGroup.eq.mpr trivial⟩
        have hq1 : Fintype.card (G ⧸ (⊤ : AddSubgroup G)) ≤ 1 :=
          Fintype.card_le_one_iff_subsingleton.mpr hsub_q
        omega
      have h0_01 : a 0 ≠ a 0 + a 1 := fun h => hne1 (by simpa using h.symm)
      have h1_01 : a 1 ≠ a 0 + a 1 := fun h => hne0 (by
        have := congrArg (· - a 1) h; simpa using this.symm)
      have hsub : ({a 0, a 1, a 0 + a 1} : Finset G) ⊆ subseqSums a := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact (mem_subseqSums_iff a _).mpr ⟨{0}, ⟨0, by simp⟩, by simp⟩
        · exact (mem_subseqSums_iff a _).mpr ⟨{1}, ⟨1, by simp⟩, by simp⟩
        · exact (mem_subseqSums_iff a _).mpr
            ⟨{0, 1}, ⟨0, by simp⟩, by rw [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]⟩
      calc 2 * (1 + 1) - 1 = 3 := by decide
        _ = ({a 0, a 1, a 0 + a 1} : Finset G).card := by
            rw [Finset.card_insert_of_notMem (by simp [h01, h0_01]),
                Finset.card_insert_of_notMem (by simp [h1_01]), Finset.card_singleton]
        _ ≤ (subseqSums a).card := Finset.card_le_card hsub
    · have hk2 : 2 ≤ k := by omega
      by_cases hex_cyc : ∃ i : Fin (k + 1),
          coExp (AddSubgroup.closure (Set.range (a ∘ i.succAbove))) < 2
      · rcases hex_cyc with ⟨i, hi_lt⟩
        let H' := AddSubgroup.closure (Set.range (a ∘ i.succAbove))
        change coExp H' < 2 at hi_lt
        have hnot : a i ∉ H' := by
          intro hmem
          have htop : H' = ⊤ := by
            rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
            rintro _ ⟨j, rfl⟩
            by_cases hji : j = i
            · exact hji ▸ hmem
            · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
              exact AddSubgroup.subset_closure ⟨m, rfl⟩
          have heqv : H' ≃+ G := (AddEquiv.subsemigroupCongr (by rw [htop])).trans AddSubgroup.topEquiv
          have hco_eq : coExp H' = coExp G := by
            simp only [coExp, Fintype.card_congr heqv.toEquiv, addEquiv_exponent_eq heqv]
          omega
        have h1 := card_subseqSums_ge_of_notMem_closure a i h0 hnot
        have h0' : 0 ∉ subseqSums (a ∘ i.succAbove) := by
          intro hm; apply h0
          rcases (mem_subseqSums_iff _ 0).mp hm with ⟨I, hne, hsum⟩
          refine (mem_subseqSums_iff a 0).mpr ⟨I.image i.succAbove, hne.image _, ?_⟩
          rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]; exact hsum
        have h2 := card_subseqSums_ge_length (a ∘ i.succAbove) h0'
        omega
      · push Not at hex_cyc
        by_contra hlt
        let A := subseqSums a
        have hA_le : A.card ≤ 2 * k := by change (subseqSums a).card ≤ 2 * k; omega
        have hdrop : ∀ i : Fin (k + 1), 2 * k - 1 ≤ (subseqSums (a ∘ i.succAbove)).card := by
          intro i
          let a' := a ∘ i.succAbove
          let H' := AddSubgroup.closure (Set.range a')
          let aH : Fin k → H' := fun j => ⟨a' j, AddSubgroup.subset_closure ⟨j, rfl⟩⟩
          have h0' : 0 ∉ subseqSums a' := by
            intro hm; apply h0
            rcases (mem_subseqSums_iff a' 0).mp hm with ⟨I, hne, hsum⟩
            refine (mem_subseqSums_iff a 0).mpr ⟨I.image i.succAbove, hne.image _, ?_⟩
            rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]; exact hsum
          have h0H : 0 ∉ subseqSums aH := by
            intro hm; apply h0'
            have := subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩)
            rw [← this]; exact mem_image.mpr ⟨0, hm, rfl⟩
          have hIH := ih hk2 H' (hasRankLeTwo_subgroup hG H') (hex_cyc i) aH h0H (closure_range_restrict a')
          have hcard_eq : (subseqSums aH).card = (subseqSums a').card := by
            rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩),
                Finset.card_image_of_injective _ Subtype.val_injective]
          change 2 * k - 1 ≤ (subseqSums a').card
          omega
        let X : Finset G := Finset.univ.image a
        have hX0 : (0 : G) ∉ X := by
          intro hmem
          rcases mem_image.mp hmem with ⟨i, _, hi⟩
          exact h0 ((mem_subseqSums_iff a 0).mpr ⟨{i}, ⟨i, by simp⟩, by simpa using hi⟩)
        have hXgen : AddSubgroup.closure (X : Set G) = ⊤ := by
          have : (X : Set G) = Set.range a := by ext x; simp [X]
          rw [this]; exact hgen
        have hXbd : ∀ x ∈ X, ((x +ᵥ A) \ A).card ≤ 1 := by
          intro x hx
          rcases mem_image.mp hx with ⟨i, _, rfl⟩
          have h1 := card_vadd_sdiff_le_sub_succAbove a i
          have h2 := hdrop i
          change ((a i +ᵥ A) \ A).card ≤ A.card - (subseqSums (a ∘ i.succAbove)).card at h1
          omega
        let Y : Finset G := {a 0}
        let H := AddSubgroup.closure (Y : Set G)
        have hYX : Y ⊆ X := Finset.singleton_subset_iff.mpr (mem_image.mpr ⟨0, mem_univ _, rfl⟩)
        have hH_eq : H = AddSubgroup.zmultiples (a 0) := by
          simp [H, Y, AddSubgroup.zmultiples_eq_closure]
        have hH_cyc : IsAddCyclic H := by
          rw [hH_eq]; exact isAddCyclic_zmultiples_aux (a 0)
        have hH_card : 2 ≤ Fintype.card H := by
          have ha0 : a 0 ≠ 0 := fun h => h0 ((mem_subseqSums_iff a 0).mpr ⟨{0}, ⟨0, by simp⟩, by simpa using h⟩)
          have hord : 2 ≤ addOrderOf (a 0) := addOrderOf_ge_two ha0
          have hc : Fintype.card H = addOrderOf (a 0) := by
            rw [← Nat.card_eq_fintype_card, hH_eq, Nat.card_zmultiples]
          omega
        have hQ_card : 2 ≤ Fintype.card (G ⧸ H) :=
          hco.trans (coExp_le_card_quotient_of_cyclic hG H hH_cyc)
        have h29 := min_card_le_sq 1 le_rfl X Y A hX0 hXgen hYX hXbd H rfl hH_card hQ_card
        have hA_ge3 : 3 ≤ A.card := by
          have := card_subseqSums_ge_length a h0; change k + 1 ≤ A.card at this; omega
        have hcompl_le1 : (Finset.univ \ A).card ≤ 1 := by
          rcases min_le_iff.mp h29 with h1 | h2 <;> omega
        have hcardG_le : Fintype.card G ≤ A.card + 1 := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
          rw [Finset.card_univ] at this
          omega
        obtain ⟨hd, he, hde, hcardG, _⟩ := rankLeTwo_params hG
        have he_ge2 : 2 ≤ AddMonoid.exponent G := hco.trans (Nat.le_of_dvd (by omega) hde)
        have hdav := davenport_rankLeTwo hG a h0
        have hmul : 2 * coExp G + 2 * AddMonoid.exponent G ≤ coExp G * AddMonoid.exponent G + 4 := by
          nlinarith
        omega

/-- Theorem 1.1 (Yuan 2009): Rank-2 with coExp >= 3, not Bad1 -> |Σ(a)| >= 3k - 4 -/
theorem theorem_1_1 : ∀ k : ℕ, 2 ≤ k →
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      HasRankLeTwo G → 3 ≤ coExp G →
      ∀ (a : Fin k → G), 0 ∉ subseqSums a → AddSubgroup.closure (Set.range a) = ⊤ →
        ¬ Bad1 a → 3 * k - 4 ≤ (subseqSums a).card := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hk G _ _ _ hG hco a h0 hgen hnotbad
    classical
    by_cases hk2 : k ≤ 2
    · have hB := theorem_B (k + 1) hk G hG (by omega) a h0 hgen
      omega
    · have hk3 : 3 ≤ k := by omega
      by_cases hex2 : ∃ i : Fin (k + 1), addOrderOf (a i) = 2
      · rcases hex2 with ⟨i, hord⟩
        let K := AddSubgroup.zmultiples (a i)
        obtain ⟨h0_bar, hgen_bar, hcard_bar⟩ := order_two_quotient_bound a i h0 hgen hord
        have hco_bar : 2 ≤ coExp (G ⧸ K) := coExp_quot_order_two_ge_two hG hco (a i) hord
        have hB := theorem_B k (by omega) (G ⧸ K) (hasRankLeTwo_quotient hG K) hco_bar
          (QuotientAddGroup.mk' K ∘ a ∘ i.succAbove) h0_bar hgen_bar
        change 2 * (subseqSums (QuotientAddGroup.mk' K ∘ a ∘ i.succAbove)).card + 1 ≤
          (subseqSums a).card at hcard_bar
        omega
      · push Not at hex2
        by_cases hex_small : ∃ i : Fin (k + 1),
            coExp (AddSubgroup.closure (Set.range (a ∘ i.succAbove))) < 3
        · rcases hex_small with ⟨i, hi_lt⟩
          let a' := a ∘ i.succAbove
          let H' := AddSubgroup.closure (Set.range a')
          change coExp H' < 3 at hi_lt
          have hH'_rk := hasRankLeTwo_subgroup hG H'
          obtain ⟨hd', _, _, _, _⟩ := rankLeTwo_params hH'_rk
          by_cases hd1 : coExp H' = 1
          · exfalso; apply hnotbad
            refine ⟨H', isAddCyclic_of_coExp_eq_one hH'_rk hd1, ?_⟩
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            have hsub : (Finset.univ.filter fun j : Fin (k + 1) => a j ∉ H') ⊆ {i} := by
              intro j hj
              have hjn : a j ∉ H' := (mem_filter.mp hj).2
              by_contra hji
              have hji' : j ≠ i := by simpa using hji
              obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji'
              exact hjn (AddSubgroup.subset_closure ⟨m, rfl⟩)
            exact (Finset.card_le_card hsub).trans (by simp)
          · have hco2 : 2 ≤ coExp H' := by omega
            have hnot : a i ∉ H' := by
              intro hmem
              have htop : H' = ⊤ := by
                rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
                rintro _ ⟨j, rfl⟩
                by_cases hji : j = i
                · exact hji ▸ hmem
                · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
                  exact AddSubgroup.subset_closure ⟨m, rfl⟩
              have heqv : H' ≃+ G := (AddEquiv.subsemigroupCongr (by rw [htop])).trans AddSubgroup.topEquiv
              have hco_eq : coExp H' = coExp G := by
                simp only [coExp, Fintype.card_congr heqv.toEquiv, addEquiv_exponent_eq heqv]
              omega
            let aH : Fin k → H' := fun j => ⟨a' j, AddSubgroup.subset_closure ⟨j, rfl⟩⟩
            have h0' : 0 ∉ subseqSums a' := by
              intro hm; apply h0
              rcases (mem_subseqSums_iff a' 0).mp hm with ⟨I, hne, hsum⟩
              refine (mem_subseqSums_iff a 0).mpr ⟨I.image i.succAbove, hne.image _, ?_⟩
              rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]; exact hsum
            have h0H : 0 ∉ subseqSums aH := by
              intro hm; apply h0'
              rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩)]
              exact mem_image.mpr ⟨0, hm, rfl⟩
            have hB := theorem_B k (by omega) H' hH'_rk hco2 aH h0H (closure_range_restrict a')
            have hcard_eq : (subseqSums aH).card = (subseqSums a').card := by
              rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩),
                  Finset.card_image_of_injective _ Subtype.val_injective]
            have h1 := card_subseqSums_ge_of_notMem_closure a i h0 hnot
            change 2 * (subseqSums a').card + 1 ≤ (subseqSums a).card at h1
            omega
        · push Not at hex_small
          by_cases hex_bad : ∃ i : Fin (k + 1), Bad1 (a ∘ i.succAbove)
          · rcases hex_bad with ⟨i, K, hK_cyc, hK_le1⟩
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hK_le1
            let S_in := Finset.univ.filter fun j : Fin (k + 1) => a j ∈ K
            let S_out := Finset.univ.filter fun j : Fin (k + 1) => a j ∉ K
            have hSout_ge2 : 2 ≤ S_out.card := by
              by_contra hlt
              apply hnotbad
              refine ⟨K, hK_cyc, ?_⟩
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
              change S_out.card ≤ 1; omega
            have hSout_le2 : S_out.card ≤ 2 := by
              have hsub : S_out.erase i ⊆ (Finset.univ.filter fun m : Fin k => a (i.succAbove m) ∉ K).image i.succAbove := by
                intro j hj
                rcases mem_erase.mp hj with ⟨hji, hjout⟩
                obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
                exact mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hjout).2⟩, rfl⟩
              have h1 := ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hK_le1
              have h2 := Finset.pred_card_le_card_erase (s := S_out) (a := i)
              omega
            have hSout_eq2 : S_out.card = 2 := by omega
            have hSin_eq : S_in.card = k - 1 := by
              have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k + 1))))
                (p := fun j => a j ∈ K)
              rw [Finset.card_univ, Fintype.card_fin] at hpart
              change S_in.card + S_out.card = k + 1 at hpart
              omega
            obtain ⟨j₁, j₂, hj12, hSout_pair⟩ := Finset.card_eq_two.mp hSout_eq2
            let π : G →+ G ⧸ K := QuotientAddGroup.mk' K
            have hQ_ge3 : 3 ≤ Fintype.card (G ⧸ K) :=
              hco.trans (coExp_le_card_quotient_of_cyclic hG K hK_cyc)
            have hj1_nz : π (a j₁) ≠ 0 := by
              intro hz
              have hj1_out : j₁ ∈ S_out := hSout_pair ▸ by simp
              exact (mem_filter.mp hj1_out).2 ((QuotientAddGroup.eq_zero_iff _).mp hz)
            have hj2_nz : π (a j₂) ≠ 0 := by
              intro hz
              have hj2_out : j₂ ∈ S_out := hSout_pair ▸ by simp
              exact (mem_filter.mp hj2_out).2 ((QuotientAddGroup.eq_zero_iff _).mp hz)
            have hQ_gen : AddSubgroup.closure ({π (a j₁), π (a j₂)} : Set (G ⧸ K)) = ⊤ := by
              rw [eq_top_iff]; intro q _
              obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective K q
              have hx : x ∈ AddSubgroup.closure (Set.range a) := hgen ▸ trivial
              have hmap : (AddSubgroup.closure (Set.range a)).map π ≤
                  AddSubgroup.closure ({π (a j₁), π (a j₂)} : Set (G ⧸ K)) := by
                rw [AddMonoidHom.map_closure, AddSubgroup.closure_le]
                rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
                by_cases hjK : a j ∈ K
                · have hπ0 : π (a j) = 0 := (QuotientAddGroup.eq_zero_iff (a j)).mpr hjK
                  rw [hπ0]; exact AddSubgroup.zero_mem _
                · have hjout : j ∈ S_out := mem_filter.mpr ⟨mem_univ _, hjK⟩
                  rw [hSout_pair] at hjout
                  simp only [mem_insert, mem_singleton] at hjout
                  rcases hjout with rfl | rfl <;> exact AddSubgroup.subset_closure (by simp)
              exact hmap ⟨x, hx, rfl⟩
            have hR_ge3 : 3 ≤ (insert 0 (subseqSumsOn S_out (π ∘ a))).card := by
              have hsub4 : ({0, π (a j₁), π (a j₂), π (a j₁) + π (a j₂)} : Finset (G ⧸ K)) ⊆
                  insert 0 (subseqSumsOn S_out (π ∘ a)) := by
                intro q hq; simp only [mem_insert, mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl
                · exact mem_insert_self _ _
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
                    ⟨{j₁}, by rw [hSout_pair]; simp, ⟨j₁, by simp⟩, by simp⟩)
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
                    ⟨{j₂}, by rw [hSout_pair]; simp, ⟨j₂, by simp⟩, by simp⟩)
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
                    ⟨{j₁, j₂}, by rw [hSout_pair], ⟨j₁, by simp⟩, by rw [Finset.sum_pair hj12]; rfl⟩)
              exact (coset_sum_two_ge_three hQ_ge3 (π (a j₁)) (π (a j₂)) hj1_nz hj2_nz hQ_gen).trans
                (Finset.card_le_card hsub4)
            have hcos := card_subseqSums_ge_of_coset_split a h0 K
            dsimp only at hcos
            change S_in.card + ((insert 0 (subseqSumsOn S_out (π ∘ a))).card - 1) * (S_in.card + 1) ≤
              (subseqSums a).card at hcos
            have h2mul : 2 * (S_in.card + 1) ≤ ((insert 0 (subseqSumsOn S_out (π ∘ a))).card - 1) * (S_in.card + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          · push Not at hex_bad
            by_contra hlt
            let A := subseqSums a
            have hA_le : A.card + 2 ≤ 3 * k := by change (subseqSums a).card + 2 ≤ 3 * k; omega
            have hdrop : ∀ i : Fin (k + 1), 3 * k - 4 ≤ (subseqSums (a ∘ i.succAbove)).card := by
              intro i
              let a' := a ∘ i.succAbove
              let H' := AddSubgroup.closure (Set.range a')
              let aH : Fin k → H' := fun j => ⟨a' j, AddSubgroup.subset_closure ⟨j, rfl⟩⟩
              have h0' : 0 ∉ subseqSums a' := by
                intro hm; apply h0
                rcases (mem_subseqSums_iff a' 0).mp hm with ⟨I, hne, hsum⟩
                refine (mem_subseqSums_iff a 0).mpr ⟨I.image i.succAbove, hne.image _, ?_⟩
                rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]; exact hsum
              have h0H : 0 ∉ subseqSums aH := by
                intro hm; apply h0'
                rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩)]
                exact mem_image.mpr ⟨0, hm, rfl⟩
              have hnotbadH : ¬ Bad1 aH := by
                rintro ⟨K, hK_cyc, hK_le1⟩
                rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hK_le1
                apply hex_bad i
                refine ⟨K.map H'.subtype, ?_, ?_⟩
                · obtain ⟨g, hg⟩ := hK_cyc
                  refine ⟨⟨g.1.1, ⟨g.1, g.2, rfl⟩⟩, ?_⟩
                  rintro ⟨x, ⟨y, hy, rfl⟩⟩
                  obtain ⟨m, hm⟩ := hg ⟨y, hy⟩
                  exact ⟨m, Subtype.ext (congrArg (fun z : K => z.1.1) hm)⟩
                · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
                  refine (Finset.card_le_card ?_).trans hK_le1
                  intro j hj
                  refine mem_filter.mpr ⟨mem_univ _, fun hmem => (mem_filter.mp hj).2 ?_⟩
                  exact ⟨aH j, hmem, rfl⟩
              have hIH := ih (by omega) H' (hasRankLeTwo_subgroup hG H') (hex_small i) aH h0H
                (closure_range_restrict a') hnotbadH
              have hcard_eq : (subseqSums aH).card = (subseqSums a').card := by
                rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩),
                    Finset.card_image_of_injective _ Subtype.val_injective]
              change 3 * k - 4 ≤ (subseqSums a').card
              omega
            let X : Finset G := Finset.univ.image a
            have hX0 : (0 : G) ∉ X := by
              intro hmem; rcases mem_image.mp hmem with ⟨i, _, hi⟩
              exact h0 ((mem_subseqSums_iff a 0).mpr ⟨{i}, ⟨i, by simp⟩, by simpa using hi⟩)
            have hXgen : AddSubgroup.closure (X : Set G) = ⊤ := by
              have : (X : Set G) = Set.range a := by ext x; simp [X]
              rw [this]; exact hgen
            have hXbd : ∀ x ∈ X, ((x +ᵥ A) \ A).card ≤ 2 := by
              intro x hx; rcases mem_image.mp hx with ⟨i, _, rfl⟩
              have h1 := card_vadd_sdiff_le_sub_succAbove a i
              have h2 := hdrop i
              change ((a i +ᵥ A) \ A).card ≤ A.card - (subseqSums (a ∘ i.succAbove)).card at h1
              omega
            let Y : Finset G := {a 0}
            let H := AddSubgroup.closure (Y : Set G)
            have hYX : Y ⊆ X := Finset.singleton_subset_iff.mpr (mem_image.mpr ⟨0, mem_univ _, rfl⟩)
            have hH_eq : H = AddSubgroup.zmultiples (a 0) := by
              simp [H, Y, AddSubgroup.zmultiples_eq_closure]
            have hH_cyc : IsAddCyclic H := by rw [hH_eq]; exact isAddCyclic_zmultiples_aux (a 0)
            have hH_card : 3 ≤ Fintype.card H := by
              have ha0 : a 0 ≠ 0 := fun h => h0 ((mem_subseqSums_iff a 0).mpr ⟨{0}, ⟨0, by simp⟩, by simpa using h⟩)
              have hge2 : 2 ≤ addOrderOf (a 0) := addOrderOf_ge_two ha0
              have hne2 : addOrderOf (a 0) ≠ 2 := hex2 0
              have hc : Fintype.card H = addOrderOf (a 0) := by
                rw [← Nat.card_eq_fintype_card, hH_eq, Nat.card_zmultiples]
              omega
            have hQ_card : 3 ≤ Fintype.card (G ⧸ H) :=
              hco.trans (coExp_le_card_quotient_of_cyclic hG H hH_cyc)
            have h29 := min_card_le_sq 2 (by omega) X Y A hX0 hXgen hYX hXbd H rfl hH_card hQ_card
            have hA_ge7 : 7 ≤ A.card := by
              have hB := theorem_B (k + 1) hk G hG (by omega) a h0 hgen
              change 2 * (k + 1) - 1 ≤ A.card at hB
              omega
            have hcompl_le4 : (Finset.univ \ A).card ≤ 4 := by
              rcases min_le_iff.mp h29 with h1 | h2 <;> omega
            obtain ⟨hd, he, hde, hcardG, _⟩ := rankLeTwo_params hG
            have he_ge3 : 3 ≤ AddMonoid.exponent G :=
              hco.trans (Nat.le_of_dvd (by omega) hde)
            have hcompl_add : (Finset.univ \ A).card + A.card = Fintype.card G := by
              have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
              rwa [Finset.card_univ] at this
            have hmul3 : 3 * coExp G + 3 * AddMonoid.exponent G ≤
                coExp G * AddMonoid.exponent G + 9 := by nlinarith
            by_cases hc1 : (Finset.univ \ A).card ≤ 1
            · have hdav := davenport_rankLeTwo hG a h0
              omega
            · have h0_in_c : (0 : G) ∈ Finset.univ \ A := mem_sdiff.mpr ⟨mem_univ _, h0⟩
              have hne_c : ((Finset.univ \ A).erase 0).Nonempty := by
                apply Finset.card_pos.mp
                rw [Finset.card_erase_of_mem h0_in_c]
                omega
              rcases hne_c with ⟨y, hy⟩
              have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
              have hyA : y ∉ A := (mem_sdiff.mp (Finset.mem_of_mem_erase hy)).2
              have h0_snoc := zero_notMem_subseqSums_snoc a y h0 hy0 hyA
              have hdav := davenport_rankLeTwo hG (Fin.snoc (α := fun _ => G) a (-y)) h0_snoc
              omega

set_option maxHeartbeats 400000 in
/-- Theorem 1.2 (Yuan 2009): Rank-2 with coExp >= 5, k >= 5, not Bad2 -> |Σ(a)| >= 4k - 9 -/
theorem theorem_1_2 : ∀ k : ℕ, 5 ≤ k →
    ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      HasRankLeTwo G → 5 ≤ coExp G →
      ∀ (a : Fin k → G), 0 ∉ subseqSums a → AddSubgroup.closure (Set.range a) = ⊤ →
        ¬ Bad2 a → 4 * k - 9 ≤ (subseqSums a).card := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hk G _ _ _ hG hco a h0 hgen hnotbad
    classical
    by_cases hk4 : k = 4
    · subst hk4
      have hnotbad1 : ¬ Bad1 a := fun ⟨K, hK, hle⟩ => hnotbad ⟨K, hK, by omega⟩
      have h11 := theorem_1_1 5 (by omega) G hG (by omega) a h0 hgen hnotbad1
      omega
    · have hk5 : 5 ≤ k := by omega
      by_cases hex2 : ∃ i : Fin (k + 1), addOrderOf (a i) = 2
      · rcases hex2 with ⟨i, hord⟩
        let K := AddSubgroup.zmultiples (a i)
        obtain ⟨h0_bar, hgen_bar, hcard_bar⟩ := order_two_quotient_bound a i h0 hgen hord
        have hco_bar : 2 ≤ coExp (G ⧸ K) := coExp_quot_order_two_ge_two hG (by omega) (a i) hord
        have hB := theorem_B k (by omega) (G ⧸ K) (hasRankLeTwo_quotient hG K) hco_bar
          (QuotientAddGroup.mk' K ∘ a ∘ i.succAbove) h0_bar hgen_bar
        change 2 * (subseqSums (QuotientAddGroup.mk' K ∘ a ∘ i.succAbove)).card + 1 ≤
          (subseqSums a).card at hcard_bar
        omega
      · push Not at hex2
        by_cases hex_small : ∃ i : Fin (k + 1),
            coExp (AddSubgroup.closure (Set.range (a ∘ i.succAbove))) < 5
        · rcases hex_small with ⟨i, hi_lt⟩
          let a' := a ∘ i.succAbove
          let H' := AddSubgroup.closure (Set.range a')
          change coExp H' < 5 at hi_lt
          have hH'_rk := hasRankLeTwo_subgroup hG H'
          obtain ⟨hd', _, _, _, _⟩ := rankLeTwo_params hH'_rk
          by_cases hd1 : coExp H' = 1
          · exfalso; apply hnotbad
            refine ⟨H', isAddCyclic_of_coExp_eq_one hH'_rk hd1, ?_⟩
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            have hsub : (Finset.univ.filter fun j : Fin (k + 1) => a j ∉ H') ⊆ {i} := by
              intro j hj
              have hjn : a j ∉ H' := (mem_filter.mp hj).2
              by_contra hji
              have hji' : j ≠ i := by simpa using hji
              obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji'
              exact hjn (AddSubgroup.subset_closure ⟨m, rfl⟩)
            exact (Finset.card_le_card hsub).trans (by simp)
          · have hco2 : 2 ≤ coExp H' := by omega
            have hnot : a i ∉ H' := by
              intro hmem
              have htop : H' = ⊤ := by
                rw [eq_top_iff, ← hgen, AddSubgroup.closure_le]
                rintro _ ⟨j, rfl⟩
                by_cases hji : j = i
                · exact hji ▸ hmem
                · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
                  exact AddSubgroup.subset_closure ⟨m, rfl⟩
              have heqv : H' ≃+ G := (AddEquiv.subsemigroupCongr (by rw [htop])).trans AddSubgroup.topEquiv
              have hco_eq : coExp H' = coExp G := by
                simp only [coExp, Fintype.card_congr heqv.toEquiv, addEquiv_exponent_eq heqv]
              omega
            let aH : Fin k → H' := fun j => ⟨a' j, AddSubgroup.subset_closure ⟨j, rfl⟩⟩
            have h0' : 0 ∉ subseqSums a' := by
              intro hm; apply h0
              rcases (mem_subseqSums_iff a' 0).mp hm with ⟨I, hne, hsum⟩
              refine (mem_subseqSums_iff a 0).mpr ⟨I.image i.succAbove, hne.image _, ?_⟩
              rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]; exact hsum
            have h0H : 0 ∉ subseqSums aH := by
              intro hm; apply h0'
              rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩)]
              exact mem_image.mpr ⟨0, hm, rfl⟩
            have hB := theorem_B k (by omega) H' hH'_rk hco2 aH h0H (closure_range_restrict a')
            have hcard_eq : (subseqSums aH).card = (subseqSums a').card := by
              rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩),
                  Finset.card_image_of_injective _ Subtype.val_injective]
            have h1 := card_subseqSums_ge_of_notMem_closure a i h0 hnot
            change 2 * (subseqSums a').card + 1 ≤ (subseqSums a).card at h1
            omega
        · push Not at hex_small
          by_cases hex_bad : ∃ i : Fin (k + 1), Bad2 (a ∘ i.succAbove)
          · rcases hex_bad with ⟨i, K, hK_cyc, hK_le2⟩
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hK_le2
            let S_in := Finset.univ.filter fun j : Fin (k + 1) => a j ∈ K
            let S_out := Finset.univ.filter fun j : Fin (k + 1) => a j ∉ K
            have hSout_ge3 : 3 ≤ S_out.card := by
              by_contra hlt
              apply hnotbad
              refine ⟨K, hK_cyc, ?_⟩
              rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
              change S_out.card ≤ 2; omega
            have hSout_le3 : S_out.card ≤ 3 := by
              have hsub : S_out.erase i ⊆ (Finset.univ.filter fun m : Fin k => a (i.succAbove m) ∉ K).image i.succAbove := by
                intro j hj
                rcases mem_erase.mp hj with ⟨hji, hjout⟩
                obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hji
                exact mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hjout).2⟩, rfl⟩
              have h1 := ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hK_le2
              have h2 := Finset.pred_card_le_card_erase (s := S_out) (a := i)
              omega
            have hSout_eq3 : S_out.card = 3 := by omega
            have hSin_eq : S_in.card = k - 2 := by
              have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k + 1))))
                (p := fun j => a j ∈ K)
              rw [Finset.card_univ, Fintype.card_fin] at hpart
              change S_in.card + S_out.card = k + 1 at hpart
              omega
            obtain ⟨j₁, j₂, j₃, hj12, hj13, hj23, hSout_triple⟩ := Finset.card_eq_three.mp hSout_eq3
            let π : G →+ G ⧸ K := QuotientAddGroup.mk' K
            have hQ_ge4 : 4 ≤ Fintype.card (G ⧸ K) :=
              (by omega : 4 ≤ coExp G).trans (coExp_le_card_quotient_of_cyclic hG K hK_cyc)
            have hj1_nz : π (a j₁) ≠ 0 := fun hz =>
              (mem_filter.mp (hSout_triple ▸ by simp : j₁ ∈ S_out)).2 ((QuotientAddGroup.eq_zero_iff _).mp hz)
            have hj2_nz : π (a j₂) ≠ 0 := fun hz =>
              (mem_filter.mp (hSout_triple ▸ by simp : j₂ ∈ S_out)).2 ((QuotientAddGroup.eq_zero_iff _).mp hz)
            have hj3_nz : π (a j₃) ≠ 0 := fun hz =>
              (mem_filter.mp (hSout_triple ▸ by simp : j₃ ∈ S_out)).2 ((QuotientAddGroup.eq_zero_iff _).mp hz)
            have hQ_gen : AddSubgroup.closure ({π (a j₁), π (a j₂), π (a j₃)} : Set (G ⧸ K)) = ⊤ := by
              rw [eq_top_iff]; intro q _
              obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective K q
              have hx : x ∈ AddSubgroup.closure (Set.range a) := hgen ▸ trivial
              have hmap : (AddSubgroup.closure (Set.range a)).map π ≤
                  AddSubgroup.closure ({π (a j₁), π (a j₂), π (a j₃)} : Set (G ⧸ K)) := by
                rw [AddMonoidHom.map_closure, AddSubgroup.closure_le]
                rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
                by_cases hjK : a j ∈ K
                · have hπ0 : π (a j) = 0 := (QuotientAddGroup.eq_zero_iff (a j)).mpr hjK
                  rw [hπ0]; exact AddSubgroup.zero_mem _
                · have hjout : j ∈ S_out := mem_filter.mpr ⟨mem_univ _, hjK⟩
                  rw [hSout_triple] at hjout
                  simp only [mem_insert, mem_singleton] at hjout
                  rcases hjout with rfl | rfl | rfl <;> exact AddSubgroup.subset_closure (by simp)
              exact hmap ⟨x, hx, rfl⟩
            have hR_ge4 : 4 ≤ (insert 0 (subseqSumsOn S_out (π ∘ a))).card := by
              have hsub8 : ({0, π (a j₁), π (a j₂), π (a j₃),
                  π (a j₁) + π (a j₂), π (a j₁) + π (a j₃), π (a j₂) + π (a j₃),
                  π (a j₁) + π (a j₂) + π (a j₃)} : Finset (G ⧸ K)) ⊆
                  insert 0 (subseqSumsOn S_out (π ∘ a)) := by
                intro q hq; simp only [mem_insert, mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact mem_insert_self _ _
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
                    ⟨{j₁}, by rw [hSout_triple]; simp, ⟨j₁, by simp⟩, by simp⟩)
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
                    ⟨{j₂}, by rw [hSout_triple]; simp, ⟨j₂, by simp⟩, by simp⟩)
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
                    ⟨{j₃}, by rw [hSout_triple]; simp, ⟨j₃, by simp⟩, by simp⟩)
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
                    ⟨{j₁, j₂}, by rw [hSout_triple]; intro u hu; rcases (by simpa using hu : u = j₁ ∨ u = j₂) with rfl | rfl <;> simp, ⟨j₁, by simp⟩,
                      by rw [Finset.sum_pair hj12]; rfl⟩)
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
                    ⟨{j₁, j₃}, by rw [hSout_triple]; intro u hu; rcases (by simpa using hu : u = j₁ ∨ u = j₃) with rfl | rfl <;> simp, ⟨j₁, by simp⟩,
                      by rw [Finset.sum_pair hj13]; rfl⟩)
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
                    ⟨{j₂, j₃}, by rw [hSout_triple]; intro u hu; rcases (by simpa using hu : u = j₂ ∨ u = j₃) with rfl | rfl <;> simp, ⟨j₂, by simp⟩,
                      by rw [Finset.sum_pair hj23]; rfl⟩)
                · exact mem_insert_of_mem ((mem_subseqSumsOn_iff _ _ _).mpr
                    ⟨{j₁, j₂, j₃}, by rw [hSout_triple], ⟨j₁, by simp⟩,
                      by rw [Finset.sum_insert (by simp [hj12, hj13]), Finset.sum_pair hj23]; simp [add_assoc]⟩)
              exact (coset_sum_three_ge_four hQ_ge4 _ _ _ hj1_nz hj2_nz hj3_nz hQ_gen).trans
                (Finset.card_le_card hsub8)
            have hcos := card_subseqSums_ge_of_coset_split a h0 K
            dsimp only at hcos
            change S_in.card + ((insert 0 (subseqSumsOn S_out (π ∘ a))).card - 1) * (S_in.card + 1) ≤
              (subseqSums a).card at hcos
            have h3mul : 3 * (S_in.card + 1) ≤
                ((insert 0 (subseqSumsOn S_out (π ∘ a))).card - 1) * (S_in.card + 1) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          · push Not at hex_bad
            by_contra hlt
            let A := subseqSums a
            have hA_le : A.card + 6 ≤ 4 * k := by change (subseqSums a).card + 6 ≤ 4 * k; omega
            have hdrop : ∀ i : Fin (k + 1), 4 * k - 9 ≤ (subseqSums (a ∘ i.succAbove)).card := by
              intro i
              let a' := a ∘ i.succAbove
              let H' := AddSubgroup.closure (Set.range a')
              let aH : Fin k → H' := fun j => ⟨a' j, AddSubgroup.subset_closure ⟨j, rfl⟩⟩
              have h0' : 0 ∉ subseqSums a' := by
                intro hm; apply h0
                rcases (mem_subseqSums_iff a' 0).mp hm with ⟨I, hne, hsum⟩
                refine (mem_subseqSums_iff a 0).mpr ⟨I.image i.succAbove, hne.image _, ?_⟩
                rw [Finset.sum_image (fun _ _ _ _ h => i.succAbove_right_injective h)]; exact hsum
              have h0H : 0 ∉ subseqSums aH := by
                intro hm; apply h0'
                rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩)]
                exact mem_image.mpr ⟨0, hm, rfl⟩
              have hnotbadH : ¬ Bad2 aH := by
                rintro ⟨K, hK_cyc, hK_le2⟩
                rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hK_le2
                apply hex_bad i
                refine ⟨K.map H'.subtype, ?_, ?_⟩
                · obtain ⟨g, hg⟩ := hK_cyc
                  refine ⟨⟨g.1.1, ⟨g.1, g.2, rfl⟩⟩, ?_⟩
                  rintro ⟨x, ⟨y, hy, rfl⟩⟩
                  obtain ⟨m, hm⟩ := hg ⟨y, hy⟩
                  exact ⟨m, Subtype.ext (congrArg (fun z : K => z.1.1) hm)⟩
                · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
                  refine (Finset.card_le_card ?_).trans hK_le2
                  intro j hj
                  refine mem_filter.mpr ⟨mem_univ _, fun hmem => (mem_filter.mp hj).2 ?_⟩
                  exact ⟨aH j, hmem, rfl⟩
              have hIH := ih hk5 H' (hasRankLeTwo_subgroup hG H') (hex_small i) aH h0H
                (closure_range_restrict a') hnotbadH
              have hcard_eq : (subseqSums aH).card = (subseqSums a').card := by
                rw [← subseqSums_restrict H' a' (fun j => AddSubgroup.subset_closure ⟨j, rfl⟩),
                    Finset.card_image_of_injective _ Subtype.val_injective]
              change 4 * k - 9 ≤ (subseqSums a').card
              omega
            let X : Finset G := Finset.univ.image a
            have hX0 : (0 : G) ∉ X := by
              intro hmem; rcases mem_image.mp hmem with ⟨i, _, hi⟩
              exact h0 ((mem_subseqSums_iff a 0).mpr ⟨{i}, ⟨i, by simp⟩, by simpa using hi⟩)
            have hXgen : AddSubgroup.closure (X : Set G) = ⊤ := by
              have : (X : Set G) = Set.range a := by ext x; simp [X]
              rw [this]; exact hgen
            have hXbd : ∀ x ∈ X, ((x +ᵥ A) \ A).card ≤ 3 := by
              intro x hx; rcases mem_image.mp hx with ⟨i, _, rfl⟩
              have h1 := card_vadd_sdiff_le_sub_succAbove a i
              have h2 := hdrop i
              change ((a i +ᵥ A) \ A).card ≤ A.card - (subseqSums (a ∘ i.succAbove)).card at h1
              omega
            obtain ⟨hd, he, hde, hcardG, ⟨eqv⟩⟩ := rankLeTwo_params hG
            have he_ge5 : 5 ≤ AddMonoid.exponent G :=
              hco.trans (Nat.le_of_dvd (by omega) hde)
            have hex4 : ∃ i₀ : Fin (k + 1), 4 ≤ addOrderOf (a i₀) := by
              by_contra hall
              push Not at hall
              have h3all : ∀ i : Fin (k + 1), 3 • a i = 0 := by
                intro i
                have hai_nz : a i ≠ 0 := fun h => h0 ((mem_subseqSums_iff a 0).mpr ⟨{i}, ⟨i, by simp⟩, by simpa using h⟩)
                have hge2 : 2 ≤ addOrderOf (a i) := addOrderOf_ge_two hai_nz
                have hne2 : addOrderOf (a i) ≠ 2 := hex2 i
                have hlt4 := hall i
                have heq3 : addOrderOf (a i) = 3 := by omega
                rw [← heq3]; exact addOrderOf_nsmul_eq_zero (a i)
              have h3G : ∀ x : G, 3 • x = 0 := by
                intro x
                have hx : x ∈ AddSubgroup.closure (Set.range a) := hgen ▸ trivial
                have hsub : AddSubgroup.closure (Set.range a) ≤ (nsmulAddMonoidHom 3 : G →+ G).ker := by
                  rw [AddSubgroup.closure_le]
                  rintro _ ⟨i, rfl⟩
                  exact h3all i
                exact hsub hx
              have hdvd3 : AddMonoid.exponent G ∣ 3 :=
                AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero h3G
              have hle3 : AddMonoid.exponent G ≤ 3 := Nat.le_of_dvd (by omega) hdvd3
              omega
            rcases hex4 with ⟨i₀, hi₀_ord⟩
            let Y : Finset G := {a i₀}
            let H := AddSubgroup.closure (Y : Set G)
            have hYX : Y ⊆ X := Finset.singleton_subset_iff.mpr (mem_image.mpr ⟨i₀, mem_univ _, rfl⟩)
            have hH_eq : H = AddSubgroup.zmultiples (a i₀) := by
              simp [H, Y, AddSubgroup.zmultiples_eq_closure]
            have hH_cyc : IsAddCyclic H := by rw [hH_eq]; exact isAddCyclic_zmultiples_aux (a i₀)
            have hH_card : 4 ≤ Fintype.card H := by
              have hc : Fintype.card H = addOrderOf (a i₀) := by
                rw [← Nat.card_eq_fintype_card, hH_eq, Nat.card_zmultiples]
              omega
            have hQ_card : 4 ≤ Fintype.card (G ⧸ H) :=
              (by omega : 4 ≤ coExp G).trans (coExp_le_card_quotient_of_cyclic hG H hH_cyc)
            have h29 := min_card_le_sq 3 (by omega) X Y A hX0 hXgen hYX hXbd H rfl hH_card hQ_card
            have hA_ge11 : 11 ≤ A.card := by
              have hB := theorem_B (k + 1) (by omega) G hG (by omega) a h0 hgen
              change 2 * (k + 1) - 1 ≤ A.card at hB
              omega
            have hcompl_le9 : (Finset.univ \ A).card ≤ 9 := by
              rcases min_le_iff.mp h29 with h1 | h2 <;> omega
            have hcompl_add : (Finset.univ \ A).card + A.card = Fintype.card G := by
              have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
              rwa [Finset.card_univ] at this
            by_cases hc1 : (Finset.univ \ A).card ≤ 1
            · have hdav := davenport_rankLeTwo hG a h0
              have hmul : 4 * coExp G + 4 * AddMonoid.exponent G ≤
                  coExp G * AddMonoid.exponent G + 16 := by nlinarith
              omega
            · have h0_in_c : (0 : G) ∈ Finset.univ \ A := mem_sdiff.mpr ⟨mem_univ _, h0⟩
              have hne_c : ((Finset.univ \ A).erase 0).Nonempty := by
                apply Finset.card_pos.mp
                rw [Finset.card_erase_of_mem h0_in_c]
                omega
              rcases hne_c with ⟨y, hy⟩
              have hy0 : y ≠ 0 := Finset.ne_of_mem_erase hy
              have hyA : y ∉ A := (mem_sdiff.mp (Finset.mem_of_mem_erase hy)).2
              have h0_snoc := zero_notMem_subseqSums_snoc a y h0 hy0 hyA
              have hdav := davenport_rankLeTwo hG (Fin.snoc (α := fun _ => G) a (-y)) h0_snoc
              by_cases hd6 : 6 ≤ coExp G
              · have he6 : 6 ≤ AddMonoid.exponent G :=
                  hd6.trans (Nat.le_of_dvd (by omega) hde)
                have hmul : 4 * coExp G + 4 * AddMonoid.exponent G + 4 ≤
                    coExp G * AddMonoid.exponent G + 16 := by nlinarith
                omega
              · have hd5 : coExp G = 5 := by omega
                by_cases he5 : AddMonoid.exponent G = 5
                · have hk_le6 : k ≤ 6 := by omega
                  by_cases hk5' : k = 5
                  · subst hk5'; rw [hd5, he5] at hcardG; omega
                  · have hk6 : k = 6 := by omega
                    subst hk6
                    rw [hd5, he5] at eqv
                    have h0_z5 := (zero_notMem_subseqSums_comp_addEquiv eqv a).mpr h0
                    have h19 := zmod5_sq_len7 (eqv ∘ a) h0_z5
                    rw [card_subseqSums_comp_addEquiv eqv a] at h19
                    change 19 ≤ A.card at h19
                    omega
                · rcases hde with ⟨q, hq⟩
                  have hq2 : 2 ≤ q := by
                    by_contra hq1
                    have : q = 0 ∨ q = 1 := by omega
                    rcases this with rfl | rfl <;> omega
                  have he10 : 10 ≤ AddMonoid.exponent G := by nlinarith
                  have hmul : 4 * coExp G + 4 * AddMonoid.exponent G + 6 ≤
                      coExp G * AddMonoid.exponent G + 16 := by nlinarith
                  omega

/-- Main target theorem H3 (Yuan 2009, Theorem 1.4 for ZMod n x ZMod n) -/
theorem H3_proof : ∀ n : ℕ, 4 ≤ n → ∀ a : Fin (n - 1 + 3) → ZMod n × ZMod n,
    0 ∉ subseqSums a → n * 4 - 1 ≤ (subseqSums a).card := by
  intro n hn a h0
  classical
  have : NeZero n := ⟨by omega⟩
  have hG : HasRankLeTwo (ZMod n × ZMod n) := hasRankLeTwo_zmod_prod n
  let H := AddSubgroup.closure (Set.range a)
  let aH : Fin (n - 1 + 3) → H := fun i => ⟨a i, AddSubgroup.subset_closure ⟨i, rfl⟩⟩
  have hH_rk : HasRankLeTwo H := hasRankLeTwo_subgroup hG H
  have h0H : 0 ∉ subseqSums aH := by
    intro hm; apply h0
    rw [← subseqSums_restrict H a (fun i => AddSubgroup.subset_closure ⟨i, rfl⟩)]
    exact mem_image.mpr ⟨0, hm, rfl⟩
  have hgenH : AddSubgroup.closure (Set.range aH) = ⊤ := closure_range_restrict a
  have hcard_eq : (subseqSums aH).card = (subseqSums a).card := by
    rw [← subseqSums_restrict H a (fun i => AddSubgroup.subset_closure ⟨i, rfl⟩),
        Finset.card_image_of_injective _ Subtype.val_injective]
  rw [← hcard_eq]
  obtain ⟨hd, he, hde, hcardH, _⟩ := rankLeTwo_params hH_rk
  have hexp_le : AddMonoid.exponent H ≤ n := by
    have hdvd : AddMonoid.exponent H ∣ n :=
      AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero fun x => by
        apply Subtype.ext
        change n • x.1 = 0
        ext <;> simp [nsmul_eq_mul]
    exact Nat.le_of_dvd (by omega) hdvd
  have hdav := davenport_rankLeTwo hH_rk aH h0H
  have hco_ge4 : 4 ≤ coExp H := by omega
  by_cases hco4 : coExp H = 4
  · have he_eq : AddMonoid.exponent H = n := by omega
    have hall : ∀ y : H, y ≠ 0 → y ∈ subseqSums aH := by
      intro y hy0
      by_contra hny
      have h0s := zero_notMem_subseqSums_snoc aH y h0H hy0 hny
      have hdav' := davenport_rankLeTwo hH_rk (Fin.snoc (α := fun _ => H) aH (-y)) h0s
      omega
    have heq : subseqSums aH = Finset.univ.erase 0 := by
      ext y
      simp only [mem_erase, mem_univ, and_true]
      exact ⟨fun h h0' => h0H (h0' ▸ h), hall y⟩
    rw [heq, Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, hcardH, hco4, he_eq]
    omega
  · have hco5 : 5 ≤ coExp H := by omega
    have hnotbad2 : ¬ Bad2 aH := by
      rintro ⟨K, hK_cyc, hK_le2⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hK_le2
      have hK_card : Fintype.card K ≤ n :=
        (card_cyclic_le_exponent hH_rk K hK_cyc).trans hexp_le
      let S_in := Finset.univ.filter fun i : Fin (n - 1 + 3) => aH i ∈ K
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (n - 1 + 3)))) (p := fun i => aH i ∈ K)
      rw [Finset.card_univ, Fintype.card_fin] at hpart
      have hSin_ge : n ≤ S_in.card := by change S_in.card + _ = _ at hpart; omega
      have h0_in : 0 ∉ subseqSumsOn S_in aH :=
        fun h => h0H (subseqSumsOn_mono (Finset.subset_univ S_in) aH h)
      have hin_ge := card_subseqSumsOn_ge_card S_in aH h0_in
      have hsub_K : subseqSumsOn S_in aH ⊆ (Finset.univ.filter fun x : H => x ∈ K).erase 0 := by
        intro x hx
        refine mem_erase.mpr ⟨fun h => h0_in (h ▸ hx), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        rcases (mem_subseqSumsOn_iff _ _ _).mp hx with ⟨I, hIS, _, rfl⟩
        exact K.sum_mem fun i hi => (mem_filter.mp (hIS hi)).2
      have hle_K : (subseqSumsOn S_in aH).card ≤ Fintype.card K - 1 := by
        have h0K : (0 : H) ∈ Finset.univ.filter fun x : H => x ∈ K :=
          mem_filter.mpr ⟨mem_univ _, K.zero_mem⟩
        have hc := Finset.card_le_card hsub_K
        rw [Finset.card_erase_of_mem h0K, ← Fintype.card_subtype] at hc
        exact hc
      omega
    have h12 := theorem_1_2 (n - 1 + 3) (by omega) H hH_rk hco5 aH h0H hgenH hnotbad2
    omega

end MainTheorems

end H3Proof

theorem OMA.solution : OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H2_R1.H3 :=
  H3Proof.H3_proof
