import OMAStatements.S_mo_251560
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset

-- Credit: @nithinlw

namespace OMA_mo_251560_proof

open OMA.S_mo_251560 Polynomial

/-! ### Part 1: Equivalence of `closedMeet` and `testMeet` -/

private lemma intervalOverlap_of_mem {a b c d x : ℝ}
    (hab1 : min a b ≤ x) (hab2 : x ≤ max a b)
    (hcd1 : min c d ≤ x) (hcd2 : x ≤ max c d) :
    intervalOverlap a b c d := by
  unfold intervalOverlap
  exact le_trans (max_le hab1 hcd1) (le_min hab2 hcd2)

private lemma mem_interval_of_convex {a b t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min a b ≤ a + t * (b - a) ∧ a + t * (b - a) ≤ max a b := by
  constructor
  · have h1 : min a b ≤ a := min_le_left a b
    have h2 : min a b ≤ b := min_le_right a b
    nlinarith
  · have h1 : a ≤ max a b := le_max_left a b
    have h2 : b ≤ max a b := le_max_right a b
    nlinarith

private lemma mul_nonpos_of_convex_zero {u v s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h : (1 - s) * u + s * v = 0) : u * v ≤ 0 := by
  by_cases h0 : s = 0
  · subst h0; have : u = 0 := by linarith
    rw [this, zero_mul]
  · by_cases h1 : s = 1
    · subst h1; have : v = 0 := by linarith
      rw [this, mul_zero]
    · have hs0' : 0 < s := lt_of_le_of_ne hs0 (Ne.symm h0)
      have hs1' : 0 < 1 - s := by linarith [lt_of_le_of_ne hs1 h1]
      have hmul : s * (u * v) = -(1 - s) * u ^ 2 := by linear_combination u * h
      nlinarith [sq_nonneg u]

private lemma closedMeet_symm {a b c d : Point} (h : closedMeet a b c d) :
    closedMeet c d a b := by
  rcases h with ⟨t, s, ht0, ht1, hs0, hs1, hx, hy⟩
  exact ⟨s, t, hs0, hs1, ht0, ht1, hx.symm, hy.symm⟩

private lemma closedMeet_to_orient {a b c d : Point} (h : closedMeet a b c d) :
    orient a b c * orient a b d ≤ 0 := by
  rcases h with ⟨t, s, _, _, hs0, hs1, hx, hy⟩
  apply mul_nonpos_of_convex_zero hs0 hs1
  unfold orient
  linear_combination (b.1 - a.1) * (-hy) - (b.2 - a.2) * (-hx)

private lemma closedMeet_to_testMeet {a b c d : Point} (h : closedMeet a b c d) :
    testMeet a b c d := by
  refine ⟨?_, closedMeet_to_orient h, closedMeet_to_orient (closedMeet_symm h)⟩
  rcases h with ⟨t, s, ht0, ht1, hs0, hs1, hx, hy⟩
  constructor
  · have h1 := mem_interval_of_convex (a := a.1) (b := b.1) ht0 ht1
    have h2 := mem_interval_of_convex (a := c.1) (b := d.1) hs0 hs1
    rw [← hx] at h2
    exact intervalOverlap_of_mem h1.1 h1.2 h2.1 h2.2
  · have h1 := mem_interval_of_convex (a := a.2) (b := b.2) ht0 ht1
    have h2 := mem_interval_of_convex (a := c.2) (b := d.2) hs0 hs1
    rw [← hy] at h2
    exact intervalOverlap_of_mem h1.1 h1.2 h2.1 h2.2

private lemma div_mem_unit {x y : ℝ} (hxy : 0 ≤ x * y) (hsum : x + y ≠ 0) :
    0 ≤ x / (x + y) ∧ x / (x + y) ≤ 1 := by
  have h1 : 0 ≤ x / (x + y) := by
    rw [div_nonneg_iff]
    by_cases hp : 0 ≤ x + y
    · left; refine ⟨?_, hp⟩; nlinarith [sq_nonneg x]
    · right; refine ⟨?_, le_of_not_ge hp⟩; nlinarith [sq_nonneg x]
  have h2 : x / (x + y) ≤ 1 := by
    have : 1 - x / (x + y) = y / (x + y) := by field_simp; ring
    have hnonneg : 0 ≤ y / (x + y) := by
      rw [div_nonneg_iff]
      by_cases hp : 0 ≤ x + y
      · left; refine ⟨?_, hp⟩; nlinarith [sq_nonneg y]
      · right; refine ⟨?_, le_of_not_ge hp⟩; nlinarith [sq_nonneg y]
    linarith
  exact ⟨h1, h2⟩

private lemma param_of_between {a b x : ℝ} (hab : b ≠ a)
    (hmin : min a b ≤ x) (hmax : x ≤ max a b) :
    0 ≤ (x - a) / (b - a) ∧ (x - a) / (b - a) ≤ 1 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab
  have hba : (x - a) + (b - x) = b - a := by ring
  have hprod : 0 ≤ (x - a) * (b - x) := by
    rcases le_total a b with h | h
    · rw [min_eq_left h] at hmin; rw [max_eq_right h] at hmax; nlinarith
    · rw [min_eq_right h] at hmin; rw [max_eq_left h] at hmax; nlinarith
  have := div_mem_unit hprod (fun heq => hne (by linarith))
  rwa [hba] at this

private lemma testMeet_to_closedMeet {a b c d : Point} (h : testMeet a b c d) :
    closedMeet a b c d := by
  rcases h with ⟨⟨hbox1, hbox2⟩, hor1, hor2⟩
  set Δ := (b.1 - a.1) * (c.2 - d.2) - (b.2 - a.2) * (c.1 - d.1)
  have hΔ1 : orient a b c - orient a b d = Δ := by unfold orient; ring
  have hΔ2 : orient c d b - orient c d a = Δ := by unfold orient; ring
  by_cases hΔ : Δ ≠ 0
  · have ht := div_mem_unit (x := -orient c d a) (y := orient c d b)
      (by nlinarith) (fun heq => hΔ (by linarith))
    rw [show -orient c d a + orient c d b = Δ by linarith] at ht
    have hs := div_mem_unit (x := orient a b c) (y := -orient a b d)
      (by nlinarith) (fun heq => hΔ (by linarith))
    rw [show orient a b c + -orient a b d = Δ by linarith] at hs
    refine ⟨(-orient c d a) / Δ, orient a b c / Δ, ht.1, ht.2, hs.1, hs.2, ?_, ?_⟩
    · field_simp [hΔ]; unfold orient; ring
    · field_simp [hΔ]; unfold orient; ring
  · push Not at hΔ
    have habc : orient a b c = 0 := by nlinarith [sq_nonneg (orient a b c)]
    have habd : orient a b d = 0 := by linarith
    have hcda : orient c d a = 0 := by nlinarith [sq_nonneg (orient c d a)]
    have hcdb : orient c d b = 0 := by linarith
    unfold intervalOverlap at hbox1 hbox2
    set x0 := max (min a.1 b.1) (min c.1 d.1)
    set y0 := max (min a.2 b.2) (min c.2 d.2)
    have hx_ab : min a.1 b.1 ≤ x0 ∧ x0 ≤ max a.1 b.1 :=
      ⟨le_max_left _ _, le_trans hbox1 (min_le_left _ _)⟩
    have hx_cd : min c.1 d.1 ≤ x0 ∧ x0 ≤ max c.1 d.1 :=
      ⟨le_max_right _ _, le_trans hbox1 (min_le_right _ _)⟩
    have hy_ab : min a.2 b.2 ≤ y0 ∧ y0 ≤ max a.2 b.2 :=
      ⟨le_max_left _ _, le_trans hbox2 (min_le_left _ _)⟩
    have hy_cd : min c.2 d.2 ≤ y0 ∧ y0 ≤ max c.2 d.2 :=
      ⟨le_max_right _ _, le_trans hbox2 (min_le_right _ _)⟩
    by_cases hba1 : b.1 ≠ a.1
    · have ht := param_of_between hba1 hx_ab.1 hx_ab.2
      by_cases hdc1 : d.1 ≠ c.1
      · have hs := param_of_between hdc1 hx_cd.1 hx_cd.2
        refine ⟨(x0 - a.1) / (b.1 - a.1), (x0 - c.1) / (d.1 - c.1),
          ht.1, ht.2, hs.1, hs.2, ?_, ?_⟩
        · have h1 : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hba1
          have h2 : d.1 - c.1 ≠ 0 := sub_ne_zero.mpr hdc1
          field_simp; ring
        · have h1 : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hba1
          have h2 : d.1 - c.1 ≠ 0 := sub_ne_zero.mpr hdc1
          field_simp
          unfold orient at habc habd
          linear_combination -(d.1 - x0) * habc - (x0 - c.1) * habd
      · push Not at hdc1
        have hxc : x0 = c.1 := by
          rw [hdc1, min_self, max_self] at hx_cd; linarith
        refine ⟨(x0 - a.1) / (b.1 - a.1), 0, ht.1, ht.2, le_rfl, zero_le_one, ?_, ?_⟩
        · have h1 : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hba1
          field_simp; linarith
        · have h1 : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hba1
          field_simp
          unfold orient at habc
          linear_combination -habc + (b.2 - a.2) * hxc
    · push Not at hba1
      by_cases hba2 : b.2 ≠ a.2
      · have ht := param_of_between hba2 hy_ab.1 hy_ab.2
        by_cases hdc2 : d.2 ≠ c.2
        · have hs := param_of_between hdc2 hy_cd.1 hy_cd.2
          refine ⟨(y0 - a.2) / (b.2 - a.2), (y0 - c.2) / (d.2 - c.2),
            ht.1, ht.2, hs.1, hs.2, ?_, ?_⟩
          · have h1 : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr hba2
            have h2 : d.2 - c.2 ≠ 0 := sub_ne_zero.mpr hdc2
            unfold orient at habc habd
            rw [hba1] at habc habd ⊢
            field_simp
            linear_combination (d.2 - y0) * habc + (y0 - c.2) * habd
          · have h1 : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr hba2
            have h2 : d.2 - c.2 ≠ 0 := sub_ne_zero.mpr hdc2
            field_simp; ring
        · push Not at hdc2
          have hyc : y0 = c.2 := by
            rw [hdc2, min_self, max_self] at hy_cd; linarith
          refine ⟨(y0 - a.2) / (b.2 - a.2), 0, ht.1, ht.2, le_rfl, zero_le_one, ?_, ?_⟩
          · have h1 : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr hba2
            unfold orient at habc
            rw [hba1] at habc ⊢
            field_simp
            linear_combination habc
          · have h1 : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr hba2
            field_simp; linarith
      · push Not at hba2
        have hxa : x0 = a.1 := by rw [hba1, min_self, max_self] at hx_ab; linarith
        have hya : y0 = a.2 := by rw [hba2, min_self, max_self] at hy_ab; linarith
        rw [hxa] at hx_cd
        rw [hya] at hy_cd
        by_cases hdc1 : d.1 ≠ c.1
        · have hs := param_of_between hdc1 hx_cd.1 hx_cd.2
          refine ⟨0, (a.1 - c.1) / (d.1 - c.1), le_rfl, zero_le_one, hs.1, hs.2, ?_, ?_⟩
          · have h2 : d.1 - c.1 ≠ 0 := sub_ne_zero.mpr hdc1
            field_simp; ring
          · have h2 : d.1 - c.1 ≠ 0 := sub_ne_zero.mpr hdc1
            field_simp
            unfold orient at hcda
            linear_combination hcda
        · push Not at hdc1
          by_cases hdc2 : d.2 ≠ c.2
          · have hs := param_of_between hdc2 hy_cd.1 hy_cd.2
            refine ⟨0, (a.2 - c.2) / (d.2 - c.2), le_rfl, zero_le_one, hs.1, hs.2, ?_, ?_⟩
            · have h2 : d.2 - c.2 ≠ 0 := sub_ne_zero.mpr hdc2
              field_simp
              unfold orient at hcda
              linear_combination -hcda
            · have h2 : d.2 - c.2 ≠ 0 := sub_ne_zero.mpr hdc2
              field_simp; ring
          · push Not at hdc2
            have hac1 : a.1 = c.1 := by rw [hdc1, min_self, max_self] at hx_cd; linarith
            have hac2 : a.2 = c.2 := by rw [hdc2, min_self, max_self] at hy_cd; linarith
            exact ⟨0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by linarith, by linarith⟩

private lemma closedMeet_iff_testMeet (a b c d : Point) :
    closedMeet a b c d ↔ testMeet a b c d :=
  ⟨closedMeet_to_testMeet, testMeet_to_closedMeet⟩

/-! ### Part 2: Counting permutations fitting a mask and multivariate expansion -/

open Classical in
private lemma card_filter_fitsMark {n : ℕ} (U : Mask n) :
    (Finset.univ.filter fun p : Equiv.Perm (Fin n) => ∀ m ∈ U, fitsMark p m).card = weight U := by
  unfold weight
  split_ifs with h
  · rcases h with ⟨p₀, hp₀⟩
    have hiff : ∀ p : Equiv.Perm (Fin n),
        (∀ m ∈ U, fitsMark p m) ↔ ∀ x ∈ domain U, (p₀⁻¹ * p) x = x := by
      intro p
      constructor
      · intro hp x hx
        simp only [domain, Finset.mem_union, Finset.mem_image] at hx
        rcases hx with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
        · have h1 := (hp m hm).1
          have h2 := (hp₀ m hm).1
          simp [Equiv.Perm.mul_apply, h1, ← h2]
        · have h1 := (hp m hm).2
          have h2 := (hp₀ m hm).2
          simp [Equiv.Perm.mul_apply, h1, ← h2]
      · intro hfix m hm
        have h1 : m.1.1 ∈ domain U :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)
        have h2 : m.1.2 ∈ domain U :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)
        have eq1 := hfix m.1.1 h1
        have eq2 := hfix m.1.2 h2
        simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] at eq1 eq2
        exact ⟨by rw [← (hp₀ m hm).1]; exact p₀.symm.injective (eq1.trans (p₀.symm_apply_apply _).symm),
               by rw [← (hp₀ m hm).2]; exact p₀.symm.injective (eq2.trans (p₀.symm_apply_apply _).symm)⟩
    have hcard1 : (Finset.univ.filter fun p : Equiv.Perm (Fin n) => ∀ m ∈ U, fitsMark p m).card =
        (Finset.univ.filter fun q : Equiv.Perm (Fin n) => ∀ x ∈ domain U, q x = x).card := by
      refine Finset.card_bij (fun p _ => p₀⁻¹ * p) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact (hiff p).mp hp
      · intro p₁ _ p₂ _ h
        exact mul_left_cancel h
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨p₀ * q, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hiff]
        simpa using hq
    rw [hcard1]
    let e : {q : Equiv.Perm (Fin n) // ∀ x ∈ domain U, q x = x} ≃
        Equiv.Perm {x : Fin n // x ∉ domain U} :=
      { toFun := fun ⟨q, hq⟩ =>
          { toFun := fun ⟨x, hx⟩ => ⟨q x, fun hmem => hx (by
              have := congrArg q.symm (hq (q x) hmem)
              have hx' : q x = x := by simpa [eq_comm] using this
              rwa [← hx'])⟩
            invFun := fun ⟨x, hx⟩ => ⟨q.symm x, fun hmem => hx (by
              have := hq (q.symm x) hmem
              have hx' : x = q.symm x := by simpa using this
              rwa [hx'])⟩
            left_inv := fun ⟨x, _⟩ => Subtype.ext (q.symm_apply_apply x)
            right_inv := fun ⟨x, _⟩ => Subtype.ext (q.apply_symm_apply x) }
        invFun := fun r =>
          ⟨{ toFun := fun x => if hx : x ∈ domain U then x else (r ⟨x, hx⟩).1
             invFun := fun x => if hx : x ∈ domain U then x else (r.symm ⟨x, hx⟩).1
             left_inv := fun x => by
               by_cases hx : x ∈ domain U
               · simp [hx]
               · have hr : (r ⟨x, hx⟩).1 ∉ domain U := (r ⟨x, hx⟩).2
                 simp [hx, hr]
             right_inv := fun x => by
               by_cases hx : x ∈ domain U
               · simp [hx]
               · have hr : (r.symm ⟨x, hx⟩).1 ∉ domain U := (r.symm ⟨x, hx⟩).2
                 simp [hx, hr] },
           fun x hx => by simp [hx]⟩
        left_inv := fun ⟨q, hq⟩ => by
          ext x
          by_cases hx : x ∈ domain U
          · simp [hx, hq x hx]
          · simp [hx]
        right_inv := fun r => by
          ext ⟨x, hx⟩
          simp [hx] }
    have hcard2 : (Finset.univ.filter fun q : Equiv.Perm (Fin n) => ∀ x ∈ domain U, q x = x).card =
        Fintype.card {q : Equiv.Perm (Fin n) // ∀ x ∈ domain U, q x = x} := by
      rw [Fintype.card_subtype]
    rw [hcard2, Fintype.card_congr e, Fintype.card_perm]
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    exact h ⟨p, hp⟩

private lemma mem_geomMask_iff {n : ℕ} (A B : Fin n → Point) (m : Mark n) :
    m ∈ geomMask A B ↔ valid m ∧ testMeet (A m.1.1) (B m.2.1) (A m.1.2) (B m.2.2) := by
  simp [geomMask]

private lemma mem_crosses_iff {n : ℕ} (A B : Fin n → Point) (p : Equiv.Perm (Fin n)) (ij : Pair n) :
    ij ∈ crosses A B p ↔ ij.1 < ij.2 ∧ closedMeet (A ij.1) (B (p ij.1)) (A ij.2) (B (p ij.2)) := by
  simp [crosses]

private lemma part1 (n : ℕ) (A B : Fin n → Point) (R : Type) [CommRing R] (z : Pair n → R) :
    ∑ p : Equiv.Perm (Fin n), ∏ ij ∈ crosses A B p, z ij =
      ∑ U ∈ (geomMask A B).powerset, (weight U : R) * ∏ m ∈ U, (z m.1 - 1) := by
  classical
  have hstep1 : ∀ p : Equiv.Perm (Fin n),
      ∏ ij ∈ crosses A B p, z ij =
        ∑ U ∈ (geomMask A B).powerset.filter (fun U => ∀ m ∈ U, fitsMark p m),
          ∏ m ∈ U, (z m.1 - 1) := by
    intro p
    have hprod : ∏ ij ∈ crosses A B p, z ij =
        ∑ S ∈ (crosses A B p).powerset, ∏ ij ∈ S, (z ij - 1) := by
      have hz : ∀ ij ∈ crosses A B p, z ij = (z ij - 1) + 1 := fun ij _ => by ring
      rw [Finset.prod_congr rfl hz, Finset.prod_add]
      simp
    rw [hprod]
    let f : Pair n → Mark n := fun ij => (ij, (p ij.1, p ij.2))
    refine Finset.sum_bij (fun S _ => S.image f) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powerset] at hS
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro m hm
        rcases Finset.mem_image.mp hm with ⟨ij, hij, rfl⟩
        have hcr := (mem_crosses_iff A B p ij).mp (hS hij)
        rw [mem_geomMask_iff]
        exact ⟨⟨hcr.1, fun hpeq => ne_of_lt hcr.1 (p.injective hpeq)⟩,
          (closedMeet_iff_testMeet _ _ _ _).mp hcr.2⟩
      · intro m hm
        rcases Finset.mem_image.mp hm with ⟨ij, _, rfl⟩
        exact ⟨rfl, rfl⟩
    · intro S₁ _ S₂ _ heq
      ext ij
      constructor
      · intro h1
        have : f ij ∈ S₂.image f := heq ▸ Finset.mem_image_of_mem f h1
        rcases Finset.mem_image.mp this with ⟨ij', hij', hfeq⟩
        have : ij' = ij := congrArg Prod.fst hfeq
        rwa [← this]
      · intro h2
        have : f ij ∈ S₁.image f := heq.symm ▸ Finset.mem_image_of_mem f h2
        rcases Finset.mem_image.mp this with ⟨ij', hij', hfeq⟩
        have : ij' = ij := congrArg Prod.fst hfeq
        rwa [← this]
    · intro U hU
      rw [Finset.mem_filter, Finset.mem_powerset] at hU
      refine ⟨U.image Prod.fst, ?_, ?_⟩
      · rw [Finset.mem_powerset]
        intro ij hij
        rcases Finset.mem_image.mp hij with ⟨m, hmU, rfl⟩
        have hgm := (mem_geomMask_iff A B m).mp (hU.1 hmU)
        have hfit := hU.2 m hmU
        rw [mem_crosses_iff]
        refine ⟨hgm.1.1, ?_⟩
        rw [hfit.1, hfit.2]
        exact (closedMeet_iff_testMeet _ _ _ _).mpr hgm.2
      · ext m
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨ij, ⟨m', hm', rfl⟩, rfl⟩
          have hfit := hU.2 m' hm'
          have : f m'.1 = m' := Prod.ext rfl (Prod.ext hfit.1 hfit.2)
          rwa [this]
        · intro hm
          have hfit := hU.2 m hm
          exact ⟨m.1, ⟨m, hm, rfl⟩, Prod.ext rfl (Prod.ext hfit.1 hfit.2)⟩
    · intro S _
      rw [Finset.prod_image]
      intro a _ b _ hab
      exact congrArg Prod.fst hab
  calc ∑ p : Equiv.Perm (Fin n), ∏ ij ∈ crosses A B p, z ij
      = ∑ p : Equiv.Perm (Fin n),
          ∑ U ∈ (geomMask A B).powerset,
            if ∀ m ∈ U, fitsMark p m then ∏ m ∈ U, (z m.1 - 1) else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hstep1 p, Finset.sum_filter]
    _ = ∑ U ∈ (geomMask A B).powerset,
          ∑ p : Equiv.Perm (Fin n),
            if ∀ m ∈ U, fitsMark p m then ∏ m ∈ U, (z m.1 - 1) else 0 :=
        Finset.sum_comm
    _ = ∑ U ∈ (geomMask A B).powerset, (weight U : R) * ∏ m ∈ U, (z m.1 - 1) := by
        refine Finset.sum_congr rfl fun U _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_fitsMark]

/-! ### Part 3: Characterization of `attainable n` and cardinality -/

private lemma crossingPolynomial_eq_profile_comp {n : ℕ} (A B : Fin n → Point) :
    crossingPolynomial A B = (profile (geomMask A B)).comp (X - 1) := by
  have h1 := part1 n A B (Polynomial ℤ) (fun _ => X)
  have hL : ∑ p : Equiv.Perm (Fin n), ∏ _ij ∈ crosses A B p, (X : Polynomial ℤ) =
      crossingPolynomial A B := by
    unfold crossingPolynomial
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.prod_const]
  have hR : (profile (geomMask A B)).comp (X - 1) =
      ∑ U ∈ (geomMask A B).powerset,
        (weight U : Polynomial ℤ) * ∏ _m ∈ U, ((X : Polynomial ℤ) - 1) := by
    unfold profile
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Finset.prod_const]
    simp
  rw [← hL, h1, ← hR]

private lemma part2 (n : ℕ) :
    attainable n = ↑((profiles n).image (fun g => g.comp (X - 1))) ∧
      Nat.card (attainable n) = (profiles n).card := by
  classical
  have hset : attainable n = ↑((profiles n).image (fun g => g.comp (X - 1))) := by
    ext f
    simp only [attainable, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image,
      profiles, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨A, B, hdist, rfl⟩
      refine ⟨profile (geomMask A B), ⟨geomMask A B, ?_, rfl⟩,
        (crossingPolynomial_eq_profile_comp A B).symm⟩
      refine ⟨A, B, hdist, fun m => mem_geomMask_iff A B m⟩
    · rintro ⟨_, ⟨T, ⟨A, B, hdist, hT⟩, rfl⟩, rfl⟩
      have hgm : geomMask A B = T := by
        ext m
        rw [mem_geomMask_iff, ← hT m]
      exact ⟨A, B, hdist, by rw [crossingPolynomial_eq_profile_comp, hgm]⟩
  refine ⟨hset, ?_⟩
  rw [hset, Nat.card_eq_fintype_card]
  have hcoe : Fintype.card (↑((profiles n).image (fun g => g.comp (X - 1))) : Set (Polynomial ℤ)) =
      ((profiles n).image (fun g => g.comp (X - 1))).card := by
    simp
  rw [hcoe]
  refine Finset.card_image_of_injective _ ?_
  intro g₁ g₂ heq
  dsimp at heq
  have hcomp : ∀ g : Polynomial ℤ, (g.comp (X - 1)).comp (X + 1) = g := fun g => by
    rw [Polynomial.comp_assoc]
    simp
  rw [← hcomp g₁, ← hcomp g₂, heq]

/-! ### Part 4: Exact classification for `n = 2` -/

private lemma perm_fin2_univ :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  decide

private lemma crosses_fin2_subset (A B : Fin 2 → Point) (p : Equiv.Perm (Fin 2)) :
    crosses A B p ⊆ {(0, 1)} := by
  intro ij hij
  have hcr := (mem_crosses_iff A B p ij).mp hij
  simp only [Finset.mem_singleton]
  rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp_all

open Classical in
private lemma crosses_fin2_card (A B : Fin 2 → Point) (p : Equiv.Perm (Fin 2)) :
    (crosses A B p).card = if closedMeet (A 0) (B (p 0)) (A 1) (B (p 1)) then 1 else 0 := by
  split_ifs with h
  · have heq : crosses A B p = {(0, 1)} := by
      refine Finset.Subset.antisymm (crosses_fin2_subset A B p) ?_
      rw [Finset.singleton_subset_iff, mem_crosses_iff]
      exact ⟨by decide, h⟩
    rw [heq, Finset.card_singleton]
  · have heq : crosses A B p = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ij hij
      have hmem := crosses_fin2_subset A B p hij
      rw [Finset.mem_singleton] at hmem
      subst hmem
      exact h ((mem_crosses_iff A B p (0, 1)).mp hij).2
    rw [heq, Finset.card_empty]

open Classical in
private lemma crossingPolynomial_fin2 (A B : Fin 2 → Point) :
    crossingPolynomial A B =
      X ^ (if closedMeet (A 0) (B 0) (A 1) (B 1) then 1 else 0) +
      X ^ (if closedMeet (A 0) (B 1) (A 1) (B 0) then 1 else 0) := by
  unfold crossingPolynomial
  rw [perm_fin2_univ, Finset.sum_pair (by decide)]
  rw [crosses_fin2_card, crosses_fin2_card]
  simp only [Equiv.Perm.one_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  by_cases h1 : closedMeet (A 0) (B 0) (A 1) (B 1) <;>
  by_cases h2 : closedMeet (A 0) (B 1) (A 1) (B 0) <;>
  simp [h1, h2]

private lemma distinct_fin2_of_ne {A B : Fin 2 → Point}
    (h01 : A 0 ≠ A 1) (h23 : B 0 ≠ B 1)
    (h02 : A 0 ≠ B 0) (h03 : A 0 ≠ B 1)
    (h12 : A 1 ≠ B 0) (h13 : A 1 ≠ B 1) : distinct A B := by
  intro x y hxy
  rcases x with i | i <;> rcases y with j | j
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · fin_cases i <;> fin_cases j <;> simp_all

private lemma part3 : attainable 2 = {(2 : Polynomial ℤ), 1 + X, 2 * X} := by
  classical
  ext f
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨A, B, _, rfl⟩
    rw [crossingPolynomial_fin2]
    by_cases h1 : closedMeet (A 0) (B 0) (A 1) (B 1) <;>
    by_cases h2 : closedMeet (A 0) (B 1) (A 1) (B 0) <;>
    simp [h1, h2]
    · right; right; ring
    · right; left; ring
    · left; ring
  · rintro (rfl | rfl | rfl)
    · -- `2`: A 0 = (0,0), A 1 = (0,2), B 0 = (1,0), B 1 = (0,1)
      let A : Fin 2 → Point := fun i => if i = 0 then (0, 0) else (0, 2)
      let B : Fin 2 → Point := fun i => if i = 0 then (1, 0) else (0, 1)
      refine ⟨A, B, distinct_fin2_of_ne (by norm_num [A]) (by norm_num [B])
        (by norm_num [A, B]) (by norm_num [A, B]) (by norm_num [A, B]) (by norm_num [A, B]), ?_⟩
      rw [crossingPolynomial_fin2]
      have h1 : ¬ closedMeet (A 0) (B 0) (A 1) (B 1) := by
        rintro ⟨t, s, ht0, ht1, hs0, hs1, hx, hy⟩
        simp [A, B] at hx hy
        linarith
      have h2 : ¬ closedMeet (A 0) (B 1) (A 1) (B 0) := by
        rintro ⟨t, s, ht0, ht1, hs0, hs1, hx, hy⟩
        simp [A, B] at hx hy
        linarith
      simp [h1, h2]; ring
    · -- `1 + X`: A 0 = (0,0), A 1 = (0,1), B 0 = (1,0), B 1 = (1,1)
      let A : Fin 2 → Point := fun i => if i = 0 then (0, 0) else (0, 1)
      let B : Fin 2 → Point := fun i => if i = 0 then (1, 0) else (1, 1)
      refine ⟨A, B, distinct_fin2_of_ne (by norm_num [A]) (by norm_num [B])
        (by norm_num [A, B]) (by norm_num [A, B]) (by norm_num [A, B]) (by norm_num [A, B]), ?_⟩
      rw [crossingPolynomial_fin2]
      have h1 : ¬ closedMeet (A 0) (B 0) (A 1) (B 1) := by
        rintro ⟨t, s, ht0, ht1, hs0, hs1, hx, hy⟩
        simp [A, B] at hx hy
      have h2 : closedMeet (A 0) (B 1) (A 1) (B 0) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;>
        simp [A, B] <;> norm_num
      simp [h1, h2]
    · -- `2 * X`: A 0 = (0,0), A 1 = (1,0), B 0 = (2,0), B 1 = (3,0)
      let A : Fin 2 → Point := fun i => if i = 0 then (0, 0) else (1, 0)
      let B : Fin 2 → Point := fun i => if i = 0 then (2, 0) else (3, 0)
      refine ⟨A, B, distinct_fin2_of_ne (by norm_num [A]) (by norm_num [B])
        (by norm_num [A, B]) (by norm_num [A, B]) (by norm_num [A, B]) (by norm_num [A, B]), ?_⟩
      rw [crossingPolynomial_fin2]
      have h1 : closedMeet (A 0) (B 0) (A 1) (B 1) := by
        refine ⟨1 / 2, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;>
        simp [A, B] <;> norm_num
      have h2 : closedMeet (A 0) (B 1) (A 1) (B 0) := by
        refine ⟨1 / 3, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;>
        simp [A, B] <;> norm_num
      simp [h1, h2]; ring

private lemma main_proof :
    (∀ (n : ℕ) (A B : Fin n → Point) (R : Type) [CommRing R] (z : Pair n → R),
      ∑ p : Equiv.Perm (Fin n), ∏ ij ∈ crosses A B p, z ij =
        ∑ U ∈ (geomMask A B).powerset, (weight U : R) * ∏ m ∈ U, (z m.1 - 1)) ∧
    (∀ n : ℕ, attainable n = ↑((profiles n).image (fun g => g.comp (X - 1))) ∧
      Nat.card (attainable n) = (profiles n).card) ∧
    attainable 2 = {(2 : Polynomial ℤ), 1 + X, 2 * X} :=
  ⟨part1, part2, part3⟩

end OMA_mo_251560_proof

theorem OMA.solution : type_of% @OMA.S_mo_251560.main :=
  OMA_mo_251560_proof.main_proof
