import OMAReductions.R_mo_212361_R1_H2_R1

/-!
# Proof of mo-212361.R1.H2.R1.H1

For every `n ≥ 4`, we construct a convex `n`-gon achieving `fewestCrossings n` together with its
finite crossing set `X` and pairwise-disjoint consecutive-chord record sets `L x`.

Proof outline:
1. Show that `q(i) = (i, i^2)` is `ConvexIndependent ℝ`, so a minimizing convex `n`-gon `p₀` exists
   with `(crossingPoints p₀).ncard = fewestCrossings n`.
2. Re-index `p₀` by taking its lexicographically minimal vertex `v₀` as index `0` and sorting the
   remaining `n - 1` vertices strictly by slope around `p₀ v₀`. Using `ConvexIndependent ℝ`, prove
   that every strictly increasing triple `i < j < k` satisfies `0 < orient (p i) (p j) (p k)`.
3. Prove the exact crossing characterization: two disjoint chords `{a, b}` and `{c, d}` (`a < b`,
   `c < d`) cross in their open segments iff they interleave (`a < c < b < d` or `c < a < d < b`),
   and any crossing pair meets at a unique point. Deduce that `X = (crossingPoints p).toFinset`
   satisfies `∑ x ∈ X, (D x).card.choose 2 = n.choose 4` via the bijection with 4-subsets of `Fin n`.
4. For each `x ∈ X`, sorting the `r = (D x).card ≥ 2` chords in `D x` by their smaller endpoint
   gives `a_0 < ... < a_{r-1} < b_0 < ... < b_{r-1}`. Consecutive chords produce `r` gap pairs
   `(g₁ m, g₂ m)` telescoping to `n`, encoded as `((a_m, b_m, g₂ m ≤ g₁ m), (max, min - 1))`. Each
   record uniquely reconstructs two distinct chords through `x`, making the `L x` pairwise disjoint.
-/

namespace OMA.P_mo_212361_R1_H2_R1_H1

open Finset OMA.S_mo_212361
open scoped Classical

/- ### Section 1: 2D cross product, orientation, and openSegment crossing geometry -/

private def cross (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

private def orient (a b c : Plane) : ℝ := cross (b - a) (c - a)

private lemma cross_anticomm (u v : Plane) : cross v u = -cross u v := by
  simp only [cross]; ring

private lemma cross_self (u : Plane) : cross u u = 0 := by
  simp only [cross]; ring

private lemma orient_swap_bc (a b c : Plane) : orient a c b = -orient a b c := by
  simp only [orient, cross, Prod.fst_sub, Prod.snd_sub]; ring

private lemma orient_cyclic (a b c : Plane) : orient b c a = orient a b c := by
  simp only [orient, cross, Prod.fst_sub, Prod.snd_sub]; ring

private lemma orient_combo_right (a b c d : Plane) (t : ℝ) :
    orient a b ((1 - t) • c + t • d) = (1 - t) * orient a b c + t * orient a b d := by
  simp only [orient, cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private lemma openSegment_eq_combo {a b x : Plane} (hx : x ∈ openSegment ℝ a b) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x = (1 - t) • a + t • b := by
  rw [openSegment_eq_image] at hx
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  exact ⟨t, ht0, ht1, by simp⟩

private lemma combo_mem_openSegment {a b : Plane} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) • a + t • b ∈ openSegment ℝ a b := by
  rw [openSegment_eq_image]
  exact ⟨t, ⟨ht0, ht1⟩, by simp⟩

private lemma not_collinear_of_convexIndependent {n : ℕ} {p : Fin n → Plane}
    (hp : ConvexIndependent ℝ p) {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    orient (p i) (p j) (p k) ≠ 0 := by
  intro h0
  have hne : p j ≠ p i := fun h => hij (hp.injective h).symm
  have hdiff : p j - p i ≠ 0 := sub_ne_zero.mpr hne
  have hcross : (p j - p i).1 * (p k - p i).2 - (p j - p i).2 * (p k - p i).1 = 0 := h0
  have hscalar : ∃ t : ℝ, p k - p i = t • (p j - p i) := by
    by_cases hx : (p j - p i).1 ≠ 0
    · refine ⟨(p k - p i).1 / (p j - p i).1, Prod.ext ?_ ?_⟩
      · simp only [Prod.smul_fst, smul_eq_mul]; field_simp
      · simp only [Prod.smul_snd, smul_eq_mul]
        rw [div_mul_eq_mul_div, eq_div_iff hx]
        linarith
    · push Not at hx
      have hy : (p j - p i).2 ≠ 0 := fun hy => hdiff (Prod.ext hx hy)
      refine ⟨(p k - p i).2 / (p j - p i).2, Prod.ext ?_ ?_⟩
      · simp only [Prod.smul_fst, smul_eq_mul, hx, mul_zero]
        rw [hx, zero_mul, zero_sub, neg_eq_zero] at hcross
        exact (mul_eq_zero.mp hcross).resolve_left hy
      · simp only [Prod.smul_snd, smul_eq_mul]; field_simp
  obtain ⟨t, ht⟩ := hscalar
  have hmem_hull : ∀ (u v z : Fin n) (a b : ℝ), u ≠ z → v ≠ z →
      0 ≤ a → 0 ≤ b → a + b = 1 → p z = a • p u + b • p v → False := by
    intro u v z a b huz hvz ha hb hab heq
    have hmem : p z ∈ convexHull ℝ (p '' {z}ᶜ) := by
      rw [heq]
      exact convex_convexHull ℝ (p '' {z}ᶜ)
        (subset_convexHull ℝ _ ⟨u, huz, rfl⟩)
        (subset_convexHull ℝ _ ⟨v, hvz, rfl⟩) ha hb hab
    exact hp {z}ᶜ z hmem rfl
  by_cases ht0 : t < 0
  · have hpos : 0 < 1 - t := by linarith
    refine hmem_hull j k i (-t / (1 - t)) (1 / (1 - t)) hij.symm hik.symm
      (div_nonneg (by linarith) hpos.le) (div_nonneg zero_le_one hpos.le)
      (by field_simp; ring) ?_
    have h1 := congrArg Prod.fst ht
    have h2 := congrArg Prod.snd ht
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp; linarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp; linarith
  · push Not at ht0
    by_cases ht1 : t ≤ 1
    · refine hmem_hull i j k (1 - t) t hik hjk (by linarith) ht0 (by ring) ?_
      have h1 := congrArg Prod.fst ht
      have h2 := congrArg Prod.snd ht
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> linarith
    · push Not at ht1
      have htpos : 0 < t := by linarith
      refine hmem_hull i k j (1 - 1 / t) (1 / t) hij hjk.symm
        (by rw [sub_nonneg, div_le_one htpos]; linarith) (div_nonneg zero_le_one htpos.le)
        (by ring) ?_
      have h1 := congrArg Prod.fst ht
      have h2 := congrArg Prod.snd ht
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp; linarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp; linarith

private lemma disjoint_of_common_openSegment {n : ℕ} {p : Fin n → Plane}
    (hp : ConvexIndependent ℝ p) {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d)
    (hne_set : ({a, b} : Finset (Fin n)) ≠ {c, d}) {x : Plane}
    (hx1 : x ∈ openSegment ℝ (p a) (p b)) (hx2 : x ∈ openSegment ℝ (p c) (p d)) :
    Disjoint ({a, b} : Finset (Fin n)) {c, d} := by
  have hshare : ∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w →
      x ∈ openSegment ℝ (p u) (p v) → x ∈ openSegment ℝ (p u) (p w) → False := by
    intro u v w huv huw hvw h1 h2
    obtain ⟨s, hs0, _, hxs⟩ := openSegment_eq_combo h1
    obtain ⟨t, ht0, _, hxt⟩ := openSegment_eq_combo h2
    have h1x := congrArg Prod.fst (hxs.symm.trans hxt)
    have h1y := congrArg Prod.snd (hxs.symm.trans hxt)
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1x h1y
    have hor : s * t * orient (p u) (p v) (p w) = 0 := by
      simp only [orient, cross, Prod.fst_sub, Prod.snd_sub]
      have hdx : s * ((p v).1 - (p u).1) = t * ((p w).1 - (p u).1) := by linarith
      have hdy : s * ((p v).2 - (p u).2) = t * ((p w).2 - (p u).2) := by linarith
      calc s * t * (((p v).1 - (p u).1) * ((p w).2 - (p u).2) -
              ((p v).2 - (p u).2) * ((p w).1 - (p u).1))
          = (s * ((p v).1 - (p u).1)) * (t * ((p w).2 - (p u).2)) -
            (s * ((p v).2 - (p u).2)) * (t * ((p w).1 - (p u).1)) := by ring
        _ = (t * ((p w).1 - (p u).1)) * (t * ((p w).2 - (p u).2)) -
            (t * ((p w).2 - (p u).2)) * (t * ((p w).1 - (p u).1)) := by rw [hdx, hdy]
        _ = 0 := by ring
    have hst : s * t ≠ 0 := mul_ne_zero hs0.ne' ht0.ne'
    exact not_collinear_of_convexIndependent hp huv hvw huw ((mul_eq_zero.mp hor).resolve_left hst)
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
  rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2
  · have heq : c = a := h2.symm.trans h1
    subst heq
    exact hshare c b d hab hcd (fun h => hne_set (by subst h; rfl)) hx1 hx2
  · have heq : d = a := h2.symm.trans h1
    subst heq
    exact hshare d b c hab hcd.symm (fun h => hne_set (by subst h; exact Finset.pair_comm _ _))
      hx1 (openSegment_symm ℝ (p c) (p d) ▸ hx2)
  · have heq : c = b := h2.symm.trans h1
    subst heq
    exact hshare c a d hab.symm hcd (fun h => hne_set (by subst h; exact Finset.pair_comm _ _))
      (openSegment_symm ℝ (p a) (p c) ▸ hx1) hx2
  · have heq : d = b := h2.symm.trans h1
    subst heq
    exact hshare d a c hab.symm hcd.symm (fun h => hne_set (by subst h; rfl))
      (openSegment_symm ℝ (p a) (p d) ▸ hx1) (openSegment_symm ℝ (p c) (p d) ▸ hx2)

private lemma unique_intersection_of_convexIndependent {n : ℕ} {p : Fin n → Plane}
    (hp : ConvexIndependent ℝ p) {a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (_had : a ≠ d) (hbc : b ≠ c) (_hbd : b ≠ d) (_hcd : c ≠ d)
    {x y : Plane}
    (hx1 : x ∈ openSegment ℝ (p a) (p b)) (hx2 : x ∈ openSegment ℝ (p c) (p d))
    (hy1 : y ∈ openSegment ℝ (p a) (p b)) (hy2 : y ∈ openSegment ℝ (p c) (p d)) :
    x = y := by
  obtain ⟨s₁, _, _, hxs₁⟩ := openSegment_eq_combo hx1
  obtain ⟨t₁, _, _, hxt₁⟩ := openSegment_eq_combo hx2
  obtain ⟨s₂, _, _, hys₂⟩ := openSegment_eq_combo hy1
  obtain ⟨t₂, _, _, hyt₂⟩ := openSegment_eq_combo hy2
  have hcross_ne : cross (p b - p a) (p d - p c) ≠ 0 := by
    intro h0
    have hor1 : orient (p a) (p b) (p c) = orient (p a) (p b) (p d) := by
      simp only [orient, cross, Prod.fst_sub, Prod.snd_sub] at h0 ⊢; linarith
    have horx : orient (p a) (p b) x = 0 := by
      rw [hxs₁, orient_combo_right]
      simp only [orient, cross, sub_self, Prod.fst_zero, Prod.snd_zero, mul_zero]
      ring
    have horx2 : orient (p a) (p b) x = orient (p a) (p b) (p c) := by
      rw [hxt₁, orient_combo_right, ← hor1]; ring
    exact not_collinear_of_convexIndependent hp hab hbc hac (horx2.symm.trans horx)
  have hdiff_x : (s₁ - s₂) * ((p b).1 - (p a).1) = (t₁ - t₂) * ((p d).1 - (p c).1) := by
    have h1 := congrArg Prod.fst (hxs₁.symm.trans hxt₁)
    have h2 := congrArg Prod.fst (hys₂.symm.trans hyt₂)
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1 h2
    linarith
  have hdiff_y : (s₁ - s₂) * ((p b).2 - (p a).2) = (t₁ - t₂) * ((p d).2 - (p c).2) := by
    have h1 := congrArg Prod.snd (hxs₁.symm.trans hxt₁)
    have h2 := congrArg Prod.snd (hys₂.symm.trans hyt₂)
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at h1 h2
    linarith
  have hs_eq : (s₁ - s₂) * cross (p b - p a) (p d - p c) = 0 := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]
    calc (s₁ - s₂) * (((p b).1 - (p a).1) * ((p d).2 - (p c).2) -
            ((p b).2 - (p a).2) * ((p d).1 - (p c).1))
        = ((s₁ - s₂) * ((p b).1 - (p a).1)) * ((p d).2 - (p c).2) -
          ((s₁ - s₂) * ((p b).2 - (p a).2)) * ((p d).1 - (p c).1) := by ring
      _ = ((t₁ - t₂) * ((p d).1 - (p c).1)) * ((p d).2 - (p c).2) -
          ((t₁ - t₂) * ((p d).2 - (p c).2)) * ((p d).1 - (p c).1) := by rw [hdiff_x, hdiff_y]
      _ = 0 := by ring
  have hs12 : s₁ = s₂ := sub_eq_zero.mp ((mul_eq_zero.mp hs_eq).resolve_right hcross_ne)
  rw [hxs₁, hys₂, hs12]

private lemma openSegment_inter_iff_orient {a b c d : Plane}
    (habc : orient a b c ≠ 0) (habd : orient a b d ≠ 0)
    (hcda : orient c d a ≠ 0) (hcdb : orient c d b ≠ 0) :
    (∃ x, x ∈ openSegment ℝ a b ∧ x ∈ openSegment ℝ c d) ↔
      (orient a b c * orient a b d < 0 ∧ orient c d a * orient c d b < 0) := by
  constructor
  · rintro ⟨x, hx1, hx2⟩
    obtain ⟨s, hs0, hs1, hxs⟩ := openSegment_eq_combo hx1
    obtain ⟨t, ht0, ht1, hxt⟩ := openSegment_eq_combo hx2
    have h1 : (1 - t) * orient a b c + t * orient a b d = 0 := by
      rw [← orient_combo_right, ← hxt, hxs, orient_combo_right]
      simp only [orient, cross, sub_self, Prod.fst_zero, Prod.snd_zero]
      ring
    have h2 : (1 - s) * orient c d a + s * orient c d b = 0 := by
      rw [← orient_combo_right, ← hxs, hxt, orient_combo_right]
      simp only [orient, cross, sub_self, Prod.fst_zero, Prod.snd_zero]
      ring
    constructor
    · have hprod : t * (1 - t) * (orient a b c * orient a b d) =
          -(t * orient a b d) ^ 2 := by
        linear_combination (t * orient a b d) * h1
      have hpos : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
      have hsq : 0 < (t * orient a b d) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ht0.ne' habd)
      nlinarith
    · have hprod : s * (1 - s) * (orient c d a * orient c d b) =
          -(s * orient c d b) ^ 2 := by
        linear_combination (s * orient c d b) * h2
      have hpos : 0 < s * (1 - s) := mul_pos hs0 (by linarith)
      have hsq : 0 < (s * orient c d b) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hs0.ne' hcdb)
      nlinarith
  · rintro ⟨h1, h2⟩
    set α := orient a b c
    set β := orient a b d
    set γ := orient c d a
    set δ := orient c d b
    have hαβ_ne : α - β ≠ 0 := fun h => by
      have : α = β := sub_eq_zero.mp h
      rw [this] at h1
      nlinarith [sq_nonneg β]
    have hγδ_ne : γ - δ ≠ 0 := fun h => by
      have : γ = δ := sub_eq_zero.mp h
      rw [this] at h2
      nlinarith [sq_nonneg δ]
    have hD : γ - δ = -(α - β) := by
      simp only [α, β, γ, δ, orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
    set t := α / (α - β)
    set s := γ / (γ - δ)
    have ht_bounds : 0 < t ∧ t < 1 := by
      dsimp only [t]
      rcases lt_or_gt_of_ne habc with hneg | hpos
      · have hb : 0 < β := by nlinarith
        exact ⟨div_pos_of_neg_of_neg hneg (by linarith),
          (div_lt_one_of_neg (by linarith)).mpr (by linarith)⟩
      · have hb : β < 0 := by nlinarith
        exact ⟨div_pos hpos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    have hs_bounds : 0 < s ∧ s < 1 := by
      dsimp only [s]
      rcases lt_or_gt_of_ne hcda with hneg | hpos
      · have hd : 0 < δ := by nlinarith
        exact ⟨div_pos_of_neg_of_neg hneg (by linarith),
          (div_lt_one_of_neg (by linarith)).mpr (by linarith)⟩
      · have hd : δ < 0 := by nlinarith
        exact ⟨div_pos hpos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    have heq : (1 - s) • a + s • b = (1 - t) • c + t • d := by
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, s, t, hD]
        field_simp
        simp only [α, β, γ, orient, cross, Prod.fst_sub, Prod.snd_sub]
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, s, t, hD]
        field_simp
        simp only [α, β, γ, orient, cross, Prod.fst_sub, Prod.snd_sub]
        ring
    refine ⟨(1 - s) • a + s • b, combo_mem_openSegment hs_bounds.1 hs_bounds.2, ?_⟩
    rw [heq]
    exact combo_mem_openSegment ht_bounds.1 ht_bounds.2

/- ### Section 2: Existence of a minimizing convex n-gon and cyclic ordering -/

private lemma parabola_convexIndependent (n : ℕ) :
    ConvexIndependent ℝ (fun i : Fin n => ((i.val : ℝ), ((i.val : ℝ) ^ 2))) := by
  intro s i hi
  by_contra his
  let S : Set Plane := {z | (1 : ℝ) ≤ z.2 - 2 * (i.val : ℝ) * z.1 + (i.val : ℝ) ^ 2}
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    simp only [S, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    nlinarith
  have hsub : (fun j : Fin n => ((j.val : ℝ), ((j.val : ℝ) ^ 2))) '' s ⊆ S := by
    rintro _ ⟨j, hj, rfl⟩
    simp only [S, Set.mem_ofPred_eq]
    have hne : j.val ≠ i.val := fun h => his (Fin.ext h ▸ hj)
    have h1 : (1 : ℝ) ≤ (i.val : ℝ) - (j.val : ℝ) ∨ (1 : ℝ) ≤ (j.val : ℝ) - (i.val : ℝ) := by
      rcases lt_or_gt_of_ne hne with h | h
      · left
        have hnat : 1 + j.val ≤ i.val := by omega
        have hcast : (1 : ℝ) + (j.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hnat
        linarith
      · right
        have hnat : 1 + i.val ≤ j.val := by omega
        have hcast : (1 : ℝ) + (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hnat
        linarith
    rcases h1 with h | h <;> nlinarith
  have hmem := convexHull_min hsub hconv hi
  simp only [S, Set.mem_ofPred_eq] at hmem
  linarith

private lemma crossingPoints_finite {n : ℕ} {p : Fin n → Plane}
    (hp : ConvexIndependent ℝ p) : (crossingPoints p).Finite := by
  let pairs : Finset (Fin 4 ↪ Fin n) := Finset.univ
  have hsub : crossingPoints p ⊆
      ⋃ a ∈ (pairs : Set (Fin 4 ↪ Fin n)),
        (openSegment ℝ (p (a 0)) (p (a 1)) ∩ openSegment ℝ (p (a 2)) (p (a 3))) := by
    intro x hx
    obtain ⟨a, h1, h2⟩ := hx
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_univ a)) ⟨h1, h2⟩
  refine Set.Finite.subset (Set.Finite.biUnion pairs.finite_toSet fun a _ => ?_) hsub
  refine Set.Subsingleton.finite fun x hx y hy => ?_
  exact unique_intersection_of_convexIndependent hp
    (a.injective.ne (by decide)) (a.injective.ne (by decide)) (a.injective.ne (by decide))
    (a.injective.ne (by decide)) (a.injective.ne (by decide)) (a.injective.ne (by decide))
    hx.1 hx.2 hy.1 hy.2

private lemma exists_cyclic_reindexing {n : ℕ} (hn : 4 ≤ n) {p₀ : Fin n → Plane}
    (hp₀ : ConvexIndependent ℝ p₀) :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ i j k : Fin n, i < j → j < k → 0 < orient (p₀ (σ i)) (p₀ (σ j)) (p₀ (σ k)) := by
  have hnpos : 0 < n := by omega
  let lex : Plane → Plane → Prop := fun u v => u.1 < v.1 ∨ (u.1 = v.1 ∧ u.2 < v.2)
  have hlex_irrefl : ∀ u, ¬ lex u u := fun u h => by
    rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
  have hlex_trans : ∀ u v w, lex u v → lex v w → lex u w := fun u v w h1 h2 => by
    rcases h1 with h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | ⟨h2a, h2b⟩
    · exact Or.inl (lt_trans h1 h2)
    · exact Or.inl (h2a ▸ h1)
    · exact Or.inl (h1a.symm ▸ h2)
    · exact Or.inr ⟨h1a.trans h2a, lt_trans h1b h2b⟩
  have hlex_total : ∀ u v : Fin n, u ≠ v → lex (p₀ u) (p₀ v) ∨ lex (p₀ v) (p₀ u) := by
    intro u v huv
    have hne : p₀ u ≠ p₀ v := fun h => huv (hp₀.injective h)
    rcases lt_trichotomy (p₀ u).1 (p₀ v).1 with h1 | h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases lt_trichotomy (p₀ u).2 (p₀ v).2 with h2 | h2 | h2
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact (hne (Prod.ext h1 h2)).elim
      · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
    · exact Or.inr (Or.inl h1)
  -- Lexicographically minimal vertex v₀
  have hv₀_ex : ∃ v₀ : Fin n, ∀ v : Fin n, v ≠ v₀ → lex (p₀ v₀) (p₀ v) := by
    have hsub : ∀ s : Finset (Fin n), s.Nonempty → ∃ m ∈ s, ∀ v ∈ s, v ≠ m → lex (p₀ m) (p₀ v) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro h; exact absurd h Finset.not_nonempty_empty
      | insert a s ha ih =>
        intro _
        rcases s.eq_empty_or_nonempty with rfl | hne
        · exact ⟨a, Finset.mem_singleton_self a, fun v hv hne =>
            (hne (Finset.mem_singleton.mp hv)).elim⟩
        · obtain ⟨m, hm, hmin⟩ := ih hne
          have ham : a ≠ m := fun h => ha (h ▸ hm)
          rcases hlex_total a m ham with hlt | hlt
          · refine ⟨a, Finset.mem_insert_self a s, fun v hv hne => ?_⟩
            rcases Finset.mem_insert.mp hv with rfl | hvs
            · exact (hne rfl).elim
            · by_cases hvm : v = m
              · exact hvm ▸ hlt
              · exact hlex_trans _ _ _ hlt (hmin v hvs hvm)
          · refine ⟨m, Finset.mem_insert_of_mem hm, fun v hv hne => ?_⟩
            rcases Finset.mem_insert.mp hv with rfl | hvs
            · exact hlt
            · exact hmin v hvs hne
    obtain ⟨v₀, _, hmin⟩ := hsub Finset.univ ⟨⟨0, hnpos⟩, Finset.mem_univ _⟩
    exact ⟨v₀, fun v hv => hmin v (Finset.mem_univ v) hv⟩
  obtain ⟨v₀, hv₀⟩ := hv₀_ex
  let S : Finset (Fin n) := Finset.univ.erase v₀
  have hScard : S.card = n - 1 := by
    simp [S]
  let lt : Fin n → Fin n → Prop := fun a b => 0 < cross (p₀ a - p₀ v₀) (p₀ b - p₀ v₀)
  have hhr : ∀ a ∈ S, 0 < (p₀ a - p₀ v₀).1 ∨ ((p₀ a - p₀ v₀).1 = 0 ∧ 0 < (p₀ a - p₀ v₀).2) := by
    intro a ha
    have hne : a ≠ v₀ := (Finset.mem_erase.mp ha).1
    rcases hv₀ a hne with h | ⟨h1, h2⟩
    · left; simp only [Prod.fst_sub]; linarith
    · right; simp only [Prod.fst_sub, Prod.snd_sub]; exact ⟨by linarith, by linarith⟩
  have hlt_irrefl : ∀ a, ¬ lt a a := fun a => by simp [lt, cross_self]
  have hlt_asymm : ∀ a b, lt a b → ¬ lt b a := fun a b h1 h2 => by
    dsimp only [lt] at h1 h2
    rw [cross_anticomm] at h2
    linarith
  have hlt_tri : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → lt a b ∨ lt b a := by
    intro a ha b hb hab
    have hav : v₀ ≠ a := (Finset.mem_erase.mp ha).1.symm
    have hbv : v₀ ≠ b := (Finset.mem_erase.mp hb).1.symm
    have hne : orient (p₀ v₀) (p₀ a) (p₀ b) ≠ 0 :=
      not_collinear_of_convexIndependent hp₀ hav hab hbv
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · right; dsimp only [lt]; dsimp only [orient] at hneg; rw [cross_anticomm]; linarith
    · left; exact hpos
  have hlt_trans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, lt a b → lt b c → lt a c := by
    intro a ha b hb c hc hab hbc
    dsimp only [lt] at hab hbc ⊢
    set u := p₀ a - p₀ v₀
    set v := p₀ b - p₀ v₀
    set w := p₀ c - p₀ v₀
    change 0 < cross u v at hab
    change 0 < cross v w at hbc
    have hid1 : v.1 * cross u w = w.1 * cross u v + u.1 * cross v w := by
      simp only [cross]; ring
    rcases hhr b hb with hv1 | ⟨hv1, hv2⟩
    · change 0 < v.1 at hv1
      rcases hhr a ha with hu1 | ⟨hu1, hu2⟩
      · change 0 < u.1 at hu1
        have hw1 : 0 ≤ w.1 := by rcases hhr c hc with h | ⟨h, _⟩ <;> (change _ at h; linarith)
        nlinarith
      · change u.1 = 0 at hu1; change 0 < u.2 at hu2
        rcases hhr c hc with hw1 | ⟨hw1, hw2⟩
        · change 0 < w.1 at hw1; nlinarith
        · change w.1 = 0 at hw1; change 0 < w.2 at hw2
          simp only [cross, hu1, zero_mul, zero_sub] at hab
          nlinarith
    · change v.1 = 0 at hv1; change 0 < v.2 at hv2
      simp only [cross, hv1, zero_mul, zero_sub] at hbc
      have hw1 : 0 ≤ w.1 := by rcases hhr c hc with h | ⟨h, _⟩ <;> (change _ at h; linarith)
      nlinarith
  -- Rank bijection onto Fin n
  let rk (a : Fin n) : ℕ := (S.filter fun b => lt b a).card
  have hrk_mono : ∀ a ∈ S, ∀ b ∈ S, lt a b → rk a < rk b := by
    intro a ha b hb hab
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro c hc
      have hc1 := Finset.mem_filter.mp hc
      exact Finset.mem_filter.mpr ⟨hc1.1, hlt_trans c hc1.1 a ha b hb hc1.2 hab⟩
    · intro heq
      have hmem : a ∈ S.filter fun c => lt c b := Finset.mem_filter.mpr ⟨ha, hab⟩
      rw [← heq] at hmem
      exact hlt_irrefl a (Finset.mem_filter.mp hmem).2
  have hrk_lt : ∀ a ∈ S, rk a < n - 1 := by
    intro a ha
    have hsub : S.filter (fun b => lt b a) ⊆ S.erase a := by
      intro b hb
      have hb1 := Finset.mem_filter.mp hb
      exact Finset.mem_erase.mpr ⟨fun h => hlt_irrefl a (h ▸ hb1.2), hb1.1⟩
    have hcard : rk a ≤ (S.erase a).card := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ha, hScard] at hcard
    omega
  let f : Fin n → Fin n := fun a =>
    if ha : a = v₀ then ⟨0, hnpos⟩ else ⟨rk a + 1, by
      have hmem : a ∈ S := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
      have := hrk_lt a hmem
      omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : a = v₀ <;> by_cases hb : b = v₀
    · exact ha.trans hb.symm
    · have hval := congrArg Fin.val hab
      simp only [f, dif_pos ha, dif_neg hb] at hval
      omega
    · have hval := congrArg Fin.val hab
      simp only [f, dif_neg ha, dif_pos hb] at hval
      omega
    · have haS : a ∈ S := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
      have hbS : b ∈ S := Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩
      have hval := congrArg Fin.val hab
      simp only [f, dif_neg ha, dif_neg hb] at hval
      by_contra hne
      rcases hlt_tri a haS b hbS hne with hlt | hlt
      · have := hrk_mono a haS b hbS hlt; omega
      · have := hrk_mono b hbS a haS hlt; omega
  let e : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let σ : Equiv.Perm (Fin n) := e.symm
  have hσ0 : σ ⟨0, hnpos⟩ = v₀ := by
    apply e.injective
    simp only [σ, Equiv.apply_symm_apply]
    change ⟨0, hnpos⟩ = f v₀
    simp [f]
  have hσ_ne0 : ∀ i : Fin n, 0 < i.val → σ i ∈ S := by
    intro i hi
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have h0 : e (σ i) = e v₀ := congrArg e heq
    rw [Equiv.apply_symm_apply] at h0
    have hv : i.val = (f v₀).val := congrArg Fin.val h0
    simp only [f, dif_pos rfl] at hv
    omega
  have hσ_lt : ∀ i j : Fin n, 0 < i.val → i < j → lt (σ i) (σ j) := by
    intro i j hi hij
    have hiS : σ i ∈ S := hσ_ne0 i hi
    have hjS : σ j ∈ S := hσ_ne0 j (lt_trans hi hij)
    have hne : σ i ≠ σ j := fun h => hij.ne (σ.injective h)
    have hfi : (f (σ i)).val = i.val := congrArg Fin.val (e.apply_symm_apply i)
    have hfj : (f (σ j)).val = j.val := congrArg Fin.val (e.apply_symm_apply j)
    have hri : rk (σ i) + 1 = i.val := by
      have h1 : σ i ≠ v₀ := (Finset.mem_erase.mp hiS).1
      simpa only [f, dif_neg h1] using hfi
    have hrj : rk (σ j) + 1 = j.val := by
      have h1 : σ j ≠ v₀ := (Finset.mem_erase.mp hjS).1
      simpa only [f, dif_neg h1] using hfj
    rcases hlt_tri (σ i) hiS (σ j) hjS hne with hlt | hlt
    · exact hlt
    · have := hrk_mono (σ j) hjS (σ i) hiS hlt
      exact absurd (lt_trans (show rk (σ i) < rk (σ j) by omega) this) (lt_irrefl _)
  refine ⟨σ, fun i j k hij hjk => ?_⟩
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, hnpos⟩ := Fin.ext hi0
    rw [hi_eq, hσ0]
    exact hσ_lt j k (by omega) hjk
  · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
    have huv : 0 < cross (p₀ (σ i) - p₀ v₀) (p₀ (σ j) - p₀ v₀) := hσ_lt i j hi_pos hij
    have hvw : 0 < cross (p₀ (σ j) - p₀ v₀) (p₀ (σ k) - p₀ v₀) := hσ_lt j k (by omega) hjk
    have huw : 0 < cross (p₀ (σ i) - p₀ v₀) (p₀ (σ k) - p₀ v₀) := hσ_lt i k hi_pos (lt_trans hij hjk)
    set u := p₀ (σ i) - p₀ v₀
    set v := p₀ (σ j) - p₀ v₀
    set w := p₀ (σ k) - p₀ v₀
    have hor_eq : orient (p₀ (σ i)) (p₀ (σ j)) (p₀ (σ k)) =
        cross v w + cross u v - cross u w := by
      simp only [orient, u, v, w, cross, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [hor_eq]
    by_contra hle
    push Not at hle
    set α := cross v w / cross u w
    set β := cross u v / cross u w
    have hα : 0 < α := div_pos hvw huw
    have hβ : 0 < β := div_pos huv huw
    have hsum : α + β ≤ 1 := by
      dsimp only [α, β]
      rw [← add_div, div_le_one huw]
      linarith
    have hv_eq : p₀ (σ j) = (1 - α - β) • p₀ v₀ + α • p₀ (σ i) + β • p₀ (σ k) := by
      have hid_x : cross u w * ((p₀ (σ j)).1 - (p₀ v₀).1) =
          cross v w * ((p₀ (σ i)).1 - (p₀ v₀).1) + cross u v * ((p₀ (σ k)).1 - (p₀ v₀).1) := by
        simp only [u, v, w, cross, Prod.fst_sub, Prod.snd_sub]; ring
      have hid_y : cross u w * ((p₀ (σ j)).2 - (p₀ v₀).2) =
          cross v w * ((p₀ (σ i)).2 - (p₀ v₀).2) + cross u v * ((p₀ (σ k)).2 - (p₀ v₀).2) := by
        simp only [u, v, w, cross, Prod.fst_sub, Prod.snd_sub]; ring
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, α, β]
        field_simp [huw.ne']
        linarith
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, α, β]
        field_simp [huw.ne']
        linarith
    have hne0 : v₀ ≠ σ j := (Finset.mem_erase.mp (hσ_ne0 j (by omega))).1.symm
    have hnei : σ i ≠ σ j := fun h => hij.ne (σ.injective h)
    have hnek : σ k ≠ σ j := fun h => hjk.ne.symm (σ.injective h)
    have hmem : p₀ (σ j) ∈ convexHull ℝ (p₀ '' {σ j}ᶜ) := by
      have h1 : p₀ v₀ ∈ convexHull ℝ (p₀ '' {σ j}ᶜ) := subset_convexHull ℝ _ ⟨v₀, hne0, rfl⟩
      have h2 : p₀ (σ i) ∈ convexHull ℝ (p₀ '' {σ j}ᶜ) := subset_convexHull ℝ _ ⟨σ i, hnei, rfl⟩
      have h3 : p₀ (σ k) ∈ convexHull ℝ (p₀ '' {σ j}ᶜ) := subset_convexHull ℝ _ ⟨σ k, hnek, rfl⟩
      have hαβ : 0 < α + β := by linarith
      have hmid : (α / (α + β)) • p₀ (σ i) + (β / (α + β)) • p₀ (σ k) ∈
          convexHull ℝ (p₀ '' {σ j}ᶜ) :=
        convex_convexHull ℝ _ h2 h3 (div_nonneg hα.le hαβ.le) (div_nonneg hβ.le hαβ.le)
          (by field_simp)
      have hcomb := convex_convexHull ℝ _ h1 hmid (by linarith : 0 ≤ 1 - (α + β)) hαβ.le (by ring)
      have heq : (1 - (α + β)) • p₀ v₀ + (α + β) • ((α / (α + β)) • p₀ (σ i) +
          (β / (α + β)) • p₀ (σ k)) = p₀ (σ j) := by
        rw [hv_eq]
        apply Prod.ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp [hαβ.ne']; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp [hαβ.ne']; ring
      rwa [heq] at hcomb
    exact hp₀ {σ j}ᶜ (σ j) hmem rfl

/- ### Section 3: Interleaving criterion and 4-subset crossing bijection -/

private lemma interleaving_iff_cross {n : ℕ} {p : Fin n → Plane}
    (hp : ConvexIndependent ℝ p)
    (hcyc : ∀ i j k : Fin n, i < j → j < k → 0 < orient (p i) (p j) (p k))
    {a b c d : Fin n} (hab : a < b) (hcd : c < d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (∃ x, x ∈ openSegment ℝ (p a) (p b) ∧ x ∈ openSegment ℝ (p c) (p d)) ↔
      ((a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)) := by
  have hor_pos : ∀ u v w : Fin n, u < v → v < w → 0 < orient (p u) (p v) (p w) := hcyc
  rw [openSegment_inter_iff_orient
    (not_collinear_of_convexIndependent hp hab.ne hbc hac)
    (not_collinear_of_convexIndependent hp hab.ne hbd had)
    (not_collinear_of_convexIndependent hp hcd.ne had.symm hac.symm)
    (not_collinear_of_convexIndependent hp hcd.ne hbd.symm hbc.symm)]
  have h1 : ∀ u v w z : Fin n, u < v → v < w → w < z →
      orient (p u) (p w) (p v) * orient (p u) (p w) (p z) < 0 ∧
      orient (p v) (p z) (p u) * orient (p v) (p z) (p w) < 0 := by
    intro u v w z huv hvw hwz
    have h1 := hor_pos u v w huv hvw
    have h2 := hor_pos u w z (lt_trans huv hvw) hwz
    have h3 := hor_pos u v z huv (lt_trans hvw hwz)
    have h4 := hor_pos v w z hvw hwz
    have hcyc_vzu : orient (p v) (p z) (p u) = orient (p u) (p v) (p z) := by
      rw [orient_cyclic, orient_cyclic]
    rw [orient_swap_bc (p u) (p v) (p w), hcyc_vzu, orient_swap_bc (p v) (p w) (p z)]
    constructor <;> nlinarith
  have hsep : ∀ u v w z : Fin n, u < v → v < w → w < z →
      0 < orient (p u) (p v) (p w) * orient (p u) (p v) (p z) := by
    intro u v w z huv hvw hwz
    exact mul_pos (hor_pos u v w huv hvw) (hor_pos u v z huv (lt_trans hvw hwz))
  have hnest : ∀ u v w z : Fin n, u < v → v < w → w < z →
      0 < orient (p u) (p z) (p v) * orient (p u) (p z) (p w) := by
    intro u v w z huv hvw hwz
    have h1 := hor_pos u v z huv (lt_trans hvw hwz)
    have h2 := hor_pos u w z (lt_trans huv hvw) hwz
    rw [orient_swap_bc (p u) (p v) (p z), orient_swap_bc (p u) (p w) (p z)]
    nlinarith
  constructor
  · rintro ⟨hA, hB⟩
    rcases lt_or_gt_of_ne hac with hac' | hca'
    · rcases lt_or_gt_of_ne hbc with hbc' | hcb'
      · exfalso
        have := hsep a b c d hab hbc' hcd
        linarith
      · rcases lt_or_gt_of_ne hbd with hbd' | hdb'
        · exact Or.inl ⟨hac', hcb', hbd'⟩
        · exfalso
          have := hnest a c d b hac' hcd hdb'
          -- hnest gives 0 < orient a b c * orient a b d
          linarith
    · rcases lt_or_gt_of_ne had with had' | hda'
      · rcases lt_or_gt_of_ne hbd with hbd' | hdb'
        · exfalso
          have := hnest c a b d hca' hab hbd'
          linarith
        · exact Or.inr ⟨hca', had', hdb'⟩
      · exfalso
        have := hsep c d a b hcd hda' hab
        linarith
  · rintro (⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩)
    · exact h1 a c b d h1' h2' h3'
    · have h := h1 c a d b h1' h2' h3'
      exact ⟨h.2, h.1⟩

private lemma card_two_eq_pair {α : Type*} [LinearOrder α] {e : Finset α} (he : e.card = 2) :
    ∃ a b : α, a < b ∧ e = {a, b} := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp he
  rcases lt_or_gt_of_ne huv with h | h
  · exact ⟨u, v, h, rfl⟩
  · exact ⟨v, u, h, Finset.pair_comm u v⟩

private lemma card_four_sorted {α : Type*} [LinearOrder α] {s : Finset α} (hs : s.card = 4) :
    ∃ v₀ v₁ v₂ v₃ : α, v₀ < v₁ ∧ v₁ < v₂ ∧ v₂ < v₃ ∧ s = {v₀, v₁, v₂, v₃} := by
  let f := s.orderEmbOfFin hs
  refine ⟨f 0, f 1, f 2, f 3, f.strictMono (by decide), f.strictMono (by decide),
    f.strictMono (by decide), ?_⟩
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hz
    have hmem : z ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hz
    obtain ⟨i, rfl⟩ := hmem
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> exact Finset.orderEmbOfFin_mem s hs _

/- ### Section 4: Consecutive chord gaps and telescoping bound -/

private lemma sum_nat_sub_telescope (v : ℕ → ℕ) (m : ℕ) (hmono : ∀ i < m, v i ≤ v (i + 1)) :
    ∑ i ∈ Finset.range m, (v (i + 1) - v i) = v m - v 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih (fun i hi => hmono i (by omega))]
    have h0m : v 0 ≤ v m := by
      clear ih
      induction m with
      | zero => exact le_rfl
      | succ k ihk => exact le_trans (ihk (fun i hi => hmono i (by omega))) (hmono k (by omega))
    have hms : v m ≤ v (m + 1) := hmono m (by omega)
    omega

private lemma cyclic_gaps_sum (n r : ℕ) (hr : 2 ≤ r) (v : Fin (2 * r) → ℕ)
    (hmono : ∀ i j : Fin (2 * r), i < j → v i < v j)
    (hlt : ∀ i : Fin (2 * r), v i < n) :
    let g₁ (m : Fin r) : ℕ := v ⟨m.val + 1, by omega⟩ - v ⟨m.val, by omega⟩
    let g₂ (m : Fin r) : ℕ :=
      if h : m.val + 1 < r then v ⟨r + m.val + 1, by omega⟩ - v ⟨r + m.val, by omega⟩
      else n + v ⟨0, by omega⟩ - v ⟨2 * r - 1, by omega⟩
    ∑ m : Fin r, (g₁ m + g₂ m) = n := by
  intro g₁ g₂
  let w : ℕ → ℕ := fun i => if hi : i < 2 * r then v ⟨i, hi⟩ else n
  have hw_mono : ∀ i < 2 * r - 1, w i ≤ w (i + 1) := by
    intro i hi
    simp only [w, dif_pos (by omega : i < 2 * r), dif_pos (by omega : i + 1 < 2 * r)]
    exact (hmono ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (by simp [Fin.lt_def])).le
  have htel := sum_nat_sub_telescope w (2 * r - 1) hw_mono
  have hw0 : w 0 = v ⟨0, by omega⟩ := by simp [w, show 0 < 2 * r by omega]
  have hwlast : w (2 * r - 1) = v ⟨2 * r - 1, by omega⟩ := by simp [w, show 2 * r - 1 < 2 * r by omega]
  rw [hw0, hwlast] at htel
  have hsum1 : ∑ m : Fin r, g₁ m = ∑ i ∈ Finset.range r, (w (i + 1) - w i) := by
    have h1 : ∑ m : Fin r, g₁ m = ∑ m : Fin r, (w (m.val + 1) - w m.val) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [g₁, w, dif_pos (by omega : m.val < 2 * r), dif_pos (by omega : m.val + 1 < 2 * r)]
    rw [h1, Fin.sum_univ_eq_sum_range (fun i => w (i + 1) - w i)]
  have hsum2 : ∑ m : Fin r, g₂ m =
      (∑ i ∈ Finset.range (r - 1), (w (r + i + 1) - w (r + i))) +
      (n + v ⟨0, by omega⟩ - v ⟨2 * r - 1, by omega⟩) := by
    have h2 : ∑ m : Fin r, g₂ m =
        ∑ m : Fin r, (if m.val + 1 < r then w (r + m.val + 1) - w (r + m.val)
          else n + v ⟨0, by omega⟩ - v ⟨2 * r - 1, by omega⟩) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hm : m.val + 1 < r
      · simp only [g₂, dif_pos hm, if_pos hm, w, dif_pos (by omega : r + m.val < 2 * r),
          dif_pos (by omega : r + m.val + 1 < 2 * r)]
      · simp only [g₂, dif_neg hm, if_neg hm]
    rw [h2, Fin.sum_univ_eq_sum_range (fun i => if i + 1 < r then w (r + i + 1) - w (r + i)
      else n + v ⟨0, by omega⟩ - v ⟨2 * r - 1, by omega⟩)]
    have hr_eq : r = (r - 1) + 1 := by omega
    conv_lhs => arg 1; rw [hr_eq]
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hir : i < r - 1 := Finset.mem_range.mp hi
      simp only [if_pos (by omega : i + 1 < r)]
    · simp only [if_neg (by omega : ¬ r - 1 + 1 < r)]
  rw [Finset.sum_add_distrib, hsum1, hsum2, ← add_assoc]
  have hjoin :
      (∑ i ∈ Finset.range r, (w (i + 1) - w i)) +
      (∑ i ∈ Finset.range (r - 1), (w (r + i + 1) - w (r + i))) =
      ∑ i ∈ Finset.range (2 * r - 1), (w (i + 1) - w i) := by
    rw [show 2 * r - 1 = r + (r - 1) by omega, Finset.sum_range_add]
  rw [hjoin, htel]
  have hv0_le : v ⟨0, by omega⟩ ≤ v ⟨2 * r - 1, by omega⟩ :=
    (hmono ⟨0, by omega⟩ ⟨2 * r - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))).le
  have hvlast_lt : v ⟨2 * r - 1, by omega⟩ < n := hlt ⟨2 * r - 1, by omega⟩
  omega

private lemma pair_eq_of_lt {n : ℕ} {u v s t : Fin n} (huv : u < v) (hst : s < t)
    (heq : ({u, v} : Finset (Fin n)) = {s, t}) : u = s ∧ v = t := by
  have hu : u ∈ ({s, t} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self u {v}
  have hv : v ∈ ({s, t} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  have h1 : u.val < v.val := huv
  have h2 : s.val < t.val := hst
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd h1 (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · omega
  · exact absurd h1 (lt_irrefl _)

private lemma four_sorted_eq {n : ℕ} {u₀ u₁ u₂ u₃ w₀ w₁ w₂ w₃ : Fin n}
    (hu01 : u₀ < u₁) (hu12 : u₁ < u₂) (hu23 : u₂ < u₃)
    (hw01 : w₀ < w₁) (hw12 : w₁ < w₂) (hw23 : w₂ < w₃)
    (hset : ({u₀, u₂} : Finset (Fin n)) ∪ {u₁, u₃} = {w₀, w₂} ∪ {w₁, w₃}) :
    u₀ = w₀ ∧ u₁ = w₁ ∧ u₂ = w₂ ∧ u₃ = w₃ := by
  have hmem : ∀ z : Fin n, (z = u₀ ∨ z = u₂ ∨ z = u₁ ∨ z = u₃) ↔
      (z = w₀ ∨ z = w₂ ∨ z = w₁ ∨ z = w₃) := by
    intro z
    have hz := Finset.ext_iff.mp hset z
    simpa only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc] using hz
  have hu01' : u₀.val < u₁.val := hu01
  have hu12' : u₁.val < u₂.val := hu12
  have hu23' : u₂.val < u₃.val := hu23
  have hw01' : w₀.val < w₁.val := hw01
  have hw12' : w₁.val < w₂.val := hw12
  have hw23' : w₂.val < w₃.val := hw23
  have hu0 : u₀ = w₀ := by
    have h1 := (hmem u₀).mp (Or.inl rfl)
    have h2 := (hmem w₀).mpr (Or.inl rfl)
    have hle1 : w₀.val ≤ u₀.val := by rcases h1 with rfl | rfl | rfl | rfl <;> omega
    have hle2 : u₀.val ≤ w₀.val := by rcases h2 with rfl | rfl | rfl | rfl <;> omega
    exact Fin.ext (le_antisymm hle2 hle1)
  subst hu0
  have hu1 : u₁ = w₁ := by
    have h1 := (hmem u₁).mp (Or.inr (Or.inr (Or.inl rfl)))
    have h2 := (hmem w₁).mpr (Or.inr (Or.inr (Or.inl rfl)))
    have hle1 : w₁.val ≤ u₁.val := by
      rcases h1 with h | h | h | h <;> have := congrArg Fin.val h <;> omega
    have hle2 : u₁.val ≤ w₁.val := by
      rcases h2 with h | h | h | h <;> have := congrArg Fin.val h <;> omega
    exact Fin.ext (le_antisymm hle2 hle1)
  subst hu1
  have hu2 : u₂ = w₂ := by
    have h1 := (hmem u₂).mp (Or.inr (Or.inl rfl))
    have h2 := (hmem w₂).mpr (Or.inr (Or.inl rfl))
    have hle1 : w₂.val ≤ u₂.val := by
      rcases h1 with h | h | h | h <;> have := congrArg Fin.val h <;> omega
    have hle2 : u₂.val ≤ w₂.val := by
      rcases h2 with h | h | h | h <;> have := congrArg Fin.val h <;> omega
    exact Fin.ext (le_antisymm hle2 hle1)
  subst hu2
  have hu3 : u₃ = w₃ := by
    have h1 := (hmem u₃).mp (Or.inr (Or.inr (Or.inr rfl)))
    rcases h1 with h | h | h | rfl
    · exact absurd (congrArg Fin.val h) (by omega)
    · exact absurd (congrArg Fin.val h) (by omega)
    · exact absurd (congrArg Fin.val h) (by omega)
    · rfl
  exact ⟨rfl, rfl, rfl, hu3⟩

private lemma sum_choose_two_eq {n : ℕ} {p : Fin n → Plane}
    (hp : ConvexIndependent ℝ p)
    (hcyc : ∀ i j k : Fin n, i < j → j < k → 0 < orient (p i) (p j) (p k))
    (X : Finset Plane) (hX_coe : (X : Set Plane) = crossingPoints p)
    (D : Plane → Finset (Finset (Fin n)))
    (hD_pair : ∀ x e, e ∈ D x ↔ ∃ a b : Fin n, a < b ∧ e = {a, b} ∧ x ∈ openSegment ℝ (p a) (p b))
    (hpencil : ∀ x ∈ X, 2 ≤ (D x).card ∧ ∀ a ∈ D x, ∀ b ∈ D x, a ≠ b → Disjoint a b) :
    (∑ x ∈ X, (D x).card.choose 2) = n.choose 4 := by
  let T : Finset (Σ _ : Plane, Finset (Finset (Fin n))) :=
    X.sigma fun x => (D x).powersetCard 2
  have hT_card : T.card = ∑ x ∈ X, (D x).card.choose 2 := by
    simp [T, Finset.card_sigma, Finset.card_powersetCard]
  have h4_card : ((Finset.univ : Finset (Fin n)).powersetCard 4).card = n.choose 4 := by
    simp [Finset.card_powersetCard]
  rw [← hT_card, ← h4_card]
  refine Finset.card_bij (fun xp _ => xp.2.biUnion id) ?_ ?_ ?_
  · rintro ⟨x, P⟩ hxp
    obtain ⟨hx, hP⟩ := Finset.mem_sigma.mp hxp
    obtain ⟨hPsub, hPcard⟩ := Finset.mem_powersetCard.mp hP
    obtain ⟨e₁, e₂, hne12, rfl⟩ := Finset.card_eq_two.mp hPcard
    have he₁ : e₁ ∈ D x := hPsub (by simp)
    have he₂ : e₂ ∈ D x := hPsub (by simp)
    have hdisj : Disjoint e₁ e₂ := (hpencil x hx).2 e₁ he₁ e₂ he₂ hne12
    have hc1 : e₁.card = 2 := by
      obtain ⟨a, b, hab, rfl, _⟩ := (hD_pair x e₁).mp he₁
      exact Finset.card_pair hab.ne
    have hc2 : e₂.card = 2 := by
      obtain ⟨a, b, hab, rfl, _⟩ := (hD_pair x e₂).mp he₂
      exact Finset.card_pair hab.ne
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    change (({e₁, e₂} : Finset (Finset (Fin n))).biUnion id).card = 4
    rw [Finset.biUnion_insert, Finset.singleton_biUnion, id_eq, id_eq,
      Finset.card_union_of_disjoint hdisj, hc1, hc2]
  · rintro ⟨x₁, P₁⟩ h1 ⟨x₂, P₂⟩ h2 heq
    obtain ⟨hx₁, hP₁⟩ := Finset.mem_sigma.mp h1
    obtain ⟨hx₂, hP₂⟩ := Finset.mem_sigma.mp h2
    obtain ⟨hP₁sub, hP₁card⟩ := Finset.mem_powersetCard.mp hP₁
    obtain ⟨hP₂sub, hP₂card⟩ := Finset.mem_powersetCard.mp hP₂
    obtain ⟨e₁, e₂, hne12, rfl⟩ := Finset.card_eq_two.mp hP₁card
    obtain ⟨f₁, f₂, hnf12, rfl⟩ := Finset.card_eq_two.mp hP₂card
    have he₁D : e₁ ∈ D x₁ := hP₁sub (by simp)
    have he₂D : e₂ ∈ D x₁ := hP₁sub (by simp)
    have hf₁D : f₁ ∈ D x₂ := hP₂sub (by simp)
    have hf₂D : f₂ ∈ D x₂ := hP₂sub (by simp)
    obtain ⟨a, b, hab, rfl, hxa⟩ := (hD_pair x₁ e₁).mp he₁D
    obtain ⟨c, d, hcd, rfl, hxc⟩ := (hD_pair x₁ e₂).mp he₂D
    obtain ⟨a', b', hab', rfl, hya⟩ := (hD_pair x₂ f₁).mp hf₁D
    obtain ⟨c', d', hcd', rfl, hyc⟩ := (hD_pair x₂ f₂).mp hf₂D
    have hdisj1 : Disjoint ({a, b} : Finset (Fin n)) {c, d} := (hpencil x₁ hx₁).2 _ he₁D _ he₂D hne12
    have hdisj2 : Disjoint ({a', b'} : Finset (Fin n)) {c', d'} := (hpencil x₂ hx₂).2 _ hf₁D _ hf₂D hnf12
    have hne_ac : a ≠ c := fun h => Finset.disjoint_left.mp hdisj1 (Finset.mem_insert_self a {b}) (by simp [h])
    have hne_ad : a ≠ d := fun h => Finset.disjoint_left.mp hdisj1 (Finset.mem_insert_self a {b}) (by simp [h])
    have hne_bc : b ≠ c := fun h => Finset.disjoint_left.mp hdisj1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) (by simp [h])
    have hne_bd : b ≠ d := fun h => Finset.disjoint_left.mp hdisj1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) (by simp [h])
    have hne_ac' : a' ≠ c' := fun h => Finset.disjoint_left.mp hdisj2 (Finset.mem_insert_self a' {b'}) (by simp [h])
    have hne_ad' : a' ≠ d' := fun h => Finset.disjoint_left.mp hdisj2 (Finset.mem_insert_self a' {b'}) (by simp [h])
    have hne_bc' : b' ≠ c' := fun h => Finset.disjoint_left.mp hdisj2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b')) (by simp [h])
    have hne_bd' : b' ≠ d' := fun h => Finset.disjoint_left.mp hdisj2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b')) (by simp [h])
    have hint1 := (interleaving_iff_cross hp hcyc hab hcd hne_ac hne_ad hne_bc hne_bd).mp ⟨x₁, hxa, hxc⟩
    have hint2 := (interleaving_iff_cross hp hcyc hab' hcd' hne_ac' hne_ad' hne_bc' hne_bd').mp ⟨x₂, hya, hyc⟩
    have hunion_eq : ({a, b} : Finset (Fin n)) ∪ {c, d} = ({a', b'} : Finset (Fin n)) ∪ {c', d'} := by
      simpa [Finset.biUnion_insert, Finset.singleton_biUnion] using heq
    have hPeq : ({({a, b} : Finset (Fin n)), {c, d}} : Finset (Finset (Fin n))) =
        {{a', b'}, {c', d'}} := by
      rcases hint1 with ⟨h1a, h1b, h1c⟩ | ⟨h1a, h1b, h1c⟩ <;>
      rcases hint2 with ⟨h2a, h2b, h2c⟩ | ⟨h2a, h2b, h2c⟩
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := four_sorted_eq h1a h1b h1c h2a h2b h2c hunion_eq
        rfl
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := four_sorted_eq h1a h1b h1c h2a h2b h2c
          (by rw [hunion_eq, Finset.union_comm])
        exact Finset.pair_comm _ _
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := four_sorted_eq h1a h1b h1c h2a h2b h2c
          (by rw [← hunion_eq, Finset.union_comm])
        exact Finset.pair_comm _ _
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := four_sorted_eq h1a h1b h1c h2a h2b h2c
          (by rw [Finset.union_comm, hunion_eq, Finset.union_comm])
        rfl
    have hx12 : x₁ = x₂ := by
      have ha'mem : ({a, b} : Finset (Fin n)) ∈ ({({a', b'} : Finset (Fin n)), {c', d'}} : Finset _) :=
        hPeq ▸ Finset.mem_insert_self _ _
      have hc'mem : ({c, d} : Finset (Fin n)) ∈ ({({a', b'} : Finset (Fin n)), {c', d'}} : Finset _) :=
        hPeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hya' : x₂ ∈ openSegment ℝ (p a) (p b) := by
        obtain ⟨u, v, huv, heq, hu⟩ := (hD_pair x₂ _).mp (hP₂sub ha'mem)
        obtain ⟨rfl, rfl⟩ := pair_eq_of_lt hab huv heq
        exact hu
      have hyc' : x₂ ∈ openSegment ℝ (p c) (p d) := by
        obtain ⟨u, v, huv, heq, hu⟩ := (hD_pair x₂ _).mp (hP₂sub hc'mem)
        obtain ⟨rfl, rfl⟩ := pair_eq_of_lt hcd huv heq
        exact hu
      exact unique_intersection_of_convexIndependent hp hab.ne hne_ac hne_ad hne_bc hne_bd hcd.ne
        hxa hxc hya' hyc'
    exact Sigma.ext hx12 (heq_of_eq hPeq)
  · intro S hS
    have hScard : S.card = 4 := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨v₀, v₁, v₂, v₃, h01, h12, h23, rfl⟩ := card_four_sorted hScard
    have hcross := (interleaving_iff_cross hp hcyc (lt_trans h01 h12) (lt_trans h12 h23)
      h01.ne (lt_trans h01 (lt_trans h12 h23)).ne h12.ne.symm h23.ne).mpr (Or.inl ⟨h01, h12, h23⟩)
    obtain ⟨x, hx1, hx2⟩ := hcross
    have hx_mem : x ∈ X := by
      rw [← Finset.mem_coe, hX_coe]
      let a4 : Fin 4 → Fin n := fun k =>
        match k with
        | ⟨0, _⟩ => v₀
        | ⟨1, _⟩ => v₂
        | ⟨2, _⟩ => v₁
        | ⟨3, _⟩ => v₃
      have ha4_inj : Function.Injective a4 := by
        intro i j hij
        have h01' : v₀.val < v₁.val := h01
        have h12' : v₁.val < v₂.val := h12
        have h23' : v₂.val < v₃.val := h23
        fin_cases i <;> fin_cases j <;> dsimp only [a4] at hij
        all_goals first | rfl | exact absurd (congrArg Fin.val hij) (by omega)
      exact ⟨⟨a4, ha4_inj⟩, hx1, hx2⟩
    have he1D : ({v₀, v₂} : Finset (Fin n)) ∈ D x :=
      (hD_pair x _).mpr ⟨v₀, v₂, lt_trans h01 h12, rfl, hx1⟩
    have he2D : ({v₁, v₃} : Finset (Fin n)) ∈ D x :=
      (hD_pair x _).mpr ⟨v₁, v₃, lt_trans h12 h23, rfl, hx2⟩
    have hne12 : ({v₀, v₂} : Finset (Fin n)) ≠ {v₁, v₃} := by
      intro heq
      have h0 : v₀ ∈ ({v₁, v₃} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self v₀ {v₂}
      have h01' : v₀.val < v₁.val := h01
      have h12' : v₁.val < v₂.val := h12
      have h23' : v₂.val < v₃.val := h23
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with h | h <;> exact absurd (congrArg Fin.val h) (by omega)
    refine ⟨⟨x, {{v₀, v₂}, {v₁, v₃}}⟩, Finset.mem_sigma.mpr ⟨hx_mem,
      Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne12⟩⟩, ?_⟩
    · intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    · ext z; simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq]
      constructor
      · rintro ⟨e, rfl | rfl, hz⟩ <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hz <;> tauto
      · rintro (h | h | h | h)
        · exact ⟨{v₀, v₂}, Or.inl rfl, by simp [h]⟩
        · exact ⟨{v₁, v₃}, Or.inr rfl, by simp [h]⟩
        · exact ⟨{v₀, v₂}, Or.inl rfl, by simp [h]⟩
        · exact ⟨{v₁, v₃}, Or.inr rfl, by simp [h]⟩

end OMA.P_mo_212361_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_212361_R1_H2_R1.H1 :=
  open Finset OMA.S_mo_212361 OMA.P_mo_212361_R1_H2_R1_H1 in by
  classical
  intro n hn
  have hnpos : 0 < n := by omega
  -- Step 1: Pick a minimizing convex n-gon and re-index it in cyclic order
  have hne_set : ({m : ℕ | ∃ p : Fin n → Plane,
      ConvexIndependent ℝ p ∧ (crossingPoints p).ncard = m}).Nonempty := by
    exact ⟨_, _, parabola_convexIndependent n, rfl⟩
  obtain ⟨p₀, hp₀, hmin⟩ := Nat.sInf_mem hne_set
  obtain ⟨σ, hcyc⟩ := exists_cyclic_reindexing hn hp₀
  let p : Fin n → Plane := p₀ ∘ σ
  have hp : ConvexIndependent ℝ p := by
    intro s i hi
    have hmem : p₀ (σ i) ∈ convexHull ℝ (p₀ '' (σ '' s)) := by
      rwa [← Set.image_comp]
    obtain ⟨j, hj, heq⟩ := hp₀ (σ '' s) (σ i) hmem
    exact (σ.injective heq) ▸ hj
  have hcross_eq : crossingPoints p = crossingPoints p₀ := by
    ext x; constructor
    · rintro ⟨a, h1, h2⟩
      exact ⟨a.trans σ.toEmbedding, h1, h2⟩
    · rintro ⟨a, h1, h2⟩
      refine ⟨a.trans σ.symm.toEmbedding, ?_, ?_⟩
      · simpa [p] using h1
      · simpa [p] using h2
  have hfin : (crossingPoints p).Finite := crossingPoints_finite hp
  let X : Finset Plane := hfin.toFinset
  have hX_coe : (X : Set Plane) = crossingPoints p := hfin.coe_toFinset
  have hX_card : X.card = fewestCrossings n := by
    rw [← Set.ncard_coe_finset X, hX_coe, hcross_eq, hmin]
    rfl
  let D (x : Plane) : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
      (fun e => ∃ a ∈ e, ∃ b ∈ e, a ≠ b ∧ x ∈ openSegment ℝ (p a) (p b))
  have hD_pair : ∀ x e, e ∈ D x ↔ ∃ a b : Fin n, a < b ∧ e = {a, b} ∧ x ∈ openSegment ℝ (p a) (p b) := by
    intro x e
    constructor
    · intro he
      obtain ⟨hpow, a, ha, b, hb, hab, hx⟩ := Finset.mem_filter.mp he
      have hcard : e.card = 2 := (Finset.mem_powersetCard.mp hpow).2
      have he_eq : e = {a, b} := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          have hsub : ({a, b} : Finset (Fin n)) ⊆ e := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact ha
            · exact (Finset.mem_singleton.mp hw) ▸ hb
          have hcard2 : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
          have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
          rwa [heq]
        · rw [Finset.card_pair hab]; omega
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact ⟨a, b, hlt, he_eq, hx⟩
      · exact ⟨b, a, hlt, he_eq.trans (Finset.pair_comm a b), openSegment_symm ℝ (p a) (p b) ▸ hx⟩
    · rintro ⟨a, b, hab, rfl, hx⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair hab.ne⟩,
        a, Finset.mem_insert_self a {b}, b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b),
        hab.ne, hx⟩
  -- Step 2: Pencil properties (card >= 2 and pairwise disjoint)
  have hpencil : ∀ x ∈ X, 2 ≤ (D x).card ∧ ∀ a ∈ D x, ∀ b ∈ D x, a ≠ b → Disjoint a b := by
    intro x hx
    have hxc : x ∈ crossingPoints p := hX_coe ▸ hx
    obtain ⟨a, h1, h2⟩ := hxc
    have he1 : ({a 0, a 1} : Finset (Fin n)) ∈ D x := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair (a.injective.ne (by decide))⟩,
        a 0, by simp, a 1, by simp, a.injective.ne (by decide), h1⟩
    have he2 : ({a 2, a 3} : Finset (Fin n)) ∈ D x := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair (a.injective.ne (by decide))⟩,
        a 2, by simp, a 3, by simp, a.injective.ne (by decide), h2⟩
    have hne : ({a 0, a 1} : Finset (Fin n)) ≠ {a 2, a 3} := by
      intro heq
      have h0 : a 0 ∈ ({a 2, a 3} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self (a 0) {a 1}
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with h | h
      · exact absurd (a.injective h) (by decide)
      · exact absurd (a.injective h) (by decide)
    constructor
    · have hsub : ({({a 0, a 1} : Finset (Fin n)), {a 2, a 3}} : Finset (Finset (Fin n))) ⊆ D x := by
        intro e he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> assumption
      calc 2 = ({({a 0, a 1} : Finset (Fin n)), {a 2, a 3}} : Finset _).card :=
            (Finset.card_pair hne).symm
        _ ≤ (D x).card := Finset.card_le_card hsub
    · intro e₁ he₁ e₂ he₂ hne12
      obtain ⟨u, v, huv, rfl, hxu⟩ := (hD_pair x e₁).mp he₁
      obtain ⟨w, z, hwz, rfl, hxw⟩ := (hD_pair x e₂).mp he₂
      exact disjoint_of_common_openSegment hp huv.ne hwz.ne hne12 hxu hxw
  -- Step 3: Sum of choose 2 equals n.choose 4
  have hsum_choose : (∑ x ∈ X, (D x).card.choose 2) = n.choose 4 :=
    sum_choose_two_eq hp hcyc X hX_coe D hD_pair hpencil
  -- Step 4: Construct consecutive-chord records L x for each x ∈ X
  -- Helper: given a crossing point x ∈ X, extract its sorted chord endpoints a_0 < ... < a_{r-1} < b_0 < ... < b_{r-1}
  let getRecs (x : Plane) : Finset ((Fin n × Fin n × Bool) × (ℕ × ℕ)) :=
    if hx : x ∈ X then
      let A : Finset (Fin n) := (D x).image fun e =>
        if hne : e.Nonempty then e.min' hne else ⟨0, hnpos⟩
      let r : ℕ := A.card
      if hr : 2 ≤ r then
        let a : Fin r ↪o Fin n := A.orderEmbOfFin rfl
        let b : Fin r → Fin n := fun m =>
          if hex : ∃ e ∈ D x, a m ∈ e then
            let e := Classical.choose hex
            if hne : e.Nonempty then e.max' hne else ⟨0, hnpos⟩
          else ⟨0, hnpos⟩
        Finset.univ.image fun m : Fin r =>
          let g₁ : ℕ :=
            if hm : m.val + 1 < r then (a ⟨m.val + 1, hm⟩).val - (a m).val
            else (b ⟨0, by omega⟩).val - (a m).val
          let g₂ : ℕ :=
            if hm : m.val + 1 < r then (b ⟨m.val + 1, hm⟩).val - (b m).val
            else n + (a ⟨0, by omega⟩).val - (b m).val
          ((a m, b m, decide (g₂ ≤ g₁)), (max g₁ g₂, min g₁ g₂ - 1))
      else ∅
    else ∅
  -- Prove all properties of getRecs x for x ∈ X
  have hrecs_props : ∀ x ∈ X,
      (getRecs x).card = (D x).card ∧ (∑ e ∈ getRecs x, e.2.1) ≤ n ∧
      (∀ e ∈ getRecs x, 1 ≤ e.2.1 ∧ e.2.1 ≤ n ∧ e.2.2 < e.2.1) ∧
      (∀ e ∈ getRecs x,
        let u := e.1.1
        let w := e.1.2.1
        let fl := e.1.2.2
        let s := e.2.1
        let t := e.2.2
        let g₁ := if fl then s else t + 1
        let g₂ := if fl then t + 1 else s
        let u' : Fin n := ⟨(u.val + g₁) % n, Nat.mod_lt _ hnpos⟩
        let w' : Fin n := ⟨(w.val + g₂) % n, Nat.mod_lt _ hnpos⟩
        ({u, w} : Finset (Fin n)) ∈ D x ∧ ({u', w'} : Finset (Fin n)) ∈ D x ∧
          ({u, w} : Finset (Fin n)) ≠ {u', w'}) := by
    intro x hx
    let A : Finset (Fin n) := (D x).image fun e =>
      if hne : e.Nonempty then e.min' hne else ⟨0, hnpos⟩
    have hmin_eq : ∀ e ∈ D x, ∀ u v : Fin n, u < v → e = {u, v} →
        (if hne : e.Nonempty then e.min' hne else ⟨0, hnpos⟩) = u ∧
        (if hne : e.Nonempty then e.max' hne else ⟨0, hnpos⟩) = v := by
      intro e _ u v huv rfl
      have hne : ({u, v} : Finset (Fin n)).Nonempty := ⟨u, by simp⟩
      simp only [dif_pos hne]
      constructor
      · apply le_antisymm
        · exact Finset.min'_le _ u (by simp)
        · exact Finset.le_min' _ _ _ fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> omega
      · apply le_antisymm
        · exact Finset.max'_le _ _ _ fun z hz => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> omega
        · exact Finset.le_max' _ v (by simp)
    have hA_card : A.card = (D x).card := by
      apply Finset.card_image_of_injOn
      intro e₁ he₁ e₂ he₂ heq
      dsimp only at heq
      obtain ⟨u₁, v₁, huv₁, rfl, _⟩ := (hD_pair x e₁).mp he₁
      obtain ⟨u₂, v₂, huv₂, rfl, _⟩ := (hD_pair x e₂).mp he₂
      rw [(hmin_eq _ he₁ u₁ v₁ huv₁ rfl).1, (hmin_eq _ he₂ u₂ v₂ huv₂ rfl).1] at heq
      subst heq
      by_contra hne
      have hdisj := (hpencil x hx).2 _ he₁ _ he₂ hne
      exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_self u₁ {v₁}) (by simp)
    have hr2 : 2 ≤ A.card := hA_card.symm ▸ (hpencil x hx).1
    let r : ℕ := A.card
    let a : Fin r ↪o Fin n := A.orderEmbOfFin rfl
    let b : Fin r → Fin n := fun m =>
      if hex : ∃ e ∈ D x, a m ∈ e then
        let e := Classical.choose hex
        if hne : e.Nonempty then e.max' hne else ⟨0, hnpos⟩
      else ⟨0, hnpos⟩
    have hab_mem : ∀ m : Fin r, a m < b m ∧ ({a m, b m} : Finset (Fin n)) ∈ D x := by
      intro m
      have ham : a m ∈ A := Finset.orderEmbOfFin_mem A rfl m
      obtain ⟨e, heD, hemin⟩ := Finset.mem_image.mp ham
      obtain ⟨u, v, huv, rfl, hxu⟩ := (hD_pair x e).mp heD
      rw [(hmin_eq _ heD u v huv rfl).1] at hemin
      have hex : ∃ e' ∈ D x, a m ∈ e' := ⟨{u, v}, heD, hemin ▸ Finset.mem_insert_self u {v}⟩
      have hb_eq : b m = v := by
        dsimp only [b]
        rw [dif_pos hex]
        set e' := Classical.choose hex
        have he'D : e' ∈ D x := (Classical.choose_spec hex).1
        have he'm : a m ∈ e' := (Classical.choose_spec hex).2
        have he'_eq : e' = {u, v} := by
          by_contra hne
          have hdisj := (hpencil x hx).2 _ he'D _ heD hne
          exact Finset.disjoint_left.mp hdisj he'm (hemin ▸ Finset.mem_insert_self u {v})
        rw [he'_eq]
        exact (hmin_eq _ heD u v huv rfl).2
      rw [← hemin, hb_eq]
      exact ⟨huv, heD⟩
    -- Interleaving forces a_0 < ... < a_{r-1} < b_0 < ... < b_{r-1}
    have horder : ∀ i j : Fin r, i < j → a i < a j ∧ a j < b i ∧ b i < b j := by
      intro i j hij
      have haij : a i < a j := a.strictMono hij
      obtain ⟨haib, heiD⟩ := hab_mem i
      obtain ⟨hajb, hejD⟩ := hab_mem j
      have hne_ij : ({a i, b i} : Finset (Fin n)) ≠ {a j, b j} := by
        intro heq
        have h1 : a i ∈ ({a j, b j} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with h | h <;> omega
      have hdisj := (hpencil x hx).2 _ heiD _ hejD hne_ij
      obtain ⟨u₁, v₁, huv₁, heq₁, hxu₁⟩ := (hD_pair x _).mp heiD
      obtain ⟨u₂, v₂, huv₂, heq₂, hxu₂⟩ := (hD_pair x _).mp hejD
      have hpair_eq : ∀ u v s t : Fin n, u < v → s < t → ({u, v} : Finset (Fin n)) = {s, t} →
          u = s ∧ v = t := by
        intro u v s t huv hst heq
        have hu : u ∈ ({s, t} : Finset (Fin n)) := heq ▸ by simp
        have hv : v ∈ ({s, t} : Finset (Fin n)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega
      obtain ⟨rfl, rfl⟩ := hpair_eq _ _ _ _ haib huv₁ heq₁
      obtain ⟨rfl, rfl⟩ := hpair_eq _ _ _ _ hajb huv₂ heq₂
      have hint := (interleaving_iff_cross hp hcyc haib hajb
        (fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_self (a i) {b i}) (by simp [h]))
        (fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_self (a i) {b i}) (by simp [h]))
        (fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self (b i))) (by simp [h]))
        (fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self (b i))) (by simp [h]))).mp ⟨x, hxu₁, hxu₂⟩
      rcases hint with ⟨_, h1, h2⟩ | ⟨h1, _, _⟩
      · exact ⟨haij, h1, h2⟩
      · exact absurd (lt_trans haij h1) (lt_irrefl _)
    -- Combine a and b into v : Fin (2 * r) → ℕ
    let v : Fin (2 * r) → ℕ := fun idx =>
      if h : idx.val < r then (a ⟨idx.val, h⟩).val else (b ⟨idx.val - r, by omega⟩).val
    have hv_mono : ∀ i j : Fin (2 * r), i < j → v i < v j := by
      intro i j hij
      by_cases hi : i.val < r <;> by_cases hj : j.val < r
      · simp only [v, dif_pos hi, dif_pos hj]
        exact a.strictMono (Fin.mk_lt_mk.mpr hij)
      · simp only [v, dif_pos hi, dif_neg hj]
        let i' : Fin r := ⟨i.val, hi⟩
        let j' : Fin r := ⟨j.val - r, by omega⟩
        change (a i').val < (b j').val
        have h2 : a ⟨r - 1, by omega⟩ < b ⟨0, by omega⟩ :=
          (horder ⟨0, by omega⟩ ⟨r - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))).2.1
        have h3 : b ⟨0, by omega⟩ ≤ b j' := by
          by_cases hj0 : j'.val = 0
          · have : j' = ⟨0, by omega⟩ := Fin.ext hj0; rw [this]
          · exact (horder ⟨0, by omega⟩ j' (show (0 : ℕ) < j'.val by omega)).2.2.le
        have h1 : a i' ≤ a ⟨r - 1, by omega⟩ := by
          by_cases hil : i'.val = r - 1
          · have : i' = ⟨r - 1, by omega⟩ := Fin.ext hil; rw [this]
          · exact (horder i' ⟨r - 1, by omega⟩ (show i'.val < r - 1 by omega)).1.le
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
      · omega
      · simp only [v, dif_neg hi, dif_neg hj]
        exact (horder ⟨i.val - r, by omega⟩ ⟨j.val - r, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))).2.2
    have hv_lt : ∀ i : Fin (2 * r), v i < n := by
      intro i
      by_cases hi : i.val < r
      · simp only [v, dif_pos hi]; exact (a ⟨i.val, hi⟩).isLt
      · simp only [v, dif_neg hi]; exact (b ⟨i.val - r, by omega⟩).isLt
    let g₁ (m : Fin r) : ℕ :=
      if hm : m.val + 1 < r then (a ⟨m.val + 1, hm⟩).val - (a m).val
      else (b ⟨0, by omega⟩).val - (a m).val
    let g₂ (m : Fin r) : ℕ :=
      if hm : m.val + 1 < r then (b ⟨m.val + 1, hm⟩).val - (b m).val
      else n + (a ⟨0, by omega⟩).val - (b m).val
    have hg₁_eq : ∀ m : Fin r, g₁ m = v ⟨m.val + 1, by omega⟩ - v ⟨m.val, by omega⟩ := by
      intro m
      by_cases hm : m.val + 1 < r
      · simp only [g₁, v, dif_pos hm, dif_pos m.isLt]
      · have hml : m.val = r - 1 := by omega
        simp only [g₁, v, dif_neg hm, dif_pos m.isLt]
        congr 1
        exact congrArg (fun k => (b k).val) (Fin.ext (by dsimp only; omega))
    have hg₂_eq : ∀ m : Fin r, g₂ m =
        if h : m.val + 1 < r then v ⟨r + m.val + 1, by omega⟩ - v ⟨r + m.val, by omega⟩
        else n + v ⟨0, by omega⟩ - v ⟨2 * r - 1, by omega⟩ := by
      intro m
      by_cases hm : m.val + 1 < r
      · simp only [g₂, dif_pos hm, v, dif_neg (by omega : ¬ r + m.val + 1 < r),
          dif_neg (by omega : ¬ r + m.val < r)]
        congr 1
        · exact congrArg (fun k => (b k).val) (Fin.ext (by dsimp only; omega))
        · exact congrArg (fun k => (b k).val) (Fin.ext (by dsimp only; omega))
      · have hml : m.val = r - 1 := by omega
        simp only [g₂, dif_neg hm, v, dif_pos (by omega : 0 < r),
          dif_neg (by omega : ¬ 2 * r - 1 < r)]
        congr 1
        exact congrArg (fun k => (b k).val) (Fin.ext (by dsimp only; omega))
    have hg_sum : ∑ m : Fin r, (g₁ m + g₂ m) = n := by
      have htel := cyclic_gaps_sum n r hr2 v hv_mono hv_lt
      convert htel using 2 with m
      rw [hg₁_eq m, hg₂_eq m]
    have hg_pos : ∀ m : Fin r, 1 ≤ g₁ m ∧ 1 ≤ g₂ m := by
      intro m
      rw [hg₁_eq m, hg₂_eq m]
      constructor
      · have := hv_mono ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        omega
      · by_cases hm : m.val + 1 < r
        · rw [dif_pos hm]
          have := hv_mono ⟨r + m.val, by omega⟩ ⟨r + m.val + 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
          omega
        · rw [dif_neg hm]
          have := hv_lt ⟨2 * r - 1, by omega⟩
          omega
    have hg_le : ∀ m : Fin r, g₁ m + g₂ m ≤ n := by
      intro m
      rw [← hg_sum]
      exact Finset.single_le_sum (f := fun j : Fin r => g₁ j + g₂ j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ m)
    let recFn (m : Fin r) : (Fin n × Fin n × Bool) × (ℕ × ℕ) :=
      ((a m, b m, decide (g₂ m ≤ g₁ m)), (max (g₁ m) (g₂ m), min (g₁ m) (g₂ m) - 1))
    have hrec_eq : getRecs x = Finset.univ.image recFn := by
      simp only [getRecs, dif_pos hx, dif_pos hr2, recFn, g₁, g₂, a, b, r, A]
    have hrec_inj : Function.Injective recFn := by
      intro m₁ m₂ h
      have ha_eq : a m₁ = a m₂ := congrArg (fun z => z.1.1) h
      exact a.injective ha_eq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hrec_eq, Finset.card_image_of_injective _ hrec_inj, Finset.card_univ, Fintype.card_fin]
      exact hA_card
    · rw [hrec_eq, Finset.sum_image (fun m₁ _ m₂ _ h => hrec_inj h)]
      calc ∑ m : Fin r, max (g₁ m) (g₂ m)
          ≤ ∑ m : Fin r, (g₁ m + g₂ m) :=
            Finset.sum_le_sum fun m _ => by omega
        _ = n := hg_sum
    · intro e he
      rw [hrec_eq] at he
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp he
      have hpos := hg_pos m
      have hle := hg_le m
      dsimp only [recFn]
      omega
    · intro e he
      rw [hrec_eq] at he
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp he
      dsimp only [recFn]
      have hpos := hg_pos m
      have hrec_g : (if decide (g₂ m ≤ g₁ m) then max (g₁ m) (g₂ m) else min (g₁ m) (g₂ m) - 1 + 1) = g₁ m ∧
          (if decide (g₂ m ≤ g₁ m) then min (g₁ m) (g₂ m) - 1 + 1 else max (g₁ m) (g₂ m)) = g₂ m := by
        split_ifs with h
        · rw [decide_eq_true_eq] at h
          omega
        · rw [decide_eq_true_eq] at h
          omega
      rw [hrec_g.1, hrec_g.2]
      refine ⟨(hab_mem m).2, ?_, ?_⟩
      · by_cases hm : m.val + 1 < r
        · have hu' : (⟨((a m).val + g₁ m) % n, Nat.mod_lt _ hnpos⟩ : Fin n) = a ⟨m.val + 1, hm⟩ := by
            ext; dsimp only [g₁]; rw [dif_pos hm]
            have hlt : (a m).val < (a ⟨m.val + 1, hm⟩).val :=
              a.strictMono (Fin.mk_lt_mk.mpr (by omega))
            rw [Nat.add_sub_of_le hlt.le, Nat.mod_eq_of_lt (a ⟨m.val + 1, hm⟩).isLt]
          have hw' : (⟨((b m).val + g₂ m) % n, Nat.mod_lt _ hnpos⟩ : Fin n) = b ⟨m.val + 1, hm⟩ := by
            ext; dsimp only [g₂]; rw [dif_pos hm]
            have hlt : (b m).val < (b ⟨m.val + 1, hm⟩).val :=
              (horder m ⟨m.val + 1, hm⟩ (Fin.mk_lt_mk.mpr (by omega))).2.2
            rw [Nat.add_sub_of_le hlt.le, Nat.mod_eq_of_lt (b ⟨m.val + 1, hm⟩).isLt]
          rw [hu', hw']
          exact (hab_mem ⟨m.val + 1, hm⟩).2
        · have hml : m.val = r - 1 := by omega
          have hu' : (⟨((a m).val + g₁ m) % n, Nat.mod_lt _ hnpos⟩ : Fin n) = b ⟨0, by omega⟩ := by
            ext; dsimp only [g₁]; rw [dif_neg hm]
            have hlt : (a m).val < (b ⟨0, by omega⟩).val := by
              have h0m : (⟨0, by omega⟩ : Fin r) < m := Fin.mk_lt_mk.mpr (by omega)
              exact (horder ⟨0, by omega⟩ m h0m).2.1
            rw [Nat.add_sub_of_le hlt.le, Nat.mod_eq_of_lt (b ⟨0, by omega⟩).isLt]
          have hw' : (⟨((b m).val + g₂ m) % n, Nat.mod_lt _ hnpos⟩ : Fin n) = a ⟨0, by omega⟩ := by
            ext; dsimp only [g₂]; rw [dif_neg hm]
            have hlt : (b m).val < n := (b m).isLt
            have hadd : (b m).val + (n + (a ⟨0, by omega⟩).val - (b m).val) = (a ⟨0, by omega⟩).val + n := by
              omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (a ⟨0, by omega⟩).isLt]
          rw [hu', hw', Finset.pair_comm]
          exact (hab_mem ⟨0, by omega⟩).2
      · by_cases hm : m.val + 1 < r
        · have hu' : (⟨((a m).val + g₁ m) % n, Nat.mod_lt _ hnpos⟩ : Fin n) = a ⟨m.val + 1, hm⟩ := by
            ext; dsimp only [g₁]; rw [dif_pos hm]
            have hlt : (a m).val < (a ⟨m.val + 1, hm⟩).val :=
              a.strictMono (Fin.mk_lt_mk.mpr (by omega))
            rw [Nat.add_sub_of_le hlt.le, Nat.mod_eq_of_lt (a ⟨m.val + 1, hm⟩).isLt]
          have hw' : (⟨((b m).val + g₂ m) % n, Nat.mod_lt _ hnpos⟩ : Fin n) = b ⟨m.val + 1, hm⟩ := by
            ext; dsimp only [g₂]; rw [dif_pos hm]
            have hlt : (b m).val < (b ⟨m.val + 1, hm⟩).val :=
              (horder m ⟨m.val + 1, hm⟩ (Fin.mk_lt_mk.mpr (by omega))).2.2
            rw [Nat.add_sub_of_le hlt.le, Nat.mod_eq_of_lt (b ⟨m.val + 1, hm⟩).isLt]
          rw [hu', hw']
          intro heq
          have h1 : a m ∈ ({a ⟨m.val + 1, hm⟩, b ⟨m.val + 1, hm⟩} : Finset (Fin n)) :=
            heq ▸ Finset.mem_insert_self _ _
          have hlt1 : a m < a ⟨m.val + 1, hm⟩ := a.strictMono (Fin.mk_lt_mk.mpr (by omega))
          have hlt2 : a ⟨m.val + 1, hm⟩ < b ⟨m.val + 1, hm⟩ := (hab_mem ⟨m.val + 1, hm⟩).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with h | h <;> omega
        · have hu' : (⟨((a m).val + g₁ m) % n, Nat.mod_lt _ hnpos⟩ : Fin n) = b ⟨0, by omega⟩ := by
            ext; dsimp only [g₁]; rw [dif_neg hm]
            have hlt : (a m).val < (b ⟨0, by omega⟩).val :=
              (horder ⟨0, by omega⟩ m (Fin.mk_lt_mk.mpr (by omega))).2.1
            rw [Nat.add_sub_of_le hlt.le, Nat.mod_eq_of_lt (b ⟨0, by omega⟩).isLt]
          have hw' : (⟨((b m).val + g₂ m) % n, Nat.mod_lt _ hnpos⟩ : Fin n) = a ⟨0, by omega⟩ := by
            ext; dsimp only [g₂]; rw [dif_neg hm]
            have hlt : (b m).val < n := (b m).isLt
            have hadd : (b m).val + (n + (a ⟨0, by omega⟩).val - (b m).val) = (a ⟨0, by omega⟩).val + n := by
              omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (a ⟨0, by omega⟩).isLt]
          rw [hu', hw']
          intro heq
          have h1 : a ⟨0, by omega⟩ ∈ ({a m, b m} : Finset (Fin n)) :=
            heq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hlt1 : a ⟨0, by omega⟩ < a m := a.strictMono (Fin.mk_lt_mk.mpr (by omega))
          have hlt2 : a m < b m := (hab_mem m).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with h | h <;> omega
  -- Step 5: Assemble the existential witness
  refine ⟨p, hp, X, getRecs, hX_coe, hX_card, hsum_choose, hpencil, ?_, ?_⟩
  · intro x hx
    obtain ⟨h1, h2, h3, _⟩ := hrecs_props x hx
    exact ⟨h1, h2, h3⟩
  · intro x hx y hy hxy
    rw [Finset.disjoint_left]
    intro e hex hey
    obtain ⟨hx1, hx2, hne⟩ := (hrecs_props x hx).2.2.2 e hex
    obtain ⟨hy1, hy2, _⟩ := (hrecs_props y hy).2.2.2 e hey
    have hdisj := (hpencil x hx).2 _ hx1 _ hx2 hne
    obtain ⟨u₁, v₁, huv₁, heq₁, hxu₁⟩ := (hD_pair x _).mp hx1
    obtain ⟨u₂, v₂, huv₂, heq₂, hxu₂⟩ := (hD_pair x _).mp hx2
    obtain ⟨u₁', v₁', huv₁', heq₁', hyu₁⟩ := (hD_pair y _).mp hy1
    obtain ⟨u₂', v₂', huv₂', heq₂', hyu₂⟩ := (hD_pair y _).mp hy2
    have hpair_eq : ∀ u v s t : Fin n, u < v → s < t → ({u, v} : Finset (Fin n)) = {s, t} →
        u = s ∧ v = t := by
      intro u v s t huv hst heq
      have hu : u ∈ ({s, t} : Finset (Fin n)) := heq ▸ by simp
      have hv : v ∈ ({s, t} : Finset (Fin n)) := heq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> omega
    obtain ⟨rfl, rfl⟩ := hpair_eq _ _ _ _ huv₁ huv₁' (heq₁.symm.trans heq₁')
    obtain ⟨rfl, rfl⟩ := hpair_eq _ _ _ _ huv₂ huv₂' (heq₂.symm.trans heq₂')
    rw [heq₁, heq₂] at hdisj
    exact hxy (unique_intersection_of_convexIndependent hp huv₁.ne
      (fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_self u₁ {v₁}) (by simp [h]))
      (fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_self u₁ {v₁}) (by simp [h]))
      (fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)) (by simp [h]))
      (fun h => Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)) (by simp [h]))
      huv₂.ne hxu₁ hxu₂ hyu₁ hyu₂)
