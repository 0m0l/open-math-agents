import OMAReductions.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1
import Mathlib

/-!
# Hadwiger's 1956 3D Orthoscheme Dissection Theorem

We prove `OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1.H2`:
every affinely independent `3`-simplex (tetrahedron) in `ℝ³` can be dissected into finitely many
orthoschemes (in fact at most `36` orthoschemes) with pairwise disjoint interiors.

Architecture:
1. Generic finite-dissection gluing (`dissection_of_pieces`) and hyperplane-separated edge splitting
   of tetrahedra (`edge_split_tetrahedron`).
2. Right sub-pyramid dissection (`dissect_right_subpyramid`): any tetrahedron `conv{I, p, a, b}`
   with `I - p ≠ 0`, `I - p ⊥ a - p`, `I - p ⊥ b - p`, and `{p, a, b}` affinely independent
   dissects into `1`, `2`, or `3` orthoschemes:
   - If the projection `q` of `p` onto line `ab` lands at `a` or `b`, it is `1` orthoscheme.
   - If `q` lies strictly inside segment `(a, b)`, splitting `[a, b]` at `q` yields `2` orthoschemes.
   - If `q` falls outside `[a, b]` (WLOG obtuse angle at `a`), splitting `[p, b]` at the altitude
     foot `h` of `a` yields the orthoscheme `(I, p, h, a)` plus `conv{I, h, b, a}`, separated by the
     plane through `{I, a, h}` with explicit normal `s ‖b - p‖² (I - p) + ‖I - p‖² (b - p)`.
     Splitting `[I, b]` at the altitude foot `m` of `h` splits `conv{I, h, b, a}` into the `2`
     orthoschemes `(a, h, m, I)` and `(a, h, m, b)`.
3. Incenter decomposition (`tetrahedron_orthoscheme_dissection`): compute the `4` outward unit
   normals `n̂_i` via 3D cross products and `Matrix.det_fin_three`, obtain explicit affine
   barycentric coordinates `α_i(x)`, form the incenter `I` and face feet `p_i = I + r_I n̂_i`
   (each strictly inside face `F_i`), cone `T` from `I` into `4` pyramids `P_i`, cone each `P_i`
   from `p_i` into `3` right sub-pyramids `Q_{i, m}`, and dissect each `Q_{i, m}`.
-/

namespace OMA.P_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1_H2

open scoped BigOperators
open OMA.S_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma convexHull_range_subset_sum {n : ℕ} (v : Fin n → E3) :
    convexHull ℝ (Set.range v) ⊆
      {x : E3 | ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • v i = x} := by
  refine convexHull_min ?_ ?_
  · rintro _ ⟨k, rfl⟩
    refine ⟨fun i => if i = k then 1 else 0, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = k <;> simp [h]
    · simp
    · simp
  · rintro x ⟨wx, hwx0, hwx1, rfl⟩ y ⟨wy, hwy0, hwy1, rfl⟩ a b ha hb hab
    refine ⟨fun i => a * wx i + b * wy i, ?_, ?_, ?_⟩
    · intro i
      nlinarith [hwx0 i, hwy0 i]
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hwx1, hwy1]
      linarith
    · simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

private lemma sum_mem_convexHull_range {n : ℕ} (v : Fin n → E3) {w : Fin n → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) :
    ∑ i, w i • v i ∈ convexHull ℝ (Set.range v) :=
  (convex_convexHull ℝ (Set.range v)).sum_mem (fun i _ => hw0 i) hw1
    (fun i _ => subset_convexHull ℝ (Set.range v) ⟨i, rfl⟩)

private lemma range_vec4 (a b c d : E3) :
    Set.range (![a, b, c, d] : Fin 4 → E3) = ({a, b, c, d} : Set E3) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

private lemma sub_ne_zero_comm {x y : E3} (h : x - y ≠ 0) : y - x ≠ 0 := by
  rw [show y - x = -(x - y) by abel]
  exact neg_ne_zero.mpr h

private lemma set4_swap12 (a b c d : E3) : ({a, b, c, d} : Set E3) = {a, c, b, d} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma set4_swap23 (a b c d : E3) : ({a, b, c, d} : Set E3) = {a, b, d, c} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma set4_rot123 (a b c d : E3) : ({a, b, c, d} : Set E3) = {a, c, d, b} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma set4_perm_ahIb (a b c d : E3) : ({a, b, c, d} : Set E3) = {b, c, a, d} := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private lemma sum_fin4_succAbove {β : Type*} [AddCommMonoid β] (i₀ : Fin 4) (g : Fin 4 → β) :
    ∑ j : Fin 4, g j = g i₀ + g (i₀.succAbove 0) + g (i₀.succAbove 1) + g (i₀.succAbove 2) := by
  rw [Fin.sum_univ_succAbove g i₀, Fin.sum_univ_three]
  abel

private lemma sum_fin3_succAbove {β : Type*} [AddCommMonoid β] (m₀ : Fin 3) (g : Fin 3 → β) :
    ∑ r : Fin 3, g r = g m₀ + g (m₀.succAbove 0) + g (m₀.succAbove 1) := by
  rw [Fin.sum_univ_succAbove g m₀, Fin.sum_univ_two]
  abel

private lemma isOrthoscheme_tet {a b c d : E3}
    (h1 : b - a ≠ 0) (h2 : c - b ≠ 0) (h3 : d - c ≠ 0)
    (h12 : inner ℝ (b - a) (c - b) = 0)
    (h13 : inner ℝ (b - a) (d - c) = 0)
    (h23 : inner ℝ (c - b) (d - c) = 0) :
    IsOrthoscheme (convexHull ℝ ({a, b, c, d} : Set E3)) := by
  refine ⟨![a, b, c, d], ?_, ?_, by rw [range_vec4]⟩
  · intro i
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact h12
    · exact h13
    · rw [real_inner_comm]; exact h12
    · exact False.elim (hij rfl)
    · exact h23
    · rw [real_inner_comm]; exact h13
    · rw [real_inner_comm]; exact h23
    · exact False.elim (hij rfl)

private lemma dissection_of_pieces {ι : Type*} [Fintype ι] {S : Set E3}
    (U : ι → Set E3) (hU_union : (⋃ i, U i) = S)
    (hU_disj : ∀ i j, i ≠ j → Disjoint (interior (U i)) (interior (U j)))
    (hU_dissect : ∀ i, ∃ (k : ℕ) (T : Fin k → Set E3),
      (∀ a, IsOrthoscheme (T a)) ∧ (⋃ a, T a) = U i ∧
      ∀ a b, a ≠ b → Disjoint (interior (T a)) (interior (T b))) :
    ∃ (k : ℕ) (T : Fin k → Set E3),
      (∀ a, IsOrthoscheme (T a)) ∧ (⋃ a, T a) = S ∧
      ∀ a b, a ≠ b → Disjoint (interior (T a)) (interior (T b)) := by
  classical
  choose kf Tf hTf_orth hTf_union hTf_disj using hU_dissect
  let e := (Fintype.equivFin (Σ i : ι, Fin (kf i))).symm
  refine ⟨Fintype.card (Σ i : ι, Fin (kf i)), fun m => Tf (e m).1 (e m).2, ?_, ?_, ?_⟩
  · intro m
    exact hTf_orth (e m).1 (e m).2
  · rw [← hU_union]
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨(e m).1, ?_⟩
      rw [← hTf_union (e m).1]
      exact Set.mem_iUnion.mpr ⟨(e m).2, hm⟩
    · rintro ⟨i, hi⟩
      rw [← hTf_union i] at hi
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hi
      refine ⟨e.symm ⟨i, a⟩, ?_⟩
      have he : e (e.symm ⟨i, a⟩) = ⟨i, a⟩ := e.apply_symm_apply ⟨i, a⟩
      rw [he]
      exact ha
  · intro m₁ m₂ hne
    have he_ne : e m₁ ≠ e m₂ := fun h => hne (e.injective h)
    by_cases hi : (e m₁).1 = (e m₂).1
    · dsimp only
      rcases he1 : e m₁ with ⟨i₁, a₁⟩
      rcases he2 : e m₂ with ⟨i₂, a₂⟩
      rw [he1, he2] at hi he_ne
      dsimp only at hi ⊢
      subst hi
      have ha_ne : a₁ ≠ a₂ := fun h => he_ne (by subst h; rfl)
      exact hTf_disj i₁ a₁ a₂ ha_ne
    · have hsub1 : Tf (e m₁).1 (e m₁).2 ⊆ U (e m₁).1 := by
        rw [← hTf_union (e m₁).1]
        exact Set.subset_iUnion _ _
      have hsub2 : Tf (e m₂).1 (e m₂).2 ⊆ U (e m₂).1 := by
        rw [← hTf_union (e m₂).1]
        exact Set.subset_iUnion _ _
      exact (hU_disj (e m₁).1 (e m₂).1 hi).mono (interior_mono hsub1) (interior_mono hsub2)

private lemma edge_split_tetrahedron {x₀ x₁ x₂ x₃ w : E3} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1)
    (h0 : inner ℝ (x₀ - (x₂ + t • (x₃ - x₂))) w = 0)
    (h1 : inner ℝ (x₁ - (x₂ + t • (x₃ - x₂))) w = 0)
    (h2 : inner ℝ (x₂ - (x₂ + t • (x₃ - x₂))) w < 0)
    (h3 : 0 < inner ℝ (x₃ - (x₂ + t • (x₃ - x₂))) w) :
    let q := x₂ + t • (x₃ - x₂)
    convexHull ℝ ({x₀, x₁, x₂, q} : Set E3) ∪ convexHull ℝ ({x₀, x₁, q, x₃} : Set E3) =
      convexHull ℝ ({x₀, x₁, x₂, x₃} : Set E3) ∧
    Disjoint (interior (convexHull ℝ ({x₀, x₁, x₂, q} : Set E3)))
      (interior (convexHull ℝ ({x₀, x₁, q, x₃} : Set E3))) := by
  intro q
  have hq_eq : q = (1 - t) • x₂ + t • x₃ := by
    dsimp only [q]; module
  have hq_mem : q ∈ convexHull ℝ ({x₀, x₁, x₂, x₃} : Set E3) := by
    rw [← range_vec4]
    have hsum : q = ∑ i : Fin 4, (![0, 0, 1 - t, t] : Fin 4 → ℝ) i • (![x₀, x₁, x₂, x₃] : Fin 4 → E3) i := by
      rw [Fin.sum_univ_four]
      simp [hq_eq]
    rw [hsum]
    refine sum_mem_convexHull_range _ ?_ ?_
    · intro i; fin_cases i <;> simp <;> linarith
    · rw [Fin.sum_univ_four]; simp
  constructor
  · apply Set.Subset.antisymm
    · apply Set.union_subset
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro z (rfl | rfl | rfl | rfl)
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
        · exact hq_mem
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro z (rfl | rfl | rfl | rfl)
        · exact subset_convexHull ℝ _ (by simp)
        · exact subset_convexHull ℝ _ (by simp)
        · exact hq_mem
        · exact subset_convexHull ℝ _ (by simp)
    · intro z hz
      rw [← range_vec4] at hz
      obtain ⟨lam, hlam0, hlam1, rfl⟩ := convexHull_range_subset_sum _ hz
      have hsum_z : ∑ i : Fin 4, lam i • (![x₀, x₁, x₂, x₃] : Fin 4 → E3) i =
          lam 0 • x₀ + lam 1 • x₁ + lam 2 • x₂ + lam 3 • x₃ := by
        rw [Fin.sum_univ_four]; simp [add_assoc]
      have hlam_sum : lam 0 + lam 1 + lam 2 + lam 3 = 1 := by
        rw [Fin.sum_univ_four] at hlam1; linarith
      rw [hsum_z]
      by_cases hcmp : lam 3 * (1 - t) ≤ lam 2 * t
      · left
        rw [← range_vec4]
        let μ : Fin 4 → ℝ := ![lam 0, lam 1, lam 2 - lam 3 * (1 - t) / t, lam 3 / t]
        have hμ0 : ∀ i, 0 ≤ μ i := by
          intro i
          fin_cases i
          · exact hlam0 0
          · exact hlam0 1
          · change 0 ≤ lam 2 - lam 3 * (1 - t) / t
            have : lam 3 * (1 - t) / t ≤ lam 2 := (div_le_iff₀ ht0).mpr hcmp
            linarith
          · change 0 ≤ lam 3 / t
            exact div_nonneg (hlam0 3) ht0.le
        have hμ1 : ∑ i : Fin 4, μ i = 1 := by
          rw [Fin.sum_univ_four]
          change lam 0 + lam 1 + (lam 2 - lam 3 * (1 - t) / t) + lam 3 / t = 1
          have : lam 3 / t - lam 3 * (1 - t) / t = lam 3 := by
            rw [← sub_div, show lam 3 - lam 3 * (1 - t) = lam 3 * t by ring,
              mul_div_cancel_right₀ _ ht0.ne']
          linarith
        have hcomb : ∑ i : Fin 4, μ i • (![x₀, x₁, x₂, q] : Fin 4 → E3) i =
            lam 0 • x₀ + lam 1 • x₁ + lam 2 • x₂ + lam 3 • x₃ := by
          rw [Fin.sum_univ_four]
          change lam 0 • x₀ + lam 1 • x₁ + (lam 2 - lam 3 * (1 - t) / t) • x₂ + (lam 3 / t) • q = _
          rw [hq_eq, smul_add, smul_smul, smul_smul]
          have hc2 : (lam 2 - lam 3 * (1 - t) / t) + lam 3 / t * (1 - t) = lam 2 := by
            rw [div_mul_eq_mul_div]; ring
          have hc3 : lam 3 / t * t = lam 3 := div_mul_cancel₀ (lam 3) ht0.ne'
          rw [hc3]
          calc lam 0 • x₀ + lam 1 • x₁ + (lam 2 - lam 3 * (1 - t) / t) • x₂ +
                ((lam 3 / t * (1 - t)) • x₂ + lam 3 • x₃)
              = lam 0 • x₀ + lam 1 • x₁ +
                  ((lam 2 - lam 3 * (1 - t) / t) + lam 3 / t * (1 - t)) • x₂ + lam 3 • x₃ := by
                rw [add_smul]; abel
            _ = lam 0 • x₀ + lam 1 • x₁ + lam 2 • x₂ + lam 3 • x₃ := by rw [hc2]
        rw [← hcomb]
        exact sum_mem_convexHull_range _ hμ0 hμ1
      · right
        push Not at hcmp
        have h1t : 0 < 1 - t := by linarith
        rw [← range_vec4]
        let μ : Fin 4 → ℝ := ![lam 0, lam 1, lam 2 / (1 - t), lam 3 - lam 2 * t / (1 - t)]
        have hμ0 : ∀ i, 0 ≤ μ i := by
          intro i
          fin_cases i
          · exact hlam0 0
          · exact hlam0 1
          · change 0 ≤ lam 2 / (1 - t)
            exact div_nonneg (hlam0 2) h1t.le
          · change 0 ≤ lam 3 - lam 2 * t / (1 - t)
            have : lam 2 * t / (1 - t) ≤ lam 3 := (div_le_iff₀ h1t).mpr hcmp.le
            linarith
        have hμ1 : ∑ i : Fin 4, μ i = 1 := by
          rw [Fin.sum_univ_four]
          change lam 0 + lam 1 + lam 2 / (1 - t) + (lam 3 - lam 2 * t / (1 - t)) = 1
          have : lam 2 / (1 - t) - lam 2 * t / (1 - t) = lam 2 := by
            rw [← sub_div, show lam 2 - lam 2 * t = lam 2 * (1 - t) by ring,
              mul_div_cancel_right₀ _ h1t.ne']
          linarith
        have hcomb : ∑ i : Fin 4, μ i • (![x₀, x₁, q, x₃] : Fin 4 → E3) i =
            lam 0 • x₀ + lam 1 • x₁ + lam 2 • x₂ + lam 3 • x₃ := by
          rw [Fin.sum_univ_four]
          change lam 0 • x₀ + lam 1 • x₁ + (lam 2 / (1 - t)) • q + (lam 3 - lam 2 * t / (1 - t)) • x₃ = _
          rw [hq_eq, smul_add, smul_smul, smul_smul]
          have hc2 : lam 2 / (1 - t) * (1 - t) = lam 2 := div_mul_cancel₀ (lam 2) h1t.ne'
          have hc3 : lam 2 / (1 - t) * t + (lam 3 - lam 2 * t / (1 - t)) = lam 3 := by
            rw [div_mul_eq_mul_div]; ring
          rw [hc2]
          calc lam 0 • x₀ + lam 1 • x₁ + (lam 2 • x₂ + (lam 2 / (1 - t) * t) • x₃) +
                (lam 3 - lam 2 * t / (1 - t)) • x₃
              = lam 0 • x₀ + lam 1 • x₁ + lam 2 • x₂ +
                  (lam 2 / (1 - t) * t + (lam 3 - lam 2 * t / (1 - t))) • x₃ := by
                rw [add_smul]; abel
            _ = lam 0 • x₀ + lam 1 • x₁ + lam 2 • x₂ + lam 3 • x₃ := by rw [hc3]
        rw [← hcomb]
        exact sum_mem_convexHull_range _ hμ0 hμ1
  · have hw_ne : w ≠ 0 := by
      intro hw0; rw [hw0, inner_zero_right] at h3; linarith
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hconv_le : Convex ℝ {z : E3 | inner ℝ (z - q) w ≤ 0} := by
      intro a ha b hb u₁ u₂ hu₁ hu₂ hu12
      change inner ℝ (a - q) w ≤ 0 at ha
      change inner ℝ (b - q) w ≤ 0 at hb
      change inner ℝ (u₁ • a + u₂ • b - q) w ≤ 0
      have hcomb : u₁ • a + u₂ • b - q = u₁ • (a - q) + u₂ • (b - q) := by
        have hq1 : q = (u₁ + u₂) • q := by rw [hu12, one_smul]
        nth_rw 1 [hq1]; module
      rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith
    have hconv_ge : Convex ℝ {z : E3 | 0 ≤ inner ℝ (z - q) w} := by
      intro a ha b hb u₁ u₂ hu₁ hu₂ hu12
      change 0 ≤ inner ℝ (a - q) w at ha
      change 0 ≤ inner ℝ (b - q) w at hb
      change 0 ≤ inner ℝ (u₁ • a + u₂ • b - q) w
      have hcomb : u₁ • a + u₂ • b - q = u₁ • (a - q) + u₂ • (b - q) := by
        have hq1 : q = (u₁ + u₂) • q := by rw [hu12, one_smul]
        nth_rw 1 [hq1]; module
      rw [hcomb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      nlinarith
    have hsub1 : convexHull ℝ ({x₀, x₁, x₂, q} : Set E3) ⊆ {z : E3 | inner ℝ (z - q) w ≤ 0} := by
      refine convexHull_min ?_ hconv_le
      rintro z (rfl | rfl | rfl | rfl)
      · exact le_of_eq h0
      · exact le_of_eq h1
      · exact le_of_lt h2
      · simp
    have hsub2 : convexHull ℝ ({x₀, x₁, q, x₃} : Set E3) ⊆ {z : E3 | 0 ≤ inner ℝ (z - q) w} := by
      refine convexHull_min ?_ hconv_ge
      rintro z (rfl | rfl | rfl | rfl)
      · exact le_of_eq h0.symm
      · exact le_of_eq h1.symm
      · simp
      · exact le_of_lt h3
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hge : 0 ≤ inner ℝ (x - q) w := hsub2 (interior_subset hx2)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx1
    let c : ℝ := δ / (2 * ‖w‖)
    have hc : 0 < c := by positivity
    let y : E3 := x + c • w
    have hy_ball : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : y - x = c • w := by dsimp only [y]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hc.le]
      have : c * ‖w‖ = δ / 2 := by dsimp only [c]; field_simp [hw_pos.ne']
      linarith
    have hle : inner ℝ (y - q) w ≤ 0 := hsub1 (interior_subset (hball hy_ball))
    have heq : inner ℝ (y - q) w = inner ℝ (x - q) w + c * ‖w‖ ^ 2 := by
      have hsub : y - q = (x - q) + c • w := by dsimp only [y]; abel
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    nlinarith [sq_pos_of_pos hw_pos]

private lemma dissect_right_subpyramid_obtuse {I p a' b' : E3}
    (hIp_ne : I - p ≠ 0)
    (hIa' : inner ℝ (I - p) (a' - p) = 0)
    (hIb' : inner ℝ (I - p) (b' - p) = 0)
    (haff' : AffineIndependent ℝ (![p, a', b'] : Fin 3 → E3))
    (hneg : inner ℝ (p - a') (b' - a') < 0) :
    ∃ (k : ℕ) (T : Fin k → Set E3),
      (∀ i, IsOrthoscheme (T i)) ∧
      (⋃ i, T i) = convexHull ℝ ({I, p, a', b'} : Set E3) ∧
      ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)) := by
  have hIp_sq_pos : 0 < ‖I - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hIp_ne)
  have hIb'_symm : inner ℝ (b' - p) (I - p) = 0 := by rw [real_inner_comm]; exact hIb'
  have hpa'_ne : a' - p ≠ 0 := by
    intro h0
    have : (1 : Fin 3) = 0 := haff'.injective (sub_eq_zero.mp h0)
    exact (by decide : (1 : Fin 3) ≠ 0) this
  have hpb'_ne : b' - p ≠ 0 := by
    intro h0
    have : (2 : Fin 3) = 0 := haff'.injective (sub_eq_zero.mp h0)
    exact (by decide : (2 : Fin 3) ≠ 0) this
  have hba'_ne : b' - a' ≠ 0 := by
    intro h0
    have : (2 : Fin 3) = 1 := haff'.injective (sub_eq_zero.mp h0)
    exact (by decide : (2 : Fin 3) ≠ 1) this
  have hpb'_sq_pos : 0 < ‖b' - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hpb'_ne)
  have hpa'_sq_pos : 0 < ‖a' - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hpa'_ne)
  have hba'_sq_pos : 0 < ‖b' - a'‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hba'_ne)
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, inner ℝ (a' - p) (b' - p) / ‖b' - p‖ ^ 2 = s := ⟨_, rfl⟩
  obtain ⟨h, hh_def⟩ : ∃ h : E3, p + s • (b' - p) = h := ⟨_, rfl⟩
  have hs_num_pos : 0 < inner ℝ (a' - p) (b' - p) := by
    have h1 : b' - p = (a' - p) + (b' - a') := by abel
    have h2 : inner ℝ (a' - p) (b' - a') = -inner ℝ (p - a') (b' - a') := by
      rw [show a' - p = -(p - a') by abel, inner_neg_left]
    rw [h1, inner_add_right, real_inner_self_eq_norm_sq, h2]
    linarith
  have hs_num_lt : inner ℝ (a' - p) (b' - p) < ‖b' - p‖ ^ 2 := by
    have h1 : ‖b' - p‖ ^ 2 - inner ℝ (a' - p) (b' - p) = inner ℝ (b' - a') (b' - p) := by
      rw [← real_inner_self_eq_norm_sq, ← inner_sub_left]
      congr 1; abel
    have h2 : b' - p = (b' - a') - (p - a') := by abel
    have h3 : inner ℝ (b' - a') (b' - p) = ‖b' - a'‖ ^ 2 - inner ℝ (p - a') (b' - a') := by
      rw [h2, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm (b' - a') (p - a')]
    linarith
  have hs_pos : 0 < s := by rw [← hs_def]; exact div_pos hs_num_pos hpb'_sq_pos
  have hs_lt1 : s < 1 := by rw [← hs_def]; exact (div_lt_one hpb'_sq_pos).mpr hs_num_lt
  have hah_orth : inner ℝ (a' - h) (b' - p) = 0 := by
    have : a' - h = (a' - p) - s • (b' - p) := by rw [← hh_def]; abel
    rw [this, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ← hs_def,
      div_mul_cancel₀ _ hpb'_sq_pos.ne', sub_self]
  have hah_Ip : inner ℝ (I - p) (a' - h) = 0 := by
    have : a' - h = (a' - p) - s • (b' - p) := by rw [← hh_def]; abel
    rw [this, inner_sub_right, real_inner_smul_right, hIa', hIb']
    ring
  have hah_Ip_symm : inner ℝ (a' - h) (I - p) = 0 := by rw [real_inner_comm]; exact hah_Ip
  have hah_orth_symm : inner ℝ (b' - p) (a' - h) = 0 := by rw [real_inner_comm]; exact hah_orth
  have hah_ne : a' - h ≠ 0 := by
    intro h0
    have ha_eq : a' = (1 - s) • p + s • b' := by
      have h1 : a' = h := sub_eq_zero.mp h0
      rw [h1, ← hh_def]; module
    let c : Fin 3 → ℝ := ![1 - s, -1, s]
    have hsum0 : ∑ i : Fin 3, c i = 0 := by rw [Fin.sum_univ_three]; simp [c]; ring
    have hcomb0 : ∑ i : Fin 3, c i • (![p, a', b'] : Fin 3 → E3) i = 0 := by
      rw [Fin.sum_univ_three]
      change (1 - s) • p + (-1 : ℝ) • a' + s • b' = 0
      rw [ha_eq]; module
    have hc1 := haff'.eq_zero_of_sum_eq_zero hsum0 hcomb0 1 (Finset.mem_univ 1)
    simp [c] at hc1
  -- Step 1: split [p, b'] at h with explicit normal w1 to plane {I, a', h}
  let w1 : E3 := (s * ‖b' - p‖ ^ 2) • (I - p) + (‖I - p‖ ^ 2) • (b' - p)
  have hsplit1_raw := edge_split_tetrahedron (x₀ := I) (x₁ := a') (x₂ := p) (x₃ := b') (w := w1)
    hs_pos hs_lt1
    (by
      rw [hh_def]
      have : I - h = (I - p) - s • (b' - p) := by rw [← hh_def]; abel
      rw [this]
      dsimp only [w1]
      have ha : inner ℝ ((I - p) - s • (b' - p)) (I - p) = ‖I - p‖ ^ 2 := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left, hIb'_symm]
        ring
      have hb : inner ℝ ((I - p) - s • (b' - p)) (b' - p) = -s * ‖b' - p‖ ^ 2 := by
        rw [inner_sub_left, hIb', real_inner_smul_left, real_inner_self_eq_norm_sq]
        ring
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, ha, hb]
      ring)
    (by
      rw [hh_def]
      simp only [w1, inner_add_right, real_inner_smul_right, hah_Ip_symm, hah_orth]
      ring)
    (by
      rw [hh_def]
      have : p - h = (-s) • (b' - p) := by rw [← hh_def]; module
      rw [this]
      simp only [w1, inner_add_right, real_inner_smul_left, real_inner_smul_right, hIb'_symm,
        real_inner_self_eq_norm_sq]
      nlinarith [mul_pos hIp_sq_pos hpb'_sq_pos])
    (by
      rw [hh_def]
      have : b' - h = (1 - s) • (b' - p) := by rw [← hh_def]; module
      rw [this]
      simp only [w1, inner_add_right, real_inner_smul_left, real_inner_smul_right, hIb'_symm,
        real_inner_self_eq_norm_sq]
      nlinarith [mul_pos hIp_sq_pos hpb'_sq_pos])
  have hsplit1 :
      convexHull ℝ ({I, a', p, h} : Set E3) ∪ convexHull ℝ ({I, a', h, b'} : Set E3) =
        convexHull ℝ ({I, a', p, b'} : Set E3) ∧
      Disjoint (interior (convexHull ℝ ({I, a', p, h} : Set E3)))
        (interior (convexHull ℝ ({I, a', h, b'} : Set E3))) := by
    simpa only [hh_def] using hsplit1_raw
  -- Step 2: split conv{a', h, I, b'} along [I, b'] at foot m of h
  have hbI_sq : ‖b' - I‖ ^ 2 = ‖b' - p‖ ^ 2 + ‖I - p‖ ^ 2 := by
    have : b' - I = (b' - p) - (I - p) := by abel
    rw [this, norm_sub_sq_real, hIb'_symm]
    ring
  have hbI_sq_pos : 0 < ‖b' - I‖ ^ 2 := by linarith
  have hbI_ne : b' - I ≠ 0 := norm_pos_iff.mp (by nlinarith [norm_nonneg (b' - I)])
  obtain ⟨u, hu_def⟩ : ∃ u : ℝ, inner ℝ (h - I) (b' - I) / ‖b' - I‖ ^ 2 = u := ⟨_, rfl⟩
  obtain ⟨m, hm_def⟩ : ∃ m : E3, I + u • (b' - I) = m := ⟨_, rfl⟩
  have hu_num : inner ℝ (h - I) (b' - I) = s * ‖b' - p‖ ^ 2 + ‖I - p‖ ^ 2 := by
    have h1 : h - I = s • (b' - p) - (I - p) := by rw [← hh_def]; abel
    have h2 : b' - I = (b' - p) - (I - p) := by abel
    have ha : inner ℝ (s • (b' - p)) ((b' - p) - (I - p)) = s * ‖b' - p‖ ^ 2 := by
      rw [inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hIb'_symm]
      ring
    have hb : inner ℝ (I - p) ((b' - p) - (I - p)) = -‖I - p‖ ^ 2 := by
      rw [inner_sub_right, hIb', real_inner_self_eq_norm_sq]
      ring
    rw [h1, h2, inner_sub_left, ha, hb]
    ring
  have hu_pos : 0 < u := by rw [← hu_def, hu_num]; exact div_pos (by nlinarith) hbI_sq_pos
  have hu_lt1 : u < 1 := by rw [← hu_def, hu_num]; exact (div_lt_one hbI_sq_pos).mpr (by nlinarith)
  have hhm_orth : inner ℝ (h - m) (b' - I) = 0 := by
    have : h - m = (h - I) - u • (b' - I) := by rw [← hm_def]; abel
    rw [this, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, ← hu_def,
      div_mul_cancel₀ _ hbI_sq_pos.ne', sub_self]
  have hhm_ne : h - m ≠ 0 := by
    intro h0
    have hhm_eq : h - m = (s - u) • (b' - p) + (u - 1) • (I - p) := by
      rw [← hh_def, ← hm_def]; module
    rw [h0] at hhm_eq
    have hinner := congrArg (fun z => inner ℝ z (I - p)) hhm_eq
    simp only [inner_zero_left, inner_add_left, real_inner_smul_left, hIb'_symm,
      real_inner_self_eq_norm_sq] at hinner
    nlinarith
  have hah_bI : inner ℝ (a' - h) (b' - I) = 0 := by
    have : b' - I = (b' - p) - (I - p) := by abel
    rw [this, inner_sub_right, hah_orth, hah_Ip_symm, sub_self]
  have hah_hm : inner ℝ (a' - h) (h - m) = 0 := by
    have : h - m = (s - u) • (b' - p) + (u - 1) • (I - p) := by
      rw [← hh_def, ← hm_def]; module
    rw [this, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      hah_orth, hah_Ip_symm]
    ring
  have hsplit2_raw := edge_split_tetrahedron (x₀ := a') (x₁ := h) (x₂ := I) (x₃ := b') (w := b' - I)
    hu_pos hu_lt1
    (by
      rw [hm_def]
      have : a' - m = (a' - h) + (h - m) := by abel
      rw [this, inner_add_left, hah_bI, hhm_orth, add_zero])
    (by rw [hm_def]; exact hhm_orth)
    (by
      rw [hm_def]
      have : I - m = (-u) • (b' - I) := by rw [← hm_def]; module
      rw [this, real_inner_smul_left, real_inner_self_eq_norm_sq]
      nlinarith)
    (by
      rw [hm_def]
      have : b' - m = (1 - u) • (b' - I) := by rw [← hm_def]; module
      rw [this, real_inner_smul_left, real_inner_self_eq_norm_sq]
      nlinarith)
  have hsplit2 :
      convexHull ℝ ({a', h, I, m} : Set E3) ∪ convexHull ℝ ({a', h, m, b'} : Set E3) =
        convexHull ℝ ({a', h, I, b'} : Set E3) ∧
      Disjoint (interior (convexHull ℝ ({a', h, I, m} : Set E3)))
        (interior (convexHull ℝ ({a', h, m, b'} : Set E3))) := by
    simpa only [hm_def] using hsplit2_raw
  -- Combine the 3 orthoschemes: {I, p, h, a'}, {a', h, m, I}, {a', h, m, b'}
  let P1 : Set E3 := convexHull ℝ ({I, a', p, h} : Set E3)
  let P2 : Set E3 := convexHull ℝ ({I, a', h, b'} : Set E3)
  have hP2_eq : P2 = convexHull ℝ ({a', h, I, b'} : Set E3) := by
    dsimp only [P2]; rw [set4_perm_ahIb]
  have hP1_orth : IsOrthoscheme P1 := by
    dsimp only [P1]
    rw [set4_rot123]
    have hhp : h - p = s • (b' - p) := by rw [← hh_def]; abel
    refine isOrthoscheme_tet (sub_ne_zero_comm hIp_ne)
      (by rw [hhp]; exact smul_ne_zero hs_pos.ne' hpb'_ne) hah_ne ?_ ?_ ?_
    · have : p - I = -(I - p) := by abel
      rw [this, hhp, inner_neg_left, real_inner_smul_right, hIb', mul_zero, neg_zero]
    · have : p - I = -(I - p) := by abel
      rw [this, inner_neg_left, hah_Ip, neg_zero]
    · rw [hhp, real_inner_smul_left, hah_orth_symm, mul_zero]
  have hP2_dissect : ∃ (k : ℕ) (T : Fin k → Set E3),
      (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = P2 ∧
      ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)) := by
    let T2 : Fin 2 → Set E3 :=
      ![convexHull ℝ ({a', h, I, m} : Set E3), convexHull ℝ ({a', h, m, b'} : Set E3)]
    refine ⟨2, T2, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · change IsOrthoscheme (convexHull ℝ ({a', h, I, m} : Set E3))
        rw [set4_swap23]
        have hIm : I - m = (-u) • (b' - I) := by rw [← hm_def]; module
        refine isOrthoscheme_tet (sub_ne_zero_comm hah_ne) (sub_ne_zero_comm hhm_ne)
          (by rw [hIm]; exact smul_ne_zero (by linarith) hbI_ne) ?_ ?_ ?_
        · have h1 : h - a' = -(a' - h) := by abel
          have h2 : m - h = -(h - m) := by abel
          rw [h1, h2, inner_neg_left, inner_neg_right, hah_hm, neg_zero, neg_zero]
        · have h1 : h - a' = -(a' - h) := by abel
          rw [h1, hIm, inner_neg_left, real_inner_smul_right, hah_bI, mul_zero, neg_zero]
        · have h1 : m - h = -(h - m) := by abel
          rw [h1, hIm, inner_neg_left, real_inner_smul_right, hhm_orth, mul_zero, neg_zero]
      · change IsOrthoscheme (convexHull ℝ ({a', h, m, b'} : Set E3))
        have hbm : b' - m = (1 - u) • (b' - I) := by rw [← hm_def]; module
        refine isOrthoscheme_tet (sub_ne_zero_comm hah_ne) (sub_ne_zero_comm hhm_ne)
          (by rw [hbm]; exact smul_ne_zero (by linarith) hbI_ne) ?_ ?_ ?_
        · have h1 : h - a' = -(a' - h) := by abel
          have h2 : m - h = -(h - m) := by abel
          rw [h1, h2, inner_neg_left, inner_neg_right, hah_hm, neg_zero, neg_zero]
        · have h1 : h - a' = -(a' - h) := by abel
          rw [h1, hbm, inner_neg_left, real_inner_smul_right, hah_bI, mul_zero, neg_zero]
        · have h1 : m - h = -(h - m) := by abel
          rw [h1, hbm, inner_neg_left, real_inner_smul_right, hhm_orth, mul_zero, neg_zero]
    · have hu : (⋃ i : Fin 2, T2 i) = T2 0 ∪ T2 1 := by
        ext x; simp [Fin.exists_fin_two]
      rw [hu, hP2_eq]
      exact hsplit2.1
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · exact hsplit2.2
      · exact hsplit2.2.symm
      · exact False.elim (hij rfl)
  have hP12_union : (⋃ i : Fin 2, (![P1, P2] : Fin 2 → Set E3) i) =
      convexHull ℝ ({I, p, a', b'} : Set E3) := by
    have hu : (⋃ i : Fin 2, (![P1, P2] : Fin 2 → Set E3) i) = P1 ∪ P2 := by
      ext x; simp [Fin.exists_fin_two]
    rw [hu, hsplit1.1, set4_swap12]
  refine dissection_of_pieces (![P1, P2] : Fin 2 → Set E3) hP12_union ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hsplit1.2
    · exact hsplit1.2.symm
    · exact False.elim (hij rfl)
  · intro i
    fin_cases i
    · exact ⟨1, fun _ => P1, fun _ => hP1_orth, by ext x; simp,
        fun i j hij => False.elim (hij (Subsingleton.elim i j))⟩
    · exact hP2_dissect

private lemma dissect_right_subpyramid {I p a b : E3}
    (hIp_ne : I - p ≠ 0)
    (hIp_a : inner ℝ (I - p) (a - p) = 0)
    (hIp_b : inner ℝ (I - p) (b - p) = 0)
    (haff : AffineIndependent ℝ (![p, a, b] : Fin 3 → E3)) :
    ∃ (k : ℕ) (T : Fin k → Set E3),
      (∀ i, IsOrthoscheme (T i)) ∧
      (⋃ i, T i) = convexHull ℝ ({I, p, a, b} : Set E3) ∧
      ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)) := by
  have hba_ne : b - a ≠ 0 := by
    intro h0
    have : (2 : Fin 3) = 1 := haff.injective (sub_eq_zero.mp h0)
    exact (by decide : (2 : Fin 3) ≠ 1) this
  have hba_sq_pos : 0 < ‖b - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hba_ne)
  have hIp_ba : inner ℝ (I - p) (b - a) = 0 := by
    have : b - a = (b - p) - (a - p) := by abel
    rw [this, inner_sub_right, hIp_b, hIp_a, sub_self]
  let t : ℝ := inner ℝ (p - a) (b - a) / ‖b - a‖ ^ 2
  let q : E3 := a + t • (b - a)
  have hpq_orth : inner ℝ (p - q) (b - a) = 0 := by
    have : p - q = (p - a) - t • (b - a) := by dsimp only [q]; abel
    rw [this, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    dsimp only [t]
    rw [div_mul_cancel₀ _ hba_sq_pos.ne', sub_self]
  have hpq_ne : p - q ≠ 0 := by
    intro h0
    have hp_eq : p = (1 - t) • a + t • b := by
      have h1 : p = q := sub_eq_zero.mp h0
      rw [h1]; dsimp only [q]; module
    let c : Fin 3 → ℝ := ![-1, 1 - t, t]
    have hsum0 : ∑ i : Fin 3, c i = 0 := by
      rw [Fin.sum_univ_three]; simp [c]; ring
    have hcomb0 : ∑ i : Fin 3, c i • (![p, a, b] : Fin 3 → E3) i = 0 := by
      rw [Fin.sum_univ_three]
      change (-1 : ℝ) • p + (1 - t) • a + t • b = 0
      rw [hp_eq]; module
    have hc0 := haff.eq_zero_of_sum_eq_zero hsum0 hcomb0 0 (Finset.mem_univ 0)
    simp [c] at hc0
  have hIp_pq : inner ℝ (I - p) (p - q) = 0 := by
    have : p - q = -(a - p) - t • (b - a) := by dsimp only [q]; module
    rw [this, inner_sub_right, inner_neg_right, real_inner_smul_right, hIp_a, hIp_ba]
    ring
  by_cases ht0 : t = 0
  · refine ⟨1, fun _ => convexHull ℝ ({I, p, a, b} : Set E3), ?_, by ext x; simp,
      fun i j hij => False.elim (hij (Subsingleton.elim i j))⟩
    intro _
    have hqa : q = a := by simp [q, ht0]
    refine isOrthoscheme_tet (sub_ne_zero_comm hIp_ne)
      (by rw [← hqa]; exact sub_ne_zero_comm hpq_ne) hba_ne ?_ ?_ ?_
    · have : p - I = -(I - p) := by abel
      rw [this, inner_neg_left, hIp_a, neg_zero]
    · have : p - I = -(I - p) := by abel
      rw [this, inner_neg_left, hIp_ba, neg_zero]
    · have : a - p = -(p - q) := by rw [hqa]; abel
      rw [this, inner_neg_left, hpq_orth, neg_zero]
  · by_cases ht1 : t = 1
    · refine ⟨1, fun _ => convexHull ℝ ({I, p, a, b} : Set E3), ?_, by ext x; simp,
        fun i j hij => False.elim (hij (Subsingleton.elim i j))⟩
      intro _
      have hqb : q = b := by dsimp only [q]; rw [ht1, one_smul]; abel
      rw [set4_swap23]
      refine isOrthoscheme_tet (sub_ne_zero_comm hIp_ne)
        (by rw [← hqb]; exact sub_ne_zero_comm hpq_ne)
        (sub_ne_zero_comm hba_ne) ?_ ?_ ?_
      · have : p - I = -(I - p) := by abel
        rw [this, inner_neg_left, hIp_b, neg_zero]
      · have h1 : p - I = -(I - p) := by abel
        have h2 : a - b = -(b - a) := by abel
        rw [h1, h2, inner_neg_left, inner_neg_right, hIp_ba, neg_zero, neg_zero]
      · have h1 : b - p = -(p - q) := by rw [hqb]; abel
        have h2 : a - b = -(b - a) := by abel
        rw [h1, h2, inner_neg_left, inner_neg_right, hpq_orth, neg_zero, neg_zero]
    · by_cases hmid : 0 < t ∧ t < 1
      · rcases hmid with ⟨ht_pos, ht_lt1⟩
        have hsplit := edge_split_tetrahedron (x₀ := I) (x₁ := p) (x₂ := a) (x₃ := b) (w := b - a)
          ht_pos ht_lt1
          (by
            have : I - q = (I - p) + (p - q) := by abel
            rw [this, inner_add_left, hIp_ba, hpq_orth, add_zero])
          hpq_orth
          (by
            have : a - q = (-t) • (b - a) := by dsimp only [q]; module
            rw [this, real_inner_smul_left, real_inner_self_eq_norm_sq]
            nlinarith)
          (by
            have : b - q = (1 - t) • (b - a) := by dsimp only [q]; module
            rw [this, real_inner_smul_left, real_inner_self_eq_norm_sq]
            nlinarith)
        let T : Fin 2 → Set E3 :=
          ![convexHull ℝ ({I, p, a, q} : Set E3), convexHull ℝ ({I, p, q, b} : Set E3)]
        refine ⟨2, T, ?_, ?_, ?_⟩
        · intro i
          fin_cases i
          · change IsOrthoscheme (convexHull ℝ ({I, p, a, q} : Set E3))
            rw [set4_swap23]
            have haq : a - q = (-t) • (b - a) := by dsimp only [q]; module
            refine isOrthoscheme_tet (sub_ne_zero_comm hIp_ne) (sub_ne_zero_comm hpq_ne)
              (by rw [haq]; exact smul_ne_zero (by linarith) hba_ne) ?_ ?_ ?_
            · have h1 : p - I = -(I - p) := by abel
              have h2 : q - p = -(p - q) := by abel
              rw [h1, h2, inner_neg_left, inner_neg_right, hIp_pq, neg_zero, neg_zero]
            · have h1 : p - I = -(I - p) := by abel
              rw [h1, haq, inner_neg_left, real_inner_smul_right, hIp_ba, mul_zero, neg_zero]
            · have h1 : q - p = -(p - q) := by abel
              rw [h1, haq, inner_neg_left, real_inner_smul_right, hpq_orth, mul_zero, neg_zero]
          · change IsOrthoscheme (convexHull ℝ ({I, p, q, b} : Set E3))
            have hbq : b - q = (1 - t) • (b - a) := by dsimp only [q]; module
            refine isOrthoscheme_tet (sub_ne_zero_comm hIp_ne) (sub_ne_zero_comm hpq_ne)
              (by rw [hbq]; exact smul_ne_zero (by linarith) hba_ne) ?_ ?_ ?_
            · have h1 : p - I = -(I - p) := by abel
              have h2 : q - p = -(p - q) := by abel
              rw [h1, h2, inner_neg_left, inner_neg_right, hIp_pq, neg_zero, neg_zero]
            · have h1 : p - I = -(I - p) := by abel
              rw [h1, hbq, inner_neg_left, real_inner_smul_right, hIp_ba, mul_zero, neg_zero]
            · have h1 : q - p = -(p - q) := by abel
              rw [h1, hbq, inner_neg_left, real_inner_smul_right, hpq_orth, mul_zero, neg_zero]
        · have hu : (⋃ i : Fin 2, T i) = T 0 ∪ T 1 := by
            ext x; simp [Fin.exists_fin_two]
          rw [hu]
          exact hsplit.1
        · intro i j hij
          fin_cases i <;> fin_cases j
          · exact False.elim (hij rfl)
          · exact hsplit.2
          · exact hsplit.2.symm
          · exact False.elim (hij rfl)
      · have hlt_or_gt : t < 0 ∨ 1 < t := by
          rcases lt_or_gt_of_ne ht0 with h1 | h1
          · exact Or.inl h1
          · rcases lt_or_gt_of_ne ht1 with h2 | h2
            · exact False.elim (hmid ⟨h1, h2⟩)
            · exact Or.inr h2
        rcases hlt_or_gt with ht_neg | ht_gt1
        · have hneg : inner ℝ (p - a) (b - a) < 0 := by
            dsimp only [t] at ht_neg
            rcases div_neg_iff.mp ht_neg with ⟨_, h2⟩ | ⟨h1, _⟩
            · linarith
            · exact h1
          exact dissect_right_subpyramid_obtuse hIp_ne hIp_a hIp_b haff hneg
        · have hneg : inner ℝ (p - b) (a - b) < 0 := by
            have h1 : inner ℝ (p - a) (b - a) > ‖b - a‖ ^ 2 := by
              dsimp only [t] at ht_gt1
              exact (one_lt_div hba_sq_pos).mp ht_gt1
            have h2 : p - b = (p - a) - (b - a) := by abel
            have h3 : a - b = -(b - a) := by abel
            rw [h2, h3, inner_neg_right, inner_sub_left, real_inner_self_eq_norm_sq]
            linarith
          have haff_swap : AffineIndependent ℝ (![p, b, a] : Fin 3 → E3) := by
            let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
            have hcomp : (![p, b, a] : Fin 3 → E3) = (![p, a, b] : Fin 3 → E3) ∘ σ := by
              funext i; fin_cases i <;> rfl
            rw [hcomp]
            exact haff.comp_embedding σ.toEmbedding
          obtain ⟨k, T, hT1, hT2, hT3⟩ :=
            dissect_right_subpyramid_obtuse hIp_ne hIp_b hIp_a haff_swap hneg
          refine ⟨k, T, hT1, ?_, hT3⟩
          rw [hT2, set4_swap23]

private def cross3 (a b : E3) : E3 :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private lemma inner_eq_sum3 (a b : E3) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three]
  ring

private lemma inner_cross3_left (a b : E3) : inner ℝ a (cross3 a b) = 0 := by
  rw [inner_eq_sum3]
  dsimp only [cross3]
  change a 0 * (a 1 * b 2 - a 2 * b 1) + a 1 * (a 2 * b 0 - a 0 * b 2) +
    a 2 * (a 0 * b 1 - a 1 * b 0) = 0
  ring

private lemma inner_cross3_right (a b : E3) : inner ℝ b (cross3 a b) = 0 := by
  rw [inner_eq_sum3]
  dsimp only [cross3]
  change b 0 * (a 1 * b 2 - a 2 * b 1) + b 1 * (a 2 * b 0 - a 0 * b 2) +
    b 2 * (a 0 * b 1 - a 1 * b 0) = 0
  ring

private lemma linearIndependent_inner_cross3_ne_zero {a b c : E3}
    (hli : LinearIndependent ℝ (![a, b, c] : Fin 3 → E3)) :
    inner ℝ c (cross3 a b) ≠ 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (![a, b, c] : Fin 3 → E3) i j
  have hdet : M.det = inner ℝ c (cross3 a b) := by
    rw [Matrix.det_fin_three, inner_eq_sum3]
    dsimp only [M, cross3]
    change a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 +
      a 1 * b 2 * c 0 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0 =
      c 0 * (a 1 * b 2 - a 2 * b 1) + c 1 * (a 2 * b 0 - a 0 * b 2) +
      c 2 * (a 0 * b 1 - a 1 * b 0)
    ring
  intro h0
  rw [← hdet] at h0
  have hdetT : M.transpose.det = 0 := by rw [Matrix.det_transpose, h0]
  obtain ⟨w, hw_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hcomb : ∑ i : Fin 3, w i • (![a, b, c] : Fin 3 → E3) i = 0 := by
    ext j
    have hj := congrFun hmul j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
      Pi.zero_apply] at hj
    have hsum : (∑ i : Fin 3, w i • (![a, b, c] : Fin 3 → E3) i) j =
        ∑ i : Fin 3, (![a, b, c] : Fin 3 → E3) i j * w i := by
      change EuclideanSpace.projₗ (𝕜 := ℝ) j (∑ i : Fin 3, w i • (![a, b, c] : Fin 3 → E3) i) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [smul_eq_mul, mul_comm]
    rw [hsum, hj]
    rfl
  have hw0 := Fintype.linearIndependent_iff.mp hli w hcomb
  apply hw_ne
  funext i
  exact hw0 i

private lemma affineSpan_eq_top_of_fin4 {v : Fin 4 → E3} (hv : AffineIndependent ℝ v) (x : E3) :
    ∃ α : Fin 4 → ℝ, (∑ i, α i = 1) ∧ ∑ i, α i • v i = x := by
  let a := v 1 - v 0
  let b := v 2 - v 0
  let c := v 3 - v 0
  have hli : LinearIndependent ℝ (![a, b, c] : Fin 3 → E3) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let w : Fin 4 → ℝ := ![-(g 0 + g 1 + g 2), g 0, g 1, g 2]
    have hw_sum : ∑ i : Fin 4, w i = 0 := by rw [Fin.sum_univ_four]; simp [w]; ring
    have hw_comb : ∑ i : Fin 4, w i • v i = 0 := by
      rw [Fin.sum_univ_four]
      rw [Fin.sum_univ_three] at hg
      dsimp only [w, a, b, c] at hg ⊢
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hg ⊢
      calc (-(g 0 + g 1 + g 2)) • v 0 + g 0 • v 1 + g 1 • v 2 + g 2 • v 3
          = g 0 • (v 1 - v 0) + g 1 • (v 2 - v 0) + g 2 • (v 3 - v 0) := by module
        _ = 0 := hg
    intro i
    fin_cases i
    · simpa [w] using hv.eq_zero_of_sum_eq_zero hw_sum hw_comb 1 (Finset.mem_univ 1)
    · simpa [w] using hv.eq_zero_of_sum_eq_zero hw_sum hw_comb 2 (Finset.mem_univ 2)
    · simpa [w] using hv.eq_zero_of_sum_eq_zero hw_sum hw_comb 3 (Finset.mem_univ 3)
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (![a, b, c] : Fin 3 → E3) i j
  have hdet_ne : M.transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    have hdet : M.det = inner ℝ c (cross3 a b) := by
      rw [Matrix.det_fin_three, inner_eq_sum3]
      dsimp only [M, cross3]
      change a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 +
        a 1 * b 2 * c 0 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0 =
        c 0 * (a 1 * b 2 - a 2 * b 1) + c 1 * (a 2 * b 0 - a 0 * b 2) +
        c 2 * (a 0 * b 1 - a 1 * b 0)
      ring
    rw [hdet]
    exact linearIndependent_inner_cross3_ne_zero hli
  have hunit : IsUnit M.transpose.det := isUnit_iff_ne_zero.mpr hdet_ne
  let g : Fin 3 → ℝ := M.transpose⁻¹.mulVec (fun j => (x - v 0) j)
  have hmul : M.transpose.mulVec g = fun j => (x - v 0) j := by
    dsimp only [g]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  refine ⟨![1 - g 0 - g 1 - g 2, g 0, g 1, g 2], ?_, ?_⟩
  · rw [Fin.sum_univ_four]; simp; ring
  · rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hcomb : g 0 • a + g 1 • b + g 2 • c = x - v 0 := by
      ext j
      have hj := congrFun hmul j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, M, Matrix.of_apply,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hj
      have hlhs : (g 0 • a + g 1 • b + g 2 • c) j = a j * g 0 + b j * g 1 + c j * g 2 := by
        change g 0 * a j + g 1 * b j + g 2 * c j = _
        ring
      rw [hlhs, hj]
    dsimp only [a, b, c] at hcomb
    calc (1 - g 0 - g 1 - g 2) • v 0 + g 0 • v 1 + g 1 • v 2 + g 2 • v 3
        = v 0 + (g 0 • (v 1 - v 0) + g 1 • (v 2 - v 0) + g 2 • (v 3 - v 0)) := by module
      _ = v 0 + (x - v 0) := by rw [hcomb]
      _ = x := by abel

private lemma exists_outward_normal {v : Fin 4 → E3} (hv : AffineIndependent ℝ v) (i : Fin 4) :
    ∃ (n : E3) (d : ℝ), ‖n‖ = 1 ∧ 0 < d ∧
      (∀ j k : Fin 4, j ≠ i → k ≠ i → inner ℝ (v j - v k) n = 0) ∧
      (∀ j : Fin 4, j ≠ i → inner ℝ (v j - v i) n = d) := by
  let f : Fin 3 → Fin 4 := i.succAbove
  have hf_ne (m : Fin 3) : f m ≠ i := Fin.succAbove_ne i m
  have hf_inj : Function.Injective f := Fin.succAbove_right_injective
  have hli : LinearIndependent ℝ (![v (f 1) - v (f 0), v (f 2) - v (f 0), v i - v (f 0)] : Fin 3 → E3) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let σ : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective (![f 0, f 1, f 2, i] : Fin 4 → Fin 4) (by
        rw [← Finite.injective_iff_bijective]
        intro a b hab
        fin_cases a <;> fin_cases b <;> dsimp only at hab
        · rfl
        · exact False.elim ((by decide : (0 : Fin 3) ≠ 1) (hf_inj hab))
        · exact False.elim ((by decide : (0 : Fin 3) ≠ 2) (hf_inj hab))
        · exact False.elim (hf_ne 0 hab)
        · exact False.elim ((by decide : (1 : Fin 3) ≠ 0) (hf_inj hab))
        · rfl
        · exact False.elim ((by decide : (1 : Fin 3) ≠ 2) (hf_inj hab))
        · exact False.elim (hf_ne 1 hab)
        · exact False.elim ((by decide : (2 : Fin 3) ≠ 0) (hf_inj hab))
        · exact False.elim ((by decide : (2 : Fin 3) ≠ 1) (hf_inj hab))
        · rfl
        · exact False.elim (hf_ne 2 hab)
        · exact False.elim (hf_ne 0 hab.symm)
        · exact False.elim (hf_ne 1 hab.symm)
        · exact False.elim (hf_ne 2 hab.symm)
        · rfl)
    have hv' : AffineIndependent ℝ (v ∘ σ) := hv.comp_embedding σ.toEmbedding
    let w : Fin 4 → ℝ := ![-(g 0 + g 1 + g 2), g 0, g 1, g 2]
    have hw_sum : ∑ m : Fin 4, w m = 0 := by rw [Fin.sum_univ_four]; simp [w]; ring
    have hw_comb : ∑ m : Fin 4, w m • (v ∘ σ) m = 0 := by
      rw [Fin.sum_univ_four]
      rw [Fin.sum_univ_three] at hg
      have hs0 : σ 0 = f 0 := rfl
      have hs1 : σ 1 = f 1 := rfl
      have hs2 : σ 2 = f 2 := rfl
      have hs3 : σ 3 = i := rfl
      simp only [Function.comp_apply, hs0, hs1, hs2, hs3, w, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons] at hg ⊢
      calc (-(g 0 + g 1 + g 2)) • v (f 0) + g 0 • v (f 1) + g 1 • v (f 2) + g 2 • v i
          = g 0 • (v (f 1) - v (f 0)) + g 1 • (v (f 2) - v (f 0)) + g 2 • (v i - v (f 0)) := by module
        _ = 0 := hg
    intro m
    fin_cases m
    · simpa [w] using hv'.eq_zero_of_sum_eq_zero hw_sum hw_comb 1 (Finset.mem_univ 1)
    · simpa [w] using hv'.eq_zero_of_sum_eq_zero hw_sum hw_comb 2 (Finset.mem_univ 2)
    · simpa [w] using hv'.eq_zero_of_sum_eq_zero hw_sum hw_comb 3 (Finset.mem_univ 3)
  let w0 : E3 := cross3 (v (f 1) - v (f 0)) (v (f 2) - v (f 0))
  have hw0_ne0 : inner ℝ (v i - v (f 0)) w0 ≠ 0 := linearIndependent_inner_cross3_ne_zero hli
  have hw0_vec_ne : w0 ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at hw0_ne0; exact hw0_ne0 rfl
  have hw0_pos : 0 < ‖w0‖ := norm_pos_iff.mpr hw0_vec_ne
  let sgn : ℝ := if inner ℝ (v (f 0) - v i) w0 > 0 then 1 else -1
  have hsgn_abs : |sgn| = 1 := by
    dsimp only [sgn]; split_ifs <;> norm_num
  let n : E3 := (sgn / ‖w0‖) • w0
  have hn_norm : ‖n‖ = 1 := by
    dsimp only [n]
    rw [norm_smul, Real.norm_eq_abs, abs_div, hsgn_abs, abs_of_pos hw0_pos]
    exact div_mul_cancel₀ 1 hw0_pos.ne'
  have hface_zero (m : Fin 3) : inner ℝ (v (f m) - v (f 0)) n = 0 := by
    dsimp only [n]
    rw [real_inner_smul_right]
    fin_cases m
    · simp
    · change (sgn / ‖w0‖) * inner ℝ (v (f 1) - v (f 0)) (cross3 (v (f 1) - v (f 0)) (v (f 2) - v (f 0))) = 0
      rw [inner_cross3_left, mul_zero]
    · change (sgn / ‖w0‖) * inner ℝ (v (f 2) - v (f 0)) (cross3 (v (f 1) - v (f 0)) (v (f 2) - v (f 0))) = 0
      rw [inner_cross3_right, mul_zero]
  have hmem_f (j : Fin 4) (hj : j ≠ i) : ∃ m : Fin 3, f m = j := Fin.exists_succAbove_eq hj
  have horth_face : ∀ j k : Fin 4, j ≠ i → k ≠ i → inner ℝ (v j - v k) n = 0 := by
    intro j k hj hk
    obtain ⟨mj, rfl⟩ := hmem_f j hj
    obtain ⟨mk, rfl⟩ := hmem_f k hk
    have : v (f mj) - v (f mk) = (v (f mj) - v (f 0)) - (v (f mk) - v (f 0)) := by abel
    rw [this, inner_sub_left, hface_zero mj, hface_zero mk, sub_self]
  let d : ℝ := inner ℝ (v (f 0) - v i) n
  have hd_pos : 0 < d := by
    dsimp only [d, n]
    rw [real_inner_smul_right]
    have hval_ne : inner ℝ (v (f 0) - v i) w0 ≠ 0 := by
      have : v (f 0) - v i = -(v i - v (f 0)) := by abel
      rw [this, inner_neg_left]
      exact neg_ne_zero.mpr hw0_ne0
    dsimp only [sgn]
    split_ifs with hpos
    · exact mul_pos (div_pos zero_lt_one hw0_pos) hpos
    · have hlt : inner ℝ (v (f 0) - v i) w0 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hval_ne
      have h1 : (-1 : ℝ) / ‖w0‖ < 0 := div_neg_of_neg_of_pos (by norm_num) hw0_pos
      nlinarith
  refine ⟨n, d, hn_norm, hd_pos, horth_face, ?_⟩
  intro j hj
  have : v j - v i = (v j - v (f 0)) + (v (f 0) - v i) := by abel
  rw [this, inner_add_left, horth_face j (f 0) hj (hf_ne 0), zero_add]

private lemma tetrahedron_orthoscheme_dissection (v : Fin 4 → E3) (hv : AffineIndependent ℝ v) :
    ∃ (k : ℕ) (T : Fin k → Set E3),
      (∀ i, IsOrthoscheme (T i)) ∧ (⋃ i, T i) = convexHull ℝ (Set.range v) ∧
      ∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j)) := by
  choose n d hn_norm hd_pos horth_face hdist_face using fun i : Fin 4 => exists_outward_normal hv i
  -- Explicit affine barycentric coordinate functionals α : Fin 4 → E3 → ℝ
  let pick (i : Fin 4) : Fin 4 := i.succAbove 0
  have hpick_ne (i : Fin 4) : pick i ≠ i := Fin.succAbove_ne i 0
  let α (i : Fin 4) (x : E3) : ℝ := inner ℝ (v (pick i) - x) (n i) / d i
  have hα_of_comb (c : Fin 4 → ℝ) (hc1 : ∑ j : Fin 4, c j = 1) (i : Fin 4) :
      α i (∑ j : Fin 4, c j • v j) = c i := by
    dsimp only [α]
    have hsub : v (pick i) - ∑ j : Fin 4, c j • v j =
        ∑ j : Fin 4, c j • (v (pick i) - v j) := by
      have h1 : v (pick i) = ∑ j : Fin 4, c j • v (pick i) := by
        rw [← Finset.sum_smul, hc1, one_smul]
      conv_lhs => rw [h1]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_sub]
    rw [hsub, sum_inner]
    have hterm (j : Fin 4) :
        inner ℝ (c j • (v (pick i) - v j)) (n i) = if j = i then c i * d i else 0 := by
      rw [real_inner_smul_left]
      by_cases hji : j = i
      · subst hji
        rw [hdist_face j (pick j) (hpick_ne j)]
        simp
      · rw [horth_face i (pick i) j (hpick_ne i) hji, mul_zero]
        simp [hji]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact mul_div_cancel_right₀ (c i) (hd_pos i).ne'
  have hα_repr (x : E3) : (∑ i : Fin 4, α i x = 1) ∧ ∑ i : Fin 4, α i x • v i = x := by
    obtain ⟨c, hc1, hcx⟩ := affineSpan_eq_top_of_fin4 hv x
    have heq : ∀ i, α i x = c i := fun i => by rw [← hcx]; exact hα_of_comb c hc1 i
    simp_rw [heq]
    exact ⟨hc1, hcx⟩
  have hα_add_sub (x : E3) (ε : ℝ) (a b : Fin 4) (i : Fin 4) :
      α i (x + ε • (v a - v b)) = α i x + (if i = a then ε else 0) - (if i = b then ε else 0) := by
    have h1 := (hα_repr x).1
    have h2 := (hα_repr x).2
    let c : Fin 4 → ℝ := fun j => α j x + (if j = a then ε else 0) - (if j = b then ε else 0)
    have hc1 : ∑ j : Fin 4, c j = 1 := by
      dsimp only [c]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp [h1]
    have hcomb : ∑ j : Fin 4, c j • v j = x + ε • (v a - v b) := by
      dsimp only [c]
      simp_rw [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [h2]
      have ha : ∑ j : Fin 4, (if j = a then ε else 0) • v j = ε • v a := by
        have hterm (j : Fin 4) : (if j = a then ε else 0) • v j = if j = a then ε • v a else 0 := by
          by_cases h : j = a
          · subst h; simp
          · simp [h]
        simp_rw [hterm]; simp
      have hb : ∑ j : Fin 4, (if j = b then ε else 0) • v j = ε • v b := by
        have hterm (j : Fin 4) : (if j = b then ε else 0) • v j = if j = b then ε • v b else 0 := by
          by_cases h : j = b
          · subst h; simp
          · simp [h]
        simp_rw [hterm]; simp
      rw [ha, hb, smul_sub]
      abel
    rw [← hcomb, hα_of_comb c hc1 i]
  -- Incenter I and inradius rI
  let S_inv : ℝ := ∑ i : Fin 4, (d i)⁻¹
  have hS_pos : 0 < S_inv := Finset.sum_pos (fun i _ => inv_pos.mpr (hd_pos i)) Finset.univ_nonempty
  let rI : ℝ := S_inv⁻¹
  have hrI_pos : 0 < rI := inv_pos.mpr hS_pos
  let lamI (i : Fin 4) : ℝ := rI / d i
  have hlamI_pos (i : Fin 4) : 0 < lamI i := div_pos hrI_pos (hd_pos i)
  have hlamI_sum : ∑ i : Fin 4, lamI i = 1 := by
    dsimp only [lamI, rI]
    simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hS_pos.ne'
  let I : E3 := ∑ i : Fin 4, lamI i • v i
  have hαI (i : Fin 4) : α i I = lamI i := hα_of_comb lamI hlamI_sum i
  have hI_dist (i : Fin 4) : inner ℝ (v (pick i) - I) (n i) = rI := by
    have h1 := hαI i
    dsimp only [α, lamI] at h1
    have h2 : inner ℝ (v (pick i) - I) (n i) = lamI i * d i := by
      have := (div_eq_iff (hd_pos i).ne').mp h1
      simpa [lamI] using this
    dsimp only [lamI] at h2
    rw [div_mul_cancel₀ _ (hd_pos i).ne'] at h2
    exact h2
  -- Face projections p i = I + rI • n i
  let p (i : Fin 4) : E3 := I + rI • n i
  have hIp_ne (i : Fin 4) : I - p i ≠ 0 := by
    have : I - p i = (-rI) • n i := by dsimp only [p]; module
    rw [this]
    refine smul_ne_zero (by linarith) ?_
    intro h0; have hni := hn_norm i; rw [h0, norm_zero] at hni; linarith
  have hIp_face_orth (i j : Fin 4) (hj : j ≠ i) : inner ℝ (I - p i) (v j - p i) = 0 := by
    have h1 : I - p i = (-rI) • n i := by dsimp only [p]; module
    have h2 : v j - p i = (v j - v (pick i)) + (v (pick i) - I) - rI • n i := by
      dsimp only [p]; abel
    rw [h1, h2, real_inner_smul_left, inner_sub_right, inner_add_right,
      real_inner_comm (v j - v (pick i)) (n i), horth_face i j (pick i) hj (hpick_ne i),
      real_inner_comm (v (pick i) - I) (n i), hI_dist i, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hn_norm i]
    ring
  have hαp_self (i : Fin 4) : α i (p i) = 0 := by
    dsimp only [α, p]
    have hsub : v (pick i) - (I + rI • n i) = (v (pick i) - I) - rI • n i := by abel
    rw [hsub, inner_sub_left, hI_dist i, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hn_norm i]
    ring
  have hαp_pos (i j : Fin 4) (hji : j ≠ i) : 0 < α j (p i) := by
    dsimp only [α, p]
    have hsub : v (pick j) - (I + rI • n i) = (v (pick j) - I) - rI • n i := by abel
    rw [hsub, inner_sub_left, hI_dist j, real_inner_smul_left]
    apply div_pos _ (hd_pos j)
    have hn_ne : n i ≠ n j := by
      intro heq
      have h1 : inner ℝ (v (pick j) - v i) (n j) = 0 := by
        by_cases hpi : pick j = i
        · rw [hpi, sub_self, inner_zero_left]
        · exact horth_face j (pick j) i (hpick_ne j) hji.symm
      rw [← heq] at h1
      have h2 : inner ℝ (v (pick j) - v i) (n i) = d i := by
        by_cases hpi : pick j = i
        · -- pick another vertex k ≠ i, k ≠ j
          exfalso
          have : ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by
            by_cases h0 : (0 : Fin 4) ≠ i ∧ (0 : Fin 4) ≠ j
            · exact ⟨0, h0⟩
            · by_cases h1 : (1 : Fin 4) ≠ i ∧ (1 : Fin 4) ≠ j
              · exact ⟨1, h1⟩
              · exact ⟨2, by fin_cases i <;> fin_cases j <;> simp_all⟩
          obtain ⟨k, hki, hkj⟩ := this
          have ha := hdist_face i k hki
          have hb := horth_face j k i hkj hji.symm
          rw [← heq] at hb
          linarith [hd_pos i]
        · exact hdist_face i (pick j) hpi
      linarith [hd_pos i]
    have hlt : inner ℝ (n i) (n j) < 1 := by
      have hpos : 0 < ‖n i - n j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn_ne))
      rw [norm_sub_sq_real, hn_norm i, hn_norm j] at hpos
      linarith
    nlinarith
  -- Step A: Cone T from I into 4 pyramids P i = convexHull {I, v (f 0), v (f 1), v (f 2)}
  let P (i : Fin 4) : Set E3 :=
    convexHull ℝ ({I, v (i.succAbove 0), v (i.succAbove 1), v (i.succAbove 2)} : Set E3)
  have hP_le (i : Fin 4) {x : E3} (hx : x ∈ P i) (j : Fin 4) :
      α i x / lamI i ≤ α j x / lamI j := by
    dsimp only [P] at hx
    rw [← range_vec4] at hx
    obtain ⟨w, hw0, hw1, rfl⟩ := convexHull_range_subset_sum _ hx
    have hcomb_eq (k : Fin 4) :
        α k (∑ m : Fin 4, w m • (![I, v (i.succAbove 0), v (i.succAbove 1), v (i.succAbove 2)] : Fin 4 → E3) m) =
          ∑ m : Fin 4, w m * α k ((![I, v (i.succAbove 0), v (i.succAbove 1), v (i.succAbove 2)] : Fin 4 → E3) m) := by
      dsimp only [α]
      have hsub : v (pick k) - ∑ m : Fin 4, w m • (![I, v (i.succAbove 0), v (i.succAbove 1), v (i.succAbove 2)] : Fin 4 → E3) m =
          ∑ m : Fin 4, w m • (v (pick k) - (![I, v (i.succAbove 0), v (i.succAbove 1), v (i.succAbove 2)] : Fin 4 → E3) m) := by
        have h1 : v (pick k) = ∑ m : Fin 4, w m • v (pick k) := by rw [← Finset.sum_smul, hw1, one_smul]
        conv_lhs => rw [h1]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro m _; rw [smul_sub]
      rw [hsub, sum_inner, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro m _
      rw [real_inner_smul_left, mul_div_assoc]
    rw [hcomb_eq i, hcomb_eq j, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_le_sum
    intro m _
    have hαv (k r : Fin 4) : α k (v r) = if r = k then 1 else 0 := by
      have h1 : v r = ∑ t : Fin 4, (if t = r then (1 : ℝ) else 0) • v t := by simp
      rw [h1, hα_of_comb _ (by simp) k]
      by_cases h : k = r <;> simp [h, eq_comm]
    fin_cases m
    · change w 0 * α i I / lamI i ≤ w 0 * α j I / lamI j
      rw [hαI, hαI, mul_div_cancel_right₀ _ (hlamI_pos i).ne', mul_div_cancel_right₀ _ (hlamI_pos j).ne']
    · change w 1 * α i (v (i.succAbove 0)) / lamI i ≤ w 1 * α j (v (i.succAbove 0)) / lamI j
      rw [hαv, hαv, if_neg (Fin.succAbove_ne i 0), mul_zero, zero_div]
      apply div_nonneg (mul_nonneg (hw0 1) _) (hlamI_pos j).le
      split_ifs <;> norm_num
    · change w 2 * α i (v (i.succAbove 1)) / lamI i ≤ w 2 * α j (v (i.succAbove 1)) / lamI j
      rw [hαv, hαv, if_neg (Fin.succAbove_ne i 1), mul_zero, zero_div]
      apply div_nonneg (mul_nonneg (hw0 2) _) (hlamI_pos j).le
      split_ifs <;> norm_num
    · change w 3 * α i (v (i.succAbove 2)) / lamI i ≤ w 3 * α j (v (i.succAbove 2)) / lamI j
      rw [hαv, hαv, if_neg (Fin.succAbove_ne i 2), mul_zero, zero_div]
      apply div_nonneg (mul_nonneg (hw0 3) _) (hlamI_pos j).le
      split_ifs <;> norm_num
  have hP_union : (⋃ i : Fin 4, P i) = convexHull ℝ (Set.range v) := by
    apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun i => convexHull_min ?_ (convex_convexHull ℝ _)
      rintro z (rfl | rfl | rfl | rfl)
      · exact sum_mem_convexHull_range v (fun k => (hlamI_pos k).le) hlamI_sum
      · exact subset_convexHull ℝ _ ⟨_, rfl⟩
      · exact subset_convexHull ℝ _ ⟨_, rfl⟩
      · exact subset_convexHull ℝ _ ⟨_, rfl⟩
    · intro x hx
      obtain ⟨c, hc0, hc1, rfl⟩ := convexHull_range_subset_sum v hx
      obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun i : Fin 4 => c i / lamI i) Finset.univ_nonempty
      refine Set.mem_iUnion.mpr ⟨i₀, ?_⟩
      dsimp only [P]
      rw [← range_vec4]
      let t : ℝ := c i₀ / lamI i₀
      have ht0 : 0 ≤ t := div_nonneg (hc0 i₀) (hlamI_pos i₀).le
      let w : Fin 4 → ℝ :=
        ![t, c (i₀.succAbove 0) - t * lamI (i₀.succAbove 0),
          c (i₀.succAbove 1) - t * lamI (i₀.succAbove 1),
          c (i₀.succAbove 2) - t * lamI (i₀.succAbove 2)]
      have hw0 : ∀ m, 0 ≤ w m := by
        intro m
        fin_cases m
        · exact ht0
        · change 0 ≤ c (i₀.succAbove 0) - t * lamI (i₀.succAbove 0)
          have hle := hi₀_min (i₀.succAbove 0) (Finset.mem_univ _)
          have := (le_div_iff₀ (hlamI_pos (i₀.succAbove 0))).mp hle
          linarith
        · change 0 ≤ c (i₀.succAbove 1) - t * lamI (i₀.succAbove 1)
          have hle := hi₀_min (i₀.succAbove 1) (Finset.mem_univ _)
          have := (le_div_iff₀ (hlamI_pos (i₀.succAbove 1))).mp hle
          linarith
        · change 0 ≤ c (i₀.succAbove 2) - t * lamI (i₀.succAbove 2)
          have hle := hi₀_min (i₀.succAbove 2) (Finset.mem_univ _)
          have := (le_div_iff₀ (hlamI_pos (i₀.succAbove 2))).mp hle
          linarith
      have hti0 : t * lamI i₀ = c i₀ := div_mul_cancel₀ (c i₀) (hlamI_pos i₀).ne'
      have hw1 : ∑ m : Fin 4, w m = 1 := by
        rw [Fin.sum_univ_four]
        change t + (c (i₀.succAbove 0) - t * lamI (i₀.succAbove 0)) +
          (c (i₀.succAbove 1) - t * lamI (i₀.succAbove 1)) +
          (c (i₀.succAbove 2) - t * lamI (i₀.succAbove 2)) = 1
        have hs1 := sum_fin4_succAbove i₀ c
        have hs2 := sum_fin4_succAbove i₀ lamI
        rw [hc1] at hs1
        rw [hlamI_sum] at hs2
        nlinarith
      have hcomb : ∑ m : Fin 4, w m • (![I, v (i₀.succAbove 0), v (i₀.succAbove 1), v (i₀.succAbove 2)] : Fin 4 → E3) m =
          ∑ j : Fin 4, c j • v j := by
        rw [Fin.sum_univ_four, sum_fin4_succAbove i₀ (fun j => c j • v j)]
        change t • I + (c (i₀.succAbove 0) - t * lamI (i₀.succAbove 0)) • v (i₀.succAbove 0) +
          (c (i₀.succAbove 1) - t * lamI (i₀.succAbove 1)) • v (i₀.succAbove 1) +
          (c (i₀.succAbove 2) - t * lamI (i₀.succAbove 2)) • v (i₀.succAbove 2) = _
        dsimp only [I]
        rw [sum_fin4_succAbove i₀ (fun j => lamI j • v j)]
        simp only [smul_add, smul_smul, sub_smul, hti0]
        abel
      rw [← hcomb]
      exact sum_mem_convexHull_range _ hw0 hw1
  have hP_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (interior (P i)) (interior (P j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have h1 : α i x / lamI i ≤ α j x / lamI j := hP_le i (interior_subset hxi) j
    have h2 : α j x / lamI j ≤ α i x / lamI i := hP_le j (interior_subset hxj) i
    have heq : α i x / lamI i = α j x / lamI j := le_antisymm h1 h2
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxi
    have hvij_ne : v i - v j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hv.injective h))
    have hvij_pos : 0 < ‖v i - v j‖ := norm_pos_iff.mpr hvij_ne
    let ε : ℝ := δ / (2 * ‖v i - v j‖)
    have hε : 0 < ε := by positivity
    let y : E3 := x + ε • (v i - v j)
    have hy_mem : y ∈ P i := by
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have : y - x = ε • (v i - v j) := by dsimp only [y]; abel
      rw [this, norm_smul, Real.norm_of_nonneg hε.le]
      have : ε * ‖v i - v j‖ = δ / 2 := by dsimp only [ε]; field_simp [hvij_pos.ne']
      linarith
    have hy_le : α i y / lamI i ≤ α j y / lamI j := hP_le i hy_mem j
    have hyi : α i y = α i x + ε := by
      have := hα_add_sub x ε i j i
      simp [hij] at this
      exact this
    have hyj : α j y = α j x - ε := by
      have := hα_add_sub x ε i j j
      simp [hij.symm] at this
      exact this
    rw [hyi, hyj, add_div, sub_div] at hy_le
    have hpos1 : 0 < ε / lamI i := div_pos hε (hlamI_pos i)
    have hpos2 : 0 < ε / lamI j := div_pos hε (hlamI_pos j)
    linarith
  -- Step B: Dissect each pyramid P i into 3 right sub-pyramids Q i m (m : Fin 3)
  refine dissection_of_pieces P hP_union hP_disj ?_
  intro i
  let f : Fin 3 → Fin 4 := i.succAbove
  have hf_ne (m : Fin 3) : f m ≠ i := Fin.succAbove_ne i m
  have hf_inj : Function.Injective f := Fin.succAbove_right_injective
  let ν (m : Fin 3) : ℝ := α (f m) (p i)
  have hν_pos (m : Fin 3) : 0 < ν m := hαp_pos i (f m) (hf_ne m)
  have hν_sum : ∑ m : Fin 3, ν m = 1 := by
    have h1 := (hα_repr (p i)).1
    rw [Fin.sum_univ_succAbove (fun j => α j (p i)) i, hαp_self i, zero_add] at h1
    exact h1
  have hp_repr : p i = ∑ m : Fin 3, ν m • v (f m) := by
    have h2 := (hα_repr (p i)).2
    rw [Fin.sum_univ_succAbove (fun j => α j (p i) • v j) i, hαp_self i, zero_smul, zero_add] at h2
    exact h2.symm
  let Q (m : Fin 3) : Set E3 :=
    convexHull ℝ ({I, p i, v (f (m.succAbove 0)), v (f (m.succAbove 1))} : Set E3)
  -- Coordinate functional c_m(x) = α (f m) x - (α i x / lamI i) * lamI (f m)
  let cF (m : Fin 3) (x : E3) : ℝ := α (f m) x - (α i x / lamI i) * lamI (f m)
  have hcF_I (m : Fin 3) : cF m I = 0 := by
    dsimp only [cF]
    rw [hαI, hαI, div_self (hlamI_pos i).ne', one_mul, sub_self]
  have hcF_p (m : Fin 3) : cF m (p i) = ν m := by
    dsimp only [cF, ν]
    rw [hαp_self i, zero_div, zero_mul, sub_zero]
  have hcF_v (m r : Fin 3) : cF m (v (f r)) = if r = m then 1 else 0 := by
    dsimp only [cF]
    have hαv (k q : Fin 4) : α k (v q) = if q = k then 1 else 0 := by
      have h1 : v q = ∑ t : Fin 4, (if t = q then (1 : ℝ) else 0) • v t := by simp
      rw [h1, hα_of_comb _ (by simp) k]
      by_cases h : k = q <;> simp [h, eq_comm]
    rw [hαv (f m) (f r), hαv i (f r), if_neg (hf_ne r), zero_div, zero_mul, sub_zero]
    have hiff : f r = f m ↔ r = m := hf_inj.eq_iff
    simp [hiff]
  have hcF_le (m : Fin 3) {x : E3} (hx : x ∈ Q m) (r : Fin 3) :
      cF m x / ν m ≤ cF r x / ν r := by
    dsimp only [Q] at hx
    rw [← range_vec4] at hx
    obtain ⟨w, hw0, hw1, rfl⟩ := convexHull_range_subset_sum _ hx
    have hα_comb (k : Fin 4) :
        α k (∑ s : Fin 4, w s • (![I, p i, v (f (m.succAbove 0)), v (f (m.succAbove 1))] : Fin 4 → E3) s) =
          ∑ s : Fin 4, w s * α k ((![I, p i, v (f (m.succAbove 0)), v (f (m.succAbove 1))] : Fin 4 → E3) s) := by
      dsimp only [α]
      have hsub : v (pick k) - ∑ s : Fin 4, w s • (![I, p i, v (f (m.succAbove 0)), v (f (m.succAbove 1))] : Fin 4 → E3) s =
          ∑ s : Fin 4, w s • (v (pick k) - (![I, p i, v (f (m.succAbove 0)), v (f (m.succAbove 1))] : Fin 4 → E3) s) := by
        have h1 : v (pick k) = ∑ s : Fin 4, w s • v (pick k) := by rw [← Finset.sum_smul, hw1, one_smul]
        conv_lhs => rw [h1]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro s _; rw [smul_sub]
      rw [hsub, sum_inner, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro s _; rw [real_inner_smul_left, mul_div_assoc]
    have hcF_comb (q : Fin 3) :
        cF q (∑ s : Fin 4, w s • (![I, p i, v (f (m.succAbove 0)), v (f (m.succAbove 1))] : Fin 4 → E3) s) =
          ∑ s : Fin 4, w s * cF q ((![I, p i, v (f (m.succAbove 0)), v (f (m.succAbove 1))] : Fin 4 → E3) s) := by
      dsimp only [cF]
      rw [hα_comb (f q), hα_comb i, Finset.sum_div, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s _; ring
    rw [hcF_comb m, hcF_comb r, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_le_sum
    intro s _
    fin_cases s
    · change w 0 * cF m I / ν m ≤ w 0 * cF r I / ν r
      simp [hcF_I]
    · change w 1 * cF m (p i) / ν m ≤ w 1 * cF r (p i) / ν r
      rw [hcF_p, hcF_p, mul_div_cancel_right₀ _ (hν_pos m).ne', mul_div_cancel_right₀ _ (hν_pos r).ne']
    · change w 2 * cF m (v (f (m.succAbove 0))) / ν m ≤ w 2 * cF r (v (f (m.succAbove 0))) / ν r
      rw [hcF_v, hcF_v, if_neg (Fin.succAbove_ne m 0), mul_zero, zero_div]
      apply div_nonneg (mul_nonneg (hw0 2) _) (hν_pos r).le
      split_ifs <;> norm_num
    · change w 3 * cF m (v (f (m.succAbove 1))) / ν m ≤ w 3 * cF r (v (f (m.succAbove 1))) / ν r
      rw [hcF_v, hcF_v, if_neg (Fin.succAbove_ne m 1), mul_zero, zero_div]
      apply div_nonneg (mul_nonneg (hw0 3) _) (hν_pos r).le
      split_ifs <;> norm_num
  have hQ_union : (⋃ m : Fin 3, Q m) = P i := by
    have hv_mem (r : Fin 3) : v (f r) ∈ P i := by
      fin_cases r
      · exact subset_convexHull ℝ _ (by change v (f 0) ∈ _; simp [f])
      · exact subset_convexHull ℝ _ (by change v (f 1) ∈ _; simp [f])
      · exact subset_convexHull ℝ _ (by change v (f 2) ∈ _; simp [f])
    apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun m => convexHull_min ?_ (convex_convexHull ℝ _)
      rintro z (rfl | rfl | rfl | rfl)
      · exact subset_convexHull ℝ _ (by simp)
      · dsimp only [P]; rw [← range_vec4, hp_repr]
        have hcomb : ∑ r : Fin 3, ν r • v (f r) =
            ∑ s : Fin 4, (![0, ν 0, ν 1, ν 2] : Fin 4 → ℝ) s •
              (![I, v (f 0), v (f 1), v (f 2)] : Fin 4 → E3) s := by
          rw [Fin.sum_univ_four, Fin.sum_univ_three]
          simp [add_assoc]
        rw [hcomb]
        refine sum_mem_convexHull_range _ ?_ ?_
        · intro s; fin_cases s <;> simp [(hν_pos 0).le, (hν_pos 1).le, (hν_pos 2).le]
        · rw [Fin.sum_univ_four]
          change 0 + ν 0 + ν 1 + ν 2 = 1
          rw [zero_add]
          rw [Fin.sum_univ_three] at hν_sum
          exact hν_sum
      · exact hv_mem (m.succAbove 0)
      · exact hv_mem (m.succAbove 1)
    · intro x hx
      dsimp only [P] at hx
      rw [← range_vec4] at hx
      obtain ⟨w, hw0, hw1, rfl⟩ := convexHull_range_subset_sum _ hx
      let c : Fin 3 → ℝ := ![w 1, w 2, w 3]
      obtain ⟨m₀, _, hm₀_min⟩ := Finset.exists_min_image Finset.univ (fun m : Fin 3 => c m / ν m) Finset.univ_nonempty
      refine Set.mem_iUnion.mpr ⟨m₀, ?_⟩
      dsimp only [Q]; rw [← range_vec4]
      let t : ℝ := c m₀ / ν m₀
      have ht0 : 0 ≤ t := div_nonneg (by fin_cases m₀ <;> simp [c, hw0 1, hw0 2, hw0 3]) (hν_pos m₀).le
      let μ : Fin 4 → ℝ :=
        ![w 0, t, c (m₀.succAbove 0) - t * ν (m₀.succAbove 0), c (m₀.succAbove 1) - t * ν (m₀.succAbove 1)]
      have hμ0 : ∀ s, 0 ≤ μ s := by
        intro s
        fin_cases s
        · exact hw0 0
        · exact ht0
        · change 0 ≤ c (m₀.succAbove 0) - t * ν (m₀.succAbove 0)
          have hle := hm₀_min (m₀.succAbove 0) (Finset.mem_univ _)
          have := (le_div_iff₀ (hν_pos (m₀.succAbove 0))).mp hle
          linarith
        · change 0 ≤ c (m₀.succAbove 1) - t * ν (m₀.succAbove 1)
          have hle := hm₀_min (m₀.succAbove 1) (Finset.mem_univ _)
          have := (le_div_iff₀ (hν_pos (m₀.succAbove 1))).mp hle
          linarith
      have htm0 : t * ν m₀ = c m₀ := div_mul_cancel₀ (c m₀) (hν_pos m₀).ne'
      have hμ1 : ∑ s : Fin 4, μ s = 1 := by
        rw [Fin.sum_univ_four]
        change w 0 + t + (c (m₀.succAbove 0) - t * ν (m₀.succAbove 0)) +
          (c (m₀.succAbove 1) - t * ν (m₀.succAbove 1)) = 1
        have hs1 := sum_fin3_succAbove m₀ c
        have hs2 := sum_fin3_succAbove m₀ ν
        rw [hν_sum] at hs2
        have hcw : ∑ r : Fin 3, c r = w 1 + w 2 + w 3 := by rw [Fin.sum_univ_three]; simp [c]
        rw [Fin.sum_univ_four] at hw1
        nlinarith
      have hcomb : ∑ s : Fin 4, μ s • (![I, p i, v (f (m₀.succAbove 0)), v (f (m₀.succAbove 1))] : Fin 4 → E3) s =
          ∑ s : Fin 4, w s • (![I, v (f 0), v (f 1), v (f 2)] : Fin 4 → E3) s := by
        rw [Fin.sum_univ_four, Fin.sum_univ_four]
        change w 0 • I + t • p i +
            (c (m₀.succAbove 0) - t * ν (m₀.succAbove 0)) • v (f (m₀.succAbove 0)) +
            (c (m₀.succAbove 1) - t * ν (m₀.succAbove 1)) • v (f (m₀.succAbove 1)) =
          w 0 • I + w 1 • v (f 0) + w 2 • v (f 1) + w 3 • v (f 2)
        rw [hp_repr, sum_fin3_succAbove m₀ (fun r => ν r • v (f r))]
        have hcv : ∑ r : Fin 3, c r • v (f r) = w 1 • v (f 0) + w 2 • v (f 1) + w 3 • v (f 2) := by
          rw [Fin.sum_univ_three]; simp [c]
        have hcv' := sum_fin3_succAbove m₀ (fun r => c r • v (f r))
        rw [hcv] at hcv'
        simp only [smul_add, smul_smul, sub_smul, htm0]
        rw [show w 0 • I + w 1 • v (f 0) + w 2 • v (f 1) + w 3 • v (f 2) =
          w 0 • I + (w 1 • v (f 0) + w 2 • v (f 1) + w 3 • v (f 2)) by abel, hcv']
        abel
      rw [← hcomb]
      exact sum_mem_convexHull_range _ hμ0 hμ1
  have hQ_disj : ∀ m₁ m₂ : Fin 3, m₁ ≠ m₂ → Disjoint (interior (Q m₁)) (interior (Q m₂)) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have h1 : cF m₁ x / ν m₁ ≤ cF m₂ x / ν m₂ := hcF_le m₁ (interior_subset hx1) m₂
    have h2 : cF m₂ x / ν m₂ ≤ cF m₁ x / ν m₁ := hcF_le m₂ (interior_subset hx2) m₁
    have heq : cF m₁ x / ν m₁ = cF m₂ x / ν m₂ := le_antisymm h1 h2
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx1
    have hfm_ne : f m₁ ≠ f m₂ := fun h => hne (hf_inj h)
    have hv_ne : v (f m₁) - v (f m₂) ≠ 0 := sub_ne_zero.mpr (fun h => hfm_ne (hv.injective h))
    have hv_pos : 0 < ‖v (f m₁) - v (f m₂)‖ := norm_pos_iff.mpr hv_ne
    let ε : ℝ := δ / (2 * ‖v (f m₁) - v (f m₂)‖)
    have hε : 0 < ε := by positivity
    let y : E3 := x + ε • (v (f m₁) - v (f m₂))
    have hy_mem : y ∈ Q m₁ := by
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have : y - x = ε • (v (f m₁) - v (f m₂)) := by dsimp only [y]; abel
      rw [this, norm_smul, Real.norm_of_nonneg hε.le]
      have : ε * ‖v (f m₁) - v (f m₂)‖ = δ / 2 := by dsimp only [ε]; field_simp [hv_pos.ne']
      linarith
    have hy_le : cF m₁ y / ν m₁ ≤ cF m₂ y / ν m₂ := hcF_le m₁ hy_mem m₂
    have hyi : α i y = α i x := by
      have := hα_add_sub x ε (f m₁) (f m₂) i
      simp [(hf_ne m₁).symm, (hf_ne m₂).symm] at this
      exact this
    have hy1 : cF m₁ y = cF m₁ x + ε := by
      dsimp only [cF]
      have := hα_add_sub x ε (f m₁) (f m₂) (f m₁)
      simp [hfm_ne] at this
      rw [hyi, this]
      ring
    have hy2 : cF m₂ y = cF m₂ x - ε := by
      dsimp only [cF]
      have := hα_add_sub x ε (f m₁) (f m₂) (f m₂)
      simp [hfm_ne.symm] at this
      rw [hyi, this]
      ring
    have hy_le' : cF m₁ x / ν m₁ + ε / ν m₁ ≤ cF m₂ x / ν m₂ - ε / ν m₂ := by
      rw [← add_div, ← sub_div, ← hy1, ← hy2]
      exact hy_le
    have hpos1 : 0 < ε / ν m₁ := div_pos hε (hν_pos m₁)
    have hpos2 : 0 < ε / ν m₂ := div_pos hε (hν_pos m₂)
    linarith
  refine dissection_of_pieces Q hQ_union hQ_disj ?_
  intro m
  have haff_m : AffineIndependent ℝ (![p i, v (f (m.succAbove 0)), v (f (m.succAbove 1))] : Fin 3 → E3) := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw_sum hw_comb
    rw [Finset.univ.weightedVSub_eq_linear_combination hw_sum, Fin.sum_univ_three] at hw_comb
    rw [Fin.sum_univ_three] at hw_sum
    change w 0 • p i + w 1 • v (f (m.succAbove 0)) + w 2 • v (f (m.succAbove 1)) = 0 at hw_comb
    have hw0 : w 0 = 0 := by
      have hinner := congrArg (fun z => inner ℝ z (n (f m))) hw_comb
      rw [inner_zero_left, inner_add_left, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left] at hinner
      have hsub_eq : w 0 * inner ℝ (v (pick (f m)) - p i) (n (f m)) +
          w 1 * inner ℝ (v (pick (f m)) - v (f (m.succAbove 0))) (n (f m)) +
          w 2 * inner ℝ (v (pick (f m)) - v (f (m.succAbove 1))) (n (f m)) = 0 := by
        simp only [inner_sub_left]
        linarith [show (w 0 + w 1 + w 2) * inner ℝ (v (pick (f m))) (n (f m)) = 0 by rw [hw_sum, zero_mul]]
      have hne0 : f (m.succAbove 0) ≠ f m := fun h => Fin.succAbove_ne m 0 (hf_inj h)
      have hne1 : f (m.succAbove 1) ≠ f m := fun h => Fin.succAbove_ne m 1 (hf_inj h)
      rw [horth_face (f m) (pick (f m)) (f (m.succAbove 0)) (hpick_ne (f m)) hne0,
        horth_face (f m) (pick (f m)) (f (m.succAbove 1)) (hpick_ne (f m)) hne1] at hsub_eq
      have hpos_m : 0 < inner ℝ (v (pick (f m)) - p i) (n (f m)) := by
        have h1 := hν_pos m
        dsimp only [ν, α] at h1
        exact (div_pos_iff_of_pos_right (hd_pos (f m))).mp h1
      nlinarith
    rw [hw0, zero_smul, zero_add] at hw_comb
    rw [hw0, zero_add] at hw_sum
    have hw1 : w 1 = 0 := by
      have h2 : w 2 = -w 1 := by linarith
      rw [h2, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hw_comb
      have hne : v (f (m.succAbove 0)) - v (f (m.succAbove 1)) ≠ 0 := by
        refine sub_ne_zero.mpr fun h => ?_
        have h1 := hf_inj (hv.injective h)
        exact (by decide : (0 : Fin 2) ≠ 1) (Fin.succAbove_right_injective h1)
      exact (smul_eq_zero.mp hw_comb).resolve_right hne
    have hw2 : w 2 = 0 := by linarith
    intro r
    fin_cases r <;> assumption
  exact dissect_right_subpyramid (hIp_ne i)
    (hIp_face_orth i (f (m.succAbove 0)) (hf_ne _))
    (hIp_face_orth i (f (m.succAbove 1)) (hf_ne _))
    haff_m

end OMA.P_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1.H2 := by
  intro v hv _ _
  exact OMA.P_wp_dissection_into_orthoschemes_is_it_possible_for_simplices_of_every_dimension_R1_H1_R1_H2.tetrahedron_orthoscheme_dissection v hv
