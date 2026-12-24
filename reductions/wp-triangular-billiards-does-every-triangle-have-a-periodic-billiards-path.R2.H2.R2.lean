import OMAReductions.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2
import Mathlib

/-!
# Obtuse triangular billiards: isosceles orbit, leg-swap symmetry and the 100° split

Target: every obtuse triangle normalized as `v 0 = 0`, `‖v 1‖ = 1`, `⟪v 1, v 2⟫ < 0` has a
periodic billiard path.

* **Isosceles case (`‖v 2‖ = 1`), proved here.** With `c = ⟪v 1, v 2⟫` and `a = (1 + c) / 2`,
  the base midpoint `M = (v 1 + v 2) / 2` and the feet `a • v 1`, `a • v 2` of the perpendiculars
  from `M` to the two legs form the period-4 orbit `M → a • v 1 → M → a • v 2 → M`.
  It meets each leg at a right angle and bounces at `M` off the base.
* **Leg-swap symmetry, proved here.** Exchanging `v 1` and `v 2` and rescaling by `‖v 2‖⁻¹`
  maps the case `‖v 2‖ > 1` onto the case `‖v 2‖ < 1`. The angle at the origin is unchanged.
* **What remains.** Only the strictly shorter second leg `‖v 2‖ < 1` is left, split at the
  obtuse angle `5π/9` (100°):
  `H1` is the range up to 100°, `H2` the range beyond 100°.
-/

namespace OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2_H2_R2

open OMA.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path
open OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2

private lemma reflectDir_neg (u w : Plane) : reflectDir (-u) w = reflectDir u w := by
  unfold reflectDir
  rw [inner_neg_right, inner_neg_neg, smul_neg]
  simp only [mul_neg, neg_div, neg_smul, neg_neg]

private lemma sideEnds_swap (v : Fin 3 → Plane) (j : Fin 3) :
    sideEnds (fun i => v (Equiv.swap (1 : Fin 3) 2 i)) j =
      ((sideEnds v (Equiv.swap (1 : Fin 3) 2 j)).2,
        (sideEnds v (Equiv.swap (1 : Fin 3) 2 j)).1) := by
  fin_cases j <;> rfl

private lemma path_of_swap {v : Fin 3 → Plane}
    (h : HasPeriodicBilliardPath (fun i => v (Equiv.swap (1 : Fin 3) 2 i))) :
    HasPeriodicBilliardPath v := by
  rcases h with ⟨k, q, s, hk, hper, hseg, hne, hrefl⟩
  refine ⟨k, q, fun i => Equiv.swap (1 : Fin 3) 2 (s i), hk, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hper i).1, congrArg (Equiv.swap (1 : Fin 3) 2) (hper i).2⟩
  · intro i
    have h := hseg i
    rw [sideEnds_swap] at h
    rwa [openSegment_symm] at h
  · intro i heq
    exact hne i ((Equiv.swap (1 : Fin 3) 2).injective heq)
  · intro i
    obtain ⟨t, ht, hd⟩ := hrefl i
    refine ⟨t, ht, ?_⟩
    rw [sideEnds_swap] at hd
    rw [hd]
    congr 1
    rw [← reflectDir_neg, neg_sub]

private lemma refl_of (u w z : Plane) (κ : ℝ) (hu : inner ℝ u u ≠ (0 : ℝ))
    (hk : 2 * inner ℝ w u = κ * inner ℝ u u) (hz : z = κ • u - w) :
    ∃ t : ℝ, 0 < t ∧ z = t • reflectDir u w := by
  refine ⟨1, one_pos, ?_⟩
  have hκ : 2 * inner ℝ w u / inner ℝ u u = κ := by
    rw [hk, mul_div_assoc, div_self hu, mul_one]
  rw [one_smul, reflectDir, hκ, hz]

private lemma finite_orbit {k : ℕ} [NeZero k] (hk : 0 < k) (v : Fin 3 → Plane)
    (p : Fin k → Plane) (s : Fin k → Fin 3)
    (hm : ∀ i, p i ∈ openSegment ℝ (sideEnds v (s i)).1 (sideEnds v (s i)).2)
    (hn : ∀ i, s (i + 1) ≠ s i)
    (hr : ∀ i, ∃ t : ℝ, 0 < t ∧
      p (i + 2) - p (i + 1) = t • reflectDir
        ((sideEnds v (s (i + 1))).2 - (sideEnds v (s (i + 1))).1)
        (p (i + 1) - p i)) : HasPeriodicBilliardPath v := by
  let index : ℕ → Fin k := fun i => ⟨i % k, Nat.mod_lt _ hk⟩
  have shift (i j : ℕ) : index (i + j) = index i + index j := by
    apply Fin.ext
    simp only [index, Fin.val_add]
    exact Nat.add_mod i j k
  have one : index 1 = 1 := rfl
  have two : index 2 = 2 := rfl
  have period (i : ℕ) : index (i + k) = index i := by
    apply Fin.ext
    simp [index]
  refine ⟨k, p ∘ index, s ∘ index, hk, ?_, fun i => hm _, ?_, ?_⟩
  · intro i
    simp [period]
  · intro i
    simpa only [Function.comp_apply, shift i 1, one] using hn (index i)
  · intro i
    simpa only [Function.comp_apply, shift i 1, shift i 2, one, two] using hr (index i)

private lemma neg_one_lt_inner {v : Fin 3 → Plane} (hv : AffineIndependent ℝ v)
    (h0 : v 0 = 0) (h1 : ‖v 1‖ = 1) (h2 : ‖v 2‖ = 1) :
    -1 < inner ℝ (v 1) (v 2) := by
  have hcs : -1 ≤ inner ℝ (v 1) (v 2) := by
    have := abs_real_inner_le_norm (v 1) (v 2)
    rw [h1, h2, mul_one] at this
    exact (abs_le.mp this).1
  rcases hcs.lt_or_eq with hlt | heq
  · exact hlt
  exfalso
  have hsq : ‖v 1 + v 2‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, h1, h2, ← heq]
    norm_num
  have hsum : v 2 = -v 1 := by
    have : v 1 + v 2 = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
      exact norm_eq_zero.mp this
    exact eq_neg_of_add_eq_zero_right this
  have hvv : v = ![v 0, v 1, v 2] := by
    funext i
    fin_cases i <;> rfl
  rw [hvv, affineIndependent_iff_not_collinear_set] at hv
  apply hv
  rw [collinear_iff_of_mem (p₀ := (0 : Plane)) (by simp [h0])]
  refine ⟨v 1, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with hp | hp | hp
  · exact ⟨0, by rw [hp, h0]; simp⟩
  · exact ⟨1, by rw [hp]; simp⟩
  · exact ⟨-1, by rw [hp, hsum]; simp⟩

/-- Period-4 orbit in an isosceles triangle with apex at the origin and unit legs. -/
private lemma iso_path {v : Fin 3 → Plane} (hv : AffineIndependent ℝ v)
    (h0 : v 0 = 0) (h1 : ‖v 1‖ = 1) (h2 : ‖v 2‖ = 1) (hneg : inner ℝ (v 1) (v 2) < 0) :
    HasPeriodicBilliardPath v := by
  set c : ℝ := inner ℝ (v 1) (v 2) with hc
  have hcl : -1 < c := neg_one_lt_inner hv h0 h1 h2
  have h11 : inner ℝ (v 1) (v 1) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, h1]; norm_num
  have h22 : inner ℝ (v 2) (v 2) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, h2]; norm_num
  have h21 : inner ℝ (v 2) (v 1) = c := real_inner_comm (v 1) (v 2)
  set a : ℝ := (1 + c) / 2 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  have ha1 : a < 1 := by rw [ha]; linarith
  let M : Plane := (1 / 2 : ℝ) • v 1 + (1 / 2 : ℝ) • v 2
  let F1 : Plane := a • v 1
  let F2 : Plane := a • v 2
  let p : Fin 4 → Plane := ![M, F1, M, F2]
  let s : Fin 4 → Fin 3 := ![0, 2, 0, 1]
  have se0 : sideEnds v 0 = (v 1, v 2) := rfl
  have se1 : sideEnds v 1 = (v 2, v 0) := rfl
  have se2 : sideEnds v 2 = (v 0, v 1) := rfl
  have hM : M ∈ openSegment ℝ (v 1) (v 2) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hF1 : F1 ∈ openSegment ℝ (v 0) (v 1) :=
    ⟨1 - a, a, by linarith, ha0, by ring, by rw [h0]; simp [F1]⟩
  have hF2 : F2 ∈ openSegment ℝ (v 2) (v 0) :=
    ⟨a, 1 - a, ha0, by linarith, by ring, by rw [h0]; simp [F2]⟩
  have huu : inner ℝ (v 2 - v 1) (v 2 - v 1) ≠ (0 : ℝ) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, h11, h22, h21, ← hc]
    intro h
    have : c < 0 := hneg
    linarith
  refine finite_orbit (k := 4) (by norm_num) v p s ?_ ?_ ?_
  · intro i
    fin_cases i
    · simpa [p, s, se0] using hM
    · simpa [p, s, se2] using hF1
    · simpa [p, s, se0] using hM
    · simpa [p, s, se1] using hF2
  · intro i
    fin_cases i <;> simp [s]
  · intro i
    fin_cases i
    · -- bounce at `F1` on the leg `[v 0, v 1]`
      show ∃ t : ℝ, 0 < t ∧ p 2 - p 1 = t • reflectDir
        ((sideEnds v (s 1)).2 - (sideEnds v (s 1)).1) (p 1 - p 0)
      simp only [p, s, se2, h0, sub_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
        Matrix.head_cons, Matrix.tail_cons]
      refine refl_of _ _ _ 0 (by rw [h11]; norm_num) ?_ ?_
      · simp only [M, F1, inner_sub_left, inner_add_left, real_inner_smul_left, h11, h21]
        rw [ha]; ring
      · simp only [M, F1]; module
    · -- bounce at `M` on the base, coming from `F1`
      show ∃ t : ℝ, 0 < t ∧ p 3 - p 2 = t • reflectDir
        ((sideEnds v (s 2)).2 - (sideEnds v (s 2)).1) (p 2 - p 1)
      simp only [p, s, se0,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      refine refl_of _ _ _ a huu ?_ ?_
      · simp only [M, F1, inner_sub_left, inner_sub_right, inner_add_left,
          real_inner_smul_left, h11, h22, h21, ← hc]
        rw [ha]; ring
      · simp only [M, F1, F2]; module
    · -- bounce at `F2` on the leg `[v 2, v 0]`
      show ∃ t : ℝ, 0 < t ∧ p 0 - p 3 = t • reflectDir
        ((sideEnds v (s 3)).2 - (sideEnds v (s 3)).1) (p 3 - p 2)
      simp only [p, s, se1, h0, zero_sub,
        Matrix.cons_val_two, Matrix.cons_val_zero,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      refine refl_of _ _ _ 0 (by rw [inner_neg_neg, h22]; norm_num) ?_ ?_
      · simp only [M, F2, inner_neg_right, inner_sub_left, inner_add_left,
          real_inner_smul_left, h22, ← hc]
        rw [ha]; ring
      · simp only [M, F2]; module
    · -- bounce at `M` on the base, coming from `F2`
      show ∃ t : ℝ, 0 < t ∧ p 1 - p 0 = t • reflectDir
        ((sideEnds v (s 0)).2 - (sideEnds v (s 0)).1) (p 0 - p 3)
      simp only [p, s, se0,
        Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      refine refl_of _ _ _ (-a) huu ?_ ?_
      · simp only [M, F2, inner_sub_left, inner_sub_right, inner_add_left,
          real_inner_smul_left, h11, h22, h21, ← hc]
        rw [ha]; ring
      · simp only [M, F1, F2]; module

/-- Obtuse triangles with the second leg strictly shorter than the first and obtuse angle at
most `5π/9` (100°) have a periodic billiard path. -/
def H1 : Prop :=
  ∀ v : Fin 3 → Plane, AffineIndependent ℝ v →
    v 0 = 0 → ‖v 1‖ = 1 → ‖v 2‖ < 1 → inner ℝ (v 1) (v 2) < 0 →
    InnerProductGeometry.angle (v 1) (v 2) ≤ 5 * Real.pi / 9 →
    HasPeriodicBilliardPath v

/-- Obtuse triangles with the second leg strictly shorter than the first and obtuse angle
larger than `5π/9` (100°) have a periodic billiard path. -/
def H2 : Prop :=
  ∀ v : Fin 3 → Plane, AffineIndependent ℝ v →
    v 0 = 0 → ‖v 1‖ = 1 → ‖v 2‖ < 1 → inner ℝ (v 1) (v 2) < 0 →
    5 * Real.pi / 9 < InnerProductGeometry.angle (v 1) (v 2) →
    HasPeriodicBilliardPath v

/-- Both legs shorter-than-or-equal: the strict case is `H1`/`H2`, equality is the isosceles
orbit. -/
theorem short_leg (h1 : H1) (h2 : H2) {v : Fin 3 → Plane} (hv : AffineIndependent ℝ v)
    (h0 : v 0 = 0) (hn1 : ‖v 1‖ = 1) (hn2 : ‖v 2‖ ≤ 1) (hneg : inner ℝ (v 1) (v 2) < 0) :
    HasPeriodicBilliardPath v := by
  rcases hn2.lt_or_eq with hlt | heq
  · by_cases hang : InnerProductGeometry.angle (v 1) (v 2) ≤ 5 * Real.pi / 9
    · exact h1 v hv h0 hn1 hlt hneg hang
    · exact h2 v hv h0 hn1 hlt hneg (lt_of_not_ge hang)
  · exact iso_path hv h0 hn1 heq hneg

theorem main : H1 → H2 →
    OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2.H2 := by
  intro h1 h2 v hv h0 hn1 hneg
  rcases le_or_gt ‖v 2‖ 1 with hle | hgt
  · exact short_leg h1 h2 hv h0 hn1 hle hneg
  · -- swap the legs and rescale the new first leg to unit length
    have hpos : 0 < ‖v 2‖ := lt_trans one_pos hgt
    set r : ℝ := ‖v 2‖⁻¹ with hr
    have hr0 : 0 < r := inv_pos.mpr hpos
    let u : Fin 3 → Plane := fun i => v (Equiv.swap (1 : Fin 3) 2 i)
    have hu : AffineIndependent ℝ u :=
      (affineIndependent_equiv (Equiv.swap (1 : Fin 3) 2)).mpr hv
    have hu0 : u 0 = v 0 := rfl
    have hu1 : u 1 = v 2 := rfl
    have hu2 : u 2 = v 1 := rfl
    let w : Fin 3 → Plane := fun i => r • u i
    have hw : AffineIndependent ℝ w := affineIndependent_smul_of_ne_zero hu hr0.ne'
    have hw0 : w 0 = 0 := by simp [w, hu0, h0]
    have hw1 : ‖w 1‖ = 1 := by
      simp only [w, hu1, norm_smul, Real.norm_eq_abs, abs_of_pos hr0]
      rw [hr]
      exact inv_mul_cancel₀ hpos.ne'
    have hw2 : ‖w 2‖ ≤ 1 := by
      simp only [w, hu2, norm_smul, Real.norm_eq_abs, abs_of_pos hr0, hn1, mul_one]
      rw [hr]
      exact inv_le_one_of_one_le₀ hgt.le
    have hwneg : inner ℝ (w 1) (w 2) < 0 := by
      simp only [w, hu1, hu2, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_comm]
      exact mul_neg_of_pos_of_neg hr0 (mul_neg_of_pos_of_neg hr0 hneg)
    have hpw : HasPeriodicBilliardPath w := short_leg h1 h2 hw hw0 hw1 hw2 hwneg
    exact path_of_swap (hasPeriodicBilliardPath_of_smul hr0 hpw)

end OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R2_H2_R2
