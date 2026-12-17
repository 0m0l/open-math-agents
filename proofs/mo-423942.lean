/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @davidNbreslauer (upstream commit ab48d4a9ba0d6f0afd2b363a66cbe19074bd7f6b).
Proof from @bufoproover (PR #196544, commit 70368a6db1fb17afa28717322311a86cb9c3cdcb).
Source: https://github.com/bufoproover/open-math-agents/blob/70368a6db1fb17afa28717322311a86cb9c3cdcb/proofs/mo-423942.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_423942

open Affine EuclideanGeometry Set Metric
open scoped RealInnerProductSpace
namespace OMA.S_mo_423942
abbrev Tri := Triangle ℝ Plane
noncomputable abbrev rho : ℝ := 499/1000
def Ready (t : Tri) : Prop := t.inradius = rho ∧ t.circumradius = 1

noncomputable def basisT (t : Tri) : AffineBasis (Fin 3) ℝ Plane :=
  ⟨t.points, t.independent, t.span_eq_top (by simp [Plane])⟩
noncomputable abbrev bc (t : Tri) := (basisT t).coord
lemma sum_coordT (t : Tri) (x : Plane) : ∑ i, bc t i x = 1 := (basisT t).sum_coord_apply_eq_one x
lemma affine_sumT (t : Tri) (f : Plane →ᵃ[ℝ] ℝ) (x : Plane) :
    f x = ∑ i, bc t i x * f (t.points i) := by
  conv_lhs => rw [← (basisT t).affineCombination_coord_eq_self x]
  rw [Finset.map_affineCombination _ _ _ (sum_coordT t x), Finset.affineCombination_eq_linear_combination _ _ _ (sum_coordT t x)]
  rfl
lemma signed_scale (t : Tri) (i : Fin 3) (x : Plane) : t.signedInfDist i x = bc t i x * t.signedInfDist i (t.points i) := by
  have h := affine_sumT t (t.signedInfDist i).toAffineMap x
  change t.signedInfDist i x = ∑ j, bc t j x * t.signedInfDist i (t.points j) at h
  rw [Finset.sum_eq_single i] at h
  · exact h
  · intro j _ hj; rw [t.signedInfDist_apply_of_ne hj,mul_zero]
  · simp
lemma closed_iff_coord (t : Tri) (x : Plane) : x ∈ t.closedInterior ↔ ∀ i, 0 ≤ bc t i x := by
  have heq : Finset.univ.affineCombination ℝ t.points (fun i => bc t i x) = x := (basisT t).affineCombination_coord_eq_self x
  have h := Simplex.affineCombination_mem_closedInterior_iff (s := t) (sum_coordT t x)
  rw [heq] at h
  rw [h]
  constructor
  · intro h i; exact (h i).1
  · intro h i
    refine ⟨h i, ?_⟩
    rw [← sum_coordT t x]
    exact Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)
lemma inside_le {t : Tri} {p : Plane} (h : p ∈ t.closedInterior) : ∀ i, 0 ≤ bc t i p := (closed_iff_coord _ _).mp h
lemma coord_int (t : Tri) (x : Plane) : x ∈ interior t.closedInterior ↔ ∀ i, 0 < bc t i x := by
  rw [← t.convexHull_eq_closedInterior]
  exact Set.ext_iff.mp (basisT t).interior_convexHull x
lemma interior_bridge (t : Tri) (x : Plane) (hx : x ∈ interior t.closedInterior) : x ∈ t.interior := by
  have heq : Finset.univ.affineCombination ℝ t.points (fun i => bc t i x) = x := (basisT t).affineCombination_coord_eq_self x
  have h := Simplex.affineCombination_mem_interior_iff (s := t) (sum_coordT t x)
  rw [heq] at h
  apply h.mpr
  intro i
  have hp := (coord_int t x).mp hx
  refine ⟨hp i, ?_⟩
  obtain ⟨j, hj⟩ := exists_ne i
  rw [← sum_coordT t x]
  exact Finset.single_lt_sum hj (Finset.mem_univ i) (Finset.mem_univ j) (hp j) (fun k _ _ => (hp k).le)
lemma congruent_motion (t u : Tri) (h : Congruent t.points u.points) :
    ∃ f : Plane ≃ᵢ Plane, f '' t.closedInterior = u.closedInterior := by
  let F (s v : Tri) (x : Plane) := Finset.univ.affineCombination ℝ v.points (fun i => bc s i x)
  have H (s v : Tri) (x : Plane) (i : Fin 3) : bc v i (F s v x) = bc s i x :=
    (basisT v).coord_apply_combination_of_mem (Finset.mem_univ i) (sum_coordT s x)
  have inv (s v : Tri) (x : Plane) : F v s (F s v x) = x := by
    apply (basisT s).ext_elem
    intro i
    exact (H v s _ i).trans (H s v _ i)
  have hiso : Isometry (F t u) := by
    apply Isometry.of_dist_eq
    intro x y
    have h1 := EuclideanGeometry.dist_affineCombination t.points (sum_coordT t x) (sum_coordT t y)
    have h2 := EuclideanGeometry.dist_affineCombination u.points (sum_coordT t x) (sum_coordT t y)
    simp_rw [← h.dist_eq] at h2
    rw [show Finset.univ.affineCombination ℝ t.points (fun i => bc t i x) = x from (basisT t).affineCombination_coord_eq_self x,
      show Finset.univ.affineCombination ℝ t.points (fun i => bc t i y) = y from (basisT t).affineCombination_coord_eq_self y] at h1
    change dist (F t u x) (F t u y) * dist (F t u x) (F t u y) = _ at h2
    nlinarith only [h1, h2, dist_nonneg (x := F t u x) (y := F t u y), dist_nonneg (x := x) (y := y)]
  let f : Plane ≃ᵢ Plane := ⟨⟨F t u, F u t, inv t u, inv u t⟩, hiso⟩
  refine ⟨f, Set.ext (fun x => ?_)⟩
  constructor
  · rintro ⟨y,hy,rfl⟩
    apply (closed_iff_coord _ _).mpr
    intro i
    change 0 ≤ bc u i (F t u y)
    rw [H]
    exact (closed_iff_coord _ _).mp hy i
  · intro hx
    refine ⟨F u t x, (closed_iff_coord _ _).mpr (fun i => ?_), inv u t x⟩
    rw [H]
    exact (closed_iff_coord _ _).mp hx i
@[simp] lemma bc_self (t : Tri) (i : Fin 3) : bc t i (t.points i) = 1 := (basisT t).coord_apply_eq i
lemma bc_other (t : Tri) {i j : Fin 3} (h : j ≠ i) : bc t i (t.points j) = 0 := (basisT t).coord_apply_ne h.symm
lemma aff_lin (f : Plane →ᵃ[ℝ] ℝ) (a b : Plane) (s : ℝ) : f (AffineMap.lineMap a b s) = (1-s) * f a + s * f b := by
  rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
lemma aff_line_dist (a b : Plane) (s : ℝ) : dist (AffineMap.lineMap a b s) a = |s| * dist a b := by
  rw [AffineMap.lineMap_apply_module',dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs, dist_comm a b,dist_eq_norm]
lemma triple_all {i j k l : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : l = i ∨ l = j ∨ l = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all
lemma third_exists {i j : Fin 3} (hij : i ≠ j) : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> first | contradiction | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
lemma sum_three (w : Fin 3 → ℝ) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ∑ l, w l = w i + w j + w k := by
  have h : (Finset.univ : Finset (Fin 3)) = {i,j,k} := by
    ext l; simp [triple_all (l := l) hij hik hjk]
  rw [h, Finset.sum_insert (by simp [hij,hik]), Finset.sum_pair hjk]
  ring
lemma side_param (t : Tri) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : Plane}
    (hx : bc t k x = 0) : x = AffineMap.lineMap (t.points i) (t.points j) (bc t j x) := by
  apply (basisT t).ext_elem
  intro l
  rw [aff_lin]
  rcases triple_all (l := l) hij hik hjk with h|h|h <;> subst l
  · rw [bc_self, bc_other t hij.symm, mul_zero, add_zero, mul_one]
    have h := sum_coordT t x
    rw [sum_three _ hij hik hjk, hx] at h
    linarith only [h]
  · rw [bc_self, bc_other t hij, mul_zero, zero_add, mul_one]
  · rw [bc_other t hik, bc_other t hjk, hx, mul_zero, mul_zero, add_zero]

noncomputable def delta (a b c : Plane) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
lemma delta_cycle (a b c : Plane) : delta b c a = delta a b c := by unfold delta; ring
lemma norm_xy (x : Plane) : ‖x‖^2 = (x 0)^2 + (x 1)^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
lemma coords_inner (x y : Plane) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
lemma metric_sq (a b : Plane) : dist a b ^ 2 = (a 0 - b 0)^2 + (a 1 - b 1)^2 := by
  rw [dist_eq_norm, norm_xy]; rfl
lemma lineproj (a b c : Plane) [Nonempty (line[ℝ, a, b])] :
    let q : Plane := orthogonalProjection (line[ℝ, a, b]) c
    ∃ k : ℝ, q = a + k • (b-a) ∧ ⟪c-q, b-a⟫ = 0 := by
  dsimp only
  let q : Plane := orthogonalProjection (line[ℝ, a,b]) c
  change ∃ k : ℝ, q = a + k • (b-a) ∧ ⟪c-q, b-a⟫ = 0
  have hmem : q ∈ line[ℝ, a,b] := (orthogonalProjection (line[ℝ, a,b]) c).property
  obtain ⟨k, hk⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
  refine ⟨k, ?_, ?_⟩
  · rw [← hk, AffineMap.lineMap_apply]
    simp [add_comm]
  · exact (line[ℝ, a,b]).direction.inner_left_of_mem_orthogonal
      (AffineSubspace.vsub_mem_direction (right_mem_affineSpan_pair ℝ a b) (left_mem_affineSpan_pair ℝ a b))
      (vsub_orthogonalProjection_mem_direction_orthogonal _ _)
lemma height_mul_side (a b c : Plane) [Nonempty (line[ℝ, a, b])] :
    ‖c - (orthogonalProjection (line[ℝ, a,b]) c : Plane)‖ * dist a b = |delta a b c| := by
  obtain ⟨k, hk, ho⟩ := lineproj a b c
  let q : Plane := orthogonalProjection (line[ℝ, a,b]) c
  change ‖c-q‖ * dist a b = _
  change q = a + k • (b-a) at hk
  change ⟪c-q,b-a⟫ = 0 at ho
  have hdet : (b-a) 0*(c-q) 1-(b-a) 1*(c-q) 0 = delta a b c := by rw [hk]; simp [delta]; ring
  have hsq : (‖c-q‖ * dist a b)^2 = |delta a b c|^2 := by
    rw [sq_abs, ← hdet, mul_pow, dist_comm a b, dist_eq_norm, norm_xy, norm_xy]
    rw [coords_inner] at ho
    simp at ho ⊢
    linear_combination ho * ((c 0 - q 0) * (b 0 - a 0) + (c 1 - q 1) * (b 1 - a 1))
  nlinarith [mul_nonneg (norm_nonneg (c-q)) (dist_nonneg (x := a) (y := b)), abs_nonneg (delta a b c)]
noncomputable def side (t : Tri) (i : Fin 3) : ℝ := dist (t.points (i+1)) (t.points (i+2))
lemma face_line (t : Tri) (i : Fin 3) : t.points '' {i}ᶜ = {t.points (i+1), t.points (i+2)} := by
  have h : ({i}ᶜ : Set (Fin 3)) = {i+1,i+2} := by
    ext j; fin_cases i <;> fin_cases j <;> decide
  rw [h, image_insert_eq, image_singleton]
lemma inrad_det (t : Tri) (i : Fin 3) :
    t.inradius * side t i = bc t i t.incenter * |delta (t.points 0) (t.points 1) (t.points 2)| := by
  have h := signed_scale t i t.incenter
  rw [t.signedInfDist_incenter] at h
  have hs : t.signedInfDist i (t.points i) * side t i = |delta (t.points 0) (t.points 1) (t.points 2)| := by
    unfold Simplex.signedInfDist
    rw [AffineSubspace.signedInfDist_apply_self]
    unfold side
    have aux (S : AffineSubspace ℝ Plane) (hS : S = line[ℝ, t.points (i+1), t.points (i+2)]) [Nonempty S] :
        ‖t.points i - (orthogonalProjection S (t.points i) : Plane)‖ * dist (t.points (i+1)) (t.points (i+2)) = |delta (t.points (i+1)) (t.points (i+2)) (t.points i)| := by
      subst S
      exact height_mul_side _ _ _
    have hh := aux _ (congrArg (affineSpan ℝ) (face_line t i))
    change ‖t.points i - (orthogonalProjection (affineSpan ℝ (t.points '' {i}ᶜ)) (t.points i) : Plane)‖ * dist (t.points (i+1)) (t.points (i+2)) = _
    rw [hh]
    congr 1
    fin_cases i
    · exact delta_cycle (t.points 0) (t.points 1) (t.points 2)
    · exact (delta_cycle (t.points 1) (t.points 2) (t.points 0)).trans (delta_cycle (t.points 0) (t.points 1) (t.points 2))
    · rfl
  rw [h, mul_assoc, hs]
lemma inrad_area (t : Tri) :
    t.inradius * (side t 0 + side t 1 + side t 2) = |delta (t.points 0) (t.points 1) (t.points 2)| := by
  have h := sum_coordT t t.incenter
  rw [Fin.sum_univ_three] at h
  linear_combination inrad_det t 0 + inrad_det t 1 + inrad_det t 2 + |delta (t.points 0) (t.points 1) (t.points 2)| * h
lemma circum_alg (a b c o : Plane) (R : ℝ) (ha : dist a o = R) (hb : dist b o = R) (hc : dist c o = R) :
    (2*R*|delta a b c|)^2 = (dist a b * dist b c * dist c a)^2 := by
  let U := (b 0 - a 0)^2 + (b 1 - a 1)^2
  let V := (c 0 - a 0)^2 + (c 1 - a 1)^2
  let W := (b 0 - a 0)*(c 0 - a 0) + (b 1 - a 1)*(c 1 - a 1)
  let X := 2*((b 0 - a 0)*(o 0 - a 0) + (b 1 - a 1)*(o 1 - a 1))
  let Y := 2*((c 0 - a 0)*(o 0 - a 0) + (c 1 - a 1)*(o 1 - a 1))
  have h0 : (o 0 - a 0)^2 + (o 1 - a 1)^2 = R^2 := by rw [← metric_sq, dist_comm, ha]
  have h1 : (b 0 - o 0)^2 + (b 1 - o 1)^2 = R^2 := by rw [← metric_sq,hb]
  have h2 : (c 0 - o 0)^2 + (c 1 - o 1)^2 = R^2 := by rw [← metric_sq,hc]
  have hX : X = U := by dsimp [X,U]; linear_combination h0-h1
  have hY : Y = V := by dsimp [Y,V]; linear_combination h0-h2
  have hG : 4 * ((o 0 - a 0)^2 + (o 1 - a 1)^2)*delta a b c^2 = X^2*V+Y^2*U-2*X*Y*W := by
    simp only [delta, X, Y, U, V, W]; ring
  have hbc : dist b c ^ 2 = U + V - 2*W := by rw [metric_sq]; dsimp [U,V,W]; ring
  rw [h0,hX,hY] at hG
  rw [mul_pow,mul_pow,sq_abs,mul_pow,mul_pow,dist_comm a b, metric_sq b a, hbc, metric_sq c a]
  change 2^2 * R^2 * delta a b c^2 = U * (U+V-2*W) * V
  linear_combination hG
lemma heron_det (a b c : Plane) :
    let A := dist b c
    let B := dist c a
    let C := dist a b
    4*delta a b c^2 = (A+B+C)*(-A+B+C)*(A-B+C)*(A+B-C) := by
  dsimp only
  have h : 4*delta a b c^2 = 4*(dist c a)^2*(dist a b)^2 - ((dist c a)^2+(dist a b)^2-(dist b c)^2)^2 := by
    rw [dist_comm a b]
    simp only [metric_sq, delta]; ring
  rw [h]; ring
lemma triangle_formula (t : Tri) (ht : Ready t) :
    let a := side t 0; let b := side t 1; let c := side t 2
    a*b*c = 2*rho*(a+b+c) ∧ 4*(rho*(a+b+c))^2 = (a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c) := by
  have h1 := inrad_area t
  rw [ht.1] at h1
  have h2 := circum_alg (t.points 0) (t.points 1) (t.points 2) t.circumcenter t.circumradius
    (t.dist_circumcenter_eq_circumradius 0) (t.dist_circumcenter_eq_circumradius 1) (t.dist_circumcenter_eq_circumradius 2)
  rw [ht.2, ← h1] at h2
  have he : 2 * 1 * (rho * (side t 0 + side t 1 + side t 2)) = side t 2 * side t 0 * side t 1 := by
    change (2 * 1 * (rho * (side t 0 + side t 1 + side t 2)))^2 = (side t 2 * side t 0 * side t 1)^2 at h2
    apply (sq_eq_sq_iff_abs_eq_abs ..).mp at h2
    rw [abs_of_nonneg, abs_of_nonneg] at h2
    · exact h2
    · unfold side; positivity
    · unfold side rho; positivity
  constructor
  · linear_combination -he
  · have hf := heron_det (t.points 0) (t.points 1) (t.points 2)
    dsimp only at hf
    rw [← sq_abs, ← h1] at hf
    exact hf

lemma side_pos (t : Tri) (i : Fin 3) : 0 < side t i := by
  apply dist_pos.mpr
  apply t.independent.injective.ne
  fin_cases i <;> decide
lemma side_le (t : Tri) (h : Ready t) (i : Fin 3) : side t i ≤ 2 := by
  unfold side
  have hh := dist_triangle (t.points (i+1)) t.circumcenter (t.points (i+2))
  rw [t.dist_circumcenter_eq_circumradius, t.dist_circumcenter_eq_circumradius', h.2] at hh
  linarith
lemma ratios (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : 499 * ((x+y)*(y+z)*(z+x)) = 4000*x*y*z) : x < (4/3)*y := by
  by_contra! hn
  have h1 : x - 3/4*y ≥ 0 := by linarith
  have h2 := mul_nonneg (sub_nonneg.mpr hn) h1
  have h3 : 0 ≤ z * ((x-y)^2-x*y/12) := by
    apply mul_nonneg hz.le
    nlinarith only [h2]
  have h4 := mul_nonneg hx.le (sq_nonneg (y-z))
  have h5 := mul_nonneg hy.le (sq_nonneg (z-x))
  nlinarith only [h, h3, h4, h5, mul_pos (mul_pos hx hy) hz]
lemma tanlong (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (h : 499 * ((x+y)*(y+z)*(z+x)) = 4000*x*y*z) : y*z < x*(x+y+z) := by
  have h1 := ratios z x y hz hx hy (by linear_combination h)
  have h2 := ratios y x z hy hx hz (by linear_combination h)
  have h3 : y < 3*(x+z) := by linarith
  have h4 := mul_lt_mul_of_pos_right h1 hy
  have h5 := mul_lt_mul_of_pos_left h3 hx
  nlinarith only [h4,h5]
lemma side_lower (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hb2 : b ≤ 2) (hc2 : c ≤ 2)
    (hr : a*b*c = 499/500 * (a+b+c)) : 1 < a := by
  by_contra! han
  have hbc : b*c ≤ b+c := by
    nlinarith only [mul_nonneg hb.le (sub_nonneg.mpr hc2), mul_nonneg hc.le (sub_nonneg.mpr hb2)]
  have hbc4 : b*c ≤ 4 := by nlinarith only [mul_le_mul hb2 hc2 hc.le (by norm_num : (0:ℝ) ≤ 2)]
  have hrel : 499/500*a ≤ (a-499/500)*(b*c) := by nlinarith only [hbc,hr]
  have ha' : 0 ≤ a-499/500 := by
    by_contra! hh
    nlinarith only [hrel, ha, mul_neg_of_neg_of_pos hh (mul_pos hb hc)]
  nlinarith only [mul_nonneg ha' (sub_nonneg.mpr hbc4), hrel, han]
lemma shape_parameter (a b c r : ℝ) (x : ℝ) (hx : x = (b+c-a)/2)
    (hr : a*b*c = 4*r*(a+x))
    (hH : r^2*(a+x) = x*(b-x)*(c-x)) (ha : 0 < a) (hx0 : 0 < x) :
    a*(x^2+r^2) = 4*r*x := by
  have h1 : a*x*(a+x)*x + a*(r^2*(a+x)) = 4*r*(a+x)*x := by
    linear_combination (a*x*x)*(2*hx) + a*hH + x*hr
  have h2 : 0 < a+x := by positivity
  apply mul_right_cancel₀ h2.ne'
  linear_combination h1
lemma unique_parameter (a r x x' : ℝ) (ha : 0 < a) (hx : r < x) (hx' : r < x') (hr : 0 < r)
    (h : a*(x^2+r^2) = 4*r*x) (h' : a*(x'^2+r^2) = 4*r*x') : x = x' := by
  have hh : (a*(x*x'-r^2)) * (x-x') = 0 := by linear_combination x'*h - x*h'
  have hp : 0 < x*x'-r^2 := by
    have := mul_lt_mul hx hx'.le hr (by linarith : 0 ≤ x)
    nlinarith only [this]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (mul_pos ha hp).ne')
lemma sum_prod_pair (b c b' c' : ℝ) (hs : b+c=b'+c') (hp : b*c=b'*c') :
    (b=b' ∧ c=c') ∨ (b=c' ∧ c=b') := by
  have h : (b-b')*(b-c')=0 := by linear_combination b*hs-hp
  rcases mul_eq_zero.mp h with h|h
  · left; have := sub_eq_zero.mp h; constructor <;> linarith
  · right; have := sub_eq_zero.mp h; constructor <;> linarith
lemma param_all (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hf : a*b*c = 2*rho*(a+b+c))
    (hH : 4*(rho*(a+b+c))^2 = (a+b+c)*(-a+b+c)*(a-b+c)*(a+b-c))
    (htri : a ≤ b+c ∧ b ≤ c+a ∧ c ≤ a+b) :
    let x := (b+c-a)/2
    rho < x ∧ a*(x^2+rho^2) = 4*rho*x ∧ a^2 < b^2+c^2 := by
  let x := (b+c-a)/2
  let y := (c+a-b)/2
  let z := (a+b-c)/2
  change rho < x ∧ a*(x^2+rho^2) = 4*rho*x ∧ a^2 < b^2+c^2
  have hx0 : 0 ≤ x := by dsimp [x]; linarith only [htri.1]
  have hy0 : 0 ≤ y := by dsimp [y]; linarith only [htri.2.1]
  have hz0 : 0 ≤ z := by dsimp [z]; linarith only [htri.2.2]
  have hs : 0 < a+b+c := by positivity
  have hH' : (a+b+c)*(rho^2*((a+b+c)/2)) = (a+b+c)*(x*y*z) := by
    dsimp only [x,y,z]
    linear_combination hH/8
  have hXYZ := mul_left_cancel₀ hs.ne' hH'
  have hxyz : 0 < x*y*z := by
    rw [← hXYZ]; exact mul_pos (sq_pos_of_ne_zero (by norm_num [rho])) (half_pos hs)
  have hx : 0 < x := pos_of_mul_pos_left (pos_of_mul_pos_left hxyz hz0) hy0
  have hy : 0 < y := pos_of_mul_pos_right (pos_of_mul_pos_left hxyz hz0) hx.le
  have hz : 0 < z := pos_of_mul_pos_right hxyz (mul_nonneg hx0 hy0)
  have hpro : 499*((x+y)*(y+z)*(z+x)) = 4000*x*y*z := by
    dsimp only [x,y,z] at hXYZ ⊢
    unfold rho at hXYZ hf
    linear_combination 499*hf + 4000*hXYZ
  have hbound := tanlong x y z hx hy hz hpro
  have hh : rho^2*(a+x) = x*y*z := by dsimp only [x]; linear_combination hXYZ
  constructor
  · by_contra! hn
    have h1 : x^2 ≤ rho^2 := by exact pow_le_pow_left₀ hx0 hn 2
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ a+x)
    have h3 := mul_lt_mul_of_pos_left hbound hx
    have h4 : x+y+z=a+x := by dsimp [y,z]; ring
    rw [h4] at h3
    nlinarith only [hh,h2,h3]
  constructor
  · apply shape_parameter a b c rho x rfl _ _ ha hx
    · dsimp [x]; linear_combination hf
    · dsimp only [x,y,z] at hh ⊢; linear_combination hh
  · dsimp only [x,y,z] at hbound
    nlinarith only [hbound]
lemma td (t : Tri) (ht : Ready t) :
    let a := side t 0; let b := side t 1; let c := side t 2; let x := (b+c-a)/2
    1 < a ∧ a ≤ 2 ∧ rho < x ∧ a*(x^2+rho^2) = 4*rho*x ∧ a^2 < b^2+c^2 := by
  obtain ⟨h,h'⟩ := triangle_formula t ht
  have ha : side t 0 ≤ side t 1 + side t 2 := by
    have hh := dist_triangle (t.points 2) (t.points 0) (t.points 1)
    rw [dist_comm (t.points 2) (t.points 1)] at hh
    exact hh
  have hb : side t 1 ≤ side t 2 + side t 0 := by
    have hh := dist_triangle (t.points 0) (t.points 1) (t.points 2)
    rw [dist_comm (t.points 0) (t.points 2)] at hh
    exact hh
  have hc : side t 2 ≤ side t 0 + side t 1 := by
    have hh := dist_triangle (t.points 1) (t.points 2) (t.points 0)
    rw [dist_comm (t.points 1) (t.points 0)] at hh
    exact hh
  exact ⟨side_lower _ _ _ (side_pos t 0) (side_pos t 1) (side_pos t 2) (side_le t ht 1) (side_le t ht 2) (by unfold rho at h; linear_combination h),
    side_le t ht 0, param_all _ _ _ (side_pos t 0) (side_pos t 1) (side_pos t 2) h h' ⟨ha,hb,hc⟩⟩
noncomputable def perm3 (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective ![i,j,k] (by
    constructor
    · intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hij, Ne.symm hik, Ne.symm hjk]
    · intro a
      rcases triple_all (l := a) hij hik hjk with rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩)
lemma reindex_ready (t : Tri) (ht : Ready t) (e : Equiv.Perm (Fin 3)) : Ready (t.reindex e) := by
  simpa [Ready] using ht
lemma near_length (t : Tri) (ht : Ready t) (i j : Fin 3) (hij : i ≠ j) :
    1 < dist (t.points i) (t.points j) ∧ dist (t.points i) (t.points j) ≤ 2 := by
  obtain ⟨k,hik,hjk⟩ := third_exists hij
  let e := perm3 k i j hik.symm hjk.symm hij
  let u := t.reindex e.symm
  have h := td u (reindex_ready t ht e.symm)
  exact ⟨h.1,h.2.1⟩
lemma acute_t (t : Tri) (ht : Ready t) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 < ⟪t.points j-t.points i,t.points k-t.points i⟫ := by
  let e := perm3 i j k hij hik hjk
  let u := t.reindex e.symm
  have h := (td u (reindex_ready t ht e.symm)).2.2.2.2
  change dist (t.points j) (t.points k)^2 < dist (t.points k) (t.points i)^2 + dist (t.points i) (t.points j)^2 at h
  simp only [metric_sq] at h
  simp only [coords_inner, PiLp.sub_apply]
  nlinarith only [h]
lemma cong3 {f g : Fin 3 → Plane}
    (h0 : dist (f 1) (f 2) = dist (g 1) (g 2))
    (h1 : dist (f 2) (f 0) = dist (g 2) (g 0))
    (h2 : dist (f 0) (f 1) = dist (g 0) (g 1)) : Congruent f g := by
  have rev {i j : Fin 3} (h : dist (f i) (f j) = dist (g i) (g j)) : dist (f j) (f i) = dist (g j) (g i) := by
    simpa only [dist_comm] using h
  apply Congruent.of_dist_eq
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact rev h0 | exact rev h1 | exact rev h2 | simp only [dist_self]
lemma matching (t u : Tri) (h0 : side t 0 = side u 0)
    (h : (side t 1 = side u 1 ∧ side t 2 = side u 2) ∨ (side t 1 = side u 2 ∧ side t 2 = side u 1)) :
    ∃ e : Equiv.Perm (Fin 3), Congruent t.points (fun i => u.points (e i)) := by
  rcases h with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact ⟨Equiv.refl _, cong3 h0 h1 h2⟩
  · let e := perm3 0 2 1 (by decide) (by decide) (by decide)
    refine ⟨e, cong3 ?_ ?_ ?_⟩
    · change dist (t.points 1) (t.points 2) = dist (u.points 2) (u.points 1)
      rw [dist_comm (u.points 2) (u.points 1)]; exact h0
    · change dist (t.points 2) (t.points 0) = dist (u.points 1) (u.points 0)
      rw [dist_comm (u.points 1) (u.points 0)]; exact h1
    · change dist (t.points 0) (t.points 1) = dist (u.points 0) (u.points 2)
      rw [dist_comm (u.points 0) (u.points 2)]; exact h2
lemma shared_side0 (t u : Tri) (ht : Ready t) (hu : Ready u) (h0 : side t 0 = side u 0) :
    ∃ e : Equiv.Perm (Fin 3), Congruent t.points (fun i => u.points (e i)) := by
  let x := (side t 1 + side t 2 - side t 0)/2
  let y := (side u 1 + side u 2 - side u 0)/2
  have hT := td t ht
  have hU := td u hu
  have hY : side t 0 * (y^2+rho^2) = 4*rho*y := by rw [h0]; exact hU.2.2.2.1
  have hxy : x = y := unique_parameter _ _ _ _ (side_pos t 0) hT.2.2.1 hU.2.2.1 (by norm_num [rho]) hT.2.2.2.1 hY
  have hs : side t 1 + side t 2 = side u 1 + side u 2 := by
    dsimp only [x,y] at hxy
    linarith only [hxy,h0]
  obtain ⟨hf,_⟩ := triangle_formula t ht
  obtain ⟨hf',_⟩ := triangle_formula u hu
  rw [← h0] at hf'
  have hp : side t 0 * (side t 1 * side t 2 - side u 1 * side u 2) = 0 := by
    linear_combination hf - hf' + 2*rho*hs
  exact matching t u h0 (sum_prod_pair _ _ _ _ hs (sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (side_pos t 0).ne')))
lemma shared_full_side (t u : Tri) (ht : Ready t) (hu : Ready u) (i j m n : Fin 3) (hij : i ≠ j)
    (h1 : t.points i = u.points m) (h2 : t.points j = u.points n) :
    ∃ e : Equiv.Perm (Fin 3), Congruent t.points (fun i => u.points (e i)) := by
  have hmn : m ≠ n := by
    rintro rfl
    exact hij (t.independent.injective (h1.trans h2.symm))
  obtain ⟨k,hik,hjk⟩ := third_exists hij
  obtain ⟨l,hml,hnl⟩ := third_exists hmn
  let E := perm3 k i j hik.symm hjk.symm hij
  let F := perm3 l m n hml.symm hnl.symm hmn
  obtain ⟨e,he⟩ := shared_side0 (t.reindex E.symm) (u.reindex F.symm) (reindex_ready _ ht _) (reindex_ready _ hu _) (by
    change dist (t.points i) (t.points j) = dist (u.points m) (u.points n); rw [h1,h2])
  refine ⟨(E.symm.trans e).trans F, Congruent.of_dist_eq (fun a b => ?_)⟩
  simpa [Simplex.reindex_points, Function.comp_def] using he.dist_eq (E.symm a) (E.symm b)

lemma sd_diff (t : Tri) (i : Fin 3) (x y : Plane) : t.signedInfDist i y - t.signedInfDist i x ≤ dist x y := by
  unfold Simplex.signedInfDist AffineSubspace.signedInfDist
  rw [signedDist_triangle_left]
  exact signedDist_le_dist _ _ _
lemma ball_in_tile (t : Tri) : ball t.incenter t.inradius ⊆ interior t.closedInterior := by
  intro x hx
  rw [mem_ball] at hx
  apply (coord_int _ _).mpr
  intro i
  have h := sd_diff t i x t.incenter
  rw [t.signedInfDist_incenter, signed_scale] at h
  have hp : 0 < bc t i x * t.signedInfDist i (t.points i) := by linarith
  have hnonneg : 0 ≤ t.signedInfDist i (t.points i) := by rw [t.signedInfDist_apply_self]; positivity
  exact pos_of_mul_pos_left hp hnonneg
lemma tile_in_ball (t : Tri) : t.closedInterior ⊆ closedBall t.circumcenter t.circumradius := by
  rw [← t.convexHull_eq_closedInterior]
  refine convexHull_min ?_ (convex_closedBall _ _)
  rintro _ ⟨i,rfl⟩
  exact mem_closedBall.mpr (t.dist_circumcenter_eq_circumradius i).le
lemma tile_dist (t : Tri) {a b : Plane} (ha : a ∈ t.closedInterior) (hb : b ∈ t.closedInterior) : dist a b ≤ 2*t.circumradius := by
  have h1 := mem_closedBall.mp (tile_in_ball t ha)
  have h2 := mem_closedBall.mp (tile_in_ball t hb)
  have h3 := dist_triangle a t.circumcenter b
  rw [dist_comm t.circumcenter b] at h3
  linarith

def Stable (T : Set Tri) (p : Plane) : Set Plane :=
  {x | ∀ u ∈ T, x ∈ u.closedInterior → p ∈ u.closedInterior ∧ (x ≠ p → ∀ i, x ≠ u.points i)}
lemma finite_near {T : Set Tri} (hrad : ∀ t ∈ T, Ready t)
    (hdis : T.Pairwise (fun t u => Disjoint (interior t.closedInterior) (interior u.closedInterior))) (p : Plane) :
    {t ∈ T | ∃ x ∈ ball p 1, x ∈ (t : Tri).closedInterior}.Finite := by
  classical
  let A : Set Tri := {t ∈ T | ∃ x ∈ ball p 1, x ∈ (t : Tri).closedInterior}
  obtain ⟨K,hK,hcover⟩ := Metric.totallyBounded_iff.mp (isCompact_closedBall p 3).totallyBounded rho (by norm_num [rho])
  have H : ∀ t : A, ∃ c ∈ K, dist (t : Tri).incenter c < rho := by
    intro ⟨t, ht, x,hx,hxt⟩
    have hinc : t.incenter ∈ t.closedInterior := interior_subset (ball_in_tile t (mem_ball_self t.inradius_pos))
    have hd := tile_dist t hinc hxt
    rw [(hrad t ht).2] at hd
    have h := dist_triangle t.incenter x p
    have hp : t.incenter ∈ closedBall p 3 := by
      rw [mem_closedBall]; rw [mem_ball] at hx; linarith
    obtain ⟨c,hc⟩ := mem_iUnion.mp (hcover hp)
    obtain ⟨hcK,hc'⟩ := mem_iUnion.mp hc
    exact ⟨c,hcK,mem_ball.mp hc'⟩
  choose f hf hfd using H
  have hi : Function.Injective f := by
    intro t u h
    by_contra! hn
    have hneq : (t : Tri) ≠ (u : Tri) := fun he => hn (Subtype.ext he)
    have ht : (t : Tri) ∈ T := t.property.1
    have hu : (u : Tri) ∈ T := u.property.1
    have hx : f t ∈ interior (t : Tri).closedInterior := by
      apply ball_in_tile; rw [mem_ball,dist_comm,(hrad _ ht).1]; exact hfd t
    have hy : f t ∈ interior (u : Tri).closedInterior := by
      apply ball_in_tile; rw [h,mem_ball,dist_comm,(hrad _ hu).1]; exact hfd u
    exact Set.disjoint_left.mp (hdis ht hu hneq) hx hy
  let : Finite K := hK
  let : Finite A := Finite.of_injective (fun t : A => (⟨f t,hf t⟩ : K)) (fun _ _ he => hi (congrArg Subtype.val he))
  exact A.toFinite
lemma stable_of_finite {T : Set Tri} (p : Plane)
    (hA : {t ∈ T | ∃ x ∈ ball p 1, x ∈ (t : Tri).closedInterior}.Finite) : Stable T p ∈ nhds p := by
  let A : Set Tri := {t ∈ T | ∃ x ∈ ball p 1, x ∈ (t : Tri).closedInterior}
  let B : Set Tri := {t ∈ A | p ∉ (t : Tri).closedInterior}
  have hB : B.Finite := hA.subset (fun _ h => h.1)
  let X : Set Plane := ⋃ t ∈ B, (t : Tri).closedInterior
  let Y : Set Plane := (⋃ t ∈ A, range (t : Tri).points) \ {p}
  have hX : IsClosed X := hB.isClosed_biUnion (fun t _ => t.isCompact_closedInterior.isClosed)
  have hX' : p ∈ Xᶜ := by simp [X,B]
  have hY : IsClosed Y := ((hA.biUnion (fun t _ => finite_range t.points)).sdiff).isClosed
  have hY' : p ∈ Yᶜ := by simp [Y]
  filter_upwards [ball_mem_nhds p (by norm_num : (0:ℝ) < 1), hX.isOpen_compl.mem_nhds hX', hY.isOpen_compl.mem_nhds hY'] with x hx hxb hxy
  intro t ht hxt
  have hta : t ∈ A := ⟨ht, x, hx, hxt⟩
  refine ⟨?_, fun hxp i hxi => ?_⟩
  · by_contra hn
    exact hxb (mem_iUnion.2 ⟨t, mem_iUnion.2 ⟨⟨hta,hn⟩,hxt⟩⟩)
  · exact hxy ⟨mem_iUnion.2 ⟨t,mem_iUnion.2 ⟨hta,i,hxi.symm⟩⟩,hxp⟩
lemma nearAlong (a b : Plane) {U : Set Plane} (h : U ∈ nhds a) : ∃ s ∈ Ioo (0:ℝ) 1, AffineMap.lineMap a b s ∈ U := by
  obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.mp h
  let s : ℝ := min (1/2) (ε / (2 * (dist a b + 1)))
  have hd : 0 < dist a b + 1 := by positivity
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_left ..) (by norm_num)
  refine ⟨s, ⟨hs,hs1⟩, hU ?_⟩
  rw [mem_ball, aff_line_dist, abs_of_pos hs]
  have hs2 : s ≤ ε/(2*(dist a b+1)) := min_le_right ..
  have := (le_div_iff₀ (mul_pos (by norm_num) hd)).mp hs2
  nlinarith only [this, hs, hε]
lemma convex_mix (t : Tri) {x y : Plane} (hx : x ∈ t.closedInterior) (hy : y ∈ interior t.closedInterior)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : AffineMap.lineMap x y s ∈ interior t.closedInterior := by
  apply (coord_int _ _).mpr
  intro i
  rw [aff_lin]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2.le) (inside_le hx i))
     (mul_pos hs.1 ((coord_int _ _).mp hy i))
lemma pos_nhds (f : Plane →ᵃ[ℝ] ℝ) {x : Plane} (hx : 0 < f x) : {y | 0 < f y} ∈ nhds x :=
  f.continuous_of_finiteDimensional.continuousAt (lt_mem_nhds hx)

def EdgeAt (t : Tri) (i : Fin 3) (p : Plane) : Prop := bc t i p = 0 ∧ ∀ j ≠ i, 0 < bc t j p
lemma edge_closed {t : Tri} {i : Fin 3} {p : Plane} (hp : EdgeAt t i p) : p ∈ t.closedInterior := by
  apply (closed_iff_coord _ _).mpr
  intro j
  by_cases h : j = i
  · simp [h, hp.1]
  · exact (hp.2 j h).le
lemma edge_lineMap (t : Tri) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) : EdgeAt t k (AffineMap.lineMap (t.points i) (t.points j) s) := by
  refine ⟨?_, fun l hl => ?_⟩
  · rw [aff_lin, bc_other t hik, bc_other t hjk]; ring
  · rw [aff_lin]
    rcases triple_all (l := l) hij hik hjk with h|h|h <;> subst l
    · rw [bc_self, bc_other t hij.symm, mul_zero, add_zero, mul_one]; exact sub_pos.mpr hs.2
    · rw [bc_self, bc_other t hij, mul_zero, zero_add, mul_one]; exact hs.1
    · contradiction
lemma boundary_classify {t : Tri} {p : Plane} (hp : p ∈ t.closedInterior) (h : ∃ i, bc t i p = 0) :
    (∃ j, p = t.points j) ∨ ∃ i, EdgeAt t i p := by
  obtain ⟨i,hi⟩ := h
  by_cases h' : ∃ j ≠ i, bc t j p = 0
  · obtain ⟨j, hji, hj⟩ := h'
    obtain ⟨k, hik, hjk⟩ := third_exists hji.symm
    have hparam := side_param t hik hji.symm hjk.symm hj
    have hsum := sum_coordT t p
    rw [sum_three _ hji.symm hik hjk, hi, hj, zero_add, zero_add] at hsum
    exact Or.inl ⟨k, hparam.trans (by rw [hsum, AffineMap.lineMap_apply_one])⟩
  · exact Or.inr ⟨i, hi, fun j hji => lt_of_le_of_ne (inside_le hp j) (fun h => h' ⟨j,hji,h.symm⟩)⟩
lemma scale_on_edge {u : Tri} {j : Fin 3} {p : Plane} (hp : EdgeAt u j p)
    (f : Plane →ᵃ[ℝ] ℝ) (hf : ∀ k, f (u.points k) ≤ 0) (hfp : f p = 0) :
    ∀ x, f x = f (u.points j) * bc u j x := by
  have hzero : ∀ i ≠ j, f (u.points i) = 0 := by
    intro i hij
    have hsum := affine_sumT u f p
    have hterm : ∀ k, bc u k p * f (u.points k) ≤ 0 := fun k => mul_nonpos_of_nonneg_of_nonpos (inside_le (edge_closed hp) k) (hf k)
    have hh := Finset.single_le_sum (f := fun k => -(bc u k p * f (u.points k))) (fun k _ => neg_nonneg.mpr (hterm k)) (Finset.mem_univ i)
    rw [Finset.sum_neg_distrib, ← hsum, hfp, neg_zero, neg_nonpos] at hh
    exact (mul_eq_zero.mp (le_antisymm (hterm i) hh)).resolve_left (hp.2 i hij).ne'
  intro x
  rw [affine_sumT u f x, Finset.sum_eq_single j, mul_comm]
  · intro i _ hi; rw [hzero i hi,mul_zero]
  · simp
lemma bc_nonzero_on (t u : Tri) (i : Fin 3) : ∃ j, bc t i (u.points j) ≠ 0 := by
  by_contra! h
  have hs := affine_sumT u (bc t i) (t.points i)
  simp [h] at hs
lemma zero_on_boundary (t u : Tri) (i : Fin 3) {x : Plane} (hx : x ∈ u.closedInterior)
    (hf : bc t i x = 0) (hneg : ∀ j, bc t i (u.points j) ≤ 0) : ∃ j, bc u j x = 0 := by
  obtain ⟨j,hj⟩ := bc_nonzero_on t u i
  have hsum := affine_sumT u (bc t i) x
  have hterm : ∀ k, bc u k x * bc t i (u.points k) ≤ 0 := fun k => mul_nonpos_of_nonneg_of_nonpos (inside_le hx k) (hneg k)
  have hh := Finset.single_le_sum (f := fun k => -(bc u k x * bc t i (u.points k))) (fun k _ => neg_nonneg.mpr (hterm k)) (Finset.mem_univ j)
  rw [Finset.sum_neg_distrib, ← hsum, hf, neg_zero, neg_nonpos] at hh
  exact ⟨j, (mul_eq_zero.mp (le_antisymm (hterm j) hh)).resolve_right hj⟩
lemma opp (t u : Tri) {i : Fin 3} {p : Plane} (hp : EdgeAt t i p) (hu : p ∈ u.closedInterior)
    (hd : Disjoint (interior t.closedInterior) (interior u.closedInterior)) :
    ∀ x ∈ u.closedInterior, bc t i x ≤ 0 := by
  intro x hx
  by_contra! hn
  obtain ⟨s, hs, hs'⟩ := nearAlong x u.incenter (pos_nhds (bc t i) hn)
  let q := AffineMap.lineMap x u.incenter s
  have hq : q ∈ interior u.closedInterior := convex_mix u hx (ball_in_tile u (mem_ball_self u.inradius_pos)) hs
  have he : ∀ᶠ z in nhds p, ∀ j : Fin 3, j ≠ i → 0 < bc t j z := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : j = i
    · simp [hj]
    · have hh : ∀ᶠ z in nhds p, 0 < bc t j z := pos_nhds (bc t j) (hp.2 j hj)
      exact hh.mono (fun _ hz _ => hz)
  obtain ⟨a, ha, ha'⟩ := nearAlong p q he
  refine Set.disjoint_left.mp hd ((coord_int _ _).mpr (fun j => ?_)) (convex_mix _ hu hq ha)
  by_cases hj : j = i
  · subst j; rw [aff_lin, hp.1, mul_zero, zero_add]; exact mul_pos ha.1 hs'
  · exact ha' j hj
lemma out_direction (t : Tri) (i : Fin 3) {p : Plane} (hp : bc t i p = 0) :
    ∃ b : Plane, bc t i b < 0 ∧ ∀ q, bc t i q = 0 → ⟪q-p,b-p⟫ = 0 := by
  obtain ⟨j,hij⟩ : ∃ j : Fin 3, i ≠ j := (exists_ne i).imp (fun _ h => h.symm)
  obtain ⟨k,hik,hjk⟩ := third_exists hij
  let a := t.points j
  let c := t.points k
  let : Nonempty (line[ℝ, a, c]) := ⟨⟨a, left_mem_affineSpan_pair ℝ a c⟩⟩
  let o : Plane := orthogonalProjection (line[ℝ, a,c]) (t.points i)
  let d := o-t.points i
  obtain ⟨s, hs, ho⟩ := lineproj a c (t.points i)
  change o = a + s • (c-a) at hs
  change ⟪t.points i-o,c-a⟫ = 0 at ho
  have h0 : bc t i o = 0 := by
    rw [hs, add_comm, ← AffineMap.lineMap_apply_module', aff_lin, bc_other t hij.symm, bc_other t hik.symm]
    ring
  have hneg : (bc t i).linear d = -1 := by
    change (bc t i).linear (o -ᵥ t.points i) = -1
    rw [AffineMap.linearMap_vsub, h0, bc_self]
    norm_num
  refine ⟨d+p, ?_, fun q hq => ?_⟩
  · change bc t i (d +ᵥ p) < 0
    rw [AffineMap.map_vadd, hneg,hp]
    norm_num
  · have hd : ⟪c-a,d⟫ = 0 := by
      have hd' : d = -(t.points i-o) := by dsimp [d]; abel
      rw [hd', inner_neg_right, real_inner_comm, ho, neg_zero]
    have hqp : q-p = (bc t k q-bc t k p) • (c-a) := by
      conv_lhs => rw [side_param t hjk hij.symm hik.symm hq, side_param t hjk hij.symm hik.symm hp, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
      rw [sub_smul]
      abel
    rw [add_sub_cancel_right,hqp,real_inner_smul_left,hd,mul_zero]
lemma regular_corner {t : Tri} {i j : Fin 3} (hij : i ≠ j)
    (ha : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → 0 < ⟪t.points j - t.points i,t.points k - t.points i⟫)
    {x : Plane} (hx : ∀ k, 0 ≤ bc t k x)
    (ho : ⟪t.points j-t.points i,x-t.points i⟫ = 0) : x = t.points i := by
  obtain ⟨k,hik,hjk⟩ := third_exists hij
  let f := (signedDist (t.points j - t.points i) (t.points i)).toAffineMap
  have hi : f (t.points i) = 0 := by simp [f]
  have hj : 0 < f (t.points j) := by
    change 0 < signedDist (t.points j -ᵥ t.points i) (t.points i) (t.points j)
    rw [signedDist_vsub_self]
    exact dist_pos.mpr (t.independent.injective.ne hij)
  have hk : 0 < f (t.points k) := by
    change 0 < signedDist _ _ _
    rw [signedDist_apply_apply, NormedSpace.normalize, real_inner_smul_left]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (t.independent.injective.ne hij.symm)))) (ha i j k hij hik hjk)
  have hfx : f x = 0 := by
    change signedDist _ _ _ = 0
    rw [signedDist_apply_apply, NormedSpace.normalize, real_inner_smul_left]
    change ‖t.points j - t.points i‖⁻¹ * ⟪t.points j-t.points i,x-t.points i⟫ = 0
    rw [ho, mul_zero]
  have hpos (l : Fin 3) : 0 ≤ bc t l x * f (t.points l) := by
    apply mul_nonneg (hx l)
    rcases triple_all (l := l) hij hik hjk with h|h|h <;> subst l
    · rw [hi]
    · exact hj.le
    · exact hk.le
  have hle (l : Fin 3) := Finset.single_le_sum (f := fun l => bc t l x * f (t.points l)) (fun l _ => hpos l) (Finset.mem_univ l)
  simp only [← affine_sumT t f x, hfx] at hle
  have h1 := (mul_eq_zero.mp (le_antisymm (hle j) (hpos j))).resolve_right hj.ne'
  have h2 := (mul_eq_zero.mp (le_antisymm (hle k) (hpos k))).resolve_right hk.ne'
  apply (basisT t).ext_elem
  intro l
  rcases triple_all (l := l) hij hik hjk with h|h|h <;> subst l
  · rw [bc_self]
    have hsum := sum_coordT t x
    rw [sum_three _ hij hik hjk, h1, h2, add_zero, add_zero] at hsum
    exact hsum
  · rw [bc_other t hij, h1]
  · rw [bc_other t hik, h2]

def Blocked (T : Set Tri) (t : Tri) (i j : Fin 3) : Prop :=
  ∃ u ∈ T, ∃ k, EdgeAt u k (t.points i) ∧ bc u k (t.points j) = 0
structure TilingLaws (T : Set Tri) : Prop where
  cover : ∀ x : Plane, ∃ t ∈ T, x ∈ t.closedInterior
  localCover : ∀ p : Plane, Stable T p ∈ nhds p
  disj : T.Pairwise (fun t u => Disjoint (interior t.closedInterior) (interior u.closedInterior))
  bounds : ∀ t ∈ T, ∀ i j : Fin 3, i ≠ j → 1 < dist (t.points i) (t.points j) ∧ dist (t.points i) (t.points j) ≤ 2
  unshared : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → ∀ i j m n : Fin 3, i ≠ j → t.points i = u.points m → t.points j = u.points n → False
section Tiling
variable {T : Set Tri}
lemma ray_entry (D : TilingLaws T) (t : Tri) {k : Fin 3} {p b : Plane} (hp : bc t k p = 0) (hb : bc t k b < 0) :
    ∃ u ∈ T, u ≠ t ∧ p ∈ u.closedInterior ∧ ∃ s ∈ Ioo (0:ℝ) 1, AffineMap.lineMap p b s ∈ u.closedInterior := by
  obtain ⟨s, hs, hp'⟩ := nearAlong p b (D.localCover p)
  obtain ⟨u, hu, hsu⟩ := D.cover (AffineMap.lineMap p b s)
  refine ⟨u, hu, ?_, (hp' u hu hsu).1, s, hs, hsu⟩
  rintro rfl
  have hh := inside_le hsu k
  rw [aff_lin, hp, mul_zero, zero_add] at hh
  exact (mul_neg_of_pos_of_neg hs.1 hb).not_ge hh
lemma anchor (D : TilingLaws T) (t : Tri) (ht : t ∈ T) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hn : ¬ Blocked T t i j) :
    ∃ u ∈ T, u ≠ t ∧ ∃ n q, u.points n = t.points i ∧
      bc t k (u.points q) < 0 ∧ (∀ z, bc t k z = bc t k (u.points q) * bc u q z) ∧
      EdgeAt u q (AffineMap.lineMap (t.points i) (t.points j) (1/2 : ℝ)) := by
  obtain ⟨s, hs, hst⟩ := nearAlong (t.points i) (t.points j) (D.localCover (t.points i))
  let p := AffineMap.lineMap (t.points i) (t.points j) s
  have hp : EdgeAt t k p := edge_lineMap t hij hik hjk hs
  let b := AffineMap.lineMap p (t.points k) (-1 : ℝ)
  have hb : bc t k b < 0 := by dsimp [b]; rw [aff_lin, hp.1, bc_self]; norm_num
  obtain ⟨u, hu, hut, hpu, _⟩ := ray_entry D t hp.1 hb
  have hpa : p ≠ t.points i := by
    intro he
    have hh := hp.2 j hjk
    rw [he, bc_other t hij] at hh
    exact (lt_irrefl 0) hh
  obtain ⟨hau, hnot⟩ := hst u hu hpu
  have hop := opp t u hp hpu (D.disj ht hu hut.symm)
  have ho : ∀ l, bc t k (u.points l) ≤ 0 := fun l => hop _ (u.point_mem_closedInterior l)
  obtain ⟨q,hq⟩ := (boundary_classify hpu (zero_on_boundary t u k hpu hp.1 ho)).resolve_left
    (fun ⟨n, hpv⟩ => hnot hpa n hpv)
  have hscl := scale_on_edge hq (bc t k) ho hp.1
  have hqneg : bc t k (u.points q) < 0 := lt_of_le_of_ne (ho q) (fun h => by
    have he := hscl (t.points k)
    rw [bc_self, h, zero_mul] at he
    norm_num at he)
  have zer (x : Plane) (hx : bc t k x = 0) : bc u q x = 0 := by
    have h := hscl x; rw [hx,eq_comm, mul_eq_zero] at h
    exact h.resolve_left hqneg.ne
  have hza := zer (t.points i) (bc_other t hik)
  have hzb := zer (t.points j) (bc_other t hjk)
  obtain ⟨n,hna⟩ := (boundary_classify hau ⟨q,hza⟩).resolve_right (fun ⟨l, hl⟩ => by
    have he : l = q := by by_contra h; exact (hl.2 q (Ne.symm h)).ne' hza
    exact hn ⟨u, hu, q, he ▸ hl, hzb⟩)
  have hnq : n ≠ q := by rintro rfl; rw [hna,bc_self] at hza; norm_num at hza
  obtain ⟨m,hnm,hqm⟩ := third_exists hnq
  have hpm : 0 < bc u m p := hq.2 m hqm.symm
  have hbc : 0 < bc u m (t.points j) := by
    change 0 < bc u m (AffineMap.lineMap (t.points i) (t.points j) s) at hpm
    rw [aff_lin, hna, bc_other u hnm, mul_zero, zero_add] at hpm
    exact pos_of_mul_pos_right hpm hs.1.le
  have hpar := side_param u hnm hnq hqm.symm hzb
  have hdist : dist (t.points j) (t.points i) = bc u m (t.points j) * dist (u.points n) (u.points m) := by
    conv_lhs => rw [hpar, hna, aff_line_dist, abs_of_pos hbc]
  have hbc2 : bc u m (t.points j) < 2 := by
    have hb := mul_lt_mul_of_pos_left (D.bounds u hu n m hnm).1 hbc
    nlinarith only [hdist, hb, (D.bounds t ht j i hij.symm).2]
  let mid := AffineMap.lineMap (t.points i) (t.points j) (1/2 : ℝ)
  have hmid : bc u q mid = 0 := by dsimp [mid]; rw [aff_lin,hza,hzb]; ring
  have hmpar := side_param u hnm hnq hqm.symm hmid
  have hm : bc u m mid ∈ Ioo (0:ℝ) 1 := by
    dsimp [mid]
    rw [aff_lin, hna, bc_other u hnm, mul_zero, zero_add]
    exact ⟨by linarith, by linarith⟩
  exact ⟨u, hu, hut, n, q, hna.symm, hqneg, hscl, Eq.mpr (congrArg (EdgeAt u q) hmpar) (edge_lineMap u hnm hnq hqm.symm hm)⟩
lemma blocked_alternative (D : TilingLaws T) (t : Tri) (ht : t ∈ T) {i j : Fin 3} (hij : i ≠ j) :
    Blocked T t i j ∨ Blocked T t j i := by
  classical
  by_contra! h
  obtain ⟨k,hik,hjk⟩ := third_exists hij
  obtain ⟨u,hu,hut,n,q,hun,hneg,hscl,he⟩ := anchor D t ht hij hik hjk h.1
  obtain ⟨v,hv,hvt,m,l,hvm,hneg',hscl',he'⟩ := anchor D t ht hij.symm hjk hik h.2
  have hmid : AffineMap.lineMap (t.points j) (t.points i) (1/2 : ℝ) = AffineMap.lineMap (t.points i) (t.points j) (1/2 : ℝ) := by
    rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module]
    rw [show (1-(1/2:ℝ)) = 1/2 by norm_num,add_comm]
  rw [hmid] at he'
  have huv : u = v := by
    by_contra huv
    have hle := opp u v he (edge_closed he') (D.disj hu hv huv) (v.points l) (v.point_mem_closedInterior l)
    have hh := hscl (v.points l)
    nlinarith only [hh, hneg', mul_nonneg (neg_nonneg.mpr hneg.le) (neg_nonneg.mpr hle)]
  subst v
  exact D.unshared t ht u hu hut.symm i j n m hij hun.symm hvm.symm
lemma vertex_no_edge (t : Tri) (i j : Fin 3) (h : EdgeAt t j (t.points i)) : False := by
  by_cases h' : i = j
  · subst j; have hn := h.1; simp at hn
  · obtain ⟨l,hil,hjl⟩ := third_exists h'
    have hl := h.2 l hjl.symm
    rw [bc_other t hil] at hl
    exact (lt_irrefl 0) hl
lemma edge_unique (D : TilingLaws T) {t u v : Tri} (ht : t ∈ T) (hu : u ∈ T) (hv : v ∈ T) {i j k : Fin 3}
    (h1 : EdgeAt u j (t.points i)) (h2 : EdgeAt v k (t.points i)) : u = v := by
  have hnt : u ≠ t := by intro e; subst u; exact vertex_no_edge t i j h1
  have hnt' : v ≠ t := by intro e; subst v; exact vertex_no_edge t i k h2
  by_contra huv
  have hh := opp u v h1 (edge_closed h2) (D.disj hu hv huv)
  have hle (l : Fin 3) := hh (v.points l) (v.point_mem_closedInterior l)
  have hs := scale_on_edge h2 (bc u j) hle h1.1
  have hx : bc u j (v.points k) < 0 := by
    apply lt_of_le_of_ne (hle k)
    intro hh
    have hres := hs (u.points j)
    simp [hh] at hres
  obtain ⟨l,hl⟩ := bc_nonzero_on v t k
  have hp := t.point_mem_closedInterior l
  have hu1 := opp u t h1 (t.point_mem_closedInterior i) (D.disj hu ht hnt) _ hp
  have hu2 := opp v t h2 (t.point_mem_closedInterior i) (D.disj hv ht hnt') _ hp
  have hn := lt_of_le_of_ne hu2 hl
  rw [hs (t.points l)] at hu1
  exact (mul_pos_of_neg_of_neg hx hn).not_ge hu1
lemma unique_block (D : TilingLaws T) {t : Tri} (ht : t ∈ T) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : Blocked T t i j) (h2 : Blocked T t i k) : False := by
  obtain ⟨u,hu,p,hp,hp'⟩ := h1
  obtain ⟨v,hv,q,hq,hq'⟩ := h2
  have huv := edge_unique D ht hu hv hp hq
  subst v
  have hpq : p = q := by by_contra h; exact (hq.2 p h).ne' hp.1
  subst q
  have hn (l : Fin 3) : bc u p (t.points l) = 0 := by
    rcases triple_all (l := l) hij hik hjk with h|h|h <;> subst l
    · exact hp.1
    · exact hp'
    · exact hq'
  have h := affine_sumT t (bc u p) (u.points p)
  simp [hn] at h
lemma every_vertex (D : TilingLaws T) {t : Tri} (ht : t ∈ T) (i : Fin 3) : ∃ j ≠ i, Blocked T t i j := by
  by_contra! h
  obtain ⟨j,hij⟩ : ∃ j : Fin 3, i ≠ j := (exists_ne i).imp (fun _ h => h.symm)
  obtain ⟨k,hik,hjk⟩ := third_exists hij
  have hji := (blocked_alternative D t ht hij).resolve_left (h j hij.symm)
  have hki := (blocked_alternative D t ht hik).resolve_left (h k hik.symm)
  rcases blocked_alternative D t ht hjk with hj | hk
  · exact unique_block D ht hij.symm hjk hik hji hj
  · exact unique_block D ht hik.symm hjk.symm hij hki hk
lemma tiling_impossible (D : TilingLaws T)
    (hacute : ∀ t ∈ T, ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → 0 < ⟪t.points j - t.points i,t.points k - t.points i⟫) : False := by
  obtain ⟨t,ht,_⟩ := D.cover 0
  obtain ⟨j, hj, u,hu,k,hk,_⟩ := every_vertex D ht 0
  obtain ⟨b,hb,hbo⟩ := out_direction u k hk.1
  obtain ⟨v,hv,hvu,hpv,s,hs,hx⟩ := ray_entry D u hk.1 hb
  have hneg := opp u v hk hpv (D.disj hu hv hvu.symm)
  obtain ⟨i,hi⟩ := (boundary_classify hpv (zero_on_boundary u v k hpv hk.1 (fun l => hneg _ (v.point_mem_closedInterior l)))).resolve_right (fun ⟨l,hl⟩ => hvu (edge_unique D ht hv hu hl hk))
  obtain ⟨m,hm,w,hw,l,hl,hl'⟩ := every_vertex D hv i
  rw [← hi] at hl
  have hwu := edge_unique D ht hw hu hl hk
  subst w
  have hlk : l = k := by by_contra hn; exact (hk.2 l hn).ne' hl.1
  subst l
  let x := AffineMap.lineMap (t.points 0) b s
  have hop : ⟪v.points m - v.points i,x-v.points i⟫ = 0 := by
    have hz := hbo (v.points m) hl'
    change ⟪v.points m-t.points 0,b-t.points 0⟫ = 0 at hz
    rw [← hi]
    have hv' : x-t.points 0 = s • (b-t.points 0) := by simp [x, AffineMap.lineMap_apply_module']
    rw [hv', real_inner_smul_right, hz, mul_zero]
  have he : x = v.points i := regular_corner hm.symm (hacute v hv) (inside_le hx) hop
  have hn : bc u k x < 0 := by
    change bc u k (AffineMap.lineMap (t.points 0) b s) < 0
    rw [aff_lin, hk.1, mul_zero, zero_add]
    exact mul_neg_of_pos_of_neg hs.1 hb
  rw [he, ← hi, hk.1] at hn
  exact (lt_irrefl 0) hn
end Tiling
end OMA.S_mo_423942

open OMA.S_mo_423942 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_423942.main) := by
  intro h
  obtain ⟨T,hR,hcover,hd,hshape⟩ := h rho 1 (by norm_num [rho]) (by norm_num) (by norm_num [rho])
  have hrad : ∀ t ∈ T, Ready t := hR
  have hdis : T.Pairwise (fun t u => Disjoint (interior t.closedInterior) (interior u.closedInterior)) := by
    intro t ht u hu hne
    exact Set.disjoint_left.mpr (fun x hxt hxu => Set.disjoint_left.mp (hd ht hu hne) (interior_bridge t x hxt) (interior_bridge u x hxu))
  apply tiling_impossible (T := T) ?_ (fun t ht => acute_t t (hrad t ht))
  refine ⟨hcover, (fun p => stable_of_finite p (finite_near hrad hdis p)), hdis, (fun t ht => near_length t (hrad t ht)), ?_⟩
  intro t ht u hu hne i j m n hij hi hj
  obtain ⟨e, he⟩ := shared_full_side t u (hrad t ht) (hrad u hu) i j m n hij hi hj
  obtain ⟨f, hf⟩ := congruent_motion t (u.reindex e.symm) he
  exact hshape ht hu hne f (hf.trans (Simplex.closedInterior_reindex _ _))
