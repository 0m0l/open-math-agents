import OMAStatements.S_mo_336522
import Mathlib

namespace OMA.P_mo_336522

open OMA.S_mo_336522
open scoped RealInnerProductSpace

/-- a point of three-space from its coordinates -/
noncomputable def mk (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]

/-- The 12 vertices of the truncated tetrahedron: the permutations of `(±1, ±1, ±3)` with an even
number of minus signs. -/
noncomputable def V : Finset E3 := by
  classical
  exact {mk 3 1 1, mk 3 (-1) (-1), mk (-3) 1 (-1), mk (-3) (-1) 1,
    mk 1 3 1, mk (-1) 3 (-1), mk 1 (-3) (-1), mk (-1) (-3) 1,
    mk 1 1 3, mk (-1) (-1) 3, mk 1 (-1) (-3), mk (-1) 1 (-3)}

/-- the truncated tetrahedron -/
noncomputable def P0 : Set E3 := convexHull ℝ (V : Set E3)

/-- The 8 sign vectors `(±1, ±1, ±1)`. -/
noncomputable def N (i : Fin 8) : E3 :=
  ![mk 1 1 1, mk 1 1 (-1), mk 1 (-1) 1, mk 1 (-1) (-1),
    mk (-1) 1 1, mk (-1) 1 (-1), mk (-1) (-1) 1, mk (-1) (-1) (-1)] i

/-- the height of face `i`: `⟪x, N i⟫ = H i` on the face -/
def H (i : Fin 8) : ℝ := ![5, 3, 3, 5, 3, 5, 5, 3] i

/-- The 8 outward unit face normals `(±1, ±1, ±1) / √3`. Sign product `+1`: triangle in the plane
`⟪x, N i⟫ = 5`; sign product `-1`: regular hexagon in the plane `⟪x, N i⟫ = 3`. -/
noncomputable def U (i : Fin 8) : E3 := (1 / Real.sqrt 3) • N i

lemma inner_mk (x : E3) (a b c : ℝ) : ⟪x, mk a b c⟫ = x 0 * a + x 1 * b + x 2 * c := by
  simp [mk, PiLp.inner_apply, Fin.sum_univ_three]
  ring

lemma mk_inner (x : E3) (a b c : ℝ) : ⟪mk a b c, x⟫ = a * x 0 + b * x 1 + c * x 2 := by
  simp [mk, PiLp.inner_apply, Fin.sum_univ_three]
  ring

@[simp] lemma mk0 (a b c : ℝ) : (mk a b c) 0 = a := by simp [mk]
@[simp] lemma mk1 (a b c : ℝ) : (mk a b c) 1 = b := by simp [mk]
@[simp] lemma mk2 (a b c : ℝ) : (mk a b c) 2 = c := by simp [mk]

lemma eq_mk (x : E3) : x = mk (x 0) (x 1) (x 2) := by
  ext i
  fin_cases i <;> simp [mk]

lemma mk_add (a b c d e f : ℝ) : mk a b c + mk d e f = mk (a + d) (b + e) (c + f) := by
  ext i
  fin_cases i <;> simp [mk]

lemma mk_sub (a b c d e f : ℝ) : mk a b c - mk d e f = mk (a - d) (b - e) (c - f) := by
  ext i
  fin_cases i <;> simp [mk]

lemma smul_mk (r a b c : ℝ) : r • mk a b c = mk (r * a) (r * b) (r * c) := by
  ext i
  fin_cases i <;> simp [mk]

lemma mem_V (v : E3) : v ∈ V ↔ v = mk 3 1 1 ∨ v = mk 3 (-1) (-1) ∨ v = mk (-3) 1 (-1) ∨
    v = mk (-3) (-1) 1 ∨ v = mk 1 3 1 ∨ v = mk (-1) 3 (-1) ∨ v = mk 1 (-3) (-1) ∨
    v = mk (-1) (-3) 1 ∨ v = mk 1 1 3 ∨ v = mk (-1) (-1) 3 ∨ v = mk 1 (-1) (-3) ∨
    v = mk (-1) 1 (-3) := by
  simp [V]

/-- The truncated tetrahedron has nonempty interior: the affine span of `V` is everything. -/
lemma interior_nonempty : (interior P0).Nonempty := by
  unfold P0
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  have h0 : mk 3 1 1 ∈ (V : Set E3) := by simp [mem_V]
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E3 E3 ⟨_, h0⟩,
    vectorSpan_eq_span_vsub_set_right ℝ h0, eq_top_iff]
  intro x _
  have m1 : mk (-2) 2 0 ∈ (· -ᵥ mk 3 1 1) '' (V : Set E3) :=
    ⟨mk 1 3 1, by simp [mem_V], by simp only [vsub_eq_sub, mk_sub]; norm_num⟩
  have m2 : mk (-2) 0 2 ∈ (· -ᵥ mk 3 1 1) '' (V : Set E3) :=
    ⟨mk 1 1 3, by simp [mem_V], by simp only [vsub_eq_sub, mk_sub]; norm_num⟩
  have m3 : mk 0 (-2) (-2) ∈ (· -ᵥ mk 3 1 1) '' (V : Set E3) :=
    ⟨mk 3 (-1) (-1), by simp [mem_V], by simp only [vsub_eq_sub, mk_sub]; norm_num⟩
  have e : x = (x 1 / 2 - (x 0 + x 1 + x 2) / 4) • mk (-2) 2 0
      + (x 2 / 2 - (x 0 + x 1 + x 2) / 4) • mk (-2) 0 2
      + (-(x 0 + x 1 + x 2) / 4) • mk 0 (-2) (-2) := by
    rw [smul_mk, smul_mk, smul_mk, mk_add, mk_add]
    conv_lhs => rw [eq_mk x]
    congr 1 <;> ring
  rw [e]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span m1))
    (Submodule.smul_mem _ _ (Submodule.subset_span m2)))
    (Submodule.smul_mem _ _ (Submodule.subset_span m3))

/-- a linear bound that holds on the vertices holds on `P0` -/
lemma le_of_vertices (u : E3) (h : ℝ) (hv : ∀ v ∈ V, ⟪v, u⟫ ≤ h) : ∀ x ∈ P0, ⟪x, u⟫ ≤ h := by
  have hl : IsLinearMap ℝ (fun x : E3 => ⟪x, u⟫) :=
    ⟨fun x y => inner_add_left x y u, fun c x => real_inner_smul_left x u c⟩
  have : P0 ⊆ {x : E3 | ⟪x, u⟫ ≤ h} :=
    convexHull_min (fun v hv' => hv v hv') (convex_halfSpace_le hl h)
  exact fun x hx => this hx

lemma vertex_le (i : Fin 8) : ∀ v ∈ V, ⟪v, N i⟫ ≤ H i := by
  intro v hv
  rw [mem_V] at hv
  fin_cases i <;> rcases hv with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp [N, H, inner_mk] <;> norm_num

lemma sqrt3_pos : 0 < 1 / Real.sqrt 3 := by positivity

lemma mem_face_of (i : Fin 8) (x : E3) (hx : x ∈ P0) (h : ⟪x, N i⟫ = H i) :
    x ∈ face P0 (U i) := by
  refine ⟨hx, fun y hy => ?_⟩
  unfold U
  rw [real_inner_smul_right, real_inner_smul_right, h]
  exact mul_le_mul_of_nonneg_left (le_of_vertices _ _ (vertex_le i) y hy) sqrt3_pos.le

lemma V_sub : ∀ v ∈ V, v ∈ P0 := fun v hv => subset_convexHull ℝ _ hv

lemma face_inner (i : Fin 8) (x : E3) (hx : x ∈ face P0 (U i)) : ⟪x, N i⟫ = H i := by
  apply le_antisymm (le_of_vertices _ _ (vertex_le i) x hx.1)
  have key : ∃ v ∈ V, ⟪v, N i⟫ = H i := by
    fin_cases i
    · exact ⟨mk 3 1 1, by simp [mem_V], by simp [N, H, inner_mk] <;> norm_num⟩
    · exact ⟨mk 3 1 1, by simp [mem_V], by simp [N, H, inner_mk] <;> norm_num⟩
    · exact ⟨mk 3 1 1, by simp [mem_V], by simp [N, H, inner_mk] <;> norm_num⟩
    · exact ⟨mk 3 (-1) (-1), by simp [mem_V], by simp [N, H, inner_mk] <;> norm_num⟩
    · exact ⟨mk 1 3 1, by simp [mem_V], by simp [N, H, inner_mk] <;> norm_num⟩
    · exact ⟨mk (-3) 1 (-1), by simp [mem_V], by simp [N, H, inner_mk] <;> norm_num⟩
    · exact ⟨mk (-3) (-1) 1, by simp [mem_V], by simp [N, H, inner_mk] <;> norm_num⟩
    · exact ⟨mk (-3) 1 (-1), by simp [mem_V], by simp [N, H, inner_mk] <;> norm_num⟩
  obtain ⟨v, hv, hvh⟩ := key
  have h2 := hx.2 v (V_sub v hv)
  unfold U at h2
  rw [real_inner_smul_right, real_inner_smul_right, hvh] at h2
  exact le_of_mul_le_mul_left h2 sqrt3_pos

lemma norm_N (i : Fin 8) : ‖N i‖ = Real.sqrt 3 := by
  fin_cases i <;> simp [N, mk, EuclideanSpace.norm_eq, Fin.sum_univ_three] <;> norm_num

lemma norm_U (i : Fin 8) : ‖U i‖ = 1 := by
  rw [U, norm_smul, norm_N, Real.norm_of_nonneg sqrt3_pos.le]
  exact one_div_mul_cancel (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))

/-- three points with a nonzero minor in the first two coordinates are not collinear -/
lemma not_col (a b c : E3)
    (h : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0) (s : Set E3)
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) : ¬ Collinear ℝ s := by
  intro hcol
  rw [collinear_iff_of_mem ha] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨r1, h1⟩ := hv b hb
  obtain ⟨r2, h2⟩ := hv c hc
  apply h
  have e1 : b 0 - a 0 = r1 * v 0 := by rw [h1]; simp
  have e2 : b 1 - a 1 = r1 * v 1 := by rw [h1]; simp
  have e3 : c 0 - a 0 = r2 * v 0 := by rw [h2]; simp
  have e4 : c 1 - a 1 = r2 * v 1 := by rw [h2]; simp
  rw [e1, e2, e3, e4]
  ring

lemma fv (i : Fin 8) (v : E3) (hv : v ∈ V) (h : ⟪v, N i⟫ = H i) : v ∈ face P0 (U i) :=
  mem_face_of i v (V_sub v hv) h

/-- Each `U i` is a face normal: its face contains three non-collinear vertices. -/
lemma isFaceNormal_U (i : Fin 8) : IsFaceNormal P0 (U i) := by
  refine ⟨norm_U i, ?_⟩
  fin_cases i
  · exact not_col (mk 3 1 1) (mk 1 3 1) (mk 1 1 3) (by simp <;> norm_num) _
      (fv 0 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
      (fv 0 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
      (fv 0 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
  · exact not_col (mk 3 1 1) (mk 1 3 1) (mk 3 (-1) (-1)) (by simp <;> norm_num) _
      (fv 1 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
      (fv 1 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
      (fv 1 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
  · exact not_col (mk 3 1 1) (mk 1 1 3) (mk 3 (-1) (-1)) (by simp <;> norm_num) _
      (fv 2 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
      (fv 2 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
      (fv 2 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
  · exact not_col (mk 3 (-1) (-1)) (mk 1 (-3) (-1)) (mk 1 (-1) (-3)) (by simp <;> norm_num) _
      (fv 3 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
      (fv 3 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
      (fv 3 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
  · exact not_col (mk 1 3 1) (mk 1 1 3) (mk (-3) 1 (-1)) (by simp <;> norm_num) _
      (fv 4 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
      (fv 4 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
      (fv 4 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
  · exact not_col (mk (-3) 1 (-1)) (mk (-1) 3 (-1)) (mk (-1) 1 (-3)) (by simp <;> norm_num) _
      (fv 5 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
      (fv 5 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
      (fv 5 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
  · exact not_col (mk (-3) (-1) 1) (mk (-1) (-3) 1) (mk (-1) (-1) 3) (by simp <;> norm_num) _
      (fv 6 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
      (fv 6 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
      (fv 6 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
  · exact not_col (mk (-3) 1 (-1)) (mk (-3) (-1) 1) (mk 1 (-3) (-1)) (by simp <;> norm_num) _
      (fv 7 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
      (fv 7 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))
      (fv 7 _ (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num))

lemma vertex_on_face (v : E3) (hv : v ∈ V) : ∃ i : Fin 8, v ∈ face P0 (U i) := by
  have hP := V_sub v hv
  rw [mem_V] at hv
  rcases hv with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
  first
  | (refine ⟨0, mem_face_of 0 _ hP ?_⟩; simp [N, H, inner_mk] <;> norm_num; done)
  | (refine ⟨3, mem_face_of 3 _ hP ?_⟩; simp [N, H, inner_mk] <;> norm_num; done)
  | (refine ⟨5, mem_face_of 5 _ hP ?_⟩; simp [N, H, inner_mk] <;> norm_num; done)
  | (refine ⟨6, mem_face_of 6 _ hP ?_⟩; simp [N, H, inner_mk] <;> norm_num; done)

lemma inner_coord (x y : E3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

lemma mk_inj (a b c d e f : ℝ) : mk a b c = mk d e f ↔ a = d ∧ b = e ∧ c = f := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun (congrArg WithLp.ofLp h) 0,
      by simpa using congrFun (congrArg WithLp.ofLp h) 1,
      by simpa using congrFun (congrArg WithLp.ofLp h) 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- the rotation by `2π/3` about the axis `n = (±1, ±1, ±1)`, in coordinates -/
noncomputable def Rf (n v : E3) : E3 :=
  mk ((-v 0 + n 1 * v 2 - n 2 * v 1 + (n 0 * v 0 + n 1 * v 1 + n 2 * v 2) * n 0) / 2)
    ((-v 1 + n 2 * v 0 - n 0 * v 2 + (n 0 * v 0 + n 1 * v 1 + n 2 * v 2) * n 1) / 2)
    ((-v 2 + n 0 * v 1 - n 1 * v 0 + (n 0 * v 0 + n 1 * v 1 + n 2 * v 2) * n 2) / 2)

lemma cos_val : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

lemma sin_val : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]

lemma rot_gen (q r : ℝ) (hqr : r * q = 1) (hq : q * q = 1 / 3) (n v : E3) :
    (-1 / 2 : ℝ) • v + (r / 2) • cross (q • n) v + ((1 - (-1 / 2)) * ⟪q • n, v⟫) • (q • n)
      = Rf n v := by
  rw [real_inner_smul_left, inner_coord]
  ext j
  fin_cases j
  · simp [cross, cross_apply, Rf]
    linear_combination ((n 1 * v 2 - n 2 * v 1) / 2) * hqr
      + (3 / 2 * (n 0 * v 0 + n 1 * v 1 + n 2 * v 2) * n 0) * hq
  · simp [cross, cross_apply, Rf]
    linear_combination ((n 2 * v 0 - n 0 * v 2) / 2) * hqr
      + (3 / 2 * (n 0 * v 0 + n 1 * v 1 + n 2 * v 2) * n 1) * hq
  · simp [cross, cross_apply, Rf]
    linear_combination ((n 0 * v 1 - n 1 * v 0) / 2) * hqr
      + (3 / 2 * (n 0 * v 0 + n 1 * v 1 + n 2 * v 2) * n 2) * hq

lemma rot_eq (i : Fin 8) (v : E3) : rotAxis (U i) (2 * Real.pi / 3) v = Rf (N i) v := by
  have hr : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hr0 : Real.sqrt 3 ≠ 0 := by positivity
  unfold rotAxis U
  rw [cos_val, sin_val]
  exact rot_gen _ _ (mul_one_div_cancel hr0) (by rw [div_mul_div_comm, one_mul, hr]) _ _

lemma Rf_sub (n x y : E3) : Rf n (x - y) = Rf n x - Rf n y := by
  unfold Rf
  rw [mk_sub, mk_inj]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

lemma Rf_add (n x y : E3) : Rf n (x + y) = Rf n x + Rf n y := by
  unfold Rf
  rw [mk_add, mk_inj]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

lemma Rf_smul (n : E3) (c : ℝ) (x : E3) : Rf n (c • x) = c • Rf n x := by
  unfold Rf
  rw [smul_mk, mk_inj]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

lemma Rf_inner (i : Fin 8) (x : E3) : ⟪Rf (N i) x, N i⟫ = ⟪x, N i⟫ := by
  fin_cases i <;> simp [N, Rf, inner_mk] <;> ring

lemma Rf_cube (i : Fin 8) (x : E3) : Rf (N i) (Rf (N i) (Rf (N i) x)) = x := by
  refine Eq.trans ?_ (eq_mk x).symm
  fin_cases i <;> simp [N, Rf, mk_inj] <;> refine ⟨?_, ?_, ?_⟩ <;> ring

lemma Rf_V (i : Fin 8) (v : E3) (hv : v ∈ V) : Rf (N i) v ∈ V := by
  rw [mem_V] at hv
  fin_cases i <;> rcases hv with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp [N, Rf, mem_V, mk_inj] <;> norm_num

lemma Rf_norm (i : Fin 8) (z : E3) : ‖Rf (N i) z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  fin_cases i <;> simp [N, Rf, Fin.sum_univ_three] <;> ring

lemma Rf_iso (i : Fin 8) : Isometry (Rf (N i)) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm, ← Rf_sub, Rf_norm]

lemma Rf_P0 (i : Fin 8) (x : E3) (hx : x ∈ P0) : Rf (N i) x ∈ P0 := by
  have hl : IsLinearMap ℝ (Rf (N i)) := ⟨Rf_add (N i), Rf_smul (N i)⟩
  have : P0 ⊆ Rf (N i) ⁻¹' P0 :=
    convexHull_min (fun v hv => V_sub _ (Rf_V i v hv))
      ((convex_convexHull ℝ _).is_linear_preimage hl)
  exact this hx

/-- For a centre rule, the twist of each of the 8 faces about its centre is the face itself: the
rotation about the axis through the origin maps the face onto itself and is an isometry, so it
fixes the centre, and then the rotation about the centre is the same map. -/
lemma twist_face (cen : Set E3 → E3) (hcen : IsCentreRule cen) (i : Fin 8) :
    rotAbout (cen (face P0 (U i))) (U i) (2 * Real.pi / 3) '' face P0 (U i) = face P0 (U i) := by
  have hF : ∀ x, x ∈ face P0 (U i) ↔ x ∈ P0 ∧ ⟪x, N i⟫ = H i := fun x =>
    ⟨fun h => ⟨h.1, face_inner i x h⟩, fun h => mem_face_of i x h.1 h.2⟩
  have hR : ∀ x ∈ face P0 (U i), Rf (N i) x ∈ face P0 (U i) := fun x hx =>
    (hF _).2 ⟨Rf_P0 i x ((hF x).1 hx).1, by rw [Rf_inner]; exact ((hF x).1 hx).2⟩
  have himg : Rf (N i) '' face P0 (U i) = face P0 (U i) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hR x hx
    · intro x hx
      exact ⟨Rf (N i) (Rf (N i) x), hR _ (hR x hx), Rf_cube i x⟩
  have hc := hcen P0 (U i) ⟨V, rfl, interior_nonempty⟩ (isFaceNormal_U i) (Rf (N i)) (Rf_iso i) himg
  have key : ∀ x, rotAbout (cen (face P0 (U i))) (U i) (2 * Real.pi / 3) x = Rf (N i) x := by
    intro x
    unfold rotAbout
    rw [rot_eq, Rf_sub, hc]
    abel
  rw [Set.image_congr (fun x _ => key x)]
  exact himg

/-- A point of the hull of a finite set where a linear form attains its bound over the set lies in
the hull of the points of the set attaining the bound. -/
lemma hull_max (s : Finset E3) (u : E3) (h : ℝ) (hs : ∀ v ∈ s, ⟪v, u⟫ ≤ h) (x : E3)
    (hx : x ∈ convexHull ℝ (s : Set E3)) (hxu : ⟪x, u⟫ = h) :
    x ∈ convexHull ℝ ((s.filter fun v => ⟪v, u⟫ = h : Finset E3) : Set E3) := by
  classical
  rw [Finset.mem_convexHull'] at hx ⊢
  obtain ⟨w, hw0, hw1, hwx⟩ := hx
  have hsum : ∑ y ∈ s, w y * (h - ⟪y, u⟫) = 0 := by
    have e : ⟪x, u⟫ = ∑ y ∈ s, w y * ⟪y, u⟫ := by
      rw [← hwx, sum_inner]
      simp [real_inner_smul_left]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, ← e, hxu]
    ring
  have hz : ∀ y ∈ s, w y * (h - ⟪y, u⟫) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun y hy => mul_nonneg (hw0 y hy) (sub_nonneg.2 (hs y hy)))).1 hsum
  have hw : ∀ y ∈ s, ⟪y, u⟫ ≠ h → w y = 0 := fun y hy hne => by
    rcases mul_eq_zero.1 (hz y hy) with h1 | h1
    · exact h1
    · exact absurd (sub_eq_zero.1 h1).symm hne
  refine ⟨w, fun y hy => hw0 y (Finset.mem_filter.1 hy).1, ?_, ?_⟩
  · rw [Finset.sum_filter_of_ne (fun y hy hne => by_contra fun hp => hne (hw y hy hp))]
    exact hw1
  · rw [Finset.sum_filter_of_ne (fun y hy hne => by_contra fun hp => hne (by
      rw [hw y hy hp, zero_smul]))]
    exact hwx

lemma vertex_inner (v : E3) (hv : v ∈ V) : ∀ w ∈ V, ⟪w, v⟫ ≤ 11 ∧ (⟪w, v⟫ = 11 → w = v) := by
  intro w hw
  rw [mem_V] at hv hw
  rcases hv with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    rcases hw with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp only [inner_mk, mk0, mk1, mk2, mk_inj] <;> norm_num

/-- A vertex in the hull of a finite subset of `P0` belongs to that subset (vertices are extreme:
`⟪·, v⟫` is at most `11` on `P0`, with equality only at `v`). -/
lemma ext_vertex (v : E3) (hv : v ∈ V) (T : Finset E3) (hT : ∀ t ∈ T, t ∈ P0)
    (hvT : v ∈ convexHull ℝ (T : Set E3)) : v ∈ T := by
  classical
  have hvv : ⟪v, v⟫ = 11 := by
    have h1 := (vertex_inner v hv v hv).1
    rw [mem_V] at hv
    rcases hv with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp only [inner_mk, mk0, mk1, mk2] <;> norm_num
  have h1 := hull_max T v 11
    (fun t ht => le_of_vertices v 11 (fun w hw => (vertex_inner v hv w hw).1) t (hT t ht)) v hvT hvv
  have hne : ((T.filter fun t => ⟪t, v⟫ = 11 : Finset E3) : Set E3).Nonempty := by
    exact (convexHull_nonempty_iff (𝕜 := ℝ)).1 ⟨v, h1⟩
  obtain ⟨t, ht⟩ := hne
  rw [Finset.mem_coe, Finset.mem_filter] at ht
  have h2 := hull_max V v 11 (fun w hw => (vertex_inner v hv w hw).1) t (hT t ht.1) ht.2
  have h3 : (V.filter fun w => ⟪w, v⟫ = 11) = {v} := by
    ext w
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun h => (vertex_inner v hv w h.1).2 h.2, fun h => by rw [h]; exact ⟨hv, hvv⟩⟩
  rw [h3, Finset.coe_singleton, convexHull_singleton, Set.mem_singleton_iff] at h2
  rw [← h2]
  exact ht.1

/-- `P0` is not a deltahedron: the face in direction `U 7` contains four distinct vertices, which
would all have to be among the three corners of a triangle. -/
lemma not_deltahedron : ¬ IsDeltahedron P0 := by
  classical
  intro hd
  obtain ⟨a, b, c, hface, -⟩ := hd (U 7) (isFaceNormal_U 7)
  have hcoe : (({a, b, c} : Finset E3) : Set E3) = {a, b, c} := by simp
  have hT : ∀ t ∈ ({a, b, c} : Finset E3), t ∈ P0 := by
    intro t ht
    have : t ∈ face P0 (U 7) := by
      rw [hface, ← hcoe]
      exact subset_convexHull ℝ _ ht
    exact this.1
  have hin : ∀ v ∈ V, ⟪v, N 7⟫ = H 7 → v ∈ ({a, b, c} : Finset E3) := by
    intro v hv hh
    refine ext_vertex v hv _ hT ?_
    rw [hcoe, ← hface]
    exact fv 7 v hv hh
  have h1 := hin (mk (-3) 1 (-1)) (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num)
  have h2 := hin (mk (-3) (-1) 1) (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num)
  have h3 := hin (mk 1 (-3) (-1)) (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num)
  have h4 := hin (mk (-1) (-3) 1) (by simp [mem_V]) (by simp [N, H, inner_mk] <;> norm_num)
  have hsub : ({mk (-3) 1 (-1), mk (-3) (-1) 1, mk 1 (-3) (-1), mk (-1) (-3) 1} : Finset E3)
      ⊆ {a, b, c} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  have hcard : ({mk (-3) 1 (-1), mk (-3) (-1) 1, mk 1 (-3) (-1), mk (-1) (-3) 1} : Finset E3).card
      = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton] <;> simp [mk_inj] <;> norm_num
  have := Finset.card_le_card hsub
  have h3' : ({a, b, c} : Finset E3).card ≤ 3 := Finset.card_le_three
  omega

lemma face_subset (P : Set E3) (u : E3) : face P u ⊆ P := fun _ hx => hx.1

/-- coordinates of the 12 vertices, by index -/
def cx : Fin 12 → ℝ := ![3, 3, -3, -3, 1, -1, 1, -1, 1, -1, 1, -1]
/-- second coordinates -/
def cy : Fin 12 → ℝ := ![1, -1, 1, -1, 3, 3, -3, -3, 1, -1, -1, 1]
/-- third coordinates -/
def cz : Fin 12 → ℝ := ![1, -1, -1, 1, 1, -1, -1, 1, 3, 3, -3, -3]

/-- `(x, y, z)` is a nonnegative multiple of one of the 8 sign vectors, in coordinates -/
abbrev D (x y z : ℝ) : Prop :=
  (0 ≤ x ∧ y = x ∧ z = x) ∨ (0 ≤ x ∧ y = x ∧ z = -x) ∨ (0 ≤ x ∧ y = -x ∧ z = x) ∨
  (0 ≤ x ∧ y = -x ∧ z = -x) ∨ (x ≤ 0 ∧ y = -x ∧ z = -x) ∨ (x ≤ 0 ∧ y = -x ∧ z = x) ∨
  (x ≤ 0 ∧ y = x ∧ z = -x) ∨ (x ≤ 0 ∧ y = x ∧ z = x)

lemma core_lt_0 (x y z m : ℝ) (g : ∀ k : Fin 12, cx k * x + cy k * y + cz k * z ≤ m)
    (j l : Fin 12) (hij : (0 : Fin 12) < j) (hjl : j < l)
    (hi : cx 0 * x + cy 0 * y + cz 0 * z = m) (hj : cx j * x + cy j * y + cz j * z = m)
    (hl : cx l * x + cy l * y + cz l * z = m) : D x y z := by
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  have g3 := g 3
  have g4 := g 4
  have g5 := g 5
  have g6 := g 6
  have g7 := g 7
  have g8 := g 8
  have g9 := g 9
  have g10 := g 10
  have g11 := g 11
  simp [cx, cy, cz] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  clear g
  fin_cases j <;> first | exact absurd hij (by decide) | skip
  all_goals fin_cases l <;> first | exact absurd hjl (by decide) | skip
  all_goals simp [cx, cy, cz] at hi hj hl
  all_goals first
    | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by linarith, by linarith, by linarith⟩))))))

lemma core_lt_1 (x y z m : ℝ) (g : ∀ k : Fin 12, cx k * x + cy k * y + cz k * z ≤ m)
    (j l : Fin 12) (hij : (1 : Fin 12) < j) (hjl : j < l)
    (hi : cx 1 * x + cy 1 * y + cz 1 * z = m) (hj : cx j * x + cy j * y + cz j * z = m)
    (hl : cx l * x + cy l * y + cz l * z = m) : D x y z := by
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  have g3 := g 3
  have g4 := g 4
  have g5 := g 5
  have g6 := g 6
  have g7 := g 7
  have g8 := g 8
  have g9 := g 9
  have g10 := g 10
  have g11 := g 11
  simp [cx, cy, cz] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  clear g
  fin_cases j <;> first | exact absurd hij (by decide) | skip
  all_goals fin_cases l <;> first | exact absurd hjl (by decide) | skip
  all_goals simp [cx, cy, cz] at hi hj hl
  all_goals first
    | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by linarith, by linarith, by linarith⟩))))))

lemma core_lt_2 (x y z m : ℝ) (g : ∀ k : Fin 12, cx k * x + cy k * y + cz k * z ≤ m)
    (j l : Fin 12) (hij : (2 : Fin 12) < j) (hjl : j < l)
    (hi : cx 2 * x + cy 2 * y + cz 2 * z = m) (hj : cx j * x + cy j * y + cz j * z = m)
    (hl : cx l * x + cy l * y + cz l * z = m) : D x y z := by
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  have g3 := g 3
  have g4 := g 4
  have g5 := g 5
  have g6 := g 6
  have g7 := g 7
  have g8 := g 8
  have g9 := g 9
  have g10 := g 10
  have g11 := g 11
  simp [cx, cy, cz] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  clear g
  fin_cases j <;> first | exact absurd hij (by decide) | skip
  all_goals fin_cases l <;> first | exact absurd hjl (by decide) | skip
  all_goals simp [cx, cy, cz] at hi hj hl
  all_goals first
    | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by linarith, by linarith, by linarith⟩))))))

lemma core_lt_3 (x y z m : ℝ) (g : ∀ k : Fin 12, cx k * x + cy k * y + cz k * z ≤ m)
    (j l : Fin 12) (hij : (3 : Fin 12) < j) (hjl : j < l)
    (hi : cx 3 * x + cy 3 * y + cz 3 * z = m) (hj : cx j * x + cy j * y + cz j * z = m)
    (hl : cx l * x + cy l * y + cz l * z = m) : D x y z := by
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  have g3 := g 3
  have g4 := g 4
  have g5 := g 5
  have g6 := g 6
  have g7 := g 7
  have g8 := g 8
  have g9 := g 9
  have g10 := g 10
  have g11 := g 11
  simp [cx, cy, cz] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  clear g
  fin_cases j <;> first | exact absurd hij (by decide) | skip
  all_goals fin_cases l <;> first | exact absurd hjl (by decide) | skip
  all_goals simp [cx, cy, cz] at hi hj hl
  all_goals first
    | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by linarith, by linarith, by linarith⟩))))))

lemma core_lt_4 (x y z m : ℝ) (g : ∀ k : Fin 12, cx k * x + cy k * y + cz k * z ≤ m)
    (j l : Fin 12) (hij : (4 : Fin 12) < j) (hjl : j < l)
    (hi : cx 4 * x + cy 4 * y + cz 4 * z = m) (hj : cx j * x + cy j * y + cz j * z = m)
    (hl : cx l * x + cy l * y + cz l * z = m) : D x y z := by
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  have g3 := g 3
  have g4 := g 4
  have g5 := g 5
  have g6 := g 6
  have g7 := g 7
  have g8 := g 8
  have g9 := g 9
  have g10 := g 10
  have g11 := g 11
  simp [cx, cy, cz] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  clear g
  fin_cases j <;> first | exact absurd hij (by decide) | skip
  all_goals fin_cases l <;> first | exact absurd hjl (by decide) | skip
  all_goals simp [cx, cy, cz] at hi hj hl
  all_goals first
    | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by linarith, by linarith, by linarith⟩))))))

lemma core_lt_5 (x y z m : ℝ) (g : ∀ k : Fin 12, cx k * x + cy k * y + cz k * z ≤ m)
    (j l : Fin 12) (hij : (5 : Fin 12) < j) (hjl : j < l)
    (hi : cx 5 * x + cy 5 * y + cz 5 * z = m) (hj : cx j * x + cy j * y + cz j * z = m)
    (hl : cx l * x + cy l * y + cz l * z = m) : D x y z := by
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  have g3 := g 3
  have g4 := g 4
  have g5 := g 5
  have g6 := g 6
  have g7 := g 7
  have g8 := g 8
  have g9 := g 9
  have g10 := g 10
  have g11 := g 11
  simp [cx, cy, cz] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  clear g
  fin_cases j <;> first | exact absurd hij (by decide) | skip
  all_goals fin_cases l <;> first | exact absurd hjl (by decide) | skip
  all_goals simp [cx, cy, cz] at hi hj hl
  all_goals first
    | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by linarith, by linarith, by linarith⟩))))))

lemma core_lt_6 (x y z m : ℝ) (g : ∀ k : Fin 12, cx k * x + cy k * y + cz k * z ≤ m)
    (j l : Fin 12) (hij : (6 : Fin 12) < j) (hjl : j < l)
    (hi : cx 6 * x + cy 6 * y + cz 6 * z = m) (hj : cx j * x + cy j * y + cz j * z = m)
    (hl : cx l * x + cy l * y + cz l * z = m) : D x y z := by
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  have g3 := g 3
  have g4 := g 4
  have g5 := g 5
  have g6 := g 6
  have g7 := g 7
  have g8 := g 8
  have g9 := g 9
  have g10 := g 10
  have g11 := g 11
  simp [cx, cy, cz] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  clear g
  fin_cases j <;> first | exact absurd hij (by decide) | skip
  all_goals fin_cases l <;> first | exact absurd hjl (by decide) | skip
  all_goals simp [cx, cy, cz] at hi hj hl
  all_goals first
    | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by linarith, by linarith, by linarith⟩))))))

lemma core_lt_7 (x y z m : ℝ) (g : ∀ k : Fin 12, cx k * x + cy k * y + cz k * z ≤ m)
    (j l : Fin 12) (hij : (7 : Fin 12) < j) (hjl : j < l)
    (hi : cx 7 * x + cy 7 * y + cz 7 * z = m) (hj : cx j * x + cy j * y + cz j * z = m)
    (hl : cx l * x + cy l * y + cz l * z = m) : D x y z := by
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  have g3 := g 3
  have g4 := g 4
  have g5 := g 5
  have g6 := g 6
  have g7 := g 7
  have g8 := g 8
  have g9 := g 9
  have g10 := g 10
  have g11 := g 11
  simp [cx, cy, cz] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  clear g
  fin_cases j <;> first | exact absurd hij (by decide) | skip
  all_goals fin_cases l <;> first | exact absurd hjl (by decide) | skip
  all_goals simp [cx, cy, cz] at hi hj hl
  all_goals first
    | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by linarith, by linarith, by linarith⟩))))))

lemma core_lt_8 (x y z m : ℝ) (g : ∀ k : Fin 12, cx k * x + cy k * y + cz k * z ≤ m)
    (j l : Fin 12) (hij : (8 : Fin 12) < j) (hjl : j < l)
    (hi : cx 8 * x + cy 8 * y + cz 8 * z = m) (hj : cx j * x + cy j * y + cz j * z = m)
    (hl : cx l * x + cy l * y + cz l * z = m) : D x y z := by
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  have g3 := g 3
  have g4 := g 4
  have g5 := g 5
  have g6 := g 6
  have g7 := g 7
  have g8 := g 8
  have g9 := g 9
  have g10 := g 10
  have g11 := g 11
  simp [cx, cy, cz] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  clear g
  fin_cases j <;> first | exact absurd hij (by decide) | skip
  all_goals fin_cases l <;> first | exact absurd hjl (by decide) | skip
  all_goals simp [cx, cy, cz] at hi hj hl
  all_goals first
    | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by linarith, by linarith, by linarith⟩))))))

lemma core_lt_9 (x y z m : ℝ) (g : ∀ k : Fin 12, cx k * x + cy k * y + cz k * z ≤ m)
    (j l : Fin 12) (hij : (9 : Fin 12) < j) (hjl : j < l)
    (hi : cx 9 * x + cy 9 * y + cz 9 * z = m) (hj : cx j * x + cy j * y + cz j * z = m)
    (hl : cx l * x + cy l * y + cz l * z = m) : D x y z := by
  have g0 := g 0
  have g1 := g 1
  have g2 := g 2
  have g3 := g 3
  have g4 := g 4
  have g5 := g 5
  have g6 := g 6
  have g7 := g 7
  have g8 := g 8
  have g9 := g 9
  have g10 := g 10
  have g11 := g 11
  simp [cx, cy, cz] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  clear g
  fin_cases j <;> first | exact absurd hij (by decide) | skip
  all_goals fin_cases l <;> first | exact absurd hjl (by decide) | skip
  all_goals simp [cx, cy, cz] at hi hj hl
  all_goals first
    | exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    | exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨by linarith, by linarith, by linarith⟩))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by linarith, by linarith, by linarith⟩))))))

lemma core_lt (x y z m : ℝ) (g : ∀ k : Fin 12, cx k * x + cy k * y + cz k * z ≤ m)
    (i j l : Fin 12) (hij : i < j) (hjl : j < l)
    (hi : cx i * x + cy i * y + cz i * z = m) (hj : cx j * x + cy j * y + cz j * z = m)
    (hl : cx l * x + cy l * y + cz l * z = m) : D x y z := by
  fin_cases i
  · exact core_lt_0 x y z m g j l hij hjl hi hj hl
  · exact core_lt_1 x y z m g j l hij hjl hi hj hl
  · exact core_lt_2 x y z m g j l hij hjl hi hj hl
  · exact core_lt_3 x y z m g j l hij hjl hi hj hl
  · exact core_lt_4 x y z m g j l hij hjl hi hj hl
  · exact core_lt_5 x y z m g j l hij hjl hi hj hl
  · exact core_lt_6 x y z m g j l hij hjl hi hj hl
  · exact core_lt_7 x y z m g j l hij hjl hi hj hl
  · exact core_lt_8 x y z m g j l hij hjl hi hj hl
  · exact core_lt_9 x y z m g j l hij hjl hi hj hl
  · exact ((by decide : ∀ a b : Fin 12, (10 : Fin 12) < a → a < b → False) j l hij hjl).elim
  · exact ((by decide : ∀ a : Fin 12, (11 : Fin 12) < a → False) j hij).elim

lemma core_ne (x y z m : ℝ) (g : ∀ k : Fin 12, cx k * x + cy k * y + cz k * z ≤ m)
    (i j l : Fin 12) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hi : cx i * x + cy i * y + cz i * z = m) (hj : cx j * x + cy j * y + cz j * z = m)
    (hl : cx l * x + cy l * y + cz l * z = m) : D x y z := by
  rcases lt_or_gt_of_ne hij with a | a <;> rcases lt_or_gt_of_ne hil with b | b <;>
    rcases lt_or_gt_of_ne hjl with c | c
  · exact core_lt x y z m g i j l a c hi hj hl
  · exact core_lt x y z m g i l j b c hi hl hj
  · exact absurd (a.trans (c.trans b)) (lt_irrefl _)
  · exact core_lt x y z m g l i j b a hl hi hj
  · exact core_lt x y z m g j i l a b hj hi hl
  · exact absurd (a.trans (b.trans c)) (lt_irrefl _)
  · exact core_lt x y z m g j l i c b hj hl hi
  · exact core_lt x y z m g l j i c a hl hj hi

lemma vtx_idx (v : E3) (hv : v ∈ V) : ∃ k : Fin 12, v = mk (cx k) (cy k) (cz k) := by
  rw [mem_V] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by simp [cx, cy, cz]⟩
  · exact ⟨1, by simp [cx, cy, cz]⟩
  · exact ⟨2, by simp [cx, cy, cz]⟩
  · exact ⟨3, by simp [cx, cy, cz]⟩
  · exact ⟨4, by simp [cx, cy, cz]⟩
  · exact ⟨5, by simp [cx, cy, cz]⟩
  · exact ⟨6, by simp [cx, cy, cz]⟩
  · exact ⟨7, by simp [cx, cy, cz]⟩
  · exact ⟨8, by simp [cx, cy, cz]⟩
  · exact ⟨9, by simp [cx, cy, cz]⟩
  · exact ⟨10, by simp [cx, cy, cz]⟩
  · exact ⟨11, by simp [cx, cy, cz]⟩

lemma vtx_mem (k : Fin 12) : mk (cx k) (cy k) (cz k) ∈ V := by
  fin_cases k <;> simp [cx, cy, cz, mem_V]

lemma fin_of (u : E3) (n : Fin 8) (t : ℝ) (ht : 0 ≤ t) (h0 : u 0 = t * N n 0)
    (h1 : u 1 = t * N n 1) (h2 : u 2 = t * N n 2) : ∃ i : Fin 8, ∃ t : ℝ, 0 ≤ t ∧ u = t • N i := by
  refine ⟨n, t, ht, ?_⟩
  calc u = mk (u 0) (u 1) (u 2) := eq_mk u
    _ = mk (t * N n 0) (t * N n 1) (t * N n 2) := by rw [h0, h1, h2]
    _ = t • mk (N n 0) (N n 1) (N n 2) := (smul_mk _ _ _ _).symm
    _ = t • N n := by rw [← eq_mk (N n)]

/-- The finite core of the classification of the faces.
If three distinct vertices `a, b, c` of the truncated tetrahedron all maximize `⟪·, u⟫` over the
vertex set `V`, then `u` is a nonnegative multiple of one of the 8 sign vectors `N i`.
Paper proof: `u` is orthogonal to `b - a` and `c - a`, so `u = t • w` with
`w = (b - a) × (c - a) ≠ 0` (no three vertices are collinear); `⟪v - a, u⟫ ≤ 0` for all `v ∈ V`
forces `t = 0` unless the plane through `a, b, c` is a supporting plane, and the supporting planes
through three vertices are exactly the 8 face planes `⟪x, N i⟫ = H i`.
Alternative: `u = l0 • N j0 + l1 • N j1 + l2 • N j2` with `l ≥ 0`, where `j0, j1, j2` are the three
faces at `a` (from the inequalities at the three neighbours of `a`); `b` and `c` maximize, so
`l j = 0` for every face `j` at `a` not containing `b` (resp. `c`), and three distinct vertices
lie on at most one common face. -/
lemma finite_core (u a b c : E3) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (h1 : ⟪b, u⟫ = ⟪a, u⟫) (h2 : ⟪c, u⟫ = ⟪a, u⟫)
    (hmax : ∀ v ∈ V, ⟪v, u⟫ ≤ ⟪a, u⟫) : ∃ i : Fin 8, ∃ t : ℝ, 0 ≤ t ∧ u = t • N i := by
  obtain ⟨i, rfl⟩ := vtx_idx a ha
  obtain ⟨j, rfl⟩ := vtx_idx b hb
  obtain ⟨l, rfl⟩ := vtx_idx c hc
  have hij : i ≠ j := fun e => hab (by rw [e])
  have hil : i ≠ l := fun e => hac (by rw [e])
  have hjl : j ≠ l := fun e => hbc (by rw [e])
  simp only [mk_inner] at h1 h2
  have g : ∀ k : Fin 12, cx k * u 0 + cy k * u 1 + cz k * u 2
      ≤ cx i * u 0 + cy i * u 1 + cz i * u 2 := fun k => by
    have h := hmax _ (vtx_mem k)
    simpa only [mk_inner] using h
  rcases core_ne (u 0) (u 1) (u 2) _ g i j l hij hil hjl rfl h1 h2 with
    ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩ | ⟨p, q, r⟩
  · exact fin_of u 0 (u 0) p (by simp [N]) (by simp [N] <;> linarith) (by simp [N] <;> linarith)
  · exact fin_of u 1 (u 0) p (by simp [N]) (by simp [N] <;> linarith) (by simp [N] <;> linarith)
  · exact fin_of u 2 (u 0) p (by simp [N]) (by simp [N] <;> linarith) (by simp [N] <;> linarith)
  · exact fin_of u 3 (u 0) p (by simp [N]) (by simp [N] <;> linarith) (by simp [N] <;> linarith)
  · exact fin_of u 4 (-u 0) (by linarith) (by simp [N]) (by simp [N] <;> linarith)
      (by simp [N] <;> linarith)
  · exact fin_of u 5 (-u 0) (by linarith) (by simp [N]) (by simp [N] <;> linarith)
      (by simp [N] <;> linarith)
  · exact fin_of u 6 (-u 0) (by linarith) (by simp [N]) (by simp [N] <;> linarith)
      (by simp [N] <;> linarith)
  · exact fin_of u 7 (-u 0) (by linarith) (by simp [N]) (by simp [N] <;> linarith)
      (by simp [N] <;> linarith)

/-- Classification of the faces (from `finite_core`). If the face of `P0` in a unit direction `u`
is not contained in a line, then `u` is one of the 8 normals `U i`: the face lies in the convex
hull of the vertices maximizing `⟪·, u⟫`, so there are at least three of them. -/
lemma face_normal_classification (u : E3) (h : IsFaceNormal P0 u) : ∃ i : Fin 8, u = U i := by
  classical
  obtain ⟨hn, hcol⟩ := h
  obtain ⟨v0, hv0, hmax⟩ := V.exists_max_image (fun v => ⟪v, u⟫) ⟨mk 3 1 1, by simp [mem_V]⟩
  have hsub : face P0 u ⊆
      convexHull ℝ ((V.filter fun v => ⟪v, u⟫ = ⟪v0, u⟫ : Finset E3) : Set E3) := by
    intro x hx
    exact hull_max V u _ hmax x hx.1
      (le_antisymm (le_of_vertices u _ hmax x hx.1) (hx.2 v0 (V_sub v0 hv0)))
  have hcard : 2 < (V.filter fun v => ⟪v, u⟫ = ⟪v0, u⟫).card := by
    by_contra hle
    apply hcol
    have hq : ∃ q : E3, ∀ w ∈ V.filter (fun v => ⟪v, u⟫ = ⟪v0, u⟫), w = v0 ∨ w = q := by
      by_cases hex : ∃ q ∈ V.filter (fun v => ⟪v, u⟫ = ⟪v0, u⟫), q ≠ v0
      · obtain ⟨q, hqM, hq0⟩ := hex
        refine ⟨q, fun w hw => ?_⟩
        by_contra hcon
        push_neg at hcon
        exact hle (Finset.two_lt_card.2 ⟨v0, Finset.mem_filter.2 ⟨hv0, rfl⟩, q, hqM, w, hw,
          fun e => hq0 e.symm, fun e => hcon.1 e.symm, fun e => hcon.2 e.symm⟩)
      · push_neg at hex
        exact ⟨v0, fun w hw => Or.inl (hex w hw)⟩
    obtain ⟨q, hq⟩ := hq
    have hsub2 : face P0 u ⊆ segment ℝ v0 q := by
      rw [← convexHull_pair]
      refine hsub.trans (convexHull_mono ?_)
      intro w hw
      rcases hq w hw with e | e
      · exact Or.inl e
      · exact Or.inr e
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨v0, q - v0, fun x hx => ?_⟩
    have hx2 := hsub2 hx
    rw [segment_eq_image'] at hx2
    obtain ⟨θ, -, rfl⟩ := hx2
    exact ⟨θ, by rw [vadd_eq_add, add_comm]⟩
  obtain ⟨a, haM, b, hbM, c, hcM, hab, hac, hbc⟩ := Finset.two_lt_card.1 hcard
  rw [Finset.mem_filter] at haM hbM hcM
  obtain ⟨i, t, ht, rfl⟩ := finite_core u a b c haM.1 hbM.1 hcM.1 hab hac hbc
    (by rw [hbM.2, haM.2]) (by rw [hcM.2, haM.2]) (fun v hv => by rw [haM.2]; exact hmax v hv)
  refine ⟨i, ?_⟩
  rw [norm_smul, norm_N, Real.norm_of_nonneg ht] at hn
  have hr0 : Real.sqrt 3 ≠ 0 := by positivity
  have : t = 1 / Real.sqrt 3 := by
    field_simp
    exact hn
  rw [this, U]

/-- The twist fixes `P0`. -/
lemma twist_eq (cen : Set E3 → E3) (hcen : IsCentreRule cen) :
    twist cen (2 * Real.pi / 3) P0 = P0 := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨u, hu, hx⟩ := hx
    obtain ⟨i, rfl⟩ := face_normal_classification u hu
    rw [twist_face cen hcen i] at hx
    exact face_subset _ _ hx
  · refine convexHull_mono ?_
    intro v hv
    obtain ⟨i, hi⟩ := vertex_on_face v hv
    simp only [Set.mem_iUnion]
    refine ⟨U i, isFaceNormal_U i, ?_⟩
    rw [twist_face cen hcen i]
    exact hi

end OMA.P_mo_336522

theorem OMA.solution : type_of% @OMA.S_mo_336522.main := by
  refine ⟨OMA.P_mo_336522.P0, ⟨OMA.P_mo_336522.V, rfl, OMA.P_mo_336522.interior_nonempty⟩,
    OMA.P_mo_336522.not_deltahedron, ?_⟩
  intro cen hcen
  refine ⟨1, le_refl 1, 1, one_pos, AffineIsometryEquiv.refl ℝ _, ?_, ?_⟩
  · simp
  · rw [Function.iterate_one, OMA.P_mo_336522.twist_eq cen hcen]
    simp
