import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1

open scoped BigOperators InnerProductSpace


abbrev E := EuclideanSpace ℝ (Fin 8)

/-- Polarized Jacobi operators J x y of a curvature tensor whose Jacobi operators are projections
of rank three on the unit sphere. -/
structure Good (J : E → E → E → E) : Prop where
  sy : ∀ x y z, J x y z = J y x z
  a1 : ∀ x x' y z, J (x + x') y z = J x y z + J x' y z
  s1 : ∀ (c : ℝ) x y z, J (c • x) y z = c • J x y z
  a3 : ∀ x y z z', J x y (z + z') = J x y z + J x y z'
  s3 : ∀ (c : ℝ) x y z, J x y (c • z) = c • J x y z
  sa : ∀ x y z t, ⟪J x y z, t⟫_ℝ = ⟪z, J x y t⟫_ℝ
  bi : ∀ x y z, J x y z + J y z x + J z x y = 0
  pr : ∀ x y z t, ⟪J x y z, t⟫_ℝ = ⟪J z t x, y⟫_ℝ
  sq : ∀ x z, J x x (J x x z) = ⟪x, x⟫_ℝ • J x x z
  t1 : ∀ u, ⟪u, u⟫_ℝ = 1 → ∃ e : Fin 3 → E, Orthonormal ℝ e ∧ (∀ i, J u u (e i) = e i) ∧
    ∀ z, (∀ i, ⟪z, e i⟫_ℝ = 0) → J u u z = 0

variable {J : E → E → E → E}

lemma Good.a2 (h : Good J) (x y y' z : E) : J x (y + y') z = J x y z + J x y' z := by
  rw [h.sy, h.a1, h.sy y, h.sy y']

lemma Good.s2 (h : Good J) (c : ℝ) (x y z : E) : J x (c • y) z = c • J x y z := by
  rw [h.sy, h.s1, h.sy y]

lemma Good.P1 (h : Good J) (x y z : E) : J x x (J x y z) + J x y (J x x z) =
    ⟪x, x⟫_ℝ • J x y z + ⟪x, y⟫_ℝ • J x x z := by
  have e := fun t : ℝ => h.sq (x + t • y) z
  simp only [h.a1, h.a2, h.s1, h.s2, h.a3, h.s3, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, h.sy y x, real_inner_comm x y] at e
  have e1 := e 1
  have e2 := e (-1)
  have e3 := e 2
  have e4 := e (-2)
  linear_combination (norm := module) (1 / 3 : ℝ) • e1 - (1 / 3 : ℝ) • e2 - (1 / 24 : ℝ) • e3 +
    (1 / 24 : ℝ) • e4

lemma Good.P2 (h : Good J) (x y z : E) :
    J x x (J y y z) + J y y (J x x z) + (4 : ℝ) • J x y (J x y z) =
    ⟪x, x⟫_ℝ • J y y z + ⟪y, y⟫_ℝ • J x x z + (4 * ⟪x, y⟫_ℝ) • J x y z := by
  have e := fun t : ℝ => h.sq (x + t • y) z
  simp only [h.a1, h.a2, h.s1, h.s2, h.a3, h.s3, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, h.sy y x, real_inner_comm x y] at e
  have e1 := e 1
  have e2 := e (-1)
  have e3 := h.sq x z
  have e4 := h.sq y z
  linear_combination (norm := module) (1 / 2 : ℝ) • e1 + (1 / 2 : ℝ) • e2 - e3 - e4

lemma Good.PG (h : Good J) (v u b z : E) :
    J v v (J u b z) + J u b (J v v z) + (2 : ℝ) • J v u (J v b z) + (2 : ℝ) • J v b (J v u z) =
    ⟪v, v⟫_ℝ • J u b z + ⟪u, b⟫_ℝ • J v v z + (2 * ⟪v, u⟫_ℝ) • J v b z +
      (2 * ⟪v, b⟫_ℝ) • J v u z := by
  have e := h.P2 v (u + b) z
  simp only [h.a1, h.a2, h.s1, h.s2, h.a3, h.s3, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, h.sy b u, real_inner_comm u b] at e
  have e3 := h.P2 v u z
  have e4 := h.P2 v b z
  linear_combination (norm := module) (1 / 2 : ℝ) • e - (1 / 2 : ℝ) • e3 - (1 / 2 : ℝ) • e4

lemma Good.xyx (h : Good J) (x y : E) : J x y x = (-1 / 2 : ℝ) • J x x y := by
  have e := h.bi x y x
  rw [h.sy y x x] at e
  linear_combination (norm := module) (1 / 2 : ℝ) • e

lemma Good.xxx (h : Good J) (x : E) : J x x x = 0 := by
  have e := h.bi x x x
  linear_combination (norm := module) (1 / 3 : ℝ) • e

lemma Good.nn (h : Good J) (x z : E) :
    ⟪J x x z, J x x z⟫_ℝ = ⟪x, x⟫_ℝ * ⟪J x x z, z⟫_ℝ := by
  rw [← h.sa, h.sq, real_inner_smul_left]

lemma Good.N (h : Good J) (x y z : E) :
    4 * ⟪J x y z, J x y z⟫_ℝ + 2 * ⟪J x x z, J y y z⟫_ℝ =
      ⟪x, x⟫_ℝ * ⟪J y y z, z⟫_ℝ + ⟪y, y⟫_ℝ * ⟪J x x z, z⟫_ℝ + 4 * ⟪x, y⟫_ℝ * ⟪J x y z, z⟫_ℝ := by
  have e := congrArg (fun t => ⟪t, z⟫_ℝ) (h.P2 x y z)
  simp only [inner_add_left, real_inner_smul_left] at e
  rw [h.sa x x, h.sa y y (J x x z), h.sa x y (J x y z), real_inner_comm (J x x z) (J y y z)] at e
  linarith

lemma Good.zero_of (h : Good J) {x z : E} (hz : ⟪J x x z, z⟫_ℝ = 0) : J x x z = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℝ), h.nn, hz, mul_zero]

lemma Good.nonneg (h : Good J) (x z : E) : 0 ≤ ⟪J x x z, z⟫_ℝ := by
  by_cases hx : ⟪x, x⟫_ℝ = 0
  · rw [inner_self_eq_zero (𝕜 := ℝ)] at hx
    have : J x x z = 0 := by
      have := h.s1 0 x x z
      rw [zero_smul, zero_smul] at this
      rw [hx] at this ⊢
      exact this
    rw [this, inner_zero_left]
  · have h1 : 0 < ⟪x, x⟫_ℝ := lt_of_le_of_ne real_inner_self_nonneg (Ne.symm hx)
    have h2 : 0 ≤ ⟪x, x⟫_ℝ * ⟪J x x z, z⟫_ℝ := by
      rw [← h.nn]; exact real_inner_self_nonneg
    exact nonneg_of_mul_nonneg_right h2 h1

lemma Good.du (h : Good J) {u z : E} (hz : J u u z = ⟪u, u⟫_ℝ • z) :
    J z z u = ⟪z, z⟫_ℝ • u := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  have e1 := h.nn z u
  have e2 : ⟪J z z u, u⟫_ℝ = ⟪u, u⟫_ℝ * ⟪z, z⟫_ℝ := by
    rw [h.pr, hz, real_inner_smul_left]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (J z z u) u, e1, e2]
  ring

lemma Good.dz (h : Good J) {u z : E} (hz : J u u z = 0) : J z z u = 0 := by
  apply h.zero_of
  rw [h.pr, hz, inner_zero_left]

/-- A unit vector kills everything orthogonal to a family that exhausts the trace three. -/
lemma Good.kill (h : Good J) {u : E} (hu : ⟪u, u⟫_ℝ = 1) {n : ℕ} (f : Fin n → E)
    (ho : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0) (hp : ∀ i, 0 < ⟪f i, f i⟫_ℝ)
    (hs : ∑ i, ⟪J u u (f i), f i⟫_ℝ / ⟪f i, f i⟫_ℝ = 3) {z : E} (hz : ∀ i, ⟪z, f i⟫_ℝ = 0) :
    J u u z = 0 := by
  obtain ⟨e, he, hJ, hk⟩ := h.t1 u hu
  have hee : ∀ i j, ⟪e i, e j⟫_ℝ = if i = j then 1 else 0 := fun i j =>
    (orthonormal_iff_ite.1 he) i j
  have hQ : ∀ y, ⟪J u u y, y⟫_ℝ = ∑ a, ⟪y, e a⟫_ℝ ^ 2 := by
    intro y
    have h0 : J u u (y + (-1 : ℝ) • ∑ a, ⟪y, e a⟫_ℝ • e a) = 0 := by
      apply hk
      intro i
      simp [inner_add_left, real_inner_smul_left, hee, Fin.sum_univ_three]
      fin_cases i <;> simp
    rw [h.a3, h.s3, Fin.sum_univ_three, h.a3, h.a3, h.s3, h.s3, h.s3, hJ, hJ, hJ] at h0
    have h1 : J u u y = ⟪y, e 0⟫_ℝ • e 0 + ⟪y, e 1⟫_ℝ • e 1 + ⟪y, e 2⟫_ℝ • e 2 := by
      linear_combination (norm := module) h0
    have c : ∀ a, ⟪e a, y⟫_ℝ = ⟪y, e a⟫_ℝ := fun a => real_inner_comm _ _
    rw [h1, Fin.sum_univ_three]
    simp only [inner_add_left, real_inner_smul_left, c]
    ring
  let r : Fin 3 → E := fun a => e a - ∑ i, (⟪f i, e a⟫_ℝ / ⟪f i, f i⟫_ℝ) • f i
  have hr : ∀ a, ⟪r a, r a⟫_ℝ = 1 - ∑ i, ⟪f i, e a⟫_ℝ ^ 2 / ⟪f i, f i⟫_ℝ := by
    intro a
    have h1 : ∀ i, ⟪r a, f i⟫_ℝ = 0 := by
      intro i
      simp only [r, inner_sub_left, sum_inner, real_inner_smul_left]
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [ho j i hj, mul_zero])
        (fun hi => absurd (Finset.mem_univ i) hi), div_mul_cancel₀ _ (hp i).ne',
        real_inner_comm, sub_self]
    have h2 : ⟪r a, r a⟫_ℝ = ⟪r a, e a⟫_ℝ := by
      have h2' : ⟪r a, e a - ∑ i, (⟪f i, e a⟫_ℝ / ⟪f i, f i⟫_ℝ) • f i⟫_ℝ = ⟪r a, e a⟫_ℝ := by
        rw [inner_sub_right, inner_sum, Finset.sum_eq_zero (fun i _ => by
          rw [real_inner_smul_right, h1, mul_zero]), sub_zero]
      exact h2'
    rw [h2]
    simp only [r, inner_sub_left, sum_inner, real_inner_smul_left, hee, if_true]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsum : ∑ a, ⟪r a, r a⟫_ℝ = 0 := by
    simp only [hr, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_div, ← hQ, hs]
    simp
  have hr0 : ∀ a, r a = 0 := by
    intro a
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => real_inner_self_nonneg (x := r a))).1 hsum a (Finset.mem_univ a)
    exact inner_self_eq_zero.1 this
  apply hk
  intro a
  have h3 : e a = ∑ i, (⟪f i, e a⟫_ℝ / ⟪f i, f i⟫_ℝ) • f i := sub_eq_zero.1 (hr0 a)
  rw [h3, inner_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_right, hz, mul_zero]

/-- An orthonormal frame v, w, x of the image of the Jacobi operator at the unit vector u. -/
structure Fr (J : E → E → E → E) (u v w x : E) : Prop where
  uu : ⟪u, u⟫_ℝ = 1
  vv : ⟪v, v⟫_ℝ = 1
  ww : ⟪w, w⟫_ℝ = 1
  xx : ⟪x, x⟫_ℝ = 1
  vw : ⟪v, w⟫_ℝ = 0
  vx : ⟪v, x⟫_ℝ = 0
  wx : ⟪w, x⟫_ℝ = 0
  jv : J u u v = v
  jw : J u u w = w
  jx : J u u x = x

lemma Fr.s12 {u v w x : E} (F : Fr J u v w x) : Fr J u w v x :=
  ⟨F.uu, F.ww, F.vv, F.xx, by rw [real_inner_comm]; exact F.vw, F.wx, F.vx, F.jw, F.jv, F.jx⟩

lemma Fr.s23 {u v w x : E} (F : Fr J u v w x) : Fr J u v x w :=
  ⟨F.uu, F.vv, F.xx, F.ww, F.vx, F.vw, by rw [real_inner_comm]; exact F.wx, F.jv, F.jx, F.jw⟩

lemma Good.perp (h : Good J) {u y : E} (hy : J u u y = y) : ⟪u, y⟫_ℝ = 0 := by
  rw [← hy, ← h.sa, h.xxx, inner_zero_left]

lemma Good.perp0 (h : Good J) {u y t : E} (hy : J u u y = 0) (ht : J u u t = t) :
    ⟪y, t⟫_ℝ = 0 := by
  rw [← ht, ← h.sa, hy, inner_zero_left]

lemma Fr.ex (h : Good J) {u v w x : E} (F : Fr J u v w x) {z : E} (h1 : ⟪z, v⟫_ℝ = 0)
    (h2 : ⟪z, w⟫_ℝ = 0) (h3 : ⟪z, x⟫_ℝ = 0) : J u u z = 0 := by
  have c1 := F.s12.vw
  have c2 : ⟪x, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.vx
  have c3 := F.s23.wx
  refine h.kill F.uu ![v, w, x] ?_ ?_ ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact F.vw | exact F.vx | exact F.wx | assumption
  · intro i
    fin_cases i
    · change (0 : ℝ) < ⟪v, v⟫_ℝ
      rw [F.vv]; exact one_pos
    · change (0 : ℝ) < ⟪w, w⟫_ℝ
      rw [F.ww]; exact one_pos
    · change (0 : ℝ) < ⟪x, x⟫_ℝ
      rw [F.xx]; exact one_pos
  · rw [Fin.sum_univ_three]
    change ⟪J u u v, v⟫_ℝ / ⟪v, v⟫_ℝ + ⟪J u u w, w⟫_ℝ / ⟪w, w⟫_ℝ + ⟪J u u x, x⟫_ℝ / ⟪x, x⟫_ℝ = 3
    rw [F.jv, F.jw, F.jx, F.vv, F.ww, F.xx]
    norm_num
  · intro i
    fin_cases i <;> simp [h1, h2, h3]

/-- Two orthonormal vectors in the image extend to a frame. -/
lemma Good.exfr (h : Good J) {u v w : E} (uu : ⟪u, u⟫_ℝ = 1) (vv : ⟪v, v⟫_ℝ = 1)
    (ww : ⟪w, w⟫_ℝ = 1) (vw : ⟪v, w⟫_ℝ = 0) (jv : J u u v = v) (jw : J u u w = w) :
    ∃ x, Fr J u v w x := by
  have wv : ⟪w, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact vw
  obtain ⟨e, he, hJ, hk⟩ := h.t1 u uu
  have hee : ∀ i, ⟪e i, e i⟫_ℝ = 1 := fun i => by
    rw [(orthonormal_iff_ite.1 he) i i, if_pos rfl]
  by_contra hcon
  have key : ∀ i, e i = ⟪e i, v⟫_ℝ • v + ⟪e i, w⟫_ℝ • w := by
    intro i
    by_contra hne
    apply hcon
    set d := e i - (⟪e i, v⟫_ℝ • v + ⟪e i, w⟫_ℝ • w) with hd
    have d0 : d ≠ 0 := sub_ne_zero.2 hne
    have dv : ⟪d, v⟫_ℝ = 0 := by
      simp only [hd, inner_sub_left, inner_add_left, real_inner_smul_left, vv, wv]; ring
    have dw : ⟪d, w⟫_ℝ = 0 := by
      simp only [hd, inner_sub_left, inner_add_left, real_inner_smul_left, ww, vw]; ring
    have jd : J u u d = d := by
      have : d = e i + (-1 : ℝ) • (⟪e i, v⟫_ℝ • v + ⟪e i, w⟫_ℝ • w) := by rw [hd]; module
      rw [this, h.a3, h.s3, h.a3, h.s3, h.s3, hJ, jv, jw]
    have hn : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 d0
    refine ⟨‖d‖⁻¹ • d, uu, vv, ww, ?_, vw, ?_, ?_, jv, jw, ?_⟩
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    · rw [real_inner_smul_right, real_inner_comm, dv, mul_zero]
    · rw [real_inner_smul_right, real_inner_comm, dw, mul_zero]
    · rw [h.s3, jd]
  have hli := he.linearIndependent
  have hsub : ∀ i, e i ∈ Submodule.span ℝ (Set.range ![v, w]) := by
    intro i
    rw [key i]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have h3 : Module.finrank ℝ (Submodule.span ℝ (Set.range e)) = 3 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have h4 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![v, w])) ≤ 2 := by
    have := finrank_range_le_card (R := ℝ) ![v, w]
    simpa [Set.finrank] using this
  have h5 := Submodule.finrank_mono (R := ℝ) (Submodule.span_le.2 (Set.range_subset_iff.2 hsub))
  omega

section Pair

variable {u v : E}

lemma Good.L1 (h : Good J) (uu : ⟪u, u⟫_ℝ = 1) (uv : ⟪u, v⟫_ℝ = 0) {y : E} (jy : J u u y = y) :
    J u u (J u v y) = 0 := by
  have e := h.P1 u v y
  rw [jy, uu, uv] at e
  linear_combination (norm := module) e

lemma Good.L3 (h : Good J) (jv : J u u v = v) {y : E} (vy : ⟪v, y⟫_ℝ = 0) :
    ⟪J u v y, u⟫_ℝ = 0 := by
  rw [h.sa, h.xyx, jv, real_inner_smul_right, real_inner_comm, vy, mul_zero]

lemma Good.L5 (h : Good J) (uu : ⟪u, u⟫_ℝ = 1) (vv : ⟪v, v⟫_ℝ = 1) (uv : ⟪u, v⟫_ℝ = 0) {y : E}
    (jy : J u u y = y) : (4 : ℝ) • J u v (J u v y) = y - J u u (J v v y) := by
  have e := h.P2 u v y
  rw [jy, uu, uv, vv] at e
  linear_combination (norm := module) e

lemma Good.L4 (h : Good J) (uu : ⟪u, u⟫_ℝ = 1) (vv : ⟪v, v⟫_ℝ = 1) (uv : ⟪u, v⟫_ℝ = 0) {y y' : E}
    (jy : J u u y = y) (jy' : J u u y' = y') :
    4 * ⟪J u v y, J u v y'⟫_ℝ = ⟪y, y'⟫_ℝ - ⟪J v v y, y'⟫_ℝ := by
  have e := congrArg (fun t => ⟪t, y'⟫_ℝ) (h.L5 uu vv uv jy)
  simp only [inner_sub_left, real_inner_smul_left] at e
  rw [h.sa u v, h.sa u u, jy'] at e
  exact e

lemma Good.L6 (h : Good J) (vv : ⟪v, v⟫_ℝ = 1) (uv : ⟪u, v⟫_ℝ = 0) (y : E) :
    J v v (J u v y) + J u v (J v v y) = J u v y := by
  have e := h.P1 v u y
  rw [vv, real_inner_comm, uv, h.sy v u, h.sy v u] at e
  linear_combination (norm := module) e

lemma Good.L7 (h : Good J) (vv : ⟪v, v⟫_ℝ = 1) (uv : ⟪u, v⟫_ℝ = 0) (y y' : E) :
    ⟪J u v y, J v v y'⟫_ℝ + ⟪J v v y, J u v y'⟫_ℝ = ⟪J u v y, y'⟫_ℝ := by
  have e := congrArg (fun t => ⟪t, y'⟫_ℝ) (h.L6 vv uv y)
  simp only [inner_add_left] at e
  rw [h.sa v v, h.sa u v (J v v y)] at e
  exact e

end Pair

section Frame

variable {u v w x : E}

lemma Fr.jvu (h : Good J) (F : Fr J u v w x) : J v v u = u := by
  have e := h.du (u := u) (z := v) (by rw [F.jv, F.uu, one_smul])
  rw [e, F.vv, one_smul]

lemma Fr.uv (h : Good J) (F : Fr J u v w x) : ⟪u, v⟫_ℝ = 0 := h.perp F.jv

lemma Fr.proj (h : Good J) (F : Fr J u v w x) (h0 : ⟪J v v w, x⟫_ℝ = 0) :
    J u u (J v v w) = ⟪J v v w, w⟫_ℝ • w := by
  have e : J u u (J v v w + (-⟪J v v w, w⟫_ℝ) • w) = 0 := by
    apply F.ex h
    · rw [inner_add_left, real_inner_smul_left, F.s12.vw, h.sa, h.xxx, inner_zero_right]; ring
    · rw [inner_add_left, real_inner_smul_left, F.ww]; ring
    · rw [inner_add_left, real_inner_smul_left, h0, F.wx]; ring
  rw [h.a3, h.s3, F.jw] at e
  linear_combination (norm := module) e

lemma Fr.aa (h : Good J) (F : Fr J u v w x) :
    4 * ⟪J u v w, J u v w⟫_ℝ = 1 - ⟪J v v w, w⟫_ℝ := by
  rw [h.L4 F.uu F.vv (F.uv h) F.jw F.jw, F.ww]

lemma Fr.ab (h : Good J) (F : Fr J u v w x) (h0 : ⟪J v v w, x⟫_ℝ = 0) :
    ⟪J u v w, J u v x⟫_ℝ = 0 := by
  have e := h.L4 F.uu F.vv (F.uv h) F.jw F.jx
  rw [F.wx, h0] at e
  linarith

lemma Fr.jaa (h : Good J) (F : Fr J u v w x) (h0 : ⟪J v v w, x⟫_ℝ = 0) :
    4 * ⟪J v v (J u v w), J u v w⟫_ℝ = (1 - ⟪J v v w, w⟫_ℝ) ^ 2 := by
  have e1 := h.L5 F.uu F.vv (F.uv h) F.jw
  rw [F.proj h h0] at e1
  have e2 := congrArg (fun t => ⟪t, J u v w⟫_ℝ) (h.L6 F.vv (F.uv h) w)
  simp only [inner_add_left] at e2
  rw [h.sa u v (J v v w)] at e2
  have e3 := congrArg (fun t => ⟪J v v w, t⟫_ℝ) e1
  simp only [real_inner_smul_right, inner_sub_right] at e3
  have e4 := F.aa h
  linear_combination 4 * e2 - e3 + e4

lemma Fr.a_u (h : Good J) (F : Fr J u v w x) : ⟪J u v w, u⟫_ℝ = 0 := h.L3 F.jv F.vw

lemma Fr.a_t (h : Good J) (F : Fr J u v w x) {t : E} (jt : J u u t = t) :
    ⟪J u v w, t⟫_ℝ = 0 := h.perp0 (h.L1 F.uu (F.uv h) F.jw) jt

/-- The Jacobi operator at v lives on u, w, x and the two mixed vectors. -/
lemma Fr.dkill (h : Good J) (F : Fr J u v w x) (h0 : ⟪J v v w, x⟫_ℝ = 0)
    (hq : ⟪J v v w, w⟫_ℝ < 1) (hm : ⟪J v v x, x⟫_ℝ < 1) {z : E} (z1 : ⟪z, u⟫_ℝ = 0)
    (z2 : ⟪z, w⟫_ℝ = 0) (z3 : ⟪z, x⟫_ℝ = 0) (z4 : ⟪z, J u v w⟫_ℝ = 0)
    (z5 : ⟪z, J u v x⟫_ℝ = 0) : J v v z = 0 := by
  have h0' : ⟪J v v x, w⟫_ℝ = 0 := by rw [h.sa, real_inner_comm]; exact h0
  have G := F.s23
  have uw := h.perp F.jw
  have ux := h.perp F.jx
  have a1 := F.a_u h
  have b1 := G.a_u h
  have a2 := F.a_t h F.jw
  have a3 := F.a_t h F.jx
  have b2 := G.a_t h F.jw
  have b3 := G.a_t h F.jx
  have ab := F.ab h h0
  have aa := F.aa h
  have bb := G.aa h
  have wu : ⟪w, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact uw
  have xu : ⟪x, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact ux
  have xw := G.wx
  have a1' : ⟪u, J u v w⟫_ℝ = 0 := by rw [real_inner_comm]; exact a1
  have a2' : ⟪w, J u v w⟫_ℝ = 0 := by rw [real_inner_comm]; exact a2
  have a3' : ⟪x, J u v w⟫_ℝ = 0 := by rw [real_inner_comm]; exact a3
  have b1' : ⟪u, J u v x⟫_ℝ = 0 := by rw [real_inner_comm]; exact b1
  have b2' : ⟪w, J u v x⟫_ℝ = 0 := by rw [real_inner_comm]; exact b2
  have b3' : ⟪x, J u v x⟫_ℝ = 0 := by rw [real_inner_comm]; exact b3
  have ab' : ⟪J u v x, J u v w⟫_ℝ = 0 := by rw [real_inner_comm]; exact ab
  have wx := F.wx
  refine h.kill F.vv ![u, w, x, J u v w, J u v x] ?_ ?_ ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption
  · intro i
    fin_cases i
    · change (0 : ℝ) < ⟪u, u⟫_ℝ
      rw [F.uu]; exact one_pos
    · change (0 : ℝ) < ⟪w, w⟫_ℝ
      rw [F.ww]; exact one_pos
    · change (0 : ℝ) < ⟪x, x⟫_ℝ
      rw [F.xx]; exact one_pos
    · change (0 : ℝ) < ⟪J u v w, J u v w⟫_ℝ
      linarith
    · change (0 : ℝ) < ⟪J u v x, J u v x⟫_ℝ
      linarith
  · rw [Fin.sum_univ_five]
    change ⟪J v v u, u⟫_ℝ / ⟪u, u⟫_ℝ + ⟪J v v w, w⟫_ℝ / ⟪w, w⟫_ℝ + ⟪J v v x, x⟫_ℝ / ⟪x, x⟫_ℝ +
      ⟪J v v (J u v w), J u v w⟫_ℝ / ⟪J u v w, J u v w⟫_ℝ +
      ⟪J v v (J u v x), J u v x⟫_ℝ / ⟪J u v x, J u v x⟫_ℝ = 3
    have ja := F.jaa h h0
    have jb := G.jaa h h0'
    rw [F.jvu h, F.uu, F.ww, F.xx]
    have q1 : ⟪J v v (J u v w), J u v w⟫_ℝ / ⟪J u v w, J u v w⟫_ℝ = 1 - ⟪J v v w, w⟫_ℝ := by
      rw [div_eq_iff (by linarith)]
      linear_combination (1 / 4 : ℝ) * ja - (1 / 4 : ℝ) * (1 - ⟪J v v w, w⟫_ℝ) * aa
    have q2 : ⟪J v v (J u v x), J u v x⟫_ℝ / ⟪J u v x, J u v x⟫_ℝ = 1 - ⟪J v v x, x⟫_ℝ := by
      rw [div_eq_iff (by linarith)]
      linear_combination (1 / 4 : ℝ) * jb - (1 / 4 : ℝ) * (1 - ⟪J v v x, x⟫_ℝ) * bb
    rw [q1, q2]
    ring
  · intro i
    fin_cases i <;> assumption

/-- The value of the Jacobi operator at v on w. -/
lemma Fr.dval (h : Good J) (F : Fr J u v w x) (h0 : ⟪J v v w, x⟫_ℝ = 0)
    (hq : ⟪J v v w, w⟫_ℝ < 1) (hm : ⟪J v v x, x⟫_ℝ < 1) :
    J v v w = ⟪J v v w, w⟫_ℝ • w +
      (4 * ⟪J v v w, J u v x⟫_ℝ / (1 - ⟪J v v x, x⟫_ℝ)) • J u v x := by
  have G := F.s23
  have bb := G.aa h
  have hne : (1 - ⟪J v v x, x⟫_ℝ) ≠ 0 := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = J v v w + (-⟪J v v w, w⟫_ℝ) • w +
      (-(4 * ⟪J v v w, J u v x⟫_ℝ / (1 - ⟪J v v x, x⟫_ℝ))) • J u v x := ⟨_, rfl⟩
  have ex : ∀ t, ⟪r, t⟫_ℝ = ⟪J v v w, t⟫_ℝ - ⟪J v v w, w⟫_ℝ * ⟪w, t⟫_ℝ -
      (4 * ⟪J v v w, J u v x⟫_ℝ / (1 - ⟪J v v x, x⟫_ℝ)) * ⟪J u v x, t⟫_ℝ := by
    intro t
    rw [hr]
    simp only [inner_add_left, real_inner_smul_left]
    ring
  have wu : ⟪w, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.perp F.jw
  have r1 : ⟪r, u⟫_ℝ = 0 := by
    rw [ex, h.sa, F.jvu h, wu, G.a_u h]; ring
  have r2 : ⟪r, w⟫_ℝ = 0 := by
    rw [ex, F.ww, G.a_t h F.jw]; ring
  have r3 : ⟪r, x⟫_ℝ = 0 := by
    rw [ex, h0, F.wx, G.a_t h F.jx]; ring
  have r4 : ⟪r, J u v w⟫_ℝ = 0 := by
    have e1 := h.L7 F.vv (F.uv h) w w
    rw [F.a_t h F.jw, real_inner_comm (J v v w) (J u v w)] at e1
    have e2 : ⟪J v v w, J u v w⟫_ℝ = 0 := by linarith
    have e3 : ⟪w, J u v w⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.a_t h F.jw
    have e4 : ⟪J u v x, J u v w⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.ab h h0
    rw [ex, e2, e3, e4]; ring
  have r5 : ⟪r, J u v x⟫_ℝ = 0 := by
    have e3 : ⟪w, J u v x⟫_ℝ = 0 := by rw [real_inner_comm]; exact G.a_t h F.jw
    rw [ex, e3]
    field_simp
    linear_combination (-⟪J v v w, J u v x⟫_ℝ) * bb
  have r6 : J v v r = 0 := F.dkill h h0 hq hm r1 r2 r3 r4 r5
  have r7 : ⟪r, J v v w⟫_ℝ = 0 := by rw [← h.sa, r6, inner_zero_left]
  have r8 : ⟪r, r⟫_ℝ = 0 := by
    conv_lhs => rw [hr]
    rw [real_inner_comm, ← hr]
    conv_lhs => rw [hr, ← hr]
    have : ⟪r, J v v w + (-⟪J v v w, w⟫_ℝ) • w +
      (-(4 * ⟪J v v w, J u v x⟫_ℝ / (1 - ⟪J v v x, x⟫_ℝ))) • J u v x⟫_ℝ = 0 := by
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, r7, r2,
        r5]; ring
    rw [← hr] at this
    exact this
  rw [inner_self_eq_zero (𝕜 := ℝ), hr] at r8
  linear_combination (norm := module) r8

lemma Fr.dsq (h : Good J) (F : Fr J u v w x) (h0 : ⟪J v v w, x⟫_ℝ = 0)
    (hq : ⟪J v v w, w⟫_ℝ < 1) (hm : ⟪J v v x, x⟫_ℝ < 1) :
    4 * ⟪J v v w, J u v x⟫_ℝ ^ 2 =
      ⟪J v v w, w⟫_ℝ * (1 - ⟪J v v w, w⟫_ℝ) * (1 - ⟪J v v x, x⟫_ℝ) := by
  have hne : (1 - ⟪J v v x, x⟫_ℝ) ≠ 0 := by linarith
  have e1 := h.nn v w
  rw [F.vv, one_mul] at e1
  have e2 := congrArg (fun t => ⟪J v v w, t⟫_ℝ) (F.dval h h0 hq hm)
  simp only [inner_add_right, real_inner_smul_right] at e2
  rw [e1] at e2
  field_simp at e2
  linear_combination -e2

lemma Fr.dskew (h : Good J) (F : Fr J u v w x) :
    ⟪J v v x, J u v w⟫_ℝ = -⟪J v v w, J u v x⟫_ℝ := by
  have e := h.L7 F.vv (F.uv h) w x
  rw [F.a_t h F.jx, real_inner_comm (J v v x)] at e
  linarith

lemma Fr.deq (h : Good J) (F : Fr J u v w x) (h0 : ⟪J v v w, x⟫_ℝ = 0)
    (hq : ⟪J v v w, w⟫_ℝ < 1) (hm : ⟪J v v x, x⟫_ℝ < 1) :
    ⟪J v v w, w⟫_ℝ = ⟪J v v x, x⟫_ℝ := by
  have h0' : ⟪J v v x, w⟫_ℝ = 0 := by rw [h.sa, real_inner_comm]; exact h0
  have e1 := F.dsq h h0 hq hm
  have e2 := F.s23.dsq h h0' hm hq
  rw [F.dskew h] at e2
  have e3 : (1 - ⟪J v v w, w⟫_ℝ) * (1 - ⟪J v v x, x⟫_ℝ) *
      (⟪J v v w, w⟫_ℝ - ⟪J v v x, x⟫_ℝ) = 0 := by linear_combination e2 - e1
  rcases mul_eq_zero.1 e3 with e4 | e4
  · rcases mul_eq_zero.1 e4 with e5 | e5 <;> linarith
  · linarith

/-- If w is in the image at v then x is in the image or in the kernel. -/
lemma Fr.top1 (h : Good J) (F : Fr J u v w x) (hw : J v v w = w) (hm : ⟪J v v x, x⟫_ℝ < 1) :
    J v v x = 0 := by
  by_contra hne
  have G := F.s23
  have h0 : ⟪J v v w, x⟫_ℝ = 0 := by rw [hw]; exact F.wx
  have hnn : ⟪J v v x, J v v x⟫_ℝ = ⟪J v v x, x⟫_ℝ := by rw [h.nn, F.vv, one_mul]
  have hpos : 0 < ⟪J v v x, J v v x⟫_ℝ := real_inner_self_pos.2 hne
  have hu := F.jvu h
  have uw := h.perp F.jw
  have ux := h.perp F.jx
  have wu : ⟪w, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact uw
  have xu : ⟪x, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact ux
  have yu : ⟪J v v x, u⟫_ℝ = 0 := by rw [h.sa, hu]; exact xu
  have yw : ⟪J v v x, w⟫_ℝ = 0 := by rw [h.sa, hw]; exact G.wx
  have uy : ⟪u, J v v x⟫_ℝ = 0 := by rw [real_inner_comm]; exact yu
  have wy : ⟪w, J v v x⟫_ℝ = 0 := by rw [real_inner_comm]; exact yw
  have by0 : ⟪J u v x, J v v x⟫_ℝ = 0 := by
    have e := h.L7 F.vv (F.uv h) x x
    rw [G.a_t h F.jx, real_inner_comm (J u v x) (J v v x)] at e
    linarith
  have e0 : J v v (J u v x) = 0 := by
    refine h.kill F.vv ![u, w, J v v x] ?_ ?_ ?_ ?_
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption
    · intro i
      fin_cases i
      · change (0 : ℝ) < ⟪u, u⟫_ℝ
        rw [F.uu]; exact one_pos
      · change (0 : ℝ) < ⟪w, w⟫_ℝ
        rw [F.ww]; exact one_pos
      · exact hpos
    · rw [Fin.sum_univ_three]
      change ⟪J v v u, u⟫_ℝ / ⟪u, u⟫_ℝ + ⟪J v v w, w⟫_ℝ / ⟪w, w⟫_ℝ +
        ⟪J v v (J v v x), J v v x⟫_ℝ / ⟪J v v x, J v v x⟫_ℝ = 3
      rw [h.sq, hu, hw, F.uu, F.ww, F.vv, one_smul, div_self hpos.ne']
      norm_num
    · intro i
      fin_cases i
      · exact G.a_u h
      · exact G.a_t h F.jw
      · exact by0
  have e1 := h.L6 F.vv (F.uv h) x
  rw [e0, zero_add] at e1
  have e2 : J u v (x + (-1 : ℝ) • J v v x) = 0 := by rw [h.a3, h.s3, e1]; module
  have e3 : J v v (x + (-1 : ℝ) • J v v x) = 0 := by
    rw [h.a3, h.s3, h.sq, F.vv, one_smul]; module
  have e4 := h.N u v (x + (-1 : ℝ) • J v v x)
  rw [e2, e3, F.uu, F.vv, F.uv h] at e4
  simp only [inner_zero_left, inner_zero_right] at e4
  have e5 := h.zero_of (x := u) (z := x + (-1 : ℝ) • J v v x) (by linarith)
  have e6 := congrArg (fun t => ⟪t, x⟫_ℝ) e5
  simp only [inner_zero_left] at e6
  rw [h.sa, F.jx, inner_add_left, real_inner_smul_left, F.xx] at e6
  linarith

end Frame

lemma poly_bd (c t : ℝ) (ht : |t| ≤ 1) : -(|c| * t ^ 2) ≤ c * t ^ 3 ∧ -(|c| * t ^ 2) ≤ c * t ^ 4 := by
  have h2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  have h0 := abs_nonneg t
  have e3 : |t| ^ 3 ≤ |t| ^ 2 := pow_le_pow_of_le_one h0 ht (by norm_num)
  have e4 : |t| ^ 4 ≤ |t| ^ 2 := pow_le_pow_of_le_one h0 ht (by norm_num)
  have hc := abs_nonneg c
  constructor
  · have : |c * t ^ 3| ≤ |c| * t ^ 2 := by
      rw [abs_mul, abs_pow, h2]; exact mul_le_mul_of_nonneg_left e3 hc
    exact (abs_le.1 this).1
  · have : |c * t ^ 4| ≤ |c| * t ^ 2 := by
      rw [abs_mul, abs_pow, h2]; exact mul_le_mul_of_nonneg_left e4 hc
    exact (abs_le.1 this).1

lemma poly4 {a b c d : ℝ} (h : ∀ t : ℝ, a * t + b * t ^ 2 + c * t ^ 3 + d * t ^ 4 ≤ 0) :
    a = 0 ∧ b ≤ 0 := by
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  have hd := abs_nonneg d
  have hb' := neg_abs_le b
  have ha : a = 0 := by
    by_contra hne
    have ha := abs_pos.2 hne
    obtain ⟨D, hD⟩ : ∃ D, D = |a| + |b| + |c| + |d| + 1 := ⟨_, rfl⟩
    have hD0 : 0 < D := by linarith
    obtain ⟨t, ht⟩ : ∃ t, t = a / D := ⟨_, rfl⟩
    have hat : a = D * t := by rw [ht]; field_simp
    have ht1 : |t| ≤ 1 := by
      rw [ht, abs_div, abs_of_pos hD0, div_le_one hD0]; linarith
    have ht0 : t ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hat; exact hne hat
    have h2 : 0 < t ^ 2 := by positivity
    have h3 := (poly_bd c t ht1).1
    have h4 := (poly_bd d t ht1).2
    have h5 : -(|b| * t ^ 2) ≤ b * t ^ 2 := by nlinarith
    have h6 : a * t = D * t ^ 2 := by rw [hat]; ring
    have h7 := h t
    rw [h6, hD] at h7
    nlinarith [mul_pos ha h2]
  refine ⟨ha, ?_⟩
  by_contra hne
  have hb0 : 0 < b := not_le.1 hne
  obtain ⟨D, hD⟩ : ∃ D, D = b + |c| + |d| + 1 := ⟨_, rfl⟩
  have hD0 : 0 < D := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = b / D := ⟨_, rfl⟩
  have hbt : b = D * t := by rw [ht]; field_simp
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hD0]; linarith
  have h7 := h t
  rw [ha] at h7
  have h2 : 0 < t ^ 2 := by positivity
  have h3 : 0 < t ^ 3 := by positivity
  have h6 : b * t ^ 2 = D * t ^ 3 := by rw [hbt]; ring
  have h8 : -|c| * t ^ 3 ≤ c * t ^ 3 := mul_le_mul_of_nonneg_right (neg_abs_le c) h3.le
  have h9 : -|d| * t ^ 4 ≤ d * t ^ 4 :=
    mul_le_mul_of_nonneg_right (neg_abs_le d) (by positivity)
  have h10 : |d| * t ^ 4 ≤ |d| * t ^ 3 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht0.le ht1 (by norm_num)) hd
  rw [h6, hD] at h7
  nlinarith [mul_pos hb0 h3]

lemma Good.z3 (h : Good J) (x y : E) : J x y 0 = 0 := by
  have := h.s3 0 x y 0
  simpa using this

/-- The homogeneous form of maximality of a sectional value. -/
def Mx (J : E → E → E → E) (κ : ℝ) : Prop :=
  ∀ u v w : E, u ≠ 0 → J u u v = ⟪u, u⟫_ℝ • v → J u u w = ⟪u, u⟫_ℝ • w → ⟪v, w⟫_ℝ = 0 →
    ⟪J v v w, w⟫_ℝ ≤ κ * (⟪v, v⟫_ℝ * ⟪w, w⟫_ℝ)

lemma ne_of_unit {u : E} (hu : ⟪u, u⟫_ℝ = 1) : u ≠ 0 := by
  rintro rfl
  rw [inner_zero_left] at hu
  exact zero_ne_one hu

structure Ck (J : E → E → E → E) (κ : ℝ) (u v w x : E) : Prop where
  F : Fr J u v w x
  a : ⟪J v v w, w⟫_ℝ = κ
  b : ⟪J v v x, x⟫_ℝ = κ
  c : ⟪J w w x, x⟫_ℝ = κ
  d : ⟪J v v w, x⟫_ℝ = 0
  e : ⟪J w w v, x⟫_ℝ = 0
  f : ⟪J x x v, w⟫_ℝ = 0

lemma Ck.s12 (h : Good J) {κ : ℝ} {u v w x : E} (C : Ck J κ u v w x) : Ck J κ u w v x :=
  ⟨C.F.s12, by rw [h.pr]; exact C.a, C.c, C.b, C.e, C.d, by
    rw [h.sa, real_inner_comm]; exact C.f⟩

lemma Ck.s23 (h : Good J) {κ : ℝ} {u v w x : E} (C : Ck J κ u v w x) : Ck J κ u v x w :=
  ⟨C.F.s23, C.b, C.a, by rw [h.pr]; exact C.c, by rw [h.sa, real_inner_comm]; exact C.d,
    C.f, C.e⟩

lemma con (h : Good J) {κ : ℝ} (hκ : κ < 1) (hM : Mx J κ) {u v w x : E} (F : Fr J u v w x)
    (hq : ⟪J v v w, w⟫_ℝ = κ) : ⟪J v v w, x⟫_ℝ = 0 ∧ ⟪J v v x, x⟫_ℝ = κ := by
  have hu := ne_of_unit F.uu
  have s1 : ⟪J v v x, w⟫_ℝ = ⟪J v v w, x⟫_ℝ := by rw [h.sa, real_inner_comm]
  have xw := F.s23.wx
  have h0 : ⟪J v v w, x⟫_ℝ = 0 := by
    have := (poly4 (a := 2 * ⟪J v v w, x⟫_ℝ) (b := ⟪J v v x, x⟫_ℝ - κ) (c := 0) (d := 0) (by
      intro t
      have e := hM u v (w + t • x) hu (by rw [F.jv, F.uu, one_smul])
        (by rw [h.a3, h.s3, F.jw, F.jx, F.uu, one_smul])
        (by rw [inner_add_right, real_inner_smul_right, F.vw, F.vx]; ring)
      simp only [h.a3, h.s3, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, F.vv, F.ww, F.xx, F.wx, xw, hq, s1] at e
      linarith)).1
    linarith
  have hm := hM u v x hu (by rw [F.jv, F.uu, one_smul]) (by rw [F.jx, F.uu, one_smul]) F.vx
  rw [F.vv, F.xx] at hm
  exact ⟨h0, by rw [← F.deq h h0 (by linarith) (by linarith), hq]⟩

lemma mkCk (h : Good J) {κ : ℝ} (hκ : κ < 1) (hM : Mx J κ) {u v w x : E} (F : Fr J u v w x)
    (hq : ⟪J v v w, w⟫_ℝ = κ) : Ck J κ u v w x := by
  obtain ⟨d, b⟩ := con h hκ hM F hq
  obtain ⟨e, c⟩ := con h hκ hM F.s12 (by rw [h.pr]; exact hq)
  obtain ⟨f, _⟩ := con h hκ hM F.s23.s12 (by rw [h.pr]; exact b)
  exact ⟨F, hq, b, c, d, e, f⟩

lemma Fr.sk (h : Good J) {u v w x : E} (F : Fr J u v w x) : J u w v = -J u v w := by
  have e1 := h.du (u := u) (z := v + w) (by rw [h.a3, F.jv, F.jw, F.uu, one_smul])
  have wv := F.s12.vw
  simp only [h.a1, h.a2, inner_add_left, inner_add_right, F.vv, F.ww, F.vw, wv, F.jvu h,
    F.s12.jvu h, h.sy w v] at e1
  have e2 := h.bi u v w
  rw [h.sy w u] at e2
  linear_combination (norm := module) e2 - (1 / 2 : ℝ) • e1

/-- A unit vector orthogonal to the frame and to the mixed vectors. -/
structure Bf (J : E → E → E → E) (u v w x b : E) : Prop where
  bb : ⟪b, b⟫_ℝ = 1
  bu : ⟪b, u⟫_ℝ = 0
  bv : ⟪b, v⟫_ℝ = 0
  bw : ⟪b, w⟫_ℝ = 0
  bx : ⟪b, x⟫_ℝ = 0
  h1 : ⟪b, J u v w⟫_ℝ = 0
  h2 : ⟪b, J u v x⟫_ℝ = 0
  h3 : ⟪b, J u w x⟫_ℝ = 0

lemma Bf.s12 (h : Good J) {u v w x b : E} (F : Fr J u v w x) (B : Bf J u v w x b) :
    Bf J u w v x b :=
  ⟨B.bb, B.bu, B.bw, B.bv, B.bx, by rw [F.sk h, inner_neg_right, B.h1, neg_zero], B.h3, B.h2⟩

lemma Bf.s23 (h : Good J) {u v w x b : E} (F : Fr J u v w x) (B : Bf J u v w x b) :
    Bf J u v x w b :=
  ⟨B.bb, B.bu, B.bv, B.bx, B.bw, B.h2, B.h1, by rw [F.s12.s23.sk h, inner_neg_right, B.h3, neg_zero]⟩

lemma exB (J : E → E → E → E) (u v w x : E) : ∃ b, Bf J u v w x b := by
  let f : Fin 7 → E := ![u, v, w, x, J u v w, J u v x, J u w x]
  let T := Submodule.span ℝ (Set.range f)
  have h1 : Module.finrank ℝ T ≤ 7 := by
    have := finrank_range_le_card (R := ℝ) f
    simpa [Set.finrank] using this
  have h2 := Submodule.finrank_add_finrank_orthogonal T
  rw [finrank_euclideanSpace_fin] at h2
  have h3 : Tᗮ ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at h2
    omega
  obtain ⟨d, hd, d0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h3
  have hd' : ∀ i, ⟪d, f i⟫_ℝ = 0 := fun i => by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal T d).1 hd _ (Submodule.subset_span ⟨i, rfl⟩)
  have hn : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 d0
  have hs : ∀ i, ⟪‖d‖⁻¹ • d, f i⟫_ℝ = 0 := fun i => by
    rw [real_inner_smul_left, hd', mul_zero]
  refine ⟨‖d‖⁻¹ • d, ?_, hs 0, hs 1, hs 2, hs 3, hs 4, hs 5, hs 6⟩
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp

lemma full8 (f : Fin 8 → E) (ho : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℝ = 0) (hp : ∀ i, f i ≠ 0) {d : E}
    (hd : ∀ i, ⟪d, f i⟫_ℝ = 0) : d = 0 := by
  have hli : LinearIndependent ℝ f := linearIndependent_of_ne_zero_of_inner_eq_zero hp ho
  have hs := hli.span_eq_top_of_card_eq_finrank (by simp)
  have h1 : d ∈ (Submodule.span ℝ (Set.range f))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; rw [real_inner_comm]; exact hd i
    | zero => exact inner_zero_left _
    | add a b _ _ ha hb => rw [inner_add_left, ha, hb, add_zero]
    | smul c a _ ha => rw [real_inner_smul_left, ha, mul_zero]
  rw [hs, Submodule.top_orthogonal_eq_bot] at h1
  exact (Submodule.mem_bot ℝ).1 h1

set_option maxHeartbeats 1000000 in
lemma full8' {y0 y1 y2 y3 y4 y5 y6 y7 d : E} (o01 : ⟪y0, y1⟫_ℝ = 0) (o02 : ⟪y0, y2⟫_ℝ = 0) (o03 :
    ⟪y0, y3⟫_ℝ = 0) (o04 : ⟪y0, y4⟫_ℝ = 0) (o05 : ⟪y0, y5⟫_ℝ = 0) (o06 : ⟪y0, y6⟫_ℝ = 0) (o07 : ⟪y0,
    y7⟫_ℝ = 0) (o12 : ⟪y1, y2⟫_ℝ = 0) (o13 : ⟪y1, y3⟫_ℝ = 0) (o14 : ⟪y1, y4⟫_ℝ = 0) (o15 : ⟪y1, y5⟫_ℝ
    = 0) (o16 : ⟪y1, y6⟫_ℝ = 0) (o17 : ⟪y1, y7⟫_ℝ = 0) (o23 : ⟪y2, y3⟫_ℝ = 0) (o24 : ⟪y2, y4⟫_ℝ = 0)
    (o25 : ⟪y2, y5⟫_ℝ = 0) (o26 : ⟪y2, y6⟫_ℝ = 0) (o27 : ⟪y2, y7⟫_ℝ = 0) (o34 : ⟪y3, y4⟫_ℝ = 0) (o35 :
    ⟪y3, y5⟫_ℝ = 0) (o36 : ⟪y3, y6⟫_ℝ = 0) (o37 : ⟪y3, y7⟫_ℝ = 0) (o45 : ⟪y4, y5⟫_ℝ = 0) (o46 : ⟪y4,
    y6⟫_ℝ = 0) (o47 : ⟪y4, y7⟫_ℝ = 0) (o56 : ⟪y5, y6⟫_ℝ = 0) (o57 : ⟪y5, y7⟫_ℝ = 0) (o67 : ⟪y6, y7⟫_ℝ
    = 0)
    (n0 : y0 ≠ 0) (n1 : y1 ≠ 0) (n2 : y2 ≠ 0) (n3 : y3 ≠ 0) (n4 : y4 ≠ 0) (n5 : y5 ≠ 0) (n6 : y6 ≠
    0) (n7 : y7 ≠ 0)
    (d0 : ⟪d, y0⟫_ℝ = 0) (d1 : ⟪d, y1⟫_ℝ = 0) (d2 : ⟪d, y2⟫_ℝ = 0) (d3 : ⟪d, y3⟫_ℝ = 0) (d4 : ⟪d,
    y4⟫_ℝ = 0) (d5 : ⟪d, y5⟫_ℝ = 0) (d6 : ⟪d, y6⟫_ℝ = 0) (d7 : ⟪d, y7⟫_ℝ = 0) : d = 0 := by
  have sw : ∀ {a b : E}, ⟪a, b⟫_ℝ = 0 → ⟪b, a⟫_ℝ = 0 := fun hab => by
    rw [real_inner_comm]; exact hab
  refine full8 ![y0, y1, y2, y3, y4, y5, y6, y7] ?_ ?_ ?_
  · intro i j hij
    fin_cases i
    · fin_cases j
      · exact absurd rfl hij
      · exact o01
      · exact o02
      · exact o03
      · exact o04
      · exact o05
      · exact o06
      · exact o07
    · fin_cases j
      · exact sw o01
      · exact absurd rfl hij
      · exact o12
      · exact o13
      · exact o14
      · exact o15
      · exact o16
      · exact o17
    · fin_cases j
      · exact sw o02
      · exact sw o12
      · exact absurd rfl hij
      · exact o23
      · exact o24
      · exact o25
      · exact o26
      · exact o27
    · fin_cases j
      · exact sw o03
      · exact sw o13
      · exact sw o23
      · exact absurd rfl hij
      · exact o34
      · exact o35
      · exact o36
      · exact o37
    · fin_cases j
      · exact sw o04
      · exact sw o14
      · exact sw o24
      · exact sw o34
      · exact absurd rfl hij
      · exact o45
      · exact o46
      · exact o47
    · fin_cases j
      · exact sw o05
      · exact sw o15
      · exact sw o25
      · exact sw o35
      · exact sw o45
      · exact absurd rfl hij
      · exact o56
      · exact o57
    · fin_cases j
      · exact sw o06
      · exact sw o16
      · exact sw o26
      · exact sw o36
      · exact sw o46
      · exact sw o56
      · exact absurd rfl hij
      · exact o67
    · fin_cases j
      · exact sw o07
      · exact sw o17
      · exact sw o27
      · exact sw o37
      · exact sw o47
      · exact sw o57
      · exact sw o67
      · exact absurd rfl hij
  · intro i
    fin_cases i
    · exact n0
    · exact n1
    · exact n2
    · exact n3
    · exact n4
    · exact n5
    · exact n6
    · exact n7
  · intro i
    fin_cases i
    · exact d0
    · exact d1
    · exact d2
    · exact d3
    · exact d4
    · exact d5
    · exact d6
    · exact d7

section Low

variable {κ : ℝ} {u v w x b : E}

lemma Bf.jub (h : Good J) (F : Fr J u v w x) (B : Bf J u v w x b) : J u u b = 0 :=
  F.ex h B.bv B.bw B.bx

lemma Bf.ub (B : Bf J u v w x b) : ⟪u, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact B.bu

lemma Bf.jvb (h : Good J) (hκ : κ < 1) (C : Ck J κ u v w x) (B : Bf J u v w x b) :
    J v v b = 0 :=
  C.F.dkill h C.d (by rw [C.a]; exact hκ) (by rw [C.b]; exact hκ) B.bu B.bw B.bx B.h1 B.h2

lemma Y1 (h : Good J) (uu : ⟪u, u⟫_ℝ = 1) (bb : ⟪b, b⟫_ℝ = 1) (ub : ⟪u, b⟫_ℝ = 0)
    (jv : J u u v = v) (jb : J b b v = 0) : J u b (J u b v) = (1 / 4 : ℝ) • v := by
  have e := h.P2 u b v
  rw [jv, jb, h.z3, uu, bb, ub] at e
  linear_combination (norm := module) (1 / 4 : ℝ) • e

lemma Yin (h : Good J) (uu : ⟪u, u⟫_ℝ = 1) (bb : ⟪b, b⟫_ℝ = 1) (ub : ⟪u, b⟫_ℝ = 0)
    (jv : J u u v = v) (jb : J b b v = 0) (w : E) :
    ⟪J u b v, J u b w⟫_ℝ = (1 / 4 : ℝ) * ⟪v, w⟫_ℝ := by
  rw [← h.sa, Y1 h uu bb ub jv jb, real_inner_smul_left]

lemma path (h : Good J) (uu : ⟪u, u⟫_ℝ = 1) (bb : ⟪b, b⟫_ℝ = 1) (ub : ⟪u, b⟫_ℝ = 0)
    (jv : J u u v = v) (jb : J b b v = 0) (t : ℝ) :
    J (u + t • b) (u + t • b) (v + (2 * t) • J u b v) =
      ⟪u + t • b, u + t • b⟫_ℝ • (v + (2 * t) • J u b v) := by
  have e1 := Y1 h uu bb ub jv jb
  have e2 := h.L1 uu ub jv
  have e3 := h.L6 bb ub v
  have bu : ⟪b, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact ub
  rw [jb, h.z3, add_zero] at e3
  simp only [h.a1, h.a2, h.s1, h.s2, h.a3, h.s3, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, h.sy b u, uu, bb, ub, bu, jv, jb, e1, e2, e3]
  module

lemma pairmax (h : Good J) (hM : Mx J κ) (F : Fr J u v w x) (hq : ⟪J v v w, w⟫_ℝ = κ)
    (bb : ⟪b, b⟫_ℝ = 1) (ub : ⟪u, b⟫_ℝ = 0) (jv : J b b v = 0) (jw : J b b w = 0) :
    ⟪J v v w, J u b w⟫_ℝ + ⟪J w w v, J u b v⟫_ℝ = 0 ∧
    4 * ⟪J v v (J u b w), J u b w⟫_ℝ + 4 * ⟪J w w (J u b v), J u b v⟫_ℝ +
      16 * ⟪J v (J u b v) w, J u b w⟫_ℝ - 2 * κ ≤ 0 := by
  have pv := path h F.uu bb ub F.jv jv
  have pw := path h F.uu bb ub F.jw jw
  have yvw := Yin h F.uu bb ub F.jv jv w
  have yvv := Yin h F.uu bb ub F.jv jv v
  have yww := Yin h F.uu bb ub F.jw jw w
  have ov := h.L1 F.uu ub F.jv
  have ow := h.L1 F.uu ub F.jw
  rw [F.vw] at yvw
  rw [F.vv] at yvv
  rw [F.ww] at yww
  have o1 : ⟪J u b v, w⟫_ℝ = 0 := h.perp0 ov F.jw
  have o2 : ⟪v, J u b w⟫_ℝ = 0 := by rw [real_inner_comm]; exact h.perp0 ow F.jv
  have o3 : ⟪J u b v, v⟫_ℝ = 0 := h.perp0 ov F.jv
  have o4 : ⟪v, J u b v⟫_ℝ = 0 := by rw [real_inner_comm]; exact o3
  have o5 : ⟪J u b w, w⟫_ℝ = 0 := h.perp0 ow F.jw
  have o6 : ⟪w, J u b w⟫_ℝ = 0 := by rw [real_inner_comm]; exact o5
  have bu : ⟪b, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact ub
  generalize J u b v = y at *
  generalize J u b w = z at *
  have s1 : ∀ p q, ⟪J p q z, w⟫_ℝ = ⟪J p q w, z⟫_ℝ := fun p q => by
    rw [h.sa, real_inner_comm]
  have s2 : ⟪J v y w, w⟫_ℝ = ⟪J w w v, y⟫_ℝ := by rw [h.pr]
  have s3 : ⟪J y y w, w⟫_ℝ = ⟪J w w y, y⟫_ℝ := by rw [h.pr]
  have key := poly4 (a := 4 * ⟪J v v w, z⟫_ℝ + 4 * ⟪J w w v, y⟫_ℝ)
    (b := 4 * ⟪J v v z, z⟫_ℝ + 4 * ⟪J w w y, y⟫_ℝ + 16 * ⟪J v y w, z⟫_ℝ - 2 * κ)
    (c := 16 * ⟪J v y z, z⟫_ℝ + 16 * ⟪J y y w, z⟫_ℝ) (d := 16 * ⟪J y y z, z⟫_ℝ - κ) (by
      intro t
      have hne : u + t • b ≠ 0 := by
        intro h0
        have := congrArg (fun s => ⟪s, u⟫_ℝ) h0
        simp only [inner_add_left, real_inner_smul_left, F.uu, bu, inner_zero_left] at this
        linarith
      have e := hM (u + t • b) (v + (2 * t) • y) (w + (2 * t) • z) hne (pv t) (pw t) (by
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          F.vw, yvw, o1, o2]
        ring)
      simp only [h.a1, h.a2, h.s1, h.s2, h.a3, h.s3, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, h.sy y v, F.vv, F.ww, yvv, yww, o3, o4, o5,
        o6, hq, s1, s2, s3] at e
      linarith)
  exact ⟨by linarith [key.1], key.2⟩

lemma mixb (h : Good J) (uv : ⟪u, v⟫_ℝ = 0) (jub : J u u b = 0) (jvb : J v v b = 0) :
    J u v b = 0 := by
  have e := h.N u v b
  rw [jub, jvb, uv] at e
  simp only [inner_zero_left] at e
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  linarith

lemma ZA (h : Good J) (vv : ⟪v, v⟫_ℝ = 1) (uv : ⟪u, v⟫_ℝ = 0) (ub : ⟪u, b⟫_ℝ = 0)
    (vb : ⟪v, b⟫_ℝ = 0) (jv : J u u v = v) (jvu : J v v u = u) (jub : J u u b = 0)
    (jvb : J v v b = 0) : J u v (J u b v) = 0 := by
  have e := h.PG v u b u
  have e1 := h.xyx u b
  have e2 := h.xyx u v
  rw [h.sy u v] at e2
  have e3 := h.xyx v b
  have e4 := h.bi v b u
  have e5 := mixb h uv jub jvb
  have vu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact uv
  rw [jub, smul_zero] at e1
  rw [jv] at e2
  rw [jvb, smul_zero] at e3
  rw [e5, h.sy b u, add_zero] at e4
  have e6 : J v b u = (-1 : ℝ) • J u b v := by linear_combination (norm := module) e4
  rw [e1, h.z3, jvu, e1, e2, h.s3, e3, e6, h.s3, vb, vu, ub, h.sy v u] at e
  linear_combination (norm := module) (-1 / 2 : ℝ) • e

lemma ZB (h : Good J) (uv : ⟪u, v⟫_ℝ = 0) (ub : ⟪u, b⟫_ℝ = 0)
    (vb : ⟪v, b⟫_ℝ = 0) (jvu : J v v u = ⟪v, v⟫_ℝ • u) (jub : J u u b = 0)
    (jvb : J v v b = 0) : J v v (J u b v) = 0 := by
  have e := h.PG v u b v
  have e2 := h.xyx v u
  have e3 := h.xyx v b
  have e4 := h.bi v b u
  have e5 := mixb h uv jub jvb
  have vu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact uv
  rw [jvb, smul_zero] at e3
  rw [jvu] at e2
  rw [e5, h.sy b u, add_zero] at e4
  have e6 : J v b u = (-1 : ℝ) • J u b v := by linear_combination (norm := module) e4
  rw [h.xxx, h.z3, e3, h.z3, e2, h.s3, h.s3, e6, vb, vu, ub] at e
  linear_combination (norm := module) e

set_option maxHeartbeats 1000000 in
/-- The displacement of w is a multiple of the mixed vector of v and x. -/
lemma para (h : Good J) (hκ : κ < 1) (C : Ck J κ u v w x) (B : Bf J u v w x b) :
    J u b w = (4 * ⟪J u b w, J u v x⟫_ℝ / (1 - κ)) • J u v x ∧
      16 * ⟪J u b w, J u v x⟫_ℝ ^ 2 = 1 - κ := by
  have F := C.F
  have C2 := C.s12 h
  have B2 := B.s12 h F
  have G := F.s12
  have jub := B.jub h F
  have jwb := B2.jvb h hκ C2
  have jbw := h.dz jwb
  have jbu := h.dz jub
  have ub := B.ub
  have wb : ⟪w, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact B.bw
  have za : J u w (J u b w) = 0 :=
    ZA h F.ww (G.uv h) ub wb F.jw (G.jvu h) jub jwb
  have hne : (1 - κ) ≠ 0 := by linarith
  have H1 := F.aa h
  have H2 := F.s23.aa h
  have H3 := G.s23.aa h
  rw [C.a] at H1
  rw [C.b] at H2
  rw [C.c] at H3
  have o12 := F.ab h C.d
  have o13 : ⟪J u v w, J u w x⟫_ℝ = 0 := by
    have e := G.ab h C.e
    rw [F.sk h, inner_neg_left] at e
    linarith
  have o23 : ⟪J u v x, J u w x⟫_ℝ = 0 := by
    have e := F.s23.s12.ab h C.f
    have k1 := F.s23.sk h
    have k2 := G.s23.sk h
    rw [k1, k2, inner_neg_left, inner_neg_right] at e
    linarith
  obtain ⟨s, hs⟩ : ∃ s, s = ⟪J u b w, J u v x⟫_ℝ := ⟨_, rfl⟩
  rw [← hs]
  obtain ⟨d, hd⟩ : ∃ d, d = J u b w + (-(4 * s / (1 - κ))) • J u v x := ⟨_, rfl⟩
  have ex : ∀ t, ⟪d, t⟫_ℝ = ⟪J u b w, t⟫_ℝ - 4 * s / (1 - κ) * ⟪J u v x, t⟫_ℝ := by
    intro t
    rw [hd, inner_add_left, real_inner_smul_left]; ring
  have yT : ∀ t, J u u t = t → ⟪J u b w, t⟫_ℝ = 0 := fun t jt =>
    h.perp0 (h.L1 F.uu ub F.jw) jt
  have y1 : ⟪J u b w, u⟫_ℝ = 0 := by
    rw [h.sa, h.xyx, jub, smul_zero, inner_zero_right]
  have y2 : ⟪J u b w, b⟫_ℝ = 0 := by
    rw [h.sa, h.sy u b, h.xyx, jbu, smul_zero, inner_zero_right]
  have y3 : ⟪J u b w, J u v w⟫_ℝ = 0 := by
    have k := F.sk h
    have e : ⟪J u b w, J u w v⟫_ℝ = 0 := by rw [← h.sa, za, inner_zero_left]
    rw [k, inner_neg_right] at e
    linarith
  have y4 : ⟪J u b w, J u w x⟫_ℝ = 0 := by rw [← h.sa, za, inner_zero_left]
  have hd0 : d = 0 := by
    have uv := F.uv h
    have uw := h.perp F.jw
    have ux := h.perp F.jx
    have vw := F.vw
    have vx := F.vx
    have wx := F.wx
    have vb : ⟪v, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact B.bv
    have xb : ⟪x, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact B.bx
    have a1 : ⟪u, J u v w⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.a_u h
    have a2 : ⟪v, J u v w⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.a_t h F.jv
    have a3 : ⟪w, J u v w⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.a_t h F.jw
    have a4 : ⟪x, J u v w⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.a_t h F.jx
    have b1 : ⟪u, J u v x⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.s23.a_u h
    have b2 : ⟪v, J u v x⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.s23.a_t h F.jv
    have b3 : ⟪w, J u v x⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.s23.a_t h F.jw
    have b4 : ⟪x, J u v x⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.s23.a_t h F.jx
    have c1 : ⟪u, J u w x⟫_ℝ = 0 := by rw [real_inner_comm]; exact G.s23.a_u h
    have c2 : ⟪v, J u w x⟫_ℝ = 0 := by rw [real_inner_comm]; exact G.s23.a_t h F.jv
    have c3 : ⟪w, J u w x⟫_ℝ = 0 := by rw [real_inner_comm]; exact G.s23.a_t h F.jw
    have c4 : ⟪x, J u w x⟫_ℝ = 0 := by rw [real_inner_comm]; exact G.s23.a_t h F.jx
    have p1 := B.h1
    have p2 := B.h2
    have p3 := B.h3
    have pos : ∀ y : E, 0 < ⟪y, y⟫_ℝ → y ≠ 0 := fun y hy h0 => by
      rw [h0, inner_zero_left] at hy; exact lt_irrefl _ hy
    have g0 : ⟪d, u⟫_ℝ = 0 := by rw [ex, y1, F.s23.a_u h]; ring
    have g1 : ⟪d, v⟫_ℝ = 0 := by rw [ex, yT v F.jv, F.s23.a_t h F.jv]; ring
    have g2 : ⟪d, w⟫_ℝ = 0 := by rw [ex, yT w F.jw, F.s23.a_t h F.jw]; ring
    have g3 : ⟪d, x⟫_ℝ = 0 := by rw [ex, yT x F.jx, F.s23.a_t h F.jx]; ring
    have g4 : ⟪d, b⟫_ℝ = 0 := by rw [ex, y2, real_inner_comm b, p2]; ring
    have g5 : ⟪d, J u v w⟫_ℝ = 0 := by rw [ex, y3, real_inner_comm (J u v w), o12]; ring
    have g6 : ⟪d, J u v x⟫_ℝ = 0 := by
      rw [ex, ← hs]
      field_simp
      linear_combination (-s) * H2
    have g7 : ⟪d, J u w x⟫_ℝ = 0 := by rw [ex, y4, o23]; ring
    exact full8' uv uw ux ub a1 b1 c1 vw vx vb a2 b2 c2 wx wb a3 b3 c3 xb a4 b4 c4 p1 p2 p3
      o12 o13 o23 (ne_of_unit F.uu) (ne_of_unit F.vv) (ne_of_unit F.ww) (ne_of_unit F.xx)
      (ne_of_unit B.bb) (pos _ (by linarith)) (pos _ (by linarith)) (pos _ (by linarith))
      g0 g1 g2 g3 g4 g5 g6 g7
  have e1 : J u b w = (4 * s / (1 - κ)) • J u v x := by
    rw [hd0] at hd
    linear_combination (norm := module) -hd
  refine ⟨e1, ?_⟩
  have e2 := Yin h F.uu B.bb ub F.jw jbw w
  rw [F.ww] at e2
  have e3 := congrArg (fun t => ⟪t, J u b w⟫_ℝ) e1
  simp only [real_inner_smul_left] at e3
  rw [e2, real_inner_comm (J u b w) (J u v x), ← hs] at e3
  field_simp at e3
  linarith

lemma rel (h : Good J) (hκ : κ < 1) (hM : Mx J κ) (C : Ck J κ u v w x) (B : Bf J u v w x b) :
    ⟪J v v w, J u v x⟫_ℝ * ⟪J u b w, J u v x⟫_ℝ + ⟪J w w v, J u w x⟫_ℝ * ⟪J u b v, J u w x⟫_ℝ
      = 0 := by
  have F := C.F
  have C2 := C.s12 h
  have B2 := B.s12 h F
  have jbv := h.dz (B.jvb h hκ C)
  have jbw := h.dz (B2.jvb h hκ C2)
  have e := (pairmax h hM F C.a B.bb B.ub jbv jbw).1
  have hne : (1 - κ) ≠ 0 := by linarith
  have d1 := F.dval h C.d (by rw [C.a]; exact hκ) (by rw [C.b]; exact hκ)
  have d2 := F.s12.dval h C2.d (by rw [C2.a]; exact hκ) (by rw [C2.b]; exact hκ)
  rw [C.a, C.b] at d1
  rw [C2.a, C2.b] at d2
  have f1 := congrArg (fun t => ⟪t, J u b w⟫_ℝ) d1
  have f2 := congrArg (fun t => ⟪t, J u b v⟫_ℝ) d2
  have ww : ⟪w, J u b w⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact h.perp0 (h.L1 F.uu B.ub F.jw) F.jw
  have vv : ⟪v, J u b v⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact h.perp0 (h.L1 F.uu B.ub F.jv) F.jv
  simp only [inner_add_left, real_inner_smul_left, ww, vv] at f1 f2
  rw [real_inner_comm (J u b w) (J u v x)] at f1
  rw [real_inner_comm (J u b v) (J u w x)] at f2
  rw [f1, f2] at e
  field_simp at e
  linarith

lemma val (h : Good J) (hκ : κ < 1) (C : Ck J κ u v w x) (B : Bf J u v w x b) :
    4 * ⟪J v v (J u b w), J u b w⟫_ℝ = 1 - κ := by
  obtain ⟨e1, e2⟩ := para h hκ C B
  have e3 := C.F.s23.jaa h (by rw [h.sa, real_inner_comm]; exact C.d)
  rw [C.b] at e3
  have hne : (1 - κ) ≠ 0 := by linarith
  generalize ⟪J u b w, J u v x⟫_ℝ = s at *
  rw [e1, h.s3, real_inner_smul_left, real_inner_smul_right]
  field_simp
  linear_combination 16 * s ^ 2 * e3 + (1 - κ) ^ 2 * e2

lemma low (h : Good J) (hκ : κ < 1) (hM : Mx J κ) (F : Fr J u v w x)
    (hq : ⟪J v v w, w⟫_ℝ = κ) : False := by
  have C := mkCk h hκ hM F hq
  obtain ⟨b, B⟩ := exB J u v w x
  have B12 := B.s12 h F
  have B23 := B.s23 h F
  have C12 := C.s12 h
  have C23 := C.s23 h
  have hne : (1 - κ) ≠ 0 := by linarith
  have F231 := F.s12.s23
  have C231 := C12.s23 h
  have B231 := B12.s23 h F.s12
  by_cases hk : κ = 0
  · -- the flat case
    have jbv := h.dz (B.jvb h hκ C)
    have jbw := h.dz (B12.jvb h hκ C12)
    have jvb := B.jvb h hκ C
    have jwb := B12.jvb h hκ C12
    have jub := B.jub h F
    have ub := B.ub
    have vb : ⟪v, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact B.bv
    have wb : ⟪w, b⟫_ℝ = 0 := by rw [real_inner_comm]; exact B.bw
    have e0 := (pairmax h hM F C.a B.bb ub jbv jbw).2
    have v1 := val h hκ C B
    have v2 := val h hκ C12 B12
    have uv := F.uv h
    have uw := F.s12.uv h
    have jvu := F.jvu h
    have jwu := F.s12.jvu h
    have jvwb := mixb h F.vw jvb jwb
    have wv := F.s12.vw
    have z1 := ZB h uv ub vb (by rw [jvu, F.vv, one_smul]) jub jvb
    have jvwu : J v w u = 0 := by
      have e := h.bi u v w
      rw [h.sy w u, F.sk h] at e
      linear_combination (norm := module) e
    have z2 := ZB h (u := u) (v := v + w) (b := b) (by rw [inner_add_right, uv, uw, add_zero]) ub
      (by rw [inner_add_left, vb, wb, add_zero])
      (by simp only [h.a1, h.a2, inner_add_left, inner_add_right, F.vv, F.ww, F.vw, wv, jvu, jwu,
            h.sy w v, jvwu]; module) jub
      (by simp only [h.a1, h.a2, jvb, jwb, h.sy w v, jvwb]; module)
    have z3 := ZB h (u := u) (v := v + (-1 : ℝ) • w) (b := b)
      (by rw [inner_add_right, real_inner_smul_right, uv, uw]; ring) ub
      (by rw [inner_add_left, real_inner_smul_left, vb, wb]; ring)
      (by simp only [h.a1, h.a2, h.s1, h.s2, inner_add_left, inner_add_right,
            real_inner_smul_left, real_inner_smul_right, F.vv, F.ww, F.vw, wv, jvu, jwu,
            h.sy w v, jvwu]; module) jub
      (by simp only [h.a1, h.a2, h.s1, h.s2, jvb, jwb, h.sy w v, jvwb]; module)
    have ywv : ⟪J u b v, w⟫_ℝ = 0 := h.perp0 (h.L1 F.uu ub F.jv) F.jw
    have jwv : J w w v = 0 := h.zero_of (by rw [C12.a, hk])
    simp only [h.a1, h.a2, h.s1, h.s2, h.a3, h.s3, h.sy w v, z1] at z2 z3
    have z4 : J w w (J u b v) + (2 : ℝ) • J v w (J u b w) = 0 := by
      linear_combination (norm := module) (1 / 2 : ℝ) • z2 + (1 / 2 : ℝ) • z3
    have z5 := congrArg (fun t => ⟪t, J u b v⟫_ℝ) z4
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at z5
    generalize J u b v = y at *
    generalize J u b w = z at *
    have n1 := h.N y w v
    have n2 : ⟪J y y v, v⟫_ℝ = 0 := by rw [h.pr, z1, inner_zero_left]
    rw [jwv, n2, ywv] at n1
    simp only [inner_zero_left, inner_zero_right] at n1
    have n3 : J y w v = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℝ)]; linarith
    have n4 := congrArg (fun t => ⟪t, z⟫_ℝ) (h.bi v y w)
    rw [n3, h.sy w v] at n4
    simp only [inner_add_left, inner_zero_left] at n4
    have n5 : ⟪J v w z, y⟫_ℝ = ⟪J v w y, z⟫_ℝ := by rw [h.sa, real_inner_comm]
    rw [n5] at z5
    linarith
  · have r1 := rel h hκ hM C B
    have r2 := rel h hκ hM C23 B23
    have r3 := rel h hκ hM C231 B231
    have s2 := (para h hκ C B).2
    have s1 := (para h hκ C12 B12).2
    have s3 := (para h hκ C23 B23).2
    have k12 := F.sk h
    have k13 := F.s23.sk h
    have k23 := F231.sk h
    have t1 := F.dskew h
    have t2 := F.s12.dskew h
    have t3 := F.s23.s12.dskew h
    have q1 := F.dsq h C.d (by rw [C.a]; exact hκ) (by rw [C.b]; exact hκ)
    have q2 := F.s12.dsq h C12.d (by rw [C12.a]; exact hκ) (by rw [C12.b]; exact hκ)
    have C3 := C23.s12 h
    have q3 := C3.F.dsq h C3.d (by rw [C3.a]; exact hκ) (by rw [C3.b]; exact hκ)
    rw [C.a, C.b] at q1
    rw [C12.a, C12.b] at q2
    rw [C3.a, C3.b] at q3
    rw [t1] at r2
    rw [t2, t3] at r3
    simp only [k12, k13, k23, inner_neg_right] at r1 r2 r3 q1 q2 q3 s1 s2 s3
    generalize ⟪J v v w, J u v x⟫_ℝ = a1 at *
    generalize ⟪J w w v, J u w x⟫_ℝ = a2 at *
    generalize ⟪J x x v, J u w x⟫_ℝ = a3 at *
    generalize ⟪J u b w, J u v x⟫_ℝ = c2 at *
    generalize ⟪J u b v, J u w x⟫_ℝ = c1 at *
    generalize ⟪J u b x, J u v w⟫_ℝ = c3 at *
    have nz : ∀ a : ℝ, 4 * a ^ 2 = κ * (1 - κ) * (1 - κ) → a ≠ 0 := by
      intro a ha h0
      rw [h0] at ha
      have : κ * (1 - κ) * (1 - κ) ≠ 0 := mul_ne_zero (mul_ne_zero hk hne) hne
      apply this; linarith
    have nz2 : ∀ a : ℝ, 16 * a ^ 2 = 1 - κ → a ≠ 0 := by
      intro a ha h0
      rw [h0] at ha
      apply hne; linarith
    have A1 := nz a1 (by linarith)
    have A2 := nz a2 (by linarith)
    have A3 := nz a3 (by linarith)
    have S1 := nz2 c1 (by linarith)
    have S2 := nz2 c2 (by linarith)
    have S3 := nz2 c3 (by linarith)
    have P : a1 * a2 * a3 * c1 * c2 * c3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero A1 A2) A3) S1) S2) S3
    have g1 : a1 * c2 = -(a2 * c1) := by linarith
    have g3 : a1 * c3 = a3 * c1 := by linarith
    have g4 : a2 * c3 = a3 * c2 := by linarith
    have g5 : (a1 * c2) * (a3 * c1) * (a2 * c3) = -(a2 * c1) * (a1 * c3) * (a3 * c2) := by
      rw [g1, ← g3, g4]
    apply P
    linear_combination (1 / 2 : ℝ) * g5

end Low

section Concrete

variable (S : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ)

noncomputable def Ph (a b c d : E) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, S i j k l * a i * b j * c k * d l

noncomputable def JJ (x y z : E) : E :=
  WithLp.toLp 2 (fun l => ∑ i, ∑ j, ∑ k, (1 / 2 : ℝ) * (x j * y k + y j * x k) * S i j k l * z i)

variable {S}

lemma Ph12 (h : ∀ i j k l, S i j k l = -S j i k l) (a b c d : E) :
    Ph S a b c d = -Ph S b a c d := by
  unfold Ph
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [h j i]; ring

lemma Ph34 (h : ∀ i j k l, S i j k l = -S i j l k) (a b c d : E) :
    Ph S a b c d = -Ph S a b d c := by
  unfold Ph
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [h i j l k]; ring

lemma pairS (h1 : ∀ i j k l, S i j k l = -S j i k l) (h2 : ∀ i j k l, S i j k l = -S i j l k)
    (h3 : ∀ i j k l, S i j k l + S j k i l + S k i j l = 0) (i j k l : Fin 8) :
    S i j k l = S k l i j := by
  linarith [h3 i j k l, h3 j k l i, h3 k l i j, h3 l i j k, h1 i j k l, h1 j k i l, h1 k i j l,
    h1 j k l i, h1 k l j i, h1 l j k i, h1 k l i j, h1 l i k j, h1 i k l j, h1 l i j k, h1 i j l k,
    h1 j l i k, h2 i j k l, h2 j k i l, h2 k i j l, h2 j k l i, h2 k l j i, h2 l j k i, h2 k l i j,
    h2 l i k j, h2 i k l j, h2 l i j k, h2 i j l k, h2 j l i k]

lemma Phpair (h : ∀ i j k l, S i j k l = S k l i j) (a b c d : E) :
    Ph S a b c d = Ph S c d a b := by
  have e : ∀ f : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ,
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    intro f
    calc ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ l, f i j k l := Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l :=
          Finset.sum_congr rfl fun k _ => Finset.sum_comm
  unfold Ph
  rw [e]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [h k l i j]; ring

lemma inner_JJ (x y z t : E) :
    ⟪JJ S x y z, t⟫_ℝ = (1 / 2 : ℝ) * (Ph S z x y t + Ph S z y x t) := by
  have e : ∀ f : Fin 8 → Fin 8 → Fin 8 → Fin 8 → ℝ,
      ∑ l, ∑ i, ∑ j, ∑ k, f i j k l = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l := by
    intro f
    calc ∑ l, ∑ i, ∑ j, ∑ k, f i j k l = ∑ i, ∑ l, ∑ j, ∑ k, f i j k l := Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ l, ∑ k, f i j k l :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, ∑ l, f i j k l :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
  simp only [JJ, Ph, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  rw [e]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

lemma JJ_mulVec (u : E) (w : Fin 8 → ℝ) (l : Fin 8) :
    JJ S u u (WithLp.toLp 2 w) l =
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).mulVec w l := by
  simp only [JJ, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

lemma inner_eq (u v : E) : ⟪u, v⟫_ℝ = ∑ i, u i * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem good (hS : (∀ i j k l, S i j k l = -S j i k l) ∧
      (∀ i j k l, S i j k l = -S i j l k) ∧
      (∀ i j k l, S i j k l + S j k i l + S k i j l = 0))
    (hP : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) *
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l))
    (hT : ∀ u : Fin 8 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).trace = 3) : Good (JJ S) := by
  obtain ⟨h1, h2, h3⟩ := hS
  have hp := pairS h1 h2 h3
  have hsa : ∀ x y z t, ⟪JJ S x y z, t⟫_ℝ = ⟪z, JJ S x y t⟫_ℝ := by
    intro x y z t
    rw [real_inner_comm (JJ S x y t) z, inner_JJ, inner_JJ, Phpair hp t x y z,
      Phpair hp t y x z, Ph12 h1 y z t x, Ph34 h2 z y t x, Ph12 h1 x z t y, Ph34 h2 z x t y]
    ring
  have hunit : ∀ u z : E, ⟪u, u⟫_ℝ = 1 → JJ S u u (JJ S u u z) = JJ S u u z := by
    intro u z hu
    rw [inner_eq] at hu
    have e1 : ∀ w : E, JJ S u u w = WithLp.toLp 2
        ((Matrix.of fun l i => ∑ j, ∑ k, u j * u k * S i j k l).mulVec w) := by
      intro w
      ext l
      exact JJ_mulVec u w l
    rw [e1 z, e1, Matrix.mulVec_mulVec, hP u hu]
  have hadd : ∀ x y z z', JJ S x y (z + z') = JJ S x y z + JJ S x y z' := by
    intro x y z z'
    ext l
    simp only [JJ, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  have hsm : ∀ (c : ℝ) x y z, JJ S x y (c • z) = c • JJ S x y z := by
    intro c x y z
    ext l
    simp only [JJ, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring
  have hsm2 : ∀ (c : ℝ) x z, JJ S (c • x) (c • x) z = (c * c) • JJ S x x z := by
    intro c x z
    ext l
    simp only [JJ, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring
  refine ⟨?_, ?_, ?_, hadd, hsm, hsa, ?_, ?_, ?_, ?_⟩
  · intro x y z
    ext l
    simp only [JJ]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring
  · intro x x' y z
    ext l
    simp only [JJ, PiLp.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring
  · intro c x y z
    ext l
    simp only [JJ, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    ring
  · intro x y z
    refine ext_inner_right ℝ fun t => ?_
    rw [inner_zero_left, inner_add_left, inner_add_left, inner_JJ, inner_JJ, inner_JJ,
      Ph12 h1 z x y t, Ph12 h1 z y x t, Ph12 h1 x y z t]
    ring
  · intro x y z t
    rw [inner_JJ, inner_JJ, Ph12 h1 x z t y, Ph34 h2 z x t y, Phpair hp x t z y,
      Ph34 h2 z y x t]
    ring
  · intro x z
    by_cases hx : x = 0
    · subst hx
      have : ∀ w, JJ S 0 0 w = 0 := by
        intro w
        have := hsm2 0 0 w
        simpa using this
      rw [this, this, smul_zero]
    · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      have hu : ⟪‖x‖⁻¹ • x, ‖x‖⁻¹ • x⟫_ℝ = 1 := by
        rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
      have e := hunit _ z hu
      rw [hsm2, hsm2, hsm] at e
      have e2 := congrArg (fun t => (‖x‖ ^ 4) • t) e
      simp only [smul_smul] at e2
      rw [real_inner_self_eq_norm_sq]
      convert e2 using 2
      · rw [show ‖x‖ ^ 4 * (‖x‖⁻¹ * ‖x‖⁻¹ * (‖x‖⁻¹ * ‖x‖⁻¹)) = 1 by field_simp, one_smul]
      · field_simp
  · intro u hu
    have hu' := hu
    rw [inner_eq] at hu'
    let L : E →ₗ[ℝ] E := ⟨⟨JJ S u u, hadd u u⟩, fun c z => hsm c u u z⟩
    have hL : ∀ z, L z = JJ S u u z := fun _ => rfl
    have hid : IsIdempotentElem L := by
      refine LinearMap.ext fun z => ?_
      rw [Module.End.mul_apply, hL, hL, hunit u z hu]
    have htr : LinearMap.trace ℝ E L = 3 := by
      rw [LinearMap.trace_eq_sum_inner L (EuclideanSpace.basisFun (Fin 8) ℝ), ← hT u hu',
        Matrix.trace]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hL, real_inner_comm, inner_eq, Finset.sum_eq_single a]
      · have := JJ_mulVec (S := S) u (Pi.single a 1) a
        simp only [Matrix.mulVec_single_one] at this
        simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.single] using this
      · intro b _ hb
        simp [EuclideanSpace.basisFun_apply, hb]
      · simp
    have hfr : Module.finrank ℝ (LinearMap.range L) = 3 := by
      have := (LinearMap.IsIdempotentElem.isProj_range L hid).trace
      rw [htr] at this
      exact_mod_cast this.symm
    let b := (stdOrthonormalBasis ℝ (LinearMap.range L)).reindex (finCongr hfr)
    refine ⟨fun i => (b i : E), ?_, ?_, ?_⟩
    · exact b.orthonormal.comp_linearIsometry (LinearMap.range L).subtypeₗᵢ
    · intro i
      change JJ S u u (b i : E) = (b i : E)
      obtain ⟨y, hy⟩ := (b i).2
      rw [← hy, hL, hunit u y hu]
    · intro z hz
      have h0 : ∀ y : LinearMap.range L, ⟪z, (y : E)⟫_ℝ = 0 := by
        intro y
        rw [← b.sum_repr y]
        simp only [Submodule.coe_sum, Submodule.coe_smul, inner_sum, real_inner_smul_right]
        exact Finset.sum_eq_zero fun i _ => by rw [hz i, mul_zero]
      have h4 := h0 ⟨L (L z), ⟨L z, rfl⟩⟩
      rw [← inner_self_eq_zero (𝕜 := ℝ), hsa]
      exact h4

lemma JJcont : Continuous fun p : E × E × E => JJ S p.1 p.2.1 p.2.2 := by
  unfold JJ
  fun_prop

end Concrete

section Top

variable {u v w x : E}

lemma Fr.expand (h : Good J) (F : Fr J u v w x) (z : E) :
    J u u z = ⟪z, v⟫_ℝ • v + ⟪z, w⟫_ℝ • w + ⟪z, x⟫_ℝ • x := by
  have wv := F.s12.vw
  have xw := F.s23.wx
  have xv := F.s12.s23.wx
  have e : J u u (z + (-1 : ℝ) • (⟪z, v⟫_ℝ • v + ⟪z, w⟫_ℝ • w + ⟪z, x⟫_ℝ • x)) = 0 := by
    apply F.ex h
    · simp only [inner_add_left, real_inner_smul_left, F.vv, wv, xv]; ring
    · simp only [inner_add_left, real_inner_smul_left, F.ww, F.vw, xw]; ring
    · simp only [inner_add_left, real_inner_smul_left, F.xx, F.vx, F.wx]; ring
  simp only [h.a3, h.s3, F.jv, F.jw, F.jx] at e
  linear_combination (norm := module) e

/-- The conclusion for a pair u, v. -/
def Pr (J : E → E → E → E) (u v : E) : Prop :=
  ⟪u, u⟫_ℝ = 1 ∧ ⟪v, v⟫_ℝ = 1 ∧ J u u v = v ∧
    ∀ z, J v v z + ⟪z, v⟫_ℝ • v = J u u z + ⟪z, u⟫_ℝ • u

lemma matched (h : Good J) (F : Fr J u v w x) (hw : J v v w = w) (hx : J v v x = x) :
    Pr J u v := by
  have G : Fr J v u w x := ⟨F.vv, F.uu, F.ww, F.xx, h.perp F.jw, h.perp F.jx, F.wx, F.jvu h,
    hw, hx⟩
  refine ⟨F.uu, F.vv, F.jv, fun z => ?_⟩
  rw [F.expand h, G.expand h]
  module

lemma one_of (h : Good J) (vv : ⟪v, v⟫_ℝ = 1) (xx : ⟪x, x⟫_ℝ = 1)
    (hx : 1 ≤ ⟪J v v x, x⟫_ℝ) : J v v x = x := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  have e := h.nn v x
  rw [vv, one_mul] at e
  have e2 : ⟪J v v x - x, J v v x - x⟫_ℝ = 1 - ⟪J v v x, x⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right, e, xx, real_inner_comm (J v v x) x]
    ring
  have e3 := real_inner_self_nonneg (x := J v v x - x)
  linarith

lemma top (h : Good J) (F : Fr J u v w x) (hw : J v v w = w) : ∃ u v, Pr J u v := by
  by_cases h1 : 1 ≤ ⟪J v v x, x⟫_ℝ
  · exact ⟨u, v, matched h F hw (one_of h F.vv F.xx h1)⟩
  have hv : J w w v = v := by
    rw [h.du (u := v) (z := w) (by rw [hw, F.vv, one_smul]), F.ww, one_smul]
  by_cases h2 : 1 ≤ ⟪J w w x, x⟫_ℝ
  · exact ⟨u, w, matched h F.s12 hv (one_of h F.ww F.xx h2)⟩
  exfalso
  have k1 := F.top1 h hw (not_le.1 h1)
  have k2 := F.s12.top1 h hv (not_le.1 h2)
  have k3 := h.dz k1
  have k4 := h.dz k2
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c * c = 1 / 2 :=
    ⟨Real.sqrt (1 / 2), Real.mul_self_sqrt (by norm_num)⟩
  have wv := F.s12.vw
  have xw := F.s23.wx
  have xv := F.s12.s23.wx
  have m1 := h.xyx v x
  have m2 := h.xyx x v
  rw [k1, smul_zero] at m1
  rw [k3, smul_zero, h.sy x v] at m2
  have G : Fr J u (c • (v + x)) w (c • (v + (-1 : ℝ) • x)) := by
    refine ⟨F.uu, ?_, F.ww, ?_, ?_, ?_, ?_, ?_, F.jw, ?_⟩
    · simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        F.vv, F.xx, F.vx, xv]
      linear_combination 2 * hc
    · simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        F.vv, F.xx, F.vx, xv]
      linear_combination 2 * hc
    · simp only [inner_add_left, real_inner_smul_left, F.vw, xw]; ring
    · simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        F.vv, F.xx, F.vx, xv]
      ring
    · simp only [inner_add_right, real_inner_smul_right, wv, F.wx]; ring
    · rw [h.s3, h.a3, F.jv, F.jx]
    · rw [h.s3, h.a3, h.s3, F.jv, F.jx]
  have l1 : J (c • (v + x)) (c • (v + x)) w = (1 / 2 : ℝ) • (w + (2 : ℝ) • J v x w) := by
    simp only [h.a1, h.a2, h.s1, h.s2, h.sy x v, hw, k4]
    rw [← hc]
    module
  have l2 : J (c • (v + x)) (c • (v + x)) (c • (v + (-1 : ℝ) • x)) = 0 := by
    simp only [h.a1, h.a2, h.s1, h.s2, h.a3, h.s3, h.sy x v, h.xxx, k1, k3, m1, m2]
    module
  have l3 : ⟪J v x w, w⟫_ℝ = 0 := by rw [h.pr, hv]; exact F.vx
  have l4 : ⟪J v x w, v⟫_ℝ = 0 := by rw [h.sa, m1, inner_zero_right]
  have l5 : ⟪J v x w, x⟫_ℝ = 0 := by rw [h.sa, m2, inner_zero_right]
  have l6 : ⟪J (c • (v + x)) (c • (v + x)) w, w⟫_ℝ = 1 / 2 := by
    rw [l1]
    simp only [inner_add_left, real_inner_smul_left, l3, F.ww]; ring
  have l7 : ⟪J (c • (v + x)) (c • (v + x)) w, c • (v + (-1 : ℝ) • x)⟫_ℝ = 0 := by
    rw [l1]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, l4,
      l5, wv, F.wx]; ring
  have l8 := G.deq h l7 (by rw [l6]; norm_num) (by rw [l2, inner_zero_left]; norm_num)
  rw [l6, l2, inner_zero_left] at l8
  norm_num at l8

end Top

theorem core (h : Good J) (hc : Continuous fun p : E × E × E => J p.1 p.2.1 p.2.2) :
    ∃ u v, Pr J u v := by
  let K : Set (E × E × E) := {p | ⟪p.1, p.1⟫_ℝ = 1 ∧ ⟪p.2.1, p.2.1⟫_ℝ = 1 ∧
    ⟪p.2.2, p.2.2⟫_ℝ = 1 ∧ ⟪p.2.1, p.2.2⟫_ℝ = 0 ∧ J p.1 p.1 p.2.1 = p.2.1 ∧
    J p.1 p.1 p.2.2 = p.2.2}
  have c1 : Continuous fun p : E × E × E => J p.1 p.1 p.2.1 :=
    hc.comp (continuous_fst.prodMk (continuous_fst.prodMk continuous_snd.fst))
  have c2 : Continuous fun p : E × E × E => J p.1 p.1 p.2.2 :=
    hc.comp (continuous_fst.prodMk (continuous_fst.prodMk continuous_snd.snd))
  have c3 : Continuous fun p : E × E × E => ⟪J p.2.1 p.2.1 p.2.2, p.2.2⟫_ℝ :=
    (hc.comp (continuous_snd.fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd))).inner
      continuous_snd.snd
  have hcl : IsClosed K := by
    refine (isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((isClosed_eq c1 (by fun_prop)).inter (isClosed_eq c2 (by fun_prop))))))
  have nrm : ∀ y : E, ⟪y, y⟫_ℝ = 1 → ‖y‖ ≤ 1 := by
    intro y hy
    rw [real_inner_self_eq_norm_sq] at hy
    nlinarith [norm_nonneg y]
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded hcl
      ((Metric.isBounded_closedBall (x := (0 : E × E × E)) (r := 1)).subset ?_)
    rintro ⟨u, v, w⟩ ⟨h1, h2, h3, -⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
    exact max_le (nrm u h1) (max_le (nrm v h2) (nrm w h3))
  have hne : K.Nonempty := by
    obtain ⟨u, hu⟩ : ∃ u : E, ⟪u, u⟫_ℝ = 1 := by
      refine ⟨EuclideanSpace.single 0 1, ?_⟩
      rw [real_inner_self_eq_norm_sq]; simp
    obtain ⟨e, he, hJ, -⟩ := h.t1 u hu
    have hee := orthonormal_iff_ite.1 he
    exact ⟨(u, e 0, e 1), hu, by rw [hee, if_pos rfl], by rw [hee, if_pos rfl],
      by rw [hee, if_neg (by decide)], hJ 0, hJ 1⟩
  obtain ⟨⟨u, v, w⟩, ⟨uu, vv, ww, vw, jv, jw⟩, hmax⟩ := hK.exists_isMaxOn hne c3.continuousOn
  simp only at uu vv ww vw jv jw
  obtain ⟨x, F⟩ := h.exfr uu vv ww vw jv jw
  by_cases h1 : 1 ≤ ⟪J v v w, w⟫_ℝ
  · exact top h F (one_of h vv ww h1)
  exfalso
  refine low h (not_le.1 h1) ?_ F rfl
  intro u' v' w' hu jv' jw' hvw
  have nz : ∀ y : E, y ≠ 0 → ⟪‖y‖⁻¹ • y, ‖y‖⁻¹ • y⟫_ℝ = 1 := by
    intro y hy
    have : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  by_cases hv0 : v' = 0
  · subst hv0
    have : J 0 0 w' = 0 := by
      have := h.s1 0 0 0 w'
      simpa using this
    rw [this]; simp
  by_cases hw0 : w' = 0
  · subst hw0; simp
  have jj : ∀ y : E, J u' u' y = ⟪u', u'⟫_ℝ • y → ∀ r : ℝ,
      J (‖u'‖⁻¹ • u') (‖u'‖⁻¹ • u') (r • y) = r • y := by
    intro y hy r
    have hn : ‖u'‖ ≠ 0 := norm_ne_zero_iff.2 hu
    rw [h.s1, h.s2, h.s3, hy, real_inner_self_eq_norm_sq, smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp
  have hm := hmax (show (‖u'‖⁻¹ • u', ‖v'‖⁻¹ • v', ‖w'‖⁻¹ • w') ∈ K from
    ⟨nz u' hu, nz v' hv0, nz w' hw0, by
      simp only [real_inner_smul_left, real_inner_smul_right, hvw]; ring, jj v' jv' _, jj w' jw' _⟩)
  have hm' : ⟪J (‖v'‖⁻¹ • v') (‖v'‖⁻¹ • v') (‖w'‖⁻¹ • w'), ‖w'‖⁻¹ • w'⟫_ℝ ≤ ⟪J v v w, w⟫_ℝ := hm
  simp only [h.s1, h.s2, h.s3, real_inner_smul_left, real_inner_smul_right] at hm'
  have pv : 0 < ‖v'‖ := norm_pos_iff.2 hv0
  have pw : 0 < ‖w'‖ := norm_pos_iff.2 hw0
  rw [real_inner_self_eq_norm_sq v', real_inner_self_eq_norm_sq w']
  have e : ⟪J v' v' w', w'⟫_ℝ = (‖w'‖⁻¹ * (‖w'‖⁻¹ * (‖v'‖⁻¹ * (‖v'‖⁻¹ * ⟪J v' v' w', w'⟫_ℝ)))) *
      (‖v'‖ ^ 2 * ‖w'‖ ^ 2) := by field_simp
  rw [e]
  refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) hm') (by positivity)
  ring

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1

open OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro S hS hP hT
  obtain ⟨u, v, uu, vv, jv, hz⟩ := core (good hS hP hT) JJcont
  refine ⟨fun i => u i, fun i => v i, ?_, ?_, ?_, ?_⟩
  · rw [← inner_eq]; exact uu
  · rw [← inner_eq]; exact vv
  · funext l
    rw [← JJ_mulVec u (fun i => v i) l]
    exact congrArg (fun t : E => t l) jv
  · ext l i
    have e := congrArg (fun t : E => t l) (hz (WithLp.toLp 2 (Pi.single i 1)))
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, JJ_mulVec, inner_eq,
      Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply]
    rw [mul_comm (v l), mul_comm (u l)]
    exact e
