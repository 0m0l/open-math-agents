import OMAStatements.S_mo_402907

-- Problem: Dodecahedron deformation II
-- Upstream: formal-conjectures statements/mo-402907.lean:0 (declaration OMA.S_mo_402907.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-
Relay notes (claude lane, 2026-12-11).

* `tconf R S A B C` is the chirally tetrahedral (group T) configuration:
  cube vertices of even sign parity scaled by R, odd parity by S, and the
  12-orbit of (C, A, B).  `endpoint g = tconf 1 1 g (g - 1) 0` (proved below).
* In these coordinates all 12 faces are coplanar iff the 4 cubic forms
    E1 = A*B*R - A*B*S - A*C*R - A*C*S + 2*C*R*S
    E2 = A^2*R + A^2*S + A*B*R - A*B*S - A*C*R + A*C*S - 4*A*R*S - B^2*R + B^2*S
         + B*C*R + B*C*S + 2*B*R*S - C^2*R + C^2*S - 2*C*R*S
    E3 = -A^2*B + 2*A*B*S + A*C^2 + A*C*S - B^2*S - B*C*S - C^2*S
    E4 = -A^2*B + 2*A*B*R + A*C^2 - A*C*R - B^2*R + B*C*R - C^2*R
  vanish.  Pyritohedral slice: (u^2, u^2, u*v, v*(2*u - v), 0); it is valid
  except at v/u = 0 and v/u = 2 (edge [8,9] collapses), so it joins golden to
  3/2 and joins -1/2 to 1 - golden, but cannot cross between the two arcs.
* Numerical connectivity sweep of the whole T-family (3.1M samples, strict
  Lipschitz edge rule): the dodecahedron component is enclosed by edge-collapse
  curves (R = A = B = C, S = A = B = -C, B = C = 0).  So `middle` needs a path
  that breaks the T symmetry (e.g. dual-space / face-plane interpolation).
* PROVED here: `pyr_mem` (every pyritohedral a, b = a(2-a), a != 0, b != 0 is
  valid), `leg_start`, `leg_end`.  Only `middle` (rational 3/2 -> -1/2) is open.
* Face-plane chart obstruction (rigorous): describe a configuration by its 12
  face planes (n_f, c_f) and each vertex by Cramer's rule.  If the three face
  normals at every vertex stay independent along the path, the exterior angle
  at every vertex of every face stays in (-pi, 0) u (0, pi), so each face's
  turning number is constant.  Start faces are pentagons (turning number 1),
  end faces are pentagrams (2).  Hence any path must pass through configurations
  where the three planes at some vertex share a common line (a backtrack of
  that vertex in its faces), with every face backtracking an odd number of times.
  GF(2) sign bookkeeping (20 vertex determinants det(n_f,n_g,n_h), 30 edge
  determinants det[n_f c_f; n_g c_g; n_h c_h; n_k c_k]) with such vertex events
  only is consistent for event sets {} or all 20 vertices, so a working path
  also needs other degenerate passages (e.g. two adjacent faces momentarily
  coplanar).  Edge validity reduces to edge determinant != 0, face
  non-collinearity and global non-planarity then follow from edge validity
  (see the cross-product identities sketched in the session notes).
-/

open OMA.S_mo_402907

namespace MO402907

/-- Chirally tetrahedral vertex matrix (standard coordinates). -/
def tmat (R S A B C : ℝ) : Fin 20 → Fin 3 → ℝ :=
  ![![R, R, R], ![S, S, -S], ![S, -S, S], ![R, -R, -R], ![-S, S, S], ![-R, R, -R],
    ![-R, -R, R], ![-S, -S, -S], ![C, A, B], ![-C, A, -B], ![-C, -A, B], ![C, -A, -B],
    ![A, B, C], ![A, -B, -C], ![-A, B, -C], ![-A, -B, C], ![B, C, A], ![-B, -C, A],
    ![B, -C, -A], ![-B, C, -A]]

/-- Chirally tetrahedral configuration, in the view coordinates of the statement. -/
noncomputable def tconf (R S A B C : ℝ) : Configuration :=
  fun i => viewCoords (1 / 3) (tmat R S A B C i)

theorem vertexCoords_eq (g : ℝ) : vertexCoords g = tmat 1 1 g (g - 1) 0 := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp only [vertexCoords, tmat, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

theorem endpoint_eq (g : ℝ) : endpoint g = tconf 1 1 g (g - 1) 0 := by
  funext i
  simp only [endpoint, tconf, vertexCoords_eq]

theorem homog_eq (p : Configuration) (i : Fin 20) :
    homog p i = Matrix.vecCons 1 (p i) := rfl

set_option maxHeartbeats 2000000 in
theorem pyr_edges (a b : ℝ) (ha : a ≠ 0) (hb0 : b ≠ 0) (e : Fin 30) :
    tconf 1 1 a b 0 (edges e 0) ≠ tconf 1 1 a b 0 (edges e 1) := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  fin_cases e <;>
    simp [tconf, tmat, viewCoords, edges] at h0 h1 h2 <;>
    first | linarith | exact hb0 (by linarith) | exact ha (by linarith)
theorem pyr_face0 (a b : ℝ) (hb : b = a * (2 - a)) (ha : a ≠ 0) :
    (∀ skip : Fin 5, minor (homog (tconf 1 1 a b 0)) (faces 0 ∘ skip.succAbove) id = 0) ∧
      ∃ (verts : Fin 3 → Fin 5) (axes : Fin 3 → Fin 4),
        minor (homog (tconf 1 1 a b 0)) (faces 0 ∘ verts) axes ≠ 0 := by
  subst hb
  refine ⟨fun skip => ?_, ![0, 2, 3], ![0, 1, 2], ?_⟩
  · fin_cases skip <;>
      simp [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_succ_row_zero,
        Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · simp only [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_fin_three,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Function.comp_apply, id]
    intro h
    apply ha
    first
      | linear_combination (1 / 2 : ℝ) * h
      | linear_combination (-1 / 2 : ℝ) * h
theorem pyr_face1 (a b : ℝ) (hb : b = a * (2 - a)) (ha : a ≠ 0) :
    (∀ skip : Fin 5, minor (homog (tconf 1 1 a b 0)) (faces 1 ∘ skip.succAbove) id = 0) ∧
      ∃ (verts : Fin 3 → Fin 5) (axes : Fin 3 → Fin 4),
        minor (homog (tconf 1 1 a b 0)) (faces 1 ∘ verts) axes ≠ 0 := by
  subst hb
  refine ⟨fun skip => ?_, ![0, 1, 3], ![0, 1, 2], ?_⟩
  · fin_cases skip <;>
      simp [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_succ_row_zero,
        Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · simp only [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_fin_three,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Function.comp_apply, id]
    intro h
    apply ha
    first
      | linear_combination (1 / 2 : ℝ) * h
      | linear_combination (-1 / 2 : ℝ) * h
theorem pyr_face2 (a b : ℝ) (hb : b = a * (2 - a)) (ha : a ≠ 0) :
    (∀ skip : Fin 5, minor (homog (tconf 1 1 a b 0)) (faces 2 ∘ skip.succAbove) id = 0) ∧
      ∃ (verts : Fin 3 → Fin 5) (axes : Fin 3 → Fin 4),
        minor (homog (tconf 1 1 a b 0)) (faces 2 ∘ verts) axes ≠ 0 := by
  subst hb
  refine ⟨fun skip => ?_, ![0, 1, 3], ![0, 1, 2], ?_⟩
  · fin_cases skip <;>
      simp [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_succ_row_zero,
        Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · simp only [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_fin_three,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Function.comp_apply, id]
    intro h
    apply ha
    first
      | linear_combination (1 / 2 : ℝ) * h
      | linear_combination (-1 / 2 : ℝ) * h
theorem pyr_face3 (a b : ℝ) (hb : b = a * (2 - a)) (ha : a ≠ 0) :
    (∀ skip : Fin 5, minor (homog (tconf 1 1 a b 0)) (faces 3 ∘ skip.succAbove) id = 0) ∧
      ∃ (verts : Fin 3 → Fin 5) (axes : Fin 3 → Fin 4),
        minor (homog (tconf 1 1 a b 0)) (faces 3 ∘ verts) axes ≠ 0 := by
  subst hb
  refine ⟨fun skip => ?_, ![0, 2, 3], ![1, 2, 3], ?_⟩
  · fin_cases skip <;>
      simp [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_succ_row_zero,
        Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · simp only [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_fin_three,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Function.comp_apply, id]
    intro h
    apply ha
    first
      | linear_combination (1 / 2 : ℝ) * h
      | linear_combination (-1 / 2 : ℝ) * h
theorem pyr_face4 (a b : ℝ) (hb : b = a * (2 - a)) (ha : a ≠ 0) :
    (∀ skip : Fin 5, minor (homog (tconf 1 1 a b 0)) (faces 4 ∘ skip.succAbove) id = 0) ∧
      ∃ (verts : Fin 3 → Fin 5) (axes : Fin 3 → Fin 4),
        minor (homog (tconf 1 1 a b 0)) (faces 4 ∘ verts) axes ≠ 0 := by
  subst hb
  refine ⟨fun skip => ?_, ![0, 1, 3], ![1, 2, 3], ?_⟩
  · fin_cases skip <;>
      simp [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_succ_row_zero,
        Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · simp only [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_fin_three,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Function.comp_apply, id]
    intro h
    apply ha
    first
      | linear_combination (1 / 2 : ℝ) * h
      | linear_combination (-1 / 2 : ℝ) * h
theorem pyr_face5 (a b : ℝ) (hb : b = a * (2 - a)) (ha : a ≠ 0) :
    (∀ skip : Fin 5, minor (homog (tconf 1 1 a b 0)) (faces 5 ∘ skip.succAbove) id = 0) ∧
      ∃ (verts : Fin 3 → Fin 5) (axes : Fin 3 → Fin 4),
        minor (homog (tconf 1 1 a b 0)) (faces 5 ∘ verts) axes ≠ 0 := by
  subst hb
  refine ⟨fun skip => ?_, ![0, 2, 3], ![1, 2, 3], ?_⟩
  · fin_cases skip <;>
      simp [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_succ_row_zero,
        Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · simp only [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_fin_three,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Function.comp_apply, id]
    intro h
    apply ha
    first
      | linear_combination (1 / 2 : ℝ) * h
      | linear_combination (-1 / 2 : ℝ) * h
theorem pyr_face6 (a b : ℝ) (hb : b = a * (2 - a)) (ha : a ≠ 0) :
    (∀ skip : Fin 5, minor (homog (tconf 1 1 a b 0)) (faces 6 ∘ skip.succAbove) id = 0) ∧
      ∃ (verts : Fin 3 → Fin 5) (axes : Fin 3 → Fin 4),
        minor (homog (tconf 1 1 a b 0)) (faces 6 ∘ verts) axes ≠ 0 := by
  subst hb
  refine ⟨fun skip => ?_, ![0, 1, 3], ![1, 2, 3], ?_⟩
  · fin_cases skip <;>
      simp [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_succ_row_zero,
        Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · simp only [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_fin_three,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Function.comp_apply, id]
    intro h
    apply ha
    first
      | linear_combination (1 / 2 : ℝ) * h
      | linear_combination (-1 / 2 : ℝ) * h
theorem pyr_face7 (a b : ℝ) (hb : b = a * (2 - a)) (ha : a ≠ 0) :
    (∀ skip : Fin 5, minor (homog (tconf 1 1 a b 0)) (faces 7 ∘ skip.succAbove) id = 0) ∧
      ∃ (verts : Fin 3 → Fin 5) (axes : Fin 3 → Fin 4),
        minor (homog (tconf 1 1 a b 0)) (faces 7 ∘ verts) axes ≠ 0 := by
  subst hb
  refine ⟨fun skip => ?_, ![0, 2, 3], ![0, 1, 2], ?_⟩
  · fin_cases skip <;>
      simp [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_succ_row_zero,
        Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · simp only [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_fin_three,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Function.comp_apply, id]
    intro h
    apply ha
    first
      | linear_combination (1 / 2 : ℝ) * h
      | linear_combination (-1 / 2 : ℝ) * h
theorem pyr_face8 (a b : ℝ) (hb : b = a * (2 - a)) (ha : a ≠ 0) :
    (∀ skip : Fin 5, minor (homog (tconf 1 1 a b 0)) (faces 8 ∘ skip.succAbove) id = 0) ∧
      ∃ (verts : Fin 3 → Fin 5) (axes : Fin 3 → Fin 4),
        minor (homog (tconf 1 1 a b 0)) (faces 8 ∘ verts) axes ≠ 0 := by
  subst hb
  refine ⟨fun skip => ?_, ![0, 1, 3], ![1, 2, 3], ?_⟩
  · fin_cases skip <;>
      simp [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_succ_row_zero,
        Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · simp only [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_fin_three,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Function.comp_apply, id]
    intro h
    apply ha
    first
      | linear_combination (1 / 2 : ℝ) * h
      | linear_combination (-1 / 2 : ℝ) * h
theorem pyr_face9 (a b : ℝ) (hb : b = a * (2 - a)) (ha : a ≠ 0) :
    (∀ skip : Fin 5, minor (homog (tconf 1 1 a b 0)) (faces 9 ∘ skip.succAbove) id = 0) ∧
      ∃ (verts : Fin 3 → Fin 5) (axes : Fin 3 → Fin 4),
        minor (homog (tconf 1 1 a b 0)) (faces 9 ∘ verts) axes ≠ 0 := by
  subst hb
  refine ⟨fun skip => ?_, ![0, 1, 3], ![1, 2, 3], ?_⟩
  · fin_cases skip <;>
      simp [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_succ_row_zero,
        Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · simp only [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_fin_three,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Function.comp_apply, id]
    intro h
    apply ha
    first
      | linear_combination (1 / 2 : ℝ) * h
      | linear_combination (-1 / 2 : ℝ) * h
theorem pyr_face10 (a b : ℝ) (hb : b = a * (2 - a)) (ha : a ≠ 0) :
    (∀ skip : Fin 5, minor (homog (tconf 1 1 a b 0)) (faces 10 ∘ skip.succAbove) id = 0) ∧
      ∃ (verts : Fin 3 → Fin 5) (axes : Fin 3 → Fin 4),
        minor (homog (tconf 1 1 a b 0)) (faces 10 ∘ verts) axes ≠ 0 := by
  subst hb
  refine ⟨fun skip => ?_, ![0, 1, 3], ![0, 1, 2], ?_⟩
  · fin_cases skip <;>
      simp [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_succ_row_zero,
        Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · simp only [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_fin_three,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Function.comp_apply, id]
    intro h
    apply ha
    first
      | linear_combination (1 / 2 : ℝ) * h
      | linear_combination (-1 / 2 : ℝ) * h
theorem pyr_face11 (a b : ℝ) (hb : b = a * (2 - a)) (ha : a ≠ 0) :
    (∀ skip : Fin 5, minor (homog (tconf 1 1 a b 0)) (faces 11 ∘ skip.succAbove) id = 0) ∧
      ∃ (verts : Fin 3 → Fin 5) (axes : Fin 3 → Fin 4),
        minor (homog (tconf 1 1 a b 0)) (faces 11 ∘ verts) axes ≠ 0 := by
  subst hb
  refine ⟨fun skip => ?_, ![0, 1, 3], ![0, 1, 2], ?_⟩
  · fin_cases skip <;>
      simp [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_succ_row_zero,
        Fin.sum_univ_succ, Fin.succAbove] <;> ring
  · simp only [minor, homog_eq, faces, tconf, tmat, viewCoords, Matrix.det_fin_three,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Function.comp_apply, id]
    intro h
    apply ha
    first
      | linear_combination (1 / 2 : ℝ) * h
      | linear_combination (-1 / 2 : ℝ) * h
theorem pyr_global (a b : ℝ) :
    ∃ verts : Fin 4 → Fin 20, minor (homog (tconf 1 1 a b 0)) verts id ≠ 0 := by
  refine ⟨![0, 3, 5, 6], ?_⟩
  simp [minor, homog_eq, tconf, tmat, viewCoords, Matrix.det_succ_row_zero,
    Fin.sum_univ_succ, Fin.succAbove]
  norm_num

/-- Every pyritohedral configuration with `a ≠ 0` and `a ≠ 2` is valid. -/
theorem pyr_mem (a b : ℝ) (hb : b = a * (2 - a)) (ha : a ≠ 0) (hb0 : b ≠ 0) :
    tconf 1 1 a b 0 ∈ valid := by
  refine ⟨pyr_edges a b ha hb0, fun f => ?_, pyr_global a b⟩
  fin_cases f
  · exact pyr_face0 a b hb ha
  · exact pyr_face1 a b hb ha
  · exact pyr_face2 a b hb ha
  · exact pyr_face3 a b hb ha
  · exact pyr_face4 a b hb ha
  · exact pyr_face5 a b hb ha
  · exact pyr_face6 a b hb ha
  · exact pyr_face7 a b hb ha
  · exact pyr_face8 a b hb ha
  · exact pyr_face9 a b hb ha
  · exact pyr_face10 a b hb ha
  · exact pyr_face11 a b hb ha

theorem tconf_cont {f g h k l : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hk : Continuous k) (hl : Continuous l) :
    Continuous fun t => tconf (f t) (g t) (h t) (k t) (l t) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [tconf, tmat, viewCoords] <;> fun_prop

theorem golden_sq : golden ^ 2 = golden + 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold golden
  nlinarith [h5]

theorem golden_bounds : 3 / 2 < golden ∧ golden < 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  unfold golden
  constructor <;> nlinarith [h5, h0]

/-- Pyritohedral leg from the dodecahedron to the rational pyritohedron v/u = 3/2. -/
theorem leg_start :
    JoinedIn valid (tconf 1 1 golden (golden - 1) 0) (tconf 1 1 (3 / 2) (3 / 4) 0) := by
  obtain ⟨g1, g2⟩ := golden_bounds
  have gs := golden_sq
  refine JoinedIn.ofLine
    (f := fun t => tconf 1 1 (golden + t * (3 / 2 - golden))
      ((golden + t * (3 / 2 - golden)) * (2 - (golden + t * (3 / 2 - golden)))) 0)
    (tconf_cont continuous_const continuous_const (by fun_prop) (by fun_prop)
      continuous_const).continuousOn ?_ ?_ ?_
  · simp only [zero_mul, add_zero]
    congr 1
    nlinarith [gs]
  · norm_num
  · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hA : 3 / 2 ≤ golden + t * (3 / 2 - golden) := by nlinarith
    have hB : golden + t * (3 / 2 - golden) < 2 := by nlinarith
    apply pyr_mem _ _ rfl
    · intro h; linarith
    · apply mul_ne_zero <;> intro h <;> linarith

/-! ### General geometric and linear invariance helpers -/

lemma det_eq_zero_of_kernel {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {w : Fin n → ℝ}
    (hw : ∃ j, w j ≠ 0) (hM : M.mulVec w = 0) : M.det = 0 := by
  obtain ⟨j, hj⟩ := hw
  have h1 : (M.adjugate * M).mulVec w = 0 := by
    rw [← Matrix.mulVec_mulVec, hM, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul] at h1
  have h2 := congrFun h1 j
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply] at h2
  exact (mul_eq_zero.mp h2).resolve_right hj

def OnPlane (a b c d : ℝ) (p : Fin 3 → ℝ) : Prop :=
  a * p 0 + b * p 1 + c * p 2 = d

lemma onPlane_vec3 (a b c d x y z : ℝ) :
    OnPlane a b c d ![x, y, z] ↔ a * x + b * y + c * z = d := Iff.rfl

lemma face_coplanar_of_plane (p : Configuration) (f : Fin 12) (a b c d : ℝ)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (hplane : ∀ k : Fin 5, OnPlane a b c d (p (faces f k))) :
    ∀ skip : Fin 5, minor (homog p) (faces f ∘ skip.succAbove) id = 0 := by
  intro skip
  apply det_eq_zero_of_kernel (w := ![-d, a, b, c])
  · rcases hne with ha | hb | hc
    · exact ⟨1, by simpa using ha⟩
    · exact ⟨2, by simpa using hb⟩
    · exact ⟨3, by simpa using hc⟩
  · ext i
    have hp := hplane (skip.succAbove i)
    simp only [OnPlane] at hp
    simp [Matrix.mulVec, dotProduct, homog_eq, Fin.sum_univ_succ]
    linarith

def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

lemma cross3_0 (u v : Fin 3 → ℝ) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
lemma cross3_1 (u v : Fin 3 → ℝ) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
lemma cross3_2 (u v : Fin 3 → ℝ) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl
lemma vec3_0 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
lemma vec3_1 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
lemma vec3_2 (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

def cross2 (a b c : Fin 2 → ℝ) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

def NonCollinear3 (u v w : Fin 3 → ℝ) : Prop :=
  cross3 (fun t => v t - u t) (fun t => w t - u t) ≠ 0

lemma minor_cross3_0 (p : Configuration) (v0 v1 v2 : Fin 20) :
    minor (homog p) ![v0, v1, v2] ![0, 2, 3] =
      cross3 (fun t => p v1 t - p v0 t) (fun t => p v2 t - p v0 t) 0 := by
  simp [minor, homog_eq, cross3, Matrix.det_fin_three]
  ring

lemma minor_cross3_1 (p : Configuration) (v0 v1 v2 : Fin 20) :
    minor (homog p) ![v0, v1, v2] ![0, 1, 3] =
      -cross3 (fun t => p v1 t - p v0 t) (fun t => p v2 t - p v0 t) 1 := by
  simp [minor, homog_eq, cross3, Matrix.det_fin_three]
  ring

lemma minor_cross3_2 (p : Configuration) (v0 v1 v2 : Fin 20) :
    minor (homog p) ![v0, v1, v2] ![0, 1, 2] =
      cross3 (fun t => p v1 t - p v0 t) (fun t => p v2 t - p v0 t) 2 := by
  simp [minor, homog_eq, cross3, Matrix.det_fin_three]
  ring

lemma face_noncollinear_of_cross (p : Configuration) (f : Fin 12) (i j k : Fin 5)
    (h : NonCollinear3 (p (faces f i)) (p (faces f j)) (p (faces f k))) :
    ∃ (verts : Fin 3 → Fin 5) (axes : Fin 3 → Fin 4),
      minor (homog p) (faces f ∘ verts) axes ≠ 0 := by
  have hcomp : ∃ r : Fin 3,
      cross3 (fun t => p (faces f j) t - p (faces f i) t)
             (fun t => p (faces f k) t - p (faces f i) t) r ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h (funext hall)
  obtain ⟨r, hr⟩ := hcomp
  have hfc : faces f ∘ ![i, j, k] = ![faces f i, faces f j, faces f k] := by
    ext m; fin_cases m <;> rfl
  fin_cases r
  · refine ⟨![i, j, k], ![0, 2, 3], ?_⟩
    rw [hfc, minor_cross3_0]; exact hr
  · refine ⟨![i, j, k], ![0, 1, 3], ?_⟩
    rw [hfc, minor_cross3_1]; exact neg_ne_zero.mpr hr
  · refine ⟨![i, j, k], ![0, 1, 2], ?_⟩
    rw [hfc, minor_cross3_2]; exact hr

lemma nonCollinear3_of_cross3_ne {u v w : Fin 3 → ℝ} (r : Fin 3)
    (hr : cross3 (fun t => v t - u t) (fun t => w t - u t) r ≠ 0) :
    NonCollinear3 u v w := by
  intro h
  exact hr (congrFun h r)

lemma nonCollinear3_of_xy {u v w : Fin 3 → ℝ}
    (h : cross2 ![u 0, u 1] ![v 0, v 1] ![w 0, w 1] ≠ 0) :
    NonCollinear3 u v w := by
  apply nonCollinear3_of_cross3_ne 2
  simpa [cross3, cross2] using h

lemma minor_eq_zero_of_collinear (p : Configuration) (verts : Fin 3 → Fin 20)
    (axes : Fin 3 → Fin 4)
    (h : cross3 (fun t => p (verts 1) t - p (verts 0) t)
                (fun t => p (verts 2) t - p (verts 0) t) = 0) :
    minor (homog p) verts axes = 0 := by
  set u : Fin 3 → ℝ := fun t => p (verts 1) t - p (verts 0) t
  set w : Fin 3 → ℝ := fun t => p (verts 2) t - p (verts 0) t
  have h0 : u 1 * w 2 - u 2 * w 1 = 0 := by simpa [cross3] using congrFun h 0
  have h1 : u 2 * w 0 - u 0 * w 2 = 0 := by simpa [cross3] using congrFun h 1
  have h2 : u 0 * w 1 - u 1 * w 0 = 0 := by simpa [cross3] using congrFun h 2
  by_cases hw : w = 0
  · have hrow : p (verts 2) = p (verts 0) := by
      ext t; have := congrFun hw t; simp only [w, Pi.zero_apply] at this; linarith
    have hM : (Matrix.of fun i j => homog p (verts i) (axes j)).transpose.mulVec ![1, 0, -1] = 0 := by
      ext j
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, homog_eq, hrow]
    unfold minor
    rw [← Matrix.det_transpose]
    exact det_eq_zero_of_kernel ⟨0, by norm_num⟩ hM
  · have hwj : ∃ j : Fin 3, w j ≠ 0 := by
      by_contra hall; push Not at hall; exact hw (funext hall)
    obtain ⟨j, hj⟩ := hwj
    set c : ℝ := u j / w j
    have huw : ∀ i : Fin 3, u i = c * w i := by
      intro i
      have hcross : u i * w j = u j * w i := by
        fin_cases i <;> fin_cases j <;>
          dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
      dsimp only [c]
      field_simp [hj]
      linarith
    have hM : (Matrix.of fun i j => homog p (verts i) (axes j)).transpose.mulVec ![1 - c, -1, c] = 0 := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero, Pi.zero_apply]
      generalize axes k = a
      fin_cases a
      · change (1 : ℝ) * (1 - c) + (1 * -1 + 1 * c) = 0; ring
      · have hi := huw 0; simp only [u, w] at hi
        change p (verts 0) 0 * (1 - c) + (p (verts 1) 0 * -1 + p (verts 2) 0 * c) = 0; linarith
      · have hi := huw 1; simp only [u, w] at hi
        change p (verts 0) 1 * (1 - c) + (p (verts 1) 1 * -1 + p (verts 2) 1 * c) = 0; linarith
      · have hi := huw 2; simp only [u, w] at hi
        change p (verts 0) 2 * (1 - c) + (p (verts 1) 2 * -1 + p (verts 2) 2 * c) = 0; linarith
    unfold minor
    rw [← Matrix.det_transpose]
    exact det_eq_zero_of_kernel ⟨1, by norm_num⟩ hM

lemma cross3_applyLin (A : Matrix (Fin 3) (Fin 3) ℝ) (u w : Fin 3 → ℝ) :
    A.transpose.mulVec (cross3 (A.mulVec u) (A.mulVec w)) = A.det • cross3 u w := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, cross3, Matrix.det_fin_three, Fin.sum_univ_succ] <;> ring

def applyLin (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Configuration) : Configuration :=
  fun i => A.mulVec (p i)

def liftLin (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 0, 0, 0],
    ![0, A 0 0, A 1 0, A 2 0],
    ![0, A 0 1, A 1 1, A 2 1],
    ![0, A 0 2, A 1 2, A 2 2]]

lemma det_liftLin (A : Matrix (Fin 3) (Fin 3) ℝ) : (liftLin A).det = A.det := by
  have hsub : (liftLin A).submatrix Fin.succ Fin.succ = A.transpose := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hrow0 : ∀ j : Fin 3, liftLin A 0 j.succ = 0 := by intro j; fin_cases j <;> rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [hrow0, hsub, show liftLin A 0 0 = 1 from rfl]

lemma minor_applyLin (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Configuration) (verts : Fin 4 → Fin 20) :
    minor (homog (applyLin A p)) verts id = minor (homog p) verts id * A.det := by
  have hc0 : ∀ r : Fin 4, liftLin A r 0 = ![1, 0, 0, 0] r := by intro r; fin_cases r <;> rfl
  have hc1 : ∀ r : Fin 4, liftLin A r 1 = ![0, A 0 0, A 0 1, A 0 2] r := by intro r; fin_cases r <;> rfl
  have hc2 : ∀ r : Fin 4, liftLin A r 2 = ![0, A 1 0, A 1 1, A 1 2] r := by intro r; fin_cases r <;> rfl
  have hc3 : ∀ r : Fin 4, liftLin A r 3 = ![0, A 2 0, A 2 1, A 2 2] r := by intro r; fin_cases r <;> rfl
  rw [← det_liftLin A]
  unfold minor
  rw [← Matrix.det_mul]
  congr 1
  ext i j
  fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, hc0, homog_eq]
  · change applyLin A p (verts i) 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_succ, hc1, homog_eq, applyLin, Matrix.mulVec, dotProduct]; ring
  · change applyLin A p (verts i) 1 = _
    simp [Matrix.mul_apply, Fin.sum_univ_succ, hc2, homog_eq, applyLin, Matrix.mulVec, dotProduct]; ring
  · change applyLin A p (verts i) 2 = _
    simp [Matrix.mul_apply, Fin.sum_univ_succ, hc3, homog_eq, applyLin, Matrix.mulVec, dotProduct]; ring

lemma valid_applyLin {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) {p : Configuration}
    (hp : p ∈ valid) : applyLin A p ∈ valid := by
  rcases hp with ⟨hedges, hfaces, ⟨gverts, hg⟩⟩
  refine ⟨?_, ?_, gverts, ?_⟩
  · intro e heq
    apply hedges e
    have hsub : A.mulVec (p (edges e 0) - p (edges e 1)) = 0 := by
      rw [Matrix.mulVec_sub, sub_eq_zero]; exact heq
    have h1 : (A.adjugate * A).mulVec (p (edges e 0) - p (edges e 1)) = 0 := by
      rw [← Matrix.mulVec_mulVec, hsub, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul] at h1
    ext j
    have h2 := congrFun h1 j
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      Pi.sub_apply, Pi.zero_apply] at h2
    linarith [(mul_eq_zero.mp h2).resolve_left hA]
  · intro f
    obtain ⟨hcop, verts, axes, hnc⟩ := hfaces f
    refine ⟨fun skip => ?_, ?_⟩
    · rw [minor_applyLin, hcop skip, zero_mul]
    · have hcr : cross3 (fun t => p (faces f (verts 1)) t - p (faces f (verts 0)) t)
                        (fun t => p (faces f (verts 2)) t - p (faces f (verts 0)) t) ≠ 0 := by
        intro hz
        exact hnc (minor_eq_zero_of_collinear p (faces f ∘ verts) axes hz)
      have hcrA : NonCollinear3 (applyLin A p (faces f (verts 0)))
                                (applyLin A p (faces f (verts 1)))
                                (applyLin A p (faces f (verts 2))) := by
        intro hz
        have h1 : A.transpose.mulVec (cross3 (A.mulVec (fun t => p (faces f (verts 1)) t - p (faces f (verts 0)) t))
                                    (A.mulVec (fun t => p (faces f (verts 2)) t - p (faces f (verts 0)) t))) = 0 := by
          have heq1 : A.mulVec (fun t => p (faces f (verts 1)) t - p (faces f (verts 0)) t) =
              fun t => applyLin A p (faces f (verts 1)) t - applyLin A p (faces f (verts 0)) t :=
            Matrix.mulVec_sub A (p (faces f (verts 1))) (p (faces f (verts 0)))
          have heq2 : A.mulVec (fun t => p (faces f (verts 2)) t - p (faces f (verts 0)) t) =
              fun t => applyLin A p (faces f (verts 2)) t - applyLin A p (faces f (verts 0)) t :=
            Matrix.mulVec_sub A (p (faces f (verts 2))) (p (faces f (verts 0)))
          rw [heq1, heq2, hz, Matrix.mulVec_zero]
        rw [cross3_applyLin] at h1
        apply hcr
        ext r
        have h2 := congrFun h1 r
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
        exact (mul_eq_zero.mp h2).resolve_left hA
      exact face_noncollinear_of_cross (applyLin A p) f (verts 0) (verts 1) (verts 2) hcrA
  · rw [minor_applyLin]
    exact mul_ne_zero hg hA

lemma applyLin_continuous (A : Matrix (Fin 3) (Fin 3) ℝ) : Continuous (applyLin A) := by
  apply continuous_pi; intro i; apply continuous_pi; intro j
  simp only [applyLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fun_prop

lemma joinedIn_applyLin {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.det ≠ 0) {p q : Configuration}
    (h : JoinedIn valid p q) : JoinedIn valid (applyLin A p) (applyLin A q) := by
  obtain ⟨γ, hγ⟩ := h
  refine ⟨γ.map (applyLin_continuous A), ?_⟩
  intro t
  exact valid_applyLin hA (hγ t)

lemma joinedIn_applyLin_path {p : Configuration} (hp : p ∈ valid)
    {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hcont : ∀ i j : Fin 3, Continuous fun t => A t i j)
    (hdet : ∀ t ∈ Set.Icc (0 : ℝ) 1, (A t).det ≠ 0) :
    JoinedIn valid (applyLin (A 0) p) (applyLin (A 1) p) := by
  refine JoinedIn.ofLine (f := fun t => applyLin (A t) p) ?_ rfl rfl ?_
  · apply Continuous.continuousOn
    apply continuous_pi; intro i; apply continuous_pi; intro j
    simp only [applyLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h0 := hcont j 0; have h1 := hcont j 1; have h2 := hcont j 2
    fun_prop
  · rintro _ ⟨t, ht, rfl⟩
    exact valid_applyLin (hdet t ht) hp

noncomputable def viewMat : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, -1, 0], ![0, 1, -1], ![1 / 3, 1 / 3, 1 / 3]]

lemma det_viewMat : viewMat.det = 1 := by
  rw [Matrix.det_fin_three]
  simp [viewMat]
  norm_num

lemma endpoint_eq_applyLin (g : ℝ) : endpoint g = applyLin viewMat (vertexCoords g) := by
  ext i j
  fin_cases j <;>
    simp [endpoint, viewCoords, applyLin, viewMat, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> ring

lemma global3d_of_horiz (p : Configuration) (v0 v1 v2 v3 : Fin 20) (zA zB : ℝ)
    (hz0 : p v0 2 = zA) (hz1 : p v1 2 = zA) (hz2 : p v2 2 = zA) (hz3 : p v3 2 = zB)
    (hz : zA ≠ zB) (hcr : cross2 ![p v0 0, p v0 1] ![p v1 0, p v1 1] ![p v2 0, p v2 1] ≠ 0) :
    ∃ verts : Fin 4 → Fin 20, minor (homog p) verts id ≠ 0 := by
  refine ⟨![v0, v1, v2, v3], ?_⟩
  have hval : minor (homog p) ![v0, v1, v2, v3] id =
      (zB - zA) * cross2 ![p v0 0, p v0 1] ![p v1 0, p v1 1] ![p v2 0, p v2 1] := by
    simp [minor, homog_eq, cross2, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
      Fin.succAbove, hz0, hz1, hz2, hz3]
    ring
  rw [hval]
  exact mul_ne_zero (sub_ne_zero.mpr hz.symm) hcr

/-! ### 4-ring combinatorial decomposition -/

def ringConf (r1 r2 r3 r4 : Fin 5 → Fin 3 → ℝ) : Configuration :=
  ![r1 0, r3 0, r2 4, r4 4, r1 2, r3 1, r2 3, r4 2,
    r1 1, r2 1, r3 3, r4 3, r2 0, r3 4, r2 2, r3 2,
    r1 4, r1 3, r4 0, r4 1]

lemma ringConf_cont {r1 r2 r3 r4 : ℝ → Fin 5 → Fin 3 → ℝ}
    (h1 : ∀ k j, Continuous fun t => r1 t k j)
    (h2 : ∀ k j, Continuous fun t => r2 t k j)
    (h3 : ∀ k j, Continuous fun t => r3 t k j)
    (h4 : ∀ k j, Continuous fun t => r4 t k j) :
    Continuous fun t => ringConf (r1 t) (r2 t) (r3 t) (r4 t) := by
  apply continuous_pi; intro i; apply continuous_pi; intro j
  fin_cases i <;>
    first | exact h1 _ j | exact h2 _ j | exact h3 _ j | exact h4 _ j

lemma ringConf_mem {r1 r2 r3 r4 : Fin 5 → Fin 3 → ℝ}
    (he1 : ∀ k : Fin 5, r1 k ≠ r1 (k + 1))
    (he4 : ∀ k : Fin 5, r4 k ≠ r4 (k + 1))
    (he12 : ∀ k : Fin 5, r1 k ≠ r2 k)
    (he34 : ∀ k : Fin 5, r3 k ≠ r4 k)
    (he23a : ∀ k : Fin 5, r2 k ≠ r3 k)
    (he23b : ∀ k : Fin 5, r2 k ≠ r3 (k + 4))
    (hFN_p : ∃ a b c d, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ ∀ k : Fin 5, OnPlane a b c d (r1 k))
    (hFN_nc : ∃ i j k : Fin 5, NonCollinear3 (r1 i) (r1 j) (r1 k))
    (hFS_p : ∃ a b c d, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ ∀ k : Fin 5, OnPlane a b c d (r4 k))
    (hFS_nc : ∃ i j k : Fin 5, NonCollinear3 (r4 i) (r4 j) (r4 k))
    (hUp_p : ∀ k : Fin 5, ∃ a b c d, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      OnPlane a b c d (r1 k) ∧ OnPlane a b c d (r1 (k + 1)) ∧
      OnPlane a b c d (r2 k) ∧ OnPlane a b c d (r2 (k + 1)) ∧ OnPlane a b c d (r3 k))
    (hUp_nc : ∀ k : Fin 5, NonCollinear3 (r1 k) (r1 (k + 1)) (r2 k) ∨
      NonCollinear3 (r2 k) (r2 (k + 1)) (r3 k))
    (hLo_p : ∀ k : Fin 5, ∃ a b c d, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      OnPlane a b c d (r4 (k + 4)) ∧ OnPlane a b c d (r4 k) ∧
      OnPlane a b c d (r3 (k + 4)) ∧ OnPlane a b c d (r3 k) ∧ OnPlane a b c d (r2 k))
    (hLo_nc : ∀ k : Fin 5, NonCollinear3 (r4 (k + 4)) (r4 k) (r3 k) ∨
      NonCollinear3 (r3 (k + 4)) (r3 k) (r2 k) ∨
      NonCollinear3 (r4 (k + 4)) (r4 k) (r2 k))
    (hglob : ∃ verts : Fin 4 → Fin 20, minor (homog (ringConf r1 r2 r3 r4)) verts id ≠ 0) :
    ringConf r1 r2 r3 r4 ∈ valid := by
  refine ⟨?_, ?_, hglob⟩
  · intro e
    fin_cases e
    · exact he1 0
    · exact he12 0
    · exact (he1 4).symm
    · exact (he23b 1).symm
    · exact (he23a 0).symm
    · exact he34 0
    · exact he23b 4
    · exact he23a 4
    · exact (he12 4).symm
    · exact (he4 3).symm
    · exact (he34 4).symm
    · exact he4 4
    · exact (he1 1).symm
    · exact he12 2
    · exact he1 2
    · exact (he23a 1).symm
    · exact (he23b 2).symm
    · exact he34 1
    · exact he23a 3
    · exact he23b 3
    · exact (he12 3).symm
    · exact he4 2
    · exact (he34 2).symm
    · exact (he4 1).symm
    · exact he12 1
    · exact he34 3
    · exact he23b 0
    · exact he23a 2
    · exact (he1 3).symm
    · exact he4 0
  · intro f
    fin_cases f
    · -- f = 0: F_N = [r1 0, r1 1, r1 2, r1 3, r1 4]
      obtain ⟨a, b, c, d, hne, hp⟩ := hFN_p
      obtain ⟨i, j, k, hnc⟩ := hFN_nc
      refine ⟨face_coplanar_of_plane _ 0 a b c d hne fun m => ?_,
        face_noncollinear_of_cross _ 0 i j k ?_⟩
      · fin_cases m <;> exact hp _
      · have hfn : ∀ m : Fin 5, ringConf r1 r2 r3 r4 (faces 0 m) = r1 m := by
          intro m; fin_cases m <;> rfl
        rw [hfn i, hfn j, hfn k]; exact hnc
    · -- f = 1: Upper 0 = [r1 0, r1 1, r2 1, r3 0, r2 0]
      obtain ⟨a, b, c, d, hne, hp1, hp2, hp3, hp4, hp5⟩ := hUp_p 0
      refine ⟨face_coplanar_of_plane _ 1 a b c d hne fun m => ?_, ?_⟩
      · fin_cases m <;> assumption
      · rcases hUp_nc 0 with h | h
        · exact face_noncollinear_of_cross _ 1 0 1 4 h
        · exact face_noncollinear_of_cross _ 1 4 2 3 h
    · -- f = 2: Upper 4 = [r1 0, r2 0, r3 4, r2 4, r1 4]
      obtain ⟨a, b, c, d, hne, hp1, hp2, hp3, hp4, hp5⟩ := hUp_p 4
      refine ⟨face_coplanar_of_plane _ 2 a b c d hne fun m => ?_, ?_⟩
      · fin_cases m <;> assumption
      · rcases hUp_nc 4 with h | h
        · exact face_noncollinear_of_cross _ 2 4 0 3 h
        · exact face_noncollinear_of_cross _ 2 3 1 2 h
    · -- f = 3: Lower 1 = [r3 0, r2 1, r3 1, r4 1, r4 0]
      obtain ⟨a, b, c, d, hne, hp1, hp2, hp3, hp4, hp5⟩ := hLo_p 1
      refine ⟨face_coplanar_of_plane _ 3 a b c d hne fun m => ?_, ?_⟩
      · fin_cases m <;> assumption
      · rcases hLo_nc 1 with h | h | h
        · exact face_noncollinear_of_cross _ 3 4 3 2 h
        · exact face_noncollinear_of_cross _ 3 0 2 1 h
        · exact face_noncollinear_of_cross _ 3 4 3 1 h
    · -- f = 4: Lower 0 = [r3 0, r2 0, r3 4, r4 4, r4 0]
      obtain ⟨a, b, c, d, hne, hp1, hp2, hp3, hp4, hp5⟩ := hLo_p 0
      refine ⟨face_coplanar_of_plane _ 4 a b c d hne fun m => ?_, ?_⟩
      · fin_cases m <;> assumption
      · rcases hLo_nc 0 with h | h | h
        · exact face_noncollinear_of_cross _ 4 3 4 0 h
        · exact face_noncollinear_of_cross _ 4 2 0 1 h
        · exact face_noncollinear_of_cross _ 4 3 4 1 h
    · -- f = 5: Upper 3 = [r2 4, r3 3, r2 3, r1 3, r1 4]
      obtain ⟨a, b, c, d, hne, hp1, hp2, hp3, hp4, hp5⟩ := hUp_p 3
      refine ⟨face_coplanar_of_plane _ 5 a b c d hne fun m => ?_, ?_⟩
      · fin_cases m <;> assumption
      · rcases hUp_nc 3 with h | h
        · exact face_noncollinear_of_cross _ 5 3 4 2 h
        · exact face_noncollinear_of_cross _ 5 2 0 1 h
    · -- f = 6: Lower 4 = [r2 4, r3 3, r4 3, r4 4, r3 4]
      obtain ⟨a, b, c, d, hne, hp1, hp2, hp3, hp4, hp5⟩ := hLo_p 4
      refine ⟨face_coplanar_of_plane _ 6 a b c d hne fun m => ?_, ?_⟩
      · fin_cases m <;> assumption
      · rcases hLo_nc 4 with h | h | h
        · exact face_noncollinear_of_cross _ 6 2 3 4 h
        · exact face_noncollinear_of_cross _ 6 1 4 0 h
        · exact face_noncollinear_of_cross _ 6 2 3 0 h
    · -- f = 7: F_S = [r4 4, r4 3, r4 2, r4 1, r4 0]
      obtain ⟨a, b, c, d, hne, hp⟩ := hFS_p
      obtain ⟨i, j, k, hnc⟩ := hFS_nc
      let rev : Fin 5 → Fin 5 := ![4, 3, 2, 1, 0]
      have hfs : ∀ m : Fin 5, ringConf r1 r2 r3 r4 (faces 7 (rev m)) = r4 m := by
        intro m; fin_cases m <;> rfl
      refine ⟨face_coplanar_of_plane _ 7 a b c d hne fun m => ?_,
        face_noncollinear_of_cross _ 7 (rev i) (rev j) (rev k) ?_⟩
      · fin_cases m <;> exact hp _
      · rw [hfs i, hfs j, hfs k]; exact hnc
    · -- f = 8: Upper 1 = [r1 2, r1 1, r2 1, r3 1, r2 2]
      obtain ⟨a, b, c, d, hne, hp1, hp2, hp3, hp4, hp5⟩ := hUp_p 1
      refine ⟨face_coplanar_of_plane _ 8 a b c d hne fun m => ?_, ?_⟩
      · fin_cases m <;> assumption
      · rcases hUp_nc 1 with h | h
        · exact face_noncollinear_of_cross _ 8 1 0 2 h
        · exact face_noncollinear_of_cross _ 8 2 4 3 h
    · -- f = 9: Upper 2 = [r1 2, r2 2, r3 2, r2 3, r1 3]
      obtain ⟨a, b, c, d, hne, hp1, hp2, hp3, hp4, hp5⟩ := hUp_p 2
      refine ⟨face_coplanar_of_plane _ 9 a b c d hne fun m => ?_, ?_⟩
      · fin_cases m <;> assumption
      · rcases hUp_nc 2 with h | h
        · exact face_noncollinear_of_cross _ 9 0 4 1 h
        · exact face_noncollinear_of_cross _ 9 1 3 2 h
    · -- f = 10: Lower 2 = [r3 1, r2 2, r3 2, r4 2, r4 1]
      obtain ⟨a, b, c, d, hne, hp1, hp2, hp3, hp4, hp5⟩ := hLo_p 2
      refine ⟨face_coplanar_of_plane _ 10 a b c d hne fun m => ?_, ?_⟩
      · fin_cases m <;> assumption
      · rcases hLo_nc 2 with h | h | h
        · exact face_noncollinear_of_cross _ 10 4 3 2 h
        · exact face_noncollinear_of_cross _ 10 0 2 1 h
        · exact face_noncollinear_of_cross _ 10 4 3 1 h
    · -- f = 11: Lower 3 = [r2 3, r3 3, r4 3, r4 2, r3 2]
      obtain ⟨a, b, c, d, hne, hp1, hp2, hp3, hp4, hp5⟩ := hLo_p 3
      refine ⟨face_coplanar_of_plane _ 11 a b c d hne fun m => ?_, ?_⟩
      · fin_cases m <;> assumption
      · rcases hLo_nc 3 with h | h | h
        · exact face_noncollinear_of_cross _ 11 3 2 1 h
        · exact face_noncollinear_of_cross _ 11 4 1 0 h
        · exact face_noncollinear_of_cross _ 11 3 2 0 h

/-! ### Three concrete valid families: fourRing, flatBot, invPrism -/

def r4Idx : Fin 5 → Fin 20 := ![18, 19, 7, 11, 3]

lemma ringConf_r4Idx (r1 r2 r3 r4 : Fin 5 → Fin 3 → ℝ) (k : Fin 5) :
    ringConf r1 r2 r3 r4 (r4Idx k) = r4 k := by
  fin_cases k <;> rfl

def s2d (g : ℝ) : Fin 5 → Fin 2 → ℝ :=
  ![![g - 1, -1], ![1 - g, -1], ![-1, 2 - g], ![0, 2 * g - 2], ![1, 2 - g]]

noncomputable def m2d (g : ℝ) (k : Fin 5) : Fin 2 → ℝ :=
  ![(s2d g (k + 4) 0 + s2d g k 0) / 2, (s2d g (k + 4) 1 + s2d g k 1) / 2]

lemma s2d_edge_ne {g : ℝ} (hg : g ^ 2 = g + 1) (k : Fin 5) :
    s2d g k ≠ s2d g (k + 1) := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases k <;> simp [s2d] at h0 h1 <;> nlinarith [hg]

lemma m2d_edge_ne {g : ℝ} (hg : g ^ 2 = g + 1) (k : Fin 5) :
    m2d g k ≠ m2d g (k + 1) := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases k <;> simp [m2d, s2d] at h0 h1 <;> nlinarith [hg]

lemma s2d_ne_zero {g : ℝ} (hg : g ^ 2 = g + 1) (k : Fin 5) :
    s2d g k 0 ≠ 0 ∨ s2d g k 1 ≠ 0 := by
  fin_cases k <;> simp [s2d]
  intro h; nlinarith [hg]

lemma m2d_ne_zero {g : ℝ} (hg : g ^ 2 = g + 1) (k : Fin 5) :
    m2d g k 0 ≠ 0 ∨ m2d g k 1 ≠ 0 := by
  fin_cases k <;> simp [m2d, s2d]
  · left; intro h; nlinarith [hg]
  · left; intro h; nlinarith [hg]

lemma s2d_det_ne {g : ℝ} (hg : g ^ 2 = g + 1) (k : Fin 5) :
    s2d g (k + 4) 0 * s2d g k 1 - s2d g (k + 4) 1 * s2d g k 0 ≠ 0 := by
  have hval : s2d g (k + 4) 0 * s2d g k 1 - s2d g (k + 4) 1 * s2d g k 0 = 2 - 2 * g := by
    fin_cases k <;> simp [s2d] <;> nlinarith [hg]
  rw [hval]
  intro h; nlinarith [hg]

lemma m2d_det_ne {g : ℝ} (hg : g ^ 2 = g + 1) (k : Fin 5) :
    m2d g k 0 * m2d g (k + 1) 1 - m2d g k 1 * m2d g (k + 1) 0 ≠ 0 := by
  have hval : m2d g k 0 * m2d g (k + 1) 1 - m2d g k 1 * m2d g (k + 1) 0 = -g / 2 := by
    fin_cases k <;> simp [m2d, s2d] <;> nlinarith [hg]
  rw [hval]
  intro h; nlinarith [hg]

lemma m2d_avg_eq {g : ℝ} (hg : g ^ 2 = g + 1) (k : Fin 5) (j : Fin 2) :
    2 * (m2d g k j + m2d g (k + 1) j) = (g + 1) * s2d g k j := by
  fin_cases k <;> fin_cases j <;> simp [m2d, s2d] <;> nlinarith [hg]

lemma cross2_s2d_012 {g : ℝ} (hg : g ^ 2 = g + 1) :
    cross2 (s2d g 0) (s2d g 1) (s2d g 2) ≠ 0 := by
  have hval : cross2 (s2d g 0) (s2d g 1) (s2d g 2) = 8 - 6 * g := by
    simp [cross2, s2d]; nlinarith [hg]
  rw [hval]
  intro h; nlinarith [hg]

lemma cross2_m2d_012 {g : ℝ} (hg : g ^ 2 = g + 1) :
    cross2 (m2d g 0) (m2d g 1) (m2d g 2) ≠ 0 := by
  have hval : cross2 (m2d g 0) (m2d g 1) (m2d g 2) = 1 / 2 - g := by
    simp [cross2, m2d, s2d]; nlinarith [hg]
  rw [hval]
  intro h; nlinarith [hg]

lemma cross2_m_m_s {g : ℝ} (hg : g ^ 2 = g + 1) (k : Fin 5) :
    cross2 (m2d g k) (m2d g (k + 1)) (s2d g k) ≠ 0 := by
  have hval : cross2 (m2d g k) (m2d g (k + 1)) (s2d g k) = 3 / 2 * g - 2 := by
    fin_cases k <;> simp [cross2, m2d, s2d] <;> nlinarith [hg]
  rw [hval]
  intro h; nlinarith [hg]

lemma vec2_ne_of_scale {u v : Fin 2 → ℝ} {a : ℝ} (ha : a ≠ 0) (h : u ≠ v) :
    (![a * u 0, a * u 1] : Fin 2 → ℝ) ≠ ![a * v 0, a * v 1] := by
  intro heq
  apply h
  ext j
  fin_cases j
  · have h0 := congrFun heq 0; simp at h0; simpa using h0.resolve_right ha
  · have h1 := congrFun heq 1; simp at h1; simpa using h1.resolve_right ha

lemma vec2_eta (u : Fin 2 → ℝ) : (![u 0, u 1] : Fin 2 → ℝ) = u := by
  ext j; fin_cases j <;> rfl

lemma vec3_ne_of_xy {x1 y1 z1 x2 y2 z2 : ℝ}
    (h : (![x1, y1] : Fin 2 → ℝ) ≠ ![x2, y2]) :
    (![x1, y1, z1] : Fin 3 → ℝ) ≠ ![x2, y2, z2] := by
  intro heq
  apply h
  ext j
  fin_cases j
  · simpa using congrFun heq 0
  · simpa using congrFun heq 1

lemma vec3_ne_of_z {x1 y1 z1 x2 y2 z2 : ℝ} (h : z1 ≠ z2) :
    (![x1, y1, z1] : Fin 3 → ℝ) ≠ ![x2, y2, z2] := by
  intro heq
  exact h (by simpa using congrFun heq 2)

noncomputable def fourRing (g a4 a3 a2 a1 z4 z3 z2 z1 : ℝ) : Configuration :=
  ringConf
    (fun k => ![a1 * m2d g k 0, a1 * m2d g k 1, z1])
    (fun k => ![a2 * m2d g k 0, a2 * m2d g k 1, z2])
    (fun k => ![a3 * s2d g k 0, a3 * s2d g k 1, z3])
    (fun k => ![a4 * s2d g k 0, a4 * s2d g k 1, z4])

lemma fourRing_mem {g a4 a3 a2 a1 z4 z3 z2 z1 : ℝ}
    (hg : g ^ 2 = g + 1)
    (ha1 : a1 ≠ 0) (ha4 : a4 ≠ 0)
    (h23 : a2 ≠ 0 ∨ a3 ≠ 0)
    (h12 : a1 ≠ a2 ∨ z1 ≠ z2)
    (h34 : a4 ≠ a3 ∨ z4 ≠ z3)
    (hz14 : z1 ≠ z4)
    (hlow : (a4 - a3) * (z2 - z3) = (a2 - a3) * (z4 - z3))
    (hup : (g + 1) * (a1 - a2) * (z3 - z2) = (4 * a3 - (g + 1) * a2) * (z1 - z2)) :
    fourRing g a4 a3 a2 a1 z4 z3 z2 z1 ∈ valid := by
  have hgp1 : g + 1 ≠ 0 := by intro h; nlinarith [hg]
  apply ringConf_mem
  · intro k; exact vec3_ne_of_xy (vec2_ne_of_scale ha1 (m2d_edge_ne hg k))
  · intro k; exact vec3_ne_of_xy (vec2_ne_of_scale ha4 (s2d_edge_ne hg k))
  · intro k
    rcases h12 with hne | hne
    · intro heq
      have h0 : (a1 - a2) * m2d g k 0 = 0 := by
        have := congrFun heq 0; rw [vec3_0, vec3_0] at this; linarith
      have h1 : (a1 - a2) * m2d g k 1 = 0 := by
        have := congrFun heq 1; rw [vec3_1, vec3_1] at this; linarith
      have hsub : a1 - a2 ≠ 0 := sub_ne_zero.mpr hne
      rcases m2d_ne_zero hg k with hm | hm
      · exact hm ((mul_eq_zero.mp h0).resolve_left hsub)
      · exact hm ((mul_eq_zero.mp h1).resolve_left hsub)
    · exact vec3_ne_of_z hne
  · intro k
    rcases h34 with hne | hne
    · intro heq
      have h0 : (a4 - a3) * s2d g k 0 = 0 := by
        have := congrFun heq 0; rw [vec3_0, vec3_0] at this; linarith
      have h1 : (a4 - a3) * s2d g k 1 = 0 := by
        have := congrFun heq 1; rw [vec3_1, vec3_1] at this; linarith
      have hsub : a4 - a3 ≠ 0 := sub_ne_zero.mpr hne
      rcases s2d_ne_zero hg k with hs | hs
      · exact hs ((mul_eq_zero.mp h0).resolve_left hsub)
      · exact hs ((mul_eq_zero.mp h1).resolve_left hsub)
    · exact vec3_ne_of_z hne.symm
  · intro k heq
    have h0 := congrFun heq 0; have h1 := congrFun heq 1
    rw [vec3_0, vec3_0] at h0; rw [vec3_1, vec3_1] at h1
    have hdet := s2d_det_ne hg k
    have hdet2 : m2d g k 0 * s2d g k 1 - m2d g k 1 * s2d g k 0 ≠ 0 := by
      intro hz; apply hdet
      have : m2d g k 0 * s2d g k 1 - m2d g k 1 * s2d g k 0 =
          (s2d g (k + 4) 0 * s2d g k 1 - s2d g (k + 4) 1 * s2d g k 0) / 2 := by
        simp [m2d]; ring
      linarith
    have ha2z : a2 * (m2d g k 0 * s2d g k 1 - m2d g k 1 * s2d g k 0) = 0 := by
      linear_combination s2d g k 1 * h0 - s2d g k 0 * h1
    have ha3z : a3 * (m2d g k 0 * s2d g k 1 - m2d g k 1 * s2d g k 0) = 0 := by
      linear_combination m2d g k 1 * h0 - m2d g k 0 * h1
    rcases h23 with ha2 | ha3
    · exact ha2 ((mul_eq_zero.mp ha2z).resolve_right hdet2)
    · exact ha3 ((mul_eq_zero.mp ha3z).resolve_right hdet2)
  · intro k heq
    have h0 := congrFun heq 0; have h1 := congrFun heq 1
    rw [vec3_0, vec3_0] at h0; rw [vec3_1, vec3_1] at h1
    have hdet := s2d_det_ne hg k
    have hdet2 : m2d g k 0 * s2d g (k + 4) 1 - m2d g k 1 * s2d g (k + 4) 0 ≠ 0 := by
      intro hz; apply hdet
      have : m2d g k 0 * s2d g (k + 4) 1 - m2d g k 1 * s2d g (k + 4) 0 =
          -(s2d g (k + 4) 0 * s2d g k 1 - s2d g (k + 4) 1 * s2d g k 0) / 2 := by
        simp [m2d]; ring
      linarith
    have ha2z : a2 * (m2d g k 0 * s2d g (k + 4) 1 - m2d g k 1 * s2d g (k + 4) 0) = 0 := by
      linear_combination s2d g (k + 4) 1 * h0 - s2d g (k + 4) 0 * h1
    have ha3z : a3 * (m2d g k 0 * s2d g (k + 4) 1 - m2d g k 1 * s2d g (k + 4) 0) = 0 := by
      linear_combination m2d g k 1 * h0 - m2d g k 0 * h1
    rcases h23 with ha2 | ha3
    · exact ha2 ((mul_eq_zero.mp ha2z).resolve_right hdet2)
    · exact ha3 ((mul_eq_zero.mp ha3z).resolve_right hdet2)
  · exact ⟨0, 0, 1, z1, Or.inr (Or.inr one_ne_zero), fun k => by simp [OnPlane]⟩
  · refine ⟨0, 1, 2, nonCollinear3_of_xy ?_⟩
    have hcr := cross2_m2d_012 hg
    have : cross2 ![a1 * m2d g 0 0, a1 * m2d g 0 1] ![a1 * m2d g 1 0, a1 * m2d g 1 1]
        ![a1 * m2d g 2 0, a1 * m2d g 2 1] = a1 ^ 2 * cross2 (m2d g 0) (m2d g 1) (m2d g 2) := by
      simp [cross2]; ring
    simpa [this] using mul_ne_zero (pow_ne_zero 2 ha1) hcr
  · exact ⟨0, 0, 1, z4, Or.inr (Or.inr one_ne_zero), fun k => by simp [OnPlane]⟩
  · refine ⟨0, 1, 2, nonCollinear3_of_xy ?_⟩
    have hcr := cross2_s2d_012 hg
    have : cross2 ![a4 * s2d g 0 0, a4 * s2d g 0 1] ![a4 * s2d g 1 0, a4 * s2d g 1 1]
        ![a4 * s2d g 2 0, a4 * s2d g 2 1] = a4 ^ 2 * cross2 (s2d g 0) (s2d g 1) (s2d g 2) := by
      simp [cross2]; ring
    simpa [this] using mul_ne_zero (pow_ne_zero 2 ha4) hcr
  · intro k
    set nx : ℝ := m2d g (k + 1) 1 - m2d g k 1
    set ny : ℝ := -(m2d g (k + 1) 0 - m2d g k 0)
    set dk : ℝ := m2d g k 0 * m2d g (k + 1) 1 - m2d g k 1 * m2d g (k + 1) 0
    have hdk : dk ≠ 0 := m2d_det_ne hg k
    have hnxy : nx ≠ 0 ∨ ny ≠ 0 := by
      by_contra h; push Not at h
      simp only [nx, ny] at h
      exact m2d_edge_ne hg k (by ext j; fin_cases j <;> simp <;> linarith [h.1, h.2])
    have havg0 := m2d_avg_eq hg k 0
    have havg1 := m2d_avg_eq hg k 1
    have hsk : (g + 1) * (nx * s2d g k 0 + ny * s2d g k 1) = 4 * dk := by
      dsimp only [nx, ny, dk]
      linear_combination (m2d g (k + 1) 1 - m2d g k 1) * (-havg0) +
        (-(m2d g (k + 1) 0 - m2d g k 0)) * (-havg1)
    refine ⟨(g + 1) * (z1 - z2) * nx, (g + 1) * (z1 - z2) * ny,
      -(g + 1) * (a1 - a2) * dk, (g + 1) * dk * (a2 * z1 - a1 * z2), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases h12 with hne | hne
      · right; right
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hgp1) (sub_ne_zero.mpr hne)) hdk
      · have hz := sub_ne_zero.mpr hne
        rcases hnxy with hnx | hny
        · left; exact mul_ne_zero (mul_ne_zero hgp1 hz) hnx
        · right; left; exact mul_ne_zero (mul_ne_zero hgp1 hz) hny
    · rw [onPlane_vec3]; dsimp only [nx, ny, dk]; ring
    · rw [onPlane_vec3]; dsimp only [nx, ny, dk]; ring
    · rw [onPlane_vec3]; dsimp only [nx, ny, dk]; ring
    · rw [onPlane_vec3]; dsimp only [nx, ny, dk]; ring
    · rw [onPlane_vec3]
      linear_combination a3 * (z1 - z2) * hsk - dk * hup
  · intro k
    left
    set nx : ℝ := -(m2d g (k + 1) 1 - m2d g k 1)
    set ny : ℝ := m2d g (k + 1) 0 - m2d g k 0
    set dk : ℝ := m2d g k 0 * m2d g (k + 1) 1 - m2d g k 1 * m2d g (k + 1) 0
    have hdk : dk ≠ 0 := m2d_det_ne hg k
    have hnxy : nx ≠ 0 ∨ ny ≠ 0 := by
      by_contra h; push Not at h
      simp only [nx, ny] at h
      exact m2d_edge_ne hg k (by ext j; fin_cases j <;> simp <;> linarith [h.1, h.2])
    rcases h12 with hne | hne
    · apply nonCollinear3_of_cross3_ne 2
      have hval : cross3 (fun t => (![a1 * m2d g (k + 1) 0, a1 * m2d g (k + 1) 1, z1] : Fin 3 → ℝ) t -
            ![a1 * m2d g k 0, a1 * m2d g k 1, z1] t)
          (fun t => (![a2 * m2d g k 0, a2 * m2d g k 1, z2] : Fin 3 → ℝ) t -
            ![a1 * m2d g k 0, a1 * m2d g k 1, z1] t) 2 = a1 * (a1 - a2) * dk := by
        rw [cross3_2]; simp only [vec3_0, vec3_1, dk]; ring
      rw [hval]
      exact mul_ne_zero (mul_ne_zero ha1 (sub_ne_zero.mpr hne)) hdk
    · have hz := sub_ne_zero.mpr hne.symm
      rcases hnxy with hnx | hny
      · apply nonCollinear3_of_cross3_ne 0
        have hval : cross3 (fun t => (![a1 * m2d g (k + 1) 0, a1 * m2d g (k + 1) 1, z1] : Fin 3 → ℝ) t -
              ![a1 * m2d g k 0, a1 * m2d g k 1, z1] t)
            (fun t => (![a2 * m2d g k 0, a2 * m2d g k 1, z2] : Fin 3 → ℝ) t -
              ![a1 * m2d g k 0, a1 * m2d g k 1, z1] t) 0 = -a1 * nx * (z2 - z1) := by
          rw [cross3_0]; simp only [vec3_1, vec3_2, nx]; ring
        rw [hval]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha1) hnx) hz
      · apply nonCollinear3_of_cross3_ne 1
        have hval : cross3 (fun t => (![a1 * m2d g (k + 1) 0, a1 * m2d g (k + 1) 1, z1] : Fin 3 → ℝ) t -
              ![a1 * m2d g k 0, a1 * m2d g k 1, z1] t)
            (fun t => (![a2 * m2d g k 0, a2 * m2d g k 1, z2] : Fin 3 → ℝ) t -
              ![a1 * m2d g k 0, a1 * m2d g k 1, z1] t) 1 = -a1 * ny * (z2 - z1) := by
          rw [cross3_1]; simp only [vec3_0, vec3_2, ny]; ring
        rw [hval]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha1) hny) hz
  · intro k
    set nx : ℝ := s2d g k 1 - s2d g (k + 4) 1
    set ny : ℝ := -(s2d g k 0 - s2d g (k + 4) 0)
    set dk : ℝ := s2d g (k + 4) 0 * s2d g k 1 - s2d g (k + 4) 1 * s2d g k 0
    have hdk : dk ≠ 0 := s2d_det_ne hg k
    have hnxy : nx ≠ 0 ∨ ny ≠ 0 := by
      by_contra h; push Not at h
      simp only [nx, ny] at h
      have he := s2d_edge_ne hg (k + 4)
      have hk4 : k + 4 + 1 = k := by fin_cases k <;> decide
      rw [hk4] at he
      exact he (by ext j; fin_cases j <;> simp <;> linarith [h.1, h.2])
    refine ⟨(z4 - z3) * nx, (z4 - z3) * ny, -(a4 - a3) * dk, dk * (a3 * z4 - a4 * z3),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases h34 with hne | hne
      · right; right; exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hne)) hdk
      · have hz := sub_ne_zero.mpr hne
        rcases hnxy with hnx | hny
        · left; exact mul_ne_zero hz hnx
        · right; left; exact mul_ne_zero hz hny
    · rw [onPlane_vec3]; dsimp only [nx, ny, dk]; ring
    · rw [onPlane_vec3]; dsimp only [nx, ny, dk]; ring
    · rw [onPlane_vec3]; dsimp only [nx, ny, dk]; ring
    · rw [onPlane_vec3]; dsimp only [nx, ny, dk]; ring
    · rw [onPlane_vec3]; simp only [m2d, Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [nx, ny, dk]
      linear_combination -dk * hlow
  · intro k
    left
    set nx : ℝ := -(s2d g k 1 - s2d g (k + 4) 1)
    set ny : ℝ := s2d g k 0 - s2d g (k + 4) 0
    set dk : ℝ := s2d g (k + 4) 0 * s2d g k 1 - s2d g (k + 4) 1 * s2d g k 0
    have hdk : dk ≠ 0 := s2d_det_ne hg k
    have hnxy : nx ≠ 0 ∨ ny ≠ 0 := by
      by_contra h; push Not at h
      simp only [nx, ny] at h
      have he := s2d_edge_ne hg (k + 4)
      have hk4 : k + 4 + 1 = k := by fin_cases k <;> decide
      rw [hk4] at he
      exact he (by ext j; fin_cases j <;> simp <;> linarith [h.1, h.2])
    rcases h34 with hne | hne
    · apply nonCollinear3_of_cross3_ne 2
      have hval : cross3 (fun t => (![a4 * s2d g k 0, a4 * s2d g k 1, z4] : Fin 3 → ℝ) t -
            ![a4 * s2d g (k + 4) 0, a4 * s2d g (k + 4) 1, z4] t)
          (fun t => (![a3 * s2d g k 0, a3 * s2d g k 1, z3] : Fin 3 → ℝ) t -
            ![a4 * s2d g (k + 4) 0, a4 * s2d g (k + 4) 1, z4] t) 2 = a4 * (a4 - a3) * dk := by
        rw [cross3_2]; simp only [vec3_0, vec3_1, dk]; ring
      rw [hval]
      exact mul_ne_zero (mul_ne_zero ha4 (sub_ne_zero.mpr hne)) hdk
    · have hz := sub_ne_zero.mpr hne.symm
      rcases hnxy with hnx | hny
      · apply nonCollinear3_of_cross3_ne 0
        have hval : cross3 (fun t => (![a4 * s2d g k 0, a4 * s2d g k 1, z4] : Fin 3 → ℝ) t -
              ![a4 * s2d g (k + 4) 0, a4 * s2d g (k + 4) 1, z4] t)
            (fun t => (![a3 * s2d g k 0, a3 * s2d g k 1, z3] : Fin 3 → ℝ) t -
              ![a4 * s2d g (k + 4) 0, a4 * s2d g (k + 4) 1, z4] t) 0 = -a4 * nx * (z3 - z4) := by
          rw [cross3_0]; simp only [vec3_1, vec3_2, nx]; ring
        rw [hval]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha4) hnx) hz
      · apply nonCollinear3_of_cross3_ne 1
        have hval : cross3 (fun t => (![a4 * s2d g k 0, a4 * s2d g k 1, z4] : Fin 3 → ℝ) t -
              ![a4 * s2d g (k + 4) 0, a4 * s2d g (k + 4) 1, z4] t)
            (fun t => (![a3 * s2d g k 0, a3 * s2d g k 1, z3] : Fin 3 → ℝ) t -
              ![a4 * s2d g (k + 4) 0, a4 * s2d g (k + 4) 1, z4] t) 1 = -a4 * ny * (z3 - z4) := by
          rw [cross3_1]; simp only [vec3_0, vec3_2, ny]; ring
        rw [hval]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha4) hny) hz
  · refine global3d_of_horiz _ 0 8 4 18 z1 z4 rfl rfl rfl rfl hz14 ?_
    have hcr := cross2_m2d_012 hg
    have : cross2 ![a1 * m2d g 0 0, a1 * m2d g 0 1] ![a1 * m2d g 1 0, a1 * m2d g 1 1]
        ![a1 * m2d g 2 0, a1 * m2d g 2 1] = a1 ^ 2 * cross2 (m2d g 0) (m2d g 1) (m2d g 2) := by
      simp [cross2]; ring
    simpa [ringConf, this] using mul_ne_zero (pow_ne_zero 2 ha1) hcr

noncomputable def flatBot (g : ℝ) (r : Fin 5 → Fin 2 → ℝ) : Configuration :=
  ringConf
    (fun k => ![r k 0, r k 1, g - 2])
    (fun k => ![g * m2d g k 0, g * m2d g k 1, g - 2])
    (fun k => ![g * s2d g k 0, g * s2d g k 1, g - 2])
    (fun k => ![s2d g k 0, s2d g k 1, -g])

lemma flatBot_mem {g : ℝ} (hg : g ^ 2 = g + 1) {r : Fin 5 → Fin 2 → ℝ}
    (hre : ∀ k : Fin 5, r k ≠ r (k + 1))
    (hrm : ∀ k : Fin 5, r k ≠ ![g * m2d g k 0, g * m2d g k 1])
    (hrnc : ∃ i j k : Fin 5, cross2 (r i) (r j) (r k) ≠ 0) :
    flatBot g r ∈ valid := by
  have hg0 : g ≠ 0 := by intro h; nlinarith [hg]
  have hz34 : -g ≠ g - 2 := by intro h; nlinarith [hg]
  apply ringConf_mem
  · intro k; exact vec3_ne_of_xy (by rw [vec2_eta, vec2_eta]; exact hre k)
  · intro k; exact vec3_ne_of_xy (by rw [vec2_eta, vec2_eta]; exact s2d_edge_ne hg k)
  · intro k; exact vec3_ne_of_xy (by rw [vec2_eta]; exact hrm k)
  · intro k; exact vec3_ne_of_z hz34.symm
  · intro k heq
    have h0 := congrFun heq 0; have h1 := congrFun heq 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hdet := s2d_det_ne hg k
    have hdet2 : m2d g k 0 * s2d g k 1 - m2d g k 1 * s2d g k 0 ≠ 0 := by
      intro hz; apply hdet
      have : m2d g k 0 * s2d g k 1 - m2d g k 1 * s2d g k 0 =
          (s2d g (k + 4) 0 * s2d g k 1 - s2d g (k + 4) 1 * s2d g k 0) / 2 := by
        simp [m2d]; ring
      linarith
    have hgz : g * (m2d g k 0 * s2d g k 1 - m2d g k 1 * s2d g k 0) = 0 := by
      linear_combination s2d g k 1 * h0 - s2d g k 0 * h1
    exact hg0 ((mul_eq_zero.mp hgz).resolve_right hdet2)
  · intro k heq
    have h0 := congrFun heq 0; have h1 := congrFun heq 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hdet := s2d_det_ne hg k
    have hdet2 : m2d g k 0 * s2d g (k + 4) 1 - m2d g k 1 * s2d g (k + 4) 0 ≠ 0 := by
      intro hz; apply hdet
      have : m2d g k 0 * s2d g (k + 4) 1 - m2d g k 1 * s2d g (k + 4) 0 =
          -(s2d g (k + 4) 0 * s2d g k 1 - s2d g (k + 4) 1 * s2d g k 0) / 2 := by
        simp [m2d]; ring
      linarith
    have hgz : g * (m2d g k 0 * s2d g (k + 4) 1 - m2d g k 1 * s2d g (k + 4) 0) = 0 := by
      linear_combination s2d g (k + 4) 1 * h0 - s2d g (k + 4) 0 * h1
    exact hg0 ((mul_eq_zero.mp hgz).resolve_right hdet2)
  · exact ⟨0, 0, 1, g - 2, Or.inr (Or.inr one_ne_zero), fun k => by simp [OnPlane]⟩
  · obtain ⟨i, j, k, hnc⟩ := hrnc
    exact ⟨i, j, k, nonCollinear3_of_xy (by simpa [cross2] using hnc)⟩
  · exact ⟨0, 0, 1, -g, Or.inr (Or.inr one_ne_zero), fun k => by simp [OnPlane]⟩
  · exact ⟨0, 1, 2, nonCollinear3_of_xy (by simpa [cross2] using cross2_s2d_012 hg)⟩
  · intro k
    exact ⟨0, 0, 1, g - 2, Or.inr (Or.inr one_ne_zero),
      by simp [OnPlane], by simp [OnPlane], by simp [OnPlane], by simp [OnPlane], by simp [OnPlane]⟩
  · intro k
    right
    apply nonCollinear3_of_xy
    have hcr := cross2_m_m_s hg k
    have : cross2 ![g * m2d g k 0, g * m2d g k 1] ![g * m2d g (k + 1) 0, g * m2d g (k + 1) 1]
        ![g * s2d g k 0, g * s2d g k 1] = g ^ 2 * cross2 (m2d g k) (m2d g (k + 1)) (s2d g k) := by
      simp [cross2]; ring
    simpa [this] using mul_ne_zero (pow_ne_zero 2 hg0) hcr
  · intro k
    set nx : ℝ := s2d g k 1 - s2d g (k + 4) 1
    set ny : ℝ := -(s2d g k 0 - s2d g (k + 4) 0)
    set dk : ℝ := s2d g (k + 4) 0 * s2d g k 1 - s2d g (k + 4) 1 * s2d g k 0
    have hnxy : nx ≠ 0 ∨ ny ≠ 0 := by
      by_contra h; push Not at h
      simp only [nx, ny] at h
      have he := s2d_edge_ne hg (k + 4)
      have hk4 : k + 4 + 1 = k := by fin_cases k <;> decide
      rw [hk4] at he
      exact he (by ext j; fin_cases j <;> simp <;> linarith [h.1, h.2])
    refine ⟨(-g - (g - 2)) * nx, (-g - (g - 2)) * ny, -(1 - g) * dk,
      dk * (g * (-g) - 1 * (g - 2)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hz := sub_ne_zero.mpr hz34
      rcases hnxy with hnx | hny
      · left; exact mul_ne_zero hz hnx
      · right; left; exact mul_ne_zero hz hny
    · rw [onPlane_vec3]; dsimp only [nx, ny, dk]; ring
    · rw [onPlane_vec3]; dsimp only [nx, ny, dk]; ring
    · rw [onPlane_vec3]; dsimp only [nx, ny, dk]; ring
    · rw [onPlane_vec3]; dsimp only [nx, ny, dk]; ring
    · rw [onPlane_vec3]; simp only [m2d, Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [nx, ny, dk]; ring
  · intro k
    left
    set nx : ℝ := -(s2d g k 1 - s2d g (k + 4) 1)
    set ny : ℝ := s2d g k 0 - s2d g (k + 4) 0
    have hnxy : nx ≠ 0 ∨ ny ≠ 0 := by
      by_contra h; push Not at h
      simp only [nx, ny] at h
      have he := s2d_edge_ne hg (k + 4)
      have hk4 : k + 4 + 1 = k := by fin_cases k <;> decide
      rw [hk4] at he
      exact he (by ext j; fin_cases j <;> simp <;> linarith [h.1, h.2])
    have hz := sub_ne_zero.mpr hz34.symm
    rcases hnxy with hnx | hny
    · apply nonCollinear3_of_cross3_ne 0
      have hval : cross3 (fun t => (![s2d g k 0, s2d g k 1, -g] : Fin 3 → ℝ) t -
            ![s2d g (k + 4) 0, s2d g (k + 4) 1, -g] t)
          (fun t => (![g * s2d g k 0, g * s2d g k 1, g - 2] : Fin 3 → ℝ) t -
            ![s2d g (k + 4) 0, s2d g (k + 4) 1, -g] t) 0 = -nx * (g - 2 - -g) := by
        rw [cross3_0]; simp only [vec3_1, vec3_2, nx]; ring
      rw [hval]; exact mul_ne_zero (neg_ne_zero.mpr hnx) hz
    · apply nonCollinear3_of_cross3_ne 1
      have hval : cross3 (fun t => (![s2d g k 0, s2d g k 1, -g] : Fin 3 → ℝ) t -
            ![s2d g (k + 4) 0, s2d g (k + 4) 1, -g] t)
          (fun t => (![g * s2d g k 0, g * s2d g k 1, g - 2] : Fin 3 → ℝ) t -
            ![s2d g (k + 4) 0, s2d g (k + 4) 1, -g] t) 1 = -ny * (g - 2 - -g) := by
        rw [cross3_1]; simp only [vec3_0, vec3_2, ny]; ring
      rw [hval]; exact mul_ne_zero (neg_ne_zero.mpr hny) hz
  · refine global3d_of_horiz _ 18 19 7 0 (-g) (g - 2) rfl rfl rfl rfl hz34 ?_
    simpa [ringConf, cross2] using cross2_s2d_012 hg

noncomputable def mid2 (p : Fin 5 → Fin 2 → ℝ) (k : Fin 5) : Fin 2 → ℝ :=
  ![(p k 0 + p (k + 1) 0) / 2, (p k 1 + p (k + 1) 1) / 2]

noncomputable def invPrism (α z1 z2 : ℝ) (p q : Fin 5 → Fin 2 → ℝ) : Configuration :=
  ringConf
    (fun k => ![α * p k 0, α * p k 1, z1])
    (fun k => ![p k 0, p k 1, z2])
    (fun k => ![mid2 p k 0, mid2 p k 1, z2])
    (fun k => ![q k 0, q k 1, z2])

lemma invPrism_mem {α z1 z2 : ℝ} {p q : Fin 5 → Fin 2 → ℝ}
    (hα : α ≠ 0) (hz : z1 ≠ z2)
    (hpe : ∀ k : Fin 5, p k ≠ p (k + 1))
    (hpnc : ∃ i j k : Fin 5, cross2 (p i) (p j) (p k) ≠ 0)
    (hqe : ∀ k : Fin 5, q k ≠ q (k + 1))
    (hqm : ∀ k : Fin 5, q k ≠ mid2 p k)
    (hqnc : ∃ i j k : Fin 5, cross2 (q i) (q j) (q k) ≠ 0)
    (hlo : ∀ k : Fin 5, cross2 (mid2 p (k + 4)) (mid2 p k) (p k) ≠ 0 ∨
      cross2 (q (k + 4)) (q k) (p k) ≠ 0) :
    invPrism α z1 z2 p q ∈ valid := by
  apply ringConf_mem
  · intro k; exact vec3_ne_of_xy (vec2_ne_of_scale hα (hpe k))
  · intro k; exact vec3_ne_of_xy (by rw [vec2_eta, vec2_eta]; exact hqe k)
  · intro k; exact vec3_ne_of_z hz
  · intro k; exact vec3_ne_of_xy (by rw [vec2_eta, vec2_eta]; exact (hqm k).symm)
  · intro k heq
    apply hpe k
    have h0 := congrFun heq 0; have h1 := congrFun heq 1
    simp [mid2] at h0 h1
    ext j; fin_cases j <;> simp <;> linarith
  · intro k heq
    have hk4 : k + 4 + 1 = k := by fin_cases k <;> decide
    apply hpe (k + 4)
    have h0 := congrFun heq 0; have h1 := congrFun heq 1
    simp [mid2, hk4] at h0 h1
    ext j; fin_cases j <;> simp [hk4] <;> linarith
  · exact ⟨0, 0, 1, z1, Or.inr (Or.inr one_ne_zero), fun k => by simp [OnPlane]⟩
  · obtain ⟨i, j, k, hnc⟩ := hpnc
    refine ⟨i, j, k, nonCollinear3_of_xy ?_⟩
    have : cross2 ![α * p i 0, α * p i 1] ![α * p j 0, α * p j 1] ![α * p k 0, α * p k 1] =
        α ^ 2 * cross2 (p i) (p j) (p k) := by
      simp [cross2]; ring
    simpa [this] using mul_ne_zero (pow_ne_zero 2 hα) hnc
  · exact ⟨0, 0, 1, z2, Or.inr (Or.inr one_ne_zero), fun k => by simp [OnPlane]⟩
  · obtain ⟨i, j, k, hnc⟩ := hqnc
    exact ⟨i, j, k, nonCollinear3_of_xy (by simpa [cross2] using hnc)⟩
  · intro k
    set nx : ℝ := p (k + 1) 1 - p k 1
    set ny : ℝ := -(p (k + 1) 0 - p k 0)
    set dk : ℝ := p k 0 * p (k + 1) 1 - p k 1 * p (k + 1) 0
    have hnxy : nx ≠ 0 ∨ ny ≠ 0 := by
      by_contra h; push Not at h
      simp only [nx, ny] at h
      exact hpe k (by ext j; fin_cases j <;> simp <;> linarith [h.1, h.2])
    refine ⟨(z1 - z2) * nx, (z1 - z2) * ny, -(α - 1) * dk, dk * (z1 - α * z2),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hz' := sub_ne_zero.mpr hz
      rcases hnxy with hnx | hny
      · left; exact mul_ne_zero hz' hnx
      · right; left; exact mul_ne_zero hz' hny
    · rw [onPlane_vec3]; dsimp only [nx, ny, dk]; ring
    · rw [onPlane_vec3]; dsimp only [nx, ny, dk]; ring
    · rw [onPlane_vec3]; dsimp only [nx, ny, dk]; ring
    · rw [onPlane_vec3]; dsimp only [nx, ny, dk]; ring
    · rw [onPlane_vec3]; simp only [mid2, Matrix.cons_val_zero, Matrix.cons_val_one]
      dsimp only [nx, ny, dk]; ring
  · intro k
    left
    set nx : ℝ := -(p (k + 1) 1 - p k 1)
    set ny : ℝ := p (k + 1) 0 - p k 0
    have hnxy : nx ≠ 0 ∨ ny ≠ 0 := by
      by_contra h; push Not at h
      simp only [nx, ny] at h
      exact hpe k (by ext j; fin_cases j <;> simp <;> linarith [h.1, h.2])
    have hz' := sub_ne_zero.mpr hz.symm
    rcases hnxy with hnx | hny
    · apply nonCollinear3_of_cross3_ne 0
      have hval : cross3 (fun t => (![α * p (k + 1) 0, α * p (k + 1) 1, z1] : Fin 3 → ℝ) t -
            ![α * p k 0, α * p k 1, z1] t)
          (fun t => (![p k 0, p k 1, z2] : Fin 3 → ℝ) t -
            ![α * p k 0, α * p k 1, z1] t) 0 = -α * nx * (z2 - z1) := by
        rw [cross3_0]; simp only [vec3_1, vec3_2, nx]; ring
      rw [hval]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hα) hnx) hz'
    · apply nonCollinear3_of_cross3_ne 1
      have hval : cross3 (fun t => (![α * p (k + 1) 0, α * p (k + 1) 1, z1] : Fin 3 → ℝ) t -
            ![α * p k 0, α * p k 1, z1] t)
          (fun t => (![p k 0, p k 1, z2] : Fin 3 → ℝ) t -
            ![α * p k 0, α * p k 1, z1] t) 1 = -α * ny * (z2 - z1) := by
        rw [cross3_1]; simp only [vec3_0, vec3_2, ny]; ring
      rw [hval]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hα) hny) hz'
  · intro k
    exact ⟨0, 0, 1, z2, Or.inr (Or.inr one_ne_zero),
      by simp [OnPlane], by simp [OnPlane], by simp [OnPlane], by simp [OnPlane], by simp [OnPlane]⟩
  · intro k
    rcases hlo k with h | h
    · right; left; exact nonCollinear3_of_xy (by simpa [cross2] using h)
    · right; right; exact nonCollinear3_of_xy (by simpa [cross2] using h)
  · obtain ⟨i, j, k, hnc⟩ := hqnc
    refine global3d_of_horiz _ (r4Idx i) (r4Idx j) (r4Idx k) 0 z2 z1
      (by rw [ringConf_r4Idx]; rfl) (by rw [ringConf_r4Idx]; rfl)
      (by rw [ringConf_r4Idx]; rfl) rfl hz.symm ?_
    simp only [ringConf_r4Idx]
    simpa [cross2] using hnc

/-! ### Tight golden ratio bounds, frames, and 2D segment helpers -/

lemma golden_bounds_tight : (161 / 100 : ℝ) < golden ∧ golden < 162 / 100 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  unfold golden
  constructor <;> nlinarith [h5, h0]

lemma conj_golden_sq : (1 - golden) ^ 2 = (1 - golden) + 1 := by
  have gs := golden_sq
  nlinarith [gs]

noncomputable def frameMatInv (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 0, 0],
    ![0, a / (a ^ 2 + b ^ 2), b / (a ^ 2 + b ^ 2)],
    ![0, b / (a ^ 2 + b ^ 2), -a / (a ^ 2 + b ^ 2)]]

lemma det_frameMatInv {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) :
    (frameMatInv a b).det = -1 / (a ^ 2 + b ^ 2) := by
  rw [Matrix.det_fin_three]
  simp [frameMatInv]
  field_simp [h]
  ring

lemma det_frameMatInv_ne {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) :
    (frameMatInv a b).det ≠ 0 := by
  rw [det_frameMatInv h]
  exact div_ne_zero (by norm_num) h

def lerp2 (t : ℝ) (u v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(1 - t) * u 0 + t * v 0, (1 - t) * u 1 + t * v 1]

lemma lerp2_zero (u v : Fin 2 → ℝ) : lerp2 0 u v = u := by
  ext j; fin_cases j <;> simp [lerp2]

lemma lerp2_one (u v : Fin 2 → ℝ) : lerp2 1 u v = v := by
  ext j; fin_cases j <;> simp [lerp2]

lemma lerp2_self (t : ℝ) (u : Fin 2 → ℝ) : lerp2 t u u = u := by
  ext j; fin_cases j <;> simp [lerp2] <;> ring

lemma mid2_lerp2 (t : ℝ) (pA pB : Fin 5 → Fin 2 → ℝ) (k : Fin 5) :
    mid2 (fun m => lerp2 t (pA m) (pB m)) k = lerp2 t (mid2 pA k) (mid2 pB k) := by
  ext j; fin_cases j <;> simp [mid2, lerp2] <;> ring

lemma lerp2_ne_of_sep {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {u v u' v' : Fin 2 → ℝ}
    (a b : ℝ)
    (h0 : 0 < a * (u 0 - v 0) + b * (u 1 - v 1))
    (h1 : 0 < a * (u' 0 - v' 0) + b * (u' 1 - v' 1)) :
    lerp2 t u u' ≠ lerp2 t v v' := by
  intro heq
  have hx := congrFun heq 0
  have hy := congrFun heq 1
  simp [lerp2] at hx hy
  have hlin : a * (((1 - t) * u 0 + t * u' 0) - ((1 - t) * v 0 + t * v' 0)) +
      b * (((1 - t) * u 1 + t * u' 1) - ((1 - t) * v 1 + t * v' 1)) =
      (1 - t) * (a * (u 0 - v 0) + b * (u 1 - v 1)) +
      t * (a * (u' 0 - v' 0) + b * (u' 1 - v' 1)) := by ring
  have hlhs : a * (((1 - t) * u 0 + t * u' 0) - ((1 - t) * v 0 + t * v' 0)) +
      b * (((1 - t) * u 1 + t * u' 1) - ((1 - t) * v 1 + t * v' 1)) = 0 := by
    rw [hx, hy]; ring
  by_cases ht' : t ≤ 1 / 2 <;> nlinarith [ht.1, ht.2]

lemma cross2_lerp2_bern (t : ℝ) (u0 v0 u1 v1 u2 v2 : Fin 2 → ℝ) :
    cross2 (lerp2 t u0 v0) (lerp2 t u1 v1) (lerp2 t u2 v2) =
      (1 - t) ^ 2 * cross2 u0 u1 u2 +
      t * (1 - t) * (4 * cross2 (lerp2 (1 / 2) u0 v0) (lerp2 (1 / 2) u1 v1) (lerp2 (1 / 2) u2 v2) -
        cross2 u0 u1 u2 - cross2 v0 v1 v2) +
      t ^ 2 * cross2 v0 v1 v2 := by
  simp [cross2, lerp2]
  ring

lemma cross2_lerp2_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {u0 v0 u1 v1 u2 v2 : Fin 2 → ℝ}
    (h0 : 0 < cross2 u0 u1 u2)
    (hm : 0 < 4 * cross2 (lerp2 (1 / 2) u0 v0) (lerp2 (1 / 2) u1 v1) (lerp2 (1 / 2) u2 v2) -
      cross2 u0 u1 u2 - cross2 v0 v1 v2)
    (h1 : 0 < cross2 v0 v1 v2) :
    cross2 (lerp2 t u0 v0) (lerp2 t u1 v1) (lerp2 t u2 v2) ≠ 0 := by
  rw [cross2_lerp2_bern]
  have hsq : 1 / 2 ≤ (1 - t) ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (2 * t - 1)]
  have hpos : 0 < (1 - t) ^ 2 * cross2 u0 u1 u2 +
      t * (1 - t) * (4 * cross2 (lerp2 (1 / 2) u0 v0) (lerp2 (1 / 2) u1 v1) (lerp2 (1 / 2) u2 v2) -
        cross2 u0 u1 u2 - cross2 v0 v1 v2) +
      t ^ 2 * cross2 v0 v1 v2 := by
    by_cases ht' : t ≤ 1 / 2
    · have h1t : 1 / 4 ≤ (1 - t) ^ 2 := by nlinarith
      nlinarith [ht.1, ht.2, sq_nonneg t, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    · have ht2 : 1 / 4 ≤ t ^ 2 := by nlinarith
      nlinarith [ht.1, ht.2, sq_nonneg (1 - t), mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  linarith

lemma cross2_lerp2_neg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {u0 v0 u1 v1 u2 v2 : Fin 2 → ℝ}
    (h0 : cross2 u0 u1 u2 < 0)
    (hm : 4 * cross2 (lerp2 (1 / 2) u0 v0) (lerp2 (1 / 2) u1 v1) (lerp2 (1 / 2) u2 v2) -
      cross2 u0 u1 u2 - cross2 v0 v1 v2 < 0)
    (h1 : cross2 v0 v1 v2 < 0) :
    cross2 (lerp2 t u0 v0) (lerp2 t u1 v1) (lerp2 t u2 v2) ≠ 0 := by
  rw [cross2_lerp2_bern]
  have hneg : (1 - t) ^ 2 * cross2 u0 u1 u2 +
      t * (1 - t) * (4 * cross2 (lerp2 (1 / 2) u0 v0) (lerp2 (1 / 2) u1 v1) (lerp2 (1 / 2) u2 v2) -
        cross2 u0 u1 u2 - cross2 v0 v1 v2) +
      t ^ 2 * cross2 v0 v1 v2 < 0 := by
    by_cases ht' : t ≤ 1 / 2
    · have h1t : 1 / 4 ≤ (1 - t) ^ 2 := by nlinarith
      nlinarith [ht.1, ht.2, sq_nonneg t, mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    · have ht2 : 1 / 4 ≤ t ^ 2 := by nlinarith
      nlinarith [ht.1, ht.2, sq_nonneg (1 - t), mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  linarith

lemma cross2_lerp2_right {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {a b u v : Fin 2 → ℝ}
    (h0 : cross2 a b u < 0) (h1 : cross2 a b v < 0) :
    cross2 a b (lerp2 t u v) ≠ 0 := by
  have heq : cross2 a b (lerp2 t u v) = (1 - t) * cross2 a b u + t * cross2 a b v := by
    simp [cross2, lerp2]; ring
  rw [heq]
  intro hz
  by_cases ht' : t ≤ 1 / 2 <;> nlinarith [ht.1, ht.2]

/-! ### Concrete 2D waypoints -/

noncomputable def pDod : Fin 5 → Fin 2 → ℝ :=
  ![![2, 2 * golden - 4], ![0, 4 - 4 * golden], ![-2, 2 * golden - 4],
    ![2 - 2 * golden, 2], ![2 * golden - 2, 2]]

noncomputable def qDod : Fin 5 → Fin 2 → ℝ := s2d golden

def pMid : Fin 5 → Fin 2 → ℝ :=
  ![![4, -4], ![0, 6], ![-4, -4], ![-5, 2], ![5, 2]]

noncomputable def pGsd : Fin 5 → Fin 2 → ℝ :=
  ![![1 - golden, -golden], ![0, 2], ![golden - 1, -golden],
    ![-1, golden - 1], ![1, golden - 1]]

noncomputable def qGsd : Fin 5 → Fin 2 → ℝ :=
  ![![-golden - 1 / 2, golden / 2 + 1 / 2],
    ![golden + 1 / 2, golden / 2 + 1 / 2],
    ![-golden / 2 - 1 / 2, -3 * golden / 2 - 1],
    ![0, 2 * golden + 1],
    ![golden / 2 + 1 / 2, -3 * golden / 2 - 1]]

def qBig : Fin 5 → Fin 2 → ℝ :=
  ![![80, 60], ![80, -60], ![-30, -95], ![-100, 0], ![-30, 95]]

def qMid : Fin 5 → Fin 2 → ℝ :=
  ![![-20, 20], ![20, 40], ![-30, -50], ![0, 80], ![30, -50]]

lemma pDod_mid_cross (k : Fin 5) :
    cross2 (mid2 pDod (k + 4)) (mid2 pDod k) (pDod k) ≠ 0 := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  have gs := golden_sq
  have hval : cross2 (mid2 pDod (k + 4)) (mid2 pDod k) (pDod k) = 6 * golden - 8 := by
    fin_cases k <;> simp [cross2, mid2, pDod] <;> nlinarith [gs]
  rw [hval]
  intro h; linarith

lemma pGsd_mid_cross (k : Fin 5) :
    cross2 (mid2 pGsd (k + 4)) (mid2 pGsd k) (pGsd k) ≠ 0 := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  have gs := golden_sq
  have hval : cross2 (mid2 pGsd (k + 4)) (mid2 pGsd k) (pGsd k) = golden - 1 / 2 := by
    fin_cases k <;> simp [cross2, mid2, pGsd] <;> nlinarith [gs]
  rw [hval]
  intro h; linarith

/-! ### The 12 segments -/

lemma seg_D1 :
    JoinedIn valid
      (fourRing golden 1 golden 2 (2 * golden - 2) (-golden) (golden - 2) (2 - golden) golden)
      (fourRing golden 1 golden golden (2 * golden - 3) (-golden) (golden - 2) (golden - 2) (golden - 2)) := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  have gs := golden_sq
  refine JoinedIn.ofLine
    (f := fun t =>
      let s := 1 - t
      fourRing golden 1 golden (golden + s * (2 - golden)) ((2 * golden - 3) + s)
        (-golden) (golden - 2) ((golden - 2) + s * (4 - 2 * golden)) ((golden - 2) + 2 * s))
    ?_ ?_ ?_ ?_
  · apply Continuous.continuousOn
    apply ringConf_cont <;> (intro k j; fin_cases j <;> simp <;> fun_prop)
  · dsimp only; congr 1 <;> ring
  · dsimp only; congr 1 <;> ring
  · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    set s : ℝ := 1 - t
    have hs0 : 0 ≤ s := by linarith
    have hs1 : s ≤ 1 := by linarith
    apply fourRing_mem gs
    · intro h; nlinarith
    · norm_num
    · right; intro h; nlinarith
    · left; intro h; nlinarith
    · right; intro h; nlinarith
    · intro h; nlinarith
    · ring
    · linear_combination (4 * s * (golden - 3)) * gs

def rot90 (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![-v 1, v 0]

lemma seg_D2a :
    JoinedIn valid
      (flatBot golden (fun k => ![(2 * golden - 3) * m2d golden k 0, (2 * golden - 3) * m2d golden k 1]))
      (flatBot golden (fun k => ![(2 * golden - 3) * rot90 (m2d golden k) 0, (2 * golden - 3) * rot90 (m2d golden k) 1])) := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  have gs := golden_sq
  let a1 : ℝ := 2 * golden - 3
  have ha1 : 0 < a1 := by dsimp [a1]; linarith
  let rA : Fin 5 → Fin 2 → ℝ := fun k => ![a1 * m2d golden k 0, a1 * m2d golden k 1]
  let rB : Fin 5 → Fin 2 → ℝ := fun k => ![a1 * rot90 (m2d golden k) 0, a1 * rot90 (m2d golden k) 1]
  refine JoinedIn.ofLine
    (f := fun t => flatBot golden (fun k => lerp2 t (rA k) (rB k)))
    ?_ ?_ ?_ ?_
  · apply Continuous.continuousOn
    apply ringConf_cont <;> (intro k j; fin_cases j <;> simp [lerp2, rA, rB] <;> fun_prop)
  · simp [flatBot, lerp2_zero, rA, a1]
  · simp [flatBot, lerp2_one, rB, a1]
  · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hsq : 1 / 2 ≤ (1 - t) ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (2 * t - 1)]
    apply flatBot_mem gs
    · intro k heq
      have hx := congrFun heq 0; have hy := congrFun heq 1
      simp [lerp2, rA, rB, rot90] at hx hy
      set dx := m2d golden k 0 - m2d golden (k + 1) 0
      set dy := m2d golden k 1 - m2d golden (k + 1) 1
      have hnorm : a1 ^ 2 * ((1 - t) ^ 2 + t ^ 2) * (dx ^ 2 + dy ^ 2) = 0 := by
        have h1 : a1 * ((1 - t) * dx - t * dy) = 0 := by dsimp [dx, dy]; linarith
        have h2 : a1 * ((1 - t) * dy + t * dx) = 0 := by dsimp [dx, dy]; linarith
        linear_combination (a1 * ((1 - t) * dx - t * dy)) * h1 +
          (a1 * ((1 - t) * dy + t * dx)) * h2
      have hne : dx ≠ 0 ∨ dy ≠ 0 := by
        by_contra h; push Not at h
        dsimp only [dx, dy] at h
        exact m2d_edge_ne gs k (by ext j; fin_cases j <;> simp <;> linarith [h.1, h.2])
      have hdpos : 0 < dx ^ 2 + dy ^ 2 := by
        rcases hne with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg dx, sq_nonneg dy]
      have hprod : 0 < a1 ^ 2 * ((1 - t) ^ 2 + t ^ 2) * (dx ^ 2 + dy ^ 2) :=
        mul_pos (mul_pos (sq_pos_of_pos ha1) (by linarith)) hdpos
      linarith
    · intro k heq
      have hx := congrFun heq 0; have hy := congrFun heq 1
      simp [lerp2, rA, rB, rot90] at hx hy
      have hdot : (golden - (1 - t) * a1) * (m2d golden k 0 ^ 2 + m2d golden k 1 ^ 2) = 0 := by
        linear_combination -(m2d golden k 0) * hx - (m2d golden k 1) * hy
      have hmpos : 0 < m2d golden k 0 ^ 2 + m2d golden k 1 ^ 2 := by
        rcases m2d_ne_zero gs k with h | h <;>
          nlinarith [sq_pos_of_ne_zero h, sq_nonneg (m2d golden k 0), sq_nonneg (m2d golden k 1)]
      have hcoef : 0 < golden - (1 - t) * a1 := by dsimp [a1]; nlinarith
      nlinarith
    · refine ⟨0, 1, 2, ?_⟩
      have hcr := cross2_m2d_012 gs
      have hval : cross2 (lerp2 t (rA 0) (rB 0)) (lerp2 t (rA 1) (rB 1)) (lerp2 t (rA 2) (rB 2)) =
          a1 ^ 2 * ((1 - t) ^ 2 + t ^ 2) * cross2 (m2d golden 0) (m2d golden 1) (m2d golden 2) := by
        simp [cross2, lerp2, rA, rB, rot90]; ring
      rw [hval]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (ne_of_gt ha1)) (by linarith)) hcr

lemma seg_D2b :
    JoinedIn valid
      (flatBot golden (fun k => ![(2 * golden - 3) * rot90 (m2d golden k) 0, (2 * golden - 3) * rot90 (m2d golden k) 1]))
      (flatBot golden (fun k => ![(3 - 2 * golden) * m2d golden k 0, (3 - 2 * golden) * m2d golden k 1])) := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  have gs := golden_sq
  let a1 : ℝ := 2 * golden - 3
  have ha1 : 0 < a1 := by dsimp [a1]; linarith
  let rB : Fin 5 → Fin 2 → ℝ := fun k => ![a1 * rot90 (m2d golden k) 0, a1 * rot90 (m2d golden k) 1]
  let rC : Fin 5 → Fin 2 → ℝ := fun k => ![-a1 * m2d golden k 0, -a1 * m2d golden k 1]
  refine JoinedIn.ofLine
    (f := fun t => flatBot golden (fun k => lerp2 t (rB k) (rC k)))
    ?_ ?_ ?_ ?_
  · apply Continuous.continuousOn
    apply ringConf_cont <;> (intro k j; fin_cases j <;> simp [lerp2, rB, rC] <;> fun_prop)
  · simp [flatBot, lerp2_zero, rB, a1]
  · simp [flatBot, lerp2_one, rC, a1]
  · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hsq : 1 / 2 ≤ (1 - t) ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (2 * t - 1)]
    apply flatBot_mem gs
    · intro k heq
      have hx := congrFun heq 0; have hy := congrFun heq 1
      simp [lerp2, rB, rC, rot90] at hx hy
      set dx := m2d golden k 0 - m2d golden (k + 1) 0
      set dy := m2d golden k 1 - m2d golden (k + 1) 1
      have hnorm : a1 ^ 2 * ((1 - t) ^ 2 + t ^ 2) * (dx ^ 2 + dy ^ 2) = 0 := by
        have h1 : a1 * (-(1 - t) * dy - t * dx) = 0 := by dsimp [dx, dy]; linarith
        have h2 : a1 * ((1 - t) * dx - t * dy) = 0 := by dsimp [dx, dy]; linarith
        linear_combination (a1 * (-(1 - t) * dy - t * dx)) * h1 +
          (a1 * ((1 - t) * dx - t * dy)) * h2
      have hne : dx ≠ 0 ∨ dy ≠ 0 := by
        by_contra h; push Not at h
        dsimp only [dx, dy] at h
        exact m2d_edge_ne gs k (by ext j; fin_cases j <;> simp <;> linarith [h.1, h.2])
      have hdpos : 0 < dx ^ 2 + dy ^ 2 := by
        rcases hne with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg dx, sq_nonneg dy]
      have hprod : 0 < a1 ^ 2 * ((1 - t) ^ 2 + t ^ 2) * (dx ^ 2 + dy ^ 2) :=
        mul_pos (mul_pos (sq_pos_of_pos ha1) (by linarith)) hdpos
      linarith
    · intro k heq
      have hx := congrFun heq 0; have hy := congrFun heq 1
      simp [lerp2, rB, rC, rot90] at hx hy
      have hdot : (golden + t * a1) * (m2d golden k 0 ^ 2 + m2d golden k 1 ^ 2) = 0 := by
        linear_combination -(m2d golden k 0) * hx - (m2d golden k 1) * hy
      have hmpos : 0 < m2d golden k 0 ^ 2 + m2d golden k 1 ^ 2 := by
        rcases m2d_ne_zero gs k with h | h <;>
          nlinarith [sq_pos_of_ne_zero h, sq_nonneg (m2d golden k 0), sq_nonneg (m2d golden k 1)]
      have hcoef : 0 < golden + t * a1 := by dsimp [a1]; nlinarith
      nlinarith
    · refine ⟨0, 1, 2, ?_⟩
      have hcr := cross2_m2d_012 gs
      have hval : cross2 (lerp2 t (rB 0) (rC 0)) (lerp2 t (rB 1) (rC 1)) (lerp2 t (rB 2) (rC 2)) =
          a1 ^ 2 * ((1 - t) ^ 2 + t ^ 2) * cross2 (m2d golden 0) (m2d golden 1) (m2d golden 2) := by
        simp [cross2, lerp2, rB, rC, rot90]; ring
      rw [hval]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (ne_of_gt ha1)) (by linarith)) hcr

lemma seg_D3 :
    JoinedIn valid
      (fourRing golden 1 golden golden (3 - 2 * golden) (-golden) (golden - 2) (golden - 2) (golden - 2))
      (fourRing golden 1 golden (4 * golden - 4) (3 - 2 * golden) (golden - 2) (golden - 2) (golden - 2) (13 * golden - 16)) := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  have gs := golden_sq
  refine JoinedIn.ofLine
    (f := fun t =>
      let a2 := golden + t * (3 * golden - 4)
      let z2 := (golden - 2) + t * (1 - t) * (6 * golden - 8)
      let z1 := z2 + 2 * t * (a2 - (3 - 2 * golden))
      let z4 := (golden - 2) + (1 - t) * (2 - 2 * golden)
      fourRing golden 1 golden a2 (3 - 2 * golden) z4 (golden - 2) z2 z1)
    ?_ ?_ ?_ ?_
  · apply Continuous.continuousOn
    apply ringConf_cont <;> (intro k j; fin_cases j <;> simp <;> fun_prop)
  · dsimp only; congr 1 <;> ring
  · dsimp only; congr 1 <;> ring
  · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    apply fourRing_mem gs
    · intro h; nlinarith
    · norm_num
    · right; intro h; nlinarith
    · left; intro h; nlinarith
    · left; intro h; nlinarith
    · intro h
      have h1 : 0 ≤ t * (1 - t) * (6 * golden - 8) := by
        nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
      have h2 : 0 < golden + t * (3 * golden - 4) - (3 - 2 * golden) := by nlinarith
      nlinarith
    · ring
    · linear_combination (8 * t * (3 * golden * t + 3 * golden - 4 * t - 3)) * gs

lemma pDod_edge_ne (k : Fin 5) : pDod k ≠ pDod (k + 1) := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  intro heq; have h0 := congrFun heq 0; have h1 := congrFun heq 1
  fin_cases k <;> simp [pDod] at h0 h1 <;> nlinarith

lemma pGsd_edge_ne (k : Fin 5) : pGsd k ≠ pGsd (k + 1) := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  intro heq; have h0 := congrFun heq 0; have h1 := congrFun heq 1
  fin_cases k <;> simp [pGsd] at h0 h1 <;> nlinarith

lemma qGsd_edge_ne (k : Fin 5) : qGsd k ≠ qGsd (k + 1) := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  intro heq; have h0 := congrFun heq 0; have h1 := congrFun heq 1
  fin_cases k <;> simp [qGsd] at h0 h1 <;> nlinarith

lemma qBig_edge_ne (k : Fin 5) : qBig k ≠ qBig (k + 1) := by
  intro heq; have h0 := congrFun heq 0; have h1 := congrFun heq 1
  fin_cases k <;> simp [qBig] at h0 h1 <;> norm_num at h0 h1

lemma pDod_cross_012 : cross2 (pDod 0) (pDod 1) (pDod 2) ≠ 0 := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  have hval : cross2 (pDod 0) (pDod 1) (pDod 2) = 32 - 24 * golden := by
    simp [cross2, pDod]; ring
  rw [hval]; intro h; linarith

lemma pGsd_cross_012 : cross2 (pGsd 0) (pGsd 1) (pGsd 2) ≠ 0 := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  have gs := golden_sq
  have hval : cross2 (pGsd 0) (pGsd 1) (pGsd 2) = -4 * golden + 2 := by
    simp [cross2, pGsd]; nlinarith [gs]
  rw [hval]; intro h; linarith

lemma qGsd_cross_012 : cross2 (qGsd 0) (qGsd 1) (qGsd 2) ≠ 0 := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  have gs := golden_sq
  have hval : cross2 (qGsd 0) (qGsd 1) (qGsd 2) = -9 * golden - 11 / 2 := by
    simp [cross2, qGsd]; nlinarith [gs]
  rw [hval]; intro h; linarith

lemma qBig_cross_012 : cross2 (qBig 0) (qBig 1) (qBig 2) ≠ 0 := by
  have hval : cross2 (qBig 0) (qBig 1) (qBig 2) = -13200 := by
    simp [cross2, qBig]; norm_num
  rw [hval]; norm_num

lemma seam_D3_D4 :
    fourRing golden 1 golden (4 * golden - 4) (3 - 2 * golden)
      (golden - 2) (golden - 2) (golden - 2) (13 * golden - 16) =
    invPrism (golden / 4 - 1 / 2) (13 * golden - 16) (golden - 2) pDod qDod := by
  have gs := golden_sq
  unfold fourRing invPrism
  congr 1 <;>
    (ext k j; fin_cases k <;> fin_cases j <;>
      simp [m2d, s2d, mid2, pDod, qDod] <;> nlinarith [gs])

lemma seg_D4 :
    JoinedIn valid
      (invPrism (golden / 4 - 1 / 2) (13 * golden - 16) (golden - 2) pDod qDod)
      (invPrism (-1) 1 0 pDod qDod) := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  have gs := golden_sq
  refine JoinedIn.ofLine
    (f := fun t =>
      invPrism ((1 - t) * (golden / 4 - 1 / 2) + t * (-1))
        ((1 - t) * (13 * golden - 16) + t * 1)
        ((1 - t) * (golden - 2) + t * 0) pDod qDod)
    ?_ ?_ ?_ ?_
  · apply Continuous.continuousOn
    apply ringConf_cont <;> (intro k j; fin_cases j <;> simp <;> fun_prop)
  · congr 1 <;> ring
  · congr 1 <;> ring
  · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    apply invPrism_mem
    · intro h; nlinarith
    · intro h; nlinarith
    · exact pDod_edge_ne
    · exact ⟨0, 1, 2, pDod_cross_012⟩
    · exact s2d_edge_ne gs
    · intro k heq; have h0 := congrFun heq 0; have h1 := congrFun heq 1
      fin_cases k <;> simp [qDod, mid2, pDod, s2d] at h0 h1 <;> nlinarith
    · exact ⟨0, 1, 2, cross2_s2d_012 gs⟩
    · intro k; exact Or.inl (pDod_mid_cross k)

lemma seg_D5 :
    JoinedIn valid
      (invPrism (-1) 1 0 pDod qDod)
      (invPrism (-1) 1 0 pDod qBig) := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  have gs := golden_sq
  refine JoinedIn.ofLine
    (f := fun t => invPrism (-1) 1 0 pDod (fun k => lerp2 t (qDod k) (qBig k)))
    ?_ ?_ ?_ ?_
  · apply Continuous.continuousOn
    apply ringConf_cont <;> (intro k j; fin_cases j <;> simp [lerp2] <;> fun_prop)
  · simp [invPrism, lerp2_zero]
  · simp [invPrism, lerp2_one]
  · rintro _ ⟨t, ht, rfl⟩
    apply invPrism_mem (by norm_num) (by norm_num)
    · exact pDod_edge_ne
    · exact ⟨0, 1, 2, pDod_cross_012⟩
    · intro k
      fin_cases k
      · exact lerp2_ne_of_sep ht 1 1 (by simp [qDod, s2d] <;> linarith) (by simp [qBig] <;> norm_num)
      · exact lerp2_ne_of_sep ht 1 0 (by simp [qDod, s2d] <;> linarith) (by simp [qBig] <;> norm_num)
      · exact lerp2_ne_of_sep ht 1 (-2) (by simp [qDod, s2d] <;> linarith) (by simp [qBig] <;> norm_num)
      · exact lerp2_ne_of_sep ht (-1) 0 (by simp [qDod, s2d] <;> linarith) (by simp [qBig] <;> norm_num)
      · exact lerp2_ne_of_sep ht (-1) 1 (by simp [qDod, s2d] <;> linarith) (by simp [qBig] <;> norm_num)
    · intro k
      rw [← lerp2_self t (mid2 pDod k)]
      fin_cases k
      · exact lerp2_ne_of_sep ht 1 1 (by simp [qDod, s2d, mid2, pDod] <;> linarith) (by simp [qBig, mid2, pDod] <;> linarith)
      · exact lerp2_ne_of_sep ht 1 0 (by simp [qDod, s2d, mid2, pDod] <;> linarith) (by simp [qBig, mid2, pDod] <;> linarith)
      · exact lerp2_ne_of_sep ht 1 (-1) (by simp [qDod, s2d, mid2, pDod] <;> linarith) (by simp [qBig, mid2, pDod] <;> linarith)
      · exact lerp2_ne_of_sep ht (-1) (-1) (by simp [qDod, s2d, mid2, pDod] <;> linarith) (by simp [qBig, mid2, pDod] <;> linarith)
      · exact lerp2_ne_of_sep ht (-1) 0 (by simp [qDod, s2d, mid2, pDod] <;> linarith) (by simp [qBig, mid2, pDod] <;> linarith)
    · refine ⟨0, 1, 2, cross2_lerp2_neg ht ?_ ?_ ?_⟩
      · simp [cross2, qDod, s2d] <;> nlinarith
      · simp [cross2, lerp2, qDod, s2d, qBig] <;> nlinarith
      · simp [cross2, qBig] <;> norm_num
    · intro k; exact Or.inl (pDod_mid_cross k)

lemma pDod_qBig_valid : invPrism (-1) 1 0 pDod qBig ∈ valid := by
  exact (seg_D5).mem.2

lemma seg_FRAME :
    JoinedIn valid
      (applyLin (frameMatInv (-1) (golden - 1)) (invPrism (-1) 1 0 pDod qBig))
      (applyLin (frameMatInv 1 golden) (invPrism (-1) 1 0 pDod qBig)) := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  have h1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, (2 * t - 1) ^ 2 + (golden - 1 + t) ^ 2 ≠ 0 := by
    intro t ht
    have hb : 0 < golden - 1 + t := by linarith [ht.1]
    nlinarith [sq_nonneg (2 * t - 1), sq_pos_of_pos hb]
  have hcont : ∀ i j : Fin 3, Continuous fun t => frameMatInv (2 * t - 1) (golden - 1 + t) i j := by
    intro i j
    have hnz : ∀ t : ℝ, (2 * t - 1) ^ 2 + (golden - 1 + t) ^ 2 ≠ 0 := by
      intro t
      have hquad : 5 * ((2 * t - 1) ^ 2 + (golden - 1 + t) ^ 2) =
          (5 * t + golden - 3) ^ 2 + (2 * golden - 1) ^ 2 := by ring
      nlinarith [sq_nonneg (5 * t + golden - 3), sq_pos_of_pos (show 0 < 2 * golden - 1 by linarith)]
    fin_cases i <;> fin_cases j <;> simp [frameMatInv]
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact Continuous.div (by fun_prop) (by fun_prop) hnz
    · exact Continuous.div (by fun_prop) (by fun_prop) hnz
    · exact continuous_const
    · exact Continuous.div (by fun_prop) (by fun_prop) hnz
    · exact Continuous.div (by fun_prop) (by fun_prop) hnz
  have hjoin := joinedIn_applyLin_path pDod_qBig_valid hcont (fun t ht => det_frameMatInv_ne (h1 t ht))
  have h0 : frameMatInv (2 * (0 : ℝ) - 1) (golden - 1 + 0) = frameMatInv (-1) (golden - 1) := by
    congr 1 <;> ring
  have h1' : frameMatInv (2 * (1 : ℝ) - 1) (golden - 1 + 1) = frameMatInv 1 golden := by
    congr 1 <;> ring
  rw [h0, h1'] at hjoin
  exact hjoin

lemma seg_P1 :
    JoinedIn valid
      (invPrism (-1) 1 0 pDod qBig)
      (invPrism (-1) 1 0 pMid qBig) := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  refine JoinedIn.ofLine
    (f := fun t => invPrism (-1) 1 0 (fun k => lerp2 t (pDod k) (pMid k)) qBig)
    ?_ ?_ ?_ ?_
  · apply Continuous.continuousOn
    apply ringConf_cont <;> (intro k j; fin_cases j <;> simp [mid2, lerp2] <;> fun_prop)
  · simp [invPrism, lerp2_zero]
  · simp [invPrism, lerp2_one]
  · rintro _ ⟨t, ht, rfl⟩
    apply invPrism_mem (by norm_num) (by norm_num)
    · intro k
      fin_cases k
      · exact lerp2_ne_of_sep ht 1 0 (by simp [pDod] <;> linarith) (by simp [pMid] <;> norm_num)
      · exact lerp2_ne_of_sep ht 1 0 (by simp [pDod] <;> linarith) (by simp [pMid] <;> norm_num)
      · exact lerp2_ne_of_sep ht 1 (-1) (by simp [pDod] <;> linarith) (by simp [pMid] <;> norm_num)
      · exact lerp2_ne_of_sep ht (-1) 0 (by simp [pDod] <;> linarith) (by simp [pMid] <;> norm_num)
      · exact lerp2_ne_of_sep ht 1 1 (by simp [pDod] <;> linarith) (by simp [pMid] <;> norm_num)
    · refine ⟨0, 1, 4, cross2_lerp2_neg ht ?_ ?_ ?_⟩
      · simp [cross2, pDod] <;> nlinarith
      · simp [cross2, lerp2, pDod, pMid] <;> nlinarith
      · simp [cross2, pMid] <;> norm_num
    · exact qBig_edge_ne
    · intro k
      rw [mid2_lerp2, ← lerp2_self t (qBig k)]
      fin_cases k
      · exact lerp2_ne_of_sep ht 1 0 (by simp [qBig, mid2, pDod] <;> linarith) (by simp [qBig, mid2, pMid] <;> norm_num)
      · exact lerp2_ne_of_sep ht 1 0 (by simp [qBig, mid2, pDod] <;> linarith) (by simp [qBig, mid2, pMid] <;> norm_num)
      · exact lerp2_ne_of_sep ht 1 (-1) (by simp [qBig, mid2, pDod] <;> linarith) (by simp [qBig, mid2, pMid] <;> norm_num)
      · exact lerp2_ne_of_sep ht (-1) 0 (by simp [qBig, mid2, pDod] <;> linarith) (by simp [qBig, mid2, pMid] <;> norm_num)
      · exact lerp2_ne_of_sep ht 1 1 (by simp [qBig, mid2, pDod] <;> linarith) (by simp [qBig, mid2, pMid] <;> norm_num)
    · exact ⟨0, 1, 2, qBig_cross_012⟩
    · intro k
      right
      fin_cases k <;>
        exact cross2_lerp2_right ht (by simp [cross2, qBig, pDod] <;> linarith) (by simp [cross2, qBig, pMid] <;> norm_num)

lemma seg_P2 :
    JoinedIn valid
      (invPrism (-1) 1 0 pMid qBig)
      (invPrism (-1) 1 0 pGsd qBig) := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  refine JoinedIn.ofLine
    (f := fun t => invPrism (-1) 1 0 (fun k => lerp2 t (pMid k) (pGsd k)) qBig)
    ?_ ?_ ?_ ?_
  · apply Continuous.continuousOn
    apply ringConf_cont <;> (intro k j; fin_cases j <;> simp [mid2, lerp2] <;> fun_prop)
  · simp [invPrism, lerp2_zero]
  · simp [invPrism, lerp2_one]
  · rintro _ ⟨t, ht, rfl⟩
    apply invPrism_mem (by norm_num) (by norm_num)
    · intro k
      fin_cases k
      · exact lerp2_ne_of_sep ht 1 (-1) (by simp [pMid] <;> norm_num) (by simp [pGsd] <;> linarith)
      · exact lerp2_ne_of_sep ht 1 1 (by simp [pMid] <;> norm_num) (by simp [pGsd] <;> linarith)
      · exact lerp2_ne_of_sep ht 1 0 (by simp [pMid] <;> norm_num) (by simp [pGsd] <;> linarith)
      · exact lerp2_ne_of_sep ht (-1) 0 (by simp [pMid] <;> norm_num) (by simp [pGsd] <;> linarith)
      · exact lerp2_ne_of_sep ht 1 0 (by simp [pMid] <;> norm_num) (by simp [pGsd] <;> linarith)
    · refine ⟨0, 1, 3, cross2_lerp2_pos ht ?_ ?_ ?_⟩
      · simp [cross2, pMid] <;> norm_num
      · simp [cross2, lerp2, pMid, pGsd] <;> nlinarith
      · simp [cross2, pGsd] <;> nlinarith
    · exact qBig_edge_ne
    · intro k
      rw [mid2_lerp2, ← lerp2_self t (qBig k)]
      fin_cases k
      · exact lerp2_ne_of_sep ht 1 0 (by simp [qBig, mid2, pMid] <;> norm_num) (by simp [qBig, mid2, pGsd] <;> linarith)
      · exact lerp2_ne_of_sep ht 1 0 (by simp [qBig, mid2, pMid] <;> norm_num) (by simp [qBig, mid2, pGsd] <;> linarith)
      · exact lerp2_ne_of_sep ht 1 (-1) (by simp [qBig, mid2, pMid] <;> norm_num) (by simp [qBig, mid2, pGsd] <;> linarith)
      · exact lerp2_ne_of_sep ht (-1) 0 (by simp [qBig, mid2, pMid] <;> norm_num) (by simp [qBig, mid2, pGsd] <;> linarith)
      · exact lerp2_ne_of_sep ht 1 1 (by simp [qBig, mid2, pMid] <;> norm_num) (by simp [qBig, mid2, pGsd] <;> linarith)
    · exact ⟨0, 1, 2, qBig_cross_012⟩
    · intro k
      right
      fin_cases k <;>
        exact cross2_lerp2_right ht (by simp [cross2, qBig, pMid] <;> norm_num) (by simp [cross2, qBig, pGsd] <;> linarith)

lemma seg_Q1 :
    JoinedIn valid
      (invPrism (-1) 1 0 pGsd qBig)
      (invPrism (-1) 1 0 pGsd qMid) := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  refine JoinedIn.ofLine
    (f := fun t => invPrism (-1) 1 0 pGsd (fun k => lerp2 t (qBig k) (qMid k)))
    ?_ ?_ ?_ ?_
  · apply Continuous.continuousOn
    apply ringConf_cont <;> (intro k j; fin_cases j <;> simp [lerp2] <;> fun_prop)
  · simp [invPrism, lerp2_zero]
  · simp [invPrism, lerp2_one]
  · rintro _ ⟨t, ht, rfl⟩
    apply invPrism_mem (by norm_num) (by norm_num)
    · exact pGsd_edge_ne
    · exact ⟨0, 1, 2, pGsd_cross_012⟩
    · intro k
      fin_cases k
      · exact lerp2_ne_of_sep ht (-1) 1 (by simp [qBig] <;> norm_num) (by simp [qMid] <;> norm_num)
      · exact lerp2_ne_of_sep ht 1 0 (by simp [qBig] <;> norm_num) (by simp [qMid] <;> norm_num)
      · exact lerp2_ne_of_sep ht 1 (-1) (by simp [qBig] <;> norm_num) (by simp [qMid] <;> norm_num)
      · exact lerp2_ne_of_sep ht (-1) 0 (by simp [qBig] <;> norm_num) (by simp [qMid] <;> norm_num)
      · exact lerp2_ne_of_sep ht (-1) (-1) (by simp [qBig] <;> norm_num) (by simp [qMid] <;> norm_num)
    · intro k
      rw [← lerp2_self t (mid2 pGsd k)]
      fin_cases k
      · exact lerp2_ne_of_sep ht 1 2 (by simp [qBig, mid2, pGsd] <;> linarith) (by simp [qMid, mid2, pGsd] <;> linarith)
      · exact lerp2_ne_of_sep ht 1 0 (by simp [qBig, mid2, pGsd] <;> linarith) (by simp [qMid, mid2, pGsd] <;> linarith)
      · exact lerp2_ne_of_sep ht 1 (-1) (by simp [qBig, mid2, pGsd] <;> linarith) (by simp [qMid, mid2, pGsd] <;> linarith)
      · exact lerp2_ne_of_sep ht (-1) 1 (by simp [qBig, mid2, pGsd] <;> linarith) (by simp [qMid, mid2, pGsd] <;> linarith)
      · exact lerp2_ne_of_sep ht 2 1 (by simp [qBig, mid2, pGsd] <;> linarith) (by simp [qMid, mid2, pGsd] <;> linarith)
    · refine ⟨0, 1, 2, cross2_lerp2_neg ht ?_ ?_ ?_⟩
      · simp [cross2, qBig] <;> norm_num
      · simp [cross2, lerp2, qBig, qMid] <;> norm_num
      · simp [cross2, qMid] <;> norm_num
    · intro k; exact Or.inl (pGsd_mid_cross k)

lemma seg_Q2 :
    JoinedIn valid
      (invPrism (-1) 1 0 pGsd qMid)
      (invPrism (-1) 1 0 pGsd qGsd) := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  refine JoinedIn.ofLine
    (f := fun t => invPrism (-1) 1 0 pGsd (fun k => lerp2 t (qMid k) (qGsd k)))
    ?_ ?_ ?_ ?_
  · apply Continuous.continuousOn
    apply ringConf_cont <;> (intro k j; fin_cases j <;> simp [lerp2] <;> fun_prop)
  · simp [invPrism, lerp2_zero]
  · simp [invPrism, lerp2_one]
  · rintro _ ⟨t, ht, rfl⟩
    apply invPrism_mem (by norm_num) (by norm_num)
    · exact pGsd_edge_ne
    · exact ⟨0, 1, 2, pGsd_cross_012⟩
    · intro k
      fin_cases k
      · exact lerp2_ne_of_sep ht (-1) 0 (by simp [qMid] <;> norm_num) (by simp [qGsd] <;> linarith)
      · exact lerp2_ne_of_sep ht 1 0 (by simp [qMid] <;> norm_num) (by simp [qGsd] <;> linarith)
      · exact lerp2_ne_of_sep ht 1 (-1) (by simp [qMid] <;> norm_num) (by simp [qGsd] <;> linarith)
      · exact lerp2_ne_of_sep ht 1 1 (by simp [qMid] <;> norm_num) (by simp [qGsd] <;> linarith)
      · exact lerp2_ne_of_sep ht 1 0 (by simp [qMid] <;> norm_num) (by simp [qGsd] <;> linarith)
    · intro k
      rw [← lerp2_self t (mid2 pGsd k)]
      fin_cases k
      · exact lerp2_ne_of_sep ht 1 2 (by simp [qMid, mid2, pGsd] <;> linarith) (by simp [qGsd, mid2, pGsd] <;> linarith)
      · exact lerp2_ne_of_sep ht 1 0 (by simp [qMid, mid2, pGsd] <;> linarith) (by simp [qGsd, mid2, pGsd] <;> linarith)
      · exact lerp2_ne_of_sep ht 1 (-1) (by simp [qMid, mid2, pGsd] <;> linarith) (by simp [qGsd, mid2, pGsd] <;> linarith)
      · exact lerp2_ne_of_sep ht 1 1 (by simp [qMid, mid2, pGsd] <;> linarith) (by simp [qGsd, mid2, pGsd] <;> linarith)
      · exact lerp2_ne_of_sep ht 1 0 (by simp [qMid, mid2, pGsd] <;> linarith) (by simp [qGsd, mid2, pGsd] <;> linarith)
    · refine ⟨0, 1, 2, cross2_lerp2_neg ht ?_ ?_ ?_⟩
      · simp [cross2, qMid] <;> norm_num
      · simp [cross2, lerp2, qMid, qGsd] <;> nlinarith
      · simp [cross2, qGsd] <;> nlinarith
    · intro k; exact Or.inl (pGsd_mid_cross k)

lemma seg_G4 :
    JoinedIn valid
      (invPrism (-1) 1 0 pGsd qGsd)
      (invPrism (-golden) (golden - 1) (-golden - 1) pGsd qGsd) := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  refine JoinedIn.ofLine
    (f := fun t =>
      invPrism ((1 - t) * (-1) + t * (-golden))
        ((1 - t) * 1 + t * (golden - 1))
        ((1 - t) * 0 + t * (-golden - 1)) pGsd qGsd)
    ?_ ?_ ?_ ?_
  · apply Continuous.continuousOn
    apply ringConf_cont <;> (intro k j; fin_cases j <;> simp <;> fun_prop)
  · congr 1 <;> ring
  · congr 1 <;> ring
  · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    apply invPrism_mem
    · intro h; nlinarith
    · intro h; nlinarith
    · exact pGsd_edge_ne
    · exact ⟨0, 1, 2, pGsd_cross_012⟩
    · exact qGsd_edge_ne
    · intro k heq; have h0 := congrFun heq 0; have h1 := congrFun heq 1
      fin_cases k <;> simp [qGsd, mid2, pGsd] at h0 h1 <;> nlinarith
    · exact ⟨0, 1, 2, qGsd_cross_012⟩
    · intro k; exact Or.inl (pGsd_mid_cross k)

lemma seg_G1_rev :
    JoinedIn valid
      (fourRing (1 - golden) (golden / 2 + 1 / 2) (1 - golden / 2) 2 (-2 * golden)
        (golden + 1) (golden + 1) (golden + 1) (1 - golden))
      (fourRing (1 - golden) 1 (1 - golden) 2 (-2 * golden)
        (golden - 1) (-golden - 1) (golden + 1) (1 - golden)) := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  have gs := golden_sq
  have cgs := conj_golden_sq
  refine JoinedIn.ofLine
    (f := fun t =>
      let a3 := (1 - golden / 2) + t * (-golden / 2)
      let a4 := a3 + (2 - a3) * (golden - 1)
      let z3 := (golden + 1) + t * (-2 * golden - 2)
      let z4 := z3 + t * (2 * golden)
      fourRing (1 - golden) a4 a3 2 (-2 * golden) z4 z3 (golden + 1) (1 - golden))
    ?_ ?_ ?_ ?_
  · apply Continuous.continuousOn
    apply ringConf_cont <;> (intro k j; fin_cases j <;> simp <;> fun_prop)
  · dsimp only; congr 1 <;> nlinarith [gs]
  · dsimp only; congr 1 <;> nlinarith [gs]
  · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    apply fourRing_mem cgs
    · intro h; nlinarith
    · intro h; nlinarith
    · left; norm_num
    · left; intro h; nlinarith
    · left; intro h; nlinarith
    · intro h; nlinarith
    · linear_combination (t * (golden * t + golden + 2)) * gs
    · linear_combination (-4 * t * (golden + 2)) * gs

/-! ### Exact seam equalities and assembly of middle -/

lemma applyLin_frameMatInv_eq {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) {p q : Configuration}
    (hpq : ∀ i : Fin 20,
      p i 0 = q i 0 ∧
      p i 1 = a * q i 1 + b * q i 2 ∧
      p i 2 = b * q i 1 - a * q i 2) :
    applyLin (frameMatInv a b) p = q := by
  ext i j
  obtain ⟨h0, h1, h2⟩ := hpq i
  fin_cases j
  · simp [applyLin, frameMatInv, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h0]
  · simp [applyLin, frameMatInv, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h1, h2]
    field_simp [h]; ring
  · simp [applyLin, frameMatInv, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h1, h2]
    field_simp [h]; ring

lemma applyLin_frameMatInv_neg (a b : ℝ) (p : Configuration) :
    applyLin (frameMatInv (-a) (-b)) p =
      applyLin (frameMatInv a b) (fun i => ![p i 0, -p i 1, -p i 2]) := by
  ext i j
  fin_cases j <;>
    simp [applyLin, frameMatInv, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 1000000 in
lemma start_eq_fourRing :
    applyLin (frameMatInv (-1) (golden - 1))
      (fourRing golden 1 golden 2 (2 * golden - 2) (-golden) (golden - 2) (2 - golden) golden) =
    vertexCoords golden := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  have gs := golden_sq
  apply applyLin_frameMatInv_eq (by nlinarith)
  intro i
  fin_cases i <;>
    (refine ⟨?_, ?_, ?_⟩ <;>
      simp only [fourRing, ringConf, vertexCoords, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      simp [m2d, s2d] <;> nlinarith [gs])

lemma seam_G4_G1 :
    applyLin (frameMatInv 1 golden)
      (invPrism (-golden) (golden - 1) (-golden - 1) pGsd qGsd) =
    applyLin (frameMatInv (-1) (-golden))
      (fourRing (1 - golden) (golden / 2 + 1 / 2) (1 - golden / 2) 2 (-2 * golden)
        (golden + 1) (golden + 1) (golden + 1) (1 - golden)) := by
  have gs := golden_sq
  rw [applyLin_frameMatInv_neg]
  congr 1
  have hflip : ∀ (r1 r2 r3 r4 : Fin 5 → Fin 3 → ℝ),
      (fun i => ![ringConf r1 r2 r3 r4 i 0, -ringConf r1 r2 r3 r4 i 1, -ringConf r1 r2 r3 r4 i 2]) =
      ringConf (fun k => ![r1 k 0, -r1 k 1, -r1 k 2])
               (fun k => ![r2 k 0, -r2 k 1, -r2 k 2])
               (fun k => ![r3 k 0, -r3 k 1, -r3 k 2])
               (fun k => ![r4 k 0, -r4 k 1, -r4 k 2]) := by
    intro r1 r2 r3 r4; ext i j; fin_cases i <;> fin_cases j <;> rfl
  unfold invPrism fourRing
  rw [hflip]
  congr 1 <;>
    (ext k j; fin_cases k <;> fin_cases j <;>
      simp [m2d, s2d, mid2, pGsd, qGsd] <;> nlinarith [gs])

set_option maxHeartbeats 1000000 in
lemma end_eq_fourRing :
    applyLin (frameMatInv (-1) (-golden))
      (fourRing (1 - golden) 1 (1 - golden) 2 (-2 * golden)
        (golden - 1) (-golden - 1) (golden + 1) (1 - golden)) =
    vertexCoords (1 - golden) := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  have gs := golden_sq
  apply applyLin_frameMatInv_eq (by nlinarith)
  intro i
  fin_cases i <;>
    (refine ⟨?_, ?_, ?_⟩ <;>
      simp only [fourRing, ringConf, vertexCoords, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      simp [m2d, s2d] <;> nlinarith [gs])

lemma fourRing_eq_flatBot (g a : ℝ) :
    fourRing g 1 g g a (-g) (g - 2) (g - 2) (g - 2) =
    flatBot g (fun k => ![a * m2d g k 0, a * m2d g k 1]) := by
  unfold fourRing flatBot
  congr 1
  ext k j; fin_cases j <;> simp

lemma main_vertexCoords :
    JoinedIn valid (vertexCoords golden) (vertexCoords (1 - golden)) := by
  obtain ⟨g1, g2⟩ := golden_bounds_tight
  have hdD : (-1 : ℝ) ^ 2 + (golden - 1) ^ 2 ≠ 0 := by nlinarith
  have hdG : (1 : ℝ) ^ 2 + golden ^ 2 ≠ 0 := by nlinarith
  have hdG' : (-1 : ℝ) ^ 2 + (-golden) ^ 2 ≠ 0 := by nlinarith
  have hD_raw : JoinedIn valid
      (fourRing golden 1 golden 2 (2 * golden - 2) (-golden) (golden - 2) (2 - golden) golden)
      (invPrism (-1) 1 0 pDod qBig) := by
    have h12 : JoinedIn valid
        (fourRing golden 1 golden 2 (2 * golden - 2) (-golden) (golden - 2) (2 - golden) golden)
        (fourRing golden 1 golden golden (3 - 2 * golden) (-golden) (golden - 2) (golden - 2) (golden - 2)) := by
      have h2 := seg_D2a.trans seg_D2b
      rw [← fourRing_eq_flatBot, ← fourRing_eq_flatBot] at h2
      exact seg_D1.trans h2
    have h35 : JoinedIn valid
        (fourRing golden 1 golden golden (3 - 2 * golden) (-golden) (golden - 2) (golden - 2) (golden - 2))
        (invPrism (-1) 1 0 pDod qBig) := by
      have h3 := seg_D3
      rw [seam_D3_D4] at h3
      exact h3.trans (seg_D4.trans seg_D5)
    exact h12.trans h35
  have hD : JoinedIn valid (vertexCoords golden)
      (applyLin (frameMatInv (-1) (golden - 1)) (invPrism (-1) 1 0 pDod qBig)) := by
    rw [← start_eq_fourRing]
    exact joinedIn_applyLin (det_frameMatInv_ne hdD) hD_raw
  have hMid_raw : JoinedIn valid
      (invPrism (-1) 1 0 pDod qBig)
      (invPrism (-golden) (golden - 1) (-golden - 1) pGsd qGsd) :=
    ((seg_P1.trans seg_P2).trans (seg_Q1.trans seg_Q2)).trans seg_G4
  have hMid : JoinedIn valid
      (applyLin (frameMatInv 1 golden) (invPrism (-1) 1 0 pDod qBig))
      (applyLin (frameMatInv (-1) (-golden))
        (fourRing (1 - golden) (golden / 2 + 1 / 2) (1 - golden / 2) 2 (-2 * golden)
          (golden + 1) (golden + 1) (golden + 1) (1 - golden))) := by
    rw [← seam_G4_G1]
    exact joinedIn_applyLin (det_frameMatInv_ne hdG) hMid_raw
  have hG : JoinedIn valid
      (applyLin (frameMatInv (-1) (-golden))
        (fourRing (1 - golden) (golden / 2 + 1 / 2) (1 - golden / 2) 2 (-2 * golden)
          (golden + 1) (golden + 1) (golden + 1) (1 - golden)))
      (vertexCoords (1 - golden)) := by
    rw [← end_eq_fourRing]
    exact joinedIn_applyLin (det_frameMatInv_ne hdG') seg_G1_rev
  exact (hD.trans seg_FRAME).trans (hMid.trans hG)

lemma leg_end_aux :
    JoinedIn valid (tconf 1 1 (-1 / 2) (-5 / 4) 0)
      (tconf 1 1 (1 - golden) (1 - golden - 1) 0) := by
  obtain ⟨g1, g2⟩ := golden_bounds
  have gs := golden_sq
  refine JoinedIn.ofLine
    (f := fun t => tconf 1 1 (-1 / 2 + t * (3 / 2 - golden))
      ((-1 / 2 + t * (3 / 2 - golden)) * (2 - (-1 / 2 + t * (3 / 2 - golden)))) 0)
    (tconf_cont continuous_const continuous_const (by fun_prop) (by fun_prop)
      continuous_const).continuousOn ?_ ?_ ?_
  · norm_num
  · simp only [one_mul]
    congr 1
    · ring
    · nlinarith [gs]
  · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hA : -1 / 2 + t * (3 / 2 - golden) ≤ -1 / 2 := by nlinarith
    apply pyr_mem _ _ rfl
    · intro h; linarith
    · apply mul_ne_zero <;> intro h <;> linarith

/-- The genuinely open part: must leave the T-symmetric family. -/
theorem middle :
    JoinedIn valid (tconf 1 1 (3 / 2) (3 / 4) 0) (tconf 1 1 (-1 / 2) (-5 / 4) 0) := by
  have hmain : JoinedIn valid (tconf 1 1 golden (golden - 1) 0)
      (tconf 1 1 (1 - golden) (1 - golden - 1) 0) := by
    rw [← endpoint_eq, ← endpoint_eq, endpoint_eq_applyLin, endpoint_eq_applyLin]
    exact joinedIn_applyLin (by rw [det_viewMat]; norm_num) main_vertexCoords
  exact (leg_start.symm.trans hmain).trans leg_end_aux.symm

/-- Pyritohedral leg from v/u = -1/2 to the great stellated dodecahedron. -/
theorem leg_end :
    JoinedIn valid (tconf 1 1 (-1 / 2) (-5 / 4) 0)
      (tconf 1 1 (1 - golden) (1 - golden - 1) 0) := by
  obtain ⟨g1, g2⟩ := golden_bounds
  have gs := golden_sq
  refine JoinedIn.ofLine
    (f := fun t => tconf 1 1 (-1 / 2 + t * (3 / 2 - golden))
      ((-1 / 2 + t * (3 / 2 - golden)) * (2 - (-1 / 2 + t * (3 / 2 - golden)))) 0)
    (tconf_cont continuous_const continuous_const (by fun_prop) (by fun_prop)
      continuous_const).continuousOn ?_ ?_ ?_
  · norm_num
  · simp only [one_mul]
    congr 1
    · ring
    · nlinarith [gs]
  · rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hA : -1 / 2 + t * (3 / 2 - golden) ≤ -1 / 2 := by nlinarith
    apply pyr_mem _ _ rfl
    · intro h; linarith
    · apply mul_ne_zero <;> intro h <;> linarith

end MO402907

theorem OMA.solution : type_of% @OMA.S_mo_402907.main := by
  rw [MO402907.endpoint_eq, MO402907.endpoint_eq]
  exact (MO402907.leg_start.trans MO402907.middle).trans MO402907.leg_end
