import OMAStatements.S_mo_350735

-- Problem: Three-piece dissection of two equal-area noncongruent triangles
-- Upstream: formal-conjectures statements/mo-350735.lean:0 (declaration OMA.S_mo_350735.main)
-- Credit: @green-notes (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P_mo_350735

open OMA.S_mo_350735 MeasureTheory

private lemma dist_sq_plane (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma mem_convexHull_three {a b c p : Plane} {w0 w1 w2 : ℝ}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hsum : w0 + w1 + w2 = 1)
    (hp : w0 • a + w1 • b + w2 • c = p) :
    p ∈ convexHull ℝ ({a, b, c} : Set Plane) := by
  have hconv := convex_convexHull ℝ ({a, b, c} : Set Plane)
  have ha : a ∈ convexHull ℝ ({a, b, c} : Set Plane) :=
    subset_convexHull ℝ _ (by simp)
  have hb : b ∈ convexHull ℝ ({a, b, c} : Set Plane) :=
    subset_convexHull ℝ _ (by simp)
  have hc : c ∈ convexHull ℝ ({a, b, c} : Set Plane) :=
    subset_convexHull ℝ _ (by simp)
  by_cases hs : w1 + w2 = 0
  · have hw1' : w1 = 0 := by linarith
    have hw2' : w2 = 0 := by linarith
    have hw0' : w0 = 1 := by linarith
    rw [← hp, hw0', hw1', hw2']
    simpa using ha
  · have hspos : 0 < w1 + w2 := by
      have : 0 ≤ w1 + w2 := add_nonneg hw1 hw2
      exact lt_of_le_of_ne this (Ne.symm hs)
    let q : Plane := (w1 / (w1 + w2)) • b + (w2 / (w1 + w2)) • c
    have hq : q ∈ convexHull ℝ ({a, b, c} : Set Plane) := by
      refine hconv hb hc (div_nonneg hw1 hspos.le) (div_nonneg hw2 hspos.le) ?_
      rw [← add_div, div_self hs]
    have hcomb : w0 • a + (w1 + w2) • q = p := by
      rw [← hp]
      dsimp [q]
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hs, add_assoc]
    rw [← hcomb]
    exact hconv ha hq hw0 hspos.le (by linarith)

private lemma interior_linear_lt {S : Set Plane} {a b c : ℝ}
    (hS : ∀ p ∈ S, a * p 0 + b * p 1 ≤ c) (hab : a ≠ 0 ∨ b ≠ 0)
    {q : Plane} (hq : q ∈ interior S) :
    a * q 0 + b * q 1 < c := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hq
  rcases hq with ⟨r, hr, hball⟩
  let D : ℝ := a ^ 2 + b ^ 2
  have hD : 0 < D := by
    rcases hab with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg b)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg a) (sq_pos_of_ne_zero hb)
  let δ : ℝ := r / (2 * (|a| + |b| + 1))
  have hden : 0 < 2 * (|a| + |b| + 1) := by positivity
  have hδ : 0 < δ := div_pos hr hden
  let q' : Plane := !₂[q 0 + δ * a, q 1 + δ * b]
  have hq'ball : q' ∈ Metric.ball q r := by
    rw [Metric.mem_ball]
    have hdist2 : dist q' q ^ 2 < r ^ 2 := by
      rw [dist_sq_plane]
      have h0 : q' 0 - q 0 = δ * a := by simp [q']
      have h1 : q' 1 - q 1 = δ * b := by simp [q']
      rw [h0, h1]
      have hbound : (δ * a) ^ 2 + (δ * b) ^ 2 ≤ (δ * (|a| + |b| + 1)) ^ 2 := by
        have hsum2 : a ^ 2 + b ^ 2 ≤ (|a| + |b| + 1) ^ 2 := by
          nlinarith [abs_nonneg a, abs_nonneg b, sq_abs a, sq_abs b]
        have hfact : (δ * a) ^ 2 + (δ * b) ^ 2 = δ ^ 2 * (a ^ 2 + b ^ 2) := by ring
        have hfact2 : (δ * (|a| + |b| + 1)) ^ 2 = δ ^ 2 * (|a| + |b| + 1) ^ 2 := by ring
        rw [hfact, hfact2]
        exact mul_le_mul_of_nonneg_left hsum2 (sq_nonneg δ)
      have hhalf : δ * (|a| + |b| + 1) = r / 2 := by
        dsimp [δ]
        field_simp
      rw [hhalf] at hbound
      nlinarith
    nlinarith [dist_nonneg (x := q') (y := q)]
  have hq'S : q' ∈ S := hball hq'ball
  have hle := hS q' hq'S
  have hq'0 : q' 0 = q 0 + δ * a := by simp [q']
  have hq'1 : q' 1 = q 1 + δ * b := by simp [q']
  rw [hq'0, hq'1] at hle
  nlinarith

private noncomputable def A : Set Plane := triangle !₂[0, 0] !₂[40, 0] !₂[40, 4]
private noncomputable def B : Set Plane := triangle !₂[0, 0] !₂[0, 2] !₂[80, 2]

private lemma A_iff (p : Plane) :
    p ∈ A ↔ p 0 ≤ 40 ∧ 0 ≤ p 1 ∧ p 1 ≤ p 0 / 10 := by
  constructor
  · intro hp
    have hconv : Convex ℝ {q : Plane | q 0 ≤ 40 ∧ 0 ≤ q 1 ∧ q 1 ≤ q 0 / 10} := by
      intro x hx y hy u v hu hv huv
      simp only [Set.mem_setOf_eq] at hx hy ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    have hsub : A ⊆ {q : Plane | q 0 ≤ 40 ∧ 0 ≤ q 1 ∧ q 1 ≤ q 0 / 10} := by
      refine convexHull_min ?_ hconv
      intro q hq
      rcases hq with rfl | rfl | rfl <;> simp <;> norm_num
    exact hsub hp
  · rintro ⟨hx, hy0, hyx⟩
    refine mem_convexHull_three (w0 := 1 - p 0 / 40) (w1 := p 0 / 40 - p 1 / 4) (w2 := p 1 / 4)
      (by linarith) (by linarith) (by linarith) (by linarith) ?_
    ext i
    fin_cases i <;> simp <;> ring

private lemma B_iff (p : Plane) :
    p ∈ B ↔ 0 ≤ p 0 ∧ p 0 / 40 ≤ p 1 ∧ p 1 ≤ 2 := by
  constructor
  · intro hp
    have hconv : Convex ℝ {q : Plane | 0 ≤ q 0 ∧ q 0 / 40 ≤ q 1 ∧ q 1 ≤ 2} := by
      intro x hx y hy u v hu hv huv
      simp only [Set.mem_setOf_eq] at hx hy ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    have hsub : B ⊆ {q : Plane | 0 ≤ q 0 ∧ q 0 / 40 ≤ q 1 ∧ q 1 ≤ 2} := by
      refine convexHull_min ?_ hconv
      intro q hq
      rcases hq with rfl | rfl | rfl <;> simp <;> norm_num
    exact hsub hp
  · rintro ⟨hx0, hxy, hy2⟩
    refine mem_convexHull_three (w0 := 1 - p 1 / 2) (w1 := p 1 / 2 - p 0 / 80) (w2 := p 0 / 80)
      (by linarith) (by linarith) (by linarith) (by linarith) ?_
    ext i
    fin_cases i <;> simp <;> ring

private noncomputable def p0 : Set Plane := convexHull ℝ ({!₂[0, 0], !₂[40, 0], !₂[40, 1]} : Set Plane)
private noncomputable def p1 : Set Plane := convexHull ℝ ({!₂[0, 0], !₂[40, 1], !₂[40, 2], !₂[20, 2]} : Set Plane)
private noncomputable def p2 : Set Plane := convexHull ℝ ({!₂[20, 2], !₂[40, 2], !₂[40, 4]} : Set Plane)

private lemma p0_iff (p : Plane) :
    p ∈ p0 ↔ p 0 ≤ 40 ∧ 0 ≤ p 1 ∧ p 1 ≤ p 0 / 40 := by
  constructor
  · intro hp
    have hconv : Convex ℝ {q : Plane | q 0 ≤ 40 ∧ 0 ≤ q 1 ∧ q 1 ≤ q 0 / 40} := by
      intro x hx y hy u v hu hv huv
      simp only [Set.mem_setOf_eq] at hx hy ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    have hsub : p0 ⊆ {q : Plane | q 0 ≤ 40 ∧ 0 ≤ q 1 ∧ q 1 ≤ q 0 / 40} := by
      refine convexHull_min ?_ hconv
      intro q hq
      rcases hq with rfl | rfl | rfl <;> simp <;> norm_num
    exact hsub hp
  · rintro ⟨hx, hy0, hyx⟩
    refine mem_convexHull_three (w0 := 1 - p 0 / 40) (w1 := p 0 / 40 - p 1) (w2 := p 1)
      (by linarith) (by linarith) (by linarith) (by linarith) ?_
    ext i
    fin_cases i <;> simp <;> ring

private lemma p1_iff (p : Plane) :
    p ∈ p1 ↔ p 0 ≤ 40 ∧ p 0 / 40 ≤ p 1 ∧ p 1 ≤ p 0 / 10 ∧ p 1 ≤ 2 := by
  constructor
  · intro hp
    have hconv : Convex ℝ {q : Plane | q 0 ≤ 40 ∧ q 0 / 40 ≤ q 1 ∧ q 1 ≤ q 0 / 10 ∧ q 1 ≤ 2} := by
      intro x hx y hy u v hu hv huv
      simp only [Set.mem_setOf_eq] at hx hy ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    have hsub : p1 ⊆ {q : Plane | q 0 ≤ 40 ∧ q 0 / 40 ≤ q 1 ∧ q 1 ≤ q 0 / 10 ∧ q 1 ≤ 2} := by
      refine convexHull_min ?_ hconv
      intro q hq
      rcases hq with rfl | rfl | rfl | rfl <;> simp <;> norm_num
    exact hsub hp
  · rintro ⟨hx40, hlo, hhi, hy2⟩
    by_cases hsplit : p 0 + 20 * p 1 ≤ 60
    · have hsub : convexHull ℝ ({!₂[0, 0], !₂[40, 1], !₂[20, 2]} : Set Plane) ⊆ p1 :=
        convexHull_mono (by intro q hq; rcases hq with rfl | rfl | rfl <;> simp)
      refine hsub (mem_convexHull_three
        (w0 := (60 - p 0 - 20 * p 1) / 60)
        (w1 := (2 * p 0 - 20 * p 1) / 60)
        (w2 := (40 * p 1 - p 0) / 60)
        (by linarith) (by linarith) (by linarith) (by linarith) ?_)
      ext i
      fin_cases i <;> simp <;> ring
    · have hsub : convexHull ℝ ({!₂[40, 1], !₂[40, 2], !₂[20, 2]} : Set Plane) ⊆ p1 :=
        convexHull_mono (by intro q hq; rcases hq with rfl | rfl | rfl <;> simp)
      refine hsub (mem_convexHull_three
        (w0 := 2 - p 1)
        (w1 := (p 0 + 20 * p 1 - 60) / 20)
        (w2 := (40 - p 0) / 20)
        (by linarith) (by linarith) (by linarith) (by linarith) ?_)
      ext i
      fin_cases i <;> simp <;> ring

private lemma p2_iff (p : Plane) :
    p ∈ p2 ↔ p 0 ≤ 40 ∧ 2 ≤ p 1 ∧ p 1 ≤ p 0 / 10 := by
  constructor
  · intro hp
    have hconv : Convex ℝ {q : Plane | q 0 ≤ 40 ∧ 2 ≤ q 1 ∧ q 1 ≤ q 0 / 10} := by
      intro x hx y hy u v hu hv huv
      simp only [Set.mem_setOf_eq] at hx hy ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
    have hsub : p2 ⊆ {q : Plane | q 0 ≤ 40 ∧ 2 ≤ q 1 ∧ q 1 ≤ q 0 / 10} := by
      refine convexHull_min ?_ hconv
      intro q hq
      rcases hq with rfl | rfl | rfl <;> simp <;> norm_num
    exact hsub hp
  · rintro ⟨hx40, hy2, hyx⟩
    refine mem_convexHull_three
      (w0 := (40 - p 0) / 20)
      (w1 := (p 0 - 10 * p 1) / 20)
      (w2 := (p 1 - 2) / 2)
      (by linarith) (by linarith) (by linarith) (by linarith) ?_
    ext i
    fin_cases i <;> simp <;> ring

private lemma ball_subset_interior {S : Set Plane} {c : Plane} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball c r ⊆ S) : (interior S).Nonempty := by
  refine ⟨c, mem_interior.mpr ⟨Metric.ball c r, hball, Metric.isOpen_ball, Metric.mem_ball_self hr⟩⟩

private lemma coord_diff_lt_of_mem_ball {p c : Plane} {r : ℝ}
    (hp : p ∈ Metric.ball c r) : |p 0 - c 0| < r ∧ |p 1 - c 1| < r := by
  rw [Metric.mem_ball] at hp
  have hsq : (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 < r ^ 2 := by
    rw [← dist_sq_plane]
    nlinarith [dist_nonneg (x := p) (y := c)]
  have hrpos : 0 < r := lt_of_le_of_lt dist_nonneg hp
  constructor <;> nlinarith [sq_abs (p 0 - c 0), sq_abs (p 1 - c 1)]

private lemma interior_A_nonempty : (interior A).Nonempty := by
  refine ball_subset_interior (c := !₂[30, 1]) (r := (1 : ℝ) / 2) (by norm_num) ?_
  intro q hq
  obtain ⟨h0, h1⟩ := coord_diff_lt_of_mem_ball hq
  rw [abs_lt] at h0 h1
  have hc0 : (!₂[30, 1] : Plane) 0 = 30 := by simp
  have hc1 : (!₂[30, 1] : Plane) 1 = 1 := by simp
  rw [hc0] at h0
  rw [hc1] at h1
  rw [A_iff]
  refine ⟨by linarith, by linarith, by linarith⟩

private lemma interior_B_nonempty : (interior B).Nonempty := by
  refine ball_subset_interior (c := !₂[20, 3 / 2]) (r := (1 : ℝ) / 4) (by norm_num) ?_
  intro q hq
  obtain ⟨h0, h1⟩ := coord_diff_lt_of_mem_ball hq
  rw [abs_lt] at h0 h1
  have hc0 : (!₂[20, 3 / 2] : Plane) 0 = 20 := by simp
  have hc1 : (!₂[20, 3 / 2] : Plane) 1 = 3 / 2 := by simp
  rw [hc0] at h0
  rw [hc1] at h1
  rw [B_iff]
  refine ⟨by linarith, by linarith, by linarith⟩

private lemma interior_p0_nonempty : (interior p0).Nonempty := by
  refine ball_subset_interior (c := !₂[30, 1 / 2]) (r := (1 : ℝ) / 8) (by norm_num) ?_
  intro q hq
  obtain ⟨h0, h1⟩ := coord_diff_lt_of_mem_ball hq
  rw [abs_lt] at h0 h1
  have hc0 : (!₂[30, 1 / 2] : Plane) 0 = 30 := by simp
  have hc1 : (!₂[30, 1 / 2] : Plane) 1 = 1 / 2 := by simp
  rw [hc0] at h0
  rw [hc1] at h1
  rw [p0_iff]
  refine ⟨by linarith, by linarith, by linarith⟩

private lemma interior_p1_nonempty : (interior p1).Nonempty := by
  refine ball_subset_interior (c := !₂[30, 3 / 2]) (r := (1 : ℝ) / 8) (by norm_num) ?_
  intro q hq
  obtain ⟨h0, h1⟩ := coord_diff_lt_of_mem_ball hq
  rw [abs_lt] at h0 h1
  have hc0 : (!₂[30, 3 / 2] : Plane) 0 = 30 := by simp
  have hc1 : (!₂[30, 3 / 2] : Plane) 1 = 3 / 2 := by simp
  rw [hc0] at h0
  rw [hc1] at h1
  rw [p1_iff]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma interior_p2_nonempty : (interior p2).Nonempty := by
  refine ball_subset_interior (c := !₂[35, 3]) (r := (1 : ℝ) / 8) (by norm_num) ?_
  intro q hq
  obtain ⟨h0, h1⟩ := coord_diff_lt_of_mem_ball hq
  rw [abs_lt] at h0 h1
  have hc0 : (!₂[35, 3] : Plane) 0 = 35 := by simp
  have hc1 : (!₂[35, 3] : Plane) 1 = 3 := by simp
  rw [hc0] at h0
  rw [hc1] at h1
  rw [p2_iff]
  refine ⟨by linarith, by linarith, by linarith⟩

private noncomputable def rot180 (cx cy : ℝ) : Plane ≃ᵢ Plane where
  toFun p := !₂[2 * cx - p 0, 2 * cy - p 1]
  invFun p := !₂[2 * cx - p 0, 2 * cy - p 1]
  left_inv p := by
    ext i
    fin_cases i <;> simp
  right_inv p := by
    ext i
    fin_cases i <;> simp
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro p q
    have hsq : dist (!₂[2 * cx - p 0, 2 * cy - p 1] : Plane) !₂[2 * cx - q 0, 2 * cy - q 1] ^ 2 =
        dist p q ^ 2 := by
      rw [dist_sq_plane, dist_sq_plane]
      simp
      ring
    nlinarith [dist_nonneg (x := (!₂[2 * cx - p 0, 2 * cy - p 1] : Plane))
      (y := !₂[2 * cx - q 0, 2 * cy - q 1]), dist_nonneg (x := p) (y := q)]

private lemma rot180_apply_0 (cx cy : ℝ) (p : Plane) :
    (rot180 cx cy p) 0 = 2 * cx - p 0 := by simp [rot180]

private lemma rot180_apply_1 (cx cy : ℝ) (p : Plane) :
    (rot180 cx cy p) 1 = 2 * cy - p 1 := by simp [rot180]

private lemma mem_rot180_image (cx cy : ℝ) (S : Set Plane) (q : Plane) :
    q ∈ rot180 cx cy '' S ↔ rot180 cx cy q ∈ S := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hinv : rot180 cx cy (rot180 cx cy p) = p := (rot180 cx cy).left_inv p
    rwa [hinv]
  · intro hq
    exact ⟨rot180 cx cy q, hq, (rot180 cx cy).left_inv q⟩

private lemma volume_A_eq_B : volume A = volume B := by
  let M : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p => !₂[20 * p 1, p 0 / 20]
      map_add' := fun p q => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r p => by
        ext i; fin_cases i <;> simp <;> ring }
  have himg : M '' A = B := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [A_iff] at hp
      rw [B_iff]
      have h0 : (M p) 0 = 20 * p 1 := by simp [M]
      have h1 : (M p) 1 = p 0 / 20 := by simp [M]
      rw [h0, h1]
      refine ⟨by linarith, by linarith, by linarith⟩
    · intro hq
      rw [B_iff] at hq
      refine ⟨!₂[20 * q 1, q 0 / 20], ?_, ?_⟩
      · rw [A_iff]
        simp
        refine ⟨by linarith, by linarith, by linarith⟩
      · ext i
        fin_cases i <;> simp [M] <;> ring
  have hdet : LinearMap.det M = -1 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b M, Matrix.det_fin_two]
    simp only [b, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, M, LinearMap.coe_mk,
      AddHom.coe_mk]
    simp [EuclideanSpace.basisFun_apply]
  have hvol := Measure.addHaar_image_linearMap volume M A
  rw [himg, hdet] at hvol
  simpa using hvol.symm

private lemma A_dist_sq_le {a b : Plane} (ha : a ∈ A) (hb : b ∈ A) :
    dist a b ^ 2 ≤ 1616 := by
  rw [A_iff] at ha hb
  rw [dist_sq_plane]
  have ha0 : 0 ≤ a 0 := by linarith
  have hb0 : 0 ≤ b 0 := by linarith
  have ha1 : a 1 ≤ 4 := by linarith
  have hb1 : b 1 ≤ 4 := by linarith
  nlinarith

private lemma not_congruent : ¬ ∃ f : Plane ≃ᵢ Plane, f '' A = B := by
  rintro ⟨f, hf⟩
  have h0B : (!₂[0, 0] : Plane) ∈ B := by rw [B_iff]; simp
  have h1B : (!₂[80, 2] : Plane) ∈ B := by rw [B_iff]; simp; norm_num
  rw [← hf] at h0B h1B
  rcases h0B with ⟨a, ha, hfa⟩
  rcases h1B with ⟨b, hb, hfb⟩
  have hdist : dist a b ^ 2 = dist (f a) (f b) ^ 2 := by rw [f.dist_eq]
  rw [hfa, hfb] at hdist
  have h6404 : dist (!₂[0, 0] : Plane) !₂[80, 2] ^ 2 = 6404 := by
    rw [dist_sq_plane]
    simp
    norm_num
  have hle := A_dist_sq_le ha hb
  linarith

private lemma move0_iff (q : Plane) :
    q ∈ rot180 40 1 '' p0 ↔ 40 ≤ q 0 ∧ q 0 / 40 ≤ q 1 ∧ q 1 ≤ 2 := by
  rw [mem_rot180_image, p0_iff, rot180_apply_0, rot180_apply_1]
  constructor <;> intro h <;> refine ⟨by linarith, by linarith, by linarith⟩

private lemma move2_iff (q : Plane) :
    q ∈ rot180 20 2 '' p2 ↔ 0 ≤ q 0 ∧ q 0 / 10 ≤ q 1 ∧ q 1 ≤ 2 := by
  rw [mem_rot180_image, p2_iff, rot180_apply_0, rot180_apply_1]
  constructor <;> intro h <;> refine ⟨by linarith, by linarith, by linarith⟩

private lemma dissects_3 : Dissects A B 3 := by
  refine ⟨![p0, p1, p2], ![rot180 40 1, IsometryEquiv.refl Plane, rot180 20 2], ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · refine ⟨(convex_convexHull ℝ _).interior.isConnected interior_p0_nonempty, 1,
        fun _ => {!₂[0, 0], !₂[40, 0], !₂[40, 1]}, ?_, ?_⟩
      · intro _
        simp only [Finset.coe_insert, Finset.coe_singleton]
        exact interior_p0_nonempty
      · simp only [Set.iUnion_const, Finset.coe_insert, Finset.coe_singleton]
        rfl
    · refine ⟨(convex_convexHull ℝ _).interior.isConnected interior_p1_nonempty, 1,
        fun _ => {!₂[0, 0], !₂[40, 1], !₂[40, 2], !₂[20, 2]}, ?_, ?_⟩
      · intro _
        simp only [Finset.coe_insert, Finset.coe_singleton]
        exact interior_p1_nonempty
      · simp only [Set.iUnion_const, Finset.coe_insert, Finset.coe_singleton]
        rfl
    · refine ⟨(convex_convexHull ℝ _).interior.isConnected interior_p2_nonempty, 1,
        fun _ => {!₂[20, 2], !₂[40, 2], !₂[40, 4]}, ?_, ?_⟩
      · intro _
        simp only [Finset.coe_insert, Finset.coe_singleton]
        exact interior_p2_nonempty
      · simp only [Set.iUnion_const, Finset.coe_insert, Finset.coe_singleton]
        rfl
  · ext q
    simp only [Set.mem_iUnion, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    rw [p0_iff, p1_iff, p2_iff, A_iff]
    constructor
    · rintro (h | h | h) <;> refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hx, hy0, hyx⟩
      by_cases c1 : q 1 ≤ q 0 / 40
      · exact Or.inl ⟨hx, hy0, c1⟩
      · by_cases c2 : q 1 ≤ 2
        · exact Or.inr (Or.inl ⟨hx, le_of_not_ge c1, hyx, c2⟩)
        · exact Or.inr (Or.inr ⟨hx, le_of_not_ge c2, hyx⟩)
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hij
    all_goals dsimp
    · rw [Set.disjoint_left]
      intro q hq0 hq1
      have hlt0 := interior_linear_lt (a := -1) (b := 40) (c := 0)
        (fun p hp => by rw [p0_iff] at hp; linarith) (Or.inl (by norm_num)) hq0
      have hlt1 := interior_linear_lt (a := 1) (b := -40) (c := 0)
        (fun p hp => by rw [p1_iff] at hp; linarith) (Or.inl (by norm_num)) hq1
      linarith
    · rw [Set.disjoint_left]
      intro q hq0 hq2
      have hlt0 := interior_linear_lt (a := 0) (b := 1) (c := 1)
        (fun p hp => by rw [p0_iff] at hp; linarith) (Or.inr (by norm_num)) hq0
      have hlt2 := interior_linear_lt (a := 0) (b := -1) (c := -2)
        (fun p hp => by rw [p2_iff] at hp; linarith) (Or.inr (by norm_num)) hq2
      linarith
    · rw [Set.disjoint_left]
      intro q hq1 hq0
      have hlt0 := interior_linear_lt (a := -1) (b := 40) (c := 0)
        (fun p hp => by rw [p0_iff] at hp; linarith) (Or.inl (by norm_num)) hq0
      have hlt1 := interior_linear_lt (a := 1) (b := -40) (c := 0)
        (fun p hp => by rw [p1_iff] at hp; linarith) (Or.inl (by norm_num)) hq1
      linarith
    · rw [Set.disjoint_left]
      intro q hq1 hq2
      have hlt1 := interior_linear_lt (a := 0) (b := 1) (c := 2)
        (fun p hp => by rw [p1_iff] at hp; linarith) (Or.inr (by norm_num)) hq1
      have hlt2 := interior_linear_lt (a := 0) (b := -1) (c := -2)
        (fun p hp => by rw [p2_iff] at hp; linarith) (Or.inr (by norm_num)) hq2
      linarith
    · rw [Set.disjoint_left]
      intro q hq2 hq0
      have hlt0 := interior_linear_lt (a := 0) (b := 1) (c := 1)
        (fun p hp => by rw [p0_iff] at hp; linarith) (Or.inr (by norm_num)) hq0
      have hlt2 := interior_linear_lt (a := 0) (b := -1) (c := -2)
        (fun p hp => by rw [p2_iff] at hp; linarith) (Or.inr (by norm_num)) hq2
      linarith
    · rw [Set.disjoint_left]
      intro q hq2 hq1
      have hlt1 := interior_linear_lt (a := 0) (b := 1) (c := 2)
        (fun p hp => by rw [p1_iff] at hp; linarith) (Or.inr (by norm_num)) hq1
      have hlt2 := interior_linear_lt (a := 0) (b := -1) (c := -2)
        (fun p hp => by rw [p2_iff] at hp; linarith) (Or.inr (by norm_num)) hq2
      linarith
  · ext q
    simp only [Set.mem_iUnion, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    change q ∈ rot180 40 1 '' p0 ∨ q ∈ (fun a => IsometryEquiv.refl Plane a) '' p1 ∨
      q ∈ rot180 20 2 '' p2 ↔ q ∈ B
    have hrefl : q ∈ (fun a => IsometryEquiv.refl Plane a) '' p1 ↔ q ∈ p1 := by
      change q ∈ id '' p1 ↔ q ∈ p1
      simp
    rw [move0_iff, hrefl, p1_iff, move2_iff, B_iff]
    constructor
    · rintro (h | h | h) <;> refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hx0, hxy, hy2⟩
      by_cases c1 : q 0 ≤ 40
      · by_cases c2 : q 1 ≤ q 0 / 10
        · exact Or.inr (Or.inl ⟨c1, hxy, c2, hy2⟩)
        · exact Or.inr (Or.inr ⟨hx0, le_of_not_ge c2, hy2⟩)
      · exact Or.inl ⟨le_of_not_ge c1, hxy, hy2⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals try exact absurd rfl hij
    all_goals dsimp
    · rw [Set.disjoint_left]
      intro q hq0 hq1
      have hlt0 := interior_linear_lt (a := -1) (b := 0) (c := -40)
        (fun p hp => by rw [move0_iff] at hp; linarith) (Or.inl (by norm_num)) hq0
      have hlt1 := interior_linear_lt (a := 1) (b := 0) (c := 40)
        (fun p hp => by change p ∈ id '' p1 at hp; rw [Set.image_id, p1_iff] at hp; linarith)
        (Or.inl (by norm_num)) hq1
      linarith
    · rw [Set.disjoint_left]
      intro q hq0 hq2
      have hlt0 := interior_linear_lt (a := -1) (b := 0) (c := -40)
        (fun p hp => by rw [move0_iff] at hp; linarith) (Or.inl (by norm_num)) hq0
      have hlt2 := interior_linear_lt (a := 1) (b := 0) (c := 20)
        (fun p hp => by rw [move2_iff] at hp; linarith) (Or.inl (by norm_num)) hq2
      linarith
    · rw [Set.disjoint_left]
      intro q hq1 hq0
      have hlt0 := interior_linear_lt (a := -1) (b := 0) (c := -40)
        (fun p hp => by rw [move0_iff] at hp; linarith) (Or.inl (by norm_num)) hq0
      have hlt1 := interior_linear_lt (a := 1) (b := 0) (c := 40)
        (fun p hp => by change p ∈ id '' p1 at hp; rw [Set.image_id, p1_iff] at hp; linarith)
        (Or.inl (by norm_num)) hq1
      linarith
    · rw [Set.disjoint_left]
      intro q hq1 hq2
      have hlt1 := interior_linear_lt (a := -1) (b := 10) (c := 0)
        (fun p hp => by change p ∈ id '' p1 at hp; rw [Set.image_id, p1_iff] at hp; linarith)
        (Or.inl (by norm_num)) hq1
      have hlt2 := interior_linear_lt (a := 1) (b := -10) (c := 0)
        (fun p hp => by rw [move2_iff] at hp; linarith) (Or.inl (by norm_num)) hq2
      linarith
    · rw [Set.disjoint_left]
      intro q hq2 hq0
      have hlt0 := interior_linear_lt (a := -1) (b := 0) (c := -40)
        (fun p hp => by rw [move0_iff] at hp; linarith) (Or.inl (by norm_num)) hq0
      have hlt2 := interior_linear_lt (a := 1) (b := 0) (c := 20)
        (fun p hp => by rw [move2_iff] at hp; linarith) (Or.inl (by norm_num)) hq2
      linarith
    · rw [Set.disjoint_left]
      intro q hq2 hq1
      have hlt1 := interior_linear_lt (a := -1) (b := 10) (c := 0)
        (fun p hp => by change p ∈ id '' p1 at hp; rw [Set.image_id, p1_iff] at hp; linarith)
        (Or.inl (by norm_num)) hq1
      have hlt2 := interior_linear_lt (a := 1) (b := -10) (c := 0)
        (fun p hp => by rw [move2_iff] at hp; linarith) (Or.inl (by norm_num)) hq2
      linarith

private lemma A_far_split {a b : Plane} (ha : a ∈ A) (hb : b ∈ A)
    (hdist : (1568 : ℝ) ≤ dist a b ^ 2) :
    (a 0 < 0.61 ∧ 39.39 < b 0) ∨ (b 0 < 0.61 ∧ 39.39 < a 0) := by
  rw [A_iff] at ha hb
  rw [dist_sq_plane] at hdist
  have hdiff : (a 0 - b 0) ^ 2 ≥ 1552 := by nlinarith
  by_cases h : a 0 ≤ b 0
  · have hba : 39.39 < b 0 - a 0 := by nlinarith
    exact Or.inl ⟨by linarith, by linarith⟩
  · have hab : 39.39 < a 0 - b 0 := by nlinarith
    exact Or.inr ⟨by linarith, by linarith⟩

private lemma A_small_diam {a b : Plane} (ha : a ∈ A) (hb : b ∈ A)
    (ha0 : a 0 < 0.61) (hb0 : b 0 < 0.61) :
    dist a b ^ 2 < 1 := by
  rw [A_iff] at ha hb
  rw [dist_sq_plane]
  have ha00 : 0 ≤ a 0 := by linarith
  have hb00 : 0 ≤ b 0 := by linarith
  have ha1 : a 1 < 0.061 := by linarith
  have hb1 : b 1 < 0.061 := by linarith
  nlinarith

private lemma not_dissects_two_aux (p : Fin 2 → Set Plane) (move : Fin 2 → Plane ≃ᵢ Plane)
    (hpA : (⋃ i, p i) = A) (hmB : (⋃ i, move i '' p i) = B)
    (k l : Fin 2) (hkl : k ≠ l) (hk : (!₂[80, 2] : Plane) ∈ move k '' p k) :
    False := by
  have hsubA : ∀ i, p i ⊆ A := by
    intro i x hx
    rw [← hpA]
    exact Set.mem_iUnion.mpr ⟨i, hx⟩
  have hdiam_k : ∀ q ∈ move k '' p k, 39.8 ≤ q 0 := by
    intro q hq
    have hqB : q ∈ B := by rw [← hmB]; exact Set.mem_iUnion.mpr ⟨k, hq⟩
    rw [B_iff] at hqB
    rcases hq with ⟨q0, hq0, rfl⟩
    rcases hk with ⟨k0, hk0, hk0eq⟩
    have hdist_le : dist (move k q0) (!₂[80, 2] : Plane) ^ 2 ≤ 1616 := by
      rw [← hk0eq, (move k).dist_eq]
      exact A_dist_sq_le (hsubA k hq0) (hsubA k hk0)
    rw [dist_sq_plane] at hdist_le
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdist_le
    nlinarith
  have hmem_l : ∀ q ∈ B, q 0 < 39.8 → q ∈ move l '' p l := by
    intro q hqB hqlt
    have hqU : q ∈ ⋃ i, move i '' p i := by rw [hmB]; exact hqB
    rw [Set.mem_iUnion] at hqU
    rcases hqU with ⟨i, hi⟩
    have hik : i ≠ k := by
      intro heq
      subst heq
      linarith [hdiam_k q hi]
    have hil : i = l := by fin_cases i <;> fin_cases k <;> fin_cases l <;> simp_all
    rwa [← hil]
  let u : Plane := !₂[0, 0]
  let v : Plane := !₂[0, 2]
  let w : Plane := !₂[39.6, 2]
  let z : Plane := !₂[39.6, 1]
  have hu : u ∈ move l '' p l := hmem_l u (by rw [B_iff]; simp [u]) (by simp [u]; norm_num)
  have hv : v ∈ move l '' p l := hmem_l v (by rw [B_iff]; simp [v]) (by simp [v]; norm_num)
  have hw : w ∈ move l '' p l := hmem_l w (by rw [B_iff]; simp [w]; norm_num) (by simp [w]; norm_num)
  have hz : z ∈ move l '' p l := hmem_l z (by rw [B_iff]; simp [z]; norm_num) (by simp [z]; norm_num)
  let u' := (move l).symm u
  let v' := (move l).symm v
  let w' := (move l).symm w
  let z' := (move l).symm z
  have hpull : ∀ q ∈ move l '' p l, (move l).symm q ∈ A := by
    rintro q ⟨q0, hq0, rfl⟩
    simpa using hsubA l hq0
  have huA : u' ∈ A := hpull u hu
  have hvA : v' ∈ A := hpull v hv
  have hwA : w' ∈ A := hpull w hw
  have hzA : z' ∈ A := hpull z hz
  have huv : dist u' v' ^ 2 = 4 := by
    dsimp [u', v']
    rw [(move l).symm.dist_eq, dist_sq_plane]
    simp [u, v]
    norm_num
  have hwz : dist w' z' ^ 2 = 1 := by
    dsimp [w', z']
    rw [(move l).symm.dist_eq, dist_sq_plane]
    simp [w, z]
    norm_num
  have huw : (1568 : ℝ) ≤ dist u' w' ^ 2 := by
    dsimp [u', w']
    rw [(move l).symm.dist_eq, dist_sq_plane]
    simp [u, w]
    norm_num
  have huz : (1568 : ℝ) ≤ dist u' z' ^ 2 := by
    dsimp [u', z']
    rw [(move l).symm.dist_eq, dist_sq_plane]
    simp [u, z]
    norm_num
  have hvw : (1568 : ℝ) ≤ dist v' w' ^ 2 := by
    dsimp [v', w']
    rw [(move l).symm.dist_eq, dist_sq_plane]
    simp [v, w]
    norm_num
  rcases A_far_split huA hwA huw with ⟨hu0, hw0⟩ | ⟨hw0, hu0⟩
  · rcases A_far_split hvA hwA hvw with ⟨hv0, _⟩ | ⟨hw0', _⟩
    · have hsmall := A_small_diam huA hvA hu0 hv0
      linarith
    · linarith
  · rcases A_far_split huA hzA huz with ⟨hu0', _⟩ | ⟨hz0, _⟩
    · linarith
    · have hsmall := A_small_diam hwA hzA hw0 hz0
      linarith

private lemma not_dissects_lt_3 : ∀ n < 3, ¬ Dissects A B n := by
  intro n hn hd
  interval_cases n
  · rcases hd with ⟨p, _, _, hpA, _, _, _⟩
    have h0A : (!₂[0, 0] : Plane) ∈ A := by rw [A_iff]; simp
    rw [← hpA] at h0A
    simp at h0A
  · rcases hd with ⟨p, move, _, hpA, _, hmB, _⟩
    have hp0 : p 0 = A := by
      ext q
      rw [← hpA]
      simp
    apply not_congruent
    refine ⟨move 0, ?_⟩
    ext q
    rw [← hmB, ← hp0]
    simp
  · rcases hd with ⟨p, move, _, hpA, _, hmB, _⟩
    have h80B : (!₂[80, 2] : Plane) ∈ B := by rw [B_iff]; simp; norm_num
    rw [← hmB, Set.mem_iUnion] at h80B
    rcases h80B with ⟨k, hk⟩
    fin_cases k
    · exact not_dissects_two_aux p move hpA hmB 0 1 (by decide) hk
    · exact not_dissects_two_aux p move hpA hmB 1 0 (by decide) hk

theorem solution :
    ∃ A B : Set Plane, IsTriangle A ∧ IsTriangle B ∧ volume A = volume B ∧
      (¬ ∃ f : Plane ≃ᵢ Plane, f '' A = B) ∧
      Dissects A B 3 ∧ ∀ n < 3, ¬ Dissects A B n := by
  refine ⟨A, B, ?_, ?_, volume_A_eq_B, not_congruent, dissects_3, not_dissects_lt_3⟩
  · exact ⟨!₂[0, 0], !₂[40, 0], !₂[40, 4], rfl, interior_A_nonempty⟩
  · exact ⟨!₂[0, 0], !₂[0, 2], !₂[80, 2], rfl, interior_B_nonempty⟩

end OMA.P_mo_350735

theorem OMA.solution : type_of% @OMA.S_mo_350735.main :=
  OMA.P_mo_350735.solution
