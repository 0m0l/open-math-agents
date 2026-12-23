import OMAStatements.S_mo_437504
import Mathlib

-- Proof of mo-437504: Equal-area and equal-perimeter morphing of convex quadrilaterals
-- Credit: @eitan654
namespace OMA.P_mo_437504

open Set OMA.S_mo_437504
open scoped BigOperators

-- ============================================================================
-- Section 1: Basic geometry helpers
-- ============================================================================

private noncomputable def mkPt (x y : ℝ) : Point :=
  WithLp.toLp 2 ![x, y]

@[simp] private lemma mkPt_zero (x y : ℝ) : mkPt x y 0 = x := rfl
@[simp] private lemma mkPt_one (x y : ℝ) : mkPt x y 1 = y := rfl

private lemma pt_ext {p q : Point} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma dist_eq_sqrt (p q : Point) :
    dist p q = Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma mkPt_continuousOn {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun t => mkPt (f t) (g t)) s := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  rcases Metric.continuousOn_iff.mp hf t ht (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, h1⟩
  rcases Metric.continuousOn_iff.mp hg t ht (ε / 2) (half_pos hε) with ⟨δ₂, hδ₂, h2⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx hxt => ?_⟩
  have hx1 : |f x - f t| < ε / 2 := by
    simpa [Real.dist_eq] using h1 x hx (lt_of_lt_of_le hxt (min_le_left _ _))
  have hx2 : |g x - g t| < ε / 2 := by
    simpa [Real.dist_eq] using h2 x hx (lt_of_lt_of_le hxt (min_le_right _ _))
  rw [dist_eq_sqrt, mkPt_zero, mkPt_zero, mkPt_one, mkPt_one]
  have hsq1 : (f x - f t) ^ 2 < (ε / 2) ^ 2 := by
    nlinarith [sq_abs (f x - f t), abs_nonneg (f x - f t)]
  have hsq2 : (g x - g t) ^ 2 < (ε / 2) ^ 2 := by
    nlinarith [sq_abs (g x - g t), abs_nonneg (g x - g t)]
  calc Real.sqrt ((f x - f t) ^ 2 + (g x - g t) ^ 2)
      < Real.sqrt (ε ^ 2) := by
        apply Real.sqrt_lt_sqrt (by positivity)
        nlinarith
    _ = ε := Real.sqrt_sq (le_of_lt hε)

private lemma area_expand (v : Vertices) :
    area v = (cross (v 0) (v 1) + cross (v 1) (v 2) + cross (v 2) (v 3) + cross (v 3) (v 0)) / 2 := by
  unfold area
  rw [Fin.sum_univ_four]
  rfl

private lemma perimeter_expand (v : Vertices) :
    perimeter v = dist (v 0) (v 1) + dist (v 1) (v 2) + dist (v 2) (v 3) + dist (v 3) (v 0) := by
  unfold perimeter
  rw [Fin.sum_univ_four]
  rfl

private lemma isQuadrilateral_iff (v : Vertices) :
    IsQuadrilateral v ↔
      0 < cross (v 1 - v 0) (v 2 - v 0) ∧
      0 < cross (v 1 - v 0) (v 3 - v 0) ∧
      0 < cross (v 2 - v 1) (v 3 - v 1) ∧
      0 < cross (v 2 - v 1) (v 0 - v 1) ∧
      0 < cross (v 3 - v 2) (v 0 - v 2) ∧
      0 < cross (v 3 - v 2) (v 1 - v 2) ∧
      0 < cross (v 0 - v 3) (v 1 - v 3) ∧
      0 < cross (v 0 - v 3) (v 2 - v 3) := by
  constructor
  · intro h
    refine ⟨h 0 2 (by decide) (by decide), h 0 3 (by decide) (by decide),
            h 1 3 (by decide) (by decide), h 1 0 (by decide) (by decide),
            h 2 0 (by decide) (by decide), h 2 1 (by decide) (by decide),
            h 3 1 (by decide) (by decide), h 3 2 (by decide) (by decide)⟩
  · rintro ⟨h02, h03, h13, h10, h20, h21, h31, h32⟩ i j hji hji1
    fin_cases i <;> fin_cases j <;> simp_all

-- ============================================================================
-- Section 2: Hausdorff continuity and ValidPath
-- ============================================================================

private lemma infDist_body_le {u w : Vertices} {r : ℝ}
    (hdist : ∀ i : Fin 4, dist (u i) (w i) ≤ r) {x : Point} (hx : x ∈ body u) :
    Metric.infDist x (body w) ≤ r := by
  have hx' : x ∈ convexHull ℝ (Finset.univ.image u : Set Point) := by
    simpa [body, Finset.coe_image, Finset.coe_univ, Set.image_univ] using hx
  rw [Finset.convexHull_eq] at hx'
  rcases hx' with ⟨weights, hw0, hw1, hx_eq⟩
  have hmem : ∀ p ∈ Finset.univ.image u, ∃ i : Fin 4, u i = p := by
    intro p hp; simpa using hp
  choose idx hidx using hmem
  let S := (Finset.univ.image u).attach
  let y : Point := ∑ p ∈ S, weights p.1 • w (idx p.1 p.2)
  have hsum1 : ∑ p ∈ S, weights p.1 = 1 := by
    change ∑ p ∈ (Finset.univ.image u).attach, weights p.1 = 1
    rw [Finset.sum_attach (Finset.univ.image u) weights]
    exact hw1
  have hy : y ∈ body w := by
    refine (convex_convexHull ℝ (range w)).sum_mem (fun p _ => hw0 p.1 p.2) hsum1 ?_
    intro p _
    exact subset_convexHull ℝ (range w) ⟨idx p.1 p.2, rfl⟩
  have hx_sum : x = ∑ p ∈ S, weights p.1 • u (idx p.1 p.2) := by
    rw [← hx_eq, Finset.centerMass_eq_of_sum_1 _ _ hw1]
    change ∑ p ∈ Finset.univ.image u, weights p • p =
      ∑ p ∈ (Finset.univ.image u).attach, weights p.1 • u (idx p.1 p.2)
    rw [← Finset.sum_attach (Finset.univ.image u) (fun p => weights p • p)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hidx p.1 p.2]
  calc Metric.infDist x (body w)
      ≤ dist x y := Metric.infDist_le_dist_of_mem hy
    _ = ‖∑ p ∈ S, weights p.1 • (u (idx p.1 p.2) - w (idx p.1 p.2))‖ := by
        rw [dist_eq_norm, hx_sum]
        simp only [y, ← Finset.sum_sub_distrib, ← smul_sub]
    _ ≤ ∑ p ∈ S, ‖weights p.1 • (u (idx p.1 p.2) - w (idx p.1 p.2))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ S, weights p.1 * r := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (hw0 p.1 p.2), ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (hdist (idx p.1 p.2)) (hw0 p.1 p.2)
    _ = (∑ p ∈ S, weights p.1) * r := (Finset.sum_mul _ _ _).symm
    _ = r := by rw [hsum1, one_mul]

private lemma hausdorffDist_body_le {u w : Vertices} {r : ℝ} (hr : 0 ≤ r)
    (hdist : ∀ i : Fin 4, dist (u i) (w i) ≤ r) :
    Metric.hausdorffDist (body u) (body w) ≤ r := by
  refine Metric.hausdorffDist_le_of_infDist hr ?_ ?_
  · intro x hx
    exact infDist_body_le hdist hx
  · intro y hy
    exact infDist_body_le (fun i => by rw [dist_comm]; exact hdist i) hy

private lemma shapeContinuous_of_vertex_continuous {V : ℝ → Vertices}
    (hV : ∀ i : Fin 4, ContinuousOn (fun t => V t i) (Icc 0 1)) :
    ShapeContinuous V := by
  intro t ht ε hε
  have hδ : ∀ i : Fin 4, ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, |s - t| < δ → dist (V s i) (V t i) < ε / 2 := by
    intro i
    have hcont := (Metric.continuousOn_iff.mp (hV i)) t ht (ε / 2) (half_pos hε)
    rcases hcont with ⟨δ, hδpos, hδ⟩
    exact ⟨δ, hδpos, fun s hs hst => hδ s hs (by simpa [Real.dist_eq] using hst)⟩
  choose δ hδpos hδ using hδ
  refine ⟨min (min (δ 0) (δ 1)) (min (δ 2) (δ 3)),
    lt_min (lt_min (hδpos 0) (hδpos 1)) (lt_min (hδpos 2) (hδpos 3)), fun s hs hst => ?_⟩
  have hdist : ∀ i : Fin 4, dist (V s i) (V t i) ≤ ε / 2 := by
    intro i
    have hlt : |s - t| < δ i := by
      fin_cases i
      · exact lt_of_lt_of_le hst (le_trans (min_le_left _ _) (min_le_left _ _))
      · exact lt_of_lt_of_le hst (le_trans (min_le_left _ _) (min_le_right _ _))
      · exact lt_of_lt_of_le hst (le_trans (min_le_right _ _) (min_le_left _ _))
      · exact lt_of_lt_of_le hst (le_trans (min_le_right _ _) (min_le_right _ _))
    exact le_of_lt (hδ i s hs hlt)
  linarith [hausdorffDist_body_le (le_of_lt (half_pos hε)) hdist]

private lemma continuousOn_glue {f₁ f₂ : ℝ → Point}
    (h1 : ContinuousOn f₁ (Icc 0 (1 / 2)))
    (h2 : ContinuousOn f₂ (Icc (1 / 2) 1))
    (heq : f₁ (1 / 2) = f₂ (1 / 2)) :
    ContinuousOn (fun t => if t ≤ 1 / 2 then f₁ t else f₂ t) (Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  rcases lt_trichotomy t (1 / 2) with hlt | rfl | hgt
  · rcases Metric.continuousOn_iff.mp h1 t ⟨ht.1, le_of_lt hlt⟩ ε hε with ⟨δ, hδ, h⟩
    refine ⟨min δ (1 / 2 - t), lt_min hδ (by linarith), fun s hs hst => ?_⟩
    have hst' : |s - t| < min δ (1 / 2 - t) := by simpa [Real.dist_eq] using hst
    have hs_le : s ≤ 1 / 2 := by linarith [(abs_lt.mp (lt_of_lt_of_le hst' (min_le_right _ _))).2]
    simp only [hs_le, le_of_lt hlt, ↓reduceIte]
    exact h s ⟨hs.1, hs_le⟩ (lt_of_lt_of_le hst (min_le_left _ _))
  · rcases Metric.continuousOn_iff.mp h1 (1 / 2) ⟨by norm_num, le_rfl⟩ ε hε with ⟨δ₁, hδ₁, h1'⟩
    rcases Metric.continuousOn_iff.mp h2 (1 / 2) ⟨le_rfl, by norm_num⟩ ε hε with ⟨δ₂, hδ₂, h2'⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hst => ?_⟩
    simp only [le_rfl, ↓reduceIte]
    by_cases hs_le : s ≤ 1 / 2
    · simp only [hs_le, ↓reduceIte]
      exact h1' s ⟨hs.1, hs_le⟩ (lt_of_lt_of_le hst (min_le_left _ _))
    · simp only [hs_le, ↓reduceIte, heq]
      exact h2' s ⟨le_of_not_ge hs_le, hs.2⟩ (lt_of_lt_of_le hst (min_le_right _ _))
  · rcases Metric.continuousOn_iff.mp h2 t ⟨le_of_lt hgt, ht.2⟩ ε hε with ⟨δ, hδ, h⟩
    refine ⟨min δ (t - 1 / 2), lt_min hδ (by linarith), fun s hs hst => ?_⟩
    have hst' : |s - t| < min δ (t - 1 / 2) := by simpa [Real.dist_eq] using hst
    have hs_gt : ¬ s ≤ 1 / 2 := by
      linarith [(abs_lt.mp (lt_of_lt_of_le hst' (min_le_right _ _))).1]
    have ht_gt : ¬ t ≤ 1 / 2 := not_le.mpr hgt
    simp only [hs_gt, ht_gt, ↓reduceIte]
    exact h s ⟨le_of_not_ge hs_gt, hs.2⟩ (lt_of_lt_of_le hst (min_le_left _ _))

private structure ValidPath (v w : Vertices) (A P : ℝ) where
  V : ℝ → Vertices
  cont : ∀ i : Fin 4, ContinuousOn (fun t => V t i) (Icc 0 1)
  start_eq : V 0 = v
  end_eq : V 1 = w
  quad : ∀ t ∈ Icc (0 : ℝ) 1, IsQuadrilateral (V t)
  area_eq : ∀ t ∈ Icc (0 : ℝ) 1, area (V t) = A
  perim_eq : ∀ t ∈ Icc (0 : ℝ) 1, perimeter (V t) = P

private def ValidPath.refl {v : Vertices} {A P : ℝ}
    (hq : IsQuadrilateral v) (ha : area v = A) (hp : perimeter v = P) :
    ValidPath v v A P where
  V _ := v
  cont _ := continuousOn_const
  start_eq := rfl
  end_eq := rfl
  quad _ _ := hq
  area_eq _ _ := ha
  perim_eq _ _ := hp

private def ValidPath.symm {v w : Vertices} {A P : ℝ} (p : ValidPath v w A P) :
    ValidPath w v A P where
  V t := p.V (1 - t)
  cont i := (p.cont i).comp (continuousOn_const.sub continuousOn_id) (fun t ht => by
    constructor <;> linarith [ht.1, ht.2])
  start_eq := by simp [p.end_eq]
  end_eq := by simp [p.start_eq]
  quad t ht := p.quad (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  area_eq t ht := p.area_eq (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  perim_eq t ht := p.perim_eq (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

private noncomputable def ValidPath.trans {u v w : Vertices} {A P : ℝ}
    (p : ValidPath u v A P) (q : ValidPath v w A P) :
    ValidPath u w A P where
  V t := if t ≤ 1 / 2 then p.V (2 * t) else q.V (2 * t - 1)
  cont i := by
    have h1 : ContinuousOn (fun t => p.V (2 * t) i) (Icc 0 (1 / 2)) :=
      (p.cont i).comp (continuousOn_const.mul continuousOn_id) (fun t ht => by
        constructor <;> linarith [ht.1, ht.2])
    have h2 : ContinuousOn (fun t => q.V (2 * t - 1) i) (Icc (1 / 2) 1) :=
      (q.cont i).comp ((continuousOn_const.mul continuousOn_id).sub continuousOn_const) (fun t ht => by
        constructor <;> linarith [ht.1, ht.2])
    have heq : p.V (2 * (1 / 2)) i = q.V (2 * (1 / 2) - 1) i := by
      norm_num [p.end_eq, q.start_eq]
    exact (continuousOn_glue h1 h2 heq).congr (fun t _ => by dsimp only; split_ifs <;> rfl)
  start_eq := by
    simp [p.start_eq]
  end_eq := by
    have h : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    have h2 : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    simp only [h, ↓reduceIte, h2, q.end_eq]
  quad t ht := by
    by_cases h : t ≤ 1 / 2
    · simp only [h, ↓reduceIte]
      exact p.quad (2 * t) ⟨by linarith [ht.1], by linarith⟩
    · simp only [h, ↓reduceIte]
      exact q.quad (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
  area_eq t ht := by
    by_cases h : t ≤ 1 / 2
    · simp only [h, ↓reduceIte]
      exact p.area_eq (2 * t) ⟨by linarith [ht.1], by linarith⟩
    · simp only [h, ↓reduceIte]
      exact q.area_eq (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
  perim_eq t ht := by
    by_cases h : t ≤ 1 / 2
    · simp only [h, ↓reduceIte]
      exact p.perim_eq (2 * t) ⟨by linarith [ht.1], by linarith⟩
    · simp only [h, ↓reduceIte]
      exact q.perim_eq (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩

-- ============================================================================
-- Section 3: Rigid motions and standardization
-- ============================================================================

private noncomputable def rot (θ : ℝ) (p : Point) : Point :=
  mkPt (Real.cos θ * p 0 - Real.sin θ * p 1) (Real.sin θ * p 0 + Real.cos θ * p 1)

private lemma rot_zero (p : Point) : rot 0 p = p := by
  apply pt_ext <;> simp [rot]

private lemma rot_sub (θ : ℝ) (p q : Point) : rot θ (p - q) = rot θ p - rot θ q := by
  apply pt_ext <;> simp [rot] <;> ring

private lemma cross_rot (θ : ℝ) (p q : Point) : cross (rot θ p) (rot θ q) = cross p q := by
  unfold cross rot
  simp only [mkPt_zero, mkPt_one]
  calc (Real.cos θ * p 0 - Real.sin θ * p 1) * (Real.sin θ * q 0 + Real.cos θ * q 1) -
        (Real.sin θ * p 0 + Real.cos θ * p 1) * (Real.cos θ * q 0 - Real.sin θ * q 1)
      = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (p 0 * q 1 - p 1 * q 0) := by ring
    _ = p 0 * q 1 - p 1 * q 0 := by rw [Real.sin_sq_add_cos_sq, one_mul]

private lemma dist_rot (θ : ℝ) (p q : Point) : dist (rot θ p) (rot θ q) = dist p q := by
  rw [dist_eq_sqrt, dist_eq_sqrt]
  congr 1
  unfold rot
  simp only [mkPt_zero, mkPt_one]
  have h := Real.sin_sq_add_cos_sq θ
  nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]

private lemma area_rigid (v : Vertices) (c : Point) (θ : ℝ) :
    area (fun i => rot θ (v i + c)) = area v := by
  rw [area_expand, area_expand]
  simp only [cross_rot]
  unfold cross
  simp only [PiLp.add_apply]
  ring

private lemma perimeter_rigid (v : Vertices) (c : Point) (θ : ℝ) :
    perimeter (fun i => rot θ (v i + c)) = perimeter v := by
  rw [perimeter_expand, perimeter_expand]
  simp only [dist_rot, dist_add_right]

private lemma isQuadrilateral_rigid {v : Vertices} (hq : IsQuadrilateral v) (c : Point) (θ : ℝ) :
    IsQuadrilateral (fun i => rot θ (v i + c)) := by
  intro i j hji hji1
  have hsub : rot θ (v (i + 1) + c) - rot θ (v i + c) = rot θ (v (i + 1) - v i) := by
    rw [← rot_sub]; congr 1; abel
  have hsub2 : rot θ (v j + c) - rot θ (v i + c) = rot θ (v j - v i) := by
    rw [← rot_sub]; congr 1; abel
  rw [hsub, hsub2, cross_rot]
  exact hq i j hji hji1

private noncomputable def validPath_rigid {v : Vertices} (hq : IsQuadrilateral v)
    (c : Point) (θ : ℝ) :
    ValidPath v (fun i => rot θ (v i + c)) (area v) (perimeter v) where
  V t i := rot (t * θ) (v i + t • c)
  cont i := by
    unfold rot
    apply mkPt_continuousOn
    · have : Continuous (fun t : ℝ =>
          Real.cos (t * θ) * (v i 0 + t * c 0) - Real.sin (t * θ) * (v i 1 + t * c 1)) := by
        fun_prop
      simpa using this.continuousOn
    · have : Continuous (fun t : ℝ =>
          Real.sin (t * θ) * (v i 0 + t * c 0) + Real.cos (t * θ) * (v i 1 + t * c 1)) := by
        fun_prop
      simpa using this.continuousOn
  start_eq := by ext i; simp [rot_zero]
  end_eq := by ext i; simp
  quad t _ := isQuadrilateral_rigid hq (t • c) (t * θ)
  area_eq t _ := area_rigid v (t • c) (t * θ)
  perim_eq t _ := perimeter_rigid v (t • c) (t * θ)

-- Standard quadrilateral parameterized by (d, A, u₁, u₃, c)
private noncomputable def stdQuad (d A u₁ u₃ c : ℝ) : Vertices
  | 0 => mkPt 0 0
  | 1 => mkPt (u₁ * d) (-((1 + c) * A / d))
  | 2 => mkPt d 0
  | 3 => mkPt (u₃ * d) ((1 - c) * A / d)

private lemma area_stdQuad {d A u₁ u₃ c : ℝ} (hd : d ≠ 0) :
    area (stdQuad d A u₁ u₃ c) = A := by
  rw [area_expand]
  unfold stdQuad cross
  simp only [mkPt_zero, mkPt_one]
  field_simp
  ring

private lemma isQuadrilateral_stdQuad {d A u₁ u₃ c : ℝ}
    (hd : 0 < d) (hA : 0 < A) (hc1 : -1 < c) (hc2 : c < 1)
    (h0 : 0 < (1 - c) * u₁ + (1 + c) * u₃)
    (h1 : (1 - c) * u₁ + (1 + c) * u₃ < 2) :
    IsQuadrilateral (stdQuad d A u₁ u₃ c) := by
  rw [isQuadrilateral_iff]
  unfold stdQuad cross
  simp only [PiLp.sub_apply, mkPt_zero, mkPt_one]
  have hd0 : d ≠ 0 := ne_of_gt hd
  have h1c : 0 < 1 + c := by linarith
  have h2c : 0 < 1 - c := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (u₁ * d - 0) * (0 - 0) - (-((1 + c) * A / d) - 0) * (d - 0) = (1 + c) * A := by
      field_simp; ring
    rw [this]; positivity
  · have : (u₁ * d - 0) * ((1 - c) * A / d - 0) - (-((1 + c) * A / d) - 0) * (u₃ * d - 0) =
        ((1 - c) * u₁ + (1 + c) * u₃) * A := by field_simp; ring
    rw [this]; positivity
  · have : (d - u₁ * d) * ((1 - c) * A / d - -((1 + c) * A / d)) -
        (0 - -((1 + c) * A / d)) * (u₃ * d - u₁ * d) =
        (2 - ((1 - c) * u₁ + (1 + c) * u₃)) * A := by field_simp; ring
    rw [this]; nlinarith
  · have : (d - u₁ * d) * (0 - -((1 + c) * A / d)) - (0 - -((1 + c) * A / d)) * (0 - u₁ * d) =
        (1 + c) * A := by field_simp; ring
    rw [this]; positivity
  · have : (u₃ * d - d) * (0 - 0) - ((1 - c) * A / d - 0) * (0 - d) = (1 - c) * A := by
      field_simp; ring
    rw [this]; positivity
  · have : (u₃ * d - d) * (-((1 + c) * A / d) - 0) - ((1 - c) * A / d - 0) * (u₁ * d - d) =
        (2 - ((1 - c) * u₁ + (1 + c) * u₃)) * A := by field_simp; ring
    rw [this]; nlinarith
  · have : (0 - u₃ * d) * (-((1 + c) * A / d) - (1 - c) * A / d) -
        (0 - (1 - c) * A / d) * (u₁ * d - u₃ * d) =
        ((1 - c) * u₁ + (1 + c) * u₃) * A := by field_simp; ring
    rw [this]; positivity
  · have : (0 - u₃ * d) * (0 - (1 - c) * A / d) - (0 - (1 - c) * A / d) * (d - u₃ * d) =
        (1 - c) * A := by field_simp; ring
    rw [this]; positivity

private lemma perimeter_stdQuad (d A u₁ u₃ c : ℝ) :
    perimeter (stdQuad d A u₁ u₃ c) =
      Real.sqrt (u₁ ^ 2 * d ^ 2 + ((1 + c) * A / d) ^ 2) +
      Real.sqrt ((1 - u₁) ^ 2 * d ^ 2 + ((1 + c) * A / d) ^ 2) +
      Real.sqrt ((1 - u₃) ^ 2 * d ^ 2 + ((1 - c) * A / d) ^ 2) +
      Real.sqrt (u₃ ^ 2 * d ^ 2 + ((1 - c) * A / d) ^ 2) := by
  rw [perimeter_expand]
  unfold stdQuad
  simp only [dist_eq_sqrt, mkPt_zero, mkPt_one]
  congr 1; congr 1; congr 1
  · congr 1; ring
  · congr 1; ring
  · congr 1; ring
  · congr 1; ring

private lemma validPath_to_std {v : Vertices} (hq : IsQuadrilateral v) :
    ∃ d u₁ u₃ c : ℝ,
      0 < d ∧ 0 < area v ∧ -1 < c ∧ c < 1 ∧
      0 < (1 - c) * u₁ + (1 + c) * u₃ ∧
      (1 - c) * u₁ + (1 + c) * u₃ < 2 ∧
      Nonempty (ValidPath v (stdQuad d (area v) u₁ u₃ c) (area v) (perimeter v)) := by
  let p := v 2 - v 0
  have hp_ne : p ≠ 0 := by
    intro h0
    have hcr := hq 0 2 (by decide) (by decide)
    change 0 < cross (v 1 - v 0) p at hcr
    rw [h0] at hcr
    simp [cross] at hcr
  let z : ℂ := ⟨p 0, p 1⟩
  have hz_ne : z ≠ 0 := by
    intro h0
    apply hp_ne
    apply pt_ext
    · simpa [z] using congr_arg Complex.re h0
    · simpa [z] using congr_arg Complex.im h0
  let d : ℝ := ‖z‖
  have hd : 0 < d := norm_pos_iff.mpr hz_ne
  have hd_sq : d ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    simp [d, z, Complex.normSq_apply, Complex.sq_norm]
    ring
  let θ : ℝ := -Complex.arg z
  let w : Vertices := fun i => rot θ (v i + (-v 0))
  have hp_path : ValidPath v w (area v) (perimeter v) := validPath_rigid hq (-v 0) θ
  have hwq : IsQuadrilateral w := isQuadrilateral_rigid hq (-v 0) θ
  have hwa : area w = area v := area_rigid v (-v 0) θ
  have hw0 : w 0 = mkPt 0 0 := by
    apply pt_ext <;> simp [w, rot]
  have hw2 : w 2 = mkPt d 0 := by
    have hcos : Real.cos (Complex.arg z) = p 0 / d := by
      simpa [z, d] using Complex.cos_arg hz_ne
    have hsin : Real.sin (Complex.arg z) = p 1 / d := by
      simpa [z, d] using Complex.sin_arg z
    apply pt_ext
    · simp only [w, rot, θ, Real.cos_neg, Real.sin_neg, mkPt_zero]
      have hsub0 : (v 2 + -v 0) 0 = p 0 := by simp [p]; ring
      have hsub1 : (v 2 + -v 0) 1 = p 1 := by simp [p]; ring
      rw [hsub0, hsub1, hcos, hsin]
      have hd0 : d ≠ 0 := ne_of_gt hd
      field_simp
      linarith [hd_sq]
    · simp only [w, rot, θ, Real.cos_neg, Real.sin_neg, mkPt_one]
      have hsub0 : (v 2 + -v 0) 0 = p 0 := by simp [p]; ring
      have hsub1 : (v 2 + -v 0) 1 = p 1 := by simp [p]; ring
      rw [hsub0, hsub1, hcos, hsin]
      have hd0 : d ≠ 0 := ne_of_gt hd
      field_simp
      ring
  have hy1 : 0 < -w 1 1 := by
    have hcr : 0 < cross (w 1 - w 0) (w 2 - w 0) := hwq 0 2 (by decide) (by decide)
    rw [hw0, hw2] at hcr
    unfold cross at hcr
    simp only [PiLp.sub_apply, mkPt_zero, mkPt_one] at hcr
    nlinarith
  have hy3 : 0 < w 3 1 := by
    have hcr : 0 < cross (w 3 - w 2) (w 0 - w 2) := hwq 2 0 (by decide) (by decide)
    rw [hw0, hw2] at hcr
    unfold cross at hcr
    simp only [PiLp.sub_apply, mkPt_zero, mkPt_one] at hcr
    nlinarith
  have hA_eq : area v = d * (-w 1 1 + w 3 1) / 2 := by
    rw [← hwa, area_expand, hw0, hw2]
    unfold cross
    simp only [mkPt_zero, mkPt_one]
    ring
  have hA_pos : 0 < area v := by
    rw [hA_eq]; positivity
  let y₁ := -w 1 1
  let y₃ := w 3 1
  let u₁ := w 1 0 / d
  let u₃ := w 3 0 / d
  let c := (y₁ - y₃) / (y₁ + y₃)
  have hy_sum : 0 < y₁ + y₃ := by linarith
  have hc1 : -1 < c := by
    dsimp [c]; rw [lt_div_iff₀ hy_sum]; linarith
  have hc2 : c < 1 := by
    dsimp [c]; rw [div_lt_iff₀ hy_sum]; linarith
  have hcr03 : 0 < w 1 0 * y₃ + y₁ * w 3 0 := by
    have hcr : 0 < cross (w 1 - w 0) (w 3 - w 0) := hwq 0 3 (by decide) (by decide)
    rw [hw0] at hcr
    unfold cross at hcr
    simp only [PiLp.sub_apply, mkPt_zero, mkPt_one] at hcr
    dsimp [y₁, y₃]
    nlinarith
  have hcr21 : w 1 0 * y₃ + y₁ * w 3 0 < d * (y₁ + y₃) := by
    have hcr : 0 < cross (w 3 - w 2) (w 1 - w 2) := hwq 2 1 (by decide) (by decide)
    rw [hw2] at hcr
    unfold cross at hcr
    simp only [PiLp.sub_apply, mkPt_zero, mkPt_one] at hcr
    dsimp [y₁, y₃]
    nlinarith
  have hcomb_eq : (1 - c) * u₁ + (1 + c) * u₃ = 2 * (w 1 0 * y₃ + y₁ * w 3 0) / (d * (y₁ + y₃)) := by
    dsimp [c, u₁, u₃]
    have hd0 : d ≠ 0 := ne_of_gt hd
    have hys0 : y₁ + y₃ ≠ 0 := ne_of_gt hy_sum
    field_simp
    ring
  have hcomb0 : 0 < (1 - c) * u₁ + (1 + c) * u₃ := by
    rw [hcomb_eq]; positivity
  have hcomb1 : (1 - c) * u₁ + (1 + c) * u₃ < 2 := by
    rw [hcomb_eq, div_lt_iff₀ (by positivity)]
    linarith
  have hw_eq : w = stdQuad d (area v) u₁ u₃ c := by
    funext i
    fin_cases i
    · exact hw0
    · apply pt_ext
      · simp [stdQuad, u₁, ne_of_gt hd]
      · simp only [stdQuad, mkPt_one]
        rw [hA_eq]
        dsimp [c, y₁, y₃]
        have hd0 : d ≠ 0 := ne_of_gt hd
        have hys0 : -w 1 1 + w 3 1 ≠ 0 := ne_of_gt hy_sum
        field_simp
        ring
    · exact hw2
    · apply pt_ext
      · simp [stdQuad, u₃, ne_of_gt hd]
      · simp only [stdQuad, mkPt_one]
        rw [hA_eq]
        dsimp [c, y₁, y₃]
        have hd0 : d ≠ 0 := ne_of_gt hd
        have hys0 : -w 1 1 + w 3 1 ≠ 0 := ne_of_gt hy_sum
        field_simp
        ring
  refine ⟨d, u₁, u₃, c, hd, hA_pos, hc1, hc2, hcomb0, hcomb1, ⟨?_⟩⟩
  rw [← hw_eq]
  exact hp_path

-- ============================================================================
-- Section 4: Minkowski inequalities, strict convexity, and implicit path lemma
-- ============================================================================

private lemma minkowski_le (x₁ x₂ y₁ y₂ t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt (((1 - t) * x₁ + t * x₂) ^ 2 + ((1 - t) * y₁ + t * y₂) ^ 2) ≤
      (1 - t) * Real.sqrt (x₁ ^ 2 + y₁ ^ 2) + t * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
  have h1 : 0 ≤ Real.sqrt (x₁ ^ 2 + y₁ ^ 2) := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := Real.sqrt_nonneg _
  have hrhs : 0 ≤ (1 - t) * Real.sqrt (x₁ ^ 2 + y₁ ^ 2) + t * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
    nlinarith
  rw [Real.sqrt_le_left hrhs]
  have hcs : x₁ * x₂ + y₁ * y₂ ≤ Real.sqrt (x₁ ^ 2 + y₁ ^ 2) * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁)]
  have hsq1 : Real.sqrt (x₁ ^ 2 + y₁ ^ 2) ^ 2 = x₁ ^ 2 + y₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt (x₂ ^ 2 + y₂ ^ 2) ^ 2 = x₂ ^ 2 + y₂ ^ 2 := Real.sq_sqrt (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr ht1) ht0]

private lemma minkowski_strict (x₁ x₂ y₁ y₂ t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hne : x₁ * y₂ ≠ x₂ * y₁) :
    Real.sqrt (((1 - t) * x₁ + t * x₂) ^ 2 + ((1 - t) * y₁ + t * y₂) ^ 2) <
      (1 - t) * Real.sqrt (x₁ ^ 2 + y₁ ^ 2) + t * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
  have h1 : 0 ≤ Real.sqrt (x₁ ^ 2 + y₁ ^ 2) := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := Real.sqrt_nonneg _
  have hrhs : 0 ≤ (1 - t) * Real.sqrt (x₁ ^ 2 + y₁ ^ 2) + t * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
    nlinarith
  rw [Real.sqrt_lt' (by
    by_contra hle
    push Not at hle
    have h0 : (1 - t) * Real.sqrt (x₁ ^ 2 + y₁ ^ 2) + t * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) = 0 :=
      le_antisymm hle hrhs
    have hs1 : Real.sqrt (x₁ ^ 2 + y₁ ^ 2) = 0 := by nlinarith
    have hxy1 : x₁ ^ 2 + y₁ ^ 2 = 0 := by
      have := congr_arg (· ^ 2) hs1
      rw [Real.sq_sqrt (by positivity)] at this
      linarith
    have hx1 : x₁ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg y₁]
    have hy1 : y₁ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg y₁]
    exact hne (by simp [hx1, hy1]))]
  have hcs : x₁ * x₂ + y₁ * y₂ < Real.sqrt (x₁ ^ 2 + y₁ ^ 2) * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hpos : 0 < (x₁ * y₂ - x₂ * y₁) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hlt : (x₁ * x₂ + y₁ * y₂) ^ 2 < (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) := by nlinarith
    by_cases hneg : x₁ * x₂ + y₁ * y₂ < 0
    · exact lt_of_lt_of_le hneg (Real.sqrt_nonneg _)
    · push Not at hneg
      rw [← Real.sqrt_sq hneg]
      exact Real.sqrt_lt_sqrt (by positivity) hlt
  have hsq1 : Real.sqrt (x₁ ^ 2 + y₁ ^ 2) ^ 2 = x₁ ^ 2 + y₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt (x₂ ^ 2 + y₂ ^ 2) ^ 2 = x₂ ^ 2 + y₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hprod : 0 < (1 - t) * t := by nlinarith
  nlinarith

private lemma strictConvexOn_sqrt_exp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    StrictConvexOn ℝ univ (fun s => Real.sqrt (a * Real.exp (2 * s) + b * Real.exp (-2 * s))) := by
  refine ⟨convex_univ, fun s₁ _ s₂ _ hne α β hα hβ hαβ => ?_⟩
  have hβ_eq : β = 1 - α := by linarith
  subst hβ_eq
  have hα_lt : α < 1 := by linarith
  have hexp_x : Real.sqrt a * Real.exp (α * s₁ + (1 - α) * s₂) ≤
      α * (Real.sqrt a * Real.exp s₁) + (1 - α) * (Real.sqrt a * Real.exp s₂) := by
    have hconv := convexOn_exp.2 (mem_univ s₁) (mem_univ s₂) (le_of_lt hα) (le_of_lt hβ) hαβ
    simp only [smul_eq_mul] at hconv
    have hsqa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
    nlinarith
  have hexp_y : Real.sqrt b * Real.exp (-(α * s₁ + (1 - α) * s₂)) <
      α * (Real.sqrt b * Real.exp (-s₁)) + (1 - α) * (Real.sqrt b * Real.exp (-s₂)) := by
    have hconv := strictConvexOn_exp.2 (mem_univ (-s₁)) (mem_univ (-s₂)) (fun h => hne (neg_inj.mp h)) hα hβ hαβ
    simp only [smul_eq_mul] at hconv
    have harg : α * (-s₁) + (1 - α) * (-s₂) = -(α * s₁ + (1 - α) * s₂) := by ring
    rw [harg] at hconv
    have hsqb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    nlinarith
  have hsq_eq : ∀ s : ℝ, a * Real.exp (2 * s) + b * Real.exp (-2 * s) =
      (Real.sqrt a * Real.exp s) ^ 2 + (Real.sqrt b * Real.exp (-s)) ^ 2 := by
    intro s
    rw [mul_pow, mul_pow, Real.sq_sqrt ha, Real.sq_sqrt (le_of_lt hb),
      ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    ring_nf
  simp only [smul_eq_mul]
  rw [hsq_eq, hsq_eq, hsq_eq]
  have hx0 : 0 ≤ Real.sqrt a * Real.exp (α * s₁ + (1 - α) * s₂) := by positivity
  have hy0 : 0 < Real.sqrt b * Real.exp (-(α * s₁ + (1 - α) * s₂)) := by positivity
  have hstep1 : Real.sqrt ((Real.sqrt a * Real.exp (α * s₁ + (1 - α) * s₂)) ^ 2 +
      (Real.sqrt b * Real.exp (-(α * s₁ + (1 - α) * s₂))) ^ 2) <
      Real.sqrt ((α * (Real.sqrt a * Real.exp s₁) + (1 - α) * (Real.sqrt a * Real.exp s₂)) ^ 2 +
      (α * (Real.sqrt b * Real.exp (-s₁)) + (1 - α) * (Real.sqrt b * Real.exp (-s₂))) ^ 2) := by
    apply Real.sqrt_lt_sqrt (by positivity)
    nlinarith
  have hstep2 := minkowski_le (Real.sqrt a * Real.exp s₁) (Real.sqrt a * Real.exp s₂)
    (Real.sqrt b * Real.exp (-s₁)) (Real.sqrt b * Real.exp (-s₂)) (1 - α)
    (le_of_lt hβ) (by linarith)
  have h1α : 1 - (1 - α) = α := by ring
  rw [h1α] at hstep2
  exact lt_of_lt_of_le hstep1 hstep2

private lemma strictConvex_le_max {f : ℝ → ℝ} (hf : StrictConvexOn ℝ univ f)
    {a b x : ℝ} (hax : a < x) (hxb : x < b) :
    f x < max (f a) (f b) := by
  let t := (x - a) / (b - a)
  have hba : 0 < b - a := by linarith
  have ht0 : 0 < t := div_pos (by linarith) hba
  have ht1 : 0 < 1 - t := by
    dsimp [t]; rw [sub_pos, div_lt_one hba]; linarith
  have hx : (1 - t) * a + t * b = x := by
    dsimp [t]; field_simp; ring
  have hconv := hf.2 (mem_univ a) (mem_univ b) (by linarith) ht1 ht0 (by ring)
  simp only [smul_eq_mul, hx] at hconv
  have hle1 : f a ≤ max (f a) (f b) := le_max_left _ _
  have hle2 : f b ≤ max (f a) (f b) := le_max_right _ _
  nlinarith

private lemma implicit_path_upper {F : ℝ → ℝ → ℝ} {s₀ P M : ℝ}
    (hcont_s : ∀ τ ∈ Icc (0 : ℝ) 1, Continuous (fun s => F s τ))
    (hcont_τ : ∀ s : ℝ, ContinuousOn (fun τ => F s τ) (Icc 0 1))
    (hconv : ∀ τ ∈ Icc (0 : ℝ) 1, StrictConvexOn ℝ univ (fun s => F s τ))
    (hM_ge : s₀ ≤ M)
    (hM_gt : ∀ τ ∈ Icc (0 : ℝ) 1, P < F M τ)
    (h0 : F s₀ 0 = P)
    (hgt0 : ∀ s > s₀, P < F s 0)
    (hdec : ∀ τ ∈ Ioc (0 : ℝ) 1, F s₀ τ < P) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Icc 0 1) ∧ r 0 = s₀ ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, F (r τ) τ = P := by
  let S : ℝ → Set ℝ := fun τ => {s : ℝ | F s τ ≤ P}
  let r : ℝ → ℝ := fun τ => sSup (S τ)
  have hmem0 : ∀ τ ∈ Icc (0 : ℝ) 1, s₀ ∈ S τ := by
    intro τ hτ
    change F s₀ τ ≤ P
    by_cases hτ0 : τ = 0
    · rw [hτ0, h0]
    · exact le_of_lt (hdec τ ⟨lt_of_le_of_ne hτ.1 (Ne.symm hτ0), hτ.2⟩)
  have hbdd : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ S τ, s ≤ M := by
    intro τ hτ s hs
    by_contra hgt
    push Not at hgt
    have hM_ne : s₀ < M := by
      rcases eq_or_lt_of_le hM_ge with rfl | hlt
      · have h0τ : F s₀ τ ≤ P := hmem0 τ hτ
        linarith [hM_gt τ hτ]
      · exact hlt
    have hlt := strictConvex_le_max (hconv τ hτ) hM_ne hgt
    have hmax : max (F s₀ τ) (F s τ) ≤ P := max_le (hmem0 τ hτ) hs
    linarith [hM_gt τ hτ]
  have hr_ge : ∀ τ ∈ Icc (0 : ℝ) 1, s₀ ≤ r τ := fun τ hτ =>
    le_csSup ⟨M, hbdd τ hτ⟩ (hmem0 τ hτ)
  have hr_mem : ∀ τ ∈ Icc (0 : ℝ) 1, F (r τ) τ ≤ P := by
    intro τ hτ
    have hclosed : IsClosed (S τ) := isClosed_le (hcont_s τ hτ) continuous_const
    exact hclosed.csSup_mem ⟨s₀, hmem0 τ hτ⟩ ⟨M, hbdd τ hτ⟩
  have hr_eq : ∀ τ ∈ Icc (0 : ℝ) 1, F (r τ) τ = P := by
    intro τ hτ
    apply le_antisymm (hr_mem τ hτ)
    by_contra hlt
    push Not at hlt
    have hopen : IsOpen {s : ℝ | F s τ < P} := isOpen_lt (hcont_s τ hτ) continuous_const
    rcases Metric.isOpen_iff.mp hopen (r τ) hlt with ⟨δ, hδ, hball⟩
    have hmem : r τ + δ / 2 ∈ S τ := by
      have hlt' : F (r τ + δ / 2) τ < P := hball (by
        rw [Metric.mem_ball, Real.dist_eq]
        simp only [add_sub_cancel_left, abs_of_pos (half_pos hδ)]
        linarith)
      exact le_of_lt hlt'
    have hle := le_csSup ⟨M, hbdd τ hτ⟩ hmem
    linarith
  have hr0 : r 0 = s₀ := by
    apply le_antisymm _ (hr_ge 0 ⟨le_rfl, by norm_num⟩)
    by_contra hgt
    push Not at hgt
    linarith [hgt0 (r 0) hgt, hr_eq 0 ⟨le_rfl, by norm_num⟩]
  refine ⟨r, ?_, hr0, hr_eq⟩
  rw [Metric.continuousOn_iff]
  intro τ hτ ε hε
  -- Upper bound: r τ' < r τ + ε
  let r_hi := r τ + ε / 2
  have hhi_gt : P < F r_hi τ := by
    by_contra hle
    push Not at hle
    have hle' : r_hi ≤ r τ := le_csSup ⟨M, hbdd τ hτ⟩ hle
    dsimp only [r_hi] at hle'
    linarith
  rcases Metric.continuousOn_iff.mp (hcont_τ r_hi) τ hτ (F r_hi τ - P) (by linarith) with
    ⟨δ₁, hδ₁, h1⟩
  -- Lower bound: r τ' > r τ - ε
  have hlow : ∃ δ₂ > 0, ∀ τ' ∈ Icc (0 : ℝ) 1, dist τ' τ < δ₂ → r τ - ε < r τ' := by
    by_cases hτ0 : τ = 0
    · subst hτ0
      refine ⟨1, by norm_num, fun τ' hτ' _ => ?_⟩
      linarith [hr_ge τ' hτ', hr0]
    · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ.1 (Ne.symm hτ0)
      have hs0_lt : s₀ < r τ := by
        rcases eq_or_lt_of_le (hr_ge τ hτ) with heq | hlt
        · exfalso
          have h1' := hdec τ ⟨hτ_pos, hτ.2⟩
          have h2' := hr_eq τ hτ
          rw [← heq] at h2'
          linarith
        · exact hlt
      let r_lo := (max s₀ (r τ - ε) + r τ) / 2
      have hs0_rlo : s₀ < r_lo := by
        dsimp [r_lo]; linarith [le_max_left s₀ (r τ - ε)]
      have hrlo_lt : r_lo < r τ := by
        dsimp [r_lo]; linarith [max_lt hs0_lt (by linarith : r τ - ε < r τ)]
      have hrlo_gt : r τ - ε < r_lo := by
        dsimp [r_lo]; linarith [le_max_right s₀ (r τ - ε)]
      have hlo_lt : F r_lo τ < P := by
        have hlt := strictConvex_le_max (hconv τ hτ) hs0_rlo hrlo_lt
        have hmax : max (F s₀ τ) (F (r τ) τ) = P := by
          rw [hr_eq τ hτ]; exact max_eq_right (le_of_lt (hdec τ ⟨hτ_pos, hτ.2⟩))
        linarith
      rcases Metric.continuousOn_iff.mp (hcont_τ r_lo) τ hτ (P - F r_lo τ) (by linarith) with
        ⟨δ₂, hδ₂, h2⟩
      refine ⟨δ₂, hδ₂, fun τ' hτ' hdist => ?_⟩
      have hlt' : F r_lo τ' < P := by
        have := h2 τ' hτ' hdist
        rw [Real.dist_eq] at this
        linarith [(abs_lt.mp this).2]
      have hle' : r_lo ≤ r τ' := le_csSup ⟨M, hbdd τ' hτ'⟩ (le_of_lt hlt')
      linarith
  rcases hlow with ⟨δ₂, hδ₂, h2⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ' hτ' hdist => ?_⟩
  have hlo' : r τ - ε < r τ' := h2 τ' hτ' (lt_of_lt_of_le hdist (min_le_right _ _))
  have hhi_gt' : P < F r_hi τ' := by
    have := h1 τ' hτ' (lt_of_lt_of_le hdist (min_le_left _ _))
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).1]
  have hhi' : r τ' ≤ r_hi := by
    refine csSup_le ⟨s₀, hmem0 τ' hτ'⟩ fun s hs => ?_
    by_contra hgt
    push Not at hgt
    have hs0_hi : s₀ < r_hi := by dsimp only [r_hi]; linarith [hr_ge τ hτ]
    have hlt := strictConvex_le_max (hconv τ' hτ') hs0_hi hgt
    have hmax : max (F s₀ τ') (F s τ') ≤ P := max_le (hmem0 τ' hτ') hs
    linarith
  rw [Real.dist_eq, abs_lt]
  dsimp only [r_hi] at hhi'
  constructor <;> linarith

private lemma implicit_path_of_strictConvex {F : ℝ → ℝ → ℝ} {s₀ P M_lo M_hi : ℝ}
    (hcont_s : ∀ τ ∈ Icc (0 : ℝ) 1, Continuous (fun s => F s τ))
    (hcont_τ : ∀ s : ℝ, ContinuousOn (fun τ => F s τ) (Icc 0 1))
    (hconv : ∀ τ ∈ Icc (0 : ℝ) 1, StrictConvexOn ℝ univ (fun s => F s τ))
    (hM_hi_ge : s₀ ≤ M_hi) (hM_hi_gt : ∀ τ ∈ Icc (0 : ℝ) 1, P < F M_hi τ)
    (hM_lo_le : M_lo ≤ s₀) (hM_lo_gt : ∀ τ ∈ Icc (0 : ℝ) 1, P < F M_lo τ)
    (h0 : F s₀ 0 = P)
    (hdec : ∀ τ ∈ Ioc (0 : ℝ) 1, F s₀ τ < P) :
    ∃ r : ℝ → ℝ, ContinuousOn r (Icc 0 1) ∧ r 0 = s₀ ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, F (r τ) τ = P := by
  by_cases hgt : ∀ s > s₀, P < F s 0
  · exact implicit_path_upper hcont_s hcont_τ hconv hM_hi_ge hM_hi_gt h0 hgt hdec
  · push Not at hgt
    rcases hgt with ⟨s₁, hs₁_gt, hs₁_le⟩
    have hgt_neg : ∀ s > -s₀, P < F (-s) 0 := by
      intro s hs
      have hlt : -s < s₀ := by linarith
      by_contra hle
      push Not at hle
      have hconv0 := strictConvex_le_max (hconv 0 ⟨le_rfl, by norm_num⟩) hlt hs₁_gt
      have hmax : max (F (-s) 0) (F s₁ 0) ≤ P := max_le hle hs₁_le
      linarith
    have hconv_neg : ∀ τ ∈ Icc (0 : ℝ) 1, StrictConvexOn ℝ univ (fun s => F (-s) τ) := by
      intro τ hτ
      refine ⟨convex_univ, fun a _ b _ hne α β hα hβ hαβ => ?_⟩
      have h := (hconv τ hτ).2 (mem_univ (-a)) (mem_univ (-b)) (fun h => hne (neg_inj.mp h)) hα hβ hαβ
      simp only [smul_eq_mul] at h ⊢
      have harg : -(α * a + β * b) = α * (-a) + β * (-b) := by ring
      rw [harg]
      exact h
    rcases implicit_path_upper
      (fun τ hτ => (hcont_s τ hτ).comp continuous_neg)
      (fun s => hcont_τ (-s))
      hconv_neg
      (show -s₀ ≤ -M_lo by linarith)
      (fun τ hτ => by simpa using hM_lo_gt τ hτ)
      (by simpa using h0)
      hgt_neg
      (fun τ hτ => by simpa using hdec τ hτ) with ⟨r, hrc, hr0, hreq⟩
    exact ⟨fun τ => -r τ, hrc.neg, by simp [hr0], fun τ hτ => by simpa using hreq τ hτ⟩

-- ============================================================================
-- Section 5: Stage 1 (Quad -> Kite) and Stage 2 (Kite -> Rhombus)
-- ============================================================================

private lemma validPath_quad_to_kite {d A u₁ u₃ c : ℝ}
    (hd : 0 < d) (hA : 0 < A) (hc1 : -1 < c) (hc2 : c < 1)
    (hcomb0 : 0 < (1 - c) * u₁ + (1 + c) * u₃)
    (hcomb1 : (1 - c) * u₁ + (1 + c) * u₃ < 2) :
    ∃ d' > 0, Nonempty (ValidPath (stdQuad d A u₁ u₃ c) (stdQuad d' A (1 / 2) (1 / 2) c)
      A (perimeter (stdQuad d A u₁ u₃ c))) := by
  let P := perimeter (stdQuad d A u₁ u₃ c)
  by_cases hkite : u₁ = 1 / 2 ∧ u₃ = 1 / 2
  · rcases hkite with ⟨rfl, rfl⟩
    exact ⟨d, hd, ⟨ValidPath.refl (isQuadrilateral_stdQuad hd hA hc1 hc2 hcomb0 hcomb1)
      (area_stdQuad (ne_of_gt hd)) rfl⟩⟩
  · let U₁ : ℝ → ℝ := fun τ => (1 - τ) * u₁ + τ / 2
    let U₃ : ℝ → ℝ := fun τ => (1 - τ) * u₃ + τ / 2
    let F : ℝ → ℝ → ℝ := fun s τ => perimeter (stdQuad (Real.exp s) A (U₁ τ) (U₃ τ) c)
    let s₀ := Real.log d
    have hF_eq : ∀ s τ, F s τ =
        Real.sqrt (U₁ τ ^ 2 * Real.exp (2 * s) + ((1 + c) * A) ^ 2 * Real.exp (-2 * s)) +
        Real.sqrt ((1 - U₁ τ) ^ 2 * Real.exp (2 * s) + ((1 + c) * A) ^ 2 * Real.exp (-2 * s)) +
        Real.sqrt ((1 - U₃ τ) ^ 2 * Real.exp (2 * s) + ((1 - c) * A) ^ 2 * Real.exp (-2 * s)) +
        Real.sqrt (U₃ τ ^ 2 * Real.exp (2 * s) + ((1 - c) * A) ^ 2 * Real.exp (-2 * s)) := by
      intro s τ
      dsimp [F]
      rw [perimeter_stdQuad]
      have h1 : Real.exp s ^ 2 = Real.exp (2 * s) := by rw [← Real.exp_nat_mul]; ring_nf
      have h2 : ∀ y : ℝ, (y / Real.exp s) ^ 2 = y ^ 2 * Real.exp (-2 * s) := by
        intro y
        rw [div_pow, h1, div_eq_mul_inv, ← Real.exp_neg]
        ring_nf
      rw [h1, h2, h2]
    have hcont_s : ∀ τ ∈ Icc (0 : ℝ) 1, Continuous (fun s => F s τ) := by
      intro τ _
      simp_rw [hF_eq]
      fun_prop
    have hcont_τ : ∀ s : ℝ, ContinuousOn (fun τ => F s τ) (Icc 0 1) := by
      intro s
      have hc : Continuous (fun τ => F s τ) := by
        simp_rw [hF_eq]
        dsimp [U₁, U₃]
        fun_prop
      exact hc.continuousOn
    have hconv : ∀ τ ∈ Icc (0 : ℝ) 1, StrictConvexOn ℝ univ (fun s => F s τ) := by
      intro τ _
      have h1 := strictConvexOn_sqrt_exp (a := U₁ τ ^ 2) (b := ((1 + c) * A) ^ 2)
        (sq_nonneg _) (by nlinarith [sq_pos_of_pos (show 0 < (1 + c) * A by nlinarith)])
      have h2 := strictConvexOn_sqrt_exp (a := (1 - U₁ τ) ^ 2) (b := ((1 + c) * A) ^ 2)
        (sq_nonneg _) (by nlinarith [sq_pos_of_pos (show 0 < (1 + c) * A by nlinarith)])
      have h3 := strictConvexOn_sqrt_exp (a := (1 - U₃ τ) ^ 2) (b := ((1 - c) * A) ^ 2)
        (sq_nonneg _) (by nlinarith [sq_pos_of_pos (show 0 < (1 - c) * A by nlinarith)])
      have h4 := strictConvexOn_sqrt_exp (a := U₃ τ ^ 2) (b := ((1 - c) * A) ^ 2)
        (sq_nonneg _) (by nlinarith [sq_pos_of_pos (show 0 < (1 - c) * A by nlinarith)])
      have hsum := ((h1.add h2).add h3).add h4
      refine ⟨convex_univ, fun a _ b _ hne α β hα hβ hαβ => ?_⟩
      simpa [hF_eq] using hsum.2 (mem_univ a) (mem_univ b) hne hα hβ hαβ
    have hP_pos : 0 < P := by
      dsimp [P]; rw [perimeter_stdQuad]
      have h1c : 0 < 1 + c := by linarith
      have h1 : 0 < Real.sqrt (u₁ ^ 2 * d ^ 2 + ((1 + c) * A / d) ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      have h2 : 0 ≤ Real.sqrt ((1 - u₁) ^ 2 * d ^ 2 + ((1 + c) * A / d) ^ 2) := Real.sqrt_nonneg _
      have h3 : 0 ≤ Real.sqrt ((1 - u₃) ^ 2 * d ^ 2 + ((1 - c) * A / d) ^ 2) := Real.sqrt_nonneg _
      have h4 : 0 ≤ Real.sqrt (u₃ ^ 2 * d ^ 2 + ((1 - c) * A / d) ^ 2) := Real.sqrt_nonneg _
      linarith
    have hM_hi : ∀ τ ∈ Icc (0 : ℝ) 1, P < F (max s₀ (Real.log P + 1)) τ := by
      intro τ _
      rw [hF_eq]
      let s := max s₀ (Real.log P + 1)
      have hs : Real.log P + 1 ≤ s := le_max_right _ _
      have hexp : P < Real.exp s := by
        calc P = Real.exp (Real.log P) := (Real.exp_log hP_pos).symm
          _ < Real.exp (Real.log P + 1) := Real.exp_lt_exp.mpr (by linarith)
          _ ≤ Real.exp s := Real.exp_le_exp.mpr hs
      have h1 : |U₁ τ| * Real.exp s ≤ Real.sqrt (U₁ τ ^ 2 * Real.exp (2 * s) + ((1 + c) * A) ^ 2 * Real.exp (-2 * s)) := by
        apply Real.le_sqrt_of_sq_le
        rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
        have : (2 : ℕ) * s = 2 * s := by ring
        rw [show (2 : ℝ) * s = (2 : ℕ) * s by norm_num]
        nlinarith [Real.exp_pos (-2 * s), sq_nonneg ((1 + c) * A)]
      have h2 : |1 - U₁ τ| * Real.exp s ≤ Real.sqrt ((1 - U₁ τ) ^ 2 * Real.exp (2 * s) + ((1 + c) * A) ^ 2 * Real.exp (-2 * s)) := by
        apply Real.le_sqrt_of_sq_le
        rw [mul_pow, sq_abs, ← Real.exp_nat_mul]
        rw [show (2 : ℝ) * s = (2 : ℕ) * s by norm_num]
        nlinarith [Real.exp_pos (-2 * s), sq_nonneg ((1 + c) * A)]
      have htri : 1 ≤ |U₁ τ| + |1 - U₁ τ| := by
        have := abs_add_le (U₁ τ) (1 - U₁ τ)
        norm_num at this
        linarith
      have h3 : 0 ≤ Real.sqrt ((1 - U₃ τ) ^ 2 * Real.exp (2 * s) + ((1 - c) * A) ^ 2 * Real.exp (-2 * s)) := Real.sqrt_nonneg _
      have h4 : 0 ≤ Real.sqrt (U₃ τ ^ 2 * Real.exp (2 * s) + ((1 - c) * A) ^ 2 * Real.exp (-2 * s)) := Real.sqrt_nonneg _
      nlinarith [Real.exp_pos s]
    have hM_lo : ∀ τ ∈ Icc (0 : ℝ) 1, P < F (min s₀ (Real.log (4 * A / P) - 1)) τ := by
      intro τ _
      rw [hF_eq]
      let s := min s₀ (Real.log (4 * A / P) - 1)
      have hs : s ≤ Real.log (4 * A / P) - 1 := min_le_right _ _
      have hexp : P < 4 * A * Real.exp (-s) := by
        have h1 : Real.exp s < 4 * A / P := by
          calc Real.exp s ≤ Real.exp (Real.log (4 * A / P) - 1) := Real.exp_le_exp.mpr hs
            _ < Real.exp (Real.log (4 * A / P)) := Real.exp_lt_exp.mpr (by linarith)
            _ = 4 * A / P := Real.exp_log (by positivity)
        rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos s)]
        rw [lt_div_iff₀ hP_pos] at h1
        linarith
      have hbnd : ∀ (u y : ℝ), 0 ≤ y → y * Real.exp (-s) ≤ Real.sqrt (u ^ 2 * Real.exp (2 * s) + y ^ 2 * Real.exp (-2 * s)) := by
        intro u y hy
        apply Real.le_sqrt_of_sq_le
        rw [mul_pow, ← Real.exp_nat_mul]
        have : (2 : ℕ) * (-s) = -2 * s := by push_cast; ring
        rw [this]
        nlinarith [Real.exp_pos (2 * s), sq_nonneg u]
      have h1 := hbnd (U₁ τ) ((1 + c) * A) (by nlinarith)
      have h2 := hbnd (1 - U₁ τ) ((1 + c) * A) (by nlinarith)
      have h3 := hbnd (1 - U₃ τ) ((1 - c) * A) (by nlinarith)
      have h4 := hbnd (U₃ τ) ((1 - c) * A) (by nlinarith)
      linarith
    have h0 : F s₀ 0 = P := by
      dsimp [F, U₁, U₃, s₀, P]
      simp [Real.exp_log hd]
    have hdec : ∀ τ ∈ Ioc (0 : ℝ) 1, F s₀ τ < P := by
      intro τ hτ
      have hlam0 : 0 < τ / 2 := by linarith [hτ.1]
      have hlam1 : τ / 2 < 1 := by linarith [hτ.2]
      have hpart : ∀ (u y : ℝ), 0 < y →
          Real.sqrt ((((1 - τ) * u + τ / 2) * d) ^ 2 + y ^ 2) +
          Real.sqrt (((1 - ((1 - τ) * u + τ / 2)) * d) ^ 2 + y ^ 2) ≤
          Real.sqrt ((u * d) ^ 2 + y ^ 2) + Real.sqrt (((1 - u) * d) ^ 2 + y ^ 2) := by
        intro u y _
        have hm1 := minkowski_le (u * d) ((1 - u) * d) y y (τ / 2) (le_of_lt hlam0) (le_of_lt hlam1)
        have hm2 := minkowski_le ((1 - u) * d) (u * d) y y (τ / 2) (le_of_lt hlam0) (le_of_lt hlam1)
        have hx1 : (1 - τ / 2) * (u * d) + τ / 2 * ((1 - u) * d) = ((1 - τ) * u + τ / 2) * d := by ring
        have hx2 : (1 - τ / 2) * ((1 - u) * d) + τ / 2 * (u * d) = (1 - ((1 - τ) * u + τ / 2)) * d := by ring
        have hy : (1 - τ / 2) * y + τ / 2 * y = y := by ring
        rw [hx1, hy] at hm1
        rw [hx2, hy] at hm2
        linarith
      have hpart_strict : ∀ (u y : ℝ), 0 < y → u ≠ 1 / 2 →
          Real.sqrt ((((1 - τ) * u + τ / 2) * d) ^ 2 + y ^ 2) +
          Real.sqrt (((1 - ((1 - τ) * u + τ / 2)) * d) ^ 2 + y ^ 2) <
          Real.sqrt ((u * d) ^ 2 + y ^ 2) + Real.sqrt (((1 - u) * d) ^ 2 + y ^ 2) := by
        intro u y hy hne
        have hcross : u * d * y ≠ (1 - u) * d * y := by
          intro heq
          apply hne
          have hdy : d * y ≠ 0 := ne_of_gt (mul_pos hd hy)
          have hmul : (2 * u - 1) * (d * y) = 0 := by linarith
          rcases mul_eq_zero.mp hmul with h | h
          · linarith
          · exact False.elim (hdy h)
        have hm1 := minkowski_strict (u * d) ((1 - u) * d) y y (τ / 2) hlam0 hlam1 hcross
        have hm2 := minkowski_strict ((1 - u) * d) (u * d) y y (τ / 2) hlam0 hlam1 (Ne.symm hcross)
        have hx1 : (1 - τ / 2) * (u * d) + τ / 2 * ((1 - u) * d) = ((1 - τ) * u + τ / 2) * d := by ring
        have hx2 : (1 - τ / 2) * ((1 - u) * d) + τ / 2 * (u * d) = (1 - ((1 - τ) * u + τ / 2)) * d := by ring
        have hy' : (1 - τ / 2) * y + τ / 2 * y = y := by ring
        rw [hx1, hy'] at hm1
        rw [hx2, hy'] at hm2
        linarith
      dsimp [F, P, U₁, U₃, s₀]
      rw [Real.exp_log hd, perimeter_stdQuad, perimeter_stdQuad]
      have hrew : ∀ (u y : ℝ), u ^ 2 * d ^ 2 + y ^ 2 = (u * d) ^ 2 + y ^ 2 := fun u y => by ring
      simp only [hrew]
      have h1c : 0 < 1 + c := by linarith
      have h2c : 0 < 1 - c := by linarith
      have hy1 : 0 < (1 + c) * A / d := by positivity
      have hy3 : 0 < (1 - c) * A / d := by positivity
      by_cases hu1 : u₁ = 1 / 2
      · have hu3 : u₃ ≠ 1 / 2 := fun h => hkite ⟨hu1, h⟩
        have ha := hpart u₁ ((1 + c) * A / d) hy1
        have hb := hpart_strict u₃ ((1 - c) * A / d) hy3 hu3
        linarith
      · have ha := hpart_strict u₁ ((1 + c) * A / d) hy1 hu1
        have hb := hpart u₃ ((1 - c) * A / d) hy3
        linarith
    rcases implicit_path_of_strictConvex hcont_s hcont_τ hconv
      (le_max_left _ _) hM_hi (min_le_left _ _) hM_lo h0 hdec with ⟨r, hrc, hr0, hreq⟩
    refine ⟨Real.exp (r 1), Real.exp_pos _, ⟨?_⟩⟩
    refine
      { V := fun τ => stdQuad (Real.exp (r τ)) A (U₁ τ) (U₃ τ) c
        cont := fun i => by
          have hexp : ContinuousOn (fun τ => Real.exp (r τ)) (Icc 0 1) :=
            Real.continuous_exp.comp_continuousOn hrc
          have hexp_ne : ∀ τ ∈ Icc (0 : ℝ) 1, Real.exp (r τ) ≠ 0 :=
            fun τ _ => ne_of_gt (Real.exp_pos _)
          have hU1 : ContinuousOn U₁ (Icc 0 1) := by dsimp [U₁]; fun_prop
          have hU3 : ContinuousOn U₃ (Icc 0 1) := by dsimp [U₃]; fun_prop
          fin_cases i
          · exact continuousOn_const
          · exact mkPt_continuousOn (hU1.mul hexp) ((continuousOn_const.div hexp hexp_ne).neg)
          · exact mkPt_continuousOn hexp continuousOn_const
          · exact mkPt_continuousOn (hU3.mul hexp) (continuousOn_const.div hexp hexp_ne)
        start_eq := by
          dsimp [U₁, U₃]
          simp [hr0, s₀, Real.exp_log hd]
        end_eq := by
          dsimp [U₁, U₃]
          norm_num
        quad := fun τ hτ => by
          apply isQuadrilateral_stdQuad (Real.exp_pos _) hA hc1 hc2
          · dsimp [U₁, U₃]
            have : (1 - c) * ((1 - τ) * u₁ + τ / 2) + (1 + c) * ((1 - τ) * u₃ + τ / 2) =
                (1 - τ) * ((1 - c) * u₁ + (1 + c) * u₃) + τ := by ring
            rw [this]
            nlinarith [hτ.1, hτ.2]
          · dsimp [U₁, U₃]
            have : (1 - c) * ((1 - τ) * u₁ + τ / 2) + (1 + c) * ((1 - τ) * u₃ + τ / 2) =
                (1 - τ) * ((1 - c) * u₁ + (1 + c) * u₃) + τ := by ring
            rw [this]
            nlinarith [hτ.1, hτ.2]
        area_eq := fun τ _ => area_stdQuad (ne_of_gt (Real.exp_pos _))
        perim_eq := fun τ hτ => hreq τ hτ }

private lemma validPath_kite_to_rhombus {d A c : ℝ}
    (hd : 0 < d) (hA : 0 < A) (hc1 : -1 < c) (hc2 : c < 1) :
    ∃ d' > 0, Nonempty (ValidPath (stdQuad d A (1 / 2) (1 / 2) c) (stdQuad d' A (1 / 2) (1 / 2) 0)
      A (perimeter (stdQuad d A (1 / 2) (1 / 2) c))) := by
  let P := perimeter (stdQuad d A (1 / 2) (1 / 2) c)
  by_cases hc0 : c = 0
  · subst hc0
    exact ⟨d, hd, ⟨ValidPath.refl (isQuadrilateral_stdQuad hd hA hc1 hc2 (by norm_num) (by norm_num))
      (area_stdQuad (ne_of_gt hd)) rfl⟩⟩
  · let C : ℝ → ℝ := fun τ => (1 - τ) * c
    let F : ℝ → ℝ → ℝ := fun s τ => perimeter (stdQuad (Real.exp s) A (1 / 2) (1 / 2) (C τ))
    let s₀ := Real.log d
    have hF_eq : ∀ s τ, F s τ =
        2 * Real.sqrt ((1 / 4 : ℝ) * Real.exp (2 * s) + ((1 + C τ) * A) ^ 2 * Real.exp (-2 * s)) +
        2 * Real.sqrt ((1 / 4 : ℝ) * Real.exp (2 * s) + ((1 - C τ) * A) ^ 2 * Real.exp (-2 * s)) := by
      intro s τ
      dsimp [F]
      rw [perimeter_stdQuad]
      have h1 : Real.exp s ^ 2 = Real.exp (2 * s) := by rw [← Real.exp_nat_mul]; ring_nf
      have h2 : ∀ y : ℝ, (y / Real.exp s) ^ 2 = y ^ 2 * Real.exp (-2 * s) := by
        intro y
        rw [div_pow, h1, div_eq_mul_inv, ← Real.exp_neg]
        ring_nf
      rw [h1, h2, h2]
      norm_num
      ring
    have hcont_s : ∀ τ ∈ Icc (0 : ℝ) 1, Continuous (fun s => F s τ) := by
      intro τ _
      simp_rw [hF_eq]
      fun_prop
    have hcont_τ : ∀ s : ℝ, ContinuousOn (fun τ => F s τ) (Icc 0 1) := by
      intro s
      have hc : Continuous (fun τ => F s τ) := by
        simp_rw [hF_eq]; dsimp [C]; fun_prop
      exact hc.continuousOn
    have hC_lt1 : ∀ τ ∈ Icc (0 : ℝ) 1, -1 < C τ ∧ C τ < 1 := by
      intro τ hτ
      dsimp [C]
      constructor <;> nlinarith [hτ.1, hτ.2]
    have hconv : ∀ τ ∈ Icc (0 : ℝ) 1, StrictConvexOn ℝ univ (fun s => F s τ) := by
      intro τ hτ
      rcases hC_lt1 τ hτ with ⟨hC1, hC2⟩
      have h1 := strictConvexOn_sqrt_exp (a := (1 / 4 : ℝ)) (b := ((1 + C τ) * A) ^ 2)
        (by norm_num) (sq_pos_of_pos (by nlinarith))
      have h2 := strictConvexOn_sqrt_exp (a := (1 / 4 : ℝ)) (b := ((1 - C τ) * A) ^ 2)
        (by norm_num) (sq_pos_of_pos (by nlinarith))
      have hsum := (h1.add h1).add (h2.add h2)
      refine ⟨convex_univ, fun a _ b _ hne α β hα hβ hαβ => ?_⟩
      have h := hsum.2 (mem_univ a) (mem_univ b) hne hα hβ hαβ
      simp only [Pi.add_apply, smul_eq_mul] at h ⊢
      simp only [hF_eq]
      linarith
    have hP_pos : 0 < P := by
      dsimp [P]; rw [perimeter_stdQuad]
      have h1 : 0 < Real.sqrt ((1 / 2) ^ 2 * d ^ 2 + ((1 + c) * A / d) ^ 2) :=
        Real.sqrt_pos.mpr (by positivity)
      have h2 : 0 ≤ Real.sqrt ((1 - 1 / 2) ^ 2 * d ^ 2 + ((1 + c) * A / d) ^ 2) := Real.sqrt_nonneg _
      have h3 : 0 ≤ Real.sqrt ((1 - 1 / 2) ^ 2 * d ^ 2 + ((1 - c) * A / d) ^ 2) := Real.sqrt_nonneg _
      have h4 : 0 ≤ Real.sqrt ((1 / 2) ^ 2 * d ^ 2 + ((1 - c) * A / d) ^ 2) := Real.sqrt_nonneg _
      linarith
    have hM_hi : ∀ τ ∈ Icc (0 : ℝ) 1, P < F (max s₀ (Real.log P + 1)) τ := by
      intro τ _
      rw [hF_eq]
      let s := max s₀ (Real.log P + 1)
      have hexp : P < Real.exp s := by
        calc P = Real.exp (Real.log P) := (Real.exp_log hP_pos).symm
          _ < Real.exp (Real.log P + 1) := Real.exp_lt_exp.mpr (by linarith)
          _ ≤ Real.exp s := Real.exp_le_exp.mpr (le_max_right _ _)
      have h1 : (1 / 2 : ℝ) * Real.exp s ≤
          Real.sqrt ((1 / 4 : ℝ) * Real.exp (2 * s) + ((1 + C τ) * A) ^ 2 * Real.exp (-2 * s)) := by
        apply Real.le_sqrt_of_sq_le
        rw [mul_pow, ← Real.exp_nat_mul]
        have : (2 : ℕ) * s = 2 * s := by push_cast; ring
        rw [this]
        nlinarith [Real.exp_pos (-2 * s), sq_nonneg ((1 + C τ) * A)]
      have h2 : 0 ≤ Real.sqrt ((1 / 4 : ℝ) * Real.exp (2 * s) + ((1 - C τ) * A) ^ 2 * Real.exp (-2 * s)) :=
        Real.sqrt_nonneg _
      linarith
    have hM_lo : ∀ τ ∈ Icc (0 : ℝ) 1, P < F (min s₀ (Real.log (4 * A / P) - 1)) τ := by
      intro τ hτ
      rcases hC_lt1 τ hτ with ⟨hC1, hC2⟩
      rw [hF_eq]
      let s := min s₀ (Real.log (4 * A / P) - 1)
      have hexp : P < 4 * A * Real.exp (-s) := by
        have h1 : Real.exp s < 4 * A / P := by
          calc Real.exp s ≤ Real.exp (Real.log (4 * A / P) - 1) := Real.exp_le_exp.mpr (min_le_right _ _)
            _ < Real.exp (Real.log (4 * A / P)) := Real.exp_lt_exp.mpr (by linarith)
            _ = 4 * A / P := Real.exp_log (by positivity)
        rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos s)]
        rw [lt_div_iff₀ hP_pos] at h1
        linarith
      have hbnd : ∀ y : ℝ, 0 ≤ y → y * Real.exp (-s) ≤
          Real.sqrt ((1 / 4 : ℝ) * Real.exp (2 * s) + y ^ 2 * Real.exp (-2 * s)) := by
        intro y hy
        apply Real.le_sqrt_of_sq_le
        rw [mul_pow, ← Real.exp_nat_mul]
        have : (2 : ℕ) * (-s) = -2 * s := by push_cast; ring
        rw [this]
        nlinarith [Real.exp_pos (2 * s)]
      have h1 := hbnd ((1 + C τ) * A) (by nlinarith)
      have h2 := hbnd ((1 - C τ) * A) (by nlinarith)
      linarith
    have h0 : F s₀ 0 = P := by
      dsimp [F, C, s₀, P]
      simp [Real.exp_log hd]
    have hdec : ∀ τ ∈ Ioc (0 : ℝ) 1, F s₀ τ < P := by
      intro τ hτ
      have hlam0 : 0 < τ / 2 := by linarith [hτ.1]
      have hlam1 : τ / 2 < 1 := by linarith [hτ.2]
      have hcross : (d / 2) * ((1 - c) * A / d) ≠ (d / 2) * ((1 + c) * A / d) := by
        intro heq
        apply hc0
        have hd0 : d ≠ 0 := ne_of_gt hd
        field_simp at heq
        nlinarith
      have hm1 := minkowski_strict (d / 2) (d / 2) ((1 + c) * A / d) ((1 - c) * A / d)
        (τ / 2) hlam0 hlam1 hcross
      have hm2 := minkowski_strict (d / 2) (d / 2) ((1 - c) * A / d) ((1 + c) * A / d)
        (τ / 2) hlam0 hlam1 (Ne.symm hcross)
      have hx : (1 - τ / 2) * (d / 2) + τ / 2 * (d / 2) = d / 2 := by ring
      have hy1 : (1 - τ / 2) * ((1 + c) * A / d) + τ / 2 * ((1 - c) * A / d) =
          (1 + (1 - τ) * c) * A / d := by ring
      have hy2 : (1 - τ / 2) * ((1 - c) * A / d) + τ / 2 * ((1 + c) * A / d) =
          (1 - (1 - τ) * c) * A / d := by ring
      rw [hx, hy1] at hm1
      rw [hx, hy2] at hm2
      dsimp [F, C, s₀, P]
      rw [Real.exp_log hd, perimeter_stdQuad, perimeter_stdQuad]
      have hrew : ∀ y : ℝ, (1 / 2 : ℝ) ^ 2 * d ^ 2 + y ^ 2 = (d / 2) ^ 2 + y ^ 2 := fun y => by ring
      have hrew' : ∀ y : ℝ, (1 - 1 / 2 : ℝ) ^ 2 * d ^ 2 + y ^ 2 = (d / 2) ^ 2 + y ^ 2 := fun y => by ring
      simp only [hrew, hrew']
      linarith
    rcases implicit_path_of_strictConvex hcont_s hcont_τ hconv
      (le_max_left _ _) hM_hi (min_le_left _ _) hM_lo h0 hdec with ⟨r, hrc, hr0, hreq⟩
    refine ⟨Real.exp (r 1), Real.exp_pos _, ⟨?_⟩⟩
    refine
      { V := fun τ => stdQuad (Real.exp (r τ)) A (1 / 2) (1 / 2) (C τ)
        cont := fun i => by
          have hexp : ContinuousOn (fun τ => Real.exp (r τ)) (Icc 0 1) :=
            Real.continuous_exp.comp_continuousOn hrc
          have hexp_ne : ∀ τ ∈ Icc (0 : ℝ) 1, Real.exp (r τ) ≠ 0 :=
            fun τ _ => ne_of_gt (Real.exp_pos _)
          have hC : ContinuousOn C (Icc 0 1) := by dsimp [C]; fun_prop
          fin_cases i
          · exact continuousOn_const
          · exact mkPt_continuousOn (continuousOn_const.mul hexp)
              ((((continuousOn_const.add hC).mul continuousOn_const).div hexp hexp_ne).neg)
          · exact mkPt_continuousOn hexp continuousOn_const
          · exact mkPt_continuousOn (continuousOn_const.mul hexp)
              (((continuousOn_const.sub hC).mul continuousOn_const).div hexp hexp_ne)
        start_eq := by
          dsimp [C]; simp [hr0, s₀, Real.exp_log hd]
        end_eq := by
          dsimp [C]; norm_num
        quad := fun τ hτ => by
          rcases hC_lt1 τ hτ with ⟨hC1, hC2⟩
          apply isQuadrilateral_stdQuad (Real.exp_pos _) hA hC1 hC2 <;> ring_nf <;> norm_num
        area_eq := fun τ _ => area_stdQuad (ne_of_gt (Real.exp_pos _))
        perim_eq := fun τ hτ => hreq τ hτ }

-- ============================================================================
-- Section 6: Stage 3 (Rhombus -> Canonical Rectangle) and Main Theorem
-- ============================================================================

private noncomputable def aRect (A P : ℝ) : ℝ :=
  (P / 2 - Real.sqrt ((P / 2) ^ 2 - 4 * A)) / 2

private noncomputable def bRect (A P : ℝ) : ℝ :=
  (P / 2 + Real.sqrt ((P / 2) ^ 2 - 4 * A)) / 2

private noncomputable def canonRect (A P : ℝ) : Vertices
  | 0 => mkPt 0 0
  | 1 => mkPt (aRect A P) 0
  | 2 => mkPt (aRect A P) (bRect A P)
  | 3 => mkPt 0 (bRect A P)

private noncomputable def paraQuad (a b cθ sθ : ℝ) : Vertices
  | 0 => mkPt 0 0
  | 1 => mkPt a 0
  | 2 => mkPt (a + b * cθ) (b * sθ)
  | 3 => mkPt (b * cθ) (b * sθ)

private lemma isQuadrilateral_paraQuad {a b cθ sθ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hs : 0 < sθ) :
    IsQuadrilateral (paraQuad a b cθ sθ) := by
  rw [isQuadrilateral_iff]
  unfold paraQuad cross
  simp only [PiLp.sub_apply, mkPt_zero, mkPt_one]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_pos (mul_pos ha hb) hs]

private lemma area_paraQuad (a b cθ sθ : ℝ) :
    area (paraQuad a b cθ sθ) = a * b * sθ := by
  rw [area_expand]
  unfold paraQuad cross
  simp only [mkPt_zero, mkPt_one]
  ring

private lemma perimeter_paraQuad {a b cθ sθ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hcs : cθ ^ 2 + sθ ^ 2 = 1) :
    perimeter (paraQuad a b cθ sθ) = 2 * (a + b) := by
  rw [perimeter_expand]
  unfold paraQuad
  simp only [dist_eq_sqrt, mkPt_zero, mkPt_one]
  have h1 : Real.sqrt ((0 - a) ^ 2 + (0 - 0) ^ 2) = a := by
    rw [show (0 - a) ^ 2 + (0 - 0) ^ 2 = a ^ 2 by ring, Real.sqrt_sq ha]
  have h2 : Real.sqrt ((a - (a + b * cθ)) ^ 2 + (0 - b * sθ) ^ 2) = b := by
    have : (a - (a + b * cθ)) ^ 2 + (0 - b * sθ) ^ 2 = b ^ 2 := by
      calc (a - (a + b * cθ)) ^ 2 + (0 - b * sθ) ^ 2
          = b ^ 2 * (cθ ^ 2 + sθ ^ 2) := by ring
        _ = b ^ 2 := by rw [hcs, mul_one]
    rw [this, Real.sqrt_sq hb]
  have h3 : Real.sqrt ((a + b * cθ - b * cθ) ^ 2 + (b * sθ - b * sθ) ^ 2) = a := by
    rw [show (a + b * cθ - b * cθ) ^ 2 + (b * sθ - b * sθ) ^ 2 = a ^ 2 by ring, Real.sqrt_sq ha]
  have h4 : Real.sqrt ((b * cθ - 0) ^ 2 + (b * sθ - 0) ^ 2) = b := by
    have : (b * cθ - 0) ^ 2 + (b * sθ - 0) ^ 2 = b ^ 2 := by
      calc (b * cθ - 0) ^ 2 + (b * sθ - 0) ^ 2
          = b ^ 2 * (cθ ^ 2 + sθ ^ 2) := by ring
        _ = b ^ 2 := by rw [hcs, mul_one]
    rw [this, Real.sqrt_sq hb]
  rw [h1, h2, h3, h4]
  ring

private lemma isRectangle_canonRect {A P : ℝ} (hA : 0 < A) (hP : 0 < P) (hiso : 4 * A ≤ (P / 2) ^ 2) :
    IsRectangle (canonRect A P) := by
  have hsq : Real.sqrt ((P / 2) ^ 2 - 4 * A) ^ 2 = (P / 2) ^ 2 - 4 * A :=
    Real.sq_sqrt (by linarith)
  have hlt : Real.sqrt ((P / 2) ^ 2 - 4 * A) < P / 2 := by
    rw [Real.sqrt_lt' (by linarith)]
    linarith
  have ha : 0 < aRect A P := by dsimp [aRect]; linarith
  have hb : 0 < bRect A P := by dsimp [bRect]; linarith [Real.sqrt_nonneg ((P / 2) ^ 2 - 4 * A)]
  refine ⟨?_, ?_, ?_⟩
  · have hq := isQuadrilateral_paraQuad (cθ := 0) ha hb (by norm_num : (0 : ℝ) < 1)
    have heq : canonRect A P = paraQuad (aRect A P) (bRect A P) 0 1 := by
      funext i; fin_cases i <;> apply pt_ext <;> simp [canonRect, paraQuad]
    rw [heq]; exact hq
  · apply pt_ext <;> simp [canonRect]
  · unfold dot canonRect
    simp only [PiLp.sub_apply, mkPt_zero, mkPt_one]
    ring

private lemma validPath_rhombus_to_canonRect {d A : ℝ} (hd : 0 < d) (hA : 0 < A) :
    let P := perimeter (stdQuad d A (1 / 2) (1 / 2) 0)
    4 * A ≤ (P / 2) ^ 2 ∧ 0 < P ∧
      Nonempty (ValidPath (stdQuad d A (1 / 2) (1 / 2) 0) (canonRect A P) A P) := by
  intro P
  let s := Real.sqrt ((d / 2) ^ 2 + (A / d) ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = (d / 2) ^ 2 + (A / d) ^ 2 := Real.sq_sqrt (by positivity)
  have hP_eq : P = 4 * s := by
    dsimp [P]
    rw [perimeter_stdQuad]
    have h1 : (1 / 2 : ℝ) ^ 2 * d ^ 2 + ((1 + 0) * A / d) ^ 2 = (d / 2) ^ 2 + (A / d) ^ 2 := by ring
    have h2 : (1 - 1 / 2 : ℝ) ^ 2 * d ^ 2 + ((1 + 0) * A / d) ^ 2 = (d / 2) ^ 2 + (A / d) ^ 2 := by ring
    have h3 : (1 - 1 / 2 : ℝ) ^ 2 * d ^ 2 + ((1 - 0) * A / d) ^ 2 = (d / 2) ^ 2 + (A / d) ^ 2 := by ring
    have h4 : (1 / 2 : ℝ) ^ 2 * d ^ 2 + ((1 - 0) * A / d) ^ 2 = (d / 2) ^ 2 + (A / d) ^ 2 := by ring
    rw [h1, h2, h3, h4]
    ring
  have hP_pos : 0 < P := by linarith
  have hiso : 4 * A ≤ (P / 2) ^ 2 := by
    rw [hP_eq]
    have hprod : (d / 2) * (A / d) = A / 2 := by field_simp
    nlinarith [sq_nonneg (d / 2 - A / d), hs_sq, hprod]
  refine ⟨hiso, hP_pos, ⟨?_⟩⟩
  -- Step 3a: Rotate rhombus by α = arctan ((A/d) / (d/2))
  let α := Real.arctan ((A / d) / (d / 2))
  have hden : Real.sqrt (1 + ((A / d) / (d / 2)) ^ 2) = s / (d / 2) := by
    have hd2 : 0 < d / 2 := by linarith
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    simp only [div_pow]
    rw [hs_sq]
    field_simp
  have hcos_α : Real.cos α = (d / 2) / s := by
    rw [Real.cos_arctan, hden, one_div_div]
  have hsin_α : Real.sin α = (A / d) / s := by
    rw [Real.sin_arctan, hden]
    have hd2 : d / 2 ≠ 0 := by linarith
    field_simp
  let rh := stdQuad d A (1 / 2) (1 / 2) 0
  have hrh_q : IsQuadrilateral rh :=
    isQuadrilateral_stdQuad hd hA (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrh_a : area rh = A := area_stdQuad (ne_of_gt hd)
  let p_rot : ValidPath rh (fun i => rot α (rh i + 0)) A P := by
    have p0 := validPath_rigid hrh_q 0 α
    rw [hrh_a] at p0
    exact p0
  let c₀ := ((d / 2) ^ 2 - (A / d) ^ 2) / s ^ 2
  let s₀ := A / s ^ 2
  have hrot_eq : (fun i => rot α (rh i + 0)) = paraQuad s s c₀ s₀ := by
    have hs0 : s ≠ 0 := ne_of_gt hs_pos
    have hd0 : d ≠ 0 := ne_of_gt hd
    funext i
    fin_cases i
    · apply pt_ext <;> simp [rot, rh, stdQuad, paraQuad]
    · apply pt_ext
      · simp only [add_zero, rot, rh, stdQuad, paraQuad, mkPt_zero, mkPt_one, hcos_α, hsin_α]
        field_simp
        rw [hs_sq]
        field_simp
        ring
      · simp only [add_zero, rot, rh, stdQuad, paraQuad, mkPt_zero, mkPt_one, hcos_α, hsin_α]
        field_simp
        ring
    · apply pt_ext
      · simp only [add_zero, rot, rh, stdQuad, paraQuad, mkPt_zero, mkPt_one, hcos_α, hsin_α, c₀]
        field_simp
        rw [hs_sq]
        field_simp
        ring
      · simp only [add_zero, rot, rh, stdQuad, paraQuad, mkPt_zero, mkPt_one, hcos_α, hsin_α, s₀]
        field_simp
        ring
    · apply pt_ext
      · simp only [add_zero, rot, rh, stdQuad, paraQuad, mkPt_zero, mkPt_one, hcos_α, hsin_α, c₀]
        field_simp
        ring
      · simp only [add_zero, rot, rh, stdQuad, paraQuad, mkPt_zero, mkPt_one, hcos_α, hsin_α, s₀]
        field_simp
        ring
  -- Step 3b: Morph paraQuad s s c₀ s₀ -> canonRect A P
  have ha_add_b : aRect A P + bRect A P = 2 * s := by
    dsimp [aRect, bRect]; linarith [hP_eq]
  have ha_mul_b : aRect A P * bRect A P = A := by
    dsimp [aRect, bRect]
    have hsq := Real.sq_sqrt (show 0 ≤ (P / 2) ^ 2 - 4 * A by linarith)
    nlinarith
  have ha_pos : 0 < aRect A P := by
    dsimp [aRect]
    have hlt : Real.sqrt ((P / 2) ^ 2 - 4 * A) < P / 2 := by
      rw [Real.sqrt_lt' (by linarith)]; linarith
    linarith
  have ha_le_s : aRect A P ≤ s := by
    dsimp [aRect]; linarith [Real.sqrt_nonneg ((P / 2) ^ 2 - 4 * A), hP_eq]
  have hs_le_b : s ≤ bRect A P := by
    dsimp [bRect]; linarith [Real.sqrt_nonneg ((P / 2) ^ 2 - 4 * A), hP_eq]
  let aF : ℝ → ℝ := fun τ => (1 - τ) * s + τ * aRect A P
  let bF : ℝ → ℝ := fun τ => (1 - τ) * s + τ * bRect A P
  let σF : ℝ → ℝ := fun τ => A / (aF τ * bF τ)
  let sgn : ℝ := if 0 ≤ c₀ then 1 else -1
  let cF : ℝ → ℝ := fun τ => sgn * Real.sqrt (1 - σF τ ^ 2)
  have haF_pos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < aF τ := fun τ hτ => by
    dsimp [aF]; nlinarith [hτ.1, hτ.2]
  have hbF_pos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < bF τ := fun τ hτ => by
    dsimp [bF]; nlinarith [hτ.1, hτ.2]
  have hab_ge : ∀ τ ∈ Icc (0 : ℝ) 1, A ≤ aF τ * bF τ := by
    intro τ hτ
    have hsum : aF τ + bF τ = aRect A P + bRect A P := by
      dsimp [aF, bF]
      calc (1 - τ) * s + τ * aRect A P + ((1 - τ) * s + τ * bRect A P)
          = (1 - τ) * (2 * s) + τ * (aRect A P + bRect A P) := by ring
        _ = aRect A P + bRect A P := by rw [ha_add_b]; ring
    have h1 : aRect A P ≤ aF τ := by dsimp [aF]; nlinarith [hτ.1, hτ.2, ha_le_s]
    have h2 : aF τ ≤ bRect A P := by dsimp [aF]; nlinarith [hτ.1, hτ.2, ha_le_s, hs_le_b]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have hσ_pos : ∀ τ ∈ Icc (0 : ℝ) 1, 0 < σF τ := fun τ hτ =>
    div_pos hA (mul_pos (haF_pos τ hτ) (hbF_pos τ hτ))
  have hσ_le1 : ∀ τ ∈ Icc (0 : ℝ) 1, σF τ ≤ 1 := fun τ hτ =>
    (div_le_one (mul_pos (haF_pos τ hτ) (hbF_pos τ hτ))).mpr (hab_ge τ hτ)
  have hcs_sq : ∀ τ ∈ Icc (0 : ℝ) 1, cF τ ^ 2 + σF τ ^ 2 = 1 := by
    intro τ hτ
    dsimp [cF]
    have hsgn2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    rw [mul_pow, hsgn2, one_mul, Real.sq_sqrt]
    · ring
    · nlinarith [hσ_pos τ hτ, hσ_le1 τ hτ]
  have hc₀_sq : c₀ ^ 2 + s₀ ^ 2 = 1 := by
    dsimp [c₀, s₀]
    have hs0 : s ≠ 0 := ne_of_gt hs_pos
    have hd0 : d ≠ 0 := ne_of_gt hd
    have h4 : s ^ 4 = ((d / 2) ^ 2 + (A / d) ^ 2) ^ 2 := by
      rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs_sq]
    field_simp
    rw [h4]
    field_simp
    ring
  let p_para : ValidPath (paraQuad s s c₀ s₀) (canonRect A P) A P :=
    { V := fun τ => paraQuad (aF τ) (bF τ) (cF τ) (σF τ)
      cont := fun i => by
        have haC : ContinuousOn aF (Icc 0 1) := by dsimp [aF]; fun_prop
        have hbC : ContinuousOn bF (Icc 0 1) := by dsimp [bF]; fun_prop
        have hσC : ContinuousOn σF (Icc 0 1) :=
          continuousOn_const.div (haC.mul hbC)
            (fun τ hτ => ne_of_gt (mul_pos (haF_pos τ hτ) (hbF_pos τ hτ)))
        have hcC : ContinuousOn cF (Icc 0 1) :=
          continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
            (continuousOn_const.sub (hσC.pow 2)))
        fin_cases i
        · exact continuousOn_const
        · exact mkPt_continuousOn haC continuousOn_const
        · exact mkPt_continuousOn (haC.add (hbC.mul hcC)) (hbC.mul hσC)
        · exact mkPt_continuousOn (hbC.mul hcC) (hbC.mul hσC)
      start_eq := by
        have ha0 : aF 0 = s := by simp [aF]
        have hb0 : bF 0 = s := by simp [bF]
        have hσ0 : σF 0 = s₀ := by simp [σF, ha0, hb0, s₀, sq]
        have hc0_eq : cF 0 = c₀ := by
          dsimp [cF, sgn]
          rw [hσ0, show 1 - s₀ ^ 2 = c₀ ^ 2 by linarith [hc₀_sq]]
          split_ifs with h
          · rw [one_mul, Real.sqrt_sq h]
          · push Not at h
            rw [Real.sqrt_sq_eq_abs, abs_of_neg h]
            ring
        rw [ha0, hb0, hc0_eq, hσ0]
      end_eq := by
        have ha1 : aF 1 = aRect A P := by simp [aF]
        have hb1 : bF 1 = bRect A P := by simp [bF]
        have hσ1 : σF 1 = 1 := by simp [σF, ha1, hb1, ha_mul_b, ne_of_gt hA]
        have hc1 : cF 1 = 0 := by simp [cF, hσ1]
        rw [ha1, hb1, hc1, hσ1]
        funext i; fin_cases i <;> apply pt_ext <;> simp [paraQuad, canonRect]
      quad := fun τ hτ => isQuadrilateral_paraQuad (haF_pos τ hτ) (hbF_pos τ hτ) (hσ_pos τ hτ)
      area_eq := fun τ hτ => by
        rw [area_paraQuad]
        dsimp [σF]
        have hne : aF τ * bF τ ≠ 0 := ne_of_gt (mul_pos (haF_pos τ hτ) (hbF_pos τ hτ))
        exact mul_div_cancel₀ A hne
      perim_eq := fun τ hτ => by
        rw [perimeter_paraQuad (le_of_lt (haF_pos τ hτ)) (le_of_lt (hbF_pos τ hτ)) (hcs_sq τ hτ)]
        dsimp [aF, bF]
        calc 2 * ((1 - τ) * s + τ * aRect A P + ((1 - τ) * s + τ * bRect A P))
            = 2 * ((1 - τ) * (2 * s) + τ * (aRect A P + bRect A P)) := by ring
          _ = P := by rw [ha_add_b, hP_eq]; ring }
  rw [hrot_eq] at p_rot
  exact p_rot.trans p_para

private lemma validPath_to_canonRect {v : Vertices} (hq : IsQuadrilateral v) :
    0 < area v ∧ 0 < perimeter v ∧ 4 * area v ≤ (perimeter v / 2) ^ 2 ∧
      Nonempty (ValidPath v (canonRect (area v) (perimeter v)) (area v) (perimeter v)) := by
  rcases validPath_to_std hq with ⟨d, u₁, u₃, c, hd, hA, hc1, hc2, hcomb0, hcomb1, ⟨p0⟩⟩
  have hP0 : perimeter (stdQuad d (area v) u₁ u₃ c) = perimeter v := by
    have := p0.perim_eq 1 ⟨by norm_num, le_rfl⟩
    rwa [p0.end_eq] at this
  rcases validPath_quad_to_kite hd hA hc1 hc2 hcomb0 hcomb1 with ⟨d₁, hd₁, ⟨p1⟩⟩
  rw [hP0] at p1
  have hP1 : perimeter (stdQuad d₁ (area v) (1 / 2) (1 / 2) c) = perimeter v := by
    have := p1.perim_eq 1 ⟨by norm_num, le_rfl⟩
    rwa [p1.end_eq] at this
  rcases validPath_kite_to_rhombus hd₁ hA hc1 hc2 with ⟨d₂, hd₂, ⟨p2⟩⟩
  rw [hP1] at p2
  have hP2 : perimeter (stdQuad d₂ (area v) (1 / 2) (1 / 2) 0) = perimeter v := by
    have := p2.perim_eq 1 ⟨by norm_num, le_rfl⟩
    rwa [p2.end_eq] at this
  rcases validPath_rhombus_to_canonRect hd₂ hA with ⟨hiso, hPpos, ⟨p3⟩⟩
  rw [hP2] at hiso hPpos p3
  exact ⟨hA, hPpos, hiso, ⟨((p0.trans p1).trans p2).trans p3⟩⟩

theorem main :
    ∀ v w : Vertices, IsQuadrilateral v → IsQuadrilateral w →
      area v = area w → perimeter v = perimeter w →
      ∃ V : ℝ → Vertices,
        ShapeContinuous V ∧ body (V 0) = body v ∧ body (V 1) = body w ∧
        IsRectangle (V (1/2)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, IsQuadrilateral (V t) ∧
          area (V t) = area v ∧ perimeter (V t) = perimeter v := by
  intro v w hv hw hA hP
  rcases validPath_to_canonRect hv with ⟨hAv, hPv, hiso, ⟨pv⟩⟩
  rcases validPath_to_canonRect hw with ⟨_, _, _, ⟨pw⟩⟩
  rw [← hA, ← hP] at pw
  let pq := pv.trans pw.symm
  refine ⟨pq.V, shapeContinuous_of_vertex_continuous pq.cont, ?_, ?_, ?_, ?_⟩
  · rw [pq.start_eq]
  · rw [pq.end_eq]
  · have hmid : pq.V (1 / 2) = canonRect (area v) (perimeter v) := by
      dsimp [pq, ValidPath.trans]
      have h : (1 / 2 : ℝ) ≤ 1 / 2 := le_rfl
      simp only [h, ↓reduceIte]
      have h2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      rw [h2, pv.end_eq]
    rw [hmid]
    exact isRectangle_canonRect hAv hPv hiso
  · intro t ht
    exact ⟨pq.quad t ht, pq.area_eq t ht, pq.perim_eq t ht⟩

end OMA.P_mo_437504

theorem OMA.solution : type_of% @OMA.S_mo_437504.main := by
  exact OMA.P_mo_437504.main
