import OMAStatements.S_mo_507850_three
import Mathlib

open OMA.S_mo_507850_three

namespace OMA_Mo507850_three

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def pt (x y : ℝ) : Plane :=
  WithLp.toLp 2 ![x, y]

@[simp] private lemma pt_apply_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] private lemma pt_apply_one (x y : ℝ) : pt x y 1 = y := rfl

private lemma dist_sq_eq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

private lemma norm_sq_eq (p : Plane) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  have := dist_sq_eq p 0
  simpa using this

private lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Diameter of the convex hull of a finite nonempty indexed family equals the maximum pairwise
distance among its generators. -/
private lemma diam_convexHull_range_eq {m : ℕ} [NeZero m] (p : Fin m → Plane) {d : ℝ} (hd : 0 ≤ d)
    (hle : ∀ i j, dist (p i) (p j) ≤ d) (heq : ∃ i j, dist (p i) (p j) = d) :
    Metric.diam (convexHull ℝ (Set.range p)) = d := by
  have hbd : Bornology.IsBounded (convexHull ℝ (Set.range p)) :=
    isBounded_convexHull.mpr (Set.finite_range p).isBounded
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le hd ?_
    intro x hx y hy
    have hsub : ∀ z ∈ Set.range p, convexHull ℝ (Set.range p) ⊆ Metric.closedBall z d := by
      intro z hz
      refine convexHull_min ?_ (convex_closedBall z d)
      rintro w ⟨j, rfl⟩
      rcases hz with ⟨i, rfl⟩
      simpa [Metric.mem_closedBall, dist_comm] using hle i j
    have hy' : convexHull ℝ (Set.range p) ⊆ Metric.closedBall y d := by
      refine convexHull_min ?_ (convex_closedBall y d)
      rintro z hz
      have := hsub z hz hy
      simpa [Metric.mem_closedBall, dist_comm] using this
    exact hy' hx
  · rcases heq with ⟨i, j, hij⟩
    have hi : p i ∈ convexHull ℝ (Set.range p) := subset_convexHull ℝ _ ⟨i, rfl⟩
    have hj : p j ∈ convexHull ℝ (Set.range p) := subset_convexHull ℝ _ ⟨j, rfl⟩
    rw [← hij]
    exact Metric.dist_le_diam_of_mem hbd hi hj

private lemma convex_lin_le (ℓ : Plane →ₗ[ℝ] ℝ) (c : ℝ) : Convex ℝ {p : Plane | ℓ p ≤ c} := by
  intro x hx y hy a b ha hb hab
  change ℓ (a • x + b • y) ≤ c
  simp only [map_add, map_smul, smul_eq_mul]
  change ℓ x ≤ c at hx
  change ℓ y ≤ c at hy
  calc a * ℓ x + b * ℓ y ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = c := by linear_combination c * hab

private lemma convex_lin_ge (ℓ : Plane →ₗ[ℝ] ℝ) (c : ℝ) : Convex ℝ {p : Plane | c ≤ ℓ p} := by
  intro x hx y hy a b ha hb hab
  change c ≤ ℓ (a • x + b • y)
  simp only [map_add, map_smul, smul_eq_mul]
  change c ≤ ℓ x at hx
  change c ≤ ℓ y at hy
  calc c = a * c + b * c := by linear_combination -c * hab
    _ ≤ a * ℓ x + b * ℓ y :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- Four points in the plane are convexly independent if each is strictly separated from the other
three by a linear functional. -/
private lemma convexIndependent_four_of_sep (p : Fin 4 → Plane)
    (hsep : ∀ i : Fin 4, ∃ (ℓ : Plane →ₗ[ℝ] ℝ), ∀ j : Fin 4, j ≠ i → ℓ (p j) < ℓ (p i)) :
    ConvexIndependent ℝ p := by
  rw [convexIndependent_iff_notMem_convexHull_sdiff]
  intro i s hi
  obtain ⟨ℓ, hℓ⟩ := hsep i
  have hfin : (Finset.univ.erase i).Nonempty := by
    fin_cases i <;> decide
  obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image (Finset.univ.erase i) (fun j => ℓ (p j)) hfin
  have hj0_ne : j0 ≠ i := (Finset.mem_erase.mp hj0).1
  have hlt : ℓ (p j0) < ℓ (p i) := hℓ j0 hj0_ne
  have hsub : convexHull ℝ (p '' (s \ {i})) ⊆ {q : Plane | ℓ q ≤ ℓ (p j0)} := by
    refine convexHull_min ?_ (convex_lin_le ℓ _)
    rintro q ⟨j, ⟨_, hj⟩, rfl⟩
    exact hmax j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
  have hle : ℓ (p i) ≤ ℓ (p j0) := hsub hi
  linarith

/-- Two sets separated by a nonzero linear functional have disjoint interiors. -/
private lemma disjoint_interior_of_lin_sep (ℓ : Plane →ₗ[ℝ] ℝ) (v : Plane) (hv : 0 < ℓ v)
    (c : ℝ) {S₁ S₂ : Set Plane} (h1 : ∀ p ∈ S₁, ℓ p ≤ c) (h2 : ∀ p ∈ S₂, c ≤ ℓ p) :
    Disjoint (interior S₁) (interior S₂) := by
  rw [Set.disjoint_left]
  intro p hp1 hp2
  obtain ⟨r1, hr1, hball1⟩ := Metric.isOpen_iff.mp isOpen_interior p hp1
  obtain ⟨r2, hr2, hball2⟩ := Metric.isOpen_iff.mp isOpen_interior p hp2
  have hvpos : 0 < ‖v‖ := by
    by_contra h
    push Not at h
    have : v = 0 := norm_le_zero_iff.mp h
    simp [this] at hv
  let ε : ℝ := min r1 r2 / (2 * ‖v‖)
  have hεpos : 0 < ε := by positivity
  have hεnorm : ε * ‖v‖ < r1 ∧ ε * ‖v‖ < r2 := by
    have hlt : ε * ‖v‖ = min r1 r2 / 2 := by
      dsimp [ε]
      field_simp [hvpos.ne']
    constructor <;> [linarith [min_le_left r1 r2]; linarith [min_le_right r1 r2]]
  have hm1 : p + ε • v ∈ S₁ := interior_subset (hball1 (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hεpos.le]
    exact hεnorm.1))
  have hm2 : p - ε • v ∈ S₂ := interior_subset (hball2 (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hεpos.le]
    exact hεnorm.2))
  have h1' := h1 _ hm1
  have h2' := h2 _ hm2
  simp only [map_add, map_sub, map_smul, smul_eq_mul] at h1' h2'
  nlinarith

/-- Membership of a point in the convex hull of four points via explicit nonnegative weights. -/
private lemma mem_convexHull_four {p0 p1 p2 p3 q : Plane}
    {w0 w1 w2 w3 : ℝ} (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3)
    (hsum : w0 + w1 + w2 + w3 = 1) (hq : w0 • p0 + w1 • p1 + w2 • p2 + w3 • p3 = q) :
    q ∈ convexHull ℝ (Set.range ![p0, p1, p2, p3]) := by
  have h := (convex_convexHull ℝ (Set.range ![p0, p1, p2, p3])).sum_mem
    (t := Finset.univ) (w := ![w0, w1, w2, w3]) (z := ![p0, p1, p2, p3])
    (fun i _ => by fin_cases i <;> assumption)
    (by simpa [Fin.sum_univ_four, add_assoc] using hsum)
    (fun i _ => subset_convexHull ℝ _ ⟨i, rfl⟩)
  rw [← hq]
  simpa [Fin.sum_univ_four, ← add_assoc] using h

private lemma convexHull_four_subset {p0 p1 p2 p3 : Plane} {S : Set Plane}
    (hS : Convex ℝ S) (h0 : p0 ∈ S) (h1 : p1 ∈ S) (h2 : p2 ∈ S) (h3 : p3 ∈ S) :
    convexHull ℝ (Set.range ![p0, p1, p2, p3]) ⊆ S := by
  refine convexHull_min ?_ hS
  rintro q ⟨i, rfl⟩
  fin_cases i <;> assumption

/-- A positive similarity on `Plane` constructed from an origin, scale factor, and orthonormal
frame `(e1, e2)` where `e2` is a `±90°` rotation of `e1`. -/
private lemma transfer_similarity (o e1 : Plane) (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1)
    (c : ℝ) (hc : 0 < c) (h1 : e1 0 ^ 2 + e1 1 ^ 2 = 1)
    {n : ℕ} {T₀ T : Set Plane}
    (hfT : (fun z : Plane =>
      o + c • pt (z 0 * e1 0 - sgn * z 1 * e1 1) (z 0 * e1 1 + sgn * z 1 * e1 0)) '' T₀ = T)
    (h : ∃ Q : Fin n → Set Plane,
      (∀ i, IsStrictlyConvexQuadrilateral (Q i)) ∧
      (⋃ i, Q i) = T₀ ∧
      Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))) ∧
      ∃ d : ℝ, ∀ i, Metric.diam (Q i) = d) :
    ∃ Q : Fin n → Set Plane,
      (∀ i, IsStrictlyConvexQuadrilateral (Q i)) ∧
      (⋃ i, Q i) = T ∧
      Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))) ∧
      ∃ d : ℝ, ∀ i, Metric.diam (Q i) = d := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  let U : Plane →ₗᵢ[ℝ] Plane :=
    { toFun := fun z => pt (z 0 * e1 0 - sgn * z 1 * e1 1) (z 0 * e1 1 + sgn * z 1 * e1 0)
      map_add' := fun z w => plane_ext (by simp; ring) (by simp; ring)
      map_smul' := fun r z => plane_ext (by simp; ring) (by simp; ring)
      norm_map' := fun z => by
        have hs : ‖pt (z 0 * e1 0 - sgn * z 1 * e1 1) (z 0 * e1 1 + sgn * z 1 * e1 0)‖ ^ 2 =
            ‖z‖ ^ 2 := by
          rw [norm_sq_eq, norm_sq_eq]
          simp only [pt_apply_zero, pt_apply_one]
          linear_combination (z 0 ^ 2 + z 1 ^ 2) * h1 + (z 1 ^ 2 * (e1 0 ^ 2 + e1 1 ^ 2)) * hsgn2
        change ‖pt _ _‖ = ‖z‖
        nlinarith [norm_nonneg z,
          norm_nonneg (pt (z 0 * e1 0 - sgn * z 1 * e1 1) (z 0 * e1 1 + sgn * z 1 * e1 0))] }
  let Uinv : Plane →ₗ[ℝ] Plane :=
    { toFun := fun z => pt (z 0 * e1 0 + z 1 * e1 1) (sgn * (z 1 * e1 0 - z 0 * e1 1))
      map_add' := fun z w => plane_ext (by simp; ring) (by simp; ring)
      map_smul' := fun r z => plane_ext (by simp; ring) (by simp; ring) }
  have hcomp1 : ∀ z : Plane, Uinv (U z) = z := fun z =>
    plane_ext
      (by simp only [Uinv, U, LinearMap.coe_mk, AddHom.coe_mk, LinearIsometry.coe_mk,
                     pt_apply_zero, pt_apply_one]
          linear_combination z 0 * h1)
      (by simp only [Uinv, U, LinearMap.coe_mk, AddHom.coe_mk, LinearIsometry.coe_mk,
                     pt_apply_zero, pt_apply_one]
          rcases hsgn with hs | hs <;> rw [hs] <;> linear_combination z 1 * h1)
  have hcomp2 : ∀ z : Plane, U (Uinv z) = z := fun z =>
    plane_ext
      (by simp only [Uinv, U, LinearMap.coe_mk, AddHom.coe_mk, LinearIsometry.coe_mk,
                     pt_apply_zero, pt_apply_one]
          rcases hsgn with hs | hs <;> rw [hs] <;> linear_combination z 0 * h1)
      (by simp only [Uinv, U, LinearMap.coe_mk, AddHom.coe_mk, LinearIsometry.coe_mk,
                     pt_apply_zero, pt_apply_one]
          rcases hsgn with hs | hs <;> rw [hs] <;> linear_combination z 1 * h1)
  let f : Plane →ᵃ[ℝ] Plane := AffineMap.const ℝ Plane o + c • U.toLinearMap.toAffineMap
  have hfeq : ∀ z : Plane, f z = o + c • U z := fun z => by simp [f]
  have hf_dist : ∀ z w : Plane, dist (f z) (f w) = c * dist z w := by
    intro z w
    simp [hfeq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, ← map_sub]
  let hf_homeo : Plane ≃ₜ Plane :=
    { toFun := fun z => o + c • U z
      invFun := fun z => Uinv (c⁻¹ • (z - o))
      left_inv := fun z => by simp [smul_smul, inv_mul_cancel₀ hc.ne', hcomp1]
      right_inv := fun z => by simp [hcomp2, smul_smul, mul_inv_cancel₀ hc.ne']
      continuous_toFun := continuous_const.add (U.continuous.const_smul c)
      continuous_invFun := Uinv.continuous_of_finiteDimensional.comp
        ((continuous_id.sub continuous_const).const_smul c⁻¹) }
  have hf_homeo_eq : (hf_homeo : Plane → Plane) = f := by
    funext z; simp [hf_homeo, hfeq]
  obtain ⟨Q, hQconv, hQunion, hQdisj, d, hQdiam⟩ := h
  refine ⟨fun i => f '' Q i, ?_, ?_, ?_, c * d, ?_⟩
  · intro i
    obtain ⟨p, hp, hQp⟩ := hQconv i
    refine ⟨f ∘ p, ?_, ?_⟩
    · rw [convexIndependent_iff_notMem_convexHull_sdiff] at hp ⊢
      intro j s hj
      rw [Set.image_comp, ← AffineMap.image_convexHull] at hj
      rcases hj with ⟨q, hq, hfq⟩
      have heq : q = p j := hf_homeo.injective (by simpa [hf_homeo_eq] using hfq)
      exact hp j s (heq ▸ hq)
    · dsimp only
      rw [hQp, Set.range_comp, ← AffineMap.image_convexHull]
  · rw [← Set.image_iUnion, hQunion]
    exact hfT
  · intro i j hij
    have hdi := hQdisj hij
    rw [← hf_homeo_eq, ← hf_homeo.image_interior, ← hf_homeo.image_interior]
    exact Set.disjoint_image_of_injective hf_homeo.injective hdi
  · intro i
    have hbdQ : Bornology.IsBounded (Q i) := by
      obtain ⟨p, _, hQp⟩ := hQconv i
      rw [hQp]
      exact isBounded_convexHull.mpr (Set.finite_range p).isBounded
    have hbdfQ : Bornology.IsBounded (f '' Q i) := by
      obtain ⟨R, hR⟩ := hbdQ.subset_closedBall 0
      refine (Metric.isBounded_closedBall (x := f 0) (r := c * R)).subset ?_
      rintro _ ⟨x, hx, rfl⟩
      have : dist x 0 ≤ R := hR hx
      rw [Metric.mem_closedBall, hf_dist]
      gcongr
    have hdiam : Metric.diam (f '' Q i) = c * Metric.diam (Q i) := by
      apply le_antisymm
      · refine Metric.diam_le_of_forall_dist_le (mul_nonneg hc.le Metric.diam_nonneg) ?_
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        rw [hf_dist]
        gcongr
        exact Metric.dist_le_diam_of_mem hbdQ hx hy
      · have hmul : Metric.diam (Q i) ≤ Metric.diam (f '' Q i) / c := by
          refine Metric.diam_le_of_forall_dist_le (div_nonneg Metric.diam_nonneg hc.le) ?_
          intro x hx y hy
          rw [le_div_iff₀ hc, mul_comm, ← hf_dist]
          exact Metric.dist_le_diam_of_mem hbdfQ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        have hmul' := (le_div_iff₀ hc).mp hmul
        rwa [mul_comm] at hmul'
    rw [hdiam, hQdiam i]

set_option maxHeartbeats 800000 in
/-- Standard triangle `T₀ = conv{(0,0), (1,0), (x,y)}` with `y > 0`, `0 < x ≤ 1/2`,
`x^2 + y^2 ≤ 2x ≤ 1`, and given parameters `(u, v, s)` satisfying the equal-diameter conditions
can be partitioned into `k + 2` strictly convex quadrilaterals of diameter `1 - u`. -/
private lemma partition_standard_triangle (k : ℕ) (hk : 1 ≤ k) (x y u v s : ℝ)
    (hy : 0 < y) (hx_pos : 0 < x) (hx_le : x ≤ 1 / 2)
    (hb2_le_2x : x ^ 2 + y ^ 2 ≤ 2 * x)
    (hu_pos : 0 < u) (hu_lt : u < 1 / 2)
    (hv_pos : 0 < v) (_hv_le_u : v ≤ u)
    (hs_pos : 0 < s) (hs_lt : s < 1 - u - v)
    (hP_eq : u ^ 2 + (v / k) ^ 2 * (x ^ 2 + y ^ 2) + 2 * u * (v / k) * x = (1 - u) ^ 2)
    (hQC_diam :
      (1 - v) ^ 2 * (x ^ 2 + y ^ 2) ≤ (1 - u) ^ 2 ∧
      (1 - v - s) ^ 2 * ((1 - x) ^ 2 + y ^ 2) ≤ (1 - u) ^ 2 ∧
      u ^ 2 + (1 - v) ^ 2 * (x ^ 2 + y ^ 2) - 2 * u * (1 - v) * x ≤ (1 - u) ^ 2 ∧
      (1 - v - s) ^ 2 + s ^ 2 * (x ^ 2 + y ^ 2) + 2 * s * (1 - v - s) * x ≤ (1 - u) ^ 2 ∧
      ((1 - v) ^ 2 * (x ^ 2 + y ^ 2) = (1 - u) ^ 2 ∨
       (1 - v - s) ^ 2 + s ^ 2 * (x ^ 2 + y ^ 2) + 2 * s * (1 - v - s) * x = (1 - u) ^ 2)) :
    let A := pt 0 0
    let B := pt 1 0
    let C := pt x y
    ∃ Q : Fin (k + 2) → Set Plane,
      (∀ i, IsStrictlyConvexQuadrilateral (Q i)) ∧
      (⋃ i, Q i) = convexHull ℝ (Set.range ![A, B, C]) ∧
      Pairwise (fun i j => Disjoint (interior (Q i)) (interior (Q j))) ∧
      ∃ d : ℝ, ∀ i, Metric.diam (Q i) = d := by
  intro A B C
  let b2 : ℝ := x ^ 2 + y ^ 2
  let a2 : ℝ := (1 - x) ^ 2 + y ^ 2
  have hb2_pos : 0 < b2 := by dsimp [b2]; positivity
  have hb2_le1 : b2 ≤ 1 := by dsimp [b2]; linarith
  have ha2_le1 : a2 ≤ 1 := by dsimp [a2]; nlinarith
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hd_pos : 0 < 1 - u := by linarith
  have h1uvs_pos : 0 < 1 - u - v - s := by linarith
  have h1vs_pos : 0 < 1 - v - s := by linarith
  have h1v_pos : 0 < 1 - v := by linarith
  have hvs_pos : 0 < v + s := by linarith
  have hx_le_b : x ≤ Real.sqrt b2 := by
    have : x ^ 2 ≤ b2 := by dsimp [b2]; nlinarith
    simpa [Real.sqrt_sq hx_pos.le] using Real.sqrt_le_sqrt this
  have hb_le1 : Real.sqrt b2 ≤ 1 := by simpa using Real.sqrt_le_sqrt hb2_le1
  have hOD_le : (1 - u - v - s) ^ 2 + s ^ 2 * b2 + 2 * (1 - u - v - s) * s * x ≤ (1 - u) ^ 2 := by
    have h1 : (1 - u - v - s) ^ 2 + s ^ 2 * b2 + 2 * (1 - u - v - s) * s * x ≤
        ((1 - u - v - s) + s * Real.sqrt b2) ^ 2 := by
      have hsq : Real.sqrt b2 ^ 2 = b2 := Real.sq_sqrt hb2_pos.le
      have hterm : 2 * (1 - u - v - s) * s * x ≤ 2 * (1 - u - v - s) * s * Real.sqrt b2 := by
        have : 0 ≤ 2 * (1 - u - v - s) * s := by positivity
        exact mul_le_mul_of_nonneg_left hx_le_b this
      calc (1 - u - v - s) ^ 2 + s ^ 2 * b2 + 2 * (1 - u - v - s) * s * x
          ≤ (1 - u - v - s) ^ 2 + s ^ 2 * Real.sqrt b2 ^ 2 + 2 * (1 - u - v - s) * s * Real.sqrt b2 := by
            rw [hsq]; linarith
        _ = ((1 - u - v - s) + s * Real.sqrt b2) ^ 2 := by ring
    have h2 : (1 - u - v - s) + s * Real.sqrt b2 ≤ 1 - u := by
      have : s * Real.sqrt b2 ≤ s * 1 := mul_le_mul_of_nonneg_left hb_le1 hs_pos.le
      linarith
    have h3 : 0 ≤ (1 - u - v - s) + s * Real.sqrt b2 := by positivity
    exact h1.trans (pow_le_pow_left₀ h3 h2 2)
  -- Barycentric coordinate map (μ, ν) ↦ μ • B + ν • C
  let mkPt (μ ν : ℝ) : Plane := pt (μ + ν * x) (ν * y)
  let μL : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun p => p 0 - (x / y) * p 1
      map_add' := fun p q => by simp; ring
      map_smul' := fun r p => by simp; ring }
  let νL : Plane →ₗ[ℝ] ℝ :=
    { toFun := fun p => p 1 / y
      map_add' := fun p q => by simp; ring
      map_smul' := fun r p => by simp; ring }
  let odL : Plane →ₗ[ℝ] ℝ := s • μL - (1 - u - v - s) • νL
  let odC : ℝ := s * u - (1 - u - v - s) * v
  have hμ_mk : ∀ μ ν, μL (mkPt μ ν) = μ := fun μ ν => by
    simp only [μL, mkPt, LinearMap.coe_mk, AddHom.coe_mk, pt_apply_zero, pt_apply_one]
    field_simp [hy.ne']
    ring
  have hν_mk : ∀ μ ν, νL (mkPt μ ν) = ν := fun μ ν => by
    simp only [νL, mkPt, LinearMap.coe_mk, AddHom.coe_mk, pt_apply_one]
    field_simp [hy.ne']
  have hμν_mk : ∀ μ ν, (μL + νL) (mkPt μ ν) = μ + ν := fun μ ν => by
    simp [hμ_mk, hν_mk]
  have hod_mk : ∀ μ ν, odL (mkPt μ ν) = s * μ - (1 - u - v - s) * ν := fun μ ν => by
    simp [odL, hμ_mk, hν_mk]
  have hmk_eq : ∀ p : Plane, mkPt (μL p) (νL p) = p := fun p => by
    apply plane_ext
    · simp only [mkPt, μL, νL, LinearMap.coe_mk, AddHom.coe_mk, pt_apply_zero]
      field_simp [hy.ne']
      ring
    · simp only [mkPt, νL, LinearMap.coe_mk, AddHom.coe_mk, pt_apply_one]
      field_simp [hy.ne']
  have hdist_mk : ∀ μ1 ν1 μ2 ν2,
      dist (mkPt μ1 ν1) (mkPt μ2 ν2) ^ 2 =
        (μ1 - μ2) ^ 2 + (ν1 - ν2) ^ 2 * b2 + 2 * (μ1 - μ2) * (ν1 - ν2) * x := fun μ1 ν1 μ2 ν2 => by
    rw [dist_sq_eq]
    simp only [mkPt, pt_apply_zero, pt_apply_one, b2]
    ring
  have hdist_mk_le : ∀ μ1 ν1 μ2 ν2,
      dist (mkPt μ1 ν1) (mkPt μ2 ν2) ≤ 1 - u ↔
        (μ1 - μ2) ^ 2 + (ν1 - ν2) ^ 2 * b2 + 2 * (μ1 - μ2) * (ν1 - ν2) * x ≤ (1 - u) ^ 2 := by
    intro μ1 ν1 μ2 ν2
    rw [← hdist_mk]
    exact ⟨fun h => pow_le_pow_left₀ dist_nonneg h 2,
           fun h => le_of_sq_le_sq h hd_pos.le⟩
  have hdist_mk_eq : ∀ μ1 ν1 μ2 ν2,
      (μ1 - μ2) ^ 2 + (ν1 - ν2) ^ 2 * b2 + 2 * (μ1 - μ2) * (ν1 - ν2) * x = (1 - u) ^ 2 →
      dist (mkPt μ1 ν1) (mkPt μ2 ν2) = 1 - u := by
    intro μ1 ν1 μ2 ν2 h
    rw [← hdist_mk] at h
    exact le_antisymm (le_of_sq_le_sq h.le hd_pos.le) (le_of_sq_le_sq h.ge dist_nonneg)
  have hmem_tri : ∀ μ ν, 0 ≤ μ → 0 ≤ ν → μ + ν ≤ 1 →
      mkPt μ ν ∈ convexHull ℝ (Set.range ![A, B, C]) := by
    intro μ ν hμ hν hμν
    have hsum : (1 - μ - ν) + μ + ν = 1 := by ring
    have h := (convex_convexHull ℝ (Set.range ![A, B, C])).sum_mem
      (t := Finset.univ) (w := ![1 - μ - ν, μ, ν]) (z := ![A, B, C])
      (fun r _ => by fin_cases r <;> dsimp <;> linarith)
      (by simpa [Fin.sum_univ_three, add_assoc] using hsum)
      (fun r _ => subset_convexHull ℝ _ ⟨r, rfl⟩)
    have hpt : (1 - μ - ν) • A + μ • B + ν • C = mkPt μ ν :=
      plane_ext (by simp [A, B, C, mkPt]) (by simp [A, B, C, mkPt])
    simpa [Fin.sum_univ_three, add_assoc, hpt] using h
  have hT0_coords : ∀ p ∈ convexHull ℝ (Set.range ![A, B, C]),
      0 ≤ μL p ∧ 0 ≤ νL p ∧ μL p + νL p ≤ 1 := by
    intro p hp
    have hsub : convexHull ℝ (Set.range ![A, B, C]) ⊆
        ({q | 0 ≤ μL q} ∩ {q | 0 ≤ νL q}) ∩ {q | (μL + νL) q ≤ 1} := by
      refine convexHull_min ?_ (((convex_lin_ge μL 0).inter (convex_lin_ge νL 0)).inter
        (convex_lin_le (μL + νL) 1))
      rintro q ⟨r, rfl⟩
      have hA : A = mkPt 0 0 := plane_ext (by simp [A, mkPt]) (by simp [A, mkPt])
      have hB : B = mkPt 1 0 := plane_ext (by simp [B, mkPt]) (by simp [B, mkPt])
      have hC : C = mkPt 0 1 := plane_ext (by simp [C, mkPt]) (by simp [C, mkPt])
      fin_cases r
      · change (0 ≤ μL A ∧ 0 ≤ νL A) ∧ (μL + νL) A ≤ 1
        simp [hA, hμ_mk, hν_mk]
      · change (0 ≤ μL B ∧ 0 ≤ νL B) ∧ (μL + νL) B ≤ 1
        simp [hB, hμ_mk, hν_mk]
      · change (0 ≤ μL C ∧ 0 ≤ νL C) ∧ (μL + νL) C ≤ 1
        simp [hC, hμ_mk, hν_mk]
    have ⟨⟨h1, h2⟩, h3⟩ := hsub hp
    exact ⟨h1, h2, h3⟩
  let w : ℝ := v / k
  have hw_pos : 0 < w := div_pos hv_pos hk_pos
  let pv (i : Fin (k + 2)) : Fin 4 → Plane :=
    if i.val < k then
      let tj := (i.val : ℝ) * w
      let tj1 := ((i.val + 1 : ℕ) : ℝ) * w
      ![mkPt 0 tj, mkPt u tj, mkPt u tj1, mkPt 0 tj1]
    else if i.val = k then
      ![mkPt 1 0, mkPt (1 - v - s) (v + s), mkPt u v, mkPt u 0]
    else
      ![mkPt 0 1, mkPt 0 v, mkPt u v, mkPt (1 - v - s) (v + s)]
  let Q (i : Fin (k + 2)) : Set Plane := convexHull ℝ (Set.range (pv i))
  have ht_le_v : ∀ j : ℕ, j < k → ((j + 1 : ℕ) : ℝ) * w ≤ v := by
    intro j hj
    have hjk : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show j + 1 ≤ k by omega)
    dsimp [w]
    rw [mul_div_assoc', div_le_iff₀ hk_pos]
    nlinarith
  -- Linear bounds on each piece for interior disjointness
  have hQ_μ_le : ∀ i : Fin (k + 2), i.val < k → ∀ p ∈ Q i, μL p ≤ u := by
    intro i hi p hp
    have : Q i ⊆ {q | μL q ≤ u} := by
      dsimp [Q, pv]; simp only [hi, ↓reduceIte]
      exact convexHull_four_subset (convex_lin_le μL u)
        (by simp [hμ_mk]; linarith) (by simp [hμ_mk]) (by simp [hμ_mk]) (by simp [hμ_mk]; linarith)
    exact this hp
  have hQ_ν_bounds : ∀ i : Fin (k + 2), i.val < k → ∀ p ∈ Q i,
      (i.val : ℝ) * w ≤ νL p ∧ νL p ≤ ((i.val + 1 : ℕ) : ℝ) * w := by
    intro i hi p hp
    have hstep : (i.val : ℝ) * w ≤ ((i.val + 1 : ℕ) : ℝ) * w := by
      have : (i.val : ℝ) * w + w = ((i.val + 1 : ℕ) : ℝ) * w := by push_cast; ring
      linarith
    have hsub : Q i ⊆ {q | (i.val : ℝ) * w ≤ νL q} ∩ {q | νL q ≤ ((i.val + 1 : ℕ) : ℝ) * w} := by
      change convexHull ℝ (Set.range (pv i)) ⊆ _
      dsimp [pv]; rw [if_pos hi]
      refine convexHull_four_subset ((convex_lin_ge νL _).inter (convex_lin_le νL _)) ?_ ?_ ?_ ?_
      · exact ⟨by change _ ≤ νL (mkPt _ _); rw [hν_mk], by change νL (mkPt _ _) ≤ _; rw [hν_mk]; exact hstep⟩
      · exact ⟨by change _ ≤ νL (mkPt _ _); rw [hν_mk], by change νL (mkPt _ _) ≤ _; rw [hν_mk]; exact hstep⟩
      · exact ⟨by change _ ≤ νL (mkPt _ _); rw [hν_mk]; exact hstep, by change νL (mkPt _ _) ≤ _; rw [hν_mk]⟩
      · exact ⟨by change _ ≤ νL (mkPt _ _); rw [hν_mk]; exact hstep, by change νL (mkPt _ _) ≤ _; rw [hν_mk]⟩
    exact hsub hp
  have hQB_bounds : ∀ i : Fin (k + 2), i.val = k → ∀ p ∈ Q i, u ≤ μL p ∧ odC ≤ odL p := by
    intro i hi p hp
    have hnk : ¬ i.val < k := by omega
    have hsub : Q i ⊆ {q | u ≤ μL q} ∩ {q | odC ≤ odL q} := by
      change convexHull ℝ (Set.range (pv i)) ⊆ _
      dsimp [pv]; rw [if_neg hnk, if_pos hi]
      refine convexHull_four_subset ((convex_lin_ge μL u).inter (convex_lin_ge odL odC)) ?_ ?_ ?_ ?_
      · refine ⟨by change u ≤ μL (mkPt 1 0); rw [hμ_mk]; linarith, ?_⟩
        change odC ≤ odL (mkPt 1 0); rw [hod_mk]; dsimp [odC]
        linarith [mul_nonneg hs_pos.le (show 0 ≤ 1 - u by linarith),
                  mul_nonneg h1uvs_pos.le hv_pos.le]
      · refine ⟨by change u ≤ μL (mkPt (1 - v - s) (v + s)); rw [hμ_mk]; linarith, ?_⟩
        change odC ≤ odL (mkPt (1 - v - s) (v + s)); rw [hod_mk]; dsimp [odC]
        linarith
      · refine ⟨by change u ≤ μL (mkPt u v); rw [hμ_mk], ?_⟩
        change odC ≤ odL (mkPt u v); rw [hod_mk]
      · refine ⟨by change u ≤ μL (mkPt u 0); rw [hμ_mk], ?_⟩
        change odC ≤ odL (mkPt u 0); rw [hod_mk]; dsimp [odC]
        linarith [mul_nonneg h1uvs_pos.le hv_pos.le]
    exact hsub hp
  have hQC_bounds : ∀ i : Fin (k + 2), ¬ i.val < k → i.val ≠ k → ∀ p ∈ Q i,
      v ≤ νL p ∧ odL p ≤ odC := by
    intro i hnk hne p hp
    have hsub : Q i ⊆ {q | v ≤ νL q} ∩ {q | odL q ≤ odC} := by
      change convexHull ℝ (Set.range (pv i)) ⊆ _
      dsimp [pv]; rw [if_neg hnk, if_neg hne]
      refine convexHull_four_subset ((convex_lin_ge νL v).inter (convex_lin_le odL odC)) ?_ ?_ ?_ ?_
      · refine ⟨by change v ≤ νL (mkPt 0 1); rw [hν_mk]; linarith, ?_⟩
        change odL (mkPt 0 1) ≤ odC; rw [hod_mk]; dsimp [odC]
        linarith [mul_nonneg hs_pos.le hu_pos.le, mul_nonneg h1uvs_pos.le h1v_pos.le]
      · refine ⟨by change v ≤ νL (mkPt 0 v); rw [hν_mk], ?_⟩
        change odL (mkPt 0 v) ≤ odC; rw [hod_mk]; dsimp [odC]
        linarith [mul_nonneg hs_pos.le hu_pos.le]
      · refine ⟨by change v ≤ νL (mkPt u v); rw [hν_mk], ?_⟩
        change odL (mkPt u v) ≤ odC; rw [hod_mk]
      · refine ⟨by change v ≤ νL (mkPt (1 - v - s) (v + s)); rw [hν_mk]; linarith, ?_⟩
        change odL (mkPt (1 - v - s) (v + s)) ≤ odC; rw [hod_mk]; dsimp [odC]; linarith
    exact hsub hp
  refine ⟨Q, ?_, ?_, ?_, 1 - u, ?_⟩
  · -- 1. Each piece is a strictly convex quadrilateral
    intro i
    refine ⟨pv i, convexIndependent_four_of_sep (pv i) ?_, rfl⟩
    dsimp [pv]
    split_ifs with h1 h2
    · -- Parallelogram P_j: vertices (0,tj), (u,tj), (u,tj1), (0,tj1)
      intro r
      have htj : (i.val : ℝ) * w < ((i.val + 1 : ℕ) : ℝ) * w := by
        have : (i.val : ℝ) * w + w = ((i.val + 1 : ℕ) : ℝ) * w := by push_cast; ring
        linarith
      let rL := (1 / u) • μL
      let qL := (1 / w) • νL
      have hrL : ∀ μ ν, rL (mkPt μ ν) = μ / u := fun μ ν => by simp [rL, hμ_mk, div_eq_inv_mul]
      have hqL : ∀ μ ν, qL (mkPt μ ν) = ν / w := fun μ ν => by simp [qL, hν_mk, div_eq_inv_mul]
      have ht_eq0 : (i.val : ℝ) * w / w = (i.val : ℝ) := mul_div_cancel_right₀ _ hw_pos.ne'
      have ht_eq1 : ((i.val + 1 : ℕ) : ℝ) * w / w = (i.val : ℝ) + 1 := by
        rw [mul_div_cancel_right₀ _ hw_pos.ne']; push_cast; ring
      have hu_div : u / u = 1 := div_self hu_pos.ne'
      fin_cases r
      · refine ⟨-(rL + qL), fun t ht => ?_⟩
        fin_cases t
        · exact absurd rfl ht
        · change -(rL (mkPt u _) + qL (mkPt u _)) < -(rL (mkPt 0 _) + qL (mkPt 0 _))
          rw [hrL, hqL, hrL, hqL, hu_div, zero_div, ht_eq0]; linarith
        · change -(rL (mkPt u _) + qL (mkPt u _)) < -(rL (mkPt 0 _) + qL (mkPt 0 _))
          rw [hrL, hqL, hrL, hqL, hu_div, zero_div, ht_eq0, ht_eq1]; linarith
        · change -(rL (mkPt 0 _) + qL (mkPt 0 _)) < -(rL (mkPt 0 _) + qL (mkPt 0 _))
          rw [hrL, hqL, hrL, hqL, zero_div, ht_eq0, ht_eq1]; linarith
      · refine ⟨rL - qL, fun t ht => ?_⟩
        fin_cases t
        · change rL (mkPt 0 _) - qL (mkPt 0 _) < rL (mkPt u _) - qL (mkPt u _)
          rw [hrL, hqL, hrL, hqL, hu_div, zero_div, ht_eq0]; linarith
        · exact absurd rfl ht
        · change rL (mkPt u _) - qL (mkPt u _) < rL (mkPt u _) - qL (mkPt u _)
          rw [hrL, hqL, hrL, hqL, hu_div, ht_eq0, ht_eq1]; linarith
        · change rL (mkPt 0 _) - qL (mkPt 0 _) < rL (mkPt u _) - qL (mkPt u _)
          rw [hrL, hqL, hrL, hqL, hu_div, zero_div, ht_eq0, ht_eq1]; linarith
      · refine ⟨rL + qL, fun t ht => ?_⟩
        fin_cases t
        · change rL (mkPt 0 _) + qL (mkPt 0 _) < rL (mkPt u _) + qL (mkPt u _)
          rw [hrL, hqL, hrL, hqL, hu_div, zero_div, ht_eq0, ht_eq1]; linarith
        · change rL (mkPt u _) + qL (mkPt u _) < rL (mkPt u _) + qL (mkPt u _)
          rw [hrL, hqL, hrL, hqL, hu_div, ht_eq0, ht_eq1]; linarith
        · exact absurd rfl ht
        · change rL (mkPt 0 _) + qL (mkPt 0 _) < rL (mkPt u _) + qL (mkPt u _)
          rw [hrL, hqL, hrL, hqL, hu_div, zero_div, ht_eq1]; linarith
      · refine ⟨qL - rL, fun t ht => ?_⟩
        fin_cases t
        · change qL (mkPt 0 _) - rL (mkPt 0 _) < qL (mkPt 0 _) - rL (mkPt 0 _)
          rw [hrL, hqL, hrL, hqL, zero_div, ht_eq0, ht_eq1]; linarith
        · change qL (mkPt u _) - rL (mkPt u _) < qL (mkPt 0 _) - rL (mkPt 0 _)
          rw [hrL, hqL, hrL, hqL, hu_div, zero_div, ht_eq0, ht_eq1]; linarith
        · change qL (mkPt u _) - rL (mkPt u _) < qL (mkPt 0 _) - rL (mkPt 0 _)
          rw [hrL, hqL, hrL, hqL, hu_div, zero_div, ht_eq1]; linarith
        · exact absurd rfl ht
    · -- Quad Q_B = [B(1,0), D(1-v-s,v+s), O(u,v), F(u,0)]
      intro r
      fin_cases r
      · refine ⟨μL, fun t ht => ?_⟩
        fin_cases t
        · exact absurd rfl ht
        · change μL (mkPt (1 - v - s) (v + s)) < μL (mkPt 1 0); rw [hμ_mk, hμ_mk]; linarith
        · change μL (mkPt u v) < μL (mkPt 1 0); rw [hμ_mk, hμ_mk]; linarith
        · change μL (mkPt u 0) < μL (mkPt 1 0); rw [hμ_mk, hμ_mk]; linarith
      · refine ⟨νL, fun t ht => ?_⟩
        fin_cases t
        · change νL (mkPt 1 0) < νL (mkPt (1 - v - s) (v + s)); rw [hν_mk, hν_mk]; linarith
        · exact absurd rfl ht
        · change νL (mkPt u v) < νL (mkPt (1 - v - s) (v + s)); rw [hν_mk, hν_mk]; linarith
        · change νL (mkPt u 0) < νL (mkPt (1 - v - s) (v + s)); rw [hν_mk, hν_mk]; linarith
      · refine ⟨(1 - u - v - s) • νL - (v + s) • μL, fun t ht => ?_⟩
        fin_cases t
        · change ((1 - u - v - s) * νL (mkPt 1 0) - (v + s) * μL (mkPt 1 0)) <
                 ((1 - u - v - s) * νL (mkPt u v) - (v + s) * μL (mkPt u v))
          rw [hμ_mk, hν_mk, hμ_mk, hν_mk]
          linarith [mul_pos h1uvs_pos hv_pos, mul_pos hvs_pos (show 0 < 1 - u by linarith)]
        · change ((1 - u - v - s) * νL (mkPt (1 - v - s) (v + s)) - (v + s) * μL (mkPt (1 - v - s) (v + s))) <
                 ((1 - u - v - s) * νL (mkPt u v) - (v + s) * μL (mkPt u v))
          rw [hμ_mk, hν_mk, hμ_mk, hν_mk]
          linarith [mul_pos h1uvs_pos hv_pos]
        · exact absurd rfl ht
        · change ((1 - u - v - s) * νL (mkPt u 0) - (v + s) * μL (mkPt u 0)) <
                 ((1 - u - v - s) * νL (mkPt u v) - (v + s) * μL (mkPt u v))
          rw [hμ_mk, hν_mk, hμ_mk, hν_mk]
          linarith [mul_pos h1uvs_pos hv_pos]
      · refine ⟨-(μL + νL), fun t ht => ?_⟩
        fin_cases t
        · change -(μL (mkPt 1 0) + νL (mkPt 1 0)) < -(μL (mkPt u 0) + νL (mkPt u 0))
          rw [hμ_mk, hν_mk, hμ_mk, hν_mk]; linarith
        · change -(μL (mkPt (1 - v - s) (v + s)) + νL (mkPt (1 - v - s) (v + s))) <
                 -(μL (mkPt u 0) + νL (mkPt u 0))
          rw [hμ_mk, hν_mk, hμ_mk, hν_mk]; linarith
        · change -(μL (mkPt u v) + νL (mkPt u v)) < -(μL (mkPt u 0) + νL (mkPt u 0))
          rw [hμ_mk, hν_mk, hμ_mk, hν_mk]; linarith
        · exact absurd rfl ht
    · -- Quad Q_C = [C(0,1), E(0,v), O(u,v), D(1-v-s,v+s)]
      intro r
      fin_cases r
      · refine ⟨νL, fun t ht => ?_⟩
        fin_cases t
        · exact absurd rfl ht
        · change νL (mkPt 0 v) < νL (mkPt 0 1); rw [hν_mk, hν_mk]; linarith
        · change νL (mkPt u v) < νL (mkPt 0 1); rw [hν_mk, hν_mk]; linarith
        · change νL (mkPt (1 - v - s) (v + s)) < νL (mkPt 0 1); rw [hν_mk, hν_mk]; linarith
      · refine ⟨-(μL + νL), fun t ht => ?_⟩
        fin_cases t
        · change -(μL (mkPt 0 1) + νL (mkPt 0 1)) < -(μL (mkPt 0 v) + νL (mkPt 0 v))
          rw [hμ_mk, hν_mk, hμ_mk, hν_mk]; linarith
        · exact absurd rfl ht
        · change -(μL (mkPt u v) + νL (mkPt u v)) < -(μL (mkPt 0 v) + νL (mkPt 0 v))
          rw [hμ_mk, hν_mk, hμ_mk, hν_mk]; linarith
        · change -(μL (mkPt (1 - v - s) (v + s)) + νL (mkPt (1 - v - s) (v + s))) <
                 -(μL (mkPt 0 v) + νL (mkPt 0 v))
          rw [hμ_mk, hν_mk, hμ_mk, hν_mk]; linarith
      · refine ⟨s • μL - (1 - v - s) • νL, fun t ht => ?_⟩
        fin_cases t
        · change (s * μL (mkPt 0 1) - (1 - v - s) * νL (mkPt 0 1)) <
                 (s * μL (mkPt u v) - (1 - v - s) * νL (mkPt u v))
          rw [hμ_mk, hν_mk, hμ_mk, hν_mk]
          linarith [mul_pos hs_pos hu_pos, mul_pos h1vs_pos h1v_pos]
        · change (s * μL (mkPt 0 v) - (1 - v - s) * νL (mkPt 0 v)) <
                 (s * μL (mkPt u v) - (1 - v - s) * νL (mkPt u v))
          rw [hμ_mk, hν_mk, hμ_mk, hν_mk]
          linarith [mul_pos hs_pos hu_pos]
        · exact absurd rfl ht
        · change (s * μL (mkPt (1 - v - s) (v + s)) - (1 - v - s) * νL (mkPt (1 - v - s) (v + s))) <
                 (s * μL (mkPt u v) - (1 - v - s) * νL (mkPt u v))
          rw [hμ_mk, hν_mk, hμ_mk, hν_mk]
          linarith [mul_pos hs_pos hu_pos]
      · refine ⟨μL, fun t ht => ?_⟩
        fin_cases t
        · change μL (mkPt 0 1) < μL (mkPt (1 - v - s) (v + s)); rw [hμ_mk, hμ_mk]; linarith
        · change μL (mkPt 0 v) < μL (mkPt (1 - v - s) (v + s)); rw [hμ_mk, hμ_mk]; linarith
        · change μL (mkPt u v) < μL (mkPt (1 - v - s) (v + s)); rw [hμ_mk, hμ_mk]; linarith
        · exact absurd rfl ht
  · -- 2. Union equals T₀
    apply Set.Subset.antisymm
    · refine Set.iUnion_subset fun i => ?_
      change convexHull ℝ (Set.range (pv i)) ⊆ _
      dsimp [pv]
      split_ifs with h1 h2
      · have ht1 := ht_le_v i.val h1
        have ht0 : 0 ≤ (i.val : ℝ) * w := by positivity
        have ht_le : (i.val : ℝ) * w ≤ ((i.val + 1 : ℕ) : ℝ) * w := by
          have : (i.val : ℝ) * w + w = ((i.val + 1 : ℕ) : ℝ) * w := by push_cast; ring
          linarith
        refine convexHull_four_subset (convex_convexHull ℝ _) ?_ ?_ ?_ ?_
        · exact hmem_tri 0 _ le_rfl ht0 (by linarith)
        · exact hmem_tri u _ hu_pos.le ht0 (by linarith)
        · exact hmem_tri u _ hu_pos.le (by positivity) (by linarith)
        · exact hmem_tri 0 _ le_rfl (by positivity) (by linarith)
      · refine convexHull_four_subset (convex_convexHull ℝ _) ?_ ?_ ?_ ?_
        · exact hmem_tri 1 0 (by norm_num) le_rfl (by norm_num)
        · exact hmem_tri (1 - v - s) (v + s) h1vs_pos.le hvs_pos.le (by linarith)
        · exact hmem_tri u v hu_pos.le hv_pos.le (by linarith)
        · exact hmem_tri u 0 hu_pos.le le_rfl (by linarith)
      · refine convexHull_four_subset (convex_convexHull ℝ _) ?_ ?_ ?_ ?_
        · exact hmem_tri 0 1 le_rfl (by norm_num) (by norm_num)
        · exact hmem_tri 0 v le_rfl hv_pos.le (by linarith)
        · exact hmem_tri u v hu_pos.le hv_pos.le (by linarith)
        · exact hmem_tri (1 - v - s) (v + s) h1vs_pos.le hvs_pos.le (by linarith)
    · intro p hp
      obtain ⟨hμ0, hν0, hμν1⟩ := hT0_coords p hp
      let μ := μL p
      let ν := νL p
      have hmk_comb : ∀ {μ0 ν0 μ1 ν1 μ2 ν2 μ3 ν3 w0 w1 w2 w3 : ℝ},
          0 ≤ w0 → 0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 → w0 + w1 + w2 + w3 = 1 →
          w0 * μ0 + w1 * μ1 + w2 * μ2 + w3 * μ3 = μ →
          w0 * ν0 + w1 * ν1 + w2 * ν2 + w3 * ν3 = ν →
          p ∈ convexHull ℝ (Set.range ![mkPt μ0 ν0, mkPt μ1 ν1, mkPt μ2 ν2, mkPt μ3 ν3]) := by
        intro μ0 ν0 μ1 ν1 μ2 ν2 μ3 ν3 w0 w1 w2 w3 hw0 hw1 hw2 hw3 hsum hμeq hνeq
        refine mem_convexHull_four hw0 hw1 hw2 hw3 hsum ?_
        rw [← hmk_eq p]
        apply plane_ext
        · change w0 * (μ0 + ν0 * x) + w1 * (μ1 + ν1 * x) + w2 * (μ2 + ν2 * x) +
                 w3 * (μ3 + ν3 * x) = μ + ν * x
          linear_combination hμeq + x * hνeq
        · change w0 * (ν0 * y) + w1 * (ν1 * y) + w2 * (ν2 * y) + w3 * (ν3 * y) = ν * y
          linear_combination y * hνeq
      by_cases hP : μ ≤ u ∧ ν ≤ v
      · -- Falls in some parallelogram P_j
        let j : ℕ := min (k - 1) ⌊ν / w⌋₊
        have hj_lt : j < k := by omega
        have hfl_ge : (j : ℝ) ≤ ν / w := by
          have : (j : ℝ) ≤ (⌊ν / w⌋₊ : ℝ) := by exact_mod_cast (min_le_right _ _)
          exact this.trans (Nat.floor_le (div_nonneg hν0 hw_pos.le))
        have hfl_lt : ν / w ≤ ((j + 1 : ℕ) : ℝ) := by
          by_cases hcase : ⌊ν / w⌋₊ ≤ k - 1
          · have : j = ⌊ν / w⌋₊ := min_eq_right hcase
            rw [this]
            push_cast
            exact (Nat.lt_floor_add_one (ν / w)).le
          · have : j + 1 = k := by omega
            rw [this]
            have : ν / w ≤ v / w := div_le_div_of_nonneg_right hP.2 hw_pos.le
            have hvw : v / w = (k : ℝ) := by dsimp [w]; field_simp [hv_pos.ne', hk_pos.ne']
            linarith
        have hν_lo : (j : ℝ) * w ≤ ν := (le_div_iff₀ hw_pos).mp hfl_ge
        have hν_hi : ν ≤ ((j + 1 : ℕ) : ℝ) * w := (div_le_iff₀ hw_pos).mp hfl_lt
        refine Set.mem_iUnion.mpr ⟨⟨j, by omega⟩, ?_⟩
        change p ∈ convexHull ℝ (Set.range (pv ⟨j, by omega⟩))
        dsimp [pv]; rw [if_pos hj_lt]
        let α : ℝ := μ / u
        let β : ℝ := (ν - (j : ℝ) * w) / w
        have hα0 : 0 ≤ α := div_nonneg hμ0 hu_pos.le
        have hα1 : α ≤ 1 := (div_le_iff₀ hu_pos).mpr (by linarith [hP.1])
        have hβ0 : 0 ≤ β := div_nonneg (by linarith) hw_pos.le
        have hβ1 : β ≤ 1 := (div_le_iff₀ hw_pos).mpr (by push_cast at hν_hi; linarith)
        refine hmk_comb
          (w0 := (1 - α) * (1 - β)) (w1 := α * (1 - β)) (w2 := α * β) (w3 := (1 - α) * β)
          (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg hα0 (by linarith))
          (mul_nonneg hα0 hβ0)
          (mul_nonneg (by linarith) hβ0)
          (by ring)
          (by dsimp [α, β]; field_simp [hu_pos.ne', hw_pos.ne']; ring)
          (by dsimp [α, β]; field_simp [hu_pos.ne', hw_pos.ne']; push_cast; ring)
      · by_cases hQB : u ≤ μ ∧ odC ≤ s * μ - (1 - u - v - s) * ν
        · -- Falls in Q_B = [B(1,0), D(1-v-s,v+s), O(u,v), F(u,0)]
          refine Set.mem_iUnion.mpr ⟨⟨k, by omega⟩, ?_⟩
          change p ∈ convexHull ℝ (Set.range (pv ⟨k, by omega⟩))
          dsimp [pv]; rw [if_neg (lt_irrefl k), if_pos rfl]
          by_cases hdiag : (1 - u - v - s) * ν ≤ (v + s) * (μ - u)
          · -- Triangle F, B, D
            refine hmk_comb
              (w0 := ((v + s) * (μ - u) - (1 - u - v - s) * ν) / ((v + s) * (1 - u)))
              (w1 := ν / (v + s))
              (w2 := 0)
              (w3 := (1 - μ - ν) / (1 - u))
              (div_nonneg (by linarith) (mul_pos hvs_pos hd_pos).le)
              (div_nonneg hν0 hvs_pos.le)
              le_rfl
              (div_nonneg (by linarith) hd_pos.le)
              (by field_simp [hvs_pos.ne', hd_pos.ne']; ring)
              (by field_simp [hvs_pos.ne', hd_pos.ne']; ring)
              (by field_simp [hvs_pos.ne', hd_pos.ne']; ring)
          · -- Triangle F, D, O
            push Not at hdiag
            refine hmk_comb
              (w0 := 0)
              (w1 := (μ - u) / (1 - u - v - s))
              (w2 := ((1 - u - v - s) * ν - (v + s) * (μ - u)) / ((1 - u - v - s) * v))
              (w3 := (s * (μ - u) - (1 - u - v - s) * (ν - v)) / ((1 - u - v - s) * v))
              le_rfl
              (div_nonneg (by linarith) h1uvs_pos.le)
              (div_nonneg (by linarith) (mul_pos h1uvs_pos hv_pos).le)
              (div_nonneg (by dsimp [odC] at hQB; linarith) (mul_pos h1uvs_pos hv_pos).le)
              (by field_simp [h1uvs_pos.ne', hv_pos.ne']; ring)
              (by field_simp [h1uvs_pos.ne', hv_pos.ne']; ring)
              (by field_simp [h1uvs_pos.ne', hv_pos.ne']; ring)
        · -- Falls in Q_C = [C(0,1), E(0,v), O(u,v), D(1-v-s,v+s)]
          have hQC_cond : v ≤ ν ∧ s * μ - (1 - u - v - s) * ν ≤ odC := by
            by_cases hμu : μ ≤ u
            · have hνv : v < ν := by
                by_contra h; exact hP ⟨hμu, le_of_not_gt h⟩
              exact ⟨hνv.le, by dsimp [odC]; linarith [mul_nonpos_of_nonneg_of_nonpos hs_pos.le (show μ - u ≤ 0 by linarith), mul_nonneg h1uvs_pos.le (show 0 ≤ ν - v by linarith)]⟩
            · push Not at hμu
              have hod : s * μ - (1 - u - v - s) * ν < odC := by
                by_contra h; exact hQB ⟨hμu.le, le_of_not_gt h⟩
              have hνv : v < ν := by
                by_contra h
                have : (1 - u - v - s) * (ν - v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1uvs_pos.le (by linarith)
                have : 0 < s * (μ - u) := mul_pos hs_pos (by linarith)
                dsimp [odC] at hod; linarith
              exact ⟨hνv.le, hod.le⟩
          refine Set.mem_iUnion.mpr ⟨⟨k + 1, by omega⟩, ?_⟩
          change p ∈ convexHull ℝ (Set.range (pv ⟨k + 1, by omega⟩))
          dsimp [pv]; rw [if_neg (by omega), if_neg (by omega)]
          by_cases hdiag : s * μ ≤ (1 - v - s) * (ν - v)
          · -- Triangle E, D, C
            refine hmk_comb
              (w0 := ((1 - v - s) * (ν - v) - s * μ) / ((1 - v - s) * (1 - v)))
              (w1 := (1 - μ - ν) / (1 - v))
              (w2 := 0)
              (w3 := μ / (1 - v - s))
              (div_nonneg (by linarith) (mul_pos h1vs_pos h1v_pos).le)
              (div_nonneg (by linarith) h1v_pos.le)
              le_rfl
              (div_nonneg hμ0 h1vs_pos.le)
              (by field_simp [h1vs_pos.ne', h1v_pos.ne']; ring)
              (by field_simp [h1vs_pos.ne', h1v_pos.ne']; ring)
              (by field_simp [h1vs_pos.ne', h1v_pos.ne']; ring)
          · -- Triangle E, O, D
            push Not at hdiag
            refine hmk_comb
              (w0 := 0)
              (w1 := ((1 - u - v - s) * (ν - v) - s * (μ - u)) / (s * u))
              (w2 := (s * μ - (1 - v - s) * (ν - v)) / (s * u))
              (w3 := (ν - v) / s)
              le_rfl
              (div_nonneg (by dsimp [odC] at hQC_cond; linarith) (mul_pos hs_pos hu_pos).le)
              (div_nonneg (by linarith) (mul_pos hs_pos hu_pos).le)
              (div_nonneg (by linarith) hs_pos.le)
              (by field_simp [hs_pos.ne', hu_pos.ne']; ring)
              (by field_simp [hs_pos.ne', hu_pos.ne']; ring)
              (by field_simp [hs_pos.ne', hu_pos.ne']; ring)
  · -- 3. Pairwise disjoint interiors
    have hμ_v : 0 < μL (mkPt 1 0) := by simp [hμ_mk]
    have hν_v : 0 < νL (mkPt 0 1) := by simp [hν_mk]
    have hod_v : 0 < odL (mkPt 1 0) := by simp [hod_mk, hs_pos]
    intro i j hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine disjoint_interior_of_lin_sep νL (mkPt 0 1) hν_v (((i.val + 1 : ℕ) : ℝ) * w)
          (fun p hp => (hQ_ν_bounds i hi p hp).2)
          (fun p hp => ?_)
        have hstep : ((i.val + 1 : ℕ) : ℝ) * w ≤ (j.val : ℝ) * w :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.val + 1 ≤ j.val by omega)) hw_pos.le
        exact hstep.trans (hQ_ν_bounds j hj p hp).1
      · refine (disjoint_interior_of_lin_sep νL (mkPt 0 1) hν_v (((j.val + 1 : ℕ) : ℝ) * w)
          (fun p hp => (hQ_ν_bounds j hj p hp).2)
          (fun p hp => ?_)).symm
        have hstep : ((j.val + 1 : ℕ) : ℝ) * w ≤ (i.val : ℝ) * w :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (show j.val + 1 ≤ i.val by omega)) hw_pos.le
        exact hstep.trans (hQ_ν_bounds i hi p hp).1
    · by_cases hj2 : j.val = k
      · exact disjoint_interior_of_lin_sep μL (mkPt 1 0) hμ_v u
          (hQ_μ_le i hi) (fun p hp => (hQB_bounds j hj2 p hp).1)
      · exact disjoint_interior_of_lin_sep νL (mkPt 0 1) hν_v v
          (fun p hp => (hQ_ν_bounds i hi p hp).2.trans (ht_le_v i.val hi))
          (fun p hp => (hQC_bounds j hj hj2 p hp).1)
    · by_cases hi2 : i.val = k
      · exact (disjoint_interior_of_lin_sep μL (mkPt 1 0) hμ_v u
          (hQ_μ_le j hj) (fun p hp => (hQB_bounds i hi2 p hp).1)).symm
      · exact (disjoint_interior_of_lin_sep νL (mkPt 0 1) hν_v v
          (fun p hp => (hQ_ν_bounds j hj p hp).2.trans (ht_le_v j.val hj))
          (fun p hp => (hQC_bounds i hi hi2 p hp).1)).symm
    · by_cases hi2 : i.val = k
      · have hj2 : j.val ≠ k := by omega
        exact (disjoint_interior_of_lin_sep odL (mkPt 1 0) hod_v odC
          (fun p hp => (hQC_bounds j hj hj2 p hp).2)
          (fun p hp => (hQB_bounds i hi2 p hp).2)).symm
      · have hj2 : j.val = k := by omega
        exact disjoint_interior_of_lin_sep odL (mkPt 1 0) hod_v odC
          (fun p hp => (hQC_bounds i hi hi2 p hp).2)
          (fun p hp => (hQB_bounds j hj2 p hp).2)
  · -- 4. All pieces have diameter 1 - u
    have hle_sym : ∀ {μ1 ν1 μ2 ν2},
        dist (mkPt μ1 ν1) (mkPt μ2 ν2) ≤ 1 - u →
        dist (mkPt μ2 ν2) (mkPt μ1 ν1) ≤ 1 - u := fun h => by rwa [dist_comm]
    have hle_self : ∀ {μ1 ν1}, dist (mkPt μ1 ν1) (mkPt μ1 ν1) ≤ 1 - u := by
      intro μ1 ν1; simpa using hd_pos.le
    intro i
    refine diam_convexHull_range_eq (pv i) hd_pos.le ?_ ?_
    · intro r t
      dsimp [pv]
      split_ifs with h1 h2
      · -- Parallelogram P_j: (0, tj), (u, tj), (u, tj1), (0, tj1)
        have h_u : dist (mkPt 0 ((i.val : ℝ) * w)) (mkPt u ((i.val : ℝ) * w)) ≤ 1 - u := by
          rw [hdist_mk_le]; have : 0 ≤ (v / k) ^ 2 * b2 + 2 * u * (v / k) * x := by positivity
          change _ ≤ _; linarith [hP_eq]
        have h_w : dist (mkPt 0 ((i.val : ℝ) * w)) (mkPt 0 (((i.val + 1 : ℕ) : ℝ) * w)) ≤ 1 - u := by
          rw [hdist_mk_le]
          have ht : (i.val : ℝ) * w - ((i.val + 1 : ℕ) : ℝ) * w = -(v / k) := by dsimp [w]; push_cast; ring
          rw [ht]; have : 0 ≤ u ^ 2 + 2 * u * (v / k) * x := by positivity
          change _ ≤ _; nlinarith [hP_eq]
        have h_d1 : dist (mkPt 0 ((i.val : ℝ) * w)) (mkPt u (((i.val + 1 : ℕ) : ℝ) * w)) ≤ 1 - u := by
          rw [hdist_mk_le]
          have ht : (i.val : ℝ) * w - ((i.val + 1 : ℕ) : ℝ) * w = -(v / k) := by dsimp [w]; push_cast; ring
          rw [ht]; change _ ≤ _; dsimp [b2]; linarith [hP_eq]
        have h_d2 : dist (mkPt u ((i.val : ℝ) * w)) (mkPt 0 (((i.val + 1 : ℕ) : ℝ) * w)) ≤ 1 - u := by
          rw [hdist_mk_le]
          have ht : (i.val : ℝ) * w - ((i.val + 1 : ℕ) : ℝ) * w = -(v / k) := by dsimp [w]; push_cast; ring
          rw [ht]
          have hnn : 0 ≤ 4 * u * (v / k) * x := by positivity
          change _ ≤ _; dsimp [b2]; linarith [hP_eq]
        have h_u1 : dist (mkPt 0 (((i.val + 1 : ℕ) : ℝ) * w)) (mkPt u (((i.val + 1 : ℕ) : ℝ) * w)) ≤ 1 - u := by
          rw [hdist_mk_le]; have : 0 ≤ (v / k) ^ 2 * b2 + 2 * u * (v / k) * x := by positivity
          change _ ≤ _; linarith [hP_eq]
        have h_w1 : dist (mkPt u ((i.val : ℝ) * w)) (mkPt u (((i.val + 1 : ℕ) : ℝ) * w)) ≤ 1 - u := by
          rw [hdist_mk_le]
          have ht : (i.val : ℝ) * w - ((i.val + 1 : ℕ) : ℝ) * w = -(v / k) := by dsimp [w]; push_cast; ring
          rw [ht]; have : 0 ≤ u ^ 2 + 2 * u * (v / k) * x := by positivity
          change _ ≤ _; nlinarith [hP_eq]
        fin_cases r <;> fin_cases t <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        · exact hle_self
        · exact h_u
        · exact h_d1
        · exact h_w
        · exact hle_sym h_u
        · exact hle_self
        · exact h_w1
        · exact h_d2
        · exact hle_sym h_d1
        · exact hle_sym h_w1
        · exact hle_self
        · exact hle_sym h_u1
        · exact hle_sym h_w
        · exact hle_sym h_d2
        · exact h_u1
        · exact hle_self
      · -- Quad Q_B = [B(1,0), D(1-v-s,v+s), O(u,v), F(u,0)]
        have h_BD : dist (mkPt 1 0) (mkPt (1 - v - s) (v + s)) ≤ 1 - u := by
          rw [hdist_mk_le]
          have hid : (1 - (1 - v - s)) ^ 2 + (0 - (v + s)) ^ 2 * b2 +
              2 * (1 - (1 - v - s)) * (0 - (v + s)) * x = (v + s) ^ 2 * a2 := by
            dsimp [a2, b2]; ring
          rw [hid]
          calc (v + s) ^ 2 * a2 ≤ (v + s) ^ 2 * 1 := mul_le_mul_of_nonneg_left ha2_le1 (sq_nonneg _)
            _ = (v + s) ^ 2 := by ring
            _ ≤ (1 - u) ^ 2 := pow_le_pow_left₀ hvs_pos.le (by linarith) 2
        have h_BO : dist (mkPt 1 0) (mkPt u v) ≤ 1 - u := by
          rw [hdist_mk_le]
          have h1 : v ^ 2 * b2 ≤ v ^ 2 * (2 * x) := mul_le_mul_of_nonneg_left hb2_le_2x (sq_nonneg _)
          have h2 : v ^ 2 * (2 * x) - 2 * (1 - u) * v * x ≤ 0 := by
            have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * v * x by positivity)
              (show v - (1 - u) ≤ 0 by linarith)
            linarith
          linarith
        have h_BF : dist (mkPt 1 0) (mkPt u 0) ≤ 1 - u := by
          rw [hdist_mk_le]; ring_nf; rfl
        have h_DO : dist (mkPt (1 - v - s) (v + s)) (mkPt u v) ≤ 1 - u := by
          rw [hdist_mk_le]
          have hid : ((1 - v - s) - u) ^ 2 + ((v + s) - v) ^ 2 * b2 +
              2 * ((1 - v - s) - u) * ((v + s) - v) * x =
              (1 - u - v - s) ^ 2 + s ^ 2 * b2 + 2 * (1 - u - v - s) * s * x := by ring
          rw [hid]; exact hOD_le
        have h_DF : dist (mkPt (1 - v - s) (v + s)) (mkPt u 0) ≤ 1 - u := by
          rw [hdist_mk_le]
          let p' := 1 - u - v - s
          let q' := v + s
          have hid : (p' + q') ^ 2 - (((1 - v - s) - u) ^ 2 + ((v + s) - 0) ^ 2 * b2 +
              2 * ((1 - v - s) - u) * ((v + s) - 0) * x) =
              q' ^ 2 * (1 - b2) + 2 * p' * q' * (1 - x) := by dsimp [p', q']; ring
          have hpq : p' + q' = 1 - u := by dsimp [p', q']; ring
          have hnn : 0 ≤ q' ^ 2 * (1 - b2) + 2 * p' * q' * (1 - x) := by
            have := mul_nonneg (sq_nonneg q') (show 0 ≤ 1 - b2 by linarith)
            have := mul_nonneg (show 0 ≤ 2 * p' * q' by positivity) (show 0 ≤ 1 - x by linarith)
            linarith
          rw [← hpq]; linarith
        have h_OF : dist (mkPt u v) (mkPt u 0) ≤ 1 - u := by
          rw [hdist_mk_le]
          have hid : (u - u) ^ 2 + (v - 0) ^ 2 * b2 + 2 * (u - u) * (v - 0) * x = v ^ 2 * b2 := by ring
          rw [hid]
          calc v ^ 2 * b2 ≤ v ^ 2 * 1 := mul_le_mul_of_nonneg_left hb2_le1 (sq_nonneg _)
            _ = v ^ 2 := by ring
            _ ≤ (1 - u) ^ 2 := pow_le_pow_left₀ hv_pos.le (by linarith) 2
        fin_cases r <;> fin_cases t <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        · exact hle_self
        · exact h_BD
        · exact h_BO
        · exact h_BF
        · exact hle_sym h_BD
        · exact hle_self
        · exact h_DO
        · exact h_DF
        · exact hle_sym h_BO
        · exact hle_sym h_DO
        · exact hle_self
        · exact h_OF
        · exact hle_sym h_BF
        · exact hle_sym h_DF
        · exact hle_sym h_OF
        · exact hle_self
      · -- Quad Q_C = [C(0,1), E(0,v), O(u,v), D(1-v-s,v+s)]
        obtain ⟨hCE, hCD, hCO, hED, _⟩ := hQC_diam
        have h_CE : dist (mkPt 0 1) (mkPt 0 v) ≤ 1 - u := by
          rw [hdist_mk_le]; dsimp [b2]; linarith [hCE]
        have h_CO : dist (mkPt 0 1) (mkPt u v) ≤ 1 - u := by
          rw [hdist_mk_le]; dsimp [b2]; linarith [hCO]
        have h_CD : dist (mkPt 0 1) (mkPt (1 - v - s) (v + s)) ≤ 1 - u := by
          rw [hdist_mk_le]
          have hid : (0 - (1 - v - s)) ^ 2 + (1 - (v + s)) ^ 2 * b2 +
              2 * (0 - (1 - v - s)) * (1 - (v + s)) * x =
              (1 - v - s) ^ 2 * ((1 - x) ^ 2 + y ^ 2) := by dsimp [b2]; ring
          rw [hid]; exact hCD
        have h_EO : dist (mkPt 0 v) (mkPt u v) ≤ 1 - u := by
          rw [hdist_mk_le]
          have hid : (0 - u) ^ 2 + (v - v) ^ 2 * b2 + 2 * (0 - u) * (v - v) * x = u ^ 2 := by ring
          rw [hid]; exact pow_le_pow_left₀ hu_pos.le (by linarith) 2
        have h_ED : dist (mkPt 0 v) (mkPt (1 - v - s) (v + s)) ≤ 1 - u := by
          rw [hdist_mk_le]
          have hid : (0 - (1 - v - s)) ^ 2 + (v - (v + s)) ^ 2 * b2 +
              2 * (0 - (1 - v - s)) * (v - (v + s)) * x =
              (1 - v - s) ^ 2 + s ^ 2 * b2 + 2 * s * (1 - v - s) * x := by ring
          rw [hid]; dsimp [b2]; exact hED
        have h_OD : dist (mkPt u v) (mkPt (1 - v - s) (v + s)) ≤ 1 - u := by
          rw [hdist_mk_le]
          have hid : (u - (1 - v - s)) ^ 2 + (v - (v + s)) ^ 2 * b2 +
              2 * (u - (1 - v - s)) * (v - (v + s)) * x =
              (1 - u - v - s) ^ 2 + s ^ 2 * b2 + 2 * (1 - u - v - s) * s * x := by ring
          rw [hid]; exact hOD_le
        fin_cases r <;> fin_cases t <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        · exact hle_self
        · exact h_CE
        · exact h_CO
        · exact h_CD
        · exact hle_sym h_CE
        · exact hle_self
        · exact h_EO
        · exact h_ED
        · exact hle_sym h_CO
        · exact hle_sym h_EO
        · exact hle_self
        · exact h_OD
        · exact hle_sym h_CD
        · exact hle_sym h_ED
        · exact hle_sym h_OD
        · exact hle_self
    · dsimp [pv]
      split_ifs with h1 h2
      · refine ⟨0, 2, hdist_mk_eq _ _ _ _ ?_⟩
        have ht : (i.val : ℝ) * w - ((i.val + 1 : ℕ) : ℝ) * w = -(v / k) := by dsimp [w]; push_cast; ring
        rw [ht]; dsimp [b2]; linarith [hP_eq]
      · refine ⟨0, 3, hdist_mk_eq _ _ _ _ ?_⟩
        ring
      · obtain ⟨_, _, _, _, hCE_or_ED⟩ := hQC_diam
        rcases hCE_or_ED with hCE | hED
        · refine ⟨0, 1, hdist_mk_eq _ _ _ _ ?_⟩
          dsimp [b2]; linarith [hCE]
        · refine ⟨1, 3, hdist_mk_eq _ _ _ _ ?_⟩
          have hid : (0 - (1 - v - s)) ^ 2 + (v - (v + s)) ^ 2 * b2 +
              2 * (0 - (1 - v - s)) * (v - (v + s)) * x =
              (1 - v - s) ^ 2 + s ^ 2 * b2 + 2 * s * (1 - v - s) * x := by ring
          rw [hid]; dsimp [b2]; exact hED

set_option maxHeartbeats 800000 in
/-- Existence of valid parameters `(u, v, s)` for any normalized triangle and any `k ≥ 1`. -/
private lemma exists_params (k : ℕ) (hk : 1 ≤ k) (x y : ℝ)
    (hy : 0 < y) (hx_pos : 0 < x) (hx_le : x ≤ 1 / 2)
    (hb2_le_2x : x ^ 2 + y ^ 2 ≤ 2 * x) :
    ∃ u v s : ℝ,
      0 < u ∧ u < 1 / 2 ∧
      0 < v ∧ v ≤ u ∧
      0 < s ∧ s < 1 - u - v ∧
      u ^ 2 + (v / k) ^ 2 * (x ^ 2 + y ^ 2) + 2 * u * (v / k) * x = (1 - u) ^ 2 ∧
      (1 - v) ^ 2 * (x ^ 2 + y ^ 2) ≤ (1 - u) ^ 2 ∧
      (1 - v - s) ^ 2 * ((1 - x) ^ 2 + y ^ 2) ≤ (1 - u) ^ 2 ∧
      u ^ 2 + (1 - v) ^ 2 * (x ^ 2 + y ^ 2) - 2 * u * (1 - v) * x ≤ (1 - u) ^ 2 ∧
      (1 - v - s) ^ 2 + s ^ 2 * (x ^ 2 + y ^ 2) + 2 * s * (1 - v - s) * x ≤ (1 - u) ^ 2 ∧
      ((1 - v) ^ 2 * (x ^ 2 + y ^ 2) = (1 - u) ^ 2 ∨
       (1 - v - s) ^ 2 + s ^ 2 * (x ^ 2 + y ^ 2) + 2 * s * (1 - v - s) * x = (1 - u) ^ 2) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let b2 : ℝ := x ^ 2 + y ^ 2
  have hb2_pos : 0 < b2 := by dsimp [b2]; positivity
  have hb2_le1 : b2 ≤ 1 := by dsimp [b2]; linarith
  have ha2_le1 : (1 - x) ^ 2 + y ^ 2 ≤ 1 := by
    have : x ^ 2 + y ^ 2 ≤ 2 * x := hb2_le_2x
    linarith
  by_cases heq : b2 = 1
  · -- Case 1: Equilateral triangle (x = 1/2, b^2 = a^2 = 1)
    have hx_half : x = 1 / 2 := by linarith
    have hy2 : y ^ 2 = 3 / 4 := by dsimp [b2] at heq; nlinarith
    let r0 : ℝ := Real.sqrt (1 + 1 / (k : ℝ) ^ 2 + 1 / (k : ℝ))
    have hr0_sq : r0 ^ 2 = 1 + 1 / (k : ℝ) ^ 2 + 1 / (k : ℝ) := Real.sq_sqrt (by positivity)
    have hr0_gt1 : 1 < r0 := by
      have h1 : 0 < 1 / (k : ℝ) ^ 2 + 1 / (k : ℝ) := by positivity
      have hlt : 1 < 1 + 1 / (k : ℝ) ^ 2 + 1 / (k : ℝ) := by linarith
      nlinarith [Real.sqrt_nonneg (1 + 1 / (k : ℝ) ^ 2 + 1 / (k : ℝ))]
    let u : ℝ := 1 / (1 + r0)
    have hu_pos : 0 < u := by positivity
    have hu_lt : u < 1 / 2 := by
      dsimp [u]
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hu_eq : u * r0 = 1 - u := by
      dsimp [u]; field_simp [show (1 + r0) ≠ 0 by linarith]; ring
    refine ⟨u, u, (1 - 2 * u) / 2, hu_pos, hu_lt, hu_pos, le_rfl, by linarith, by linarith, ?_,
            ?_, ?_, ?_, ?_, Or.inl (by dsimp [b2] at heq; rw [heq]; ring)⟩
    · have : u ^ 2 + (u / k) ^ 2 * b2 + 2 * u * (u / k) * x = u ^ 2 * r0 ^ 2 := by
        rw [heq, hx_half, hr0_sq]; ring
      change u ^ 2 + (u / k) ^ 2 * b2 + 2 * u * (u / k) * x = (1 - u) ^ 2
      rw [this, ← mul_pow, hu_eq]
    · change (1 - u) ^ 2 * b2 ≤ (1 - u) ^ 2; rw [heq]; ring_nf; rfl
    · have ha2_eq : (1 - x) ^ 2 + y ^ 2 = 1 := by rw [hx_half]; linarith
      rw [ha2_eq]; nlinarith
    · change u ^ 2 + (1 - u) ^ 2 * b2 - 2 * u * (1 - u) * x ≤ (1 - u) ^ 2
      rw [heq, hx_half]; nlinarith
    · change (1 - u - (1 - 2 * u) / 2) ^ 2 + ((1 - 2 * u) / 2) ^ 2 * b2 +
        2 * ((1 - 2 * u) / 2) * (1 - u - (1 - 2 * u) / 2) * x ≤ (1 - u) ^ 2
      rw [heq, hx_half]; nlinarith
  · -- Case 2: Strictly scalene / non-equilateral (b < 1)
    have hb2_lt1 : b2 < 1 := lt_of_le_of_ne hb2_le1 heq
    let b : ℝ := Real.sqrt b2
    have hb_pos : 0 < b := Real.sqrt_pos.mpr hb2_pos
    have hb_sq : b ^ 2 = b2 := Real.sq_sqrt hb2_pos.le
    have hb_lt1 : b < 1 := by nlinarith
    let r0 : ℝ := Real.sqrt (1 + b2 / (k : ℝ) ^ 2 + 2 * x / (k : ℝ))
    have hr0_sq : r0 ^ 2 = 1 + b2 / (k : ℝ) ^ 2 + 2 * x / (k : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hr0_gt1 : 1 < r0 := by
      have h1 : 0 < b2 / (k : ℝ) ^ 2 + 2 * x / (k : ℝ) := by positivity
      have hlt : 1 < 1 + b2 / (k : ℝ) ^ 2 + 2 * x / (k : ℝ) := by linarith
      nlinarith [Real.sqrt_nonneg (1 + b2 / (k : ℝ) ^ 2 + 2 * x / (k : ℝ))]
    have hr0_lt2 : r0 < 2 := by
      have : 1 + b2 / (k : ℝ) ^ 2 + 2 * x / (k : ℝ) < 4 := by
        have h1 : b2 / (k : ℝ) ^ 2 ≤ b2 := div_le_self hb2_pos.le (by nlinarith)
        have h2 : 2 * x / (k : ℝ) ≤ 2 * x := div_le_self (by linarith) hk_ge1
        linarith
      nlinarith [Real.sqrt_nonneg (1 + b2 / (k : ℝ) ^ 2 + 2 * x / (k : ℝ))]
    let u0 : ℝ := 1 / (1 + r0)
    have hu0_gt : 1 / 3 < u0 := by
      dsimp [u0]; rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hu0_lt : u0 < 1 / 2 := by
      dsimp [u0]; rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hu0_eq : u0 * r0 = 1 - u0 := by
      dsimp [u0]; field_simp [show (1 + r0) ≠ 0 by linarith]; ring
    have hu0_P : u0 ^ 2 + (u0 / k) ^ 2 * b2 + 2 * u0 * (u0 / k) * x = (1 - u0) ^ 2 := by
      have : u0 ^ 2 + (u0 / k) ^ 2 * b2 + 2 * u0 * (u0 / k) * x = u0 ^ 2 * r0 ^ 2 := by
        rw [hr0_sq]; ring
      rw [this, ← mul_pow, hu0_eq]
    let s : ℝ := min ((1 - 2 * u0) / 12) ((1 - b) / 4)
    have hs_pos : 0 < s := lt_min (by linarith) (by linarith)
    have hs_le1 : s ≤ (1 - 2 * u0) / 12 := min_le_left _ _
    have hs_le2 : s ≤ (1 - b) / 4 := min_le_right _ _
    have hs_lt_small : s < 1 / 36 := by linarith
    -- Closed-form v(t) solving (1 - v - s)^2 + s^2 b^2 + 2 s (1 - v - s) x = (1 - t)^2
    let vFun (t : ℝ) : ℝ := 1 - s + s * x - Real.sqrt ((1 - t) ^ 2 - s ^ 2 * y ^ 2)
    have hdisc_pos : ∀ t ∈ Set.Icc u0 (u0 + s), 0 < (1 - t) ^ 2 - s ^ 2 * y ^ 2 := by
      intro t ⟨_, ht2⟩
      have h1t : 1 / 2 < 1 - t := by linarith
      have hy2_lt1 : y ^ 2 < 1 := by
        have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
        have : x ^ 2 + y ^ 2 < 1 := hb2_lt1
        linarith
      have hs2 : s ^ 2 < 1 / 4 := by
        have h1 : s < 1 / 2 := by linarith
        have h2 := sq_lt_sq' (by linarith) h1
        norm_num at h2
        exact h2
      have hsy : s ^ 2 * y ^ 2 < 1 / 4 := by
        have h1 : s ^ 2 * y ^ 2 ≤ s ^ 2 * 1 := mul_le_mul_of_nonneg_left hy2_lt1.le (sq_nonneg s)
        linarith
      have ht2' : (1 / 2 : ℝ) ^ 2 < (1 - t) ^ 2 := pow_lt_pow_left₀ h1t (by norm_num) (by norm_num)
      norm_num at ht2'
      linarith
    have hvFun_bounds : ∀ t ∈ Set.Icc u0 (u0 + s), t - s < vFun t ∧ vFun t < t := by
      intro t ht
      have hd := hdisc_pos t ht
      have hrt_sq : Real.sqrt ((1 - t) ^ 2 - s ^ 2 * y ^ 2) ^ 2 = (1 - t) ^ 2 - s ^ 2 * y ^ 2 :=
        Real.sq_sqrt hd.le
      have h1t : 1 / 2 < 1 - t := by linarith [ht.2]
      have hpos_x : 0 < 1 - t + s * x := by positivity
      constructor
      · -- t - s < vFun t <=> sqrt(...) < 1 - t + s * x
        dsimp [vFun]
        have hdiff : 0 < 2 * (1 - t) * s * x + s ^ 2 * x ^ 2 + s ^ 2 * y ^ 2 := by positivity
        have hsq : Real.sqrt ((1 - t) ^ 2 - s ^ 2 * y ^ 2) ^ 2 < (1 - t + s * x) ^ 2 := by
          rw [hrt_sq]; linarith
        have hlt : Real.sqrt ((1 - t) ^ 2 - s ^ 2 * y ^ 2) < 1 - t + s * x := by
          by_contra hge
          push Not at hge
          exact not_le_of_gt hsq (pow_le_pow_left₀ hpos_x.le hge 2)
        linarith
      · -- vFun t < t <=> 1 - t - s + s * x < sqrt(...)
        dsimp [vFun]
        have hbase_pos : 0 < 1 - t - s + s * x := by
          have : 0 < s * x := mul_pos hs_pos hx_pos
          linarith
        have hdiff : 0 < 2 * (1 - t) * (1 - x) - s * ((1 - x) ^ 2 + y ^ 2) := by
          have h1 : 1 / 2 ≤ 1 - x := by linarith
          have h2 : 1 / 2 < 2 * (1 - t) * (1 - x) := by
            calc (1 / 2 : ℝ) = 2 * (1 / 2) * (1 / 2) := by norm_num
              _ < 2 * (1 - t) * (1 / 2) := by linarith
              _ ≤ 2 * (1 - t) * (1 - x) :=
                  mul_le_mul_of_nonneg_left h1 (by linarith)
          have h3 : s * ((1 - x) ^ 2 + y ^ 2) ≤ s * 1 := mul_le_mul_of_nonneg_left ha2_le1 hs_pos.le
          linarith
        have hsq : (1 - t - s + s * x) ^ 2 < Real.sqrt ((1 - t) ^ 2 - s ^ 2 * y ^ 2) ^ 2 := by
          rw [hrt_sq]
          have hid : (1 - t) ^ 2 - s ^ 2 * y ^ 2 - (1 - t - s + s * x) ^ 2 =
              s * (2 * (1 - t) * (1 - x) - s * ((1 - x) ^ 2 + y ^ 2)) := by ring
          linarith [mul_pos hs_pos hdiff]
        have hlt : 1 - t - s + s * x < Real.sqrt ((1 - t) ^ 2 - s ^ 2 * y ^ 2) := by
          by_contra hge
          push Not at hge
          exact not_le_of_gt hsq (pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2)
        linarith
    -- Apply IVT to h(t) = sqrt(t^2 + (vFun t / k)^2 b2 + 2 t (vFun t / k) x) - (1 - t) on [u0, u0 + s]
    let Psq (t : ℝ) : ℝ := t ^ 2 + (vFun t / k) ^ 2 * b2 + 2 * t * (vFun t / k) * x
    let h (t : ℝ) : ℝ := Real.sqrt (Psq t) - (1 - t)
    have hcont : ContinuousOn h (Set.Icc u0 (u0 + s)) := by
      have hv_cont : ContinuousOn vFun (Set.Icc u0 (u0 + s)) := by
        dsimp [vFun]
        fun_prop
      dsimp [h, Psq]
      fun_prop
    have h_lo : h u0 ≤ 0 := by
      have ⟨_, hvu0⟩ := hvFun_bounds u0 ⟨le_rfl, by linarith⟩
      have hv_pos0 : 0 < vFun u0 := by linarith [hvFun_bounds u0 ⟨le_rfl, by linarith⟩]
      have hP_lt : Psq u0 < (1 - u0) ^ 2 := by
        dsimp [Psq]
        have hdiv : vFun u0 / k < u0 / k := div_lt_div_of_pos_right hvu0 hk_pos
        have hdiv_pos : 0 < vFun u0 / k := div_pos hv_pos0 hk_pos
        have ht1 : (vFun u0 / k) ^ 2 * b2 < (u0 / k) ^ 2 * b2 :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hdiv hdiv_pos.le (by norm_num)) hb2_pos
        have ht2 : 2 * u0 * (vFun u0 / k) * x < 2 * u0 * (u0 / k) * x := by
          have h2ux : 0 < 2 * u0 * x := by positivity
          calc 2 * u0 * (vFun u0 / k) * x = (2 * u0 * x) * (vFun u0 / k) := by ring
            _ < (2 * u0 * x) * (u0 / k) := mul_lt_mul_of_pos_left hdiv h2ux
            _ = 2 * u0 * (u0 / k) * x := by ring
        have hdiff : 0 < (u0 / k) ^ 2 * b2 + 2 * u0 * (u0 / k) * x -
            ((vFun u0 / k) ^ 2 * b2 + 2 * u0 * (vFun u0 / k) * x) := by linarith [ht1, ht2]
        rw [← hu0_P]; linarith
      have hsq : Real.sqrt (Psq u0) ≤ 1 - u0 := by
        have := Real.sqrt_le_sqrt hP_lt.le
        rwa [Real.sqrt_sq (by linarith)] at this
      dsimp [h]; linarith
    have h_hi : 0 ≤ h (u0 + s) := by
      have ⟨hvs_gt, _⟩ := hvFun_bounds (u0 + s) ⟨by linarith, le_rfl⟩
      have hv_gt_u0 : u0 < vFun (u0 + s) := by linarith
      have hP_gt : (1 - u0) ^ 2 < Psq (u0 + s) := by
        dsimp [Psq]
        have hdiv : u0 / k < vFun (u0 + s) / k := div_lt_div_of_pos_right hv_gt_u0 hk_pos
        have hdiv0 : 0 < u0 / k := by positivity
        have ht0 : u0 ^ 2 < (u0 + s) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
        have ht1 : (u0 / k) ^ 2 * b2 < (vFun (u0 + s) / k) ^ 2 * b2 :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hdiv hdiv0.le (by norm_num)) hb2_pos
        have ht2 : 2 * u0 * (u0 / k) * x < 2 * (u0 + s) * (vFun (u0 + s) / k) * x := by
          have h1 : u0 * (u0 / k) < (u0 + s) * (vFun (u0 + s) / k) :=
            mul_lt_mul (by linarith) hdiv.le hdiv0 (by linarith)
          linarith [mul_lt_mul_of_pos_right (show 2 * (u0 * (u0 / k)) < 2 * ((u0 + s) * (vFun (u0 + s) / k)) by linarith) hx_pos]
        rw [← hu0_P]; linarith
      have hsq : 1 - u0 ≤ Real.sqrt (Psq (u0 + s)) := by
        have := Real.sqrt_le_sqrt hP_gt.le
        rwa [Real.sqrt_sq (by linarith)] at this
      dsimp [h]; linarith
    obtain ⟨u, hu_mem, h_zero⟩ := intermediate_value_Icc (by linarith) hcont ⟨h_lo, h_hi⟩
    let v : ℝ := vFun u
    have ⟨hv_lo, hv_hi⟩ := hvFun_bounds u hu_mem
    have hu_pos : 0 < u := by linarith [hu_mem.1]
    have hu_lt : u < 1 / 2 := by linarith [hu_mem.2]
    have hv_pos : 0 < v := by linarith [hu_mem.1]
    have hP_eq : u ^ 2 + (v / k) ^ 2 * b2 + 2 * u * (v / k) * x = (1 - u) ^ 2 := by
      have hrt : Real.sqrt (Psq u) = 1 - u := by dsimp [h] at h_zero; linarith
      have hP_nn : 0 ≤ Psq u := by dsimp [Psq]; positivity
      have := congrArg (· ^ 2) hrt
      rwa [Real.sq_sqrt hP_nn] at this
    have hED_eq : (1 - v - s) ^ 2 + s ^ 2 * b2 + 2 * s * (1 - v - s) * x = (1 - u) ^ 2 := by
      have hd := (hdisc_pos u hu_mem).le
      have hrt_sq : Real.sqrt ((1 - u) ^ 2 - s ^ 2 * y ^ 2) ^ 2 = (1 - u) ^ 2 - s ^ 2 * y ^ 2 :=
        Real.sq_sqrt hd
      have h1vs : 1 - v - s = Real.sqrt ((1 - u) ^ 2 - s ^ 2 * y ^ 2) - s * x := by
        dsimp [v, vFun]; ring
      rw [h1vs]
      dsimp [b2]
      nlinarith
    have hCE_le : (1 - v) ^ 2 * b2 ≤ (1 - u) ^ 2 := by
      have h1 : (1 - v) * b ≤ 1 - u := by
        have hsb : s * b ≤ s := by
          have := mul_le_mul_of_nonneg_left hb_lt1.le hs_pos.le; linarith
        have h1ub : 1 / 2 * (1 - b) ≤ (1 - u) * (1 - b) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have hprod : (1 - v) * b ≤ (1 - u + s) * b :=
          mul_le_mul_of_nonneg_right (by linarith) hb_pos.le
        linarith
      calc (1 - v) ^ 2 * b2 = ((1 - v) * b) ^ 2 := by rw [← hb_sq]; ring
        _ ≤ (1 - u) ^ 2 := pow_le_pow_left₀ (mul_nonneg (by linarith) hb_pos.le) h1 2
    have hCD_le : (1 - v - s) ^ 2 * ((1 - x) ^ 2 + y ^ 2) ≤ (1 - u) ^ 2 := by
      have h1 : (1 - v - s) ^ 2 * ((1 - x) ^ 2 + y ^ 2) ≤ (1 - v - s) ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left ha2_le1 (sq_nonneg _)
      have h2 : (1 - v - s) ^ 2 ≤ (1 - u) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
    have hCO_le : u ^ 2 + (1 - v) ^ 2 * b2 - 2 * u * (1 - v) * x ≤ (1 - u) ^ 2 := by
      have h1v_pos : 0 < 1 - v := by linarith
      have h1uv_pos : 0 < 1 - u - v := by linarith
      have h1 : (1 - v) ^ 2 * b2 - 2 * u * (1 - v) * x ≤ 2 * x * (1 - v) * (1 - u - v) := by
        have hsub : (1 - v) ^ 2 * b2 ≤ (1 - v) ^ 2 * (2 * x) :=
          mul_le_mul_of_nonneg_left hb2_le_2x (sq_nonneg _)
        linarith
      have h2 : 2 * x * (1 - v) * (1 - u - v) ≤ (1 - v) * (1 - u - v) := by
        have := mul_le_mul_of_nonneg_right (show 2 * x ≤ 1 by linarith) (mul_nonneg h1v_pos.le h1uv_pos.le)
        linarith
      have h3 : (1 - v) * (1 - u - v) ≤ 1 - 2 * u := by
        have h12u : 5 / 6 * (1 - 2 * u0) ≤ 1 - 2 * u := by linarith [hu_mem.2]
        have hu12u : 3 * s ≤ u * (1 - 2 * u) := by
          have := mul_le_mul (show 1 / 3 ≤ u by linarith [hu_mem.1]) h12u (by linarith) (by linarith)
          linarith
        have hε_lt : u - v < s := by linarith
        have hε_pos : 0 < u - v := by linarith
        have hstep1 : (1 - v) * (1 - u - v) - (1 - 2 * u) =
            (u - v) * (2 - 3 * u + (u - v)) - u * (1 - 2 * u) := by ring
        have hstep2 : 2 - 3 * u + (u - v) ≤ 3 := by linarith
        have hstep3 : (u - v) * (2 - 3 * u + (u - v)) ≤ 3 * s := by
          calc (u - v) * (2 - 3 * u + (u - v)) ≤ (u - v) * 3 :=
                mul_le_mul_of_nonneg_left hstep2 hε_pos.le
            _ ≤ s * 3 := mul_le_mul_of_nonneg_right hε_lt.le (by norm_num)
            _ = 3 * s := by ring
        linarith
      have hsq_id : (1 - u) ^ 2 - u ^ 2 = 1 - 2 * u := by ring
      linarith
    refine ⟨u, v, s, hu_pos, hu_lt, hv_pos, hv_hi.le, hs_pos, by linarith [hu_mem.2],
            hP_eq, hCE_le, hCD_le, hCO_le, hED_eq.le, Or.inr hED_eq⟩

/-- Main geometric theorem: every nondegenerate triangle in the Euclidean plane can be partitioned
into `n ≥ 3` strictly convex quadrilaterals of equal diameter. -/
private theorem solve_all : type_of% @OMA.S_mo_507850_three.main := by
  intro n hn T ⟨a, hind, hT⟩
  -- Permute vertices so that b = dist(p0, p2) ≤ a = dist(p1, p2) ≤ c = dist(p0, p1)
  have horder : ∃ (p0 p1 p2 : Plane),
      AffineIndependent ℝ ![p0, p1, p2] ∧
      convexHull ℝ (Set.range ![p0, p1, p2]) = T ∧
      dist p0 p2 ≤ dist p1 p2 ∧ dist p1 p2 ≤ dist p0 p1 := by
    let d01 := dist (a 0) (a 1)
    let d02 := dist (a 0) (a 2)
    let d12 := dist (a 1) (a 2)
    have hperm : ∀ (σ : Equiv.Perm (Fin 3)),
        AffineIndependent ℝ ![a (σ 0), a (σ 1), a (σ 2)] ∧
        convexHull ℝ (Set.range ![a (σ 0), a (σ 1), a (σ 2)]) = T := by
      intro σ
      have heq_fn : ![a (σ 0), a (σ 1), a (σ 2)] = a ∘ σ := by
        funext i; fin_cases i <;> rfl
      refine ⟨heq_fn ▸ hind.comp_embedding σ.toEmbedding, ?_⟩
      rw [heq_fn, Set.range_comp, σ.range_eq_univ, Set.image_univ, hT]
    by_cases h1 : d02 ≤ d12 ∧ d12 ≤ d01
    · exact ⟨a 0, a 1, a 2, (hperm (Equiv.refl _)).1, (hperm (Equiv.refl _)).2, h1.1, h1.2⟩
    by_cases h2 : d12 ≤ d02 ∧ d02 ≤ d01
    · exact ⟨a 1, a 0, a 2, (hperm (Equiv.swap 0 1)).1, (hperm (Equiv.swap 0 1)).2,
        by simpa [d12, d02, dist_comm] using h2.1,
        by simpa [d02, d01, dist_comm] using h2.2⟩
    by_cases h3 : d01 ≤ d12 ∧ d12 ≤ d02
    · exact ⟨a 0, a 2, a 1, (hperm (Equiv.swap 1 2)).1, (hperm (Equiv.swap 1 2)).2,
        by simpa [d01, d12, dist_comm] using h3.1,
        by simpa [d12, d02, dist_comm] using h3.2⟩
    by_cases h4 : d12 ≤ d01 ∧ d01 ≤ d02
    · let σ : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans (Equiv.swap 1 2)
      have hσ0 : σ 0 = 2 := by decide
      have hσ1 : σ 1 = 0 := by decide
      have hσ2 : σ 2 = 1 := by decide
      refine ⟨a (σ 0), a (σ 1), a (σ 2), (hperm σ).1, (hperm σ).2, ?_, ?_⟩
      · rw [hσ0, hσ2, hσ1]; simpa [d12, d01, dist_comm] using h4.1
      · rw [hσ1, hσ2, hσ0]; simpa [d01, d02, dist_comm] using h4.2
    by_cases h5 : d01 ≤ d02 ∧ d02 ≤ d12
    · let σ : Equiv.Perm (Fin 3) := (Equiv.swap 1 2).trans (Equiv.swap 0 1)
      have hσ0 : σ 0 = 1 := by decide
      have hσ1 : σ 1 = 2 := by decide
      have hσ2 : σ 2 = 0 := by decide
      refine ⟨a (σ 0), a (σ 1), a (σ 2), (hperm σ).1, (hperm σ).2, ?_, ?_⟩
      · rw [hσ0, hσ2, hσ1]; simpa [d01, d02, dist_comm] using h5.1
      · rw [hσ1, hσ2, hσ0]; simpa [d02, d12, dist_comm] using h5.2
    · have h6 : d02 ≤ d01 ∧ d01 ≤ d12 := by
        rcases le_total d02 d12 with h_a | h_a <;>
        rcases le_total d12 d01 with h_b | h_b <;>
        rcases le_total d02 d01 with h_c | h_c <;>
        first
        | exact (h1 ⟨h_a, h_b⟩).elim
        | exact (h2 ⟨h_a, h_c⟩).elim
        | exact (h3 ⟨h_b, h_a⟩).elim
        | exact (h4 ⟨h_b, h_c⟩).elim
        | exact (h5 ⟨h_c, h_a⟩).elim
        | exact ⟨h_c, h_b⟩
      exact ⟨a 2, a 1, a 0, (hperm (Equiv.swap 0 2)).1, (hperm (Equiv.swap 0 2)).2,
        by simpa [d02, d01, dist_comm] using h6.1,
        by simpa [d01, d12, dist_comm] using h6.2⟩
  obtain ⟨p0, p1, p2, hpind, hpT, hb_le_a, ha_le_c⟩ := horder
  have h01_ne : p0 ≠ p1 := fun h => by
    have h01 : (![p0, p1, p2] : Fin 3 → Plane) 0 = ![p0, p1, p2] 1 := by simpa using h
    have := hpind.injective h01
    norm_num at this
  let c : ℝ := dist p0 p1
  have hc_pos : 0 < c := dist_pos.mpr h01_ne
  let e1 : Plane := c⁻¹ • (p1 - p0)
  have he1_unit : e1 0 ^ 2 + e1 1 ^ 2 = 1 := by
    have : ‖e1‖ = 1 := by
      simp [e1, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le),
            ← dist_eq_norm, dist_comm, c, inv_mul_cancel₀ hc_pos.ne']
    have := norm_sq_eq e1
    nlinarith
  let x : ℝ := c⁻¹ * ((p2 0 - p0 0) * e1 0 + (p2 1 - p0 1) * e1 1)
  let y0 : ℝ := c⁻¹ * ((p2 1 - p0 1) * e1 0 - (p2 0 - p0 0) * e1 1)
  have hy0_ne : y0 ≠ 0 := by
    intro hy0
    have hproj : p2 = (1 - x) • p0 + x • p1 := by
      have hdet : (p2 1 - p0 1) * e1 0 - (p2 0 - p0 0) * e1 1 = 0 := by
        have h0 := congrArg (c * ·) hy0
        dsimp [y0] at h0
        field_simp [hc_pos.ne'] at h0
        linarith
      have hdot : (p2 0 - p0 0) * e1 0 + (p2 1 - p0 1) * e1 1 = c * x := by
        dsimp [x]; field_simp [hc_pos.ne']
      have he1_0 : p1 0 - p0 0 = c * e1 0 := by
        change p1 0 - p0 0 = c * (c⁻¹ * (p1 0 - p0 0))
        field_simp [hc_pos.ne']
      have he1_1 : p1 1 - p0 1 = c * e1 1 := by
        change p1 1 - p0 1 = c * (c⁻¹ * (p1 1 - p0 1))
        field_simp [hc_pos.ne']
      apply plane_ext
      · change p2 0 = (1 - x) * p0 0 + x * p1 0
        linear_combination (p2 0 - p0 0) * (-he1_unit) + e1 0 * hdot - e1 1 * hdet + x * (-he1_0)
      · change p2 1 = (1 - x) * p0 1 + x * p1 1
        linear_combination (p2 1 - p0 1) * (-he1_unit) + e1 1 * hdot + e1 0 * hdet + x * (-he1_1)
    have hsum_w : (1 - x) + x + (-1 : ℝ) = 0 := by ring
    have hsum_v : (1 - x) • p0 + x • p1 + (-1 : ℝ) • p2 = 0 := by
      rw [← hproj]; simp
    have hzero := (affineIndependent_iff.mp hpind) Finset.univ ![1 - x, x, -1]
      (by simp [Fin.sum_univ_three])
      (by simpa [Fin.sum_univ_three, add_assoc] using hsum_v)
      2 (Finset.mem_univ 2)
    simp at hzero
  let sgn : ℝ := if 0 < y0 then 1 else -1
  have hsgn : sgn = 1 ∨ sgn = -1 := by dsimp [sgn]; split_ifs <;> simp
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
  let y : ℝ := sgn * y0
  have hy_pos : 0 < y := by
    dsimp [y, sgn]; split_ifs with h
    · linarith
    · have : y0 < 0 := lt_of_le_of_ne (le_of_not_gt h) hy0_ne
      linarith
  let f (z : Plane) : Plane :=
    p0 + c • pt (z 0 * e1 0 - sgn * z 1 * e1 1) (z 0 * e1 1 + sgn * z 1 * e1 0)
  have hf0 : f (pt 0 0) = p0 := plane_ext (by simp [f]) (by simp [f])
  have hf1 : f (pt 1 0) = p1 := plane_ext
    (by simp [f, e1]; field_simp [hc_pos.ne']; ring)
    (by simp [f, e1]; field_simp [hc_pos.ne']; ring)
  have hf2 : f (pt x y) = p2 := by
    have hdot : (p2 0 - p0 0) * e1 0 + (p2 1 - p0 1) * e1 1 = c * x := by
      dsimp [x]; field_simp [hc_pos.ne']
    have hcross : (p2 1 - p0 1) * e1 0 - (p2 0 - p0 0) * e1 1 = c * y0 := by
      dsimp [y0]; field_simp [hc_pos.ne']
    apply plane_ext
    · simp only [f, pt_apply_zero, pt_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, y]
      linear_combination (p2 0 - p0 0) * he1_unit - e1 0 * hdot + e1 1 * hcross - c * y0 * e1 1 * hsgn2
    · simp only [f, pt_apply_zero, pt_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, y]
      linear_combination (p2 1 - p0 1) * he1_unit - e1 1 * hdot - e1 0 * hcross + c * y0 * e1 0 * hsgn2
  have hdist_f : ∀ z w : Plane, dist (f z) (f w) = c * dist z w := by
    intro z w
    have hsq : dist (f z) (f w) ^ 2 = (c * dist z w) ^ 2 := by
      rw [mul_pow, dist_sq_eq (f z) (f w), dist_sq_eq z w]
      simp only [f, pt_apply_zero, pt_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases hsgn with hs | hs <;> rw [hs] <;>
        linear_combination c ^ 2 * ((z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2) * he1_unit
    nlinarith [dist_nonneg (x := f z) (y := f w), mul_nonneg hc_pos.le (dist_nonneg (x := z) (y := w))]
  have hb2_le_a2 : x ^ 2 + y ^ 2 ≤ (1 - x) ^ 2 + y ^ 2 := by
    have h1 : dist (pt 0 0) (pt x y) ≤ dist (pt 1 0) (pt x y) := by
      have := hb_le_a
      rw [← hf0, ← hf1, ← hf2, hdist_f, hdist_f] at this
      exact le_of_mul_le_mul_left this hc_pos
    have hsq : dist (pt 0 0) (pt x y) ^ 2 ≤ dist (pt 1 0) (pt x y) ^ 2 := by
      nlinarith [dist_nonneg (x := pt 0 0) (y := pt x y), dist_nonneg (x := pt 1 0) (y := pt x y)]
    rw [dist_sq_eq, dist_sq_eq] at hsq
    simp only [pt_apply_zero, pt_apply_one] at hsq
    linarith
  have ha2_le_1 : (1 - x) ^ 2 + y ^ 2 ≤ 1 := by
    have h1 : dist (pt 1 0) (pt x y) ≤ dist (pt 0 0) (pt 1 0) := by
      have := ha_le_c
      rw [← hf0, ← hf1, ← hf2, hdist_f, hdist_f] at this
      exact le_of_mul_le_mul_left this hc_pos
    have hsq : dist (pt 1 0) (pt x y) ^ 2 ≤ dist (pt 0 0) (pt 1 0) ^ 2 := by
      nlinarith [dist_nonneg (x := pt 1 0) (y := pt x y), dist_nonneg (x := pt 0 0) (y := pt 1 0)]
    rw [dist_sq_eq, dist_sq_eq] at hsq
    simp only [pt_apply_zero, pt_apply_one] at hsq
    linarith
  have hx_le_half : x ≤ 1 / 2 := by linarith
  have hb2_le_2x : x ^ 2 + y ^ 2 ≤ 2 * x := by linarith
  have hx_pos : 0 < x := by nlinarith
  -- Map the standard triangle onto T
  let U : Plane →ₗ[ℝ] Plane :=
    { toFun := fun z => pt (z 0 * e1 0 - sgn * z 1 * e1 1) (z 0 * e1 1 + sgn * z 1 * e1 0)
      map_add' := fun z w => plane_ext (by simp; ring) (by simp; ring)
      map_smul' := fun r z => plane_ext (by simp; ring) (by simp; ring) }
  let fAff : Plane →ᵃ[ℝ] Plane := AffineMap.const ℝ Plane p0 + c • U.toAffineMap
  have hfT : f '' convexHull ℝ (Set.range ![pt 0 0, pt 1 0, pt x y]) = T := by
    have hfeq : f = fAff := by funext z; simp [f, fAff, U]
    rw [hfeq, AffineMap.image_convexHull, ← hpT]
    congr 1
    ext q
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      fin_cases i
      · exact ⟨0, by simp [← hfeq, hf0]⟩
      · exact ⟨1, by simp [← hfeq, hf1]⟩
      · exact ⟨2, by simp [← hfeq, hf2]⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨pt 0 0, ⟨0, rfl⟩, by simpa [← hfeq] using hf0⟩
      · exact ⟨pt 1 0, ⟨1, rfl⟩, by simpa [← hfeq] using hf1⟩
      · exact ⟨pt x y, ⟨2, rfl⟩, by simpa [← hfeq] using hf2⟩
  -- Build the k + 2 partition on the standard triangle and transfer by similarity
  let k : ℕ := n - 2
  have hk : 1 ≤ k := by omega
  have hnk : k + 2 = n := by omega
  obtain ⟨u, v, s, hu_pos, hu_lt, hv_pos, hv_le_u, hs_pos, hs_lt, hP_eq,
          hCE, hCD, hCO, hED, hCE_or_ED⟩ :=
    exists_params k hk x y hy_pos hx_pos hx_le_half hb2_le_2x
  have hstd := partition_standard_triangle k hk x y u v s
    hy_pos hx_pos hx_le_half hb2_le_2x hu_pos hu_lt hv_pos hv_le_u hs_pos hs_lt hP_eq
    ⟨hCE, hCD, hCO, hED, hCE_or_ED⟩
  have htrans := transfer_similarity p0 e1 sgn hsgn c hc_pos he1_unit hfT hstd
  obtain ⟨Q, hQconv, hQunion, hQdisj, d, hQdiam⟩ := htrans
  refine ⟨fun i => Q (i.cast hnk.symm), fun i => hQconv _, ?_, ?_, d, fun i => hQdiam _⟩
  · rw [← hQunion]
    ext q
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, hq⟩; exact ⟨_, ⟨i.cast hnk.symm, rfl⟩, hq⟩
    · rintro ⟨_, ⟨j, rfl⟩, hq⟩; exact ⟨_, ⟨j.cast hnk, rfl⟩, hq⟩
  · intro i j hij
    exact hQdisj (fun h => hij (by simpa using congrArg (Fin.cast hnk) h))

end OMA_Mo507850_three

theorem OMA.solution : type_of% @OMA.S_mo_507850_three.main :=
  OMA_Mo507850_three.solve_all
