import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1
import Mathlib

-- Reduction Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R1.H2.R2
-- Credit: @betaww

/-! Replace off-plane equilibria by positive inverse-distance profiles.
Projection onto the plane gives a positive squared height. The scalar and
vector balance equations are cubic in the inverse distances. A fifth-power
moment matrix on affine functions of the sites gives a purely algebraic
regularity test. Every such profile has at most two physical
realizations. Concyclic sites contribute no nondegenerate off-plane zeros.
For at most four sites, affine dependence bounds the number of realizations by two. -/

/- A common sphere through the sites gives a simultaneous inner-product
identity at each point outside their affine span. -/

namespace MaxwellGeometry

open EuclideanGeometry
open scoped InnerProductSpace

/-- The center of the common sphere may lie outside the affine span of the sites. -/
theorem exists_inner_eq_norm_sq_of_cospherical
    {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nonempty ι] (a : ι → V) (x : V)
    (hout : x ∉ affineSpan ℝ (Set.range a))
    (hsphere : ∃ (c : V) (R : ℝ), ∀ j, ‖a j - c‖ ^ 2 = R) :
    ∃ u : V, u ≠ 0 ∧ ∀ j, ⟪x - a j, u⟫_ℝ = ‖x - a j‖ ^ 2 := by
  classical
  obtain ⟨c, R, hr⟩ := hsphere
  let A := affineSpan ℝ (Set.range a)
  have site (j : ι) : a j ∈ A := subset_affineSpan ℝ _ (Set.mem_range_self j)
  let i := Classical.arbitrary ι
  let : Nonempty A := ⟨⟨a i, site i⟩⟩
  let b : V := orthogonalProjection A x
  let v := x - b
  have hb : b ∈ A := (orthogonalProjection A x).2
  have hv : v ≠ 0 := fun h => hout ((sub_eq_zero.mp h).symm ▸ hb)
  have hvSq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
  have perp : v ∈ A.directionᗮ := vsub_orthogonalProjection_mem_direction_orthogonal A x
  have dot (j : ι) : ⟪x - a j, v⟫_ℝ = ‖v‖ ^ 2 := by
    have ortho : ⟪b - a j, v⟫_ℝ = 0 :=
      (A.direction.mem_orthogonal v).mp perp _ (AffineSubspace.vsub_mem_direction hb (site j))
    calc
      ⟪x - a j, v⟫_ℝ = ⟪v + (b - a j), v⟫_ℝ := by
        dsimp [v]
        congr 1
        abel
      _ = ‖v‖ ^ 2 := by rw [inner_add_left, ortho, add_zero, real_inner_self_eq_norm_sq]
  let u := (2 : ℝ) • (x - c) + ((R - ‖x - c‖ ^ 2) / ‖v‖ ^ 2) • v
  have eqn (j : ι) : ⟪x - a j, u⟫_ℝ = ‖x - a j‖ ^ 2 := by
    have polar := norm_sub_sq_real (x - a j) (x - c)
    rw [show x - a j - (x - c) = -(a j - c) by abel, norm_neg, hr j] at polar
    dsimp only [u]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, dot,
      div_mul_cancel₀ _ hvSq]
    linarith
  refine ⟨u, ?_, eqn⟩
  intro hu
  have hi := eqn i
  rw [hu, inner_zero_right] at hi
  have nonzero : x - a i ≠ 0 := sub_ne_zero.mpr (fun h => hout (h ▸ site i))
  exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr nonzero)) hi.symm

end MaxwellGeometry

/- Off the affine span of a family of sites, their displacement vectors
represent every affine scalar function on those sites by an inner product. -/

namespace MaxwellGeometry

open EuclideanGeometry
open scoped InnerProductSpace

/-- A normal correction to `-b` gives the constant term of the affine function. -/
theorem exists_inner_eq_affine_of_notMem
    {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nonempty ι] (a : ι → V) (x : V)
    (hout : x ∉ affineSpan ℝ (Set.range a)) (c : ℝ) (b : V) :
    ∃ v : V, ∀ j, ⟪x - a j, v⟫_ℝ = c + ⟪a j, b⟫_ℝ := by
  classical
  let A := affineSpan ℝ (Set.range a)
  have site (j : ι) : a j ∈ A := subset_affineSpan ℝ _ (Set.mem_range_self j)
  let : Nonempty A := ⟨⟨_, site (Classical.arbitrary ι)⟩⟩
  let p : V := orthogonalProjection A x
  let w := x - p
  have hp : p ∈ A := (orthogonalProjection A x).2
  have hw : w ≠ 0 := fun h => hout ((sub_eq_zero.mp h).symm ▸ hp)
  have hwSq : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hw)
  have perp : w ∈ A.directionᗮ := vsub_orthogonalProjection_mem_direction_orthogonal A x
  refine ⟨-b + ((c + ⟪x, b⟫_ℝ) / ‖w‖ ^ 2) • w, fun j => ?_⟩
  have ortho : ⟪p - a j, w⟫_ℝ = 0 :=
    (A.direction.mem_orthogonal w).mp perp _ (AffineSubspace.vsub_mem_direction hp (site j))
  have dot : ⟪x - a j, w⟫_ℝ = ‖w‖ ^ 2 := by
    calc
      ⟪x - a j, w⟫_ℝ = ⟪w + (p - a j), w⟫_ℝ := by
        dsimp [w]
        congr 1
        abel
      _ = ‖w‖ ^ 2 := by rw [inner_add_left, ortho, add_zero, real_inner_self_eq_norm_sq]
  rw [inner_add_right, inner_neg_right, real_inner_smul_right, dot,
    div_mul_cancel₀ _ hwSq, inner_sub_left]
  ring

end MaxwellGeometry

/- Counting fibers of squared-distance profiles in three dimensions. -/

namespace MaxwellGeometry

open EuclideanGeometry
open scoped InnerProductSpace

/-- Three-dimensional noncollinear sites determine a point up to at most two
choices from its squared distances. The index set need not be finite. -/
theorem encard_sqdist_fiber_le_two {ι : Type*} [Nonempty ι]
    (a : ι → EuclideanSpace ℝ (Fin 3)) (d : ι → ℝ)
    (hnc : ¬ Collinear ℝ (Set.range a)) :
    {x | ∀ j, ‖x - a j‖ ^ 2 = d j}.encard ≤ 2 := by
  classical
  let F := {x | ∀ j, ‖x - a j‖ ^ 2 = d j}
  change F.encard ≤ 2
  rcases F.subsingleton_or_nontrivial with h | ⟨x, hx, y, hy, hxy⟩
  · exact (Set.encard_le_one_iff_subsingleton.mpr h).trans (by decide)
  have eqdist {u v} (hu : u ∈ F) (hv : v ∈ F) (j : ι) : dist u (a j) = dist v (a j) := by
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    simpa only [dist_eq_norm] using (hu j).trans (hv j).symm
  let K := vectorSpan ℝ (Set.range a)
  have hd : vectorSpan ℝ F ≤ Kᗮ := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hx, Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    have incl : Set.range a ⊆ AffineSubspace.perpBisector x u := by
      rintro _ ⟨j, rfl⟩
      exact AffineSubspace.mem_perpBisector_iff_dist_eq'.mpr (eqdist hx hu j)
    have dirs := AffineSubspace.direction_le (affineSpan_le_of_subset_coe incl)
    rw [direction_affineSpan, AffineSubspace.direction_perpBisector] at dirs
    exact (K.mem_orthogonal' _).mpr fun v hv =>
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (dirs hv)
  have hr : ¬ Module.finrank ℝ K ≤ 1 := fun h => hnc (collinear_iff_finrank_le_one.mpr h)
  have total := K.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at total
  have col : Collinear ℝ F := collinear_iff_finrank_le_one.mpr <|
    (Submodule.finrank_mono hd).trans (by omega)
  let j := Classical.arbitrary ι
  let s : Sphere (EuclideanSpace ℝ (Fin 3)) := ⟨a j, dist x (a j)⟩
  have onSphere {u} (hu : u ∈ F) : u ∈ s := eqdist hu hx j
  have bound : F ⊆ {x, s.secondInter x (y - x)} := by
    intro u hu
    exact (s.eq_or_eq_secondInter_iff_mem_of_mem_affineSpan_pair (onSphere hx)
      (col.mem_affineSpan_of_mem_of_ne hx hy hu hxy)).mpr (onSphere hu)
  apply (Set.encard_le_encard bound).trans
  by_cases he : x = s.secondInter x (y - x)
  · simp [← he]
  · exact (Set.encard_pair he).le

/-- If two squared-distance profiles are proportional by a factor other than one,
all sites lie on an Apollonius sphere. The contrapositive holds in any real
inner product space. -/
theorem sqdist_scale_eq_one_of_not_cospherical {V ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nonempty ι]
    (a : ι → V) (hsite : ¬ Cospherical (Set.range a)) {x y : V} {k : ℝ}
    (hratio : ∀ j, ‖x - a j‖ ^ 2 = k * ‖y - a j‖ ^ 2) : k = 1 := by
  classical
  by_contra hk
  have hne : 1 - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hk)
  let c := (1 - k)⁻¹ • (x - k • y)
  have scaled (j : ι) :
      (1 - k) * ⟪a j, c⟫_ℝ = ⟪x, a j⟫_ℝ - k * ⟪y, a j⟫_ℝ := by
    dsimp only [c]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_comm x (a j), real_inner_comm y (a j), ← mul_assoc,
      mul_inv_cancel₀ hne, one_mul]
  have radius (j : ι) :
      (1 - k) * (‖a j - c‖ ^ 2 - ‖c‖ ^ 2) = k * ‖y‖ ^ 2 - ‖x‖ ^ 2 := by
    have H := hratio j
    rw [norm_sub_sq_real, norm_sub_sq_real] at H
    rw [norm_sub_sq_real]
    linarith only [H, scaled j]
  let i := Classical.arbitrary ι
  apply hsite
  refine ⟨c, dist (a i) c, ?_⟩
  rintro _ ⟨j, rfl⟩
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simpa only [dist_eq_norm] using sub_left_injective
    (mul_left_cancel₀ hne ((radius j).trans (radius i).symm))

/-- Ratios to the squared distance from a fixed site determine all actual
distances when the sites do not lie on a common sphere. -/
theorem norms_eq_of_sqdist_ratios_eq {V ι : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (a : ι → V) (i : ι)
    (hsite : ¬ Cospherical (Set.range a)) {x y : V} (hx : x ≠ a i) (hy : y ≠ a i)
    (hr : ∀ j, ‖x - a j‖ ^ 2 / ‖x - a i‖ ^ 2 = ‖y - a j‖ ^ 2 / ‖y - a i‖ ^ 2) :
    ∀ j, ‖x - a j‖ = ‖y - a j‖ := by
  let : Nonempty ι := ⟨i⟩
  have dx : ‖x - a i‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
  have dy : ‖y - a i‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))
  let k := ‖x - a i‖ ^ 2 / ‖y - a i‖ ^ 2
  have prop (j : ι) : ‖x - a j‖ ^ 2 = k * ‖y - a j‖ ^ 2 := by
    dsimp only [k]
    have H := (div_eq_div_iff dx dy).mp (hr j)
    rw [div_mul_eq_mul_div, eq_div_iff dy, mul_comm (‖x - a i‖ ^ 2)]
    exact H
  have hk := sqdist_scale_eq_one_of_not_cospherical a hsite prop
  intro j
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa only [hk, one_mul] using prop j)

/-- Every profile of distance ratios has at most two realizations away from its
reference site for noncollinear, noncospherical sites in three dimensions. -/
theorem encard_sqdist_ratio_fiber_le_two {ι : Type*}
    (a : ι → EuclideanSpace ℝ (Fin 3)) (i : ι) (d : ι → ℝ)
    (hnc : ¬ Collinear ℝ (Set.range a)) (hsite : ¬ Cospherical (Set.range a)) :
    {x | x ≠ a i ∧ ∀ j, ‖x - a j‖ ^ 2 / ‖x - a i‖ ^ 2 = d j}.encard ≤ 2 := by
  let : Nonempty ι := ⟨i⟩
  let F := {x | x ≠ a i ∧ ∀ j, ‖x - a j‖ ^ 2 / ‖x - a i‖ ^ 2 = d j}
  change F.encard ≤ 2
  rcases F.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  apply (Set.encard_le_encard _).trans
    (encard_sqdist_fiber_le_two a (fun j => ‖x - a j‖ ^ 2) hnc)
  intro y hy j
  exact congrArg (· ^ 2) (norms_eq_of_sqdist_ratios_eq a i hsite hy.1 hx.1
    (fun p => (hy.2 p).trans (hx.2 p).symm) j)

end MaxwellGeometry

/- The balanced weights of at most four noncollinear sites are proportional. -/
namespace MaxwellGeometry

/-- With a reference site removed, balanced weights lie in the kernel of the
linear combination of the site differences. Its image has dimension at least two. -/
theorem balanced_weights_proportional {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [Fintype ι] [Nonempty ι] (a : ι → V) (hc : Fintype.card ι ≤ 4)
    (hnc : ¬ Collinear ℝ (Set.range a)) (w v : ι → ℝ) (hv : v ≠ 0)
    (hw0 : ∑ j, w j = 0) (hw1 : ∑ j, w j • a j = 0)
    (hv0 : ∑ j, v j = 0) (hv1 : ∑ j, v j • a j = 0) :
    ∃ k : ℝ, k • v = w := by
  classical
  let j := Classical.arbitrary ι
  let I := {i : ι // i ≠ j}
  let T := Fintype.linearCombination ℝ (fun i : I => a i - a j)
  have hrange : T.range = vectorSpan ℝ (Set.range a) := by
    rw [vectorSpan_range_eq_span_range_vsub_right_ne ℝ a j]
    exact Fintype.range_linearCombination _ _
  have hrank : ¬ Module.finrank ℝ T.range ≤ 1 := by
    rw [hrange]
    exact fun h => hnc (collinear_iff_finrank_le_one.mpr h)
  have hcard : Fintype.card I < Fintype.card ι := Fintype.card_subtype_lt (x := j) (fun h => h rfl)
  have hdim := T.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hdim
  have hle : Module.finrank ℝ T.ker ≤ 1 := by omega
  have restrict {f : ι → ℝ} (h0 : ∑ i, f i = 0) (h1 : ∑ i, f i • a i = 0) :
      (fun i : I => f i) ∈ T.ker := by
    change (∑ i : I, f i • (a i - a j)) = 0
    have H : ∑ i, f i • (a i - a j) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h0, h1, zero_smul, sub_zero]
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j] at H
    simpa only [sub_self, smul_zero, zero_add] using H
  have extbal {f g : ι → ℝ} (hf : ∑ i, f i = 0) (hg : ∑ i, g i = 0)
      (h : ∀ i : I, f i = g i) : f = g := by
    funext i
    by_cases hi : i = j
    · subst i
      rw [Fintype.sum_eq_add_sum_subtype_ne _ j] at hf hg
      have hs : (∑ i : I, f i) = ∑ i : I, g i := Finset.sum_congr rfl (fun i _ => h i)
      linarith
    · exact h ⟨i, hi⟩
  let v' : T.ker := ⟨_, restrict hv0 hv1⟩
  let w' : T.ker := ⟨_, restrict hw0 hw1⟩
  have hne : v' ≠ 0 := by
    intro h
    apply hv
    apply extbal hv0 (by simp)
    intro i
    exact congrFun (congrArg Subtype.val h) i
  have pos : 0 < Module.finrank ℝ T.ker :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v',hne⟩
  obtain ⟨k, hk⟩ := exists_smul_eq_of_finrank_eq_one (by omega : Module.finrank ℝ T.ker = 1) hne w'
  refine ⟨k, extbal ?_ hw0 (fun i => congrFun (congrArg Subtype.val hk) i)⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv0, mul_zero]

/-- Inverse-cube Coulomb weights with the same charges and a common proportionality
factor give identical squared-distance ratios. -/
private theorem ratios_of_proportional_weights {V ι : Type*} [NormedAddCommGroup V]
    (a : ι → V) (q : ι → ℝ) (hq : ∀ j, q j ≠ 0) (i : ι) {x y : V}
    (hx : ∀ j, x ≠ a j) (hy : ∀ j, y ≠ a j) {k : ℝ}
    (heq : k • (fun j => q j / ‖y - a j‖ ^ 3) = (fun j => q j / ‖x - a j‖ ^ 3)) :
    ∀ j, ‖x - a j‖ ^ 2 / ‖x - a i‖ ^ 2 = ‖y - a j‖ ^ 2 / ‖y - a i‖ ^ 2 := by
  have dx (j) : ‖x - a j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx j))
  have dy (j) : ‖y - a j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hy j))
  have scale (j) : ‖y - a j‖ ^ 3 = k * ‖x - a j‖ ^ 3 := by
    have h := congrFun heq j
    change k * (q j / ‖y - a j‖ ^ 3) = q j / ‖x - a j‖ ^ 3 at h
    rw [← mul_div_assoc, div_eq_div_iff (pow_ne_zero _ (dy j)) (pow_ne_zero _ (dx j))] at h
    apply mul_left_cancel₀ (hq j)
    calc
      q j * ‖y - a j‖ ^ 3 = (k * q j) * ‖x - a j‖ ^ 3 := h.symm
      _ = q j * (k * ‖x - a j‖ ^ 3) := by ring
  intro j
  have cross : ‖x - a j‖ * ‖y - a i‖ = ‖y - a j‖ * ‖x - a i‖ := by
    apply (show Odd (3 : ℕ) by decide).pow_inj.mp
    rw [mul_pow, mul_pow, scale i, scale j]
    ring
  apply (div_eq_div_iff (pow_ne_zero _ (dx i)) (pow_ne_zero _ (dy i))).mpr
  rw [← mul_pow, ← mul_pow, cross]

/-- For up to four noncollinear, noncospherical sites, at most two points off the
sites have simultaneous zero signed inverse-cube sum and zero vector moment. -/
theorem encard_balanced_le_two_of_card_le_four {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → EuclideanSpace ℝ (Fin 3)) (q : ι → ℝ) (hc : Fintype.card ι ≤ 4)
    (hnc : ¬ Collinear ℝ (Set.range a)) (hsite : ¬ EuclideanGeometry.Cospherical (Set.range a))
    (hq : ∀ j, q j ≠ 0) :
    {x | (∀ j, x ≠ a j) ∧ (∑ j, q j / ‖x - a j‖ ^ 3) = 0 ∧
      (∑ j, (q j / ‖x - a j‖ ^ 3) • a j) = 0}.encard ≤ 2 := by
  classical
  let W (x : EuclideanSpace ℝ (Fin 3)) (j : ι) := q j / ‖x - a j‖ ^ 3
  let F := {x | (∀ j, x ≠ a j) ∧ (∑ j, W x j) = 0 ∧ (∑ j, W x j • a j) = 0}
  change F.encard ≤ 2
  rcases F.eq_empty_or_nonempty with h | ⟨y, hy⟩
  · simp [h]
  let i := Classical.arbitrary ι
  have hne : W y ≠ 0 := by
    intro h
    exact div_ne_zero (hq i) (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hy.1 i))))
      (congrFun h i)
  apply (Set.encard_le_encard _).trans (encard_sqdist_ratio_fiber_le_two a i
    (fun j => ‖y - a j‖ ^ 2 / ‖y - a i‖ ^ 2) hnc hsite)
  intro x hx
  obtain ⟨k, hk⟩ := balanced_weights_proportional a hc hnc (W x) (W y) hne
    hx.2.1 hx.2.2 hy.2.1 hy.2.2
  exact ⟨hx.1 i, ratios_of_proportional_weights a q hq i hx.1 hy.1 hk⟩

end MaxwellGeometry

/- Projection and finite counting for the inverse distances of planar charge configurations. -/
namespace MaxwellProfile
open EuclideanGeometry
open scoped RealInnerProductSpace

theorem height_data {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nonempty ι] (a : ι → V) (x : V)
    (hout : x ∉ affineSpan ℝ (Set.range a)) :
    ∃ b ∈ affineSpan ℝ (Set.range a), ∃ h : ℝ, 0 < h ∧
      ∀ j, ‖x-a j‖^2 = h + ‖b-a j‖^2 := by
  classical
  let A := affineSpan ℝ (Set.range a)
  have site (j : ι) : a j ∈ A := subset_affineSpan ℝ _ (Set.mem_range_self j)
  let : Nonempty A := ⟨⟨a (Classical.arbitrary ι), site _⟩⟩
  let b : V := orthogonalProjection A x
  have hb : b ∈ A := (orthogonalProjection A x).2
  have hxb : x ≠ b := fun h => hout (h ▸ hb)
  refine ⟨b,hb,‖x-b‖^2,by positivity [norm_pos_iff.mpr (sub_ne_zero.mpr hxb)],fun j => ?_⟩
  have hy := dist_sq_eq_dist_orthogonalProjection_sq_add_dist_orthogonalProjection_sq x (site j)
  rw [dist_comm (a j) x, dist_comm (a j) (orthogonalProjection A x)] at hy
  change dist x (a j) * dist x (a j) = dist b (a j) * dist b (a j) + dist x b * dist x b at hy
  simpa only [dist_eq_norm, pow_two, add_comm] using hy

theorem translated_moment {V ι : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (a : ι → V) (w : ι → ℝ) (x : V) (hz : ∑ j, w j = 0)
    (hm : ∑ j, w j • a j = 0) : ∑ j, w j • (x-a j) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hz, hm, zero_smul, sub_zero]

theorem encard_of_fiber_bound {V W : Type*} (X : Set V) (S : Set W) (f : V → W)
    (K : ℕ) (bound : S.encard ≤ K) (mem : ∀ x ∈ X, f x ∈ S)
    (fiber : ∀ y ∈ S, (f ⁻¹' {y}).encard ≤ 2) :
    X.encard ≤ (K * 2 : ℕ) := by
  classical
  let hfin := Set.finite_of_encard_le_coe bound
  let t := hfin.toFinset
  have sub : X ⊆ ⋃ y ∈ t, f ⁻¹' {y} := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨f x,Set.mem_iUnion.mpr
      ⟨hfin.mem_toFinset.mpr (mem x hx),by simp⟩⟩
  have htc : (t.card : ℕ∞) = S.encard := by
    rw [← hfin.cast_ncard_eq, Set.ncard_eq_toFinset_card S hfin]
  calc
    X.encard ≤ (⋃ y ∈ t, f ⁻¹' {y}).encard := Set.encard_le_encard sub
    _ ≤ ∑ y ∈ t, (f ⁻¹' {y}).encard := t.set_encard_biUnion_le _
    _ ≤ ∑ _y ∈ t, (2 : ℕ∞) :=
      Finset.sum_le_sum (fun y hy => fiber y (hfin.mem_toFinset.mp hy))
    _ = (t.card:ℕ∞) * 2 := by simp [nsmul_eq_mul]
    _ ≤ (K*2 : ℕ) := by
      rw [htc, Nat.cast_mul, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right bound (by decide)

end MaxwellProfile

open Arxiv.«2607.27197» MaxwellGeometry MaxwellProfile
open scoped InnerProductSpace

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H2_R2

/-- At a balanced point the kernel of the Hessian can be tested by the
weighted first moment of the directional displacements. -/
def H1 : Prop :=
  ∀ (n : ℕ) (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)) (x u : EuclideanSpace ℝ (Fin 3)),
    x ∉ Set.range a → (∑ j, q j / ‖x - a j‖^3) = 0 →
    (∑ j, (q j / ‖x - a j‖^5 * ⟪x - a j, u⟫_ℝ) • (x - a j)) = 0 →
    HasNondegenerateHessianAt (potential q a) x → u = 0

/-- Bound positive regular roots of the planar height and moment equations.
There are at least five sites, and the projection b is constrained to their plane.
The last line tests nonsingularity on affine functions restricted to the sites. -/
def H2 : Prop :=
  ∃ C d : ℕ, ∀ (n : ℕ), 5 ≤ n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) → ¬ Collinear ℝ (Set.range a) →
    affineSpan ℝ (Set.range a) ≠ ⊤ → (¬ ∃ (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ), ∀ j, ‖a j - c‖^2 = R) →
    ({r : Fin n → ℝ | (∀ j, 0 < r j) ∧
        (∃ b ∈ affineSpan ℝ (Set.range a), ∃ h : ℝ, 0 < h ∧
          ∀ j, (r j)^2 * (h + ‖b - a j‖^2) = 1) ∧
        (∑ j, q j * (r j)^3) = 0 ∧
        (∑ j, (q j * (r j)^3) • a j) = 0 ∧
        ∀ (c : ℝ) (b : EuclideanSpace ℝ (Fin 3)),
          (∑ j, q j * (r j)^5 * (c + ⟪a j, b⟫_ℝ)) = 0 →
          (∑ j, (q j * (r j)^5 * (c + ⟪a j, b⟫_ℝ)) • a j) = 0 →
          ∀ j, c + ⟪a j, b⟫_ℝ = 0}).encard ≤ (C*n^d : ℕ)

theorem no_cospherical {n : ℕ} [Nonempty (Fin n)] (q : Fin n → ℝ)
    (a : Fin n → EuclideanSpace ℝ (Fin 3)) (hess : H1)
    (hmorse : ∀ x ∈ equilibria q a, HasNondegenerateHessianAt (potential q a) x)
    (hc : ∃ (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ), ∀ j, ‖a j - c‖^2 = R) :
    {x ∈ equilibria q a | x ∉ affineSpan ℝ (Set.range a) ∧
        (∑ j, q j / ‖x - a j‖^3) = 0 ∧ (∑ j, (q j / ‖x - a j‖^3) • a j) = 0} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨he,hout,hs,hm⟩ := hx
  obtain ⟨u,une,hu⟩ := exists_inner_eq_norm_sq_of_cospherical a x hout hc
  apply une
  apply hess n q a x u he.1 hs _ (hmorse x he)
  have coeff (j : Fin n) : q j / ‖x - a j‖^5 * ⟪x - a j, u⟫_ℝ = q j / ‖x - a j‖^3 := by
    have h := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun hj => he.1 ⟨j,hj.symm⟩))
    rw [hu]
    field_simp
  simpa only [coeff] using translated_moment a (fun j => q j / ‖x - a j‖^3) x hs hm

theorem profile_regular {n : ℕ} [Nonempty (Fin n)] (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3))
    (hess : H1) (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ {x ∈ equilibria q a | x ∉ affineSpan ℝ (Set.range a) ∧
        (∑ j, q j / ‖x - a j‖^3) = 0 ∧ (∑ j, (q j / ‖x - a j‖^3) • a j) = 0})
    (hnd : HasNondegenerateHessianAt (potential q a) x) :
    (fun j => ‖x - a j‖⁻¹) ∈ {r : Fin n → ℝ | (∀ j, 0 < r j) ∧
        (∃ b ∈ affineSpan ℝ (Set.range a), ∃ h : ℝ, 0 < h ∧
          ∀ j, (r j)^2 * (h + ‖b - a j‖^2) = 1) ∧
        (∑ j, q j * (r j)^3) = 0 ∧
        (∑ j, (q j * (r j)^3) • a j) = 0 ∧
        ∀ (c : ℝ) (b : EuclideanSpace ℝ (Fin 3)),
          (∑ j, q j * (r j)^5 * (c + ⟪a j, b⟫_ℝ)) = 0 →
          (∑ j, (q j * (r j)^5 * (c + ⟪a j, b⟫_ℝ)) • a j) = 0 →
          ∀ j, c + ⟪a j, b⟫_ℝ = 0} := by
  obtain ⟨he,hout,hs,hm⟩ := hx
  have hpos (j : Fin n) : 0 < ‖x - a j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun hj => he.1 ⟨j,hj.symm⟩))
  obtain ⟨b,hb,h,hp,hh⟩ := height_data a x hout
  refine ⟨fun j => inv_pos.mpr (hpos j), ⟨b,hb,h,hp,fun j => ?_⟩, ?_, ?_, ?_⟩
  · rw [← hh j, inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero 2 (hpos j).ne')
  · simpa only [inv_pow, ← div_eq_mul_inv] using hs
  · simpa only [inv_pow, ← div_eq_mul_inv] using hm
  · intro c v hzero hmoment
    obtain ⟨u,hu⟩ := exists_inner_eq_affine_of_notMem a x hout c v
    have hk := translated_moment a (fun j => q j * (‖x - a j‖⁻¹)^5 * (c+⟪a j, v⟫_ℝ)) x hzero hmoment
    have hu0 := hess n q a x u he.1 hs (by simpa only [hu, inv_pow, ← div_eq_mul_inv] using hk) hnd
    intro j
    simpa only [hu0, inner_zero_right] using (hu j).symm

theorem main : H1 → H2 → OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1.H2 := by
  rintro hess ⟨C,d,hbound⟩
  refine ⟨2 * (C + 1), d, ?_⟩
  intro n hn q a hinj hq hmorse hnc hplane
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let X : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ equilibria q a | x ∉ affineSpan ℝ (Set.range a) ∧
        (∑ j, q j / ‖x - a j‖^3) = 0 ∧ (∑ j, (q j / ‖x - a j‖^3) • a j) = 0}
  change X.encard ≤ _
  by_cases hc : ∃ (c : EuclideanSpace ℝ (Fin 3)) (R : ℝ), ∀ j, ‖a j - c‖^2 = R
  · have hX : X = ∅ := no_cospherical q a hess hmorse hc
    simp [hX]
  by_cases hn4 : n ≤ 4
  · have hcos : ¬ EuclideanGeometry.Cospherical (Set.range a) := by
      rintro ⟨b, R, h⟩
      apply hc
      exact ⟨b, R^2, fun j => congrArg (fun t : ℝ => t^2)
        (by simpa only [dist_eq_norm] using h (a j) (Set.mem_range_self j))⟩
    have small := encard_balanced_le_two_of_card_le_four a q (by simpa using hn4) hnc hcos hq
    have sub : X ⊆ {x | (∀ j, x ≠ a j) ∧ (∑ j, q j / ‖x - a j‖^3) = 0 ∧
        (∑ j, (q j / ‖x - a j‖^3) • a j) = 0} := fun x hx =>
      ⟨fun j h => hx.1.1 ⟨j,h.symm⟩, hx.2.2⟩
    apply ((Set.encard_le_encard sub).trans small).trans
    have hp : 0 < n^d := pow_pos hn _
    have hh : 1 ≤ (C+1)*n^d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hp.ne')
    exact_mod_cast (show 2 ≤ 2*(C+1)*n^d by rw [Nat.mul_assoc]; omega)
  let S : Set (Fin n → ℝ) := {r : Fin n → ℝ | (∀ j, 0 < r j) ∧
        (∃ b ∈ affineSpan ℝ (Set.range a), ∃ h : ℝ, 0 < h ∧
          ∀ j, (r j)^2 * (h + ‖b - a j‖^2) = 1) ∧
        (∑ j, q j * (r j)^3) = 0 ∧
        (∑ j, (q j * (r j)^3) • a j) = 0 ∧
        ∀ (c : ℝ) (b : EuclideanSpace ℝ (Fin 3)),
          (∑ j, q j * (r j)^5 * (c + ⟪a j, b⟫_ℝ)) = 0 →
          (∑ j, (q j * (r j)^5 * (c + ⟪a j, b⟫_ℝ)) • a j) = 0 →
          ∀ j, c + ⟪a j, b⟫_ℝ = 0}
  let f (x : EuclideanSpace ℝ (Fin 3)) := fun j => ‖x - a j‖⁻¹
  have fiber (y : Fin n → ℝ) (_ : y ∈ S) : (f ⁻¹' {y}).encard ≤ 2 := by
    apply (Set.encard_le_encard (t := {x | ∀ j, ‖x - a j‖^2 = ((y j)⁻¹)^2}) ?_).trans
      (encard_sqdist_fiber_le_two a (fun j => ((y j)⁻¹)^2) hnc)
    intro x hx j
    have he : f x = y := hx
    have hj : ‖x - a j‖⁻¹ = y j := congrFun he j
    rw [← hj, inv_inv]
  have bounded := encard_of_fiber_bound X S f (C*n^d) (hbound n (by omega) q a hinj hq hnc hplane hc)
    (fun x hx => profile_regular q a hess x hx (hmorse x hx.1)) fiber
  apply bounded.trans
  exact_mod_cast (show C*n^d*2 ≤ 2*(C+1)*n^d by
    calc
      C*n^d*2 = 2*C*n^d := by ring
      _ ≤ 2*(C+1)*n^d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R1_H2_R2
