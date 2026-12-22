import OMAStatements.S_mo_232258

-- Problem: mo-232258
-- Credit: @apullin
-- Use projective generic rigidity, a height sweep for the dimension count,
-- and the inverse function theorem on the joint length and incidence equations.

noncomputable section


-- Copyright 2026 Caius Folkerts
-- Licensed under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
-- Adapted from Projective generic rigidity of convex polytopes
-- https://zenodo.org/records/25211463
-- Lean source: https://github.com/caiusdfolkerts/research/tree/47d37348de5eb3fd7dadfd37d0ece038c1513eb5/projective_generic_rigidity
-- Changes: flattened the imports and adapted declarations for Lean v4.33.1.


section
-- Port of Rigidity.System

namespace ProjectiveRigidity
open scoped InnerProductSpace
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Labeled data entering the paper's rigidity operator. Convexity and unit
normalization are geometric hypotheses on these data. -/
structure Framework (d : ℕ) (V F : Type*) where
  p : V → Space d
  a : F → Space d
  edge : V → V → Prop
  incident : F → V → Prop
  root : F → V
  root_incident : ∀ f, incident f (root f)

namespace Framework
variable {d : ℕ} {V F : Type*} (P : Framework d V F)
abbrev Velocities (d : ℕ) (V F : Type*) := (V → Space d) × (F → Space d)

/-- Equations (1.1)–(1.3), including the derivative of unit normalization. -/
def IsMotion (v : Velocities d V F) : Prop :=
  (∀ i j, P.edge i j → ⟪P.p i - P.p j, v.1 i - v.1 j⟫_ℝ = 0) ∧
  (∀ f i, P.incident f i →
    ⟪P.a f, v.1 i - v.1 (P.root f)⟫_ℝ + ⟪v.2 f, P.p i - P.p (P.root f)⟫_ℝ = 0) ∧
  (∀ f, ⟪P.a f, v.2 f⟫_ℝ = 0)

def motions : Submodule ℝ (Velocities d V F) where
  carrier := {v | P.IsMotion v}
  zero_mem' := by simp [IsMotion]
  add_mem' := by
    rintro u v ⟨hu,hf,hn⟩ ⟨hv,hg,hm⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j h
      simp [add_sub_add_comm, inner_add_right, hu i j h, hv i j h]
    · intro f i h
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_sub_add_comm,
        inner_add_right, inner_add_left]
      linarith [hf f i h, hg f i h]
    · intro f
      simp [inner_add_right, hn, hm]
  smul_mem' := by
    rintro t u ⟨hu,hf,hn⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i j h
      simp [← smul_sub, real_inner_smul_right, hu i j h]
    · intro f i h
      simp [← smul_sub, real_inner_smul_right, real_inner_smul_left, ← mul_add, hf f i h]
    · intro f
      simp [real_inner_smul_right, hn]

/-- Every infinitesimal Euclidean motion satisfies the full system. -/
theorem trivialMotion (t : Space d) (Ω : Space d →ₗ[ℝ] Space d)
    (skew : ∀ x y, ⟪Ω x,y⟫_ℝ = -⟪x,Ω y⟫_ℝ) :
    P.IsMotion (fun i => t + Ω (P.p i), fun f => Ω (P.a f)) := by
  have self (x : Space d) : ⟪x, Ω x⟫_ℝ = 0 := by
    have h := skew x x
    rw [real_inner_comm] at h
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i j _
    simpa [← map_sub] using self (P.p i - P.p j)
  · intro f i _
    simp [← map_sub, skew]
  · exact fun f => self _

end Framework
end ProjectiveRigidity
end

section
-- Port of Rigidity.Statements

namespace ProjectiveRigidity
open scoped RealInnerProductSpace
open Set
variable {d : ℕ} {V F : Type*} [Fintype V] [Fintype F]

namespace Framework
variable (P : Framework d V F)

/-- Labels attaining the maximum of a functional on the vertex hull. -/
def supportVertices (n : Space d) : Set V :=
  {i | ∀ j, ⟪n,P.p j⟫ ≤ ⟪n,P.p i⟫}

def facetLabels (f : F) : Set V := {i | P.incident f i}

/-- Geometric realization predicate. Singleton exposed faces are vertices,
two-vertex exposed faces are edges, and codimension-one exposed faces are facets. -/
def ConvexRealization : Prop :=
  Function.Injective P.p ∧ affineSpan ℝ (range P.p) = ⊤ ∧
  (∀ i, ∃ n, P.supportVertices n = {i}) ∧
  (∀ i j, P.edge i j ↔ i ≠ j ∧ ∃ n, P.supportVertices n = {i,j}) ∧
  Function.Injective P.facetLabels ∧
  (∀ f, ‖P.a f‖ = 1 ∧ P.facetLabels f = P.supportVertices (P.a f) ∧
    Module.finrank ℝ (vectorSpan ℝ (P.p '' P.facetLabels f)) + 1 = d) ∧
  (∀ n, Module.finrank ℝ (vectorSpan ℝ (P.p '' P.supportVertices n)) + 1 = d →
    ∃ f, P.facetLabels f = P.supportVertices n)

abbrev HomMatrix (d : ℕ) := Matrix (Fin (d+1)) (Fin (d+1)) ℝ

def homogeneous (i : V) : Fin (d+1) → ℝ := Fin.snoc (fun k => P.p i k) 1

def denominator (g : HomMatrix d) (i : V) := g.mulVec (P.homogeneous i) (Fin.last d)

def Admissible (g : HomMatrix d) : Prop := g.det ≠ 0 ∧ ∀ i, 0 < P.denominator g i

def projectiveImage (g : HomMatrix d) : Framework d V F where
  p i := WithLp.toLp 2 fun k => g.mulVec (P.homogeneous i) k.castSucc / P.denominator g i
  a f :=
    let faceForm : Fin (d+1) → ℝ := Fin.snoc (fun k => P.a f k) (-⟪P.a f,P.p (P.root f)⟫)
    let n : Space d := WithLp.toLp 2 fun k => g⁻¹.transpose.mulVec faceForm k.castSucc
    ‖n‖⁻¹ • n
  edge := P.edge
  incident := P.incident
  root := P.root
  root_incident := P.root_incident

def nullity : ℕ := Module.finrank ℝ P.motions

/-- Projective-orbit conclusion in Theorems 1.1 and 1.2. The universal
proof is given by `Framework.generic_orbit` in `Rigidity.Main`. -/
def GenericOrbitRigidity : Prop :=
  ∃ p : MvPolynomial (Fin (d+1) × Fin (d+1)) ℝ, p ≠ 0 ∧
    ∀ g : HomMatrix d, P.Admissible g → MvPolynomial.eval (fun ij => g ij.1 ij.2) p ≠ 0 →
      (P.projectiveImage g).nullity = (d+1).choose 2

end Framework

def ProjectiveOrbitAssertion (d : ℕ) : Prop :=
  ∀ n m : ℕ, ∀ P : Framework d (Fin n) (Fin m), P.ConvexRealization → P.GenericOrbitRigidity

end ProjectiveRigidity
end

section
-- Port of Rigidity.Centering

namespace ProjectiveRigidity.Framework
open scoped RealInnerProductSpace
open Set
variable {V F : Type*} {d : ℕ} [Fintype V] (P : Framework d V F)

def centroid : Space d := (Fintype.card V : ℝ)⁻¹ • ∑ i, P.p i

/-- For each genuine facet the vertex centroid lies strictly below its plane.
This gives a simultaneous support-one normalization without extra assumptions. -/
theorem centroidBelow (h : P.ConvexRealization) (f : F) :
    ⟪P.a f,P.centroid⟫ < ⟪P.a f,P.p (P.root f)⟫ := by
  classical
  obtain ⟨_,spanP,_,_,_,faces,_⟩ := h
  obtain ⟨unit,face,_⟩ := faces f
  have hr : P.root f ∈ P.facetLabels f := P.root_incident f
  rw [face] at hr
  let b := ⟪P.a f,P.p (P.root f)⟫
  have leq (i : V) : ⟪P.a f,P.p i⟫ ≤ b := hr i
  have strict : ∃ i, ⟪P.a f,P.p i⟫ < b := by
    by_contra! hall
    have constant (x : Space d) : ⟪P.a f,x⟫ = b := by
      have mem : x ∈ affineSpan ℝ (range P.p) := by simp [spanP]
      refine affineSpan_induction mem ?_ ?_
      · rintro _ ⟨i,rfl⟩
        exact (leq i).antisymm (hall i)
      · intro c u v w hu hv hw
        simp [vsub_eq_sub, vadd_eq_add,inner_add_right,real_inner_smul_right,inner_sub_right,hu,hv,hw]
    have hz := constant 0
    have hn := constant (P.a f)
    simp at hz
    rw [← hz, inner_self_eq_zero] at hn
    simp [hn] at unit
  obtain ⟨i,hi⟩ := strict
  have hs := Finset.sum_lt_sum (s := Finset.univ) (fun j _ => leq j) ⟨i,by simp,hi⟩
  have : Nonempty V := ⟨i⟩
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hs
  change ⟪P.a f,P.centroid⟫ < b
  rw [centroid,real_inner_smul_right,inner_sum,← div_eq_inv_mul,div_lt_iff₀ hn]
  simpa [mul_comm] using hs

theorem supportOne (h : P.ConvexRealization) (f : F) :
    ∃ a : Space d, (∀ i, P.incident f i → ⟪a,P.p i-P.centroid⟫ = 1) ∧
      ∀ i, ¬ P.incident f i → ⟪a,P.p i-P.centroid⟫ < 1 := by
  have height := sub_pos.mpr (P.centroidBelow h f)
  obtain ⟨_,_,_,_,_,faces,_⟩ := h
  have face := (faces f).2.1
  have hr : P.root f ∈ P.facetLabels f := P.root_incident f
  rw [face] at hr
  refine ⟨(⟪P.a f,P.p (P.root f)⟫ - ⟪P.a f,P.centroid⟫)⁻¹ • P.a f, ?_, ?_⟩
  · intro i hi
    change i ∈ P.facetLabels f at hi
    rw [face] at hi
    rw [real_inner_smul_left,inner_sub_right,(hr i).antisymm (hi (P.root f)),inv_mul_cancel₀ height.ne']
  · intro i hi
    have lt : ⟪P.a f,P.p i⟫ < ⟪P.a f,P.p (P.root f)⟫ := by
      refine lt_of_le_of_ne (hr i) ?_
      intro he
      apply hi
      change i ∈ P.facetLabels f
      rw [face]
      intro j
      exact he.symm ▸ hr j
    rw [real_inner_smul_left,inner_sub_right,← div_eq_inv_mul,div_lt_one height]
    linarith
end ProjectiveRigidity.Framework
end

section
-- Port of Rigidity.NormalVelocity

namespace ProjectiveRigidity.Framework
open scoped RealInnerProductSpace
open Module
variable {d : ℕ} {V F : Type*} (P : Framework d V F)

theorem facetDirections (h : P.ConvexRealization) (f : F) :
    vectorSpan ℝ (P.p '' P.facetLabels f) = (innerₗ _ (P.a f)).ker := by
  obtain ⟨unit,eq,dim⟩ := h.2.2.2.2.2.1 f
  have nz : innerₗ _ (P.a f) ≠ 0 := by
    intro hz
    have zero := LinearMap.congr_fun hz (P.a f)
    simp only [innerₗ_apply_apply, LinearMap.zero_apply, inner_self_eq_zero] at zero
    simp [zero] at unit
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [vectorSpan_eq_span_vsub_set_right ℝ
      (Set.mem_image_of_mem P.p (show P.root f ∈ P.facetLabels f from P.root_incident f)),
      Submodule.span_le]
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    have hr : P.root f ∈ P.facetLabels f := P.root_incident f
    rw [eq] at hi hr
    change ⟪P.a f, P.p i - P.p (P.root f)⟫ = 0
    rw [inner_sub_right, sub_eq_zero]
    exact le_antisymm (hr i) (hi _)
  · have rank := Module.Dual.finrank_ker_add_one_of_ne_zero nz
    rw [show finrank ℝ (Space d) = d by simp [Space]] at rank
    omega

theorem motion_of_stationary_vertices (h : P.ConvexRealization)
    {v : Velocities d V F} (hv : P.IsMotion v) (zero : v.1 = 0) : v = 0 := by
  refine Prod.ext zero (funext fun f => ?_)
  have tangent : v.2 f ∈ vectorSpan ℝ (P.p '' P.facetLabels f) := by
    rw [P.facetDirections h f]
    exact hv.2.2 f
  have orth : vectorSpan ℝ (P.p '' P.facetLabels f) ≤ (innerₗ _ (v.2 f)).ker := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ
      (Set.mem_image_of_mem P.p (show P.root f ∈ P.facetLabels f from P.root_incident f)),
      Submodule.span_le]
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    change ⟪v.2 f, P.p i - P.p (P.root f)⟫ = 0
    simpa [zero] using hv.2.1 f i hi
  exact inner_self_eq_zero.mp (show ⟪v.2 f,v.2 f⟫ = 0 from orth tangent)

theorem vertexProjection_injective (h : P.ConvexRealization) :
    Function.Injective (fun v : P.motions => v.val.1) := by
  intro u v he
  apply Subtype.ext
  exact sub_eq_zero.mp (P.motion_of_stationary_vertices h
    (v := u.val - v.val) (P.motions.sub_mem u.property v.property) (sub_eq_zero.mpr he))

end ProjectiveRigidity.Framework
end

section
-- Port of Rigidity.ImageFaces

namespace ProjectiveRigidity.Framework
open Matrix
open scoped RealInnerProductSpace
variable {d : ℕ} {V F : Type*} (P : Framework d V F) {g : HomMatrix d}

theorem image_lift (hg : P.Admissible g) (i : V) :
    g *ᵥ P.homogeneous i =
      P.denominator g i • (P.projectiveImage g).homogeneous i := by
  ext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp [homogeneous, denominator]
  · simp [homogeneous, projectiveImage, mul_div_cancel₀ _ (hg.2 i).ne']

theorem pullback_form (hg : P.Admissible g) (i : V) (w : Fin (d+1) → ℝ) :
    P.homogeneous i ⬝ᵥ (g.transpose *ᵥ w) =
      P.denominator g i * ((P.projectiveImage g).homogeneous i ⬝ᵥ w) := by
  rw [dotProduct_transpose_mulVec, P.image_lift hg, dotProduct_smul, dotProduct_comm w]
  rfl

theorem pushforward_form (hg : P.Admissible g) (i : V) (w : Fin (d+1) → ℝ) :
    P.denominator g i * ((P.projectiveImage g).homogeneous i ⬝ᵥ (g⁻¹.transpose *ᵥ w)) =
      P.homogeneous i ⬝ᵥ w := by
  rw [← P.pullback_form hg, mulVec_mulVec, ← transpose_mul,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.1), transpose_one, one_mulVec]

def spatialPart (w : Fin (d+1) → ℝ) : Space d :=
  WithLp.toLp 2 fun k => w k.castSucc

theorem lift_pairing (i : V) (w : Fin (d+1) → ℝ) :
    P.homogeneous i ⬝ᵥ w = ⟪spatialPart w, P.p i⟫ + w (Fin.last d) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  rw [Fin.sum_univ_castSucc]
  simp [homogeneous, spatialPart]

def supportForm (a : Space d) (i : V) : Fin (d+1) → ℝ :=
  Fin.snoc (fun k => a k) (-⟪a,P.p i⟫)

theorem support_pairing (a : Space d) (i j : V) :
    P.homogeneous j ⬝ᵥ P.supportForm a i = ⟪a,P.p j⟫ - ⟪a,P.p i⟫ := by
  rw [P.lift_pairing]
  have eq : spatialPart (P.supportForm a i) = a := by ext; simp [spatialPart, supportForm]
  rw [eq]
  simp [supportForm, sub_eq_add_neg]

theorem support_zero_set (w : Fin (d+1) → ℝ) (i : V)
    (hi : P.homogeneous i ⬝ᵥ w = 0) (hn : ∀ j, P.homogeneous j ⬝ᵥ w ≤ 0) :
    P.supportVertices (spatialPart w) = {j | P.homogeneous j ⬝ᵥ w = 0} := by
  ext j
  change (∀ k, ⟪spatialPart w,P.p k⟫ ≤ ⟪spatialPart w,P.p j⟫) ↔ _
  simp only [Set.mem_ofPred_eq, lift_pairing] at hi hn ⊢
  constructor
  · intro h
    linarith [h i, hn j]
  · intro h k
    linarith [hn k]

theorem support_at_max (a : Space d) {i : V} (hi : i ∈ P.supportVertices a) :
    P.supportVertices a = {j | P.homogeneous j ⬝ᵥ P.supportForm a i = 0} := by
  ext j
  simp only [Set.mem_ofPred_eq, P.support_pairing, sub_eq_zero]
  exact ⟨fun h => le_antisymm (hi j) (h i), fun h k => (hi k).trans h.ge⟩

theorem image_support (hg : P.Admissible g) (a : Space d) {i : V}
    (hi : i ∈ P.supportVertices a) :
    (P.projectiveImage g).supportVertices (spatialPart (g⁻¹.transpose *ᵥ P.supportForm a i)) =
      P.supportVertices a := by
  rw [(P.projectiveImage g).support_zero_set _ i, P.support_at_max a hi]
  · ext j
    simp only [Set.mem_ofPred_eq, ← P.pushforward_form hg j (P.supportForm a i),
      mul_eq_zero, (hg.2 j).ne', false_or]
  · apply (mul_eq_zero_iff_left (hg.2 i).ne').mp
    rw [P.pushforward_form hg, P.support_pairing, sub_self]
  · intro j
    apply nonpos_of_mul_nonpos_right _ (hg.2 j)
    rw [P.pushforward_form hg, P.support_pairing]
    exact sub_nonpos.mpr (hi j)

theorem preimage_support (hg : P.Admissible g) (a : Space d) {i : V}
    (hi : i ∈ (P.projectiveImage g).supportVertices a) :
    P.supportVertices (spatialPart (g.transpose *ᵥ (P.projectiveImage g).supportForm a i)) =
      (P.projectiveImage g).supportVertices a := by
  rw [P.support_zero_set _ i, (P.projectiveImage g).support_at_max a hi]
  · ext j
    simp only [Set.mem_ofPred_eq, P.pullback_form hg, mul_eq_zero, (hg.2 j).ne', false_or]
  · rw [P.pullback_form hg, support_pairing, sub_self, mul_zero]
  · intro j
    rw [P.pullback_form hg, support_pairing]
    exact mul_nonpos_of_nonneg_of_nonpos (hg.2 j).le (sub_nonpos.mpr (hi j))

end ProjectiveRigidity.Framework
end

section
-- Port of Rigidity.CenteredFramework

namespace ProjectiveRigidity.Framework
open scoped RealInnerProductSpace
open Set
variable {d : ℕ} {V F : Type*} [Fintype V] (P : Framework d V F)

def centered (i : V) := P.p i - P.centroid
def height (f : F) := ⟪P.a f,P.centered (P.root f)⟫
def outward (f : F) := (P.height f)⁻¹ • P.a f

theorem height_pos (h : P.ConvexRealization) (f : F) : 0 < P.height f := by
  rw [height, centered, inner_sub_right]
  exact sub_pos.mpr (P.centroidBelow h f)

theorem normal_scale (h : P.ConvexRealization) (f : F) :
    P.a f = P.height f • P.outward f :=
  (smul_inv_smul₀ (P.height_pos h f).ne' _).symm

theorem outward_eq (h : P.ConvexRealization) (f : F) (i : V) (hi : P.incident f i) :
    ⟪P.centered i,P.outward f⟫ = 1 := by
  have eq := (h.2.2.2.2.2.1 f).2.1
  have hr : P.root f ∈ P.facetLabels f := P.root_incident f
  change i ∈ P.facetLabels f at hi
  rw [eq] at hr hi
  rw [real_inner_comm, outward, real_inner_smul_left]
  have same : ⟪P.a f,P.centered i⟫ = P.height f := by
    rw [height,centered,centered,inner_sub_right,inner_sub_right,(hr i).antisymm (hi _)]
  rw [same, inv_mul_cancel₀ (P.height_pos h f).ne']

theorem outward_lt (h : P.ConvexRealization) (f : F) (i : V) (hi : ¬P.incident f i) :
    ⟪P.centered i,P.outward f⟫ < 1 := by
  have eq := (h.2.2.2.2.2.1 f).2.1
  have hr : P.root f ∈ P.facetLabels f := P.root_incident f
  rw [eq] at hr
  rw [real_inner_comm, outward, real_inner_smul_left, ← div_eq_inv_mul,
    div_lt_one (P.height_pos h f), height, centered, centered, inner_sub_right,
    inner_sub_right, sub_lt_sub_iff_right]
  apply lt_of_le_of_ne (hr i)
  intro he
  apply hi
  change i ∈ P.facetLabels f
  rw [eq]
  intro j
  exact (hr j).trans he.ge

/-- Linear functionals on the centered rays of a facet are determined by
their values there, since the support plane misses the new origin. -/
theorem centered_facet_total (h : P.ConvexRealization) (f : F) (v : Space d)
    (hv : ∀ i, P.incident f i → ⟪P.centered i,v⟫ = 0) : v = 0 := by
  have orth : vectorSpan ℝ (P.p '' P.facetLabels f) ≤ (innerₗ _ v).ker := by
    have root : P.root f ∈ P.facetLabels f := P.root_incident f
    rw [vectorSpan_eq_span_vsub_set_right ℝ (mem_image_of_mem P.p root), Submodule.span_le]
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    change ⟪v,P.p i - P.p (P.root f)⟫ = 0
    rw [real_inner_comm, ← sub_sub_sub_cancel_right (P.p i) (P.p (P.root f)) P.centroid,
      inner_sub_left]
    exact sub_eq_zero.mpr ((hv i hi).trans (hv _ root).symm)
  let r := P.centered (P.root f)
  let k := ⟪P.a f,v⟫ / P.height f
  have mem : v - k • r ∈ vectorSpan ℝ (P.p '' P.facetLabels f) := by
    rw [P.facetDirections h]
    change ⟪P.a f,v - k • r⟫ = 0
    rw [inner_sub_right, real_inner_smul_right]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (P.height_pos h f).ne').symm
  have eq : ⟪v,v - k • r⟫ = 0 := orth mem
  have zr : ⟪v,r⟫ = 0 := (real_inner_comm r v).trans (hv _ (P.root_incident f))
  rw [inner_sub_right, real_inner_smul_right, zr, mul_zero, sub_zero, inner_self_eq_zero] at eq
  exact eq

end ProjectiveRigidity.Framework
end

section
-- Port of Rigidity.FaceOrder

namespace ProjectiveRigidity
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*}

/-- Centered vertices, with the origin strictly inside their convex hull. -/
structure Polytope (d : ℕ) (V : Type*) where
  p : V → Space d
  positive : ∀ x : Space d, x ≠ 0 → ∃ i, 0 < ⟪p i,x⟫
  exposed : ∀ i, ∃ x : Space d, ⟪p i,x⟫ = 1 ∧ ∀ j, j ≠ i → ⟪p j,x⟫ < 1

namespace Polytope
variable (P : Polytope d V)

theorem vertex_ne_zero (i : V) : P.p i ≠ 0 := by
  obtain ⟨x,hx,_⟩ := P.exposed i
  intro h
  simp [h] at hx

def exposes (s : Set V) (x : Space d) : Prop :=
  (∀ i ∈ s, ⟪P.p i,x⟫ = 1) ∧ ∀ i ∉ s, ⟪P.p i,x⟫ < 1

/-- Proper faces, including the empty face. The dual face is the set of
supporting forms taking the value one on these labels. -/
abbrev Face := {s : Set V // ∃ x, P.exposes s x}

def origin : P.Face := ⟨∅,0,by simp [exposes]⟩

def vertex (i : V) : P.Face := by
  refine ⟨{i},?_⟩
  obtain ⟨x,hx,h⟩ := P.exposed i
  exact ⟨x,by simpa [exposes] using And.intro hx h⟩

variable {P}

def point (S : P.Face) : Space d :=
  if S = P.origin then 0 else Classical.choose S.property

@[simp] theorem point_origin : point P.origin = 0 := by simp [point]

theorem point_spec (S : P.Face) : P.exposes S.val (point S) := by
  by_cases e : S = P.origin
  · subst S; rw [point_origin]; simp [origin, exposes]
  simp only [point, e, ↓reduceIte]
  exact Classical.choose_spec S.property

theorem on_plane {S : P.Face} {i : V} (hi : i ∈ S.val) : ⟪P.p i, point S⟫ = 1 :=
  (point_spec S).1 i hi

theorem below {S : P.Face} {i : V} (hi : i ∉ S.val) : ⟪P.p i, point S⟫ < 1 :=
  (point_spec S).2 i hi

theorem plane_le (S : P.Face) (i : V) : ⟪P.p i, point S⟫ ≤ 1 := by
  by_cases h : i ∈ S.val
  · exact (on_plane h).le
  · exact (below h).le

theorem mem_of_on {S : P.Face} {i : V} (h : ⟪P.p i, point S⟫ = 1) : i ∈ S.val :=
  by_contra fun hn => (below hn).ne h

theorem new_label {S T : P.Face} (h : S < T) : ∃ v, v ∈ T.val ∧ v ∉ S.val :=
  Set.not_subset.mp h.not_ge

def flat (S : P.Face) : Submodule ℝ (Space d) := Submodule.span ℝ (P.p '' S.val)
def tangent (S : P.Face) := (flat S)ᗮ
def rank (S : P.Face) := finrank ℝ (flat S)
def dim (S : P.Face) := finrank ℝ (tangent S)

theorem rank_dim (S : P.Face) : rank S + dim S = d := by
  rw [rank, dim, tangent, Submodule.finrank_add_finrank_orthogonal]
  simp [Space]

@[simp] theorem flat_origin : flat P.origin = ⊥ := by simp [flat,origin]
@[simp] theorem tangent_origin : tangent P.origin = ⊤ := by simp [tangent]
@[simp] theorem rank_origin : rank P.origin = 0 := by simp [rank]
@[simp] theorem dim_origin : dim P.origin = d := by simpa using rank_dim P.origin

theorem mem_flat {S : P.Face} {i : V} (hi : i ∈ S.val) : P.p i ∈ flat S :=
  Submodule.subset_span (mem_image_of_mem _ hi)

theorem flat_mono {S T : P.Face} (h : S ≤ T) : flat S ≤ flat T :=
  Submodule.span_mono (image_mono h)

theorem tangent_anti {S T : P.Face} (h : S ≤ T) : tangent T ≤ tangent S :=
  Submodule.orthogonal_le (flat_mono h)

theorem perp {S : P.Face} {u v : Space d} (hu : u ∈ flat S) (hv : v ∈ tangent S) :
    ⟪u,v⟫ = 0 := (flat S).inner_right_of_mem_orthogonal hu hv

theorem mem_tangent {S : P.Face} {u : Space d} :
    u ∈ tangent S ↔ ∀ i ∈ S.val, ⟪P.p i,u⟫ = 0 := by
  refine ⟨fun h i hi => perp (mem_flat hi) h, fun h => ?_⟩
  have le : flat S ≤ (innerₗ _ u).ker := by
    unfold flat
    rw [Submodule.span_le]
    rintro _ ⟨i,hi,rfl⟩
    exact (real_inner_comm (P.p i) u).trans (h i hi)
  exact ((flat S).mem_orthogonal' _).mpr fun _ hv => le hv

theorem point_sub_mem {S T : P.Face} (h : S ≤ T) : point T - point S ∈ tangent S := by
  apply mem_tangent.mpr
  intro i hi
  rw [inner_sub_right,on_plane hi,on_plane (show i ∈ T.val from h hi),sub_self]

theorem rank_lt {S T : P.Face} (h : S < T) : rank S < rank T := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_not_ge (flat_mono h.le) ?_
  intro le
  obtain ⟨i,hi,hn⟩ := new_label h
  have z := perp (le (mem_flat hi)) (point_sub_mem h.le)
  rw [inner_sub_right,on_plane hi] at z
  exact (below hn).ne (sub_eq_zero.mp z).symm

theorem dim_lt {S T : P.Face} (h : S < T) : dim T < dim S := by
  have := rank_lt h
  have := rank_dim S
  have := rank_dim T
  omega

theorem eq_of_rank {S T : P.Face} (h : S ≤ T) (r : rank T ≤ rank S) : S = T :=
  h.eq_or_lt.resolve_right fun lt => r.not_gt (rank_lt lt)

@[simp] theorem rank_vertex (i : V) : rank (P.vertex i) = 1 := by
  change finrank ℝ (Submodule.span ℝ (P.p '' ({i} : Set V))) = 1
  rw [image_singleton, finrank_span_singleton (P.vertex_ne_zero i)]

/-- A cover in the face lattice. -/
def Step (S T : P.Face) : Prop := S ≤ T ∧ rank T = rank S + 1
abbrev Link (S : P.Face) := {T : P.Face // Step S T}

theorem Step.lt {S T : P.Face} (h : Step S T) : S < T := by
  apply lt_of_le_of_ne h.1
  intro e
  have := h.2
  rw [e] at this
  omega

theorem Step.dim_eq {S T : P.Face} (h : Step S T) : dim T + 1 = dim S := by
  have := rank_dim S
  have := rank_dim T
  have := h.2
  omega

theorem origin_le (S : P.Face) : P.origin ≤ S := empty_subset _

def vertexLink (i : V) : Link P.origin :=
  ⟨P.vertex i,origin_le _, by simp⟩

def vertexEquiv (P : Polytope d V) : V ≃ Link P.origin :=
  Equiv.ofBijective vertexLink (by
    constructor
    · intro i j h
      have eq : ({i} : Set V) = {j} := congrArg (fun x : Link P.origin => x.val.val) h
      exact singleton_eq_singleton_iff.mp eq
    · intro S
      obtain ⟨i,hi,_⟩ := new_label S.property.lt
      refine ⟨i,Subtype.ext (eq_of_rank (S := P.vertex i) (T := S.val) ?_ ?_)⟩
      · exact singleton_subset_iff.mpr hi
      · simp [S.property.2])

end Polytope
end ProjectiveRigidity
end

section
-- Port of Rigidity.FaceDirections

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S T : P.Face}

/-- Directions along the interval of faces from S to T. -/
def sectionSpace (S T : P.Face) := tangent S ⊓ flat T

theorem section_rank (le : S ≤ T) :
    rank S + finrank ℝ (sectionSpace S T) = rank T :=
  Submodule.finrank_add_inf_finrank_orthogonal (flat_mono le)

theorem split_tangent (le : S ≤ T) {v : Space d} (hv : v ∈ tangent S) :
    ∃ x ∈ sectionSpace S T, ∃ y ∈ tangent T, v = x + y := by
  obtain ⟨x,hx,y,hy,eq⟩ := (flat T).exists_add_mem_mem_orthogonal v
  refine ⟨x, ⟨?_,hx⟩,y,hy,eq⟩
  rw [eq] at hv
  exact ((tangent S).add_mem_iff_left (tangent_anti le hy)).mp hv

theorem section_ext {u : Space d} (hu : u ∈ sectionSpace S T)
    (hz : ∀ i ∈ T.val, i ∉ S.val → ⟪P.p i,u⟫ = 0) : u = 0 := by
  have ht : u ∈ tangent T := by
    apply mem_tangent.mpr
    intro i hi
    by_cases h : i ∈ S.val
    · exact mem_tangent.mp hu.1 _ h
    · exact hz _ hi h
  exact inner_self_eq_zero.mp (perp hu.2 ht)

theorem normal_exists (i : Link S) :
    ∃ b ∈ sectionSpace S i.val, ⟪b,b⟫ = 1 ∧ 0 < ⟪b,point i.val - point S⟫ := by
  obtain ⟨x,hx,y,hy,e⟩ := split_tangent i.property.1 (point_sub_mem i.property.1)
  have nz : x ≠ 0 := by
    intro eq
    rw [eq, zero_add] at e
    obtain ⟨k,hk,hn⟩ := new_label i.property.lt
    have h := mem_tangent.mp hy k hk
    rw [← e, inner_sub_right, on_plane hk] at h
    exact (below hn).ne (sub_eq_zero.mp h).symm
  have pos := norm_pos_iff.mpr nz
  refine ⟨‖x‖⁻¹ • x,(sectionSpace S i.val).smul_mem _ hx,?_,?_⟩
  · rw [real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,
      inv_mul_cancel₀ pos.ne', one_pow]
  · rw [e, real_inner_smul_left, inner_add_right, perp hx.2 hy, add_zero]
    exact mul_pos (inv_pos.mpr pos) (real_inner_self_pos.mpr nz)

/-- Unit outward conormal of the polar facet indexed by i. -/
def b (i : Link S) := Classical.choose (normal_exists i)

def height (i : Link S) := ⟪b i,point i.val - point S⟫

theorem b_mem (i : Link S) : b i ∈ sectionSpace S i.val := (normal_exists i).choose_spec.1
theorem b_tan (i : Link S) : b i ∈ tangent S := (b_mem i).1
theorem b_flat (i : Link S) : b i ∈ flat i.val := (b_mem i).2
theorem b_unit (i : Link S) : ⟪b i,b i⟫ = 1 := (normal_exists i).choose_spec.2.1
theorem height_pos (i : Link S) : 0 < height i := (normal_exists i).choose_spec.2.2
theorem b_ne (i : Link S) : b i ≠ 0 := by
  intro e
  have h := b_unit i
  simp [e] at h

theorem along_step (i : Link S) {v : Space d} (hv : v ∈ sectionSpace S i.val) :
    v = ⟪b i,v⟫ • b i := by
  have eq : Submodule.span ℝ {b i} = sectionSpace S i.val := by
    apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr (b_mem i)))
    rw [finrank_span_singleton (b_ne i)]
    have r := section_rank i.property.1
    rw [i.property.2] at r
    omega
  rw [← eq,Submodule.mem_span_singleton] at hv
  obtain ⟨r,rfl⟩ := hv
  rw [real_inner_smul_right,b_unit,mul_one]

theorem remove_normal (i : Link S) {v : Space d} (hv : v ∈ tangent S) :
    v - ⟪b i,v⟫ • b i ∈ tangent i.val := by
  obtain ⟨x,hx,y,hy,rfl⟩ := split_tangent i.property.1 hv
  rw [inner_add_right,perp (b_flat i) hy,add_zero,← along_step i hx,add_sub_cancel_left]
  exact hy

theorem step_tangent (i : Link S) {v : Space d} (hv : v ∈ tangent S) :
    v ∈ tangent i.val ↔ ⟪b i,v⟫ = 0 := by
  refine ⟨perp (b_flat i), fun e => ?_⟩
  simpa only [e,zero_smul,sub_zero] using remove_normal i hv

theorem height_at (i : Link S) {U : P.Face} (le : i.val ≤ U) :
    ⟪b i,point U - point S⟫ = height i := by
  have eq := perp (b_flat i) (point_sub_mem le)
  rw [inner_sub_right, sub_eq_zero] at eq
  rw [height,inner_sub_right,inner_sub_right,eq]

def slack (S : P.Face) (v : V) := 1 - ⟪P.p v,point S⟫
theorem slack_pos {v : V} (hv : v ∉ S.val) : 0 < slack S v := sub_pos.mpr (below hv)

def ratio (S : P.Face) (v : V) (x : Space d) := ⟪P.p v,x⟫ / slack S v

theorem ratio_point (S : P.Face) {v : V} (hn : v ∉ S.val) {U : P.Face} (hu : v ∈ U.val) :
    ratio S v (point U - point S) = 1 := by
  rw [ratio,inner_sub_right,on_plane hu]
  exact div_self (slack_pos hn).ne'

theorem ratio_step (i : Link S) {v : V} (hv : v ∈ i.val.val) (hn : v ∉ S.val)
    {x : Space d} (hx : x ∈ tangent S) :
    ratio S v x = ⟪b i,x⟫ / height i := by
  let c := ⟪b i,x⟫ / height i
  have ht : x - c • (point i.val - point S) ∈ tangent i.val := by
    rw [step_tangent i ((tangent S).sub_mem hx
      ((tangent S).smul_mem c (point_sub_mem i.property.1))),
      inner_sub_right,real_inner_smul_right, height_at i le_rfl]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (height_pos i).ne').symm
  have eq := mem_tangent.mp ht _ hv
  rw [inner_sub_right,real_inner_smul_right,inner_sub_right,on_plane hv,sub_eq_zero] at eq
  exact (div_eq_iff (slack_pos hn).ne').mpr eq

theorem ratio_bound (i : Link S) (v : V) (hn : v ∉ S.val) :
    ratio S v (point i.val - point S) ≤ 1 := by
  rw [ratio, div_le_one (slack_pos hn), inner_sub_right, slack]
  exact sub_le_sub (plane_le i.val v) le_rfl

theorem ratio_strict (i : Link S) (v : V) (hn : v ∉ S.val) (hi : v ∉ i.val.val) :
    ratio S v (point i.val - point S) < 1 := by
  rw [ratio, div_lt_one (slack_pos hn), inner_sub_right, slack]
  exact sub_lt_sub_right (below hi) _

theorem step_strict {i j : Link S} (ne : j ≠ i) :
    ⟪b j,point i.val - point S⟫ < height j := by
  have notle : ¬ j.val ≤ i.val := fun h =>
    ne (Subtype.ext (eq_of_rank h (by rw [i.property.2,j.property.2])))
  obtain ⟨v,hv,hn⟩ := Set.not_subset.mp notle
  have h : v ∉ S.val := fun e => hn (i.property.1 e)
  have lt := ratio_strict i v h hn
  rwa [ratio_step j hv h (point_sub_mem i.property.1), div_lt_one (height_pos j)] at lt

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.FacePivot

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

open Filter
open scoped Topology
variable {S T : P.Face}

/-- On a one-dimensional interval, the new labels all give the same
linear functional after division by the slack. The converse follows by
testing on the orthogonal complement of the smaller face. -/
theorem step_of_equal_ratios (lt : S < T)
    (same : ∀ x ∈ tangent S, ∀ v ∈ T.val \ S.val, ∀ w ∈ T.val \ S.val,
      ratio S v x = ratio S w x) : Step S T := by
  obtain ⟨i,hi,hn⟩ := new_label lt
  obtain ⟨y,hy,z,hz,e⟩ := split_tangent lt.le (point_sub_mem lt.le)
  have pair (v : V) (hv : v ∈ T.val) : ⟪P.p v,y⟫ = slack S v := by
    have eq := congrArg (fun x => ⟪P.p v,x⟫) e
    simp only [inner_sub_right,inner_add_right, on_plane hv, mem_tangent.mp hz v hv,
      add_zero] at eq
    exact eq.symm
  have rep (x : Space d) (hx : x ∈ sectionSpace S T) : x = ratio S i x • y := by
    apply sub_eq_zero.mp
    apply section_ext ((sectionSpace S T).sub_mem hx ((sectionSpace S T).smul_mem _ hy))
    intro j hj nj
    rw [inner_sub_right, real_inner_smul_right, pair j hj,
      same x hx.1 i ⟨hi,hn⟩ j ⟨hj,nj⟩, ratio, div_mul_cancel₀ _ (slack_pos nj).ne', sub_self]
  have sp : sectionSpace S T = Submodule.span ℝ {y} := by
    apply le_antisymm _ (Submodule.span_le.mpr (singleton_subset_iff.mpr hy))
    intro x hx
    exact Submodule.mem_span_singleton.mpr ⟨_,(rep x hx).symm⟩
  have nz : y ≠ 0 := by
    intro he
    have h := pair i hi
    rw [he, inner_zero_right] at h
    exact (slack_pos hn).ne h
  have r := section_rank lt.le
  rw [sp, finrank_span_singleton nz] at r
  exact ⟨lt.le,r.symm⟩

variable [Fintype V]

/-- A sufficiently small change of the supporting form cuts out precisely
the zero set of a nonpositive functional on a face. -/
theorem face_cut (T : P.Face) (u : Space d) (le : ∀ i ∈ T.val, ⟪P.p i,u⟫ ≤ 0) :
    ∃ R : P.Face, R.val = {i ∈ T.val | ⟪P.p i,u⟫ = 0} := by
  have ev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ i, i ∉ T.val →
      ⟪P.p i, point T + t • u⟫ < 1 := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ T.val
    · exact Eventually.of_forall fun _ h => (h hi).elim
    have hc : Continuous (fun t : ℝ => ⟪P.p i,point T + t • u⟫) := by fun_prop
    have h0 : ⟪P.p i,point T + (0 : ℝ) • u⟫ < 1 := by simpa using below hi
    exact (hc.continuousAt.eventually (gt_mem_nhds h0)).mono fun _ ht _ => ht
  obtain ⟨t,ht,good⟩ := (eventually_mem_nhdsWithin.and (ev.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))).exists
  refine ⟨⟨_,point T + t • u,?_⟩,rfl⟩
  constructor
  · rintro i ⟨hi,hz⟩
    rw [inner_add_right,real_inner_smul_right,on_plane hi,hz,mul_zero,add_zero]
  · intro i hn
    by_cases hi : i ∈ T.val
    · have hlt : ⟪P.p i,u⟫ < 0 := lt_of_le_of_ne (le i hi) fun e => hn ⟨hi,e⟩
      rw [inner_add_right,real_inner_smul_right,on_plane hi]
      exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg ht hlt)
    · exact good i hi

theorem maximizing_face (lt : S < T) {x : Space d} (hx : x ∈ tangent S) :
    ∃ R : P.Face, S < R ∧ R ≤ T ∧
      ∀ i ∈ R.val \ S.val, ∀ j ∈ T.val \ S.val, ratio S j x ≤ ratio S i x := by
  obtain ⟨i,hi,hmax⟩ := Set.exists_max_image (T.val \ S.val) (fun v => ratio S v x)
    (Set.toFinite _) (new_label lt)
  let m := ratio S i x
  let u := x - m • (point T - point S)
  have eq (j : V) (hj : j ∈ T.val) :
      ⟪P.p j,u⟫ = ⟪P.p j,x⟫ - m * slack S j := by
    unfold u
    rw [inner_sub_right,real_inner_smul_right,inner_sub_right,on_plane hj]
    rfl
  have onS (j : V) (hj : j ∈ S.val) : ⟪P.p j,u⟫ = 0 :=
    mem_tangent.mp ((tangent S).sub_mem hx
      ((tangent S).smul_mem _ (point_sub_mem lt.le))) j hj
  obtain ⟨R,hR⟩ := face_cut T u (by
    intro j hj
    by_cases h : j ∈ S.val
    · exact (onS j h).le
    rw [eq j hj,sub_nonpos]
    exact (div_le_iff₀ (slack_pos h)).mp (hmax j ⟨hj,h⟩))
  have mem (j : V) : j ∈ R.val ↔ j ∈ T.val ∧ ⟪P.p j,u⟫ = 0 := by rw [hR]; rfl
  have ir : i ∈ R.val := by
    refine (mem i).mpr ⟨hi.1,?_⟩
    rw [eq _ hi.1,sub_eq_zero]
    exact (div_mul_cancel₀ _ (slack_pos hi.2).ne').symm
  refine ⟨R,lt_of_le_not_ge (fun j hj => (mem j).mpr ⟨lt.le hj,onS j hj⟩)
    (fun h => hi.2 (h ir)), fun j hj => ((mem j).mp hj).1, ?_⟩
  intro j hj k hk
  obtain ⟨jt,jz⟩ := (mem j).mp hj.1
  rw [eq _ jt,sub_eq_zero] at jz
  exact (hmax k hk).trans ((div_eq_iff (slack_pos hj.2).ne').mpr jz).symm.le

theorem link_below (lt : S < T) : ∃ i : Link S, i.val ≤ T := by
  let A : Set P.Face := {R | S < R ∧ R ≤ T}
  obtain ⟨R,⟨sr,rt⟩,minimal⟩ := Set.exists_min_image A rank (Set.toFinite _) ⟨T,lt,le_rfl⟩
  refine ⟨⟨R,step_of_equal_ratios sr ?_⟩,rt⟩
  intro x hx v hv w hw
  obtain ⟨Q,sq,qr,best⟩ := maximizing_face sr hx
  have eq := eq_of_rank qr (minimal Q ⟨sq,qr.trans rt⟩)
  subst Q
  exact le_antisymm (best w hw v hv) (best v hv w hw)

theorem maximizing_link (lt : S < T) {x : Space d} (hx : x ∈ tangent S) :
    ∃ i : Link S, i.val ≤ T ∧
      ∀ j ∈ T.val \ S.val, ratio S j x ≤ ⟪b i,x⟫ / height i := by
  obtain ⟨R,sr,rt,best⟩ := maximizing_face lt hx
  obtain ⟨i,ir⟩ := link_below sr
  obtain ⟨v,hv,hn⟩ := new_label i.property.lt
  exact ⟨i,ir.trans rt,fun j hj =>
    (best v ⟨ir hv,hn⟩ j hj).trans_eq (ratio_step i hv hn hx)⟩

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.FaceSpan

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S T : P.Face}

theorem distinct_normals {i j : Link S} (e : b i = b j) : i = j := by
  by_contra ne
  have hj := step_strict ne
  have hi := step_strict (Ne.symm ne)
  rw [e] at hj
  rw [← e] at hi
  exact lt_asymm hj hi

variable [Fintype V]

/-- Moving a polar support point along a tangent ray, take the first
vertex inequality that becomes tight. A cover contained in the resulting
face gives a maximizing conormal. -/
theorem first_contact {u : Space d} (hu : u ∈ tangent S) (nz : u ≠ 0) :
    ∃ i : Link S, 0 < ⟪b i,u⟫ ∧
      ∀ v ∉ S.val, ratio S v u ≤ ⟪b i,u⟫ / height i := by
  obtain ⟨v,hv⟩ := P.positive u nz
  have hn : v ∉ S.val := fun h => hv.ne' (mem_tangent.mp hu v h)
  obtain ⟨j,hj,best⟩ := Set.exists_max_image (S.valᶜ) (fun k => ratio S k u)
    (Set.toFinite _) ⟨v,hn⟩
  let m := ratio S j u
  have pos : 0 < m := (div_pos hv (slack_pos hn)).trans_le (best v hn)
  let y := point S + m⁻¹ • u
  have on_ (k : V) (hk : k ∈ S.val) : ⟪P.p k,y⟫ = 1 := by
    unfold y
    rw [inner_add_right,real_inner_smul_right,mem_tangent.mp hu k hk,mul_zero,
      add_zero,on_plane hk]
  have eval (k : V) : ⟪P.p k,y⟫ = ⟪P.p k,point S⟫ + ⟪P.p k,u⟫ / m := by
    unfold y
    rw [inner_add_right,real_inner_smul_right,div_eq_inv_mul]
  have eq (k : V) (hk : k ∉ S.val) : ⟪P.p k,y⟫ = 1 ↔ ratio S k u = m := by
    rw [eval, add_comm, ← eq_sub_iff_add_eq, div_eq_iff pos.ne', ratio, div_eq_iff (slack_pos hk).ne']
    simp [slack,mul_comm]
  have le (k : V) : ⟪P.p k,y⟫ ≤ 1 := by
    by_cases hk : k ∈ S.val
    · exact (on_ k hk).le
    rw [eval,add_comm,← le_sub_iff_add_le,div_le_iff₀ pos,mul_comm]
    exact (div_le_iff₀ (slack_pos hk)).mp (best k hk)
  let T : P.Face := ⟨{k | ⟪P.p k,y⟫ = 1},y,fun _ e => e,
    fun k he => lt_of_le_of_ne (le k) he⟩
  have st : S < T := lt_of_le_not_ge (fun k hk => on_ k hk)
    (fun h => hj (h ((eq j hj).mpr rfl)))
  obtain ⟨i,hi⟩ := link_below st
  obtain ⟨k,hk,hks⟩ := new_label i.property.lt
  have value : ⟪b i,u⟫ / height i = m :=
    (ratio_step i hk hks hu).symm.trans ((eq k hks).mp (hi hk))
  refine ⟨i, ?_, fun l hl => (best l hl).trans_eq value.symm⟩
  rw [(div_eq_iff (height_pos i).ne').mp value]
  exact mul_pos pos (height_pos i)

theorem link_total {x : Space d} (hx : x ∈ tangent S)
    (zero : ∀ i : Link S, ⟪b i,x⟫ = 0) : x = 0 := by
  by_contra ne
  obtain ⟨i,hi,_⟩ := first_contact hx ne
  exact hi.ne' (zero i)

theorem link_nonempty (hd : 0 < dim S) : Nonempty (Link S) := by
  obtain ⟨x,hx,nz⟩ := (tangent S).exists_mem_ne_zero_of_ne_bot
    (by intro e; rw [dim,e,finrank_bot] at hd; exact lt_irrefl _ hd)
  exact ⟨(first_contact hx nz).choose⟩

omit [Fintype V] in
theorem no_link (hd : dim S = 0) (i : Link S) : False := by
  have := i.property.dim_eq
  omega

theorem interval_total (st : S ≤ T) {x : Space d} (hx : x ∈ tangent S)
    (zero : ∀ i : Link S, i.val ≤ T → ⟪b i,x⟫ = 0) : x ∈ tangent T := by
  rcases st.eq_or_lt with rfl | lt
  · exact hx
  obtain ⟨i,hi,top⟩ := maximizing_link lt hx
  obtain ⟨j,hj,bot⟩ := maximizing_link lt ((tangent S).neg_mem hx)
  apply mem_tangent.mpr
  intro k hk
  by_cases h : k ∈ S.val
  · exact mem_tangent.mp hx k h
  have upper := top k ⟨hk,h⟩
  have lower := bot k ⟨hk,h⟩
  rw [zero i hi,zero_div,ratio,div_le_iff₀ (slack_pos h),zero_mul] at upper
  rw [inner_neg_right,zero j hj,neg_zero,zero_div,ratio,inner_neg_right,
    div_le_iff₀ (slack_pos h),zero_mul,neg_nonpos] at lower
  exact le_antisymm upper lower

theorem section_total (st : S ≤ T) {x : Space d} (hx : x ∈ sectionSpace S T)
    (zero : ∀ i : Link S, i.val ≤ T → ⟪b i,x⟫ = 0) : x = 0 :=
  inner_self_eq_zero.mp (perp hx.2 (interval_total st hx.1 zero))

omit [Fintype V] in
/-- The polar interval in dimension one has exactly the two opposite
unit conormals. -/
theorem one_dim_normals (hd : dim S = 1) (i j : Link S) (ne : j ≠ i) :
    b j = -b i := by
  have sub : tangent S = sectionSpace S i.val := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq inf_le_left
    have r := section_rank i.property.1
    rw [i.property.2] at r
    change finrank ℝ (sectionSpace S i.val) = dim S
    omega
  have e := along_step i (v := b j) (sub ▸ b_tan j)
  let c := ⟪b i,b j⟫
  have sq : c * c = 1 := by
    have eq := b_unit j
    rw [e, real_inner_smul_left, real_inner_smul_right, b_unit, mul_one] at eq
    exact eq
  have cn : c ≠ 1 := fun hc => ne (distinct_normals (by rw [e, show ⟪b i,b j⟫ = 1 from hc,one_smul]))
  have cm : c = -1 := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (c - 1) * (c - -1) = 0 by nlinarith)).resolve_left
    exact sub_ne_zero.mpr cn
  rw [e,show ⟪b i,b j⟫ = -1 from cm,neg_one_smul]

theorem opposite_exists (i : Link S) : ∃ j : Link S, j ≠ i := by
  obtain ⟨j,hj,_⟩ := first_contact ((tangent S).neg_mem (b_tan i)) (neg_ne_zero.mpr (b_ne i))
  refine ⟨j,fun e => ?_⟩
  rw [e,inner_neg_right,b_unit] at hj
  norm_num at hj

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.FaceDiamond

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S : P.Face} (i : Link S) (U : Link i.val)

theorem upper_orth : ⟪b i,b U⟫ = 0 := perp (b_flat i) (b_tan U)

theorem upper_mem : b U ∈ tangent S := tangent_anti i.property.1 (b_tan U)

theorem expand_two {v : Space d} (hv : v ∈ sectionSpace S U.val) :
    v = ⟪b i,v⟫ • b i + ⟪b U,v⟫ • b U := by
  have mem : v - ⟪b i,v⟫ • b i ∈ sectionSpace i.val U.val :=
    ⟨remove_normal i hv.1, (flat U.val).sub_mem hv.2
      ((flat U.val).smul_mem _ (flat_mono U.property.1 (b_flat i)))⟩
  have e := along_step U mem
  rw [inner_sub_right,real_inner_smul_right,real_inner_comm (b i) (b U),
    upper_orth,mul_zero,sub_zero] at e
  exact (sub_eq_iff_eq_add'.mp e)

theorem incomparable {i j : Link S} (ne : j ≠ i) : ¬ j.val ≤ i.val :=
  fun le => ne (Subtype.ext (eq_of_rank le (by rw [i.property.2,j.property.2])))

theorem other_positive {j : Link S} (le : j.val ≤ U.val) (ne : j ≠ i) :
    0 < ⟪b U,b j⟫ := by
  obtain ⟨v,hv,hn⟩ := Set.not_subset.mp (incomparable ne)
  have e₁ := ratio_step U (le hv) hn (b_tan U)
  rw [b_unit,ratio] at e₁
  have pos := (div_eq_iff (slack_pos hn).ne').mp e₁
  have k : v ∉ S.val := fun h => hn (i.property.1 h)
  have e₂ := ratio_step j hv k (upper_mem i U)
  rw [ratio,pos] at e₂
  rw [real_inner_comm, (eq_div_iff (height_pos j).ne').mp e₂ |>.symm]
  exact mul_pos (div_pos (mul_pos (one_div_pos.mpr (height_pos U)) (slack_pos hn))
    (slack_pos k)) (height_pos j)

theorem other_unique {j k : Link S}
    (jle : j.val ≤ U.val) (jne : j ≠ i) (kle : k.val ≤ U.val) (kne : k ≠ i) : j = k := by
  have bound (l m : Link S) (hl : l.val ≤ U.val) (nl : l ≠ i)
      (hm : m.val ≤ U.val) (nm : m ≠ i) (diff : l ≠ m) :
      ⟪b i,b m⟫ / ⟪b U,b m⟫ < ⟪b i,b l⟫ / ⟪b U,b l⟫ := by
    let x := point U.val - point m.val
    have pos (j : Link S) (hj : j.val ≤ U.val) (nj : j ≠ m) : 0 < ⟪b j,x⟫ := by
      have e := height_at j hj
      have h := step_strict nj
      unfold x
      rw [inner_sub_right]
      rw [inner_sub_right] at e h
      linarith
    have expand (j : Link S) (h : j.val ≤ U.val) :
        ⟪b j,x⟫ = ⟪b i,b j⟫ * ⟪b i,x⟫ + ⟪b U,b j⟫ * ⟪b U,x⟫ := by
      conv_lhs => rw [expand_two i U (v := b j) ⟨b_tan j,flat_mono h (b_flat j)⟩]
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    have pm := perp (b_flat m) (point_sub_mem hm)
    change ⟪b m,x⟫ = 0 at pm
    have pl := pos l hl diff
    rw [expand m hm] at pm
    rw [expand l hl] at pl
    apply lt_of_mul_lt_mul_right _ (pos i U.property.1 nm.symm).le
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    have e : ⟪b i,b m⟫ * ⟪b i,x⟫ / ⟪b U,b m⟫ = -⟪b U,x⟫ := by
      rw [div_eq_iff (other_positive i U hm nm).ne']
      linarith
    rw [e,lt_div_iff₀ (other_positive i U hl nl)]
    linarith
  by_contra h
  exact lt_asymm (bound j k jle jne kle kne h) (bound k j kle kne jle jne (Ne.symm h))

variable [Fintype V]

theorem other_exists : ∃ j : Link S, j.val ≤ U.val ∧ j ≠ i := by
  obtain ⟨j,le,top⟩ := maximizing_link (i.property.lt.trans U.property.lt) (upper_mem i U)
  obtain ⟨v,hv,hn⟩ := new_label U.property.lt
  refine ⟨j,le,?_⟩
  intro e
  subst j
  have nonpos := top v ⟨hv,fun h => hn (i.property.1 h)⟩
  rw [upper_orth,zero_div,ratio,div_le_iff₀ (slack_pos (fun h => hn (i.property.1 h))),
    zero_mul] at nonpos
  have q := ratio_step U hv hn (b_tan U)
  rw [b_unit,ratio] at q
  exact (div_nonpos_of_nonpos_of_nonneg nonpos (slack_pos hn).le).not_gt
    (q.symm ▸ one_div_pos.mpr (height_pos U))

/-- The second intermediate face in the rank-two interval [S,U]. -/
def other : Link S := (other_exists i U).choose

theorem other_le : (other i U).val ≤ U.val := (other_exists i U).choose_spec.1
theorem other_ne : other i U ≠ i := (other_exists i U).choose_spec.2

theorem other_eq {j : Link S} (le : j.val ≤ U.val) (ne : j ≠ i) : other i U = j :=
  other_unique i U (other_le i U) (other_ne i U) le ne

def back : Link (other i U).val :=
  ⟨U.val,other_le i U,by rw [U.property.2,i.property.2,(other i U).property.2]⟩

@[simp] theorem back_val : (back i U).val = U.val := rfl

@[simp] theorem other_back : other (other i U) (back i U) = i :=
  other_eq _ _ U.property.1 (other_ne i U).symm

theorem intermediate {j : Link S} (le : j.val ≤ U.val) : j = i ∨ j = other i U :=
  or_iff_not_imp_left.mpr fun ne => (other_eq i U le ne).symm

abbrev Flags (S : P.Face) := Σ i : Link S, Link i.val

def reverseFlag (e : Flags S) : Flags S := ⟨other e.1 e.2, back e.1 e.2⟩

omit [Fintype V] in
theorem flag_ext {x y : Flags S} (e : x.1 = y.1) (e' : x.2.val = y.2.val) : x = y := by
  obtain ⟨i,U⟩ := x
  obtain ⟨j,W⟩ := y
  change i = j at e
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext e')

theorem reverse_involutive : Function.Involutive (reverseFlag (S := S)) := by
  rintro ⟨i,U⟩
  exact flag_ext (other_back i U) rfl

theorem sum_reverse {A : Type*} [AddCommMonoid A] (S : P.Face)
    (f : ∀ i : Link S, Link i.val → A) :
    ∑ i : Link S, ∑ U : Link i.val, f (other i U) (back i U) =
      ∑ i : Link S, ∑ U : Link i.val, f i U := by
  let e := (reverse_involutive (S := S)).toPerm
  have eq := Equiv.sum_comp e (fun x : Flags S => f x.1 x.2)
  simp only [Fintype.sum_sigma] at eq
  exact eq

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.FaceAngles

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face} (i : Link S) (U : Link i.val)

def cosine := ⟪b i,b (other i U)⟫
def sine := ⟪b U,b (other i U)⟫

theorem sine_pos : 0 < sine i U := other_positive i U (other_le i U) (other_ne i U)

theorem b_other : b (other i U) = cosine i U • b i + sine i U • b U :=
  expand_two i U ⟨b_tan _,flat_mono (other_le i U) (b_flat _)⟩

theorem sine_cosine : cosine i U ^ 2 + sine i U ^ 2 = 1 := by
  have eq := b_unit (other i U)
  conv_lhs at eq => lhs; rw [b_other]
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left] at eq
  simpa only [cosine,sine,pow_two] using eq

@[simp] theorem cosine_back : cosine (other i U) (back i U) = cosine i U := by
  rw [cosine,other_back,real_inner_comm]
  rfl

@[simp] theorem sine_back : sine (other i U) (back i U) = sine i U := by
  have eq := sine_cosine (other i U) (back i U)
  rw [cosine_back] at eq
  nlinarith [sine_cosine i U,sine_pos i U,sine_pos (other i U) (back i U)]

theorem pair_other (x : Space d) :
    ⟪b (other i U),x⟫ = cosine i U * ⟪b i,x⟫ + sine i U * ⟪b U,x⟫ := by
  rw [b_other,inner_add_left,real_inner_smul_left,real_inner_smul_left]

theorem pair_upper (x : Space d) :
    ⟪b U,x⟫ = (⟪b (other i U),x⟫ - cosine i U * ⟪b i,x⟫) / sine i U := by
  rw [eq_div_iff (sine_pos i U).ne',pair_other]
  ring

theorem pair_back (x : Space d) :
    ⟪b (back i U),x⟫ = (⟪b i,x⟫ - cosine i U * ⟪b (other i U),x⟫) / sine i U := by
  rw [pair_upper (other i U) (back i U), other_back, cosine_back, sine_back]

theorem upper_height {T : P.Face} (le : U.val ≤ T) :
    ⟪b U,point T - point S⟫ =
      (height (other i U) - cosine i U * height i) / sine i U := by
  rw [pair_upper, height_at _ ((other_le i U).trans le), height_at i (U.property.1.trans le)]

/-- Reversing a rank-two flag reverses its oriented orthonormal frame. -/
theorem wedge_swap (x y : Space d) :
    ⟪b i,x⟫ * ⟪b U,y⟫ - ⟪b i,y⟫ * ⟪b U,x⟫ =
      -(⟪b (other i U),x⟫ * ⟪b (back i U),y⟫ -
        ⟪b (other i U),y⟫ * ⟪b (back i U),x⟫) := by
  rw [pair_upper i U x,pair_upper i U y,pair_back i U x,pair_back i U y]
  ring

theorem wedge_sum {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : P.Face) (x y : P.Face → Space d) (v : P.Face → E) :
    (∑ i : Link S, ∑ U : Link i.val,
      (⟪b i,x U.val⟫ * ⟪b U,y U.val⟫) • v U.val) =
    ∑ i : Link S, ∑ U : Link i.val,
      (⟪b i,y U.val⟫ * ⟪b U,x U.val⟫) • v U.val := by
  let f (i : Link S) (U : Link i.val) :=
    (⟪b i,x U.val⟫ * ⟪b U,y U.val⟫ - ⟪b i,y U.val⟫ * ⟪b U,x U.val⟫) • v U.val
  have neg (i : Link S) (U : Link i.val) : f (other i U) (back i U) = -f i U := by
    unfold f
    rw [wedge_swap i U, neg_smul, neg_neg]
    rfl
  have eq := sum_reverse S f
  simp only [neg, Finset.sum_neg_distrib] at eq
  have zero : ∑ i : Link S, ∑ U : Link i.val, f i U = 0 := by
    have e := neg_eq_iff_add_eq_zero.mp eq
    have sm : (2 : ℝ) • (∑ i : Link S, ∑ U : Link i.val, f i U) = 0 := by
      rwa [two_smul]
    exact (smul_eq_zero.mp sm).resolve_left two_ne_zero
  simpa only [f,sub_smul,Finset.sum_sub_distrib,sub_eq_zero] using zero

theorem wedge_scalar (S : P.Face) (x y : P.Face → Space d) (v : P.Face → ℝ) :
    (∑ i : Link S, ∑ U : Link i.val,
      v U.val * ⟪b i,x U.val⟫ * ⟪b U,y U.val⟫) =
    ∑ i : Link S, ∑ U : Link i.val,
      v U.val * ⟪b i,y U.val⟫ * ⟪b U,x U.val⟫ := by
  simpa only [smul_eq_mul,mul_assoc,mul_left_comm,mul_comm] using wedge_sum S x y v

theorem link_star_total (i : Link S) {x : Space d} (hx : x ∈ tangent S)
    (hi : ⟪b i,x⟫ = 0) (hn : ∀ U : Link i.val, ⟪b (other i U),x⟫ = 0) : x = 0 := by
  apply link_total ((step_tangent i hx).mpr hi)
  intro U
  rw [pair_upper,hn,hi,mul_zero,sub_zero,zero_div]

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.PolarWeights

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S T : P.Face}

/-- Pyramidal recursion on the polar faces. The proof uses the recursion
directly, so no regularity of a volume function is required. -/
def mass (S : P.Face) : ℝ :=
  if dim S = 0 then 1 else
    (∑ i : Link S, mass i.val * height i) / (dim S : ℝ)
termination_by dim S
decreasing_by exact dim_lt i.property.lt

theorem mass_zero (hd : dim S = 0) : mass S = 1 := by rw [mass, if_pos hd]

theorem mass_pos (S : P.Face) : 0 < mass S := by
  induction S using (measure (dim (P := P))).wf.induction with
  | h S ih =>
    rw [mass]
    split_ifs with h
    · exact one_pos
    have pos := Nat.pos_of_ne_zero h
    have := link_nonempty pos
    exact div_pos (Finset.sum_pos (fun i _ =>
      mul_pos (ih i.val (dim_lt i.property.lt)) (height_pos i)) Finset.univ_nonempty)
      (by exact_mod_cast pos)

theorem mass_rec (S : P.Face) :
    (∑ i : Link S, mass i.val * height i) = (dim S : ℝ) * mass S := by
  by_cases hd : dim S = 0
  · have : IsEmpty (Link S) := ⟨no_link hd⟩
    simp [hd]
  rw [mass, if_neg hd, mul_div_cancel₀ _ (by exact_mod_cast hd)]

/-- Centroid of each polar face, specified by its first moment. -/
def center (S : P.Face) : Space d :=
  (((dim S : ℝ) + 1) * mass S)⁻¹ •
    (mass S • point S + ∑ i : Link S, (mass i.val * height i) • center i.val)
termination_by dim S
decreasing_by exact dim_lt i.property.lt

theorem center_zero (hd : dim S = 0) : center S = point S := by
  have : IsEmpty (Link S) := ⟨no_link hd⟩
  rw [center]
  simp [mass_zero hd,hd]

theorem center_rec (S : P.Face) :
    (((dim S : ℝ) + 1) * mass S) • center S =
      mass S • point S + ∑ i : Link S, (mass i.val * height i) • center i.val := by
  rw [center]
  exact smul_inv_smul₀ (mul_ne_zero (by positivity) (mass_pos S).ne') _

theorem center_mem (S : P.Face) : center S - point S ∈ tangent S := by
  induction S using (measure (dim (P := P))).wf.induction with
  | h S ih =>
    apply mem_tangent.mpr
    intro v hv
    have eq (i : Link S) : ⟪P.p v,center i.val⟫ = 1 := by
      have vi : v ∈ i.val.val := i.property.1 hv
      have e := mem_tangent.mp (ih i.val (dim_lt i.property.lt)) v vi
      rwa [inner_sub_right,on_plane vi, sub_eq_zero] at e
    have h := congrArg (fun x => ⟪P.p v,x⟫) (center_rec S)
    simp only [real_inner_smul_right,inner_add_right,inner_sum,on_plane hv,eq,
      mul_one,mass_rec] at h
    rw [inner_sub_right, on_plane hv, sub_eq_zero]
    apply mul_left_cancel₀ (show ((dim S : ℝ) + 1) * mass S ≠ 0 from
      mul_ne_zero (by positivity) (mass_pos S).ne')
    rw [h]; ring

theorem center_sub_mem (le : S ≤ T) : center T - point S ∈ tangent S := by
  rw [← sub_add_sub_cancel (center T) (point T) (point S)]
  exact (tangent S).add_mem (tangent_anti le (center_mem T)) (point_sub_mem le)

def Balance (S : P.Face) : Prop := ∑ i : Link S, mass i.val • b i = 0

def Divergence (S : P.Face) : Prop :=
  ∀ u ∈ tangent S, (∑ i : Link S, (mass i.val * ⟪b i,u⟫) • center i.val) = mass S • u

theorem Balance.scalar (h : Balance S) (x : Space d) :
    ∑ i : Link S, mass i.val * ⟪b i,x⟫ = 0 := by
  simpa only [sum_inner, real_inner_smul_left,inner_zero_left] using
    congrArg (fun y => ⟪y,x⟫) (show (∑ i : Link S, mass i.val • b i) = 0 from h)

/-- The reference point in the pyramid formulas can be changed within the
affine hull once the lower face identities have been established. -/
theorem mass_at (bal : Balance S) (x : Space d) :
    ∑ i : Link S, mass i.val * ⟪b i,point i.val - x⟫ = (dim S : ℝ) * mass S := by
  have eq (i : Link S) : ⟪b i,point i.val - x⟫ = height i - ⟪b i,x - point S⟫ := by
    rw [height,inner_sub_right,inner_sub_right,inner_sub_right]; ring
  simp only [eq,mul_sub,Finset.sum_sub_distrib,mass_rec,bal.scalar,sub_zero]

theorem center_at (div : Divergence S) {x : Space d} (hx : x - point S ∈ tangent S) :
    (((dim S : ℝ)+1) * mass S) • center S =
      mass S • x + ∑ i : Link S, (mass i.val * ⟪b i,point i.val - x⟫) • center i.val := by
  have eq (i : Link S) : ⟪b i,point i.val - x⟫ = height i - ⟪b i,x - point S⟫ := by
    rw [height,inner_sub_right,inner_sub_right,inner_sub_right]; ring
  simp only [eq,mul_sub,sub_smul,Finset.sum_sub_distrib,div _ hx,smul_sub,center_rec]
  abel

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.PolarDivergence

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S : P.Face}

theorem dim_link (i : Link S) : (dim i.val : ℝ) + 1 = dim S := by
  exact_mod_cast i.property.dim_eq

theorem dim_link_sub (i : Link S) : (dim i.val : ℝ) = (dim S : ℝ) - 1 :=
  eq_sub_iff_add_eq.mpr (dim_link i)

variable [Fintype V]

theorem one_dim_pair (hd : dim S = 1) (i j : Link S) (ne : j ≠ i) :
    Finset.univ = {i,j} := by
  ext k
  simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
  exact or_iff_not_imp_left.mpr fun e => distinct_normals
    ((one_dim_normals hd i k e).trans (one_dim_normals hd i j ne).symm)

theorem balance_one (hd : dim S = 1) : Balance S := by
  obtain ⟨i⟩ := link_nonempty (show 0 < dim S by omega)
  obtain ⟨j,ne⟩ := opposite_exists i
  have zero (k : Link S) : dim k.val = 0 := by have := k.property.dim_eq; omega
  unfold Balance
  rw [one_dim_pair hd i j ne,Finset.sum_pair ne.symm,mass_zero (zero i),mass_zero (zero j),
    one_dim_normals hd i j ne,one_smul,one_smul,add_neg_cancel]

theorem balance_step (hd : dim S ≠ 1) (ih : ∀ i : Link S, Balance i.val) : Balance S := by
  unfold Balance
  apply ext_inner_right ℝ
  intro u
  rw [sum_inner,inner_zero_left]
  simp only [real_inner_smul_left]
  apply mul_left_cancel₀ (sub_ne_zero.mpr (show (dim S : ℝ) ≠ 1 by exact_mod_cast hd))
  rw [mul_zero,Finset.mul_sum]
  calc
    _ = ∑ i : Link S, ∑ U : Link i.val,
        mass U.val * ⟪b i,u⟫ * ⟪b U,point U.val - point S⟫ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← dim_link_sub i,← mul_assoc,← mass_at (ih i) (point S),Finset.sum_mul]
      exact Finset.sum_congr rfl fun U _ => by ring
    _ = _ := by
      rw [wedge_scalar S (fun _ => u) (fun T => point T - point S) mass]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← mul_zero (height i),← (ih i).scalar u,Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      rw [height_at i U.property.1]
      ring

theorem center_projected (i : Link S) (div : Divergence i.val) :
    ((dim S : ℝ) * mass i.val) • center i.val =
      mass i.val • (point S + height i • b i) +
        ∑ U : Link i.val, (mass U.val * ⟪b U,point U.val - point S⟫) • center U.val := by
  have hx : point S + height i • b i - point i.val ∈ tangent i.val := by
    rw [show point S + height i • b i - point i.val =
      -(point i.val - point S - height i • b i) by abel]
    exact (tangent i.val).neg_mem (remove_normal i (point_sub_mem i.property.1))
  have h := center_at div hx
  rw [dim_link] at h
  have eq (U : Link i.val) :
      ⟪b U,point U.val - (point S + height i • b i)⟫ = ⟪b U,point U.val - point S⟫ := by
    rw [← sub_sub,inner_sub_right,real_inner_smul_right,real_inner_comm (b i),
      upper_orth,mul_zero,sub_zero]
  simpa only [eq] using h

theorem divergence_step (hd : dim S ≠ 0) (bal : Balance S)
    (ih : ∀ i : Link S, Divergence i.val) : Divergence S := by
  intro u hu
  have swap := wedge_sum S (fun _ => u) (fun T => point T - point S)
    (fun T => mass T • center T)
  have lower (i : Link S) :
      (∑ U : Link i.val, (⟪b i,point U.val - point S⟫ * ⟪b U,u⟫) •
        (mass U.val • center U.val)) =
        (mass i.val * height i) • (u - ⟪b i,u⟫ • b i) := by
    have e := ih i _ (remove_normal i hu)
    have orth (U : Link i.val) : ⟪b U,b i⟫ = 0 := by rw [real_inner_comm,upper_orth]
    simp only [inner_sub_right,real_inner_smul_right,orth,mul_zero,sub_zero] at e
    rw [mul_comm (mass i.val),← smul_smul,← e,Finset.smul_sum]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [height_at i U.property.1,smul_smul,smul_smul]
    congr 1
    ring
  have upper (i : Link S) :
      (dim S : ℝ) • ((mass i.val * ⟪b i,u⟫) • center i.val) =
        (mass i.val * ⟪b i,u⟫) • point S +
        (mass i.val * height i) • (⟪b i,u⟫ • b i) +
        ∑ U : Link i.val, (⟪b i,u⟫ * ⟪b U,point U.val - point S⟫) •
          (mass U.val • center U.val) := by
    rw [smul_smul,← mul_assoc,mul_comm _ ⟪b i,u⟫,← smul_smul,center_projected i (ih i),
      smul_add,Finset.smul_sum]
    congr 1
    · module
    · refine Finset.sum_congr rfl fun U _ => ?_
      rw [smul_smul,smul_smul]
      congr 1
      ring
  apply smul_right_injective (Space d) (show (dim S : ℝ) ≠ 0 by exact_mod_cast hd)
  dsimp only
  rw [Finset.smul_sum]
  simp only [upper,Finset.sum_add_distrib,swap,lower]
  rw [← Finset.sum_smul,bal.scalar,zero_smul,zero_add]
  simp only [smul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_smul,mass_rec,← smul_smul (dim S : ℝ) (mass S),add_sub_cancel]

theorem face_identities (S : P.Face) : Balance S ∧ Divergence S := by
  induction S using (measure (dim (P := P))).wf.induction with
  | h S ih =>
    have bal : Balance S := by
      by_cases h : dim S = 1
      · exact balance_one h
      exact balance_step h fun i => (ih i.val (dim_lt i.property.lt)).1
    refine ⟨bal,?_⟩
    by_cases h : dim S = 0
    · have : IsEmpty (Link S) := ⟨no_link h⟩
      intro u hu
      have z := link_total hu (fun i => (no_link h i).elim)
      simp [z]
    exact divergence_step h bal fun i => (ih i.val (dim_lt i.property.lt)).2

theorem balance (S : P.Face) : Balance S := (face_identities S).1
theorem divergence (S : P.Face) : Divergence S := (face_identities S).2


theorem reaches_top (S : P.Face) : ∃ T : P.Face, S ≤ T ∧ dim T = 0 := by
  induction S using (measure (dim (P := P))).wf.induction with
  | h S ih =>
    by_cases h : dim S = 0
    · exact ⟨S,le_rfl,h⟩
    obtain ⟨i⟩ := link_nonempty (Nat.pos_of_ne_zero h)
    obtain ⟨T,le,e⟩ := ih i.val (dim_lt i.property.lt)
    exact ⟨T,i.property.1.trans le,e⟩

/-- An affine equation valid at all polar vertices of a face holds at its
centroid. The proof uses the first moment identity within the face. -/
theorem center_eval (S : P.Face) (x : Space d) (c : ℝ)
    (h : ∀ T : P.Face, S ≤ T → dim T = 0 → ⟪point T,x⟫ = c) :
    ⟪center S,x⟫ = c := by
  induction S using (measure (dim (P := P))).wf.induction with
  | h S ih =>
    by_cases hd : dim S = 0
    · rw [center_zero hd,h S le_rfl hd]
    have eq (i : Link S) : ⟪center i.val,x⟫ = c :=
      ih i.val (dim_lt i.property.lt) fun T le => h T (i.property.1.trans le)
    have vanish (u : Space d) (hu : u ∈ tangent S) : ⟪u,x⟫ = 0 := by
      have e := congrArg (fun y => ⟪y,x⟫) (divergence S u hu)
      simp only [sum_inner, real_inner_smul_left,eq,← Finset.sum_mul,
        (balance S).scalar,zero_mul] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (mass_pos S).ne'
    obtain ⟨i⟩ := link_nonempty (Nat.pos_of_ne_zero hd)
    have z := vanish _ ((tangent S).sub_mem (center_mem S) (center_sub_mem i.property.1))
    rwa [sub_sub_sub_cancel_right,inner_sub_left,eq,sub_eq_zero] at z

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.Chart

namespace ProjectiveRigidity
open scoped RealInnerProductSpace
variable {d : ℕ}

/-- Choice of the pole normal for the algebraic witness. -/
structure Axis (d : ℕ) where
  e : Space d
  unit : ⟪e,e⟫ = 1

namespace Axis

theorem avoiding {V : Type*} [Finite V] [Nonempty V] (p : V → Space d)
    (nz : ∀ i, p i ≠ 0) : ∃ h : Axis d, ∀ i, ⟪h.e,p i⟫ ≠ 0 := by
  obtain ⟨L,hL⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) p nz
  let v := (InnerProductSpace.toDual ℝ (Space d)).symm L.toContinuousLinearMap
  have ne (i : V) : ⟪v,p i⟫ ≠ 0 := by
    unfold v
    rw [InnerProductSpace.toDual_symm_apply]
    exact hL i
  have hv : v ≠ 0 := by
    intro hz
    exact ne (Classical.choice ‹Nonempty V›) (by rw [hz,inner_zero_left])
  have hn := norm_ne_zero_iff.mpr hv
  refine ⟨⟨‖v‖⁻¹ • v, ?_⟩, ?_⟩
  · rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hn, one_pow]
  · intro i
    exact (real_inner_smul_left _ _ _).trans_ne (mul_ne_zero (inv_ne_zero hn) (ne i))

variable (h : Axis d)

def proj : Module.End ℝ (Space d) :=
  LinearMap.id - (innerₗ _ h.e).smulRight h.e

theorem proj_apply (x : Space d) : h.proj x = x - ⟪h.e,x⟫ • h.e := rfl

@[simp] theorem orth (x : Space d) : ⟪h.e,h.proj x⟫ = 0 := by
  rw [proj_apply, inner_sub_right, real_inner_smul_right, unit, mul_one, sub_self]

@[simp] theorem orth' (x : Space d) : ⟪h.proj x,h.e⟫ = 0 := by
  rw [real_inner_comm, orth]

@[simp] theorem proj_e : h.proj h.e = 0 := by rw [proj_apply, unit, one_smul, sub_self]

@[simp] theorem proj_proj (x : Space d) : h.proj (h.proj x) = h.proj x := by
  rw [proj_apply, orth, zero_smul, sub_zero]

theorem symmetric (x y : Space d) : ⟪h.proj x,y⟫ = ⟪x,h.proj y⟫ := by
  rw [proj_apply, proj_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm x h.e, mul_comm]

@[simp] theorem paired (x y : Space d) : ⟪h.proj x,h.proj y⟫ = ⟪x,h.proj y⟫ := by
  rw [symmetric, proj_proj]

theorem decompose (x : Space d) : h.proj x + ⟪h.e,x⟫ • h.e = x := sub_add_cancel _ _

theorem resolve {x y : Space d} (hp : h.proj x = h.proj y) (ha : ⟪h.e,x⟫ = ⟪h.e,y⟫) :
    x = y := by
  calc
    x = h.proj x + ⟪h.e,x⟫ • h.e := (h.decompose x).symm
    _ = y := by rw [hp, ha, decompose]

end Axis
end ProjectiveRigidity
end

section
-- Port of Rigidity.EuclideanMotions

namespace ProjectiveRigidity
open scoped RealInnerProductSpace
open Module Matrix
variable {d : ℕ}

abbrev RotationData (d : ℕ) := (Σ i : Fin d, Fin i.val) → ℝ
abbrev RigidData (d : ℕ) := Space d × RotationData d

theorem rigidData_dimension (d : ℕ) : finrank ℝ (RigidData d) = (d+1).choose 2 := by
  simp only [RigidData, RotationData, Space, finrank_prod, finrank_euclideanSpace,
    finrank_pi, Fintype.card_fin, Fintype.card_sigma]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id,
    Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_two_right]

def rotationMatrix : RotationData d →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun c := Matrix.of fun i j =>
    if h : j.val < i.val then c ⟨i,⟨j.val,h⟩⟩
    else if h : i.val < j.val then -c ⟨j,⟨i.val,h⟩⟩ else 0
  map_add' := by
    intro a b
    ext i j
    simp only [of_apply, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> ring
  map_smul' := by
    intro r a
    ext i j
    simp only [of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

def rotation : RotationData d →ₗ[ℝ] Module.End ℝ (Space d) :=
  Matrix.toEuclideanLin.toLinearMap.comp rotationMatrix

theorem rotation_injective : Function.Injective (rotation (d := d)) := by
  intro a b h
  have eq : rotationMatrix a = rotationMatrix b := Matrix.toEuclideanLin.injective h
  funext ⟨i,j⟩
  have hj := congrArg (fun M => M i (⟨j.val, j.isLt.trans i.isLt⟩ : Fin d)) eq
  simp only [rotationMatrix, LinearMap.coe_mk, AddHom.coe_mk, of_apply, dif_pos j.isLt] at hj
  exact hj

theorem rotation_skew (c : RotationData d) (x y : Space d) :
    ⟪rotation c x,y⟫ = -⟪x,rotation c y⟫ := by
  have eq : (rotationMatrix c)ᴴ = -rotationMatrix c := by
    ext i j
    simp [rotationMatrix]
    split_ifs <;> first | rfl | simp | omega
  have ad : (rotation c).adjoint = -rotation c := by
    change (rotationMatrix c).toEuclideanLin.adjoint = -(rotationMatrix c).toEuclideanLin
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, eq, map_neg]
  rw [← LinearMap.adjoint_inner_right, ad, LinearMap.neg_apply, inner_neg_right]

theorem rotation_of_skew (A : Module.End ℝ (Space d))
    (skew : ∀ x y, ⟪A x,y⟫ = -⟪x,A y⟫) :
    ∃ c : RotationData d, rotation c = A := by
  let M := Matrix.toEuclideanLin.symm A
  have eq : M.toEuclideanLin = A := Matrix.toEuclideanLin.apply_symm_apply _
  have ad : -A = A.adjoint := by
    apply (LinearMap.eq_adjoint_iff _ _).mpr
    intro x y
    simp [skew]
  have skewM : Mᴴ = -M := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, map_neg, eq, ad]
  have anti (i j : Fin d) : M j i = -M i j := by
    simpa using congrArg (fun N => N i j) skewM
  let c : RotationData d := fun ij => M ij.1 ⟨ij.2.val, ij.2.isLt.trans ij.1.isLt⟩
  have rep : rotationMatrix c = M := by
    ext i j
    simp only [rotationMatrix, LinearMap.coe_mk, AddHom.coe_mk, of_apply, c]
    split_ifs with h k
    · rfl
    · exact (anti j i).symm
    · have hji : j = i := Fin.ext (by omega)
      subst j
      linarith [anti i i]
  exact ⟨c, by change (rotationMatrix c).toEuclideanLin = A; rw [rep, eq]⟩

namespace Framework
variable {V F : Type*} (P : Framework d V F)

def rigidMotion : RigidData d →ₗ[ℝ] P.motions where
  toFun z := ⟨_, P.trivialMotion z.1 (rotation z.2) (rotation_skew z.2)⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> simp [add_add_add_comm]
  map_smul' := by
    intro r a
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> simp [smul_add]

theorem rigidMotion_injective (h : P.ConvexRealization) :
    Function.Injective P.rigidMotion := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have fixed (i : V) : z.1 + rotation z.2 (P.p i) = 0 :=
    congrArg (fun v : P.motions => v.val.1 i) hz
  have le : vectorSpan ℝ (Set.range P.p) ≤ (rotation z.2).ker := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    change rotation z.2 (P.p i - P.p j) = 0
    rw [map_sub, sub_eq_zero]
    exact add_left_cancel ((fixed i).trans (fixed j).symm)
  rw [← direction_affineSpan, h.2.1, AffineSubspace.direction_top] at le
  have rz : rotation z.2 = 0 := LinearMap.ker_eq_top.mp (top_unique le)
  have ex : Nonempty V := by
    by_contra! empty
    have e : Set.range P.p = ∅ := by simpa using empty
    exact bot_ne_top (((affineSpan_eq_bot ℝ).mpr e).symm.trans h.2.1)
  exact Prod.ext (by simpa [rz] using fixed (Classical.choice ex))
    (rotation_injective (rz.trans (map_zero rotation).symm))

variable [Fintype V] [Fintype F]

theorem nullity_lower (h : P.ConvexRealization) : (d+1).choose 2 ≤ P.nullity := by
  rw [← rigidData_dimension]
  exact LinearMap.finrank_le_finrank_of_injective (P.rigidMotion_injective h)

theorem nullity_iff_rigid (h : P.ConvexRealization) :
    P.nullity = (d+1).choose 2 ↔ Function.Surjective P.rigidMotion := by
  rw [← rigidData_dimension, ← LinearMap.range_eq_top]
  have eq := LinearMap.finrank_range_of_inj (P.rigidMotion_injective h)
  exact ⟨fun he => Submodule.eq_top_of_finrank_eq (eq.trans he.symm),
    fun ht => by rw [ht, finrank_top] at eq; exact eq⟩

end Framework
end ProjectiveRigidity
end

section
-- Port of Rigidity.Stress

namespace ProjectiveRigidity
open scoped RealInnerProductSpace
open Finset

/-- Lemma 3.4. For a symmetric stress supported on bars and in equilibrium,
the vertex radial velocities do zero work against its row sums. -/
theorem stressWork {V E : Type*} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p u : V → E) (S : V → V → ℝ) (symm : ∀ i j, S i j = S j i)
    (equilibrium : ∀ i, ∑ j, S i j • p j = 0)
    (bars : ∀ i j, S i j ≠ 0 → ⟪p i-p j, u i-u j⟫ = 0) :
    ∑ i, (∑ j, S i j) * ⟪p i,u i⟫ = 0 := by
  have mixed : ∑ i, ∑ j, S i j * ⟪p j,u i⟫ = 0 := by
    apply sum_eq_zero
    intro i _
    simpa [sum_inner, real_inner_smul_left] using
      congrArg (fun x => ⟪x,u i⟫) (equilibrium i)
  have flip (f : V → V → ℝ) :
      ∑ i, ∑ j, S i j*f i j = ∑ i, ∑ j, S i j*f j i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [symm]
  have total : ∑ i, ∑ j, S i j * ⟪p i-p j,u i-u j⟫ = 0 := by
    apply sum_eq_zero
    intro i _
    apply sum_eq_zero
    intro j _
    by_cases h : S i j = 0
    · simp [h]
    · simp [bars i j h]
  simp only [inner_sub_left, inner_sub_right, mul_sub, sum_sub_distrib] at total
  have h₁ := flip (fun i _ => ⟪p i,u i⟫)
  have h₂ := flip (fun i j => ⟪p i,u j⟫)
  simp only [sum_mul]
  linarith

end ProjectiveRigidity
end

section
-- Port of Rigidity.PolarCriterion

namespace ProjectiveRigidity
open scoped RealInnerProductSpace
variable {d : ℕ} {V F : Type*}

def BarField (p u : V → Space d) (edge : V → V → Prop) : Prop :=
  ∀ i j, edge i j → ⟪p i - p j,u i - u j⟫ = 0

def ConeField (p u : V → Space d) (edge : V → V → Prop) : Prop :=
  BarField p u edge ∧ ∀ i, ⟪p i,u i⟫ = 0

/-- Linear data on each support-one facet. The representing vectors can
be chosen independently on the different facets. -/
def FacetLinear (p : V → Space d) (inc : F → V → Prop) (x : F → V → ℝ) : Prop :=
  ∀ f, ∃ y : Space d, ∀ i, inc f i → x f i = ⟪p i,y⟫

variable [Fintype V]

def stressAction (M : V → V → ℝ) (u : V → Space d) (i : V) :=
  ∑ j, M i j • u j

def energy (M : V → V → ℝ) (z : V → ℝ) := ∑ i, (∑ j, M i j * z j) * z i

def balanced (M : V → V → ℝ) (z : V → ℝ) : Prop :=
  ∑ i, (∑ j, M i j) * z i = 0

/-- The polar form and the two work identities needed by the singular
perturbation. The second identity tests the coned field against variations
of the facet equations, allowing a common height correction at each vertex. -/
structure PolarCertificate (p : V → Space d) (a : F → Space d)
    (edge : V → V → Prop) (inc : F → V → Prop) where
  M : V → V → ℝ
  symm : ∀ i j, M i j = M j i
  support : ∀ i j, M i j ≠ 0 → i = j ∨ edge i j
  equilibrium : ∀ i, stressAction M p i = 0
  nonpositive : ∀ z, balanced M z → energy M z ≤ 0
  radical : ∀ z, balanced M z → energy M z = 0 → ∃ t : Space d, ∀ i, z i = ⟪p i,t⟫
  star_span : ∀ i (x : Space d), (∀ j, i = j ∨ edge i j → ⟪x,p j⟫ = 0) → x = 0
  plane : ∀ f i, inc f i → ⟪p i,a f⟫ = 1
  radial : ∀ u, BarField p u edge →
    FacetLinear p inc (fun _ i => ⟪p i,u i⟫) → energy M (fun i => ⟪p i,u i⟫) = 0
  angular : ∀ u, ConeField p u edge → ∀ (q : V → Space d) (b : V → ℝ),
    FacetLinear p inc (fun f i => ⟪a f,q i⟫ - b i) →
    ∑ i, ⟪stressAction M u i,q i⟫ = 0

namespace PolarCertificate
variable {p : V → Space d} {a : F → Space d} {edge : V → V → Prop} {inc : F → V → Prop}
    (C : PolarCertificate p a edge inc)
include C

theorem removeTranslation (u : V → Space d) (hu : BarField p u edge)
    (linear : FacetLinear p inc (fun _ i => ⟪p i,u i⟫)) :
    ∃ t, ConeField p (fun i => u i - t) edge := by
  have work : balanced C.M (fun i => ⟪p i,u i⟫) := by
    apply stressWork p u C.M C.symm C.equilibrium
    intro i j h
    rcases C.support i j h with rfl | e
    · simp
    · exact hu i j e
  obtain ⟨t,ht⟩ := C.radical _ work (C.radial u hu linear)
  exact ⟨t, (fun i j e => by simpa using hu i j e), fun i => by
    rw [inner_sub_right, ht i, sub_self]⟩

theorem cone_balance (u : V → Space d) (hu : ConeField p u edge) (x : Space d) :
    balanced C.M (fun i => ⟪u i,x⟫) := by
  have work := C.angular u hu (fun _ => x) 0 (fun f =>
    ⟨⟪a f,x⟫ • a f, fun i e => by rw [real_inner_smul_right, C.plane f i e]; simp⟩)
  simp only [stressAction, sum_inner, real_inner_smul_left] at work
  rw [Finset.sum_comm] at work
  unfold balanced
  simp only [Finset.sum_mul]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [C.symm i j]).trans work

theorem cone_tangent (u : V → Space d) (hu : ConeField p u edge) (i : V) :
    ⟪p i,stressAction C.M u i⟫ = 0 := by
  have zero := congrArg (fun x => ⟪x,u i⟫) (C.equilibrium i)
  simp only [stressAction, sum_inner, real_inner_smul_left, inner_zero_left] at zero
  unfold stressAction
  rw [inner_sum]
  apply Eq.trans _ (show -(∑ j, C.M i j * ⟪p j,u i⟫) = 0 by rw [zero,neg_zero])
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_right]
  by_cases h : C.M i j = 0
  · simp [h]
  rcases C.support i j h with rfl | e
  · simp [hu.2]
  have hb := hu.1 i j e
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hu.2, hu.2] at hb
  rw [show ⟪p i,u j⟫ = -⟪p j,u i⟫ by linarith, mul_neg]

theorem column_linear (u : V → Space d) (hu : ConeField p u edge)
    (h : Axis d) (zero : ∑ i, ⟪stressAction C.M u i,h.proj (u i)⟫ = 0)
    (x : Space d) (hx : ⟪h.e,x⟫ = 0) :
    ∃ t : Space d, ∀ i, ⟪u i,x⟫ = ⟪p i,t⟫ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let z (k : Fin d) (i : V) := ⟪u i,h.proj (b k)⟫
  have neg (k : Fin d) : energy C.M (z k) ≤ 0 :=
    C.nonpositive _ (C.cone_balance u hu _)
  have total : ∑ k, energy C.M (z k) = 0 := by
    unfold energy
    rw [Finset.sum_comm]
    apply Eq.trans _ zero
    apply Finset.sum_congr rfl
    intro i _
    rw [← h.paired, ← b.sum_inner_mul_inner]
    apply Finset.sum_congr rfl
    intro k _
    rw [real_inner_comm (h.proj (u i)) (b k), h.symmetric, h.symmetric]
    simp only [stressAction, sum_inner, real_inner_smul_left, z]
  have eq (k : Fin d) : energy C.M (z k) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => neg j)).mp total k (Finset.mem_univ _)
  choose t ht using fun k => C.radical _ (C.cone_balance u hu (h.proj (b k))) (eq k)
  refine ⟨∑ k, ⟪b k,x⟫ • t k, fun i => ?_⟩
  have proj : h.proj x = x := by rw [h.proj_apply, hx, zero_smul, sub_zero]
  calc
    _ = ⟪h.proj (u i),x⟫ := by rw [h.symmetric,proj]
    _ = _ := by
      rw [← b.sum_inner_mul_inner, inner_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [real_inner_smul_right, h.symmetric, ht k i, mul_comm]

theorem cone_stress_zero (u : V → Space d) (hu : ConeField p u edge)
    (h : Axis d) (avoid : ∀ i, ⟪h.e,p i⟫ ≠ 0)
    (zero : ∑ i, ⟪stressAction C.M u i,h.proj (u i)⟫ = 0) :
    ∀ i, stressAction C.M u i = 0 := by
  intro i
  let w := stressAction C.M u i
  obtain ⟨t,ht⟩ := C.column_linear u hu h zero (h.proj w) (h.orth w)
  have perp : ⟪w,h.proj w⟫ = 0 := by
    change ⟪∑ j, C.M i j • u j,h.proj w⟫ = 0
    simp only [sum_inner, real_inner_smul_left, ht]
    simpa only [stressAction, sum_inner, real_inner_smul_left, inner_zero_left] using
      congrArg (fun x => ⟪x,t⟫) (C.equilibrium i)
  have pw : h.proj w = 0 := inner_self_eq_zero.mp ((h.paired _ _).trans perp)
  have he := h.decompose w
  rw [pw, zero_add] at he
  have tan : ⟪p i,w⟫ = 0 := C.cone_tangent u hu i
  rw [← he, real_inner_smul_right, real_inner_comm h.e (p i)] at tan
  exact he.symm.trans (by rw [(mul_eq_zero.mp tan).resolve_right (avoid i), zero_smul])

variable [Nonempty V]

/-- Annihilation of the coned field by the stress linearizes every column.
The equations at a vertex and its neighbors make the resulting map skew. -/
theorem cone_rotation (u : V → Space d) (hu : ConeField p u edge)
    (zero : ∀ i, stressAction C.M u i = 0) :
    ∃ c : RotationData d, ∀ i, u i = rotation c (p i) := by
  have rep (x : Space d) : ∃ t, ∀ i, ⟪u i,x⟫ = ⟪p i,t⟫ := by
    apply C.radical _ (C.cone_balance u hu x)
    apply Finset.sum_eq_zero
    intro i _
    have eq := congrArg (fun w => ⟪w,x⟫) (zero i)
    simp only [stressAction, sum_inner, real_inner_smul_left, inner_zero_left] at eq
    exact mul_eq_zero_of_left eq _
  choose t ht using rep
  have extp {x y : Space d} (he : ∀ i, ⟪p i,x⟫ = ⟪p i,y⟫) : x = y := by
    apply sub_eq_zero.mp
    apply C.star_span (Classical.choice ‹Nonempty V›)
    intro j _
    rw [real_inner_comm, inner_sub_right, he, sub_self]
  let B : Module.End ℝ (Space d) :=
    { toFun := fun x => -t x
      map_add' := by
        intro x y
        apply extp
        intro i
        simp only [inner_neg_right, inner_add_right, ← ht, neg_add]
      map_smul' := by
        intro r x
        apply extp
        intro i
        simp only [inner_neg_right, real_inner_smul_right, ← ht, mul_neg, RingHom.id_apply] }
  have eq (i : V) : u i = B (p i) := by
    change u i = -t (p i)
    apply eq_neg_iff_add_eq_zero.mpr
    apply C.star_span i
    intro j hj
    rw [inner_add_left, real_inner_comm (p j) (t (p i)), ← ht]
    rcases hj with rfl | e
    · rw [real_inner_comm, hu.2, zero_add]
    · have h := hu.1 i j e
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hu.2, hu.2] at h
      rw [real_inner_comm (p j), real_inner_comm (p i)]
      linarith
  have skew (x y : Space d) : ⟪B x,y⟫ = -⟪x,B y⟫ := by
    have ad : B.adjoint y = -B y := by
      apply extp
      intro i
      rw [LinearMap.adjoint_inner_right, ← eq, ht]
      change _ = ⟪p i,- -t y⟫
      rw [neg_neg]
    rw [← LinearMap.adjoint_inner_right, ad, inner_neg_right]
  obtain ⟨c,hc⟩ := rotation_of_skew B skew
  exact ⟨c, by rw [hc]; exact eq⟩

end PolarCertificate
end ProjectiveRigidity
end

section
-- Port of Rigidity.PolarForm

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S : P.Face}

/-- The vertex of the normalized section corresponding to a polar facet. -/
def site (i : Link S) := (height i)⁻¹ • b i

theorem height_site (i : Link S) : height i • site i = b i :=
  smul_inv_smul₀ (height_pos i).ne' _

theorem site_pair (i : Link S) (x : Space d) :
    ⟪site i,x⟫ = ⟪b i,x⟫ / height i := by
  rw [site,real_inner_smul_left,div_eq_inv_mul]

theorem site_on (i : Link S) {T : P.Face} (le : i.val ≤ T) :
    ⟪site i,point T - point S⟫ = 1 := by
  rw [site_pair,height_at i le, div_self (height_pos i).ne']

theorem height_pair (i : Link S) (x : Space d) : height i * ⟪site i,x⟫ = ⟪b i,x⟫ := by
  rw [← real_inner_smul_left,height_site]

def scale (x : Link S → ℝ) (i : Link S) := height i * x i

variable [Fintype V]

def Adj (i j : Link S) : Prop := ∃ U : Link i.val, other i U = j

/-- Linear restriction of support numbers to the tangent hyperplane at i. -/
def cut (i : Link S) (x : Link S → ℝ) (U : Link i.val) : ℝ :=
  (x (other i U) - cosine i U * x i) / sine i U

theorem cut_eval (i : Link S) (y : Space d) (U : Link i.val) :
    cut i (fun j => ⟪b j,y⟫) U = ⟪b U,y⟫ := (pair_upper i U y).symm

theorem cut_height (i : Link S) (U : Link i.val) {T : P.Face} (le : U.val ≤ T) :
    cut i height U = ⟪b U,point T - point S⟫ := (upper_height i U le).symm

theorem cut_smul (i : Link S) (c : ℝ) (x : Link S → ℝ) :
    cut i (fun j => c * x j) = fun U => c * cut i x U := by
  funext U
  unfold cut
  ring

theorem cut_sub (i : Link S) (x y : Link S → ℝ) :
    cut i (fun j => x j - y j) = fun U => cut i x U - cut i y U := by
  funext U
  unfold cut
  ring

/-- A form on the support numbers, with arbitrary codimension-two weights. -/
def form (w : P.Face → ℝ) (x : Link S → ℝ) (i : Link S) :=
  ∑ U : Link i.val, w U.val * cut i x U

def H (x : Link S → ℝ) : Link S → ℝ := form mass x

set_option maxHeartbeats 1000000 in
theorem form_symm (w : P.Face → ℝ) (x y : Link S → ℝ) :
    (∑ i, form w x i * y i) = ∑ i, form w y i * x i := by
  have swap := sum_reverse S (fun i U => w U.val * x i * y (other i U) / sine i U)
  simp only [back_val,other_back,sine_back] at swap
  have expand (u v : Link S → ℝ) (i : Link S) :
      form w u i * v i =
        (∑ U : Link i.val, w U.val * u (other i U) * v i / sine i U) -
        ∑ U : Link i.val, w U.val * cosine i U * u i * v i / sine i U := by
    rw [form,Finset.sum_mul,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun U _ => ?_
    unfold cut
    ring
  simp only [expand,Finset.sum_sub_distrib,swap]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun U _ => by ring

theorem H_symm (x y : Link S → ℝ) :
    (∑ i, H x i * y i) = ∑ i, H y i * x i := form_symm mass x y

theorem H_eval (y : Space d) (i : Link S) : H (fun j => ⟪b j,y⟫) i = 0 := by
  simp only [H,form,cut_eval,(balance i.val).scalar]

theorem H_height (i : Link S) : H height i = ((dim S : ℝ) - 1) * mass i.val := by
  rw [← dim_link_sub i,← mass_at (balance i.val) (point S)]
  exact Finset.sum_congr rfl fun U _ => by rw [cut_height i U le_rfl]

theorem H_height_pos (hd : 2 ≤ dim S) (i : Link S) : 0 < H height i := by
  rw [H_height]
  exact mul_pos (sub_pos.mpr (by exact_mod_cast (show 1 < dim S from hd))) (mass_pos _)

theorem H_sub (x y : Link S → ℝ) (i : Link S) :
    H (fun j => x j - y j) i = H x i - H y i := by
  simp only [H,form,cut_sub,mul_sub,Finset.sum_sub_distrib]

theorem H_smul (c : ℝ) (x : Link S → ℝ) (i : Link S) :
    H (fun j => c * x j) i = c * H x i := by
  simp only [H,form,cut_smul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun U _ => by ring

theorem H_shift (x : Link S → ℝ) (y : Space d) (i : Link S) :
    H (fun j => x j - ⟪b j,y⟫) i = H x i := by rw [H_sub,H_eval,sub_zero]

theorem H_cut_height (i : Link S) (U : Link i.val) :
    H (cut i height) U = H height U := by
  have eq : cut i height = fun U => height U - ⟪b U,point S - point i.val⟫ := by
    funext W
    rw [cut_height i W le_rfl,height,← inner_sub_right,sub_sub_sub_cancel_right]
  rw [eq,H_shift]

theorem H_cut_pair (i : Link S) (x : Link S → ℝ) :
    (∑ U, H (cut i x) U * cut i height U) = ((dim S : ℝ) - 2) * H x i := by
  rw [H_symm]
  simp only [H_cut_height,H_height,dim_link_sub i,show (dim S : ℝ) - 1 - 1 =
    (dim S : ℝ) - 2 by ring,mul_assoc,← Finset.mul_sum]
  rfl

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.PolarMatrix

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

/-- The symmetric stress in vertex coordinates is obtained by conjugating
the form on unit conormals by the diagonal of support heights. -/
def M (w : P.Face → ℝ) (i j : Link S) : ℝ :=
  form w (scale (Pi.single j 1)) i * height i

theorem form_single (w : P.Face → ℝ) (i : Link S) (x : Link S → ℝ) :
    (∑ j, form w x j * scale (Pi.single i 1) j) = form w x i * height i := by
  rw [Finset.sum_eq_single i]
  · simp [scale]
  · intro j _ ne
    simp [scale,Pi.single_eq_of_ne ne]
  · simp

theorem M_symm (w : P.Face → ℝ) (i j : Link S) : M w i j = M w j i := by
  rw [M,M,← form_single,form_symm,form_single]

theorem M_apply (w : P.Face → ℝ) (x : Link S → ℝ) (i : Link S) :
    (∑ j, M w i j * x j) = form w (scale x) i * height i := by
  rw [← form_single,form_symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [M_symm,M,mul_assoc]
  rfl

theorem M_rows (w : P.Face → ℝ) (i : Link S) :
    (∑ j, M w i j) = form w height i * height i := by
  have e : scale (fun _ : Link S => 1) = height := by funext j; exact mul_one _
  simpa only [e,mul_one] using M_apply w (fun _ => 1) i

theorem M_support (w : P.Face → ℝ) (i j : Link S) (h : M w i j ≠ 0) : i = j ∨ Adj i j := by
  by_contra! hne
  apply h
  have ne (U : Link i.val) : other i U ≠ j := fun e => hne.2 ⟨U,e⟩
  simp only [M,form,cut,scale,Pi.single_eq_of_ne hne.1,Pi.single_eq_of_ne (ne _),
    mul_zero,sub_zero,zero_div,Finset.sum_const_zero,zero_mul]

theorem M_pair (w : P.Face → ℝ) (u : Link S → Space d) (i : Link S) (x : Space d) :
    ⟪stressAction (M w) u i,x⟫ = form w (fun j => ⟪height j • u j,x⟫) i * height i := by
  simp only [stressAction,sum_inner,real_inner_smul_left,M_apply]
  rfl

theorem M_equilibrium (w : P.Face → ℝ)
    (kill : ∀ (i : Link S) (x : Space d), form w (fun j => ⟪b j,x⟫) i = 0)
    (i : Link S) : stressAction (M w) site i = 0 := by
  apply ext_inner_right ℝ
  intro x
  simp only [M_pair,height_site,kill,zero_mul,inner_zero_left]

theorem M_mass_equilibrium (i : Link S) : stressAction (M mass) site i = 0 :=
  M_equilibrium mass (fun j x => H_eval x j) i

theorem M_energy (x : Link S → ℝ) :
    energy (M mass) x = ∑ i, H (scale x) i * scale x i := by
  unfold energy
  simp only [M_apply,mul_assoc]
  rfl

theorem M_balance (x : Link S → ℝ) :
    balanced (M mass) x ↔ ∑ i, H height i * scale x i = 0 := by
  unfold balanced
  simp only [M_rows,mul_assoc]
  rfl

theorem M_work (w : P.Face → ℝ)
    (kill : ∀ (i : Link S) (x : Space d), form w (fun j => ⟪b j,x⟫) i = 0)
    (u : Link S → Space d) (hu : BarField site u Adj) :
    ∑ i, form w height i * ⟪b i,u i⟫ = 0 := by
  have bar (i j : Link S) (ne : M w i j ≠ 0) : ⟪site i-site j,u i-u j⟫ = 0 := by
    rcases M_support w i j ne with rfl | e
    · simp
    · exact hu i j e
  simpa only [M_rows,mul_assoc,height_pair] using
    stressWork site u (M w) (M_symm w) (M_equilibrium w kill) bar

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.RadialWork

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

/-- Virtual changes in the codimension-two weights, given compatible
changes of support numbers on the rank-three intervals. -/
def variation (y : P.Face → Space d) (U : P.Face) : ℝ :=
  ∑ W : Link U, mass W.val * ⟪b W,y W.val⟫

theorem variation_eq (i : Link S) (y z : P.Face → Space d)
    (x : Link S → ℝ)
    (eq : ∀ (U : Link i.val) (W : Link U.val), cut i x U = ⟪b U,z W.val⟫) :
    form (variation y) x i =
      ∑ U : Link i.val, ∑ W : Link U.val,
        mass W.val * ⟪b U,y W.val⟫ * ⟪b W,z W.val⟫ := by
  rw [← wedge_scalar i.val z y mass]
  unfold form variation
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [eq U W]
  ring

theorem variation_kill (y : P.Face → Space d)
    (eq : ∀ (i : Link S) (U : Link i.val) (W : Link U.val), ⟪b U,y W.val⟫ = ⟪b U,y U.val⟫)
    (i : Link S) (x : Space d) :
    form (variation y) (fun j => ⟪b j,x⟫) i = 0 := by
  rw [variation_eq i y (fun _ => x) _ (fun U _ => cut_eval i x U)]
  -- Cancellation for virtual changes needs the local compatibility of y.
  refine Finset.sum_eq_zero fun U _ => ?_
  rw [← zero_mul ⟪b U,y U.val⟫,← (balance U.val).scalar x,Finset.sum_mul]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [eq i U W]
  ring

theorem cut_of_matches (x : Link S → ℝ) (i : Link S) (U : Link i.val)
    {T : P.Face} (le : U.val ≤ T) {y : Space d}
    (matchT : ∀ j, j.val ≤ T → x j = ⟪b j,y⟫) :
    cut i x U = ⟪b U,y⟫ := by
  rw [cut,matchT _ ((other_le i U).trans le),matchT _ (U.property.1.trans le),pair_upper]

omit [Fintype V] in
theorem dim_two_steps (i : Link S) (U : Link i.val) :
    (dim U.val : ℝ) = (dim S : ℝ) - 2 := by
  rw [dim_link_sub U,dim_link_sub i]; ring

theorem variation_rows (x : Link S → ℝ) (y : P.Face → Space d)
    (hy : ∀ T (i : Link S), i.val ≤ T → x i = ⟪b i,y T⟫) (i : Link S) :
    form (variation y) height i = ((dim S : ℝ) - 2) * H x i := by
  rw [variation_eq i y (fun T => point T - point S) _
    (fun U W => cut_height i U W.property.1),H,form,Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [← mul_assoc,← dim_two_steps i U,← mass_at (balance U.val) (point S),Finset.sum_mul]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [cut_of_matches x i U W.property.1 (hy W.val)]
  ring

theorem radial_work (hd : 3 ≤ dim S) (u : Link S → Space d) (hu : BarField site u Adj)
    (linear : ∀ T : P.Face, dim T = 0 → ∃ y : Space d, ∀ i : Link S, i.val ≤ T →
      ⟪site i,u i⟫ = ⟪site i,y⟫) :
    energy (M mass) (fun i => ⟪site i,u i⟫) = 0 := by
  let x (i : Link S) := ⟪b i,u i⟫
  have compatible (T : P.Face) : ∃ y : Space d, ∀ i : Link S, i.val ≤ T → x i = ⟪b i,y⟫ := by
    obtain ⟨F,le,hF⟩ := reaches_top T
    obtain ⟨y,hy⟩ := linear F hF
    refine ⟨y,fun i hi => ?_⟩
    rw [show x i = height i * ⟪site i,u i⟫ from (height_pair i _).symm,
      hy i (hi.trans le),height_pair]
  choose y hy using compatible
  have same (i : Link S) (U : Link i.val) (W : Link U.val) : ⟪b U,y W.val⟫ = ⟪b U,y U.val⟫ :=
    (cut_of_matches x i U W.property.1 (hy W.val)).symm.trans
      (cut_of_matches x i U le_rfl (hy U.val))
  have work := M_work (variation y) (variation_kill y same) u hu
  simp only [variation_rows x y hy,mul_assoc,← Finset.mul_sum] at work
  have pos : 2 < (dim S : ℝ) := by exact_mod_cast (show 2 < dim S from hd)
  have ex : scale (fun i => ⟪site i,u i⟫) = x := funext fun i => height_pair i _
  rw [M_energy,ex]
  exact (mul_eq_zero.mp work).resolve_left (sub_pos.mpr pos).ne'

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.MomentData

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

/-- Coefficients reconstructing the polar centroid from the centroids
of its facets. They may be signed. -/
theorem center_affine {T : P.Face} (hd : 0 < dim T) :
    ∃ r : Link T → ℝ, (∑ j, r j) = 1 ∧ ∑ j, r j • center j.val = center T := by
  obtain ⟨i⟩ := link_nonempty hd
  let u := center T - center i.val
  have hu : u ∈ tangent T := by
    simpa only [sub_sub_sub_cancel_right] using
      (tangent T).sub_mem (center_mem T) (center_sub_mem i.property.1)
  let r (j : Link T) := (mass T)⁻¹ * (mass j.val * ⟪b j,u⟫)
  refine ⟨fun j => (if j = i then 1 else 0) + r j,?_,?_⟩
  · simp [r,Finset.sum_add_distrib,← Finset.mul_sum,(balance T).scalar]
  have e : (∑ j, r j • center j.val) = u := by
    unfold r
    simp only [← smul_smul (mass T)⁻¹,← Finset.smul_sum,divergence T u hu,
      inv_smul_smul₀ (mass_pos T).ne']
  simp [add_smul,Finset.sum_add_distrib,e,ite_smul,u]

/-- Compatibility at the top faces gives compatibility at the centroid
of every face, even when the vertex equations have dependencies. -/
theorem moment_lift (q : Link S → Space d) (β : Link S → ℝ)
    (linear : ∀ T : P.Face, dim T = 0 → ∃ y : Space d, ∀ i : Link S, i.val ≤ T →
      ⟪point T - point S,q i⟫ - β i = ⟪site i,y⟫) (T : P.Face) :
    ∃ y : Space d, ∀ i : Link S, i.val ≤ T →
      ⟪center T - point S,q i⟫ - β i = ⟪site i,y⟫ := by
  induction T using (measure (dim (P := P))).wf.induction with
  | h T ih =>
    by_cases hd : dim T = 0
    · rw [center_zero hd]
      exact linear T hd
    have low (j : Link T) := ih j.val (dim_lt j.property.lt)
    choose y hy using low
    obtain ⟨r,one,recover⟩ := center_affine (Nat.pos_of_ne_zero hd)
    refine ⟨∑ j, r j • y j,fun i hi => ?_⟩
    rw [inner_sum]
    simp only [real_inner_smul_right,← fun j => hy j i (hi.trans j.property.1),
      inner_sub_left,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,one,one_mul]
    rw [← recover,sum_inner]
    simp only [real_inner_smul_left]

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.ConeRestriction

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

def vectorCut (i : Link S) (X : Link S → Space d) (U : Link i.val) : Space d :=
  (sine i U)⁻¹ • (X (other i U) - cosine i U • X i)

theorem vectorCut_pair (i : Link S) (X : Link S → Space d) (U : Link i.val) (v : Space d) :
    ⟪v,vectorCut i X U⟫ = cut i (fun j => ⟪v,X j⟫) U := by
  rw [vectorCut,real_inner_smul_right,inner_sub_right,real_inner_smul_right,cut,div_eq_inv_mul]

structure Tangential (X : Link S → Space d) : Prop where
  mem : ∀ i, X i ∈ tangent S
  radial : ∀ i, ⟪b i,X i⟫ = 0
  bars : ∀ (i : Link S) (U : Link i.val),
    ⟪b i,X (other i U)⟫ = -⟪b (other i U),X i⟫

theorem scaled_tangential (u : Link S → Space d) (hu : ConeField site u Adj)
    (ht : ∀ i, u i ∈ tangent S) : Tangential (fun i => height i • u i) where
  mem i := (tangent S).smul_mem _ (ht i)
  radial i := by rw [real_inner_smul_right,← height_pair,hu.2,mul_zero,mul_zero]
  bars i U := by
    have e := hu.1 i (other i U) ⟨U,rfl⟩
    rw [inner_sub_left,inner_sub_right,inner_sub_right,hu.2,hu.2] at e
    rw [real_inner_smul_right,real_inner_smul_right,← height_pair,← height_pair,
      show ⟪site i,u (other i U)⟫ = -⟪site (other i U),u i⟫ by linarith]
    ring

variable {X : Link S → Space d}

theorem Tangential.reverse (h : Tangential X) (i : Link S) (U : Link i.val) :
    ⟪b (back i U),X (other i U)⟫ = -⟪b U,X i⟫ := by
  rw [pair_back,pair_upper i U,h.radial,h.radial,h.bars]
  ring

def corrected (i : Link S) (X : Link S → Space d) (U : Link i.val) :=
  vectorCut i X U + ⟪b U,X i⟫ • b i

theorem Tangential.corrected_mem (h : Tangential X) (i : Link S) (U : Link i.val) :
    corrected i X U ∈ tangent U.val := by
  have ht : corrected i X U ∈ tangent S :=
    (tangent S).add_mem ((tangent S).smul_mem _
      ((tangent S).sub_mem (h.mem _) ((tangent S).smul_mem _ (h.mem _))))
      ((tangent S).smul_mem _ (b_tan i))
  have hi : ⟪b i,corrected i X U⟫ = 0 := by
    rw [corrected,inner_add_right,real_inner_smul_right,b_unit,vectorCut_pair,cut,
      pair_upper i U,h.radial,h.bars]
    ring
  apply (step_tangent U ((step_tangent i ht).mpr hi)).mpr
  rw [pair_upper i U,hi,mul_zero,sub_zero]
  rw [div_eq_zero_iff]
  left
  rw [corrected,inner_add_right,real_inner_smul_right,real_inner_comm (b i),
    vectorCut_pair,cut,pair_upper i U,h.radial,h.radial]
  change _ + _ * cosine i U = 0
  ring

theorem corrected_pair (i : Link S) (X : Link S → Space d)
    (U : Link i.val) (W : Link U.val) :
    ⟪b W,corrected i X U⟫ = ⟪b W,vectorCut i X U⟫ := by
  rw [corrected,inner_add_right,real_inner_smul_right,real_inner_comm (b i),
    perp (flat_mono U.property.1 (b_flat i)) (b_tan W),mul_zero,add_zero]

theorem corrected_sum (i : Link S) (X : Link S → Space d) :
    (∑ U : Link i.val, mass U.val • corrected i X U) =
      ∑ U : Link i.val, mass U.val • vectorCut i X U := by
  simp only [corrected,smul_add,smul_smul,Finset.sum_add_distrib,← Finset.sum_smul,
    (balance i.val).scalar,zero_smul,add_zero]

theorem M_vector (i : Link S) (u : Link S → Space d) :
    stressAction (M mass) u i =
      height i • ∑ U : Link i.val, mass U.val • corrected i (fun j => height j • u j) U := by
  rw [corrected_sum]
  apply ext_inner_right ℝ
  intro x
  rw [M_pair,real_inner_smul_left,sum_inner,form,mul_comm,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [real_inner_smul_left,real_inner_comm x,vectorCut_pair]
  simp only [real_inner_comm x]

theorem Tangential.moment (h : Tangential X) (i : Link S) (U : Link i.val)
    (x : Space d) (β : ℝ) :
    ⟪mass U.val • corrected i X U,x⟫ =
      ∑ W : Link U.val, mass W.val * ⟪b W,vectorCut i X U⟫ *
        (⟪center W.val - point S,x⟫ - β) := by
  have e := congrArg (fun y => ⟪y,x⟫) (divergence U.val _ (h.corrected_mem i U))
  simp only [sum_inner,real_inner_smul_left,corrected_pair] at e
  rw [real_inner_smul_left,← e]
  simp only [inner_sub_left,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,
    (balance U.val).scalar,zero_mul,sub_zero]

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.AngularWork

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

theorem cancel_flags (f : ∀ i : Link S, Link i.val → ℝ)
    (anti : ∀ i U, f (other i U) (back i U) = -f i U) :
    ∑ i, ∑ U, f i U = 0 := by
  have swap := sum_reverse S f
  simp only [anti,Finset.sum_neg_distrib] at swap
  linarith

theorem switch_flags (f g : ∀ i : Link S, Link i.val → ℝ)
    (eq : ∀ i U, f (other i U) (back i U) - g (other i U) (back i U) = -(f i U - g i U)) :
    (∑ i, ∑ U, f i U) = ∑ i, ∑ U, g i U := by
  simpa only [Finset.sum_sub_distrib,sub_eq_zero] using
    cancel_flags (fun i U => f i U - g i U) eq

/-- Move a vector restriction across the two ends of each edge. -/
theorem vectorCut_exchange (X : Link S → Space d) (y : P.Face → Space d) :
    (∑ i : Link S, ∑ U : Link i.val, ∑ W : Link U.val,
      mass W.val * ⟪b W,vectorCut i X U⟫ * ⟪b i,y W.val⟫) =
    ∑ i : Link S, ∑ U : Link i.val, ∑ W : Link U.val,
      mass W.val * ⟪b U,y W.val⟫ * ⟪b W,X i⟫ := by
  apply switch_flags
  intro i U
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [vectorCut_pair,vectorCut_pair,cut,cut,pair_upper i U,pair_back i U,
    other_back,cosine_back,sine_back]
  ring!

theorem Tangential.angular_zero {X : Link S → Space d} (h : Tangential X) (y : P.Face → Space d) :
    ∑ i : Link S, ∑ U : Link i.val, ∑ W : Link U.val,
      mass W.val * ⟪b W,vectorCut i X U⟫ * ⟪b i,y W.val⟫ = 0 := by
  rw [vectorCut_exchange]
  have swap (i : Link S) := wedge_scalar i.val y (fun _ => X i) mass
  simp only [swap]
  apply cancel_flags
  intro i U
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [h.reverse]
  ring!

/-- Angular work for the stress. The correction in the edge restriction
places it in the tangent space where the first moment formula applies. -/
theorem angular_work (u : Link S → Space d) (hu : ConeField site u Adj)
    (ht : ∀ i, u i ∈ tangent S) (q : Link S → Space d) (β : Link S → ℝ)
    (linear : ∀ T : P.Face, dim T = 0 → ∃ y : Space d, ∀ i : Link S, i.val ≤ T →
      ⟪point T - point S,q i⟫ - β i = ⟪site i,y⟫) :
    ∑ i, ⟪stressAction (M mass) u i,q i⟫ = 0 := by
  choose y hy using moment_lift q β linear
  have h := scaled_tangential u hu ht
  apply Eq.trans _ (h.angular_zero y)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [M_vector,real_inner_smul_left,sum_inner,Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [h.moment i U (q i) (β i),Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [hy W.val i (U.property.1.trans W.property.1),← height_pair i (y W.val)]
  ring!

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.RealizationPolytope

namespace ProjectiveRigidity.Framework
open Module Set Polytope
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V F : Type*} [Fintype V] (P : Framework d V F)

omit [Fintype V] in
theorem has_vertices (h : P.ConvexRealization) : Nonempty V := by
  by_contra! empty
  have e : range P.p = ∅ := by simpa using empty
  exact bot_ne_top ((affineSpan_eq_bot ℝ).mpr e |>.symm.trans h.2.1)

theorem centered_total (h : P.ConvexRealization) (x : Space d)
    (hx : ∀ i, ⟪P.centered i,x⟫ = 0) : x = 0 := by
  have all (y : Space d) : ⟪y - P.centroid,x⟫ = 0 := by
    have mem : y ∈ affineSpan ℝ (range P.p) := by simp [h.2.1]
    refine affineSpan_induction mem ?_ ?_
    · rintro _ ⟨i,rfl⟩
      exact hx i
    · intro c u v w hu hv hw
      rw [inner_sub_left,sub_eq_zero] at hu hv hw
      rw [vsub_eq_sub,vadd_eq_add,inner_sub_left,inner_add_left,real_inner_smul_left,
        inner_sub_left,hu,hv,hw,sub_self,mul_zero,zero_add,sub_self]
  simpa only [add_sub_cancel_right,inner_self_eq_zero] using all (x + P.centroid)

theorem centered_sum (h : P.ConvexRealization) : ∑ i, P.centered i = 0 := by
  have := P.has_vertices h
  have pos : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [centered,centroid,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ pos,sub_self]

theorem centered_positive (h : P.ConvexRealization) (x : Space d) (ne : x ≠ 0) :
    ∃ i, 0 < ⟪P.centered i,x⟫ := by
  by_contra! nonpos
  apply ne
  apply P.centered_total h
  intro i
  apply (nonpos i).antisymm
  by_contra! neg
  have e := Finset.sum_lt_sum (s := Finset.univ)
    (fun j _ => nonpos j) ⟨i,Finset.mem_univ _,neg⟩
  rw [← sum_inner,P.centered_sum h,inner_zero_left,Finset.sum_const_zero] at e
  exact lt_irrefl _ e

theorem centered_exposed (hd : 0 < d) (h : P.ConvexRealization) (i : V) :
    ∃ x : Space d, ⟪P.centered i,x⟫ = 1 ∧ ∀ j, j ≠ i → ⟪P.centered j,x⟫ < 1 := by
  obtain ⟨n,hn⟩ := h.2.2.1 i
  have hi : i ∈ P.supportVertices n := by simp [hn]
  have strict (j : V) (ne : j ≠ i) : ⟪P.centered j,n⟫ < ⟪P.centered i,n⟫ := by
    have lt : ⟪n,P.p j⟫ < ⟪n,P.p i⟫ := by
      refine lt_of_le_of_ne (hi j) fun eq => ne ?_
      have hj : j ∈ P.supportVertices n := fun k => (hi k).trans eq.ge
      simpa only [hn,mem_singleton_iff] using hj
    rw [real_inner_comm n,real_inner_comm n,centered,centered,inner_sub_right,inner_sub_right]
    exact sub_lt_sub_right lt _
  have nz : n ≠ 0 := by
    intro e
    have all (j : V) : j = i := by
      by_contra ne
      have lt := strict j ne
      simp [e] at lt
    have full : vectorSpan ℝ (range P.p) = ⊤ := by
      rw [← direction_affineSpan,h.2.1,AffineSubspace.direction_top]
    have eq : P.p = fun _ => P.p i := funext fun j => congrArg P.p (all j)
    have : Nonempty V := ⟨i⟩
    rw [eq,range_const,vectorSpan_singleton] at full
    have := congrArg (fun s : Submodule ℝ (Space d) => finrank ℝ s) full
    simp [Space] at this
    omega
  obtain ⟨j,hj⟩ := P.centered_positive h n nz
  have pos : 0 < ⟪P.centered i,n⟫ := by
    rcases eq_or_ne j i with rfl | ne
    · exact hj
    exact hj.trans (strict j ne)
  refine ⟨⟪P.centered i,n⟫⁻¹ • n,?_,fun j ne => ?_⟩
  · rw [real_inner_smul_right,inv_mul_cancel₀ pos.ne']
  · rw [real_inner_smul_right,← div_eq_inv_mul,div_lt_one pos]
    exact strict j ne

def polarBase (hd : 0 < d) (h : P.ConvexRealization) : Polytope d V where
  p := P.centered
  positive := P.centered_positive h
  exposed := P.centered_exposed hd h

theorem base_support (hd : 0 < d) (h : P.ConvexRealization)
    (T : (P.polarBase hd h).Face) (i : V) (hi : i ∈ T.val) :
    P.supportVertices (point T) = T.val := by
  have eq (j : V) : ⟪point T,P.p j⟫ = ⟪(P.polarBase hd h).p j,point T⟫ + ⟪P.centroid,point T⟫ := by
    change _ = ⟪P.p j - P.centroid,point T⟫ + _
    rw [inner_sub_left,sub_add_cancel,real_inner_comm]
  ext j
  constructor
  · intro hj
    apply mem_of_on
    have le := hj i
    rw [eq,eq,on_plane hi,add_le_add_iff_right] at le
    exact (plane_le T j).antisymm le
  · intro hj k
    rw [eq,eq,on_plane hj,add_le_add_iff_right]
    exact plane_le T k

end ProjectiveRigidity.Framework
end

section
-- Port of Rigidity.FaceLabels

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

theorem vertex_le (i : V) (T : P.Face) : (P.vertexEquiv i).val ≤ T ↔ i ∈ T.val :=
  singleton_subset_iff

theorem site_vertex (i : V) : site (P.vertexEquiv i) = P.p i := by
  apply ext_inner_right ℝ
  intro x
  have eq := ratio_step (P.vertexEquiv i) ((vertex_le i _).mp le_rfl)
    (show i ∉ P.origin.val by exact notMem_empty _) (show x ∈ tangent P.origin by simp)
  rw [site_pair,← eq,ratio,slack,point_origin,inner_zero_right,sub_zero,div_one]

theorem adj_pair [Fintype V] (i j : V) (e : Adj (P.vertexEquiv i) (P.vertexEquiv j)) :
    i ≠ j ∧ ∃ T : P.Face, T.val = {i,j} := by
  obtain ⟨U,hu⟩ := e
  have ne := other_ne (P.vertexEquiv i) U
  rw [hu] at ne
  refine ⟨fun eq => ne (congrArg P.vertexEquiv eq.symm),U.val,?_⟩
  ext k
  rw [← vertex_le,mem_insert_iff,mem_singleton_iff]
  constructor
  · intro h
    have same := intermediate (P.vertexEquiv i) U h
    rw [hu] at same
    exact same.imp (fun e => P.vertexEquiv.injective e) (fun e => P.vertexEquiv.injective e)
  · rintro (rfl | rfl)
    · exact U.property.1
    · rw [← hu]
      exact other_le _ _

theorem full_flat (T : P.Face) (hd : dim T = 0) : flat T = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have h := rank_dim T
  rw [hd,add_zero] at h
  rw [show finrank ℝ (Space d) = d by simp [Space]]
  exact h

end ProjectiveRigidity.Polytope

namespace ProjectiveRigidity.Framework
open Module Set Polytope
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V F : Type*} [Fintype V] (P : Framework d V F)

variable (hd : 0 < d) (h : P.ConvexRealization)

theorem base_edge (i j : V) (e : Adj ((P.polarBase hd h).vertexEquiv i)
    ((P.polarBase hd h).vertexEquiv j)) : P.edge i j := by
  obtain ⟨ne,T,eq⟩ := adj_pair i j e
  exact (h.2.2.2.1 i j).mpr ⟨ne,point T,(P.base_support hd h T i (by simp [eq])).trans eq⟩

theorem top_nonempty (T : (P.polarBase hd h).Face) (hz : dim T = 0) :
    T.val.Nonempty := by
  by_contra he
  have e : T = (P.polarBase hd h).origin := Subtype.ext (not_nonempty_iff_eq_empty.mp he)
  rw [e,dim_origin] at hz
  exact hd.ne' hz

theorem top_directions (T : (P.polarBase hd h).Face) (hz : dim T = 0) :
    vectorSpan ℝ (P.p '' T.val) = (innerₗ _ (point T)).ker := by
  obtain ⟨i,hi⟩ := P.top_nonempty hd h T hz
  have eq (j : V) (hj : j ∈ T.val) : ⟪point T,P.centered j⟫ = 1 :=
    (real_inner_comm _ _).trans (on_plane hj)
  apply le_antisymm
  · rw [vectorSpan_eq_span_vsub_set_right ℝ (mem_image_of_mem P.p hi),Submodule.span_le]
    rintro _ ⟨_,⟨j,hj,rfl⟩,rfl⟩
    change ⟪point T,P.p j - P.p i⟫ = 0
    rw [← sub_sub_sub_cancel_right (P.p j) (P.p i) P.centroid,inner_sub_right,sub_eq_zero]
    exact (eq j hj).trans (eq i hi).symm
  intro v hv
  have hv' : v ∈ flat T := by rw [full_flat T hz]; trivial
  have aux (w : Space d) (hw : w ∈ flat T) :
      w - ⟪point T,w⟫ • P.centered i ∈ vectorSpan ℝ (P.p '' T.val) := by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j,hj,rfl⟩ := hw
      change P.centered j - ⟪point T,P.centered j⟫ • P.centered i ∈ _
      rw [eq j hj,one_smul,centered,centered,sub_sub_sub_cancel_right]
      exact vsub_mem_vectorSpan ℝ (mem_image_of_mem P.p hj) (mem_image_of_mem P.p hi)
    | zero => simp
    | add x y _ _ hx hy =>
      rw [inner_add_right,add_smul,add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [real_inner_smul_right,← smul_smul,← smul_sub]
      exact Submodule.smul_mem _ _ hx
  change ⟪point T,v⟫ = 0 at hv
  simpa only [hv,zero_smul,sub_zero] using aux v hv'

theorem base_facet (T : (P.polarBase hd h).Face) (hz : dim T = 0) :
    ∃ f, point T = P.outward f ∧ T.val = P.facetLabels f := by
  obtain ⟨i,hi⟩ := P.top_nonempty hd h T hz
  have nz : innerₗ _ (point T) ≠ 0 := by
    intro z
    have e := LinearMap.congr_fun z ((P.polarBase hd h).p i)
    rw [innerₗ_apply_apply,real_inner_comm,on_plane hi,LinearMap.zero_apply] at e
    exact one_ne_zero e
  have rank := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  rw [← P.top_directions hd h T hz,show finrank ℝ (Space d) = d by simp [Space]] at rank
  have all := h.2.2.2.2.2.2 (point T)
  rw [P.base_support hd h T i hi] at all
  obtain ⟨f,ef⟩ := all rank
  refine ⟨f,sub_eq_zero.mp (P.centered_facet_total h f _ ?_),ef.symm⟩
  intro j hj
  have hj' : j ∈ T.val := ef ▸ (show j ∈ P.facetLabels f from hj)
  rw [inner_sub_right,P.outward_eq h f j hj,sub_eq_zero]
  exact on_plane hj'

end ProjectiveRigidity.Framework
end

section
-- Port of Rigidity.StressSignature

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

/-- The nonpositive half of the polar signature, including the equality
case. The single positive direction is supplied by the support heights. -/
def Signature (S : P.Face) : Prop :=
  ∀ x : Link S → ℝ, (∑ i, H height i * x i) = 0 →
    (∑ i, H x i * x i) ≤ 0 ∧
    ((∑ i, H x i * x i) = 0 → ∃ t : Space d, ∀ i, x i = ⟪b i,t⟫)

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.ReindexCertificate

namespace ProjectiveRigidity.PolarCertificate
open scoped RealInnerProductSpace
variable {d : ℕ} {V I F : Type*} [Fintype V] [Fintype I]
  {p : I → Space d} {a : F → Space d} {edge : I → I → Prop} {inc : F → I → Prop}
  (C : PolarCertificate p a edge inc) (e : V ≃ I)

def pull (i j : V) := C.M (e i) (e j)

theorem pull_action (u : V → Space d) (i : V) :
    stressAction (C.pull e) u i = stressAction C.M (u ∘ e.symm) (e i) := by
  unfold stressAction pull
  rw [← e.sum_comp (fun j => C.M (e i) j • (u ∘ e.symm) j)]
  simp

theorem pull_balance (z : V → ℝ) :
    balanced (C.pull e) z ↔ balanced C.M (z ∘ e.symm) := by
  unfold balanced pull
  rw [← e.sum_comp (fun i => (∑ j, C.M i j) * (z ∘ e.symm) i)]
  simp only [Function.comp_apply,Equiv.symm_apply_apply,e.sum_comp]

theorem pull_energy (z : V → ℝ) :
    energy (C.pull e) z = energy C.M (z ∘ e.symm) := by
  unfold energy pull
  rw [← e.sum_comp (fun i => (∑ j, C.M i j * (z ∘ e.symm) j) * (z ∘ e.symm) i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp (fun j => C.M (e i) j * (z ∘ e.symm) j)]
  simp

/-- Transport the certificate along a vertex relabelling. Additional
bar equations on the target can only restrict the tested motions. -/
def reindex (p' : V → Space d) (edge' : V → V → Prop) (inc' : F → V → Prop)
    (hp : ∀ i, p (e i) = p' i) (he : ∀ i j, edge (e i) (e j) → edge' i j)
    (hi : ∀ f i, inc f (e i) ↔ inc' f i) :
    PolarCertificate p' a edge' inc' := by
  have rep (i : I) : p' (e.symm i) = p i := by rw [← hp,e.apply_symm_apply]
  have lift (u : V → Space d) (h : BarField p' u edge') : BarField p (u ∘ e.symm) edge := by
    intro i j hij
    have eij := he (e.symm i) (e.symm j) (by simpa using hij)
    simpa only [rep,Function.comp_apply] using h _ _ eij
  have linear (z : F → V → ℝ) (hz : FacetLinear p' inc' z) :
      FacetLinear p inc (fun f i => z f (e.symm i)) := by
    intro f
    obtain ⟨y,hy⟩ := hz f
    exact ⟨y,fun i h => by dsimp only; rw [hy (e.symm i) ((hi f (e.symm i)).mp (by simpa using h)),rep]⟩
  refine ⟨C.pull e,(fun i j => C.symm _ _),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j h
    exact (C.support _ _ h).imp (fun eq => e.injective eq) (he _ _)
  · intro i
    rw [pull_action,show p' ∘ e.symm = p from funext rep,C.equilibrium]
  · intro z hz
    rw [pull_energy]
    exact C.nonpositive _ ((C.pull_balance e z).mp hz)
  · intro z hz eq
    rw [pull_energy] at eq
    obtain ⟨t,ht⟩ := C.radical _ ((C.pull_balance e z).mp hz) eq
    exact ⟨t,fun i => by simpa [hp] using ht (e i)⟩
  · intro i x hx
    apply C.star_span (e i)
    intro j hj
    obtain ⟨k,rfl⟩ := e.surjective j
    rw [hp]
    exact hx k (hj.imp (fun eq => e.injective eq) (he _ _))
  · intro f i h
    rw [← hp]
    exact C.plane _ _ ((hi _ _).mpr h)
  · intro u hu hz
    rw [pull_energy,show (fun i => ⟪p' i,u i⟫) ∘ e.symm =
      (fun i => ⟪p i,(u ∘ e.symm) i⟫) by funext i; simp only [Function.comp_apply,rep]]
    apply C.radial _ (lift u hu)
    simpa only [rep,Function.comp_apply] using linear _ hz
  · intro u hu q β hz
    have cone : ConeField p (u ∘ e.symm) edge := ⟨lift u hu.1,fun i => by
      simpa only [rep,Function.comp_apply] using hu.2 (e.symm i)⟩
    have work := C.angular _ cone (q ∘ e.symm) (β ∘ e.symm) (linear _ hz)
    rw [← e.sum_comp (fun i => ⟪stressAction C.M (u ∘ e.symm) i,(q ∘ e.symm) i⟫)] at work
    simpa only [pull_action,Function.comp_apply,Equiv.symm_apply_apply] using work

end ProjectiveRigidity.PolarCertificate
end

section
-- Port of Rigidity.ImageDimension

namespace ProjectiveRigidity.Framework
open Matrix Module Set
variable {d : ℕ} {V F : Type*} (P Q : Framework d V F) {g : HomMatrix d}

def liftDirection (d : ℕ) : Space d →ₗ[ℝ] (Fin (d+1) → ℝ) where
  toFun x := Fin.snoc (fun k => x k) 0
  map_add' := by
    intro x y
    ext j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
  map_smul' := by
    intro r x
    ext j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp

def subtractBase (x : Space d) : (Fin (d+1) → ℝ) →ₗ[ℝ] Space d where
  toFun w := spatialPart w - w (Fin.last d) • x
  map_add' := by intros; ext; simp [spatialPart]; ring
  map_smul' := by intros; ext; simp [spatialPart]; ring

theorem dimension_le_of_lifts (c : V → ℝ) (hc : ∀ i, c i ≠ 0)
    (lift : ∀ i, g *ᵥ P.homogeneous i = c i • Q.homogeneous i)
    (S : Set V) (ne : S.Nonempty) :
    finrank ℝ (vectorSpan ℝ (Q.p '' S)) ≤ finrank ℝ (vectorSpan ℝ (P.p '' S)) := by
  obtain ⟨i,hi⟩ := ne
  let L := (subtractBase (Q.p i)).comp (g.mulVecLin.comp (liftDirection d))
  have proj (j : V) : subtractBase (Q.p i) (Q.homogeneous j) = Q.p j - Q.p i := by
    ext; simp [subtractBase, homogeneous, spatialPart]
  have eq (j : V) : L (P.p j - P.p i) = c j • (Q.p j - Q.p i) := by
    have diff : liftDirection d (P.p j - P.p i) = P.homogeneous j - P.homogeneous i := by
      ext k
      refine Fin.lastCases ?_ (fun r => ?_) k <;> simp [liftDirection, homogeneous]
    simp only [L, LinearMap.comp_apply, diff, mulVecLin_apply, mulVec_sub, lift]
    simp only [
      map_sub, map_smul, proj, sub_self, smul_zero, sub_zero]
  apply le_trans _ (Submodule.finrank_map_le L (vectorSpan ℝ (P.p '' S)))
  apply Submodule.finrank_mono
  rw [vectorSpan_eq_span_vsub_set_right ℝ (mem_image_of_mem Q.p hi), Submodule.span_le]
  rintro _ ⟨_,⟨j,hj,rfl⟩,rfl⟩
  have h : P.p j - P.p i ∈ vectorSpan ℝ (P.p '' S) :=
    vsub_mem_vectorSpan ℝ (mem_image_of_mem P.p hj) (mem_image_of_mem P.p hi)
  refine ⟨(c j)⁻¹ • (P.p j - P.p i), Submodule.smul_mem _ _ h, ?_⟩
  rw [map_smul, eq, inv_smul_smul₀ (hc j)]
  rfl

theorem image_dimension (hg : P.Admissible g) (S : Set V) (ne : S.Nonempty) :
    finrank ℝ (vectorSpan ℝ ((P.projectiveImage g).p '' S)) =
      finrank ℝ (vectorSpan ℝ (P.p '' S)) := by
  apply le_antisymm (P.dimension_le_of_lifts _ _ (fun j => (hg.2 j).ne') (P.image_lift hg) S ne)
  apply (P.projectiveImage g).dimension_le_of_lifts P (g := g⁻¹)
    (fun j => (P.denominator g j)⁻¹) (fun j => inv_ne_zero (hg.2 j).ne') _ S ne
  intro j
  apply (eq_inv_smul_iff₀ (hg.2 j).ne').mpr
  rw [← Matrix.mulVec_smul, ← P.image_lift hg, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.1), Matrix.one_mulVec]

end ProjectiveRigidity.Framework
end

section
-- Port of Rigidity.Generic

namespace ProjectiveRigidity
open Set Filter
open scoped Topology

/-- A single nonvanishing determinant on the interpolation line suffices
for all sufficiently small nonzero parameters. -/
theorem nearIdentityWitness (p : Polynomial ℝ) (h : p.eval 1 ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), p.eval t ≠ 0 := by
  have hp : p ≠ 0 := by rintro rfl; simp at h
  have hcof : ∀ᶠ t : ℝ in cofinite, p.eval t ≠ 0 := by
    change {t : ℝ | ¬ p.eval t ≠ 0}.Finite
    simpa only [not_not, Polynomial.IsRoot] using Polynomial.finite_setOfPred_isRoot hp
  exact hcof.filter_mono (nhdsNE_le_cofinite _)

/-- Component argument of §8 in the Zariski topology. C is the convex locus,
R its rigid realizations, Z one component, D the union of the others. -/
theorem componentGenericRank {X : Type*} [TopologicalSpace X]
    (C R Z D : Set X) (rank : X → ℕ) (r : ℕ)
    (hRC : R ⊆ C) (approx : C ⊆ closure R)
    (hZ : Z ⊆ closure C) (cover : C ⊆ Z ∪ D) (exclusive : ¬ Z ⊆ D)
    (closedD : IsClosed D) (irr : IsPreirreducible Z)
    (upper : ∀ x ∈ C, rank x ≤ r) (lower : ∀ x ∈ R, r ≤ rank x)
    (closedUpper : IsClosed {x | rank x ≤ r}) (openLower : IsOpen {x | r ≤ rank x}) :
    ∃ U : Set X, IsOpen U ∧ (Z ∩ U).Nonempty ∧ Z ⊆ closure (Z ∩ U) ∧
      ∀ x ∈ Z ∩ U, rank x = r := by
  have RD : ¬ R ⊆ D := by
    intro h
    have hCD := approx.trans (closure_minimal h closedD)
    exact exclusive (hZ.trans (closure_minimal hCD closedD))
  obtain ⟨x, hx, hd⟩ := Set.not_subset.mp RD
  have hxZ := (cover (hRC hx)).resolve_right hd
  have meets : (Z ∩ {y | r ≤ rank y}).Nonempty := ⟨x,hxZ,lower x hx⟩
  refine ⟨_, openLower, meets, subset_closure_inter_of_isPreirreducible_of_isOpen irr
    openLower meets, ?_⟩
  intro y hy
  exact Nat.le_antisymm (closure_minimal (fun _ hx => upper _ hx) closedUpper (hZ hy.1)) hy.2

end ProjectiveRigidity
end

section
-- Port of Rigidity.Orbit

namespace ProjectiveRigidity
open Filter Set
open scoped Topology

/-- A determinant witness anywhere in parameter space yields admissible
witnesses in every open neighborhood of the identity (§7). Coordinates can
index all entries of the homogeneous projective matrix. -/
theorem admissibleWitness {I : Type*} (p : MvPolynomial I ℝ)
    (identity witness : I → ℝ) (hw : MvPolynomial.eval witness p ≠ 0)
    (U : Set (I → ℝ)) (hU : IsOpen U) (hi : identity ∈ U) :
    ∃ g ∈ U, MvPolynomial.eval g p ≠ 0 := by
  classical
  let path (t : ℝ) (i : I) := identity i + t * (witness i - identity i)
  let q := p.eval₂ Polynomial.C (fun i => Polynomial.C (identity i) +
    Polynomial.X * Polynomial.C (witness i-identity i))
  have evalPath (t : ℝ) : q.eval t = MvPolynomial.eval (path t) p := by
    change Polynomial.evalRingHom t _ = _
    rw [MvPolynomial.hom_eval₂]
    have comp : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℝ := by ext; simp
    simp [path, comp, MvPolynomial.eval₂_id]
  have hq : q.eval 1 ≠ 0 := by simpa [evalPath, path] using hw
  have continuousPath : Continuous path := by unfold path; fun_prop
  have start : path 0 ∈ U := by simpa [path] using hi
  have nearby : ∀ᶠ t in 𝓝[≠] (0 : ℝ), path t ∈ U :=
    mem_nhdsWithin_of_mem_nhds ((hU.preimage continuousPath).mem_nhds start)
  obtain ⟨t, ht, good⟩ := (nearby.and (nearIdentityWitness q hq)).exists
  exact ⟨path t, ht, (evalPath t) ▸ good⟩
end ProjectiveRigidity
end

section
-- Port of Rigidity.Admissible

namespace ProjectiveRigidity.Framework
open Set
variable {d : ℕ} {V F : Type*} [Fintype V] (P : Framework d V F)

theorem admissibleOpen : IsOpen {g | P.Admissible g} := by
  apply IsOpen.inter
  · exact isOpen_ne_fun continuous_id.matrix_det continuous_const
  · change IsOpen {g : HomMatrix d | ∀ i, 0 < P.denominator g i}
    simp only [ofPred_forall]
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt continuous_const
    unfold denominator Matrix.mulVec dotProduct
    fun_prop

omit [Fintype V] in
theorem admissibleIdentity : P.Admissible 1 := by
  refine ⟨by simp, fun i => ?_⟩
  simp [denominator, homogeneous]

/-- The arbitrarily-near part of Theorem 1.1 follows from its polynomial
genericity conclusion, for the actual rigidity system in every dimension. -/
theorem orbitRigidNearIdentity (h : P.GenericOrbitRigidity)
    (U : Set (HomMatrix d)) (hU : IsOpen U) (h1 : (1 : HomMatrix d) ∈ U) :
    ∃ g ∈ U, P.Admissible g ∧ (P.projectiveImage g).nullity = (d+1).choose 2 := by
  obtain ⟨p,hp,cert⟩ := h
  have hw : ∃ w, MvPolynomial.eval w p ≠ 0 := by
    by_contra! hn
    exact hp (MvPolynomial.funext (by simpa using hn))
  obtain ⟨w,hw⟩ := hw
  let mat (v : Fin (d+1) × Fin (d+1) → ℝ) : HomMatrix d := fun i j => v (i,j)
  have hc : Continuous mat := continuous_pi fun i => continuous_pi fun j => continuous_apply (i,j)
  let e : Fin (d+1) × Fin (d+1) → ℝ := fun ij => (1 : HomMatrix d) ij.1 ij.2
  obtain ⟨x,hx,hpx⟩ := admissibleWitness p e w hw (mat ⁻¹' (U ∩ {g | P.Admissible g}))
    ((hU.inter P.admissibleOpen).preimage hc) ⟨h1,P.admissibleIdentity⟩
  exact ⟨mat x,hx.1,hx.2,cert _ hx.2 hpx⟩
end ProjectiveRigidity.Framework
end

section
-- Port of Rigidity.Components

namespace ProjectiveRigidity
open Set

/-- Closure in the real Zariski topology of affine coordinate space. -/
def realZariskiClosure {I : Type*} (S : Set (I → ℝ)) : Set (I → ℝ) :=
  {x | ∀ p : MvPolynomial I ℝ, (∀ y ∈ S, MvPolynomial.eval y p = 0) →
    MvPolynomial.eval x p = 0}

def algebraicallyIrreducible {I : Type*} (Z : Set (I → ℝ)) : Prop :=
  Z.Nonempty ∧ realZariskiClosure Z = Z ∧
  ∀ A B : Set (I → ℝ), realZariskiClosure A = A → realZariskiClosure B = B →
    Z ⊆ A ∪ B → Z ⊆ A ∨ Z ⊆ B

def isRealComponent {I : Type*} (Z S : Set (I → ℝ)) : Prop :=
  algebraicallyIrreducible Z ∧ Z ⊆ S ∧
    ∀ Y, algebraicallyIrreducible Y → Z ⊆ Y → Y ⊆ S → Y = Z

namespace Framework
variable {d : ℕ} {V F : Type*} [Fintype V] [Fintype F] (P : Framework d V F)
abbrev Coordinates (d : ℕ) (V F : Type*) := (V ⊕ F) × Fin d

/-- Vary vertex and normal coordinates while preserving labeled incidences. -/
def atCoordinates (x : Coordinates d V F → ℝ) : Framework d V F :=
  {P with p := fun i => WithLp.toLp 2 fun k => x (.inl i,k),
          a := fun f => WithLp.toLp 2 fun k => x (.inr f,k)}

def componentLocus : Set (Coordinates d V F → ℝ) :=
  realZariskiClosure {x | (P.atCoordinates x).ConvexRealization}

/-- The component conclusion of Theorem 1.2. The nonempty principal open
subset is dense because the component is irreducible. -/
def GenericComponentNullity (k : ℕ) : Prop :=
  ∀ Z, isRealComponent Z P.componentLocus →
    ∃ p : MvPolynomial (Coordinates d V F) ℝ,
      (∃ x ∈ Z, MvPolynomial.eval x p ≠ 0) ∧
      ∀ x ∈ Z, MvPolynomial.eval x p ≠ 0 → (P.atCoordinates x).nullity = k
end Framework

/-- Both clauses of Theorem 1.2, proved by `theorem_1_2` in `Rigidity.Main`. -/
def AllDimensionsAssertion : Prop :=
  ∀ d, 3 ≤ d → ProjectiveOrbitAssertion d ∧
    ∀ n m, ∀ P : Framework d (Fin n) (Fin m), P.ConvexRealization →
      P.GenericComponentNullity ((d+1).choose 2)

theorem fourDimensionalSpecialization (h : AllDimensionsAssertion) {n m}
    (P : Framework 4 (Fin n) (Fin m)) (realized : P.ConvexRealization) :
    P.GenericComponentNullity 10 :=
  (h 4 (by decide)).2 n m P realized
end ProjectiveRigidity
end

section
-- Port of Rigidity.ComponentDensity

namespace ProjectiveRigidity
open Set MvPolynomial
variable {I : Type*} {A B C Z : Set (I → ℝ)}

theorem subset_realClosure (A : Set (I → ℝ)) : A ⊆ realZariskiClosure A :=
  fun x hx _ h => h x hx

theorem realClosure_mono (h : A ⊆ B) : realZariskiClosure A ⊆ realZariskiClosure B :=
  fun _ hx p hp => hx p fun y hy => hp y (h hy)

theorem realClosure_idem (A : Set (I → ℝ)) :
    realZariskiClosure (realZariskiClosure A) = realZariskiClosure A :=
  Subset.antisymm (fun _ hx p hp => hx p fun _ hy => hy p hp) (subset_realClosure _)

theorem realClosure_union (A B : Set (I → ℝ)) :
    realZariskiClosure (A ∪ B) ⊆ realZariskiClosure A ∪ realZariskiClosure B := by
  intro x hx
  by_cases ha : x ∈ realZariskiClosure A
  · exact Or.inl ha
  change ¬ ∀ p : MvPolynomial I ℝ, (∀ y ∈ A, eval y p = 0) → eval x p = 0 at ha
  push Not at ha
  obtain ⟨p,hp,hx'⟩ := ha
  right
  intro q hq
  have h := hx (p*q) (by
    rintro y (hy|hy)
    · rw [map_mul, hp y hy, zero_mul]
    · rw [map_mul, hq y hy, mul_zero])
  rw [map_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hx'

private def vanish (A : Set (I → ℝ)) : Ideal (MvPolynomial I ℝ) where
  carrier := {p | ∀ x ∈ A, eval x p = 0}
  zero_mem' := by simp
  add_mem' := by
    intro p q hp hq x hx
    rw [map_add, hp x hx, hq x hx, add_zero]
  smul_mem' := by
    intro p q hq x hx
    rw [smul_eq_mul, map_mul, hq x hx, mul_zero]

/-- Minimize the closure of a subset of C whose closure contains Z.
Irreducibility of Z forces that minimal closure to be irreducible too. -/
theorem component_density [Finite I] (h : isRealComponent Z (realZariskiClosure C)) :
    Z ⊆ realZariskiClosure (C ∩ Z) := by
  let ideals : Set (Ideal (MvPolynomial I ℝ)) :=
    {J | ∃ S ⊆ C, Z ⊆ realZariskiClosure S ∧ vanish S = J}
  have ne : ideals.Nonempty := ⟨_, C, Subset.rfl, h.2.1, rfl⟩
  obtain ⟨_, ⟨S, hSC, hZS, rfl⟩, maximal⟩ :=
    set_has_maximal_iff_noetherian.mpr (by infer_instance) ideals ne
  have minimal (T : Set (I → ℝ)) (ht : T ⊆ S) (hz : Z ⊆ realZariskiClosure T) :
      realZariskiClosure S ⊆ realZariskiClosure T := by
    have le : vanish S ≤ vanish T := fun _ hp x hx => hp x (ht hx)
    have rev : vanish T ≤ vanish S := by
      by_contra hn
      exact maximal (vanish T) ⟨T, ht.trans hSC, hz, rfl⟩ (lt_of_le_not_ge le hn)
    exact fun _ hx p hp => hx p (rev hp)
  have irr : algebraicallyIrreducible (realZariskiClosure S) := by
    refine ⟨h.1.1.mono hZS, realClosure_idem _, ?_⟩
    intro A B ha hb cover
    have split : S ⊆ (S ∩ A) ∪ (S ∩ B) := by
      intro x hx
      rcases cover (subset_realClosure S hx) with a | b
      · exact Or.inl ⟨hx,a⟩
      · exact Or.inr ⟨hx,b⟩
    have sub := hZS.trans ((realClosure_mono split).trans (realClosure_union _ _))
    rcases h.1.2.2 _ _ (realClosure_idem _) (realClosure_idem _) sub with a | b
    · exact Or.inl ((minimal _ inter_subset_left a).trans
        ((realClosure_mono inter_subset_right).trans ha.le))
    · exact Or.inr ((minimal _ inter_subset_left b).trans
        ((realClosure_mono inter_subset_right).trans hb.le))
  have eq := h.2.2 _ irr hZS (realClosure_mono hSC)
  exact hZS.trans (realClosure_mono (subset_inter hSC ((subset_realClosure S).trans eq.le)))

/-- A dense set of witnesses of exact nullity meets every component.
A nonzero minor at one such witness suffices on that component. -/
theorem Framework.genericComponent_of_dense {d : ℕ} {V F : Type*}
    [Fintype V] [Fintype F] (P : Framework d V F) (k : ℕ)
    (dense : P.componentLocus = realZariskiClosure
      {x | (P.atCoordinates x).ConvexRealization ∧ (P.atCoordinates x).nullity = k})
    (lower : ∀ x ∈ P.componentLocus, k ≤ (P.atCoordinates x).nullity)
    (minor : ∀ x, (P.atCoordinates x).nullity = k →
      ∃ p : MvPolynomial (Framework.Coordinates d V F) ℝ, eval x p ≠ 0 ∧
        ∀ y, eval y p ≠ 0 → (P.atCoordinates y).nullity ≤ k) :
    P.GenericComponentNullity k := by
  intro Z hZ
  obtain ⟨z,hz⟩ := hZ.1.1
  have hz' := component_density (dense ▸ hZ : isRealComponent Z
    (realZariskiClosure {x | (P.atCoordinates x).ConvexRealization ∧
      (P.atCoordinates x).nullity = k})) hz
  have existsPoint : ∃ x ∈ Z, (P.atCoordinates x).nullity = k := by
    by_contra! hn
    have contra := hz' 1 (fun x hx => (hn x hx.2 hx.1.2).elim)
    simp at contra
  obtain ⟨x,hx,he⟩ := existsPoint
  obtain ⟨p,hp,hu⟩ := minor x he
  exact ⟨p, ⟨x,hx,hp⟩, fun y hy hpy =>
    Nat.le_antisymm (hu y hpy) (lower y (hZ.2.1 hy))⟩

end ProjectiveRigidity
end

section
-- Port of Rigidity.RankLocus

namespace ProjectiveRigidity
open LinearMap Module MvPolynomial
variable {I E W : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup W] [Module ℝ W]

private theorem linearPolynomial (f : (I → ℝ) →ₗ[ℝ] ℝ) :
    ∃ p : MvPolynomial I ℝ, ∀ y, eval y p = f y := by
  classical
  refine ⟨∑ i, X i * C (f (Pi.single i 1)), fun y => ?_⟩
  have eq : ∑ i, y i • (Pi.single i 1 : I → ℝ) = y := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  simpa using congrArg f eq

/-- Compress a family of operators to a square map on the image at x.
Its determinant certifies a rank lower bound wherever it is nonzero. -/
theorem kernelMinor (A : (I → ℝ) →ₗ[ℝ] E →ₗ[ℝ] W) (x : I → ℝ) :
    ∃ p : MvPolynomial I ℝ, eval x p ≠ 0 ∧
      ∀ y, eval y p ≠ 0 → finrank ℝ (ker (A y)) ≤ finrank ℝ (ker (A x)) := by
  classical
  let R := LinearMap.range (A x)
  obtain ⟨s,hs⟩ := (A x).rangeRestrict.exists_rightInverse_of_surjective (A x).range_rangeRestrict
  obtain ⟨t,ht⟩ := R.subtype.exists_leftInverse_of_injective R.ker_subtype
  let B : (I → ℝ) →ₗ[ℝ] Module.End ℝ R :=
    { toFun := fun y => t.comp ((A y).comp s)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have bx : B x = 1 := by
    have eq : (A x).comp s = R.subtype := by
      exact congrArg (fun g => R.subtype.comp g) hs
    change t.comp ((A x).comp s) = _
    rw [eq, ht]
    rfl
  let b := finBasis ℝ R
  let entry (i j : Fin (finrank ℝ R)) : (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y => toMatrix b b (B y) i j
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  choose p hp using fun i j => linearPolynomial (entry i j)
  let M := Matrix.of p
  have detEval (y : I → ℝ) : eval y M.det = (B y).det := by
    rw [RingHom.map_det, ← det_toMatrix b]
    congr 1
    ext i j
    exact hp i j y
  refine ⟨M.det, by rw [detEval, bx, map_one]; exact one_ne_zero, ?_⟩
  intro y hy
  simp only [detEval, ne_eq, det_eq_zero_iff_ker_ne_bot, not_not] at hy
  have inj : Function.Injective ((A y).rangeRestrict.comp s) := by
    intro u v huv
    exact (ker_eq_bot.mp hy) (congrArg t (congrArg Subtype.val huv))
  have le : finrank ℝ (LinearMap.range (A x)) ≤ finrank ℝ (LinearMap.range (A y)) :=
    LinearMap.finrank_le_finrank_of_injective inj
  have hx := (A x).finrank_range_add_finrank_ker
  have hy' := (A y).finrank_range_add_finrank_ker
  omega

end ProjectiveRigidity
end

section
-- Port of Rigidity.MotionRank

namespace ProjectiveRigidity.Framework
open scoped RealInnerProductSpace
open MvPolynomial
variable {d : ℕ} {V F : Type*} (P : Framework d V F)

abbrev Rows :=
  ({ij : V × V // P.edge ij.1 ij.2} → ℝ) × ({fi : F × V // P.incident fi.1 fi.2} → ℝ) × (F → ℝ)

def constraints (p : V → Space d) (a : F → Space d) : Velocities d V F →ₗ[ℝ] P.Rows where
  toFun v :=
    (fun e =>
       let (i,j) := e.val
       ⟪p i - p j, v.1 i - v.1 j⟫,
     fun e =>
       let (f,i) := e.val
       ⟪a f, v.1 i - v.1 (P.root f)⟫ + ⟪v.2 f, p i - p (P.root f)⟫,
     fun f => ⟪a f, v.2 f⟫)
  map_add' := by
    intro u v
    ext <;> simp [add_sub_add_comm, inner_add_left, inner_add_right]
    ring
  map_smul' := by
    intro r v
    ext <;> simp [← smul_sub, real_inner_smul_left, real_inner_smul_right, mul_add]

theorem constraints_ker : (P.constraints P.p P.a).ker = P.motions := by
  ext v
  simp [LinearMap.mem_ker, constraints, motions, IsMotion, funext_iff, Subtype.forall, Prod.forall]

def coordinateOperator : (Coordinates d V F → ℝ) →ₗ[ℝ] Velocities d V F →ₗ[ℝ] P.Rows where
  toFun x := P.constraints (P.atCoordinates x).p (P.atCoordinates x).a
  map_add' := by
    intro x y
    have add (i : V ⊕ F) :
        (WithLp.toLp 2 fun k => x (i,k) + y (i,k) : Space d) =
          (WithLp.toLp 2 fun k => x (i,k)) + (WithLp.toLp 2 fun k => y (i,k)) := rfl
    apply LinearMap.ext
    intro v
    refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_) (funext fun f => ?_))
    all_goals
      simp [constraints, atCoordinates, add, add_sub_add_comm, inner_add_left, inner_add_right]
    ring
  map_smul' := by
    intro r x
    have scale (i : V ⊕ F) :
        (WithLp.toLp 2 fun k => r * x (i,k) : Space d) =
          r • (WithLp.toLp 2 fun k => x (i,k) : Space d) := rfl
    apply LinearMap.ext
    intro v
    refine Prod.ext (funext fun e => ?_) (Prod.ext (funext fun e => ?_) (funext fun f => ?_))
    all_goals
      simp [constraints, atCoordinates, scale, ← smul_sub, real_inner_smul_left, real_inner_smul_right, mul_add]

variable [Fintype V] [Fintype F]

theorem nullityMinor (x : Coordinates d V F → ℝ) :
    ∃ p : MvPolynomial (Coordinates d V F) ℝ, eval x p ≠ 0 ∧
      ∀ y, eval y p ≠ 0 → (P.atCoordinates y).nullity ≤ (P.atCoordinates x).nullity := by
  have eq (y : Coordinates d V F → ℝ) :
      (P.coordinateOperator y).ker = (P.atCoordinates y).motions :=
    (P.atCoordinates y).constraints_ker
  have dim (y : Coordinates d V F → ℝ) :
      Module.finrank ℝ (P.coordinateOperator y).ker = (P.atCoordinates y).nullity := by
    rw [eq]; rfl
  simpa only [dim] using kernelMinor P.coordinateOperator x

theorem genericComponent_of_rigidClosure (k : ℕ)
    (dense : P.componentLocus = realZariskiClosure
      {x | (P.atCoordinates x).ConvexRealization ∧ (P.atCoordinates x).nullity = k}) :
    P.GenericComponentNullity k := by
  apply P.genericComponent_of_dense k dense
  · intro x hx
    rw [dense] at hx
    obtain ⟨p,hp,cert⟩ := P.nullityMinor x
    by_contra hn
    apply hp
    apply hx p
    intro y hy
    by_contra hpy
    exact hn (hy.2 ▸ cert y hpy)
  · intro x h
    rw [← h]
    exact P.nullityMinor x

/-- Euclidean approximation by rigid realizations suffices, even at points
belonging to several real algebraic components. -/
theorem genericComponent_of_approximation (k : ℕ)
    (approx : ∀ x, (P.atCoordinates x).ConvexRealization →
      ∀ U : Set (Coordinates d V F → ℝ), IsOpen U → x ∈ U →
        ∃ y ∈ U, (P.atCoordinates y).ConvexRealization ∧ (P.atCoordinates y).nullity = k) :
    P.GenericComponentNullity k := by
  apply P.genericComponent_of_rigidClosure
  apply Set.Subset.antisymm
  · intro z hz p hp
    apply hz p
    intro x hx
    by_contra hn
    obtain ⟨y,hy,hr⟩ := approx x hx {y | eval y p ≠ 0}
      (isOpen_ne_fun p.continuous_eval continuous_const) hn
    exact hy (hp y hr)
  · exact realClosure_mono (fun _ hx => hx.1)

end ProjectiveRigidity.Framework
end

section
-- Port of Rigidity.OrbitComponents

namespace ProjectiveRigidity.Framework
open scoped RealInnerProductSpace Topology
variable {d : ℕ} {V F : Type*} (P : Framework d V F)

def coordinates : Coordinates d V F → ℝ
  | (.inl i,k) => P.p i k
  | (.inr f,k) => P.a f k

theorem image_identity (h : P.ConvexRealization) :
    P.projectiveImage 1 = P := by
  have unit (f : F) := (h.2.2.2.2.2.1 f).1
  simp [projectiveImage, denominator, homogeneous, unit]

theorem image_continuousAt (h : P.ConvexRealization) :
    ContinuousAt (fun g => (P.projectiveImage g).coordinates) 1 := by
  have inv : ContinuousAt (fun g : HomMatrix d => g⁻¹) 1 := by
    apply continuousAt_matrix_inv
    simp only [Matrix.det_one, Ring.inverse_eq_inv']
    exact continuousAt_inv₀ one_ne_zero
  apply continuousAt_pi.mpr
  rintro ⟨i|f,k⟩
  · change ContinuousAt (fun g : HomMatrix d =>
      g.mulVec (P.homogeneous i) k.castSucc / P.denominator g i) 1
    have c (j : Fin (d+1)) : Continuous (fun g : HomMatrix d => g.mulVec (P.homogeneous i) j) := by
      unfold Matrix.mulVec dotProduct
      fun_prop
    exact (c k.castSucc).continuousAt.div (c (Fin.last d)).continuousAt
      (P.admissibleIdentity.2 i).ne'
  · let form : Fin (d+1) → ℝ :=
      Fin.snoc (fun j => P.a f j) (-⟪P.a f,P.p (P.root f)⟫)
    let n (g : HomMatrix d) : Space d :=
      WithLp.toLp 2 fun j => g⁻¹.transpose.mulVec form j.castSucc
    have nid : n 1 = P.a f := by ext; simp [n, form]
    have hn : ContinuousAt n 1 := by
      have c : Continuous (fun g : HomMatrix d => (WithLp.toLp 2 fun j : Fin d =>
          g.transpose.mulVec form j.castSucc : Space d)) := by
        unfold Matrix.mulVec dotProduct
        simp only [Matrix.transpose_apply]
        fun_prop
      exact c.continuousAt.comp inv
    have nz : ‖n 1‖ ≠ 0 := by rw [nid, (h.2.2.2.2.2.1 f).1]; exact one_ne_zero
    change ContinuousAt (fun g => ‖n g‖⁻¹ * n g k) 1
    exact (hn.norm.inv₀ nz).mul (by fun_prop)

theorem component_of_orbit [Fintype V] [Fintype F]
    (orbit : ∀ Q : Framework d V F, Q.ConvexRealization → Q.GenericOrbitRigidity)
    (preserve : ∀ Q : Framework d V F, Q.ConvexRealization →
      ∀ g, Q.Admissible g → (Q.projectiveImage g).ConvexRealization) :
    P.GenericComponentNullity ((d+1).choose 2) := by
  apply P.genericComponent_of_approximation
  intro x hx U hU hxu
  let Q := P.atCoordinates x
  have eq : Q.coordinates = x := by
    funext ij
    rcases ij with ⟨i|f,k⟩ <;> rfl
  have mem : (Q.projectiveImage 1).coordinates ∈ U := by
    rwa [Q.image_identity hx, eq]
  obtain ⟨W,hw,ho,h1⟩ := mem_nhds_iff.mp
    ((Q.image_continuousAt hx).preimage_mem_nhds (hU.mem_nhds mem))
  obtain ⟨g,hg,ha,hr⟩ := Q.orbitRigidNearIdentity (orbit Q hx) W ho h1
  refine ⟨(Q.projectiveImage g).coordinates, hw hg, ?_⟩
  have recover : P.atCoordinates (Q.projectiveImage g).coordinates = Q.projectiveImage g := rfl
  rw [recover]
  exact ⟨preserve Q hx g ha, hr⟩

end ProjectiveRigidity.Framework
end

section
-- Port of Rigidity.ImageConvex

namespace ProjectiveRigidity.Framework
open Set Module
open scoped RealInnerProductSpace
variable {d : ℕ} {V F : Type*} (P : Framework d V F) {g : HomMatrix d}

theorem image_convex [Fintype V] (h : P.ConvexRealization) (hg : P.Admissible g) :
    (P.projectiveImage g).ConvexRealization := by
  let Q := P.projectiveImage g
  obtain ⟨_,span,vertices,edges,labels,facets,complete⟩ := h
  have ne : Nonempty V := by
    by_contra! empty
    have e : range P.p = ∅ := by simpa using empty
    rw [(affineSpan_eq_bot ℝ).mpr e] at span
    exact bot_ne_top span
  have full : vectorSpan ℝ (range P.p) = ⊤ := by
    rw [← direction_affineSpan, span, AffineSubspace.direction_top]
  have rank : finrank ℝ (vectorSpan ℝ (range P.p)) = d := by
    rw [full]; simp [Space]
  have transfer (S : Set V) (hs : S.Nonempty) :
      (∃ n, P.supportVertices n = S) ↔ ∃ n, Q.supportVertices n = S := by
    obtain ⟨i,hi⟩ := hs
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨_, P.image_support hg n hi⟩
    · rintro ⟨n,rfl⟩
      exact ⟨_, P.preimage_support hg n hi⟩
  have vertex (i : V) := (transfer {i} (singleton_nonempty i)).mp (vertices i)
  refine ⟨?_, ?_, vertex, ?_, labels, ?_, ?_⟩
  · intro i j he
    obtain ⟨n,hn⟩ := vertex i
    have hi : i ∈ Q.supportVertices n := hn.symm ▸ mem_singleton i
    have hj : j ∈ Q.supportVertices n := fun k => (hi k).trans (le_of_eq (by rw [show Q.p i = Q.p j from he]))
    exact (Set.mem_singleton_iff.mp (hn ▸ hj)).symm
  · have nt : (affineSpan ℝ (range Q.p) : Set (Space d)).Nonempty :=
      (range_nonempty Q.p).mono (subset_affineSpan ℝ _)
    apply (AffineSubspace.direction_eq_top_iff_of_nonempty nt).mp
    rw [direction_affineSpan]
    apply Submodule.eq_top_of_finrank_eq
    have dim := P.image_dimension hg univ univ_nonempty
    rw [image_univ, image_univ, rank] at dim
    exact dim.trans (by simp [Space])
  · intro i j
    exact (edges i j).trans (and_congr_right fun _ => transfer {i,j} (insert_nonempty _ _))
  · intro f
    obtain ⟨_,hf,hd⟩ := facets f
    have hr : P.root f ∈ P.facetLabels f := P.root_incident f
    let n := spatialPart (g⁻¹.transpose.mulVec (P.supportForm (P.a f) (P.root f)))
    have eq : Q.supportVertices n = P.facetLabels f :=
      (P.image_support hg _ (show P.root f ∈ P.supportVertices (P.a f) from hf ▸ hr)).trans hf.symm
    have nz : n ≠ 0 := by
      intro hn
      have all : P.facetLabels f = univ := by rw [← eq, hn]; ext; simp [supportVertices]
      rw [all, image_univ, rank] at hd
      omega
    change ‖‖n‖⁻¹ • n‖ = 1 ∧ P.facetLabels f = Q.supportVertices (‖n‖⁻¹ • n) ∧ _
    refine ⟨?_, ?_, (congrArg (· + 1) (P.image_dimension hg _ ⟨_,hr⟩)).trans hd⟩
    · simp [norm_smul, nz]
    · rw [← eq]
      ext i
      simp [supportVertices, real_inner_smul_left, mul_le_mul_iff_right₀ (inv_pos.mpr (norm_pos_iff.mpr nz))]
  · intro n hd
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ⟪n,Q.p j⟫) Finset.univ_nonempty
    have hs : (Q.supportVertices n).Nonempty := ⟨i, fun j => hi j (Finset.mem_univ _)⟩
    obtain ⟨a,ha⟩ := (transfer _ hs).mpr ⟨n,rfl⟩
    have dim := P.image_dimension hg _ hs
    obtain ⟨f,hf⟩ := complete a (by rw [ha, ← dim]; exact hd)
    exact ⟨f,hf.trans ha⟩

end ProjectiveRigidity.Framework

namespace ProjectiveRigidity

/-- The component assertion imposes no further hypotheses beyond orbit
rigidity in each dimension. -/
theorem allDimensions_iff_orbits :
    AllDimensionsAssertion ↔ ∀ d, 3 ≤ d → ProjectiveOrbitAssertion d := by
  refine ⟨fun h d hd => (h d hd).1, ?_⟩
  intro orbit d hd
  refine ⟨orbit d hd, ?_⟩
  intro n m P _
  exact P.component_of_orbit (orbit d hd n m) (fun Q h _ hg => Q.image_convex h hg)

end ProjectiveRigidity
end

section
-- Port of Rigidity.Scaling

namespace ProjectiveRigidity.Framework
open scoped RealInnerProductSpace
variable {d : ℕ} {V F : Type*} (P : Framework d V F)

def rescale (r : ℝ) (s : F → ℝ) : Framework d V F :=
  {P with p := fun i => r • P.p i, a := fun f => s f • P.a f}

def rescaleMotion (r : ℝ) (s : F → ℝ) : P.motions →ₗ[ℝ] (P.rescale r s).motions where
  toFun v := ⟨(fun i => r • v.val.1 i, fun f => s f • v.val.2 f), by
    obtain ⟨bars,faces,unit⟩ := v.property
    refine ⟨?_,?_,?_⟩
    · intro i j e
      simp [rescale, ← smul_sub, real_inner_smul_left, real_inner_smul_right, bars i j e]
    · intro f i h
      simp [rescale, ← smul_sub, real_inner_smul_left, real_inner_smul_right,
        ← mul_add, faces f i h]
    · intro f
      simp [rescale, real_inner_smul_left, real_inner_smul_right, unit]⟩
  map_add' := by
    intros
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> simp [smul_add]
  map_smul' := by
    intro c v
    apply Subtype.ext
    apply Prod.ext
    · exact funext fun i => smul_comm r c (v.val.1 i)
    · exact funext fun f => smul_comm (s f) c (v.val.2 f)

variable [Fintype V] [Fintype F]

theorem rescale_lower {r : ℝ} {s : F → ℝ} (hr : r ≠ 0) (hs : ∀ f, s f ≠ 0) :
    P.nullity ≤ (P.rescale r s).nullity := by
  apply LinearMap.finrank_le_finrank_of_injective (f := P.rescaleMotion r s)
  intro v w h
  apply Subtype.ext
  apply Prod.ext
  · funext i
    exact (smul_right_injective _ hr) (congrArg (fun z => z.val.1 i) h)
  · funext f
    exact (smul_right_injective _ (hs f)) (congrArg (fun z => z.val.2 f) h)

/-- Rescaling all positions by a common factor and each normal independently
preserves the dimension of the full motion space. -/
theorem rescale_nullity {r : ℝ} {s : F → ℝ} (hr : r ≠ 0) (hs : ∀ f, s f ≠ 0) :
    (P.rescale r s).nullity = P.nullity := by
  have eq : (P.rescale r s).rescale r⁻¹ (fun f => (s f)⁻¹) = P := by
    simp [rescale, inv_smul_smul₀ hr, inv_smul_smul₀ (hs _)]
  apply le_antisymm _ (P.rescale_lower hr hs)
  have le := (P.rescale r s).rescale_lower (inv_ne_zero hr) (fun f => inv_ne_zero (hs f))
  rwa [eq] at le

end ProjectiveRigidity.Framework
end

section
-- Port of Rigidity.OrbitPolynomial

namespace ProjectiveRigidity.Framework
open Matrix MvPolynomial
open scoped RealInnerProductSpace
variable {d : ℕ} {V F : Type*} (P : Framework d V F)

abbrev Parameters (d : ℕ) := Fin (d+1) × Fin (d+1)
abbrev entries (g : HomMatrix d) : Parameters d → ℝ := fun ij => g ij.1 ij.2

def variableMatrix (d : ℕ) :
    Matrix (Fin (d+1)) (Fin (d+1)) (MvPolynomial (Parameters d) ℝ) :=
  Matrix.of fun i j => X (i,j)

theorem eval_matrix (g : HomMatrix d) :
    (variableMatrix d).map (eval (entries g)) = g := by
  ext i j
  simp [entries, variableMatrix]

theorem eval_adjugate (g : HomMatrix d) :
    (variableMatrix d).adjugate.map (eval (entries g)) = g.adjugate := by
  rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply, eval_matrix]

def rawNormal (g : HomMatrix d) (f : F) : Space d :=
  spatialPart (g⁻¹.transpose *ᵥ P.supportForm (P.a f) (P.root f))

theorem image_normal (g : HomMatrix d) (f : F) :
    (P.projectiveImage g).a f = ‖P.rawNormal g f‖⁻¹ • P.rawNormal g f := rfl

theorem adjugate_normal {g : HomMatrix d} (hd : g.det ≠ 0) (f : F) :
    spatialPart (g.adjugate.transpose *ᵥ P.supportForm (P.a f) (P.root f)) =
      (g.det * ‖P.rawNormal g f‖) • (P.projectiveImage g).a f := by
  have eq : g.adjugate = g.det • g⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_inv_smul₀ hd]
  rw [eq, transpose_smul, smul_mulVec, P.image_normal, mul_smul]
  have cancel (x : Space d) : ‖x‖ • ‖x‖⁻¹ • x = x := by
    by_cases h : x = 0
    · simp [h]
    · exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h) x
  rw [cancel]
  rfl

variable [Fintype V]

/-- A common denominator for all transformed points and the adjugate for
all supporting forms keep the rigidity matrix polynomial in the entries. -/
def polynomialImage : Coordinates d V F → MvPolynomial (Parameters d) ℝ := by
  classical
  let v (i : V) := variableMatrix d *ᵥ (C ∘ P.homogeneous i)
  let a (f : F) := (variableMatrix d).adjugate.transpose *ᵥ
    (C ∘ P.supportForm (P.a f) (P.root f))
  exact fun ij => match ij with
    | (.inl i,k) => (∏ j ∈ Finset.univ.erase i, v j (Fin.last d)) * v i k.castSucc
    | (.inr f,k) => a f k.castSucc

def clearedImage (g : HomMatrix d) : Framework d V F :=
  P.atCoordinates (eval (entries g) ∘ P.polynomialImage)

theorem cleared_eq {g : HomMatrix d} (hd : g.det ≠ 0)
    (hs : ∀ i, P.denominator g i ≠ 0) :
    P.clearedImage g = (P.projectiveImage g).rescale (∏ i, P.denominator g i)
      (fun f => g.det * ‖P.rawNormal g f‖) := by
  classical
  have pt (i : V) : (P.clearedImage g).p i =
      (∏ j, P.denominator g j) • (P.projectiveImage g).p i := by
    ext k
    have comp (j : V) : eval (entries g) ∘ (C ∘ P.homogeneous j) = P.homogeneous j := by
      ext; simp
    simp only [clearedImage, atCoordinates, Function.comp_apply, polynomialImage,
      WithLp.ofLp_toLp, map_mul, map_prod, RingHom.map_mulVec, eval_matrix, comp,
      PiLp.smul_apply, smul_eq_mul]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    have hi := hs i
    unfold denominator at hi
    simp [projectiveImage, denominator, mul_div_cancel₀ _ hi]
  have normal (f : F) : (P.clearedImage g).a f =
      (g.det * ‖P.rawNormal g f‖) • (P.projectiveImage g).a f := by
    rw [← P.adjugate_normal hd]
    have comp (v : Fin (d+1) → ℝ) : eval (entries g) ∘ (C ∘ v) = v := by ext; simp
    ext k
    simp only [clearedImage, atCoordinates, Function.comp_apply, polynomialImage,
      WithLp.ofLp_toLp, RingHom.map_mulVec, Matrix.transpose_map, eval_adjugate, comp,
      spatialPart]
  change {P with p := (P.clearedImage g).p, a := (P.clearedImage g).a} = _
  rw [funext pt, funext normal]
  rfl

variable [Fintype F]

theorem cleared_nullity {g : HomMatrix d} (hd : g.det ≠ 0)
    (hs : ∀ i, P.denominator g i ≠ 0) (hn : ∀ f, P.rawNormal g f ≠ 0) :
    (P.clearedImage g).nullity = (P.projectiveImage g).nullity := by
  rw [P.cleared_eq hd hs]
  exact rescale_nullity _ (Finset.prod_ne_zero_iff.mpr fun i _ => hs i)
    (fun f => mul_ne_zero hd (norm_ne_zero_iff.mpr (hn f)))

theorem cleared_admissible (h : P.ConvexRealization) {g : HomMatrix d} (hg : P.Admissible g) :
    (P.clearedImage g).nullity = (P.projectiveImage g).nullity := by
  apply P.cleared_nullity hg.1 (fun i => (hg.2 i).ne')
  intro f hz
  have unit := ((P.image_convex h hg).2.2.2.2.2.1 f).1
  simp [P.image_normal, hz] at unit

/-- A single algebraic witness, possibly outside the admissible region,
suffices for generic rigidity on the convex orbit. -/
theorem orbit_of_cleared_witness (h : P.ConvexRealization) (g₀ : HomMatrix d)
    (witness : (P.clearedImage g₀).nullity ≤ (d+1).choose 2) :
    P.GenericOrbitRigidity := by
  obtain ⟨p,hp,cert⟩ := P.nullityMinor (eval (entries g₀) ∘ P.polynomialImage)
  let q := bind₁ P.polynomialImage p
  have eq (g : HomMatrix d) : eval (entries g) q =
      eval (eval (entries g) ∘ P.polynomialImage) p := by
    exact aeval_bind₁ (entries g) P.polynomialImage p
  refine ⟨q, ?_, ?_⟩
  · intro hz
    apply hp
    rw [← eq, hz, map_zero]
  · intro g hg hq
    have le : (P.clearedImage g).nullity ≤ (P.clearedImage g₀).nullity :=
      cert _ ((eq g) ▸ hq)
    rw [P.cleared_admissible h hg] at le
    exact le_antisymm (le.trans witness) (nullity_lower _ (P.image_convex h hg))

theorem orbit_iff_witness (h : P.ConvexRealization) :
    P.GenericOrbitRigidity ↔ ∃ g, P.Admissible g ∧
      (P.projectiveImage g).nullity ≤ (d+1).choose 2 := by
  constructor
  · intro ho
    obtain ⟨g,_,hg,he⟩ := P.orbitRigidNearIdentity ho Set.univ isOpen_univ (Set.mem_univ _)
    exact ⟨g,hg,he.le⟩
  · rintro ⟨g,hg,he⟩
    exact P.orbit_of_cleared_witness h g ((P.cleared_admissible h hg).le.trans he)

end ProjectiveRigidity.Framework
end

section
-- Port of Rigidity.WitnessChart

namespace ProjectiveRigidity.Axis
open Framework Matrix
open scoped RealInnerProductSpace
variable {d : ℕ}

def join (x : Space d) (w : ℝ) : Fin (d+1) → ℝ := Fin.snoc (fun k => x k) w

@[simp] theorem spatial_join (x : Space d) (w : ℝ) : spatialPart (join x w) = x := by
  ext; simp [join,spatialPart]

@[simp] theorem last_join (x : Space d) (w : ℝ) : join x w (Fin.last d) = w := by
  simp [join]

theorem join_parts (v : Fin (d+1) → ℝ) : join (spatialPart v) (v (Fin.last d)) = v := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [join,spatialPart]

theorem join_dot (x : Space d) (w : ℝ) (v : Fin (d+1) → ℝ) :
    join x w ⬝ᵥ v = ⟪x,spatialPart v⟫ + w * v (Fin.last d) := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  rw [Fin.sum_univ_castSucc]
  simp [join,spatialPart]

variable (h : Axis d) (c : Space d) (s : ℝ)

def transform : Module.End ℝ (Fin (d+1) → ℝ) where
  toFun v :=
    let x := spatialPart v - v (Fin.last d) • c
    join (s⁻¹ • h.proj x + v (Fin.last d) • h.e) ⟪h.e,x⟫
  map_add' := by
    intro v w
    have add : spatialPart (v+w) = spatialPart v + spatialPart w := rfl
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [add,add_smul,add_sub_add_comm,map_add,smul_add,join,inner_add_right,add_add_add_comm]
  map_smul' := by
    intro t v
    have scale : spatialPart (t • v) = t • spatialPart v := rfl
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [scale,join,inner_sub_right,real_inner_smul_right] <;> ring

def matrix : HomMatrix d := (h.transform c s).toMatrix'

theorem matrix_apply (v : Fin (d+1) → ℝ) :
    h.matrix c s *ᵥ v =
      join (s⁻¹ • h.proj (spatialPart v - v (Fin.last d) • c) + v (Fin.last d) • h.e)
        ⟪h.e,spatialPart v - v (Fin.last d) • c⟫ := by
  rw [matrix, LinearMap.toMatrix'_mulVec]
  rfl

theorem matrix_det (hs : s ≠ 0) : (h.matrix c s).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w eq
  rw [matrix_apply, matrix_apply] at eq
  have spat := congrArg spatialPart eq
  simp only [spatial_join] at spat
  have last := congrArg (fun x => ⟪h.e,x⟫) spat
  simp only [inner_add_right, real_inner_smul_right, orth, unit, mul_zero, zero_add, mul_one] at last
  have ht := congrFun eq (Fin.last d)
  simp only [last_join] at ht
  rw [last] at ht spat
  have base := h.resolve (smul_right_injective _ (inv_ne_zero hs) (add_right_cancel spat)) ht
  rw [← join_parts v, ← join_parts w, last, sub_left_inj.mp base]

def normal (a : Space d) := s • h.proj a - h.e

theorem normal_ne (a : Space d) : h.normal s a ≠ 0 := by
  intro eq
  have := congrArg (fun v => ⟪h.e,v⟫) eq
  simp only [normal,inner_sub_right,real_inner_smul_right,orth,unit,mul_zero,
    inner_zero_right] at this
  norm_num at this

theorem normal_pullback (hs : s ≠ 0) (a : Space d) :
    (h.matrix c s).transpose *ᵥ join (h.normal s a) ⟪a,h.e⟫ =
      join a (-1 - ⟪a,c⟫) := by
  apply dotProduct_eq_iff.mp
  intro v
  rw [dotProduct_comm, dotProduct_transpose_mulVec, matrix_apply, join_dot,
    spatial_join, last_join, join_dot]
  let r := spatialPart v - v (Fin.last d) • c
  have proj : ⟪a,h.proj r⟫ = ⟪a,spatialPart v⟫ - v (Fin.last d) * ⟪a,c⟫ -
      ⟪h.e,r⟫ * ⟪a,h.e⟫ := by
    rw [proj_apply,inner_sub_right,real_inner_smul_right]
    simp only [r,inner_sub_right,real_inner_smul_right]
  unfold normal
  rw [inner_sub_left, real_inner_smul_left, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    paired, orth, orth', unit, proj]
  field_simp
  ring

variable {V F : Type*} (P : Framework d V F)

theorem denominator_matrix (i : V) :
    P.denominator (h.matrix c s) i = ⟪h.e,P.p i - c⟫ := by
  rw [denominator,matrix_apply,last_join]
  change ⟪h.e,spatialPart (join (P.p i) 1) - join (P.p i) 1 (Fin.last d) • c⟫ = _
  rw [spatial_join,last_join,one_smul]

theorem image_numerator (i : V) (hne : ⟪h.e,P.p i - c⟫ ≠ 0) :
    ⟪h.e,P.p i - c⟫ • (P.projectiveImage (h.matrix c s)).p i =
      s⁻¹ • h.proj (P.p i - c) + h.e := by
  ext k
  change ⟪h.e,P.p i-c⟫ * (((h.matrix c s) *ᵥ (join (P.p i) 1)) k.castSucc /
    P.denominator (h.matrix c s) i) = _
  rw [denominator_matrix, mul_div_cancel₀ _ hne, matrix_apply, spatial_join,last_join,one_smul,
    one_smul]
  simp [join]

theorem rawNormal_matrix (hs : s ≠ 0) (f : F) (a : Space d) (r : ℝ)
    (scale : P.a f = r • a) (one : ⟪P.p (P.root f)-c,a⟫ = 1) :
    P.rawNormal (h.matrix c s) f = r • h.normal s a := by
  let g := h.matrix c s
  let w := join (h.normal s a) ⟪a,h.e⟫
  have coeff : ⟪a,P.p (P.root f)⟫ = 1 + ⟪a,c⟫ := by
    rw [real_inner_comm, inner_sub_right] at one
    linarith
  have form : P.supportForm (P.a f) (P.root f) = r • (g.transpose *ᵥ w) := by
    rw [show g.transpose *ᵥ w = _ from h.normal_pullback c s hs a, scale]
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [supportForm, join, real_inner_smul_left, coeff]
    ring
  change spatialPart (g⁻¹.transpose *ᵥ P.supportForm (P.a f) (P.root f)) = _
  rw [form, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← transpose_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (h.matrix_det c s hs)), transpose_one,
    Matrix.one_mulVec]
  change r • spatialPart (join (h.normal s a) ⟪a,h.e⟫) = _
  rw [spatial_join]

end ProjectiveRigidity.Axis
end

section
-- Port of Rigidity.Perturbation

namespace ProjectiveRigidity
open Set Filter Metric
open scoped Topology

/-- The injectivity conclusion of the singular-block perturbation lemma (7.1).
The hypothesis says the induced kernel-to-cokernel derivative is injective. -/
theorem singularBlockPerturbation {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : E →L[ℝ] F)
    (transverse : ∀ v, A v = 0 → B v ∈ LinearMap.range A.toLinearMap → v = 0) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ≠ 0 → ∀ v, A v + t • B v = 0 → v = 0 := by
  let S := sphere (0 : E) 1
  let bad : Set (ℝ × S) := {p | A p.2.val + p.1 • B p.2.val = 0 ∧
    B p.2.val ∈ LinearMap.range A.toLinearMap}
  have closedBad : IsClosed bad := by
    apply IsClosed.inter
    · exact isClosed_eq (by fun_prop) continuous_const
    · exact (LinearMap.range A.toLinearMap).closed_of_finiteDimensional.preimage (by fun_prop)
  have hc := isClosedMap_fst_of_compactSpace bad closedBad
  have avoids : (0 : ℝ) ∈ (Prod.fst '' bad)ᶜ := by
    rintro ⟨⟨t,v⟩, hv, rfl⟩
    change A v.val + (0 : ℝ) • B v.val = 0 ∧ _ at hv
    have h := transverse v.val (by simpa using hv.1) hv.2
    have hs := v.property
    simp [S, h] at hs
  filter_upwards [hc.isOpen_compl.mem_nhds avoids] with t ht
  intro hne v h
  by_contra hv
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : w ∈ S := by simp [S, w, norm_smul, hn]
  have hwEq : A w + t • B w = 0 := by
    simpa [w, smul_add, smul_comm t] using congrArg (‖v‖⁻¹ • ·) h
  have rangeMem : B w ∈ LinearMap.range A.toLinearMap := by
    refine ⟨(-t⁻¹) • w, ?_⟩
    have heq := eq_neg_of_add_eq_zero_left hwEq
    simp [heq, smul_smul, hne]
  exact ht ⟨(t, ⟨w,hw⟩), ⟨hwEq, rangeMem⟩, rfl⟩
end ProjectiveRigidity
end

section
-- Port of Rigidity.RelativePerturbation

namespace ProjectiveRigidity
open Filter
open scoped Topology

/-- Injectivity modulo a fixed space of motions T and a fixed space of
allowed row values D. No dimension count on the rows is required. -/
theorem relativePerturbation {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A B : E →ₗ[ℝ] W) (T : Submodule ℝ E) (D : Submodule ℝ W)
    (trivial : ∀ u ∈ T, A u ∈ D ∧ B u ∈ D)
    (transverse : ∀ u v, A u ∈ D → B u - A v ∈ D → u ∈ T) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ≠ 0 → ∀ u, A u + t • B u ∈ D → u ∈ T := by
  obtain ⟨S,hS⟩ := T.exists_isCompl
  obtain ⟨R,hR⟩ := D.exists_isCompl
  let L := R.projection D hR.symm
  have test (w : W) : L w = 0 ↔ w ∈ D := Submodule.projection_apply_eq_zero_iff hR.symm
  let a := (L.comp (A.comp S.subtype)).toContinuousLinearMap
  let b := (L.comp (B.comp S.subtype)).toContinuousLinearMap
  have inj : ∀ u : S, a u = 0 → b u ∈ LinearMap.range a.toLinearMap → u = 0 := by
    rintro u hu ⟨v,hv⟩
    have mem : (u : E) ∈ T := by
      apply transverse u v ((test _).mp hu)
      apply (test _).mp
      rw [map_sub]
      exact sub_eq_zero.mpr hv.symm
    exact Subtype.ext (Submodule.disjoint_def.mp hS.disjoint u.val mem u.property)
  filter_upwards [singularBlockPerturbation a b inj] with t ht
  intro hn u hu
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (show u ∈ T ⊔ S from by rw [hS.sup_eq_top]; trivial)
  obtain ⟨va,vb⟩ := trivial v hv
  have zero : (⟨w,hw⟩ : S) = 0 := by
    apply ht hn
    change L (A w) + t • L (B w) = 0
    rw [← map_smul, ← map_add, test]
    rw [map_add, map_add, smul_add, add_add_add_comm] at hu
    exact (D.add_mem_iff_right (D.add_mem va (D.smul_mem t vb))).mp hu
  simpa [show w = 0 from congrArg Subtype.val zero] using hv

end ProjectiveRigidity
end

section
-- Port of Rigidity.OrbitPencil

namespace ProjectiveRigidity
open Filter Module
open scoped RealInnerProductSpace Topology
variable {d : ℕ} {V F : Type*}

def vertexMotion (p : V → Space d) : RigidData d →ₗ[ℝ] V → Space d where
  toFun z i := z.1 + rotation z.2 (p i)
  map_add' := by intros; funext; simp [add_add_add_comm]
  map_smul' := by intros; funext; simp [smul_add]

namespace OrbitPencil
variable (p : V → Space d) (a : F → Space d) (edge : V → V → Prop)
    (inc : F → V → Prop) (h : Axis d)

abbrev Rows (V F : Type*) := (V → V → ℝ) × (F → V → ℝ)

def allowed : Submodule ℝ (Rows V F) where
  carrier := {r | (∀ i j, edge i j → r.1 i j = 0) ∧ FacetLinear p inc r.2}
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ => ⟨0,fun _ _ => by simp⟩⟩
  add_mem' := by
    rintro u v ⟨hu,fu⟩ ⟨hv,fv⟩
    refine ⟨fun i j e => by simp [hu i j e,hv i j e], ?_⟩
    intro f
    obtain ⟨x,hx⟩ := fu f
    obtain ⟨y,hy⟩ := fv f
    exact ⟨x+y,fun i e => by simp [inner_add_right,hx i e,hy i e]⟩
  smul_mem' := by
    rintro t u ⟨hu,fu⟩
    refine ⟨fun i j e => by simp [hu i j e], ?_⟩
    intro f
    obtain ⟨x,hx⟩ := fu f
    exact ⟨t • x,fun i e => by simp [real_inner_smul_right,hx i e]⟩

def limitRows (F : Type*) : (V → Space d) →ₗ[ℝ] Rows V F where
  toFun u := (fun i j => ⟪p i-p j,u i-u j⟫,fun _ i => ⟪p i,u i⟫)
  map_add' := by intros; ext <;> simp [add_sub_add_comm, inner_add_right]
  map_smul' := by intros; ext <;> simp [← smul_sub,real_inner_smul_right]

def variation (V : Type*) : (V → Space d) →ₗ[ℝ] Rows V F where
  toFun u := (0, fun f i => ⟪a f,h.proj (u i)⟫)
  map_add' := by intros; ext <;> simp [inner_add_right]
  map_smul' := by intros; ext <;> simp [real_inner_smul_right]

variable {p a edge inc} [Fintype V] (C : PolarCertificate p a edge inc)
include C

theorem trivial (z : RigidData d) :
    limitRows p F (vertexMotion p z) ∈ allowed p edge inc ∧
    variation a h V (vertexMotion p z) ∈ allowed p edge inc := by
  have skew (x : Space d) : ⟪x,rotation z.2 x⟫ = 0 := by
    have eq := rotation_skew z.2 x x
    rw [real_inner_comm] at eq
    linarith
  refine ⟨⟨?_,?_⟩, ⟨fun _ _ _ => rfl, ?_⟩⟩
  · intro i j _
    change ⟪p i - p j,z.1 + rotation z.2 (p i) - (z.1 + rotation z.2 (p j))⟫ = 0
    rw [add_sub_add_left_eq_sub, ← map_sub, skew]
  · intro f
    refine ⟨z.1,fun i _ => ?_⟩
    change ⟪p i,z.1 + rotation z.2 (p i)⟫ = _
    rw [inner_add_right, skew, add_zero]
  · intro f
    refine ⟨⟪a f,h.proj z.1⟫ • a f - rotation z.2 (h.proj (a f)),fun i e => ?_⟩
    change ⟪a f,h.proj (z.1 + rotation z.2 (p i))⟫ = _
    rw [map_add, inner_add_right, inner_sub_right, real_inner_smul_right, C.plane _ _ e,
      mul_one, ← h.symmetric (a f) (rotation z.2 _), real_inner_comm (rotation z.2 _),
      rotation_skew, sub_eq_add_neg]

theorem transverse (avoid : ∀ i, ⟪h.e,p i⟫ ≠ 0) [Nonempty V] (u v : V → Space d)
    (hu : limitRows p F u ∈ allowed p edge inc)
    (hv : variation a h V u - limitRows p F v ∈ allowed p edge inc) :
    u ∈ LinearMap.range (vertexMotion p) := by
  obtain ⟨t,cone⟩ := C.removeTranslation u hu.1 hu.2
  let w (i : V) := u i - t
  have zero : ∑ i, ⟪stressAction C.M w i,h.proj (w i)⟫ = 0 := by
    apply C.angular w cone _ (fun i => ⟪p i,v i⟫)
    intro f
    obtain ⟨y,hy⟩ := hv.2 f
    refine ⟨y - ⟪a f,h.proj t⟫ • a f, fun i e => ?_⟩
    have eq : ⟪a f,h.proj (u i)⟫ - ⟪p i,v i⟫ = ⟪p i,y⟫ := hy i e
    dsimp only [w]
    rw [map_sub,inner_sub_right, inner_sub_right, real_inner_smul_right, C.plane _ _ e]
    linarith
  obtain ⟨c,hc⟩ := C.cone_rotation w cone (C.cone_stress_zero w cone h avoid zero)
  refine ⟨(t,c),funext fun i => ?_⟩
  change t + rotation c (p i) = u i
  rw [← hc]
  exact add_sub_cancel _ _

/-- Injectivity of the perturbed equations modulo Euclidean motions. -/
theorem witness [Fintype F] [Nonempty V] (avoid : ∀ i, ⟪h.e,p i⟫ ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ u, BarField p u edge →
      FacetLinear p inc (fun f i => ⟪p i,u i⟫ + t * ⟪a f,h.proj (u i)⟫) →
      u ∈ LinearMap.range (vertexMotion p) := by
  have ev := relativePerturbation (limitRows p F) (variation a h V)
    (LinearMap.range (vertexMotion p)) (allowed p edge inc)
    (by rintro _ ⟨z,rfl⟩; exact trivial h C z) (transverse h C avoid)
  obtain ⟨t,ht,good⟩ := (eventually_mem_nhdsWithin.and (ev.filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))).exists
  refine ⟨t,ht, fun u bar linear => good (ne_of_gt ht) u ?_⟩
  refine ⟨?_,linear⟩
  intro i j e
  change ⟪p i-p j,u i-u j⟫ + t * 0 = 0
  rw [bar i j e, mul_zero, add_zero]

end OrbitPencil
end ProjectiveRigidity
end

section
-- Port of Rigidity.WitnessTransport

namespace ProjectiveRigidity.Axis
open Framework
open scoped RealInnerProductSpace
variable {d : ℕ} {V F : Type*} [Fintype V] (h : Axis d) (s : ℝ) (P : Framework d V F)

abbrev poleImage := P.projectiveImage (h.matrix P.centroid s)

def pull : (h.poleImage s P).motions →ₗ[ℝ] V → Space d where
  toFun v i := ⟪h.e,P.centered i⟫ •
    (s⁻¹ • h.proj (v.val.1 i) - ⟪(h.poleImage s P).p i,v.val.1 i⟫ • h.e)
  map_add' := by
    intro v w
    funext i
    simp [inner_add_right, add_smul, smul_add, add_sub_add_comm]
  map_smul' := by
    intro t v
    funext i
    simp only [Submodule.coe_smul_of_tower, Prod.smul_fst, Pi.smul_apply,
      map_smul, real_inner_smul_right, RingHom.id_apply]
    rw [mul_smul, smul_comm s⁻¹ t, ← smul_sub, smul_comm _ t]

variable (avoid : ∀ i, ⟪h.e,P.centered i⟫ ≠ 0)
include avoid

theorem point_pair (j : V) (w : Space d) :
    ⟪h.e,P.centered j⟫ * ⟪(h.poleImage s P).p j,w⟫ =
      s⁻¹ * ⟪P.centered j,h.proj w⟫ + ⟪h.e,w⟫ := by
  rw [← real_inner_smul_left]
  have eq : ⟪h.e,P.centered j⟫ • (h.poleImage s P).p j =
      s⁻¹ • h.proj (P.centered j) + h.e :=
    h.image_numerator P.centroid s P j (avoid j)
  rw [eq, inner_add_left, real_inner_smul_left, h.symmetric]

theorem pull_pair (v : (h.poleImage s P).motions) (i j : V) :
    ⟪P.centered j,h.pull s P v i⟫ = ⟪h.e,P.centered i⟫ *
      (⟪h.e,P.centered j⟫ * ⟪(h.poleImage s P).p j - (h.poleImage s P).p i,v.val.1 i⟫ -
        ⟪h.e,v.val.1 i⟫) := by
  simp only [pull,LinearMap.coe_mk,AddHom.coe_mk,real_inner_smul_right,inner_sub_right,
    inner_sub_left, mul_sub, h.point_pair s P avoid, real_inner_comm h.e (P.centered j)]
  ring

theorem radial_pair (v : (h.poleImage s P).motions) (i : V) :
    ⟪P.centered i,h.pull s P v i⟫ = -(⟪h.e,P.centered i⟫ * ⟪h.e,v.val.1 i⟫) := by
  rw [h.pull_pair s P avoid v i i]
  simp

theorem pull_bar (v : (h.poleImage s P).motions) :
    BarField P.centered (h.pull s P v) P.edge := by
  intro i j e
  have bar : ⟪(h.poleImage s P).p i - (h.poleImage s P).p j,v.val.1 i - v.val.1 j⟫ = 0 :=
    v.property.1 i j e
  rw [inner_sub_right] at bar
  rw [inner_sub_left,inner_sub_right,inner_sub_right, h.radial_pair s P avoid,
    h.radial_pair s P avoid, h.pull_pair s P avoid, h.pull_pair s P avoid,
    ← neg_sub ((h.poleImage s P).p i), inner_neg_left, sub_eq_zero.mp bar]
  ring

theorem pull_inverse (hs : s ≠ 0) (v : (h.poleImage s P).motions) (i : V) :
    s • h.proj (h.pull s P v i) - ⟪P.centered i,h.pull s P v i⟫ • h.e =
      ⟪h.e,P.centered i⟫ • v.val.1 i := by
  rw [h.radial_pair s P avoid]
  simp only [pull,LinearMap.coe_mk,AddHom.coe_mk,map_smul,map_sub,proj_proj,proj_e,smul_zero,
    sub_zero,neg_smul,sub_neg_eq_add]
  rw [smul_comm s,smul_inv_smul₀ hs, mul_smul, ← smul_add, decompose]

theorem pull_equation (hs : s ≠ 0) (v : (h.poleImage s P).motions) (i : V) (a : Space d) :
    ⟪P.centered i,h.pull s P v i⟫ + s^2 * ⟪a,h.proj (h.pull s P v i)⟫ =
      ⟪h.e,P.centered i⟫ * ⟪h.normal s a,v.val.1 i⟫ := by
  conv_rhs => rw [← real_inner_smul_right]
  rw [← h.pull_inverse s P avoid hs, normal, inner_sub_left,
    inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    paired, orth, orth', unit]
  ring

variable (realized : P.ConvexRealization) (hs : s ≠ 0)
include realized hs

omit avoid in
theorem raw_nonzero (f : F) :
    P.rawNormal (h.matrix P.centroid s) f ≠ 0 := by
  rw [h.rawNormal_matrix P.centroid s P hs f _ _ (P.normal_scale realized f)
    (P.outward_eq realized f _ (P.root_incident f))]
  exact smul_ne_zero (P.height_pos realized f).ne' (h.normal_ne s _)

omit avoid in
theorem pole_normal (f : F) : ∃ k : ℝ, k ≠ 0 ∧
    (h.poleImage s P).a f = k • h.normal s (P.outward f) := by
  let g := h.matrix P.centroid s
  refine ⟨‖P.rawNormal g f‖⁻¹ * P.height f, mul_ne_zero
    (inv_ne_zero (norm_ne_zero_iff.mpr (h.raw_nonzero s P realized hs f)))
    (P.height_pos realized f).ne', ?_⟩
  rw [poleImage, P.image_normal, mul_smul]
  exact congrArg (‖P.rawNormal g f‖⁻¹ • ·)
    (h.rawNormal_matrix P.centroid s P hs f _ _ (P.normal_scale realized f)
      (P.outward_eq realized f _ (P.root_incident f)))

omit hs in
theorem face_value (f : F) (i : V) (hi : P.incident f i) (w : Space d) (k : ℝ) :
    ⟪h.e,P.centered i⟫ * (k - ⟪w,(h.poleImage s P).p i⟫) =
      ⟪P.centered i,k • h.e - s⁻¹ • h.proj w - ⟪h.e,w⟫ • P.outward f⟫ := by
  rw [mul_sub, real_inner_comm ((h.poleImage s P).p i), h.point_pair s P avoid,
    inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,P.outward_eq realized f i hi,real_inner_comm h.e (P.centered i)]
  ring

theorem pull_facet (v : (h.poleImage s P).motions) :
    FacetLinear P.centered P.incident (fun f i =>
      ⟪P.centered i,h.pull s P v i⟫ + s^2 * ⟪P.outward f,h.proj (h.pull s P v i)⟫) := by
  intro f
  obtain ⟨r,hr,scale⟩ := h.pole_normal s P realized hs f
  let w := v.val.2 f
  let q := (h.poleImage s P).p
  let k := ⟪(h.poleImage s P).a f,v.val.1 (P.root f)⟫ + ⟪w,q (P.root f)⟫
  refine ⟨r⁻¹ • (k • h.e - s⁻¹ • h.proj w - ⟪h.e,w⟫ • P.outward f),fun i hi => ?_⟩
  have eq : ⟪(h.poleImage s P).a f,v.val.1 i⟫ = k - ⟪w,q i⟫ := by
    have e : ⟪(h.poleImage s P).a f,v.val.1 i - v.val.1 (P.root f)⟫ +
        ⟪w,q i - q (P.root f)⟫ = 0 := v.property.2.1 f i hi
    rw [inner_sub_right,inner_sub_right] at e
    unfold k
    linarith
  dsimp only
  rw [h.pull_equation s P avoid hs, real_inner_smul_right,
    ← h.face_value s P avoid realized f i hi w k, ← eq, scale, real_inner_smul_left]
  field_simp

theorem pull_injective : Function.Injective (h.pull s P) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have zero (i : V) : v.val.1 i = 0 := by
    have eq := h.pull_inverse s P avoid hs v i
    rw [hv] at eq
    simpa [avoid i] using eq.symm
  apply Subtype.ext
  refine Prod.ext (funext zero) (funext fun f => ?_)
  let w := v.val.2 f
  let q := (h.poleImage s P).p
  let k := ⟪w,q (P.root f)⟫
  have eq : k • h.e - s⁻¹ • h.proj w - ⟪h.e,w⟫ • P.outward f = 0 := by
    apply P.centered_facet_total realized f
    intro i hi
    rw [← h.face_value s P avoid realized f i hi w k]
    have e : ⟪(h.poleImage s P).a f,v.val.1 i - v.val.1 (P.root f)⟫ +
        ⟪w,q i - q (P.root f)⟫ = 0 := v.property.2.1 f i hi
    rw [zero,zero,sub_zero,inner_zero_right,zero_add,inner_sub_right] at e
    exact mul_eq_zero_of_right _ (sub_eq_zero.mpr (sub_eq_zero.mp e).symm)
  obtain ⟨r,hr,scale⟩ := h.pole_normal s P realized hs f
  have ortho : ⟪h.normal s (P.outward f),w⟫ = 0 := by
    have e : ⟪(h.poleImage s P).a f,w⟫ = 0 := v.property.2.2 f
    rw [scale,real_inner_smul_left] at e
    exact (mul_eq_zero.mp e).resolve_left hr
  have proj := congrArg (fun x => s • h.proj x) eq
  simp only [map_sub,map_smul,proj_proj,proj_e,smul_zero,zero_sub,smul_sub,smul_neg,
    smul_inv_smul₀ hs,map_zero] at proj
  have par : w = (-⟪h.e,w⟫) • h.normal s (P.outward f) := by
    rw [← h.decompose w] at ⊢
    rw [inner_add_right,orth,real_inner_smul_right,unit,zero_add,mul_one,
      normal,smul_sub,neg_smul,neg_smul,sub_neg_eq_add,smul_comm _ s]
    exact congrArg (· + ⟪h.e,w⟫ • h.e) (neg_eq_iff_eq_neg.mp (sub_eq_zero.mp proj))
  change w = 0
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  conv_lhs => lhs; rw [par]
  rw [real_inner_smul_left,ortho,mul_zero]

theorem pole_nullity
    (rigid : ∀ u, BarField P.centered u P.edge →
      FacetLinear P.centered P.incident
        (fun f i => ⟪P.centered i,u i⟫ + s^2 * ⟪P.outward f,h.proj (u i)⟫) →
      u ∈ LinearMap.range (vertexMotion P.centered)) :
    (h.poleImage s P).nullity ≤ (d+1).choose 2 := by
  have le : LinearMap.range (h.pull s P) ≤ LinearMap.range (vertexMotion P.centered) := by
    rintro _ ⟨v,rfl⟩
    exact rigid _ (h.pull_bar s P avoid v) (h.pull_facet s P avoid realized hs v)
  rw [← rigidData_dimension, nullity,
    ← LinearMap.finrank_range_of_inj (h.pull_injective s P avoid realized hs)]
  exact (Submodule.finrank_mono le).trans (LinearMap.finrank_range_le _)

end ProjectiveRigidity.Axis

namespace ProjectiveRigidity.Framework
open scoped RealInnerProductSpace
variable {d : ℕ} {V F : Type*} [Fintype V] [Fintype F] [Nonempty V]

/-- Transfer the polar stress criterion to the full vertex and unit-normal
rigidity system on the admissible orbit. -/
theorem generic_of_polar (P : Framework d V F) (realized : P.ConvexRealization)
    (nz : ∀ i, P.centered i ≠ 0)
    (C : PolarCertificate P.centered P.outward P.edge P.incident) :
    P.GenericOrbitRigidity := by
  obtain ⟨h,avoid⟩ := Axis.avoiding P.centered nz
  obtain ⟨t,ht,rigid⟩ := OrbitPencil.witness h C avoid
  let s := Real.sqrt t
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  let g := h.matrix P.centroid s
  apply P.orbit_of_cleared_witness realized g
  have den (i : V) : P.denominator g i ≠ 0 := by
    rw [show g = h.matrix P.centroid s from rfl, h.denominator_matrix]
    exact avoid i
  rw [P.cleared_nullity (h.matrix_det P.centroid s hs) den (h.raw_nonzero s P realized hs)]
  apply h.pole_nullity s P avoid realized hs
  rwa [show s^2 = t from Real.sq_sqrt ht.le]

end ProjectiveRigidity.Framework
end

section
-- Port of Rigidity.BaseCertificate

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

theorem Signature.radical (hs : Signature S) (x : Link S → ℝ)
    (hz : balanced (M mass) x) (eq : energy (M mass) x = 0) :
    ∃ t : Space d, ∀ i, x i = ⟪site i,t⟫ := by
  obtain ⟨t,ht⟩ := (hs (scale x) ((M_balance x).mp hz)).2 ((M_energy x).symm.trans eq)
  refine ⟨t,fun i => ?_⟩
  apply mul_left_cancel₀ (height_pos i).ne'
  rw [height_pair]
  exact ht i

theorem site_star (i : Link P.origin) (x : Space d)
    (vanish : ∀ j, i = j ∨ Adj i j → ⟪x,site j⟫ = 0) : x = 0 := by
  have zero (j : Link P.origin) (h : i = j ∨ Adj i j) : ⟪b j,x⟫ = 0 := by
    rw [← height_pair,real_inner_comm x,vanish j h,mul_zero]
  exact link_star_total i (by simp) (zero i (.inl rfl)) (fun U => zero _ (.inr ⟨U,rfl⟩))

end ProjectiveRigidity.Polytope

namespace ProjectiveRigidity.Framework
open Module Set Polytope
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V F : Type*} [Fintype V] (P : Framework d V F)

variable (hd : 3 ≤ d) (h : P.ConvexRealization)

def base (hd : 3 ≤ d) (h : P.ConvexRealization) :=
  P.polarBase (lt_of_lt_of_le (by decide : 0 < 3) hd) h

/-- All the geometric identities are independent of the signature argument. -/
def certificate_of_signature (sig : Signature (P.base hd h).origin) :
    PolarCertificate P.centered P.outward P.edge P.incident := by
  let Q := P.base hd h
  let inc (f : F) (i : Link Q.origin) := P.incident f (Q.vertexEquiv.symm i)
  have dim3 : 3 ≤ dim Q.origin := by rw [dim_origin]; exact hd
  have top (T : Q.Face) (hz : dim T = 0) :
      ∃ f : F, point T - point Q.origin = P.outward f ∧
        ∀ i : Link Q.origin, i.val ≤ T → inc f i := by
    obtain ⟨f,eq,labels⟩ := P.base_facet _ h T hz
    refine ⟨f,by rw [point_origin,sub_zero]; exact eq,?_⟩
    intro i hi
    change Q.vertexEquiv.symm i ∈ P.facetLabels f
    rw [← labels,← vertex_le,Q.vertexEquiv.apply_symm_apply]
    exact hi
  have plane (f : F) (i : Link Q.origin) (hi : inc f i) : ⟪site i,P.outward f⟫ = 1 := by
    obtain ⟨k,rfl⟩ := Q.vertexEquiv.surjective i
    simp only [inc,Equiv.symm_apply_apply] at hi
    rw [site_vertex]
    exact P.outward_eq h f k hi
  let C : PolarCertificate (site (S := Q.origin)) P.outward Adj inc := {
    M := M mass
    symm := M_symm mass
    support := M_support mass
    equilibrium := M_mass_equilibrium
    nonpositive := fun z hz => by
      rw [M_energy]
      exact (sig _ ((M_balance z).mp hz)).1
    radical := sig.radical
    star_span := site_star
    plane := plane
    radial := fun u hu lin => by
      apply radial_work dim3 u hu
      intro T hz
      obtain ⟨f,_,hi⟩ := top T hz
      obtain ⟨y,hy⟩ := lin f
      exact ⟨y,fun i le => hy i (hi i le)⟩
    angular := fun u hu q β lin => by
      apply angular_work u hu (fun i => by simp) q β
      intro T hz
      obtain ⟨f,eq,hi⟩ := top T hz
      obtain ⟨y,hy⟩ := lin f
      rw [eq]
      exact ⟨y,fun i le => hy i (hi i le)⟩
  }
  exact C.reindex Q.vertexEquiv P.centered P.edge P.incident
    (fun i => site_vertex i) (P.base_edge _ h) (fun f i => by simp [inc])

theorem generic_of_signature [Fintype F] (sig : Signature (P.base hd h).origin) :
    P.GenericOrbitRigidity := by
  have := P.has_vertices h
  exact P.generic_of_polar h (P.base hd h).vertex_ne_zero (P.certificate_of_signature hd h sig)

end ProjectiveRigidity.Framework
end

section
-- Port of Rigidity.FaceGraph

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

/-- The whole polar face or its section by a higher face. -/
def Region (D : P.Face → Prop) : Prop :=
  (∀ T, D T) ∨ ∃ W, ∀ T, D T ↔ T ≤ W

omit [Fintype V] in
theorem Region.down {D : P.Face → Prop} (dreg : Region D) {R T : P.Face} (le : R ≤ T)
    (ht : D T) : D R := by
  rcases dreg with all | ⟨W,h⟩
  · exact all R
  · exact (h R).mpr (le.trans ((h T).mp ht))

omit [Fintype V] in
theorem improve_iff (i : Link S) (x : Space d) (m : ℝ) (v : V) (hn : v ∉ i.val.val) :
    m < ratio i.val v (x - m • (point i.val - point S)) ↔ m < ratio S v x := by
  have hv : v ∉ S.val := fun h => hn (i.property.1 h)
  rw [ratio,ratio,lt_div_iff₀ (slack_pos hn),lt_div_iff₀ (slack_pos hv),
    inner_sub_right,real_inner_smul_right,inner_sub_right,slack,slack]
  constructor <;> intro h <;> linarith

/-- Move from i along an edge in the prescribed section to increase a
linear functional. This also handles a negative value at i. -/
theorem improving_neighbor (hd : 2 ≤ dim S) {D : P.Face → Prop} (reg : Region D)
    {i j : Link S} (hi : D i.val) (hj : D j.val) {x : Space d} (hx : x ∈ tangent S)
    (better : ⟪b i,x⟫ / height i < ⟪b j,x⟫ / height j) :
    ∃ U : Link i.val, D U.val ∧ ⟪b i,x⟫ / height i < ⟪b (other i U),x⟫ / height (other i U) := by
  let m := ⟪b i,x⟫ / height i
  let y := x - m • (point i.val - point S)
  have hy : y ∈ tangent i.val := by
    apply (step_tangent i ((tangent S).sub_mem hx
      ((tangent S).smul_mem _ (point_sub_mem i.property.1)))).mpr
    rw [inner_sub_right,real_inner_smul_right,height_at i le_rfl]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (height_pos i).ne').symm
  have ne : j ≠ i := by rintro rfl; exact lt_irrefl _ better
  obtain ⟨v,hv,hn⟩ := Set.not_subset.mp (incomparable ne)
  have good : m < ratio i.val v y := by
    rw [improve_iff i x m v hn,ratio_step j hv (fun h => hn (i.property.1 h)) hx]
    exact better
  have step : ∃ U : Link i.val, D U.val ∧ m < ⟪b U,y⟫ / height U := by
    rcases reg with all | ⟨W,hW⟩
    · by_cases hz : y = 0
      · obtain ⟨U⟩ := link_nonempty (S := i.val) (by have := i.property.dim_eq; omega)
        refine ⟨U,all _,?_⟩
        simpa [ratio,hz] using good
      obtain ⟨U,_,hm⟩ := first_contact hy hz
      exact ⟨U,all _,good.trans_le (hm v hn)⟩
    · have lt : i.val < W := lt_of_le_not_ge ((hW _).mp hi)
        (fun le => hn (le (((hW _).mp hj) hv)))
      obtain ⟨U,hU,hm⟩ := maximizing_link lt hy
      exact ⟨U,(hW _).mpr hU,good.trans_le (hm v ⟨((hW _).mp hj) hv,hn⟩)⟩
  obtain ⟨U,hU,hm⟩ := step
  obtain ⟨k,hk,hki⟩ := Set.not_subset.mp (incomparable (other_ne i U))
  rw [← ratio_step U (other_le i U hk) hki hy,improve_iff i x m k hki,
    ratio_step (other i U) hk (fun h => hki (i.property.1 h)) hx] at hm
  exact ⟨U,hU,hm⟩

/-- Connectivity in the form used for propagating linear functions and
the equality condition in the maximum principle. -/
theorem propagate (hd : 2 ≤ dim S) {D : P.Face → Prop} (reg : Region D)
    (A : Link S → Prop) (start : ∃ i, D i.val ∧ A i)
    (step : ∀ i, D i.val → A i → ∀ U : Link i.val, D U.val → A (other i U))
    (j : Link S) (hj : D j.val) : A j := by
  let x := point j.val - point S
  let f (i : Link S) := ⟪b i,x⟫ / height i
  obtain ⟨i,⟨di,ai⟩,max⟩ := Set.exists_max_image {i : Link S | D i.val ∧ A i} f
    (Set.toFinite _) start
  by_cases eq : i = j
  · exact eq ▸ ai
  have better : f i < f j := by
    have e : f j = 1 := div_self (height_pos j).ne'
    rw [e]
    exact (div_lt_one (height_pos i)).mpr (step_strict eq)
  obtain ⟨U,hU,lt⟩ := improving_neighbor hd reg di hj (point_sub_mem j.property.1) better
  exact False.elim (lt.not_ge (max _ ⟨reg.down (other_le i U) hU,step i di ai U hU⟩))

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.StressGraph

namespace ProjectiveRigidity
open scoped Classical

/-- Symmetric graph form, specified by its row sums and off-diagonal
weights. Edges at a vertex may be indexed by a dependent type. -/
structure StressGraph (I : Type*) (J : I → Type*) [Fintype I] [∀ i, Fintype (J i)] where
  dst : ∀ i, J i → I
  w : ∀ i, J i → ℝ
  m : I → ℝ
  wpos : ∀ i e, 0 < w i e
  mpos : ∀ i, 0 < m i
  flip : ∀ f : I → I → ℝ,
    (∑ i, ∑ e, w i e * f i (dst i e)) = ∑ i, ∑ e, w i e * f (dst i e) i
  connected : ∀ B : I → Prop, (∃ i, B i) →
    (∀ i, B i → ∀ e, B (dst i e)) → ∀ i, B i

namespace StressGraph
variable {I : Type*} {J : I → Type*} [Fintype I] [∀ i, Fintype (J i)]
    (G : StressGraph I J)

def A (x : I → ℝ) (i : I) := G.m i * x i + ∑ e, G.w i e * (x (G.dst i e) - x i)
def Q (x : I → ℝ) := ∑ i, G.A x i * x i
def mean (x : I → ℝ) := ∑ i, G.m i * x i
def total := ∑ i, G.m i
def Neg : Prop := ∀ x, G.mean x = 0 → G.Q x ≤ 0
def Bochner : Prop := ∀ x, G.Q x ≤ ∑ i, (G.A x i)^2 / G.m i

theorem total_pos [Nonempty I] : 0 < G.total :=
  Finset.sum_pos (fun i _ => G.mpos i) Finset.univ_nonempty

theorem A_const (c : ℝ) (i : I) : G.A (fun _ => c) i = G.m i * c := by simp [A]

theorem A_sub (x y : I → ℝ) (i : I) :
    G.A (fun j => x j - y j) i = G.A x i - G.A y i := by
  unfold A
  rw [mul_sub,← sub_add_sub_comm,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem A_add (x y : I → ℝ) (i : I) :
    G.A (fun j => x j + y j) i = G.A x i + G.A y i := by
  unfold A
  rw [mul_add,add_add_add_comm (G.m i * x i) _ (G.m i * y i),← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem A_mul (c : ℝ) (x : I → ℝ) (i : I) :
    G.A (fun j => c * x j) i = c * G.A x i := by
  unfold A
  rw [mul_add,Finset.mul_sum,mul_left_comm (G.m i)]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

theorem A_pair (x y : I → ℝ) :
    (∑ i, G.A x i * y i) = G.mean (fun i => x i * y i) +
      ∑ i, ∑ e, G.w i e * ((x (G.dst i e) - x i) * y i) := by
  simp only [A,mean,add_mul,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]

theorem symm (x y : I → ℝ) : (∑ i, G.A x i * y i) = ∑ i, G.A y i * x i := by
  rw [G.A_pair,G.A_pair]
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib]
  rw [G.flip (fun i j => x j * y i)]
  simp only [mul_comm (x _) (y _)]

theorem sum_A (x : I → ℝ) : (∑ i, G.A x i) = G.mean x := by
  simpa only [A_const,mul_one,mean] using G.symm x (fun _ => 1)

theorem mean_sub (x y : I → ℝ) : G.mean (fun i => x i - y i) = G.mean x - G.mean y := by
  simp only [mean,mul_sub,Finset.sum_sub_distrib]

theorem mean_mul (c : ℝ) (x : I → ℝ) : G.mean (fun i => c * x i) = c * G.mean x := by
  simp only [mean,Finset.mul_sum,mul_left_comm c]

theorem mean_const (c : ℝ) : G.mean (fun _ => c) = G.total * c := by
  rw [mean,total,Finset.sum_mul]

theorem Q_sub (x y : I → ℝ) :
    G.Q (fun i => x i - y i) = G.Q x - 2 * (∑ i, G.A y i * x i) + G.Q y := by
  simp only [Q,A_sub,sub_mul,mul_sub,Finset.sum_sub_distrib,G.symm x y]
  ring

theorem Q_mul (c : ℝ) (x : I → ℝ) : G.Q (fun i => c * x i) = c^2 * G.Q x := by
  simp only [Q,A_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Q_shift (x : I → ℝ) (c : ℝ) :
    G.Q (fun i => x i - c) = G.Q x - 2 * c * G.mean x + c^2 * G.total := by
  rw [G.Q_sub x (fun _ => c)]
  have z : G.Q (fun _ => c) = G.total * c * c := by
    rw [Q,← Finset.sum_mul,G.sum_A,G.mean_const]
  have e : (∑ i, G.A (fun _ => c) i * x i) = G.mean x * c := by
    simp only [A_const,mean,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e,z]
  ring

theorem Q_kernel (x z : I → ℝ) (hz : ∀ i, G.A z i = 0) :
    G.Q (fun i => x i - z i) = G.Q x := by
  rw [G.Q_sub]
  simp only [Q,hz,zero_mul,Finset.sum_const_zero,mul_zero,sub_zero,add_zero]

end StressGraph
end ProjectiveRigidity
end

section
-- Port of Rigidity.GraphBounds

namespace ProjectiveRigidity.StressGraph
open Module
open scoped RealInnerProductSpace Classical
variable {I : Type*} {J : I → Type*} [Fintype I] [∀ i, Fintype (J i)]
    (G : StressGraph I J)

variable [Nonempty I]

def avg (x : I → ℝ) := G.mean x / G.total

theorem zero_avg (x : I → ℝ) : G.mean (fun i => x i - G.avg x) = 0 := by
  rw [mean_sub,mean_const,avg,mul_div_cancel₀ _ G.total_pos.ne',sub_self]

theorem radical (neg : G.Neg) (x : I → ℝ) (hz : G.mean x = 0) (he : G.Q x = 0) :
    ∀ i, G.A x i = 0 := by
  have vanish (y : I → ℝ) : (∑ i, G.A x i * y i) = 0 := by
    let u (i : I) := y i - G.avg y
    have hu : G.mean u = 0 := G.zero_avg y
    let a := ∑ i, G.A x i * y i
    have e : (∑ i, G.A x i * u i) = a := by
      simp only [u,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,G.sum_A,hz,zero_mul,sub_zero]
      rfl
    change a = 0
    by_contra hn
    let t := (G.Q u - 1) / (2 * a)
    have ht : 2 * a * t = G.Q u - 1 := mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hn)
    have h := neg (fun i => u i - t * x i) (by rw [mean_sub,mean_mul,hu,hz,mul_zero,sub_zero])
    rw [Q_sub,Q_mul,he,mul_zero,add_zero] at h
    simp only [A_mul,mul_assoc,← Finset.mul_sum,e] at h
    linarith
  intro i
  have h := vanish (Pi.single i 1)
  rw [Finset.sum_eq_single i] at h
  · simpa using h
  · intro j _ ne
    simp [Pi.single_eq_of_ne ne]
  · simp

omit [Nonempty I] in
theorem defect (x y : I → ℝ) (hy : ∀ i, G.m i * y i = G.A x i) (c : ℝ) :
    (∑ i, G.m i * y i ^ 2) - G.Q x =
      (∑ i, G.m i * (y i - c)^2) - G.Q (fun i => x i - c) := by
  have eq (i : I) : G.m i * (y i - c)^2 =
      G.m i * y i ^ 2 - 2 * c * G.A x i + c^2 * G.m i := by
    rw [← hy]
    ring
  simp only [eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    G.sum_A,G.Q_shift,total]
  ring

theorem defect_nonneg (neg : G.Neg) (x y : I → ℝ) (hy : ∀ i, G.m i * y i = G.A x i) :
    G.Q x ≤ (∑ i, G.m i * y i ^ 2) ∧
    (G.Q x = (∑ i, G.m i * y i ^ 2) → ∃ c : ℝ, ∀ i, G.A (fun j => x j - c) i = 0) := by
  have e := G.defect x y hy (G.avg x)
  have nn : 0 ≤ ∑ i, G.m i * (y i - G.avg x)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (G.mpos i).le (sq_nonneg _)
  have np := neg _ (G.zero_avg x)
  refine ⟨by linarith,fun eq => ⟨G.avg x,G.radical neg _ (G.zero_avg x) ?_⟩⟩
  linarith

theorem bochner_of_neg (neg : G.Neg) : G.Bochner := by
  intro x
  let y (i : I) := G.A x i / G.m i
  have ey (i : I) : G.m i * y i = G.A x i := mul_div_cancel₀ _ (G.mpos i).ne'
  apply (G.defect_nonneg neg x y ey).1.trans_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ey i,mul_pow]
  have := G.mpos i
  field_simp

end ProjectiveRigidity.StressGraph
end

section
-- Port of Rigidity.GraphSquares

namespace ProjectiveRigidity.StressGraph
open Module
open scoped RealInnerProductSpace Classical
variable {I : Type*} {J : I → Type*} [Fintype I] [∀ i, Fintype (J i)]
    (G : StressGraph I J)

/-- Ground-state identity. The multiplier can vanish or change sign. -/
theorem squares (l f : I → ℝ) :
    2 * ((∑ i, G.A l i * (l i * f i ^ 2)) - G.Q (fun i => l i * f i)) =
      ∑ i, ∑ e, G.w i e * (l i * l (G.dst i e) * (f i - f (G.dst i e)) ^ 2) := by
  let r (i j : I) := l i * l j * f i * (f i - f j)
  have diff (i : I) :
      G.A l i * (l i * f i ^ 2) - G.A (fun j => l j * f j) i * (l i * f i) =
        ∑ e, G.w i e * r i (G.dst i e) := by
    unfold A
    rw [add_mul,add_mul,add_sub_add_comm,
      show G.m i * l i * (l i * f i ^ 2) - G.m i * (l i * f i) * (l i * f i) = 0 by ring,
      zero_add,Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold r
    ring
  rw [Q,← Finset.sum_sub_distrib]
  simp only [diff]
  rw [two_mul,G.flip r]
  conv_lhs => rhs; rw [← G.flip r]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold r
  ring

theorem upper (x : I → ℝ) :
    G.Q x ≤ (∑ i, G.m i * (x i)^2) ∧
    (G.Q x = (∑ i, G.m i * (x i)^2) → ∃ c : ℝ, ∀ i, x i = c) := by
  have sq := G.squares (fun _ => 1) x
  simp only [A_const,mul_one,one_mul] at sq
  have pos (i : I) (e : J i) : 0 ≤ G.w i e * (x i - x (G.dst i e)) ^ 2 :=
    mul_nonneg (G.wpos i e).le (sq_nonneg _)
  have nn (i : I) : 0 ≤ ∑ e, G.w i e * (x i - x (G.dst i e)) ^ 2 :=
    Finset.sum_nonneg fun e _ => pos i e
  have all := Finset.sum_nonneg (s := Finset.univ) (fun i _ => nn i)
  refine ⟨by linarith,fun eq => ?_⟩
  rw [eq,sub_self,mul_zero] at sq
  have same (i : I) (e : J i) : x i = x (G.dst i e) := by
    have row := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp sq.symm i (Finset.mem_univ _)
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => pos i u)).mp row e (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (G.wpos i e).ne'))
  by_cases ne : Nonempty I
  · obtain ⟨i⟩ := ne
    exact ⟨x i, G.connected (fun j => x j = x i) ⟨i,rfl⟩
      (fun j hj e => (same j e).symm.trans hj)⟩
  · exact ⟨0,fun i => (ne ⟨i⟩).elim⟩

theorem sign_bound (l x : I → ℝ) (kernel : ∀ i, G.A l i = 0)
    (zeros : ∀ i, l i = 0 → x i = 0)
    (crossing : ∀ i e, l i * l (G.dst i e) < 0 → x i = 0 ∧ x (G.dst i e) = 0) :
    G.Q x ≤ 0 := by
  let f (i : I) := x i / l i
  have eq : (fun i => l i * f i) = x := by
    funext i
    by_cases h : l i = 0
    · simp [h,zeros i h]
    exact mul_div_cancel₀ _ h
  have e := G.squares l f
  rw [eq] at e
  simp only [kernel,zero_mul,Finset.sum_const_zero,zero_sub] at e
  have nn (i : I) (u : J i) :
      0 ≤ G.w i u * (l i * l (G.dst i u) * (f i - f (G.dst i u)) ^ 2) := by
    apply mul_nonneg (G.wpos i u).le
    rcases le_or_gt 0 (l i * l (G.dst i u)) with h | h
    · exact mul_nonneg h (sq_nonneg _)
    obtain ⟨a,b⟩ := crossing i u h
    simp [f,a,b]
  have all := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) (fun u _ => nn i u))
  linarith

end ProjectiveRigidity.StressGraph
end

section
-- Port of Rigidity.GraphSpectrum

namespace ProjectiveRigidity.StressGraph
open Module
open scoped RealInnerProductSpace Classical
variable {I : Type*} {J : I → Type*} [Fintype I] [∀ i, Fintype (J i)]
    (G : StressGraph I J)

/-- A symmetric operator between the two quadratic bounds can have
positive spectrum only at eigenvalue one. -/
theorem spectral_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : Module.End ℝ E) (sym : T.IsSymmetric) (e : E)
    (top : ∀ v, ⟪T v,v⟫ ≤ ⟪v,v⟫ ∧ (⟪T v,v⟫ = ⟪v,v⟫ → ∃ c : ℝ, v = c • e))
    (boch : ∀ v, ⟪T v,v⟫ ≤ ⟪T v,T v⟫)
    (x : E) (orth : ⟪x,e⟫ = 0) : ⟪T x,x⟫ ≤ 0 := by
  let b := sym.eigenvectorBasis (n := finrank ℝ E) rfl
  let ev := sym.eigenvalues (n := finrank ℝ E) rfl
  have eigen : ∀ i, T (b i) = ev i • b i := sym.apply_eigenvectorBasis rfl
  have unit (i) : ⟪b i,b i⟫ = 1 := by rw [real_inner_self_eq_norm_sq,b.norm_eq_one,one_pow]
  rw [← b.sum_inner_mul_inner (T x) x]
  refine Finset.sum_nonpos fun i _ => ?_
  rw [sym x (b i),eigen,real_inner_smul_right,real_inner_comm (b i) x,mul_assoc]
  rcases le_or_gt (ev i) 0 with h | h
  · exact mul_nonpos_of_nonpos_of_nonneg h (mul_self_nonneg _)
  have up := (top (b i)).1
  have low := boch (b i)
  simp only [eigen,real_inner_smul_left,real_inner_smul_right,unit,mul_one] at up low
  have eq : ev i = 1 := up.antisymm (by nlinarith)
  obtain ⟨c,hc⟩ := (top (b i)).2 (by rw [eigen,eq,one_smul])
  rw [hc,real_inner_smul_left,real_inner_comm x e,orth]
  simp

abbrev Hilbert (I : Type*) := EuclideanSpace ℝ I

def root (i : I) := Real.sqrt (G.m i)
def principal : Hilbert I := WithLp.toLp 2 G.root
def down (x : Hilbert I) (i : I) := x i / G.root i
def up (x : I → ℝ) : Hilbert I := WithLp.toLp 2 (fun i => G.root i * x i)

theorem root_pos (i : I) : 0 < G.root i := Real.sqrt_pos.mpr (G.mpos i)
theorem root_sq (i : I) : G.root i ^ 2 = G.m i := Real.sq_sqrt (G.mpos i).le

theorem down_up (x : I → ℝ) : G.down (G.up x) = x := by
  funext i
  exact mul_div_cancel_left₀ _ (G.root_pos i).ne'

theorem root_down (x : Hilbert I) (i : I) : G.root i * G.down x i = x i :=
  mul_div_cancel₀ _ (G.root_pos i).ne'

/-- Conjugate the graph form by the inverse square roots of its row sums. -/
def operator : Module.End ℝ (Hilbert I) where
  toFun x := WithLp.toLp 2 (fun i => G.A (G.down x) i / G.root i)
  map_add' x y := by
    have e : G.down (x + y) = fun i => G.down x i + G.down y i := by
      funext i
      simp only [down,PiLp.add_apply,add_div]
    ext i
    change G.A (G.down (x + y)) i / _ = G.A (G.down x) i / _ + G.A (G.down y) i / _
    rw [e,G.A_add,add_div]
  map_smul' c x := by
    have e : G.down (c • x) = fun i => c * G.down x i := by
      funext i
      simp only [down,PiLp.smul_apply,smul_eq_mul,mul_div_assoc]
    ext i
    change G.A (G.down (c • x)) i / _ = c * (G.A (G.down x) i / _)
    rw [e,G.A_mul,mul_div_assoc]

theorem operator_apply (x : Hilbert I) (i : I) :
    G.operator x i = G.A (G.down x) i / G.root i := rfl

theorem pair (x y : Hilbert I) : ⟪x,y⟫ = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.inner_apply,mul_comm]

theorem operator_pair (x y : Hilbert I) :
    ⟪G.operator x,y⟫ = ∑ i, G.A (G.down x) i * G.down y i := by
  rw [pair]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [operator_apply,down,div_mul_eq_mul_div,mul_div_assoc]

theorem down_pair (x : Hilbert I) : ⟪x,x⟫ = ∑ i, G.m i * G.down x i ^ 2 := by
  rw [pair]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← G.root_sq,← mul_pow,G.root_down,pow_two]

theorem operator_symmetric : G.operator.IsSymmetric := by
  intro x y
  rw [G.operator_pair,real_inner_comm (G.operator y),G.operator_pair,G.symm]

theorem operator_top (x : Hilbert I) :
    ⟪G.operator x,x⟫ ≤ ⟪x,x⟫ ∧ (⟪G.operator x,x⟫ = ⟪x,x⟫ → ∃ c : ℝ, x = c • G.principal) := by
  rw [G.operator_pair,G.down_pair]
  refine ⟨(G.upper _).1,fun e => ?_⟩
  obtain ⟨c,hc⟩ := (G.upper (G.down x)).2 e
  refine ⟨c,?_⟩
  ext i
  change x i = c * G.root i
  rw [← G.root_down x i,hc,mul_comm]

theorem operator_bochner (boch : G.Bochner) (x : Hilbert I) :
    ⟪G.operator x,x⟫ ≤ ⟪G.operator x,G.operator x⟫ := by
  rw [G.operator_pair,pair]
  apply (boch (G.down x)).trans_eq
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [operator_apply,← pow_two,div_pow,G.root_sq]

theorem neg_of_bochner (boch : G.Bochner) : G.Neg := by
  intro x hx
  have orth : ⟪G.up x,G.principal⟫ = 0 := by
    rw [pair,← hx,mean]
    refine Finset.sum_congr rfl fun i _ => ?_
    change G.root i * x i * G.root i = G.m i * x i
    rw [← G.root_sq]; ring
  have h := spectral_bound _ G.operator_symmetric _ G.operator_top
    (G.operator_bochner boch) _ orth
  rw [G.operator_pair,G.down_up] at h
  exact h

end ProjectiveRigidity.StressGraph
end

section
-- Port of Rigidity.PolygonBasics

namespace ProjectiveRigidity
open Module
open scoped RealInnerProductSpace Classical

variable {d : ℕ} {I : Type*} {J : I → Type*} [Fintype I] [∀ i, Fintype (J i)]

def Supports (z : I → Space d) (i j : I) (a : Space d) : Prop :=
  ⟪z i,a⟫ = 1 ∧ ⟪z j,a⟫ = 1 ∧ ∀ k, k ≠ i → k ≠ j → ⟪z k,a⟫ < 1

/-- A planar polygon with the origin inside it and a graph form
annihilating the two linear coordinates. -/
structure Polygon (G : StressGraph I J) (z : I → Space d) : Prop where
  degree : ∀ i, ∃ a b : J i, a ≠ b ∧ Finset.univ = {a,b}
  distinct : ∀ i u, G.dst i u ≠ i
  reverse : ∀ i u, ∃ v, G.dst (G.dst i u) v = i
  vertex : ∀ i, ∃ a, Supports z i i a
  edge : ∀ i u, ∃ a, Supports z i (G.dst i u) a
  planar : ∃ L : Submodule ℝ (Space d), finrank ℝ L ≤ 2 ∧ ∀ i, z i ∈ L
  equilibrium : ∀ (v : Space d) i, G.A (fun j => ⟪z j,v⟫) i = 0

omit [Fintype I] in
theorem Supports.le {z : I → Space d} {i j : I} {a : Space d} (h : Supports z i j a)
    (k : I) : ⟪z k,a⟫ ≤ 1 := by
  by_cases e : k = i
  · rw [e,h.1]
  by_cases e' : k = j
  · rw [e',h.2.1]
  exact (h.2.2 _ e e').le

omit [Fintype I] in
theorem Supports.only {z : I → Space d} {i j : I} {a : Space d} (h : Supports z i j a)
    {k : I} (eq : ⟪z k,a⟫ = 1) : k = i ∨ k = j := by
  by_contra! hne
  exact (h.2.2 k hne.1 hne.2).ne eq

namespace Polygon
variable {G : StressGraph I J} {z : I → Space d} (P : Polygon G z)
include P

theorem interpolate (i j : I) (a : Space d) (ha : Supports z i j a) (x : I → ℝ) :
    ∃ t : Space d, ⟪z i,t⟫ = x i ∧ ⟪z j,t⟫ = x j := by
  by_cases e : j = i
  · subst j
    exact ⟨x i • a,by simp [real_inner_smul_right,ha.1]⟩
  obtain ⟨v,hv⟩ := P.vertex i
  have pos := sub_pos.mpr (hv.2.2 j e e)
  refine ⟨x i • a + ((x j - x i) / (1 - ⟪z j,v⟫)) • (a - v),?_,?_⟩
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_sub_right,
      ha.1,hv.1,sub_self,mul_zero,add_zero,mul_one]
  · rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,inner_sub_right,
      ha.2.1,div_mul_cancel₀ _ pos.ne',mul_one,add_sub_cancel]

theorem propagate_pair (x : I → ℝ) (ker : ∀ i, G.A x i = 0) (i : I)
    (hi : x i = 0) (next : ∃ u, x (G.dst i u) = 0) : ∀ u, x (G.dst i u) = 0 := by
  obtain ⟨a,b,ne,all⟩ := P.degree i
  have pair (u : J i) : u = a ∨ u = b := by
    have hu := Finset.mem_univ u
    rwa [all,Finset.mem_insert,Finset.mem_singleton] at hu
  have row := ker i
  rw [StressGraph.A,hi,mul_zero,zero_add,all,Finset.sum_pair ne,sub_zero,sub_zero] at row
  obtain ⟨u,hu⟩ := next
  intro v
  rcases pair u with rfl | rfl <;> rcases pair v with rfl | rfl
  · exact hu
  · rw [hu,mul_zero,zero_add] at row
    exact (mul_eq_zero.mp row).resolve_left (G.wpos _ _).ne'
  · rw [hu,mul_zero,add_zero] at row
    exact (mul_eq_zero.mp row).resolve_left (G.wpos _ _).ne'
  · exact hu

theorem kernel [Nonempty I] (x : I → ℝ) (ker : ∀ i, G.A x i = 0) :
    ∃ t : Space d, ∀ i, x i = ⟪z i,t⟫ := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨u,_,_,_⟩ := P.degree i
  obtain ⟨a,ha⟩ := P.edge i u
  obtain ⟨t,hi,hj⟩ := P.interpolate _ _ _ ha x
  let y (k : I) := x k - ⟪z k,t⟫
  have key (k : I) : G.A y k = 0 := by
    unfold y
    rw [G.A_sub,ker,P.equilibrium,sub_zero]
  let B (k : I) := y k = 0 ∧ ∃ v, y (G.dst k v) = 0
  have start : B i := ⟨sub_eq_zero.mpr hi.symm,u,sub_eq_zero.mpr hj.symm⟩
  have step (k : I) (hk : B k) (v : J k) : B (G.dst k v) := by
    obtain ⟨w,hw⟩ := P.reverse k v
    exact ⟨P.propagate_pair y key k hk.1 hk.2 v,w,by rw [hw]; exact hk.1⟩
  exact ⟨t,fun k => sub_eq_zero.mp (G.connected B ⟨i,start⟩ step k).1⟩

end Polygon
end ProjectiveRigidity
end

section
-- Port of Rigidity.PolygonLine

namespace ProjectiveRigidity.Polygon
open Module
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {I : Type*} {J : I → Type*} [Fintype I] [∀ i, Fintype (J i)]
    {G : StressGraph I J} {z : I → Space d} (P : Polygon G z)
include P

/-- A linear functional cutting the plane along the line through r. -/
theorem line (r : I) :
    ∃ v : Space d, ⟪z r,v⟫ = 0 ∧ ∀ (i j : I) (s t : ℝ),
      s * ⟪z i,v⟫ + t * ⟪z j,v⟫ = 0 → ∃ c : ℝ, s • z i + t • z j = c • z r := by
  obtain ⟨L,dim,mem⟩ := P.planar
  obtain ⟨u,_,_,_⟩ := P.degree r
  obtain ⟨a,ha⟩ := P.vertex r
  obtain ⟨b,hb⟩ := P.edge r u
  let v := b - a
  have zero : ⟪z r,v⟫ = 0 := by rw [show v = b - a from rfl,inner_sub_right,hb.1,ha.1,sub_self]
  have pos : 0 < ⟪z (G.dst r u),v⟫ := by
    unfold v
    rw [inner_sub_right,hb.2.1]
    exact sub_pos.mpr (ha.2.2 _ (P.distinct r u) (P.distinct r u))
  let p : L := ⟨z r,mem r⟩
  let f : Dual ℝ L := (innerₗ _ v).comp L.subtype
  have fe (x : L) : f x = ⟪x.val,v⟫ := real_inner_comm x.val v
  have nz : f ≠ 0 := by
    intro h
    have e := fe ⟨z (G.dst r u),mem _⟩
    rw [h,LinearMap.zero_apply] at e
    exact pos.ne e
  have hp : p ≠ 0 := by
    intro h
    have e : z r = 0 := congrArg Subtype.val h
    have eq := ha.1
    rw [e,inner_zero_left] at eq
    exact zero_ne_one eq
  have rank := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  have le : Submodule.span ℝ ({p} : Set L) ≤ f.ker := by
    rw [Submodule.span_le,Set.singleton_subset_iff]
    change f p = 0
    rw [fe]
    exact zero
  have eq : Submodule.span ℝ ({p} : Set L) = f.ker := by
    apply Submodule.eq_of_le_of_finrank_eq le
    have low := Submodule.finrank_mono le
    rw [finrank_span_singleton hp] at low ⊢
    omega
  refine ⟨v,zero,fun i j s t hz => ?_⟩
  let x : L := ⟨s • z i + t • z j,L.add_mem (L.smul_mem _ (mem _)) (L.smul_mem _ (mem _))⟩
  have hx : x ∈ f.ker := by
    rw [LinearMap.mem_ker,fe]
    change ⟪s • z i + t • z j,v⟫ = 0
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,hz]
  rw [← eq,Submodule.mem_span_singleton] at hx
  obtain ⟨c,hc⟩ := hx
  exact ⟨c,congrArg Subtype.val hc.symm⟩

end ProjectiveRigidity.Polygon
end

section
-- Port of Rigidity.PolygonRay

namespace ProjectiveRigidity.Polygon
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {I : Type*} {z : I → Space d} {r i j k l : I}

/-- The intersection of the line through r with an exposed vertex
or the relative interior of an exposed edge away from r. -/
structure Intercept (z : I → Space d) (r i j : I) where
  a : Space d
  support : Supports z i j a
  hi : i ≠ r
  hj : j ≠ r
  s : ℝ
  t : ℝ
  c : ℝ
  spos : 0 < s
  tpos : 0 < t
  total : s + t = 1
  point : s • z i + t • z j = c • z r

namespace Intercept
variable (D : Intercept z r i j) (E : Intercept z r k l)

theorem eval (x : Space d) :
    D.c * ⟪z r,x⟫ = D.s * ⟪z i,x⟫ + D.t * ⟪z j,x⟫ := by
  rw [← real_inner_smul_left,← D.point,inner_add_left,real_inner_smul_left,real_inner_smul_left]

theorem on : D.c * ⟪z r,D.a⟫ = 1 := by
  rw [D.eval,D.support.1,D.support.2.1,mul_one,mul_one,D.total]

theorem below : E.c * ⟪z r,D.a⟫ ≤ 1 := by
  rw [E.eval,← E.total]
  exact add_le_add (mul_le_of_le_one_right E.spos.le (D.support.le k))
    (mul_le_of_le_one_right E.tpos.le (D.support.le l))

theorem negative {v : Space d} (hr : Supports z r r v) : ⟪z r,D.a⟫ < 0 := by
  have hc : D.c < 1 := by
    have e := D.eval v
    rw [hr.1,mul_one] at e
    rw [e,← D.total]
    exact add_lt_add (mul_lt_of_lt_one_right D.spos (hr.2.2 i D.hi D.hi))
      (mul_lt_of_lt_one_right D.tpos (hr.2.2 j D.hj D.hj))
  by_contra! h
  have e := mul_le_mul_of_nonneg_right hc.le h
  rw [one_mul,D.on] at e
  exact (D.support.2.2 r D.hi.symm D.hj.symm).not_ge e

theorem scale_le {v : Space d} (hr : Supports z r r v) : D.c ≤ E.c := by
  by_contra! h
  have e := mul_lt_mul_of_neg_right h (D.negative hr)
  rw [D.on] at e
  exact e.not_ge (D.below E)

include D E in
/-- Any two such intersections have the same endpoints. -/
theorem endpoints {v : Space d} (hr : Supports z r r v) :
    (k = i ∨ k = j) ∧ (l = i ∨ l = j) := by
  have same := (D.scale_le E hr).antisymm (E.scale_le D hr)
  have e := D.on
  rw [same,E.eval] at e
  have hk := D.support.le k
  have hl := D.support.le l
  constructor
  · apply D.support.only
    refine hk.eq_or_lt.resolve_right fun h => ?_
    have lt := add_lt_add_of_lt_of_le (mul_lt_of_lt_one_right E.spos h)
      (mul_le_of_le_one_right E.tpos.le hl)
    rw [e,E.total] at lt
    exact lt_irrefl _ lt
  · apply D.support.only
    refine hl.eq_or_lt.resolve_right fun h => ?_
    have lt := add_lt_add_of_le_of_lt (mul_le_of_le_one_right E.spos.le hk)
      (mul_lt_of_lt_one_right E.tpos h)
    rw [e,E.total] at lt
    exact lt_irrefl _ lt

end Intercept

theorem crossing_coefficients (x y : ℝ) (h : x*y < 0) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s+t = 1 ∧ s*x + t*y = 0 := by
  have aux (a b : ℝ) (ha : 0 < a) (hb : b < 0) :
      ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s+t = 1 ∧ s*a + t*b = 0 := by
    have pos : 0 < a-b := by linarith
    refine ⟨-b/(a-b),a/(a-b),div_pos (neg_pos.mpr hb) pos,div_pos ha pos,?_,?_⟩
    · rw [← add_div,neg_add_eq_sub,div_self pos.ne']
    · ring
  rcases mul_neg_iff.mp h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact aux x y hx hy
  obtain ⟨s,t,hs,ht,e,m⟩ := aux y x hy hx
  exact ⟨t,s,ht,hs,(add_comm _ _).trans e,(add_comm _ _).trans m⟩

end ProjectiveRigidity.Polygon
end

section
-- Port of Rigidity.PolygonSign

namespace ProjectiveRigidity.Polygon
open Module
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {I : Type*} {J : I → Type*} [Fintype I] [∀ i, Fintype (J i)]
    {G : StressGraph I J} {z : I → Space d} (P : Polygon G z)
include P

/-- An affine function interpolating the data at the root and at both
endpoints of every opposite intersection. -/
theorem affine_fit (x : I → ℝ) (r : I) :
    ∃ (c : ℝ) (v : Space d), x r - c = ⟪z r,v⟫ ∧
      ∀ i j, Intercept z r i j → x i - c = ⟪z i,v⟫ ∧ x j - c = ⟪z j,v⟫ := by
  by_cases hit : ∃ i j, Nonempty (Intercept z r i j)
  · obtain ⟨i,j,⟨D⟩⟩ := hit
    obtain ⟨a,hr⟩ := P.vertex r
    obtain ⟨t,hi,hj⟩ := P.interpolate i j D.a D.support x
    have pos := sub_pos.mpr (D.support.2.2 r D.hi.symm D.hj.symm)
    let c := (x r - ⟪z r,t⟫)/(1 - ⟪z r,D.a⟫)
    have hc : c * (1 - ⟪z r,D.a⟫) = x r - ⟪z r,t⟫ := div_mul_cancel₀ _ pos.ne'
    have fit (k : I) (hk : k = i ∨ k = j) : x k - c = ⟪z k,t - c • D.a⟫ := by
      rw [inner_sub_right,real_inner_smul_right]
      rcases hk with rfl | rfl
      · rw [D.support.1,hi,mul_one]
      · rw [D.support.2.1,hj,mul_one]
    refine ⟨c,t - c • D.a,?_,fun k l E =>
      ⟨fit k (D.endpoints E hr).1,fit l (D.endpoints E hr).2⟩⟩
    rw [inner_sub_right,real_inner_smul_right]
    linarith
  exact ⟨x r,0,by simp,fun i j D => (hit ⟨i,j,⟨D⟩⟩).elim⟩

theorem nonpositive [Nonempty I] : G.Neg := by
  intro x hx
  obtain ⟨r⟩ := ‹Nonempty I›
  obtain ⟨p,hr,line⟩ := P.line r
  let l (i : I) := ⟪z i,p⟫
  obtain ⟨c,v,root,fit⟩ := P.affine_fit x r
  let y (i : I) := x i - c - ⟪z i,v⟫
  have zero (i : I) (hi : l i = 0) : y i = 0 := by
    apply sub_eq_zero.mpr
    by_cases ne : i = r
    · subst i; exact root
    obtain ⟨a,ha⟩ := P.vertex i
    change ⟪z i,p⟫ = 0 at hi
    obtain ⟨b,hb⟩ := line i i (1/2) (1/2) (by rw [hi]; ring)
    exact (fit i i ⟨a,ha,ne,ne,1/2,1/2,b,by norm_num,by norm_num,by norm_num,hb⟩).1
  have cross (i : I) (e : J i) (h : l i * l (G.dst i e) < 0) :
      y i = 0 ∧ y (G.dst i e) = 0 := by
    have hi : i ≠ r := fun eq => by simp [l,eq,hr] at h
    have hj : G.dst i e ≠ r := fun eq => by simp [l,eq,hr] at h
    obtain ⟨s,t,hs,ht,total,cut⟩ := crossing_coefficients _ _ h
    obtain ⟨b,hb⟩ := line i (G.dst i e) s t cut
    obtain ⟨a,ha⟩ := P.edge i e
    have eq := fit i _ ⟨a,ha,hi,hj,s,t,b,hs,ht,total,hb⟩
    exact ⟨sub_eq_zero.mpr eq.1,sub_eq_zero.mpr eq.2⟩
  have bound := G.sign_bound l y (P.equilibrium p) zero cross
  unfold y at bound
  rw [G.Q_kernel (fun i => x i - c) _ (P.equilibrium v),G.Q_shift,hx,mul_zero,sub_zero] at bound
  exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg c) G.total_pos.le)).trans bound

theorem equality [Nonempty I] (x y : I → ℝ) (hy : ∀ i, G.m i * y i = G.A x i) :
    G.Q x ≤ (∑ i, G.m i * y i ^ 2) ∧
    (G.Q x = (∑ i, G.m i * y i ^ 2) →
      ∃ (c : ℝ) (v : Space d), ∀ i, x i = c + ⟪z i,v⟫) := by
  obtain ⟨le,eq⟩ := G.defect_nonneg P.nonpositive x y hy
  refine ⟨le,fun h => ?_⟩
  obtain ⟨c,hc⟩ := eq h
  obtain ⟨v,hv⟩ := P.kernel _ hc
  exact ⟨c,v,fun i => by rw [← hv,add_sub_cancel]⟩

end ProjectiveRigidity.Polygon
end

section
-- Port of Rigidity.LinkGraph

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S : P.Face}

theorem site_strict (i : Link S) {T : P.Face} (le : S ≤ T) (hn : ¬ i.val ≤ T) :
    ⟪site i,point T - point S⟫ < 1 := by
  obtain ⟨v,hv,he⟩ := Set.not_subset.mp hn
  have ne : v ∉ S.val := fun h => he (le h)
  rw [site_pair,← ratio_step i hv ne (point_sub_mem le),ratio,div_lt_one (slack_pos ne),
    inner_sub_right,slack,sub_lt_sub_iff_right]
  exact below he

theorem site_vertex_support (i : Link S) :
    Supports site i i (point i.val - point S) := by
  have eq := site_on i le_rfl
  refine ⟨eq,eq,fun k ne _ => ?_⟩
  rw [site_pair,div_lt_one (height_pos k)]
  exact step_strict ne

variable [Fintype V]

theorem site_edge_support (i : Link S) (U : Link i.val) :
    Supports site i (other i U) (point U.val - point S) := by
  refine ⟨site_on i U.property.1,site_on _ (other_le i U),fun k hi hj => ?_⟩
  exact site_strict k (i.property.1.trans U.property.1) fun le =>
    (intermediate i U le).elim hi hj

def coeff (i : Link S) (U : Link i.val) :=
  height i * height (other i U) / sine i U

theorem coeff_pos (i : Link S) (U : Link i.val) : 0 < coeff i U :=
  div_pos (mul_pos (height_pos _) (height_pos _)) (sine_pos _ _)

@[simp] theorem coeff_back (i : Link S) (U : Link i.val) :
    coeff (other i U) (back i U) = coeff i U := by
  rw [coeff,other_back,sine_back,mul_comm]
  rfl

/-- Stress in the coordinates of the section, with the heights scaled to one. -/
def graph (hd : 2 ≤ dim S) : StressGraph (Link S) (fun i => Link i.val) where
  dst i U := other i U
  w i U := mass U.val * coeff i U
  m i := height i * H height i
  wpos i U := mul_pos (mass_pos _) (coeff_pos _ _)
  mpos i := mul_pos (height_pos i) (H_height_pos hd i)
  flip f := by
    have e := sum_reverse S (fun i U => mass U.val * coeff i U * f i (other i U))
    simpa only [back_val,coeff_back,other_back] using e.symm
  connected B st step i := by
    exact propagate hd (D := fun _ => True) (.inl (fun _ => trivial)) B
      (st.imp fun _ h => ⟨trivial,h⟩) (fun j _ hj U _ => step j hj U) i trivial

theorem graph_apply (hd : 2 ≤ dim S) (x : Link S → ℝ) (i : Link S) :
    (graph hd).A x i = height i * H (scale x) i := by
  change height i * H height i * x i + ∑ U : Link i.val,
    mass U.val * coeff i U * (x (other i U) - x i) = _
  unfold H form
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  unfold coeff cut scale
  ring

theorem graph_Q (hd : 2 ≤ dim S) (x : Link S → ℝ) :
    (graph hd).Q x = ∑ i, H (scale x) i * scale x i := by
  unfold StressGraph.Q
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [graph_apply]
  change _ = _ * (height i * x i)
  ring

theorem graph_mean (hd : 2 ≤ dim S) (x : Link S → ℝ) :
    (graph hd).mean x = ∑ i, H height i * scale x i := by
  unfold StressGraph.mean
  refine Finset.sum_congr rfl fun i _ => ?_
  change height i * H height i * x i = _ * (height i * x i)
  ring

theorem graph_equilibrium (hd : 2 ≤ dim S) (v : Space d) (i : Link S) :
    (graph hd).A (fun j => ⟪site j,v⟫) i = 0 := by
  rw [graph_apply,show scale (fun j : Link S => ⟪site j,v⟫) =
    (fun j => ⟪b j,v⟫) from funext (fun j => height_pair j v),H_eval,mul_zero]

theorem signature_of_graph (hd : 2 ≤ dim S) (neg : (graph hd).Neg)
    (ker : ∀ x, (∀ i, (graph hd).A x i = 0) → ∃ t : Space d, ∀ i, x i = ⟪site i,t⟫) :
    Signature S := by
  have := link_nonempty (show 0 < dim S by omega)
  intro x hz
  let f (i : Link S) := x i / height i
  have eq : scale f = x := funext fun i => mul_div_cancel₀ _ (height_pos i).ne'
  have mean : (graph hd).mean f = 0 := by rw [graph_mean,eq,hz]
  rw [← eq,← graph_Q hd]
  refine ⟨neg f mean,fun h => ?_⟩
  obtain ⟨t,ht⟩ := ker _ ((graph hd).radical neg f mean h)
  exact ⟨t,fun i => by rw [scale,ht,height_pair]⟩

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.LinkPolygon

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

theorem graph_polygon (hd : dim S = 2) : Polygon (graph hd.ge) site where
  degree i := by
    have e : dim i.val = 1 := by have := i.property.dim_eq; omega
    obtain ⟨U⟩ := link_nonempty (show 0 < dim i.val by omega)
    obtain ⟨V,ne⟩ := opposite_exists U
    refine ⟨U,V,ne.symm,?_⟩
    rw [one_dim_pair e U V ne]
    ext; simp
  distinct i u := other_ne i u
  reverse i u := ⟨back i u,other_back i u⟩
  vertex i := ⟨_,site_vertex_support i⟩
  edge i u := ⟨_,site_edge_support i u⟩
  planar := ⟨tangent S,hd.le,fun i => (tangent S).smul_mem _ (b_tan i)⟩
  equilibrium := graph_equilibrium hd.ge

/-- Two-dimensional base of the signature induction. -/
theorem signature_two (hd : dim S = 2) : Signature S := by
  have := link_nonempty (show 0 < dim S by omega)
  exact signature_of_graph hd.ge (graph_polygon hd).nonpositive (graph_polygon hd).kernel

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.LinkInduction

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

def quad (x : Link S → ℝ) := ∑ i, H x i * x i

theorem quad_sub (x y : Link S → ℝ) (c : ℝ) :
    quad (fun i => x i - c * y i) =
      quad x - 2 * c * (∑ i, H x i * y i) + c ^ 2 * quad y := by
  have eq (i : Link S) :
      H (fun i => x i - c * y i) i * (x i - c * y i) =
        H x i * x i - c * (H x i * y i) - c * (H y i * x i) + c ^ 2 * (H y i * y i) := by
    rw [H_sub,H_smul]
    ring
  simp only [quad,eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,H_symm y x]
  ring

theorem height_pair_cut (x : Link S → ℝ) (i : Link S) :
    (∑ U, H height U * cut i x U) = ((dim S : ℝ) - 2) * H x i := by
  rw [← H_cut_pair i x,H_symm (cut i x)]
  simp only [H_cut_height]

theorem cut_quad_height (i : Link S) :
    quad (cut i height) = ((dim S : ℝ) - 2) * H height i := H_cut_pair i height

theorem cut_centered (hd : 2 ≤ dim S) (x : Link S → ℝ) (i : Link S) :
    (∑ U, H height U *
      (cut i x U - H x i / H height i * cut i height U)) = 0 := by
  have pos := H_height_pos hd i
  simp only [mul_sub,Finset.sum_sub_distrib,mul_left_comm (H height _) (H x i / H height i),
    ← Finset.mul_sum,height_pair_cut]
  field_simp
  ring

theorem cut_bound (hd : 2 ≤ dim S) (x : Link S → ℝ) (i : Link S) (sig : Signature i.val) :
    quad (cut i x) ≤ ((dim S : ℝ) - 2) * ((H x i)^2 / H height i) := by
  have e := (sig _ (cut_centered hd x i)).1
  change quad _ ≤ 0 at e
  rw [quad_sub (cut i x) (cut i height),H_cut_pair,cut_quad_height] at e
  apply sub_nonpos.mp
  apply le_trans _ e
  apply le_of_eq
  have := H_height_pos hd i
  field_simp
  ring

def localSum (x : Link S → ℝ) := ∑ i, height i * quad (cut i x)

/-- A support assignment is linear on every rank-three interval. -/
def SectionLinear (x : Link S → ℝ) : Prop :=
  ∀ W : P.Face, S ≤ W → rank W = rank S + 3 →
    ∃ t : Space d, ∀ i : Link S, i.val ≤ W → x i = ⟪b i,t⟫

/-- Comparison of the local quadratic forms with the global form.
The extra term from a nonsimplicial two-face has a sign. -/
def Comparison (S : P.Face) : Prop :=
  ∀ x : Link S → ℝ, ((dim S : ℝ) - 2) * quad x ≤ localSum x ∧
    (((dim S : ℝ) - 2) * quad x = localSum x → SectionLinear x)

theorem graph_bochner (hd : 3 ≤ dim S) (ih : ∀ i : Link S, Signature i.val)
    (cmp : Comparison S) : (graph (show 2 ≤ dim S by omega)).Bochner := by
  intro f
  have d2 : 2 ≤ dim S := by omega
  have pos : 0 < (dim S : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (show 2 < dim S from hd))
  apply le_of_mul_le_mul_left _ pos
  rw [graph_Q,← quad,Finset.mul_sum]
  apply le_trans (cmp (scale f)).1
  unfold localSum
  refine Finset.sum_le_sum fun i _ => ?_
  apply (mul_le_mul_of_nonneg_left (cut_bound d2 (scale f) i (ih i)) (height_pos i).le).trans_eq
  rw [graph_apply]
  change _ = _ * ((_ : ℝ)^2 / (height i * H height i))
  have := height_pos i
  have := H_height_pos d2 i
  field_simp

theorem cut_kernel (hd : 3 ≤ dim S) (ih : ∀ i : Link S, Signature i.val)
    (cmp : Comparison S) (x : Link S → ℝ) (ker : ∀ i, H x i = 0) :
    SectionLinear x ∧ ∀ i : Link S, ∃ t : Space d, ∀ U, cut i x U = ⟪b U,t⟫ := by
  have z : ((dim S : ℝ) - 2) * quad x = 0 := by
    simp only [quad,ker,zero_mul,Finset.sum_const_zero,mul_zero]
  have np (i : Link S) : height i * quad (cut i x) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (height_pos i).le
    simpa only [ker,zero_pow (by decide : 2 ≠ 0),zero_div,mul_zero] using
      cut_bound (by omega) x i (ih i)
  have le : 0 ≤ localSum x := z ▸ (cmp x).1
  have eq : localSum x = 0 := le_antisymm (Finset.sum_nonpos (fun i _ => np i)) le
  refine ⟨(cmp x).2 (z.trans eq.symm),fun i => ?_⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => np j)).mp eq i (Finset.mem_univ _)
  exact (ih i (cut i x) (by rw [height_pair_cut,ker,mul_zero])).2
    ((mul_eq_zero.mp hi).resolve_left (height_pos i).ne')

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.LinkKernel

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

omit [Fintype V] in
theorem third_rank (i : Link S) (U : Link i.val) (W : Link U.val) :
    rank W.val = rank S + 3 := by rw [W.property.2,U.property.2,i.property.2]

theorem twice_cut (i : Link S) (U : Link i.val) (W : Link U.val)
    (x : Link S → ℝ) (t : Space d) (hi : x i = ⟪b i,t⟫)
    (hn : ∀ R : Link i.val, R.val ≤ W.val → x (other i R) = ⟪b (other i R),t⟫) :
    cut U (cut i x) W = ⟪b W,t⟫ := by
  have eq (R : Link i.val) (le : R.val ≤ W.val) : cut i x R = ⟪b R,t⟫ := by
    rw [cut,hi,hn R le,pair_upper]
  rw [cut,eq _ (other_le U W),eq _ W.property.1,pair_upper U W]

theorem star_rep (x : Link S → ℝ) (i : Link S)
    (ht : ∃ t : Space d, ∀ U, cut i x U = ⟪b U,t⟫) :
    ∃ t ∈ tangent S, x i = ⟪b i,t⟫ ∧
      ∀ U : Link i.val, x (other i U) = ⟪b (other i U),t⟫ := by
  obtain ⟨v,hv⟩ := ht
  obtain ⟨z,hz,t,ht,e⟩ := split_tangent (origin_le S) (show v ∈ tangent P.origin by simp)
  let y := t + (x i - ⟪b i,t⟫) • b i
  have hi : x i = ⟪b i,y⟫ := by
    unfold y
    rw [inner_add_right,real_inner_smul_right,b_unit,mul_one,add_sub_cancel]
  refine ⟨y,(tangent S).add_mem ht ((tangent S).smul_mem _ (b_tan i)),hi,fun U => ?_⟩
  have hu : cut i x U = ⟪b U,y⟫ := by
    unfold y
    rw [hv,e,inner_add_right,real_inner_comm z,perp hz.2 (upper_mem i U),zero_add,
      inner_add_right,real_inner_smul_right,real_inner_comm (b i),upper_orth,mul_zero,add_zero]
  rw [pair_other,← hi,← hu,cut,mul_div_cancel₀ _ (sine_pos i U).ne',add_sub_cancel]

theorem agree_across (x : Link S → ℝ) (sec : SectionLinear x)
    (t : Link S → Space d) (ht : ∀ i, t i ∈ tangent S)
    (hi : ∀ i, x i = ⟪b i,t i⟫)
    (hn : ∀ i (U : Link i.val), x (other i U) = ⟪b (other i U),t i⟫)
    (i : Link S) (U : Link i.val) : t i = t (other i U) := by
  let j := other i U
  have ij : ⟪b i,t i - t j⟫ = 0 := by
    have e := hn (other i U) (back i U)
    rw [other_back] at e
    rw [inner_sub_right,← hi,sub_eq_zero]
    exact e
  have jj : ⟪b j,t i - t j⟫ = 0 := by
    rw [inner_sub_right,← hi,sub_eq_zero]
    exact (hn i U).symm
  have htU : t i - t j ∈ tangent U.val := by
    have ht' := (step_tangent i ((tangent S).sub_mem (ht i) (ht j))).mpr ij
    apply (step_tangent U ht').mpr
    rw [pair_upper i U,ij,mul_zero,sub_zero]
    change ⟪b j,t i - t j⟫ / _ = _
    rw [jj,zero_div]
  apply sub_eq_zero.mp
  apply link_total htU
  intro W
  obtain ⟨y,hy⟩ := sec W.val (i.property.1.trans (U.property.1.trans W.property.1))
    (third_rank i U W)
  have both (k : Link S) (R : Link k.val) (T : Link R.val) (e : T.val = W.val) :
      ⟪b T,t k⟫ = ⟪b T,y⟫ := by
    rw [← twice_cut k R T x _ (hi k) (fun A _ => hn k A)]
    apply twice_cut
    · exact hy k (e ▸ R.property.1.trans T.property.1)
    · intro A le
      exact hy _ (e ▸ (other_le k A).trans le)
  rw [inner_sub_right,sub_eq_zero]
  exact (both i U W rfl).trans (both (other i U) (back i U) W rfl).symm

theorem kernel_linear (hd : 3 ≤ dim S) (ih : ∀ i : Link S, Signature i.val)
    (cmp : Comparison S) (x : Link S → ℝ) (ker : ∀ i, H x i = 0) :
    ∃ t : Space d, ∀ i, x i = ⟪b i,t⟫ := by
  obtain ⟨sec,low⟩ := cut_kernel hd ih cmp x ker
  choose t ht hi hn using fun i => star_rep x i (low i)
  obtain ⟨r⟩ := link_nonempty (show 0 < dim S by omega)
  have e (i : Link S) : t i = t r :=
    propagate (S := S) (by omega) (D := fun _ => True) (.inl (fun _ => trivial))
      (fun j => t j = t r) ⟨r,trivial,rfl⟩
      (fun j _ hj U _ => (agree_across x sec t ht hi hn j U).symm.trans hj) i trivial
  exact ⟨t r,fun i => (hi i).trans (congrArg (fun y => ⟪b i,y⟫) (e i))⟩

theorem signature_step (hd : 3 ≤ dim S) (ih : ∀ i : Link S, Signature i.val)
    (cmp : Comparison S) : Signature S := by
  have d2 : 2 ≤ dim S := by omega
  apply signature_of_graph d2 ((graph d2).neg_of_bochner (graph_bochner hd ih cmp))
  intro x ker
  have z (i : Link S) : H (scale x) i = 0 := by
    have e := ker i
    rw [graph_apply] at e
    exact (mul_eq_zero.mp e).resolve_left (height_pos i).ne'
  obtain ⟨t,ht⟩ := kernel_linear hd ih cmp _ z
  exact ⟨t,fun i => mul_left_cancel₀ (height_pos i).ne' ((ht i).trans (height_pair i t).symm)⟩

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.SectionFlags

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S : P.Face}

/-- The interval from S up to W has rank three. The intermediate
faces form a polygon with vertices of rank one and edges of rank two. -/
abbrev Third (S : P.Face) := {W : P.Face // S ≤ W ∧ rank W = rank S + 3}
abbrev Node (W : Third S) := {i : Link S // i.val ≤ W.val}
abbrev Side {W : Third S} (i : Node W) := {U : Link i.val.val // U.val ≤ W.val}

def thirdOf (i : Link S) (U : Link i.val) (T : Link U.val) : Third S :=
  ⟨T.val,i.property.1.trans (U.property.1.trans T.property.1),third_rank i U T⟩
def nodeOf (i : Link S) (U : Link i.val) (T : Link U.val) : Node (thirdOf i U T) :=
  ⟨i,U.property.1.trans T.property.1⟩
def sideOf (i : Link S) (U : Link i.val) (T : Link U.val) : Side (nodeOf i U T) :=
  ⟨U,T.property.1⟩

variable {W : Third S}

def peak {i : Node W} (e : Side i) : Link e.val.val :=
  ⟨W.val,e.property,by rw [W.property.2,e.val.property.2,i.val.property.2]⟩

theorem third_dim (W : Third S) : 3 ≤ dim S := by
  have := rank_dim S
  have := rank_dim W.val
  have := W.property.2
  omega

variable [Fintype V]

theorem node_nonempty (W : Third S) : Nonempty (Node W) := by
  have lt : S < W.val := lt_of_le_of_ne W.property.1 (fun h => by
    have := W.property.2; have hr := congrArg rank h; omega)
  obtain ⟨i,hi⟩ := link_below lt
  exact ⟨⟨i,hi⟩⟩

theorem side_nonempty (i : Node W) : Nonempty (Side i) := by
  have lt : i.val.val < W.val := lt_of_le_of_ne i.property (fun h => by
    have := i.val.property.2; rw [h,W.property.2] at this; omega)
  obtain ⟨U,hU⟩ := link_below lt
  exact ⟨⟨U,hU⟩⟩

variable (i : Node W) (e : Side i)

def across : Node W := ⟨other i.val e.val,(other_le i.val e.val).trans e.property⟩
def returning : Side (across i e) := ⟨back i.val e.val,e.property⟩
def turn : Side i := ⟨other e.val (peak e),other_le _ _⟩

theorem across_ne : across i e ≠ i := fun h => other_ne i.val e.val (congrArg Subtype.val h)
theorem turn_ne : turn i e ≠ e := fun h => other_ne e.val (peak e) (congrArg Subtype.val h)

@[simp] theorem across_return : across (across i e) (returning i e) = i :=
  Subtype.ext (other_back i.val e.val)

theorem side_pair : Finset.univ = {e,turn i e} := by
  ext u
  simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
  exact (intermediate e.val (peak e) u.property).imp (fun h => Subtype.ext h)
    (fun h => Subtype.ext h)

theorem section_connected (B : Node W → Prop) (st : ∃ i, B i)
    (step : ∀ i, B i → ∀ e : Side i, B (across i e)) (k : Node W) : B k := by
  obtain ⟨r,hr⟩ := st
  let D (T : P.Face) := T ≤ W.val
  let C (j : Link S) := ∃ h : D j.val, B ⟨j,h⟩
  have reg : Region D := .inr ⟨W.val,fun _ => Iff.rfl⟩
  have start : ∃ j, D j.val ∧ C j := ⟨r.val,r.property,r.property,hr⟩
  have next (j : Link S) (_ : D j.val) (hj : C j) (U : Link j.val) (hU : D U.val) :
      C (other j U) := by
    obtain ⟨h,hj⟩ := hj
    exact ⟨(other_le j U).trans hU,step ⟨j,h⟩ hj ⟨U,hU⟩⟩
  obtain ⟨_,hk⟩ := propagate (le_trans (by decide : 2 ≤ 3) (third_dim W)) reg C start next
    k.val k.property
  exact hk

abbrev Darts (W : Third S) := Σ i : Node W, Side i
def reverseDart (a : Darts W) : Darts W := ⟨across a.1 a.2,returning a.1 a.2⟩

omit [Fintype V] in
theorem dart_ext {a b : Darts W} (h : a.1 = b.1) (e : a.2.val.val = b.2.val.val) : a = b := by
  obtain ⟨i,U⟩ := a
  obtain ⟨j,R⟩ := b
  change i = j at h
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext (Subtype.ext e))

theorem reverseDart_involutive : Function.Involutive (reverseDart (W := W)) := by
  rintro ⟨i,u⟩
  exact dart_ext (across_return i u) rfl

theorem sum_darts {A : Type*} [AddCommMonoid A] (W : Third S)
    (f : ∀ i : Node W, Side i → A) :
    (∑ i, ∑ e, f (across i e) (returning i e)) = ∑ i, ∑ e, f i e := by
  have eq := Equiv.sum_comp (reverseDart_involutive (W := W)).toPerm
    (fun a : Darts W => f a.1 a.2)
  simp only [Fintype.sum_sigma] at eq
  exact eq


abbrev Chains (S : P.Face) := Σ i : Link S, Σ U : Link i.val, Link U.val

def regroup (S : P.Face) : Chains S ≃ Σ W : Third S, Darts W where
  toFun a := ⟨thirdOf a.1 a.2.1 a.2.2,nodeOf a.1 a.2.1 a.2.2,sideOf a.1 a.2.1 a.2.2⟩
  invFun a := ⟨a.2.1.val,a.2.2.val,peak a.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_sections {A : Type*} [AddCommMonoid A] (S : P.Face)
    (f : ∀ i : Link S, ∀ U : Link i.val, Link U.val → A) :
    (∑ i, ∑ U, ∑ T, f i U T) =
      ∑ W : Third S, ∑ i : Node W, ∑ e : Side i, f i.val e.val (peak e) := by
  have eq := Equiv.sum_comp (regroup S).symm (fun a : Chains S => f a.1 a.2.1 a.2.2)
  simp only [Fintype.sum_sigma] at eq
  exact eq.symm

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.SectionCenter

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S : P.Face} {W : Third S}

def tip (W : Third S) := point W.val - point S

theorem node_site (i : Node W) : site i.val ∈ sectionSpace S W.val :=
  (sectionSpace S W.val).smul_mem _ ⟨b_tan i.val,flat_mono i.property (b_flat i.val)⟩

theorem peak_mem {i : Node W} (e : Side i) : b (peak e) ∈ sectionSpace S W.val :=
  ⟨tangent_anti (i.val.property.1.trans e.val.property.1) (b_tan _),b_flat (peak e)⟩

theorem peak_orth {i : Node W} (e : Side i) :
    ⟪b i.val,b (peak e)⟫ = 0 :=
  perp (flat_mono e.val.property.1 (b_flat i.val)) (b_tan _)

theorem peak_pos {i : Node W} (e : Side i) (j : Node W) (hn : ¬ j.val.val ≤ e.val.val) :
    0 < ⟪site j.val,b (peak e)⟫ := by
  obtain ⟨v,hv,he⟩ := Set.not_subset.mp hn
  have ep := ratio_step (peak e) (j.property hv) he (b_tan (peak e))
  rw [b_unit,ratio] at ep
  have h := (div_eq_iff (slack_pos he).ne').mp ep
  have nz : v ∉ S.val := fun a => he (e.val.property.1 (i.val.property.1 a))
  rw [site_pair,← ratio_step j.val hv nz (peak_mem e).1,ratio,h]
  exact div_pos (mul_pos (one_div_pos.mpr (height_pos _)) (slack_pos he)) (slack_pos nz)

theorem peak_nn {i : Node W} (e : Side i) (j : Node W) :
    0 ≤ ⟪site j.val,b (peak e)⟫ := by
  by_cases le : j.val.val ≤ e.val.val
  · rw [site_pair,perp (flat_mono le (b_flat _)) (b_tan (peak e)),zero_div]
  exact (peak_pos e j le).le

variable [Fintype V]

theorem outside_edge {i : Node W} (e : Side i) :
    ∃ j : Node W, ¬ j.val.val ≤ e.val.val := by
  by_contra! h
  apply b_ne (peak e)
  apply section_total W.property.1 (peak_mem e)
  intro j hj
  exact perp (flat_mono (h ⟨j,hj⟩) (b_flat j)) (b_tan (peak e))

/-- The arithmetic mean of the vertices of the two-dimensional section. -/
def mid (W : Third S) :=
  (Fintype.card (Node W) : ℝ)⁻¹ • ∑ i : Node W, site i.val

def relative (i : Node W) := site i.val - mid W
def delta {i : Node W} (e : Side i) := ⟪mid W,b (peak e)⟫

theorem node_count (W : Third S) : 0 < (Fintype.card (Node W) : ℝ) := by
  have := node_nonempty W
  exact_mod_cast Fintype.card_pos

theorem delta_pos {i : Node W} (e : Side i) : 0 < delta e := by
  obtain ⟨j,hj⟩ := outside_edge e
  rw [delta,mid,real_inner_smul_left,sum_inner]
  exact mul_pos (inv_pos.mpr (node_count W))
    (Finset.sum_pos' (fun k _ => peak_nn e k) ⟨j,Finset.mem_univ _,peak_pos e j hj⟩)

theorem mid_mem (W : Third S) : mid W ∈ sectionSpace S W.val :=
  (sectionSpace S W.val).smul_mem _ (Submodule.sum_mem _ (fun i _ => node_site i))

omit [Fintype V] in
theorem site_tip (i : Node W) : ⟪site i.val,tip W⟫ = 1 := site_on i.val i.property

theorem mid_tip (W : Third S) : ⟪mid W,tip W⟫ = 1 := by
  rw [mid,real_inner_smul_left,sum_inner]
  simp only [site_tip,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    inv_mul_cancel₀ (node_count W).ne']

theorem relative_tip (i : Node W) : ⟪relative i,tip W⟫ = 0 := by
  rw [relative,inner_sub_left,site_tip,mid_tip,sub_self]

theorem mid_below (a : Space d) (le : ∀ i : Node W, ⟪site i.val,a⟫ ≤ 1)
    (lt : ∃ i : Node W, ⟪site i.val,a⟫ < 1) : ⟪mid W,a⟫ < 1 := by
  obtain ⟨j,hj⟩ := lt
  rw [mid,real_inner_smul_left,sum_inner,← div_eq_inv_mul,div_lt_one (node_count W)]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using
    Finset.sum_lt_sum (s := Finset.univ) (fun k _ => le k) ⟨j,Finset.mem_univ _,hj⟩

theorem relative_support (i j : Node W) (a : Space d) (ha : Supports site i.val j.val a)
    (hk : ∃ k : Node W, k ≠ i ∧ k ≠ j) : ∃ t, Supports relative i j t := by
  obtain ⟨k,hi,hj⟩ := hk
  have lt := mid_below (W := W) a (fun m => ha.le m.val)
    ⟨k,ha.2.2 _ (fun e => hi (Subtype.ext e)) (fun e => hj (Subtype.ext e))⟩
  let t := (1 - ⟪mid W,a⟫)⁻¹ • a
  have eq (m : Node W) : ⟪relative m,t⟫ =
      (⟪site m.val,a⟫ - ⟪mid W,a⟫) / (1 - ⟪mid W,a⟫) := by
    unfold relative t
    rw [real_inner_smul_right,inner_sub_left,div_eq_inv_mul]
  have pos := sub_pos.mpr lt
  refine ⟨t,?_,?_,fun m mi mj => ?_⟩
  · rw [eq,ha.1,div_self pos.ne']
  · rw [eq,ha.2.1,div_self pos.ne']
  · rw [eq,div_lt_one pos,sub_lt_sub_iff_right]
    exact ha.2.2 _ (fun e => mi (Subtype.ext e)) (fun e => mj (Subtype.ext e))


theorem relative_vertex (i : Node W) : ∃ t, Supports relative i i t := by
  obtain ⟨e⟩ := side_nonempty i
  exact relative_support _ _ _ (site_vertex_support i.val)
    ⟨across i e,across_ne i e,across_ne i e⟩

theorem relative_edge (i : Node W) (e : Side i) :
    ∃ t, Supports relative i (across i e) t := by
  obtain ⟨k,hk⟩ := outside_edge e
  refine relative_support i (across i e) _ (site_edge_support i.val e.val) ?_
  refine ⟨k,fun h => hk ?_,fun h => hk ?_⟩
  · rw [h]; exact e.val.property.1
  · rw [h]; exact other_le i.val e.val

theorem relative_plane (W : Third S) :
    ∃ L : Submodule ℝ (Space d), finrank ℝ L ≤ 2 ∧ ∀ i : Node W, relative i ∈ L := by
  let L := sectionSpace S W.val
  let f : Dual ℝ L := (innerₗ _ (tip W)).comp L.subtype
  have fe (x : L) : f x = ⟪x.val,tip W⟫ := real_inner_comm x.val (tip W)
  have nz : f ≠ 0 := by
    intro h
    have e := fe ⟨mid W,mid_mem W⟩
    rw [h,LinearMap.zero_apply] at e
    exact zero_ne_one (e.trans (mid_tip W))
  have rk := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  have dim3 : finrank ℝ L = 3 :=
    Nat.add_left_cancel ((section_rank W.property.1).trans W.property.2)
  refine ⟨f.ker.map L.subtype,?_,fun i => ?_⟩
  · exact (Submodule.finrank_map_le _ _).trans (by omega)
  · let r : L := ⟨relative i,L.sub_mem (node_site i) (mid_mem W)⟩
    refine ⟨r,?_,rfl⟩
    change f r = 0
    rw [fe]
    exact relative_tip i

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.SectionFrame

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S : P.Face} {W : Third S}

variable (i : Node W) (e : Side i)

theorem three_frame {x : Space d} (hx : x ∈ sectionSpace S W.val) :
    x = ⟪b i.val,x⟫ • b i.val + ⟪b e.val,x⟫ • b e.val + ⟪b (peak e),x⟫ • b (peak e) := by
  have mem : x - ⟪b i.val,x⟫ • b i.val ∈ sectionSpace i.val.val W.val :=
    ⟨remove_normal i.val hx.1,(flat W.val).sub_mem hx.2
      ((flat W.val).smul_mem _ (flat_mono i.property (b_flat i.val)))⟩
  have eu : ⟪b e.val,b i.val⟫ = 0 := by rw [real_inner_comm,upper_orth]
  have ew : ⟪b (peak e),b i.val⟫ = 0 := by rw [real_inner_comm,peak_orth e]
  have eq := expand_two e.val (peak e) mem
  rw [inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    eu,ew,mul_zero,sub_zero,sub_zero] at eq
  rw [add_assoc,← eq,add_sub_cancel]

variable [Fintype V]

theorem mid_frame (x : Space d) :
    ⟪mid W,x⟫ = ⟪b i.val,mid W⟫ * ⟪b i.val,x⟫ +
      ⟪b e.val,mid W⟫ * ⟪b e.val,x⟫ + delta e * ⟪b (peak e),x⟫ := by
  conv_lhs => lhs; rw [three_frame i e (mid_mem W)]
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_comm (mid W) (b (peak e))]
  rfl

theorem delta_turn :
    delta (turn i e) = sine e.val (peak e) * ⟪b e.val,mid W⟫ -
      cosine e.val (peak e) * delta e := by
  change ⟪mid W,b (back e.val (peak e))⟫ = _
  rw [real_inner_comm,pair_back e.val (peak e),pair_other e.val (peak e),
    delta,real_inner_comm (b (peak e)) (mid W),div_eq_iff (sine_pos e.val (peak e)).ne']
  have eq := congrArg (fun c : ℝ => c * ⟪b e.val,mid W⟫) (sine_cosine e.val (peak e))
  nlinarith only [eq]

theorem turn_pair (x : Space d) (hi : ⟪b i.val,x⟫ = 0) :
    delta (turn i e) * ⟪b e.val,x⟫ + delta e * ⟪b (turn i e).val,x⟫ =
      sine e.val (peak e) * ⟪mid W,x⟫ := by
  change _ + delta e * ⟪b (other e.val (peak e)),x⟫ = _
  rw [delta_turn,pair_other,mid_frame i e x,hi]
  ring

/-- Only the last coordinate can disagree between two local linear
representatives that agree at the ends of the edge. -/
theorem mid_difference (x y : Space d) (hi : ⟪b i.val,x⟫ = ⟪b i.val,y⟫)
    (hj : ⟪b (across i e).val,x⟫ = ⟪b (across i e).val,y⟫) :
    ⟪mid W,x⟫ - ⟪mid W,y⟫ = delta e * (⟪b (peak e),x⟫ - ⟪b (peak e),y⟫) := by
  have eq : ⟪b e.val,x⟫ = ⟪b e.val,y⟫ := by
    change ⟪b (other i.val e.val),x⟫ = ⟪b (other i.val e.val),y⟫ at hj
    rw [pair_upper i.val e.val x,pair_upper i.val e.val y,hi,hj]
  rw [mid_frame i e x,mid_frame i e y,hi,eq]
  ring

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.SectionGraph

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S : P.Face} {W : Third S}

variable [Fintype V] (i : Node W) (e : Side i)

def firstSide := Classical.choice (side_nonempty i)
def sideWeight := coeff i.val e.val / delta e
def vertexWeight :=
  height i.val * sine e.val (peak e) / (delta e * delta (turn i e))

theorem sideWeight_pos : 0 < sideWeight i e := div_pos (coeff_pos _ _) (delta_pos _)
theorem vertexWeight_pos : 0 < vertexWeight i e :=
  div_pos (mul_pos (height_pos _) (sine_pos _ _)) (mul_pos (delta_pos _) (delta_pos _))

@[simp] theorem sideWeight_reverse :
    sideWeight (across i e) (returning i e) = sideWeight i e := by
  change coeff (other i.val e.val) (back i.val e.val) / delta e = _
  rw [coeff_back]; rfl

/-- The equilibrium form of the section, in coordinates centered at its
vertex average. -/
def sectionGraph (W : Third S) : StressGraph (Node W) Side where
  dst i e := across i e
  w i e := sideWeight i e
  m i := vertexWeight i (firstSide i)
  wpos i e := sideWeight_pos i e
  mpos i := vertexWeight_pos i _
  flip f := by
    have eq := sum_darts W (fun j u => sideWeight j u * f j (across j u))
    simpa only [sideWeight_reverse,across_return] using eq.symm
  connected := section_connected

theorem sideWeight_pair (x : Space d) (hi : ⟪b i.val,x⟫ = 0) :
    sideWeight i e * (⟪relative (across i e),x⟫ - ⟪relative i,x⟫) =
      height i.val * ⟪b e.val,x⟫ / delta e := by
  rw [relative,relative,inner_sub_left,inner_sub_left,sub_sub_sub_cancel_right,
    site_pair,site_pair,hi,zero_div,sub_zero]
  change sideWeight i e * (⟪b (other i.val e.val),x⟫ / height (other i.val e.val)) = _
  rw [pair_other,hi,mul_zero,zero_add,sideWeight,coeff]
  have hs := sine_pos i.val e.val
  have hh := height_pos (other i.val e.val)
  have he := delta_pos e
  field_simp

theorem section_orthogonal (x : Space d) (hi : ⟪b i.val,x⟫ = 0) :
    (sectionGraph W).A (fun k => ⟪relative k,x⟫) i = 0 := by
  let a := firstSide i
  change vertexWeight i a * ⟪relative i,x⟫ +
    ∑ u : Side i, sideWeight i u * (⟪relative (across i u),x⟫ - ⟪relative i,x⟫) = 0
  rw [side_pair i a,Finset.sum_pair (turn_ne i a).symm,sideWeight_pair i a x hi,
    sideWeight_pair i (turn i a) x hi,relative,inner_sub_left,site_pair,hi,zero_div,
    zero_sub,vertexWeight]
  have h₁ := delta_pos a
  have h₂ := delta_pos (turn i a)
  have h₃ := height_pos i.val
  have eq := turn_pair i a x hi
  field_simp
  rw [eq]
  ring

theorem section_equilibrium (x : Space d) (i : Node W) :
    (sectionGraph W).A (fun k => ⟪relative k,x⟫) i = 0 := by
  let y := x - (⟪b i.val,x⟫ / height i.val) • tip W
  have hi : ⟪b i.val,y⟫ = 0 := by
    unfold y tip
    rw [inner_sub_right,real_inner_smul_right,height_at i.val i.property,
      div_mul_cancel₀ _ (height_pos i.val).ne',sub_self]
  have eq (k : Node W) : ⟪relative k,y⟫ = ⟪relative k,x⟫ := by
    unfold y
    rw [inner_sub_right,real_inner_smul_right,relative_tip,mul_zero,sub_zero]
  simpa only [eq] using section_orthogonal i y hi

theorem section_polygon (W : Third S) : Polygon (sectionGraph W) relative where
  degree i := by
    let a := firstSide i
    refine ⟨a,turn i a,(turn_ne i a).symm,?_⟩
    rw [side_pair i a]
    ext; simp
  distinct i u := across_ne i u
  reverse i u := ⟨returning i u,across_return i u⟩
  vertex := relative_vertex
  edge := relative_edge
  planar := relative_plane W
  equilibrium := section_equilibrium

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.SectionInterpolation

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S : P.Face} {W : Third S}

variable [Fintype V] (x : Link S → ℝ) (i : Node W)

/-- Interpolation on the three vertices consisting of i and its two
neighbors in the section. -/
theorem section_interpolate :
    ∃ v : Space d, ⟪b i.val,v⟫ = x i.val ∧ ∀ e : Side i,
      ⟪b (across i e).val,v⟫ = x (across i e).val := by
  let a := firstSide i
  let v := x i.val • b i.val + cut i.val x a.val • b a.val +
    cut a.val (cut i.val x) (peak a) • b (peak a)
  have hi : ⟪b i.val,v⟫ = x i.val := by
    unfold v
    rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,b_unit,upper_orth,peak_orth a]
    ring
  have ha : ⟪b a.val,v⟫ = cut i.val x a.val := by
    unfold v
    rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,b_unit,upper_orth,real_inner_comm (b i.val),upper_orth]
    ring
  have hw : ⟪b (peak a),v⟫ = cut a.val (cut i.val x) (peak a) := by
    unfold v
    rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_smul_right,b_unit,real_inner_comm (b i.val),peak_orth a,
      real_inner_comm (b a.val),upper_orth]
    ring
  have eq (e : Side i) : ⟪b e.val,v⟫ = cut i.val x e.val := by
    rcases intermediate a.val (peak a) e.property with h | h
    · rw [h,ha]
    · rw [h,pair_other,ha,hw]
      conv_lhs => rhs; rhs; rw [cut]
      rw [mul_div_cancel₀ _ (sine_pos a.val (peak a)).ne',add_sub_cancel]
  refine ⟨v,hi,fun e => ?_⟩
  change ⟪b (other i.val e.val),v⟫ = x (other i.val e.val)
  rw [pair_other,hi,eq,cut,mul_div_cancel₀ _ (sine_pos i.val e.val).ne',add_sub_cancel]

def localVector := (section_interpolate x i).choose
def value := x i.val / height i.val
def intercept := ⟪mid W,localVector x i⟫
def lastCoord (e : Side i) := cut e.val (cut i.val x) (peak e)

theorem localVector_self : ⟪b i.val,localVector x i⟫ = x i.val :=
  (section_interpolate x i).choose_spec.1

theorem localVector_next (e : Side i) :
    ⟪b (across i e).val,localVector x i⟫ = x (across i e).val :=
  (section_interpolate x i).choose_spec.2 e

theorem localVector_last (e : Side i) : ⟪b (peak e),localVector x i⟫ = lastCoord x i e := by
  symm
  exact twice_cut i.val e.val (peak e) x _ (localVector_self x i).symm
    (fun U le => (localVector_next x i ⟨U,le⟩).symm)

theorem intercept_difference (e : Side i) :
    intercept x i - intercept x (across i e) =
      delta e * (lastCoord x i e - lastCoord x (across i e) (returning i e)) := by
  have rev := localVector_next x (across i e) (returning i e)
  rw [across_return] at rev
  unfold intercept
  rw [mid_difference i e _ _ ((localVector_self x i).trans rev.symm)
    ((localVector_next x i e).trans (localVector_self x (across i e)).symm),
    localVector_last x i e]
  rw [← localVector_last x (across i e) (returning i e)]
  rfl

theorem relative_self : ⟪relative i,localVector x i⟫ = value x i - intercept x i := by
  rw [relative,inner_sub_left,site_pair,localVector_self]
  rfl

theorem relative_next (e : Side i) :
    ⟪relative (across i e),localVector x i⟫ = value x (across i e) - intercept x i := by
  rw [relative,inner_sub_left,site_pair,localVector_next]
  rfl

theorem intercept_action :
    (sectionGraph W).m i * intercept x i = (sectionGraph W).A (value x) i := by
  have eq := section_equilibrium (localVector x i) i
  rw [StressGraph.A,relative_self] at eq
  have row : (∑ e : Side i, sideWeight i e *
      (⟪relative (across i e),localVector x i⟫ - (value x i - intercept x i))) =
      ∑ e : Side i, sideWeight i e * (value x (across i e) - value x i) := by
    simp only [relative_next,sub_sub_sub_cancel_right]
  change (sectionGraph W).m i * _ + (∑ e : Side i, sideWeight i e *
      (⟪relative (across i e),localVector x i⟫ - (value x i - intercept x i))) = 0 at eq
  rw [row,mul_sub] at eq
  change _ = (sectionGraph W).m i * value x i +
      ∑ e : Side i, sideWeight i e * (value x (across i e) - value x i)
  linarith

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.SectionDefect

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable {S : P.Face} {W : Third S}

variable [Fintype V] (x : Link S → ℝ)

def sectionDefect (W : Third S) :=
  ∑ i : Node W, ∑ e : Side i, coeff i.val e.val *
    (value x (across i e) - value x i) * lastCoord x i e

theorem coeff_reverse (i : Node W) (e : Side i) :
    coeff (across i e).val (returning i e).val = coeff i.val e.val :=
  coeff_back i.val e.val

theorem defect_exchange (W : Third S) :
    sectionDefect x W = ∑ i : Node W, ∑ e : Side i,
      sideWeight i e * (value x (across i e) - value x i) * intercept x i := by
  let d (i : Node W) (e : Side i) :=
    coeff i.val e.val * (value x (across i e) - value x i) * lastCoord x i e -
    sideWeight i e * (value x (across i e) - value x i) * intercept x i
  have anti (i : Node W) (e : Side i) : d (across i e) (returning i e) = -d i e := by
    unfold d
    rw [across_return,coeff_reverse,sideWeight_reverse]
    have eq : sideWeight i e * (intercept x i - intercept x (across i e)) =
        coeff i.val e.val * (lastCoord x i e - lastCoord x (across i e) (returning i e)) := by
      rw [intercept_difference,sideWeight,← mul_assoc,div_mul_cancel₀ _ (delta_pos e).ne']
    have h := congrArg (fun t => (value x (across i e) - value x i) * t) eq
    linarith only [h]
  have e := sum_darts W d
  simp only [anti,Finset.sum_neg_distrib] at e
  have zero : ∑ i, ∑ u, d i u = 0 := by linarith
  simpa only [d,Finset.sum_sub_distrib,sub_eq_zero,sectionDefect] using zero

theorem defect_identity (W : Third S) :
    sectionDefect x W =
      (∑ i, (sectionGraph W).m i * (intercept x i)^2) - (sectionGraph W).Q (value x) := by
  rw [defect_exchange,StressGraph.Q,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul,← intercept_action]
  have e := intercept_action x i
  change _ = (sectionGraph W).m i * value x i +
      ∑ u : Side i, sideWeight i u * (value x (across i u) - value x i) at e
  rw [eq_sub_of_add_eq' e.symm]
  ring

theorem section_sign (W : Third S) : 0 ≤ sectionDefect x W ∧
    (sectionDefect x W = 0 → ∃ t : Space d,
      ∀ i : Link S, i.val ≤ W.val → x i = ⟪b i,t⟫) := by
  have := node_nonempty W
  obtain ⟨le,eq⟩ := (section_polygon W).equality (value x) (intercept x) (intercept_action x)
  rw [defect_identity]
  refine ⟨sub_nonneg.mpr le, fun h => ?_⟩
  obtain ⟨c,v,hv⟩ := eq (sub_eq_zero.mp h).symm
  refine ⟨v + (c - ⟪mid W,v⟫) • tip W,fun i hi => ?_⟩
  let j : Node W := ⟨i,hi⟩
  have e := hv j
  rw [relative,inner_sub_left] at e
  have same : ⟪site j.val,v + (c - ⟪mid W,v⟫) • tip W⟫ = value x j := by
    rw [inner_add_right,real_inner_smul_right,site_tip,e]
    ring
  change x j.val = ⟪b j.val,_⟫
  rw [← height_pair,same,value,mul_div_cancel₀ _ (height_pos j.val).ne']

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.PolarComparison

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical
variable {d : ℕ} {V : Type*} {P : Polytope d V}

variable [Fintype V] {S : P.Face}

def flux (x : Link S → ℝ) (i : Link S) (U : Link i.val) :=
  height i * cut i x U - x i * cut i height U

theorem flux_eq (x : Link S → ℝ) {W : Third S} (i : Node W) (e : Side i) :
    flux x i.val e.val =
      coeff i.val e.val * (value x (across i e) - value x i) := by
  change _ = coeff i.val e.val * (x (other i.val e.val) / height (other i.val e.val)
    - x i.val / height i.val)
  unfold flux coeff cut
  have hi := height_pos i.val
  have hj := height_pos (other i.val e.val)
  have s := sine_pos i.val e.val
  field_simp
  ring

theorem local_defect (x : Link S → ℝ) (i : Link S) :
    height i * quad (cut i x) - ((dim S : ℝ) - 2) * (H x i * x i) =
      ∑ U : Link i.val, ∑ T : Link U.val,
        mass T.val * (flux x i U * cut U (cut i x) T) := by
  rw [← mul_assoc,← H_cut_pair i x,quad,Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun U _ => ?_
  change height i * (form mass (cut i x) U * _) - form mass (cut i x) U * _ * _ = _
  rw [form,Finset.sum_mul,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  unfold flux
  ring

/-- The discrepancy between the global and restricted quadratic forms is
a sum of polygon discrepancies, weighted by positive lower-face masses. -/
theorem comparison_identity (x : Link S → ℝ) :
    localSum x - ((dim S : ℝ) - 2) * quad x =
      ∑ W : Third S, mass W.val * sectionDefect x W := by
  rw [localSum,quad,Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [local_defect]
  rw [sum_sections S (fun i U T => mass T.val * (flux x i U * cut U (cut i x) T))]
  refine Finset.sum_congr rfl fun W _ => ?_
  rw [sectionDefect,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [flux_eq x i e]
  rfl

theorem comparison (S : P.Face) : Comparison S := by
  intro x
  have pos (W : Third S) : 0 ≤ mass W.val * sectionDefect x W :=
    mul_nonneg (mass_pos _).le (section_sign x W).1
  refine ⟨sub_nonneg.mp ((comparison_identity x).symm ▸
    Finset.sum_nonneg (s := Finset.univ) (fun W _ => pos W)),fun h => ?_⟩
  have z := comparison_identity x
  rw [h,sub_self] at z
  intro T le rank
  let W : Third S := ⟨T,le,rank⟩
  have hW := (Finset.sum_eq_zero_iff_of_nonneg (fun R _ => pos R)).mp z.symm W
    (Finset.mem_univ _)
  exact (section_sign x W).2 ((mul_eq_zero.mp hW).resolve_left (mass_pos _).ne')

/-- Polar signature for all face links of dimension at least two,
including the exact nullspace in the nonsimplicial case. -/
theorem polar_signature (S : P.Face) (hd : 2 ≤ dim S) : Signature S := by
  induction S using (measure (dim (P := P))).wf.induction with
  | h S ih =>
    rcases hd.eq_or_lt with e | lt
    · exact signature_two e.symm
    exact signature_step lt (fun i => ih i.val (dim_lt i.property.lt)
      (by have := i.property.dim_eq; omega)) (comparison S)

end ProjectiveRigidity.Polytope
end

section
-- Port of Rigidity.Main

namespace ProjectiveRigidity
open Set MvPolynomial
open scoped Topology

namespace Framework
variable {d : ℕ} {V F : Type*} [Fintype V] [Fintype F] (P : Framework d V F)

/-- The orbit assertion of Theorems 1.1 and 1.2, for arbitrary finite
label types. The stress and its signature are constructed from the realization. -/
theorem generic_orbit (hd : 3 ≤ d) (h : P.ConvexRealization) : P.GenericOrbitRigidity := by
  apply P.generic_of_signature hd h
  apply Polytope.polar_signature
  rw [Polytope.dim_origin]
  omega

/-- On the principal open set every motion, including the facet-normal
velocities, comes from an infinitesimal Euclidean motion. -/
theorem generic_euclidean (hd : 3 ≤ d) (h : P.ConvexRealization) :
    ∃ p : MvPolynomial (Fin (d+1) × Fin (d+1)) ℝ, p ≠ 0 ∧
      ∀ g : HomMatrix d, P.Admissible g → eval (fun ij => g ij.1 ij.2) p ≠ 0 →
        Function.Surjective (P.projectiveImage g).rigidMotion := by
  obtain ⟨p,hp,rigid⟩ := P.generic_orbit hd h
  exact ⟨p,hp,fun g hg he =>
    ((P.projectiveImage g).nullity_iff_rigid (P.image_convex h hg)).mp (rigid g hg he)⟩

/-- Rigid images can simultaneously approximate the identity transformation
and the given realization in its vertex and unit-normal coordinates. -/
theorem rigid_images_near (hd : 3 ≤ d) (h : P.ConvexRealization)
    (U : Set (HomMatrix d)) (hU : IsOpen U) (h1 : (1 : HomMatrix d) ∈ U)
    (B : Set (Coordinates d V F → ℝ)) (hB : IsOpen B) (hP : P.coordinates ∈ B) :
    ∃ g ∈ U, P.Admissible g ∧ (P.projectiveImage g).coordinates ∈ B ∧
      (P.projectiveImage g).ConvexRealization ∧
      (P.projectiveImage g).nullity = (d+1).choose 2 := by
  have mem : (P.projectiveImage 1).coordinates ∈ B := by rw [P.image_identity h]; exact hP
  obtain ⟨W,hw,ho,one⟩ := mem_nhds_iff.mp
    ((P.image_continuousAt h).preimage_mem_nhds (hB.mem_nhds mem))
  obtain ⟨g,hg,ha,hr⟩ := P.orbitRigidNearIdentity (P.generic_orbit hd h)
    (U ∩ W) (hU.inter ho) ⟨h1,one⟩
  exact ⟨g,hg.1,ha,hw hg.2,P.image_convex h ha,hr⟩

end Framework
end ProjectiveRigidity
end

namespace OMA.Mo232258

open Set
open OMA.S_mo_232258
open scoped BigOperators Topology

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Vertices (S : Set E) := extremePoints ℝ (convexHull ℝ S)
abbrev Edge (S : Set E) := (edgeGraph S).edgeSet

noncomputable def edgeLengths {S T : Set E} (g : edgeGraph S ≃g edgeGraph T)
    (p : Edge S) : ℝ :=
  Sym2.lift ⟨fun u v => dist (g u : E) (g v : E), fun u v => dist_comm (g u : E) (g v : E)⟩ p.val

theorem finite_vertices {S : Set E} (hS : S.Finite) : (Vertices S).Finite :=
  hS.subset extremePoints_convexHull_subset

theorem exposed_image {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : V ≃L[ℝ] V) {A B : Set V} (h : IsExposed ℝ A B) :
    IsExposed ℝ (e '' A) (e '' B) := by
  rintro ⟨_, x, hx, rfl⟩
  obtain ⟨l, hl⟩ := h ⟨x, hx⟩
  refine ⟨l.comp e.symm.toContinuousLinearMap, ?_⟩
  ext y
  obtain ⟨y, rfl⟩ := e.surjective y
  have hm {C : Set V} : e y ∈ e '' C ↔ y ∈ C :=
    ⟨fun ⟨z, hz, he⟩ => e.injective he ▸ hz, mem_image_of_mem e⟩
  rw [hm, hl]
  simp only [mem_setOf_eq, hm,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  constructor
  · rintro ⟨hy, hmax⟩
    refine ⟨hy, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simpa only [e.symm_apply_apply] using hmax z hz
  · rintro ⟨hy, hmax⟩
    refine ⟨hy, ?_⟩
    intro z hz
    simpa only [e.symm_apply_apply] using hmax (e z) (mem_image_of_mem e hz)

theorem exposed_image_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : V ≃L[ℝ] V) (A B : Set V) :
    IsExposed ℝ (e '' A) (e '' B) ↔ IsExposed ℝ A B := by
  refine ⟨fun h => ?_, exposed_image e⟩
  simpa only [image_image, e.symm_apply_apply, image_id'] using exposed_image e.symm h

noncomputable def imageEdgeIso (e : E ≃L[ℝ] E) (S : Set E) :
    edgeGraph S ≃g edgeGraph (e '' S) := by
  let f := e.toLinearEquiv.toLinearMap.toAffineMap
  have hh : e '' convexHull ℝ S = convexHull ℝ (e '' S) := f.image_convexHull S
  have hv : e '' Vertices S = Vertices (e '' S) := by
    rw [image_extremePoints, hh]
  let v := (Equiv.Set.image e (Vertices S) e.injective).trans (Equiv.setCongr hv)
  refine ⟨v, ?_⟩
  intro x y
  change (v x ≠ v y ∧ IsExposed ℝ (convexHull ℝ (e '' S))
    (segment ℝ (e x) (e y))) ↔
    (x ≠ y ∧ IsExposed ℝ (convexHull ℝ S) (segment ℝ (x : E) y))
  rw [← hh, ← show e '' segment ℝ (x : E) y = segment ℝ (e x) (e y) from
    image_segment ℝ f x y, exposed_image_iff, v.injective.ne_iff]

@[simp] theorem imageEdgeIso_apply (e : E ≃L[ℝ] E) (S : Set E) (x : Vertices S) :
    ((imageEdgeIso e S x : Vertices (e '' S)) : E) = e x := rfl

theorem isPolytope3_image (e : E ≃L[ℝ] E) {S : Set E} (h : IsPolytope3 S) :
    IsPolytope3 (e '' S) := by
  exact ⟨h.1.image e, e.toLinearEquiv.toLinearMap.toAffineMap.span_eq_top_of_surjective
    e.surjective h.2⟩

theorem clear_denominators {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, ∃ k : ℤ, (m : ℝ) * (q i : ℝ) = k := by
  classical
  let m := ∏ i, (q i).den
  refine ⟨m, Finset.prod_pos (fun i _ => (q i).den_pos), fun i => ?_⟩
  obtain ⟨b, hb⟩ : (q i).den ∣ m :=
    Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  have hq : (q i : ℝ) * ((q i).den : ℝ) = ((q i).num : ℝ) := by
    exact_mod_cast (q i).mul_den_eq_num
  refine ⟨(q i).num * (b : ℤ), ?_⟩
  rw [hb, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← hq]
  ring

theorem rescale_rational_edges {S : Set E} (hS : IsPolytope3 S)
    (h : ∀ u v, (edgeGraph S).Adj u v → ∃ q : ℚ, dist (u : E) v = q) :
    ∃ T : Set E, IsPolytope3 T ∧ Nonempty (edgeGraph S ≃g edgeGraph T) ∧
      ∀ u v, (edgeGraph T).Adj u v → ∃ k : ℤ, dist (u : E) v = k := by
  classical
  letI := (finite_vertices hS.1).fintype
  letI : Fintype (Edge S) := Fintype.ofFinite _
  have h' (p : Edge S) : ∃ q : ℚ, edgeLengths (RelIso.refl (edgeGraph S).Adj) p = q := by
    rcases p with ⟨p, hp⟩
    induction p using Sym2.inductionOn with
    | _ u v => exact h u v ((edgeGraph S).mem_edgeSet.mp hp)
  choose q hq using h'
  obtain ⟨m, hm, hk⟩ := clear_denominators q
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  let e := (LinearEquiv.smulOfNeZero ℝ E (m : ℝ) hm'.ne').toContinuousLinearEquiv
  let g := imageEdgeIso e S
  refine ⟨e '' S, isPolytope3_image e hS, ⟨g⟩, ?_⟩
  intro u v huv
  obtain ⟨x, rfl⟩ := g.surjective u
  obtain ⟨y, rfl⟩ := g.surjective v
  let p : Edge S := ⟨s(x, y), (edgeGraph S).mem_edgeSet.mpr (g.map_rel_iff.mp huv)⟩
  have hxy : dist (x : E) y = (q p : ℝ) := hq p
  change ∃ k : ℤ, dist ((m : ℝ) • (x : E)) ((m : ℝ) • (y : E)) = k
  rw [dist_smul₀, Real.norm_of_nonneg hm'.le, hxy]
  exact hk p

theorem exists_rational_profile {ι : Type*} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty) : ∃ q : ι → ℚ, (fun i => (q i : ℝ)) ∈ U :=
  (DenseRange.piMap fun _ => Rat.denseRange_cast).exists_mem_open hU hne

theorem rational_edges_of_open_profiles {S : Set E} {U : Set (Edge S → ℝ)}
    (hU : IsOpen U) (hne : U.Nonempty)
    (h : ∀ l ∈ U, ∃ T : Set E, IsPolytope3 T ∧
      ∃ g : edgeGraph S ≃g edgeGraph T, edgeLengths g = l) :
    ∃ T : Set E, IsPolytope3 T ∧ Nonempty (edgeGraph S ≃g edgeGraph T) ∧
      ∀ u v, (edgeGraph T).Adj u v → ∃ q : ℚ, dist (u : E) v = q := by
  obtain ⟨q, hq⟩ := exists_rational_profile hU hne
  obtain ⟨T, hT, g, hg⟩ := h _ hq
  refine ⟨T, hT, ⟨g⟩, ?_⟩
  intro u v huv
  obtain ⟨x, rfl⟩ := g.surjective u
  obtain ⟨y, rfl⟩ := g.surjective v
  let p : Edge S := ⟨s(x, y), (edgeGraph S).mem_edgeSet.mpr (g.map_rel_iff.mp huv)⟩
  exact ⟨q p, congrFun hg p⟩

theorem strictDerivative_slice_nhds
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {f : X → Y × Z} {f' : X →L[ℝ] Y × Z} {x : X}
    (hf : HasStrictFDerivAt f f' x) (hfull : f'.range = ⊤) {W : Set X} (hW : W ∈ 𝓝 x) :
    {y : Y | ∃ z ∈ W, f z = (y, (f x).2)} ∈ 𝓝 (f x).1 := by
  have him : f '' W ∈ 𝓝 (f x) := by
    rw [← hf.map_nhds_eq_of_surj hfull, Filter.mem_map]
    exact Filter.mem_of_superset hW (subset_preimage_image f W)
  have hc : Continuous (fun y : Y => (y, (f x).2)) :=
    continuous_id.prodMk continuous_const
  exact hc.continuousAt.preimage_mem_nhds (by simpa only [Prod.mk.eta] using him)

theorem hull_vertices {S : Set E} (hS : S.Finite) :
    convexHull ℝ (Vertices S) = convexHull ℝ S := by
  simpa only [(finite_vertices hS).isClosed_convexHull (𝕜 := ℝ) |>.closure_eq] using
    closure_convexHull_extremePoints (hS.isCompact_convexHull ℝ) (convex_convexHull ℝ S)

theorem strict_vertex_support {S : Set E} (hS : S.Finite) (v : Vertices S) :
    ∃ l : E →L[ℝ] ℝ, ∀ u : Vertices S, u ≠ v → l (u : E) < l (v : E) := by
  have hd : Vertices S \ {(v : E)} ⊆ convexHull ℝ S \ {(v : E)} :=
    fun _ hx => ⟨hx.1.1, hx.2⟩
  have hn : (v : E) ∉ convexHull ℝ (Vertices S \ {(v : E)}) :=
    fun hm => ((convex_convexHull ℝ S).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp
      v.property).2 (convexHull_mono hd hm)
  obtain ⟨l, c, hl, hc⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
      (((finite_vertices hS).subset diff_subset).isClosed_convexHull (𝕜 := ℝ)) hn
  refine ⟨l, fun u huv => (hl u ?_).trans hc⟩
  exact subset_convexHull ℝ _ ⟨u.property, fun he => huv (Subtype.ext he)⟩

theorem hull_support_level {A : Set E} {l : E →L[ℝ] ℝ} {c : ℝ}
    (h : ∀ x ∈ A, l x ≤ c) :
    {x ∈ convexHull ℝ A | l x = c} = convexHull ℝ {x ∈ A | l x = c} := by
  classical
  apply Subset.antisymm
  · rintro x ⟨hx, hxc⟩
    obtain ⟨ι, _, w, z, hw, hsum, hz, hrepr⟩ := mem_convexHull_iff_exists_fintype.mp hx
    have hls : ∑ i, w i * l (z i) = c := by
      simpa only [map_sum, map_smul, smul_eq_mul, hxc] using congrArg l hrepr
    have hzero : ∑ i, w i * (c - l (z i)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, hls, sub_self]
    have hwzero (i : ι) (hi : l (z i) ≠ c) : w i = 0 := by
      have hi' : 0 < c - l (z i) := sub_pos.mpr (lt_of_le_of_ne (h _ (hz i)) hi)
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hw j) (sub_nonneg.mpr (h _ (hz j))))).mp hzero i
        (Finset.mem_univ i)
      exact (mul_eq_zero.mp h0).resolve_right hi'.ne'
    let t : Finset ι := Finset.univ.filter (fun i => l (z i) = c)
    have hcut {M : Type} [AddCommMonoid M] (a : ι → M)
        (hz0 : ∀ i, w i = 0 → a i = 0) : ∑ i ∈ t, a i = ∑ i, a i := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      exact hz0 i (hwzero i (fun he => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, he⟩)))
    have h1 : ∑ i ∈ t, w i = 1 := (hcut w (fun _ hi => hi)).trans hsum
    rw [← (hcut (fun i => w i • z i) (fun _ hi => by rw [hi, zero_smul])).trans hrepr,
      ← Finset.centerMass_eq_of_sum_1 _ _ h1]
    apply t.centerMass_mem_convexHull (fun i _ => hw i) (h1.symm ▸ zero_lt_one)
    intro i hi
    exact ⟨hz i, (Finset.mem_filter.mp hi).2⟩
  · refine convexHull_min ?_ ?_
    · exact fun x hx => ⟨subset_convexHull ℝ A hx.1, hx.2⟩
    · exact (convex_convexHull ℝ A).inter ((convex_singleton c).linear_preimage l.toLinearMap)

theorem hull_maximizers {A : Set E} {l : E →L[ℝ] ℝ} {u : E}
    (hu : u ∈ A) (h : ∀ x ∈ A, l x ≤ l u) :
    {x ∈ convexHull ℝ A | ∀ y ∈ convexHull ℝ A, l y ≤ l x} =
      convexHull ℝ {x ∈ A | l x = l u} := by
  have hb : ∀ x ∈ convexHull ℝ A, l x ≤ l u :=
    convexHull_min h ((convex_Iic (l u)).linear_preimage l.toLinearMap)
  rw [← hull_support_level h]
  ext x
  refine and_congr_right fun hx => ⟨fun hm => le_antisymm (hb x hx)
    (hm _ (subset_convexHull ℝ A hu)), fun he y hy => he ▸ hb y hy⟩

def supportLabels {ι : Type*} (p : ι → E) (l : E →L[ℝ] ℝ) : Set ι :=
  {i | ∀ j, l (p j) ≤ l (p i)}

theorem hull_support_labels {ι : Type*} (p : ι → E) (l : E →L[ℝ] ℝ) {i : ι}
    (hi : i ∈ supportLabels p l) :
    {x ∈ convexHull ℝ (range p) | ∀ y ∈ convexHull ℝ (range p), l y ≤ l x} =
      convexHull ℝ (p '' supportLabels p l) := by
  rw [hull_maximizers (mem_range_self i) (by rintro _ ⟨j, rfl⟩; exact hi j)]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨j, rfl⟩, he⟩
    exact ⟨j, fun k => (hi k).trans_eq he.symm, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨mem_range_self j, le_antisymm (hi j) (hj i)⟩

theorem exposed_segment_iff {ι : Type*} {p : ι → E} (hp : Function.Injective p)
    (hv : ∀ i, p i ∈ extremePoints ℝ (convexHull ℝ (range p))) {i j : ι} :
    IsExposed ℝ (convexHull ℝ (range p)) (segment ℝ (p i) (p j)) ↔
      ∃ l : E →L[ℝ] ℝ, supportLabels p l = {i, j} := by
  constructor
  · intro h
    have hiSeg := left_mem_segment ℝ (p i) (p j)
    have hjSeg := right_mem_segment ℝ (p i) (p j)
    obtain ⟨l, hl⟩ := h ⟨p i, hiSeg⟩
    rw [hl] at hiSeg hjSeg
    have hi : i ∈ supportLabels p l :=
      fun k => hiSeg.2 _ (subset_convexHull ℝ _ (mem_range_self k))
    have hj : j ∈ supportLabels p l :=
      fun k => hjSeg.2 _ (subset_convexHull ℝ _ (mem_range_self k))
    refine ⟨l, ?_⟩
    ext k
    constructor
    · intro hk
      have hs : p k ∈ segment ℝ (p i) (p j) := by
        rw [hl, hull_support_labels p l hi]
        exact subset_convexHull ℝ _ (mem_image_of_mem p hk)
      have hEnd := (mem_extremePoints_iff_forall_segment.mp (hv k)).2
        (p i) (subset_convexHull ℝ _ (mem_range_self i))
        (p j) (subset_convexHull ℝ _ (mem_range_self j)) hs
      rcases hEnd with hEnd | hEnd
      · simp [← hp hEnd]
      · simp [← hp hEnd]
    · simp only [mem_insert_iff, mem_singleton_iff]
      rintro (rfl | rfl)
      · exact hi
      · exact hj
  · rintro ⟨l, hl⟩ _
    have hi : i ∈ supportLabels p l := by simp [hl]
    refine ⟨l, ?_⟩
    rw [hull_support_labels p l hi, hl, image_pair, convexHull_pair]

end OMA.Mo232258

-- Height sweep count for a two-regular level graph.

namespace OMA.Mo232258
open scoped Classical BigOperators

theorem card_true_add_card_false {X : Type*} [Fintype X] (p : X → Prop) :
    Fintype.card {x // p x} + Fintype.card {x // ¬ p x} = Fintype.card X := by
  rw [Fintype.card_subtype_compl]
  exact Nat.add_sub_of_le (Fintype.card_subtype_le p)

theorem countForward {I : Type*} [Fintype I] {J : I → Type*} [∀ i, Fintype (J i)]
    (dst : ∀ i, J i → I) (degree : ∀ i, Fintype.card (J i) = 2)
    (noLoop : ∀ i j, dst i j ≠ i) (s : I → ℝ)
    (hi : ∀ i j, s i < s j → ∃ k, s i < s (dst i k))
    (lo : ∀ i j, s j < s i → ∃ k, s (dst i k) < s i)
    (inj : Function.Injective s) (bottom top : I)
    (hb : ∀ i, s bottom ≤ s i) (ht : ∀ i, s i ≤ s top) (t : ℝ) :
    Fintype.card (Σ i : {i // t < s i}, {j : J i.val // s i < s (dst i j)}) +
      (if t < s top then 1 else 0) =
      Fintype.card {i // t < s i} + (if t < s bottom then 1 else 0) := by
  have count (i : I) :
      Fintype.card {k : J i // s i < s (dst i k)} + (if i = top then 1 else 0) =
        1 + (if i = bottom then 1 else 0) := by
    have sep : ∀ k : J i, s (dst i k) ≠ s i := fun k h => noLoop i k (inj h)
    by_cases hx : i = top
    · subst i
      have h1 : IsEmpty {k : J top // s top < s (dst top k)} :=
        ⟨fun k => k.property.not_ge (ht _)⟩
      have h2 : top ≠ bottom := by
        intro e
        have hd : Nonempty (J top) := Fintype.card_pos_iff.mp (by rw [degree]; decide)
        obtain ⟨j⟩ := hd
        have h := hb (dst top j)
        rw [← e] at h
        exact sep j ((ht _).antisymm h)
      simp [h2]
    by_cases hy : i = bottom
    · subst i
      have h1 : IsEmpty {k : J bottom // ¬ s bottom < s (dst bottom k)} :=
        ⟨fun k => k.property (lt_of_le_of_ne (hb _) (sep k).symm)⟩
      have h2 := card_true_add_card_false (fun k : J bottom => s bottom < s (dst bottom k))
      have hc : Fintype.card {k : J bottom // ¬ s bottom < s (dst bottom k)} = 0 :=
        Fintype.card_of_isEmpty
      rw [hc, add_zero, degree] at h2
      simp [hx, h2]
    have ⟨k, hk⟩ := hi i top (lt_of_le_of_ne (ht _) (fun h => hx (inj h)))
    have ⟨l, hl⟩ := lo i bottom (lt_of_le_of_ne (hb _) (fun h => hy (inj h).symm))
    have c₁ := Fintype.card_pos_iff.mpr (⟨⟨k, hk⟩⟩ :
      Nonempty {k : J i // s i < s (dst i k)})
    have c₂ := Fintype.card_pos_iff.mpr (⟨⟨l, hl.not_gt⟩⟩ :
      Nonempty {k : J i // ¬ s i < s (dst i k)})
    have e := card_true_add_card_false (fun k : J i => s i < s (dst i k))
    rw [degree] at e
    simp only [if_neg hx, if_neg hy]
    omega
  have sumAt (k : I) :
      (∑ i : {i // t < s i}, if i.val = k then (1 : ℕ) else 0) =
        if t < s k then 1 else 0 := by
    by_cases hk : t < s k
    · simp only [if_pos hk]
      have eq (i : {i // t < s i}) : i.val = k ↔ i = ⟨k, hk⟩ :=
        ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
      simp [eq]
    · rw [if_neg hk]
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (fun eq : i.val = k => hk (eq ▸ i.property))
  rw [Fintype.card_sigma]
  have e := (Finset.sum_congr rfl (fun i _ => count i.val) :
    (∑ i : {i // t < s i}, _) = ∑ i : {i // t < s i}, _)
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, sumAt] using! e

end OMA.Mo232258

namespace OMA.Mo232258
open Set Module ProjectiveRigidity
open OMA.S_mo_232258
open scoped RealInnerProductSpace Classical
variable {V : Type*} {p : V → E}

def supports (p : V → E) (n : E) : Set V :=
  {i | ∀ j, ⟪n,p j⟫ ≤ ⟪n,p i⟫}

theorem supports_eq (p : V → E) (n : E) :
    supports p n = supportLabels p (innerSL ℝ n) := rfl

theorem exposed_pair_iff_inner (hp : Function.Injective p)
    (hv : ∀ i, p i ∈ extremePoints ℝ (convexHull ℝ (range p))) {i j : V} :
    IsExposed ℝ (convexHull ℝ (range p)) (segment ℝ (p i) (p j)) ↔
      ∃ n : E, supports p n = {i, j} := by
  rw [exposed_segment_iff hp hv]
  constructor
  · rintro ⟨l, hl⟩
    obtain ⟨n, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective l
    exact ⟨n, hl⟩
  · rintro ⟨n, hn⟩
    exact ⟨innerSL ℝ n, hn⟩

theorem extreme_of_strict (p : V → E) (i : V)
    (hq : ∃ n : E, supports p n = {i}) :
    p i ∈ extremePoints ℝ (convexHull ℝ (range p)) := by
  obtain ⟨n, hn⟩ := hq
  have hi : i ∈ supports p n := by simp [hn]
  have hem : IsExposed ℝ (convexHull ℝ (range p)) {p i} := by
    intro _
    refine ⟨innerSL ℝ n, ?_⟩
    rw [hull_support_labels p (innerSL ℝ n) (show i ∈ supportLabels p (innerSL ℝ n) from hi),
      ← supports_eq, hn, image_singleton, convexHull_singleton]
  exact hem.isExtreme.mem_extremePoints

theorem extreme_eq_range_of_strict (p : V → E) (hq : ∀ i, ∃ n : E, supports p n = {i}) :
    extremePoints ℝ (convexHull ℝ (range p)) = range p :=
  subset_antisymm extremePoints_convexHull_subset (by
    rintro _ ⟨i,rfl⟩
    exact extreme_of_strict p i (hq i))

abbrev Facet (p : V → E) :=
  {s : Set V // (∃ n, supports p n = s) ∧ finrank ℝ (vectorSpan ℝ (p '' s)) + 1 = 3}

def faceNormal (f : Facet p) : E := f.property.1.choose

theorem support_faceNormal (f : Facet p) : supports p (faceNormal f) = f.val :=
  f.property.1.choose_spec

theorem facet_nonempty (f : Facet p) : f.val.Nonempty := by
  by_contra! h
  have hd := f.property.2
  rw [h, image_empty, vectorSpan_empty, finrank_bot] at hd
  omega

def faceRoot (f : Facet p) : V := (facet_nonempty f).choose

theorem faceRoot_mem (f : Facet p) : faceRoot f ∈ f.val := (facet_nonempty f).choose_spec

def frameOf (p : V → E) : Framework 3 V (Facet p) where
  p := p
  a f := ‖faceNormal f‖⁻¹ • faceNormal f
  edge i j := i ≠ j ∧ ∃ n, supports p n = {i, j}
  incident f i := i ∈ f.val
  root := faceRoot
  root_incident := faceRoot_mem

theorem real_span_three : finrank ℝ E = 3 := by simp [E]

theorem normal_ne_zero (hspan : affineSpan ℝ (range p) = ⊤) (f : Facet p) :
    faceNormal f ≠ 0 := by
  intro h0
  have he := support_faceNormal f
  rw [h0] at he
  have hU : supports p 0 = univ := by ext i; simp [supports]
  rw [hU] at he
  have hr := f.property.2
  rw [← he, image_univ, ← direction_affineSpan, hspan,
    AffineSubspace.direction_top, finrank_top, real_span_three] at hr
  omega

theorem frameOf_convex (hp : Function.Injective p) (hspan : affineSpan ℝ (range p) = ⊤)
    (hvert : ∀ i, ∃ n : E, supports p n = {i}) : (frameOf p).ConvexRealization := by
  refine ⟨hp, hspan, hvert, fun _ _ => Iff.rfl, fun _ _ h => Subtype.ext h, ?_, ?_⟩
  · intro f
    change ‖‖faceNormal f‖⁻¹ • faceNormal f‖ = 1 ∧
      f.val = supports p (‖faceNormal f‖⁻¹ • faceNormal f) ∧ _
    have hn : 0 < ‖faceNormal f‖ := norm_pos_iff.mpr (normal_ne_zero hspan f)
    refine ⟨by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne'],
      ?_, f.property.2⟩
    rw [← support_faceNormal f]
    ext i
    simp only [supports, mem_ofPred_eq, real_inner_smul_left,
      mul_le_mul_iff_right₀ (inv_pos.mpr hn)]
  · intro n h
    exact ⟨⟨supports p n, ⟨n, rfl⟩, h⟩, rfl⟩

theorem vertices_span {S : Set E} (hS : IsPolytope3 S) :
    affineSpan ℝ (range (Subtype.val : Vertices S → E)) = ⊤ := by
  rw [Subtype.range_coe_subtype]
  change affineSpan ℝ (Vertices S) = ⊤
  rw [← affineSpan_convexHull, hull_vertices hS.1, affineSpan_convexHull, hS.2]

theorem vertices_support {S : Set E} (hS : S.Finite) (i : Vertices S) :
    ∃ n, supports (Subtype.val : Vertices S → E) n = {i} := by
  obtain ⟨l, hl⟩ := strict_vertex_support hS i
  obtain ⟨n, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective l
  refine ⟨n, Set.ext fun j => ?_⟩
  rw [Set.mem_singleton_iff]
  constructor
  · intro hj
    exact not_not.mp (fun hne => (hl j hne).not_ge (hj i))
  · intro hj k
    subst j
    by_cases h : k = i
    · subst k; exact le_rfl
    · exact (hl k h).le

theorem original_edge_iff {S : Set E} (hS : S.Finite) (i j : Vertices S) :
    (edgeGraph S).Adj i j ↔ (frameOf (Subtype.val : Vertices S → E)).edge i j := by
  have hh : convexHull ℝ (range (Subtype.val : Vertices S → E)) = convexHull ℝ S := by
    rw [Subtype.range_coe_subtype]
    exact hull_vertices hS
  have he (v : Vertices S) :
      (v : E) ∈ extremePoints ℝ (convexHull ℝ (range (Subtype.val : Vertices S → E))) :=
    hh.symm ▸ v.property
  have h := exposed_pair_iff_inner (i := i) (j := j) Subtype.val_injective he
  rw [hh] at h
  exact and_congr Iff.rfl h

end OMA.Mo232258

namespace ProjectiveRigidity.Polytope
open Module Set
open scoped RealInnerProductSpace Classical Topology BigOperators
variable {V : Type*} [Fintype V] {P : Polytope 3 V}

abbrev TwoFace (P : Polytope 3 V) := {e : P.Face // rank e = 2}
abbrev ThreeFace (P : Polytope 3 V) := {f : P.Face // rank f = 3}
abbrev Ends (e : TwoFace P) := {i : V // i ∈ e.val.val}
abbrev Upper (e : TwoFace P) := {f : ThreeFace P // e.val ≤ f.val}
abbrev Incidence (P : Polytope 3 V) := {p : V × ThreeFace P // p.1 ∈ p.2.val.val}
abbrev Middle (p : Incidence P) := {e : TwoFace P // p.val.1 ∈ e.val.val ∧ e.val ≤ p.val.2.val}

theorem card_from_two {A : Type*} [Fintype A] (x y : A) (hne : x ≠ y)
    (h : ∀ a : A, a = x ∨ a = y) : Fintype.card A = 2 := by
  let f : Bool → A := fun b => bif b then x else y
  have hi : Function.Injective f := by
    intro a b
    cases a <;> cases b <;> simp [f, hne, hne.symm]
  have hs : Function.Surjective f := by
    intro a
    rcases h a with h' | h'
    · exact ⟨true,h'.symm⟩
    · exact ⟨false,h'.symm⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)]
  decide

omit [Fintype V] in
theorem face_nonempty_of_rank_pos {T : P.Face} (h : 0 < rank T) : T.val.Nonempty := by
  by_contra hn
  have ht : T = P.origin := Subtype.ext (not_nonempty_iff_eq_empty.mp hn)
  simp [ht] at h

theorem choose_pair_of_rank_two (e : TwoFace P) :
    ∃ i j : V, i ≠ j ∧ e.val.val = {i,j} := by
  obtain ⟨i,hi⟩ := face_nonempty_of_rank_pos (show 0 < rank e.val by rw [e.property]; decide)
  let a := P.vertexEquiv i
  let u : Link a.val := ⟨e.val, (vertex_le i _).2 hi, by rw [e.property]; change 2 = rank (P.vertex i) + 1; rw [rank_vertex]⟩
  let j := P.vertexEquiv.symm (other a u)
  have hjo : P.vertexEquiv j = other a u := P.vertexEquiv.apply_symm_apply _
  refine ⟨i,j,fun h => other_ne a u (hjo.symm.trans (congrArg P.vertexEquiv h.symm)),?_⟩
  ext k
  rw [← vertex_le, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hk
    have h' := intermediate a u hk
    rw [← hjo] at h'
    rcases h' with h | h
    · exact Or.inl (P.vertexEquiv.injective (show P.vertexEquiv k = P.vertexEquiv i from h))
    · exact Or.inr (P.vertexEquiv.injective h)
  · rintro (rfl | rfl)
    · exact u.property.1
    · rw [hjo]
      exact other_le a u

theorem card_ends (e : TwoFace P) : Fintype.card (Ends e) = 2 := by
  obtain ⟨i,j,hne,he⟩ := choose_pair_of_rank_two e
  have i_mem : i ∈ e.val.val := by simp [he]
  have j_mem : j ∈ e.val.val := by simp [he]
  refine card_from_two ⟨i,i_mem⟩ ⟨j,j_mem⟩ (fun h => hne (congrArg Subtype.val h)) ?_
  intro k
  have h : k.val = i ∨ k.val = j := by simpa only [he, mem_insert_iff, mem_singleton_iff] using k.property
  exact h.imp Subtype.ext Subtype.ext

theorem card_link_one {S : P.Face} (h : dim S = 1) : Fintype.card (Link S) = 2 := by
  have hn := link_nonempty (show 0 < dim S by omega)
  obtain ⟨i⟩ := hn
  obtain ⟨j,hj⟩ := opposite_exists i
  refine card_from_two i j hj.symm ?_
  intro k
  by_cases hk : k = i
  · exact Or.inl hk
  · exact Or.inr (distinct_normals ((one_dim_normals h i k hk).trans (one_dim_normals h i j hj).symm))

def upperEquiv (e : TwoFace P) : Link e.val ≃ Upper e where
  toFun f := ⟨⟨f.val, f.property.2.trans (by rw [e.property])⟩, f.property.1⟩
  invFun f := ⟨f.val.val, f.property, by rw [f.val.property, e.property]⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem card_upper (e : TwoFace P) : Fintype.card (Upper e) = 2 := by
  rw [← Fintype.card_congr (upperEquiv e), card_link_one]
  have h := rank_dim e.val
  rw [e.property] at h
  omega

theorem card_middle (p : Incidence P) : Fintype.card (Middle p) = 2 := by
  let a := P.vertexEquiv p.val.1
  have ha : rank a.val = 1 := rank_vertex _
  have hal : a.val ≤ p.val.2.val := (vertex_le _ _).2 p.property
  have hal' : a.val < p.val.2.val := by
    refine lt_of_le_of_ne hal (fun he => ?_)
    rw [he,p.val.2.property] at ha
    omega
  obtain ⟨e,he⟩ := link_below hal'
  have hr : rank e.val = 2 := e.property.2.trans (by rw [ha])
  let f : Link e.val := ⟨p.val.2.val, he, by rw [hr,p.val.2.property]⟩
  let e' := other e f
  have hr' : rank e'.val = 2 := e'.property.2.trans (by rw [ha])
  let x : Middle p := ⟨⟨e.val,hr⟩, (vertex_le _ _).1 e.property.1, he⟩
  let y : Middle p := ⟨⟨e'.val,hr'⟩, (vertex_le _ _).1 e'.property.1, other_le e f⟩
  refine card_from_two x y (fun hxy => other_ne e f (Subtype.ext (congrArg (fun m : Middle p => m.val.val) hxy).symm)) ?_
  intro k
  let k' : Link a.val := ⟨k.val.val,(vertex_le _ _).2 k.property.1,
    by rw [ha, k.val.property]⟩
  rcases intermediate e f (j := k') k.property.2 with h | h
  · exact Or.inl (Subtype.ext (Subtype.ext (congrArg (fun t : Link a.val => t.val) h)))
  · exact Or.inr (Subtype.ext (Subtype.ext (congrArg (fun t : Link a.val => t.val) h)))

def tripleEquiv : (Σ p : Incidence P, Middle p) ≃ (Σ e : TwoFace P, Ends e × Upper e) where
  toFun x := ⟨x.2.val, ⟨x.1.val.1,x.2.property.1⟩, ⟨x.1.val.2,x.2.property.2⟩⟩
  invFun x :=
    ⟨⟨(x.2.1.val,x.2.2.val),x.2.2.property x.2.1.property⟩, ⟨x.1,x.2.1.property,x.2.2.property⟩⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem card_incidence : Fintype.card (Incidence P) = 2 * Fintype.card (TwoFace P) := by
  have h : Fintype.card (Incidence P) * 2 = Fintype.card (TwoFace P) * 4 := calc
    _ = ∑ p : Incidence P, Fintype.card (Middle p) := by simp only [card_middle]; simp
    _ = ∑ e : TwoFace P, Fintype.card (Ends e) * Fintype.card (Upper e) := by
      simpa only [Fintype.card_sigma, Fintype.card_prod] using Fintype.card_congr (tripleEquiv (P := P))
    _ = _ := by simp only [card_ends,card_upper]; simp
  omega

end ProjectiveRigidity.Polytope

namespace OMA.Mo232258
open ProjectiveRigidity Set Module
open scoped InnerProductSpace Topology Classical

variable {V F A : Type*} [Fintype V] [Fintype F] [Fintype A]
variable (P : Framework 3 V F) (ends : A → V × V)

abbrev Incident (P : Framework 3 V F) := {b : F × V // P.incident b.1 b.2}

def vpos (i : V) : Framework.Velocities 3 V F →L[ℝ] E :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)

def vnormal (f : F) : Framework.Velocities 3 V F →L[ℝ] E :=
  (ContinuousLinearMap.proj f).comp (ContinuousLinearMap.snd ℝ _ _)

def delta (i j : V) : Framework.Velocities 3 V F →L[ℝ] E :=
  vpos (F := F) i - vpos j

def gram {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a b : X →L[ℝ] E) (x : X) : X →L[ℝ] ℝ :=
  (fderivInnerCLM ℝ (a x, b x)).comp (a.prod b)

theorem gram_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a b : X →L[ℝ] E) (x y : X) :
    gram a b x y = ⟪a x, b y⟫_ℝ + ⟪a y, b x⟫_ℝ := by
  simp [gram, fderivInnerCLM]

def halfSquare {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a : X →L[ℝ] E) (x : X) : ℝ := (1 / 2 : ℝ) • ⟪a x, a x⟫_ℝ

def eqns (x : Framework.Velocities 3 V F) : (A → ℝ) × (Incident P → ℝ) :=
  (fun a => halfSquare (delta (ends a).1 (ends a).2) x,
    fun b => if b.val.2 = P.root b.val.1 then halfSquare (vnormal b.val.1) x
      else ⟪vnormal b.val.1 x, delta b.val.2 (P.root b.val.1) x⟫_ℝ)

def deqns (x : Framework.Velocities 3 V F) :
    Framework.Velocities 3 V F →L[ℝ] (A → ℝ) × (Incident P → ℝ) :=
  (ContinuousLinearMap.pi (fun a => let l := delta (ends a).1 (ends a).2
    (1 / 2 : ℝ) • gram l l x)).prod
    (ContinuousLinearMap.pi (fun b => if b.val.2 = P.root b.val.1 then
      (1 / 2 : ℝ) • gram (vnormal b.val.1) (vnormal b.val.1) x
      else gram (vnormal b.val.1) (delta b.val.2 (P.root b.val.1)) x))

theorem eqns_deriv (x : Framework.Velocities 3 V F) :
    HasStrictFDerivAt (eqns P ends) (deqns P ends x) x := by
  have hb (a b : Framework.Velocities 3 V F →L[ℝ] E) :
      HasStrictFDerivAt (fun z => ⟪a z, b z⟫_ℝ) (gram a b x) x :=
    a.hasStrictFDerivAt.inner ℝ b.hasStrictFDerivAt
  have hh (l : Framework.Velocities 3 V F →L[ℝ] E) :
      HasStrictFDerivAt (halfSquare l) ((1 / 2 : ℝ) • gram l l x) x :=
    (hb l l).const_smul (1 / 2 : ℝ)
  refine (hasStrictFDerivAt_pi.mpr fun a => hh _).prodMk
    (hasStrictFDerivAt_pi.mpr fun b => ?_)
  by_cases h : b.val.2 = P.root b.val.1
  · simpa only [if_pos h] using hh (vnormal b.val.1)
  · simpa only [if_neg h] using hb (vnormal b.val.1) (delta b.val.2 (P.root b.val.1))

theorem halfGram {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a : X →L[ℝ] E) (x y : X) :
    ((1 / 2 : ℝ) • gram a a x) y = ⟪a x, a y⟫_ℝ := by
  simp only [smul_apply, gram_apply, smul_eq_mul]
  rw [real_inner_comm (a y) (a x)]
  ring

omit [Fintype A] in
theorem deqns_ker (hh : ∀ a, P.edge (ends a).1 (ends a).2)
    (he : ∀ i j, P.edge i j → ∃ a, ends a = (i, j) ∨ ends a = (j, i)) :
    (deqns P ends (P.p, P.a)).ker = P.motions := by
  ext x
  change deqns P ends (P.p, P.a) x = 0 ↔ P.IsMotion x
  have hbar (a : A) : (deqns P ends (P.p, P.a) x).1 a =
      ⟪P.p (ends a).1 - P.p (ends a).2, x.1 (ends a).1 - x.1 (ends a).2⟫_ℝ :=
    halfGram _ _ _
  have hface (b : Incident P) : (deqns P ends (P.p, P.a) x).2 b =
      if b.val.2 = P.root b.val.1 then ⟪P.a b.val.1, x.2 b.val.1⟫_ℝ else
      ⟪P.a b.val.1, x.1 b.val.2 - x.1 (P.root b.val.1)⟫_ℝ +
        ⟪x.2 b.val.1, P.p b.val.2 - P.p (P.root b.val.1)⟫_ℝ := by
    change (if b.val.2 = P.root b.val.1 then
      (1 / 2 : ℝ) • gram (vnormal b.val.1) (vnormal b.val.1) (P.p, P.a)
      else gram (vnormal b.val.1) (delta b.val.2 (P.root b.val.1)) (P.p, P.a)) x = _
    split_ifs <;> first | exact halfGram _ _ _ | exact gram_apply _ _ _ _
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun f i hi => ?_, fun f => ?_⟩
    · obtain ⟨a, ha | ha⟩ := he i j hij <;> have hb := hbar a <;>
        rw [h, ha] at hb
      · exact hb.symm
      · rw [← neg_sub (P.p j) (P.p i), ← neg_sub (x.1 j) (x.1 i),
          inner_neg_left, inner_neg_right, neg_neg]
        exact hb.symm
    · by_cases eq : i = P.root f
      · simp [eq]
      · have hb := hface ⟨(f, i), hi⟩
        rw [h] at hb
        simpa [eq] using hb.symm
    · have hb := hface ⟨(f, P.root f), P.root_incident f⟩
      rw [h] at hb
      simpa using hb.symm
  · rintro ⟨hb, hf, hn⟩
    apply Prod.ext <;> funext z
    · rw [hbar]
      exact hb _ _ (hh z)
    · rw [hface]
      split_ifs
      · exact hn _
      · exact hf _ _ z.property

theorem eqns_surj (hr : P.nullity = 6)
    (hh : ∀ a, P.edge (ends a).1 (ends a).2)
    (he : ∀ i j, P.edge i j → ∃ a, ends a = (i, j) ∨ ends a = (j, i))
    (hcard : Fintype.card A + Fintype.card (Incident P) + 6 =
      3 * Fintype.card V + 3 * Fintype.card F) :
    (deqns P ends (P.p, P.a)).range = ⊤ := by
  let l := deqns P ends (P.p, P.a)
  apply Submodule.eq_top_of_finrank_eq
  have h := l.toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ l.range + finrank ℝ l.ker = _ at h
  rw [deqns_ker P ends hh he] at h
  change finrank ℝ l.range + P.nullity = _ at h
  rw [hr] at h
  simp [Framework.Velocities, Space, Module.finrank_pi_fintype] at h ⊢
  change finrank ℝ l.range = _
  omega

theorem rational_near (hr : P.nullity = 6)
    (hh : ∀ a, P.edge (ends a).1 (ends a).2)
    (he : ∀ i j, P.edge i j → ∃ a, ends a = (i, j) ∨ ends a = (j, i))
    (hcard : Fintype.card A + Fintype.card (Incident P) + 6 =
      3 * Fintype.card V + 3 * Fintype.card F)
    {W : Set (Framework.Velocities 3 V F)} (hW : W ∈ 𝓝 (P.p, P.a)) :
    ∃ x ∈ W, (eqns P ends x).2 = (eqns P ends (P.p, P.a)).2 ∧
      ∀ i j, P.edge i j → ∃ q : ℚ, dist (x.1 i) (x.1 j) = q := by
  have h := strictDerivative_slice_nhds
    (eqns_deriv P ends (P.p, P.a)) (eqns_surj P ends hr hh he hcard) hW
  let square (q : A → ℝ) (a : A) := (1 / 2 : ℝ) * q a ^ 2
  have hcont : Continuous square := continuous_pi fun a => by
    change Continuous (fun q : A → ℝ => (1 / 2 : ℝ) * q a ^ 2)
    fun_prop
  let len (x : Framework.Velocities 3 V F) (a : A) :=
    dist (x.1 (ends a).1) (x.1 (ends a).2)
  have hlen (x : Framework.Velocities 3 V F) : (eqns P ends x).1 = square (len x) := by
    funext a
    let y := x.1 (ends a).1 - x.1 (ends a).2
    change (1 / 2 : ℝ) * ⟪y, y⟫_ℝ = (1 / 2 : ℝ) * (dist _ _) ^ 2
    rw [real_inner_self_eq_norm_sq, dist_eq_norm]
  rw [hlen] at h
  have hpre := hcont.continuousAt (x := len (P.p, P.a)) |>.preimage_mem_nhds h
  obtain ⟨U, hU, ho, hu⟩ := mem_nhds_iff.mp hpre
  obtain ⟨q, hq⟩ := exists_rational_profile ho ⟨_, hu⟩
  obtain ⟨x, hx, hx'⟩ := hU hq
  have hx₂ := congrArg Prod.snd hx'
  refine ⟨x, hx, hx₂, fun i j hij => ?_⟩
  obtain ⟨a, ha⟩ := he i j hij
  have e := congrFun (congrArg Prod.fst hx') a
  change (eqns P ends x).1 a = square (fun a => (q a : ℝ)) a at e
  rw [hlen] at e
  have hs : (len x a) ^ 2 = (|(q a : ℝ)|) ^ 2 := by
    dsimp [square] at e
    rw [sq_abs]
    linarith
  have hd : len x a = |(q a : ℝ)| := sq_eq_sq₀ dist_nonneg (abs_nonneg _) |>.mp hs
  refine ⟨|q a|, ?_⟩
  rw [Rat.cast_abs, ← hd]
  rcases ha with ha | ha <;> simp [len, ha, dist_comm]

end OMA.Mo232258

namespace OMA.Mo232258
open Set Module ProjectiveRigidity ProjectiveRigidity.Polytope
open scoped Classical InnerProductSpace
variable {V F : Type*} [Fintype V] [Fintype F] (P : Framework 3 V F)
variable (h : P.ConvexRealization)

abbrev polar := P.polarBase (by decide : 0 < 3) h

def topFace (f : F) : (polar P h).Face :=
  ⟨P.facetLabels f, P.outward f, fun i hi => P.outward_eq h f i hi,
    fun i hi => P.outward_lt h f i hi⟩

theorem topFace_dim (f : F) : dim (topFace P h f) = 0 := by
  have e : tangent (topFace P h f) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    exact fun x hx => P.centered_facet_total h f x (mem_tangent.mp hx)
  simp [dim, e]

def topIndex (f : F) : ThreeFace (polar P h) :=
  ⟨topFace P h f, by simpa [topFace_dim] using rank_dim (topFace P h f)⟩

def facetEquiv : F ≃ ThreeFace (polar P h) :=
  Equiv.ofBijective (topIndex P h) ⟨fun _ _ eq =>
    h.2.2.2.2.1 (congrArg (fun T : ThreeFace (polar P h) => T.val.val) eq), fun T => by
      have hd : dim T.val = 0 := by have := rank_dim T.val; have := T.property; omega
      obtain ⟨f, _, hf⟩ := P.base_facet _ h T.val hd
      exact ⟨f, Subtype.ext (Subtype.ext hf.symm)⟩⟩

def incidentEquiv : Incident P ≃ Incidence (polar P h) where
  toFun b := ⟨(b.val.2, facetEquiv P h b.val.1), b.property⟩
  invFun c :=
    ⟨((facetEquiv P h).symm c.val.2, c.val.1), by
      have e := c.property
      rw [← (facetEquiv P h).apply_symm_apply c.val.2] at e
      exact e⟩
  left_inv b := by simp
  right_inv b := by simp

theorem rank_ge_two {T : (polar P h).Face} {i j : V} (hi : i ∈ T.val) (hj : j ∈ T.val) (ne : i ≠ j) :
    2 ≤ rank T := by
  have hle := (vertex_le i T).mpr hi
  have hlt : (polar P h).vertex i < T := lt_of_le_not_ge hle (fun ge => by
    have m := ge hj
    exact ne.symm (by simpa [vertex] using m))
  have r := rank_lt hlt
  rw [rank_vertex] at r
  omega

theorem active_support (n : E) (hn : n ≠ 0) (i : V) (hi : i ∈ P.supportVertices n) :
    ∃ T : (polar P h).Face, T.val = P.supportVertices n := by
  let c := ⟪P.centered i, n⟫_ℝ
  have hl (j : V) : ⟪P.centered j, n⟫_ℝ ≤ c := by
    simpa only [c, Framework.centered, inner_sub_left, real_inner_comm _ n,
      sub_le_sub_iff_right] using hi j
  obtain ⟨j,hj⟩ := P.centered_positive h n hn
  have hpos : 0 < c := hj.trans_le (hl j)
  have he (j : V) : j ∈ P.supportVertices n ↔ ⟪P.centered j, n⟫_ℝ = c := by
    have e : ⟪P.centered j,n⟫_ℝ = c ↔ ⟪n,P.p j⟫_ℝ = ⟪n,P.p i⟫_ℝ := by
      simp only [c, Framework.centered, inner_sub_left, real_inner_comm _ n, sub_left_inj]
    exact ⟨fun hj => e.mpr ((hi j).antisymm (hj i)), fun he k => (hi k).trans_eq (e.mp he).symm⟩
  refine ⟨⟨P.supportVertices n, c⁻¹ • n, ?_, ?_⟩, rfl⟩
  · intro j hj
    change ⟪P.centered j, c⁻¹ • n⟫_ℝ = 1
    rw [real_inner_smul_right, (he j).mp hj, inv_mul_cancel₀ hpos.ne']
  · intro j hj
    change ⟪P.centered j, c⁻¹ • n⟫_ℝ < 1
    rw [real_inner_smul_right, ← div_eq_inv_mul, div_lt_one hpos]
    exact (hl j).lt_of_ne (fun eq => hj ((he j).mpr eq))

theorem support_zero : P.supportVertices (0 : E) = univ := by
  ext i
  simp [Framework.supportVertices]

theorem edge_has_face (i j : V) (he : P.edge i j) :
    ∃ e : TwoFace (polar P h), e.val.val = {i,j} := by
  obtain ⟨ne, n, ns⟩ := (h.2.2.2.1 i j).mp he
  have hn : n ≠ 0 := by
    rintro rfl
    rw [support_zero] at ns
    have hs : range P.p = ({P.p i, P.p j} : Set E) := by rw [← image_univ, ns, image_pair]
    have hv : vectorSpan ℝ (range P.p) = ⊤ := by rw [← direction_affineSpan, h.2.1, AffineSubspace.direction_top]
    rw [hs, vectorSpan_pair] at hv
    have hr := congrArg (fun s : Submodule ℝ E => finrank ℝ s) hv
    simp [Space, E] at hr
    rw [finrank_span_singleton (sub_ne_zero.mpr (h.1.ne ne))] at hr
    omega
  obtain ⟨T, hT⟩ := active_support P h n hn i (by simp [ns])
  rw [ns] at hT
  have hb := rank_ge_two P h (T := T) (i := i) (j := j) (by simp [hT]) (by simp [hT]) ne
  have ha : rank T ≤ 2 := by
    rw [rank, flat, hT, image_pair]
    refine (finrank_span_le_card _).trans ?_
    simpa using Finset.card_insert_le ((polar P h).p i) ({(polar P h).p j} : Finset E)
  exact ⟨⟨T, le_antisymm ha hb⟩, hT⟩

theorem edge_of_face (e : TwoFace (polar P h)) {i j : V} (ne : i ≠ j) (he : e.val.val = {i,j}) :
    P.edge i j :=
  (h.2.2.2.1 i j).mpr ⟨ne, point e.val, (P.base_support _ h e.val i (by simp [he])).trans he⟩

def sharedFace (S T : (polar P h).Face) : (polar P h).Face :=
  ⟨S.val ∩ T.val, (1 / 2 : ℝ) • (point S + point T), by
    rintro i ⟨hi, hj⟩
    rw [real_inner_smul_right, inner_add_right, on_plane hi, on_plane hj]
    norm_num, by
    intro i hi
    change ⟪(polar P h).p i, (1 / 2 : ℝ) • (point S + point T)⟫_ℝ < 1
    rw [real_inner_smul_right, inner_add_right]
    by_cases hs : i ∈ S.val
    · have ht := below (show i ∉ T.val from fun ht => hi ⟨hs, ht⟩)
      rw [on_plane hs]
      linarith
    · linarith [below hs, plane_le T i]⟩

include h in
theorem edge_two_facets (i j : V) :
    P.edge i j ↔ i ≠ j ∧ ∃ f g : F, f ≠ g ∧
      P.incident f i ∧ P.incident f j ∧ P.incident g i ∧ P.incident g j := by
  constructor
  · intro he
    obtain ⟨e, eq⟩ := edge_has_face P h i j he
    have he₁ : i ∈ e.val.val := by simp [eq]
    have he₂ : j ∈ e.val.val := by simp [eq]
    have hc : 1 < Fintype.card (Upper e) := by rw [card_upper]; decide
    obtain ⟨f,g,hfg⟩ := Fintype.one_lt_card_iff.mp hc
    let b := facetEquiv P h
    have hf : topIndex P h (b.symm f.val) = f.val := b.apply_symm_apply f.val
    have hg : topIndex P h (b.symm g.val) = g.val := b.apply_symm_apply g.val
    have mf (v : V) (hv : v ∈ e.val.val) : P.incident (b.symm f.val) v := by
      change v ∈ (topIndex P h _).val.val
      rw [hf]
      exact f.property hv
    have mg (v : V) (hv : v ∈ e.val.val) : P.incident (b.symm g.val) v := by
      change v ∈ (topIndex P h _).val.val
      rw [hg]
      exact g.property hv
    refine ⟨((h.2.2.2.1 i j).mp he).1, b.symm f.val, b.symm g.val, ?_,
      mf i he₁, mf j he₂, mg i he₁, mg j he₂⟩
    exact b.symm.injective.ne (fun eq => hfg (Subtype.ext eq))
  · rintro ⟨ne, f, g, hfg, hfi, hfj, hgi, hgj⟩
    let S := topFace P h f
    let T := topFace P h g
    let C := sharedFace P h S T
    have hi : i ∈ C.val := ⟨hfi,hgi⟩
    have hj : j ∈ C.val := ⟨hfj,hgj⟩
    have hc : rank C = 2 := by
      have hle : C ≤ S := inter_subset_left
      have hlt : C < S := lt_of_le_not_ge hle fun hrev => by
        have st : S ≤ T := fun _ hx => (hrev hx).2
        have he := eq_of_rank st (by
          change rank (topIndex P h g).val ≤ rank (topIndex P h f).val
          rw [(topIndex P h g).property, (topIndex P h f).property])
        exact hfg (h.2.2.2.2.1 (congrArg Subtype.val he))
      have hr := rank_lt hlt
      have hl := rank_ge_two P h hi hj ne
      change rank C < rank (topIndex P h f).val at hr
      rw [(topIndex P h f).property] at hr
      omega
    let e : TwoFace (polar P h) := ⟨C,hc⟩
    obtain ⟨x,y,_,eq⟩ := choose_pair_of_rank_two e
    change C.val = {x,y} at eq
    rw [eq, mem_insert_iff, mem_singleton_iff] at hi hj
    apply edge_of_face P h e ne
    change C.val = _
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact (ne (hi.trans hj.symm)).elim
    · rw [hi, hj, eq]
    · rw [hi, hj, eq, pair_comm]
    · exact (ne (hi.trans hj.symm)).elim

def edgeEnds (e : TwoFace (polar P h)) : V × V :=
  let he := choose_pair_of_rank_two e
  (he.choose, he.choose_spec.choose)

theorem edgeEnds_spec (e : TwoFace (polar P h)) :
    (edgeEnds P h e).1 ≠ (edgeEnds P h e).2 ∧
      e.val.val = {(edgeEnds P h e).1,(edgeEnds P h e).2} :=
  (choose_pair_of_rank_two e).choose_spec.choose_spec

theorem edgeEnds_edge (e : TwoFace (polar P h)) : P.edge (edgeEnds P h e).1 (edgeEnds P h e).2 :=
  edge_of_face P h e (edgeEnds_spec P h e).1 (edgeEnds_spec P h e).2

theorem edgeEnds_cover (i j : V) (he : P.edge i j) :
    ∃ e, edgeEnds P h e = (i,j) ∨ edgeEnds P h e = (j,i) := by
  obtain ⟨e, he'⟩ := edge_has_face P h i j he
  have h₁ := (edgeEnds_spec P h e).1
  have eq := (edgeEnds_spec P h e).2.symm.trans he'
  let b := edgeEnds P h e
  have hx : b.1 = i ∨ b.1 = j := by
    have hb : b.1 ∈ ({i,j} : Set V) := by rw [← eq]; simp [b]
    simpa only [mem_insert_iff,mem_singleton_iff] using hb
  have hy : b.2 = i ∨ b.2 = j := by
    have hb : b.2 ∈ ({i,j} : Set V) := by rw [← eq]; simp [b]
    simpa only [mem_insert_iff,mem_singleton_iff] using hb
  refine ⟨e, ?_⟩
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (h₁ (hx.trans hy.symm)).elim
  · exact Or.inl (Prod.ext hx hy)
  · exact Or.inr (Prod.ext hx hy)
  · exact (h₁ (hx.trans hy.symm)).elim

end OMA.Mo232258

namespace ProjectiveRigidity.Polytope
open Set Module
open scoped Classical InnerProductSpace BigOperators
variable {V : Type*} [Fintype V] {P : Polytope 3 V}

abbrev Local (P : Polytope 3 V) (v : V) := Link (P.vertex v)

def localEdge {v : V} (e : Local P v) : TwoFace P :=
  ⟨e.val, e.property.2.trans (by rw [rank_vertex])⟩

def atVertex (e : TwoFace P) (v : V) (hv : v ∈ e.val.val) : Local P v :=
  ⟨e.val, (vertex_le _ _).mpr hv, by rw [e.property, rank_vertex]⟩

theorem local_mem {v : V} (e : Local P v) : v ∈ e.val.val :=
  (vertex_le _ _).mp e.property.1

theorem vertex_dim (v : V) : dim (P.vertex v) = 2 := by
  have h := rank_dim (P.vertex v)
  rw [rank_vertex] at h
  omega

theorem points_injective (P : Polytope 3 V) : Function.Injective P.p := by
  intro i j h
  by_contra ne
  obtain ⟨n, hi, hl⟩ := P.exposed i
  exact (hl j (Ne.symm ne)).ne (h ▸ hi)

def farEnd {v : V} (e : Local P v) : V := (new_label e.property.lt).choose

theorem farEnd_mem {v : V} (e : Local P v) : farEnd e ∈ e.val.val :=
  (new_label e.property.lt).choose_spec.1

theorem farEnd_ne {v : V} (e : Local P v) : farEnd e ≠ v := by
  have h := (new_label e.property.lt).choose_spec.2
  change farEnd e ∉ (P.vertex v).val at h
  simpa [vertex] using h

theorem local_pair {v : V} (e : Local P v) : e.val.val = {v, farEnd e} := by
  obtain ⟨i,j,ne,eq⟩ := choose_pair_of_rank_two (localEdge e)
  change e.val.val = {i,j} at eq
  have h1 := local_mem e
  have h2 := farEnd_mem e
  rw [eq, mem_insert_iff, mem_singleton_iff] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact (farEnd_ne e (h2.trans h1.symm)).elim
  · exact eq.trans (congrArg₂ (fun a b : V => ({a,b} : Set V)) h1 h2).symm
  · exact eq.trans ((congrArg₂ (fun a b : V => ({a,b} : Set V)) h2 h1).symm.trans (pair_comm _ _))
  · exact (farEnd_ne e (h2.trans h1.symm)).elim

def sweepHeight (u : Space 3) (v : V) : ℝ := ⟪P.p v, u⟫_ℝ

def tilt (u : Space 3) (v : V) : Space 3 :=
  u - sweepHeight (P := P) u v • point (P.vertex v)

theorem tilt_tangent (u : Space 3) (v : V) : tilt (P := P) u v ∈ tangent (P.vertex v) := by
  apply mem_tangent.mpr
  intro i hi
  have e : i = v := by simpa [vertex] using hi
  rw [tilt, inner_sub_right, real_inner_smul_right, on_plane hi, mul_one, sweepHeight, e, sub_self]

def slope (u : Space 3) (v : V) (e : Local P v) : ℝ :=
  ⟪site e, tilt (P := P) u v⟫_ℝ

theorem slope_vec (u : Space 3) (v : V) (e : Local P v) :
    slope u v e = ⟪site e - ⟪site e, point (P.vertex v)⟫_ℝ • P.p v, u⟫_ℝ := by
  simp [slope, tilt, sweepHeight, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, mul_comm]

theorem sweep_generic (P : Polytope 3 V) :
    ∃ u : Space 3, Function.Injective (sweepHeight (P := P) u) ∧
      ∀ v, Function.Injective (slope (P := P) u v) := by
  let loc (v : V) (i : Local P v) := site i - ⟪site i, point (P.vertex v)⟫_ℝ • P.p v
  have hloc (v : V) : Function.Injective (loc v) := by
    intro i j eq
    by_contra hne
    let x := point i.val - point (P.vertex v)
    have hx : ⟪P.p v,x⟫_ℝ = 0 := mem_tangent.mp (point_sub_mem i.property.1) v
      (by simp [vertex])
    have e := congrArg (fun y : Space 3 => ⟪y,x⟫_ℝ) eq
    dsimp only [loc] at e
    simp only [inner_sub_left, real_inner_smul_left, hx, mul_zero, sub_zero] at e
    exact (e.symm.trans (site_on i le_rfl)).not_lt
      ((site_vertex_support i).2.2 j (Ne.symm hne) (Ne.symm hne))
  let A := {b : V × V // b.1 ≠ b.2}
  let B := Σ v : V, {b : Local P v × Local P v // b.1 ≠ b.2}
  let f : A ⊕ B → Space 3 := Sum.elim
    (fun a => P.p a.val.1 - P.p a.val.2)
    (fun a => loc a.1 a.2.val.1 - loc a.1 a.2.val.2)
  have hf (a : A ⊕ B) : f a ≠ 0 := by
    cases a with
    | inl a => exact sub_ne_zero.mpr (P.points_injective.ne a.property)
    | inr a => exact sub_ne_zero.mpr ((hloc a.1).ne a.2.property)
  obtain ⟨L, hL⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) f hf
  let u : Space 3 := (InnerProductSpace.toDual ℝ (Space 3)).symm L.toContinuousLinearMap
  have hn (a : A ⊕ B) : ⟪f a,u⟫_ℝ ≠ 0 := by
    rw [real_inner_comm, show ⟪u, f a⟫_ℝ = L (f a) from
      InnerProductSpace.toDual_symm_apply]
    exact hL a
  refine ⟨u, fun i j eq => ?_, fun v i j eq => ?_⟩
  · by_contra hne
    have h := hn (.inl ⟨(i,j),hne⟩)
    change ⟪P.p i - P.p j,u⟫_ℝ ≠ 0 at h
    exact h (by rw [inner_sub_left, sub_eq_zero]; exact eq)
  · by_contra hne
    have h := hn (.inr ⟨v,⟨(i,j),hne⟩⟩)
    change ⟪loc v i - loc v j,u⟫_ℝ ≠ 0 at h
    exact h (by rw [inner_sub_left, sub_eq_zero]; simpa only [slope_vec] using eq)

theorem slope_neg (u : Space 3) (v : V) (e : Local P v) : slope (-u) v e = -slope u v e := by
  simp only [slope_vec, inner_neg_right]

theorem ratio_threshold (u : Space 3) {v w : V} (hne : w ≠ v) :
    sweepHeight (P := P) u v < ratio (P.vertex v) w (tilt (P := P) u v) ↔
      sweepHeight (P := P) u v < sweepHeight (P := P) u w := by
  have h : w ∉ (P.vertex v).val := by simpa [vertex]
  rw [ratio, lt_div_iff₀ (slack_pos h), slack, tilt, inner_sub_right, real_inner_smul_right]
  change _ * (1 - _) < sweepHeight (P := P) u w - _ ↔ _
  constructor <;> intro e <;> linarith

theorem slope_threshold (u : Space 3) {v : V} (e : Local P v) :
    sweepHeight (P := P) u v < slope u v e ↔
      sweepHeight (P := P) u v < sweepHeight (P := P) u (farEnd e) := by
  rw [slope, site_pair, ← ratio_step e (farEnd_mem e)
    (by simpa [vertex] using farEnd_ne e) (tilt_tangent u v)]
  exact ratio_threshold u (farEnd_ne e)

theorem local_improve (u : Space 3) {v : V} (i j : Local P v) (h : slope u v i < slope u v j) :
    ∃ e : Link i.val, slope u v i < slope u v (other i e) := by
  simp only [slope, site_pair] at h ⊢
  obtain ⟨e, _, he⟩ := improving_neighbor (by rw [vertex_dim]) (.inl (fun _ => trivial))
    (i := i) (j := j) trivial trivial (tilt_tangent u v) h
  exact ⟨e, he⟩

theorem local_decrease (u : Space 3) {v : V} (i j : Local P v) (h : slope u v j < slope u v i) :
    ∃ e : Link i.val, slope u v (other i e) < slope u v i := by
  obtain ⟨e, he⟩ := local_improve (-u) i j (by simpa only [slope_neg, neg_lt_neg_iff] using h)
  exact ⟨e, by simpa only [slope_neg, neg_lt_neg_iff] using he⟩

theorem upward_exists (u : Space 3) (v : V)
    (h : ∃ w, sweepHeight (P := P) u v < sweepHeight (P := P) u w) :
    ∃ e : Local P v, sweepHeight (P := P) u v < slope u v e := by
  obtain ⟨w, hw⟩ := h
  have ne : w ≠ v := fun e => hw.ne (congrArg (sweepHeight u) e.symm)
  by_cases hz : tilt (P := P) u v = 0
  · obtain ⟨e⟩ := link_nonempty (S := P.vertex v) (by rw [vertex_dim]; decide)
    have ha := (ratio_threshold u ne).mpr hw
    rw [hz, ratio, inner_zero_right, zero_div] at ha
    exact ⟨e, by simpa only [slope, hz, inner_zero_right] using ha⟩
  · obtain ⟨e, _, he⟩ := first_contact (tilt_tangent u v) hz
    rw [← site_pair] at he
    exact ⟨e, ((ratio_threshold u ne).mpr hw).trans_le
      (he w (by simpa [vertex] using ne))⟩

theorem upward_in_facet (u : Space 3) (v : V) (f : ThreeFace P) (hv : v ∈ f.val.val)
    (h : ∃ w ∈ f.val.val, sweepHeight (P := P) u v < sweepHeight (P := P) u w) :
    ∃ e : Local P v, e.val ≤ f.val ∧ sweepHeight (P := P) u v < slope u v e := by
  obtain ⟨w, hw, hlt⟩ := h
  have ne : w ≠ v := fun e => hlt.ne (congrArg (sweepHeight u) e.symm)
  have hne : w ∉ (P.vertex v).val := by simpa [vertex] using ne
  have hlt' : P.vertex v < f.val := lt_of_le_not_ge ((vertex_le _ _).mpr hv) (fun h' => hne (h' hw))
  obtain ⟨e, he, hm⟩ := maximizing_link hlt' (tilt_tangent u v)
  exact ⟨e, he, ((ratio_threshold u ne).mpr hlt).trans_le ((hm w ⟨hw,hne⟩).trans_eq
    (site_pair _ _).symm)⟩


abbrev Up (u : Space 3) (v : V) :=
  {i : Local P v // sweepHeight (P := P) u v < slope u v i}

abbrev MinFacet (u : Space 3) (v : V) :=
  {f : ThreeFace P // v ∈ f.val.val ∧ ∀ w ∈ f.val.val,
    sweepHeight (P := P) u v ≤ sweepHeight (P := P) u w}

abbrev Forward (u : Space 3) (v : V) :=
  Σ i : Up (P := P) u v, {e : Link i.val.val // slope u v i.val < slope u v (other i.val e)}

theorem all_up_of_min (u : Space 3) (hinj : Function.Injective (sweepHeight (P := P) u))
    {v : V} (f : MinFacet (P := P) u v) (i : Local P v) (hi : i.val ≤ f.val.val) :
    sweepHeight (P := P) u v < slope u v i :=
  (slope_threshold u i).mpr (lt_of_le_of_ne (f.property.2 _ (hi (farEnd_mem i)))
    (fun e => farEnd_ne i (hinj e.symm)))

theorem min_of_all_up (u : Space 3) (v : V) (f : ThreeFace P) (hv : v ∈ f.val.val)
    (hi : ∀ i : Local P v, i.val ≤ f.val → sweepHeight (P := P) u v < slope u v i) :
    ∀ w ∈ f.val.val, sweepHeight (P := P) u v ≤ sweepHeight (P := P) u w := by
  intro w hw
  by_contra! h
  have hn : sweepHeight (P := P) (-u) v < sweepHeight (P := P) (-u) w := by
    simpa only [sweepHeight, inner_neg_right, neg_lt_neg_iff] using h
  obtain ⟨i, hi', hlt⟩ := upward_in_facet (-u) v f hv ⟨w, hw, hn⟩
  have negH : sweepHeight (P := P) (-u) v = -sweepHeight (P := P) u v := inner_neg_right ..
  rw [slope_neg, negH, neg_lt_neg_iff] at hlt
  exact hlt.not_gt (hi i hi')

def forwardTop (u : Space 3) (v : V) (a : Forward (P := P) u v) : ThreeFace P :=
  ⟨a.2.val.val, by
    rw [a.2.val.property.2]
    have e : rank a.1.val.val = 2 := (localEdge a.1.val).property
    rw [e]⟩

def forwardToFacet (u : Space 3) (v : V) (a : Forward (P := P) u v) : MinFacet (P := P) u v := by
  have mem : v ∈ (forwardTop u v a).val.val := a.2.val.property.1 (local_mem a.1.val)
  refine ⟨forwardTop u v a, mem, min_of_all_up u v _ mem (fun j h => ?_)⟩
  rcases intermediate a.1.val a.2.val h with e | e
  · exact e.symm ▸ a.1.property
  · exact e.symm ▸ a.1.property.trans a.2.property

def forwardEquiv (u : Space 3) (hinj : Function.Injective (sweepHeight (P := P) u))
    (hslope : ∀ v, Function.Injective (slope (P := P) u v)) (v : V) :
    Forward (P := P) u v ≃ MinFacet (P := P) u v :=
  Equiv.ofBijective (forwardToFacet u v) ⟨by
    rintro ⟨⟨i,hi⟩,⟨U,hU⟩⟩ ⟨⟨j,hj⟩,⟨W,hW⟩⟩ eq
    have hval : U.val = W.val := congrArg (fun f : MinFacet (P := P) u v => f.val.val) eq
    have jle : j.val ≤ U.val := hval.symm ▸ W.property.1
    rcases intermediate i U jle with h | h
    · subst j
      have e : U = W := Subtype.ext hval
      subst W
      rfl
    · subst j
      have e : W = back i U := Subtype.ext hval.symm
      rw [e, other_back] at hW
      exact (lt_asymm hU hW).elim, by
    intro f
    have hle : P.vertex v ≤ f.val.val := (vertex_le v f.val.val).mpr f.property.1
    have hlt := lt_of_le_of_ne hle fun eq => by
      have hr := f.val.property
      rw [← eq, rank_vertex] at hr
      omega
    obtain ⟨i, hi⟩ := link_below hlt
    let U : Link i.val := ⟨f.val.val, hi, by
      have e : rank i.val = 2 := (localEdge i).property
      rw [f.val.property, e]⟩
    by_cases e : slope u v i < slope u v (other i U)
    · exact ⟨⟨⟨i, all_up_of_min u hinj f i hi⟩,⟨U,e⟩⟩, Subtype.ext (Subtype.ext rfl)⟩
    · have h := lt_of_le_of_ne (le_of_not_gt e) ((hslope v).ne (other_ne i U))
      have hu : slope u v (other i U) < slope u v (other (other i U) (back i U)) := by
        rwa [other_back]
      exact ⟨⟨⟨other i U, all_up_of_min u hinj f (other i U) (other_le i U)⟩,⟨back i U,hu⟩⟩,
        Subtype.ext (Subtype.ext rfl)⟩⟩

def globalEdgeEquiv (u : Space 3) (hinj : Function.Injective (sweepHeight (P := P) u)) :
    (Σ v : V, Up (P := P) u v) ≃ TwoFace P := by
  let f (s : Σ v : V, Up (P := P) u v) := localEdge s.2.val
  have min (s : Σ v : V, Up (P := P) u v) (w : V) (hw : w ∈ (f s).val.val) :
      sweepHeight (P := P) u s.1 ≤ sweepHeight (P := P) u w := by
    change w ∈ s.2.val.val.val at hw
    rw [local_pair, mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with hw | hw
    · rw [hw]
    · rw [hw]
      exact ((slope_threshold u s.2.val).mp s.2.property).le
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨v, i⟩ ⟨w, j⟩ eq
    have hv : v ∈ (f ⟨w,j⟩).val.val := eq ▸ local_mem i.val
    have hw : w ∈ (f ⟨v,i⟩).val.val := eq.symm ▸ local_mem j.val
    have h := hinj ((min ⟨v,i⟩ w hw).antisymm (min ⟨w,j⟩ v hv))
    change v = w at h
    subst w
    have e : i = j := Subtype.ext (Subtype.ext (congrArg (fun e : TwoFace P => e.val) eq))
    subst j
    rfl
  · intro e
    obtain ⟨v,hv,hm⟩ := Set.exists_min_image e.val.val (sweepHeight (P := P) u)
      (Set.toFinite _) (face_nonempty_of_rank_pos (by rw [e.property]; decide))
    let i : Local P v := atVertex e v hv
    have good : sweepHeight (P := P) u v < slope u v i :=
      (slope_threshold u i).mpr (lt_of_le_of_ne (hm _ (farEnd_mem i))
        (fun eq => farEnd_ne i (hinj eq.symm)))
    exact ⟨⟨v,⟨i,good⟩⟩,Subtype.ext rfl⟩

def globalFacetEquiv (u : Space 3) (hinj : Function.Injective (sweepHeight (P := P) u)) :
    (Σ v : V, MinFacet (P := P) u v) ≃ ThreeFace P := by
  refine Equiv.ofBijective (fun b => b.2.val) ⟨?_, ?_⟩
  · rintro ⟨v, i⟩ ⟨w, j⟩ (eq : i.val = j.val)
    have hv : v ∈ j.val.val.val := eq ▸ i.property.1
    have hw : w ∈ i.val.val.val := eq.symm ▸ j.property.1
    have e := hinj ((i.property.2 w hw).antisymm (j.property.2 v hv))
    subst w
    have h : i = j := Subtype.ext eq
    subst j
    rfl
  · intro f
    obtain ⟨v,hv,hm⟩ := Set.exists_min_image f.val.val (sweepHeight (P := P) u)
      (Set.toFinite _) (face_nonempty_of_rank_pos (by rw [f.property]; decide))
    exact ⟨⟨v,⟨f,hv,hm⟩⟩,rfl⟩

theorem height_neg (u : Space 3) (v : V) :
    sweepHeight (P := P) (-u) v = -sweepHeight (P := P) u v := inner_neg_right ..


end ProjectiveRigidity.Polytope

namespace ProjectiveRigidity.Polytope
open Set Module
open scoped Classical InnerProductSpace BigOperators
variable {V : Type*} [Fintype V] {P : Polytope 3 V}

theorem vertex_contribution (u : Space 3)
    (hinj : Function.Injective (sweepHeight (P := P) u))
    (hslope : ∀ v, Function.Injective (slope (P := P) u v))
    (low high : V) (hlo : ∀ v, sweepHeight (P := P) u low ≤ sweepHeight (P := P) u v)
    (hhi : ∀ v, sweepHeight (P := P) u v ≤ sweepHeight (P := P) u high) (v : V) :
    Fintype.card (MinFacet (P := P) u v) + (if v ≠ high then 1 else 0) =
      Fintype.card (Up (P := P) u v) + (if v = low then 1 else 0) := by
  have ne := link_nonempty (S := P.vertex v) (by rw [vertex_dim]; decide)
  obtain ⟨bot, _, hb⟩ := Set.exists_min_image (univ : Set (Local P v)) (slope u v)
    (Set.toFinite _) univ_nonempty
  obtain ⟨top, _, ht⟩ := Set.exists_max_image (univ : Set (Local P v)) (slope u v)
    (Set.toFinite _) univ_nonempty
  have high_iff : sweepHeight (P := P) u v < slope u v top ↔ v ≠ high := by
    constructor
    · intro h eq
      exact ((slope_threshold u top).mp h).not_ge (eq.symm ▸ hhi (farEnd top))
    · intro h
      have he : sweepHeight (P := P) u v < sweepHeight (P := P) u high :=
        lt_of_le_of_ne (hhi v) fun eq => h (hinj eq)
      obtain ⟨i, hi⟩ := upward_exists u v ⟨high,he⟩
      exact hi.trans_le (ht i (mem_univ _))
  have low_iff : sweepHeight (P := P) u v < slope u v bot ↔ v = low := by
    constructor
    · intro h
      by_contra hv
      have he : sweepHeight (P := P) u low < sweepHeight (P := P) u v :=
        lt_of_le_of_ne (hlo v) fun eq => hv (hinj eq).symm
      obtain ⟨i, hi⟩ := upward_exists (-u) v ⟨low, by
        simpa only [height_neg, neg_lt_neg_iff] using he⟩
      rw [height_neg, slope_neg, neg_lt_neg_iff] at hi
      exact hi.not_ge (h.trans_le (hb i (mem_univ _))).le
    · intro e
      exact (slope_threshold u bot).mpr (lt_of_le_of_ne (e.symm ▸ hlo (farEnd bot))
        (fun eq => farEnd_ne bot (hinj eq).symm))
  have degree (i : Local P v) : Fintype.card (Link i.val) = 2 :=
    card_link_one (by have := i.property.dim_eq; rw [vertex_dim] at this; omega)
  have count := OMA.Mo232258.countForward (J := fun i : Local P v => Link i.val) (fun i e => other i e)
    degree (fun i e => other_ne i e) (slope u v)
    (fun i j hh => local_improve u i j hh) (fun i j hh => local_decrease u i j hh) (hslope v)
    bot top (fun i => hb i (mem_univ _)) (fun i => ht i (mem_univ _)) (sweepHeight (P := P) u v)
  have fc := Fintype.card_congr (forwardEquiv u hinj hslope v)
  calc
    _ = Fintype.card (Forward (P := P) u v) + (if v ≠ high then 1 else 0) := by rw [fc]
    _ = _ := by simpa only [high_iff, low_iff] using! count

-- The height sweep groups edges and facets at their unique lowest vertex.
theorem euler_count (P : Polytope 3 V) [Nonempty V] :
    Fintype.card V + Fintype.card (ThreeFace P) = Fintype.card (TwoFace P) + 2 := by
  obtain ⟨u, hinj, hslope⟩ := sweep_generic P
  obtain ⟨low, _, hlo⟩ := Set.exists_min_image (univ : Set V) (sweepHeight (P := P) u)
    (Set.toFinite _) univ_nonempty
  obtain ⟨high, _, hhi⟩ := Set.exists_max_image (univ : Set V) (sweepHeight (P := P) u)
    (Set.toFinite _) univ_nonempty
  have ee := Fintype.card_congr (globalEdgeEquiv u hinj)
  have ef := Fintype.card_congr (globalFacetEquiv u hinj)
  rw [Fintype.card_sigma] at ee ef
  have ec := (Finset.sum_congr rfl (fun v _ =>
    vertex_contribution u hinj hslope low high (fun v => hlo v (mem_univ _))
      (fun v => hhi v (mem_univ _)) v) : (∑ v : V, _) = ∑ v : V, _)
  have s : (∑ v : V, if v ≠ high then (1 : ℕ) else 0) + 1 = Fintype.card V := by
    calc
      _ = (∑ v : V, if v ≠ high then (1 : ℕ) else 0) +
          ∑ v : V, if v = high then (1 : ℕ) else 0 := by simp
      _ = ∑ v : V, ((if v ≠ high then (1 : ℕ) else 0) + (if v = high then 1 else 0)) :=
        Finset.sum_add_distrib.symm
      _ = ∑ _ : V, 1 := Finset.sum_congr rfl fun v _ => by by_cases h : v = high <;> simp [h]
      _ = _ := by simp
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ee, ef] at ec
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at ec
  omega

end ProjectiveRigidity.Polytope

namespace OMA.Mo232258
open Set Filter Module OMA.S_mo_232258 ProjectiveRigidity
open scoped Classical InnerProductSpace Topology
variable {V F A : Type*} [Fintype V] [Fintype F] [Fintype A]

theorem supports_smul (p : V → E) (n : E) {t : ℝ} (ht : 0 < t) :
    supports p (t • n) = supports p n := by
  ext i
  simp only [supports, mem_setOf_eq, real_inner_smul_left, mul_le_mul_iff_right₀ ht]

theorem supports_mem_iff (p : V → E) {n : E} {i : V} (hi : i ∈ supports p n) (j : V) :
    j ∈ supports p n ↔ ⟪n, p j - p i⟫_ℝ = 0 := by
  rw [inner_sub_right, sub_eq_zero]
  exact ⟨fun h => (hi j).antisymm (h i), fun h z => (hi z).trans_eq h.symm⟩

theorem strict_at_support (p : V → E) {n : E} {i j : V} (hi : i ∈ supports p n)
    (hj : j ∉ supports p n) : ⟪n, p j - p i⟫_ℝ < 0 := by
  rw [inner_sub_right, sub_lt_zero]
  exact (hi j).lt_of_ne fun h => hj ((supports_mem_iff p hi j).mpr (by rw [inner_sub_right, h, sub_self]))

theorem closed_support_containment (B : Set V) :
    IsClosed {p : V → E | ∃ n : E, n ≠ 0 ∧ B ⊆ supports p n} := by
  let K := Metric.sphere (0 : E) 1
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let R : Set ((V → E) × K) := {z | ∀ i : B, ∀ j : V, ⟪(z.2 : E), z.1 j⟫_ℝ ≤ ⟪(z.2 : E), z.1 i⟫_ℝ}
  have hR : IsClosed R := by
    have e : R = ⋂ i : B, ⋂ j : V,
        {z : (V → E) × K | ⟪(z.2 : E), z.1 j⟫_ℝ ≤ ⟪(z.2 : E), z.1 i⟫_ℝ} := by
      ext z
      simp only [R, mem_iInter, mem_ofPred_eq]
    rw [e]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le (by fun_prop) (by fun_prop)
  convert isClosedMap_fst_of_compactSpace R hR using 1
  ext p
  constructor
  · rintro ⟨n, hn, hB⟩
    have hp : 0 < ‖n‖ := norm_pos_iff.mpr hn
    have hm : ‖n‖⁻¹ • n ∈ K := by
      change ‖n‖⁻¹ • n ∈ Metric.sphere (0 : E) 1
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    refine ⟨(p,⟨_,hm⟩), fun i => ?_, rfl⟩
    change (i : V) ∈ supports p (‖n‖⁻¹ • n)
    rw [supports_smul p n (inv_pos.mpr hp)]
    exact hB i.property
  · rintro ⟨⟨q,n⟩, hq, rfl⟩
    have hz := n.property
    change dist (n : E) 0 = 1 at hz
    refine ⟨n, fun eq => ?_, fun i hi j => hq ⟨i,hi⟩ j⟩
    simp [eq] at hz

theorem no_three_collinear {p : V → E} (hp : Function.Injective p)
    (hx : ∀ i, p i ∈ extremePoints ℝ (convexHull ℝ (range p))) {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ¬ Collinear ℝ ({p i,p j,p k} : Set E) := by
  have ht (a b c : V) (h : Wbtw ℝ (p a) (p b) (p c)) : b = a ∨ b = c := by
    have hr (j : V) := subset_convexHull ℝ (range p) (mem_range_self j)
    exact ((mem_extremePoints_iff_forall_segment.mp (hx b)).2 _ (hr a) _ (hr c)
      h.mem_segment).imp (fun e => hp e.symm) (fun e => hp e.symm)
  intro h
  rcases h.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact (ht i j k h).elim (fun e => hij e.symm) hjk
  · exact (ht j k i h).elim (fun e => hjk e.symm) (fun e => hik e.symm)
  · exact (ht k i j h).elim hik hij

theorem rank_triple (p : V → E) (hp : Function.Injective p)
    (hs : ∀ i, ∃ n : E, supports p n = {i}) {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    2 ≤ finrank ℝ (vectorSpan ℝ ({p i,p j,p k} : Set E)) := by
  have h := no_three_collinear hp (fun i => extreme_of_strict p i (hs i)) hij hik hjk
  rw [collinear_iff_finrank_le_one] at h
  omega

theorem kernel_rank {n : E} (hn : n ≠ 0) : finrank ℝ (innerₗ E n).ker = 2 := by
  have nz : innerₗ E n ≠ 0 := by
    intro h
    have e := LinearMap.congr_fun h n
    exact hn (inner_self_eq_zero.mp e)
  have h := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  rw [real_span_three] at h
  omega

theorem support_span_le (p : V → E) (n : E) {i : V} (hi : i ∈ supports p n) :
    vectorSpan ℝ (p '' supports p n) ≤ (innerₗ E n).ker := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ (mem_image_of_mem p hi), Submodule.span_le]
  rintro _ ⟨_,⟨j,hj,rfl⟩,rfl⟩
  exact (supports_mem_iff p hi j).mp hj

theorem support_rank (p : V → E) {n : E} (hn : n ≠ 0)
    (hp : Function.Injective p) (hs : ∀ i, ∃ m : E, supports p m = {i})
    {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : i ∈ supports p n) (hj : j ∈ supports p n) (hk : k ∈ supports p n) :
    finrank ℝ (vectorSpan ℝ (p '' supports p n)) + 1 = 3 := by
  have h₀ := (Submodule.finrank_mono (support_span_le p n hi)).trans_eq (kernel_rank hn)
  have sub : ({p i,p j,p k} : Set E) ⊆ p '' supports p n := by
    simp [insert_subset_iff, mem_image_of_mem p hi, mem_image_of_mem p hj, mem_image_of_mem p hk]
  have h₁ := (rank_triple p hp hs hij hik hjk).trans
    (Submodule.finrank_mono (vectorSpan_mono ℝ sub))
  omega

theorem has_triple (p : V → E) (B : Set V)
    (h : 2 ≤ finrank ℝ (vectorSpan ℝ (p '' B))) :
    ∃ i ∈ B, ∃ j ∈ B, ∃ k ∈ B, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  by_contra! h'
  by_cases hb : B.Nonempty
  · obtain ⟨i, hi⟩ := hb
    by_cases hd : ∃ j ∈ B, i ≠ j
    · obtain ⟨j,hj,hij⟩ := hd
      have le : B ⊆ {i,j} := by
        intro k hk
        rw [mem_insert_iff, mem_singleton_iff]
        by_contra! he
        exact he.2 (h' i hi j hj k hk hij (Ne.symm he.1)).symm
      have hh := Submodule.finrank_mono (vectorSpan_mono ℝ (image_mono (f := p) le))
      rw [image_pair, vectorSpan_pair] at hh
      have hb : finrank ℝ (ℝ ∙ (p i - p j)) ≤ 1 := by
        simpa using (finrank_span_le_card (R := ℝ) ({p i - p j} : Set E))
      exact (by decide : ¬ 2 ≤ 1) ((h.trans hh).trans hb)
    · have le' : B ⊆ {i} := by
        intro j hj
        exact Set.mem_singleton_iff.mpr (by by_contra h; exact hd ⟨j,hj,Ne.symm h⟩)
      have hh := Submodule.finrank_mono (vectorSpan_mono ℝ (image_mono (f := p) le'))
      rw [image_singleton, vectorSpan_singleton, finrank_bot] at hh
      omega
  · rw [not_nonempty_iff_eq_empty.mp hb, image_empty, vectorSpan_empty, finrank_bot] at h
    omega

theorem same_support_of_triple (p : V → E) (hp : Function.Injective p)
    (hs : ∀ i, ∃ n : E, supports p n = {i})
    {i j k : V} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {n m : E} (hn : n ≠ 0) (hm : m ≠ 0)
    (h₁ : ({i,j,k} : Set V) ⊆ supports p n) (h₂ : ({i,j,k} : Set V) ⊆ supports p m) :
    supports p n = supports p m := by
  let D := vectorSpan ℝ ({p i,p j,p k} : Set E)
  have sub (B : Set V) (hb : ({i,j,k} : Set V) ⊆ B) : D ≤ vectorSpan ℝ (p '' B) := by
    apply vectorSpan_mono ℝ
    simpa only [image_insert_eq, image_singleton] using image_mono (f := p) hb
  have eq (a : E) (ha : a ≠ 0) (hB : ({i,j,k} : Set V) ⊆ supports p a) :
      D = (innerₗ E a).ker :=
    Submodule.eq_of_le_of_finrank_le ((sub _ hB).trans (support_span_le p a
      (hB (show i ∈ ({i,j,k} : Set V) by simp))))
      ((kernel_rank ha).le.trans (rank_triple p hp hs hij hik hjk))
  have e := (eq n hn h₁).symm.trans (eq m hm h₂)
  ext v
  rw [supports_mem_iff p (h₁ (show i ∈ ({i,j,k} : Set V) by simp)),
    supports_mem_iff p (h₂ (show i ∈ ({i,j,k} : Set V) by simp))]
  change p v - p i ∈ (innerₗ E n).ker ↔ p v - p i ∈ (innerₗ E m).ker
  rw [e]

theorem span_eventually (p : V → E) (hp : affineSpan ℝ (range p) = ⊤) :
    ∀ᶠ q : V → E in 𝓝 p, affineSpan ℝ (range q) = ⊤ := by
  obtain ⟨B, hB, hs, hI⟩ := exists_affineIndependent ℝ E (range p)
  letI : Fintype B := ((finite_range p).subset hB).fintype
  choose label hl using fun x : B => hB x.property
  have ep : (fun i : B => p (label i)) = Subtype.val := funext hl
  have ha : affineSpan ℝ (range fun i : B => p (label i)) = ⊤ := by
    rw [ep, Subtype.range_coe_subtype]
    exact hs.trans hp
  have hp' : AffineIndependent ℝ (fun i : B => p (label i)) := ep.symm ▸ hI
  have hc := (hp'.affineSpan_eq_top_iff_card_eq_finrank_add_one).mp ha
  have hcont : Continuous (fun q : V → E => fun i : B => q (label i)) := by fun_prop
  have ev := hcont.continuousAt (x := p) |>.preimage_mem_nhds
    (isOpen_setOfPred_affineIndependent.mem_nhds hp')
  filter_upwards [ev] with q (hq : AffineIndependent ℝ (fun i : B => q (label i)))
  have he := (hq.affineSpan_eq_top_iff_card_eq_finrank_add_one).mpr hc
  exact top_unique (he ▸ affineSpan_mono ℝ (range_comp_subset_range _ _))


theorem vertex_support_eventually (p : V → E)
    (h : ∀ i, ∃ n : E, supports p n = {i}) :
    ∀ᶠ q : V → E in 𝓝 p, ∀ i, ∃ n : E, supports q n = {i} := by
  apply eventually_all.mpr
  intro i
  obtain ⟨n,hn⟩ := h i
  have hi : i ∈ supports p n := by simp [hn]
  have ev : ∀ᶠ q : V → E in 𝓝 p, ∀ j, j ≠ i → ⟪n,q j⟫_ℝ < ⟪n,q i⟫_ℝ := by
    apply eventually_all.mpr
    intro j
    by_cases he : j = i
    · exact Eventually.of_forall fun _ n => False.elim (n he)
    have hs := strict_at_support p hi (j := j) (by simp [hn,he])
    rw [inner_sub_right, sub_lt_zero] at hs
    have hh : ∀ᶠ q : V → E in 𝓝 p, ⟪n,q j⟫_ℝ < ⟪n,q i⟫_ℝ :=
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hs
    exact hh.mono fun _ h _ => h
  filter_upwards [ev] with q hq
  refine ⟨n, ?_⟩
  ext j
  rw [mem_singleton_iff]
  constructor
  · intro hj
    by_contra ne
    exact (hq j ne).not_ge (hj i)
  · rintro rfl k
    rcases eq_or_ne k j with e | e
    · simp [e]
    · exact (hq k e).le

theorem injective_of_vertex_support {p : V → E}
    (h : ∀ i, ∃ n : E, supports p n = {i}) : Function.Injective p := by
  intro i j e
  obtain ⟨n, hn⟩ := h j
  have hj : j ∈ supports p n := by simp [hn]
  have hi : i ∈ supports p n := fun k => e.symm ▸ hj k
  simpa [hn] using hi

variable (P : Framework 3 V F) (h : P.ConvexRealization)
include h

theorem bad_triples_eventually :
    ∀ᶠ q : V → E in 𝓝 P.p, ∀ i j k : V, i ≠ j → i ≠ k → j ≠ k →
      ∀ n : E, n ≠ 0 → ({i,j,k} : Set V) ⊆ supports q n →
      ∃ f : F, ({i,j,k} : Set V) ⊆ P.facetLabels f := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  by_cases good : ∃ f : F, ({i,j,k} : Set V) ⊆ P.facetLabels f
  · exact Eventually.of_forall fun _ _ _ _ _ _ _ => good
  by_cases pairwise : i ≠ j ∧ i ≠ k ∧ j ≠ k
  · have hmiss : P.p ∉ {p : V → E | ∃ n : E, n ≠ 0 ∧ ({i,j,k} : Set V) ⊆ supports p n} := by
      rintro ⟨n, hn, hs⟩
      have rk := support_rank P.p hn h.1 h.2.2.1 pairwise.1 pairwise.2.1 pairwise.2.2
        (hs (by simp)) (hs (by simp)) (hs (by simp))
      obtain ⟨f,hf⟩ := h.2.2.2.2.2.2 n rk
      exact good ⟨f, hf.symm ▸ hs⟩
    have ev : ∀ᶠ p : V → E in 𝓝 P.p, ¬ ∃ n : E, n ≠ 0 ∧ ({i,j,k} : Set V) ⊆ supports p n :=
      (closed_support_containment ({i,j,k} : Set V)).isOpen_compl.mem_nhds hmiss
    exact ev.mono fun _ hp _ _ _ n hn hs => False.elim (hp ⟨n,hn,hs⟩)
  · exact Eventually.of_forall fun _ hij hik hjk _ _ _ => False.elim (pairwise ⟨hij,hik,hjk⟩)

theorem strict_faces_eventually :
    ∀ᶠ x : Framework.Velocities 3 V F in 𝓝 (P.p,P.a),
      ∀ f i, ¬ P.incident f i → ⟪x.2 f, x.1 i - x.1 (P.root f)⟫_ℝ < 0 := by
  refine eventually_all.mpr fun f => eventually_all.mpr fun i => ?_
  by_cases hi : P.incident f i
  · exact Eventually.of_forall fun _ nh => False.elim (nh hi)
  have he : P.facetLabels f = supports P.p (P.a f) := (h.2.2.2.2.2.1 f).2.1
  have hr : P.root f ∈ P.facetLabels f := P.root_incident f
  have hroot : P.root f ∈ supports P.p (P.a f) := he ▸ hr
  have hzero := strict_at_support P.p hroot (j := i) (fun e => hi (show i ∈ P.facetLabels f from he.symm ▸ e))
  have hc : Continuous (fun x : Framework.Velocities 3 V F =>
      ⟪x.2 f, x.1 i - x.1 (P.root f)⟫_ℝ) := by fun_prop
  have hev : ∀ᶠ x : Framework.Velocities 3 V F in 𝓝 (P.p,P.a),
      ⟪x.2 f, x.1 i - x.1 (P.root f)⟫_ℝ < 0 :=
    (isOpen_lt hc continuous_const).mem_nhds hzero
  exact hev.mono fun _ hh _ => hh

theorem normalization_ne (ends : A → V × V) {x : Framework.Velocities 3 V F}
    (eq : (eqns P ends x).2 = (eqns P ends (P.p,P.a)).2) (f : F) :
    x.2 f ≠ 0 := by
  intro he
  have e := congrFun eq (⟨(f,P.root f), P.root_incident f⟩ : Incident P)
  change (if P.root f = P.root f then halfSquare (vnormal f) x else _) =
    (if P.root f = P.root f then halfSquare (vnormal f) (P.p,P.a) else _) at e
  simp only [if_pos rfl, halfSquare, smul_eq_mul] at e
  change (1 / 2 : ℝ) * ⟪x.2 f,x.2 f⟫_ℝ = (1 / 2 : ℝ) * ⟪P.a f,P.a f⟫_ℝ at e
  rw [he, inner_zero_left, real_inner_self_eq_norm_sq, (h.2.2.2.2.2.1 f).1] at e
  norm_num at e

theorem preserved_faces (ends : A → V × V) {x : Framework.Velocities 3 V F}
    (eq : (eqns P ends x).2 = (eqns P ends (P.p,P.a)).2)
    (hstrict : ∀ f i, ¬ P.incident f i → ⟪x.2 f, x.1 i - x.1 (P.root f)⟫_ℝ < 0)
    (f : F) : supports x.1 (x.2 f) = P.facetLabels f := by
  have he : P.facetLabels f = supports P.p (P.a f) := (h.2.2.2.2.2.1 f).2.1
  have hr : P.root f ∈ P.facetLabels f := P.root_incident f
  have hroot : P.root f ∈ supports P.p (P.a f) := he ▸ hr
  have zero (i : V) (hi : P.incident f i) : ⟪x.2 f, x.1 i - x.1 (P.root f)⟫_ℝ = 0 := by
    by_cases ei : i = P.root f
    · simp [ei]
    have e := congrFun eq (⟨(f,i), hi⟩ : Incident P)
    change (if i = P.root f then _ else ⟪x.2 f, x.1 i - x.1 (P.root f)⟫_ℝ) =
      (if i = P.root f then _ else ⟪P.a f, P.p i - P.p (P.root f)⟫_ℝ) at e
    rw [if_neg ei, if_neg ei] at e
    have hi' : i ∈ P.facetLabels f := hi
    exact e.trans ((supports_mem_iff P.p hroot i).mp (he ▸ hi'))
  have root : P.root f ∈ supports x.1 (x.2 f) := by
    intro j
    by_cases hj : P.incident f j
    · exact sub_nonpos.mp (by rw [← inner_sub_right]; exact (zero j hj).le)
    · exact sub_nonpos.mp (by rw [← inner_sub_right]; exact (hstrict f j hj).le)
  ext i
  rw [supports_mem_iff x.1 root]
  exact ⟨fun e => not_not.mp (fun hn => (hstrict f i hn).ne e), zero i⟩

theorem edge_graph_eventually (ends : A → V × V) :
    ∀ᶠ x : Framework.Velocities 3 V F in 𝓝 (P.p,P.a),
      (eqns P ends x).2 = (eqns P ends (P.p,P.a)).2 →
      affineSpan ℝ (range x.1) = ⊤ ∧ Function.Injective x.1 ∧
      (∀ i, ∃ n : E, supports x.1 n = {i}) ∧
      (∀ i j, (frameOf x.1).edge i j ↔ P.edge i j) := by
  have hp := (span_eventually P.p h.2.1).and
    ((vertex_support_eventually P.p h.2.2.1).and (bad_triples_eventually P h))
  have hv : ∀ᶠ x : Framework.Velocities 3 V F in 𝓝 (P.p,P.a), _ :=
    continuousAt_fst.preimage_mem_nhds hp
  filter_upwards [hv, strict_faces_eventually P h] with x hx hstrict eq
  obtain ⟨hspan, hsing, htri⟩ := hx
  have hinj := injective_of_vertex_support hsing
  let Q := frameOf x.1
  letI : Fintype (Facet x.1) := Fintype.ofFinite _
  have hQ := frameOf_convex hinj hspan hsing
  have persist (f : F) : supports x.1 (x.2 f) = P.facetLabels f :=
    preserved_faces P h ends eq hstrict f
  let fill (f : F) : Facet x.1 :=
    ⟨P.facetLabels f, ⟨x.2 f, persist f⟩, by
      have r : finrank ℝ (vectorSpan ℝ (P.p '' P.facetLabels f)) + 1 = 3 := (h.2.2.2.2.2.1 f).2.2
      obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := has_triple P.p (P.facetLabels f)
        (Nat.le_of_eq (Nat.succ.inj r).symm)
      rw [← persist f]
      exact support_rank x.1 (normalization_ne P h ends eq f) hinj hsing hij hik hjk
        ((persist f).symm ▸ hi) ((persist f).symm ▸ hj) ((persist f).symm ▸ hk)⟩
  have inj : Function.Injective fill := fun _ _ e => h.2.2.2.2.1 (congrArg Subtype.val e)
  have surj : Function.Surjective fill := by
    intro g
    have r := g.property.2
    obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := has_triple x.1 g.val (Nat.le_of_eq (Nat.succ.inj r).symm)
    have hs : ({i,j,k} : Set V) ⊆ supports x.1 (faceNormal g) := by
      rw [support_faceNormal]
      simp [insert_subset_iff, hi, hj, hk]
    obtain ⟨f,hf⟩ := htri i j k hij hik hjk (faceNormal g) (normal_ne_zero hspan g) hs
    refine ⟨f, Subtype.ext ?_⟩
    change P.facetLabels f = g.val
    rw [← persist f, ← support_faceNormal g]
    exact same_support_of_triple x.1 hinj hsing hij hik hjk (normalization_ne P h ends eq f)
      (normal_ne_zero hspan g) ((persist f).symm ▸ hf) hs
  refine ⟨hspan, hinj, hsing, fun i j => ?_⟩
  change Q.edge i j ↔ P.edge i j
  rw [edge_two_facets Q hQ, edge_two_facets P h]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨f,g,hne,hfi,hfj,hgi,hgj⟩
    obtain ⟨f',rfl⟩ := surj f
    obtain ⟨g',rfl⟩ := surj g
    exact ⟨f',g',fun e => hne (congrArg fill e),hfi,hfj,hgi,hgj⟩
  · rintro ⟨f,g,hne,hfi,hfj,hgi,hgj⟩
    exact ⟨fill f,fill g,inj.ne hne,hfi,hfj,hgi,hgj⟩

end OMA.Mo232258

namespace OMA.Mo232258
open Set ProjectiveRigidity ProjectiveRigidity.Polytope OMA.S_mo_232258
open scoped Classical Topology

theorem coordinate_count {V F : Type*} [Fintype V] [Fintype F] (P : Framework 3 V F)
    (h : P.ConvexRealization) :
    Fintype.card (TwoFace (polar P h)) + Fintype.card (Incident P) + 6 =
      3 * Fintype.card V + 3 * Fintype.card F := by
  haveI := P.has_vertices h
  have e := euler_count (polar P h)
  have f := Fintype.card_congr (facetEquiv P h)
  have i := (Fintype.card_congr (incidentEquiv P h)).trans (card_incidence (P := polar P h))
  omega

def rangeVertices {V : Type*} (q : V → E) (hq : Function.Injective q)
    (hs : ∀ i, ∃ n : E, supports q n = {i}) : V ≃ Vertices (range q) :=
  (Equiv.ofInjective q hq).trans (Equiv.setCongr (extreme_eq_range_of_strict q hs).symm)

theorem range_edge {V : Type*} [Fintype V] (q : V → E) (hq : Function.Injective q)
    (hs : ∀ i, ∃ n : E, supports q n = {i}) (i j : V) :
    (edgeGraph (range q)).Adj (rangeVertices q hq hs i) (rangeVertices q hq hs j) ↔
      (frameOf q).edge i j := by
  change (_ ≠ _ ∧ IsExposed ℝ (convexHull ℝ (range q)) (segment ℝ (q i) (q j))) ↔ _
  exact and_congr (rangeVertices q hq hs).injective.ne_iff
    (exposed_pair_iff_inner hq (fun k => extreme_of_strict q k (hs k)))

-- The projective generic rigidity input is Folkerts, Theorem 1.1,
-- Projective generic rigidity of convex polytopes, https://zenodo.org/records/25211463.
theorem integral_realization (S : Set E) (hS : IsPolytope3 S) :
    ∃ T : Set E, IsPolytope3 T ∧ Nonempty (edgeGraph S ≃g edgeGraph T) ∧
      ∀ u v, (edgeGraph T).Adj u v → ∃ k : ℤ, dist (u : E) v = k := by
  let V := Vertices S
  letI : Fintype V := (finite_vertices hS.1).fintype
  let p : V → E := Subtype.val
  letI : Fintype (Facet p) := Fintype.ofFinite _
  let P := frameOf p
  have hP : P.ConvexRealization :=
    frameOf_convex Subtype.val_injective (vertices_span hS) (vertices_support hS.1)
  obtain ⟨g, _, _, _, hQ, hRigid⟩ :=
    P.rigid_images_near (by decide) hP univ isOpen_univ (mem_univ _) univ isOpen_univ (mem_univ _)
  let Q := P.projectiveImage g
  change Q.ConvexRealization at hQ
  have hn : Q.nullity = 6 := hRigid
  let ends := edgeEnds Q hQ
  obtain ⟨x, hnear, heqs, hlen⟩ := rational_near Q ends hn (edgeEnds_edge Q hQ)
    (edgeEnds_cover Q hQ) (coordinate_count Q hQ) (edge_graph_eventually Q hQ ends)
  obtain ⟨hspan, hinj, hs, hedges⟩ := hnear heqs
  let v := rangeVertices x.1 hinj hs
  let iso : edgeGraph S ≃g edgeGraph (range x.1) := ⟨v, by
    intro i j
    exact ((range_edge x.1 hinj hs i j).trans (hedges i j)).trans (original_edge_iff hS.1 i j).symm⟩
  have hr : ∀ u v', (edgeGraph (range x.1)).Adj u v' → ∃ q : ℚ, dist (u : E) v' = q := by
    intro u v' ha
    obtain ⟨i,rfl⟩ := v.surjective u
    obtain ⟨j,rfl⟩ := v.surjective v'
    exact hlen i j ((hedges i j).mp ((range_edge x.1 hinj hs i j).mp ha))
  obtain ⟨T, hT, ⟨g'⟩, hl⟩ := rescale_rational_edges ⟨finite_range _,hspan⟩ hr
  exact ⟨T,hT,⟨iso.trans g'⟩,hl⟩

end OMA.Mo232258

theorem OMA.solution : type_of% @OMA.S_mo_232258.main := by
  exact OMA.Mo232258.integral_realization
