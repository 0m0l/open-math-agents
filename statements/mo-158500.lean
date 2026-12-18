import Mathlib

/-!
# Making a convex polyhedron with two sheets of paper

Source: https://mathoverflow.net/questions/158500/making-a-convex-polyhedron-with-two-sheets-of-paper

The main question asks for a convex nine-faced polyhedron made by gluing two
convex quadrilateral sheets along their entire boundaries. The two sheets can
be parallelograms. The matching uses equal affine parameters on eight pairs of
boundary segments, and the resulting quotient is the frontier of a
three-dimensional convex hull. The folds act by Euclidean isometries on the
triangles of finite subdivisions.
-/

namespace OMA.S_mo_158500

abbrev Point := Fin 3 → ℝ

noncomputable def paperDistance (x y : Point) : ℝ :=
  dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 y)

def square : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

def IsPaperParallelogram (S : Set Point) (c : Fin 4 → Point) : Prop :=
  ∃ A : (ℝ × ℝ) →ᵃ[ℝ] Point,
    Function.Injective A ∧ S = A '' square ∧
    c = ![A (0,0), A (0,1), A (1,1), A (1,0)]

def polygonEdges (c : Fin 4 → Point) : Set Point :=
  ⋃ e : Fin 4, segment ℝ (c e) (c (e+1))

def seamEdges (p : Fin 8 → Point) : Set Point :=
  ⋃ e : Fin 8, segment ℝ (p e) (p (e+1))

def seamAt (p : Fin 8 → Point) (e : Fin 8) (t : ℝ) : Point :=
  AffineMap.lineMap (p e) (p (e+1)) t

/-- A facet is a maximal proper exposed face of the convex polytope. -/
def IsSolidFacet (K F : Set Point) : Prop :=
  IsExposed ℝ K F ∧ F ⊂ K ∧
    ∀ G : Set Point, IsExposed ℝ K G → G ⊂ K → F ⊆ G → G = F

def TriangleRegion (a b c : Point) : Set Point := convexHull ℝ ({a,b,c} : Set Point)

def IsPiecewiseRigid (S : Set Point) (f : Point → Point) : Prop :=
  ∃ (n : ℕ) (T : Fin n → Point × Point × Point),
    S = ⋃ i, TriangleRegion (T i).1 (T i).2.1 (T i).2.2 ∧
    ∀ i, let U := TriangleRegion (T i).1 (T i).2.1 (T i).2.2
      ∃ A : Point →ᵃ[ℝ] Point, Set.EqOn f A U ∧
        ∀ x ∈ U, ∀ y ∈ U, paperDistance (f x) (f y) = paperDistance x y

structure Gluing (K S T : Set Point) (a b : Fin 8 → Point) : Prop where
  exists_quotient :
    ∃ f g : Point → Point,
      ContinuousOn f S ∧ ContinuousOn g T ∧
      Set.InjOn f S ∧ Set.InjOn g T ∧
      IsPiecewiseRigid S f ∧ IsPiecewiseRigid T g ∧
      (∀ x ∈ S, ∀ y ∈ T, f x = g y ↔
        ∃ e : Fin 8, ∃ t ∈ Set.Icc (0 : ℝ) 1, x = seamAt a e t ∧ y = seamAt b e t) ∧
      ∃ F : (S ⊕ T) → frontier K,
        (∀ x : S, (F (.inl x)).val = f x.val) ∧
        (∀ y : T, (F (.inr y)).val = g y.val) ∧
        ∃ H : Quotient (Setoid.ker F) ≃ₜ frontier K,
          ∀ z, H (Quotient.mk (Setoid.ker F) z) = F z

theorem main :
    ∃ (V : Finset Point) (S T : Set Point) (c d : Fin 4 → Point) (a b : Fin 8 → Point),
      let K := convexHull ℝ (V : Set Point)
      (interior K).Nonempty ∧
      {F | IsSolidFacet K F}.ncard = 9 ∧
      IsPaperParallelogram S c ∧ IsPaperParallelogram T d ∧
      seamEdges a = polygonEdges c ∧ seamEdges b = polygonEdges d ∧
      (∀ e : Fin 8, paperDistance (a e) (a (e+1)) = paperDistance (b e) (b (e+1))) ∧
      Gluing K S T a b := by
  sorry

end OMA.S_mo_158500
