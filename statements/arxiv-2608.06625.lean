import Mathlib

/-!
# Ribbon concordance and cabling

Source: Jennifer Hom and JungHwan Park, “Ribbon concordance and cabling”,
Conjecture 1.1, https://arxiv.org/html/2608.06625v1#S1.
Lean formalization: @ryouiki.

We use smooth periodic parametrizations in oriented Euclidean three-space.
A knot or a smooth concordance in the three-sphere admits such a spatial
chart: the spatial projection of its compact smooth annulus misses a point.
The positive parameter `p` winds along the zero-linking longitude, and
the signed parameter `q` winds along the oriented meridian.
-/

namespace OMA.S_arxiv_2608_06625

open scoped ContDiff

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A parametrized oriented smooth knot. The parameter is an angle, so equality
of image points identifies exactly the lifts of a single point of the circle.
The resulting injective immersion is an embedding since the circle is compact. -/
def IsKnot (K : ℝ → E) : Prop :=
  ContDiff ℝ ∞ K ∧ Function.Periodic K (2 * Real.pi) ∧
  (∀ s, deriv K s ≠ 0) ∧
  ∀ s t, K s = K t → ∃ k : ℤ, s = t + (k : ℝ) * (2 * Real.pi)

/-- Smooth isotopy through oriented parametrized knots. By isotopy extension
this gives the usual ambient isotopy relation on smoothly embedded circles. -/
def KnotIsotopic (K J : ℝ → E) : Prop :=
  ∃ H : ℝ × ℝ → E, ContDiff ℝ ∞ H ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, IsKnot (fun s => H (u,s))) ∧
    (∀ s, H (0,s) = K s) ∧ (∀ s, H (1,s) = J s)

/-- The unit circle in the first two coordinate directions, oriented by
increasing angle. -/
noncomputable def unknot (s : ℝ) : E :=
  EuclideanSpace.single (0 : Fin 3) (Real.cos s) +
    EuclideanSpace.single (1 : Fin 3) (Real.sin s)

end OMA.S_arxiv_2608_06625

namespace OMA.S_arxiv_2608_06625

open scoped ContDiff InnerProductSpace

/-- The determinant of the three vectors in the standard orientation of Euclidean 3-space. -/
noncomputable def scalarTriple (a b c : E) : ℝ :=
  Matrix.det (![fun i => a i, fun i => b i, fun i => c i] : Matrix (Fin 3) (Fin 3) ℝ)

/-- The Gauss linking integral for two disjoint smooth closed curves of period `2π`. -/
noncomputable def gaussLinking (K L : ℝ → E) : ℝ :=
  (1 / (4 * Real.pi)) *
    ∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi),
      scalarTriple (K s - L t) (deriv K s) (deriv L t) / ‖K s - L t‖ ^ 3

/-- Normal coordinates along the knot. The two real fiber coordinates measure displacement. -/
noncomputable def normalTube (K U V : ℝ → E) (z : ℝ × ℝ × ℝ) : E :=
  K z.1 + z.2.1 • U z.1 + z.2.2 • V z.1

def inTubeDisk (δ : ℝ) (z : ℝ × ℝ × ℝ) : Prop :=
  z.2.1 ^ 2 + z.2.2 ^ 2 ≤ δ ^ 2

/-- The closed normal disk bundle of radius `δ` embeds modulo the period in the core coordinate.
The positive determinant orients its meridian by the oriented knot tangent. The first frame
vector gives the longitude, whose push-off must have linking number zero with the core. -/
def IsZeroFramedTube (K U V : ℝ → E) (δ : ℝ) : Prop :=
  0 < δ ∧
  ContDiff ℝ ∞ U ∧ ContDiff ℝ ∞ V ∧
  Function.Periodic U (2 * Real.pi) ∧ Function.Periodic V (2 * Real.pi) ∧
  (∀ s, ‖U s‖ = 1 ∧ ‖V s‖ = 1 ∧ ⟪U s, V s⟫_ℝ = 0 ∧
    ⟪deriv K s, U s⟫_ℝ = 0 ∧ ⟪deriv K s, V s⟫_ℝ = 0 ∧
    0 < scalarTriple (deriv K s) (U s) (V s)) ∧
  (∀ z, inTubeDisk δ z → Function.Injective (fderiv ℝ (normalTube K U V) z)) ∧
  (∀ z w, inTubeDisk δ z → inTubeDisk δ w → normalTube K U V z = normalTube K U V w →
    z.2 = w.2 ∧ ∃ k : ℤ, z.1 = w.1 + (k : ℝ) * (2 * Real.pi)) ∧
  Disjoint (Set.range K) (Set.range fun s => normalTube K U V (s, δ, 0)) ∧
  gaussLinking K (fun s => normalTube K U V (s, δ, 0)) = 0

/-- The curve on the boundary torus making `p` longitudinal and `q` meridional turns. -/
noncomputable def cableCurve (p : ℕ) (q : ℤ) (K U V : ℝ → E) (δ : ℝ) (t : ℝ) : E :=
  normalTube K U V ((p : ℝ) * t, δ * Real.cos ((q : ℝ) * t), δ * Real.sin ((q : ℝ) * t))

/-- `C` is isotopic to the indicated cable around the zero-framed companion `K`. -/
def IsCable (p : ℕ) (q : ℤ) (K C : ℝ → E) : Prop :=
  IsKnot K ∧ p.Coprime q.natAbs ∧
    ∃ (U V : ℝ → E) (δ : ℝ),
      IsZeroFramedTube K U V δ ∧ KnotIsotopic C (cableCurve p q K U V δ)

end OMA.S_arxiv_2608_06625

namespace OMA.S_arxiv_2608_06625

open scoped ContDiff

/-- Hom and Park require the projected height to have no interior local
maximum. The angular covering map is locally a coordinate chart, so local
maxima can be tested directly on the open strip. -/
def RibbonHeight (h : ℝ × ℝ → ℝ) : Prop :=
  ∀ z : ℝ × ℝ, z.2 ∈ Set.Ioo 0 1 → ¬ IsLocalMax h z

/-- A directed smooth ribbon concordance, with bottom knot `J` and top knot
`C`, in a Euclidean chart of the three-sphere. The annulus is the quotient of
the closed strip by angular period `2π`. Its injective immersion in space-time
is an embedding since this quotient is compact. The product collars fix the
parametrizations on the boundary. Interior points lie at interior heights. -/
def RibbonConcordant (J C : ℝ → E) : Prop :=
  IsKnot J ∧ IsKnot C ∧ ∃ F : ℝ × ℝ → E × ℝ,
    ContDiff ℝ ∞ F ∧
    (∀ z w : ℝ × ℝ, z.2 ∈ Set.Icc 0 1 → w.2 ∈ Set.Icc 0 1 →
      (F z = F w ↔ z.2 = w.2 ∧ ∃ k : ℤ, z.1 - w.1 = (k : ℝ) * (2 * Real.pi))) ∧
    (∀ z : ℝ × ℝ, z.2 ∈ Set.Icc 0 1 → Function.Injective (fderiv ℝ F z)) ∧
    (∀ z : ℝ × ℝ, z.2 ∈ Set.Ioo 0 1 → (F z).2 ∈ Set.Ioo 0 1) ∧
    (∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧
      (∀ θ t : ℝ, t ∈ Set.Icc 0 ε → F (θ,t) = (J θ,t)) ∧
      (∀ θ t : ℝ, t ∈ Set.Icc (1-ε) 1 → F (θ,t) = (C θ,t))) ∧
    RibbonHeight (fun z => (F z).2)

end OMA.S_arxiv_2608_06625

namespace OMA.S_arxiv_2608_06625

/-- Conjecture 1.1 of Hom and Park. A nontrivial predecessor of a cable under
ribbon concordance has a cable presentation with the same winding parameters. -/
theorem main :
    ∀ (p : ℕ) (q : ℤ), 1 < p → p.Coprime q.natAbs →
      ∀ K C J : ℝ → E, IsCable p q K C → IsKnot J → ¬ KnotIsotopic J unknot →
        RibbonConcordant J C → ∃ K' : ℝ → E, IsCable p q K' J := by
  sorry

end OMA.S_arxiv_2608_06625
