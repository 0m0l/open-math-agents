import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Envelope of Holomorphy for the Union of Two Overlapping Balls (mo-407342)

MathOverflow 407342 asks for a result analogous to the Bros-Glaser calculation of the
envelope of holomorphy of the union of two overlapping polydiscs in $\mathbb{C}^n$, when
the polydiscs are replaced by two overlapping Euclidean balls.

We formalize the complete first-principles picture in $\mathbb{C} \times \mathbb{C}^m$
($m \ge 1$, complex dimension $n = m + 1 \ge 2$):
1. Exact reduction of the union of two balls $B((a_1, 0), r_1) \cup B((a_2, 0), r_2)$ to
   a complete Hartogs domain $\Omega(D_1 \cup D_2, \phi_{12})$ over the planar union of
   discs $D_1 \cup D_2 \subset \mathbb{C}$.
2. Closure of any single Euclidean ball under polynomial analytic discs (reflecting that
   a single ball is a domain of holomorphy).
3. Strict enlargement of the envelope of holomorphy of two overlapping balls via an
   explicit 1-parameter family of polynomial analytic discs (Kontinuitatssatz):
   $B_1 \cup B_2 \subsetneq \mathcal{E}(B_1 \cup B_2)$.
4. Failure of subharmonicity of the Hartogs potential $\phi_{12}$ on the intersection
   seam, witnessed by an explicit quadratic harmonic polynomial $h(z_1) = C - \lambda \operatorname{Re}(z_1^2)$
   with $\phi_{12} < h$ on $|z_1| = r$ and $\phi_{12}(0) > h(0)$.
5. Strict containment inside the convex hull: the capsule $\operatorname{conv}(B_1 \cup B_2)$
   is closed under polynomial analytic discs, yet contains points $(q, 0)$ with
   $q \notin D_1 \cup D_2$ where the holomorphic barrier $(z_1 - q)^{-1}$ is regular on
   $B_1 \cup B_2$ and singular at $(q, 0)$.
6. Contrast with Bros-Glaser for two overlapping polydiscs $P_1 \cup P_2 \subset \mathbb{C}^2$:
   exact equivalence between the closed log-convex hull and the monomial hull, together
   with strict enlargement over $P_1 \cup P_2$.
-/

namespace OMA.S_mo_407342

open scoped BigOperators

/-- Squared Euclidean norm on $\mathbb{C}^m$. -/
noncomputable def normSqVec {m : ℕ} (z' : Fin m → ℂ) : ℝ :=
  ∑ i : Fin m, Complex.normSq (z' i)

/-- Squared Euclidean distance on $\mathbb{C} \times \mathbb{C}^m$. -/
noncomputable def distSqCn {m : ℕ} (z w : ℂ × (Fin m → ℂ)) : ℝ :=
  Complex.normSq (z.1 - w.1) + normSqVec (fun i => z.2 i - w.2 i)

/-- Open Euclidean ball in $\mathbb{C} \times \mathbb{C}^m$. -/
def openBallCn {m : ℕ} (c : ℂ × (Fin m → ℂ)) (R : ℝ) : Set (ℂ × (Fin m → ℂ)) :=
  { z | distSqCn z c < R ^ 2 }

/-- Open planar disc in $\mathbb{C}$. -/
def openDisc (a : ℂ) (r : ℝ) : Set ℂ :=
  { z₁ | Complex.normSq (z₁ - a) < r ^ 2 }

/-- Complete Hartogs domain over a base $D \subset \mathbb{C}$ with potential $\phi$. -/
def hartogsDomain (m : ℕ) (D : Set ℂ) (φ : ℂ → ℝ) : Set (ℂ × (Fin m → ℂ)) :=
  { z | z.1 ∈ D ∧ normSqVec z.2 < Real.exp (-2 * φ z.1) }

/-- Hartogs potential of a single ball $B((a, 0), r)$. -/
noncomputable def ballPotential (a : ℂ) (r : ℝ) (z₁ : ℂ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (r ^ 2 - Complex.normSq (z₁ - a))

/-- Hartogs potential of the union of two balls $B((a_1, 0), r_1) \cup B((a_2, 0), r_2)$. -/
noncomputable def twoBallsPotential (a₁ : ℂ) (r₁ : ℝ) (a₂ : ℂ) (r₂ : ℝ) (z₁ : ℂ) : ℝ :=
  if Complex.normSq (z₁ - a₁) < r₁ ^ 2 then
    if Complex.normSq (z₁ - a₂) < r₂ ^ 2 then
      min (ballPotential a₁ r₁ z₁) (ballPotential a₂ r₂ z₁)
    else
      ballPotential a₁ r₁ z₁
  else
    ballPotential a₂ r₂ z₁

/-- Union of two balls centered on the $z_1$-axis in $\mathbb{C} \times \mathbb{C}^m$. -/
def twoBallsUnion (m : ℕ) (a₁ : ℂ) (r₁ : ℝ) (a₂ : ℂ) (r₂ : ℝ) : Set (ℂ × (Fin m → ℂ)) :=
  openBallCn (a₁, fun _ => 0) r₁ ∪ openBallCn (a₂, fun _ => 0) r₂

/-- Convex hull (capsule) of two symmetric balls $B((-a, 0), R) \cup B((a, 0), R)$. -/
def symmetricCapsule (m : ℕ) (a R : ℝ) : Set (ℂ × (Fin m → ℂ)) :=
  { z | ∃ t : ℝ, -a ≤ t ∧ t ≤ a ∧ distSqCn z ((t : ℂ), fun _ => 0) < R ^ 2 }

/-- Evaluation of a univariate complex polynomial of degree at most $d$. -/
def evalPoly {d : ℕ} (c : Fin (d + 1) → ℂ) (ζ : ℂ) : ℂ :=
  ∑ k : Fin (d + 1), c k * ζ ^ (k : ℕ)

/-- A polynomial analytic disc $\gamma : \mathbb{C} \to \mathbb{C} \times \mathbb{C}^m$
of degree at most $d$. -/
def evalPolyDisc {m d : ℕ} (c₁ : Fin (d + 1) → ℂ) (c' : Fin m → Fin (d + 1) → ℂ)
    (ζ : ℂ) : ℂ × (Fin m → ℂ) :=
  (evalPoly c₁ ζ, fun i => evalPoly (c' i) ζ)

/-- Closure of a domain $U \subset \mathbb{C} \times \mathbb{C}^m$ under polynomial analytic discs:
if the boundary circle $\gamma(\partial\mathbb{D})$ lies in $U$, then the center $\gamma(0)$ lies in $U$. -/
def PolyDiscClosed {m : ℕ} (U : Set (ℂ × (Fin m → ℂ))) : Prop :=
  ∀ (d : ℕ) (c₁ : Fin (d + 1) → ℂ) (c' : Fin m → Fin (d + 1) → ℂ),
    (∀ ζ : ℂ, Complex.normSq ζ = 1 → evalPolyDisc c₁ c' ζ ∈ U) →
      evalPolyDisc c₁ c' 0 ∈ U

/-- Open bidisc $P(r, s) = \{ (z_1, z_2) \in \mathbb{C}^2 : |z_1|^2 < r^2, |z_2|^2 < s^2 \}$. -/
def openBidisc (r s : ℝ) : Set (ℂ × ℂ) :=
  { z | Complex.normSq z.1 < r ^ 2 ∧ Complex.normSq z.2 < s ^ 2 }

/-- Closed Bros-Glaser logarithmically convex hull of two overlapping bidiscs
$P(r_1, s_1) \cup P(r_2, s_2)$ ($0 < r_1 < r_2$, $0 < s_2 < s_1$) on $(\mathbb{C}^\times)^2$. -/
def brosGlaserClosedLogHull (r₁ s₁ r₂ s₂ : ℝ) (z : ℂ × ℂ) : Prop :=
  Complex.normSq z.1 ≤ r₂ ^ 2 ∧
  Complex.normSq z.2 ≤ s₁ ^ 2 ∧
  Real.log (Real.sqrt (Complex.normSq z.1) / r₁) / Real.log (r₂ / r₁) +
    Real.log (Real.sqrt (Complex.normSq z.2) / s₂) / Real.log (s₁ / s₂) ≤ 1

/-- Open Bros-Glaser logarithmically convex hull of $P(r_1, s_1) \cup P(r_2, s_2)$. -/
def brosGlaserOpenLogHull (r₁ s₁ r₂ s₂ : ℝ) : Set (ℂ × ℂ) :=
  { z | Complex.normSq z.1 < r₂ ^ 2 ∧ Complex.normSq z.2 < s₁ ^ 2 ∧
        (z.1 = 0 ∨ z.2 = 0 ∨
          Real.log (Real.sqrt (Complex.normSq z.1) / r₁) / Real.log (r₂ / r₁) +
            Real.log (Real.sqrt (Complex.normSq z.2) / s₂) / Real.log (s₁ / s₂) < 1) }

/-- Monomial hull condition on $(\mathbb{C}^\times)^2$ for $P(r_1, s_1) \cup P(r_2, s_2)$. -/
def bidiscMonomialHull (r₁ s₁ r₂ s₂ : ℝ) (z : ℂ × ℂ) : Prop :=
  ∀ p q : ℕ,
    Real.sqrt (Complex.normSq z.1) ^ p * Real.sqrt (Complex.normSq z.2) ^ q ≤
      max (r₁ ^ p * s₁ ^ q) (r₂ ^ p * s₂ ^ q)

/-- Complete characterization of the envelope of holomorphy phenomenon for the union of
two overlapping Euclidean balls in $\mathbb{C}^n$ ($n = m + 1 \ge 2$) in comparison with
the Bros-Glaser formula for two overlapping polydiscs. -/
theorem main :
    -- (1) Exact reduction of two balls to a complete Hartogs domain over $D_1 \cup D_2$.
    (∀ (m : ℕ) (a₁ a₂ : ℂ) (r₁ r₂ : ℝ),
      twoBallsUnion m a₁ r₁ a₂ r₂ =
        hartogsDomain m (openDisc a₁ r₁ ∪ openDisc a₂ r₂) (twoBallsPotential a₁ r₁ a₂ r₂)) ∧
    -- (2) Every single Euclidean ball is closed under polynomial analytic discs.
    (∀ (m : ℕ) (c : ℂ × (Fin m → ℂ)) (R : ℝ),
      PolyDiscClosed (openBallCn c R)) ∧
    -- (3) Strict enlargement of two overlapping balls via Kontinuitatssatz analytic discs.
    (∀ (m : ℕ), 0 < m → ∀ (a R : ℝ), 0 < a → a < R →
      ∃ (d : ℕ) (c₁ : Fin (d + 1) → ℂ) (c' : ℝ → Fin m → Fin (d + 1) → ℂ),
        (∀ ζ : ℂ, Complex.normSq ζ ≤ 1 →
          evalPolyDisc c₁ (c' 0) ζ ∈ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R) ∧
        (∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ ζ : ℂ, Complex.normSq ζ = 1 →
          evalPolyDisc c₁ (c' t) ζ ∈ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R) ∧
        evalPolyDisc c₁ (c' 1) 0 ∉ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R) ∧
    -- (4) Failure of subharmonicity of the Hartogs potential $\phi_{12}$ at the seam origin.
    (∀ (a R : ℝ), 0 < a → a < R →
      ∃ (r C lam : ℝ), 0 < r ∧ 0 < lam ∧
        (∀ z₁ : ℂ, Complex.normSq z₁ = r ^ 2 →
          z₁ ∈ openDisc (-(a : ℂ)) R ∪ openDisc (a : ℂ) R ∧
          twoBallsPotential (-(a : ℂ)) R (a : ℂ) R z₁ < C - lam * (z₁ ^ 2).re) ∧
        C < twoBallsPotential (-(a : ℂ)) R (a : ℂ) R 0) ∧
    -- (5) Strict containment inside the convex hull: capsule is analytic-disc closed,
    -- contains $B_1 \cup B_2$, yet has a base point separated by a holomorphic barrier.
    (∀ (m : ℕ) (a R : ℝ), 0 < a → a < R →
      twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R ⊆ symmetricCapsule m a R ∧
      PolyDiscClosed (symmetricCapsule m a R) ∧
      ∃ q : ℂ,
        (q, fun _ : Fin m => (0 : ℂ)) ∈ symmetricCapsule m a R ∧
        q ∉ openDisc (-(a : ℂ)) R ∪ openDisc (a : ℂ) R ∧
        (∀ z ∈ twoBallsUnion m (-(a : ℂ)) R (a : ℂ) R, z.1 - q ≠ 0)) ∧
    -- (6) Bros-Glaser contrast for two overlapping bidiscs: exact log-convex = monomial hull
    -- and strict enlargement over $P_1 \cup P_2$.
    (∀ (r₁ s₁ r₂ s₂ : ℝ), 0 < r₁ → r₁ < r₂ → 0 < s₂ → s₂ < s₁ →
      (∀ z : ℂ × ℂ, z.1 ≠ 0 → z.2 ≠ 0 →
        (brosGlaserClosedLogHull r₁ s₁ r₂ s₂ z ↔ bidiscMonomialHull r₁ s₁ r₂ s₂ z)) ∧
      openBidisc r₁ s₁ ∪ openBidisc r₂ s₂ ⊆ brosGlaserOpenLogHull r₁ s₁ r₂ s₂ ∧
      ∃ z : ℂ × ℂ, z ∈ brosGlaserOpenLogHull r₁ s₁ r₂ s₂ ∧
        z ∉ openBidisc r₁ s₁ ∪ openBidisc r₂ s₂) := by
  sorry

end OMA.S_mo_407342
