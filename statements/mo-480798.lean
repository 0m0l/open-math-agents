import Mathlib

/-!
# The connection metric under a conformal change of a moving frame

Source: https://mathoverflow.net/questions/480798/how-does-a-conformal-transformation-affect-the-frame-bundle-metric-of-that-manif

We work in the local chart of the oriented orthonormal frame bundle supplied by a
moving coframe. A change of base coordinates can normalize the coframe at the point
of evaluation, with no restriction on its derivative there. The rotation coordinate
runs through the full special orthogonal group, and the fiber component of a tangent
vector is represented by its left Maurer–Cartan coordinate.
-/

namespace OMA.S_mo_480798

open scoped BigOperators

abbrev Coord (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def delta {n : ℕ} (i j : Fin n) : ℝ := if i = j then 1 else 0

def axis {n : ℕ} (j : Fin n) : Coord n := fun i => delta i j

noncomputable def directional {n : ℕ} (f : Coord n → ℝ) (p : Coord n) (j : Fin n) : ℝ :=
  fderiv ℝ f p (axis j)

noncomputable def exterior {n : ℕ} (e : Coord n → Mat n) (p : Coord n)
    (i j l : Fin n) : ℝ :=
  directional (fun q => e q i l) p j - directional (fun q => e q i j) p l

/-- The solution of Cartan's torsion-free equation with skew connection coefficients,
when the coframe matrix at the specified point is the scalar matrix with factor s. -/
noncomputable def coefficient {n : ℕ} (e : Coord n → Mat n) (p : Coord n) (s : ℝ)
    (i j l : Fin n) : ℝ :=
  (exterior e p i j l + exterior e p j l i - exterior e p l i j) / (2 * s)

noncomputable def connectionAlong {n : ℕ} (e : Coord n → Mat n) (p : Coord n)
    (s : ℝ) (x : Coord n) : Mat n :=
  fun i j => ∑ l, coefficient e p s i j l * x l

noncomputable def scaleCoframe {n : ℕ} (sigma : Coord n → ℝ) (e : Coord n → Mat n) :
    Coord n → Mat n :=
  fun p i j => sigma p * e p i j

noncomputable def logGradient {n : ℕ} (sigma : Coord n → ℝ) (p : Coord n) : Coord n :=
  fun j => directional sigma p j / sigma p

noncomputable def correction {n : ℕ} (x eta : Coord n) : Mat n :=
  fun i j => x i * eta j - eta i * x j

/-- Tangent coordinates for the product chart with fiber SO(n). -/
structure FrameTangent (n : ℕ) where
  base : Coord n
  angular : Mat n
  angular_skew : angular.transpose = -angular

noncomputable def rotated {n : ℕ} (r a : Mat n) : Mat n :=
  r.transpose * a * r

noncomputable def connectionForm {n : ℕ} (e : Coord n → Mat n) (p : Coord n)
    (s : ℝ) (r : Mat n) (v : FrameTangent n) : Mat n :=
  rotated r (connectionAlong e p s v.base) + v.angular

noncomputable def baseMetric {n : ℕ} (e : Mat n) (x y : Coord n) : ℝ :=
  ∑ i, (∑ j, e i j * x j) * (∑ j, e i j * y j)

noncomputable def frameMetric {n : ℕ} (e : Coord n → Mat n) (p : Coord n)
    (s : ℝ) (r : Mat n) (k : Mat n →ₗ[ℝ] Mat n →ₗ[ℝ] ℝ)
    (v w : FrameTangent n) : ℝ :=
  baseMetric (e p) v.base w.base +
    k (connectionForm e p s r v) (connectionForm e p s r w)

/-- A linear change of coordinates with origin at p and derivative a. -/
noncomputable def rebase {n : ℕ} (e : Coord n → Mat n) (p : Coord n)
    (a : Mat n) (x : Coord n) : Mat n :=
  e (p + a.mulVec x) * a

noncomputable def derivativeAlong {n : ℕ} (e : Coord n → Mat n) (p x : Coord n) : Mat n :=
  fun i j => ∑ l, directional (fun q => e q i j) p l * x l

noncomputable def metricEntry {n : ℕ} (e : Coord n → Mat n) (p : Coord n)
    (i j : Fin n) : ℝ := ∑ a, e p a i * e p a j

/-- Christoffel symbol from the coordinate Koszul formula at a point where the
metric has components s² δᵢⱼ. The direction index comes last. -/
noncomputable def christoffel {n : ℕ} (e : Coord n → Mat n) (p : Coord n)
    (s : ℝ) (i j l : Fin n) : ℝ :=
  (directional (fun q => metricEntry e q i j) p l +
    directional (fun q => metricEntry e q i l) p j -
    directional (fun q => metricEntry e q j l) p i) / (2 * s ^ 2)

noncomputable def christoffelAlong {n : ℕ} (e : Coord n → Mat n) (p : Coord n)
    (s : ℝ) (x : Coord n) : Mat n :=
  fun i j => ∑ l, christoffel e p s i j l * x l

/-- If u is the matrix of the coordinate components of the frame columns and d
is its velocity, this gives the derivatives of those columns in their own frame.
The moving coframe sends u to the rotation e(p) * u. -/
noncomputable def geometricForm {n : ℕ} (e : Coord n → Mat n) (p : Coord n)
    (s : ℝ) (u d : Mat n) (x : Coord n) : Mat n :=
  (e p * u).transpose * (e p * (d + christoffelAlong e p s x * u))

/-- The first variation of the rotation e(p) * u. -/
noncomputable def rotationVelocity {n : ℕ} (e : Coord n → Mat n) (p x : Coord n)
    (u d : Mat n) : Mat n :=
  derivativeAlong e p x * u + e p * d

/-- Metric on the frame bundle in the coordinate columns of the moving frame. -/
noncomputable def geometricMetric {n : ℕ} (e : Coord n → Mat n) (p : Coord n)
    (s : ℝ) (u d d' : Mat n) (k : Mat n →ₗ[ℝ] Mat n →ₗ[ℝ] ℝ) (x y : Coord n) : ℝ :=
  baseMetric (e p) x y + k (geometricForm e p s u d x) (geometricForm e p s u d' y)

noncomputable def sigmaDerivative {n : ℕ} (sigma : Coord n → ℝ) (p x : Coord n) : ℝ :=
  ∑ l, directional sigma p l * x l

/-- The derivative of the frame identification (p,u) ↦ (p,u/σ(p)). -/
noncomputable def scaledVelocity {n : ℕ} (sigma : Coord n → ℝ) (p x : Coord n)
    (u d : Mat n) : Mat n :=
  (sigma p)⁻¹ • d - (sigmaDerivative sigma p x / sigma p ^ 2) • u

def Cartan {n : ℕ} (e : Coord n → Mat n) (p : Coord n) (s : ℝ)
    (c : Fin n → Fin n → Fin n → ℝ) : Prop :=
  (∀ i j l, c i j l = -c j i l) ∧
    (∀ i j l, exterior e p i j l = s * (c i j l - c i l j))

abbrev OrthonormalFrames {n : ℕ} (e : Mat n) :=
  {u : Mat n // e * u ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ}

def GeometryBridge : Prop :=
  (∀ (n : ℕ) (e : Coord n → Mat n) (p : Coord n) (a : (Mat n)ˣ),
    e p = (a : Mat n) → ∀ i j, rebase e p (↑(a⁻¹) : Mat n) 0 i j = delta i j) ∧
  (∀ (n : ℕ) (e : Coord n → Mat n) (p : Coord n) (s : ℝ),
    s ≠ 0 → ∀ c, Cartan e p s c ↔ c = coefficient e p s) ∧
  (∀ (n : ℕ) (e : Coord n → Mat n) (p : Coord n) (s : ℝ), s ≠ 0 →
    ∀ i j l, christoffel e p s i j l = christoffel e p s i l j ∧
      directional (fun q => metricEntry e q i j) p l =
        s ^ 2 * (christoffel e p s i j l + christoffel e p s j i l)) ∧
  (∀ (n : ℕ) (a : (Mat n)ˣ),
    ∃ c : OrthonormalFrames (a : Mat n) ≃ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      (∀ u, ((c u) : Mat n) = (a : Mat n) * (u : Mat n)) ∧
      (∀ r, ((c.symm r) : Mat n) = (↑(a⁻¹) : Mat n) * (r : Mat n))) ∧
  (∀ (n : ℕ) (f : Coord n → ℝ) (p x : Coord n),
    fderiv ℝ f p x = sigmaDerivative f p x) ∧
  (∀ (n : ℕ) (e : Coord n → Mat n) (p x : Coord n) (s : ℝ),
    (∀ i j, e p i j = s * delta i j) →
    (∀ i j, DifferentiableAt ℝ (fun q => e q i j) p) → s ≠ 0 →
    ∀ (r : Matrix.specialOrthogonalGroup (Fin n) ℝ) (u d : Mat n),
    e p * u = (r : Mat n) →
    ∀ (v : FrameTangent n), v.base = x →
      v.angular = (r : Mat n).transpose * rotationVelocity e p x u d →
      geometricForm e p s u d x = connectionForm e p s r v) ∧
  (∀ (n : ℕ) (e : Coord n → Mat n) (p : Coord n) (s : ℝ),
    (∀ i j, e p i j = s * delta i j) → s ≠ 0 →
    ∀ (r : Matrix.specialOrthogonalGroup (Fin n) ℝ) (v : FrameTangent n),
    ∃! w : Mat n × Mat n,
      e p * w.1 = (r : Mat n) ∧
      rotationVelocity e p v.base w.1 w.2 = (r : Mat n) * v.angular) ∧
  (∀ (n : ℕ) (r d : Mat n),
    (r.transpose * d).transpose = -(r.transpose * d) ↔
      d.transpose * r + r.transpose * d = 0)

def ChartChange : Prop :=
  ∀ (n : ℕ) (e : Coord n → Mat n) (sigma : Coord n → ℝ) (p : Coord n),
    (∀ i j, e p i j = delta i j) →
    (∀ i j, DifferentiableAt ℝ (fun q => e q i j) p) →
    DifferentiableAt ℝ sigma p → 0 < sigma p →
    ∀ (r : Matrix.specialOrthogonalGroup (Fin n) ℝ)
      (k : Mat n →ₗ[ℝ] Mat n →ₗ[ℝ] ℝ) (v w : FrameTangent n),
    let r₀ : Mat n := r
    let a := rotated r₀ (correction v.base (logGradient sigma p))
    let b := rotated r₀ (correction w.base (logGradient sigma p))
    connectionForm (scaleCoframe sigma e) p (sigma p) r₀ v =
        connectionForm e p 1 r₀ v + a ∧
    frameMetric (scaleCoframe sigma e) p (sigma p) r₀ k v w =
        sigma p ^ 2 * baseMetric (e p) v.base w.base +
          k (connectionForm e p 1 r₀ v) (connectionForm e p 1 r₀ w) +
          k (connectionForm e p 1 r₀ v) b +
          k a (connectionForm e p 1 r₀ w) + k a b ∧
    (v.base = 0 → w.base = 0 →
      frameMetric (scaleCoframe sigma e) p (sigma p) r₀ k v w =
        k v.angular w.angular)

/-- Conformal pullback evaluated in the coordinate columns and first variations of
the actual orthonormal frames. The skew conditions are the differentiated equations
for the rotation of each frame. -/
def PhysicalChange : Prop :=
  ∀ (n : ℕ) (e : Coord n → Mat n) (sigma : Coord n → ℝ) (p : Coord n),
    (∀ i j, e p i j = delta i j) →
    (∀ i j, DifferentiableAt ℝ (fun q => e q i j) p) →
    DifferentiableAt ℝ sigma p → 0 < sigma p →
    ∀ (r : Matrix.specialOrthogonalGroup (Fin n) ℝ)
      (k : Mat n →ₗ[ℝ] Mat n →ₗ[ℝ] ℝ) (u d d' : Mat n) (x y : Coord n),
    let r₀ : Mat n := r
    e p * u = r₀ →
    let v₁ := rotationVelocity e p x u d
    let v₂ := rotationVelocity e p y u d'
    v₁.transpose * r₀ + r₀.transpose * v₁ = 0 →
    v₂.transpose * r₀ + r₀.transpose * v₂ = 0 →
    let u' := (sigma p)⁻¹ • u
    let d₁' := scaledVelocity sigma p x u d
    let d₂' := scaledVelocity sigma p y u d'
    let a := rotated r₀ (correction x (logGradient sigma p))
    let b := rotated r₀ (correction y (logGradient sigma p))
    let omega₁ := geometricForm e p 1 u d x
    let omega₂ := geometricForm e p 1 u d' y
    (scaleCoframe sigma e p * u' = r₀) ∧
    (rotationVelocity (scaleCoframe sigma e) p x u' d₁' = v₁) ∧
    geometricForm (scaleCoframe sigma e) p (sigma p) u' d₁' x = omega₁ + a ∧
    geometricMetric (scaleCoframe sigma e) p (sigma p) u' d₁' d₂' k x y =
      sigma p ^ 2 * baseMetric (e p) x y + k omega₁ omega₂ +
        k omega₁ b + k a omega₂ + k a b ∧
    (x = 0 → y = 0 →
      geometricMetric (scaleCoframe sigma e) p (sigma p) u' d₁' d₂' k x y =
        k (r₀.transpose * v₁) (r₀.transpose * v₂))

theorem main : GeometryBridge ∧ ChartChange ∧ PhysicalChange := by
  sorry

end OMA.S_mo_480798
