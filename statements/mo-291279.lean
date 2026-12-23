import Mathlib

namespace OMA.S_mo_291279

open scoped BigOperators ContDiff Matrix Matrix.Norms.Elementwise

abbrev Ambient := Fin 5 → ℝ
abbrev Homogeneous := Fin 4 → ℂ
abbrev Square (𝕜 : Type) (m : ℕ) := Matrix (Fin m) (Fin m) 𝕜
abbrev Frame (m n : ℕ) := Matrix (Fin m) (Fin n) ℂ

def dot (x y : Ambient) : ℝ := ∑ i, x i * y i

def sphere : Set Ambient := {x | dot x x = 1}

def punctured : Set Homogeneous := {z | z ≠ 0}

/-- The twistor projection takes the quaternionic line through the two
quaternionic coordinates of a complex vector and expresses it on the unit sphere. -/
noncomputable def twistor (z : Homogeneous) : Ambient :=
  let a := Complex.normSq (z 0) + Complex.normSq (z 1)
  let b := Complex.normSq (z 2) + Complex.normSq (z 3)
  let u := z 2 * star (z 0) + star (z 3) * z 1
  let v := z 3 * star (z 0) - star (z 2) * z 1
  ![(a - b) / (a + b), 2 * u.re / (a + b), 2 * u.im / (a + b),
    2 * v.re / (a + b), 2 * v.im / (a + b)]

def antipodal (z : Homogeneous) : Homogeneous :=
  ![-star (z 1), star (z 0), -star (z 3), star (z 2)]

/-- A metric connection P d + A on the image of an orthogonal projection P.
The ambient extensions specify derivatives on the sphere. -/
structure MetricConnection (𝕜 : Type) [RCLike 𝕜] (m n : ℕ) where
  P : Ambient → Square 𝕜 m
  connection : Ambient → Fin 5 → Square 𝕜 m
  smoothP : ContDiff ℝ ∞ P
  smoothConnection : ContDiff ℝ ∞ connection
  projection : ∀ x ∈ sphere, P x * P x = P x
  selfAdjoint : ∀ x ∈ sphere, (P x)ᴴ = P x
  rank : ∀ x ∈ sphere, (P x).rank = n
  supported : ∀ x ∈ sphere, ∀ u, dot x u = 0 →
    let A := ∑ i, u i • connection x i
    P x * A * P x = A
  skewAdjoint : ∀ x ∈ sphere, ∀ u, dot x u = 0 →
    let A := ∑ i, u i • connection x i
    Aᴴ = -A

def MetricConnection.potential {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}
    (E : MetricConnection 𝕜 m n) (x u : Ambient) : Square 𝕜 m :=
  ∑ i, u i • E.connection x i

noncomputable def curvature {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}
    (E : MetricConnection 𝕜 m n) (x u v : Ambient) : Square 𝕜 m :=
  let dP := fderiv ℝ E.P x
  let dA := fun s t : Ambient => ∑ i, t i • fderiv ℝ E.connection x s i
  let A := E.potential x
  E.P x * (dP u * dP v - dP v * dP u + dA u v - dA v u) * E.P x
    + (A u * A v - A v * A u)

def orientedTangentFrame (x : Ambient) (e : Fin 4 → Ambient) : Prop :=
  (∀ i, dot x (e i) = 0) ∧
    (∀ i j, dot (e i) (e j) = if i = j then 1 else 0) ∧
    0 < (Matrix.of (Fin.cases x e)).det

def AntiSelfDual {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}
    (E : MetricConnection 𝕜 m n) : Prop :=
  ∀ x ∈ sphere, ∀ e, orientedTangentFrame x e →
    let F := fun i j => curvature E x (e i) (e j)
    F 0 1 = -F 2 3 ∧ F 0 2 = F 1 3 ∧ F 0 3 = -F 1 2

def complexMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℂ :=
  M.map Complex.ofReal

/-- The projection and connection matrices needed to express the twistor pullback. -/
structure UnitaryData (m : ℕ) where
  P : Ambient → Square ℂ m
  A : Ambient → Ambient → Square ℂ m

noncomputable def MetricConnection.unitaryData {m n : ℕ} (E : MetricConnection ℂ m n) :
    UnitaryData m :=
  ⟨E.P, E.potential⟩

noncomputable def MetricConnection.complexifiedData {m n : ℕ} (E : MetricConnection ℝ m n) :
    UnitaryData m :=
  ⟨fun x => complexMatrix (E.P x), fun x u => complexMatrix (E.potential x u)⟩

/-- Pullback covariant derivative of a local frame in a real direction. -/
noncomputable def frameDerivative {m n : ℕ} (E : UnitaryData m)
    (B : Homogeneous → Frame m n) (z v : Homogeneous) : Frame m n :=
  E.P (twistor z) * fderiv ℝ B z v +
    E.A (twistor z) (fderiv ℝ twistor z v) * B z

/-- Coefficients of vectors in a frame, using the ambient Hermitian metric. -/
noncomputable def frameCoefficients {m n : ℕ} (B : Frame m n) :
    Matrix (Fin n) (Fin m) ℂ :=
  (Bᴴ * B)⁻¹ * Bᴴ

/-- Holomorphic frames of the smooth twistor pullback on homogeneous open sets.
The Cauchy–Riemann equation for the frames identifies the pullback connection
as the Chern connection. -/
structure WardFrames {m : ℕ} (E : UnitaryData m) (n : ℕ) where
  domain : Homogeneous → Set Homogeneous
  frame : Homogeneous → Homogeneous → Frame m n
  covers : ∀ z ∈ punctured, z ∈ domain z
  isOpen : ∀ i, IsOpen (domain i)
  inPunctured : ∀ i, domain i ⊆ punctured
  scalarDomain : ∀ i z (c : ℂ), c ≠ 0 → (c • z ∈ domain i ↔ z ∈ domain i)
  scalarFrame : ∀ i, ∀ z ∈ domain i, ∀ c : ℂ, c ≠ 0 → frame i (c • z) = frame i z
  smoothFrame : ∀ i, ContDiffOn ℝ ∞ (frame i) (domain i)
  inBundle : ∀ i, ∀ z ∈ domain i, E.P (twistor z) * frame i z = frame i z
  independent : ∀ i, ∀ z ∈ domain i, (frame i z).rank = n
  transitions : ∀ i j, DifferentiableOn ℂ
    (fun z => frameCoefficients (frame i z) * frame j z) (domain i ∩ domain j)
  chern : ∀ i, ∀ z ∈ domain i, ∀ v,
    frameDerivative E (frame i) z (Complex.I • v) =
      Complex.I • frameDerivative E (frame i) z v
  realPairing : ∀ i j, DifferentiableOn ℂ
    (fun z => (frame i z)ᵀ * (frame j (antipodal z)).map star)
    (domain i ∩ antipodal ⁻¹' domain j)
  constantSections : ∀ i, ∀ z₀ ∈ punctured,
    DifferentiableOn ℂ (fun w : ℂ × ℂ =>
      frameCoefficients (frame i (w.1 • z₀ + w.2 • antipodal z₀)))
      ((fun w : ℂ × ℂ => w.1 • z₀ + w.2 • antipodal z₀) ⁻¹' domain i)

/-- The forward twistor construction of Atiyah's Theorem 2.9. The Hermitian
pairing between antipodal fibers of the pullback induces a positive form
in the trivialization by constant sections along each real line. -/
def UnitaryWardConstruction : Prop :=
  ∀ (m n : ℕ) (E : MetricConnection ℂ m n), AntiSelfDual E →
    Nonempty (WardFrames E.unitaryData n)

/--
Augusto Pereira, https://mathoverflow.net/questions/291279.

The twistor pullback of the complexification of an orthogonal instanton on
the four-sphere is a rank n holomorphic bundle on complex projective
three-space. Its extended quadratic form is holomorphic and nondegenerate.
The Hermitian pairing between antipodal fibers gives the positive real form
from the unitary construction. Together with the symmetric form, it recovers
fiberwise conjugation covering the antipodal map.

The question asks how to go from instanton to holomorphic bundle in the
orthogonal case. The real bundle is represented by its orthogonal projection
in a finite trivial bundle with its metric connection. The twistor lift is the
quaternionic-line projection, as required by the question's description of
the lift. Projective charts are represented by homogeneous vectors modulo
nonzero scalars. The sphere has the boundary orientation in the displayed
coordinates, and anti-self-duality follows the convention of Theorem 2.9
cited in the question. The forward construction in that theorem is the
explicit hypothesis. Its anti-self-duality assumption accounts for the
type (1,1) curvature required by Theorem 1.2, which the question uses to
obtain holomorphic frames. The Hermitian form on the real lines
is evaluated in the trivializations by constant sections. The transpose
product expresses the extended symmetric form in the holomorphic frames.

Numerical controls used five homogeneous vectors, including lifts of both
poles, to check unit norm, invariance under scalar multiplication and under
the antipodal map, and constancy on the complex span of a vector and its
antipodal image. Applying the antipodal lift twice returned the negative of
each vector. At the north pole the derivative in two complex coordinates
was compared with twice the positively oriented tangent coordinate basis.
In a flat rank-two example the symmetric matrix had zero diagonal and
off-diagonal entries 2. The Hermitian matrix was twice the identity.

Not stated here: the reverse correspondence and the symplectic case, since
the question asks about the forward construction for the orthogonal case.
-/
theorem main : UnitaryWardConstruction →
    ∀ (m n : ℕ) (E : MetricConnection ℝ m n), AntiSelfDual E →
    ∃ F : WardFrames E.complexifiedData n, ∀ i,
      DifferentiableOn ℂ (fun z => (F.frame i z)ᵀ * F.frame i z) (F.domain i) ∧
        ∀ z ∈ F.domain i, ((F.frame i z)ᵀ * F.frame i z).det ≠ 0 := by
  sorry

end OMA.S_mo_291279
