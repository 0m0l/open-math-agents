import Mathlib

/-!
# Sobolev trace theorem

Source: https://mathoverflow.net/questions/206376

Question (MathOverflow 206376): Let `Q := Ω × (0, T) ⊂ ℝ^{n+1}`, where `Ω ⊂ ℝ^n` is a bounded
domain with smooth boundary `∂Ω`. Let `D ⊂ Q` be any subdomain with smooth boundary `∂D`, and
suppose there exist a subdomain `ω ⊂ Ω`, a subboundary `Γ ⊂ ∂Ω`, and `ε ∈ (0, T)` (with
`ε < T - ε`) such that `ω × {0} ⊂ ∂D` and `Γ × (ε, T - ε) ⊂ ∂D`. Given
`g₀ ∈ H^{3/2, 1}(Γ × (ε, T - ε))`, `g₁ ∈ H^{1/2, 1}(Γ × (ε, T - ε))`, and `u₀ ∈ L²(ω)`, can we
always extend `(g₀, g₁, u₀)` to `u ∈ H^{2,1}(D)` such that `u|_{ω × {0}} = u₀`,
`u|_{Γ × (ε, T - ε)} = g₀`, `∂_ν u|_{Γ × (ε, T - ε)} = g₁`, and
`‖u‖_{H^{2,1}(D)} ≤ C ‖g₀‖_{H^{3/2, 1}} + C ‖g₁‖_{H^{1/2, 1}} + C ‖u₀‖_{L²(ω)}`
(where `ν` is the outer unit normal vector of `∂Ω`)?

Conventions:
* Spatial points live in `Space n := Fin n → ℝ` and space-time points in
  `SpaceTime n := (Fin n → ℝ) × ℝ` with standard Lebesgue measure `volume`.
* A bounded smooth domain `U` is an open, connected, bounded set admitting a global `C^∞` defining
  function `ρ` with `U = {x | ρ x < 0}` and nonvanishing differential `fderiv ℝ ρ x ≠ 0` on
  `frontier U`. Its outward unit normal at `x ∈ frontier U` is `∇ρ(x) / ‖∇ρ(x)‖₂`.
* `H^{2,1}(D)` is the anisotropic parabolic Sobolev space of functions `u ∈ L²(D)` whose weak
  spatial first and second derivatives `∂_{x_i} u, ∂_{x_i} ∂_{x_j} u` and weak time derivative
  `∂_t u` belong to `L²(D)`, normed by the standard Hilbert sum-of-squares norm.
* Boundary traces `u|_{ω × {0}} = u₀`, `u|_{Γ × I} = g₀`, and `∂_ν u|_{Γ × I} = g₁` are
  formulated via the standard weak Green / integration-by-parts identities against smooth
  compactly supported test functions supported away from the complementary boundary of `D`, using
  `(n - 1)`-dimensional Hausdorff surface measure `Measure.hausdorffMeasure ((n : ℝ) - 1)` on `Γ`.
* The anisotropic boundary spaces `H^{1/2, 1}(Γ × I) = L²(I; H^{1/2}(Γ)) ∩ H¹(I; L²(Γ))` and
  `H^{3/2, 1}(Γ × I) = L²(I; H^{3/2}(Γ)) ∩ H¹(I; L²(Γ))` are defined via weak time derivatives,
  weak tangential gradients on `Γ`, and the intrinsic Gagliardo–Slobodeckij `H^{1/2}(Γ)` seminorm.
-/

namespace OMA.S_mo_206376

open MeasureTheory

/-- Euclidean `n`-dimensional spatial domain ambient type `ℝ^n`. -/
abbrev Space (n : ℕ) : Type := Fin n → ℝ

/-- Space-time ambient type `ℝ^n × ℝ`. -/
abbrev SpaceTime (n : ℕ) : Type := Space n × ℝ

/-- Squared Euclidean norm on `ℝ^n`. -/
noncomputable def eucNormSq {n : ℕ} (x : Space n) : ℝ :=
  ∑ i : Fin n, (x i) ^ 2

/-- Smooth bounded domain specified by a global `C^∞` defining function `ρ` with nonvanishing
differential along the boundary `frontier U`. -/
def IsSmoothBoundedDomain {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (ρ : E → ℝ) : Prop :=
  IsOpen U ∧
  IsConnected U ∧
  Bornology.IsBounded U ∧
  ContDiff ℝ (⊤ : ℕ∞) ρ ∧
  (∀ x, x ∈ U ↔ ρ x < 0) ∧
  (∀ x ∈ frontier U, fderiv ℝ ρ x ≠ 0)

/-- Spatial partial derivative `∂_{x_i} φ` of a function on `ℝ^n × ℝ`. -/
noncomputable def partialX {n : ℕ} (i : Fin n) (φ : SpaceTime n → ℝ) (p : SpaceTime n) : ℝ :=
  fderiv ℝ φ p (Pi.single i 1, 0)

/-- Second spatial partial derivative `∂_{x_i} ∂_{x_j} φ` on `ℝ^n × ℝ`. -/
noncomputable def partialXX {n : ℕ} (i j : Fin n) (φ : SpaceTime n → ℝ) (p : SpaceTime n) : ℝ :=
  partialX i (partialX j φ) p

/-- Time partial derivative `∂_t φ` on `ℝ^n × ℝ`. -/
noncomputable def partialT {n : ℕ} (φ : SpaceTime n → ℝ) (p : SpaceTime n) : ℝ :=
  fderiv ℝ φ p (0, 1)

/-- Smooth compactly supported test function on an open space-time region `D`. -/
def IsTestFun {n : ℕ} (D : Set (SpaceTime n)) (φ : SpaceTime n → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D

/-- Weak spatial first partial derivative `v = ∂_{x_i} u` on `D`. -/
def IsWeakPartialX {n : ℕ} (D : Set (SpaceTime n)) (i : Fin n)
    (u v : SpaceTime n → ℝ) : Prop :=
  ∀ φ, IsTestFun D φ →
    ∫ p in D, u p * partialX i φ p = - ∫ p in D, v p * φ p

/-- Weak spatial second partial derivative `v = ∂_{x_i} ∂_{x_j} u` on `D`. -/
def IsWeakPartialXX {n : ℕ} (D : Set (SpaceTime n)) (i j : Fin n)
    (u v : SpaceTime n → ℝ) : Prop :=
  ∀ φ, IsTestFun D φ →
    ∫ p in D, u p * partialXX i j φ p = ∫ p in D, v p * φ p

/-- Weak time partial derivative `v = ∂_t u` on `D`. -/
def IsWeakPartialT {n : ℕ} (D : Set (SpaceTime n)) (u v : SpaceTime n → ℝ) : Prop :=
  ∀ φ, IsTestFun D φ →
    ∫ p in D, u p * partialT φ p = - ∫ p in D, v p * φ p

/-- Squared `L²` norm `∫ (f x)² dμ`. -/
noncomputable def l2NormSq {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : ℝ :=
  ∫ x, (f x) ^ 2 ∂μ

/-- `L²` norm `(∫ (f x)² dμ)^{1/2}`. -/
noncomputable def l2Norm {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) : ℝ :=
  Real.sqrt (l2NormSq μ f)

/-- An element of the anisotropic parabolic Sobolev space `H^{2,1}(D)` together with its weak
spatial derivatives of order `≤ 2` and weak time derivative of order `1` in `L²(D)`. -/
structure H21Data {n : ℕ} (D : Set (SpaceTime n)) where
  val : SpaceTime n → ℝ
  dx : Fin n → SpaceTime n → ℝ
  dxx : Fin n → Fin n → SpaceTime n → ℝ
  dt : SpaceTime n → ℝ
  memL2_val : MemLp val 2 (volume.restrict D)
  memL2_dx : ∀ i, MemLp (dx i) 2 (volume.restrict D)
  memL2_dxx : ∀ i j, MemLp (dxx i j) 2 (volume.restrict D)
  memL2_dt : MemLp dt 2 (volume.restrict D)
  weak_dx : ∀ i, IsWeakPartialX D i val (dx i)
  weak_dxx : ∀ i j, IsWeakPartialXX D i j val (dxx i j)
  weak_dt : IsWeakPartialT D val dt

/-- Standard Hilbert norm on `H^{2,1}(D)`. -/
noncomputable def h21Norm {n : ℕ} {D : Set (SpaceTime n)} (u : H21Data D) : ℝ :=
  Real.sqrt (
    l2NormSq (volume.restrict D) u.val +
    ∑ i : Fin n, l2NormSq (volume.restrict D) (u.dx i) +
    ∑ i : Fin n, ∑ j : Fin n, l2NormSq (volume.restrict D) (u.dxx i j) +
    l2NormSq (volume.restrict D) u.dt)

/-- Spatial gradient `∇ρ(x)` of a defining function `ρ` on `ℝ^n`. -/
noncomputable def spatialGrad {n : ℕ} (ρ : Space n → ℝ) (x : Space n) : Space n :=
  fun i => fderiv ℝ ρ x (Pi.single i 1)

/-- Outward unit normal vector `ν(x) = ∇ρ(x) / ‖∇ρ(x)‖₂` of `∂Ω` defined by `ρ < 0`. -/
noncomputable def outerUnitNormal {n : ℕ} (ρ : Space n → ℝ) (x : Space n) : Space n :=
  (Real.sqrt (eucNormSq (spatialGrad ρ x)))⁻¹ • spatialGrad ρ x

/-- `(n - 1)`-dimensional Hausdorff surface measure on `ℝ^n`. -/
noncomputable def surfMeasure (n : ℕ) : Measure (Space n) :=
  Measure.hausdorffMeasure ((n : ℝ) - 1)

/-- Surface divergence `div_Γ X = div X - νᵀ (DX) ν` on `∂Ω`. -/
noncomputable def tangentialDiv {n : ℕ} (ρ : Space n → ℝ)
    (X : Space n → Space n) (x : Space n) : ℝ :=
  (∑ i : Fin n, fderiv ℝ (fun y => X y i) x (Pi.single i 1)) -
  ∑ i : Fin n, ∑ j : Fin n,
    outerUnitNormal ρ x i * outerUnitNormal ρ x j *
      fderiv ℝ (fun y => X y i) x (Pi.single j 1)

/-- Lateral `L²(Γ × I)` energy computed with `surfMeasure n` on `Γ` and Lebesgue measure on `I`. -/
noncomputable def lateralL2Energy {n : ℕ} (Γ : Set (Space n)) (I : Set ℝ)
    (f : SpaceTime n → ℝ) : ENNReal :=
  ∫⁻ t in I, ∫⁻ x in Γ, ENNReal.ofReal ((f (x, t)) ^ 2) ∂(surfMeasure n)

/-- Intrinsic Gagliardo–Slobodeckij `L²(I; H^{1/2}(Γ))` seminorm squared. -/
noncomputable def lateralSlobodeckijHalfEnergy {n : ℕ} (Γ : Set (Space n)) (I : Set ℝ)
    (f : SpaceTime n → ℝ) : ENNReal :=
  ∫⁻ t in I, ∫⁻ x in Γ, ∫⁻ y in Γ,
    ENNReal.ofReal (((f (x, t) - f (y, t)) ^ 2) / (Real.sqrt (eucNormSq (x - y))) ^ n)
      ∂(surfMeasure n) ∂(surfMeasure n)

/-- Weak time derivative `gt = ∂_t g` on the lateral patch `Γ × I ⊂ ∂Ω × ℝ`. -/
def IsWeakLateralPartialT {n : ℕ} (Ω Γ : Set (Space n)) (I : Set ℝ)
    (g gt : SpaceTime n → ℝ) : Prop :=
  ∀ Φ : SpaceTime n → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) Φ → HasCompactSupport Φ →
    tsupport Φ ∩ (frontier Ω ×ˢ (Set.univ : Set ℝ)) ⊆ Γ ×ˢ I →
    ∫ t in I, ∫ x in Γ, g (x, t) * partialT Φ (x, t) ∂(surfMeasure n) =
      - ∫ t in I, ∫ x in Γ, gt (x, t) * Φ (x, t) ∂(surfMeasure n)

/-- An element of `H^{1/2, 1}(Γ × I) = L²(I; H^{1/2}(Γ)) ∩ H¹(I; L²(Γ))`. -/
structure H121Data {n : ℕ} (Ω Γ : Set (Space n)) (I : Set ℝ) where
  val : SpaceTime n → ℝ
  dt : SpaceTime n → ℝ
  measurable_val : Measurable val
  measurable_dt : Measurable dt
  fin_val : lateralL2Energy Γ I val < ⊤
  fin_slob : lateralSlobodeckijHalfEnergy Γ I val < ⊤
  fin_dt : lateralL2Energy Γ I dt < ⊤
  weak_dt : IsWeakLateralPartialT Ω Γ I val dt

/-- Standard norm on `H^{1/2, 1}(Γ × I)`. -/
noncomputable def h121Norm {n : ℕ} {Ω Γ : Set (Space n)} {I : Set ℝ}
    (g : H121Data Ω Γ I) : ℝ :=
  Real.sqrt ((lateralL2Energy Γ I g.val +
              lateralSlobodeckijHalfEnergy Γ I g.val +
              lateralL2Energy Γ I g.dt).toReal)

/-- An element of `H^{3/2, 1}(Γ × I) = L²(I; H^{3/2}(Γ)) ∩ H¹(I; L²(Γ))`. -/
structure H321Data {n : ℕ} (Ω Γ : Set (Space n)) (ρ : Space n → ℝ) (I : Set ℝ) where
  val : SpaceTime n → ℝ
  gradTan : Fin n → SpaceTime n → ℝ
  dt : SpaceTime n → ℝ
  measurable_val : Measurable val
  measurable_gradTan : ∀ i, Measurable (gradTan i)
  measurable_dt : Measurable dt
  fin_val : lateralL2Energy Γ I val < ⊤
  fin_gradTan : ∀ i, lateralL2Energy Γ I (gradTan i) < ⊤
  fin_gradTan_slob : ∀ i, lateralSlobodeckijHalfEnergy Γ I (gradTan i) < ⊤
  fin_dt : lateralL2Energy Γ I dt < ⊤
  ortho_gradTan : ∀ x ∈ Γ, ∀ t ∈ I,
    ∑ i : Fin n, gradTan i (x, t) * outerUnitNormal ρ x i = 0
  weak_gradTan : ∀ X : SpaceTime n → Space n,
    ContDiff ℝ (⊤ : ℕ∞) X → HasCompactSupport X →
    tsupport X ∩ (frontier Ω ×ˢ (Set.univ : Set ℝ)) ⊆ Γ ×ˢ I →
    (∀ x ∈ Γ, ∀ t ∈ I, ∑ i : Fin n, X (x, t) i * outerUnitNormal ρ x i = 0) →
    ∫ t in I, ∫ x in Γ,
      (val (x, t) * tangentialDiv ρ (fun y => X (y, t)) x +
        ∑ i : Fin n, gradTan i (x, t) * X (x, t) i) ∂(surfMeasure n) = 0
  weak_dt : IsWeakLateralPartialT Ω Γ I val dt

/-- Standard norm on `H^{3/2, 1}(Γ × I)`. -/
noncomputable def h321Norm {n : ℕ} {Ω Γ : Set (Space n)} {ρ : Space n → ℝ} {I : Set ℝ}
    (g : H321Data Ω Γ ρ I) : ℝ :=
  Real.sqrt ((lateralL2Energy Γ I g.val +
              ∑ i : Fin n, lateralL2Energy Γ I (g.gradTan i) +
              ∑ i : Fin n, lateralSlobodeckijHalfEnergy Γ I (g.gradTan i) +
              lateralL2Energy Γ I g.dt).toReal)

/-- Weak initial trace `u|_{ω × {0}} = u₀` via integration by parts in time. -/
def HasInitialTrace {n : ℕ} (D : Set (SpaceTime n)) (ω : Set (Space n))
    (u : H21Data D) (u₀ : Space n → ℝ) : Prop :=
  ∀ Φ : SpaceTime n → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) Φ → HasCompactSupport Φ →
    tsupport Φ ∩ closure D ⊆ D ∪ (ω ×ˢ {(0 : ℝ)}) →
    ∫ p in D, (u.val p * partialT Φ p + u.dt p * Φ p) =
      - ∫ x in ω, u₀ x * Φ (x, 0)

/-- Weak lateral Dirichlet trace `u|_{Γ × I} = g₀` via the divergence theorem in space. -/
def HasLateralDirichletTrace {n : ℕ} (D : Set (SpaceTime n)) (Γ : Set (Space n))
    (ρ : Space n → ℝ) (I : Set ℝ) (u : H21Data D) (g₀ : SpaceTime n → ℝ) : Prop :=
  ∀ (i : Fin n) (Φ : SpaceTime n → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) Φ → HasCompactSupport Φ →
    tsupport Φ ∩ closure D ⊆ D ∪ (Γ ×ˢ I) →
    ∫ p in D, (u.val p * partialX i Φ p + u.dx i p * Φ p) =
      ∫ t in I, ∫ x in Γ, g₀ (x, t) * Φ (x, t) * outerUnitNormal ρ x i ∂(surfMeasure n)

/-- Weak lateral Neumann trace `∂_ν u|_{Γ × I} = g₁` via Green's first identity. -/
def HasLateralNeumannTrace {n : ℕ} (D : Set (SpaceTime n)) (Γ : Set (Space n))
    (I : Set ℝ) (u : H21Data D) (g₁ : SpaceTime n → ℝ) : Prop :=
  ∀ Φ : SpaceTime n → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) Φ → HasCompactSupport Φ →
    tsupport Φ ∩ closure D ⊆ D ∪ (Γ ×ˢ I) →
    ∫ p in D, ((∑ i : Fin n, u.dx i p * partialX i Φ p) +
        (∑ i : Fin n, u.dxx i i p) * Φ p) =
      ∫ t in I, ∫ x in Γ, g₁ (x, t) * Φ (x, t) ∂(surfMeasure n)

/-- Does every smooth subdomain `D ⊂ Ω × (0, T)` with `ω × {0} ⊂ ∂D` and
`Γ × (ε, T - ε) ⊂ ∂D` admit a bounded extension from
`H^{3/2, 1}(Γ × (ε, T - ε)) × H^{1/2, 1}(Γ × (ε, T - ε)) × L²(ω)` to `H^{2,1}(D)`? -/
theorem main :
    ∀ (n : ℕ) (_ : 1 ≤ n)
      (Ω : Set (Space n)) (ρΩ : Space n → ℝ)
      (_ : IsSmoothBoundedDomain Ω ρΩ)
      (T : ℝ) (_ : 0 < T)
      (D : Set (SpaceTime n)) (ρD : SpaceTime n → ℝ)
      (_ : IsSmoothBoundedDomain D ρD)
      (_ : D ⊆ Ω ×ˢ Set.Ioo (0 : ℝ) T)
      (ω : Set (Space n)) (_ : IsOpen ω) (_ : IsConnected ω) (_ : ω ⊆ Ω)
      (Γ : Set (Space n)) (_ : Γ.Nonempty) (_ : Γ ⊆ frontier Ω)
      (_ : ∃ V : Set (Space n), IsOpen V ∧ Γ = frontier Ω ∩ V)
      (ε : ℝ) (_ : 0 < ε) (_ : ε < T - ε)
      (_ : ω ×ˢ {(0 : ℝ)} ⊆ frontier D)
      (_ : Γ ×ˢ Set.Ioo ε (T - ε) ⊆ frontier D),
    ∃ C : ℝ, 0 < C ∧
      ∀ (g₀ : H321Data Ω Γ ρΩ (Set.Ioo ε (T - ε)))
        (g₁ : H121Data Ω Γ (Set.Ioo ε (T - ε)))
        (u₀ : Space n → ℝ) (_ : MemLp u₀ 2 (volume.restrict ω)),
      ∃ u : H21Data D,
        HasInitialTrace D ω u u₀ ∧
        HasLateralDirichletTrace D Γ ρΩ (Set.Ioo ε (T - ε)) u g₀.val ∧
        HasLateralNeumannTrace D Γ (Set.Ioo ε (T - ε)) u g₁.val ∧
        h21Norm u ≤ C * h321Norm g₀ + C * h121Norm g₁ + C * l2Norm (volume.restrict ω) u₀ := by
  sorry

end OMA.S_mo_206376
