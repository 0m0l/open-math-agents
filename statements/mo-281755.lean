import Mathlib

/-!
# Uniformly positive holomorphic line bundles

Source: https://mathoverflow.net/questions/281755
Question (quoted): Can someone give me an example of a manifold that does not admits a uniformly positive holomorphic line bundle?

The two conclusions are a characterization and a counterexample. The
integer denoted both μ₀ and h₀ in the question is the tensor exponent m
on the given bundle (E or F). See Andreotti and Vesentini, "Sopra un
teorema di Kodaira", §§7, 9, pp. 299–300 and 304–305.

Use the additive group B of isometry classes of Hermitian holomorphic
line bundles under tensor product and the curvature homomorphism θ.
K denotes the canonical bundle with any fixed Hermitian metric. The
equivalence is valid for each such choice, hence also after quantifying
over that metric. Use real normalized curvature forms throughout.

In pointwise frames, a real (1,1)-form is recorded by q x v = αₓ(v,Jv).
The set forms consists of these functions. The allowed choices for σₚ
on X minus p can be any family σ, including the blowup forms in the
paper. The second equivalence allows arbitrary differential forms as
in the literal wording. Use esc consisting of escaping locally piecewise
smooth curves together with velocities expressed in the same frames.
The criterion produces a positive line bundle L whose own curvature
defines a complete Kähler metric. No auxiliary upper form is needed.

For the example we use holomorphic covering coordinates on the compact
Hopf surface (ℂ² minus the origin) modulo integer powers of dilation by e.
The coordinates are the local inverses of the covering. On overlaps,
transitions lift locally to continuous maps preserving the deck orbits,
proved holomorphic below. The two curvature forms are expressed upstairs.
-/

open Set Filter Topology MeasureTheory

noncomputable section
namespace OMA.S_mo_281755

abbrev Values (X U : Type) := X → U → ℝ

variable {X U : Type} [Zero U]

def Positive (q : Values X U) : Prop :=
  ∀ x, q x 0 = 0 ∧ ∀ v ≠ 0, 0 < q x v

/-- Every escaping curve has infinite length for the given squared speed. -/
def CompleteLength (esc : Set (ℝ → X × U)) (q : Values X U) : Prop :=
  ∀ c ∈ esc, ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.sqrt (q (c t).1 (c t).2)) = ⊤

/-- No condition at p is imposed on the chosen punctured-point form. -/
def Majorizes (σ : X → Set (Values X U)) (q : Values X U) : Prop :=
  ∀ p, ∃ a ∈ σ p, ∀ x ≠ p, ∀ v ≠ 0, a x v < q x v

variable {B : Type} [AddCommGroup B]

def Uniform (θ : B →+ Values X U) (K : B)
    (forms : Set (Values X U)) (σ : X → Set (Values X U))
    (esc : Set (ℝ → X × U)) : Prop :=
  ∃ (E : B) (m : ℕ) (φ : Values X U), 0 < m ∧ φ ∈ forms ∧
    Majorizes σ φ ∧ Positive (φ - θ K) ∧ CompleteLength esc (φ - θ K) ∧
    Positive (m • θ E - φ)

def CurvatureCriterion (θ : B →+ Values X U) (K : B)
    (σ : X → Set (Values X U)) (esc : Set (ℝ → X × U)) : Prop :=
  ∃ L : B, Positive (θ L) ∧ CompleteLength esc (θ L) ∧ Majorizes σ (θ K + θ L)

abbrev V := ℂ × ℂ
abbrev Two := V → V [⋀^Fin 2]→L[ℝ] ℝ
def deck (m : ℤ) (z : V) := Real.exp (m : ℝ) • z
abbrev P := {z : V // z ≠ 0}

/-- A compact connected quotient with holomorphic chart changes. -/
def Surface : Prop :=
  (∃ (Y : Type) (_ : TopologicalSpace Y) (p : P → Y),
    T2Space Y ∧ SecondCountableTopology Y ∧ CompactSpace Y ∧ ConnectedSpace Y ∧
    Function.Surjective p ∧ IsCoveringMap p ∧
    ∀ z w, p w = p z ↔ ∃ m : ℤ, w.val = deck m z.val) ∧
  ∀ (u : V → V) (z : V), z ≠ 0 → ContinuousAt u z →
    (∀ᶠ w in 𝓝 z, ∃ m : ℤ, u w = deck m w) → DifferentiableAt ℂ u z

/-- Pulled-back line bundle curvature has local real connection one-forms A,
and descends under every deck transformation. Values at the origin are unused. -/
def Connection (ω : Two) : Prop :=
  (∀ z ≠ 0, ∃ A : V → V [⋀^Fin 1]→L[ℝ] ℝ,
    ContDiffAt ℝ 2 A z ∧ ω =ᶠ[𝓝 z] extDeriv A) ∧
  ∀ (m : ℤ) z, z ≠ 0 → ∀ v : Fin 2 → V,
    ω (deck m z) (fderiv ℝ (deck m) z ∘ v) = ω z v

/-- The example already obstructs the two strict inequalities alone, even
without the completeness, puncture or type conditions on the upper form. -/
theorem main :
    (∀ {X U : Type} [Zero U] {B : Type} [AddCommGroup B]
      (θ : B →+ Values X U) (K : B) (forms : Set (Values X U)),
      (∀ b, θ b ∈ forms) → ∀ esc : Set (ℝ → X × U),
        (∀ σ, Uniform θ K forms σ esc ↔ CurvatureCriterion θ K σ esc) ∧
        (Uniform θ K forms (fun _ => forms) esc ↔
          ∃ L : B, Positive (θ L) ∧ CompleteLength esc (θ L))) ∧
    Surface ∧
    ∀ E K : Two, Connection E → Connection K →
      ¬ ∃ (m : ℕ) (φ : V → V → ℝ), ∀ z ≠ 0, ∀ v ≠ 0,
        K z ![v, Complex.I • v] < φ z v ∧ φ z v < m * E z ![v, Complex.I • v] := by
  sorry

end OMA.S_mo_281755
