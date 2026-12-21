import Mathlib

/-!
# Stability of weak solutions to quasilinear parabolic equations

Source: https://mathoverflow.net/questions/355261 (Adi, 2020-03-19; CC BY-SA).

For `1 < p < ∞`, let `A(x,t,ζ)` satisfy
`C₀ |ζ|^p ≤ A(x,t,ζ) · ζ` and `|A(x,t,ζ)| ≤ C₁ |ζ|^(p-1)`,
where `C₀,C₁ > 0`. Assume measurability and let `u` be a local weak solution
of `u_t - div A(x,t,∇u) = 0` in
`C^0(0,T; L²(Ω)) ∩ L^p(0,T; W^{1,p}(Ω))`.
For a fixed interior cylinder `Q`, does there exist a sequence of smooth
`A_k(x,t,ζ)` with the same bounds such that the problem with flux `A_k`
and data `u` on the parabolic boundary of `Q` has a unique weak solution
`u_k`, and `u_k` converges to `u` locally in `Q`?

The fluxes are defined on the original space-time domain. The bounds hold
for all gradient inputs, including zero. Smoothness is joint in space, time,
and gradient, including at zero gradient. No monotonicity
or convergence of the fluxes is assumed. The bottom trace is taken in `L²`
and the lateral condition is membership of the difference in `W^{1,p}_0`.
Solutions are identified up to almost-everywhere equality. The post leaves
the topology of local convergence unspecified. We use `L²` on compact
subsets of `Q`.
-/

namespace OMA.S_mo_355261

open Set Filter MeasureTheory
open scoped ENNReal Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev SpaceTime (n : ℕ) := Space n × ℝ
abbrev Flux (n : ℕ) := SpaceTime n → Space n → Space n

def IsTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set E) (φ : E → ℝ) : Prop :=
  ContDiff ℝ ⊤ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D

noncomputable def spatialDeriv {n : ℕ} (φ : Space n → ℝ)
    (x : Space n) (i : Fin n) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

def HasSpatialGradient {n : ℕ} (D : Set (Space n))
    (v : Space n → ℝ) (g : Space n → Space n) : Prop :=
  ∀ (i : Fin n) (φ : Space n → ℝ), IsTest D φ →
    (∫ x in D, g x i * φ x) = -(∫ x in D, v x * spatialDeriv φ x i)

/-- The time slices are in `L²` and vary continuously in its norm. -/
def ContinuousInL2 {n : ℕ} (D : Set (Space n)) (I : Set ℝ)
    (u : SpaceTime n → ℝ) : Prop :=
  ∀ t ∈ I,
    MemLp (fun x => u (x, t)) 2 (volume.restrict D) ∧
      Tendsto (fun s : ℝ => eLpNorm (fun x => u (x, s) - u (x, t)) 2 (volume.restrict D))
        (𝓝[I] t) (𝓝 0)

/-- The flux has the prescribed coercivity and growth for every gradient input. -/
def StructureBounds {n : ℕ} (Q : Set (SpaceTime n)) (p C₀ C₁ : ℝ) (A : Flux n) : Prop :=
  ∀ z ∈ Q, ∀ ξ : Space n,
    C₀ * ‖ξ‖ ^ p ≤ inner ℝ (A z ξ) ξ ∧ ‖A z ξ‖ ≤ C₁ * ‖ξ‖ ^ (p - 1)

/-- The energy class and distributional equation on the open cylinder. -/
def WeakSolution {n : ℕ} (D : Set (Space n)) (a b p : ℝ)
    (A : Flux n) (u : SpaceTime n → ℝ) (g : SpaceTime n → Space n) : Prop :=
  let Q := D ×ˢ Ioo a b
  ContinuousInL2 D (Ioo a b) u ∧
    MemLp u (ENNReal.ofReal p) (volume.restrict Q) ∧
    MemLp g (ENNReal.ofReal p) (volume.restrict Q) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo a b)),
      HasSpatialGradient D (fun x => u (x, t)) (fun x => g (x, t))) ∧
    LocallyIntegrableOn (fun z => A z (g z)) Q volume ∧
    ∀ φ : SpaceTime n → ℝ, IsTest Q φ →
      (∫ z in Q, -(u z * fderiv ℝ φ z (0, 1)) +
        ∑ i : Fin n, (A z (g z)) i * fderiv ℝ φ z (EuclideanSpace.single i 1, 0)) = 0

/-- The difference has zero spatial Sobolev trace, expressed by density of test functions. -/
def ZeroLateralTrace {n : ℕ} (D : Set (Space n)) (a b p : ℝ)
    (v : SpaceTime n → ℝ) (g : SpaceTime n → Space n) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Ioo a b)), ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ φ : Space n → ℝ, IsTest D φ ∧
      (eLpNorm (fun x => v (x, t) - φ x) (ENNReal.ofReal p) (volume.restrict D) +
       eLpNorm (fun x => g (x, t) -
         (WithLp.toLp 2 (spatialDeriv φ x) : Space n))
         (ENNReal.ofReal p) (volume.restrict D)) < ε

/-- The weak Dirichlet problem with the original solution as boundary data. -/
def DirichletSolution {n : ℕ} (D : Set (Space n)) (a b p : ℝ) (B : Flux n)
    (u : SpaceTime n → ℝ) (du : SpaceTime n → Space n) (v : SpaceTime n → ℝ) : Prop :=
  ∃ g : SpaceTime n → Space n,
    WeakSolution D a b p B v g ∧
    ContinuousInL2 D (Ico a b) v ∧
    ((fun x => v (x, a)) =ᵐ[volume.restrict D] (fun x => u (x, a))) ∧
    ZeroLateralTrace D a b p (v - u) (g - du)

def ConvergesLocallyInL2 {n : ℕ} (Q : Set (SpaceTime n))
    (v : ℕ → SpaceTime n → ℝ) (u : SpaceTime n → ℝ) : Prop :=
  ∀ K : Set (SpaceTime n), IsCompact K → K ⊆ Q →
    Tendsto (fun k => eLpNorm (v k - u) 2 (volume.restrict K)) atTop (𝓝 0)

theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (Ω : Set (Space n)), IsOpen Ω →
    ∀ T : ℝ, 0 < T →
    ∀ p : ℝ, 1 < p →
    ∀ C₀ C₁ : ℝ, 0 < C₀ → 0 < C₁ →
    ∀ (A : Flux n) (u : SpaceTime n → ℝ) (du : SpaceTime n → Space n),
      Measurable (Function.uncurry A) →
      StructureBounds (Ω ×ˢ Ioo 0 T) p C₀ C₁ A →
      WeakSolution Ω 0 T p A u du →
    ∀ (D : Set (Space n)), IsOpen D → D.Nonempty →
      IsCompact (closure D) → closure D ⊆ Ω →
    ∀ a b : ℝ, 0 < a → a < b → b < T →
      let Q := D ×ˢ Ioo a b
      ∃ (B : ℕ → Flux n) (v : ℕ → SpaceTime n → ℝ),
        (∀ k, ContDiffOn ℝ ⊤ (Function.uncurry (B k)) ((Ω ×ˢ Ioo 0 T) ×ˢ univ) ∧
          StructureBounds (Ω ×ˢ Ioo 0 T) p C₀ C₁ (B k) ∧
          DirichletSolution D a b p (B k) u du (v k) ∧
          ∀ w, DirichletSolution D a b p (B k) u du w →
            w =ᵐ[volume.restrict Q] v k) ∧
        ConvergesLocallyInL2 Q v u := by
  sorry

end OMA.S_mo_355261
