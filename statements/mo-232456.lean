import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Modify the jump set of a BV function

Source: https://mathoverflow.net/questions/232456

Let `Ω ⊂ ℝ^N` be a bounded open set with smooth boundary, and let `u ∈ BV(Ω)` have weak
derivative Radon measure `Du` with absolutely continuous part `∇u` and approximate jump set
`S_u` satisfying `H^{N-1}(S_u) < ∞`. Given a sequence `u_k ∈ BV(Ω)` converging weakly to `u`
in `BV(Ω)` such that `S_{u_k} → S_u` in Hausdorff distance, is it always possible to obtain
`ũ_k ∈ BV(Ω)` such that `S_{ũ_k} = S_{u_k}`, `ũ_k → u` in `L^1(Ω)`, and
`∫_Ω |∇ũ_k| dx → ∫_Ω |∇u| dx`?
-/

namespace OMA.S_mo_232456

/-- An open subset `Ω` of `ℝ^N` has smooth (`C^∞`) boundary if near every boundary point it is
cut out as the strict sublevel set of a smooth function with nonvanishing derivative. -/
def HasSmoothBoundary {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) : Prop :=
  ∀ p ∈ frontier Ω, ∃ U : Set (EuclideanSpace ℝ (Fin N)),
    IsOpen U ∧ p ∈ U ∧
    ∃ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ fderiv ℝ ψ p ≠ 0 ∧
      Ω ∩ U = {x ∈ U | ψ x < 0}

/-- `u ∈ BV(Ω)` with Lebesgue-Jordan decomposition of its distributional derivative
`D_i u = g_i · (volume|_Ω) + (σPos i - σNeg i)`, where `g = ∇u ∈ L^1(Ω; ℝ^N)` is the
absolutely continuous part and `σPos i, σNeg i` are mutually singular finite Borel measures on
`Ω` singular with respect to Lebesgue measure. -/
def IsBVWithDecomposition {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (σPos σNeg : Fin N → MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))) : Prop :=
  MeasureTheory.IntegrableOn u Ω MeasureTheory.volume ∧
  MeasureTheory.IntegrableOn g Ω MeasureTheory.volume ∧
  (∀ i : Fin N,
    MeasureTheory.IsFiniteMeasure (σPos i) ∧
    MeasureTheory.IsFiniteMeasure (σNeg i) ∧
    σPos i Ωᶜ = 0 ∧
    σNeg i Ωᶜ = 0 ∧
    MeasureTheory.Measure.MutuallySingular (σPos i) (σNeg i) ∧
    MeasureTheory.Measure.MutuallySingular (σPos i)
      (MeasureTheory.volume.restrict Ω) ∧
    MeasureTheory.Measure.MutuallySingular (σNeg i)
      (MeasureTheory.volume.restrict Ω)) ∧
  ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
    ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ i : Fin N,
      ∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        -((∫ x in Ω, g x i * φ x) +
          (∫ x, φ x ∂(σPos i)) -
          (∫ x, φ x ∂(σNeg i)))

/-- Weak-* convergence `u_k → u` in `BV(Ω)` on a bounded open set `Ω`: `L^1(Ω)` convergence of
`u_k` to `u` together with weak-* convergence of the Radon measures `D_i u_k` to `D_i u` against
continuous test functions vanishing outside `Ω` (i.e., `C_0(Ω)`). -/
def TendstoWeaklyBV {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (σPosSeq σNegSeq :
      ℕ → Fin N → MeasureTheory.Measure (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (σPos σNeg : Fin N → MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))) : Prop :=
  Filter.Tendsto (fun k : ℕ => ∫ x in Ω, |uSeq k x - u x|)
    Filter.atTop (nhds 0) ∧
  ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ,
    Continuous φ → (∀ x, x ∉ Ω → φ x = 0) →
    ∀ i : Fin N,
      Filter.Tendsto
        (fun k : ℕ =>
          (∫ x in Ω, gSeq k x i * φ x) +
            (∫ x, φ x ∂(σPosSeq k i)) -
            (∫ x, φ x ∂(σNegSeq k i)))
        Filter.atTop
        (nhds
          ((∫ x in Ω, g x i * φ x) +
            (∫ x, φ x ∂(σPos i)) -
            (∫ x, φ x ∂(σNeg i))))

/-- The open half-ball `{y ∈ B(x, r) | ⟨y - x, ν⟩ > 0}`. -/
def openHalfBall {N : ℕ} (x ν : EuclideanSpace ℝ (Fin N)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {y ∈ Metric.ball x r | 0 < @inner ℝ _ _ (y - x) ν}

/-- `x` is an approximate jump point of `u` if there exist distinct `a, b ∈ ℝ` and a unit
vector `ν ∈ ℝ^N` such that the mean `L^1` oscillation of `u` from `a` (resp. `b`) on the
half-ball `B^+(x, r, ν)` (resp. `B^-(x, r, ν)`) tends to `0` as `r → 0^+`. -/
def IsApproxJumpPoint {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Prop :=
  ∃ (a b : ℝ) (ν : EuclideanSpace ℝ (Fin N)),
    a ≠ b ∧ ‖ν‖ = 1 ∧
    Filter.Tendsto
      (fun r : ℝ =>
        (MeasureTheory.volume (openHalfBall x ν r)).toReal⁻¹ *
          ∫ y in openHalfBall x ν r, |u y - a|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    Filter.Tendsto
      (fun r : ℝ =>
        (MeasureTheory.volume (openHalfBall x (-ν) r)).toReal⁻¹ *
          ∫ y in openHalfBall x (-ν) r, |u y - b|)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- The approximate jump set `S_u ⊆ Ω` of `u` in `Ω`. -/
def jumpSet {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (u : EuclideanSpace ℝ (Fin N) → ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {x ∈ Ω | IsApproxJumpPoint u x}

/-- Can any `u ∈ BV(Ω)` with `H^{N-1}(S_u) < ∞` on a smooth bounded open domain `Ω ⊂ ℝ^N`,
given `u_k ∈ BV(Ω)` converging weakly in `BV(Ω)` to `u` with `S_{u_k} → S_u` in Hausdorff
distance, be approximated by `ũ_k ∈ BV(Ω)` with `S_{ũ_k} = S_{u_k}`, `ũ_k → u` in `L^1(Ω)`,
and `∫_Ω ‖∇ũ_k‖ dx → ∫_Ω ‖∇u‖ dx`? -/
theorem main :
    ∀ (N : ℕ), 0 < N →
    ∀ (Ω : Set (EuclideanSpace ℝ (Fin N))),
      IsOpen Ω → Bornology.IsBounded Ω → HasSmoothBoundary Ω →
    ∀ (u : EuclideanSpace ℝ (Fin N) → ℝ)
      (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (σPos σNeg : Fin N → MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))),
      IsBVWithDecomposition Ω u g σPos σNeg →
      MeasureTheory.Measure.hausdorffMeasure ((N - 1 : ℕ) : ℝ) (jumpSet Ω u) < ⊤ →
    ∀ (uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
      (gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (σPosSeq σNegSeq :
        ℕ → Fin N → MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))),
      (∀ k : ℕ,
        IsBVWithDecomposition Ω (uSeq k) (gSeq k) (σPosSeq k) (σNegSeq k)) →
      TendstoWeaklyBV Ω uSeq gSeq σPosSeq σNegSeq u g σPos σNeg →
      Filter.Tendsto
        (fun k : ℕ => Metric.hausdorffEDist (jumpSet Ω (uSeq k)) (jumpSet Ω u))
        Filter.atTop (nhds 0) →
    ∃ (uMod : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
      (gMod : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (σPosMod σNegMod :
        ℕ → Fin N → MeasureTheory.Measure (EuclideanSpace ℝ (Fin N))),
      (∀ k : ℕ,
        IsBVWithDecomposition Ω (uMod k) (gMod k) (σPosMod k) (σNegMod k)) ∧
      (∀ k : ℕ, jumpSet Ω (uMod k) = jumpSet Ω (uSeq k)) ∧
      Filter.Tendsto (fun k : ℕ => ∫ x in Ω, |uMod k x - u x|)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k : ℕ => ∫ x in Ω, ‖gMod k x‖)
        Filter.atTop (nhds (∫ x in Ω, ‖g x‖)) := by
  sorry

end OMA.S_mo_232456
