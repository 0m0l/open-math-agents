import Mathlib

/-!
# Hypothetical uniqueness of an embedding of a Riemannian manifold to a compact Kahler one

Source: https://mathoverflow.net/questions/325588

Given a real-analytic Riemannian manifold `(X, g)` of dimension `d`, consider a real-analytic
Kahler manifold `(M, G)` of complex dimension `d` equipped with:
1. a real-analytic totally real isometric embedding `iota : X -> M` (`g = iota^* G`,
   `T_{iota x} X cap J(T_{iota x} X) = 0`), and
2. a real-analytic antiholomorphic isometric involution `tau : M -> M` whose fixed point set
   is precisely `Set.range iota`.

We formalize the two uniqueness questions asked in MathOverflow 325588:
- `GermUniqueness` (Paragraph 1): for every compact connected real-analytic Riemannian manifold
  `X`, any two compact connected real-analytic Kahler embeddings `(M1, G1, iota1, tau1)` and
  `(M2, G2, iota2, tau2)` are isomorphic as germs of Kahler manifolds around `X` (i.e. there
  exist open neighborhoods `U1` of `range iota1` and `U2` of `range iota2` and a biholomorphic
  isometry `Phi : U1 -> U2` carrying `range iota1` onto `range iota2`).
- `CompactGlobalUniqueness` (Paragraph 2 / title): for every compact connected real-analytic
  Riemannian manifold `X`, any two compact connected real-analytic Kahler embeddings have
  homeomorphic (hence a fortiori biholomorphically isometric) ambient compact Kahler manifolds.

The theorem `main` states the disjunction `GermUniqueness \/ CompactGlobalUniqueness`, so a
disproof (`¬ main`) simultaneously refutes both uniqueness questions (even under the strongest
compactness, connectedness, and isometric-involution hypotheses, and even under the weakest
equivalence notions).
-/

namespace OMA.S_mo_325588

open scoped Manifold

/-- Real model space `Fin d -> ℝ`. -/
abbrev RealModel (d : ℕ) : Type := Fin d → ℝ

/-- Complex model space `Fin d -> ℂ`. -/
abbrev ComplexModel (d : ℕ) : Type := Fin d → ℂ

/-- Real `ℝ`-linear multiplication by `Complex.I` on `Fin d -> ℂ` (the complex structure `J`). -/
noncomputable def mulICLM (d : ℕ) : ComplexModel d →L[ℝ] ComplexModel d :=
  ((Complex.I : ℂ) • ContinuousLinearMap.id ℂ (ComplexModel d)).restrictScalars ℝ

/-- Chart pullback of a real bilinear metric on a real manifold `X` along a chart `e`. -/
noncomputable def realMetricChart {d : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (RealModel d) X]
    (g : X → RealModel d →L[ℝ] RealModel d →L[ℝ] ℝ)
    (e : OpenPartialHomeomorph X (RealModel d)) (y : RealModel d) :
    RealModel d →L[ℝ] RealModel d →L[ℝ] ℝ :=
  let L := mfderiv 𝓘(ℝ, RealModel d) 𝓘(ℝ, RealModel d) e.symm y
  ((g (e.symm y)).comp L).flip.comp L |>.flip

/-- Chart pullback of a real bilinear metric on a complex manifold `M` along a chart `e`. -/
noncomputable def complexMetricChart {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (ComplexModel d) M]
    (G : M → ComplexModel d →L[ℝ] ComplexModel d →L[ℝ] ℝ)
    (e : OpenPartialHomeomorph M (ComplexModel d)) (z : ComplexModel d) :
    ComplexModel d →L[ℝ] ComplexModel d →L[ℝ] ℝ :=
  let L := mfderiv 𝓘(ℝ, ComplexModel d) 𝓘(ℝ, ComplexModel d) e.symm z
  ((G (e.symm z)).comp L).flip.comp L |>.flip

/-- The skew-symmetric Kahler 2-form `2 * omega_G(v, w) = G(J v, w) - G(J w, v)` in a chart. -/
noncomputable def kahlerFormChart {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (ComplexModel d) M]
    (G : M → ComplexModel d →L[ℝ] ComplexModel d →L[ℝ] ℝ)
    (e : OpenPartialHomeomorph M (ComplexModel d)) (z : ComplexModel d) :
    ContinuousAlternatingMap ℝ (ComplexModel d) ℝ (Fin 2) :=
  let B : ComplexModel d →L[ℝ] ComplexModel d →L[ℝ] ℝ :=
    (complexMetricChart G e z).comp (mulICLM d)
  let toAlt1 : (ComplexModel d →L[ℝ] ℝ) →L[ℝ]
      ContinuousAlternatingMap ℝ (ComplexModel d) ℝ (Fin 1) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1))
      |>.toContinuousLinearEquiv.toContinuousLinearMap
  ContinuousAlternatingMap.alternatizeUncurryFin (toAlt1.comp B)

/-- A compact connected real-analytic Riemannian manifold of dimension `d`. -/
structure CompactRealAnalyticRiem (d : ℕ) where
  X : Type
  instTop : TopologicalSpace X
  instT2 : letI := instTop; T2Space X
  instCompact : letI := instTop; CompactSpace X
  instConnected : letI := instTop; ConnectedSpace X
  instChart : letI := instTop; ChartedSpace (RealModel d) X
  instMan : letI := instTop; letI := instChart
    IsManifold 𝓘(ℝ, RealModel d) (⊤ : WithTop ℕ∞) X
  g : X → RealModel d →L[ℝ] RealModel d →L[ℝ] ℝ
  g_symm : ∀ x v w, g x v w = g x w v
  g_pos : ∀ x v, v ≠ 0 → 0 < g x v v
  g_analytic : letI := instTop; letI := instChart
    ∀ e ∈ atlas (RealModel d) X,
      ContDiffOn ℝ (⊤ : WithTop ℕ∞) (realMetricChart g e) e.target

/-- A compact connected real-analytic Kahler manifold of complex dimension `d` equipped with a
real-analytic totally real isometric embedding of `X` and an antiholomorphic isometric involution
whose fixed point set is `Set.range iota`. -/
structure CompactKahlerEmbedding {d : ℕ} (X : CompactRealAnalyticRiem d) where
  M : Type
  instTop : TopologicalSpace M
  instT2 : letI := instTop; T2Space M
  instCompact : letI := instTop; CompactSpace M
  instConnected : letI := instTop; ConnectedSpace M
  instChart : letI := instTop; ChartedSpace (ComplexModel d) M
  instComplexMan : letI := instTop; letI := instChart
    IsManifold 𝓘(ℂ, ComplexModel d) (⊤ : WithTop ℕ∞) M
  instRealMan : letI := instTop; letI := instChart
    IsManifold 𝓘(ℝ, ComplexModel d) (⊤ : WithTop ℕ∞) M
  G : M → ComplexModel d →L[ℝ] ComplexModel d →L[ℝ] ℝ
  G_symm : ∀ p v w, G p v w = G p w v
  G_pos : ∀ p v, v ≠ 0 → 0 < G p v v
  G_hermitian : ∀ p v w, G p (Complex.I • v) (Complex.I • w) = G p v w
  G_analytic : letI := instTop; letI := instChart
    ∀ e ∈ atlas (ComplexModel d) M,
      ContDiffOn ℝ (⊤ : WithTop ℕ∞) (complexMetricChart G e) e.target
  G_kahler : letI := instTop; letI := instChart
    ∀ e ∈ atlas (ComplexModel d) M, ∀ z ∈ e.target,
      extDeriv (kahlerFormChart G e) z = 0
  iota : X.X → M
  iota_analytic : letI := X.instTop; letI := X.instChart; letI := instTop; letI := instChart
    ContMDiff 𝓘(ℝ, RealModel d) 𝓘(ℝ, ComplexModel d) (⊤ : WithTop ℕ∞) iota
  iota_embedding : letI := X.instTop; letI := instTop
    Topology.IsEmbedding iota
  iota_isometric : letI := X.instTop; letI := X.instChart; letI := instTop; letI := instChart
    ∀ (x : X.X) (v w : RealModel d),
      let L : RealModel d →L[ℝ] ComplexModel d :=
        mfderiv 𝓘(ℝ, RealModel d) 𝓘(ℝ, ComplexModel d) iota x
      G (iota x) (L v) (L w) = X.g x v w
  iota_totallyReal : letI := X.instTop; letI := X.instChart; letI := instTop; letI := instChart
    ∀ (x : X.X) (v w : RealModel d),
      let L : RealModel d →L[ℝ] ComplexModel d :=
        mfderiv 𝓘(ℝ, RealModel d) 𝓘(ℝ, ComplexModel d) iota x
      L v = Complex.I • L w → v = 0 ∧ w = 0
  tau : M → M
  tau_analytic : letI := instTop; letI := instChart
    ContMDiff 𝓘(ℝ, ComplexModel d) 𝓘(ℝ, ComplexModel d) (⊤ : WithTop ℕ∞) tau
  tau_invol : ∀ p, tau (tau p) = p
  tau_antiholomorphic : letI := instTop; letI := instChart
    ∀ (p : M) (v : ComplexModel d),
      let L : ComplexModel d →L[ℝ] ComplexModel d :=
        mfderiv 𝓘(ℝ, ComplexModel d) 𝓘(ℝ, ComplexModel d) tau p
      L (Complex.I • v) = -(Complex.I • L v)
  tau_isometric : letI := instTop; letI := instChart
    ∀ (p : M) (v w : ComplexModel d),
      let L : ComplexModel d →L[ℝ] ComplexModel d :=
        mfderiv 𝓘(ℝ, ComplexModel d) 𝓘(ℝ, ComplexModel d) tau p
      G (tau p) (L v) (L w) = G p v w
  tau_fix : {p : M | tau p = p} = Set.range iota

/-- Two Kahler embeddings of `X` are isomorphic as germs of Kahler manifolds around `X`. -/
def AreKahlerGermIso {d : ℕ} {X : CompactRealAnalyticRiem d}
    (E₁ E₂ : CompactKahlerEmbedding X) : Prop :=
  letI := E₁.instTop
  letI := E₁.instChart
  letI := E₂.instTop
  letI := E₂.instChart
  ∃ (U₁ : Set E₁.M) (U₂ : Set E₂.M),
    IsOpen U₁ ∧ Set.range E₁.iota ⊆ U₁ ∧
    IsOpen U₂ ∧ Set.range E₂.iota ⊆ U₂ ∧
    ∃ (Φ : E₁.M → E₂.M) (Ψ : E₂.M → E₁.M),
      Set.MapsTo Φ U₁ U₂ ∧ Set.MapsTo Ψ U₂ U₁ ∧
      (∀ p ∈ U₁, Ψ (Φ p) = p) ∧ (∀ q ∈ U₂, Φ (Ψ q) = q) ∧
      ContMDiffOn 𝓘(ℂ, ComplexModel d) 𝓘(ℂ, ComplexModel d) (⊤ : WithTop ℕ∞) Φ U₁ ∧
      ContMDiffOn 𝓘(ℂ, ComplexModel d) 𝓘(ℂ, ComplexModel d) (⊤ : WithTop ℕ∞) Ψ U₂ ∧
      Φ '' Set.range E₁.iota = Set.range E₂.iota ∧
      (∀ p ∈ U₁, ∀ v w : ComplexModel d,
        E₂.G (Φ p)
          (mfderivWithin 𝓘(ℝ, ComplexModel d) 𝓘(ℝ, ComplexModel d) Φ U₁ p v)
          (mfderivWithin 𝓘(ℝ, ComplexModel d) 𝓘(ℝ, ComplexModel d) Φ U₁ p w) =
          E₁.G p v w)

/-- Paragraph 1 of MO 325588: germ uniqueness of Kahler embeddings around `X`. -/
def GermUniqueness : Prop :=
  ∀ (d : ℕ) (X : CompactRealAnalyticRiem d) (E₁ E₂ : CompactKahlerEmbedding X),
    AreKahlerGermIso E₁ E₂

/-- Paragraph 2 / title of MO 325588: global uniqueness of compact Kahler embeddings (even up to
homeomorphism). -/
def CompactGlobalUniqueness : Prop :=
  ∀ (d : ℕ) (X : CompactRealAnalyticRiem d) (E₁ E₂ : CompactKahlerEmbedding X),
    letI := E₁.instTop
    letI := E₂.instTop
    Nonempty (E₁.M ≃ₜ E₂.M)

/-- Disjunction of the two uniqueness questions in MO 325588; a disproof refutes both. -/
theorem main : GermUniqueness ∨ CompactGlobalUniqueness := by
  sorry

end OMA.S_mo_325588
