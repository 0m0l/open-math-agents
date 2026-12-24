import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

universe u

namespace OMA.S_mo_217958

def HalfSpace (n : ℕ) : Set (Fin (n + 2) → ℝ) :=
  { x | 0 ≤ x (Fin.last (n + 1)) }

def BoundaryHyperplane (n : ℕ) : Set (Fin (n + 2) → ℝ) :=
  { x | x (Fin.last (n + 1)) = 0 }

def HasLorentzianSignature (m : ℕ)
    (g : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∃ A : (Fin (m + 1) → ℝ) ≃ₗ[ℝ] (Fin (m + 1) → ℝ),
    ∀ v w : Fin (m + 1) → ℝ,
      g v w = -(A v 0) * (A w 0) + ∑ i : Fin m, (A v i.succ) * (A w i.succ)

def HasTimelikeBoundaryAt (n : ℕ)
    (g : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∃ A : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ),
    ∀ v w : Fin (n + 1) → ℝ,
      g (Fin.snoc v 0) (Fin.snoc w 0) =
        -(A v 0) * (A w 0) + ∑ i : Fin n, (A v i.succ) * (A w i.succ)

structure BoundaryChart (n : ℕ) (M : Type u) [TopologicalSpace M] where
  source : Set M
  target : Set (Fin (n + 2) → ℝ)
  toFun : M → (Fin (n + 2) → ℝ)
  invFun : (Fin (n + 2) → ℝ) → M
  isOpen_source : IsOpen source
  target_subset : target ⊆ HalfSpace n
  isOpen_target : ∃ U : Set (Fin (n + 2) → ℝ), IsOpen U ∧ target = U ∩ HalfSpace n
  mapsTo : Set.MapsTo toFun source target
  inv_mapsTo : Set.MapsTo invFun target source
  left_inv : ∀ x ∈ source, invFun (toFun x) = x
  right_inv : ∀ y ∈ target, toFun (invFun y) = y
  continuousOn_toFun : ContinuousOn toFun source
  continuousOn_invFun : ContinuousOn invFun target

structure SpacetimeWithTimelikeBoundary (n : ℕ) (M : Type u) [TopologicalSpace M] where
  atlas : Set (BoundaryChart n M)
  cover : ∀ p : M, ∃ e ∈ atlas, p ∈ e.source
  smooth_transition :
    ∀ e₁ ∈ atlas, ∀ e₂ ∈ atlas,
      ContDiffOn ℝ (⊤ : ℕ∞) (e₂.toFun ∘ e₁.invFun) (e₁.target ∩ e₁.invFun ⁻¹' e₂.source)
  metric :
    BoundaryChart n M → (Fin (n + 2) → ℝ) →
      (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ
  metric_smooth :
    ∀ e ∈ atlas, ∀ v w : Fin (n + 2) → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun y => metric e y v w) e.target
  metric_lorentzian :
    ∀ e ∈ atlas, ∀ y ∈ e.target, HasLorentzianSignature (n + 1) (metric e y)
  metric_compat :
    ∀ e₁ ∈ atlas, ∀ e₂ ∈ atlas, ∀ p ∈ e₁.source ∩ e₂.source,
      ∀ v w : Fin (n + 2) → ℝ,
        metric e₂ (e₂.toFun p)
          (fderivWithin ℝ (e₂.toFun ∘ e₁.invFun)
            (e₁.target ∩ e₁.invFun ⁻¹' e₂.source) (e₁.toFun p) v)
          (fderivWithin ℝ (e₂.toFun ∘ e₁.invFun)
            (e₁.target ∩ e₁.invFun ⁻¹' e₂.source) (e₁.toFun p) w) =
          metric e₁ (e₁.toFun p) v w
  boundary_timelike :
    ∀ e ∈ atlas, ∀ y ∈ e.target, y ∈ BoundaryHyperplane n →
      HasTimelikeBoundaryAt n (metric e y)
  timeOrient : BoundaryChart n M → (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ)
  timeOrient_smooth : ∀ e ∈ atlas, ContDiffOn ℝ (⊤ : ℕ∞) (timeOrient e) e.target
  timeOrient_timelike :
    ∀ e ∈ atlas, ∀ y ∈ e.target, metric e y (timeOrient e y) (timeOrient e y) < 0
  timeOrient_compat :
    ∀ e₁ ∈ atlas, ∀ e₂ ∈ atlas, ∀ p ∈ e₁.source ∩ e₂.source,
      fderivWithin ℝ (e₂.toFun ∘ e₁.invFun)
        (e₁.target ∩ e₁.invFun ⁻¹' e₂.source) (e₁.toFun p)
        (timeOrient e₁ (e₁.toFun p)) =
        timeOrient e₂ (e₂.toFun p)

def IsSmoothCurveOn {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) (a b : ℝ) (c : ℝ → M) : Prop :=
  a < b ∧ ContinuousOn c (Set.Icc a b) ∧
    ∀ e ∈ S.atlas, ∀ t ∈ Set.Icc a b, c t ∈ e.source →
      ∃ δ > 0,
        Set.MapsTo c (Set.Icc a b ∩ Set.Ioo (t - δ) (t + δ)) e.source ∧
          ContDiffOn ℝ (⊤ : ℕ∞) (e.toFun ∘ c) (Set.Icc a b ∩ Set.Ioo (t - δ) (t + δ))

def IsPastCausalVel {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) (e : BoundaryChart n M)
    (y v : Fin (n + 2) → ℝ) : Prop :=
  S.metric e y v v ≤ 0 ∧ 0 < S.metric e y (S.timeOrient e y) v

def IsFutureCausalVel {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) (e : BoundaryChart n M)
    (y v : Fin (n + 2) → ℝ) : Prop :=
  S.metric e y v v ≤ 0 ∧ S.metric e y (S.timeOrient e y) v < 0

def IsPastTimelikeVel {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) (e : BoundaryChart n M)
    (y v : Fin (n + 2) → ℝ) : Prop :=
  S.metric e y v v < 0 ∧ 0 < S.metric e y (S.timeOrient e y) v

def IsPiecewiseSmoothPastCausal {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) (a b : ℝ) (c : ℝ → M) : Prop :=
  ∃ (k : ℕ) (pts : Fin (k + 2) → ℝ),
    pts 0 = a ∧ pts (Fin.last (k + 1)) = b ∧ StrictMono pts ∧
      ∀ j : Fin (k + 1),
        IsSmoothCurveOn S (pts j.castSucc) (pts j.succ) c ∧
          ∀ t ∈ Set.Icc (pts j.castSucc) (pts j.succ),
            ∃ e ∈ S.atlas, c t ∈ e.source ∧
              IsPastCausalVel S e (e.toFun (c t))
                (derivWithin (e.toFun ∘ c) (Set.Icc (pts j.castSucc) (pts j.succ)) t)

def IsPiecewiseSmoothFutureCausal {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) (a b : ℝ) (c : ℝ → M) : Prop :=
  ∃ (k : ℕ) (pts : Fin (k + 2) → ℝ),
    pts 0 = a ∧ pts (Fin.last (k + 1)) = b ∧ StrictMono pts ∧
      ∀ j : Fin (k + 1),
        IsSmoothCurveOn S (pts j.castSucc) (pts j.succ) c ∧
          ∀ t ∈ Set.Icc (pts j.castSucc) (pts j.succ),
            ∃ e ∈ S.atlas, c t ∈ e.source ∧
              IsFutureCausalVel S e (e.toFun (c t))
                (derivWithin (e.toFun ∘ c) (Set.Icc (pts j.castSucc) (pts j.succ)) t)

def IsPiecewiseSmoothPastTimelike {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) (a b : ℝ) (c : ℝ → M) : Prop :=
  ∃ (k : ℕ) (pts : Fin (k + 2) → ℝ),
    pts 0 = a ∧ pts (Fin.last (k + 1)) = b ∧ StrictMono pts ∧
      ∀ j : Fin (k + 1),
        IsSmoothCurveOn S (pts j.castSucc) (pts j.succ) c ∧
          ∀ t ∈ Set.Icc (pts j.castSucc) (pts j.succ),
            ∃ e ∈ S.atlas, c t ∈ e.source ∧
              IsPastTimelikeVel S e (e.toFun (c t))
                (derivWithin (e.toFun ∘ c) (Set.Icc (pts j.castSucc) (pts j.succ)) t)

def causalPast {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) (p : M) : Set M :=
  { q | q = p ∨ ∃ c : ℝ → M, IsPiecewiseSmoothPastCausal S 0 1 c ∧ c 0 = p ∧ c 1 = q }

def causalFuture {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) (p : M) : Set M :=
  { q | q = p ∨ ∃ c : ℝ → M, IsPiecewiseSmoothFutureCausal S 0 1 c ∧ c 0 = p ∧ c 1 = q }

def chronologicalPast {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) (p : M) : Set M :=
  { q | ∃ c : ℝ → M, IsPiecewiseSmoothPastTimelike S 0 1 c ∧ c 0 = p ∧ c 1 = q }

noncomputable def lorentzianSpeed {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) (c : ℝ → M) (a b t : ℝ) : ℝ :=
  let e := Classical.choose (S.cover (c t))
  let v := derivWithin (e.toFun ∘ c) (Set.Icc a b) t
  Real.sqrt (-(S.metric e (e.toFun (c t)) v v))

noncomputable def lorentzianLength {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) (a b : ℝ) (c : ℝ → M) : ℝ :=
  ∫ t in Set.Icc a b, lorentzianSpeed S c a b t

noncomputable def timeSeparation {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) (p q : M) : ENNReal :=
  sSup { L : ENNReal | ∃ c : ℝ → M,
    IsPiecewiseSmoothPastCausal S 0 1 c ∧ c 0 = p ∧ c 1 = q ∧
      L = ENNReal.ofReal (lorentzianLength S 0 1 c) }

def IsStronglyCausal {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) : Prop :=
  ∀ (p : M) (U : Set M), U ∈ nhds p →
    ∃ V ∈ nhds p, V ⊆ U ∧
      ∀ (a b : ℝ) (c : ℝ → M), IsPiecewiseSmoothPastCausal S a b c →
        c a ∈ V → c b ∈ V → ∀ t ∈ Set.Icc a b, c t ∈ U

def IsGloballyHyperbolic {n : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SpacetimeWithTimelikeBoundary n M) : Prop :=
  IsStronglyCausal S ∧
    ∀ x y : M, IsCompact (causalPast S x ∩ causalFuture S y)

theorem main :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ConnectedSpace M]
      (S : SpacetimeWithTimelikeBoundary n M),
      IsGloballyHyperbolic S →
      ∀ (p q : M), q ∈ chronologicalPast S p →
      ∀ (γ : ℝ → M), IsPiecewiseSmoothPastCausal S 0 1 γ → γ 0 = q →
        StrictMono (fun lam : Set.Icc (0 : ℝ) 1 => timeSeparation S p (γ lam.1)) := by
  sorry

end OMA.S_mo_217958
