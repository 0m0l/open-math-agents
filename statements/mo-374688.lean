import Mathlib

namespace OMA.S_mo_374688

/-- A map `h : E → F` between real normed spaces is arc-analytic on an open set `U ⊆ E`
if its composition with every real-analytic curve into `U` is real-analytic. -/
def IsArcAnalyticOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (h : E → F) : Prop :=
  ∀ (γ : ℝ → E) (t₀ : ℝ), γ t₀ ∈ U → AnalyticAt ℝ γ t₀ → AnalyticAt ℝ (fun t => h (γ t)) t₀

/-- A subset `W` of a real normed space `G` is semianalytic if every point of `G` has an
open neighborhood on which `W` is a finite union of finite intersections of real-analytic
zero-sets and strict positivity sets. -/
def IsSemianalyticSet {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (W : Set G) : Prop :=
  ∀ p : G, ∃ Np : Set G, IsOpen Np ∧ p ∈ Np ∧
    ∃ (m : ℕ) (eqs : Fin m → List (G → ℝ)) (ineqs : Fin m → List (G → ℝ)),
      (∀ i, ∀ φ ∈ eqs i, AnalyticOnNhd ℝ φ Np) ∧
      (∀ i, ∀ ψ ∈ ineqs i, AnalyticOnNhd ℝ ψ Np) ∧
      W ∩ Np = ⋃ i : Fin m, {q ∈ Np | (∀ φ ∈ eqs i, φ q = 0) ∧ (∀ ψ ∈ ineqs i, 0 < ψ q)}

/-- A map `h : E → F` between open subsets `U ⊆ E` and `V ⊆ F` is semianalytic if its
graph inside `U × V` is a semianalytic subset of `E × F`. -/
def IsSemianalyticMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (U : Set E) (V : Set F) (h : E → F) : Prop :=
  IsSemianalyticSet {p : E × F | p.1 ∈ U ∧ p.2 ∈ V ∧ p.2 = h p.1}

/-- A locally finite partition `U = ⋃ i, S i` of an open subset `U ⊆ ℂ^N` into locally
closed complex-analytic strata satisfying the frontier condition. Each stratum is cut out
on `U` by finitely many complex-analytic equations and non-vanishing conditions. -/
def IsComplexAnalyticStratification {N : ℕ} (U : Set (Fin N → ℂ))
    (ι : Type) (S : ι → Set (Fin N → ℂ)) : Prop :=
  (∀ i, (S i).Nonempty) ∧
  (∀ i, S i ⊆ U) ∧
  Pairwise (fun i j => Disjoint (S i) (S j)) ∧
  (⋃ i, S i = U) ∧
  (∀ x ∈ U, ∃ W : Set (Fin N → ℂ), IsOpen W ∧ x ∈ W ∧ {i | (S i ∩ W).Nonempty}.Finite) ∧
  (∀ i, IsLocallyClosed (S i)) ∧
  (∀ i, ∃ (eqs ineqs : List ((Fin N → ℂ) → ℂ)),
    (∀ φ ∈ eqs, AnalyticOnNhd ℂ φ U) ∧
    (∀ ψ ∈ ineqs, AnalyticOnNhd ℂ ψ U) ∧
    S i = {z ∈ U | (∀ φ ∈ eqs, φ z = 0) ∧ (∀ ψ ∈ ineqs, ψ z ≠ 0)}) ∧
  (∀ i j, (S i ∩ closure (S j)).Nonempty → S i ⊆ closure (S j))

/-- A map `h : (Fin N → ℂ) → (Fin N → ℂ)` is piece-wisely real analytic with respect to
a stratification `S` of `U` if on every stratum `S i`, `h` agrees with a real-analytic map
defined on an open neighborhood of `S i` inside `U`. -/
def IsPiecewiseRealAnalyticOn {N : ℕ} (U : Set (Fin N → ℂ)) (ι : Type)
    (S : ι → Set (Fin N → ℂ)) (h : (Fin N → ℂ) → (Fin N → ℂ)) : Prop :=
  ∀ i, ∃ W : Set (Fin N → ℂ), IsOpen W ∧ S i ⊆ W ∧ W ⊆ U ∧
    ∃ h_ext : (Fin N → ℂ) → (Fin N → ℂ), AnalyticOnNhd ℝ h_ext W ∧ Set.EqOn h h_ext (S i)

/-- A map `h : E → F` is locally Lipschitz at every point of `U`. -/
def IsLocallyLipschitzOn {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (U : Set E) (h : E → F) : Prop :=
  ∀ x ∈ U, ∃ r > (0 : ℝ), ∃ K : NNReal, LipschitzOnWith K h (Metric.ball x r ∩ U)

/-- Disproof of the question in https://mathoverflow.net/questions/374688:
there exists a homeomorphism `f : ℂ² → ℂ²` (`U = V = ℂ²`) such that both `f` and `f⁻¹`
are arc-analytic, semianalytic (indeed semialgebraic), and piece-wisely real analytic with
respect to a complex analytic stratification of `ℂ²`, yet `f` fails to be locally Lipschitz
at the origin. -/
theorem main :
    ¬ (∀ (N : ℕ) (U V : Set (Fin N → ℂ)) (f g : (Fin N → ℂ) → (Fin N → ℂ)),
      IsOpen U →
      IsOpen V →
      Set.BijOn f U V →
      Set.MapsTo g V U →
      Set.LeftInvOn g f U →
      Set.RightInvOn g f V →
      ContinuousOn f U →
      ContinuousOn g V →
      IsArcAnalyticOn U f →
      IsArcAnalyticOn V g →
      IsSemianalyticMap U V f →
      IsSemianalyticMap V U g →
      (∃ (ι : Type) (S : ι → Set (Fin N → ℂ)),
        IsComplexAnalyticStratification U ι S ∧ IsPiecewiseRealAnalyticOn U ι S f) →
      (∃ (ι' : Type) (S' : ι' → Set (Fin N → ℂ)),
        IsComplexAnalyticStratification V ι' S' ∧ IsPiecewiseRealAnalyticOn V ι' S' g) →
      IsLocallyLipschitzOn U f) := by
  sorry

end OMA.S_mo_374688
