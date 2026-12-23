import Mathlib

/-!
# A holomorphic bundle with a holomorphic section and a continuous section not homotopic to one
Source: https://mathoverflow.net/questions/503256

The asker looks for a holomorphic fibre bundle π : E → B, with E and B connected complex
manifolds, that has a holomorphic section and also a continuous section which is not homotopic
(through continuous maps B → E, not necessarily through sections) to any holomorphic section.

Example proved here. B = ℂ ∖ {0}, fibre the punctured unit disc D* = {w : 0 < |w| < 1}, and
E = B × D*, an open subset of ℂ², with π the first projection: a (trivial) holomorphic fibre bundle.
A holomorphic section is a map b ↦ (b, s(b)) with s holomorphic on ℂ ∖ {0}. We prove:
* B and E are connected;
* B → E, b ↦ (b, 1/2) is a holomorphic section;
* there is a continuous section σ' (namely σ'(b) = (b, b / (2|b|))) that is not homotopic, as a
  continuous map B → E, to any holomorphic section.
Reason: a holomorphic map ℂ ∖ {0} → D* is bounded, so it extends across 0 (Riemann's removable
singularity theorem) to a bounded entire function, which is constant (Liouville); while σ' winds
once around the puncture of D*, and a homotopy cannot change that winding (homotopy lifting
through the covering exp : ℂ → ℂ ∖ {0}).
-/

namespace OMA.S_mo_503256

/-- The base `B = ℂ ∖ {0}`. -/
abbrev Base : Type := {z : ℂ // z ≠ 0}

/-- The fibre: the punctured unit disc. -/
abbrev Fib : Type := {w : ℂ // w ≠ 0 ∧ ‖w‖ < 1}

/-- The total space `E = B × D*` of the trivial bundle. -/
abbrev Tot : Type := Base × Fib

/-- A continuous section of the projection `E → B`. -/
def IsSection (σ : C(Base, Tot)) : Prop := ∀ b, (σ b).1 = b

/-- A holomorphic section: a section whose fibre coordinate is holomorphic on `ℂ ∖ {0}`. -/
def IsHolomorphicSection (σ : C(Base, Tot)) : Prop :=
  IsSection σ ∧ ∃ s : ℂ → ℂ, DifferentiableOn ℂ s {0}ᶜ ∧ ∀ b : Base, ((σ b).2 : ℂ) = s b

theorem main :
    ConnectedSpace Base ∧ ConnectedSpace Tot ∧
    (∃ σ : C(Base, Tot), IsHolomorphicSection σ) ∧
    ∃ σ' : C(Base, Tot), IsSection σ' ∧
      ∀ σ : C(Base, Tot), IsHolomorphicSection σ → ¬ σ'.Homotopic σ := by
  sorry

end OMA.S_mo_503256
