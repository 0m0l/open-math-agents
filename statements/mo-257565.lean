import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Universal cover of a Kodaira surface
Source: https://mathoverflow.net/questions/257565/universal-cover-of-kodaira-surface
Credit: @Cameron-Lyons

The proposed alternatives miss a third case. We use the Bers-Griffiths
model of the universal cover of a non-isotrivial Kodaira fibration.
It is the open bounded graph of a holomorphic motion of the disk.
The λ-lemma gives the motion on the closed disk, jointly continuous
over the open base. Shabat's proper discontinuity gives finite point
stabilizers, used only in the product assertion. See G. González-Diez
and S. Reyes-Carocca, arXiv:1510.03738, §§1 and 3.

The product assertion is in conformal coordinates on one factor.
Any product of two plane domains biholomorphic to a bounded simply
connected domain has such coordinates by the Riemann mapping theorem.
The boundary assertion is in the specified bounded model. In addition
we test changes of realization with a continuous first derivative up
to the side. No injectivity on the boundary is required.
-/

namespace OMA.S_mo_257565

open Function Filter Set Metric
open scoped Classical Topology

noncomputable section

abbrev Plane := ℂ × ℂ
abbrev disk := ball (0 : ℂ) 1
abbrev cap := closedBall (0 : ℂ) 1
abbrev rim := sphere (0 : ℂ) 1

def motion (h : ℂ → ℂ → ℂ) : Prop :=
  (∀ w ∈ cap, h 0 w = w) ∧
  (∀ w ∈ cap, DifferentiableOn ℂ (fun t => h t w) disk) ∧
  (∀ t ∈ disk, InjOn (h t) cap) ∧ ContinuousOn (uncurry h) (disk ×ˢ cap)

def graph (h : ℂ → ℂ → ℂ) : Set Plane :=
  {p | p.1 ∈ disk ∧ ∃ w ∈ disk, h p.1 w = p.2}

def leaf (h : ℂ → ℂ → ℂ) (w t : ℂ) : Plane := (t, h t w)

def simpleBoundary (U : Set Plane) : Prop :=
  ∀ φ : ℂ → Plane, DifferentiableOn ℂ φ disk → MapsTo φ disk (closure U) →
    MapsTo φ disk U ∨ ∀ s ∈ disk, ∀ t ∈ disk, φ s = φ t

def biholo (U V : Set Plane) (F G : Plane → Plane) : Prop :=
  MapsTo F U V ∧ MapsTo G V U ∧ LeftInvOn G F U ∧ LeftInvOn F G V ∧
    DifferentiableOn ℂ F U ∧ DifferentiableOn ℂ G V

def finiteStabilizers (U : Set Plane) : Prop :=
  ∀ p ∈ U, ∀ q ∈ U,
    {z | ∃ F G : Plane → Plane, biholo U U F G ∧ F p = p ∧ F q = z}.Finite

def side (h : ℂ → ℂ → ℂ) : Set Plane :=
  {p | p.1 ∈ disk ∧ p ∈ closure (graph h)}

def regularUpToSide (h : ℂ → ℂ → ℂ) (F : Plane → Plane) : Prop :=
  AnalyticOnNhd ℂ F (graph h) ∧
  ∃ L : Plane → Plane →L[ℂ] Plane, ContinuousOn L (side h) ∧
    ∀ p ∈ side h, HasFDerivWithinAt F (L p) (side h) p

theorem main :
    (∀ h, motion h → IsOpen (graph h) →
      (∀ p : Plane, p.1 ∈ disk →
        (p ∈ frontier (graph h) ↔ ∃! w, w ∈ rim ∧ leaf h w p.1 = p)) ∧
      (∀ w ∈ rim, DifferentiableOn ℂ (leaf h w) disk ∧
        InjOn (leaf h w) disk ∧ MapsTo (leaf h w) disk (frontier (graph h))) ∧
      ¬ simpleBoundary (graph h) ∧
      ∀ V : Set Plane, IsOpen V → ∀ F G, biholo (graph h) V F G →
        regularUpToSide h F → ¬ simpleBoundary V) ∧
    ∀ U : Set Plane, finiteStabilizers U → ∀ V : Set ℂ, V.Nonempty →
      ¬ ∃ F G, biholo U (disk ×ˢ V) F G := by
  sorry

end

end OMA.S_mo_257565
