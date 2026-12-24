import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
Two precise statements for the usual fixed-colour-metric, free
(linearized around the zero connection) Yang-Mills quantization in
four-dimensional Minkowski space.

For null momentum (1,0,0,1), the linearized field equation k·a = 0
is a₀ = a₃. Gauge shifts add k times a colour. We identify the physical
polarizations, and show exactly when their squared form is nonnegative.
For a real split root, any nondegenerate symmetric invariant colour form
gives a physical mode with no positive-inner-product, normalized vacuum
realizing its CCR with the usual frequency splitting. This is tested on
a common invariant pre-Hilbert domain, so bounded operators are not
assumed. It applies to GL₂(ℝ) and the statement checks that example,
including existence of the trace metric. It also applies to the
nonsemisimple affine algebra [H,E] = E.

Independently of positivity, the standard massless causal commutator
pairing (up to overall normalization) vanishes for spacelike-separated
test functions. We use its explicit 3+1 dimensional light-cone formula
componentwise. This is a locality statement for the free field. No claim
about all interacting quantizations, changes of metric, or truncations.
-/

namespace OMA.S_mo_315993
open MeasureTheory
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℝ V]
abbrev Form (W : Type) [AddCommGroup W] [Module ℝ W] := W →ₗ[ℝ] W →ₗ[ℝ] ℝ
abbrev Amp (W : Type) := W × W × W × W

def physical (a : Amp V) := a.1 = a.2.2.2
def transv (a : Amp V) := (a.2.1, a.2.2.1)
def shift (a : Amp V) (s : V) : Amp V := (a.1+s, a.2.1, a.2.2.1, a.2.2.2+s)
def square (B : Form V) (a : Amp V) :=
  B a.2.1 a.2.1 + B a.2.2.1 a.2.2.1 + B a.2.2.2 a.2.2.2 - B a.1 a.1

def metric (br : V → V → V) (B : Form V) : Prop :=
  (∀ x y, B x y = B y x) ∧ (∀ x, (∀ y, B x y = 0) → x = 0) ∧
  (∀ h x y, B (br h x) y + B x (br h y) = 0)

def obstructed (B : Form V) : Prop :=
  ∃ a : Amp V, physical a ∧ transv a ≠ (0,0) ∧ square B a = -1 ∧
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (vac : H) (ann cre : H →ₗ[ℂ] H), ‖vac‖ = 1 → ann vac = 0 →
      (∀ u v, inner ℂ u (ann v) = inner ℂ (cre u) v) →
      ann (cre vac) - cre (ann vac) ≠ (square B a : ℂ) • vac

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
def comm (x y : Mat) : Mat := x * y - y * x
abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Event := ℝ × Space

def separated (f g : Event → V) := ∀ p q, f p ≠ 0 → g q ≠ 0 → |q.1-p.1| < ‖q.2-p.2‖

def causal (B : Form V) (f g : Event → V) :=
  ∫ p : Event, ∫ z : Space,
    (B (f p) (g (p.1 + ‖z‖,p.2 + z)) - B (f p) (g (p.1 - ‖z‖,p.2 + z))) / ‖z‖

theorem main :
    (∀ (W : Type) [AddCommGroup W] [Module ℝ W] (B : Form W),
      (∀ a b : Amp W, physical a → physical b →
        (transv a = transv b ↔ ∃ s, shift a s = b)) ∧
      (∀ p : W × W, ∃ a : Amp W, physical a ∧ transv a = p) ∧
      (∀ a : Amp W, physical a → ∀ s, physical (shift a s) ∧
        square B (shift a s) = square B a) ∧
      ((∀ a, physical a → 0 ≤ square B a) ↔ ∀ x, 0 ≤ B x x) ∧
      (∀ br : W → W → W, metric br B →
        (∃ h e, e ≠ 0 ∧ br h e = e) → obstructed B) ∧
      (∀ f g, separated f g → causal B f g = 0)) ∧
    (∃ B : Form Mat, metric comm B ∧ ∀ x y, B x y = (x*y).trace) ∧
    (∀ B : Form Mat, metric comm B → obstructed B) := by
  sorry
end
end OMA.S_mo_315993
