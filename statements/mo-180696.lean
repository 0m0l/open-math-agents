import Mathlib

/-!
# The second derivative with two initial conditions as a Hilbert-space operator

Source: https://mathoverflow.net/questions/180696
Credit: @dzako

On the real Hilbert space of square-integrable functions on the unit
interval, the domain consists of the one-dimensional Sobolev functions
of order two with both initial traces zero. We use the absolutely
continuous representative characterization: the representative and its
first derivative have absolutely continuous representatives, and the
second derivative is the specified square-integrable function almost
everywhere. The graph records the input first and its derivative of
order two second. Values of representatives outside the unit interval
have no effect on the graph.

The theorem identifies the inverse integral kernel and proves that
the operator is single-valued, unbounded, densely defined and closed,
with compact bounded inverse. It gives a witness to the failure of
symmetry and shows directly that the endpoint value at one is free.
-/

noncomputable section
namespace OMA.S_mo_180696
open Set MeasureTheory Filter
open scoped Topology

def μ : Measure ℝ := volume.restrict (Icc 0 1)

abbrev H := Lp ℝ 2 μ

def AC (u : ℝ → ℝ) := AbsolutelyContinuousOnInterval u 0 1

def graph (u f : H) : Prop :=
  ∃ U V : ℝ → ℝ, U =ᵐ[μ] u ∧ AC U ∧ AC V ∧ U 0=0 ∧ V 0=0 ∧
    (∀ᵐ x ∂μ, HasDerivAt U (V x) x) ∧ (∀ᵐ x ∂μ, HasDerivAt V (f x) x)
end OMA.S_mo_180696
end

noncomputable section
namespace OMA.S_mo_180696
open Set MeasureTheory Filter
theorem main :
    (∃ B : H →L[ℝ] H, IsCompactOperator B ∧ ‖B‖≤1 ∧ Function.Injective B ∧
      (∀ f : H, ⇑(B f) =ᵐ[μ] fun x => ∫ t in 0..x, (x-t)*f t) ∧
      (∀ u f : H, graph u f ↔ u=B f)) ∧
    (∀ f : H, ∃! u : H, graph u f) ∧
    (∀ u f g : H, graph u f → graph u g → f=g) ∧
    IsClosed {z : H×H | graph z.1 z.2} ∧
    Dense {u : H | ∃ f : H, graph u f} ∧
    (∀ C : ℝ, ∃ u f : H, graph u f ∧ C*‖u‖<‖f‖) ∧
    (∃ u v f g : H, graph u f ∧ graph v g ∧ inner ℝ f v ≠ inner ℝ u g) ∧
    (∃ u f : H, graph u f ∧ (f =ᵐ[μ] fun _ => (2:ℝ)) ∧
      ∀ U : ℝ → ℝ, AC U → U =ᵐ[μ] u → U 1=1) := by
  sorry
end OMA.S_mo_180696
end
