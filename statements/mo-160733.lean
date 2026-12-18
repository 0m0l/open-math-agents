import Mathlib

/-!
# Changing the test function space in a weak formulation of parabolic PDE

Source: https://mathoverflow.net/questions/160733
Credit: @bufoproover

Let T > 0, let V ↪ H ↪ V* be a real Gelfand triple, let a be a bounded
bilinear form on V × V, and let u₀ ∈ H. Here V is a reflexive Banach space,
H is a Hilbert space, and the continuous injection i : V → H has dense
range. The pivot inclusion sends h ∈ H to the functional
v ↦ (h, i(v))_H in the continuous dual V*.

A candidate solution u belongs to Bochner L²(0,T;V) and has distributional
time derivative u′ in Bochner L²(0,T;V*). In the original formulation it must
satisfy

  (u(T), φ(T))_H − ∫₀ᵀ ⟨φ′(t), u(t)⟩_{V*,V} dt
    + ∫₀ᵀ a(u(t), φ(t)) dt = (u₀, φ(0))_H

for every φ ∈ L²(0,T;V) with φ′ ∈ L²(0,T;V*). In the proposed formulation
the condition on the tests is instead φ′ ∈ L²(0,T;H), and the derivative
term uses (φ′(t), i(u(t)))_H in place of the duality pairing. Are the
solutions unchanged?

The motivation is an approximate equation, indexed by n, in which the
derivative term pairs φ′ with Aₙuₙ rather than uₙ. The other terms can be
passed to the limit, but the available convergence for the factor paired
with φ′ is only weak convergence to u in L²(0,T;H).

The source writes φ(t) in the terminal term and omits the prime in the
original test derivative requirement; these are read as φ(T) and
φ′ ∈ L²(0,T;V*), respectively. Integrals and L² conditions use Lebesgue
measure on (0,T). Endpoint values are taken from the continuous
H-valued representatives on [0,T], not from the L² representatives.
No endpoint vanishing condition is imposed on the tests in either
formulation. Distributional derivatives are defined using smooth
scalar tests compactly supported in (0,T).
-/

namespace OMA.S_mo_160733

open MeasureTheory

variable {V H : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

noncomputable def timeMeasure (T : ℝ) : Measure ℝ :=
  volume.restrict (Set.Ioo 0 T)

noncomputable def pivotDual (i : V →L[ℝ] H) (h : H) : StrongDual ℝ V :=
  (innerSL ℝ h).comp i

def HasWeakTimeDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : ℝ) (f g : ℝ → E) : Prop :=
  ∀ η : TestFunction (⟨Set.Ioo 0 T, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) ℝ ⊤,
    (∫ t, (η t) • g t ∂(timeMeasure T)) =
      -(∫ t, deriv (η : ℝ → ℝ) t • f t ∂(timeMeasure T))

def IsPivotRepresentative (T : ℝ) (i : V →L[ℝ] H)
    (f : ℝ → V) (fH : ℝ → H) : Prop :=
  ContinuousOn fH (Set.Icc 0 T) ∧
    (fun t => i (f t)) =ᵐ[timeMeasure T] fH

theorem main :
    ∀ (T : ℝ), 0 < T →
    ∀ (i : V →L[ℝ] H), Function.Injective i → DenseRange i →
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V) →
    ∀ (a : V →L[ℝ] StrongDual ℝ V) (u₀ : H)
      (u : ℝ → V) (du : ℝ → StrongDual ℝ V) (uH : ℝ → H),
      MemLp u 2 (timeMeasure T) →
      MemLp du 2 (timeMeasure T) →
      HasWeakTimeDerivative T (fun t => pivotDual i (i (u t))) du →
      IsPivotRepresentative T i u uH →
      ((∀ (φ : ℝ → V) (dφ : ℝ → StrongDual ℝ V) (φH : ℝ → H),
        MemLp φ 2 (timeMeasure T) →
        MemLp dφ 2 (timeMeasure T) →
        HasWeakTimeDerivative T (fun t => pivotDual i (i (φ t))) dφ →
        IsPivotRepresentative T i φ φH →
        inner ℝ (uH T) (φH T)
          - (∫ t, dφ t (u t) ∂(timeMeasure T))
          + (∫ t, a (u t) (φ t) ∂(timeMeasure T)) =
            inner ℝ u₀ (φH 0)) ↔
       (∀ (φ : ℝ → V) (dφ : ℝ → H) (φH : ℝ → H),
        MemLp φ 2 (timeMeasure T) →
        MemLp dφ 2 (timeMeasure T) →
        HasWeakTimeDerivative T (fun t => i (φ t)) dφ →
        IsPivotRepresentative T i φ φH →
        inner ℝ (uH T) (φH T)
          - (∫ t, inner ℝ (dφ t) (i (u t)) ∂(timeMeasure T))
          + (∫ t, a (u t) (φ t) ∂(timeMeasure T)) =
            inner ℝ u₀ (φH 0))) := by
  sorry

end OMA.S_mo_160733
