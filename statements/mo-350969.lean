import Mathlib

/-!
# Moore composition of reparametrization-invariant path spaces

Source: https://mathoverflow.net/questions/350969
Credit: @Cameron-Lyons

Philippe Gaucher asks whether pairwise weak homotopy equivalences remain weak
equivalences on the spaces of composites. We give a counterexample in the real
line with three distinct marked points `−1, 0, 1`. These mapping spaces and
their subspaces are metrizable, so their usual compact-open topologies already
have the compactly generated weak Hausdorff convention in the question.

The first inclusion is a strong deformation retract, and the second inclusion
is the identity. Two paths in different path components of the source are in
the same path component of the target. Thus the induced map fails on π₀.
Gaucher's related arXiv:2608.13151 treats a globular pushout at a single state.
-/

namespace OMA.S_mo_350969

open Set
abbrev I := unitInterval
abbrev Curve := C(I, ℝ)

def Admissible (a b : ℝ) (S : Set Curve) : Prop :=
  (∀ f ∈ S, f 0 = a ∧ f 1 = b) ∧
  ∀ f ∈ S, ∀ e : I ≃ₜ I, Monotone e → e 0 = 0 → e 1 = 1 → f.comp ⟨e, e.continuous⟩ ∈ S

def leftTime (l : I) : C(I, I) := ⟨fun t => l * t, by fun_prop⟩

def rightTime (l : I) : C(I, I) :=
  ⟨fun t => unitInterval.symm (unitInterval.symm l * unitInterval.symm t), by fun_prop⟩

/-- Cut at any strictly interior time, with the two restrictions parametrized
linearly on the whole unit interval. -/
def compose (P R : Set Curve) : Set Curve :=
  {f | ∃ l : I, 0 < l ∧ l < 1 ∧ f.comp (leftTime l) ∈ P ∧ f.comp (rightTime l) ∈ R}

theorem main : ∃ P Q R : Set Curve,
    Admissible (-1) 0 P ∧ Admissible (-1) 0 Q ∧ Admissible 0 1 R ∧ P ⊆ Q ∧
    (∃ H : C(I × Q, Curve), (∀ q, H (0, q) = q.1) ∧
      (∀ q, H (1, q) ∈ P) ∧ (∀ t q, H (t, q) ∈ Q) ∧
      (∀ t q, q.1 ∈ P → H (t, q) = q.1)) ∧
    ∃ f g : Curve, f ∈ compose P R ∧ g ∈ compose P R ∧
      ¬ JoinedIn (compose P R) f g ∧ JoinedIn (compose Q R) f g := by
  sorry

end OMA.S_mo_350969
