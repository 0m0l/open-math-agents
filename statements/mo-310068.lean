import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Even
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-!
# Comparing an orbit framing with the spin framing
Source: https://mathoverflow.net/questions/310068/circle-actions-on-simply-connected-spin-manifolds
Credit: @Cameron-Lyons

Use an invariant metric on the given smooth simply connected spin
manifold of dimension n ≥ 4. The problem about homotopy of oriented
normal framings lives on the following spaces. E is the oriented
orthonormal frame bundle, π : P → E its spin cover, s the deck switch.
R is the derivative action in half-turn units, so time 2 is one circuit.
It transports a frame beginning with the oriented unit tangent.

At the starting point of a principal orbit let H be the adapted frames
(first vector prescribed) and K their spin preimage. H and K are copies
of SO(n-1) and Spin(n-1), so K is simply connected. The maps b and i
include these spaces in E and P. The commuting square below is all the
fiber geometry needed.

Use the action framing F as coordinates along the orbit. Another
framing, normalized to agree at the start, is a loop d in H.
It agrees with F up to homotopy iff d is null. With the positive
tangent trivialization the spin-induced class F' is characterized by
closed spin lift of the full frame. With the bounding convention use
the other class. The theorem treats both, proves existence of both
kinds of loops and gives tests depending only on the half-turn,
including when the half-turn has no fixed points on the manifold.
-/

namespace OMA.S_mo_310068

open Function Set Topology
open scoped Classical unitInterval

noncomputable section

variable {P E K H : Type} [TopologicalSpace P] [TopologicalSpace E]
  [TopologicalSpace K] [TopologicalSpace H]

structure SpinCover (π : P → E) (s : P → P) : Prop where
  cov : IsCoveringMap π
  onto : Surjective π
  cont : Continuous s
  over : ∀ u, π (s u) = π u
  flip : Involutive s
  free : ∀ u, s u ≠ u
  fiber : ∀ u v, π v = π u → v = u ∨ v = s u

structure Adapted (π : P → E) (q : K → H) (i : K → P) (b : H → E) : Prop where
  cov : IsCoveringMap q
  other : ∀ k, ∃ l, q l = q k ∧ l ≠ k
  cont : Continuous i
  incl : Injective i
  frames : Continuous b
  square : ∀ k, π (i k) = b (q k)

structure Motion (R : ℝ → E → E) : Prop where
  cont : Continuous (fun a : ℝ × E => R a.1 a.2)
  start : ∀ x, R 0 x = x
  add : ∀ a b x, R (a+b) x = R a (R b x)
  period : ∀ x, R 2 x = x

/-- The moving adapted frame with twist d, read in the spin cover. -/
def closes (π : P → E) (R : ℝ → E → E) (i : K → P) (b : H → E) (k : K)
    {h : H} (d : Path h h) : Prop :=
  ∃ U : C(I,P), U 0 = i k ∧ U 1 = i k ∧
    ∀ t : I, π (U t) = R (2 * (t : ℝ)) (b (d t))

/-- The half-turn admits a lift of square one. -/
def evenLift (π : P → E) (τ : E → E) : Prop :=
  ∃ L : P → P, Continuous L ∧ (∀ u, π (L u) = τ (π u)) ∧ Involutive L

/-- Take any frame path ending at the half-turn of its initial frame.
A lifts the path, B lifts its half-turned copy starting at the endpoint. -/
def twoArcs (π : P → E) (τ : E → E) (A B : C(I,P)) : Prop :=
  B 0 = A 1 ∧ ∀ t, π (B t) = τ (π (A t))

def compareFramings : Prop :=
  ∀ {P E K H : Type} [TopologicalSpace P] [TopologicalSpace E]
    [TopologicalSpace K] [TopologicalSpace H] [ConnectedSpace P] [SimplyConnectedSpace K]
    (π : P → E) (s : P → P) (q : K → H) (i : K → P) (b : H → E)
    (k : K) (R : ℝ → E → E),
    SpinCover π s → Adapted π q i b → Motion R →
      (∃ d : Path (q k) (q k), closes π R i b k d) ∧
      (∃ d : Path (q k) (q k), ¬ closes π R i b k d) ∧
      (∀ d : Path (q k) (q k), closes π R i b k d ↔
        (d.Homotopic (Path.refl (q k)) ↔ evenLift π (R 1))) ∧
      (∀ A : C(I,P), π (A 1) = R 1 (π (A 0)) → ∃ B, twoArcs π (R 1) A B) ∧
      ∀ A B, twoArcs π (R 1) A B → (B 1 = A 0 ↔ evenLift π (R 1))

/-- At a fixed point of the half-turn on the manifold, write its derivative
as a product of half-turns in mutually orthogonal two-planes. In the spin
fiber J each lifted factor squares to the central sign z. -/
def fixedPointTest : Prop :=
  ∀ {P E J : Type} [TopologicalSpace P] [TopologicalSpace E] [ConnectedSpace P]
    [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [ConnectedSpace J]
    (π : P → E) (s : P → P) (R : ℝ → E → E), SpinCover π s → Motion R →
    ∀ (j : J → P) (z : J) (l : List J),
      Continuous j → Injective j → (∀ x, j (z*x) = s (j x)) →
      l.Pairwise Commute → (∀ u ∈ l, u^2 = z) →
      (∀ x, π (j (l.prod*x)) = R 1 (π (j x))) →
      (evenLift π (R 1) ↔ Even l.length)

theorem main : compareFramings ∧ fixedPointTest := by
  sorry

end

end OMA.S_mo_310068
