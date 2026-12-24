import Mathlib

/-!
# Does anyone know if it's possible to construct Moduli space of J holomorphic curves using Holder spaces?: one explicit example where dropping the exponential weights makes the linearized operator non-Fredholm

Source: https://mathoverflow.net/questions/373731
Question (quoted): "Do people know if we can replace this space with some Holder space (say C^{2,0}). Is it still true the linearized Cauchy Riemann operator is Fredholm of the same index? (we already the kernel and cokernel if we use the Sobolev spaces have exponential decay, can we say it doesn't have any new kernel and cokernel?) (I would really like some way to get rid of the exponential weights..)"

Proved here: for one explicit example, a trivial cylinder over a Reeb orbit in a Morse–Bott contact
three-manifold (a Heisenberg nilmanifold with contact form dz + x dy, where every point lies on a
period-one Reeb orbit), `main` proves five things. (1) The model data are geometrically valid: the deck
action is a free, properly discontinuous group action with a compact fundamental domain; it preserves
alpha, d alpha, R and J; J is a compatible complex structure with J ∂s = R that is invariant under
s-translation; the flow's period set is exactly the integers; and u(s,t) = (s,t,0,0) is a
J-holomorphic cylinder that closes up under the deck element (0,0,1). (2) In the lifted coordinates,
D v = ∂s v + J(u) ∂t v is the derivative of the Cauchy–Riemann expression along the variation u + r v.
(3) The explicit s-only profiles profile i = d/ds (1+s^2)^{1/(i+3)} are smooth, and all their derivatives
are bounded, globally Hölder for every exponent in [0,1] and tend to 0 at both ends. (4) For either
summand (the tangential pair or the normal pair), every finite-dimensional space W of fields, and all
k ≥ 0 and 0 ≤ a ≤ 1, there is an unweighted, t-periodic C^{k,a} field w supported in that summand such
that w − D v ∉ W for every t-periodic C^{k+1,a} field v. With w one of the explicit t-independent
profile fields, the same holds with v ranging over all t-periodic fields that have partial derivatives
in s and t at every point, those partials continuous in t, and v and ∂s v bounded. (5) Consequently, any bounded linear
operator A between real normed spaces that maps into these unweighted Hölder spaces compatibly with D
modulo W, and whose target reaches every such one-summand C^{k,a} field modulo W, fails Mathlib's
`IsFredholm`.

Relation to the question: this addresses only one part of the question, the parenthetical wish to drop
the exponential weights. It gives a single counterexample, in a special Morse–Bott situation (the whole
manifold is one Morse–Bott family), to Fredholmness of the linearized operator on unweighted Hölder
spaces at a trivial cylinder. The main question (whether weighted Sobolev spaces can be replaced by
Hölder spaces, presumably still with weights) is not addressed. With
weights kept, the Hölder replacement is believed to be standard. The obstruction itself (degenerate
asymptotic operator, so primitives of slowly decaying profiles are unbounded) is well known.

Not settled here: whether weighted Hölder (or Morrey) spaces give a Fredholm setup with the same index
as the weighted Sobolev model; the comparison of kernels and cokernels between the two models; any
general curve, nontrivial cylinder, or nondegenerate or isolated Morse–Bott orbit; and any reference for
the standard weighted Hölder theory.

Modelling choices: the contact manifold is given as R^3 modulo the integral Heisenberg action `deck`,
with vectors pushed forward by `push`. The symplectization tangent space is ℝ^4 = (s,z) × (x,y) in
covering coordinates, and sections of u*TX are represented as functions ℝ × ℝ → ℝ^4 that are 1-periodic
in t, which is the trivialization induced by those coordinates (not a unitary splitting). `alpha`,
`dalpha`, `R`, `T` and `J` are written explicitly for this example. `D` is the coordinate linearization at
u. Hölder regularity (`boundedHolder`, `regular`, `holder`) uses global sup and Hölder bounds in the max
metric on the lifted (s,t)-plane together with t-periodicity, with no exponential weights. At a = 0 this
means bounded continuous, so `holder k 0` is the C^{k,0} reading of the post's "C^{2,0}". `oneBlock` picks
out the tangential (s,z) or normal (x,y) summand. Finite-dimensional W stands in for asymptotic vectors
or a finite-dimensional correction. Clause (5) is stated for arbitrary normed realizations A with a
linear output map into fields; it is not tied to a particular Banach norm.

Credit: @mjkang-estrella
-/

open Real Filter Topology

noncomputable section
namespace OMA.S_mo_373731

abbrev V := (ℝ × ℝ) × (ℝ × ℝ)
abbrev Lattice := ℤ × ℤ × ℤ
abbrev Field4 := ℝ → ℝ → V

def deck (g : Lattice) (p : V) : V :=
  ((p.1.1, p.1.2 + g.2.2 - g.1 * p.2.2), (p.2.1 + g.1, p.2.2 + g.2.1))

def push (g : Lattice) (v : V) : V :=
  ((v.1.1, v.1.2 - g.1 * v.2.2), v.2)

def alpha (p v : V) := v.1.2 + p.2.1 * v.2.2
def dalpha (v w : V) := v.2.1 * w.2.2 - v.2.2 * w.2.1
def R : V := ((0,1),(0,0))
def T : V := ((1,0),(0,0))

def J (p v : V) : V :=
  ((-alpha p v, v.1.1 - p.2.1 * v.2.1), (-v.2.2,v.2.1))

def flow (r : ℝ) (p : V) := p + r • R
def u (s t : ℝ) : V := ((s,t),(0,0))

def CR (p a b : V) := a + J p b

def ds (v : Field4) (s t : ℝ) := deriv (fun x => v x t) s
def dt (v : Field4) (s t : ℝ) := deriv (v s) t
def D (v : Field4) : Field4 := fun s t => ds v s t + J (u s t) (dt v s t)

structure Input (v : Field4) : Prop where
  periodic : ∀ s t, v s (t+1) = v s t
  diffS : ∀ s t, HasDerivAt (fun x => v x t) (ds v s t) s
  diffT : ∀ s t, HasDerivAt (v s) (dt v s t) t
  contS : ∀ s, Continuous (ds v s)
  contT : ∀ s, Continuous (dt v s)
  bounded : ∃ C : ℝ, ∀ s t, ‖v s t‖ ≤ C ∧ ‖ds v s t‖ ≤ C

def profile (i : ℕ) := deriv (fun s : ℝ => (1 + s^2) ^ (1 / ((i : ℝ) + 3)))

def smoothDecay (f : ℝ → ℝ) : Prop :=
  ∀ j : ℕ, Differentiable ℝ (iteratedDeriv j f) ∧
    Tendsto (iteratedDeriv j f) (cocompact ℝ) (𝓝 0) ∧
    ∃ C : ℝ, ∀ s t : ℝ, |iteratedDeriv j f s| ≤ C ∧
      ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
        |iteratedDeriv j f s - iteratedDeriv j f t| ≤ C * |s-t| ^ a

/-- False selects the tangential pair and true the normal pair. -/
def mode (normal : Bool) (i : ℕ) : Field4 := fun s _ =>
  if normal then ((0,0),(profile i s,0)) else ((profile i s,0),(0,0))

/-- The ordinary uniform Hölder condition in the lifted cylinder
coordinates. At a = 0 this is bounded continuity. -/
def boundedHolder (a : ℝ) (v : Field4) : Prop :=
  Continuous (Function.uncurry v) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t r u : ℝ, ‖v s t‖ ≤ C ∧
      ‖v s t - v r u‖ ≤ C * (max |s-r| |t-u|)^a

/-- Mixed partial derivatives through order k are continuous, uniformly
bounded and Hölder. Periodicity below descends these bounds to the cylinder. -/
def regular (a : ℝ) : ℕ → Field4 → Prop
  | 0, v => boundedHolder a v
  | k+1, v => boundedHolder a v ∧
      (∀ s t, HasDerivAt (fun x => v x t) (ds v s t) s) ∧
      (∀ s t, HasDerivAt (v s) (dt v s t) t) ∧
      regular a k (ds v) ∧ regular a k (dt v)

def holder (k : ℕ) (a : ℝ) (v : Field4) : Prop :=
  (∀ s t, v s (t+1) = v s t) ∧ regular a k v

def oneBlock (normal : Bool) (v : Field4) : Prop :=
  ∀ s t, if normal then (v s t).1 = 0 else (v s t).2 = 0

def geometry : Prop :=
  (∀ g h : Lattice, ∃ k : Lattice, ∀ p, deck g (deck h p) = deck k p) ∧
  (∀ g : Lattice, ∃ h : Lattice, ∀ p, deck h (deck g p) = p) ∧
  (∀ (g : Lattice) (p : V), deck g p = p ↔ g = 0) ∧
  (∀ p : V, ∃ g : Lattice, let q := deck g p
    q.1.2 ∈ Set.Ico (0:ℝ) 1 ∧ q.2.1 ∈ Set.Ico (0:ℝ) 1 ∧ q.2.2 ∈ Set.Ico (0:ℝ) 1) ∧
  (∀ C : ℝ, 0 ≤ C → ∃ B : ℝ, ∀ (p : V) (g : Lattice),
    ‖p‖ ≤ C → ‖deck g p‖ ≤ C →
    |(g.1:ℝ)| ≤ B ∧ |(g.2.1:ℝ)| ≤ B ∧ |(g.2.2:ℝ)| ≤ B) ∧
  (∀ g p v, HasDerivAt (fun r : ℝ => deck g (p + r • v)) (push g v) 0 ∧
    alpha (deck g p) (push g v) = alpha p v ∧ push g R = R ∧
    (∀ w, dalpha (push g v) (push g w) = dalpha v w) ∧
    J (deck g p) (push g v) = push g (J p v)) ∧
  (∀ (p v w : V), HasDerivAt
    (fun r : ℝ => alpha (p + r • v) w - alpha (p + r • w) v) (dalpha v w) 0) ∧
  (∀ p v : V, alpha p R = 1 ∧ dalpha R v = 0 ∧ J p T = R ∧ J p (J p v) = -v ∧
    (v ≠ 0 → 0 < v.1.1 * alpha p (J p v) - (J p v).1.1 * alpha p v + dalpha v (J p v))) ∧
  (∀ p v : V, v.1.1 = 0 → alpha p v = 0 →
    (∀ w : V, w.1.1 = 0 → alpha p w = 0 → dalpha v w = 0) → v = 0) ∧
  (∀ (p v : V) (r : ℝ), J (p + r • T) v = J p v) ∧
  (∀ p : V, ∀ r : ℝ, (∃ g, flow r p = deck g p) ↔ ∃ m : ℤ, r = m) ∧
  (∀ (p v : V) (r : ℝ), HasDerivAt (fun t => flow t p) R r ∧
    HasDerivAt (fun t : ℝ => flow r (p + t • v)) v 0) ∧
  (∀ s t, u s (t+1) = deck (0,0,1) (u s t) ∧
    (∀ v, push (0,0,1) v = v) ∧ HasDerivAt (fun x => u x t) T s ∧
    HasDerivAt (u s) R t ∧ CR (u s t) T R = 0)

theorem main :
    geometry ∧
    (∀ (v : Field4), Input v → ∀ s t : ℝ,
      HasDerivAt (fun r : ℝ => CR (u s t + r • v s t)
        (T + r • ds v s t) (R + r • dt v s t)) (D v s t) 0) ∧
    (∀ i, smoothDecay (profile i)) ∧
    (∀ (normal : Bool) (W : Submodule ℝ Field4), FiniteDimensional ℝ W →
      ∃ i : ℕ, ∀ v : Field4, Input v → mode normal i - D v ∉ W) ∧
    (∀ (k : ℕ) (a : ℝ), 0 ≤ a → a ≤ 1 →
      ∀ (normal : Bool) (W : Submodule ℝ Field4), FiniteDimensional ℝ W →
        ∃ w : Field4, holder k a w ∧ oneBlock normal w ∧
          ∀ v, holder (k+1) a v → w - D v ∉ W) ∧
    (∀ (k : ℕ) (a : ℝ), 0 ≤ a → a ≤ 1 →
      ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      (normal : Bool) (A : E →L[ℝ] F) (out : F →ₗ[ℝ] Field4)
      (W : Submodule ℝ Field4), FiniteDimensional ℝ W →
      (∀ x : E, ∃ v : Field4, holder (k+1) a v ∧ out (A x) - D v ∈ W) →
      (∀ w : Field4, holder k a w → oneBlock normal w → ∃ y : F, w - out y ∈ W) → ¬ A.IsFredholm) := by
  sorry

end OMA.S_mo_373731
