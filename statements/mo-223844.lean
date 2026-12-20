import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Thom–Gysin for plane curves admitting an inseparable projection
Source: https://mathoverflow.net/questions/223844

This answers the first question by giving a sufficient condition in positive
characteristic. In the affine plane over an algebraically closed field k of
characteristic p, take the closed curve y^p = x^n. This includes the singular
integral cusps n = p+1. In fact the exponent can be any natural number.
We seek the existence of the isomorphism, not a comparison with a particular
cycle-class morphism for general complete intersections.

Here are the precise standard cohomological inputs. For fixed m and ℓ ≠ p
use twice the contravariant pullback on pairs (plane, closed locus):
A = H^{m−2}(closed locus, ℚℓ(−1)), B = H^m(plane, complement; ℚℓ).
Maps are polynomial and must pull back one locus to exactly the other
set-theoretically. Identities of these maps can be checked on k-points since
k is algebraically closed and the plane is reduced. Both theories invert the
coordinate p-power map by topological invariance of étale cohomology
(Stacks, tag 04DY, also applied to the open complements). This map is a
universal homeomorphism and the loci are defined over the prime field.
The only input of Thom–Gysin type is smooth purity for the horizontal axis.

The proof constructs polynomial maps in BOTH directions, checks the loci and
both compositions and transfers smooth purity. It works for any pair of
linear theories with just these properties. Neither pullback along the
singular projection nor purity on the curve is assumed.
-/

namespace OMA.S_mo_223844

variable {k : Type} [Field k]

inductive Poly : (k × k → k) → Prop
  | fst : Poly Prod.fst
  | snd : Poly Prod.snd
  | add {a b} : Poly a → Poly b → Poly (fun z => a z + b z)
  | sub {a b} : Poly a → Poly b → Poly (fun z => a z - b z)
  | pow {a} : Poly a → ∀ n : ℕ, Poly (fun z => a z ^ n)

def locus (p n : ℕ) (curve : Bool) (z : k × k) : Prop :=
  if curve then z.2 ^ p = z.1 ^ n else z.2 = 0

def admissible (p n : ℕ) (i j : Bool) (f : k × k → k × k) : Prop :=
  Poly (fun z => (f z).1) ∧ Poly (fun z => (f z).2) ∧
  ∀ z, locus p n j (f z) ↔ locus p n i z

def fr (p : ℕ) (z : k × k) : k × k := (z.1 ^ p, z.2 ^ p)

structure Theory (k K : Type) [Field k] [Field K] (p n : ℕ)
    (V : Bool → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] where
  pull : ∀ {i j : Bool} {f : k × k → k × k}, admissible p n i j f → V j →ₗ[K] V i
  comp : ∀ {i j l : Bool} {f g : k × k → k × k} (a : admissible p n i j f)
    (b : admissible p n j l g) (c : admissible p n i l (g ∘ f)) (v : V l),
    pull a (pull b v) = pull c v
  frobenius : ∀ {i : Bool} (h : admissible p n i i (fr p : k × k → k × k)),
    Function.Bijective (pull h)

theorem main : ∀ (k K : Type) [Field k] [Field K] (p n : ℕ) [Fact p.Prime] [CharP k p]
    (A B : Bool → Type) [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Module K (B i)],
    Theory k K p n A → Theory k K p n B →
    Nonempty (A false ≃ₗ[K] B false) → Nonempty (A true ≃ₗ[K] B true) := by
  sorry

end OMA.S_mo_223844
