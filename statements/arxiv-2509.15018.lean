import Mathlib

/-!
Source: https://arxiv.org/html/2509.15018v1#S2.SS4

Theorem 2.8 identifies the Shumakovitch operator of Definition 2.7 with a
nilpotent Batalin–Vilkovisky Laplacian. We state the claim for one tensor
factor. In the grading of Remark 2.5, even and odd elements are the +1
and −1 eigenvectors of the graded involution. The BV claim requires
graded commutativity of the product, an odd operator with square zero,
and vanishing triple graded commutators with multiplication operators.

We present the ring ℤ[h,t,X]/(X² − hX − t) as ℤ[h][X], eliminating t
via t = X² − hX. In this presentation the involution substitutes −h
for h and X − h for X. The equation h * d(a) = a − σ(a) specifies the
operator without inverting h.
-/

namespace OMA.S_arxiv_2509_15018

abbrev A := Polynomial (Polynomial ℤ)

noncomputable def h : A := Polynomial.C Polynomial.X

noncomputable def sigma : A →+* A :=
  Polynomial.eval₂RingHom
    (Polynomial.C.comp (Polynomial.eval₂RingHom (Polynomial.C : ℤ →+* Polynomial ℤ) (-Polynomial.X)))
    (Polynomial.X - h)

/-- The algebraic degrees are even, so the sign depends on the two parities. -/
noncomputable def signed (p q : Bool) (a : A) : A :=
  if p && q then -a else a

def homogeneous (p : Bool) (a : A) : Prop :=
  sigma a = signed p true a

noncomputable def leftMul (a : A) (x : A) : A := a * x

noncomputable def gradedComm (p q : Bool) (f g : A → A) (x : A) : A :=
  f (g x) - signed p q (g (f x))

def secondOrder (d : A → A) : Prop :=
  ∀ (p q r : Bool) (a b c : A),
    homogeneous p a → homogeneous q b → homogeneous r c →
    ∀ x : A,
      gradedComm (Bool.xor (Bool.xor true p) q) r
        (gradedComm (Bool.xor true p) q (gradedComm true p d (leftMul a)) (leftMul b))
        (leftMul c) x = 0

theorem main :
    ∃ d : A →+ A,
      (∀ a : A, h * d a = a - sigma a) ∧
      (∀ a : A, d (d a) = 0) ∧
      (∀ (p : Bool) (a : A), homogeneous p a → homogeneous (!p) (d a)) ∧
      secondOrder d ∧
      (∀ (p q : Bool) (a b : A), homogeneous p a → homogeneous q b →
        a * b = signed p q (b * a)) := by
  sorry

end OMA.S_arxiv_2509_15018
