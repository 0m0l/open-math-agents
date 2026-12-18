import Mathlib

/-!
# Graded-commutative algebras over ungraded modules

Source: https://mathoverflow.net/questions/403519

We take the precise version in the author's September 9, 2021, 19:49 comment. For a
commutative base ring R, is there an operad whose algebras in ungraded R-modules
are exactly the unital R-algebras with a direct sum decomposition indexed by all
integers and the Koszul commutativity rule on homogeneous elements?

A symmetric R-linear operad is specified by a presentation. The free operad on
arity-indexed generators has as its arity n basis the trees with leaves bijectively
labeled by Fin n. The presentation takes the quotient by the operadic ideal of
the stated relations. Every operad has such a presentation by taking all its
operations as generators and imposing their relations. A bijection of structures
on each underlying module that respects homomorphisms expresses the concrete
identification over ungraded R-modules.
-/

namespace OMA.S_mo_403519

/-- A tree with named inputs, including a single input as the identity tree. -/
inductive Tree (G : ℕ → Type) (n : ℕ) where
  | input (i : Fin n)
  | node {k : ℕ} (g : G k) (children : Fin k → Tree G n)

def Tree.occurrences {G : ℕ → Type} {n : ℕ} (i : Fin n) : Tree G n → ℕ
  | .input j => if i = j then 1 else 0
  | .node _ children => ∑ j, occurrences i (children j)

def OperadicTree (G : ℕ → Type) (n : ℕ) :=
  {t : Tree G n // ∀ i, t.occurrences i = 1}

/-- Generators and homogeneous relations of a symmetric operad in R-modules. -/
structure Presentation (R : Type) [CommRing R] where
  Gen : ℕ → Type
  Rel : ℕ → Type
  lhs (n : ℕ) : Rel n → OperadicTree Gen n →₀ R
  rhs (n : ℕ) : Rel n → OperadicTree Gen n →₀ R

variable {R : Type} [CommRing R]

def Tree.eval {G : ℕ → Type} {n : ℕ} {M : ModuleCat.{0} R}
    (action : ∀ k, G k → MultilinearMap R (fun _ : Fin k => M) M)
    (x : Fin n → M) : Tree G n → M
  | .input i => x i
  | .node g children => action _ g (fun i => eval action x (children i))

structure Model (P : Presentation R) (M : ModuleCat.{0} R) where
  action (n : ℕ) : P.Gen n → MultilinearMap R (fun _ : Fin n => M) M
  respects (n : ℕ) (r : P.Rel n) (x : Fin n → M) :
    (P.lhs n r).sum (fun t a => a • t.1.eval action x) =
      (P.rhs n r).sum (fun t a => a • t.1.eval action x)

def Model.Preserves {P : Presentation R} {M N : ModuleCat.{0} R}
    (A : Model P M) (B : Model P N) (f : M →ₗ[R] N) : Prop :=
  ∀ n g (x : Fin n → M), f (A.action n g x) = B.action n g (fun j => f (x j))

/-- The degree projections encode an internal direct sum. Every element has finite support,
and the projection identities ensure that its decomposition is unique. -/
structure KoszulAlgebra (M : ModuleCat.{0} R) where
  mul : M →ₗ[R] M →ₗ[R] M
  unit : M
  assoc (a b c : M) : mul (mul a b) c = mul a (mul b c)
  unit_mul (a : M) : mul unit a = a
  mul_unit (a : M) : mul a unit = a
  proj : ℤ → M →ₗ[R] M
  proj_proj (i j : ℤ) (a : M) :
    proj i (proj j a) = if i = j then proj j a else 0
  finite_sum (a : M) :
    ∃ s : Finset ℤ, (∀ i ∉ s, proj i a = 0) ∧ (∑ i ∈ s, proj i a) = a
  unit_degree : proj 0 unit = unit
  mul_degree (i j : ℤ) (a b : M) (ha : proj i a = a) (hb : proj j b = b) :
    proj (i + j) (mul a b) = mul a b
  koszul (i j : ℤ) (a b : M) (ha : proj i a = a) (hb : proj j b = b) :
    mul a b = if Even (i * j) then mul b a else -mul b a

def KoszulAlgebra.Preserves {M N : ModuleCat.{0} R}
    (A : KoszulAlgebra M) (B : KoszulAlgebra N) (f : M →ₗ[R] N) : Prop :=
  f A.unit = B.unit ∧
    (∀ a b, f (A.mul a b) = B.mul (f a) (f b)) ∧
    (∀ i a, f (A.proj i a) = B.proj i (f a))

structure OperadicDescription (R : Type) [CommRing R] where
  presentation : Presentation R
  identify (M : ModuleCat.{0} R) : Model presentation M ≃ KoszulAlgebra M
  preserves {M N : ModuleCat.{0} R} (A : Model presentation M) (B : Model presentation N)
      (f : M →ₗ[R] N) :
    A.Preserves B f ↔ (identify M A).Preserves (identify N B) f

theorem main : ∀ (R : Type) [CommRing R], Nonempty (OperadicDescription R) := by
  sorry

end OMA.S_mo_403519
