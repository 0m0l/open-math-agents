import Mathlib

/-!
# Does this action preserve the PBW condition?

Source: https://mathoverflow.net/questions/509980
Credit: @samuelkahessay

An additive prescription does not specify the products of elements from
two Schur summands. We give a necessary and sufficient test once such a
product is supplied, and an obstruction to a test using only the given
functional, exactness or even the product up to any fixed degree.

Take any U, write s(n,p) for dim S_p(U) and φ(n,p) for φ(s_p). In bases,
the given decomposition in degree n is the coordinate space on BasisIx.
We allow arbitrary dimensions and multiplicities, so no further constraints
on the Schur-positive functional are needed. All homogeneous pieces are
viewed inside one vector space, e.g. their direct sum.

Use the quadratic PBW convention: the normal words avoid forbidden adjacent
pairs. Forbidden pairs straighten to smaller normal pairs, and the normal
words give a basis. A compatible word order is encoded by ranks on each
finite length. The test can be applied to any choice of ordered generators,
allowed pairs and compatible ranking.
-/

namespace OMA.S_mo_509980

open Submodule

abbrev Sizes := ∀ n : ℕ, Nat.Partition n → ℕ

abbrev BasisIx (s φ : Sizes) (n : ℕ) :=
  Σ p : Nat.Partition n, Fin (s n p) × Fin (φ n p)

def hilbert (s φ : Sizes) (n : ℕ) := ∑ p : Nat.Partition n, s n p * φ n p

variable {R : Type} [AddCommGroup R] [Module ℂ R] {d : ℕ}

structure Product (R : Type) [AddCommGroup R] [Module ℂ R] where
  e : R
  mul : ℕ → ℕ → R →ₗ[ℂ] R →ₗ[ℂ] R

def Graded (P : Product R) (A : ℕ → Submodule ℂ R) : Prop :=
  P.e ∈ A 0 ∧
  (∀ i j, ∀ x ∈ A i, ∀ y ∈ A j, P.mul i j x y ∈ A (i+j)) ∧
  (∀ i, ∀ x ∈ A i, P.mul 0 i P.e x = x ∧ P.mul i 0 x P.e = x) ∧
  ∀ i j k, ∀ x ∈ A i, ∀ y ∈ A j, ∀ z ∈ A k,
    P.mul (i+j) k (P.mul i j x y) z = P.mul i (j+k) x (P.mul j k y z)

def word (P : Product R) (g : Fin d → R) : List (Fin d) → R
  | [] => P.e
  | x :: w => P.mul 1 w.length (g x) (word P g w)

structure OrderData (d : ℕ) where
  allowed : Fin d → Fin d → Prop
  rank : List (Fin d) → ℕ
  compat : ∀ a b u v : List (Fin d), u.length = v.length → rank u < rank v →
    rank (a ++ u ++ b) < rank (a ++ v ++ b)

def Normal (o : OrderData d) (w : List (Fin d)) : Prop :=
  ∀ (a b : List (Fin d)) (x y : Fin d), w = a ++ [x,y] ++ b → o.allowed x y

def NormalWords (o : OrderData d) (n : ℕ) :=
  {w : List (Fin d) // w.length = n ∧ Normal o w}

def evalNormal (P : Product R) (g : Fin d → R) (o : OrderData d) (n : ℕ)
    (w : NormalWords o n) := word P g w.val

def Quadratic (P : Product R) (g : Fin d → R) (o : OrderData d) : Prop :=
  ∀ x y, ¬ o.allowed x y → word P g [x,y] ∈ span ℂ
    (word P g '' {v | v.length = 2 ∧ Normal o v ∧ o.rank v < o.rank [x,y]})

def Generated (P : Product R) (A : ℕ → Submodule ℂ R) (g : Fin d → R) : Prop :=
  ∀ n, span ℂ (word P g '' {w | w.length = n}) = A n

def PBW (P : Product R) (A : ℕ → Submodule ℂ R) (g : Fin d → R) (o : OrderData d) : Prop :=
  Quadratic P g o ∧ ∀ n, LinearIndependent ℂ (evalNormal P g o n) ∧
    span ℂ (Set.range (evalNormal P g o n)) = A n

/-- Values multiplying the lax structure maps in each bidegree. -/
noncomputable def coeff (t i j : ℕ) : ℂ :=
  if i = 0 ∨ j = 0 ∨ i+j ≤ t then 1 else 0

/-- Scalar modification of the tensor maps: leave the unit and products
through degree t unchanged and zero all other positive-degree products. -/
noncomputable def cut (P : Product R) (t : ℕ) : Product R where
  e := P.e
  mul i j := if i = 0 ∨ j = 0 ∨ i+j ≤ t then P.mul i j else 0

theorem main : ∀ (s φ : Sizes) (R : Type) [AddCommGroup R] [Module ℂ R]
    (A : ℕ → Submodule ℂ R),
    (∀ n, Nonempty ((A n) ≃ₗ[ℂ] (BasisIx s φ n → ℂ))) →
    ∀ (P : Product R), Graded P A →
      (∀ (d : ℕ) (g : Fin d → R), (∀ x, g x ∈ A 1) → ∀ o : OrderData d,
        PBW P A g o ↔ Quadratic P g o ∧ Generated P A g ∧
          ∀ n, Nat.card (NormalWords o n) = hilbert s φ n) ∧
      ∀ t : ℕ, 2 ≤ t → 0 < hilbert s φ (t+1) →
        (∀ i, coeff t i 0 = 1 ∧ coeff t 0 i = 1) ∧
        (∀ i j k, coeff t i j * coeff t (i+j) k = coeff t j k * coeff t i (j+k)) ∧
        (∀ i j, (cut P t).mul i j = coeff t i j • P.mul i j) ∧
        Graded (cut P t) A ∧ (cut P t).e = P.e ∧
        (∀ i j, i+j ≤ t → (cut P t).mul i j = P.mul i j) ∧
        (∀ (d : ℕ) (g : Fin d → R) (o : OrderData d),
          Quadratic (cut P t) g o ↔ Quadratic P g o) ∧
        ∀ (d : ℕ) (g : Fin d → R),
          ¬ Generated (cut P t) A g ∧ ∀ o : OrderData d, ¬ PBW (cut P t) A g o := by
  sorry

end OMA.S_mo_509980
