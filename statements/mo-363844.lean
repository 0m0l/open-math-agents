import Mathlib.Init

namespace OMA.S_mo_363844

/-!
# THH of the tensor product of E_1-rings (mo-363844)

Problem: Does the symmetric monoidal Kunneth formula
  THH(A \otimes_S B) \simeq THH(A) \otimes_S THH(B)
hold for general E_1-ring spectra (associative algebras, not necessarily E_\infty /
commutative), or was an E_\infty hypothesis suppressed?

Answer: Yes, it holds for ALL E_1-rings (associative algebras) without any commutativity
assumption. The cyclic bar construction B_\bullet^{cyc}(A) is canonically symmetric
monoidal as a functor from associative algebras to cyclic objects:
  B_\bullet^{cyc}(A \otimes B) \cong B_\bullet^{cyc}(A) \times B_\bullet^{cyc}(B)
preserving all simplicial face maps (including the cyclic wrap-around face d_{n+1}),
all degeneracy maps, and the Connes cyclic operator t_n (of order n+1).
Since geometric realization of simplicial objects in a symmetric monoidal category whose
tensor preserves colimits is symmetric monoidal (\Delta^{op} is sifted), this induces
THH(A \otimes B) \simeq THH(A) \otimes THH(B), and in degree 0 gives an unconditional
Kunneth bijection HH_0(A \otimes B) \cong HH_0(A) \times HH_0(B) on cyclic trace quotients.
-/

/-- An E_1-algebra (unital associative algebra, NOT assumed commutative). -/
structure E1Algebra where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a

/-- The tensor product of two E_1-algebras (componentwise associative multiplication). -/
def tensorAlg (A B : E1Algebra) : E1Algebra where
  Carrier := A.Carrier × B.Carrier
  one := (A.one, B.one)
  mul := fun x y => (A.mul x.1 y.1, B.mul x.2 y.2)
  mul_assoc := fun a b c => Prod.ext (A.mul_assoc a.1 b.1 c.1) (B.mul_assoc a.2 b.2 c.2)
  one_mul := fun a => Prod.ext (A.one_mul a.1) (B.one_mul a.2)
  mul_one := fun a => Prod.ext (A.mul_one a.1) (B.mul_one a.2)

/-- An E_1-algebra is strictly noncommutative (not E_\infty) if multiplication fails to commute. -/
def IsNoncommutative (A : E1Algebra) : Prop :=
  ∃ a b : A.Carrier, A.mul a b ≠ A.mul b a

/-- The n-simplices of the cyclic bar construction B_n^{cyc}(A) = A^{\otimes (n+1)}. -/
def CycBar (A : E1Algebra) (n : Nat) : Type :=
  Fin (n + 1) → A.Carrier

/-- All simplicial face maps d_i : B_{n+1}^{cyc}(A) → B_n^{cyc}(A) for 0 ≤ i ≤ n+1,
    including the cyclic wrap-around face d_{n+1}(a_0, ..., a_{n+1}) = (a_{n+1} a_0, a_1, ..., a_n). -/
def face (A : E1Algebra) {n : Nat} (i : Fin (n + 2)) (x : CycBar A (n + 1)) : CycBar A n :=
  fun j =>
    if i.val < n + 1 then
      if j.val < i.val then
        x ⟨j.val, by omega⟩
      else if j.val = i.val then
        A.mul (x ⟨j.val, by omega⟩) (x ⟨j.val + 1, by omega⟩)
      else
        x ⟨j.val + 1, by omega⟩
    else
      if j.val = 0 then
        A.mul (x ⟨n + 1, by omega⟩) (x ⟨0, by omega⟩)
      else
        x ⟨j.val, by omega⟩

/-- All simplicial degeneracy maps s_i : B_n^{cyc}(A) → B_{n+1}^{cyc}(A) for 0 ≤ i ≤ n,
    inserting the unit 1_A after position i. -/
def degen (A : E1Algebra) {n : Nat} (i : Fin (n + 1)) (x : CycBar A n) : CycBar A (n + 1) :=
  fun j =>
    if h : j.val ≤ i.val then
      x ⟨j.val, by have := i.isLt; omega⟩
    else if j.val = i.val + 1 then
      A.one
    else
      x ⟨j.val - 1, by have := j.isLt; omega⟩

/-- The Connes cyclic operator t_n : B_n^{cyc}(A) → B_n^{cyc}(A),
    sending (a_0, a_1, ..., a_n) to (a_n, a_0, ..., a_{n-1}). -/
def cyclicOp (A : E1Algebra) {n : Nat} (x : CycBar A n) : CycBar A n :=
  fun j =>
    if j.val = 0 then
      x ⟨n, by omega⟩
    else
      x ⟨j.val - 1, by omega⟩

/-- The k-fold iterate t_n^k of the cyclic operator on B_n^{cyc}(A). -/
def cyclicPow (A : E1Algebra) {n : Nat} : Nat → CycBar A n → CycBar A n
  | 0, x => x
  | k + 1, x => cyclicOp A (cyclicPow A k x)

/-- Canonical forward comparison map B_n^{cyc}(A ⊗ B) → B_n^{cyc}(A) × B_n^{cyc}(B). -/
def cycPhi (A B : E1Algebra) {n : Nat} (x : CycBar (tensorAlg A B) n) :
    CycBar A n × CycBar B n :=
  (fun j => (x j).1, fun j => (x j).2)

/-- Canonical inverse comparison map B_n^{cyc}(A) × B_n^{cyc}(B) → B_n^{cyc}(A ⊗ B). -/
def cycPsi (A B : E1Algebra) {n : Nat} (p : CycBar A n × CycBar B n) :
    CycBar (tensorAlg A B) n :=
  fun j => (p.1 j, p.2 j)

/-- The cyclic trace equivalence relation generating HH_0(A) = coeq(d_0, d_1 : B_1^{cyc}(A) ⇉ A):
    identifies d_0(u, v) = u * v with d_1(u, v) = v * u. -/
def HH0Rel (A : E1Algebra) (x y : A.Carrier) : Prop :=
  ∃ u v : A.Carrier, x = A.mul u v ∧ y = A.mul v u

/-- Degree-0 Hochschild / topological Hochschild homology HH_0(A) = coeq(d_0, d_1). -/
def HH0 (A : E1Algebra) : Type :=
  Quot (HH0Rel A)

/-- Explicit bijection between two types. -/
def IsBijection {α β : Type} (f : α → β) : Prop :=
  ∃ g : β → α, (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)

/--
Main theorem (mo-363844):
The symmetric monoidal product formula THH(A ⊗ B) ≃ THH(A) ⊗ THH(B) holds for ALL
E_1-algebras A, B without assuming commutativity (E_\infty):

1. Cyclic bar isomorphism: For all E_1-algebras A, B and all n : Nat,
   cycPhi and cycPsi form a degreewise bijection B_n^{cyc}(A ⊗ B) ≅ B_n^{cyc}(A) × B_n^{cyc}(B)
   compatible with:
   - all face maps d_i (0 ≤ i ≤ n + 1, including the cyclic wrap-around face d_{n+1}),
   - all degeneracy maps s_i (0 ≤ i ≤ n), and
   - the Connes cyclic operator t_n (whose (n + 1)-th power is the identity).
2. Unconditional HH_0 Kunneth isomorphism: For all E_1-algebras A, B, there is a
   canonical bijection HH_0(A ⊗ B) ≅ HH_0(A) × HH_0(B) compatible with the quotient projections.
3. Non-degeneracy (strictly E_1, not E_\infty): There exists a strictly noncommutative
   E_1-algebra A, confirming that no commutativity / E_\infty assumption is needed.
-/
theorem main :
    (∀ (A B : E1Algebra) (n : Nat),
      (∀ x : CycBar (tensorAlg A B) n, cycPsi A B (cycPhi A B x) = x) ∧
      (∀ p : CycBar A n × CycBar B n, cycPhi A B (cycPsi A B p) = p) ∧
      (∀ (i : Fin (n + 2)) (x : CycBar (tensorAlg A B) (n + 1)),
        cycPhi A B (face (tensorAlg A B) i x) =
          (face A i (cycPhi A B x).1, face B i (cycPhi A B x).2)) ∧
      (∀ (i : Fin (n + 1)) (x : CycBar (tensorAlg A B) n),
        cycPhi A B (degen (tensorAlg A B) i x) =
          (degen A i (cycPhi A B x).1, degen B i (cycPhi A B x).2)) ∧
      (∀ x : CycBar (tensorAlg A B) n,
        cycPhi A B (cyclicOp (tensorAlg A B) x) =
          (cyclicOp A (cycPhi A B x).1, cyclicOp B (cycPhi A B x).2)) ∧
      (∀ x : CycBar A n, cyclicPow A (n + 1) x = x)) ∧
    (∀ (A B : E1Algebra),
      ∃ f : HH0 (tensorAlg A B) → HH0 A × HH0 B,
        IsBijection f ∧
        ∀ (a : A.Carrier) (b : B.Carrier),
          f (Quot.mk (HH0Rel (tensorAlg A B)) (a, b)) =
            (Quot.mk (HH0Rel A) a, Quot.mk (HH0Rel B) b)) ∧
    (∃ A : E1Algebra, IsNoncommutative A) := by
  sorry

end OMA.S_mo_363844
