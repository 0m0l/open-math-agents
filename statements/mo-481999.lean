import Mathlib

/-!
# Parametrization of indecomposable quiver representations

Source: https://mathoverflow.net/questions/481999

For an algebraically closed field, a finite acyclic quiver and a fixed dimension vector,
are there finitely many affine varieties with arrow matrices over their coordinate rings
whose points represent every indecomposable isomorphism class exactly once?

An affine variety is presented as a polynomial zero set in finite affine space.
Representatives of the entries in its coordinate ring are the polynomials in the family.
Isomorphisms are invertible changes of basis at the vertices. A nonzero representation
is indecomposable exactly when its only idempotent endomorphisms are zero and identity.
The statement is the displayed quiver claim in the question. The question also asks
about extending it to finite dimensional algebras.
-/

namespace OMA.S_mo_481999

abbrev Rep (k : Type) {v e : ℕ} (s t : Fin e → Fin v) (d : Fin v → ℕ) :=
  (a : Fin e) → Matrix (Fin (d (t a))) (Fin (d (s a))) k

def Isomorphic {k : Type} [Field k] {v e : ℕ}
    {s t : Fin e → Fin v} {d : Fin v → ℕ} (A B : Rep k s t d) : Prop :=
  ∃ g : (i : Fin v) → (Matrix (Fin (d i)) (Fin (d i)) k)ˣ,
    ∀ a, (g (t a)).val * A a = B a * (g (s a)).val

def Indecomposable {k : Type} [Field k] {v e : ℕ}
    {s t : Fin e → Fin v} {d : Fin v → ℕ} (A : Rep k s t d) : Prop :=
  (∃ i, 0 < d i) ∧
    ∀ g : (i : Fin v) → Matrix (Fin (d i)) (Fin (d i)) k,
      (∀ i, g i * g i = g i) →
      (∀ a, g (t a) * A a = A a * g (s a)) →
      (∀ i, g i = 0) ∨ (∀ i, g i = 1)

structure Family (k : Type) [Field k] {v e : ℕ}
    (s t : Fin e → Fin v) (d : Fin v → ℕ) where
  ambientDim : ℕ
  equations : List (MvPolynomial (Fin ambientDim) k)
  arrows : Rep (MvPolynomial (Fin ambientDim) k) s t d

def Family.Point {k : Type} [Field k] {v e : ℕ}
    {s t : Fin e → Fin v} {d : Fin v → ℕ} (F : Family k s t d) :=
  {x : Fin F.ambientDim → k // ∀ p ∈ F.equations, MvPolynomial.eval x p = 0}

noncomputable def Family.rep {k : Type} [Field k] {v e : ℕ}
    {s t : Fin e → Fin v} {d : Fin v → ℕ} (F : Family k s t d) (x : F.Point) :
    Rep k s t d :=
  fun a => (F.arrows a).map (MvPolynomial.eval x.val)

theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (v e : ℕ)
      (s t : Fin e → Fin v) (d : Fin v → ℕ),
      (∀ i, ¬ Relation.TransGen (fun j l => ∃ a, s a = j ∧ t a = l) i i) →
      ∃ (n : ℕ) (F : Fin n → Family k s t d),
        (∀ i (x : (F i).Point), Indecomposable ((F i).rep x)) ∧
        ∀ A : Rep k s t d, Indecomposable A →
          ∃! z : (i : Fin n) × (F i).Point, Isomorphic ((F z.1).rep z.2) A := by
  sorry

end OMA.S_mo_481999
