import Mathlib.LinearAlgebra.Matrix.Vec

namespace OMA.S_mo_480508
open Matrix
open scoped Kronecker

/-!
# MO 480508, the GL_n Ad-stable locus

We use exactly the question's definition, stability of Ad(E). This
differs from stability of the defining representation. We answer the
first question, independently of the question about the HN filtration.

Use Weil's lattice description in the question. K is the function field,
L x the local field, ι x its inclusion and O x the predicate for membership
in its valuation ring. A transition matrix takes local coordinates to
generic coordinates. Thus a subbundle is a rational matrix B with local
matrices C x admitting integral left inverses D x, satisfying
A x * C x = B * U x, where U gives the subbundle lattices. This is the
local direct summand definition, in frames. The degree of a bundle is
the degree of its determinant idele (minus the weighted sum of valuations).
Only its normalization on 1 is needed. We quantify even over unrestricted
families of ambient frames, as the obstruction is everywhere integral
and the subbundle transition matrices are all identity.
-/

variable {X K : Type} {L : X → Type} [Field K] [∀ x, Field (L x)]
  {I : Type} [Fintype I] [DecidableEq I]

def Stable (ι : ∀ x, K →+* L x) (O : ∀ x, L x → Prop)
    (deg : (∀ x, L x) → ℤ) (A : ∀ x, Matrix I I (L x)) : Prop :=
  ∀ r : ℕ, 0 < r → r < Fintype.card I →
    ∀ (B : Matrix I (Fin r) K) (U : ∀ x, (Matrix (Fin r) (Fin r) (L x))ˣ),
      (∀ x, ∃ (C : Matrix I (Fin r) (L x)) (D : Matrix (Fin r) I (L x)),
        (∀ i j, O x (C i j)) ∧ (∀ i j, O x (D i j)) ∧ D * C = 1 ∧
        A x * C = B.map (ι x) * (U x).val) →
      deg (fun x => (U x).val.det) * (Fintype.card I : ℤ) <
        deg (fun x => (A x).det) * (r : ℤ)

def adjoint {F : Type} [Field F] (g : (Matrix I I F)ˣ) :
    Matrix (I × I) (I × I) F :=
  (g⁻¹).valᵀ ⊗ₖ g.val

theorem main :
    ∀ (X K : Type) (L : X → Type) [Field K] [∀ x, Field (L x)]
      (ι : ∀ x, K →+* L x) (O : ∀ x, L x → Prop)
      (_ : ∀ x, O x 0) (_ : ∀ x, O x 1)
      (deg : (∀ x, L x) → ℤ) (_ : deg (fun _ => 1) = 0)
      (n : ℕ) (_ : 0 < n) (g : ∀ x, (Matrix (Fin n) (Fin n) (L x))ˣ),
      Stable ι O deg (fun x => adjoint (g x)) ↔ n = 1 := by
  sorry

end OMA.S_mo_480508
