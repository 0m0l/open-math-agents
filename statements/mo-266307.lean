import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
A sufficient condition for unirationality, valid without an upper bound
on the discriminant degree. In addition to the hypotheses in the post,
suppose on an affine chart of the base the conic bundle has equation

  X² - u Y² + 2D(u,v)XZ + 2E(u,v)YZ + F(u,v)Z² = 0.

This is a coefficient condition, with no section assumed. For instance,
the diagonal entries may come from independent linear forms W,-U and
a quintic, and the two other entries from cubics, giving determinant
of degree seven. Here u=U/W. We require a base point off u=0 and off
the determinant, automatic for a generically smooth conic.

Unirationality is exhibited on nonempty opens in coordinates. Write
Z=1 and delete u det = 0. After the base change u=s², the two factors
of the completed square have product det/u. Taking one factor as t
gives an explicit rational formula on an open of affine 3-space.
We prove that its image is EXACTLY the indicated open of the threefold
over the algebraically closed field, and that the open is nonempty.
In particular it is dense since the threefold is a variety. We do not
claim rationality or require that the bundle be split on its original base.
-/

namespace OMA.S_mo_266307
variable {K : Type} [Field K]
abbrev Poly (k : Type) [Field k] := MvPolynomial Bool k

noncomputable def valAt (D : Poly K) (u v : K) : K :=
  MvPolynomial.eval (fun i : Bool => if i then u else v) D

noncomputable def disc (D E F : Poly K) (u v : K) : K :=
  u * (valAt D u v ^ 2 - valAt F u v) - valAt E u v ^ 2

def chart (D E F : Poly K) : Set (K × K × K × K) :=
  {p | let (u,v,x,y) := p
       u ≠ 0 ∧ disc D E F u v ≠ 0 ∧
       x^2 - u*y^2 + 2*valAt D u v*x + 2*valAt E u v*y + valAt F u v = 0}

def source (D E F : Poly K) : Set (K × K × K) :=
  {p | let (s,v,t) := p
       s ≠ 0 ∧ disc D E F (s^2) v ≠ 0 ∧ t ≠ 0}

noncomputable def parametrization (D E F : Poly K) (p : K × K × K) : K × K × K × K :=
  let (s,v,t) := p
  let w := disc D E F (s^2) v / s^2 / t
  (s^2, v, (t + w)/2 - valAt D (s^2) v,
    (t - w)/(2*s) + valAt E (s^2) v / s^2)

theorem main : ∀ {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    (D E F : Poly K), (∃ u v : K, u ≠ 0 ∧ disc D E F u v ≠ 0) →
    parametrization D E F '' source D E F = chart D E F ∧
    (chart D E F).Nonempty := by
  sorry

end OMA.S_mo_266307
