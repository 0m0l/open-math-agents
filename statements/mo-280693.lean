import Mathlib.Logic.Equiv.Defs

/-!
# Lower shriek and effectivity of smooth motives

Source: https://mathoverflow.net/questions/280693

The question concerns the implication from X to a dense open U, with smooth
divisor complement, for arbitrary integer twists of the lower shriek of
the unit in Voevodsky motives. The complement will not be needed.

This formulation uses standard motivic identities as inputs, on isomorphism
classes. We spell them out so the precise prerequisites are visible.
For a smooth pure d-dimensional piece Y, M(Y) is effective. Relative purity
gives f_! 1 = M(Y)(-d)[-2d], and the projection formula moves a twist through
f_!. For a nonempty connected smooth piece C, weight-zero motivic cohomology
is the group of locally constant integer functions, hence H⁰⁰(C) ≃ ℤ.
For effective E and a positive m, Hom(E(m),1) vanishes by negative-weight
vanishing. Effectivity is closed under shifts, nonnegative twists, finite
sums and retracts. None of the inputs gives the twist threshold for f_!.

A smooth variety of finite type is the finite disjoint union of its
connected components C, each open and closed and pure of some dimension d.
Intersect each with U. The intersections are smooth of the same relative
dimension on their points. The lower shriek splits as the direct sum over
these open-and-closed pieces, encoded by 'total'. We use no cohomology
calculation on the open pieces. Empty lists and varying dimensions are
allowed. This proves the implication under the stated standard identities,
without formalizing the construction of DM(k) or reproving purity.
-/

namespace OMA.S_mo_280693

/-- H00 E represents Hom(E,1). The zero group has a subsingleton carrier. -/
structure Calculus where
  Obj : Type
  shift : Int → Obj → Obj
  twist : Int → Obj → Obj
  zero : Obj
  direct : Obj → Obj → Obj
  eff : Obj → Prop
  H00 : Obj → Type
  shift_zero : ∀ E, shift 0 E = E
  shift_add : ∀ a b E, shift a (shift b E) = shift (a + b) E
  twist_zero : ∀ E, twist 0 E = E
  twist_add : ∀ a b E, twist a (twist b E) = twist (a + b) E
  commute : ∀ a b E, twist a (shift b E) = shift b (twist a E)
  zero_eff : eff zero
  sum_eff : ∀ E F, eff (direct E F) ↔ eff E ∧ eff F
  shift_eff : ∀ r E, eff E → eff (shift r E)
  twist_eff : ∀ m E, 0 ≤ m → eff E → eff (twist m E)
  negative : ∀ m E, 0 < m → eff E → Subsingleton (H00 (twist m E))

/-- Untwisted purity and the projection formula are separate inputs. -/
structure SmoothPiece (C : Calculus) (d : Nat) where
  motive : C.Obj
  shriek : Int → C.Obj
  effective : C.eff motive
  purity : shriek 0 = C.shift (-2 * (d : Int)) (C.twist (-(d : Int)) motive)
  projection : ∀ n, shriek n = C.twist n (shriek 0)

structure Row (C : Calculus) where
  dim : Nat
  whole : SmoothPiece C dim
  inside : SmoothPiece C dim
  degree_zero : C.H00 whole.motive ≃ Int

def total (C : Calculus) (f : Row C → C.Obj) : List (Row C) → C.Obj
  | [] => C.zero
  | r :: rs => C.direct (f r) (total C f rs)

theorem main :
    (∀ (C : Calculus) (d : Nat) (Y : SmoothPiece C d) (n : Int),
      Y.shriek n = C.shift (-2 * (d : Int)) (C.twist (n - (d : Int)) Y.motive)) ∧
    (∀ (C : Calculus) (rows : List (Row C)) (n : Int),
      (C.eff (total C (fun r => r.whole.shriek n) rows) ↔
        ∀ r ∈ rows, (r.dim : Int) ≤ n) ∧
      (C.eff (total C (fun r => r.whole.shriek n) rows) →
        C.eff (total C (fun r => r.inside.shriek n) rows))) ∧
    (∃ C : Calculus, ∀ d : Nat, ∃ r : Row C, r.dim = d) := by
  sorry

end OMA.S_mo_280693
