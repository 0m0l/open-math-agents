import Mathlib

namespace OMA.S_mo_86617

/-- A finite groupoid with objects `Obj` and arrows `Arr`, where partial composition is encoded
via `Option Arr`. -/
structure FinGroupoid (Obj Arr : Type) [Fintype Obj] [DecidableEq Obj]
    [Fintype Arr] [DecidableEq Arr] where
  src : Arr → Obj
  tgt : Arr → Obj
  idArr : Obj → Arr
  comp : Arr → Arr → Option Arr
  inv : Arr → Arr
  comp_isSome_iff : ∀ x y, (comp x y).isSome ↔ tgt x = src y
  comp_assoc : ∀ x y z,
    (comp x y).bind (fun xy => comp xy z) = (comp y z).bind (fun yz => comp x yz)
  src_id : ∀ o, src (idArr o) = o
  tgt_id : ∀ o, tgt (idArr o) = o
  comp_id_left : ∀ x, comp (idArr (src x)) x = some x
  comp_id_right : ∀ x, comp x (idArr (tgt x)) = some x
  comp_inv_left : ∀ x, comp (inv x) x = some (idArr (tgt x))
  comp_inv_right : ∀ x, comp x (inv x) = some (idArr (src x))

/-- A finite double groupoid consists of horizontal and vertical finite groupoid structures
on the same finite set of squares `Sq`, satisfying the interchange law for 2x2 compositions. -/
structure FinDoubleGroupoid (HObj VObj Sq : Type) [Fintype HObj] [DecidableEq HObj]
    [Fintype VObj] [DecidableEq VObj] [Fintype Sq] [DecidableEq Sq] where
  horiz : FinGroupoid HObj Sq
  vert : FinGroupoid VObj Sq
  interchange : ∀ a b c d : Sq,
    (horiz.comp a b).bind (fun u => (horiz.comp c d).bind (fun v => vert.comp u v)) =
    (vert.comp a c).bind (fun u => (vert.comp b d).bind (fun v => horiz.comp u v))

/-- Convolution product on the finite groupoid algebra `Arr → ℚ`:
`(f * g)(z) = ∑_{xy = z} f(x) g(y)`. -/
def conv {Obj Arr : Type} [Fintype Obj] [DecidableEq Obj] [Fintype Arr] [DecidableEq Arr]
    (G : FinGroupoid Obj Arr) (f g : Arr → ℚ) (z : Arr) : ℚ :=
  ∑ x : Arr, ∑ y : Arr, if G.comp x y = some z then f x * g y else 0

/-- The identity element of the finite groupoid convolution algebra: indicator of identity arrows. -/
def convOne {Obj Arr : Type} [Fintype Obj] [DecidableEq Obj] [Fintype Arr] [DecidableEq Arr]
    (G : FinGroupoid Obj Arr) (z : Arr) : ℚ :=
  if ∃ o : Obj, G.idArr o = z then 1 else 0

/-- Core theorem for convolution algebras of finite groupoids and double groupoids (MO 86617):
(1) For any finite groupoid `G`, convolution is associative with two-sided identity `convOne G`.
(2) For any finite double groupoid `D`, horizontal and vertical convolutions satisfy the 2x2
    interchange law:
    `(f1 *_H f2) *_V (f3 *_H f4) = (f1 *_V f3) *_H (f2 *_V f4)`. -/
theorem main :
    (∀ (Obj Arr : Type) [Fintype Obj] [DecidableEq Obj] [Fintype Arr] [DecidableEq Arr]
      (G : FinGroupoid Obj Arr) (f g h : Arr → ℚ),
      conv G (conv G f g) h = conv G f (conv G g h) ∧
      conv G (convOne G) f = f ∧
      conv G f (convOne G) = f) ∧
    (∀ (HObj VObj Sq : Type) [Fintype HObj] [DecidableEq HObj]
      [Fintype VObj] [DecidableEq VObj] [Fintype Sq] [DecidableEq Sq]
      (D : FinDoubleGroupoid HObj VObj Sq) (f1 f2 f3 f4 : Sq → ℚ),
      conv D.vert (conv D.horiz f1 f2) (conv D.horiz f3 f4) =
      conv D.horiz (conv D.vert f1 f3) (conv D.vert f2 f4)) := by
  sorry

end OMA.S_mo_86617
