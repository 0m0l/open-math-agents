import OMAStatements.S_mo_451435
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.ULift
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Disproof of MathOverflow 451435

We show that Drozd's definition of wild representation type and the standard/Simson definition
(which additionally requires `M ⊗_{k⟨x, y⟩} -` to preserve indecomposability) are not equivalent
for finite-dimensional algebras over arbitrary fields. Specifically, take `k = ℝ` (lifted to
`Type u`) and let `A` be the complex `3`-Kronecker path algebra `[[ℂ, ℂ³], [0, ℂ]]`, viewed as a
`10`-dimensional `ℝ`-algebra:

1. `A` satisfies Drozd's definition: its standard `3`-Kronecker bimodule `ℂ⟨x, y⟩²` is finitely
   generated free of rank `4` over `ℝ⟨x, y⟩`, and `M ⊗_{ℝ⟨x, y⟩} V ≅_A M ⊗_{ℝ⟨x, y⟩} W` yields an
   `ℝ⟨x, y⟩`-linear complexified isomorphism `P + i Q : V_ℂ ≅ W_ℂ`, from which a polynomial
   determinant argument produces `t : ℝ` with `P + t Q : V ≅_{ℝ⟨x, y⟩} W`.
2. `A` fails Simson's definition for every `A`-`ℝ⟨x, y⟩`-bimodule `M`: the `4`-dimensional
   quaternion module `V = ℍ` (with `x ↦ i`, `y ↦ j` on the left) is simple hence indecomposable,
   `M ⊗_{ℝ⟨x, y⟩} V` is nonzero by isomorphism reflection against the zero module, and combining
   the central complex unit `i ∈ Z(A)` with right multiplication by `i ∈ End_{ℝ⟨x, y⟩}(ℍ)` gives
   an `A`-linear involution `T` (`T² = 1`) anticommuting with right multiplication by `j`,
   splitting `M ⊗_{ℝ⟨x, y⟩} V = ker(T - 1) ⊕ ker(T + 1)` into two nonzero summands.
-/

universe u

namespace Mo451435

open OMA.S_mo_451435
open scoped TensorProduct

/-! ### The complex `3`-Kronecker path algebra as a `10`-dimensional real algebra -/

/-- The `3`-Kronecker path algebra `[[ℂ, ℂ³], [0, ℂ]]` over `ℂ`, viewed as a
`10`-dimensional `ℝ`-algebra (lifted to `Type u`). -/
structure Kron3 : Type where
  a : ℂ
  b0 : ℂ
  b1 : ℂ
  b2 : ℂ
  d : ℂ

namespace Kron3

lemma ext {x y : Kron3} (ha : x.a = y.a) (h0 : x.b0 = y.b0) (h1 : x.b1 = y.b1)
    (h2 : x.b2 = y.b2) (hd : x.d = y.d) : x = y := by
  cases x; cases y; simp_all

instance : Zero Kron3 := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : One Kron3 := ⟨⟨1, 0, 0, 0, 1⟩⟩
instance : Add Kron3 :=
  ⟨fun x y => ⟨x.a + y.a, x.b0 + y.b0, x.b1 + y.b1, x.b2 + y.b2, x.d + y.d⟩⟩
instance : Neg Kron3 := ⟨fun x => ⟨-x.a, -x.b0, -x.b1, -x.b2, -x.d⟩⟩
instance : Sub Kron3 :=
  ⟨fun x y => ⟨x.a - y.a, x.b0 - y.b0, x.b1 - y.b1, x.b2 - y.b2, x.d - y.d⟩⟩
instance : Mul Kron3 :=
  ⟨fun x y =>
    ⟨x.a * y.a,
     x.a * y.b0 + x.b0 * y.d,
     x.a * y.b1 + x.b1 * y.d,
     x.a * y.b2 + x.b2 * y.d,
     x.d * y.d⟩⟩

instance : AddCommGroup Kron3 where
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
    (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Ring Kron3 where
  __ := (inferInstance : AddCommGroup Kron3)
  mul_assoc x y z := ext (mul_assoc _ _ _)
    (by show (x.a * y.a) * z.b0 + (x.a * y.b0 + x.b0 * y.d) * z.d =
          x.a * (y.a * z.b0 + y.b0 * z.d) + x.b0 * (y.d * z.d); ring)
    (by show (x.a * y.a) * z.b1 + (x.a * y.b1 + x.b1 * y.d) * z.d =
          x.a * (y.a * z.b1 + y.b1 * z.d) + x.b1 * (y.d * z.d); ring)
    (by show (x.a * y.a) * z.b2 + (x.a * y.b2 + x.b2 * y.d) * z.d =
          x.a * (y.a * z.b2 + y.b2 * z.d) + x.b2 * (y.d * z.d); ring)
    (mul_assoc _ _ _)
  one_mul x := ext (one_mul x.a) (by show 1 * x.b0 + 0 * x.d = x.b0; ring)
    (by show 1 * x.b1 + 0 * x.d = x.b1; ring)
    (by show 1 * x.b2 + 0 * x.d = x.b2; ring) (one_mul x.d)
  mul_one x := ext (mul_one x.a) (by show x.a * 0 + x.b0 * 1 = x.b0; ring)
    (by show x.a * 0 + x.b1 * 1 = x.b1; ring)
    (by show x.a * 0 + x.b2 * 1 = x.b2; ring) (mul_one x.d)
  left_distrib x y z := ext (mul_add _ _ _)
    (by show x.a * (y.b0 + z.b0) + x.b0 * (y.d + z.d) =
          (x.a * y.b0 + x.b0 * y.d) + (x.a * z.b0 + x.b0 * z.d); ring)
    (by show x.a * (y.b1 + z.b1) + x.b1 * (y.d + z.d) =
          (x.a * y.b1 + x.b1 * y.d) + (x.a * z.b1 + x.b1 * z.d); ring)
    (by show x.a * (y.b2 + z.b2) + x.b2 * (y.d + z.d) =
          (x.a * y.b2 + x.b2 * y.d) + (x.a * z.b2 + x.b2 * z.d); ring)
    (mul_add _ _ _)
  right_distrib x y z := ext (add_mul _ _ _)
    (by show (x.a + y.a) * z.b0 + (x.b0 + y.b0) * z.d =
          (x.a * z.b0 + x.b0 * z.d) + (y.a * z.b0 + y.b0 * z.d); ring)
    (by show (x.a + y.a) * z.b1 + (x.b1 + y.b1) * z.d =
          (x.a * z.b1 + x.b1 * z.d) + (y.a * z.b1 + y.b1 * z.d); ring)
    (by show (x.a + y.a) * z.b2 + (x.b2 + y.b2) * z.d =
          (x.a * z.b2 + x.b2 * z.d) + (y.a * z.b2 + y.b2 * z.d); ring)
    (add_mul _ _ _)
  zero_mul x := ext (zero_mul _) (by show (0 : ℂ) * x.b0 + 0 * x.d = 0; ring)
    (by show (0 : ℂ) * x.b1 + 0 * x.d = 0; ring)
    (by show (0 : ℂ) * x.b2 + 0 * x.d = 0; ring) (zero_mul _)
  mul_zero x := ext (mul_zero _) (by show x.a * (0 : ℂ) + x.b0 * 0 = 0; ring)
    (by show x.a * (0 : ℂ) + x.b1 * 0 = 0; ring)
    (by show x.a * (0 : ℂ) + x.b2 * 0 = 0; ring) (mul_zero _)

/-- The central complex unit `i · 1` in `Kron3`. -/
def centralI : Kron3 := ⟨Complex.I, 0, 0, 0, Complex.I⟩

lemma centralI_sq : centralI * centralI = -1 :=
  ext Complex.I_mul_I (by show Complex.I * 0 + 0 * Complex.I = -(0 : ℂ); ring)
    (by show Complex.I * 0 + 0 * Complex.I = -(0 : ℂ); ring)
    (by show Complex.I * 0 + 0 * Complex.I = -(0 : ℂ); ring) Complex.I_mul_I

lemma centralI_comm (g : Kron3) : centralI * g = g * centralI :=
  ext (mul_comm _ _) (by show Complex.I * g.b0 + 0 * g.d = g.a * 0 + g.b0 * Complex.I; ring)
    (by show Complex.I * g.b1 + 0 * g.d = g.a * 0 + g.b1 * Complex.I; ring)
    (by show Complex.I * g.b2 + 0 * g.d = g.a * 0 + g.b2 * Complex.I; ring) (mul_comm _ _)

end Kron3

def RealU : Type u := ULift.{u} ℝ
noncomputable instance : Field RealU.{u} := ULift.field
abbrev RealU.up (r : ℝ) : RealU.{u} := ULift.up r
abbrev RealU.down (c : RealU.{u}) : ℝ := ULift.down c
lemma RealU.ext (a b : RealU.{u}) (h : a.down = b.down) : a = b := ULift.ext a b h

abbrev Kron3U : Type u := ULift.{u} Kron3

noncomputable instance instModuleKron3U : Module RealU.{u} Kron3U.{u} where
  smul c g := ULift.up ⟨(c.down : ℂ) * g.down.a, (c.down : ℂ) * g.down.b0,
    (c.down : ℂ) * g.down.b1, (c.down : ℂ) * g.down.b2, (c.down : ℂ) * g.down.d⟩
  one_smul g := ULift.ext _ _ (Kron3.ext (by show ((1 : ℝ) : ℂ) * g.down.a = g.down.a; simp)
    (by show ((1 : ℝ) : ℂ) * g.down.b0 = g.down.b0; simp)
    (by show ((1 : ℝ) : ℂ) * g.down.b1 = g.down.b1; simp)
    (by show ((1 : ℝ) : ℂ) * g.down.b2 = g.down.b2; simp)
    (by show ((1 : ℝ) : ℂ) * g.down.d = g.down.d; simp))
  mul_smul c₁ c₂ g := ULift.ext _ _ (Kron3.ext
    (by show ((c₁.down * c₂.down : ℝ) : ℂ) * g.down.a =
          (c₁.down : ℂ) * ((c₂.down : ℂ) * g.down.a); push_cast; ring)
    (by show ((c₁.down * c₂.down : ℝ) : ℂ) * g.down.b0 =
          (c₁.down : ℂ) * ((c₂.down : ℂ) * g.down.b0); push_cast; ring)
    (by show ((c₁.down * c₂.down : ℝ) : ℂ) * g.down.b1 =
          (c₁.down : ℂ) * ((c₂.down : ℂ) * g.down.b1); push_cast; ring)
    (by show ((c₁.down * c₂.down : ℝ) : ℂ) * g.down.b2 =
          (c₁.down : ℂ) * ((c₂.down : ℂ) * g.down.b2); push_cast; ring)
    (by show ((c₁.down * c₂.down : ℝ) : ℂ) * g.down.d =
          (c₁.down : ℂ) * ((c₂.down : ℂ) * g.down.d); push_cast; ring))
  smul_zero c := ULift.ext _ _ (Kron3.ext (mul_zero _) (mul_zero _) (mul_zero _)
    (mul_zero _) (mul_zero _))
  smul_add c g h := ULift.ext _ _ (Kron3.ext (mul_add _ _ _) (mul_add _ _ _)
    (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _))
  add_smul c₁ c₂ g := ULift.ext _ _ (Kron3.ext
    (by show ((c₁.down + c₂.down : ℝ) : ℂ) * g.down.a =
          (c₁.down : ℂ) * g.down.a + (c₂.down : ℂ) * g.down.a; push_cast; ring)
    (by show ((c₁.down + c₂.down : ℝ) : ℂ) * g.down.b0 =
          (c₁.down : ℂ) * g.down.b0 + (c₂.down : ℂ) * g.down.b0; push_cast; ring)
    (by show ((c₁.down + c₂.down : ℝ) : ℂ) * g.down.b1 =
          (c₁.down : ℂ) * g.down.b1 + (c₂.down : ℂ) * g.down.b1; push_cast; ring)
    (by show ((c₁.down + c₂.down : ℝ) : ℂ) * g.down.b2 =
          (c₁.down : ℂ) * g.down.b2 + (c₂.down : ℂ) * g.down.b2; push_cast; ring)
    (by show ((c₁.down + c₂.down : ℝ) : ℂ) * g.down.d =
          (c₁.down : ℂ) * g.down.d + (c₂.down : ℂ) * g.down.d; push_cast; ring))
  zero_smul g := ULift.ext _ _ (Kron3.ext
    (by show ((0 : ℝ) : ℂ) * g.down.a = 0; simp)
    (by show ((0 : ℝ) : ℂ) * g.down.b0 = 0; simp)
    (by show ((0 : ℝ) : ℂ) * g.down.b1 = 0; simp)
    (by show ((0 : ℝ) : ℂ) * g.down.b2 = 0; simp)
    (by show ((0 : ℝ) : ℂ) * g.down.d = 0; simp))

noncomputable instance instAlgebraKron3U : Algebra RealU.{u} Kron3U.{u} :=
  Algebra.ofModule
    (fun c g h => ULift.ext _ _ (Kron3.ext
      (by show ((c.down : ℂ) * g.down.a) * h.down.a =
            (c.down : ℂ) * (g.down.a * h.down.a); ring)
      (by show ((c.down : ℂ) * g.down.a) * h.down.b0 + ((c.down : ℂ) * g.down.b0) * h.down.d =
            (c.down : ℂ) * (g.down.a * h.down.b0 + g.down.b0 * h.down.d); ring)
      (by show ((c.down : ℂ) * g.down.a) * h.down.b1 + ((c.down : ℂ) * g.down.b1) * h.down.d =
            (c.down : ℂ) * (g.down.a * h.down.b1 + g.down.b1 * h.down.d); ring)
      (by show ((c.down : ℂ) * g.down.a) * h.down.b2 + ((c.down : ℂ) * g.down.b2) * h.down.d =
            (c.down : ℂ) * (g.down.a * h.down.b2 + g.down.b2 * h.down.d); ring)
      (by show ((c.down : ℂ) * g.down.d) * h.down.d =
            (c.down : ℂ) * (g.down.d * h.down.d); ring)))
    (fun c g h => ULift.ext _ _ (Kron3.ext
      (by show g.down.a * ((c.down : ℂ) * h.down.a) =
            (c.down : ℂ) * (g.down.a * h.down.a); ring)
      (by show g.down.a * ((c.down : ℂ) * h.down.b0) + g.down.b0 * ((c.down : ℂ) * h.down.d) =
            (c.down : ℂ) * (g.down.a * h.down.b0 + g.down.b0 * h.down.d); ring)
      (by show g.down.a * ((c.down : ℂ) * h.down.b1) + g.down.b1 * ((c.down : ℂ) * h.down.d) =
            (c.down : ℂ) * (g.down.a * h.down.b1 + g.down.b1 * h.down.d); ring)
      (by show g.down.a * ((c.down : ℂ) * h.down.b2) + g.down.b2 * ((c.down : ℂ) * h.down.d) =
            (c.down : ℂ) * (g.down.a * h.down.b2 + g.down.b2 * h.down.d); ring)
      (by show g.down.d * ((c.down : ℂ) * h.down.d) =
            (c.down : ℂ) * (g.down.d * h.down.d); ring)))

lemma kron3_add_a (x y : Kron3) : (x + y).a = x.a + y.a := rfl
lemma kron3_add_b0 (x y : Kron3) : (x + y).b0 = x.b0 + y.b0 := rfl
lemma kron3_add_b1 (x y : Kron3) : (x + y).b1 = x.b1 + y.b1 := rfl
lemma kron3_add_b2 (x y : Kron3) : (x + y).b2 = x.b2 + y.b2 := rfl
lemma kron3_add_d (x y : Kron3) : (x + y).d = x.d + y.d := rfl
lemma kron3U_smul_down (c : RealU.{u}) (g : Kron3U.{u}) :
    (c • g).down = ⟨(c.down : ℂ) * g.down.a, (c.down : ℂ) * g.down.b0,
      (c.down : ℂ) * g.down.b1, (c.down : ℂ) * g.down.b2, (c.down : ℂ) * g.down.d⟩ := rfl

/-- Standard `10`-element `RealU.{u}`-basis elements of `Kron3U.{u}`. -/
def kron3BasisVec : Fin 10 → Kron3U.{u}
  | ⟨0, _⟩ => ULift.up ⟨1, 0, 0, 0, 0⟩
  | ⟨1, _⟩ => ULift.up ⟨Complex.I, 0, 0, 0, 0⟩
  | ⟨2, _⟩ => ULift.up ⟨0, 1, 0, 0, 0⟩
  | ⟨3, _⟩ => ULift.up ⟨0, Complex.I, 0, 0, 0⟩
  | ⟨4, _⟩ => ULift.up ⟨0, 0, 1, 0, 0⟩
  | ⟨5, _⟩ => ULift.up ⟨0, 0, Complex.I, 0, 0⟩
  | ⟨6, _⟩ => ULift.up ⟨0, 0, 0, 1, 0⟩
  | ⟨7, _⟩ => ULift.up ⟨0, 0, 0, Complex.I, 0⟩
  | ⟨8, _⟩ => ULift.up ⟨0, 0, 0, 0, 1⟩
  | ⟨9, _⟩ => ULift.up ⟨0, 0, 0, 0, Complex.I⟩

instance instFiniteKron3U : Module.Finite RealU.{u} Kron3U.{u} := by
  classical
  refine ⟨⟨Finset.univ.image kron3BasisVec.{u}, eq_top_iff.mpr ?_⟩⟩
  intro g _
  let coeff : Fin 10 → RealU.{u}
    | ⟨0, _⟩ => RealU.up g.down.a.re
    | ⟨1, _⟩ => RealU.up g.down.a.im
    | ⟨2, _⟩ => RealU.up g.down.b0.re
    | ⟨3, _⟩ => RealU.up g.down.b0.im
    | ⟨4, _⟩ => RealU.up g.down.b1.re
    | ⟨5, _⟩ => RealU.up g.down.b1.im
    | ⟨6, _⟩ => RealU.up g.down.b2.re
    | ⟨7, _⟩ => RealU.up g.down.b2.im
    | ⟨8, _⟩ => RealU.up g.down.d.re
    | ⟨9, _⟩ => RealU.up g.down.d.im
  have hmem : ∀ i : Fin 10,
      coeff i • kron3BasisVec.{u} i ∈
        Submodule.span RealU.{u} (↑(Finset.univ.image kron3BasisVec.{u}) : Set Kron3U.{u}) :=
    fun i => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hsum : ∑ i : Fin 10, coeff i • kron3BasisVec.{u} i = g := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_one]
    apply ULift.ext; apply Kron3.ext
    · simp only [kron3BasisVec, coeff, ULift.add_down, kron3_add_a, kron3U_smul_down]; simp
      exact Complex.re_add_im g.down.a
    · simp only [kron3BasisVec, coeff, ULift.add_down, kron3_add_b0, kron3U_smul_down]; simp
      exact Complex.re_add_im g.down.b0
    · simp only [kron3BasisVec, coeff, ULift.add_down, kron3_add_b1, kron3U_smul_down]; simp
      exact Complex.re_add_im g.down.b1
    · simp only [kron3BasisVec, coeff, ULift.add_down, kron3_add_b2, kron3U_smul_down]; simp
      exact Complex.re_add_im g.down.b2
    · simp only [kron3BasisVec, coeff, ULift.add_down, kron3_add_d, kron3U_smul_down]; simp
      exact Complex.re_add_im g.down.d
  rw [← hsum]
  exact Submodule.sum_mem _ fun i _ => hmem i

/-! ### Part 1: `Kron3U.{u}` is Drozd-wild over `RealU.{u}` -/

/-- Noether-Deuring descent for complexified pairs of real linear maps: if
`ψ(v₀, v₁) = (P v₀ - Q v₁, Q v₀ + P v₁)` is bijective between finite-dimensional real vector
spaces, then `P + t • Q` is bijective for some `t : ℝ`. -/
lemma exists_real_bijective_of_complexified {V W : Type u}
    [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    [AddCommGroup W] [Module ℝ W] [Module.Finite ℝ W]
    (P Q : V →ₗ[ℝ] W)
    (hbij : Function.Bijective
      (fun p : V × V => (P p.1 - Q p.2, Q p.1 + P p.2))) :
    ∃ t : ℝ, Function.Bijective (P + t • Q) := by
  let ψLin : V × V →ₗ[ℝ] W × W :=
    { toFun := fun p => (P p.1 - Q p.2, Q p.1 + P p.2)
      map_add' := fun p q => Prod.ext
        (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
        (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)
      map_smul' := fun r p => Prod.ext
        (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_sub])
        (by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_add]) }
  let ψ : (V × V) ≃ₗ[ℝ] (W × W) := LinearEquiv.ofBijective ψLin hbij
  have hfin : Module.finrank ℝ V = Module.finrank ℝ W := by
    have h := ψ.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod] at h
    omega
  let d := Module.finrank ℝ V
  let bV : Module.Basis (Fin d) ℝ V := Module.finBasis ℝ V
  let bW : Module.Basis (Fin d) ℝ W := Module.finBasisOfFinrankEq ℝ W hfin.symm
  let MP : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix bV bW P
  let MQ : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix bV bW Q
  let MC : Matrix (Fin d) (Fin d) ℂ :=
    Matrix.of fun i j => (MP i j : ℂ) + Complex.I * (MQ i j : ℂ)
  have hMC_det : MC.det ≠ 0 := by
    have hinj : Function.Injective MC.mulVecLin := by
      intro z₁ z₂ heq
      let z : Fin d → ℂ := z₁ - z₂
      have hmul : MC.mulVec z = 0 := by
        change MC.mulVecLin (z₁ - z₂) = 0
        rw [map_sub, heq, sub_self]
      let u : Fin d → ℝ := fun j => (z j).re
      let v : Fin d → ℝ := fun j => (z j).im
      have hre : MP.mulVec u - MQ.mulVec v = 0 := by
        ext i
        have hi := congrArg Complex.re (congrFun hmul i)
        simp only [MC, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, Complex.zero_re]
          at hi
        have hsum_re : ∀ (f : Fin d → ℂ), (∑ j : Fin d, f j).re = ∑ j : Fin d, (f j).re :=
          fun f => map_sum Complex.reAddGroupHom f Finset.univ
        rw [hsum_re] at hi
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im] at hi
        simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib,
          Pi.zero_apply, u, v]
        rw [← hi]; refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]; ring
      have him : MQ.mulVec u + MP.mulVec v = 0 := by
        ext i
        have hi := congrArg Complex.im (congrFun hmul i)
        simp only [MC, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, Complex.zero_im]
          at hi
        have hsum_im : ∀ (f : Fin d → ℂ), (∑ j : Fin d, f j).im = ∑ j : Fin d, (f j).im :=
          fun f => map_sum Complex.imAddGroupHom f Finset.univ
        rw [hsum_im] at hi
        simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im] at hi
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib,
          Pi.zero_apply, u, v]
        rw [← hi]; refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]; ring
      let vu : V := bV.equivFun.symm u
      let vv : V := bV.equivFun.symm v
      have hrepr_u : ⇑(bV.repr vu) = u := bV.equivFun.apply_symm_apply u
      have hrepr_v : ⇑(bV.repr vv) = v := bV.equivFun.apply_symm_apply v
      have h1 : P vu - Q vv = 0 := bW.equivFun.injective (by
        rw [map_zero, map_sub]
        have hPu : ⇑(bW.repr (P vu)) = MP.mulVec u := by
          rw [← hrepr_u]; exact (LinearMap.toMatrix_mulVec_repr bV bW P vu).symm
        have hQv : ⇑(bW.repr (Q vv)) = MQ.mulVec v := by
          rw [← hrepr_v]; exact (LinearMap.toMatrix_mulVec_repr bV bW Q vv).symm
        change ⇑(bW.repr (P vu)) - ⇑(bW.repr (Q vv)) = 0
        rwa [hPu, hQv])
      have h2 : Q vu + P vv = 0 := bW.equivFun.injective (by
        rw [map_zero, map_add]
        have hQu : ⇑(bW.repr (Q vu)) = MQ.mulVec u := by
          rw [← hrepr_u]; exact (LinearMap.toMatrix_mulVec_repr bV bW Q vu).symm
        have hPv : ⇑(bW.repr (P vv)) = MP.mulVec v := by
          rw [← hrepr_v]; exact (LinearMap.toMatrix_mulVec_repr bV bW P vv).symm
        change ⇑(bW.repr (Q vu)) + ⇑(bW.repr (P vv)) = 0
        rwa [hQu, hPv])
      have hzero : (vu, vv) = (0, 0) :=
        ψ.injective (by
          show (P vu - Q vv, Q vu + P vv) = ψ 0
          rw [map_zero]; exact Prod.ext h1 h2)
      have hu0 : u = 0 := by
        rw [← hrepr_u, (Prod.mk.inj hzero).1, map_zero]; rfl
      have hv0 : v = 0 := by
        rw [← hrepr_v, (Prod.mk.inj hzero).2, map_zero]; rfl
      have hz0 : z = 0 := funext fun j => Complex.ext (congrFun hu0 j) (congrFun hv0 j)
      exact sub_eq_zero.mp hz0
    have hbijC : Function.Bijective MC.mulVecLin :=
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let eC := LinearEquiv.ofBijective MC.mulVecLin hbijC
    let NC : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix' eC.symm.toLinearMap
    have hcompC : eC.symm.toLinearMap.comp (Matrix.toLin' MC) = LinearMap.id :=
      LinearMap.ext fun z => eC.symm_apply_apply z
    have hmul1 : NC * MC = 1 := by
      have h := congrArg LinearMap.toMatrix' hcompC
      rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at h
    intro hdet
    have h1 := congrArg Matrix.det hmul1
    rw [Matrix.det_mul, hdet, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  let MPoly : Matrix (Fin d) (Fin d) (Polynomial ℂ) :=
    Matrix.of fun i j => Polynomial.C (MP i j : ℂ) + Polynomial.X * Polynomial.C (MQ i j : ℂ)
  let f : Polynomial ℂ := MPoly.det
  have hf_eval : ∀ w : ℂ,
      f.eval w = (Matrix.of fun i j => (MP i j : ℂ) + w * (MQ i j : ℂ)).det := by
    intro w
    change (Polynomial.evalRingHom w) MPoly.det = _
    rw [RingHom.map_det]
    congr 1; ext i j
    simp only [MPoly, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
  have hf_ne : f ≠ 0 := fun hf0 => hMC_det (by
    have h := hf_eval Complex.I
    rw [hf0, Polynomial.eval_zero] at h
    exact h.symm)
  have hex_nat : ∃ n : ℕ, f.eval (n : ℂ) ≠ 0 := by
    by_contra hall
    push Not at hall
    let S : Finset ℂ := (Finset.range (f.natDegree + 2)).image (fun n : ℕ => (n : ℂ))
    have hS_card : S.card = f.natDegree + 2 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hS_sub : S ⊆ f.roots.toFinset := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨n, _, rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_ne).mpr (hall n))
    have hle1 : S.card ≤ f.roots.toFinset.card := Finset.card_le_card hS_sub
    have hle2 : f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le _
    have hle3 : f.roots.card ≤ f.natDegree := Polynomial.card_roots' f
    omega
  obtain ⟨n, hn⟩ := hex_nat
  let t : ℝ := (n : ℝ)
  refine ⟨t, ?_⟩
  let M_t : Matrix (Fin d) (Fin d) ℝ := MP + t • MQ
  have hMt_det : M_t.det ≠ 0 := by
    intro h0
    apply hn
    have hmap : ((Complex.ofRealHom : ℝ →+* ℂ).mapMatrix M_t).det = (M_t.det : ℂ) :=
      (RingHom.map_det (Complex.ofRealHom : ℝ →+* ℂ) M_t).symm
    have heq : (Complex.ofRealHom : ℝ →+* ℂ).mapMatrix M_t =
        Matrix.of (fun i j => (MP i j : ℂ) + (n : ℂ) * (MQ i j : ℂ)) := by
      ext i j; simp [M_t, t]
    rw [hf_eval, ← heq, hmap, h0, Complex.ofReal_zero]
  have hMt_unit : IsUnit M_t.det := isUnit_iff_ne_zero.mpr hMt_det
  have htoMat : LinearMap.toMatrix bV bW (P + t • Q) = M_t := by
    simp [M_t, MP, MQ]
  let invLin : W →ₗ[ℝ] V := Matrix.toLin bW bV M_t⁻¹
  have hli : Function.LeftInverse invLin (P + t • Q) := fun x => by
    have hcomp : invLin.comp (P + t • Q) = LinearMap.id := by
      apply (LinearMap.toMatrix bV bV).injective
      rw [LinearMap.toMatrix_comp bV bW bV, LinearMap.toMatrix_id, htoMat,
        LinearMap.toMatrix_toLin, Matrix.nonsing_inv_mul _ hMt_unit]
    exact congrFun (congrArg DFunLike.coe hcomp) x
  have hri : Function.RightInverse invLin (P + t • Q) := fun y => by
    have hcomp : (P + t • Q).comp invLin = LinearMap.id := by
      apply (LinearMap.toMatrix bW bW).injective
      rw [LinearMap.toMatrix_comp bW bV bW, LinearMap.toMatrix_id, htoMat,
        LinearMap.toMatrix_toLin, Matrix.mul_nonsing_inv _ hMt_unit]
    exact congrFun (congrArg DFunLike.coe hcomp) y
  exact ⟨hli.injective, hri.surjective⟩

/-- Four-tuple model `(u₀ + i u₁, v₀ + i v₁)` for both the rank-`4` free right
`FreeAlgebra RealU.{u} (Fin 2)`-bimodule and the induced left `Kron3U.{u}`-module on a left
`FreeAlgebra RealU.{u} (Fin 2)`-module `X`. -/
structure Quad (X : Type u) : Type u where
  u0 : X
  u1 : X
  v0 : X
  v1 : X

namespace Quad

lemma ext {X : Type u} {p q : Quad X} (h0 : p.u0 = q.u0) (h1 : p.u1 = q.u1)
    (h2 : p.v0 = q.v0) (h3 : p.v1 = q.v1) : p = q := by
  cases p; cases q; simp_all

section Group
variable {X : Type u} [AddCommGroup X]

instance : Zero (Quad X) := ⟨⟨0, 0, 0, 0⟩⟩
instance : Add (Quad X) :=
  ⟨fun p q => ⟨p.u0 + q.u0, p.u1 + q.u1, p.v0 + q.v0, p.v1 + q.v1⟩⟩
instance : Neg (Quad X) := ⟨fun p => ⟨-p.u0, -p.u1, -p.v0, -p.v1⟩⟩
instance : Sub (Quad X) :=
  ⟨fun p q => ⟨p.u0 - q.u0, p.u1 - q.u1, p.v0 - q.v0, p.v1 - q.v1⟩⟩

instance : AddCommGroup (Quad X) where
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ :=
    ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ :=
    ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] lemma zero_u0 : (0 : Quad X).u0 = 0 := rfl
@[simp] lemma zero_u1 : (0 : Quad X).u1 = 0 := rfl
@[simp] lemma zero_v0 : (0 : Quad X).v0 = 0 := rfl
@[simp] lemma zero_v1 : (0 : Quad X).v1 = 0 := rfl
@[simp] lemma add_u0 (p q : Quad X) : (p + q).u0 = p.u0 + q.u0 := rfl
@[simp] lemma add_u1 (p q : Quad X) : (p + q).u1 = p.u1 + q.u1 := rfl
@[simp] lemma add_v0 (p q : Quad X) : (p + q).v0 = p.v0 + q.v0 := rfl
@[simp] lemma add_v1 (p q : Quad X) : (p + q).v1 = p.v1 + q.v1 := rfl

end Group

section RSmul

variable {X : Type u} [AddCommGroup X] [Module RealU.{u} X]

/-- Action of `r : ℝ` on `X` via `RealU.{u}`. -/
noncomputable def rsmul (r : ℝ) (x : X) : X := (RealU.up r : RealU.{u}) • x

lemma rsmul_add (r : ℝ) (x y : X) : rsmul r (x + y) = rsmul r x + rsmul r y := smul_add _ _ _
lemma add_rsmul (r s : ℝ) (x : X) : rsmul (r + s) x = rsmul r x + rsmul s x := add_smul _ _ _
lemma mul_rsmul (r s : ℝ) (x : X) : rsmul (r * s) x = rsmul r (rsmul s x) :=
  (smul_smul (RealU.up r) (RealU.up s) x).symm
lemma one_rsmul (x : X) : rsmul 1 x = x := one_smul RealU.{u} x
lemma zero_rsmul (x : X) : rsmul 0 x = 0 := zero_smul RealU.{u} x
lemma rsmul_zero (r : ℝ) : rsmul r (0 : X) = 0 := smul_zero _
lemma rsmul_sub (r : ℝ) (x y : X) : rsmul r (x - y) = rsmul r x - rsmul r y := smul_sub _ _ _
lemma sub_rsmul (r s : ℝ) (x : X) : rsmul (r - s) x = rsmul r x - rsmul s x := sub_smul _ _ _

/-- Action of a complex scalar `z` on a pair `(s₀, s₁)` representing `s₀ + i s₁`. -/
noncomputable def cRe (z : ℂ) (s0 s1 : X) : X := rsmul z.re s0 - rsmul z.im s1
noncomputable def cIm (z : ℂ) (s0 s1 : X) : X := rsmul z.re s1 + rsmul z.im s0

lemma cRe_add_z (z w : ℂ) (s0 s1 : X) :
    cRe (z + w) s0 s1 = cRe z s0 s1 + cRe w s0 s1 := by
  simp only [cRe, Complex.add_re, Complex.add_im, add_rsmul]; abel

lemma cIm_add_z (z w : ℂ) (s0 s1 : X) :
    cIm (z + w) s0 s1 = cIm z s0 s1 + cIm w s0 s1 := by
  simp only [cIm, Complex.add_re, Complex.add_im, add_rsmul]; abel

lemma cRe_add_s (z : ℂ) (a0 a1 b0 b1 : X) :
    cRe z (a0 + b0) (a1 + b1) = cRe z a0 a1 + cRe z b0 b1 := by
  simp only [cRe, rsmul_add]; abel

lemma cIm_add_s (z : ℂ) (a0 a1 b0 b1 : X) :
    cIm z (a0 + b0) (a1 + b1) = cIm z a0 a1 + cIm z b0 b1 := by
  simp only [cIm, rsmul_add]; abel

lemma cRe_mul (z w : ℂ) (s0 s1 : X) :
    cRe (z * w) s0 s1 = cRe z (cRe w s0 s1) (cIm w s0 s1) := by
  simp only [cRe, cIm, Complex.mul_re, Complex.mul_im, sub_rsmul, add_rsmul,
    rsmul_sub, rsmul_add, ← mul_rsmul]
  abel

lemma cIm_mul (z w : ℂ) (s0 s1 : X) :
    cIm (z * w) s0 s1 = cIm z (cRe w s0 s1) (cIm w s0 s1) := by
  simp only [cRe, cIm, Complex.mul_re, Complex.mul_im, sub_rsmul, add_rsmul,
    rsmul_sub, rsmul_add, ← mul_rsmul]
  abel

lemma cRe_zero (s0 s1 : X) : cRe 0 s0 s1 = 0 := by
  simp [cRe, zero_rsmul]
lemma cIm_zero (s0 s1 : X) : cIm 0 s0 s1 = 0 := by
  simp [cIm, zero_rsmul]
lemma cRe_one (s0 s1 : X) : cRe 1 s0 s1 = s0 := by
  simp [cRe, one_rsmul, zero_rsmul]
lemma cIm_one (s0 s1 : X) : cIm 1 s0 s1 = s1 := by
  simp [cIm, one_rsmul, zero_rsmul]
lemma cRe_zero_s (z : ℂ) : cRe z (0 : X) 0 = 0 := by
  simp [cRe, rsmul_zero]
lemma cIm_zero_s (z : ℂ) : cIm z (0 : X) 0 = 0 := by
  simp [cIm, rsmul_zero]

noncomputable instance instModuleRealU : Module RealU.{u} (Quad X) where
  smul c p := ⟨c • p.u0, c • p.u1, c • p.v0, c • p.v1⟩
  one_smul _ := ext (one_smul _ _) (one_smul _ _) (one_smul _ _) (one_smul _ _)
  mul_smul c₁ c₂ p := ext ((smul_smul c₁ c₂ p.u0).symm) ((smul_smul c₁ c₂ p.u1).symm)
    ((smul_smul c₁ c₂ p.v0).symm) ((smul_smul c₁ c₂ p.v1).symm)
  smul_zero _ := ext (smul_zero _) (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)

end RSmul

section KronAction

variable {X : Type u} [AddCommGroup X] [Module RealU.{u} X]
  [Module (FreeAlgebra RealU.{u} (Fin 2)) X]
  [IsScalarTower RealU.{u} (FreeAlgebra RealU.{u} (Fin 2)) X]

lemma csmul_fgen (c : RealU.{u}) (a : FreeAlgebra RealU.{u} (Fin 2)) (x : X) :
    a • (c • x) = c • (a • x) := by
  have h1 : ∀ y : X, c • y = (algebraMap RealU.{u} (FreeAlgebra RealU.{u} (Fin 2)) c) • y :=
    fun y => by
      rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
  rw [h1 x, h1 (a • x), ← mul_smul, ← mul_smul, Algebra.commutes]

lemma rsmul_fgen (r : ℝ) (a : FreeAlgebra RealU.{u} (Fin 2)) (x : X) :
    a • rsmul r x = rsmul r (a • x) :=
  csmul_fgen (RealU.up r) a x

lemma fgen_cRe (a : FreeAlgebra RealU.{u} (Fin 2)) (z : ℂ) (s0 s1 : X) :
    a • cRe z s0 s1 = cRe z (a • s0) (a • s1) := by
  simp only [cRe, smul_sub, rsmul_fgen]

lemma fgen_cIm (a : FreeAlgebra RealU.{u} (Fin 2)) (z : ℂ) (s0 s1 : X) :
    a • cIm z s0 s1 = cIm z (a • s0) (a • s1) := by
  simp only [cIm, smul_add, rsmul_fgen]

noncomputable def genX : FreeAlgebra RealU.{u} (Fin 2) := FreeAlgebra.ι RealU.{u} (0 : Fin 2)
noncomputable def genY : FreeAlgebra RealU.{u} (Fin 2) := FreeAlgebra.ι RealU.{u} (1 : Fin 2)

/-- The `3`-Kronecker left `Kron3U.{u}`-action sending a `k⟨x, y⟩`-module `X` to the
complexified representation `(1, x, y) : X_ℂ ⇉ X_ℂ`. -/
noncomputable def kronSmul (g : Kron3U.{u}) (p : Quad X) : Quad X :=
  ⟨cRe g.down.a p.u0 p.u1 + cRe g.down.b0 p.v0 p.v1 +
     cRe g.down.b1 (genX • p.v0) (genX • p.v1) + cRe g.down.b2 (genY • p.v0) (genY • p.v1),
   cIm g.down.a p.u0 p.u1 + cIm g.down.b0 p.v0 p.v1 +
     cIm g.down.b1 (genX • p.v0) (genX • p.v1) + cIm g.down.b2 (genY • p.v0) (genY • p.v1),
   cRe g.down.d p.v0 p.v1,
   cIm g.down.d p.v0 p.v1⟩

noncomputable instance instModuleKron3U : Module Kron3U.{u} (Quad X) where
  smul := kronSmul
  one_smul p := ext
    (by show cRe 1 p.u0 p.u1 + cRe 0 _ _ + cRe 0 _ _ + cRe 0 _ _ = p.u0
        simp [cRe_one, cRe_zero])
    (by show cIm 1 p.u0 p.u1 + cIm 0 _ _ + cIm 0 _ _ + cIm 0 _ _ = p.u1
        simp [cIm_one, cIm_zero])
    (cRe_one p.v0 p.v1)
    (cIm_one p.v0 p.v1)
  mul_smul g h p := ext
    (by
      change (kronSmul (g * h) p).u0 = (kronSmul g (kronSmul h p)).u0
      simp only [kronSmul]
      change cRe (g.down.a * h.down.a) p.u0 p.u1 +
          cRe (g.down.a * h.down.b0 + g.down.b0 * h.down.d) p.v0 p.v1 +
          cRe (g.down.a * h.down.b1 + g.down.b1 * h.down.d) (genX • p.v0) (genX • p.v1) +
          cRe (g.down.a * h.down.b2 + g.down.b2 * h.down.d) (genY • p.v0) (genY • p.v1) = _
      simp only [cRe_add_z, cRe_mul, cRe_add_s, fgen_cRe, fgen_cIm]
      abel)
    (by
      change (kronSmul (g * h) p).u1 = (kronSmul g (kronSmul h p)).u1
      simp only [kronSmul]
      change cIm (g.down.a * h.down.a) p.u0 p.u1 +
          cIm (g.down.a * h.down.b0 + g.down.b0 * h.down.d) p.v0 p.v1 +
          cIm (g.down.a * h.down.b1 + g.down.b1 * h.down.d) (genX • p.v0) (genX • p.v1) +
          cIm (g.down.a * h.down.b2 + g.down.b2 * h.down.d) (genY • p.v0) (genY • p.v1) = _
      simp only [cIm_add_z, cIm_mul, cIm_add_s, fgen_cRe, fgen_cIm]
      abel)
    (cRe_mul g.down.d h.down.d p.v0 p.v1)
    (cIm_mul g.down.d h.down.d p.v0 p.v1)
  smul_zero g := ext
    (by show (kronSmul g 0).u0 = 0; simp [kronSmul, cRe_zero_s])
    (by show (kronSmul g 0).u1 = 0; simp [kronSmul, cIm_zero_s])
    (cRe_zero_s g.down.d) (cIm_zero_s g.down.d)
  smul_add g p q := ext
    (by show (kronSmul g (p + q)).u0 = (kronSmul g p).u0 + (kronSmul g q).u0
        simp only [kronSmul, add_u0, add_u1, add_v0, add_v1, smul_add, cRe_add_s]; abel)
    (by show (kronSmul g (p + q)).u1 = (kronSmul g p).u1 + (kronSmul g q).u1
        simp only [kronSmul, add_u0, add_u1, add_v0, add_v1, smul_add, cIm_add_s]; abel)
    (cRe_add_s _ _ _ _ _)
    (cIm_add_s _ _ _ _ _)
  add_smul g h p := ext
    (by
      change (kronSmul (g + h) p).u0 = (kronSmul g p).u0 + (kronSmul h p).u0
      simp only [kronSmul]
      change cRe (g.down.a + h.down.a) _ _ + cRe (g.down.b0 + h.down.b0) _ _ +
          cRe (g.down.b1 + h.down.b1) _ _ + cRe (g.down.b2 + h.down.b2) _ _ = _
      simp only [cRe_add_z]; abel)
    (by
      change (kronSmul (g + h) p).u1 = (kronSmul g p).u1 + (kronSmul h p).u1
      simp only [kronSmul]
      change cIm (g.down.a + h.down.a) _ _ + cIm (g.down.b0 + h.down.b0) _ _ +
          cIm (g.down.b1 + h.down.b1) _ _ + cIm (g.down.b2 + h.down.b2) _ _ = _
      simp only [cIm_add_z]; abel)
    (cRe_add_z g.down.d h.down.d p.v0 p.v1)
    (cIm_add_z g.down.d h.down.d p.v0 p.v1)
  zero_smul p := ext
    (by show cRe 0 _ _ + cRe 0 _ _ + cRe 0 _ _ + cRe 0 _ _ = (0 : X); simp [cRe_zero])
    (by show cIm 0 _ _ + cIm 0 _ _ + cIm 0 _ _ + cIm 0 _ _ = (0 : X); simp [cIm_zero])
    (cRe_zero p.v0 p.v1) (cIm_zero p.v0 p.v1)

instance instScalarTowerKron3U : IsScalarTower RealU.{u} Kron3U.{u} (Quad X) where
  smul_assoc c g p := by
    have hcRe : ∀ (z : ℂ) (s0 s1 : X), cRe ((c.down : ℂ) * z) s0 s1 = c • cRe z s0 s1 := by
      intro z s0 s1
      simp only [cRe, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero, mul_rsmul, smul_sub]
      rfl
    have hcIm : ∀ (z : ℂ) (s0 s1 : X), cIm ((c.down : ℂ) * z) s0 s1 = c • cIm z s0 s1 := by
      intro z s0 s1
      simp only [cIm, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero, mul_rsmul, smul_add]
      rfl
    exact ext
      (by
        change (kronSmul (c • g) p).u0 = c • (kronSmul g p).u0
        simp only [kronSmul, kron3U_smul_down, smul_add, ← hcRe])
      (by
        change (kronSmul (c • g) p).u1 = c • (kronSmul g p).u1
        simp only [kronSmul, kron3U_smul_down, smul_add, ← hcIm])
      (hcRe g.down.d p.v0 p.v1)
      (hcIm g.down.d p.v0 p.v1)

end KronAction

section Bimod

abbrev Bimod : Type u := Quad (FreeAlgebra RealU.{u} (Fin 2))

noncomputable instance instRightModule : Module (FreeAlgebra RealU.{u} (Fin 2))ᵐᵒᵖ Bimod.{u} where
  smul r m := ⟨m.u0 * r.unop, m.u1 * r.unop, m.v0 * r.unop, m.v1 * r.unop⟩
  one_smul _ := ext (mul_one _) (mul_one _) (mul_one _) (mul_one _)
  mul_smul _ _ _ := ext (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm
    (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm
  smul_zero _ := ext (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _)
  smul_add _ _ _ := ext (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _) (add_mul _ _ _)
  add_smul _ _ _ := ext (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _) (mul_add _ _ _)
  zero_smul _ := ext (mul_zero _) (mul_zero _) (mul_zero _) (mul_zero _)

instance instSMulComm : SMulCommClass Kron3U.{u} (FreeAlgebra RealU.{u} (Fin 2))ᵐᵒᵖ Bimod.{u} where
  smul_comm g r m := by
    have hr : ∀ (s : ℝ) (a : FreeAlgebra RealU.{u} (Fin 2)),
        rsmul s (a * r.unop) = rsmul s a * r.unop :=
      fun s a => (smul_mul_assoc (RealU.up s : RealU.{u}) a r.unop).symm
    have hRe : ∀ (z : ℂ) (s0 s1 : FreeAlgebra RealU.{u} (Fin 2)),
        cRe z (s0 * r.unop) (s1 * r.unop) = cRe z s0 s1 * r.unop := by
      intro z s0 s1; simp only [cRe, sub_mul, hr]
    have hIm : ∀ (z : ℂ) (s0 s1 : FreeAlgebra RealU.{u} (Fin 2)),
        cIm z (s0 * r.unop) (s1 * r.unop) = cIm z s0 s1 * r.unop := by
      intro z s0 s1; simp only [cIm, add_mul, hr]
    have hmul : ∀ a b : FreeAlgebra RealU.{u} (Fin 2), a • (b * r.unop) = (a • b) * r.unop :=
      fun a b => (mul_assoc a b r.unop).symm
    exact ext
      (by
        show (kronSmul g (r • m)).u0 = (kronSmul g m).u0 * r.unop
        change cRe g.down.a (m.u0 * r.unop) (m.u1 * r.unop) +
            cRe g.down.b0 (m.v0 * r.unop) (m.v1 * r.unop) +
            cRe g.down.b1 (genX • (m.v0 * r.unop)) (genX • (m.v1 * r.unop)) +
            cRe g.down.b2 (genY • (m.v0 * r.unop)) (genY • (m.v1 * r.unop)) = _
        simp only [kronSmul, hmul, hRe, add_mul])
      (by
        show (kronSmul g (r • m)).u1 = (kronSmul g m).u1 * r.unop
        change cIm g.down.a (m.u0 * r.unop) (m.u1 * r.unop) +
            cIm g.down.b0 (m.v0 * r.unop) (m.v1 * r.unop) +
            cIm g.down.b1 (genX • (m.v0 * r.unop)) (genX • (m.v1 * r.unop)) +
            cIm g.down.b2 (genY • (m.v0 * r.unop)) (genY • (m.v1 * r.unop)) = _
        simp only [kronSmul, hmul, hIm, add_mul])
      (hRe g.down.d m.v0 m.v1)
      (hIm g.down.d m.v0 m.v1)

lemma central_smul (c : RealU.{u}) (m : Bimod.{u}) :
    c • m = MulOpposite.op (algebraMap RealU.{u} (FreeAlgebra RealU.{u} (Fin 2)) c) • m := by
  have hc : ∀ a : FreeAlgebra RealU.{u} (Fin 2),
      c • a = a * algebraMap RealU.{u} (FreeAlgebra RealU.{u} (Fin 2)) c := fun a => by
    rw [Algebra.smul_def, Algebra.commutes]
  exact ext (hc m.u0) (hc m.u1) (hc m.v0) (hc m.v1)

/-- Explicit `Fin 4` right `FreeR`-basis of `Bimod`. -/
noncomputable def bimodBasis :
    Module.Basis (Fin 4) (FreeAlgebra RealU.{u} (Fin 2))ᵐᵒᵖ Bimod.{u} := by
  let eFun : Bimod.{u} ≃ₗ[(FreeAlgebra RealU.{u} (Fin 2))ᵐᵒᵖ]
      (Fin 4 → (FreeAlgebra RealU.{u} (Fin 2))ᵐᵒᵖ) :=
    { toFun := fun m i =>
        match i with
        | ⟨0, _⟩ => MulOpposite.op m.u0
        | ⟨1, _⟩ => MulOpposite.op m.u1
        | ⟨2, _⟩ => MulOpposite.op m.v0
        | ⟨3, _⟩ => MulOpposite.op m.v1
      invFun := fun f =>
        ⟨(f 0).unop, (f 1).unop, (f 2).unop, (f 3).unop⟩
      left_inv := fun _ => ext rfl rfl rfl rfl
      right_inv := fun f => funext fun i => by fin_cases i <;> rfl
      map_add' := fun _ _ => funext fun i => by fin_cases i <;> rfl
      map_smul' := fun _ _ => funext fun i => by fin_cases i <;> rfl }
  exact Module.Basis.ofRepr
    (eFun.trans (Finsupp.linearEquivFunOnFinite
      (FreeAlgebra RealU.{u} (Fin 2))ᵐᵒᵖ (FreeAlgebra RealU.{u} (Fin 2))ᵐᵒᵖ (Fin 4)).symm)

/-- Left `Kron3U.{u}`-linear identification `Bimod ⊗_{FreeR} V ≃ₗ[Kron3U.{u}] Quad V`. -/
noncomputable def bimodTensorEquiv (V : Type u) [AddCommGroup V] [Module RealU.{u} V]
    [Module (FreeAlgebra RealU.{u} (Fin 2)) V]
    [IsScalarTower RealU.{u} (FreeAlgebra RealU.{u} (Fin 2)) V] :
    BimodTensor RealU.{u} Kron3U.{u} Bimod.{u} V ≃ₗ[Kron3U.{u}] Quad V := by
  let bil : Bimod.{u} →ₗ[RealU.{u}] V →ₗ[RealU.{u}] Quad V :=
    { toFun := fun m =>
        { toFun := fun v => ⟨m.u0 • v, m.u1 • v, m.v0 • v, m.v1 • v⟩
          map_add' := fun _ _ =>
            ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
          map_smul' := fun c v => ext (csmul_fgen c m.u0 v) (csmul_fgen c m.u1 v)
            (csmul_fgen c m.v0 v) (csmul_fgen c m.v1 v) }
      map_add' := fun _ _ => LinearMap.ext fun _ =>
        ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
      map_smul' := fun c m => LinearMap.ext fun v =>
        ext (smul_assoc c m.u0 v) (smul_assoc c m.u1 v)
          (smul_assoc c m.v0 v) (smul_assoc c m.v1 v) }
  let liftK : TensorProduct RealU.{u} Bimod.{u} V →ₗ[RealU.{u}] Quad V := TensorProduct.lift bil
  have hRe_act : ∀ (z : ℂ) (s0 s1 : FreeAlgebra RealU.{u} (Fin 2)) (v : V),
      cRe z s0 s1 • v = cRe z (s0 • v) (s1 • v) := fun z s0 s1 v => by
    simp only [cRe, sub_smul, rsmul, smul_assoc]
  have hIm_act : ∀ (z : ℂ) (s0 s1 : FreeAlgebra RealU.{u} (Fin 2)) (v : V),
      cIm z s0 s1 • v = cIm z (s0 • v) (s1 • v) := fun z s0 s1 v => by
    simp only [cIm, add_smul, rsmul, smul_assoc]
  let liftA : TensorProduct RealU.{u} Bimod.{u} V →ₗ[Kron3U.{u}] Quad V :=
    { toFun := liftK
      map_add' := liftK.map_add
      map_smul' := fun g t => by
        refine TensorProduct.induction_on t (by simp) (fun m v => ?_) (fun s₁ s₂ h₁ h₂ => by
          simp [smul_add, map_add, h₁, h₂])
        change ⟨(kronSmul g m).u0 • v, (kronSmul g m).u1 • v,
            (kronSmul g m).v0 • v, (kronSmul g m).v1 • v⟩ =
          kronSmul g ⟨m.u0 • v, m.u1 • v, m.v0 • v, m.v1 • v⟩
        have hmulv : ∀ a b : FreeAlgebra RealU.{u} (Fin 2), (a • b) • v = a • (b • v) :=
          fun a b => mul_smul a b v
        exact ext
          (by simp only [kronSmul, add_smul, hRe_act, hmulv])
          (by simp only [kronSmul, add_smul, hIm_act, hmulv])
          (hRe_act g.down.d m.v0 m.v1 v)
          (hIm_act g.down.d m.v0 m.v1 v) }
  have hker : balancingSubmodule RealU.{u} Kron3U.{u} Bimod.{u} V ≤ LinearMap.ker liftA := by
    rw [balancingSubmodule, Submodule.span_le]
    rintro _ ⟨m, r, v, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact ext (mul_smul m.u0 r v) (mul_smul m.u1 r v) (mul_smul m.v0 r v) (mul_smul m.v1 r v)
  let fwd : BimodTensor RealU.{u} Kron3U.{u} Bimod.{u} V →ₗ[Kron3U.{u}] Quad V :=
    Submodule.liftQ (balancingSubmodule RealU.{u} Kron3U.{u} Bimod.{u} V) liftA hker
  let mkQ := Submodule.mkQ (balancingSubmodule RealU.{u} Kron3U.{u} Bimod.{u} V)
  let e0 : Bimod.{u} := ⟨1, 0, 0, 0⟩
  let e1 : Bimod.{u} := ⟨0, 1, 0, 0⟩
  let e2 : Bimod.{u} := ⟨0, 0, 1, 0⟩
  let e3 : Bimod.{u} := ⟨0, 0, 0, 1⟩
  let inv : Quad V → BimodTensor RealU.{u} Kron3U.{u} Bimod.{u} V := fun q =>
    mkQ (e0 ⊗ₜ[RealU.{u}] q.u0) + mkQ (e1 ⊗ₜ[RealU.{u}] q.u1) +
      mkQ (e2 ⊗ₜ[RealU.{u}] q.v0) + mkQ (e3 ⊗ₜ[RealU.{u}] q.v1)
  have hbal : ∀ (m : Bimod.{u}) (r : FreeAlgebra RealU.{u} (Fin 2)) (v : V),
      mkQ (m ⊗ₜ[RealU.{u}] (r • v)) = mkQ ((MulOpposite.op r • m) ⊗ₜ[RealU.{u}] v) := by
    intro m r v
    symm
    rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨m, r, v, rfl⟩)
  have hri : Function.RightInverse inv fwd := fun q => by
    have hfwd_mk : ∀ (m : Bimod.{u}) (v : V),
        fwd (mkQ (m ⊗ₜ[RealU.{u}] v)) = ⟨m.u0 • v, m.u1 • v, m.v0 • v, m.v1 • v⟩ :=
      fun _ _ => rfl
    simp only [inv, map_add, hfwd_mk]
    exact ext (by simp [e0, e1, e2, e3]) (by simp [e0, e1, e2, e3])
      (by simp [e0, e1, e2, e3]) (by simp [e0, e1, e2, e3])
  have hli : Function.LeftInverse inv fwd := fun x => by
    refine Submodule.Quotient.induction_on _ x fun t => ?_
    refine TensorProduct.induction_on t ?_ (fun m v => ?_) (fun s₁ s₂ h₁ h₂ => ?_)
    · simp [inv, fwd, mkQ]
    · change inv ⟨m.u0 • v, m.u1 • v, m.v0 • v, m.v1 • v⟩ = mkQ (m ⊗ₜ[RealU.{u}] v)
      simp only [inv, hbal]
      rw [← map_add, ← map_add, ← map_add,
        ← TensorProduct.add_tmul, ← TensorProduct.add_tmul, ← TensorProduct.add_tmul]
      have hm_eq :
          MulOpposite.op m.u0 • e0 + MulOpposite.op m.u1 • e1 +
            MulOpposite.op m.v0 • e2 + MulOpposite.op m.v1 • e3 = m :=
        ext (by show 1 * m.u0 + 0 * m.u1 + 0 * m.v0 + 0 * m.v1 = m.u0; simp)
          (by show 0 * m.u0 + 1 * m.u1 + 0 * m.v0 + 0 * m.v1 = m.u1; simp)
          (by show 0 * m.u0 + 0 * m.u1 + 1 * m.v0 + 0 * m.v1 = m.v0; simp)
          (by show 0 * m.u0 + 0 * m.u1 + 0 * m.v0 + 1 * m.v1 = m.v1; simp)
      rw [hm_eq]
    · have hadd : ∀ a b : Quad V, inv (a + b) = inv a + inv b := fun a b => by
        simp only [inv, add_u0, add_u1, add_v0, add_v1, TensorProduct.tmul_add, map_add]; abel
      have hmk_add : fwd (Submodule.Quotient.mk (s₁ + s₂)) =
          fwd (Submodule.Quotient.mk s₁) + fwd (Submodule.Quotient.mk s₂) := by
        rw [Submodule.Quotient.mk_add, map_add]
      rw [hmk_add, hadd, h₁, h₂, Submodule.Quotient.mk_add]
  exact LinearEquiv.ofBijective fwd ⟨hli.injective, hri.surjective⟩

lemma finiteReal_of_realU (upHom : ℝ →+* RealU.{u}) (Y : Type u) [AddCommGroup Y]
    [Module RealU.{u} Y] [hY : Module.Finite RealU.{u} Y]
    (mYR : Module ℝ Y) (hsm : ∀ (r : ℝ) (y : Y), @SMul.smul ℝ Y mYR.toSMul r y = upHom r • y)
    (hup : ∀ c : RealU.{u}, upHom c.down = c) :
    @Module.Finite ℝ Y _ _ mYR := by
  obtain ⟨⟨s, hs⟩⟩ := hY
  refine ⟨⟨s, eq_top_iff.mpr fun y _ => ?_⟩⟩
  have hy : y ∈ Submodule.span RealU.{u} (s : Set Y) := hs ▸ Submodule.mem_top
  let S : @Submodule ℝ Y _ _ mYR := @Submodule.span ℝ Y _ _ mYR (s : Set Y)
  refine Submodule.span_induction (p := fun z _ => z ∈ S)
    (fun x hx => @Submodule.subset_span ℝ Y _ _ mYR (s : Set Y) x hx) S.zero_mem
    (fun _ _ _ _ hx hy => S.add_mem hx hy) (fun c z _ hz => ?_) hy
  have hcz : c • z = @SMul.smul ℝ Y mYR.toSMul c.down z := by rw [hsm, hup]
  rw [hcz]; exact S.smul_mem c.down hz

lemma kron3U_isDrozdWild : IsDrozdWild RealU.{u} Kron3U.{u} := by
  refine ⟨Bimod.{u}, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, central_smul,
    Module.Finite.of_basis bimodBasis.{u}, Module.Free.of_basis bimodBasis.{u}, ?_⟩
  intro V _ _ _ _ hfinV W _ _ _ _ hfinW ⟨eT⟩
  let Φ : Quad V ≃ₗ[Kron3U.{u}] Quad W :=
    (bimodTensorEquiv V).symm.trans (eT.trans (bimodTensorEquiv W))
  let e22 : Kron3U.{u} := ULift.up ⟨0, 0, 0, 0, 1⟩
  let e2i : Kron3U.{u} := ULift.up ⟨0, 0, 0, 0, Complex.I⟩
  let eb0 : Kron3U.{u} := ULift.up ⟨0, 1, 0, 0, 0⟩
  let eb1 : Kron3U.{u} := ULift.up ⟨0, 0, 1, 0, 0⟩
  let eb2 : Kron3U.{u} := ULift.up ⟨0, 0, 0, 1, 0⟩
  have hsmul_def : ∀ (g : Kron3U.{u}) {Y : Type u} [AddCommGroup Y] [Module RealU.{u} Y]
      [Module (FreeAlgebra RealU.{u} (Fin 2)) Y]
      [IsScalarTower RealU.{u} (FreeAlgebra RealU.{u} (Fin 2)) Y] (q : Quad Y),
      g • q = kronSmul g q := fun _ {_} _ _ _ _ _ => rfl
  have hΦ_v_u : ∀ v0 v1 : V, (Φ ⟨0, 0, v0, v1⟩).u0 = 0 ∧ (Φ ⟨0, 0, v0, v1⟩).u1 = 0 := by
    intro v0 v1
    have hfix : e22 • (⟨0, 0, v0, v1⟩ : Quad V) = ⟨0, 0, v0, v1⟩ :=
      ext (by simp [hsmul_def, kronSmul, e22, cRe_zero])
        (by simp [hsmul_def, kronSmul, e22, cIm_zero])
        (cRe_one v0 v1) (cIm_one v0 v1)
    have h := Φ.map_smul e22 ⟨0, 0, v0, v1⟩
    rw [hfix] at h
    exact ⟨(by simpa [hsmul_def, kronSmul, e22, cRe_zero] using congrArg Quad.u0 h),
      (by simpa [hsmul_def, kronSmul, e22, cIm_zero] using congrArg Quad.u1 h)⟩
  let Pfun : V → W := fun v => (Φ ⟨0, 0, v, 0⟩).v0
  let Qfun : V → W := fun v => (Φ ⟨0, 0, v, 0⟩).v1
  have hΦ_i : ∀ v : V,
      (Φ ⟨0, 0, 0, v⟩).v0 = -Qfun v ∧ (Φ ⟨0, 0, 0, v⟩).v1 = Pfun v := by
    intro v
    have hact : e2i • (⟨0, 0, v, 0⟩ : Quad V) = ⟨0, 0, 0, v⟩ :=
      ext (by simp [hsmul_def, kronSmul, e2i, cRe_zero])
        (by simp [hsmul_def, kronSmul, e2i, cIm_zero])
        (by simp [hsmul_def, kronSmul, e2i, cRe, zero_rsmul, rsmul_zero])
        (by simp [hsmul_def, kronSmul, e2i, cIm, one_rsmul, rsmul_zero])
    have h := Φ.map_smul e2i ⟨0, 0, v, 0⟩
    rw [hact] at h
    exact ⟨by simpa [hsmul_def, kronSmul, e2i, cRe, zero_rsmul, one_rsmul, Qfun] using
        congrArg Quad.v0 h,
      by simpa [hsmul_def, kronSmul, e2i, cIm, zero_rsmul, one_rsmul, Pfun] using
        congrArg Quad.v1 h⟩
  have hΦ_pair : ∀ v0 v1 : V,
      Φ ⟨0, 0, v0, v1⟩ = ⟨0, 0, Pfun v0 - Qfun v1, Qfun v0 + Pfun v1⟩ := by
    intro v0 v1
    have hsplit : (⟨0, 0, v0, v1⟩ : Quad V) = ⟨0, 0, v0, 0⟩ + ⟨0, 0, 0, v1⟩ :=
      ext (by simp) (by simp) (by simp) (by simp)
    refine ext (hΦ_v_u v0 v1).1 (hΦ_v_u v0 v1).2 ?_ ?_
    · rw [hsplit, map_add, add_v0, (hΦ_i v1).1, sub_eq_add_neg]
    · rw [hsplit, map_add, add_v1, (hΦ_i v1).2]
  have hΦ_eb0 : ∀ v : V, Φ ⟨v, 0, 0, 0⟩ = ⟨Pfun v, Qfun v, 0, 0⟩ := by
    intro v
    have hact : eb0 • (⟨0, 0, v, 0⟩ : Quad V) = ⟨v, 0, 0, 0⟩ :=
      ext (by simp [hsmul_def, kronSmul, eb0, cRe_zero, cRe_one])
        (by simp [hsmul_def, kronSmul, eb0, cIm_zero, cIm_one])
        (cRe_zero v 0) (cIm_zero v 0)
    have h := Φ.map_smul eb0 ⟨0, 0, v, 0⟩
    rw [hact, hΦ_pair v 0] at h
    have hP0 : Pfun 0 = 0 := congrArg Quad.v0 Φ.map_zero
    have hQ0 : Qfun 0 = 0 := congrArg Quad.v1 Φ.map_zero
    simpa [hsmul_def, kronSmul, eb0, cRe_zero, cIm_zero, cRe_one, cIm_one, hP0, hQ0] using h
  have hX_comm : ∀ v : V,
      Pfun (genX • v) = genX • Pfun v ∧ Qfun (genX • v) = genX • Qfun v := by
    intro v
    have hact : eb1 • (⟨0, 0, v, 0⟩ : Quad V) = ⟨genX • v, 0, 0, 0⟩ :=
      ext (by simp [hsmul_def, kronSmul, eb1, cRe_zero, cRe_one, smul_zero])
        (by simp [hsmul_def, kronSmul, eb1, cIm_zero, cIm_one, smul_zero])
        (cRe_zero v 0) (cIm_zero v 0)
    have h := Φ.map_smul eb1 ⟨0, 0, v, 0⟩
    rw [hact, hΦ_eb0 (genX • v), hΦ_pair v 0] at h
    have hP0 : Pfun 0 = 0 := congrArg Quad.v0 Φ.map_zero
    have hQ0 : Qfun 0 = 0 := congrArg Quad.v1 Φ.map_zero
    exact ⟨by simpa [hsmul_def, kronSmul, eb1, cRe_zero, cRe_one, hP0, hQ0] using
        congrArg Quad.u0 h,
      by simpa [hsmul_def, kronSmul, eb1, cIm_zero, cIm_one, hP0, hQ0] using
        congrArg Quad.u1 h⟩
  have hY_comm : ∀ v : V,
      Pfun (genY • v) = genY • Pfun v ∧ Qfun (genY • v) = genY • Qfun v := by
    intro v
    have hact : eb2 • (⟨0, 0, v, 0⟩ : Quad V) = ⟨genY • v, 0, 0, 0⟩ :=
      ext (by simp [hsmul_def, kronSmul, eb2, cRe_zero, cRe_one, smul_zero])
        (by simp [hsmul_def, kronSmul, eb2, cIm_zero, cIm_one, smul_zero])
        (cRe_zero v 0) (cIm_zero v 0)
    have h := Φ.map_smul eb2 ⟨0, 0, v, 0⟩
    rw [hact, hΦ_eb0 (genY • v), hΦ_pair v 0] at h
    have hP0 : Pfun 0 = 0 := congrArg Quad.v0 Φ.map_zero
    have hQ0 : Qfun 0 = 0 := congrArg Quad.v1 Φ.map_zero
    exact ⟨by simpa [hsmul_def, kronSmul, eb2, cRe_zero, cRe_one, hP0, hQ0] using
        congrArg Quad.u0 h,
      by simpa [hsmul_def, kronSmul, eb2, cIm_zero, cIm_one, hP0, hQ0] using
        congrArg Quad.u1 h⟩
  have hP_add : ∀ a b : V, Pfun (a + b) = Pfun a + Pfun b := fun a b => by
    have h : (⟨0, 0, a + b, 0⟩ : Quad V) = ⟨0, 0, a, 0⟩ + ⟨0, 0, b, 0⟩ :=
      ext (by simp) (by simp) rfl (by simp)
    simp [Pfun, h]
  have hQ_add : ∀ a b : V, Qfun (a + b) = Qfun a + Qfun b := fun a b => by
    have h : (⟨0, 0, a + b, 0⟩ : Quad V) = ⟨0, 0, a, 0⟩ + ⟨0, 0, b, 0⟩ :=
      ext (by simp) (by simp) rfl (by simp)
    simp [Qfun, h]
  have hPQ_smul : ∀ (c : RealU.{u}) (v : V),
      Pfun (c • v) = c • Pfun v ∧ Qfun (c • v) = c • Qfun v := by
    intro c v
    have h := Φ.map_smul (algebraMap RealU.{u} Kron3U.{u} c) ⟨0, 0, v, 0⟩
    rw [algebraMap_smul, algebraMap_smul] at h
    have hc0 : (c • (⟨0, 0, v, 0⟩ : Quad V)) = ⟨0, 0, c • v, 0⟩ :=
      ext (smul_zero c) (smul_zero c) rfl (smul_zero c)
    rw [hc0] at h
    exact ⟨congrArg Quad.v0 h, congrArg Quad.v1 h⟩
  have hPQ_freeR : ∀ (r : FreeAlgebra RealU.{u} (Fin 2)) (v : V),
      Pfun (r • v) = r • Pfun v ∧ Qfun (r • v) = r • Qfun v := by
    intro r
    refine FreeAlgebra.induction RealU.{u} (Fin 2)
      (fun c v => by
        have halg : ∀ {Y : Type u} [AddCommGroup Y] [Module RealU.{u} Y]
            [Module (FreeAlgebra RealU.{u} (Fin 2)) Y]
            [IsScalarTower RealU.{u} (FreeAlgebra RealU.{u} (Fin 2)) Y] (y : Y),
            (algebraMap RealU.{u} (FreeAlgebra RealU.{u} (Fin 2)) c) • y = c • y := fun y => by
          rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
        rw [halg, halg, halg]
        exact hPQ_smul c v)
      (fun i v => by
        fin_cases i
        · exact hX_comm v
        · exact hY_comm v)
      (fun _ _ h₁ h₂ v =>
        ⟨by rw [mul_smul, (h₁ _).1, (h₂ v).1, mul_smul],
         by rw [mul_smul, (h₁ _).2, (h₂ v).2, mul_smul]⟩)
      (fun _ _ h₁ h₂ v =>
        ⟨by rw [add_smul, hP_add, (h₁ v).1, (h₂ v).1, add_smul],
         by rw [add_smul, hQ_add, (h₁ v).2, (h₂ v).2, add_smul]⟩)
      r
  have hbij : Function.Bijective
      (fun p : V × V => (Pfun p.1 - Qfun p.2, Qfun p.1 + Pfun p.2)) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a0, a1⟩ ⟨b0, b1⟩ heq
      have hΦeq : Φ ⟨0, 0, a0, a1⟩ = Φ ⟨0, 0, b0, b1⟩ := by
        rw [hΦ_pair, hΦ_pair, (Prod.mk.inj heq).1, (Prod.mk.inj heq).2]
      have hinj := Φ.injective hΦeq
      exact Prod.ext (congrArg Quad.v0 hinj) (congrArg Quad.v1 hinj)
    · rintro ⟨w0, w1⟩
      let q : Quad V := Φ.symm ⟨0, 0, w0, w1⟩
      have hfix : e22 • (⟨0, 0, w0, w1⟩ : Quad W) = ⟨0, 0, w0, w1⟩ :=
        ext (by simp [hsmul_def, kronSmul, e22, cRe_zero])
          (by simp [hsmul_def, kronSmul, e22, cIm_zero])
          (cRe_one w0 w1) (cIm_one w0 w1)
      have hq : e22 • q = q := by
        simp only [q, ← Φ.symm.map_smul, hfix]
      have hq_eq : q = ⟨0, 0, q.v0, q.v1⟩ := by
        have h0 : q.u0 = 0 := by
          simpa [hsmul_def, kronSmul, e22, cRe_zero] using (congrArg Quad.u0 hq).symm
        have h1 : q.u1 = 0 := by
          simpa [hsmul_def, kronSmul, e22, cIm_zero] using (congrArg Quad.u1 hq).symm
        exact ext h0 h1 rfl rfl
      have happ : Φ ⟨0, 0, q.v0, q.v1⟩ = ⟨0, 0, w0, w1⟩ := by
        rw [← hq_eq]; exact Φ.apply_symm_apply _
      rw [hΦ_pair] at happ
      exact ⟨(q.v0, q.v1), Prod.ext (congrArg Quad.v0 happ) (congrArg Quad.v1 happ)⟩
  -- Equip V and W with their ℝ-module structures via RealU.up
  let upHom : ℝ →+* RealU.{u} :=
    { toFun := RealU.up
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let mVR : Module ℝ V := Module.compHom V upHom
  let mWR : Module ℝ W := Module.compHom W upHom
  have hfinVR : @Module.Finite ℝ V _ _ mVR :=
    finiteReal_of_realU upHom V mVR (fun _ _ => rfl) (fun _ => rfl)
  have hfinWR : @Module.Finite ℝ W _ _ mWR :=
    finiteReal_of_realU upHom W mWR (fun _ _ => rfl) (fun _ => rfl)
  let PR : @LinearMap ℝ ℝ _ _ (RingHom.id ℝ) V W _ _ mVR mWR :=
    { toFun := Pfun
      map_add' := hP_add
      map_smul' := fun r v => (hPQ_smul (RealU.up r) v).1 }
  let QR : @LinearMap ℝ ℝ _ _ (RingHom.id ℝ) V W _ _ mVR mWR :=
    { toFun := Qfun
      map_add' := hQ_add
      map_smul' := fun r v => (hPQ_smul (RealU.up r) v).2 }
  obtain ⟨t, ht_bij⟩ :=
    @exists_real_bijective_of_complexified.{u} V W _ mVR hfinVR _ mWR hfinWR PR QR hbij
  let fFree : V →ₗ[FreeAlgebra RealU.{u} (Fin 2)] W :=
    { toFun := fun v => Pfun v + (RealU.up t : RealU.{u}) • Qfun v
      map_add' := fun a b => by simp only [hP_add, hQ_add, smul_add]; abel
      map_smul' := fun r v => by
        change Pfun (r • v) + (RealU.up t : RealU.{u}) • Qfun (r • v) =
          r • (Pfun v + (RealU.up t : RealU.{u}) • Qfun v)
        rw [(hPQ_freeR r v).1, (hPQ_freeR r v).2, smul_add, csmul_fgen (RealU.up t) r (Qfun v)] }
  exact ⟨LinearEquiv.ofBijective fFree ht_bij⟩

end Bimod
end Quad

/-! ### Part 2: `Kron3U.{u}` is not Simson-wild over `RealU.{u}` (quaternion splitting) -/

/-- The real quaternion division algebra `ℍ`, lifted to `Type u`, as a `4`-dimensional simple
left `FreeAlgebra RealU.{u} (Fin 2)`-module via `x ↦ i`, `y ↦ j`. -/
abbrev QuatU : Type u := ULift.{u} (Quaternion ℝ)

noncomputable instance instModuleRealUQuatU : Module RealU.{u} QuatU where
  smul c q := ULift.up (c.down • q.down)
  one_smul q := ULift.ext _ _ (one_smul ℝ q.down)
  mul_smul c₁ c₂ q := ULift.ext _ _ (mul_smul c₁.down c₂.down q.down)
  smul_zero c := ULift.ext _ _ (smul_zero c.down)
  smul_add c q₁ q₂ := ULift.ext _ _ (smul_add c.down q₁.down q₂.down)
  add_smul c₁ c₂ q := ULift.ext _ _ (add_smul c₁.down c₂.down q.down)
  zero_smul q := ULift.ext _ _ (zero_smul ℝ q.down)

noncomputable instance instAlgebraRealUQuatU : Algebra RealU.{u} QuatU.{u} :=
  Algebra.ofModule
    (fun c q₁ q₂ => ULift.ext _ _ (Algebra.smul_mul_assoc c.down q₁.down q₂.down))
    (fun c q₁ q₂ => ULift.ext _ _ (Algebra.mul_smul_comm c.down q₁.down q₂.down))

def quatI : Quaternion ℝ := ⟨0, 1, 0, 0⟩
def quatJ : Quaternion ℝ := ⟨0, 0, 1, 0⟩
def quatK : Quaternion ℝ := ⟨0, 0, 0, 1⟩

lemma quatI_sq : quatI * quatI = -1 :=
  add_eq_zero_iff_eq_neg.mp (Quaternion.ext _ _
    (by rw [Quaternion.re_add, Quaternion.re_mul, Quaternion.re_one, Quaternion.re_zero]
        simp [quatI])
    (by rw [Quaternion.imI_add, Quaternion.imI_mul]; simp [quatI]; rfl)
    (by rw [Quaternion.imJ_add, Quaternion.imJ_mul]; simp [quatI]; rfl)
    (by rw [Quaternion.imK_add, Quaternion.imK_mul]; simp [quatI]; rfl))
lemma quatJ_sq : quatJ * quatJ = -1 :=
  add_eq_zero_iff_eq_neg.mp (Quaternion.ext _ _
    (by rw [Quaternion.re_add, Quaternion.re_mul, Quaternion.re_one, Quaternion.re_zero]
        simp [quatJ])
    (by rw [Quaternion.imI_add, Quaternion.imI_mul]; simp [quatJ]; rfl)
    (by rw [Quaternion.imJ_add, Quaternion.imJ_mul]; simp [quatJ]; rfl)
    (by rw [Quaternion.imK_add, Quaternion.imK_mul]; simp [quatJ]; rfl))
lemma quatI_mul_quatJ : quatI * quatJ = quatK :=
  Quaternion.ext _ _
    (by rw [Quaternion.re_mul]; simp [quatI, quatJ, quatK])
    (by rw [Quaternion.imI_mul]; simp [quatI, quatJ, quatK])
    (by rw [Quaternion.imJ_mul]; simp [quatI, quatJ, quatK])
    (by rw [Quaternion.imK_mul]; simp [quatI, quatJ, quatK])
lemma quatJ_mul_quatI : quatJ * quatI = -quatK :=
  add_eq_zero_iff_eq_neg.mp (Quaternion.ext _ _
    (by rw [Quaternion.re_add, Quaternion.re_mul]; simp [quatI, quatJ, quatK]; rfl)
    (by rw [Quaternion.imI_add, Quaternion.imI_mul]; simp [quatI, quatJ, quatK]; rfl)
    (by rw [Quaternion.imJ_add, Quaternion.imJ_mul]; simp [quatI, quatJ, quatK]; rfl)
    (by rw [Quaternion.imK_add, Quaternion.imK_mul]; simp [quatI, quatJ, quatK]; rfl))

noncomputable def quatAction : FreeAlgebra RealU.{u} (Fin 2) →ₐ[RealU.{u}] QuatU.{u} :=
  FreeAlgebra.lift RealU.{u} fun i : Fin 2 =>
    if i.1 = 0 then ULift.up quatI else ULift.up quatJ

lemma quatAction_surjective : Function.Surjective quatAction.{u} := by
  intro q
  let r : FreeAlgebra RealU.{u} (Fin 2) :=
    (RealU.up q.down.re : RealU.{u}) • 1 +
      (RealU.up q.down.imI : RealU.{u}) • FreeAlgebra.ι RealU.{u} 0 +
      (RealU.up q.down.imJ : RealU.{u}) • FreeAlgebra.ι RealU.{u} 1 +
      (RealU.up q.down.imK : RealU.{u}) •
        (FreeAlgebra.ι RealU.{u} 0 * FreeAlgebra.ι RealU.{u} 1)
  refine ⟨r, ?_⟩
  have h0 : quatAction.{u} (FreeAlgebra.ι RealU.{u} 0) = ULift.up quatI := by
    simp [quatAction]
  have h1 : quatAction.{u} (FreeAlgebra.ι RealU.{u} 1) = ULift.up quatJ := by
    simp [quatAction]
  have h01 : ULift.up quatI * (ULift.up quatJ : QuatU.{u}) = ULift.up quatK :=
    ULift.ext _ _ quatI_mul_quatJ
  have hmap : quatAction.{u} r =
      (RealU.up q.down.re : RealU.{u}) • (1 : QuatU.{u}) +
        (RealU.up q.down.imI : RealU.{u}) • ULift.up quatI +
        (RealU.up q.down.imJ : RealU.{u}) • ULift.up quatJ +
        (RealU.up q.down.imK : RealU.{u}) • ULift.up quatK := by
    simp only [r, map_add, map_smul, map_one, map_mul, h0, h1, h01]
  rw [hmap]
  apply ULift.ext
  have hsm : ∀ (c : RealU.{u}) (z : QuatU.{u}), (c • z).down = c.down • z.down := fun _ _ => rfl
  simp only [ULift.add_down, hsm]
  refine Quaternion.ext _ _
    (by change q.down.re * 1 + q.down.imI * 0 + q.down.imJ * 0 + q.down.imK * 0 = _; ring)
    (by change q.down.re * 0 + q.down.imI * 1 + q.down.imJ * 0 + q.down.imK * 0 = _; ring)
    (by change q.down.re * 0 + q.down.imI * 0 + q.down.imJ * 1 + q.down.imK * 0 = _; ring)
    (by change q.down.re * 0 + q.down.imI * 0 + q.down.imJ * 0 + q.down.imK * 1 = _; ring)

noncomputable instance instModuleFreeQuatU : Module (FreeAlgebra RealU.{u} (Fin 2)) QuatU.{u} :=
  Module.compHom QuatU.{u} quatAction.{u}.toRingHom

instance instTowerQuatU : IsScalarTower RealU.{u} (FreeAlgebra RealU.{u} (Fin 2)) QuatU.{u} where
  smul_assoc c r q := by
    change quatAction.{u} (c • r) * q = c • (quatAction.{u} r * q)
    rw [map_smul]
    exact ULift.ext _ _ (Algebra.smul_mul_assoc c.down (quatAction.{u} r).down q.down)

instance instFiniteQuatU : Module.Finite RealU.{u} QuatU.{u} := by
  classical
  let b : Fin 4 → QuatU.{u}
    | ⟨0, _⟩ => ULift.up 1
    | ⟨1, _⟩ => ULift.up quatI
    | ⟨2, _⟩ => ULift.up quatJ
    | ⟨3, _⟩ => ULift.up quatK
  refine ⟨⟨Finset.univ.image b, eq_top_iff.mpr fun q _ => ?_⟩⟩
  have hsm : ∀ (c : RealU.{u}) (z : QuatU.{u}), (c • z).down = c.down • z.down := fun _ _ => rfl
  have hq : (RealU.up q.down.re : RealU.{u}) • b 0 + (RealU.up q.down.imI : RealU.{u}) • b 1 +
      (RealU.up q.down.imJ : RealU.{u}) • b 2 + (RealU.up q.down.imK : RealU.{u}) • b 3 = q := by
    apply ULift.ext
    simp only [b, ULift.add_down, hsm]
    refine Quaternion.ext _ _
      (by change q.down.re * 1 + q.down.imI * 0 + q.down.imJ * 0 + q.down.imK * 0 = _; ring)
      (by change q.down.re * 0 + q.down.imI * 1 + q.down.imJ * 0 + q.down.imK * 0 = _; ring)
      (by change q.down.re * 0 + q.down.imI * 0 + q.down.imJ * 1 + q.down.imK * 0 = _; ring)
      (by change q.down.re * 0 + q.down.imI * 0 + q.down.imJ * 0 + q.down.imK * 1 = _; ring)
  rw [← hq]
  have hm : ∀ i : Fin 4, ∀ c : RealU.{u},
      c • b i ∈ Submodule.span RealU.{u} (↑(Finset.univ.image b) : Set QuatU) :=
    fun i c => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.add_mem _ (hm 0 _) (hm 1 _)) (hm 2 _)) (hm 3 _)

lemma quatU_isIndecomposable : IsIndecomposable (FreeAlgebra RealU.{u} (Fin 2)) QuatU.{u} := by
  refine ⟨⟨ULift.up 1, ULift.up 0, fun h => one_ne_zero (congrArg ULift.down h)⟩, ?_⟩
  intro U W hUW
  by_cases hU : U = ⊥
  · exact Or.inl hU
  · right
    obtain ⟨v, hvU, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    have hv_down : v.down ≠ 0 := fun h => hvne (ULift.ext _ _ h)
    have hU_top : U = ⊤ := eq_top_iff.mpr fun w _ => by
      obtain ⟨r, hr⟩ := quatAction_surjective.{u} (ULift.up (w.down * v.down⁻¹))
      have hrv : r • v = w := by
        change quatAction.{u} r * v = w
        rw [hr]; apply ULift.ext
        exact inv_mul_cancel_right₀ hv_down w.down
      rw [← hrv]
      exact U.smul_mem r hvU
    have hdisj : U ⊓ W = ⊥ := hUW.inf_eq_bot
    rwa [hU_top, top_inf_eq] at hdisj

/-- Functoriality of `BimodTensor k A M -` on left `FreeAlgebra k (Fin 2)`-linear maps. -/
noncomputable def mapBimodTensor {M V W : Type u}
    [AddCommGroup M] [Module RealU.{u} M] [Module Kron3U.{u} M]
    [IsScalarTower RealU.{u} Kron3U.{u} M]
    [Module (FreeAlgebra RealU.{u} (Fin 2))ᵐᵒᵖ M]
    [SMulCommClass Kron3U.{u} (FreeAlgebra RealU.{u} (Fin 2))ᵐᵒᵖ M]
    [AddCommGroup V] [Module RealU.{u} V] [Module (FreeAlgebra RealU.{u} (Fin 2)) V]
    [IsScalarTower RealU.{u} (FreeAlgebra RealU.{u} (Fin 2)) V]
    [AddCommGroup W] [Module RealU.{u} W] [Module (FreeAlgebra RealU.{u} (Fin 2)) W]
    [IsScalarTower RealU.{u} (FreeAlgebra RealU.{u} (Fin 2)) W]
    (φ : V →ₗ[FreeAlgebra RealU.{u} (Fin 2)] W) :
    BimodTensor RealU.{u} Kron3U.{u} M V →ₗ[Kron3U.{u}] BimodTensor RealU.{u} Kron3U.{u} M W := by
  let φK : V →ₗ[RealU.{u}] W :=
    { toFun := φ
      map_add' := φ.map_add
      map_smul' := fun c v => by
        have hv : c • v = (algebraMap RealU.{u} (FreeAlgebra RealU.{u} (Fin 2)) c) • v := by
          rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
        have hw : c • φ v = (algebraMap RealU.{u} (FreeAlgebra RealU.{u} (Fin 2)) c) • φ v := by
          rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
        rw [hv, φ.map_smul, ← hw]; rfl }
  let mkW := Submodule.mkQ (balancingSubmodule RealU.{u} Kron3U.{u} M W)
  let tmap : TensorProduct RealU.{u} M V →ₗ[RealU.{u}] TensorProduct RealU.{u} M W :=
    LinearMap.lTensor M φK
  let tmapA : TensorProduct RealU.{u} M V →ₗ[Kron3U.{u}] BimodTensor RealU.{u} Kron3U.{u} M W :=
    { toFun := fun t => mkW (tmap t)
      map_add' := fun a b => by simp [map_add]
      map_smul' := fun g t => by
        refine TensorProduct.induction_on t (by simp) (fun m v => rfl)
          (fun a b ha hb => by simp [smul_add, map_add, ha, hb]) }
  refine Submodule.liftQ (balancingSubmodule RealU.{u} Kron3U.{u} M V) tmapA ?_
  rw [balancingSubmodule, Submodule.span_le]
  rintro _ ⟨m, r, v, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
  change mkW ((MulOpposite.op r • m) ⊗ₜ[RealU.{u}] φ v) - mkW (m ⊗ₜ[RealU.{u}] φ (r • v)) = 0
  rw [φ.map_smul, ← map_sub]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ⟨m, r, φ v, rfl⟩)

lemma mapBimodTensor_tmul {M V W : Type u}
    [AddCommGroup M] [Module RealU.{u} M] [Module Kron3U.{u} M]
    [IsScalarTower RealU.{u} Kron3U.{u} M]
    [Module (FreeAlgebra RealU.{u} (Fin 2))ᵐᵒᵖ M]
    [SMulCommClass Kron3U.{u} (FreeAlgebra RealU.{u} (Fin 2))ᵐᵒᵖ M]
    [AddCommGroup V] [Module RealU.{u} V] [Module (FreeAlgebra RealU.{u} (Fin 2)) V]
    [IsScalarTower RealU.{u} (FreeAlgebra RealU.{u} (Fin 2)) V]
    [AddCommGroup W] [Module RealU.{u} W] [Module (FreeAlgebra RealU.{u} (Fin 2)) W]
    [IsScalarTower RealU.{u} (FreeAlgebra RealU.{u} (Fin 2)) W]
    (φ : V →ₗ[FreeAlgebra RealU.{u} (Fin 2)] W) (m : M) (v : V) :
    mapBimodTensor φ (Submodule.Quotient.mk (m ⊗ₜ[RealU.{u}] v)) =
      Submodule.Quotient.mk (m ⊗ₜ[RealU.{u}] φ v) := rfl

/-- The zero module in `Type u`, witnessing nontriviality of `M ⊗_{k⟨x, y⟩} QuatU`. -/
abbrev ZeroU : Type u := ULift.{u} PUnit

instance : AddCommGroup ZeroU.{u} where
  add _ _ := ⟨PUnit.unit⟩
  add_assoc _ _ _ := rfl
  zero := ⟨PUnit.unit⟩
  zero_add _ := rfl
  add_zero _ := rfl
  neg _ := ⟨PUnit.unit⟩
  neg_add_cancel _ := rfl
  add_comm _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module RealU.{u} ZeroU.{u} where
  smul _ _ := ⟨PUnit.unit⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

instance : Module (FreeAlgebra RealU.{u} (Fin 2)) ZeroU.{u} where
  smul _ _ := ⟨PUnit.unit⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

instance : IsScalarTower RealU.{u} (FreeAlgebra RealU.{u} (Fin 2)) ZeroU.{u} :=
  ⟨fun _ _ _ => rfl⟩

instance : Module.Finite RealU.{u} ZeroU.{u} :=
  ⟨⟨∅, eq_top_iff.mpr fun z _ => by
    have hz : z = 0 := rfl
    rw [hz]; exact Submodule.zero_mem _⟩⟩

lemma not_reflects_and_preserves (M : Type u)
    [AddCommGroup M] [Module RealU.{u} M] [Module Kron3U.{u} M]
    [IsScalarTower RealU.{u} Kron3U.{u} M]
    [Module (FreeAlgebra RealU.{u} (Fin 2))ᵐᵒᵖ M]
    [SMulCommClass Kron3U.{u} (FreeAlgebra RealU.{u} (Fin 2))ᵐᵒᵖ M]
    (hrefl : ReflectsIsoClasses RealU.{u} Kron3U.{u} M)
    (hpres : PreservesIndecomposability RealU.{u} Kron3U.{u} M) : False := by
  let X := BimodTensor RealU.{u} Kron3U.{u} M QuatU.{u}
  have hX_nontriv : Nontrivial X := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have hZ_sub : Subsingleton (BimodTensor RealU.{u} Kron3U.{u} M ZeroU.{u}) := by
      refine Subsingleton.intro fun a b => ?_
      have h0 : ∀ y : BimodTensor RealU.{u} Kron3U.{u} M ZeroU.{u}, y = 0 := fun y =>
        Submodule.Quotient.induction_on _ y fun t =>
          TensorProduct.induction_on t rfl
            (fun _ z => by
              have hz : z = 0 := rfl
              simp [hz])
            (fun u v hu hv => by rw [Submodule.Quotient.mk_add, hu, hv, add_zero])
      rw [h0 a, h0 b]
    let e0 : X ≃ₗ[Kron3U.{u}] BimodTensor RealU.{u} Kron3U.{u} M ZeroU.{u} :=
      { toFun := fun _ => 0
        invFun := fun _ => 0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _
        map_add' := fun _ _ => (add_zero 0).symm
        map_smul' := fun g _ => (smul_zero g).symm }
    obtain ⟨eQZ⟩ := hrefl QuatU.{u} ZeroU.{u} ⟨e0⟩
    have h10 : (ULift.up 1 : QuatU.{u}) = ULift.up 0 :=
      eQZ.injective (Subsingleton.elim _ _)
    exact one_ne_zero (congrArg ULift.down h10)
  -- Right multiplication by i and j in ℍ give anticommuting FreeR-endomorphisms of QuatU.
  let φI : QuatU.{u} →ₗ[FreeAlgebra RealU.{u} (Fin 2)] QuatU.{u} :=
    { toFun := fun q => ULift.up (q.down * quatI)
      map_add' := fun a b => ULift.ext _ _ (add_mul a.down b.down quatI)
      map_smul' := fun r q => ULift.ext _ _ (mul_assoc (quatAction.{u} r).down q.down quatI) }
  let φJ : QuatU.{u} →ₗ[FreeAlgebra RealU.{u} (Fin 2)] QuatU.{u} :=
    { toFun := fun q => ULift.up (q.down * quatJ)
      map_add' := fun a b => ULift.ext _ _ (add_mul a.down b.down quatJ)
      map_smul' := fun r q => ULift.ext _ _ (mul_assoc (quatAction.{u} r).down q.down quatJ) }
  let FI : X →ₗ[Kron3U.{u}] X := mapBimodTensor φI
  let FJ : X →ₗ[Kron3U.{u}] X := mapBimodTensor φJ
  have hFI_sq : ∀ x : X, FI (FI x) = -x := fun x =>
    Submodule.Quotient.induction_on _ x fun t =>
      TensorProduct.induction_on t (by simp)
        (fun m q => by
          rw [mapBimodTensor_tmul, mapBimodTensor_tmul]
          have hq : φI (φI q) = -q := ULift.ext _ _ (by
            change q.down * quatI * quatI = -q.down
            rw [mul_assoc, quatI_sq, ]
            exact add_eq_zero_iff_eq_neg.mp
              (by calc q.down * (-1) + q.down = q.down * (-1) + q.down * 1 := by rw [mul_one]
                _ = 0 := by rw [← mul_add, neg_add_cancel, mul_zero]))
          rw [hq, TensorProduct.tmul_neg, Submodule.Quotient.mk_neg])
        (fun a b ha hb => by
          simp only [Submodule.Quotient.mk_add, map_add, ha, hb, neg_add_rev]; abel)
  have hFJ_sq : ∀ x : X, FJ (FJ x) = -x := fun x =>
    Submodule.Quotient.induction_on _ x fun t =>
      TensorProduct.induction_on t (by simp)
        (fun m q => by
          rw [mapBimodTensor_tmul, mapBimodTensor_tmul]
          have hq : φJ (φJ q) = -q := ULift.ext _ _ (by
            change q.down * quatJ * quatJ = -q.down
            rw [mul_assoc, quatJ_sq]
            exact add_eq_zero_iff_eq_neg.mp
              (by calc q.down * (-1) + q.down = q.down * (-1) + q.down * 1 := by rw [mul_one]
                _ = 0 := by rw [← mul_add, neg_add_cancel, mul_zero]))
          rw [hq, TensorProduct.tmul_neg, Submodule.Quotient.mk_neg])
        (fun a b ha hb => by
          simp only [Submodule.Quotient.mk_add, map_add, ha, hb, neg_add_rev]; abel)
  have hFIFJ : ∀ x : X, FI (FJ x) = -FJ (FI x) := fun x =>
    Submodule.Quotient.induction_on _ x fun t =>
      TensorProduct.induction_on t (by simp)
        (fun m q => by
          rw [mapBimodTensor_tmul, mapBimodTensor_tmul, mapBimodTensor_tmul, mapBimodTensor_tmul]
          have hq : φI (φJ q) = -φJ (φI q) := ULift.ext _ _ (by
            change q.down * quatJ * quatI = -(q.down * quatI * quatJ)
            rw [mul_assoc, mul_assoc, quatJ_mul_quatI, quatI_mul_quatJ]
            exact add_eq_zero_iff_eq_neg.mp (by rw [← mul_add, neg_add_cancel, mul_zero]))
          rw [hq, TensorProduct.tmul_neg, Submodule.Quotient.mk_neg])
        (fun a b ha hb => by
          simp only [Submodule.Quotient.mk_add, map_add, ha, hb, neg_add_rev]; abel)
  -- Combine FI with the central complex structure zI of Kron3U.{u} to obtain an involution T.
  let zI : Kron3U.{u} := ULift.up Kron3.centralI
  have hzI_sq : zI * zI = -1 := ULift.ext _ _ Kron3.centralI_sq
  have hzI_comm : ∀ g : Kron3U.{u}, g * zI = zI * g :=
    fun g => ULift.ext _ _ (Kron3.centralI_comm g.down).symm
  let T : X →ₗ[Kron3U.{u}] X :=
    { toFun := fun x => zI • FI x
      map_add' := fun a b => by rw [map_add, smul_add]
      map_smul' := fun g x => by
        change zI • FI (g • x) = g • (zI • FI x)
        rw [FI.map_smul, ← mul_smul, ← mul_smul, hzI_comm] }
  have hT_sq : ∀ x : X, T (T x) = x := fun x => by
    change zI • FI (zI • FI x) = x
    rw [FI.map_smul, ← mul_smul, hzI_sq, hFI_sq, neg_one_smul, neg_neg]
  have hT_FJ : ∀ x : X, T (FJ x) = -FJ (T x) := fun x => by
    change zI • FI (FJ x) = -FJ (zI • FI x)
    rw [hFIFJ, FJ.map_smul, smul_neg]
  -- Eigenspaces U₊ = ker(T - id) and U₋ = ker(T + id) split X into two nonzero summands.
  let Upos : Submodule Kron3U.{u} X := LinearMap.ker (T - LinearMap.id)
  let Uneg : Submodule Kron3U.{u} X := LinearMap.ker (T + LinearMap.id)
  let half : Kron3U.{u} := algebraMap RealU.{u} Kron3U.{u} (RealU.up (1 / 2 : ℝ))
  have hhalf_two : ∀ x : X, half • (x + x) = x := fun x => by
    have h2 : half + half = 1 := by
      rw [← map_add]
      have : (RealU.up (1 / 2 : ℝ) : RealU.{u}) + RealU.up (1 / 2 : ℝ) = 1 :=
        RealU.ext _ _ (by show (1 / 2 : ℝ) + 1 / 2 = 1; norm_num)
      rw [this, map_one]
    calc half • (x + x) = half • ((1 : Kron3U.{u}) • x + (1 : Kron3U.{u}) • x) := by rw [one_smul]
      _ = (half * (1 + 1)) • x := by rw [← add_smul, mul_smul]
      _ = x := by rw [mul_add, mul_one, h2, one_smul]
  have hmem_pos : ∀ x : X, x ∈ Upos ↔ T x = x := fun x => by
    simp [Upos, LinearMap.mem_ker, sub_eq_zero]
  have hmem_neg : ∀ x : X, x ∈ Uneg ↔ T x = -x := fun x => by
    simp [Uneg, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]
  have hcompl : IsCompl Upos Uneg := by
    refine ⟨Submodule.disjoint_def.mpr fun x hxp hxn => ?_,
      codisjoint_iff.mpr (eq_top_iff.mpr fun x _ => ?_)⟩
    · have h1 : T x = x := (hmem_pos x).mp hxp
      have h2 : T x = -x := (hmem_neg x).mp hxn
      have hxx : x + x = 0 := by
        calc x + x = x + T x := by rw [h1]
          _ = x + -x := by rw [h2]
          _ = 0 := add_neg_cancel x
      rw [← hhalf_two x, hxx, smul_zero]
    · let xp : X := half • (x + T x)
      let xn : X := half • (x - T x)
      have hxp : xp ∈ Upos := (hmem_pos xp).mpr (by
        simp only [xp, map_smul, map_add, hT_sq, add_comm])
      have hxn : xn ∈ Uneg := (hmem_neg xn).mpr (by
        simp only [xn, map_smul, map_sub, hT_sq, ← smul_neg, neg_sub])
      have hsum : xp + xn = x := by
        simp only [xp, xn, ← smul_add, add_add_sub_cancel, hhalf_two]
      rw [← hsum]
      exact Submodule.add_mem_sup hxp hxn
  obtain ⟨x0, hx0⟩ := exists_ne (0 : X)
  have hboth_ne : Upos ≠ ⊥ ∧ Uneg ≠ ⊥ := by
    let xp : X := half • (x0 + T x0)
    let xn : X := half • (x0 - T x0)
    have hxp : xp ∈ Upos := (hmem_pos xp).mpr (by
      simp only [xp, map_smul, map_add, hT_sq, add_comm])
    have hxn : xn ∈ Uneg := (hmem_neg xn).mpr (by
      simp only [xn, map_smul, map_sub, hT_sq, ← smul_neg, neg_sub])
    have hsum : xp + xn = x0 := by
      simp only [xp, xn, ← smul_add, add_add_sub_cancel, hhalf_two]
    have hor : xp ≠ 0 ∨ xn ≠ 0 := by
      by_contra h
      push Not at h
      exact hx0 (by rw [← hsum, h.1, h.2, add_zero])
    rcases hor with hp | hn
    · refine ⟨fun hb => hp (by simpa [hb] using hxp), ?_⟩
      have hfj_mem : FJ xp ∈ Uneg := (hmem_neg (FJ xp)).mpr (by rw [hT_FJ, (hmem_pos xp).mp hxp])
      have hfj_ne : FJ xp ≠ 0 := fun h0 => hp (neg_eq_zero.mp (by rw [← hFJ_sq xp, h0, map_zero]))
      exact fun hb => hfj_ne (by simpa [hb] using hfj_mem)
    · refine ⟨?_, fun hb => hn (by simpa [hb] using hxn)⟩
      have hfj_mem : FJ xn ∈ Upos := (hmem_pos (FJ xn)).mpr (by
        rw [hT_FJ, (hmem_neg xn).mp hxn, map_neg, neg_neg])
      have hfj_ne : FJ xn ≠ 0 := fun h0 => hn (neg_eq_zero.mp (by rw [← hFJ_sq xn, h0, map_zero]))
      exact fun hb => hfj_ne (by simpa [hb] using hfj_mem)
  have hind := hpres QuatU.{u} quatU_isIndecomposable.{u}
  rcases hind.2 Upos Uneg hcompl with hb | hb
  · exact hboth_ne.1 hb
  · exact hboth_ne.2 hb

lemma kron3U_not_isSimsonWild : ¬ IsSimsonWild RealU.{u} Kron3U.{u} := by
  rintro ⟨M, haddM, hmodKM, hmodAM, htowM, hmodRM, hcommM, _, _, _, hrefl, hpres⟩
  exact @not_reflects_and_preserves.{u} M haddM hmodKM hmodAM htowM hmodRM hcommM hrefl hpres

theorem not_main :
    ¬ (∀ (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A],
        IsDrozdWild k A ↔ IsSimsonWild k A) := by
  intro hall
  exact kron3U_not_isSimsonWild.{u} ((hall RealU.{u} Kron3U.{u}).mp Quad.kron3U_isDrozdWild.{u})

end Mo451435

/-- Drozd's and Simson's definitions of wild representation type are not equivalent for all
finite-dimensional algebras over a field. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_451435.main) :=
  Mo451435.not_main
