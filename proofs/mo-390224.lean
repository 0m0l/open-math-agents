import OMAStatements.S_mo_390224
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Data.Rat.Init
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Ring

/-!
# Negative Resolution of MathOverflow 390224

We construct a counterexample showing that for a closed immersion `i : Y -> X` of Noetherian
schemes and an object `F` in `D^b(Y)`, a direct summand `G` of `i_*(F)` in `D^b(X)` need not be
isomorphic to `i_*(F')` for any object `F'` of `D^b(Y)` (nor even of `D(O_Y)`).

Over `k = ULift.{u} Q` (in any universe `u`), let
* `R = k[s, t] / (s^3, s^2 t, s t^2, t^3)` (6-dimensional local Artinian `k`-algebra),
* `S = k[s, t] / (s^2, t^2) = R / (s^2, t^2)` (4-dimensional local Artinian `k`-algebra),
* `X = Spec R`, `Y = Spec S`, and `i = Spec.map pi : Y -> X` for the canonical quotient
  `pi : R ->> S`.

Take `F` in `D^b(Y)` to be the sheafification of the 3-term Koszul complex on `(s, t)` over `S`
concentrated in degrees `-2, -1, 0`:
  `0 -> S --(t, -s)--> S x S --(s, t)--> S -> 0`,
whose cohomology is `H^{-2}(F) = k`, `H^{-1}(F) = k x k` (spanned by `(s, 0)` and `(0, t)`),
and `H^0(F) = k`. On `X`, both degree-`-1` cohomology classes split off via an explicit
single-step `R`-linear quasi-isomorphism `Phi : pi_*(F) -> G (+) L`, where `L` represents
`(k x k)[1]` and `G` is a bounded 4-term complex of finite `R`-modules with `H^{-2}(G) = k`,
`H^{-1}(G) = 0`, `H^0(G) = k`, and all other cohomology zero.

To prove `G` is not isomorphic in `D(O_X)` to `i_*(F')` for any complex `F'` of `O_Y`-modules,
we pass via the exact global-sections equivalence `(Spec R).Modules ~= ModuleCat R` (valid since
every element of `R` is either a unit or has cube zero) and introduce the secondary Massey/Toda
obstruction `HasZeroQ1 E`: for every cycle `e0` in `E^0` and chains `es, es2` in `E^{-1}` and
`w1, u2` in `E^{-2}` with `d(es) = s e0`, `d(es2) = s^2 e0`, `d(w1) = s es - es2`, and
`d(u2) = t es2`, the cycle `q1 = t^2 w1 + t u2` is a coboundary in `E^{-2}`. Using the calculus
of fractions in `D(ModuleCat R)`, `HasZeroQ1` is preserved under derived-category isomorphisms
whenever `H^{-1} = 0`, `t` annihilates `H^{-2}`, and `s` annihilates `H^0`; it vanishes
identically on every complex restricted from `S` (since `s^2 = t^2 = 0` in `S`), whereas on `G`
the cycle `q1 = (t^2, 0, 0)` is cohomologous to the nonzero generator `(0, 0, s t)` of
`H^{-2}(G)`.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ZeroObject Opposite OMA.S_mo_390224

namespace MO390224Proof

universe u

noncomputable section

/-! ## Section 1: The 6-dimensional ring `RingR` and 4-dimensional quotient `RingS` -/

abbrev BaseK : Type u := ULift.{u} ℚ

instance : Field BaseK.{u} where
  add a b := ⟨a.down + b.down⟩
  zero := ⟨0⟩
  neg a := ⟨-a.down⟩
  sub a b := ⟨a.down - b.down⟩
  mul a b := ⟨a.down * b.down⟩
  one := ⟨1⟩
  inv a := ⟨a.down⁻¹⟩
  div a b := ⟨a.down / b.down⟩
  nsmul n a := ⟨n • a.down⟩
  zsmul n a := ⟨n • a.down⟩
  nnqsmul q a := ⟨NNRat.cast q * a.down⟩
  qsmul q a := ⟨q * a.down⟩
  npow n a := ⟨a.down ^ n⟩
  zpow n a := ⟨a.down ^ n⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  nnratCast q := ⟨NNRat.cast q⟩
  ratCast q := ⟨q⟩
  add_assoc _ _ _ := ULift.ext _ _ (add_assoc _ _ _)
  zero_add _ := ULift.ext _ _ (zero_add _)
  add_zero _ := ULift.ext _ _ (add_zero _)
  add_comm _ _ := ULift.ext _ _ (add_comm _ _)
  neg_add_cancel _ := ULift.ext _ _ (neg_add_cancel _)
  sub_eq_add_neg _ _ := ULift.ext _ _ (sub_eq_add_neg _ _)
  nsmul_zero _ := ULift.ext _ _ (zero_nsmul _)
  nsmul_succ n a := ULift.ext _ _ (succ_nsmul a.down n)
  zsmul_zero' _ := ULift.ext _ _ (zero_zsmul _)
  zsmul_succ' n a := ULift.ext _ _ (SubNegMonoid.zsmul_succ' n a.down)
  zsmul_neg' n a := ULift.ext _ _ (SubNegMonoid.zsmul_neg' n a.down)
  mul_assoc _ _ _ := ULift.ext _ _ (mul_assoc _ _ _)
  one_mul _ := ULift.ext _ _ (one_mul _)
  mul_one _ := ULift.ext _ _ (mul_one _)
  mul_comm _ _ := ULift.ext _ _ (mul_comm _ _)
  left_distrib _ _ _ := ULift.ext _ _ (left_distrib _ _ _)
  right_distrib _ _ _ := ULift.ext _ _ (right_distrib _ _ _)
  zero_mul _ := ULift.ext _ _ (zero_mul _)
  mul_zero _ := ULift.ext _ _ (mul_zero _)
  npow_zero _ := ULift.ext _ _ (pow_zero _)
  npow_succ n a := ULift.ext _ _ (pow_succ a.down n)
  zpow_zero' _ := ULift.ext _ _ (zpow_zero _)
  zpow_succ' n a := ULift.ext _ _ (pow_succ a.down n)
  zpow_neg' n a := ULift.ext _ _ (zpow_negSucc a.down n)
  natCast_zero := ULift.ext _ _ Nat.cast_zero
  natCast_succ n := ULift.ext _ _ (Nat.cast_succ n)
  intCast_ofNat n := ULift.ext _ _ (Int.cast_natCast n)
  intCast_negSucc n := ULift.ext _ _ (Int.cast_negSucc n)
  exists_pair_ne := ⟨⟨0⟩, ⟨1⟩, fun h => zero_ne_one (congrArg ULift.down h)⟩
  mul_inv_cancel _ ha := ULift.ext _ _ (mul_inv_cancel₀ fun h => ha (ULift.ext _ _ h))
  inv_zero := ULift.ext _ _ inv_zero
  div_eq_mul_inv _ _ := ULift.ext _ _ (div_eq_mul_inv _ _)
  nnratCast_def q := ULift.ext _ _ (NNRat.cast_def q)
  nnqsmul_def _ _ := rfl
  ratCast_def q := ULift.ext _ _ (Rat.cast_def q)
  qsmul_def _ _ := rfl

/-- `RingR = k[s, t] / (s^3, s^2 t, s t^2, t^3)` with basis `1, s, t, s^2, s t, t^2`. -/
structure RingR : Type u where
  c0 : BaseK.{u}
  cs : BaseK.{u}
  ct : BaseK.{u}
  cs2 : BaseK.{u}
  cst : BaseK.{u}
  ct2 : BaseK.{u}

lemma RingR.ext {a b : RingR.{u}} (h0 : a.c0 = b.c0) (hs : a.cs = b.cs) (ht : a.ct = b.ct)
    (hs2 : a.cs2 = b.cs2) (hst : a.cst = b.cst) (ht2 : a.ct2 = b.ct2) : a = b := by
  cases a; cases b; cases h0; cases hs; cases ht; cases hs2; cases hst; cases ht2; rfl

abbrev RingR.add' (a b : RingR.{u}) : RingR.{u} :=
  ⟨a.c0 + b.c0, a.cs + b.cs, a.ct + b.ct, a.cs2 + b.cs2, a.cst + b.cst, a.ct2 + b.ct2⟩

abbrev RingR.neg' (a : RingR.{u}) : RingR.{u} :=
  ⟨-a.c0, -a.cs, -a.ct, -a.cs2, -a.cst, -a.ct2⟩

abbrev RingR.mul' (a b : RingR.{u}) : RingR.{u} :=
  ⟨a.c0 * b.c0,
   a.c0 * b.cs + a.cs * b.c0,
   a.c0 * b.ct + a.ct * b.c0,
   a.c0 * b.cs2 + a.cs * b.cs + a.cs2 * b.c0,
   a.c0 * b.cst + a.cs * b.ct + a.ct * b.cs + a.cst * b.c0,
   a.c0 * b.ct2 + a.ct * b.ct + a.ct2 * b.c0⟩

lemma RingR.mul'_assoc (a b c : RingR.{u}) : mul' (mul' a b) c = mul' a (mul' b c) :=
  RingR.ext (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
lemma RingR.one_mul' (a : RingR.{u}) : mul' ⟨1, 0, 0, 0, 0, 0⟩ a = a :=
  RingR.ext (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
lemma RingR.mul'_one (a : RingR.{u}) : mul' a ⟨1, 0, 0, 0, 0, 0⟩ = a :=
  RingR.ext (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
lemma RingR.mul'_comm (a b : RingR.{u}) : mul' a b = mul' b a :=
  RingR.ext (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
lemma RingR.mul'_add (a b c : RingR.{u}) : mul' a (add' b c) = add' (mul' a b) (mul' a c) :=
  RingR.ext (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
lemma RingR.add_mul' (a b c : RingR.{u}) : mul' (add' a b) c = add' (mul' a c) (mul' b c) :=
  RingR.ext (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
lemma RingR.zero_mul' (a : RingR.{u}) : mul' ⟨0, 0, 0, 0, 0, 0⟩ a = ⟨0, 0, 0, 0, 0, 0⟩ :=
  RingR.ext (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)
lemma RingR.mul'_zero (a : RingR.{u}) : mul' a ⟨0, 0, 0, 0, 0, 0⟩ = ⟨0, 0, 0, 0, 0, 0⟩ :=
  RingR.ext (by ring) (by ring) (by ring) (by ring) (by ring) (by ring)

instance : CommRing RingR.{u} where
  zero := ⟨0, 0, 0, 0, 0, 0⟩
  one := ⟨1, 0, 0, 0, 0, 0⟩
  add := RingR.add'
  neg := RingR.neg'
  sub a b := RingR.add' a (RingR.neg' b)
  mul := RingR.mul'
  nsmul n a := ⟨n • a.c0, n • a.cs, n • a.ct, n • a.cs2, n • a.cst, n • a.ct2⟩
  zsmul n a := ⟨n • a.c0, n • a.cs, n • a.ct, n • a.cs2, n • a.cst, n • a.ct2⟩
  natCast n := ⟨n, 0, 0, 0, 0, 0⟩
  intCast n := ⟨n, 0, 0, 0, 0, 0⟩
  add_assoc _ _ _ := by refine RingR.ext ?_ ?_ ?_ ?_ ?_ ?_ <;> exact add_assoc _ _ _
  zero_add _ := by refine RingR.ext ?_ ?_ ?_ ?_ ?_ ?_ <;> exact zero_add _
  add_zero _ := by refine RingR.ext ?_ ?_ ?_ ?_ ?_ ?_ <;> exact add_zero _
  add_comm _ _ := by refine RingR.ext ?_ ?_ ?_ ?_ ?_ ?_ <;> exact add_comm _ _
  neg_add_cancel _ := by refine RingR.ext ?_ ?_ ?_ ?_ ?_ ?_ <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := rfl
  nsmul_zero _ := by refine RingR.ext ?_ ?_ ?_ ?_ ?_ ?_ <;> exact zero_nsmul _
  nsmul_succ n _ := by refine RingR.ext ?_ ?_ ?_ ?_ ?_ ?_ <;> exact succ_nsmul _ n
  zsmul_zero' _ := by refine RingR.ext ?_ ?_ ?_ ?_ ?_ ?_ <;> exact zero_zsmul _
  zsmul_succ' n _ := by
    refine RingR.ext ?_ ?_ ?_ ?_ ?_ ?_ <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by
    refine RingR.ext ?_ ?_ ?_ ?_ ?_ ?_ <;> exact SubNegMonoid.zsmul_neg' n _
  mul_assoc := RingR.mul'_assoc
  one_mul := RingR.one_mul'
  mul_one := RingR.mul'_one
  mul_comm := RingR.mul'_comm
  left_distrib := RingR.mul'_add
  right_distrib := RingR.add_mul'
  zero_mul := RingR.zero_mul'
  mul_zero := RingR.mul'_zero
  natCast_zero := RingR.ext Nat.cast_zero rfl rfl rfl rfl rfl
  natCast_succ n := RingR.ext (Nat.cast_succ n) (add_zero 0).symm (add_zero 0).symm
    (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm
  intCast_ofNat n := RingR.ext (Int.cast_natCast n) rfl rfl rfl rfl rfl
  intCast_negSucc n := RingR.ext (Int.cast_negSucc n) neg_zero.symm neg_zero.symm
    neg_zero.symm neg_zero.symm neg_zero.symm

lemma RingR.zero_def : (0 : RingR.{u}) = ⟨0, 0, 0, 0, 0, 0⟩ := rfl
lemma RingR.one_def : (1 : RingR.{u}) = ⟨1, 0, 0, 0, 0, 0⟩ := rfl
lemma RingR.add_def (a b : RingR.{u}) : a + b = RingR.add' a b := rfl
lemma RingR.neg_def (a : RingR.{u}) : -a = RingR.neg' a := rfl
lemma RingR.mul_def (a b : RingR.{u}) : a * b = RingR.mul' a b := rfl

def RingR.ofK : BaseK.{u} →+* RingR.{u} where
  toFun c := ⟨c, 0, 0, 0, 0, 0⟩
  map_one' := rfl
  map_mul' _ _ := by
    simp only [RingR.mul_def]; refine RingR.ext ?_ ?_ ?_ ?_ ?_ ?_ <;> dsimp [RingR.mul'] <;> ring
  map_zero' := rfl
  map_add' _ _ := by
    simp only [RingR.add_def]; refine RingR.ext ?_ ?_ ?_ ?_ ?_ ?_ <;> dsimp [RingR.add'] <;> ring

def sR : RingR.{u} := ⟨0, 1, 0, 0, 0, 0⟩
def tR : RingR.{u} := ⟨0, 0, 1, 0, 0, 0⟩

lemma sR_sq : (sR.{u}) ^ 2 = ⟨0, 0, 0, 1, 0, 0⟩ := by
  rw [sq, RingR.mul_def]; refine RingR.ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [sR]

lemma tR_sq : (tR.{u}) ^ 2 = ⟨0, 0, 0, 0, 0, 1⟩ := by
  rw [sq, RingR.mul_def]; refine RingR.ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [tR]

lemma sR_sq_mul_tR : (sR.{u}) ^ 2 * tR = 0 := by
  rw [sR_sq, RingR.mul_def, RingR.zero_def]
  refine RingR.ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [tR]

lemma sR_mul_tR_sq : sR.{u} * tR ^ 2 = 0 := by
  rw [tR_sq, RingR.mul_def, RingR.zero_def]
  refine RingR.ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [sR]

lemma RingR.cube_zero_of_c0 {a : RingR.{u}} (h : a.c0 = 0) : a ^ 3 = 0 := by
  have hp : a ^ 3 = a * a * a := by ring
  rw [hp, RingR.mul_def, RingR.mul_def, RingR.zero_def]
  exact RingR.ext (by simp only [h]; ring) (by simp only [h]; ring) (by simp only [h]; ring)
    (by simp only [h]; ring) (by simp only [h]; ring) (by simp only [h]; ring)

lemma RingR.isUnit_or_cube_zero (a : RingR.{u}) : IsUnit a ∨ a ^ 3 = 0 := by
  by_cases h : a.c0 = 0
  · exact Or.inr (RingR.cube_zero_of_c0 h)
  · left
    let u : RingR.{u} := ofK a.c0⁻¹ * a
    let m : RingR.{u} := u - 1
    have hm0 : m.c0 = 0 := by
      have : m.c0 = a.c0⁻¹ * a.c0 + -(1 : BaseK.{u}) := rfl
      rw [this, inv_mul_cancel₀ h, add_neg_cancel]
    have hm : m ^ 3 = 0 := RingR.cube_zero_of_c0 hm0
    let b : RingR.{u} := (1 - m + m ^ 2) * ofK a.c0⁻¹
    have hinv : ofK a.c0 * ofK a.c0⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ h, map_one]
    have hu : u * (1 - m + m ^ 2) = 1 := by
      have hum : u = 1 + m := by simp [m]
      calc u * (1 - m + m ^ 2) = (1 + m) * (1 - m + m ^ 2) := by rw [hum]
        _ = 1 + m ^ 3 := by ring
        _ = 1 := by rw [hm, add_zero]
    have hab : a * b = 1 := by
      calc a * b = 1 * a * ((1 - m + m ^ 2) * ofK a.c0⁻¹) := by rw [one_mul]
        _ = (ofK a.c0 * ofK a.c0⁻¹) * a * ((1 - m + m ^ 2) * ofK a.c0⁻¹) := by rw [hinv]
        _ = ofK a.c0 * ((ofK a.c0⁻¹ * a) * (1 - m + m ^ 2)) * ofK a.c0⁻¹ := by ring
        _ = ofK a.c0 * 1 * ofK a.c0⁻¹ := by exact congrArg (fun z => ofK a.c0 * z * ofK a.c0⁻¹) hu
        _ = 1 := by rw [mul_one, hinv]
    exact ⟨⟨a, b, hab, mul_comm b a ▸ hab⟩, rfl⟩

/-- `RingS = k[s, t] / (s^2, t^2)` with basis `1, s, t, s t`. -/
structure RingS : Type u where
  c0 : BaseK.{u}
  cs : BaseK.{u}
  ct : BaseK.{u}
  cst : BaseK.{u}

lemma RingS.ext {a b : RingS.{u}} (h0 : a.c0 = b.c0) (hs : a.cs = b.cs) (ht : a.ct = b.ct)
    (hst : a.cst = b.cst) : a = b := by
  cases a; cases b; cases h0; cases hs; cases ht; cases hst; rfl

abbrev RingS.add' (a b : RingS.{u}) : RingS.{u} :=
  ⟨a.c0 + b.c0, a.cs + b.cs, a.ct + b.ct, a.cst + b.cst⟩

abbrev RingS.neg' (a : RingS.{u}) : RingS.{u} :=
  ⟨-a.c0, -a.cs, -a.ct, -a.cst⟩

abbrev RingS.mul' (a b : RingS.{u}) : RingS.{u} :=
  ⟨a.c0 * b.c0,
   a.c0 * b.cs + a.cs * b.c0,
   a.c0 * b.ct + a.ct * b.c0,
   a.c0 * b.cst + a.cs * b.ct + a.ct * b.cs + a.cst * b.c0⟩

lemma RingS.mul'_assoc (a b c : RingS.{u}) : mul' (mul' a b) c = mul' a (mul' b c) :=
  RingS.ext (by ring) (by ring) (by ring) (by ring)
lemma RingS.one_mul' (a : RingS.{u}) : mul' ⟨1, 0, 0, 0⟩ a = a :=
  RingS.ext (by ring) (by ring) (by ring) (by ring)
lemma RingS.mul'_one (a : RingS.{u}) : mul' a ⟨1, 0, 0, 0⟩ = a :=
  RingS.ext (by ring) (by ring) (by ring) (by ring)
lemma RingS.mul'_comm (a b : RingS.{u}) : mul' a b = mul' b a :=
  RingS.ext (by ring) (by ring) (by ring) (by ring)
lemma RingS.mul'_add (a b c : RingS.{u}) : mul' a (add' b c) = add' (mul' a b) (mul' a c) :=
  RingS.ext (by ring) (by ring) (by ring) (by ring)
lemma RingS.add_mul' (a b c : RingS.{u}) : mul' (add' a b) c = add' (mul' a c) (mul' b c) :=
  RingS.ext (by ring) (by ring) (by ring) (by ring)
lemma RingS.zero_mul' (a : RingS.{u}) : mul' ⟨0, 0, 0, 0⟩ a = ⟨0, 0, 0, 0⟩ :=
  RingS.ext (by ring) (by ring) (by ring) (by ring)
lemma RingS.mul'_zero (a : RingS.{u}) : mul' a ⟨0, 0, 0, 0⟩ = ⟨0, 0, 0, 0⟩ :=
  RingS.ext (by ring) (by ring) (by ring) (by ring)

instance : CommRing RingS.{u} where
  zero := ⟨0, 0, 0, 0⟩
  one := ⟨1, 0, 0, 0⟩
  add := RingS.add'
  neg := RingS.neg'
  sub a b := RingS.add' a (RingS.neg' b)
  mul := RingS.mul'
  nsmul n a := ⟨n • a.c0, n • a.cs, n • a.ct, n • a.cst⟩
  zsmul n a := ⟨n • a.c0, n • a.cs, n • a.ct, n • a.cst⟩
  natCast n := ⟨n, 0, 0, 0⟩
  intCast n := ⟨n, 0, 0, 0⟩
  add_assoc _ _ _ := by refine RingS.ext ?_ ?_ ?_ ?_ <;> exact add_assoc _ _ _
  zero_add _ := by refine RingS.ext ?_ ?_ ?_ ?_ <;> exact zero_add _
  add_zero _ := by refine RingS.ext ?_ ?_ ?_ ?_ <;> exact add_zero _
  add_comm _ _ := by refine RingS.ext ?_ ?_ ?_ ?_ <;> exact add_comm _ _
  neg_add_cancel _ := by refine RingS.ext ?_ ?_ ?_ ?_ <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := rfl
  nsmul_zero _ := by refine RingS.ext ?_ ?_ ?_ ?_ <;> exact zero_nsmul _
  nsmul_succ n _ := by refine RingS.ext ?_ ?_ ?_ ?_ <;> exact succ_nsmul _ n
  zsmul_zero' _ := by refine RingS.ext ?_ ?_ ?_ ?_ <;> exact zero_zsmul _
  zsmul_succ' n _ := by refine RingS.ext ?_ ?_ ?_ ?_ <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by refine RingS.ext ?_ ?_ ?_ ?_ <;> exact SubNegMonoid.zsmul_neg' n _
  mul_assoc := RingS.mul'_assoc
  one_mul := RingS.one_mul'
  mul_one := RingS.mul'_one
  mul_comm := RingS.mul'_comm
  left_distrib := RingS.mul'_add
  right_distrib := RingS.add_mul'
  zero_mul := RingS.zero_mul'
  mul_zero := RingS.mul'_zero
  natCast_zero := RingS.ext Nat.cast_zero rfl rfl rfl
  natCast_succ n := RingS.ext (Nat.cast_succ n) (add_zero 0).symm (add_zero 0).symm
    (add_zero 0).symm
  intCast_ofNat n := RingS.ext (Int.cast_natCast n) rfl rfl rfl
  intCast_negSucc n := RingS.ext (Int.cast_negSucc n) neg_zero.symm neg_zero.symm neg_zero.symm

lemma RingS.zero_def : (0 : RingS.{u}) = ⟨0, 0, 0, 0⟩ := rfl
lemma RingS.one_def : (1 : RingS.{u}) = ⟨1, 0, 0, 0⟩ := rfl
lemma RingS.add_def (a b : RingS.{u}) : a + b = RingS.add' a b := rfl
lemma RingS.neg_def (a : RingS.{u}) : -a = RingS.neg' a := rfl
lemma RingS.sub_def (a b : RingS.{u}) : a - b = RingS.add' a (RingS.neg' b) := rfl
lemma RingS.mul_def (a b : RingS.{u}) : a * b = RingS.mul' a b := rfl

/-- The surjective quotient homomorphism `pi : RingR ->+* RingS` killing `s^2` and `t^2`. -/
def πRS : RingR.{u} →+* RingS.{u} where
  toFun a := ⟨a.c0, a.cs, a.ct, a.cst⟩
  map_one' := rfl
  map_mul' _ _ := by refine RingS.ext ?_ ?_ ?_ ?_ <;> exact rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma πRS_surjective : Function.Surjective πRS.{u} :=
  fun b => ⟨⟨b.c0, b.cs, b.ct, 0, b.cst, 0⟩, rfl⟩

def sS : RingS.{u} := πRS sR
def tS : RingS.{u} := πRS tR

lemma πRS_sR_sq : πRS (sR.{u} ^ 2) = 0 := by rw [sR_sq]; rfl
lemma πRS_tR_sq : πRS (tR.{u} ^ 2) = 0 := by rw [tR_sq]; rfl

lemma RingS.isUnit_or_cube_zero (b : RingS.{u}) : IsUnit b ∨ b ^ 3 = 0 := by
  obtain ⟨a, rfl⟩ := πRS_surjective b
  rcases RingR.isUnit_or_cube_zero a with hu | hc
  · exact Or.inl (hu.map πRS)
  · exact Or.inr (by rw [← map_pow, hc, map_zero])

lemma isNoetherianRing_of_fin_span {A : Type u} [CommRing A] (φ : BaseK.{u} →+* A) {n : ℕ}
    (e : Fin n → A) (he : ∀ a : A, ∃ c : Fin n → BaseK.{u}, a = ∑ i, φ (c i) * e i) :
    IsNoetherianRing A := by
  let _ : Algebra BaseK.{u} A := φ.toAlgebra
  let _ : DecidableEq A := Classical.decEq A
  have htop : Submodule.span BaseK.{u} (Set.range e) = ⊤ := by
    rw [eq_top_iff]; intro a _
    obtain ⟨c, rfl⟩ := he a
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)
  have _ : Module.Finite BaseK.{u} A := ⟨⟨Finset.univ.image e, by simpa using htop⟩⟩
  have hnoeth : IsNoetherian BaseK.{u} A := inferInstance
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  let IK : Submodule BaseK.{u} A :=
    { carrier := I
      add_mem' := I.add_mem
      zero_mem' := I.zero_mem
      smul_mem' := fun c _ hx => I.mul_mem_left (φ c) hx }
  obtain ⟨s, hs⟩ := hnoeth.noetherian IK
  refine ⟨s, le_antisymm (Ideal.span_le.mpr fun x hx => ?_) fun x hx => ?_⟩
  · have : x ∈ IK := hs ▸ Submodule.subset_span hx
    exact this
  · have hxK : x ∈ Submodule.span BaseK.{u} (s : Set A) := hs ▸ hx
    let J : Ideal A := Ideal.span (s : Set A)
    exact Submodule.span_induction (fun _ hy => Ideal.subset_span hy) J.zero_mem
      (fun _ _ _ _ => J.add_mem) (fun c _ _ hy => J.mul_mem_left (φ c) hy) hxK

instance instNoetherianRingR : IsNoetherianRing RingR.{u} := by
  let e : Fin 6 → RingR.{u} :=
    ![1, sR, tR, sR ^ 2, ⟨0, 0, 0, 0, 1, 0⟩, tR ^ 2]
  refine isNoetherianRing_of_fin_span RingR.ofK e fun a => ?_
  refine ⟨![a.c0, a.cs, a.ct, a.cs2, a.cst, a.ct2], ?_⟩
  rw [Fin.sum_univ_six]
  simp only [e, sR_sq, tR_sq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [RingR.ofK, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, sR, tR,
    RingR.one_def, RingR.mul_def, RingR.add_def]
  refine RingR.ext ?_ ?_ ?_ ?_ ?_ ?_ <;> ring

instance instNoetherianRingS : IsNoetherianRing RingS.{u} :=
  isNoetherianRing_of_surjective RingR.{u} RingS.{u} πRS πRS_surjective

/-! ## Section 2: Exact tilde-Gamma equivalence and coherence on zero-dimensional local Specs -/

lemma equiv_tilde_of_unit_or_cube_zero {A : Type u} [CommRing A]
    (hdich : ∀ a : A, IsUnit a ∨ a ^ 3 = 0) :
    ∀ M : (Spec (CommRingCat.of A)).Modules,
      IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of A) M) := fun M => by
  rw [isIso_fromTildeΓ_iff_isLocalizing (R := CommRingCat.of A) M]
  intro f
  let F := modulesSpecToSheaf.obj M
  let res := (F.obj.map (PrimeSpectrum.basicOpen f).leTop.op).hom
  change IsLocalizedModule (Submonoid.powers f) res
  rcases hdich f with hu | hc
  · let R : CommRingCat.{u} := CommRingCat.of A
    let bo : TopologicalSpace.Opens (PrimeSpectrum R) := PrimeSpectrum.basicOpen f
    let topU : TopologicalSpace.Opens (PrimeSpectrum R) := ⊤
    let leT : bo ⟶ topU := ⟨⟨fun _ _ => trivial⟩⟩
    let invHom : topU ⟶ bo :=
      ⟨⟨fun p _ (hf : f ∈ p.asIdeal) =>
        p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal hf hu)⟩⟩
    have _ : IsIso (F.obj.map leT.op) :=
      ⟨F.obj.map invHom.op,
        (F.obj.map_comp _ _).symm.trans (F.obj.map_id _),
        (F.obj.map_comp _ _).symm.trans (F.obj.map_id _)⟩
    have hbij : Function.Bijective res := ConcreteCategory.bijective_of_isIso (F.obj.map leT.op)
    refine ⟨fun ⟨s, hs⟩ => ?_,
      fun x => ⟨((LinearEquiv.ofBijective res hbij).symm x, 1), by simp⟩,
      fun hxy => ⟨1, by simp [hbij.1 hxy]⟩⟩
    obtain ⟨m, rfl⟩ := hs
    obtain ⟨u, hu'⟩ := hu.pow m
    refine ⟨⟨LinearMap.lsmul A _ (u : A), LinearMap.lsmul A _ (↑u⁻¹ : A), ?_, ?_⟩, ?_⟩
    · ext x; simp [← mul_smul]
    · ext x; simp [← mul_smul]
    · ext x; change (u : A) • x = (f ^ m) • x; rw [hu']
  · have hbo : PrimeSpectrum.basicOpen f = ⊥ := by
      ext p
      exact ⟨fun (h : f ∉ p.asIdeal) =>
        h (p.isPrime.mem_of_pow_mem 3 (hc ▸ p.asIdeal.zero_mem)), False.elim⟩
    let G := F.obj.obj (op (PrimeSpectrum.basicOpen f))
    have hzero : IsZero G :=
      (Limits.IsTerminal.isZero F.isTerminalOfEmpty).of_iso (F.obj.mapIso (eqToIso hbo).op.symm)
    have hsub : Subsingleton G :=
      ⟨fun x y => by
        have h0 : 𝟙 G = 0 := hzero.eq_of_src _ _
        calc x = (𝟙 G : G ⟶ G) x := rfl
          _ = (0 : G ⟶ G) x := by rw [h0]
          _ = (0 : G ⟶ G) y := rfl
          _ = (𝟙 G : G ⟶ G) y := by rw [h0]
          _ = y := rfl⟩
    have h0pow : (0 : A) ∈ Submonoid.powers f := ⟨3, hc⟩
    refine ⟨fun _ => ⟨⟨0, 0, ?_, ?_⟩, ?_⟩,
      fun _ => ⟨(0, 1), Subsingleton.elim _ _⟩,
      fun _ => ⟨⟨0, h0pow⟩, by simp⟩⟩
    · ext x; exact Subsingleton.elim _ _
    · ext x; exact Subsingleton.elim _ _
    · ext x; exact Subsingleton.elim _ _

def specModulesEquiv {A : Type u} [CommRing A]
    (hdich : ∀ a : A, IsUnit a ∨ a ^ 3 = 0) :
    ModuleCat.{u} A ≌ (Spec (CommRingCat.of A)).Modules := by
  let R : CommRingCat.{u} := CommRingCat.of A
  let ff : (tilde.functor R).FullyFaithful := tilde.fullyFaithfulFunctor (R := R)
  have _ : ∀ M : (Spec R).Modules, IsIso ((tilde.adjunction (R := R)).counit.app M) :=
    equiv_tilde_of_unit_or_cube_zero hdich
  have _ : IsIso (tilde.adjunction (R := R)).counit := NatIso.isIso_of_isIso_app _
  have _ : ∀ X : ModuleCat R, IsIso ((tilde.adjunction (R := R)).unit.app X) := fun X => by
    have hff : (tilde.functor R).Faithful := ff.faithful
    have hfull : (tilde.functor R).Full := ff.full
    have _ : IsIso ((tilde.functor R).map ((tilde.adjunction (R := R)).unit.app X)) := by
      have htri := (tilde.adjunction (R := R)).left_triangle_components X
      have _ : IsIso ((tilde.functor R).map ((tilde.adjunction (R := R)).unit.app X) ≫
          (tilde.adjunction (R := R)).counit.app ((tilde.functor R).obj X)) := by
        rw [htri]; infer_instance
      exact IsIso.of_isIso_comp_right
        ((tilde.functor R).map ((tilde.adjunction (R := R)).unit.app X))
        ((tilde.adjunction (R := R)).counit.app ((tilde.functor R).obj X))
    exact isIso_of_fully_faithful (tilde.functor R) _
  exact (tilde.adjunction (R := R)).toEquivalence

def pushforward_comp_specΓ_iso :
    Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom πRS.{u})) ⋙
        moduleSpecΓFunctor (R := CommRingCat.of RingR.{u}) ≅
      moduleSpecΓFunctor (R := CommRingCat.of RingS.{u}) ⋙
        ModuleCat.restrictScalars πRS.{u} :=
  Functor.isoWhiskerRight
    (pushforwardCompModulesSpecToSheafIso (CommRingCat.ofHom πRS.{u}))
    (TopCat.Sheaf.forget _ _ ⋙ (evaluation _ _).obj (op ⊤))

lemma isCoherent_of_iso_tilde_finite {A : Type u} [CommRing A]
    (hdich : ∀ a : A, IsUnit a ∨ a ^ 3 = 0) (M : ModuleCat.{u} A) [hfin : Module.Finite A M]
    {N : (Spec (CommRingCat.of A)).Modules}
    (e : ((specModulesEquiv hdich).functor).obj M ≅ N) :
    IsCoherentModule (Spec (CommRingCat.of A)) N := by
  have _ : IsIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of A) N) :=
    equiv_tilde_of_unit_or_cube_zero hdich N
  refine ⟨(isQuasicoherent_iff_isIso_fromTildeΓ (R := CommRingCat.of A) N).mpr inferInstance, ?_⟩
  obtain ⟨s, hs⟩ := hfin.fg_top
  let ι : Type u := ULift.{u} (Fin s.card)
  let eFin : Fin s.card ≃ s := s.equivFin.symm
  let pLin : (ι →₀ A) →ₗ[A] M :=
    Finsupp.linearCombination A (fun i : ι => (eFin i.down).1)
  have hsurj : Function.Surjective pLin := by
    intro m
    have hm : m ∈ Submodule.span A (s : Set M) := hs ▸ Submodule.mem_top
    have hrng : Set.range (fun i : ι => (eFin i.down).1) = (s : Set M) := by
      ext x
      exact ⟨fun ⟨i, hi⟩ => hi ▸ (eFin i.down).2,
        fun hx => ⟨⟨eFin.symm ⟨x, hx⟩⟩, by simp⟩⟩
    rw [← hrng] at hm
    exact Finsupp.mem_span_range_iff_exists_finsupp.mp hm
  let R : CommRingCat.{u} := CommRingCat.of A
  let pHom : ModuleCat.of R (ι →₀ R) ⟶ M := ModuleCat.ofHom pLin
  have _ : Epi pHom := (ModuleCat.epi_iff_surjective pHom).mpr hsurj
  let E := specModulesEquiv hdich
  have _ : Epi (E.functor.map pHom) := inferInstance
  let tfIso : SheafOfModules.free.{u} ι ≅
      (E.functor.obj (ModuleCat.of R (ι →₀ R)) : (Spec R).Modules) :=
    (tildeFinsupp (R := R) ι).symm
  let qHom : (E.functor.obj (ModuleCat.of R (ι →₀ R)) : (Spec R).Modules) ⟶
      (N : (Spec R).Modules) :=
    E.functor.map pHom ≫ e.hom
  have hqEpi : Epi qHom := epi_comp _ _
  let fFree : SheafOfModules.free.{u} (R := (Spec R).ringCatSheaf) ι ⟶ N := tfIso.hom ≫ qHom
  have hfEpi : Epi fFree := ⟨fun {Z} g₁ g₂ h => hqEpi.left_cancellation g₁ g₂ (by
    let h1 : tfIso.inv ≫ fFree ≫ g₁ = qHom ≫ g₁ := by
      change (tfIso.inv ≫ tfIso.hom) ≫ qHom ≫ g₁ = qHom ≫ g₁
      rw [tfIso.inv_hom_id]; exact Category.id_comp _
    let h2 : tfIso.inv ≫ fFree ≫ g₂ = qHom ≫ g₂ := by
      change (tfIso.inv ≫ tfIso.hom) ≫ qHom ≫ g₂ = qHom ≫ g₂
      rw [tfIso.inv_hom_id]; exact Category.id_comp _
    exact h1.symm.trans ((congrArg (fun k => tfIso.inv ≫ k) h).trans h2))⟩
  have hfinI : Finite ι := Finite.of_equiv (Fin s.card) Equiv.ulift.symm
  let genTop : N.GeneratingSections :=
    { I := ι
      s := N.freeHomEquiv fFree
      epi := by simpa only [Equiv.symm_apply_apply] using hfEpi }
  let _ : ∀ U : (Spec R).Opens, PreservesColimitsOfSize.{0, 0}
      (SheafOfModules.pushforward.{u} (𝟙 ((Spec R).ringCatSheaf.over U))) :=
    fun _ => Limits.preservesColimitsOfSize_shrink.{0, u, 0, u} _
  let lgd := SheafOfModules.GeneratingSections.localGeneratorsData (M := N) genTop
  have hlgd : lgd.IsFiniteType := { isFiniteType := fun _ => { finite := hfinI } }
  exact { exists_localGeneratorsData := ⟨lgd, hlgd⟩ }

lemma isBoundedCoherent_of_finite_complex {A : Type u} [CommRing A]
    (hdich : ∀ a : A, IsUnit a ∨ a ^ 3 = 0)
    [IsNoetherianRing A]
    [HasDerivedCategory.{u + 1} (Spec (CommRingCat.of A)).Modules]
    (K : CochainComplex (ModuleCat.{u} A) ℤ)
    (hfin : ∀ n : ℤ, Module.Finite A (K.X n))
    (ha : ℤ) (hb : ℤ) (hbnd : ∀ n : ℤ, (n < ha ∨ hb < n) → IsZero (K.X n)) :
    IsBoundedCoherent (Spec (CommRingCat.of A))
      (DerivedCategory.Q.obj
        (((specModulesEquiv hdich).functor.mapHomologicalComplex (.up ℤ)).obj K)) := by
  let E := specModulesEquiv hdich
  let KX := (E.functor.mapHomologicalComplex (.up ℤ)).obj K
  let hhomIso : ∀ n : ℤ,
      (DerivedCategory.homologyFunctor _ n).obj (DerivedCategory.Q.obj KX) ≅
        E.functor.obj (K.homology n) := fun n =>
    (DerivedCategory.homologyFunctorFactors _ n).app KX ≪≫ (K.sc n).mapHomologyIso E.functor
  refine ⟨fun n => ?_, ha, hb, fun n hn => ?_⟩
  · have _ : Module.Finite A (K.X n) := hfin n
    have _ : IsNoetherian A (K.X n) := inferInstance
    have _ : Module.Finite A (K.cycles n) := by
      have hinj : Function.Injective (K.iCycles n).hom :=
        (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance
      exact Module.Finite.of_injective (K.iCycles n).hom hinj
    have _ : Module.Finite A (K.homology n) := by
      have hsurj : Function.Surjective (K.homologyπ n).hom :=
        (ModuleCat.epi_iff_surjective (K.homologyπ n)).mp inferInstance
      exact Module.Finite.of_surjective (K.homologyπ n).hom hsurj
    exact isCoherent_of_iso_tilde_finite hdich (K.homology n) (hhomIso n).symm
  · have hzc : IsZero (K.cycles n) := IsZero.of_mono (K.iCycles n) (hbnd n hn)
    have hzK : IsZero (K.homology n) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (K.homologyπ n)]
      exact hzc.eq_of_src _ _
    have hzE : IsZero (E.functor.obj (K.homology n)) := E.functor.map_isZero hzK
    exact hzE.of_iso (hhomIso n)

/-! ## Section 3: The secondary derived-category obstruction `HasZeroQ1` -/

lemma hom_comm_apply {A : Type u} [CommRing A]
    {E₁ E₂ : CochainComplex (ModuleCat.{u} A) ℤ} (φ : E₁ ⟶ E₂) (i j : ℤ) (x : E₁.X i) :
    E₂.d i j (φ.f i x) = φ.f j (E₁.d i j x) :=
  ConcreteCategory.congr_hom (φ.comm i j) x

lemma shortComplex_homologyπ_eq_zero_iff {A : Type u} [CommRing A]
    (S : ShortComplex (ModuleCat.{u} A)) (c : S.cycles) :
    S.homologyπ c = 0 ↔ ∃ b : S.X₁, S.f b = S.iCycles c := by
  have hiso : S.homologyπ c = 0 ↔ S.moduleCatHomologyIso.hom (S.homologyπ c) = 0 :=
    ⟨fun h => by rw [h, map_zero], fun h =>
      ((ModuleCat.mono_iff_injective S.moduleCatHomologyIso.hom).mp inferInstance)
        (by rw [h, map_zero])⟩
  rw [hiso, S.π_moduleCatCyclesIso_hom_apply]
  let k : LinearMap.ker S.g.hom := S.moduleCatCyclesIso.hom c
  have hmk : S.moduleCatLeftHomologyData.π (S.moduleCatCyclesIso.hom c) = 0 ↔
      k ∈ LinearMap.range S.moduleCatToCycles :=
    Submodule.Quotient.mk_eq_zero (LinearMap.range S.moduleCatToCycles)
  rw [hmk, LinearMap.mem_range]
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, (congrArg Subtype.val hb).trans (S.moduleCatCyclesIso_hom_i_apply c)⟩
  · rintro ⟨b, hb⟩
    exact ⟨b, Subtype.ext (hb.trans (S.moduleCatCyclesIso_hom_i_apply c).symm)⟩

def mkCycle {A : Type u} [CommRing A] (S : ShortComplex (ModuleCat.{u} A))
    (z : S.X₂) (hz : S.g z = 0) : S.cycles :=
  S.moduleCatCyclesIso.inv ⟨z, hz⟩

lemma mkCycle_i {A : Type u} [CommRing A] (S : ShortComplex (ModuleCat.{u} A))
    (z : S.X₂) (hz : S.g z = 0) : S.iCycles (mkCycle S z hz) = z :=
  S.moduleCatCyclesIso_inv_iCycles_apply ⟨z, hz⟩

lemma moduleCat_quasiIso_spec {A : Type u} [CommRing A]
    {E₁ E₂ : CochainComplex (ModuleCat.{u} A) ℤ} (φ : E₁ ⟶ E₂) [QuasiIso φ]
    (i j k : ℤ) (hij : i + 1 = j) (hjk : j + 1 = k) :
    (∀ z : E₁.X j, E₁.d j k z = 0 →
      (∃ b₂ : E₂.X i, E₂.d i j b₂ = φ.f j z) →
      ∃ b₁ : E₁.X i, E₁.d i j b₁ = z) ∧
    (∀ z₂ : E₂.X j, E₂.d j k z₂ = 0 →
      ∃ (z₁ : E₁.X j) (b₂ : E₂.X i),
        E₁.d j k z₁ = 0 ∧ E₂.d i j b₂ = z₂ - φ.f j z₁) := by
  have hp : (ComplexShape.up ℤ).prev j = i :=
    (ComplexShape.up ℤ).prev_eq' (by simp [ComplexShape.up_Rel, hij])
  have hn : (ComplexShape.up ℤ).next j = k :=
    (ComplexShape.up ℤ).next_eq' (by simp [ComplexShape.up_Rel, hjk])
  have hqi : ShortComplex.QuasiIso
      ((HomologicalComplex.shortComplexFunctor' _ _ i j k).map φ) :=
    (quasiIsoAt_iff' φ i j k hp hn).mp inferInstance
  let S₁ := E₁.sc' i j k
  let S₂ := E₂.sc' i j k
  let ψ : S₁ ⟶ S₂ := (HomologicalComplex.shortComplexFunctor' _ _ i j k).map φ
  have _ : IsIso (ShortComplex.homologyMap ψ) := hqi.isIso
  have hbij := ConcreteCategory.bijective_of_isIso (ShortComplex.homologyMap ψ)
  have hcomm₂₃ : ∀ z : S₁.X₂, S₁.g z = 0 → S₂.g (ψ.τ₂ z) = 0 := fun z hz => by
    have hc : S₂.g (ψ.τ₂ z) = ψ.τ₃ (S₁.g z) := ConcreteCategory.congr_hom ψ.comm₂₃ z
    rw [hc, hz, map_zero]
  have hmap_mkC : ∀ (z : S₁.X₂) (hz : S₁.g z = 0),
      ShortComplex.homologyMap ψ (S₁.homologyπ (mkCycle S₁ z hz)) =
        S₂.homologyπ (mkCycle S₂ (ψ.τ₂ z) (hcomm₂₃ z hz)) := fun z hz => by
    have h1 : ShortComplex.homologyMap ψ (S₁.homologyπ (mkCycle S₁ z hz)) =
        S₂.homologyπ (ShortComplex.cyclesMap ψ (mkCycle S₁ z hz)) :=
      ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality ψ) (mkCycle S₁ z hz)
    refine h1.trans (congrArg S₂.homologyπ ?_)
    apply (ModuleCat.mono_iff_injective S₂.iCycles).mp inferInstance
    have h2 : S₂.iCycles (ShortComplex.cyclesMap ψ (mkCycle S₁ z hz)) =
        ψ.τ₂ (S₁.iCycles (mkCycle S₁ z hz)) :=
      ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i ψ) (mkCycle S₁ z hz)
    rw [mkCycle_i, h2, mkCycle_i]
  constructor
  · intro z hz ⟨b₂, hb₂⟩
    have hz' : S₂.g (ψ.τ₂ z) = 0 := hcomm₂₃ z hz
    have h0₂ : S₂.homologyπ (mkCycle S₂ (ψ.τ₂ z) hz') = 0 :=
      (shortComplex_homologyπ_eq_zero_iff S₂ _).mpr ⟨b₂, hb₂.trans (mkCycle_i S₂ _ hz').symm⟩
    have h0₁ : S₁.homologyπ (mkCycle S₁ z hz) = 0 :=
      hbij.1 (by rw [hmap_mkC z hz, h0₂, map_zero])
    obtain ⟨b₁, hb₁⟩ := (shortComplex_homologyπ_eq_zero_iff S₁ _).mp h0₁
    exact ⟨b₁, hb₁.trans (mkCycle_i S₁ z hz)⟩
  · intro z₂ hz₂
    obtain ⟨u, hu⟩ := hbij.2 (S₂.homologyπ (mkCycle S₂ z₂ hz₂))
    have hπsurj : Function.Surjective S₁.homologyπ :=
      (ModuleCat.epi_iff_surjective S₁.homologyπ).mp inferInstance
    obtain ⟨c₁, rfl⟩ := hπsurj u
    let z₁ : S₁.X₂ := S₁.iCycles c₁
    have hz₁ : S₁.g z₁ = 0 := ConcreteCategory.congr_hom S₁.iCycles_g c₁
    have hc₁ : mkCycle S₁ z₁ hz₁ = c₁ :=
      ((ModuleCat.mono_iff_injective S₁.iCycles).mp inferInstance) (mkCycle_i S₁ z₁ hz₁)
    rw [← hc₁, hmap_mkC z₁ hz₁] at hu
    let z₂' : S₂.X₂ := z₂
    have hz₂' : S₂.g z₂' = 0 := hz₂
    have hdiff : S₂.g (z₂' - ψ.τ₂ z₁) = 0 := by
      rw [map_sub, hz₂', hcomm₂₃ z₁ hz₁, sub_zero]
    have hcdiff : mkCycle S₂ (z₂' - ψ.τ₂ z₁) hdiff =
        mkCycle S₂ z₂' hz₂' - mkCycle S₂ (ψ.τ₂ z₁) (hcomm₂₃ z₁ hz₁) := by
      apply (ModuleCat.mono_iff_injective S₂.iCycles).mp inferInstance
      have ha := mkCycle_i S₂ (z₂' - ψ.τ₂ z₁) hdiff
      have hb := mkCycle_i S₂ z₂' hz₂'
      have hc := mkCycle_i S₂ (ψ.τ₂ z₁) (hcomm₂₃ z₁ hz₁)
      rw [ha, map_sub, hb, hc]
    have h0 : S₂.homologyπ (mkCycle S₂ (z₂' - ψ.τ₂ z₁) hdiff) = 0 := by
      rw [hcdiff, map_sub, hu, sub_self]
    obtain ⟨b₂, hb₂⟩ := (shortComplex_homologyπ_eq_zero_iff S₂ _).mp h0
    exact ⟨z₁, b₂, hz₁, hb₂.trans (mkCycle_i S₂ _ hdiff)⟩

lemma moduleCat_quasiIso_of_spec {A : Type u} [CommRing A]
    {E₁ E₂ : CochainComplex (ModuleCat.{u} A) ℤ} (φ : E₁ ⟶ E₂)
    (h : ∀ n : ℤ,
      (∀ z : E₁.X n, E₁.d n (n + 1) z = 0 →
        (∃ b₂ : E₂.X (n - 1), E₂.d (n - 1) n b₂ = φ.f n z) →
        ∃ b₁ : E₁.X (n - 1), E₁.d (n - 1) n b₁ = z) ∧
      (∀ z₂ : E₂.X n, E₂.d n (n + 1) z₂ = 0 →
        ∃ (z₁ : E₁.X n) (b₂ : E₂.X (n - 1)),
          E₁.d n (n + 1) z₁ = 0 ∧ E₂.d (n - 1) n b₂ = z₂ - φ.f n z₁)) :
    QuasiIso φ := by
  rw [quasiIso_iff]
  intro n
  have hp : (ComplexShape.up ℤ).prev n = n - 1 :=
    (ComplexShape.up ℤ).prev_eq' (by simp [ComplexShape.up_Rel])
  have hn : (ComplexShape.up ℤ).next n = n + 1 :=
    (ComplexShape.up ℤ).next_eq' (by simp [ComplexShape.up_Rel])
  rw [quasiIsoAt_iff' φ (n - 1) n (n + 1) hp hn, ShortComplex.quasiIso_iff]
  let S₁ := E₁.sc' (n - 1) n (n + 1)
  let S₂ := E₂.sc' (n - 1) n (n + 1)
  let ψ : S₁ ⟶ S₂ := (HomologicalComplex.shortComplexFunctor' _ _ (n - 1) n (n + 1)).map φ
  rw [ConcreteCategory.isIso_iff_bijective]
  have hπ₁ : Function.Surjective S₁.homologyπ :=
    (ModuleCat.epi_iff_surjective S₁.homologyπ).mp inferInstance
  have hπ₂ : Function.Surjective S₂.homologyπ :=
    (ModuleCat.epi_iff_surjective S₂.homologyπ).mp inferInstance
  refine ⟨?_, ?_⟩
  · intro u₁ u₂ hu
    rw [← sub_eq_zero] at hu ⊢
    rw [← map_sub] at hu
    obtain ⟨c, hc⟩ := hπ₁ (u₁ - u₂)
    rw [← hc] at hu ⊢
    have hnat : ShortComplex.homologyMap ψ (S₁.homologyπ c) =
        S₂.homologyπ (ShortComplex.cyclesMap ψ c) :=
      ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality ψ) c
    rw [hnat] at hu
    obtain ⟨b₂, hb₂⟩ := (shortComplex_homologyπ_eq_zero_iff S₂ _).mp hu
    have hi : S₂.f b₂ = ψ.τ₂ (S₁.iCycles c) :=
      hb₂.trans (ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i ψ) c)
    obtain ⟨b₁, hb₁⟩ := (h n).1 (S₁.iCycles c) (ConcreteCategory.congr_hom S₁.iCycles_g c)
      ⟨b₂, hi⟩
    exact (shortComplex_homologyπ_eq_zero_iff S₁ c).mpr ⟨b₁, hb₁⟩
  · intro v
    obtain ⟨c₂, rfl⟩ := hπ₂ v
    obtain ⟨z₁, b₂, hz₁, hb₂⟩ :=
      (h n).2 (S₂.iCycles c₂) (ConcreteCategory.congr_hom S₂.iCycles_g c₂)
    let c₁ : S₁.cycles := mkCycle S₁ z₁ hz₁
    refine ⟨S₁.homologyπ c₁, ?_⟩
    have hnat : ShortComplex.homologyMap ψ (S₁.homologyπ c₁) =
        S₂.homologyπ (ShortComplex.cyclesMap ψ c₁) :=
      ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality ψ) c₁
    rw [hnat, eq_comm, ← sub_eq_zero, ← map_sub]
    refine (shortComplex_homologyπ_eq_zero_iff S₂ _).mpr ⟨b₂, hb₂.trans ?_⟩
    have hci : S₂.iCycles (ShortComplex.cyclesMap ψ c₁) = ψ.τ₂ (S₁.iCycles c₁) :=
      ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i ψ) c₁
    have hmk1 : S₁.iCycles c₁ = z₁ := mkCycle_i S₁ z₁ hz₁
    rw [map_sub, hci, hmk1]; rfl

def ExactM1 (E : CochainComplex (ModuleCat.{u} RingR.{u}) ℤ) : Prop :=
  ∀ z : E.X (-1), E.d (-1) 0 z = 0 → ∃ w : E.X (-2), E.d (-2) (-1) w = z

def AnnTM2 (E : CochainComplex (ModuleCat.{u} RingR.{u}) ℤ) : Prop :=
  ∀ z : E.X (-2), E.d (-2) (-1) z = 0 → ∃ b : E.X (-3), E.d (-3) (-2) b = tR • z

def AnnS0 (E : CochainComplex (ModuleCat.{u} RingR.{u}) ℤ) : Prop :=
  ∀ z : E.X 0, E.d 0 1 z = 0 → ∃ es : E.X (-1), E.d (-1) 0 es = sR • z

def IsQ1Witness (E : CochainComplex (ModuleCat.{u} RingR.{u}) ℤ)
    (e0 : E.X 0) (es es2 : E.X (-1)) (w1 u2 : E.X (-2)) : Prop :=
  E.d 0 1 e0 = 0 ∧
    E.d (-1) 0 es = sR • e0 ∧
    E.d (-1) 0 es2 = (sR ^ 2) • e0 ∧
    E.d (-2) (-1) w1 = sR • es - es2 ∧
    E.d (-2) (-1) u2 = tR • es2

def HasZeroQ1 (E : CochainComplex (ModuleCat.{u} RingR.{u}) ℤ) : Prop :=
  ∀ (e0 : E.X 0) (es es2 : E.X (-1)) (w1 u2 : E.X (-2)),
    IsQ1Witness E e0 es es2 w1 u2 →
    ∃ b : E.X (-3), E.d (-3) (-2) b = (tR ^ 2) • w1 + tR • u2

lemma d_comp_apply {A : Type u} [CommRing A] (E : CochainComplex (ModuleCat.{u} A) ℤ)
    (i j k : ℤ) (x : E.X i) : E.d j k (E.d i j x) = 0 :=
  ConcreteCategory.congr_hom (E.d_comp_d i j k) x

lemma q1_cycle {E : CochainComplex (ModuleCat.{u} RingR.{u}) ℤ}
    {e0 : E.X 0} {es es2 : E.X (-1)} {w1 u2 : E.X (-2)}
    (hw : IsQ1Witness E e0 es es2 w1 u2) :
    E.d (-2) (-1) ((tR ^ 2) • w1 + tR • u2) = 0 := by
  rw [map_add, map_smul, map_smul, hw.2.2.2.1, hw.2.2.2.2, smul_sub, smul_smul, smul_smul]
  have h1 : tR ^ 2 * sR = 0 := by rw [mul_comm]; exact sR_mul_tR_sq
  have h2 : tR * tR = tR ^ 2 := (sq tR).symm
  rw [h1, zero_smul, zero_sub, h2, neg_add_cancel]

lemma q1_coboundary_add {E : CochainComplex (ModuleCat.{u} RingR.{u}) ℤ}
    {x y : E.X (-2)} (hx : ∃ b, E.d (-3) (-2) b = x) (hy : ∃ b, E.d (-3) (-2) b = y) :
    ∃ b, E.d (-3) (-2) b = x + y := by
  obtain ⟨b₁, rfl⟩ := hx; obtain ⟨b₂, rfl⟩ := hy
  exact ⟨b₁ + b₂, map_add _ b₁ b₂⟩

lemma q1_diff_exact {E : CochainComplex (ModuleCat.{u} RingR.{u}) ℤ}
    (hex : ExactM1 E) (hann : AnnTM2 E)
    {e0 e0' : E.X 0} {es es2 es' es2' : E.X (-1)} {w1 u2 w1' u2' : E.X (-2)}
    (hw : IsQ1Witness E e0 es es2 w1 u2) (hw' : IsQ1Witness E e0' es' es2' w1' u2')
    (b0 : E.X (-1)) (hb0 : e0' - e0 = E.d (-1) 0 b0) :
    ∃ b : E.X (-3),
      E.d (-3) (-2) b = ((tR ^ 2) • w1' + tR • u2') - ((tR ^ 2) • w1 + tR • u2) := by
  obtain ⟨vs, hvs⟩ := hex (es' - es - sR • b0) (by
    rw [map_sub, map_sub, map_smul, hw'.2.1, hw.2.1, ← smul_sub, hb0, sub_self])
  obtain ⟨vs2, hvs2⟩ := hex (es2' - es2 - (sR ^ 2) • b0) (by
    rw [map_sub, map_sub, map_smul, hw'.2.2.1, hw.2.2.1, ← smul_sub, hb0, sub_self])
  let z1 : E.X (-2) := w1' - w1 - sR • vs + vs2
  have hz1 : E.d (-2) (-1) z1 = 0 := by
    simp only [z1, map_add, map_sub, map_smul, hw'.2.2.2.1, hw.2.2.2.1, hvs, hvs2,
      smul_sub, smul_smul, ← sq]
    abel
  let z2 : E.X (-2) := u2' - u2 - tR • vs2
  have hz2 : E.d (-2) (-1) z2 = 0 := by
    simp only [z2, map_sub, map_smul, hw'.2.2.2.2, hw.2.2.2.2, hvs2, smul_sub, smul_smul]
    have : tR * sR ^ 2 = 0 := by rw [mul_comm]; exact sR_sq_mul_tR
    rw [this, zero_smul, sub_zero, sub_self]
  have heq : ((tR ^ 2) • w1' + tR • u2') - ((tR ^ 2) • w1 + tR • u2) =
      tR • (tR • z1) + tR • z2 := by
    have hw1_eq : w1' - w1 = z1 + sR • vs - vs2 := by dsimp only [z1]; abel
    have hu2_eq : u2' - u2 = z2 + tR • vs2 := by dsimp only [z2]; abel
    have hcalc : ((tR ^ 2) • w1' + tR • u2') - ((tR ^ 2) • w1 + tR • u2) =
        (tR ^ 2) • (w1' - w1) + tR • (u2' - u2) := by simp only [smul_sub]; abel
    have h1 : tR ^ 2 * sR = 0 := by rw [mul_comm]; exact sR_mul_tR_sq
    rw [hcalc, hw1_eq, hu2_eq]
    simp only [smul_sub, smul_add, smul_smul, ← sq]
    rw [h1, zero_smul]
    abel
  rw [heq]
  refine q1_coboundary_add (hann (tR • z1) ?_) (hann z2 hz2)
  rw [map_smul, hz1, smul_zero]

lemma exactM1_iff_of_quasiIso {E₁ E₂ : CochainComplex (ModuleCat.{u} RingR.{u}) ℤ}
    (φ : E₁ ⟶ E₂) [QuasiIso φ] : ExactM1 E₁ ↔ ExactM1 E₂ := by
  have hsp := moduleCat_quasiIso_spec φ (-2) (-1) 0 rfl rfl
  constructor
  · intro h1 z₂ hz₂
    obtain ⟨z₁, b₂, hz₁, hb₂⟩ := hsp.2 z₂ hz₂
    obtain ⟨w₁, hw₁⟩ := h1 z₁ hz₁
    refine ⟨b₂ + φ.f (-2) w₁, ?_⟩
    rw [map_add, hb₂, hom_comm_apply, hw₁, sub_add_cancel]
  · intro h2 z₁ hz₁
    obtain ⟨w₂, hw₂⟩ := h2 (φ.f (-1) z₁) (by rw [hom_comm_apply, hz₁, map_zero])
    exact hsp.1 z₁ hz₁ ⟨w₂, hw₂⟩

lemma annTM2_iff_of_quasiIso {E₁ E₂ : CochainComplex (ModuleCat.{u} RingR.{u}) ℤ}
    (φ : E₁ ⟶ E₂) [QuasiIso φ] : AnnTM2 E₁ ↔ AnnTM2 E₂ := by
  have hsp := moduleCat_quasiIso_spec φ (-3) (-2) (-1) rfl rfl
  constructor
  · intro h1 z₂ hz₂
    obtain ⟨z₁, b₂, hz₁, hb₂⟩ := hsp.2 z₂ hz₂
    obtain ⟨b₁, hb₁⟩ := h1 z₁ hz₁
    refine ⟨tR • b₂ + φ.f (-3) b₁, ?_⟩
    rw [map_add, map_smul, hb₂, hom_comm_apply, hb₁, map_smul, smul_sub, sub_add_cancel]
  · intro h2 z₁ hz₁
    obtain ⟨b₂, hb₂⟩ := h2 (φ.f (-2) z₁) (by rw [hom_comm_apply, hz₁, map_zero])
    rw [← map_smul] at hb₂
    exact hsp.1 (tR • z₁) (by rw [map_smul, hz₁, smul_zero]) ⟨b₂, hb₂⟩

lemma map_q1Witness {E₁ E₂ : CochainComplex (ModuleCat.{u} RingR.{u}) ℤ} (φ : E₁ ⟶ E₂)
    {e0 : E₁.X 0} {es es2 : E₁.X (-1)} {w1 u2 : E₁.X (-2)}
    (hw : IsQ1Witness E₁ e0 es es2 w1 u2) :
    IsQ1Witness E₂ (φ.f 0 e0) (φ.f (-1) es) (φ.f (-1) es2) (φ.f (-2) w1) (φ.f (-2) u2) :=
  ⟨by rw [hom_comm_apply, hw.1, map_zero],
   by rw [hom_comm_apply, hw.2.1, map_smul],
   by rw [hom_comm_apply, hw.2.2.1, map_smul],
   by rw [hom_comm_apply, hw.2.2.2.1, map_sub, map_smul],
   by rw [hom_comm_apply, hw.2.2.2.2, map_smul]⟩

lemma hasZeroQ1_of_quasiIso_target {E₁ E₂ : CochainComplex (ModuleCat.{u} RingR.{u}) ℤ}
    (φ : E₁ ⟶ E₂) [QuasiIso φ] (h2 : HasZeroQ1 E₂) : HasZeroQ1 E₁ := by
  have hsp := moduleCat_quasiIso_spec φ (-3) (-2) (-1) rfl rfl
  intro e0 es es2 w1 u2 hw
  obtain ⟨b₂, hb₂⟩ := h2 _ _ _ _ _ (map_q1Witness φ hw)
  have hmap : φ.f (-2) ((tR ^ 2) • w1 + tR • u2) =
      (tR ^ 2) • φ.f (-2) w1 + tR • φ.f (-2) u2 := by rw [map_add, map_smul, map_smul]
  rw [← hmap] at hb₂
  exact hsp.1 _ (q1_cycle hw) ⟨b₂, hb₂⟩

lemma hasZeroQ1_of_quasiIso_source {E₁ E₂ : CochainComplex (ModuleCat.{u} RingR.{u}) ℤ}
    (φ : E₁ ⟶ E₂) [QuasiIso φ] (hex₁ : ExactM1 E₁) (hann₁ : AnnTM2 E₁) (hs₁ : AnnS0 E₁)
    (h1 : HasZeroQ1 E₁) : HasZeroQ1 E₂ := by
  have hex₂ : ExactM1 E₂ := (exactM1_iff_of_quasiIso φ).mp hex₁
  have hann₂ : AnnTM2 E₂ := (annTM2_iff_of_quasiIso φ).mp hann₁
  have hsp0 := moduleCat_quasiIso_spec φ (-1) 0 1 rfl rfl
  intro e0' es' es2' w1' u2' hw'
  obtain ⟨e0, b0, he0, hb0⟩ := hsp0.2 e0' hw'.1
  obtain ⟨es, hes⟩ := hs₁ e0 he0
  let es2 : E₁.X (-1) := sR • es
  have hes2 : E₁.d (-1) 0 es2 = (sR ^ 2) • e0 := by
    simp only [es2, map_smul, hes, smul_smul, sq]
  obtain ⟨u2, hu2⟩ := hex₁ (tR • es2) (by
    rw [map_smul, hes2, smul_smul, mul_comm tR, sR_sq_mul_tR, zero_smul])
  have hw1 : IsQ1Witness E₁ e0 es es2 0 u2 :=
    ⟨he0, hes, hes2, by simp [es2], hu2⟩
  obtain ⟨b₁, hb₁⟩ := h1 e0 es es2 0 u2 hw1
  have hφq : ∃ b : E₂.X (-3),
      E₂.d (-3) (-2) b = (tR ^ 2) • φ.f (-2) 0 + tR • φ.f (-2) u2 :=
    ⟨φ.f (-3) b₁, by rw [hom_comm_apply, hb₁, map_add, map_smul, map_smul]⟩
  have hdiff := q1_diff_exact hex₂ hann₂ (map_q1Witness φ hw1) hw' b0 hb0.symm
  obtain ⟨b, hb⟩ := q1_coboundary_add hφq hdiff
  exact ⟨b, by rw [hb, add_sub_cancel]⟩

lemma hasZeroQ1_of_derivedIso [HasDerivedCategory.{u + 1} (ModuleCat.{u} RingR.{u})]
    {E₁ E₂ : CochainComplex (ModuleCat.{u} RingR.{u}) ℤ}
    (iso : DerivedCategory.Q.obj E₁ ≅ DerivedCategory.Q.obj E₂)
    (hex₁ : ExactM1 E₁) (hann₁ : AnnTM2 E₁) (hs₂ : AnnS0 E₂) (h2 : HasZeroQ1 E₂) :
    HasZeroQ1 E₁ := by
  obtain ⟨Y, g, s, hs, hfac⟩ := DerivedCategory.left_fac iso.hom
  have hg_iso : IsIso (DerivedCategory.Q.map g) := by
    have : DerivedCategory.Q.map g = iso.hom ≫ DerivedCategory.Q.map s := by
      rw [hfac, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [this]; infer_instance
  have _ : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso _ s).mp hs
  have _ : QuasiIso g := (DerivedCategory.isIso_Q_map_iff_quasiIso _ g).mp hg_iso
  have hexY : ExactM1 Y := (exactM1_iff_of_quasiIso g).mp hex₁
  have hannY : AnnTM2 Y := (annTM2_iff_of_quasiIso g).mp hann₁
  have hex₂ : ExactM1 E₂ := (exactM1_iff_of_quasiIso s).mpr hexY
  have hann₂ : AnnTM2 E₂ := (annTM2_iff_of_quasiIso s).mpr hannY
  have hY : HasZeroQ1 Y := hasZeroQ1_of_quasiIso_source s hex₂ hann₂ hs₂ h2
  exact hasZeroQ1_of_quasiIso_target g hY

lemma hasZeroQ1_of_restrictScalars (K : CochainComplex (ModuleCat.{u} RingS.{u}) ℤ)
    (hex : ExactM1 (((ModuleCat.restrictScalars πRS.{u}).mapHomologicalComplex (.up ℤ)).obj K))
    (hann : AnnTM2 (((ModuleCat.restrictScalars πRS.{u}).mapHomologicalComplex (.up ℤ)).obj K)) :
    HasZeroQ1 (((ModuleCat.restrictScalars πRS.{u}).mapHomologicalComplex (.up ℤ)).obj K) := by
  let E := ((ModuleCat.restrictScalars πRS.{u}).mapHomologicalComplex (.up ℤ)).obj K
  have hs2_zero : ∀ (n : ℤ) (x : E.X n), (sR.{u} ^ 2) • x = 0 := fun n x => by
    let y : K.X n := x
    change πRS (sR ^ 2) • y = 0
    rw [πRS_sR_sq, zero_smul]
  have ht2_zero : ∀ (n : ℤ) (x : E.X n), (tR.{u} ^ 2) • x = 0 := fun n x => by
    let y : K.X n := x
    change πRS (tR ^ 2) • y = 0
    rw [πRS_tR_sq, zero_smul]
  intro e0 es es2 w1 u2 hw
  have hes2_d : E.d (-1) 0 es2 = 0 := by rw [hw.2.2.1, hs2_zero]
  obtain ⟨v, hv⟩ := hex es2 hes2_d
  let z2 : E.X (-2) := u2 - tR • v
  have hz2 : E.d (-2) (-1) z2 = 0 := by
    dsimp only [z2]
    rw [map_sub, map_smul, hw.2.2.2.2, hv, sub_self]
  obtain ⟨b, hb⟩ := hann z2 hz2
  refine ⟨b, hb.trans ?_⟩
  simp only [z2, smul_sub, smul_smul, ← sq, ht2_zero, sub_zero, zero_add]

lemma annS0_of_derivedIso [HasDerivedCategory.{u + 1} (ModuleCat.{u} RingR.{u})]
    {E₁ E₂ : CochainComplex (ModuleCat.{u} RingR.{u}) ℤ}
    (iso : DerivedCategory.Q.obj E₁ ≅ DerivedCategory.Q.obj E₂) (hs₁ : AnnS0 E₁) :
    AnnS0 E₂ := by
  have step : ∀ {A B : CochainComplex (ModuleCat.{u} RingR.{u}) ℤ} (φ : A ⟶ B) [QuasiIso φ],
      AnnS0 A ↔ AnnS0 B := fun {A B} φ _ => by
    have hsp := moduleCat_quasiIso_spec φ (-1) 0 1 rfl rfl
    constructor
    · intro hA z₂ hz₂
      obtain ⟨z₁, b₂, hz₁, hb₂⟩ := hsp.2 z₂ hz₂
      obtain ⟨es₁, hes₁⟩ := hA z₁ hz₁
      exact ⟨sR • b₂ + φ.f (-1) es₁, by
        rw [map_add, map_smul, hb₂, hom_comm_apply, hes₁, map_smul, smul_sub, sub_add_cancel]⟩
    · intro hB z₁ hz₁
      obtain ⟨es₂, hes₂⟩ := hB (φ.f 0 z₁) (by rw [hom_comm_apply, hz₁, map_zero])
      rw [← map_smul] at hes₂
      exact hsp.1 (sR • z₁) (by rw [map_smul, hz₁, smul_zero]) ⟨es₂, hes₂⟩
  obtain ⟨Y, g, s, hs, hfac⟩ := DerivedCategory.left_fac iso.hom
  have hg_iso : IsIso (DerivedCategory.Q.map g) := by
    have : DerivedCategory.Q.map g = iso.hom ≫ DerivedCategory.Q.map s := by
      rw [hfac, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    rw [this]; infer_instance
  have _ : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso _ s).mp hs
  have _ : QuasiIso g := (DerivedCategory.isIso_Q_map_iff_quasiIso _ g).mp hg_iso
  exact (step s).mpr ((step g).mp hs₁)

/-! ## Section 4: Explicit Koszul complex `F`, direct summand `G`, quasi-iso `Phi`, and disproof -/

/-- Auxiliary `RingR`-module `k[u] / (u^3)` where `s` acts as `0` and `t` acts as shift (`J3t`). -/
abbrev Vec3 : Type u := BaseK.{u} × BaseK.{u} × BaseK.{u}
abbrev Vec2 : Type u := BaseK.{u} × BaseK.{u}

abbrev smulJ3 (u : BaseK.{u}) (c0 : BaseK.{u}) (cu2 : BaseK.{u}) (v : Vec3.{u}) : Vec3.{u} :=
  (c0 * v.1, c0 * v.2.1 + u * v.1, c0 * v.2.2 + u * v.2.1 + cu2 * v.1)

abbrev smulJ2 (u : BaseK.{u}) (c0 : BaseK.{u}) (v : Vec2.{u}) : Vec2.{u} :=
  (c0 * v.1, c0 * v.2 + u * v.1)

lemma ext3 {x y : Vec3.{u}} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) (h3 : x.2.2 = y.2.2) :
    x = y := Prod.ext h1 (Prod.ext h2 h3)

abbrev mkModJ3 (fu fu2 : RingR.{u} → BaseK.{u})
    (h1u : fu 1 = 0) (h1u2 : fu2 1 = 0) (h0u : fu 0 = 0) (h0u2 : fu2 0 = 0)
    (haddu : ∀ a b, fu (a + b) = fu a + fu b) (haddu2 : ∀ a b, fu2 (a + b) = fu2 a + fu2 b)
    (hmulu : ∀ a b, fu (a * b) = a.c0 * fu b + fu a * b.c0)
    (hmulu2 : ∀ a b, fu2 (a * b) = a.c0 * fu2 b + fu a * fu b + fu2 a * b.c0) :
    Module RingR.{u} Vec3.{u} :=
  { smul := fun r v => smulJ3 (fu r) r.c0 (fu2 r) v
    one_smul := fun v => by
      change smulJ3 (fu 1) (1 : BaseK.{u}) (fu2 1) v = v
      rw [h1u, h1u2]; exact ext3 (by ring) (by ring) (by ring)
    mul_smul := fun a b v => by
      change smulJ3 (fu (a * b)) (a.c0 * b.c0) (fu2 (a * b)) v =
        smulJ3 (fu a) a.c0 (fu2 a) (smulJ3 (fu b) b.c0 (fu2 b) v)
      rw [hmulu, hmulu2]; exact ext3 (by ring) (by ring) (by ring)
    smul_zero := fun r => by
      change smulJ3 (fu r) r.c0 (fu2 r) (0, 0, 0) = (0, 0, 0)
      exact ext3 (by ring) (by ring) (by ring)
    smul_add := fun r x y => by
      let lhs := smulJ3 (fu r) r.c0 (fu2 r) (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
      let p1 := smulJ3 (fu r) r.c0 (fu2 r) x
      let p2 := smulJ3 (fu r) r.c0 (fu2 r) y
      change lhs = (p1.1 + p2.1, p1.2.1 + p2.2.1, p1.2.2 + p2.2.2)
      exact ext3 (by ring) (by ring) (by ring)
    add_smul := fun a b v => by
      let p1 := smulJ3 (fu a) a.c0 (fu2 a) v
      let p2 := smulJ3 (fu b) b.c0 (fu2 b) v
      change smulJ3 (fu (a + b)) (a.c0 + b.c0) (fu2 (a + b)) v =
        (p1.1 + p2.1, p1.2.1 + p2.2.1, p1.2.2 + p2.2.2)
      rw [haddu, haddu2]; exact ext3 (by ring) (by ring) (by ring)
    zero_smul := fun v => by
      change smulJ3 (fu 0) 0 (fu2 0) v = (0, 0, 0)
      rw [h0u, h0u2]; exact ext3 (by ring) (by ring) (by ring) }

abbrev mkModJ2 (fu : RingR.{u} → BaseK.{u}) (h1u : fu 1 = 0) (h0u : fu 0 = 0)
    (haddu : ∀ a b, fu (a + b) = fu a + fu b)
    (hmulu : ∀ a b, fu (a * b) = a.c0 * fu b + fu a * b.c0) :
    Module RingR.{u} Vec2.{u} :=
  { smul := fun r v => smulJ2 (fu r) r.c0 v
    one_smul := fun v => by
      change smulJ2 (fu 1) (1 : BaseK.{u}) v = v; rw [h1u]; exact Prod.ext (by ring) (by ring)
    mul_smul := fun a b v => by
      change smulJ2 (fu (a * b)) (a.c0 * b.c0) v = smulJ2 (fu a) a.c0 (smulJ2 (fu b) b.c0 v)
      rw [hmulu]; exact Prod.ext (by ring) (by ring)
    smul_zero := fun r => by
      change smulJ2 (fu r) r.c0 (0, 0) = (0, 0); exact Prod.ext (by ring) (by ring)
    smul_add := fun r x y => by
      let p1 := smulJ2 (fu r) r.c0 x
      let p2 := smulJ2 (fu r) r.c0 y
      change smulJ2 (fu r) r.c0 (x.1 + y.1, x.2 + y.2) = (p1.1 + p2.1, p1.2 + p2.2)
      exact Prod.ext (by ring) (by ring)
    add_smul := fun a b v => by
      let p1 := smulJ2 (fu a) a.c0 v
      let p2 := smulJ2 (fu b) b.c0 v
      change smulJ2 (fu (a + b)) (a.c0 + b.c0) v = (p1.1 + p2.1, p1.2 + p2.2)
      rw [haddu]; exact Prod.ext (by ring) (by ring)
    zero_smul := fun v => by
      change smulJ2 (fu 0) 0 v = (0, 0); rw [h0u]; exact Prod.ext (by ring) (by ring) }

abbrev modJ3t : Module RingR.{u} Vec3.{u} :=
  mkModJ3 RingR.ct RingR.ct2 rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

abbrev modJ3s : Module RingR.{u} Vec3.{u} :=
  mkModJ3 RingR.cs RingR.cs2 rfl rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

abbrev modJ2t : Module RingR.{u} Vec2.{u} :=
  mkModJ2 RingR.ct rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)

abbrev modJ2s : Module RingR.{u} Vec2.{u} :=
  mkModJ2 RingR.cs rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)

def mkRLinear {M N : ModuleCat.{u} RingR.{u}} (f : M → N)
    (hadd : ∀ x y : M, f (x + y) = f x + f y)
    (hsmul : ∀ (r : RingR.{u}) (x : M), f (r • x) = r • f x) : M ⟶ N :=
  ModuleCat.ofHom
    { toFun := f
      map_add' := hadd
      map_smul' := hsmul }

lemma mkRLinear_apply {M N : ModuleCat.{u} RingR.{u}} (f : M → N)
    (hadd : ∀ x y : M, f (x + y) = f x + f y)
    (hsmul : ∀ (r : RingR.{u}) (x : M), f (r • x) = r • f x) (x : M) :
    mkRLinear f hadd hsmul x = f x := rfl

def modSR : ModuleCat.{u} RingR.{u} :=
  (ModuleCat.restrictScalars πRS.{u}).obj (ModuleCat.of RingS.{u} RingS.{u})

def modS2R : ModuleCat.{u} RingR.{u} :=
  (ModuleCat.restrictScalars πRS.{u}).obj (ModuleCat.of RingS.{u} (RingS.{u} × RingS.{u}))

/-- `G^{-3} = J2t x J2s` (4-dimensional over `k`). -/
def objGm3 : ModuleCat.{u} RingR.{u} :=
  @ModuleCat.of RingR.{u} _ (Vec2.{u} × Vec2.{u}) _
    (@Prod.instModule RingR.{u} Vec2.{u} Vec2.{u} _ _ _ modJ2t modJ2s)

/-- `G^{-2} = J3t x J3s x S` (10-dimensional over `k`). -/
def objGm2 : ModuleCat.{u} RingR.{u} :=
  @ModuleCat.of RingR.{u} _ (Vec3.{u} × Vec3.{u} × RingS.{u}) _
    (@Prod.instModule RingR.{u} Vec3.{u} (Vec3.{u} × RingS.{u}) _ _ _ modJ3t
      (@Prod.instModule RingR.{u} Vec3.{u} RingS.{u} _ _ _ modJ3s modSR.isModule))

/-- `L^{-1} = J3s x J3t` (6-dimensional over `k`). -/
def objLm1 : ModuleCat.{u} RingR.{u} :=
  @ModuleCat.of RingR.{u} _ (Vec3.{u} × Vec3.{u}) _
    (@Prod.instModule RingR.{u} Vec3.{u} Vec3.{u} _ _ _ modJ3s modJ3t)

/-- `L^0 = J2s x J2t` (4-dimensional over `k`). -/
def objL0 : ModuleCat.{u} RingR.{u} :=
  @ModuleCat.of RingR.{u} _ (Vec2.{u} × Vec2.{u}) _
    (@Prod.instModule RingR.{u} Vec2.{u} Vec2.{u} _ _ _ modJ2s modJ2t)

lemma finite_of_list_gen_R (M : ModuleCat.{u} RingR.{u}) (L : List M)
    (hL : ∀ x : M, x ∈ Submodule.span RingR.{u} {m : M | m ∈ L}) :
    Module.Finite RingR.{u} M := by
  let _ : DecidableEq M := Classical.decEq M
  refine ⟨⟨L.toFinset, eq_top_iff.mpr fun x _ => ?_⟩⟩
  have hset : (L.toFinset : Set M) = {m : M | m ∈ L} := by ext; simp
  rw [hset]; exact hL x

lemma mem_span_of_ofK_smul {M : ModuleCat.{u} RingR.{u}} {S : Set M} (c : BaseK.{u}) {e : M}
    (he : e ∈ S) : RingR.ofK c • e ∈ Submodule.span RingR.{u} S :=
  Submodule.smul_mem _ _ (Submodule.subset_span he)

lemma finite_modSR : Module.Finite RingR.{u} modSR.{u} := by
  let e0S : RingS.{u} := ⟨1, 0, 0, 0⟩
  let e1S : RingS.{u} := ⟨0, 1, 0, 0⟩
  let e2S : RingS.{u} := ⟨0, 0, 1, 0⟩
  let e3S : RingS.{u} := ⟨0, 0, 0, 1⟩
  let e0 : modSR.{u} := e0S
  let e1 : modSR.{u} := e1S
  let e2 : modSR.{u} := e2S
  let e3 : modSR.{u} := e3S
  refine finite_of_list_gen_R modSR [e0, e1, e2, e3] fun (x : RingS.{u}) => ?_
  have hx : (x : modSR.{u}) = RingR.ofK x.c0 • e0 + RingR.ofK x.cs • e1 +
      RingR.ofK x.ct • e2 + RingR.ofK x.cst • e3 := by
    change x = πRS _ * e0S + πRS _ * e1S + πRS _ * e2S + πRS _ * e3S
    simp only [e0S, e1S, e2S, e3S, RingR.ofK, πRS, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, RingS.mul_def, RingS.add_def]
    exact RingS.ext (by ring) (by ring) (by ring) (by ring)
  rw [hx]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (mem_span_of_ofK_smul _ (by simp)) (mem_span_of_ofK_smul _ (by simp)))
    (mem_span_of_ofK_smul _ (by simp))) (mem_span_of_ofK_smul _ (by simp))

lemma finite_of_prod_R (M N : ModuleCat.{u} RingR.{u})
    (hM : Module.Finite RingR.{u} M) (hN : Module.Finite RingR.{u} N) :
    Module.Finite RingR.{u}
      (@ModuleCat.of RingR.{u} _ (M × N) _
        (@Prod.instModule RingR.{u} M N _ _ _ M.isModule N.isModule)) := by
  let P : ModuleCat.{u} RingR.{u} :=
    @ModuleCat.of RingR.{u} _ (M × N) _
      (@Prod.instModule RingR.{u} M N _ _ _ M.isModule N.isModule)
  let _ : DecidableEq P := Classical.decEq P
  obtain ⟨sM, hsM⟩ := hM.fg_top
  obtain ⟨sN, hsN⟩ := hN.fg_top
  let inl : M →ₗ[RingR.{u}] P :=
    { toFun := fun m => (m, 0)
      map_add' := fun _ _ => Prod.ext rfl (add_zero 0).symm
      map_smul' := fun r _ => Prod.ext rfl (smul_zero r).symm }
  let inr : N →ₗ[RingR.{u}] P :=
    { toFun := fun n => (0, n)
      map_add' := fun _ _ => Prod.ext (add_zero 0).symm rfl
      map_smul' := fun r _ => Prod.ext (smul_zero r).symm rfl }
  let L : List P := (sM.toList.map inl) ++ (sN.toList.map inr)
  refine finite_of_list_gen_R P L fun x => ?_
  have hsplit : x = inl x.1 + inr x.2 := Prod.ext (add_zero x.1).symm (zero_add x.2).symm
  rw [hsplit]
  refine Submodule.add_mem _ ?_ ?_
  · have h1 : x.1 ∈ Submodule.span RingR.{u} (sM : Set M) := hsM ▸ Submodule.mem_top
    refine Submodule.span_induction (fun m hm => Submodule.subset_span ?_)
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun r _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ r ha) h1
    exact List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr hm))
  · have h2 : x.2 ∈ Submodule.span RingR.{u} (sN : Set N) := hsN ▸ Submodule.mem_top
    refine Submodule.span_induction (fun n hn => Submodule.subset_span ?_)
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun r _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ r ha) h2
    exact List.mem_append_right _ (List.mem_map_of_mem (Finset.mem_toList.mpr hn))

lemma finite_J2 (m : Module RingR.{u} Vec2.{u})
    (h0 : ∀ (c : BaseK.{u}) (v : Vec2.{u}),
      @SMul.smul _ _ m.toSMul (RingR.ofK c) v = (c * v.1, c * v.2)) :
    Module.Finite RingR.{u} (@ModuleCat.of RingR.{u} _ Vec2.{u} _ m) := by
  let M : ModuleCat.{u} RingR.{u} := @ModuleCat.of RingR.{u} _ Vec2.{u} _ m
  let e0 : M := (1, 0)
  let e1 : M := (0, 1)
  refine finite_of_list_gen_R M [e0, e1] fun x => ?_
  have hx : x = RingR.ofK x.1 • e0 + RingR.ofK x.2 • e1 := by
    change x = @SMul.smul _ _ m.toSMul (RingR.ofK x.1) e0 +
      @SMul.smul _ _ m.toSMul (RingR.ofK x.2) e1
    rw [h0, h0]; exact Prod.ext (by dsimp [e0, e1]; ring) (by dsimp [e0, e1]; ring)
  rw [hx]
  exact Submodule.add_mem _ (mem_span_of_ofK_smul _ (by simp)) (mem_span_of_ofK_smul _ (by simp))

lemma finite_J3 (m : Module RingR.{u} Vec3.{u})
    (h0 : ∀ (c : BaseK.{u}) (v : Vec3.{u}),
      @SMul.smul _ _ m.toSMul (RingR.ofK c) v = (c * v.1, c * v.2.1, c * v.2.2)) :
    Module.Finite RingR.{u} (@ModuleCat.of RingR.{u} _ Vec3.{u} _ m) := by
  let M : ModuleCat.{u} RingR.{u} := @ModuleCat.of RingR.{u} _ Vec3.{u} _ m
  let e0 : M := (1, 0, 0)
  let e1 : M := (0, 1, 0)
  let e2 : M := (0, 0, 1)
  refine finite_of_list_gen_R M [e0, e1, e2] fun x => ?_
  have hx : x = RingR.ofK x.1 • e0 + RingR.ofK x.2.1 • e1 + RingR.ofK x.2.2 • e2 := by
    change x = @SMul.smul _ _ m.toSMul (RingR.ofK x.1) e0 +
      @SMul.smul _ _ m.toSMul (RingR.ofK x.2.1) e1 +
      @SMul.smul _ _ m.toSMul (RingR.ofK x.2.2) e2
    rw [h0, h0, h0]
    exact ext3 (by dsimp [e0, e1, e2]; ring) (by dsimp [e0, e1, e2]; ring)
      (by dsimp [e0, e1, e2]; ring)
  rw [hx]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (mem_span_of_ofK_smul _ (by simp)) (mem_span_of_ofK_smul _ (by simp)))
    (mem_span_of_ofK_smul _ (by simp))

lemma finite_modS2R : Module.Finite RingR.{u} modS2R.{u} :=
  finite_of_prod_R modSR.{u} modSR.{u} finite_modSR finite_modSR

lemma finite_objGm3 : Module.Finite RingR.{u} objGm3.{u} :=
  finite_of_prod_R
    (@ModuleCat.of RingR.{u} _ Vec2.{u} _ modJ2t)
    (@ModuleCat.of RingR.{u} _ Vec2.{u} _ modJ2s)
    (finite_J2 modJ2t fun c v => Prod.ext rfl (by change c * v.2 + 0 * v.1 = c * v.2; ring))
    (finite_J2 modJ2s fun c v => Prod.ext rfl (by change c * v.2 + 0 * v.1 = c * v.2; ring))

lemma finite_objGm2 : Module.Finite RingR.{u} objGm2.{u} :=
  finite_of_prod_R
    (@ModuleCat.of RingR.{u} _ Vec3.{u} _ modJ3t)
    (@ModuleCat.of RingR.{u} _ (Vec3.{u} × RingS.{u}) _
      (@Prod.instModule RingR.{u} Vec3.{u} RingS.{u} _ _ _ modJ3s modSR.isModule))
    (finite_J3 modJ3t fun c v => ext3 rfl (by change c * v.2.1 + 0 * v.1 = _; ring)
      (by change c * v.2.2 + 0 * v.2.1 + 0 * v.1 = _; ring))
    (finite_of_prod_R
      (@ModuleCat.of RingR.{u} _ Vec3.{u} _ modJ3s) modSR.{u}
      (finite_J3 modJ3s fun c v => ext3 rfl (by change c * v.2.1 + 0 * v.1 = _; ring)
        (by change c * v.2.2 + 0 * v.2.1 + 0 * v.1 = _; ring))
      finite_modSR)

/-- Build a 4-term cochain complex concentrated in degrees `-3, -2, -1, 0`. -/
def mk4 {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    (X3 X2 X1 X0 : C) (d3 : X3 ⟶ X2) (d2 : X2 ⟶ X1) (d1 : X1 ⟶ X0)
    (h32 : d3 ≫ d2 = 0) (h21 : d2 ≫ d1 = 0) : CochainComplex C ℤ where
  X
    | -3 => X3
    | -2 => X2
    | -1 => X1
    | 0 => X0
    | _ => 0
  d
    | -3, -2 => d3
    | -2, -1 => d2
    | -1, 0 => d1
    | _, _ => 0
  shape i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    cases i with
    | ofNat m => rfl
    | negSucc m =>
      match m with
      | 0 =>
        cases j with
        | ofNat k => cases k with | zero => exact absurd rfl hij | succ _ => rfl
        | negSucc _ => rfl
      | 1 =>
        cases j with
        | ofNat _ => rfl
        | negSucc k => cases k with | zero => exact absurd rfl hij | succ _ => rfl
      | 2 =>
        cases j with
        | ofNat _ => rfl
        | negSucc k =>
          match k with
          | 0 => rfl
          | 1 => exact absurd rfl hij
          | _ + 2 => rfl
      | _ + 3 => rfl
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.up_Rel] at hij hjk
    have hj : j = i + 1 := hij.symm
    have hk : k = i + 2 := by omega
    subst hj hk
    by_cases h3 : i = -3; · subst h3; exact h32
    by_cases h2 : i = -2; · subst h2; exact h21
    cases i with
    | ofNat _ => exact comp_zero
    | negSucc m =>
      match m with
      | 0 => exact comp_zero
      | 1 => exact absurd rfl h2
      | 2 => exact absurd rfl h3
      | 3 => exact zero_comp
      | _ + 4 => exact zero_comp

lemma isZero_mk4_outside {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C]
    (X3 X2 X1 X0 : C) (d3 : X3 ⟶ X2) (d2 : X2 ⟶ X1) (d1 : X1 ⟶ X0)
    (h32 : d3 ≫ d2 = 0) (h21 : d2 ≫ d1 = 0) (n : ℤ) (hn : n < -3 ∨ 0 < n) :
    IsZero ((mk4 X3 X2 X1 X0 d3 d2 d1 h32 h21).X n) := by
  cases n with
  | ofNat m =>
    cases m with
    | zero => change (0 : ℤ) < -3 ∨ (0 : ℤ) < 0 at hn; omega
    | succ _ => exact Limits.isZero_zero C
  | negSucc m =>
    match m with
    | 0 => change (-1 : ℤ) < -3 ∨ 0 < (-1 : ℤ) at hn; omega
    | 1 => change (-2 : ℤ) < -3 ∨ 0 < (-2 : ℤ) at hn; omega
    | 2 => change (-3 : ℤ) < -3 ∨ 0 < (-3 : ℤ) at hn; omega
    | _ + 3 => exact Limits.isZero_zero C

/-- Differentials of the Koszul complex `F` over `RingS`. -/
def dF2 : ModuleCat.of RingS.{u} RingS.{u} ⟶
    ModuleCat.of RingS.{u} (RingS.{u} × RingS.{u}) :=
  ModuleCat.ofHom
    { toFun := fun c => (tS * c, -(sS * c))
      map_add' := fun x y => Prod.ext (by change tS * (x + y) = tS * x + tS * y; ring)
        (by change -(sS * (x + y)) = -(sS * x) + -(sS * y); ring)
      map_smul' := fun r x => Prod.ext (by change tS * (r * x) = r * (tS * x); ring)
        (by change -(sS * (r * x)) = r * -(sS * x); ring) }

def dF1 : ModuleCat.of RingS.{u} (RingS.{u} × RingS.{u}) ⟶
    ModuleCat.of RingS.{u} RingS.{u} :=
  ModuleCat.ofHom
    { toFun := fun ab => sS * ab.1 + tS * ab.2
      map_add' := fun x y => by
        change sS * (x.1 + y.1) + tS * (x.2 + y.2) = (sS * x.1 + tS * x.2) + (sS * y.1 + tS * y.2)
        ring
      map_smul' := fun r x => by
        change sS * (r * x.1) + tS * (r * x.2) = r * (sS * x.1 + tS * x.2); ring }

lemma dF2_comp_dF1 : dF2.{u} ≫ dF1.{u} = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
  change sS * (tS * c) + tS * -(sS * c) = 0; ring

def koszulF : CochainComplex (ModuleCat.{u} RingS.{u}) ℤ :=
  mk4 0
    (ModuleCat.of RingS.{u} RingS.{u})
    (ModuleCat.of RingS.{u} (RingS.{u} × RingS.{u}))
    (ModuleCat.of RingS.{u} RingS.{u})
    0 dF2 dF1 zero_comp dF2_comp_dF1

lemma subsingleton_of_isZero_mod {A : Type u} [CommRing A] {M : ModuleCat.{u} A} (h : IsZero M) :
    Subsingleton M :=
  ⟨fun x y => by
    have h0 : 𝟙 M = 0 := h.eq_of_src _ _
    calc x = (𝟙 M : M ⟶ M) x := rfl
      _ = (0 : M ⟶ M) x := by rw [h0]
      _ = (0 : M ⟶ M) y := rfl
      _ = (𝟙 M : M ⟶ M) y := by rw [h0]
      _ = y := rfl⟩

lemma finite_of_isZero {A : Type u} [CommRing A] {M : ModuleCat.{u} A} (h : IsZero M) :
    Module.Finite A M := by
  have _ : Subsingleton M := subsingleton_of_isZero_mod h
  refine ⟨⟨∅, eq_top_iff.mpr fun x _ => ?_⟩⟩
  rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _

lemma finite_koszulF (n : ℤ) : Module.Finite RingS.{u} (koszulF.{u}.X n) := by
  by_cases hb : n < -3 ∨ 0 < n
  · exact finite_of_isZero (isZero_mk4_outside _ _ _ _ _ _ _ _ _ n hb)
  · have h3 : n = -3 ∨ n = -2 ∨ n = -1 ∨ n = 0 := by omega
    rcases h3 with rfl | rfl | rfl | rfl
    · exact finite_of_isZero (Limits.isZero_zero _)
    · change Module.Finite RingS.{u} RingS.{u}; infer_instance
    · change Module.Finite RingS.{u} (RingS.{u} × RingS.{u}); infer_instance
    · change Module.Finite RingS.{u} RingS.{u}; infer_instance

/-- Differentials of the direct-summand complex `G` over `RingR`. -/
lemma objGm3_add (x y : objGm3.{u}) : x + y = (x.1 + y.1, x.2 + y.2) := rfl
lemma objGm3_smul (r : RingR.{u}) (x : objGm3.{u}) :
    r • x = (smulJ2 r.ct r.c0 x.1, smulJ2 r.cs r.c0 x.2) := rfl
lemma objGm2_add (x y : objGm2.{u}) : x + y = (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2) := rfl
lemma objGm2_smul (r : RingR.{u}) (x : objGm2.{u}) :
    r • x = (smulJ3 r.ct r.c0 r.ct2 x.1, smulJ3 r.cs r.c0 r.cs2 x.2.1, πRS r * x.2.2) := rfl
lemma objLm1_smul (r : RingR.{u}) (x : objLm1.{u}) :
    r • x = (smulJ3 r.cs r.c0 r.cs2 x.1, smulJ3 r.ct r.c0 r.ct2 x.2) := rfl
lemma objL0_smul (r : RingR.{u}) (x : objL0.{u}) :
    r • x = (smulJ2 r.cs r.c0 x.1, smulJ2 r.ct r.c0 x.2) := rfl

def dG3Fun (ab : objGm3.{u}) : objGm2.{u} :=
  ((0, -ab.1.1, -ab.1.2), (0, -ab.2.1, -ab.2.2), ⟨0, ab.1.1, -ab.2.1, ab.1.2 - ab.2.2⟩)

def dG3 : objGm3.{u} ⟶ objGm2.{u} :=
  mkRLinear dG3Fun
    (fun x y => by
      let fxy := dG3Fun (x + y)
      let fx := dG3Fun x
      let fy := dG3Fun y
      change fxy = (fx.1 + fy.1, fx.2.1 + fy.2.1, fx.2.2 + fy.2.2)
      refine Prod.ext (ext3 ?_ ?_ ?_) (Prod.ext (ext3 ?_ ?_ ?_) (RingS.ext ?_ ?_ ?_ ?_)) <;>
        (dsimp only [fxy, fx, fy, dG3Fun, objGm3_add, Prod.fst_add, Prod.snd_add, RingS.add_def];
         try ring))
    (fun r x => by
      rw [objGm2_smul r (dG3Fun x)]
      simp only [dG3Fun, objGm3_smul, πRS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        RingS.mul_def]
      exact Prod.ext (ext3 (by ring) (by ring) (by ring))
        (Prod.ext (ext3 (by ring) (by ring) (by ring))
          (RingS.ext (by ring) (by ring) (by ring) (by ring))))

def dG2Fun (pqc : objGm2.{u}) : modS2R.{u} :=
  (⟨0, pqc.1.1, 0, pqc.1.2.1⟩ + tS * pqc.2.2,
   ⟨0, 0, pqc.2.1.1, pqc.2.1.2.1⟩ - sS * pqc.2.2)

def dG2 : objGm2.{u} ⟶ modS2R.{u} :=
  mkRLinear dG2Fun
    (fun x y => by
      let fx := dG2Fun x
      let fy := dG2Fun y
      have hxy : dG2Fun (x + y) =
          (⟨0, x.1.1 + y.1.1, 0, x.1.2.1 + y.1.2.1⟩ + tS * (x.2.2 + y.2.2),
           ⟨0, 0, x.2.1.1 + y.2.1.1, x.2.1.2.1 + y.2.1.2.1⟩ - sS * (x.2.2 + y.2.2)) := rfl
      rw [hxy]
      change _ = (fx.1 + fy.1, fx.2 + fy.2)
      simp only [fx, fy, dG2Fun, sS, tS, sR, tR, πRS, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, RingS.add_def, RingS.sub_def, RingS.mul_def]
      exact Prod.ext (RingS.ext (by ring) (by ring) (by ring) (by ring))
        (RingS.ext (by ring) (by ring) (by ring) (by ring)))
    (fun r x => by
      let fx := dG2Fun x
      have hrx : dG2Fun (r • x) =
          (⟨0, r.c0 * x.1.1, 0, r.c0 * x.1.2.1 + r.ct * x.1.1⟩ + tS * (πRS r * x.2.2),
           ⟨0, 0, r.c0 * x.2.1.1, r.c0 * x.2.1.2.1 + r.cs * x.2.1.1⟩ - sS * (πRS r * x.2.2)) := rfl
      rw [hrx]
      change _ = (πRS r * fx.1, πRS r * fx.2)
      simp only [fx, dG2Fun, sS, tS, sR, tR, πRS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        RingS.add_def, RingS.sub_def, RingS.mul_def]
      exact Prod.ext (RingS.ext (by ring) (by ring) (by ring) (by ring))
        (RingS.ext (by ring) (by ring) (by ring) (by ring)))

def dG1 : modS2R.{u} ⟶ modSR.{u} :=
  (ModuleCat.restrictScalars πRS.{u}).map dF1.{u}

lemma dG3_comp_dG2 : dG3.{u} ≫ dG2.{u} = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro ab
  change dG2Fun (dG3Fun ab) = ((0 : RingS.{u}), (0 : RingS.{u}))
  simp only [dG3Fun, dG2Fun, sS, tS, sR, tR, πRS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    RingS.add_def, RingS.sub_def, RingS.mul_def, RingS.zero_def]
  exact Prod.ext (RingS.ext (by ring) (by ring) (by ring) (by ring))
    (RingS.ext (by ring) (by ring) (by ring) (by ring))

lemma dG2_comp_dG1 : dG2.{u} ≫ dG1.{u} = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro pqc
  change sS * (dG2Fun pqc).1 + tS * (dG2Fun pqc).2 = (0 : RingS.{u})
  simp only [dG2Fun, sS, tS, sR, tR, πRS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    RingS.add_def, RingS.sub_def, RingS.mul_def, RingS.zero_def]
  exact RingS.ext (by ring) (by ring) (by ring) (by ring)

def summandG : CochainComplex (ModuleCat.{u} RingR.{u}) ℤ :=
  mk4 objGm3.{u} objGm2.{u} modS2R.{u} modSR.{u} dG3 dG2 dG1 dG3_comp_dG2 dG2_comp_dG1

lemma finite_summandG (n : ℤ) : Module.Finite RingR.{u} (summandG.{u}.X n) := by
  by_cases hb : n < -3 ∨ 0 < n
  · exact finite_of_isZero (isZero_mk4_outside _ _ _ _ _ _ _ _ _ n hb)
  · have h3 : n = -3 ∨ n = -2 ∨ n = -1 ∨ n = 0 := by omega
    rcases h3 with rfl | rfl | rfl | rfl
    · exact finite_objGm3
    · exact finite_objGm2
    · exact finite_modS2R
    · exact finite_modSR

/-- The complementary summand `L = L_1 x L_2` concentrated in degrees `-1, 0`. -/
def dL1 : objLm1.{u} ⟶ objL0.{u} :=
  mkRLinear
    (fun pq => ((pq.1.1, pq.1.2.1), (pq.2.1, pq.2.2.1)))
    (fun _ _ => rfl)
    (fun _ _ => rfl)

def compL : CochainComplex (ModuleCat.{u} RingR.{u}) ℤ :=
  mk4 0
    0
    objLm1.{u} objL0.{u} 0 0 dL1 zero_comp zero_comp

/-- Direct sum complex `GL = G (+) L` and the direct quasi-isomorphism `Phi : pi_* F -> GL`. -/
abbrev resF : CochainComplex (ModuleCat.{u} RingR.{u}) ℤ :=
  ((ModuleCat.restrictScalars πRS.{u}).mapHomologicalComplex (.up ℤ)).obj koszulF.{u}

def toGm2Fun (c : modSR.{u}) : objGm2.{u} := ((0, 0, 0), (0, 0, 0), c)

def toGm2 : modSR.{u} ⟶ objGm2.{u} :=
  mkRLinear toGm2Fun
    (fun x y => by
      rw [objGm2_add (toGm2Fun x) (toGm2Fun y)]
      exact Prod.ext (ext3 (by simp [toGm2Fun]) (by simp [toGm2Fun]) (by simp [toGm2Fun]))
        (Prod.ext (ext3 (by simp [toGm2Fun]) (by simp [toGm2Fun]) (by simp [toGm2Fun])) rfl))
    (fun r c => by
      rw [objGm2_smul r (toGm2Fun c)]
      dsimp only [toGm2Fun]
      exact Prod.ext (ext3 (by ring) (by ring) (by ring))
        (Prod.ext (ext3 (by ring) (by ring) (by ring)) rfl))

def mapToG : resF.{u} ⟶ summandG.{u} where
  f
    | -2 => toGm2.{u}
    | -1 => 𝟙 modS2R.{u}
    | 0 => 𝟙 modSR.{u}
    | _ => 0
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij; subst hij
    by_cases h3 : i = -3
    · subst h3
      exact ((ModuleCat.restrictScalars πRS.{u}).map_isZero (Limits.isZero_zero _)).eq_of_src _ _
    by_cases h2 : i = -2
    · subst h2; apply ModuleCat.hom_ext; apply LinearMap.ext; intro (c : RingS.{u})
      change dG2Fun ((0, 0, 0), (0, 0, 0), c) = (tS * c, -(sS * c))
      simp only [dG2Fun, RingS.add_def, RingS.sub_def, RingS.neg_def]
      exact Prod.ext (RingS.ext (by ring) (by ring) (by ring) (by ring))
        (RingS.ext (by ring) (by ring) (by ring) (by ring))
    by_cases h1 : i = -1
    · subst h1; exact (Category.id_comp _).trans (Category.comp_id _).symm
    by_cases h0 : i = 0
    · subst h0; exact comp_zero.trans zero_comp.symm
    cases i with
    | ofNat m =>
      cases m with
      | zero => exact absurd rfl h0
      | succ _ => exact comp_zero.trans zero_comp.symm
    | negSucc m =>
      match m with
      | 0 => exact absurd rfl h1
      | 1 => exact absurd rfl h2
      | 2 => exact absurd rfl h3
      | 3 => exact zero_comp.trans comp_zero.symm
      | _ + 4 => exact zero_comp.trans comp_zero.symm

def pL1 : modS2R.{u} ⟶ objLm1.{u} :=
  mkRLinear
    (fun ab => ((0, ab.1.c0, ab.1.cs), (0, ab.2.c0, ab.2.ct)))
    (fun _ _ =>
      Prod.ext (ext3 (add_zero 0).symm rfl rfl) (ext3 (add_zero 0).symm rfl rfl))
    (fun r x => by
      let rx1 : RingS.{u} := πRS r * x.1
      let rx2 : RingS.{u} := πRS r * x.2
      change ((0, rx1.c0, rx1.cs), (0, rx2.c0, rx2.ct)) =
        (smulJ3 r.cs r.c0 r.cs2 (0, x.1.c0, x.1.cs),
         smulJ3 r.ct r.c0 r.ct2 (0, x.2.c0, x.2.ct))
      simp only [rx1, rx2, πRS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, RingS.mul_def]
      exact Prod.ext (ext3 (by ring) (by ring) (by ring))
        (ext3 (by ring) (by ring) (by ring)))

def pL0 : modSR.{u} ⟶ objL0.{u} :=
  mkRLinear
    (fun a => ((a.c0, a.cs), (a.c0, a.ct)))
    (fun _ _ => rfl)
    (fun r (x : RingS.{u}) => by
      let rx : RingS.{u} := πRS r * x
      change ((rx.c0, rx.cs), (rx.c0, rx.ct)) =
        (smulJ2 r.cs r.c0 (x.c0, x.cs), smulJ2 r.ct r.c0 (x.c0, x.ct))
      exact Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl rfl))

def mapToL : resF.{u} ⟶ compL.{u} where
  f
    | -1 => pL1.{u}
    | 0 => pL0.{u}
    | _ => 0
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij; subst hij
    by_cases h2 : i = -2
    · subst h2; apply ModuleCat.hom_ext; apply LinearMap.ext; intro (c : RingS.{u})
      let tc : RingS.{u} := tS * c
      let nsc : RingS.{u} := -(sS * c)
      change (((0, 0, 0), (0, 0, 0)) : objLm1.{u}) = ((0, tc.c0, tc.cs), (0, nsc.c0, nsc.ct))
      simp only [tc, nsc, sS, tS, sR, tR, πRS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        RingS.mul_def, RingS.neg_def]
      exact Prod.ext (ext3 rfl (by ring) (by ring)) (ext3 rfl (by ring) (by ring))
    by_cases h1 : i = -1
    · subst h1; apply ModuleCat.hom_ext; apply LinearMap.ext; intro (ab : RingS.{u} × RingS.{u})
      let sab : RingS.{u} := sS * ab.1 + tS * ab.2
      change ((((0 : BaseK.{u}), ab.1.c0), ((0 : BaseK.{u}), ab.2.c0)) : objL0.{u}) =
        (((sab.c0, sab.cs), (sab.c0, sab.ct)) : objL0.{u})
      simp only [sab, sS, tS, sR, tR, πRS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        RingS.add_def, RingS.mul_def]
      exact Prod.ext (Prod.ext (by ring) (by ring)) (Prod.ext (by ring) (by ring))
    by_cases h0 : i = 0
    · subst h0; exact comp_zero.trans zero_comp.symm
    cases i with
    | ofNat m =>
      cases m with
      | zero => exact absurd rfl h0
      | succ _ => exact comp_zero.trans zero_comp.symm
    | negSucc m =>
      match m with
      | 0 => exact absurd rfl h1
      | 1 => exact absurd rfl h2
      | 2 | 3 | _ + 4 => exact zero_comp.trans comp_zero.symm

/-- Explicit coordinates of cycles and boundaries of `F`, `G`, and `L`. -/
lemma dG3_inj {x : objGm3.{u}} (hx : dG3 x = 0) : x = 0 := by
  have h1 : -x.1.1 = 0 := congrArg (fun q : objGm2.{u} => q.1.2.1) hx
  have h2 : -x.1.2 = 0 := congrArg (fun q : objGm2.{u} => q.1.2.2) hx
  have h3 : -x.2.1 = 0 := congrArg (fun q : objGm2.{u} => q.2.1.2.1) hx
  have h4 : -x.2.2 = 0 := congrArg (fun q : objGm2.{u} => q.2.1.2.2) hx
  exact Prod.ext (Prod.ext (neg_eq_zero.mp h1) (neg_eq_zero.mp h2))
    (Prod.ext (neg_eq_zero.mp h3) (neg_eq_zero.mp h4))

lemma ker_dG2 {x : objGm2.{u}} (hx : dG2 x = 0) :
    ∃ (c : BaseK.{u}) (b : objGm3.{u}),
      x = dG3 b + toGm2Fun ⟨0, 0, 0, c⟩ := by
  have h1s := congrArg (fun ab : modS2R.{u} => ab.1.cs) hx
  have h1t := congrArg (fun ab : modS2R.{u} => ab.1.ct) hx
  have h1st := congrArg (fun ab : modS2R.{u} => ab.1.cst) hx
  have h2t := congrArg (fun ab : modS2R.{u} => ab.2.ct) hx
  have h2st := congrArg (fun ab : modS2R.{u} => ab.2.cst) hx
  change x.1.1 + (0 * x.2.2.cs + 0 * x.2.2.c0) = 0 at h1s
  change 0 + (0 * x.2.2.ct + 1 * x.2.2.c0) = 0 at h1t
  change x.1.2.1 + (0 * x.2.2.cst + 0 * x.2.2.ct + 1 * x.2.2.cs + 0 * x.2.2.c0) = 0 at h1st
  change x.2.1.1 + -(0 * x.2.2.ct + 0 * x.2.2.c0) = 0 at h2t
  change x.2.1.2.1 + -(0 * x.2.2.cst + 1 * x.2.2.ct + 0 * x.2.2.cs + 0 * x.2.2.c0) = 0 at h2st
  let c : BaseK.{u} := x.2.2.cst + x.1.2.2 - x.2.1.2.2
  let b : objGm3.{u} := ((-x.1.2.1, -x.1.2.2), (-x.2.1.2.1, -x.2.1.2.2))
  refine ⟨c, b, ?_⟩
  have hp0 : x.1.1 = 0 := by simpa using h1s
  have hc0 : x.2.2.c0 = 0 := by simpa using h1t
  have hcs : x.2.2.cs = -x.1.2.1 := eq_neg_of_add_eq_zero_right (by simpa using h1st)
  have hq0 : x.2.1.1 = 0 := by simpa using h2t
  have hct : x.2.2.ct = x.2.1.2.1 :=
    (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h2st)).symm
  rw [objGm2_add (dG3 b) (toGm2Fun ⟨0, 0, 0, c⟩)]
  change x = ((0, -b.1.1, -b.1.2) + (0, 0, 0), (0, -b.2.1, -b.2.2) + (0, 0, 0),
    ⟨0, b.1.1, -b.2.1, b.1.2 - b.2.2⟩ + ⟨0, 0, 0, c⟩)
  simp only [b, c, RingS.add_def]
  exact Prod.ext (ext3 (by simp [hp0]) (by simp) (by simp))
    (Prod.ext (ext3 (by simp [hq0]) (by simp) (by simp))
      (RingS.ext (by simp [hc0]) (by rw [hcs]; ring) (by rw [hct]; ring) (by ring)))

lemma exactM1_summandG : ExactM1 summandG.{u} := fun z hz => by
  have hs := congrArg (fun a : RingS.{u} => a.cs) hz
  have ht := congrArg (fun a : RingS.{u} => a.ct) hz
  have hst := congrArg (fun a : RingS.{u} => a.cst) hz
  change (0 * z.1.cs + 1 * z.1.c0) + (0 * z.2.cs + 0 * z.2.c0) = 0 at hs
  change (0 * z.1.ct + 0 * z.1.c0) + (0 * z.2.ct + 1 * z.2.c0) = 0 at ht
  change (0 * z.1.cst + 1 * z.1.ct + 0 * z.1.cs + 0 * z.1.c0) +
    (0 * z.2.cst + 0 * z.2.ct + 1 * z.2.cs + 0 * z.2.c0) = 0 at hst
  have h10 : z.1.c0 = 0 := by simpa using hs
  have h20 : z.2.c0 = 0 := by simpa using ht
  have h2s : z.2.cs = -z.1.ct := eq_neg_of_add_eq_zero_right (by simpa using hst)
  let w : objGm2.{u} := ((z.1.cs, z.1.cst, 0), (z.2.ct, z.2.cst, 0), ⟨z.1.ct, 0, 0, 0⟩)
  refine ⟨w, ?_⟩
  change dG2Fun w = z
  simp only [dG2Fun, w, sS, tS, sR, tR, πRS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    RingS.add_def, RingS.sub_def, RingS.mul_def]
  exact Prod.ext (RingS.ext (by simp [h10]) (by ring) (by ring) (by ring))
    (RingS.ext (by simp [h20]) (by rw [h2s]; ring) (by ring) (by ring))

lemma annTM2_summandG : AnnTM2 summandG.{u} := fun (z : objGm2.{u}) hz => by
  obtain ⟨c, b, hzb⟩ := ker_dG2 hz
  let zc : objGm2.{u} := toGm2Fun ⟨0, 0, 0, c⟩
  refine ⟨tR • b, ?_⟩
  have h1 : dG3 (tR • b) = tR • dG3 b := map_smul dG3.hom tR b
  have hz0 : tR • zc = 0 := by
    rw [objGm2_smul]
    change _ = (((0, 0, 0), (0, 0, 0), ⟨0, 0, 0, 0⟩) : objGm2.{u})
    simp only [zc, toGm2Fun, tR, πRS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      RingS.mul_def]
    exact Prod.ext (ext3 (by ring) (by ring) (by ring))
      (Prod.ext (ext3 (by ring) (by ring) (by ring))
        (RingS.ext (by ring) (by ring) (by ring) (by ring)))
  have h2 : tR • z = tR • dG3 b := by
    rw [hzb, smul_add]; change tR • dG3 b + tR • zc = tR • dG3 b; rw [hz0, add_zero]
  exact h1.trans h2.symm

lemma annS0_summandG : AnnS0 summandG.{u} := fun (z : RingS.{u}) _ => by
  refine ⟨((z, (0 : RingS.{u})) : modS2R.{u}), ?_⟩
  change sS * z + tS * 0 = πRS sR * z
  simp [sS]

lemma st_not_in_im_dG3 :
    ¬ ∃ b : objGm3.{u}, dG3 b = (((0, 0, 0), (0, 0, 0), ⟨0, 0, 0, 1⟩) : objGm2.{u}) := by
  rintro ⟨b, hb⟩
  have h1 : b.1.2 = 0 := neg_eq_zero.mp (congrArg (fun q : objGm2.{u} => q.1.2.2) hb)
  have h2 : b.2.2 = 0 := neg_eq_zero.mp (congrArg (fun q : objGm2.{u} => q.2.1.2.2) hb)
  have h3 : b.1.2 - b.2.2 = 1 := congrArg (fun q : objGm2.{u} => q.2.2.cst) hb
  rw [h1, h2, sub_zero] at h3
  exact zero_ne_one h3

lemma not_hasZeroQ1_summandG : ¬ HasZeroQ1 summandG.{u} := fun h => by
  let e0 : RingS.{u} := ⟨1, 0, 0, 0⟩
  let es : modS2R.{u} := (⟨1, 0, 0, 0⟩, 0)
  let w1 : objGm2.{u} := ((1, 0, 0), (0, 0, 0), 0)
  have hw : IsQ1Witness summandG.{u} e0 es (0 : modS2R.{u}) w1 (0 : objGm2.{u}) := by
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · change sS * es.1 + tS * es.2 = πRS sR * e0
      simp only [es, e0, sS, tS, sR, tR, πRS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        RingS.zero_def, RingS.add_def, RingS.mul_def]
      exact RingS.ext (by ring) (by ring) (by ring) (by ring)
    · change sS * (0 : RingS.{u}) + tS * (0 : RingS.{u}) = πRS (sR ^ 2) * e0
      rw [πRS_sR_sq, mul_zero, mul_zero, add_zero, zero_mul]
    · change dG2Fun w1 = (πRS sR * e0 - 0, πRS sR * (0 : RingS.{u}) - 0)
      simp only [sub_zero, mul_zero, dG2Fun, w1, e0, sS, tS, sR, tR, πRS, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, RingS.zero_def, RingS.add_def, RingS.sub_def,
        RingS.mul_def]
      exact Prod.ext (RingS.ext (by ring) (by ring) (by ring) (by ring))
        (RingS.ext (by ring) (by ring) (by ring) (by ring))
    · change dG2 (0 : objGm2.{u}) = tR • (0 : modS2R.{u})
      rw [map_zero dG2.hom, smul_zero]
  obtain ⟨(b : objGm3.{u}), hb⟩ := h e0 es (0 : modS2R.{u}) w1 (0 : objGm2.{u}) hw
  have hq : (tR ^ 2) • w1 = (((0, 0, 1), (0, 0, 0), 0) : objGm2.{u}) := by
    rw [tR_sq, objGm2_smul]
    simp only [w1, πRS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, RingS.zero_def,
      RingS.mul_def]
    exact Prod.ext (ext3 (by ring) (by ring) (by ring))
      (Prod.ext (ext3 (by ring) (by ring) (by ring))
        (RingS.ext (by ring) (by ring) (by ring) (by ring)))
  have hb' : dG3 b = (((0, 0, 1), (0, 0, 0), 0) : objGm2.{u}) := by
    have h0 : dG3 b = (tR ^ 2) • w1 + tR • (0 : objGm2.{u}) := hb
    rw [smul_zero, add_zero, hq] at h0; exact h0
  let b' : objGm3.{u} := ((0, 1), (0, 0))
  refine st_not_in_im_dG3.{u} ⟨b + b', ?_⟩
  have hadd : dG3 (b + b') = dG3 b + dG3 b' := map_add dG3.hom b b'
  rw [hadd, hb', objGm2_add (((0, 0, 1), (0, 0, 0), 0) : objGm2.{u}) (dG3 b')]
  change ((0, 0, 1) + (0, -b'.1.1, -b'.1.2), (0, 0, 0) + (0, -b'.2.1, -b'.2.2),
    (0 : RingS.{u}) + ⟨0, b'.1.1, -b'.2.1, b'.1.2 - b'.2.2⟩) = _
  simp only [b', Prod.mk_add_mk, zero_add]
  exact Prod.ext (ext3 (by ring) (by ring) (by ring))
    (Prod.ext (ext3 (by ring) (by ring) (by ring))
      (RingS.ext rfl rfl (by ring) (by ring)))

/-- Direct product complex `GL = G x L` in `CochainComplex (ModuleCat RingR) Z`. -/
def objGLm1 : ModuleCat.{u} RingR.{u} :=
  @ModuleCat.of RingR.{u} _ (modS2R.{u} × objLm1.{u}) _
    (@Prod.instModule RingR.{u} modS2R.{u} objLm1.{u} _ _ _ modS2R.isModule objLm1.isModule)

def objGL0 : ModuleCat.{u} RingR.{u} :=
  @ModuleCat.of RingR.{u} _ (modSR.{u} × objL0.{u}) _
    (@Prod.instModule RingR.{u} modSR.{u} objL0.{u} _ _ _ modSR.isModule objL0.isModule)

def prodGL : CochainComplex (ModuleCat.{u} RingR.{u}) ℤ :=
  mk4 objGm3.{u} objGm2.{u} objGLm1.{u} objGL0.{u}
    dG3
    (mkRLinear (fun x => (dG2 x, 0)) (fun x y => Prod.ext (map_add dG2.hom x y) (add_zero 0).symm)
      (fun r x => Prod.ext (map_smul dG2.hom r x) (smul_zero r).symm))
    (mkRLinear (fun x => (dG1 x.1, dL1 x.2))
      (fun x y => Prod.ext (map_add dG1.hom x.1 y.1) (map_add dL1.hom x.2 y.2))
      (fun r x => Prod.ext (map_smul dG1.hom r x.1) (map_smul dL1.hom r x.2)))
    (by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact Prod.ext (ConcreteCategory.congr_hom dG3_comp_dG2 x) rfl)
    (by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
      exact Prod.ext (ConcreteCategory.congr_hom dG2_comp_dG1 x) (map_zero dL1.hom))

def inlGL : summandG.{u} ⟶ prodGL.{u} where
  f
    | -3 => 𝟙 objGm3.{u}
    | -2 => 𝟙 objGm2.{u}
    | -1 => mkRLinear (fun x => (x, 0)) (fun _ _ => Prod.ext rfl (add_zero 0).symm)
        (fun r _ => Prod.ext rfl (smul_zero r).symm)
    | 0 => mkRLinear (fun x => (x, 0)) (fun _ _ => Prod.ext rfl (add_zero 0).symm)
        (fun r _ => Prod.ext rfl (smul_zero r).symm)
    | _ => 0
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij; subst hij
    by_cases h3 : i = -3; · subst h3; rfl
    by_cases h2 : i = -2; · subst h2; rfl
    by_cases h1 : i = -1
    · subst h1; apply ModuleCat.hom_ext; apply LinearMap.ext; intro _
      exact Prod.ext rfl (map_zero dL1.hom).symm
    by_cases h0 : i = 0; · subst h0; exact comp_zero.trans zero_comp.symm
    cases i with
    | ofNat m =>
      cases m with | zero => exact absurd rfl h0 | succ _ => exact comp_zero.trans zero_comp.symm
    | negSucc m =>
      match m with
      | 0 => exact absurd rfl h1
      | 1 => exact absurd rfl h2
      | 2 => exact absurd rfl h3
      | 3 => exact (Limits.isZero_zero _).eq_of_src _ _
      | _ + 4 => exact (Limits.isZero_zero _).eq_of_src _ _

def fstGL : prodGL.{u} ⟶ summandG.{u} where
  f
    | -3 => 𝟙 objGm3.{u}
    | -2 => 𝟙 objGm2.{u}
    | -1 => mkRLinear (fun x => x.1) (fun _ _ => rfl) (fun _ _ => rfl)
    | 0 => mkRLinear (fun x => x.1) (fun _ _ => rfl) (fun _ _ => rfl)
    | _ => 0
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij; subst hij
    by_cases h3 : i = -3; · subst h3; rfl
    by_cases h2 : i = -2; · subst h2; rfl
    by_cases h1 : i = -1; · subst h1; rfl
    by_cases h0 : i = 0; · subst h0; exact comp_zero.trans zero_comp.symm
    cases i with
    | ofNat m =>
      cases m with | zero => exact absurd rfl h0 | succ _ => exact comp_zero.trans zero_comp.symm
    | negSucc m =>
      match m with
      | 0 => exact absurd rfl h1
      | 1 => exact absurd rfl h2
      | 2 => exact absurd rfl h3
      | 3 => exact (Limits.isZero_zero _).eq_of_src _ _
      | _ + 4 => exact (Limits.isZero_zero _).eq_of_src _ _

lemma inlGL_comp_fstGL : inlGL.{u} ≫ fstGL.{u} = 𝟙 summandG.{u} := by
  refine HomologicalComplex.hom_ext _ _ (fun n => ?_)
  by_cases hb : n < -3 ∨ 0 < n
  · exact (isZero_mk4_outside _ _ _ _ _ _ _ _ _ n hb).eq_of_src _ _
  · have h3 : n = -3 ∨ n = -2 ∨ n = -1 ∨ n = 0 := by omega
    rcases h3 with rfl | rfl | rfl | rfl
    · exact Category.id_comp (𝟙 objGm3.{u})
    · exact Category.id_comp (𝟙 objGm2.{u})
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl
    · apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl

def phiGL : resF.{u} ⟶ prodGL.{u} where
  f
    | -2 => mapToG.{u}.f (-2)
    | -1 => mkRLinear (fun x => (x, pL1 x)) (fun x y => Prod.ext rfl (map_add pL1.hom x y))
        (fun r x => Prod.ext rfl (map_smul pL1.hom r x))
    | 0 => mkRLinear (fun x => (x, pL0 x)) (fun x y => Prod.ext rfl (map_add pL0.hom x y))
        (fun r x => Prod.ext rfl (map_smul pL0.hom r x))
    | _ => 0
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij; subst hij
    by_cases h3 : i = -3
    · subst h3
      exact ((ModuleCat.restrictScalars πRS.{u}).map_isZero (Limits.isZero_zero _)).eq_of_src _ _
    by_cases h2 : i = -2
    · subst h2; apply ModuleCat.hom_ext; apply LinearMap.ext; intro c
      refine Prod.ext ?_ ?_
      · exact hom_comm_apply mapToG (-2) (-1) c
      · exact hom_comm_apply mapToL (-2) (-1) c
    by_cases h1 : i = -1
    · subst h1; apply ModuleCat.hom_ext; apply LinearMap.ext; intro ab
      refine Prod.ext rfl ?_
      exact hom_comm_apply mapToL (-1) 0 ab
    by_cases h0 : i = 0; · subst h0; exact comp_zero.trans zero_comp.symm
    cases i with
    | ofNat m =>
      cases m with | zero => exact absurd rfl h0 | succ _ => exact comp_zero.trans zero_comp.symm
    | negSucc m =>
      match m with
      | 0 => exact absurd rfl h1
      | 1 => exact absurd rfl h2
      | 2 => exact absurd rfl h3
      | 3 =>
        exact ((ModuleCat.restrictScalars πRS.{u}).map_isZero (Limits.isZero_zero _)).eq_of_src _ _
      | _ + 4 =>
        exact ((ModuleCat.restrictScalars πRS.{u}).map_isZero (Limits.isZero_zero _)).eq_of_src _ _

lemma quasiIso_phiGL : QuasiIso phiGL.{u} := by
  refine moduleCat_quasiIso_of_spec phiGL fun n => ?_
  by_cases h3 : n = -3
  · subst h3
    have _ : Subsingleton (resF.{u}.X (-3)) := subsingleton_of_isZero_mod
      ((ModuleCat.restrictScalars πRS.{u}).map_isZero (Limits.isZero_zero _))
    refine ⟨fun _ _ _ => ⟨0, Subsingleton.elim _ _⟩, fun (z₂ : objGm3.{u}) hz₂ => ?_⟩
    have hz0 : z₂ = 0 := dG3_inj hz₂
    subst hz0
    exact ⟨0, 0, rfl, by
      change (0 : objGm3.{u}) = (0 : objGm3.{u}) - (0 : objGm3.{u}); rw [sub_self]⟩
  by_cases h2 : n = -2
  · subst h2
    have hkerF : ∀ c : RingS.{u}, dF2 c = 0 → c = ⟨0, 0, 0, c.cst⟩ := fun c hc => by
      have h1t := congrArg (fun ab : RingS.{u} × RingS.{u} => ab.1.ct) hc
      have h1st := congrArg (fun ab : RingS.{u} × RingS.{u} => ab.1.cst) hc
      have h2st := congrArg (fun ab : RingS.{u} × RingS.{u} => ab.2.cst) hc
      change 0 * c.ct + 1 * c.c0 = 0 at h1t
      change 0 * c.cst + 0 * c.ct + 1 * c.cs + 0 * c.c0 = 0 at h1st
      change -(0 * c.cst + 1 * c.ct + 0 * c.cs + 0 * c.c0) = 0 at h2st
      exact RingS.ext (by simpa using h1t) (by simpa using h1st) (by simpa using h2st) rfl
    refine ⟨fun (z : RingS.{u}) hz ⟨(b₂ : objGm3.{u}), hb₂⟩ => ?_,
      fun (z₂ : objGm2.{u}) hz₂ => ?_⟩
    · have hzc := hkerF z hz
      have h1 : b₂.1.2 = 0 := neg_eq_zero.mp (congrArg (fun q : objGm2.{u} => q.1.2.2) hb₂)
      have h2 : b₂.2.2 = 0 := neg_eq_zero.mp (congrArg (fun q : objGm2.{u} => q.2.1.2.2) hb₂)
      have h3 : b₂.1.2 - b₂.2.2 = z.cst := congrArg (fun q : objGm2.{u} => q.2.2.cst) hb₂
      rw [h1, h2, sub_zero] at h3
      exact ⟨0, by change (0 : RingS.{u}) = z; rw [hzc, ← h3]; rfl⟩
    · obtain ⟨c, b, hzb⟩ := ker_dG2 (congrArg (fun p : objGLm1.{u} => p.1) hz₂)
      let z₁ : RingS.{u} := ⟨0, 0, 0, c⟩
      have hz₁ : dF2 z₁ = 0 := by
        change (tS * z₁, -(sS * z₁)) = ((0 : RingS.{u}), (0 : RingS.{u}))
        simp only [z₁, sS, tS, sR, tR, πRS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          RingS.zero_def, RingS.mul_def, RingS.neg_def]
        exact Prod.ext (RingS.ext (by ring) (by ring) (by ring) (by ring))
          (RingS.ext (by ring) (by ring) (by ring) (by ring))
      exact ⟨z₁, b, hz₁, by
        change dG3 b = z₂ - toGm2Fun z₁
        rw [hzb, add_sub_cancel_right]⟩
  by_cases h1 : n = -1
  · subst h1
    refine ⟨fun (z : modS2R.{u}) hz ⟨(b₂ : objGm2.{u}), hb₂⟩ => ?_,
      fun (z₂ : objGLm1.{u}) hz₂ => ?_⟩
    · have hp : pL1 z = 0 := (congrArg (fun p : objGLm1.{u} => p.2) hb₂).symm
      have h10 : z.1.c0 = 0 := by exact congrArg (fun q : objLm1.{u} => q.1.2.1) hp
      have h1s : z.1.cs = 0 := by exact congrArg (fun q : objLm1.{u} => q.1.2.2) hp
      have h20 : z.2.c0 = 0 := by exact congrArg (fun q : objLm1.{u} => q.2.2.1) hp
      have h2t : z.2.ct = 0 := by exact congrArg (fun q : objLm1.{u} => q.2.2.2) hp
      have hst := congrArg (fun a : RingS.{u} => a.cst) hz
      change (0 * z.1.cst + 1 * z.1.ct + 0 * z.1.cs + 0 * z.1.c0) +
        (0 * z.2.cst + 0 * z.2.ct + 1 * z.2.cs + 0 * z.2.c0) = 0 at hst
      have h2s : z.2.cs = -z.1.ct := eq_neg_of_add_eq_zero_right (by simpa using hst)
      let b₁ : RingS.{u} := ⟨z.1.ct, z.1.cst, -z.2.cst, 0⟩
      refine ⟨b₁, ?_⟩
      change (tS * b₁, -(sS * b₁)) = z
      simp only [b₁, sS, tS, sR, tR, πRS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        RingS.mul_def, RingS.neg_def]
      exact Prod.ext (RingS.ext (by simp [h10]) (by simp [h1s]) (by ring) (by ring))
        (RingS.ext (by simp [h20]) (by rw [h2s]; ring) (by simp [h2t]) (by ring))
    · have hzG : dG1 z₂.1 = 0 := congrArg (fun p : objGL0.{u} => p.1) hz₂
      have hzL : dL1 z₂.2 = 0 := congrArg (fun p : objGL0.{u} => p.2) hz₂
      have hl10 : z₂.2.1.1 = 0 := congrArg (fun q : objL0.{u} => q.1.1) hzL
      have hl11 : z₂.2.1.2.1 = 0 := congrArg (fun q : objL0.{u} => q.1.2) hzL
      have hl20 : z₂.2.2.1 = 0 := congrArg (fun q : objL0.{u} => q.2.1) hzL
      have hl21 : z₂.2.2.2.1 = 0 := congrArg (fun q : objL0.{u} => q.2.2) hzL
      let z₁ : modS2R.{u} := (⟨0, z₂.2.1.2.2, 0, 0⟩, ⟨0, 0, z₂.2.2.2.2, 0⟩)
      have hz₁ : dG1 z₁ = 0 := by
        change sS * z₁.1 + tS * z₁.2 = (0 : RingS.{u})
        simp only [z₁, sS, tS, sR, tR, πRS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          RingS.zero_def, RingS.add_def, RingS.mul_def]
        exact RingS.ext (by ring) (by ring) (by ring) (by ring)
      have hdiff0 : dG1 (z₂.1 - z₁) = 0 := by rw [map_sub, hzG, hz₁, sub_self]
      obtain ⟨w, hw⟩ := exactM1_summandG (z₂.1 - z₁) hdiff0
      refine ⟨z₁, w, hz₁, Prod.ext hw ?_⟩
      change (0 : objLm1.{u}) = z₂.2 - pL1 z₁
      exact Prod.ext
        (ext3 (by change 0 = z₂.2.1.1 - 0; simp [hl10])
          (by change 0 = z₂.2.1.2.1 - z₁.1.c0; simp [z₁, hl11])
          (by change 0 = z₂.2.1.2.2 - z₁.1.cs; simp [z₁]))
        (ext3 (by change 0 = z₂.2.2.1 - 0; simp [hl20])
          (by change 0 = z₂.2.2.2.1 - z₁.2.c0; simp [z₁, hl21])
          (by change 0 = z₂.2.2.2.2 - z₁.2.ct; simp [z₁]))
  by_cases h0 : n = 0
  · subst h0
    have himF : ∀ a : RingS.{u}, a.c0 = 0 → ∃ ab : RingS.{u} × RingS.{u}, dF1 ab = a :=
      fun a ha => ⟨(⟨a.cs, 0, a.cst, 0⟩, ⟨a.ct, 0, 0, 0⟩), by
        change sS * ⟨a.cs, 0, a.cst, 0⟩ + tS * ⟨a.ct, 0, 0, 0⟩ = a
        simp only [sS, tS, sR, tR, πRS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          RingS.add_def, RingS.mul_def]
        exact RingS.ext (by simp [ha]) (by ring) (by ring) (by ring)⟩
    refine ⟨fun (z : RingS.{u}) _ ⟨(b₂ : objGLm1.{u}), hb₂⟩ => ?_,
      fun (z₂ : objGL0.{u}) _ => ?_⟩
    · have hz0 : z.c0 = 0 := by
        have hc := congrArg (fun a : RingS.{u} => a.c0) (congrArg (fun p : objGL0.{u} => p.1) hb₂)
        change (0 * b₂.1.1.c0) + (0 * b₂.1.2.c0) = z.c0 at hc
        simpa using hc.symm
      exact himF z hz0
    · let z₁ : RingS.{u} := ⟨z₂.1.c0, 0, 0, 0⟩
      let a₁ : RingS.{u} := z₂.1
      obtain ⟨ab, hab⟩ := himF (a₁ - z₁) (by change a₁.c0 + -z₁.c0 = 0; simp [a₁, z₁])
      let pq : objLm1.{u} :=
        ((z₂.2.1.1 - z₂.1.c0, z₂.2.1.2, 0), (z₂.2.2.1 - z₂.1.c0, z₂.2.2.2, 0))
      refine ⟨z₁, ((ab, pq) : objGLm1.{u}), rfl, Prod.ext hab ?_⟩
      change ((pq.1.1, pq.1.2.1), (pq.2.1, pq.2.2.1)) =
        (z₂.2.1 - (z₁.c0, z₁.cs), z₂.2.2 - (z₁.c0, z₁.ct))
      exact Prod.ext (Prod.ext rfl (by simp [pq, z₁])) (Prod.ext rfl (by simp [pq, z₁]))
  · have hbnd : n < -3 ∨ 0 < n := by omega
    have _ : Subsingleton (resF.{u}.X n) := subsingleton_of_isZero_mod
      ((ModuleCat.restrictScalars πRS.{u}).map_isZero
        (isZero_mk4_outside _ _ _ _ _ _ _ _ _ n hbnd))
    have _ : Subsingleton (prodGL.{u}.X n) :=
      subsingleton_of_isZero_mod (isZero_mk4_outside _ _ _ _ _ _ _ _ _ n hbnd)
    exact ⟨fun _ _ _ => ⟨0, Subsingleton.elim _ _⟩,
      fun _ _ => ⟨0, 0, map_zero _, Subsingleton.elim _ _⟩⟩

theorem disproof_univ : ¬ (type_of% @OMA.S_mo_390224.main.{u}) := fun hmain => by
  let X : Scheme.{u} := Spec (CommRingCat.of RingR.{u})
  let Y : Scheme.{u} := Spec (CommRingCat.of RingS.{u})
  let i : Y ⟶ X := Spec.map (CommRingCat.ofHom πRS.{u})
  have _ : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective _ πRS_surjective
  let _ : HasDerivedCategory.{u + 1} X.Modules := HasDerivedCategory.standard X.Modules
  let _ : HasDerivedCategory.{u + 1} Y.Modules := HasDerivedCategory.standard Y.Modules
  let _ : HasDerivedCategory.{u + 1} (ModuleCat.{u} RingR.{u}) :=
    HasDerivedCategory.standard (ModuleCat.{u} RingR.{u})
  let EX := specModulesEquiv.{u} RingR.isUnit_or_cube_zero.{u}
  let EY := specModulesEquiv.{u} RingS.isUnit_or_cube_zero.{u}
  let FY : CochainComplex Y.Modules ℤ :=
    (EY.functor.mapHomologicalComplex (.up ℤ)).obj koszulF.{u}
  have hFY : IsBoundedCoherent Y (DerivedCategory.Q.obj FY) :=
    isBoundedCoherent_of_finite_complex.{u} RingS.isUnit_or_cube_zero.{u} koszulF.{u}
      finite_koszulF (-3) 0 (isZero_mk4_outside _ _ _ _ _ _ _ _ _)
  let GX_c : CochainComplex X.Modules ℤ :=
    (EX.functor.mapHomologicalComplex (.up ℤ)).obj summandG.{u}
  let GX : DerivedCategory X.Modules := DerivedCategory.Q.obj GX_c
  have hGX : IsBoundedCoherent X GX :=
    isBoundedCoherent_of_finite_complex.{u} RingR.isUnit_or_cube_zero.{u} summandG.{u}
      finite_summandG (-3) 0 (isZero_mk4_outside _ _ _ _ _ _ _ _ _)
  let pushFY : CochainComplex X.Modules ℤ :=
    ((Scheme.Modules.pushforward i).mapHomologicalComplex (.up ℤ)).obj FY
  let αPush : EY.functor ⋙ Scheme.Modules.pushforward i ≅
      ModuleCat.restrictScalars πRS.{u} ⋙ EX.functor :=
    (Functor.rightUnitor _).symm ≪≫
      Functor.isoWhiskerLeft (EY.functor ⋙ Scheme.Modules.pushforward i) EX.counitIso.symm ≪≫
      Functor.associator EY.functor (Scheme.Modules.pushforward i) (EX.inverse ⋙ EX.functor) ≪≫
      Functor.isoWhiskerLeft EY.functor
        ((Functor.associator (Scheme.Modules.pushforward i) EX.inverse EX.functor).symm ≪≫
          Functor.isoWhiskerRight pushforward_comp_specΓ_iso.{u} EX.functor ≪≫
          Functor.associator EY.inverse (ModuleCat.restrictScalars πRS.{u}) EX.functor) ≪≫
      (Functor.associator EY.functor EY.inverse
        (ModuleCat.restrictScalars πRS.{u} ⋙ EX.functor)).symm ≪≫
      Functor.isoWhiskerRight EY.unitIso.symm _ ≪≫
      Functor.leftUnitor (ModuleCat.restrictScalars πRS.{u} ⋙ EX.functor)
  let isoPushRes : (EX.functor.mapHomologicalComplex (.up ℤ)).obj resF.{u} ≅ pushFY :=
    (NatIso.mapHomologicalComplex αPush.symm (.up ℤ)).app koszulF.{u}
  have _ : QuasiIso phiGL.{u} := quasiIso_phiGL.{u}
  have _ : EX.functor.Additive := Functor.additive_of_preserves_binary_products EX.functor
  have _ : EX.inverse.Additive := Functor.additive_of_preserves_binary_products EX.inverse
  have _ : Functor.PreservesHomology EX.functor := inferInstance
  have _ : Functor.PreservesHomology EX.inverse := inferInstance
  let mapPhi := (EX.functor.mapHomologicalComplex (.up ℤ)).map phiGL.{u}
  have _ : QuasiIso mapPhi :=
    HomologicalComplex.quasiIso_map_of_preservesHomology phiGL.{u} EX.functor
  have _ : IsIso (DerivedCategory.Q.map mapPhi) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ mapPhi).mpr inferInstance
  let isoPhi : DerivedCategory.Q.obj pushFY ≅
      DerivedCategory.Q.obj ((EX.functor.mapHomologicalComplex (.up ℤ)).obj prodGL.{u}) :=
    (DerivedCategory.Q.mapIso isoPushRes).symm ≪≫ asIso (DerivedCategory.Q.map mapPhi)
  have hsum : IsDirectSummand GX (derivedPushforwardObj i FY) := by
    let mInl := (EX.functor.mapHomologicalComplex (.up ℤ)).map inlGL.{u}
    let mFst := (EX.functor.mapHomologicalComplex (.up ℤ)).map fstGL.{u}
    let sMap : GX ⟶ derivedPushforwardObj i FY := DerivedCategory.Q.map mInl ≫ isoPhi.inv
    let rMap : derivedPushforwardObj i FY ⟶ GX := isoPhi.hom ≫ DerivedCategory.Q.map mFst
    refine ⟨sMap, rMap, ?_⟩
    calc (DerivedCategory.Q.map mInl ≫ isoPhi.inv) ≫ (isoPhi.hom ≫ DerivedCategory.Q.map mFst)
        = DerivedCategory.Q.map mInl ≫ (isoPhi.inv ≫ isoPhi.hom) ≫ DerivedCategory.Q.map mFst := by
          simp only [Category.assoc]
      _ = DerivedCategory.Q.map mInl ≫ DerivedCategory.Q.map mFst := by
          rw [isoPhi.inv_hom_id, Category.id_comp]
      _ = DerivedCategory.Q.map (mInl ≫ mFst) := (DerivedCategory.Q.map_comp mInl mFst).symm
      _ = DerivedCategory.Q.map
            ((EX.functor.mapHomologicalComplex (.up ℤ)).map (inlGL.{u} ≫ fstGL.{u})) :=
          congrArg DerivedCategory.Q.map
            ((EX.functor.mapHomologicalComplex (.up ℤ)).map_comp inlGL.{u} fstGL.{u}).symm
      _ = 𝟙 GX := by
          rw [inlGL_comp_fstGL, (EX.functor.mapHomologicalComplex (.up ℤ)).map_id,
            DerivedCategory.Q.map_id]
  obtain ⟨F', _, ⟨isoGF'⟩⟩ := hmain X Y i FY hFY GX hGX hsum
  let K' : CochainComplex (ModuleCat.{u} RingS.{u}) ℤ :=
    (EY.inverse.mapHomologicalComplex (.up ℤ)).obj F'
  let resK' : CochainComplex (ModuleCat.{u} RingR.{u}) ℤ :=
    ((ModuleCat.restrictScalars πRS.{u}).mapHomologicalComplex (.up ℤ)).obj K'
  have _ : EX.inverse.Additive :=
    { map_add := fun {_ _ _ _} => by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro _; rfl }
  let DΓ := EX.inverse.mapDerivedCategory
  let facΓ := EX.inverse.mapDerivedCategoryFactors
  let iso1 : DerivedCategory.Q.obj summandG.{u} ≅ DΓ.obj GX :=
    DerivedCategory.Q.mapIso
      ((NatIso.mapHomologicalComplex EX.unitIso (.up ℤ)).app summandG.{u}) ≪≫
      (facΓ.app GX_c).symm
  let pushF' : CochainComplex X.Modules ℤ :=
    ((Scheme.Modules.pushforward i).mapHomologicalComplex (.up ℤ)).obj F'
  let pIso : Scheme.Modules.pushforward i ⋙ EX.inverse ≅
      EY.inverse ⋙ ModuleCat.restrictScalars πRS.{u} := pushforward_comp_specΓ_iso.{u}
  have _ : (Scheme.Modules.pushforward i ⋙ EX.inverse).PreservesZeroMorphisms := inferInstance
  have _ : (EY.inverse ⋙ ModuleCat.restrictScalars πRS.{u}).PreservesZeroMorphisms := inferInstance
  let iso2 : DΓ.obj (derivedPushforwardObj i F') ≅ DerivedCategory.Q.obj resK' :=
    facΓ.app pushF' ≪≫
      DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex pIso (.up ℤ)).app F')
  let isoMod : DerivedCategory.Q.obj summandG.{u} ≅ DerivedCategory.Q.obj resK' :=
    iso1 ≪≫ DΓ.mapIso isoGF' ≪≫ iso2
  have hsK' : AnnS0 resK' := annS0_of_derivedIso isoMod annS0_summandG
  have hexK' : ExactM1 resK' := by
    obtain ⟨Y0, g, s, hs, hfac⟩ := DerivedCategory.left_fac isoMod.hom
    have hg_iso : IsIso (DerivedCategory.Q.map g) := by
      have : DerivedCategory.Q.map g = isoMod.hom ≫ DerivedCategory.Q.map s := by
        rw [hfac, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      rw [this]; infer_instance
    have _ : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso _ s).mp hs
    have _ : QuasiIso g := (DerivedCategory.isIso_Q_map_iff_quasiIso _ g).mp hg_iso
    exact (exactM1_iff_of_quasiIso s).mpr ((exactM1_iff_of_quasiIso g).mp exactM1_summandG)
  have hannK' : AnnTM2 resK' := by
    obtain ⟨Y0, g, s, hs, hfac⟩ := DerivedCategory.left_fac isoMod.hom
    have hg_iso : IsIso (DerivedCategory.Q.map g) := by
      have : DerivedCategory.Q.map g = isoMod.hom ≫ DerivedCategory.Q.map s := by
        rw [hfac, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
      rw [this]; infer_instance
    have _ : QuasiIso s := (DerivedCategory.isIso_Q_map_iff_quasiIso _ s).mp hs
    have _ : QuasiIso g := (DerivedCategory.isIso_Q_map_iff_quasiIso _ g).mp hg_iso
    exact (annTM2_iff_of_quasiIso s).mpr ((annTM2_iff_of_quasiIso g).mp annTM2_summandG)
  have hqK' : HasZeroQ1 resK' := hasZeroQ1_of_restrictScalars K' hexK' hannK'
  have hqG : HasZeroQ1 summandG.{u} :=
    hasZeroQ1_of_derivedIso isoMod exactM1_summandG annTM2_summandG hsK' hqK'
  exact not_hasZeroQ1_summandG hqG

end

end MO390224Proof

/-- Negative answer to MathOverflow 390224: in general, a direct summand `G` in `D^b(X)` of the
pushforward `i_*(F)` of an object `F` in `D^b(Y)` along a closed immersion `i : Y -> X` of
Noetherian schemes need not be isomorphic to `i_*(F')` for any object `F'` of `D^b(Y)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390224.main) :=
  MO390224Proof.disproof_univ
