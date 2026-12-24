import Mathlib

/-!
# How order of divisor with support at infinity is changed at reduction?

Source: https://mathoverflow.net/questions/229029

Let `D ∈ ℤ[t]` be a squarefree polynomial of even positive degree `2 * d` whose leading
coefficient is a square `a^2` in `ℚˣ`. Consider the hyperelliptic curve `C : y^2 = D(t)`
over `ℚ` with its two rational points at infinity `∞₊` and `∞₋`, and for an odd prime `p`
of good reduction (meaning `p ≠ 2`, `deg(D mod p) = deg(D)`, and `D mod p` is squarefree
in `𝔽_p[t]`), its reduction `C_p : y^2 = (D mod p)(t)` over `𝔽_p = ZMod p`.

The coordinate ring of the affine curve `C \ {∞₊, ∞₋}` over a field `k` of characteristic
not `2` is `A = k[t, y] / (y^2 - D(t))`, formalized here as `HypRing k D`, with function
field `K = FractionRing (HypRing k D)`. The two `k`-rational points at infinity `∞₊, ∞₋`
correspond to the two discrete valuations `ordInfPlus` and `ordInfMinus` obtained by
expanding `t = s⁻¹` and `y = ± s⁻ᵈ u(s)` in `k((s))`, where `u(s) ∈ k[[s]]` is the unique
formal power series square root of `s^(2d) D(s⁻¹)` with constant term `a`.

A positive multiple `m * (∞₊ - ∞₋)` is principal in `Jac(C)` precisely when there exists a
nonzero rational function `f ∈ Kˣ` having neither zeros nor poles at any finite closed point
(i.e. `f` and `f⁻¹` lie in the local ring `A_𝔭` at every maximal ideal `𝔭` of `A`) and
satisfying `ord_{∞₊}(f) = m` and `ord_{∞₋}(f) = -m`. The divisor class `[∞₊ - ∞₋]` has
order `n` in `Jac(C)` if `n` is the least positive integer with this property.

We state Jing Yu's claim (On Arithmetic of Hyperelliptic Curves, p. 5):
1. All but finitely many primes `p` are odd primes of good reduction for `D`.
2. If `[∞₊ - ∞₋]` has order `n` in `Jac(C)` and `p ∤ n`, then `[∞₊ - ∞₋]` also has
   order `n` in `Jac(C_p)`.
-/

open scoped Polynomial

noncomputable section

namespace OMA.S_mo_229029

/-- The coordinate ring `R[t, y] / (y^2 - D(t))` of the affine hyperelliptic curve
`y^2 = D(t)` over a commutative ring `R`, represented as pairs `(u, v)` for `u + v * y`. -/
structure HypRing (R : Type*) [CommRing R] (D : R[X]) where
  u : R[X]
  v : R[X]

namespace HypRing

variable {R : Type*} [CommRing R] {D : R[X]}

instance : Zero (HypRing R D) := ⟨⟨0, 0⟩⟩
instance : One (HypRing R D) := ⟨⟨1, 0⟩⟩
instance : Add (HypRing R D) := ⟨fun x y => ⟨x.u + y.u, x.v + y.v⟩⟩
instance : Neg (HypRing R D) := ⟨fun x => ⟨-x.u, -x.v⟩⟩
instance : Sub (HypRing R D) := ⟨fun x y => ⟨x.u - y.u, x.v - y.v⟩⟩
instance : Mul (HypRing R D) :=
  ⟨fun x y => ⟨x.u * y.u + D * x.v * y.v, x.u * y.v + x.v * y.u⟩⟩

instance : CommRing (HypRing R D) where
  add_assoc a b c := by
    cases a; cases b; cases c
    exact congrArg₂ HypRing.mk (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := by
    cases a
    exact congrArg₂ HypRing.mk (zero_add _) (zero_add _)
  add_zero a := by
    cases a
    exact congrArg₂ HypRing.mk (add_zero _) (add_zero _)
  nsmul := nsmulRec
  add_comm a b := by
    cases a; cases b
    exact congrArg₂ HypRing.mk (add_comm _ _) (add_comm _ _)
  zsmul := zsmulRec
  sub_eq_add_neg a b := by
    cases a; cases b
    exact congrArg₂ HypRing.mk (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel a := by
    cases a
    exact congrArg₂ HypRing.mk (neg_add_cancel _) (neg_add_cancel _)
  mul_assoc a b c := by
    cases a; cases b; cases c
    refine congrArg₂ HypRing.mk ?_ ?_
    · show (_ * _ + D * _ * _) * _ + D * (_ * _ + _ * _) * _ =
        _ * (_ * _ + D * _ * _) + D * _ * (_ * _ + _ * _)
      ring
    · show (_ * _ + D * _ * _) * _ + (_ * _ + _ * _) * _ =
        _ * (_ * _ + _ * _) + _ * (_ * _ + D * _ * _)
      ring
  zero_mul a := by
    cases a
    refine congrArg₂ HypRing.mk ?_ ?_
    · show 0 * _ + D * 0 * _ = 0; ring
    · show 0 * _ + 0 * _ = 0; ring
  mul_zero a := by
    cases a
    refine congrArg₂ HypRing.mk ?_ ?_
    · show _ * 0 + D * _ * 0 = 0; ring
    · show _ * 0 + _ * 0 = 0; ring
  one_mul a := by
    cases a
    refine congrArg₂ HypRing.mk ?_ ?_
    · show 1 * _ + D * 0 * _ = _; ring
    · show 1 * _ + 0 * _ = _; ring
  mul_one a := by
    cases a
    refine congrArg₂ HypRing.mk ?_ ?_
    · show _ * 1 + D * _ * 0 = _; ring
    · show _ * 0 + _ * 1 = _; ring
  left_distrib a b c := by
    cases a; cases b; cases c
    refine congrArg₂ HypRing.mk ?_ ?_
    · show _ * (_ + _) + D * _ * (_ + _) =
        (_ * _ + D * _ * _) + (_ * _ + D * _ * _)
      ring
    · show _ * (_ + _) + _ * (_ + _) =
        (_ * _ + _ * _) + (_ * _ + _ * _)
      ring
  right_distrib a b c := by
    cases a; cases b; cases c
    refine congrArg₂ HypRing.mk ?_ ?_
    · show (_ + _) * _ + D * (_ + _) * _ =
        (_ * _ + D * _ * _) + (_ * _ + D * _ * _)
      ring
    · show (_ + _) * _ + (_ + _) * _ =
        (_ * _ + _ * _) + (_ * _ + _ * _)
      ring
  mul_comm a b := by
    cases a; cases b
    exact congrArg₂ HypRing.mk (by ring) (by ring)

end HypRing

/-- The shifted reciprocal formal power series `s^M * P(s⁻¹)` for a polynomial `P`. -/
def shiftRecip {R : Type*} [CommRing R] (M : ℕ) (P : R[X]) : PowerSeries R :=
  PowerSeries.mk fun i => if i ≤ M then P.coeff (M - i) else 0

/-- Coefficient recursion for the unique formal power series square root `u(s) ∈ R[[s]]`
of `s^(2d) D(s⁻¹)` with constant term `a`, given an inverse `inv2a` of `2 * a`. -/
def sqrtRecipCoeff {R : Type*} [CommRing R] (D : R[X]) (d : ℕ) (a inv2a : R) : ℕ → R
  | 0 => a
  | n + 1 =>
    inv2a * ((if n + 1 ≤ 2 * d then D.coeff (2 * d - (n + 1)) else 0) -
      ∑ j ∈ (Finset.Ioo 0 (n + 1)).attach,
        have _ : j.1 < n + 1 := (Finset.mem_Ioo.mp j.2).2
        have _ : n + 1 - j.1 < n + 1 := Nat.sub_lt (Nat.succ_pos n) (Finset.mem_Ioo.mp j.2).1
        sqrtRecipCoeff D d a inv2a j.1 * sqrtRecipCoeff D d a inv2a (n + 1 - j.1))

/-- The formal power series square root `u(s) ∈ R[[s]]` of `s^(2d) D(s⁻¹)` with `u(0) = a`. -/
def sqrtRecip {R : Type*} [CommRing R] (D : R[X]) (d : ℕ) (a inv2a : R) : PowerSeries R :=
  PowerSeries.mk (sqrtRecipCoeff D d a inv2a)

/-- Expansion `s^M (u(s⁻¹) + v(s⁻¹) s⁻ᵈ sqrtRecip(s))` at the point `∞₊`. -/
def evalPlus {R : Type*} [CommRing R] (D : R[X]) (d : ℕ) (a inv2a : R) (M : ℕ)
    (g : HypRing R D) : PowerSeries R :=
  shiftRecip M g.u + shiftRecip (M - d) g.v * sqrtRecip D d a inv2a

/-- Expansion `s^M (u(s⁻¹) - v(s⁻¹) s⁻ᵈ sqrtRecip(s))` at the point `∞₋`. -/
def evalMinus {R : Type*} [CommRing R] (D : R[X]) (d : ℕ) (a inv2a : R) (M : ℕ)
    (g : HypRing R D) : PowerSeries R :=
  shiftRecip M g.u - shiftRecip (M - d) g.v * sqrtRecip D d a inv2a

/-- Degree bound `max(deg u, deg v + d)` for `g = u + v * y ∈ HypRing R D`. -/
noncomputable def hypDeg {R : Type*} [CommRing R] {D : R[X]} (d : ℕ) (g : HypRing R D) : ℕ :=
  max g.u.natDegree (g.v.natDegree + d)

/-- Order of vanishing at `∞₊` for a nonzero element of `HypRing k D`. -/
noncomputable def ordInfPlusRing (k : Type*) [Field k] (D : k[X]) (d : ℕ) (a : k)
    (g : HypRing k D) : ℤ :=
  let M := hypDeg d g
  ((evalPlus D d a (2 * a)⁻¹ M g).order.toNat : ℤ) - (M : ℤ)

/-- Order of vanishing at `∞₋` for a nonzero element of `HypRing k D`. -/
noncomputable def ordInfMinusRing (k : Type*) [Field k] (D : k[X]) (d : ℕ) (a : k)
    (g : HypRing k D) : ℤ :=
  let M := hypDeg d g
  ((evalMinus D d a (2 * a)⁻¹ M g).order.toNat : ℤ) - (M : ℤ)

/-- An element `f` of the function field `K = FractionRing (HypRing k D)` belongs to the
local ring `A_𝔭` at a maximal ideal `𝔭` of `A = HypRing k D`. -/
def MemLocalRing (k : Type*) [Field k] (D : k[X])
    (m : Ideal (HypRing k D)) (f : FractionRing (HypRing k D)) : Prop :=
  ∃ x s : HypRing k D, s ∉ m ∧
    algebraMap (HypRing k D) (FractionRing (HypRing k D)) s * f =
      algebraMap (HypRing k D) (FractionRing (HypRing k D)) x

/-- The divisor `n * (∞₊ - ∞₋)` is principal on the smooth projective hyperelliptic curve
`y^2 = D(t)` over `k`, i.e. there exists a unit `f ∈ Kˣ` with neither zeros nor poles at any
finite point (maximal ideal of `HypRing k D`) and with orders `n` at `∞₊` and `-n` at `∞₋`. -/
def IsPrincipalInftyMul (k : Type*) [Field k] (D : k[X]) (d : ℕ) (a : k) (n : ℕ) : Prop :=
  ∃ f g : FractionRing (HypRing k D),
    f * g = 1 ∧
    (∀ m : Ideal (HypRing k D), m.IsMaximal →
      MemLocalRing k D m f ∧ MemLocalRing k D m g) ∧
    ∃ n₁ n₂ : HypRing k D, n₁ ≠ 0 ∧ n₂ ≠ 0 ∧
      algebraMap (HypRing k D) (FractionRing (HypRing k D)) n₂ * f =
        algebraMap (HypRing k D) (FractionRing (HypRing k D)) n₁ ∧
      ordInfPlusRing k D d a n₁ - ordInfPlusRing k D d a n₂ = (n : ℤ) ∧
      ordInfMinusRing k D d a n₁ - ordInfMinusRing k D d a n₂ = -(n : ℤ)

/-- The divisor class `[∞₊ - ∞₋]` has order `n` in `Jac(C)` over `k`. -/
def InftyDivisorOrder (k : Type*) [Field k] (D : k[X]) (d : ℕ) (a : k) (n : ℕ) : Prop :=
  0 < n ∧
  IsPrincipalInftyMul k D d a n ∧
  ∀ m : ℕ, 0 < m → m < n → ¬ IsPrincipalInftyMul k D d a m

/-- An odd prime `p` is a prime of good reduction for `y^2 = D(t)` if `p ≠ 2`, reducing `D`
modulo `p` preserves its degree, and `D mod p` is squarefree in `(ZMod p)[X]`. -/
def IsOddGoodReduction (D : ℤ[X]) (p : ℕ) : Prop :=
  p ≠ 2 ∧
  (D.map (Int.castRingHom (ZMod p))).natDegree = D.natDegree ∧
  Squarefree (D.map (Int.castRingHom (ZMod p)))

theorem main :
    ∀ (D : ℤ[X]) (d : ℕ) (a : ℚ),
      0 < d →
      D.natDegree = 2 * d →
      Squarefree (D.map (Int.castRingHom ℚ)) →
      a ≠ 0 →
      (D.map (Int.castRingHom ℚ)).leadingCoeff = a ^ 2 →
      ({p : ℕ | p.Prime ∧ ¬ IsOddGoodReduction D p}).Finite ∧
      ∀ (p : ℕ) [Fact p.Prime] (ap : ZMod p) (n : ℕ),
        IsOddGoodReduction D p →
        ap ≠ 0 →
        (D.map (Int.castRingHom (ZMod p))).leadingCoeff = ap ^ 2 →
        InftyDivisorOrder ℚ (D.map (Int.castRingHom ℚ)) d a n →
        ¬ (p ∣ n) →
        InftyDivisorOrder (ZMod p) (D.map (Int.castRingHom (ZMod p))) d ap n := by
  sorry

end OMA.S_mo_229029
