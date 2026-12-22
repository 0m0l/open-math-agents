import Mathlib.Init

namespace OMA.S_mo_361572

/-!
# Smooth Oriented 4-Manifold Bounding the 3-Torus with Any Diagonal SL_2 Representation (MO 361572)

Fix `x, y, z ∈ C^*` and let `M = T^3 = S^1 × S^1 × S^1` with diagonal representation
`ρ : π_1(M) → SL_2(C)` mapping the three generators to `diag(x, x^{-1})`, `diag(y, y^{-1})`,
and `diag(z, z^{-1})`.

We construct an explicit smooth compact oriented 4-manifold `W` bounding `T^3` — namely the
`T^2`-bundle over the punctured torus `Σ_{1,1}` with orientation-preserving monodromy
`(M_a, M_b) = (I_2, -I_2) ∈ SL_2(Z)` (whose boundary monodromy `[I_2, -I_2] = I_2` is trivial,
so `∂W = S^1 × T^2 = T^3`). Its fundamental group is the explicit semidirect product
`π_1(W) = Z^2 ⋊ F_2`, with boundary inclusion `ι : Z^3 → π_1(W)` sending
`e_1 ↦ [a, b]`, `e_2 ↦ β`, `e_3 ↦ δ`.
-/

/-- First-principles group structure. -/
structure Grp : Type 1 where
  G : Type
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_left_inv : ∀ a : G, mul (inv a) a = one

/-- Group homomorphism. -/
structure GrpHom (G H : Grp) : Type where
  toFun : G.G → H.G
  map_mul : ∀ x y : G.G, toFun (G.mul x y) = H.mul (toFun x) (toFun y)

/-- Abelian group predicate. -/
def isAbelian (G : Grp) : Prop :=
  ∀ x y : G.G, G.mul x y = G.mul y x

/-- Natural power in a group. -/
def Grp.npow (G : Grp) (g : G.G) : Nat → G.G
  | 0 => G.one
  | n + 1 => G.mul g (G.npow g n)

/-- Integer power in a group. -/
def Grp.zpow (G : Grp) (g : G.G) : Int → G.G
  | Int.ofNat n => G.npow g n
  | Int.negSucc n => G.inv (G.npow g (n + 1))

/-- Group commutator `[x, y] = x y x^{-1} y^{-1}`. -/
def Grp.comm (G : Grp) (x y : G.G) : G.G :=
  G.mul (G.mul x y) (G.mul (G.inv x) (G.inv y))

/-- Fundamental group `π_1(T^3) = Z^3` of the 3-torus. -/
def Z3Grp : Grp where
  G := Int × Int × Int
  one := (0, 0, 0)
  mul := fun (a1, a2, a3) (b1, b2, b3) => (a1 + b1, a2 + b2, a3 + b3)
  inv := fun (a1, a2, a3) => (-a1, -a2, -a3)
  mul_assoc := by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩
    exact Prod.ext (Int.add_assoc a1 b1 c1) (Prod.ext (Int.add_assoc a2 b2 c2) (Int.add_assoc a3 b3 c3))
  one_mul := by
    rintro ⟨a1, a2, a3⟩
    exact Prod.ext (Int.zero_add a1) (Prod.ext (Int.zero_add a2) (Int.zero_add a3))
  mul_left_inv := by
    rintro ⟨a1, a2, a3⟩
    exact Prod.ext (Int.add_left_neg a1) (Prod.ext (Int.add_left_neg a2) (Int.add_left_neg a3))

/-- First standard generator `e_1 = (1, 0, 0)` of `π_1(T^3) = Z^3`. -/
def z3e1 : Z3Grp.G := (1, 0, 0)

/-- Second standard generator `e_2 = (0, 1, 0)` of `π_1(T^3) = Z^3`. -/
def z3e2 : Z3Grp.G := (0, 1, 0)

/-- Third standard generator `e_3 = (0, 0, 1)` of `π_1(T^3) = Z^3`. -/
def z3e3 : Z3Grp.G := (0, 0, 1)

/-- First-principles commutative ring. -/
structure CommRingData : Type 1 where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

/-- Invertible element (unit) in a commutative ring `R`. -/
structure UnitElem (R : CommRingData) : Type where
  val : R.R
  inv : R.R
  mul_inv : R.mul val inv = R.one

/-- `2 × 2` matrix in `SL_2(R)` with determinant `a d - b c = 1`. -/
structure SL2Mat (R : CommRingData) : Type where
  a : R.R
  b : R.R
  c : R.R
  d : R.R
  det_eq_one : R.add (R.mul a d) (R.neg (R.mul b c)) = R.one

/-- Identity matrix in `SL_2(R)`. -/
def sl2One (R : CommRingData) : SL2Mat R where
  a := R.one
  b := R.zero
  c := R.zero
  d := R.one
  det_eq_one := by
    have hzm : ∀ x : R.R, R.mul R.zero x = R.zero := by
      intro x
      have h1 := R.left_distrib x R.zero R.zero
      rw [R.zero_add] at h1
      have h2 := congrArg (R.add (R.neg (R.mul x R.zero))) h1
      rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
      rw [R.mul_comm, ← h2]
    have hneg0 : R.neg R.zero = R.zero := by
      have h := R.add_left_neg R.zero; rw [R.add_comm, R.zero_add] at h; exact h
    rw [R.one_mul, hzm, hneg0, R.add_comm, R.zero_add]

/-- Matrix multiplication in `SL_2(R)`. -/
def sl2Mul (R : CommRingData) (X Y : SL2Mat R) : SL2Mat R where
  a := R.add (R.mul X.a Y.a) (R.mul X.b Y.c)
  b := R.add (R.mul X.a Y.b) (R.mul X.b Y.d)
  c := R.add (R.mul X.c Y.a) (R.mul X.d Y.c)
  d := R.add (R.mul X.c Y.b) (R.mul X.d Y.d)
  det_eq_one := by
    have hzm : ∀ x : R.R, R.mul R.zero x = R.zero := by
      intro x
      have h1 := R.left_distrib x R.zero R.zero
      rw [R.zero_add] at h1
      have h2 := congrArg (R.add (R.neg (R.mul x R.zero))) h1
      rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
      rw [R.mul_comm, ← h2]
    have hnm : ∀ a b : R.R, R.neg (R.mul a b) = R.mul (R.neg a) b := by
      intro a b
      have h1 : R.add (R.mul (R.neg a) b) (R.mul a b) = R.zero := by
        rw [R.mul_comm (R.neg a) b, R.mul_comm a b, ← R.left_distrib, R.add_left_neg, R.mul_comm, hzm]
      have h2 := congrArg (fun z => R.add z (R.neg (R.mul a b))) h1
      rw [R.zero_add, R.add_assoc, R.add_comm (R.mul a b) (R.neg (R.mul a b)), R.add_left_neg,
          R.add_comm _ R.zero, R.zero_add] at h2
      exact h2.symm
    have hna : ∀ a b : R.R, R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
      intro a b
      have h1 : R.add (R.add (R.neg a) (R.neg b)) (R.add a b) = R.zero := by
        rw [R.add_assoc, ← R.add_assoc (R.neg b) a b, R.add_comm (R.neg b) a,
            R.add_assoc a (R.neg b) b, R.add_left_neg, R.add_comm a R.zero, R.zero_add, R.add_left_neg]
      have h2 := congrArg (fun z => R.add z (R.neg (R.add a b))) h1
      rw [R.zero_add, R.add_assoc, R.add_comm (R.add a b) (R.neg (R.add a b)), R.add_left_neg,
          R.add_comm _ R.zero, R.zero_add] at h2
      exact h2.symm
    have hnn : ∀ a : R.R, R.neg (R.neg a) = a := by
      intro a
      have h1 : R.add a (R.neg a) = R.zero := by rw [R.add_comm, R.add_left_neg]
      have h2 := congrArg (fun z => R.add z (R.neg (R.neg a))) h1
      rw [R.zero_add, R.add_assoc, R.add_comm (R.neg a), R.add_left_neg,
          R.add_comm a R.zero, R.zero_add] at h2
      exact h2.symm
    have hrd : ∀ a b c : R.R, R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
      intro a b c; rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
    have hmul_neg : ∀ u v : R.R, R.mul u (R.neg v) = R.neg (R.mul u v) := by
      intro u v; rw [R.mul_comm, ← hnm, R.mul_comm]
    have hadd4 : ∀ p q r s : R.R,
        R.add (R.add p q) (R.add r s) = R.add (R.add p r) (R.add q s) := by
      intro p q r s
      rw [R.add_assoc, ← R.add_assoc q r s, R.add_comm q r, R.add_assoc r q s, ← R.add_assoc]
    have hcancel : ∀ u v w : R.R, R.add (R.add u v) (R.add (R.neg u) w) = R.add v w := by
      intro u v w
      rw [hadd4, R.add_comm u (R.neg u), R.add_left_neg, R.zero_add]
    have hdet :
        R.add (R.mul (R.add (R.mul X.a Y.a) (R.mul X.b Y.c))
                     (R.add (R.mul X.c Y.b) (R.mul X.d Y.d)))
              (R.neg (R.mul (R.add (R.mul X.a Y.b) (R.mul X.b Y.d))
                            (R.add (R.mul X.c Y.a) (R.mul X.d Y.c)))) =
        R.mul (R.add (R.mul X.a X.d) (R.neg (R.mul X.b X.c)))
              (R.add (R.mul Y.a Y.d) (R.neg (R.mul Y.b Y.c))) := by
      have h1 : R.mul (R.mul X.a Y.a) (R.mul X.c Y.b) = R.mul (R.mul X.a Y.b) (R.mul X.c Y.a) := by
        rw [R.mul_assoc, ← R.mul_assoc Y.a X.c Y.b, R.mul_comm Y.a X.c,
            R.mul_assoc X.c Y.a Y.b, R.mul_comm Y.a Y.b, ← R.mul_assoc X.c Y.b Y.a,
            R.mul_comm X.c Y.b, R.mul_assoc Y.b X.c Y.a, ← R.mul_assoc]
      have h2 : R.mul (R.mul X.b Y.c) (R.mul X.d Y.d) = R.mul (R.mul X.b Y.d) (R.mul X.d Y.c) := by
        rw [R.mul_assoc, ← R.mul_assoc Y.c X.d Y.d, R.mul_comm Y.c X.d,
            R.mul_assoc X.d Y.c Y.d, R.mul_comm Y.c Y.d, ← R.mul_assoc X.d Y.d Y.c,
            R.mul_comm X.d Y.d, R.mul_assoc Y.d X.d Y.c, ← R.mul_assoc]
      have h3 : R.mul (R.mul X.a Y.a) (R.mul X.d Y.d) = R.mul (R.mul X.a X.d) (R.mul Y.a Y.d) := by
        rw [R.mul_assoc, ← R.mul_assoc Y.a X.d Y.d, R.mul_comm Y.a X.d, R.mul_assoc, ← R.mul_assoc]
      have h4 : R.mul (R.mul X.b Y.c) (R.mul X.c Y.b) = R.mul (R.mul X.b X.c) (R.mul Y.b Y.c) := by
        rw [R.mul_assoc, ← R.mul_assoc Y.c X.c Y.b, R.mul_comm Y.c X.c,
            R.mul_assoc X.c Y.c Y.b, R.mul_comm Y.c Y.b, ← R.mul_assoc]
      have h5 : R.mul (R.mul X.a Y.b) (R.mul X.d Y.c) = R.mul (R.mul X.a X.d) (R.mul Y.b Y.c) := by
        rw [R.mul_assoc, ← R.mul_assoc Y.b X.d Y.c, R.mul_comm Y.b X.d, R.mul_assoc, ← R.mul_assoc]
      have h6 : R.mul (R.mul X.b Y.d) (R.mul X.c Y.a) = R.mul (R.mul X.b X.c) (R.mul Y.a Y.d) := by
        rw [R.mul_assoc, ← R.mul_assoc Y.d X.c Y.a, R.mul_comm Y.d X.c,
            R.mul_assoc X.c Y.d Y.a, R.mul_comm Y.d Y.a, ← R.mul_assoc]
      rw [hrd, R.left_distrib, R.left_distrib, hrd, R.left_distrib, R.left_distrib]
      rw [hna, hna, hna, h1, h2, h3, h4, h5, h6]
      rw [hadd4, hcancel,
          R.add_comm (R.mul (R.mul X.b X.c) (R.mul Y.b Y.c)) (R.mul (R.mul X.b Y.d) (R.mul X.d Y.c)),
          R.add_comm (R.neg (R.mul (R.mul X.b X.c) (R.mul Y.a Y.d))) (R.neg (R.mul (R.mul X.b Y.d) (R.mul X.d Y.c))),
          hcancel]
      rw [hrd, R.left_distrib, R.left_distrib, hmul_neg, ← hnm, hmul_neg, ← hnm, hnn]
      rw [hadd4, R.add_comm (R.neg (R.mul (R.mul X.b X.c) (R.mul Y.a Y.d))) (R.mul (R.mul X.b X.c) (R.mul Y.b Y.c))]; exact hadd4 _ _ _ _
    rw [hdet, X.det_eq_one, Y.det_eq_one, R.one_mul]

/-- Matrix inverse in `SL_2(R)`. -/
def sl2Inv (R : CommRingData) (X : SL2Mat R) : SL2Mat R where
  a := X.d
  b := R.neg X.b
  c := R.neg X.c
  d := X.a
  det_eq_one := by
    have hzm : ∀ x : R.R, R.mul R.zero x = R.zero := by
      intro x
      have h1 := R.left_distrib x R.zero R.zero
      rw [R.zero_add] at h1
      have h2 := congrArg (R.add (R.neg (R.mul x R.zero))) h1
      rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
      rw [R.mul_comm, ← h2]
    have hnm : ∀ a b : R.R, R.neg (R.mul a b) = R.mul (R.neg a) b := by
      intro a b
      have h1 : R.add (R.mul (R.neg a) b) (R.mul a b) = R.zero := by
        rw [R.mul_comm (R.neg a) b, R.mul_comm a b, ← R.left_distrib, R.add_left_neg, R.mul_comm, hzm]
      have h2 := congrArg (fun z => R.add z (R.neg (R.mul a b))) h1
      rw [R.zero_add, R.add_assoc, R.add_comm (R.mul a b) (R.neg (R.mul a b)), R.add_left_neg,
          R.add_comm _ R.zero, R.zero_add] at h2
      exact h2.symm
    have hnn : ∀ a : R.R, R.neg (R.neg a) = a := by
      intro a
      have h1 : R.add a (R.neg a) = R.zero := by rw [R.add_comm, R.add_left_neg]
      have h2 := congrArg (fun z => R.add z (R.neg (R.neg a))) h1
      rw [R.zero_add, R.add_assoc, R.add_comm (R.neg a), R.add_left_neg,
          R.add_comm a R.zero, R.zero_add] at h2
      exact h2.symm
    have hmul_neg : ∀ u v : R.R, R.mul u (R.neg v) = R.neg (R.mul u v) := by
      intro u v; rw [R.mul_comm, ← hnm, R.mul_comm]
    rw [R.mul_comm X.d X.a, ← hnm, hmul_neg, hnn]
    exact X.det_eq_one

/-- The special linear group `SL_2(R)`. -/
def SL2Grp (R : CommRingData) : Grp where
  G := SL2Mat R
  one := sl2One R
  mul := sl2Mul R
  inv := sl2Inv R
  mul_assoc := by
    have hrd : ∀ a b c : R.R, R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
      intro a b c; rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]
    have hadd4 : ∀ p q r s : R.R,
        R.add (R.add p q) (R.add r s) = R.add (R.add p r) (R.add q s) := by
      intro p q r s
      rw [R.add_assoc, ← R.add_assoc q r s, R.add_comm q r, R.add_assoc r q s, ← R.add_assoc]
    have hcell : ∀ x1 x2 y1 y2 y3 y4 z1 z2 : R.R,
        R.add (R.mul (R.add (R.mul x1 y1) (R.mul x2 y3)) z1)
              (R.mul (R.add (R.mul x1 y2) (R.mul x2 y4)) z2) =
        R.add (R.mul x1 (R.add (R.mul y1 z1) (R.mul y2 z2)))
              (R.mul x2 (R.add (R.mul y3 z1) (R.mul y4 z2))) := by
      intro x1 x2 y1 y2 y3 y4 z1 z2
      rw [hrd, hrd, R.left_distrib, R.left_distrib]
      rw [R.mul_assoc, R.mul_assoc, R.mul_assoc, R.mul_assoc, hadd4]
    intro X Y Z; cases X; cases Y; cases Z
    simp only [sl2Mul, SL2Mat.mk.injEq]
    exact ⟨hcell _ _ _ _ _ _ _ _, hcell _ _ _ _ _ _ _ _, hcell _ _ _ _ _ _ _ _, hcell _ _ _ _ _ _ _ _⟩
  one_mul := by
    have hzm : ∀ x : R.R, R.mul R.zero x = R.zero := by
      intro x
      have h1 := R.left_distrib x R.zero R.zero
      rw [R.zero_add] at h1
      have h2 := congrArg (R.add (R.neg (R.mul x R.zero))) h1
      rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
      rw [R.mul_comm, ← h2]
    intro X; cases X
    simp only [sl2One, sl2Mul, SL2Mat.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [R.one_mul, hzm, R.add_comm, R.zero_add]
    · rw [R.one_mul, hzm, R.add_comm, R.zero_add]
    · rw [hzm, R.one_mul, R.zero_add]
    · rw [hzm, R.one_mul, R.zero_add]
  mul_left_inv := by
    have hzm : ∀ x : R.R, R.mul R.zero x = R.zero := by
      intro x
      have h1 := R.left_distrib x R.zero R.zero
      rw [R.zero_add] at h1
      have h2 := congrArg (R.add (R.neg (R.mul x R.zero))) h1
      rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
      rw [R.mul_comm, ← h2]
    have hnm : ∀ a b : R.R, R.neg (R.mul a b) = R.mul (R.neg a) b := by
      intro a b
      have h1 : R.add (R.mul (R.neg a) b) (R.mul a b) = R.zero := by
        rw [R.mul_comm (R.neg a) b, R.mul_comm a b, ← R.left_distrib, R.add_left_neg, R.mul_comm, hzm]
      have h2 := congrArg (fun z => R.add z (R.neg (R.mul a b))) h1
      rw [R.zero_add, R.add_assoc, R.add_comm (R.mul a b) (R.neg (R.mul a b)), R.add_left_neg,
          R.add_comm _ R.zero, R.zero_add] at h2
      exact h2.symm
    intro X; cases X with | mk a b c d hdet =>
    simp only [sl2Inv, sl2Mul, sl2One, SL2Mat.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [R.mul_comm d a, ← hnm]; exact hdet
    · rw [R.mul_comm d b, ← hnm, R.add_comm, R.add_left_neg]
    · rw [← hnm, R.mul_comm a c, R.add_left_neg]
    · rw [← hnm, R.mul_comm c b, R.add_comm]; exact hdet

/-- Diagonal matrix `diag(x, x^{-1}) ∈ SL_2(R)` for a unit `x ∈ R^*`. -/
def diagMat (R : CommRingData) (x : UnitElem R) : SL2Mat R where
  a := x.val
  b := R.zero
  c := R.zero
  d := x.inv
  det_eq_one := by
    have hzm : ∀ z : R.R, R.mul R.zero z = R.zero := by
      intro z
      have h1 := R.left_distrib z R.zero R.zero
      rw [R.zero_add] at h1
      have h2 := congrArg (R.add (R.neg (R.mul z R.zero))) h1
      rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
      rw [R.mul_comm, ← h2]
    have hneg0 : R.neg R.zero = R.zero := by
      have h := R.add_left_neg R.zero; rw [R.add_comm, R.zero_add] at h; exact h
    rw [x.mul_inv, hzm, hneg0, R.add_comm, R.zero_add]

/-- Diagonal representation `ρ_{x,y,z} : π_1(T^3) → SL_2(R)`. -/
def diagT3Rep (R : CommRingData) (x y z : UnitElem R) : GrpHom Z3Grp (SL2Grp R) where
  toFun := fun (k1, k2, k3) =>
    (SL2Grp R).mul
      ((SL2Grp R).mul ((SL2Grp R).zpow (diagMat R x) k1) ((SL2Grp R).zpow (diagMat R y) k2))
      ((SL2Grp R).zpow (diagMat R z) k3)
  map_mul := by
    have hzm : ∀ w : R.R, R.mul R.zero w = R.zero := by
      intro w
      have h1 := R.left_distrib w R.zero R.zero
      rw [R.zero_add] at h1
      have h2 := congrArg (R.add (R.neg (R.mul w R.zero))) h1
      rw [R.add_left_neg, ← R.add_assoc, R.add_left_neg, R.zero_add] at h2
      rw [R.mul_comm, ← h2]
    have hdiag_comm : ∀ u v : UnitElem R,
        (SL2Grp R).mul (diagMat R u) (diagMat R v) = (SL2Grp R).mul (diagMat R v) (diagMat R u) := by
      intro u v
      simp only [SL2Grp, sl2Mul, diagMat, SL2Mat.mk.injEq]
      exact ⟨by rw [R.mul_comm u.val v.val],
             by rw [hzm, hzm, R.mul_comm u.val R.zero, hzm, R.mul_comm v.val R.zero, hzm],
             by rw [hzm, hzm, R.mul_comm u.inv R.zero, hzm, R.mul_comm v.inv R.zero, hzm],
             by rw [R.mul_comm u.inv v.inv]⟩
    have hmul_right_inv : ∀ (G : Grp) (g : G.G), G.mul g (G.inv g) = G.one := by
      intro G g
      let e := G.mul g (G.inv g)
      have hee : G.mul e e = e := by
        show G.mul (G.mul g (G.inv g)) (G.mul g (G.inv g)) = G.mul g (G.inv g)
        rw [G.mul_assoc g (G.inv g) (G.mul g (G.inv g)), ← G.mul_assoc (G.inv g) g (G.inv g),
            G.mul_left_inv, G.one_mul]
      have h1 := congrArg (G.mul (G.inv e)) hee
      rw [← G.mul_assoc, G.mul_left_inv, G.one_mul] at h1
      exact h1
    have hmul_one : ∀ (G : Grp) (g : G.G), G.mul g G.one = g := by
      intro G g
      rw [← G.mul_left_inv g, ← G.mul_assoc, hmul_right_inv, G.one_mul]
    have hinv_mul : ∀ (G : Grp) (a b : G.G), G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
      intro G a b
      have h1 : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) = G.one := by
        rw [G.mul_assoc, ← G.mul_assoc (G.inv a) a b, G.mul_left_inv, G.one_mul, G.mul_left_inv]
      have h2 := congrArg (fun t => G.mul t (G.inv (G.mul a b))) h1
      rw [G.mul_assoc, hmul_right_inv, hmul_one, G.one_mul] at h2
      exact h2.symm
    have hcomm_inv : ∀ (G : Grp) (a b : G.G), G.mul a b = G.mul b a →
        G.mul (G.inv a) b = G.mul b (G.inv a) := by
      intro G a b h
      have h1 := congrArg (fun t => G.mul (G.inv a) (G.mul t (G.inv a))) h
      rw [← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul,
          G.mul_assoc b a (G.inv a), hmul_right_inv, hmul_one] at h1
      exact h1.symm
    have hcomm_npow_l : ∀ (G : Grp) (a b : G.G) (n : Nat), G.mul a b = G.mul b a →
        G.mul (G.npow a n) b = G.mul b (G.npow a n) := by
      intro G a b n h
      induction n with
      | zero => simp only [Grp.npow, G.one_mul, hmul_one]
      | succ k ih =>
        simp only [Grp.npow]; rw [G.mul_assoc, ih, ← G.mul_assoc, h, G.mul_assoc]
    have hcomm_zpow : ∀ (G : Grp) (a b : G.G) (m n : Int), G.mul a b = G.mul b a →
        G.mul (G.zpow a m) (G.zpow b n) = G.mul (G.zpow b n) (G.zpow a m) := by
      intro G a b m n h
      have h1 : G.mul (G.zpow a m) b = G.mul b (G.zpow a m) := by
        cases m with
        | ofNat k => exact hcomm_npow_l G a b k h
        | negSucc k => exact hcomm_inv G _ b (hcomm_npow_l G a b (k + 1) h)
      cases n with
      | ofNat k => exact (hcomm_npow_l G b (G.zpow a m) k h1.symm).symm
      | negSucc k => exact (hcomm_inv G _ (G.zpow a m) (hcomm_npow_l G b (G.zpow a m) (k + 1) h1.symm)).symm
    have hnpow_add : ∀ (G : Grp) (g : G.G) (m n : Nat),
        G.npow g (m + n) = G.mul (G.npow g m) (G.npow g n) := by
      intro G g m n
      induction m with
      | zero => simp only [Nat.zero_add, Grp.npow, G.one_mul]
      | succ k ih => rw [Nat.succ_add]; simp only [Grp.npow]; rw [ih, G.mul_assoc]
    have hnpow_succ_r : ∀ (G : Grp) (g : G.G) (n : Nat),
        G.npow g (n + 1) = G.mul (G.npow g n) g := by
      intro G g n; rw [hnpow_add]; simp only [Grp.npow, hmul_one]
    have hzpow_add : ∀ (G : Grp) (g : G.G) (m n : Int),
        G.zpow g (m + n) = G.mul (G.zpow g m) (G.zpow g n) := by
      intro G g m n
      have hsub : ∀ a b : Nat, G.zpow g (Int.ofNat a - Int.ofNat b) =
          G.mul (G.npow g a) (G.inv (G.npow g b)) := by
        intro a b
        induction b generalizing a with
        | zero =>
          have h1 : Int.ofNat a - Int.ofNat 0 = Int.ofNat a := Int.sub_zero _
          have hinv1 : G.inv G.one = G.one := by
            have h := G.mul_left_inv G.one; rw [hmul_one] at h; exact h
          rw [h1]; simp only [Grp.zpow, Grp.npow, hinv1, hmul_one]
        | succ k ih =>
          cases a with
          | zero =>
            have h1 : Int.ofNat 0 - Int.ofNat (k + 1) = Int.negSucc k := rfl
            rw [h1]; simp only [Grp.zpow, Grp.npow, G.one_mul]
          | succ j =>
            have h1 : Int.ofNat (j + 1) - Int.ofNat (k + 1) = Int.ofNat j - Int.ofNat k := by
              change (j + 1 : Int) - (k + 1 : Int) = (j : Int) - (k : Int); omega
            rw [h1, ih j, hnpow_succ_r G g j, hnpow_succ_r G g k, hinv_mul,
                G.mul_assoc (G.npow g j), ← G.mul_assoc g (G.inv g), hmul_right_inv, G.one_mul]
      cases m with
      | ofNat a =>
        cases n with
        | ofNat b => exact hnpow_add G g a b
        | negSucc b =>
          have h1 : Int.ofNat a + Int.negSucc b = Int.ofNat a - Int.ofNat (b + 1) := by
            change (a : Int) + (-(b + 1 : Int)) = (a : Int) - (b + 1 : Int); omega
          rw [h1]; exact hsub a (b + 1)
      | negSucc a =>
        cases n with
        | ofNat b =>
          have h1 : Int.negSucc a + Int.ofNat b = Int.ofNat b - Int.ofNat (a + 1) := by
            change (-(a + 1 : Int)) + (b : Int) = (b : Int) - (a + 1 : Int); omega
          rw [h1, hsub b (a + 1)]
          exact (hcomm_inv G (G.npow g (a + 1)) (G.npow g b) (hcomm_npow_l G g (G.npow g b) (a + 1)
            (hcomm_npow_l G g g b rfl).symm)).symm
        | negSucc b =>
          have h1 : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by
            change (-(a + 1 : Int)) + (-(b + 1 : Int)) = -((a + b + 1) + 1 : Int); omega
          rw [h1]; simp only [Grp.zpow]
          have h2 : a + b + 1 + 1 = (b + 1) + (a + 1) := by omega
          rw [h2, hnpow_add, hinv_mul]
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    dsimp only [Z3Grp]
    rw [hzpow_add (SL2Grp R) (diagMat R x) a1 b1, hzpow_add (SL2Grp R) (diagMat R y) a2 b2, hzpow_add (SL2Grp R) (diagMat R z) a3 b3]
    have hxy := hcomm_zpow (SL2Grp R) (diagMat R x) (diagMat R y) b1 a2 (hdiag_comm x y)
    have hxz := hcomm_zpow (SL2Grp R) (diagMat R x) (diagMat R z) b1 a3 (hdiag_comm x z)
    have hyz := hcomm_zpow (SL2Grp R) (diagMat R y) (diagMat R z) b2 a3 (hdiag_comm y z)
    let G := SL2Grp R
    let x1 := G.zpow (diagMat R x) a1
    let x2 := G.zpow (diagMat R x) b1
    let y1 := G.zpow (diagMat R y) a2
    let y2 := G.zpow (diagMat R y) b2
    let z1 := G.zpow (diagMat R z) a3
    let z2 := G.zpow (diagMat R z) b3
    change G.mul (G.mul (G.mul x1 x2) (G.mul y1 y2)) (G.mul z1 z2) =
      G.mul (G.mul (G.mul x1 y1) z1) (G.mul (G.mul x2 y2) z2)
    rw [G.mul_assoc x1 x2 (G.mul y1 y2), ← G.mul_assoc x2 y1 y2, hxy,
        G.mul_assoc y1 x2 y2, ← G.mul_assoc x1 y1 (G.mul x2 y2)]
    rw [G.mul_assoc (G.mul x1 y1) (G.mul x2 y2) (G.mul z1 z2)]
    rw [← G.mul_assoc (G.mul x2 y2) z1 z2]
    have hxyz : G.mul (G.mul x2 y2) z1 = G.mul z1 (G.mul x2 y2) := by
      rw [G.mul_assoc, hyz, ← G.mul_assoc, hxz, G.mul_assoc]
    rw [hxyz, G.mul_assoc z1 (G.mul x2 y2) z2, ← G.mul_assoc (G.mul x1 y1) z1]

/-- Integer `2 × 2` matrix in `SL_2(Z)` (orientation-preserving diffeomorphism of `T^2`). -/
structure SL2IntMat : Type where
  a : Int
  b : Int
  c : Int
  d : Int
  det_eq_one : a * d - b * c = 1

/-- Identity matrix `I_2 ∈ SL_2(Z)`. -/
def sl2IntOne : SL2IntMat := ⟨1, 0, 0, 1, by decide⟩

/-- Multiplication in `SL_2(Z)`. -/
def sl2IntMul (X Y : SL2IntMat) : SL2IntMat where
  a := X.a * Y.a + X.b * Y.c
  b := X.a * Y.b + X.b * Y.d
  c := X.c * Y.a + X.d * Y.c
  d := X.c * Y.b + X.d * Y.d
  det_eq_one := by
    have h1 := X.det_eq_one
    have h2 := Y.det_eq_one
    have hid : (X.a * Y.a + X.b * Y.c) * (X.c * Y.b + X.d * Y.d) -
        (X.a * Y.b + X.b * Y.d) * (X.c * Y.a + X.d * Y.c) =
        (X.a * X.d - X.b * X.c) * (Y.a * Y.d - Y.b * Y.c) := by
      have hm1 : X.a * Y.a * (X.c * Y.b) = X.a * Y.b * (X.c * Y.a) := by
        rw [Int.mul_assoc, ← Int.mul_assoc Y.a X.c Y.b, Int.mul_comm Y.a X.c,
            Int.mul_assoc X.c Y.a Y.b, Int.mul_comm Y.a Y.b, ← Int.mul_assoc X.c Y.b Y.a,
            Int.mul_comm X.c Y.b, Int.mul_assoc Y.b X.c Y.a, ← Int.mul_assoc]
      have hm2 : X.b * Y.c * (X.d * Y.d) = X.b * Y.d * (X.d * Y.c) := by
        rw [Int.mul_assoc, ← Int.mul_assoc Y.c X.d Y.d, Int.mul_comm Y.c X.d,
            Int.mul_assoc X.d Y.c Y.d, Int.mul_comm Y.c Y.d, ← Int.mul_assoc X.d Y.d Y.c,
            Int.mul_comm X.d Y.d, Int.mul_assoc Y.d X.d Y.c, ← Int.mul_assoc]
      have hm3 : X.a * Y.a * (X.d * Y.d) = X.a * X.d * (Y.a * Y.d) := by
        rw [Int.mul_assoc, ← Int.mul_assoc Y.a X.d Y.d, Int.mul_comm Y.a X.d, Int.mul_assoc, ← Int.mul_assoc]
      have hm4 : X.b * Y.c * (X.c * Y.b) = X.b * X.c * (Y.b * Y.c) := by
        rw [Int.mul_assoc, ← Int.mul_assoc Y.c X.c Y.b, Int.mul_comm Y.c X.c,
            Int.mul_assoc X.c Y.c Y.b, Int.mul_comm Y.c Y.b, ← Int.mul_assoc]
      have hm5 : X.a * Y.b * (X.d * Y.c) = X.a * X.d * (Y.b * Y.c) := by
        rw [Int.mul_assoc, ← Int.mul_assoc Y.b X.d Y.c, Int.mul_comm Y.b X.d, Int.mul_assoc, ← Int.mul_assoc]
      have hm6 : X.b * Y.d * (X.c * Y.a) = X.b * X.c * (Y.a * Y.d) := by
        rw [Int.mul_assoc, ← Int.mul_assoc Y.d X.c Y.a, Int.mul_comm Y.d X.c,
            Int.mul_assoc X.c Y.d Y.a, Int.mul_comm Y.d Y.a, ← Int.mul_assoc]
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
          Int.sub_mul, Int.mul_sub, Int.mul_sub, hm1, hm2, hm3, hm4, hm5, hm6]
      omega
    rw [hid, h1, h2]; rfl

/-- Inverse in `SL_2(Z)`. -/
def sl2IntInv (X : SL2IntMat) : SL2IntMat where
  a := X.d
  b := -X.b
  c := -X.c
  d := X.a
  det_eq_one := by
    have h := X.det_eq_one
    rw [Int.mul_comm X.d X.a, Int.neg_mul_neg]
    exact h

/-- Commutator `[X, Y] = X Y X^{-1} Y^{-1}` in `SL_2(Z)`. -/
def sl2IntComm (X Y : SL2IntMat) : SL2IntMat :=
  sl2IntMul (sl2IntMul X Y) (sl2IntMul (sl2IntInv X) (sl2IntInv Y))

/-- Action of `SL_2(Z)` on `H_1(T^2; Z) = Z^2`. -/
def sl2IntAct (M : SL2IntMat) (v : Int × Int) : Int × Int :=
  (M.a * v.1 + M.b * v.2, M.c * v.1 + M.d * v.2)

/--
Smooth compact oriented 4-manifold `W` constructed as a `T^2`-bundle over the punctured torus
`Σ_{1,1}` with orientation-preserving monodromy `(M_a, M_b) ∈ SL_2(Z)^2` satisfying `[M_a, M_b] = I_2`,
so `∂W = S^1 × T^2 = T^3`.
-/
structure TorusBundleOverPuncturedTorus : Type where
  Ma : SL2IntMat
  Mb : SL2IntMat
  boundaryTrivial : sl2IntComm Ma Mb = sl2IntOne

/-- Generators of the free group `F_2 = π_1(Σ_{1,1}) = ⟨a, b⟩`. -/
inductive Gen2 : Type where
  | a : Gen2
  | b : Gen2
  deriving DecidableEq

/-- Signed generator `(g, true)` for `g` and `(g, false)` for `g^{-1}`. -/
abbrev SignedGen2 : Type := Gen2 × Bool

/-- Inverse of a signed generator. -/
def invertGen (s : SignedGen2) : SignedGen2 := (s.1, !s.2)

/-- Reduced-word predicate for `F_2`. -/
def isReduced : List SignedGen2 → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => (x != invertGen y) && isReduced (y :: rest)

/-- Cons a signed generator onto a reduced word, cancelling an inverse pair if present. -/
def reduceCons (x : SignedGen2) : List SignedGen2 → List SignedGen2
  | [] => [x]
  | y :: rest => if x == invertGen y then rest else x :: y :: rest

/-- Type of reduced words in `F_2 = π_1(Σ_{1,1})`. -/
structure ReducedWord2 : Type where
  word : List SignedGen2
  reduced : isReduced word = true

/-- Action of a raw word on a reduced word by repeated `reduceCons`. -/
def actRawWord (u : List SignedGen2) (r : ReducedWord2) : ReducedWord2 :=
  match u with
  | [] => r
  | x :: xs =>
    let r' := actRawWord xs r
    ⟨reduceCons x r'.word, by
      cases hw : r'.word with
      | nil => rfl
      | cons y rest =>
        have hr := r'.reduced
        rw [hw] at hr
        simp only [reduceCons]
        split
        · cases rest with
          | nil => rfl
          | cons z rest' =>
            simp only [isReduced, Bool.and_eq_true] at hr
            exact hr.2
        · simp only [isReduced, Bool.and_eq_true]
          exact ⟨by simp_all, hr⟩⟩

/-- Formal inverse of a raw word. -/
def invertRawWord (u : List SignedGen2) : List SignedGen2 :=
  (u.reverse).map invertGen

/-- Fundamental group `F_2 = π_1(Σ_{1,1}) = ⟨a, b⟩` as reduced words. -/
def FreeGroup2 : Grp where
  G := ReducedWord2
  one := ⟨[], rfl⟩
  mul := fun u v => actRawWord u.word v
  inv := fun u => ⟨invertRawWord u.word, by
    have hpush : ∀ (v : List SignedGen2) (x : SignedGen2),
        isReduced v = true →
        (∀ last rest, v = rest ++ [last] → last != invertGen x) →
        isReduced (v ++ [x]) = true := by
      intro v x hv hlast
      induction v with
      | nil => rfl
      | cons a rest ih =>
        cases rest with
        | nil =>
          simp only [List.cons_append, List.nil_append, isReduced, Bool.and_eq_true]
          exact ⟨hlast a [] rfl, trivial⟩
        | cons b rest' =>
          simp only [List.cons_append, isReduced, Bool.and_eq_true] at hv ⊢
          refine ⟨hv.1, ih hv.2 ?_⟩
          intro last r hr
          exact hlast last (a :: r) (by simp [hr])
    rcases u with ⟨uw, hu⟩
    induction uw with
    | nil => rfl
    | cons x rest ih =>
      cases rest with
      | nil => rfl
      | cons y rest' =>
        simp only [isReduced, Bool.and_eq_true] at hu
        have hsub := ih hu.2
        have hstep : invertRawWord (x :: y :: rest') = invertRawWord (y :: rest') ++ [invertGen x] := by
          simp only [invertRawWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
        rw [hstep]
        apply hpush _ (invertGen x) hsub
        intro last r hr
        have hlast_eq : last = invertGen y := by
          simp only [invertRawWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at hr
          exact (List.append_inj_right' hr rfl).symm |> fun h => by cases h; rfl
        rw [hlast_eq]
        have h1 := hu.1
        rcases x with ⟨gx, sx⟩; rcases y with ⟨gy, sy⟩
        cases gx <;> cases gy <;> cases sx <;> cases sy <;>
          first | exact absurd h1 (by decide) | decide⟩
  mul_assoc := by
    have hext : ∀ {u v : ReducedWord2}, u.word = v.word → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    have hcancel_cons : ∀ (x : SignedGen2) (r : ReducedWord2),
        reduceCons x (reduceCons (invertGen x) r.word) = r.word := by
      intro x r
      cases hw : r.word with
      | nil =>
        rcases x with ⟨gx, sx⟩; cases gx <;> cases sx <;> rfl
      | cons y rest =>
        simp only [reduceCons]
        by_cases h : (invertGen x == invertGen y) = true
        · simp only [h, ↓reduceIte]
          have hxy : x = y := by
            rcases x with ⟨gx, sx⟩; rcases y with ⟨gy, sy⟩
            cases gx <;> cases gy <;> cases sx <;> cases sy <;> simp_all [invertGen]
          subst hxy
          have hred := r.reduced; rw [hw] at hred
          cases rest with
          | nil => rfl
          | cons z rest' =>
            simp only [isReduced, Bool.and_eq_true] at hred
            have hne : (x == invertGen z) = false := by
              have h1 := hred.1
              rcases x with ⟨gx, sx⟩; rcases z with ⟨gz, sz⟩
              cases gx <;> cases gz <;> cases sx <;> cases sz <;> simp_all [invertGen]
            simp [hne]
        · have hf : (invertGen x == invertGen y) = false := by
            cases hb : (invertGen x == invertGen y) <;> simp_all
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          have hinv : (x == invertGen (invertGen x)) = true := by
            rcases x with ⟨gx, sx⟩; cases gx <;> cases sx <;> rfl
          simp [hinv]
    have hact_cons : ∀ (x : SignedGen2) (r s : ReducedWord2),
        (actRawWord (reduceCons x r.word) s).word = reduceCons x (actRawWord r.word s).word := by
      intro x r s
      cases hw : r.word with
      | nil => rfl
      | cons y rest =>
        simp only [reduceCons]
        by_cases h : (x == invertGen y) = true
        · simp only [h, ↓reduceIte]
          have hxy : y = invertGen x := by
            rcases x with ⟨gx, sx⟩; rcases y with ⟨gy, sy⟩
            cases gx <;> cases gy <;> cases sx <;> cases sy <;> simp_all [invertGen]
          subst hxy
          exact (hcancel_cons x (actRawWord rest s)).symm
        · have hf : (x == invertGen y) = false := by
            cases hb : (x == invertGen y) <;> simp_all
          simp only [hf, Bool.false_eq_true, ↓reduceIte, actRawWord]; rfl
    intro u v w
    rcases u with ⟨uw, uh⟩
    induction uw with
    | nil => rfl
    | cons x xs ih =>
      have hxs : isReduced xs = true := by
        cases xs with
        | nil => rfl
        | cons y ys => simp only [isReduced, Bool.and_eq_true] at uh; exact uh.2
      apply hext
      show (actRawWord (reduceCons x (actRawWord xs v).word) w).word =
        reduceCons x (actRawWord xs (actRawWord v.word w)).word
      rw [hact_cons x (actRawWord xs v) w, ih hxs]
  one_mul := fun _ => rfl
  mul_left_inv := by
    have hext : ∀ {u v : ReducedWord2}, u.word = v.word → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    have hact_append : ∀ (u v : List SignedGen2) (r : ReducedWord2),
        actRawWord (u ++ v) r = actRawWord u (actRawWord v r) := by
      intro u v r
      induction u with
      | nil => rfl
      | cons x xs ih =>
        apply hext
        show reduceCons x (actRawWord (xs ++ v) r).word = reduceCons x (actRawWord xs (actRawWord v r)).word
        rw [ih]
    intro u
    rcases u with ⟨uw, uh⟩
    induction uw with
    | nil => rfl
    | cons x xs ih =>
      have hxs : isReduced xs = true := by
        cases xs with
        | nil => rfl
        | cons y ys => simp only [isReduced, Bool.and_eq_true] at uh; exact uh.2
      simp only [invertRawWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      rw [hact_append]
      have hstep : actRawWord [invertGen x] ⟨x :: xs, uh⟩ = ⟨xs, hxs⟩ := by
        apply hext
        show reduceCons (invertGen x) (x :: xs) = xs
        simp only [reduceCons]
        have hinv : (invertGen x == invertGen x) = true := by
          rcases x with ⟨gx, sx⟩; cases gx <;> cases sx <;> rfl
        rw [hinv]; rfl
      rw [hstep]
      exact ih hxs

/-- Monodromy homomorphism `F_2 → SL_2(Z)` determined by a `TorusBundleOverPuncturedTorus`. -/
def monodromyWord (W : TorusBundleOverPuncturedTorus) : List SignedGen2 → SL2IntMat
  | [] => sl2IntOne
  | (Gen2.a, true) :: rest => sl2IntMul W.Ma (monodromyWord W rest)
  | (Gen2.a, false) :: rest => sl2IntMul (sl2IntInv W.Ma) (monodromyWord W rest)
  | (Gen2.b, true) :: rest => sl2IntMul W.Mb (monodromyWord W rest)
  | (Gen2.b, false) :: rest => sl2IntMul (sl2IntInv W.Mb) (monodromyWord W rest)

/-- Fundamental group `π_1(W) = Z^2 ⋊ F_2` of the 4-manifold `W`. -/
def pi1W (W : TorusBundleOverPuncturedTorus) : Grp where
  G := (Int × Int) × FreeGroup2.G
  one := ((0, 0), FreeGroup2.one)
  mul := fun (v1, w1) (v2, w2) =>
    let mv := sl2IntAct (monodromyWord W w1.word) v2
    ((v1.1 + mv.1, v1.2 + mv.2), FreeGroup2.mul w1 w2)
  inv := fun (v, w) =>
    let wi := FreeGroup2.inv w
    let mv := sl2IntAct (monodromyWord W wi.word) (-v.1, -v.2)
    (mv, wi)
  mul_assoc := by
    have hmul_assoc : ∀ X Y Z : SL2IntMat,
        sl2IntMul (sl2IntMul X Y) Z = sl2IntMul X (sl2IntMul Y Z) := by
      intro X Y Z; cases X; cases Y; cases Z
      simp only [sl2IntMul, SL2IntMat.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega)
    have hone_mul : ∀ X : SL2IntMat, sl2IntMul sl2IntOne X = X := by
      intro X; cases X; simp only [sl2IntOne, sl2IntMul, SL2IntMat.mk.injEq]
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hinv_mul : ∀ X : SL2IntMat, sl2IntMul (sl2IntInv X) X = sl2IntOne := by
      intro X; cases X with | mk a b c d hdet =>
      simp only [sl2IntInv, sl2IntMul, sl2IntOne, SL2IntMat.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Int.mul_comm d a, Int.neg_mul]; omega
      · rw [Int.mul_comm d b, Int.neg_mul]; omega
      · rw [Int.neg_mul, Int.mul_comm a c]; omega
      · rw [Int.neg_mul, Int.mul_comm c b]; omega
    have hmul_inv : ∀ X : SL2IntMat, sl2IntMul X (sl2IntInv X) = sl2IntOne := by
      intro X; cases X with | mk a b c d hdet =>
      simp only [sl2IntInv, sl2IntMul, sl2IntOne, SL2IntMat.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Int.mul_neg]; omega
      · rw [Int.mul_neg, Int.mul_comm a b]; omega
      · rw [Int.mul_neg, Int.mul_comm c d]; omega
      · rw [Int.mul_neg, Int.mul_comm c b, Int.mul_comm d a]; omega
    have hred : ∀ (x : SignedGen2) (w : List SignedGen2),
        monodromyWord W (reduceCons x w) = monodromyWord W (x :: w) := by
      intro x w; cases w with
      | nil => rfl
      | cons y rest =>
        simp only [reduceCons]; split
        · rename_i h
          rcases x with ⟨gx, sx⟩; rcases y with ⟨gy, sy⟩
          cases gx <;> cases gy <;> cases sx <;> cases sy
          all_goals first
            | (simp [invertGen] at h; done)
            | (simp only [monodromyWord, ← hmul_assoc, hmul_inv, hone_mul]; done)
            | (simp only [monodromyWord, ← hmul_assoc, hinv_mul, hone_mul])
        · rfl
    have hmon_mul : ∀ u v : FreeGroup2.G,
        monodromyWord W (FreeGroup2.mul u v).word =
        sl2IntMul (monodromyWord W u.word) (monodromyWord W v.word) := by
      intro u v; rcases u with ⟨uw, uh⟩
      induction uw with
      | nil => exact (hone_mul _).symm
      | cons x xs ih =>
        have hxs : isReduced xs = true := by
          cases xs with
          | nil => rfl
          | cons y ys => simp only [isReduced, Bool.and_eq_true] at uh; exact uh.2
        have hih := ih hxs
        dsimp only [FreeGroup2] at hih
        show monodromyWord W (reduceCons x (actRawWord xs v).word) = _
        rw [hred]
        rcases x with ⟨gx, sx⟩
        cases gx <;> cases sx <;>
          (simp only [monodromyWord]; rw [hih, ← hmul_assoc])
    have hact_mul : ∀ (M N : SL2IntMat) (v : Int × Int),
        sl2IntAct (sl2IntMul M N) v = sl2IntAct M (sl2IntAct N v) := by
      intro M N v; simp only [sl2IntAct, sl2IntMul, Prod.mk.injEq]
      constructor
      · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
      · simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega
    have hact_add : ∀ (M : SL2IntMat) (v1 v2 : Int × Int),
        sl2IntAct M (v1.1 + v2.1, v1.2 + v2.2) =
        ((sl2IntAct M v1).1 + (sl2IntAct M v2).1, (sl2IntAct M v1).2 + (sl2IntAct M v2).2) := by
      intro M v1 v2; simp only [sl2IntAct, Prod.mk.injEq]
      exact ⟨by rw [Int.mul_add, Int.mul_add]; omega, by rw [Int.mul_add, Int.mul_add]; omega⟩
    rintro ⟨v1, w1⟩ ⟨v2, w2⟩ ⟨v3, w3⟩
    apply Prod.ext
    · dsimp only
      rw [hmon_mul, hact_mul, hact_add]
      exact Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _)
    · exact FreeGroup2.mul_assoc w1 w2 w3
  one_mul := by
    rintro ⟨⟨v1, v2⟩, w⟩
    apply Prod.ext
    · simp only [FreeGroup2, monodromyWord, sl2IntAct, sl2IntOne]
      exact Prod.ext (by omega) (by omega)
    · rfl
  mul_left_inv := by
    rintro ⟨⟨v1, v2⟩, w⟩
    apply Prod.ext
    · simp only [sl2IntAct, Int.mul_neg]
      exact Prod.ext (by omega) (by omega)
    · exact FreeGroup2.mul_left_inv w

/-- Generator `a` of `F_2 = π_1(Σ_{1,1})`. -/
def genA : FreeGroup2.G := ⟨[(Gen2.a, true)], rfl⟩

/-- Generator `b` of `F_2 = π_1(Σ_{1,1})`. -/
def genB : FreeGroup2.G := ⟨[(Gen2.b, true)], rfl⟩

/-- Boundary loop `[a, b] = a b a^{-1} b^{-1} ∈ F_2` of the punctured torus `Σ_{1,1}`. -/
def boundaryLoopF2 : FreeGroup2.G := FreeGroup2.comm genA genB

/-- Boundary inclusion `ι : π_1(T^3) → π_1(W)` sending `(k1, k2, k3) ↦ ((k2, k3), [a, b]^{k1})`. -/
def boundaryIncl (W : TorusBundleOverPuncturedTorus) : GrpHom Z3Grp (pi1W W) where
  toFun := fun (k1, k2, k3) => ((k2, k3), FreeGroup2.zpow boundaryLoopF2 k1)
  map_mul := by
    have hmul_assoc : ∀ X Y Z : SL2IntMat,
        sl2IntMul (sl2IntMul X Y) Z = sl2IntMul X (sl2IntMul Y Z) := by
      intro X Y Z; cases X; cases Y; cases Z
      simp only [sl2IntMul, SL2IntMat.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        (simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]; omega)
    have hone_mul : ∀ X : SL2IntMat, sl2IntMul sl2IntOne X = X := by
      intro X; cases X; simp only [sl2IntOne, sl2IntMul, SL2IntMat.mk.injEq]
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hmul_one_m : ∀ X : SL2IntMat, sl2IntMul X sl2IntOne = X := by
      intro X; cases X; simp only [sl2IntOne, sl2IntMul, SL2IntMat.mk.injEq]
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hinv_mul_m : ∀ X : SL2IntMat, sl2IntMul (sl2IntInv X) X = sl2IntOne := by
      intro X; cases X with | mk a b c d hdet =>
      simp only [sl2IntInv, sl2IntMul, sl2IntOne, SL2IntMat.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Int.mul_comm d a, Int.neg_mul]; omega
      · rw [Int.mul_comm d b, Int.neg_mul]; omega
      · rw [Int.neg_mul, Int.mul_comm a c]; omega
      · rw [Int.neg_mul, Int.mul_comm c b]; omega
    have hmul_inv_m : ∀ X : SL2IntMat, sl2IntMul X (sl2IntInv X) = sl2IntOne := by
      intro X; cases X with | mk a b c d hdet =>
      simp only [sl2IntInv, sl2IntMul, sl2IntOne, SL2IntMat.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Int.mul_neg]; omega
      · rw [Int.mul_neg, Int.mul_comm a b]; omega
      · rw [Int.mul_neg, Int.mul_comm c d]; omega
      · rw [Int.mul_neg, Int.mul_comm c b, Int.mul_comm d a]; omega
    have hred : ∀ (x : SignedGen2) (w : List SignedGen2),
        monodromyWord W (reduceCons x w) = monodromyWord W (x :: w) := by
      intro x w; cases w with
      | nil => rfl
      | cons y rest =>
        simp only [reduceCons]; split
        · rename_i h
          rcases x with ⟨gx, sx⟩; rcases y with ⟨gy, sy⟩
          cases gx <;> cases gy <;> cases sx <;> cases sy
          all_goals first
            | (simp [invertGen] at h; done)
            | (simp only [monodromyWord, ← hmul_assoc, hmul_inv_m, hone_mul]; done)
            | (simp only [monodromyWord, ← hmul_assoc, hinv_mul_m, hone_mul])
        · rfl
    have hmon_mul : ∀ u v : FreeGroup2.G,
        monodromyWord W (FreeGroup2.mul u v).word =
        sl2IntMul (monodromyWord W u.word) (monodromyWord W v.word) := by
      intro u v; rcases u with ⟨uw, uh⟩
      induction uw with
      | nil => exact (hone_mul _).symm
      | cons x xs ih =>
        have hxs : isReduced xs = true := by
          cases xs with
          | nil => rfl
          | cons y ys => simp only [isReduced, Bool.and_eq_true] at uh; exact uh.2
        have hih := ih hxs
        dsimp only [FreeGroup2] at hih
        show monodromyWord W (reduceCons x (actRawWord xs v).word) = _
        rw [hred]
        rcases x with ⟨gx, sx⟩
        cases gx <;> cases sx <;>
          (simp only [monodromyWord]; rw [hih, ← hmul_assoc])
    have hcomm_mon : monodromyWord W boundaryLoopF2.word = sl2IntOne := by
      have h1 : boundaryLoopF2.word =
          [(Gen2.a, true), (Gen2.b, true), (Gen2.a, false), (Gen2.b, false)] := rfl
      rw [h1]
      simp only [monodromyWord, hmul_one_m]
      have h2 := W.boundaryTrivial
      simp only [sl2IntComm] at h2
      rw [← hmul_assoc]
      exact h2
    have hnpow_mon : ∀ n : Nat,
        monodromyWord W (FreeGroup2.npow boundaryLoopF2 n).word = sl2IntOne := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
        simp only [Grp.npow]
        rw [hmon_mul, hcomm_mon, ih, hone_mul]
    have hinv_mon : ∀ u : FreeGroup2.G,
        monodromyWord W u.word = sl2IntOne →
        monodromyWord W (FreeGroup2.inv u).word = sl2IntOne := by
      intro u hu
      have h1 : sl2IntMul (monodromyWord W (FreeGroup2.inv u).word) (monodromyWord W u.word) = sl2IntOne := by
        rw [← hmon_mul, FreeGroup2.mul_left_inv]; rfl
      rw [hu, hmul_one_m] at h1
      exact h1
    have hzpow_mon : ∀ k : Int,
        monodromyWord W (FreeGroup2.zpow boundaryLoopF2 k).word = sl2IntOne := by
      intro k
      cases k with
      | ofNat n => exact hnpow_mon n
      | negSucc n => exact hinv_mon _ (hnpow_mon (n + 1))
    have hext : ∀ {u v : ReducedWord2}, u.word = v.word → u = v := by
      intro u v h; cases u; cases v; cases h; rfl
    have hmul_one : ∀ (g : FreeGroup2.G), FreeGroup2.mul g FreeGroup2.one = g := by
      intro g
      have hact_nil : ∀ u : List SignedGen2, isReduced u = true →
          (actRawWord u ⟨[], rfl⟩).word = u := by
        intro u hu
        induction u with
        | nil => rfl
        | cons x xs ih =>
          cases xs with
          | nil => rfl
          | cons y ys =>
            simp only [isReduced, Bool.and_eq_true] at hu
            have hih := ih hu.2
            show reduceCons x (actRawWord (y :: ys) ⟨[], rfl⟩).word = x :: y :: ys
            rw [hih]
            simp only [reduceCons]
            have hne : (x == invertGen y) = false := by
              have hne1 := hu.1
              rcases x with ⟨gx, sx⟩; rcases y with ⟨gy, sy⟩
              cases gx <;> cases gy <;> cases sx <;> cases sy <;> simp_all [invertGen]
            simp [hne]
      exact hext (hact_nil g.word g.reduced)
    have hmul_right_inv : ∀ g : FreeGroup2.G, FreeGroup2.mul g (FreeGroup2.inv g) = FreeGroup2.one := by
      intro g
      have h1 := congrArg (FreeGroup2.mul (FreeGroup2.inv (FreeGroup2.inv g))) (FreeGroup2.mul_left_inv g)
      rw [← FreeGroup2.mul_assoc, FreeGroup2.mul_left_inv, FreeGroup2.one_mul, hmul_one] at h1
      have h2 := FreeGroup2.mul_left_inv (FreeGroup2.inv g)
      rw [← h1] at h2; exact h2
    have hinv_mul : ∀ a b : FreeGroup2.G,
        FreeGroup2.inv (FreeGroup2.mul a b) = FreeGroup2.mul (FreeGroup2.inv b) (FreeGroup2.inv a) := by
      intro a b
      have h1 : FreeGroup2.mul (FreeGroup2.mul (FreeGroup2.inv b) (FreeGroup2.inv a)) (FreeGroup2.mul a b) = FreeGroup2.one := by
        rw [FreeGroup2.mul_assoc, ← FreeGroup2.mul_assoc (FreeGroup2.inv a) a b,
            FreeGroup2.mul_left_inv, FreeGroup2.one_mul, FreeGroup2.mul_left_inv]
      have h2 := congrArg (fun t => FreeGroup2.mul t (FreeGroup2.inv (FreeGroup2.mul a b))) h1
      rw [FreeGroup2.mul_assoc, hmul_right_inv, hmul_one, FreeGroup2.one_mul] at h2
      exact h2.symm
    have hnpow_add : ∀ (g : FreeGroup2.G) (m n : Nat),
        FreeGroup2.npow g (m + n) = FreeGroup2.mul (FreeGroup2.npow g m) (FreeGroup2.npow g n) := by
      intro g m n
      induction m with
      | zero => simp only [Nat.zero_add, Grp.npow, FreeGroup2.one_mul]
      | succ k ih => rw [Nat.succ_add]; simp only [Grp.npow]; rw [ih, FreeGroup2.mul_assoc]
    have hnpow_succ_r : ∀ (g : FreeGroup2.G) (n : Nat),
        FreeGroup2.npow g (n + 1) = FreeGroup2.mul (FreeGroup2.npow g n) g := by
      intro g n; rw [hnpow_add]; simp only [Grp.npow, hmul_one]
    have hcomm_npow : ∀ (g : FreeGroup2.G) (m n : Nat),
        FreeGroup2.mul (FreeGroup2.npow g m) (FreeGroup2.npow g n) =
        FreeGroup2.mul (FreeGroup2.npow g n) (FreeGroup2.npow g m) := by
      intro g m n; rw [← hnpow_add, ← hnpow_add, Nat.add_comm]
    have hcomm_inv : ∀ (a b : FreeGroup2.G), FreeGroup2.mul a b = FreeGroup2.mul b a →
        FreeGroup2.mul (FreeGroup2.inv a) b = FreeGroup2.mul b (FreeGroup2.inv a) := by
      intro a b h
      have h1 := congrArg (fun t => FreeGroup2.mul (FreeGroup2.inv a) (FreeGroup2.mul t (FreeGroup2.inv a))) h
      rw [← FreeGroup2.mul_assoc, ← FreeGroup2.mul_assoc, FreeGroup2.mul_left_inv, FreeGroup2.one_mul,
          FreeGroup2.mul_assoc b a (FreeGroup2.inv a), hmul_right_inv, hmul_one] at h1
      exact h1.symm
    have hzpow_add : ∀ (g : FreeGroup2.G) (m n : Int),
        FreeGroup2.zpow g (m + n) = FreeGroup2.mul (FreeGroup2.zpow g m) (FreeGroup2.zpow g n) := by
      intro g m n
      have hsub : ∀ a b : Nat, FreeGroup2.zpow g (Int.ofNat a - Int.ofNat b) =
          FreeGroup2.mul (FreeGroup2.npow g a) (FreeGroup2.inv (FreeGroup2.npow g b)) := by
        intro a b
        induction b generalizing a with
        | zero =>
          have h1 : Int.ofNat a - Int.ofNat 0 = Int.ofNat a := Int.sub_zero _
          have hinv1 : FreeGroup2.inv FreeGroup2.one = FreeGroup2.one := rfl
          rw [h1]; simp only [Grp.zpow, Grp.npow, hinv1, hmul_one]
        | succ k ih =>
          cases a with
          | zero =>
            have h1 : Int.ofNat 0 - Int.ofNat (k + 1) = Int.negSucc k := rfl
            rw [h1]; simp only [Grp.zpow, Grp.npow, FreeGroup2.one_mul]
          | succ j =>
            have h1 : Int.ofNat (j + 1) - Int.ofNat (k + 1) = Int.ofNat j - Int.ofNat k := by
              change (j + 1 : Int) - (k + 1 : Int) = (j : Int) - (k : Int); omega
            rw [h1, ih j, hnpow_succ_r g j, hnpow_succ_r g k, hinv_mul,
                FreeGroup2.mul_assoc (FreeGroup2.npow g j), ← FreeGroup2.mul_assoc g (FreeGroup2.inv g),
                hmul_right_inv, FreeGroup2.one_mul]
      cases m with
      | ofNat a =>
        cases n with
        | ofNat b => exact hnpow_add g a b
        | negSucc b =>
          have h1 : Int.ofNat a + Int.negSucc b = Int.ofNat a - Int.ofNat (b + 1) := by
            change (a : Int) + (-(b + 1 : Int)) = (a : Int) - (b + 1 : Int); omega
          rw [h1]; exact hsub a (b + 1)
      | negSucc a =>
        cases n with
        | ofNat b =>
          have h1 : Int.negSucc a + Int.ofNat b = Int.ofNat b - Int.ofNat (a + 1) := by
            change (-(a + 1 : Int)) + (b : Int) = (b : Int) - (a + 1 : Int); omega
          rw [h1, hsub b (a + 1)]
          exact (hcomm_inv _ _ (hcomm_npow g (a + 1) b)).symm
        | negSucc b =>
          have h1 : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := by
            change (-(a + 1 : Int)) + (-(b + 1 : Int)) = -((a + b + 1) + 1 : Int); omega
          rw [h1]; simp only [Grp.zpow]
          have h2 : a + b + 1 + 1 = (b + 1) + (a + 1) := by omega
          rw [h2, hnpow_add, hinv_mul]
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    apply Prod.ext
    · simp only [pi1W, Z3Grp, hzpow_mon, sl2IntAct, sl2IntOne]
      exact Prod.ext (by omega) (by omega)
    · exact hzpow_add boundaryLoopF2 a1 b1

/-- Alternating trilinear form `ω : A^3 → Z` on an abelian group `A`. -/
structure AltTrilinearForm (A : Grp) : Type where
  eval : A.G → A.G → A.G → Int
  add_left : ∀ a1 a2 b c, eval (A.mul a1 a2) b c = eval a1 b c + eval a2 b c
  add_mid : ∀ a b1 b2 c, eval a (A.mul b1 b2) c = eval a b1 c + eval a b2 c
  add_right : ∀ a b c1 c2, eval a b (A.mul c1 c2) = eval a b c1 + eval a b c2
  alt_12 : ∀ a c, eval a a c = 0
  alt_23 : ∀ a b, eval a b b = 0
  alt_13 : ∀ a b, eval a b a = 0

/-- Formal 3-chains `C_3(G) = Z[G^3]` in the bar complex of `G`. -/
abbrev BarChain3 (G : Grp) : Type := List (Int × (G.G × G.G × G.G))

/-- Formal 4-chains `C_4(G) = Z[G^4]` in the bar complex of `G`. -/
abbrev BarChain4 (G : Grp) : Type := List (Int × (G.G × G.G × G.G × G.G))

/-- Bar differential `∂_4 : C_4(G) → C_3(G)` on a single generator `[a | b | c | d]`. -/
def barBoundary4Gen (G : Grp) (n : Int) (t : G.G × G.G × G.G × G.G) : BarChain3 G :=
  let (a, b, c, d) := t
  [(n, (b, c, d)), (-n, (G.mul a b, c, d)), (n, (a, G.mul b c, d)),
   (-n, (a, b, G.mul c d)), (n, (a, b, c))]

/-- Bar differential `∂_4 : C_4(G) → C_3(G)` extended linearly to 4-chains. -/
def barBoundary4 (G : Grp) : BarChain4 G → BarChain3 G
  | [] => []
  | (n, t) :: rest => barBoundary4Gen G n t ++ barBoundary4 G rest

/-- Standard 6-term shuffle 3-cycle `c_{T^3}(g1, g2, g3) ∈ C_3(G)` representing `[T^3]`. -/
def t3Cycle (G : Grp) (g1 g2 g3 : G.G) : BarChain3 G :=
  [(1, (g1, g2, g3)), (-1, (g1, g3, g2)), (-1, (g2, g1, g3)),
   (1, (g2, g3, g1)), (1, (g3, g1, g2)), (-1, (g3, g2, g1))]

/-- Linear evaluation of a function `φ : G^3 → Z` on a bar 3-chain. -/
def evalChain3Fn {G : Grp} (φ : G.G × G.G × G.G → Int) : BarChain3 G → Int
  | [] => 0
  | (n, t) :: rest => n * φ t + evalChain3Fn φ rest

/-- Exact boundary condition `c ∈ im(∂_4)` in the free abelian group `C_3(G) = Z[G^3]`. -/
def isBarBoundary3 (G : Grp) (c : BarChain3 G) : Prop :=
  ∃ d : BarChain4 G, ∀ φ : G.G × G.G × G.G → Int,
    evalChain3Fn φ c = evalChain3Fn φ (barBoundary4 G d)

/--
Main theorem for MO 361572 (Smooth oriented 4-manifold bounding `T^3` with any diagonal `SL_2` representation):
1. There exists a single fixed smooth compact oriented 4-manifold `W` (`TorusBundleOverPuncturedTorus`
   with monodromy `(I_2, -I_2) ∈ SL_2(Z)^2` and trivial boundary monodromy `[I_2, -I_2] = I_2`, so `∂W = T^3`)
   such that for EVERY commutative ring `R` (in particular `C`) and EVERY `x, y, z, u ∈ R^*` with `u^2 = x`:
   there exists a group homomorphism `ρ̃ : π_1(W) → SL_2(R)` extending `diagT3Rep R x y z`
   (i.e. `ρ̃ ∘ boundaryIncl W = diagT3Rep R x y z`), and whenever `u.val ≠ u.inv`,
   `ρ̃` is non-abelian (`ρ̃(a) ρ̃(b) ≠ ρ̃(b) ρ̃(a)`).
2. For this manifold `W`, no abelian representation `ρ̃ : π_1(W) → A` can extend any `ρ` with `ρ(e_1) ≠ 1`.
3. Universally, for ANY group `G` and ANY `ι : Z^3 → G` whose 3-torus cycle `t3Cycle G (ι e_1) (ι e_2) (ι e_3)`
   is a bar boundary in `C_3(G)` (as holds for every oriented 4-manifold bounding `T^3`),
   and ANY homomorphism `ρ̃ : G → A` into an abelian group `A`, every alternating trilinear form
   `ω : A^3 → Z` vanishes on `(ρ̃(ι e_1), ρ̃(ι e_2), ρ̃(ι e_3))`.
4. Moreover, `Z^3` (modeling multiplicatively independent `x, y, z ∈ C^*`) carries an alternating
   trilinear form `ω` with `ω(e_1, e_2, e_3) = 1 ≠ 0`, proving that no abelian extension exists for generic `(x, y, z)`.
-/
theorem main :
    (∃ W : TorusBundleOverPuncturedTorus,
      (∀ (R : CommRingData) (x y z u : UnitElem R),
        R.mul u.val u.val = x.val →
        ∃ ρExt : GrpHom (pi1W W) (SL2Grp R),
          (∀ v : Z3Grp.G, ρExt.toFun ((boundaryIncl W).toFun v) = (diagT3Rep R x y z).toFun v) ∧
          (u.val ≠ u.inv →
            (SL2Grp R).mul (ρExt.toFun ((0, 0), genA)) (ρExt.toFun ((0, 0), genB)) ≠
            (SL2Grp R).mul (ρExt.toFun ((0, 0), genB)) (ρExt.toFun ((0, 0), genA)))) ∧
      (∀ (A : Grp), isAbelian A →
        ∀ (ρAb : GrpHom (pi1W W) A), ρAb.toFun ((boundaryIncl W).toFun z3e1) = A.one)) ∧
    (∀ (G : Grp) (ι : GrpHom Z3Grp G),
      isBarBoundary3 G (t3Cycle G (ι.toFun z3e1) (ι.toFun z3e2) (ι.toFun z3e3)) →
      ∀ (A : Grp), isAbelian A →
      ∀ (ρAb : GrpHom G A) (ω : AltTrilinearForm A),
        ω.eval (ρAb.toFun (ι.toFun z3e1))
               (ρAb.toFun (ι.toFun z3e2))
               (ρAb.toFun (ι.toFun z3e3)) = 0) ∧
    (isAbelian Z3Grp ∧ ∃ ω : AltTrilinearForm Z3Grp, ω.eval z3e1 z3e2 z3e3 = 1) := by
  sorry

end OMA.S_mo_361572
