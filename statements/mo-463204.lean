import Mathlib.Init

/-!
# MathOverflow 463204: Representing odd multiples of integral homology classes by embedded submanifolds

Given an `m`-dimensional compact closed orientable smooth manifold `M` and an integral homology
class `[Σ] ∈ H_n(M; ℤ)` with `1 ≤ n ≤ m - 1`, its Poincaré dual is an integral cohomology class
`c ∈ H^k(M; ℤ)` in codimension `k = m - n`. By the Pontryagin–Thom construction, representing an
odd multiple `ν · [Σ]` by a smoothly embedded closed oriented submanifold is equivalent to lifting
the classifying map `M → K(ℤ, k)` of `ν · c` along the Thom class map `u_k : MSO(k) → K(ℤ, k)`.

In codimension `k = 3` (which enters the `2n ≥ m` regime for `m ≥ 6`, and in particular at
`m = 15, n = 12` where `2n = 24 ≥ 15`), the mod-2 cohomology of `MSO(3)` satisfies the Wu–Thom
relations `Sq¹ U = 0`, `Sq² U = w₂ U`, `Sq³ U = w₃ U`, `Sq¹ w₂ = w₃`, together with the Cartan
formula and top-square identity `Sqⁱ x = x²`. This forces `Sq⁴ Sq² U = (w₂³ + w₃²) U` and hence
the universal vanishing of the degree-15 cohomology operation
`Θ(x) := x⁵ + x² · Sq⁴(Sq²(x)) + (Sq²(x))³` on the Thom class `U ∈ H³(MSO(3); 𝔽₂)`.
Because `Θ(red₂(ν · c)) = Θ(red₂(c))` for every odd integer `ν`, while `Θ(ι₃) ≠ 0` in
`H¹⁵(K(ℤ, 3); 𝔽₂)` (and its degree-15 truncation), no odd multiple of a class with `Θ(red₂(c)) ≠ 0`
can be represented by a smoothly embedded closed oriented codimension-3 submanifold — answering
MO 463204 in the negative.
-/

namespace OMA.S_mo_463204

/-- Finite sum `∑_{i < n} f i` in an additive magma of characteristic 2. -/
def f2Sum {α : Type} (zero : α) (add : α → α → α) : Nat → (Nat → α) → α
  | 0, _ => zero
  | n + 1, f => add (f2Sum zero add n f) (f n)

/-- First-principles commutative graded `𝔽₂`-algebra equipped with Steenrod squares `Sq^k`
satisfying additivity, `Sq⁰ = id`, the top-square identity `Sqⁱ x = x²`, instability
(`Sqᵏ x = 0` for `k > deg x`), and the Cartan formula. -/
structure GradedF2SteenrodAlg where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_self : ∀ x, add x x = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  mul_zero : ∀ x, mul x zero = zero
  InDeg : Nat → Carrier → Prop
  zero_inDeg : ∀ d, InDeg d zero
  add_inDeg : ∀ {d x y}, InDeg d x → InDeg d y → InDeg d (add x y)
  mul_inDeg : ∀ {i j x y}, InDeg i x → InDeg j y → InDeg (i + j) (mul x y)
  Sq : Nat → Carrier → Carrier
  Sq_inDeg : ∀ {i k x}, InDeg i x → InDeg (i + k) (Sq k x)
  Sq_zero : ∀ x, Sq 0 x = x
  Sq_add : ∀ k x y, Sq k (add x y) = add (Sq k x) (Sq k y)
  Sq_top : ∀ {i x}, InDeg i x → Sq i x = mul x x
  Sq_gt : ∀ {i k x}, InDeg i x → i < k → Sq k x = zero
  Sq_mul : ∀ {i j k x y}, InDeg i x → InDeg j y →
    Sq k (mul x y) = f2Sum zero add (k + 1) (fun a => mul (Sq a x) (Sq (k - a) y))

/-- Morphism of graded `𝔽₂`-algebras commuting with all Steenrod squares. -/
structure SteenrodHom (A B : GradedF2SteenrodAlg) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)
  map_deg : ∀ {d x}, A.InDeg d x → B.InDeg d (toFun x)
  map_Sq : ∀ k x, toFun (A.Sq k x) = B.Sq k (toFun x)

/-- Positive integer power `x^n` (`n ≥ 1`) in a `GradedF2SteenrodAlg` (returning `0` at `n = 0`
so no multiplicative unit is required in reduced cohomology). -/
def powA (A : GradedF2SteenrodAlg) (x : A.Carrier) : Nat → A.Carrier
  | 0 => A.zero
  | 1 => x
  | n + 2 => A.mul (powA A x (n + 1)) x

/-- The explicit degree-15 mod-2 Steenrod obstruction for codimension-3 oriented submanifolds:
`Θ(x) := x⁵ + x² · Sq⁴(Sq²(x)) + (Sq²(x))³`. -/
def thomObstruction (A : GradedF2SteenrodAlg) (x : A.Carrier) : A.Carrier :=
  A.add (A.add (powA A x 5) (A.mul (powA A x 2) (A.Sq 4 (A.Sq 2 x))))
        (powA A (A.Sq 2 x) 3)

/-- Wu–Thom data for codimension-3 oriented Thom space cohomology `H*(MSO(3); 𝔽₂)`:
a degree-3 Thom class `U` and Stiefel–Whitney classes `w₂, w₃` satisfying the fundamental
Wu–Thom relations `Sq¹ U = 0`, `Sq² U = w₂ U`, `Sq³ U = w₃ U`, and `Sq¹ w₂ = w₃`. -/
structure WuThomMSO3 (A : GradedF2SteenrodAlg) where
  U : A.Carrier
  w2 : A.Carrier
  w3 : A.Carrier
  U_deg : A.InDeg 3 U
  w2_deg : A.InDeg 2 w2
  w3_deg : A.InDeg 3 w3
  Sq1_U : A.Sq 1 U = A.zero
  Sq2_U : A.Sq 2 U = A.mul w2 U
  Sq3_U : A.Sq 3 U = A.mul w3 U
  Sq1_w2 : A.Sq 1 w2 = w3

/-- Minimal first-principles abelian group representing integral cohomology `H³(M; ℤ)`. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add_cancel : ∀ a, add (neg a) a = zero

/-- Natural-number scalar multiplication `n • a` in an `AbGrp`. -/
def nsmul (G : AbGrp) : Nat → G.Carrier → G.Carrier
  | 0, _ => G.zero
  | n + 1, a => G.add (nsmul G n a) a

/-- Integer scalar multiplication `ν • a` in an `AbGrp`. -/
def zsmul (G : AbGrp) (ν : Int) (a : G.Carrier) : G.Carrier :=
  match ν with
  | Int.ofNat n => nsmul G n a
  | Int.negSucc n => G.neg (nsmul G (n + 1) a)

/-- Mod-2 reduction homomorphism `red₂ : H^d(M; ℤ) → H^d(M; 𝔽₂)` landing in degree `d`. -/
structure Mod2Reduction (G : AbGrp) (A : GradedF2SteenrodAlg) (d : Nat) where
  red2 : G.Carrier → A.Carrier
  map_zero : red2 G.zero = A.zero
  map_add : ∀ x y, red2 (G.add x y) = A.add (red2 x) (red2 y)
  map_neg : ∀ x, red2 (G.neg x) = red2 x
  map_deg : ∀ x, A.InDeg d (red2 x)

/-- Codimension-3 Pontryagin–Thom realizability of `c ∈ H³(M; ℤ)` by a smoothly embedded
closed oriented submanifold: the mod-2 reduction `red₂(c)` is the pullback of the Thom class
`U` of some `WuThomMSO3` algebra along a Steenrod-algebra morphism `f : H*(MSO(3); 𝔽₂) → H*(M; 𝔽₂)`. -/
def AdmitsCodim3Lift (G : AbGrp) (A : GradedF2SteenrodAlg)
    (R : Mod2Reduction G A 3) (c : G.Carrier) : Prop :=
  ∃ (M : GradedF2SteenrodAlg) (W : WuThomMSO3 M) (f : SteenrodHom M A),
    f.toFun W.U = R.red2 c

/-- Main theorem resolving MathOverflow 463204 in the negative:
1. Universal Wu–Thom computation & vanishing in `H*(MSO(3); 𝔽₂)`: `Sq⁴(Sq² U) = (w₂³ + w₃²) U`
   and `Θ(U) = 0`.
2. Parity invariance of `Θ`: for every odd integer `ν`, `Θ(red₂(ν • c)) = Θ(red₂(c))`;
   for every even integer `ν`, `Θ(red₂(ν • c)) = 0`.
3. Universal obstruction to odd-multiple codimension-3 smooth embedding: if `Θ(red₂(c)) ≠ 0`,
   then no odd multiple `ν • c` admits a codimension-3 Thom–Pontryagin lift.
4. Concrete non-vacuity and refutation witnesses: there exist `(G, A, R, c)` with
   `Θ(red₂(c)) ≠ 0` in degree 15 (so no odd multiple `ν • c` admits a codimension-3 lift,
   corresponding to `m = 15, n = 12, 2n ≥ m`), and there exists a non-trivial `WuThomMSO3`
   algebra with `U ≠ 0`, `Sq² U ≠ 0`, `Sq³ U ≠ 0`, and `Θ(U) = 0`. -/
theorem main :
    (∀ (A : GradedF2SteenrodAlg) (W : WuThomMSO3 A),
      A.Sq 4 (A.Sq 2 W.U) = A.mul (A.add (powA A W.w2 3) (powA A W.w3 2)) W.U ∧
      thomObstruction A W.U = A.zero) ∧
    (∀ (G : AbGrp) (A : GradedF2SteenrodAlg) (R : Mod2Reduction G A 3)
      (c : G.Carrier) (ν : Int),
      (ν % 2 ≠ 0 →
        R.red2 (zsmul G ν c) = R.red2 c ∧
        thomObstruction A (R.red2 (zsmul G ν c)) = thomObstruction A (R.red2 c)) ∧
      (ν % 2 = 0 →
        R.red2 (zsmul G ν c) = A.zero ∧
        thomObstruction A (R.red2 (zsmul G ν c)) = A.zero)) ∧
    (∀ (G : AbGrp) (A : GradedF2SteenrodAlg) (R : Mod2Reduction G A 3) (c : G.Carrier),
      thomObstruction A (R.red2 c) ≠ A.zero →
      ∀ ν : Int, ν % 2 ≠ 0 → ¬ AdmitsCodim3Lift G A R (zsmul G ν c)) ∧
    ((∃ (G : AbGrp) (A : GradedF2SteenrodAlg) (R : Mod2Reduction G A 3) (c : G.Carrier),
      A.InDeg 15 (thomObstruction A (R.red2 c)) ∧
      thomObstruction A (R.red2 c) ≠ A.zero ∧
      (∀ ν : Int, ν % 2 ≠ 0 → ¬ AdmitsCodim3Lift G A R (zsmul G ν c))) ∧
     (∃ (M : GradedF2SteenrodAlg) (W : WuThomMSO3 M),
      W.U ≠ M.zero ∧
      M.Sq 2 W.U ≠ M.zero ∧
      M.Sq 3 W.U ≠ M.zero ∧
      thomObstruction M W.U = M.zero)) := by
  sorry

end OMA.S_mo_463204
