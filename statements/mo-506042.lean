import Mathlib.Init

/-!
# Boundary Morphism of the Gysin Sequence for Infinite Complexes (MathOverflow 506042)

In Quillen's paper *Elementary Proofs of Some Results of Cobordism Theory Using
Steenrod Operations* (Adv. Math. 7, 1971, eq. 4.3, p. 44), for a complex-oriented
cohomology theory `h`, cyclic group `Z_k`, Euler class `v = e(L)` of the complex
line bundle `L -> BZ_k` associated to the universal `Z_k`-torsor `p : pt -> BZ_k`,
and divided `k`-series `phi(v) = [k]_h(v) / v`, Quillen asserts the exact sequence

    h^q(pt) --phi(v)--> h^q(BZ_k) --v--> h^{q+2}(BZ_k)

arising from the commutative square

    h^{q+1}(S^1_{hZ_k}) --d_L--> h^q(BZ_k) --v--> h^{q+2}(BZ_k)
             ^                      ^
             |                      | phi(v)
    h^{q+1}(S^1)        <--~--   h^q(pt)

where the top row is the Thom-Gysin sequence of `L -> BZ_k`, the bottom horizontal
map is the suspension isomorphism on reduced cohomology, and the left vertical
isomorphism is the transfer / Gysin pushforward on the circle `S^1 -> S^1/Z_k`.

MathOverflow 506042 asks why this square commutes (and hence why Quillen's
sequence eq. 4.3 is exact).

We formalize from first principles:
1. Graded abelian groups (`AbGroup`, `AbHom`) and the full complex-oriented
   Thom-Gysin and Gysin pushforward data (`QuillenGysinSetup`) for the Cartesian
   pullback of `L -> BZ_k` along the universal `Z_k`-torsor `p : pt -> BZ_k`,
   encoding the Thom isomorphism, Euler class, pair long exact sequences,
   projection formula, Cartesian base change, boundary compatibility, and
   Quillen's torsor formula `p_*(1) = phi(v)`.
2. Commutative rings (`CommRingData`), formal power series (`FPS`), 1-dimensional
   formal group laws (`FormalGroupLaw`), their `k`-series (`kSeries`), and their
   divided `k`-series (`dividedKSeries`).
3. The main theorem (`main`) proving:
   - Identification of Quillen's right vertical map with `p_*`, existence and
     uniqueness of the suspension isomorphism on reduced cohomology of `S^1`,
     and commutativity of Quillen's square.
   - Exactness of Quillen's sequence `h^q(pt) -> h^q(BZ_k) -> h^{q+2}(BZ_k)`.
   - Non-vacuity: for every `k >= 2`, there exists a non-trivial instance of
     `QuillenGysinSetup` (realizing `H^*(-; Z)` with `v != 0` and `phi(v) != 0`).
   - Universal formal-group-law exactness: for every commutative ring `R`,
     formal group law `F`, and `k : Nat`, `[k]_F(v) = v * phi_F(v)`,
     `phi_F(0) = k * 1_R`, and the sequence
     `R --(* phi_F(v))--> R[[v]]/([k]_F(v)) --(* v)--> R[[v]]/([k]_F(v))`
     is exact.
-/

namespace OMA.S_mo_506042

/-! ### 1. Abelian Groups and Homomorphisms -/

structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : Carrier, add zero a = a
  add_comm : ∀ a b : Carrier, add a b = add b a
  neg_add_cancel : ∀ a : Carrier, add (neg a) a = zero

structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ x y : A.Carrier, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-! ### 2. Complex-Oriented Thom-Gysin and Gysin Pushforward Setup -/

/-- Complex-oriented cohomology and Gysin pushforward data for the pullback of
the associated complex line bundle `L -> BZ_k` along the universal `Z_k`-torsor
`p : pt -> BZ_k` (yielding the trivial bundle `p^* L -> pt` with disk/sphere
pair `(D^2, S^1) -> (D(L), S(L))`). -/
structure QuillenGysinSetup where
  /-- Cohomology groups `h^q(pt)` and `h^q(BZ_k)`. -/
  hPt : Int → AbGroup
  hBZ : Int → AbGroup
  /-- Cohomology of the disk bundle `D(L)`, sphere bundle `S(L)`, and pair `(D(L), S(L))`. -/
  hDL : Int → AbGroup
  hSL : Int → AbGroup
  hPairL : Int → AbGroup
  /-- Cohomology of the trivial bundle `D^2`, `S^1`, and pair `(D^2, S^1)` over `pt`. -/
  hD0 : Int → AbGroup
  hS0 : Int → AbGroup
  hPair0 : Int → AbGroup
  /-- Unit in `h^0(pt)` and cup-product actions of degree 0 and degree 2 classes. -/
  onePt : (hPt 0).Carrier
  mul0Pt : ∀ q : Int, (hPt 0).Carrier → (hPt q).Carrier → (hPt q).Carrier
  one_mul0Pt : ∀ (q : Int) (x : (hPt q).Carrier), mul0Pt q onePt x = x
  mul0BZ : ∀ q : Int, (hBZ 0).Carrier → (hBZ q).Carrier → (hBZ q).Carrier
  mul2BZ : ∀ q : Int, (hBZ 2).Carrier → (hBZ q).Carrier → (hBZ (q + 2)).Carrier
  /-- Relative cup products `h^2(D, S) x h^q(D) -> h^{q+2}(D, S)`. -/
  relMulL : ∀ q : Int, (hPairL 2).Carrier → (hDL q).Carrier → (hPairL (q + 2)).Carrier
  relMul0 : ∀ q : Int, (hPair0 2).Carrier → (hD0 q).Carrier → (hPair0 (q + 2)).Carrier
  /-- Pullbacks along `c : BZ_k -> pt` and `p : pt -> BZ_k` with `c o p = id`. -/
  cStar : ∀ q : Int, AbHom (hPt q) (hBZ q)
  pStar : ∀ q : Int, AbHom (hBZ q) (hPt q)
  pStar_cStar : ∀ (q : Int) (x : (hPt q).Carrier), (pStar q).toFun ((cStar q).toFun x) = x
  /-- Disk bundle projection, zero section, pair maps, and basepoint for `L -> BZ_k`. -/
  piDL : ∀ q : Int, AbHom (hBZ q) (hDL q)
  zL : ∀ q : Int, AbHom (hDL q) (hBZ q)
  zL_piDL : ∀ (q : Int) (y : (hBZ q).Carrier), (zL q).toFun ((piDL q).toFun y) = y
  piDL_zL : ∀ (q : Int) (d : (hDL q).Carrier), (piDL q).toFun ((zL q).toFun d) = d
  iL : ∀ q : Int, AbHom (hDL q) (hSL q)
  jL : ∀ q : Int, AbHom (hPairL q) (hDL q)
  deltaL : ∀ q : Int, AbHom (hSL (q + 1)) (hPairL (q + 2))
  bL : ∀ q : Int, AbHom (hSL q) (hPt q)
  bL_section : ∀ (q : Int) (x : (hPt q).Carrier),
    (bL q).toFun ((iL q).toFun ((piDL q).toFun ((cStar q).toFun x))) = x
  /-- Disk bundle projection, zero section, pair maps, and basepoint for `p^* L -> pt`. -/
  piD0 : ∀ q : Int, AbHom (hPt q) (hD0 q)
  z0 : ∀ q : Int, AbHom (hD0 q) (hPt q)
  z0_piD0 : ∀ (q : Int) (x : (hPt q).Carrier), (z0 q).toFun ((piD0 q).toFun x) = x
  piD0_z0 : ∀ (q : Int) (d : (hD0 q).Carrier), (piD0 q).toFun ((z0 q).toFun d) = d
  i0 : ∀ q : Int, AbHom (hD0 q) (hS0 q)
  j0 : ∀ q : Int, AbHom (hPair0 q) (hD0 q)
  delta0 : ∀ q : Int, AbHom (hS0 (q + 1)) (hPair0 (q + 2))
  b0 : ∀ q : Int, AbHom (hS0 q) (hPt q)
  b0_section : ∀ (q : Int) (x : (hPt q).Carrier),
    (b0 q).toFun ((i0 q).toFun ((piD0 q).toFun x)) = x
  /-- Pullback along the Cartesian map of pairs `(D^2, S^1) -> (D(L), S(L))`. -/
  pTildePairStar : ∀ q : Int, AbHom (hPairL q) (hPair0 q)
  /-- Thom classes and naturality `pTilde^*(u_L) = u_0`. -/
  uL : (hPairL 2).Carrier
  u0 : (hPair0 2).Carrier
  thom_natural : (pTildePairStar 2).toFun uL = u0
  /-- Thom isomorphism inverses `Phi_L^{-1}` and `Phi_0^{-1}`. -/
  thomInvL : ∀ q : Int, AbHom (hPairL (q + 2)) (hBZ q)
  thomInvL_left : ∀ (q : Int) (y : (hBZ q).Carrier),
    (thomInvL q).toFun (relMulL q uL ((piDL q).toFun y)) = y
  thomInvL_right : ∀ (q : Int) (w : (hPairL (q + 2)).Carrier),
    relMulL q uL ((piDL q).toFun ((thomInvL q).toFun w)) = w
  thomInv0 : ∀ q : Int, AbHom (hPair0 (q + 2)) (hPt q)
  thomInv0_left : ∀ (q : Int) (x : (hPt q).Carrier),
    (thomInv0 q).toFun (relMul0 q u0 ((piD0 q).toFun x)) = x
  thomInv0_right : ∀ (q : Int) (w : (hPair0 (q + 2)).Carrier),
    relMul0 q u0 ((piD0 q).toFun ((thomInv0 q).toFun w)) = w
  /-- Compatibility of `z_L^* o j_L^*` with the relative cup product (Euler class). -/
  zL_jL_relMulL : ∀ (q : Int) (u : (hPairL 2).Carrier) (y : (hBZ q).Carrier),
    (zL (q + 2)).toFun ((jL (q + 2)).toFun (relMulL q u ((piDL q).toFun y))) =
      mul2BZ q ((zL 2).toFun ((jL 2).toFun u)) y
  /-- Pair long exact sequence axioms for `(D(L), S(L))` and `(D^2, S^1)`. -/
  deltaL_iL : ∀ (q : Int) (d : (hDL (q + 1)).Carrier),
    (deltaL q).toFun ((iL (q + 1)).toFun d) = (hPairL (q + 2)).zero
  exact_L_at_Pair : ∀ (q : Int) (w : (hPairL (q + 2)).Carrier),
    (jL (q + 2)).toFun w = (hDL (q + 2)).zero ↔ ∃ s : (hSL (q + 1)).Carrier, (deltaL q).toFun s = w
  exact_0_at_S0 : ∀ (q : Int) (s : (hS0 (q + 1)).Carrier),
    (delta0 q).toFun s = (hPair0 (q + 2)).zero ↔ ∃ d : (hD0 (q + 1)).Carrier, (i0 (q + 1)).toFun d = s
  exact_0_at_Pair : ∀ (q : Int) (w : (hPair0 (q + 2)).Carrier),
    (j0 (q + 2)).toFun w = (hD0 (q + 2)).zero ↔ ∃ s : (hS0 (q + 1)).Carrier, (delta0 q).toFun s = w
  i0_j0 : ∀ (q : Int) (w : (hPair0 q).Carrier),
    (i0 q).toFun ((j0 q).toFun w) = (hS0 q).zero
  /-- Gysin pushforwards `p_*`, `p_{D,*}`, `pTilde_*`, `(pTilde_S)_*`. -/
  pPush : ∀ q : Int, AbHom (hPt q) (hBZ q)
  pDPush : ∀ q : Int, AbHom (hD0 q) (hDL q)
  pTildePush : ∀ q : Int, AbHom (hPair0 q) (hPairL q)
  pSPush : ∀ q : Int, AbHom (hS0 q) (hSL q)
  /-- Divided `k`-series class `phi(v) in h^0(BZ_k)`. -/
  divK : (hBZ 0).Carrier
  /-- Projection formula for `p_*`. -/
  proj_pPush : ∀ (q : Int) (a : (hPt 0).Carrier) (b : (hBZ q).Carrier),
    (pPush q).toFun (mul0Pt q a ((pStar q).toFun b)) = mul0BZ q ((pPush 0).toFun a) b
  /-- Projection formula for `pTilde_*` on the disk-sphere pair. -/
  proj_pTildePush : ∀ (q : Int) (u : (hPairL 2).Carrier) (d : (hD0 q).Carrier),
    (pTildePush (q + 2)).toFun (relMul0 q ((pTildePairStar 2).toFun u) d) =
      relMulL q u ((pDPush q).toFun d)
  /-- Cartesian base change `p_{D,*} o pi_{D,0}^* = pi_D^* o p_*`. -/
  base_change : ∀ (q : Int) (x : (hPt q).Carrier),
    (pDPush q).toFun ((piD0 q).toFun x) = (piDL q).toFun ((pPush q).toFun x)
  /-- Compatibility of the Gysin pushforward with the pair boundary homomorphism. -/
  push_delta : ∀ (q : Int) (s : (hS0 (q + 1)).Carrier),
    (pTildePush (q + 2)).toFun ((delta0 q).toFun s) = (deltaL q).toFun ((pSPush (q + 1)).toFun s)
  /-- Quillen's torsor formula `p_*(1) = phi(e(L))`. -/
  quillen_torsor_one : (pPush 0).toFun onePt = divK
  /-- Transfer on reduced cohomology of the circle `S^1 -> S^1 / Z_k`. -/
  pSPush_reduced_maps : ∀ (q : Int) (s : (hS0 q).Carrier),
    (b0 q).toFun s = (hPt q).zero → (bL q).toFun ((pSPush q).toFun s) = (hPt q).zero
  pSPush_reduced_surj : ∀ (q : Int) (t : (hSL q).Carrier),
    (bL q).toFun t = (hPt q).zero →
      ∃ s : (hS0 q).Carrier, (b0 q).toFun s = (hPt q).zero ∧ (pSPush q).toFun s = t

/-- Euler class `v = e(L) = z_L^*(j_L^*(u_L)) in h^2(BZ_k)`. -/
def QuillenGysinSetup.eulerClass (S : QuillenGysinSetup) : (S.hBZ 2).Carrier :=
  (S.zL 2).toFun ((S.jL 2).toFun S.uL)

/-- Thom-Gysin boundary morphism `d_L = Phi_L^{-1} o delta_L : h^{q+1}(S(L)) -> h^q(BZ_k)`. -/
def QuillenGysinSetup.gysinBoundaryL (S : QuillenGysinSetup) (q : Int)
    (s : (S.hSL (q + 1)).Carrier) : (S.hBZ q).Carrier :=
  (S.thomInvL q).toFun ((S.deltaL q).toFun s)

/-- Thom-Gysin boundary morphism `d_0 = Phi_0^{-1} o delta_0 : h^{q+1}(S^1) -> h^q(pt)`
for the trivial line bundle over `pt` (the inverse of the suspension isomorphism on
reduced cohomology). -/
def QuillenGysinSetup.gysinBoundary0 (S : QuillenGysinSetup) (q : Int)
    (s : (S.hS0 (q + 1)).Carrier) : (S.hPt q).Carrier :=
  (S.thomInv0 q).toFun ((S.delta0 q).toFun s)

/-! ### 3. Commutative Rings, Formal Power Series, and Formal Group Laws -/

structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c : Carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : Carrier, add zero a = a
  add_comm : ∀ a b : Carrier, add a b = add b a
  neg_add_cancel : ∀ a : Carrier, add (neg a) a = zero
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_comm : ∀ a b : Carrier, mul a b = mul b a
  left_distrib : ∀ a b c : Carrier, mul a (add b c) = add (mul a b) (mul a c)

def natCast (R : CommRingData) : Nat → R.Carrier
  | 0 => R.zero
  | n + 1 => R.add (natCast R n) R.one

/-- Finite sum `sum_{i=0}^{n} f(i)` in `R`. -/
def sumTo (R : CommRingData) (f : Nat → R.Carrier) : Nat → R.Carrier
  | 0 => f 0
  | n + 1 => R.add (sumTo R f n) (f (n + 1))

/-- Formal power series `R[[v]]` represented by coefficient sequences `Nat -> R`. -/
abbrev FPS (R : CommRingData) : Type := Nat → R.Carrier

def fpsZero (R : CommRingData) : FPS R := fun _ => R.zero

def fpsOne (R : CommRingData) : FPS R := fun n =>
  match n with
  | 0 => R.one
  | _ + 1 => R.zero

def fpsVar (R : CommRingData) : FPS R := fun n =>
  match n with
  | 1 => R.one
  | _ => R.zero

def fpsAdd (R : CommRingData) (f g : FPS R) : FPS R :=
  fun n => R.add (f n) (g n)

def fpsScale (R : CommRingData) (c : R.Carrier) (f : FPS R) : FPS R :=
  fun n => R.mul c (f n)

def fpsMul (R : CommRingData) (f g : FPS R) : FPS R :=
  fun n => sumTo R (fun i => R.mul (f i) (g (n - i))) n

def fpsPow (R : CommRingData) (f : FPS R) : Nat → FPS R
  | 0 => fpsOne R
  | k + 1 => fpsMul R (fpsPow R f k) f

/-- A 1-dimensional commutative formal group law `F(X, Y) = sum_{i,j} c_{i,j} X^i Y^j`
over `R` satisfying `F(X, 0) = X`, `F(0, Y) = Y`, and `F(X, Y) = F(Y, X)`. -/
structure FormalGroupLaw (R : CommRingData) where
  coeff : Nat → Nat → R.Carrier
  coeff_zero_zero : coeff 0 0 = R.zero
  coeff_one_zero : coeff 1 0 = R.one
  coeff_zero_one : coeff 0 1 = R.one
  coeff_n_zero : ∀ n : Nat, coeff (n + 2) 0 = R.zero
  coeff_zero_m : ∀ m : Nat, coeff 0 (m + 2) = R.zero
  coeff_comm : ∀ i j : Nat, coeff i j = coeff j i

/-- Evaluation `F(f, g)` of a formal group law on power series `f, g` with zero
constant term (using the truncated finite double sum at each degree `n`). -/
def fpsEvalFGL (R : CommRingData) (F : FormalGroupLaw R) (f g : FPS R) : FPS R :=
  fun n =>
    sumTo R (fun i =>
      sumTo R (fun j =>
        R.mul (F.coeff i j) (fpsMul R (fpsPow R f i) (fpsPow R g j) n))
      (n - i)) n

/-- The `k`-series `[k]_F(v)` of a formal group law `F`, defined recursively by
`[0]_F(v) = 0` and `[k+1]_F(v) = F([k]_F(v), v)`. -/
def kSeries (R : CommRingData) (F : FormalGroupLaw R) : Nat → FPS R
  | 0 => fpsZero R
  | k + 1 => fpsEvalFGL R F (kSeries R F k) (fpsVar R)

/-- The divided `k`-series `phi_F(v) = [k]_F(v) / v`. -/
def dividedKSeries (R : CommRingData) (F : FormalGroupLaw R) (k : Nat) : FPS R :=
  fun n => kSeries R F k (n + 1)

/-! ### 4. Main Theorem (MathOverflow 506042) -/

theorem main :
    (∀ (S : QuillenGysinSetup) (q : Int),
      (∀ x : (S.hPt q).Carrier,
        (S.pPush q).toFun x = S.mul0BZ q S.divK ((S.cStar q).toFun x)) ∧
      (∀ x : (S.hPt q).Carrier,
        ∃ u : (S.hS0 (q + 1)).Carrier,
          ((S.b0 (q + 1)).toFun u = (S.hPt (q + 1)).zero ∧ S.gysinBoundary0 q u = x) ∧
          ∀ u' : (S.hS0 (q + 1)).Carrier,
            (S.b0 (q + 1)).toFun u' = (S.hPt (q + 1)).zero →
            S.gysinBoundary0 q u' = x → u' = u) ∧
      (∀ (x : (S.hPt q).Carrier) (u : (S.hS0 (q + 1)).Carrier),
        (S.b0 (q + 1)).toFun u = (S.hPt (q + 1)).zero →
        S.gysinBoundary0 q u = x →
        S.gysinBoundaryL q ((S.pSPush (q + 1)).toFun u) =
          S.mul0BZ q S.divK ((S.cStar q).toFun x))) ∧
    (∀ (S : QuillenGysinSetup) (q : Int) (y : (S.hBZ q).Carrier),
      S.mul2BZ q S.eulerClass y = (S.hBZ (q + 2)).zero ↔
        ∃ x : (S.hPt q).Carrier, S.mul0BZ q S.divK ((S.cStar q).toFun x) = y) ∧
    (∀ k : Nat, k ≥ 2 →
      ∃ S : QuillenGysinSetup,
        S.eulerClass ≠ (S.hBZ 2).zero ∧ S.divK ≠ (S.hBZ 0).zero) ∧
    (∀ (R : CommRingData) (F : FormalGroupLaw R) (k : Nat),
      kSeries R F k = fpsMul R (fpsVar R) (dividedKSeries R F k) ∧
      dividedKSeries R F k 0 = natCast R k ∧
      ∀ f : FPS R,
        (∃ g : FPS R, fpsMul R (fpsVar R) f = fpsMul R (kSeries R F k) g) ↔
          (∃ (c : R.Carrier) (h : FPS R),
            f = fpsAdd R (fpsScale R c (dividedKSeries R F k))
                  (fpsMul R (kSeries R F k) h))) := by
  sorry

end OMA.S_mo_506042
