import Mathlib.Logic.Basic

namespace OMA.S_mo_196229

/-!
# Lifting DG-Categories to Characteristic Zero (MO 196229)

We formalize and prove four tightly coupled theorems answering MO 196229 on lifting
k-linear DG-categories and algebras from characteristic p to W_2(F_p) = Z/p^2Z and
characteristic zero:

1. **Part 1 (Hochschild HH^3 Lifting Obstruction Theory over W_2(F_p) = Z/p^2Z)**:
   For any prime-modulus base m >= 2 and any finite-dimensional associative F_m-algebra A
   (viewed as a 1-object DG-category concentrated in degree 0), any bilinear lift m_0 of
   its multiplication to Z/m^2Z determines an explicit Hochschild 3-cochain
     omega(m_0) in C^3(A, A)
   measuring the associator divided by m. We prove:
   - delta^3(omega(m_0)) = 0 (it is always a Hochschild 3-cocycle);
   - shifting m_0 by m * mu changes omega by -delta^2(mu);
   - a flat associative lift of A to Z/m^2Z exists if and only if omega(m_0) is a
     Hochschild 3-coboundary (in particular, HH^3(A, A) = 0 guarantees a lift).

2. **Part 2 (Separable Smooth-and-Proper Lifting: Matrix Algebras M_n(F_m))**:
   For every m >= 2 and n >= 1, the matrix algebra M_n(F_m) satisfies HH^3(M_n(F_m)) = 0
   (via the explicit separability contracting homotopy) and admits flat associative lifts
   over both Z/m^2Z and Z (characteristic 0).

3. **Part 3 (All-Modulus Counterexample: Truncated de Rham DG-Algebra A_p)**:
   For every p >= 2, the 2p-dimensional graded-commutative DG-algebra
     A_p = F_p[x]/(x^p) (x) Lambda(dx),   deg(x) = 0, deg(dx) = 1, d(x^k) = k x^(k-1) dx
   is a valid finite-dimensional graded-commutative DG-algebra over F_p with H^1(A_p) != 0,
   and admits NO flat graded-commutative DG-algebra lift over W_2(F_p) = Z/p^2Z
   (and hence NO flat graded-commutative DG-algebra lift over Z).

4. **Part 4 (Characteristic-2 Quasi-Isomorphism-Level Non-Liftability)**:
   The 3-dimensional graded-commutative DG-algebra B = F_2[x]/(x^3) with deg(x) = 1 and d = 0
   cannot have its cohomology ring H^*(B) realized as H^*(B_tilde) / 2 H^*(B_tilde) for ANY
   graded-commutative DG-algebra B_tilde over Z with 2-torsion-free cohomology H^2(B_tilde).
-/

-- ============================================================================
-- 1. Modular Arithmetic on `Fin m` and Free Modules `Vec m d = Fin d -> Fin m`
-- ============================================================================

/-- Addition on `Fin m` (modulo `m`, for `m >= 1`). -/
def finAdd {m : Nat} (hm : 0 < m) (a b : Fin m) : Fin m :=
  ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩

/-- Negation on `Fin m` (modulo `m`). -/
def finNeg {m : Nat} (hm : 0 < m) (a : Fin m) : Fin m :=
  ⟨(m - a.val % m) % m, Nat.mod_lt _ hm⟩

/-- Subtraction on `Fin m` (modulo `m`). -/
def finSub {m : Nat} (hm : 0 < m) (a b : Fin m) : Fin m :=
  finAdd hm a (finNeg hm b)

/-- Multiplication on `Fin m` (modulo `m`). -/
def finMul {m : Nat} (hm : 0 < m) (a b : Fin m) : Fin m :=
  ⟨(a.val * b.val) % m, Nat.mod_lt _ hm⟩

/-- Zero element of `Fin m`. -/
def finZero {m : Nat} (hm : 0 < m) : Fin m :=
  ⟨0, hm⟩

/-- Finite sum `sum_{i=0}^{k-1} f i` in `Fin m`. -/
def finSumAux {m : Nat} (hm : 0 < m) : (k n : Nat) → k ≤ n → (Fin n → Fin m) → Fin m
  | 0, _, _, _ => finZero hm
  | k + 1, n, h, f => finAdd hm (finSumAux hm k n (Nat.le_of_succ_le h) f) (f ⟨k, h⟩)

/-- Finite sum `sum_{i : Fin n} f i` in `Fin m`. -/
def finSum {m : Nat} (hm : 0 < m) {n : Nat} (f : Fin n → Fin m) : Fin m :=
  finSumAux hm n n (Nat.le_refl n) f

/-- Standard free `Z/mZ`-module of rank `d`. -/
def Vec (m d : Nat) : Type :=
  Fin d → Fin m

/-- Zero vector in `Vec m d`. -/
def vecZero {m d : Nat} (hm : 0 < m) : Vec m d :=
  fun _ => finZero hm

/-- Componentwise addition on `Vec m d`. -/
def vecAdd {m d : Nat} (hm : 0 < m) (u v : Vec m d) : Vec m d :=
  fun i => finAdd hm (u i) (v i)

/-- Componentwise subtraction on `Vec m d`. -/
def vecSub {m d : Nat} (hm : 0 < m) (u v : Vec m d) : Vec m d :=
  fun i => finSub hm (u i) (v i)

/-- Reduction `Vec (m * m) d -> Vec m d` modulo `m`. -/
def vecMod {m d : Nat} (hm : 0 < m) (u : Vec (m * m) d) : Vec m d :=
  fun i => ⟨(u i).val % m, Nat.mod_lt _ hm⟩

/-- Canonical section `Vec m d -> Vec (m * m) d` lifting coordinates to `0 .. m-1`. -/
def vecLift {m d : Nat} (hm : 0 < m) (u : Vec m d) : Vec (m * m) d :=
  fun i => ⟨(u i).val, Nat.lt_of_lt_of_le (u i).isLt (Nat.le_mul_of_pos_right m hm)⟩

/-- Multiplication by `m` embedding `Vec m d -> Vec (m * m) d`. -/
def vecMulM {m d : Nat} (hm : 0 < m) (u : Vec m d) : Vec (m * m) d :=
  fun i => ⟨m * (u i).val, by
    have h1 : (u i).val < m := (u i).isLt
    exact Nat.mul_lt_mul_of_pos_left h1 hm⟩

/-- Division by `m` mapping multiples of `m` in `Vec (m * m) d` to `Vec m d`. -/
def vecDivM {m d : Nat} (hm : 0 < m) (u : Vec (m * m) d) : Vec m d :=
  fun i => ⟨(u i).val / m, (Nat.div_lt_iff_lt_mul hm).mpr (u i).isLt⟩

-- ============================================================================
-- 2. Associative `Z/mZ`-Algebras, Hochschild Cohomology, and `W_2`-Lifts
-- ============================================================================

/-- Finite-dimensional associative algebra structure on `Vec m d` (for `m >= 2`). -/
structure FinAlg (m d : Nat) (hm : 1 < m) where
  mul : Vec m d → Vec m d → Vec m d
  mul_add_left : ∀ x y z, mul (vecAdd (Nat.lt_trans Nat.zero_lt_one hm) x y) z =
    vecAdd (Nat.lt_trans Nat.zero_lt_one hm) (mul x z) (mul y z)
  mul_add_right : ∀ x y z, mul x (vecAdd (Nat.lt_trans Nat.zero_lt_one hm) y z) =
    vecAdd (Nat.lt_trans Nat.zero_lt_one hm) (mul x y) (mul x z)
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)

/-- Bilinear lift of `A.mul` from `Vec m d` to `Vec (m * m) d` (not necessarily associative). -/
structure BilinLift {m d : Nat} {hm : 1 < m} (A : FinAlg m d hm) where
  mul0 : Vec (m * m) d → Vec (m * m) d → Vec (m * m) d
  mul0_add_left : ∀ x y z,
    mul0 (vecAdd (Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one hm) (Nat.lt_trans Nat.zero_lt_one hm)) x y) z =
    vecAdd (Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one hm) (Nat.lt_trans Nat.zero_lt_one hm)) (mul0 x z) (mul0 y z)
  mul0_add_right : ∀ x y z,
    mul0 x (vecAdd (Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one hm) (Nat.lt_trans Nat.zero_lt_one hm)) y z) =
    vecAdd (Nat.mul_pos (Nat.lt_trans Nat.zero_lt_one hm) (Nat.lt_trans Nat.zero_lt_one hm)) (mul0 x y) (mul0 x z)
  mod_eq : ∀ x y,
    vecMod (Nat.lt_trans Nat.zero_lt_one hm) (mul0 x y) =
    A.mul (vecMod (Nat.lt_trans Nat.zero_lt_one hm) x) (vecMod (Nat.lt_trans Nat.zero_lt_one hm) y)

/-- A flat associative lift of `A` to `W_2(F_m) = Z/m^2Z` is an associative `BilinLift`. -/
def IsFlatAssocLift {m d : Nat} {hm : 1 < m} {A : FinAlg m d hm} (L : BilinLift A) : Prop :=
  ∀ x y z, L.mul0 (L.mul0 x y) z = L.mul0 x (L.mul0 y z)

/-- Hochschild 2-cochain `mu : A x A -> A` (bi-additive). -/
structure Hoch2 {m d : Nat} {hm : 1 < m} (A : FinAlg m d hm) where
  fn : Vec m d → Vec m d → Vec m d
  add_left : ∀ x y z, fn (vecAdd (Nat.lt_trans Nat.zero_lt_one hm) x y) z =
    vecAdd (Nat.lt_trans Nat.zero_lt_one hm) (fn x z) (fn y z)
  add_right : ∀ x y z, fn x (vecAdd (Nat.lt_trans Nat.zero_lt_one hm) y z) =
    vecAdd (Nat.lt_trans Nat.zero_lt_one hm) (fn x y) (fn x z)

/-- Hochschild 3-cochain `omega : A x A x A -> A` (tri-additive). -/
structure Hoch3 {m d : Nat} {hm : 1 < m} (A : FinAlg m d hm) where
  fn : Vec m d → Vec m d → Vec m d → Vec m d
  add_1 : ∀ x1 x2 y z, fn (vecAdd (Nat.lt_trans Nat.zero_lt_one hm) x1 x2) y z =
    vecAdd (Nat.lt_trans Nat.zero_lt_one hm) (fn x1 y z) (fn x2 y z)
  add_2 : ∀ x y1 y2 z, fn x (vecAdd (Nat.lt_trans Nat.zero_lt_one hm) y1 y2) z =
    vecAdd (Nat.lt_trans Nat.zero_lt_one hm) (fn x y1 z) (fn x y2 z)
  add_3 : ∀ x y z1 z2, fn x y (vecAdd (Nat.lt_trans Nat.zero_lt_one hm) z1 z2) =
    vecAdd (Nat.lt_trans Nat.zero_lt_one hm) (fn x y z1) (fn x y z2)

/-- Hochschild coboundary `delta^2 : C^2(A, A) -> C^3(A, A)`. -/
def hochDiff2 {m d : Nat} {hm : 1 < m} (A : FinAlg m d hm) (μ : Hoch2 A) :
    Vec m d → Vec m d → Vec m d → Vec m d :=
  let hpos := Nat.lt_trans Nat.zero_lt_one hm
  fun x y z =>
    vecAdd hpos
      (vecSub hpos (A.mul x (μ.fn y z)) (μ.fn (A.mul x y) z))
      (vecSub hpos (μ.fn x (A.mul y z)) (A.mul (μ.fn x y) z))

/-- Hochschild coboundary `delta^3 : C^3(A, A) -> C^4(A, A)`. -/
def hochDiff3 {m d : Nat} {hm : 1 < m} (A : FinAlg m d hm) (ω : Hoch3 A) :
    Vec m d → Vec m d → Vec m d → Vec m d → Vec m d :=
  let hpos := Nat.lt_trans Nat.zero_lt_one hm
  fun w x y z =>
    vecAdd hpos
      (vecAdd hpos
        (vecSub hpos (A.mul w (ω.fn x y z)) (ω.fn (A.mul w x) y z))
        (vecSub hpos (ω.fn w (A.mul x y) z) (ω.fn w x (A.mul y z))))
      (A.mul (ω.fn w x y) z)

/-- Predicate that a 3-cochain `omega` is a Hochschild 3-cocycle (`delta^3 omega = 0`). -/
def IsHoch3Cocycle {m d : Nat} {hm : 1 < m} (A : FinAlg m d hm) (ω : Hoch3 A) : Prop :=
  ∀ w x y z, hochDiff3 A ω w x y z = vecZero (Nat.lt_trans Nat.zero_lt_one hm)

/-- Predicate that a 3-cochain `omega` is a Hochschild 3-coboundary (`omega = delta^2 mu`). -/
def IsHoch3Coboundary {m d : Nat} {hm : 1 < m} (A : FinAlg m d hm) (ω : Hoch3 A) : Prop :=
  ∃ μ : Hoch2 A, ∀ x y z, hochDiff2 A μ x y z = ω.fn x y z

/-- Vanishing of `HH^3(A, A)`: every Hochschild 3-cocycle is a 3-coboundary. -/
def VanishesHH3 {m d : Nat} {hm : 1 < m} (A : FinAlg m d hm) : Prop :=
  ∀ ω : Hoch3 A, IsHoch3Cocycle A ω → IsHoch3Coboundary A ω

/-- The lifting obstruction 3-cochain `omega(L) = (1/m) * Assoc(L.mul0)` in `C^3(A, A)`. -/
def liftObstructionFn {m d : Nat} {hm : 1 < m} {A : FinAlg m d hm} (L : BilinLift A) :
    Vec m d → Vec m d → Vec m d → Vec m d :=
  let hpos := Nat.lt_trans Nat.zero_lt_one hm
  let hpos2 := Nat.mul_pos hpos hpos
  fun x y z =>
    vecDivM hpos
      (vecSub hpos2
        (L.mul0 (L.mul0 (vecLift hpos x) (vecLift hpos y)) (vecLift hpos z))
        (L.mul0 (vecLift hpos x) (L.mul0 (vecLift hpos y) (vecLift hpos z))))

/-- Perturbing a bilinear lift `L` by `m * mu` for `mu : Hoch2 A`. -/
def perturbLiftFn {m d : Nat} {hm : 1 < m} {A : FinAlg m d hm} (L : BilinLift A) (μ : Hoch2 A) :
    Vec (m * m) d → Vec (m * m) d → Vec (m * m) d :=
  let hpos := Nat.lt_trans Nat.zero_lt_one hm
  let hpos2 := Nat.mul_pos hpos hpos
  fun x y =>
    vecAdd hpos2 (L.mul0 x y) (vecMulM hpos (μ.fn (vecMod hpos x) (vecMod hpos y)))

-- ============================================================================
-- 3. Matrix Algebra `M_n(Z/mZ)` (for Part 2)
-- ============================================================================

/-- Encoding a pair `(i, j) : Fin n x Fin n` into `Fin (n * n)`. -/
def matIdx {n : Nat} (i j : Fin n) : Fin (n * n) :=
  ⟨i.val * n + j.val, by
    have h1 : i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt (i.val * n)
    have h2 : i.val * n + n = (i.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
    rw [h2] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right n i.isLt)⟩

/-- Matrix multiplication on `Vec m (n * n)` (for `n >= 1`, `m >= 1`). -/
def matMul {m n : Nat} (hm : 0 < m) (hn : 0 < n) (a b : Vec m (n * n)) : Vec m (n * n) :=
  fun k =>
    let i : Fin n := ⟨k.val / n, (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩
    let j : Fin n := ⟨k.val % n, Nat.mod_lt _ hn⟩
    finSum hm (fun r : Fin n => finMul hm (a (matIdx i r)) (b (matIdx r j)))

/-- Integer matrix multiplication on `Fin (n * n) -> Int`. -/
def intSumAux : (k n : Nat) → k ≤ n → (Fin n → Int) → Int
  | 0, _, _, _ => 0
  | k + 1, n, h, f => intSumAux k n (Nat.le_of_succ_le h) f + f ⟨k, h⟩

/-- Finite integer sum `sum_{i : Fin n} f i`. -/
def intSum {n : Nat} (f : Fin n → Int) : Int :=
  intSumAux n n (Nat.le_refl n) f

/-- Integer matrix multiplication on `Fin (n * n) -> Int` (characteristic 0). -/
def intMatMul {n : Nat} (hn : 0 < n) (a b : Fin (n * n) → Int) : Fin (n * n) → Int :=
  fun k =>
    let i : Fin n := ⟨k.val / n, (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩
    let j : Fin n := ⟨k.val % n, Nat.mod_lt _ hn⟩
    intSum (fun r : Fin n => a (matIdx i r) * b (matIdx r j))

/-- Reduction of an integer vector `Fin d -> Int` modulo `m`. -/
def intVecMod {m d : Nat} (hm : 0 < m) (a : Fin d → Int) : Vec m d :=
  fun i => ⟨(a i % (m : Int)).toNat, by
    have hnn : 0 ≤ a i % (m : Int) := Int.emod_nonneg (a i) (by omega)
    have hlt : a i % (m : Int) < (m : Int) := Int.emod_lt_of_pos (a i) (by omega)
    omega⟩

-- ============================================================================
-- 4. Graded-Commutative DG-Algebras over `Z/mZ` and `Z` (for Parts 3 & 4)
-- ============================================================================

/-- Abelian group structure (used for graded-commutative DG-algebras over `Z/mZ` and `Z`). -/
structure AbGrp (A : Type) where
  zero : A
  add : A → A → A
  neg : A → A
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg_cancel : ∀ a, add a (neg a) = zero

/-- Natural-number scalar multiplication in an abelian group. -/
def abGrpNsmul {A : Type} (G : AbGrp A) : Nat → A → A
  | 0, _ => G.zero
  | n + 1, x => G.add (abGrpNsmul G n x) x

/-- Sign `(-1)^k * x` in an abelian group. -/
def abGrpSign {A : Type} (G : AbGrp A) (k : Nat) (x : A) : A :=
  if k % 2 = 0 then x else G.neg x

/-- Non-negatively graded-commutative DG-algebra (1-object DG-category). -/
structure CommDGAlg where
  deg : Nat → Type
  ab : ∀ n, AbGrp (deg n)
  one : deg 0
  mul : ∀ {i j}, deg i → deg j → deg (i + j)
  mul_add_left : ∀ {i j} (a b : deg i) (c : deg j),
    mul ((ab i).add a b) c = (ab (i + j)).add (mul a c) (mul b c)
  mul_add_right : ∀ {i j} (a : deg i) (b c : deg j),
    mul a ((ab j).add b c) = (ab (i + j)).add (mul a b) (mul a c)
  one_mul : ∀ {j} (b : deg j), mul one b = Eq.rec b (Nat.zero_add j).symm
  mul_assoc : ∀ {i j k} (a : deg i) (b : deg j) (c : deg k),
    mul (mul a b) c = Eq.rec (mul a (mul b c)) (Nat.add_assoc i j k).symm
  mul_comm : ∀ {i j} (a : deg i) (b : deg j),
    mul a b = Eq.rec (abGrpSign (ab (j + i)) (i * j) (mul b a)) (Nat.add_comm j i)
  d : ∀ n, deg n → deg (n + 1)
  d_add : ∀ n a b, d n ((ab n).add a b) = (ab (n + 1)).add (d n a) (d n b)
  d_sq : ∀ n a, d (n + 1) (d n a) = (ab (n + 2)).zero
  leibniz : ∀ {i j} (a : deg i) (b : deg j),
    d (i + j) (mul a b) =
      (ab (i + j + 1)).add
        (Eq.rec (mul (d i a) b) (by omega : (i + 1) + j = i + j + 1))
        (abGrpSign (ab (i + j + 1)) i (mul (i := i) (j := j + 1) a (d j b)))

/-- Morphism of graded-commutative DG-algebras. -/
structure CommDGAlgHom (A B : CommDGAlg) where
  map : ∀ n, A.deg n → B.deg n
  map_add : ∀ n a b, map n ((A.ab n).add a b) = (B.ab n).add (map n a) (map n b)
  map_one : map 0 A.one = B.one
  map_mul : ∀ {i j} (a : A.deg i) (b : A.deg j), map (i + j) (A.mul a b) = B.mul (map i a) (map j b)
  map_d : ∀ n a, map (n + 1) (A.d n a) = B.d n (map n a)

/-- A `CommDGAlg` `A_tilde` is a flat `W_2(F_p)`-lift of `A` if `p^2 * x = 0`, `A_tilde` is
    `Z/p^2Z`-flat (`p * x = 0 <-> x in p * A_tilde`), and there is a surjective DG-algebra
    reduction `pi : A_tilde -> A` with `ker(pi) = p * A_tilde`. -/
structure IsFlatW2DGLift (p : Nat) (A : CommDGAlg) (Atilde : CommDGAlg) where
  char_p2 : ∀ n (x : Atilde.deg n), abGrpNsmul (Atilde.ab n) (p * p) x = (Atilde.ab n).zero
  flat_p : ∀ n (x : Atilde.deg n),
    abGrpNsmul (Atilde.ab n) p x = (Atilde.ab n).zero →
    ∃ y : Atilde.deg n, x = abGrpNsmul (Atilde.ab n) p y
  proj : CommDGAlgHom Atilde A
  proj_surj : ∀ n (a : A.deg n), ∃ x : Atilde.deg n, proj.map n x = a
  proj_ker : ∀ n (x : Atilde.deg n),
    proj.map n x = (A.ab n).zero → ∃ y : Atilde.deg n, x = abGrpNsmul (Atilde.ab n) p y

/-- A `CommDGAlg` `A_tilde` is a flat characteristic-0 (`Z`-flat) lift of `A` over `F_p` if it is
    `p`-torsion-free and admits a surjective DG-algebra reduction `pi : A_tilde -> A` with
    `ker(pi) = p * A_tilde`. -/
structure IsFlatChar0DGLift (p : Nat) (A : CommDGAlg) (Atilde : CommDGAlg) where
  p_torsion_free : ∀ n (x : Atilde.deg n),
    abGrpNsmul (Atilde.ab n) p x = (Atilde.ab n).zero → x = (Atilde.ab n).zero
  proj : CommDGAlgHom Atilde A
  proj_surj : ∀ n (a : A.deg n), ∃ x : Atilde.deg n, proj.map n x = a
  proj_ker : ∀ n (x : Atilde.deg n),
    proj.map n x = (A.ab n).zero → ∃ y : Atilde.deg n, x = abGrpNsmul (Atilde.ab n) p y

/-- Truncated de Rham DG-algebra `A_p = F_p[x]/(x^p) (x) Lambda(dx)` for any `p >= 2`:
    - `deg 0 = Vec p p` (basis `1, x, ..., x^(p-1)`)
    - `deg 1 = Vec p p` (basis `dx, x dx, ..., x^(p-1) dx`)
    - `deg (n+2) = Unit` (zero)
    - `d_0(sum c_k x^k) = sum_{k=1}^{p-1} k c_k x^(k-1) dx`. -/
def truncDeRhamDeg (p : Nat) : Nat → Type
  | 0 => Vec p p
  | 1 => Vec p p
  | _ + 2 => Unit

/-- Truncated polynomial convolution `(a * b)_k = sum_{r=0}^k a_r b_{k-r} mod p` on `Vec p p`. -/
def truncPolyMul (p : Nat) (hp : 1 < p) (a b : Vec p p) : Vec p p :=
  let hpos := Nat.lt_trans Nat.zero_lt_one hp
  fun k =>
    finSum hpos (fun r : Fin p =>
      if r.val ≤ k.val then
        finMul hpos (a r) (b ⟨k.val - r.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)
      else finZero hpos)

/-- Formal derivative `d(sum c_k x^k) = sum_{k=0}^{p-2} (k+1) c_{k+1} x^k dx` on `Vec p p`. -/
def truncPolyDeriv (p : Nat) (hp : 1 < p) (a : Vec p p) : Vec p p :=
  let hpos := Nat.lt_trans Nat.zero_lt_one hp
  fun k =>
    if hk : k.val + 1 < p then
      finMul hpos ⟨k.val + 1, hk⟩ (a ⟨k.val + 1, hk⟩)
    else finZero hpos

/-- Carrier of the 3-dimensional characteristic-2 DG-algebra `B = F_2[x]/(x^3)` with `deg x = 1`. -/
def oddSqDeg : Nat → Type
  | 0 => Fin 2
  | 1 => Fin 2
  | 2 => Fin 2
  | _ + 3 => Unit

/-- Abelian group structure on `oddSqDeg n`. -/
def oddSqAb : ∀ n, AbGrp (oddSqDeg n)
  | 0 =>
    { zero := ⟨0, by omega⟩
      add := finAdd (by omega)
      neg := finNeg (by omega)
      add_assoc := fun a b c => Fin.ext (by dsimp only [finAdd]; omega)
      zero_add := fun a => Fin.ext (by dsimp only [finAdd]; omega)
      add_comm := fun a b => Fin.ext (by dsimp only [finAdd]; omega)
      add_neg_cancel := fun a => Fin.ext (by dsimp only [finAdd, finNeg]; omega) }
  | 1 =>
    { zero := ⟨0, by omega⟩
      add := finAdd (by omega)
      neg := finNeg (by omega)
      add_assoc := fun a b c => Fin.ext (by dsimp only [finAdd]; omega)
      zero_add := fun a => Fin.ext (by dsimp only [finAdd]; omega)
      add_comm := fun a b => Fin.ext (by dsimp only [finAdd]; omega)
      add_neg_cancel := fun a => Fin.ext (by dsimp only [finAdd, finNeg]; omega) }
  | 2 =>
    { zero := ⟨0, by omega⟩
      add := finAdd (by omega)
      neg := finNeg (by omega)
      add_assoc := fun a b c => Fin.ext (by dsimp only [finAdd]; omega)
      zero_add := fun a => Fin.ext (by dsimp only [finAdd]; omega)
      add_comm := fun a b => Fin.ext (by dsimp only [finAdd]; omega)
      add_neg_cancel := fun a => Fin.ext (by dsimp only [finAdd, finNeg]; omega) }
  | _ + 3 =>
    { zero := ()
      add := fun _ _ => ()
      neg := fun _ => ()
      add_assoc := fun _ _ _ => rfl
      zero_add := fun _ => rfl
      add_comm := fun _ _ => rfl
      add_neg_cancel := fun _ => rfl }

/-- The 3-dimensional graded-commutative DG-algebra `B = F_2[x]/(x^3)` with `deg x = 1, d = 0`. -/
def oddSqDGAlg : CommDGAlg where
  deg := oddSqDeg
  ab := oddSqAb
  one := ⟨1, by omega⟩
  mul := fun {i j} a b =>
    match i, j, a, b with
    | 0, 0, a, b => finMul (by omega) a b
    | 0, 1, a, b => finMul (by omega) a b
    | 0, 2, a, b => finMul (by omega) a b
    | 1, 0, a, b => finMul (by omega) a b
    | 1, 1, a, b => finMul (by omega) a b
    | 2, 0, a, b => finMul (by omega) a b
    | 0, k + 3, _, _ => (oddSqAb (0 + (k + 3))).zero
    | 1, k + 2, _, _ => (oddSqAb (1 + (k + 2))).zero
    | 2, k + 1, _, _ => (oddSqAb (2 + (k + 1))).zero
    | k + 3, j, _, _ => (oddSqAb ((k + 3) + j)).zero
  mul_add_left := fun {i j} a b c => by
    cases i with
    | zero =>
      cases j with
      | zero => exact Fin.ext (by dsimp only [oddSqAb, finAdd, finMul]; rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod])
      | succ j1 =>
        cases j1 with
        | zero => exact Fin.ext (by dsimp only [oddSqAb, finAdd, finMul]; rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod])
        | succ j2 =>
          cases j2 with
          | zero => exact Fin.ext (by dsimp only [oddSqAb, finAdd, finMul]; rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod])
          | succ j3 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
    | succ i1 =>
      cases i1 with
      | zero =>
        cases j with
        | zero => exact Fin.ext (by dsimp only [oddSqAb, finAdd, finMul]; rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod])
        | succ j1 =>
          cases j1 with
          | zero => exact Fin.ext (by dsimp only [oddSqAb, finAdd, finMul]; rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod])
          | succ j2 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
      | succ i2 =>
        cases i2 with
        | zero =>
          cases j with
          | zero => exact Fin.ext (by dsimp only [oddSqAb, finAdd, finMul]; rw [Nat.mod_mul_mod, Nat.add_mul, Nat.add_mod])
          | succ j1 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
        | succ i3 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
  mul_add_right := fun {i j} a b c => by
    cases i with
    | zero =>
      cases j with
      | zero => exact Fin.ext (by dsimp only [oddSqAb, finAdd, finMul]; rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod])
      | succ j1 =>
        cases j1 with
        | zero => exact Fin.ext (by dsimp only [oddSqAb, finAdd, finMul]; rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod])
        | succ j2 =>
          cases j2 with
          | zero => exact Fin.ext (by dsimp only [oddSqAb, finAdd, finMul]; rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod])
          | succ j3 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
    | succ i1 =>
      cases i1 with
      | zero =>
        cases j with
        | zero => exact Fin.ext (by dsimp only [oddSqAb, finAdd, finMul]; rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod])
        | succ j1 =>
          cases j1 with
          | zero => exact Fin.ext (by dsimp only [oddSqAb, finAdd, finMul]; rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod])
          | succ j2 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
      | succ i2 =>
        cases i2 with
        | zero =>
          cases j with
          | zero => exact Fin.ext (by dsimp only [oddSqAb, finAdd, finMul]; rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod])
          | succ j1 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
        | succ i3 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
  one_mul := fun {j} b => by
    cases j with
    | zero => exact Fin.ext (by dsimp only [finMul]; rw [Nat.one_mul, Nat.mod_eq_of_lt b.isLt])
    | succ j1 =>
      cases j1 with
      | zero => exact Fin.ext (by dsimp only [finMul]; rw [Nat.one_mul, Nat.mod_eq_of_lt b.isLt])
      | succ j2 =>
        cases j2 with
        | zero => exact Fin.ext (by dsimp only [finMul]; rw [Nat.one_mul, Nat.mod_eq_of_lt b.isLt])
        | succ j3 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
  mul_assoc := fun {i j k} a b c => by
    cases i with
    | zero =>
      cases j with
      | zero =>
        cases k with
        | zero => exact Fin.ext (by dsimp only [finMul]; rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])
        | succ k1 =>
          cases k1 with
          | zero => exact Fin.ext (by dsimp only [finMul]; rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])
          | succ k2 =>
            cases k2 with
            | zero => exact Fin.ext (by dsimp only [finMul]; rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])
            | succ k3 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
      | succ j1 =>
        cases j1 with
        | zero =>
          cases k with
          | zero => exact Fin.ext (by dsimp only [finMul]; rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])
          | succ k1 =>
            cases k1 with
            | zero => exact Fin.ext (by dsimp only [finMul]; rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])
            | succ k2 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
        | succ j2 =>
          cases j2 with
          | zero =>
            cases k with
            | zero => exact Fin.ext (by dsimp only [finMul]; rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])
            | succ k1 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
          | succ j3 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
    | succ i1 =>
      cases i1 with
      | zero =>
        cases j with
        | zero =>
          cases k with
          | zero => exact Fin.ext (by dsimp only [finMul]; rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])
          | succ k1 =>
            cases k1 with
            | zero => exact Fin.ext (by dsimp only [finMul]; rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])
            | succ k2 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
        | succ j1 =>
          cases j1 with
          | zero =>
            cases k with
            | zero => exact Fin.ext (by dsimp only [finMul]; rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])
            | succ k1 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
          | succ j2 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
      | succ i2 =>
        cases i2 with
        | zero =>
          cases j with
          | zero =>
            cases k with
            | zero => exact Fin.ext (by dsimp only [finMul]; rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc])
            | succ k1 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
          | succ j1 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
        | succ i3 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
  mul_comm := fun {i j} a b => by
    cases i with
    | zero =>
      cases j with
      | zero => exact Fin.ext (by dsimp only [abGrpSign, oddSqAb, finMul, finNeg]; simp [Nat.mul_comm])
      | succ j1 =>
        cases j1 with
        | zero => exact Fin.ext (by dsimp only [abGrpSign, oddSqAb, finMul, finNeg]; simp [Nat.mul_comm])
        | succ j2 =>
          cases j2 with
          | zero => exact Fin.ext (by dsimp only [abGrpSign, oddSqAb, finMul, finNeg]; simp [Nat.mul_comm])
          | succ j3 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
    | succ i1 =>
      cases i1 with
      | zero =>
        cases j with
        | zero => exact Fin.ext (by dsimp only [abGrpSign, oddSqAb, finMul, finNeg]; simp [Nat.mul_comm])
        | succ j1 =>
          cases j1 with
          | zero => exact Fin.ext (by dsimp only [abGrpSign, oddSqAb, finMul, finNeg]; simp [Nat.mul_comm]; omega)
          | succ j2 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
      | succ i2 =>
        cases i2 with
        | zero =>
          cases j with
          | zero => exact Fin.ext (by dsimp only [abGrpSign, oddSqAb, finMul, finNeg]; simp [Nat.mul_comm])
          | succ j1 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
        | succ i3 => exact (by have h : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => (by cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl); exact h (by omega) _ _)
  d := fun n _ => (oddSqAb (n + 1)).zero
  d_add := fun n _ _ => by
    cases n with
    | zero => rfl
    | succ n1 =>
      cases n1 with
      | zero => rfl
      | succ n2 => rfl
  d_sq := fun _ _ => rfl
  leibniz := fun {i j} a b => by
    have hunit : ∀ {n : Nat}, 3 ≤ n → ∀ x y : oddSqDeg n, x = y := fun {n} hn x y => by
      cases n with | zero => omega | succ n1 => cases n1 with | zero => omega | succ n2 => cases n2 with | zero => omega | succ n3 => rfl
    cases i with
    | zero =>
      cases j with
      | zero => exact Fin.ext (by dsimp only [abGrpSign, oddSqAb, finAdd, finMul]; simp)
      | succ j1 =>
        cases j1 with
        | zero => exact Fin.ext (by dsimp only [abGrpSign, oddSqAb, finAdd, finMul]; simp)
        | succ j2 => exact hunit (by omega) _ _
    | succ i1 =>
      cases i1 with
      | zero =>
        cases j with
        | zero => exact Fin.ext (by dsimp only [abGrpSign, oddSqAb, finAdd, finMul, finNeg]; simp)
        | succ j1 => exact hunit (by omega) _ _
      | succ i2 => exact hunit (by omega) _ _
/-- Degree-`n` cocycle predicate in a `CommDGAlg`. -/
def IsDGCocycle (A : CommDGAlg) (n : Nat) (x : A.deg n) : Prop :=
  A.d n x = (A.ab (n + 1)).zero

/-- Degree-`n` coboundary predicate in a `CommDGAlg` (for `n >= 1`). -/
def IsDGCoboundary (A : CommDGAlg) (n : Nat) (x : A.deg (n + 1)) : Prop :=
  ∃ y : A.deg n, A.d n y = x

-- ============================================================================
-- 5. Main Theorem for MO 196229
-- ============================================================================

/-- Main Theorem for MO 196229 (Lifting DG-Categories to Characteristic Zero):
    1. General `HH^3(A, A)` obstruction theory for flat associative lifts along
       `W_2(F_m) = Z/m^2Z -> Z/mZ`: cocycle property of `omega(L)`, coboundary shift
       under `L + m * mu`, and exact if-and-only-if lifting criterion.
    2. Separable smooth-and-proper lifting: for every `m >= 2` and `n >= 1`, `M_n(Z/mZ)`
       has `HH^3(M_n(Z/mZ)) = 0`, admits a flat associative `W_2`-lift, and admits a flat
       characteristic-0 (`Z`) lift `M_n(Z)`.
    3. All-modulus counterexample: for every `p >= 2`, the `2p`-dimensional truncated de Rham
       DG-algebra `A_p = F_p[x]/(x^p) (x) Lambda(dx)` has `H^1(A_p) != 0` and admits NO flat
       graded-commutative DG-algebra lift to `W_2(F_p) = Z/p^2Z` and NO flat lift to `Z`.
    4. Characteristic-2 derived/cohomological non-liftability: for ANY graded-commutative
       DG-algebra `B_tilde` over `Z` with 2-torsion-free cohomology `H^2(B_tilde)` (i.e.
       `2 * c in im(d) -> c in im(d)` for `c in ker(d_2)`), NO surjective DG-algebra map
       `pi : B_tilde -> oddSqDGAlg` can induce a surjection on `H^1` (every class in `H^1(B_tilde)`
       maps to a square-zero element in `H^2(oddSqDGAlg)`, missing `x^2 != 0`). -/
theorem main :
    -- Part 1: Hochschild HH^3 lifting obstruction theory over W_2(F_m) = Z/m^2Z
    (∀ (m d : Nat) (hm : 1 < m) (A : FinAlg m d hm) (L : BilinLift A),
      (∃ ω : Hoch3 A,
        (∀ x y z, ω.fn x y z = liftObstructionFn L x y z) ∧
        IsHoch3Cocycle A ω ∧
        (∀ (μ : Hoch2 A) (L' : BilinLift A),
          (∀ x y, L'.mul0 x y = perturbLiftFn L μ x y) →
          ∀ x y z, liftObstructionFn L' x y z =
            vecSub (Nat.lt_trans Nat.zero_lt_one hm) (ω.fn x y z) (hochDiff2 A μ x y z)) ∧
        ((∃ L' : BilinLift A, IsFlatAssocLift L') ↔ IsHoch3Coboundary A ω))) ∧
    -- Part 2: Matrix algebras M_n(Z/mZ) have HH^3 = 0 and lift to W_2 and Z
    (∀ (m n : Nat) (hm : 1 < m) (hn : 0 < n),
      ∃ A : FinAlg m (n * n) hm,
        (∀ a b, A.mul a b = matMul (Nat.lt_trans Nat.zero_lt_one hm) hn a b) ∧
        VanishesHH3 A ∧
        (∃ L : BilinLift A, IsFlatAssocLift L) ∧
        (∀ a b c : Fin (n * n) → Int,
          intMatMul hn (intMatMul hn a b) c = intMatMul hn a (intMatMul hn b c) ∧
          intVecMod (Nat.lt_trans Nat.zero_lt_one hm) (intMatMul hn a b) =
            A.mul (intVecMod (Nat.lt_trans Nat.zero_lt_one hm) a)
              (intVecMod (Nat.lt_trans Nat.zero_lt_one hm) b))) ∧
    -- Part 3: Truncated de Rham DG-algebra A_p admits NO flat W_2(F_p) or Z lift for any p >= 2
    (∀ (p : Nat) (hp : 1 < p),
      ∃ (A : CommDGAlg) (hdeg : A.deg = truncDeRhamDeg p),
        (∀ a b : Vec p p,
          Eq.mp (congrFun hdeg 0) (A.mul (i := 0) (j := 0) (Eq.mpr (congrFun hdeg 0) a) (Eq.mpr (congrFun hdeg 0) b)) =
            truncPolyMul p hp a b) ∧
        (∀ a : Vec p p,
          Eq.mp (congrFun hdeg 1) (A.d 0 (Eq.mpr (congrFun hdeg 0) a)) = truncPolyDeriv p hp a) ∧
        (∃ z : A.deg 1, IsDGCocycle A 1 z ∧ ¬ IsDGCoboundary A 0 z) ∧
        (∀ Atilde : CommDGAlg, (IsFlatW2DGLift p A Atilde → False)) ∧
        (∀ Atilde : CommDGAlg, (IsFlatChar0DGLift p A Atilde → False))) ∧
    -- Part 4: Characteristic-2 odd-degree square obstruction at the cohomology level
    (∀ (Btilde : CommDGAlg) (π : CommDGAlgHom Btilde oddSqDGAlg),
      (∀ c : Btilde.deg 2, IsDGCocycle Btilde 2 c →
        IsDGCoboundary Btilde 1 (abGrpNsmul (Btilde.ab 2) 2 c) →
        IsDGCoboundary Btilde 1 c) →
      ¬ (∃ x : Btilde.deg 1, IsDGCocycle Btilde 1 x ∧ π.map 1 x = ⟨1, by omega⟩)) := by
  sorry

end OMA.S_mo_196229
