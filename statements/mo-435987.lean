import Mathlib.Logic.Basic

/-
Formalization of MathOverflow 435987 ("Semicontinuity of Exts"):
For a proper noetherian scheme Z over k, a smooth scheme S over k, and coherent sheaves E, F on
Z x S flat over S, Grothendieck-Mumford base change represents RHom(E, F) locally on Spec(A) subset S
by a bounded complex K^bullet of finite-rank free A-modules such that
  Ext^i_{O_Z}(E_s, F_s) = H^i(K^bullet tensor_A kappa(s))
for every point s : Spec(kappa(s)) -> Spec(A).

We formalize the complete algebraic core of this theorem from first principles (with zero Classical.choice):
(1) Finite-dimensionality and exact Zariski upper semicontinuity of fiber cohomology:
    For any commutative ring A and any 2-step complex of finite-rank free A-modules
      A^{n0} --d0--> A^{n1} --d1--> A^{n2}  (with d1 o d0 = 0),
    for every field F (with decidable equality) and ring homomorphism s : A -> F:
    (a) The fiber cohomology H(s) = ker(s(d1)) / im(s(d0)) is finite-dimensional of unique
        dimension h <= n1 (realized by explicit bases of im(s(d0)) and ker(s(d1))).
    (b) Upper semicontinuity (exact minor criterion): for every integer m,
          h <= m  <->  there exist r0, r1 with n1 <= r0 + r1 + m and r0 x r0, r1 x r1 submatrices
                       of d0, d1 whose product of determinants f in A satisfies s(f) != 0.
        Thus {s in Spec(A) : dim H(s) <= m} is a finite union of principal Zariski open sets D(f),
        and {s in Spec(A) : dim H(s) >= m + 1} is Zariski closed.
(2) Constancy of the Euler characteristic across all fibers:
    For any bounded complex 0 -> A^{n_0} -> A^{n_1} -> ... -> A^{n_L} -> 0 of finite-rank free
    A-modules and any field point s : A -> F, there exist unique fiber cohomology dimensions
    h_0, ..., h_L satisfying
      sum_{i=0}^L (-1)^i h_i = sum_{i=0}^L (-1)^i n_i  (in Int),
    independent of s.
(3) Explicit Ext-jump family on S = A^1_k = Spec(k[t]):
    For the flat family E_t = k[x]/(x - t), F_t = k[x]/(x) over A = k[t], RHom(E, F) is the
    2-term free k[t]-complex 0 -> k[t] --(-t)--> k[t] -> 0. Over any field k, evaluating at
    t = 0 gives dim Ext^0 = dim Ext^1 = 1, whereas evaluating at any a != 0 gives
    dim Ext^0 = dim Ext^1 = 0, demonstrating strict upper semicontinuity, failure of lower
    semicontinuity, and constant Euler characteristic 0.
-/

namespace OMA.S_mo_435987

/-- A commutative ring with unity. -/
structure CommRing where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A field with decidable equality. -/
structure Field extends CommRing where
  inv : Carrier → Carrier
  zero_ne_one : zero ≠ one
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  decEq : DecidableEq Carrier

/-- A unital ring homomorphism from A to B. -/
structure RingHom (A B : CommRing) where
  toFun : A.Carrier → B.Carrier
  map_zero : toFun A.zero = B.zero
  map_one : toFun A.one = B.one
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (A.mul x y) = B.mul (toFun x) (toFun y)

/-- Finite sum over Fin n in a commutative ring R. -/
def sumFin (R : CommRing) : ∀ (n : Nat), (Fin n → R.Carrier) → R.Carrier
  | 0, _ => R.zero
  | n + 1, f => R.add (f ⟨0, Nat.zero_lt_succ n⟩) (sumFin R n (fun i => f i.succ))

/-- Rectangular p x q matrix over R. -/
def Mat (R : CommRing) (p q : Nat) : Type :=
  Fin p → Fin q → R.Carrier

/-- Matrix multiplication M (p x q) by N (q x r). -/
def matMul {R : CommRing} {p q r : Nat} (M : Mat R p q) (N : Mat R q r) : Mat R p r :=
  fun i k => sumFin R q (fun j => R.mul (M i j) (N j k))

/-- Matrix-vector multiplication M * v. -/
def matVec {R : CommRing} {p q : Nat} (M : Mat R p q) (v : Fin q → R.Carrier) : Fin p → R.Carrier :=
  fun i => sumFin R q (fun j => R.mul (M i j) (v j))

/-- Base change of a matrix along a ring homomorphism s : A -> B. -/
def mapMat {A B : CommRing} (s : RingHom A B) {p q : Nat} (M : Mat A p q) : Mat B p q :=
  fun i j => s.toFun (M i j)

/-- Zero vector in R^n. -/
def vecZero (R : CommRing) (n : Nat) : Fin n → R.Carrier :=
  fun _ => R.zero

/-- Linear combination sum_k c_k * B_k of d vectors in R^n. -/
def linComb (R : CommRing) {n d : Nat} (B : Fin d → Fin n → R.Carrier)
    (c : Fin d → R.Carrier) : Fin n → R.Carrier :=
  fun i => sumFin R d (fun k => R.mul (c k) (B k i))

/-- Linear independence of d vectors in F^n. -/
def LinIndep (F : Field) {n d : Nat} (B : Fin d → Fin n → F.Carrier) : Prop :=
  ∀ c : Fin d → F.Carrier, linComb F.toCommRing B c = vecZero F.toCommRing n →
    ∀ k : Fin d, c k = F.zero

/-- B is a basis of a subset V subset F^n. -/
def IsBasis (F : Field) {n d : Nat} (V : (Fin n → F.Carrier) → Prop)
    (B : Fin d → Fin n → F.Carrier) : Prop :=
  (∀ k : Fin d, V (B k)) ∧
  LinIndep F B ∧
  (∀ v : Fin n → F.Carrier, V v → ∃ c : Fin d → F.Carrier, v = linComb F.toCommRing B c)

/-- Image subspace im(M) subset F^p of a p x q matrix M. -/
def ImSub (F : Field) {p q : Nat} (M : Mat F.toCommRing p q) (v : Fin p → F.Carrier) : Prop :=
  ∃ x : Fin q → F.Carrier, matVec M x = v

/-- Kernel subspace ker(M) subset F^q of a p x q matrix M. -/
def KerSub (F : Field) {p q : Nat} (M : Mat F.toCommRing p q) (x : Fin q → F.Carrier) : Prop :=
  matVec M x = vecZero F.toCommRing p

/-- Concatenation of a family of r vectors and a family of h vectors in R^n. -/
def concatVecs {R : CommRing} {n r h : Nat}
    (B : Fin r → Fin n → R.Carrier) (Z : Fin h → Fin n → R.Carrier) :
    Fin (r + h) → Fin n → R.Carrier :=
  fun k =>
    if hk : k.val < r then B ⟨k.val, hk⟩
    else Z ⟨k.val - r, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk) k.isLt⟩

/-- The cohomology H = ker(d1) / im(d0) of a 2-step complex F^{n0} -> F^{n1} -> F^{n2}
    has finite dimension h: im(d0) admits a finite basis B of size r, and there exist h
    cocycles Z_0, ..., Z_{h-1} in ker(d1) such that (B, Z) is a basis of ker(d1). -/
def HasCohomDim (F : Field) {n0 n1 n2 : Nat}
    (d0 : Mat F.toCommRing n1 n0) (d1 : Mat F.toCommRing n2 n1) (h : Nat) : Prop :=
  ∃ (r : Nat) (B : Fin r → Fin n1 → F.Carrier) (Z : Fin h → Fin n1 → F.Carrier),
    IsBasis F (ImSub F d0) B ∧
    IsBasis F (KerSub F d1) (concatVecs B Z)

/-- Delete index j0 from Fin (r + 1), embedding Fin r -> Fin (r + 1). -/
def skipIdx {r : Nat} (j0 : Fin (r + 1)) (j : Fin r) : Fin (r + 1) :=
  if hj : j.val < j0.val then ⟨j.val, Nat.lt_trans hj j0.isLt⟩
  else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- Determinant of an r x r matrix over a commutative ring R by first-row cofactor expansion. -/
def det (R : CommRing) : ∀ {r : Nat}, Mat R r r → R.Carrier
  | 0, _ => R.one
  | r + 1, M =>
      sumFin R (r + 1) (fun j =>
        let minor : Mat R r r := fun i k => M i.succ (skipIdx j k)
        let term := R.mul (M ⟨0, Nat.zero_lt_succ r⟩ j) (det R minor)
        if j.val % 2 = 0 then term else R.neg term)

/-- Extract the r x r submatrix indexed by rows I and columns J. -/
def subMat {R : CommRing} {p q r : Nat} (M : Mat R p q)
    (I : Fin r → Fin p) (J : Fin r → Fin q) : Mat R r r :=
  fun i j => M (I i) (J j)

/-- A bounded complex of finite-rank free A-modules:
    0 -> A^{n_0} --d_0--> A^{n_1} --d_1--> ... --d_{L-1}--> A^{n_L} -> 0. -/
structure BoundedFreeComplex (A : CommRing) (L : Nat) where
  rank : Fin (L + 1) → Nat
  diff : ∀ i : Fin L, Mat A (rank i.succ) (rank i.castSucc)
  comp_zero : ∀ (i : Fin L) (hi : i.val + 1 < L),
    matMul (diff ⟨i.val + 1, hi⟩) (diff i) = fun _ _ => A.zero

/-- Incoming differential into degree i of a bounded complex (0 -> A^{rank 0} at i = 0). -/
def incomingDiff {A : CommRing} {L : Nat} (K : BoundedFreeComplex A L)
    (i : Fin (L + 1)) : Σ m : Nat, Mat A (K.rank i) m :=
  match i with
  | ⟨0, _⟩ => ⟨0, fun _ j => Fin.elim0 j⟩
  | ⟨k + 1, hk⟩ => ⟨K.rank ⟨k, Nat.lt_of_succ_lt hk⟩, K.diff ⟨k, Nat.lt_of_succ_lt_succ hk⟩⟩

/-- Outgoing differential from degree i of a bounded complex (A^{rank L} -> 0 at i = L). -/
def outgoingDiff {A : CommRing} {L : Nat} (K : BoundedFreeComplex A L)
    (i : Fin (L + 1)) : Σ m : Nat, Mat A m (K.rank i) :=
  if hi : i.val < L then
    ⟨K.rank ⟨i.val + 1, Nat.succ_lt_succ hi⟩, K.diff ⟨i.val, hi⟩⟩
  else
    ⟨0, fun j _ => Fin.elim0 j⟩

/-- Alternating sum sum_{i=0}^{L} (-1)^i f(i) in Int. -/
def altSumInt : ∀ (n : Nat), (Fin n → Nat) → Int
  | 0, _ => 0
  | n + 1, f =>
      let prev := altSumInt n (fun i => f i.castSucc)
      let term : Int := Int.ofNat (f ⟨n, Nat.lt_succ_self n⟩)
      if n % 2 = 0 then prev + term else prev - term

/--
Main theorem for MathOverflow 435987 (Semicontinuity of Exts):
1. For any commutative ring A, any 2-step complex of finite-rank free A-modules
   A^{n0} --d0--> A^{n1} --d1--> A^{n2} with d1 o d0 = 0, any field F, and any point s : A -> F:
   (a) Finite-dimensionality & uniqueness: there exists a unique h <= n1 such that
       HasCohomDim F (mapMat s d0) (mapMat s d1) h.
   (b) Zariski upper semicontinuity (exact minor criterion): for every m : Nat,
       h <= m iff there exist r0, r1 with n1 <= r0 + r1 + m and submatrix indices I0, J0, I1, J1
       such that s(det(subMat d0 I0 J0) * det(subMat d1 I1 J1)) != 0.
2. Euler characteristic constancy: for any bounded complex K of finite-rank free A-modules
   of length L and any field point s : A -> F, there exists a degreewise cohomology
   dimension vector h : Fin (L + 1) -> Nat such that HasCohomDim holds in every degree i and
   altSumInt (L + 1) h = altSumInt (L + 1) K.rank.
3. Explicit flat-family Ext jump over S = A^1_k: for any field k, there exist a commutative
   ring A (representing k[t]), a 2-term complex 0 -> A^1 --d--> A^1 -> 0, and evaluation points
   ev : k.Carrier -> RingHom A k.toCommRing such that:
   - at a = 0: HasCohomDim in degrees 0 and 1 are both 1;
   - at every a != 0: HasCohomDim in degrees 0 and 1 are both 0.
-/
theorem main :
    -- (1) Finite-dimensionality, uniqueness, and exact Zariski upper semicontinuity by minors
    (∀ (A : CommRing) (n0 n1 n2 : Nat)
       (d0 : Mat A n1 n0) (d1 : Mat A n2 n1)
       (_hcomp : matMul d1 d0 = fun _ _ => A.zero)
       (F : Field) (s : RingHom A F.toCommRing),
      ∃ h : Nat,
        h ≤ n1 ∧
        HasCohomDim F (mapMat s d0) (mapMat s d1) h ∧
        (∀ h' : Nat, HasCohomDim F (mapMat s d0) (mapMat s d1) h' → h' = h) ∧
        (∀ m : Nat,
          h ≤ m ↔
            ∃ (r0 r1 : Nat)
              (I0 : Fin r0 → Fin n1) (J0 : Fin r0 → Fin n0)
              (I1 : Fin r1 → Fin n2) (J1 : Fin r1 → Fin n1),
              n1 ≤ r0 + r1 + m ∧
              s.toFun (A.mul (det A (subMat d0 I0 J0)) (det A (subMat d1 I1 J1))) ≠ F.zero)) ∧
    -- (2) Constancy of Euler characteristic across all field fibers of a bounded free complex
    (∀ (A : CommRing) (L : Nat) (K : BoundedFreeComplex A L)
       (F : Field) (s : RingHom A F.toCommRing),
      ∃ h : Fin (L + 1) → Nat,
        (∀ i : Fin (L + 1),
          HasCohomDim F
            (mapMat s (incomingDiff K i).2)
            (mapMat s (outgoingDiff K i).2)
            (h i)) ∧
        altSumInt (L + 1) h = altSumInt (L + 1) K.rank) ∧
    -- (3) Explicit Ext-jump family over A^1_k: dim Ext^0 = dim Ext^1 = 1 at 0, and 0 at a != 0
    (∀ (k : Field),
      ∃ (A : CommRing) (K : BoundedFreeComplex A 1)
        (ev : k.Carrier → RingHom A k.toCommRing),
        K.rank ⟨0, Nat.zero_lt_succ 1⟩ = 1 ∧
        K.rank ⟨1, Nat.lt_succ_self 1⟩ = 1 ∧
        HasCohomDim k
          (mapMat (ev k.zero) (incomingDiff K ⟨0, Nat.zero_lt_succ 1⟩).2)
          (mapMat (ev k.zero) (outgoingDiff K ⟨0, Nat.zero_lt_succ 1⟩).2) 1 ∧
        HasCohomDim k
          (mapMat (ev k.zero) (incomingDiff K ⟨1, Nat.lt_succ_self 1⟩).2)
          (mapMat (ev k.zero) (outgoingDiff K ⟨1, Nat.lt_succ_self 1⟩).2) 1 ∧
        (∀ a : k.Carrier, a ≠ k.zero →
          HasCohomDim k
            (mapMat (ev a) (incomingDiff K ⟨0, Nat.zero_lt_succ 1⟩).2)
            (mapMat (ev a) (outgoingDiff K ⟨0, Nat.zero_lt_succ 1⟩).2) 0 ∧
          HasCohomDim k
            (mapMat (ev a) (incomingDiff K ⟨1, Nat.lt_succ_self 1⟩).2)
            (mapMat (ev a) (outgoingDiff K ⟨1, Nat.lt_succ_self 1⟩).2) 0)) := by
  sorry

end OMA.S_mo_435987
