import Mathlib.Init

/-!
# Minimum Degree of Algebraic Hypersurfaces with Coxeter Symmetry Groups (mo-406598)

Formalization of the sharp minimum degree bounds and exact realizations for algebraic
hypersurfaces (over any ordered field `K`) whose orthogonal symmetry group is a finite
irreducible Coxeter group in the four infinite families `B_n`, `D_n`, `A_{n-1} = S_n`,
and `I_2(m)`:

1. **Type `B_n` (`n ≥ 2`)**:
   - Every `B_n`-invariant polynomial of degree `≤ 3` is `O_n(K)`-invariant (strictly
     larger than `B_n`, witnessed by an explicit rational orthogonal rotation).
   - The Fermat quartic `∑ x_i^4` (homogeneous of degree `4`) has exact orthogonal
     polynomial and hypersurface symmetry group `B_n`.
   - The reducible coordinate-hyperplane product `∏ x_i` (homogeneous of degree `n`) has
     exact hypersurface symmetry group `B_n` (yielding degree `2` for `B_2` and degree `3`
     for `B_3`), while no nonzero degree-`1` homogeneous polynomial is `B_n`-semi-invariant.

2. **Type `D_n` (`n ≥ 4`)**:
   - Every `D_n`-invariant polynomial of degree `< n` is `B_n`-invariant (strictly larger
     than `D_n`, witnessed by a single coordinate reflection).
   - The affine hypersurface `∏ x_i - 1 = 0` (degree `n`) has exact polynomial and
     hypersurface symmetry group `D_n` for all `n ≥ 3`.
   - **Homogeneous parity dichotomy**: for even `n = 2m` (`m ≥ 2`), the homogeneous
     degree-`2m` polynomial `(∑ x_i^2)^m + ∏ x_i` has exact polynomial symmetry group
     `D_{2m}`; for odd `n = 2m + 1` (`m ≥ 2`), every homogeneous `D_n`-invariant
     polynomial of any degree is `B_n`-semi-invariant (so no homogeneous hypersurface
     has exact symmetry group `D_{2m+1}`).

3. **Type `A_{n-1} = S_n` (`n ≥ 3`)**:
   - Every `S_n`-invariant polynomial of degree `≤ 2` restricted to the reflection
     hyperplane `H_{n-1} = {x | ∑ x_i = 0}` is invariant under all orthogonal maps
     preserving `H_{n-1}` (in particular `-I ∉ S_n`).
   - The Fermat cubic `∑ x_i^3` (homogeneous of degree `3`) has exact orthogonal
     polynomial symmetry group `S_n`.

4. **Type `I_2(m)` (`m ≥ 3`)**:
   - Every `I_2(m)`-invariant polynomial of degree `< m` is `O_2(K)`-invariant.
   - The degree-`m` harmonic polynomial `Re((x + iy)^m)` (homogeneous of degree `m`)
     has exact orthogonal polynomial symmetry group `I_2(m)`.
-/

namespace OMA.S_mo_406598

/-! ### Ordered Field Infrastructure -/

structure OrderedFieldK where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  le : Carrier → Carrier → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)

def fPow (K : OrderedFieldK) (a : K.Carrier) : Nat → K.Carrier
  | 0 => K.one
  | m + 1 => K.mul a (fPow K a m)

def fSum (K : OrderedFieldK) : List K.Carrier → K.Carrier
  | [] => K.zero
  | x :: xs => K.add x (fSum K xs)

def fProd (K : OrderedFieldK) : List K.Carrier → K.Carrier
  | [] => K.one
  | x :: xs => K.mul x (fProd K xs)

/-! ### Vectors, Matrices, and Orthogonal Groups -/

abbrev Vec (K : OrderedFieldK) (n : Nat) := Fin n → K.Carrier
abbrev Mat (K : OrderedFieldK) (n : Nat) := Fin n → Fin n → K.Carrier

def matVecMul (K : OrderedFieldK) {n : Nat} (A : Mat K n) (x : Vec K n) : Vec K n :=
  fun i => fSum K ((List.finRange n).map fun j => K.mul (A i j) (x j))

def matMul (K : OrderedFieldK) {n : Nat} (A B : Mat K n) : Mat K n :=
  fun i j => fSum K ((List.finRange n).map fun k => K.mul (A i k) (B k j))

def matTrans {K : OrderedFieldK} {n : Nat} (A : Mat K n) : Mat K n :=
  fun i j => A j i

def matId (K : OrderedFieldK) (n : Nat) : Mat K n :=
  fun i j => if i = j then K.one else K.zero

def matNegId (K : OrderedFieldK) (n : Nat) : Mat K n :=
  fun i j => if i = j then K.neg K.one else K.zero

def matPow (K : OrderedFieldK) {n : Nat} (A : Mat K n) : Nat → Mat K n
  | 0 => matId K n
  | m + 1 => matMul K A (matPow K A m)

def IsOrthogonal (K : OrderedFieldK) {n : Nat} (A : Mat K n) : Prop :=
  matMul K (matTrans A) A = matId K n ∧ matMul K A (matTrans A) = matId K n

def OnReflectionHyperplane (K : OrderedFieldK) {n : Nat} (x : Vec K n) : Prop :=
  fSum K ((List.finRange n).map x) = K.zero

/-! ### Finite Coxeter Subgroups of `O_n(K)` -/

/-- Type `B_n` (hyperoctahedral group): signed permutation matrices in `O_n(K)`. -/
def IsBnMatrix (K : OrderedFieldK) {n : Nat} (A : Mat K n) : Prop :=
  IsOrthogonal K A ∧ ∀ i j : Fin n, A i j = K.zero ∨ A i j = K.one ∨ A i j = K.neg K.one

/-- Row sum of a matrix (for `A ∈ B_n`, this equals the unique nonzero entry `±1` in row `i`). -/
def rowSign (K : OrderedFieldK) {n : Nat} (A : Mat K n) (i : Fin n) : K.Carrier :=
  fSum K ((List.finRange n).map fun j => A i j)

/-- Type `D_n`: even signed permutation matrices in `B_n`. -/
def IsDnMatrix (K : OrderedFieldK) {n : Nat} (A : Mat K n) : Prop :=
  IsBnMatrix K A ∧ fProd K ((List.finRange n).map fun i => rowSign K A i) = K.one

/-- Type `A_{n-1} = S_n`: permutation matrices in `O_n(K)`. -/
def IsSnMatrix (K : OrderedFieldK) {n : Nat} (A : Mat K n) : Prop :=
  IsOrthogonal K A ∧ ∀ i j : Fin n, A i j = K.zero ∨ A i j = K.one

/-- 2×2 rotation matrix with parameters `(c, s)`. -/
def rotMat2 (K : OrderedFieldK) (c s : K.Carrier) : Mat K 2 :=
  fun i j =>
    if i.val = 0 then
      if j.val = 0 then c else K.neg s
    else
      if j.val = 0 then s else c

/-- 2×2 reflection across the `x`-axis `diag(1, -1)`. -/
def reflMat2 (K : OrderedFieldK) : Mat K 2 :=
  fun i j =>
    if i.val = 0 then
      if j.val = 0 then K.one else K.zero
    else
      if j.val = 0 then K.zero else K.neg K.one

/-- Parameters `(c, s)` generating a rotation of exact order `m ≥ 3` in `SO_2(K)`. -/
def IsDihedralGen (K : OrderedFieldK) (m : Nat) (c s : K.Carrier) : Prop :=
  3 ≤ m ∧
  K.add (K.mul c c) (K.mul s s) = K.one ∧
  matPow K (rotMat2 K c s) m = matId K 2 ∧
  ∀ k : Nat, 0 < k → k < m → matPow K (rotMat2 K c s) k ≠ matId K 2

/-- Type `I_2(m)`: dihedral Coxeter group of order `2m` in `O_2(K)`. -/
def IsI2mMatrix (K : OrderedFieldK) (m : Nat) (c s : K.Carrier) (A : Mat K 2) : Prop :=
  ∃ k : Nat, k < m ∧
    (A = matPow K (rotMat2 K c s) k ∨
     A = matMul K (matPow K (rotMat2 K c s) k) (reflMat2 K))

/-! ### Multivariate Polynomials and Symmetry Groups -/

abbrev MultiIdx (n : Nat) := Fin n → Nat

def multiIdxEqBool {n : Nat} (a b : MultiIdx n) : Bool :=
  (List.finRange n).all fun i => decide (a i = b i)

def multiZero (n : Nat) : MultiIdx n := fun _ => 0

def multiUnit {n : Nat} (i : Fin n) : MultiIdx n :=
  fun j => if j = i then 1 else 0

def multiScale {n : Nat} (k : Nat) (a : MultiIdx n) : MultiIdx n :=
  fun i => k * a i

def multiAdd {n : Nat} (a b : MultiIdx n) : MultiIdx n :=
  fun i => a i + b i

def multiDeg {n : Nat} (a : MultiIdx n) : Nat :=
  ((List.finRange n).map a).foldr Nat.add 0

def dedupIdxWithSpec {n : Nat} : (l : List (MultiIdx n)) →
    { r : List (MultiIdx n) // r.Nodup ∧ ∀ x, x ∈ r ↔ x ∈ l }
  | [] => ⟨[], List.nodup_nil, fun _ => Iff.rfl⟩
  | a :: as =>
    let ih := dedupIdxWithSpec as
    if h : ih.val.any (fun b => multiIdxEqBool a b) = true then
      ⟨ih.val, ih.property.1, fun x => by
        have heq_iff : ∀ u v : MultiIdx n, multiIdxEqBool u v = true ↔ u = v := fun u v =>
          ⟨fun huv => funext fun i => of_decide_eq_true (List.all_eq_true.mp huv i (List.mem_finRange i)),
           fun huv => huv ▸ List.all_eq_true.mpr fun i _ => decide_eq_true rfl⟩
        rcases List.any_eq_true.mp h with ⟨b, hb_mem, hba⟩
        have hab : a = b := (heq_iff a b).mp hba
        constructor
        · intro hx; exact List.mem_cons_of_mem a ((ih.property.2 x).mp hx)
        · intro hx
          cases List.mem_cons.mp hx with
          | inl hxa => subst hxa; rw [hab]; exact hb_mem
          | inr hxas => exact (ih.property.2 x).mpr hxas⟩
    else
      ⟨a :: ih.val,
        List.nodup_cons.mpr ⟨fun ha_mem => by
          have htrue : ih.val.any (fun b => multiIdxEqBool a b) = true :=
            List.any_eq_true.mpr ⟨a, ha_mem, List.all_eq_true.mpr fun i _ => decide_eq_true rfl⟩
          exact h htrue, ih.property.1⟩,
        fun x => by
          constructor
          · intro hx
            cases List.mem_cons.mp hx with
            | inl hxa => subst hxa; exact List.mem_cons_self
            | inr hxrest => exact List.mem_cons_of_mem a ((ih.property.2 x).mp hxrest)
          · intro hx
            cases List.mem_cons.mp hx with
            | inl hxa => subst hxa; exact List.mem_cons_self
            | inr hxas => exact List.mem_cons_of_mem a ((ih.property.2 x).mpr hxas)⟩

structure MPoly (K : OrderedFieldK) (n : Nat) where
  coeff : MultiIdx n → K.Carrier
  supp : List (MultiIdx n)
  supp_nodup : supp.Nodup
  supp_spec : ∀ a : MultiIdx n, coeff a ≠ K.zero → a ∈ supp

def mpolyEval (K : OrderedFieldK) {n : Nat} (P : MPoly K n) (x : Vec K n) : K.Carrier :=
  fSum K (P.supp.map fun a =>
    K.mul (P.coeff a) (fProd K ((List.finRange n).map fun i => fPow K (x i) (a i))))

def HasDegLe (K : OrderedFieldK) {n : Nat} (P : MPoly K n) (d : Nat) : Prop :=
  ∀ a : MultiIdx n, P.coeff a ≠ K.zero → multiDeg a ≤ d

def IsHomogOfDeg (K : OrderedFieldK) {n : Nat} (P : MPoly K n) (d : Nat) : Prop :=
  ∀ a : MultiIdx n, P.coeff a ≠ K.zero → multiDeg a = d

def IsNonzeroPoly (K : OrderedFieldK) {n : Nat} (P : MPoly K n) : Prop :=
  ∃ a : MultiIdx n, P.coeff a ≠ K.zero

def IsPolySym (K : OrderedFieldK) {n : Nat} (P : MPoly K n) (A : Mat K n) : Prop :=
  ∀ x : Vec K n, mpolyEval K P (matVecMul K A x) = mpolyEval K P x

def IsHypersurfSym (K : OrderedFieldK) {n : Nat} (P : MPoly K n) (A : Mat K n) : Prop :=
  ∃ c : K.Carrier, c ≠ K.zero ∧
    ∀ x : Vec K n, mpolyEval K P (matVecMul K A x) = K.mul c (mpolyEval K P x)

/-! ### Polynomial Operations and Explicit Realizing Hypersurfaces -/

def mpolyConst (K : OrderedFieldK) (n : Nat) (c : K.Carrier) : MPoly K n where
  coeff := fun a => if multiIdxEqBool a (multiZero n) then c else K.zero
  supp := [multiZero n]
  supp_nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  supp_spec := by
    intro a hne
    cases h : multiIdxEqBool a (multiZero n) with
    | true =>
      have ha : a = multiZero n := funext fun i => of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
      subst ha; exact List.mem_cons_self
    | false =>
      rw [h] at hne; exact absurd rfl hne

def mpolyVar (K : OrderedFieldK) {n : Nat} (i : Fin n) : MPoly K n where
  coeff := fun a => if multiIdxEqBool a (multiUnit i) then K.one else K.zero
  supp := [multiUnit i]
  supp_nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  supp_spec := by
    intro a hne
    cases h : multiIdxEqBool a (multiUnit i) with
    | true =>
      have ha : a = multiUnit i := funext fun j => of_decide_eq_true (List.all_eq_true.mp h j (List.mem_finRange j))
      subst ha; exact List.mem_cons_self
    | false =>
      rw [h] at hne; exact absurd rfl hne

def mpolyAdd {K : OrderedFieldK} {n : Nat} (P Q : MPoly K n) : MPoly K n where
  coeff := fun a => K.add (P.coeff a) (Q.coeff a)
  supp := (dedupIdxWithSpec (P.supp ++ Q.supp)).val
  supp_nodup := (dedupIdxWithSpec _).property.1
  supp_spec := by
    intro a hne
    rw [(dedupIdxWithSpec _).property.2, List.mem_append]
    by_cases hP : P.coeff a = K.zero
    · rw [hP, K.zero_add] at hne
      exact Or.inr (Q.supp_spec a hne)
    · exact Or.inl (P.supp_spec a hP)

def mpolyNeg {K : OrderedFieldK} {n : Nat} (P : MPoly K n) : MPoly K n where
  coeff := fun a => K.neg (P.coeff a)
  supp := P.supp
  supp_nodup := P.supp_nodup
  supp_spec := by
    intro a hne
    apply P.supp_spec a
    intro h0
    have hneg0 : K.neg K.zero = K.zero := by
      have h1 := K.add_left_neg K.zero
      rw [K.add_comm, K.zero_add] at h1
      exact h1
    rw [h0, hneg0] at hne
    exact hne rfl

def mpolySub {K : OrderedFieldK} {n : Nat} (P Q : MPoly K n) : MPoly K n :=
  mpolyAdd P (mpolyNeg Q)

def mpolyMul {K : OrderedFieldK} {n : Nat} (P Q : MPoly K n) : MPoly K n where
  coeff := fun c =>
    fSum K (P.supp.map fun a =>
      fSum K (Q.supp.map fun b =>
        if multiIdxEqBool (multiAdd a b) c then K.mul (P.coeff a) (Q.coeff b) else K.zero))
  supp := (dedupIdxWithSpec (P.supp.flatMap fun a => Q.supp.map fun b => multiAdd a b)).val
  supp_nodup := (dedupIdxWithSpec _).property.1
  supp_spec := by
    intro c hne
    rw [(dedupIdxWithSpec _).property.2, List.mem_flatMap]
    have hex1 : ∀ (l : List (MultiIdx n)) (g : MultiIdx n → K.Carrier),
        fSum K (l.map g) ≠ K.zero → ∃ x ∈ l, g x ≠ K.zero := by
      intro l g
      induction l with
      | nil => intro h; exact absurd rfl h
      | cons x xs ih =>
        intro h
        simp only [List.map_cons, fSum] at h
        by_cases hx : g x = K.zero
        · rw [hx, K.zero_add] at h
          rcases ih h with ⟨y, hy, hgy⟩
          exact ⟨y, List.mem_cons_of_mem x hy, hgy⟩
        · exact ⟨x, List.mem_cons_self, hx⟩
    rcases hex1 P.supp _ hne with ⟨a, ha_mem, ha_ne⟩
    rcases hex1 Q.supp _ ha_ne with ⟨b, hb_mem, hb_ne⟩
    refine ⟨a, ha_mem, List.mem_map.mpr ⟨b, hb_mem, ?_⟩⟩
    cases h : multiIdxEqBool (multiAdd a b) c with
    | true => exact funext fun i => of_decide_eq_true (List.all_eq_true.mp h i (List.mem_finRange i))
    | false => rw [h] at hb_ne; exact absurd rfl hb_ne

def mpolyPow {K : OrderedFieldK} {n : Nat} (P : MPoly K n) : Nat → MPoly K n
  | 0 => mpolyConst K n K.one
  | m + 1 => mpolyMul P (mpolyPow P m)

/-- Sum of `k`-th powers `∑_{i=0}^{n-1} x_i^k`. -/
def powerSumPoly (K : OrderedFieldK) (n k : Nat) : MPoly K n where
  coeff := fun a =>
    if (List.finRange n).any (fun i => multiIdxEqBool a (multiScale k (multiUnit i)))
    then K.one else K.zero
  supp := (dedupIdxWithSpec ((List.finRange n).map fun i => multiScale k (multiUnit i))).val
  supp_nodup := (dedupIdxWithSpec _).property.1
  supp_spec := by
    intro a hne
    rw [(dedupIdxWithSpec _).property.2, List.mem_map]
    cases h : (List.finRange n).any (fun i => multiIdxEqBool a (multiScale k (multiUnit i))) with
    | true =>
      rcases List.any_eq_true.mp h with ⟨i, hi_mem, hi_eq⟩
      exact ⟨i, hi_mem, (funext fun j => of_decide_eq_true (List.all_eq_true.mp hi_eq j (List.mem_finRange j))).symm⟩
    | false =>
      rw [h] at hne; exact absurd rfl hne

/-- Fermat quartic `∑ x_i^4` (degree 4, exact `B_n` symmetry). -/
def fermatQuartic (K : OrderedFieldK) (n : Nat) : MPoly K n :=
  powerSumPoly K n 4

/-- Fermat cubic `∑ x_i^3` (degree 3, exact `S_n` symmetry). -/
def fermatCubic (K : OrderedFieldK) (n : Nat) : MPoly K n :=
  powerSumPoly K n 3

/-- Product of all coordinates `∏ x_i` (homogeneous of degree `n`). -/
def coordProdPoly (K : OrderedFieldK) (n : Nat) : MPoly K n where
  coeff := fun a => if multiIdxEqBool a (fun _ => 1) then K.one else K.zero
  supp := [fun _ => 1]
  supp_nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  supp_spec := by
    intro a hne
    cases h : multiIdxEqBool a (fun _ => 1) with
    | true =>
      have ha : a = (fun _ => 1) := funext fun j => of_decide_eq_true (List.all_eq_true.mp h j (List.mem_finRange j))
      subst ha; exact List.mem_cons_self
    | false =>
      rw [h] at hne; exact absurd rfl hne

/-- Affine `D_n`-hypersurface `∏ x_i - 1` (degree `n`). -/
def dnAffinePoly (K : OrderedFieldK) (n : Nat) : MPoly K n :=
  mpolySub (coordProdPoly K n) (mpolyConst K n K.one)

/-- Homogeneous `D_{2m}`-hypersurface `(∑ x_i^2)^m + ∏ x_i` (degree `2m`). -/
def dnHomogPoly (K : OrderedFieldK) (m : Nat) : MPoly K (2 * m) :=
  mpolyAdd (mpolyPow (powerSumPoly K (2 * m) 2) m) (coordProdPoly K (2 * m))

/-- Harmonic pair `(Re((x+iy)^m), Im((x+iy)^m))` in `K[x, y]`. -/
def dihedralPair (K : OrderedFieldK) : Nat → MPoly K 2 × MPoly K 2
  | 0 => (mpolyConst K 2 K.one, mpolyConst K 2 K.zero)
  | m + 1 =>
    let (P, Q) := dihedralPair K m
    let X := mpolyVar K (⟨0, by omega⟩ : Fin 2)
    let Y := mpolyVar K (⟨1, by omega⟩ : Fin 2)
    (mpolySub (mpolyMul X P) (mpolyMul Y Q),
     mpolyAdd (mpolyMul Y P) (mpolyMul X Q))

/-- Degree-`m` dihedral harmonic polynomial `Re((x + iy)^m)`. -/
def dihedralHarmonicPoly (K : OrderedFieldK) (m : Nat) : MPoly K 2 :=
  (dihedralPair K m).1

/-! ### Main Theorem -/

theorem main :
    -- 1. Type B_n (n ≥ 2): degree ≤ 3 obstruction, degree 4 exact realization, and reducible degree n realization
    (∀ (K : OrderedFieldK) (n : Nat), 2 ≤ n →
      (∀ P : MPoly K n, HasDegLe K P 3 →
        (∀ A : Mat K n, IsBnMatrix K A → IsPolySym K P A) →
        ∀ A : Mat K n, IsOrthogonal K A → IsPolySym K P A) ∧
      (∃ A0 : Mat K n, IsOrthogonal K A0 ∧ ¬ IsBnMatrix K A0) ∧
      IsHomogOfDeg K (fermatQuartic K n) 4 ∧
      (∀ A : Mat K n, IsOrthogonal K A →
        (IsPolySym K (fermatQuartic K n) A ↔ IsBnMatrix K A) ∧
        (IsHypersurfSym K (fermatQuartic K n) A ↔ IsBnMatrix K A)) ∧
      IsHomogOfDeg K (coordProdPoly K n) n ∧
      (∀ A : Mat K n, IsOrthogonal K A →
        (IsHypersurfSym K (coordProdPoly K n) A ↔ IsBnMatrix K A)) ∧
      (∀ P : MPoly K n, IsHomogOfDeg K P 1 → IsNonzeroPoly K P →
        ¬ ∀ A : Mat K n, IsBnMatrix K A → IsHypersurfSym K P A)) ∧
    -- 2. Type D_n: degree < n obstruction, affine degree n realization, and homogeneous parity dichotomy
    (∀ (K : OrderedFieldK) (n : Nat), 4 ≤ n →
      (∀ P : MPoly K n, HasDegLe K P (n - 1) →
        (∀ A : Mat K n, IsDnMatrix K A → IsPolySym K P A) →
        ∀ A : Mat K n, IsBnMatrix K A → IsPolySym K P A) ∧
      (∃ s0 : Mat K n, IsBnMatrix K s0 ∧ ¬ IsDnMatrix K s0) ∧
      HasDegLe K (dnAffinePoly K n) n ∧
      (∀ A : Mat K n, IsOrthogonal K A →
        (IsPolySym K (dnAffinePoly K n) A ↔ IsDnMatrix K A) ∧
        (IsHypersurfSym K (dnAffinePoly K n) A ↔ IsDnMatrix K A))) ∧
    (∀ (K : OrderedFieldK) (m : Nat), 2 ≤ m →
      IsHomogOfDeg K (dnHomogPoly K m) (2 * m) ∧
      (∀ A : Mat K (2 * m), IsOrthogonal K A →
        (IsPolySym K (dnHomogPoly K m) A ↔ IsDnMatrix K A))) ∧
    (∀ (K : OrderedFieldK) (m : Nat) (d : Nat) (P : MPoly K (2 * m + 1)),
      2 ≤ m →
      IsHomogOfDeg K P d →
      (∀ A : Mat K (2 * m + 1), IsDnMatrix K A → IsPolySym K P A) →
      ∀ A : Mat K (2 * m + 1), IsBnMatrix K A → IsHypersurfSym K P A) ∧
    -- 3. Type A_{n-1} = S_n (n ≥ 3): degree ≤ 2 obstruction on H_{n-1} and degree 3 exact realization
    (∀ (K : OrderedFieldK) (n : Nat), 3 ≤ n →
      (∀ P : MPoly K n, HasDegLe K P 2 →
        (∀ A : Mat K n, IsSnMatrix K A → IsPolySym K P A) →
        ∀ A : Mat K n, IsOrthogonal K A →
          (∀ x : Vec K n, OnReflectionHyperplane K x → OnReflectionHyperplane K (matVecMul K A x)) →
          ∀ x : Vec K n, OnReflectionHyperplane K x →
            mpolyEval K P (matVecMul K A x) = mpolyEval K P x) ∧
      (IsOrthogonal K (matNegId K n) ∧
        (∀ x : Vec K n, OnReflectionHyperplane K x →
          OnReflectionHyperplane K (matVecMul K (matNegId K n) x)) ∧
        ¬ IsSnMatrix K (matNegId K n)) ∧
      IsHomogOfDeg K (fermatCubic K n) 3 ∧
      (∀ A : Mat K n, IsOrthogonal K A →
        (IsPolySym K (fermatCubic K n) A ↔ IsSnMatrix K A))) ∧
    -- 4. Type I_2(m) (m ≥ 3): degree < m obstruction and degree m exact realization
    (∀ (K : OrderedFieldK) (m : Nat) (c s : K.Carrier),
      IsDihedralGen K m c s →
      (∀ P : MPoly K 2, HasDegLe K P (m - 1) →
        (∀ A : Mat K 2, IsI2mMatrix K m c s A → IsPolySym K P A) →
        ∀ A : Mat K 2, IsOrthogonal K A → IsPolySym K P A) ∧
      IsHomogOfDeg K (dihedralHarmonicPoly K m) m ∧
      (∀ A : Mat K 2, IsOrthogonal K A →
        (IsPolySym K (dihedralHarmonicPoly K m) A ↔ IsI2mMatrix K m c s A))) := by
  sorry

end OMA.S_mo_406598
