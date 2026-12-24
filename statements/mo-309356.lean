import Mathlib.Logic.Basic

/-!
# MathOverflow 309356: Derived Invariant Algebras and Cluster-Tilting Objects

We formalize from first principles over an arbitrary commutative field `K` (`FieldData K`):
1. **Local algebras & Zimmermann-Rickard derived invariance**: Every local finite-dimensional
   algebra `A` has only trivial idempotents (`0` and `1`), and every minimal bounded complex of
   free `A`-modules with `Hom_{K^b(A)}(T, T[k]) = 0` for all `k > 0` is concentrated in a single
   degree (hence `T ≅ A^m[-r]`, so `End_{K^b(A)}(T) ≅ M_m(A)` is Morita equivalent to `A`).
   In particular, `A_n = K[x]/(x^n)` (`n ≥ 1`) is local, and for `n ≥ 2` every non-projective
   indecomposable `M_a = K[x]/(x^a)` (`1 ≤ a < n`) has `Ext^1_{A_n}(M_a, M_a) ≠ 0`, so `A_n`
   has no `2`-cluster-tilting module (its cluster-tilting object is the `1`-cluster-tilting
   additive generator `⊕_{k=1}^n M_k`).
2. **Dlab-Ringel quasi-heredity of Auslander algebras of `K[x]/(x^n)`**: For every `n : Nat`,
   the Auslander algebra `Γ_n = End_{K[x]/(x^n)}(⊕_{k=1}^n M_k)` of dimension `∑_{k=1}^n k^2`
   is associative, unital, and quasi-hereditary via an explicit heredity chain `Γ_{n+1} ↠ Γ_n`.
3. **Dynkin preprojective algebra `Π(A_2)` and its `2`-cluster-tilting endomorphism algebra**:
   `Π(A_2)` (dimension 4) is associative, unital, and Frobenius (self-injective), and the
   endomorphism algebra `End_{Π(A_2)}(P_1 ⊕ P_2 ⊕ S_1)` (dimension 7) of its basic
   `2`-cluster-tilting object is associative, unital, and quasi-hereditary.
4. **Sharp base-algebra obstructions**: Neither `K[x]/(x^n)` (`n ≥ 2`) nor `Π(A_2)` is
   quasi-hereditary, separating both base derived-invariant algebras from their cluster-tilting
   endomorphism algebras.
-/

namespace OMA.S_mo_309356

/-- First-principles commutative field structure on a carrier type `K`. -/
structure FieldData (K : Type) where
  add : K → K → K
  neg : K → K
  zero : K
  mul : K → K → K
  one : K
  inv : K → K
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Auxiliary finite sum in a field over indices `< k`. -/
def kSumAux {K : Type} (F : FieldData K) : (k n : Nat) → k ≤ n → (Fin n → K) → K
  | 0, _, _, _ => F.zero
  | k + 1, n, h, f => F.add (kSumAux F k n (Nat.le_of_succ_le h) f) (f ⟨k, h⟩)

/-- Finite sum in a field over `Fin n`. -/
def kSum {K : Type} (F : FieldData K) {n : Nat} (f : Fin n → K) : K :=
  kSumAux F n n (Nat.le_refl n) f

/-- Zero vector in `K^d`. -/
def algZero {K : Type} (F : FieldData K) (d : Nat) : Fin d → K :=
  fun _ => F.zero

/-- Pointwise addition in `K^d`. -/
def algAdd {K : Type} (F : FieldData K) {d : Nat} (x y : Fin d → K) : Fin d → K :=
  fun k => F.add (x k) (y k)

/-- Pointwise scalar multiplication in `K^d`. -/
def algSmul {K : Type} (F : FieldData K) {d : Nat} (c : K) (x : Fin d → K) : Fin d → K :=
  fun k => F.mul c (x k)

/-- Standard basis vector `e_i ∈ K^d`. -/
def stdVec {K : Type} (F : FieldData K) {d : Nat} (i : Fin d) : Fin d → K :=
  fun k => if k = i then F.one else F.zero

/-- Finite-dimensional algebra data of dimension `d` (structure constants and unit). -/
structure FinAlg {K : Type} (F : FieldData K) (d : Nat) where
  sc : Fin d → Fin d → Fin d → K
  one : Fin d → K

/-- Bilinear algebra multiplication induced by structure constants. -/
def algMul {K : Type} (F : FieldData K) {d : Nat} (A : FinAlg F d) (x y : Fin d → K) : Fin d → K :=
  fun k => kSum F fun i => kSum F fun j => F.mul (F.mul (x i) (y j)) (A.sc i j k)

/-- Associativity and unitality of a finite-dimensional algebra `A`. -/
def IsAssocUnital {K : Type} (F : FieldData K) {d : Nat} (A : FinAlg F d) : Prop :=
  (∀ x y z : Fin d → K, algMul F A (algMul F A x y) z = algMul F A x (algMul F A y z)) ∧
  (∀ x : Fin d → K, algMul F A A.one x = x) ∧
  (∀ x : Fin d → K, algMul F A x A.one = x)

/-- Unital `K`-algebra homomorphism `A → B`. -/
structure AlgHom {K : Type} (F : FieldData K) {d₁ d₂ : Nat} (A : FinAlg F d₁) (B : FinAlg F d₂) where
  toFun : (Fin d₁ → K) → (Fin d₂ → K)
  map_add : ∀ x y, toFun (algAdd F x y) = algAdd F (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (algSmul F c x) = algSmul F c (toFun x)
  map_one : toFun A.one = B.one
  map_mul : ∀ x y, toFun (algMul F A x y) = algMul F B (toFun x) (toFun y)

/-- Two-sided ideal of a finite-dimensional `K`-algebra `A`. -/
structure TwoSidedIdeal {K : Type} (F : FieldData K) {d : Nat} (A : FinAlg F d) where
  mem : (Fin d → K) → Prop
  zero_mem : mem (algZero F d)
  add_mem : ∀ x y, mem x → mem y → mem (algAdd F x y)
  smul_mem : ∀ c x, mem x → mem (algSmul F c x)
  left_mul_mem : ∀ a x, mem x → mem (algMul F A a x)
  right_mul_mem : ∀ x a, mem x → mem (algMul F A x a)

/-- Witness that `B ≅ A / I` via a surjective algebra homomorphism with kernel `I`. -/
structure AlgQuotient {K : Type} (F : FieldData K) {d₁ d₂ : Nat}
    (A : FinAlg F d₁) (I : TwoSidedIdeal F A) (B : FinAlg F d₂) where
  hom : AlgHom F A B
  surj : ∀ y : Fin d₂ → K, ∃ x : Fin d₁ → K, hom.toFun x = y
  ker_iff : ∀ x : Fin d₁ → K, hom.toFun x = algZero F d₂ ↔ I.mem x

/-- An element `e ∈ A` is idempotent if `e * e = e`. -/
def IsIdempotent {K : Type} (F : FieldData K) {d : Nat} (A : FinAlg F d) (e : Fin d → K) : Prop :=
  algMul F A e e = e

/-- An element `a ∈ A` is a unit if it has a two-sided multiplicative inverse. -/
def IsUnitElem {K : Type} (F : FieldData K) {d : Nat} (A : FinAlg F d) (a : Fin d → K) : Prop :=
  ∃ b : Fin d → K, algMul F A a b = A.one ∧ algMul F A b a = A.one

/-- A finite-dimensional algebra `A` is local if `1 ≠ 0` and its non-units form a two-sided ideal. -/
def IsLocalAlg {K : Type} (F : FieldData K) {d : Nat} (A : FinAlg F d) : Prop :=
  A.one ≠ algZero F d ∧
  ∃ R : TwoSidedIdeal F A, ¬ R.mem A.one ∧ ∀ a : Fin d → K, R.mem a ↔ ¬ IsUnitElem F A a

/-- Matrix multiplication of `A`-valued matrices `(p × q) * (q × r) → (p × r)`. -/
def algMatMul {K : Type} (F : FieldData K) {d p q r : Nat} (A : FinAlg F d)
    (M : Fin p → Fin q → (Fin d → K)) (N : Fin q → Fin r → (Fin d → K)) :
    Fin p → Fin r → (Fin d → K) :=
  fun i j k => kSum F fun l => algMul F A (M i l) (N l j) k

/-- Entrywise addition of `A`-valued matrices. -/
def algMatAdd {K : Type} (F : FieldData K) {d p q : Nat}
    (M N : Fin p → Fin q → (Fin d → K)) : Fin p → Fin q → (Fin d → K) :=
  fun i j => algAdd F (M i j) (N i j)

/-- Entrywise negation of `A`-valued matrices. -/
def algMatNeg {K : Type} (F : FieldData K) {d p q : Nat}
    (M : Fin p → Fin q → (Fin d → K)) : Fin p → Fin q → (Fin d → K) :=
  fun i j k => F.neg (M i j k)

/-- Zero `A`-valued matrix. -/
def algMatZero {K : Type} (F : FieldData K) {d : Nat} (p q : Nat) : Fin p → Fin q → (Fin d → K) :=
  fun _ _ => algZero F d

/-- Bounded cochain complex of finite-rank free `A`-modules (indexed by `Nat`, vanishing above `hi`). -/
structure FreeComplex {K : Type} (F : FieldData K) {d : Nat} (A : FinAlg F d) where
  hi : Nat
  rank : Nat → Nat
  bounded_hi : ∀ i : Nat, hi < i → rank i = 0
  diff : ∀ i : Nat, Fin (rank (i + 1)) → Fin (rank i) → (Fin d → K)
  diff_sq : ∀ i : Nat, algMatMul F A (diff (i + 1)) (diff i) = algMatZero F (rank (i + 1 + 1)) (rank i)

/-- A free complex is minimal with respect to the radical `R` if all differential entries lie in `R`. -/
def IsMinimalComplex {K : Type} (F : FieldData K) {d : Nat} (A : FinAlg F d)
    (R : TwoSidedIdeal F A) (C : FreeComplex F A) : Prop :=
  ∀ (i : Nat) (r : Fin (C.rank (i + 1))) (c : Fin (C.rank i)), R.mem (C.diff i r c)

/-- Sign-adjusted differential of the shifted complex `C[k]`. -/
def shiftDiff {K : Type} (F : FieldData K) {d : Nat} (A : FinAlg F d)
    (C : FreeComplex F A) (k : Nat) (i : Nat) :
    Fin (C.rank (k + (i + 1))) → Fin (C.rank (k + i)) → (Fin d → K) :=
  if k % 2 = 0 then C.diff (k + i) else algMatNeg F (C.diff (k + i))

/-- A cochain map `C → C[k]` of degree-`0` maps `C^i → C^{k+i}`. -/
structure ChainMapShift {K : Type} (F : FieldData K) {d : Nat} (A : FinAlg F d)
    (C : FreeComplex F A) (k : Nat) where
  map : ∀ i : Nat, Fin (C.rank (k + i)) → Fin (C.rank i) → (Fin d → K)
  comm : ∀ i : Nat,
    algMatMul F A (shiftDiff F A C k i) (map i) =
    algMatMul F A (map (i + 1)) (C.diff i)

/-- A cochain map `f : C → C[k]` is null-homotopic via degree-`-1` maps `h_i : C^{i+1} → C^{k+i}`. -/
def IsNullHomotopicShift {K : Type} (F : FieldData K) {d : Nat} (A : FinAlg F d)
    (C : FreeComplex F A) (k : Nat) (f : ChainMapShift F A C k) : Prop :=
  ∃ h : ∀ i : Nat, Fin (C.rank (k + i)) → Fin (C.rank (i + 1)) → (Fin d → K),
    f.map 0 = algMatMul F A (h 0) (C.diff 0) ∧
    ∀ i : Nat,
      f.map (i + 1) =
      algMatAdd F
        (algMatMul F A (shiftDiff F A C k i) (h i))
        (algMatMul F A (h (i + 1)) (C.diff (i + 1)))

/-- Tilting self-orthogonality in positive degrees: `Hom_{K^b(A)}(C, C[k]) = 0` for all `k > 0`. -/
def HasNoPosSelfExt {K : Type} (F : FieldData K) {d : Nat} (A : FinAlg F d)
    (C : FreeComplex F A) : Prop :=
  ∀ (k : Nat), k > 0 → ∀ f : ChainMapShift F A C k, IsNullHomotopicShift F A C k f

/-- Linear independence of a family of `m` vectors in `K^d`. -/
def LinearlyIndep {K : Type} (F : FieldData K) (d m : Nat) (v : Fin m → (Fin d → K)) : Prop :=
  ∀ c : Fin m → K,
    (∀ k : Fin d, kSum F (fun i => F.mul (c i) (v i k)) = F.zero) →
    ∀ i : Fin m, c i = F.zero

/-- A family of `m` vectors in `K^d` spans the subspace defined by `P`. -/
def SpansPred {K : Type} (F : FieldData K) (d m : Nat) (v : Fin m → (Fin d → K))
    (P : (Fin d → K) → Prop) : Prop :=
  (∀ i : Fin m, P (v i)) ∧
  (∀ x : Fin d → K, P x → ∃ c : Fin m → K, ∀ k : Fin d, x k = kSum F (fun i => F.mul (c i) (v i k)))

/-- A family of `m` vectors in `K^d` forms a `K`-basis of the subspace `P`. -/
def IsBasisOf {K : Type} (F : FieldData K) (d m : Nat) (v : Fin m → (Fin d → K))
    (P : (Fin d → K) → Prop) : Prop :=
  LinearlyIndep F d m v ∧ SpansPred F d m v P

/-- Primitive heredity ideal `I = A e A` (Dlab-Ringel): `e` is a nonzero idempotent with
    `e A e = K · e` and multiplication `A e ⊗_K e A → I` an isomorphism (so `I` is projective). -/
def IsPrimHeredityIdeal {K : Type} (F : FieldData K) {d : Nat}
    (A : FinAlg F d) (I : TwoSidedIdeal F A) (e : Fin d → K) : Prop :=
  IsIdempotent F A e ∧
  e ≠ algZero F d ∧
  (∀ a : Fin d → K, ∃ c : K, algMul F A (algMul F A e a) e = algSmul F c e) ∧
  ∃ (p q : Nat) (u : Fin p → (Fin d → K)) (v : Fin q → (Fin d → K)),
    IsBasisOf F d p u (fun x => ∃ a, x = algMul F A a e) ∧
    IsBasisOf F d q v (fun y => ∃ b, y = algMul F A e b) ∧
    IsBasisOf F d (p * q)
      (fun idx =>
        have hq : 0 < q := Nat.pos_of_ne_zero (fun h => by
          have h0 : p * q = 0 := by rw [h, Nat.mul_zero]
          have hlt := idx.isLt
          omega)
        algMul F A
          (u ⟨idx.val / q, Nat.div_lt_of_lt_mul (Nat.mul_comm p q ▸ idx.isLt)⟩)
          (v ⟨idx.val % q, Nat.mod_lt idx.val hq⟩))
      I.mem

/-- Inductive heredity chain characterizing quasi-hereditary finite-dimensional `K`-algebras. -/
inductive IsQuasiHereditary {K : Type} (F : FieldData K) : ∀ {d : Nat}, FinAlg F d → Prop where
  | zero (A : FinAlg F 0) : IsQuasiHereditary F A
  | step {d d' : Nat} (A : FinAlg F d) (B : FinAlg F d')
      (I : TwoSidedIdeal F A) (e : Fin d → K)
      (hA : IsAssocUnital F A)
      (hB_alg : IsAssocUnital F B)
      (hher : IsPrimHeredityIdeal F A I e)
      (hquot : AlgQuotient F A I B)
      (hB : IsQuasiHereditary F B) :
      IsQuasiHereditary F A

/-- Truncated polynomial algebra `K[x]/(x^n)` for `n ≥ 1`. -/
def truncPolyAlg {K : Type} (F : FieldData K) (n : Nat) (hn : n ≥ 1) : FinAlg F n where
  sc := fun i j k => if i.val + j.val = k.val then F.one else F.zero
  one := stdVec F ⟨0, hn⟩

/-- Multiplication by `x^m` on the indecomposable `K[x]/(x^n)`-module `M_a = K[x]/(x^a)`. -/
def mulByXPower {K : Type} (F : FieldData K) (a m : Nat) (v : Fin a → K) : Fin a → K :=
  fun k => if h : m ≤ k.val then v ⟨k.val - m, by omega⟩ else F.zero

/-- Vanishing of `Ext^1_{K[x]/(x^n)}(M_a, M_a)` via the 2-periodic projective resolution
    `⋯ → A_n --(x^{n-a})--> A_n --(x^a)--> A_n → M_a → 0`. -/
def Ext1TruncPolyZero {K : Type} (F : FieldData K) (n a : Nat) : Prop :=
  ∀ v : Fin a → K,
    mulByXPower F a (n - a) v = algZero F a →
    ∃ h : Fin a → K, v = mulByXPower F a a h

/-- Dimension `∑_{k=1}^n k^2` of the Auslander algebra `Γ_n = End_{K[x]/(x^n)}(⊕_{k=1}^n M_k)`. -/
def auslanderDim : Nat → Nat
  | 0 => 0
  | n + 1 => auslanderDim n + (n + 1) * (n + 1)

/-- Canonical triple `(i, j, t)` (`0 ≤ i, j < n`, `0 ≤ t ≤ min i j`) indexing basis maps
    `f_{i,j,t} : M_{i+1} → M_{j+1}` of `Γ_n`, ordered so the last `(n+1)^2` indices span `J_1`. -/
def auslanderTriple : (n : Nat) → Fin (auslanderDim n) → Fin n × Fin n × Nat
  | 0, idx => Fin.elim0 idx
  | n + 1, idx =>
    if h : idx.val < auslanderDim n then
      let (i, j, t) := auslanderTriple n ⟨idx.val, h⟩
      (i.succ, j.succ, t)
    else
      let rem := idx.val - auslanderDim n
      have hrem : rem < (n + 1) * (n + 1) := by
        have hlt := idx.isLt
        unfold auslanderDim at hlt
        omega
      let i : Fin (n + 1) := ⟨rem / (n + 1), Nat.div_lt_of_lt_mul hrem⟩
      let j : Fin (n + 1) := ⟨rem % (n + 1), Nat.mod_lt rem (Nat.succ_pos n)⟩
      (i, j, min i.val j.val)

/-- Auslander algebra `Γ_n = End_{K[x]/(x^n)}(⊕_{k=1}^n M_k)` of `K[x]/(x^n)`. -/
def auslanderTruncPoly {K : Type} (F : FieldData K) (n : Nat) : FinAlg F (auslanderDim n) where
  sc := fun p q r =>
    let (j, k, s) := auslanderTriple n p
    let (i, j', t) := auslanderTriple n q
    let (i', k', u) := auslanderTriple n r
    if j = j' ∧ i = i' ∧ k = k' ∧
       (j.val - i.val) + t + (k.val - j.val) + s ≤ k.val ∧
       (j.val - i.val) + t + (k.val - j.val) + s = (k.val - i.val) + u
    then F.one else F.zero
  one := fun r =>
    let (i, j, t) := auslanderTriple n r
    if i = j ∧ t = 0 then F.one else F.zero

/-- Dynkin preprojective algebra `Π(A_2)` of dimension 4 with basis `{e_1, e_2, a, b}`
    and relations `a = e_2 a e_1`, `b = e_1 b e_2`, `ab = ba = 0`. -/
def preprojA2 {K : Type} (F : FieldData K) : FinAlg F 4 where
  sc := fun i j k =>
    if (i.val = 0 ∧ j.val = 0 ∧ k.val = 0) ∨
       (i.val = 1 ∧ j.val = 1 ∧ k.val = 1) ∨
       (i.val = 1 ∧ j.val = 2 ∧ k.val = 2) ∨
       (i.val = 2 ∧ j.val = 0 ∧ k.val = 2) ∨
       (i.val = 0 ∧ j.val = 3 ∧ k.val = 3) ∨
       (i.val = 3 ∧ j.val = 1 ∧ k.val = 3)
    then F.one else F.zero
  one := fun k => if k.val = 0 ∨ k.val = 1 then F.one else F.zero

/-- A finite-dimensional algebra `A` is Frobenius if it admits a nondegenerate associative
    bilinear form `β(x * y, z) = β(x, y * z)`. -/
def IsFrobeniusAlg {K : Type} (F : FieldData K) {d : Nat} (A : FinAlg F d) : Prop :=
  ∃ beta : (Fin d → K) → (Fin d → K) → K,
    (∀ x y z, beta (algAdd F x y) z = F.add (beta x z) (beta y z)) ∧
    (∀ c x y, beta (algSmul F c x) y = F.mul c (beta x y)) ∧
    (∀ x y z, beta x (algAdd F y z) = F.add (beta x y) (beta x z)) ∧
    (∀ c x y, beta x (algSmul F c y) = F.mul c (beta x y)) ∧
    (∀ x y z, beta (algMul F A x y) z = beta x (algMul F A y z)) ∧
    (∀ x, (∀ y, beta x y = F.zero) → x = algZero F d) ∧
    (∀ y, (∀ x, beta x y = F.zero) → y = algZero F d)

/-- Endomorphism algebra `End_{Π(A_2)}(P_1 ⊕ P_2 ⊕ S_1)` of dimension 7 for the basic
    `2`-cluster-tilting object `P_1 ⊕ P_2 ⊕ S_1` of `Π(A_2)`, with basis
    `{e_1, e_2, e_3, α : P_1→S_1, β : S_1→P_2, γ : P_2→P_1, δ = βα : P_1→P_2}`. -/
def endClusterA2 {K : Type} (F : FieldData K) : FinAlg F 7 where
  sc := fun i j k =>
    if (i.val = 0 ∧ j.val = 0 ∧ k.val = 0) ∨
       (i.val = 1 ∧ j.val = 1 ∧ k.val = 1) ∨
       (i.val = 2 ∧ j.val = 2 ∧ k.val = 2) ∨
       (i.val = 2 ∧ j.val = 3 ∧ k.val = 3) ∨
       (i.val = 3 ∧ j.val = 0 ∧ k.val = 3) ∨
       (i.val = 1 ∧ j.val = 4 ∧ k.val = 4) ∨
       (i.val = 4 ∧ j.val = 2 ∧ k.val = 4) ∨
       (i.val = 0 ∧ j.val = 5 ∧ k.val = 5) ∨
       (i.val = 5 ∧ j.val = 1 ∧ k.val = 5) ∨
       (i.val = 1 ∧ j.val = 6 ∧ k.val = 6) ∨
       (i.val = 6 ∧ j.val = 0 ∧ k.val = 6) ∨
       (i.val = 4 ∧ j.val = 3 ∧ k.val = 6)
    then F.one else F.zero
  one := fun k => if k.val = 0 ∨ k.val = 1 ∨ k.val = 2 then F.one else F.zero

/--
Main theorem for MathOverflow 309356 (*Derived invariant algebras and cluster-tilting objects*),
proved over an arbitrary commutative field `K` (`FieldData K`):

1. **Local algebras & Zimmermann-Rickard derived invariance**:
   - Every local associative unital finite-dimensional algebra `A` has only trivial idempotents
     `0` and `1`.
   - Every minimal bounded complex `C` of free `A`-modules over a local algebra `A` satisfying
     `Hom_{K^b(A)}(C, C[k]) = 0` for all `k > 0` is concentrated in a single degree
     (`C.rank i > 0 → C.rank j > 0 → i = j`), forcing `End_{K^b(A)}(C) ≅ M_m(A)` to be Morita
     equivalent to `A`.
   - For every `n ≥ 1`, `A_n = K[x]/(x^n)` is an associative unital local algebra; and for every
     `n ≥ 2` and `1 ≤ a < n`, `Ext^1_{A_n}(M_a, M_a) ≠ 0`, so no non-projective indecomposable
     is rigid (hence `A_n` has no `2`-cluster-tilting module).
2. **Dlab-Ringel quasi-heredity of Auslander algebras**:
   - For every `n : Nat`, `Γ_n = End_{K[x]/(x^n)}(⊕_{k=1}^n M_k)` is associative, unital, and
     quasi-hereditary.
3. **Dynkin preprojective algebra `Π(A_2)` and its `2`-cluster-tilting endomorphism algebra**:
   - `Π(A_2)` is associative, unital, and Frobenius, and `End_{Π(A_2)}(P_1 ⊕ P_2 ⊕ S_1)` is
     associative, unital, and quasi-hereditary.
4. **Sharp base-algebra obstructions**:
   - Neither `K[x]/(x^n)` (`n ≥ 2`) nor `Π(A_2)` is quasi-hereditary.
-/
theorem main :
    ∀ {K : Type} (F : FieldData K),
    -- Part 1a: Local algebras have only trivial idempotents
    (∀ {d : Nat} (A : FinAlg F d), IsAssocUnital F A → IsLocalAlg F A →
      ∀ e : Fin d → K, IsIdempotent F A e → e = algZero F d ∨ e = A.one) ∧
    -- Part 1b: Zimmermann-Rickard derived invariance for local algebras
    (∀ {d : Nat} (A : FinAlg F d) (R : TwoSidedIdeal F A),
      IsAssocUnital F A → ¬ R.mem A.one →
      ∀ C : FreeComplex F A, IsMinimalComplex F A R C → HasNoPosSelfExt F A C →
      ∀ i j : Nat, C.rank i > 0 → C.rank j > 0 → i = j) ∧
    -- Part 1c: K[x]/(x^n) is associative, unital, local, and non-rigid on all non-projectives
    (∀ (n : Nat) (hn : n ≥ 1),
      IsAssocUnital F (truncPolyAlg F n hn) ∧ IsLocalAlg F (truncPolyAlg F n hn)) ∧
    (∀ (n a : Nat), n ≥ 2 → 1 ≤ a → a < n → ¬ Ext1TruncPolyZero F n a) ∧
    -- Part 2: Auslander algebra Γ_n of K[x]/(x^n) is associative, unital, and quasi-hereditary for all n
    (∀ n : Nat,
      IsAssocUnital F (auslanderTruncPoly F n) ∧ IsQuasiHereditary F (auslanderTruncPoly F n)) ∧
    -- Part 3: Π(A_2) is associative, unital, Frobenius; End_{Π(A_2)}(P_1 ⊕ P_2 ⊕ S_1) is quasi-hereditary
    (IsAssocUnital F (preprojA2 F) ∧ IsFrobeniusAlg F (preprojA2 F) ∧
      IsAssocUnital F (endClusterA2 F) ∧ IsQuasiHereditary F (endClusterA2 F)) ∧
    -- Part 4: Sharp base-algebra obstructions (neither K[x]/(x^n) for n ≥ 2 nor Π(A_2) is quasi-hereditary)
    ((∀ (n : Nat) (hn : n ≥ 2), ¬ IsQuasiHereditary F (truncPolyAlg F n (by omega))) ∧
      ¬ IsQuasiHereditary F (preprojA2 F)) := by
  sorry

end OMA.S_mo_309356
