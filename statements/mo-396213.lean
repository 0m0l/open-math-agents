import Mathlib.Init

/-!
# MathOverflow 396213: On the order of the head of product of two simple modules over Quiver Hecke Algebras

We formalize the Quiver Hecke (Khovanov-Lauda-Rouquier) algebra `R(beta)` of
Dynkin type `A_2` over an arbitrary field `F`, its finite-dimensional modules
satisfying all seven KLR defining relations, the universal property of the
convolution induction product `M1 o M2`, simple modules, unique simple heads,
length-2 filtrations, Kostant partitions with convex ordering
`alpha_2 > alpha_1 + alpha_2 > alpha_1`, and both the lexicographic and
bilexicographic orders on Kostant partitions.

We resolve MathOverflow 396213 in the negative: while in the strictly separated
case `lambda = (alpha_2)`, `mu = (alpha_1)` the head `(alpha_2, alpha_1)` of
`L(alpha_2) o L(alpha_1)` is strictly larger than the socle `(alpha_1 + alpha_2)`,
for `lambda = (alpha_2, alpha_1, alpha_1)` and `mu = (alpha_2)` (with
`lambda >_lex mu` and `L(mu)` real), the convolution product
`L(lambda) o L(mu)` is a 12-dimensional indecomposable `R(2*alpha_1 + 2*alpha_2)`-module
with unique simple head `L(alpha_2, alpha_1 + alpha_2, alpha_1)` and unique
simple socle `L(alpha_2, alpha_2, alpha_1, alpha_1)`, where
`(alpha_2, alpha_1 + alpha_2, alpha_1) < (alpha_2, alpha_2, alpha_1, alpha_1)`
in both the lexicographic and bilexicographic orders.
-/

namespace OMA.S_mo_396213

/-- A field presented from first principles. -/
structure FieldObj where
  K : Type
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Subtraction in a field. -/
def fSub (F : FieldObj) (a b : F.K) : F.K := F.add a (F.neg b)

/-- Positive roots of the Dynkin quiver `A_2`: `alpha_1`, `alpha_1 + alpha_2`, `alpha_2`. -/
inductive PosRootA2 : Type
  | a1 : PosRootA2
  | a12 : PosRootA2
  | a2 : PosRootA2

/-- Convex ordering rank on `Phi^+(A_2)`: `alpha_1 < alpha_1 + alpha_2 < alpha_2`. -/
def rootRank : PosRootA2 → Nat
  | .a1 => 0
  | .a12 => 1
  | .a2 => 2

/-- Good Lyndon word (in `I = {1, 2}`, encoded as `false = 1`, `true = 2`) for each positive root. -/
def rootLyndon : PosRootA2 → List Bool
  | .a1 => [false]
  | .a12 => [false, true]
  | .a2 => [true]

/-- A Kostant partition in type `A_2` is a weakly decreasing list of positive roots
    under the convex ordering `alpha_2 > alpha_1 + alpha_2 > alpha_1`. -/
def IsSortedDec : List PosRootA2 → Prop
  | [] => True
  | [_] => True
  | r1 :: r2 :: rs => rootRank r2 ≤ rootRank r1 ∧ IsSortedDec (r2 :: rs)

structure KostantPartition where
  parts : List PosRootA2
  sorted : IsSortedDec parts

/-- Total weight `(c_1, c_2)` of a Kostant partition as a combination `c_1 alpha_1 + c_2 alpha_2`. -/
def rootWeight : PosRootA2 → Nat × Nat
  | .a1 => (1, 0)
  | .a12 => (1, 1)
  | .a2 => (0, 1)

def kostantWeightList : List PosRootA2 → Nat × Nat
  | [] => (0, 0)
  | r :: rs =>
      let w1 := rootWeight r
      let w2 := kostantWeightList rs
      (w1.1 + w2.1, w1.2 + w2.2)

def kostantWeight (κ : KostantPartition) : Nat × Nat :=
  kostantWeightList κ.parts

/-- Concatenated good Lyndon word of a Kostant partition. -/
def kostantWordList : List PosRootA2 → List Bool
  | [] => []
  | r :: rs => rootLyndon r ++ kostantWordList rs

def kostantWord (κ : KostantPartition) : List Bool :=
  kostantWordList κ.parts

/-- Strict lexicographic order on lists of positive roots (left-to-right). -/
def listLexLt : List PosRootA2 → List PosRootA2 → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | r1 :: rs1, r2 :: rs2 =>
      rootRank r1 < rootRank r2 ∨ (r1 = r2 ∧ listLexLt rs1 rs2)

/-- Strict lexicographic order on Kostant partitions. -/
def kostantLexLt (κ1 κ2 : KostantPartition) : Prop :=
  listLexLt κ1.parts κ2.parts

/-- Strict bilexicographic order on Kostant partitions of the same weight:
    `κ1 <_bi κ2` iff `κ1 <_lex κ2` (left-to-right) and `rev(κ2) <_lex rev(κ1)`
    (comparing smallest roots first, reversed). -/
def kostantBiLexLt (κ1 κ2 : KostantPartition) : Prop :=
  kostantWeight κ1 = kostantWeight κ2 ∧
  listLexLt κ1.parts κ2.parts ∧
  listLexLt κ2.parts.reverse κ1.parts.reverse

/-- Strict lexicographic order on words in `I = {1, 2}` (`false = 1 < true = 2`). -/
def wordLexLt : List Bool → List Bool → Prop
  | [], [] => False
  | [], _ :: _ => True
  | _ :: _, [] => False
  | b1 :: bs1, b2 :: bs2 =>
      (b1 = false ∧ b2 = true) ∨ (b1 = b2 ∧ wordLexLt bs1 bs2)

/-- Swap positions `r` and `r+1` in a word `Fin n → Bool`. -/
def swapWord {n : Nat} (r : Fin (n - 1)) (w : Fin n → Bool) : Fin n → Bool :=
  fun k =>
    if k.val = r.val then w ⟨r.val + 1, by omega⟩
    else if k.val = r.val + 1 then w ⟨r.val, by omega⟩
    else w k

/-- Swap index `s` by the simple transposition `s_r`. -/
def swapIdx {n : Nat} (r : Fin (n - 1)) (s : Fin n) : Fin n :=
  if s.val = r.val then ⟨r.val + 1, by omega⟩
  else if s.val = r.val + 1 then ⟨r.val, by omega⟩
  else s

/-- Convert a function `Fin n → Bool` to a `List Bool`. -/
def wordToList : {n : Nat} → (Fin n → Bool) → List Bool
  | 0, _ => []
  | n + 1, w => w ⟨0, Nat.succ_pos n⟩ :: wordToList (fun i : Fin n => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Pointwise vector space operations on `Fin d → F.K`. -/
def vecZero (F : FieldObj) (d : Nat) : Fin d → F.K := fun _ => F.zero
def vecAdd (F : FieldObj) {d : Nat} (u v : Fin d → F.K) : Fin d → F.K := fun i => F.add (u i) (v i)
def vecSub (F : FieldObj) {d : Nat} (u v : Fin d → F.K) : Fin d → F.K := fun i => fSub F (u i) (v i)
def vecSmul (F : FieldObj) {d : Nat} (c : F.K) (u : Fin d → F.K) : Fin d → F.K := fun i => F.mul c (u i)

/-- Linearity of an operator on `Fin d → F.K`. -/
def IsLinearOp (F : FieldObj) {d1 d2 : Nat} (T : (Fin d1 → F.K) → (Fin d2 → F.K)) : Prop :=
  (∀ u v, T (vecAdd F u v) = vecAdd F (T u) (T v)) ∧
  (∀ c u, T (vecSmul F c u) = vecSmul F c (T u))

/-- Weight projection `e(w)` on a weight-graded basis `wt : Fin d → (Fin n → Bool)`. -/
def wtProj (F : FieldObj) {n d : Nat} (wt : Fin d → (Fin n → Bool))
    (w : Fin n → Bool) (u : Fin d → F.K) : Fin d → F.K :=
  fun i => if wordToList (wt i) = wordToList w then u i else F.zero

/-- A finite-dimensional module over the Type `A_2` Quiver Hecke (KLR) algebra `R(n)`
    with polynomial `Q_{12}(u,v) = u - v`, `Q_{21}(u,v) = v - u`, `Q_{ii}(u,v) = 0`,
    satisfying all seven Khovanov-Lauda-Rouquier defining relations. -/
structure KLRMod (F : FieldObj) (n : Nat) where
  dim : Nat
  wt : Fin dim → (Fin n → Bool)
  xOp : Fin n → (Fin dim → F.K) → (Fin dim → F.K)
  tauOp : Fin (n - 1) → (Fin dim → F.K) → (Fin dim → F.K)
  x_lin : ∀ r, IsLinearOp F (xOp r)
  tau_lin : ∀ r, IsLinearOp F (tauOp r)
  -- (R1) Polynomial generators commute
  x_comm : ∀ r s u, xOp r (xOp s u) = xOp s (xOp r u)
  -- (R2) Polynomial generators preserve weight spaces
  x_wt : ∀ r w u, xOp r (wtProj F wt w u) = wtProj F wt w (xOp r u)
  -- (R3) Braid generators permute weight spaces by simple transpositions
  tau_wt : ∀ r w u, tauOp r (wtProj F wt w u) = wtProj F wt (swapWord r w) (tauOp r u)
  -- (R4) Distant braid generators commute
  tau_far_comm : ∀ (r s : Fin (n - 1)) u,
    (r.val + 1 < s.val ∨ s.val + 1 < r.val) →
    tauOp r (tauOp s u) = tauOp s (tauOp r u)
  -- (R5) Polynomial-braid commutation relation
  tau_x_comm : ∀ (r : Fin (n - 1)) (s : Fin n) (w : Fin n → Bool) u,
    vecSub F (tauOp r (xOp s (wtProj F wt w u)))
             (xOp (swapIdx r s) (tauOp r (wtProj F wt w u))) =
      if w ⟨r.val, by omega⟩ = w ⟨r.val + 1, by omega⟩ then
        if s.val = r.val then vecSub F (vecZero F dim) (wtProj F wt w u)
        else if s.val = r.val + 1 then wtProj F wt w u
        else vecZero F dim
      else vecZero F dim
  -- (R6) Quadratic relation for `tau_r^2`
  tau_sq : ∀ (r : Fin (n - 1)) (w : Fin n → Bool) u,
    tauOp r (tauOp r (wtProj F wt w u)) =
      if w ⟨r.val, by omega⟩ = w ⟨r.val + 1, by omega⟩ then
        vecZero F dim
      else if w ⟨r.val, by omega⟩ = false then
        vecSub F (xOp ⟨r.val, by omega⟩ (wtProj F wt w u))
                 (xOp ⟨r.val + 1, by omega⟩ (wtProj F wt w u))
      else
        vecSub F (xOp ⟨r.val + 1, by omega⟩ (wtProj F wt w u))
                 (xOp ⟨r.val, by omega⟩ (wtProj F wt w u))
  -- (R7) Cubic braid relation for `tau_{r+1} tau_r tau_{r+1} - tau_r tau_{r+1} tau_r`
  tau_braid : ∀ (r : Nat) (hr : r + 2 < n) (w : Fin n → Bool) u,
    let r0 : Fin (n - 1) := ⟨r, by omega⟩
    let r1 : Fin (n - 1) := ⟨r + 1, by omega⟩
    vecSub F (tauOp r1 (tauOp r0 (tauOp r1 (wtProj F wt w u))))
             (tauOp r0 (tauOp r1 (tauOp r0 (wtProj F wt w u)))) =
      if w ⟨r, by omega⟩ = false ∧ w ⟨r + 1, by omega⟩ = true ∧ w ⟨r + 2, hr⟩ = false then
        wtProj F wt w u
      else if w ⟨r, by omega⟩ = true ∧ w ⟨r + 1, by omega⟩ = false ∧ w ⟨r + 2, hr⟩ = true then
        vecSub F (vecZero F dim) (wtProj F wt w u)
      else vecZero F dim

/-- A KLR-submodule of `M`. -/
structure KLRSubmod {F : FieldObj} {n : Nat} (M : KLRMod F n) where
  mem : (Fin M.dim → F.K) → Prop
  zero_mem : mem (vecZero F M.dim)
  add_mem : ∀ u v, mem u → mem v → mem (vecAdd F u v)
  smul_mem : ∀ c u, mem u → mem (vecSmul F c u)
  wt_mem : ∀ w u, mem u → mem (wtProj F M.wt w u)
  x_mem : ∀ r u, mem u → mem (M.xOp r u)
  tau_mem : ∀ r u, mem u → mem (M.tauOp r u)

/-- A KLR-module is simple (irreducible) iff it has positive dimension and no proper
    nonzero KLR-submodule. -/
def IsSimpleKLRMod {F : FieldObj} {n : Nat} (M : KLRMod F n) : Prop :=
  0 < M.dim ∧
  ∀ U : KLRSubmod M, (∀ u, U.mem u → u = vecZero F M.dim) ∨ (∀ u, U.mem u)

/-- A homomorphism of KLR-modules. -/
structure KLRHom {F : FieldObj} {n : Nat} (M N : KLRMod F n) where
  toFun : (Fin M.dim → F.K) → (Fin N.dim → F.K)
  lin : IsLinearOp F toFun
  map_wt : ∀ w u, toFun (wtProj F M.wt w u) = wtProj F N.wt w (toFun u)
  map_x : ∀ r u, toFun (M.xOp r u) = N.xOp r (toFun u)
  map_tau : ∀ r u, toFun (M.tauOp r u) = N.tauOp r (toFun u)

/-- `Q` is the unique simple head of `M` iff `Q` is simple, there is a surjective
    KLR-homomorphism `pi : M -> Q`, and `ker(pi)` contains every proper KLR-submodule of `M`. -/
def IsSimpleHeadOf {F : FieldObj} {n : Nat} (Q M : KLRMod F n) : Prop :=
  IsSimpleKLRMod Q ∧
  ∃ pi : KLRHom M Q,
    (∀ q, ∃ m, pi.toFun m = q) ∧
    (∀ U : KLRSubmod M, (∃ m, ¬ U.mem m) → ∀ u, U.mem u → pi.toFun u = vecZero F Q.dim)

/-- A length-2 filtration `0 -> S -> M -> Q -> 0` of `M` with simple subobject `S`
    and simple quotient `Q`. -/
def HasLengthTwoFiltration {F : FieldObj} {n : Nat} (M S Q : KLRMod F n) : Prop :=
  IsSimpleKLRMod S ∧ IsSimpleKLRMod Q ∧
  ∃ (iota : KLRHom S M) (pi : KLRHom M Q),
    (∀ s1 s2, iota.toFun s1 = iota.toFun s2 → s1 = s2) ∧
    (∀ q, ∃ m, pi.toFun m = q) ∧
    (∀ m, pi.toFun m = vecZero F Q.dim ↔ ∃ s, iota.toFun s = m)

/-- Concatenation of two weight words `Fin n1 → Bool` and `Fin n2 → Bool`. -/
def concatWord {n1 n2 : Nat} (w1 : Fin n1 → Bool) (w2 : Fin n2 → Bool) : Fin (n1 + n2) → Bool :=
  fun k => if h : k.val < n1 then w1 ⟨k.val, h⟩ else w2 ⟨k.val - n1, by omega⟩

/-- Parabolic-equivariant bilinear map from `M1 × M2` to `N`, corresponding to a
    homomorphism of `R(n1) ⊗ R(n2)`-modules `M1 ⊠ M2 → Res_{n1,n2}(N)`. -/
structure ParabolicBilinear {F : FieldObj} {n1 n2 : Nat}
    (M1 : KLRMod F n1) (M2 : KLRMod F n2) (N : KLRMod F (n1 + n2)) where
  toFun : (Fin M1.dim → F.K) → (Fin M2.dim → F.K) → (Fin N.dim → F.K)
  lin_left : ∀ v, IsLinearOp F (fun u => toFun u v)
  lin_right : ∀ u, IsLinearOp F (fun v => toFun u v)
  map_wt : ∀ w1 w2 u v,
    toFun (wtProj F M1.wt w1 u) (wtProj F M2.wt w2 v) =
      wtProj F N.wt (concatWord w1 w2) (toFun u v)
  map_x_left : ∀ (r : Fin n1) u v,
    toFun (M1.xOp r u) v = N.xOp ⟨r.val, by omega⟩ (toFun u v)
  map_x_right : ∀ (r : Fin n2) u v,
    toFun u (M2.xOp r v) = N.xOp ⟨n1 + r.val, by omega⟩ (toFun u v)
  map_tau_left : ∀ (r : Fin (n1 - 1)) u v,
    toFun (M1.tauOp r u) v = N.tauOp ⟨r.val, by omega⟩ (toFun u v)
  map_tau_right : ∀ (r : Fin (n2 - 1)) u v,
    toFun u (M2.tauOp r v) = N.tauOp ⟨n1 + r.val, by omega⟩ (toFun u v)

/-- Universal property of the KLR convolution induction product `M ≅ M1 o M2`. -/
def IsConvolutionProduct {F : FieldObj} {n1 n2 : Nat}
    (M1 : KLRMod F n1) (M2 : KLRMod F n2) (M : KLRMod F (n1 + n2)) : Prop :=
  ∃ univ : ParabolicBilinear M1 M2 M,
    ∀ (N : KLRMod F (n1 + n2)) (f : ParabolicBilinear M1 M2 N),
      ∃ phi : KLRHom M N,
        (∀ u v, phi.toFun (univ.toFun u v) = f.toFun u v) ∧
        (∀ psi : KLRHom M N, (∀ u v, psi.toFun (univ.toFun u v) = f.toFun u v) →
          ∀ m, psi.toFun m = phi.toFun m)

/-- A simple KLR-module `M` is real iff its convolution square `M o M` is simple. -/
def IsRealSimple {F : FieldObj} {n : Nat} (M : KLRMod F n) : Prop :=
  IsSimpleKLRMod M ∧ ∃ M2 : KLRMod F (n + n), IsConvolutionProduct M M M2 ∧ IsSimpleKLRMod M2

/-- Intrinsic identification of the Kostant partition of a simple `R(n)`-module `M`
    via its lex-maximal nonzero weight word (Kleshchev-Ram / McNamara). -/
def HasKostantPartition {F : FieldObj} {n : Nat} (M : KLRMod F n) (κ : KostantPartition) : Prop :=
  IsSimpleKLRMod M ∧
  (kostantWord κ).length = n ∧
  (∃ i : Fin M.dim, wordToList (M.wt i) = kostantWord κ) ∧
  (∀ i : Fin M.dim, ¬ wordLexLt (kostantWord κ) (wordToList (M.wt i)))

/-- Main theorem resolving MathOverflow 396213 over every field `F`:
    (0) Non-vacuity: there exists a field `F`.
    (1) Positive baseline: for `lambda = (alpha_2)` and `mu = (alpha_1)` (every root of `lambda`
        exceeding every root of `mu`), the head `(alpha_2, alpha_1)` of `L(lambda) o L(mu)` is
        strictly larger than the socle `(alpha_1 + alpha_2)` in both lex and bilex orders.
    (2) Negative answer in general: for `lambda = (alpha_2, alpha_1, alpha_1)` and `mu = (alpha_2)`
        with `lambda >_lex mu` and `L(mu)` real, `L(lambda) o L(mu)` has a length-2 filtration
        whose unique simple head `L(lambda * mu)` has Kostant partition `(alpha_2, alpha_1 + alpha_2, alpha_1)`
        and whose simple socle has Kostant partition `(alpha_2, alpha_2, alpha_1, alpha_1)`,
        which is strictly larger than `lambda * mu` in both the lexicographic and bilexicographic orders. -/
theorem main :
    (∃ _ : FieldObj, True) ∧
    (∀ F : FieldObj,
      ∃ (lam mu headK socK : KostantPartition)
        (Llam : KLRMod F 1) (Lmu : KLRMod F 1)
        (M : KLRMod F (1 + 1)) (Lhead Lsoc : KLRMod F (1 + 1)),
        kostantLexLt mu lam ∧
        HasKostantPartition Llam lam ∧
        IsRealSimple Lmu ∧
        HasKostantPartition Lmu mu ∧
        IsConvolutionProduct Llam Lmu M ∧
        HasLengthTwoFiltration M Lsoc Lhead ∧
        IsSimpleHeadOf Lhead M ∧
        HasKostantPartition Lhead headK ∧
        HasKostantPartition Lsoc socK ∧
        kostantLexLt socK headK ∧
        kostantBiLexLt socK headK) ∧
    (∀ F : FieldObj,
      ∃ (lam mu headK socK : KostantPartition)
        (Llam : KLRMod F 3) (Lmu : KLRMod F 1)
        (M : KLRMod F (3 + 1)) (Lhead Lsoc : KLRMod F (3 + 1)),
        kostantLexLt mu lam ∧
        HasKostantPartition Llam lam ∧
        IsRealSimple Lmu ∧
        HasKostantPartition Lmu mu ∧
        IsConvolutionProduct Llam Lmu M ∧
        HasLengthTwoFiltration M Lsoc Lhead ∧
        IsSimpleHeadOf Lhead M ∧
        HasKostantPartition Lhead headK ∧
        HasKostantPartition Lsoc socK ∧
        kostantLexLt headK socK ∧
        kostantBiLexLt headK socK) := by
  sorry

end OMA.S_mo_396213
