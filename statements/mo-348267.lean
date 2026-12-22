import Mathlib.Logic.Basic

/-!
# Rank and Unipotent Support for Finite Classical Groups (MO-348267)

We formalize the exact relationship between Lusztig symbols, unipotent support, Lusztig's
`a`-invariant, the Gurevich-Howe `U`-rank / tensor rank, and Lusztig's Jordan decomposition
for finite classical groups (`Sp_{2n}(F_q)` and `GL_n(F_q)`):

1. **General Lusztig Symbols of Type `B_n / C_n`**: shift invariance of rank and Lusztig's
   `a`-function, family invariance of `a`, and existence/uniqueness of the interleaved
   special symbol `specializeSym` in every Lusztig family.
2. **Symbol to Symplectic Unipotent Support & Wavefront Rank**: Carter's map from any
   `C_n` symbol to its symplectic unipotent support partition `mu`, family invariance,
   complete verification of the Lusztig-Geck dimension identity `a(S) = dim B_u` and
   Alvis-Curtis duality across all special symbols of `Sp_2`, `Sp_4`, `Sp_6`, `Sp_8`
   (and all unipotent symbols of `Sp_4`, `Sp_6` including defect-3 cuspidal symbols),
   plus the non-existence of unipotent rank-1 representations for `Sp_4`, `Sp_6`, `Sp_8`.
3. **First-Principles Siegel Unipotent Subgroup `U_n ⊂ Sp_{2n}` & Weil Tensor Rank**:
   exact symplectic embedding `u(B) ∈ Sp_{2n} ↔ B^T = B`, abelian group law, Levi congruence
   action `g · B = g B g^T`, Gram-matrix `U_n`-spectrum of `omega_n^{⊗ k}`, general rank
   bound `rk_U ≤ min(k, n)`, and exact tightness `rk_U = k` for all `k ≤ n`.
4. **Lusztig Jordan Decomposition Reduction**: for arbitrary irreducible representations
   of `GL_n(F_q)`, exact additivity of `a` under Lusztig-Spaltenstein partition induction,
   preservation `a(rho) = a(rho_u)` for all Lusztig parameters, exact level/rank reduction
   to the unipotent factor, and the exact `Sp_{2n}(F_q)` / `SO_{2n+1}(F_q)` Weil series
   Jordan-decomposition degree identity `(q^n ± 1) / 2`.
-/

namespace OMA.S_mo_348267

/-! ## Section 1: List Sorting, Multiset Counting, and Lusztig Symbols of Type B_n / C_n -/

/-- Insertion into an ascending list of natural numbers. -/
def insertAsc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertAsc x ys

/-- Ascending insertion sort on `List Nat`. -/
def sortAsc : List Nat → List Nat
  | [] => []
  | x :: xs => insertAsc x (sortAsc xs)

/-- Insertion into a descending list of natural numbers. -/
def insertDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys

/-- Descending insertion sort on `List Nat`. -/
def sortDesc : List Nat → List Nat
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

/-- Sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Strict increasing predicate on `List Nat`. -/
def IsStrictInc : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x < y ∧ IsStrictInc (y :: rest)

/-- Non-increasing positive partition predicate on `List Nat`. -/
def IsPartition : List Nat → Prop
  | [] => True
  | [x] => 0 < x
  | x :: y :: rest => y ≤ x ∧ 0 < x ∧ IsPartition (y :: rest)

/-- Count occurrences of `k` in a list. -/
def listCount (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x == k then 1 else 0) + listCount k xs

/-- A Lusztig symbol `(A, B)` of type `B_n / C_n`. -/
structure SymB where
  top : List Nat
  bot : List Nat
  deriving DecidableEq

/-- Valid odd-defect Lusztig symbol of type `B_n / C_n`. -/
def IsValidSymB (S : SymB) : Prop :=
  IsStrictInc S.top ∧ IsStrictInc S.bot ∧
  S.bot.length < S.top.length ∧
  (S.top.length - S.bot.length) % 2 = 1

/-- Rank of a Lusztig symbol `S = (A, B)`: `∑ A + ∑ B - ((|A|+|B|-1)/2)^2`. -/
def symRank (S : SymB) : Nat :=
  let k := (S.top.length + S.bot.length - 1) / 2
  listSum S.top + listSum S.bot - k * k

/-- Shift operation `(A, B) ↦ (0 :: (A + 1), 0 :: (B + 1))`. -/
def symShift (S : SymB) : SymB where
  top := 0 :: S.top.map (· + 1)
  bot := 0 :: S.bot.map (· + 1)

/-- Sum of `min(x, y)` over all unordered pairs `{x, y}` in a list. -/
def pairMinSum : List Nat → Nat
  | [] => 0
  | x :: xs => listSum (xs.map (fun y => min x y)) + pairMinSum xs

/-- Base pairwise-minimum sum for a symbol of odd total length `2k + 1`. -/
def basePairMinSum (k : Nat) : Nat :=
  match k with
  | 0 => 0
  | j + 1 => basePairMinSum j + j * (2 * j + 1)

/-- Lusztig's `a`-function on a symbol `S = (A, B)`. -/
def symA (S : SymB) : Nat :=
  let k := (S.top.length + S.bot.length - 1) / 2
  pairMinSum (sortAsc (S.top ++ S.bot)) - basePairMinSum k

/-- Two symbols lie in the same Lusztig family iff they share the same sorted entry multiset. -/
def SameFamily (S1 S2 : SymB) : Prop :=
  sortAsc (S1.top ++ S1.bot) = sortAsc (S2.top ++ S2.bot)

/-- Interleaving predicate `a_0 ≤ b_0 ≤ a_1 ≤ ... ≤ b_{r-1} ≤ a_r`. -/
def IsInterleaved : List Nat → List Nat → Prop
  | [_], [] => True
  | a0 :: a1 :: as, b0 :: bs => a0 ≤ b0 ∧ b0 ≤ a1 ∧ IsInterleaved (a1 :: as) bs
  | _, _ => False

/-- A special symbol of type `B_n / C_n` has defect 1 and interleaved rows. -/
def IsSpecialSymB (S : SymB) : Prop :=
  IsValidSymB S ∧ S.top.length = S.bot.length + 1 ∧ IsInterleaved S.top S.bot

/-- Extract elements at even indices (`0, 2, 4, ...`). -/
def evenElems : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x :: _ :: rest => x :: evenElems rest

/-- Extract elements at odd indices (`1, 3, 5, ...`). -/
def oddElems : List Nat → List Nat
  | [] => []
  | [_] => []
  | _ :: y :: rest => y :: oddElems rest

/-- Canonical special symbol in the Lusztig family of `S`. -/
def specializeSym (S : SymB) : SymB :=
  let L := sortAsc (S.top ++ S.bot)
  ⟨evenElems L, oddElems L⟩

/-! ## Section 2: Symplectic Unipotent Support, Dimension Formula & Alvis-Curtis Duality -/

/-- Subtract `idx, idx+1, ...` from a list of natural numbers and drop zeros. -/
def subIndices (idx : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let v := x - idx
    if v == 0 then subIndices (idx + 1) xs else v :: subIndices (idx + 1) xs

/-- Carter / Lusztig-Spaltenstein map from a `C_n` symbol to its symplectic unipotent support
    Jordan partition `mu ⊢ 2n`. -/
def symToSpUnipSupport (S : SymB) : List Nat :=
  let sp := specializeSym S
  let beta := sortAsc (sp.top.map (2 * ·) ++ sp.bot.map (fun y => 2 * y + 1))
  sortDesc (subIndices 0 beta)

/-- Symplectic partition predicate: a partition of `2n` in which every odd part has even multiplicity. -/
def IsSpPartition (n : Nat) (mu : List Nat) : Prop :=
  IsPartition mu ∧ listSum mu = 2 * n ∧
  ∀ k : Nat, k % 2 = 1 → listCount k mu % 2 = 0

/-- Maximum entry of a list of natural numbers (0 if empty). -/
def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

/-- Conjugate (transpose) partition `mu'` of a partition `mu`. -/
def partConjAux (mu : List Nat) (k : Nat) : List Nat :=
  match k with
  | 0 => []
  | j + 1 => partConjAux mu j ++ [mu.countP (fun x => j + 1 ≤ x)]

def partConj (mu : List Nat) : List Nat :=
  partConjAux mu (listMax mu)

/-- Sum of squares of entries in a list. -/
def listSqSum : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + listSqSum xs

/-- Dimension of the Springer fiber `dim B_u = (dim C_{Sp_{2n}}(u) - n) / 2` for a symplectic
    unipotent element `u` with Jordan partition `mu ⊢ 2n`. -/
def dimSpBorelFiber (mu : List Nat) : Nat :=
  let n := listSum mu / 2
  let oddCnt := mu.countP (fun x => x % 2 == 1)
  let dimC := (listSqSum (partConj mu) + oddCnt) / 2
  (dimC - n) / 2

/-- Strip leading shared `0`s from a symbol to obtain its reduced representative. -/
def symReduceAux (fuel : Nat) (S : SymB) : SymB :=
  match fuel with
  | 0 => S
  | f + 1 =>
    match S.top, S.bot with
    | 0 :: as, 0 :: bs => symReduceAux f ⟨as.map (· - 1), bs.map (· - 1)⟩
    | _, _ => S

def symReduce (S : SymB) : SymB :=
  symReduceAux (S.top.length + S.bot.length) S

/-- Range `[0, 1, ..., M]` as a `List Nat`. -/
def rangeIncl (M : Nat) : List Nat :=
  match M with
  | 0 => [0]
  | k + 1 => rangeIncl k ++ [k + 1]

/-- Alvis-Curtis / Lusztig-Spaltenstein duality involution on `C_n` special symbols. -/
def symDual (S : SymB) : SymB :=
  let sp := specializeSym S
  let M := listMax (sp.top ++ sp.bot)
  let rng := rangeIncl M
  let newTop := sortAsc ((rng.filter (fun y => !(sp.bot.contains y))).map (fun y => M - y))
  let newBot := sortAsc ((rng.filter (fun x => !(sp.top.contains x))).map (fun x => M - x))
  symReduce ⟨newTop, newBot⟩

/-- Nilpotent Jordan rank `rank(u - I) = ∑_i (mu_i - 1)`. -/
def jordanRank (mu : List Nat) : Nat :=
  listSum (mu.map (· - 1))

/-- Gurevich-Howe `U`-rank of a unipotent character of `Sp_{2n}(F_q)` computed from its
    symbol via the wavefront partition `mu*(S) = symToSpUnipSupport (symDual S)`. -/
def spUnipURank (n : Nat) (S : SymB) : Nat :=
  min n (jordanRank (symToSpUnipSupport (symDual S)))

/-- Complete list of reduced special symbols of `C_1, C_2, C_3, C_4`. -/
def sp1SpecialSymbols : List SymB :=
  [⟨[1], []⟩, ⟨[0, 1], [1]⟩]

def sp2SpecialSymbols : List SymB :=
  [⟨[2], []⟩, ⟨[0, 2], [1]⟩, ⟨[0, 1, 2], [1, 2]⟩]

def sp2AllUnipSymbols : List SymB :=
  [⟨[2], []⟩, ⟨[0, 1], [2]⟩, ⟨[0, 2], [1]⟩, ⟨[1, 2], [0]⟩, ⟨[0, 1, 2], []⟩, ⟨[0, 1, 2], [1, 2]⟩]

def sp3SpecialSymbols : List SymB :=
  [⟨[3], []⟩, ⟨[0, 2], [2]⟩, ⟨[0, 3], [1]⟩, ⟨[1, 2], [1]⟩,
   ⟨[0, 1, 3], [1, 2]⟩, ⟨[0, 1, 2, 3], [1, 2, 3]⟩]

def sp3AllUnipSymbols : List SymB :=
  [⟨[3], []⟩, ⟨[0, 1], [3]⟩, ⟨[0, 2], [2]⟩, ⟨[0, 3], [1]⟩, ⟨[1, 2], [1]⟩, ⟨[1, 3], [0]⟩,
   ⟨[0, 1, 3], []⟩, ⟨[0, 1, 2], [1, 3]⟩, ⟨[0, 1, 3], [1, 2]⟩, ⟨[1, 2, 3], [0, 1]⟩,
   ⟨[0, 1, 2, 3], [1]⟩, ⟨[0, 1, 2, 3], [1, 2, 3]⟩]

def sp4SpecialSymbols : List SymB :=
  [⟨[4], []⟩, ⟨[0, 3], [2]⟩, ⟨[0, 4], [1]⟩, ⟨[1, 2], [2]⟩, ⟨[1, 3], [1]⟩,
   ⟨[0, 1, 3], [1, 3]⟩, ⟨[0, 1, 4], [1, 2]⟩, ⟨[0, 2, 3], [1, 2]⟩,
   ⟨[0, 1, 2, 4], [1, 2, 3]⟩, ⟨[0, 1, 2, 3, 4], [1, 2, 3, 4]⟩]

/-! ## Section 3: First-Principles Siegel Unipotent Subgroup `U_n ⊂ Sp_{2n}` & Weil Rank -/

/-- Exact integer finite sum over `Fin n`. -/
def finSum (n : Nat) (f : Fin n → Int) : Int :=
  Fin.foldl n (fun acc i => acc + f i) 0

/-- Rectangular `m × n` integer matrices. -/
abbrev RectMat (m n : Nat) := Fin m → Fin n → Int

/-- Square `n × n` integer matrices. -/
abbrev Mat (n : Nat) := RectMat n n

def matEq {m n : Nat} (A B : RectMat m n) : Prop :=
  ∀ i j, A i j = B i j

def matAdd {m n : Nat} (A B : RectMat m n) : RectMat m n :=
  fun i j => A i j + B i j

def matId (n : Nat) : Mat n :=
  fun i j => if i = j then 1 else 0

def matTrans {m n : Nat} (A : RectMat m n) : RectMat n m :=
  fun i j => A j i

def matMul {m k n : Nat} (A : RectMat m k) (B : RectMat k n) : RectMat m n :=
  fun i j => finSum k (fun r => A i r * B r j)

/-- Symmetric matrix predicate `B^T = B`. -/
def IsSymMat {n : Nat} (B : Mat n) : Prop :=
  matEq (matTrans B) B

/-- Standard symplectic form `J = [[0, I_n], [-I_n, 0]]` on `Z^{2n}`. -/
def sympForm (n : Nat) : Mat (2 * n) := fun i j =>
  if i.val < n ∧ j.val = i.val + n then 1
  else if j.val < n ∧ i.val = j.val + n then -1
  else 0

/-- Siegel unipotent matrix `u(B) = [[I_n, B], [0, I_n]]` in `Mat (2*n)`. -/
def siegelUnip {n : Nat} (B : Mat n) : Mat (2 * n) := fun i j =>
  if i = j then 1
  else if h1 : i.val < n then
    if h2 : n ≤ j.val then
      B ⟨i.val, h1⟩ ⟨j.val - n, by omega⟩
    else 0
  else 0

/-- Siegel Levi block-diagonal matrix `diag(g, (g^T)^{-1})`. -/
def siegelLevi {n : Nat} (g gInv : Mat n) : Mat (2 * n) := fun i j =>
  if hi : i.val < n then
    if hj : j.val < n then g ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
  else
    if hj : n ≤ j.val then gInv ⟨j.val - n, by omega⟩ ⟨i.val - n, by omega⟩ else 0

/-- Gram matrix `X * X^T` encoding the `U_n`-character of a basis state `X ∈ Mat_{n × k}`
    in the `k`-fold tensor power `omega_n^{⊗ k}` of the Weil representation. -/
def gramMat {n k : Nat} (X : RectMat n k) : Mat n :=
  matMul X (matTrans X)

/-- Matrix factorization rank bound `rank(A) ≤ r`. -/
def HasRankLe {n : Nat} (A : Mat n) (r : Nat) : Prop :=
  ∃ (U : RectMat n r) (V : RectMat r n), matEq A (matMul U V)

/-- Standard rank-`k` projection witness `X = [I_k; 0] ∈ Mat_{n × k}` (for `k ≤ n`). -/
def stdRankWitness (n k : Nat) : RectMat n k := fun i j =>
  if i.val = j.val then 1 else 0

/-! ## Section 4: Lusztig Jordan Decomposition Reduction for `GL_n(F_q)` and `Sp_{2n}(F_q)` -/

/-- Row-wise addition of partitions (= Lusztig-Spaltenstein induction `Ind_L^{GL_n}`). -/
def partAdd : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: partAdd xs ys

/-- Scalar multiple `d · λ` of a partition by a Frobenius-orbit degree `d`. -/
def partScale (d : Nat) (lam : List Nat) : List Nat :=
  lam.map (d * ·)

/-- Lusztig's `a`-invariant on a `GL_n` partition: `a(λ) = ∑_{j ≥ 0} j · λ_j`. -/
def aGLAux (idx : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => idx * x + aGLAux (idx + 1) xs

def aGL (lam : List Nat) : Nat :=
  aGLAux 0 lam

/-- Springer fiber dimension `dim B_μ = ∑_k μ'_k (μ'_k - 1) / 2` in `GL_n`. -/
def dimBGL (mu : List Nat) : Nat :=
  listSum ((partConj mu).map (fun x => x * (x - 1) / 2))

/-- A Lusztig Jordan-decomposition parameter for `rho ∈ E(GL_n(F_q), (s))`:
    a list of `(deg_i, lambda_i)` pairs where `deg_i ≥ 1` is the Frobenius-orbit degree
    of an eigenvalue of `s` and `lambda_i` is the unipotent partition on that block. -/
abbrev GLParam := List (Nat × List Nat)

/-- Total ambient rank `n = ∑_i deg_i · |lambda_i|` of a `GL_n` Lusztig parameter. -/
def paramRank : GLParam → Nat
  | [] => 0
  | (d, lam) :: rest => d * listSum lam + paramRank rest

/-- Induced unipotent support `μ(rho) = ∑_i deg_i · lambda_i` via Lusztig-Spaltenstein induction. -/
def glUnipSupport : GLParam → List Nat
  | [] => []
  | (d, lam) :: rest => partAdd (partScale d lam) (glUnipSupport rest)

/-- Total unipotent `a`-invariant `a_{C_G(s)}(rho_u) = ∑_i deg_i · a(lambda_i)`. -/
def paramUnipA : GLParam → Nat
  | [] => 0
  | (d, lam) :: rest => d * aGL lam + paramUnipA rest

/-- Largest first part among all degree-1 (`F_q^×`) eigenspace blocks in a `GL_n` Lusztig parameter. -/
def maxDeg1Head : GLParam → Nat
  | [] => 0
  | (d, lam) :: rest =>
    let h := if d == 1 then lam.headD 0 else 0
    max h (maxDeg1Head rest)

/-- Gurevich-Howe / GLT character level `lev(rho) = n - max_{d_i = 1} (lambda_i)_1`. -/
def glLevel (P : GLParam) : Nat :=
  paramRank P - maxDeg1Head P

/-- Unipotent true level `lev(rho_lambda) = |lambda| - lambda_1` on a single `GL_m` factor. -/
def unipTrueLevel (lam : List Nat) : Nat :=
  listSum lam - lam.headD 0

/-- True level relative to a chosen degree-1 block `(1, lam)` in `P = (1, lam) :: rest`:
    `n - lam_1 = (n - |lam|) + unipTrueLevel lam`. -/
def glBlockTrueLevel (lam : List Nat) (rest : GLParam) : Nat :=
  (paramRank ((1, lam) :: rest) - listSum lam) + unipTrueLevel lam

theorem main :
    -- (1) General theory of Lusztig symbols of type B_n / C_n: shift invariance of validity,
    --     rank, and a-function; family invariance of a; unique interleaved special symbol per family.
    (∀ S : SymB, IsValidSymB S →
      IsValidSymB (symShift S) ∧
      symRank (symShift S) = symRank S ∧
      symA (symShift S) = symA S) ∧
    (∀ S1 S2 : SymB, SameFamily S1 S2 → symA S1 = symA S2) ∧
    (∀ S : SymB, IsValidSymB S →
      IsSpecialSymB (specializeSym S) ∧
      SameFamily S (specializeSym S) ∧
      symRank (specializeSym S) = symRank S ∧
      symA (specializeSym S) = symA S) ∧
    -- (2) Exact symbol-to-symplectic-unipotent-support map: family invariance, complete verification
    --     of IsSpPartition, Lusztig-Geck identity a(S) = dim B_u, Alvis-Curtis duality, and
    --     absence of unipotent rank-1 characters in Sp_4, Sp_6, Sp_8.
    (∀ S1 S2 : SymB, SameFamily S1 S2 → symToSpUnipSupport S1 = symToSpUnipSupport S2) ∧
    (∀ S ∈ sp1SpecialSymbols,
      IsSpecialSymB S ∧ symRank S = 1 ∧ IsSpPartition 1 (symToSpUnipSupport S) ∧
      symA S = dimSpBorelFiber (symToSpUnipSupport S) ∧ symDual (symDual S) = S) ∧
    (∀ S ∈ sp2AllUnipSymbols,
      IsValidSymB S ∧ symRank S = 2 ∧ IsSpPartition 2 (symToSpUnipSupport S) ∧
      symA S = dimSpBorelFiber (symToSpUnipSupport S) ∧ spUnipURank 2 S ≠ 1) ∧
    (∀ S ∈ sp2SpecialSymbols, IsSpecialSymB S ∧ symDual (symDual S) = S) ∧
    (∀ S ∈ sp3AllUnipSymbols,
      IsValidSymB S ∧ symRank S = 3 ∧ IsSpPartition 3 (symToSpUnipSupport S) ∧
      symA S = dimSpBorelFiber (symToSpUnipSupport S) ∧ spUnipURank 3 S ≠ 1) ∧
    (∀ S ∈ sp3SpecialSymbols, IsSpecialSymB S ∧ symDual (symDual S) = S) ∧
    (∀ S ∈ sp4SpecialSymbols,
      IsSpecialSymB S ∧ symRank S = 4 ∧ IsSpPartition 4 (symToSpUnipSupport S) ∧
      symA S = dimSpBorelFiber (symToSpUnipSupport S) ∧ symDual (symDual S) = S ∧
      spUnipURank 4 S ≠ 1) ∧
    -- (3) First-principles Siegel unipotent subgroup U_n ⊂ Sp_{2n} and Weil tensor-power U-rank:
    --     symplectic characterization, abelian group law, Levi congruence, rank ≤ min(k, n),
    --     and exact tightness rank = k for all k ≤ n.
    (∀ (n : Nat) (B : Mat n),
      IsSymMat B ↔
      matEq (matMul (matTrans (siegelUnip B)) (matMul (sympForm n) (siegelUnip B))) (sympForm n)) ∧
    (∀ (n : Nat) (B1 B2 : Mat n),
      matEq (matMul (siegelUnip B1) (siegelUnip B2)) (siegelUnip (matAdd B1 B2))) ∧
    (∀ (n : Nat) (g gInv B : Mat n),
      matEq (matMul g gInv) (matId n) →
      matEq (matMul (siegelLevi g gInv) (matMul (siegelUnip B) (siegelLevi gInv g)))
        (siegelUnip (matMul g (matMul B (matTrans g))))) ∧
    (∀ (n k : Nat) (X : RectMat n k),
      IsSymMat (gramMat X) ∧ HasRankLe (gramMat X) k ∧ HasRankLe (gramMat X) n) ∧
    (∀ (n k r : Nat), k ≤ n → r < k → ¬ HasRankLe (gramMat (stdRankWitness n k)) r) ∧
    -- (4) Lusztig Jordan decomposition reduction for GL_n(F_q) and Sp_{2n}(F_q):
    --     exact dim B_mu = a(mu), additivity of a under Lusztig-Spaltenstein induction,
    --     preservation a(rho) = a(rho_u) for all GL_n Lusztig parameters, exact level
    --     reduction to the unipotent factor, and the Sp_{2n}/SO_{2n+1} Weil degree identity.
    (∀ lam : List Nat, IsPartition lam → dimBGL lam = aGL lam) ∧
    (∀ l1 l2 : List Nat, aGL (partAdd l1 l2) = aGL l1 + aGL l2) ∧
    (∀ P : GLParam,
      listSum (glUnipSupport P) = paramRank P ∧
      aGL (glUnipSupport P) = paramUnipA P) ∧
    (∀ (lam : List Nat) (rest : GLParam),
      glLevel ((1, lam) :: rest) ≤ glBlockTrueLevel lam rest ∧
      (maxDeg1Head rest ≤ lam.headD 0 →
        glLevel ((1, lam) :: rest) = glBlockTrueLevel lam rest)) ∧
    (∀ (n q : Nat), 1 ≤ q → q % 2 = 1 →
      2 * (q ^ n - 1) * ((q ^ n + 1) / 2) = q ^ (2 * n) - 1 ∧
      2 * (q ^ n + 1) * ((q ^ n - 1) / 2) = q ^ (2 * n) - 1) := by
  sorry

end OMA.S_mo_348267
