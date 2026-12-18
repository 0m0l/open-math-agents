import Mathlib.Logic.Equiv.Defs

/-!
# Problem mo-496623: Bigraded Cyclic Homology of Q[x, y]/(x^2)

Let `A = Q[x, y] / (x^2)` be the commutative graded `Q`-algebra with `deg(x) = 1`
and `deg(y) = 2`. In each internal degree `w : Nat`, `A` is 1-dimensional,
spanned by the unique monomial `m_w` (`m_{2d} = y^d`, `m_{2d+1} = x y^d`), with
multiplication `m_a * m_b = 0` when `a` and `b` are both odd and `m_a * m_b = m_{a+b}`
otherwise.

The bigraded Hochschild chain space `C_q(A)^{(n)} = (A^{\otimes (q+1)})^{(n)}`
in homological degree `q` and internal degree `n` has basis indexed by
`(q + 1)`-tuples of monomial weights summing to `n`. Connes's cyclic complex
`C_q^lambda(A)^{(n)} = C_q(A)^{(n)} / im(1 - t_q)` carries the Hochschild
boundary `b` and computes the bigraded cyclic homology `HC_q^{(n)}(A)`.

This statement formalizes the complete computation of `HC_q^{(n)}(A)` together
with explicit representative chains:
1. `HC_q^{(n)}(A)` is 1-dimensional precisely on the locus
     `(n = 0 ∧ q % 2 = 0) ∨ (n > 0 ∧ n % 2 = 0 ∧ q = 0) ∨ (n % 2 = 1 ∧ q < n)`,
   spanned by the explicit cyclic cycle `repCycle q n`:
   - `1^{\otimes (q+1)}` when `n = 0` and `q` is even;
   - `y^k` when `n = 2k > 0` and `q = 0`;
   - `m_{n-q} \otimes x^{\otimes q}` when `n` is odd and `q < n`.
2. Outside this locus, `HC_q^{(n)}(A) = 0`: every cyclic cycle is a cyclic boundary.
3. Non-degenerate positive and negative witness instances are bound into `main`.
-/

namespace OMA.S_mo_496623

/-- Alternating sign `(-1)^k : Rat`. -/
def sign (k : Nat) : Rat :=
  if k % 2 = 0 then 1 else -1

/-- Monomial multiplication coefficient in `A = Q[x, y]/(x^2)`:
`m_a * m_b = mulMono a b * m_{a + b}`. -/
def mulMono (a b : Nat) : Rat :=
  if a % 2 = 1 ∧ b % 2 = 1 then 0 else 1

/-- Sum of entries of a function `Fin m → Nat`. -/
def sumFin : ∀ {m : Nat}, (Fin m → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => sumFin (fun i : Fin m => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩

/-- A basis element of `C_q(A)^{(n)}`: a `(q + 1)`-tuple of weights summing to `n`. -/
abbrev Tuple (q n : Nat) : Type :=
  { f : Fin (q + 1) → Nat // sumFin f = n }

/-- Decidable equality for `Fin m → Nat`. -/
def decEqFinFun : ∀ {m : Nat} (f g : Fin m → Nat), Decidable (f = g)
  | 0, _, _ => isTrue (funext fun i => Fin.elim0 i)
  | m + 1, f, g =>
    match decEq (f ⟨m, Nat.lt_succ_self m⟩) (g ⟨m, Nat.lt_succ_self m⟩) with
    | isFalse h => isFalse fun heq => h (congrFun heq ⟨m, Nat.lt_succ_self m⟩)
    | isTrue hm =>
      match decEqFinFun (fun i : Fin m => f i.castSucc) (fun i : Fin m => g i.castSucc) with
      | isFalse h => isFalse fun heq => h (funext fun i => congrFun heq i.castSucc)
      | isTrue hprev =>
        isTrue (funext fun i =>
          if hi : i.val < m then
            congrFun hprev ⟨i.val, hi⟩
          else
            have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.val = m by have := i.isLt; omega)
            heq ▸ hm)

instance instDecidableEqTuple (q n : Nat) : DecidableEq (Tuple q n) := fun a b =>
  match decEqFinFun a.1 b.1 with
  | isTrue h => isTrue (Subtype.ext h)
  | isFalse h => isFalse fun heq => h (congrArg Subtype.val heq)

/-- Append a final entry `k` to a function `Fin m → Nat`. -/
def snocFin {m : Nat} (f : Fin m → Nat) (k : Nat) : Fin (m + 1) → Nat :=
  fun i => if h : i.val < m then f ⟨i.val, h⟩ else k

/-- Exhaustive duplicate-free enumeration of all `f : Fin m → Nat` with `sumFin f = n`. -/
def allFinTuples : (m n : Nat) → List { f : Fin m → Nat // sumFin f = n }
  | 0, 0 => [⟨Fin.elim0, rfl⟩]
  | 0, _ + 1 => []
  | m + 1, n =>
    (List.range (n + 1)).flatMap fun k =>
      if hk : k ≤ n then
        (allFinTuples m (n - k)).map fun p =>
          ⟨snocFin p.1 k, by
            have hsnoc : sumFin (snocFin p.1 k) = sumFin p.1 + k := by
              change sumFin (fun i : Fin m => snocFin p.1 k i.castSucc) +
                  snocFin p.1 k ⟨m, Nat.lt_succ_self m⟩ = sumFin p.1 + k
              have h1 : (fun i : Fin m => snocFin p.1 k i.castSucc) = p.1 := by
                funext i
                simp [snocFin, Fin.castSucc, i.isLt]
              have h2 : snocFin p.1 k ⟨m, Nat.lt_succ_self m⟩ = k := by
                simp [snocFin]
              rw [h1, h2]
            rw [hsnoc, p.2]
            omega⟩
      else
        []

/-- Exhaustive list of all basis tuples of `C_q(A)^{(n)}`. -/
def allTuples (q n : Nat) : List (Tuple q n) :=
  allFinTuples (q + 1) n

/-- Bigraded Hochschild chain space `C_q(A)^{(n)} = (A^{\otimes (q+1)})^{(n)}`. -/
abbrev Chain (q n : Nat) : Type := Tuple q n → Rat

/-- Zero chain. -/
def chainZero {q n : Nat} : Chain q n := fun _ => 0

/-- Chain addition. -/
def chainAdd {q n : Nat} (c1 c2 : Chain q n) : Chain q n := fun t => c1 t + c2 t

/-- Chain subtraction. -/
def chainSub {q n : Nat} (c1 c2 : Chain q n) : Chain q n := fun t => c1 t - c2 t

/-- Scalar multiplication on chains. -/
def chainSmul {q n : Nat} (α : Rat) (c : Chain q n) : Chain q n := fun t => α * c t

/-- Basis delta chain at tuple `t`. -/
def delta {q n : Nat} (t : Tuple q n) : Chain q n :=
  fun u => if u = t then 1 else 0

/-- Linear extension of a map on basis tuples to all chains `Chain q n`. -/
def linExt {q q' n : Nat} (f : Tuple q n → Chain q' n) (c : Chain q n) : Chain q' n :=
  fun u => (allTuples q n).foldl (fun acc t => acc + c t * f t u) 0

/-- Sum of `Fin m` terms in `Chain q n`. -/
def sumChainFin {q n : Nat} : ∀ {m : Nat}, (Fin m → Chain q n) → Chain q n
  | 0, _ => chainZero
  | m + 1, g => chainAdd (sumChainFin (fun i : Fin m => g i.castSucc)) (g ⟨m, Nat.lt_succ_self m⟩)

/-- Inner face map `d_i` (`0 ≤ i ≤ q`) merging slots `i` and `i + 1`. -/
def faceFun {q : Nat} (i : Fin (q + 1)) (f : Fin (q + 2) → Nat) : Fin (q + 1) → Nat :=
  fun j =>
    if h1 : j.val < i.val then
      f ⟨j.val, by omega⟩
    else if h2 : j.val = i.val then
      f ⟨i.val, by omega⟩ + f ⟨i.val + 1, by omega⟩
    else
      f ⟨j.val + 1, by omega⟩

/-- Inner face map on `Tuple (q + 1) n → Tuple q n`. -/
def faceTuple {q n : Nat} (i : Fin (q + 1)) (t : Tuple (q + 1) n) : Tuple q n :=
  ⟨faceFun i t.1, by
    have haux : ∀ (m : Nat) (f : Fin (m + 1) → Nat) (k : Nat) (hk : k < m),
        sumFin (fun j : Fin m =>
          if h1 : j.val < k then f ⟨j.val, by omega⟩
          else if h2 : j.val = k then f ⟨k, by omega⟩ + f ⟨k + 1, by omega⟩
          else f ⟨j.val + 1, by omega⟩) = sumFin f := by
      intro m
      induction m with
      | zero => intro _ _ hk; exact absurd hk (Nat.not_lt_zero _)
      | succ m ih =>
        intro f k hk
        change sumFin (fun j : Fin m =>
            if h1 : j.castSucc.val < k then f ⟨j.castSucc.val, by omega⟩
            else if h2 : j.castSucc.val = k then f ⟨k, by omega⟩ + f ⟨k + 1, by omega⟩
            else f ⟨j.castSucc.val + 1, by omega⟩) +
          (if h1 : m < k then f ⟨m, by omega⟩
           else if h2 : m = k then f ⟨k, by omega⟩ + f ⟨k + 1, by omega⟩
           else f ⟨m + 1, by omega⟩) =
          sumFin (fun j : Fin (m + 1) => f j.castSucc) + f ⟨m + 1, by omega⟩
        by_cases hlast : k = m
        · subst hlast
          have hprev :
              (fun j : Fin k =>
                if h1 : j.castSucc.val < k then f ⟨j.castSucc.val, by omega⟩
                else if h2 : j.castSucc.val = k then f ⟨k, by omega⟩ + f ⟨k + 1, by omega⟩
                else f ⟨j.castSucc.val + 1, by omega⟩) =
              (fun j : Fin k => f j.castSucc.castSucc) := by
            funext j
            have hj : j.val < k := j.isLt
            simp [hj]; rfl
          have hcur :
              (if h1 : k < k then f ⟨k, by omega⟩
               else if h2 : k = k then f ⟨k, by omega⟩ + f ⟨k + 1, by omega⟩
               else f ⟨k + 1, by omega⟩) = f ⟨k, by omega⟩ + f ⟨k + 1, by omega⟩ := by simp
          rw [hprev, hcur]
          change sumFin (fun j : Fin k => f j.castSucc.castSucc) +
              (f ⟨k, by omega⟩ + f ⟨k + 1, by omega⟩) =
            (sumFin (fun j : Fin k => f j.castSucc.castSucc) + f ⟨k, by omega⟩) +
              f ⟨k + 1, by omega⟩
          omega
        · have hkm : k < m := by omega
          have ih' := ih (fun j : Fin (m + 1) => f j.castSucc) k hkm
          have hcur :
              (if h1 : m < k then f ⟨m, by omega⟩
               else if h2 : m = k then f ⟨k, by omega⟩ + f ⟨k + 1, by omega⟩
               else f ⟨m + 1, by omega⟩) = f ⟨m + 1, by omega⟩ := by
            have h1 : ¬ m < k := by omega
            have h2 : m ≠ k := by omega
            simp [h1, h2]
          rw [hcur]
          have hprev :
              (fun j : Fin m =>
                if h1 : j.castSucc.val < k then f ⟨j.castSucc.val, by omega⟩
                else if h2 : j.castSucc.val = k then f ⟨k, by omega⟩ + f ⟨k + 1, by omega⟩
                else f ⟨j.castSucc.val + 1, by omega⟩) =
              (fun j : Fin m =>
                if h1 : j.val < k then (fun r : Fin (m + 1) => f r.castSucc) ⟨j.val, by omega⟩
                else if h2 : j.val = k then
                  (fun r : Fin (m + 1) => f r.castSucc) ⟨k, by omega⟩ +
                  (fun r : Fin (m + 1) => f r.castSucc) ⟨k + 1, by omega⟩
                else (fun r : Fin (m + 1) => f r.castSucc) ⟨j.val + 1, by omega⟩) := rfl
          rw [hprev, ih']
    exact (haux (q + 1) t.1 i.val i.isLt).trans t.2⟩

/-- Wraparound last face `d_{q+1}` multiplying slot `q + 1` into slot `0`. -/
def faceLastFun {q : Nat} (f : Fin (q + 2) → Nat) : Fin (q + 1) → Nat :=
  fun j =>
    if h0 : j.val = 0 then
      f ⟨q + 1, by omega⟩ + f ⟨0, by omega⟩
    else
      f ⟨j.val, by omega⟩

/-- Wraparound last face on `Tuple (q + 1) n → Tuple q n`. -/
def faceLastTuple {q n : Nat} (t : Tuple (q + 1) n) : Tuple q n :=
  ⟨faceLastFun t.1, by
    have hadd : ∀ (m : Nat) (f : Fin (m + 1) → Nat) (c : Nat),
        sumFin (fun j : Fin (m + 1) => if j.val = 0 then c + f ⟨0, by omega⟩ else f j) =
        c + sumFin f := by
      intro m
      induction m with
      | zero =>
        intro f c
        simp [sumFin]
      | succ m ih =>
        intro f c
        change sumFin (fun j : Fin (m + 1) =>
            if j.castSucc.val = 0 then c + f ⟨0, by omega⟩ else f j.castSucc) +
          (if m + 1 = 0 then c + f ⟨0, by omega⟩ else f ⟨m + 1, by omega⟩) =
          c + (sumFin (fun j : Fin (m + 1) => f j.castSucc) + f ⟨m + 1, by omega⟩)
        have hne : ¬ (m + 1 = 0) := Nat.succ_ne_zero m
        simp only [hne, ↓reduceIte]
        have hprev :
            (fun j : Fin (m + 1) =>
              if j.castSucc.val = 0 then c + f ⟨0, by omega⟩ else f j.castSucc) =
            (fun j : Fin (m + 1) =>
              if j.val = 0 then c + (fun r : Fin (m + 1) => f r.castSucc) ⟨0, by omega⟩
              else (fun r : Fin (m + 1) => f r.castSucc) j) := by
          funext j; rfl
        rw [hprev, ih (fun r : Fin (m + 1) => f r.castSucc) c]
        omega
    have h1 :
        faceLastFun t.1 =
        (fun j : Fin (q + 1) =>
          if j.val = 0 then t.1 ⟨q + 1, by omega⟩ + (fun r : Fin (q + 1) => t.1 r.castSucc) ⟨0, by omega⟩
          else (fun r : Fin (q + 1) => t.1 r.castSucc) j) := by
      funext j
      unfold faceLastFun
      by_cases hj : j.val = 0 <;> (simp [hj]; try rfl)
    rw [h1, hadd q (fun r : Fin (q + 1) => t.1 r.castSucc) (t.1 ⟨q + 1, by omega⟩)]
    have ht : sumFin (fun r : Fin (q + 1) => t.1 r.castSucc) + t.1 ⟨q + 1, by omega⟩ = n := t.2
    omega⟩

/-- Hochschild boundary `b` on a basis tuple `t : Tuple (q + 1) n`. -/
def bBasis {q n : Nat} (t : Tuple (q + 1) n) : Chain q n :=
  chainAdd
    (sumChainFin fun i : Fin (q + 1) =>
      chainSmul (sign i.val * mulMono (t.1 ⟨i.val, by omega⟩) (t.1 ⟨i.val + 1, by omega⟩))
        (delta (faceTuple i t)))
    (chainSmul (sign (q + 1) * mulMono (t.1 ⟨q + 1, by omega⟩) (t.1 ⟨0, by omega⟩))
      (delta (faceLastTuple t)))

/-- Hochschild boundary `b : Chain (q + 1) n → Chain q n`. -/
def b {q n : Nat} (c : Chain (q + 1) n) : Chain q n :=
  linExt bBasis c

/-- Cyclic rotation of a tuple: `(a_0, ..., a_q) ↦ (a_q, a_0, ..., a_{q-1})`. -/
def cycFun {q : Nat} (f : Fin (q + 1) → Nat) : Fin (q + 1) → Nat :=
  fun j =>
    if h0 : j.val = 0 then
      f ⟨q, by omega⟩
    else
      f ⟨j.val - 1, by omega⟩

/-- Cyclic rotation on `Tuple q n`. -/
def cycTuple {q n : Nat} (t : Tuple q n) : Tuple q n :=
  ⟨cycFun t.1, by
    have hcons : ∀ (m : Nat) (c : Nat) (g : Fin m → Nat),
        sumFin (fun j : Fin (m + 1) => if h : j.val = 0 then c else g ⟨j.val - 1, by omega⟩) =
        c + sumFin g := by
      intro m
      induction m with
      | zero =>
        intro c g
        simp [sumFin]
      | succ m ih =>
        intro c g
        change sumFin (fun i : Fin (m + 1) =>
            if h : i.castSucc.val = 0 then c else g ⟨i.castSucc.val - 1, by omega⟩) +
          (if h : m + 1 = 0 then c else g ⟨m + 1 - 1, by omega⟩) =
          c + (sumFin (fun r : Fin m => g r.castSucc) + g ⟨m, by omega⟩)
        have hne : ¬ (m + 1 = 0) := Nat.succ_ne_zero m
        simp only [hne, ↓reduceDIte, Nat.add_sub_cancel]
        have hprev :
            (fun i : Fin (m + 1) =>
              if h : i.castSucc.val = 0 then c else g ⟨i.castSucc.val - 1, by omega⟩) =
            (fun i : Fin (m + 1) =>
              if h : i.val = 0 then c else (fun r : Fin m => g r.castSucc) ⟨i.val - 1, by omega⟩) := by
          funext i
          by_cases hi : i.val = 0 <;> simp [hi, Fin.castSucc]
        rw [hprev, ih c (fun r : Fin m => g r.castSucc)]
        omega
    have h1 :
        cycFun t.1 =
        (fun j : Fin (q + 1) =>
          if h : j.val = 0 then t.1 ⟨q, by omega⟩
          else (fun r : Fin q => t.1 r.castSucc) ⟨j.val - 1, by omega⟩) := by
      funext j
      unfold cycFun
      by_cases hj : j.val = 0 <;> (simp [hj]; try rfl)
    rw [h1, hcons q (t.1 ⟨q, by omega⟩) (fun r : Fin q => t.1 r.castSucc)]
    have ht : sumFin (fun r : Fin q => t.1 r.castSucc) + t.1 ⟨q, by omega⟩ = n := t.2
    omega⟩

/-- Connes's cyclic operator `t_q : Chain q n → Chain q n`:
`t_q(a_0, ..., a_q) = (-1)^q (a_q, a_0, ..., a_{q-1})`. -/
def cycOp {q n : Nat} (c : Chain q n) : Chain q n :=
  linExt (fun t => chainSmul (sign q) (delta (cycTuple t))) c

/-- A chain `c : Chain q n` is a cyclic cycle in Connes's complex `C_q^lambda(A)^{(n)}`
if `b c ∈ im(1 - t_{q-1})` (automatic when `q = 0`). -/
def IsCyclicCycle : ∀ (q n : Nat), Chain q n → Prop
  | 0, _, _ => True
  | q + 1, n, c => ∃ u : Chain q n, b c = chainSub u (cycOp u)

/-- A chain `c : Chain q n` is a cyclic boundary in Connes's complex `C_q^lambda(A)^{(n)}`
if `c ∈ im(b) + im(1 - t_q)`. -/
def IsCyclicBoundary (q n : Nat) (c : Chain q n) : Prop :=
  ∃ (v : Chain (q + 1) n) (w : Chain q n), c = chainAdd (b v) (chainSub w (cycOp w))

/-- Exact bigraded support of `HC_q^{(n)}(A)`. -/
def IsNonzero (q n : Nat) : Prop :=
  (n = 0 ∧ q % 2 = 0) ∨ (n > 0 ∧ n % 2 = 0 ∧ q = 0) ∨ (n % 2 = 1 ∧ q < n)

/-- Tuple `(a, 1, ..., 1)` of length `q + 1` and total weight `a + q`. -/
def repFun (q a : Nat) : Fin (q + 1) → Nat :=
  fun j => if j.val = 0 then a else 1

/-- Constant zero tuple `(0, ..., 0)` of length `q + 1` and weight `0`. -/
def zeroTuple (q : Nat) : Tuple q 0 :=
  ⟨fun _ => 0, by
    induction q with
    | zero => rfl
    | succ k ih =>
      change sumFin (fun _ : Fin (k + 1) => 0) + 0 = 0
      omega⟩

/-- Explicit representative cyclic cycle `repCycle q n : Chain q n`:
- `1^{\otimes (q+1)}` when `n = 0` and `q` is even;
- `y^k` when `n = 2k > 0` and `q = 0`;
- `m_{n-q} \otimes x^{\otimes q}` when `n` is odd and `q < n`;
- `0` outside `IsNonzero q n`. -/
def repCycle (q n : Nat) : Chain q n :=
  if h0 : n = 0 then
    if q % 2 = 0 then h0 ▸ delta (zeroTuple q) else chainZero
  else if hq : q = 0 then
    hq ▸ delta ⟨repFun 0 n, by simp [sumFin, repFun]⟩
  else if hodd : n % 2 = 1 ∧ q < n then
    delta ⟨repFun q (n - q), by
      have hsum : ∀ (k a : Nat), sumFin (repFun k a) = a + k := by
        intro k
        induction k with
        | zero => intro a; simp [sumFin, repFun]
        | succ k ih =>
          intro a
          change sumFin (fun i : Fin (k + 1) => repFun (k + 1) a i.castSucc) +
            repFun (k + 1) a ⟨k + 1, by omega⟩ = a + (k + 1)
          have hcur : repFun (k + 1) a ⟨k + 1, by omega⟩ = 1 := by simp [repFun]
          have hprev : (fun i : Fin (k + 1) => repFun (k + 1) a i.castSucc) = repFun k a := by
            funext i; rfl
          rw [hcur, hprev, ih a]
          omega
      rw [hsum q (n - q)]
      omega⟩
  else
    chainZero

/-- Complete characterization of `HC_q^{(n)}(A)` for `A = Q[x, y]/(x^2)` with
`deg(x) = 1`, `deg(y) = 2`, together with explicit representative cycles and
non-degenerate positive and negative witness instances. -/
theorem main :
    (∀ q n : Nat,
      (IsNonzero q n →
        IsCyclicCycle q n (repCycle q n) ∧
        ¬ IsCyclicBoundary q n (repCycle q n) ∧
        ∀ c : Chain q n, IsCyclicCycle q n c →
          ∃ α : Rat,
            IsCyclicBoundary q n (chainSub c (chainSmul α (repCycle q n))) ∧
            ∀ β : Rat,
              IsCyclicBoundary q n (chainSub c (chainSmul β (repCycle q n))) → β = α) ∧
      (¬ IsNonzero q n →
        ∀ c : Chain q n, IsCyclicCycle q n c → IsCyclicBoundary q n c)) ∧
    -- Positive witnesses: nonzero homology classes
    (IsCyclicCycle 0 2 (repCycle 0 2) ∧ ¬ IsCyclicBoundary 0 2 (repCycle 0 2)) ∧
    (IsCyclicCycle 1 3 (repCycle 1 3) ∧ ¬ IsCyclicBoundary 1 3 (repCycle 1 3)) ∧
    (IsCyclicCycle 2 3 (repCycle 2 3) ∧ ¬ IsCyclicBoundary 2 3 (repCycle 2 3)) ∧
    -- Negative witnesses: vanishing homology groups
    (∀ c : Chain 1 2, IsCyclicCycle 1 2 c → IsCyclicBoundary 1 2 c) ∧
    (∀ c : Chain 3 3, IsCyclicCycle 3 3 c → IsCyclicBoundary 3 3 c) ∧
    (∀ c : Chain 1 0, IsCyclicCycle 1 0 c → IsCyclicBoundary 1 0 c) := by
  sorry

end OMA.S_mo_496623
