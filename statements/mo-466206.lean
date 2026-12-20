import Mathlib.Init

namespace OMA.S_mo_466206

/-- The cyclotomic ring Z[zeta_8] with q = zeta_8, q^4 = -1, and t = q^2 = i. -/
structure Cyc8 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq

def cycZero : Cyc8 := ⟨0, 0, 0, 0⟩
def cycOne : Cyc8 := ⟨1, 0, 0, 0⟩
def cycQ : Cyc8 := ⟨0, 1, 0, 0⟩
def cycQInv : Cyc8 := ⟨0, 0, 0, -1⟩
def cycI : Cyc8 := ⟨0, 0, 1, 0⟩

def cycAdd (a b : Cyc8) : Cyc8 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩

def cycNeg (a : Cyc8) : Cyc8 :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩

def cycSub (a b : Cyc8) : Cyc8 :=
  cycAdd a (cycNeg b)

def cycMul (a b : Cyc8) : Cyc8 :=
  ⟨a.c0 * b.c0 - a.c1 * b.c3 - a.c2 * b.c2 - a.c3 * b.c1,
   a.c0 * b.c1 + a.c1 * b.c0 - a.c2 * b.c3 - a.c3 * b.c2,
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 - a.c3 * b.c3,
   a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0⟩

/-- Powers of t = i = q^2 for any integer exponent, using i^4 = 1. -/
def iPow (k : Int) : Cyc8 :=
  match k % 4 with
  | 0 => cycOne
  | 1 => cycI
  | 2 => cycNeg cycOne
  | _ => cycNeg cycI

/-- Sum over Fin N in Cyc8. -/
def finSum : (N : Nat) → (Fin N → Cyc8) → Cyc8
  | 0, _ => cycZero
  | N + 1, f => cycAdd (finSum N (fun i => f i.castSucc)) (f (Fin.last N))

/-- Rectangular and square matrices over Cyc8. -/
abbrev RMat (M N : Nat) := Fin M → Fin N → Cyc8
abbrev Mat (N : Nat) := RMat N N

def matId (N : Nat) : Mat N :=
  fun i j => if i = j then cycOne else cycZero

def matScale {M N : Nat} (s : Cyc8) (A : RMat M N) : RMat M N :=
  fun i j => cycMul s (A i j)

def matMul {M K N : Nat} (A : RMat M K) (B : RMat K N) : RMat M N :=
  fun i k => finSum K (fun j => cycMul (A i j) (B j k))

def matTrace {N : Nat} (A : Mat N) : Cyc8 :=
  finSum N (fun i => A i i)

/-- Kronecker product of matrices over Cyc8. -/
def kron {M1 N1 M2 N2 : Nat} (A : RMat M1 N1) (B : RMat M2 N2) : RMat (M1 * M2) (N1 * N2) :=
  fun i j =>
    if h2 : M2 > 0 then
      if hn2 : N2 > 0 then
        cycMul
          (A ⟨i.val / M2, Nat.div_lt_of_lt_mul (Nat.mul_comm M1 M2 ▸ i.isLt)⟩
             ⟨j.val / N2, Nat.div_lt_of_lt_mul (Nat.mul_comm N1 N2 ▸ j.isLt)⟩)
          (B ⟨i.val % M2, Nat.mod_lt _ h2⟩ ⟨j.val % N2, Nat.mod_lt _ hn2⟩)
      else cycZero
    else cycZero

/-- Iterated Kronecker power of a d x d matrix. -/
def kronPow {d : Nat} (A : Mat d) : (n : Nat) → Mat (d ^ n)
  | 0 => matId 1
  | n + 1 =>
    fun i j =>
      kron (kronPow A n) A
        ⟨i.val, by rw [← Nat.pow_succ]; exact i.isLt⟩
        ⟨j.val, by rw [← Nat.pow_succ]; exact j.isLt⟩

/-- Partial trace over the second factor of a (d * d) x (d * d) matrix. -/
def partialTrace2 (d : Nat) (A : Mat (d * d)) : Mat d :=
  fun i j =>
    finSum d (fun k =>
      A ⟨i.val * d + k.val, by
          have hi : i.val + 1 ≤ d := i.isLt
          have h1 : i.val * d + k.val < i.val * d + d := Nat.add_lt_add_left k.isLt _
          have h2 : i.val * d + d = (i.val + 1) * d := by rw [Nat.succ_mul]
          have h3 : (i.val + 1) * d ≤ d * d := Nat.mul_le_mul_right d hi
          exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩
        ⟨j.val * d + k.val, by
          have hj : j.val + 1 ≤ d := j.isLt
          have h1 : j.val * d + k.val < j.val * d + d := Nat.add_lt_add_left k.isLt _
          have h2 : j.val * d + d = (j.val + 1) * d := by rw [Nat.succ_mul]
          have h3 : (j.val + 1) * d ≤ d * d := Nat.mul_le_mul_right d hj
          exact Nat.lt_of_lt_of_le (h2 ▸ h1) h3⟩)

/-- Fundamental N = 2 quantum dimension d_2 = q + q^{-1} = sqrt(2). -/
def d2 : Cyc8 := cycAdd cycQ cycQInv

/-- Fundamental N = 2 diagonal enhancement K_2 = diag(q, q^{-1}). -/
def K2 : Mat 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => cycQ
    | 1, 1 => cycQInv
    | _, _ => cycZero

/-- Fundamental N = 2 R-matrix of U_q(sl_2) at q = zeta_8 (t = q^2 = i). -/
def R2 : Mat 4 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => cycQ
    | 1, 2 => cycOne
    | 2, 1 => cycOne
    | 2, 2 => cycSub cycQ cycQInv
    | 3, 3 => cycQ
    | _, _ => cycZero

/-- Inverse of R2. -/
def R2inv : Mat 4 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => cycQInv
    | 1, 1 => cycSub cycQInv cycQ
    | 1, 2 => cycOne
    | 2, 1 => cycOne
    | 3, 3 => cycQInv
    | _, _ => cycZero

/-- 2-cable of R2 on (V_2 tensor V_2) tensor (V_2 tensor V_2). -/
def R2Cable : Mat 16 :=
  let r12 : Mat 16 :=
    fun i j => kron (kron R2 (matId 2)) (matId 2) ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  let r23 : Mat 16 :=
    fun i j => kron (kron (matId 2) R2) (matId 2) ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  let r34 : Mat 16 :=
    fun i j => kron (kron (matId 2) (matId 2)) R2 ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩
  matMul (matMul (matMul r23 r12) r34) r23

/-- Jones-Wenzl symmetric embedding V_3 -> V_2 tensor V_2. -/
def jwEmbed : RMat 4 3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => cycOne
    | 1, 1 => cycOne
    | 2, 1 => cycQ
    | 3, 2 => cycOne
    | _, _ => cycZero

/-- Spin-1 (N = 3) diagonal enhancement K_3 = diag(i, 1, -i), with Tr(K_3) = 1. -/
def K3 : Mat 3 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => cycI
    | 1, 1 => cycOne
    | 2, 2 => cycNeg cycI
    | _, _ => cycZero

/-- Spin-1 (N = 3) R-matrix of U_q(sl_2) at q = zeta_8 (t = i). -/
def R3 : Mat 9 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => ⟨-1, 0, 0, 0⟩
    | 1, 3 => ⟨0, 0, 1, 0⟩
    | 2, 6 => ⟨1, 0, 0, 0⟩
    | 3, 1 => ⟨0, 0, 1, 0⟩
    | 3, 3 => ⟨-2, 0, 0, 0⟩
    | 4, 4 => ⟨0, 0, 1, 0⟩
    | 4, 6 => ⟨0, 1, 0, 1⟩
    | 5, 7 => ⟨0, 0, 1, 0⟩
    | 6, 2 => ⟨1, 0, 0, 0⟩
    | 6, 4 => ⟨0, -2, 0, 2⟩
    | 6, 6 => ⟨-2, 0, -2, 0⟩
    | 7, 5 => ⟨0, 0, 1, 0⟩
    | 7, 7 => ⟨-2, 0, 0, 0⟩
    | 8, 8 => ⟨-1, 0, 0, 0⟩
    | _, _ => cycZero

/-- Inverse of R3. -/
def R3inv : Mat 9 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => ⟨-1, 0, 0, 0⟩
    | 1, 1 => ⟨-2, 0, 0, 0⟩
    | 1, 3 => ⟨0, 0, -1, 0⟩
    | 2, 2 => ⟨-2, 0, 2, 0⟩
    | 2, 4 => ⟨0, -2, 0, -2⟩
    | 2, 6 => ⟨1, 0, 0, 0⟩
    | 3, 1 => ⟨0, 0, -1, 0⟩
    | 4, 2 => ⟨0, -1, 0, 1⟩
    | 4, 4 => ⟨0, 0, -1, 0⟩
    | 5, 5 => ⟨-2, 0, 0, 0⟩
    | 5, 7 => ⟨0, 0, -1, 0⟩
    | 6, 2 => ⟨1, 0, 0, 0⟩
    | 7, 5 => ⟨0, 0, -1, 0⟩
    | 8, 8 => ⟨-1, 0, 0, 0⟩
    | _, _ => cycZero

/-- A generator sigma_idx^{+1 or -1} of the n-strand braid group B_n. -/
structure BraidGen (n : Nat) where
  idx : Fin (n - 1)
  pos : Bool

abbrev BraidWord (n : Nat) := List (BraidGen n)

def writhe {n : Nat} : BraidWord n → Int
  | [] => 0
  | g :: gs => (if g.pos then 1 else -1) + writhe gs

/-- Cast a matrix along an equality of dimensions. -/
def matCast {M N : Nat} (h : M = N) (A : Mat M) : Mat N :=
  fun i j => A ⟨i.val, h ▸ i.isLt⟩ ⟨j.val, h ▸ j.isLt⟩

/-- Action of a (d*d) x (d*d) R-matrix on adjacent strands (k, k+1) in V_d^{\otimes n}. -/
def embedTwo (d n : Nat) (R : Mat (d * d)) (k : Fin (n - 1)) : Mat (d ^ n) :=
  have hdim : d ^ k.val * (d * d) * d ^ (n - 2 - k.val) = d ^ n := by
    have hk : k.val + 2 ≤ n := by
      have h1 : k.val < n - 1 := k.isLt
      omega
    calc d ^ k.val * (d * d) * d ^ (n - 2 - k.val)
        = d ^ k.val * d ^ 2 * d ^ (n - 2 - k.val) := by rw [Nat.pow_two]
      _ = d ^ (k.val + 2) * d ^ (n - 2 - k.val) := by rw [Nat.pow_add]
      _ = d ^ (k.val + 2 + (n - 2 - k.val)) := by rw [← Nat.pow_add]
      _ = d ^ n := by congr 1; omega
  matCast hdim (kron (kron (matId (d ^ k.val)) R) (matId (d ^ (n - 2 - k.val))))

/-- Braid group representation on V_d^{\otimes n} induced by (R, Rinv). -/
def braidRep (d : Nat) (R Rinv : Mat (d * d)) (n : Nat) : BraidWord n → Mat (d ^ n)
  | [] => matId (d ^ n)
  | g :: gs =>
    matMul (embedTwo d n (if g.pos then R else Rinv) g.idx) (braidRep d R Rinv n gs)

/-- Unnormalized fundamental (N = 2) Jones invariant d_2 * J_2(t) at t = i. -/
def J2Unnorm (n : Nat) (β : BraidWord n) : Cyc8 :=
  cycMul (iPow (-writhe β)) (matTrace (matMul (kronPow K2 n) (braidRep 2 R2 R2inv n β)))

/-- Normalized N = 3 colored Jones invariant J_3(t) at t = i (with d_3 = Tr(K_3) = 1). -/
def J3 (n : Nat) (β : BraidWord n) : Cyc8 :=
  cycMul (iPow (writhe β)) (matTrace (matMul (kronPow K3 n) (braidRep 3 R3 R3inv n β)))

/--
Coloured Jones polynomial at the 4th root of unity t = i (q = zeta_8):
1. R3 and K3 are the exact restrictions of the 2-cable of R2 and K2 tensor K2
   to the 3-dimensional Jones-Wenzl symmetric subspace V_3 inside V_2 tensor V_2.
2. R3 satisfies invertibility, the Yang-Baxter equation, and the Markov I and II
   trace identities, so J3 is a well-defined link invariant.
3. For every n >= 1 and every n-strand braid word beta, J3 n beta = 1.
4. At N = 2, the fundamental Jones invariant at t = i evaluates to +1 on the unknot
   (J2Unnorm 1 [] = d2) and -1 on the trefoil (J2Unnorm 2 [s0, s0, s0] = -d2),
   confirming J_2^K(i) = (-1)^{Arf(K)} in {1, -1} rather than {0, 1}.
-/
theorem main :
    (matMul R2Cable (kron jwEmbed jwEmbed) = matMul (kron jwEmbed jwEmbed) R3) ∧
    (matMul (kron K2 K2) jwEmbed = matMul jwEmbed K3) ∧
    (matMul R3 R3inv = matId 9 ∧ matMul R3inv R3 = matId 9) ∧
    (matMul (matMul (kron R3 (matId 3) : Mat 27) (kron (matId 3) R3 : Mat 27))
       (kron R3 (matId 3) : Mat 27) =
     matMul (matMul (kron (matId 3) R3 : Mat 27) (kron R3 (matId 3) : Mat 27))
       (kron (matId 3) R3 : Mat 27)) ∧
    (matMul (kron K3 K3) R3 = matMul R3 (kron K3 K3)) ∧
    (partialTrace2 3 (matMul (kron (matId 3) K3) R3) = matScale (cycNeg cycI) (matId 3)) ∧
    (partialTrace2 3 (matMul (kron (matId 3) K3) R3inv) = matScale cycI (matId 3)) ∧
    (∀ (n : Nat), 1 ≤ n → ∀ (β : BraidWord n), J3 n β = cycOne) ∧
    (J2Unnorm 1 [] = d2) ∧
    (J2Unnorm 2 [⟨⟨0, by decide⟩, true⟩, ⟨⟨0, by decide⟩, true⟩, ⟨⟨0, by decide⟩, true⟩] =
      cycNeg d2) := by
  sorry

end OMA.S_mo_466206
