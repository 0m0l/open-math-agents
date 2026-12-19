import Mathlib.Init

/-!
# Fusion Rules for Fundamental Representations of $\mathfrak{so}_{2n+1}$ (MO 420416)

First-principles formalization of the complete tensor-product (fusion) rules for all pairs
of fundamental representations of the odd orthogonal Lie algebra $\mathfrak{so}_{2n+1}$
(root system $B_n$, for every rank $n \ge 1$) in the Weyl alternating character ring.

We work in doubled orthogonal coordinates $2\lambda \in \mathbb{Z}^n$, where:
- the exterior-power highest weights are $2\bar{\omega}_k = (2, \dots, 2, 0, \dots, 0)$
  for $0 \le k \le n$ (so $\bar{\omega}_0 = 0$, $\bar{\omega}_k = \omega_k$ for
  $1 \le k \le n - 1$, and $\bar{\omega}_n = 2\omega_n$),
- the spin fundamental weight is $2\omega_n = (1, \dots, 1)$,
- the doubled Weyl vector is $2\rho = (2n - 1, 2n - 3, \dots, 1)$.

The main theorem establishes, for every rank $n \ge 1$:
1. **Linear independence of dominant Weyl numerators**: for every dominant weight $\lambda$,
   there exists a Weyl-alternating functional taking value $1$ on $\lambda + \rho$ and $0$
   on $\mu + \rho$ for every dominant weight $\mu \ne \lambda$, so equality in the Weyl
   alternating ring uniquely determines all irreducible multiplicities.
2. **Spin $\otimes$ Spin**:
   $V(\omega_n) \otimes V(\omega_n) \cong \bigoplus_{k=0}^{n} V(\bar{\omega}_k)
   = \mathbb{C} \oplus \bigoplus_{k=1}^{n-1} V(\omega_k) \oplus V(2\omega_n)$.
3. **Exterior $\otimes$ Spin** (for all $0 \le i \le n$):
   $V(\bar{\omega}_i) \otimes V(\omega_n) \cong \bigoplus_{k=0}^{i} V(\bar{\omega}_k + \omega_n)$.
4. **Exterior $\otimes$ Exterior** (for all $0 \le i \le j \le n$):
   $V(\bar{\omega}_i) \otimes V(\bar{\omega}_j) \cong
   \bigoplus_{p=0}^{i} \bigoplus_{t=0}^{i-p}
   V(\bar{\omega}_p + \bar{\omega}_{\phi_n(j - i + p + 2t)})$,
   where $\phi_n(q) = \min(q, 2n + 1 - q)$, with all $\binom{i+2}{2}$ summands dominant
   and pairwise distinct (multiplicity-free).
5. **Non-fundamental summands**: the tensor product of two fundamental representations of
   $\mathfrak{so}_{2n+1}$ does not in general decompose into fundamental representations alone:
   $2\omega_n$ (in $V(\omega_n) \otimes V(\omega_n)$), $\omega_i + \omega_n$ (in
   $V(\omega_i) \otimes V(\omega_n)$ for $1 \le i \le n - 1$), and $2\omega_1$ (in
   $V(\omega_1) \otimes V(\omega_1)$ for $n \ge 2$) are all non-trivial and non-fundamental.
-/

namespace OMA.S_mo_420416

/-- A weight of $B_n$ ($\mathfrak{so}_{2n+1}$) in doubled orthogonal coordinates $\mathbb{Z}^n$. -/
abbrev Wt (n : Nat) := Fin n → Int

/-- Zero weight $0 \in \mathbb{Z}^n$. -/
def wtZero (n : Nat) : Wt n := fun _ => 0

/-- Componentwise addition of weights. -/
def wtAdd {n : Nat} (u v : Wt n) : Wt n := fun i => u i + v i

/-- Scaled standard basis vector $c \cdot e_r \in \mathbb{Z}^n$. -/
def wtBasis {n : Nat} (r : Fin n) (c : Int) : Wt n :=
  fun i => if i = r then c else 0

/-- Doubled Weyl vector $2\rho = (2n - 1, 2n - 3, \dots, 1)$ for $B_n$. -/
def rho2 (n : Nat) : Wt n :=
  fun i => 2 * (Int.ofNat (n - i.val)) - 1

/-- Doubled exterior-power highest weight $2\bar{\omega}_k = (2^k, 0^{n-k})$ for $0 \le k \le n$. -/
def extWt (n k : Nat) : Wt n :=
  fun i => if i.val < k then 2 else 0

/-- Doubled spin fundamental weight $2\omega_n = (1^n)$. -/
def spinWt (n : Nat) : Wt n := fun _ => 1

/-- The $i$-th fundamental weight of $B_n$ ($1 \le i \le n$) in doubled coordinates. -/
def fundWt (n i : Nat) : Wt n :=
  if i = n then spinWt n else extWt n i

/-- Dominance predicate in doubled orthogonal coordinates: $u_0 \ge u_1 \ge \dots \ge u_{n-1} \ge 0$. -/
def IsDomWt {n : Nat} (u : Wt n) : Prop :=
  (∀ i : Fin n, 0 ≤ u i) ∧
  (∀ (i j : Fin n), i.val < j.val → u j ≤ u i)

/-- Adjacent transposition $s_k \in W(B_n)$ swapping coordinates $k$ and $k + 1$. -/
def swapAdj {n : Nat} (k : Nat) (hk : k + 1 < n) (u : Wt n) : Wt n :=
  fun i =>
    if i.val = k then u ⟨k + 1, hk⟩
    else if i.val = k + 1 then u ⟨k, Nat.lt_of_succ_lt hk⟩
    else u i

/-- Sign-flip reflection $s_{n-1} \in W(B_n)$ negating the last coordinate. -/
def negLast {n : Nat} (u : Wt n) : Wt n :=
  fun i => if i.val + 1 = n then -u i else u i

/-- A functional $F : \mathbb{Z}^n \to \mathbb{Z}$ is Weyl-alternating for $W(B_n)$
    if it changes sign under every simple reflection $s_0, \dots, s_{n-1}$. -/
def IsWeylAlt (n : Nat) (F : Wt n → Int) : Prop :=
  (∀ (k : Nat) (hk : k + 1 < n) (u : Wt n), F (swapAdj k hk u) = -F u) ∧
  (0 < n → ∀ u : Wt n, F (negLast u) = -F u)

/-- Formal $\mathbb{Z}$-linear combinations of weights. -/
abbrev WtChain (n : Nat) := List (Int × Wt n)

/-- Linear evaluation of a functional $F$ on a formal weight chain. -/
def evalWtChain {n : Nat} (F : Wt n → Int) : WtChain n → Int
  | [] => 0
  | (c, u) :: xs => c * F u + evalWtChain F xs

/-- Equality of two formal sums of Weyl numerators in the alternating character ring
    $\mathbb{Z}[P(B_n)]^{\mathrm{alt}}$. -/
def AltEq (n : Nat) (c1 c2 : WtChain n) : Prop :=
  ∀ F : Wt n → Int, IsWeylAlt n F → evalWtChain F c1 = evalWtChain F c2

/-- Shift every weight in a chain by $v$. -/
def shiftChain {n : Nat} (v : Wt n) (c : WtChain n) : WtChain n :=
  c.map (fun t => (t.1, wtAdd t.2 v))

/-- Multiply a weight chain by $(e^{e_r} + e^{-e_r})$. -/
def spinStep {n : Nat} (r : Fin n) (c : WtChain n) : WtChain n :=
  shiftChain (wtBasis r 1) c ++ shiftChain (wtBasis r (-1)) c

/-- Recursive builder for the spin character $\prod_{r=0}^{m-1} (e^{e_r} + e^{-e_r})$. -/
def spinCharAux (n : Nat) : (m : Nat) → m ≤ n → WtChain n
  | 0, _ => [(1, wtZero n)]
  | m + 1, hm => spinStep ⟨m, hm⟩ (spinCharAux n m (Nat.le_of_lt hm))

/-- Exact character of the spin representation $V(\omega_n)$ of $\mathfrak{so}_{2n+1}$. -/
def spinChar (n : Nat) : WtChain n :=
  spinCharAux n n (Nat.le_refl n)

/-- Formal polynomials in $t$ with coefficients in weight chains. -/
abbrev PolyChain (n : Nat) := Nat → WtChain n

/-- Multiply a polynomial in $t$ by $(1 + t e^{2 e_r})$. -/
def posPolyStep {n : Nat} (r : Fin n) (P : PolyChain n) : PolyChain n
  | 0 => P 0
  | d + 1 => P (d + 1) ++ shiftChain (wtBasis r 2) (P d)

/-- Multiply a polynomial in $t$ by $(1 + t e^{-2 e_r})$. -/
def negPolyStep {n : Nat} (r : Fin n) (P : PolyChain n) : PolyChain n
  | 0 => P 0
  | d + 1 => P (d + 1) ++ shiftChain (wtBasis r (-2)) (P d)

/-- Multiply a polynomial in $t$ by $(1 + t)$. -/
def onePlusTPoly {n : Nat} (P : PolyChain n) : PolyChain n
  | 0 => P 0
  | d + 1 => P (d + 1) ++ P d

/-- Apply $\prod_{r=0}^{m-1} (1 + t e^{2 e_r})$ to a polynomial in $t$. -/
def applyPosSteps (n : Nat) (P : PolyChain n) : (m : Nat) → m ≤ n → PolyChain n
  | 0, _ => P
  | m + 1, hm => posPolyStep ⟨m, hm⟩ (applyPosSteps n P m (Nat.le_of_lt hm))

/-- Apply $\prod_{r=n-m}^{n-1} (1 + t e^{-2 e_r})$ to a polynomial in $t$ (from $n-1$ down). -/
def applyNegSteps (n : Nat) (P : PolyChain n) : (m : Nat) → m ≤ n → PolyChain n
  | 0, _ => P
  | m + 1, hm =>
      negPolyStep ⟨n - (m + 1), Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le m) hm) (Nat.succ_pos m)⟩
        (applyNegSteps n P m (Nat.le_of_lt hm))

/-- Exact character generating polynomial $\sum_{i=0}^{2n+1} t^i \chi(\bigwedge^i \mathbb{C}^{2n+1})
    = (1 + t) \prod_{r=0}^{n-1} (1 + t e^{-2 e_r})(1 + t e^{2 e_r})$. -/
def extPoly (n : Nat) : PolyChain n :=
  onePlusTPoly
    (applyNegSteps n
      (applyPosSteps n (fun d => if d = 0 then [(1, wtZero n)] else []) n (Nat.le_refl n))
      n (Nat.le_refl n))

/-- Exact character of the $i$-th exterior power $\bigwedge^i \mathbb{C}^{2n+1} \cong V(\bar{\omega}_i)$. -/
def extChar (n i : Nat) : WtChain n := extPoly n i

/-- Reflection index $\phi_n(q) = \min(q, 2n + 1 - q)$ for exterior powers of $\mathbb{C}^{2n+1}$. -/
def foldIdx (n q : Nat) : Nat :=
  if q ≤ n then q else 2 * n + 1 - q

/-- RHS of Spin $\otimes$ Spin: $\sum_{k=0}^{m} A_{\bar{\omega}_k + \rho}$. -/
def spinSpinRHSAux (n : Nat) : Nat → WtChain n
  | 0 => [(1, wtAdd (extWt n 0) (rho2 n))]
  | m + 1 => spinSpinRHSAux n m ++ [(1, wtAdd (extWt n (m + 1)) (rho2 n))]

/-- Full RHS of $V(\omega_n) \otimes V(\omega_n)$: $\bigoplus_{k=0}^{n} V(\bar{\omega}_k)$. -/
def spinSpinRHS (n : Nat) : WtChain n := spinSpinRHSAux n n

/-- RHS of Exterior $\otimes$ Spin: $\sum_{k=0}^{m} A_{\bar{\omega}_k + \omega_n + \rho}$. -/
def extSpinRHSAux (n : Nat) : Nat → WtChain n
  | 0 => [(1, wtAdd (wtAdd (extWt n 0) (spinWt n)) (rho2 n))]
  | m + 1 =>
      extSpinRHSAux n m ++ [(1, wtAdd (wtAdd (extWt n (m + 1)) (spinWt n)) (rho2 n))]

/-- Full RHS of $V(\bar{\omega}_i) \otimes V(\omega_n)$: $\bigoplus_{k=0}^{i} V(\bar{\omega}_k + \omega_n)$. -/
def extSpinRHS (n i : Nat) : WtChain n := extSpinRHSAux n i

/-- Summand weight $\bar{\omega}_p + \bar{\omega}_{\phi_n(j - i + p + 2t)}$ in $V(\bar{\omega}_i) \otimes V(\bar{\omega}_j)$. -/
def extExtWt (n i j p t : Nat) : Wt n :=
  wtAdd (extWt n p) (extWt n (foldIdx n (j - i + p + 2 * t)))

/-- Inner sum $\sum_{t=0}^{m} A_{\bar{\omega}_p + \bar{\omega}_{\phi_n(j-i+p+2t)} + \rho}$. -/
def extExtRow (n i j p : Nat) : Nat → WtChain n
  | 0 => [(1, wtAdd (extExtWt n i j p 0) (rho2 n))]
  | m + 1 => extExtRow n i j p m ++ [(1, wtAdd (extExtWt n i j p (m + 1)) (rho2 n))]

/-- Outer sum over $p = 0, \dots, m$ for $V(\bar{\omega}_i) \otimes V(\bar{\omega}_j)$. -/
def extExtRHSAux (n i j : Nat) : Nat → WtChain n
  | 0 => extExtRow n i j 0 i
  | m + 1 => extExtRHSAux n i j m ++ extExtRow n i j (m + 1) (i - (m + 1))

/-- Full RHS of $V(\bar{\omega}_i) \otimes V(\bar{\omega}_j)$ for $0 \le i \le j \le n$. -/
def extExtRHS (n i j : Nat) : WtChain n := extExtRHSAux n i j i

theorem main :
    -- 1. Linear independence of dominant Weyl numerators in Z[P(B_n)]^alt
    (∀ (n : Nat) (lam : Wt n),
      IsDomWt lam →
      ∃ F : Wt n → Int,
        IsWeylAlt n F ∧
        F (wtAdd lam (rho2 n)) = 1 ∧
        (∀ mu : Wt n, IsDomWt mu → mu ≠ lam → F (wtAdd mu (rho2 n)) = 0)) ∧
    -- 2. Spin x Spin fusion rule for all ranks n >= 1
    (∀ n : Nat, 1 ≤ n →
      AltEq n (shiftChain (wtAdd (spinWt n) (rho2 n)) (spinChar n)) (spinSpinRHS n)) ∧
    -- 3. Exterior x Spin fusion rule for all ranks n >= 1 and 0 <= i <= n
    (∀ (n i : Nat), 1 ≤ n → i ≤ n →
      AltEq n (shiftChain (wtAdd (extWt n i) (rho2 n)) (spinChar n)) (extSpinRHS n i)) ∧
    -- 4. Exterior x Exterior fusion rule for all ranks n >= 1 and 0 <= i <= j <= n,
    --    with all summands dominant and pairwise distinct (multiplicity-free)
    (∀ (n i j : Nat), 1 ≤ n → i ≤ j → j ≤ n →
      AltEq n (shiftChain (wtAdd (extWt n j) (rho2 n)) (extChar n i)) (extExtRHS n i j) ∧
      (∀ (p t : Nat), p ≤ i → t ≤ i - p → IsDomWt (extExtWt n i j p t)) ∧
      (∀ (p1 t1 p2 t2 : Nat),
        p1 ≤ i → t1 ≤ i - p1 → p2 ≤ i → t2 ≤ i - p2 →
        extExtWt n i j p1 t1 = extExtWt n i j p2 t2 → p1 = p2 ∧ t1 = t2)) ∧
    -- 5. Non-fundamental summands appear in every rank
    ((∀ n : Nat, 1 ≤ n →
        wtAdd (spinWt n) (spinWt n) = extWt n n ∧
        wtAdd (spinWt n) (spinWt n) ≠ wtZero n ∧
        (∀ k : Nat, 1 ≤ k → k ≤ n → wtAdd (spinWt n) (spinWt n) ≠ fundWt n k)) ∧
     (∀ (n i : Nat), 2 ≤ n → 1 ≤ i → i < n →
        wtAdd (fundWt n i) (fundWt n n) ≠ wtZero n ∧
        (∀ k : Nat, 1 ≤ k → k ≤ n → wtAdd (fundWt n i) (fundWt n n) ≠ fundWt n k)) ∧
     (∀ n : Nat, 2 ≤ n →
        wtAdd (fundWt n 1) (fundWt n 1) ≠ wtZero n ∧
        (∀ k : Nat, 1 ≤ k → k ≤ n → wtAdd (fundWt n 1) (fundWt n 1) ≠ fundWt n k))) := by
  sorry

end OMA.S_mo_420416
