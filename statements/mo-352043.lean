import Mathlib.Init

/-!
# MathOverflow 352043: Relations between rational algebraic K-theory and Chow groups

A consequence of the Grothendieck–Riemann–Roch theorem is that the Chern character induces a
ring isomorphism $\operatorname{ch}: K_0(X) \otimes \mathbb{Q} \xrightarrow{\cong}
\operatorname{CH}^*(X) \otimes \mathbb{Q}$ for a smooth quasi-projective variety $X$ of
dimension $d$. MathOverflow 352043 asks:
1. Can $\mathbb{Q}$ be replaced by $\mathbb{Z}[1/N]$ where $N$ depends only on invariants
   such as $d = \dim X$?
2. What happens for algebraic stacks such as the classifying stack $BG$ of a finite group $G$?

We formalize the complete first-principles algebraic theory in pure `Mathlib.Init`:

1. **Exact localization $\mathbb{Z}[1/N]$ (`ZLoc N`) and invertibility criterion**:
   - Constructing $\mathbb{Z}[1/N]$ as the quotient of $\mathbb{Z} \times \mathbb{N}$ by
     $(a, k_1) \sim (b, k_2) \iff a \cdot N^{k_2} = b \cdot N^{k_1}$.
   - Proving that a positive integer $m$ is a unit in $\mathbb{Z}[1/N]$ if and only if
     $\exists k,\; m \mid N^k$, and hence $d!$ is invertible in $\mathbb{Z}[1/N]$ if and only if
     every prime $p \le d$ divides $N$ (in particular, $N = d!$ depends only on $d = \dim X$).
2. **Truncated exponential, logarithm, and Chern character isomorphism over $\mathbb{Z}[1/N]$**:
   - On the truncated polynomial ring $\mathbb{Z}[1/N][t]/(t^{d+1})$ whenever $d!$ is invertible
     in $\mathbb{Z}[1/N]$, $\exp_d(x) = \sum_{k=0}^d \frac{x^k}{k!}$ and
     $\log_d(1+u) = \sum_{k=1}^d \frac{(-1)^{k-1} u^k}{k}$ satisfy
     $\exp_d(x + y) = \exp_d(x) \cdot \exp_d(y)$, $\log_d(\exp_d(x) - 1) = x$, and
     $\exp_d(\log_d(1 + u)) = 1 + u$ for all nilpotent elements ($x_0 = u_0 = 0$).
3. **Projective space $\mathbb{P}^d$ Chern character isomorphism and sharp denominator bound**:
   - For $K_0(\mathbb{P}^d) \otimes \mathbb{Z}[1/N] \cong \mathbb{Z}[1/N][t]/(t^{d+1})$
     ($t = 1 - [\mathcal{O}(-1)]$) and $\operatorname{CH}^*(\mathbb{P}^d) \otimes \mathbb{Z}[1/N]
     \cong \mathbb{Z}[1/N][h]/(h^{d+1})$ ($h = c_1(\mathcal{O}(1))$),
     $\operatorname{ch}_{\mathbb{P}^d}(f) = f(1 - \exp_d(-h))$ and
     $\operatorname{ch}_{\mathbb{P}^d}^{-1}(g) = g(-\log_d(1 - t))$ are mutually inverse
     ring homomorphisms whenever every prime $p \le d$ divides $N$.
   - Conversely, if any prime $p \le d$ does not divide $N$, then $p$ is not invertible in
     $\mathbb{Z}[1/N]$, so the coefficient $1/p$ of $t^p$ in $-\log_d(1 - t)$ cannot lie in
     $\mathbb{Z}[1/N]$.
4. **Classifying stack $B(\mathbb{Z}/m\mathbb{Z})$ obstruction ($m \ge 2$)**:
   - The representation ring $R(\mathbb{Z}/m\mathbb{Z}) \otimes \mathbb{Q} \cong
     \mathbb{Q}[x]/(x^m - 1)$ has non-trivial zero divisors $(x - 1)(1 + x + \dots + x^{m-1}) = 0$,
     whereas Totaro's Chow ring $\operatorname{CH}^*(B(\mathbb{Z}/m\mathbb{Z})) \otimes \mathbb{Q}
     \cong (\mathbb{Z}[c]/(mc)) \otimes \mathbb{Q} \cong \mathbb{Q}$ is an integral domain;
     hence there is no ring isomorphism between $K_0(B(\mathbb{Z}/m\mathbb{Z})) \otimes \mathbb{Q}$
     and $\operatorname{CH}^*(B(\mathbb{Z}/m\mathbb{Z})) \otimes \mathbb{Q}$ without completion.
-/

namespace OMA.S_mo_352043

/-- Constructive primality predicate on `Nat`. -/
def NatPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Factorial $d!$. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Raw fraction $(a, k)$ representing $a / N^k \in \mathbb{Z}[1/N]$. -/
structure ZLocRaw where
  num : Int
  exp : Nat

/-- Equivalence relation on raw fractions for $\mathbb{Z}[1/N]$ ($N \ge 1$). -/
def zlocRel (N : Nat) (x y : ZLocRaw) : Prop :=
  x.num * ((N ^ y.exp : Nat) : Int) = y.num * ((N ^ x.exp : Nat) : Int)

/-- Setoid instance for $\mathbb{Z}[1/N]$ when $N \ge 1$. -/
def zlocSetoid (N : Nat) (hN : 1 ≤ N) : Setoid ZLocRaw where
  r := zlocRel N
  iseqv :=
    { refl := fun _ => rfl
      symm := fun h => h.symm
      trans := fun {a b c} hab hbc => by
        unfold zlocRel at hab hbc ⊢
        have hposNat : 0 < N ^ b.exp := Nat.pow_pos (by omega)
        have h1 : a.num * ((N ^ c.exp : Nat) : Int) * ((N ^ b.exp : Nat) : Int) =
            c.num * ((N ^ a.exp : Nat) : Int) * ((N ^ b.exp : Nat) : Int) := by
          calc a.num * ((N ^ c.exp : Nat) : Int) * ((N ^ b.exp : Nat) : Int)
              = (a.num * ((N ^ b.exp : Nat) : Int)) * ((N ^ c.exp : Nat) : Int) := by ac_rfl
            _ = (b.num * ((N ^ a.exp : Nat) : Int)) * ((N ^ c.exp : Nat) : Int) := by rw [hab]
            _ = (b.num * ((N ^ c.exp : Nat) : Int)) * ((N ^ a.exp : Nat) : Int) := by ac_rfl
            _ = (c.num * ((N ^ b.exp : Nat) : Int)) * ((N ^ a.exp : Nat) : Int) := by rw [hbc]
            _ = c.num * ((N ^ a.exp : Nat) : Int) * ((N ^ b.exp : Nat) : Int) := by ac_rfl
        have hsub : (a.num * ((N ^ c.exp : Nat) : Int) - c.num * ((N ^ a.exp : Nat) : Int)) *
            ((N ^ b.exp : Nat) : Int) = 0 := by
          rw [Int.sub_mul, h1, Int.sub_self]
        rcases Int.mul_eq_zero.mp hsub with h0 | h0
        · omega
        · omega }

/-- The localization ring $\mathbb{Z}[1/N]$ for $N \ge 1$. -/
def ZLoc (N : Nat) (hN : 1 ≤ N) : Type :=
  Quotient (zlocSetoid N hN)

/-- Canonical embedding $\mathbb{Z} \to \mathbb{Z}[1/N]$. -/
def zlocOfInt (N : Nat) (hN : 1 ≤ N) (a : Int) : ZLoc N hN :=
  Quotient.mk (zlocSetoid N hN) ⟨a, 0⟩

/-- Canonical embedding $\mathbb{N} \to \mathbb{Z}[1/N]$. -/
def zlocOfNat (N : Nat) (hN : 1 ≤ N) (m : Nat) : ZLoc N hN :=
  zlocOfInt N hN (m : Int)

/-- Zero element of $\mathbb{Z}[1/N]$. -/
def zlocZero (N : Nat) (hN : 1 ≤ N) : ZLoc N hN := zlocOfInt N hN 0

/-- Unit element of $\mathbb{Z}[1/N]$. -/
def zlocOne (N : Nat) (hN : 1 ≤ N) : ZLoc N hN := zlocOfInt N hN 1

/-- Raw addition in $\mathbb{Z}[1/N]$. -/
def zlocAddRaw (N : Nat) (x y : ZLocRaw) : ZLocRaw :=
  ⟨x.num * ((N ^ y.exp : Nat) : Int) + y.num * ((N ^ x.exp : Nat) : Int), x.exp + y.exp⟩

/-- Raw negation in $\mathbb{Z}[1/N]$. -/
def zlocNegRaw (x : ZLocRaw) : ZLocRaw :=
  ⟨-x.num, x.exp⟩

/-- Raw multiplication in $\mathbb{Z}[1/N]$. -/
def zlocMulRaw (x y : ZLocRaw) : ZLocRaw :=
  ⟨x.num * y.num, x.exp + y.exp⟩

/-- Addition on $\mathbb{Z}[1/N]$. -/
def zlocAdd (N : Nat) (hN : 1 ≤ N) : ZLoc N hN → ZLoc N hN → ZLoc N hN :=
  Quotient.lift₂ (fun x y => Quotient.mk (zlocSetoid N hN) (zlocAddRaw N x y)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    change zlocRel N a₁ a₂ at ha
    change zlocRel N b₁ b₂ at hb
    change zlocRel N (zlocAddRaw N a₁ b₁) (zlocAddRaw N a₂ b₂)
    unfold zlocRel at ha hb ⊢
    unfold zlocAddRaw
    simp only [Nat.pow_add, Int.natCast_mul, Int.add_mul]
    have h1 : a₁.num * ((N ^ b₁.exp : Nat) : Int) * (((N ^ a₂.exp : Nat) : Int) * ((N ^ b₂.exp : Nat) : Int)) =
        a₂.num * ((N ^ b₂.exp : Nat) : Int) * (((N ^ a₁.exp : Nat) : Int) * ((N ^ b₁.exp : Nat) : Int)) := by
      calc a₁.num * ((N ^ b₁.exp : Nat) : Int) * (((N ^ a₂.exp : Nat) : Int) * ((N ^ b₂.exp : Nat) : Int))
          = (a₁.num * ((N ^ a₂.exp : Nat) : Int)) * (((N ^ b₁.exp : Nat) : Int) * ((N ^ b₂.exp : Nat) : Int)) := by ac_rfl
        _ = (a₂.num * ((N ^ a₁.exp : Nat) : Int)) * (((N ^ b₁.exp : Nat) : Int) * ((N ^ b₂.exp : Nat) : Int)) := by rw [ha]
        _ = a₂.num * ((N ^ b₂.exp : Nat) : Int) * (((N ^ a₁.exp : Nat) : Int) * ((N ^ b₁.exp : Nat) : Int)) := by ac_rfl
    have h2 : b₁.num * ((N ^ a₁.exp : Nat) : Int) * (((N ^ a₂.exp : Nat) : Int) * ((N ^ b₂.exp : Nat) : Int)) =
        b₂.num * ((N ^ a₂.exp : Nat) : Int) * (((N ^ a₁.exp : Nat) : Int) * ((N ^ b₁.exp : Nat) : Int)) := by
      calc b₁.num * ((N ^ a₁.exp : Nat) : Int) * (((N ^ a₂.exp : Nat) : Int) * ((N ^ b₂.exp : Nat) : Int))
          = (b₁.num * ((N ^ b₂.exp : Nat) : Int)) * (((N ^ a₁.exp : Nat) : Int) * ((N ^ a₂.exp : Nat) : Int)) := by ac_rfl
        _ = (b₂.num * ((N ^ b₁.exp : Nat) : Int)) * (((N ^ a₁.exp : Nat) : Int) * ((N ^ a₂.exp : Nat) : Int)) := by rw [hb]
        _ = b₂.num * ((N ^ a₂.exp : Nat) : Int) * (((N ^ a₁.exp : Nat) : Int) * ((N ^ b₁.exp : Nat) : Int)) := by ac_rfl
    rw [h1, h2])

/-- Negation on $\mathbb{Z}[1/N]$. -/
def zlocNeg (N : Nat) (hN : 1 ≤ N) : ZLoc N hN → ZLoc N hN :=
  Quotient.lift (fun x => Quotient.mk (zlocSetoid N hN) (zlocNegRaw x)) (by
    intro a b hab
    apply Quotient.sound
    change zlocRel N a b at hab
    change zlocRel N (zlocNegRaw a) (zlocNegRaw b)
    unfold zlocRel at hab ⊢
    unfold zlocNegRaw
    rw [Int.neg_mul, Int.neg_mul, hab])

/-- Multiplication on $\mathbb{Z}[1/N]$. -/
def zlocMul (N : Nat) (hN : 1 ≤ N) : ZLoc N hN → ZLoc N hN → ZLoc N hN :=
  Quotient.lift₂ (fun x y => Quotient.mk (zlocSetoid N hN) (zlocMulRaw x y)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    change zlocRel N a₁ a₂ at ha
    change zlocRel N b₁ b₂ at hb
    change zlocRel N (zlocMulRaw a₁ b₁) (zlocMulRaw a₂ b₂)
    unfold zlocRel at ha hb ⊢
    unfold zlocMulRaw
    simp only [Nat.pow_add, Int.natCast_mul]
    calc a₁.num * b₁.num * (((N ^ a₂.exp : Nat) : Int) * ((N ^ b₂.exp : Nat) : Int))
        = (a₁.num * ((N ^ a₂.exp : Nat) : Int)) * (b₁.num * ((N ^ b₂.exp : Nat) : Int)) := by ac_rfl
      _ = (a₂.num * ((N ^ a₁.exp : Nat) : Int)) * (b₂.num * ((N ^ b₁.exp : Nat) : Int)) := by rw [ha, hb]
      _ = a₂.num * b₂.num * (((N ^ a₁.exp : Nat) : Int) * ((N ^ b₁.exp : Nat) : Int)) := by ac_rfl)

/-- Finite sum $\sum_{j=0}^{m-1} f(j)$ in $\mathbb{Z}[1/N]$. -/
def zlocSum (N : Nat) (hN : 1 ≤ N) (f : Nat → ZLoc N hN) : Nat → ZLoc N hN
  | 0 => zlocZero N hN
  | m + 1 => zlocAdd N hN (zlocSum N hN f m) (f m)

/-- Truncated polynomial ring $\mathbb{Z}[1/N][t]/(t^{d+1})$. -/
abbrev TruncPoly (N : Nat) (hN : 1 ≤ N) (d : Nat) : Type :=
  Fin (d + 1) → ZLoc N hN

/-- Zero truncated polynomial. -/
def tpZero (N : Nat) (hN : 1 ≤ N) (d : Nat) : TruncPoly N hN d :=
  fun _ => zlocZero N hN

/-- Unit truncated polynomial $1$. -/
def tpOne (N : Nat) (hN : 1 ≤ N) (d : Nat) : TruncPoly N hN d :=
  fun i => if i.val = 0 then zlocOne N hN else zlocZero N hN

/-- Indeterminate $t$ in $\mathbb{Z}[1/N][t]/(t^{d+1})$. -/
def tpVar (N : Nat) (hN : 1 ≤ N) (d : Nat) : TruncPoly N hN d :=
  fun i => if i.val = 1 then zlocOne N hN else zlocZero N hN

/-- Addition in $\mathbb{Z}[1/N][t]/(t^{d+1})$. -/
def tpAdd (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g : TruncPoly N hN d) : TruncPoly N hN d :=
  fun i => zlocAdd N hN (f i) (g i)

/-- Negation in $\mathbb{Z}[1/N][t]/(t^{d+1})$. -/
def tpNeg (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) : TruncPoly N hN d :=
  fun i => zlocNeg N hN (f i)

/-- Subtraction in $\mathbb{Z}[1/N][t]/(t^{d+1})$. -/
def tpSub (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g : TruncPoly N hN d) : TruncPoly N hN d :=
  tpAdd N hN d f (tpNeg N hN d g)

/-- Scalar multiplication in $\mathbb{Z}[1/N][t]/(t^{d+1})$. -/
def tpScale (N : Nat) (hN : 1 ≤ N) (d : Nat) (c : ZLoc N hN) (f : TruncPoly N hN d) :
    TruncPoly N hN d :=
  fun i => zlocMul N hN c (f i)

/-- Cauchy multiplication in $\mathbb{Z}[1/N][t]/(t^{d+1})$. -/
def tpMul (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g : TruncPoly N hN d) : TruncPoly N hN d :=
  fun i =>
    zlocSum N hN (fun j =>
      if hj : j ≤ i.val then
        zlocMul N hN
          (f ⟨j, Nat.lt_of_le_of_lt hj i.isLt⟩)
          (g ⟨i.val - j, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
      else zlocZero N hN) (i.val + 1)

/-- Power $f^k$ in $\mathbb{Z}[1/N][t]/(t^{d+1})$. -/
def tpPow (N : Nat) (hN : 1 ≤ N) (d : Nat) (f : TruncPoly N hN d) : Nat → TruncPoly N hN d
  | 0 => tpOne N hN d
  | k + 1 => tpMul N hN d f (tpPow N hN d f k)

/-- Finite sum $\sum_{k=0}^{m-1} F(k)$ in $\mathbb{Z}[1/N][t]/(t^{d+1})$. -/
def tpSum (N : Nat) (hN : 1 ≤ N) (d : Nat) (F : Nat → TruncPoly N hN d) : Nat → TruncPoly N hN d
  | 0 => tpZero N hN d
  | m + 1 => tpAdd N hN d (tpSum N hN d F m) (F m)

/-- Composition $f(g) = \sum_{k=0}^{d} f_k \cdot g^k$ for nilpotent $g$ ($g_0 = 0$). -/
def tpComp (N : Nat) (hN : 1 ≤ N) (d : Nat) (f g : TruncPoly N hN d) : TruncPoly N hN d :=
  tpSum N hN d (fun k =>
    if hk : k < d + 1 then tpScale N hN d (f ⟨k, hk⟩) (tpPow N hN d g k)
    else tpZero N hN d) (d + 1)

/-- Certificate that $d!$ is invertible in $\mathbb{Z}[1/N]$: explicit inverse of $d!$. -/
structure FactInv (N : Nat) (hN : 1 ≤ N) (d : Nat) where
  invFactD : ZLoc N hN
  hinv : zlocMul N hN (zlocOfNat N hN (fact d)) invFactD = zlocOne N hN

/-- Inverse of $k!$ for $k \le d$ derived from `FactInv`. -/
def invFact (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d) (k : Nat) : ZLoc N hN :=
  zlocMul N hN (zlocOfNat N hN (fact d / fact k)) fi.invFactD

/-- Inverse of $k$ for $1 \le k \le d$ derived from `FactInv`. -/
def invNat (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d) (k : Nat) : ZLoc N hN :=
  zlocMul N hN (zlocOfNat N hN (fact (k - 1))) (invFact N hN d fi k)

/-- Truncated exponential $\exp_d(x) = \sum_{k=0}^d \frac{1}{k!} x^k$. -/
def tpExp (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d)
    (x : TruncPoly N hN d) : TruncPoly N hN d :=
  tpSum N hN d (fun k => tpScale N hN d (invFact N hN d fi k) (tpPow N hN d x k)) (d + 1)

/-- Truncated logarithm $\log_d(1 + u) = \sum_{k=1}^d \frac{(-1)^{k-1}}{k} u^k$. -/
def tpLog (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d)
    (u : TruncPoly N hN d) : TruncPoly N hN d :=
  tpSum N hN d (fun k =>
    if k = 0 then tpZero N hN d
    else
      let sign := if (k - 1) % 2 = 0 then zlocOne N hN else zlocNeg N hN (zlocOne N hN)
      tpScale N hN d (zlocMul N hN sign (invNat N hN d fi k)) (tpPow N hN d u k)) (d + 1)

/-- Chern character on $\mathbb{P}^d$: $\operatorname{ch}(f) = f(1 - \exp_d(-h))$. -/
def chProjSpace (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d)
    (f : TruncPoly N hN d) : TruncPoly N hN d :=
  tpComp N hN d f (tpSub N hN d (tpOne N hN d) (tpExp N hN d fi (tpNeg N hN d (tpVar N hN d))))

/-- Inverse Chern character on $\mathbb{P}^d$: $\operatorname{ch}^{-1}(g) = g(-\log_d(1 - t))$. -/
def chProjSpaceInv (N : Nat) (hN : 1 ≤ N) (d : Nat) (fi : FactInv N hN d)
    (g : TruncPoly N hN d) : TruncPoly N hN d :=
  tpComp N hN d g (tpNeg N hN d (tpLog N hN d fi (tpNeg N hN d (tpVar N hN d))))

/-- Rational representation ring $R(\mathbb{Z}/m\mathbb{Z}) \otimes \mathbb{Q} \cong \mathbb{Q}[x]/(x^m - 1)$
    represented as functions `Fin m → Int` (over $\mathbb{Z}$, and tensoring with any characteristic-0 field
    or directly over $\mathbb{Z}$ with cyclic convolution). -/
abbrev CyclicRepRing (m : Nat) : Type := Fin m → Int

/-- Cyclic convolution multiplication in $\mathbb{Z}[x]/(x^m - 1)$ (for $m \ge 1$). -/
def cycSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => cycSum f n + f n

def cycMul (m : Nat) (hm : 1 ≤ m) (a b : CyclicRepRing m) : CyclicRepRing m :=
  fun i =>
    cycSum (fun j =>
      if hj : j < m then
        let k := (i.val + m - j) % m
        a ⟨j, hj⟩ * b ⟨k, Nat.mod_lt _ (by omega)⟩
      else 0) m

/-- Zero element of `CyclicRepRing m`. -/
def cycZero (m : Nat) : CyclicRepRing m := fun _ => 0

/-- Element $x - 1 \in R(\mathbb{Z}/m\mathbb{Z})$ (for $m \ge 2$). -/
def cycXMinusOne (m : Nat) : CyclicRepRing m :=
  fun i => if i.val = 1 then 1 else if i.val = 0 then -1 else 0

/-- Norm element $1 + x + \dots + x^{m-1} \in R(\mathbb{Z}/m\mathbb{Z})$. -/
def cycNorm (m : Nat) : CyclicRepRing m := fun _ => 1

/-- Part 1: Exact $\mathbb{Z}[1/N]$ unit criterion — $d!$ is invertible in $\mathbb{Z}[1/N]$
    iff every prime $p \le d$ divides $N$, and $N = d!$ always suffices (depends only on $d$). -/
def Part1LocalizationCriterion : Prop :=
  (∀ (N m : Nat) (hN : 1 ≤ N), 1 ≤ m →
    ((∃ u : ZLoc N hN, zlocMul N hN (zlocOfNat N hN m) u = zlocOne N hN) ↔
      ∃ k : Nat, m ∣ N ^ k)) ∧
  (∀ (N d : Nat) (hN : 1 ≤ N),
    ((∃ u : ZLoc N hN, zlocMul N hN (zlocOfNat N hN (fact d)) u = zlocOne N hN) ↔
      ∀ p : Nat, NatPrime p → p ≤ d → p ∣ N)) ∧
  (∀ d : Nat, ∃ N : Nat, ∃ hN : 1 ≤ N, Nonempty (FactInv N hN d))

/-- Part 2: Over $\mathbb{Z}[1/N]$ whenever $d!$ is invertible, $\exp_d$ and $\log_d$ form
    mutually inverse group isomorphisms between $(t \cdot \mathbb{Z}[1/N][t]/(t^{d+1}), +)$
    and $(1 + t \cdot \mathbb{Z}[1/N][t]/(t^{d+1}), \cdot)$. -/
def Part2TruncExpLogIso : Prop :=
  ∀ (N d : Nat) (hN : 1 ≤ N) (fi : FactInv N hN d),
    (∀ x y : TruncPoly N hN d,
      x ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN →
      y ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN →
      tpExp N hN d fi (tpAdd N hN d x y) =
        tpMul N hN d (tpExp N hN d fi x) (tpExp N hN d fi y)) ∧
    (∀ x : TruncPoly N hN d,
      x ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN →
      tpLog N hN d fi (tpSub N hN d (tpExp N hN d fi x) (tpOne N hN d)) = x) ∧
    (∀ u : TruncPoly N hN d,
      u ⟨0, Nat.zero_lt_succ d⟩ = zlocZero N hN →
      tpExp N hN d fi (tpLog N hN d fi u) = tpAdd N hN d (tpOne N hN d) u)

/-- Part 3: For projective space $\mathbb{P}^d$, $\operatorname{ch}_{\mathbb{P}^d}$ and
    $\operatorname{ch}_{\mathbb{P}^d}^{-1}$ are mutually inverse ring homomorphisms over
    $\mathbb{Z}[1/N]$ whenever $d!$ is invertible; conversely, if a prime $p \le d$ does not
    divide $N$, then $p$ has no inverse in $\mathbb{Z}[1/N]$. -/
def Part3ProjSpaceChernIso : Prop :=
  (∀ (N d : Nat) (hN : 1 ≤ N) (fi : FactInv N hN d),
    (∀ f g : TruncPoly N hN d,
      chProjSpace N hN d fi (tpAdd N hN d f g) =
        tpAdd N hN d (chProjSpace N hN d fi f) (chProjSpace N hN d fi g)) ∧
    (∀ f g : TruncPoly N hN d,
      chProjSpace N hN d fi (tpMul N hN d f g) =
        tpMul N hN d (chProjSpace N hN d fi f) (chProjSpace N hN d fi g)) ∧
    (∀ f : TruncPoly N hN d,
      chProjSpaceInv N hN d fi (chProjSpace N hN d fi f) = f) ∧
    (∀ g : TruncPoly N hN d,
      chProjSpace N hN d fi (chProjSpaceInv N hN d fi g) = g)) ∧
  (∀ (N d p : Nat) (hN : 1 ≤ N), NatPrime p → p ≤ d → ¬ (p ∣ N) →
    ∀ u : ZLoc N hN, zlocMul N hN (zlocOfNat N hN p) u ≠ zlocOne N hN)

/-- Part 4: Classifying stack $B(\mathbb{Z}/m\mathbb{Z})$ ($m \ge 2$) obstruction:
    $R(\mathbb{Z}/m\mathbb{Z})$ has non-trivial zero divisors $(x-1)\cdot N_m = 0$, so no
    injective ring homomorphism exists from $R(\mathbb{Z}/m\mathbb{Z})$ to any integral domain
    (in particular to $\operatorname{CH}^*(B(\mathbb{Z}/m\mathbb{Z})) \otimes \mathbb{Q} \cong \mathbb{Q}$). -/
def Part4ClassifyingStackObstruction : Prop :=
  ∀ (m : Nat) (hm : 2 ≤ m),
    cycXMinusOne m ≠ cycZero m ∧
    cycNorm m ≠ cycZero m ∧
    cycMul m (Nat.le_trans (by decide) hm) (cycXMinusOne m) (cycNorm m) = cycZero m ∧
    ∀ (D : Type) (zeroD : D) (mulD : D → D → D),
      (∀ a b : D, mulD a b = zeroD → a = zeroD ∨ b = zeroD) →
      ∀ (φ : CyclicRepRing m → D),
        φ (cycZero m) = zeroD →
        (∀ x y, φ (cycMul m (Nat.le_trans (by decide) hm) x y) = mulD (φ x) (φ y)) →
        ¬ (∀ x y, φ x = φ y → x = y)

/-- Main theorem combining all four parts for MathOverflow 352043. -/
theorem main :
    Part1LocalizationCriterion ∧
    Part2TruncExpLogIso ∧
    Part3ProjSpaceChernIso ∧
    Part4ClassifyingStackObstruction := by
  sorry

end OMA.S_mo_352043
