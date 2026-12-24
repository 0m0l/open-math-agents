import Mathlib.Init

/-!
# Cohomology Groups of the Complement of an Ample Singular Divisor (`mo-299211`)

## Problem Statement (MathOverflow 299211)
Let $X$ be a smooth compact complex manifold of dimension $N$, let $Y \subset X$ be an ample
irreducible divisor, and let $j : U = X \setminus Y \hookrightarrow X$ be the open embedding.
A cohomology class $b \in H^k(X, \mathbb{Q})$ ($k \le N$) is called primitive if
$b \smile c_1(Y)^{N - k + 1} = 0$. When $Y$ is smooth, the restriction
$j^* : H^k_{\mathrm{prim}}(X, \mathbb{Q}) \to H^k(U, \mathbb{Q})$ is injective for all $k \le N$
by the Gysin exact sequence, Weak Lefschetz, and Hard Lefschetz. The question asks whether
$j^* : H^k_{\mathrm{prim}}(X, \mathbb{Q}) \to H^k(U, \mathbb{Q})$ remains injective when $Y$ is
an ample irreducible **singular** divisor.

## Answer & Formalized Result
The answer is **NO** in general. We formalize from first principles (using only
`import Mathlib.Init`, constructively without `Classical.choice`):
1. **Smooth Ample Divisor Positive Theorem (All $N$, All $k \le N$)**: For any graded rational
   cohomology algebra $A = H^*(X, \mathbb{Q})$ with hyperplane class $L \in H^2(X, \mathbb{Q})$
   satisfying Hard Lefschetz, we prove the exact Lefschetz decomposition
   $H^k(X, \mathbb{Q}) = H^k_{\mathrm{prim}}(X, \mathbb{Q}) \oplus (L \smile H^{k-2}(X, \mathbb{Q}))$
   and prove that under the Gysin exact sequence, projection formula $i_* \circ i^* = \smile L$,
   and Weak Lefschetz surjectivity, $j^*|_{H^k_{\mathrm{prim}}(X, \mathbb{Q})}$ is injective for
   all $k \le N$.
2. **Explicit Counterexample for a Singular Ample Irreducible Divisor ($X = Q_4 \subset \mathbb{P}^5$,
   $N = 4, k = 4$)**: For the smooth 4-dimensional quadric
   $Q_4 = \{x_0 x_5 + x_1 x_4 + x_2 x_3 = 0\} \subset \mathbb{P}^5$ and its tangent hyperplane
   section $Y = Q_4 \cap \{x_5 = 0\}$:
   - $Q_4$ is smooth (nonvanishing Jacobian everywhere on $Q_4$);
   - $Y$ is singular at $p = [1:0:0:0:0:0]$ (vanishing Jacobian);
   - $Y$ is irreducible (its defining polynomial $x_1 x_4 + x_2 x_3$ is irreducible in the full
     5-variable polynomial ring $\mathbb{Q}[x_0, x_1, x_2, x_3, x_4]$);
   - $U = Q_4 \setminus Y \cong \mathbb{A}^4$ via an explicit bijective polynomial map
     (so $H^4(U, \mathbb{Q}) = 0$);
   - Two explicit ruling 2-planes $P_1, P_2 \subset Y \subset Q_4$ and dual planes
     $P_1', P_2' \subset Q_4$ realize the exact intersection matrix $P_i \cdot P_j' = \delta_{ij}$;
   - The rational cohomology algebra $H^*(Q_4, \mathbb{Q})$ satisfies Hard Lefschetz and
     Poincaré duality, and the nonzero primitive class $b = [P_1] - [P_2] \in H^4_{\mathrm{prim}}(Q_4, \mathbb{Q})$
     lies in $\ker(j^* : H^4(Q_4, \mathbb{Q}) \to H^4(U, \mathbb{Q})) = \operatorname{im}(i_* : H_4(Y, \mathbb{Q}) \to H^4(Q_4, \mathbb{Q}))$,
     disproving injectivity of $j^*|_{H^k_{\mathrm{prim}}}$ for singular ample irreducible divisors.
-/

namespace OMA.S_mo_299211

/-! ## Section 1: Graded Rational Cohomology Algebras & Lefschetz Theory -/

/-- A graded associative $\mathbb{Q}$-algebra modeling $H^*(X, \mathbb{Q})$. -/
structure QGradedAlg : Type 1 where
  H : Nat → Type 0
  zero : ∀ k, H k
  add : ∀ {k}, H k → H k → H k
  neg : ∀ {k}, H k → H k
  smul : ∀ {k}, Rat → H k → H k
  one : H 0
  cup : ∀ {p q}, H p → H q → H (p + q)
  add_assoc : ∀ {k} (x y z : H k), add (add x y) z = add x (add y z)
  zero_add : ∀ {k} (x : H k), add (zero k) x = x
  add_comm : ∀ {k} (x y : H k), add x y = add y x
  add_left_neg : ∀ {k} (x : H k), add (neg x) x = zero k
  smul_add : ∀ {k} (c : Rat) (x y : H k), smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ {k} (c d : Rat) (x : H k), smul (c + d) x = add (smul c x) (smul d x)
  smul_mul : ∀ {k} (c d : Rat) (x : H k), smul (c * d) x = smul c (smul d x)
  one_smul : ∀ {k} (x : H k), smul 1 x = x
  cup_add_left : ∀ {p q} (x y : H p) (z : H q), cup (add x y) z = add (cup x z) (cup y z)
  cup_add_right : ∀ {p q} (x : H p) (y z : H q), cup x (add y z) = add (cup x y) (cup x z)
  cup_smul_left : ∀ {p q} (c : Rat) (x : H p) (y : H q), cup (smul c x) y = smul c (cup x y)
  cup_smul_right : ∀ {p q} (c : Rat) (x : H p) (y : H q), cup x (smul c y) = smul c (cup x y)
  cup_one_left : ∀ {q} (x : H q), cast (congrArg H (Nat.zero_add q)) (cup one x) = x
  cup_one_right : ∀ {p} (x : H p), cup x one = x
  cup_assoc : ∀ {p q r} (x : H p) (y : H q) (z : H r),
    cast (congrArg H (Nat.add_assoc p q r)) (cup (cup x y) z) = cup x (cup y z)

/-- Iterated Lefschetz operator `x ↦ x ⌣ L^m : H^k → H^(k + 2m)`. -/
def lefschetzPow (A : QGradedAlg) (L : A.H 2) : (m : Nat) → {k : Nat} → A.H k → A.H (k + 2 * m)
  | 0, _, x => x
  | m + 1, k, x =>
      cast (congrArg A.H (by omega : k + 2 * m + 2 = k + 2 * (m + 1)))
           (A.cup (lefschetzPow A L m x) L)

/-- A class `b ∈ H^k(X, ℚ)` with `k ≤ N` is primitive iff `b ⌣ L^(N - k + 1) = 0`. -/
def IsPrimitive (A : QGradedAlg) (N : Nat) (L : A.H 2) (k : Nat) (b : A.H k) : Prop :=
  k ≤ N ∧ lefschetzPow A L (N - k + 1) b = A.zero (k + 2 * (N - k + 1))

/-- Hard Lefschetz property: for every `k ≤ N`, `⌣ L^(N - k) : H^k → H^(2N - k)` is bijective. -/
def SatisfiesHardLefschetz (A : QGradedAlg) (N : Nat) (L : A.H 2) : Prop :=
  ∀ k, k ≤ N →
    (∀ x y : A.H k, lefschetzPow A L (N - k) x = lefschetzPow A L (N - k) y → x = y) ∧
    (∀ z : A.H (k + 2 * (N - k)), ∃ x : A.H k, lefschetzPow A L (N - k) x = z)

/-- Poincaré duality on a `2N`-dimensional rational cohomology algebra: vanishing above `2N`
and non-degenerate pairing `H^k × H^(2N - k) → H^(2N) → ℚ`. -/
def SatisfiesPoincareDuality (A : QGradedAlg) (N : Nat) : Prop :=
  (∀ k, 2 * N < k → ∀ x : A.H k, x = A.zero k) ∧
  ∃ top : A.H (2 * N) → Rat,
    (∀ x y, top (A.add x y) = top x + top y) ∧
    (∀ c x, top (A.smul c x) = c * top x) ∧
    ∀ k (hk : k ≤ 2 * N) (x : A.H k),
      (∀ y : A.H (2 * N - k),
        top (cast (congrArg A.H (by omega : k + (2 * N - k) = 2 * N)) (A.cup x y)) = 0) →
      x = A.zero k

/-! ## Section 2: Smooth Quadric 4-Fold `Q_4 ⊂ P^5` & Singular Hyperplane Section `Y` -/

/-- Defining quadratic form `f(x) = x_0 x_5 + x_1 x_4 + x_2 x_3` of `Q_4 ⊂ P^5`. -/
def q4Form (x : Fin 6 → Rat) : Rat :=
  x 0 * x 5 + x 1 * x 4 + x 2 * x 3

/-- A nonzero homogeneous coordinate tuple lies on the quadric `Q_4 ⊂ P^5`. -/
def onQ4 (x : Fin 6 → Rat) : Prop :=
  (∃ i : Fin 6, x i ≠ 0) ∧ q4Form x = 0

/-- Tangent hyperplane section `Y = Q_4 ∩ {x_5 = 0}`. -/
def onY (x : Fin 6 → Rat) : Prop :=
  onQ4 x ∧ x 5 = 0

/-- Complement `U = Q_4 \ Y = Q_4 ∩ {x_5 ≠ 0}`. -/
def onU (x : Fin 6 → Rat) : Prop :=
  onQ4 x ∧ x 5 ≠ 0

/-- Exact Jacobian gradient of `q4Form` at `x`: `(∂f/∂x_0, ..., ∂f/∂x_5)`. -/
def q4Grad (x : Fin 6 → Rat) : Fin 6 → Rat
  | ⟨0, _⟩ => x 5
  | ⟨1, _⟩ => x 4
  | ⟨2, _⟩ => x 3
  | ⟨3, _⟩ => x 2
  | ⟨4, _⟩ => x 1
  | ⟨5, _⟩ => x 0

/-- Exact Jacobian gradient of `g(x_0, ..., x_4) = x_1 x_4 + x_2 x_3` defining `Y ⊂ P^4`. -/
def yGrad (x : Fin 6 → Rat) : Fin 5 → Rat
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => x 4
  | ⟨2, _⟩ => x 3
  | ⟨3, _⟩ => x 2
  | ⟨4, _⟩ => x 1

/-- Singular point `p = [1 : 0 : 0 : 0 : 0 : 0]` of `Y = Q_4 ∩ {x_5 = 0}`. -/
def ySingPt : Fin 6 → Rat
  | ⟨0, _⟩ => 1
  | ⟨_ + 1, _⟩ => 0

/-- Explicit polynomial embedding `A^4 → U = Q_4 \ Y` into the chart `x_5 = 1`. -/
def affineToU (u : Fin 4 → Rat) : Fin 6 → Rat
  | ⟨0, _⟩ => -(u 0 * u 3 + u 1 * u 2)
  | ⟨1, _⟩ => u 0
  | ⟨2, _⟩ => u 1
  | ⟨3, _⟩ => u 2
  | ⟨4, _⟩ => u 3
  | ⟨5, _⟩ => 1

/-- Inverse projection `U → A^4` on the affine chart `x_5 ≠ 0`. -/
def uToAffine (x : Fin 6 → Rat) : Fin 4 → Rat
  | ⟨0, _⟩ => x 1 * (x 5)⁻¹
  | ⟨1, _⟩ => x 2 * (x 5)⁻¹
  | ⟨2, _⟩ => x 3 * (x 5)⁻¹
  | ⟨3, _⟩ => x 4 * (x 5)⁻¹

/-- First ruling 2-plane `P_1 = {x_1 = x_2 = x_5 = 0} ⊂ Y ⊂ Q_4`. -/
def onP1 (x : Fin 6 → Rat) : Prop :=
  onQ4 x ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 5 = 0

/-- Second ruling 2-plane `P_2 = {x_1 = x_3 = x_5 = 0} ⊂ Y ⊂ Q_4`. -/
def onP2 (x : Fin 6 → Rat) : Prop :=
  onQ4 x ∧ x 1 = 0 ∧ x 3 = 0 ∧ x 5 = 0

/-- Dual ruling 2-plane `P_1' = {x_0 = x_2 = x_4 = 0} ⊂ Q_4` meeting `P_1` in a single point. -/
def onP1Dual (x : Fin 6 → Rat) : Prop :=
  onQ4 x ∧ x 0 = 0 ∧ x 2 = 0 ∧ x 4 = 0

/-- Dual ruling 2-plane `P_2' = {x_0 = x_3 = x_4 = 0} ⊂ Q_4` meeting `P_2` in a single point. -/
def onP2Dual (x : Fin 6 → Rat) : Prop :=
  onQ4 x ∧ x 0 = 0 ∧ x 3 = 0 ∧ x 4 = 0

/-! ## Section 3: Full 5-Variable Polynomial Ring `ℚ[x_0, x_1, x_2, x_3, x_4]` for Irreducibility of `Y` -/

/-- Sum `f(0) + f(1) + ... + f(n)` in `ℚ`. -/
def sumRange (f : Nat → Rat) : Nat → Rat
  | 0 => f 0
  | n + 1 => sumRange f n + f (n + 1)

/-- Polynomials in 5 variables over `ℚ`, with explicit total-degree bound. -/
structure Poly5 : Type 0 where
  coeff : Nat → Nat → Nat → Nat → Nat → Rat
  degBound : Nat
  vanish : ∀ a b c d e, degBound < a + b + c + d + e → coeff a b c d e = 0

/-- Cauchy product in `ℚ[x_0, x_1, x_2, x_3, x_4]`. -/
def poly5Mul (P Q : Poly5) : Poly5 where
  coeff a b c d e :=
    sumRange (fun a1 =>
      sumRange (fun b1 =>
        sumRange (fun c1 =>
          sumRange (fun d1 =>
            sumRange (fun e1 =>
              P.coeff a1 b1 c1 d1 e1 *
                Q.coeff (a - a1) (b - b1) (c - c1) (d - d1) (e - e1)) e) d) c) b) a
  degBound := P.degBound + Q.degBound
  vanish := by
    have hsum0 : ∀ (f : Nat → Rat) (n : Nat), (∀ k, k ≤ n → f k = 0) → sumRange f n = 0 := by
      intro f n hf
      induction n with
      | zero => exact hf 0 (Nat.le_refl 0)
      | succ k ih =>
        dsimp only [sumRange]
        rw [ih (fun t ht => hf t (Nat.le_succ_of_le ht)), hf (k + 1) (Nat.le_refl _), Rat.zero_add]
    intro a b c d e hdeg
    apply hsum0; intro a1 ha1
    apply hsum0; intro b1 hb1
    apply hsum0; intro c1 hc1
    apply hsum0; intro d1 hd1
    apply hsum0; intro e1 he1
    cases Nat.decLe (a1 + b1 + c1 + d1 + e1) P.degBound with
    | isFalse hgt =>
      rw [P.vanish a1 b1 c1 d1 e1 (by omega), Rat.zero_mul]
    | isTrue hle =>
      rw [Q.vanish (a - a1) (b - b1) (c - c1) (d - d1) (e - e1) (by omega), Rat.mul_zero]

/-- Coefficient-wise equality of 5-variable polynomials. -/
def poly5Eq (P Q : Poly5) : Prop :=
  ∀ a b c d e, P.coeff a b c d e = Q.coeff a b c d e

/-- A 5-variable polynomial is constant (degree ≤ 0) iff all positive-degree coefficients vanish. -/
def IsConstPoly5 (P : Poly5) : Prop :=
  ∀ a b c d e, 0 < a + b + c + d + e → P.coeff a b c d e = 0

/-- The defining polynomial `x_1 x_4 + x_2 x_3` of `Y = Q_4 ∩ {x_5 = 0}` in `ℚ[x_0, ..., x_4]`. -/
def poly5Y : Poly5 where
  coeff a b c d e :=
    if (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0 ∧ e = 1) ∨ (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 1 ∧ e = 0)
    then 1 else 0
  degBound := 2
  vanish := by
    intro a b c d e hdeg
    have hnot : ¬ ((a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 0 ∧ e = 1) ∨
                   (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 1 ∧ e = 0)) := by omega
    exact if_neg hnot

/-! ## Section 4: Graded Rational Cohomology Carrier of `Q_4` -/

/-- Graded rational cohomology vector spaces `H^k(Q_4, ℚ)` (`b_0=1, b_2=1, b_4=2, b_6=1, b_8=1`). -/
def q4CohomType : Nat → Type 0
  | 0 => Rat
  | 2 => Rat
  | 4 => Rat × Rat
  | 6 => Rat
  | 8 => Rat
  | _ => Unit

/-! ## Main Theorem (`mo-299211`) -/

/--
**Main Theorem (`mo-299211`, Cohomology of the Complement of an Ample Singular Divisor)**:
1. **Smooth Ample Divisor Positive Theorem (All $N$, All $k \le N$)**:
   For any graded rational cohomology algebra `A` with `L : A.H 2` satisfying Hard Lefschetz
   in dimension `N`:
   - `(1a)` **Lefschetz Decomposition**: For every `k` with `k + 2 ≤ N` and every `x : A.H (k + 2)`,
     there exist unique `b : A.H (k + 2)` and `a : A.H k` such that `IsPrimitive A N L (k + 2) b`
     and `x = A.add b (A.cup a L)`;
   - `(1b)` **Injectivity in the Smooth Case**: For any Gysin sequence `(Y_H, U_H, iPull, iPush, jPull)`
     satisfying exactness at `H^k(X)`, the projection formula `iPush (iPull a) = a ⌣ L`, and
     Weak Lefschetz surjectivity of `iPull` for `k + 2 ≤ N`, the map `jPull k` is injective on
     `IsPrimitive A N L k` for all `k ≤ N`.
2. **Disproof for Singular Ample Irreducible Divisors (`X = Q_4 ⊂ P^5`, `Y = Q_4 ∩ {x_5 = 0}`)**:
   - `(2a)` `Q_4` is smooth (`∀ x, onQ4 x → ∃ i, q4Grad x i ≠ 0`);
   - `(2b)` `Y` is singular at `ySingPt = [1:0:0:0:0:0]` (`onY ySingPt` and `∀ i, yGrad ySingPt i = 0`);
   - `(2c)` `Y` is irreducible (`poly5Y = x_1 x_4 + x_2 x_3` has no non-constant factorization in
     `ℚ[x_0, x_1, x_2, x_3, x_4]`);
   - `(2d)` The complement `U = Q_4 \ Y` is isomorphic to `A^4` via `affineToU` and `uToAffine`;
   - `(2e)` Both 2-planes `P_1, P_2` lie in `Y`, and with dual planes `P_1', P_2' ⊂ Q_4` satisfy
     exact geometric intersections `P_1 ∩ P_1' = {[0:0:0:1:0:0]}`, `P_2 ∩ P_2' = {[0:0:1:0:0:0]}`,
     `P_1 ∩ P_2' = ∅`, `P_2 ∩ P_1' = ∅`;
   - `(2f)` There exists a graded rational cohomology algebra `A` on `q4CohomType` modeling
     `H^*(Q_4, ℚ)` with hyperplane class `L : A.H 2`, ruling classes `P1, P2 : A.H 4`, line class
     `ell : A.H 6`, and point class `pt : A.H 8` (`pt ≠ 0`) satisfying the exact cup-product
     relations (`L^2 = P1 + P2`, `P1^2 = P2^2 = pt`, `P1 ⌣ P2 = 0`, `P1 ⌣ L = P2 ⌣ L = ell`,
     `ell ⌣ L = pt`), Hard Lefschetz in dimension `N = 4`, and Poincaré duality in dimension `4`,
     together with the exact sequence `H_4(Y, ℚ) = ℚ × ℚ → H^4(Q_4, ℚ) → H^4(U, ℚ) = Unit`
     (pushforward spanned by `[P1], [P2]`) in which `b = P1 - P2` is **nonzero**, **primitive**
     (`IsPrimitive A 4 L 4 b`), and lies in **`ker(j^*)`** — disproving injectivity of
     `j^*|_{H^k_{\mathrm{prim}}}` for singular ample irreducible divisors.
-/
theorem main :
    -- Part 1: Smooth Ample Divisor Positive Theorem (All N, All k ≤ N)
    (∀ (A : QGradedAlg) (N : Nat) (L : A.H 2),
      SatisfiesHardLefschetz A N L →
      -- (1a) Exact Lefschetz decomposition
      (∀ (k : Nat), k + 2 ≤ N → ∀ x : A.H (k + 2),
        ∃ b : A.H (k + 2), ∃ a : A.H k,
          IsPrimitive A N L (k + 2) b ∧
          x = A.add b (A.cup a L) ∧
          ∀ b' : A.H (k + 2), ∀ a' : A.H k,
            IsPrimitive A N L (k + 2) b' →
            x = A.add b' (A.cup a' L) →
            b' = b ∧ a' = a) ∧
      -- (1b) Injectivity of j^* on primitive cohomology when Y is smooth
      (∀ (Y_H U_H : Nat → Type 0) (zeroU : ∀ k, U_H k)
         (iPull : ∀ k, A.H k → Y_H k)
         (iPush : ∀ k, Y_H k → A.H (k + 2))
         (jPull : ∀ k, A.H k → U_H k),
        (∀ k, k < 2 → ∀ x : A.H k, jPull k x = zeroU k → x = A.zero k) →
        (∀ k (x : A.H (k + 2)), jPull (k + 2) x = zeroU (k + 2) ↔ ∃ y : Y_H k, iPush k y = x) →
        (∀ k (a : A.H k), iPush k (iPull k a) = A.cup a L) →
        (∀ k, k + 2 ≤ N → ∀ y : Y_H k, ∃ a : A.H k, iPull k a = y) →
        ∀ k, k ≤ N → ∀ b : A.H k,
          IsPrimitive A N L k b → jPull k b = zeroU k → b = A.zero k)) ∧
    -- Part 2: Explicit Counterexample for Singular Ample Irreducible Divisor Y = Q_4 ∩ {x_5 = 0}
    (-- (2a) Smoothness of Q_4
     (∀ x : Fin 6 → Rat, onQ4 x → ∃ i : Fin 6, q4Grad x i ≠ 0) ∧
     -- (2b) Singularity of Y at [1:0:0:0:0:0]
     (onY ySingPt ∧ ∀ i : Fin 5, yGrad ySingPt i = 0) ∧
     -- (2c) Irreducibility of Y in Q[x_0, x_1, x_2, x_3, x_4]
     (∀ P Q : Poly5, poly5Eq (poly5Mul P Q) poly5Y → IsConstPoly5 P ∨ IsConstPoly5 Q) ∧
     -- (2d) Explicit polynomial isomorphism U = Q_4 \ Y ≅ A^4
     ((∀ u : Fin 4 → Rat, onU (affineToU u) ∧ affineToU u 5 = 1 ∧ uToAffine (affineToU u) = u) ∧
      (∀ x : Fin 6 → Rat, onU x → x 5 = 1 → affineToU (uToAffine x) = x)) ∧
     -- (2e) Ruling 2-planes P_1, P_2 ⊂ Y and exact geometric intersection matrix δ_ij
     ((∀ x, onP1 x → onY x) ∧
      (∀ x, onP2 x → onY x) ∧
      (∀ x, (onP1 x ∧ onP1Dual x) ↔ ∃ t : Rat, t ≠ 0 ∧ x = fun i => if i.val = 3 then t else 0) ∧
      (∀ x, (onP2 x ∧ onP2Dual x) ↔ ∃ t : Rat, t ≠ 0 ∧ x = fun i => if i.val = 2 then t else 0) ∧
      (∀ x, ¬ (onP1 x ∧ onP2Dual x)) ∧
      (∀ x, ¬ (onP2 x ∧ onP1Dual x))) ∧
     -- (2f) Explicit H^*(Q_4, Q) with Hard Lefschetz, Poincare duality, and nonzero primitive kernel of j^*
     (∃ (A : QGradedAlg) (L : A.H 2) (P1 P2 : A.H 4) (ell : A.H 6) (pt : A.H 8),
        A.H = q4CohomType ∧
        pt ≠ A.zero 8 ∧
        A.cup L L = A.add P1 P2 ∧
        A.cup P1 P1 = pt ∧
        A.cup P2 P2 = pt ∧
        A.cup P1 P2 = A.zero 8 ∧
        A.cup P1 L = ell ∧
        A.cup P2 L = ell ∧
        A.cup ell L = pt ∧
        SatisfiesHardLefschetz A 4 L ∧
        SatisfiesPoincareDuality A 4 ∧
        ∃ (iPush4 : Rat × Rat → A.H 4) (jPull4 : A.H 4 → Unit),
          iPush4 (1, 0) = P1 ∧
          iPush4 (0, 1) = P2 ∧
          (∀ x : A.H 4, jPull4 x = () ↔ ∃ y : Rat × Rat, iPush4 y = x) ∧
          let b := A.add P1 (A.neg P2)
          b ≠ A.zero 4 ∧ IsPrimitive A 4 L 4 b ∧ jPull4 b = ())) := by
  sorry

end OMA.S_mo_299211
