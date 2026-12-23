import Mathlib.Init

namespace OMA.S_mo_463421

/-!
# Finding Relations of Cluster-Tilted Algebras (`mo-463421`)

First-principles formalization of the Fomin–Zelevinsky quiver mutation calculus,
the Derksen–Weyman–Zelevinsky (DWZ) cyclic-derivative Jacobian ideal construction
that extracts minimal relations directly from a mutated quiver's potential, and
the canonical type-$A_3$ cluster-tilted Jacobian algebra $K Q_\Delta / \langle ba, cb, ac \rangle$:

1. **Fomin–Zelevinsky Quiver Mutation**:
   For any $n \in \mathbb{N}$ and skew-symmetric exchange matrix $B \in M_n(\mathbb{Z})$,
   the FZ mutation $\mu_k(B)$ preserves skew-symmetry, is involutive ($\mu_k(\mu_k(B)) = B$),
   and commutes on non-adjacent vertices ($B_{kl} = 0 \implies \mu_k(\mu_l(B)) = \mu_l(\mu_k(B))$).
   Moreover, mutating the linear $A_3$ quiver $0 \to 1 \to 2$ at vertex $1$ produces
   the oriented $3$-cycle quiver $Q_\Delta : 0 \to 2 \to 1 \to 0$.
2. **DWZ Cyclic Derivative & Jacobian Relation Extraction on General Quivers**:
   For any quiver $Q$, formal potential $W = \sum_i k_i c_i$, and arrow $e \in Q_1$,
   the cyclic derivative $\partial_e W$ is $\mathbb{Z}$-linear, invariant under cyclic
   rotation of cycles ($\partial_e(\rho(c)) = \partial_e(c)$), and on any oriented $3$-cycle
   $(e_1, e_2, e_3)$ of pairwise distinct arrows yields the exact minimal length-$2$
   zero relations $\partial_{e_1}(c) = [e_2, e_3]$, $\partial_{e_2}(c) = [e_3, e_1]$,
   $\partial_{e_3}(c) = [e_1, e_2]$, and $0$ for arrows outside the cycle.
3. **Canonical Type-$A_3$ Cluster-Tilted Jacobian Algebra $A_\Delta$**:
   Over any commutative ring $K$, the quotient $A_\Delta = K Q_\Delta / \langle ba, cb, ac \rangle$
   is a unital associative $K$-algebra of rank $6$ satisfying the exact Jacobian relations
   $ba = cb = ac = 0$, admits a non-degenerate associative Frobenius bilinear form with
   order-$3$ Nakayama algebra automorphism $\nu$ ($\lambda(xy) = \lambda(\nu(y)x)$),
   proving self-injectivity ($0$- and $1$-Iwanaga–Gorenstein), and has Cartan determinant
   $\det(C_\Delta) = 2 \ne \pm 1$ (in contrast to $\det(C_{A_3}) = 1$).
-/

/-- An `n × n` integer exchange matrix representing a 2-acyclic quiver. -/
abbrev ExchangeMatrix (n : Nat) := Fin n → Fin n → Int

/-- Skew-symmetry of an integer exchange matrix (`B i i = 0` and `B j i = - B i j`). -/
def IsSkewSymm {n : Nat} (B : ExchangeMatrix n) : Prop :=
  (∀ i : Fin n, B i i = 0) ∧ (∀ i j : Fin n, B j i = - B i j)

/-- The signed Fomin–Zelevinsky mutation increment `sgn(a) * max(0, a * b)`. -/
def fzDelta (a b : Int) : Int :=
  if 0 < a ∧ 0 < b then a * b
  else if a < 0 ∧ b < 0 then -(a * b)
  else 0

/-- Fomin–Zelevinsky quiver mutation `μ_k(B)` at vertex `k : Fin n`. -/
def mutate {n : Nat} (k : Fin n) (B : ExchangeMatrix n) : ExchangeMatrix n :=
  fun i j =>
    if i = k ∨ j = k then - B i j
    else B i j + fzDelta (B i k) (B k j)

/-- Exchange matrix of the linear `A_3` quiver `0 → 1 → 2`. -/
def matA3 : ExchangeMatrix 3
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => -1
  | ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => -1
  | _, _ => 0

/-- Exchange matrix of the oriented `3`-cycle quiver `0 → 2 → 1 → 0`. -/
def matCycle3 : ExchangeMatrix 3
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => -1
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨2, _⟩ => -1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => -1
  | _, _ => 0

/-- A quiver `(V, E, src, tgt)` with decidable arrow equality. -/
structure Quiver where
  V : Type
  E : Type
  src : E → V
  tgt : E → V
  decE : DecidableEq E

/-- Single-step cyclic rotation of a list: `a :: rest ↦ rest ++ [a]`. -/
def rotate1 {α : Type} : List α → List α
  | [] => []
  | a :: rest => rest ++ [a]

/-- `n`-fold cyclic rotation of a list. -/
def rotateN {α : Type} : Nat → List α → List α
  | 0, l => l
  | n + 1, l => rotateN n (rotate1 l)

/-- Cyclic derivative `∂_e(c)` of a single cyclic word `c : List Q.E` at arrow `e : Q.E`,
evaluated as the integer coefficient of path `p : List Q.E`. -/
def cycleDeriv (Q : Quiver) (e : Q.E) (c : List Q.E) (p : List Q.E) : Int :=
  letI : DecidableEq Q.E := Q.decE
  ((List.range c.length).filter (fun i =>
    match rotateN i c with
    | a :: rest => decide (a = e ∧ rest = p)
    | [] => false)).length

/-- A formal integer potential on `Q`: a finite `ℤ`-linear combination of cyclic words. -/
abbrev Potential (Q : Quiver) := List (Int × List Q.E)

/-- Cyclic derivative `∂_e(W)` of a potential `W : Potential Q`, evaluated at path `p`. -/
def cyclicDeriv (Q : Quiver) (e : Q.E) (W : Potential Q) (p : List Q.E) : Int :=
  W.foldl (fun acc term => acc + term.1 * cycleDeriv Q e term.2 p) 0

/-- A small commutative unital ring. -/
structure CommRing1 where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- The canonical cluster-tilted Jacobian algebra
`A_Δ = K Q_Δ / ⟨ba, cb, ac⟩` of the oriented `3`-cycle `0 →a 1 →b 2 →c 0`. -/
structure Cycle3Alg (K : CommRing1) where
  e0 : K.Carrier
  e1 : K.Carrier
  e2 : K.Carrier
  a : K.Carrier
  b : K.Carrier
  c : K.Carrier

/-- Zero element of `A_Δ`. -/
def algZero (K : CommRing1) : Cycle3Alg K :=
  ⟨K.zero, K.zero, K.zero, K.zero, K.zero, K.zero⟩

/-- Multiplicative identity `1 = e_0 + e_1 + e_2` of `A_Δ`. -/
def algOne (K : CommRing1) : Cycle3Alg K :=
  ⟨K.one, K.one, K.one, K.zero, K.zero, K.zero⟩

/-- Addition in `A_Δ`. -/
def algAdd {K : CommRing1} (x y : Cycle3Alg K) : Cycle3Alg K :=
  ⟨K.add x.e0 y.e0, K.add x.e1 y.e1, K.add x.e2 y.e2,
   K.add x.a y.a, K.add x.b y.b, K.add x.c y.c⟩

/-- Multiplication in `A_Δ = K Q_Δ / ⟨ba, cb, ac⟩` (composition order: `a = e_1 a = a e_0`,
`b = e_2 b = b e_1`, `c = e_0 c = c e_2`, and all length-2 arrow products vanish). -/
def algMul {K : CommRing1} (x y : Cycle3Alg K) : Cycle3Alg K :=
  ⟨K.mul x.e0 y.e0,
   K.mul x.e1 y.e1,
   K.mul x.e2 y.e2,
   K.add (K.mul x.e1 y.a) (K.mul x.a y.e0),
   K.add (K.mul x.e2 y.b) (K.mul x.b y.e1),
   K.add (K.mul x.e0 y.c) (K.mul x.c y.e2)⟩

/-- Basis idempotents and arrow generators of `A_Δ`. -/
def algE0 (K : CommRing1) : Cycle3Alg K := ⟨K.one, K.zero, K.zero, K.zero, K.zero, K.zero⟩
def algE1 (K : CommRing1) : Cycle3Alg K := ⟨K.zero, K.one, K.zero, K.zero, K.zero, K.zero⟩
def algE2 (K : CommRing1) : Cycle3Alg K := ⟨K.zero, K.zero, K.one, K.zero, K.zero, K.zero⟩
def algA (K : CommRing1) : Cycle3Alg K := ⟨K.zero, K.zero, K.zero, K.one, K.zero, K.zero⟩
def algB (K : CommRing1) : Cycle3Alg K := ⟨K.zero, K.zero, K.zero, K.zero, K.one, K.zero⟩
def algC (K : CommRing1) : Cycle3Alg K := ⟨K.zero, K.zero, K.zero, K.zero, K.zero, K.one⟩

/-- The Frobenius linear functional `λ(x) = x_a + x_b + x_c` on `A_Δ`. -/
def frobForm {K : CommRing1} (x : Cycle3Alg K) : K.Carrier :=
  K.add (K.add x.a x.b) x.c

/-- The Nakayama automorphism `ν` of `A_Δ` (cyclic shift `e_0 → e_1 → e_2 → e_0`,
`a → b → c → a`). -/
def nakayama {K : CommRing1} (x : Cycle3Alg K) : Cycle3Alg K :=
  ⟨x.e2, x.e0, x.e1, x.c, x.a, x.b⟩

/-- Determinant of a `3 × 3` integer matrix. -/
def det3 (M : ExchangeMatrix 3) : Int :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1)
  - M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0)
  + M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

/-- Cartan matrix of `A_Δ`: entry `(i, j)` is `rank_K (e_i A_Δ e_j)`. -/
def cartanCycle3 : ExchangeMatrix 3
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 1
  | _, _ => 0

/-- Cartan matrix of the hereditary path algebra `K A_3` (`0 → 1 → 2`). -/
def cartanA3 : ExchangeMatrix 3
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨0, _⟩ => 1
  | ⟨2, _⟩, ⟨1, _⟩ => 1
  | ⟨2, _⟩, ⟨2, _⟩ => 1
  | _, _ => 0

/-- Main theorem for `mo-463421` (*Finding relations of cluster-tilted algebras*):
1. **Fomin–Zelevinsky Quiver Mutation Calculus**:
   - Skew-symmetry preservation, involutivity `μ_k(μ_k(B)) = B`, and commutativity
     `μ_k(μ_l(B)) = μ_l(μ_k(B))` whenever `B k l = 0`;
   - Mutating `matA3` at vertex `1` produces the oriented `3`-cycle `matCycle3`.
2. **DWZ Cyclic Derivative & 3-Cycle Jacobian Relation Extraction**:
   - Cyclic invariance `cycleDeriv Q e (rotate1 c) p = cycleDeriv Q e c p`;
   - Linearity (`cyclicDeriv` is additive under `++` and homogeneous under scaling);
   - Exact `3`-cycle relation extraction: for any pairwise distinct arrows `e1, e2, e3`,
     the cyclic derivatives of `[e1, e2, e3]` are precisely the three length-`2` paths
     `[e2, e3]`, `[e3, e1]`, `[e1, e2]` (and `0` for any other arrow).
3. **Canonical Cluster-Tilted Jacobian Algebra `A_Δ = K Q_Δ / ⟨ba, cb, ac⟩`**:
   - Associative unital algebra structure over every `CommRing1`, with orthogonal
     idempotents summing to `1` and exact Jacobian relations `ba = cb = ac = 0`;
   - Non-degenerate associative Frobenius form with order-`3` Nakayama algebra
     automorphism `ν` satisfying `frobForm (algMul x y) = frobForm (algMul (nakayama y) x)`;
   - Cartan determinant jump `det3 cartanCycle3 = 2` vs. `det3 cartanA3 = 1`. -/
theorem main :
    -- (1) Fomin–Zelevinsky quiver mutation calculus & A_3 ↦ Q_Δ
    ((∀ {n : Nat} (k : Fin n) (B : ExchangeMatrix n),
        IsSkewSymm B → IsSkewSymm (mutate k B)) ∧
      (∀ {n : Nat} (k : Fin n) (B : ExchangeMatrix n),
        IsSkewSymm B → mutate k (mutate k B) = B) ∧
      (∀ {n : Nat} (k l : Fin n) (B : ExchangeMatrix n),
        IsSkewSymm B → B k l = 0 → mutate k (mutate l B) = mutate l (mutate k B)) ∧
      (IsSkewSymm matA3 ∧ IsSkewSymm matCycle3 ∧ mutate ⟨1, by decide⟩ matA3 = matCycle3)) ∧
    -- (2) DWZ cyclic derivative: cyclic invariance, linearity, and 3-cycle relation extraction
    ((∀ (Q : Quiver) (e : Q.E) (c p : List Q.E),
        cycleDeriv Q e (rotate1 c) p = cycleDeriv Q e c p) ∧
      (∀ (Q : Quiver) (e : Q.E) (W₁ W₂ : Potential Q) (p : List Q.E),
        cyclicDeriv Q e (W₁ ++ W₂) p = cyclicDeriv Q e W₁ p + cyclicDeriv Q e W₂ p) ∧
      (∀ (Q : Quiver) (e : Q.E) (k : Int) (W : Potential Q) (p : List Q.E),
        cyclicDeriv Q e (W.map (fun t => (k * t.1, t.2))) p = k * cyclicDeriv Q e W p) ∧
      (∀ (Q : Quiver) (e1 e2 e3 : Q.E),
        e1 ≠ e2 → e2 ≠ e3 → e1 ≠ e3 →
        (cycleDeriv Q e1 [e1, e2, e3] [e2, e3] = 1 ∧
          ∀ p, p ≠ [e2, e3] → cycleDeriv Q e1 [e1, e2, e3] p = 0) ∧
        (cycleDeriv Q e2 [e1, e2, e3] [e3, e1] = 1 ∧
          ∀ p, p ≠ [e3, e1] → cycleDeriv Q e2 [e1, e2, e3] p = 0) ∧
        (cycleDeriv Q e3 [e1, e2, e3] [e1, e2] = 1 ∧
          ∀ p, p ≠ [e1, e2] → cycleDeriv Q e3 [e1, e2, e3] p = 0) ∧
        (∀ a p, a ≠ e1 → a ≠ e2 → a ≠ e3 → cycleDeriv Q a [e1, e2, e3] p = 0))) ∧
    -- (3) Cluster-tilted Jacobian algebra A_Δ: algebra axioms, Jacobian relations, Frobenius/Nakayama, Cartan det
    ((∀ (K : CommRing1),
        (∀ x y z : Cycle3Alg K, algMul (algMul x y) z = algMul x (algMul y z)) ∧
        (∀ x : Cycle3Alg K, algMul (algOne K) x = x ∧ algMul x (algOne K) = x) ∧
        (algAdd (algAdd (algE0 K) (algE1 K)) (algE2 K) = algOne K) ∧
        (algMul (algB K) (algA K) = algZero K ∧
         algMul (algC K) (algB K) = algZero K ∧
         algMul (algA K) (algC K) = algZero K) ∧
        (∀ x y : Cycle3Alg K, frobForm (algMul x y) = frobForm (algMul (nakayama y) x)) ∧
        (∀ x y : Cycle3Alg K, nakayama (algMul x y) = algMul (nakayama x) (nakayama y)) ∧
        (∀ x : Cycle3Alg K, nakayama (nakayama (nakayama x)) = x) ∧
        (∀ x : Cycle3Alg K, (∀ y : Cycle3Alg K, frobForm (algMul x y) = K.zero) → x = algZero K) ∧
        (∀ x : Cycle3Alg K, (∀ y : Cycle3Alg K, frobForm (algMul y x) = K.zero) → x = algZero K)) ∧
      (det3 cartanCycle3 = 2 ∧ det3 cartanA3 = 1)) := by
  sorry

end OMA.S_mo_463421
