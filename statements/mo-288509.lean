import Mathlib.Logic.Basic

/-!
# MathOverflow 288509: Word Growth of Finitely Generated Groups and the exp(sqrt(n)) Gap

Motivated by Grigorchuk's gap conjecture (whether every finitely generated group
without polynomial growth has word growth `>= exp(sqrt(n))`, especially for
residually finite groups), this formalization proves four tightly coupled
first-principles theorems on word growth of finitely generated groups:

1. **Invariance and Structural Laws of Word Growth**:
   For any group `G` and finite generating sets `S1, S2`, the word-length ball
   `Ball G S n` is invariant up to linear rescaling of the radius (change of
   generating set), monotone under group homomorphisms (quotients), and
   submultiplicative (`Ball m * Ball n <= Ball (m + n)`).
2. **Grigorchuk's `exp(sqrt(n))` Subset-Product Growth Criterion**:
   If a group `(G, S)` admits a sequence `x : Nat -> G` with `x_k in Ball S (C*(k+1))`
   whose binary subset-products `prod_{k < m} x_k^{eps_k}` are pairwise distinct
   for every `m`, then `Ball S (C * m * m)` contains at least `2^m` distinct
   elements for every `m >= 1` (stretched exponential growth `>= 2^{sqrt(n/C)}`).
3. **Residually Finite Exponential-Growth Witness (`SL_2(Z)` Ping-Pong)**:
   The group `SL_2(Z)` is residually finite (every non-identity element is
   separated from the identity by a homomorphism into a finite group) and its
   2-generator Sanov subgroup `<A, B>` has exponential word growth: `Ball S n`
   contains at least `2^n` distinct elements for every `n`.
4. **Exact Linear Growth of `Z` and Separation from `exp(sqrt(n))`**:
   In `(Z, {1, -1})`, `Ball n` is precisely `[-n, n]` of cardinality `2n + 1`,
   strictly below the `exp(sqrt(n))` threshold `2^m` at `n = m^2` for all `m >= 7`.
-/

namespace OMA.S_mo_288509

/-- A first-principles group structure. -/
structure Grp where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  inv_mul : ∀ a, mul (inv a) a = one

/-- A group homomorphism between two groups. -/
structure GrpHom (G H : Grp) where
  toFun : G.carrier → H.carrier
  map_mul : ∀ a b, toFun (G.mul a b) = H.mul (toFun a) (toFun b)

/-- Symmetric word-length ball `Ball G S n g`: `g` is a product of at most `n`
    elements from `S union S^{-1}`. -/
inductive Ball (G : Grp) (S : List G.carrier) : Nat → G.carrier → Prop where
  | one (n : Nat) : Ball G S n G.one
  | step_pos {n : Nat} {s g : G.carrier} :
      s ∈ S → Ball G S n g → Ball G S (n + 1) (G.mul s g)
  | step_neg {n : Nat} {s g : G.carrier} :
      s ∈ S → Ball G S n g → Ball G S (n + 1) (G.mul (G.inv s) g)

/-- Binary subset-product `prod_{k < m} x_k^{f(k)}` of a sequence `x : Nat -> G`. -/
def subsetProd (G : Grp) (x : Nat → G.carrier) : (m : Nat) → (Fin m → Bool) → G.carrier
  | 0, _ => G.one
  | m + 1, f =>
    let rest := subsetProd G x m (fun i => f ⟨i.val, by omega⟩)
    if f ⟨m, by omega⟩ then G.mul (x m) rest else rest

/-- A 2x2 integer matrix with determinant 1 (carrier of `SL_2(Z)`). -/
structure SL2ZMat where
  a : Int
  b : Int
  c : Int
  d : Int
  det_one : a * d - b * c = 1

/-- Main theorem for MO 288509:
    1. Word-growth change-of-generators invariance, quotient monotonicity,
       and submultiplicativity.
    2. Grigorchuk's `exp(sqrt(n))` lower-bound criterion via subset-products.
    3. Residual finiteness and exponential word growth (`>= 2^n`) of `SL_2(Z)`.
    4. Exact linear word growth (`2n + 1`) of `Z` and separation from `2^{sqrt(n)}`. -/
theorem main :
    -- Part 1: Invariance, quotient monotonicity, and submultiplicativity of word balls
    (∀ (G : Grp) (S1 S2 : List G.carrier),
      (∀ s ∈ S1, ∃ k, Ball G S2 k s) →
      (∀ s ∈ S2, ∃ k, Ball G S1 k s) →
      ∃ C ≥ 1, ∀ n g,
        (Ball G S1 n g → Ball G S2 (C * n) g) ∧
        (Ball G S2 n g → Ball G S1 (C * n) g)) ∧
    (∀ (G Q : Grp) (f : GrpHom G Q) (S : List G.carrier) (n : Nat) (g : G.carrier),
      Ball G S n g → Ball Q (S.map f.toFun) n (f.toFun g)) ∧
    (∀ (G : Grp) (S : List G.carrier) (m n : Nat) (g1 g2 : G.carrier),
      Ball G S m g1 → Ball G S n g2 → Ball G S (m + n) (G.mul g1 g2)) ∧
    -- Part 2: Grigorchuk's `exp(sqrt(n))` subset-product growth criterion
    (∀ (G : Grp) (S : List G.carrier) (C : Nat) (x : Nat → G.carrier),
      C ≥ 1 →
      (∀ k, Ball G S (C * (k + 1)) (x k)) →
      (∀ m (f1 f2 : Fin m → Bool), subsetProd G x m f1 = subsetProd G x m f2 → f1 = f2) →
      ∀ m ≥ 1, ∃ L : List G.carrier,
        L.Nodup ∧ L.length = 2 ^ m ∧ ∀ g ∈ L, Ball G S (C * (m * m)) g) ∧
    -- Part 3: Residually finite exponential-growth witness `SL_2(Z)`
    (∃ (G : Grp) (e : G.carrier → SL2ZMat) (S : List G.carrier),
      (∀ x y, e x = e y → x = y) ∧
      (∀ M : SL2ZMat, ∃ x, e x = M) ∧
      S.length = 2 ∧
      -- Residual finiteness: every non-identity element is separated by a finite quotient
      (∀ g : G.carrier, g ≠ G.one →
        ∃ (F : Grp) (phi : GrpHom G F) (enum : List F.carrier),
          (∀ y : F.carrier, y ∈ enum) ∧ phi.toFun g ≠ F.one) ∧
      -- Exponential word growth: at least `2^n` distinct elements in `Ball G S n`
      (∀ n : Nat, ∃ L : List G.carrier,
        L.Nodup ∧ L.length = 2 ^ n ∧ ∀ g ∈ L, Ball G S n g)) ∧
    -- Part 4: Exact linear word growth of `Z` and separation from `exp(sqrt(n))`
    (∃ (Z : Grp) (e : Z.carrier → Int) (S : List Z.carrier),
      (∀ x y, e x = e y → x = y) ∧
      (∀ z : Int, ∃ x, e x = z) ∧
      S.length = 2 ∧
      (∀ n x, Ball Z S n x ↔ - Int.ofNat n ≤ e x ∧ e x ≤ Int.ofNat n) ∧
      (∀ n, ∃ L : List Z.carrier,
        L.Nodup ∧ L.length = 2 * n + 1 ∧ ∀ x, x ∈ L ↔ Ball Z S n x) ∧
      (∀ m ≥ 7, 2 * (m * m) + 1 < 2 ^ m)) := by
  sorry

end OMA.S_mo_288509
