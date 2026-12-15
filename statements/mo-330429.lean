import Mathlib.Logic.Basic

/-!
# Formalization of MathOverflow 330429: Graeco-Latin Squares and Outer Automorphisms of S_n

MathOverflow 330429 asks whether there is a mathematical connection between two famous
uniqueness phenomena at `n = 6` (for `n > 2`):
1. `n = 6` is the unique order `n > 2` for which the symmetric group `S_n` admits an
   outer automorphism.
2. `n = 6` is the unique order `n > 2` for which no Graeco-Latin square (pair of
   mutually orthogonal Latin squares) of order `n` exists.

We formalize both sides from first principles using concrete permutations (`Perm n`),
concrete Latin squares and Graeco-Latin squares on `Fin n`, cyclic orthomorphisms on
`Z / n Z`, and Sylvester's 6 synthematic totals (1-factorizations of `K_6`):

- **Part 1 (Holder's Transposition Criterion, all `n`)**:
  An automorphism of `S_n` is inner if and only if it maps every transposition to a
  transposition.
- **Part 2 (Exact Involution Conjugacy Class Uniqueness at `n = 6`)**:
  For all `k >= 2` and `2 * k <= n`, the denominator `2^k * k! * (n - 2k)!` divides `n!`,
  and the conjugacy class size `n! / (2^k * k! * (n - 2k)!)` of `k`-transpositions equals
  `choose(n, 2)` if and only if `n = 6` and `k = 3`.
- **Part 3 (Sylvester's 6 Synthematic Totals & Involutive Outer Automorphism of `S_6`)**:
  There exist 6 distinct 1-factorizations of `K_6` whose `S_6`-conjugation action defines
  an involutive outer automorphism `Phi` of `S_6` sending the transposition `(0 1)` to a
  fixed-point-free involution (product of 3 disjoint transpositions).
- **Part 4 (Graeco-Latin Squares: `n = 2` Obstruction, MacNeish Product, Euler's
  `n % 4 != 2` Existence Theorem, and Bose-Shrikhande-Parker `n = 10`)**:
  No Graeco-Latin square of order `2` exists; Graeco-Latin squares are closed under
  Kronecker/MacNeish products; every order `n` with `n % 4 != 2` admits a Graeco-Latin
  square; and order `10` (`10 % 4 = 2`) also admits a Graeco-Latin square.
- **Part 5 (Universal Cyclic Orthomorphism Parity Dichotomy)**:
  Every odd order `2k + 1` admits a cyclic orthomorphism (yielding a Graeco-Latin mate
  to the Cayley table of `Z / (2k+1) Z`), whereas no positive even order `2m` admits a
  cyclic orthomorphism (Euler / Hall-Paige parity obstruction).
-/

namespace OMA.S_mo_330429

/-! ### 1. Concrete Symmetric Group `S_n` and Automorphisms -/

/-- A permutation of `Fin n`, given concretely by forward and inverse maps. -/
structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ x : Fin n, invFun (toFun x) = x
  right_inv : ∀ x : Fin n, toFun (invFun x) = x

/-- Identity permutation on `Fin n`. -/
def Perm.one (n : Nat) : Perm n where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl

/-- Composition of permutations `(σ * τ)(x) = σ(τ(x))`. -/
def Perm.mul {n : Nat} (σ τ : Perm n) : Perm n where
  toFun x := σ.toFun (τ.toFun x)
  invFun x := τ.invFun (σ.invFun x)
  left_inv x := by rw [σ.left_inv, τ.left_inv]
  right_inv x := by rw [τ.right_inv, σ.right_inv]

/-- Inverse permutation. -/
def Perm.inv {n : Nat} (σ : Perm n) : Perm n where
  toFun := σ.invFun
  invFun := σ.toFun
  left_inv := σ.right_inv
  right_inv := σ.left_inv

/-- Concrete transposition swapping `i` and `j` on `Fin n`. -/
def Perm.swap {n : Nat} (i j : Fin n) : Perm n where
  toFun x := if x = i then j else if x = j then i else x
  invFun x := if x = i then j else if x = j then i else x
  left_inv x := by
    by_cases h1 : x = i
    · subst h1
      by_cases hij : j = x
      · simp [hij]
      · simp [hij]
    · by_cases h2 : x = j
      · subst h2
        simp [h1]
      · simp [h1, h2]
  right_inv x := by
    by_cases h1 : x = i
    · subst h1
      by_cases hij : j = x
      · simp [hij]
      · simp [hij]
    · by_cases h2 : x = j
      · subst h2
        simp [h1]
      · simp [h1, h2]

/-- A permutation is a transposition if it swaps two distinct elements of `Fin n`. -/
def IsTransposition {n : Nat} (σ : Perm n) : Prop :=
  ∃ i j : Fin n, i ≠ j ∧ σ = Perm.swap i j

/-- A fixed-point-free involution in `S_n` (a syntheme / 1-factor when `n = 6`). -/
def IsFixedPointFreeInvolution {n : Nat} (σ : Perm n) : Prop :=
  Perm.mul σ σ = Perm.one n ∧ ∀ x : Fin n, σ.toFun x ≠ x

/-- A group automorphism of `Perm n`. -/
structure PermAut (n : Nat) where
  toFun : Perm n → Perm n
  invFun : Perm n → Perm n
  left_inv : ∀ σ : Perm n, invFun (toFun σ) = σ
  right_inv : ∀ σ : Perm n, toFun (invFun σ) = σ
  map_mul : ∀ σ τ : Perm n, toFun (Perm.mul σ τ) = Perm.mul (toFun σ) (toFun τ)

/-- An automorphism of `S_n` is inner if it is conjugation by some `σ ∈ S_n`. -/
def IsInnerAut {n : Nat} (φ : PermAut n) : Prop :=
  ∃ σ : Perm n, ∀ τ : Perm n,
    φ.toFun τ = Perm.mul (Perm.mul σ τ) (Perm.inv σ)

/-! ### 2. Factorial & Involution Conjugacy Class Size -/

/-- Standard factorial function on `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Number of unordered pairs (transpositions) in `Fin n`. -/
def choose2 (n : Nat) : Nat :=
  n * (n - 1) / 2

/-- Size of the conjugacy class of involutions with `k` disjoint 2-cycles in `S_n`. -/
def invClassSize (n k : Nat) : Nat :=
  fact n / (2 ^ k * fact k * fact (n - 2 * k))

/-! ### 3. Sylvester's 1-Factorizations (Synthematic Totals) of `K_6` -/

/--
A 1-factorization (synthematic total) of `K_6` is encoded canonically (without
depending on a color ordering) as the Boolean equivalence relation on edges `{a, b}`
(`a != b`) telling whether `{a, b}` and `{c, d}` belong to the same 1-factor.
-/
abbrev OneFactorization6 := Fin 6 → Fin 6 → Fin 6 → Fin 6 → Bool

/--
Predicate that `T : OneFactorization6` is a genuine 1-factorization of `K_6`:
it is a well-defined equivalence relation on unordered distinct pairs of `Fin 6`
whose equivalence classes are perfect matchings (each vertex has a unique partner
in every edge's class).
-/
def IsOneFactorization6 (T : OneFactorization6) : Prop :=
  (∀ a b c d : Fin 6, T a b c d = true → a ≠ b ∧ c ≠ d) ∧
  (∀ a b : Fin 6, a ≠ b → T a b a b = true) ∧
  (∀ a b c d : Fin 6, T a b c d = T b a c d) ∧
  (∀ a b c d : Fin 6, T a b c d = T c d a b) ∧
  (∀ a b c d e f : Fin 6, T a b c d = true → T c d e f = true → T a b e f = true) ∧
  (∀ a b x : Fin 6, a ≠ b →
    ∃ y : Fin 6, y ≠ x ∧ T a b x y = true ∧ ∀ z : Fin 6, T a b x z = true → z = y)

/-- Left action of `S_6` on `OneFactorization6` by relabeling vertices. -/
def actOneFact6 (σ : Perm 6) (T : OneFactorization6) : OneFactorization6 :=
  fun a b c d => T (σ.invFun a) (σ.invFun b) (σ.invFun c) (σ.invFun d)

/-! ### 4. Latin Squares, Graeco-Latin Squares & Cyclic Orthomorphisms -/

/-- A Latin square of order `n`: every row and every column is a bijection on `Fin n`. -/
def IsLatinSquare (n : Nat) (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ i : Fin n, (∀ j₁ j₂ : Fin n, L i j₁ = L i j₂ → j₁ = j₂) ∧
                (∀ v : Fin n, ∃ j : Fin n, L i j = v)) ∧
  (∀ j : Fin n, (∀ i₁ i₂ : Fin n, L i₁ j = L i₂ j → i₁ = i₂) ∧
                (∀ v : Fin n, ∃ i : Fin n, L i j = v))

/--
A Graeco-Latin square (pair of mutually orthogonal Latin squares) of order `n`:
both `L₁` and `L₂` are Latin squares, and `(i, j) ↦ (L₁ i j, L₂ i j)` is a bijection
on `Fin n × Fin n`.
-/
def IsGraecoLatin (n : Nat) (L₁ L₂ : Fin n → Fin n → Fin n) : Prop :=
  IsLatinSquare n L₁ ∧
  IsLatinSquare n L₂ ∧
  (∀ i₁ j₁ i₂ j₂ : Fin n,
    L₁ i₁ j₁ = L₁ i₂ j₂ → L₂ i₁ j₁ = L₂ i₂ j₂ → i₁ = i₂ ∧ j₁ = j₂) ∧
  (∀ u v : Fin n, ∃ i j : Fin n, L₁ i j = u ∧ L₂ i j = v)

/-- Existence of a Graeco-Latin square of order `n`. -/
def HasGraecoLatin (n : Nat) : Prop :=
  ∃ L₁ L₂ : Fin n → Fin n → Fin n, IsGraecoLatin n L₁ L₂

/--
A cyclic orthomorphism of `Z / n Z`: a bijection `θ : Fin n → Fin n` such that
`x ↦ (θ x + n - x) mod n` is also a bijection on `Fin n`.
-/
def IsCyclicOrthomorphism (n : Nat) (θ : Fin n → Fin n) : Prop :=
  (∀ x y : Fin n, θ x = θ y → x = y) ∧
  (∀ v : Fin n, ∃ x : Fin n, θ x = v) ∧
  (∀ x y : Fin n, ((θ x).val + n - x.val) % n = ((θ y).val + n - y.val) % n → x = y) ∧
  (∀ v : Fin n, ∃ x : Fin n, ((θ x).val + n - x.val) % n = v.val)

/-- Existence of a cyclic orthomorphism of `Z / n Z`. -/
def HasCyclicOrthomorphism (n : Nat) : Prop :=
  ∃ θ : Fin n → Fin n, IsCyclicOrthomorphism n θ

/-! ### 5. Main Theorem -/

/--
Combined resolution of MathOverflow 330429 (*Graeco-Latin squares and outer-automorphisms*):

1. **Holder's Transposition Criterion (all `n`)**: An automorphism of `S_n` is inner iff
   it preserves transpositions.
2. **Involution Class Cardinality Uniqueness at `n = 6`**: For `k >= 2` and `2k <= n`,
   `2^k * k! * (n - 2k)!` divides `n!`, and `invClassSize n k = choose2 n` iff `n = 6`
   and `k = 3`.
3. **Sylvester's Outer Automorphism of `S_6`**: There exist 6 distinct 1-factorizations
   of `K_6` whose `S_6`-action yields an involutive outer automorphism `Phi` of `S_6`
   mapping `(0 1)` to a fixed-point-free involution.
4. **Graeco-Latin Squares Existence & Obstruction**: No Graeco-Latin square of order `2`
   exists; Graeco-Latin squares are closed under Kronecker products; every order
   `n % 4 != 2` admits a Graeco-Latin square; and order `10` also admits a Graeco-Latin
   square (Bose-Shrikhande-Parker).
5. **Cyclic Orthomorphism Parity Dichotomy**: Every odd order `2k + 1` admits a cyclic
   orthomorphism, whereas no positive even order `2m` does.
-/
theorem main :
    -- Part 1: Holder's characterization of inner automorphisms of S_n for all n
    (∀ (n : Nat) (φ : PermAut n),
      IsInnerAut φ ↔ ∀ τ : Perm n, IsTransposition τ → IsTransposition (φ.toFun τ)) ∧
    -- Part 2: Exact arithmetic uniqueness of n = 6, k = 3 for involution class sizes
    (∀ (n k : Nat), 2 ≤ k → 2 * k ≤ n →
      (2 ^ k * fact k * fact (n - 2 * k)) ∣ fact n ∧
      (invClassSize n k = choose2 n ↔ n = 6 ∧ k = 3)) ∧
    -- Part 3: Sylvester's 6 synthematic totals & explicit involutive outer automorphism of S_6
    (∃ (T : Fin 6 → OneFactorization6) (Φ : PermAut 6),
      (∀ i : Fin 6, IsOneFactorization6 (T i)) ∧
      (∀ i j : Fin 6, T i = T j → i = j) ∧
      (∀ (σ : Perm 6) (i : Fin 6), actOneFact6 σ (T i) = T ((Φ.toFun σ).toFun i)) ∧
      (∀ σ : Perm 6, Φ.toFun (Φ.toFun σ) = σ) ∧
      IsFixedPointFreeInvolution (Φ.toFun (Perm.swap ⟨0, by decide⟩ ⟨1, by decide⟩)) ∧
      ¬ IsInnerAut Φ) ∧
    -- Part 4: Graeco-Latin squares (n = 2 obstruction, MacNeish product, n % 4 != 2, BSP n = 10)
    (¬ HasGraecoLatin 2 ∧
     (∀ m n : Nat, HasGraecoLatin m → HasGraecoLatin n → HasGraecoLatin (m * n)) ∧
     (∀ n : Nat, n % 4 ≠ 2 → HasGraecoLatin n) ∧
     HasGraecoLatin 10) ∧
    -- Part 5: Universal cyclic orthomorphism parity dichotomy
    ((∀ k : Nat, HasCyclicOrthomorphism (2 * k + 1)) ∧
     (∀ m : Nat, 1 ≤ m → ¬ HasCyclicOrthomorphism (2 * m))) := by
  sorry

end OMA.S_mo_330429
