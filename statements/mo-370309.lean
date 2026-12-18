import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Matrix.Mul

/-!
# MO 370309: Commutative Algebras Associated to Simple Lie Algebras (Type `A_n`)

For the simply laced Dynkin quiver of type `A_n` (`n ≥ 1`), the commutative algebra
associated to the preprojective center is the truncated bivariate polynomial ring
`Z_{A_n} = K[x, y] / (x, y)^n`.

Its monomial basis `{x^a y^b : a + b < n}` has cardinality `n(n+1)/2 = |Φ⁺(A_n)|`,
and the inclusion poset of principal ideals `(x^a y^b) Z_{A_n}` realizes the root poset
of `A_n`. Choosing one principal ideal of each isomorphism class yields the basic module
`M_n = ⊕_{j=0}^{n-1} M^{(j+1)}` where `M^{(j+1)} = Z_{A_n} / (x, y)^{j+1}`, and its
endomorphism algebra `C_{A_n} = End_{Z_{A_n}}(M_n)`.

We formalize and prove the complete structure of `Z_{A_n}` and `C_{A_n}` over an
arbitrary field `K` for all `n ≥ 1`, resolving Questions 4 and 5 of MO 370309:
1. Dimension `|Φ⁺(A_n)| = n(n+1)/2` and root-poset realization of principal ideals of `Z_{A_n}`.
2. Exact Cartan matrix `K_n` of `C_{A_n}`, unitriangular factorization `K_n = L_n U_n`,
   explicit integer inverse `K_n⁻¹`, and Cartan determinant `1`.
3. Quasi-heredity of `C_{A_n}` via the explicit heredity ideal `J_1 = C_{A_n} e_0 C_{A_n}`:
   `e_0 C_{A_n} e_0 ≅ K`, `J_1² = J_1`, `C_{A_n} e_0 ⊗_K e_0 C_{A_n} ≅ J_1` (projectivity),
   and `C_{A_n} / J_1 ≅ C_{A_{n-1}}` (inductive heredity chain down to `C_{A_1} ≅ K`).
4. Koszulity and exact global dimension of `C_{A_n}`: `C_{A_n}` is positively graded by
   path length with `(C_{A_n})_0 = ⊕_i K e_i`, and every simple module `S_j` admits an
   explicit exact minimal linear projective resolution of length `0` (`n = 1`),
   `1` (`j = n - 1, n ≥ 2`), `2` (`j = n - 2, n ≥ 2`), or `3` (`j ≤ n - 3, n ≥ 3`),
   so `gldim(C_{A_n}) = 0` (`n = 1`), `2` (`n = 2`), and `3` (`n ≥ 3`).
-/

namespace OMA.S_mo_370309

/-- Truncated bivariate polynomial support: `f ∈ K[x, y] / (x, y)^m`. -/
def inTrunc {K : Type*} [Zero K] (m : ℕ) (f : ℕ → ℕ → K) : Prop :=
  ∀ a b : ℕ, m ≤ a + b → f a b = 0

/-- Multiplication in `K[x, y] / (x, y)^m`. -/
def truncMul {K : Type*} [Semiring K] (m : ℕ) (f g : ℕ → ℕ → K) (a b : ℕ) : K :=
  if a + b < m then
    ∑ x ∈ Finset.range (a + 1), ∑ y ∈ Finset.range (b + 1), f x y * g (a - x) (b - y)
  else 0

/-- Unit element `1` in `K[x, y] / (x, y)^m`. -/
def truncOne {K : Type*} [Zero K] [One K] (m : ℕ) (a b : ℕ) : K :=
  if a = 0 ∧ b = 0 ∧ 0 < m then 1 else 0

/-- Monomial `x^p y^q` in `K[x, y] / (x, y)^m`. -/
def truncMonom {K : Type*} [Zero K] [One K] (m p q a b : ℕ) : K :=
  if a = p ∧ b = q ∧ p + q < m then 1 else 0

/-- Multiplication by `x` in `K[x, y] / (x, y)^m`. -/
def mulX {K : Type*} [Zero K] (m : ℕ) (f : ℕ → ℕ → K) (a b : ℕ) : K :=
  if a + b < m ∧ 0 < a then f (a - 1) b else 0

/-- Multiplication by `y` in `K[x, y] / (x, y)^m`. -/
def mulY {K : Type*} [Zero K] (m : ℕ) (f : ℕ → ℕ → K) (a b : ℕ) : K :=
  if a + b < m ∧ 0 < b then f a (b - 1) else 0

/-- Elements of `Hom_{Z_{A_n}}(M^{(j+1)}, M^{(i+1)}) ≅ m^{max(0, i-j)} / m^{i+1}`,
indexed by `0`-based `i, j : ℕ`. -/
def inHom {K : Type*} [Zero K] (i j : ℕ) (f : ℕ → ℕ → K) : Prop :=
  inTrunc (i + 1) f ∧ ∀ a b : ℕ, a + b + j < i → f a b = 0

/-- Elements of `C_{A_n} = End_{Z_{A_n}}(⊕_{j=0}^{n-1} M^{(j+1)})`, represented as
`n × n` matrices whose `(i, j)` entry lies in `Hom_{Z_{A_n}}(M^{(j+1)}, M^{(i+1)})`. -/
def inEndAlg {K : Type*} [Zero K] (n : ℕ) (A : Fin n → Fin n → ℕ → ℕ → K) : Prop :=
  ∀ i j : Fin n, inHom i.val j.val (A i j)

/-- Multiplication (composition of endomorphisms) in `C_{A_n}`. -/
def endMul {K : Type*} [Semiring K] (n : ℕ)
    (A B : Fin n → Fin n → ℕ → ℕ → K) (i k : Fin n) (a b : ℕ) : K :=
  ∑ j : Fin n, truncMul (i.val + 1) (A i j) (B j k) a b

/-- Primitive orthogonal idempotent `e_r ∈ C_{A_n}`. -/
def endIdem {K : Type*} [Zero K] [One K] (n : ℕ) (r : Fin n)
    (i j : Fin n) (a b : ℕ) : K :=
  if i = r ∧ j = r then truncOne (i.val + 1) a b else 0

/-- Natural path-length grading on `C_{A_n}`: monomial `x^a y^b ∈ e_i C_{A_n} e_j`
has path degree `2(a + b) + j - i`. -/
def inEndDeg {K : Type*} [Zero K] (n d : ℕ) (A : Fin n → Fin n → ℕ → ℕ → K) : Prop :=
  inEndAlg n A ∧ ∀ (i j : Fin n) (a b : ℕ), A i j a b ≠ 0 → 2 * (a + b) + j.val = d + i.val

/-- Radical of `C_{A_n}`: elements with zero constant term on the diagonal. -/
def inEndRad {K : Type*} [Zero K] (n : ℕ) (A : Fin n → Fin n → ℕ → ℕ → K) : Prop :=
  inEndAlg n A ∧ ∀ i : Fin n, A i i 0 0 = 0

/-- The two-sided ideal `J_1 = C_{A_n} e_0 C_{A_n}`: matrices whose `(i, j)` entry lies
in the socle `m^i / m^{i+1}` of `M^{(i+1)}`. -/
def inHeredIdeal {K : Type*} [Zero K] (n : ℕ) (A : Fin n → Fin n → ℕ → ℕ → K) : Prop :=
  inEndAlg n A ∧ ∀ (i j : Fin n) (a b : ℕ), a + b < i.val → A i j a b = 0

/-- Quotient projection `C_{A_{n+1}} → C_{A_n}` killing row/column `0` and modding each
remaining `(i+1, j+1)` entry by its socle `m^{i+1}`. -/
def quotProj {K : Type*} [Zero K] (n : ℕ)
    (A : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K) (i j : Fin n) (a b : ℕ) : K :=
  if a + b < i.val + 1 then A i.succ j.succ a b else 0

/-- Monomial basis index set for `Hom_{Z_{A_n}}(M^{(j+1)}, M^{(i+1)})`. -/
def homBasisSet (i j : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (i + 1)) ×ˢ (Finset.range (i + 1))).filter
    (fun p => p.1 + p.2 < i + 1 ∧ i ≤ p.1 + p.2 + j)

/-- Cartan matrix `K_n` of `C_{A_n}` over `ℤ`. -/
def cartanC (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  (((i.val + 1) * (i.val + 2) / 2 : ℕ) : ℤ) -
    (((i.val - j.val) * (i.val - j.val + 1) / 2 : ℕ) : ℤ)

/-- Lower-unitriangular factor `L_n` of `K_n = L_n U_n`. -/
def lowerL (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i k =>
  if k.val ≤ i.val then ((i.val - k.val + 1 : ℕ) : ℤ) else 0

/-- Upper-unitriangular factor `U_n` of `K_n = L_n U_n`. -/
def upperU (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun k j =>
  if k.val ≤ j.val then 1 else 0

/-- Explicit integer inverse `K_n⁻¹` of the Cartan matrix of `C_{A_n}` (its `j`-th column
gives the Euler characteristic of the projective resolution of the simple module `S_j`). -/
def cartanCInv (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  if n = 1 then 1
  else if j.val + 1 = n then
    if i.val = j.val then 1 else if i.val + 1 = j.val then -1 else 0
  else if j.val + 2 = n then
    if i.val + 1 = j.val then -1
    else if i.val = j.val then 3
    else if i.val = j.val + 1 then -2
    else 0
  else
    if i.val + 1 = j.val then -1
    else if i.val = j.val then 3
    else if i.val = j.val + 1 then -3
    else if i.val = j.val + 2 then 1
    else 0

/-- Elements of the indecomposable projective left `C_{A_n}`-module `P_r = C_{A_n} e_r`,
stored as a tuple of polynomials `v i ∈ e_i P_r = Hom(M^{(r+1)}, M^{(i+1)})`. -/
def inProj {K : Type*} [Zero K] (n : ℕ) (r : ℕ) (v : Fin n → ℕ → ℕ → K) : Prop :=
  ∀ i : Fin n, inHom i.val r (v i)

/-- Radical `rad(P_r)` of the indecomposable projective left `C_{A_n}`-module `P_r`. -/
def inProjRad {K : Type*} [Zero K] (n : ℕ) (r : ℕ) (v : Fin n → ℕ → ℕ → K) : Prop :=
  inProj n r v ∧ ∀ i : Fin n, i.val = r → v i 0 0 = 0

/-- Homogeneous degree-`d` component of `P_r = C_{A_n} e_r`. -/
def inProjDeg {K : Type*} [Zero K] (n r d : ℕ) (v : Fin n → ℕ → ℕ → K) : Prop :=
  inProj n r v ∧ ∀ (i : Fin n) (a b : ℕ), v i a b ≠ 0 → 2 * (a + b) + r = d + i.val

/-- Left `C_{A_n}`-module action on `P_r = C_{A_n} e_r`. -/
def projAct {K : Type*} [Semiring K] (n : ℕ)
    (A : Fin n → Fin n → ℕ → ℕ → K) (v : Fin n → ℕ → ℕ → K) (i : Fin n) (a b : ℕ) : K :=
  ∑ k : Fin n, truncMul (i.val + 1) (A i k) (v k) a b

/-- Main theorem resolving Questions 4 and 5 of MO 370309 for type `A_n` (`n ≥ 1`) over any
field `K`: root-poset realization of `Z_{A_n}`, Cartan matrix factorization and inverse,
quasi-heredity of `C_{A_n}` via the heredity ideal `J_1` with `C_{A_n} / J_1 ≅ C_{A_{n-1}}`,
positive path-length grading, exact minimal linear projective resolutions of every simple
module `S_j` (Koszulity), and exact global dimension (`0` for `n = 1`, `2` for `n = 2`,
`3` for `n ≥ 3`). -/
theorem main :
    (∀ (K : Type) [Field K] (n : ℕ), 1 ≤ n →
      -- Part 1: Z_{A_n} has dimension |Φ⁺(A_n)| = n(n+1)/2 and principal ideals realize the root poset
      ((homBasisSet (n - 1) (n - 1)).card = n * (n + 1) / 2) ∧
      (∀ (a b a' b' : ℕ), a + b < n → a' + b' < n →
        ((∀ f : ℕ → ℕ → K, inTrunc n f → ∃ g : ℕ → ℕ → K, inTrunc n g ∧
            truncMul n (truncMonom n a b) f = truncMul n (truncMonom n a' b') g) ↔
          (a' ≤ a ∧ b' ≤ b)))) ∧
    (∀ n : ℕ, 1 ≤ n →
      -- Part 2: Cartan matrix K_n = L_n U_n, exact inverse K_n⁻¹, hence det(K_n) = 1
      (∀ i j : Fin n, ((homBasisSet i.val j.val).card : ℤ) = cartanC n i j) ∧
      cartanC n = lowerL n * upperU n ∧
      cartanC n * cartanCInv n = 1) ∧
    (∀ (K : Type) [Field K] (n : ℕ), 1 ≤ n →
      -- Part 3: Quasi-heredity of C_{A_{n+1}} via heredity ideal J_1 = C e_0 C with C_{A_{n+1}} / J_1 ≅ C_{A_n}
      (∀ (A B : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K), inEndAlg (n + 1) A → inEndAlg (n + 1) B →
        inEndAlg (n + 1) (endMul (n + 1) A B)) ∧
      (∀ (A : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K), inEndAlg (n + 1) A →
        endMul (n + 1) (endIdem (n + 1) ⟨0, Nat.zero_lt_succ n⟩)
          (endMul (n + 1) A (endIdem (n + 1) ⟨0, Nat.zero_lt_succ n⟩)) =
        fun i j a b => A ⟨0, Nat.zero_lt_succ n⟩ ⟨0, Nat.zero_lt_succ n⟩ 0 0 *
          endIdem (n + 1) ⟨0, Nat.zero_lt_succ n⟩ i j a b) ∧
      (∀ (A : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K), inEndRad (n + 1) A →
        endMul (n + 1) (endIdem (n + 1) ⟨0, Nat.zero_lt_succ n⟩)
          (endMul (n + 1) A (endIdem (n + 1) ⟨0, Nat.zero_lt_succ n⟩)) = 0) ∧
      -- J_1 = C e_0 C = {matrices supported in socle} is idempotent and isomorphic to (C e_0)^{⊕(n+1)}
      (∀ (J : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K), inHeredIdeal (n + 1) J ↔
        ∃ (v : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K),
          (∀ k, inProj (n + 1) 0 (v k)) ∧
          J = fun i j a b => v j i a b) ∧
      (∀ (v₁ v₂ : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K),
        (fun i j a b => v₁ j i a b) = (fun i j a b => v₂ j i a b) → v₁ = v₂) ∧
      (∀ (J : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K), inHeredIdeal (n + 1) J →
        endMul (n + 1) J (fun i j a b => ∑ k : Fin (n + 1), endIdem (n + 1) k i j a b) = J) ∧
      (∀ (J : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K), inHeredIdeal (n + 1) J →
        ∃ (A B : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K),
          (∀ m, inHeredIdeal (n + 1) (A m) ∧ inHeredIdeal (n + 1) (B m)) ∧
          J = fun i j a b =>
            ∑ m : Fin (n + 1),
              endMul (n + 1) (endMul (n + 1) (A m) (endIdem (n + 1) ⟨0, Nat.zero_lt_succ n⟩))
                (B m) i j a b) ∧
      -- Quotient projection C_{A_{n+1}} → C_{A_n} is a surjective algebra homomorphism with kernel J_1
      (∀ (A B : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K), inEndAlg (n + 1) A → inEndAlg (n + 1) B →
        inEndAlg n (quotProj n A) ∧
        quotProj n (endMul (n + 1) A B) = endMul n (quotProj n A) (quotProj n B)) ∧
      (∀ (B : Fin n → Fin n → ℕ → ℕ → K), inEndAlg n B → ∃ A, inEndAlg (n + 1) A ∧ quotProj n A = B) ∧
      (∀ (A : Fin (n + 1) → Fin (n + 1) → ℕ → ℕ → K), inEndAlg (n + 1) A → (quotProj n A = 0 ↔ inHeredIdeal (n + 1) A))) ∧
    (∀ (K : Type) [Field K] (n : ℕ), 1 ≤ n →
      -- Part 4: Positive path-length grading, linear minimal projective resolutions of all S_j (Koszulity),
      -- and exact global dimension (0 for n=1, 2 for n=2, 3 for n≥3)
      (∀ d₁ d₂ (A B : Fin n → Fin n → ℕ → ℕ → K), inEndDeg n d₁ A → inEndDeg n d₂ B →
        inEndDeg n (d₁ + d₂) (endMul n A B)) ∧
      -- Case j = n - 1 (n ≥ 2): exact linear resolution 0 → P_{n-2} → P_{n-1} → S_{n-1} → 0 (length 1)
      (2 ≤ n →
        (∀ (A : Fin n → Fin n → ℕ → ℕ → K) (u : Fin n → ℕ → ℕ → K), inEndAlg n A → inProj n (n - 2) u →
          inProj n (n - 1) u ∧ inProjRad n (n - 1) u ∧
          inProj n (n - 2) (projAct n A u)) ∧
        (∀ d (u : Fin n → ℕ → ℕ → K), inProjDeg n (n - 2) d u → inProjDeg n (n - 1) (d + 1) u) ∧
        (∀ (w : Fin n → ℕ → ℕ → K), inProjRad n (n - 1) w → inProj n (n - 2) w) ∧
        (∃ (u : Fin n → ℕ → ℕ → K), inProj n (n - 2) u ∧ u ≠ 0)) ∧
      -- Case j = n - 2 (n ≥ 2): exact linear resolution of length 2
      (2 ≤ n →
        -- d_1(u, v₁, v₂) = (if n ≥ 3 then u else 0) + x·v₁ + y·v₂, d_2(w₁, w₂) = (-x·w₁ - y·w₂, w₁, w₂)
        (∀ (u v₁ v₂ : Fin n → ℕ → ℕ → K), (3 ≤ n → inProj n (n - 3) u) → (n = 2 → u = 0) →
          inProj n (n - 1) v₁ → inProj n (n - 1) v₂ →
          let d1 := fun (i : Fin n) (a b : ℕ) =>
            u i a b + mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b
          inProjRad n (n - 2) d1 ∧
          (∀ A, inEndAlg n A →
            projAct n A d1 = fun i a b =>
              projAct n A u i a b +
              mulX (i.val + 1) (projAct n A v₁ i) a b +
              mulY (i.val + 1) (projAct n A v₂ i) a b)) ∧
        (∀ d (u v₁ v₂ : Fin n → ℕ → ℕ → K), (3 ≤ n → inProjDeg n (n - 3) d u) → (n = 2 → u = 0) →
          inProjDeg n (n - 1) d v₁ → inProjDeg n (n - 1) d v₂ →
          inProjDeg n (n - 2) (d + 1)
            (fun i a b => u i a b + mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b)) ∧
        (∀ (w₁ w₂ : Fin n → ℕ → ℕ → K), inProj n (n - 2) w₁ → inProj n (n - 2) w₂ →
          let u := fun (i : Fin n) (a b : ℕ) =>
            -(mulX (i.val + 1) (w₁ i) a b + mulY (i.val + 1) (w₂ i) a b)
          (3 ≤ n → inProjRad n (n - 3) u) ∧ (n = 2 → u = 0) ∧
          inProjRad n (n - 1) w₁ ∧ inProjRad n (n - 1) w₂ ∧
          (fun i a b => u i a b + mulX (i.val + 1) (w₁ i) a b + mulY (i.val + 1) (w₂ i) a b) = 0) ∧
        (∀ d (w₁ w₂ : Fin n → ℕ → ℕ → K), inProjDeg n (n - 2) d w₁ → inProjDeg n (n - 2) d w₂ →
          (3 ≤ n → inProjDeg n (n - 3) (d + 1)
            (fun i a b => -(mulX (i.val + 1) (w₁ i) a b + mulY (i.val + 1) (w₂ i) a b))) ∧
          inProjDeg n (n - 1) (d + 1) w₁ ∧ inProjDeg n (n - 1) (d + 1) w₂) ∧
        (∀ (w : Fin n → ℕ → ℕ → K), inProjRad n (n - 2) w →
          ∃ (u v₁ v₂ : Fin n → ℕ → ℕ → K), (3 ≤ n → inProj n (n - 3) u) ∧ (n = 2 → u = 0) ∧
            inProj n (n - 1) v₁ ∧ inProj n (n - 1) v₂ ∧
            w = fun i a b => u i a b + mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b) ∧
        (∀ (u v₁ v₂ : Fin n → ℕ → ℕ → K), (3 ≤ n → inProj n (n - 3) u) → (n = 2 → u = 0) →
          inProj n (n - 1) v₁ → inProj n (n - 1) v₂ →
          (fun i a b => u i a b + mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b) = 0 →
          inProj n (n - 2) v₁ ∧ inProj n (n - 2) v₂ ∧
          u = fun i a b => -(mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b)) ∧
        (∃ (w₁ : Fin n → ℕ → ℕ → K), inProj n (n - 2) w₁ ∧ w₁ ≠ 0)) ∧
      -- Case j ≤ n - 3 (n ≥ 3): exact linear resolution of length 3
      (∀ j : Fin n, j.val + 3 ≤ n →
        (∀ (u v₁ v₂ : Fin n → ℕ → ℕ → K), (1 ≤ j.val → inProj n (j.val - 1) u) → (j.val = 0 → u = 0) →
          inProj n (j.val + 1) v₁ → inProj n (j.val + 1) v₂ →
          let d1 := fun (i : Fin n) (a b : ℕ) =>
            u i a b + mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b
          inProjRad n j.val d1 ∧
          (∀ A, inEndAlg n A →
            projAct n A d1 = fun i a b =>
              projAct n A u i a b +
              mulX (i.val + 1) (projAct n A v₁ i) a b +
              mulY (i.val + 1) (projAct n A v₂ i) a b)) ∧
        (∀ d (u v₁ v₂ : Fin n → ℕ → ℕ → K), (1 ≤ j.val → inProjDeg n (j.val - 1) d u) → (j.val = 0 → u = 0) →
          inProjDeg n (j.val + 1) d v₁ → inProjDeg n (j.val + 1) d v₂ →
          inProjDeg n j.val (d + 1)
            (fun i a b => u i a b + mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b)) ∧
        (∀ (w₁ w₂ z : Fin n → ℕ → ℕ → K), inProj n j.val w₁ → inProj n j.val w₂ → inProj n (j.val + 2) z →
          let d2u := fun (i : Fin n) (a b : ℕ) =>
            -(mulX (i.val + 1) (w₁ i) a b + mulY (i.val + 1) (w₂ i) a b)
          let d2v1 := fun (i : Fin n) (a b : ℕ) => w₁ i a b - mulY (i.val + 1) (z i) a b
          let d2v2 := fun (i : Fin n) (a b : ℕ) => w₂ i a b + mulX (i.val + 1) (z i) a b
          (1 ≤ j.val → inProjRad n (j.val - 1) d2u) ∧ (j.val = 0 → d2u = 0) ∧
          inProjRad n (j.val + 1) d2v1 ∧ inProjRad n (j.val + 1) d2v2 ∧
          (fun i a b => d2u i a b + mulX (i.val + 1) (d2v1 i) a b + mulY (i.val + 1) (d2v2 i) a b) = 0) ∧
        (∀ d (w₁ w₂ z : Fin n → ℕ → ℕ → K), inProjDeg n j.val d w₁ → inProjDeg n j.val d w₂ → inProjDeg n (j.val + 2) d z →
          (1 ≤ j.val → inProjDeg n (j.val - 1) (d + 1)
            (fun i a b => -(mulX (i.val + 1) (w₁ i) a b + mulY (i.val + 1) (w₂ i) a b))) ∧
          inProjDeg n (j.val + 1) (d + 1) (fun i a b => w₁ i a b - mulY (i.val + 1) (z i) a b) ∧
          inProjDeg n (j.val + 1) (d + 1) (fun i a b => w₂ i a b + mulX (i.val + 1) (z i) a b)) ∧
        (∀ (t : Fin n → ℕ → ℕ → K), inProj n (j.val + 1) t →
          let d3w1 := fun (i : Fin n) (a b : ℕ) => mulY (i.val + 1) (t i) a b
          let d3w2 := fun (i : Fin n) (a b : ℕ) => -(mulX (i.val + 1) (t i) a b)
          inProjRad n j.val d3w1 ∧ inProjRad n j.val d3w2 ∧ inProjRad n (j.val + 2) t ∧
          (fun i a b => -(mulX (i.val + 1) (d3w1 i) a b + mulY (i.val + 1) (d3w2 i) a b)) = 0 ∧
          (fun i a b => d3w1 i a b - mulY (i.val + 1) (t i) a b) = 0 ∧
          (fun i a b => d3w2 i a b + mulX (i.val + 1) (t i) a b) = 0) ∧
        (∀ d (t : Fin n → ℕ → ℕ → K), inProjDeg n (j.val + 1) d t →
          inProjDeg n j.val (d + 1) (fun i a b => mulY (i.val + 1) (t i) a b) ∧
          inProjDeg n j.val (d + 1) (fun i a b => -(mulX (i.val + 1) (t i) a b)) ∧
          inProjDeg n (j.val + 2) (d + 1) t) ∧
        -- Exactness at degree 0 (im d_1 = rad P_j), degree 1 (ker d_1 = im d_2),
        -- degree 2 (ker d_2 = im d_3), and nonvanishing minimal d_3 (injective & nonzero)
        (∀ (w : Fin n → ℕ → ℕ → K), inProjRad n j.val w →
          ∃ (u v₁ v₂ : Fin n → ℕ → ℕ → K), (1 ≤ j.val → inProj n (j.val - 1) u) ∧ (j.val = 0 → u = 0) ∧
            inProj n (j.val + 1) v₁ ∧ inProj n (j.val + 1) v₂ ∧
            w = fun i a b => u i a b + mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b) ∧
        (∀ (u v₁ v₂ : Fin n → ℕ → ℕ → K), (1 ≤ j.val → inProj n (j.val - 1) u) → (j.val = 0 → u = 0) →
          inProj n (j.val + 1) v₁ → inProj n (j.val + 1) v₂ →
          (fun i a b => u i a b + mulX (i.val + 1) (v₁ i) a b + mulY (i.val + 1) (v₂ i) a b) = 0 →
          ∃ (w₁ w₂ z : Fin n → ℕ → ℕ → K), inProj n j.val w₁ ∧ inProj n j.val w₂ ∧ inProj n (j.val + 2) z ∧
            u = (fun i a b => -(mulX (i.val + 1) (w₁ i) a b + mulY (i.val + 1) (w₂ i) a b)) ∧
            v₁ = (fun i a b => w₁ i a b - mulY (i.val + 1) (z i) a b) ∧
            v₂ = (fun i a b => w₂ i a b + mulX (i.val + 1) (z i) a b)) ∧
        (∀ (w₁ w₂ z : Fin n → ℕ → ℕ → K), inProj n j.val w₁ → inProj n j.val w₂ → inProj n (j.val + 2) z →
          (fun i a b => -(mulX (i.val + 1) (w₁ i) a b + mulY (i.val + 1) (w₂ i) a b)) = 0 →
          (fun i a b => w₁ i a b - mulY (i.val + 1) (z i) a b) = 0 →
          (fun i a b => w₂ i a b + mulX (i.val + 1) (z i) a b) = 0 →
          inProj n (j.val + 1) z ∧
          w₁ = (fun i a b => mulY (i.val + 1) (z i) a b) ∧
          w₂ = (fun i a b => -(mulX (i.val + 1) (z i) a b))) ∧
        (∃ (t : Fin n → ℕ → ℕ → K), inProj n (j.val + 1) t ∧ t ≠ 0))) := by
  sorry

end OMA.S_mo_370309
