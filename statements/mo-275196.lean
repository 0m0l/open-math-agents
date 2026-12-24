import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_275196

/-- Finite sum over `Fin m` in an additive monoid. -/
def finSum {k : Type*} [Add k] [Zero k] : {m : ℕ} → (Fin m → k) → k
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

/-- Matrix multiplication on `Fin n → Fin n → k`. -/
def matMul {k : Type*} [Add k] [Mul k] [Zero k] {n : ℕ}
    (A B : Fin n → Fin n → k) (i j : Fin n) : k :=
  finSum (fun r => A i r * B r j)

/-- Lie bracket `[A, B] = AB - BA` on `Fin n → Fin n → k`. -/
def matBracket {k : Type*} [Add k] [Sub k] [Mul k] [Zero k] {n : ℕ}
    (A B : Fin n → Fin n → k) (i j : Fin n) : k :=
  matMul A B i j - matMul B A i j

/-- Matrix trace `∑ i, A i i`. -/
def matTrace {k : Type*} [Add k] [Zero k] {n : ℕ} (A : Fin n → Fin n → k) : k :=
  finSum (fun i => A i i)

/-- Scalar matrix `c · Iₙ`. -/
def matScalar {k : Type*} [Zero k] {n : ℕ} (c : k) (i j : Fin n) : k :=
  if i = j then c else 0

/-- Regular nilpotent Jordan block `Yₙ` (`(Yₙ)_{i, i+1} = 1`, `0` elsewhere). -/
def regNilp {k : Type*} [Zero k] [One k] {n : ℕ} (i j : Fin n) : k :=
  if i.val + 1 = j.val then 1 else 0

/-- Parabolic subalgebra `𝔭(μ) = ⨁_{m ≥ 0} 𝔤(μ, m)` for a diagonal cocharacter `μ : Fin n → ℤ`. -/
def inParabolic {k : Type*} [Zero k] {n : ℕ} (μ : Fin n → ℤ) (A : Fin n → Fin n → k) : Prop :=
  ∀ i j : Fin n, μ i < μ j → A i j = 0

/-- Positive-weight nilradical `𝔲(μ) = ⨁_{m ≥ 1} 𝔤(μ, m)` for a diagonal cocharacter `μ`. -/
def inUnipRad {k : Type*} [Zero k] {n : ℕ} (μ : Fin n → ℤ) (A : Fin n → Fin n → k) : Prop :=
  ∀ i j : Fin n, μ i ≤ μ j → A i j = 0

/-- Borel subalgebra `𝔟_σ` attached to a permutation `σ : Fin n → Fin n`. -/
def inBorel {k : Type*} [Zero k] {n : ℕ} (σ : Fin n → Fin n) (A : Fin n → Fin n → k) : Prop :=
  ∀ i j : Fin n, j.val < i.val → A (σ i) (σ j) = 0

/-- Upper-triangular Toeplitz matrices (the Lie algebra centralizer of `regNilp`). -/
def isUpperToeplitz {k : Type*} [Zero k] {n : ℕ} (A : Fin n → Fin n → k) : Prop :=
  (∀ i j : Fin n, j.val < i.val → A i j = 0) ∧
  (∀ (i j : Fin n) (hi : i.val + 1 < n) (hj : j.val + 1 < n),
    A i j = A ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩)

/--
Borel subgroups of centralizers of Lie algebra elements in bad characteristic (`mo-275196`):

1. **Clarke–Premet parabolic-to-Borel containment (arbitrary field `k`, `n : ℕ`, cocharacter `μ`)**:
   For any diagonal cocharacter `μ : Fin n → ℤ` and any `μ`-compatible surjection `σ : Fin n → Fin n`
   (`i ≤ j → μ (σ j) ≤ μ (σ i)`), `𝔭(μ)`, `𝔲(μ)`, and `𝔟_σ` are closed under matrix multiplication
   and the Lie bracket, and satisfy `𝔲(μ) ⊆ 𝔟_σ ⊆ 𝔭(μ)`. Thus every nilpotent element
   `e ∈ ⨁_{m ≥ 2} 𝔤(μ, m) ⊆ 𝔲(μ)` lies in `Lie(B_σ)` for every Borel `B_σ ⊆ P(μ)`.
   Moreover, for `μ(i) = -2i`, the regular nilpotent `Yₙ` lies in `𝔤(μ, 2) ⊆ 𝔲(μ)` with `𝔭(μ) = 𝔟_id`.
2. **Bad-characteristic `SLₙ` centralizer structure (`(n : k) = 0`, `n ≥ 2`)**:
   For `X = λ Iₙ + Yₙ` (`λ ≠ 0`), we have `tr(X) = 0` (`X ∈ 𝔰𝔩ₙ(k)`), and `[A, X] = 0` iff `A` is
   upper-triangular Toeplitz. Every `A ∈ C_{𝔰𝔩ₙ}(X)` decomposes as `A = N + c Iₙ` with `N`
   strictly upper-triangular Toeplitz (`N ∈ Lie(C_{SLₙ}(X)_red)`) and `c Iₙ ∈ 𝔷(𝔰𝔩ₙ)`.
   Although `X ∉ Lie(C_{SLₙ}(X)_red)`, the reduced centralizer `B₀` (unitriangular Toeplitz matrices)
   is closed under multiplication and satisfies `B₀ ⊆ B_id` and `X ∈ 𝔟_id`.
3. **Concrete non-very-good witness (`SL₂` in characteristic `2`)**:
   Over any field `k` with `(1 : k) + 1 = 0`, a matrix `g ∈ SL₂(k)` (`det g = 1`) commutes with
   `X = λ I₂ + Y₂` iff `g` is unitriangular (`g 0 0 = 1`, `g 1 1 = 1`, `g 1 0 = 0`), proving
   `C_{SL₂}(X)(k) = U₂(k)`.
-/
theorem main :
    (∀ (k : Type*) [Field k] (n : ℕ) (μ : Fin n → ℤ) (σ : Fin n → Fin n),
      Function.Surjective σ →
      (∀ i j : Fin n, i.val ≤ j.val → μ (σ j) ≤ μ (σ i)) →
      (∀ A B : Fin n → Fin n → k, inParabolic μ A → inParabolic μ B →
        inParabolic μ (matMul A B) ∧ inParabolic μ (matBracket A B)) ∧
      (∀ A B : Fin n → Fin n → k, inUnipRad μ A → inUnipRad μ B →
        inUnipRad μ (matMul A B) ∧ inUnipRad μ (matBracket A B)) ∧
      (∀ A B : Fin n → Fin n → k, inBorel σ A → inBorel σ B →
        inBorel σ (matMul A B) ∧ inBorel σ (matBracket A B)) ∧
      (∀ A : Fin n → Fin n → k, inUnipRad μ A → inBorel σ A) ∧
      (∀ A : Fin n → Fin n → k, inBorel σ A → inParabolic μ A) ∧
      (inUnipRad (fun i : Fin n => -(2 * (i.val : ℤ))) (regNilp (k := k) (n := n)) ∧
        ∀ A : Fin n → Fin n → k,
          inParabolic (fun i : Fin n => -(2 * (i.val : ℤ))) A ↔ inBorel id A)) ∧
    (∀ (k : Type*) [Field k] (n : ℕ), 2 ≤ n → (n : k) = 0 →
      ∀ (lam : k), lam ≠ 0 →
      let X : Fin n → Fin n → k := fun i j => matScalar lam i j + regNilp i j
      matTrace X = 0 ∧
      (∀ A : Fin n → Fin n → k, matBracket A X = (fun _ _ => 0) ↔ isUpperToeplitz A) ∧
      (∀ A : Fin n → Fin n → k, isUpperToeplitz A →
        ∃ c : k, ∃ N : Fin n → Fin n → k,
          isUpperToeplitz N ∧ (∀ i : Fin n, N i i = 0) ∧
          (∀ i j : Fin n, A i j = N i j + matScalar c i j)) ∧
      ¬ (isUpperToeplitz X ∧ ∀ i : Fin n, X i i = 0) ∧
      (∀ g h : Fin n → Fin n → k,
        (isUpperToeplitz g ∧ ∀ i : Fin n, g i i = 1) →
        (isUpperToeplitz h ∧ ∀ i : Fin n, h i i = 1) →
        isUpperToeplitz (matMul g h) ∧ ∀ i : Fin n, matMul g h i i = 1) ∧
      (∀ g : Fin n → Fin n → k, (isUpperToeplitz g ∧ ∀ i : Fin n, g i i = 1) → inBorel id g) ∧
      inBorel id X) ∧
    (∀ (k : Type*) [Field k], (1 : k) + 1 = 0 →
      ∀ (lam : k),
      let X : Fin 2 → Fin 2 → k := fun i j => matScalar lam i j + regNilp i j
      ∀ g : Fin 2 → Fin 2 → k,
        (g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 ∧ matBracket g X = (fun _ _ => 0)) ↔
        (g 0 0 = 1 ∧ g 1 1 = 1 ∧ g 1 0 = 0)) := by
  sorry

end OMA.S_mo_275196
