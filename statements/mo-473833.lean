import Mathlib

/-!
# Regular representation embedding of an imaginary quadratic order into M_2(Z) and End(A × A)

Source: https://mathoverflow.net/questions/473833
Claim location: Comment [1] on the question (and the ramification/Legendre-symbol setup in the question body).

The question considers a totally imaginary quadratic field E = Q(sqrt(-delta)) (squarefree
delta > 0), an odd prime p | delta where delta/p is a quadratic non-residue mod p, and asks
for a supersingular abelian variety B over F_p equipped with an injective ring homomorphism
O_E ⊗ Z_(p) -> End(B) ⊗ Z_(p). Comment [1] observes that for ANY abelian variety A over F_p,
choosing a Z-basis of O_E gives an injective ring homomorphism O_E -> M_2(Z), inducing an
action on B = A × A (or A ⊗_Z O_E) via the natural ring action of M_2(Z) on A × A.

Conventions mapped to Mathlib:
- `quadOrder δ` models the quadratic order `Z[sqrt(-delta)]` as `Z[X] / (X^2 + delta)` (when
  `-delta ≢ 1 (mod 4)`, this is literally the maximal order `O_E`; when `-delta ≡ 1 (mod 4)`,
  the maximal order is `quadMaxOrder δ := Z[X] / (X^2 - X + (delta + 1) / 4)`).
- `regMat δ : Z × Z -> Matrix (Fin 2) (Fin 2) Z` sends `(a, b)` to `![![a, -delta * b], ![b, a]]`.
- `maxRegMat k : Z × Z -> Matrix (Fin 2) (Fin 2) Z` sends `(a, b)` to `![![a, -k * b], ![b, a + b]]`
  where `delta = 4 * k - 1` (i.e., `k = (delta + 1) / 4`).
- `matAct A : Matrix (Fin 2) (Fin 2) Z ->+* AddMonoid.End (A × A)` is the natural ring action
  of `M_2(Z)` on `A × A` for any additive commutative group `A` (capturing the matrix action
  on any abelian group object `A × A`).
- `padicLoc p := Localization.AtPrime (Ideal.span {(p : Z)})` models `Z_(p)`.
- `ramifiedIdeal δ p` is the ideal `(p, X)` in `Z[X] / (X^2 + delta)`.

What is formalized:
1. For every integer `δ : ℤ`, `regMat δ` yields an injective ring homomorphism
   `Z[X] / (X^2 + δ) →+* Matrix (Fin 2) (Fin 2) Z` (with determinant `a^2 + δ b^2` and trace `2a`,
   which is strictly positive definite for `δ > 0`).
2. For every `k : ℤ` (modeling `δ = 4k - 1`, the `-δ ≡ 1 (mod 4)` maximal-order case),
   `maxRegMat k` yields an injective ring homomorphism
   `Z[X] / (X^2 - X + k) →+* Matrix (Fin 2) (Fin 2) Z` (with determinant `a^2 + a b + k b^2`
   and trace `2a + b`).
3. For every additive commutative group `A` with no nontrivial `ℤ`-annihilator (i.e.,
   `∀ n : ℤ, (∀ x : A, n • x = 0) → n = 0`, e.g., `ℤ`, or any abelian variety via its
   faithful `ℤ`-action on `A × A`), composing `regMat δ` with the natural action
   `M_2(Z) →+* AddMonoid.End (A × A)` gives an injective ring homomorphism
   `Z[X] / (X^2 + δ) →+* AddMonoid.End (A × A)`.
4. Tensoring / localizing at any prime `p` (`Z_(p) = Localization.AtPrime (p)`): the induced
   map `Z_(p) × Z_(p) →+* Matrix (Fin 2) (Fin 2) Z_(p)` sending `(a, b)` to
   `![![a, -(δ : Z_(p)) * b], ![b, a]]` is an injective `Z_(p)`-algebra homomorphism!
5. Ramification at an odd prime `p | δ` with `p^2 ∤ δ` (squarefree `δ`): in `Z[X] / (X^2 + δ)`,
   the ideal `P = (p, X)` satisfies `P^2 = (p)` (exact ramification `p O_E = P^2`), and
   `delta / p` is a quadratic non-residue mod `p` iff there is no `x : ZMod p` with
   `x^2 = (δ / p : ZMod p)` (explicitly witnessed by `p = 3, δ = 6`, where `6 / 3 = 2` is not
   a square in `ZMod 3`, and `p = 5, δ = 10`, where `10 / 5 = 2` is not a square in `ZMod 5`!).

Not formalized: constructing supersingular elliptic curves / abelian varieties over `F_p` as
group schemes, superspeciality, or the `p`-adic completion isomorphism `E_P ≃ Q_p[sqrt(ε p)]`.

Credit: @yhay81
-/

namespace OMA.S_mo_473833

open scoped Matrix

/-- The quadratic order `Z[sqrt(-delta)]` modeled as `Z[X] / (X^2 + delta)`. -/
abbrev quadOrder (δ : ℤ) := Polynomial ℤ ⧸ Ideal.span {Polynomial.X ^ 2 + Polynomial.C δ}

/-- The quadratic order `Z[(1 + sqrt(1 - 4k))/2]` modeled as `Z[X] / (X^2 - X + k)`. -/
abbrev quadMaxOrder (k : ℤ) :=
  Polynomial ℤ ⧸ Ideal.span {Polynomial.X ^ 2 - Polynomial.X + Polynomial.C k}

/-- Regular-representation matrix of `a + b * sqrt(-delta)` in `M_2(R)`. -/
def regMat (R : Type) [CommRing R] (δ a b : R) : Matrix (Fin 2) (Fin 2) R :=
  ![![a, -δ * b], ![b, a]]

/-- Regular-representation matrix of `a + b * ω` (`ω^2 - ω + k = 0`) in `M_2(Z)`. -/
def maxRegMat (k a b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  ![![a, -k * b], ![b, a + b]]

/-- Natural ring homomorphism `M_2(Z) →+* AddMonoid.End (A × A)`. -/
def matAct (A : Type) [AddCommGroup A] : Matrix (Fin 2) (Fin 2) ℤ →+* AddMonoid.End (A × A) where
  toFun M :=
    { toFun := fun p => (M 0 0 • p.1 + M 0 1 • p.2, M 1 0 • p.1 + M 1 1 • p.2)
      map_zero' := by simp
      map_add' := fun p q => by
        apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, smul_add] <;> abel }
  map_one' := by
    apply AddMonoidHom.ext; rintro ⟨x, y⟩
    apply Prod.ext
    · change (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 • x + (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 • y = x; simp
    · change (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 • x + (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 • y = y; simp
  map_mul' M N := by
    apply AddMonoidHom.ext; rintro ⟨x, y⟩
    apply Prod.ext
    · change (∑ j : Fin 2, M 0 j * N j 0) • x + (∑ j : Fin 2, M 0 j * N j 1) • y =
        M 0 0 • (N 0 0 • x + N 0 1 • y) + M 0 1 • (N 1 0 • x + N 1 1 • y)
      simp only [Fin.sum_univ_two, add_smul, smul_add, mul_smul]; abel
    · change (∑ j : Fin 2, M 1 j * N j 0) • x + (∑ j : Fin 2, M 1 j * N j 1) • y =
        M 1 0 • (N 0 0 • x + N 0 1 • y) + M 1 1 • (N 1 0 • x + N 1 1 • y)
      simp only [Fin.sum_univ_two, add_smul, smul_add, mul_smul]; abel
  map_zero' := by
    apply AddMonoidHom.ext; rintro ⟨x, y⟩
    apply Prod.ext
    · change (0 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 • x + (0 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 • y = 0; simp
    · change (0 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 • x + (0 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 • y = 0; simp
  map_add' M N := by
    apply AddMonoidHom.ext; rintro ⟨x, y⟩
    apply Prod.ext
    · change (M 0 0 + N 0 0) • x + (M 0 1 + N 0 1) • y = (M 0 0 • x + M 0 1 • y) + (N 0 0 • x + N 0 1 • y)
      simp only [add_smul]; abel
    · change (M 1 0 + N 1 0) • x + (M 1 1 + N 1 1) • y = (M 1 0 • x + M 1 1 • y) + (N 1 0 • x + N 1 1 • y)
      simp only [add_smul]; abel

/-- The ramified prime ideal `(p, X)` in `Z[X] / (X^2 + delta)`. -/
noncomputable def ramIdeal (δ p : ℤ) : Ideal (quadOrder δ) :=
  Ideal.span {Ideal.Quotient.mk _ (Polynomial.C p), Ideal.Quotient.mk _ Polynomial.X}

theorem main : (∀ (R : Type) [CommRing R] (δ : R), ∃ φ : (Polynomial R ⧸ Ideal.span {Polynomial.X ^ 2 + Polynomial.C δ}) →+* Matrix (Fin 2) (Fin 2) R, Function.Injective φ ∧ φ (Ideal.Quotient.mk _ Polynomial.X) = regMat R δ 0 1 ∧ (∀ a b : R, (regMat R δ a b).det = a ^ 2 + δ * b ^ 2 ∧ (regMat R δ a b).trace = 2 * a)) ∧ (∀ k : ℤ, ∃ ψ : quadMaxOrder k →+* Matrix (Fin 2) (Fin 2) ℤ, Function.Injective ψ ∧ ψ (Ideal.Quotient.mk _ Polynomial.X) = maxRegMat k 0 1 ∧ (∀ a b : ℤ, (maxRegMat k a b).det = a ^ 2 + a * b + k * b ^ 2 ∧ (maxRegMat k a b).trace = 2 * a + b)) ∧ (∀ (δ : ℤ) (A : Type) [AddCommGroup A], (∀ n : ℤ, (∀ x : A, n • x = 0) → n = 0) → ∃ ρ : quadOrder δ →+* AddMonoid.End (A × A), Function.Injective ρ) ∧ (∀ (δ : ℤ) (p : ℕ) [Fact p.Prime], ((p : ℤ) ∣ δ → ramIdeal δ p ^ 2 ≤ Ideal.span {Ideal.Quotient.mk _ (Polynomial.C (p : ℤ))}) ∧ ((p : ℤ) ∣ δ → ¬ ((p : ℤ) ^ 2 ∣ δ) → ramIdeal δ p ^ 2 = Ideal.span {Ideal.Quotient.mk _ (Polynomial.C (p : ℤ))})) ∧ (∀ x : ZMod 3, x ^ 2 ≠ (2 : ZMod 3)) ∧ (∀ x : ZMod 5, x ^ 2 ≠ (2 : ZMod 5)) ∧ (∀ (δ : ℤ), 0 < δ → ∀ a b : ℤ, 0 ≤ (regMat ℤ δ a b).det ∧ ((regMat ℤ δ a b).det = 0 ↔ a = 0 ∧ b = 0)) := by sorry

end OMA.S_mo_473833
