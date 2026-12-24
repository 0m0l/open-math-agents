import Mathlib

/-!
# CM Types, Siegel Modular Quotients, Rational Fourier Expansions, and Basis Dependence

Source: https://mathoverflow.net/q/499992 (question body on CM abelian varieties
`A = C^g / phi(I)` and `B = C^g / phi(J)` for a CM field `E` of degree `2g`,
holomorphic Siegel modular forms `f` for `Sp_g(Z)` with rational Fourier
coefficients, and whether `f(tau_I) / f(tau_J)` is algebraic and satisfies a
Galois reciprocity law).

This statement formalizes four exact algebraic/modular facts directly underlying
the question:

1. CM type embedding: given a field `E` over `Q` with an involution
   `iota : E ≃ₐ[Q] E` and a CM type `Phi : Fin g → (E →ₐ[Q] C)` (injective,
   `Phi i (iota x) = conj (Phi i x)`, and no two `Phi i, conj ∘ Phi j` equal),
   the `2g` embeddings `Phi` and `conj ∘ Phi` are pairwise distinct, and
   `cmMap Phi : E →ₗ[Q] (Fin g → C)` is `Q`-linear, injective (for `g >= 1`),
   and equivariant between `iota` and coordinatewise complex conjugation.
2. Siegel modular quotient invariance vs single-form basis dependence:
   for `siegelAct M tau = (A*tau + B)*(C*tau + D)^(-1)` and
   `siegelJ M tau = det(C*tau + D)`, any quotient `f/h` of weight-`k` forms is
   invariant under `M` (`f(M·tau)/h(M·tau) = f(tau)/h(tau)`), whereas for a
   single weight-`k` form `f`, changing symplectic bases by `M₁` and `M₂` scales
   `f(tau_I)/f(tau_J)` by `(siegelJ M₁ tau_I / siegelJ M₂ tau_J)^k`.
3. Rational Fourier expansion equivariance and algebraicity: for any finite
   rational linear combination `qEval S a q = ∑_{T ∈ S} a(T) * q(T)` (`a : ι → Q`),
   every `sigma ∈ Aut(C)` fixes all rational coefficients `a(T)` and commutes
   with ratios `qEval S a q / qEval S b q`, and if every `q(T)` is algebraic
   over `Q` then both `qEval S a q` and the quotient are algebraic over `Q`.
4. Genus-1 CM point `E = Q(i)`, `tau_I = i`: the modular matrix
   `S = [[0, -1], [1, 0]]` fixes `tau_I = i` with `siegelJ S i = i`, forcing
   `f(i) = 0` for every weight-`k` modular form with `4 ∤ k`.

What is not formalized: Shimura's full reciprocity law for canonical models,
or algebraicity of `f(tau_I) / f(tau_J)` for arbitrary weight-`k` Siegel modular
forms evaluated at CM points `tau_I, tau_J` (which requires Shimura's period
relations and reflex-field theory).

Credit: @yhay81
-/

namespace OMA.S_mo_499992

/-- Coordinate map `phi(z) = (Phi_1(z), ..., Phi_g(z))` from a CM type. -/
noncomputable def cmMap {g : ℕ} {E : Type} [Field E] [Algebra ℚ E]
    (Φ : Fin g → (E →ₐ[ℚ] ℂ)) : E →ₗ[ℚ] (Fin g → ℂ) where
  toFun z i := Φ i z
  map_add' x y := funext fun i ↦ map_add (Φ i) x y
  map_smul' q x := funext fun i ↦ by simp [Algebra.smul_def]

/-- Upper-left, upper-right, lower-left, lower-right `g x g` blocks. -/
def blkA {g : ℕ} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  fun i j ↦ M (Sum.inl i) (Sum.inl j)

def blkB {g : ℕ} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  fun i j ↦ M (Sum.inl i) (Sum.inr j)

def blkC {g : ℕ} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  fun i j ↦ M (Sum.inr i) (Sum.inl j)

def blkD {g : ℕ} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  fun i j ↦ M (Sum.inr i) (Sum.inr j)

/-- Siegel factor of automorphy `J(M, tau) = det(C * tau + D)`. -/
def siegelJ {g : ℕ} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : ℂ :=
  (blkC M * τ + blkD M).det

/-- Siegel fractional linear action `M · tau = (A * tau + B) * (C * tau + D)^(-1)`. -/
noncomputable def siegelAct {g : ℕ} (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  (blkA M * τ + blkB M) * (blkC M * τ + blkD M)⁻¹

/-- Finite Fourier expansion with rational coefficients evaluated at `q(T)`. -/
def qEval {ι : Type} (S : Finset ι) (a : ι → ℚ) (q : ι → ℂ) : ℂ :=
  ∑ T ∈ S, (a T : ℂ) * q T

theorem main :
    (∀ (g : ℕ) (E : Type) [Field E] [Algebra ℚ E] (ι : E ≃ₐ[ℚ] E)
        (Φ : Fin g → (E →ₐ[ℚ] ℂ)),
      (∀ x, ι (ι x) = x) →
      Function.Injective Φ →
      (∀ i x, Φ i (ι x) = starRingEnd ℂ (Φ i x)) →
      (∀ i j, Φ i ≠ ((Complex.conjAe.restrictScalars ℚ).toAlgHom.comp (Φ j))) →
      Function.Injective (Sum.elim Φ (fun i ↦ (Complex.conjAe.restrictScalars ℚ).toAlgHom.comp (Φ i))) ∧
      (∀ x, cmMap Φ (ι x) = fun i ↦ starRingEnd ℂ (cmMap Φ x i)) ∧
      (1 ≤ g → Function.Injective (cmMap Φ))) ∧
    (∀ (g k : ℕ) (M₁ M₂ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ)
        (τI τJ : Matrix (Fin g) (Fin g) ℂ) (f h : Matrix (Fin g) (Fin g) ℂ → ℂ),
      siegelJ M₁ τI ≠ 0 → siegelJ M₂ τJ ≠ 0 →
      f (siegelAct M₁ τI) = (siegelJ M₁ τI) ^ k * f τI →
      h (siegelAct M₁ τI) = (siegelJ M₁ τI) ^ k * h τI →
      f (siegelAct M₂ τJ) = (siegelJ M₂ τJ) ^ k * f τJ →
      (h τI ≠ 0 →
        h (siegelAct M₁ τI) ≠ 0 ∧ f (siegelAct M₁ τI) / h (siegelAct M₁ τI) = f τI / h τI) ∧
      (f τJ ≠ 0 →
        f (siegelAct M₁ τI) / f (siegelAct M₂ τJ) =
          (siegelJ M₁ τI / siegelJ M₂ τJ) ^ k * (f τI / f τJ))) ∧
    (∀ (ι : Type) (S : Finset ι) (a b : ι → ℚ) (q : ι → ℂ),
      (∀ σ : ℂ ≃+* ℂ,
        σ (qEval S a q) = qEval S a (fun T ↦ σ (q T)) ∧
        (qEval S b q ≠ 0 →
          σ (qEval S a q / qEval S b q) =
            qEval S a (fun T ↦ σ (q T)) / qEval S b (fun T ↦ σ (q T)))) ∧
      ((∀ T ∈ S, IsAlgebraic ℚ (q T)) →
        IsAlgebraic ℚ (qEval S a q) ∧
        (qEval S b q ≠ 0 → IsAlgebraic ℚ (qEval S a q / qEval S b q)))) ∧
    (∀ (k : ℕ) (f : Matrix (Fin 1) (Fin 1) ℂ → ℂ),
      let S1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := Matrix.fromBlocks 0 (-1) 1 0
      let τ0 : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ Complex.I
      siegelAct S1 τ0 = τ0 ∧
      siegelJ S1 τ0 = Complex.I ∧
      (¬ 4 ∣ k → f (siegelAct S1 τ0) = (siegelJ S1 τ0) ^ k * f τ0 → f τ0 = 0)) := by
  sorry

end OMA.S_mo_499992
