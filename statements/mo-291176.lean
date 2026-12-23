import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A Banach family with different Besov regularity in the two variables

Source: https://mathoverflow.net/questions/291176
Credit: @samuelkahessay

Here is one construction for the requested partial pairings. It need
not be the largest space with those pairings. Use L²-normalized real
inhomogeneous Meyer wavelets ψ(j,k), scaling functions in row zero.
Use the wavelet definition of B^s_{p,q}: the ℓᵖ row sizes multiplied
by 2^{j(s+1/2−1/p)} must admit an ℓᑫ majorant. The reciprocal of
infinity is zero. This covers quasi-Banach exponents as well.

Choose two strictly positive envelopes a,b in the respective sequence
spaces. For example take the inverse row weight times 2^{−j−|k|},
or replace this final factor by sufficiently fast polynomial decay in
j and |k| for borderline smoothness. Use the tensor wavelets and divide
their coefficients by aᵢbⱼ. Require this matrix to be bounded, with
the supremum norm. The theorem identifies precisely this subspace of
tempered distributions with the Banach space ℓ∞ of all such matrices
and proves the partial Besov bounds for every Schwartz test.

The hypotheses spell out the input from the chosen wavelet system:
the Schwartz tensor operation, dense span of tensor wavelets, and
continuous weighted test analysis into ℓ¹ with its ordinary tensor
and biorthogonality identities. For Meyer wavelets these are the
standard rapidly decreasing Schwartz coefficient properties: the
envelopes grow at most polynomially in 2^j and |k|. See Y. Meyer,
Wavelets and Operators, and H. Triebel, Theory of Function Spaces III.
The construction only uses these input properties, and does not
assume any Besov regularity of a partial pairing.
-/

noncomputable section
namespace OMA.S_mo_291176
open MeasureTheory
open scoped ENNReal

abbrev Idx := ℕ × ℤ
abbrev S := SchwartzMap ℝ ℝ
abbrev S₂ := SchwartzMap (ℝ × ℝ) ℝ
abbrev Abs (α : Type) := lp (fun _ : α => ℝ) 1
abbrev Coeff := lp (fun _ : Idx × Idx => ℝ) (⊤ : ℝ≥0∞)

def row (p : ℝ≥0∞) (s : ℝ) (j : ℕ) := (2:ℝ)^((j:ℝ)*(s + 1/2 - (p⁻¹).toReal))

def besov (p q : ℝ≥0∞) (s : ℝ) (x : Idx → ℝ) : Prop :=
  ∃ r : ℕ → ℝ, Memℓp r q ∧ ∀ j,
    eLpNorm (fun k : ℤ => row p s j * x (j,k)) p Measure.count ≤ ENNReal.ofReal (r j)

theorem main :
    ∀ (p q P Q : ℝ≥0∞) (s t : ℝ), 0 < p → 0 < q → 0 < P → 0 < Q →
    ∀ a b : Idx → ℝ, (∀ i, 0 < a i) → (∀ i, 0 < b i) →
    besov p q s a → besov P Q t b →
    ∀ (ψ : Idx → S) (l r : S → S →L[ℝ] S₂),
    (∀ u v z, l u v z = u z.1 * v z.2) → (∀ u v, l u v = r v u) →
    Dense (Submodule.span ℝ (Set.range (fun z : Idx × Idx => l (ψ z.1) (ψ z.2))) : Set S₂) →
    ∀ (A B : S →L[ℝ] Abs Idx) (T : S₂ →L[ℝ] Abs (Idx × Idx)),
    (∀ i j, A (ψ i) j = if j = i then a i else 0) →
    (∀ i j, B (ψ i) j = if j = i then b i else 0) →
    (∀ u v i j, T (l u v) (i,j) = A u i * B v j) →
    ∃ L : Coeff →ₗ[ℝ] StrongDual ℝ S₂, Function.Injective L ∧
      (∀ z i j, L z (l (ψ i) (ψ j)) = z (i,j) * (a i * b j)) ∧
      (∀ F : StrongDual ℝ S₂, F ∈ LinearMap.range L ↔
        ∃ M : ℝ, 0 ≤ M ∧ ∀ i j, ‖F (l (ψ i) (ψ j))‖ ≤ M * (a i * b j)) ∧
      ∀ z φ, besov p q s (fun i => (L z).comp (r φ) (ψ i)) ∧
        besov P Q t (fun j => (L z).comp (l φ) (ψ j)) := by
  sorry

end OMA.S_mo_291176
