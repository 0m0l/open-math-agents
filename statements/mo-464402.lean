import Mathlib

/-!
# Can gradient zero implies that a function is constant with Hörmander vector fields

Source: https://mathoverflow.net/questions/464402 (Houa, 18 February 2024)
Credit: @sobrien032

Question. Suppose $\Omega\subset\mathbb{R}^n$ is an open bounded domain. Let
$v\in W_{X,0}^{1,p}(\Omega)$ with $\|Xv\|_{L^p(\Omega)}=0$, can we prove
$v\equiv0$ in $\Omega$? (If not, what conditions can be added to obtain $v\equiv 0$?)

`main` states the affirmative answer.

* `Space n` is coordinate space $\mathbb R^n$, with Lebesgue measure. Both $n$ and $m$
  are positive integers. A domain is a nonempty connected open set. The functions are
  real-valued and equality in the Sobolev space is equality Lebesgue-almost everywhere.
* The norm convention is $1\le p\le\infty$, including the essential-supremum norm at
  $p=\infty$. Smoothness means $C^\infty$. The fields are defined on all of $\mathbb R^n$.
  The Hörmander condition says that the fields and their iterated Lie brackets span
  $\mathbb R^n$ at every point.
* `along` differentiates smooth functions along a field. `negativeAdjoint` is the negative
  formal adjoint, the divergence of the test function times the field. `WeakAlong`
  specifies the weak derivative by integration against compactly supported smooth tests
  in $\Omega$. Functions are represented on the ambient space and all Sobolev conditions
  use the restricted measure of $\Omega$.
* `InZeroSobolev` records $v$ and its weak derivatives $w_j$ in $L^p$, together with a
  sequence from $C_c^\infty(\Omega)$ converging to them in the listed norms. Since the
  sum is finite, componentwise norm convergence is equivalent to convergence in the
  stated Sobolev norm. The conclusion is $v=0$ almost everywhere in $\Omega$.
* The follow-up asking for extra conditions is contingent on a negative answer.
  The proposed hypoellipticity argument is a proof approach in the source.
-/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

namespace OMA.S_mo_464402

/-- Coordinate space with the standard real coordinate directions. -/
abbrev Space (n : ℕ) := Fin n → ℝ

/-- The coordinate vector with a one in position `i`. -/
noncomputable def coord (n : ℕ) (i : Fin n) : Space n := Pi.single i 1

/-- Differentiation of a smooth scalar function along a vector field. -/
noncomputable def along {n : ℕ} (V : Space n → Space n) (f : Space n → ℝ) : Space n → ℝ :=
  fun x => fderiv ℝ f x (V x)

/-- The divergence of the test function times the field. -/
noncomputable def negativeAdjoint {n : ℕ} (V : Space n → Space n) (g : Space n → ℝ) : Space n → ℝ :=
  fun x => ∑ i : Fin n, fderiv ℝ (fun y => g y * V y i) x (coord n i)

/-- The original fields and all words made by taking successive Lie brackets. -/
inductive BracketWord (m : ℕ) where
  | field : Fin m → BracketWord m
  | bracket : BracketWord m → BracketWord m → BracketWord m

/-- Evaluate a bracket word using Mathlib's Lie bracket of vector fields. -/
noncomputable def BracketWord.eval {n m : ℕ} (X : Fin m → Space n → Space n) :
    BracketWord m → Space n → Space n
  | .field i => X i
  | .bracket A B => VectorField.lieBracket ℝ (A.eval X) (B.eval X)

/-- Smoothness and bracket generation at every point of the ambient space. -/
def Hormander {n m : ℕ} (X : Fin m → Space n → Space n) : Prop :=
  (∀ j, ContDiff ℝ ∞ (X j)) ∧
    ∀ x, Submodule.span ℝ (Set.range (fun A : BracketWord m => A.eval X x)) = ⊤

/-- The weak derivative along a vector field, tested inside the domain. -/
def WeakAlong {n : ℕ} (Ω : Set (Space n)) (V : Space n → Space n)
    (f w : Space n → ℝ) : Prop :=
  ∀ g : Space n → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ω →
    (∫ x in Ω, w x * g x) = -(∫ x in Ω, f x * negativeAdjoint V g x)

/-- The zero-boundary graph-norm closure of compactly supported smooth functions. -/
def InZeroSobolev {n m : ℕ} (X : Fin m → Space n → Space n)
    (Ω : Set (Space n)) (p : ℝ≥0∞) (f : Space n → ℝ) (w : Fin m → Space n → ℝ) : Prop :=
  MemLp f p (volume.restrict Ω) ∧
    (∀ j, MemLp (w j) p (volume.restrict Ω) ∧ WeakAlong Ω (X j) f (w j)) ∧
    ∃ s : ℕ → Space n → ℝ,
      (∀ k, ContDiff ℝ ∞ (s k) ∧ HasCompactSupport (s k) ∧ tsupport (s k) ⊆ Ω) ∧
      Tendsto (fun k => eLpNorm (s k - f) p (volume.restrict Ω)) atTop (𝓝 0) ∧
      ∀ j, Tendsto (fun k => eLpNorm (along (X j) (s k) - w j) p (volume.restrict Ω))
        atTop (𝓝 0)

/-- Zero horizontal gradient forces a zero-boundary Sobolev function to vanish. -/
theorem main : ∀ (n m : ℕ), 0 < n → 0 < m →
    ∀ (p : ℝ≥0∞), 1 ≤ p →
    ∀ (X : Fin m → Space n → Space n), Hormander X →
    ∀ (Ω : Set (Space n)), IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
    ∀ (v : Space n → ℝ) (w : Fin m → Space n → ℝ),
      InZeroSobolev X Ω p v w →
      (∑ j, eLpNorm (w j) p (volume.restrict Ω)) = 0 →
      v =ᵐ[volume.restrict Ω] 0 := by
  sorry

end OMA.S_mo_464402
