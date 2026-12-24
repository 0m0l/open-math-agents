import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Complex.Order

/-!
# Trying to show a map between two Von Neumann algebras is normal
Source: https://mathoverflow.net/questions/504485

For every concrete von Neumann algebra, every normal unital completely positive
endomorphism, and every free ultrafilter on the natural numbers, the weak operator
limit of the Cesàro averages is a unital completely positive projection onto the
fixed-point space. Normality is expressed by preservation of weak operator
convergence on norm-bounded sets. Complete positivity in the concrete
representation is expressed by the quadratic forms of all finite block matrices.

For a unital completely positive endomorphism of any complex C*-algebra, the dual
and bidual Cesàro averages each give a weak-* limit projection for the same free
ultrafilter. The adjoint of the dual projection is weak-* continuous, and its
range lies in the fixed-point space on the bidual. The proposed surjectivity onto
that space and the proposed interchange of adjoint and ultralimit both fail:
there is a unital example in which the bidual ultralimit projection is also
non-normal. Normality on the bidual is weak-* continuity for its canonical predual.

In both unital completely positive hypotheses, the automatic norm bound of one
is included explicitly. The averages use the first (n) iterates and disregard
the value at zero, as every free ultrafilter contains the positive integers.
-/

open Filter
open scoped Topology BigOperators InnerProductSpace ComplexOrder

namespace OMA.S_mo_504485

universe u

noncomputable section

def cesaro {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T : X →L[ℂ] X) (n : ℕ) : X →L[ℂ] X :=
  (((n : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k ∈ Finset.range n, T ^ k

def IsFixedProjection {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (T P : X →L[ℂ] X) : Prop :=
  (∀ x, T (P x) = P x) ∧ ∀ x, T x = x → P x = x

section Concrete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (M : VonNeumannAlgebra H)

def operatorWOT (x : M.toStarSubalgebra) : H →WOT[ℂ] H :=
  ContinuousLinearMapWOT.ofCLM x.val

def IsNormal (T : M.toStarSubalgebra →L[ℂ] M.toStarSubalgebra) : Prop :=
  ∀ (l : Filter M.toStarSubalgebra) (x : M.toStarSubalgebra) (R : ℝ),
    (∀ᶠ a in l, ‖a‖ ≤ R) →
    Tendsto (operatorWOT M) l (𝓝 (operatorWOT M x)) →
    Tendsto (fun a => operatorWOT M (T a)) l (𝓝 (operatorWOT M (T x)))

def IsConcreteUCP (T : M.toStarSubalgebra →L[ℂ] M.toStarSubalgebra) : Prop :=
  T 1 = 1 ∧ ‖T‖ ≤ 1 ∧
    ∀ (n : ℕ) (a : Matrix (Fin n) (Fin n) M.toStarSubalgebra),
      (∀ ξ : Fin n → H, 0 ≤ ∑ i, ∑ j, ⟪ξ i, (a i j).val (ξ j)⟫_ℂ) →
      ∀ ξ : Fin n → H, 0 ≤ ∑ i, ∑ j, ⟪ξ i, (T (a i j)).val (ξ j)⟫_ℂ

end Concrete

section Dual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

def transpose (T : X →L[ℂ] X) :
    StrongDual ℂ X →L[ℂ] StrongDual ℂ X :=
  (ContinuousLinearMap.compL ℂ X X ℂ).flip T

def IsWeakStarContinuous (P : StrongDual ℂ X →L[ℂ] StrongDual ℂ X) : Prop :=
  Continuous (fun f : WeakDual ℂ X => (P f.toStrongDual).toWeakDual)

def IsWeakStarCesaroLimit (T P : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
    (ω : Ultrafilter ℕ) : Prop :=
  ∀ f : StrongDual ℂ X, ∀ x : X,
    Tendsto (fun n => cesaro T n f x) (ω : Filter ℕ) (𝓝 (P f x))

end Dual

def IsUCP {A : Type*} [CStarAlgebra A] (T : A →L[ℂ] A) : Prop :=
  T 1 = 1 ∧ ‖T‖ ≤ 1 ∧
    ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) A), ∃ C : Matrix (Fin n) (Fin n) A,
      (star B * B).map T = star C * C

theorem main :
    (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (φ : M.toStarSubalgebra →L[ℂ] M.toStarSubalgebra)
      (ω : Ultrafilter ℕ), (ω : Filter ℕ) ≤ atTop →
      IsNormal M φ → IsConcreteUCP M φ →
      ∃ E : M.toStarSubalgebra →L[ℂ] M.toStarSubalgebra,
        IsConcreteUCP M E ∧ IsFixedProjection φ E ∧
        ∀ x, Tendsto (fun n => operatorWOT M (cesaro φ n x)) (ω : Filter ℕ)
          (𝓝 (operatorWOT M (E x)))) ∧
    (∀ (A : Type u) [CStarAlgebra A] (ψ : A →L[ℂ] A) (ω : Ultrafilter ℕ),
      (ω : Filter ℕ) ≤ atTop → IsUCP ψ →
      ∃ E Q,
        IsWeakStarCesaroLimit (transpose ψ) E ω ∧
        IsFixedProjection (transpose ψ) E ∧
        IsWeakStarCesaroLimit (transpose (transpose ψ)) Q ω ∧
        IsFixedProjection (transpose (transpose ψ)) Q ∧
        IsWeakStarContinuous (transpose E) ∧
        IsFixedProjection (transpose E) (transpose E) ∧
        Set.range (transpose E) ⊆ {f | transpose (transpose ψ) f = f}) ∧
    (∃ (A : Type) (_ : CStarAlgebra A) (ψ : A →L[ℂ] A) (ω : Ultrafilter ℕ)
      (E : StrongDual ℂ A →L[ℂ] StrongDual ℂ A)
      (Q : StrongDual ℂ (StrongDual ℂ A) →L[ℂ] StrongDual ℂ (StrongDual ℂ A)),
      (ω : Filter ℕ) ≤ atTop ∧ IsUCP ψ ∧
      IsWeakStarCesaroLimit (transpose ψ) E ω ∧
      IsFixedProjection (transpose ψ) E ∧
      IsWeakStarCesaroLimit (transpose (transpose ψ)) Q ω ∧
      IsFixedProjection (transpose (transpose ψ)) Q ∧
      Set.range (transpose E) ⊂ {f | transpose (transpose ψ) f = f} ∧
      Q ≠ transpose E ∧ ¬ IsWeakStarContinuous Q) := by sorry

end

end OMA.S_mo_504485
