import Mathlib

/- Source: https://mathoverflow.net/questions/230346
   The row and column equations encode the small solutions for H¹ and H₁ in
   Grishkov and Logachev, https://arxiv.org/abs/1807.08675, §§1.6–1.7.
   The matrix and its transpose are the examples in §4. The vanishing of
   exactly one module in each case witnesses that the pairing map can fail
   to be injective and can fail to be surjective. -/

namespace OMA.S_mo_230346

open Matrix Filter

abbrev Ix := Fin 2 ⊕ Fin 2

def Qzero {K : Type} [Field K] (θ : K) (A : Matrix (Fin 2) (Fin 2) K) :
    Matrix Ix Ix K :=
  Matrix.fromBlocks 0 1 ((-θ) • (1 : Matrix (Fin 2) (Fin 2) K)) (-A)

def Qone {K : Type} [Field K] : Matrix Ix Ix K :=
  Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) K) 0 1 0

def prev {K : Type} [Zero K] (v : ℕ → Ix → K) : ℕ → Ix → K
  | 0 => 0
  | n+1 => v n

def fr {K : Type} [Field K] (x : Ix → K) : Ix → K := fun i => x i ^ 2

def small {K : Type} [NormedField K] (v : ℕ → Ix → K) : Prop :=
  ∀ i, Tendsto (fun n => v n i) atTop (nhds 0)

def rowSol {K : Type} [NormedField K] (θ : K) (A : Matrix (Fin 2) (Fin 2) K)
    (v : ℕ → Ix → K) : Prop :=
  small v ∧ ∀ n, (fr (v n) ᵥ* Qzero θ A) + (fr (prev v n) ᵥ* Qone) = v n

def colSol {K : Type} [NormedField K] (θ : K) (A : Matrix (Fin 2) (Fin 2) K)
    (v : ℕ → Ix → K) : Prop :=
  small v ∧ ∀ n, (Qzero θ A *ᵥ v n) + (Qone *ᵥ prev v n) = fr (v n)

abbrev Base := LaurentSeries (ZMod 2)

def completionData (K : Type) [NormedField K] [Algebra Base K] : Prop :=
  (∀ a : Base, a ≠ 0 → ‖algebraMap Base K a‖ = (2 : ℝ) ^ (-a.order)) ∧
  Dense {x : K | IsAlgebraic Base x}

theorem main :
  ∀ (K : Type) [NormedField K] [CompleteSpace K] [IsAlgClosed K]
    [CharP K 2] [IsUltrametricDist K] [Algebra Base K], completionData K →
    let θ : K := algebraMap Base K (HahnSeries.single (-1 : ℤ) 1)

    let A : Matrix (Fin 2) (Fin 2) K := !![θ, θ^6; (θ^2)⁻¹, 0]
    (∀ y, rowSol θ A y → y = 0) ∧ (∃ x, colSol θ A x ∧ x ≠ 0) ∧
    (∃ y, rowSol θ A.transpose y ∧ y ≠ 0) ∧ (∀ x, colSol θ A.transpose x → x = 0) := by
  sorry

end OMA.S_mo_230346
