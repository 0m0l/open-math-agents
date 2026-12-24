import Mathlib

/-!
# The cohomology class of a Pfaffian of a family of skew symmetric matrices

Source: https://mathoverflow.net/questions/495257

Let $\nabla^t$ be a smooth family of connections over an open subset $U \subseteq \mathbb{R}^{2n}$
with curvature matrices $\Omega(t)$ that are skew-symmetric in the standard frame. Without assuming
that the connections $\nabla^t$ are metric, is the de Rham cohomology class of
$\operatorname{Pf}(\Omega(t))$ independent of $t$?
-/

namespace OMA.S_mo_495257

open ContinuousAlternatingMap

/-- The Euclidean coordinate space `ℝ^{2n}`. -/
abbrev Euc (n : ℕ) : Type := Fin (2 * n) → ℝ

/-- The elementary coordinate `k`-form `dx^{idx 0} ∧ ⋯ ∧ dx^{idx (k - 1)}` on `ℝ^m`. -/
noncomputable def wedgeCoords {m : ℕ} :
    (k : ℕ) → (Fin k → Fin m) → ((Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ)
  | 0, _ => ContinuousAlternatingMap.constOfIsEmpty ℝ (Fin m → ℝ) (Fin 0) (1 : ℝ)
  | k + 1, idx =>
      ContinuousAlternatingMap.alternatizeUncurryFin
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) (idx 0)).smulRight
          (wedgeCoords k (idx ∘ Fin.succ)))

/-- The wedge product of two real-valued `1`-forms on `ℝ^m`. -/
noncomputable def wedgeOneForm {m : ℕ}
    (α β : (Fin m → ℝ) [⋀^Fin 1]→L[ℝ] ℝ) : (Fin m → ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Fin m → ℝ) (F := ℝ)
      (0 : Fin 1)).symm α).smulRight β)

/-- The curvature `2`-form matrix `Ω_{ij}(t) = dA_{ij}(t) + ∑_k A_{ik}(t) ∧ A_{kj}(t)` in the
standard frame on `ℝ^{2n}`. -/
noncomputable def curvatureMatrix {n : ℕ}
    (A : ℝ → Euc n → Fin (2 * n) → Fin (2 * n) → (Euc n [⋀^Fin 1]→L[ℝ] ℝ))
    (t : ℝ) (x : Euc n) (i j : Fin (2 * n)) : Euc n [⋀^Fin 2]→L[ℝ] ℝ :=
  extDeriv (fun y => A t y i j) x + ∑ k : Fin (2 * n), wedgeOneForm (A t x i k) (A t x k j)

/-- Helper indexing `2k` and `2k + 1` inside `Fin (2 * n)`. -/
def pairIdx {n : ℕ} (k : Fin n) (b : Fin 2) : Fin (2 * n) :=
  Fin.cast (Nat.mul_comm n 2) (finProdFinEquiv (k, b))

/-- The top-form coefficient of the Pfaffian of a `2n × 2n` matrix of `2`-forms on `ℝ^{2n}`:
`Pf(Ω) = (1 / (2^n n!)) ∑_{σ ∈ S_{2n}} sgn(σ) Ω_{σ(0),σ(1)} ∧ ⋯ ∧ Ω_{σ(2n-2),σ(2n-1)}`. -/
noncomputable def pfaffianCoeff {n : ℕ}
    (Ω : Fin (2 * n) → Fin (2 * n) → (Euc n [⋀^Fin 2]→L[ℝ] ℝ)) : ℝ :=
  ((4 : ℝ) ^ n * (Nat.factorial n : ℝ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin (2 * n)), ∑ τ : Equiv.Perm (Fin (2 * n)),
      (Equiv.Perm.sign σ : ℝ) * (Equiv.Perm.sign τ : ℝ) *
        ∏ k : Fin n,
          Ω (σ (pairIdx k 0)) (σ (pairIdx k 1))
            ![Pi.single (τ (pairIdx k 0)) (1 : ℝ), Pi.single (τ (pairIdx k 1)) (1 : ℝ)]

/-- The Pfaffian `2n`-form `Pf(Ω)` on `ℝ^{2n}`. -/
noncomputable def pfaffianForm {n : ℕ}
    (Ω : Euc n → Fin (2 * n) → Fin (2 * n) → (Euc n [⋀^Fin 2]→L[ℝ] ℝ))
    (x : Euc n) : Euc n [⋀^Fin (2 * n)]→L[ℝ] ℝ :=
  pfaffianCoeff (Ω x) • wedgeCoords (2 * n) id

/-- Two `k`-forms on an open subset `U ⊆ ℝ^m` represent the same de Rham cohomology class on `U`
when their difference is exact on `U` (and equal on `U` for `k = 0`). -/
def SameDeRhamClass {m : ℕ} (U : Set (Fin m → ℝ)) :
    ∀ {k : ℕ},
      ((Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ) →
      ((Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ) → Prop
  | 0, ω₁, ω₂ => ∀ x ∈ U, ω₁ x = ω₂ x
  | k + 1, ω₁, ω₂ =>
      ∃ β : (Fin m → ℝ) → (Fin m → ℝ) [⋀^Fin k]→L[ℝ] ℝ,
        ContDiffOn ℝ (⊤ : ℕ∞) β U ∧ ∀ x ∈ U, extDeriv β x = ω₁ x - ω₂ x

/-- For every smooth family of connections `∇^t` over an open subset `U ⊆ ℝ^{2n}` whose curvature
matrices `Ω(t)` are skew-symmetric in the standard frame, the de Rham cohomology class of
`Pf(Ω(t))` on `U` is independent of `t`. -/
theorem main :
    ∀ (n : ℕ) (U : Set (Euc n)), IsOpen U →
      ∀ (A : ℝ → Euc n → Fin (2 * n) → Fin (2 * n) → (Euc n [⋀^Fin 1]→L[ℝ] ℝ)),
        (∀ i j, ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : ℝ × Euc n => A p.1 p.2 i j) (Set.univ ×ˢ U)) →
        (∀ t, ∀ x ∈ U, ∀ i j,
          curvatureMatrix A t x i j = -curvatureMatrix A t x j i) →
        ∀ t₁ t₂ : ℝ,
          SameDeRhamClass U
            (pfaffianForm (curvatureMatrix A t₁))
            (pfaffianForm (curvatureMatrix A t₂)) := by
  sorry

end OMA.S_mo_495257
