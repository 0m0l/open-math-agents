/-
MathOverflow question 267722: Different definitions of fractional Sobolev spaces
Source: https://mathoverflow.net/questions/267722
Credit: @Andyi955

Let Omega be a bounded and smooth domain in R^d. For any s in (0, 1), define
H_s(Omega) to be the space of functions u in L^2(Omega) such that
(x, y) |-> |u(x) - u(y)| / |x - y|^(d/2 + s) belongs to L^2(Omega x Omega),
and define H_tilde_s(Omega) to be the space of functions u = sum_{k >= 1} u_k Phi_k
in L^2(Omega) such that sum_{k >= 1} lambda_k^s u_k^2 < infinity, where lambda_k
and Phi_k are the eigenvalues and eigenfunctions of the Dirichlet Laplacian on Omega.
Question: do we have a continuous inclusion H_tilde_s(Omega) subset H_s(Omega)?
-/
import Mathlib

namespace OMA.S_mo_267722

/-- Smooth compactly supported real-valued test functions on an open set `Ω ⊆ ℝ^d`. -/
def IsTestFunction {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

/-- Membership in the Sobolev space `H^1_0(Ω)` as the `H^1`-closure of `C_c^∞(Ω)`. -/
def InH1Zero {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Ω)) : Prop :=
  ∃ ψ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ,
    (∀ n, IsTestFunction Ω (ψ n)) ∧
    Filter.Tendsto (fun n => ∫ x in Ω, (ψ n x - u x) ^ 2) Filter.atTop (nhds 0) ∧
    ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ∫ x, ‖fderiv ℝ (ψ m) x - fderiv ℝ (ψ n) x‖ ^ 2 < ε

/-- An `L^2(Ω)` function `u` is an eigenfunction of the Dirichlet Laplacian on `Ω`
with eigenvalue `lam` when `u ∈ H^1_0(Ω)` and `-Δ u = lam • u` in the weak sense on `Ω`. -/
def IsDirichletEigenfunction {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Ω)) (lam : ℝ) : Prop :=
  InH1Zero Ω u ∧
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, IsTestFunction Ω φ →
    ∫ x in Ω, u x * (-Laplacian.laplacian φ x) = lam * ∫ x in Ω, u x * φ x

theorem main :
    ∀ (d : ℕ) (_ : 0 < d)
      (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (_ : IsOpen Ω) (_ : Bornology.IsBounded Ω) (_ : IsConnected Ω)
      (s : ℝ) (_ : 0 < s) (_ : s < 1)
      (Φ : HilbertBasis ℕ ℝ (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Ω)))
      (lam : ℕ → ℝ)
      (_ : ∀ k, 0 < lam k)
      (_ : ∀ k, IsDirichletEigenfunction Ω (Φ k) (lam k)),
      ∃ C : ℝ, 0 < C ∧
        ∀ u : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict Ω),
          Summable (fun k => (lam k) ^ s * (Φ.repr u k) ^ 2) →
            MeasureTheory.MemLp
              (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
                |u p.1 - u p.2| / ‖p.1 - p.2‖ ^ ((d : ℝ) / 2 + s))
              2 ((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω)) ∧
            ‖u‖ ^ 2 +
              ∫ p, (|u p.1 - u p.2| / ‖p.1 - p.2‖ ^ ((d : ℝ) / 2 + s)) ^ 2
                ∂((MeasureTheory.volume.restrict Ω).prod (MeasureTheory.volume.restrict Ω)) ≤
              C * ∑' k, (lam k) ^ s * (Φ.repr u k) ^ 2 := by
  sorry

end OMA.S_mo_267722
