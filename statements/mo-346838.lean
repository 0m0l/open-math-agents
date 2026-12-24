import Mathlib

/-!
# Weak Hessian for solutions to certain quasilinear elliptic PDEs

Source: https://mathoverflow.net/questions/346838

Consider the quasilinear elliptic PDE
$$\operatorname{div}\!\left((1 + |\nabla u|^2)^{m/2 - 1} \nabla u\right) = 0$$
on the open unit ball $B^n \subset \mathbb{R}^n$ ($n \ge 1$) with exponent $1 < m < 2$.
We formalize the question of whether every weak solution $u \in W^{1, m}(B^n)$ necessarily
satisfies $u \in W^{2, 1}_{\mathrm{loc}}(B^n)$ and the local weighted Hessian integrability
$$\int_K (1 + |\nabla u|)^{m - 2} |\nabla^2 u|^2 < \infty$$
for every compact subset $K \subset B^n$.
-/

namespace OMA.S_mo_346838

open MeasureTheory

/-- Euclidean space $\mathbb{R}^n$ represented as `Fin n → ℝ`. -/
abbrev RN (n : ℕ) : Type := Fin n → ℝ

/-- Squared Euclidean norm $|v|^2 = \sum_{i=1}^n v_i^2$ on $\mathbb{R}^n$. -/
def eucNormSq {n : ℕ} (v : RN n) : ℝ :=
  ∑ i : Fin n, (v i) ^ 2

/-- Euclidean norm $|v| = \sqrt{\sum_{i=1}^n v_i^2}$ on $\mathbb{R}^n$. -/
noncomputable def eucNorm {n : ℕ} (v : RN n) : ℝ :=
  Real.sqrt (eucNormSq v)

/-- The open Euclidean unit ball $B^n = \{x \in \mathbb{R}^n : |x| < 1\}$. -/
def unitBall (n : ℕ) : Set (RN n) :=
  { x : RN n | eucNormSq x < 1 }

/-- Smooth compactly supported real-valued test functions $\varphi \in C_c^\infty(B^n)$. -/
def IsBallTestFun (n : ℕ) (φ : RN n → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ unitBall n

/-- `v` is the weak $i$-th partial derivative of `u` on $B^n$. -/
def HasWeakPartialBall {n : ℕ} (u v : RN n → ℝ) (i : Fin n) : Prop :=
  ∀ φ : RN n → ℝ, IsBallTestFun n φ →
    ∫ x in unitBall n, v x * φ x =
      - ∫ x in unitBall n, u x * fderiv ℝ φ x (Pi.single i 1)

/-- `u` belongs to the Sobolev space $W^{1, m}(B^n)$ with weak gradient `g`. -/
def IsW1m (n : ℕ) (m : ℝ) (u : RN n → ℝ) (g : Fin n → RN n → ℝ) : Prop :=
  MemLp u (ENNReal.ofReal m) (volume.restrict (unitBall n)) ∧
  (∀ i : Fin n, MemLp (g i) (ENNReal.ofReal m) (volume.restrict (unitBall n))) ∧
  (∀ i : Fin n, HasWeakPartialBall u (g i) i)

/-- `u ∈ W^{1, m}(B^n)` with weak gradient `g` is a weak solution of
$\operatorname{div}((1 + |\nabla u|^2)^{m/2 - 1} \nabla u) = 0$ on $B^n$. -/
def IsWeakSol (n : ℕ) (m : ℝ) (u : RN n → ℝ) (g : Fin n → RN n → ℝ) : Prop :=
  IsW1m n m u g ∧
  ∀ φ : RN n → ℝ, IsBallTestFun n φ →
    ∫ x in unitBall n,
      ∑ i : Fin n,
        (1 + eucNormSq (fun j => g j x)) ^ (m / 2 - 1) * g i x *
          fderiv ℝ φ x (Pi.single i 1) = 0

/-- Every weak solution $u \in W^{1, m}(B^n)$ ($n \ge 1$, $1 < m < 2$) of
$\operatorname{div}((1 + |\nabla u|^2)^{m/2 - 1} \nabla u) = 0$ belongs to
$W^{2, 1}_{\mathrm{loc}}(B^n)$ and satisfies the local weighted Hessian bound
$\int_K (1 + |\nabla u|)^{m - 2} |\nabla^2 u|^2 < \infty$ on every compact $K \subset B^n$. -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (m : ℝ), 1 < m → m < 2 →
    ∀ (u : RN n → ℝ) (g : Fin n → RN n → ℝ),
      IsWeakSol n m u g →
      ∃ (h : Fin n → Fin n → RN n → ℝ),
        (∀ (i j : Fin n) (K : Set (RN n)), IsCompact K → K ⊆ unitBall n →
          IntegrableOn (h i j) K volume) ∧
        (∀ i j : Fin n, HasWeakPartialBall (g i) (h i j) j) ∧
        (∀ (K : Set (RN n)), IsCompact K → K ⊆ unitBall n →
          IntegrableOn
            (fun x =>
              (1 + eucNorm (fun i => g i x)) ^ (m - 2) *
                ∑ i : Fin n, ∑ j : Fin n, (h i j x) ^ 2)
            K volume) := by
  sorry

end OMA.S_mo_346838
