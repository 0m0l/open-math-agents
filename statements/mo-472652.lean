import Mathlib

/-!
# Chern-Simons Transgression, Maurer-Cartan WZW 3-Form, and Abelian Kernel Ranks

Source: https://mathoverflow.net/questions/472652
(Question body and comments: Chern-Simons level in `H^4(BG, Z)` transgressing via
`tau : H^4(BG, Z) -> H^3(G, Z)` to the WZW level; compact connected Lie groups reduced to finite
quotients of `K_1 x ... x K_n x U(1)^d`, with nontrivial kernel arising from `U(1)` factors.)

What is formalized here (exact 4D matrix differential-form calculus and abelian rank invariants):
1. Non-abelian Chern-Simons transgression identity (`d CS(A) = (1/4) tr(F wedge F)`):
   For any `n : Nat`, any `C^2` matrix-valued 1-form `A : Fin 4 -> (Fin 4 -> R) -> Matrix (Fin n) (Fin n) C`,
   and any `x : Fin 4 -> R`, the alternating 4-divergence of the Chern-Simons 3-form density
   `tr(A_{sigma(1)} partial_{sigma(2)} A_{sigma(3)} + (2/3) A_{sigma(1)} A_{sigma(2)} A_{sigma(3)})`
   equals `(1/4) * sum_{sigma in S_4} sgn(sigma) * tr(F_{sigma(0),sigma(1)} F_{sigma(2),sigma(3)})`,
   where `F_{mu,nu} = partial_mu A_nu - partial_nu A_mu + [A_mu, A_nu]`.
   Scaling by any integer Chern-Simons level `k : Z` scales both sides by `k`.
2. Pure-gauge Maurer-Cartan flatness and WZW 3-form:
   For any `C^2` matrix maps `g, h : (Fin 4 -> R) -> Matrix (Fin n) (Fin n) C` with `h y * g y = 1`,
   the Maurer-Cartan form `A_mu = h * partial_mu g` satisfies:
   - `F_{mu,nu} = 0` identically;
   - the WZW 3-form `-(1/3) * tr(A wedge A wedge A)` is closed (`d WZW = 0`);
   - left invariance under constant invertible `g |-> c * g` and right invariance of the trace
     3-form under constant invertible `g |-> g * c`.
3. Abelian / `U(1)^d` vanishing of the cubic term and flat torus kernel:
   - If the matrices `A_mu(x)` pairwise commute, the alternating cubic trace `tr(A wedge A wedge A)`
     vanishes identically.
   - For a diagonal `U(1)^d` connection `A_mu(x) = diag(a_mu(x))`, the curvature is diagonal with
     entries `partial_mu a_{nu,i} - partial_nu a_{mu,i}`, and `d CS(A) = 0` whenever each component
     is flat; moreover for any constant (translation-invariant) `U(1)^d` 1-form, both `CS` and
     `tr(F wedge F)` vanish identically.
4. Abelian cohomology rank asymmetry explaining the `U(1)` kernel of `tau`:
   - `sym2Card d = |{(i, j) in Fin d x Fin d | i <= j}| = d * (d + 1) / 2` (rank of `H^4(BU(1)^d, Z)`
     symmetric bilinear forms) and `alt3Card d = |{(i, j, k) | i < j < k}| = Nat.choose d 3`
     (rank of `H^3(U(1)^d, Z)` alternating 3-forms).
   - `0 < sym2Card d` for all `d >= 1`, while `alt3Card 1 = 0`, `alt3Card 2 = 0`, and
     `sym2Card 3 = 6 > 1 = alt3Card 3` (so `tau` cannot be injective on `U(1)^d` factors).

What is NOT formalized:
- Integral singular cohomology `H^4(BG, Z) -> H^3(G, Z)` via the Leray-Serre spectral sequence of
  the universal bundle `G -> EG -> BG` for general compact Lie groups `G`.

Credit: @yhay81
-/

namespace OMA.S_mo_472652

noncomputable def pDeriv4 (μ : Fin 4) (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  deriv (fun s : ℝ => f (Function.update x μ s)) (x μ)

noncomputable def pDerivM {n : ℕ} (μ : Fin 4)
    (F : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (x : Fin 4 → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => pDeriv4 μ (fun y => F y i j) x

noncomputable def curv {n : ℕ} (A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (μ ν : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  pDerivM μ (A ν) x - pDerivM ν (A μ) x + A μ x * A ν x - A ν x * A μ x

noncomputable def cs4Div {n : ℕ} (A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (x : Fin 4 → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 4),
    (Equiv.Perm.sign σ : ℂ) *
      pDeriv4 (σ 0)
        (fun y =>
          (A (σ 1) y * pDerivM (σ 2) (A (σ 3)) y +
            (2 / 3 : ℂ) • (A (σ 1) y * A (σ 2) y * A (σ 3) y)).trace) x

noncomputable def chern4 {n : ℕ} (A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (x : Fin 4 → ℝ) : ℂ :=
  (1 / 4 : ℂ) *
    ∑ σ : Equiv.Perm (Fin 4),
      (Equiv.Perm.sign σ : ℂ) * (curv A (σ 0) (σ 1) x * curv A (σ 2) (σ 3) x).trace

noncomputable def mcForm {n : ℕ} (g h : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (μ : Fin 4) (x : Fin 4 → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  h x * pDerivM μ g x

noncomputable def wzw4Div {n : ℕ} (g h : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (x : Fin 4 → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin 4),
    (Equiv.Perm.sign σ : ℂ) *
      pDeriv4 (σ 0)
        (fun y => -(1 / 3 : ℂ) * (mcForm g h (σ 1) y * mcForm g h (σ 2) y * mcForm g h (σ 3) y).trace) x

def sym2Card (d : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin d × Fin d => p.1 ≤ p.2).card

def alt3Card (d : ℕ) : ℕ :=
  (Finset.univ.filter fun t : Fin d × Fin d × Fin d => t.1 < t.2.1 ∧ t.2.1 < t.2.2).card

theorem main : (∀ (n : ℕ) (A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (x : Fin 4 → ℝ) (k : ℤ), (∀ μ i j, ContDiff ℝ 2 (fun y => A μ y i j)) → cs4Div A x = chern4 A x ∧ (k : ℂ) * cs4Div A x = (k : ℂ) * chern4 A x) ∧ (∀ (n : ℕ) (g h : (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (c cinv : Matrix (Fin n) (Fin n) ℂ) (μ ν : Fin 4) (x : Fin 4 → ℝ), (∀ i j, ContDiff ℝ 2 (fun y => g y i j)) → (∀ i j, ContDiff ℝ 2 (fun y => h y i j)) → (∀ y, h y * g y = 1) → cinv * c = 1 → curv (mcForm g h) μ ν x = 0 ∧ wzw4Div g h x = 0 ∧ mcForm (fun y => c * g y) (fun y => h y * cinv) μ x = mcForm g h μ x ∧ (∀ ρ σ : Fin 4, (mcForm (fun y => g y * c) (fun y => cinv * h y) ν x * mcForm (fun y => g y * c) (fun y => cinv * h y) ρ x * mcForm (fun y => g y * c) (fun y => cinv * h y) σ x).trace = (mcForm g h ν x * mcForm g h ρ x * mcForm g h σ x).trace)) ∧ (∀ (n d : ℕ) (A : Fin 4 → (Fin 4 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (a : Fin 4 → (Fin 4 → ℝ) → Fin d → ℂ) (ω : Fin 4 → Fin d → ℂ) (μ ν : Fin 4) (x : Fin 4 → ℝ), ((∀ μ ν : Fin 4, A μ x * A ν x = A ν x * A μ x) → ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * (A (σ 1) x * A (σ 2) x * A (σ 3) x).trace = 0) ∧ curv (fun α y => Matrix.diagonal (a α y)) μ ν x = Matrix.diagonal (fun i => pDeriv4 μ (fun y => a ν y i) x - pDeriv4 ν (fun y => a μ y i) x) ∧ ((∀ α i, ContDiff ℝ 2 (fun y => a α y i)) → (∀ α β i y, pDeriv4 α (fun z => a β z i) y = pDeriv4 β (fun z => a α z i) y) → cs4Div (fun α y => Matrix.diagonal (a α y)) x = 0) ∧ (cs4Div (fun α _ => Matrix.diagonal (ω α)) x = 0 ∧ chern4 (fun α _ => Matrix.diagonal (ω α)) x = 0)) ∧ (∀ d : ℕ, sym2Card d = d * (d + 1) / 2 ∧ alt3Card d = Nat.choose d 3 ∧ (1 ≤ d → 0 < sym2Card d) ∧ alt3Card 1 = 0 ∧ alt3Card 2 = 0 ∧ sym2Card 3 = 6 ∧ alt3Card 3 = 1) := by sorry

end OMA.S_mo_472652
