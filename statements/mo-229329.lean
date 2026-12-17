import Mathlib

/-!
# Which derivative appears in the Picard iteration?

Source: https://mathoverflow.net/questions/229329
Answer: https://mathoverflow.net/a/434163

The question asks whether the matrix derivative in Bass's Picard recursion can be read as the
derivative with respect to the driving path. Its proposed identity at the first Picard step is
that the derivative applied to a Cameron–Martin direction H equals H(t), since the zeroth
iterate is constant as a function of the path.

The theorem computes both derivatives at the zeroth and first steps and disproves the proposed
path identity, even for a smooth bounded scalar diffusion coefficient. The zeroth iterate is
the identity in the initial state, so its initial-state derivative is the identity matrix.
For the first iterate, the initial-state derivative applied to v is
v + (Dσ(x)v)(W(t) − W(0)). The path derivative applied to H is σ(x)(H(t) − H(0)).
For a Brownian path W and a Cameron–Martin direction H, both start at zero. In the question's
display for the first iterate, the coefficient is σ(x), as given by the Picard recursion.

The first integral has a constant integrand σ(x). Its value is σ(x)(W(t) − W(0)).
The theorem also states the telescoping sum identity for this integral. The counterexample
uses σ ≡ 2 and H(s) = s, the primitive of the square-integrable constant function 1.
-/

namespace OMA.S_mo_229329

open scoped unitInterval ContDiff

abbrev Vec (n : ℕ) := Fin (n + 1) → ℝ
abbrev Path (n : ℕ) := C(I, Vec n)
abbrev Diffusion (m d : ℕ) := Vec m →L[ℝ] Vec d

/-- The driving path increment, as a continuous linear map. -/
def increment {m : ℕ} (t : I) : Path m →L[ℝ] Vec m :=
  ContinuousMap.evalCLM ℝ t - ContinuousMap.evalCLM ℝ (0 : I)

/-- The zeroth Picard iterate at a fixed time. -/
def picardZero {m d : ℕ} (x : Vec d) (_W : Path m) : Vec d := x

/-- The first Picard iterate at time t. -/
def picardOne {m d : ℕ} (diffusion : Vec d → Diffusion m d) (t : I)
    (x : Vec d) (W : Path m) : Vec d :=
  x + diffusion x (increment t W)

theorem main :
    (∀ (m d : ℕ) (diffusion : Vec d → Diffusion m d) (x : Vec d) (W : Path m) (t : I),
      (∀ (n : ℕ) (q : ℕ → I), q 0 = 0 → q n = t →
        (∑ i ∈ Finset.range n, diffusion x (W (q (i + 1)) - W (q i))) = diffusion x (increment t W)) ∧
      HasFDerivAt (picardZero x) (0 : Path m →L[ℝ] Vec d) W ∧
      HasFDerivAt (fun y => picardZero y W) (ContinuousLinearMap.id ℝ (Vec d)) x ∧
      HasFDerivAt (picardOne diffusion t x) ((diffusion x).comp (increment t)) W ∧
      (∀ diffusion' : Vec d →L[ℝ] Diffusion m d, HasFDerivAt diffusion diffusion' x →
        HasFDerivAt (fun y => picardOne diffusion t y W)
          (ContinuousLinearMap.id ℝ (Vec d) +
            (ContinuousLinearMap.apply ℝ (Vec d) (increment t W)).comp diffusion') x)) ∧
    (∃ (diffusion : Vec 0 → Diffusion 0 0) (H : Path 0),
      ContDiff ℝ ∞ diffusion ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖diffusion x‖ ≤ K * (1 + ‖x‖)) ∧
      (∀ s : I, H s = ∫ _ in (0 : ℝ)..(s : ℝ), (1 : Vec 0)) ∧
      ∀ (x : Vec 0) (W : Path 0), fderiv ℝ (picardOne diffusion 1 x) W H ≠ H 1) := by
  sorry

end OMA.S_mo_229329
