import OMAStatements.S_peierls_odd_carbon_rings_critical_temperature
import Mathlib

section
/-! Interfaces for the odd-ring Peierls proof. All angles are real numbers; k : ZMod L has angle 2 pi k / L. -/

namespace Odd
open Real Finset Matrix
open scoped ComplexOrder

/-! ## The model (same bodies as the statement file) -/
def ringMatrix {L : ℕ} (t : ZMod L → ℝ) : Matrix (ZMod L) (ZMod L) ℝ :=
  Matrix.of fun i j => (if j = i + 1 then t i else 0) + (if i = j + 1 then t j else 0)

noncomputable def levels {L : ℕ} [NeZero L] (t : ZMod L → ℝ) : ZMod L → ℝ :=
  (show (ringMatrix t).IsHermitian from
    Matrix.IsHermitian.ext fun i j => by simp [ringMatrix, add_comm]).eigenvalues

noncomputable def freeEnergy (μ θ : ℝ) {L : ℕ} [NeZero L] (t : ZMod L → ℝ) : ℝ :=
  μ / 2 * (∑ j, (t j - 1) ^ 2) - 2 * θ * (∑ i, Real.log (2 * Real.cosh (levels t i / (2 * θ))))

/-! ## Scalars -/
/-- Frequencies (2n+1) pi th. -/
noncomputable def om (θ : ℝ) (n : ℕ) : ℝ := (2 * n + 1) * π * θ
/-- Angle of a momentum. -/
noncomputable def ang {L : ℕ} (k : ZMod L) : ℝ := 2 * π * (k.val : ℝ) / L
/-- Eigenvalue of T(s)^2 at angle a. -/
noncomputable def xx (s a : ℝ) : ℝ := (2 * s * cos a) ^ 2
/-- g'(x) = tanh(sqrt x / 2th) / (2 sqrt x), as a frequency sum. -/
noncomputable def S1 (θ s a : ℝ) : ℝ := 2 * θ * ∑' n, 1 / (xx s a + om θ n ^ 2)
/-- Minus the divided difference of g'. -/
noncomputable def G2 (θ s a b : ℝ) : ℝ := 2 * θ * ∑' n, 1 / ((xx s a + om θ n ^ 2) * (xx s b + om θ n ^ 2))
noncomputable def al (θ s : ℝ) (L : ℕ) [NeZero L] : ℝ := (1 / L) * ∑ k : ZMod L, S1 θ s (ang k)
noncomputable def be (θ s : ℝ) (L : ℕ) [NeZero L] : ℝ := (1 / L) * ∑ k : ZMod L, cos (2 * ang k) * S1 θ s (ang k)
/-- s is the uniform stationary point. -/
def IsRay (μ θ : ℝ) (L : ℕ) [NeZero L] (s : ℝ) : Prop := 1 ≤ s ∧ μ * (s - 1) = 4 * s * (al θ s L + be θ s L)
/-- Convex part of the second variation. -/
noncomputable def jsym (μ θ s : ℝ) (L : ℕ) [NeZero L] (q : ℝ) : ℝ := μ - 4 * al θ s L - 4 * be θ s L * cos q
/-- eps = - jsym(pi)/2. -/
noncomputable def eps (μ θ s : ℝ) (L : ℕ) [NeZero L] : ℝ := -(μ - 4 * al θ s L + 4 * be θ s L) / 2
/-- Nonnegative part of the second variation. -/
noncomputable def Psym (θ s : ℝ) (L : ℕ) [NeZero L] (q : ℝ) : ℝ :=
  (1 / L) * ∑ k : ZMod L, G2 θ s (ang k + q) (ang k) * (4 * s ^ 2 * (cos (ang k + q) + cos (ang k)) ^ 2) *
    (2 + 2 * cos (2 * ang k + q))
/-- Second variation of the free energy at the uniform ring in the direction of wave number q. -/
noncomputable def Hsym (μ θ s : ℝ) (L : ℕ) [NeZero L] (q : ℝ) : ℝ := jsym μ θ s L q + Psym θ s L q

/-! ## Fourier side -/
/-- Character exp(2 pi i k / L). -/
noncomputable def ch {L : ℕ} [NeZero L] (k : ZMod L) : ℂ := ZMod.stdAddChar k
noncomputable def hat {L : ℕ} [NeZero L] (v : ZMod L → ℝ) (q : ZMod L) : ℂ := ∑ j, (v j : ℂ) * ch (-(j * q))
/-- The ring matrix in the Fourier basis. -/
noncomputable def That {L : ℕ} [NeZero L] (v : ZMod L → ℝ) : Matrix (ZMod L) (ZMod L) ℂ :=
  Matrix.of fun k l => (1 / (L : ℂ)) * hat v (k - l) * (ch l + ch (-k))
/-- T(s+v)^2 - T(s)^2 in the Fourier basis: linear plus quadratic part. -/
noncomputable def Wlin {L : ℕ} [NeZero L] (s : ℝ) (v : ZMod L → ℝ) : Matrix (ZMod L) (ZMod L) ℂ :=
  Matrix.of fun k l => ((2 * s * (cos (ang k) + cos (ang l)) : ℝ) : ℂ) * That v k l
noncomputable def What {L : ℕ} [NeZero L] (s : ℝ) (v : ZMod L → ℝ) : Matrix (ZMod L) (ZMod L) ℂ :=
  Wlin s v + That v * That v
/-- Squared Frobenius norm. -/
noncomputable def fro {ι : Type} [Fintype ι] (W : Matrix ι ι ℂ) : ℝ := ∑ k, ∑ l, ‖W k l‖ ^ 2
/-- Trilinear trace  tr(D^-1 A D^-1 B D^-1 C). -/
noncomputable def tri {ι : Type} [Fintype ι] (D : ι → ℝ) (A B C : Matrix ι ι ℂ) : ℂ :=
  ∑ k, ∑ l, ∑ m, A k l * B l m * C m k / ((D k : ℂ) * D l * D m)
noncomputable def DD (θ s : ℝ) (L : ℕ) (n : ℕ) (k : ZMod L) : ℝ := xx s (ang k) + om θ n ^ 2
/-- Quadratic part J(v) = (1/2L) sum_q jsym(q) |v^(q)|^2, in real space. -/
noncomputable def Jq (μ θ s : ℝ) {L : ℕ} [NeZero L] (v : ZMod L → ℝ) : ℝ :=
  (μ / s) / 2 * ∑ i, ((v i + v (i + 1)) / 2) ^ 2 - eps μ θ s L * ∑ i, ((v i - v (i + 1)) / 2) ^ 2
noncomputable def Q2 (θ s : ℝ) {L : ℕ} [NeZero L] (W : Matrix (ZMod L) (ZMod L) ℂ) : ℝ :=
  1 / 2 * ∑ k, ∑ l, G2 θ s (ang k) (ang l) * ‖W k l‖ ^ 2
noncomputable def E3 (θ s : ℝ) {L : ℕ} [NeZero L] (A B C : Matrix (ZMod L) (ZMod L) ℂ) : ℝ :=
  2 * θ / 3 * ∑' n, (tri (DD θ s L n) A B C).re

/-! ## Interfaces -/
/-- I1. Free-energy differences as frequency sums of log-determinants. -/
def TraceFormula : Prop := ∀ (μ θ : ℝ), 0 < θ → ∀ (L : ℕ) [NeZero L] (t t' : ZMod L → ℝ),
  Summable (fun n : ℕ => Real.log ((ringMatrix t * ringMatrix t + (om θ n ^ 2) • (1 : Matrix _ _ ℝ)).det) -
      Real.log ((ringMatrix t' * ringMatrix t' + (om θ n ^ 2) • (1 : Matrix _ _ ℝ)).det)) ∧
  freeEnergy μ θ t - freeEnergy μ θ t' = μ / 2 * (∑ j, (t j - 1) ^ 2 - ∑ j, (t' j - 1) ^ 2) -
    2 * θ * ∑' n : ℕ, (Real.log ((ringMatrix t * ringMatrix t + (om θ n ^ 2) • (1 : Matrix _ _ ℝ)).det) -
      Real.log ((ringMatrix t' * ringMatrix t' + (om θ n ^ 2) • (1 : Matrix _ _ ℝ)).det))

/-- I2. Third-order upper bound for log det. -/
def LogDetUp : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : ι → ℝ) (W : Matrix ι ι ℂ),
  (∀ k, 0 < D k) → W.IsHermitian → (Matrix.diagonal (fun k => (D k : ℂ)) + W).PosDef →
  Real.log ((Matrix.diagonal (fun k => (D k : ℂ)) + W).det.re) ≤
    ∑ k, Real.log (D k) + ∑ k, (W k k).re / D k - 1 / 2 * ∑ k, ∑ l, ‖W k l‖ ^ 2 / (D k * D l) + 1 / 3 * (tri D W W W).re

/-- I3. Coercive upper bound for log det. -/
def LogDetCoer : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : ι → ℝ) (W : Matrix ι ι ℂ) (a M : ℝ),
  0 < a → (∀ k, a ≤ D k) → (∀ k, D k ≤ M) → a ≤ M → W.IsHermitian → (Matrix.diagonal (fun k => (D k : ℂ)) + W).PosDef →
  ((M : ℂ) • (1 : Matrix ι ι ℂ) - (Matrix.diagonal (fun k => (D k : ℂ)) + W)).PosSemidef →
  Real.log ((Matrix.diagonal (fun k => (D k : ℂ)) + W).det.re) ≤
    ∑ k, Real.log (D k) + ∑ k, (W k k).re / D k - a / (2 * M ^ 3) * fro W

/-- I4. Lower bound for log det for small W. -/
def LogDetLow : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : ι → ℝ) (W : Matrix ι ι ℂ) (a : ℝ),
  0 < a → (∀ k, a ≤ D k) → W.IsHermitian → fro W ≤ a ^ 2 / 4 →
  ∑ k, Real.log (D k) + ∑ k, (W k k).re / D k - 1 / 2 * ∑ k, ∑ l, ‖W k l‖ ^ 2 / (D k * D l) - (√(fro W) / a) ^ 3 ≤
    Real.log ((Matrix.diagonal (fun k => (D k : ℂ)) + W).det.re)

/-- I5. The Fourier transform diagonalises the uniform ring. -/
def Diagonalise : Prop := ∀ (L : ℕ) [NeZero L] (s c : ℝ) (v : ZMod L → ℝ), 3 ≤ L → 0 < c →
  (What s v).IsHermitian ∧
  (Matrix.diagonal (fun k : ZMod L => ((xx s (ang k) + c : ℝ) : ℂ)) + What s v).PosDef ∧
  (Matrix.diagonal (fun k : ZMod L => ((xx s (ang k) + c : ℝ) : ℂ)) + What s v).det.re =
    (ringMatrix (fun j => s + v j) * ringMatrix (fun j => s + v j) + c • (1 : Matrix _ _ ℝ)).det ∧
  (∀ M : ℝ, (∀ j, |s + v j| ≤ M) →
    (((4 * M ^ 2 + c : ℝ) : ℂ) • (1 : Matrix (ZMod L) (ZMod L) ℂ) -
      (Matrix.diagonal (fun k : ZMod L => ((xx s (ang k) + c : ℝ) : ℂ)) + What s v)).PosSemidef)

/-- I6. Lower bound for the free energy near the uniform ring. -/
def LowerBound : Prop := ∀ (μ θ s : ℝ) (L : ℕ) [NeZero L] (v : ZMod L → ℝ), 0 < μ → 0 < θ → 5 ≤ L → IsRay μ θ L s →
  Jq μ θ s v + Q2 θ s (What s v) - E3 θ s (What s v) (What s v) (What s v) ≤
    freeEnergy μ θ (fun j => s + v j) - freeEnergy μ θ (fun _ : ZMod L => s)

/-- I7. Coercive lower bound, valid far from the uniform ring. -/
def Coercive : Prop := ∀ (μ θ s M : ℝ) (L : ℕ) [NeZero L] (v : ZMod L → ℝ), 0 < μ → 0 < θ → 5 ≤ L → IsRay μ θ L s →
  s ≤ M → (∀ j, |s + v j| ≤ M) →
  Jq μ θ s v + 2 * θ * (om θ 0 ^ 2 / (2 * (4 * M ^ 2 + om θ 0 ^ 2) ^ 3)) * fro (What s v) ≤
    freeEnergy μ θ (fun j => s + v j) - freeEnergy μ θ (fun _ : ZMod L => s)

/-- I8. A negative second variation destroys minimality. -/
def Unstable : Prop := ∀ (μ θ s : ℝ) (L : ℕ) [NeZero L] (m : ZMod L), 0 < μ → 0 < θ → 5 ≤ L → IsRay μ θ L s →
  m ≠ 0 → Hsym μ θ s L (ang m) < 0 →
  ∃ t : ZMod L → ℝ, (∀ j, 0 ≤ t j) ∧ freeEnergy μ θ t < freeEnergy μ θ (fun _ : ZMod L => s)

/-- I9. The uniform stationary point exists, is unique and is the strict minimum on the uniform ray. -/
def Ray : Prop := ∀ (μ θ : ℝ) (L : ℕ) [NeZero L], 0 < μ → 0 < θ → 3 ≤ L →
  ∃ s, IsRay μ θ L s ∧ s ≤ 1 + 2 / μ ∧ (∀ s', IsRay μ θ L s' → s' = s) ∧
    ∀ y, 0 ≤ y → y ≠ s → freeEnergy μ θ (fun _ : ZMod L => s) < freeEnergy μ θ (fun _ : ZMod L => y)

/-- I10. One change of stability, and the shape of the second variation just above it. -/
def Crit : Prop := ∀ μ : ℝ, 0 < μ → ∃ θa θb c C ζ : ℝ, 0 < θa ∧ θa ≤ θb ∧ 0 < c ∧ 0 < C ∧ 0 < ζ ∧ ζ < 1 ∧
  ∃ L₀ : ℕ, 5 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → Odd L → ∃ θc : ℝ, 0 < θc ∧
    (∀ θ s, 0 < θ → θ < θc → IsRay μ θ L s → Hsym μ θ s L (π - π / L) < 0) ∧
    (∀ θ s, θc ≤ θ → IsRay μ θ L s → eps μ θ s L ≤ 0 ∨
      (θa ≤ θ ∧ θ ≤ θb ∧ 0 < eps μ θ s L ∧ eps μ θ s L ≤ C / (L : ℝ) ^ 2 ∧
        ∀ x : ℝ, π / L ≤ x → x ≤ ζ → c * (x ^ 2 - (π / L) ^ 2) ≤ Hsym μ θ s L (π - x)))

/-- I11. The window estimate. -/
def Window : Prop := ∀ (μ θa θb c C ζ : ℝ), 0 < μ → 0 < θa → θa ≤ θb → 0 < c → 0 < C → 0 < ζ → ζ < 1 →
  ∃ L₀ : ℕ, 5 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → Odd L → ∀ θ s, θa ≤ θ → θ ≤ θb → IsRay μ θ L s → s ≤ 1 + 2 / μ →
    0 < eps μ θ s L → eps μ θ s L ≤ C / (L : ℝ) ^ 2 →
    (∀ x : ℝ, π / L ≤ x → x ≤ ζ → c * (x ^ 2 - (π / L) ^ 2) ≤ Hsym μ θ s L (π - x)) →
    ∀ v : ZMod L → ℝ, v ≠ 0 → freeEnergy μ θ (fun _ : ZMod L => s) < freeEnergy μ θ (fun j => s + v j)

end Odd
end

section
namespace Odd.OddTanh
open Odd Real Finset Filter
open scoped Topology

theorem om_pos {θ : ℝ} (hθ : 0 < θ) (n : ℕ) : 0 < om θ n := by
  unfold om; positivity

theorem sinh_prod (w : ℝ) :
    Tendsto (fun n : ℕ => π * w * ∏ j ∈ range n, (1 + w ^ 2 / ((j : ℝ) + 1) ^ 2)) atTop (𝓝 (sinh (π * w))) := by
  have h := Complex.tendsto_euler_sin_prod ((w : ℂ) * Complex.I)
  have e1 : Complex.sin (π * ((w : ℂ) * Complex.I)) = ((sinh (π * w) : ℝ) : ℂ) * Complex.I := by
    rw [← mul_assoc, Complex.sin_mul_I]; push_cast; ring
  have e2 : (fun n : ℕ => (π : ℂ) * ((w : ℂ) * Complex.I) * ∏ j ∈ range n, (1 - ((w : ℂ) * Complex.I) ^ 2 / ((j : ℂ) + 1) ^ 2))
      = fun n : ℕ => ((π * w * ∏ j ∈ range n, (1 + w ^ 2 / ((j : ℝ) + 1) ^ 2) : ℝ) : ℂ) * Complex.I := by
    funext n
    have : ∀ j : ℕ, (1 - ((w : ℂ) * Complex.I) ^ 2 / ((j : ℂ) + 1) ^ 2) = ((1 + w ^ 2 / ((j : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
      intro j
      rw [mul_pow, Complex.I_sq]; push_cast; ring
    simp only [this]
    push_cast; ring
  rw [e1, e2] at h
  have h' := (Complex.continuous_im.tendsto _).comp h
  simpa [Function.comp_def, Complex.mul_im, -Complex.ofReal_sinh, -Complex.ofReal_prod] using h'

theorem prod_split (w : ℝ) (n : ℕ) :
    ∏ j ∈ range (2 * n), (1 + w ^ 2 / ((j : ℝ) + 1) ^ 2) =
      (∏ m ∈ range n, (1 + w ^ 2 / (2 * (m : ℝ) + 1) ^ 2)) *
      ∏ m ∈ range n, (1 + (w / 2) ^ 2 / ((m : ℝ) + 1) ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (w / 2) ^ 2 / ((n : ℝ) + 1) ^ 2 = w ^ 2 / (2 * (n : ℝ) + 1 + 1) ^ 2 := by
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      have : 2 * (n : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, prod_range_succ, prod_range_succ, ih,
      prod_range_succ (fun m : ℕ => 1 + w ^ 2 / (2 * (m : ℝ) + 1) ^ 2),
      prod_range_succ (fun m : ℕ => 1 + (w / 2) ^ 2 / ((m : ℝ) + 1) ^ 2), e]
    push_cast
    ring

theorem cosh_prod (z : ℝ) :
    Tendsto (fun n : ℕ => ∏ m ∈ range n, (1 + (2 * z / π) ^ 2 / (2 * (m : ℝ) + 1) ^ 2)) atTop (𝓝 (cosh z)) := by
  by_cases hz : z = 0
  · subst hz; simp
  set w := 2 * z / π with hw
  have hw0 : w ≠ 0 := by
    rw [hw]; exact div_ne_zero (mul_ne_zero two_ne_zero hz) pi_ne_zero
  have h1 := (sinh_prod w).comp (tendsto_id.const_mul_atTop' (show 0 < 2 by norm_num))
  have h2 := sinh_prod (w / 2)
  have e1 : π * w = 2 * z := by rw [hw]; field_simp
  have e2 : π * (w / 2) = z := by rw [hw]; field_simp
  rw [e1] at h1
  rw [e2] at h2
  have hs : sinh z ≠ 0 := by simpa [sinh_eq_zero] using hz
  have h3 := (h1.div h2 hs).div_const 2
  have e3 : sinh (2 * z) / sinh z / 2 = cosh z := by
    rw [sinh_two_mul]; field_simp
  rw [e3] at h3
  refine h3.congr fun n => ?_
  have hp : ∏ m ∈ range n, (1 + (w / 2) ^ 2 / ((m : ℝ) + 1) ^ 2) ≠ 0 :=
    (prod_pos fun m _ => by positivity).ne'
  simp only [Function.comp_def, Pi.div_apply, id, prod_split]
  field_simp

theorem summable_odd_sq : Summable (fun n : ℕ => 1 / (2 * (n : ℝ) + 1) ^ 2) := by
  have h : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (summable_nat_add_iff 1).2 (summable_one_div_nat_pow.2 (show 1 < 2 by norm_num))
    simpa using this
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h
  apply one_div_le_one_div_of_le (by positivity)
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  gcongr
  linarith

theorem summable_inv_om_sq {θ : ℝ} (hθ : 0 < θ) : Summable (fun n : ℕ => 1 / om θ n ^ 2) := by
  refine (summable_odd_sq.mul_left (1 / (π * θ) ^ 2)).congr fun n => ?_
  unfold om
  have : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have := pi_ne_zero
  have := hθ.ne'
  field_simp

theorem summable_log {θ : ℝ} (hθ : 0 < θ) (y : ℝ) :
    Summable (fun n : ℕ => log (1 + y ^ 2 / om θ n ^ 2)) := by
  refine Summable.of_nonneg_of_le (fun n => log_nonneg ?_) (fun n => ?_)
    ((summable_inv_om_sq hθ).mul_left (y ^ 2))
  · have : 0 ≤ y ^ 2 / om θ n ^ 2 := by positivity
    linarith
  · have h0 : 0 ≤ y ^ 2 / om θ n ^ 2 := by positivity
    have := log_le_sub_one_of_pos (show 0 < 1 + y ^ 2 / om θ n ^ 2 by linarith)
    rw [mul_one_div]; linarith

/-- The cosh product as a sum of logarithms. -/
theorem hasSum_log_cosh {θ : ℝ} (hθ : 0 < θ) (y : ℝ) :
    HasSum (fun n : ℕ => log (1 + y ^ 2 / om θ n ^ 2)) (log (cosh (y / (2 * θ)))) := by
  have hs := summable_log hθ y
  have h1 := hs.hasSum.tendsto_sum_nat
  have h2 := (cosh_prod (y / (2 * θ))).log (cosh_pos _).ne'
  have e : (fun n : ℕ => log (∏ m ∈ range n, (1 + (2 * (y / (2 * θ)) / π) ^ 2 / (2 * (m : ℝ) + 1) ^ 2)))
      = fun n : ℕ => ∑ m ∈ range n, log (1 + y ^ 2 / om θ m ^ 2) := by
    funext n
    rw [log_prod (fun m _ => by positivity)]
    refine sum_congr rfl fun m _ => ?_
    congr 2
    unfold om
    have : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    have := pi_ne_zero
    have := hθ.ne'
    field_simp
  rw [e] at h2
  rw [← tendsto_nhds_unique h1 h2]
  exact hs.hasSum

theorem summable_S1 {θ : ℝ} (hθ : 0 < θ) (s a : ℝ) :
    Summable (fun n : ℕ => 1 / (xx s a + om θ n ^ 2)) := by
  have hx : 0 ≤ xx s a := sq_nonneg _
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (summable_inv_om_sq hθ)
  · have := om_pos hθ n; positivity
  · have := om_pos hθ n
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem summable_G2 {θ : ℝ} (hθ : 0 < θ) (s a b : ℝ) :
    Summable (fun n : ℕ => 1 / ((xx s a + om θ n ^ 2) * (xx s b + om θ n ^ 2))) := by
  have hx : 0 ≤ xx s a := sq_nonneg _
  have hy : 0 ≤ xx s b := sq_nonneg _
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((summable_inv_om_sq hθ).mul_left (1 / om θ 0 ^ 2))
  · have := om_pos hθ n; positivity
  · have := om_pos hθ n
    have h0 := om_pos hθ 0
    have hmono : om θ 0 ≤ om θ n := by
      unfold om
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      gcongr
      simp
    rw [one_div_mul_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul (le_trans (pow_le_pow_left₀ h0.le hmono 2) (le_add_of_nonneg_left hx))
      (le_add_of_nonneg_left hy) (by positivity) (by positivity)

theorem tsum_tanh {θ : ℝ} (hθ : 0 < θ) (y : ℝ) :
    ∑' n : ℕ, 2 * y / (y ^ 2 + om θ n ^ 2) = tanh (y / (2 * θ)) / (2 * θ) := by
  set R := |y| + 1 with hR
  have hy : y ∈ Set.Ioo (-R) R := by
    constructor
    · have := neg_abs_le y; linarith
    · have := le_abs_self y; linarith
  have hd : ∀ (n : ℕ) (z : ℝ), HasDerivAt (fun z => log (1 + z ^ 2 / om θ n ^ 2))
      (2 * z / (z ^ 2 + om θ n ^ 2)) z := by
    intro n z
    have ho := om_pos hθ n
    have h1 : 0 < 1 + z ^ 2 / om θ n ^ 2 := by positivity
    have h := (((hasDerivAt_pow 2 z).div_const (om θ n ^ 2)).const_add 1).log h1.ne'
    refine h.congr_deriv ?_
    have : z ^ 2 + om θ n ^ 2 ≠ 0 := by positivity
    have : om θ n ^ 2 + z ^ 2 ≠ 0 := by positivity
    have := ho.ne'
    field_simp
    push_cast
    ring
  have h := hasDerivAt_tsum_of_isPreconnected (u := fun n => 2 * R * (1 / om θ n ^ 2))
    (g := fun n z => log (1 + z ^ 2 / om θ n ^ 2))
    (g' := fun n z => 2 * z / (z ^ 2 + om θ n ^ 2)) (t := Set.Ioo (-R) R) (y₀ := y) (y := y)
    ((summable_inv_om_sq hθ).mul_left _) isOpen_Ioo isPreconnected_Ioo (fun n z _ => hd n z)
    (fun n z hz => by
      have ho := om_pos hθ n
      have hz' : |z| ≤ R := (abs_lt.2 hz).le
      have h2 : 0 < z ^ 2 + om θ n ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos h2, abs_mul, abs_two, mul_one_div]
      exact div_le_div₀ (by positivity) (by linarith) (by positivity)
        (le_add_of_nonneg_left (sq_nonneg z)))
    hy (summable_log hθ y) hy
  have e : (fun z => ∑' n : ℕ, log (1 + z ^ 2 / om θ n ^ 2)) = fun z => log (cosh (z / (2 * θ))) :=
    funext fun z => (hasSum_log_cosh hθ z).tsum_eq
  rw [e] at h
  have h' := (((hasDerivAt_id y).div_const (2 * θ)).cosh).log (cosh_pos _).ne'
  have := h.unique h'
  rw [this, tanh_eq_sinh_div_cosh]
  simp only [id]
  ring

theorem tsum_odd_sq : ∑' n : ℕ, 1 / (2 * (n : ℝ) + 1) ^ 2 = π ^ 2 / 8 := by
  have hz : HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (π ^ 2 / 6) := hasSum_zeta_two
  have he : HasSum (fun n : ℕ => 1 / (((2 * n : ℕ)) : ℝ) ^ 2) (π ^ 2 / 6 / 4) := by
    refine (hz.div_const 4).congr_fun fun n => ?_
    push_cast; ring
  have ho : HasSum (fun n : ℕ => 1 / (((2 * n + 1 : ℕ)) : ℝ) ^ 2) (∑' n : ℕ, 1 / (2 * (n : ℝ) + 1) ^ 2) := by
    refine summable_odd_sq.hasSum.congr_fun fun n => ?_
    push_cast; ring
  have h := (HasSum.even_add_odd (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) he ho).unique hz
  linarith

theorem S1_eq (θ s a : ℝ) (hθ : 0 < θ) : S1 θ s a = if 2 * s * Real.cos a = 0 then 1 / (4 * θ)
    else Real.tanh (2 * s * Real.cos a / (2 * θ)) / (2 * (2 * s * Real.cos a)) := by
  unfold S1 xx
  split_ifs with h
  · rw [h]
    have : ∀ n : ℕ, 1 / ((0 : ℝ) ^ 2 + om θ n ^ 2) = 1 / (π * θ) ^ 2 * (1 / (2 * (n : ℝ) + 1) ^ 2) := by
      intro n
      unfold om
      rw [one_div_mul_one_div]; ring
    rw [tsum_congr this, tsum_mul_left, tsum_odd_sq]
    have := pi_ne_zero
    have := hθ.ne'
    field_simp
    ring
  · set y := 2 * s * cos a with hy
    have h1 := tsum_tanh hθ y
    have e : ∀ n : ℕ, 2 * y / (y ^ 2 + om θ n ^ 2) = 2 * y * (1 / (y ^ 2 + om θ n ^ 2)) :=
      fun n => by ring
    rw [tsum_congr e, tsum_mul_left] at h1
    have := hθ.ne'
    rw [eq_div_iff (mul_ne_zero two_ne_zero h)]
    have : tanh (y / (2 * θ)) = 2 * θ * (2 * y * ∑' n : ℕ, 1 / (y ^ 2 + om θ n ^ 2)) := by
      rw [h1]; field_simp
    rw [this]; ring

end Odd.OddTanh
end

section
namespace Odd.OddLogDet
open Odd Real Finset Matrix
open scoped ComplexOrder

lemma scalar_up {x : ℝ} (hx : -1 < x) : log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  set f : ℝ → ℝ := fun y => y - y ^ 2 / 2 + y ^ 3 / 3 - log (1 + y) with hf
  have hd : ∀ y : ℝ, -1 < y → HasDerivAt f (y ^ 3 / (1 + y)) y := by
    intro y hy
    have h1 : (1 + y) ≠ 0 := by linarith
    have := (((hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).div_const 2)).add
      ((hasDerivAt_pow 3 y).div_const 3)).sub (((hasDerivAt_id y).const_add 1).log h1)
    refine this.congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have h0 : f 0 = 0 := by simp [hf]
  have key : f 0 ≤ f x := by
    rcases le_total 0 x with h | h
    · have : MonotoneOn f (Set.Ici 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => y ^ 3 / (1 + y)) (convex_Ici 0)
          (fun y hy => (hd y (by have : (0:ℝ) ≤ y := hy; linarith)).continuousAt.continuousWithinAt)
          (fun y hy => ?_) (fun y hy => ?_)
        · rw [interior_Ici] at hy
          have : (0:ℝ) < y := hy
          exact (hd y (by linarith)).hasDerivWithinAt
        · rw [interior_Ici] at hy
          have : (0:ℝ) < y := hy
          exact div_nonneg (by positivity) (by linarith)
      exact this Set.self_mem_Ici h h
    · have : AntitoneOn f (Set.Icc x 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y => y ^ 3 / (1 + y)) (convex_Icc x 0)
          (fun y hy => (hd y (lt_of_lt_of_le hx hy.1)).continuousAt.continuousWithinAt)
          (fun y hy => ?_) (fun y hy => ?_)
        · rw [interior_Icc] at hy
          exact (hd y (lt_trans hx hy.1)).hasDerivWithinAt
        · rw [interior_Icc] at hy
          have h1 : 0 < 1 + y := by linarith [hy.1]
          have h2 : y ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hy.2.le
          exact div_nonpos_of_nonpos_of_nonneg h2 h1.le
      exact this ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
  rw [h0] at key
  simp only [hf] at key
  linarith

lemma scalar_coer {x r : ℝ} (hx : -1 < x) (hr : 1 ≤ r) (hxr : 1 + x ≤ r) :
    log (1 + x) ≤ x - x ^ 2 / (2 * r) := by
  set f : ℝ → ℝ := fun y => y - y ^ 2 / (2 * r) - log (1 + y) with hf
  have hr0 : 0 < r := by linarith
  have hd : ∀ y : ℝ, -1 < y → HasDerivAt f (y * (r - 1 - y) / (r * (1 + y))) y := by
    intro y hy
    have h1 : (1 + y) ≠ 0 := by linarith
    have := ((hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).div_const (2 * r))).sub
      (((hasDerivAt_id y).const_add 1).log h1)
    refine this.congr_deriv ?_
    simp only [id_eq]
    have := hr0.ne'
    field_simp
    ring
  have h0 : f 0 = 0 := by simp [hf]
  have key : f 0 ≤ f x := by
    rcases le_total 0 x with h | h
    · have : MonotoneOn f (Set.Icc 0 x) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => y * (r - 1 - y) / (r * (1 + y)))
          (convex_Icc 0 x)
          (fun y hy => (hd y (by linarith [hy.1])).continuousAt.continuousWithinAt)
          (fun y hy => ?_) (fun y hy => ?_)
        · rw [interior_Icc] at hy
          exact (hd y (by linarith [hy.1])).hasDerivWithinAt
        · rw [interior_Icc] at hy
          exact div_nonneg (mul_nonneg hy.1.le (by linarith [hy.2]))
            (mul_nonneg hr0.le (by linarith [hy.1]))
      exact this ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    · have : AntitoneOn f (Set.Icc x 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y => y * (r - 1 - y) / (r * (1 + y)))
          (convex_Icc x 0)
          (fun y hy => (hd y (lt_of_lt_of_le hx hy.1)).continuousAt.continuousWithinAt)
          (fun y hy => ?_) (fun y hy => ?_)
        · rw [interior_Icc] at hy
          exact (hd y (lt_trans hx hy.1)).hasDerivWithinAt
        · rw [interior_Icc] at hy
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg hy.2.le (by linarith [hy.2]))
            (mul_nonneg hr0.le (by linarith [hy.1]))
      exact this ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
  rw [h0] at key
  simp only [hf] at key
  linarith

lemma scalar_low {x : ℝ} (hx : |x| ≤ 1 / 2) : x - x ^ 2 / 2 - |x| ^ 3 ≤ log (1 + x) := by
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  rcases le_total 0 x with h | h
  · set f : ℝ → ℝ := fun y => log (1 + y) - y + y ^ 2 / 2 with hf
    have hd : ∀ y : ℝ, -1 < y → HasDerivAt f (y ^ 2 / (1 + y)) y := by
      intro y hy
      have h1 : (1 + y) ≠ 0 := by linarith
      have := ((((hasDerivAt_id y).const_add 1).log h1).sub (hasDerivAt_id y)).add
        ((hasDerivAt_pow 2 y).div_const 2)
      refine this.congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    have : MonotoneOn f (Set.Icc 0 x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => y ^ 2 / (1 + y)) (convex_Icc 0 x)
        (fun y hy => (hd y (by linarith [hy.1])).continuousAt.continuousWithinAt)
        (fun y hy => ?_) (fun y hy => ?_)
      · rw [interior_Icc] at hy
        exact (hd y (by linarith [hy.1])).hasDerivWithinAt
      · rw [interior_Icc] at hy
        exact div_nonneg (sq_nonneg y) (by linarith [hy.1])
    have key := this ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    have h3 : 0 ≤ |x| ^ 3 := by positivity
    simp only [hf, add_zero, log_one] at key
    linarith
  · set f : ℝ → ℝ := fun y => log (1 + y) - y + y ^ 2 / 2 - y ^ 3 with hf
    have hd : ∀ y : ℝ, -1 < y → HasDerivAt f (y ^ 2 / (1 + y) - 3 * y ^ 2) y := by
      intro y hy
      have h1 : (1 + y) ≠ 0 := by linarith
      have := (((((hasDerivAt_id y).const_add 1).log h1).sub (hasDerivAt_id y)).add
        ((hasDerivAt_pow 2 y).div_const 2)).sub (hasDerivAt_pow 3 y)
      refine this.congr_deriv ?_
      simp only [id_eq]
      field_simp
      ring
    have : AntitoneOn f (Set.Icc x 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y => y ^ 2 / (1 + y) - 3 * y ^ 2)
        (convex_Icc x 0)
        (fun y hy => (hd y (by linarith [hy.1])).continuousAt.continuousWithinAt)
        (fun y hy => ?_) (fun y hy => ?_)
      · rw [interior_Icc] at hy
        exact (hd y (by linarith [hy.1])).hasDerivWithinAt
      · rw [interior_Icc] at hy
        have h1 : 0 < 1 + y := by linarith [hy.1]
        have h2 : y ^ 2 / (1 + y) ≤ 3 * y ^ 2 := by
          rw [div_le_iff₀ h1]
          have : 0 ≤ y ^ 2 * (3 * (1 + y) - 1) :=
            mul_nonneg (sq_nonneg y) (by linarith [hy.1])
          linarith
        linarith
    have key := this ⟨le_rfl, h⟩ ⟨h, le_rfl⟩ h
    have h3 : |x| ^ 3 = -x ^ 3 := by rw [abs_of_nonpos h]; ring
    simp only [hf, add_zero, log_one] at key
    norm_num at key
    linarith

section Mat
variable {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def sc (D : ι → ℝ) (k : ι) : ℂ := (((√(D k))⁻¹ : ℝ) : ℂ)

noncomputable def KK (D : ι → ℝ) (W : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  diagonal (sc D) * W * diagonal (sc D)

lemma KK_apply (D : ι → ℝ) (W : Matrix ι ι ℂ) (k l : ι) :
    KK D W k l = sc D k * W k l * sc D l := by
  simp [KK, mul_diagonal, diagonal_mul]

lemma sc_star (D : ι → ℝ) : (diagonal (sc D))ᴴ = diagonal (sc D) := by
  rw [diagonal_conjTranspose]
  congr 1
  funext k
  simp [sc]

lemma sc_sq (D : ι → ℝ) (hD : ∀ k, 0 < D k) (k : ι) : sc D k * sc D k = ((D k : ℂ))⁻¹ := by
  unfold sc
  rw [← Complex.ofReal_mul, ← mul_inv, mul_self_sqrt (hD k).le, Complex.ofReal_inv]

lemma KK_herm (D : ι → ℝ) (W : Matrix ι ι ℂ) (hW : W.IsHermitian) : (KK D W).IsHermitian := by
  have h := isHermitian_conjTranspose_mul_mul (diagonal (sc D)) hW
  rwa [sc_star] at h

lemma scDsc (D : ι → ℝ) (hD : ∀ k, 0 < D k) (W : Matrix ι ι ℂ) :
    diagonal (sc D) * (diagonal (fun k => (D k : ℂ)) + W) * diagonal (sc D) = 1 + KK D W := by
  rw [Matrix.mul_add, Matrix.add_mul, KK, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  rw [← diagonal_one]
  congr 1
  funext k
  have h : (D k : ℂ) ≠ 0 := by exact_mod_cast (hD k).ne'
  rw [mul_right_comm, sc_sq D hD, inv_mul_cancel₀ h]

variable (K : Matrix ι ι ℂ) (hK : K.IsHermitian)

noncomputable def UU : Matrix ι ι ℂ := (hK.eigenvectorUnitary : Matrix ι ι ℂ)

lemma UU_left : (UU K hK)ᴴ * UU K hK = 1 := by
  rw [← star_eq_conjTranspose]
  exact Unitary.coe_star_mul_self hK.eigenvectorUnitary

lemma UU_right : UU K hK * (UU K hK)ᴴ = 1 := by
  rw [← star_eq_conjTranspose]
  exact Unitary.coe_mul_star_self hK.eigenvectorUnitary

lemma spec : K = UU K hK * diagonal (fun i => (hK.eigenvalues i : ℂ)) * (UU K hK)ᴴ := by
  conv_lhs => rw [hK.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  rfl

lemma conj_spec : (UU K hK)ᴴ * K * UU K hK = diagonal (fun i => (hK.eigenvalues i : ℂ)) := by
  conv_lhs => arg 1; arg 2; rw [spec K hK]
  simp only [Matrix.mul_assoc, UU_left, Matrix.mul_one]
  rw [← Matrix.mul_assoc, UU_left, Matrix.one_mul]

lemma trace_pow_eig (n : ℕ) : (K ^ n).trace = ∑ i, (hK.eigenvalues i : ℂ) ^ n := by
  have h : ∀ m : ℕ, K ^ m = UU K hK * diagonal (fun i => (hK.eigenvalues i : ℂ)) ^ m * (UU K hK)ᴴ := by
    intro m
    induction m with
    | zero => simp [UU_right]
    | succ m ih =>
      rw [pow_succ, pow_succ, ih]
      conv_lhs => arg 2; rw [spec K hK]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (UU K hK)ᴴ (UU K hK), UU_left, Matrix.one_mul]
  rw [h n, trace_mul_cycle, UU_left, Matrix.one_mul, diagonal_pow, trace_diagonal]
  rfl

lemma det_one_add : (1 + K).det = ∏ i, (1 + (hK.eigenvalues i : ℂ)) := by
  have h : 1 + K = UU K hK * diagonal (fun i => 1 + (hK.eigenvalues i : ℂ)) * (UU K hK)ᴴ := by
    conv_lhs => rw [spec K hK]
    rw [← diagonal_add, diagonal_one, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, UU_right]
  rw [h, det_mul_right_comm, UU_right, Matrix.one_mul, det_diagonal]

lemma eig_gt (h : (1 + K).PosDef) (i : ι) : -1 < hK.eigenvalues i := by
  have hinj : Function.Injective (UU K hK).mulVec := by
    intro a b hab
    have := congrArg ((UU K hK)ᴴ.mulVec) hab
    simpa [mulVec_mulVec, UU_left] using this
  have h2 := h.conjTranspose_mul_mul_same hinj
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, UU_left, conj_spec, ← diagonal_one,
    diagonal_add, posDef_diagonal_iff] at h2
  have h3 : (0 : ℂ) < ((1 + hK.eigenvalues i : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_one]
    exact h2 i
  have := Complex.zero_lt_real.1 h3
  linarith

lemma eig_le (r : ℝ) (h : ((r : ℂ) • (1 : Matrix ι ι ℂ) - (1 + K)).PosSemidef) (i : ι) :
    1 + hK.eigenvalues i ≤ r := by
  have h2 := h.conjTranspose_mul_mul_same (UU K hK)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, UU_left,
    conj_spec, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, UU_left, smul_one_eq_diagonal,
    ← diagonal_one, diagonal_add, diagonal_sub, posSemidef_diagonal_iff] at h2
  have h3 : (0 : ℂ) ≤ ((r - (1 + hK.eigenvalues i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one]
    exact h2 i
  have := Complex.zero_le_real.1 h3
  linarith

end Mat

section Main
variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : ι → ℝ) (W : Matrix ι ι ℂ)

lemma sum_eig1 (hD : ∀ k, 0 < D k) (hK : (KK D W).IsHermitian) :
    ∑ i, hK.eigenvalues i = ∑ k, (W k k).re / D k := by
  have h := trace_pow_eig _ hK 1
  simp only [pow_one] at h
  have h2 : (KK D W).trace = ∑ k, W k k / (D k : ℂ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [diag_apply, KK_apply, mul_right_comm, sc_sq D hD, inv_mul_eq_div]
  have h3 := congrArg Complex.re (h.symm.trans h2)
  simpa only [Complex.re_sum, Complex.ofReal_re, Complex.div_ofReal_re] using h3

lemma sum_eig2 (hD : ∀ k, 0 < D k) (hW : W.IsHermitian) (hK : (KK D W).IsHermitian) :
    ∑ i, hK.eigenvalues i ^ 2 = ∑ k, ∑ l, ‖W k l‖ ^ 2 / (D k * D l) := by
  have h := trace_pow_eig _ hK 2
  have h2 : (KK D W ^ 2).trace = ((∑ k, ∑ l, ‖W k l‖ ^ 2 / (D k * D l) : ℝ) : ℂ) := by
    rw [pow_two]
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have hc : W l k = star (W k l) := (hW.apply l k).symm
    have hn : W k l * star (W k l) = ((‖W k l‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [KK_apply, KK_apply, Complex.ofReal_div, Complex.ofReal_mul, ← hn, hc, div_eq_mul_inv,
      mul_inv, ← sc_sq D hD k, ← sc_sq D hD l]
    ring
  have h3 := h.symm.trans h2
  exact_mod_cast h3

lemma sum_eig3 (hD : ∀ k, 0 < D k) (hK : (KK D W).IsHermitian) :
    ∑ i, hK.eigenvalues i ^ 3 = (tri D W W W).re := by
  have h := trace_pow_eig _ hK 3
  have h2 : (KK D W ^ 3).trace = tri D W W W := by
    rw [pow_succ, pow_two]
    unfold tri
    simp only [Matrix.trace, diag_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_apply (M := KK D W * KK D W)]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    rw [KK_apply, KK_apply, KK_apply, div_eq_mul_inv, mul_inv, mul_inv, ← sc_sq D hD k,
      ← sc_sq D hD l, ← sc_sq D hD m]
    ring
  have h3 := congrArg Complex.re (h.symm.trans h2)
  simpa only [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using h3

lemma log_det_eq (hD : ∀ k, 0 < D k) (hK : (KK D W).IsHermitian) (hx : ∀ i, -1 < hK.eigenvalues i) :
    log ((diagonal (fun k => (D k : ℂ)) + W).det.re) =
      ∑ k, log (D k) + ∑ i, log (1 + hK.eigenvalues i) := by
  have h := congrArg Matrix.det (scDsc D hD W)
  rw [det_mul, det_mul, det_one_add _ hK, det_diagonal] at h
  have hs : (∏ k, sc D k) * (∏ k, sc D k) = (∏ k, (D k : ℂ))⁻¹ := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun k _ => sc_sq D hD k
  rw [mul_right_comm, hs] at h
  have hP : (∏ k, (D k : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => by exact_mod_cast (hD k).ne'
  have h2 : (diagonal (fun k => (D k : ℂ)) + W).det =
      (((∏ k, D k) * ∏ i, (1 + hK.eigenvalues i) : ℝ) : ℂ) := by
    push_cast
    rw [← h, mul_inv_cancel_left₀ hP]
  have hx' : ∀ i, 1 + hK.eigenvalues i ≠ 0 := fun i => by
    have := hx i
    intro h0
    linarith
  rw [h2, Complex.ofReal_re, log_mul, log_prod, log_prod]
  · exact fun i _ => hx' i
  · exact fun k _ => (hD k).ne'
  · exact Finset.prod_ne_zero_iff.2 fun k _ => (hD k).ne'
  · exact Finset.prod_ne_zero_iff.2 fun i _ => hx' i

lemma posDef_one_add (hD : ∀ k, 0 < D k) (h : (diagonal (fun k => (D k : ℂ)) + W).PosDef) :
    (1 + KK D W).PosDef := by
  have hinj : Function.Injective (diagonal (sc D)).mulVec := by
    intro a b hab
    funext k
    have := congrFun hab k
    simp only [mulVec_diagonal] at this
    refine mul_left_cancel₀ ?_ this
    unfold sc
    exact_mod_cast inv_ne_zero (sqrt_pos.2 (hD k)).ne'
  have h2 := h.conjTranspose_mul_mul_same hinj
  rwa [sc_star, scDsc D hD] at h2

end Main

theorem logDetUp : LogDetUp := by
  intro ι _ _ D W hD hW hpd
  have hK := KK_herm D W hW
  have hx := eig_gt _ hK (posDef_one_add D W hD hpd)
  rw [log_det_eq D W hD hK hx, ← sum_eig1 D W hD hK, ← sum_eig2 D W hD hW hK,
    ← sum_eig3 D W hD hK]
  have := Finset.sum_le_sum (s := Finset.univ) fun i _ => scalar_up (hx i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div] at this
  linarith

theorem logDetCoer : LogDetCoer := by
  intro ι _ _ D W a M ha haD hDM haM hW hpd htop
  have hD : ∀ k, 0 < D k := fun k => lt_of_lt_of_le ha (haD k)
  have hM : 0 < M := lt_of_lt_of_le ha haM
  have hK := KK_herm D W hW
  have hx := eig_gt _ hK (posDef_one_add D W hD hpd)
  have hr : 1 ≤ M / a := (one_le_div ha).2 haM
  have hpsd : (((M / a : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (1 + KK D W)).PosSemidef := by
    have h1 := htop.conjTranspose_mul_mul_same (diagonal (sc D))
    rw [sc_star, Matrix.mul_sub, Matrix.sub_mul, scDsc D hD, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, diagonal_mul_diagonal] at h1
    have h2 : (diagonal (fun k => (((M / a - M / D k : ℝ)) : ℂ))).PosSemidef := by
      refine PosSemidef.diagonal fun k => ?_
      have : M / D k ≤ M / a := div_le_div_of_nonneg_left hM.le ha (haD k)
      exact Complex.zero_le_real.2 (by linarith)
    have h3 := h2.add h1
    have e : diagonal (fun k => (((M / a - M / D k : ℝ)) : ℂ)) +
        ((M : ℂ) • diagonal (fun k => sc D k * sc D k) - (1 + KK D W)) =
        ((M / a : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) - (1 + KK D W) := by
      rw [← add_sub_assoc]
      congr 1
      rw [smul_one_eq_diagonal, ← diagonal_smul, diagonal_add]
      congr 1
      funext k
      simp only [Pi.smul_apply, smul_eq_mul, sc_sq D hD]
      push_cast
      ring
    rwa [e] at h3
  have hle := eig_le _ hK (M / a) hpsd
  rw [log_det_eq D W hD hK hx, ← sum_eig1 D W hD hK]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => scalar_coer (hx i) hr (hle i)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div] at hsum
  have hfro : fro W / M ^ 2 ≤ ∑ i, hK.eigenvalues i ^ 2 := by
    rw [sum_eig2 D W hD hW hK]
    unfold fro
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun l _ => ?_
    refine div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (hD k) (hD l)) ?_
    rw [pow_two]
    exact mul_le_mul (hDM k) (hDM l) (hD l).le hM.le
  have key : a / (2 * M ^ 3) * fro W ≤ (∑ i, hK.eigenvalues i ^ 2) / (2 * (M / a)) := by
    have e : a / (2 * M ^ 3) * fro W = (fro W / M ^ 2) / (2 * (M / a)) := by
      have := ha.ne'
      have := hM.ne'
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right hfro (by positivity)
  linarith

theorem logDetLow : LogDetLow := by
  intro ι _ _ D W a ha haD hW hsmall
  have hD : ∀ k, 0 < D k := fun k => lt_of_lt_of_le ha (haD k)
  have hK := KK_herm D W hW
  have hQ : ∑ i, hK.eigenvalues i ^ 2 ≤ fro W / a ^ 2 := by
    rw [sum_eig2 D W hD hW hK]
    unfold fro
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun l _ => ?_
    refine div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos ha 2) ?_
    rw [pow_two]
    exact mul_le_mul (haD k) (haD l) ha.le (hD k).le
  have hfro : 0 ≤ fro W := by
    unfold fro
    positivity
  have hsq : √(∑ i, hK.eigenvalues i ^ 2) ≤ √(fro W) / a := by
    refine (sqrt_le_sqrt hQ).trans_eq ?_
    rw [sqrt_div hfro, sqrt_sq ha.le]
  have hhalf : √(fro W) / a ≤ 1 / 2 := by
    rw [div_le_iff₀ ha]
    refine (sqrt_le_sqrt hsmall).trans_eq ?_
    rw [show a ^ 2 / 4 = (a / 2) ^ 2 by ring, sqrt_sq (by positivity)]
    ring
  have habs : ∀ i, |hK.eigenvalues i| ≤ √(∑ i, hK.eigenvalues i ^ 2) := fun i => by
    rw [← sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (Finset.single_le_sum (f := fun i => hK.eigenvalues i ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have h12 : ∀ i, |hK.eigenvalues i| ≤ 1 / 2 := fun i => (habs i).trans (hsq.trans hhalf)
  have hx : ∀ i, -1 < hK.eigenvalues i := fun i => by
    have := (abs_le.1 (h12 i)).1
    linarith
  rw [log_det_eq D W hD hK hx, ← sum_eig1 D W hD hK, ← sum_eig2 D W hD hW hK]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => scalar_low (h12 i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div] at hsum
  have hcube : ∑ i, |hK.eigenvalues i| ^ 3 ≤ (√(fro W) / a) ^ 3 := by
    have h1 : ∑ i, |hK.eigenvalues i| ^ 3 ≤ (√(∑ i, hK.eigenvalues i ^ 2)) ^ 3 := by
      have h2 : ∀ i, |hK.eigenvalues i| ^ 3 ≤
          √(∑ i, hK.eigenvalues i ^ 2) * hK.eigenvalues i ^ 2 := fun i => by
        rw [pow_succ', sq_abs]
        exact mul_le_mul_of_nonneg_right (habs i) (sq_nonneg _)
      refine (Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_
      rw [← Finset.mul_sum, pow_succ' _ 2,
        sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact h1.trans (pow_le_pow_left₀ (sqrt_nonneg _) hsq 3)
  linarith

end Odd.OddLogDet
end

section
/-! Fourier toolkit on the ring ZMod L, shared by the odd-ring files. -/

namespace Odd.OddFourier
open Odd Real Finset Matrix
open scoped ComplexOrder ComplexConjugate

variable {L : ℕ} [NeZero L]

/-! ## Characters -/
theorem ch_zero : ch (0 : ZMod L) = 1 := AddChar.map_zero_eq_one _
theorem ch_add (a b : ZMod L) : ch (a + b) = ch a * ch b := AddChar.map_add_eq_mul _ _ _
theorem ch_eq_exp (a : ZMod L) : ch a = Complex.exp ((ang a : ℂ) * Complex.I) := by
  rw [ch, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 1
  unfold ang
  push_cast
  ring
theorem norm_ch (a : ZMod L) : ‖ch a‖ = 1 := by
  rw [ch_eq_exp, Complex.norm_exp_ofReal_mul_I]
theorem conj_ch (a : ZMod L) : conj (ch a) = ch (-a) := by
  have h1 : ch (-a) * ch a = 1 := by rw [← ch_add, neg_add_cancel, ch_zero]
  have h2 : conj (ch a) * ch a = 1 := by
    rw [Complex.conj_mul', norm_ch]; norm_num
  have h3 : ch a ≠ 0 := by
    intro h; rw [h, mul_zero] at h1; exact zero_ne_one h1
  exact mul_right_cancel₀ h3 (h2.trans h1.symm)
theorem ch_re (a : ZMod L) : (ch a).re = cos (ang a) := by
  rw [ch_eq_exp, Complex.exp_ofReal_mul_I_re]
theorem ch_add_conj (a : ZMod L) : ch a + ch (-a) = ((2 * cos (ang a) : ℝ) : ℂ) := by
  rw [← conj_ch, Complex.add_conj, ch_re]
theorem cos_ang_add (a b : ZMod L) : cos (ang (a + b)) = cos (ang a + ang b) := by
  rw [← ch_re, ch_add, ch_eq_exp a, ch_eq_exp b, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    Complex.exp_ofReal_mul_I_re]
theorem sin_ang_add (a b : ZMod L) : sin (ang (a + b)) = sin (ang a + ang b) := by
  have h : ∀ x : ZMod L, (ch x).im = sin (ang x) := fun x => by
    rw [ch_eq_exp, Complex.exp_ofReal_mul_I_im]
  rw [← h, ch_add, ch_eq_exp a, ch_eq_exp b, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    Complex.exp_ofReal_mul_I_im]
theorem cos_ang_neg (a : ZMod L) : cos (ang (-a)) = cos (ang a) := by
  rw [← ch_re, ← conj_ch, Complex.conj_re, ch_re]
theorem ang_zero : ang (0 : ZMod L) = 0 := by simp [ang]

theorem sum_ch (a : ZMod L) : ∑ j : ZMod L, ch (j * a) = if a = 0 then (L : ℂ) else 0 := by
  have h := AddChar.sum_mulShift a (ZMod.isPrimitive_stdAddChar L)
  unfold ch
  rw [h]
  split_ifs <;> simp [ZMod.card]

/-! ## The transform -/
theorem hat_add (v w : ZMod L → ℝ) (q : ZMod L) : hat (fun j => v j + w j) q = hat v q + hat w q := by
  simp only [hat, Complex.ofReal_add, add_mul, sum_add_distrib]
theorem hat_sub (v w : ZMod L → ℝ) (q : ZMod L) : hat (fun j => v j - w j) q = hat v q - hat w q := by
  simp only [hat, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
theorem hat_smul (r : ℝ) (v : ZMod L → ℝ) (q : ZMod L) : hat (fun j => r * v j) q = r * hat v q := by
  simp only [hat, Complex.ofReal_mul, mul_sum, mul_assoc]
theorem hat_neg (v : ZMod L → ℝ) (q : ZMod L) : hat (fun j => -v j) q = -hat v q := by
  simp only [hat, Complex.ofReal_neg, neg_mul, sum_neg_distrib]
theorem hat_zero (q : ZMod L) : hat (fun _ : ZMod L => (0 : ℝ)) q = 0 := by
  simp [hat]
theorem hat_const (r : ℝ) (q : ZMod L) : hat (fun _ : ZMod L => r) q = if q = 0 then (L : ℂ) * r else 0 := by
  have h : ∀ j : ZMod L, -(j * q) = j * -q := fun j => by ring
  simp only [hat, h, ← mul_sum, sum_ch, neg_eq_zero]
  split_ifs <;> ring

theorem hat_shift (v : ZMod L → ℝ) (q : ZMod L) : hat (fun j => v (j + 1)) q = ch q * hat v q := by
  unfold hat
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun j => ?_
  simp only [Equiv.coe_addRight]
  rw [mul_left_comm, ← ch_add]
  congr 2
  ring

theorem hat_inv (v : ZMod L → ℝ) (i : ZMod L) : ∑ q, hat v q * ch (i * q) = (L : ℂ) * v i := by
  unfold hat
  simp only [sum_mul, mul_assoc, ← ch_add]
  rw [sum_comm]
  have h : ∀ j q : ZMod L, -(j * q) + i * q = q * (i - j) := fun j q => by ring
  simp only [h, ← mul_sum, sum_ch, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  ring

theorem hat_inversion (v : ZMod L → ℝ) (i : ZMod L) : (v i : ℂ) = (1 / (L : ℂ)) * ∑ q, hat v q * ch (i * q) := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rw [hat_inv]; field_simp

theorem conj_hat (v : ZMod L → ℝ) (q : ZMod L) : conj (hat v q) = ∑ j, (v j : ℂ) * ch (j * q) := by
  simp only [hat, map_sum, map_mul, Complex.conj_ofReal, conj_ch, neg_neg]

theorem parseval_inner (v w : ZMod L → ℝ) :
    ∑ q, conj (hat v q) * hat w q = (L : ℂ) * ∑ i, (v i : ℂ) * w i := by
  simp only [conj_hat, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : ∀ q : ZMod L, (v i : ℂ) * ch (i * q) * hat w q = v i * (hat w q * ch (i * q)) := fun q => by ring
  simp only [h, ← mul_sum, hat_inv]
  ring

theorem parseval (v : ZMod L → ℝ) : ∑ q, ‖hat v q‖ ^ 2 = (L : ℝ) * ∑ i, v i ^ 2 := by
  have h := parseval_inner v v
  simp only [Complex.conj_mul'] at h
  have h2 : (∑ i, (v i : ℂ) * v i) = ∑ i, (v i : ℂ) ^ 2 := sum_congr rfl fun i _ => (sq _).symm
  rw [h2] at h
  exact_mod_cast h

theorem norm_one_add_ch (q : ZMod L) : ‖1 + ch q‖ ^ 2 = 2 + 2 * cos (ang q) := by
  rw [Complex.sq_norm, Complex.normSq_apply, ch_eq_exp]
  simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  linear_combination sin_sq_add_cos_sq (ang q)
theorem norm_one_sub_ch (q : ZMod L) : ‖1 - ch q‖ ^ 2 = 2 - 2 * cos (ang q) := by
  rw [Complex.sq_norm, Complex.normSq_apply, ch_eq_exp]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  linear_combination sin_sq_add_cos_sq (ang q)

theorem sum_sq_eq (v : ZMod L → ℝ) : ∑ i, v i ^ 2 = (1 / (L : ℝ)) * ∑ q, ‖hat v q‖ ^ 2 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rw [parseval]; field_simp

theorem sum_sq_avg (v : ZMod L → ℝ) : ∑ i, ((v i + v (i + 1)) / 2) ^ 2 =
    (1 / (L : ℝ)) * ∑ q, (1 + cos (ang q)) / 2 * ‖hat v q‖ ^ 2 := by
  rw [sum_sq_eq]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  have h : hat (fun j => (v j + v (j + 1)) / 2) q = (1 + ch q) * hat v q / 2 := by
    have e : (fun j => (v j + v (j + 1)) / 2) = fun j => (1 / 2 : ℝ) * (v j + v (j + 1)) := by
      funext j; ring
    rw [e, hat_smul, hat_add v (fun j => v (j + 1)), hat_shift]; push_cast; ring
  rw [h, norm_div, norm_mul, div_pow, mul_pow, norm_one_add_ch]
  norm_num; ring

theorem sum_sq_diff (v : ZMod L → ℝ) : ∑ i, ((v i - v (i + 1)) / 2) ^ 2 =
    (1 / (L : ℝ)) * ∑ q, (1 - cos (ang q)) / 2 * ‖hat v q‖ ^ 2 := by
  rw [sum_sq_eq]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  have h : hat (fun j => (v j - v (j + 1)) / 2) q = (1 - ch q) * hat v q / 2 := by
    have e : (fun j => (v j - v (j + 1)) / 2) = fun j => (1 / 2 : ℝ) * (v j - v (j + 1)) := by
      funext j; ring
    rw [e, hat_smul, hat_sub v (fun j => v (j + 1)), hat_shift]; push_cast; ring
  rw [h, norm_div, norm_mul, div_pow, mul_pow, norm_one_sub_ch]
  norm_num; ring

theorem Jq_eq (μ θ s : ℝ) (v : ZMod L → ℝ) (h : IsRay μ θ L s) :
    Jq μ θ s v = 1 / (2 * (L : ℝ)) * ∑ q, jsym μ θ s L (ang q) * ‖hat v q‖ ^ 2 := by
  have hs : s ≠ 0 := by have := h.1; positivity
  have hm : μ / s = μ - 4 * al θ s L - 4 * be θ s L := by
    rw [div_eq_iff hs]; linear_combination (-1 : ℝ) * h.2
  unfold Jq
  rw [sum_sq_avg, sum_sq_diff, hm]
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  unfold eps jsym
  ring

/-! ## That and Wlin -/
theorem That_add (v w : ZMod L → ℝ) : That (fun j => v j + w j) = That v + That w := by
  ext k l; simp only [That, Matrix.of_apply, Matrix.add_apply, hat_add]; ring
theorem That_sub (v w : ZMod L → ℝ) : That (fun j => v j - w j) = That v - That w := by
  ext k l; simp only [That, Matrix.of_apply, Matrix.sub_apply, hat_sub]; ring
theorem That_smul (r : ℝ) (v : ZMod L → ℝ) : That (fun j => r * v j) = (r : ℂ) • That v := by
  ext k l; simp only [That, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hat_smul]; ring
theorem Wlin_add (s : ℝ) (v w : ZMod L → ℝ) : Wlin s (fun j => v j + w j) = Wlin s v + Wlin s w := by
  ext k l; simp only [Wlin, That_add, Matrix.of_apply, Matrix.add_apply]; ring
theorem Wlin_sub (s : ℝ) (v w : ZMod L → ℝ) : Wlin s (fun j => v j - w j) = Wlin s v - Wlin s w := by
  ext k l; simp only [Wlin, That_sub, Matrix.of_apply, Matrix.sub_apply]; ring
theorem Wlin_smul (s r : ℝ) (v : ZMod L → ℝ) : Wlin s (fun j => r * v j) = (r : ℂ) • Wlin s v := by
  ext k l; simp only [Wlin, That_smul, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem That_const (s : ℝ) :
    That (fun _ : ZMod L => s) = Matrix.diagonal (fun k => ((2 * s * cos (ang k) : ℝ) : ℂ)) := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  ext k l
  simp only [That, Matrix.of_apply, hat_const, sub_eq_zero, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    rw [ch_add_conj]; push_cast; field_simp
  · ring

theorem Wlin_eq (s : ℝ) (v : ZMod L → ℝ) :
    Wlin s v = That (fun _ : ZMod L => s) * That v + That v * That (fun _ : ZMod L => s) := by
  ext k l
  simp only [That_const, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Wlin, Matrix.of_apply]
  push_cast; ring

theorem What_eq (s : ℝ) (v : ZMod L → ℝ) :
    What s v = That (fun j => s + v j) * That (fun j => s + v j) -
      That (fun _ : ZMod L => s) * That (fun _ : ZMod L => s) := by
  rw [What, Wlin_eq, That_add (fun _ => s) v]
  noncomm_ring

/-! ## The quadratic form of the linear part -/
theorem Q2_Wlin (θ s : ℝ) (w : ZMod L → ℝ) :
    Q2 θ s (Wlin s w) = 1 / (2 * (L : ℝ)) * ∑ q, Psym θ s L (ang q) * ‖hat w q‖ ^ 2 := by
  have hentry : ∀ q l : ZMod L, G2 θ s (ang (l + q)) (ang l) * ‖Wlin s w (l + q) l‖ ^ 2 =
      (1 / (L : ℝ)) ^ 2 * (G2 θ s (ang l + ang q) (ang l) * (4 * s ^ 2 * (cos (ang l + ang q) + cos (ang l)) ^ 2) *
        (2 + 2 * cos (2 * ang l + ang q))) * ‖hat w q‖ ^ 2 := by
    intro q l
    have hG : G2 θ s (ang (l + q)) (ang l) = G2 θ s (ang l + ang q) (ang l) := by
      simp only [G2, xx, cos_ang_add]
    have hc : ‖ch l + ch (-(l + q))‖ ^ 2 = 2 + 2 * cos (2 * ang l + ang q) := by
      have e : ch l + ch (-(l + q)) = ch l * (1 + ch (-(l + l + q))) := by
        rw [mul_add, mul_one, ← ch_add]; congr 2; ring
      rw [e, norm_mul, norm_ch, one_mul, norm_one_add_ch, cos_ang_neg, cos_ang_add,
        cos_add, cos_ang_add, sin_ang_add, ← cos_add]
      ring_nf
    rw [hG]
    simp only [Wlin, That, Matrix.of_apply, add_sub_cancel_left, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, hc, cos_ang_add, norm_div, norm_one, Complex.norm_natCast]
    ring
  have hre : ∑ k, ∑ l, G2 θ s (ang k) (ang l) * ‖Wlin s w k l‖ ^ 2 =
      ∑ q, ∑ l, G2 θ s (ang (l + q)) (ang l) * ‖Wlin s w (l + q) l‖ ^ 2 := by
    rw [sum_comm, sum_comm (f := fun q l => G2 θ s (ang (l + q)) (ang l) * ‖Wlin s w (l + q) l‖ ^ 2)]
    refine sum_congr rfl fun l _ => ?_
    exact (Fintype.sum_equiv (Equiv.addLeft l) _ _ fun q => rfl).symm
  unfold Q2
  rw [hre]
  simp only [hentry, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  unfold Psym
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  ring

/-! ## The unitary -/
noncomputable def U (L : ℕ) [NeZero L] : Matrix (ZMod L) (ZMod L) ℂ :=
  Matrix.of fun j k => ch (j * k) / (√(L : ℝ) : ℂ)
/-- The ring matrix with complex entries. -/
noncomputable def Tc (v : ZMod L → ℝ) : Matrix (ZMod L) (ZMod L) ℂ := (ringMatrix v).map Complex.ofRealHom

theorem sqrt_L_sq : (√(L : ℝ) : ℂ) * (√(L : ℝ) : ℂ) = L := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg L), Complex.ofReal_natCast]

theorem U_star_U : (U L)ᴴ * U L = 1 := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  ext k l
  have h : ∀ j : ZMod L, (U L)ᴴ k j * U L j l = ch (j * (l - k)) / (L : ℂ) := by
    intro j
    simp only [U, conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_div₀, Complex.conj_ofReal, conj_ch]
    rw [div_mul_div_comm, ← ch_add, sqrt_L_sq]
    congr 2; ring
  rw [Matrix.mul_apply]
  simp only [h, ← sum_div, sum_ch, sub_eq_zero, Matrix.one_apply]
  by_cases e : k = l
  · subst e; simp [hL]
  · rw [if_neg (Ne.symm e), if_neg e, zero_div]

theorem U_U_star : U L * (U L)ᴴ = 1 := mul_eq_one_comm.1 U_star_U

theorem Tc_isHermitian (v : ZMod L → ℝ) : (Tc v).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp [Tc, ringMatrix, add_comm]

theorem sum_Tc (t : ZMod L → ℝ) (m : ZMod L) (f : ZMod L → ℂ) :
    ∑ j, Tc t m j * f j = t m * f (m + 1) + t (m - 1) * f (m - 1) := by
  have h : ∀ j, Tc t m j * f j = (if j = m + 1 then (t m : ℂ) * f j else 0) +
      (if j = m - 1 then (t j : ℂ) * f j else 0) := by
    intro j
    have e : (m = j + 1) = (j = m - 1) := by
      apply propext
      rw [eq_sub_iff_add_eq, eq_comm]
    simp only [Tc, ringMatrix, map_apply, Matrix.of_apply, e, map_add, Complex.ofRealHom_eq_coe, add_mul]
    split_ifs <;> simp
  simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, if_true]

theorem Tc_mul_U (t : ZMod L → ℝ) (m l : ZMod L) :
    (Tc t * U L) m l = ((t m : ℂ) * ch ((m + 1) * l) + t (m - 1) * ch ((m - 1) * l)) / (√(L : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, sum_Tc]
  simp only [U, Matrix.of_apply]
  ring

theorem That_eq_conj (v : ZMod L → ℝ) : That v = (U L)ᴴ * Tc v * U L := by
  ext k l
  have h : ∀ m : ZMod L, (U L)ᴴ k m * (Tc v * U L) m l =
      (ch l * ((v m : ℂ) * ch (-(m * (k - l)))) +
        (v (m - 1) : ℂ) * ch ((m - 1) * l - m * k)) / (L : ℂ) := by
    intro m
    rw [Tc_mul_U]
    simp only [U, conjTranspose_apply, Matrix.of_apply, RCLike.star_def, map_div₀, Complex.conj_ofReal, conj_ch]
    rw [div_mul_div_comm, sqrt_L_sq]
    have e1 : ch (-(m * k)) * ch ((m + 1) * l) = ch l * ch (-(m * (k - l))) := by
      rw [← ch_add, ← ch_add]; congr 1; ring
    have e2 : ch (-(m * k)) * ch ((m - 1) * l) = ch ((m - 1) * l - m * k) := by
      rw [← ch_add]; congr 1; ring
    rw [mul_add, mul_left_comm, e1, mul_left_comm (ch (-(m * k))), e2]
    ring
  have h2 : ∑ m : ZMod L, (v (m - 1) : ℂ) * ch ((m - 1) * l - m * k) = ch (-k) * hat v (k - l) := by
    unfold hat
    rw [mul_sum]
    refine (Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ fun m => ?_).symm
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    rw [mul_left_comm, ← ch_add]
    congr 2; ring
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [h, ← sum_div, sum_add_distrib, ← mul_sum]
  rw [h2]
  simp only [That, Matrix.of_apply, hat]
  ring

theorem conj_mul_conj (A B : Matrix (ZMod L) (ZMod L) ℂ) :
    ((U L)ᴴ * A * U L) * ((U L)ᴴ * B * U L) = (U L)ᴴ * (A * B) * U L := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U L) (U L)ᴴ, U_U_star, Matrix.one_mul]

theorem conj_smul_one (c : ℂ) : (U L)ᴴ * (c • (1 : Matrix (ZMod L) (ZMod L) ℂ)) * U L = c • 1 := by
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, U_star_U]

theorem fro_trace {ι : Type} [Fintype ι] (W : Matrix ι ι ℂ) : (fro W : ℂ) = (Wᴴ * W).trace := by
  unfold fro Matrix.trace
  rw [sum_comm]
  push_cast
  refine sum_congr rfl fun l _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [conjTranspose_apply, RCLike.star_def, Complex.conj_mul']

/-- Unitary invariance of the squared Frobenius norm. -/
theorem fro_conj (M : Matrix (ZMod L) (ZMod L) ℂ) : fro ((U L)ᴴ * M * U L) = fro M := by
  have h : (fro ((U L)ᴴ * M * U L) : ℂ) = (fro M : ℂ) := by
    rw [fro_trace, fro_trace]
    have e : ((U L)ᴴ * M * U L)ᴴ = (U L)ᴴ * Mᴴ * U L := by
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [e, conj_mul_conj, trace_mul_comm, ← Matrix.mul_assoc, U_U_star, Matrix.one_mul]
  exact_mod_cast h

theorem fro_map (M : Matrix (ZMod L) (ZMod L) ℝ) : fro (M.map Complex.ofRealHom) = ∑ i, ∑ j, M i j ^ 2 := by
  simp [fro]

theorem That_mul_eq (a b : ZMod L → ℝ) :
    That a * That b = (U L)ᴴ * (ringMatrix a * ringMatrix b).map Complex.ofRealHom * U L := by
  rw [That_eq_conj, That_eq_conj, conj_mul_conj, Matrix.map_mul]
  rfl

theorem fro_That_mul (a b : ZMod L → ℝ) :
    fro (That a * That b) = ∑ i, ∑ j, (ringMatrix a * ringMatrix b) i j ^ 2 := by
  rw [That_mul_eq, fro_conj, fro_map]

theorem fro_That (a : ZMod L → ℝ) : fro (That a) = ∑ i, ∑ j, ringMatrix a i j ^ 2 := by
  rw [That_eq_conj, fro_conj, Tc, fro_map]

theorem What_eq_conj (s : ℝ) (v : ZMod L → ℝ) :
    What s v = (U L)ᴴ * (ringMatrix (fun j => s + v j) * ringMatrix (fun j => s + v j) -
      ringMatrix (fun _ : ZMod L => s) * ringMatrix (fun _ : ZMod L => s)).map Complex.ofRealHom * U L := by
  rw [What_eq, That_mul_eq, That_mul_eq, Matrix.map_sub _ (map_sub Complex.ofRealHom), Matrix.mul_sub,
    Matrix.sub_mul]

theorem fro_What (s : ℝ) (v : ZMod L → ℝ) :
    fro (What s v) = ∑ i, ∑ j, ((ringMatrix (fun j => s + v j) * ringMatrix (fun j => s + v j)) i j -
      (ringMatrix (fun _ : ZMod L => s) * ringMatrix (fun _ : ZMod L => s)) i j) ^ 2 := by
  rw [What_eq_conj, fro_conj, fro_map]
  rfl

/-! ## Diagonal entries -/
theorem That_sq_diag (t : ZMod L → ℝ) (k : ZMod L) : (That t * That t) k k =
    (((1 / (L : ℝ)) * (2 * ∑ i, t i ^ 2 + 2 * cos (2 * ang k) * ∑ i, t i * t (i + 1)) : ℝ) : ℂ) := by
  have e1 : That t * That t = (Tc t * U L)ᴴ * (Tc t * U L) := by
    rw [That_eq_conj, conj_mul_conj, conjTranspose_mul, (Tc_isHermitian t).eq]
    simp only [Matrix.mul_assoc]
  have hn : ∀ m : ZMod L, ‖(Tc t * U L) m k‖ ^ 2 =
      (t m ^ 2 + t (m - 1) ^ 2 + 2 * (t (m - 1) * t m) * cos (2 * ang k)) / L := by
    intro m
    have e : (t m : ℂ) * ch ((m + 1) * k) + t (m - 1) * ch ((m - 1) * k) =
        ch (m * k) * ((t m : ℂ) * ch k + t (m - 1) * ch (-k)) := by
      have a1 : ch ((m + 1) * k) = ch (m * k) * ch k := by rw [← ch_add]; congr 1; ring
      have a2 : ch ((m - 1) * k) = ch (m * k) * ch (-k) := by rw [← ch_add]; congr 1; ring
      rw [a1, a2]; ring
    rw [Tc_mul_U, e, norm_div, norm_mul, norm_ch, one_mul, div_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (Nat.cast_nonneg L)]
    congr 1
    rw [Complex.sq_norm, Complex.normSq_apply, ← conj_ch, ch_eq_exp]
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.conj_re, Complex.conj_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [cos_two_mul']
    linear_combination (t m ^ 2 + t (m - 1) ^ 2) * sin_sq_add_cos_sq (ang k)
  have e2 : (That t * That t) k k = ((∑ m, ‖(Tc t * U L) m k‖ ^ 2 : ℝ) : ℂ) := by
    rw [e1, Matrix.mul_apply]
    push_cast
    refine sum_congr rfl fun m _ => ?_
    rw [conjTranspose_apply, RCLike.star_def, Complex.conj_mul']
  have r1 : ∑ m : ZMod L, t (m - 1) ^ 2 = ∑ i, t i ^ 2 :=
    Fintype.sum_equiv (Equiv.subRight 1) _ _ fun m => rfl
  have r2 : ∑ m : ZMod L, t (m - 1) * t m = ∑ i, t i * t (i + 1) :=
    Fintype.sum_equiv (Equiv.subRight 1) _ _ fun m => by simp
  rw [e2]
  congr 1
  simp only [hn, ← sum_div, sum_add_distrib, ← sum_mul, ← mul_sum, r1, r2]
  ring

theorem What_diag (s : ℝ) (v : ZMod L → ℝ) (k : ZMod L) : What s v k k =
    (((2 / (L : ℝ)) * ∑ i, ((s + v i) ^ 2 - s ^ 2) +
      2 * ((1 / (L : ℝ)) * ∑ i, ((s + v i) * (s + v (i + 1)) - s ^ 2)) * cos (2 * ang k) : ℝ) : ℂ) := by
  rw [What_eq, Matrix.sub_apply, That_sq_diag, That_sq_diag, ← Complex.ofReal_sub]
  congr 1
  simp only [sum_sub_distrib, ← sq]
  ring

end Odd.OddFourier
end

section
/-! I5. The Fourier transform diagonalises the uniform ring. -/

namespace Odd.OddDiag
open Odd Odd.OddFourier Real Finset Matrix
open scoped ComplexOrder ComplexConjugate

theorem diagonalise : Diagonalise := by
  intro L _ s c v _ hc
  set t : ZMod L → ℝ := fun j => s + v j with ht
  set T := Tc t with hT
  set I : Matrix (ZMod L) (ZMod L) ℂ := 1 with hI
  have hTh : Tᴴ = T := (Tc_isHermitian t).eq
  have hinj : Function.Injective (U L).mulVec := by
    intro x y h
    have h' := congrArg (fun z => (U L)ᴴ *ᵥ z) h
    simpa only [mulVec_mulVec, U_star_U, one_mulVec] using h'
  -- the uniform part
  have hD : Matrix.diagonal (fun k : ZMod L => ((xx s (ang k) + c : ℝ) : ℂ)) =
      That (fun _ : ZMod L => s) * That (fun _ : ZMod L => s) + (c : ℂ) • I := by
    rw [That_const, diagonal_mul_diagonal, hI, ← diagonal_one, ← diagonal_smul, diagonal_add]
    congr 1
    funext k
    simp only [xx, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  have hsum : Matrix.diagonal (fun k : ZMod L => ((xx s (ang k) + c : ℝ) : ℂ)) + What s v =
      (U L)ᴴ * (T * T + (c : ℂ) • I) * U L := by
    have e : (U L)ᴴ * (T * T + (c : ℂ) • I) * U L = That t * That t + (c : ℂ) • I := by
      rw [Matrix.mul_add, Matrix.add_mul, hI, conj_smul_one, hT, ← conj_mul_conj, ← That_eq_conj]
    rw [e, hD, What_eq]
    abel
  have hW : (What s v).IsHermitian := by
    have h1 : ∀ a : ZMod L → ℝ, (That a).IsHermitian := fun a => by
      rw [That_eq_conj]
      exact isHermitian_conjTranspose_mul_mul _ (Tc_isHermitian a)
    have h2 : ∀ a : ZMod L → ℝ, (That a * That a).IsHermitian := fun a => by
      rw [IsHermitian, conjTranspose_mul, (h1 a).eq]
    rw [What_eq]
    exact (h2 _).sub (h2 _)
  have hPD : (T * T + (c : ℂ) • I).PosDef := by
    have h1 : (T * T).PosSemidef := by
      have := posSemidef_conjTranspose_mul_self T
      rwa [hTh] at this
    have h2 : ((c : ℂ) • I).PosDef := by
      rw [hI]
      exact PosDef.one.smul (by exact_mod_cast hc)
    exact PosDef.posSemidef_add h1 h2
  refine ⟨hW, ?_, ?_, ?_⟩
  · rw [hsum]
    exact hPD.conjTranspose_mul_mul_same hinj
  · rw [hsum, det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul, U_U_star, det_one, one_mul]
    have e : T * T + (c : ℂ) • I =
        (ringMatrix t * ringMatrix t + c • (1 : Matrix (ZMod L) (ZMod L) ℝ)).map Complex.ofRealHom := by
      rw [Matrix.map_add _ (map_add Complex.ofRealHom), Matrix.map_mul, hT, hI]
      congr 1
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h]
    rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    simp
  · intro M hM
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    have e : ((4 * M ^ 2 + c : ℝ) : ℂ) • I -
        (Matrix.diagonal (fun k : ZMod L => ((xx s (ang k) + c : ℝ) : ℂ)) + What s v) =
        (U L)ᴴ * (((4 * M ^ 2 : ℝ) : ℂ) • I - T * T) * U L := by
      rw [hsum, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, hI, conj_smul_one,
        conj_smul_one]
      push_cast
      rw [add_smul]
      abel
    rw [e]
    refine PosSemidef.conjTranspose_mul_mul_same ?_ (U L)
    have hTT : (T * T).IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, hTh]
    have h1 : (((4 * M ^ 2 : ℝ) : ℂ) • I).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, hI, conjTranspose_one, RCLike.star_def, Complex.conj_ofReal]
    refine PosSemidef.of_dotProduct_mulVec_nonneg (h1.sub hTT) fun x => ?_
    have hn : ∀ y : ZMod L → ℂ, star y ⬝ᵥ y = ((∑ i, ‖y i‖ ^ 2 : ℝ) : ℂ) := fun y => by
      push_cast
      refine sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, RCLike.star_def, Complex.conj_mul']
    have h2 : star x ⬝ᵥ ((T * T) *ᵥ x) = star (T *ᵥ x) ⬝ᵥ (T *ᵥ x) := by
      rw [star_mulVec, hTh, ← mulVec_mulVec, dotProduct_mulVec]
    have key : ∑ i, ‖(T *ᵥ x) i‖ ^ 2 ≤ 4 * M ^ 2 * ∑ i, ‖x i‖ ^ 2 := by
      have hb : ∀ i, ‖(T *ᵥ x) i‖ ^ 2 ≤ 2 * M ^ 2 * (‖x (i + 1)‖ ^ 2 + ‖x (i - 1)‖ ^ 2) := by
        intro i
        have e1 : (T *ᵥ x) i = t i * x (i + 1) + t (i - 1) * x (i - 1) := sum_Tc t i x
        have n1 : ∀ (j : ZMod L) (z : ℂ), ‖(t j : ℂ) * z‖ ≤ M * ‖z‖ := fun j z => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hM j) (norm_nonneg _)
        have h3 : ‖(T *ᵥ x) i‖ ≤ M * ‖x (i + 1)‖ + M * ‖x (i - 1)‖ := by
          rw [e1]
          exact (norm_add_le _ _).trans (add_le_add (n1 _ _) (n1 _ _))
        refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
        nlinarith [sq_nonneg (M * ‖x (i + 1)‖ - M * ‖x (i - 1)‖)]
      refine (sum_le_sum fun i _ => hb i).trans (le_of_eq ?_)
      have r1 : ∑ i : ZMod L, ‖x (i + 1)‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
        Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i => rfl
      have r2 : ∑ i : ZMod L, ‖x (i - 1)‖ ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
        Fintype.sum_equiv (Equiv.subRight 1) _ _ fun i => rfl
      rw [← mul_sum, sum_add_distrib, r1, r2]
      ring
    rw [sub_mulVec, dotProduct_sub, h2, smul_mulVec, hI, one_mulVec, dotProduct_smul, hn, hn, smul_eq_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    exact Complex.zero_le_real.2 (sub_nonneg.2 key)

end Odd.OddDiag
end

section
namespace Odd.TraceFormula
open Odd Real Finset Matrix

theorem det_sq_add {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (c : ℝ) :
    (A * A + c • (1 : Matrix ι ι ℝ)).det = ∏ i, (hA.eigenvalues i ^ 2 + c) := by
  set U : Matrix ι ι ℝ := (hA.eigenvectorUnitary : Matrix ι ι ℝ) with hU
  have h1 : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have h2 : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hs : A = U * diagonal hA.eigenvalues * star U := by
    conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    congr 2
  have e : A * A + c • (1 : Matrix ι ι ℝ) = U * diagonal (fun i => hA.eigenvalues i ^ 2 + c) * star U := by
    have hd : diagonal (fun i => hA.eigenvalues i ^ 2 + c) =
        diagonal hA.eigenvalues * diagonal hA.eigenvalues + c • (1 : Matrix ι ι ℝ) := by
      rw [diagonal_mul_diagonal, smul_one_eq_diagonal, diagonal_add]
      simp only [sq]
    have hAA : A * A = U * (diagonal hA.eigenvalues * diagonal hA.eigenvalues) * star U := by
      conv_lhs => rw [hs]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, h2, Matrix.one_mul]
    rw [hd, Matrix.mul_add, Matrix.add_mul, ← hAA, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, h1]
  rw [e, det_mul, det_mul, det_diagonal, mul_right_comm, ← det_mul, h1, det_one, one_mul]

theorem traceFormula : TraceFormula := by
  intro μ θ hθ L _ t t'
  have key : ∀ t : ZMod L → ℝ, ∃ e : ZMod L → ℝ, levels t = e ∧
      ∀ n : ℕ, log ((ringMatrix t * ringMatrix t + (om θ n ^ 2) • (1 : Matrix _ _ ℝ)).det) =
        (∑ i, log (1 + e i ^ 2 / om θ n ^ 2)) + ∑ _i : ZMod L, log (om θ n ^ 2) := by
    intro t
    have hH : (ringMatrix t).IsHermitian :=
      Matrix.IsHermitian.ext fun i j => by simp [ringMatrix, add_comm]
    refine ⟨hH.eigenvalues, rfl, fun n => ?_⟩
    have ho := Odd.OddTanh.om_pos hθ n
    rw [det_sq_add _ hH, log_prod (fun i _ => by positivity), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have h1 : 0 < 1 + hH.eigenvalues i ^ 2 / om θ n ^ 2 := by positivity
    rw [← log_mul h1.ne' (by positivity)]
    congr 1
    have := ho.ne'
    field_simp
    ring
  obtain ⟨e, he, hl⟩ := key t
  obtain ⟨e', he', hl'⟩ := key t'
  have hsum : ∀ e : ZMod L → ℝ, HasSum (fun n => ∑ i, log (1 + e i ^ 2 / om θ n ^ 2))
      (∑ i, log (cosh (e i / (2 * θ)))) :=
    fun e => hasSum_sum fun i _ => Odd.OddTanh.hasSum_log_cosh hθ (e i)
  have hd : HasSum (fun n : ℕ => log ((ringMatrix t * ringMatrix t + (om θ n ^ 2) • (1 : Matrix _ _ ℝ)).det) -
      log ((ringMatrix t' * ringMatrix t' + (om θ n ^ 2) • (1 : Matrix _ _ ℝ)).det))
      ((∑ i, log (cosh (e i / (2 * θ)))) - ∑ i, log (cosh (e' i / (2 * θ)))) := by
    refine ((hsum e).sub (hsum e')).congr_fun fun n => ?_
    rw [hl, hl']; ring
  refine ⟨hd.summable, ?_⟩
  have hc : ∀ x : ℝ, log (2 * cosh x) = log 2 + log (cosh x) :=
    fun x => log_mul two_ne_zero (cosh_pos x).ne'
  rw [hd.tsum_eq]
  unfold freeEnergy
  rw [he, he']
  simp only [hc, sum_add_distrib]
  ring

end Odd.TraceFormula
end

section
namespace Odd.Ray
open Odd Real Finset Matrix

theorem ch_add_neg {L : ℕ} [NeZero L] (k : ZMod L) : ch k + ch (-k) = ((2 * cos (ang k) : ℝ) : ℂ) := by
  have h : ch k = Complex.exp ((ang k : ℂ) * Complex.I) := by
    unfold ch ang
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    congr 1
    push_cast; ring
  have h' : ch (-k) = Complex.exp (-(ang k : ℂ) * Complex.I) := by
    have : ch (-k) = (ch k)⁻¹ := AddChar.map_neg_eq_inv _ _
    rw [this, h, ← Complex.exp_neg, neg_mul]
  rw [h, h']
  push_cast
  rw [Complex.two_cos]

/-- Determinant of the squared uniform ring with unit bonds, plus a constant. -/
theorem det_one_ring (L : ℕ) [NeZero L] (c : ℝ) :
    (ringMatrix (fun _ : ZMod L => (1 : ℝ)) * ringMatrix (fun _ => 1) + c • (1 : Matrix _ _ ℝ)).det =
      ∏ k : ZMod L, ((2 * cos (ang k)) ^ 2 + c) := by
  set T : Matrix (ZMod L) (ZMod L) ℂ :=
    (ringMatrix (fun _ : ZMod L => (1 : ℝ))).map Complex.ofRealHom with hT
  set U : Matrix (ZMod L) (ZMod L) ℂ := Matrix.of fun j k => ch (j * k) with hU
  have hadd : ∀ a b : ZMod L, ch (a + b) = ch a * ch b := fun a b => AddChar.map_add_eq_mul _ _ _
  have hTU : T * U = U * diagonal (fun k => ((2 * cos (ang k) : ℝ) : ℂ)) := by
    ext j k
    rw [mul_diagonal, Matrix.mul_apply]
    have e : ∀ m, T j m * U m k = (if m = j + 1 then ch (m * k) else 0) +
        (if m = j - 1 then ch (m * k) else 0) := by
      intro m
      have : (j = m + 1) ↔ (m = j - 1) := by
        rw [eq_sub_iff_add_eq, eq_comm]
      simp only [hT, hU, ringMatrix, map_apply, of_apply, this, map_add, add_mul]
      congr 1 <;> split_ifs <;> simp
    simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    rw [hU, of_apply, ← ch_add_neg, show (j + 1) * k = j * k + k by ring,
      show (j - 1) * k = j * k + -k by ring, hadd, hadd]
    ring
  have horth : (Matrix.of fun j k : ZMod L => ch (-(j * k))) * U = (L : ℂ) • (1 : Matrix _ _ ℂ) := by
    ext a b
    rw [Matrix.mul_apply]
    have e : ∀ m, (Matrix.of fun j k : ZMod L => ch (-(j * k))) a m * U m b =
        ZMod.stdAddChar (m * (b - a)) := by
      intro m
      rw [hU, of_apply, of_apply, ← hadd]
      unfold ch
      congr 1; ring
    simp only [e]
    rw [AddChar.sum_mulShift (b - a) (ZMod.isPrimitive_stdAddChar L)]
    rw [Matrix.smul_apply, one_apply, ZMod.card]
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg h, if_neg (sub_ne_zero.2 (Ne.symm h))]; simp
  have hdU : U.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det horth
    rw [det_mul, h0, mul_zero, det_smul, det_one, mul_one] at h
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L)) h.symm
  have hM : (T * T + (c : ℂ) • (1 : Matrix _ _ ℂ)) * U =
      U * diagonal (fun k => (((2 * cos (ang k)) ^ 2 + c : ℝ) : ℂ)) := by
    have hd : diagonal (fun k : ZMod L => (((2 * cos (ang k)) ^ 2 + c : ℝ) : ℂ)) =
        diagonal (fun k : ZMod L => ((2 * cos (ang k) : ℝ) : ℂ)) *
          diagonal (fun k => ((2 * cos (ang k) : ℝ) : ℂ)) + (c : ℂ) • (1 : Matrix _ _ ℂ) := by
      rw [diagonal_mul_diagonal, smul_one_eq_diagonal, diagonal_add]
      congr 1
      funext k
      push_cast; ring
    rw [hd, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, hTU, ← Matrix.mul_assoc, hTU,
      Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]
  have h := congrArg Matrix.det hM
  rw [det_mul, det_mul, det_diagonal, mul_comm U.det] at h
  have h' := mul_right_cancel₀ hdU h
  have e : T * T + (c : ℂ) • (1 : Matrix _ _ ℂ) =
      (ringMatrix (fun _ : ZMod L => (1 : ℝ)) * ringMatrix (fun _ => 1) + c • (1 : Matrix _ _ ℝ)).map
        Complex.ofRealHom := by
    rw [hT, Matrix.map_add _ (map_add _), Matrix.map_mul]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [hij]
  have hmap := RingHom.map_det Complex.ofRealHom
    (ringMatrix (fun _ : ZMod L => (1 : ℝ)) * ringMatrix (fun _ => 1) + c • (1 : Matrix _ _ ℝ))
  rw [RingHom.mapMatrix_apply, ← e, h', ← Complex.ofReal_prod] at hmap
  exact Complex.ofReal_injective hmap

theorem det_ring (L : ℕ) [NeZero L] (y c : ℝ) (hc : 0 < c) :
    (ringMatrix (fun _ : ZMod L => y) * ringMatrix (fun _ => y) + c • (1 : Matrix _ _ ℝ)).det =
      ∏ k : ZMod L, ((2 * y * cos (ang k)) ^ 2 + c) := by
  have hr : ringMatrix (fun _ : ZMod L => y) = y • ringMatrix (fun _ : ZMod L => (1 : ℝ)) := by
    ext i j
    simp only [ringMatrix, of_apply, Matrix.smul_apply, smul_eq_mul, mul_add, mul_ite, mul_one, mul_zero]
  by_cases hy : y = 0
  · subst hy
    rw [hr]
    simp
  · have hy2 : y ^ 2 ≠ 0 := pow_ne_zero _ hy
    have e : ringMatrix (fun _ : ZMod L => y) * ringMatrix (fun _ => y) + c • (1 : Matrix _ _ ℝ) =
        y ^ 2 • (ringMatrix (fun _ : ZMod L => (1 : ℝ)) * ringMatrix (fun _ => 1) +
          (c / y ^ 2) • (1 : Matrix _ _ ℝ)) := by
      rw [hr, smul_add, smul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
        mul_div_cancel₀ _ hy2]
    rw [e, det_smul, det_one_ring, ← card_univ, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun k _ => ?_
    rw [mul_add, mul_div_cancel₀ _ hy2]
    ring

/-- Free energy of the uniform ring, up to a constant independent of the bond length. -/
noncomputable def Phi (μ θ : ℝ) (L : ℕ) [NeZero L] (y : ℝ) : ℝ :=
  μ / 2 * ((L : ℝ) * (y - 1) ^ 2) - 2 * θ * ∑ k : ZMod L, log (cosh (y * cos (ang k) / θ))

theorem free_diff (μ θ : ℝ) (hθ : 0 < θ) (L : ℕ) [NeZero L] (y z : ℝ) :
    freeEnergy μ θ (fun _ : ZMod L => y) - freeEnergy μ θ (fun _ : ZMod L => z) =
      Phi μ θ L y - Phi μ θ L z := by
  have h := (Odd.TraceFormula.traceFormula μ θ hθ L (fun _ => y) (fun _ => z)).2
  have hsum : ∀ y : ℝ, HasSum (fun n => ∑ k : ZMod L, log (1 + (2 * y * cos (ang k)) ^ 2 / om θ n ^ 2))
      (∑ k : ZMod L, log (cosh (y * cos (ang k) / θ))) := by
    intro y
    refine hasSum_sum fun k _ => ?_
    have := Odd.OddTanh.hasSum_log_cosh hθ (2 * y * cos (ang k))
    have e : 2 * y * cos (ang k) / (2 * θ) = y * cos (ang k) / θ := by
      rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero]
    rwa [e] at this
  have hl : ∀ (y : ℝ) (n : ℕ),
      log ((ringMatrix (fun _ : ZMod L => y) * ringMatrix (fun _ => y) + (om θ n ^ 2) • (1 : Matrix _ _ ℝ)).det) =
        (∑ k : ZMod L, log (1 + (2 * y * cos (ang k)) ^ 2 / om θ n ^ 2)) +
          ∑ _k : ZMod L, log (om θ n ^ 2) := by
    intro y n
    have ho := Odd.OddTanh.om_pos hθ n
    rw [det_ring L y _ (by positivity), log_prod (fun i _ => by positivity), ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    have h1 : 0 < 1 + (2 * y * cos (ang k)) ^ 2 / om θ n ^ 2 := by positivity
    rw [← log_mul h1.ne' (by positivity)]
    congr 1
    have := ho.ne'
    field_simp
    ring
  have hd := (hsum y).sub (hsum z)
  have e : ∀ n : ℕ,
      log ((ringMatrix (fun _ : ZMod L => y) * ringMatrix (fun _ => y) + (om θ n ^ 2) • (1 : Matrix _ _ ℝ)).det) -
      log ((ringMatrix (fun _ : ZMod L => z) * ringMatrix (fun _ => z) + (om θ n ^ 2) • (1 : Matrix _ _ ℝ)).det) =
      (∑ k : ZMod L, log (1 + (2 * y * cos (ang k)) ^ 2 / om θ n ^ 2)) -
        ∑ k : ZMod L, log (1 + (2 * z * cos (ang k)) ^ 2 / om θ n ^ 2) := by
    intro n
    rw [hl, hl]; ring
  rw [tsum_congr e, hd.tsum_eq] at h
  rw [h]
  unfold Phi
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  ring

theorem hasDerivAt_tanh' (x : ℝ) : HasDerivAt tanh (1 / cosh x ^ 2) x := by
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  have e : tanh = fun x => sinh x / cosh x := funext tanh_eq_sinh_div_cosh
  rw [e]
  refine h.congr_deriv ?_
  rw [← cosh_sq_sub_sinh_sq x]; ring

theorem tanh_scale {l z : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) (hz : 0 ≤ z) : l * tanh z ≤ tanh (l * z) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => tanh (l * x) - l * tanh x)
      (1 / cosh (l * x) ^ 2 * l - l * (1 / cosh x ^ 2)) x := by
    intro x
    have h1 := (hasDerivAt_tanh' (l * x)).comp x ((hasDerivAt_id x).const_mul l)
    have h2 := (hasDerivAt_tanh' x).const_mul l
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hm : MonotoneOn (fun x => tanh (l * x) - l * tanh x) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => ?_)
    rw [interior_Ici, Set.mem_Ioi] at hx
    have hc : cosh (l * x) ≤ cosh x := by
      rw [cosh_le_cosh, abs_of_nonneg (mul_nonneg hl hx.le), abs_of_pos hx]
      exact mul_le_of_le_one_left hx.le hl1
    have h3 : 1 / cosh x ^ 2 ≤ 1 / cosh (l * x) ^ 2 :=
      one_div_le_one_div_of_le (pow_pos (cosh_pos _) 2) (pow_le_pow_left₀ (cosh_pos _).le hc 2)
    have := mul_le_mul_of_nonneg_left h3 hl
    linarith
  have := hm Set.self_mem_Ici (Set.mem_Ici.2 hz) hz
  simp only [mul_zero, tanh_zero, sub_zero] at this
  linarith

/-- The right-hand side of the stationarity equation as a function of the ratio x = s / theta. -/
noncomputable def B (L : ℕ) [NeZero L] (x : ℝ) : ℝ :=
  (1 / L) * ∑ k : ZMod L, 2 * cos (ang k) * tanh (x * cos (ang k))

theorem term_abs (x c : ℝ) : c * tanh (x * c) = |c| * tanh (x * |c|) := by
  rcases le_total 0 c with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, mul_neg x, tanh_neg, neg_mul_neg]

theorem B_scale (L : ℕ) [NeZero L] {l x : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) (hx : 0 ≤ x) :
    l * B L x ≤ B L (l * x) := by
  unfold B
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have h := tanh_scale hl hl1 (mul_nonneg hx (abs_nonneg (cos (ang k))))
  rw [← mul_assoc l x] at h
  have h' := mul_le_mul_of_nonneg_left h (abs_nonneg (cos (ang k)))
  have e1 := term_abs x (cos (ang k))
  have e2 := term_abs (l * x) (cos (ang k))
  nlinarith [h', e1, e2]

theorem B_le_two (L : ℕ) [NeZero L] (x : ℝ) : B L x ≤ 2 := by
  have h : ∑ k : ZMod L, 2 * cos (ang k) * tanh (x * cos (ang k)) ≤ ∑ _k : ZMod L, (2 : ℝ) := by
    refine sum_le_sum fun k _ => ?_
    have h1 := abs_cos_le_one (ang k)
    have h2 := (abs_tanh_lt_one (x * cos (ang k))).le
    have h3 : |cos (ang k) * tanh (x * cos (ang k))| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ h1 (abs_nonneg _) h2
    have h4 := (le_abs_self _).trans h3
    linarith
  unfold B
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h
  rw [one_div, inv_mul_le_iff₀ hL]
  exact h

theorem B_nonneg (L : ℕ) [NeZero L] {x : ℝ} (hx : 0 ≤ x) : 0 ≤ B L x := by
  unfold B
  refine mul_nonneg (by positivity) (sum_nonneg fun k _ => ?_)
  rw [mul_assoc, term_abs]
  refine mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) ?_)
  rw [tanh_eq_sinh_div_cosh]
  exact div_nonneg (sinh_nonneg_iff.2 (mul_nonneg hx (abs_nonneg _))) (cosh_pos _).le

theorem continuous_B (L : ℕ) [NeZero L] : Continuous (B L) := by
  have ht : Continuous tanh :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_tanh' x).continuousAt
  unfold B
  refine continuous_const.mul (continuous_finsetSum _ fun k _ => ?_)
  exact continuous_const.mul (ht.comp (continuous_id.mul continuous_const))

theorem al_be (θ s : ℝ) (hθ : 0 < θ) (hs : s ≠ 0) (L : ℕ) [NeZero L] :
    4 * s * (al θ s L + be θ s L) = B L (s / θ) := by
  unfold al be B
  rw [← mul_add, ← sum_add_distrib, mul_left_comm, mul_sum univ _ (4 * s)]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Odd.OddTanh.S1_eq θ s (ang k) hθ, cos_two_mul]
  split_ifs with h
  · have hc : cos (ang k) = 0 := by
      rcases mul_eq_zero.1 h with h | h
      · exact absurd ((mul_eq_zero.1 h).resolve_left two_ne_zero) hs
      · exact h
    rw [hc]; simp [mul_comm]
  · have hc : cos (ang k) ≠ 0 := right_ne_zero_of_mul h
    have e : 2 * s * cos (ang k) / (2 * θ) = s / θ * cos (ang k) := by
      rw [mul_assoc, mul_div_mul_left _ _ two_ne_zero, div_mul_eq_mul_div]
    rw [e]
    field_simp
    ring

theorem hasDerivAt_Phi (μ θ : ℝ) (hθ : 0 < θ) (L : ℕ) [NeZero L] (y : ℝ) :
    HasDerivAt (Phi μ θ L) ((L : ℝ) * (μ * (y - 1) - B L (y / θ))) y := by
  have h1 : HasDerivAt (fun y : ℝ => μ / 2 * ((L : ℝ) * (y - 1) ^ 2)) ((L : ℝ) * (μ * (y - 1))) y := by
    have := (((hasDerivAt_id y).sub_const 1).pow 2).const_mul (L : ℝ) |>.const_mul (μ / 2)
    refine this.congr_deriv ?_
    simp only [id]
    push_cast; ring
  have h2 : HasDerivAt (fun y => ∑ k : ZMod L, log (cosh (y * cos (ang k) / θ)))
      (∑ k : ZMod L, tanh (y * cos (ang k) / θ) * (cos (ang k) / θ)) y := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have := ((((hasDerivAt_id y).mul_const (cos (ang k))).div_const θ).cosh).log (cosh_pos _).ne'
    refine this.congr_deriv ?_
    simp only [id]
    rw [tanh_eq_sinh_div_cosh]
    ring
  have h := h1.sub (h2.const_mul (2 * θ))
  refine h.congr_deriv ?_
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have e : 2 * θ * ∑ k : ZMod L, tanh (y * cos (ang k) / θ) * (cos (ang k) / θ) = (L : ℝ) * B L (y / θ) := by
    unfold B
    rw [← mul_assoc, mul_one_div_cancel hL, one_mul, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [show y / θ * cos (ang k) = y * cos (ang k) / θ by ring]
    have := hθ.ne'
    field_simp
  rw [e]; ring

theorem ray : Ray := by
  intro μ θ L _ hμ hθ _
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hR : ∀ s : ℝ, IsRay μ θ L s ↔ 1 ≤ s ∧ μ * (s - 1) = B L (s / θ) := by
    intro s
    unfold IsRay
    refine and_congr_right fun h => ?_
    rw [al_be θ s hθ (by linarith) L]
  have hcont : Continuous (fun s => μ * (s - 1) - B L (s / θ)) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).sub
      ((continuous_B L).comp (continuous_id.div_const θ))
  have hle : (1 : ℝ) ≤ 1 + 2 / μ := by
    have : 0 < 2 / μ := by positivity
    linarith
  have h0 : μ * (1 - 1) - B L (1 / θ) ≤ 0 := by
    have := B_nonneg L (show 0 ≤ 1 / θ by positivity)
    linarith
  have h1 : 0 ≤ μ * (1 + 2 / μ - 1) - B L ((1 + 2 / μ) / θ) := by
    have e : μ * (1 + 2 / μ - 1) = 2 := by
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hμ.ne']
    have := B_le_two L ((1 + 2 / μ) / θ)
    linarith
  obtain ⟨s, hs, hz⟩ := intermediate_value_Icc hle hcont.continuousOn ⟨h0, h1⟩
  have hs1 : 1 ≤ s := hs.1
  have heq : μ * (s - 1) = B L (s / θ) := sub_eq_zero.1 hz
  have hs0 : 0 < s := by linarith
  have neg : ∀ y, 0 < y → y < s → μ * (y - 1) - B L (y / θ) < 0 := by
    intro y hy hys
    have h := B_scale L (l := y / s) (x := s / θ) (by positivity)
      ((div_le_one hs0).2 hys.le) (by positivity)
    have e : y / s * (s / θ) = y / θ := by
      have := hs0.ne'
      have := hθ.ne'
      field_simp
    rw [e, ← heq] at h
    have e2 : y / s * (μ * (s - 1)) = μ * (y - y / s) := by
      have := hs0.ne'
      field_simp
    have : y / s < 1 := (div_lt_one hs0).2 hys
    have := mul_lt_mul_of_pos_left this hμ
    nlinarith
  have pos : ∀ y, s < y → 0 < μ * (y - 1) - B L (y / θ) := by
    intro y hys
    have hy0 : 0 < y := hs0.trans hys
    have h := B_scale L (l := s / y) (x := y / θ) (by positivity)
      ((div_le_one hy0).2 hys.le) (by positivity)
    have e : s / y * (y / θ) = s / θ := by
      have := hy0.ne'
      have := hθ.ne'
      field_simp
    rw [e, ← heq, div_mul_eq_mul_div, div_le_iff₀ hy0] at h
    have h2 : 0 < μ * (y - s) := mul_pos hμ (by linarith)
    have h3 : s * B L (y / θ) < s * (μ * (y - 1)) := by nlinarith
    have := lt_of_mul_lt_mul_left h3 hs0.le
    linarith
  refine ⟨s, (hR s).2 ⟨hs1, heq⟩, hs.2, ?_, ?_⟩
  · intro s' h'
    obtain ⟨h1', h2'⟩ := (hR s').1 h'
    rcases lt_trichotomy s' s with h | h | h
    · have := neg s' (by linarith) h
      linarith
    · exact h
    · have := pos s' h
      linarith
  · intro y hy hne
    have hc : Continuous (Phi μ θ L) :=
      continuous_iff_continuousAt.2 fun x => (hasDerivAt_Phi μ θ hθ L x).continuousAt
    have key : Phi μ θ L s < Phi μ θ L y := by
      rcases lt_or_gt_of_ne hne with h | h
      · have hm : StrictAntiOn (Phi μ θ L) (Set.Icc 0 s) := by
          refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 s) hc.continuousOn
            (fun x _ => (hasDerivAt_Phi μ θ hθ L x).hasDerivWithinAt) (fun x hx => ?_)
          rw [interior_Icc] at hx
          exact mul_neg_of_pos_of_neg hL (neg x hx.1 hx.2)
        exact hm ⟨hy, h.le⟩ ⟨hs0.le, le_rfl⟩ h
      · have hm : StrictMonoOn (Phi μ θ L) (Set.Ici s) := by
          refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici s) hc.continuousOn
            (fun x _ => (hasDerivAt_Phi μ θ hθ L x).hasDerivWithinAt) (fun x hx => ?_)
          rw [interior_Ici] at hx
          exact mul_pos hL (pos x hx)
        exact hm Set.self_mem_Ici (Set.mem_Ici.2 h.le) h
    have := free_diff μ θ hθ L y s
    linarith

end Odd.Ray
end

section
namespace Odd.OddBounds
open Odd Real Finset Matrix
open scoped ComplexOrder ComplexConjugate

/-! ## Summability in n -/
lemma om_pos {θ : ℝ} (hθ : 0 < θ) (n : ℕ) : 0 < om θ n := by
  unfold om; positivity

lemma om_mono {θ : ℝ} (hθ : 0 < θ) (n : ℕ) : om θ 0 ≤ om θ n := by
  unfold om; gcongr; exact Nat.zero_le n

lemma summable_om {θ : ℝ} (hθ : 0 < θ) (p : ℕ) (hp : 2 ≤ p) : Summable (fun n => 1 / om θ n ^ p) := by
  have h1 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ p) :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by omega))
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (h1.mul_left (1 / (π * θ) ^ p))
  · have := om_pos hθ n; positivity
  · rw [one_div_mul_one_div, ← mul_pow]
    have hπ := Real.pi_pos
    have : π * θ * ((n + 1 : ℕ) : ℝ) ≤ om θ n := by
      unfold om
      push_cast
      have : (n : ℝ) + 1 ≤ 2 * n + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
      nlinarith [mul_le_mul_of_nonneg_left this (mul_pos hπ hθ).le]
    gcongr

lemma summable_le_om {θ : ℝ} (hθ : 0 < θ) (p : ℕ) (hp : 2 ≤ p) (C : ℝ) (f : ℕ → ℝ)
    (h : ∀ n, |f n| ≤ C * (1 / om θ n ^ p)) : Summable f :=
  Summable.of_norm_bounded ((summable_om hθ p hp).mul_left C) h

variable {L : ℕ} [NeZero L]

omit [NeZero L] in
lemma DD_ge (θ s : ℝ) (n : ℕ) (k : ZMod L) : om θ n ^ 2 ≤ DD θ s L n k := by
  unfold DD xx; nlinarith [sq_nonneg (2 * s * cos (ang k))]

omit [NeZero L] in
lemma DD_pos {θ : ℝ} (hθ : 0 < θ) (s : ℝ) (n : ℕ) (k : ZMod L) : 0 < DD θ s L n k :=
  lt_of_lt_of_le (pow_pos (om_pos hθ n) 2) (DD_ge θ s n k)

omit [NeZero L] in
lemma inv_DD_le {θ : ℝ} (hθ : 0 < θ) (s : ℝ) (n : ℕ) (k : ZMod L) : 1 / DD θ s L n k ≤ 1 / om θ n ^ 2 :=
  one_div_le_one_div_of_le (pow_pos (om_pos hθ n) 2) (DD_ge θ s n k)

lemma summable_inv1 {θ : ℝ} (hθ : 0 < θ) (s : ℝ) (k : ZMod L) : Summable (fun n => 1 / DD θ s L n k) := by
  refine summable_le_om hθ 2 le_rfl 1 _ (fun n => ?_)
  have := DD_pos hθ s n k
  rw [abs_of_pos (by positivity), one_mul]
  exact inv_DD_le hθ s n k

lemma summable_inv2 {θ : ℝ} (hθ : 0 < θ) (s : ℝ) (k l : ZMod L) :
    Summable (fun n => 1 / (DD θ s L n k * DD θ s L n l)) := by
  refine summable_le_om hθ 4 (by norm_num) 1 _ (fun n => ?_)
  have h1 := DD_pos hθ s n k
  have h2 := DD_pos hθ s n l
  have h3 := om_pos hθ n
  rw [abs_of_pos (by positivity), one_mul, ← one_div_mul_one_div,
    show 1 / om θ n ^ 4 = 1 / om θ n ^ 2 * (1 / om θ n ^ 2) by rw [one_div_mul_one_div, ← pow_add]]
  exact mul_le_mul (inv_DD_le hθ s n k) (inv_DD_le hθ s n l) (by positivity) (by positivity)

lemma summable_tri {θ : ℝ} (hθ : 0 < θ) (s : ℝ) (A B C : Matrix (ZMod L) (ZMod L) ℂ) :
    Summable (fun n => (tri (DD θ s L n) A B C).re) := by
  refine summable_le_om hθ 6 (by norm_num) (∑ k, ∑ l, ∑ m, ‖A k l * B l m * C m k‖) _ (fun n => ?_)
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold tri
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  have h1 := DD_pos hθ s n k
  have h2 := DD_pos hθ s n l
  have h3 := DD_pos hθ s n m
  have h4 := om_pos hθ n
  rw [norm_div, div_eq_mul_one_div]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg h1.le, Complex.norm_of_nonneg h2.le,
    Complex.norm_of_nonneg h3.le]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [show om θ n ^ 6 = om θ n ^ 2 * om θ n ^ 2 * om θ n ^ 2 by ring]
  exact mul_le_mul (mul_le_mul (DD_ge θ s n k) (DD_ge θ s n l) (by positivity) h1.le)
    (DD_ge θ s n m) (by positivity) (by positivity)

/-! ## Characters -/
lemma ch_add (a b : ZMod L) : ch (a + b) = ch a * ch b := AddChar.map_add_eq_mul _ _ _
lemma ch_zero : ch (0 : ZMod L) = 1 := AddChar.map_zero_eq_one _

lemma ch_exp (k : ZMod L) : ch k = Complex.exp ((ang k : ℂ) * Complex.I) := by
  unfold ch ang
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  congr 1
  push_cast
  ring

lemma ch_re (k : ZMod L) : (ch k).re = cos (ang k) := by rw [ch_exp, Complex.exp_ofReal_mul_I_re]
lemma ch_im (k : ZMod L) : (ch k).im = sin (ang k) := by rw [ch_exp, Complex.exp_ofReal_mul_I_im]

lemma ch_neg (k : ZMod L) : ch (-k) = conj (ch k) := AddChar.map_neg_eq_conj _ _

lemma ch_add_neg (k : ZMod L) : ch k + ch (-k) = ((2 * cos (ang k) : ℝ) : ℂ) := by
  rw [ch_neg, Complex.add_conj, ch_re]

lemma cos_ang_add (a b : ZMod L) : cos (ang (a + b)) = cos (ang a + ang b) := by
  rw [← ch_re, ch_add, Complex.mul_re, ch_re, ch_re, ch_im, ch_im, cos_add]

lemma cos_ang_neg (a : ZMod L) : cos (ang (-a)) = cos (ang a) := by
  rw [← ch_re, ch_neg, Complex.conj_re, ch_re]

lemma cos_ang_double (a : ZMod L) : cos (ang (a + a)) = cos (2 * ang a) := by
  rw [cos_ang_add, two_mul]

lemma sum_ch (b : ZMod L) : ∑ q : ZMod L, ch (q * b) = if b = 0 then (L : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (R := ZMod L) b (ZMod.isPrimitive_stdAddChar L)
  rw [ZMod.card] at h
  unfold ch
  rw [h]
  split <;> simp

/-- Autocorrelation. -/
lemma sum_hat (v : ZMod L → ℝ) (a : ZMod L) :
    ∑ q, hat v q * hat v (-q) * ch (q * a) = (L : ℂ) * ∑ j, (v j : ℂ) * v (j - a) := by
  have e : ∀ q, hat v q * hat v (-q) * ch (q * a)
      = ∑ j, ∑ i, (v j : ℂ) * v i * ch (q * (i - j + a)) := by
    intro q
    unfold hat
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show q * (i - j + a) = -(j * q) + -(i * -q) + q * a by ring, ch_add, ch_add]
    ring
  simp_rw [e]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_ch]
  have : ∀ i : ZMod L, (i - j + a = 0) ↔ i = j - a := by
    intro i
    constructor
    · intro h; linear_combination h
    · intro h; rw [h]; ring
  simp only [this, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

lemma hat_neg (v : ZMod L → ℝ) (q : ZMod L) : hat v (-q) = conj (hat v q) := by
  unfold hat
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, Complex.conj_ofReal, ← ch_neg, mul_neg]

lemma hat_mul_neg (v : ZMod L → ℝ) (q : ZMod L) : hat v q * hat v (-q) = ((‖hat v q‖ ^ 2 : ℝ) : ℂ) := by
  rw [hat_neg, Complex.mul_conj']
  push_cast
  rfl

noncomputable def NN (v : ZMod L → ℝ) : ℝ := ∑ j, v j ^ 2
noncomputable def PP (v : ZMod L → ℝ) : ℝ := ∑ j, v j * v (j + 1)

lemma shift_prod (v : ZMod L → ℝ) : ∑ j, v j * v (j - 1) = PP v := by
  unfold PP
  refine Fintype.sum_equiv (Equiv.subRight (1 : ZMod L)) _ _ (fun j => ?_)
  simp [mul_comm]

lemma sum_hat0 (v : ZMod L → ℝ) : ∑ q, hat v q * hat v (-q) = (L : ℂ) * (NN v : ℂ) := by
  have h := sum_hat v 0
  simp only [mul_zero, ch_zero, mul_one, sub_zero] at h
  rw [h]; unfold NN; push_cast; simp only [sq]

lemma sum_hat1 (v : ZMod L → ℝ) : ∑ q, hat v q * hat v (-q) * ch q = (L : ℂ) * (PP v : ℂ) := by
  have h := sum_hat v 1
  simp only [mul_one] at h
  rw [h, ← shift_prod]; push_cast; rfl

lemma sum_hat1' (v : ZMod L → ℝ) : ∑ q, hat v q * hat v (-q) * ch (-q) = (L : ℂ) * (PP v : ℂ) := by
  have h := sum_hat v (-1)
  simp only [mul_neg, mul_one, sub_neg_eq_add] at h
  rw [h]; unfold PP; push_cast; rfl

/-! ## Diagonal entries and the linear identity -/
lemma Wlin_diag (s : ℝ) (v : ZMod L → ℝ) (k : ZMod L) :
    Wlin s v k k = ((4 * s * (1 + cos (2 * ang k)) * (∑ j, v j) / L : ℝ) : ℂ) := by
  have h0 : hat v 0 = ((∑ j, v j : ℝ) : ℂ) := by
    unfold hat; simp [ch_zero]
  unfold Wlin That
  simp only [Matrix.of_apply, sub_self, h0, ch_add_neg]
  rw [cos_two_mul]
  push_cast
  ring

lemma sq_diag (v : ZMod L → ℝ) (k : ZMod L) :
    (That v * That v) k k = (((2 * NN v + 2 * cos (2 * ang k) * PP v) / L : ℝ) : ℂ) := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have e : (That v * That v) k k = ∑ q, (1 / (L : ℂ)) ^ 2 *
      (ch (k + k) * (hat v q * hat v (-q) * ch (-q)) + 2 * (hat v q * hat v (-q))
        + ch (-(k + k)) * (hat v q * hat v (-q) * ch q)) := by
    rw [Matrix.mul_apply]
    refine (Fintype.sum_equiv (Equiv.subLeft k) _ _ (fun q => ?_)).symm
    simp only [That, Matrix.of_apply, Equiv.subLeft_apply]
    rw [show k - (k - q) = q by ring, show k - q - k = -q by ring]
    have h1 : ch (k + k) * ch (-q) = ch (k - q) * ch k := by
      rw [← ch_add, ← ch_add]; congr 1; ring
    have h2 : ch (-(k + k)) * ch q = ch (-k) * ch (-(k - q)) := by
      rw [← ch_add, ← ch_add]; congr 1; ring
    have h3 : ch (k - q) * ch (-(k - q)) = 1 := by
      rw [← ch_add, add_neg_cancel, ch_zero]
    have h4 : ch k * ch (-k) = 1 := by rw [← ch_add, add_neg_cancel, ch_zero]
    linear_combination (1 / (L : ℂ)) ^ 2 * (hat v q * hat v (-q)) * h1
      + (1 / (L : ℂ)) ^ 2 * (hat v q * hat v (-q)) * h2
      - (1 / (L : ℂ)) ^ 2 * (hat v q * hat v (-q)) * h3
      - (1 / (L : ℂ)) ^ 2 * (hat v q * hat v (-q)) * h4
  rw [e, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, sum_hat0, sum_hat1, sum_hat1']
  have h5 : ch (k + k) + ch (-(k + k)) = 2 * (cos (2 * ang k) : ℂ) := by
    rw [ch_add_neg, cos_ang_double]; push_cast; rfl
  rw [Complex.ofReal_div]
  push_cast at h5 ⊢
  field_simp
  linear_combination (PP v : ℂ) * h5

lemma What_diag (s : ℝ) (v : ZMod L → ℝ) (k : ZMod L) :
    (What s v k k).re = (4 * s * (∑ j, v j) + 2 * NN v) / L
      + cos (2 * ang k) * ((4 * s * (∑ j, v j) + 2 * PP v) / L) := by
  unfold What
  rw [Matrix.add_apply, Wlin_diag, sq_diag, ← Complex.ofReal_add, Complex.ofReal_re]
  ring

lemma sum_S1_diag (θ s : ℝ) (v : ZMod L → ℝ) :
    ∑ k, S1 θ s (ang k) * (What s v k k).re
      = al θ s L * (4 * s * (∑ j, v j) + 2 * NN v) + be θ s L * (4 * s * (∑ j, v j) + 2 * PP v) := by
  unfold al be
  simp_rw [What_diag, mul_add]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.sum_mul]; ring
  · have : ∀ k : ZMod L, S1 θ s (ang k) * (cos (2 * ang k) * ((4 * s * (∑ j, v j) + 2 * PP v) / L))
        = cos (2 * ang k) * S1 θ s (ang k) * ((4 * s * (∑ j, v j) + 2 * PP v) / L) := fun k => by ring
    simp_rw [this]
    rw [← Finset.sum_mul, ← mul_add]; ring

lemma sq_shift (v : ZMod L → ℝ) : ∑ j, v (j + 1) ^ 2 = NN v :=
  Fintype.sum_equiv (Equiv.addRight (1 : ZMod L)) _ _ (fun _ => rfl)

lemma Jq_eq (μ θ s : ℝ) (v : ZMod L → ℝ) (hs0 : s ≠ 0)
    (hr : μ * (s - 1) = 4 * s * (al θ s L + be θ s L)) :
    Jq μ θ s v = μ / 2 * NN v - 2 * al θ s L * NN v - 2 * be θ s L * PP v := by
  have h1 : ∑ i, ((v i + v (i + 1)) / 2) ^ 2 = (NN v + PP v) / 2 := by
    have e : ∀ i, ((v i + v (i + 1)) / 2) ^ 2 = (v i ^ 2 + v (i + 1) ^ 2 + 2 * (v i * v (i + 1))) / 4 :=
      fun i => by ring
    simp_rw [e]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sq_shift]
    unfold NN PP; ring
  have h2 : ∑ i, ((v i - v (i + 1)) / 2) ^ 2 = (NN v - PP v) / 2 := by
    have e : ∀ i, ((v i - v (i + 1)) / 2) ^ 2 = (v i ^ 2 + v (i + 1) ^ 2 - 2 * (v i * v (i + 1))) / 4 :=
      fun i => by ring
    simp_rw [e]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sq_shift]
    unfold NN PP; ring
  have h3 : μ / s = μ - 4 * al θ s L - 4 * be θ s L := by
    rw [div_eq_iff hs0]; linear_combination -hr
  unfold Jq eps
  rw [h1, h2, h3]
  ring

noncomputable def Lin (θ s : ℝ) (W : Matrix (ZMod L) (ZMod L) ℂ) (n : ℕ) : ℝ :=
  ∑ k, (W k k).re / DD θ s L n k

lemma summable_Lin {θ : ℝ} (hθ : 0 < θ) (s : ℝ) (W : Matrix (ZMod L) (ZMod L) ℂ) : Summable (Lin θ s W) := by
  refine summable_sum fun k _ => ?_
  simp_rw [div_eq_mul_one_div (W k k).re]
  exact (summable_inv1 hθ s k).mul_left _

lemma Lin_tsum {θ : ℝ} (hθ : 0 < θ) (s : ℝ) (W : Matrix (ZMod L) (ZMod L) ℂ) :
    2 * θ * ∑' n, Lin θ s W n = ∑ k, S1 θ s (ang k) * (W k k).re := by
  unfold Lin
  rw [Summable.tsum_finsetSum, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [div_eq_mul_one_div (W k k).re]
    rw [tsum_mul_left]
    unfold S1 DD
    ring
  · intro k _
    simp_rw [div_eq_mul_one_div (W k k).re]
    exact (summable_inv1 hθ s k).mul_left _

/-- The elastic part plus the first order trace term is Jq. -/
lemma linear_identity {μ θ s : ℝ} (hθ : 0 < θ) (hs : IsRay μ θ L s) (v : ZMod L → ℝ) :
    μ / 2 * (∑ j, (s + v j - 1) ^ 2 - ∑ _j : ZMod L, (s - 1) ^ 2)
      - 2 * θ * ∑' n, Lin θ s (What s v) n = Jq μ θ s v := by
  have hs0 : s ≠ 0 := by have := hs.1; positivity
  have h1 : ∑ j, (s + v j - 1) ^ 2 - ∑ _j : ZMod L, (s - 1) ^ 2 = 2 * (s - 1) * (∑ j, v j) + NN v := by
    unfold NN
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, Lin_tsum hθ, sum_S1_diag, Jq_eq μ θ s v hs0 hs.2]
  linear_combination (∑ j, v j) * hs.2

/-! ## Free energy differences -/
noncomputable def Del (θ s : ℝ) (v : ZMod L → ℝ) (n : ℕ) : ℝ :=
  Real.log ((Matrix.diagonal (fun k => (DD θ s L n k : ℂ)) + What s v).det.re)
    - ∑ k, Real.log (DD θ s L n k)

lemma That_zero : That (0 : ZMod L → ℝ) = 0 := by
  ext k l; simp [That, hat]

lemma What_zero (s : ℝ) : What s (0 : ZMod L → ℝ) = 0 := by
  have : Wlin s (0 : ZMod L → ℝ) = 0 := by ext k l; simp [Wlin, That_zero]
  simp [What, this, That_zero]

lemma diff (h1 : TraceFormula) (h5 : Diagonalise) {μ θ s : ℝ} (hθ : 0 < θ) (h3 : 3 ≤ L) (v : ZMod L → ℝ) :
    Summable (Del θ s v) ∧
    freeEnergy μ θ (fun j => s + v j) - freeEnergy μ θ (fun _ : ZMod L => s)
      = μ / 2 * (∑ j, (s + v j - 1) ^ 2 - ∑ _j : ZMod L, (s - 1) ^ 2) - 2 * θ * ∑' n, Del θ s v n := by
  have e : ∀ n : ℕ,
      Real.log ((ringMatrix (fun j => s + v j) * ringMatrix (fun j => s + v j)
          + (om θ n ^ 2) • (1 : Matrix _ _ ℝ)).det)
        - Real.log ((ringMatrix (fun _ : ZMod L => s) * ringMatrix (fun _ : ZMod L => s)
          + (om θ n ^ 2) • (1 : Matrix _ _ ℝ)).det) = Del θ s v n := by
    intro n
    have hc : 0 < om θ n ^ 2 := pow_pos (om_pos hθ n) 2
    have a := (h5 L s (om θ n ^ 2) v h3 hc).2.2.1
    have b := (h5 L s (om θ n ^ 2) 0 h3 hc).2.2.1
    have hz : (fun j : ZMod L => s + (0 : ZMod L → ℝ) j) = fun _ => s := by funext j; simp
    rw [hz, What_zero, add_zero, Matrix.det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re] at b
    rw [← a, ← b, Real.log_prod]
    · rfl
    · intro k _
      exact (DD_pos hθ s n k).ne'
  obtain ⟨hs, hf⟩ := h1 μ θ hθ L (fun j => s + v j) (fun _ => s)
  refine ⟨hs.congr e, ?_⟩
  rw [hf, tsum_congr e]

lemma herm_pd (h5 : Diagonalise) {θ s : ℝ} (hθ : 0 < θ) (h3 : 3 ≤ L) (v : ZMod L → ℝ) (n : ℕ) :
    (What s v).IsHermitian ∧ (Matrix.diagonal (fun k => (DD θ s L n k : ℂ)) + What s v).PosDef := by
  have h := h5 L s (om θ n ^ 2) v h3 (pow_pos (om_pos hθ n) 2)
  exact ⟨h.1, h.2.1⟩

/-! ## I6 -/
theorem lowerBound (h1 : TraceFormula) (h2 : LogDetUp) (h5 : Diagonalise) : LowerBound := by
  intro μ θ s L _ v _ hθ hL hs
  have h3 : 3 ≤ L := by omega
  obtain ⟨hsum, hF⟩ := diff h1 h5 (μ := μ) (s := s) hθ h3 v
  set W := What s v with hW
  set Qd : ℕ → ℝ := fun n => ∑ k, ∑ l, ‖W k l‖ ^ 2 / (DD θ s L n k * DD θ s L n l) with hQd
  set Tr : ℕ → ℝ := fun n => (tri (DD θ s L n) W W W).re with hTr
  have hQs : ∀ k l : ZMod L, Summable (fun n => ‖W k l‖ ^ 2 / (DD θ s L n k * DD θ s L n l)) := by
    intro k l
    simp_rw [div_eq_mul_one_div (‖W k l‖ ^ 2)]
    exact (summable_inv2 hθ s k l).mul_left _
  have hQ : Summable Qd := summable_sum fun k _ => summable_sum fun l _ => hQs k l
  have hT : Summable Tr := summable_tri hθ s W W W
  have hLs := summable_Lin hθ s W
  have hb : ∀ n, Del θ s v n ≤ Lin θ s W n - 1 / 2 * Qd n + 1 / 3 * Tr n := by
    intro n
    have h := herm_pd h5 (s := s) hθ h3 v n
    have := h2 (ZMod L) (DD θ s L n) W (DD_pos hθ s n) h.1 h.2
    unfold Del Lin
    rw [← hW]
    simp only [hQd, hTr]
    linarith
  have hsub : Summable (fun n => Lin θ s W n - 1 / 2 * Qd n) := hLs.sub (hQ.mul_left _)
  have hle := Summable.tsum_le_tsum hb hsum (hsub.add (hT.mul_left _))
  rw [Summable.tsum_add hsub (hT.mul_left _), Summable.tsum_sub hLs (hQ.mul_left _), tsum_mul_left,
    tsum_mul_left] at hle
  have hQ2 : Q2 θ s W = θ * ∑' n, Qd n := by
    unfold Q2
    simp only [hQd]
    rw [Summable.tsum_finsetSum (fun k _ => summable_sum fun l _ => hQs k l), Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Summable.tsum_finsetSum (fun l _ => hQs k l), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp_rw [div_eq_mul_one_div (‖W k l‖ ^ 2)]
    rw [tsum_mul_left]
    unfold G2 DD
    ring
  have hE : E3 θ s W W W = 2 * θ / 3 * ∑' n, Tr n := rfl
  have hid := linear_identity hθ hs v
  rw [← hW] at hid
  rw [hF, hQ2, hE]
  have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * θ)
  linear_combination this - hid

/-! ## I7 -/
theorem coercive (h1 : TraceFormula) (_h2 : LogDetUp) (h3 : LogDetCoer) (h5 : Diagonalise) : Coercive := by
  intro μ θ s M L _ v _ hθ hL hs hsM hv
  have hL3 : 3 ≤ L := by omega
  obtain ⟨hsum, hF⟩ := diff h1 h5 (μ := μ) (s := s) hθ hL3 v
  set W := What s v with hW
  have hb : ∀ n, Del θ s v n ≤ Lin θ s W n
      - om θ n ^ 2 / (2 * (4 * M ^ 2 + om θ n ^ 2) ^ 3) * fro W := by
    intro n
    have hc : 0 < om θ n ^ 2 := pow_pos (om_pos hθ n) 2
    have h := h5 L s (om θ n ^ 2) v hL3 hc
    have hmax : ∀ k : ZMod L, DD θ s L n k ≤ 4 * M ^ 2 + om θ n ^ 2 := by
      intro k
      have hs0 : 0 ≤ s := by linarith [hs.1]
      have hc1 : cos (ang k) ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq (ang k), sq_nonneg (sin (ang k))]
      have hs2 : s ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hs0 hsM 2
      have : (2 * s * cos (ang k)) ^ 2 ≤ 4 * M ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hc1 (sq_nonneg s)]
      unfold DD xx
      linarith
    have := h3 (ZMod L) (DD θ s L n) W (om θ n ^ 2) (4 * M ^ 2 + om θ n ^ 2) hc
      (DD_ge θ s n) hmax (by nlinarith [sq_nonneg M]) h.1 h.2.1 (h.2.2.2 M hv)
    unfold Del Lin
    rw [← hW]
    linarith
  set c0 : ℝ := om θ 0 ^ 2 / (2 * (4 * M ^ 2 + om θ 0 ^ 2) ^ 3) * fro W with hc0
  have hfro : 0 ≤ fro W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hb' : ∀ n, Del θ s v n ≤ Lin θ s W n - (if n = 0 then c0 else 0) := by
    intro n
    refine (hb n).trans (sub_le_sub_left ?_ _)
    split
    · next h => subst h; exact le_rfl
    · refine mul_nonneg ?_ hfro
      have := om_pos hθ n
      positivity
  have hLs := summable_Lin hθ s W
  have hi : Summable (fun n : ℕ => if n = 0 then c0 else 0) := (hasSum_ite_eq 0 c0).summable
  have hle := Summable.tsum_le_tsum hb' hsum (hLs.sub hi)
  rw [Summable.tsum_sub hLs hi, tsum_ite_eq] at hle
  have hid := linear_identity hθ hs v
  rw [← hW] at hid
  rw [hF]
  have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * θ)
  have e : 2 * θ * (om θ 0 ^ 2 / (2 * (4 * M ^ 2 + om θ 0 ^ 2) ^ 3)) * fro W = 2 * θ * c0 := by
    rw [hc0]; ring
  rw [e]
  linear_combination this - hid

/-! ## Fourier identities for Jq and Q2 -/
lemma Jq_fourier (μ θ s : ℝ) (v : ZMod L → ℝ) (hs0 : s ≠ 0)
    (hr : μ * (s - 1) = 4 * s * (al θ s L + be θ s L)) :
    Jq μ θ s v = 1 / (2 * L) * ∑ q, jsym μ θ s L (ang q) * ‖hat v q‖ ^ 2 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have h0 : ∑ q, ‖hat v q‖ ^ 2 = L * NN v := by
    have h := sum_hat0 v
    simp_rw [hat_mul_neg] at h
    exact_mod_cast h
  have hc : ∑ q, cos (ang q) * ‖hat v q‖ ^ 2 = L * PP v := by
    have h := congrArg Complex.re (sum_hat1 v)
    simp_rw [hat_mul_neg] at h
    rw [Complex.re_sum] at h
    simp only [Complex.re_ofReal_mul, ch_re] at h
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re] at h
    rw [← h]
    exact Finset.sum_congr rfl fun q _ => mul_comm _ _
  have e : ∑ q, jsym μ θ s L (ang q) * ‖hat v q‖ ^ 2
      = (μ - 4 * al θ s L) * (L * NN v) - 4 * be θ s L * (L * PP v) := by
    rw [← h0, ← hc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by unfold jsym; ring
  rw [e, Jq_eq μ θ s v hs0 hr]
  field_simp
  ring

lemma norm_Wlin (s : ℝ) (v : ZMod L → ℝ) (k l : ZMod L) :
    ‖Wlin s v k l‖ ^ 2 = (1 / (L : ℝ)) ^ 2 * ‖hat v (k - l)‖ ^ 2
      * (4 * s ^ 2 * (cos (ang k) + cos (ang l)) ^ 2) * (2 + 2 * cos (ang k + ang l)) := by
  have h : ‖ch l + ch (-k)‖ ^ 2 = 2 + 2 * cos (ang k + ang l) := by
    rw [Complex.sq_norm, Complex.normSq_apply, ch_neg, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, ch_re, ch_re, ch_im, ch_im, cos_add]
    linear_combination sin_sq_add_cos_sq (ang k) + sin_sq_add_cos_sq (ang l)
  unfold Wlin That
  simp only [Matrix.of_apply]
  rw [norm_mul, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, h, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, norm_div, norm_one, Complex.norm_natCast]
  ring

/-- Psym at a grid momentum, with the shifted angle written on the grid. -/
lemma Psym_grid (θ s : ℝ) (p : ZMod L) : Psym θ s L (ang p)
    = (1 / L) * ∑ k : ZMod L, G2 θ s (ang (k + p)) (ang k)
      * (4 * s ^ 2 * (cos (ang (k + p)) + cos (ang k)) ^ 2) * (2 + 2 * cos (ang (k + p) + ang k)) := by
  unfold Psym
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : G2 θ s (ang k + ang p) (ang k) = G2 θ s (ang (k + p)) (ang k) := by
    unfold G2 xx; simp only [cos_ang_add]
  have h2 : cos (2 * ang k + ang p) = cos (ang (k + p) + ang k) := by
    rw [← cos_ang_add (k + p) k, show k + p + k = (k + k) + p by ring, cos_ang_add,
      cos_add, cos_add, cos_ang_double]
    have : sin (ang (k + k)) = sin (2 * ang k) := by
      rw [← ch_im, ch_add, Complex.mul_im, ch_re, ch_im, sin_two_mul]; ring
    rw [this]
  rw [h1, h2, cos_ang_add]

lemma Q2_fourier (θ s : ℝ) (v : ZMod L → ℝ) :
    Q2 θ s (Wlin s v) = 1 / (2 * L) * ∑ p, Psym θ s L (ang p) * ‖hat v p‖ ^ 2 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have e : ∑ k, ∑ l, G2 θ s (ang k) (ang l) * ‖Wlin s v k l‖ ^ 2
      = ∑ p, (1 / (L : ℝ)) * Psym θ s L (ang p) * ‖hat v p‖ ^ 2 := by
    rw [Finset.sum_comm]
    have : ∀ l : ZMod L, ∑ k, G2 θ s (ang k) (ang l) * ‖Wlin s v k l‖ ^ 2
        = ∑ p, G2 θ s (ang (l + p)) (ang l) * ‖Wlin s v (l + p) l‖ ^ 2 := fun l =>
      (Fintype.sum_equiv (Equiv.addLeft l) _ _ (fun _ => rfl)).symm
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Psym_grid, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [norm_Wlin, show l + p - l = p by ring]
    ring
  unfold Q2
  rw [e, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

lemma Hsym_neg (μ θ s : ℝ) (p : ZMod L) : Hsym μ θ s L (ang (-p)) = Hsym μ θ s L (ang p) := by
  have hj : jsym μ θ s L (ang (-p)) = jsym μ θ s L (ang p) := by
    unfold jsym; rw [cos_ang_neg]
  have hP : Psym θ s L (ang (-p)) = Psym θ s L (ang p) := by
    rw [Psym_grid, Psym_grid]
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight (-p)) _ _ (fun k => ?_)
    simp only [Equiv.coe_addRight]
    rw [show k + -p + p = k by ring]
    have : G2 θ s (ang (k + -p)) (ang k) = G2 θ s (ang k) (ang (k + -p)) := by
      unfold G2; simp only [mul_comm]
    rw [this, add_comm (cos (ang (k + -p))), add_comm (ang (k + -p))]
  unfold Hsym
  rw [hj, hP]

/-! ## I8 -/
lemma exists_small (K c F o : ℝ) (hK : 0 ≤ K) (hc : 0 < c) (hF : 0 ≤ F) (ho : 0 < o) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ r * K < c ∧ r * F ≤ o / 2 := by
  refine ⟨min 1 (min (c / (2 * (K + 1))) (o / (2 * (F + 1)))),
    lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _, ?_, ?_⟩
  · have h : min 1 (min (c / (2 * (K + 1))) (o / (2 * (F + 1)))) ≤ c / (2 * (K + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right h hK) ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  · have h : min 1 (min (c / (2 * (K + 1))) (o / (2 * (F + 1)))) ≤ o / (2 * (F + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    refine le_trans (mul_le_mul_of_nonneg_right h hF) ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

set_option maxHeartbeats 800000 in
theorem unstable (h1 : TraceFormula) (h4 : LogDetLow) (h5 : Diagonalise) : Unstable := by
  intro μ θ s L _ m _ hθ hL hs _ hH
  have hL3 : 3 ≤ L := by omega
  have hLr : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hs1 := hs.1
  have hs0 : s ≠ 0 := by positivity
  set w : ZMod L → ℝ := fun j => (ch (m * j)).re with hw
  have hwc : ∀ j, (w j : ℂ) = (ch (m * j) + ch (-(m * j))) / 2 := by
    intro j
    rw [hw, ch_neg, Complex.add_conj]
    push_cast
    ring
  have hsupp : ∀ q, q ≠ m → q ≠ -m → hat w q = 0 := by
    intro q hq hq'
    have e : hat w q = ∑ j, (ch (j * (m - q)) + ch (j * (-m - q))) / 2 := by
      unfold hat
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hwc, show j * (m - q) = m * j + -(j * q) by ring,
        show j * (-m - q) = -(m * j) + -(j * q) by ring, ch_add, ch_add]
      ring
    rw [e, ← Finset.sum_div, Finset.sum_add_distrib, sum_ch, sum_ch, if_neg, if_neg]
    · simp
    · intro h; exact hq' (by linear_combination -h)
    · intro h; exact hq (by linear_combination -h)
  have hNN : 0 < NN w := by
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨0, Finset.mem_univ _, ?_⟩
    simp [hw, ch_zero]
  set A := Wlin s w with hA
  set B := That w * That w with hB
  have hneg : Jq μ θ s w + Q2 θ s A < 0 := by
    have e : Jq μ θ s w + Q2 θ s A = 1 / (2 * L) * (Hsym μ θ s L (ang m) * (L * NN w)) := by
      have h0 : ∑ q, ‖hat w q‖ ^ 2 = L * NN w := by
        have h := sum_hat0 w
        simp_rw [hat_mul_neg] at h
        exact_mod_cast h
      rw [hA, Jq_fourier μ θ s w hs0 hs.2, Q2_fourier, ← mul_add, ← Finset.sum_add_distrib, ← h0,
        Finset.mul_sum (a := Hsym μ θ s L (ang m))]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← add_mul]
      change Hsym μ θ s L (ang q) * ‖hat w q‖ ^ 2 = _
      by_cases hq : q = m
      · rw [hq]
      by_cases hq' : q = -m
      · rw [hq', Hsym_neg]
      rw [hsupp q hq hq']
      simp
    rw [e]
    have hLp : (0 : ℝ) < L := by positivity
    exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos hH (mul_pos hLp hNN))
  set F0 : ℝ := ∑ k, ∑ l, (‖A k l‖ + ‖B k l‖) ^ 2 with hF0
  have hF00 : 0 ≤ F0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set C1 : ℝ := 1 / 2 * ∑ k : ZMod L, ∑ l : ZMod L, G2 θ s (ang k) (ang l)
    * (2 * ‖A k l‖ * ‖B k l‖ + ‖B k l‖ ^ 2) with hC1
  have hG : ∀ a b : ℝ, 0 ≤ G2 θ s a b := by
    intro a b
    unfold G2
    refine mul_nonneg (by positivity) (tsum_nonneg fun n => ?_)
    have := om_pos hθ n
    unfold xx
    positivity
  have hC10 : 0 ≤ C1 := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_)
    exact mul_nonneg (hG _ _) (by positivity)
  set Z : ℝ := ∑' n, 1 / om θ n ^ 6 with hZ
  have hZ0 : 0 ≤ Z := tsum_nonneg fun n => by have := om_pos hθ n; positivity
  set K : ℝ := C1 + 2 * θ * (√F0 ^ 3 * Z) with hK
  have hK0 : 0 ≤ K := add_nonneg hC10 (by positivity)
  set c : ℝ := -(Jq μ θ s w + Q2 θ s A) with hc
  have hc0 : 0 < c := by linarith
  have hom0 := om_pos hθ 0
  obtain ⟨r, hr0, hr1, hrK, hrF⟩ := exists_small K c (√F0) (om θ 0 ^ 2) hK0 hc0 (Real.sqrt_nonneg _)
    (pow_pos hom0 2)
  set v : ZMod L → ℝ := fun j => r * w j with hv
  refine ⟨fun j => s + v j, fun j => ?_, ?_⟩
  · have h : |w j| ≤ 1 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [ch_exp, Complex.norm_exp_ofReal_mul_I]
    have h' := (abs_le.1 h).1
    simp only [hv]
    nlinarith
  have hThat : That v = (r : ℂ) • That w := by
    have : ∀ q, hat v q = (r : ℂ) * hat w q := by
      intro q
      unfold hat
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [hv]; push_cast; ring
    ext k l
    simp only [That, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, this]
    ring
  have hWl : ∀ k l, What s v k l = (r : ℂ) * A k l + (r : ℂ) ^ 2 * B k l := by
    intro k l
    have : Wlin s v = (r : ℂ) • A := by
      ext k l
      simp only [hA, Wlin, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hThat]
      ring
    unfold What
    rw [this, hThat, Matrix.smul_mul, Matrix.mul_smul, ← hB]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hnW : ∀ k l, ‖What s v k l‖ ≤ r * ‖A k l‖ + r ^ 2 * ‖B k l‖ := by
    intro k l
    rw [hWl]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hr0.le]
  have hfro : fro (What s v) ≤ (r * √F0) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hF00, hF0]
    unfold fro
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((hnW k l).trans ?_) 2
    rw [mul_add]
    have : r ^ 2 ≤ r := by nlinarith
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right this (norm_nonneg _))
  have hQ : Q2 θ s (What s v) ≤ r ^ 2 * Q2 θ s A + r ^ 3 * C1 := by
    have e : r ^ 2 * Q2 θ s A + r ^ 3 * C1 = 1 / 2 * ∑ k : ZMod L, ∑ l : ZMod L,
        G2 θ s (ang k) (ang l) * (r ^ 2 * ‖A k l‖ ^ 2 + r ^ 3 * (2 * ‖A k l‖ * ‖B k l‖ + ‖B k l‖ ^ 2)) := by
      unfold Q2
      rw [hC1, show ∀ X Y : ℝ, r ^ 2 * (1 / 2 * X) + r ^ 3 * (1 / 2 * Y) = 1 / 2 * (r ^ 2 * X + r ^ 3 * Y)
        from fun X Y => by ring]
      congr 1
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    unfold Q2
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left ?_ (hG _ _)) (by norm_num)
    refine (pow_le_pow_left₀ (norm_nonneg _) (hnW k l) 2).trans ?_
    have h34 : r ^ 4 ≤ r ^ 3 := pow_le_pow_of_le_one hr0.le hr1 (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right h34 (sq_nonneg ‖B k l‖)]
  have hfro4 : ∀ n, fro (What s v) ≤ (om θ n ^ 2) ^ 2 / 4 := by
    intro n
    have h : r * √F0 ≤ om θ n ^ 2 / 2 := by
      have := pow_le_pow_left₀ hom0.le (om_mono hθ n) 2
      linarith
    refine hfro.trans ?_
    have := pow_le_pow_left₀ (mul_nonneg hr0.le (Real.sqrt_nonneg _)) h 2
    linarith
  have hsq : √(fro (What s v)) ≤ r * √F0 := by
    have h := Real.sqrt_le_sqrt hfro
    rwa [Real.sqrt_sq (mul_nonneg hr0.le (Real.sqrt_nonneg _))] at h
  obtain ⟨hsum, hF⟩ := diff h1 h5 (μ := μ) (s := s) hθ hL3 v
  set W := What s v with hW
  set Qd : ℕ → ℝ := fun n => ∑ k, ∑ l, ‖W k l‖ ^ 2 / (DD θ s L n k * DD θ s L n l) with hQd
  set e6 : ℝ := (r * √F0) ^ 3 with he6
  have hQs : ∀ k l : ZMod L, Summable (fun n => ‖W k l‖ ^ 2 / (DD θ s L n k * DD θ s L n l)) := by
    intro k l
    simp_rw [div_eq_mul_one_div (‖W k l‖ ^ 2)]
    exact (summable_inv2 hθ s k l).mul_left _
  have hQsum : Summable Qd := summable_sum fun k _ => summable_sum fun l _ => hQs k l
  have hLs := summable_Lin hθ s W
  have h6 : Summable (fun n => e6 * (1 / om θ n ^ 6)) := (summable_om hθ 6 (by norm_num)).mul_left _
  have hb : ∀ n, Lin θ s W n - 1 / 2 * Qd n - e6 * (1 / om θ n ^ 6) ≤ Del θ s v n := by
    intro n
    have hc : 0 < om θ n ^ 2 := pow_pos (om_pos hθ n) 2
    have h := herm_pd h5 (s := s) hθ hL3 v n
    have hlow := h4 (ZMod L) (DD θ s L n) W (om θ n ^ 2) hc (DD_ge θ s n) h.1 (hfro4 n)
    have h3 : (√(fro W) / om θ n ^ 2) ^ 3 ≤ e6 * (1 / om θ n ^ 6) := by
      rw [div_pow, ← pow_mul, show 2 * 3 = 6 by norm_num, ← div_eq_mul_one_div, he6]
      have := om_pos hθ n
      gcongr
    unfold Del Lin
    rw [← hW]
    simp only [hQd]
    linarith
  have hsub : Summable (fun n => Lin θ s W n - 1 / 2 * Qd n) := hLs.sub (hQsum.mul_left _)
  have hle := Summable.tsum_le_tsum hb (hsub.sub h6) hsum
  rw [Summable.tsum_sub hsub h6, Summable.tsum_sub hLs (hQsum.mul_left _), tsum_mul_left,
    tsum_mul_left, ← hZ] at hle
  have hQ2 : Q2 θ s W = θ * ∑' n, Qd n := by
    unfold Q2
    simp only [hQd]
    rw [Summable.tsum_finsetSum (fun k _ => summable_sum fun l _ => hQs k l), Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Summable.tsum_finsetSum (fun l _ => hQs k l), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp_rw [div_eq_mul_one_div (‖W k l‖ ^ 2)]
    rw [tsum_mul_left]
    unfold G2 DD
    ring
  have hid := linear_identity hθ hs v
  rw [← hW] at hid
  have hJ : Jq μ θ s v = r ^ 2 * Jq μ θ s w := by
    have a1 : NN v = r ^ 2 * NN w := by
      unfold NN
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [hv]; ring
    have a2 : PP v = r ^ 2 * PP w := by
      unfold PP
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [hv]; ring
    rw [Jq_eq μ θ s v hs0 hs.2, Jq_eq μ θ s w hs0 hs.2, a1, a2]
    ring
  have hup : freeEnergy μ θ (fun j => s + v j) - freeEnergy μ θ (fun _ : ZMod L => s)
      ≤ Jq μ θ s v + Q2 θ s W + 2 * θ * (e6 * Z) := by
    rw [hF, hQ2]
    have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * θ)
    linear_combination this + hid
  have hfin : Jq μ θ s v + Q2 θ s W + 2 * θ * (e6 * Z) ≤ r ^ 2 * (r * K - c) := by
    have e : r ^ 2 * (r * K - c) = r ^ 2 * Jq μ θ s w + (r ^ 2 * Q2 θ s A + r ^ 3 * C1)
        + 2 * θ * (e6 * Z) := by
      rw [hK, hc, he6]; ring
    rw [e, hJ]
    linarith
  have hneg' : r ^ 2 * (r * K - c) < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith)
  linarith

end Odd.OddBounds
end

section
namespace Odd.OddCrit
open Real Finset
open Odd

/-- The tanh form of S1 (proved by the OddTanh file). -/
def S1Eq : Prop := ∀ (θ s a : ℝ), 0 < θ → S1 θ s a =
  if 2 * s * Real.cos a = 0 then 1 / (4 * θ) else Real.tanh (2 * s * Real.cos a / (2 * θ)) / (2 * (2 * s * Real.cos a))

/-! ### tanh -/
lemma hasDerivAt_tanh' (x : ℝ) : HasDerivAt Real.tanh (1 / cosh x ^ 2) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (cosh_pos x).ne'
  have e : Real.tanh = fun y => sinh y / cosh y := funext fun y => Real.tanh_eq_sinh_div_cosh y
  rw [e]
  refine h.congr_deriv ?_
  congr 1
  nlinarith [cosh_sq_sub_sinh_sq x]

lemma tanh_mono : Monotone Real.tanh :=
  monotone_of_hasDerivAt_nonneg hasDerivAt_tanh' fun x => by positivity

lemma tanh_nonneg' {x : ℝ} (h : 0 ≤ x) : 0 ≤ Real.tanh x := by
  have := tanh_mono h
  simpa using this

lemma tanh_le_self {x : ℝ} (h : 0 ≤ x) : Real.tanh x ≤ x := by
  have m : Monotone fun y => y - Real.tanh y :=
    monotone_of_hasDerivAt_nonneg (f' := fun y => 1 - 1 / cosh y ^ 2)
      (fun y => (hasDerivAt_id y).sub (hasDerivAt_tanh' y)) fun y => by
        have h1 : 1 ≤ cosh y ^ 2 := by nlinarith [one_le_cosh y]
        have : 1 / cosh y ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
        simp only [Pi.zero_apply]; linarith
  have := m h
  simp at this; linarith

/-- g(c) = tanh(c / t) / c. -/
noncomputable def gg (c t : ℝ) : ℝ := Real.tanh (c / t) / c

lemma gg_neg (c t : ℝ) : gg (-c) t = gg c t := by
  unfold gg; rw [neg_div, Real.tanh_neg, neg_div_neg_eq]

lemma gg_abs (c t : ℝ) : gg |c| t = gg c t := by
  rcases abs_choice c with h | h <;> rw [h]
  exact gg_neg c t

lemma gg_nonneg (c : ℝ) {t : ℝ} (ht : 0 < t) : 0 ≤ gg c t := by
  rw [← gg_abs]
  exact div_nonneg (tanh_nonneg' (by positivity)) (abs_nonneg _)

lemma gg_le (c : ℝ) {t : ℝ} (ht : 0 < t) : gg c t ≤ 1 / t := by
  rw [← gg_abs]
  unfold gg
  rcases eq_or_lt_of_le (abs_nonneg c) with h | h
  · rw [← h]; simp; exact ht.le
  · rw [div_le_iff₀ h]
    refine le_trans (tanh_le_self (by positivity)) (le_of_eq (by ring))

lemma hasDerivAt_gg {c t : ℝ} (hc : c ≠ 0) (ht : t ≠ 0) :
    HasDerivAt (gg c) (-(1 / cosh (c / t) ^ 2) / t ^ 2) t := by
  have h1 : HasDerivAt (fun u : ℝ => c / u) (-c / t ^ 2) t := by
    have := (hasDerivAt_const t c).div (hasDerivAt_id t) ht
    refine this.congr_deriv ?_
    simp
  have h2 := ((hasDerivAt_tanh' (c / t)).comp t h1).div_const c
  refine h2.congr_deriv ?_
  field_simp

/-- t * tanh(c / t) increases with t. -/
lemma t_tanh_mono {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 < a) (hab : a ≤ b) :
    a * Real.tanh (c / a) ≤ b * Real.tanh (c / b) := by
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun u => u * Real.tanh (c / u))
      (Real.tanh (c / t) - (c / t) / cosh (c / t) ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ => c / u) (-c / t ^ 2) t := by
      have := (hasDerivAt_const t c).div (hasDerivAt_id t) ht.ne'
      refine this.congr_deriv ?_
      simp
    have h2 := (hasDerivAt_id t).mul ((hasDerivAt_tanh' (c / t)).comp t h1)
    refine h2.congr_deriv ?_
    simp only [id, Function.comp]
    field_simp
    ring
  have m : MonotoneOn (fun u => u * Real.tanh (c / u)) (Set.Ioi 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (f' := fun t => Real.tanh (c / t) - (c / t) / cosh (c / t) ^ 2)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      exact (hd t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have hy : 0 ≤ c / t := div_nonneg hc (le_of_lt ht)
      have h3 : c / t ≤ sinh (c / t) * cosh (c / t) := by
        have h4 : 2 * (c / t) ≤ sinh (2 * (c / t)) := self_le_sinh_iff.2 (by positivity)
        rw [sinh_two_mul] at h4; linarith
      have h5 := cosh_pos (c / t)
      have e : Real.tanh (c / t) - (c / t) / cosh (c / t) ^ 2 =
          (sinh (c / t) * cosh (c / t) - c / t) / cosh (c / t) ^ 2 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        generalize c / t = y at h5 ⊢
        field_simp
      rw [e]
      exact div_nonneg (by linarith) (by positivity)
  exact m ha (lt_of_lt_of_le ha hab) hab

/-! ### frequency sums -/
noncomputable def ww (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 2
lemma ww_pos (n : ℕ) : 0 < ww n := by unfold ww; positivity
lemma ww_le_one (n : ℕ) : ww n ≤ 1 := by
  unfold ww
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith
lemma ww_summable : Summable ww := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
  refine h.congr fun n => ?_
  unfold ww; push_cast; rfl
noncomputable def ZZ : ℝ := ∑' n, ww n
lemma ZZ_nonneg : 0 ≤ ZZ := tsum_nonneg fun n => (ww_pos n).le

/-- One propagator. -/
noncomputable def uu (θ y : ℝ) (n : ℕ) : ℝ := 1 / (y ^ 2 + om θ n ^ 2)

lemma om_pos {θ : ℝ} (h : 0 < θ) (n : ℕ) : 0 < om θ n := by
  unfold om; have := pi_pos; positivity
lemma uu_pos {θ : ℝ} (h : 0 < θ) (y : ℝ) (n : ℕ) : 0 < uu θ y n := by
  have := om_pos h n; unfold uu; positivity

lemma uu_le {t0 θ : ℝ} (h0 : 0 < t0) (h : t0 ≤ θ) (y : ℝ) (n : ℕ) : uu θ y n ≤ ww n / t0 ^ 2 := by
  have h1 : ((n : ℝ) + 1) * t0 ≤ om θ n := by
    unfold om
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h2 : (n : ℝ) + 1 ≤ (2 * n + 1) * π := by nlinarith [pi_gt_three]
    exact mul_le_mul h2 h h0.le (le_trans (by positivity) h2)
  have h3 : (((n : ℝ) + 1) * t0) ^ 2 ≤ y ^ 2 + om θ n ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith [sq_nonneg y]
  have e : ww n / t0 ^ 2 = 1 / (((n : ℝ) + 1) * t0) ^ 2 := by
    unfold ww; rw [mul_pow, div_div]
  rw [e]
  exact one_div_le_one_div_of_le (by positivity) h3

lemma uu_summable {θ : ℝ} (h : 0 < θ) (y : ℝ) : Summable (uu θ y) :=
  Summable.of_nonneg_of_le (fun n => (uu_pos h y n).le) (fun n => uu_le h le_rfl y n)
    (ww_summable.div_const _)

lemma uu2_le {t0 θ : ℝ} (h0 : 0 < t0) (h : t0 ≤ θ) (y z : ℝ) (n : ℕ) :
    uu θ y n * uu θ z n ≤ ww n / t0 ^ 4 := by
  have hθ : 0 < θ := lt_of_lt_of_le h0 h
  have h1 := uu_le h0 h y n
  have h2 : uu θ z n ≤ 1 / t0 ^ 2 :=
    le_trans (uu_le h0 h z n) (div_le_div_of_nonneg_right (ww_le_one n) (by positivity))
  refine le_trans (mul_le_mul h1 h2 (uu_pos hθ z n).le (div_nonneg (ww_pos n).le (by positivity))) (le_of_eq ?_)
  field_simp

lemma uu2_summable {θ : ℝ} (h : 0 < θ) (y z : ℝ) : Summable fun n => uu θ y n * uu θ z n :=
  Summable.of_nonneg_of_le (fun n => (mul_pos (uu_pos h y n) (uu_pos h z n)).le) (fun n => uu2_le h le_rfl y z n)
    (ww_summable.div_const _)

noncomputable def s1y (θ y : ℝ) : ℝ := 2 * θ * ∑' n, uu θ y n
noncomputable def G0 (θ y z : ℝ) : ℝ := ∑' n, uu θ y n * uu θ z n

lemma S1_s1y (θ s a : ℝ) : S1 θ s a = s1y θ (2 * s * cos a) := rfl
lemma G2_G0 (θ s a b : ℝ) : G2 θ s a b = 2 * θ * G0 θ (2 * s * cos a) (2 * s * cos b) := by
  unfold G2 G0 uu xx
  congr 1
  exact tsum_congr fun n => by rw [one_div_mul_one_div]

lemma G0_nonneg {θ : ℝ} (h : 0 < θ) (y z : ℝ) : 0 ≤ G0 θ y z :=
  tsum_nonneg fun n => (mul_pos (uu_pos h y n) (uu_pos h z n)).le

lemma G0_le {t0 θ : ℝ} (h0 : 0 < t0) (h : t0 ≤ θ) (y z : ℝ) : G0 θ y z ≤ ZZ / t0 ^ 4 := by
  have hθ : 0 < θ := lt_of_lt_of_le h0 h
  unfold G0 ZZ
  rw [← tsum_div_const]
  exact (uu2_summable hθ y z).tsum_le_tsum (fun n => uu2_le h0 h y z n) (ww_summable.div_const _)

lemma s1y_nonneg {θ : ℝ} (h : 0 < θ) (y : ℝ) : 0 ≤ s1y θ y :=
  mul_nonneg (by positivity) (tsum_nonneg fun n => (uu_pos h y n).le)

lemma s1y_sub {θ : ℝ} (h : 0 < θ) (y z : ℝ) :
    s1y θ y - s1y θ z = (z ^ 2 - y ^ 2) * (2 * θ * G0 θ y z) := by
  have e : ∑' n, uu θ y n - ∑' n, uu θ z n = (z ^ 2 - y ^ 2) * G0 θ y z := by
    unfold G0
    rw [← (uu_summable h y).tsum_sub (uu_summable h z), ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have hw := om_pos h n
    have h1 : 0 < y ^ 2 + om θ n ^ 2 := by positivity
    have h2 : 0 < z ^ 2 + om θ n ^ 2 := by positivity
    unfold uu
    field_simp
    ring
  unfold s1y
  rw [← mul_sub, e]; ring

/-- The per-momentum term of the difference-quotient form. -/
noncomputable def TT (θ y z : ℝ) : ℝ := s1y θ y + s1y θ z - (y + z) ^ 2 * (2 * θ * G0 θ y z)

lemma TT_quot {θ : ℝ} (h : 0 < θ) (y z : ℝ) (hyz : y - z ≠ 0) :
    TT θ y z = 2 * (y * s1y θ y - z * s1y θ z) / (y - z) := by
  have e := s1y_sub h y z
  rw [eq_div_iff hyz]
  unfold TT
  linear_combination (-(y + z)) * e

lemma G0_cont {θ : ℝ} (h : 0 < θ) (z : ℝ) : Continuous fun y => G0 θ y z := by
  unfold G0
  refine continuous_tsum (fun n => ?_) (ww_summable.div_const (θ ^ 4)) (fun n y => ?_)
  · have hw := om_pos h n
    refine Continuous.mul ?_ continuous_const
    exact continuous_const.div (by fun_prop) fun y => by positivity
  · rw [Real.norm_of_nonneg (mul_pos (uu_pos h y n) (uu_pos h z n)).le]
    exact uu2_le h le_rfl y z n

lemma s1y_cont {θ : ℝ} (h : 0 < θ) : Continuous fun y => s1y θ y := by
  unfold s1y
  refine continuous_const.mul ?_
  refine continuous_tsum (fun n => ?_) (ww_summable.div_const (θ ^ 2)) (fun n y => ?_)
  · have hw := om_pos h n
    exact continuous_const.div (by fun_prop) fun y => by positivity
  · rw [Real.norm_of_nonneg (uu_pos h y n).le]
    exact uu_le h le_rfl y n

end Odd.OddCrit

namespace Odd.OddCrit
open Real Finset
open Odd

variable {L : ℕ} [NeZero L]

lemma s1eq : S1Eq := fun θ s a h => Odd.OddTanh.S1_eq θ s a h

/-! ### momenta -/
lemma ang_add (k m : ZMod L) : ∃ z : ℤ, ang (k + m) = ang k + ang m - z * (2 * π) := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  refine ⟨((k.val + m.val) / L : ℕ), ?_⟩
  have h := Nat.mod_add_div (k.val + m.val) L
  unfold ang
  rw [ZMod.val_add]
  generalize (k.val + m.val) % L = a at h ⊢
  generalize (k.val + m.val) / L = b at h ⊢
  have h' : (a : ℝ) + L * b = k.val + m.val := by exact_mod_cast h
  field_simp
  linear_combination h'

lemma sum_zmod_range (f : ℕ → ℝ) : ∑ k : ZMod L, f k.val = ∑ j ∈ range L, f j := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by have := NeZero.ne L; omega⟩
  exact Fin.sum_univ_eq_sum_range f (n + 1)

lemma sum_cos2 (h3 : 3 ≤ L) : ∑ k : ZMod L, cos (2 * ang k) = 0 := by
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  set z : ℂ := Complex.exp (2 * π * Complex.I / L) with hz
  have hp : IsPrimitiveRoot z L := Complex.isPrimitiveRoot_exp L (NeZero.ne L)
  have h1 : z ^ 2 ≠ 1 := hp.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)
  have h2 : ∑ j ∈ range L, (z ^ 2) ^ j = 0 := by
    rw [geom_sum_eq h1, ← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow, sub_self, zero_div]
  have h4 := congrArg Complex.re h2
  rw [Complex.re_sum, Complex.zero_re] at h4
  have h5 := sum_zmod_range (L := L) (fun j => cos (2 * (2 * π * (j : ℝ) / L)))
  unfold ang
  rw [h5, ← h4]
  refine sum_congr rfl fun j _ => ?_
  rw [← pow_mul, hz, ← Complex.exp_nat_mul]
  have e : ((2 * j : ℕ) : ℂ) * (2 * π * Complex.I / L) = ((2 * (2 * π * (j : ℝ) / L) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.exp_ofReal_mul_I_re]

noncomputable def ck (k : ZMod L) : ℝ := cos (ang k)

lemma ck_ne (ho : Odd L) (k : ZMod L) : ck k ≠ 0 := by
  intro h
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne L)
  obtain ⟨z, hz⟩ := cos_eq_zero_iff.1 h
  unfold ang at hz
  have h1 : (4 * (k.val : ℤ) : ℝ) = (((2 * z + 1) * (L : ℤ) : ℤ) : ℝ) := by
    field_simp at hz
    push_cast
    linear_combination hz
  have h2 : 4 * (k.val : ℤ) = (2 * z + 1) * (L : ℤ) := by exact_mod_cast h1
  have h3 : Odd ((2 * z + 1) * (L : ℤ)) := (odd_two_mul_add_one z).mul (by exact_mod_cast ho)
  rw [← h2] at h3
  exact (Int.not_odd_iff_even.2 ⟨2 * (k.val : ℤ), by ring⟩) h3

/-! ### the functions of tau -/
noncomputable def Bt (L : ℕ) [NeZero L] (τ : ℝ) : ℝ := (1 / L) * ∑ k : ZMod L, 2 * ck k ^ 2 * gg (ck k) τ
noncomputable def PT (L : ℕ) [NeZero L] (τ : ℝ) : ℝ := (2 / L) * ∑ k : ZMod L, (1 - 2 * ck k ^ 2) * gg (ck k) τ
noncomputable def cq (k : ZMod L) : ℝ := cos (ang k + (π - π / L))
noncomputable def wt (k : ZMod L) : ℝ := (ck k + cq k) ^ 2 * (2 + 2 * cos (2 * ang k + (π - π / L)))
noncomputable def Pt (L : ℕ) [NeZero L] (τ : ℝ) : ℝ := (8 * τ / L) * ∑ k : ZMod L, wt k * G0 τ (2 * ck k) (2 * cq k)
noncomputable def Phi (L : ℕ) [NeZero L] (τ : ℝ) : ℝ := PT L τ * ((1 + cos (π / L)) / 2) - Pt L τ
noncomputable def sr (μ : ℝ) (L : ℕ) [NeZero L] (τ : ℝ) : ℝ := 1 + Bt L τ / μ

lemma S1_ck (ho : Odd L) {θ s : ℝ} (hθ : 0 < θ) (hs : 0 < s) (k : ZMod L) :
    S1 θ s (ang k) = gg (ck k) (θ / s) / (4 * s) := by
  have hc := ck_ne ho k
  rw [s1eq θ s _ hθ]
  unfold ck at hc ⊢
  have h : 2 * s * cos (ang k) ≠ 0 := mul_ne_zero (by positivity) hc
  rw [if_neg h]
  unfold gg
  have e : 2 * s * cos (ang k) / (2 * θ) = cos (ang k) / (θ / s) := by field_simp
  rw [e]; field_simp; ring

lemma cos2_ck (k : ZMod L) : cos (2 * ang k) = 2 * ck k ^ 2 - 1 := cos_two_mul _

lemma Bt_al (ho : Odd L) {θ s : ℝ} (hθ : 0 < θ) (hs : 0 < s) :
    4 * s * (al θ s L + be θ s L) = Bt L (θ / s) := by
  unfold al be Bt
  rw [← mul_add, ← sum_add_distrib, mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [S1_ck ho hθ hs, cos2_ck]
  field_simp
  ring

lemma PT_be (ho : Odd L) {θ s : ℝ} (hθ : 0 < θ) (hs : 0 < s) :
    PT L (θ / s) = -(8 * s * be θ s L) := by
  unfold be PT
  rw [show -(8 * s * ((1 / (L : ℝ)) * ∑ k : ZMod L, cos (2 * ang k) * S1 θ s (ang k)))
    = (2 / (L : ℝ)) * ((-4 * s) * ∑ k : ZMod L, cos (2 * ang k) * S1 θ s (ang k)) by ring, mul_sum _ _ (-4 * s)]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [S1_ck ho hθ hs, cos2_ck]
  field_simp
  ring

lemma om_scale (θ s : ℝ) (hs : s ≠ 0) (n : ℕ) : om θ n = s * om (θ / s) n := by
  unfold om; field_simp

lemma Pt_Psym {θ s : ℝ} (hθ : 0 < θ) (hs : 0 < s) :
    s * Psym θ s L (π - π / L) = Pt L (θ / s) := by
  unfold Psym Pt
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have e : G2 θ s (ang k + (π - π / L)) (ang k) = 2 * (θ / s) * G0 (θ / s) (2 * ck k) (2 * cq k) / s ^ 3 := by
    rw [G2_G0]
    have : G0 θ (2 * s * cos (ang k + (π - π / L))) (2 * s * cos (ang k))
        = G0 (θ / s) (2 * ck k) (2 * cq k) / s ^ 4 := by
      unfold G0
      rw [← tsum_div_const]
      refine tsum_congr fun n => ?_
      have hw := om_pos (div_pos hθ hs) n
      unfold uu ck cq
      rw [om_scale θ s hs.ne' n]
      have h1 : 0 < (2 * cos (ang k)) ^ 2 + om (θ / s) n ^ 2 := by positivity
      have h2 : 0 < (2 * cos (ang k + (π - π / L))) ^ 2 + om (θ / s) n ^ 2 := by positivity
      have e1 : (2 * s * cos (ang k)) ^ 2 + (s * om (θ / s) n) ^ 2
          = s ^ 2 * ((2 * cos (ang k)) ^ 2 + om (θ / s) n ^ 2) := by ring
      have e2 : (2 * s * cos (ang k + (π - π / L))) ^ 2 + (s * om (θ / s) n) ^ 2
          = s ^ 2 * ((2 * cos (ang k + (π - π / L))) ^ 2 + om (θ / s) n ^ 2) := by ring
      rw [e1, e2]
      field_simp
    rw [this]
    field_simp
  rw [e]
  unfold wt ck cq
  field_simp
  ring

/-! ### identities on the ray -/
lemma ray_tau (ho : Odd L) {μ θ s : ℝ} (hμ : 0 < μ) (hθ : 0 < θ) (hr : IsRay μ θ L s) :
    s = sr μ L (θ / s) ∧ θ = θ / s * sr μ L (θ / s) := by
  have hs : 0 < s := lt_of_lt_of_le one_pos hr.1
  have h : s = sr μ L (θ / s) := by
    unfold sr
    rw [← Bt_al ho hθ hs, ← hr.2]
    field_simp
    ring
  refine ⟨h, ?_⟩
  rw [← h]; field_simp

lemma eps_PT (ho : Odd L) {μ θ s : ℝ} (hθ : 0 < θ) (hr : IsRay μ θ L s) :
    2 * s * eps μ θ s L = PT L (θ / s) - μ := by
  have hs : 0 < s := lt_of_lt_of_le one_pos hr.1
  rw [PT_be ho hθ hs]
  unfold eps
  linear_combination (-1 : ℝ) * hr.2

lemma jsym_pi_sub {μ θ s : ℝ} (hr : IsRay μ θ L s) (x : ℝ) :
    jsym μ θ s L (π - x) = μ / s * (1 - cos x) / 2 - eps μ θ s L * (1 + cos x) := by
  have hs : 0 < s := lt_of_lt_of_le one_pos hr.1
  have e : μ - 4 * al θ s L - 4 * be θ s L = μ / s := by
    rw [eq_div_iff hs.ne']
    linear_combination hr.2
  unfold jsym eps
  rw [cos_pi_sub]
  linear_combination (1 - cos x) / 2 * e

lemma H_Phi (ho : Odd L) {μ θ s : ℝ} (hθ : 0 < θ) (hr : IsRay μ θ L s) :
    s * Hsym μ θ s L (π - π / L) = μ - Phi L (θ / s) := by
  have hs : 0 < s := lt_of_lt_of_le one_pos hr.1
  have h1 := eps_PT ho hθ hr
  unfold Hsym Phi
  rw [mul_add, Pt_Psym hθ hs, jsym_pi_sub hr]
  have e : s * (μ / s * (1 - cos (π / L)) / 2 - eps μ θ s L * (1 + cos (π / L)))
      = μ * (1 - cos (π / L)) / 2 - (PT L (θ / s) - μ) * ((1 + cos (π / L)) / 2) := by
    rw [← h1]; field_simp
  rw [e]; ring

/-! ### bounds -/
lemma Bt_nonneg {τ : ℝ} (h : 0 < τ) : 0 ≤ Bt L τ :=
  mul_nonneg (by positivity) (sum_nonneg fun k _ => mul_nonneg (by positivity) (gg_nonneg _ h))

lemma ck_tanh (c τ : ℝ) : c ^ 2 * gg c τ = |c| * Real.tanh (|c| / τ) := by
  rw [← gg_abs c, ← sq_abs c]
  unfold gg
  rcases eq_or_ne |c| 0 with h | h
  · rw [h]; simp
  · field_simp

lemma Bt_le {τ : ℝ} (h : 0 < τ) : Bt L τ ≤ 2 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have h1 : ∑ k : ZMod L, 2 * ck k ^ 2 * gg (ck k) τ ≤ ∑ _k : ZMod L, (2 : ℝ) := by
    refine sum_le_sum fun k _ => ?_
    rw [mul_assoc, ck_tanh]
    have a : |ck k| ≤ 1 := abs_cos_le_one _
    have b : Real.tanh (|ck k| / τ) ≤ 1 := (Real.tanh_lt_one _).le
    have c : 0 ≤ Real.tanh (|ck k| / τ) := tanh_nonneg' (by positivity)
    nlinarith [abs_nonneg (ck k)]
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h1
  unfold Bt
  rw [one_div_mul_eq_div, div_le_iff₀ hL]
  linarith

lemma tauBt_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : a * Bt L a ≤ b * Bt L b := by
  have key : ∀ t : ℝ, t * Bt L t = (1 / L) * ∑ k : ZMod L, 2 * (t * (|ck k| * Real.tanh (|ck k| / t))) := by
    intro t
    unfold Bt
    rw [mul_left_comm, mul_sum _ _ t]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [← ck_tanh]; ring
  rw [key, key]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (by positivity)
  have := mul_le_mul_of_nonneg_left (t_tanh_mono (abs_nonneg (ck k)) ha hab) (abs_nonneg (ck k))
  nlinarith

lemma Theta_mono {μ a b : ℝ} (hμ : 0 < μ) (ha : 0 < a) (hab : a < b) : a * sr μ L a < b * sr μ L b := by
  have h := div_le_div_of_nonneg_right (tauBt_mono (L := L) ha hab.le) hμ.le
  have e : ∀ t : ℝ, t * sr μ L t = t + t * Bt L t / μ := fun t => by unfold sr; ring
  rw [e, e]; linarith

lemma sr_bounds {μ τ : ℝ} (hμ : 0 < μ) (h : 0 < τ) : 1 ≤ sr μ L τ ∧ sr μ L τ ≤ 1 + 2 / μ := by
  have h1 := Bt_nonneg (L := L) h
  have h2 := Bt_le (L := L) h
  unfold sr
  constructor
  · have := div_nonneg h1 hμ.le; linarith
  · have := div_le_div_of_nonneg_right h2 hμ.le; linarith

lemma PT_le (h3 : 3 ≤ L) {τ : ℝ} (h : 0 < τ) : PT L τ ≤ 1 / τ := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have h1 : ∑ k : ZMod L, (1 - 2 * ck k ^ 2) * gg (ck k) τ ≤ ∑ k : ZMod L, (1 / τ) * ((1 - cos (2 * ang k)) / 2) := by
    refine sum_le_sum fun k _ => ?_
    have e : (1 - cos (2 * ang k)) / 2 = 1 - ck k ^ 2 := by rw [cos2_ck]; ring
    rw [e]
    have a := gg_nonneg (ck k) h
    have b := gg_le (ck k) h
    have c : ck k ^ 2 ≤ 1 := by
      have := abs_cos_le_one (ang k)
      rw [← sq_abs]; unfold ck; nlinarith [abs_nonneg (cos (ang k))]
    have d : 0 ≤ 1 / τ := by positivity
    rcases le_total 0 (1 - 2 * ck k ^ 2) with s | s
    · nlinarith [mul_le_mul_of_nonneg_left b s, mul_nonneg d (sq_nonneg (ck k))]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg s a, mul_nonneg d (sub_nonneg.2 c)]
  have h2 : ∑ k : ZMod L, (1 / τ) * ((1 - cos (2 * ang k)) / 2) = (1 / τ) * (L / 2) := by
    rw [← mul_sum, ← sum_div, sum_sub_distrib, sum_cos2 h3, sum_const, card_univ, ZMod.card]
    simp
  rw [h2] at h1
  unfold PT
  refine le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) (le_of_eq ?_)
  field_simp

end Odd.OddCrit

namespace Odd.OddCrit
open Real Finset
open Odd

variable {L : ℕ} [NeZero L]

/-! ### (b) the logarithmic lower bound near tau = 0 -/
lemma DD_nonneg {τ : ℝ} (h : 0 < τ) (a b : ℝ) : 0 ≤ TT τ a b := by
  have hq : ∀ y z : ℝ, y - z ≠ 0 → 0 ≤ TT τ y z := by
    intro y z hyz
    rcases eq_or_ne (y + z) 0 with h0 | h0
    · unfold TT
      rw [h0]
      have := s1y_nonneg h y
      have := s1y_nonneg h z
      nlinarith
    · rw [TT_quot h y z hyz]
      have e : ∀ w : ℝ, w * s1y τ w = Real.tanh (w / (2 * τ)) / 2 := by
        intro w
        have h1 := s1eq τ (1 / 2) 0 h
        have h2 := s1eq τ (w / 2) 0 h
        rw [S1_s1y, cos_zero] at h2
        have e2 : 2 * (w / 2) * 1 = w := by ring
        rw [e2] at h2
        rw [h2]
        split_ifs with hw
        · rw [hw]; simp
        · field_simp
      rw [e, e]
      have key : ∀ u v : ℝ, v < u → 0 ≤ 2 * (Real.tanh (u / (2 * τ)) / 2 - Real.tanh (v / (2 * τ)) / 2) / (u - v) := by
        intro u v huv
        have := tanh_mono (div_le_div_of_nonneg_right huv.le (by positivity : (0:ℝ) ≤ 2 * τ))
        exact div_nonneg (by linarith) (by linarith)
      rcases lt_or_gt_of_ne hyz with c | c
      · have := key z y (by linarith)
        rw [← neg_div_neg_eq]
        refine le_trans this (le_of_eq ?_)
        congr 1 <;> ring
      · exact key y z (by linarith)
  rcases eq_or_ne (a - b) 0 with hab | hab
  · have e : a = b := by linarith
    subst e
    have hc : Continuous fun x => TT τ x a := by
      unfold TT
      have := s1y_cont h
      have := G0_cont h a
      fun_prop
    have ht : Filter.Tendsto (fun x => TT τ x a) (nhdsWithin a (Set.Ioi a)) (nhds (TT τ a a)) :=
      (hc.tendsto a).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have : a < x := hx
    exact hq x a (by linarith)
  · exact hq a b hab

noncomputable def RR (τ : ℝ) (k : ZMod L) : ℝ :=
  (2 + 2 * cos (2 * ang k + (π - π / L))) * TT τ (2 * cq k) (2 * ck k)

lemma Phi_sum (ho : Odd L) {τ : ℝ} (h : 0 < τ) :
    (1 / L) * ∑ k : ZMod L, RR τ k = Bt L τ + Phi L τ := by
  obtain ⟨r, hr⟩ := ho
  have ho : Odd L := ⟨r, hr⟩
  have hLr : (L : ℝ) = 2 * r + 1 := by exact_mod_cast hr
  have hL : (0 : ℝ) < L := by rw [hLr]; positivity
  have hang : ang ((r : ℕ) : ZMod L) = π - π / L := by
    unfold ang
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    field_simp
    rw [hLr]; ring
  set q : ℝ := π - π / L with hq
  set S : ZMod L → ℝ := fun k => s1y τ (2 * ck k) with hS
  have hshift : ∀ k : ZMod L, s1y τ (2 * cq k) = S (k + (r : ZMod L)) := by
    intro k
    obtain ⟨z, hz⟩ := ang_add k (r : ZMod L)
    rw [hS]
    simp only [ck, cq]
    rw [hz, hang, cos_sub_int_mul_two_pi]
  have hsum : ∑ k : ZMod L, (2 + 2 * cos (2 * ang k + q)) * (s1y τ (2 * cq k) + s1y τ (2 * ck k))
      = ∑ k : ZMod L, (4 + 4 * cos (2 * ang k) * cos q) * S k := by
    have h1 : ∑ k : ZMod L, (2 + 2 * cos (2 * ang k + q)) * s1y τ (2 * cq k)
        = ∑ k : ZMod L, (2 + 2 * cos (2 * ang k - q)) * S k := by
      refine Fintype.sum_equiv (Equiv.addRight (r : ZMod L)) _ _ fun k => ?_
      rw [hshift k]
      simp only [Equiv.coe_addRight]
      congr 3
      obtain ⟨z, hz⟩ := ang_add k (r : ZMod L)
      rw [hz, hang]
      have e : 2 * (ang k + q - z * (2 * π)) - q = 2 * ang k + q - (2 * z : ℤ) * (2 * π) := by push_cast; ring
      rw [e, cos_sub_int_mul_two_pi]
    simp only [mul_add]
    rw [sum_add_distrib, h1, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [hS]
    rw [cos_add, cos_sub]
    ring
  have hP : Pt L τ = 1 * Psym τ 1 L q := by
    have := Pt_Psym (L := L) h one_pos
    rw [div_one] at this
    exact this.symm
  have hsplit : ∑ k : ZMod L, RR τ k
      = ∑ k : ZMod L, (2 + 2 * cos (2 * ang k + q)) * (s1y τ (2 * cq k) + s1y τ (2 * ck k))
        - ∑ k : ZMod L, G2 τ 1 (ang k + q) (ang k) * (4 * (1:ℝ) ^ 2 * (cos (ang k + q) + cos (ang k)) ^ 2) *
            (2 + 2 * cos (2 * ang k + q)) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    unfold RR TT
    rw [G2_G0]
    simp only [mul_one, ck, cq, ← hq]
    ring
  have hab : ∑ k : ZMod L, (4 + 4 * cos (2 * ang k) * cos q) * S k
      = L * (4 * al τ 1 L - 4 * be τ 1 L * cos (π / L)) := by
    have e1 : ∀ k : ZMod L, S1 τ 1 (ang k) = S k := by
      intro k; rw [S1_s1y, mul_one]; rfl
    have e2 : cos q = -cos (π / L) := cos_pi_sub _
    unfold al be
    simp only [e1, e2]
    have e3 : ∑ k : ZMod L, (4 + 4 * cos (2 * ang k) * -cos (π / L)) * S k
        = 4 * ∑ k : ZMod L, S k - 4 * cos (π / L) * ∑ k : ZMod L, cos (2 * ang k) * S k := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [e3]; field_simp
  have hbt := Bt_al (L := L) ho h (s := 1) one_pos
  have hpt := PT_be (L := L) ho h (s := 1) one_pos
  rw [div_one] at hbt hpt
  rw [hsplit, hsum, hab, mul_sub, ← mul_assoc, one_div_mul_cancel hL.ne', one_mul]
  unfold Phi
  rw [hP, hpt, ← hbt]
  unfold Psym
  ring

lemma RR_nonneg {τ : ℝ} (h : 0 < τ) (k : ZMod L) : 0 ≤ RR τ k := by
  unfold RR
  refine mul_nonneg ?_ (DD_nonneg h _ _)
  have := neg_one_le_cos (2 * ang k + (π - π / L))
  linarith

lemma two_thirds_le_tanh_one : (2 : ℝ) / 3 ≤ Real.tanh 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, le_div_iff₀ (cosh_pos 1), sinh_eq, cosh_eq]
  have h1 := exp_one_gt_d9
  have h2 : exp 1 * exp (-1) = 1 := by rw [← exp_add]; simp
  have h3 := exp_pos (-1)
  nlinarith

lemma good_term {τ P η : ℝ} (hτ : 0 < τ) (hη : 0 ≤ η) (hηP : η ≤ P) (hP : P ≤ π / 6) (hηs : η ≤ π / 6)
    (hv : τ ≤ sin (P - η)) (σ c c' : ℝ) (hσ : σ = 1 ∨ σ = -1) (hc : c = σ * sin (P + η))
    (hc' : c' = -(σ * sin (P - η))) :
    1 / P ≤ (4 * cos P ^ 2) * TT τ (2 * c') (2 * c) := by
  have hpi := pi_pos
  set u := sin (P + η) with hu
  set v := sin (P - η) with hvv
  have hvpos : 0 < v := lt_of_lt_of_le hτ hv
  have huv : u + v = 2 * sin P * cos η := by
    rw [hu, hvv, sin_add, sin_sub]; ring
  have huv' : u - v = 2 * cos P * sin η := by
    rw [hu, hvv, sin_add, sin_sub]; ring
  have hPpos : 0 < P := by
    by_contra hc0
    have : P = 0 := by linarith
    have : η = 0 := by linarith
    rw [hvv] at hvpos
    simp [*] at hvpos
  have hsP : 0 < sin P := sin_pos_of_pos_of_lt_pi hPpos (by linarith)
  have hle : v ≤ u := by
    have h1 : 0 ≤ cos P := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    have h2 : 0 ≤ sin η := sin_nonneg_of_nonneg_of_le_pi hη (by linarith)
    nlinarith [mul_nonneg h1 h2]
  have hupos : 0 < u := lt_of_lt_of_le hvpos hle
  have e : TT τ (2 * c') (2 * c) = (Real.tanh (u / τ) + Real.tanh (v / τ)) / (2 * (u + v)) := by
    have hy : ∀ w : ℝ, w ≠ 0 → w * s1y τ w = Real.tanh (w / (2 * τ)) / 2 := by
      intro w hw
      have h2 := s1eq τ (w / 2) 0 hτ
      rw [S1_s1y, cos_zero] at h2
      have e2 : 2 * (w / 2) * 1 = w := by ring
      rw [e2, if_neg hw] at h2
      rw [h2]; field_simp
    have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
    have hc0 : 2 * c ≠ 0 := by rw [hc]; exact mul_ne_zero two_ne_zero (mul_ne_zero hσ0 hupos.ne')
    have hc0' : 2 * c' ≠ 0 := by
      rw [hc']; exact mul_ne_zero two_ne_zero (neg_ne_zero.2 (mul_ne_zero hσ0 hvpos.ne'))
    have hsub : 2 * c' - 2 * c = -(2 * σ * (u + v)) := by rw [hc, hc']; ring
    have hsub0 : 2 * c' - 2 * c ≠ 0 := by
      rw [hsub]
      exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero hσ0) (by positivity))
    have t1 : Real.tanh (2 * c' / (2 * τ)) = -(σ * Real.tanh (v / τ)) := by
      rw [mul_div_mul_left _ _ two_ne_zero, hc']
      rcases hσ with h | h <;> rw [h]
      · rw [one_mul, one_mul, neg_div, Real.tanh_neg]
      · rw [neg_one_mul, neg_neg, neg_one_mul, neg_neg]
    have t2 : Real.tanh (2 * c / (2 * τ)) = σ * Real.tanh (u / τ) := by
      rw [mul_div_mul_left _ _ two_ne_zero, hc]
      rcases hσ with h | h <;> rw [h]
      · rw [one_mul, one_mul]
      · rw [neg_one_mul, neg_one_mul, neg_div, Real.tanh_neg]
    rw [TT_quot hτ _ _ hsub0, hy _ hc0', hy _ hc0, hsub, t1, t2]
    have : u + v ≠ 0 := by positivity
    field_simp
    ring
  rw [e]
  have t1 : (2:ℝ) / 3 ≤ Real.tanh (v / τ) :=
    le_trans two_thirds_le_tanh_one (tanh_mono (by rw [le_div_iff₀ hτ]; linarith))
  have t2 : (2:ℝ) / 3 ≤ Real.tanh (u / τ) :=
    le_trans two_thirds_le_tanh_one (tanh_mono (by rw [le_div_iff₀ hτ]; linarith))
  have hcP : 3 / 4 ≤ cos P ^ 2 := by
    have h1 : cos (π / 6) ≤ cos P := cos_le_cos_of_nonneg_of_le_pi hPpos.le (by linarith) hP
    rw [cos_pi_div_six] at h1
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [div_pow, sq_sqrt (by norm_num)] at h2
    linarith
  have hden : u + v ≤ 2 * P := by
    have h1 := sin_le hPpos.le
    have h2 := cos_le_one η
    rw [huv]
    nlinarith
  have h5 : 1 / (3 * P) ≤ (Real.tanh (u / τ) + Real.tanh (v / τ)) / (2 * (u + v)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h6 : (3:ℝ) * (1 / (3 * P)) ≤ (4 * cos P ^ 2) * ((Real.tanh (u / τ) + Real.tanh (v / τ)) / (2 * (u + v))) :=
    mul_le_mul (by linarith) h5 (by positivity) (by positivity)
  refine le_trans (le_of_eq ?_) h6
  field_simp

lemma log_harmonic (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b + 1) :
    log ((b : ℝ) + 1) - log a ≤ ∑ j ∈ Ico a (b + 1), 1 / (j : ℝ) := by
  have h := sum_Ico_sub (fun j : ℕ => log (j : ℝ)) hab
  push_cast at h
  rw [← h]
  refine sum_le_sum fun j hj => ?_
  have hj1 : 1 ≤ j := le_trans ha (mem_Ico.1 hj).1
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj1
  rw [← log_div (by positivity) hj0.ne']
  refine le_trans (log_le_sub_one_of_pos (by positivity)) (le_of_eq ?_)
  field_simp
  ring

lemma sum_R_lower (ho : Odd L) {τ : ℝ} (hτ : 0 < τ) (J1 J2 : ℕ) (hJ1 : 1 ≤ J1) (hJ : J1 ≤ J2 + 1)
    (hJ2 : 12 * J2 ≤ L) (hL3 : 3 ≤ L) (hτJ : τ * L ≤ J1) :
    (L : ℝ) / (2 * π) * (log ((J2 : ℝ) + 1) - log J1) ≤ ∑ k : ZMod L, RR τ k := by
  obtain ⟨r, hr⟩ := ho
  have hLr : (L : ℝ) = 2 * r + 1 := by exact_mod_cast hr
  have hL : (0 : ℝ) < L := by rw [hLr]; positivity
  have hpi := pi_pos
  obtain ⟨m, ε, hm⟩ : ∃ m ε : ℤ, 2 * m + r = ε * L := by
    rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨-t, 0, by omega⟩
    · refine ⟨t + 1, 1, ?_⟩
      rw [one_mul]; omega
  have hmR : 2 * (m : ℝ) + r = ε * L := by exact_mod_cast hm
  set g : ℕ → ZMod L := fun j => (j : ZMod L) + (m : ZMod L) with hg
  have hmem : ∀ j ∈ Ico J1 (J2 + 1), J1 ≤ j ∧ j ≤ J2 ∧ j < L := by
    intro j hj
    rw [mem_Ico] at hj
    omega
  have hinj : Set.InjOn g (Ico J1 (J2 + 1) : Finset ℕ) := by
    intro a ha b hb hab
    have h1 := (hmem a ha).2.2
    have h2 := (hmem b hb).2.2
    have h3 : (a : ZMod L) = b := add_right_cancel hab
    have h4 := congrArg ZMod.val h3
    rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at h4
  have hterm : ∀ j ∈ Ico J1 (J2 + 1), (L : ℝ) / (2 * π) * (1 / j) ≤ RR τ (g j) := by
    intro j hj
    obtain ⟨a1, a2, a3⟩ := hmem j hj
    have hj1 : (1:ℝ) ≤ j := by exact_mod_cast le_trans hJ1 a1
    set P : ℝ := 2 * π * j / L with hP
    set η : ℝ := π / (2 * L) with hη
    obtain ⟨z, hz⟩ : ∃ z : ℤ, ang (g j) = 2 * π * ((j : ℝ) + m) / L - z * (2 * π) := by
      have h1 : ((((g j).val : ℕ) : ℤ) : ZMod L) = (((j : ℤ) + m : ℤ) : ZMod L) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val, hg]; push_cast; ring
      obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
      refine ⟨c, ?_⟩
      have h2 : (((g j).val : ℕ) : ℝ) = (j : ℝ) + m - L * c := by
        have : (((g j).val : ℕ) : ℤ) = (j : ℤ) + m - L * c := by omega
        exact_mod_cast this
      unfold ang
      rw [h2]; field_simp
    have hp : ang (g j) + (π - π / L) / 2 = P + ((ε : ℝ) * π - z * (2 * π)) := by
      have he : (ε : ℝ) = (2 * m + r) / L := by rw [eq_div_iff hL.ne', hmR]
      rw [hz, hP, he, hLr]
      have : (2 * (r:ℝ) + 1) ≠ 0 := by positivity
      field_simp
      ring
    set n : ℤ := ε - 2 * z with hn
    have hp' : ang (g j) + (π - π / L) / 2 = P + n * π := by
      rw [hp, hn]; push_cast; ring
    have hq2 : (π - π / L) / 2 = π / 2 - η := by rw [hη]; field_simp
    set σ : ℝ := (-1) ^ n with hσ
    have hσ' : σ = 1 ∨ σ = -1 := by
      rcases Int.even_or_odd n with h | h
      · exact Or.inl (by rw [hσ, h.neg_one_zpow])
      · exact Or.inr (by rw [hσ, h.neg_one_zpow])
    have hσ2 : σ ^ 2 = 1 := by rcases hσ' with h | h <;> rw [h] <;> norm_num
    have hc : ck (g j) = σ * sin (P + η) := by
      have e : ang (g j) = (P + η - π / 2) + n * π := by
        have := hp'
        rw [hq2] at this
        linarith
      unfold ck
      rw [e, cos_add_int_mul_pi, cos_sub_pi_div_two]
    have hc' : cq (g j) = -(σ * sin (P - η)) := by
      have e : ang (g j) + (π - π / L) = (P - η + π / 2) + n * π := by
        have := hp'
        rw [hq2] at this
        have e2 : π - π / L = 2 * (π / 2 - η) := by rw [← hq2]; ring
        linarith
      unfold cq
      rw [e, cos_add_int_mul_pi, cos_add_pi_div_two, mul_neg]
    have hjL : 12 * (j : ℝ) ≤ L := by
      have : 12 * j ≤ L := by omega
      exact_mod_cast this
    have hηP : η ≤ P := by
      rw [hη, hP, div_le_div_iff₀ (by positivity) hL]
      nlinarith [mul_nonneg (mul_nonneg hpi.le hL.le) (sub_nonneg.2 hj1)]
    have hPle : P ≤ π / 6 := by
      rw [hP, div_le_div_iff₀ hL (by norm_num)]
      nlinarith
    have hηs : η ≤ π / 6 := by
      rw [hη, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (3:ℝ) ≤ L := by exact_mod_cast hL3
      nlinarith
    have hη0 : 0 ≤ η := by rw [hη]; positivity
    have hv : τ ≤ sin (P - η) := by
      have h1 := mul_le_sin (x := P - η) (by linarith) (by linarith)
      have h2 : 2 / π * (P - η) = (4 * j - 1) / L := by
        rw [hP, hη]; field_simp; ring
      have h3 : τ ≤ (4 * j - 1) / L := by
        rw [le_div_iff₀ hL]
        have : (J1 : ℝ) ≤ j := by exact_mod_cast a1
        linarith
      linarith
    have hgood := good_term hτ hη0 hηP hPle hηs hv σ _ _ hσ' hc hc'
    have hw : 2 + 2 * cos (2 * ang (g j) + (π - π / L)) = 4 * cos P ^ 2 := by
      have e : 2 * ang (g j) + (π - π / L) = 2 * P + (n : ℝ) * (2 * π) := by linarith
      rw [e, cos_add_int_mul_two_pi, cos_two_mul]; ring
    unfold RR
    rw [hw]
    refine le_trans (le_of_eq ?_) hgood
    rw [hP]; field_simp
  calc (L : ℝ) / (2 * π) * (log ((J2 : ℝ) + 1) - log J1)
      ≤ (L : ℝ) / (2 * π) * ∑ j ∈ Ico J1 (J2 + 1), 1 / (j : ℝ) :=
        mul_le_mul_of_nonneg_left (log_harmonic J1 J2 hJ1 hJ) (by positivity)
    _ ≤ ∑ j ∈ Ico J1 (J2 + 1), RR τ (g j) := by
        rw [mul_sum]; exact sum_le_sum hterm
    _ = ∑ k ∈ (Ico J1 (J2 + 1)).image g, RR τ k := (sum_image hinj).symm
    _ ≤ ∑ k : ZMod L, RR τ k :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => RR_nonneg hτ k

noncomputable def tau0 (μ : ℝ) : ℝ := exp (-(2 * π * (μ + 3))) / 24

lemma tau0_pos (μ : ℝ) : 0 < tau0 μ := by unfold tau0; positivity

lemma tau0_le {μ : ℝ} (hμ : 0 < μ) : tau0 μ ≤ 1 / μ ∧ tau0 μ ≤ 1 / 24 := by
  unfold tau0
  have h1 := add_one_le_exp (2 * π * (μ + 3))
  have hpi := pi_gt_three
  have h2 : μ ≤ exp (2 * π * (μ + 3)) := by nlinarith
  have h3 : exp (-(2 * π * (μ + 3))) ≤ 1 / μ := by
    rw [exp_neg, one_div]; exact inv_anti₀ hμ h2
  have h4 : exp (-(2 * π * (μ + 3))) ≤ 1 := by
    rw [exp_le_one_iff, neg_nonpos]; positivity
  constructor
  · have := exp_pos (-(2 * π * (μ + 3))); linarith
  · linarith

lemma Phi_big (ho : Odd L) {μ τ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (hτ0 : τ ≤ tau0 μ)
    (hL1 : 1 ≤ tau0 μ * L) (hL2 : 24 ≤ L) : μ < Phi L τ := by
  have hL : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hpi := pi_pos
  have t0 := tau0_pos μ
  have h24 := (tau0_le hμ).2
  set J1 := ⌈tau0 μ * L⌉₊ with hJ1def
  set J2 := L / 12 with hJ2def
  have a1 : tau0 μ * L ≤ J1 := Nat.le_ceil _
  have a2 : (J1 : ℝ) < tau0 μ * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hJ1 : 1 ≤ J1 := by
    have : (1:ℝ) ≤ J1 := le_trans hL1 a1
    exact_mod_cast this
  have b1 : (L : ℝ) ≤ 12 * ((J2 : ℝ) + 1) := by
    have : L ≤ 12 * (J2 + 1) := by omega
    exact_mod_cast this
  have hJ : J1 ≤ J2 + 1 := by
    have : (J1 : ℝ) ≤ (J2 : ℝ) + 1 := by
      have h5 : tau0 μ * L ≤ L / 24 := by
        have := mul_le_mul_of_nonneg_right h24 hL.le
        linarith
      have h6 : (24:ℝ) ≤ L := by exact_mod_cast hL2
      linarith
    exact_mod_cast this
  have hsum := sum_R_lower ho hτ J1 J2 hJ1 hJ (by omega) (by omega)
    (le_trans (mul_le_mul_of_nonneg_right hτ0 hL.le) a1)
  have hlog : 2 * π * (μ + 3) ≤ log ((J2 : ℝ) + 1) - log J1 := by
    have hJ1p : (0:ℝ) < J1 := by exact_mod_cast hJ1
    rw [← log_div (by positivity) hJ1p.ne']
    have e : 2 * π * (μ + 3) = log (1 / (24 * tau0 μ)) := by
      unfold tau0
      have : 1 / (24 * (exp (-(2 * π * (μ + 3))) / 24)) = exp (2 * π * (μ + 3)) := by
        rw [exp_neg]; field_simp
      rw [this, log_exp]
    rw [e]
    refine log_le_log (by positivity) ?_
    rw [div_le_div_iff₀ (by positivity) hJ1p, one_mul]
    have h7 : (J1 : ℝ) ≤ 2 * tau0 μ * L := by linarith
    have h8 := mul_le_mul_of_nonneg_left b1 (by positivity : (0:ℝ) ≤ 2 * tau0 μ)
    nlinarith
  have h9 : (L : ℝ) * (μ + 3) ≤ ∑ k : ZMod L, RR τ k := by
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left hlog (by positivity)) hsum)
    field_simp
  have h10 : μ + 3 ≤ Bt L τ + Phi L τ := by
    rw [← Phi_sum ho hτ, one_div_mul_eq_div, le_div_iff₀ hL]
    linarith
  have := Bt_le (L := L) hτ
  linarith

end Odd.OddCrit

namespace Odd.OddCrit
open Real Finset
open Odd

variable {L : ℕ} [NeZero L]

/-! ### (c) strict monotonicity -/
noncomputable def cs : ℝ := √2 / 2

lemma cs_facts : 1 / 2 < cs ∧ 2 * cs ^ 2 = 1 := by
  have h : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have h0 := sqrt_nonneg 2
  unfold cs
  constructor
  · nlinarith
  · rw [div_pow, h]; norm_num

lemma gg_diff_anti {c d a b : ℝ} (hc : 0 < c) (hcd : c ≤ d) (ha : 0 < a) (hab : a ≤ b) :
    gg c b - gg d b ≤ gg c a - gg d a := by
  have hd0 : 0 < d := lt_of_lt_of_le hc hcd
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => gg c t - gg d t)
      (-(1 / cosh (c / t) ^ 2) / t ^ 2 - -(1 / cosh (d / t) ^ 2) / t ^ 2) t := fun t ht =>
    (hasDerivAt_gg hc.ne' ht.ne').sub (hasDerivAt_gg hd0.ne' ht.ne')
  have m : AntitoneOn (fun t => gg c t - gg d t) (Set.Ioi 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
      (f' := fun t => -(1 / cosh (c / t) ^ 2) / t ^ 2 - -(1 / cosh (d / t) ^ 2) / t ^ 2)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      exact (hd t ht).hasDerivWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have ht' : (0:ℝ) < t := ht
      have h1 : cosh (c / t) ≤ cosh (d / t) := by
        rw [cosh_le_cosh, abs_of_pos (div_pos hc ht'), abs_of_pos (div_pos hd0 ht')]
        exact div_le_div_of_nonneg_right hcd ht'.le
      have h2 : 1 / cosh (d / t) ^ 2 ≤ 1 / cosh (c / t) ^ 2 :=
        one_div_le_one_div_of_le (pow_pos (cosh_pos _) 2) (pow_le_pow_left₀ (cosh_pos _).le h1 2)
      rw [← sub_div]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  exact m ha (lt_of_lt_of_le ha hab) hab

lemma half_gap {t0 T : ℝ} (h0 : 0 < t0) (hT : t0 ≤ T) : ∃ m0 : ℝ, 0 < m0 ∧ ∀ a b, t0 ≤ a → a ≤ b → b ≤ T →
    m0 * (b - a) ≤ (gg (1/2) a - gg cs a) - (gg (1/2) b - gg cs b) := by
  obtain ⟨hcs, -⟩ := cs_facts
  have hcs0 : (0:ℝ) < cs := by linarith
  set h : ℝ → ℝ := fun t => (1 / cosh ((1/2) / t) ^ 2 - 1 / cosh (cs / t) ^ 2) / t ^ 2 with hh
  have hpos : ∀ t, 0 < t → 0 < h t := by
    intro t ht
    have h1 : cosh ((1/2) / t) < cosh (cs / t) := by
      rw [cosh_lt_cosh, abs_of_pos (by positivity), abs_of_pos (div_pos hcs0 ht)]
      exact div_lt_div_of_pos_right hcs ht
    have h2 : 1 / cosh (cs / t) ^ 2 < 1 / cosh ((1/2) / t) ^ 2 :=
      one_div_lt_one_div_of_lt (pow_pos (cosh_pos _) 2) (pow_lt_pow_left₀ h1 (cosh_pos _).le two_ne_zero)
    exact div_pos (by linarith) (by positivity)
  have hcont : ContinuousOn h (Set.Icc t0 T) := by
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le h0 ht.1).ne'
    apply ContinuousAt.continuousWithinAt
    rw [hh]
    have c1 : ContinuousAt (fun t : ℝ => cosh ((1/2) / t) ^ 2) t :=
      ((continuous_cosh.continuousAt).comp (continuousAt_const.div continuousAt_id ht0)).pow 2
    have c2 : ContinuousAt (fun t : ℝ => cosh (cs / t) ^ 2) t :=
      ((continuous_cosh.continuousAt).comp (continuousAt_const.div continuousAt_id ht0)).pow 2
    exact ((continuousAt_const.div c1 (pow_pos (cosh_pos _) 2).ne').sub
      (continuousAt_const.div c2 (pow_pos (cosh_pos _) 2).ne')).div (continuousAt_id.pow 2) (pow_ne_zero 2 ht0)
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 hT) hcont
  refine ⟨h x, hpos x (lt_of_lt_of_le h0 hx.1), fun a b ha hab hb => ?_⟩
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt (fun t => -(gg (1/2) t - gg cs t) - h x * t) (h t - h x) t := by
    intro t ht
    have d1 := hasDerivAt_gg (c := 1/2) (t := t) (by norm_num) ht.ne'
    have d2 := hasDerivAt_gg (c := cs) (t := t) hcs0.ne' ht.ne'
    have := ((d1.sub d2).neg).sub ((hasDerivAt_id t).const_mul (h x))
    refine this.congr_deriv ?_
    rw [hh]; ring
  have m : MonotoneOn (fun t => -(gg (1/2) t - gg cs t) - h x * t) (Set.Icc t0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t0 T) (f' := fun t => h t - h x)
    · exact fun t ht => (hd t (lt_of_lt_of_le h0 ht.1)).continuousAt.continuousWithinAt
    · intro t ht
      have ht' := interior_subset ht
      exact (hd t (lt_of_lt_of_le h0 ht'.1)).hasDerivWithinAt
    · intro t ht
      have := isMinOn_iff.1 hmin t (interior_subset ht)
      linarith
  have := m ⟨ha, le_trans hab hb⟩ ⟨le_trans ha hab, hb⟩ hab
  simp only at this
  linarith

lemma many_small (hL : 24 ≤ L) :
    (L : ℝ) / 8 ≤ ((univ.filter fun k : ZMod L => |ck k| ≤ 1 / 2).card : ℝ) := by
  have hLp : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hpi := pi_pos
  have h1 : (Ico (L / 6 + 1) (L / 3 + 1)).card ≤ (univ.filter fun k : ZMod L => |ck k| ≤ 1 / 2).card := by
    refine card_le_card_of_injOn (fun j => (j : ZMod L)) (fun j hj => ?_) (fun a ha b hb hab => ?_)
    · rw [coe_Ico, Set.mem_Ico] at hj
      have hjL : j < L := by omega
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      have a1 : (L:ℝ) ≤ 6 * j := by exact_mod_cast (by omega : L ≤ 6 * j)
      have a2 : 3 * (j:ℝ) ≤ L := by exact_mod_cast (by omega : 3 * j ≤ L)
      have b1 : π / 3 ≤ 2 * π * (j:ℝ) / L := by
        rw [div_le_div_iff₀ (by norm_num) hLp]; nlinarith
      have b2 : 2 * π * (j:ℝ) / L ≤ 2 * π / 3 := by
        rw [div_le_div_iff₀ hLp (by norm_num)]; nlinarith
      unfold ck ang
      rw [ZMod.val_natCast_of_lt hjL, abs_le]
      constructor
      · have := cos_le_cos_of_nonneg_of_le_pi (x := 2 * π * (j:ℝ) / L) (y := 2 * π / 3)
          (le_trans (by positivity) b1) (by linarith) b2
        have e : cos (2 * π / 3) = -(1 / 2) := by
          rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
        linarith
      · have := cos_le_cos_of_nonneg_of_le_pi (x := π / 3) (y := 2 * π * (j:ℝ) / L)
          (by positivity) (by linarith) b1
        rwa [cos_pi_div_three] at this
    · rw [coe_Ico, Set.mem_Ico] at ha hb
      have h := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h
  rw [Nat.card_Ico] at h1
  have h2 : L ≤ 8 * (univ.filter fun k : ZMod L => |ck k| ≤ 1 / 2).card := by omega
  have h3 : (L:ℝ) ≤ 8 * ((univ.filter fun k : ZMod L => |ck k| ≤ 1 / 2).card : ℝ) := by exact_mod_cast h2
  linarith

lemma sum_one_sub (h3 : 3 ≤ L) : ∑ k : ZMod L, (1 - 2 * ck k ^ 2) = 0 := by
  have : ∑ k : ZMod L, (1 - 2 * ck k ^ 2) = -∑ k : ZMod L, cos (2 * ang k) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun k _ => by rw [cos2_ck]; ring
  rw [this, sum_cos2 h3, neg_zero]

lemma PT_gap (ho : Odd L) (hL : 24 ≤ L) {a b m0 : ℝ} (ha : 0 < a) (hab : a ≤ b) (hm0 : 0 ≤ m0)
    (hgap : m0 * (b - a) ≤ (gg (1/2) a - gg cs a) - (gg (1/2) b - gg cs b)) :
    m0 / 8 * (b - a) ≤ PT L a - PT L b := by
  have hLp : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨hcs, hcs2⟩ := cs_facts
  have hcs0 : (0:ℝ) < cs := by linarith
  set D : ℝ → ℝ := fun c => (gg c a - gg c b) with hD
  have hsum : PT L a - PT L b = (2 / L) * ∑ k : ZMod L, (1 - 2 * ck k ^ 2) * (D |ck k| - D cs) := by
    unfold PT
    rw [← mul_sub, ← sum_sub_distrib]
    congr 1
    have e : ∑ k : ZMod L, (1 - 2 * ck k ^ 2) * (D |ck k| - D cs)
        = ∑ k : ZMod L, ((1 - 2 * ck k ^ 2) * gg (ck k) a - (1 - 2 * ck k ^ 2) * gg (ck k) b)
          - ∑ k : ZMod L, (1 - 2 * ck k ^ 2) * D cs := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      simp only [hD, gg_abs]; ring
    rw [e, ← sum_mul, sum_one_sub (by omega), zero_mul, sub_zero]
  have hterm : ∀ k : ZMod L, (if |ck k| ≤ 1 / 2 then m0 * (b - a) / 2 else 0)
      ≤ (1 - 2 * ck k ^ 2) * (D |ck k| - D cs) := by
    intro k
    have hc : 0 < |ck k| := abs_pos.2 (ck_ne ho k)
    have hsq : ck k ^ 2 = |ck k| ^ 2 := (sq_abs _).symm
    rw [hsq]
    split_ifs with h
    · have q1 : 1 / 2 ≤ 1 - 2 * |ck k| ^ 2 := by nlinarith
      have q2 := gg_diff_anti hc h ha hab
      have q3 : m0 * (b - a) ≤ D |ck k| - D cs := by
        simp only [hD]; linarith
      have q4 : 0 ≤ m0 * (b - a) := mul_nonneg hm0 (by linarith)
      have := mul_le_mul q1 q3 q4 (by linarith)
      linarith
    · rcases le_total |ck k| cs with c | c
      · have q1 : 0 ≤ 1 - 2 * |ck k| ^ 2 := by nlinarith
        have q2 := gg_diff_anti hc c ha hab
        exact mul_nonneg q1 (by simp only [hD]; linarith)
      · have q1 : 1 - 2 * |ck k| ^ 2 ≤ 0 := by nlinarith
        have q2 := gg_diff_anti hcs0 c ha hab
        exact mul_nonneg_of_nonpos_of_nonpos q1 (by simp only [hD]; linarith)
  have h1 := sum_le_sum (s := (univ : Finset (ZMod L))) fun k _ => hterm k
  rw [← sum_filter, sum_const, nsmul_eq_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right (many_small hL) (show 0 ≤ m0 * (b - a) / 2 from
    div_nonneg (mul_nonneg hm0 (by linarith)) (by norm_num))
  rw [hsum]
  have h3 := mul_le_mul_of_nonneg_left (le_trans h2 h1) (show (0:ℝ) ≤ 2 / L by positivity)
  refine le_trans (le_of_eq ?_) h3
  field_simp

lemma PT_cont (ho : Odd L) : ContinuousOn (PT L) (Set.Ioi 0) := by
  intro t ht
  have ht' : (0:ℝ) < t := ht
  apply ContinuousAt.continuousWithinAt
  unfold PT
  refine continuousAt_const.mul ?_
  refine tendsto_finsetSum _ fun k _ => ?_
  exact continuousAt_const.mul (hasDerivAt_gg (ck_ne ho k) ht'.ne').continuousAt

/-! ### bounds for Pt -/
lemma wt_bounds (k : ZMod L) : 0 ≤ wt k ∧ wt k ≤ 4 * (π / L) ^ 2 := by
  have h1 : 0 ≤ 2 + 2 * cos (2 * ang k + (π - π / L)) := by
    linarith [neg_one_le_cos (2 * ang k + (π - π / L))]
  have h2 : 2 + 2 * cos (2 * ang k + (π - π / L)) ≤ 4 := by
    linarith [cos_le_one (2 * ang k + (π - π / L))]
  have h3 : |ck k + cq k| ≤ π / L := by
    have e : cq k = -cos (ang k - π / L) := by
      unfold cq
      rw [show ang k + (π - π / L) = (ang k - π / L) + π by ring, cos_add_pi]
    have := abs_cos_sub_cos_le (ang k) (ang k - π / L)
    rw [e, ← sub_eq_add_neg]
    refine le_trans this (le_of_eq ?_)
    rw [sub_sub_cancel, abs_of_nonneg (by positivity)]
  have h4 : (ck k + cq k) ^ 2 ≤ (π / L) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  unfold wt
  refine ⟨mul_nonneg (sq_nonneg _) h1, ?_⟩
  refine le_trans (mul_le_mul h4 h2 h1 (sq_nonneg _)) (le_of_eq (by ring))

lemma uu_lip {t0 T a b : ℝ} (h0 : 0 < t0) (ha : t0 ≤ a) (ha' : a ≤ T) (hb : t0 ≤ b) (hb' : b ≤ T)
    (y : ℝ) (n : ℕ) : |uu a y n - uu b y n| ≤ 2 * T * ww n / t0 ^ 4 * |a - b| := by
  have hap : 0 < a := lt_of_lt_of_le h0 ha
  have hbp : 0 < b := lt_of_lt_of_le h0 hb
  have hw := ww_pos n
  have hoa := om_pos hap n
  have hob := om_pos hbp n
  set N : ℝ := (2 * n + 1) * π with hN
  have hNa : om a n = N * a := rfl
  have hNb : om b n = N * b := rfl
  have e : uu a y n - uu b y n = (N ^ 2 * uu a y n) * uu b y n * ((b - a) * (b + a)) := by
    have d1 : 0 < y ^ 2 + (N * a) ^ 2 := by rw [← hNa]; positivity
    have d2 : 0 < y ^ 2 + (N * b) ^ 2 := by rw [← hNb]; positivity
    unfold uu
    rw [hNa, hNb, one_div, one_div, inv_sub_inv d1.ne' d2.ne', div_eq_mul_inv, mul_inv]
    ring
  have k1 : N ^ 2 * uu a y n ≤ 1 / t0 ^ 2 := by
    have h1 : N ^ 2 * uu a y n ≤ 1 / a ^ 2 := by
      unfold uu
      rw [hNa, mul_one_div, div_le_div_iff₀ (by rw [← hNa]; positivity) (by positivity)]
      nlinarith [sq_nonneg y]
    exact le_trans h1 (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h0.le ha 2))
  have k2 := uu_le h0 hb y n
  have k3 : |(b - a) * (b + a)| ≤ |a - b| * (2 * T) := by
    rw [abs_mul, abs_sub_comm, abs_of_pos (by linarith : 0 < b + a)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have p1 : 0 ≤ N ^ 2 * uu a y n := mul_nonneg (sq_nonneg _) (uu_pos hap y n).le
  have p2 := (uu_pos hbp y n).le
  rw [e, abs_mul, abs_of_nonneg (mul_nonneg p1 p2)]
  refine le_trans (mul_le_mul (mul_le_mul k1 k2 p2 (by positivity)) k3 (abs_nonneg _)
    (mul_nonneg (by positivity) (div_nonneg hw.le (by positivity)))) (le_of_eq ?_)
  field_simp

lemma G0_lip {t0 T a b : ℝ} (h0 : 0 < t0) (ha : t0 ≤ a) (ha' : a ≤ T) (hb : t0 ≤ b) (hb' : b ≤ T)
    (y z : ℝ) : |G0 a y z - G0 b y z| ≤ 4 * T * ZZ / t0 ^ 6 * |a - b| := by
  have hap : 0 < a := lt_of_lt_of_le h0 ha
  have hbp : 0 < b := lt_of_lt_of_le h0 hb
  have hT : 0 ≤ T := le_trans hap.le ha'
  have hterm : ∀ n, ‖uu a y n * uu a z n - uu b y n * uu b z n‖ ≤ (4 * T / t0 ^ 6 * |a - b|) * ww n := by
    intro n
    rw [Real.norm_eq_abs]
    have hw := ww_pos n
    have e : uu a y n * uu a z n - uu b y n * uu b z n
        = (uu a y n - uu b y n) * uu a z n + uu b y n * (uu a z n - uu b z n) := by ring
    have u1 : uu a z n ≤ 1 / t0 ^ 2 :=
      le_trans (uu_le h0 ha z n) (div_le_div_of_nonneg_right (ww_le_one n) (by positivity))
    have u2 : uu b y n ≤ 1 / t0 ^ 2 :=
      le_trans (uu_le h0 hb y n) (div_le_div_of_nonneg_right (ww_le_one n) (by positivity))
    have l1 := uu_lip h0 ha ha' hb hb' y n
    have l2 := uu_lip h0 ha ha' hb hb' z n
    have p : 0 ≤ 2 * T * ww n / t0 ^ 4 * |a - b| :=
      mul_nonneg (div_nonneg (mul_nonneg (by linarith) hw.le) (by positivity)) (abs_nonneg _)
    rw [e]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_of_pos (uu_pos hap z n), abs_of_pos (uu_pos hbp y n)]
    refine le_trans (add_le_add (mul_le_mul l1 u1 (uu_pos hap z n).le p)
      (mul_le_mul u2 l2 (abs_nonneg _) (by positivity))) (le_of_eq ?_)
    field_simp
    ring
  unfold G0 ZZ
  rw [← (uu2_summable hap y z).tsum_sub (uu2_summable hbp y z), ← Real.norm_eq_abs]
  have hs := ww_summable.mul_left (4 * T / t0 ^ 6 * |a - b|)
  refine le_trans (tsum_of_norm_bounded hs.hasSum hterm) (le_of_eq ?_)
  rw [tsum_mul_left]; ring

noncomputable def K1 (t0 T : ℝ) : ℝ := 4 * T ^ 2 * ZZ / t0 ^ 6 + ZZ / t0 ^ 4

lemma K1_nonneg {t0 T : ℝ} (h0 : 0 < t0) : 0 ≤ K1 t0 T := by
  have := ZZ_nonneg
  unfold K1; positivity

lemma Pt_lip {t0 T a b : ℝ} (h0 : 0 < t0) (ha : t0 ≤ a) (ha' : a ≤ T) (hb : t0 ≤ b) (hb' : b ≤ T) :
    |Pt L a - Pt L b| ≤ 32 * K1 t0 T * (π / L) ^ 2 * |a - b| := by
  have hap : 0 < a := lt_of_lt_of_le h0 ha
  have hbp : 0 < b := lt_of_lt_of_le h0 hb
  have hT : 0 ≤ T := le_trans hap.le ha'
  have hL : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hterm : ∀ k : ZMod L, |a * (wt k * G0 a (2 * ck k) (2 * cq k)) - b * (wt k * G0 b (2 * ck k) (2 * cq k))|
      ≤ 4 * (π / L) ^ 2 * (K1 t0 T * |a - b|) := by
    intro k
    set y := 2 * ck k
    set z := 2 * cq k
    have e : a * (wt k * G0 a y z) - b * (wt k * G0 b y z)
        = wt k * (a * (G0 a y z - G0 b y z) + (a - b) * G0 b y z) := by ring
    have l1 := G0_lip h0 ha ha' hb hb' y z
    have l2 := G0_le h0 hb y z
    have l3 := G0_nonneg hbp y z
    have hin : |a * (G0 a y z - G0 b y z) + (a - b) * G0 b y z| ≤ K1 t0 T * |a - b| := by
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_mul, abs_of_pos hap, abs_of_nonneg l3]
      refine le_trans (add_le_add (mul_le_mul ha' l1 (abs_nonneg _) hT)
        (mul_le_mul_of_nonneg_left l2 (abs_nonneg _))) (le_of_eq ?_)
      unfold K1; ring
    rw [e, abs_mul, abs_of_nonneg (wt_bounds k).1]
    exact mul_le_mul (wt_bounds k).2 hin (abs_nonneg _) (by positivity)
  have e : Pt L a - Pt L b = (8 / L) * ∑ k : ZMod L,
      (a * (wt k * G0 a (2 * ck k) (2 * cq k)) - b * (wt k * G0 b (2 * ck k) (2 * cq k))) := by
    unfold Pt
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum]; ring
  have h1 := sum_le_sum (s := (univ : Finset (ZMod L))) fun k _ => hterm k
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h1
  rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 8 / L)]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans (abs_sum_le_sum_abs _ _) h1) (by positivity)) (le_of_eq ?_)
  field_simp
  ring

lemma Pt_bounds {t0 T a : ℝ} (h0 : 0 < t0) (ha : t0 ≤ a) (ha' : a ≤ T) :
    0 ≤ Pt L a ∧ Pt L a ≤ 32 * T * ZZ / t0 ^ 4 * (π / L) ^ 2 := by
  have hap : 0 < a := lt_of_lt_of_le h0 ha
  have hT : 0 ≤ T := le_trans hap.le ha'
  have hL : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hZ := ZZ_nonneg
  have h1 := sum_le_sum (s := (univ : Finset (ZMod L))) fun k _ =>
    mul_le_mul (wt_bounds k).2 (G0_le h0 ha (2 * ck k) (2 * cq k)) (G0_nonneg hap _ _)
      (show (0:ℝ) ≤ 4 * (π / L) ^ 2 by positivity)
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h1
  have h2 : 0 ≤ ∑ k : ZMod L, wt k * G0 a (2 * ck k) (2 * cq k) :=
    sum_nonneg fun k _ => mul_nonneg (wt_bounds k).1 (G0_nonneg hap _ _)
  unfold Pt
  refine ⟨mul_nonneg (by positivity) h2, ?_⟩
  refine le_trans (mul_le_mul (div_le_div_of_nonneg_right (by linarith : 8 * a ≤ 8 * T) hL.le) h1 h2
    (by positivity)) (le_of_eq ?_)
  field_simp
  ring

/-! ### (e) shape of the second variation -/
noncomputable def RS (θ s x : ℝ) (L : ℕ) [NeZero L] : ℝ :=
  (1 / L) * ∑ k : ZMod L, 64 * s ^ 2 * sin (ang k - x / 2) ^ 4 * G2 θ s (ang k + (π - x)) (ang k)

lemma Psym_RS (θ s x : ℝ) : Psym θ s L (π - x) = sin (x / 2) ^ 2 * RS θ s x L := by
  unfold Psym RS
  rw [mul_left_comm, mul_sum _ _ (sin (x / 2) ^ 2)]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have h1 : cos (ang k + (π - x)) + cos (ang k) = -(2 * sin (ang k - x / 2) * sin (x / 2)) := by
    have e1 : ang k + (π - x) = (ang k - x / 2 - x / 2) + π := by ring
    have e2 : ang k = (ang k - x / 2) + x / 2 := by ring
    rw [e1, cos_add_pi]
    nth_rewrite 2 [e2]
    rw [cos_sub, cos_add]; ring
  have h2 : 2 + 2 * cos (2 * ang k + (π - x)) = 4 * sin (ang k - x / 2) ^ 2 := by
    have e : 2 * ang k + (π - x) = 2 * (ang k - x / 2) + π := by ring
    rw [e, cos_add_pi, cos_two_mul, cos_sq']; ring
  rw [h1, h2]; ring

lemma sin4_lip (u v : ℝ) : |sin u ^ 4 - sin v ^ 4| ≤ 4 * |u - v| := by
  have e : sin u ^ 4 - sin v ^ 4 = (sin u - sin v) * (sin u + sin v) * (sin u ^ 2 + sin v ^ 2) := by ring
  have h1 := abs_sin_sub_sin_le u v
  have h2 : |sin u + sin v| ≤ 2 := by
    refine le_trans (abs_add_le _ _) ?_
    linarith [abs_sin_le_one u, abs_sin_le_one v]
  have h3 : |sin u ^ 2 + sin v ^ 2| ≤ 2 := by
    rw [abs_of_nonneg (by positivity)]
    linarith [sin_sq_le_one u, sin_sq_le_one v]
  rw [e, abs_mul, abs_mul]
  refine le_trans (mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)) h3 (abs_nonneg _)
    (by positivity)) (le_of_eq (by ring))

lemma uu_y_lip {t0 θ y z : ℝ} (h0 : 0 < t0) (h : t0 ≤ θ) (n : ℕ) :
    |uu θ y n - uu θ z n| ≤ |y ^ 2 - z ^ 2| / t0 ^ 4 * ww n := by
  have hθ : 0 < θ := lt_of_lt_of_le h0 h
  have hw := om_pos hθ n
  have e : uu θ y n - uu θ z n = -(y ^ 2 - z ^ 2) * (uu θ y n * uu θ z n) := by
    have d1 : 0 < y ^ 2 + om θ n ^ 2 := by positivity
    have d2 : 0 < z ^ 2 + om θ n ^ 2 := by positivity
    unfold uu
    field_simp
    ring
  rw [e, abs_mul, abs_neg, abs_of_pos (mul_pos (uu_pos hθ y n) (uu_pos hθ z n))]
  refine le_trans (mul_le_mul_of_nonneg_left (uu2_le h0 h y z n) (abs_nonneg _)) (le_of_eq (by ring))

lemma G0_y_lip {t0 θ y z y' : ℝ} (h0 : 0 < t0) (h : t0 ≤ θ) :
    |G0 θ y z - G0 θ y' z| ≤ |y ^ 2 - y' ^ 2| * ZZ / t0 ^ 6 := by
  have hθ : 0 < θ := lt_of_lt_of_le h0 h
  have hterm : ∀ n, ‖uu θ y n * uu θ z n - uu θ y' n * uu θ z n‖ ≤ (|y ^ 2 - y' ^ 2| / t0 ^ 6) * ww n := by
    intro n
    have hw := ww_pos n
    have u1 : uu θ z n ≤ 1 / t0 ^ 2 :=
      le_trans (uu_le h0 h z n) (div_le_div_of_nonneg_right (ww_le_one n) (by positivity))
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_pos (uu_pos hθ z n)]
    refine le_trans (mul_le_mul (uu_y_lip h0 h n) u1 (uu_pos hθ z n).le
      (mul_nonneg (div_nonneg (abs_nonneg _) (by positivity)) hw.le)) (le_of_eq ?_)
    field_simp
  unfold G0 ZZ
  rw [← (uu2_summable hθ y z).tsum_sub (uu2_summable hθ y' z), ← Real.norm_eq_abs]
  have hs := ww_summable.mul_left (|y ^ 2 - y' ^ 2| / t0 ^ 6)
  refine le_trans (tsum_of_norm_bounded hs.hasSum hterm) (le_of_eq ?_)
  rw [tsum_mul_left]; ring

noncomputable def MM (t0 T S : ℝ) : ℝ := 64 * S ^ 2 * (4 * (2 * T * (ZZ / t0 ^ 4)) + 2 * T * (8 * S ^ 2 * ZZ / t0 ^ 6))

lemma RS_nonneg {θ s x : ℝ} (hθ : 0 < θ) : 0 ≤ RS θ s x L := by
  unfold RS
  refine mul_nonneg (by positivity) (sum_nonneg fun k _ => mul_nonneg (by positivity) ?_)
  rw [G2_G0]
  exact mul_nonneg (by positivity) (G0_nonneg hθ _ _)

lemma RS_lip {t0 T S θ s : ℝ} (h0 : 0 < t0) (h : t0 ≤ θ) (hT : θ ≤ T) (hs0 : 0 ≤ s) (hS : s ≤ S) (x x' : ℝ) :
    |RS θ s x L - RS θ s x' L| ≤ MM t0 T S * |x - x'| := by
  have hθ : 0 < θ := lt_of_lt_of_le h0 h
  have hL : (0:ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hZ := ZZ_nonneg
  have hT0 : 0 ≤ T := le_trans hθ.le hT
  have hS0 : 0 ≤ S := le_trans hs0 hS
  have hterm : ∀ k : ZMod L, |64 * s ^ 2 * sin (ang k - x / 2) ^ 4 * G2 θ s (ang k + (π - x)) (ang k)
      - 64 * s ^ 2 * sin (ang k - x' / 2) ^ 4 * G2 θ s (ang k + (π - x')) (ang k)| ≤ MM t0 T S * |x - x'| := by
    intro k
    rw [G2_G0, G2_G0]
    set y := 2 * s * cos (ang k + (π - x)) with hy
    set y' := 2 * s * cos (ang k + (π - x')) with hy'
    set z := 2 * s * cos (ang k)
    set A := sin (ang k - x / 2) ^ 4
    set A' := sin (ang k - x' / 2) ^ 4
    have hA : |A - A'| ≤ 4 * |x - x'| := by
      refine le_trans (sin4_lip _ _) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      rw [show ang k - x / 2 - (ang k - x' / 2) = -((x - x') / 2) by ring, abs_neg, abs_div, abs_two]
      linarith [abs_nonneg (x - x')]
    have hA' : |A'| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      have h1 := sin_sq_le_one (ang k - x' / 2)
      have h2 := pow_le_one₀ (n := 2) (sq_nonneg _) h1
      rwa [← pow_mul] at h2
    have hyy : |y ^ 2 - y' ^ 2| ≤ 8 * S ^ 2 * |x - x'| := by
      have c1 : |y - y'| ≤ 2 * S * |x - x'| := by
        have := abs_cos_sub_cos_le (ang k + (π - x)) (ang k + (π - x'))
        rw [show ang k + (π - x) - (ang k + (π - x')) = -(x - x') by ring, abs_neg] at this
        rw [hy, hy', ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * s)]
        exact mul_le_mul (by linarith) this (abs_nonneg _) (by positivity)
      have c2 : ∀ w : ℝ, |2 * s * cos w| ≤ 2 * S := by
        intro w
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * s)]
        have := mul_le_mul (show 2 * s ≤ 2 * S by linarith) (abs_cos_le_one w) (abs_nonneg _) (by positivity)
        linarith
      have c3 : |y + y'| ≤ 4 * S := by
        refine le_trans (abs_add_le _ _) ?_
        have a1 := c2 (ang k + (π - x))
        have a2 := c2 (ang k + (π - x'))
        rw [← hy] at a1
        rw [← hy'] at a2
        linarith
      rw [show y ^ 2 - y' ^ 2 = (y - y') * (y + y') by ring, abs_mul]
      refine le_trans (mul_le_mul c1 c3 (abs_nonneg _) (by positivity)) (le_of_eq (by ring))
    set B := 2 * θ * G0 θ y z with hB
    set B' := 2 * θ * G0 θ y' z with hB'
    have hBb : |B| ≤ 2 * T * (ZZ / t0 ^ 4) := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (G0_nonneg hθ _ _))]
      exact mul_le_mul (by linarith) (G0_le h0 h y z) (G0_nonneg hθ _ _) (by positivity)
    have hBd : |B - B'| ≤ 2 * T * (8 * S ^ 2 * ZZ / t0 ^ 6 * |x - x'|) := by
      rw [hB, hB', ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * θ)]
      refine mul_le_mul (by linarith) ?_ (abs_nonneg _) (by positivity)
      refine le_trans (G0_y_lip h0 h) (le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hyy hZ) (by positivity)) (le_of_eq (by ring)))
    have e : 64 * s ^ 2 * A * B - 64 * s ^ 2 * A' * B' = 64 * s ^ 2 * ((A - A') * B + A' * (B - B')) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 64 * s ^ 2)]
    have hin : |(A - A') * B + A' * (B - B')|
        ≤ (4 * (2 * T * (ZZ / t0 ^ 4)) + 2 * T * (8 * S ^ 2 * ZZ / t0 ^ 6)) * |x - x'| := by
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul (A - A') B, abs_mul A' (B - B')]
      refine le_trans (add_le_add (mul_le_mul hA hBb (abs_nonneg _) (by positivity))
        (mul_le_mul hA' hBd (abs_nonneg _) zero_le_one)) (le_of_eq (by ring))
    unfold MM
    rw [mul_assoc (64 * S ^ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hS 2) (by norm_num)) hin
      (abs_nonneg _) (by positivity)
  unfold RS
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / L)]
  have h1 := sum_le_sum (s := (univ : Finset (ZMod L))) fun k _ => hterm k
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h1
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans (abs_sum_le_sum_abs _ _) h1) (by positivity)) (le_of_eq ?_)
  field_simp

lemma cos_gap {x0 x : ℝ} (h0 : 0 ≤ x0) (h : x0 ≤ x) (hx : x ≤ 1 / 2) : (x ^ 2 - x0 ^ 2) / 8 ≤ cos x0 - cos x := by
  have hpi := pi_gt_three
  have hpi4 := pi_lt_four
  have a := mul_le_sin (x := (x + x0) / 2) (by linarith) (by linarith)
  have b := mul_le_sin (x := (x - x0) / 2) (by linarith) (by linarith)
  have e : cos x0 - cos x = 2 * sin ((x + x0) / 2) * sin ((x - x0) / 2) := by
    rw [cos_sub_cos, show (x0 + x) / 2 = (x + x0) / 2 by ring,
      show (x0 - x) / 2 = -((x - x0) / 2) by ring, sin_neg]
    ring
  have c : (1:ℝ) / 2 ≤ 2 / π := by
    rw [div_le_div_iff₀ (by norm_num) pi_pos]; linarith
  have a' : (1:ℝ) / 2 * ((x + x0) / 2) ≤ sin ((x + x0) / 2) :=
    le_trans (mul_le_mul_of_nonneg_right c (by linarith)) a
  have b' : (1:ℝ) / 2 * ((x - x0) / 2) ≤ sin ((x - x0) / 2) :=
    le_trans (mul_le_mul_of_nonneg_right c (by linarith)) b
  have p := mul_le_mul a' b' (by linarith) (le_trans (by linarith) a')
  rw [e]; linarith

end Odd.OddCrit

namespace Odd.OddCrit
open Real Finset
open Odd

set_option maxHeartbeats 1000000 in
theorem crit : Crit := by
  intro μ hμ
  have hpi := pi_pos
  have hpi3 := pi_gt_three
  have hpi4 := pi_lt_four
  set t0 := tau0 μ with ht0
  have t0pos : 0 < t0 := tau0_pos μ
  set T : ℝ := 1 / μ with hTdef
  have hT : 0 < T := by positivity
  have htT : t0 ≤ T := (tau0_le hμ).1
  set S : ℝ := 1 + 2 / μ with hSdef
  have hS : 1 ≤ S := by
    have : 0 ≤ 2 / μ := by positivity
    linarith
  have hZ := ZZ_nonneg
  set θb : ℝ := S / μ with hθb
  have hθb0 : 0 < θb := by rw [hθb]; exact div_pos (by linarith) hμ
  obtain ⟨m0, hm0, hgap⟩ := half_gap t0pos htT
  set c : ℝ := μ / (32 * S) with hcdef
  have hc : 0 < c := by rw [hcdef]; exact div_pos hμ (by linarith)
  set C : ℝ := π ^ 2 * (1 / (4 * t0) + 32 * T * ZZ / t0 ^ 4) + 1 with hCdef
  have hC : 0 < C := by
    have : 0 ≤ 32 * T * ZZ / t0 ^ 4 := div_nonneg (mul_nonneg (by positivity) hZ) (by positivity)
    have : 0 < 1 / (4 * t0) := by positivity
    have := mul_nonneg (sq_nonneg π) (by linarith : 0 ≤ 1 / (4 * t0) + 32 * T * ZZ / t0 ^ 4)
    rw [hCdef]; linarith
  refine ⟨t0, max t0 θb, c, C, 1 / 2, t0pos, le_max_left _ _, hc, hC, by norm_num, by norm_num, ?_⟩
  -- size of L
  set K : ℝ := 32 * K1 t0 T with hKdef
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (K1_nonneg t0pos)
  set M : ℝ := MM t0 θb S with hMdef
  have hM : 0 ≤ M := by
    rw [hMdef]; unfold MM
    have h1 : 0 ≤ ZZ / t0 ^ 4 := div_nonneg hZ (by positivity)
    have h2 : 0 ≤ 8 * S ^ 2 * ZZ / t0 ^ 6 := div_nonneg (mul_nonneg (by positivity) hZ) (by positivity)
    have h3 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hθb0.le) h1
    have h4 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hθb0.le) h2
    exact mul_nonneg (by positivity) (by linarith)
  have small : ∀ a : ℝ, 0 < a → ∀ᶠ L : ℕ in Filter.atTop, π / (L:ℝ) < a := by
    intro a ha
    exact (tendsto_const_div_atTop_nhds_zero_nat π).eventually (gt_mem_nhds ha)
  have ev : ∀ᶠ L : ℕ in Filter.atTop, 24 ≤ L ∧ 1 ≤ t0 * L ∧ π / (L:ℝ) < m0 / (16 * (K * 4 + 1))
      ∧ π / (L:ℝ) < μ / (4 * S * (M + 1)) ∧ π / (L:ℝ) < 1 / 2 := by
    have e2 : ∀ᶠ L : ℕ in Filter.atTop, 1 ≤ t0 * (L:ℝ) :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop t0pos).eventually_ge_atTop 1
    have q1 : 0 < m0 / (16 * (K * 4 + 1)) := div_pos hm0 (by linarith)
    have q2 : 0 < μ / (4 * S * (M + 1)) := div_pos hμ (mul_pos (by linarith) (by linarith))
    filter_upwards [Filter.eventually_ge_atTop 24, e2, small _ q1, small _ q2, small (1/2) (by norm_num)]
      with L a b c d e
    exact ⟨a, b, c, d, e⟩
  obtain ⟨L1, hL1⟩ := Filter.eventually_atTop.1 ev
  refine ⟨max L1 24, le_trans (by norm_num) (le_max_right _ _), fun L _ hLL ho => ?_⟩
  obtain ⟨hL24, hLt, hx1, hx2, hx3⟩ := hL1 L (le_trans (le_max_left _ _) hLL)
  have hLp : (0:ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set x0 : ℝ := π / L with hx0
  have x0pos : 0 < x0 := div_pos hpi hLp
  have hcos1 := cos_le_one x0
  have hcos0 : 0 ≤ cos x0 := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  -- Phi is strictly decreasing on [t0, T]
  have hdec : ∀ a b, t0 ≤ a → a < b → b ≤ T → Phi L b < Phi L a := by
    intro a b ha hab hb
    have hapos : 0 < a := lt_of_lt_of_le t0pos ha
    have g1 := PT_gap ho hL24 hapos hab.le hm0.le (hgap a b ha hab.le hb)
    have g2 := Pt_lip (L := L) t0pos ha (le_trans hab.le hb) (le_trans ha hab.le) hb
    rw [← hx0, abs_sub_comm a b, abs_of_pos (sub_pos.2 hab)] at g2
    have g3 := (abs_le.1 g2).2
    have hsmall : 32 * K1 t0 T * x0 ^ 2 < m0 / 16 := by
      rw [← hKdef]
      have h1 : x0 * (16 * (K * 4 + 1)) < m0 := (lt_div_iff₀ (by linarith)).1 hx1
      have h2 : x0 ^ 2 ≤ 4 * x0 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hx3]) x0pos.le
      have h3 := mul_le_mul_of_nonneg_left h2 hK
      linarith
    have h4 := mul_lt_mul_of_pos_right hsmall (sub_pos.2 hab)
    have h5 : 0 ≤ PT L a - PT L b :=
      le_trans (mul_nonneg (div_nonneg hm0.le (by norm_num)) (sub_pos.2 hab).le) g1
    have h6 := mul_le_mul_of_nonneg_left (show (1:ℝ) / 2 ≤ (1 + cos x0) / 2 by linarith) h5
    unfold Phi
    rw [← hx0]
    linarith
  have hcont : ContinuousOn (Phi L) (Set.Icc t0 T) := by
    unfold Phi
    refine ContinuousOn.sub ((PT_cont ho).mono (fun t ht => lt_of_lt_of_le t0pos ht.1) |>.mul
      continuousOn_const) ?_
    refine (LipschitzOnWith.of_dist_le_mul (K := (32 * K1 t0 T * (π / L) ^ 2).toNNReal)
      fun a ha b hb => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (mul_nonneg hK (sq_nonneg _))]
    exact Pt_lip t0pos ha.1 ha.2 hb.1 hb.2
  have hupper : ∀ τ, 0 < τ → t0 ≤ τ → τ ≤ T ∨ T < τ → Phi L τ ≤ 1 / τ := by
    intro τ hτ _ _
    have h1 := PT_le (L := L) (by omega) hτ
    have h2 : 0 ≤ Pt L τ := (Pt_bounds (L := L) hτ le_rfl le_rfl).1
    have h3 : (0:ℝ) ≤ (1 + cos x0) / 2 := by linarith
    have h4 : (1 + cos x0) / 2 ≤ 1 := by linarith
    have h5 := mul_le_mul_of_nonneg_right h1 h3
    have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : (0:ℝ) ≤ 1 / τ)
    unfold Phi
    rw [← hx0]
    linarith
  have hbig : ∀ τ, 0 < τ → τ ≤ t0 → μ < Phi L τ := fun τ h1 h2 => Phi_big ho hμ h1 h2 hLt hL24
  have h1T : 1 / T = μ := by rw [hTdef, one_div_one_div]
  obtain ⟨τc, hτc, hroot⟩ : ∃ τc ∈ Set.Icc t0 T, Phi L τc = μ := by
    have h := intermediate_value_Icc' htT hcont
    have m : μ ∈ Set.Icc (Phi L T) (Phi L t0) := by
      refine ⟨?_, (hbig t0 t0pos le_rfl).le⟩
      have := hupper T hT htT (Or.inl le_rfl)
      rwa [h1T] at this
    exact h m
  have τcpos : 0 < τc := lt_of_lt_of_le t0pos hτc.1
  have hbefore : ∀ τ, 0 < τ → τ < τc → μ < Phi L τ := by
    intro τ h1 h2
    rcases le_or_gt τ t0 with h | h
    · exact hbig τ h1 h
    · rw [← hroot]; exact hdec τ τc h.le h2 hτc.2
  have hafter : ∀ τ, τc ≤ τ → Phi L τ ≤ μ := by
    intro τ h
    rcases eq_or_lt_of_le h with h | h
    · rw [← h]; exact hroot.le
    rcases le_or_gt τ T with h' | h'
    · rw [← hroot]; exact (hdec τc τ hτc.1 h h').le
    · have hτ : 0 < τ := lt_trans τcpos h
      have h1 := hupper τ hτ (le_trans hτc.1 h.le) (Or.inr h')
      have h2 := one_div_le_one_div_of_le hT h'.le
      rw [h1T] at h2
      exact le_trans h1 h2
  have hθc : 0 < τc * sr μ L τc := mul_pos τcpos (lt_of_lt_of_le one_pos (sr_bounds hμ τcpos).1)
  refine ⟨τc * sr μ L τc, hθc, ?_, ?_⟩
  · intro θ s hθ hlt hr
    have hs : 0 < s := lt_of_lt_of_le one_pos hr.1
    have hτ : 0 < θ / s := div_pos hθ hs
    obtain ⟨-, e⟩ := ray_tau ho hμ hθ hr
    have hτlt : θ / s < τc := by
      by_contra h
      have h' : τc ≤ θ / s := not_lt.1 h
      have : τc * sr μ L τc ≤ θ / s * sr μ L (θ / s) := by
        rcases eq_or_lt_of_le h' with h'' | h''
        · rw [← h'']
        · exact (Theta_mono hμ τcpos h'').le
      linarith
    have h1 := hbefore _ hτ hτlt
    have h2 := H_Phi ho hθ hr
    rw [← hx0] at h2
    by_contra h
    have := mul_nonneg hs.le (not_lt.1 h)
    linarith
  · intro θ s hθge hr
    rcases le_or_gt (eps μ θ s L) 0 with he | he
    · exact Or.inl he
    refine Or.inr ?_
    have hθ : 0 < θ := lt_of_lt_of_le hθc hθge
    have hs : 0 < s := lt_of_lt_of_le one_pos hr.1
    set τ := θ / s with hτdef
    have hτ : 0 < τ := div_pos hθ hs
    obtain ⟨es, e⟩ := ray_tau ho hμ hθ hr
    rw [← hτdef] at es e
    have hτge : τc ≤ τ := by
      by_contra h
      have := Theta_mono (L := L) hμ hτ (not_le.1 h)
      linarith
    have ht0τ : t0 ≤ τ := le_trans hτc.1 hτge
    have hPhi := hafter τ hτge
    have hsS : s ≤ S := by rw [es]; exact (sr_bounds hμ hτ).2
    have h2se := eps_PT ho hθ hr
    rw [← hτdef] at h2se
    have hPT := PT_le (L := L) (by omega) hτ
    have hτT : τ < T := by
      have h1 : μ < 1 / τ := by
        have := mul_pos (mul_pos two_pos hs) he
        linarith
      have h3 := (lt_div_iff₀ hτ).1 h1
      rw [hTdef, lt_div_iff₀ hμ]; linarith
    have htθ : t0 ≤ θ := by
      have := mul_le_mul_of_nonneg_left hr.1 hτ.le
      rw [e, ← es]; linarith
    have hθθb : θ ≤ θb := by
      have h1 := mul_le_mul hτT.le hsS hs.le hT.le
      have h2 : T * S = θb := by rw [hTdef, hθb]; ring
      rw [e, ← es]; linarith
    refine ⟨htθ, le_trans hθθb (le_max_right _ _), he, ?_, ?_⟩
    · have hPtb := (Pt_bounds (L := L) t0pos ht0τ hτT.le).2
      rw [← hx0] at hPtb
      have h1 : 2 * s * eps μ θ s L ≤ PT L τ * ((1 - cos x0) / 2) + Pt L τ := by
        unfold Phi at hPhi
        rw [← hx0] at hPhi
        linarith
      have h2 : PT L τ ≤ 1 / t0 := le_trans hPT (one_div_le_one_div_of_le t0pos ht0τ)
      have h3 : (1 - cos x0) / 2 ≤ x0 ^ 2 / 4 := by
        have := one_sub_sq_div_two_le_cos (x := x0)
        linarith
      have h4 := mul_le_mul h2 h3 (by linarith) (by positivity : (0:ℝ) ≤ 1 / t0)
      have h5 : eps μ θ s L ≤ 2 * s * eps μ θ s L := by
        have := mul_nonneg (show 0 ≤ 2 * s - 1 by linarith [hr.1]) he.le
        linarith
      have e1 : 1 / t0 * (x0 ^ 2 / 4) + 32 * T * ZZ / t0 ^ 4 * x0 ^ 2
          = (π ^ 2 * (1 / (4 * t0) + 32 * T * ZZ / t0 ^ 4)) / (L:ℝ) ^ 2 := by
        rw [hx0]; field_simp
      have h6 : eps μ θ s L ≤ (π ^ 2 * (1 / (4 * t0) + 32 * T * ZZ / t0 ^ 4)) / (L:ℝ) ^ 2 := by
        rw [← e1]; linarith
      refine le_trans h6 (div_le_div_of_nonneg_right ?_ (by positivity))
      rw [hCdef]; linarith
    · intro x hx hx2'
      have hH0 : 0 ≤ Hsym μ θ s L (π - x0) := by
        have h2 := H_Phi ho hθ hr
        rw [← hx0, ← hτdef] at h2
        by_contra h
        have := mul_neg_of_pos_of_neg hs (not_le.1 h)
        linarith
      have hdiff : Hsym μ θ s L (π - x) - Hsym μ θ s L (π - x0)
          = (μ / (2 * s) + eps μ θ s L) * (cos x0 - cos x)
            + (sin (x / 2) ^ 2 * RS θ s x L - sin (x0 / 2) ^ 2 * RS θ s x0 L) := by
        unfold Hsym
        rw [jsym_pi_sub hr, jsym_pi_sub hr, Psym_RS, Psym_RS]
        ring
      have hxx : 0 ≤ x ^ 2 - x0 ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ x0pos.le hx 2)
      have hcg := cos_gap x0pos.le hx hx2'
      have p1 : μ / (2 * S) * ((x ^ 2 - x0 ^ 2) / 8) ≤ (μ / (2 * s) + eps μ θ s L) * (cos x0 - cos x) := by
        have a1 : μ / (2 * S) ≤ μ / (2 * s) :=
          div_le_div_of_nonneg_left hμ.le (by linarith) (by linarith)
        exact mul_le_mul (by linarith) hcg (by linarith) (add_nonneg (div_nonneg hμ.le (by linarith)) he.le)
      have hsin : sin (x0 / 2) ^ 2 ≤ sin (x / 2) ^ 2 := by
        refine pow_le_pow_left₀ (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)) ?_ 2
        exact sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hsin0 : sin (x0 / 2) ^ 2 ≤ x0 ^ 2 / 4 := by
        have a := sin_le (show 0 ≤ x0 / 2 by linarith)
        have b := sin_nonneg_of_nonneg_of_le_pi (x := x0 / 2) (by linarith) (by linarith)
        have := pow_le_pow_left₀ b a 2
        linarith
      have hR := RS_nonneg (L := L) (s := s) (x := x) hθ
      have hRl := RS_lip (L := L) t0pos htθ hθθb hs.le hsS x x0
      rw [← hMdef, abs_of_nonneg (sub_nonneg.2 hx)] at hRl
      have p2 : -(x0 ^ 2 / 4 * (M * (x - x0))) ≤
          sin (x / 2) ^ 2 * RS θ s x L - sin (x0 / 2) ^ 2 * RS θ s x0 L := by
        have a1 := mul_le_mul_of_nonneg_right hsin hR
        have a2 := mul_le_mul_of_nonneg_left (abs_le.1 hRl).1 (sq_nonneg (sin (x0 / 2)))
        have a3 := mul_le_mul_of_nonneg_right hsin0 (mul_nonneg hM (sub_nonneg.2 hx))
        linarith
      have p3 : x0 ^ 2 / 4 * (M * (x - x0)) ≤ μ / (32 * S) * (x ^ 2 - x0 ^ 2) := by
        have h1 : x0 * (4 * S * (M + 1)) < μ := (lt_div_iff₀ (mul_pos (by linarith) (by linarith))).1 hx2
        have h2 : x0 * M ≤ μ / (4 * S) := by
          rw [le_div_iff₀ (by linarith)]
          have := mul_nonneg x0pos.le (by linarith : (0:ℝ) ≤ 4 * S)
          linarith
        have h3 : x0 * (x - x0) ≤ (x ^ 2 - x0 ^ 2) / 2 := by nlinarith only [sq_nonneg (x - x0)]
        have h4 := mul_le_mul h2 h3 (mul_nonneg x0pos.le (sub_nonneg.2 hx)) (div_nonneg hμ.le (by linarith))
        have e1 : μ / (4 * S) * ((x ^ 2 - x0 ^ 2) / 2) = 4 * (μ / (32 * S) * (x ^ 2 - x0 ^ 2)) := by
          field_simp; ring
        linarith
      have e2 : μ / (2 * S) * ((x ^ 2 - x0 ^ 2) / 8) = 2 * (μ / (32 * S) * (x ^ 2 - x0 ^ 2)) := by
        field_simp; ring
      rw [hcdef]
      linarith

end Odd.OddCrit
end

section
namespace Odd.OddWindow
open Odd Odd.OddFourier Real Finset Matrix
open scoped ComplexOrder ComplexConjugate

/-! ### The purely real estimate -/
lemma real_window (N Z D m h K c1 c2 : ℝ) (hN : 0 < N) (hN1 : N ≤ 1) (hZ : 0 ≤ Z) (hD : 0 ≤ D) (hm : 0 ≤ m)
    (hh : 0 < h) (hh1 : h ≤ 1) (hDN : D ≤ h * N) (hZN : Z ≤ h * N) (hm2 : m ^ 2 ≤ h * N) (hmN : m ≤ N)
    (hK : 0 < K) (s1 : 16 * K * √h < c1) (s2 : 16 * K * √h * h < c2) :
    0 < c1 * Z ^ 2 + c2 * N ^ 4 - K * (D * (2 * N * Z + Z ^ 2) + D ^ 2 * (Z + m * N) + D * (Z + m * N) ^ 2
      + (Z + m * N) ^ 3) := by
  obtain ⟨k, hk0, hk⟩ : ∃ k, 0 < k ∧ h = k ^ 2 := ⟨√h, sqrt_pos.2 hh, (sq_sqrt hh.le).symm⟩
  have hsk : √h = k := by rw [hk, sqrt_sq hk0.le]
  rw [hsk] at s1 s2
  have hk1 : k ≤ 1 := by nlinarith
  have hhk : h ≤ k := by rw [hk]; nlinarith
  obtain ⟨P, hP⟩ : ∃ P, P = Z ^ 2 + h * N ^ 4 := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  have hZ2P : Z ^ 2 ≤ P := by
    have : 0 ≤ h * N ^ 4 := by positivity
    linarith
  have hNP : h * N ^ 4 ≤ P := by have := sq_nonneg Z; linarith
  have hm1 : m ≤ k := by
    have : m ^ 2 ≤ k ^ 2 := by
      rw [← hk]; exact hm2.trans (mul_le_of_le_one_right hh.le hN1)
    exact (sq_le_sq₀ hm hk0.le).1 this
  have t1 : h * N ^ 2 * Z ≤ k * P / 2 := by
    have e : k * P / 2 - h * N ^ 2 * Z = k / 2 * (Z - k * N ^ 2) ^ 2 := by rw [hP, hk]; ring
    have : 0 ≤ k / 2 * (Z - k * N ^ 2) ^ 2 := by positivity
    linarith
  have a1 : D * N * Z ≤ k * P / 2 := by
    refine le_trans ?_ t1
    have : D * N ≤ h * N ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right this hZ
  have a2 : D * Z ^ 2 ≤ k * P := by
    have : D ≤ k := hDN.trans ((mul_le_of_le_one_right hh.le hN1).trans hhk)
    exact mul_le_mul this hZ2P (sq_nonneg _) hk0.le
  have hD2 : D ^ 2 ≤ h ^ 2 * N ^ 2 := by
    have := pow_le_pow_left₀ hD hDN 2
    linarith [mul_pow h N 2]
  have a3 : D ^ 2 * Z ≤ k * P / 2 := by
    refine le_trans ?_ t1
    have : D ^ 2 ≤ h * N ^ 2 := by
      refine hD2.trans ?_
      have : h ^ 2 ≤ h := by nlinarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right this hZ
  have a4' : h ^ 2 * N ^ 4 ≤ k * P := by
    have : h ^ 2 * N ^ 4 = h * (h * N ^ 4) := by ring
    rw [this]
    exact mul_le_mul hhk hNP (by positivity) hk0.le
  have a4 : D ^ 2 * (m * N) ≤ k * P := by
    refine le_trans ?_ a4'
    have h1 : m * N ≤ N ^ 2 := by nlinarith
    have := mul_le_mul hD2 h1 (by positivity) (by positivity)
    exact this.trans (le_of_eq (by ring))
  have a5 : D * (m * N) ^ 2 ≤ k * P := by
    refine le_trans ?_ a4'
    have h1 : (m * N) ^ 2 ≤ h * N * N ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right hm2 (sq_nonneg _)
    have := mul_le_mul hDN h1 (sq_nonneg _) (by positivity)
    exact this.trans (le_of_eq (by ring))
  have a6 : Z ^ 3 ≤ k * P := by
    have : Z ≤ k := hZN.trans ((mul_le_of_le_one_right hh.le hN1).trans hhk)
    have e : Z ^ 3 = Z * Z ^ 2 := by ring
    rw [e]; exact mul_le_mul this hZ2P (sq_nonneg _) hk0.le
  have a7 : (m * N) ^ 3 ≤ k * P := by
    have h1 : m ^ 2 * N ^ 3 ≤ h * N ^ 4 := by
      have := mul_le_mul_of_nonneg_right hm2 (pow_nonneg hN.le 3)
      exact this.trans (le_of_eq (by ring))
    have e : (m * N) ^ 3 = m * (m ^ 2 * N ^ 3) := by ring
    rw [e]; exact mul_le_mul hm1 (h1.trans hNP) (by positivity) hk0.le
  have hmN0 : 0 ≤ m * N := by positivity
  have b1 : D * (Z + m * N) ^ 2 ≤ 4 * (k * P) := by
    have h1 : (Z + m * N) ^ 2 ≤ 2 * Z ^ 2 + 2 * (m * N) ^ 2 := by
      have e : 2 * Z ^ 2 + 2 * (m * N) ^ 2 - (Z + m * N) ^ 2 = (Z - m * N) ^ 2 := by ring
      have := sq_nonneg (Z - m * N)
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hD
    have e : D * (2 * Z ^ 2 + 2 * (m * N) ^ 2) = 2 * (D * Z ^ 2) + 2 * (D * (m * N) ^ 2) := by ring
    linarith
  have b2 : (Z + m * N) ^ 3 ≤ 8 * (k * P) := by
    have h1 : (Z + m * N) ^ 3 ≤ 4 * (Z ^ 3 + (m * N) ^ 3) := by
      have e : 4 * (Z ^ 3 + (m * N) ^ 3) - (Z + m * N) ^ 3 = 3 * ((Z + m * N) * (Z - m * N) ^ 2) := by ring
      have : 0 ≤ (Z + m * N) * (Z - m * N) ^ 2 := mul_nonneg (add_nonneg hZ hmN0) (sq_nonneg _)
      linarith
    linarith
  have tot : D * (2 * N * Z + Z ^ 2) + D ^ 2 * (Z + m * N) + D * (Z + m * N) ^ 2 + (Z + m * N) ^ 3 ≤ 16 * (k * P) := by
    have e1 : D * (2 * N * Z + Z ^ 2) = 2 * (D * N * Z) + D * Z ^ 2 := by ring
    have e2 : D ^ 2 * (Z + m * N) = D ^ 2 * Z + D ^ 2 * (m * N) := by ring
    have : 0 ≤ k * P := mul_nonneg hk0.le hP0.le
    linarith
  have hKt := mul_le_mul_of_nonneg_left tot hK.le
  have u1 : 16 * K * k * Z ^ 2 ≤ c1 * Z ^ 2 := mul_le_mul_of_nonneg_right s1.le (sq_nonneg _)
  have u2 : 16 * K * k * h * N ^ 4 < c2 * N ^ 4 := mul_lt_mul_of_pos_right s2 (by positivity)
  have e : K * (16 * (k * P)) = 16 * K * k * Z ^ 2 + 16 * K * k * h * N ^ 4 := by rw [hP]; ring
  linarith

/-! ### Trace functions and one bond -/
section Trace
variable {n : Type} [Fintype n] [DecidableEq n]

lemma eig_orth {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    ∃ U : Matrix n n ℝ, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ Uᵀ * A * U = diagonal hA.eigenvalues := by
  refine ⟨(hA.eigenvectorUnitary : Matrix n n ℝ), ?_, ?_, ?_⟩
  · have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  · have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    rwa [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  · have := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
    rw [this]; rfl

lemma trace_lip {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) (f : ℝ → ℝ)
    (hc : ConvexOn ℝ Set.univ f) (hl : ∀ x y, f x - f y ≤ |x - y|) :
    ∃ U : Matrix n n ℝ, U * Uᵀ = 1 ∧ ∑ i, f (hA.eigenvalues i) - ∑ i, f (hB.eigenvalues i)
      ≤ ∑ i, |(Uᵀ * (A - B) * U) i i| := by
  obtain ⟨U, hU1, hU2, hUA⟩ := eig_orth hA
  obtain ⟨V, hV1, hV2, hVB⟩ := eig_orth hB
  refine ⟨U, hU2, ?_⟩
  obtain ⟨C, hC⟩ : ∃ C, C = Uᵀ * V := ⟨_, rfl⟩
  have hBeq : B = V * diagonal hB.eigenvalues * Vᵀ := by
    rw [← hVB]
    simp only [Matrix.mul_assoc]
    rw [hV2, Matrix.mul_one, ← Matrix.mul_assoc, hV2, Matrix.one_mul]
  have hCC : C * Cᵀ = 1 := by
    rw [hC, transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV2, Matrix.one_mul, hU1]
  have hCC' : Cᵀ * C = 1 := mul_eq_one_comm.1 hCC
  have row : ∀ i, ∑ k, C i k ^ 2 = 1 := fun i => by
    have := congrFun (congrFun hCC i) i
    simpa [Matrix.mul_apply, sq] using this
  have col : ∀ k, ∑ i, C i k ^ 2 = 1 := fun k => by
    have := congrFun (congrFun hCC' k) k
    simpa [Matrix.mul_apply, sq] using this
  have hx : ∀ i, (Uᵀ * B * U) i i = ∑ k, C i k ^ 2 * hB.eigenvalues k := fun i => by
    have : Uᵀ * B * U = C * diagonal hB.eigenvalues * Cᵀ := by
      conv_lhs => rw [hBeq]
      rw [hC, transpose_mul, transpose_transpose]
      simp only [Matrix.mul_assoc]
    rw [this, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_diagonal, transpose_apply]; ring
  have jen : ∀ i, f ((Uᵀ * B * U) i i) ≤ ∑ k, C i k ^ 2 * f (hB.eigenvalues k) := fun i => by
    rw [hx]
    have := hc.map_sum_le (t := univ) (w := fun k => C i k ^ 2) (p := hB.eigenvalues)
      (fun k _ => sq_nonneg _) (row i) (fun k _ => Set.mem_univ _)
    simpa using this
  have h1 : ∑ i, f ((Uᵀ * B * U) i i) ≤ ∑ k, f (hB.eigenvalues k) := by
    refine (sum_le_sum fun i _ => jen i).trans (le_of_eq ?_)
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_mul, col, one_mul]
  have h2 : ∀ i, f (hA.eigenvalues i) - f ((Uᵀ * B * U) i i) ≤ |(Uᵀ * (A - B) * U) i i| := fun i => by
    have : (Uᵀ * (A - B) * U) i i = hA.eigenvalues i - (Uᵀ * B * U) i i := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hUA, Matrix.sub_apply, diagonal_apply_eq]
    rw [this]; exact hl _ _
  have := sum_le_sum fun i (_ : i ∈ univ) => h2 i
  rw [sum_sub_distrib] at this
  linarith

end Trace

lemma ring_herm {L : ℕ} (t : ZMod L → ℝ) : (ringMatrix t).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by simp [ringMatrix, add_comm]

lemma ring_quad {L : ℕ} [NeZero L] (t x y : ZMod L → ℝ) :
    ∑ a, ∑ b, x a * ringMatrix t a b * y b = ∑ j, t j * (x j * y (j + 1) + x (j + 1) * y j) := by
  simp only [ringMatrix, of_apply, mul_add, add_mul, sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun a _ => ?_
    simp [mul_ite, ite_mul]; ring
  · rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp [mul_ite, ite_mul]; ring

noncomputable def ff (θ e : ℝ) : ℝ := 2 * θ * Real.log (2 * Real.cosh (e / (2 * θ)))

lemma ff_lip (θ : ℝ) (hθ : 0 < θ) (x y : ℝ) : ff θ x - ff θ y ≤ |x - y| := by
  have key : ∀ a b : ℝ, Real.log (2 * cosh a) ≤ Real.log (2 * cosh b) + |a - b| := fun a b => by
    have h1 : cosh a ≤ cosh b * exp |a - b| := by
      have e : cosh a = cosh b * cosh (a - b) + sinh b * sinh (a - b) := by
        rw [← cosh_add]; congr 1; ring
      have h2 : sinh b * sinh (a - b) ≤ cosh b * sinh |a - b| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_sinh (a - b)]
        refine mul_le_mul_of_nonneg_right ?_ (sinh_nonneg_iff.2 (abs_nonneg _))
        rw [abs_le]
        constructor
        · have := sinh_lt_cosh (-b); rw [sinh_neg, cosh_neg] at this; linarith
        · exact (sinh_lt_cosh b).le
      have h3 : cosh (a - b) + sinh |a - b| = exp |a - b| := by rw [← cosh_abs, cosh_add_sinh]
      rw [← h3, mul_add]; linarith
    have := Real.log_le_log (by have := cosh_pos a; positivity) (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2))
    rw [← mul_assoc, Real.log_mul (by have := cosh_pos b; positivity) (exp_pos _).ne', Real.log_exp] at this
    exact this
  have := key (x / (2 * θ)) (y / (2 * θ))
  have e : |x / (2 * θ) - y / (2 * θ)| = |x - y| / (2 * θ) := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * θ)]
  rw [e] at this
  have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * θ)
  rw [mul_add, mul_div_cancel₀ _ (by positivity : (2 * θ) ≠ 0)] at this
  unfold ff; linarith

lemma ff_convex (θ : ℝ) (hθ : 0 < θ) : ConvexOn ℝ Set.univ (ff θ) := by
  have hd : ∀ x, HasDerivAt (ff θ) (sinh (x / (2 * θ)) / cosh (x / (2 * θ))) x := fun x => by
    have h1 : HasDerivAt (fun e : ℝ => e / (2 * θ)) (1 / (2 * θ)) x := (hasDerivAt_id x).div_const _
    have h2 := ((h1.cosh).const_mul 2).log (by have := cosh_pos (x / (2 * θ)); positivity)
    have h3 := h2.const_mul (2 * θ)
    refine h3.congr_deriv ?_
    have := (cosh_pos (x / (2 * θ))).ne'
    field_simp
  have hm : Monotone fun u : ℝ => sinh u / cosh u := by
    have hd2 : ∀ u : ℝ, HasDerivAt (fun u : ℝ => sinh u / cosh u) (1 / cosh u ^ 2) u := fun u => by
      refine ((hasDerivAt_sinh u).div (hasDerivAt_cosh u) (cosh_pos u).ne').congr_deriv ?_
      rw [← cosh_sq_sub_sinh_sq u]; ring
    refine monotone_of_deriv_nonneg (fun u => (hd2 u).differentiableAt) fun u => ?_
    rw [(hd2 u).deriv]; positivity
  refine Monotone.convexOn_univ_of_deriv (fun x => (hd x).differentiableAt) fun a b hab => ?_
  rw [(hd a).deriv, (hd b).deriv]
  exact hm (div_le_div_of_nonneg_right hab (by positivity))

lemma bond_lip (θ : ℝ) (hθ : 0 < θ) {L : ℕ} [NeZero L] (t t' : ZMod L → ℝ) :
    ∑ i, ff θ (levels t i) - ∑ i, ff θ (levels t' i) ≤ 2 * ∑ j, |t j - t' j| := by
  obtain ⟨U, hU, h⟩ := trace_lip (ring_herm t) (ring_herm t') (ff θ) (ff_convex θ hθ) (ff_lip θ hθ)
  refine h.trans ?_
  have row : ∀ j, ∑ i, U j i ^ 2 = 1 := fun j => by
    have := congrFun (congrFun hU j) j
    simpa [Matrix.mul_apply, sq] using this
  have hsub : ringMatrix t - ringMatrix t' = ringMatrix (fun j => t j - t' j) := by
    ext a b
    simp only [ringMatrix, Matrix.sub_apply, of_apply]
    split_ifs <;> ring
  have q : ∀ i, (Uᵀ * (ringMatrix t - ringMatrix t') * U) i i
      = ∑ j, (t j - t' j) * (U j i * U (j + 1) i + U (j + 1) i * U j i) := fun i => by
    rw [hsub, ← ring_quad (fun j => t j - t' j) (fun a => U a i) (fun a => U a i), Matrix.mul_apply]
    simp only [Matrix.mul_apply, transpose_apply, sum_mul]
    rw [sum_comm]
  have b : ∀ i, |(Uᵀ * (ringMatrix t - ringMatrix t') * U) i i|
      ≤ ∑ j, |t j - t' j| * (U j i ^ 2 + U (j + 1) i ^ 2) := fun i => by
    rw [q]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (U j i + U (j + 1) i)]
    · nlinarith [sq_nonneg (U j i - U (j + 1) i)]
  refine (sum_le_sum fun i _ => b i).trans (le_of_eq ?_)
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum, sum_add_distrib, row, row]; ring

/-- Clamping the bonds to a bounded window does not raise the free energy. -/
lemma clamp_lt (μ θ : ℝ) (hμ : 0 < μ) (hθ : 0 < θ) {L : ℕ} [NeZero L] (t : ZMod L → ℝ) :
    ∃ t' : ZMod L → ℝ, (∀ j, |t' j| ≤ 1 + 2 / μ) ∧ freeEnergy μ θ t' ≤ freeEnergy μ θ t ∧
      (t' ≠ t → freeEnergy μ θ t' < freeEnergy μ θ t) := by
  obtain ⟨K, hK⟩ : ∃ K, K = 1 + 2 / μ := ⟨_, rfl⟩
  rw [← hK]
  have hμK : μ * K = μ + 2 := by rw [hK]; field_simp
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨t', ht'⟩ : ∃ t' : ZMod L → ℝ, t' = fun j => max (-K) (min K (t j)) := ⟨_, rfl⟩
  have bd : ∀ j, |t' j| ≤ K := fun j => by
    rw [abs_le, ht']
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  obtain ⟨g, hg⟩ : ∃ g : ZMod L → ℝ, g = fun j => μ / 2 * ((t j - 1) ^ 2 - (t' j - 1) ^ 2) - 2 * |t j - t' j| :=
    ⟨_, rfl⟩
  have site : ∀ j, 0 ≤ g j ∧ (t' j ≠ t j → 0 < g j) := fun j => by
    rcases lt_or_ge K (t j) with h1 | h1
    · have e : t' j = K := by
        simp only [ht', min_eq_left h1.le]; exact max_eq_right (by linarith)
      have : 0 < g j := by
        simp only [hg, e, abs_of_pos (sub_pos.2 h1)]
        have : 2 < μ / 2 * (t j + K - 2) := by nlinarith
        nlinarith [mul_lt_mul_of_pos_left this (sub_pos.2 h1)]
      exact ⟨this.le, fun _ => this⟩
    rcases lt_or_ge (t j) (-K) with h2 | h2
    · have e : t' j = -K := by
        simp only [ht', min_eq_right h1]; exact max_eq_left h2.le
      have : 0 < g j := by
        have hn : t j - -K < 0 := by linarith
        simp only [hg, e, abs_of_neg hn]
        have : 2 < μ / 2 * (K + 2 - t j) := by nlinarith
        nlinarith [mul_lt_mul_of_pos_left this (neg_pos.2 hn)]
      exact ⟨this.le, fun _ => this⟩
    · have e : t' j = t j := by
        simp only [ht', min_eq_right h1]; exact max_eq_right h2
      exact ⟨by simp [hg, e], fun h => absurd e h⟩
  have hF : ∑ j, g j ≤ freeEnergy μ θ t - freeEnergy μ θ t' := by
    have hb := bond_lip θ hθ t t'
    have e1 : ∀ u : ZMod L → ℝ, freeEnergy μ θ u = μ / 2 * (∑ j, (u j - 1) ^ 2) - ∑ i, ff θ (levels u i) := fun u => by
      unfold freeEnergy ff; rw [mul_sum _ _ (2 * θ)]
    rw [e1, e1]
    simp only [hg, sum_sub_distrib, ← mul_sum]
    linarith
  refine ⟨t', bd, ?_, fun hne => ?_⟩
  · have := sum_nonneg fun j (_ : j ∈ univ) => (site j).1
    linarith
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    have := sum_pos' (fun j (_ : j ∈ univ) => (site j).1) ⟨j, mem_univ _, (site j).2 hj⟩
    linarith

/-! ### Characters and Fourier -/
section Fourier
variable {L : ℕ} [NeZero L]

lemma ch_im (k : ZMod L) : (ch k).im = sin (ang k) := by rw [ch_eq_exp, Complex.exp_ofReal_mul_I_im]
lemma sin_neg_ang (a : ZMod L) : sin (ang (-a)) = -sin (ang a) := by
  rw [← ch_im, ← conj_ch, Complex.conj_im, ch_im]
lemma cos_sub_ang (a b : ZMod L) : cos (ang (a - b)) = cos (ang a - ang b) := by
  rw [sub_eq_add_neg, cos_ang_add, cos_add, cos_ang_neg, sin_neg_ang, cos_sub]; ring

lemma hat_conj (v : ZMod L → ℝ) (q : ZMod L) : conj (hat v q) = hat v (-q) := by
  simp only [hat, map_sum, map_mul, Complex.conj_ofReal, conj_ch]
  refine sum_congr rfl fun j _ => ?_
  congr 2; ring

/-- Sum of squared bond averages. -/
noncomputable def UU (v : ZMod L → ℝ) : ℝ := ∑ i, ((v i + v (i + 1)) / 2) ^ 2

lemma U_four (v : ZMod L → ℝ) : UU v = (1 / L) * ∑ q, (1 + cos (ang q)) / 2 * ‖hat v q‖ ^ 2 :=
  sum_sq_avg v

lemma UU_le (v : ZMod L → ℝ) : UU v ≤ ∑ j, v j ^ 2 := by
  have s : ∑ i, v (i + 1) ^ 2 = ∑ i, v i ^ 2 := Equiv.sum_comp (Equiv.addRight 1) fun i => v i ^ 2
  have : UU v ≤ ∑ i, (v i ^ 2 + v (i + 1) ^ 2) / 2 :=
    sum_le_sum fun i _ => by nlinarith [sq_nonneg (v i - v (i + 1))]
  rw [← sum_div, sum_add_distrib, s] at this
  linarith

/-- Real function with a prescribed conjugate-symmetric transform. -/
lemma synth (f : ZMod L → ℂ) (hf : ∀ q, conj (f q) = f (-q)) : ∃ w : ZMod L → ℝ, ∀ p, hat w p = f p := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  obtain ⟨W, hW⟩ : ∃ W : ZMod L → ℂ, W = fun j => (1 / (L : ℂ)) * ∑ q, f q * ch (j * q) := ⟨_, rfl⟩
  have hr : ∀ j, ((W j).re : ℂ) = W j := fun j => by
    rw [← Complex.conj_eq_iff_re]
    simp only [hW, map_mul, map_div₀, map_one, map_natCast, map_sum, hf, conj_ch]
    congr 1
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun q => ?_
    simp only [Equiv.neg_apply, mul_neg]
  refine ⟨fun j => (W j).re, fun p => ?_⟩
  simp only [hat, hr]
  simp only [hW]
  have e : ∀ j : ZMod L, 1 / (L : ℂ) * (∑ q, f q * ch (j * q)) * ch (-(j * p))
      = ∑ q, 1 / (L : ℂ) * f q * ch (j * (q - p)) := fun j => by
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun q _ => ?_
    have : ch (j * (q - p)) = ch (j * q) * ch (-(j * p)) := by rw [← ch_add]; congr 1; ring
    rw [this]; ring
  simp only [e]
  rw [sum_comm]
  simp only [← mul_sum, sum_ch, sub_eq_zero]
  simp [mul_ite]
  field_simp

/-! ### Frobenius norm -/
noncomputable def nf (A : Matrix (ZMod L) (ZMod L) ℂ) : ℝ := √(fro A)

lemma fro_nonneg (A : Matrix (ZMod L) (ZMod L) ℂ) : 0 ≤ fro A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
lemma nf_nonneg (A : Matrix (ZMod L) (ZMod L) ℂ) : 0 ≤ nf A := sqrt_nonneg _
lemma nf_sq (A : Matrix (ZMod L) (ZMod L) ℂ) : nf A ^ 2 = fro A := sq_sqrt (fro_nonneg A)

lemma nf_norm (A : Matrix (ZMod L) (ZMod L) ℂ) :
    nf A = ‖(WithLp.toLp 2 (fun p : ZMod L × ZMod L => A p.1 p.2) : EuclideanSpace ℂ (ZMod L × ZMod L))‖ := by
  rw [EuclideanSpace.norm_eq, nf, fro, Fintype.sum_prod_type]

lemma nf_add (A B : Matrix (ZMod L) (ZMod L) ℂ) : nf (A + B) ≤ nf A + nf B := by
  rw [nf_norm, nf_norm, nf_norm]
  exact norm_add_le (WithLp.toLp 2 (fun p : ZMod L × ZMod L => A p.1 p.2) : EuclideanSpace ℂ (ZMod L × ZMod L))
    (WithLp.toLp 2 (fun p : ZMod L × ZMod L => B p.1 p.2))

lemma sum_norm_mul_le (A B : Matrix (ZMod L) (ZMod L) ℂ) : ∑ k, ∑ l, ‖A k l‖ * ‖B k l‖ ≤ nf A * nf B := by
  have := Real.sum_mul_le_sqrt_mul_sqrt (univ : Finset (ZMod L × ZMod L)) (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.1 p.2‖)
  simpa only [Fintype.sum_prod_type, nf, fro] using this

lemma entry_mul (A B : Matrix (ZMod L) (ZMod L) ℂ) (k m : ZMod L) :
    ∑ l, ‖A k l‖ * ‖B l m‖ ≤ √(∑ l, ‖A k l‖ ^ 2) * √(∑ l, ‖B l m‖ ^ 2) :=
  Real.sum_mul_le_sqrt_mul_sqrt _ (fun l => ‖A k l‖) (fun l => ‖B l m‖)

lemma sum_rowcol (A B : Matrix (ZMod L) (ZMod L) ℂ) :
    ∑ k, ∑ m, (∑ l, ‖A k l‖ ^ 2) * (∑ l, ‖B l m‖ ^ 2) = fro A * fro B := by
  rw [← sum_mul_sum]
  unfold fro
  congr 1
  exact sum_comm

lemma fro_mul_le (A B : Matrix (ZMod L) (ZMod L) ℂ) : fro (A * B) ≤ fro A * fro B := by
  rw [← sum_rowcol]
  refine sum_le_sum fun k _ => sum_le_sum fun m _ => ?_
  have h1 : ‖(A * B) k m‖ ≤ ∑ l, ‖A k l‖ * ‖B l m‖ := by
    rw [Matrix.mul_apply]
    exact (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun l _ => norm_mul _ _))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (h1.trans (entry_mul A B k m)) 2
  rwa [mul_pow, sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at h2

lemma nf_mul_le (A B : Matrix (ZMod L) (ZMod L) ℂ) : nf (A * B) ≤ nf A * nf B := by
  unfold nf
  rw [← sqrt_mul (fro_nonneg _)]
  exact sqrt_le_sqrt (fro_mul_le A B)

lemma fro_That_le (v : ZMod L → ℝ) : fro (That v) ≤ 4 * ∑ j, v j ^ 2 := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have b : ∀ k l : ZMod L, ‖That v k l‖ ^ 2 ≤ 4 / (L : ℝ) ^ 2 * ‖hat v (k - l)‖ ^ 2 := fun k l => by
    have h1 : ‖ch l + ch (-k)‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_ch, norm_ch]; norm_num)
    have h2 : ‖That v k l‖ ≤ 2 / (L : ℝ) * ‖hat v (k - l)‖ := by
      unfold That
      rw [of_apply, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast]
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq (by ring))
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans (le_of_eq (by ring))
  refine (sum_le_sum fun k _ => sum_le_sum fun l _ => b k l).trans (le_of_eq ?_)
  have : ∀ k : ZMod L, ∑ l, ‖hat v (k - l)‖ ^ 2 = L * ∑ j, v j ^ 2 := fun k => by
    rw [← parseval v]
    exact Equiv.sum_comp (Equiv.subLeft k) fun q => ‖hat v q‖ ^ 2
  simp only [← mul_sum, this]
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  field_simp

lemma ring_sq_apply (t : ZMod L → ℝ) (h3 : 3 ≤ L) (i : ZMod L) :
    (ringMatrix t * ringMatrix t) i i = t i ^ 2 + t (i - 1) ^ 2 := by
  have h2 : (1 : ZMod L) + 1 ≠ 0 := fun h => by
    have h' : ((2 : ℕ) : ZMod L) = 0 := by rw [← h]; push_cast; ring
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have sym : ∀ a b, ringMatrix t a b = ringMatrix t b a := fun a b => by
    simp [ringMatrix, add_comm]
  rw [Matrix.mul_apply]
  have e : ∀ j, ringMatrix t i j * ringMatrix t j i
      = (if j = i + 1 then t i ^ 2 else 0) + (if j = i - 1 then t (i - 1) ^ 2 else 0) := fun j => by
    rw [sym j i]
    simp only [ringMatrix, of_apply]
    have q : (i = j + 1) = (j = i - 1) := propext ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
    simp only [q]
    by_cases a : j = i + 1
    · have b : j ≠ i - 1 := fun b => h2 (by
        have : i + 1 = i - 1 := a ▸ b
        linear_combination this)
      rw [if_pos a, if_neg b, if_pos a, if_neg b, add_zero, add_zero, sq]
    · by_cases b : j = i - 1
      · rw [if_neg a, if_pos b, if_neg a, if_pos b, ← b]; ring
      · rw [if_neg a, if_neg b, if_neg a, if_neg b]; ring
  simp only [e, sum_add_distrib, sum_ite_eq', mem_univ, if_true]

/-- Frobenius bound for the square of a ring matrix with bounded entries. -/
lemma ring_sq_fro (t : ZMod L → ℝ) (m : ℝ) (hm : ∀ j, |t j| ≤ m) :
    ∑ i, ∑ j, (ringMatrix t * ringMatrix t) i j ^ 2 ≤ 16 * m ^ 2 * ∑ j, t j ^ 2 := by
  have tm : ∀ j, t j ^ 2 ≤ m ^ 2 := fun j => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hm j) 2
  have q : ∀ i j : ZMod L, (i = j + 1) = (j = i - 1) := fun i j =>
    propext ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
  have mv : ∀ (x : ZMod L → ℝ) i, ∑ j, ringMatrix t i j * x j = t i * x (i + 1) + t (i - 1) * x (i - 1) := fun x i => by
    have qi := q i
    simp only [ringMatrix, of_apply, add_mul, ite_mul, zero_mul, sum_add_distrib, qi, sum_ite_eq', mem_univ, if_true]
  have op : ∀ x : ZMod L → ℝ, ∑ i, (∑ j, ringMatrix t i j * x j) ^ 2 ≤ 4 * m ^ 2 * ∑ j, x j ^ 2 := fun x => by
    have s1 : ∑ i, x (i + 1) ^ 2 = ∑ i, x i ^ 2 := Equiv.sum_comp (Equiv.addRight 1) fun i => x i ^ 2
    have s2 : ∑ i, x (i - 1) ^ 2 = ∑ i, x i ^ 2 := Equiv.sum_comp (Equiv.subRight 1) fun i => x i ^ 2
    have : ∑ i, (∑ j, ringMatrix t i j * x j) ^ 2 ≤ ∑ i, 2 * m ^ 2 * (x (i + 1) ^ 2 + x (i - 1) ^ 2) := by
      refine sum_le_sum fun i _ => ?_
      rw [mv]
      have a : (t i * x (i + 1)) ^ 2 ≤ m ^ 2 * x (i + 1) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (tm _) (sq_nonneg _)
      have b : (t (i - 1) * x (i - 1)) ^ 2 ≤ m ^ 2 * x (i - 1) ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (tm _) (sq_nonneg _)
      nlinarith [sq_nonneg (t i * x (i + 1) - t (i - 1) * x (i - 1))]
    rw [← mul_sum, sum_add_distrib, s1, s2] at this
    linarith
  have row : ∀ i, ∑ j, ringMatrix t i j ^ 2 ≤ 2 * (t i ^ 2 + t (i - 1) ^ 2) := fun i => by
    have : ∑ j, ringMatrix t i j ^ 2
        ≤ ∑ j, 2 * ((if j = i + 1 then t i ^ 2 else 0) + (if j = i - 1 then t (i - 1) ^ 2 else 0)) := by
      refine sum_le_sum fun j _ => ?_
      have qi := q i
      simp only [ringMatrix, of_apply, qi]
      have c : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by nlinarith [sq_nonneg (a - b)]
      refine (c _ _).trans (le_of_eq ?_)
      congr 2
      · split_ifs <;> simp
      · split_ifs with h
        · have : j = i - 1 := h
          rw [this]
        · simp
    rw [← mul_sum, sum_add_distrib] at this
    simpa only [sum_ite_eq', mem_univ, if_true] using this
  have tot : ∑ j, ∑ i, ringMatrix t i j ^ 2 ≤ 4 * ∑ j, t j ^ 2 := by
    have s2 : ∑ i, t (i - 1) ^ 2 = ∑ i, t i ^ 2 := Equiv.sum_comp (Equiv.subRight 1) fun i => t i ^ 2
    rw [sum_comm]
    refine (sum_le_sum fun i _ => row i).trans (le_of_eq ?_)
    rw [← mul_sum, sum_add_distrib, s2]; ring
  have : ∑ i, ∑ j, (ringMatrix t * ringMatrix t) i j ^ 2 ≤ 4 * m ^ 2 * ∑ j, ∑ i, ringMatrix t i j ^ 2 := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun j _ => ?_
    exact op fun i => ringMatrix t i j
  have := this.trans (mul_le_mul_of_nonneg_left tot (by positivity : 0 ≤ 4 * m ^ 2))
  linarith

lemma sum_cos_mul (n : ZMod L) (hn : n ≠ 0) : ∑ k : ZMod L, cos (ang (k * n)) = 0 := by
  have := congrArg Complex.re (sum_ch n)
  rw [if_neg hn, Complex.re_sum] at this
  simpa only [ch_re, Complex.zero_re] using this

/-- Sum of squares of a + 2 b cos 2k. -/
lemma sum_diag (h5 : 5 ≤ L) (a b : ℝ) :
    (L : ℝ) / 3 * (a - 2 * b) ^ 2 ≤ ∑ k : ZMod L, (a + 2 * b * cos (2 * ang k)) ^ 2 := by
  have nz : ∀ n : ℕ, 0 < n → n < 5 → ((n : ℕ) : ZMod L) ≠ 0 := fun n h0 h1 h => by
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd h0 h
    omega
  have c2 : ∀ k : ZMod L, cos (ang (k * ((2 : ℕ) : ZMod L))) = cos (2 * ang k) := fun k => by
    have : k * ((2 : ℕ) : ZMod L) = k + k := by push_cast; ring
    rw [this, cos_ang_add, two_mul]
  have c4 : ∀ k : ZMod L, cos (ang (k * ((4 : ℕ) : ZMod L))) = 2 * cos (2 * ang k) ^ 2 - 1 := fun k => by
    have : k * ((4 : ℕ) : ZMod L) = (k + k) + (k + k) := by push_cast; ring
    rw [this, cos_ang_add, cos_add]
    rw [cos_ang_add k k, sin_ang_add k k, ← two_mul, ← cos_add, ← two_mul, cos_two_mul]
  have s2 := sum_cos_mul _ (nz 2 (by norm_num) (by norm_num))
  have s4 := sum_cos_mul _ (nz 4 (by norm_num) (by norm_num))
  simp only [c2] at s2
  simp only [c4] at s4
  have e : ∑ k : ZMod L, (a + 2 * b * cos (2 * ang k)) ^ 2 = (L : ℝ) * (a ^ 2 + 2 * b ^ 2) := by
    have : ∀ k : ZMod L, (a + 2 * b * cos (2 * ang k)) ^ 2
        = (a ^ 2 + 2 * b ^ 2) + 4 * a * b * cos (2 * ang k) + 2 * b ^ 2 * (2 * cos (2 * ang k) ^ 2 - 1) :=
      fun k => by ring
    simp only [this, sum_add_distrib, ← mul_sum _ _ (4 * a * b), ← mul_sum _ _ (2 * b ^ 2), s2, s4]
    simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; ring
  rw [e]
  have : (a - 2 * b) ^ 2 ≤ 3 * (a ^ 2 + 2 * b ^ 2) := by nlinarith [sq_nonneg (a + b)]
  have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (L : ℝ) / 3)
  linarith

lemma diag_bound (h5 : 5 ≤ L) (s : ℝ) (v : ZMod L → ℝ) (hU : UU v ≤ (∑ j, v j ^ 2) / 2) :
    (∑ j, v j ^ 2) ^ 2 / L ≤ ∑ k, ‖What s v k k‖ ^ 2 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨a, ha⟩ : ∃ a, a = (2 / (L : ℝ)) * ∑ i, ((s + v i) ^ 2 - s ^ 2) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (1 / (L : ℝ)) * ∑ i, ((s + v i) * (s + v (i + 1)) - s ^ 2) := ⟨_, rfl⟩
  have e : ∀ k, ‖What s v k k‖ ^ 2 = (a + 2 * b * cos (2 * ang k)) ^ 2 := fun k => by
    rw [What_diag, Complex.norm_real, Real.norm_eq_abs, sq_abs, ha, hb]
  simp only [e]
  refine le_trans ?_ (sum_diag h5 a b)
  have sh : ∀ g : ZMod L → ℝ, ∑ i, g (i + 1) = ∑ i, g i := fun g => Equiv.sum_comp (Equiv.addRight 1) g
  obtain ⟨N2, hN2⟩ : ∃ N2, N2 = ∑ j, v j ^ 2 := ⟨_, rfl⟩
  rw [← hN2] at hU ⊢
  have hab : a - 2 * b = 4 * (N2 - UU v) / L := by
    have flat : ∀ X Y : ℝ, 2 * X - 2 * Y = 4 * (N2 - UU v) → 2 / (L : ℝ) * X - 2 * (1 / (L : ℝ) * Y) = 4 * (N2 - UU v) / L :=
      fun X Y h => by rw [← h]; ring
    rw [ha, hb]
    refine flat _ _ ?_
    have h1 : 2 * ∑ i, ((s + v i) ^ 2 - s ^ 2) - 2 * ∑ i, ((s + v i) * (s + v (i + 1)) - s ^ 2)
        = ∑ i, (4 * v i ^ 2 - 4 * ((v i + v (i + 1)) / 2) ^ 2
          + ((2 * s * v i + v i ^ 2) - (2 * s * v (i + 1) + v (i + 1) ^ 2))
          + (2 * v (i + 1) ^ 2 - 2 * v i ^ 2)) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    have z1 := sh fun i => 2 * s * v i + v i ^ 2
    have z2 := sh fun i => 2 * v i ^ 2
    rw [h1, sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, z1, z2,
      ← mul_sum, ← mul_sum, hN2, UU]
    ring
  rw [hab]
  have hU0 : 0 ≤ UU v := sum_nonneg fun _ _ => sq_nonneg _
  have hN0 : 0 ≤ N2 := by linarith
  have h2 : 2 * N2 / L ≤ 4 * (N2 - UU v) / L := div_le_div_of_nonneg_right (by linarith) hL.le
  have h3 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * N2 / (L : ℝ)) h2 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by positivity))
  have : (L : ℝ) / 3 * (2 * N2 / L) ^ 2 = 4 / 3 * (N2 ^ 2 / L) := by field_simp; ring
  rw [this]
  have : 0 ≤ N2 ^ 2 / (L : ℝ) := by positivity
  linarith

/-! ### Linear part -/
lemma Wlin_norm (s : ℝ) (v : ZMod L → ℝ) (k l : ZMod L) :
    ‖Wlin s v k l‖ ^ 2 = 4 * s ^ 2 * (cos (ang k) + cos (ang l)) ^ 2 * (2 + 2 * cos (ang k + ang l))
      * ‖hat v (k - l)‖ ^ 2 / (L : ℝ) ^ 2 := by
  have h1 : ‖ch l + ch (-k)‖ ^ 2 = 2 + 2 * cos (ang k + ang l) := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← conj_ch]
    simp only [Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, ch_re, ch_im, cos_add]
    linear_combination sin_sq_add_cos_sq (ang k) + sin_sq_add_cos_sq (ang l)
  simp only [Wlin, That, of_apply, norm_mul, mul_pow, norm_div, norm_one, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, h1]
  ring

lemma sum_shift (g : ZMod L → ZMod L → ℝ) : ∑ k, ∑ l, g k l = ∑ q, ∑ l, g (l + q) l := by
  rw [sum_comm, sum_comm (f := fun q l => g (l + q) l)]
  refine sum_congr rfl fun l _ => ?_
  exact (Equiv.sum_comp (Equiv.addLeft l) fun k => g k l).symm

lemma fro_Wlin_le (s : ℝ) (v : ZMod L → ℝ) : fro (Wlin s v) ≤ 64 * s ^ 2 * UU v := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have b : ∀ k l : ZMod L, ‖Wlin s v k l‖ ^ 2
      ≤ 64 * s ^ 2 / (L : ℝ) ^ 2 * ((1 + cos (ang (k - l))) / 2 * ‖hat v (k - l)‖ ^ 2) := fun k l => by
    rw [Wlin_norm, cos_sub_ang]
    have h1 : (cos (ang k) + cos (ang l)) ^ 2 ≤ 2 * (1 + cos (ang k - ang l)) := by
      rw [cos_sub]
      nlinarith [sq_nonneg (sin (ang k) + sin (ang l)), sin_sq_add_cos_sq (ang k), sin_sq_add_cos_sq (ang l)]
    have h2 : 2 + 2 * cos (ang k + ang l) ≤ 4 := by linarith [cos_le_one (ang k + ang l)]
    have h3 : 0 ≤ 2 + 2 * cos (ang k + ang l) := by linarith [neg_one_le_cos (ang k + ang l)]
    have h4 : 0 ≤ 2 * (1 + cos (ang k - ang l)) := by linarith [neg_one_le_cos (ang k - ang l)]
    have h5 := mul_le_mul h1 h2 h3 h4
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 4 * s ^ 2 * ‖hat v (k - l)‖ ^ 2 / (L : ℝ) ^ 2)
    refine le_trans (le_of_eq (by ring)) (h6.trans (le_of_eq (by ring)))
  refine (sum_le_sum fun k _ => sum_le_sum fun l _ => b k l).trans (le_of_eq ?_)
  rw [sum_shift]
  simp only [add_sub_cancel_left]
  rw [U_four, sum_comm]
  simp only [← mul_sum]
  rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  field_simp

/-- The pair weight in Psym. -/
noncomputable def P2 (θ s : ℝ) (k l : ZMod L) : ℝ :=
  G2 θ s (ang k) (ang l) * (4 * s ^ 2 * (cos (ang k) + cos (ang l)) ^ 2) * (2 + 2 * cos (ang k + ang l))

lemma Psym_grid (θ s : ℝ) (m : ZMod L) : Psym θ s L (ang m) = (1 / L) * ∑ l, P2 θ s (l + m) l := by
  unfold Psym
  congr 1
  refine sum_congr rfl fun l _ => ?_
  have h1 : cos (ang (l + m)) = cos (ang l + ang m) := cos_ang_add _ _
  have h2 : cos (2 * ang l + ang m) = cos (ang (l + m) + ang l) := by
    rw [cos_add (ang (l + m)), cos_ang_add l m, sin_ang_add l m, ← cos_add]; congr 1; ring
  have h3 : xx s (ang l + ang m) = xx s (ang (l + m)) := by
    unfold xx; rw [mul_pow, mul_pow (2 * s) (cos (ang (l + m))), h1]
  unfold P2 G2
  rw [h1, h2, h3]

lemma G2_symm (θ s a b : ℝ) : G2 θ s a b = G2 θ s b a := by
  unfold G2
  congr 1
  exact tsum_congr fun n => by rw [mul_comm]

lemma Hsym_neg (μ θ s : ℝ) (m : ZMod L) : Hsym μ θ s L (ang (-m)) = Hsym μ θ s L (ang m) := by
  unfold Hsym jsym
  rw [cos_ang_neg, Psym_grid, Psym_grid]
  congr 2
  refine Fintype.sum_equiv (Equiv.subRight m) _ _ fun l => ?_
  simp only [Equiv.subRight_apply, sub_add_cancel, ← sub_eq_add_neg]
  unfold P2
  rw [G2_symm, add_comm (cos (ang (l - m))), add_comm (ang (l - m))]

/-- The second variation is nonnegative on the grid points of the zone. -/
lemma Hsym_zone (μ θ s c ζ : ℝ) (ho : Odd L) (hc : 0 < c) (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (hH : ∀ x : ℝ, π / L ≤ x → x ≤ ζ → c * (x ^ 2 - (π / L) ^ 2) ≤ Hsym μ θ s L (π - x))
    (q : ZMod L) (hq : cos (ang q) ≤ -cos ζ) : 0 ≤ Hsym μ θ s L (ang q) := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hπ := pi_pos
  have hζπ : ζ ≤ π := by linarith [pi_gt_three]
  have hv : q.val < L := ZMod.val_lt q
  have ha0 : 0 ≤ ang q := by unfold ang; positivity
  have ha2 : ang q ≤ 2 * π := by
    unfold ang
    rw [div_le_iff₀ hL]
    have : (q.val : ℝ) ≤ L := by exact_mod_cast hv.le
    nlinarith
  obtain ⟨x, hx⟩ : ∃ x, x = π - ang q := ⟨_, rfl⟩
  have hax : |x| ≤ π := by rw [abs_le]; constructor <;> linarith
  have hxζ : |x| ≤ ζ := by
    have h1 : cos ζ ≤ cos |x| := by
      rw [cos_abs, hx, cos_pi_sub]; linarith
    by_contra h
    have := cos_lt_cos_of_nonneg_of_le_pi hζ.le hax (not_le.1 h)
    linarith
  have hxL : π / L ≤ |x| := by
    have e : x = π * (((L : ℤ) - 2 * (q.val : ℤ) : ℤ) : ℝ) / L := by
      rw [hx]; unfold ang; push_cast; field_simp
    have h1 : (1 : ℤ) ≤ |(L : ℤ) - 2 * (q.val : ℤ)| := by
      have : (L : ℤ) - 2 * (q.val : ℤ) ≠ 0 := fun h => by
        obtain ⟨r, hr⟩ := ho
        omega
      exact Int.one_le_abs this
    rw [e, abs_div, abs_mul, abs_of_pos hπ, abs_of_pos hL, ← Int.cast_abs]
    refine div_le_div_of_nonneg_right ?_ hL.le
    have : (1 : ℝ) ≤ ((|(L : ℤ) - 2 * (q.val : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h1
    nlinarith
  have h0 : 0 ≤ Hsym μ θ s L (π - |x|) := by
    refine le_trans (mul_nonneg hc.le ?_) (hH _ hxL hxζ)
    have := pow_le_pow_left₀ (by positivity : 0 ≤ π / (L : ℝ)) hxL 2
    linarith
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h] at h0
    have : π - x = ang q := by rw [hx]; ring
    rwa [this] at h0
  · rw [abs_of_neg h] at h0
    have hq0 : q ≠ 0 := fun hq0 => by
      have : ang q = 0 := by rw [hq0]; unfold ang; simp
      linarith
    have : π - -x = ang (-q) := by
      have hn : (-q).val = L - q.val := by
        haveI : NeZero q := ⟨hq0⟩
        exact ZMod.val_neg_of_ne_zero q
      rw [hx]; unfold ang
      rw [hn, Nat.cast_sub hv.le]
      field_simp; ring
    rw [this, Hsym_neg] at h0
    exact h0

/-! ### Quadratic part -/
lemma Jq_real (μ θ s : ℝ) (v : ZMod L → ℝ) :
    Jq μ θ s v = (μ / s) / 2 * UU v - eps μ θ s L * (∑ j, v j ^ 2 - UU v) := by
  have h : ∑ i, ((v i - v (i + 1)) / 2) ^ 2 = ∑ j, v j ^ 2 - UU v := by
    have sh : ∑ i, v (i + 1) ^ 2 = ∑ i, v i ^ 2 := Equiv.sum_comp (Equiv.addRight 1) fun i => v i ^ 2
    have : ∑ i, ((v i - v (i + 1)) / 2) ^ 2 + UU v = ∑ i, (v i ^ 2 + v (i + 1) ^ 2) / 2 := by
      unfold UU
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [← sum_div, sum_add_distrib, sh] at this
    linarith
  unfold Jq
  rw [h]; rfl

/-! ### Frequency sums -/
lemma om_pos (θ : ℝ) (hθ : 0 < θ) (n : ℕ) : 0 < om θ n := by unfold om; have := pi_pos; positivity
lemma om_mono (θa θ : ℝ) (h : θa ≤ θ) (n : ℕ) : om θa n ≤ om θ n := by
  unfold om; have := pi_pos; exact mul_le_mul_of_nonneg_left h (by positivity)

lemma om_summable (θ : ℝ) (hθ : 0 < θ) (p : ℕ) (hp : 2 ≤ p) : Summable fun n => 1 / om θ n ^ p := by
  have hc : 0 < π * θ := mul_pos pi_pos hθ
  have s0 : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ p := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by omega : 1 < p))
    simpa using this
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (s0.mul_left (1 / (π * θ) ^ p))
  · have := om_pos θ hθ n; positivity
  · have h1 : ((n : ℝ) + 1) * (π * θ) ≤ om θ n := by
      have : ((n : ℝ) + 1) ≤ 2 * n + 1 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        linarith
      unfold om
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right this hc.le
    have h2 := pow_le_pow_left₀ (by positivity) h1 p
    rw [mul_pow] at h2
    rw [div_mul_div_comm, one_mul, mul_comm ((π * θ) ^ p)]
    exact one_div_le_one_div_of_le (by positivity) h2

lemma xx_nonneg (s a : ℝ) : 0 ≤ xx s a := sq_nonneg _

lemma G2_term (θ s a b : ℝ) (hθ : 0 < θ) (n : ℕ) :
    0 ≤ 1 / ((xx s a + om θ n ^ 2) * (xx s b + om θ n ^ 2)) ∧
      1 / ((xx s a + om θ n ^ 2) * (xx s b + om θ n ^ 2)) ≤ 1 / om θ n ^ 4 := by
  have h := om_pos θ hθ n
  have ha := xx_nonneg s a
  have hb := xx_nonneg s b
  refine ⟨by positivity, one_div_le_one_div_of_le (by positivity) ?_⟩
  have e : om θ n ^ 4 = om θ n ^ 2 * om θ n ^ 2 := by ring
  rw [e]
  exact mul_le_mul (by linarith) (by linarith) (sq_nonneg _) (by positivity)

lemma G2_summable (θ s a b : ℝ) (hθ : 0 < θ) :
    Summable fun n => 1 / ((xx s a + om θ n ^ 2) * (xx s b + om θ n ^ 2)) :=
  Summable.of_nonneg_of_le (fun n => (G2_term θ s a b hθ n).1) (fun n => (G2_term θ s a b hθ n).2)
    (om_summable θ hθ 4 (by norm_num))

lemma G2_le (θa θb θ s a b : ℝ) (ha : 0 < θa) (h1 : θa ≤ θ) (h2 : θ ≤ θb) :
    G2 θ s a b ≤ 2 * θb * ∑' n, 1 / om θa n ^ 4 := by
  have hθ : 0 < θ := lt_of_lt_of_le ha h1
  unfold G2
  refine mul_le_mul (by linarith) ?_ (tsum_nonneg fun n => (G2_term θ s a b hθ n).1) (by linarith)
  refine (G2_summable θ s a b hθ).tsum_le_tsum (fun n => (G2_term θ s a b hθ n).2.trans ?_) (om_summable θa ha 4 (by norm_num))
  have := om_pos θa ha n
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ this.le (om_mono θa θ h1 n) 4)

lemma G2_ge (θa θb θ s a b K : ℝ) (ha : 0 < θa) (h1 : θa ≤ θ) (h2 : θ ≤ θb) (hs : 0 ≤ s) (hsK : s ≤ K) :
    2 * θa / (4 * K ^ 2 + (π * θb) ^ 2) ^ 2 ≤ G2 θ s a b := by
  have hθ : 0 < θ := lt_of_lt_of_le ha h1
  have hx : ∀ a, xx s a ≤ 4 * K ^ 2 := fun a => by
    have h3 := cos_sq_le_one a
    have h4 := pow_le_pow_left₀ hs hsK 2
    have e : xx s a = 4 * s ^ 2 * cos a ^ 2 := by unfold xx; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 4 * s ^ 2)
    linarith
  have h0 : om θ 0 = π * θ := by unfold om; simp
  have hle : om θ 0 ^ 2 ≤ (π * θb) ^ 2 := by
    rw [h0]; have := pi_pos
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h2 pi_pos.le) 2
  have t := (G2_summable θ s a b hθ).le_tsum 0 fun n _ => (G2_term θ s a b hθ n).1
  have hp := om_pos θ hθ 0
  have hxa := xx_nonneg s a
  have hxb := xx_nonneg s b
  have t' : 1 / (4 * K ^ 2 + (π * θb) ^ 2) ^ 2 ≤ 1 / ((xx s a + om θ 0 ^ 2) * (xx s b + om θ 0 ^ 2)) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [sq (4 * K ^ 2 + (π * θb) ^ 2)]
    exact mul_le_mul (add_le_add (hx a) hle) (add_le_add (hx b) hle) (by positivity) (by positivity)
  unfold G2
  rw [div_eq_mul_one_div]
  exact mul_le_mul (by linarith) (t'.trans t) (by positivity) (by linarith)

/-! ### Cubic part -/
lemma tri_add1 (D : ZMod L → ℝ) (A A' B C : Matrix (ZMod L) (ZMod L) ℂ) :
    tri D (A + A') B C = tri D A B C + tri D A' B C := by
  simp only [tri, Matrix.add_apply, add_mul, add_div, sum_add_distrib]
lemma tri_add2 (D : ZMod L → ℝ) (A B B' C : Matrix (ZMod L) (ZMod L) ℂ) :
    tri D A (B + B') C = tri D A B C + tri D A B' C := by
  simp only [tri, Matrix.add_apply, mul_add, add_mul, add_div, sum_add_distrib]
lemma tri_add3 (D : ZMod L → ℝ) (A B C C' : Matrix (ZMod L) (ZMod L) ℂ) :
    tri D A B (C + C') = tri D A B C + tri D A B C' := by
  simp only [tri, Matrix.add_apply, mul_add, add_div, sum_add_distrib]

lemma tri_le (D : ZMod L → ℝ) (d : ℝ) (hd : 0 < d) (hD : ∀ k, d ≤ D k) (A B C : Matrix (ZMod L) (ZMod L) ℂ) :
    ‖tri D A B C‖ ≤ 1 / d ^ 3 * (nf A * nf B * nf C) := by
  have term : ∀ k l m, ‖A k l * B l m * C m k / ((D k : ℂ) * D l * D m)‖
      ≤ 1 / d ^ 3 * (‖C m k‖ * (‖A k l‖ * ‖B l m‖)) := fun k l m => by
    have hp : ∀ k, 0 < D k := fun k => lt_of_lt_of_le hd (hD k)
    have h1 : d ^ 3 ≤ D k * D l * D m := by
      have e : d ^ 3 = d * d * d := by ring
      rw [e]
      exact mul_le_mul (mul_le_mul (hD k) (hD l) hd.le (hp k).le) (hD m) hd.le (mul_pos (hp k) (hp l)).le
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg (hp k).le,
      Complex.norm_of_nonneg (hp l).le, Complex.norm_of_nonneg (hp m).le, one_div_mul_eq_div]
    have e : ‖A k l‖ * ‖B l m‖ * ‖C m k‖ = ‖C m k‖ * (‖A k l‖ * ‖B l m‖) := by ring
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1
  have h1 : ‖tri D A B C‖ ≤ 1 / d ^ 3 * ∑ k, ∑ m, ‖C m k‖ * ∑ l, ‖A k l‖ * ‖B l m‖ := by
    unfold tri
    have h2 : ‖∑ k, ∑ l, ∑ m, A k l * B l m * C m k / ((D k : ℂ) * D l * D m)‖
        ≤ ∑ k, ∑ l, ∑ m, 1 / d ^ 3 * (‖C m k‖ * (‖A k l‖ * ‖B l m‖)) :=
      (norm_sum_le _ _).trans (sum_le_sum fun k _ => (norm_sum_le _ _).trans
        (sum_le_sum fun l _ => (norm_sum_le _ _).trans (sum_le_sum fun m _ => term k l m)))
    refine h2.trans (le_of_eq ?_)
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum, mul_sum]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  obtain ⟨E, hE⟩ : ∃ E : Matrix (ZMod L) (ZMod L) ℂ,
      E = Matrix.of fun k m => ((√(∑ l, ‖A k l‖ ^ 2) * √(∑ l, ‖B l m‖ ^ 2) : ℝ) : ℂ) := ⟨_, rfl⟩
  have h3 : ∑ k, ∑ m, ‖C m k‖ * ∑ l, ‖A k l‖ * ‖B l m‖ ≤ ∑ k, ∑ m, ‖Cᵀ k m‖ * ‖E k m‖ := by
    refine sum_le_sum fun k _ => sum_le_sum fun m _ => ?_
    rw [transpose_apply, hE, of_apply, Complex.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (entry_mul A B k m) (norm_nonneg _)
  refine h3.trans ((sum_norm_mul_le _ _).trans (le_of_eq ?_))
  have c : nf Cᵀ = nf C := by
    unfold nf fro
    congr 1
    exact sum_comm
  have ab : nf E = nf A * nf B := by
    have : fro E = fro A * fro B := by
      rw [← sum_rowcol]
      unfold fro
      refine sum_congr rfl fun k _ => sum_congr rfl fun m _ => ?_
      rw [hE, of_apply, Complex.norm_of_nonneg (by positivity), mul_pow,
        sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    unfold nf
    rw [this, sqrt_mul (fro_nonneg _)]
  rw [c, ab]; ring

lemma E3_le (θa θb θ s : ℝ) (ha : 0 < θa) (h1 : θa ≤ θ) (h2 : θ ≤ θb) (A R : Matrix (ZMod L) (ZMod L) ℂ)
    (h0 : ∀ n, tri (DD θ s L n) A A A = 0) :
    E3 θ s (A + R) (A + R) (A + R) ≤ 2 * θb / 3 * (∑' n, 1 / om θa n ^ 6)
      * (3 * nf A ^ 2 * nf R + 3 * nf A * nf R ^ 2 + nf R ^ 3) := by
  have hθ : 0 < θ := lt_of_lt_of_le ha h1
  obtain ⟨X, hX⟩ : ∃ X, X = 3 * nf A ^ 2 * nf R + 3 * nf A * nf R ^ 2 + nf R ^ 3 := ⟨_, rfl⟩
  rw [← hX]
  have hX0 : 0 ≤ X := by
    have := nf_nonneg A; have := nf_nonneg R; rw [hX]; positivity
  have S := om_summable θa ha 6 (by norm_num)
  have b : ∀ n, |(tri (DD θ s L n) (A + R) (A + R) (A + R)).re| ≤ 1 / om θa n ^ 6 * X := fun n => by
    have hp := om_pos θa ha n
    have hd : ∀ k, om θa n ^ 2 ≤ DD θ s L n k := fun k => by
      have := pow_le_pow_left₀ hp.le (om_mono θa θ h1 n) 2
      unfold DD; have := xx_nonneg s (ang k); linarith
    have T := fun A B C => tri_le (DD θ s L n) _ (pow_pos hp 2) hd A B C
    have e : (om θa n ^ 2) ^ 3 = om θa n ^ 6 := by ring
    simp only [e] at T
    refine (Complex.abs_re_le_norm _).trans ?_
    have ex : tri (DD θ s L n) (A + R) (A + R) (A + R)
        = tri (DD θ s L n) A A R + tri (DD θ s L n) A R A + tri (DD θ s L n) R A A + tri (DD θ s L n) A R R
          + tri (DD θ s L n) R A R + tri (DD θ s L n) R R A + tri (DD θ s L n) R R R := by
      simp only [tri_add1, tri_add2, tri_add3, h0, zero_add]; ring
    have n7 : ∀ a b c d e f g : ℂ, ‖a + b + c + d + e + f + g‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ :=
      fun a b c d e f g => by
        have h1 := norm_add_le (a + b + c + d + e + f) g
        have h2 := norm_add_le (a + b + c + d + e) f
        have h3 := norm_add_le (a + b + c + d) e
        have h4 := norm_add_le (a + b + c) d
        have h5 := norm_add_le (a + b) c
        have h6 := norm_add_le a b
        linarith
    rw [ex]
    refine (n7 _ _ _ _ _ _ _).trans ?_
    have t1 := T A A R
    have t2 := T A R A
    have t3 := T R A A
    have t4 := T A R R
    have t5 := T R A R
    have t6 := T R R A
    have t7 := T R R R
    have e7 : 1 / om θa n ^ 6 * X = 1 / om θa n ^ 6 * (nf A * nf A * nf R) + 1 / om θa n ^ 6 * (nf A * nf R * nf A)
        + 1 / om θa n ^ 6 * (nf R * nf A * nf A) + 1 / om θa n ^ 6 * (nf A * nf R * nf R)
        + 1 / om θa n ^ 6 * (nf R * nf A * nf R) + 1 / om θa n ^ 6 * (nf R * nf R * nf A)
        + 1 / om θa n ^ 6 * (nf R * nf R * nf R) := by rw [hX]; ring
    linarith
  unfold E3
  have Sa : Summable fun n => |(tri (DD θ s L n) (A + R) (A + R) (A + R)).re| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) b (S.mul_right X)
  have t : ∑' n, (tri (DD θ s L n) (A + R) (A + R) (A + R)).re ≤ (∑' n, 1 / om θa n ^ 6) * X := by
    rw [← tsum_mul_right]
    exact Sa.of_abs.tsum_le_tsum (fun n => (le_abs_self _).trans (b n)) (S.mul_right X)
  have hS0 : 0 ≤ (∑' n, 1 / om θa n ^ 6) * X :=
    mul_nonneg (tsum_nonneg fun n => by have := om_pos θa ha n; positivity) hX0
  have := mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ 2 * θ / 3)
  have := mul_le_mul_of_nonneg_right (by linarith : 2 * θ / 3 ≤ 2 * θb / 3) hS0
  linarith

/-! ### The zone -/
lemma zone_add (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ < 1) (a b : ZMod L) (ha : cos (ang a) ≤ -cos ζ)
    (hb : cos (ang b) ≤ -cos ζ) : -cos ζ < cos (ang (a + b)) := by
  have hc : 1 / 2 < cos ζ := by
    rw [← cos_pi_div_three]
    exact cos_lt_cos_of_nonneg_of_le_pi hζ.le (by linarith [pi_pos]) (by linarith [pi_gt_three])
  have hc1 : cos ζ ≤ 1 := cos_le_one _
  rw [cos_ang_add, cos_add]
  obtain ⟨c, hcd⟩ : ∃ c, c = cos ζ := ⟨_, rfl⟩
  rw [← hcd] at ha hb hc hc1 ⊢
  have sa : sin (ang a) ^ 2 ≤ 1 - c ^ 2 := by
    have : c ^ 2 ≤ cos (ang a) ^ 2 := by nlinarith
    linarith [sin_sq_add_cos_sq (ang a)]
  have sb : sin (ang b) ^ 2 ≤ 1 - c ^ 2 := by
    have : c ^ 2 ≤ cos (ang b) ^ 2 := by nlinarith
    linarith [sin_sq_add_cos_sq (ang b)]
  have pc : c ^ 2 ≤ cos (ang a) * cos (ang b) := by
    have := mul_le_mul (show c ≤ -cos (ang a) by linarith) (show c ≤ -cos (ang b) by linarith)
      (by linarith) (by linarith)
    nlinarith
  have ps : sin (ang a) * sin (ang b) ≤ 1 - c ^ 2 := by
    nlinarith [sq_nonneg (sin (ang a) - sin (ang b))]
  nlinarith [mul_pos (show 0 < 2 * c - 1 by linarith) (show 0 < c + 1 by linarith)]

lemma Q2_split (θ s g gm : ℝ) (Z : ZMod L → Prop) [DecidablePred Z] (hZ0 : ¬ Z 0)
    (hg : ∀ k l : ZMod L, g ≤ G2 θ s (ang k) (ang l)) (hgm : ∀ k l : ZMod L, G2 θ s (ang k) (ang l) ≤ gm)
    (hg0 : 0 ≤ g) (W A P : Matrix (ZMod L) (ZMod L) ℂ) (hA : ∀ k l, ¬ Z (k - l) → A k l = 0)
    (hW : ∀ k l, Z (k - l) → W k l = A k l + P k l) :
    g / 2 * (∑ k, ‖W k k‖ ^ 2) + Q2 θ s A - gm * (nf A * nf P) ≤ Q2 θ s W := by
  have hgm0 : 0 ≤ gm := hg0.trans ((hg 0 0).trans (hgm 0 0))
  have pt : ∀ k l, (if k = l then g * ‖W k k‖ ^ 2 else 0) + G2 θ s (ang k) (ang l) * ‖A k l‖ ^ 2
      - 2 * gm * (‖A k l‖ * ‖P k l‖) ≤ G2 θ s (ang k) (ang l) * ‖W k l‖ ^ 2 := fun k l => by
    have hG0 : 0 ≤ G2 θ s (ang k) (ang l) := hg0.trans (hg k l)
    have hAP : 0 ≤ ‖A k l‖ * ‖P k l‖ := by positivity
    have gmAP := mul_nonneg hgm0 hAP
    by_cases hz : Z (k - l)
    · have hne : k ≠ l := fun h => hZ0 (by rwa [h, sub_self] at hz)
      rw [if_neg hne, zero_add, hW k l hz]
      have h1 : ‖A k l‖ ^ 2 - 2 * (‖A k l‖ * ‖P k l‖) ≤ ‖A k l + P k l‖ ^ 2 := by
        have h2 : ‖A k l‖ - ‖P k l‖ ≤ ‖A k l + P k l‖ := by
          have := norm_sub_norm_le (A k l) (-(P k l))
          simpa [norm_neg, sub_neg_eq_add] using this
        rcases le_or_gt ‖P k l‖ ‖A k l‖ with h | h
        · have := pow_le_pow_left₀ (sub_nonneg.2 h) h2 2
          nlinarith [sq_nonneg ‖P k l‖]
        · nlinarith [sq_nonneg ‖A k l + P k l‖, norm_nonneg (A k l)]
      have h3 := mul_le_mul_of_nonneg_left h1 hG0
      have h4 := mul_le_mul_of_nonneg_right (hgm k l) hAP
      linarith
    · have z : ‖A k l‖ = 0 := by rw [hA k l hz, norm_zero]
      rw [z]
      split_ifs with h
      · subst h
        have := mul_le_mul_of_nonneg_right (hg k k) (sq_nonneg ‖W k k‖)
        linarith
      · have := mul_nonneg hG0 (sq_nonneg ‖W k l‖)
        linarith
  have tot := sum_le_sum fun k (_ : k ∈ univ) => sum_le_sum fun l (_ : l ∈ univ) => pt k l
  simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq, mem_univ, if_true, ← mul_sum] at tot
  have cs := mul_le_mul_of_nonneg_left (sum_norm_mul_le A P) (by positivity : 0 ≤ 2 * gm)
  unfold Q2
  linarith

end Fourier

/-! ### Assembly -/
lemma quart_pt (s x y : ℝ) : x ^ 4 + y ^ 4
    ≤ 2 * (((s + x) ^ 2 + (s + y) ^ 2) - (s ^ 2 + s ^ 2)) ^ 2 + 32 * s ^ 2 * ((y + x) / 2) ^ 2 := by
  obtain ⟨p, hp⟩ : ∃ p, p = 4 * s * ((y + x) / 2) := ⟨_, rfl⟩
  have e : ((s + x) ^ 2 + (s + y) ^ 2) - (s ^ 2 + s ^ 2) = p + (x ^ 2 + y ^ 2) := by rw [hp]; ring
  have e2 : 32 * s ^ 2 * ((y + x) / 2) ^ 2 = 2 * p ^ 2 := by rw [hp]; ring
  rw [e, e2]
  have h1 : x ^ 4 + y ^ 4 ≤ (x ^ 2 + y ^ 2) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  nlinarith [sq_nonneg (2 * p + (x ^ 2 + y ^ 2))]

set_option maxHeartbeats 1000000 in
/-- The estimate for perturbations whose bonds stay bounded. -/
lemma window_bounded (hLB : LowerBound) (hC : Coercive) (μ θa θb c C ζ : ℝ) (hμ : 0 < μ) (ha : 0 < θa)
    (hab : θa ≤ θb) (hc : 0 < c) (hC0 : 0 < C) (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    ∃ L₀ : ℕ, 5 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → Odd L → ∀ θ s, θa ≤ θ → θ ≤ θb → IsRay μ θ L s →
      s ≤ 1 + 2 / μ → 0 < eps μ θ s L → eps μ θ s L ≤ C / (L : ℝ) ^ 2 →
      (∀ x : ℝ, π / L ≤ x → x ≤ ζ → c * (x ^ 2 - (π / L) ^ 2) ≤ Hsym μ θ s L (π - x)) →
      ∀ v : ZMod L → ℝ, v ≠ 0 → (∀ j, |s + v j| ≤ 1 + 2 / μ) →
        freeEnergy μ θ (fun _ : ZMod L => s) < freeEnergy μ θ (fun j => s + v j) := by
  have hπ := pi_pos
  obtain ⟨K, hKd⟩ : ∃ K, K = 1 + 2 / μ := ⟨_, rfl⟩
  rw [← hKd]
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 2 / μ := by positivity
    linarith
  have hK0 : 0 < K := by linarith
  have hθb : 0 < θb := lt_of_lt_of_le ha hab
  obtain ⟨c0, hc0d⟩ : ∃ c0, c0 = 2 * θa * ((π * θa) ^ 2 / (2 * (36 * K ^ 2 + (π * θb) ^ 2) ^ 3)) := ⟨_, rfl⟩
  have hc0 : 0 < c0 := by rw [hc0d]; positivity
  have hcz : 0 < 1 - cos ζ := by
    have := cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_gt_three] : ζ ≤ π) hζ
    rw [cos_zero] at this; linarith
  obtain ⟨a1, ha1d⟩ : ∃ a1, a1 = 2 * K * C / μ := ⟨_, rfl⟩
  have ha1 : 0 < a1 := by rw [ha1d]; positivity
  obtain ⟨a2, ha2d⟩ : ∃ a2, a2 = C / c0 + 16 * K ^ 2 * a1 := ⟨_, rfl⟩
  have ha2 : 0 < a2 := by rw [ha2d]; positivity
  obtain ⟨a3, ha3d⟩ : ∃ a3, a3 = 2 * a1 / (1 - cos ζ) := ⟨_, rfl⟩
  have ha3 : 0 < a3 := by rw [ha3d]; positivity
  obtain ⟨A, hAd⟩ : ∃ A, A = 1 + 2 * a1 + a2 + a3 := ⟨_, rfl⟩
  have hA : 0 < A := by rw [hAd]; positivity
  obtain ⟨j0, hj0d⟩ : ∃ j0, j0 = μ / K * (1 - cos ζ) / 4 := ⟨_, rfl⟩
  have hj0 : 0 < j0 := by rw [hj0d]; positivity
  obtain ⟨g0, hg0d⟩ : ∃ g0, g0 = 2 * θa / (4 * K ^ 2 + (π * θb) ^ 2) ^ 2 := ⟨_, rfl⟩
  have hg0 : 0 < g0 := by rw [hg0d]; positivity
  obtain ⟨gm, hgmd⟩ : ∃ gm, gm = 2 * θb * ∑' n, 1 / om θa n ^ 4 := ⟨_, rfl⟩
  obtain ⟨S6, hS6d⟩ : ∃ S6, S6 = ∑' n, 1 / om θa n ^ 6 := ⟨_, rfl⟩
  have hgm : 0 ≤ gm := by
    rw [hgmd]
    exact mul_nonneg (by linarith) (tsum_nonneg fun n => by have := om_pos θa ha n; positivity)
  have hS6 : 0 ≤ S6 := by
    rw [hS6d]; exact tsum_nonneg fun n => by have := om_pos θa ha n; positivity
  obtain ⟨Kc, hKcd⟩ : ∃ Kc, Kc = 32 * K * gm + 2 * θb * S6 * (8 * K) ^ 3 + 1 := ⟨_, rfl⟩
  have hKc : 0 < Kc := by
    have h1 : 0 ≤ 32 * K * gm := by positivity
    have h2 : 0 ≤ 2 * θb * S6 * (8 * K) ^ 3 := by positivity
    linarith
  obtain ⟨η, hηd⟩ : ∃ η, η = min (j0 / 2) (g0 / 2 / A) / (17 * Kc) := ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηd]; exact div_pos (lt_min (by positivity) (by positivity)) (by positivity)
  obtain ⟨B, hBd⟩ : ∃ B, B = max (A * (1 + 1 / η ^ 2)) (2 * C / j0) := ⟨_, rfl⟩
  refine ⟨max 5 ⌈B⌉₊, le_max_left _ _, ?_⟩
  intro L _ hL ho θ s h1 h2 hs hsK heps hepsC hH v hv hbd
  have h5 : 5 ≤ L := le_trans (le_max_left _ _) hL
  have hLB' : B ≤ L := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hL)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hLA : A * (1 + 1 / η ^ 2) ≤ L := le_trans (by rw [hBd]; exact le_max_left _ _) hLB'
  have hLj : 2 * C / j0 ≤ L := le_trans (by rw [hBd]; exact le_max_right _ _) hLB'
  have hθ : 0 < θ := lt_of_lt_of_le ha h1
  have hs0 : 0 < s := by linarith [hs.1]
  have hsK' : s ≤ K := hsK
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨N2, hN2d⟩ : ∃ N2, N2 = ∑ j, v j ^ 2 := ⟨_, rfl⟩
  have hN2 : 0 < N2 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    have : v j ≠ 0 := hj
    rw [hN2d]
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ _, by positivity⟩
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = eps μ θ s L := ⟨_, rfl⟩
  have hεL : ε ≤ C / (L : ℝ) ^ 2 := by rw [hεd]; exact hepsC
  have hε0 : 0 < ε := by rw [hεd]; exact heps
  -- step 1: coercivity
  have co := hC μ θ s (3 * K) L v hμ hθ h5 hs (by linarith) (fun j => (hbd j).trans (by linarith))
  have hcM : c0 ≤ 2 * θ * (om θ 0 ^ 2 / (2 * (4 * (3 * K) ^ 2 + om θ 0 ^ 2) ^ 3)) := by
    have e0 : om θ 0 = π * θ := by unfold om; simp
    have e1 : 4 * (3 * K) ^ 2 = 36 * K ^ 2 := by ring
    rw [e0, e1, hc0d]
    have p1 : π * θa ≤ π * θ := mul_le_mul_of_nonneg_left h1 hπ.le
    have p2 : π * θ ≤ π * θb := mul_le_mul_of_nonneg_left h2 hπ.le
    have q1 := pow_le_pow_left₀ (by positivity) p1 2
    have q2 := pow_le_pow_left₀ (by positivity) p2 2
    refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
    refine div_le_div₀ (by positivity) q1 (by positivity) ?_
    have := pow_le_pow_left₀ (by positivity : 0 ≤ 36 * K ^ 2 + (π * θ) ^ 2)
      (by linarith : 36 * K ^ 2 + (π * θ) ^ 2 ≤ 36 * K ^ 2 + (π * θb) ^ 2) 3
    linarith
  have co' : Jq μ θ s v + c0 * fro (What s v) ≤ 0 := by
    have := mul_le_mul_of_nonneg_right hcM (fro_nonneg (What s v))
    linarith
  rw [Jq_real, ← hεd, ← hN2d] at co'
  have hU0 : 0 ≤ UU v := sum_nonneg fun _ _ => sq_nonneg _
  have hUN : UU v ≤ N2 := by rw [hN2d]; exact UU_le v
  have hf0 := mul_nonneg hc0.le (fro_nonneg (What s v))
  have hεN : ε * (N2 - UU v) ≤ C / (L : ℝ) ^ 2 * N2 :=
    mul_le_mul hεL (by linarith) (by linarith) (by positivity)
  have hU : UU v ≤ a1 * N2 / (L : ℝ) ^ 2 := by
    have h3 : μ / K / 2 * UU v ≤ μ / s / 2 * UU v := by
      refine mul_le_mul_of_nonneg_right ?_ hU0
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hμ.le hs0 hsK') (by norm_num)
    have h4 : μ / K / 2 * UU v ≤ C / (L : ℝ) ^ 2 * N2 := by linarith
    have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * K / μ)
    have e1 : 2 * K / μ * (μ / K / 2 * UU v) = UU v := by field_simp
    have e2 : 2 * K / μ * (C / (L : ℝ) ^ 2 * N2) = a1 * N2 / (L : ℝ) ^ 2 := by rw [ha1d]; ring
    linarith
  have hfro : fro (What s v) ≤ C / c0 * N2 / (L : ℝ) ^ 2 := by
    have h3 : 0 ≤ μ / s / 2 * UU v := by positivity
    have h4 : c0 * fro (What s v) ≤ C / (L : ℝ) ^ 2 * N2 := by linarith
    have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 1 / c0)
    have e1 : 1 / c0 * (c0 * fro (What s v)) = fro (What s v) := by field_simp
    have e2 : 1 / c0 * (C / (L : ℝ) ^ 2 * N2) = C / c0 * N2 / (L : ℝ) ^ 2 := by ring
    linarith
  have hquart : ∑ j, v j ^ 4 ≤ a2 * N2 / (L : ℝ) ^ 2 := by
    have dg : ∑ i : ZMod L, (((s + v i) ^ 2 + (s + v (i - 1)) ^ 2) - (s ^ 2 + s ^ 2)) ^ 2 ≤ fro (What s v) := by
      rw [fro_What]
      refine sum_le_sum fun i _ => ?_
      refine le_trans (le_of_eq ?_) (single_le_sum (fun j _ => sq_nonneg _) (mem_univ i))
      rw [ring_sq_apply _ (by omega), ring_sq_apply _ (by omega)]
    have sh : ∀ g : ZMod L → ℝ, ∑ i, g (i - 1) = ∑ i, g i := fun g => Equiv.sum_comp (Equiv.subRight 1) g
    have hU' : ∑ i, ((v (i - 1) + v i) / 2) ^ 2 = UU v := by
      have := sh fun i => ((v i + v (i + 1)) / 2) ^ 2
      simpa only [sub_add_cancel, UU] using this
    have pt : ∀ i, v i ^ 4 + v (i - 1) ^ 4
        ≤ 2 * (((s + v i) ^ 2 + (s + v (i - 1)) ^ 2) - (s ^ 2 + s ^ 2)) ^ 2
          + 32 * s ^ 2 * ((v (i - 1) + v i) / 2) ^ 2 := fun i => by
      exact quart_pt s (v i) (v (i - 1))
    have tot := sum_le_sum fun i (_ : i ∈ univ) => pt i
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hU', sh fun i => v i ^ 4] at tot
    have h3 : 16 * s ^ 2 * UU v ≤ 16 * K ^ 2 * (a1 * N2 / (L : ℝ) ^ 2) := by
      have := pow_le_pow_left₀ hs0.le hsK' 2
      exact mul_le_mul (by linarith) hU hU0 (by positivity)
    have e : a2 * N2 / (L : ℝ) ^ 2 = C / c0 * N2 / (L : ℝ) ^ 2 + 16 * K ^ 2 * (a1 * N2 / (L : ℝ) ^ 2) := by
      rw [ha2d]; ring
    linarith
  -- sizes
  have hN4 : N2 ^ 2 ≤ L * ∑ j, v j ^ 4 := by
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j : ZMod L => v j ^ 2)
    rw [card_univ, ZMod.card] at this
    have e : ∀ j : ZMod L, (v j ^ 2) ^ 2 = v j ^ 4 := fun j => by ring
    rw [hN2d]
    simpa only [e] using this
  have hN2A : N2 ≤ a2 / L := by
    have h3 : N2 * N2 ≤ a2 / L * N2 := by
      have := mul_le_mul_of_nonneg_left hquart hL0.le
      have e : (L : ℝ) * (a2 * N2 / (L : ℝ) ^ 2) = a2 / L * N2 := by field_simp
      rw [← sq]; linarith
    exact le_of_mul_le_mul_right h3 hN2
  obtain ⟨N, hNd⟩ : ∃ N, N = √N2 := ⟨_, rfl⟩
  have hNsq : N ^ 2 = N2 := by rw [hNd]; exact sq_sqrt hN2.le
  have hN0 : 0 < N := by rw [hNd]; exact sqrt_pos.2 hN2
  obtain ⟨h, hhd⟩ : ∃ h, h = A / (L : ℝ) := ⟨_, rfl⟩
  have hh : 0 < h := by rw [hhd]; exact div_pos hA hL0
  have hAL : A ≤ L := by
    have : A * 1 ≤ A * (1 + 1 / η ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hA.le
      have : 0 ≤ 1 / η ^ 2 := by positivity
      linarith
    linarith
  have hh1 : h ≤ 1 := by rw [hhd, div_le_one hL0]; exact hAL
  have hhη : h ≤ η ^ 2 := by
    have h3 : A * (1 / η ^ 2) ≤ L := by
      refine le_trans (mul_le_mul_of_nonneg_left (by linarith) hA.le) hLA
    rw [mul_one_div, div_le_iff₀ (by positivity)] at h3
    rw [hhd, div_le_iff₀ hL0]; linarith
  have hsh : √h ≤ η := by
    have := sqrt_le_sqrt hhη
    rwa [sqrt_sq hη.le] at this
  have small : ∀ a : ℝ, a ≤ A ^ 2 → ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ a * N2 / (L : ℝ) ^ 2 → x ≤ h * N := by
    intro a haA x hx hxa
    refine (sq_le_sq₀ hx (by positivity)).1 (hxa.trans ?_)
    have e : (h * N) ^ 2 = A ^ 2 * N2 / (L : ℝ) ^ 2 := by rw [mul_pow, hNsq, hhd]; ring
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right haA hN2.le) (by positivity)
  have hA1 : 1 ≤ A := by linarith
  have hAA : A ≤ A ^ 2 := by nlinarith only [hA1]
  have hN1 : N ≤ 1 := by
    have : N2 ≤ 1 := by
      refine hN2A.trans ?_
      rw [div_le_one hL0]
      linarith
    rw [hNd]; exact sqrt_le_one.2 this
  -- split
  classical
  obtain ⟨Z0, hZ0d⟩ : ∃ Z0 : ZMod L → Prop, ∀ q, Z0 q ↔ cos (ang q) ≤ -cos ζ :=
    ⟨fun q => cos (ang q) ≤ -cos ζ, fun _ => Iff.rfl⟩
  obtain ⟨w, hw⟩ := synth (fun q => if Z0 q then hat v q else 0) (fun q => by
    have : Z0 (-q) ↔ Z0 q := by rw [hZ0d, hZ0d, cos_ang_neg]
    by_cases hz : Z0 q
    · rw [if_pos hz, if_pos (this.2 hz), hat_conj]
    · rw [if_neg hz, if_neg (mt this.1 hz), map_zero])
  obtain ⟨z, hzd⟩ : ∃ z : ZMod L → ℝ, z = fun j => v j - w j := ⟨_, rfl⟩
  have hwz : v = fun j => w j + z j := funext fun j => by simp only [hzd]; ring
  have hz : ∀ q, hat z q = if Z0 q then 0 else hat v q := fun q => by
    have e := hat_add w z q
    rw [← hwz, hw] at e
    by_cases hq : Z0 q
    · rw [if_pos hq] at e ⊢
      linear_combination -e
    · rw [if_neg hq] at e ⊢
      linear_combination -e
  obtain ⟨Z2, hZ2d⟩ : ∃ Z2, Z2 = ∑ j, z j ^ 2 := ⟨_, rfl⟩
  have hZ2 : 0 ≤ Z2 := by rw [hZ2d]; exact sum_nonneg fun _ _ => sq_nonneg _
  have hW2N : ∑ j, w j ^ 2 ≤ N2 := by
    have h3 : ∑ q, ‖hat w q‖ ^ 2 ≤ ∑ q, ‖hat v q‖ ^ 2 := by
      refine sum_le_sum fun q _ => ?_
      rw [hw]
      split_ifs
      · exact le_rfl
      · rw [norm_zero]; simp
    rw [parseval, parseval, ← hN2d] at h3
    exact le_of_mul_le_mul_left h3 hL0
  have hUw : UU w ≤ UU v := by
    rw [U_four, U_four]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun q _ => ?_) (by positivity)
    have : 0 ≤ (1 + cos (ang q)) / 2 := by linarith [neg_one_le_cos (ang q)]
    refine mul_le_mul_of_nonneg_left ?_ this
    rw [hw]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; simp
  have hZU : Z2 ≤ 2 * UU v / (1 - cos ζ) := by
    have h3 : ∑ q, ‖hat z q‖ ^ 2 ≤ ∑ q, 2 / (1 - cos ζ) * ((1 + cos (ang q)) / 2 * ‖hat v q‖ ^ 2) := by
      refine sum_le_sum fun q _ => ?_
      rw [hz]
      have p : 0 ≤ (1 + cos (ang q)) := by linarith [neg_one_le_cos (ang q)]
      split_ifs with hq
      · rw [norm_zero]
        have : 0 ≤ 2 / (1 - cos ζ) * ((1 + cos (ang q)) / 2 * ‖hat v q‖ ^ 2) := by positivity
        simpa using this
      · have h4 : 1 - cos ζ ≤ 1 + cos (ang q) := by
          have : -cos ζ < cos (ang q) := not_le.1 (mt (hZ0d q).2 hq)
          linarith
        have h5 : 1 ≤ 2 / (1 - cos ζ) * ((1 + cos (ang q)) / 2) := by
          rw [div_mul_div_comm, le_div_iff₀ (by positivity)]; linarith
        have := mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖hat v q‖)
        linarith
    rw [parseval, ← mul_sum, ← hZ2d] at h3
    have e : ∑ q, (1 + cos (ang q)) / 2 * ‖hat v q‖ ^ 2 = L * UU v := by rw [U_four]; field_simp
    rw [e] at h3
    have e2 : 2 / (1 - cos ζ) * (L * UU v) = L * (2 * UU v / (1 - cos ζ)) := by ring
    rw [e2] at h3
    exact le_of_mul_le_mul_left h3 hL0
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = √Z2 := ⟨_, rfl⟩
  have hZsq : Z ^ 2 = Z2 := by rw [hZd]; exact sq_sqrt hZ2
  have hZ0' : 0 ≤ Z := by rw [hZd]; exact sqrt_nonneg _
  obtain ⟨D, hDd⟩ : ∃ D, D = √(UU w) := ⟨_, rfl⟩
  have hUw0 : 0 ≤ UU w := sum_nonneg fun _ _ => sq_nonneg _
  have hDsq : D ^ 2 = UU w := by rw [hDd]; exact sq_sqrt hUw0
  have hD0 : 0 ≤ D := by rw [hDd]; exact sqrt_nonneg _
  have hDN : D ≤ h * N := by
    refine small a1 (le_trans ?_ hAA) D hD0 (by rw [hDsq]; exact hUw.trans hU)
    linarith
  have hZN : Z ≤ h * N := by
    refine small a3 (le_trans ?_ hAA) Z hZ0' ?_
    · linarith
    · rw [hZsq]
      refine hZU.trans ?_
      have e : a3 * N2 / (L : ℝ) ^ 2 = 2 * (a1 * N2 / (L : ℝ) ^ 2) / (1 - cos ζ) := by rw [ha3d]; ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) hcz.le
  -- the maximum
  obtain ⟨j1, -, hj1⟩ := exists_max_image univ (fun j => |v j|) ⟨0, mem_univ _⟩
  obtain ⟨m, hmd⟩ : ∃ m, m = |v j1| := ⟨_, rfl⟩
  have hm : ∀ j, |v j| ≤ m := fun j => by rw [hmd]; exact hj1 j (mem_univ _)
  have hm0 : 0 ≤ m := by rw [hmd]; exact abs_nonneg _
  have hm4 : m ^ 4 ≤ ∑ j, v j ^ 4 := by
    have : m ^ 4 = v j1 ^ 4 := by
      rw [hmd]; exact Even.pow_abs (by decide) _
    rw [this]
    exact single_le_sum (f := fun j => v j ^ 4) (fun j _ => by positivity) (mem_univ j1)
  have hm2 : m ^ 2 ≤ h * N := by
    refine small a2 (le_trans ?_ hAA) (m ^ 2) (sq_nonneg _) ?_
    · linarith
    · have e : (m ^ 2) ^ 2 = m ^ 4 := by ring
      rw [e]; exact hm4.trans hquart
  have hmN : m ≤ N := by
    refine (sq_le_sq₀ hm0 hN0.le).1 ?_
    rw [hNsq, hmd, sq_abs, hN2d]
    exact single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (mem_univ j1)
  -- lower bound
  have low := hLB μ θ s L v hμ hθ h5 hs
  have hU2 : UU v ≤ N2 / 2 := by
    refine hU.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h3 : 2 * a1 ≤ L := le_trans (by linarith only [hAd, ha2, ha3]) hAL
    have h4 : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hL1]
    have := mul_le_mul_of_nonneg_right (h3.trans h4) hN2.le
    linarith
  have dgl : N2 ^ 2 / L ≤ ∑ k, ‖What s v k k‖ ^ 2 := by
    rw [hN2d] at hU2 ⊢; exact diag_bound h5 s v hU2
  have hTv : That v = That w + That z := by rw [← That_add, ← hwz]
  have hWsplit : What s v = Wlin s w + (Wlin s z + That v * That v) := by
    have : Wlin s v = Wlin s w + Wlin s z := by rw [← Wlin_add, ← hwz]
    rw [What, this]; abel
  have suppw : ∀ k l, ¬ Z0 (k - l) → Wlin s w k l = 0 := fun k l hkl => by
    simp only [Wlin, That, of_apply, hw, if_neg hkl, mul_zero, zero_mul]
  have suppA : ∀ k l, ¬ Z0 (k - l) → That w k l = 0 := fun k l hkl => by
    simp only [That, of_apply, hw, if_neg hkl, mul_zero, zero_mul]
  obtain ⟨P, hPd⟩ : ∃ P, P = That w * That z + That z * That w + That z * That z := ⟨_, rfl⟩
  have zonepart : ∀ k l, Z0 (k - l) → What s v k l = Wlin s w k l + P k l := fun k l hkl => by
    have h3 : Wlin s z k l = 0 := by
      simp only [Wlin, That, of_apply, hz, if_pos hkl, mul_zero, zero_mul]
    have h4 : (That w * That w) k l = 0 := by
      rw [Matrix.mul_apply]
      refine sum_eq_zero fun i _ => ?_
      by_cases h1 : Z0 (k - i)
      · by_cases h2 : Z0 (i - l)
        · have := zone_add ζ hζ hζ1 _ _ ((hZ0d _).1 h1) ((hZ0d _).1 h2)
          rw [sub_add_sub_cancel] at this
          exact absurd ((hZ0d _).1 hkl) (not_le.2 this)
        · rw [suppA _ _ h2, mul_zero]
      · rw [suppA _ _ h1, zero_mul]
    have h5 : That v * That v = That w * That w + P := by
      rw [hTv, hPd]
      simp only [Matrix.add_mul, Matrix.mul_add]
      abel
    rw [hWsplit, h5]
    simp only [Matrix.add_apply, h3, h4, zero_add]
  have hZ00 : ¬ Z0 0 := by
    have e : ang (0 : ZMod L) = 0 := by unfold ang; simp
    rw [hZ0d, e, cos_zero, not_le]
    have : 0 ≤ cos ζ := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [pi_gt_three]⟩
    linarith
  have qs := Q2_split θ s g0 gm Z0 hZ00
    (fun k l => by rw [hg0d]; exact G2_ge θa θb θ s _ _ K ha h1 h2 hs0.le hsK')
    (fun k l => by rw [hgmd]; exact G2_le θa θb θ s _ _ ha h1 h2)
    hg0.le (What s v) (Wlin s w) P suppw zonepart
  have cubic := E3_le θa θb θ s ha h1 h2 (Wlin s w) (Wlin s z + That v * That v) (fun n => by
    unfold tri
    refine sum_eq_zero fun k _ => sum_eq_zero fun l _ => sum_eq_zero fun m' _ => ?_
    by_cases c1 : Z0 (k - l)
    · by_cases c2 : Z0 (l - m')
      · have := zone_add ζ hζ hζ1 _ _ ((hZ0d _).1 c1) ((hZ0d _).1 c2)
        rw [sub_add_sub_cancel] at this
        have c3 : ¬ Z0 (m' - k) := by
          have e : m' - k = -(k - m') := by ring
          rw [hZ0d, e, cos_ang_neg, not_le]; exact this
        rw [suppw _ _ c3, mul_zero, zero_div]
      · rw [suppw _ _ c2, mul_zero, zero_mul, zero_div]
    · rw [suppw _ _ c1, zero_mul, zero_mul, zero_div])
  rw [← hWsplit, ← hS6d] at cubic
  -- norms
  have nfA : nf (Wlin s w) ≤ 8 * K * D := by
    refine (sq_le_sq₀ (nf_nonneg _) (by positivity)).1 ?_
    rw [nf_sq]
    refine (fro_Wlin_le s w).trans ?_
    have := pow_le_pow_left₀ hs0.le hsK' 2
    have e : (8 * K * D) ^ 2 = 64 * K ^ 2 * UU w := by rw [← hDsq]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (by linarith) hUw0
  have nfz : nf (Wlin s z) ≤ 8 * K * Z := by
    refine (sq_le_sq₀ (nf_nonneg _) (by positivity)).1 ?_
    rw [nf_sq]
    refine (fro_Wlin_le s z).trans ?_
    have := pow_le_pow_left₀ hs0.le hsK' 2
    have e : (8 * K * Z) ^ 2 = 64 * K ^ 2 * Z2 := by rw [← hZsq]; ring
    rw [e]
    exact mul_le_mul (by linarith) (by rw [hZ2d]; exact UU_le z) (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have nfvv : nf (That v * That v) ≤ 4 * (m * N) := by
    refine (sq_le_sq₀ (nf_nonneg _) (by positivity)).1 ?_
    rw [nf_sq, fro_That_mul]
    refine (ring_sq_fro v m hm).trans (le_of_eq ?_)
    rw [← hN2d, ← hNsq]; ring
  have nfT : ∀ (u : ZMod L → ℝ) (U : ℝ), 0 ≤ U → ∑ j, u j ^ 2 ≤ U ^ 2 → nf (That u) ≤ 2 * U := by
    intro u U hU0' hu
    refine (sq_le_sq₀ (nf_nonneg _) (by positivity)).1 ?_
    rw [nf_sq]
    exact (fro_That_le u).trans (by nlinarith only [hu])
  have nfw := nfT w N hN0.le (by rw [hNsq]; exact hW2N)
  have nfzz := nfT z Z hZ0' (by rw [hZsq, hZ2d])
  have nfP : nf P ≤ 4 * (2 * N * Z + Z ^ 2) := by
    have m1 : nf (That w * That z) ≤ 4 * (N * Z) := by
      refine (nf_mul_le _ _).trans ?_
      refine (mul_le_mul nfw nfzz (nf_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    have m2 : nf (That z * That w) ≤ 4 * (N * Z) := by
      refine (nf_mul_le _ _).trans ?_
      refine (mul_le_mul nfzz nfw (nf_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    have m3 : nf (That z * That z) ≤ 4 * Z ^ 2 := by
      refine (nf_mul_le _ _).trans ?_
      refine (mul_le_mul nfzz nfzz (nf_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    rw [hPd]
    refine (nf_add _ _).trans ?_
    refine (add_le_add (nf_add _ _) le_rfl).trans ?_
    linarith
  obtain ⟨R, hRd⟩ : ∃ R, R = Z + m * N := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hRd]; positivity
  have nfR : nf (Wlin s z + That v * That v) ≤ 8 * K * R := by
    refine (nf_add _ _).trans ?_
    have h3 : 4 * (m * N) ≤ 8 * K * (m * N) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e : 8 * K * R = 8 * K * Z + 8 * K * (m * N) := by rw [hRd]; ring
    linarith
  have cross : gm * (nf (Wlin s w) * nf P) ≤ 32 * K * gm * (D * (2 * N * Z + Z ^ 2)) := by
    have := mul_le_mul nfA nfP (nf_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_left this hgm).trans (le_of_eq (by ring))
  have cub : E3 θ s (What s v) (What s v) (What s v)
      ≤ 2 * θb * S6 * (8 * K) ^ 3 * (D ^ 2 * R + D * R ^ 2 + R ^ 3) := by
    refine cubic.trans ?_
    obtain ⟨a, had⟩ : ∃ a, a = nf (Wlin s w) := ⟨_, rfl⟩
    obtain ⟨r, hrd⟩ : ∃ r, r = nf (Wlin s z + That v * That v) := ⟨_, rfl⟩
    rw [← had, ← hrd]
    have a0 : 0 ≤ a := by rw [had]; exact nf_nonneg _
    have r0 : 0 ≤ r := by rw [hrd]; exact nf_nonneg _
    rw [← had] at nfA
    rw [← hrd] at nfR
    have t1 : a ^ 2 * r ≤ (8 * K * D) ^ 2 * (8 * K * R) :=
      mul_le_mul (pow_le_pow_left₀ a0 nfA 2) nfR r0 (by positivity)
    have t2 : a * r ^ 2 ≤ (8 * K * D) * (8 * K * R) ^ 2 :=
      mul_le_mul nfA (pow_le_pow_left₀ r0 nfR 2) (by positivity) (by positivity)
    have t3 : r ^ 3 ≤ (8 * K * R) ^ 3 := pow_le_pow_left₀ r0 nfR 3
    have t3' : 0 ≤ (8 * K * R) ^ 3 := by positivity
    have sum3 : 3 * a ^ 2 * r + 3 * a * r ^ 2 + r ^ 3 ≤ 3 * (8 * K) ^ 3 * (D ^ 2 * R + D * R ^ 2 + R ^ 3) := by
      have e : 3 * (8 * K) ^ 3 * (D ^ 2 * R + D * R ^ 2 + R ^ 3)
          = 3 * ((8 * K * D) ^ 2 * (8 * K * R)) + 3 * ((8 * K * D) * (8 * K * R) ^ 2) + 3 * (8 * K * R) ^ 3 := by ring
      linarith
    refine (mul_le_mul_of_nonneg_left sum3 (mul_nonneg (by positivity) hS6)).trans (le_of_eq (by ring))
  -- quadratic part
  have quad : j0 / 2 * Z2 ≤ Jq μ θ s v + Q2 θ s (Wlin s w) := by
    have h2ε : 2 * ε ≤ j0 := by
      have h3 : C / (L : ℝ) ^ 2 ≤ C / L := by
        refine div_le_div_of_nonneg_left hC0.le hL0 ?_
        nlinarith only [hL1]
      have h4 : C / (L : ℝ) ≤ j0 / 2 := by
        rw [div_le_iff₀ hj0] at hLj
        rw [div_le_iff₀ hL0]; linarith
      linarith
    have pt : ∀ q : ZMod L, j0 * ‖hat z q‖ ^ 2
        ≤ jsym μ θ s L (ang q) * ‖hat v q‖ ^ 2 + Psym θ s L (ang q) * ‖hat w q‖ ^ 2 := fun q => by
      rw [hz, hw]
      by_cases hq : Z0 q
      · rw [if_pos hq, if_pos hq, norm_zero, ← add_mul]
        have := Hsym_zone μ θ s c ζ ho hc hζ hζ1 hH q ((hZ0d q).1 hq)
        unfold Hsym at this
        have := mul_nonneg this (sq_nonneg ‖hat v q‖)
        simpa using this
      · rw [if_neg hq, if_neg hq, norm_zero]
        have hq' : -cos ζ < cos (ang q) := not_le.1 (mt (hZ0d q).2 hq)
        have hjs : j0 ≤ jsym μ θ s L (ang q) := by
          have hms : μ / s = μ - 4 * al θ s L - 4 * be θ s L := by
            rw [div_eq_iff hs0.ne']; linear_combination (-1 : ℝ) * hs.2
          have e : jsym μ θ s L (ang q) = μ / s * ((1 + cos (ang q)) / 2) - ε * (1 - cos (ang q)) := by
            rw [hεd]; unfold jsym eps; rw [hms]; ring
          have p1 : μ / K * ((1 - cos ζ) / 2) ≤ μ / s * ((1 + cos (ang q)) / 2) :=
            mul_le_mul (div_le_div_of_nonneg_left hμ.le hs0 hsK') (by linarith) (by linarith) (by positivity)
          have p2 : ε * (1 - cos (ang q)) ≤ ε * 2 :=
            mul_le_mul_of_nonneg_left (by linarith [neg_one_le_cos (ang q)]) hε0.le
          have p3 : μ / K * ((1 - cos ζ) / 2) = 2 * j0 := by rw [hj0d]; ring
          rw [e]; linarith
        have := mul_le_mul_of_nonneg_right hjs (sq_nonneg ‖hat v q‖)
        simpa using this
    have tot := sum_le_sum fun q (_ : q ∈ univ) => pt q
    rw [← mul_sum, parseval, ← hZ2d, sum_add_distrib] at tot
    have := mul_le_mul_of_nonneg_left tot (by positivity : (0 : ℝ) ≤ 1 / (2 * L))
    have e : 1 / (2 * (L : ℝ)) * (j0 * (L * Z2)) = j0 / 2 * Z2 := by field_simp
    rw [e, mul_add] at this
    rw [Jq_eq μ θ s v hs, Q2_Wlin]
    exact this
  have diag : g0 / 2 / L * N ^ 4 ≤ g0 / 2 * ∑ k, ‖What s v k k‖ ^ 2 := by
    have e : g0 / 2 / L * N ^ 4 = g0 / 2 * (N2 ^ 2 / L) := by rw [← hNsq]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left dgl (by positivity)
  have s1 : 16 * Kc * √h < j0 / 2 := by
    have h3 : 16 * Kc * √h ≤ 16 * Kc * η := mul_le_mul_of_nonneg_left hsh (by positivity)
    have h4 : 17 * Kc * η = min (j0 / 2) (g0 / 2 / A) := by rw [hηd]; field_simp
    have h6 : 0 < Kc * η := mul_pos hKc hη
    have h7 := min_le_left (j0 / 2) (g0 / 2 / A)
    linarith
  have s2 : 16 * Kc * √h * h < g0 / 2 / L := by
    have h3 : 16 * Kc * √h ≤ 16 * Kc * η := mul_le_mul_of_nonneg_left hsh (by positivity)
    have h4 : 17 * Kc * η = min (j0 / 2) (g0 / 2 / A) := by rw [hηd]; field_simp
    have h6 : 0 < Kc * η := mul_pos hKc hη
    have h7 := min_le_right (j0 / 2) (g0 / 2 / A)
    have h8 : 16 * Kc * √h < g0 / 2 / A := by linarith
    have h9 := mul_lt_mul_of_pos_right h8 hh
    have e : g0 / 2 / A * h = g0 / 2 / L := by rw [hhd]; field_simp
    linarith
  have fin := real_window N Z D m h Kc (j0 / 2) (g0 / 2 / L) hN0 hN1 hZ0' hD0 hm0 hh hh1 hDN hZN hm2 hmN hKc s1 s2
  rw [← hRd] at fin
  have eZ : j0 / 2 * Z ^ 2 = j0 / 2 * Z2 := by rw [hZsq]
  have hT : 0 ≤ D * (2 * N * Z + Z ^ 2) := by positivity
  have hT' : 0 ≤ D ^ 2 * R + D * R ^ 2 + R ^ 3 := by positivity
  have k1 : 32 * K * gm * (D * (2 * N * Z + Z ^ 2)) + 2 * θb * S6 * (8 * K) ^ 3 * (D ^ 2 * R + D * R ^ 2 + R ^ 3)
      ≤ Kc * (D * (2 * N * Z + Z ^ 2) + D ^ 2 * R + D * R ^ 2 + R ^ 3) := by
    have h3 : 32 * K * gm ≤ Kc := by
      have : 0 ≤ 2 * θb * S6 * (8 * K) ^ 3 := by positivity
      linarith
    have h4 : 2 * θb * S6 * (8 * K) ^ 3 ≤ Kc := by
      have : 0 ≤ 32 * K * gm := by positivity
      linarith
    have := mul_le_mul_of_nonneg_right h3 hT
    have := mul_le_mul_of_nonneg_right h4 hT'
    linarith
  linarith only [low, qs, quad, diag, cross, cub, k1, fin, eZ, hcon]

theorem window (hLB : LowerBound) (hC : Coercive) : Window := by
  intro μ θa θb c C ζ hμ ha hab hc hC0 hζ hζ1
  obtain ⟨L₀, h5, H⟩ := window_bounded hLB hC μ θa θb c C ζ hμ ha hab hc hC0 hζ hζ1
  refine ⟨L₀, h5, fun L _ hL ho θ s h1 h2 hs hsK heps hepsC hH v hv => ?_⟩
  have hθ : 0 < θ := lt_of_lt_of_le ha h1
  have main := H L hL ho θ s h1 h2 hs hsK heps hepsC hH
  obtain ⟨t', bd, le, lt⟩ := clamp_lt μ θ hμ hθ (fun j => s + v j)
  by_cases h0 : t' = fun _ => s
  · have : t' ≠ fun j => s + v j := fun h => hv (funext fun j => by
      have := congrFun (h0.symm.trans h) j
      simp only [Pi.zero_apply]; linarith)
    have := lt this
    rwa [h0] at this
  · have e : (fun j => s + (t' j - s)) = t' := funext fun j => by ring
    have := main (fun j => t' j - s) (fun h => h0 (funext fun j => by
      have := congrFun h j
      simp only [Pi.zero_apply] at this; linarith)) (fun j => by
        have : s + (t' j - s) = t' j := by ring
        rw [this]; exact bd j)
    rw [e] at this
    exact lt_of_lt_of_le this le

end Odd.OddWindow
end

section
namespace Odd
open Real Finset Matrix
open scoped ComplexOrder

def IsRingMin (μ θ : ℝ) {L : ℕ} [NeZero L] (t : ZMod L → ℝ) : Prop :=
  (∀ j, 0 ≤ t j) ∧ ∀ t' : ZMod L → ℝ, (∀ j, 0 ≤ t' j) → freeEnergy μ θ t ≤ freeEnergy μ θ t'
def Uniform {L : ℕ} (t : ZMod L → ℝ) : Prop := ∀ i j, t i = t j

/-- Averaging case: eps <= 0 makes the uniform ring the strict minimum (odd L). -/
theorem averaging (hC : Coercive) (μ θ s : ℝ) (L : ℕ) [NeZero L] (hμ : 0 < μ) (hθ : 0 < θ) (h5 : 5 ≤ L) (ho : Odd L)
    (hs : IsRay μ θ L s) (he : eps μ θ s L ≤ 0) (v : ZMod L → ℝ) (hv : v ≠ 0) :
    freeEnergy μ θ (fun _ : ZMod L => s) < freeEnergy μ θ (fun j => s + v j) := by
  have hs0 : 0 < s := by linarith [hs.1]
  set M : ℝ := s + ∑ j, |v j| with hM
  have hle : ∀ j, |v j| ≤ ∑ j, |v j| := fun j =>
    Finset.single_le_sum (f := fun j => |v j|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  have hsum : 0 ≤ ∑ j, |v j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h := hC μ θ s M L v hμ hθ h5 hs (by linarith) (fun j => by
    calc |s + v j| ≤ |s| + |v j| := abs_add_le _ _
      _ ≤ M := by rw [abs_of_pos hs0]; linarith [hle j])
  have hM0 : 0 < M := by linarith
  have hf : 0 ≤ 2 * θ * (om θ 0 ^ 2 / (2 * (4 * M ^ 2 + om θ 0 ^ 2) ^ 3)) * fro (What s v) := by
    apply mul_nonneg
    · positivity
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hu : 0 < ∑ i, ((v i + v (i + 1)) / 2) ^ 2 := by
    rcases (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ((v i + v (i + 1)) / 2)).lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg ((v i + v (i + 1)) / 2)).1 h1.symm
      have h3 : ∀ i, v (i + 1) = - v i := fun i => by
        have := h2 i (Finset.mem_univ i)
        have := pow_eq_zero_iff (two_ne_zero) |>.1 this
        linarith
      have h4 : ∀ (n : ℕ) (i : ZMod L), v (i + n) = (-1) ^ n * v i := by
        intro n
        induction n with
        | zero => intro i; simp
        | succ n ih => intro i; rw [Nat.cast_succ, ← add_assoc, h3, ih, pow_succ]; ring
      apply hv
      funext i
      have h6 := h4 L i
      rw [ZMod.natCast_self, add_zero, ho.neg_one_pow] at h6
      show v i = 0
      linarith
  have hJ : 0 < Jq μ θ s v := by
    unfold Jq
    have a1 : 0 < (μ / s) / 2 * ∑ i, ((v i + v (i + 1)) / 2) ^ 2 := by positivity
    have a2 : eps μ θ s L * ∑ i, ((v i - v (i + 1)) / 2) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg he (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  linarith

theorem final (hR : Ray) (hU : Unstable) (hC : Coercive) (hK : Crit) (hW : Window) :
    ∀ μ : ℝ, 0 < μ → ∃ L₀ : ℕ, 3 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → Odd L →
      ∃ θc : ℝ, 0 < θc ∧
        (∀ θ : ℝ, θc ≤ θ → ∃ t : ZMod L → ℝ, IsRingMin μ θ t ∧ Uniform t ∧ ∀ t' : ZMod L → ℝ, IsRingMin μ θ t' → t' = t) ∧
        (∀ θ : ℝ, 0 < θ → θ < θc → ∀ t : ZMod L → ℝ, IsRingMin μ θ t → ¬ Uniform t) := by
  intro μ hμ
  obtain ⟨θa, θb, c, C, ζ, ha, hab, hc, hC0, hz, hz1, L1, h1, K⟩ := hK μ hμ
  obtain ⟨L2, h2, W⟩ := hW μ θa θb c C ζ hμ ha hab hc hC0 hz hz1
  refine ⟨max L1 L2, by omega, fun L _ hL ho => ?_⟩
  have hL1 : L1 ≤ L := le_trans (le_max_left _ _) hL
  have hL2 : L2 ≤ L := le_trans (le_max_right _ _) hL
  obtain ⟨θc, hθc, below, above⟩ := K L hL1 ho
  refine ⟨θc, hθc, fun θ hθ => ?_, fun θ hθ hlt t ht hu => ?_⟩
  · have hθ0 : 0 < θ := lt_of_lt_of_le hθc hθ
    obtain ⟨s, hs, hs2, -, -⟩ := hR μ θ L hμ hθ0 (by omega)
    have key : ∀ t : ZMod L → ℝ, t ≠ (fun _ => s) → freeEnergy μ θ (fun _ : ZMod L => s) < freeEnergy μ θ t := by
      intro t ht
      have hv : (fun j => t j - s) ≠ 0 := fun h => ht (funext fun j => by have := congrFun h j; simp at this; linarith)
      have e : t = fun j => s + (fun j => t j - s) j := by funext j; simp
      rcases above θ s hθ hs with h | ⟨a1, a2, a3, a4, a5⟩
      · rw [e]; exact averaging hC μ θ s L hμ hθ0 (by omega) ho hs h _ hv
      · rw [e]; exact W L hL2 ho θ s a1 a2 hs hs2 a3 a4 a5 _ hv
    refine ⟨fun _ => s, ⟨fun _ => by linarith [hs.1], fun t' _ => ?_⟩, fun _ _ => rfl, fun t' ht' => ?_⟩
    · by_cases h : t' = fun _ => s
      · rw [h]
      · exact (key t' h).le
    · by_contra h
      exact absurd (ht'.2 (fun _ => s) fun _ => by linarith [hs.1]) (not_le.2 (key t' h))
  · obtain ⟨s, hs, -, -, hmin⟩ := hR μ θ L hμ hθ (by omega)
    have e : t = fun _ => t 0 := funext fun j => hu j 0
    have hts : t 0 = s := by
      by_contra h
      have h3 := hmin (t 0) (ht.1 0) h
      rw [← e] at h3
      exact absurd (ht.2 (fun _ => s) fun _ => by linarith [hs.1]) (not_le.2 h3)
    have hneg := below θ s hθ hlt hs
    obtain ⟨r, hr⟩ := ho
    have hLr : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hang : ang ((r : ℕ) : ZMod L) = π - π / L := by
      unfold ang
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have : (L : ℝ) = 2 * r + 1 := by exact_mod_cast hr
      field_simp
      rw [this]; ring
    have hm : ((r : ℕ) : ZMod L) ≠ 0 := by
      intro h
      have := congrArg ZMod.val h
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), ZMod.val_zero] at this
      omega
    obtain ⟨t', h0, hlt'⟩ := hU μ θ s L _ hμ hθ (by omega) hs hm (by rw [hang]; exact hneg)
    rw [e, hts] at ht
    exact absurd (ht.2 t' h0) (not_le.2 hlt')

end Odd
end

theorem OMA.solution : type_of% @OMA.S_peierls_odd_carbon_rings_critical_temperature.main :=
  Odd.final Odd.Ray.ray
    (Odd.OddBounds.unstable Odd.TraceFormula.traceFormula Odd.OddLogDet.logDetLow Odd.OddDiag.diagonalise)
    (Odd.OddBounds.coercive Odd.TraceFormula.traceFormula Odd.OddLogDet.logDetUp Odd.OddLogDet.logDetCoer Odd.OddDiag.diagonalise)
    Odd.OddCrit.crit
    (Odd.OddWindow.window (Odd.OddBounds.lowerBound Odd.TraceFormula.traceFormula Odd.OddLogDet.logDetUp Odd.OddDiag.diagonalise)
      (Odd.OddBounds.coercive Odd.TraceFormula.traceFormula Odd.OddLogDet.logDetUp Odd.OddLogDet.logDetCoer Odd.OddDiag.diagonalise))
