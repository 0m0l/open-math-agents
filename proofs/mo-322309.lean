import OMAStatements.S_mo_322309
import Mathlib.Tactic.Ring

open MeasureTheory LineDeriv Laplacian FourierTransform SchwartzMap Real
open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_322309.main := by
  intro V I _ _ _ _ _ _ b u
  let c := fun x => (2 * π * Complex.I)^2 * 𝓕 u x
  let d := fun i j => ∂_{b i} (∂_{b j} u)
  have entry (i j : I) (x : V) :
      𝓕 (d i j) x = (⟪x,b i⟫ * ⟪x,b j⟫) • c x := by
    have hg (k : I) : (inner ℝ · (b k)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (b k)).hasTemperateGrowth
    unfold d c
    rw [fourier_lineDerivOp_eq, fourier_lineDerivOp_eq]
    simp [hg, Complex.real_smul, smul_eq_mul]
    <;> ring
  have parse (x : V) : ∑ i, ⟪x,b i⟫^2 = ‖x‖^2 := by
    simpa [Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_left x
  have lap (x : V) : 𝓕 (Δ u) x = ‖x‖^2 • c x := by
    rw [SchwartzMap.laplacian_eq_sum b, fourier_sum, sum_apply]
    change (∑ i, 𝓕 (d i i) x) = _
    simp_rw [entry, ← sq]
    rw [← Finset.sum_smul, parse]
  constructor
  · intro i j ξ
    change ‖ξ‖^2 • 𝓕 (d i j) ξ = _
    rw [entry, lap, smul_comm]
  · have per (x : V) : (∑ i, ∑ j, ‖𝓕 (d i j) x‖^2) = ‖𝓕 (Δ u) x‖^2 := by
      simp only [entry, lap, norm_smul, norm_mul, Real.norm_eq_abs, mul_pow, sq_abs]
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, parse]
      <;> ring
    have int (i j) : Integrable (fun x => ‖𝓕 (d i j) x‖^2) :=
      ((𝓕 (d i j)).memLp ((2:ℕ) : ENNReal)).integrable_norm_pow (by decide)
    change (∑ i, ∑ j, ∫ x, ‖d i j x‖^2) = _
    rw [← integral_norm_sq_fourier (Δ u)]
    simp_rw [← per]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => int i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => int i j)]
    simp_rw [integral_norm_sq_fourier]
