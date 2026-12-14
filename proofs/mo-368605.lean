import OMAStatements.S_mo_368605
import Mathlib

namespace OMA.W234
open MeasureTheory ProbabilityTheory

theorem eig_bound (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (z : ℝ)
    (h : Module.End.HasEigenvalue (Matrix.toLin' M) z) :
    |z| ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hne : v ≠ 0 := hv.2
  have hev : M.mulVec v = z • v := by
    have := hv.apply_eq_smul
    simpa [Matrix.toLin'_apply] using this
  obtain ⟨i0, hi0⟩ := Function.ne_iff.mp hne
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) ⟨i0, Finset.mem_univ _⟩
  have hpos : 0 < |v i| := lt_of_lt_of_le (abs_pos.mpr hi0) (hi i0 (Finset.mem_univ _))
  have h1 : z * v i = ∑ j, M i j * v j := by
    have := congrFun hev i
    simp [Matrix.mulVec, dotProduct] at this
    linarith
  have h2 : |z| * |v i| ≤ (∑ j, |M i j|) * |v i| := by
    rw [← abs_mul, h1, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (abs_nonneg _)
  have h3 : |z| ≤ ∑ j, |M i j| := le_of_mul_le_mul_right h2 hpos
  refine h3.trans ?_
  exact Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
    (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)

theorem aux368.{u} :
  ∀ {Ω : Type u} {_ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (A : Ω → Matrix (Fin n) (Fin n) ℝ)
    (lam : Ω → ℝ),
    (∀ i j : Fin n, Measurable fun ω => (A ω) i j) →
    (∀ i j : Fin n, Integrable (fun ω => (A ω i j)^2) μ) →
    Measurable lam →
    (∀ ω, Module.End.HasEigenvalue (Matrix.toLin' (A ω)) (lam ω) ∧
       (∀ z : ℝ, Module.End.HasEigenvalue (Matrix.toLin' (A ω)) z → z ≤ lam ω)) →
    ∀ c : ℝ, 0 < c →
      μ {ω | c ≤ |lam ω - μ[lam]|} ≤
         ENNReal.ofReal
            ((∫ ω, (∑ i : Fin n, ∑ j : Fin n, |A ω i j|)^2 ∂μ) / c^2) := by
  intro Ω _ μ _ n A lam hA hA2 hlam hev c hc
  have hS : MemLp (fun ω => ∑ i : Fin n, ∑ j : Fin n, |A ω i j|) 2 μ := by
    refine memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => ?_
    have h1 : MemLp (fun ω => A ω i j) 2 μ :=
      (memLp_two_iff_integrable_sq (hA i j).aestronglyMeasurable).mpr (hA2 i j)
    exact h1.abs
  have hb : ∀ ω, |lam ω| ≤ ∑ i : Fin n, ∑ j : Fin n, |A ω i j| :=
    fun ω => eig_bound n (A ω) (lam ω) (hev ω).1
  have hL : MemLp lam 2 μ := by
    refine hS.mono hlam.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hb ω).trans (le_abs_self _)
  refine (meas_ge_le_variance_div_sq hL hc).trans (ENNReal.ofReal_le_ofReal ?_)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (variance_le_expectation_sq hlam.aestronglyMeasurable).trans ?_
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => sq_nonneg _)
    hS.integrable_sq (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.pow_apply]
  exact sq_le_sq' (by linarith [hb ω, neg_abs_le (lam ω)]) ((le_abs_self _).trans (hb ω))

end OMA.W234

theorem OMA.solution : type_of% @OMA.S_mo_368605.main := OMA.W234.aux368
