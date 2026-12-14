import OMAStatements.S_arxiv_2307_16794
import Mathlib
theorem hq2aux_2307_c1 (f g : PowerSeries ℂ) :
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g + PowerSeries.coeff 1 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  simp

theorem hq2aux_2307_c2 (f g : PowerSeries ℂ) :
    PowerSeries.coeff 2 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 2 g + PowerSeries.coeff 1 f * PowerSeries.coeff 1 g +
        PowerSeries.coeff 2 f * PowerSeries.coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
  simp
  ring

theorem hq2aux_2307_prod {ι : Type*} [DecidableEq ι] (f : ι → PowerSeries ℂ)
    (h0 : ∀ i, PowerSeries.coeff 0 (f i) = 1) (s : Finset ι) :
    PowerSeries.coeff 0 (∏ i ∈ s, f i) = 1 ∧
    PowerSeries.coeff 1 (∏ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.coeff 1 (f i) ∧
    PowerSeries.coeff 2 (∏ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.coeff 2 (f i) +
      ((∑ i ∈ s, PowerSeries.coeff 1 (f i)) ^ 2 - ∑ i ∈ s, PowerSeries.coeff 1 (f i) ^ 2) / 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨i0, i1, i2⟩ := ih
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
      hq2aux_2307_c1, hq2aux_2307_c2, i0, i1, i2, h0]
    refine ⟨?_, ?_, ?_⟩
    · simp [PowerSeries.coeff_mul, h0, i0]
    · ring
    · ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_16794.main := by
  intro N _ t ht x
  have h0 : ∀ i, PowerSeries.coeff 0 (OMA.S_arxiv_2307_16794.virtualLetter t (x i)) = 1 := by
    intro i; simp [OMA.S_arxiv_2307_16794.virtualLetter]
  have hc1 : ∀ i, PowerSeries.coeff 1 (OMA.S_arxiv_2307_16794.virtualLetter t (x i)) =
      (1 - t⁻¹) * x i := by
    intro i; simp [OMA.S_arxiv_2307_16794.virtualLetter]
  have hc2 : ∀ i, PowerSeries.coeff 2 (OMA.S_arxiv_2307_16794.virtualLetter t (x i)) =
      (1 - t⁻¹) * x i * (-(t⁻¹ * x i)) := by
    intro i; simp [OMA.S_arxiv_2307_16794.virtualLetter]
  obtain ⟨_, e1, e2⟩ := hq2aux_2307_prod (fun i => OMA.S_arxiv_2307_16794.virtualLetter t (x i)) h0
    Finset.univ
  simp only at e1 e2 ⊢
  rw [e1, e2]
  simp only [hc1, hc2]
  rw [← Finset.mul_sum]
  have hs2 : ∑ i, ((1 - t⁻¹) * x i) ^ 2 = (1 - t⁻¹) ^ 2 * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  have hs3 : ∑ i, (1 - t⁻¹) * x i * (-(t⁻¹ * x i)) = -(1 - t⁻¹) * t⁻¹ * ∑ i, x i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [hs2, hs3]
  constructor
  · field_simp
    ring
  · field_simp
    ring
