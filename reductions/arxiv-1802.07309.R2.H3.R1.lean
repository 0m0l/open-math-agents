import OMAReductions.R_arxiv_1802_07309_R2
import Mathlib

namespace OMA.R_arxiv_1802_07309_R2_H3_R1

open MeasureTheory ProbabilityTheory Filter Topology OMA.S_arxiv_1802_07309

private abbrev Mat (N M : ℕ) := Fin N → Fin M → ℝ
private abbrev Test := BoundedContinuousFunction ℝ ℝ

private noncomputable def variance (α β : ℝ) : ℝ :=
  -(1 / 2) * Real.log (1 - α * β ^ 2)

/-- Q is the posterior law of the signed overlap divided by the cutoff. -/
def H1 : Prop :=
  ∀ (Q : Measure ℝ) [IsProbabilityMeasure Q] (l : ℝ),
    Integrable (fun x => x) Q → 0 ≤ ∫ x, x ∂Q →
    (l * max 0 (1 - ∫ x, x ∂Q)) ^ 2 ≤ l ^ 2 * ∫ x, max 0 (1 - x) ∂Q

/-- Pass from the finite-size convexity estimate for free energy to
vanishing of the normalized posterior mean. -/
def H2 : Prop :=
  ∀ (D F : ℕ → ℝ) (M : ℕ → ℕ) (α h : ℝ), 0 < α → 0 < h →
    Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 α) →
    Tendsto F atTop (𝓝 0) →
    (∀ᶠ n in atTop, 0 ≤ D n ∧ h * ((M n : ℝ) / n) * D n ≤ 2 * F n) →
    Tendsto D atTop (𝓝 0)

/-- Gaussian model input. Use the free energy slightly further inside
the zero phase for F. The last integral is the local Laplace integral
after the two posterior normalizations cancel. -/
def H3 : Prop :=
  ∀ (Pu Pv : Measure ℝ), IsAdmissiblePrior Pu → IsAdmissiblePrior Pv →
    ∀ α β : ℝ, (α, β) ∈ interior (Gamma Pu Pv) →
      ∀ M : ℕ → ℕ, Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 α) →
        let L := fun N => likelihoodRatio Pu Pv β N (M N)
        let P := fun N => nullLaw N (M N)
        0 < α ∧ ∃ (Q : (N : ℕ) → Mat N (M N) → Measure ℝ) (F : ℕ → ℝ) (h : ℝ),
          let t := fun N y => ∫ x, x ∂Q N y
          let B := fun N y => L N y ^ 2 * ∫ x, max 0 (1 - x) ∂Q N y
          0 < h ∧ Tendsto F atTop (𝓝 0) ∧
          (∀ᶠ N in atTop, IsProbabilityMeasure (P N) ∧
            (∀ g : Test, Integrable (fun y => g (L N y)) (P N)) ∧
            Integrable (fun y => L N y * t N y) (P N) ∧ Integrable (B N) (P N) ∧
            h * ((M N : ℝ) / N) * (∫ y, L N y * t N y ∂P N) ≤ 2 * F N ∧
            ∀ᵐ y ∂P N, 0 ≤ L N y ∧ 0 ≤ t N y ∧
              IsProbabilityMeasure (Q N y) ∧ Integrable (fun x => x) (Q N y)) ∧
          Tendsto (fun N => ∫ y, B N y ∂P N) atTop (𝓝 (Real.exp (variance α β)))

theorem main : H1 → H2 → H3 → OMA.R_arxiv_1802_07309_R2.H3 := by
  intro cut slope model Pu Pv hu hv α β hi M hm
  obtain ⟨ha,Q,F,h,hh,hF,reg,loc⟩ := model Pu Pv hu hv α β hi M hm
  let L := fun N => likelihoodRatio Pu Pv β N (M N)
  let t := fun N y => ∫ x, x ∂Q N y
  let B := fun N y => L N y ^ 2 * ∫ x, max 0 (1 - x) ∂Q N y
  refine ⟨t,B,slope _ F M α h ha hh hm hF ?_,?_,?_⟩
  · filter_upwards [reg] with N hn
    obtain ⟨_,_,_,_,bound,good⟩ := hn
    refine ⟨integral_nonneg_of_ae ?_,bound⟩
    filter_upwards [good] with y hy
    exact mul_nonneg hy.1 hy.2.1
  · intro b hb
    exact loc.eventually (ge_mem_nhds (lt_add_of_pos_right _ hb))
  · filter_upwards [reg] with N hn
    obtain ⟨p,g,i,j,_,good⟩ := hn
    refine ⟨p,g,i,j,?_⟩
    filter_upwards [good] with y hy
    obtain ⟨hl,ht,hq,hx⟩ := hy
    exact ⟨hl,ht,cut (Q N y) (L N y) hx ht⟩

end OMA.R_arxiv_1802_07309_R2_H3_R1
