import OMAReductions.R_arxiv_2506_17118_R1_H3_R1
import Mathlib

/-!
Separate the deterministic mean from concentration. Gaussian rotation
gives a dimension-free sixth moment bound. For log partitions the
directional derivative is an average of centered Gaussian scores.
-/

namespace OMA.R_arxiv_2506_17118_R1_H3_R1_H4_R1
open OMA.S_arxiv_2506_17118 Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Topology Classical

/-- Sixth moment concentration by rotating a pair of independent matrices. -/
def H1 : Prop := ∀ n : ℕ, ∀ F : GaussianMatrix n → ℝ,
    ∀ G : GaussianMatrix n × GaussianMatrix n → ℝ, Continuous F → Continuous G →
    Integrable F (standardLaw n) →
    (∀ z : GaussianMatrix n × GaussianMatrix n, ∀ t : ℝ,
      HasDerivAt (fun s => F ((ContinuousLinearMap.rotation s) z).1)
        (G ((ContinuousLinearMap.rotation t) z)) t) →
    ∀ V : ℝ, 0 ≤ V → (∀ A, ∫⁻ B, ENNReal.ofReal ((G (A,B))^6) ∂standardLaw n ≤
      ENNReal.ofReal V) → ∀ ε : ℝ, 0 < ε →
    standardLaw n {A | ε ≤ |F A - ∫ B, F B ∂standardLaw n|} ≤
      ENNReal.ofReal ((Real.pi / 2)^6 * V / ε^6)

/-- The derivative moment for the restricted finite partition. -/
def H2 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, 0 < k → k ≤ n → ∀ T : ℝ, 0 < T →
    let S := (Finset.univ : Finset (Fin n)).powersetCard k
    let F (A : GaussianMatrix n) := (T / (n : ℝ)) * Real.log (∑ I ∈ S, ∑ J ∈ S,
      if (I ∩ J).card = k * k / n then Real.exp (((n : ℝ) / T) * (Real.sqrt (n : ℝ) *
        ((∑ i ∈ I, ∑ j ∈ J, A (i,j)) / (k : ℝ)^2))) else 0)
    ∃ G : GaussianMatrix n × GaussianMatrix n → ℝ, Continuous F ∧ Continuous G ∧
    Integrable F (standardLaw n) ∧
    (∀ z : GaussianMatrix n × GaussianMatrix n, ∀ t : ℝ,
      HasDerivAt (fun s => F ((ContinuousLinearMap.rotation s) z).1)
        (G ((ContinuousLinearMap.rotation t) z)) t) ∧
    ∀ A, ∫⁻ B, ENNReal.ofReal ((G (A,B))^6) ∂standardLaw n ≤
      ENNReal.ofReal (C * ((n:ℝ) / (k:ℝ)^2)^3)

/-- Fixed-type expected pressure, the spin glass limit input. -/
def H3 : Prop := ∀ α : ℝ, 0 < α → α < 1 → ∀ T : ℝ, 0 < T →
    ∃ d : ℝ, Tendsto (fun n : ℕ =>
      let k := ⌊α * (n : ℝ)⌋₊
      let S := (Finset.univ : Finset (Fin n)).powersetCard k
      ∫ A, (T / (n : ℝ)) * Real.log (∑ I ∈ S, ∑ J ∈ S,
      if (I ∩ J).card = k * k / n then Real.exp (((n : ℝ) / T) * (Real.sqrt (n : ℝ) *
        ((∑ i ∈ I, ∑ j ∈ J, A (i,j)) / (k : ℝ)^2))) else 0) ∂standardLaw n) atTop (𝓝 d)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2506_17118_R1_H3_R1.H4 := by
  intro rotate deriv pressure α ha hb T hT
  obtain ⟨C,hC,hg⟩ := deriv
  obtain ⟨d,hd⟩ := pressure α ha hb T hT
  refine ⟨d,fun ε he => ?_⟩
  let k (n : ℕ) := ⌊α * (n:ℝ)⌋₊
  let r (n : ℕ) := (k n : ℝ) / n
  let V (n : ℕ) := C * ((n:ℝ) / (k n : ℝ)^2)^3
  have tr : Tendsto r atTop (𝓝 α) :=
    (tendsto_nat_floor_mul_div_atTop ha.le).comp tendsto_natCast_atTop_atTop
  have tn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have pos : ∀ᶠ n in atTop, 0 < k n := by
    filter_upwards [tr.eventually (lt_mem_nhds ha),eventually_gt_atTop 0] with n h hn
    have := (lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp h
    rw [zero_mul] at this
    exact_mod_cast this
  let B := (Real.pi / 2)^6 * C / (ε/2)^6
  have tail : Tendsto (fun n : ℕ => (↑(n*(n+1)) : ℝ≥0∞) *
      ENNReal.ofReal ((Real.pi / 2)^6 * V n / (ε/2)^6)) atTop (𝓝 0) := by
    have a := (((tn.inv_tendsto_atTop.const_add 1).mul_const B).div
      (tr.pow 6) (by positivity)).div_atTop tn
    have a' := ENNReal.tendsto_ofReal a
    rw [ENNReal.ofReal_zero] at a'
    refine a'.congr' ?_
    filter_upwards [pos,eventually_gt_atTop 0] with n hk hn
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [Pi.div_apply,Pi.inv_apply]
    unfold B V r
    push_cast
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tail
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [pos,Metric.tendsto_nhds.mp hd (ε/2) (half_pos he)] with n hk hn
  have kn : k n ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) hb.le)
  obtain ⟨G,hf,hgc,hi,hder,hv⟩ := hg n _ hk kn T hT
  have b := rotate n _ G hf hgc hi hder (V n) (by unfold V; positivity) hv
    (ε/2) (half_pos he)
  apply mul_le_mul_of_nonneg_left _ bot_le
  apply le_trans _ b
  apply measure_mono
  intro A h
  rw [Real.dist_eq] at hn
  exact le_of_not_gt fun h' => (not_lt_of_ge h) ((abs_sub_le _ _ _).trans_lt
    ((add_lt_add h' hn).trans_le (add_halves ε).le))

end OMA.R_arxiv_2506_17118_R1_H3_R1_H4_R1
