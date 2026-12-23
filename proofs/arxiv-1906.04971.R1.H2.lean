import OMAReductions.R_arxiv_1906_04971_R1
import Mathlib
open Filter Topology OMA.S_arxiv_1906_04971

theorem OMA.solution : OMA.R_arxiv_1906_04971_R1.H2 := by
  intro G inst S μ hn hs u B C hc grow heat sums bound
  choose v hv using fun x => cauchySeq_tendsto_of_complete
    (cauchySeq_of_summable_dist (f := fun n => u n x) (sums x))
  have g (x) : |v x| ≤ C * (1 + (wordLength S x : ℝ)) :=
    le_of_tendsto (hv x).abs (Eventually.of_forall fun n => grow n x)
  refine ⟨v,⟨?_,C,hc,g⟩,fun x =>
    (dist_le_tsum_dist_of_tendsto₀ (sums x) (hv x)).trans (bound x)⟩
  intro x
  let d (s : G) := C * (μ s * (1 + (wordLength S (x*s) : ℝ)))
  have hd : Summable d := (hs x).mul_left C
  have dom (s : G) (a : ℝ) (ha : |a| ≤ C * (1 + (wordLength S (x*s) : ℝ))) :
      ‖μ s * a‖ ≤ d s := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn s)]
    unfold d
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ha (hn s)
  have summ : Summable (fun s => μ s * v (x*s)) :=
    Summable.of_norm_bounded hd fun s => dom s _ (g _)
  have lim := tendsto_tsum_of_dominated_convergence
    (f := fun n s => μ s * u n (x*s)) (g := fun s => μ s * v (x*s))
    hd (fun s => (hv (x*s)).const_mul _) (Eventually.of_forall fun n s =>
      dom s _ (grow n _))
  have lim' : Tendsto (fun n => ∑' s, μ s * u n (x*s)) atTop (𝓝 (v x)) := by
    exact ((hv x).comp (tendsto_add_atTop_nat 1)).congr
      (fun n => (heat n x).tsum_eq.symm)
  exact (tendsto_nhds_unique lim lim') ▸ summ.hasSum
