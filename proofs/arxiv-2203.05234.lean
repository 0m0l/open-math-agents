import OMAStatements.S_arxiv_2203_05234
import Mathlib

namespace OMA.P_arxiv_2203_05234

open Filter Topology Asymptotics

lemma icc_eq_range (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem solution_main : type_of% @OMA.S_arxiv_2203_05234.main := by
  intro a b L ha hb hbL hL hA
  set g : ℕ → ℝ := fun i => a (i + 1) with hg_def
  set f : ℕ → ℝ := fun i => a (i + 1) * (b (i + 1) - L) with hf_def
  have hg0 : 0 ≤ g := fun i => ha (i + 1) (by omega)
  have hAr : ∀ n, ∑ k ∈ Finset.Icc 1 n, a k = ∑ i ∈ Finset.range n, g i :=
    fun n => icc_eq_range a n
  have hgT : Tendsto (fun n => ∑ i ∈ Finset.range n, g i) atTop atTop := by
    simpa [hAr] using hA
  have hb1 : Tendsto (fun i => b (i + 1) - L) atTop (𝓝 0) := by
    have : Tendsto (fun i : ℕ => b (i + 1)) atTop (𝓝 L) :=
      hbL.comp (tendsto_add_atTop_nat 1)
    simpa using this.sub_const L
  have hfo : f =o[atTop] g := by
    rw [isLittleO_iff]
    intro ε hε
    have hev : ∀ᶠ i in atTop, |b (i + 1) - L| ≤ ε := by
      have := (Metric.tendsto_nhds.mp hb1) ε hε
      filter_upwards [this] with i hi
      rw [Real.dist_eq, sub_zero] at hi
      exact hi.le
    filter_upwards [hev] with i hi
    simp only [hf_def, hg_def, Real.norm_eq_abs, abs_mul]
    have h0 : 0 ≤ |a (i + 1)| := abs_nonneg _
    nlinarith
  have hsum := hfo.sum_range hg0 hgT
  have hdiv := hsum.tendsto_div_nhds_zero
  have hpos : ∀ᶠ n in atTop, 0 < ∑ i ∈ Finset.range n, g i :=
    hgT.eventually_gt_atTop 0
  have hlim : Tendsto (fun n => 1 + (∑ i ∈ Finset.range n, f i) /
      (∑ i ∈ Finset.range n, g i) / L) atTop (𝓝 1) := by
    have := (hdiv.div_const L).const_add 1
    simpa using this
  refine hlim.congr' ?_
  filter_upwards [hpos] with n hn
  have e1 : ∑ k ∈ Finset.Icc 1 n, a k * b k =
      ∑ i ∈ Finset.range n, f i + L * ∑ i ∈ Finset.range n, g i := by
    rw [icc_eq_range (fun k => a k * b k) n, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hf_def, hg_def]
    ring
  have e2 : ∑ k ∈ Finset.Icc 1 n, a k * L = (∑ i ∈ Finset.range n, g i) * L := by
    rw [← Finset.sum_mul, hAr]
  rw [e1, e2]
  field_simp
  ring

end OMA.P_arxiv_2203_05234

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05234.main :=
  OMA.P_arxiv_2203_05234.solution_main
