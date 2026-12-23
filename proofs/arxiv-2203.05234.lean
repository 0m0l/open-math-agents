import OMAStatements.S_arxiv_2203_05234

open Filter Topology Asymptotics

lemma OMA.Icc_eq_range (h : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, h k = ∑ k ∈ Finset.range (N + 1), (if 1 ≤ k then h k else 0) := by
  rw [← Finset.sum_filter]
  congr 1
  ext k
  simp
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_05234.main := by
  intro a b L ha hb hbL hL hA
  set g : ℕ → ℝ := fun k => if 1 ≤ k then a k else 0 with hg
  set f : ℕ → ℝ := fun k => g k * (b k - L) with hf
  have hg0 : 0 ≤ g := fun k => by
    simp only [hg]; split_ifs with h
    · exact ha k h
    · exact le_refl _
  have hAg : ∀ N, ∑ k ∈ Finset.Icc 1 N, a k = ∑ k ∈ Finset.range (N + 1), g k :=
    fun N => OMA.Icc_eq_range a N
  have hGt : Tendsto (fun n => ∑ i ∈ Finset.range n, g i) atTop atTop := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa [hAg] using hA
  have hfg : f =o[atTop] g := by
    have h1 : (fun k => b k - L) =o[atTop] (fun _ => (1:ℝ)) := by
      rw [isLittleO_one_iff]
      simpa using hbL.sub_const L
    have := (isBigO_refl g atTop).mul_isLittleO h1
    simpa [hf] using this
  have hFG := (hfg.sum_range hg0 hGt).tendsto_div_nhds_zero
  have hFG' := hFG.comp (tendsto_add_atTop_nat 1)
  have hpos : ∀ᶠ N in atTop, 0 < ∑ k ∈ Finset.Icc 1 N, a k := hA.eventually_gt_atTop 0
  have key : Tendsto (fun N => (∑ i ∈ Finset.range (N+1), f i) / (∑ i ∈ Finset.range (N+1), g i) / L + 1)
      atTop (𝓝 (0 / L + 1)) := (hFG'.div_const L).add_const 1
  rw [zero_div, zero_add] at key
  refine key.congr' ?_
  filter_upwards [hpos] with N hN
  have e1 : ∑ k ∈ Finset.Icc 1 N, a k * b k
      = ∑ i ∈ Finset.range (N+1), f i + L * ∑ i ∈ Finset.range (N+1), g i := by
    rw [OMA.Icc_eq_range, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hf, hg]; split_ifs <;> ring
  have e2 : ∑ k ∈ Finset.Icc 1 N, a k * L = L * ∑ i ∈ Finset.range (N+1), g i := by
    rw [← Finset.sum_mul, hAg, mul_comm]
  rw [hAg] at hN
  rw [e1, e2]
  field_simp
