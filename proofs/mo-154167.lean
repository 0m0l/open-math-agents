import OMAStatements.S_mo_154167

-- Credit: @joaonevess (#81591) and @AssamTx (#232215) for the preceding Lean proofs.
-- Source: https://mathoverflow.net/questions/154167
-- See also Stefan Rigger's answer https://mathoverflow.net/a/472809.

namespace ZetaAux

open MeasureTheory ProbabilityTheory Filter Topology Set OMA.S_mo_154167

lemma empCdf_mono {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Monotone (empCdf X n ω) := by
  intro x y hxy
  unfold empCdf
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun i hi => by
    simp only [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans hxy⟩)

lemma exists_cont (F : ℝ → ℝ) (hF : Monotone F) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Ioo a b, ContinuousAt F x := by
  have hd : Dense {x | ¬ContinuousAt F x}ᶜ := hF.countable_not_continuousAt.dense_compl ℝ
  obtain ⟨x, hx1, hx2⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hab)
  exact ⟨x, hx2, by simpa using hx1⟩

end ZetaAux

open MeasureTheory ProbabilityTheory Filter Topology Set OMA.S_mo_154167 in
theorem OMA.solution : type_of% @OMA.S_mo_154167.main := by
  intro Ω _ P _ X hX μ _ hconv p hp hQ
  set F : ℝ → ℝ := fun x => cdf μ x
  have hFm : Monotone F := monotone_cdf μ
  set q := quantile F p
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  obtain ⟨x1, ⟨h1a, h1b⟩, hc1⟩ := ZetaAux.exists_cont F hFm (sub_lt_self q hε)
  obtain ⟨x2, ⟨h2a, h2b⟩, hc2⟩ := ZetaAux.exists_cont F hFm (lt_add_of_pos_right q hε)
  have hF1 : F x1 < p := by
    obtain ⟨b, hb⟩ := ((tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hp.1)).exists
    have hbelow : BddBelow {x | p ≤ F x} :=
      ⟨b, fun x hx => (hFm.reflect_lt ((show F b < p from hb).trans_le hx)).le⟩
    exact lt_of_not_ge fun h => h1b.not_ge (csInf_le hbelow h)
  have hF2 : p < F x2 := by
    -- Increase p slightly while keeping its quantile below x2.
    have hnear : ∀ᶠ r in 𝓝[>] p, quantile F r < x2 :=
      (hQ.eventually (Iio_mem_nhds h2a)).filter_mono nhdsWithin_le_nhds
    have hright : ∀ᶠ r in 𝓝[>] p, r ∈ Ioo p 1 := eventually_mem_set.mpr (Ioo_mem_nhdsGT hp.2)
    obtain ⟨r, hr, hq⟩ := (hright.and hnear).exists
    obtain ⟨u, hu⟩ := ((tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hr.2)).exists
    have hne : {x | r ≤ F x}.Nonempty := ⟨u, le_of_lt hu⟩
    obtain ⟨y, hy, hy2⟩ := exists_lt_of_csInf_lt hne hq
    exact hr.1.trans_le (le_trans hy (hFm hy2.le))
  have hsum := ((tendstoInMeasure_iff_dist.1 (hconv x1 hc1)) (p - F x1) (sub_pos.mpr hF1)).add
    ((tendstoInMeasure_iff_dist.1 (hconv x2 hc2)) (F x2 - p) (sub_pos.mpr hF2))
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => by simp) (fun n => ?_)
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hω
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra! hcon
  obtain ⟨c1, c2⟩ := hcon
  rw [Real.dist_eq, abs_lt] at c1 c2
  simp only [F] at c1 c2
  have e1 : empCdf X n ω x1 < p := by linarith [c1.2]
  have e2 : p ≤ empCdf X n ω x2 := by linarith [c2.1]
  have lb : ∀ x ∈ {x | p ≤ empCdf X n ω x}, x1 ≤ x :=
    fun x hx => ((ZetaAux.empCdf_mono X n ω).reflect_lt (e1.trans_le hx)).le
  have hS : x2 ∈ {x | p ≤ empCdf X n ω x} := e2
  have hup : quantile (empCdf X n ω) p ≤ x2 := csInf_le ⟨x1, lb⟩ hS
  have hlow : x1 ≤ quantile (empCdf X n ω) p := le_csInf ⟨x2, hS⟩ lb
  rw [Real.dist_eq] at hω
  have : |quantile (empCdf X n ω) p - quantile (cdf μ) p| < ε := by
    rw [abs_lt]; constructor <;> linarith
  linarith
