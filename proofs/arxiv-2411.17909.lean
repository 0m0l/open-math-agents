import OMAStatements.S_arxiv_2411_17909

open OMA.S_arxiv_2411_17909

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17909.main := by
  intro I hI _
  constructor
  · intro h
    have hs : ((AddSubmonoid.closure I : Set ℝ) ∩ Set.Icc 0 1).IsPWO :=
      (h.isPWO.addSubmonoid_closure fun x hx => (hI hx).1.le).mono Set.inter_subset_left
    have hp : (Set.Ici (1 : ℕ) ×ˢ ((AddSubmonoid.closure I : Set ℝ) ∩ Set.Icc 0 1)).IsPWO :=
      (Set.isPWO_of_wellQuasiOrderedLE _).prod hs
    unfold different
    apply Set.IsPWO.isWF
    refine hp.image_of_monotoneOn ?_
    intro p hp q hq hpq
    have pm : 1 ≤ p.1 := hp.1
    have qm : 1 ≤ q.1 := hq.1
    have pp : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one pm)
    have qp : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one qm)
    have hmn : p.1 ≤ q.1 := hpq.1
    have hm : (p.1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hmn
    have hf : p.2 ≤ q.2 := hpq.2
    have hq1 : q.2 ≤ 1 := hq.2.2.2
    have rewrite (m f : ℝ) (hm : 0 < m) : (m - 1 + f) / m = 1 - (1 - f) / m := by
      field_simp [hm.ne'] <;> ring
    simp only [rewrite _ _ pp, rewrite _ _ qp]
    apply sub_le_sub_left
    calc
      (1 - q.2) / (q.1 : ℝ) ≤ (1 - q.2) / (p.1 : ℝ) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hq1) pp hm
      _ ≤ (1 - p.2) / (p.1 : ℝ) :=
        div_le_div_of_nonneg_right (sub_le_sub_left hf 1) pp.le
  · intro h
    refine h.mono ?_
    intro x hx
    refine ⟨(1, x), ⟨by simp, AddSubmonoid.subset_closure hx, ⟨(hI hx).1.le, (hI hx).2⟩⟩, ?_⟩
    simp
