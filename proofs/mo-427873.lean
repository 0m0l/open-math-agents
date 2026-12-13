import OMAStatements.S_mo_427873
import Mathlib

namespace OMAaux427873

def S : Set (ℝ × ℝ) := {p | ∃ q : ℚ, p.2 = q * p.1}

theorem star : StarConvex ℝ (0 : ℝ × ℝ) S := by
  rw [starConvex_zero_iff]
  rintro ⟨a, b⟩ ⟨q, hq⟩ c _ _
  refine ⟨q, ?_⟩
  simp only [Prod.smul_mk, smul_eq_mul] at hq ⊢
  rw [hq]; ring

theorem ne : S.Nonempty := ⟨0, 0, by simp⟩

noncomputable def pt (n : ℕ) : S :=
  ⟨((1 : ℝ), 1 / ((n : ℝ) + 1)), ⟨1 / ((n : ℚ) + 1), by push_cast; ring⟩⟩

def x0 : S := ⟨((1 : ℝ), 0), ⟨0, by simp⟩⟩

theorem tends : Filter.Tendsto pt Filter.atTop (nhds x0) := by
  rw [tendsto_subtype_rng]
  exact tendsto_const_nhds.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat

def U : Set S := {p | 0 < p.1.1}

theorem openU : IsOpen U :=
  isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)

theorem notJoined (n : ℕ) : ¬ JoinedIn U x0 (pt n) := by
  rintro ⟨γ, hγ⟩
  have hpos : ∀ t, 0 < (γ t).1.1 := hγ
  have hf : Continuous (fun t : unitInterval => (γ t).1.2 / (γ t).1.1) := by
    refine Continuous.div ?_ ?_ (fun t => (hpos t).ne')
    · fun_prop
    · fun_prop
  obtain ⟨r, hr, h0, h1⟩ :=
    exists_irrational_btwn (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity)
  have hiv := intermediate_value_univ (0 : unitInterval) 1 hf
  have hmem : r ∈ Set.Icc ((γ 0).1.2 / (γ 0).1.1) ((γ 1).1.2 / (γ 1).1.1) := by
    rw [γ.source, γ.target]
    simp only [x0, pt, div_one]
    exact ⟨h0.le, h1.le⟩
  obtain ⟨t, ht⟩ := hiv hmem
  obtain ⟨q, hq⟩ := (γ t).2
  apply hr
  refine ⟨q, ?_⟩
  simp only at ht
  rw [← ht, hq]
  field_simp [(hpos t).ne']

end OMAaux427873

theorem OMA.solution : type_of% @OMA.S_mo_427873.main := by
  intro P h1 hP
  have hc : ContractibleSpace OMAaux427873.S :=
    OMAaux427873.star.contractibleSpace OMAaux427873.ne
  refine ⟨TopCat.of OMAaux427873.S, ?_, ?_, ?_, ?_, OMAaux427873.x0, OMAaux427873.U,
    OMAaux427873.openU, ?_, ?_⟩
  · exact inferInstanceAs (T2Space OMAaux427873.S)
  · exact inferInstanceAs (ParacompactSpace OMAaux427873.S)
  · exact hc
  · obtain ⟨e⟩ := ContractibleSpace.hequiv_unit OMAaux427873.S
    exact hP (TopCat.of Unit) (TopCat.of OMAaux427873.S) e.symm h1
  · show (0 : ℝ) < 1
    norm_num
  · intro V hV
    obtain ⟨n, hn⟩ := (OMAaux427873.tends.eventually_mem hV).exists
    exact ⟨_, hn, OMAaux427873.notJoined n⟩
