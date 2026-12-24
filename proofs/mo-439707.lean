import OMAStatements.S_mo_439707
import Mathlib.Tactic.Linarith

open MeasureTheory Metric

theorem OMA.solution : type_of% @OMA.S_mo_439707.main := by
  intro A Y _ _ _ _ _ μ _ _ p hi hc he
  rw [continuous_iff_continuousAt]
  rintro ⟨a,y⟩
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hp : 0 < ε / 4 := by linarith
  obtain ⟨r,hr,h⟩ := he a y _ hp
  let S := ball y r
  let F := fun b => ⨍ z in S, p b z ∂μ
  have hF : Continuous F := by
    simp only [F, average_eq]
    exact (continuous_const (y := ((μ.restrict S).real Set.univ)⁻¹)).smul (hc y r hr)
  have bound (b : A) (hb : dist b a < r) : |F b - p b y| < ε / 4 := by
    have hs : μ S ≠ 0 := (Metric.measure_ball_pos μ y hr).ne'
    have hf : μ S ≠ ⊤ := measure_ball_ne_top
    obtain ⟨u,hu,lu⟩ := exists_le_setAverage hs hf (hi b).integrableOn
    obtain ⟨v,hv,lv⟩ := exists_setAverage_le hs hf (hi b).integrableOn
    change p b u ≤ F b at lu
    change F b ≤ p b v at lv
    rw [abs_lt]
    constructor
    · linarith [(abs_lt.mp (h b hb u hu)).1]
    · linarith [(abs_lt.mp (h b hb v hv)).2]
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := a)) _ hp
  refine ⟨min δ r, lt_min hδ hr, ?_⟩
  rintro ⟨b,z⟩ hb
  rw [Prod.dist_eq, max_lt_iff] at hb
  obtain ⟨hbδ,hbr⟩ := lt_min_iff.mp hb.1
  have h₁ := abs_lt.mp (h b hbr z (lt_min_iff.mp hb.2).2)
  have h₂ := abs_lt.mp (bound b hbr)
  have h₃ := hd hbδ
  rw [Real.dist_eq, abs_lt] at h₃
  have h₄ := abs_lt.mp (bound a (by simpa using hr))
  change dist (p b z) (p a y) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
