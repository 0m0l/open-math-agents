import OMAStatements.S_mo_401587

open OMA.S_mo_401587
open Set Metric Filter Topology
open scoped NNReal

namespace OMA.P_mo_401587

theorem retract {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : IsClosed s) (hc : Convex ℝ s) (hn : s.Nonempty) :
    ∃ r : E → s, Continuous r ∧ (∀ x : s, r x = x) ∧
      (∀ v : E, ∀ x : s, dist (r v : E) x ≤ 3 * dist v x) := by
  classical
  let t : (sᶜ : Set E) → Set E := fun v =>
    s ∩ closedBall (v : E) (2 * infDist (v : E) s)
  have ht : ∀ v, Convex ℝ (t v) := fun v => hc.inter (convex_closedBall _ _)
  have hlocal : ∀ v : (sᶜ : Set E), ∃ c : E, ∀ᶠ y in 𝓝 v, c ∈ t y := by
    intro v
    have hv : 0 < infDist (v : E) s := (hs.notMem_iff_infDist_pos hn).mp v.property
    obtain ⟨c, hcs, hcv⟩ := (infDist_lt_iff hn).mp (show infDist (v : E) s < 2 * infDist (v : E) s by linarith)
    have h₁ : Continuous (fun y : (sᶜ : Set E) => dist c (y : E)) :=
      continuous_const.dist continuous_subtype_val
    have h₂ : Continuous (fun y : (sᶜ : Set E) => 2 * infDist (y : E) s) :=
      continuous_const.mul ((continuous_infDist_pt s).comp continuous_subtype_val)
    refine ⟨c, (h₁.continuousAt.eventually_lt h₂.continuousAt ?_).mono ?_⟩
    · rw [dist_comm]
      exact hcv
    · intro y hy
      exact ⟨hcs, le_of_lt hy⟩
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const ht hlocal
  let R : E → E := fun v => if h : v ∈ s then v else g ⟨v, h⟩
  have Rid (v : E) (hv : v ∈ s) : R v = v := by simp [R, hv]
  have Rout (v : E) (hv : v ∉ s) : R v = g ⟨v, hv⟩ := by simp [R, hv]
  have Rmem (v : E) : R v ∈ s := by
    by_cases hv : v ∈ s
    · rwa [Rid v hv]
    · rw [Rout v hv]
      exact (hg ⟨v, hv⟩).1
  have Rnear (v : E) (x : E) (hx : x ∈ s) : dist (R v) x ≤ 3 * dist v x := by
    by_cases hv : v ∈ s
    · rw [Rid v hv]
      linarith [dist_nonneg (x := v) (y := x)]
    · have H : dist (g ⟨v, hv⟩) v ≤ 2 * infDist v s := (hg ⟨v, hv⟩).2
      rw [Rout v hv]
      linarith [dist_triangle (g ⟨v, hv⟩) v x, infDist_le_dist_of_mem (x := v) hx]
  have hR : Continuous R := by
    rw [Metric.continuous_iff]
    intro x ε hε
    by_cases hx : x ∈ s
    · refine ⟨ε / 3, by positivity, fun y hy => ?_⟩
      rw [Rid x hx]
      linarith [Rnear y x hx]
    · obtain ⟨d, hd, hgd⟩ := Metric.continuousAt_iff.mp (g.continuous.continuousAt (x := ⟨x, hx⟩)) ε hε
      have hpos := (hs.notMem_iff_infDist_pos hn).mp hx
      refine ⟨min d (infDist x s), lt_min hd hpos, fun y hy => ?_⟩
      have hy' : y ∉ s := by
        apply notMem_of_dist_lt_infDist (x := x)
        rw [dist_comm]
        exact hy.trans_le (min_le_right _ _)
      rw [Rout x hx, Rout y hy']
      exact hgd (show dist (⟨y, hy'⟩ : (sᶜ : Set E)) ⟨x, hx⟩ < d from
        hy.trans_le (min_le_left _ _))
  refine ⟨fun v => ⟨R v, Rmem v⟩, hR.subtype_mk _, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    exact Rid x x.property
  · intro v x
    exact Rnear v x x.property

end OMA.P_mo_401587

theorem OMA.solution : type_of% @OMA.S_mo_401587.main := by
  intro X E _ _ _ _ _ o δ _ b hb hdir
  have hs : IsClosed (Probabilities δ) := isClosed_closure
  have hc : Convex ℝ (Probabilities δ) := (convex_convexHull ℝ (range δ)).closure
  have hn : (Probabilities δ).Nonempty := ⟨δ o, (dirac δ o).property⟩
  obtain ⟨r, hr, hid, hnear⟩ := OMA.P_mo_401587.retract hs hc hn
  refine ⟨b ∘ r, hb.comp hr, ?_, ?_, ?_⟩
  · intro μ
    exact congrArg b (hid μ)
  · intro x
    exact (congrArg b (hid (dirac δ x))).trans (hdir x)
  · intro L hL v μ
    have h := hL.dist_le_mul (r v) μ
    change dist (b (r v)) (b μ) ≤ _
    have h' : dist (r v) μ ≤ 3 * dist v (μ : E) := hnear v μ
    calc
      dist (b (r v)) (b μ) ≤ (L : ℝ) * dist (r v) μ := h
      _ ≤ (L : ℝ) * (3 * dist v (μ : E)) := mul_le_mul_of_nonneg_left h' L.coe_nonneg
      _ = _ := by ring
