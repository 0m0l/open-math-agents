import OMAStatements.S_mo_110633
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.Real.Lemmas

open OMA.S_mo_110633

private lemma isOpen_lt_of_lsc_usc {X : Type} [TopologicalSpace X] {u v : X → ℝ}
    (hu : LowerSemicontinuous u) (hv : UpperSemicontinuous v) :
    IsOpen {x : X | v x < u x} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨c, hvc, hcu⟩ := exists_between (show v x < u x from hx)
  refine ⟨{y : X | v y < c} ∩ {y : X | c < u y}, ?_, ?_, ?_⟩
  · intro y hy
    exact lt_trans (show v y < c from hy.1) (show c < u y from hy.2)
  · exact (hv.isOpen_preimage c).inter (hu.isOpen_preimage c)
  · exact ⟨hvc, hcu⟩

theorem OMA.solution : type_of% @OMA.S_mo_110633.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ u v hu hv
    refine ⟨isOpen_lt_of_lsc_usc hu hv, ?_⟩
    intro x hx
    exact max_eq_left (le_of_lt hx)
  · intro X _ u v u_k huk hv hle
    refine ⟨fun k => isOpen_lt_of_lsc_usc (huk k).lowerSemicontinuous hv, ?_⟩
    intro x hx
    simp only [Set.mem_iInter]
    intro k
    exact lt_of_lt_of_le (show v x < u x from hx) (hle k x)
  · refine ⟨Set.indicator ({0} : Set ℝ) (fun _ => (1 : ℝ)), fun _ => (0 : ℝ), ?_, ?_, ?_⟩
    · intro x y hxy
      by_cases hx : x = 0
      · subst hx
        have h1y : (1 : ℝ) < y := by simpa using hxy
        refine Filter.Eventually.of_forall (fun z => ?_)
        by_cases hz : z = 0
        · subst hz; simpa using h1y
        · simp [hz]; linarith
      · have h0y : (0 : ℝ) < y := by simpa [hx] using hxy
        have hopen : IsOpen ({0}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
        have hmem : x ∈ ({0}ᶜ : Set ℝ) := hx
        filter_upwards [hopen.mem_nhds hmem] with z hz
        have hzne : z ≠ 0 := hz
        simp [hzne, h0y]
    · exact continuous_const.upperSemicontinuous
    · intro hopen
      have hset : {x : ℝ | (0 : ℝ) < Set.indicator ({0} : Set ℝ) (fun _ => (1 : ℝ)) x} = {0} := by
        ext x
        by_cases hx : x = 0
        · subst hx; simp
        · simp [hx]
      rw [hset] at hopen
      have hnhds : ({0} : Set ℝ) ∈ nhds (0 : ℝ) := hopen.mem_nhds rfl
      rw [Metric.mem_nhds_iff] at hnhds
      obtain ⟨ε, hε, hsub⟩ := hnhds
      have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
        linarith
      have h0 : ε / 2 = 0 := hsub hmem
      linarith
