import OMAReductions.R_mo_110601_R1
import Mathlib

-- Step mo-110601.R1.H2: The net v is Cauchy: pick k with seminorm distance below eps/3, a tail where u k and v differ by less than eps/3 and a tail where u k is within eps/6 of its limit, join the two tails by directedness and use the triangle inequality; completeness of the complex numbers gives the limit.
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_mo_110601_R1.H2 := by
  show ∀ (A : Type) [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (u : ℕ → A → ℂ) (v : A → ℂ), (∀ k, OMA.S_mo_110601.EvBounded (u k) ∧ ∃ L : ℂ, Filter.Tendsto (u k) Filter.atTop (nhds L)) → OMA.S_mo_110601.EvBounded v → Filter.Tendsto (fun k => OMA.S_mo_110601.lsn (u k - v)) Filter.atTop (nhds 0) → ∃ L : ℂ, Filter.Tendsto v Filter.atTop (nhds L)
  intro A _ _ _ u v hu _ hlim
  -- the net v is Cauchy; the complex numbers are complete
  have hC : Cauchy (Filter.map v Filter.atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, ?_⟩
    intro ε hε
    have h0 : (0 : ENNReal) < ENNReal.ofReal (ε / 3) := ENNReal.ofReal_pos.mpr (by linarith)
    have hev : ∀ᶠ k in Filter.atTop,
        OMA.S_mo_110601.lsn (u k - v) < ENNReal.ofReal (ε / 3) :=
      hlim.eventually (gt_mem_nhds h0)
    obtain ⟨k, hk⟩ := hev.exists
    unfold OMA.S_mo_110601.lsn at hk
    rw [iInf_lt_iff] at hk
    obtain ⟨α1, hα1⟩ := hk
    obtain ⟨L, hL⟩ := (hu k).2
    have hball : ∀ᶠ β in Filter.atTop, dist (u k β) L < ε / 6 :=
      hL.eventually (Metric.ball_mem_nhds L (by linarith))
    obtain ⟨α2, -, hα2⟩ := Filter.atTop_basis.eventually_iff.mp hball
    obtain ⟨α, h1, h2⟩ := exists_ge_ge α1 α2
    refine ⟨v '' Set.Ici α, Filter.image_mem_map (Filter.mem_atTop α), ?_⟩
    rintro x ⟨β, hβ, rfl⟩ y ⟨γ, hγ, rfl⟩
    have hβ' : α ≤ β := hβ
    have hγ' : α ≤ γ := hγ
    have hb : ∀ δ, α ≤ δ → ‖u k δ - v δ‖ < ε / 3 := by
      intro δ hδ
      have hle : ENNReal.ofReal ‖(u k - v) δ‖
          ≤ ⨆ β : A, ⨆ (_ : α1 ≤ β), ENNReal.ofReal ‖(u k - v) β‖ :=
        le_iSup₂ (f := fun β (_ : α1 ≤ β) => ENNReal.ofReal ‖(u k - v) β‖) δ (h1.trans hδ)
      have hlt := lt_of_le_of_lt hle hα1
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hlt
    have e1 := hb β hβ'
    have e2 := hb γ hγ'
    have e3 : dist (u k β) L < ε / 6 := hα2 (Set.mem_Ici.mpr (h2.trans hβ'))
    have e4 : dist (u k γ) L < ε / 6 := hα2 (Set.mem_Ici.mpr (h2.trans hγ'))
    have d1 : dist (v β) (u k β) < ε / 3 := by
      rw [dist_comm, dist_eq_norm]
      exact e1
    have d2 : dist (u k γ) (v γ) < ε / 3 := by
      rw [dist_eq_norm]
      exact e2
    have d3 : dist L (u k γ) < ε / 6 := by
      rw [dist_comm]
      exact e4
    have t1 := dist_triangle4 (v β) (u k β) L (u k γ)
    have t2 := dist_triangle (v β) (u k γ) (v γ)
    linarith
  obtain ⟨L, hL⟩ := CompleteSpace.complete hC
  exact ⟨L, hL⟩
