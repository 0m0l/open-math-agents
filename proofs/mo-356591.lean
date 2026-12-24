import OMAStatements.S_mo_356591
import Mathlib

open Filter Topology Metric MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_356591.main := by
  intro M _ _ _ _ _ μ _ C hC
  let t : Set (M × ℝ) := {p | 0 < p.2 ∧
    μ (closedBall p.1 (3 * p.2)) ≤ (C : ENNReal) * μ (closedBall p.1 p.2) ∧
    IsCompact (closedBall p.1 p.2)}
  have hf : ∀ x ∈ (univ : Set M), ∃ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ a ∈ t, a.2 = ε ∧ a.1 = x := by
    intro x _
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ IsCompact (closedBall x r) :=
      Filter.Eventually.and (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
        (eventually_nhdsWithin_of_eventually_nhds (eventually_isCompact_closedBall x))
    apply ((hC x).and_eventually hev).mono
    rintro r ⟨h1, h2, h3⟩
    exact ⟨(x, r), ⟨h2, h1, h3⟩, rfl, rfl⟩
  obtain ⟨u, hut, hu, hdisj, hmeas⟩ := Vitali.exists_disjoint_covering_ae' μ univ t C
    (fun p => p.2) (fun p => p.1) (fun p => closedBall p.1 p.2)
    (fun a _ => Subset.rfl) (fun a ha => ha.2.1)
    (fun a ha => ⟨a.1, by
      rw [interior_eq_nhds']
      exact closedBall_mem_nhds a.1 ha.1⟩)
    (fun a _ => isClosed_closedBall) hf
  exact ⟨u, hu, fun p hp => ⟨(hut hp).1, (hut hp).2.2⟩, hdisj, hmeas⟩
