import OMAStatements.S_mo_450952
import Mathlib

/-!
Pick `s ≤ r` with `μ (ball x (3 s)) ≤ C μ (ball x s)`. A finite `s`-net `T` of the compact space bounds
the size of `2 s`-separated finite sets, so there is one, `F`, of maximal size. Its `s`-balls are
disjoint, and by maximality the `3 s`-balls cover the space, so `μ univ ≤ C * Σ μ (ball x s)`, and
`l * μ univ < C⁻¹ * μ univ ≤ Σ μ (ball x s)`.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_450952.main := by
  intro X _ _ _ _ μ _ _ _ _ hμ _ _ _ C hC1 hCtop hC l _ hl r hr _
  classical
  obtain ⟨s, hs0, hsr, hs3⟩ := hC r hr
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover (fun x : X => Metric.ball x s)
    (fun x _ => Metric.ball_mem_nhds x hs0)
  have hcen : ∀ y : X, ∃ x ∈ T, dist y x < s := by
    intro y
    have hy := hT (Set.mem_univ y)
    rw [Set.mem_iUnion₂] at hy
    obtain ⟨x, hx, hyx⟩ := hy
    exact ⟨x, hx, hyx⟩
  choose g hgT hgd using hcen
  let P : Finset X → Prop := fun F => ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 2 * s ≤ dist x y
  have hbound : ∀ F, P F → F.card ≤ T.card := by
    intro F hF
    refine Finset.card_le_card_of_injOn g (fun x _ => hgT x) ?_
    intro x hx y hy hxy
    by_contra hne
    have h1 := hF x hx y hy hne
    have h5 : dist (g x) y < s := by
      rw [hxy, dist_comm]
      exact hgd y
    linarith [dist_triangle x (g x) y, hgd x]
  let S : Set ℕ := {k | ∃ F, P F ∧ F.card = k}
  have hP0 : P ∅ := by
    intro x hx
    simp at hx
  have hSne : S.Nonempty := ⟨0, ∅, hP0, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨T.card, ?_⟩
    rintro k ⟨F, hF, rfl⟩
    exact hbound F hF
  obtain ⟨F, hPF, hFcard⟩ := Nat.sSup_mem hSne hSbdd
  have hmax : ∀ G, P G → G.card ≤ F.card := by
    intro G hG
    rw [hFcard]
    exact le_csSup hSbdd ⟨G, hG, rfl⟩
  have hcov : ∀ y : X, ∃ x ∈ F, dist y x < 2 * s := by
    intro y
    by_contra hno
    have hfar : ∀ x ∈ F, 2 * s ≤ dist y x := fun x hx => not_lt.1 (fun h => hno ⟨x, hx, h⟩)
    have hyF : y ∉ F := by
      intro hy
      have h0 := hfar y hy
      rw [dist_self] at h0
      linarith
    have hP : P (insert y F) := by
      intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact hfar b hb
      · rw [dist_comm]
        exact hfar a ha
      · exact hPF a ha b hb hab
    have hc := hmax _ hP
    rw [Finset.card_insert_of_notMem hyF] at hc
    omega
  refine ⟨s, hs0, hsr, F, ?_, ?_⟩
  · intro x hx y hy hxy
    exact Metric.ball_disjoint_ball (by linarith [hPF x hx y hy hxy])
  · have hcover3 : (Set.univ : Set X) ⊆ ⋃ x ∈ F, Metric.ball x (3 * s) := by
      intro y _
      obtain ⟨x, hx, hyx⟩ := hcov y
      exact Set.mem_iUnion₂.2 ⟨x, hx, by rw [Metric.mem_ball]; linarith⟩
    have h1 : μ Set.univ ≤ C * ∑ x ∈ F, μ (Metric.ball x s) := by
      calc μ Set.univ ≤ μ (⋃ x ∈ F, Metric.ball x (3 * s)) := measure_mono hcover3
        _ ≤ ∑ x ∈ F, μ (Metric.ball x (3 * s)) := measure_biUnion_finset_le F _
        _ ≤ ∑ x ∈ F, C * μ (Metric.ball x s) := Finset.sum_le_sum fun x _ => hs3 x
        _ = C * ∑ x ∈ F, μ (Metric.ball x s) := (Finset.mul_sum _ _ _).symm
    have hC0 : C ≠ 0 := (lt_of_lt_of_le zero_lt_one hC1).ne'
    have hCne : C⁻¹ * C = 1 := ENNReal.inv_mul_cancel hC0 hCtop.ne
    calc l * μ Set.univ < C⁻¹ * μ Set.univ :=
          ENNReal.mul_lt_mul_left hμ (measure_ne_top μ _) hl
      _ ≤ C⁻¹ * (C * ∑ x ∈ F, μ (Metric.ball x s)) := by gcongr
      _ = ∑ x ∈ F, μ (Metric.ball x s) := by rw [← mul_assoc, hCne, one_mul]
