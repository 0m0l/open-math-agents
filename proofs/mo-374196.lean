import OMAStatements.S_mo_374196
import Mathlib.Tactic.Linarith

open OMA.S_mo_374196

private lemma isOpen_not_mem_range (t₀ : unitInterval) :
    IsOpen {p : PlanarCurve × PlanarCurve | p.1 t₀ ∉ Set.range p.2} := by
  rw [Metric.isOpen_iff]
  rintro ⟨f, g⟩ hfg
  have hclosed : IsClosed (Set.range g) := (isCompact_range g.continuous).isClosed
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl (f t₀) hfg
  refine ⟨r / 2, by linarith, ?_⟩
  rintro ⟨f', g'⟩ hdist ⟨t, ht⟩
  have h1 : dist f' f < r / 2 := (lt_of_le_of_lt (le_max_left _ _) (by simpa [Prod.dist_eq] using hdist))
  have h2 : dist g' g < r / 2 := (lt_of_le_of_lt (le_max_right _ _) (by simpa [Prod.dist_eq] using hdist))
  have hft : dist (f' t₀) (f t₀) < r / 2 :=
    lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist t₀) h1
  have hgt : dist (g' t) (g t) < r / 2 :=
    lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist t) h2
  have htri : dist (g t) (f t₀) < r := by
    calc dist (g t) (f t₀) ≤ dist (g t) (f' t₀) + dist (f' t₀) (f t₀) := dist_triangle _ _ _
      _ = dist (g' t) (g t) + dist (f' t₀) (f t₀) := by rw [← ht, dist_comm]
      _ < r / 2 + r / 2 := add_lt_add hgt hft
      _ = r := by ring
  exact hr_ball htri ⟨t, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_374196.main := by
  refine ⟨?_, ⟨fun p => JoinedIn.refl p.2, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩⟩
  have h0 := isOpen_not_mem_range 0
  have h1 := isOpen_not_mem_range 1
  have h0' := h0.preimage continuous_swap
  have h1' := h1.preimage continuous_swap
  exact h0.inter (h1.inter (h0'.inter h1'))
