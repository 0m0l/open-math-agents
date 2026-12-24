import OMAStatements.S_robust_chemical_functions_floor_affine
-- Upstream: lefttosolve statements/robust-chemical-functions-floor-affine.lean (declaration OMA.S_robust_chemical_functions_floor_affine.main)
-- Credit: @TataSatyaPratheek
-- Idea: the solution only needs one-sided (right) derivatives, so with no reactions it may jump between
-- equilibria; a network with no reactions then "robustly computes" the constant -1, which is not ≥ 0.

open OMA.S_robust_chemical_functions_floor_affine in
theorem OMA.disproof : ¬ (type_of% @OMA.S_robust_chemical_functions_floor_affine.main) := by
  intro H
  have hrc : RobustlyComputes (⟨fun _ _ => 0, fun _ _ => 0⟩ : CRN 1 0) Fin.elim0 (fun _ => 0) 0
      (fun _ => -1) := by
    intro κ _ x _
    refine ⟨fun t => if t < 1 then (fun _ => 0) else (fun _ => -1), ?_, ?_, ?_, ?_⟩
    · intro i; exact Fin.elim0 i
    · intro S _; simp
    · intro t _
      have hf : ∀ y, field (⟨fun _ _ => 0, fun _ _ => 0⟩ : CRN 1 0) κ y = 0 := by
        intro y; funext S; simp [field]
      rw [hf]
      rcases lt_or_ge t 1 with ht | ht
      · apply (hasDerivWithinAt_const t (Set.Ici t) (fun _ : Fin 1 => (0:ℝ))).congr_of_eventuallyEq
        · filter_upwards [inter_mem_nhdsWithin (Set.Ici t) (Iio_mem_nhds ht)] with u hu
          simp [Set.mem_Iio.mp hu.2]
        · simp [ht]
      · apply (hasDerivWithinAt_const t (Set.Ici t) (fun _ : Fin 1 => (-1:ℝ))).congr_of_eventuallyEq
        · filter_upwards [self_mem_nhdsWithin] with u hu
          have : ¬ u < 1 := not_lt.mpr (le_trans ht hu)
          simp [this]
        · simp [not_lt.mpr ht]
    · apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_ge_atTop 1] with t ht
      simp [not_lt.mpr ht]
  obtain ⟨T, w, h, w', h', hH⟩ := H 1 0 0 _ Fin.elim0 (fun _ => 0) 0 (fun _ => -1)
    (fun a => Fin.elim0 a) (fun _ => le_refl 0) hrc
  have h1 := hH Fin.elim0 (fun i => Fin.elim0 i)
    (fun k => decide (h k < ∑ i, (w k i : ℝ) * (Fin.elim0 i : ℝ))) (fun k => by simp)
  have h0 : (0:ℝ) ≤ max 0 (h' (fun k => decide (h k < ∑ i, (w k i : ℝ) * (Fin.elim0 i : ℝ)))
      + ∑ i, (w' (fun k => decide (h k < ∑ i, (w k i : ℝ) * (Fin.elim0 i : ℝ))) i : ℝ)
        * (Fin.elim0 i : ℝ)) := le_max_left _ _
  rw [← h1] at h0
  norm_num at h0
