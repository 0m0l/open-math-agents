import OMAStatements.S_mo_469935
import Mathlib
open OMA.S_mo_469935 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_469935.main := by
  have D k (c : ℝ) x : density k (fun _ => c) x = c ^ 2 := by
    induction k generalizing c x with
    | zero => rfl
    | succ k ih => simp [density, show ∀ i j, rot i j (fun _ : E => c) = fun _ => 0 from fun i j => funext fun y => by simp [rot], ih]
  have Z (c : ℝ) j r : radial (fun _ => c) j r = fun _ => if j = 0 then c else 0 := by
    ext; cases j <;> simp [radial, iteratedDeriv_succ']
  have A k (c : ℝ) : angularSq k (fun _ => c) = 4 * Real.pi * c ^ 2 := by
    simp [angularSq, D]; ring
  have W τ k (c : ℝ) : weightedSq τ k (radial (fun _ => c) 0) = fun r => r ^ (-2 * τ - 1) * (4 * Real.pi * c ^ 2) :=
    funext fun r => by simp [weightedSq, Z, A]
  intro k hk δ hδ
  refine ⟨fun _ => 1, fun _ => 0, fun _ => 1, contDiff_const, contDiff_const, contDiff_const, fun _ _ => by simp [lap],
    by simp, by simp [weightedMem, W], fun h => ?_, fun C hC => ?_⟩
  · rw [weightedMem, W] at h
    have := (integrableOn_Ioi_rpow_iff (s := -2 * δ - 1) one_pos).1 (IntegrableOn.congr_fun
      ((h.mono_set Ioi_subset_Ici_self).div_const (4 * Real.pi)) (fun r _ => by field_simp) measurableSet_Ioi)
    linarith [hδ.2]
  · obtain ⟨r, hr, e⟩ : ∃ r : ℝ, 1 ≤ r ∧ r ^ (-δ) = C + 1 := ⟨_, Real.one_le_rpow (by linarith) (by simp [hδ.2.le]),
      Real.rpow_inv_rpow (by linarith) (by linarith [hδ.2])⟩
    refine ⟨r, hr, ?_⟩
    simpa [weightedNorm, W, Z, A, e] using
      mul_lt_mul_of_pos_right (lt_add_one C) (by positivity : 0 < Real.sqrt 4 * Real.sqrt Real.pi)
