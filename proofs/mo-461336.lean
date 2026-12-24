import OMAStatements.S_mo_461336
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_461336 in
theorem OMA.solution : type_of% @OMA.S_mo_461336.main := by
  intro n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  set p : Fin n → Fin n → ℝ := fun i j => if i = j then (n : ℝ)⁻¹ else 0 with hp
  set q : Fin n → Fin n → ℝ := fun _ _ => (n : ℝ)⁻¹ * (n : ℝ)⁻¹ with hq
  have rp : ∀ i, row p i = (n : ℝ)⁻¹ := by intro i; simp [row, hp]
  have rq : ∀ i, row q i = (n : ℝ)⁻¹ := by
    intro i; simp [row, hq]; field_simp
  have cp : ∀ j, col p j = (n : ℝ)⁻¹ := by intro j; simp [col, hp]
  have cq : ∀ j, col q j = (n : ℝ)⁻¹ := by
    intro j; simp [col, hq]; field_simp
  have prob : ∀ δ, probable p δ = probable q δ := by
    intro δ; ext w; simp [probable, cp, cq]
  have mp : mutualInfo p = Real.log n := by
    simp only [mutualInfo, rp, cp]
    simp [hp]
    field_simp
  have mq : mutualInfo q = 0 := by
    simp only [mutualInfo, rq, cq]
    simp [hq]
  refine ⟨p, q, ?_, ?_, ?_, fun i => ⟨rp i, rq i⟩, fun j => ⟨cp j, cq j⟩, prob, ?_, mp, mq, ?_⟩
  · intro i j; refine ⟨?_, ?_⟩ <;> simp only [hp, hq] <;> (try split_ifs) <;> positivity
  · simp [hp]; field_simp
  · simp [hq]; field_simp
  · intro δ ε; rw [prob δ]
  · rw [mp, mq]; exact (Real.log_pos hn1).ne'
