import OMAStatements.S_mo_355256
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_355256.main := by
  intro L h
  dsimp only
  set k := Real.pi / L with he
  have hk : k * L = Real.pi := div_mul_cancel₀ _ h.ne'
  have hh : k * (L / 2) = Real.pi / 2 := by rw [← hk]; ring
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => k * y) k x := by simpa using (hasDerivAt_id x).const_mul k
  have hs (x : ℝ) := (hd x).sin
  have hc (x : ℝ) := (hd x).cos
  have du : deriv (fun y => Real.sin (k * y)) = fun y => Real.cos (k * y) * k := funext fun x => (hs x).deriv
  have dv : deriv (fun y => Real.cos (k * y)) = fun y => -Real.sin (k * y) * k := funext fun x => (hc x).deriv
  rw [du, dv]
  refine ⟨by simp, by simp [hk], by simp [hh], by simp, by simp [hk], by simp, ?_, ?_⟩
  · intro x
    rw [((hc x).mul_const k).deriv]; ring
  · intro x
    simp [k, dv, du, hh, hk, he] at *; field_simp
