import OMAStatements.S_mo_159370
import Mathlib

/-! Two functions interchange linear and quadratic growth on the even and odd
integers. Both diverge to infinity, but neither eventually bounds the other
up to a constant. -/

open OMA.S_mo_159370 Filter Asymptotics

private def alternating (p : ℕ) : Seq :=
  ⟨fun n => if n % 2 = p then (n+1)^2 else n+1, by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    simp only [id_eq]; split <;> nlinarith⟩

private lemma incomparable (p q : ℕ) (hp : p < 2) (hneq : p ≠ q) :
    ¬ leO (alternating p) (alternating q) := by
  intro H
  obtain ⟨C,hC⟩ := isBigO_iff.mp H
  obtain ⟨N,hN⟩ := eventually_atTop.1 hC
  obtain ⟨m,hm⟩ := exists_nat_gt C
  let n := 2 * (N+m+1) + p
  have hn : N ≤ n := by dsimp [n]; omega
  have hpar : n % 2 = p := by dsimp [n]; omega
  have bound := hN n hn
  simp [alternating,hpar,hneq,Real.norm_eq_abs] at bound
  rw [abs_of_pos (by positivity : 0 < (n:ℝ)+1)] at bound
  have hm' : (m : ℝ) < (n : ℝ) + 1 := by
    exact_mod_cast (show m < n+1 by dsimp [n]; omega)
  nlinarith [mul_pos (sub_pos.mpr (hm.trans hm')) (by positivity : 0 < (n:ℝ)+1)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159370.main) := by
  rintro ⟨ι, order, wellFounded, φ, _, reflect⟩
  rcases le_total (φ (alternating 0)) (φ (alternating 1)) with h|h
  · exact incomparable 0 1 (by decide) (by decide) ((reflect _ _).mpr h)
  · exact incomparable 1 0 (by decide) (by decide) ((reflect _ _).mpr h)
