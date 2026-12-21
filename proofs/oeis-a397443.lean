import OMAStatements.S_oeis_a397443
import Mathlib

open OMA.S_oeis_a397443 Filter Asymptotics Topology

private lemma eqv (A B : ℝ) : expansion A ~[atTop] expansion B := by
  have g (C : ℝ) : expansion C ~[atTop] (fun n : ℕ => (n : ℝ) * Real.log n) := by
    apply isEquivalent_of_tendsto_one
    have t1 : Tendsto (fun y : ℝ => Real.log y / y) atTop (𝓝 0) := by
      simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have t2 := tendsto_inv_atTop_zero (𝕜 := ℝ)
    have ht := ((tendsto_const_nhds (x := (1 : ℝ))).add (t1.sub t2)).add
      ((t1.mul t2).sub ((t2.mul t2).const_mul C))
    rw [show (1 : ℝ) + (0 - 0) + (0 * 0 - C * (0 * 0)) = 1 by simp] at ht
    refine (ht.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    simp [expansion]; field_simp; ring
  exact (g A).trans (g B).symm

private lemma p2 (a : ℕ → ℝ) : ¬ (∀ A, (expansion A ~[atTop] a) ↔ A = 2) := fun h => by
  have := (h 3).mp ((eqv 3 2).trans ((h 2).mpr rfl))
  norm_num at this

theorem OMA.solution : type_of% @OMA.S_oeis_a397443.main :=
  ⟨fun _ => p2 _, p2, eqv, fun A B n hn => by
    have : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    simp [expansion]; field_simp; ring⟩
