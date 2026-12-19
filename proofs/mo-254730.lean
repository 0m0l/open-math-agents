import OMAStatements.S_mo_254730
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_254730.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro d z F S _ hS ⟨k, hk, hne⟩
    classical
    let P (s : ℕ) := ∀ j : Fin d → ℕ, (∀ i, 1 ≤ j i ∧ j i ≤ s) → F (∑ i, (j i : ℂ) * z i) = 0
    have hb (t : ℕ) (ht : P t) : t ≤ Finset.univ.sup k := by
      by_contra! h
      exact hne (ht k fun i => ⟨hk i, (Finset.le_sup (Finset.mem_univ i)).trans h.le⟩)
    exact ⟨Nat.findGreatest P _, Nat.le_findGreatest (hb S hS) hS, Nat.findGreatest_spec (P := P) (hb S hS) hS,
      fun t ht => Nat.le_findGreatest (hb t ht) ht⟩
  · intro a ha ⟨A, hA⟩
    refine ⟨Real.exp A, Real.exp_pos _, fun s hs => ?_⟩
    rw [Real.rpow_def_of_pos (Real.exp_pos A), Real.log_exp, ← Real.exp_log (ha s hs)]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hA s hs)).1])
  · refine ⟨fun s => Real.exp (-((s : ℝ) ^ (5 / 2 : ℝ)) * s), fun _ _ => Real.exp_pos _,
      ⟨1, one_pos, fun s hs => ?_⟩, fun ⟨C, hC, h⟩ => ?_⟩
    · rw [Real.log_exp, one_mul]
      nlinarith [Real.rpow_nonneg (Nat.cast_nonneg s) (5 / 2 : ℝ), (Nat.one_le_cast.2 hs : (1 : ℝ) ≤ s)]
    · obtain ⟨n, hn⟩ := exists_nat_gt (Real.log C)
      have hh := h (n + 1) (by omega)
      rw [Real.rpow_def_of_pos hC, Real.exp_le_exp] at hh
      push_cast at hh
      nlinarith [mul_pos (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < n + 1) (5 / 2 : ℝ))
        (by linarith : (0 : ℝ) < n + 1 - Real.log C)]
