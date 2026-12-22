import OMAReductions.R_opg_diagonal_ramsey_numbers_R1
import Mathlib

open Filter Topology OMA.S_opg_diagonal_ramsey_numbers

/-- A zero infimum at a positive clique size forces the defining sets at larger sizes to be empty. -/
private theorem diagonalRamsey_zero_of_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hz : diagonalRamsey a = 0) : diagonalRamsey b = 0 := by
  unfold diagonalRamsey at hz ⊢
  rw [Nat.sInf_eq_zero] at hz ⊢
  have hempty := hz.resolve_left (by
    intro h
    rcases h (⊥ : SimpleGraph (Fin 0)) with hcopy | hcopy <;>
      obtain ⟨f⟩ := hcopy <;> exact Fin.elim0 (f ⟨0, ha⟩))
  right
  rw [Set.eq_empty_iff_forall_notMem] at hempty ⊢
  intro n hn
  have hcopy : (⊤ : SimpleGraph (Fin a)).IsContained (⊤ : SimpleGraph (Fin b)) :=
    (SimpleGraph.Embedding.completeGraph (Fin.castLEEmb hab)).isContained
  exact hempty n (fun G => (hn G).imp hcopy.trans hcopy.trans)

theorem OMA.solution : OMA.R_opg_diagonal_ramsey_numbers_R1.H1 := by
  unfold OMA.R_opg_diagonal_ramsey_numbers_R1.H1
  intro h
  by_cases hzero : ∃ a : ℕ, 0 < a ∧ diagonalRamsey a = 0
  · obtain ⟨a, ha, hz⟩ := hzero
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop a] with k hk
    have hk' : (k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (ha.trans_le hk))
    change 0 = (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))
    rw [diagonalRamsey_zero_of_le ha hk hz, Nat.cast_zero, Real.zero_rpow (one_div_ne_zero hk')]
  · let u (k : ℕ) : ℝ := Real.log (diagonalRamsey k : ℝ) / (k : ℝ)
    have hc : CauchySeq u := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := h m
      refine ⟨N, fun j hj k hk => ?_⟩
      rw [Real.dist_eq]
      exact (hN j k hj hk).trans_lt hm
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨Real.exp l, (Real.continuous_exp.continuousAt.tendsto.comp hl).congr' ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hbase : 0 < (diagonalRamsey k : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun hz => hzero ⟨k, hk, hz⟩)
    change Real.exp (u k) = (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))
    rw [Real.rpow_def_of_pos hbase, mul_one_div]
