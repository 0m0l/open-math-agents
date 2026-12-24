import OMAStatements.S_oeis_a207384

open OMA.S_oeis_a207384

open Finset

private theorem logQuot_mono : MonotoneOn (fun x : ℝ => x / Real.log x) (Set.Ici 3) := by
  apply StrictMonoOn.monotoneOn
  refine strictMonoOn_of_deriv_pos (convex_Ici 3) ?_ ?_
  · refine continuous_id.continuousOn.div (Real.continuousOn_log.mono ?_) ?_
    · intro x hx
      change 3 ≤ x at hx
      simpa using (show x ≠ 0 by linarith)
    · intro x hx
      exact ne_of_gt (Real.log_pos (by change 3 ≤ x at hx; linarith))
  · intro x hx
    rw [interior_Ici] at hx
    have hx3 : (3 : ℝ) < x := hx
    have hl3 : Real.log 3 < Real.log x := Real.strictMonoOn_log
      (show (3 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show x ∈ Set.Ioi 0 from lt_trans (by norm_num) hx3) hx3
    have hlog : 1 < Real.log x := by linarith [Real.log_three_gt_d9]
    have hder := (hasDerivAt_id x).div (Real.hasDerivAt_log (by linarith : x ≠ 0))
      (ne_of_gt (by linarith : 0 < Real.log x))
    change 0 < deriv (id / Real.log) x
    rw [hder.deriv]
    apply div_pos
    · have hx0 : x ≠ 0 := by linarith
      simp only [id_eq, one_mul, mul_inv_cancel₀ hx0]
      linarith
    · positivity

private theorem separated (i j : ℕ) (hi : 1 ≤ i) (hij : i + 2 ≤ j) :
    realTerm i + 2 ≤ realTerm j := by
  have hcast (a b : ℕ) (h : a + 2 ≤ b) : (a : ℝ) + 2 ≤ b := by exact_mod_cast h
  by_cases he : i = 1
  · subst i
    have hlog : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      ring
    have hbase : (4 : ℝ) / Real.log 4 = 2 / Real.log 2 := by
      rw [hlog]
      field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      ring
    have hh := logQuot_mono (show (4 : ℝ) ∈ Set.Ici 3 by norm_num)
      (show (j + 1 : ℝ) ∈ Set.Ici 3 by
        change (3 : ℝ) ≤ (j : ℝ) + 1
        exact_mod_cast (show 3 ≤ j + 1 by omega))
      (show (4 : ℝ) ≤ j + 1 by exact_mod_cast (show 4 ≤ j + 1 by omega))
    change (4 : ℝ) / Real.log 4 ≤ (j + 1 : ℝ) / Real.log (j + 1) at hh
    rw [hbase] at hh
    have hj := hcast 1 j hij
    unfold realTerm
    norm_num at ⊢
    have hj' : (3 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 3 ≤ j by omega)
    linarith
  · have hi' : (i + 1 : ℝ) ∈ Set.Ici 3 := by
      change (3 : ℝ) ≤ (i : ℝ) + 1
      exact_mod_cast (show 3 ≤ i + 1 by omega)
    have hj' : (j + 1 : ℝ) ∈ Set.Ici 3 := by
      change (3 : ℝ) ≤ (j : ℝ) + 1
      exact_mod_cast (show 3 ≤ j + 1 by omega)
    have hh := logQuot_mono hi' hj'
      (show (i + 1 : ℝ) ≤ j + 1 by exact_mod_cast (show i + 1 ≤ j + 1 by omega))
    have hj := hcast i j hij
    unfold realTerm
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a207384.main := by
  classical
  intro n hn
  have hnat : integerTerm (n + 1) ≤ integerTerm n + 2 := by
    unfold integerTerm Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_succ]
    split <;> omega
  have hbound : (integerTerm (n + 1) : ℝ) ≤ (integerTerm n : ℝ) + 2 := by
    exact_mod_cast hnat
  let s := (Icc 1 (integerTerm (n + 1))).filter
    (fun k => (integerTerm n : ℝ) ≤ realTerm k ∧ realTerm k < integerTerm (n + 1))
  have hc : s.card ≤ 2 := by
    by_cases hne : s.Nonempty
    · let m := s.min' hne
      have hm := mem_filter.mp (s.min'_mem hne)
      have hm1 := (mem_Icc.mp hm.1).1
      have hs : s ⊆ {m, m + 1} := by
        intro j hj
        have hmin := s.min'_le j hj
        have hlt := (mem_filter.mp hj).2.2
        have hj' : j < m + 2 := by
          by_contra! h
          have hc := separated m j hm1 h
          linarith [hm.2.1]
        have : j = m ∨ j = m + 1 := by omega
        simpa using this
      have hh := card_le_card hs
      simpa [show m ≠ m + 1 by omega] using hh
    · simp [not_nonempty_iff_eq_empty.mp hne]
  change 1 + s.card ∈ ({1, 2, 3} : Finset ℕ)
  simp only [mem_insert, mem_singleton]
  omega
