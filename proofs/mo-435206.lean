import OMAStatements.S_mo_435206
open Filter OMA.S_mo_435206
open scoped Topology

private theorem cesaro_a (n : ℕ) : a 1 0 (fun _ => false) n = (n : ℝ) + 1 := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    simp only [a, ih, sub_self, zero_mul, one_mul, zero_add, ite_self, Nat.cast_succ]

private theorem cesaro_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, ((i : ℝ) + 1)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

theorem OMA.solution : type_of% @OMA.S_mo_435206.main := by
  rintro ⟨F,hF⟩
  have h := hF 0 1 0 (by norm_num [Params]) (fun _ => false) (by norm_num [Allowed])
  have hb : ∀ᶠ n in atTop, average 1 0 (fun _ => false) n < F 0 1 0 + 1 :=
    (tendsto_order.mp h).2 _ (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1 hb
  obtain ⟨m,hm⟩ := exists_nat_gt (2 * (F 0 1 0 + 1))
  let n := max (N+1) m
  have h1 : N ≤ n := (Nat.le_succ N).trans (le_max_left _ _)
  have hn : 0 < n := (Nat.succ_pos N).trans_le (le_max_left _ _)
  have hm' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_max_right (N+1) m
  have av : average 1 0 (fun _ => false) n = ((n : ℝ) + 1) / 2 := by
    simp only [average, cesaro_a, cesaro_sum]
    field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast hn.ne']
  have hv := hN n h1
  rw [av] at hv
  linarith
