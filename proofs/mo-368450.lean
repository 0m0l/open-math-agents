import OMAStatements.S_mo_368450
open Finset

-- sample u = Nat.find of the first n with u below the (n+1)-th partial sum; K characterises Nat.find (E u) = n
-- as membership in the cumulative interval, which gives the fiber and its volume directly.
theorem OMA.solution : type_of% @OMA.S_mo_368450.main := fun p hp hs h₁ => by
  have H := hs.hasSum_iff.2 h₁
  have M : Monotone fun n => ∑ k ∈ range n, p k := (sum_mono_set_of_nonneg hp).comp range_mono
  have E (u : Set.Ico (0:ℝ) 1) : ∃ n, (u:ℝ) < ∑ k ∈ range (n + 1), p k :=
    (((Filter.tendsto_add_atTop_iff_nat 1).2 H.tendsto_sum_nat).eventually_const_lt u.2.2).exists
  have K u n : Nat.find (E u) = n ↔ ∑ k ∈ range n, p k ≤ u ∧ (u:ℝ) < ∑ k ∈ range (n + 1), p k := by
    rw [Nat.find_eq_iff, and_comm]
    refine and_congr_left fun _ => ⟨fun h => ?_, fun h m hm => not_lt.2 ((M hm).trans h)⟩
    cases n
    · simpa using u.2.1
    · exact not_lt.1 (h _ (Nat.lt_succ_self _))
  refine (fun F => ⟨fun u => Nat.find (E u), fun n => PowerSeries.coeff_mk _ _, fun u => ⟨Nat.find_spec (E u), fun _ => Nat.find_min (E u)⟩, F, fun n => by rw [F n, Real.volume_Ico, sum_range_succ]; simp⟩) fun n => ?_
  ext x
  simp [K]
  exact fun h h' => ⟨(M n.zero_le).trans h, h'.trans_le (sum_le_hasSum _ (fun i _ => hp i) H)⟩
