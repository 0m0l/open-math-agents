import OMAReductions.R_mo_120027_R1

-- Credit: @pmcao
open OMA.S_mo_120027 Finset

private lemma upper {n m d : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    (hf : FeasibleOutdegree n m d) : d ≤ n / 2 := by
  classical
  obtain ⟨adj, _, hclosed, hdeg⟩ := hf
  by_contra! h
  let ins (v : Fin n) := univ.filter fun u => adj u v
  have total : (∑ v, outdegree adj v) = ∑ v, (ins v).card := by
    simp only [outdegree, ins, card_filter]
    rw [sum_comm]
  obtain ⟨v, -, hv⟩ := exists_le_of_sum_le ⟨⟨0, hn⟩, mem_univ _⟩
    (total ▸ sum_le_sum fun v _ => hdeg v : (∑ _ : Fin n, d) ≤ ∑ v, (ins v).card)
  have two (u : Fin n) : Walk adj u v 2 := by
    have := hdeg u; unfold outdegree at this
    obtain ⟨w, hw⟩ := inter_nonempty_of_card_lt_card_add_card
      (subset_univ (univ.filter (adj u))) (subset_univ (ins v)) (by simp; omega)
    exact .step (mem_filter.mp (mem_inter.mp hw).1).2
      (.step (mem_filter.mp (mem_inter.mp hw).2).2 (.nil v))
  have paths (k : ℕ) (u : Fin n) : Walk adj u v (2+k) := by
    induction k generalizing u with
    | zero => exact two u
    | succ k ih =>
      cases two u with
      | step he _ => exact .step he (ih _)
  exact hclosed v (by simpa [Nat.add_sub_of_le hm] using paths (m-2) v)

theorem OMA.solution : OMA.R_mo_120027_R1.H1 := by
  classical
  intro n m d hn hm hf
  by_cases hone : m = 1
  · subst m
    obtain ⟨a, hloop, _, hd⟩ := hf
    let v : Fin n := ⟨0, hn⟩
    have ht := (card_lt_iff_ne_univ (univ.filter (a v))).2 (by
      intro h
      exact hloop v (mem_filter.mp (h.symm ▸ mem_univ v)).2)
    simpa [outdegree] using (hd v).trans_lt ht
  · have hb := upper hn (by omega : 2 ≤ m) hf
    by_cases hd : d = 0
    · subst d
      simpa using Nat.mul_pos hm hn
    · calc
        d * (2*m-1) < d * (2*m) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pos_of_ne_zero hd)
        _ = m * (2*d) := by ring
        _ ≤ m * n := Nat.mul_le_mul_left _ (by omega)
