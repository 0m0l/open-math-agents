import OMAStatements.S_mo_100903

open OMA.S_mo_100903

theorem OMA.solution : type_of% @OMA.S_mo_100903.main := by
  intro M S μ hpos
  classical
  have hμ : ∑ s : S, μ s = 1 := by simpa [tsum_fintype] using μ.tsum_coe
  have hsum : ∑ p : Fin M → S, ∏ i, μ (p i) = 1 := by
    have h := Finset.prod_univ_sum (fun _ : Fin M => (Finset.univ : Finset S)) (fun _ s => μ s)
    simp only [Fintype.piFinset_univ, hμ, Finset.prod_const_one] at h
    exact h.symm
  have hM (p : Fin M → S) : (M : ℤ) ≤ position p Prod.fst M := by
    simpa [position] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      Int.add_one_le_of_lt (hpos (p i))
  let ex (p : Fin M → S) : ∃ k, (M : ℤ) ≤ position p Prod.fst k := ⟨M, hM p⟩
  let T (p : Fin M → S) := Nat.find (ex p)
  have hT (p) : T p ≤ M ∧ (M : ℤ) ≤ position p Prod.fst (T p) ∧
      ∀ k < T p, position p Prod.fst k < (M : ℤ) :=
    ⟨Nat.find_min' (ex p) (hM p), Nat.find_spec (ex p), fun k hk => not_le.1 (Nat.find_min (ex p) hk)⟩
  refine ⟨PMF.ofFintype _ hsum, T, fun _ => rfl, hT, fun y => ?_⟩
  rw [PMF.map_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (T p)]
  · by_cases hy : position p Prod.snd (T p) = y
    · rw [PMF.ofFintype_apply, if_pos hy.symm, if_pos ⟨(hT p).2.1, (hT p).2.2, hy⟩]
    · rw [PMF.ofFintype_apply, if_neg (Ne.symm hy), if_neg fun h => hy h.2.2]
  · intro b _ hb
    exact if_neg fun h => hb (le_antisymm (not_lt.1 fun hlt => not_lt.2 (hT p).2.1 (h.2.1 _ hlt))
      (Nat.find_min' (ex p) h.1))
  · exact fun h => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le (hT p).1)) h
