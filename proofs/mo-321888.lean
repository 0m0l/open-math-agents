import OMAStatements.S_mo_321888

/-!
Source: https://mathoverflow.net/questions/321888
Credit: @Kay0k1

Unit coalgebra over a field: compute the ordinary unnormalized Hochschild chain model of its dual algebra in scalar tensor coordinates. Alternating face sums give exactness in every positive degree. No dg comparison theorem.
-/

open OMA.S_mo_321888

theorem OMA.solution : type_of% @OMA.S_mo_321888.main := by
  intro K inst b
  have pair (m : ℕ) (x : K) : b (2*m) x = x ∧ b (2*m+1) x = 0 := by
    induction m with
    | zero => simp [b, Finset.sum_range_succ]
    | succ m ih =>
      have h := ih.2
      unfold b at h ⊢
      rw [show 2*(m+1) = 2*m+1+1 by omega]
      rw [Finset.sum_range_succ, h, Finset.sum_range_succ, Finset.sum_range_succ, h]
      simp [pow_succ, pow_mul]
  refine ⟨fun x => (pair 0 x).2, ?_⟩
  intro n _ x
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [show n = 2*m by omega, (pair m x).1]
    exact ⟨fun h => ⟨0, (pair m 0).2.trans h.symm⟩, by rintro ⟨y, hy⟩; exact hy.symm.trans (pair m y).2⟩
  · rw [hm, (pair m x).2]
    exact ⟨fun _ => ⟨x, by rw [show 2*m+1+1 = 2*(m+1) by omega]; exact (pair (m+1) x).1⟩, fun _ => rfl⟩
