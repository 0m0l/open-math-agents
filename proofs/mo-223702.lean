import OMAStatements.S_mo_223702

-- Credit: @pankajarm

open OMA.S_mo_223702

namespace OMA.P_mo_223702

theorem newton_zero {R : Type*} [CommRing R] (p s : ℕ → R)
    (h : ∀ k : ℕ, 1 ≤ k →
      s k + (∑ j ∈ Finset.Ico 1 k, (-1 : R) ^ j * p j * s (k - j)) +
        (-1 : R) ^ k * (k : R) * p k = 0)
    (hp : ∀ k : ℕ, 1 ≤ k → p k = 0) (k : ℕ) (hk : 1 ≤ k) : s k = 0 := by
  have hs : (∑ j ∈ Finset.Ico 1 k, (-1 : R) ^ j * p j * s (k - j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hp j (Finset.mem_Ico.mp hj).1, mul_zero, zero_mul]
  simpa [hs, hp k hk] using h k hk

end OMA.P_mo_223702

theorem OMA.solution : type_of% @OMA.S_mo_223702.main := by
  constructor
  · intro R _ _ p s h hp
    exact OMA.P_mo_223702.newton_zero p s h hp
  · intro A _ R _ _ ph hinj hzero a p h0 h hp
    have hph : ph (toRat a) = ph (toRat (0 : A)) := by
      rw [hzero]
      funext k
      cases k with
      | zero => exact h0
      | succ k =>
        exact OMA.P_mo_223702.newton_zero p (ph (toRat a)) h hp _ (Nat.succ_pos k)
    have hq := hinj hph
    change Quotient.mk (ratSetoid A) (a, 1) =
      Quotient.mk (ratSetoid A) ((0 : A), 1) at hq
    have hr := Quotient.exact hq
    change ∃ r : ℕ+, (r.1 * 1) • a = (r.1 * 1) • (0 : A) at hr
    obtain ⟨r, hr⟩ := hr
    exact ⟨r.1, r.2, by simpa using hr⟩
