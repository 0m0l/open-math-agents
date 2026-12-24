import OMAReductions.R_oeis_a248142_R1

/- Apéry reflection (Malik and Straub, Lemma 6.2). The unsquared summand satisfies a recurrence
whose coefficient (n-k)(n+k+1) is invariant under n ↦ -1-n. -/

namespace AperyReflection

open OMA.S_oeis_a248142

def term (p n k : ℕ) : ZMod p := n.choose k * (n + k).choose k

lemma step (p n k : ℕ) : term p n (k+1) * (k + 1)^2 = term p n k * (n - k) * (n + k + 1) := by
  by_cases h : k ≤ n
  · have u := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq n k)
    have v := congrArg (Nat.cast : ℕ → ZMod p) (Nat.add_one_mul_choose_eq (n+k) k)
    push_cast [h] at u v
    rw [term, term, ← add_assoc, sq, mul_mul_mul_comm, u, ← v]
    ring
  · simp (disch := omega) [term, Nat.choose_eq_zero_of_lt]

lemma expand (p n : ℕ) (hn : n < p) : (A n : ZMod p) = ∑ k ∈ Finset.range p, term p n k ^ 2 := by
  simp only [A, term, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, mul_pow]
  exact Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => by
    simp_all [Nat.choose_eq_zero_of_lt]

end AperyReflection

theorem OMA.solution : OMA.R_oeis_a248142_R1.H2 := by
  intro p hp j hj
  have := hp.two_le
  have := Fact.mk hp
  rw [AperyReflection.expand p _ (by omega), AperyReflection.expand p j (by omega)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  congr 1
  induction k with
  | zero => simp [AperyReflection.term]
  | succ k ih =>
    apply mul_right_cancel₀ (pow_ne_zero 2 (?_ : (k + 1 : ZMod p) ≠ 0))
    · rw [AperyReflection.step, AperyReflection.step, ih (by omega), Nat.cast_sub hj, Nat.cast_sub hp.one_le, ZMod.natCast_self]
      ring
    · exact_mod_cast (ZMod.natCast_eq_zero_iff _ p).not.2 (Nat.not_dvd_of_pos_of_lt k.succ_pos hk)
