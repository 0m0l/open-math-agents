import OMAStatements.S_oeis_a140358

-- Problem: A140358: Smallest nonnegative integer k such that n = +-1+-2+...+-k for some choice of +'s and -'s.
-- Upstream: formal-conjectures statements/oeis-a140358.lean:0 (declaration OMA.S_oeis_a140358.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: with T(j) = j(j+1) = 2t(j), m is a signed sum of 1..j iff 2m <= T(j), -T(j) <= 2m and
-- T(j) - 2m is divisible by 4 (induction on j: change the sign of the last term; for the converse
-- take the last sign + when m > 0 and - otherwise). So a(n) is the least j with T(j) >= 2n and
-- T(j) = 2n mod 4; with T(k+1) = T(k)+2k+2, T(k+2) = T(k)+4k+6, T(k+3) = T(k)+6k+12 this least j
-- is the value of the conjecture in each of its five cases.

open OMA.S_oeis_a140358 in
theorem OMA.solution : type_of% @OMA.S_oeis_a140358.main := by
  -- same argument as the merged proof by @agchua: L1 (necessary) and L2 (sufficient) conditions
  -- for a signed sum of 1..j, then minimality of k, k + 1, k + 2 or k + 3
  intro n k hn hlo hhi
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℤ, ∀ j, T j = (j : ℤ) * ((j : ℤ) + 1) := ⟨_, fun _ => rfl⟩
  have hTs : ∀ j : ℕ, T (j + 1) = T j + 2 * (j : ℤ) + 2 := fun j => by
    rw [hT, hT]; push_cast; ring
  have hTg : ∀ j : ℕ, 2 * (j : ℤ) ≤ T j ∧ T j % 2 = 0 := fun j => by
    induction j with
    | zero => simp [hT]
    | succ j ih => have := hTs j; omega
  have L1 : ∀ (m : ℤ) (j : ℕ), IsSignedSum m j →
      2 * m ≤ T j ∧ -T j ≤ 2 * m ∧ (T j - 2 * m) % 4 = 0 := by
    rintro m j ⟨e, he, rfl⟩
    induction j with
    | zero => simp [hT]
    | succ j ih =>
      rw [Finset.sum_range_succ]
      have := hTs j
      rcases he j with h | h <;> rw [h] <;> omega
  have L2 : ∀ (j : ℕ) (m : ℤ), 2 * m ≤ T j → -T j ≤ 2 * m → (T j - 2 * m) % 4 = 0 →
      IsSignedSum m j := by
    intro j
    induction j with
    | zero => exact fun m h1 h2 _ => ⟨fun _ => 1, fun _ => .inl rfl, by simp [hT] at h1 h2 ⊢; omega⟩
    | succ j ih =>
      intro m h1 h2 h3
      have := hTs j
      have := hTg j
      have key : ∀ s : ℤ, (s = 1 ∨ s = -1) → IsSignedSum (m - s * (j + 1)) j →
          IsSignedSum m (j + 1) := by
        rintro s hs ⟨e, he, hsum⟩
        refine ⟨Function.update e j s, fun i => ?_, ?_⟩
        · rw [Function.update_apply]; split_ifs; exacts [hs, he i]
        · rw [Finset.sum_range_succ, Function.update_self, Finset.sum_congr rfl fun i hi => by
            rw [Function.update_of_ne (Finset.mem_range.1 hi).ne], hsum]
          ring
      by_cases hm : 0 < m
      · exact key 1 (.inl rfl) (ih _ (by omega) (by omega) (by omega))
      · exact key (-1) (.inr rfl) (ih _ (by omega) (by omega) (by omega))
  have ht : ∀ j, 2 * (t j : ℤ) = T j := fun j => by
    rw [hT, t]; exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd
  have := ht k
  have := ht (k + 1)
  have := hTs k
  have : T (k + 2) = T (k + 1) + 2 * (k + 1 : ℕ) + 2 := hTs _
  have : T (k + 3) = T (k + 2) + 2 * (k + 2 : ℕ) + 2 := hTs _
  have hTm : StrictMono T := strictMono_nat_of_lt_succ fun j => by have := hTs j; omega
  have hfin : ∀ v, IsSignedSum n v → (∀ j, IsSignedSum n j → v ≤ j) → a n = v :=
    fun v hv h => le_antisymm (Nat.sInf_le hv) (le_csInf ⟨v, hv⟩ h)
  split_ifs <;> refine hfin _ (L2 _ n (by omega) (by omega) (by omega)) fun j hS => ?_ <;>
    obtain ⟨b1, b2, b3⟩ := L1 n j hS <;>
    rcases (show j < k ∨ j = k ∨ j = k + 1 ∨ j = k + 2 ∨ k + 3 ≤ j by omega) with
      h | rfl | rfl | rfl | h
  all_goals first | omega | have := hTm h; omega
