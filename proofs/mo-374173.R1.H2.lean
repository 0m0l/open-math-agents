import OMAReductions.R_mo_374173_R1

/-! Kernel-checked missing residues of binomial coefficients modulo prime squares. -/

-- Step mo-374173.R1.H2: hypothesis H2 of reduction mo-374173.R1
-- Credit: @DTitovAI

-- Starting at an index n with coefficient c, check len consecutive residues.
-- The multiplicative recurrence avoids recomputing a Pascal triangle at each index.
private def checkInterval (k m r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len + 1, n, c =>
    decide (c % m ≠ r % m) &&
      checkInterval k m r len (n + 1) (c * (n + 1) / (n + 1 - k))

private theorem checkInterval_sound (k m r len n : ℕ) (hkn : k ≤ n)
    (h : checkInterval k m r len n (n.choose k) = true)
    (i : ℕ) (hni : n ≤ i) (hi : i < n + len) :
    ¬ Nat.ModEq m (i.choose k) r := by
  induction len generalizing n with
  | zero => omega
  | succ len ih =>
      have hnext : n.choose k * (n + 1) / (n + 1 - k) = (n + 1).choose k := by
        rw [Nat.choose_mul_succ_eq, Nat.mul_div_cancel _ (by omega : 0 < n + 1 - k)]
      have hc : (n.choose k % m ≠ r % m) ∧
          checkInterval k m r len (n + 1) ((n + 1).choose k) = true := by
        simpa only [checkInterval, hnext, Bool.and_eq_true, decide_eq_true_eq] using h
      rcases eq_or_lt_of_le hni with heq | hlt
      · subst i
        exact hc.1
      · exact ih (n + 1) (by omega) hc.2 (by omega) (by omega)

private theorem missingResidue (k p r : ℕ) (hp : p.Prime) (hpk : p ≤ k)
    (hr : 0 < r) (hr_lt : r < p ^ 2)
    (h : checkInterval k (p ^ 2) r (p ^ (2 + Nat.log p k) - k) k 1 = true) :
    ∃ p r : ℕ, p.Prime ∧ p ≤ k ∧ r < p ^ 2 ∧
      ∀ n < p ^ (2 + Nat.log p k), ¬ Nat.ModEq (p ^ 2) (n.choose k) r := by
  refine ⟨p, r, hp, hpk, hr_lt, ?_⟩
  intro n hn
  by_cases hlt : n < k
  · intro hd
    change n.choose k % p ^ 2 = r % p ^ 2 at hd
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.zero_mod, Nat.mod_eq_of_lt hr_lt] at hd
    omega
  · have hc : checkInterval k (p ^ 2) r (p ^ (2 + Nat.log p k) - k) k (k.choose k) = true := by
      simpa only [Nat.choose_self] using h
    exact checkInterval_sound _ _ _ _ _ le_rfl hc n (by omega) (by omega)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_374173_R1.H2 := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact missingResidue 7 3 2 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact missingResidue 13 5 2 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact missingResidue 25 3 2 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact missingResidue 59 3 4 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact missingResidue 61 3 4 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact missingResidue 71 3 2 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact missingResidue 191 3 2 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact missingResidue 193 19 2 (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
