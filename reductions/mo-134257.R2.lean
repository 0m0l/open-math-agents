import OMAStatements.S_mo_134257

/-!
Credit: @bigdegenenergy.

The prime 13 separates the two sets at index 3 when the first base is 3,
its exponent is not divisible by 3, and the second base is a fourth root of
unity modulo 13. The order of 3 modulo 13 is 3 and survives exponentiation
by an exponent coprime to 3. Every power of the second base has order
dividing 4, so it cannot have order 3.

On the complement, it suffices to treat inputs for which the index-3 sets
already agree and to find a mismatch at an index from 4 through 10.
-/

namespace OMA.R_mo_134257_R2

open OMA.S_mo_134257 (ppd)

/-- The fixed prime 13 witnesses a mismatch in this congruence case. -/
def H1 : Prop :=
  ∀ r α β : ℕ, 0 < r → ¬ 3 ∣ α → (r ^ 4 ≡ 1 [MOD 13]) →
    13 ∈ ppd (3 ^ α) 3 ∧ 13 ∉ ppd (r ^ β) 3

/-- Outside the congruence case, if index 3 agrees, a later index must differ. -/
def H2 : Prop :=
  ∀ p r α β : ℕ, p.Prime → r.Prime → Odd p → Odd r → 0 < α → 0 < β →
    p ∣ r ^ β - 1 → r ∣ p ^ α - 1 →
    (p ≠ 3 ∨ 3 ∣ α ∨ ¬ (r ^ 4 ≡ 1 [MOD 13])) →
    ppd (p ^ α) 3 = ppd (r ^ β) 3 →
    ∃ m : ℕ, 4 ≤ m ∧ m ≤ 10 ∧ ppd (p ^ α) m ≠ ppd (r ^ β) m

lemma mem_ppd_iff_order {s q n : ℕ} (hq : 0 < q) (hn : 0 < n) :
    s ∈ ppd q n ↔ s.Prime ∧ orderOf (q : ZMod s) = n := by
  have hd (i : ℕ) : s ∣ q ^ i - 1 ↔ (q : ZMod s) ^ i = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hq),
      Nat.cast_one, Nat.cast_pow, sub_eq_zero]
  change (_ ∧ _ ∧ _) ↔ _
  simp only [hd, orderOf_eq_iff hn]
  tauto

private theorem prove_H1 : H1 := by
  intro r α β hr hα hrmod
  have hprime : (3 : ℕ).Prime := by decide
  have hpow : (3 : ZMod 13) ^ 3 = 1 := by decide
  have hord : orderOf (3 : ZMod 13) = 3 := by
    rcases hprime.eq_one_or_self_of_dvd _ (orderOf_dvd_iff_pow_eq_one.mpr hpow) with h | h
    · exact ((by decide : (3 : ZMod 13) ≠ 1) (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have hcop : (orderOf (3 : ZMod 13)).Coprime α := by
    rw [hord]
    exact hprime.coprime_iff_not_dvd.mpr hα
  have hr4 : (r : ZMod 13) ^ 4 = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff (r ^ 4) 1 13).mpr hrmod
  have hβ4 : ((r : ZMod 13) ^ β) ^ 4 = 1 := by
    rw [← pow_mul, Nat.mul_comm β 4, pow_mul, hr4, one_pow]
  constructor
  · apply (mem_ppd_iff_order (by positivity) (by decide)).mpr
    refine ⟨by decide, ?_⟩
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcop.orderOf_pow.trans hord
  · intro h
    have horder := ((mem_ppd_iff_order (pow_pos hr β) (by decide)).mp h).2
    rw [Nat.cast_pow] at horder
    have hdiv := orderOf_dvd_iff_pow_eq_one.mpr hβ4
    rw [horder] at hdiv
    exact (by decide : ¬ (3 : ℕ) ∣ 4) hdiv

theorem main : H1 → H2 → type_of% @OMA.S_mo_134257.main := by
  intro special remaining p r α β hp hr hop hor ha hb hpr hrp heq
  have heq3 := heq 3 (by decide) (by decide)
  by_cases h : p = 3 ∧ (¬ 3 ∣ α) ∧ (r ^ 4 ≡ 1 [MOD 13])
  · obtain ⟨rfl, hα, hrmod⟩ := h
    obtain ⟨hin, hout⟩ := special r α β hr.pos hα hrmod
    exact hout (heq3 ▸ hin)
  · have hc : p ≠ 3 ∨ 3 ∣ α ∨ ¬ (r ^ 4 ≡ 1 [MOD 13]) := by
      by_contra! hall
      exact h hall
    obtain ⟨m, hm4, hm10, hne⟩ := remaining p r α β hp hr hop hor ha hb hpr hrp hc heq3
    exact hne (heq m (by omega) hm10)

end OMA.R_mo_134257_R2
