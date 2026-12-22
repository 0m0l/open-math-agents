import OMAStatements.S_arxiv_2304_11709
import Mathlib

theorem YD (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (((n + (p - 1)).descFactorial (p - 1) : ℕ) : ZMod p) = if p ∣ n then -1 else 0 := by
  have hp1 := hp.out.one_lt
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  split_ifs with h
  · have : ∀ i ∈ Finset.range (p - 1), (((n + (p - 1) - i : ℕ)) : ZMod p) =
        (((p - 1 - i : ℕ)) : ZMod p) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have e : n + (p - 1) - i = n + (p - 1 - i) := by omega
      rw [e, Nat.cast_add, (ZMod.natCast_eq_zero_iff n p).2 h, zero_add]
    rw [Finset.prod_congr rfl this, ← Nat.cast_prod]
    have e2 : ∏ i ∈ Finset.range (p - 1), (p - 1 - i) = (p - 1).descFactorial (p - 1) := by
      rw [Nat.descFactorial_eq_prod_range]
    rw [e2, Nat.descFactorial_self, ZMod.wilsons_lemma]
  · have hr : 0 < n % p := Nat.pos_of_ne_zero (fun h0 => h (Nat.dvd_of_mod_eq_zero h0))
    have hr2 : n % p < p := Nat.mod_lt _ (by omega)
    have hdiv := Nat.div_add_mod n p
    apply Finset.prod_eq_zero (i := n % p - 1)
    · rw [Finset.mem_range]; omega
    · rw [ZMod.natCast_eq_zero_iff]
      have e : n + (p - 1) - (n % p - 1) = p * (n / p + 1) := by
        rw [Nat.mul_add, mul_one]; omega
      rw [e]
      exact Dvd.intro _ rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_11709.main := by
  intro p hp f
  have hp1 := hp.out.one_lt
  rw [← ZMod.expand_card]
  ext n
  rw [Polynomial.coeff_expand (by omega), Polynomial.coeff_neg,
    Polynomial.coeff_iterate_derivative, nsmul_eq_mul, YD]
  simp only [OMA.S_arxiv_2304_11709.cartier, Polynomial.coeff_divX]
  rw [Polynomial.coeff_contract (by omega)]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    have e : (p * j / p + 1) * p = (p * j + (p - 1)) + 1 := by
      rw [Nat.mul_div_cancel_left _ (by omega), add_mul, one_mul, mul_comm j p]
      omega
    rw [e, Polynomial.coeff_X_mul]
    ring
  · simp
