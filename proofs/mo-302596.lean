import OMAStatements.S_mo_302596
import Mathlib
-- Credit: @pankajarm

theorem x214w2_prodfac (n : ℕ) (hn : n ≠ 0) (S : Finset ℕ) (hS : n.primeFactors ⊆ S) :
    ∏ p ∈ S, ((p : ℝ) ^ (n.factorization p)) = (n : ℝ) := by
  have h : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have := Nat.prod_factorization_pow_eq_self hn
    rwa [Finsupp.prod, Nat.support_factorization] at this
  have h2 : ∏ p ∈ S, p ^ n.factorization p = n := by
    rw [← Finset.prod_subset hS]
    · exact h
    · intro p _ hp
      rw [Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization]), pow_zero]
  exact_mod_cast h2

theorem OMA.solution : type_of% @OMA.S_mo_302596.main := by
  intro x hx
  set a := x.num.natAbs with ha
  set b := x.den with hb
  have ha0 : a ≠ 0 := by simp [ha, hx]
  have hb0 : b ≠ 0 := x.den_nz
  have key : ∀ p ∈ a.primeFactors ∪ b.primeFactors,
      (p : ℝ) ^ (-padicValRat p x) = (p : ℝ) ^ (b.factorization p) / (p : ℝ) ^ (a.factorization p) := by
    intro p hp
    have hpp : p.Prime := by
      rcases Finset.mem_union.1 hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    rw [padicValRat, padicValInt, Nat.factorization_def _ hpp, Nat.factorization_def _ hpp]
    rw [zpow_neg, zpow_sub₀ hp0, zpow_natCast, zpow_natCast]
    rw [inv_div]
  rw [Finset.prod_congr rfl key, Finset.prod_div_distrib,
    x214w2_prodfac a ha0 _ Finset.subset_union_left,
    x214w2_prodfac b hb0 _ Finset.subset_union_right]
  have hx' : (x : ℝ) = (x.num : ℝ) / (x.den : ℝ) := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  rw [hx', abs_div, Nat.abs_cast, ← Int.cast_abs, Int.abs_eq_natAbs]
  have : (a : ℝ) ≠ 0 := by exact_mod_cast ha0
  have : (b : ℝ) ≠ 0 := by exact_mod_cast hb0
  simp only [ha, hb] at *
  push_cast
  have e : ((x.num.natAbs : ℕ) : ℝ) = |(x.num : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [e] at *
  field_simp
