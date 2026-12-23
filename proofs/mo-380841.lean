import OMAStatements.S_mo_380841
import Mathlib

-- Problem: mo-380841
-- Upstream: https://mathoverflow.net/questions/380841
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_380841
open OMA.S_mo_380841 Finset Polynomial

lemma bc (n k : ℕ) : binom n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> simp [binom]
  | succ n ih => cases k <;> simp [binom, Nat.choose, ih]

lemma sm (f : ℕ → ℤ) (n : ℕ) : intSum f n = ∑ i ∈ range n, f i := by
  induction n <;> simp_all [intSum, sum_range_succ]

lemma pw (t : ℤ) (n : ℕ) : intPow t n = t ^ n := by
  induction n <;> simp_all [intPow, pow_succ]

lemma signEq (n : ℕ) : altOne n = (-1 : ℤ) ^ n := by
  unfold altOne
  split
  · next h => exact (Even.neg_one_pow (show Even n from ⟨n / 2, by omega⟩)).symm
  · next h => exact (Odd.neg_one_pow (show Odd n from ⟨n / 2, by omega⟩)).symm

lemma entry (d j : ℕ) (hj : j ≤ d) (f : ℕ → ℤ) :
    simplicialH d f (d-j) =
      ∑ i ∈ range (d+1), (-1 : ℤ) ^ (d-i-j) * ((d-i).choose j : ℤ) * f i := by
  simp only [simplicialH, sm, signEq, bc, Nat.sub_sub_self hj]
  refine Eq.trans ?_ (sum_subset (range_mono (show d-j+1 ≤ d+1 by omega))
    (f := fun i => (-1 : ℤ) ^ (d-i-j) * ((d-i).choose j : ℤ) * f i) ?_)
  · apply sum_congr rfl
    intro i _
    rw [show d-j-i = d-i-j by omega]
  · intro i hi hn
    simp only [mem_range] at hi hn
    simp [Nat.choose_eq_zero_of_lt (show d-i < j by omega)]

lemma transform (d : ℕ) (f : ℕ → ℤ) (t : ℤ) :
    (∑ j ∈ range (d+1), simplicialH d f (d-j) * t ^ j) =
    ∑ i ∈ range (d+1), f i * (t-1) ^ (d-i) := by
  calc
    _ = ∑ j ∈ range (d+1), ∑ i ∈ range (d+1),
        (-1 : ℤ) ^ (d-i-j) * ((d-i).choose j : ℤ) * f i * t ^ j := by
      apply sum_congr rfl
      intro j hj
      rw [entry d j (Nat.le_of_lt_succ (mem_range.mp hj)), sum_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
      symm
      refine Eq.trans ?_ (sum_subset (range_mono (show d-i+1 ≤ d+1 by omega)) ?_)
      · apply sum_congr rfl
        intro j _
        ring
      · intro j _ hn
        simp only [mem_range] at hn
        simp [Nat.choose_eq_zero_of_lt (show d-i < j by omega)]

lemma simplex (d k : ℕ) (hk : k ≤ d) :
    simplicialH d (fun i => (binom (d+1) i : ℤ)) k = 1 := by
  let f := fun i => (binom (d+1) i : ℤ)
  have he : (∑ j ∈ range (d+1), C (simplicialH d f (d-j)) * X ^ j) =
      ∑ j ∈ range (d+1), (X : ℤ[X]) ^ j := by
    apply mul_right_cancel₀ (show (X : ℤ[X]) - 1 ≠ 0 by simpa using X_sub_C_ne_zero (1 : ℤ))
    rw [geom_sum_mul]
    apply Polynomial.funext
    intro t
    simp only [eval_mul, eval_finsetSum, eval_C, eval_pow, eval_X, eval_sub, eval_one]
    rw [transform, sum_mul, eq_sub_iff_add_eq]
    conv_rhs => rw [show t = 1 + (t-1) by ring, add_pow, sum_range_succ]
    simp only [one_pow, one_mul, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one]
    congr 1
    apply sum_congr rfl
    intro i hi
    have h : d+1-i = d-i+1 := by have := mem_range.mp hi; omega
    rw [h, pow_succ]
    simp only [f, bc]
    ring
  have hc := congrArg (fun p : ℤ[X] => p.coeff (d-k)) he
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow] at hc
  rw [sum_eq_single_of_mem (d-k) (mem_range.mpr (by omega)),
      sum_eq_single_of_mem (d-k) (mem_range.mpr (by omega))] at hc
  · simpa [Nat.sub_sub_self hk, f] using hc
  all_goals
    intro j _ hj
    simp [Ne.symm hj]

lemma diagonal (k b : ℕ) : IsHodgeTate (diagHodgeProfile k b) := by
  intro p q hpq
  exact if_neg (show ¬ (p = k ∧ q = k) by omega)

end OMA.Aux_mo_380841

open OMA.S_mo_380841 OMA.Aux_mo_380841 Finset

theorem OMA.solution : type_of% @OMA.S_mo_380841.main := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, simplex, ?_, ?_, ?_, ?_, ?_⟩
  · intro k H ht p q
    by_cases h : p = q
    · exact H.pure_weight p q (by omega)
    · exact ht p q h
  · intro n A B ha hb p q h
    simp [hodgeAdd, ha p q h, hb p q h]
  · intro n H ht p q h
    cases p <;> cases q <;> try rfl
    exact ht _ _ (by omega)
  · intro n A B H he ht p q h
    have := (he p q).trans (ht p q h)
    omega
  · intro k b
    exact ⟨diagonal k b, by simp [diagHodgeProfile]⟩
  · intro d f t
    simp only [simplicialHPoly, simplicialFPoly, sm, pw]
    rw [← sum_range_reflect, ← transform]
    apply sum_congr rfl
    intro j hj
    simp [Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hj))]
  · intro k hk
    interval_cases k <;> rfl
  · intro t
    norm_num [intSum, pyramidIH, pw]
    ring
  · intro k hk
    interval_cases k <;> decide
  · intro t
    norm_num [simplicialHPoly, simplicialH, intSum, pyramidIH, pw, altOne, binom, octahedronF]
    ring
  · intro k hk
    refine ⟨?_, diagonal _ _, diagonal _ _⟩
    intro p q
    simp only [diagHodgeProfile]
    split
    · interval_cases k <;> decide
    · rfl
