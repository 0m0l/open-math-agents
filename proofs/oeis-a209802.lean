import OMAStatements.S_oeis_a209802

/-! A209802, following the prime-square counting argument of first proof #43227.
We prove the stronger uniform estimate n ≤ 11 a(n). The reciprocal squares
of primes below 400 are summed exactly. The remaining terms are bounded by
the telescoping differences 1/(p-1) - 1/p. -/

namespace PrimeSquareBound
open Finset ArithmeticFunction OMA.S_oeis_a209802

private def weight (p : ℕ) : ℚ := if p.Prime then 1 / (p : ℚ)^2 else 0

private lemma weight_nonneg (p : ℕ) : 0 ≤ weight p := by
  unfold weight
  split <;> positivity

set_option maxRecDepth 6000 in
private lemma base : (∑ p ∈ range 400, weight p) + 1/399 ≤ 5/11 := by
  decide +kernel

private lemma tail (n : ℕ) (hn : 400 ≤ n) :
    (∑ p ∈ range n, weight p) + 1/((n : ℚ)-1) ≤ 5/11 := by
  induction n, hn using Nat.le_induction with
  | base =>
    change _ + 1 / ((400 : ℚ) - 1) ≤ _
    rw [show (400 : ℚ) - 1 = 399 by norm_num]
    exact base
  | succ n hn ih =>
    have h : 1 < (n : ℚ) := by exact_mod_cast (by omega : 1 < n)
    have hb : weight n ≤ 1 / ((n : ℚ)-1) - 1/n := by
      have hpos : 0 < (n : ℚ)-1 := by linarith
      unfold weight
      split <;> field_simp <;> nlinarith
    rw [sum_range_succ]
    push_cast
    rw [add_sub_cancel_right]
    linarith

private lemma weightBound (n : ℕ) : ∑ p ∈ range n, weight p ≤ 5/11 := by
  let m := max n 400
  have h := tail m (le_max_right ..)
  have ht : 0 ≤ 1/((m : ℚ)-1) := by
    have : (400 : ℚ) ≤ m := by exact_mod_cast (le_max_right n 400)
    exact div_nonneg (by norm_num) (by linarith)
  exact (sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left n 400))
    (fun p _ _ => weight_nonneg p)).trans (by linarith)

private def hit (p k : ℕ) : ℚ := if p.Prime ∧ p^2 ∣ k then 1 else 0

private lemma hit_nonneg (p k : ℕ) : 0 ≤ hit p k := by
  unfold hit
  split <;> norm_num

private lemma cost (n p : ℕ) :
    ∑ k ∈ Ioc 0 n, hit p k ≤ (n : ℚ) * weight p := by
  by_cases hp : p.Prime
  · have hc : (∑ k ∈ Ioc 0 n, hit p k) = ((n / p^2 : ℕ) : ℚ) := by
      simp [hit,hp,Nat.Ioc_filter_dvd_card_eq_div]
    rw [hc,weight,if_pos hp,mul_one_div,le_div_iff₀ (by exact_mod_cast pow_pos hp.pos 2)]
    exact_mod_cast Nat.div_mul_le_self n (p^2)
  · simp [hit,weight,hp]

private lemma term {n k : ℕ} (hk : k ∈ Ioc 0 n) :
    1 - 2 * (∑ p ∈ range (n+1), hit p k) ≤ (expMoebius k : ℚ) := by
  by_cases h : Squarefree k
  · have he : expMoebius k = 1 := by
      rw [expMoebius, Finsupp.prod]
      apply Finset.prod_eq_one
      intro p hp
      have := (Nat.squarefree_iff_factorization_le_one h.ne_zero).mp h p
      have := Finsupp.mem_support_iff.mp hp
      rw [show k.factorization p = 1 by omega, moebius_apply_one]
    rw [he]
    have := sum_nonneg (s := range (n+1)) (fun p _ => hit_nonneg p k)
    norm_num at *; linarith
  · rw [Nat.squarefree_iff_prime_squarefree] at h
    push Not at h
    obtain ⟨p,hp,hd⟩ := h
    have hpk := Nat.le_of_dvd (mem_Ioc.mp hk).1 hd
    have hp' : p ≤ p*p := by nlinarith [hp.two_le]
    have hm : p ∈ range (n+1) := mem_range.mpr (by have := (mem_Ioc.mp hk).2; omega)
    have hs := single_le_sum (fun q _ => hit_nonneg q k) hm
    rw [show hit p k = 1 by simp [hit,hp,pow_two,hd]] at hs
    have he : |expMoebius k| ≤ 1 := by
      rw [expMoebius,Finsupp.prod,Finset.abs_prod]
      exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => abs_moebius_le_one)
    have hlo : (-1 : ℚ) ≤ expMoebius k := by exact_mod_cast neg_le_of_abs_le he
    linarith

theorem quantitative (n : ℕ) : (n : ℤ) ≤ 11 * a n := by
  have h := sum_le_sum (s := Ioc 0 n) fun k hk => term hk
  rw [sum_sub_distrib, ← mul_sum, sum_comm (s := Ioc 0 n)] at h
  simp only [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.sub_zero, mul_one] at h
  have ha : (a n : ℚ) = ∑ k ∈ Ioc 0 n, (expMoebius k : ℚ) := by
    unfold a; push_cast; rfl
  rw [← ha] at h
  have hc := sum_le_sum (s := range (n+1)) (fun p _ => cost n p)
  rw [← mul_sum] at hc
  have ht := mul_le_mul_of_nonneg_left (weightBound (n+1)) (Nat.cast_nonneg (α := ℚ) n)
  exact_mod_cast (show (n : ℚ) ≤ 11 * (a n : ℚ) by linarith)

end PrimeSquareBound

theorem OMA.solution : type_of% @OMA.S_oeis_a209802.main := by
  intro n hn
  have := PrimeSquareBound.quantitative n
  omega
