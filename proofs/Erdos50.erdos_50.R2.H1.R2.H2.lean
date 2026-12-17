import OMAReductions.R_Erdos50_erdos_50_R2_H1_R2
import Mathlib

/-!
# Erdos50.erdos_50.R2.H1.R2.H2

Take `r` the radical of `d` (the product of its prime factors): it is squarefree, divides `d`, has
the same prime factors, and `φ n / n` depends only on the prime factors
(`Nat.totient_mul_prod_primeFactors`).
-/

namespace OMAe50H2

lemma ratio_eq (n : ℕ) (hn : 0 < n) :
    (Nat.totient n : ℝ) / n
      = (∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ)) / ∏ p ∈ n.primeFactors, (p : ℝ) := by
  have h := Nat.totient_mul_prod_primeFactors n
  have hP : (0 : ℝ) < ∏ p ∈ n.primeFactors, (p : ℝ) :=
    Finset.prod_pos fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      exact_mod_cast this
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h' : (Nat.totient n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ)
      = (n : ℝ) * ∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) h
    simpa only [Nat.cast_mul, Nat.cast_prod] using this
  rw [div_eq_div_iff hn'.ne' hP.ne']
  linarith

end OMAe50H2

theorem OMA.solution : OMA.R_Erdos50_erdos_50_R2_H1_R2.H2 := by
  intro d hd
  have hpr : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hr0 : 0 < ∏ p ∈ d.primeFactors, p := Finset.prod_pos fun p hp => (hpr p hp).pos
  refine ⟨∏ p ∈ d.primeFactors, p, ?_, hr0, Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d), ?_⟩
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      fun p hp => (hpr p hp).squarefree
    simp only [Function.onFun, ← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hpr p hp) (hpr q hq)).mpr hpq
  · rw [OMAe50H2.ratio_eq _ hr0, OMAe50H2.ratio_eq _ hd, Nat.primeFactors_prod_primeFactors]
