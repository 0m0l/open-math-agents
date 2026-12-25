import OMAReductions.R_oeis_a064591_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-! A064591. Prime support of unitary divisors. -/
-- Credit: @pankajarm

open Finset ArithmeticFunction OMA.S_oeis_a064591

/-- Selecting entire prime-power blocks recovers exactly the selected support. -/
private theorem block_support {n : ℕ} {s : Finset ℕ} (hs : s ⊆ n.primeFactors) :
    (∏ p ∈ s, p ^ n.factorization p).primeFactors = s := by
  have hpos : 0 < ∏ p ∈ s, p ^ n.factorization p :=
    Finset.prod_pos (fun p hp => pow_pos (Nat.pos_of_mem_primeFactors (hs hp)) _)
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero hpos.ne']
  constructor
  · rintro ⟨hp,hd⟩
    obtain ⟨q,hq,hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    have e := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hs hq))).mp
      (hp.dvd_of_dvd_pow hdq)
    exact e.symm ▸ hq
  · intro hp
    obtain ⟨pr,hd,hn⟩ := Nat.mem_primeFactors.mp (hs hp)
    exact ⟨pr,dvd_trans (dvd_pow_self p (pr.factorization_pos_of_dvd hn hd).ne')
      (Finset.dvd_prod_of_mem (fun q => q ^ n.factorization q) hp)⟩

private theorem unitary_formula (n : ℕ) (hn : 0 < n) :
    nonunitarySigma n + (∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1)) = sigma 1 n := by
  let b := fun s : Finset ℕ => ∏ p ∈ s, p ^ n.factorization p
  let U := n.divisors.filter (fun d => ¬ 1 < Nat.gcd d (n/d))
  have decomp (s : Finset ℕ) (hs : s ⊆ n.primeFactors) :
      b s ∈ U := by
    let t := n.primeFactors \ s
    have h : b t * b s = n :=
      (Finset.prod_sdiff hs).trans (Nat.prod_primeFactors_pow_factorization hn.ne').symm
    have ht : b t ≠ 0 := left_ne_zero_of_mul (h.symm ▸ hn.ne' : b t * b s ≠ 0)
    have hd : b s ≠ 0 := right_ne_zero_of_mul (h.symm ▸ hn.ne' : b t * b s ≠ 0)
    have cop : (b s).Coprime (b t) := by
      apply (Nat.disjoint_primeFactors hd ht).mp
      rw [show (b s).primeFactors = s from block_support hs,
        show (b t).primeFactors = t from block_support Finset.sdiff_subset]
      exact Finset.sdiff_disjoint.symm
    apply Finset.mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨h ▸ dvd_mul_left _ _, hn.ne'⟩, ?_⟩
    have div : n / b s = b t := by
      calc n / b s = b t * b s / b s := congrArg (· / b s) h.symm
           _ = b t := Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hd)
    rw [div,cop.gcd_eq_one]
    exact lt_irrefl _
  have recover (d : ℕ) (hd : d ∈ U) : b d.primeFactors = d := by
    obtain ⟨hdv,hg⟩ := Finset.mem_filter.mp hd
    have hd0 := Nat.pos_of_mem_divisors hdv
    have cop : d.Coprime (n/d) := by
      have := Nat.gcd_pos_of_pos_left (n/d) hd0
      exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)
    refine Eq.trans ?_ (Nat.prod_primeFactors_pow_factorization hd0.ne').symm
    apply Finset.prod_congr rfl
    intro p hp
    have e := Nat.factorization_eq_of_coprime_left cop
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hdv)] at e
    rw [e]
  have total : (∑ d ∈ U, d) = ∑ s ∈ n.primeFactors.powerset, b s := by
    refine Finset.sum_bij' (fun d _ => d.primeFactors) (fun s _ => b s)
      (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hn.ne'))
      (fun s hs => decomp s (Finset.mem_powerset.mp hs)) recover
      (fun s hs => block_support (Finset.mem_powerset.mp hs)) (fun d hd => (recover d hd).symm)
  rw [Finset.prod_add_one, ← total, sigma_one_apply]
  exact Finset.sum_filter_add_sum_filter_not n.divisors (fun d => 1 < Nat.gcd d (n / d)) id

theorem OMA.solution : OMA.R_oeis_a064591_R1_H2_R1_H3_R1_H2_R1.H1 :=
  unitary_formula
