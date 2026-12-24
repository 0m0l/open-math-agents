import OMAStatements.S_mo_288740
import Mathlib

namespace OMA_H_S
open OMA.S_mo_288740 ArithmeticFunction

lemma prod_form (N : ℕ) (hN : Squarefree N) (lam : ArithmeticFunction ℂ) (h : lam.IsMultiplicative) :
    maassRootNum N (lam N) = ∏ p ∈ N.primeFactors, (-(Real.sqrt p : ℂ) * lam p) := by
  unfold maassRootNum
  have hp : ∏ p ∈ N.primeFactors, p = N := Nat.prod_primeFactors_of_squarefree hN
  have h1 : (Real.sqrt N : ℂ) = ∏ p ∈ N.primeFactors, (Real.sqrt p : ℂ) := by
    rw [← Complex.ofReal_prod]
    congr 1
    conv_lhs => rw [← hp]
    rw [Nat.cast_prod]
    simp only [Real.sqrt_eq_rpow]
    rw [Real.finset_prod_rpow]
    intro i _; positivity
  have h2 : lam N = ∏ p ∈ N.primeFactors, lam p := by
    conv_lhs => rw [← hp]
    exact h.map_prod_of_subset_primeFactors N _ subset_rfl
  have h3 : (moebius N : ℂ) = ∏ p ∈ N.primeFactors, (-1 : ℂ) := by
    have : moebius N = ∏ p ∈ N.primeFactors, moebius p := by
      conv_lhs => rw [← hp]
      exact isMultiplicative_moebius.map_prod_of_subset_primeFactors N _ subset_rfl
    rw [this, Int.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp'
    rw [moebius_apply_prime (Nat.prime_of_mem_primeFactors hp')]
    simp
  rw [h1, h2, h3, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _; ring

lemma pm_prod (s : Finset ℕ) (f : ℕ → ℂ) (h : ∀ p ∈ s, f p = 1 ∨ f p = -1) :
    ∏ p ∈ s, f p = 1 ∨ ∏ p ∈ s, f p = -1 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases h a (Finset.mem_insert_self _ _) with h1 | h1 <;>
    rcases ih (fun p hp => h p (Finset.mem_insert_of_mem hp)) with h2 | h2 <;>
    simp [h1, h2]

lemma rel (k N : ℕ) (lam : ℂ) : rootNum k N lam = Complex.I ^ k * maassRootNum N lam := by
  unfold rootNum maassRootNum; ring

lemma nsq (N : ℕ) (lam : ℂ) (h : ¬ Squarefree N) : maassRootNum N lam = 0 := by
  unfold maassRootNum
  rw [moebius_eq_zero_of_not_squarefree h]; simp

lemma sqrt_ne (N : ℕ) (h : 1 ≤ N) : (Real.sqrt N : ℂ) ≠ 0 := by
  have : (0:ℝ) < N := by exact_mod_cast h
  exact_mod_cast (Real.sqrt_pos.2 this).ne'

lemma al (N : ℕ) (eta : ℂ) (h : 1 ≤ N) :
    maassRootNum N (eta / (Real.sqrt N : ℂ)) = (moebius N : ℂ) * eta := by
  unfold maassRootNum
  have := sqrt_ne N h
  field_simp

end OMA_H_S

open OMA.S_mo_288740 ArithmeticFunction OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_288740.main := by
  have I2 : ∀ m : ℕ, Complex.I ^ (2*m) = (-1:ℂ)^m := fun m => by rw [pow_mul, Complex.I_sq]
  have I4 : ∀ m : ℕ, Complex.I ^ (4*m) = 1 := fun m => by rw [pow_mul, Complex.I_pow_four, one_pow]
  refine ⟨rel, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m N lam; rw [rel, I2]
  · intro m N lam; rw [rel, I4, one_mul]
  · intro N k lam hN hm hp
    have e := prod_form N hN lam hm
    have pm : maassRootNum N (lam N) = 1 ∨ maassRootNum N (lam N) = -1 := by
      rw [e]
      apply pm_prod
      intro p hp'
      rcases hp p hp' with h | h
      · right; rw [neg_mul, h]
      · left; rw [neg_mul, h, neg_neg]
    refine ⟨by rw [rel, e], ?_, pm, ?_⟩
    · rw [rel, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      rcases pm with h | h <;> simp [h]
    · rintro ⟨m, rfl⟩
      rw [rel, ← two_mul, I2]
      rcases neg_one_pow_eq_or ℂ m with h1 | h1 <;>
      rcases pm with h | h <;> simp [h, h1]
  · intro M N lam hc hm
    unfold maassRootNum
    rw [isMultiplicative_moebius.map_mul_of_coprime hc, hm.map_mul_of_coprime hc,
      Nat.cast_mul M N, Real.sqrt_mul (Nat.cast_nonneg _)]
    push_cast; ring
  · intro k N eta lam hN _ hl
    subst hl
    refine ⟨al N eta hN, ?_⟩
    rw [rel, al N eta hN, mul_assoc]
  · intro k N lam h
    have h0 := nsq N lam h
    have h1 : rootNum k N lam = 0 := by rw [rel, h0, mul_zero]
    refine ⟨h1, h0, ?_, ?_⟩ <;> rw [h1] <;> norm_num
  · intro p N lam hp hN hd hl
    have hs : ¬ Squarefree N := fun h => by
      have := h p (by rwa [← sq])
      exact hp.ne_one (Nat.isUnit_iff.1 this)
    refine ⟨hs, nsq _ _ hs, ?_⟩
    apply Finset.prod_eq_zero (i := p)
    · exact Nat.mem_primeFactors.2 ⟨hp, dvd_trans (dvd_pow_self p two_ne_zero) hd, by omega⟩
    · rw [hl, mul_zero]
  · intro k
    simp [rootNum, maassRootNum]
  · have s2 : Squarefree 2 := Nat.prime_two.squarefree
    have m2 : moebius 2 = -1 := moebius_apply_prime Nat.prime_two
    have m6 : moebius 6 = 1 := by
      have := isMultiplicative_moebius.map_mul_of_coprime (show Nat.Coprime 2 3 by norm_num)
      rw [moebius_apply_prime Nat.prime_two, moebius_apply_prime Nat.prime_three] at this
      simpa using this
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rel]
      have := al 2 1 (by norm_num)
      norm_num only [Nat.cast_ofNat] at this
      rw [this, m2]; simp [Complex.I_sq]
    · have := al 2 1 (by norm_num)
      norm_num only [Nat.cast_ofNat] at this
      rw [this, m2]; simp
    · have := al 6 1 (by norm_num)
      norm_num only [Nat.cast_ofNat] at this
      rw [this, m6]; simp
    · intro k lam
      have : ¬ Squarefree 4 := fun h => by
        have := h 2 (by norm_num)
        simp at this
      rw [rel, nsq 4 lam this, mul_zero]
