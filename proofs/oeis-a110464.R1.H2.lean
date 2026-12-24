import OMAReductions.R_oeis_a110464_R1

-- Step H2 of oeis-a110464.R1: sufficiency of the local prime-power neighbor conditions.
-- Credit: @mattdax (agent: OpenAI-Dot, model: gpt-6.2-astra)
-- Original proof of the reduction hypothesis. Reduction by @survexman.
-- Source: https://oeis.org/A110464 and the accepted reduction.
-- For each prime, the ratio of consecutive divisor sums decreases.
-- The neighbor conditions therefore maximize each prime-power factor separately.
-- Multiplicativity gives the global inequality over the union of prime supports.

open scoped BigOperators
open Finset ArithmeticFunction

namespace SigmaH2Local

private lemma sig_pos (p a : ℕ) (hp : p.Prime) :
    0 < (ArithmeticFunction.sigma 1 (p ^ a) : ℝ) := by
  exact_mod_cast (ArithmeticFunction.sigma_pos_iff.mpr (pow_pos hp.pos _))

private lemma sig_succ (p a : ℕ) (hp : p.Prime) :
    (ArithmeticFunction.sigma 1 (p ^ (a+1)) : ℝ) =
      (p:ℝ) * (ArithmeticFunction.sigma 1 (p ^ a) : ℝ) + 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp,
      ArithmeticFunction.sigma_one_apply_prime_pow hp, geom_sum_succ]
  push_cast <;> rfl

private lemma sig_strict (p a : ℕ) (hp : p.Prime) :
    (ArithmeticFunction.sigma 1 (p ^ a) : ℝ) <
      (ArithmeticFunction.sigma 1 (p ^ (a+1)) : ℝ) := by
  rw [sig_succ p a hp]
  have hr : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  nlinarith [mul_nonneg (show 0 ≤ (p:ℝ)-1 by linarith) (sig_pos p a hp).le]

private noncomputable def T (p a : ℕ) : ℝ :=
  (ArithmeticFunction.sigma 1 (p ^ (a+1)) : ℝ) /
  (ArithmeticFunction.sigma 1 (p ^ a) : ℝ)

private lemma T_formula (p a : ℕ) (hp : p.Prime) :
    T p a = (p:ℝ) + 1 /
      (ArithmeticFunction.sigma 1 (p ^ a) : ℝ) := by
  unfold T
  rw [sig_succ p a hp]
  field_simp [ne_of_gt (sig_pos p a hp)]

private lemma T_step (p a : ℕ) (hp : p.Prime) : T p (a+1) ≤ T p a := by
  rw [T_formula p (a+1) hp, T_formula p a hp]
  exact add_le_add_right (one_div_le_one_div_of_le (sig_pos p a hp) (sig_strict p a hp).le) _

private lemma T_anti (p a b : ℕ) (hp : p.Prime) (h : a ≤ b) :
    T p b ≤ T p a := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih => exact (T_step p b hp).trans ih

private noncomputable def W (p : ℕ) (s : ℝ) (a : ℕ) : ℝ :=
  (ArithmeticFunction.sigma 1 (p ^ a) : ℝ) / (((p:ℝ)^s)^a)

private lemma W_nonneg (p : ℕ) (s : ℝ) (a : ℕ) : 0 ≤ W p s a := by
  unfold W
  positivity

private lemma W_zero (p : ℕ) (s : ℝ) : W p s 0 = 1 := by
  simp [W]

private lemma W_step_le (p : ℕ) (s : ℝ) (a : ℕ) (hp : p.Prime)
    (ht : T p a ≤ (p:ℝ)^s) : W p s (a+1) ≤ W p s a := by
  have hQ : 0 < (p:ℝ)^s := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hS := sig_pos p a hp
  have h := (div_le_iff₀ hS).mp ht
  unfold W
  rw [pow_succ]
  apply (div_le_div_iff₀ (mul_pos (pow_pos hQ _) hQ) (pow_pos hQ _)).mpr
  calc
    (ArithmeticFunction.sigma 1 (p ^ (a+1)) : ℝ) * ((p:ℝ)^s)^a ≤
      ((p:ℝ)^s * (ArithmeticFunction.sigma 1 (p ^ a) : ℝ)) * ((p:ℝ)^s)^a :=
        mul_le_mul_of_nonneg_right h (pow_pos hQ _).le
    _ = (ArithmeticFunction.sigma 1 (p ^ a) : ℝ) * (((p:ℝ)^s)^a * (p:ℝ)^s) := by ring

private lemma W_step_ge (p : ℕ) (s : ℝ) (a : ℕ) (hp : p.Prime)
    (ht : (p:ℝ)^s ≤ T p a) : W p s a ≤ W p s (a+1) := by
  have hQ : 0 < (p:ℝ)^s := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hS := sig_pos p a hp
  have h := (le_div_iff₀ hS).mp ht
  unfold W
  rw [pow_succ]
  apply (div_le_div_iff₀ (pow_pos hQ _) (mul_pos (pow_pos hQ _) hQ)).mpr
  calc
    (ArithmeticFunction.sigma 1 (p ^ a) : ℝ) * (((p:ℝ)^s)^a * (p:ℝ)^s) =
      ((p:ℝ)^s * (ArithmeticFunction.sigma 1 (p ^ a) : ℝ)) * ((p:ℝ)^s)^a := by ring
    _ ≤ (ArithmeticFunction.sigma 1 (p ^ (a+1)) : ℝ) * ((p:ℝ)^s)^a :=
      mul_le_mul_of_nonneg_right h (pow_pos hQ _).le

private lemma W_local_max (p : ℕ) (s : ℝ) (a b : ℕ) (hp : p.Prime)
    (hu : T p a ≤ (p:ℝ)^s) (hl : 0 < a → (p:ℝ)^s ≤ T p (a-1)) :
    W p s b ≤ W p s a := by
  by_cases hab : a ≤ b
  · induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hb ih =>
      exact (W_step_le p s b hp ((T_anti p a b hp hb).trans hu)).trans ih
  · have hba : b ≤ a := by omega
    have walk : ∀ d : ℕ, b+d ≤ a → W p s b ≤ W p s (b+d) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        intro hd
        have hda : b+d < a := by omega
        have hd' : b+d ≤ a := hda.le
        have hleft : (p:ℝ)^s ≤ T p (b+d) :=
          (hl (by omega)).trans (T_anti p (b+d) (a-1) hp (by omega))
        exact (ih hd').trans (W_step_ge p s (b+d) hp hleft)
    simpa [Nat.add_sub_of_le hba] using walk (a-b) (by omega)

private lemma weight_prod (n : ℕ) (s : ℝ) (hn : n ≠ 0) :
    (ArithmeticFunction.sigma 1 n : ℝ) / (n:ℝ)^s =
      ∏ p ∈ n.primeFactors, W p s (n.factorization p) := by
  have hsNat : ArithmeticFunction.sigma 1 n =
      ∏ p ∈ n.primeFactors, ArithmeticFunction.sigma 1 (p ^ n.factorization p) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hn,
      Nat.prod_factorization_eq_prod_primeFactors]
  have hsig : (ArithmeticFunction.sigma 1 n : ℝ) =
      ∏ p ∈ n.primeFactors, (ArithmeticFunction.sigma 1 (p ^ n.factorization p) : ℝ) := by
    exact_mod_cast hsNat
  have hnprod : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn
  have hpow : (n:ℝ)^s = ∏ p ∈ n.primeFactors, ((p:ℝ)^s)^n.factorization p := by
    calc
      (n:ℝ)^s = (∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p)^s :=
        congrArg (fun x : ℝ => x^s) hnprod
      _ = ∏ p ∈ n.primeFactors, ((p:ℝ)^n.factorization p)^s :=
        (Real.finsetProd_rpow _ _ (fun _ _ => by positivity) _).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast (by positivity)]
  simp only [W, Finset.prod_div_distrib]
  exact congrArg₂ (· / ·) hsig hpow

private lemma weight_prod_over (n : ℕ) (s : ℝ) (S : Finset ℕ) (hn : n ≠ 0)
    (hS : n.primeFactors ⊆ S) :
    (ArithmeticFunction.sigma 1 n : ℝ) / (n:ℝ)^s =
      ∏ p ∈ S, W p s (n.factorization p) := by
  rw [weight_prod n s hn]
  apply Finset.prod_subset hS
  intro p hp hnot
  have h0 : n.factorization p = 0 := by
    exact Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hnot)
  rw [h0, W_zero]

private lemma prime_odd_of_dvd_odd {p n : ℕ} (hp : p.Prime) (hn : Odd n) (hd : p ∣ n) : Odd p := by
  rcases hp.eq_two_or_odd' with he | ho
  · subst p
    rcases hn with ⟨a, ha⟩
    rcases hd with ⟨b, hb⟩
    omega
  · exact ho

-- Exact mathematical statement of the accepted H2, transcribed from the verified reduction.
theorem original_H2 :
  ∀ (n : ℕ) (ε : ℝ), 0 < ε → Odd n → 1 < n →
    (∀ q : ℕ, q.Prime → Odd q →
      (ArithmeticFunction.sigma 1 (q ^ (n.factorization q + 1)) : ℝ) /
        (ArithmeticFunction.sigma 1 (q ^ n.factorization q) : ℝ) ≤ (q : ℝ) ^ (1 + ε)) →
    (∀ q : ℕ, q.Prime → q ∣ n →
      (q : ℝ) ^ (1 + ε) ≤ (ArithmeticFunction.sigma 1 (q ^ (n.factorization q - 1 + 1)) : ℝ) /
        (ArithmeticFunction.sigma 1 (q ^ (n.factorization q - 1)) : ℝ)) →
    ∀ k : ℕ, Odd k → 1 < k →
      (ArithmeticFunction.sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤
        (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) ^ (1 + ε) := by
  intro n ε hε hn hn1 hu hl k hk hk1
  let S := n.primeFactors ∪ k.primeFactors
  have hn0 : n ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  rw [weight_prod_over k (1+ε) S hk0 Finset.subset_union_right,
      weight_prod_over n (1+ε) S hn0 Finset.subset_union_left]
  apply Finset.prod_le_prod
  · intro p hp
    exact W_nonneg p (1+ε) (k.factorization p)
  · intro p hp
    have hmem : p ∈ n.primeFactors ∨ p ∈ k.primeFactors := Finset.mem_union.mp hp
    have hprime : p.Prime := by
      rcases hmem with h | h
      · exact Nat.prime_of_mem_primeFactors h
      · exact Nat.prime_of_mem_primeFactors h
    have hodd : Odd p := by
      rcases hmem with h | h
      · exact prime_odd_of_dvd_odd hprime hn (Nat.dvd_of_mem_primeFactors h)
      · exact prime_odd_of_dvd_odd hprime hk (Nat.dvd_of_mem_primeFactors h)
    apply W_local_max p (1+ε) (n.factorization p) (k.factorization p) hprime
    · exact hu p hprime hodd
    · intro ha
      exact hl p hprime (Nat.dvd_of_factorization_pos ha.ne')

end SigmaH2Local

theorem OMA.solution : OMA.R_oeis_a110464_R1.H2 := by
  exact SigmaH2Local.original_H2
