import OMAReductions.R_oeis_a067730_R1_H2_R2

-- Step oeis-a067730.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a067730.R1.H2.R2
-- Credit: @vavo

open ArithmeticFunction Finset OMA.R_oeis_a067730_R1_H2_R2

private lemma smallSum {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 < sigma 1 (p^k) ∧ sigma 1 (p^k) < 2*p^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [power_step hp, pow_succ']
    have := Nat.mul_le_mul_left p (show sigma 1 (p^k) + 1 ≤ 2*p^k from ih.2)
    constructor
    · omega
    · nlinarith [hp.two_le]

theorem OMA.solution : OMA.R_oeis_a067730_R1_H2_R2.H1 := by
  intro m K hcard
  by_contra! bad
  have hm : m ≠ 0 := by rintro rfl; simp at hcard
  let S := sigma 1
  let T := S m - K*m
  -- Each deletion leaves exactly the same excess from the complementary factor.
  have eq (p : ℕ) (hp : p ∈ m.primeFactors) :
      S m = S (p^m.factorization p) * T ∧ S m = K*m + T ∧
      p.Coprime (S (p^m.factorization p)) ∧ 1 < S (p^m.factorization p) := by
    have h := Nat.prime_of_mem_primeFactors hp
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero
      (h.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)).ne'
    let d := ordCompl[p] m
    have hc : p.Coprime d := Nat.coprime_ordCompl h hm
    have hd : p^(k+1)*d = m := by rw [← Nat.succ_eq_add_one, ← hk]; exact Nat.ordProj_mul_ordCompl_eq_self m p
    have hdiv : m/p = p^k*d := by
      apply Nat.div_eq_of_eq_mul_left h.pos
      rw [← hd, pow_succ]; ring
    have hs : S m = S (p^(k+1))*S d := by
      conv_lhs => rw [← hd]
      exact isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _)
    have hdel := bad p hp
    rw [hdiv, isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left k)] at hdel
    have step : S (p^(k+1)) = p * S (p^k) + 1 := power_step h _
    have rel : S m = K*m + S d := by
      rw [hs, step, ← hd, pow_succ]
      change S (p^k) * S d = _ at hdel
      linear_combination p * hdel
    have ht : T = S d := by unfold T; omega
    rw [hk,ht]
    refine ⟨hs,rel,?_,?_⟩
    · rw [step, Nat.coprime_mul_left_add_right]
      simp
    · rw [step]
      have hpos : 0 < S (p^k) := (smallSum h k).1
      exact Nat.lt_add_of_pos_left (Nat.mul_pos h.pos hpos)
  obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp hcard
  have hpos : 0 < S m := sigma_pos _ _ hm
  have ht : 0 < T := Nat.pos_of_ne_zero fun hz => by
    have h := (eq p hp).1
    rw [hz,mul_zero] at h
    exact hpos.ne' h
  have hc : m.Coprime (S m) := by
    apply Nat.coprime_of_dvd
    intro r hr hd
    have hrm := Nat.mem_primeFactors.mpr ⟨hr,hd,hm⟩
    have hprod : S m = ∏ i ∈ m.primeFactors, S (i^m.factorization i) := by
      rw [IsMultiplicative.multiplicative_factorization S isMultiplicative_sigma hm, Finsupp.prod,
        Nat.support_factorization]
    rw [hprod]
    apply hr.coprime_iff_not_dvd.mp
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    rw [Nat.eq_of_mul_eq_mul_right ht ((eq i hi).1.symm.trans (eq r hrm).1)]
    exact (eq r hrm).2.2.1
  have hct : m.Coprime T := hc.coprime_dvd_right ⟨S (p^m.factorization p), by
    rw [mul_comm]; exact (eq p hp).1⟩
  have he := eq p hp
  let L := S (p^m.factorization p)
  have hl : 1 < L := he.2.2.2
  have hmul : (L-1)*T = K*m := by
    rw [Nat.sub_mul,one_mul]
    change S (p^m.factorization p)*T - T = _
    rw [← he.1,he.2.1]; omega
  have hle := Nat.le_of_dvd (show 0 < L-1 by omega)
    (hct.dvd_of_dvd_mul_right (show m ∣ (L-1)*T by rw [hmul]; exact dvd_mul_left m K))
  have hd : q ∣ ordCompl[p] m := by
    have h : q ∣ p^m.factorization p * ordCompl[p] m := by
      rw [Nat.ordProj_mul_ordCompl_eq_self]; exact Nat.dvd_of_mem_primeFactors hq
    have hq' := Nat.prime_of_mem_primeFactors hq
    exact (hq'.dvd_mul.mp h).resolve_left fun e =>
      hpq ((Nat.prime_dvd_prime_iff_eq hq' (Nat.prime_of_mem_primeFactors hp)).mp
        (hq'.dvd_of_dvd_pow e)).symm
  have hb := (Nat.prime_of_mem_primeFactors hq).two_le.trans
    (Nat.le_of_dvd (Nat.ordCompl_pos p hm) hd)
  have hbound := Nat.mul_le_mul_left (p^m.factorization p) hb
  rw [Nat.ordProj_mul_ordCompl_eq_self, mul_comm] at hbound
  exact (not_lt_of_ge (show m ≤ L by omega))
    ((smallSum (Nat.prime_of_mem_primeFactors hp) _).2.trans_le hbound)
