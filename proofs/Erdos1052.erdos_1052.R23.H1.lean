import OMAReductions.R_Erdos1052_erdos_1052_R23

open Finset
open scoped BigOperators

private lemma dyadic_lte_odd_even (p e : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    (Odd e → 1 + p ∣ 1 + p ^ e ∧ (1 + p ^ e).factorization 2 = (1 + p).factorization 2) ∧
    (Even e → (1 + p ^ e).factorization 2 = 1) := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  constructor
  · rintro ⟨k, rfl⟩
    have hge : 1 + p ∣ 1 + p ^ (2 * k + 1) := by
      have h := Odd.nat_add_dvd_pow_add_pow (x := 1) (y := p) (n := 2 * k + 1) ⟨k, rfl⟩
      simpa using h
    obtain ⟨Q, hQ⟩ := hge
    have hQ_ne0 : Q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hQ; omega
    have hQ_odd : Odd Q := by
      -- Work in ℤ: (1 + p) * Q = 1 + p^(2k+1) = (1 + p) * ∑_{i=0}^{2k} (-p)^i
      have hgeom : (1 + (p : ℤ)) * (∑ i ∈ Finset.range (2 * k + 1), (-(p : ℤ)) ^ i) =
          1 + (p : ℤ) ^ (2 * k + 1) := by
        have h := geom_sum_mul (-(p : ℤ)) (2 * k + 1)
        have hpow : (-(p : ℤ)) ^ (2 * k + 1) = -((p : ℤ) ^ (2 * k + 1)) := by
          rw [Odd.neg_pow ⟨k, rfl⟩]
        rw [hpow] at h
        linarith
      have hQZ : (Q : ℤ) = ∑ i ∈ Finset.range (2 * k + 1), (-(p : ℤ)) ^ i := by
        have h1 : (1 + (p : ℤ)) * (Q : ℤ) = 1 + (p : ℤ) ^ (2 * k + 1) := by exact_mod_cast hQ.symm
        exact mul_left_cancel₀ (by positivity : (1 + (p : ℤ)) ≠ 0) (h1.trans hgeom.symm)
      have hQ_mod : ((Q : ℤ) : ZMod 2) = 1 := by
        rw [hQZ]
        push_cast
        have hp_mod : (p : ZMod 2) = 1 := by
          obtain ⟨m, rfl⟩ := hp_odd
          push_cast
          have h2 : (2 : ZMod 2) = 0 := by decide
          simp [h2]
        have hneg1 : (-1 : ZMod 2) = 1 := by decide
        have hterm : ∀ i : ℕ, (-(p : ZMod 2)) ^ i = 1 := by
          intro i
          rw [hp_mod, hneg1, one_pow]
        rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        simp [h2]
      by_contra hnot
      have hev : Even Q := Nat.not_odd_iff_even.mp hnot
      obtain ⟨m, rfl⟩ := hev
      have h0 : (((m + m : ℕ) : ℤ) : ZMod 2) = 0 := by
        push_cast
        have h2 : (2 : ZMod 2) = 0 := by decide
        ring_nf
        simp [h2]
      rw [h0] at hQ_mod
      exact absurd hQ_mod (by decide)
    have hQ_fact2 : Q.factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro h2Q
      exact (Nat.not_even_iff_odd.mpr hQ_odd) (even_iff_two_dvd.mpr h2Q)
    refine ⟨⟨Q, hQ⟩, ?_⟩
    rw [hQ, Nat.factorization_mul (by omega) hQ_ne0, Finsupp.add_apply, hQ_fact2, add_zero]
  · rintro ⟨k, hk⟩
    have he2 : e = 2 * k := by omega
    rw [he2]
    have hp_sq_mod4 : p ^ 2 % 4 = 1 := by
      obtain ⟨m, rfl⟩ := hp_odd
      have h1 : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
      rw [h1]
      omega
    have hpow_mod4 : (p ^ (2 * k)) % 4 = 1 := by
      rw [pow_mul, Nat.pow_mod, hp_sq_mod4, one_pow]
      decide
    have hmod4 : (1 + p ^ (2 * k)) % 4 = 2 := by
      rw [Nat.add_mod, hpow_mod4]
    have hdvd2 : 2 ∣ 1 + p ^ (2 * k) := Nat.dvd_of_mod_eq_zero (by omega)
    have hndvd4 : ¬ 4 ∣ 1 + p ^ (2 * k) := by
      intro h4; have := Nat.mod_eq_zero_of_dvd h4; omega
    have hge1 : 1 ≤ (1 + p ^ (2 * k)).factorization 2 := by
      have hpos := Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by positivity) hdvd2
      omega
    have hle1 : (1 + p ^ (2 * k)).factorization 2 ≤ 1 := by
      by_contra hgt
      have h2le : 2 ≤ (1 + p ^ (2 * k)).factorization 2 := by omega
      have h4dvd : 2 ^ 2 ∣ 1 + p ^ (2 * k) :=
        dvd_trans (Nat.pow_dvd_pow 2 h2le) (Nat.ordProj_dvd _ 2)
      exact hndvd4 h4dvd
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R23.H1 := by
  refine ⟨dyadic_lte_odd_even, ?_⟩
  intro n hn hprod hbal
  let S_odd := n.primeFactors.erase 2
  let S_even := S_odd.filter (fun p => Even (n.factorization p))
  let S_oddExp := S_odd.filter (fun p => Odd (n.factorization p))
  constructor
  · have hpart : S_odd = S_even ∪ S_oddExp := by
      ext p
      simp only [S_even, S_oddExp, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        rcases Nat.even_or_odd (n.factorization p) with he | ho
        · exact Or.inl ⟨hp, he⟩
        · exact Or.inr ⟨hp, ho⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj : Disjoint S_even S_oddExp := by
      rw [Finset.disjoint_filter]
      intro p _ he ho
      exact Nat.not_even_iff_odd.mpr ho he
    rw [hbal]
    conv_lhs => rw [show n.primeFactors.erase 2 = S_odd from rfl, hpart]
    rw [Finset.sum_union hdisj]
    congr 1
    · calc ∑ p ∈ S_even, (1 + p ^ n.factorization p).factorization 2
          = ∑ _p ∈ S_even, 1 := by
            apply Finset.sum_congr rfl
            intro p hp
            have hm := Finset.mem_filter.mp hp
            have hodd := Finset.mem_erase.mp hm.1
            have hprime := Nat.prime_of_mem_primeFactors hodd.2
            have hv1 : 1 ≤ n.factorization p := by
              have hpos := Nat.Prime.factorization_pos_of_dvd hprime hn.ne'
                (Nat.dvd_of_mem_primeFactors hodd.2)
              omega
            exact (dyadic_lte_odd_even p (n.factorization p) hprime hodd.1 hv1).2 hm.2
        _ = S_even.card := by simp
    · apply Finset.sum_congr rfl
      intro p hp
      have hm := Finset.mem_filter.mp hp
      have hodd := Finset.mem_erase.mp hm.1
      have hprime := Nat.prime_of_mem_primeFactors hodd.2
      have hv1 : 1 ≤ n.factorization p := by
        have hpos := Nat.Prime.factorization_pos_of_dvd hprime hn.ne'
          (Nat.dvd_of_mem_primeFactors hodd.2)
        omega
      exact ((dyadic_lte_odd_even p (n.factorization p) hprime hodd.1 hv1).1 hm.2).2
  · intro p hp
    have hm := Finset.mem_filter.mp hp
    have hodd := Finset.mem_erase.mp hm.1
    have hprime := Nat.prime_of_mem_primeFactors hodd.2
    have hv1 : 1 ≤ n.factorization p := by
      have hpos := Nat.Prime.factorization_pos_of_dvd hprime hn.ne'
        (Nat.dvd_of_mem_primeFactors hodd.2)
      omega
    have hdvd1 : 1 + p ∣ 1 + p ^ n.factorization p :=
      ((dyadic_lte_odd_even p (n.factorization p) hprime hodd.1 hv1).1 hm.2).1
    have hdvd2 : 1 + p ^ n.factorization p ∣ 2 * n := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem _ hodd.2
    exact dvd_trans hdvd1 hdvd2
