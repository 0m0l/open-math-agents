import OMAReductions.R_oeis_a254748_R2

-- Step oeis-a254748.R2.H1: hypothesis H1 of reduction oeis-a254748.R2
-- Credit: @survexman
-- Port: lemmas from reductions/oeis-a254748.R1.lean (not_one, not_even, mersenne_case) and the
-- merged Euclid-Euler proof proofs/oeis-a254748.R1.H2.lean (credit @Jakeybakeypants),
-- combined exactly as in R1.main but using the evenness hypothesis directly.

namespace OMA.P_oeis_a254748_R2_H1_aux

lemma not_one (n : ℕ) (hn : 1 < n) (h2 : (1 + n) ∣ 1 ^ n + 1) : False := by
  have h : 1 + n ≤ 1 ^ n + 1 := Nat.le_of_dvd (by positivity) h2
  simp at h
  omega

lemma two_mul_dvd (n d : ℕ) (hd : Even d) (h1 : (d + n) ∣ d ^ d + n) (h3 : (d + n) ∣ n ^ d + d) :
    (d + n) ∣ 2 * d := by
  have e1 : ((d : ℤ) + n) ∣ (d : ℤ) ^ d + n := by exact_mod_cast h1
  have e3 : ((d : ℤ) + n) ∣ (n : ℤ) ^ d + d := by exact_mod_cast h3
  have e0 : ((n : ℤ) - (-(d : ℤ))) ∣ (n : ℤ) ^ d - (-(d : ℤ)) ^ d := sub_dvd_pow_sub_pow _ _ _
  rw [Even.neg_pow hd] at e0
  have e0' : ((d : ℤ) + n) ∣ (n : ℤ) ^ d - (d : ℤ) ^ d := by
    have : (n : ℤ) - (-(d : ℤ)) = (d : ℤ) + n := by ring
    rwa [this] at e0
  have key : ((d : ℤ) + n) ∣ 2 * (d : ℤ) := by
    have h := dvd_add (dvd_sub (dvd_sub e3 e0') e1) (dvd_refl ((d : ℤ) + n))
    have : (n : ℤ) ^ d + d - ((n : ℤ) ^ d - (d : ℤ) ^ d) - ((d : ℤ) ^ d + n) + ((d : ℤ) + n)
        = 2 * (d : ℤ) := by ring
    rwa [this] at h
  exact_mod_cast key

lemma not_even (n d : ℕ) (hn : 1 < n) (hdn : d ∣ n) (hd0 : 0 < d) (hd : Even d)
    (h1 : (d + n) ∣ d ^ d + n) (h3 : (d + n) ∣ n ^ d + d) : False := by
  have h2d := two_mul_dvd n d hd h1 h3
  have hle : d + n ≤ 2 * d := Nat.le_of_dvd (by omega) h2d
  have hdle : d ≤ n := Nat.le_of_dvd (by omega) hdn
  have hdn' : d = n := by omega
  subst hdn'
  obtain ⟨j, hj⟩ := hd
  have hpow : (d + d) ∣ d ^ d := by
    have hsplit : d ^ d = d * d ^ (d - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h2 : 2 ∣ d ^ (d - 1) := by
      have : 2 ∣ d := ⟨j, by omega⟩
      exact dvd_pow this (by omega)
    obtain ⟨c, hc⟩ := h2
    rw [hsplit, hc]
    exact ⟨c, by ring⟩
  have hdd : (d + d) ∣ d := (Nat.dvd_add_right hpow).mp h1
  have := Nat.le_of_dvd (by omega) hdd
  omega

lemma jac_three (x : ℕ) (hx4 : x % 4 = 0) (hx3 : x % 3 = 1) :
    jacobiSym 3 (x + 1) = -1 := by
  have hrec : jacobiSym ((x + 1 : ℕ) : ℤ) 3 = jacobiSym ((3 : ℕ) : ℤ) (x + 1) :=
    jacobiSym.quadratic_reciprocity_one_mod_four (by omega) (by decide)
  have h3 : jacobiSym ((x + 1 : ℕ) : ℤ) 3 = -1 := by
    rw [jacobiSym.mod_left]
    have h2 : (((x + 1 : ℕ) : ℤ) % ((3 : ℕ) : ℤ)) = 2 := by omega
    rw [h2]
    first | decide | norm_num | rfl
  have h4 : jacobiSym ((3 : ℕ) : ℤ) (x + 1) = -1 := by rw [← hrec]; exact h3
  simpa using h4

lemma mers (x q : ℕ) (hq : q + 1 = 2 * x) (hx4 : x % 4 = 0) (hx3 : x % 3 = 1)
    (c1 : q + x * q ∣ q ^ q + x * q) (c2 : q + x * q ∣ q ^ (x * q) + q) : False := by
  have hM : (x + 1) ∣ q + x * q := ⟨q, by ring⟩
  have z1 : ((q ^ q + x * q : ℕ) : ZMod (x + 1)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hM.trans c1)
  have z2 : ((q ^ (x * q) + q : ℕ) : ZMod (x + 1)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (hM.trans c2)
  have hx : (x : ZMod (x + 1)) = -1 := by
    have h : ((x + 1 : ℕ) : ZMod (x + 1)) = 0 := ZMod.natCast_self _
    push_cast at h
    linear_combination h
  have hqz : (q : ZMod (x + 1)) = -3 := by
    have h : ((q + 1 : ℕ) : ZMod (x + 1)) = ((2 * x : ℕ) : ZMod (x + 1)) := by rw [hq]
    push_cast at h
    linear_combination h + 2 * hx
  push_cast at z1 z2
  rw [hqz, hx] at z1
  rw [hqz] at z2
  have hqodd : Odd q := by rw [Nat.odd_iff]; omega
  have hxeven : Even x := by rw [Nat.even_iff]; omega
  rw [Odd.neg_pow hqodd] at z1
  rw [Even.neg_pow (hxeven.mul_right q)] at z2
  have e1 : (3 : ZMod (x + 1)) ^ q = 3 := by linear_combination -z1
  have e2 : (3 : ZMod (x + 1)) ^ (x * q) = 3 := by linear_combination z2
  have e3 : (3 : ZMod (x + 1)) ^ x = 3 := by
    rw [mul_comm, pow_mul, e1] at e2
    exact e2
  have hmod : ((3 : ℤ) ^ x) % ((x + 1 : ℕ) : ℤ) = 3 % ((x + 1 : ℕ) : ℤ) := by
    apply (ZMod.intCast_eq_intCast_iff' _ _ _).mp
    push_cast
    exact e3
  have hJ : jacobiSym ((3 : ℤ) ^ x) (x + 1) = jacobiSym 3 (x + 1) := by
    rw [jacobiSym.mod_left ((3 : ℤ) ^ x) (x + 1), hmod, ← jacobiSym.mod_left]
  rw [jacobiSym.pow_left, jac_three x hx4 hx3, Even.neg_one_pow hxeven] at hJ
  norm_num at hJ

lemma mersenne_case (p d : ℕ) (hprime : (2 ^ p - 1).Prime) (hd : d ∣ 2 ^ (p - 1) * (2 ^ p - 1))
    (ho : Odd d) (hd1 : 1 < d)
    (c1 : d + 2 ^ (p - 1) * (2 ^ p - 1) ∣ d ^ d + 2 ^ (p - 1) * (2 ^ p - 1))
    (c2 : d + 2 ^ (p - 1) * (2 ^ p - 1) ∣ d ^ (2 ^ (p - 1) * (2 ^ p - 1)) + d) : False := by
  have hc2 : Nat.Coprime d 2 := by
    first
      | exact Nat.coprime_two_right_iff_odd.mpr ho
      | exact ho.coprime_two_right
      | (rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
         rcases ho with ⟨t, rfl⟩
         omega)
  have hc : Nat.Coprime d (2 ^ (p - 1)) := Nat.Coprime.pow_right _ hc2
  have hdq : d ∣ 2 ^ p - 1 := by
    first
      | exact hc.dvd_of_dvd_mul_left hd
      | exact (Nat.Coprime.dvd_mul_left hc).mp hd
      | exact hc.dvd_of_dvd_mul_right hd
  have hdeq : d = 2 ^ p - 1 :=
    ((Nat.Prime.eq_one_or_self_of_dvd hprime d hdq).resolve_left (by omega))
  subst hdeq
  rcases Nat.even_or_odd' p with ⟨j, rfl | rfl⟩
  · -- p = 2 j
    rcases j with _ | _ | j
    · norm_num at hprime
    · norm_num at c1
    · have hdv : 2 ^ (j + 2) - 1 ∣ 2 ^ (2 * (j + 2)) - 1 := by
        have hsq0 : 2 ^ (2 * (j + 2)) = 2 ^ (j + 2) * 2 ^ (j + 2) := by ring
        have hpos0 : 0 < 2 ^ (j + 2) := by positivity
        obtain ⟨c, hc⟩ : ∃ c, 2 ^ (j + 2) = c + 1 := ⟨2 ^ (j + 2) - 1, by omega⟩
        rw [hsq0, hc]
        refine ⟨c + 2, ?_⟩
        have e : (c + 1) * (c + 1) = (c + 1 - 1) * (c + 2) + 1 := by
          simp only [Nat.add_sub_cancel]
          ring
        omega
      have h4 : 4 ≤ 2 ^ (j + 2) := by
        have : 2 ^ 2 ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using this
      have hsq : 2 ^ (2 * (j + 2)) = 2 ^ (j + 2) * 2 ^ (j + 2) := by ring
      rcases Nat.Prime.eq_one_or_self_of_dvd hprime _ hdv with h | h
      · omega
      · rw [hsq] at h
        have hlt : 2 ^ (j + 2) < 2 ^ (j + 2) * 2 ^ (j + 2) := by nlinarith
        obtain ⟨b, hb⟩ : ∃ b, b = 2 ^ (j + 2) * 2 ^ (j + 2) := ⟨_, rfl⟩
        rw [← hb] at h hlt
        omega
  · -- p = 2 j + 1
    rcases j with _ | j
    · norm_num at hprime
    · have hp1 : 2 * (j + 1) + 1 - 1 = 2 * (j + 1) := by omega
      rw [hp1] at c1 c2
      have hpos : 0 < 2 ^ (2 * (j + 1)) := by positivity
      have hpow : 2 ^ (2 * (j + 1) + 1) = 2 * 2 ^ (2 * (j + 1)) := by ring
      have hx4 : 2 ^ (2 * (j + 1)) % 4 = 0 := by
        have : 2 ^ (2 * (j + 1)) = 4 * 2 ^ (2 * j) := by ring
        rw [this]
        exact Nat.mul_mod_right 4 _
      have hx3 : 2 ^ (2 * (j + 1)) % 3 = 1 := by
        rw [pow_mul, Nat.pow_mod]
        norm_num
      exact mers (2 ^ (2 * (j + 1))) (2 ^ (2 * (j + 1) + 1) - 1) (by omega) hx4 hx3 c1 c2

end OMA.P_oeis_a254748_R2_H1_aux

namespace OMA.P_oeis_a254748_R2_H1_ee

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private lemma sigma_one_two_pow (k : ℕ) : σ 1 (2 ^ k) = 2 ^ (k + 1) - 1 := by
  rw [sigma_apply, Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, pow_one]
  have hgeom : ∀ m : ℕ, (∑ i ∈ Finset.range (m + 1), 2 ^ i) + 1 = 2 ^ (m + 1) := by
    intro m
    induction m with
    | zero => decide
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have := hgeom k
  omega

private lemma prime_of_sigma_one_eq_add_one {m : ℕ} (hm : 1 < m) (hs : σ 1 m = m + 1) :
    m.Prime := by
  rw [Nat.prime_def]
  refine ⟨by omega, fun d hd => ?_⟩
  by_contra hne
  push_neg at hne
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hdm : d < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd) hne.2
  have hd1 : 1 < d := lt_of_le_of_ne hd0 (Ne.symm hne.1)
  have hsub : ({1, d, m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors.mpr ⟨hd, by omega⟩
    · exact Nat.mem_divisors_self _ (by omega)
  have hle : ∑ x ∈ ({1, d, m} : Finset ℕ), x ≤ σ 1 m := by
    rw [sigma_apply]
    simpa only [pow_one] using Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hsum : ∑ x ∈ ({1, d, m} : Finset ℕ), x = 1 + d + m := by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
    omega
  omega

theorem H2_proof : ∀ n : ℕ, OMA.S_oeis_a254748.IsPerfect n → Even n →
  ∃ p : ℕ, (2 ^ p - 1).Prime ∧ n = 2 ^ (p - 1) * (2 ^ p - 1) := by
  intro n hperf heven
  obtain ⟨hn1, hprop⟩ := hperf
  have hsig : σ 1 n = 2 * n := by
    rw [sigma_apply]
    have hdiv : n.divisors = insert n n.properDivisors := by
      ext d
      simp only [Nat.mem_divisors, Finset.mem_insert, Nat.mem_properDivisors]
      constructor
      · rintro ⟨hd, _⟩
        rcases eq_or_lt_of_le (Nat.le_of_dvd (by omega) hd) with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hd, hlt⟩
      · rintro (rfl | ⟨hd, _⟩)
        · exact ⟨dvd_refl _, by omega⟩
        · exact ⟨hd, by omega⟩
    rw [hdiv, Finset.sum_insert (by simp [Nat.mem_properDivisors])]
    simp only [pow_one]
    omega
  obtain ⟨k, m, hm_odd, hn_eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk : k = 0 := by omega
    subst hk
    simp only [pow_zero, one_mul] at hn_eq
    rw [hn_eq] at heven
    exact (Nat.not_even_iff_odd.mpr hm_odd) heven
  have hcop : Nat.Coprime (2 ^ k) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h2
      have : Even m := even_iff_two_dvd.mpr h2
      exact (Nat.not_even_iff_odd.mpr hm_odd) this)).pow_left k
  have hmul : σ 1 n = (2 ^ (k + 1) - 1) * σ 1 m := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_two_pow]
  have heq : (2 ^ (k + 1) - 1) * σ 1 m = 2 ^ (k + 1) * m := by
    rw [← hmul, hsig, hn_eq, pow_succ']
    ring
  have hpow_ge : 4 ≤ 2 ^ (k + 1) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hcop2 : Nat.Coprime (2 ^ (k + 1) - 1) (2 ^ (k + 1)) := by
    have h1 : (2 ^ (k + 1) - 1) + 1 = 2 ^ (k + 1) := by omega
    rw [← h1]
    exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hdvd_m : (2 ^ (k + 1) - 1) ∣ m :=
    hcop2.dvd_of_dvd_mul_left ⟨σ 1 m, heq.symm⟩
  obtain ⟨q, hmq⟩ := hdvd_m
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · simp at hm_odd
    · exact hp
  have hq_pos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | hp
    · simp at hmq; omega
    · exact hp
  have hsig_m : σ 1 m = 2 ^ (k + 1) * q := by
    have hpos : 0 < 2 ^ (k + 1) - 1 := by omega
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [heq, hmq]
    ring
  have hsig_mq : σ 1 m = m + q := by
    rw [hsig_m, hmq]
    have : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  have hq1 : q = 1 := by
    by_contra hqne
    have hq_gt : 1 < q := by omega
    have hq_lt : q < m := by
      rw [hmq]
      have : 1 < 2 ^ (k + 1) - 1 := by omega
      nlinarith
    have hsub : ({1, q, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact Nat.one_mem_divisors.mpr (by omega)
      · exact Nat.mem_divisors.mpr ⟨⟨2 ^ (k + 1) - 1, by rw [hmq]; ring⟩, by omega⟩
      · exact Nat.mem_divisors_self _ (by omega)
    have hle : ∑ x ∈ ({1, q, m} : Finset ℕ), x ≤ σ 1 m := by
      rw [sigma_apply]
      simpa only [pow_one] using Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    have hsum : ∑ x ∈ ({1, q, m} : Finset ℕ), x = 1 + q + m := by
      rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
      omega
    omega
  subst hq1
  simp only [mul_one] at hmq
  have hm_prime : (2 ^ (k + 1) - 1).Prime := by
    rw [← hmq]
    exact prime_of_sigma_one_eq_add_one (by omega) hsig_mq
  exact ⟨k + 1, hm_prime, by simpa only [Nat.add_sub_cancel, hmq] using hn_eq⟩


end OMA.P_oeis_a254748_R2_H1_ee

open OMA.P_oeis_a254748_R2_H1_aux in
theorem OMA.solution : OMA.R_oeis_a254748_R2.H1 := by
  intro n hperf heven k hk hsup
  have hn : 1 < n := hperf.1
  have hkn : k ∣ n := Nat.dvd_of_mem_divisors hk
  have hdn : n / k ∣ n := Nat.div_dvd_of_dvd hkn
  have hd0 : 0 < n / k :=
    Nat.div_pos (Nat.le_of_dvd (by omega) hkn) (Nat.pos_of_dvd_of_pos hkn (by omega))
  obtain ⟨c1, c2, c3⟩ := hsup
  rcases Nat.even_or_odd (n / k) with he | ho
  · exact not_even n (n / k) hn hdn hd0 he c1 c3
  · by_cases hone : n / k = 1
    · rw [hone] at c2
      exact not_one n hn c2
    · obtain ⟨p, hprime, hnp⟩ := OMA.P_oeis_a254748_R2_H1_ee.H2_proof n hperf heven
      have hd1 : 1 < n / k := by omega
      obtain ⟨d, hd⟩ : ∃ d, d = n / k := ⟨_, rfl⟩
      rw [← hd] at hdn ho hd1 c1 c2
      subst hnp
      exact mersenne_case p d hprime hdn ho hd1 c1 c2
