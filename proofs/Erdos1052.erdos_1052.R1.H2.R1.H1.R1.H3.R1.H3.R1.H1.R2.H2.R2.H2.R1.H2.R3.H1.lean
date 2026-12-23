import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H2_R3

/-! Bound the reciprocal sum using the geometric series for even numbers whose
prime factors lie in {2, 17, 29}. Below the cutoff the prime candidates can be
checked directly. Above it we subtract known small terms from the smooth mass. -/

namespace SecondBound
theorem repr_smooth {n : ℕ} (hn : 0 < n) (he : 2 ∣ n)
    (hs : n.primeFactors ⊆ ({2,17,29} : Finset ℕ)) :
    n = 2 ^ (n.factorization 2 - 1 + 1) * 17 ^ n.factorization 17 * 29 ^ n.factorization 29 := by
  have h2 := Nat.prime_two.factorization_pos_of_dvd hn.ne' he
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n.factorization 2)]
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := Nat.prod_primeFactors_pow_factorization hn.ne'
    _ = ∏ p ∈ ({2,17,29} : Finset ℕ), p ^ n.factorization p := by
      apply Finset.prod_subset hs
      intro p hp hp'
      have h0 : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp'
      simp [h0]
    _ = _ := by norm_num [Finset.prod_insert, mul_assoc]


theorem box_mass (B : ℕ) :
    (∑ a ∈ Finset.range B, ∑ b ∈ Finset.range B, ∑ c ∈ Finset.range B,
       (1:ℚ) / ((2:ℚ)^(a+1) * 17^b * 29^c)) ≤ 493 / 448 := by
  have geom (x : ℚ) (hx : 0 < x) (h : x < 1) :
      ∑ i ∈ Finset.range B, x^i ≤ 1 / (1-x) := by
    apply (le_div_iff₀ (by linarith)).mpr
    rw [geom_sum_mul_neg]
    linarith [pow_pos hx B]
  calc
    _ = (1/2 : ℚ) * ((∑ a ∈ Finset.range B, (1/29 : ℚ)^a) *
        ((∑ b ∈ Finset.range B, (1/17 : ℚ)^b) * ∑ c ∈ Finset.range B, (1/2 : ℚ)^c)) := by
      simp only [Finset.mul_sum, Finset.sum_mul, pow_succ]
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro c hc
      simp only [one_div, mul_inv_rev, inv_pow]
      ring
    _ ≤ (1/2 : ℚ) * ((1 / (1-1/29)) * ((1 / (1-1/17)) * (1 / (1-1/2)))) := by
      gcongr
      all_goals apply geom <;> norm_num
    _ = _ := by norm_num
end SecondBound

namespace SecondBound

private theorem mass_in_box (S : Finset ℕ)
    (rep : ∀ n ∈ S, ∃ a b c : ℕ, n = 2 ^ (a + 1) * 17 ^ b * 29 ^ c)
    (box : ∀ B : ℕ, (∑ a ∈ Finset.range B, ∑ b ∈ Finset.range B, ∑ c ∈ Finset.range B,
      (1 : ℚ) / ((2 : ℚ) ^ (a + 1) * 17 ^ b * 29 ^ c)) ≤ 493 / 448) :
    (∑ n ∈ S, (1 : ℚ) / n) ≤ 493 / 448 := by
  classical
  let value (x : ℕ × ℕ × ℕ) : ℕ := 2 ^ (x.1 + 1) * 17 ^ x.2.1 * 29 ^ x.2.2
  have hasCode (n : ℕ) (hn : n ∈ S) : ∃ x : ℕ × ℕ × ℕ, n = value x := by
    obtain ⟨a,b,c,he⟩ := rep n hn
    exact ⟨(a,b,c), he⟩
  let code (n : ℕ) := if hn : n ∈ S then (hasCode n hn).choose else (0,0,0)
  have hcode (n : ℕ) (hn : n ∈ S) : n = value (code n) := by
    simpa only [code, dif_pos hn] using (hasCode n hn).choose_spec
  let size (n : ℕ) := max (code n).1 (max (code n).2.1 (code n).2.2)
  let B := S.sup size + 1
  let I := Finset.range B
  let W (x : ℕ × ℕ × ℕ) : ℚ := 1 / (value x : ℚ)
  have hsub : S.image code ⊆ I ×ˢ (I ×ˢ I) := by
    intro x hx
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
    have bound : size n < B := Nat.lt_succ_of_le (Finset.le_sup hn)
    change max _ (max _ _) < _ at bound
    simpa only [Finset.mem_product, I, Finset.mem_range, max_lt_iff] using bound
  have hinj : Set.InjOn code (S : Set ℕ) := by
    intro n hn m hm h
    exact (hcode n hn).trans ((congrArg value h).trans (hcode m hm).symm)
  calc
    (∑ n ∈ S, (1 : ℚ) / n) = ∑ x ∈ S.image code, W x := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl (fun n hn => congrArg (fun t : ℕ => (1 : ℚ) / t) (hcode n hn))
    _ ≤ ∑ x ∈ I ×ˢ (I ×ˢ I), W x := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (by intro x _ _; dsimp [W]; positivity)
    _ = ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (1 : ℚ) / ((2 : ℚ) ^ (a + 1) * 17 ^ b * 29 ^ c) := by
      simp only [Finset.sum_product, W, value, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := box B

theorem smooth_mass (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0 < n ∧ Even n ∧ n.primeFactors ⊆ ({2,17,29} : Finset ℕ)) :
    (∑ n ∈ S, (1 : ℚ) / n) ≤ 493 / 448 := by
  apply mass_in_box S _ box_mass
  intro n hn
  obtain ⟨hp,he,hs⟩ := hS n hn
  exact ⟨n.factorization 2 - 1, n.factorization 17, n.factorization 29,
    repr_smooth hp he.two_dvd hs⟩

end SecondBound


namespace SecondBound
open Finset

private def smallSmooth : Finset ℕ :=
  {2, 4, 8, 16, 32, 34, 58, 64, 68, 116, 128, 136, 232, 256, 272, 464,
    512, 544, 578, 928, 986, 1024, 1088, 1156, 1682, 1856, 1972}

private def smallPrimes : Finset ℕ := {31, 67, 127, 271, 463, 577, 1087}

private lemma prefix_spec : ∀ n ∈ smallSmooth,
    0 < n ∧ Even n ∧ n.primeFactors ⊆ ({2, 17, 29} : Finset ℕ) ∧ n ≤ 2000 := by
  decide +kernel

set_option maxRecDepth 2048 in
private theorem classify_triples : ∀ a : Fin 11, ∀ b c : Fin 3,
    let v := 2 ^ (a.val+1) * 17 ^ b.val * 29 ^ c.val
    v ≤ 2001 → 8 < v → (v-1) % 3 = 1 → (v-1).Prime → v-1 ∈ smallPrimes := by decide +kernel

private lemma classify_small : ∀ p : Fin 2001, (p : ℕ).Prime → 7 < p.val →
    p.val % 3 = 1 → (p.val + 1).primeFactors ⊆ ({2, 17, 29} : Finset ℕ) →
    p.val ∈ smallPrimes := by
  intro p hp h7 hm hs
  have h2 : 2 ∣ p.val+1 := by
    have := hp.odd_of_ne_two (by omega)
    obtain ⟨k,hk⟩ := this
    exact ⟨k+1, by omega⟩
  let a := (p.val+1).factorization 2 - 1
  let b := (p.val+1).factorization 17
  let c := (p.val+1).factorization 29
  have heq : p.val+1 = 2^(a+1) * 17^b * 29^c := repr_smooth (by omega) h2 hs
  have sz : 2^(a+1) * 17^b * 29^c ≤ 2001 := heq ▸ p.isLt
  have A : 2^(a+1) ≤ 2^(a+1) * 17^b := Nat.le_mul_of_pos_right _ (by positivity)
  have AB : 2^(a+1) * 17^b ≤ 2^(a+1) * 17^b * 29^c := Nat.le_mul_of_pos_right _ (by positivity)
  have B : 17^b ≤ 2^(a+1) * 17^b := Nat.le_mul_of_pos_left _ (by positivity)
  have C : 29^c ≤ 2^(a+1) * 17^b * 29^c := Nat.le_mul_of_pos_left _ (by positivity)
  have ha : a < 11 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 12 ≤ a+1 by omega)
    omega
  have hb : b < 3 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 17) h
    omega
  have hc : c < 3 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 29) h
    omega
  have result := classify_triples ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩
  change (2^(a+1) * 17^b * 29^c ≤ 2001 → _) at result
  simp only [← heq, Nat.add_sub_cancel] at result
  exact result p.isLt (by omega) hm hp

private lemma numerical_bound :
    (∑ p ∈ smallPrimes, (1 : ℚ) / (p - 1 : ℚ)) +
      (1001/1000 : ℚ) * (493/448 - ∑ n ∈ smallSmooth, (1 : ℚ) / (n : ℚ)) ≤ 1/14 := by
  decide +kernel

theorem terminal_bound
    (smooth : ∀ S : Finset ℕ,
      (∀ n ∈ S, 0 < n ∧ Even n ∧ n.primeFactors ⊆ ({2, 17, 29} : Finset ℕ)) →
      (∑ n ∈ S, (1 : ℚ) / (n : ℚ)) ≤ 493 / 448)
    (T : Finset ℕ)
    (ht : ∀ p ∈ T, p.Prime ∧ 7 < p ∧ p % 3 = 1 ∧
      (p + 1).primeFactors ⊆ ({2, 17, 29} : Finset ℕ)) :
    ∑ p ∈ T, (1 : ℚ) / (p - 1 : ℚ) ≤ 1/14 := by
  let A := T.filter (fun p => p ≤ 2000)
  let B := T.filter (fun p => ¬ p ≤ 2000)
  let U := B.image (fun p => p+1)
  have hA : A ⊆ smallPrimes := by
    intro p hp
    obtain ⟨htp, hle⟩ := mem_filter.mp hp
    obtain ⟨hpr, hgt, hmod, hf⟩ := ht p htp
    exact classify_small ⟨p, by omega⟩ hpr hgt hmod hf
  have hU : ∀ n ∈ U, 0 < n ∧ Even n ∧ n.primeFactors ⊆ ({2, 17, 29} : Finset ℕ) := by
    intro n hn
    obtain ⟨p, hB, rfl⟩ := mem_image.mp hn
    obtain ⟨hpr, hgt, _, hf⟩ := ht p (mem_filter.mp hB).1
    obtain ⟨k, hk⟩ := hpr.odd_of_ne_two (by omega)
    exact ⟨by omega, ⟨k+1, by omega⟩, hf⟩
  have hdis : Disjoint smallSmooth U := by
    refine Finset.disjoint_left.mpr ?_
    intro n hn hu
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    have := (prefix_spec _ hn).2.2.2
    have := (mem_filter.mp hp).2
    omega
  have hmass := smooth (smallSmooth ∪ U) (by
    intro n hn
    rcases mem_union.mp hn with h | h
    · obtain ⟨hpos, hev, hf, _⟩ := prefix_spec n h
      exact ⟨hpos, hev, hf⟩
    · exact hU n h)
  rw [sum_union hdis] at hmass
  have hlo : (∑ p ∈ A, (1 : ℚ) / (p - 1 : ℚ)) ≤ ∑ p ∈ smallPrimes, (1 : ℚ) / (p - 1 : ℚ) := by
    apply sum_le_sum_of_subset_of_nonneg hA
    intro p hp _
    have h2 : ∀ q ∈ smallPrimes, 1 ≤ q := by decide +kernel
    exact div_nonneg zero_le_one (sub_nonneg.mpr (by exact_mod_cast h2 p hp))
  have htail : (∑ p ∈ B, (1 : ℚ) / (p - 1 : ℚ)) ≤
      (1001/1000 : ℚ) * ∑ n ∈ U, (1 : ℚ) / (n : ℚ) := by
    rw [show (∑ n ∈ U, (1 : ℚ) / (n : ℚ)) =
      ∑ p ∈ B, (1 : ℚ) / ((p+1 : ℕ) : ℚ) from
        sum_image (fun _ _ _ _ h => Nat.succ.inj h), mul_sum]
    apply sum_le_sum
    intro p hp
    have h := (mem_filter.mp hp).2
    have hp' : (2001 : ℚ) ≤ p := by exact_mod_cast (by omega : 2001 ≤ p)
    push_cast
    have hpos : 0 < (p:ℚ)-1 := by linarith
    have hpos' : 0 < (p:ℚ)+1 := by linarith
    field_simp
    linarith
  have hsplit := sum_filter_add_sum_filter_not T (fun p => p ≤ 2000) (fun p => (1:ℚ)/(p-1:ℚ))
  change (∑ p ∈ A, _) + (∑ p ∈ B, _) = _ at hsplit
  linarith only [hmass, hlo, htail, hsplit, numerical_bound]

end SecondBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H2_R3.H1 :=
  SecondBound.terminal_bound SecondBound.smooth_mass
