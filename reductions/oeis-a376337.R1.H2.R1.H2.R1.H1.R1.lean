import OMAReductions.R_oeis_a376337_R1_H2_R1_H2_R1

/-! For an odd prime power with even exponent `a ≥ 4`, let
`P = p^(a-1)` and `m = (p^a+1)/2`. The totient equation forces
`m` to be squarefree and have an even number of prime factors,
all larger than `p` and congruent to `5` modulo `12`.
The two-prime case is impossible by its exact sum and product.
For `a` divisible by four, the fourth-root condition further restricts
every prime divisor to `17` modulo `24`. -/

-- Credit: @TheBeems

namespace OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a376337
open scoped BigOperators

private theorem totient_relations {p a : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (ha : 4 ≤ a) (haEven : Even a) (hTerm : IsTerm (p^a)) :
    let m := (p^a+1)/2
    Odd m ∧ 2*m = p^a+1 ∧ 2*m.totient = (p-1)*p^(a-1)+2 ∧
      2*m+1 = 2*m.totient+p^(a-1) := by
  let m := (p^a+1)/2
  obtain ⟨j, hj⟩ := haEven
  have hpMod : p ≡ 3 [MOD 4] := hp4
  have hpSq : p^2 ≡ 1 [MOD 4] := (hpMod.pow 2).trans (by decide : 3^2 ≡ 1 [MOD 4])
  have hMod : p^a ≡ 1 [MOD 4] := by
    rw [show a = 2*j by omega, pow_mul]
    simpa only [one_pow] using hpSq.pow j
  have hRem : p^a % 4 = 1 := hMod
  have hm : 2*m = p^a+1 := by dsimp [m]; omega
  have hmOdd : Odd m := ⟨m/2, by dsimp [m]; omega⟩
  have hNat : (p^a).totient+2 = 2*(p^a+1).totient := by
    have hQ : (Nat.totient (p^a) : ℚ)+2 = 2*(Nat.totient (p^a+1) : ℚ) := by
      linear_combination 2 * hTerm.2
    exact_mod_cast hQ
  rw [← hm, Nat.totient_two_mul_of_odd hmOdd, Nat.totient_prime_pow hp (by omega : 0 < a)] at hNat
  have hPhi : 2*m.totient = (p-1)*p^(a-1)+2 := by
    simpa only [mul_comm (p^(a-1)) (p-1)] using hNat.symm
  have hPow : p^a = p*p^(a-1) := by
    calc
      _ = p^(a-1+1) := by rw [show a-1+1 = a by omega]
      _ = _ := by rw [pow_succ, mul_comm]
  have hSplit : (p-1)*p^(a-1)+p^(a-1) = p*p^(a-1) := by
    calc
      _ = (p-1+1)*p^(a-1) := by rw [Nat.add_mul, Nat.one_mul]
      _ = _ := by rw [Nat.sub_add_cancel hp.one_le]
  have hGap : 2*m+1 = 2*m.totient+p^(a-1) := by omega
  exact ⟨hmOdd, hm, hPhi, hGap⟩

private theorem coprime_odd_companion {p P m : ℕ} (hP : 0 < P) (hOdd : Odd m)
    (hPlus : p+1 ∣ P+1) (hm : 2*m = p*P+1) (hGap : 2*m+1 = 2*m.totient+P) :
    m.Coprime m.totient := by
  let g := m.gcd m.totient
  have hgM : g ∣ m := Nat.gcd_dvd_left _ _
  have hgPhi : g ∣ m.totient := Nat.gcd_dvd_right _ _
  have hgMinus : g ∣ P-1 := by
    have h := Nat.dvd_sub (dvd_mul_of_dvd_right hgM 2) (dvd_mul_of_dvd_right hgPhi 2)
    rwa [show 2*m-2*m.totient = P-1 by omega] at h
  have hgPp : g ∣ p+1 := by
    have hgBig : g ∣ p*P+1 := hm ▸ dvd_mul_of_dvd_right hgM 2
    have h := Nat.dvd_sub hgBig (dvd_mul_of_dvd_right hgMinus p)
    have he : p*(P-1)+p = p*P := calc
      _ = p*(P-1)+p*1 := by rw [Nat.mul_one]
      _ = _ := by rw [← Nat.mul_add, Nat.sub_add_cancel hP]
    rwa [show p*P+1-p*(P-1) = p+1 by omega] at h
  have hgTwo : g ∣ 2 := by
    have h := Nat.dvd_sub (hgPp.trans hPlus) hgMinus
    rwa [show P+1-(P-1) = 2 by omega] at h
  change g = 1
  rcases (Nat.dvd_prime Nat.prime_two).mp hgTwo with he | h2
  · exact he
  · exact (hOdd.not_two_dvd_nat (h2 ▸ hgM)).elim

private theorem squarefree_of_coprime_totient {m : ℕ} (hc : m.Coprime m.totient) : Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro q hq hq2
  have hqD : q ∣ m := (dvd_mul_left q q).trans hq2
  have hqMul : q ∣ (q^2).totient := by
    rw [Nat.totient_prime_pow hq (by decide : 0 < 2), show 2-1 = 1 by decide, pow_one]
    exact dvd_mul_right q (q-1)
  have hqPhi := hqMul.trans (Nat.totient_dvd_of_dvd (show q^2 ∣ m by simpa only [pow_two] using hq2))
  have hone := Nat.dvd_gcd hqD hqPhi
  rw [Nat.coprime_iff_gcd_eq_one.mp hc] at hone
  exact hq.not_dvd_one hone

private def factor (q : ℕ) : ℚ := 1 - (q : ℚ)⁻¹

private theorem factor_nonneg (q : ℕ) : 0 ≤ factor q := by
  by_cases h : q = 0
  · simp [factor, h]
  · have hq : (1 : ℚ) ≤ q := by exact_mod_cast Nat.pos_of_ne_zero h
    have hpos : (0 : ℚ) < q := by linarith
    have hi : (1 : ℚ) / q ≤ 1 := (div_le_iff₀ hpos).2 (by simpa using hq)
    simpa [factor, one_div] using sub_nonneg.mpr hi

private theorem prime_factor_gt {p P m q : ℕ} (hm : 2*m = p*P+1)
    (hGap : 2*m+1 = 2*m.totient+P) (hq : q ∈ m.primeFactors) : p < q := by
  have hqPos : (0 : ℚ) < q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).pos
  have hProd : (∏ r ∈ m.primeFactors, factor r) ≤ factor q := by
    have hs : ({q} : Finset ℕ) ⊆ m.primeFactors := Finset.singleton_subset_iff.mpr hq
    simpa only [Finset.prod_singleton] using
      (Finset.prod_le_prod_of_subset_of_le_one hs (fun r _ => factor_nonneg r)
        (fun r _ _ => sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg r))))
  have hTot := Nat.totient_eq_mul_prod_factors m
  change (m.totient : ℚ) = (m : ℚ) * ∏ r ∈ m.primeFactors, factor r at hTot
  have hPhi : (m.totient : ℚ) ≤ (m : ℚ) - (m : ℚ)/q := by
    rw [hTot]
    simpa only [factor, mul_sub, mul_one, div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left hProd (Nat.cast_nonneg m : (0 : ℚ) ≤ m)
  have hDiv : (m : ℚ)/q ≤ (m : ℚ)-m.totient := by linarith
  have hQ : (m : ℚ) ≤ (q : ℚ)*((m : ℚ)-m.totient) := by
    simpa only [mul_comm] using (div_le_iff₀ hqPos).mp hDiv
  have hGapPos : (0 : ℚ) ≤ (m : ℚ)-m.totient := (by positivity : 0 ≤ (m : ℚ)/q).trans hDiv
  by_contra! hle
  have hleQ : (q : ℚ) ≤ p := by exact_mod_cast hle
  have hComp := mul_le_mul_of_nonneg_right hleQ hGapPos
  have hmQ : 2*(m : ℚ) = (p : ℚ)*(P : ℚ)+1 := by exact_mod_cast hm
  have hGapQ : 2*(m : ℚ)+1 = 2*(m.totient : ℚ)+(P : ℚ) := by exact_mod_cast hGap
  have he : 2*((m : ℚ)-m.totient) = (P : ℚ)-1 := by linarith only [hGapQ]
  have hMul := congrArg (fun x : ℚ => (p : ℚ)*x) he
  linarith only [hQ, hComp, hmQ, hMul, (Nat.cast_nonneg p : (0 : ℚ) ≤ p)]

private theorem prime_factor_mod_four {p a m q : ℕ} (ha : Even a) (hm : 2*m = p^a+1)
    (hOdd : Odd m) (hq : q ∈ m.primeFactors) : q % 4 = 1 := by
  obtain ⟨j, hj⟩ := ha
  have hqP := Nat.prime_of_mem_primeFactors hq
  have hqD := Nat.dvd_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := fun h => hOdd.not_two_dvd_nat (h ▸ hqD)
  have : Fact q.Prime := ⟨hqP⟩
  have hd : q ∣ p^a+1 := hm ▸ dvd_mul_of_dvd_right hqD 2
  have hCast := (ZMod.natCast_eq_zero_iff (p^a+1) q).mpr hd
  push_cast at hCast
  rw [show a = j*2 by omega, pow_mul] at hCast
  have hSquare : ((p : ZMod q)^j)^2 = -(1 : ZMod q)^2 := by
    rw [one_pow]
    exact eq_neg_of_add_eq_zero_left hCast
  have hNotThree := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' (one_ne_zero : (1 : ZMod q) ≠ 0) hSquare
  have hOddQ := Nat.odd_iff.mp (hqP.odd_of_ne_two hq2)
  omega

private theorem squarefree_totient {m : ℕ} (hm : 0 < m) (hs : Squarefree m) :
    m.totient = ∏ q ∈ m.primeFactors, (q-1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
    Nat.div_self hm, one_mul]

private theorem two_distinct {m P : ℕ} (hm : 1 < m) (hs : Squarefree m) (hP : 3 < P)
    (hGap : 2*m+1 = 2*m.totient+P) : 2 ≤ m.primeFactors.card := by
  have hProd := Nat.prod_primeFactors_of_squarefree hs
  by_contra! hCard
  rcases (show m.primeFactors.card = 0 ∨ m.primeFactors.card = 1 by omega) with hz | ho
  · rw [Finset.card_eq_zero.mp hz, Finset.prod_empty] at hProd
    omega
  · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp ho
    have hqPrime := Nat.prime_of_mem_primeFactors (show q ∈ m.primeFactors by simp [hq])
    rw [hq, Finset.prod_singleton] at hProd
    rw [← hProd, Nat.totient_prime hqPrime] at hGap
    have := hqPrime.pos
    omega

private theorem base_ne_three {p a m : ℕ} (haOdd : Odd (a-1))
    (hPhi : 2*m.totient = (p-1)*p^(a-1)+2) (hm : 0 < m) (hs : Squarefree m)
    (hCount : 2 ≤ m.primeFactors.card) (h4 : ∀ q ∈ m.primeFactors, q%4=1) : p ≠ 3 := by
  intro hp
  have hDiv : 4^m.primeFactors.card ∣ m.totient := by
    rw [squarefree_totient hm hs]
    simpa only [Finset.prod_const] using
      (Finset.prod_dvd_prod_of_dvd (s := m.primeFactors) (fun _ => (4 : ℕ)) (fun q => q-1)
        (fun q hq => ⟨q/4, by have := h4 q hq; omega⟩))
  have hEight : 8 ∣ m.totient := (by decide : 8 ∣ 4^2).trans ((Nat.pow_dvd_pow 4 hCount).trans hDiv)
  have hRem := Nat.mod_eq_zero_of_dvd hEight
  rw [hp, show 3-1 = 2 by decide] at hPhi
  obtain ⟨j, hj⟩ := haOdd
  have hP : (3 : ℕ)^(a-1) ≡ 3 [MOD 8] := by
    rw [show a-1 = 2*j+1 by omega, pow_add, pow_mul, pow_one]
    simpa only [one_pow, one_mul] using ((by decide : (3 : ℕ)^2 ≡ 1 [MOD 8]).pow j).mul_right 3
  change (3 : ℕ)^(a-1)%8 = 3 at hP
  omega

private theorem nonzero_three (z : ZMod 3) (hz : z ≠ 0) : z^2 = 1 ∧ (z-1)*z+2 ≠ 0 := by
  have h (r : ℕ) (hr : r < 3) : (r : ZMod 3) ≠ 0 →
      (r : ZMod 3)^2 = 1 ∧ ((r : ZMod 3)-1)*(r : ZMod 3)+2 ≠ 0 := by
    interval_cases r <;> decide
  have hval : (z.val : ZMod 3) = z := ZMod.natCast_zmod_val z
  simpa only [hval] using h z.val (ZMod.val_lt z) (by rwa [hval])

private theorem mod_three_structure {p a m : ℕ} (hp : p.Prime) (hpMin : 3 ≤ p) (hp3 : p ≠ 3)
    (ha : 0 < a) (haOdd : Odd (a-1)) (hm : 2*m = p^a+1) (hmPos : 0 < m)
    (hPhi : 2*m.totient = (p-1)*p^(a-1)+2) (hs : Squarefree m)
    (hLarge : ∀ q ∈ m.primeFactors, p < q) :
    p%3=1 ∧ (∀ q ∈ m.primeFactors, q%3=2) ∧ Even m.primeFactors.card := by
  have hp0 : p%3 ≠ 0 := by
    intro h
    exact hp3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
      (Nat.dvd_of_mod_eq_zero h)).symm
  have hpZ : (p : ZMod 3) ≠ 0 := fun h => hp0 (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff p 3).mp h))
  obtain ⟨hSq, hNonzero⟩ := nonzero_three _ hpZ
  obtain ⟨j, hj⟩ := haOdd
  have hPrev : (p : ZMod 3)^(a-1) = p := by
    rw [show a-1 = 2*j+1 by omega, pow_add, pow_mul, hSq, one_pow, pow_one, one_mul]
  have hPower : (p : ZMod 3)^a = 1 := by
    calc
      _ = (p : ZMod 3)^(a-1+1) := by rw [show a-1+1 = a by omega]
      _ = _ := by rw [pow_succ, hPrev, ← pow_two, hSq]
  have hCast := congrArg (fun n : ℕ => (n : ZMod 3)) hPhi
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at hCast
  rw [Nat.cast_sub hp.one_le, Nat.cast_one, hPrev] at hCast
  have hNotThree : ¬ 3 ∣ m.totient := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff m.totient 3).mpr h
    have h' := hCast
    rw [hz, mul_zero] at h'
    exact hNonzero h'.symm
  have hEach (q : ℕ) (hq : q ∈ m.primeFactors) : q%3=2 := by
    have hqP := Nat.prime_of_mem_primeFactors hq
    have hq3 : q ≠ 3 := by have := hLarge q hq; omega
    have hq0 : q%3 ≠ 0 := by
      intro h
      exact hq3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hqP).mp
        (Nat.dvd_of_mod_eq_zero h)).symm
    have hq1 : q%3 ≠ 1 := by
      intro h
      have hDvd : q-1 ∣ m.totient := by
        simpa only [Nat.totient_prime hqP] using Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
      exact hNotThree ((show 3 ∣ q-1 from ⟨q/3, by omega⟩).trans hDvd)
    omega
  have hPhi1 : (m.totient : ZMod 3) = 1 := by
    rw [squarefree_totient hmPos hs, Nat.cast_prod]
    apply Finset.prod_eq_one
    intro q hq
    have hRem : (q-1)%3 = 1 := by have := hEach q hq; have := (Nat.prime_of_mem_primeFactors hq).two_le; omega
    rw [← ZMod.natCast_mod (q-1) 3, hRem, Nat.cast_one]
  have hBase : p%3=1 := by
    by_contra h
    have hTwo : p%3=2 := by omega
    rw [hPhi1, ← ZMod.natCast_mod p 3, hTwo] at hCast
    exact (by decide : (2 : ZMod 3)*1 ≠ (2-1)*2+2) hCast
  have hmZ : (m : ZMod 3) = 1 := by
    have h := congrArg (fun n : ℕ => (n : ZMod 3)) hm
    push_cast at h
    rw [hPower] at h
    apply mul_left_cancel₀ (by decide : (2 : ZMod 3) ≠ 0)
    convert h using 1 <;> norm_num
  have hProd := congrArg (fun n : ℕ => (n : ZMod 3)) (Nat.prod_primeFactors_of_squarefree hs)
  rw [Nat.cast_prod, hmZ] at hProd
  have hPow : (∏ q ∈ m.primeFactors, (q : ZMod 3)) = (-1 : ZMod 3)^m.primeFactors.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_congr rfl
    intro q hq
    rw [← ZMod.natCast_mod q 3, hEach q hq] <;> decide
  refine ⟨hBase, hEach, ?_⟩
  rcases Nat.even_or_odd m.primeFactors.card with hv | ho
  · exact hv
  · rw [hPow, ho.neg_one_pow] at hProd
    exact ((by decide : (-1 : ZMod 3) ≠ 1) hProd).elim

private theorem support_not_two {p P m : ℕ} (hp : 5 ≤ p) (hm : 0 < m) (hs : Squarefree m)
    (hPow : p^3 ≤ P) (hZ : 2*m = p*P+1) (hGap : 2*m+1 = 2*m.totient+P)
    (hLarge : ∀ q ∈ m.primeFactors, p < q) : m.primeFactors.card ≠ 2 := by
  intro hTwo
  obtain ⟨q,hq,r,hr,hqr⟩ := Finset.one_lt_card.mp (show 1 < m.primeFactors.card by omega)
  have hSub : ({q,r} : Finset ℕ) ⊆ m.primeFactors := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hq
    · exact hr
  have heq : ({q,r} : Finset ℕ) = m.primeFactors :=
    Finset.eq_of_subset_of_card_le hSub (by rw [hTwo, Finset.card_pair hqr])
  have hProd : m = q*r := by rw [← Nat.prod_primeFactors_of_squarefree hs, ← heq, Finset.prod_pair hqr]
  have hPhi : m.totient = (q-1)*(r-1) := by
    rw [squarefree_totient hm hs, ← heq, Finset.prod_pair hqr]
  have hProdZ : (m : ℤ) = (q : ℤ)*r := by exact_mod_cast hProd
  have hPhiZ : (m.totient : ℤ) = ((q-1 : ℕ) : ℤ)*((r-1 : ℕ) : ℤ) := by exact_mod_cast hPhi
  rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hq).one_le, Nat.cast_one,
    Nat.cast_sub (Nat.prime_of_mem_primeFactors hr).one_le, Nat.cast_one] at hPhiZ
  have hGapZ : 2*(m : ℤ)+1 = 2*(m.totient : ℤ)+(P : ℤ) := by exact_mod_cast hGap
  have hSum : 2*((q : ℤ)+r) = (P : ℤ)+1 := by nlinarith only [hGapZ, hProdZ, hPhiZ]
  have hpq : (p : ℤ)+1 ≤ q := by exact_mod_cast Nat.succ_le_of_lt (hLarge q hq)
  have hpr : (p : ℤ)+1 ≤ r := by exact_mod_cast Nat.succ_le_of_lt (hLarge r hr)
  have hLower : ((p : ℤ)+1)*((q : ℤ)+r-((p : ℤ)+1)) ≤ m := by
    nlinarith only [hProdZ, mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hpr)]
  have hZZ : 2*(m : ℤ) = (p : ℤ)*(P : ℤ)+1 := by exact_mod_cast hZ
  have hDiff : 2*((p : ℤ)+1)*((q : ℤ)+r-((p : ℤ)+1))-2*(m : ℤ) =
      (P : ℤ)+(p : ℤ)-2*((p : ℤ)+1)^2 := by
    linear_combination ((p : ℤ)+1)*hSum-hZZ
  have hpZ : (5 : ℤ) ≤ p := by exact_mod_cast hp
  have hPowZ : (p : ℤ)^3 ≤ P := by exact_mod_cast hPow
  have hMul2 := mul_nonneg (sub_nonneg.mpr hpZ) (sq_nonneg (p : ℤ))
  have hMul1 := mul_nonneg (sub_nonneg.mpr hpZ) (show (0 : ℤ) ≤ p by omega)
  nlinarith only [hLower, hDiff, hpZ, hPowZ, hMul2, hMul1]

theorem companion_structure {p a : ℕ} (hp : p.Prime) (hp4 : p%4=3)
    (ha : 4 ≤ a) (haEven : Even a) (ht : IsTerm (p^a)) :
    let m := (p^a+1)/2
    p%3=1 ∧ Squarefree m ∧ 4 ≤ m.primeFactors.card ∧ m.primeFactors.card < a ∧
      Even m.primeFactors.card ∧ ∀ q ∈ m.primeFactors, p < q ∧ q%12=5 := by
  let m := (p^a+1)/2
  let P := p^(a-1)
  obtain ⟨hOdd, hm, hPhi, hGap⟩ := totient_relations hp hp4 ha haEven ht
  change Odd m at hOdd
  change 2*m = p^a+1 at hm
  change 2*m.totient = (p-1)*P+2 at hPhi
  change 2*m+1 = 2*m.totient+P at hGap
  have hpMin : 3 ≤ p := by omega
  have hPCube : p^3 ≤ P := Nat.pow_le_pow_right hp.pos (by omega)
  have hPBig : 27 ≤ P := (Nat.pow_le_pow_left hpMin 3).trans hPCube
  have hPower : p^a = p*P := by
    calc
      _ = p^(a-1+1) := by rw [show a-1+1 = a by omega]
      _ = _ := by rw [pow_succ, mul_comm]
  have hM : 2*m = p*P+1 := hm.trans (congrArg (·+1) hPower)
  have hLargeM : 1 < m := by
    have h := Nat.mul_le_mul hpMin hPBig
    omega
  have hPrevOdd : Odd (a-1) := by
    obtain ⟨j,hj⟩ := haEven
    exact ⟨j-1, by omega⟩
  have hPlus : p+1 ∣ P+1 := by
    simpa only [P, one_pow] using hPrevOdd.nat_add_dvd_pow_add_pow p 1
  have hs := squarefree_of_coprime_totient (coprime_odd_companion (by omega) hOdd hPlus hM hGap)
  have hLarge (q : ℕ) (hq : q ∈ m.primeFactors) : p < q := prime_factor_gt hM hGap hq
  have hFour (q : ℕ) (hq : q ∈ m.primeFactors) : q%4=1 := prime_factor_mod_four haEven hm hOdd hq
  have hTwo := two_distinct hLargeM hs (by omega) hGap
  have hp3 := base_ne_three hPrevOdd hPhi (by omega) hs hTwo hFour
  obtain ⟨hpMod,hThree,hEven⟩ := mod_three_structure hp hpMin hp3 (by omega) hPrevOdd hm
    (by omega) hPhi hs hLarge
  have hNotTwo := support_not_two (by omega : 5 ≤ p) (by omega) hs hPCube hM hGap hLarge
  have hCount : 4 ≤ m.primeFactors.card := by obtain ⟨j,hj⟩ := hEven; omega
  have hSupport : p^m.primeFactors.card ≤ m := calc
    _ = ∏ q ∈ m.primeFactors, p := by rw [Finset.prod_const]
    _ ≤ ∏ q ∈ m.primeFactors, q := Finset.prod_le_prod' (fun q hq => (hLarge q hq).le)
    _ = m := Nat.prod_primeFactors_of_squarefree hs
  have hUpper : m.primeFactors.card < a := by
    by_contra! h
    have hMin := (Nat.pow_le_pow_right hp.pos h).trans hSupport
    omega
  refine ⟨hpMod, hs, hCount, hUpper, hEven, ?_⟩
  intro q hq
  refine ⟨hLarge q hq, ?_⟩
  have h3 : (q%12)%3=2 := by
    simpa only [Nat.mod_mod_of_dvd q (by decide : 3 ∣ 12)] using hThree q hq
  have h4 : (q%12)%4=1 := by
    simpa only [Nat.mod_mod_of_dvd q (by decide : 4 ∣ 12)] using hFour q hq
  have hCRT (r : Fin 12) : r.val%3=2 → r.val%4=1 → r.val=5 := by fin_cases r <;> decide
  exact hCRT ⟨q%12, Nat.mod_lt _ (by decide)⟩ h3 h4

private theorem fourth_root_mod_eight {p u m q : ℕ} (hm : 2*m = p^(4*u)+1) (hmOdd : Odd m)
    (hq : q ∈ m.primeFactors) : q%8=1 := by
  have hqP := Nat.prime_of_mem_primeFactors hq
  have hqD := Nat.dvd_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := fun h => hmOdd.not_two_dvd_nat (h ▸ hqD)
  have hq4 := prime_factor_mod_four (show Even (4*u) from ⟨2*u, by omega⟩) hm hmOdd hq
  have : Fact q.Prime := ⟨hqP⟩
  have hd : q ∣ p^(4*u)+1 := hm ▸ dvd_mul_of_dvd_right hqD 2
  have hZ := (ZMod.natCast_eq_zero_iff (p^(4*u)+1) q).mpr hd
  push_cast at hZ
  rw [show 4*u = u*4 by omega, pow_mul] at hZ
  have hFourth : ((p : ZMod q)^u)^4 = -1 := eq_neg_of_add_eq_zero_left hZ
  have hNZ : (p : ZMod q)^u ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 4 ≠ 0)] at hFourth
    exact (neg_ne_zero.mpr one_ne_zero) hFourth.symm
  have hSign : (-1 : ZMod q) ≠ 1 := by
    intro he
    have hTwo : (2 : ZMod q) = 0 := by linear_combination -he
    have hD := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hTwo)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hqP Nat.prime_two).mp hD)
  let v := (q-1)/4
  have hPred : q-1=4*v := by dsimp [v]; omega
  have hz := ZMod.pow_card_sub_one_eq_one hNZ
  rw [hPred, pow_mul, hFourth] at hz
  rcases Nat.even_or_odd v with hv | hv
  · obtain ⟨j,hj⟩ := hv
    have := hqP.pos
    omega
  · rw [hv.neg_one_pow] at hz
    exact (hSign hz).elim

/-- The first remaining support size is exactly four. -/
def H1 : Prop := ∀ p u : ℕ, p.Prime → p%8=3 → 11 ≤ p → Odd u → 3 ≤ u → p%3=1 →
    let m := (p^(4*u)+1)/2
    Squarefree m → m.primeFactors.card=4 → (∀ q ∈ m.primeFactors, p < q ∧ q%24=17) →
    8192 ∣ (p-1)*p^(4*u-1)+2 → ¬ IsTerm (p^(4*u))

/-- Larger supports have even size, strictly smaller than the exponent. -/
def H2 : Prop := ∀ p u : ℕ, p.Prime → p%8=3 → 11 ≤ p → Odd u → 3 ≤ u → p%3=1 →
    let m := (p^(4*u)+1)/2
    Squarefree m → 6 ≤ m.primeFactors.card → m.primeFactors.card < 4*u → Even m.primeFactors.card →
    (∀ q ∈ m.primeFactors, p < q ∧ q%24=17) →
    2*8^m.primeFactors.card ∣ (p-1)*p^(4*u-1)+2 → ¬ IsTerm (p^(4*u))

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 p u hp hp8 hp11 hu hu3 ht
  let m := (p^(4*u)+1)/2
  have hp4 : p%4=3 := by
    have h : (p%8)%4=3 := by rw [hp8]
    simpa only [Nat.mod_mod_of_dvd p (by decide : 4 ∣ 8)] using h
  have ha : 4 ≤ 4*u := by omega
  have haEven : Even (4*u) := ⟨2*u, by omega⟩
  obtain ⟨hp3,hs,hCount,hUpper,hEven,hResidue⟩ := companion_structure hp hp4 ha haEven ht
  obtain ⟨hOdd,hm,hPhi,_⟩ := totient_relations hp hp4 ha haEven ht
  change 2*m = p^(4*u)+1 at hm
  change 4 ≤ m.primeFactors.card at hCount
  change Even m.primeFactors.card at hEven
  have h8 (q : ℕ) (hq : q ∈ m.primeFactors) : q%8=1 := fourth_root_mod_eight hm hOdd hq
  have hEach (q : ℕ) (hq : q ∈ m.primeFactors) : p < q ∧ q%24=17 := by
    obtain ⟨hLarge,hRem⟩ := hResidue q hq
    refine ⟨hLarge, ?_⟩
    have h1' : (q%24)%12=5 := by
      simpa only [Nat.mod_mod_of_dvd q (by decide : 12 ∣ 24)] using hRem
    have h2' : (q%24)%8=1 := by
      simpa only [Nat.mod_mod_of_dvd q (by decide : 8 ∣ 24)] using h8 q hq
    have hCRT (r : Fin 24) : r.val%12=5 → r.val%8=1 → r.val=17 := by fin_cases r <;> decide
    exact hCRT ⟨q%24, Nat.mod_lt _ (by decide)⟩ h1' h2'
  have hDvd : 8^m.primeFactors.card ∣ m.totient := by
    rw [squarefree_totient (by omega : 0 < m) hs]
    simpa only [Finset.prod_const] using
      (Finset.prod_dvd_prod_of_dvd (s := m.primeFactors) (fun _ => (8 : ℕ)) (fun q => q-1)
        (fun q hq => ⟨q/8, by have := h8 q hq; omega⟩))
  have hFinal : 2*8^m.primeFactors.card ∣ (p-1)*p^(4*u-1)+2 := hPhi ▸ Nat.mul_dvd_mul_left 2 hDvd
  by_cases hFour : m.primeFactors.card=4
  · rw [hFour] at hFinal
    exact h1 p u hp hp8 hp11 hu hu3 hp3 hs hFour hEach hFinal ht
  · have hSix : 6 ≤ m.primeFactors.card := by obtain ⟨j,hj⟩ := hEven; omega
    exact h2 p u hp hp8 hp11 hu hu3 hp3 hs hSix hUpper hEven hEach hFinal ht

end OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H1_R1
