import OMAReductions.R_oeis_a376337_R1_H2_R1_H2_R1_H2_R1

/-!
Removing a factor of five from the index gives a cyclotomic factor.
Each of its primes is new, has multiplicative order divisible by five
and lies in the residue class 161 modulo 240. The number of these
primes is positive and even. Their totient contributes a factor of
25, forcing the original base to be 17 modulo 25.
-/

-- Credit: @TheBeems

namespace OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H2_R1_H1_R1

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

private def fifthFactor (x : ℕ) : ℕ := x*(x-1)*(x^2+1)+1

/-- Cyclotomic factor after removing one factor of five from the index. -/
private def fiveLayer (p u : ℕ) : ℕ := fifthFactor (p^(8*(u/5)))

private theorem fifth_factor_identity {x : ℕ} (hx : 0 < x) :
    (x+1)*fifthFactor x = x^5+1 := by
  have h : (((x+1)*fifthFactor x : ℕ) : ℤ) = ((x^5+1 : ℕ) : ℤ) := by
    simp only [fifthFactor, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one,
      Nat.cast_sub (show 1 ≤ x by omega)]
    ring
  exact_mod_cast h

private theorem squarefree_totient {m : ℕ} (hm : 0 < m) (hs : Squarefree m) :
    m.totient = ∏ q ∈ m.primeFactors, (q-1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
    Nat.div_self hm, one_mul]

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

private theorem sixteen_dvd {p u q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ p^(8*u)+1) : 16 ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  let z : ZMod q := (p : ZMod q)^u
  have hZero := (ZMod.natCast_eq_zero_iff (p^(8*u)+1) q).mpr hd
  push_cast at hZero
  have hEight : z^8 = -1 := by
    unfold z
    rw [← pow_mul,mul_comm u 8]
    exact eq_neg_of_add_eq_zero_left hZero
  have hNZ : z ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : (8 : ℕ) ≠ 0)] at hEight
    exact (neg_ne_zero.mpr one_ne_zero) hEight.symm
  have hSign : (-1 : ZMod q) ≠ 1 := by
    intro he
    have hTwo : (2 : ZMod q) = 0 := by linear_combination -he
    have hTwoD := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hTwo)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hTwoD)
  have hSixteen : z^16 = 1 := by
    rw [show (16 : ℕ)=8*2 by decide,pow_mul,hEight]
    ring
  have hDiv := orderOf_dvd_of_pow_eq_one hSixteen
  have hNot : ¬ orderOf z ∣ 8 := fun h =>
    hSign (hEight.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have hCert : ∀ i : Fin 17, i.val ∣ 16 → ¬ i.val ∣ 8 → i.val = 16 := by decide
  have hOrd := hCert ⟨orderOf z,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hDiv)⟩ hDiv hNot
  exact hOrd ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hNZ)

private theorem fifth_dvd {x a b m q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hA : 2*a=x+1) (hB : b=fifthFactor x) (hM : m=a*b)
    (hs : Squarefree m) (hqb : q ∣ b) : 5 ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hDiv : q ∣ x^5+1 := by
    rw [← fifth_factor_identity (show 0 < x by omega),← hB]
    exact dvd_mul_of_dvd_right hqb _
  have hZero := (ZMod.natCast_eq_zero_iff (x^5+1) q).mpr hDiv
  push_cast at hZero
  let z : ZMod q := -(x : ZMod q)
  have hPow : z^5=1 := by
    unfold z
    rw [show (-(x : ZMod q)) = (-1)*(x : ZMod q) by ring,mul_pow,eq_neg_of_add_eq_zero_left hZero] <;> ring
  have hNZ : z ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : (5 : ℕ) ≠ 0)] at hPow
    exact zero_ne_one hPow
  have hNot : z ≠ 1 := by
    intro he
    have hCast : ((x+1 : ℕ) : ZMod q)=0 := by
      push_cast
      change -(x : ZMod q)=1 at he
      linear_combination -he
    have hqA2 := (ZMod.natCast_eq_zero_iff (x+1) q).mp hCast
    rw [← hA] at hqA2
    rcases hq.dvd_mul.mp hqA2 with hb | ha
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hb)
    · apply (Nat.squarefree_iff_prime_squarefree.mp hs) q hq
      rw [hM]
      exact mul_dvd_mul ha hqb
  have hOrd : orderOf z = 5 :=
    ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp (orderOf_dvd_of_pow_eq_one hPow)).resolve_left
      (fun he => hNot (orderOf_eq_one_iff.mp he))
  exact hOrd ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hNZ)

private theorem layer_even {b : ℕ} (hB : 1 < b) (hMod : b%3=1) (hs : Squarefree b)
    (hAll : ∀ q ∈ b.primeFactors, q%3=2) : Even b.primeFactors.card ∧ 2 ≤ b.primeFactors.card := by
  have hProd := Nat.prod_primeFactors_of_squarefree hs
  have hb : (b : ZMod 3) = 1 := (ZMod.natCast_eq_natCast_iff' b 1 3).mpr (by simpa using hMod)
  have hEach (q : ℕ) (hq : q ∈ b.primeFactors) : (q : ZMod 3) = -1 := by
    have h : (q : ZMod 3) = (2 : ℕ) := (ZMod.natCast_eq_natCast_iff' q 2 3).mpr (by simpa using hAll q hq)
    exact h.trans (by decide)
  have hCast := congrArg (fun n : ℕ => (n : ZMod 3)) hProd
  rw [Nat.cast_prod] at hCast
  have hPow : (-1 : ZMod 3)^b.primeFactors.card=1 := by
    calc
      _ = ∏ q ∈ b.primeFactors, (-1 : ZMod 3) := by rw [Finset.prod_const]
      _ = ∏ q ∈ b.primeFactors, (q : ZMod 3) := Finset.prod_congr rfl fun q hq => (hEach q hq).symm
      _ = (b : ZMod 3) := hCast
      _ = 1 := hb
  have he : Even b.primeFactors.card := by
    rcases Nat.even_or_odd b.primeFactors.card with h | h
    · exact h
    · obtain ⟨j,hj⟩ := h
      rw [hj,pow_succ,pow_mul,show (-1 : ZMod 3)^2=1 by decide,one_pow,one_mul] at hPow
      exact ((by decide : (-1 : ZMod 3) ≠ 1) hPow).elim
  have hPositive : 0 < b.primeFactors.card := by
    by_contra! h
    have hEmpty := Finset.card_eq_zero.mp (show b.primeFactors.card=0 by omega)
    rw [hEmpty,Finset.prod_empty] at hProd
    omega
  exact ⟨he,by obtain ⟨j,hj⟩ := he; omega⟩

private theorem base_mod_25 {p u m : ℕ} (hp : p.Prime) (hu : 0 < u) (hu5 : 5 ∣ u)
    (hp5 : p%5=2) (hPhi : 2*m.totient = (p-1)*p^(8*u-1)+2)
    (hDvd : 25 ∣ m.totient) : p%25=17 := by
  have hCert : ∀ a : Fin 25, a.val%5=2 → a.val^20%25=1 := by decide
  have hRem : (p%25)%5=2 := by simpa only [Nat.mod_mod_of_dvd p (by decide : 5 ∣ 25)] using hp5
  have hP20 : p^20%25=1 := by
    rw [Nat.pow_mod]
    exact hCert ⟨p%25,Nat.mod_lt _ (by decide)⟩ hRem
  have h20 : (p : ZMod 25)^20=1 := by
    have h := (ZMod.natCast_eq_natCast_iff' (p^20) 1 25).mpr (by simpa using hP20)
    simpa only [Nat.cast_pow,Nat.cast_one] using h
  have hLarge : (p : ZMod 25)^(8*u)=1 := by
    obtain ⟨v,hv⟩ := hu5
    rw [show 8*u=20*(2*v) by omega,pow_mul,h20,one_pow]
  have hZPhi := congrArg (fun n : ℕ => (n : ZMod 25)) hPhi
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub hp.one_le,Nat.cast_one] at hZPhi
  have hZ0 := (ZMod.natCast_eq_zero_iff m.totient 25).mpr hDvd
  have hPow : (p : ZMod 25)^(8*u) = (p : ZMod 25)*(p : ZMod 25)^(8*u-1) := by
    rw [← pow_succ' (p : ZMod 25) (8*u-1),show (8*u-1+1)=8*u by omega]
  have hThree : 3*(p : ZMod 25)=1 := by
    apply eq_of_sub_eq_zero
    linear_combination -(p : ZMod 25)*hZPhi +
      ((p : ZMod 25)-1)*hPow - ((p : ZMod 25)-1)*hLarge + 2*(p : ZMod 25)*hZ0
  have hz : ((3*p : ℕ) : ZMod 25) = ((1 : ℕ) : ZMod 25) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using hThree
  have hM := (ZMod.natCast_eq_natCast_iff' (3*p) 1 25).mp hz
  omega

set_option maxRecDepth 8192 in
private theorem layer_conditions {p u : ℕ} (hp : p.Prime) (hp8 : p%8=3) (hp11 : 11 ≤ p)
    (hu : 0 < u) (hu5 : 5 ∣ u) (hp5 : p%5=2) (hs : Squarefree ((p^(8*u)+1)/2))
    (ht : IsTerm (p^(8*u))) :
    let b := fiveLayer p u
    Squarefree b ∧ Even b.primeFactors.card ∧ 2 ≤ b.primeFactors.card ∧ p%25=17 ∧
      ∀ q ∈ b.primeFactors, p < q ∧ q%240=161 := by
  let m := (p^(8*u)+1)/2
  let v := u/5
  let x := p^(8*v)
  let a := (x+1)/2
  let b := fiveLayer p u
  have hvEq : u=5*v := by
    have h := Nat.mod_eq_zero_of_dvd hu5
    change u=5*(u/5)
    omega
  have hv : 0 < v := by omega
  have hx2 : 2 ≤ x := by
    have he := Nat.pow_le_pow_right hp.pos (show 1 ≤ 8*v by omega)
    exact hp.two_le.trans (by simpa only [x,pow_one] using he)
  have hxPos : 0 < x := by omega
  have hB : b=fifthFactor x := rfl
  have hb : 1 < b := by
    rw [hB]
    exact Nat.succ_lt_succ (Nat.mul_pos (Nat.mul_pos hxPos (by omega)) (by positivity))
  have hp4 : p%4=3 := by
    have h : (p%8)%4=3 := by rw [hp8]
    simpa only [Nat.mod_mod_of_dvd p (by decide : 4 ∣ 8)] using h
  have hEven : Even (8*u) := ⟨4*u,by omega⟩
  obtain ⟨_,hm,hPhi,hGap⟩ := totient_relations hp hp4 (by omega : 4 ≤ 8*u) hEven ht
  change 2*m=p^(8*u)+1 at hm
  change 2*m.totient=(p-1)*p^(8*u-1)+2 at hPhi
  change 2*m+1=2*m.totient+p^(8*u-1) at hGap
  change Squarefree m at hs
  let P := p^(8*u-1)
  have hPrevious : Odd (8*u-1) := ⟨4*u-1,by omega⟩
  have hPower : p^(8*u)=p*P := by
    change p^(8*u)=p*p^(8*u-1)
    rw [← pow_succ' p (8*u-1),show 8*u-1+1=8*u by omega]
  have hProduct : 2*m=p*P+1 := hm.trans (congrArg (·+1) hPower)
  have hmPos : 0 < m := by omega
  have hLarge (q : ℕ) (hq : q ∈ m.primeFactors) : p < q := prime_factor_gt hProduct hGap hq
  obtain ⟨hp3,hThree,_⟩ :=
    mod_three_structure hp (by omega) (by omega) (by omega) hPrevious hm hmPos hPhi hs hLarge
  have hX4 : x%4=1 := by
    have hpSquare : p^2 ≡ 1 [MOD 4] :=
      ((show p ≡ 3 [MOD 4] from hp4).pow 2).trans (by decide : 3^2 ≡ 1 [MOD 4])
    have hxMod : x ≡ 1 [MOD 4] := by
      change p^(8*v) ≡ 1 [MOD 4]
      rw [show 8*v = 2*(4*v) by omega,pow_mul]
      simpa only [one_pow] using hpSquare.pow (4*v)
    exact hxMod
  have hA : 2*a=x+1 := by change 2*((x+1)/2)=x+1; omega
  have hMain : m=a*b := by
    have hTwice : 2*m=2*(a*b) := calc
      _ = p^(8*u)+1 := hm
      _ = x^5+1 := by
        change p^(8*u)+1=(p^(8*v))^5+1
        rw [← pow_mul,show 8*u = (8*v)*5 by omega]
      _ = (x+1)*b := by rw [hB,fifth_factor_identity hxPos]
      _ = _ := by rw [← hA,Nat.mul_assoc]
    omega
  have hBM : b ∣ m := by rw [hMain]; exact dvd_mul_left b a
  have hbs : Squarefree b := by
    rw [Nat.squarefree_iff_prime_squarefree]
    exact fun q hq hD => (Nat.squarefree_iff_prime_squarefree.mp hs) q hq (hD.trans hBM)
  have hEach (q : ℕ) (hq : q ∈ b.primeFactors) : p < q ∧ q%240=161 := by
    have hqPrime := Nat.prime_of_mem_primeFactors hq
    have hqB := Nat.dvd_of_mem_primeFactors hq
    have hqM := hqB.trans hBM
    have hMem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hqPrime,hqM,hmPos.ne'⟩
    have hqLarge := hLarge q hMem
    have h3 := hThree q hMem
    have hq2 : q ≠ 2 := by omega
    have hD : q ∣ p^(8*u)+1 := hm ▸ dvd_mul_of_dvd_right hqM 2
    have h16 : q%16=1 := by
      obtain ⟨j,hj⟩ := sixteen_dvd hqPrime hq2 hD
      omega
    have h5 : q%5=1 := by
      obtain ⟨j,hj⟩ := fifth_dvd hqPrime hq2 hA hB hMain hs hqB
      omega
    have hr3 : (q%240)%3=2 := by simpa only [Nat.mod_mod_of_dvd q (by decide : 3 ∣ 240)] using h3
    have hr16 : (q%240)%16=1 := by simpa only [Nat.mod_mod_of_dvd q (by decide : 16 ∣ 240)] using h16
    have hr5 : (q%240)%5=1 := by simpa only [Nat.mod_mod_of_dvd q (by decide : 5 ∣ 240)] using h5
    have hCRT : ∀ t : Fin 240, t.val%3=2 → t.val%16=1 → t.val%5=1 → t.val=161 := by
      decide +kernel
    exact ⟨hqLarge,hCRT ⟨q%240,Nat.mod_lt _ (by decide)⟩ hr3 hr16 hr5⟩
  have hx3 : x%3=1 := by
    have hxMod : x ≡ 1 [MOD 3] := by
      change p^(8*v) ≡ 1 [MOD 3]
      simpa only [one_pow] using (show p ≡ 1 [MOD 3] from hp3).pow (8*v)
    exact hxMod
  have hb3 : b%3=1 := by
    have hd : 3 ∣ x-1 := ⟨x/3,by omega⟩
    have hprod := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd x) (x^2+1)
    have hRem := Nat.mod_eq_zero_of_dvd hprod
    rw [hB]
    unfold fifthFactor
    omega
  have qMod3 (q : ℕ) (hq : q ∈ b.primeFactors) : q%3=2 := by
    have h := (hEach q hq).2
    have hs := Nat.mod_mod_of_dvd q (by decide : 3 ∣ 240)
    omega
  obtain ⟨he,hCount⟩ := layer_even hb hb3 hbs qMod3
  have hB25 : 25 ∣ b.totient := by
    rw [squarefree_totient (by omega : 0 < b) hbs]
    have hD := Finset.prod_dvd_prod_of_dvd (s := b.primeFactors) (fun _ => (5 : ℕ)) (fun q => q-1)
      (fun q hq => by
        have h := (hEach q hq).2
        have he := Nat.mod_mod_of_dvd q (by decide : 5 ∣ 240)
        exact ⟨q/5,by omega⟩)
    rw [Finset.prod_const] at hD
    exact (Nat.pow_dvd_pow 5 hCount).trans hD
  have hP25 := base_mod_25 hp hu hu5 hp5 hPhi (hB25.trans (Nat.totient_dvd_of_dvd hBM))
  exact ⟨hbs,he,hCount,hP25,hEach⟩

/-- The removed layer has precisely two primes, each 161 modulo 240. -/
def H1 : Prop := ∀ p u : ℕ, p.Prime → p%8=3 → 11 ≤ p → 0 < u → ¬ 3 ∣ u → 5 ∣ u → p%5=2 →
  let m := (p^(8*u)+1)/2
  let b := fiveLayer p u
  Squarefree m → u.Coprime m →
  (∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ u → l ∣ m.totient) →
  (∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ u → l-1 ∣ 8*u → l ≠ p → (3*p)%l=1) →
  p%25=17 → Squarefree b → (∀ q ∈ b.primeFactors, p < q ∧ q%240=161) →
  b.primeFactors.card=2 → ¬ IsTerm (p^(8*u))

/-- The removed layer has at least four primes, each 161 modulo 240. -/
def H2 : Prop := ∀ p u : ℕ, p.Prime → p%8=3 → 11 ≤ p → 0 < u → ¬ 3 ∣ u → 5 ∣ u → p%5=2 →
  let m := (p^(8*u)+1)/2
  let b := fiveLayer p u
  Squarefree m → u.Coprime m →
  (∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ u → l ∣ m.totient) →
  (∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ u → l-1 ∣ 8*u → l ≠ p → (3*p)%l=1) →
  p%25=17 → Squarefree b → (∀ q ∈ b.primeFactors, p < q ∧ q%240=161) →
  Even b.primeFactors.card → 4 ≤ b.primeFactors.card → ¬ IsTerm (p^(8*u))

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hOne hTwo p u hp hp8 hp11 hu hu3 hu5 hp5
  dsimp only
  intro hs hCop hDiv hMod ht
  obtain ⟨hb,he,hCount,hP25,hEach⟩ := layer_conditions hp hp8 hp11 hu hu5 hp5 hs ht
  by_cases hTwoPrimes : (fiveLayer p u).primeFactors.card=2
  · exact hOne p u hp hp8 hp11 hu hu3 hu5 hp5 hs hCop hDiv hMod hP25 hb hEach hTwoPrimes ht
  · have hFour : 4 ≤ (fiveLayer p u).primeFactors.card := by
      obtain ⟨j,hj⟩ := he
      omega
    exact hTwo p u hp hp8 hp11 hu hu3 hu5 hp5 hs hCop hDiv hMod hP25 hb hEach he hFour ht

end OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H2_R1_H1_R1

