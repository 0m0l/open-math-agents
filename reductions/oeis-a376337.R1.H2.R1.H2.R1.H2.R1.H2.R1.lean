import OMAReductions.R_oeis_a376337_R1_H2_R1_H2_R1_H2_R1

-- Original submission by TheBeems in #233669. Source before individual review:
-- https://github.com/lefttosolve2/open-math-agents/blob/e5fc4584bf74b3ebc4c1905ef3002656b91bbea4/reductions/oeis-a376337.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean
/-!
For an index of the form two to the k times an odd number, the order
modulo every prime divisor of the companion contains two to the k+4.
The totient is therefore divisible by a higher power of two than the
nonconstant term in the totient equation. This fixes the exact two-part
of three times the base minus one, and separates the two index parities.
-/
namespace OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a376337
open Finset
open scoped BigOperators

-- Reuse the totient identity from the parent reduction, PR #231939.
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

private theorem squarefree_totient {m : ℕ} (hm : 0 < m) (hs : Squarefree m) :
    m.totient = ∏ q ∈ m.primeFactors, (q-1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
    Nat.div_self hm, one_mul]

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

private theorem two_part {u : ℕ} (h : 0 < u) : ∃ k s : ℕ, u=2^k*s ∧ Odd s := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    rcases Nat.even_or_odd u with he | ho
    · obtain ⟨j,hj⟩ := he
      have hEq : u=2*j := by omega
      obtain ⟨k,s,hks,hs⟩ := ih j (by omega) (by omega)
      refine ⟨k+1,s,?_,hs⟩
      rw [hEq,hks,pow_succ]
      ring
    · exact ⟨0,u,by simp,ho⟩

private theorem index_exp {u k s : ℕ} (hu : u=2^k*s) : 8*u=2^(k+3)*s := by
  rw [hu,pow_add]
  ring

private theorem factor_order {p u k s m q : ℕ}
    (hu : u=2^k*s) (hm : 2*m=p^(8*u)+1) (hmOdd : Odd m) (hq : q ∈ m.primeFactors) :
    2^(k+4) ∣ q-1 := by
  have hPrime := Nat.prime_of_mem_primeFactors hq
  have hqD := Nat.dvd_of_mem_primeFactors hq
  have hq2 : q ≠ 2 := fun h => hmOdd.not_two_dvd_nat (h ▸ hqD)
  have : Fact q.Prime := ⟨hPrime⟩
  let z := (p : ZMod q)^s
  have hD : q ∣ p^(8*u)+1 := hm ▸ dvd_mul_of_dvd_right hqD 2
  have hZ := (ZMod.natCast_eq_zero_iff (p^(8*u)+1) q).mpr hD
  push_cast at hZ
  have hPow : z^(2^(k+3)) = -1 := by
    have h := eq_neg_of_add_eq_zero_left hZ
    unfold z
    rwa [← pow_mul,mul_comm s (2^(k+3)),← index_exp hu]
  have hNZ : z ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by positivity : 2^(k+3) ≠ 0)] at hPow
    exact (neg_ne_zero.mpr one_ne_zero) hPow.symm
  have hSign : (-1 : ZMod q) ≠ 1 := by
    intro he
    have hTwo : (2 : ZMod q) = 0 := by linear_combination -he
    have hD := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using hTwo)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hPrime Nat.prime_two).mp hD)
  have hSquare : z^(2^(k+4))=1 := by
    rw [show k+4=k+3+1 by omega, pow_succ (2 : ℕ), pow_mul, hPow]
    ring
  obtain ⟨j,hj,hOrd⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hSquare)
  have hNo : ¬ j ≤ k+3 := by
    intro h
    have hDvd : orderOf z ∣ 2^(k+3) := hOrd.symm ▸ Nat.pow_dvd_pow 2 h
    exact hSign (hPow.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hDvd))
  have hE : orderOf z=2^(k+4) := hOrd.trans (congrArg (fun n => (2 : ℕ)^n) (by omega))
  exact hE ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hNZ)

private theorem eighth_mod_sixty_four {p : ℕ} (h : p%8=3) : p^8%64=33 := by
  have hCert : ∀ r : Fin 64, r.val%8=3 → r.val^8%64=33 := by decide
  have hRem : (p%64)%8=3 := by
    simpa only [Nat.mod_mod_of_dvd p (by decide : 8 ∣ 64)] using h
  rw [Nat.pow_mod]
  exact hCert ⟨p%64,Nat.mod_lt _ (by decide)⟩ hRem

private theorem exact_power_two {p : ℕ} (hp : p%8=3) (k : ℕ) :
    ∃ w : ℕ, Odd w ∧ p^(2^(k+3))=1+2^(k+5)*w := by
  induction k with
  | zero =>
    have h := eighth_mod_sixty_four hp
    refine ⟨2*(p^8/64)+1,⟨p^8/64,by ring⟩,?_⟩
    change p^8=1+32*(2*(p^8/64)+1)
    omega
  | succ k ih =>
    obtain ⟨w,hw,he⟩ := ih
    let v := w+2^(k+4)*w^2
    have hEven : Even (2^(k+4)*w^2) := by
      refine ⟨2^(k+3)*w^2,?_⟩
      rw [show k+4=k+3+1 by omega, pow_succ (2 : ℕ)]
      ring
    have hv : Odd v := hw.add_even hEven
    refine ⟨v,hv,?_⟩
    have hExp : (2 : ℕ)^(k+1+3)=2^(k+3)*2 := by rw [show k+1+3=k+3+1 by omega,pow_succ]
    have hDouble : (2 : ℕ)^(k+1+5)=2^(k+5)*2 := by rw [show k+1+5=k+5+1 by omega,pow_succ]
    have hHalf : (2 : ℕ)^(k+5)=2^(k+4)*2 := by rw [show k+5=k+4+1 by omega,pow_succ]
    change p^(2^(k+1+3))=1+2^(k+1+5)*v
    rw [hExp,pow_mul,he,hDouble,hHalf]
    dsimp [v]
    ring

private theorem power_coefficient (d v s : ℕ) (hd : Even d) (hv : Odd v) :
    ∃ w : ℕ, (1+d*v)^s=1+d*w ∧ w%2=s%2 := by
  have hV := Nat.odd_iff.mp hv
  obtain ⟨e,he⟩ := hd
  induction s with
  | zero => exact ⟨0,by simp⟩
  | succ s ih =>
    obtain ⟨w,hw,hPar⟩ := ih
    have hEven : (d*w*v)%2=0 := Nat.even_iff.mp ⟨e*w*v,by rw [he]; ring⟩
    refine ⟨w+v+d*w*v,?_,?_⟩
    · rw [pow_succ,hw]
      ring
    · omega

private theorem odd_power_coefficient {p u k s : ℕ} (hp : p%8=3)
    (hu : u=2^k*s) (hs : Odd s) : ∃ w : ℕ, Odd w ∧ p^(8*u)=1+2^(k+5)*w := by
  obtain ⟨v,hv,he⟩ := exact_power_two hp k
  have hEven : Even ((2 : ℕ)^(k+5)) := by
    refine ⟨2^(k+4),?_⟩
    rw [show k+5=k+4+1 by omega,pow_succ]
    ring
  obtain ⟨w,hEq,hPar⟩ := power_coefficient _ _ s hEven hv
  refine ⟨w,Nat.odd_iff.mpr (hPar.trans (Nat.odd_iff.mp hs)),?_⟩
  rw [index_exp hu,pow_mul,he,hEq]

private theorem totient_two_part {m k : ℕ} (hm : 0 < m) (hs : Squarefree m)
    (hCard : 4 ≤ m.primeFactors.card) (hDvd : ∀ q ∈ m.primeFactors, 2^(k+4) ∣ q-1) :
    2^(k+7) ∣ 2*m.totient := by
  have hPhi : (2^(k+4))^m.primeFactors.card ∣ m.totient := by
    rw [squarefree_totient hm hs]
    simpa only [Finset.prod_const] using
      Finset.prod_dvd_prod_of_dvd (s := m.primeFactors) (fun _ => (2 : ℕ)^(k+4))
        (fun q => q-1) hDvd
  have hL : k+7 ≤ (k+4)*m.primeFactors.card+1 := by
    have := Nat.mul_le_mul_left (k+4) hCard
    omega
  have hPow : (2 : ℕ)^((k+4)*m.primeFactors.card+1)=2*(2^(k+4))^m.primeFactors.card := by
    rw [pow_succ,pow_mul,mul_comm]
  exact (Nat.pow_dvd_pow 2 hL).trans (hPow.symm ▸ Nat.mul_dvd_mul_left 2 hPhi)

private theorem base_two_part {p u m k w : ℕ} (hp : p%4=3) (hu : 0 < u)
    (hPower : p^(8*u)=1+2^(k+5)*w) (hw : Odd w)
    (hPhi : 2*m.totient=(p-1)*p^(8*u-1)+2) (hBig : 2^(k+7) ∣ 2*m.totient) :
    2^(k+6) ∣ 3*p-1 ∧ ¬ 2^(k+7) ∣ 3*p-1 := by
  let c := (p-1)*(p^(8*u)-1)
  let b := 3*p-1
  have hpPos : 0 < p := by omega
  have hPow : p^(8*u)=p*p^(8*u-1) := by
    conv_lhs => rw [show 8*u=8*u-1+1 by omega,pow_succ]
    rw [mul_comm]
  have hProd : (p-1)*p^(8*u)=c+(p-1) := by
    have hPos : 1 ≤ p^(8*u) := Nat.succ_le_of_lt (by positivity)
    dsimp [c]
    calc
      _ = (p-1)*((p^(8*u)-1)+1) := by rw [Nat.sub_add_cancel hPos]
      _ = _ := by ring
  have hIdent : p*(2*m.totient)=c+b := by
    calc
      _ = (p-1)*p^(8*u)+2*p := by rw [hPhi,hPow]; ring
      _ = _ := by rw [hProd]; dsimp [b]; omega
  let t := (p-1)/2
  have hT : p-1=2*t := by dsimp [t]; omega
  have htOdd : Odd t := Nat.odd_iff.mpr (by dsimp [t]; omega)
  have hSub : p^(8*u)-1=2^(k+5)*w := by omega
  have hCorr : c=2^(k+6)*(t*w) := by
    dsimp [c]
    rw [hT,hSub,show k+6=k+5+1 by omega,pow_succ (2 : ℕ)]
    ring
  have hBigSum : 2^(k+7) ∣ c+b := hIdent ▸ dvd_mul_of_dvd_right hBig p
  have hSmallSum := (Nat.pow_dvd_pow 2 (show k+6 ≤ k+7 by omega)).trans hBigSum
  change 2^(k+6) ∣ b ∧ ¬ 2^(k+7) ∣ b
  constructor
  · have hCorrD : 2^(k+6) ∣ c := ⟨t*w,hCorr⟩
    have h := Nat.dvd_sub hSmallSum hCorrD
    rwa [show c+b-c=b by omega] at h
  · intro hb
    have h := Nat.dvd_sub hBigSum hb
    rw [show c+b-b=c by omega] at h
    obtain ⟨j,hj⟩ := h
    rw [hCorr, show (2 : ℕ)^(k+7) = 2^(k+6) * 2 from pow_succ 2 (k+6),
      mul_assoc ((2 : ℕ)^(k+6)) 2 j] at hj
    exact (htOdd.mul hw).not_two_dvd_nat ⟨j,mul_left_cancel₀ (show (2 : ℕ)^(k+6) ≠ 0 by positivity) hj⟩

private theorem odd_index_residue {p u k s : ℕ} (hp : 0 < p) (hu : u=2^k*s) (hOdd : Odd u)
    (hD : 2^(k+6) ∣ 3*p-1) (hNo : ¬ 2^(k+7) ∣ 3*p-1) : p%128=107 := by
  have hk : k=0 := by
    by_contra h
    exact hOdd.not_two_dvd_nat (hu.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 h) s)
  subst k
  obtain ⟨j,hj⟩ := hD
  change 3*p-1=64*j at hj
  have hJ : j%2≠0 := by
    intro h
    exact hNo ⟨j/2,by change 3*p-1=128*(j/2); omega⟩
  have hMod : (3*p)%128=65 := by omega
  omega

private theorem even_index_residue {p u k s : ℕ} (hp : 0 < p) (hu : u=2^k*s)
    (hEven : Even u) (hs : Odd s) (hD : 2^(k+6) ∣ 3*p-1) : p%128=43 := by
  have hk : 0 < k := by
    by_contra! h
    have he : u=s := by simpa [show k=0 by omega] using hu
    exact (Nat.not_even_iff_odd.mpr (he.symm ▸ hs)) hEven
  have hD' : 128 ∣ 3*p-1 := (Nat.pow_dvd_pow 2 (show 7 ≤ k+6 by omega)).trans hD
  have hRem := Nat.mod_eq_zero_of_dvd hD'
  have hMod : (3*p)%128=1 := by omega
  omega

private def rules (p u k : ℕ) : Prop :=
  let m := (p^(8*u)+1)/2
  (∃ s : ℕ, u=2^k*s ∧ Odd s) ∧ p%3=1 ∧ Squarefree m ∧ u.Coprime m ∧
  4 ≤ m.primeFactors.card ∧ m.primeFactors.card < 8*u ∧ Even m.primeFactors.card ∧
  (∀ q ∈ m.primeFactors, p < q ∧ q%48=17 ∧ 2^(k+4) ∣ q-1) ∧
  ¬ p ∣ u ∧ 2^(k+6) ∣ 3*p-1 ∧ ¬ 2^(k+7) ∣ 3*p-1 ∧
  (∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ u → l ∣ m.totient) ∧
  (∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ u → l-1 ∣ 8*u → l ≠ p → (3*p)%l=1)

/-- An odd index forces the base to be 107 modulo 128. -/
def H1 : Prop := ∀ p u k : ℕ, p.Prime → p%8=3 → 11 ≤ p → 0 < u → ¬ 3 ∣ u → ¬ 5 ∣ u →
  Odd u → p%128=107 → rules p u k → ¬ IsTerm (p^(8*u))

/-- An even index forces the base to be 43 modulo 128. -/
def H2 : Prop := ∀ p u k : ℕ, p.Prime → p%8=3 → 11 ≤ p → 0 < u → ¬ 3 ∣ u → ¬ 5 ∣ u →
  Even u → p%128=43 → rules p u k → ¬ IsTerm (p^(8*u))

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hOne hTwo p u hp hp8 hp11 hu hu3 hu5
  dsimp only
  intro hs hCop hDiv hMod ht
  let m := (p^(8*u)+1)/2
  change Squarefree m at hs
  change u.Coprime m at hCop
  change (∀ l : ℕ, l.Prime → l ≠ 2 → l ∣ u → l ∣ m.totient) at hDiv
  have hp4 : p%4=3 := by
    have h : (p%8)%4=3 := by rw [hp8]
    simpa only [Nat.mod_mod_of_dvd p (by decide : 4 ∣ 8)] using h
  have hEvenA : Even (8*u) := ⟨4*u,by omega⟩
  obtain ⟨hmOdd,hmEq,hPhi,hGap⟩ := totient_relations hp hp4 (by omega) hEvenA ht
  change 2*m=p^(8*u)+1 at hmEq
  change 2*m.totient=(p-1)*p^(8*u-1)+2 at hPhi
  change 2*m+1=2*m.totient+p^(8*u-1) at hGap
  have hmPos : 0 < m := by omega
  let P := p^(8*u-1)
  have hPrevious : Odd (8*u-1) := ⟨4*u-1,by omega⟩
  have hPower : p^(8*u)=p*P := by
    change p^(8*u)=p*p^(8*u-1)
    rw [← pow_succ' p (8*u-1),show 8*u-1+1=8*u by omega]
  have hProduct : 2*m=p*P+1 := hmEq.trans (congrArg (·+1) hPower)
  have hLarge (q : ℕ) (hq : q ∈ m.primeFactors) : p < q := prime_factor_gt hProduct hGap hq
  obtain ⟨hp3,hThree,hEvenCount⟩ :=
    mod_three_structure hp (by omega) (by omega) (by omega) hPrevious hmEq hmPos hPhi hs hLarge
  have hPCube : p^3 ≤ P := Nat.pow_le_pow_right hp.pos (by omega)
  have hPBig : 27 ≤ P := (Nat.pow_le_pow_left (by omega : 3 ≤ p) 3).trans hPCube
  have hmLarge : 1 < m := by
    have := Nat.mul_le_mul (by omega : 3 ≤ p) hPBig
    omega
  have hNotTwo := support_not_two (by omega : 5 ≤ p) hmPos hs hPCube hProduct hGap hLarge
  have hCount : 4 ≤ m.primeFactors.card := by
    obtain ⟨j,hj⟩ := hEvenCount
    by_contra! h
    have hZero : m.primeFactors.card = 0 := by omega
    have hProd := Nat.prod_primeFactors_of_squarefree hs
    rw [Finset.card_eq_zero.mp hZero,Finset.prod_empty] at hProd
    omega
  have hSupport : p^m.primeFactors.card ≤ m := calc
    _ = ∏ q ∈ m.primeFactors, p := by rw [Finset.prod_const]
    _ ≤ ∏ q ∈ m.primeFactors, q := Finset.prod_le_prod' (fun q hq => (hLarge q hq).le)
    _ = m := Nat.prod_primeFactors_of_squarefree hs
  have hUpper : m.primeFactors.card < 8*u := by
    by_contra! h
    have hMin := (Nat.pow_le_pow_right hp.pos h).trans hSupport
    omega
  obtain ⟨k,s,huPow,hsOdd⟩ := two_part hu
  have hOrder (q : ℕ) (hq : q ∈ m.primeFactors) : 2^(k+4) ∣ q-1 :=
    factor_order huPow hmEq hmOdd hq
  have hFactors (q : ℕ) (hq : q ∈ m.primeFactors) : p < q ∧ q%48=17 ∧ 2^(k+4) ∣ q-1 := by
    have hD : 16 ∣ q-1 := (Nat.pow_dvd_pow 2 (show 4 ≤ k+4 by omega)).trans (hOrder q hq)
    have h16 : q%16=1 := by
      obtain ⟨j,hj⟩ := hD
      have := (Nat.prime_of_mem_primeFactors hq).two_le
      omega
    have hr3 : (q%48)%3=2 := by
      simpa only [Nat.mod_mod_of_dvd q (by decide : 3 ∣ 48)] using hThree q hq
    have hr16 : (q%48)%16=1 := by
      simpa only [Nat.mod_mod_of_dvd q (by decide : 16 ∣ 48)] using h16
    have hCrt : ∀ a : Fin 48, a.val%3=2 → a.val%16=1 → a.val=17 := by decide
    exact ⟨hLarge q hq,hCrt ⟨q%48,Nat.mod_lt _ (by decide)⟩ hr3 hr16,hOrder q hq⟩
  have hNoP : ¬ p ∣ u := by
    intro h
    have hPD := hDiv p hp (by omega) h
    have hD : p ∣ (p-1)*p^(8*u-1)+2 := hPhi ▸ dvd_mul_of_dvd_right hPD 2
    have hPow : p ∣ p^(8*u-1) := dvd_pow_self p (by omega)
    have hTwo := (Nat.dvd_add_right (dvd_mul_of_dvd_right hPow (p-1))).mp hD
    have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hTwo
    omega
  have hBig := totient_two_part hmPos hs hCount hOrder
  obtain ⟨w,hw,hPower⟩ := odd_power_coefficient hp8 huPow hsOdd
  obtain ⟨hBase,hBaseNo⟩ := base_two_part hp4 hu hPower hw hPhi hBig
  have hRules : rules p u k :=
    ⟨⟨s,huPow,hsOdd⟩,hp3,hs,hCop,hCount,hUpper,hEvenCount,hFactors,hNoP,hBase,hBaseNo,hDiv,hMod⟩
  rcases Nat.even_or_odd u with he | ho
  · exact hTwo p u k hp hp8 hp11 hu hu3 hu5 he (even_index_residue hp.pos huPow he hsOdd hBase) hRules ht
  · exact hOne p u k hp hp8 hp11 hu hu3 hu5 ho (odd_index_residue hp.pos huPow ho hBase hBaseNo) hRules ht

end OMA.R_oeis_a376337_R1_H2_R1_H2_R1_H2_R1_H2_R1
