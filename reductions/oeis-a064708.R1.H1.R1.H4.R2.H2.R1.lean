import OMAReductions.R_oeis_a064708_R1_H1_R1_H4_R2

-- Reduction oeis-a064708.R1.H1.R1.H4.R2.H2.R1 of step oeis-a064708.R1.H1.R1.H4.R2.H2
-- Credit: @minimumnz

namespace OMA.R_oeis_a064708_R1_H1_R1_H4_R2_H2_R1
open Finset OMA.R_oeis_a064708_R1

/- Write the free exponent as e = 12k+1. Factoring a geometric sum
at the least prime of e forces primality of e. A second obstruction
comes from two known prime divisors of one of the nine terms.
If the term has no third prime factor, its residue must lie in a
small set containing p*q and closed under multiplication by p and q.
The 22 certificates leave only 72 and 35 classes modulo 1155,
respectively, before testing primality of the free exponent. -/
lemma sum_pow {x : ℕ} (hx : 2 ≤ x) (t : ℕ) :
    (∑ i ∈ range t, x^i)*(x-1)+1 = x^t := by
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ x)] using geom_sum_mul_add (x-1) t

lemma growth_sum {x t : ℕ} (hx : 2 ≤ x) (ht : 2 ≤ t) :
    1 < ∑ i ∈ range t, x^i := by
  have e := sum_pow hx t
  have h : x^2 ≤ x^t := Nat.pow_le_pow_right (by omega) ht
  by_contra! ha
  have aux := Nat.mul_le_mul_right (x-1) ha
  have := (show x < x^2 by nlinarith)
  rw [one_mul] at aux; omega

lemma prime_index {b p e : ℕ} (base : b = 2 ∧ p = 3 ∨ b = 3 ∧ p = 2)
    (he : 13 ≤ e) (hr : e%12=1) (hc : (p*(b^e-1)).primeFactors.card = 2) : e.Prime := by
  by_contra hn
  let l := e.minFac
  let u := e/l
  have lp : l.Prime := Nat.minFac_prime (by omega)
  have l2 := lp.two_le
  have ul : l ≤ u := Nat.minFac_le_div (by omega) hn
  have ul' : u*l = e := Nat.div_mul_cancel (Nat.minFac_dvd _)
  have bx : 2 ≤ b := by omega
  have pp : p.Prime := by rcases base with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have bl : 2 ≤ b^u := le_trans bx (Nat.le_self_pow (by omega) b)
  let A := ∑ i ∈ range u, b^i
  let B := ∑ i ∈ range l, (b^u)^i
  have ag : 1 < A := growth_sum bx (by omega)
  have bg : 1 < B := growth_sum bl l2
  have ha : A*(b-1)+1 = b^u := sum_pow bx u
  have hb : B*(b^u-1)+1 = b^e := by rw [← ul',pow_mul]; exact sum_pow bl l
  have hprod : B*A*(b-1)+1 = b^e := by
    rw [mul_assoc B A,show A*(b-1)=b^u-1 by omega]
    exact hb
  have np : ¬ p ∣ B*A := by
    obtain ⟨s,hs⟩ : ∃ s, e = 2*s+1 := ⟨e/2,by omega⟩
    rcases base with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have m : 2^e ≡ 2 [MOD 3] := by
        rw [hs,pow_succ,pow_mul]
        simpa using ((show 2^2 ≡ 1 [MOD 3] by decide).pow s).mul_right 2
      change 2^e%3 = 2%3 at m
      omega
    · have m : 3^e ≡ 3 [MOD 4] := by
        rw [hs,pow_succ,pow_mul]
        simpa using ((show 3^2 ≡ 1 [MOD 4] by decide).pow s).mul_right 3
      change 3^e%4 = 3%4 at m
      omega
  obtain ⟨q,hq,hqa⟩ := Nat.exists_prime_and_dvd ag.ne'
  obtain ⟨w,hw,hwb⟩ := Nat.exists_prime_and_dvd bg.ne'
  have qd := hqa.trans (dvd_mul_left A B)
  have wd := hwb.trans (dvd_mul_right B A)
  have dd : B*A ∣ p*(b^e-1) := dvd_mul_of_dvd_right
    (by rw [← hprod,Nat.add_sub_cancel]; exact dvd_mul_right _ _) _
  obtain ⟨j,k,_,_,form⟩ := two_prime_form pp hq (fun eq => np (eq.symm ▸ qd))
    (dvd_mul_right _ _) (qd.trans dd) hc
  have vw := wd.trans dd
  rw [form] at vw
  rcases hw.dvd_mul.mp vw with d|d
  · have := (Nat.prime_dvd_prime_iff_eq hw pp).mp (hw.dvd_of_dvd_pow d)
    exact np (this ▸ wd)
  have eq := (Nat.prime_dvd_prime_iff_eq hw hq).mp (hw.dvd_of_dvd_pow d)
  subst w
  have mq : b^u ≡ 1 [MOD q] := by
    rw [←ha]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hqa (b-1))).add_right 1
  have eql : B ≡ l [MOD q] := by
    simpa [B] using Nat.ModEq.sum (s := range l) (fun i _ => mq.pow i)
  have ql : q = l := (Nat.prime_dvd_prime_iff_eq hq lp).mp ((eql.dvd_iff dvd_rfl).mp hwb)
  have cp : u.Coprime (q-1) := by
    apply Nat.coprime_of_dvd'
    intro z hz zu zq
    have lm : l ≤ z := Nat.minFac_le_of_dvd hz.two_le
      (zu.trans (by rw [←ul'];exact dvd_mul_right _ _))
    have := Nat.le_of_dvd (by omega : 0 < q-1) zq
    omega
  let _ : Fact q.Prime := ⟨hq⟩
  have eq1 : (b : ZMod q)^u = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr mq
  have nz : (b : ZMod q) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by omega : u ≠ 0)] at eq1
    exact zero_ne_one eq1
  have hor := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one eq1)
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz))
  rw [cp.gcd_eq_one,Nat.dvd_one] at hor
  have eqb : (b : ZMod q) = 1 := by simpa [hor] using pow_orderOf_eq_one (b : ZMod q)
  have u1 : 1 ≡ b [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using eqb.symm)
  have le := Nat.le_of_dvd (by omega : 0 < b-1) ((Nat.modEq_iff_dvd' (by omega : 1 ≤ b)).mp u1)
  have ld : l ∣ e := Nat.minFac_dvd e
  have ltwo : l=2 := by omega
  rw [ltwo] at ld
  omega
lemma closed (p q M : ℕ) (S : List ℕ) (s : p*q%M ∈ S)
    (c : S.all fun x => decide (x*p%M ∈ S ∧ x*q%M ∈ S))
    (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k) : p^j*q^k%M ∈ S := by
  simp only [List.all_eq_true,decide_eq_true_eq] at c
  induction j,hj using Nat.le_induction with
  | base =>
    induction k,hk using Nat.le_induction with
    | base => simpa using s
    | succ k hk ih =>
      rw [pow_succ q,←mul_assoc,Nat.mul_mod]
      simpa [Nat.mul_mod] using (c _ ih).2
  | succ j hj ih =>
    rw [pow_succ,mul_right_comm,Nat.mul_mod]
    simpa [Nat.mul_mod] using (c _ ih).1

lemma coset {X D t r k : ℕ} (e : 6 * X^(r+t) ≡ 6 * X^r [MOD D]) (hr : k%t=r) :
    6 * X^k ≡ 6 * X^r [MOD D] := by
  suffices ∀ j : ℕ, 6*X^(r+t*j) ≡ 6*X^r [MOD D] from by
    have a := this (k/t)
    rwa [←hr,Nat.mod_add_div,hr] at a
  intro j
  induction j with
  | zero => simp [Nat.ModEq]
  | succ j ih =>
    rw [Nat.mul_succ,←add_assoc,pow_add,←mul_assoc]
    exact (ih.mul_right _).trans (by rwa [mul_assoc,← pow_add])

lemma hit {b k : ℕ}
    (run : ∀ i < 9, (6*(b^12)^k-5+i).primeFactors.card = 2)
    (t r p q i M D : ℕ) (S : List ℕ)
    (a : Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧ i < 9 ∧ 0 < b ∧
      6*(b^12)^(r+t)%D = 6*(b^12)^r%D ∧ p ∣ D ∧ q ∣ D ∧ M ∣ D ∧
      p ∣ 6*(b^12)^r-5+i ∧ q ∣ 6*(b^12)^r-5+i ∧
      (6*(b^12)^r-5+i)%M ∉ S ∧ p*q%M ∈ S ∧
      (S.all fun x => decide (x*p%M ∈ S ∧ x*q%M ∈ S))) : k%t ≠ r := by
  intro h
  obtain ⟨hp,hq,hpq,hi,hb,per,dp,dq,dm,vp,vq,miss,base,cl⟩ := a
  have e : 6*(b^12)^k ≡ 6*(b^12)^r [MOD D] := coset per h
  have e' : 6*(b^12)^k-5+i ≡ 6*(b^12)^r-5+i [MOD D] := by
    apply Nat.ModEq.add_right
    apply Nat.ModEq.add_right_cancel' 5
    have : 0 < (b^12)^k := by positivity
    have : 0 < (b^12)^r := by positivity
    rwa [Nat.sub_add_cancel (by omega : 5 ≤ 6*(b^12)^k),
         Nat.sub_add_cancel (by omega : 5 ≤ 6*(b^12)^r)]
  obtain ⟨j,l,hj,hl,form⟩ := two_prime_form hp hq hpq ((e'.dvd_iff dp).mpr vp)
    ((e'.dvd_iff dq).mpr vq) (run i hi)
  apply miss
  rw [← show (6*(b^12)^k-5+i)%M = _ from e'.of_dvd dm,form]
  exact closed p q M S base cl j l hj hl

def H1 : Prop := ∀ k : ℕ, (12*k+1).Prime → k%105 ∈ ([0, 15, 34, 40, 55, 64, 69, 70, 75, 85, 90, 99] : List ℕ) →
    k%11 ∈ ([0, 1, 6, 7, 8, 9] : List ℕ) →
    ¬ ∀ i < 9, (6*(2^12)^k-5+i).primeFactors.card = 2

set_option maxHeartbeats 3000000 in
lemma branch2 (k : ℕ) (hk : 0 < k) (no : H1)
    (run : ∀ i < 9, (6*(2^12)^k-5+i).primeFactors.card = 2) : False := by
  have u : 2^12 ≤ (2^12)^k := Nat.le_self_pow (by omega) _
  have ep : (12*k+1).Prime := by
    apply prime_index (b := 2) (p := 3) (by decide) (by omega) (by omega)
    rw [pow_succ,pow_mul,show 3*((2^12)^k*2-1) = 6*(2^12)^k-5+2 by omega]
    exact run _ (by decide : 2 < 9)
  have h0 := hit run 3 2 2 19 1 24 456 [2, 4, 8, 14, 16] (by decide +kernel)
  have h1 := hit run 5 1 2 11 3 20 220 [2, 4, 8, 12, 16] (by decide +kernel)
  have h2 := hit run 5 3 7 11 6 40 3080 [1, 7, 9, 11, 13, 19, 23, 37] (by decide +kernel)
  have h3 := hit run 7 2 2 29 1 16 464 [0, 2, 4, 8, 10] (by decide +kernel)
  have h4 := hit run 7 3 7 29 6 49 1421 [0, 7] (by decide +kernel)
  have h5 := hit run 11 2 5 23 4 56 6440 [1, 3, 5, 9, 13, 15, 19, 23, 25, 27, 39, 45] (by decide +kernel)
  have h6 := hit run 11 3 2 23 3 32 736 [0, 2, 4, 8, 14, 16, 24, 28] (by decide +kernel)
  have h7 := hit run 11 4 2 23 1 64 1472 [0, 2, 4, 8, 14, 16, 28, 32, 34, 46, 48, 56] (by decide +kernel)
  have h8 := hit run 11 5 2 67 7 160 10720 [2, 4, 8, 12, 16, 18, 24, 32, 36, 48, 56, 64, 72, 86, 96, 108, 112, 128, 134, 144] (by decide +kernel)
  have h9 := hit run 35 14 2 211 1 24 5064 [2, 4, 8, 14, 16] (by decide +kernel)
  have h10 := hit run 35 19 5 71 4 25 1775 [0, 5] (by decide +kernel)
  have m5 : k%5 ≠ 2 := by
    intro eq
    have d : 5 ∣ 12*k+1 := by omega
    rcases (Nat.dvd_prime ep).mp d with h|h <;> omega
  have m7 : k%7 ≠ 4 := by
    intro eq
    have d : 7 ∣ 12*k+1 := by omega
    rcases (Nat.dvd_prime ep).mp d with h|h <;> omega
  have m11 : k%11 ≠ 10 := by
    intro eq
    have d : 11 ∣ 12*k+1 := by omega
    rcases (Nat.dvd_prime ep).mp d with h|h <;> omega
  apply no k ep _ _ run
  · have sieve : ∀ i : Fin 105, i.val%3 ≠ 2 → i.val%5 ≠ 1 → i.val%5 ≠ 3 → i.val%7 ≠ 2 → i.val%7 ≠ 3 → i.val%35 ≠ 14 → i.val%35 ≠ 19 → i.val%5 ≠ 2 → i.val%7 ≠ 4 →
        i.val ∈ ([0, 15, 34, 40, 55, 64, 69, 70, 75, 85, 90, 99] : List ℕ) := by decide +kernel
    apply sieve ⟨k%105,Nat.mod_lt _ (by decide)⟩
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 3 ∣ 105)] using h0
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 5 ∣ 105)] using h1
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 5 ∣ 105)] using h2
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 7 ∣ 105)] using h3
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 7 ∣ 105)] using h4
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 35 ∣ 105)] using h9
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 35 ∣ 105)] using h10
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 5 ∣ 105)] using m5
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 7 ∣ 105)] using m7
  · have sieve : ∀ i : Fin 11, i.val%11 ≠ 2 → i.val%11 ≠ 3 → i.val%11 ≠ 4 → i.val%11 ≠ 5 → i.val%11 ≠ 10 →
        i.val ∈ ([0, 1, 6, 7, 8, 9] : List ℕ) := by decide +kernel
    apply sieve ⟨k%11,Nat.mod_lt _ (by decide)⟩
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 11 ∣ 11)] using h5
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 11 ∣ 11)] using h6
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 11 ∣ 11)] using h7
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 11 ∣ 11)] using h8
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 11 ∣ 11)] using m11

def H2 : Prop := ∀ k : ℕ, (12*k+1).Prime → k%105 ∈ ([0, 40, 70, 75, 85] : List ℕ) →
    k%11 ∈ ([0, 1, 2, 5, 7, 8, 9] : List ℕ) →
    ¬ ∀ i < 9, (6*(3^12)^k-5+i).primeFactors.card = 2

set_option maxHeartbeats 3000000 in
lemma branch3 (k : ℕ) (hk : 0 < k) (no : H2)
    (run : ∀ i < 9, (6*(3^12)^k-5+i).primeFactors.card = 2) : False := by
  have u : 3^12 ≤ (3^12)^k := Nat.le_self_pow (by omega) _
  have ep : (12*k+1).Prime := by
    apply prime_index (b := 3) (p := 2) (by decide) (by omega) (by omega)
    rw [pow_succ,pow_mul,show 2*((3^12)^k*3-1) = 6*(3^12)^k-5+3 by omega]
    exact run _ (by decide : 3 < 9)
  have h0 := hit run 3 2 2 19 1 36 684 [2, 4, 8, 16, 20, 28, 32] (by decide +kernel)
  have h1 := hit run 5 1 7 11 6 363 2541 [11, 44, 77, 110, 121, 143, 176, 209, 242, 275, 308, 341] (by decide +kernel)
  have h2 := hit run 5 3 3 31 2 9 279 [0, 3] (by decide +kernel)
  have h3 := hit run 5 4 3 11 8 36 396 [3, 9, 27, 33] (by decide +kernel)
  have h4 := hit run 7 2 7 29 6 49 1421 [0, 7] (by decide +kernel)
  have h5 := hit run 7 3 3 43 8 63 2709 [3, 9, 18, 27, 36, 45, 54] (by decide +kernel)
  have h6 := hit run 7 6 2 29 1 117 6786 [1, 2, 4, 8, 11, 16, 22, 29, 32, 44, 53, 58, 59, 64, 73, 85, 88, 95, 101, 106, 109, 113, 115, 116] (by decide +kernel)
  have h7 := hit run 11 3 5 23 4 63 7245 [1, 5, 8, 11, 23, 25, 38, 40, 52, 55, 58, 62] (by decide +kernel)
  have h8 := hit run 11 4 3 23 2 36 828 [3, 9, 27, 33] (by decide +kernel)
  have h9 := hit run 11 6 2 23 1 252 5796 [2, 4, 8, 16, 22, 32, 44, 46, 50, 64, 88, 92, 100, 116, 128, 142, 148, 172, 176, 184, 200, 212, 232, 242] (by decide +kernel)
  have h10 := hit run 21 15 3 127 2 9 1143 [0, 3] (by decide +kernel)
  have m5 : k%5 ≠ 2 := by
    intro eq
    have d : 5 ∣ 12*k+1 := by omega
    rcases (Nat.dvd_prime ep).mp d with h|h <;> omega
  have m7 : k%7 ≠ 4 := by
    intro eq
    have d : 7 ∣ 12*k+1 := by omega
    rcases (Nat.dvd_prime ep).mp d with h|h <;> omega
  have m11 : k%11 ≠ 10 := by
    intro eq
    have d : 11 ∣ 12*k+1 := by omega
    rcases (Nat.dvd_prime ep).mp d with h|h <;> omega
  apply no k ep _ _ run
  · have sieve : ∀ i : Fin 105, i.val%3 ≠ 2 → i.val%5 ≠ 1 → i.val%5 ≠ 3 → i.val%5 ≠ 4 → i.val%7 ≠ 2 → i.val%7 ≠ 3 → i.val%7 ≠ 6 → i.val%21 ≠ 15 → i.val%5 ≠ 2 → i.val%7 ≠ 4 →
        i.val ∈ ([0, 40, 70, 75, 85] : List ℕ) := by decide +kernel
    apply sieve ⟨k%105,Nat.mod_lt _ (by decide)⟩
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 3 ∣ 105)] using h0
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 5 ∣ 105)] using h1
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 5 ∣ 105)] using h2
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 5 ∣ 105)] using h3
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 7 ∣ 105)] using h4
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 7 ∣ 105)] using h5
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 7 ∣ 105)] using h6
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 21 ∣ 105)] using h10
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 5 ∣ 105)] using m5
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 7 ∣ 105)] using m7
  · have sieve : ∀ i : Fin 11, i.val%11 ≠ 3 → i.val%11 ≠ 4 → i.val%11 ≠ 6 → i.val%11 ≠ 10 →
        i.val ∈ ([0, 1, 2, 5, 7, 8, 9] : List ℕ) := by decide +kernel
    apply sieve ⟨k%11,Nat.mod_lt _ (by decide)⟩
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 11 ∣ 11)] using h7
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 11 ∣ 11)] using h8
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 11 ∣ 11)] using h9
    · simpa only [Nat.mod_mod_of_dvd k (by decide : 11 ∣ 11)] using m11

theorem main : H1 → H2 → OMA.R_oeis_a064708_R1_H1_R1_H4_R2.H2 := by
  intro h1 h2 a b ha hb e ne run
  rcases e with rfl|rfl
  · apply branch3 (b/12) (by omega) h2
    rw [show b = 12*(b/12)+1 by omega, pow_succ 3 (12*(b/12)), pow_mul,
      show 2^1*((3^12)^(b/12)*3)=6*(3^12)^(b/12) by ring] at run
    exact run
  · apply branch2 (a/12) (by omega) h1
    rw [show a = 12*(a/12)+1 by omega, pow_succ 2 (12*(a/12)), pow_mul,
      show (2^12)^(a/12)*2*3^1=6*(2^12)^(a/12) by ring] at run
    exact run

end OMA.R_oeis_a064708_R1_H1_R1_H4_R2_H2_R1
