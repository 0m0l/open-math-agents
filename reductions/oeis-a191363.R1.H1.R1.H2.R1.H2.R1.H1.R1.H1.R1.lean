import OMAReductions.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
# Reduction oeis-a191363.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1: drop one square-core prime

In the p = 3, special-exponent-one branch of #293039, remove q^a
exactly from w, leaving b. Put D = 3b² − 2σ(b²) and K = 3b² − qD.
Then D = 1 + K(1 + q + ⋯ + q^(2a−1)), with 0 < K < D. Thus
both q and a are recovered from the shorter cofactor b.

If any prime occurs exactly once in w, we remove such a prime and
obtain a quotient test with q ≥ 47, q ≡ 11 mod 12 and D ≡ 1 mod 96.
Otherwise the remaining cofactor is powerful, and we obtain a
power test with restrictions on every divisor of the recovered
length. Both tests retain the original rank and divisor conditions.

For comparison: the bounded one-prime shortcut of Alekseyev
(arXiv:2601.17832, §3) uses prime factors of a coefficient difference.
Here w has no size bound and a single Euclidean quotient fixes q.
-/

-- Credit: @WahajAB

namespace OMA.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open ArithmeticFunction Finset

private theorem peel {w : ℕ} (hw : 1 < w) :
    ∃ q a b : ℕ, q.Prime ∧ 0 < a ∧ w = b*q^a ∧ ¬q ∣ b ∧
      (a = 1 ∨ 2 ≤ a ∧ ∀ r : ℕ, r.Prime → r ∣ b → r^2 ∣ b) := by
  by_cases h : ∃ q : ℕ, q.Prime ∧ q ∣ w ∧ ¬q^2 ∣ w
  · obtain ⟨q,hq,⟨b,hb⟩,hn⟩ := h
    refine ⟨q,1,b,hq,by decide,by rw [pow_one,mul_comm b,hb],?_,Or.inl rfl⟩
    intro hd
    apply hn
    rw [hb,sq]
    exact Nat.mul_dvd_mul_left q hd
  have hfull (r : ℕ) (hr : r.Prime) (hd : r ∣ w) : r^2 ∣ w := by
    by_contra hn
    exact h ⟨r,hr,hd,hn⟩
  have hw0 : w ≠ 0 := by omega
  let q := w.minFac
  let a := w.factorization q
  let b := w / q^a
  have hq : q.Prime := Nat.minFac_prime hw.ne'
  have hqw : q ∣ w := Nat.minFac_dvd _
  have ha : 0 < a := hq.factorization_pos_of_dvd hw0 hqw
  have he : w = b*q^a := by
    rw [mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self w q).symm
  have hc : q.Coprime b := Nat.coprime_ordCompl hq hw0
  have hn := hq.coprime_iff_not_dvd.mp hc
  refine ⟨q,a,b,hq,ha,he,hn,Or.inr ⟨?_,?_⟩⟩
  · by_contra! hn'
    have hh := hfull q hq hqw
    rw [he,show a=1 by omega,pow_one,sq,mul_comm b q] at hh
    exact hn (Nat.dvd_of_mul_dvd_mul_left hq.pos hh)
  · intro r hr hb
    have hbw : b ∣ w := by rw [he]; exact dvd_mul_right _ _
    have hh := hfull r hr (hb.trans hbw)
    rw [he] at hh
    exact ((hc.symm.of_dvd_left hb).pow 2 a).dvd_of_dvd_mul_right hh

private theorem extract {q e b : ℕ} (hp : q.Prime) (hq : 3 < q)
    (hc : q.Coprime b) (he : 2 ≤ e)
    (h : 2*(sigma 1 (b^2)*sigma 1 (q^e))+1=3*(b^2*q^e)) :
    let D := 3*b^2 - 2*sigma 1 (b^2)
    let K := 3*b^2 % D
    1 < D ∧ 0 < K ∧ 3*b^2 / D = q ∧ 3*b^2 = K+q*D ∧
      D = 1+K*(∑ i ∈ range e, q^i) ∧
      1+(q-1)*((D-1)/K) = q^e := by
  intro D K
  let A := ∑ i ∈ range e, q^i
  let S := sigma 1 (q^e)
  have hs : S = q*A+1 := by
    rw [show S=∑ i ∈ range (e+1), q^i from sigma_one_apply_prime_pow hp,geom_sum_succ]
  have hs' : S = q^e+A := by
    rw [show S=∑ i ∈ range (e+1), q^i from sigma_one_apply_prime_pow hp,geom_sum_succ']
  have ha : 2 ≤ A := by
    have hh : (∑ i ∈ range 2, q^i) ≤ A := sum_le_sum_of_subset (range_mono he)
    rw [geom_sum_succ,geom_sum_succ] at hh
    simp only [range_zero,sum_empty,mul_zero,zero_add,mul_one] at hh
    omega
  have hlt : 2*sigma 1 (b^2) < 3*b^2 := by
    by_contra! hn
    linarith only [Nat.mul_le_mul hn (show q^e ≤ sigma 1 (q^e) by change q^e ≤ S; omega),h]
  have hd : 0 < D := Nat.sub_pos_of_lt hlt
  have hsum : D+2*sigma 1 (b^2)=3*b^2 := Nat.sub_add_cancel hlt.le
  have hi : D + q*D*A = 3*b^2*A+1 := by
    change 2*(sigma 1 (b^2)*S)+1=3*(b^2*q^e) at h
    linarith only [congrArg (S*·) hsum,congrArg (·*D) hs,
      congrArg (·*(3*b^2)) hs',h]
  have hle : q*D ≤ 3*b^2 := by
    by_contra! hn
    have hh := Nat.mul_le_mul_right A (show 3*b^2+1 ≤ q*D from hn)
    linarith only [hh,hi,ha,hd]
  let k := 3*b^2-q*D
  have hk : k+q*D=3*b^2 := Nat.sub_add_cancel hle
  have hkpos : 0 < k := by
    by_contra! hn
    have hh : q ∣ 3*b^2 := ⟨D,by omega⟩
    have ht := Nat.le_of_dvd (by decide : 0 < 3) ((hc.pow_right 2).dvd_of_dvd_mul_right hh)
    omega
  have hid : D = 1+k*A := by linarith only [congrArg (·*A) hk,hi]
  have hkd : k < D := by
    have hh := Nat.mul_le_mul_left k ha
    omega
  have hK : K = k := by
    change 3*b^2%D=k
    rw [←hk,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hkd]
  rw [hK]
  refine ⟨by omega,hkpos,?_,hk.symm,hid,?_⟩
  · rw [←hk,mul_comm q D,Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt hkd,zero_add]
  · have hh : (D-1)/k=A := Nat.div_eq_of_eq_mul_right hkpos (by omega)
    rw [hh,add_comm,mul_comm]
    have hm := geom_sum_mul_add (q-1) e
    rw [Nat.sub_add_cancel hp.one_lt.le] at hm
    exact hm

private theorem classes {q : ℕ} (ho : Odd q) (hn : ¬3 ∣ q) :
    q%12=1 ∨ q%12=5 ∨ q%12=7 ∨ q%12=11 := by
  have ht := Nat.odd_iff.mp ho
  omega

private theorem square12 {q : ℕ} (ho : Odd q) (hn : ¬3 ∣ q) : q^2%12=1 := by
  rw [Nat.pow_mod]
  rcases classes ho hn with h|h|h|h <;> rw [h] <;> decide

private theorem sieve {q a : ℕ} (hp : q.Prime) (ho : Odd q) (hn : ¬3 ∣ q)
    (hs : ∀ d, d ∣ sigma 1 (q^(2*a)) → d%12=1 ∨ d%12=11) :
    ∀ m : ℕ, m ∣ 2*a+1 →
       (q%12 = 1 → m%12 = 1 ∨ m%12 = 11) ∧
       (q%12 = 5 → m%4 = 1) ∧
       (q%12 = 7 → m%6 = 1) := by
  have hgeo (k : ℕ) : (q-1)*(∑ i∈range k,q^i)=q^k-1 := by
    have hh := geom_sum_mul_add (q-1) k
    rw [Nat.sub_add_cancel hp.one_lt.le] at hh
    rw [mul_comm]
    omega
  have hsq : q^2 ≡ 1 [MOD 12] := square12 ho hn
  have hpair (k : ℕ) :
      (∑ i∈range (2*k+1),q^i) ≡ 1+(q+1)*k [MOD 12] := by
    induction k with
    | zero =>
      simp only [mul_zero,zero_add,range_one,sum_singleton,pow_zero,add_zero]
      exact Nat.ModEq.refl _
    | succ k ih =>
      rw [show 2*(k+1)+1=2*k+1+1+1 by omega,geom_sum_succ,geom_sum_succ,
        show ∀ x : ℕ, q*(q*x+1)+1=q^2*x+(q+1) from fun x => by ring,
        show 1+(q+1)*(k+1)=1*(1+(q+1)*k)+(q+1) by ring]
      exact (hsq.mul ih).add_right _
  intro m hm
  have hd : (∑ i∈range m,q^i) ∣ sigma 1 (q^(2*a)) := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.sub_pos_of_lt hp.one_lt)
    rw [sigma_one_apply_prime_pow hp,hgeo,hgeo]
    exact Nat.pow_sub_one_dvd_pow_sub_one q hm
  have hu := hs _ hd
  have hm' : Odd m := by
    obtain ⟨r,hr⟩ := hm
    have hf : Odd (m*r) := by rw [←hr]; exact ⟨a,rfl⟩
    exact (Nat.odd_mul.mp hf).1
  obtain ⟨k,hk⟩ := hm'
  have hq : q ≡ q%12 [MOD 12] := (Nat.mod_mod q 12).symm
  have hh : (∑ i∈range (2*k+1),q^i)%12=(1+(q%12+1)*k)%12 :=
    (hpair k).trans (((hq.add_right 1).mul_right k).add_left 1)
  rw [hk,hh] at hu
  refine ⟨?_,?_,?_⟩ <;> intro h <;> rw [h] at hu <;> omega

private theorem simple {q b D K : ℕ} (hp : q.Prime)
    (hq : q%12=11) (hb : Odd b) (hn : ¬3 ∣ b)
    (hk : 3*b^2 = K+q*D) (hd : D = 1+K*(q+1))
    (hs : ∀ d, d ∣ sigma 1 (q^2) → d%12=1 ∨ d%12=11) :
    47 ≤ q ∧ D%96=1 ∧ K%12=4 := by
  have hbig : 47 ≤ q := by
    have h7 : ¬7 ∣ sigma 1 (q^2) := by
      intro h
      have hh := hs 7 h
      omega
    by_contra! ht
    have h : q=11 ∨ q=23 ∨ q=35 := by omega
    rcases h with h|h|h
    · subst q
      apply h7
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
      decide
    · subst q
      apply h7
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 23)]
      decide
    · subst q
      exact (by decide : ¬Nat.Prime 35) hp
  have hd12 : D%12=1 := by
    have h : (q+1)%12=0 := by omega
    rw [hd,Nat.add_mod,Nat.mul_mod,h,mul_zero]
    decide
  have hk12 : K%12=4 := by
    have h := congrArg (· % 12) hk
    change (3*b^2)%12=(K+q*D)%12 at h
    rw [Nat.mul_mod,square12 hb hn,Nat.add_mod,Nat.mul_mod q D,hq,hd12] at h
    omega
  have hd8 : D%8=1 := by
    obtain ⟨i,hi⟩ : 2 ∣ K := by omega
    obtain ⟨j,hj⟩ : 4 ∣ q+1 := by omega
    have hh : D=1+8*(i*j) := by rw [hd,hi,hj];ring
    omega
  have hb8 : b^2%8=1 := by
    have h := Nat.odd_iff.mp hb
    have he : b%8=1 ∨ b%8=3 ∨ b%8=5 ∨ b%8=7 := by omega
    rw [Nat.pow_mod]
    rcases he with e|e|e|e <;> rw [e] <;> decide
  have hd32 : D%32=1 := by
    rcases (show q%8=3 ∨ q%8=7 by omega) with h3|h7
    · have h : (3*b^2)%8=(K+q*D)%8 := congrArg (· % 8) hk
      rw [Nat.mul_mod,hb8,Nat.add_mod,Nat.mul_mod q D,h3,hd8] at h
      obtain ⟨i,hi⟩ : 8 ∣ K := by omega
      obtain ⟨j,hj⟩ : 4 ∣ q+1 := by omega
      have hh : D=1+32*(i*j) := by rw [hd,hi,hj];ring
      omega
    · obtain ⟨i,hi⟩ : 4 ∣ K := by omega
      obtain ⟨j,hj⟩ : 8 ∣ q+1 := by omega
      have hh : D=1+32*(i*j) := by rw [hd,hi,hj];ring
      omega
  exact ⟨hbig,by omega,hk12⟩

def H1 : Prop :=
  ∀ b : ℕ, 1 < b →
    let D := 3*b^2 - 2*sigma 1 (b^2)
    let q := 3*b^2 / D
    let K := 3*b^2 % D
    let w := b*q
    1 < D → q.Prime → ¬q ∣ b →
    47 ≤ q → q % 12 = 11 → D % 96 = 1 → K % 12 = 4 →
    q+1 ∣ D-1 →
    1 < w → Odd w → ¬3 ∣ w →
    4 ≤ w.primeFactors.card → (¬5 ∣ w → 5 ≤ w.primeFactors.card) →
    (5 ∣ w → 25 ∣ w) →
    (5 ∣ w → 7 ∣ w → ∀ r, r.Prime → r ∣ w → 7 < r → 31 < r) →
    (∀ d, d ∣ sigma 1 (w^2) → d % 12 = 1 ∨ d % 12 = 11) →
    (D-1)/(q+1) ≠ K

def H2 : Prop :=
  ∀ b : ℕ, 1 < b →
    let D := 3*b^2 - 2*sigma 1 (b^2)
    let q := 3*b^2 / D
    let K := 3*b^2 % D
    let V := 1+(q-1)*((D-1)/K)
    let E := Nat.log q V
    let w := b*q^(E/2)
    1 < D → 3 < q → q.Prime → ¬q ∣ b →
    0 < K → K ∣ D-1 → (q^3+q^2+q+1)*K ≤ D-1 →
    4 ≤ E → Even E →
    (∀ r : ℕ, r.Prime → r ∣ b → r^2 ∣ b) →
    (∀ m : ℕ, m ∣ E+1 →
       (q%12 = 1 → m%12 = 1 ∨ m%12 = 11) ∧
       (q%12 = 5 → m%4 = 1) ∧
       (q%12 = 7 → m%6 = 1)) →
    1 < w → Odd w → ¬3 ∣ w →
    4 ≤ w.primeFactors.card → (¬5 ∣ w → 5 ≤ w.primeFactors.card) →
    (5 ∣ w → 25 ∣ w) →
    (5 ∣ w → 7 ∣ w → ∀ r, r.Prime → r ∣ w → 7 < r → 31 < r) →
    (∀ d, d ∣ sigma 1 (w^2) → d % 12 = 1 ∨ d % 12 = 11) →
    q^E ≠ V

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h₁ h₂ w hw ho hn hr hr' h5 h7 hs he
  obtain ⟨q,a,b,hp,ha,hfac,hnb,hbranch⟩ := peel hw
  have hb : 1 < b := by
    by_contra! ht
    have hpos : b ≠ 0 := by
      intro hz
      rw [hfac,hz,zero_mul] at hw
      omega
    rw [hfac,show b=1 by omega,one_mul,Nat.primeFactors_prime_pow ha.ne' hp,
      card_singleton] at hr
    omega
  have hdq : q ∣ w := by
    rw [hfac]
    exact dvd_mul_of_dvd_right (dvd_pow_self q ha.ne') _
  have hdb : b ∣ w := by rw [hfac];exact dvd_mul_right _ _
  have hof (t : ℕ) (ht : t ∣ w) : Odd t := by
    obtain ⟨k,hk⟩ := ht
    rw [hk] at ho
    exact (Nat.odd_mul.mp ho).1
  have hno (t : ℕ) (ht : t ∣ w) : ¬3 ∣ t := fun h => hn (h.trans ht)
  have hq3 : 3 < q := by
    have h := Nat.odd_iff.mp (hof q hdq)
    have h' := hno q hdq
    have h'' := hp.two_le
    omega
  have hc := hp.coprime_iff_not_dvd.mpr hnb
  have hw2 : w^2=b^2*q^(2*a) := by
    rw [hfac,mul_pow,←pow_mul,mul_comm a]
  have hsig : sigma 1 (w^2) = sigma 1 (b^2)*sigma 1 (q^(2*a)) := by
    rw [hw2,isMultiplicative_sigma.map_mul_of_coprime (hc.symm.pow 2 (2*a)).gcd_eq_one]
  have hsub : ∀ d, d ∣ sigma 1 (q^(2*a)) → d%12=1 ∨ d%12=11 := by
    intro d hd
    apply hs
    rw [hsig]
    exact dvd_mul_of_dvd_right hd _
  have hlen := sieve hp (hof q hdq) (hno q hdq) hsub
  rw [hsig,hw2] at he
  obtain ⟨hd,hk,hq,hrem,hD,hpow⟩ := extract hp hq3 hc (by omega : 2 ≤ 2*a) he
  rcases hbranch with h1|⟨ha2,hfull⟩
  · subst a
    have h12 : q%12=11 := by
      obtain ⟨hA,hB,hC⟩ := hlen 3 (by decide)
      rcases classes (hof q hdq) (hno q hdq) with h|h|h|h
      · have := hA h;omega
      · have := hB h;omega
      · have := hC h;omega
      · exact h
    have hsum : (∑ i ∈ range (2*1),q^i) = q+1 := by
      change (∑ i ∈ range 2,q^i) = q+1
      rw [geom_sum_succ',geom_sum_succ']
      simp
    rw [hsum] at hD
    obtain ⟨hbig,h96,h4⟩ := simple hp h12 (hof b hdb) (hno b hdb) hrem hD hsub
    let D := 3*b^2-2*sigma 1 (b^2)
    let K := 3*b^2%D
    have hX : D-1=(q+1)*K := by
      change D=1+K*(q+1) at hD
      rw [mul_comm (q+1) K]
      omega
    have hx := h₁ b hb hd
    rw [hq] at hx
    specialize hx hp hnb hbig h12 h96 h4 ⟨K,hX⟩
    rw [pow_one] at hfac
    rw [←hfac] at hx
    exact hx hw ho hn hr hr' h5 h7 hs (Nat.div_eq_of_eq_mul_right (by omega) hX)
  · let A := ∑ i ∈ range (2*a), q^i
    have hA : q^3+q^2+q+1 ≤ A := by
      have hl : (∑ i ∈ range 4,q^i) ≤ A :=
        sum_le_sum_of_subset (range_mono (by omega : 4 ≤ 2*a))
      rw [geom_sum_succ',geom_sum_succ',geom_sum_succ',geom_sum_succ'] at hl
      simpa only [range_zero,sum_empty,pow_zero,pow_one,add_zero,←add_assoc] using hl
    let D := 3*b^2-2*sigma 1 (b^2)
    let K := 3*b^2%D
    have hX : D-1=K*A := by
      change D=1+K*A at hD
      omega
    have hl : (q^3+q^2+q+1)*K ≤ D-1 := by
      rw [hX,mul_comm]
      exact Nat.mul_le_mul_left _ hA
    have hx := h₂ b hb hd
    rw [hq] at hx
    specialize hx hq3 hp hnb hk ⟨A,hX⟩ hl
    rw [hpow,Nat.log_pow hp.one_lt] at hx
    specialize hx (by omega) ⟨a,by omega⟩ hfull hlen
    rw [show 2*a/2=a by omega,←hfac] at hx
    exact hx hw ho hn hr hr' h5 h7 hs rfl

end OMA.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
