import OMAReductions.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
# Reduction oeis-a191363.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1: invert two primes

In the quotient case of #293039 write w = b q^a with q its least
prime. Set B = b², T = σ(B), L = 2B − T, p = 4s − 1, E = 2sL − B.
For A = 1 + q + ⋯ + q^(2a−1), K = pB − qE, the key identities are

  E = 1 + KA,     KD = B(T+2) − qL,     K q^(2a) + q = 2sT + 1.

Thus the prime q and the special prime p can be sought with only one
finite label per shorter core b (a divisor or a rank-bounded prime).
Near 2B/L we recover q by rounding to an odd integer, then s from
the divisor K. Farther away, q² gives a unique inverse label s.
The finite sum in H2 implements that inverse with natural numbers.
Both steps are power tests; neither assumes the original quotient
condition on the rebuilt w. If the power test fails, E = 1+KA
recovers 2s σ(w²) + 1 = p w², hence the exact original quotient.

Compare Alekseyev, arXiv:2601.17832 §3.1, on bounded extensions
by one prime power or two distinct primes of exponent one. Here
the two deleted blocks have exponents 1 and 2a, with no size cutoff.
-/

-- Credit: @WahajAB

namespace OMA.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

open ArithmeticFunction Finset

private theorem odd_part {v w : ℕ} (hw : Odd w) (hv : v ∣ w) : Odd v := by
  obtain ⟨d,hd⟩ := hv
  rw [hd] at hw
  exact (Nat.odd_mul.mp hw).1

private theorem peel {w : ℕ} (hw : 1 < w) :
    ∃ q a b : ℕ, q.Prime ∧ 0 < a ∧ w = b*q^a ∧ q.Coprime b ∧
      0 < b ∧ b < w ∧ q ∣ w ∧ q=w.minFac ∧
      (∀ r : ℕ, r.Prime → r ∣ b → q < r) ∧
      w.primeFactors.card = b.primeFactors.card+1 := by
  let q := w.minFac
  let a := w.factorization q
  let b := w / q^a
  have hw0 : w ≠ 0 := by omega
  have hq : q.Prime := Nat.minFac_prime hw.ne'
  have hqw : q ∣ w := Nat.minFac_dvd _
  have ha : 0 < a := hq.factorization_pos_of_dvd hw0 hqw
  have he : w = b*q^a := by
    rw [mul_comm]
    exact (Nat.ordProj_mul_ordCompl_eq_self w q).symm
  have hc : q.Coprime b := Nat.coprime_ordCompl hq hw0
  have hn := hq.coprime_iff_not_dvd.mp hc
  have hb : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro h
    exact hn (by rw [h]; exact dvd_zero q)
  have hqa : 1 < q^a :=
    lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd (pow_pos hq.pos _) (dvd_pow_self q ha.ne'))
  refine ⟨q,a,b,hq,ha,he,hc,hb,?_,hqw,rfl,?_,?_⟩
  · calc
      b = b*1 := (mul_one _).symm
      _ < b*q^a := Nat.mul_lt_mul_of_pos_left hqa hb
      _ = w := he.symm
  · intro r hr hd
    have hbw : b ∣ w := by rw [he]; exact dvd_mul_right _ _
    have hl : q ≤ r := Nat.minFac_le_of_dvd hr.two_le (hd.trans hbw)
    exact lt_of_le_of_ne hl (fun h => hn (h.symm ▸ hd))
  · have hn' : q ∉ b.primeFactors := fun h => hn (Nat.dvd_of_mem_primeFactors h)
    have hu : b.primeFactors ∪ ({q} : Finset ℕ) = insert q b.primeFactors := by
      ext x
      simp only [Finset.mem_union,Finset.mem_singleton,Finset.mem_insert,or_comm]
    rw [he,Nat.primeFactors_mul hb.ne' (pow_ne_zero _ hq.ne_zero),
      Nat.primeFactors_prime_pow ha.ne' hq,hu,card_insert_of_notMem hn']

private theorem sigma_ge {v : ℕ} (hv : 0 < v) : v ≤ sigma 1 v := by
  rw [sigma_one_apply]
  exact single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl v,hv.ne'⟩)

private theorem one_price {q k B T Q S : ℕ} (hq : 3 ≤ q)
    (ht : q*T^2 ≤ (q+2*k)*B^2) (hs : (q-1)*S ≤ q*Q) :
    (q-2)*(T*S)^2 ≤ (q-2+2*(k+1))*(B*Q)^2 := by
  have h1 : 0 < (q-1)^2 := pow_pos (by omega) _
  have h2 : (q-2)*q ≤ (q-1)^2 := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 2 ≤ q by omega)
    rw [show q-2=r by omega,show q-1=r+1 by omega,hr]
    nlinarith
  rw [show q-2+2*(k+1)=q+2*k by omega]
  refine Nat.le_of_mul_le_mul_left ?_ h1
  calc
    _ = (q-2)*T^2*((q-1)*S)^2 := by ring
    _ ≤ (q-2)*T^2*(q*Q)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
    _ = (q-2)*q*Q^2*(q*T^2) := by ring
    _ ≤ (q-1)^2*Q^2*((q+2*k)*B^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ h2) ht
    _ = _ := by ring

private theorem price (u : ℕ) (hu : 0 < u) (ho : Odd u)
    (f : ℕ) (hf : 3 ≤ f) (hmin : ∀ r : ℕ, r.Prime → r ∣ u → f ≤ r) :
    (f-2)*(sigma 1 (u^2))^2 ≤ (f-2+2*u.primeFactors.card)*(u^2)^2 := by
  induction u using Nat.strong_induction_on generalizing f with
  | h u ih =>
    by_cases hu1 : u = 1
    · subst u; simp [sigma_one_apply]
    obtain ⟨q,a,b,hq,ha,hfac,hc,hb,hl,hd,_,ht,hcard⟩ :=
      peel (show 1 < u by omega)
    have hbw : b ∣ u := by rw [hfac]; exact dvd_mul_right _ _
    have hob := odd_part ho hbw
    have hqf := hmin q hq hd
    have hq3 : 3 ≤ q := hf.trans hqf
    have hnext (r : ℕ) (hr : r.Prime) (hd' : r ∣ b) : q+2 ≤ r := by
      have := ht r hr hd'
      have h1 := Nat.odd_iff.mp (odd_part ho hd)
      have h2 := Nat.odd_iff.mp (odd_part hob hd')
      omega
    have hi := ih b hl hb hob (q+2) (by omega) hnext
    rw [show q+2-2=q by omega] at hi
    have hs : (q-1)*sigma 1 (q^(2*a)) ≤ q*q^(2*a) := by
      rw [sigma_one_apply_prime_pow hq,mul_comm (q-1)]
      have hh := geom_sum_mul_add (q-1) (2*a+1)
      rw [Nat.sub_add_cancel hq.one_lt.le,pow_succ'] at hh
      omega
    have hk := one_price hq3 hi hs
    have hu2 : u^2 = b^2*q^(2*a) := by rw [hfac,mul_pow,←pow_mul,mul_comm a]
    rw [←hcard,←isMultiplicative_sigma.map_mul_of_coprime
      (hc.symm.pow 2 (2*a)).gcd_eq_one,←hu2] at hk
    have hm := Nat.mul_le_mul_left (q-f)
      (Nat.pow_le_pow_left (sigma_ge (pow_pos hu 2)) 2)
    have he : q-2=f-2+(q-f) := by omega
    rw [he] at hk
    linarith only [hk,hm]

private theorem rank_cap {w q s D : ℕ} (hw : 1 < w) (ho : Odd w)
    (hq : 3 ≤ q) (hm : q=w.minFac)
    (hs : 5 ≤ s) (he : 2*s*D=w^2+1) (hd : D+sigma 1 (w^2)=2*w^2) :
    161*(q-2) < 128*w.primeFactors.card := by
  have hw0 : 0 < w := by omega
  have hw3 : 3 ≤ w := by have := Nat.odd_iff.mp ho; omega
  have hw9 : 9 ≤ w^2 := by rw [sq]; exact Nat.mul_le_mul hw3 hw3
  have hD := Nat.mul_le_mul_right D (show 10 ≤ 2*s by omega)
  have hi : 15*w^2 < 8*sigma 1 (w^2) := by omega
  have hm' (r : ℕ) (hr : r.Prime) (h : r ∣ w) : q ≤ r := by
    rw [hm]; exact Nat.minFac_le_of_dvd hr.two_le h
  have hsq : (15*w^2)^2 < (8*sigma 1 (w^2))^2 := by
    rw [sq (15*w^2),sq (8*sigma 1 (w^2))]
    exact Nat.mul_lt_mul_of_lt_of_lt hi hi
  have hsq' := Nat.mul_lt_mul_of_pos_left hsq (show 0 < q-2 by omega)
  have hz : (225*(q-2))*(w^2)^2 < (64*(q-2+2*w.primeFactors.card))*(w^2)^2 := by
    linarith only [hsq',price w hw0 ho q hq hm']
  have hh := Nat.lt_of_mul_lt_mul_right hz
  omega

private theorem identities {q B T A Q s p D : ℕ}
    (hq : 3 ≤ q) (hb : q < B) (hs : 5 ≤ s) (hp : p+1=4*s)
    (hd : D+T*(Q+A)=2*(B*Q)) (hd0 : 0 < D)
    (hquot : 2*s*D=B*Q+1) (hgeom : Q+A=q*A+1) (ha : 2 ≤ A) :
    let L := 2*B-T
    let E := 2*s*L-B
    let K := p*B-q*E
    0 < L ∧ 2*B < (q+1)*L ∧
    0 < K ∧ K < E ∧ p*B = q*E+K ∧ K ∣ E-1 ∧
    1+(q-1)*((E-1)/K) = Q ∧ K*Q+q = 2*s*T+1 ∧
    K+2*s*(q*L) = (q-1)*B+2*s*(2*B) ∧
    B*(T+2)-q*L = K*D := by
  intro L E K
  have hl : T < 2*B := by
    by_contra! hn
    linarith only [Nat.mul_le_mul hn (show Q ≤ Q+A by omega),hd,hd0]
  have hL : L+T=2*B := Nat.sub_add_cancel hl.le
  have hL0 : 0 < L := Nat.sub_pos_of_lt hl
  have hlA : D+2*B*A=L+q*L*A := by
    linarith only [congrArg (·*(Q+A)) hL,congrArg (L*·) hgeom,hd]
  have htop : 2*B < (q+1)*L := by
    by_contra! hn
    linarith only [Nat.mul_le_mul_right A hn,hlA,hd0,
      Nat.mul_le_mul_left L (show 1 ≤ A by omega)]
  have hT : 2*s*T*(Q+A)+1=p*B*Q := by
    linarith only [hquot,congrArg (2*s*·) hd,congrArg (·*(B*Q)) hp]
  have hl' : 2*s*T+2*s*L=p*B+B := by
    linarith only [congrArg (2*s*·) hL,congrArg (·*B) hp]
  have he : B < 2*s*L := by
    by_contra! hn
    have hu : p*B ≤ 2*s*T := by omega
    linarith only [Nat.mul_le_mul hu (show Q ≤ Q+A by omega),hT]
  have hE : E+B=2*s*L := Nat.sub_add_cancel he.le
  have hET : E+2*s*T=p*B := by omega
  have hA : E+q*E*A=p*B*A+1 := by
    linarith only [congrArg (·*(Q+A)) hET,congrArg (E*·) hgeom,hT]
  have hle : q*E ≤ p*B := by
    by_contra! hn
    linarith only [Nat.mul_le_mul_right A (show p*B+1 ≤ q*E from hn),
      hA,ha,Nat.zero_le E]
  have hk : p*B = q*E+K := by
    exact (Nat.add_sub_of_le hle).symm
  have hEA : E=1+K*A := by linarith only [congrArg (·*A) hk,hA]
  have hk0 : 0 < K := by
    by_contra! hz
    have he1 : E=1 := by rw [show K=0 by omega,zero_mul] at hEA;omega
    rw [he1,mul_one] at hk
    have hlb := Nat.mul_le_mul_right B (show 1 ≤ p by omega)
    omega
  have hkE : K < E := by
    have := Nat.mul_le_mul_left K ha
    omega
  have hpart : E-1=K*A := by omega
  have hpow : 1+(q-1)*((E-1)/K)=Q := by
    have hdiv : (E-1)/K=A := Nat.div_eq_of_eq_mul_right hk0 hpart
    have ht := Nat.mul_le_mul_right A (show 1 ≤ q by omega)
    rw [hdiv,Nat.sub_mul,one_mul]
    omega
  have hmod : K*Q+q=2*s*T+1 := by
    linarith only [congrArg (K*·) hgeom,congrArg (q*·) hEA,hEA,hET,hk]
  have hlin : K+2*s*(q*L)=(q-1)*B+2*s*(2*B) := by
    linarith only [congrArg (·*B) (Nat.sub_add_cancel (show 1 ≤ q by omega)),
      congrArg (·*B) hp,congrArg (q*·) hE,hk]
  have hprod : B*(T+2)=K*D+q*L := by
    linarith only [congrArg (K*·) hlA,congrArg (·*(2*B)) hEA,
      congrArg (·*(q*L)) hEA,congrArg (·*L) hk,congrArg (·*(2*B)) hE,
      congrArg (·*B) hL,congrArg (·*(B*L)) hp]
  exact ⟨hL0,htop,hk0,hkE,hk,⟨A,hpart⟩,hpow,hmod,hlin,Nat.sub_eq_of_eq_add hprod⟩

private theorem nearest {q L B : ℕ} (ho : Odd q) (hlo : (q-1)*L < 2*B)
    (hhi : 2*B < (q+1)*L) : 2*(B/L)+1=q := by
  obtain ⟨r,hr⟩ := ho
  rw [show q-1=2*r by omega] at hlo
  rw [show q+1=2*(r+1) by omega] at hhi
  have hs : B/L=r := Nat.div_eq_of_lt_le (by linarith only [hlo])
    (by linarith only [hhi])
  omega

private theorem recover {K H s u v : ℕ} (hn : u ≠ v)
    (he : K+2*s*u=H+2*s*v) :
    ((H-K)+(K-H))/(2*((u-v)+(v-u)))=s := by
  have hz : 0 < 2*((u-v)+(v-u)) := by omega
  have eq : (H-K)+(K-H)=2*s*((u-v)+(v-u)) := by
    rw [Nat.mul_add,Nat.mul_sub,Nat.mul_sub]
    omega
  exact Nat.div_eq_of_eq_mul_right hz (by rw [eq]; ring)

private theorem away {q s L K B : ℕ} (hlo : 2*B ≤ (q-1)*L)
    (hlin : K+2*s*(q*L)=(q-1)*B+2*s*(2*B))
    (ho : Odd q) (hq : 3 ≤ q) (hs : 5 ≤ s) (hk : 0 < K) :
    7 ≤ q ∧ 4*s < (q-1)^2 ∧ s < q^2 := by
  have ht : 2*s*L < (q-1)*B := by
    have hb : 2*B+L ≤ q*L := by
      linarith only [hlo,congrArg (·*L) (Nat.sub_add_cancel (show 1 ≤ q by omega))]
    linarith only [Nat.mul_le_mul_left (2*s) hb,hlin,hk]
  have hu : 4*s*B < (q-1)^2*B := by
    linarith only [Nat.mul_le_mul_left (2*s) hlo,
      Nat.mul_lt_mul_of_pos_left ht (show 0 < q-1 by omega)]
  have hd := Nat.lt_of_mul_lt_mul_right hu
  have h7 : 7 ≤ q := by
    by_contra! h
    have := Nat.odd_iff.mp ho
    have h16 := Nat.pow_le_pow_left (show q-1 ≤ 4 by omega) 2
    omega
  have := Nat.pow_le_pow_left (Nat.sub_le q 1) 2
  exact ⟨h7,hd,by omega⟩

private theorem inverse {q s K T Q : ℕ} (hp : q.Prime) (hq : 7 ≤ q)
    (hs : s < q^2) (hd : q^2 ∣ Q) (he : K*Q+q=2*s*T+1) :
    (∑ i ∈ range (q^2), if q^2 ∣ 2*i*T+1+(q^2-q) then i else 0)=s := by
  have hq2 : q ∣ q^2 := dvd_pow_self _ (by decide)
  have hl : q ≤ q^2 := Nat.le_of_dvd (pow_pos hp.pos _) hq2
  have hT : ¬q ∣ T := by
    intro h
    have hq' : q ∣ 2*s*T+1 := by
      rw [←he]
      exact dvd_add (dvd_mul_of_dvd_right (hq2.trans hd) _) (dvd_refl _)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h (2*s))).mpr hq')
  have hc : (q^2).Coprime (2*T) := by
    apply Nat.Coprime.pow_left
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    rcases hp.dvd_mul.mp h with h|h
    · have := Nat.le_of_dvd (show 0 < 2 by decide) h
      omega
    · exact hT h
  have hgood : q^2 ∣ 2*s*T+1+(q^2-q) := by
    rw [←he,add_assoc,Nat.add_sub_of_le hl]
    exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_refl _)
  have unique (i j : ℕ) (hij : i < j) (hj : j < q^2)
      (hi' : q^2 ∣ 2*i*T+1+(q^2-q))
      (hj' : q^2 ∣ 2*j*T+1+(q^2-q)) : False := by
    have hh : 2*j*T+1+(q^2-q)=(2*i*T+1+(q^2-q))+(2*T)*(j-i) := by
      linarith only [congrArg (2*T*·) (Nat.sub_add_cancel hij.le)]
    rw [hh] at hj'
    have hu := hc.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_right hi').mpr hj')
    have hv := Nat.le_of_dvd (show 0 < j-i by omega) hu
    omega
  rw [sum_eq_single s]
  · exact if_pos hgood
  · intro i hi hn
    apply if_neg
    intro hi'
    rcases lt_or_gt_of_ne hn with h|h
    · exact unique i s h hs hi' hgood
    · exact unique s i h (mem_range.mp hi) hgood hi'
  · exact fun h => False.elim (h (mem_range.mpr hs))

def H1 : Prop :=
  ∀ b : ℕ, 1 < b →
    let B := b^2
    let T := sigma 1 B
    let L := 2*B-T
    let q := 2*(B/L)+1
    let M := B*(T+2)-q*L
    let C := (q*L-2*B)+(2*B-q*L)
    let H := (q-1)*B
    0 < L → q.Prime → q < b.minFac → 0 < M → 0 < C →
    ∀ K : ℕ, 0 < K → K ∣ M →
      let s := ((H-K)+(K-H))/(2*C)
      let p := 4*s-1
      let E := 2*s*L-B
      let V := 1+(q-1)*((E-1)/K)
      let n := Nat.log q V
      let w := b*q^(n/2)
      s % 12 = 5 → p.Prime → K < E → p*B = q*E+K → K ∣ E-1 →
      2 ≤ n → Even n → 1 < w → Odd w →
      3 ≤ w.primeFactors.card → (¬3 ∣ w → 6 ≤ w.primeFactors.card) →
      (∀ d, d ∣ (w^2+1)/2 → d % 4 = 1) →
      Nat.Coprime p w → q^n ≠ V

def H2 : Prop :=
  ∀ b : ℕ, 1 < b →
    let B := b^2
    let T := sigma 1 B
    let L := 2*B-T
    ∀ q : ℕ, q.Prime → 7 ≤ q → q < b.minFac →
      161*(q-2) < 128*(b.primeFactors.card+1) → 2*B ≤ (q-1)*L →
      let s := ∑ i ∈ range (q^2), if q^2 ∣ 2*i*T+1+(q^2-q) then i else 0
      let p := 4*s-1
      let E := 2*s*L-B
      let K := p*B-q*E
      let V := 1+(q-1)*((E-1)/K)
      let n := Nat.log q V
      let w := b*q^(n/2)
      s % 12 = 5 → 4*s < (q-1)^2 → p.Prime →
      0 < K → K < E → K ∣ E-1 →
      2 ≤ n → Even n → 1 < w → Odd w →
      3 ≤ w.primeFactors.card → (¬3 ∣ w → 6 ≤ w.primeFactors.card) →
      (∀ d, d ∣ (w^2+1)/2 → d % 4 = 1) →
      Nat.Coprime p w → q^n ≠ V

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h₁ h₂ w hw ho hr hr' D s hd hdv hs hall hcop hp
  have h5 : 5 ≤ s := calc
    5 = s % 12 := hs.symm
    _ ≤ s := Nat.mod_le _ _
  have hquot : 2*s*D=w^2+1 := by
    rw [mul_right_comm]
    exact Nat.mul_div_cancel' hdv
  have hD : D+sigma 1 (w^2)=2*w^2 := by
    have hd' : 0 < 2*w^2-sigma 1 (w^2) := hd
    exact Nat.sub_add_cancel (by omega)
  obtain ⟨q,a,b,hq,ha,hfac,hc,hb0,_,hqw,hm,ht,hcard⟩ := peel hw
  have hb : 1 < b := by
    by_contra! hn
    rw [show b=1 by omega] at hcard
    simp at hcard
    omega
  have hmin := ht b.minFac (Nat.minFac_prime hb.ne') (Nat.minFac_dvd _)
  have hodd := odd_part ho hqw
  have hq3 : 3 ≤ q := by
    have ht1 := Nat.odd_iff.mp hodd
    have ht2 := hq.two_le
    omega
  let B := b^2
  let T := sigma 1 B
  let L := 2*B-T
  let p := 4*s-1
  let E := 2*s*L-B
  let K := p*B-q*E
  let Q := q^(2*a)
  let A := ∑ i ∈ range (2*a), q^i
  have hbq : q < B := by
    have hu := lt_of_lt_of_le hmin (Nat.minFac_le hb0)
    change q < b^2
    nlinarith only [hb,hu]
  have hQ : w^2=B*Q := by
    change w^2=b^2*q^(2*a)
    rw [hfac,mul_pow,←pow_mul,mul_comm a]
  have hS : sigma 1 Q=Q+A := by
    change sigma 1 (q^(2*a))=q^(2*a)+A
    rw [sigma_one_apply_prime_pow hq,geom_sum_succ']
  have hgeom : Q+A=q*A+1 := by
    rw [←hS]
    change sigma 1 (q^(2*a))=q*A+1
    rw [sigma_one_apply_prime_pow hq,geom_sum_succ]
  have hA : 2 ≤ A := by
    have hh : (∑ i ∈ range 2,q^i) ≤ A :=
      sum_le_sum_of_subset (range_mono (by omega : 2 ≤ 2*a))
    rw [geom_sum_succ,geom_sum_succ] at hh
    simp only [range_zero,sum_empty,mul_zero,zero_add,mul_one] at hh
    omega
  have hD' : D+T*(Q+A)=2*(B*Q) := by
    rw [hQ,isMultiplicative_sigma.map_mul_of_coprime
      (hc.symm.pow 2 (2*a)).gcd_eq_one,hS] at hD
    exact hD
  have hquot' : 2*s*D=B*Q+1 := by rw [←hQ]; exact hquot
  obtain ⟨hL,htop,hk,hkE,hrem,hdiv,hpow,hmod,hlin,hprod⟩ :=
    identities hq3 hbq h5 (show p+1=4*s by unfold p; omega) hD' hd hquot' hgeom hA
  have hpow' : 1+(q-1)*((E-1)/K) = q^(2*a) := hpow
  by_cases hnear : (q-1)*L < 2*B
  · have hq' := nearest hodd hnear htop
    have hne : q*L ≠ 2*B := by
      intro he
      have htt : q ∣ 2*B := ⟨L,he.symm⟩
      have h2 := Nat.le_of_dvd (show 0 < 2 by decide)
        ((hc.pow_right 2).dvd_of_dvd_mul_right htt)
      omega
    have hC : 0 < (q*L-2*B)+(2*B-q*L) := by omega
    have hM : 0 < B*(T+2)-q*L := by rw [hprod]; exact Nat.mul_pos hk hd
    have hK : K ∣ B*(T+2)-q*L := ⟨D,hprod⟩
    have hs' := recover hne hlin
    have hx := h₁ b hb hL
    rw [hq'] at hx
    specialize hx hq hmin hM hC K hk hK
    rw [hs'] at hx
    specialize hx hs hp hkE hrem hdiv
    rw [hpow',Nat.log_pow hq.one_lt] at hx
    specialize hx (by omega) ⟨a,by omega⟩
    rw [show 2*a/2=a by omega,←hfac] at hx
    exact hx hw ho hr hr' hall hcop rfl
  · have hfar := le_of_not_gt hnear
    obtain ⟨h7,hshort,hlim⟩ := away hfar hlin hodd hq3 h5 hk
    have hcap := rank_cap hw ho hq3 hm h5 hquot hD
    rw [hcard] at hcap
    have hdq : q^2 ∣ Q := by
      obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 2 ≤ 2*a by omega)
      unfold Q
      rw [hr,pow_add]
      exact dvd_mul_right _ _
    have hs' := inverse hq h7 hlim hdq hmod
    have hx := h₂ b hb q hq h7 hmin hcap hfar
    rw [hs'] at hx
    specialize hx hs hshort hp hk hkE hdiv
    rw [hpow',Nat.log_pow hq.one_lt] at hx
    specialize hx (by omega) ⟨a,by omega⟩
    rw [show 2*a/2=a by omega,←hfac] at hx
    exact hx hw ho hr hr' hall hcop rfl

end OMA.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
