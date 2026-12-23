import OMAReductions.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1

/-!
# Reduction oeis-a191363.R1.H1.R1.H2.R1.H2.R1.H2.R1: recovering the whole special power

In the exponent-at-least-five branch of @josephabickel's reduction, let
W=w², T=σ(W), D=2W−T and G_i=1+p+⋯+p^i. Equality forces
  D=2+J G_(e−1),   2W=pD+J=2p+J G_e,   0<J<D.
Thus both p and e are determined by w: first p=⌊2W/D⌋, then
p^e = 1+(p−1)⌊(D−2)/J⌋. Neither residual quantifies a free prime or exponent.

For every m dividing (e+1)/2, the odd part of p^m+1 divides (w^m)²+1.
Descent gives p=3 or p≡19 mod 48 and excludes every m≢1 mod 4.
For p=3 we also get J≡11 mod 12 and exclude ≤3 primes in w;
for p>3 the 3,5-free cofactor must have ≥14 distinct primes.
The two elementary residue descents and sorted Euler comparison reuse our
exponent-one companion (#293039); the power and rank tests here differ.
-/

-- Credit: @WahajAB

namespace OMA.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction Finset

private theorem right_odd {d k : ℕ} (h : (d*k)%2 = 1) : Odd k := by
  apply Nat.odd_iff.mpr
  rw [Nat.mul_mod] at h
  by_contra! e
  rw [show k%2=0 by omega,mul_zero] at h
  omega

private theorem tiny {v : ℕ} :
    v^2%8 = 0 ∨ v^2%8 = 1 ∨ v^2%8 = 4 := by
  have hs : ∀ t : Fin 8, t.val^2%8 = 0 ∨ t.val^2%8 = 1 ∨ t.val^2%8 = 4 := by
    decide +kernel
  rw [Nat.pow_mod]
  exact hs ⟨_,Nat.mod_lt v (by decide)⟩

private theorem nearest {d : ℕ} (hd : 1 < d) (u : ℕ) :
    ∃ v : ℕ, 4*v^2 ≤ d*d ∧ v^2%d = u^2%d := by
  let x := u%d
  have he : x^2%d = u^2%d := (Nat.pow_mod _ _ _).symm
  obtain ⟨v,hv,hc⟩ : ∃ v : ℕ, 2*v ≤ d ∧ v^2%d = u^2%d := by
    by_cases ht : 2*x ≤ d
    · exact ⟨x,ht,he⟩
    let v := d-x
    have hl : x < d := Nat.mod_lt _ (by omega)
    have hb : v+x=d := Nat.sub_add_cancel hl.le
    refine ⟨v,by omega,?_⟩
    have eq : v^2+d*(2*x)=x^2+d*d := by rw [←hb];ring
    calc
      _ = (v^2+d*(2*x))%d := (Nat.add_mul_mod_self_left _ _ _).symm
      _ = _ := by rw [eq,Nat.add_mul_mod_self_left,he]
  exact ⟨v,by rw [show 4*v^2=2*v*(2*v) by ring]; exact Nat.mul_le_mul hv hv,hc⟩

private theorem plus_descent {d u : ℕ} (ho : Odd d) (h : d ∣ u^2+1) :
    d%4=1 := by
  induction d using Nat.strong_induction_on generalizing u with
  | h d ih =>
    by_cases hb : d=1
    · rw [hb]
    have hp := ho.pos
    have hd : 1 < d := by omega
    obtain ⟨v,hv,hc⟩ := nearest hd u
    have hdiv : d ∣ v^2+1 := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,hc,←Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd h
    obtain ⟨k,hk⟩ := hdiv
    have hkl : k < d := Nat.lt_of_mul_lt_mul_left
      (show d*k < d*d by have := Nat.mul_le_mul hd hd; omega)
    have hz : (d*k)%4=1 ∨ (d*k)%8=2 := by
      have := tiny (v:=v)
      omega
    rcases Nat.even_or_odd k with ⟨r,hr⟩|hr
    · rw [hr,mul_add] at hz hk
      have he : (d*r)%4=1 := by omega
      have ht := ih r (by omega) (right_odd (d:=d) (by omega)) (u:=v)
        (hk ▸ dvd_add (dvd_mul_left r d) (dvd_mul_left r d))
      rw [Nat.mul_mod,ht,mul_one,Nat.mod_mod] at he
      exact he
    have he : (d*k)%4=1 := by
      have := Nat.odd_iff.mp (ho.mul hr)
      omega
    have ht := ih k hkl hr (u:=v) (hk ▸ dvd_mul_left k d)
    rw [Nat.mul_mod,ht,mul_one,Nat.mod_mod] at he
    exact he


private theorem minus_descent {d u : ℕ} (ho : Odd d) (h : (3*u^2)%d=1%d) :
    d%12=1 ∨ d%12=11 := by
  induction d using Nat.strong_induction_on generalizing u with
  | h d ih =>
    by_cases hb : d=1
    · exact Or.inl (by rw [hb])
    have hp := ho.pos
    have hd : 1 < d := by omega
    obtain ⟨v,hv,hc⟩ := nearest hd u
    have hr : (3*v^2)%d=1 := by
      rw [← Nat.mul_mod_mod,hc,Nat.mul_mod_mod,h,Nat.mod_eq_of_lt hd]
    let k := 3*v^2/d
    have hk : 1+d*k=3*v^2 := by
      rw [←hr]; exact Nat.mod_add_div _ _
    have hkl : k < d := Nat.lt_of_mul_lt_mul_left (show d*k < d*d by omega)
    have hz : (d*k)%12=11 ∨ (d*k)%24=2 := by
      have := tiny (v:=v)
      omega
    have combine : ∀ r : ℕ, ((d*r)%12=1 ∨ (d*r)%12=11) →
        (r%12=1 ∨ r%12=11) → d%12=1 ∨ d%12=11 := by
      intro r he ht
      rw [Nat.mul_mod] at he
      rcases ht with ht|ht <;> rw [ht] at he <;> omega
    rcases Nat.even_or_odd k with ⟨r,hr⟩|hr
    · rw [hr,mul_add] at hz hk
      have he : (d*r)%12=1 := by omega
      apply combine r (Or.inl he)
      apply ih r (by omega) (right_odd (d:=d) (by omega)) (u:=v)
      rw [←hk,←add_assoc,Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right]
    have he : (d*k)%12=11 := by
      have := Nat.odd_iff.mp (ho.mul hr)
      omega
    apply combine k (Or.inr he)
    apply ih k hkl hr (u:=v)
    rw [←hk,Nat.add_mul_mod_self_right]



private theorem extract_power {w p e : ℕ} (hp : p.Prime) (hp8 : p%8=3) (he : 5 ≤ e)
    (hc : Nat.Coprime p w)
    (h : sigma 1 (p^e)*sigma 1 (w^2)+2=2*(p^e*w^2)) :
    let D := 2*w^2 - sigma 1 (w^2)
    let J := 2*w^2 % D
    0 < D ∧ 0 < J ∧ J < D ∧ 2*w^2 / D = p ∧ J ∣ D-2 ∧
      (p-1)*((D-2)/J)+1 = p^e ∧
      2*w^2 = 2*p + J*sigma 1 (p^e) ∧ 2*w^2=p*D+J := by
  intro D J
  let V := sigma 1 (p^e)
  let S := ∑ i ∈ range e, p^i
  have hv : V = p*S+1 := by
    rw [show V=∑ i ∈ range (e+1),p^i from sigma_one_apply_prime_pow hp,geom_sum_succ]
  have hv' : V = p^e+S := by
    rw [show V=∑ i ∈ range (e+1),p^i from sigma_one_apply_prime_pow hp,geom_sum_succ']
  have hS : 3 ≤ S := by
    have hh : (∑ i ∈ range 2,p^i) ≤ S :=
      sum_le_sum_of_subset (range_mono (show 2 ≤ e by omega))
    rw [geom_sum_succ,geom_sum_succ] at hh
    simp only [range_zero,sum_empty,mul_zero,zero_add,mul_one] at hh
    have := hp.two_le
    omega
  have hlt : sigma 1 (w^2) < 2*w^2 := by
    by_contra! hn
    linarith only [Nat.mul_le_mul (show p^e ≤ sigma 1 (p^e) by change p^e ≤ V; omega) hn,h]
  have hd : 0 < D := Nat.sub_pos_of_lt hlt
  have hsum : D+sigma 1 (w^2)=2*w^2 := Nat.sub_add_cancel hlt.le
  have hi : D + p*D*S = 2 + 2*w^2*S := by
    change V*sigma 1 (w^2)+2=2*(p^e*w^2) at h
    linarith only [congrArg (V*·) hsum,congrArg (·*D) hv,
      congrArg (·*(2*w^2)) hv',h]
  have ha : p*D ≤ 2*w^2 := by
    by_contra! hn
    have hh := Nat.mul_le_mul_right S (show 2*w^2+1 ≤ p*D from hn)
    linarith only [hh,hi,hS,hd]
  let j := 2*w^2-p*D
  have hj : j+p*D=2*w^2 := Nat.sub_add_cancel ha
  have hpos : 0 < j := by
    by_contra! hn
    have hh : p ∣ 2*w^2 := ⟨D,by omega⟩
    have ht := Nat.le_of_dvd (by decide : 0 < 2) ((hc.pow_right 2).dvd_of_dvd_mul_right hh)
    omega
  have hdj : D = 2 + j*S := by linarith only [congrArg (·*S) hj,hi]
  have hjd : j < D := by
    have := Nat.mul_le_mul_left j hS
    omega
  have hej : J=j := by
    change 2*w^2%D=j
    rw [←hj,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hjd]
  rw [hej]
  refine ⟨hd,hpos,hjd,?_,⟨S,by omega⟩,?_,?_,by omega⟩
  · rw [←hj,mul_comm p D,Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt hjd,zero_add]
  · have : (D-2)/j=S := Nat.div_eq_of_eq_mul_right hpos (by omega)
    rw [this,mul_comm]
    have hh := geom_sum_mul_add (p-1) e
    rw [Nat.sub_add_cancel hp.one_lt.le] at hh
    exact hh
  · change 2*w^2=2*p+j*V
    linarith only [congrArg (j*·) hv,hj,congrArg (p*·) hdj]


private theorem power_factor {p e m : ℕ} (hp : p.Prime) (hm : 2*m ∣ e+1) :
    p^m+1 ∣ sigma 1 (p^e) := by
  have hgeo (k : ℕ) : (p-1)*(∑ i∈range k,p^i)=p^k-1 := by
    have hh := geom_sum_mul_add (p-1) k
    rw [Nat.sub_add_cancel hp.one_lt.le] at hh
    rw [mul_comm]
    omega
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.sub_pos_of_lt hp.one_lt)
  rw [sigma_one_apply_prime_pow hp,hgeo]
  refine dvd_trans ?_ (Nat.pow_sub_one_dvd_pow_sub_one p hm)
  have hm' : p^m-1+1=p^m := Nat.sub_add_cancel (pow_pos hp.pos m)
  refine ⟨∑ i∈range m,p^i,?_⟩
  rw [mul_comm 2 m,pow_mul,mul_right_comm,hgeo]
  have hh : (p^m)^2=(p^m-1)*(p^m+1)+1 := by
    linarith only [congrArg (·*(p^m+1)) hm']
  rw [hh,Nat.add_sub_cancel]

private theorem power_minus {p e m w J : ℕ} (hp : p.Prime) (hm : 2*m ∣ e+1)
    (he : 2*w^2=2*p+J*sigma 1 (p^e)) :
    p^m+1 ∣ 2*((w^m)^2+1) := by
  have h0 : p^m+1 ∣ J*sigma 1 (p^e) := dvd_mul_of_dvd_right (power_factor hp hm) _
  have h1 : 2*w^2 ≡ 2*p [MOD p^m+1] := by
    rw [he]
    simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr h0).add_left (2*p)
  have h2 (k : ℕ) : 2*(w^2)^k ≡ 2*p^k [MOD p^m+1] := by
    induction k with
    | zero => simp; exact Nat.ModEq.refl _
    | succ k ih =>
      rw [pow_succ (w^2) k,pow_succ p k,←mul_assoc,←mul_assoc 2 (p^k)]
      refine ((ih.mul_right _).trans ?_)
      rw [mul_right_comm 2 (p^k) (w^2),mul_right_comm 2 (p^k) p]
      exact h1.mul_right _
  rw [←pow_mul,Nat.mul_comm m, pow_mul,mul_add,mul_one,←Nat.modEq_zero_iff_dvd]
  apply (h2 m |>.add_right 2).trans
  rw [show 2*p^m+2=2*(p^m+1) by ring]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)

private theorem fourth {p : ℕ} (hp : p%8=3) (k : ℕ) :
    (p^k)%16=(p^(k%4))%16 := by
  have h4 : p^4 ≡ 1 [MOD 16] := by
    change p^4%16=1%16
    rw [Nat.pow_mod]
    rcases (show p%16=3 ∨ p%16=11 by omega) with h|h <;> rw [h]
  have ht := (h4.pow (k/4)).mul_left (p^(k%4))
  rw [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one] at ht
  exact ht

private theorem plus_divisors {p e m w J : ℕ} (hp : p.Prime) (hp8 : p%8=3)
    (hm : 2*m ∣ e+1) (ho : Odd m)
    (he : 2*w^2=2*p+J*sigma 1 (p^e)) :
    p^m%16=3 ∧ ∀ d, d ∣ (p^m+1)/4 → d%4=1 := by
  let t := (p^m+1)/4
  have h8 : p^m%8=3 := by
    rw [←Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16),fourth hp8]
    have hmod := Nat.odd_iff.mp ho
    rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16),Nat.pow_mod,hp8]
    rcases (show m%4=1 ∨ m%4=3 by omega) with h|h <;> rw [h]
  have ht : 4*t=p^m+1 := by dsimp [t];omega
  have hto : Odd t := Nat.odd_iff.mpr (by omega)
  have hdiv : 2*t ∣ (w^m)^2+1 := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2)
    rw [←mul_assoc,show 2*2=4 by rfl,ht]
    exact power_minus hp hm he
  have hu : ∀ d, d ∣ t → d%4=1 := fun d hd =>
    plus_descent (hto.of_dvd_nat hd) ((hd.trans (dvd_mul_left _ 2)).trans hdiv)
  have := hu t dvd_rfl
  exact ⟨by omega,hu⟩


private theorem class_filter {p e w J : ℕ} (hp : p.Prime) (hp8 : p%8=3)
    (hle : 5 ≤ e) (he4 : e%4=1) (ho : Odd w)
    (he : 2*w^2=2*p+J*sigma 1 (p^e)) :
    9 ≤ e ∧ e%8=1 ∧
    (∀ m, m ∣ (e+1)/2 → m%4=1 ∧ (∀ d, d ∣ (p^m+1)/4 → d%4=1)) ∧
    (p=3 ∨ p%48=19) ∧ (p+1)/4 ∣ (w^2+1)/2 ∧
    (∀ d, d ∣ (w^2+1)/2 → d%4=1) ∧ Nat.Coprime (p+1) w := by
  let n := (e+1)/2
  have hn : Odd n := Nat.odd_iff.mpr (by dsimp [n];omega)
  have hh : 2*n=e+1 := by dsimp [n];omega
  have h1 : 2*1 ∣ e+1 := by omega
  have hp16 : p%16=3 := by simpa using (plus_divisors hp hp8 h1 (by decide) he).1
  have hall : ∀ m, m ∣ n → m%4=1 ∧ (∀ d, d ∣ (p^m+1)/4 → d%4=1) := by
    intro m hm
    have hmo := hn.of_dvd_nat hm
    obtain ⟨hr,hd⟩ := plus_divisors hp hp8 (hh ▸ Nat.mul_dvd_mul_left 2 hm) hmo he
    refine ⟨?_,hd⟩
    rw [fourth hp8,Nat.pow_mod,hp16] at hr
    have hh' := Nat.odd_iff.mp hmo
    by_contra! ht
    rw [show m%4=3 by omega] at hr
    contradiction
  have hn4 := (hall n dvd_rfl).1
  have hw := Nat.odd_iff.mp (ho.pow : Odd (w^2))
  have hwd : 2*((w^2+1)/2)=w^2+1 := by omega
  have hwc : Odd ((w^2+1)/2) :=
    Nat.odd_iff.mpr (by have := tiny (v:=w);omega)
  have hdiv : p+1 ∣ 2*(w^2+1) := by simpa using power_minus hp h1 he
  have hdp : (p+1)/4 ∣ (w^2+1)/2 := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4)
    rw [show 4*((p+1)/4)=p+1 by omega, show 4*((w^2+1)/2)=2*(w^2+1) by omega]
    exact hdiv
  have hc : Nat.Coprime (p+1) w := by
    have hco : Nat.Coprime (w^2+1) w := by
      rw [sq,add_comm]
      rw [Nat.coprime_add_mul_right_left]; exact Nat.coprime_one_left _
    exact ((Nat.coprime_two_left.mpr ho).mul_left hco).of_dvd_left hdiv
  refine ⟨by omega,by omega,hall,?_,hdp,?_,hc⟩
  · have hmod : p%3≠2 := by
      intro hp3
      have hh3 := Nat.dvd_trans (show 3 ∣ p+1 by omega) hdiv
      rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,Nat.add_mod,Nat.pow_mod] at hh3
      have hf : ∀ k : Fin 3, (2%3*((k.val^2%3+1%3)%3))%3≠0 := by decide
      exact hf ⟨_,Nat.mod_lt w (by decide)⟩ hh3
    by_cases h3 : p%3=0
    · exact Or.inl ((hp.eq_one_or_self_of_dvd 3 (by omega)).resolve_left (by decide)).symm
    exact Or.inr (by omega)
  · exact fun d hd => plus_descent (hwc.of_dvd_nat hd)
      (hd.trans (Nat.div_dvd_of_dvd (by omega : 2 ∣ w^2+1)))


private theorem three_classes {w e J : ℕ}
    (he4 : e%4=1) (ho : Odd w) (h3 : ¬3 ∣ w)
    (he : sigma 1 (3^e)*sigma 1 (w^2)+2=2*(3^e*w^2))
    (hj : 2*w^2 = 3*(2*w^2 - sigma 1 (w^2)) + J) :
    (∀ d, d ∣ sigma 1 (w^2) → d%12=1 ∨ d%12=11) ∧
    sigma 1 (w^2)%12=1 ∧ J%12=11 := by
  let T := sigma 1 (w^2)
  let v := 3^(e/2)*w
  have hv : Odd v := (show Odd 3 by decide).pow.mul ho
  have h4 : 4 ∣ sigma 1 (3^e) := power_factor Nat.prime_three (m:=1) (by omega)
  have hmod : sigma 1 (3^e)%3=1 := by
    rw [sigma_one_apply_prime_pow Nat.prime_three,geom_sum_succ,add_comm,
      Nat.add_mul_mod_self_left]
    rfl
  obtain ⟨l,hl⟩ := h4
  have he' : 2*l*T+1=3*v^2 := by
    dsimp [v]
    rw [mul_pow,←pow_mul,←mul_assoc,←pow_succ',show e/2*2+1=e by omega]
    rw [hl,mul_assoc] at he
    dsimp [T]
    rw [mul_assoc 2 l]
    omega
  have ht : Odd T := by
    have hodd := Nat.odd_iff.mp (hv.pow : Odd (v^2))
    have := tiny (v:=v)
    rw [mul_assoc] at he'
    exact right_odd (d:=l) (by omega)
  have han : ∀ d, d ∣ T → d%12=1 ∨ d%12=11 := by
    rintro d ⟨c,hc⟩
    apply minus_descent (Odd.of_dvd_nat ht ⟨c,hc⟩) (u:=v)
    rw [←he',hc,show 2*l*(d*c)+1=1+d*(2*l*c) by ring,Nat.add_mul_mod_self_left]
  have hdiv : 3 ∣ 2*(3^e*w^2) := by
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : e≠0)) _) _
  rw [←he,Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,hmod] at hdiv
  have hr : T%12=1 := by
    have := han T dvd_rfl
    change (1 * (T % 3) % 3 + 2 % 3) % 3 = 0 at hdiv
    omega
  have hw : w^2%3=1 := by
    rw [Nat.pow_mod]
    rcases (show w%3=1 ∨ w%3=2 by omega) with h|h <;> rw [h]
  change 2*w^2=3*(2*w^2-T)+J at hj
  have ht' : T < 2*w^2 := by
    have h₁ : 3^e ≤ sigma 1 (3^e) := by
      rw [sigma_one_apply_prime_pow Nat.prime_three,geom_sum_succ']
      omega
    by_contra! h
    change sigma 1 (3^e)*T+2=2*(3^e*w^2) at he
    linarith only [Nat.mul_le_mul h₁ h,he]
  exact ⟨han,hr,by omega⟩

private theorem euler {n A B : ℕ} (hn : n ≠ 0)
    (ha : A*n < B*sigma 1 n) :
    A * (∏ p∈n.primeFactors,(p-1)) < B * ∏ p∈n.primeFactors,p := by
  have hd : 0 < ∏ p∈n.primeFactors,(p-1) := prod_pos
    (fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
  suffices (A*(∏ p∈n.primeFactors,(p-1)))*n < (B*∏ p∈n.primeFactors,p)*n from
    Nat.lt_of_mul_lt_mul_right this
  calc
    _ = A*n*(∏ p∈n.primeFactors,(p-1)) := by ring
    _ < B*sigma 1 n*(∏ p∈n.primeFactors,(p-1)) := Nat.mul_lt_mul_of_pos_right ha hd
    _ ≤ _ := by
      rw [sigma_one_apply,mul_assoc,mul_assoc B]
      apply Nat.mul_le_mul_left
      rw [Nat.sum_divisors hn]
      have ht : ∀ p ∈ n.primeFactors,
          (∑ i∈range (n.factorization p+1),p^i)*(p-1) ≤ p*p^(n.factorization p) := by
        intro p hp
        have hl := (Nat.prime_of_mem_primeFactors hp).one_lt.le
        have hh := geom_sum_mul_add (p-1) (n.factorization p+1)
        rw [Nat.sub_add_cancel hl,pow_succ'] at hh
        omega
      have hz := prod_le_prod (f:=fun p => (∑ i∈range (n.factorization p+1), p^i)*(p-1))
        (fun _ _ => Nat.zero_le _) ht
      rw [prod_mul_distrib,prod_mul_distrib,← Nat.prod_primeFactors_pow_factorization hn] at hz
      exact hz

private theorem compare_short {P : ℕ → Prop} {lo : ℕ} {ps qs : List ℕ}
    (hc : List.IsChain (fun p q:ℕ => 1 < q ∧ ∀k : Fin q, Nat.Prime k.val → P k.val → k.val ≤ p)
      (lo::ps))
    (hs : List.Pairwise (· < ·) qs) (hp : ∀ q∈qs, lo < q ∧ q.Prime ∧ P q)
    (hl : qs.length ≤ ps.length) :
    qs.prod*(ps.map (·-1)).prod ≤ ps.prod*(qs.map (·-1)).prod := by
  induction ps generalizing lo qs with
  | nil =>
    have he : qs=[] := by simpa using hl
    simp [he]
  | cons p ps ih =>
    obtain ⟨⟨hp',hc'⟩,ht⟩ := List.isChain_cons_cons.mp hc
    cases qs with
    | nil =>
      have it := ih ht (qs:=[]) (by simp) (by simp) (by simp)
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,one_mul,mul_one] at it ⊢
      exact Nat.mul_le_mul (Nat.sub_le _ _) it
    | cons q qs =>
      obtain ⟨hq,hq'⟩ := hp q (by simp)
      have he : p ≤ q := le_of_not_gt fun h => (not_le_of_gt hq) (hc' ⟨q,h⟩ hq'.1 hq'.2)
      obtain ⟨hs',ht'⟩ := List.pairwise_cons.mp hs
      have it := ih ht ht' (fun b hb =>
        ⟨lt_of_le_of_lt he (hs' b hb),(hp b (List.mem_cons_of_mem q hb)).2⟩)
        (Nat.le_of_succ_le_succ hl)
      have hm : q*(p-1) ≤ p*(q-1) := by
        have hu := Nat.sub_add_cancel hp'.le
        have hv := Nat.sub_add_cancel (hp'.le.trans he)
        linarith only [congrArg (q*·) hu,congrArg (p*·) hv, he]
      simp only [List.prod_cons,List.map_cons]
      calc
        _ = q*(p-1)*(qs.prod*(ps.map (·-1)).prod) := by ring
        _ ≤ p*(q-1)*(ps.prod*(qs.map (·-1)).prod) := Nat.mul_le_mul hm it
        _ = _ := by ring

private theorem rank_bound {w A B : ℕ} (P : ℕ → Prop) (ps : List ℕ)
    (hp : 0 < w) (ha : A*w^2 < B*sigma 1 (w^2))
    (hm : ∀ q, q.Prime → q ∣ w → P q)
    (hc : List.IsChain (fun p q:ℕ => 1 < q ∧ ∀k : Fin q,
      Nat.Prime k.val → P k.val → k.val ≤ p) (1::ps))
    (hd : 0 < (ps.map (·-1)).prod)
    (hl : B*ps.prod ≤ A*(ps.map (·-1)).prod) :
    ps.length < w.primeFactors.card := by
  let qs := w.primeFactors.sort (· ≤ ·)
  have nd : qs.Nodup := Finset.sort_nodup _ _
  have h₁ : qs.toFinset = w.primeFactors := by simp [qs]
  have h₂ : (∏ p∈w.primeFactors,p) = qs.prod := by
    simpa only [h₁,List.map_id,id_eq] using List.prod_toFinset id nd
  have h₄ := List.prod_toFinset (fun p => p-1) nd
  rw [h₁] at h₄
  have he := euler (pow_pos hp 2).ne' ha
  rw [Nat.primeFactors_pow w (by decide),h₂,h₄] at he
  by_contra! h
  have hlen : qs.length ≤ ps.length := by simpa [qs] using h
  have ht : ∀ q∈qs, 1 < q ∧ q.Prime ∧ P q := by
    intro q hq
    have hh : q∈w.primeFactors := by simpa [qs] using hq
    have hq' := Nat.prime_of_mem_primeFactors hh
    exact ⟨hq'.one_lt,hq',hm _ hq' (Nat.dvd_of_mem_primeFactors hh)⟩
  have hh := compare_short (qs:=qs) hc (List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)) ht hlen
  linarith only [Nat.mul_lt_mul_of_pos_right he hd, Nat.mul_le_mul_left B hh,
    Nat.mul_le_mul_right (qs.map (·-1)).prod hl]

private theorem index_le {m n : ℕ} (hn : 0 < n) (hd : m ∣ n) :
    n*sigma 1 m ≤ m*sigma 1 n := by
  obtain ⟨t,rfl⟩ := hd
  have ht : 0 < t := Nat.pos_of_mul_pos_left hn
  have hs : m.divisors.image (t*·) ⊆ (m*t).divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    rw [mul_comm m t]
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left t (Nat.mem_divisors.mp hd).1,
      by rw [mul_comm]; exact hn.ne'⟩
  have hz := sum_le_sum_of_subset (f:=fun x:ℕ => x) hs
  rw [sum_image (by intro a _ b _ hab; exact Nat.mul_left_cancel ht hab),
    ← Finset.mul_sum] at hz
  rw [sigma_one_apply,sigma_one_apply,mul_assoc]
  exact Nat.mul_le_mul_left m hz

private theorem no_two {w : ℕ} (ho : Odd w) : ¬2 ∣ w := by
  rw [Nat.odd_iff] at ho
  exact fun h => by have := Nat.mod_eq_zero_of_dvd h; omega



private theorem avoid {w b c B : ℕ} (hw : 0 < w)
    (hi : 29524*sigma 1 (w^2) < 39366*w^2)
    (hb : b ∣ w) (hm : B = sigma 1 (b^2))
    (ht : 39366*b^2*c^2 < 29524*B*(c^2+c+1))
    {q : ℕ} (hq : q.Prime) (hd : q ∣ w) (hc : Nat.Coprime q b) : c < q := by
  by_contra! h
  have hq' : sigma 1 (q^2)=q^2+q+1 := by
    rw [sigma_one_apply_prime_pow hq,geom_sum_succ,geom_sum_succ,geom_sum_succ]
    simp only [range_zero,sum_empty]
    ring
  have hu : (b*q)^2 ∣ w^2 := pow_dvd_pow_of_dvd (hc.symm.mul_dvd_of_dvd_of_dvd hb hd) 2
  have h₁ := index_le (pow_pos hw 2) hu
  rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime (hc.symm.pow 2 2).gcd_eq_one,
    ←hm,hq'] at h₁
  have h₂ : c^2*(q^2+q+1) ≥ q^2*(c^2+c+1) := by
    have hqq := Nat.mul_le_mul h h
    linarith only [hqq,Nat.mul_le_mul_left (q*c) h]
  have h₃ : 39366*b^2*q^2 < 29524*B*(q^2+q+1) := by
    have hx := Nat.mul_lt_mul_of_pos_right ht (pow_pos hq.pos 2)
    have hy := Nat.mul_le_mul_left (29524*B) h₂
    exact Nat.lt_of_mul_lt_mul_right
      (show 39366*b^2*q^2*c^2 < 29524*B*(q^2+q+1)*c^2 by linarith only [hx,hy])
  have hb' : 0 < b := Nat.pos_of_dvd_of_pos hb hw
  linarith only [Nat.mul_le_mul_left 29524 h₁,
    Nat.mul_lt_mul_of_pos_right h₃ (pow_pos hw 2),
    Nat.mul_lt_mul_of_pos_right hi (Nat.mul_pos (pow_pos hb' 2) (pow_pos hq.pos 2))]

private theorem smooth {a b i j s t : ℕ} (ha : a.Prime) (hb : b.Prime)
    (hc : a.Coprime b)
    (hs : s = ∑ k∈range (2*i+1),a^k)
    (ht : t = ∑ k∈range (2*j+1),b^k) :
    s*t=sigma 1 ((a^i*b^j)^2) := by
  rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime
    ((hc.pow i j).pow 2 2).gcd_eq_one,←pow_mul,←pow_mul,Nat.mul_comm i,Nat.mul_comm j,
    sigma_one_apply_prime_pow ha,sigma_one_apply_prime_pow hb,hs,ht]

private theorem repeated {p w b : ℕ}
    (hs : ∀ d, d ∣ sigma 1 (w^2) → d%12=1 ∨ d%12=11)
    (hp : p.Prime) (hb : b=p^2+p+1) (hm : b%12≠1 ∧ b%12≠11)
    (hf : p ∣ w) : p^2 ∣ w := by
  obtain ⟨v,rfl⟩ := hf
  by_cases hv : p ∣ v
  · rw [sq]; exact Nat.mul_dvd_mul_left p hv
  have hc := hp.coprime_iff_not_dvd.mpr hv
  have ht : sigma 1 (p^2)=b := by
    rw [sigma_one_apply_prime_pow hp,hb,geom_sum_succ,geom_sum_succ,geom_sum_succ]
    simp only [range_zero,sum_empty]
    ring
  have hh : b ∣ sigma 1 ((p*v)^2) := by
    rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime (hc.pow 2 2).gcd_eq_one,ht]
    exact dvd_mul_right _ _
  exact False.elim ((hs b hh).elim hm.1 hm.2)


private theorem duo {a b c q w i j s t : ℕ} (hw : 0 < w)
    (hi : 29524*sigma 1 (w^2) < 39366*w^2)
    (ha : a.Prime) (hb : b.Prime) (hc : a.Coprime b)
    (hs : s = ∑ k∈range (2*i+1),a^k)
    (ht : t = ∑ k∈range (2*j+1),b^k)
    (hpow : a^i ∣ w) (hpow' : b^j ∣ w)
    (hx : 39366*(a^i*b^j)^2*c^2 < 29524*(s*t)*(c^2+c+1))
    (hq : q.Prime) (hd : q ∣ w) (hqa : q ≠ a) (hqb : q ≠ b) : c < q := by
  have h₁ := hq.coprime_iff_not_dvd.mpr (show ¬q ∣ a from fun h =>
    hqa ((ha.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one))
  have h₂ := hq.coprime_iff_not_dvd.mpr (show ¬q ∣ b from fun h =>
    hqb ((hb.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one))
  exact avoid hw hi ((hc.pow i j).mul_dvd_of_dvd_of_dvd hpow hpow')
    (smooth ha hb hc hs ht) hx hq hd ((h₁.pow_right i).mul_right (h₂.pow_right j))

private theorem three_index {e w : ℕ} (he : 9 ≤ e)
    (h : sigma 1 (3^e)*sigma 1 (w^2)+2=2*(3^e*w^2)) :
    29524*sigma 1 (w^2) < 39366*w^2 := by
  have hl := index_le (pow_pos (by decide : 0 < 3) e) (Nat.pow_dvd_pow 3 he)
  have hs : sigma 1 (3^9) = 29524 := by
    rw [sigma_one_apply_prime_pow Nat.prime_three];decide
  rw [hs] at hl
  exact Nat.lt_of_mul_lt_mul_right
    (show 29524*sigma 1 (w^2)*3^e < 39366*w^2*3^e by
      linarith only [Nat.mul_le_mul_right (sigma 1 (w^2)) hl,congrArg (3^9*·) h])

private theorem three_avoid {w : ℕ} (hw : 0 < w)
    (hi : 29524*sigma 1 (w^2) < 39366*w^2)
    (hf : 5^2 ∣ w) : ∀ q, q.Prime → q ∣ w → q ≠ 5 → 13 < q := by
  intro q hq hq' hn
  have hm : 781=sigma 1 ((5^2)^2) := by
    rw [←pow_mul,sigma_one_apply_prime_pow Nat.prime_five];decide
  exact avoid hw hi hf hm (by decide) hq hq'
    ((hq.coprime_iff_not_dvd.mpr (show ¬q ∣ 5 from fun h =>
      hn ((Nat.prime_five.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one))).pow_right 2)

private theorem three_without {w : ℕ} (ho : Odd w) (h3 : ¬3 ∣ w)
    (hi : 29524*sigma 1 (w^2) < 39366*w^2) (hl : 4*w^2 < 3*sigma 1 (w^2))
    (hs : ∀ d, d ∣ sigma 1 (w^2) → d%12=1 ∨ d%12=11) (hf : ¬5 ∣ w) :
    4 ≤ w.primeFactors.card := by
  have hm : ∀ q, q ∣ w → q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 := fun _ hd =>
    ⟨fun h => no_two ho (h ▸ hd),fun h => h3 (h ▸ hd),fun h => hf (h ▸ hd)⟩
  by_cases h7 : 7 ∣ w
  · by_cases h11 : 11 ∣ w
    · refine rank_bound (fun q => q=7 ∨ q=11 ∨ 23 < q) [7,11,29] ho.pos hl ?_
        (by decide +kernel) (by decide) (by decide)
      intro q hq hd
      refine or_iff_not_imp_left.mpr fun hq7 => or_iff_not_imp_left.mpr fun hq11 => ?_
      exact duo ho.pos hi (by decide : Nat.Prime 7) (by decide : Nat.Prime 11)
        (by decide) (i:=1) (j:=1) (s:=57) (t:=133) (by decide) (by decide)
        h7 h11 (by decide) hq hd hq7 hq11
    by_cases h13 : 13 ∣ w
    · have h7' := repeated hs (by decide : Nat.Prime 7) rfl (by decide) h7
      have h13' := repeated hs (by decide : Nat.Prime 13) rfl (by decide) h13
      refine rank_bound (fun q => q=7 ∨ q=13 ∨ 19 < q) [7,13,23] ho.pos hl ?_
        (by decide +kernel) (by decide) (by decide)
      intro q hq hd
      refine or_iff_not_imp_left.mpr fun hq7 => or_iff_not_imp_left.mpr fun hq13 => ?_
      exact duo ho.pos hi (by decide : Nat.Prime 7) (by decide : Nat.Prime 13)
        (by decide) (s:=2801) (t:=30941) (by decide) (by decide)
        h7' h13' (by decide) hq hd hq7 hq13
    exact rank_bound (fun q => (q≠2 ∧ q≠3 ∧ q≠5) ∧ q≠11 ∧ q≠13) [7,17,19]
      ho.pos hl (fun q _ hd => ⟨hm q hd,fun h => h11 (h ▸ hd),fun h => h13 (h ▸ hd)⟩)
      (by decide +kernel) (by decide) (by decide)
  · exact rank_bound (fun q => (q≠2 ∧ q≠3 ∧ q≠5) ∧ q≠7) [11,13,17]
      ho.pos hl (fun q _ hd => ⟨hm q hd,fun h => h7 (h ▸ hd)⟩)
      (by decide +kernel) (by decide) (by decide)


private theorem prime_skip {q : ℕ} (hq : q.Prime) :
    (251 < q → 257 ≤ q) ∧ (233 < q → 239 ≤ q) ∧ (89 < q → 97 ≤ q) := by
  have skip (n d : ℕ) (hl : 1 < d) (hu : d < n) (hd : d ∣ n) : q ≠ n := by
    intro hh
    rcases hq.eq_one_or_self_of_dvd d (hh.symm ▸ hd) with h|h <;> omega
  have h252 : q ≠ 252 := skip 252 2 (by decide) (by decide) (by decide)
  have h253 : q ≠ 253 := skip 253 11 (by decide) (by decide) (by decide)
  have h254 : q ≠ 254 := skip 254 2 (by decide) (by decide) (by decide)
  have h255 : q ≠ 255 := skip 255 3 (by decide) (by decide) (by decide)
  have h256 : q ≠ 256 := skip 256 2 (by decide) (by decide) (by decide)
  have h234 : q ≠ 234 := skip 234 2 (by decide) (by decide) (by decide)
  have h235 : q ≠ 235 := skip 235 5 (by decide) (by decide) (by decide)
  have h236 : q ≠ 236 := skip 236 2 (by decide) (by decide) (by decide)
  have h237 : q ≠ 237 := skip 237 3 (by decide) (by decide) (by decide)
  have h238 : q ≠ 238 := skip 238 2 (by decide) (by decide) (by decide)
  have h90 : q ≠ 90 := skip 90 2 (by decide) (by decide) (by decide)
  have h91 : q ≠ 91 := skip 91 7 (by decide) (by decide) (by decide)
  have h92 : q ≠ 92 := skip 92 2 (by decide) (by decide) (by decide)
  have h93 : q ≠ 93 := skip 93 3 (by decide) (by decide) (by decide)
  have h94 : q ≠ 94 := skip 94 2 (by decide) (by decide) (by decide)
  have h95 : q ≠ 95 := skip 95 5 (by decide) (by decide) (by decide)
  have h96 : q ≠ 96 := skip 96 2 (by decide) (by decide) (by decide)
  omega

private theorem rank_three {w b c : ℕ} (hw : 0 < w)
    (hl : 4*w^2 < 3*sigma 1 (w^2)) (hb : 5 < b) (hc : b < c)
    (he : 3*(5*(b*(c*1))) ≤ 4*((5-1)*((b-1)*((c-1)*1))))
    (hm : ∀ q, q.Prime → q ∣ w → q ≠ 5 → q ≠ b → c ≤ q) :
    4 ≤ w.primeFactors.card := by
  refine rank_bound (fun q => q=5 ∨ q=b ∨ c≤q) [5,b,c] hw hl
    (fun q hq hd => or_iff_not_imp_left.mpr fun h5 => or_iff_not_imp_left.mpr
      (hm q hq hd h5)) ?_ ?_ he
  · simp only [List.isChain_cons_cons]
    exact ⟨⟨by decide,fun k _ h => by omega⟩,⟨by omega,fun k _ h => by omega⟩,
      ⟨by omega,fun k _ h => by omega⟩,by simp⟩
  · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by decide)))

private theorem three_edge {w : ℕ} (ho : Odd w)
    (hi : 29524*sigma 1 (w^2) < 39366*w^2) (hl : 4*w^2 < 3*sigma 1 (w^2))
    (hf : 5^2 ∣ w) (h17 : 17^2 ∣ w) : 4 ≤ w.primeFactors.card := by
  by_cases hc : 5^3 ∣ w
  · refine rank_three (b:=17) (c:=257) ho.pos hl (by decide) (by decide) (by decide) ?_
    intro q hq hd hq5 hq17
    apply (prime_skip hq).1
    exact duo ho.pos hi Nat.prime_five (by decide : Nat.Prime 17)
      (by decide) (s:=19531) (t:=88741) (by decide) (by decide)
      hc h17 (by decide) hq hd hq5 hq17
  have hm : ∀ q, q.Prime → q ∣ w → q ≠ 5 → q ≠ 17 → 233 < q := by
    intro q hq hd hq5 hq17
    exact duo ho.pos hi Nat.prime_five (by decide : Nat.Prime 17)
      (by decide) (s:=781) (t:=88741) (by decide) (by decide)
      hf h17 (by decide) hq hd hq5 hq17
  obtain ⟨v,rfl⟩ := hf
  have hnv : ¬5 ∣ v := fun h => hc (Nat.mul_dvd_mul_left (5^2) h)
  have hcop := (Nat.prime_five.coprime_iff_not_dvd.mpr hnv).pow_left 2
  have hg : sigma 1 ((5^2)^2) = 781 := by
    rw [←pow_mul,sigma_one_apply_prime_pow Nat.prime_five];decide
  rw [mul_pow,isMultiplicative_sigma.map_mul_of_coprime (hcop.pow 2 2).gcd_eq_one,hg] at hl
  have hlt : 2500*v^2 < 2343*sigma 1 (v^2) := by linarith only [hl]
  have hv : 0 < v := Nat.pos_of_mul_pos_left ho.pos
  have hur : 3 ≤ v.primeFactors.card := by
    refine rank_bound (fun q => q=17 ∨ 239 ≤ q) [17,239] hv hlt ?_ ?_ (by decide) (by decide)
    · intro q hq hd
      exact or_iff_not_imp_left.mpr fun ht => (prime_skip hq).2.1
        (hm q hq (hd.trans (dvd_mul_left _ _)) (fun e => hnv (e ▸ hd)) ht)
    · simp only [List.isChain_cons_cons]
      exact ⟨⟨by decide,fun k _ h => by omega⟩,⟨by decide,fun k _ h => by omega⟩,by simp⟩
  rw [Nat.primeFactors_mul (by decide) hv.ne',Nat.primeFactors_pow _ (by decide),
    Nat.prime_five.primeFactors,Finset.singleton_union,
    Finset.card_insert_of_notMem (fun h => hnv (Nat.dvd_of_mem_primeFactors h))]
  omega

private theorem three_with {w : ℕ} (ho : Odd w)
    (hi : 29524*sigma 1 (w^2) < 39366*w^2) (hl : 4*w^2 < 3*sigma 1 (w^2))
    (hs : ∀ d, d ∣ sigma 1 (w^2) → d%12=1 ∨ d%12=11) (hf : 5^2 ∣ w) :
    4 ≤ w.primeFactors.card := by
  by_cases h17 : 17 ∣ w
  · exact three_edge ho hi hl hf
      (repeated hs (by decide : Nat.Prime 17) rfl (by decide) h17)
  by_cases h19 : 19 ∣ w
  · refine rank_three (b:=19) (c:=97) ho.pos hl (by decide) (by decide) (by decide) ?_
    intro q hq hd hq5 hq19
    apply (prime_skip hq).2.2
    exact duo ho.pos hi Nat.prime_five (by decide : Nat.Prime 19)
      (by decide) (s:=781) (t:=381) (j:=1) (by decide) (by decide)
      hf h19 (by decide) hq hd hq5 hq19
  by_cases h23 : 23 ∣ w
  · refine rank_bound (fun q => q=5 ∨ q=23 ∨ 47 < q) [5,23,53] ho.pos hl ?_
      (by decide +kernel) (by decide) (by decide)
    intro q hq hd
    refine or_iff_not_imp_left.mpr fun hq5 => or_iff_not_imp_left.mpr fun hq23 => ?_
    exact duo ho.pos hi Nat.prime_five (by decide : Nat.Prime 23)
      (by decide) (s:=781) (t:=553) (j:=1) (by decide) (by decide)
      hf h23 (by decide) hq hd hq5 hq23
  by_cases h29 : 29 ∣ w
  · refine rank_bound (fun q => q=5 ∨ q=29 ∨ 31 < q) [5,29,37] ho.pos hl ?_
      (by decide +kernel) (by decide) (by decide)
    intro q hq hd
    refine or_iff_not_imp_left.mpr fun hq5 => or_iff_not_imp_left.mpr fun hq29 => ?_
    exact duo ho.pos hi Nat.prime_five (by decide : Nat.Prime 29)
      (by decide) (s:=781) (t:=871) (j:=1) (by decide) (by decide)
      hf h29 (by decide) hq hd hq5 hq29
  refine rank_bound (fun q => q=5 ∨ 13 < q ∧ q≠17 ∧ q≠19 ∧ q≠23 ∧ q≠29) [5,31,37]
    ho.pos hl ?_ (by decide +kernel) (by decide) (by decide)
  intro q hq hd
  exact or_iff_not_imp_left.mpr fun hq5 =>
    ⟨three_avoid ho.pos hi hf q hq hd hq5,fun h => h17 (h ▸ hd),fun h => h19 (h ▸ hd),
      fun h => h23 (h ▸ hd),fun h => h29 (h ▸ hd)⟩


private theorem other_bounds {p w J : ℕ} (hp : p.Prime) (ho : Odd w)
    (hpc : p%48=19) (hc : Nat.Coprime p w) (hc' : Nat.Coprime (p+1) w)
    (hJ : 0<J) (hh : 2*w^2=p*(2*w^2-sigma 1 (w^2))+J) :
    3 ≤ w.primeFactors.card ∧
    (¬3 ∣ w → 7 ≤ w.primeFactors.card) ∧
    (¬5 ∣ w → p≠19 → 4 ≤ w.primeFactors.card) ∧
    (¬3 ∣ w → ¬5 ∣ w → 14 ≤ w.primeFactors.card) := by
  let D := 2*w^2-sigma 1 (w^2)
  have hj : p*D < 2*w^2 := by change 2*w^2=p*D+J at hh;omega
  have hl : 36*w^2 < 19*sigma 1 (w^2) := by
    have := Nat.mul_le_mul_right D (show 19 ≤ p by omega)
    dsimp [D] at *
    omega
  have ha : 3 ≤ w.primeFactors.card :=
    rank_bound (fun q => q≠2) [3,5] ho.pos hl (fun _ _ hd h => no_two ho (h ▸ hd))
      (by decide +kernel) (by decide) (by decide)
  refine ⟨ha,?_⟩
  by_cases h19 : p=19
  · subst p
    have h5 : ¬5 ∣ w := Nat.prime_five.coprime_iff_not_dvd.mp
      (hc'.of_dvd_left (by decide : 5 ∣ 19+1))
    have h19 := hp.coprime_iff_not_dvd.mp hc
    have hm (h3 : ¬3 ∣ w) : 14 ≤ w.primeFactors.card :=
      rank_bound (fun q => q≠2 ∧ q≠3 ∧ q≠5 ∧ q≠19)
        [7,11,13,17,23,29,31,37,41,43,47,53,59] ho.pos hl
        (fun _ _ hd => ⟨fun h => no_two ho (h ▸ hd),fun h => h3 (h ▸ hd),
          fun h => h5 (h ▸ hd),fun h => h19 (h ▸ hd)⟩)
        (by decide +kernel) (by decide) (by decide)
    exact ⟨fun h3 => le_trans (by decide) (hm h3),
      fun _ h => False.elim (h rfl),fun h3 _ => hm h3⟩
  have hu : 132*w^2 < 67*sigma 1 (w^2) := by
    have := Nat.mul_le_mul_right D (show 67 ≤ p by omega)
    dsimp [D] at *
    omega
  refine ⟨fun h3 => ?_,fun h5 _ => ?_,fun h3 h5 => ?_⟩
  · exact rank_bound (fun q => q≠2 ∧ q≠3) [5,7,11,13,17,19] ho.pos hu
      (fun _ _ hd => ⟨fun h => no_two ho (h ▸ hd),fun h => h3 (h ▸ hd)⟩)
      (by decide +kernel) (by decide) (by decide)
  · exact rank_bound (fun q => q≠2 ∧ q≠5) [3,7,11] ho.pos hu
      (fun _ _ hd => ⟨fun h => no_two ho (h ▸ hd),fun h => h5 (h ▸ hd)⟩)
      (by decide +kernel) (by decide) (by decide)
  · exact rank_bound (fun q => q≠2 ∧ q≠3 ∧ q≠5)
      [7,11,13,17,19,23,29,31,37,41,43,47,53] ho.pos hu
      (fun _ _ hd => ⟨fun h => no_two ho (h ▸ hd),fun h => h3 (h ▸ hd),
        fun h => h5 (h ▸ hd)⟩)
      (by decide +kernel) (by decide) (by decide)


/-- Special prime three: failure of the reconstructed power test. -/
def H1 : Prop :=
  ∀ w : ℕ, 1 < w → Odd w → ¬3 ∣ w → 4 ≤ w.primeFactors.card →
    (5 ∣ w → 25 ∣ w ∧ ∀ q, q.Prime → q ∣ w → q ≠ 5 → 13 < q) →
    let T := sigma 1 (w^2)
    let D := 2*w^2 - T
    let J := 2*w^2 % D
    let V := 2*((D-2)/J)+1
    let E := Nat.log 3 V
    0 < D → 2*w^2 / D = 3 → J % 12 = 11 → J ∣ D-2 →
    T % 12 = 1 → (∀ d, d ∣ T → d % 12 = 1 ∨ d % 12 = 11) →
    9 ≤ E → E % 8 = 1 →
    (∀ m, m ∣ (E+1)/2 → m % 4 = 1 ∧ ∀ d, d ∣ (3^m+1)/4 → d % 4 = 1) →
    3^E ≠ V

/-- Other special primes: quotient, exponent and divisor-class tests in w alone. -/
def H2 : Prop :=
  ∀ w : ℕ, 1 < w → Odd w → 3 ≤ w.primeFactors.card →
    (¬3 ∣ w → 7 ≤ w.primeFactors.card) →
    (¬3 ∣ w → ¬5 ∣ w → 14 ≤ w.primeFactors.card) →
    let D := 2*w^2 - sigma 1 (w^2)
    let p := 2*w^2 / D
    let J := 2*w^2 % D
    let V := (p-1)*((D-2)/J)+1
    let E := Nat.log p V
    0 < D → 0 < J → J ∣ D-2 →
    p.Prime → p % 48 = 19 → p.Coprime w → (p+1).Coprime w →
    (¬5 ∣ w → p ≠ 19 → 4 ≤ w.primeFactors.card) →
    (p+1)/4 ∣ (w^2+1)/2 → (∀ d, d ∣ (w^2+1)/2 → d % 4 = 1) →
    9 ≤ E → E % 8 = 1 →
    (∀ m, m ∣ (E+1)/2 → m % 4 = 1 ∧ ∀ d, d ∣ (p^m+1)/4 → d % 4 = 1) →
    p^E ≠ V


theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ u p e w _ hod hnp hp hp8 he he4 hc huform _ h
  subst u
  have ho : Odd w := by
    have := (Nat.odd_mul.mp hod).2
    rw [pow_two] at this
    exact (Nat.odd_mul.mp this).1
  have hw : 1 < w := by
    have h₀ := ho.pos
    by_contra! ht
    exact hnp ⟨p,e,hp,by omega,by rw [show w=1 by omega]; simp⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow e 2).gcd_eq_one] at h
  obtain ⟨hd,hj,_,heq,hdiv,hpow,hfactor,hs⟩ := extract_power hp hp8 he hc h
  obtain ⟨hle,h8,hm,hres,hwq,hws,hc'⟩ := class_filter hp hp8 he he4 ho hfactor
  rcases hres with h3|hr
  · subst h3
    have hn := hp.coprime_iff_not_dvd.mp hc
    obtain ⟨ha,ht,hj'⟩ := three_classes he4 ho hn h hs
    have hi := three_index hle h
    have hl : 4*w^2 < 3*sigma 1 (w^2) := by omega
    have hf : 5 ∣ w → 5^2 ∣ w := repeated ha Nat.prime_five rfl (by decide)
    have hrank : 4 ≤ w.primeFactors.card := by
      by_cases hv : 5 ∣ w
      · exact three_with ho hi hl ha (hf hv)
      exact three_without ho hn hi hl ha hv
    have hx := h₁ w hw ho hn hrank (fun h5 => ⟨hf h5,three_avoid ho.pos hi (hf h5)⟩)
      hd heq hj' hdiv ht ha
    change 2*((2*w^2-sigma 1 (w^2)-2)/(2*w^2%(2*w^2-sigma 1 (w^2))))+1=3^e at hpow
    rw [hpow,Nat.log_pow hp.one_lt] at hx
    exact hx hle h8 hm rfl
  · obtain ⟨ha,hb,hc5,hc35⟩ := other_bounds hp ho hr hc hc' hj hs
    have hx := h₂ w hw ho ha hb hc35 hd hj hdiv
    rw [heq] at hx
    specialize hx hp hr hc hc' hc5 hwq hws
    rw [hpow,Nat.log_pow hp.one_lt] at hx
    exact hx hle h8 hm rfl

end OMA.R_oeis_a191363_R1_H1_R1_H2_R1_H2_R1_H2_R1
