import OMAReductions.R_oeis_a191363_R1_H2_R1_H2_R1_H2_R1

/-!
# Reduction oeis-a191363.R1.H2.R1.H2.R1.H2.R1.H1.R1: recovering the fifth-power branch

Take the exponent-five case from @josephabickel's split, following the
odd-part balance used by @rickmanelius. Put A=2^(a+1), W=w², T=σ(W),
R=T−W, D=T−AR. For G_i=1+p+⋯+p^i the balance forces
  D=2+J G₄,  AW=pD+J=2p+J G₅,  0<J<D.
Thus p and J are the quotient and remainder of AW by D.

The three factors p+1, p³+1 and p²+p+1 of G₅ exclude odd a altogether
by elementary residue descents. Even a gives p≡1 mod 24, p≥193,
J≡1 mod 4, and every divisor of (p³+1)/2 is 1 mod 4.
When T<4AR we reconstruct A itself from w, leaving a one-variable test.
When T≥4AR the dyadic index is restricted by 51T<4A²R; the special
prime is below 4A/3 and all cofactor primes are at least 4A.

The descents use the same least-residue method as our odd-part companion
#293039. This reduction does not assume the separate two-prime analysis
in #251894, nor use its two-prime parametrization.
-/

-- Credit: @WahajAB

namespace OMA.R_oeis_a191363_R1_H2_R1_H2_R1_H2_R1_H1_R1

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



private theorem minus_two {d u : ℕ} (ho : Odd d) (h : 2*u^2 ≡ 1 [MOD d]) :
    d%8=1 ∨ d%8=7 := by
  induction d using Nat.strong_induction_on generalizing u with
  | h d ih =>
    by_cases hb : d=1
    · exact Or.inl (by rw [hb])
    have hp := ho.pos
    have hd : 1 < d := by omega
    obtain ⟨v,hv,hc⟩ := nearest hd u
    have hr : (2*v^2)%d=1 := by
      change 2*u^2%d=1%d at h
      rw [← Nat.mul_mod_mod,hc,Nat.mul_mod_mod,h,Nat.mod_eq_of_lt hd]
    let k := 2*v^2/d
    have hk : 1+d*k=2*v^2 := by rw [←hr];exact Nat.mod_add_div _ _
    have hkl : k < d := Nat.lt_of_mul_lt_mul_left (show d*k < d*d by omega)
    have hko := right_odd (d:=d) (k:=k) (by omega)
    have hz : (d*k)%8=1 ∨ (d*k)%8=7 := by have := tiny (v:=v); omega
    have ht := ih k hkl hko (u:=v) (by
      change 2*v^2%k=1%k
      rw [←hk,Nat.add_mul_mod_self_right])
    rw [Nat.mul_mod] at hz
    rcases ht with ht|ht <;> rw [ht] at hz <;> omega

private theorem plus_two {d u : ℕ} (ho : Odd d) (h : d ∣ 2*u^2+1) :
    d%8=1 ∨ d%8=3 := by
  induction d using Nat.strong_induction_on generalizing u with
  | h d ih =>
    by_cases hb : d=1
    · exact Or.inl (by rw [hb])
    have hp := ho.pos
    have hd : 1 < d := by omega
    obtain ⟨v,hv,hc⟩ := nearest hd u
    have hdiv : d ∣ 2*v^2+1 := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,←Nat.mul_mod_mod,hc,Nat.mul_mod_mod,←Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd h
    obtain ⟨k,hk⟩ := hdiv
    have hkl : k < d := Nat.lt_of_mul_lt_mul_left
      (show d*k < d*d by have := Nat.mul_le_mul hd hd;omega)
    have hko := right_odd (d:=d) (k:=k) (by omega)
    have hz : (d*k)%8=1 ∨ (d*k)%8=3 := by have := tiny (v:=v);omega
    have ht := ih k hkl hko (u:=v) (hk ▸ dvd_mul_left _ _)
    rw [Nat.mul_mod] at hz
    rcases ht with ht|ht <;> rw [ht] at hz <;> omega


private theorem fifth_factors {p : ℕ} (hp : p.Prime) :
    sigma 1 (p^5) = (p^3+1)*(p^2+p+1) ∧ p+1 ∣ p^3+1 := by
  constructor
  · rw [sigma_one_apply_prime_pow hp]
    simp only [sum_range_succ,range_zero,sum_empty]
    ring
  · obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hp.one_lt.le
    exact ⟨v^2+v+1,by rw [hv];ring⟩

private theorem fifth_cong {a w p J : ℕ} (hp : p.Prime) (hp4 : p%4=1)
    (he : 2^(a+1)*w^2=2*p+J*sigma 1 (p^5)) :
    let V := 2^a*w^2
    (p+1)/2 ∣ V+1 ∧ (p^3+1)/2 ∣ V^3+1 ∧
    V^3 ≡ 1 [MOD p^2+p+1] ∧ V ≡ p [MOD 3] := by
  intro V
  let f := (p+1)/2
  let t := (p^3+1)/2
  let g := p^2+p+1
  have hf : 2*f=p+1 := by dsimp [f];omega
  have hc : p^3%4=1 := by rw [Nat.pow_mod,hp4]
  have ht : 2*t=p^3+1 := by dsimp [t];omega
  obtain ⟨hd,hfg⟩ := fifth_factors hp
  have hm (d : ℕ) (h : 2*d ∣ sigma 1 (p^5)) : V ≡ p [MOD d] := by
    apply Nat.ModEq.mul_left_cancel' (by decide : (2:ℕ)≠0)
    have hl : 2*V=2*p+J*sigma 1 (p^5) := by
      dsimp [V];rw [pow_succ] at he;linarith only [he]
    rw [hl]
    simpa only [add_zero] using
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right h J)).add_left (2*p)
  have h1 := hm f (by rw [hd,hf];exact dvd_mul_of_dvd_left hfg _)
  have h3 := hm t (by rw [hd,ht];exact dvd_mul_right _ _)
  have hg := hm g (by rw [hd,←ht];exact ⟨t,by dsimp [g];ring⟩)
  refine ⟨?_,?_,?_,?_⟩
  · exact Nat.modEq_zero_iff_dvd.mp ((h1.add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr (hf ▸ dvd_mul_left f 2)))
  · exact Nat.modEq_zero_iff_dvd.mp (((h3.pow 3).add_right 1).trans
      (Nat.modEq_zero_iff_dvd.mpr (ht ▸ dvd_mul_left t 2)))
  · apply (hg.pow 3).trans
    have hs : p^3=1+g*(p-1) := by
      dsimp [g]
      linarith only [congrArg ((p^2+p+1)*·) (Nat.sub_add_cancel hp.one_lt.le)]
    change p^3%g=1%g
    rw [hs,Nat.add_mul_mod_self_left]
  · have hp3 : p%3 ≠ 0 := by
      intro hh
      have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hh)
      omega
    rcases (show p%3=1 ∨ p%3=2 by omega) with h|h
    · exact hg.of_dvd (by
        rw [Nat.dvd_iff_mod_eq_zero]
        dsimp [g]
        rw [Nat.add_mod,Nat.add_mod (p^2) p,Nat.pow_mod,h])
    · exact h1.of_dvd (by rw [Nat.dvd_iff_mod_eq_zero];omega)


private theorem fifth_even {a w p J : ℕ} (hp : p.Prime) (hp4 : p%4=1)
    (he : 2^(a+1)*w^2=2*p+J*sigma 1 (p^5)) :
    Even a ∧ p%24=1 ∧ (∀ d, d ∣ (p^3+1)/2 → d%4=1) := by
  have hc : p^3%4=1 := by rw [Nat.pow_mod,hp4]
  have hf : Odd ((p+1)/2) := Nat.odd_iff.mpr (by omega)
  have ht : Odd ((p^3+1)/2) := Nat.odd_iff.mpr (by omega)
  obtain ⟨hu,hv,hg,hm⟩ := fifth_cong hp hp4 he
  rcases Nat.even_or_odd a with ha|⟨k,hk⟩
  · refine ⟨ha,?_⟩
    obtain ⟨k,hk⟩ := ha
    let x := 2^k*w
    have hx : 2^a*w^2=x^2 := by dsimp [x]; rw [hk,pow_add];ring
    rw [hx] at hu hv hm
    have hy : x^2%3=0 ∨ x^2%3=1 := by
      rw [Nat.pow_mod]
      rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with h|h|h <;> rw [h] <;> decide
    have hp3 : p%3 ≠ 0 := by
      intro hh
      have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hh)
      omega
    change x^2%3=p%3 at hm
    have := plus_descent hf hu
    refine ⟨by omega,?_⟩
    rw [show (x^2)^3=(x^3)^2 by ring] at hv
    exact fun d hd => plus_descent (ht.of_dvd_nat hd) (hd.trans hv)
  · let x := 2^k*w
    have hx : 2^a*w^2=2*x^2 := by dsimp [x]; rw [hk,pow_succ,two_mul,pow_add];ring
    rw [hx] at hu hv hg
    rw [show (2*x^2)^3=2*(2*x^3)^2 by ring] at hv hg
    have hg' : Odd (p^2+p+1) := by
      have hl : p^2%4=1 := by rw [Nat.pow_mod,hp4]
      exact Nat.odd_iff.mpr (by omega)
    have h1 := plus_two hf hu
    have h3 := plus_two ht hv
    have h2 := minus_two hg' hg
    have hu' : p%16=1 ∨ p%16=5 := by omega
    rcases hu' with h|h
    · have : p^2%8=1 := by rw [Nat.pow_mod,show p%8=1 by omega]
      omega
    · have : p^3%16=13 := by rw [Nat.pow_mod,h]
      omega

private theorem first_prime {p : ℕ} (hp : p.Prime) (hp24 : p%24=1)
    (hall : ∀ d, d ∣ (p^3+1)/2 → d%4=1) : 193 ≤ p := by
  have ht : (1 < p ∧ p%24=1 ∧ p<193) →
      p=25 ∨ p=49 ∨ p=73 ∨ p=97 ∨ p=121 ∨ p=145 ∨ p=169 := by omega
  by_contra! hx
  rcases ht ⟨hp.one_lt,hp24,hx⟩ with e|e|e|e|e|e|e <;> subst p
  · exact (by decide +kernel : ¬ Nat.Prime 25) hp
  · exact (by decide +kernel : ¬ Nat.Prime 49) hp
  · exact (by decide : ¬ (7:ℕ)%4=1) (hall 7 (by decide +kernel))
  · exact (by decide : ¬ (7:ℕ)%4=1) (hall 7 (by decide +kernel))
  · exact (by decide +kernel : ¬ Nat.Prime 121) hp
  · exact (by decide +kernel : ¬ Nat.Prime 145) hp
  · exact (by decide +kernel : ¬ Nat.Prime 169) hp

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



private theorem recover {p w A T R : ℕ} (hp : p.Prime) (hA : 0 < A)
    (hAp : A < p) (hc : Nat.Coprime p w) (hR : T=w^2+R)
    (h : sigma 1 (p^5)*((A-1)*T)+2=p^5*(A*w^2)) :
    let D := T - A*R
    let J := A*w^2 % D
    A*R < T ∧ 0 < J ∧ A*w^2/D=p ∧ D=2+J*∑ i∈range 5,p^i ∧
    A*w^2=2*p+J*sigma 1 (p^5) ∧ p*D<A*w^2 := by
  intro D J
  let V := sigma 1 (p^5)
  let S := ∑ i ∈ range 5, p^i
  have hv : V = p*S+1 := by
    rw [show V=∑ i ∈ range (5+1),p^i from sigma_one_apply_prime_pow hp,geom_sum_succ]
  have hv' : V = p^5+S := by
    rw [show V=∑ i ∈ range (5+1),p^i from sigma_one_apply_prime_pow hp,geom_sum_succ']
  have hS : 3 ≤ S := by
    have hh : (∑ i ∈ range 2,p^i) ≤ S :=
      sum_le_sum_of_subset (range_mono (show 2 ≤ 5 by decide))
    rw [geom_sum_succ,geom_sum_succ] at hh
    simp only [range_zero,sum_empty,mul_zero,zero_add,mul_one] at hh
    have := hp.two_le
    omega
  have hlt : (A-1)*T < A*w^2 := by
    by_contra! hn
    linarith only [Nat.mul_le_mul (show p^5 ≤ sigma 1 (p^5) by change p^5 ≤ V; omega) hn,h]
  have hb : A*w^2+A*R=(A-1)*T+T := by
    linarith only [congrArg (·*T) (Nat.sub_add_cancel hA),congrArg (A*·) hR]
  have ht : A*R < T := by omega
  have hd : 0 < D := Nat.sub_pos_of_lt ht
  have hsum : D+(A-1)*T=A*w^2 := by have := Nat.sub_add_cancel ht.le;omega
  have hi : D + p*D*S = 2 + A*w^2*S := by
    change V*((A-1)*T)+2=p^5*(A*w^2) at h
    linarith only [congrArg (V*·) hsum,congrArg (·*D) hv,
      congrArg (·*(A*w^2)) hv',h]
  have ha : p*D ≤ A*w^2 := by
    by_contra! hn
    have hh := Nat.mul_le_mul_right S (show A*w^2+1 ≤ p*D from hn)
    linarith only [hh,hi,hS,hd]
  let j := A*w^2-p*D
  have hj : j+p*D=A*w^2 := Nat.sub_add_cancel ha
  have hpos : 0 < j := by
    by_contra! hn
    have hh : p ∣ A*w^2 := ⟨D,by omega⟩
    have hpa := Nat.le_of_dvd hA ((hc.pow_right 2).dvd_of_dvd_mul_right hh)
    omega
  have hdj : D = 2 + j*S := by linarith only [congrArg (·*S) hj,hi]
  have hjd : j < D := by
    have := Nat.mul_le_mul_left j hS
    omega
  have hej : J=j := by
    change A*w^2%D=j
    rw [←hj,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hjd]
  rw [hej]
  refine ⟨ht,hpos,?_,hdj,?_,by omega⟩
  · rw [←hj,mul_comm p D,Nat.add_mul_div_left _ _ hd,Nat.div_eq_of_lt hjd,zero_add]
  · change A*w^2=2*p+j*V
    linarith only [congrArg (j*·) hv,hj,congrArg (p*·) hdj]

private theorem gain {w : ℕ} (hw : 1 < w) : w^2 < sigma 1 (w^2) := by
  have h2 : 1 < w^2 := one_lt_pow₀ hw (by decide)
  have hs : ({1,w^2} : Finset ℕ) ⊆ (w^2).divisors := by
    intro x hx
    apply Nat.mem_divisors.mpr
    refine ⟨?_,by omega⟩
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact one_dvd _
    · exact dvd_rfl
  have ht := sum_le_sum_of_subset (f:=fun x:ℕ => x) hs
  rw [sum_insert (by simp;omega),sum_singleton] at ht
  rw [sigma_one_apply]
  omega

private theorem spread {q w R : ℕ} (hw : 1 < w) (hq : q.Prime)
    (hd : q ∣ w) (hR : sigma 1 (w^2)=w^2+R) : w^2 < q*R := by
  have hm := index_le (Nat.pow_pos (by omega : 0<w) (n:=2)) (pow_dvd_pow_of_dvd hd 2)
  rw [sigma_one_apply_prime_pow hq,hR] at hm
  simp only [sum_range_succ,range_zero,sum_empty] at hm
  have he : 0 < w^2 := Nat.pow_pos (by omega)
  exact Nat.lt_of_mul_lt_mul_right (show w^2*q<q*R*q by linarith only [hm,he])


private theorem dyadic_mod {k : ℕ} (hk : 0 < k) : (2*4^k)%24=8 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction i with
  | zero => decide
  | succ i ih =>
    rw [pow_succ,←mul_assoc,Nat.mul_mod,ih]

private theorem jump {p A J w : ℕ} (hp : p.Prime) (hp24 : p%24=1) (hA : A%24=8)
    (he : A*w^2=2*p+J*sigma 1 (p^5)) :
    J%4=1 := by
  have ha : A*w^2%8=0 := by rw [Nat.mul_mod,show A%8=0 by omega,zero_mul];rfl
  have hv : sigma 1 (p^5)%8=6 := by
    rw [(fifth_factors hp).1,Nat.mul_mod,Nat.add_mod (p^3) 1,Nat.add_mod (p^2+p) 1,
      Nat.add_mod (p^2) p,Nat.pow_mod p 3,Nat.pow_mod p 2,show p%8=1 by omega]
  rw [he,Nat.add_mod,Nat.mul_mod J,hv] at ha
  omega

private theorem high_ratio {A T R W D p J k : ℕ} (hA : A=2*4^k) (hk : 0 < k)
    (hR : 0 < R) (hw : T=W+R) (ht : A*R<T) (hs : T<4*A*R)
    (hd : D=T-A*R) (hj : 3*J<D) (he : A*W=p*D+J) :
    Nat.log 4 (T/(2*R))=k ∧ 4*A≤3*p := by
  have hpos : 0 < D := by omega
  constructor
  · apply (Nat.log_eq_iff (Or.inl hk.ne')).mpr
    constructor
    · apply (Nat.le_div_iff_mul_le (by omega : 0<2*R)).mpr
      rw [hA] at ht
      linarith only [ht]
    · apply (Nat.div_lt_iff_lt_mul (by omega : 0<2*R)).mpr
      rw [hA] at hs
      rw [pow_succ]
      linarith only [hs]
  · have hv : A%24=8 := hA.symm ▸ dyadic_mod hk
    have hay : 0 < A := by omega
    rw [mul_assoc] at hs
    have hsa : (A-1)*4*D≤(A-1)*3*T := by
      rw [mul_assoc,mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    have heq : (A-1)*T+D=p*D+J := by
      have hh : D+A*R=T := by omega
      linarith only [hh,he,congrArg (A*·) hw,congrArg (·*T) (Nat.sub_add_cancel hay)]
    have hcmp : 4*A*D<(3*p+2)*D := by
      linarith only [hsa,heq,hj,congrArg (·*D) (Nat.sub_add_cancel hay)]
    have := Nat.lt_of_mul_lt_mul_right hcmp
    omega

private theorem low_ratio {A T R W D p k : ℕ} (hA : A=2*4^k) (hk : 0 < k)
    (hR : 0 < R) (hw : T=W+R) (hs : 4*A*R≤T)
    (hd : D=T-A*R) (hp : 193 ≤ p) (hp24 : p%24=1) (hAp : A < p)
    (he : p*D<A*W) :
    4 ≤ k ∧ 3*p<4*A ∧ 51*T<4*A^2*R := by
  have hv : A%24=8 := hA.symm ▸ dyadic_mod hk
  have hay : 0 < A := by omega
  have hl : 3*p<4*A := by
    have ht : 3*T≤4*D := by rw [mul_assoc] at hs;omega
    have hh : 3*p*T<4*A*T := by
      have hr : W<T := by omega
      linarith only [he,Nat.mul_le_mul_left p ht,Nat.mul_lt_mul_of_pos_left hr hay]
    exact Nat.lt_of_mul_lt_mul_right hh
  refine ⟨?_,hl,?_⟩
  · by_contra! hn
    have := Nat.pow_le_pow_right (by decide : 0<4) (show k≤3 by omega)
    omega
  · have ht : A*R ≤ T := by rw [mul_assoc] at hs;omega
    have hh : D+A*R=T := hd ▸ Nat.sub_add_cancel ht
    have hgap : A+17 ≤ p := by omega
    linarith only [congrArg (p*·) hh,he,congrArg (A*·) hw,Nat.mul_le_mul_right T hgap,
      Nat.mul_le_mul_right (A*R) hl.le,Nat.zero_le (A*R)]


/-- High quotient: reconstruct the dyadic scale and special prime from w alone. -/
def H1 : Prop :=
  ∀ w : ℕ, 1 < w → Odd w →
    let T := sigma 1 (w^2)
    let R := T-w^2
    let k := Nat.log 4 (T/(2*R))
    let A := 2*4^k
    let D := T-A*R
    let p := A*w^2/D
    let J := A*w^2%D
    0 < k → A*R < T → T < 4*A*R → (∀ q, q.Prime → q ∣ w → A < q) →
    4*A ≤ 3*p → p.Prime → p.Coprime w → 193 ≤ p → p%24=1 →
    (∀ d, d ∣ (p^3+1)/2 → d%4=1) → J%4=1 →
    D ≠ 2 + J * ∑ i ∈ range 5, p^i

/-- Low quotient: large, separated cofactor primes and a restricted dyadic scale. -/
def H2 : Prop :=
  ∀ w k : ℕ, 1 < w → Odd w → 4 ≤ k →
    let T := sigma 1 (w^2)
    let R := T-w^2
    let A := 2*4^k
    let D := T-A*R
    let p := A*w^2/D
    let J := A*w^2%D
    4*A*R ≤ T → 51*T < 4*A^2*R → (∀ q, q.Prime → q ∣ w → 4*A ≤ q) →
    A < p → 3*p < 4*A → p.Prime → p.Coprime w → 193 ≤ p → p%24=1 →
    (∀ d, d ∣ (p^3+1)/2 → d%4=1) → J%4=1 →
    D ≠ 2 + J * ∑ i ∈ range 5, p^i


theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h₁ h₂ a u b p w ha _ hod _ hnp hlarge hrel hp hp4 hc hform _ h
  rw [hform] at hod hlarge hnp hrel h
  let A := 2^(a+1)
  let T := sigma 1 (w^2)
  let R := T-w^2
  let D := T-A*R
  let J := A*w^2%D
  have hA : 0 < A := by dsimp [A]; exact Nat.pow_pos (by decide)
  have hAp : A < p := hlarge p hp
    (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 5≠0)) _)
  have ho : Odd w := by
    have := (Nat.odd_mul.mp hod).2
    rw [pow_two] at this
    exact (Nat.odd_mul.mp this).1
  have hw : 1 < w := by
    have h₀ := ho.pos
    by_contra! ht
    exact hnp ⟨p,5,hp,by decide,by rw [show w=1 by omega]; simp⟩
  have hq (q : ℕ) (hqp : q.Prime) (hdq : q ∣ w) : A < q :=
    hlarge q hqp (dvd_mul_of_dvd_right (hdq.trans (dvd_pow_self _ (by decide : 2≠0))) _)
  have ht : w^2 < T := gain hw
  have hR : 0 < R := Nat.sub_pos_of_lt ht
  have hr : T=w^2+R := (Nat.add_sub_of_le ht.le).symm
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow 5 2).gcd_eq_one] at h
  change sigma 1 (p^5)*T=p^5*w^2+b at h
  change p^5*w^2=(A-1)*b+2 at hrel
  have he : sigma 1 (p^5)*((A-1)*T)+2=p^5*(A*w^2) := by
    linarith only [congrArg ((A-1)*·) h,hrel,
      congrArg (·*(p^5*w^2)) (Nat.sub_add_cancel hA)]
  obtain ⟨hpos,hj,heq,hdj,hfactor,hlt⟩ := recover hp hA hAp hc hr he
  obtain ⟨⟨k,hk⟩,hp24,hall⟩ := fifth_even hp hp4 hfactor
  have hk' : 0 < k := by omega
  have hscale : A=2*4^k := by
    dsimp [A]
    rw [hk,pow_succ,←two_mul,pow_mul]
    ring
  have hmod : A%24=8 := hscale.symm ▸ dyadic_mod hk'
  have hj4 := jump hp hp24 hmod hfactor
  have hp193 := first_prime hp hp24 hall
  rcases lt_or_ge T (4*A*R) with hs|hs
  · have hjd : 3*J<D := by
      have hh : 3 ≤ ∑ i ∈ range 5,p^i := by
        have hm := sum_le_sum_of_subset (f:=fun i:ℕ => p^i)
          (range_mono (show 2 ≤ 5 by decide))
        rw [geom_sum_succ,geom_sum_succ] at hm
        simp only [range_zero,sum_empty,mul_zero,zero_add,mul_one] at hm
        omega
      have ht' := Nat.mul_le_mul_left J hh
      rw [mul_comm J 3] at ht'
      have hz : D=2+J*∑ i∈range 5,p^i := hdj
      omega
    have hw' : A*w^2=p*D+J := by
      rw [heq.symm,mul_comm (A*w^2/D) D,add_comm]
      exact (Nat.mod_add_div _ _).symm
    obtain ⟨hlog,hhi⟩ := high_ratio hscale hk' hR hr hpos hs rfl hjd hw'
    have hh := h₁ w hw ho
    change Nat.log 4 (T/(2*R))=k at hlog
    dsimp only at hh
    dsimp only [R,T] at hlog heq
    rw [hlog,←hscale,heq] at hh
    exact hh hk' hpos hs hq hhi hp hc hp193 hp24 hall hj4 hdj
  · obtain ⟨hk4,hlo,hwin⟩ := low_ratio hscale hk' hR hr hs rfl hp193 hp24 hAp hlt
    have hq' (q : ℕ) (hqp : q.Prime) (hdq : q ∣ w) : 4*A ≤ q := by
      have hv := spread hw hqp hdq hr
      by_contra! hh
      have := Nat.mul_le_mul_right R (show q+1≤4*A from hh)
      rw [add_mul,one_mul] at this
      omega
    have hh := h₂ w k hw ho hk4
    dsimp only at hh
    dsimp only [R,T] at heq
    rw [←hscale,heq] at hh
    exact hh hs hwin hq' hAp hlo hp hc hp193 hp24 hall hj4 hdj

end OMA.R_oeis_a191363_R1_H2_R1_H2_R1_H2_R1_H1_R1
