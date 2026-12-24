import OMAReductions.R_oeis_a191363_R1_H1_R1_H1_R1

/-!
# Reduction oeis-a191363.R1.H1.R1.H1.R1.H2.R1: delete an odd-exponent block

Continue @dogaozden's local-congruence split in the odd 1 mod 4 case.
Write n = p^e V with e odd and gcd(p,V)=1. Let S=σ(V), D=2V−S and
g=1+p+⋯+p^(e−1). The balance forces D=2+Jg and S=Jp^e+2(p−1),
with J=2V−pD strictly between 0 and D. Thus the remaining V alone
determines the deleted prime p by floor division.

* If S is even, J is even, so 2p^e<S. The deleted block p^e is the
  least nonnegative inverse of V modulo S. It suffices to bound this
  inverse times J from below, with no guess of p or e.
* Otherwise V=w². Then (p+1)/2 divides w²+1 and all its divisors are
  1 mod 4 by descent. This forces p≡1 mod 24 and p≥73. Also 8 divides
  σ(p^e), so e≡7 mod 8. It suffices to exclude a pure power of p⁸
  in the normalized quotient determined solely by w.
-/

namespace OMA.R_oeis_a191363_R1_H1_R1_H1_R1_H2_R1

open ArithmeticFunction Finset

private theorem right_odd {d k : ℕ} (h : (d*k)%2 = 1) : Odd k := by
  apply Nat.odd_iff.mpr
  rw [Nat.mul_mod] at h
  by_contra! e
  rw [show k%2 = 0 by omega,mul_zero] at h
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
    have hb : v+x = d := Nat.sub_add_cancel hl.le
    refine ⟨v,by omega,?_⟩
    have eq : v^2+d*(2*x) = x^2+d*d := by rw [←hb];ring
    calc
      _ = (v^2+d*(2*x))%d := (Nat.add_mul_mod_self_left _ _ _).symm
      _ = _ := by rw [eq,Nat.add_mul_mod_self_left,he]
  exact ⟨v,by rw [show 4*v^2 = 2*v*(2*v) by ring]; exact Nat.mul_le_mul hv hv,hc⟩

private theorem plus_descent {d u : ℕ} (ho : Odd d) (h : d ∣ u^2+1) :
    d%4 = 1 := by
  induction d using Nat.strong_induction_on generalizing u with
  | h d ih =>
    by_cases hb : d = 1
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
    have hz : (d*k)%4 = 1 ∨ (d*k)%8 = 2 := by
      have := tiny (v:=v)
      omega
    rcases Nat.even_or_odd k with ⟨r,hr⟩|hr
    · rw [hr,mul_add] at hz hk
      have he : (d*r)%4 = 1 := by omega
      have ht := ih r (by omega) (right_odd (d:=d) (by omega)) (u:=v)
        (hk ▸ dvd_add (dvd_mul_left r d) (dvd_mul_left r d))
      rw [Nat.mul_mod,ht,mul_one,Nat.mod_mod] at he
      exact he
    have he : (d*k)%4 = 1 := by
      have := Nat.odd_iff.mp (ho.mul hr)
      omega
    have ht := ih k hkl hr (u:=v) (hk ▸ dvd_mul_left k d)
    rw [Nat.mul_mod,ht,mul_one,Nat.mod_mod] at he
    exact he

private theorem prime_mod {p : ℕ} (hp : p.Prime) (hp8 : p%8 = 1)
    (hdiv : ∀ q, q.Prime → q ∣ (p+1)/2 → q%4 = 1) :
    p%24 = 1 ∧ 73 ≤ p := by
  have h3 : p%3 = 1 := by
    by_contra! hn
    rcases (show p%3 = 0 ∨ p%3 = 2 by omega) with h|h
    · have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
      omega
    · have := hdiv 3 Nat.prime_three (by omega)
      contradiction
  have h24 : p%24 = 1 := by omega
  refine ⟨h24,?_⟩
  by_contra! h
  rcases (show p = 25 ∨ p = 49 by have := hp.one_lt;omega) with h|h <;> subst p
  · exact (by decide +kernel : ¬ Nat.Prime 25) hp
  · exact (by decide +kernel : ¬ Nat.Prime 49) hp

private theorem geom_class {b p : ℕ} (h : p ≡ 1 [MOD b]) (m : ℕ) :
    (∑ i∈range m,p^i) ≡ m [MOD b] := by
  induction m with
  | zero => rw [range_zero,sum_empty]
  | succ m ih =>
    rw [geom_sum_succ]
    simpa only [one_mul] using (h.mul ih).add_right 1

private theorem decompose (n : ℕ) : Odd n →
    (IsSquare n ∧ Odd (sigma 1 n)) ∨
    (sigma 1 n % 2 = 0 ∧ ∃ p e v : ℕ, p.Prime ∧ Odd e ∧ p.Coprime v ∧ n = p^e*v) := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero =>
    intro h
    exact (by decide : ¬ Odd 0) h |>.elim
  | one =>
    intro _
    exact Or.inl ⟨⟨1,rfl⟩,by simp⟩
  | prime_pow p e hp he =>
    intro ho
    have hpo := ho.of_dvd_nat (dvd_pow_self p he.ne')
    have hc : p ≡ 1 [MOD 2] := Nat.odd_iff.mp hpo
    have hg := geom_class hc (e+1)
    change (∑ i ∈ range (e+1), p^i)%2 = (e+1)%2 at hg
    rw [sigma_one_apply_prime_pow hp]
    rcases Nat.even_or_odd e with ⟨t,ht⟩|ht
    · exact Or.inl ⟨⟨p^t,by rw [ht,pow_add]⟩,Nat.odd_iff.mpr (by omega)⟩
    · have := Nat.odd_iff.mp ht
      exact Or.inr ⟨by omega,p,e,1,hp,ht,Nat.coprime_one_right _,by rw [mul_one]⟩
  | coprime a b ha hb hab ia ib =>
    intro h
    obtain ⟨hoa,hob⟩ := Nat.odd_mul.mp h
    rw [isMultiplicative_sigma.map_mul_of_coprime hab]
    rcases ia hoa with ⟨sa,oa⟩|⟨ea,p,e,v,hp,he,hc,hs⟩
    · rcases ib hob with ⟨sb,ob⟩|⟨eb,p,e,v,hp,he,hc,hs⟩
      · exact Or.inl ⟨sa.mul sb,oa.mul ob⟩
      have hd : p ∣ b := hs.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p he.pos.ne') v
      exact Or.inr ⟨by rw [Nat.mul_mod,eb,mul_zero,Nat.zero_mod],p,e,v*a,hp,he,
        hc.mul_right (Nat.Coprime.coprime_dvd_left hd hab.symm),by rw [hs];ring⟩
    · have hd : p ∣ a := hs.symm ▸ dvd_mul_of_dvd_left (dvd_pow_self p he.pos.ne') v
      exact Or.inr ⟨by rw [Nat.mul_mod,ea,zero_mul,Nat.zero_mod],p,e,v*b,hp,he,
        hc.mul_right (Nat.Coprime.coprime_dvd_left hd hab),by rw [hs,mul_assoc]⟩

private theorem square4 {w : ℕ} (ho : Odd w) : w^2%4=1 := by
  have := Nat.odd_iff.mp ho
  rw [Nat.pow_mod]
  rcases (show w%4=1 ∨ w%4=3 by omega) with h|h <;> rw [h]

private theorem pair_sum (p t : ℕ) : p+1 ∣ ∑ i∈range (2*t+1+1),p^i := by
  induction t with
  | zero =>
    refine ⟨1,?_⟩
    simp [sum_range_succ,add_comm]
  | succ t ih =>
    obtain ⟨z,hz⟩ := ih
    let n := 2*t+1+1
    refine ⟨z+p^n,?_⟩
    rw [show 2*(t+1)+1+1=n+1+1 by unfold n;omega,sum_range_succ,sum_range_succ,
        pow_succ p n]
    change (∑ i∈range n,p^i)=(p+1)*z at hz
    rw [hz]
    ring


private theorem base_residue {p e v : ℕ} (hp : Odd p) (he : Odd e)
    (hv : Odd v) (h4 : p^e*v%4=1) (hsq : IsSquare v) : p%4=1 := by
  obtain ⟨w,rfl⟩ := hsq
  obtain ⟨t,rfl⟩ := he
  have hw := (Nat.odd_mul.mp hv).1
  rw [←pow_two, pow_succ,pow_mul,Nat.mul_mod,square4 hw,mul_one,Nat.mod_mod,
      Nat.mul_mod,Nat.pow_mod, square4 hp,one_pow,Nat.mod_eq_of_lt (show 1 < 4 by decide),
      one_mul,Nat.mod_mod] at h4
  exact h4

private theorem recover {p e V S : ℕ} (hp : p.Prime) (ho : Odd p) (he : Odd e)
    (hv : Odd V) (hc : p.Coprime V) (h4 : p^e*V%4=1)
    (hsq : Odd S → IsSquare V)
    (heq : (∑ i∈range (e+1),p^i)*S+2 = 2*(p^e*V)) :
    let D := 2*V-S
    let J := 2*V-p*D
    D+S=2*V ∧ 0<J ∧ J<D ∧ 3≤D ∧ 2*V/D=p ∧
    S=J*p^e+2*(p-1) ∧ 2*V=J*(∑ i∈range (e+1),p^i)+2*p := by
  intro D J
  let g := ∑ i∈range e,p^i
  have hpo := hp.one_lt
  have hg : 1≤g := by
    unfold g
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.pos.ne'
    rw [geom_sum_succ]
    omega
  have hgp : g+p^e=p*g+1 := by
    unfold g
    rw [←sum_range_succ,geom_sum_succ]
  rw [sum_range_succ] at heq ⊢
  change (g+p^e)*S+2=2*(p^e*V) at heq
  have hs : S<2*V := by
    apply Nat.lt_of_mul_lt_mul_right (a:=p^e)
    linarith only [heq,Nat.zero_le (g*S)]
  have hd : D+S=2*V := Nat.sub_add_cancel hs.le
  have hdP : D*p^e=S*g+2 := by
    linarith only [heq,congrArg (· * p^e) hd]
  have hgd : D+p*D*g=2*V*g+2 := by
    linarith only [hdP,congrArg (D*·) hgp,congrArg (· * g) hd]
  have hge : 2≤D := by
    by_contra! hz
    have he1 : D=1 := by omega
    rw [he1,mul_one] at hgd
    have hm := base_residue ho he hv h4 (hsq (Nat.odd_iff.mpr (by omega)))
    have hv2 := Nat.odd_iff.mp hv
    rcases le_or_gt p (2*V) with h|h
    · have := Nat.mul_le_mul_right g h
      omega
    have h' : 2*V+2≤p := by omega
    have := Nat.mul_le_mul_right g h'
    rw [add_mul] at this
    omega
  have hj : p*D<2*V := by
    rcases lt_trichotomy (p*D) (2*V) with h|h|h
    · exact h
    · have hpm : p ∣ 2*V := ⟨D,h.symm⟩
      rcases hp.dvd_mul.mp hpm with h'|h'
      · have := (Nat.prime_two.eq_one_or_self_of_dvd p h')
        have := Nat.odd_iff.mp ho
        omega
      exact (hp.coprime_iff_not_dvd.mp hc h').elim
    have := Nat.mul_le_mul_right g (show 2*V+1≤p*D by omega)
    rw [add_mul,one_mul] at this
    omega
  have hjd : J+p*D=2*V := Nat.sub_add_cancel hj.le
  have hgj : D=J*g+2 := by
    linarith only [hgd,congrArg (· * g) hjd]
  have hjp : 0<J := by omega
  have hbound := Nat.mul_le_mul_left J hg
  rw [mul_one] at hbound
  have hjl : J<D := by omega
  have hdq : 2*V/D=p := by
    apply Nat.div_eq_of_lt_le
    · omega
    rw [add_mul,one_mul]
    omega
  have hjp' : S=J*p^e+2*(p-1) := by
    linarith only [heq,congrArg (· * p^e) hjd,congrArg (p*·) hdP,
      congrArg (· * S) hgp,show p-1+1=p by omega]
  refine ⟨hd,hjp,hjl,by omega,hdq,hjp',?_⟩
  change 2*V=J*(g+p^e)+2*p
  linarith only [hgj,hjp',hd,show p-1+1=p by omega]

private theorem invert {P V G S : ℕ} (he : P*V=G*S+1) (hl : P<S) :
    V.Coprime S ∧ ((V:ZMod S)⁻¹).val=P := by
  have hc : V.Coprime S := by
    have hd := Nat.gcd_dvd_left V S
    have hx : V.gcd S ∣ G*S+1 := he ▸ dvd_mul_of_dvd_right hd P
    have hh : V.gcd S ∣ 1 :=
      (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right (Nat.gcd_dvd_right V S) G)).mpr hx
    exact Nat.eq_one_of_dvd_one hh
  have hh : (P:ZMod S)*(V:ZMod S) = 1 := by
    rw [←Nat.cast_mul,he]
    simp
  have hz : (V:ZMod S)⁻¹=P := by
    calc
      _ = 1 * (V:ZMod S)⁻¹ := (one_mul _).symm
      _ = _ := by rw [←hh,mul_assoc,ZMod.coe_mul_inv_eq_one _ hc,mul_one]
  exact ⟨hc,by rw [hz,ZMod.val_natCast,Nat.mod_eq_of_lt hl]⟩

private theorem eight {G S n : ℕ} (ho : Odd S) (h4 : n%4=1)
    (he : G*S+2=2*n) : G%8=0 := by
  have hm : (G*S)%8=0 := by omega
  rw [Nat.mul_mod] at hm
  have h : ∀ i j : Fin 8, j.val%2=1 → (i.val*j.val)%8=0 → i.val=0 := by
    decide +kernel
  exact h ⟨_,Nat.mod_lt G (by decide)⟩ ⟨_,Nat.mod_lt S (by decide)⟩
    (by change S%8%2=1;have := Nat.odd_iff.mp ho;omega) hm

private theorem unique_filter {p w e S J : ℕ} (hp : p.Prime) (ho : Odd p)
    (hw : Odd w) (he : Odd e) (hs : Odd S) (h4 : p^e*w^2%4=1)
    (heq : (∑ i∈range (e+1),p^i)*S+2=2*(p^e*w^2))
    (hj : 2*w^2=J*(∑ i∈range (e+1),p^i)+2*p) :
    73≤p ∧ p%24=1 ∧ (p+1)/2 ∣ w^2+1 ∧ (∀ d,d ∣ (p+1)/2 → d%4=1) ∧ e%8=7 := by
  have hp4 := base_residue ho he (show Odd (w^2) from hw.pow) h4 ⟨w,pow_two _⟩
  have hb : p+1 ∣ ∑ i∈range (e+1),p^i := by
    obtain ⟨t,rfl⟩ := he
    exact pair_sum p t
  obtain ⟨z,hz⟩ := hb
  rw [hz] at hj
  have hd : (p+1)/2 ∣ w^2+1 := by
    refine ⟨J*z+2,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    rw [←mul_assoc,show 2*((p+1)/2)=p+1 by omega]
    linarith only [hj]
  have hdiv : ∀ d,d ∣ (p+1)/2 → d%4=1 := by
    intro d h
    exact plus_descent ((Nat.odd_iff.mpr (show ((p+1)/2)%2=1 by omega)).of_dvd_nat h)
      (dvd_trans h hd)
  have hp8 : p%8=1 := by have := hdiv _ (dvd_refl _);omega
  have hpm := prime_mod hp hp8 (fun q _ h => hdiv q h)
  have hh := eight hs h4 heq
  have hgm := geom_class (show p ≡ 1 [MOD 8] from hp8) (e+1)
  change (∑ i∈range (e+1),p^i)%8=(e+1)%8 at hgm
  exact ⟨hpm.2,hpm.1,hd,hdiv,by omega⟩

/-- Several odd exponents: the remaining nonsquare V determines the deleted
odd prime power by one modular inverse. Bound the scaled inverse from below. -/
def H1 : Prop :=
  ∀ V : ℕ, 1<V → Odd V →
  let S := sigma 1 V
  let D := 2*V-S
  let p := 2*V/D
  let J := 2*V-p*D
  let P := ((V:ZMod S)⁻¹).val
  S%2=0 → V.Coprime S → 4≤D → 2≤J → J<D →
  p.Prime → Odd p → p.Coprime V → 1<P → 2*P<S → P<V → P*V%4=1 →
  P=p^(Nat.log p P) → Odd (Nat.log p P) → S≤J*P

/-- A single odd exponent: recover the prime by division and exclude eighth-
power steps from the seventh power using only the square root of the rest. -/
def H2 : Prop :=
  ∀ w : ℕ, 1<w → Odd w →
  let V := w^2
  let S := sigma 1 V
  let D := 2*V-S
  let p := 2*V/D
  let J := 2*V-p*D
  let B := S-2*(p-1)
  let K := B/(J*p^7)
  3≤D → 0<J → J<D → p.Prime → p.Coprime V → 73≤p → p%24=1 →
  (p+1)/2 ∣ V+1 → (∀ d,d ∣ (p+1)/2 → d%4=1) →
  J*p^7 ∣ B → 0<K → (p^8)^(Nat.log (p^8) K) ≠ K

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n _ hn hnp h4 hns _ heq
  rcases decompose n hn with ⟨h,_⟩|⟨_,p,e,V,hp,he,hc,rfl⟩
  · exact hns h
  obtain ⟨hop,hv⟩ := Nat.odd_mul.mp hn
  have ho := hop.of_dvd_nat (dvd_pow_self p he.pos.ne')
  have hv1 : 1<V := by
    by_contra! h
    have hv0 := hv.pos
    exact hnp ⟨p,e,hp,he.pos,by rw [show V=1 by omega,mul_one]⟩
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left e),
    sigma_one_apply_prime_pow hp] at heq
  have hsq : Odd (sigma 1 V) → IsSquare V := by
    intro hs
    rcases decompose V hv with ⟨h,_⟩|⟨h,_⟩
    · exact h
    have := Nat.odd_iff.mp hs
    omega
  obtain ⟨hd,hj,hjl,hd3,hdiv,hjp,hjv⟩ := recover hp ho he hv hc h4 hsq heq
  let S := sigma 1 V
  let D := 2*V-S
  let J := 2*V-p*D
  change D+S=2*V at hd
  change 0<J at hj
  change J<D at hjl
  change 3≤D at hd3
  change 2*V/D=p at hdiv
  change S=J*p^e+2*(p-1) at hjp
  change 2*V=J*(∑ i∈range (e+1),p^i)+2*p at hjv
  rcases Nat.even_or_odd S with hs|hs
  · have hm : S%2=0 := Nat.even_iff.mp hs
    have hd4 : 4≤D := by omega
    have hj2 : 2≤J := by
      have hz : J+p*D=2*V := Nat.sub_add_cancel
        (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp hj))
      have hm' : p*D%2=0 := by rw [Nat.mul_mod,show D%2=0 by omega,mul_zero,Nat.zero_mod]
      omega
    have hp2 := hp.one_lt
    have ht := Nat.mul_le_mul_right (p^e) hj2
    have hl : 2*p^e<S := by omega
    have hg := geom_class (show p ≡ 1 [MOD 2] from Nat.odd_iff.mp ho) (e+1)
    let G := ∑ i∈range (e+1),p^i
    change G%2=(e+1)%2 at hg
    have hb : p^e*V=G/2*S+1 := by
      have hg2 : G=2*(G/2) := by have := Nat.odd_iff.mp he;omega
      change G*S+2=2*(p^e*V) at heq
      linarith only [heq,congrArg (· * S) hg2]
    have hlt : p^e < S := by omega
    obtain ⟨hcs,hi⟩ := invert hb hlt
    have h := h1 V hv1 hv
    dsimp only at h
    change 2*V/(2*V-sigma 1 V)=p at hdiv
    change ((V:ZMod (sigma 1 V))⁻¹).val=p^e at hi
    rw [hdiv,hi,Nat.log_pow hp.one_lt] at h
    have hbnd : S≤J*p^e := h hm hcs hd4 hj2 hjl hp ho hc
      (one_lt_pow₀ hp.one_lt he.pos.ne') hl (by omega) h4 rfl he
    omega
  · obtain ⟨w,hvw⟩ := hsq hs
    have hvw' : V=w^2 := by rw [hvw,pow_two]
    have hw : Odd w := (Nat.odd_mul.mp (hvw ▸ hv : Odd (w*w))).1
    have hw1 : 1<w := by
      by_contra! h
      have := Nat.mul_le_mul h h
      omega
    have hsw : Odd (sigma 1 (w^2)) := hvw' ▸ (show Odd (sigma 1 V) from hs)
    have hw4 : p^e*w^2%4=1 := by rw [←hvw'];exact h4
    have hf := unique_filter hp ho hw he hsw hw4
      (by rw [←hvw'];exact heq) (J:=J) (by rw [←hvw'];exact hjv)
    obtain ⟨hp73,hp24,hdw,hdd,he8⟩ := hf
    have hE : e=7+8*(e/8) := by omega
    have hb : S-2*(p-1)=J*p^7*(p^8)^(e/8) := by
      rw [hjp,Nat.add_sub_cancel,mul_assoc,←pow_mul,←pow_add,←hE]
    have hk : (S-2*(p-1))/(J*p^7)=(p^8)^(e/8) :=
      Nat.div_eq_of_eq_mul_right (Nat.mul_pos hj (pow_pos hp.pos _)) hb
    have h := h2 w hw1 hw
    dsimp only at h
    change 2*V/(2*V-sigma 1 V)=p at hdiv
    rw [←hvw',hdiv] at h
    rw [←hvw'] at hdw
    have hh := h hd3 hj hjl hp hc hp73 hp24 hdw hdd ⟨_,hb⟩
    change 0<(S-2*(p-1))/(J*p^7) →
      (p^8)^Nat.log (p^8) ((S-2*(p-1))/(J*p^7)) ≠ (S-2*(p-1))/(J*p^7) at hh
    rw [hk,Nat.log_pow (one_lt_pow₀ hp.one_lt (by decide : (8:ℕ) ≠ 0))] at hh
    exact hh (pow_pos (pow_pos hp.pos _) _) rfl

end OMA.R_oeis_a191363_R1_H1_R1_H1_R1_H2_R1
