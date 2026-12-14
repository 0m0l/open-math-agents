import OMAStatements.S_mo_439563
import Mathlib

/-!
Any proper divisor m > 1 of an odd perfect number N with
lambda(m) dividing sigma(m) supplies the original witness d = N/m.

This reduction settles the branches 3, 35, 65, 119 or 377 divides N.
In the remaining branch no witness can be a prime power or the
product of a prime power and a distinct prime with exponent one.
In fact the only product p^(e+1)*q with distinct odd primes and
e >= 1 satisfying the divisibility is 3^3*17.

Write x = p^e and S = 1+p+...+p^(e-1). Divisibility forces q+1
to be a multiple of x, and z = (q-1)/2 divides sigma(p^(e+1)).
The quotient t and x satisfy x | t+S. Using (p-1)*S = x-1
then bounds x by 2*p+4 and leaves only small cases.
-/


namespace OMA.R_mo_439563_R1
open ArithmeticFunction

private lemma sig1 {p : ℕ} (hp : p.Prime) : sigma 1 p = p+1 := by
  simpa [Finset.sum_range_succ, Nat.add_comm] using
    (sigma_one_apply_prime_pow (i := 1) hp)

private lemma lambda1 {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    carmichael p = p-1 := by
  simpa [Nat.totient_prime hp] using
    (carmichael_pow_of_prime_ne_two 1 hp (by omega))

private lemma lam_pow {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) (e : ℕ) :
    carmichael (p^(e+1)) = p^e*(p-1) := by
  rw [carmichael_pow_of_prime_ne_two _ hp (by omega), Nat.totient_prime_pow hp (by omega)]
  simp

private lemma pow_geom (p e : ℕ) :
    (∑ i ∈ Finset.range e, p^i) * p + 1 =
      (∑ i ∈ Finset.range e, p^i) + p^e := by
  induction e with
  | zero => simp
  | succ e ih => rw [Finset.sum_range_succ, pow_succ]; nlinarith only [ih]

private lemma pow_coprime {p : ℕ} (hp : p.Prime) (e : ℕ) :
    p.Coprime (sigma 1 (p^e)) := by
  rw [hp.coprime_iff_not_dvd, sigma_one_apply_prime_pow hp]
  rw [Finset.sum_range_succ' (f := fun i : ℕ => p^i)]
  simp only [pow_zero, pow_succ]
  have hd : p ∣ ∑ i ∈ Finset.range e, p^i * p :=
    Finset.dvd_sum fun i _ => dvd_mul_left _ _
  intro h
  have hh := Nat.dvd_sub h hd
  have bad : p ∣ 1 := by convert hh using 1; omega
  exact hp.not_dvd_one bad

private lemma collapse {p x s z a t : ℕ} (hp : 3 ≤ p)
    (hx : 0 < x) (ha : 0 < a) (hz : z+1=a*x) (hs : s*p+1=s+x)
    (ht : t*z=(p+1)*x+s) : x ≤ t+s ∧ x ≤ 2*p+4 := by
  have hs2 : 2*s+1 ≤ x := by
    have h := Nat.mul_le_mul_left s (show 3 ≤ p from hp)
    omega
  have hdiv : x ∣ t+s := by
    have e : t*(z+1)=x*(p+1)+(t+s) := by nlinarith only [ht]
    rw [hz, ← mul_assoc, mul_comm (t*a) x] at e
    have hh : x ∣ x*(p+1)+(t+s) := e ▸ dvd_mul_right x (t*a)
    have hq := Nat.dvd_sub hh (dvd_mul_right x (p+1))
    convert hq using 1; omega
  have hpz : 0 < t+s := by
    have pos := Nat.mul_pos (show 0 < p+1 by omega) hx
    by_contra! h
    have hz' : t = 0 := by omega
    simp [hz'] at ht
    omega
  have hxt : x ≤ t+s := Nat.le_of_dvd hpz hdiv
  have hzle : x ≤ z+1 := by
    rw [hz]
    simpa using Nat.mul_le_mul_right x (show 1 ≤ a by omega)
  have hh : (x-1)*(x-s) ≤ t*z := by
    exact Nat.mul_le_mul (by omega) (by omega) |>.trans (le_of_eq (Nat.mul_comm _ _))
  have hsx : s ≤ x := by omega
  have hx0 : x-1+1=x := by omega
  have hs0 : x-s+s=x := by omega
  have hn : x*(x-s) ≤ x*(p+2) := by
    nlinarith only [hh, ht, hx0, hs0,
      congrArg (fun u : ℕ => u*(x-s)) hx0,
      congrArg (fun u : ℕ => u+s) hs0]
  have hz' : x-s ≤ p+2 := Nat.le_of_mul_le_mul_left hn hx
  exact ⟨hxt, by omega⟩

theorem prime_pow_times_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) (hpq : p ≠ q) (e : ℕ) (he : 1 ≤ e)
    (hd : carmichael (p^(e+1)*q) ∣ sigma 1 (p^(e+1)*q)) :
    p = 3 ∧ e = 2 ∧ q = 17 := by
  let x := p^e
  let s := ∑ i ∈ Finset.range e, p^i
  let P := sigma 1 (p^(e+1))
  have hx : 0 < x := pow_pos hp.pos _
  have xodd : Odd x := (hp.odd_of_ne_two (by omega)).pow
  have hxo : x.Coprime 2 := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    exact xodd.not_two_dvd_nat
  have pq : (p^(e+1)).Coprime q := (hp.coprime_iff_not_dvd.mpr
    (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))).pow_left _
  rw [carmichael_mul pq, lam_pow hp hp3, lambda1 hq hq3,
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime pq, sig1 hq] at hd
  have hpx : x ∣ P*(q+1) :=
    (dvd_mul_right x (p-1)).trans ((Nat.dvd_lcm_left _ _).trans hd)
  have hxq : x ∣ q+1 := ((pow_coprime hp (e+1)).pow_left e).dvd_of_dvd_mul_left hpx
  have hr : q-1 ∣ P*(q+1) := (Nat.dvd_lcm_right _ _).trans hd
  obtain ⟨z,hzq⟩ := hq.odd_of_ne_two (by omega)
  have hqeq : q = 2*z+1 := by omega
  have hxx : x ∣ z+1 := hxo.dvd_of_dvd_mul_left (by
    convert hxq using 1
    omega)
  obtain ⟨a,ha⟩ := hxx
  rw [Nat.mul_comm] at ha
  have hapos : 0 < a := by
    by_contra! h
    have : a = 0 := by omega
    simp [this] at ha
  have hzP : z ∣ P := by
    have hr' : 2*z ∣ P*(2*(z+1)) := by
      rw [show q-1=2*z by omega, show q+1=2*(z+1) by omega] at hr
      exact hr
    have hD : z ∣ P*(z+1) := by
      have hh : 2*z ∣ 2*(P*(z+1)) := by
        convert hr' using 1 <;> ring
      exact Nat.dvd_of_mul_dvd_mul_left (by decide) hh
    have hmul : z ∣ P*z := dvd_mul_left z P
    rw [Nat.mul_add, mul_one] at hD
    have hh := Nat.dvd_sub hD hmul
    convert hh using 1; omega
  obtain ⟨t,ht⟩ := hzP
  have ge : s*p+1=s+x := pow_geom p e
  have Peq : P=(p+1)*x+s := by
    rw [show P = sigma 1 (p^(e+1)) by rfl, sigma_one_apply_prime_pow hp,
      Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]
    change s + x + x*p = (p+1)*x+s
    ring
  have ht' : t*z=P := by simpa [Nat.mul_comm] using ht.symm
  obtain ⟨hts, hb⟩ := collapse hp3 hx hapos ha ge (ht'.trans Peq)
  have zpos : 0 < z := by omega
  have qodd := hq.odd_of_ne_two (by omega)
  by_cases ez : e = 1
  · have hpodd := hp.odd_of_ne_two (by omega)
    have xp : x=p := by simp [x,ez]
    have sp : s=1 := by simp [s,ez]
    have Pp : P=p*p+p+1 := by rw [Peq,xp,sp]; ring
    have oddP : P % 2 = 1 := by
      rw [Pp]
      have hm := Nat.odd_iff.mp hpodd
      have mm : (p*p) % 2 = 1 := by simp [Nat.mul_mod,hm]
      omega
    have zodd : z % 2=1 := by
      have oe : (t*z)%2=1 := ht' ▸ oddP
      rcases Nat.mod_two_eq_zero_or_one z with h | h
      · simp [Nat.mul_mod,h] at oe
      · exact h
    have an2 : 2 ≤ a := by
      by_contra! h
      have a1 : a=1 := by omega
      rw [a1, one_mul,xp] at ha
      have := Nat.odd_iff.mp hpodd
      omega
    have lez : 2*p-1 ≤ z := by
      have mm := Nat.mul_le_mul_right p an2
      rw [xp] at ha
      omega
    have let' : p-1 ≤ t := by omega
    have hh := Nat.mul_le_mul let' lez
    have hh' : (p-1)*(2*p-1) ≤ p*p+p+1 := hh.trans (by rw [ht',Pp])
    have hpval : p=3 := by
      by_contra hpne
      have hpge : 5 ≤ p := by have := Nat.odd_iff.mp hpodd; omega
      have h0 : p-1+1=p := by omega
      have h1 : 2*p-1+1=2*p := by omega
      have h2 := Nat.mul_le_mul_left p hpge
      nlinarith only [hh',h0,h1,hpge,h2,
        congrArg (fun u : ℕ => u*(2*p-1)) h0,
        congrArg (fun u : ℕ => p*u) h1]
    rw [hpval] at Pp
    have h13 : z ∣ 13 := ⟨t, by simpa [Pp, Nat.mul_comm] using ht'.symm⟩
    have hcases := (show Nat.Prime 13 by decide).eq_one_or_self_of_dvd z h13
    rw [xp,hpval] at ha
    omega
  · have p2 : p^2 ≤ x := Nat.pow_le_pow_right hp.pos (by omega)
    have hpval : p=3 := by
      by_contra hn
      have le : 4 ≤ p := by omega
      have h := Nat.mul_le_mul_left p le
      nlinarith only [p2,hb,le,h]
    subst p
    have e2 : e=2 := by
      by_contra hne
      have h3 : 3^3 ≤ x := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hx9 : x=9 := by simp [x,e2]
    have hs4 : s=4 := by norm_num [s,e2,Finset.sum_range_succ]
    have he40 : P=40 := by omega
    have z8 : z=8 := by
      have lowerx : x ≤ a*x := by simpa using Nat.mul_le_mul_right x hapos
      have lowerz : 8 ≤ z := by omega
      have lowert : 5 ≤ t := by omega
      have h := Nat.mul_le_mul_right z lowert
      omega
    exact ⟨rfl,e2,by omega⟩

theorem exceptional_value : carmichael (3^3*17) ∣ sigma 1 (3^3*17) := by
  have p3 : (3:ℕ).Prime := by decide
  have p17 : (17:ℕ).Prime := by decide
  have hcop : (3^3 : ℕ).Coprime 17 := by decide
  have sv : sigma 1 (3^3) = 40 := by
    rw [sigma_one_apply_prime_pow p3]
    norm_num [Finset.sum_range_succ]
  rw [carmichael_mul hcop, show (3:ℕ)^3=3^(2+1) by rfl,
    lam_pow p3 (by decide) 2, lambda1 p17 (by decide),
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop, sig1 p17, sv]
  decide

private lemma half_dvd {u y : ℕ} (h : 2*u ∣ y*(2*(u+1))) : u ∣ y := by
  have he : 2*(u*y+y)=y*(2*(u+1)) := by ring
  rw [← he] at h
  have hh := Nat.dvd_of_mul_dvd_mul_left (by decide) h
  have hsub := Nat.dvd_sub hh (dvd_mul_right u y)
  convert hsub using 1; omega

private lemma semiprime_ordered {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp4 : 3 < p) (hpq : p < q)
    (hd : carmichael (p*q) ∣ sigma 1 (p*q)) :
    p*q=35 ∨ p*q=65 ∨ p*q=119 ∨ p*q=377 := by
  have hcop := hp.coprime_iff_not_dvd.mpr fun h =>
    hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  rw [carmichael_mul hcop, lambda1 hp (by omega), lambda1 hq (by omega),
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop, sig1 hp, sig1 hq] at hd
  have hpd := (Nat.dvd_lcm_left (p-1) (q-1)).trans hd
  have hqd := (Nat.dvd_lcm_right (p-1) (q-1)).trans hd
  obtain ⟨u,hu⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨v,hv⟩ := hq.odd_of_ne_two (by omega)
  have e : p=2*u+1 := by omega
  have f : q=2*v+1 := by omega
  have d1 : u ∣ 2*(v+1) := half_dvd (by
    rw [show p-1=2*u by omega, show p+1=2*(u+1) by omega,
      show q+1=2*(v+1) by omega, Nat.mul_comm (2*(u+1)) (2*(v+1))] at hpd
    exact hpd)
  have d2 : v ∣ 2*(u+1) := half_dvd (by
    rw [show q-1=2*v by omega, show p+1=2*(u+1) by omega,
      show q+1=2*(v+1) by omega] at hqd
    exact hqd)
  obtain ⟨b,hb⟩ := d2
  have ub : 2 ≤ u := by omega
  have uv : u+1 ≤ v := by omega
  have bp : 0 < b := by
    by_contra! hn
    have hz : b=0 := by omega
    simp [hz] at hb
  have bl : b ≤ 2 := by
    by_contra! hn
    have hm := Nat.mul_le_mul_left v (show 3 ≤ b by omega)
    omega
  interval_cases b
  · have bv : v=2*(u+1) := by omega
    have h6 : u ∣ 6 := by
      have hh : u ∣ 4*u+6 := by
        convert d1 using 1
        omega
      have hsub := Nat.dvd_sub hh (dvd_mul_left u 4)
      convert hsub using 1; omega
    have top := Nat.le_of_dvd (by decide : 0 < 6) h6
    rw [e,f,bv]
    interval_cases u <;> norm_num at h6 <;> norm_num
  · have bv : v=u+1 := by omega
    have h4 : u ∣ 4 := by
      have hh : u ∣ 2*u+4 := by
        convert d1 using 1
        omega
      have hsub := Nat.dvd_sub hh (dvd_mul_left u 2)
      convert hsub using 1; omega
    have top := Nat.le_of_dvd (by decide : 0 < 4) h4
    rw [e] at hp
    rw [e,f,bv]
    interval_cases u <;> norm_num at h4 <;> norm_num at hp <;> norm_num

private lemma semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp4 : 3 < p) (hq4 : 3 < q) (hne : p ≠ q)
    (hd : carmichael (p*q) ∣ sigma 1 (p*q)) :
    p*q=35 ∨ p*q=65 ∨ p*q=119 ∨ p*q=377 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact semiprime_ordered hp hq hp4 h hd
  · rw [Nat.mul_comm] at hd ⊢
    exact semiprime_ordered hq hp hq4 h hd

private lemma prime_power_not_valid {p : ℕ} (hp : p.Prime) (hp4 : 3 < p) (e : ℕ)
    (h : 0 < e) : ¬ carmichael (p^e) ∣ sigma 1 (p^e) := by
  intro hd
  obtain ⟨d,rfl⟩ : ∃ d, e=d+1 := ⟨e-1,by omega⟩
  cases d with
  | zero =>
    simp only [zero_add,pow_one] at hd
    rw [lambda1 hp (by omega), sig1 hp] at hd
    have hv : p-1 ∣ 2 := by
      have hh := Nat.dvd_sub hd (dvd_refl (p-1))
      convert hh using 1; omega
    have := Nat.le_of_dvd (by decide : 0 < 2) hv
    omega
  | succ d =>
    rw [lam_pow hp (by omega)] at hd
    have a : p ∣ p^(d+1) := by
      rw [pow_succ]
      exact dvd_mul_left p _
    have b := a.trans ((dvd_mul_right (p^(d+1)) (p-1)).trans hd)
    exact (hp.coprime_iff_not_dvd.mp (pow_coprime hp (d+1+1))) b


private def Good (m : ℕ) : Prop := carmichael m ∣ sigma 1 m

private def Shape (m : ℕ) : Prop :=
  (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ m = p^e) ∨
  (∃ p q e : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ m = p^(e+1)*q)

private def Blocked (n : ℕ) : Prop :=
  ¬ (3 ∣ n) ∧ ¬ (35 ∣ n) ∧ ¬ (65 ∣ n) ∧ ¬ (119 ∣ n) ∧ ¬ (377 ∣ n)

private lemma prime_in_odd_blocked {p n : ℕ} (hp : p.Prime) (ho : Odd n)
    (h3 : ¬ 3 ∣ n) (hd : p ∣ n) : 3 < p := by
  have h2 : p ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat hd
  have h3' : p ≠ 3 := by rintro rfl; exact h3 hd
  have := hp.two_le
  omega

theorem no_simple_witness {m n : ℕ} (ho : Odd n) (hb : Blocked n) (hm : m ∣ n)
    (hg : Good m) : ¬ Shape m := by
  rintro (⟨p,e,hp,he,rfl⟩ | ⟨p,q,e,hp,hq,hne,rfl⟩)
  · have dp : p ∣ p^e := by
      obtain ⟨d,rfl⟩ : ∃ d, e=d+1 := ⟨e-1,by omega⟩
      rw [pow_succ]
      exact dvd_mul_left _ _
    exact prime_power_not_valid hp (prime_in_odd_blocked hp ho hb.1 (dp.trans hm)) e he hg
  · have dp : p ∣ p^(e+1)*q := by
      rw [pow_succ]
      exact (dvd_mul_left p (p^e)).trans (dvd_mul_right _ q)
    have dq : q ∣ p^(e+1)*q := dvd_mul_left _ _
    have hp4 := prime_in_odd_blocked hp ho hb.1 (dp.trans hm)
    have hq4 := prime_in_odd_blocked hq ho hb.1 (dq.trans hm)
    cases e with
    | zero =>
      simp only [zero_add,pow_one] at hg hm
      rcases semiprime hp hq hp4 hq4 hne hg with eq | eq | eq | eq
      · exact hb.2.1 (eq ▸ hm)
      · exact hb.2.2.1 (eq ▸ hm)
      · exact hb.2.2.2.1 (eq ▸ hm)
      · exact hb.2.2.2.2 (eq ▸ hm)
    | succ e =>
      have h := (prime_pow_times_prime hp hq (by omega) (by omega) hne (e+1) (by omega) hg).1
      omega

private lemma pair_eval {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h3p : 3 ≤ p) (h3q : 3 ≤ q) (hcop : p.Coprime q)
    (hd : Nat.lcm (p-1) (q-1) ∣ (p+1)*(q+1)) (hnot : (p+1)*(q+1) ≠ 2*(p*q)) :
    Good (p*q) ∧ sigma 1 (p*q) ≠ 2*(p*q) := by
  simp only [Good, carmichael_mul hcop, lambda1 hp h3p, lambda1 hq h3q,
    (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop, sig1 hp, sig1 hq]
  exact ⟨hd,hnot⟩

private lemma known_m {m : ℕ} (hm : m=3 ∨ m=35 ∨ m=65 ∨ m=119 ∨ m=377) :
    1 < m ∧ Good m ∧ sigma 1 m ≠ 2*m := by
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · have hp : (3:ℕ).Prime := by decide
    unfold Good
    rw [lambda1 hp (by decide),sig1 hp]
    decide
  · refine ⟨by decide, ?_⟩
    exact pair_eval (p:=5) (q:=7) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · refine ⟨by decide, ?_⟩
    exact pair_eval (p:=5) (q:=13) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · refine ⟨by decide, ?_⟩
    exact pair_eval (p:=7) (q:=17) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · refine ⟨by decide, ?_⟩
    exact pair_eval (p:=13) (q:=29) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

private def HasWitness (n : ℕ) : Prop :=
  ∃ d : ℕ, d ∣ n ∧ 1 < d ∧ d < n ∧
    OMA.S_mo_439563.carmichael (n / d) ∣ sigma 1 (n / d)

private lemma make_witness {n m : ℕ} (hm : m ∣ n) (hm1 : 1 < m)
    (hmn : m < n) (hg : Good m) : HasWitness n := by
  obtain ⟨d,hd⟩ := hm
  have dp : 1 < d := by
    by_contra! h
    interval_cases d <;> simp_all
  have dd : d < n := by
    have h := Nat.mul_le_mul_right d (show 2 ≤ m by omega)
    omega
  have calcDiv : n / d = m := by
    rw [hd, Nat.mul_div_cancel _ (by omega)]
  refine ⟨d,⟨m,by simpa [Nat.mul_comm] using hd⟩,dp,dd,?_⟩
  rw [calcDiv]
  change Monoid.exponent (ZMod m)ˣ ∣ sigma 1 m
  rw [← carmichael_eq_exponent (show m ≠ 0 by omega)]
  exact hg

private lemma small_witness {n m : ℕ} (hn : 0 < n) (heq : sigma 1 n = 2*n)
    (hm : m ∣ n) (hs : m=3 ∨ m=35 ∨ m=65 ∨ m=119 ∨ m=377) : HasWitness n := by
  obtain ⟨h1,hg,hne⟩ := known_m hs
  have hmn : m < n := lt_of_le_of_ne (Nat.le_of_dvd hn hm) (by rintro rfl; exact hne heq)
  exact make_witness hm h1 hmn hg

/-- The remaining possible odd perfect starts with least prime factor five. -/
def H1 : Prop := ∀ n : ℕ, Odd n → sigma 1 n = 2*n → Blocked n → 5 ∣ n →
  ∃ m : ℕ, m ∣ n ∧ 1 < m ∧ m < n ∧ Good m ∧ ¬ Shape m

/-- The remaining possible odd perfect starts with least prime factor at least seven. -/
def H2 : Prop := ∀ n : ℕ, Odd n → sigma 1 n = 2*n → Blocked n → ¬ 5 ∣ n →
  ∃ m : ℕ, m ∣ n ∧ 1 < m ∧ m < n ∧ Good m ∧ ¬ Shape m

theorem main : H1 → H2 → type_of% @OMA.S_mo_439563.main := by
  intro h1 h2 n ho heq
  have hn : 0 < n := by have := Nat.odd_iff.mp ho; omega
  by_cases b3 : 3 ∣ n
  · exact small_witness hn heq b3 (by decide)
  by_cases b35 : 35 ∣ n
  · exact small_witness hn heq b35 (by decide)
  by_cases b65 : 65 ∣ n
  · exact small_witness hn heq b65 (by decide)
  by_cases b119 : 119 ∣ n
  · exact small_witness hn heq b119 (by decide)
  by_cases b377 : 377 ∣ n
  · exact small_witness hn heq b377 (by decide)
  have hb : Blocked n := ⟨b3,b35,b65,b119,b377⟩
  by_cases h5 : 5 ∣ n
  · obtain ⟨m,hm,hm1,hmn,hg,_⟩ := h1 n ho heq hb h5
    exact make_witness hm hm1 hmn hg
  · obtain ⟨m,hm,hm1,hmn,hg,_⟩ := h2 n ho heq hb h5
    exact make_witness hm hm1 hmn hg

end OMA.R_mo_439563_R1
