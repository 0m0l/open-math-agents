import OMAReductions.R_OeisA245212_conjecture_R1_H2_R2_H2_R1_H2_R1

/-! Strip a full prime power from the odd cofactor. A weighted geometric-sum identity
bounds both the prime and its exponent from the complementary cofactor. A zero remainder
gives a separate pair of equations independent of the exponent. -/
-- Credit: @kumagi
namespace OMA.R_OeisA245212_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1
open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.sigma
open private OMA.R_OeisA245212_conjecture_R1_H2_R2.moment_mul OMA.R_OeisA245212_conjecture_R1_H2_R2.moment_at_power OMA.R_OeisA245212_conjecture_R1_H2_R2.weighted_gt
  from OMAReductions.R_OeisA245212_conjecture_R1_H2_R2

private lemma geom (p : ℤ) (e : ℕ) :
    (p-1) * (∑ j ∈ range (e+1), p^j) = p*p^e-1 := by
  induction e with
  | zero => simp
  | succ e ih => rw [sum_range_succ,mul_add,ih,pow_succ]; ring

private lemma weighted (p : ℤ) (e : ℕ) :
    (p-1)^2 * (∑ j ∈ range (e+1), p^j*(j+1 : ℤ)) =
      p*p^e*(((e:ℤ)+1)*(p-1)-1)+1 := by
  induction e with
  | zero => simp; ring
  | succ e ih => rw [sum_range_succ,mul_add,ih,pow_succ,Nat.cast_succ]; ring

private lemma peel {m p e r : ℕ} (hp : p.Prime) (hc : p.Coprime r) (hm : m=p^e*r)
    (D C : ℤ)
    (bal : (D+C)*(m*m.divisors.card : ℕ) =
      D*(σ 1 m : ℕ)+C*(∑ d ∈ m.divisors, d*d.divisors.card : ℕ)) :
    let s : ℤ := σ 1 r
    let w : ℤ := ∑ d ∈ r.divisors, d*d.divisors.card
    let u : ℤ := r*r.divisors.card
    let V := D*s*((p:ℤ)-1)-C*w
    let J := ((p:ℤ)-1)*((D+C)*u*((p:ℤ)-1)-C*w*p)
    J*((e:ℤ)+1)*(p:ℤ)^e = V*((p:ℤ)*(p:ℤ)^e-1) := by
  subst m
  rw [OMA.R_OeisA245212_conjecture_R1_H2_R2.moment_mul _ _ (hc.pow_left e), OMA.R_OeisA245212_conjecture_R1_H2_R2.moment_at_power _ _ hp,
    isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left e),
    sigma_apply_prime_pow hp,(hc.pow_left e).card_divisors_mul,
    Nat.divisors_prime_pow hp,card_map,card_range] at bal
  simp only [mul_one] at bal
  push_cast at bal
  dsimp only
  linear_combination (p-1:ℤ)^2 * bal +
    D * (σ 1 r : ℕ) * ((p:ℤ)-1) * geom p e +
    C * (∑ d ∈ r.divisors, (d:ℤ)*(d.divisors.card:ℤ)) * weighted p e

private lemma balance {m x y h z t b : ℕ} (ht : 2 ≤ t) (hb : b ∣ t)
    (hz : h*z=y) (hpow : z*(t/b)+1=2^t) (hx : x=(t-1)*y+h*b)
    (hxA : x + σ 1 m = m*m.divisors.card)
    (hyA : y + m*m.divisors.card = ∑ d ∈ m.divisors, d*d.divisors.card) :
    let D : ℤ := (2:ℤ)^t-1
    let C : ℤ := ((t:ℤ)-1)*2^t+1
    (D+C)*(m*m.divisors.card : ℕ) =
      D*(σ 1 m : ℕ)+C*(∑ d ∈ m.divisors, d*d.divisors.card : ℕ) := by
  let q := t/b
  have hqb : q*b=t := Nat.div_mul_cancel hb
  change z*q+1=2^t at hpow
  have htb : (b:ℤ)*((2:ℤ)^t-1)=(z:ℤ)*t := by
    zify at hpow hqb
    linear_combination (z:ℤ)*hqb - (b:ℤ)*hpow
  have h1 : 1 ≤ t := by omega
  zify [h1] at hx hz hxA hyA
  dsimp only
  push_cast
  linear_combination ((2:ℤ)^t-1)*hx +
    ((2:ℤ)^t-1)*hxA*(-1) +
    (((t:ℤ)-1)*2^t+1)*hyA +
    (h:ℤ)*htb + (t:ℤ)*hz


private lemma local_dvd {p e : ℕ} (he : 0 < e) {D C s w J : ℤ}
    (h : J*((e:ℤ)+1)*(p:ℤ)^e =
      (D*s*((p:ℤ)-1)-C*w)*((p:ℤ)*(p:ℤ)^e-1)) :
    p^e ∣ (D*s*((p:ℤ)-1)-C*w).natAbs ∧ p ∣ (D*s+C*w).natAbs := by
  let V := D*s*((p:ℤ)-1)-C*w
  have dv : (p:ℤ)^e ∣ V := by
    refine ⟨V*p-J*((e:ℤ)+1), ?_⟩
    dsimp [V]
    linear_combination h
  have dp : (p:ℤ) ∣ V := (dvd_pow_self _ he.ne').trans dv
  have dk : (p:ℤ) ∣ D*s+C*w := by
    obtain ⟨a,ha⟩ := dp
    refine ⟨D*s-a, ?_⟩
    dsimp [V] at ha
    linear_combination -ha
  exact ⟨by simpa [Int.natAbs_pow,V] using Int.natAbs_dvd_natAbs.mpr dv,
    by simpa using Int.natAbs_dvd_natAbs.mpr dk⟩


private lemma prime_gap (p e : ℕ) (hp : 2 ≤ p) (he : 0 < e) :
    e+1 < p*p^e-1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  clear he
  have h : k+3 < p*p^(k+1) := by
    induction k with
    | zero => simp only [zero_add,pow_one]; nlinarith
    | succ k ih =>
      rw [pow_succ p (k+1)]
      have hmul := Nat.mul_le_mul_left (p*p^(k+1)) hp
      nlinarith only [ih,hmul]
  change k+1+1 < p*p^(k+1)-1
  omega

private lemma recover {p e : ℕ} (hp : 2 ≤ p) (he : 0 < e) {J V : ℤ}
    (hv : V ≠ 0) (div : p^e ∣ V.natAbs)
    (h : J*((e:ℤ)+1)*(p:ℤ)^e = V*((p:ℤ)*(p:ℤ)^e-1)) :
    p*V.natAbs/J.natAbs = e+1 := by
  have hgap := prime_gap p e hp he
  have hpow : 0 < p^e := Nat.pow_pos (by omega)
  have hlarge : 1 ≤ p*p^e := by nlinarith
  have h' := congrArg Int.natAbs h
  have heq : (e:ℤ)+1 = ((e+1:ℕ):ℤ) := by simp
  have hcast : (p:ℤ)*(p:ℤ)^e-1 = ((p*p^e-1:ℕ):ℤ) := by push_cast [hlarge]; rfl
  rw [heq,hcast] at h'
  simp only [Int.natAbs_mul, Int.natAbs_natCast,Int.natAbs_pow] at h'
  obtain ⟨z,hz⟩ := div
  have hbase : J.natAbs*(e+1) = z*(p*p^e-1) := by
    apply Nat.eq_of_mul_eq_mul_right hpow
    rw [h',hz]
    ring
  have hzpos : 0 < z := by
    have := Int.natAbs_ne_zero.mpr hv
    by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hz; contradiction
  have hlt : z < J.natAbs := by
    have h1 := Nat.mul_lt_mul_of_pos_left hgap hzpos
    nlinarith only [hbase,h1]
  have hsplit : p*V.natAbs = z+J.natAbs*(e+1) := by
    rw [hz,hbase]
    have hcancel := Nat.sub_add_cancel hlarge
    nlinarith only [congrArg (fun q : ℕ => z*q) hcancel]
  rw [hsplit,Nat.add_mul_div_left z (e+1) (by omega : 0 < J.natAbs),
    Nat.div_eq_of_lt hlt,zero_add]


private lemma no_prime_power {p e t : ℕ} (hp : 2 ≤ p) (he : 0 < e) (ht : 2 ≤ t) :
    let D : ℤ := 2^t-1
    let C : ℤ := ((t:ℤ)-1)*2^t+1
    let V := D*((p:ℤ)-1)-C
    ((p:ℤ)-1)*V*((e:ℤ)+1)*(p:ℤ)^e ≠ V*((p:ℤ)*(p:ℤ)^e-1) := by
  dsimp only
  let D : ℤ := 2^t-1
  let C : ℤ := ((t:ℤ)-1)*2^t+1
  let V := D*((p:ℤ)-1)-C
  change ((p:ℤ)-1)*V*((e:ℤ)+1)*(p:ℤ)^e ≠ V*((p:ℤ)*(p:ℤ)^e-1)
  have grow (k : ℕ) : k+2 < 2^(k+2)-1 := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ 2 (k+2)]; omega
  have hd : (t:ℤ) < D := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le ht
    have hg := grow k
    change (t:ℤ) < (2:ℤ)^t-1
    have hnat : t+1 < 2^t := by rw [hk,add_comm 2 k]; omega
    have := (by exact_mod_cast hnat : (t:ℤ)+1 < (2:ℤ)^t)
    omega
  have hv : V ≠ 0 := by
    intro h
    have dvd : D ∣ (t:ℤ) := by
      refine ⟨(p:ℤ)-t, ?_⟩
      dsimp [V,D,C] at *
      linear_combination -h
    have ht0 : (0:ℤ)<t := by omega
    exact hd.not_ge (Int.le_of_dvd ht0 dvd)
  intro h
  have eq : (((p:ℤ)-1)*((e:ℤ)+1))*(p:ℤ)^e = p*(p:ℤ)^e-1 := by
    apply mul_left_cancel₀ hv
    linear_combination h
  have coeff : (p:ℤ) ≤ ((p:ℤ)-1)*((e:ℤ)+1) := by
    have := mul_nonneg (by omega : 0 ≤ (p:ℤ)-1) (by omega : 0 ≤ (e:ℤ)-1)
    nlinarith
  have := mul_le_mul_of_nonneg_right coeff (by positivity : 0 ≤ (p:ℤ)^e)
  omega
/-- A balanced smaller cofactor does not have an odd coprime prime extension
whose exponent drops out of the geometric-sum identity. -/
def H1 : Prop :=
  ∀ t r : ℕ, 2 ≤ t → 1 < r → Odd r →
    let D : ℤ := 2^t-1
    let C : ℤ := ((t:ℤ)-1)*2^t+1
    let s : ℤ := σ 1 r
    let w : ℤ := ∑ d ∈ r.divisors, d*d.divisors.card
    let u : ℤ := r*r.divisors.card
    let K := D*s+C*w
    (D+C)*u=K → ∀ p ∈ K.natAbs.primeFactors, Odd p → p.Coprime r → (p:ℤ)*D*s ≠ K

/-- For a fixed index and smaller cofactor, check only primes dividing K and
the single exponent determined by integer division. Check the prime valuation bound first. -/
def H2 : Prop :=
  ∀ t r : ℕ, 2 ≤ t → 1 < r → Odd r →
    let D : ℤ := 2^t-1
    let C : ℤ := ((t:ℤ)-1)*2^t+1
    let s : ℤ := σ 1 r
    let w : ℤ := ∑ d ∈ r.divisors, d*d.divisors.card
    let u : ℤ := r*r.divisors.card
    let K := D*s+C*w
    ∀ p ∈ K.natAbs.primeFactors, Odd p → p.Coprime r →
      let V := D*s*((p:ℤ)-1)-C*w
      let J := ((p:ℤ)-1)*((D+C)*u*((p:ℤ)-1)-C*w*p)
      let e := p*V.natAbs/J.natAbs-1
      V ≠ 0 → 1 ≤ e → e ≤ V.natAbs.factorization p → ¬ IsSquare (p^e*r) →
        J*((e:ℤ)+1)*(p:ℤ)^e ≠ V*((p:ℤ)*(p:ℤ)^e-1)

theorem main : H1 → H2 → OMA.R_OeisA245212_conjecture_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro zeroCase finiteCase m ho hm hns
  let A := m*m.divisors.card
  let x := A-σ 1 m
  let y := (∑ d ∈ m.divisors, d*d.divisors.card)-A
  let h := x.gcd y
  let z := y/h
  let t := z.primeFactors.lcm (fun p => orderOf (2 : ZMod p))
  let ds := t.divisors.filter (fun d => d.Coprime z)
  let b := ds.sup id
  change 2 ≤ t → Nat.log 2 (z*(t/b)+1)=t → z*(t/b)+1=2^(Nat.log 2 (z*(t/b)+1)) →
    x ≠ (t-1)*y+h*b
  intro ht hlog hpow hx
  rw [hlog] at hpow
  have hds : ds.Nonempty := ⟨1, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩,
    Nat.coprime_one_left _⟩⟩
  obtain ⟨d, hd, hdb⟩ := Finset.exists_mem_eq_sup ds hds id
  have hb : b ∣ t := by
    change ds.sup id ∣ t
    rw [hdb]
    exact Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
  have hxA : x + σ 1 m = A := by
    apply Nat.sub_add_cancel
    rw [sigma_one_apply]
    exact (sum_le_sum (fun d hd => Nat.divisor_le hd)).trans_eq (by simp [A,mul_comm])
  have hyA : y + A = ∑ d ∈ m.divisors, d*d.divisors.card :=
    Nat.sub_add_cancel (OMA.R_OeisA245212_conjecture_R1_H2_R2.weighted_gt m hm).le
  have bal := balance ht hb (Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)) hpow hx hxA hyA
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  let e := m.factorization p
  let r := ordCompl[p] m
  have he : 0 < e := hp.factorization_pos_of_dvd (by omega) hpm
  have hm' : m = p^e*r := (Nat.ordProj_mul_ordCompl_eq_self m p).symm
  have hc : p.Coprime r := Nat.coprime_ordCompl hp (by omega)
  have hr : Odd r := by
    exact (Nat.odd_mul.mp (hm' ▸ ho : Odd (p^e*r))).2
  have hpo : Odd p := hp.odd_of_ne_two (by rintro rfl; exact ho.not_two_dvd_nat hpm)
  let D : ℤ := 2^t-1
  let C : ℤ := ((t:ℤ)-1)*2^t+1
  let s : ℤ := σ 1 r
  let w : ℤ := ∑ d ∈ r.divisors, d*d.divisors.card
  let u : ℤ := r*r.divisors.card
  let K := D*s+C*w
  let V := D*s*((p:ℤ)-1)-C*w
  let J := ((p:ℤ)-1)*((D+C)*u*((p:ℤ)-1)-C*w*p)
  have eqn : J*((e:ℤ)+1)*(p:ℤ)^e=V*((p:ℤ)*(p:ℤ)^e-1) := peel hp hc hm' D C bal
  have hrbig : 1 < r := by
    by_contra! hsmall
    have hr1 : r = 1 := by obtain ⟨j,hj⟩ := hr; omega
    have hs1 : s = 1 := by simp [s,hr1]
    have hw1 : w = 1 := by simp [w,hr1]
    have hu1 : u = 1 := by simp [u,hr1]
    apply no_prime_power hp.two_le he ht
    change ((p:ℤ)-1)*(D*((p:ℤ)-1)-C)*((e:ℤ)+1)*(p:ℤ)^e =
      (D*((p:ℤ)-1)-C)*((p:ℤ)*(p:ℤ)^e-1)
    dsimp only [J,V] at eqn
    rw [hs1,hw1,hu1] at eqn
    linear_combination eqn
  obtain ⟨bound,primeDiv⟩ := local_dvd (J:=J) (D:=D) (C:=C) (s:=s) (w:=w) he eqn
  have hK : 0 < K := by
    have hr0 : r ≠ 0 := by obtain ⟨j,hj⟩ := hr; omega
    have hs : 0 < s := by change 0 < ((σ 1 r : ℕ):ℤ); exact_mod_cast ArithmeticFunction.sigma_pos 1 r hr0
    have hw : 0 ≤ w := by apply Finset.sum_nonneg; intro a _; exact mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg _)
    have ht' : (2:ℤ) ≤ t := by exact_mod_cast ht
    have hD : 0 < D := by dsimp [D]; have := one_lt_pow₀ (by decide : (1:ℤ)<2) (by omega : t≠0); omega
    have hC : 0 < C := by exact add_pos (mul_pos (by omega : 0 < (t:ℤ)-1) (by positivity)) zero_lt_one
    exact add_pos_of_pos_of_nonneg (mul_pos hD hs) (mul_nonneg hC.le hw)
  have hpK := Nat.mem_primeFactors.mpr ⟨hp, primeDiv, Int.natAbs_ne_zero.mpr hK.ne'⟩
  by_cases hv : V = 0
  · have hJ : J = 0 := by
      have hp' : (0:ℤ)<(p:ℤ)^e := by exact_mod_cast Nat.pow_pos hp.pos
      have he' : 0 < (e:ℤ)+1 := by positivity
      rw [hv,zero_mul] at eqn
      exact (_root_.mul_eq_zero.mp ((_root_.mul_eq_zero.mp eqn).resolve_right hp'.ne')).resolve_right he'.ne'
    have hpm1 : (p:ℤ)-1 ≠ 0 := by have := hp.one_lt; omega
    have hinner := (_root_.mul_eq_zero.mp hJ).resolve_left hpm1
    have equality : (D+C)*u=K := by
      have hh : ((p:ℤ)-1)*((D+C)*u-K)=0 := by
        dsimp [K,V] at *
        linear_combination hinner - hv
      exact sub_eq_zero.mp ((_root_.mul_eq_zero.mp hh).resolve_left hpm1)
    apply zeroCase t r ht hrbig hr equality p hpK hpo hc
    dsimp [K,V] at *
    linear_combination hv
  · have idx := recover hp.two_le he hv bound eqn
    have step := finiteCase t r ht hrbig hr p hpK hpo hc
    change V ≠ 0 → 1 ≤ p*V.natAbs/J.natAbs-1 →
      p*V.natAbs/J.natAbs-1 ≤ V.natAbs.factorization p →
      ¬IsSquare (p^(p*V.natAbs/J.natAbs-1)*r) →
      J*((((p*V.natAbs/J.natAbs-1:ℕ):ℤ))+1)*(p:ℤ)^(p*V.natAbs/J.natAbs-1) ≠
        V*((p:ℤ)*(p:ℤ)^(p*V.natAbs/J.natAbs-1)-1) at step
    rw [show p*V.natAbs/J.natAbs-1=e by omega] at step
    exact step hv he ((hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hv)).mp bound)
      (hm' ▸ hns) eqn

end OMA.R_OeisA245212_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1
