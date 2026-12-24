import OMAReductions.R_oeis_a191363_R1

/-!
When an odd part with deficiency-two balance has two distinct prime
factors, the geometric divisor sums bound each repeated prime power by
its cofactor times r = 2^(a+1). The two-prime balance bounds the smaller
prime and forces both exponents to be at most four. The residue modulo
four, using the geometric sum argument of @rickmanelius's R1 on this step,
then forces the odd part to be p*q^2, with r < q < 2*r, q < p < r^2,
q^2 < r*p, and p = 1 mod 4. A kernel-checked divisibility screen excludes
a <= 8. The other hypothesis isolates odd parts with more than two prime
factors. The target H2 is from @mofeed28's R1.
-/

namespace DeficiencyTwo

open ArithmeticFunction
open Finset

theorem geometric_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p^e)*(p-1)+1 = p*p^e := by
  rw [sigma_one_apply_prime_pow hp, ← pow_succ']
  have h := geom_sum_mul_add (p-1) (e+1)
  rwa [Nat.sub_add_cancel hp.one_le] at h

theorem cofactor_bound {r p e v : ℕ} (hr : 1 < r) (hp : p.Prime)
    (hcop : Nat.Coprime p (r*v)) (hc : Nat.Coprime (p^e) v)
    (he : 2 ≤ e) (hv : 0 < v)
    (h : (r-1)*sigma 1 (p^e*v)+2 = r*(p^e*v)) :
    p^e < r*v := by
  let X := p^e
  let A := (r-1)*sigma 1 v
  have hpone := hp.one_lt
  have hApos : 0 < A := Nat.mul_pos (by omega) (sigma_pos 1 v hv.ne')
  have hmul : A*sigma 1 (p^e)+2 = (r*v)*X := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hc] at h
    dsimp [A,X]
    nlinarith
  have hxl : X < sigma 1 (p^e) := by
    rw [sigma_one_apply_prime_pow hp,sum_range_succ]
    have hsum : 0 < ∑ j ∈ range e, p^j := by
      exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,mem_range.mpr (by omega),by simp⟩
    change X < _+X
    omega
  have hal : A < r*v := by
    have hh := Nat.mul_lt_mul_of_pos_left hxl hApos
    have hc : A*X < (r*v)*X := hh.trans_le (by omega)
    exact Nat.lt_of_mul_lt_mul_right hc
  let L := (r*v)*(p-1)
  let R := A*p
  have hgeo := geometric_sigma hp e
  have heq : L*X+A = R*X+2*(p-1) := by
    have h₁ := congrArg (fun z : ℕ => z*(p-1)) hmul
    have h₂ := congrArg (fun z : ℕ => A*z) hgeo
    dsimp [L,R,X] at *
    nlinarith only [h₁,h₂]
  have hne : L ≠ R := by
    intro heq
    have hpd : p ∣ L := heq ▸ dvd_mul_left p A
    rcases hp.dvd_mul.mp hpd with hbad | hbad
    · exact (hp.coprime_iff_not_dvd.mp hcop) hbad
    · have hlt : p ≤ p-1 := Nat.le_of_dvd (by omega) hbad
      omega
  have hXX : 2*p ≤ X := by
    have hh : p^2 ≤ X := Nat.pow_le_pow_right hp.one_le he
    have hh' := Nat.mul_le_mul_right p hp.two_le
    have hh'' : 2*p ≤ p^2 := by simpa only [pow_two] using hh'
    exact hh''.trans hh
  have hLR : L < R := by
    by_contra! hle
    have hpL : R+1 ≤ L := by omega
    have hlo := Nat.mul_le_mul_right X hpL
    rw [add_mul,one_mul] at hlo
    omega
  have hlo := Nat.mul_le_mul_right X (show L+1 ≤ R by omega)
  rw [add_mul,one_mul] at hlo
  have hX : X < A := by omega
  exact hX.trans hal

theorem pair_balance {r p q e f : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (h : (r-1)*sigma 1 (p^e*q^f)+2 = r*(p^e*q^f)) :
    r*(p-1)*(q-1)*(p^e*q^f)+(r-1)*(p*p^e+q*q^f) =
      (r-1)*p*q*(p^e*q^f)+(r-1)+2*(p-1)*(q-1) := by
  have hcop := ((Nat.coprime_primes hp hq).mpr hne).pow e f
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop] at h
  have he := congrArg (fun z : ℕ => z*(p-1)*(q-1)) h
  have hgeo : (sigma 1 (p^e)*(p-1)+1)*(sigma 1 (q^f)*(q-1)+1) =
      (p*p^e)*(q*q^f) := by rw [geometric_sigma hp,geometric_sigma hq]
  have hh := congrArg (fun z : ℕ => (r-1)*z) hgeo
  have h₁ := congrArg (fun z : ℕ => (r-1)*z) (geometric_sigma hp e)
  have h₂ := congrArg (fun z : ℕ => (r-1)*z) (geometric_sigma hq f)
  nlinarith only [he,hh,h₁,h₂]


end DeficiencyTwo

namespace DeficiencyTwo

open ArithmeticFunction

theorem pair_bounds {r p q e f : ℕ} (hr : 4 ≤ r) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hRp : r < p) (hRq : r < q) (he : 0 < e) (hf : 0 < f)
    (h : (r-1)*sigma 1 (p^e*q^f)+2 = r*(p^e*q^f)) :
    (p-r)*(q-r) < r*(r-1) ∧ p < r^2 ∧ q < r^2 ∧
      (p^e ≤ (r-1)*(p+q) ∨ q^f ≤ (r-1)*(p+q)) := by
  let X := p^e
  let Y := q^f
  let L := r*(p-1)*(q-1)
  let R := (r-1)*p*q
  let A := (r-1)*(p*X+q*Y)
  let B := (r-1)+2*(p-1)*(q-1)
  have heq : L*(X*Y)+A = R*(X*Y)+B := by
    simpa only [L,R,X,Y,A,B,Nat.add_assoc] using pair_balance hp hq hne h
  have hpx : p ≤ X := by simpa [X] using Nat.pow_le_pow_right hp.one_le he
  have hqy : q ≤ Y := by simpa [Y] using Nat.pow_le_pow_right hq.one_le hf
  have hpx' := Nat.mul_le_mul_left p hpx
  have hqy' := Nat.mul_le_mul_left q hqy
  have hAM : p*q ≤ p*X+q*Y := by
    rcases le_total p q with hpq | hqp
    · exact ((Nat.mul_le_mul_right q hpq).trans hqy').trans (Nat.le_add_left _ _)
    · exact ((Nat.mul_le_mul_left p hqp).trans hpx').trans (Nat.le_add_right _ _)
  have hAB : B < A := by
    have hB1 : r-1 ≤ p*q := by
      exact (show r-1 ≤ p by omega).trans (Nat.le_mul_of_pos_right p hq.pos)
    have hB2 : (p-1)*(q-1) < p*q := by
      calc
        _ < p*(q-1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hB3 : 2*(p-1)*(q-1) < 2*(p*q) := by
      simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_left hB2 (by decide : 0<2)
    have hA3 : 3*(p*q) ≤ A :=
      (Nat.mul_le_mul_left 3 hAM).trans (Nat.mul_le_mul_right _ (by omega))
    dsimp [B]
    omega
  have hLR : L < R := by
    by_contra! hRL
    have hm := Nat.mul_le_mul_right (X*Y) hRL
    omega
  have hrid : r*(r-1)+r = r^2 := by
    rw [Nat.mul_sub,Nat.mul_one,pow_two]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right r (by omega))
  have hprod : (p-r)*(q-r) < r*(r-1) := by
    have hid : (p-r)*(q-r)+r+R = L+r^2 := by
      dsimp [R,L]
      zify [hRp.le,hRq.le,hp.one_le,hq.one_le,show 1≤r by omega]
      ring
    have hsum : (p-r)*(q-r)+r < r^2 := by nlinarith only [hid,hLR]
    rw [← hrid] at hsum
    exact Nat.lt_of_add_lt_add_right hsum
  have hp2 : p < r^2 :=
    calc
      _ = (p-r)+r := by omega
      _ ≤ (p-r)*(q-r)+r := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega)) _
      _ < r*(r-1)+r := Nat.add_lt_add_right hprod _
      _ = _ := hrid
  have hq2 : q < r^2 :=
    calc
      _ = (q-r)+r := by omega
      _ ≤ (p-r)*(q-r)+r := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by omega)) _
      _ < r*(r-1)+r := Nat.add_lt_add_right hprod _
      _ = _ := hrid
  have hl := Nat.mul_le_mul_right (X*Y) (show L+1 ≤ R by omega)
  rw [add_mul,one_mul] at hl
  have hxy : X*Y ≤ A := by omega
  refine ⟨hprod,hp2,hq2,?_⟩
  let C := (r-1)*(p+q)
  by_cases hxy' : X ≤ Y
  · have hY : p*X+q*Y ≤ (p+q)*Y := by
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hxy') _
    have hCY : X*Y ≤ C*Y := by
      exact hxy.trans (by simpa only [C,mul_assoc] using Nat.mul_le_mul_left (r-1) hY)
    exact Or.inl (Nat.le_of_mul_le_mul_right hCY (by omega))
  · have hYX : Y ≤ X := by omega
    have hX : p*X+q*Y ≤ (p+q)*X := by
      rw [add_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hYX) _
    have hCX : Y*X ≤ C*X := by
      rw [Nat.mul_comm Y X]
      exact hxy.trans (by simpa only [C,mul_assoc] using Nat.mul_le_mul_left (r-1) hX)
    exact Or.inr (Nat.le_of_mul_le_mul_right hCX (by omega))

theorem smaller_prime_bound {r p q : ℕ} (hp : r < p) (h : p ≤ q)
    (hprod : (p-r)*(q-r) < r*(r-1)) : p < 2*r := by
  by_contra! hbig
  have h1 : r ≤ p-r := by omega
  have h2 : r ≤ q-r := by omega
  have H := Nat.mul_le_mul h1 h2
  have hle := Nat.mul_le_mul_left r (Nat.sub_le r 1)
  omega


end DeficiencyTwo

namespace DeficiencyTwo

open ArithmeticFunction

theorem pair_exponent_bound {r p q e f : ℕ} (hr : 4 ≤ r) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hRp : r < p) (hRq : r < q) (he : 0 < e) (hf : 0 < f)
    (hrp : Nat.Coprime p r) (hrq : Nat.Coprime q r)
    (h : (r-1)*sigma 1 (p^e*q^f)+2 = r*(p^e*q^f)) :
    e ≤ 4 ∧ f ≤ 4 := by
  obtain ⟨_,hp2,hq2,hmin⟩ := pair_bounds hr hp hq hne hRp hRq he hf h
  let C := (r-1)*(p+q)
  have hrpos : 0 < r := by omega
  have hCp : C < 2*r^3 := by
    calc
      C < (r-1)*(2*r^2) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ ≤ r*(2*r^2) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = 2*r^3 := by ring
  have hbig : r*C < r^5 := by
    calc
      _ < r*(2*r^3) := Nat.mul_lt_mul_of_pos_left hCp hrpos
      _ = 2*r^4 := by ring
      _ ≤ r*r^4 := Nat.mul_le_mul_right _ (by omega)
      _ = r^5 := by ring
  have hpq := (Nat.coprime_primes hp hq).mpr hne
  have hPe (he₂ : 2 ≤ e) : p^e < r*q^f :=
    cofactor_bound (by omega) hp (hrp.mul_right (hpq.pow_right f)) (hpq.pow e f) he₂
      (pow_pos hq.pos _) h
  have hQf (hf₂ : 2 ≤ f) : q^f < r*p^e :=
    cofactor_bound (by omega) hq (hrq.mul_right (hpq.symm.pow_right e))
      (hpq.symm.pow f e) hf₂ (pow_pos hp.pos _)
      (by simpa only [Nat.mul_comm (q^f) (p^e)] using h)
  constructor
  · by_contra! hlarge
    have hpower : r^5 < p^e := (Nat.pow_lt_pow_left hRp (by decide : 5≠0)).trans_le
      (Nat.pow_le_pow_right hp.one_le (by omega))
    have hbound : p^e ≤ r*C := by
      rcases hmin with hsmall | hsmall
      · exact hsmall.trans (Nat.le_mul_of_pos_left _ hrpos)
      · exact (hPe (by omega)).le.trans (Nat.mul_le_mul_left r hsmall)
    exact hpower.not_ge (hbound.trans hbig.le)
  · by_contra! hlarge
    have hpower : r^5 < q^f := (Nat.pow_lt_pow_left hRq (by decide : 5≠0)).trans_le
      (Nat.pow_le_pow_right hq.one_le (by omega))
    have hbound : q^f ≤ r*C := by
      rcases hmin with hsmall | hsmall
      · exact (hQf (by omega)).le.trans (Nat.mul_le_mul_left r hsmall)
      · exact hsmall.trans (Nat.le_mul_of_pos_left _ hrpos)
    exact hpower.not_ge (hbound.trans hbig.le)


end DeficiencyTwo

namespace DeficiencyTwo

open ArithmeticFunction

lemma three_pow_mod_four (k : ℕ) : 3 ^ k % 4 = if k % 2 = 0 then 1 else 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs with h1 h2 h2 <;> omega

lemma geom_mod_four_one {p : ℕ} (hp : p % 4 = 1) (e : ℕ) :
    (∑ k ∈ Finset.range (e + 1), p ^ k) % 4 = (e + 1) % 4 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have : p ^ (e + 1) % 4 = 1 := by
      rw [Nat.pow_mod, hp]
      simp
    rw [this]
    omega

lemma geom_mod_four_three {p : ℕ} (hp : p % 4 = 3) (e : ℕ) :
    (∑ k ∈ Finset.range (e + 1), p ^ k) % 4 = if e % 2 = 0 then 1 else 0 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have h3 : p ^ (e + 1) % 4 = if (e + 1) % 2 = 0 then 1 else 3 := by
      rw [Nat.pow_mod, hp]
      exact three_pow_mod_four (e + 1)
    rw [h3]
    split_ifs with h1 h2 h2 <;> omega

private theorem sigma_mod_four {p : ℕ} (hp : p.Prime) (e : ℕ) (hodd : Odd p) :
    sigma 1 (p^e)%4 = if p%4=1 then (e+1)%4 else if e%2=0 then 1 else 0 := by
  have hp2 := Nat.odd_iff.mp hodd
  by_cases h : p%4=1
  · rw [sigma_one_apply_prime_pow hp, if_pos h]
    exact geom_mod_four_one h e
  · rw [sigma_one_apply_prime_pow hp, if_neg h]
    exact geom_mod_four_three (by omega) e

private theorem pair_small_parity {p q e f : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hop : Odd p) (hoq : Odd q) (hne : p ≠ q)
    (he : 0 < e) (hf : 0 < f) (he₄ : e ≤ 4) (hf₄ : f ≤ 4)
    (hs : sigma 1 (p^e*q^f)%4=2) :
    (p%4=1 ∧ e=1 ∧ (f=2 ∨ f=4)) ∨
      (q%4=1 ∧ f=1 ∧ (e=2 ∨ e=4)) := by
  have hpq := ((Nat.coprime_primes hp hq).mpr hne).pow e f
  rw [isMultiplicative_sigma.map_mul_of_coprime hpq,Nat.mul_mod,
    sigma_mod_four hp _ hop,sigma_mod_four hq _ hoq] at hs
  interval_cases e <;> interval_cases f <;>
    by_cases hP : p%4=1 <;> by_cases hQ : q%4=1 <;> simp_all

private theorem identify_squared_factor {r p q f : ℕ} (hr : 4 ≤ r) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hRp : r < p) (hRq : r < q) (hrq : Nat.Coprime q r) (hf : f=2 ∨ f=4)
    (h : (r-1)*sigma 1 (p*q^f)+2 = r*(p*q^f)) :
    f=2 ∧ q < p ∧ q < 2*r ∧ p < r^2 ∧ q^2 < r*p := by
  have hpq := (Nat.coprime_primes hq hp).mpr hne.symm
  have hfpos : 0 < f := by omega
  have h₂ : (r-1)*sigma 1 (p^1*q^f)+2 = r*(p^1*q^f) := by simpa using h
  obtain ⟨hb,hp2,_,_⟩ := pair_bounds hr hp hq hne hRp hRq (by decide) hfpos h₂
  have hfco : q^f < r*p :=
    cofactor_bound (by omega) hq (hrq.mul_right hpq) (hpq.pow_left f)
      (by omega) hp.pos (by simpa only [Nat.mul_comm (q^f) p] using h)
  have heq : f=2 := by
    rcases hf with heq | h4
    · exact heq
    · have hq3 : r^3 < q^3 := Nat.pow_lt_pow_left hRq (by decide : 3 ≠ 0)
      have hq4 : q^3 ≤ q^f := Nat.pow_le_pow_right hq.one_le (by omega)
      have hp3 : r*p < r^3 := by
        rw [pow_succ']
        exact Nat.mul_lt_mul_of_pos_left hp2 (by omega)
      exact (hq3.not_ge (hq4.trans ((hfco.trans hp3).le))).elim
  rw [heq] at hfco
  have hqP : q < p := by
    have hh := Nat.mul_lt_mul_of_pos_right hRq hq.pos
    rw [← pow_two] at hh
    exact Nat.lt_of_mul_lt_mul_left (hh.trans hfco)
  have hqR := smaller_prime_bound hRq hqP.le (by simpa only [Nat.mul_comm (q-r)] using hb)
  exact ⟨heq,hqP,hqR,hp2,hfco⟩

theorem two_prime_shape {r p q e f : ℕ} (hr : 4 ≤ r) (hr4 : r%4=0)
    (hp : p.Prime) (hq : q.Prime) (hop : Odd p) (hoq : Odd q)
    (hne : p ≠ q) (hRp : r < p) (hRq : r < q) (he : 0 < e) (hf : 0 < f)
    (hrp : Nat.Coprime p r) (hrq : Nat.Coprime q r)
    (h : (r-1)*sigma 1 (p^e*q^f)+2 = r*(p^e*q^f)) :
    ∃ P Q : ℕ, P.Prime ∧ Q.Prime ∧ P%4=1 ∧ r<Q ∧ Q<P ∧ Q<2*r ∧
      P<r^2 ∧ Q^2<r*P ∧ p^e*q^f=P*Q^2 := by
  obtain ⟨he₄,hf₄⟩ := pair_exponent_bound hr hp hq hne hRp hRq he hf hrp hrq h
  have hs : sigma 1 (p^e*q^f)%4=2 := by
    have hh := congrArg (fun z : ℕ => z%4) h
    have hr' : (r-1)%4=3 := by omega
    rw [Nat.add_mod,Nat.mul_mod (r-1),hr',Nat.mul_mod r,hr4] at hh
    omega
  rcases pair_small_parity hp hq hop hoq hne he hf he₄ hf₄ hs with
    ⟨hp4,rfl,hf'⟩ | ⟨hq4,rfl,he'⟩
  · simp only [pow_one] at h ⊢
    obtain ⟨rfl,hqp,hqR,hp2,hq2⟩ := identify_squared_factor hr hp hq hne hRp hRq hrq hf' h
    exact ⟨p,q,hp,hq,hp4,hRq,hqp,hqR,hp2,hq2,rfl⟩
  · simp only [pow_one] at h ⊢
    have hh : (r-1)*sigma 1 (q*p^e)+2 = r*(q*p^e) := by simpa only [Nat.mul_comm q] using h
    obtain ⟨rfl,hpq,hpR,hq2,hp2⟩ := identify_squared_factor hr hq hp hne.symm hRq hRp hrp he' hh
    exact ⟨q,p,hq,hp,hq4,hRp,hpq,hpR,hq2,hp2,Nat.mul_comm _ _⟩


end DeficiencyTwo

namespace DeficiencyTwo

open ArithmeticFunction

theorem pair_denominator {r p q : ℕ} (hr : 1 ≤ r) (hrq : r ≤ q)
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (h : (r-1)*sigma 1 (p*q^2)+2 = r*(p*q^2)) :
    ((q-r)*(q+1)+1)*p = (r-1)*(q^2+q+1)+2 := by
  have hc := ((Nat.coprime_primes hp hq).mpr hqp.ne').pow_right 2
  rw [isMultiplicative_sigma.map_mul_of_coprime hc,
    show p=p^1 from (pow_one p).symm] at h
  rw [sigma_one_apply_prime_pow hp,sigma_one_apply_prime_pow hq] at h
  norm_num [Finset.sum_range_succ,add_assoc] at h
  have hD : q^2 = (r-1)*(q+1)+((q-r)*(q+1)+1) := by
    zify [hr,hrq]
    ring
  have hDp := congrArg (fun z : ℕ => z*p) hD
  have hrp := congrArg (fun z : ℕ => z*(p*q^2)) (Nat.sub_add_cancel hr)
  nlinarith only [h,hDp,hrp]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem small_pair_screen :
    ∀ a : Fin 9, 0<a.val → ∀ s : Fin 512, 0<s.val → s.val < 2^(a.val+1) →
    s.val%2=1 →
    let r := 2^(a.val+1)
    let q := r+s.val
    let D := s.val*(q+1)+1
    let N := (r-1)*(q^2+q+1)+2
    D ∣ N → N/D=121 := by decide +kernel

theorem pair_large_exponent {a p q : ℕ} (ha : 0 < a) (hp : p.Prime) (hq : Odd q)
    (hR : 2^(a+1) < q) (hqR : q < 2*2^(a+1))
    (h : ((q-2^(a+1))*(q+1)+1)*p = (2^(a+1)-1)*(q^2+q+1)+2) :
    8 < a := by
  by_contra! hsmall
  let r := 2^(a+1)
  let s := q-r
  let D := s*(q+1)+1
  let N := (r-1)*(q^2+q+1)+2
  have hR512 : r ≤ 512 := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : a+1 ≤ 9)
  have hspos : 0 < s := Nat.sub_pos_of_lt hR
  have hslt : s < r := by
    change q < 2*r at hqR
    dsimp [s]
    omega
  have hslt' : s < 512 := hslt.trans_le hR512
  have hreven : r%2=0 := by
    dsimp [r]
    rw [pow_succ]
    omega
  have hsodd : s%2=1 := by
    have hh := Nat.odd_iff.mp hq
    change r < q at hR
    dsimp [s]
    omega
  have hqs : r+s=q := Nat.add_sub_of_le hR.le
  change D*p=N at h
  have hdiv : D ∣ N := ⟨p,h.symm⟩
  have h121 : N/D=121 := by
    have hh := small_pair_screen ⟨a,by omega⟩ ha ⟨s,hslt'⟩ hspos hslt hsodd
    change (s*(r+s+1)+1) ∣ (r-1)*((r+s)^2+(r+s)+1)+2 →
      ((r-1)*((r+s)^2+(r+s)+1)+2)/(s*(r+s+1)+1)=121 at hh
    rw [hqs] at hh
    exact hh hdiv
  have heq : N/D=p := by
    rw [← h]
    exact Nat.mul_div_cancel_left p (by dsimp [D]; omega)
  have hbad : ¬ Nat.Prime 121 := by decide
  exact hbad (by rwa [← h121,heq])

end DeficiencyTwo

namespace OMA.R_oeis_a191363_R1_H2_R2

open ArithmeticFunction DeficiencyTwo

def H1 : Prop := ∀ a p q : ℕ, 8 < a → p.Prime → q.Prime → p%4=1 →
    let r := 2^(a+1)
    r<q → q<p → q<2*r → p<r^2 → q^2<r*p →
    ((q-r)*(q+1)+1)*p ≠ (r-1)*(q^2+q+1)+2

def H2 : Prop := ∀ a u b : ℕ, 0 < a → 1 < u → Odd u → 0 < b →
    (¬ ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ u=q^e) →
    (¬ ∃ p q e f : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ 0<e ∧ 0<f ∧ u=p^e*q^f) →
    (∀ q : ℕ, q.Prime → q∣u → 2^(a+1)<q) →
    u=(2^(a+1)-1)*b+2 → sigma 1 u≠u+b

theorem main : H1 → H2 → OMA.R_oeis_a191363_R1.H2 := by
  intro hpair hmany a u b ha hu hou hb hnump hprime hlinear hs
  by_cases htwo : ∃ p q e f : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ 0<e ∧ 0<f ∧ u=p^e*q^f
  · obtain ⟨p,q,e,f,hp,hq,hne,he,hf,hfact⟩ := htwo
    let r := 2^(a+1)
    have hr : 4 ≤ r := by
      exact Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2≤a+1)
    have hr4 : r%4=0 := by
      exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 2≤a+1))
    have hRp : r<p := hprime p hp (by
      rw [hfact]
      exact (dvd_pow_self p he.ne').trans (dvd_mul_right _ _))
    have hRq : r<q := hprime q hq (by
      rw [hfact]
      exact (dvd_pow_self q hf.ne').trans (dvd_mul_left _ _))
    have hop : Odd p := hp.odd_of_ne_two (by omega)
    have hoq : Odd q := hq.odd_of_ne_two (by omega)
    have hcop := (Nat.coprime_two_right.mpr hop).pow_right (a+1)
    have hcoq := (Nat.coprime_two_right.mpr hoq).pow_right (a+1)
    change u=(r-1)*b+2 at hlinear
    have hbalance : (r-1)*sigma 1 u+2=r*u := by
      rw [hs,Nat.mul_add]
      have h := congrArg (fun z : ℕ => z*u) (Nat.sub_add_cancel (by omega : 1≤r))
      nlinarith only [h,hlinear]
    rw [hfact] at hbalance
    obtain ⟨P,Q,hP,hQ,hP4,hRQ,hQP,hQR,hP2,hQ2,hPQ⟩ :=
      two_prime_shape hr hr4 hp hq hop hoq hne hRp hRq he hf hcop hcoq hbalance
    rw [hPQ] at hbalance
    have hD := pair_denominator (by omega) hRQ.le hP hQ hQP hbalance
    have hQa : Odd Q := hQ.odd_of_ne_two (by omega)
    have ha8 := pair_large_exponent ha hP hQa hRQ hQR hD
    exact hpair a P Q ha8 hP hQ hP4 hRQ hQP hQR hP2 hQ2 hD
  · exact hmany a u b ha hu hou hb hnump htwo hprime hlinear hs

end OMA.R_oeis_a191363_R1_H2_R2
