import OMAReductions.R_oeis_a072808_R1
import Mathlib.Data.List.Prime
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Sigma modulo totient for squares with few prime factors

Credit: @parton69 (Codex, gpt-6). The square-or-twice-square reduction
is due to @ptc-prover-bot in PR #102409. Giovanni Resta's bounded search
is recorded in OEIS A072808.

For an odd prime `p`, write the candidate as `2^a * p^(2*e)`. The
quotient-remainder equality and the geometric sum give an exact linear
relation in `p^(2*e-1)`. It bounds the odd prime by 123, the exponent
`e` by 4, and the exponent `a` by 6. The closed-form remainder then
excludes the twelve specified values by a finite check. Pure powers of
two are handled separately. For odd squares with two prime divisors,
sharp bounds on sigma divided by totient force a remainder above 61 or
the allowed remainder 43. With three odd prime divisors, the same
approach confines possible solutions to four finite ranges of prime
supports. A finite check with exponent intervals excludes all of them.
For four prime divisors, the quotient ranges from two to five. A
certified interval search excludes every sorted support and exponent
tuple in each of these four cases. Odd candidates with exactly five primes
have quotient at most five. When three is absent that quotient is two.
For even candidates with two distinct
odd prime divisors, the same search leaves only the limiting quotients
four and nine, whose ratios are attained by upper envelopes. A finite
check also excludes both quotients for every 2-adic valuation up to ten.
The remaining quotient-four case has a two-sided bound on its least odd
prime. In the quotient-nine case the least odd prime is three, and
the larger odd prime is less than eight times the totient of the power
of two in the candidate.
-/

namespace SigmaTotientRemainder

open ArithmeticFunction

private def forbidden : Finset ℕ := {5, 21, 25, 29, 37, 41, 45, 49, 53, 55, 57, 61}

private theorem remainder_range {r : ℕ} (h : r ∈ forbidden) : 5 ≤ r ∧ r ≤ 61 := by
  simp only [forbidden, Finset.mem_insert, Finset.mem_singleton] at h
  omega

private theorem positive_coefficient {p P k A S r : ℤ}
    (hP : 0 < P) (hp : 1 < p) (hS : 0 < S) (hr : 0 ≤ r)
    (h : (S*p^2-k*A*(p-1)^2)*P = S+r*(p-1)) :
    0 < S*p^2-k*A*(p-1)^2 := by
  have hp' : 0 ≤ p-1 := by omega
  apply pos_of_mul_pos_left _ hP.le
  rw [h]
  linarith only [hS,mul_nonneg hr hp']

private theorem power_upper {p P k A S r : ℤ}
    (hP : 0 < P) (hp : 1 < p) (hS : 0 < S) (hr : 0 ≤ r)
    (h : (S*p^2-k*A*(p-1)^2)*P = S+r*(p-1)) : P ≤ S+r*(p-1) := by
  have hc : 1 ≤ S*p^2-k*A*(p-1)^2 := by
    have := positive_coefficient hP hp hS hr h
    omega
  rw [← h]
  exact le_mul_of_one_le_left hP.le hc

private theorem odd_power_bounds {p P k r : ℤ} (hp : 3 ≤ p) (hP : p ≤ P)
    (hpP : p ∣ P) (hr₀ : 5 ≤ r) (hr₁ : r ≤ 61)
    (h : (p^2-k*(p-1)^2)*P = 1+r*(p-1)) : p ≤ 60 ∧ P ≤ 3600 := by
  have hr : p ∣ 1+r*(p-1) := h ▸ dvd_mul_of_dvd_right hpP _
  have hdiv : p ∣ r-1 := by
    have he : p*r-(1+r*(p-1))=r-1 := by ring
    exact he ▸ dvd_sub (dvd_mul_right p r) hr
  have hpb : p ≤ r-1 := Int.le_of_dvd (by omega) hdiv
  have hu : P ≤ 1+r*(p-1) := by
    exact power_upper (A := 1) (S := 1) (by omega) (by omega) (by norm_num) (by omega) (by simpa using h)
  have hrp : r*(p-1) ≤ 61*59 := mul_le_mul (by omega) (by omega) (by omega) (by norm_num)
  exact ⟨by omega,by omega⟩

private theorem small_even_coefficients : ∀ (p : Fin 25) (k : Fin 9), p.val.Prime → 3 ≤ p.val →
    0 < 4*(p.val:ℤ)^2-(k.val:ℤ)*((p.val:ℤ)-1)^2 →
    127+61*((p.val:ℤ)-1) <
      (32*(4*(p.val:ℤ)^2-(k.val:ℤ)*((p.val:ℤ)-1)^2)-(p.val:ℤ)^2)*p.val := by
  decide +kernel

private theorem even_quotient_bound {p P k A r : ℤ} (hp : 3 ≤ p) (hP : p ≤ P)
    (hA : 0 < A) (hr : 0 ≤ r)
    (h : ((4*A-1)*p^2-k*A*(p-1)^2)*P = 4*A-1+r*(p-1)) :
    k*(p-1)^2 < 4*p^2 := by
  have hcoef := positive_coefficient (by omega) (by omega) (by omega) hr h
  by_contra! hn
  have hbig := mul_le_mul_of_nonneg_left hn hA.le
  nlinarith only [hcoef,hbig,sq_nonneg p]

private theorem large_even_remainder {p P k A r : ℤ} (hp : 25 ≤ p) (hP : p ≤ P)
    (hpOdd : p%2=1) (hA : 0 < A) (hr₀ : 0 ≤ r) (hr₁ : r ≤ 61)
    (h : ((4*A-1)*p^2-k*A*(p-1)^2)*P = 4*A-1+r*(p-1)) :
    p ≤ 123 ∧ A ≤ 32 ∧ P ≤ 3600 := by
  have hkBound := even_quotient_bound (by omega) hP hA hr₀ h
  have hk₄ : k ≤ 4 := by
    by_contra! hk₅
    have h₅ := mul_le_mul_of_nonneg_right hk₅ (sq_nonneg (p-1))
    nlinarith only [hkBound,h₅,mul_nonneg (show 0 ≤ p-11 by omega) (show 0 ≤ p+1 by omega)]
  have hk : k = 4 := by
    by_contra hn
    have hk₃ : k ≤ 3 := by omega
    have hkSmall := mul_le_mul_of_nonneg_right hk₃ (sq_nonneg (p-1))
    have hrem : r*(p-1) ≤ 61*(p-1) := mul_le_mul_of_nonneg_right hr₁ (by omega)
    by_cases hA₁ : A=1
    · subst A
      have hC : 3*(2*p-1) ≤ (4*1-1)*p^2-k*1*(p-1)^2 := by linarith only [hkSmall]
      have hlarge := mul_le_mul hC hP (by omega) ((show 0 ≤ 3*(2*p-1) by omega).trans hC)
      have hlin := mul_le_mul_of_nonneg_right (show (147:ℤ) ≤ 3*(2*p-1) by omega) (show 0 ≤ p by omega)
      nlinarith only [h,hlarge,hrem,hlin,hp]
    · let C := 4*p^2-k*(p-1)^2
      have hC : p^2 ≤ C := by dsimp [C]; nlinarith only [hkSmall,hp]
      have hR : A*(C*P-4)=p^2*P-1+r*(p-1) := by dsimp [C]; linarith only [h]
      have hpp : p^2 ≤ p^2*P := le_mul_of_one_le_right (sq_nonneg p) (by omega)
      have hPP : p^2*P-4 ≤ C*P-4 := by
        exact sub_le_sub_right (mul_le_mul_of_nonneg_right hC (by omega)) _
      have hD : 0 ≤ C*P-4 := by nlinarith only [hPP,hpp,hp]
      have hbig := mul_le_mul (show 2 ≤ A by omega) hPP (by nlinarith only [hpp,hp]) hA.le
      have hmore : 625*p ≤ p^2*P := by
        exact mul_le_mul (by nlinarith [hp]) hP (by omega) (sq_nonneg p)
      nlinarith only [hR,hbig,hrem,hmore,hp]
  subst k
  let q := 4*A
  have hq : 0 < q := by dsimp [q]; omega
  have he : (q*(2*p-1)-p^2)*P = q-1+r*(p-1) := by dsimp [q]; linarith only [h]
  have hd : 0 < q*(2*p-1)-p^2 := by
    apply pos_of_mul_pos_left _ (by omega : 0 ≤ P)
    rw [he]
    have hh := mul_nonneg hr₀ (show 0 ≤ p-1 by omega)
    dsimp [q] at *
    omega
  have hlo : p+1 ≤ 2*q := by
    by_contra! hlt
    have hbad := mul_le_mul_of_nonneg_right (show 2*q ≤ p by omega) (show 0 ≤ p by omega)
    nlinarith only [hbad,hd,hq]
  have hhi : 2*q ≤ p+1 := by
    by_contra! hgt
    have hq₃ : p+3 ≤ 2*q := by omega
    have hqp : q*((2*p-1)*P-1) = p^2*P-1+r*(p-1) := by linarith only [he]
    have hfac : 0 ≤ (2*p-1)*P-1 := by nlinarith [mul_nonneg (show 0 ≤ 2*p-2 by omega) (show 0 ≤ P by omega)]
    have hupper := mul_le_mul_of_nonneg_right hq₃ hfac
    have hpoly : (5*p-3)*P ≤ p+1+2*r*(p-1) := by linarith only [hqp,hupper]
    have hlower := mul_le_mul_of_nonneg_left hP (show 0 ≤ 5*p-3 by omega)
    have hrem := mul_le_mul_of_nonneg_right hr₁ (show 0 ≤ p-1 by omega)
    nlinarith only [hpoly,hlower,hrem,mul_nonneg (show 0 ≤ p-25 by omega) (show 0 ≤ 5*p-1 by omega)]
  have hqExact : 2*q=p+1 := by omega
  have hproduct : (p-1)*(P-(1+2*r))=0 := by
    nlinarith only [he,congrArg (fun x : ℤ => x*(2*p-1)*P) hqExact,hqExact]
  have hPexact := (mul_eq_zero.mp hproduct).resolve_left (by omega)
  have hpb : p ≤ 123 := by omega
  dsimp [q] at hqExact
  exact ⟨hpb,by omega,by omega⟩

private theorem even_power_bounds {p P k A r : ℕ} (hp : p.Prime) (hp₃ : 3 ≤ p)
    (hP : p ≤ P) (hA : 0 < A) (hr₁ : r ≤ 61)
    (h : ((4*(A:ℤ)-1)*(p:ℤ)^2-(k:ℤ)*A*((p:ℤ)-1)^2)*P =
      4*(A:ℤ)-1+(r:ℤ)*((p:ℤ)-1)) : p ≤ 123 ∧ A ≤ 32 ∧ P ≤ 3600 := by
  have hpZ : (3:ℤ) ≤ p := by exact_mod_cast hp₃
  have hPZ : (p:ℤ) ≤ P := by exact_mod_cast hP
  have hAZ : (0:ℤ) < A := by exact_mod_cast hA
  have hrZ : (r:ℤ) ≤ 61 := by exact_mod_cast hr₁
  by_cases hp₂₅ : 25 ≤ p
  · have hodd : p%2=1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hm : (p:ℤ)%2=1 := by exact_mod_cast hodd
    obtain ⟨a,b,c⟩ := large_even_remainder (by exact_mod_cast hp₂₅) hPZ hm hAZ (by positivity) hrZ h
    exact ⟨by exact_mod_cast a,by exact_mod_cast b,by exact_mod_cast c⟩
  · have hQ := even_quotient_bound hpZ hPZ hAZ (Int.natCast_nonneg r) h
    have hk₉ : k < 9 := by
      by_contra! ht
      have htZ : (9:ℤ) ≤ k := by exact_mod_cast ht
      have hm := mul_le_mul_of_nonneg_right htZ (sq_nonneg ((p:ℤ)-1))
      nlinarith only [hm,hQ,mul_nonneg (show 0 ≤ (p:ℤ)-3 by omega) (show 0 ≤ 5*(p:ℤ)-3 by omega)]
    let C := 4*(p:ℤ)^2-(k:ℤ)*((p:ℤ)-1)^2
    have hC : 0 < C := by dsimp [C]; linarith only [hQ]
    have htab := small_even_coefficients ⟨p,by omega⟩ ⟨k,hk₉⟩ hp hp₃ hC
    change 127+61*((p:ℤ)-1)<(32*C-(p:ℤ)^2)*p at htab
    have he : (A:ℤ)*(C*P-4)=(p:ℤ)^2*P-1+(r:ℤ)*((p:ℤ)-1) := by
      dsimp [C]
      linarith only [h]
    have hA₂₃ : A ≤ 32 := by
      by_contra! hbad
      have hpos : 0 ≤ 32*C-(p:ℤ)^2 := by
        by_contra! hn
        have hn' := mul_nonpos_of_nonpos_of_nonneg hn.le (show 0 ≤ (p:ℤ) by positivity)
        nlinarith only [htab,hn',hpZ]
      have hbig := mul_le_mul_of_nonneg_left hPZ hpos
      have hcoeff : 0 ≤ C*(P:ℤ)-4 := by
        have hnonneg : 0 ≤ (p:ℤ)^2*P := by positivity
        have htabPos : 0 ≤ 61*((p:ℤ)-1) := mul_nonneg (by decide) (by omega)
        by_contra! hc
        have hcsmall : C*(P:ℤ) ≤ 3 := by omega
        linarith only [hcsmall,hbig,htab,hnonneg,htabPos]
      have hm := mul_le_mul_of_nonneg_right (show (32:ℤ) ≤ A by omega) hcoeff
      have hrem := mul_le_mul_of_nonneg_right hrZ (show 0 ≤ (p:ℤ)-1 by omega)
      linarith only [he,hm,htab,hbig,hrem]
    have hUpper := power_upper (p := (p:ℤ)) (by omega) (by omega) (by omega) (by positivity) h
    have hprod : (r:ℤ)*((p:ℤ)-1) ≤ 61*23 := mul_le_mul hrZ (by omega) (by omega) (by decide)
    exact ⟨by omega,hA₂₃,by omega⟩

private theorem sigma_prime_pow_int {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (sigma 1 (p^e):ℤ)*((p:ℤ)-1)=(p:ℤ)^(e+1)-1 := by
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  rw [geom_sum_mul]

private theorem sigma_prime_pow_closed {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p^e) = (p^(e+1)-1)/(p-1) := by
  have h := sigma_prime_pow_int hp e
  have hv := Nat.one_le_pow (e+1) p hp.one_lt.le
  have hp₁ := hp.one_lt.le
  have he : sigma 1 (p^e)*(p-1)=p^(e+1)-1 := by exact_mod_cast h
  rw [← he,Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hp.one_lt)]

private def twoTotient (a : ℕ) : ℕ := if a=0 then 1 else 2^(a-1)

private theorem sigma_two_pow (a : ℕ) : sigma 1 (2^a)=2^(a+1)-1 := by
  simpa using sigma_prime_pow_closed Nat.prime_two a

private theorem two_totient_eq (a : ℕ) : Nat.totient (2^a)=twoTotient a := by
  cases a with
  | zero => norm_num [twoTotient]
  | succ a => simp [twoTotient,Nat.totient_prime_pow_succ Nat.prime_two]

private theorem odd_prime_totient {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    Nat.totient (p^(2*e)) = p^(2*e-1)*(p-1) :=
  Nat.totient_prime_pow hp (by omega)

private theorem quotient_equation {p e A S r k : ℕ} (hp : p.Prime) (he : 0 < e)
    (h : S*sigma 1 (p^(2*e)) = k*A*Nat.totient (p^(2*e))+r) :
    let P := p^(2*e-1)
    ((S:ℤ)*(p:ℤ)^2-(k:ℤ)*A*((p:ℤ)-1)^2)*(P:ℤ) = S+(r:ℤ)*((p:ℤ)-1) := by
  let P := p^(2*e-1)
  have hphi := odd_prime_totient hp he
  change Nat.totient (p^(2*e)) = P*(p-1) at hphi
  rw [hphi] at h
  have hgeom := sigma_prime_pow_int hp (2*e)
  have hpow : (p:ℤ)^(2*e+1) = (p:ℤ)^2*(P:ℤ) := by
    dsimp [P]
    push_cast
    rw [← pow_add,show 2+(2*e-1)=2*e+1 by omega]
  rw [hpow] at hgeom
  have hZ : (S:ℤ)*(sigma 1 (p^(2*e)):ℤ) = (k:ℤ)*A*((P:ℤ)*((p:ℤ)-1))+r := by
    have hp₁ := hp.one_lt.le
    exact_mod_cast h
  have hh := congrArg (fun w : ℤ => w*((p:ℤ)-1)) hZ
  change ((S:ℤ)*(sigma 1 (p^(2*e)):ℤ))*((p:ℤ)-1) = _ at hh
  rw [mul_assoc,hgeom] at hh
  change ((S:ℤ)*(p:ℤ)^2-(k:ℤ)*A*((p:ℤ)-1)^2)*(P:ℤ) = S+(r:ℤ)*((p:ℤ)-1)
  linarith only [hh]

private def smallRemainder (p e a : ℕ) : ℕ :=
  ((2^(a+1)-1)*((p^(2*e+1)-1)/(p-1))) % (twoTotient a*(p^(2*e-1)*(p-1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem checked_remainders : ∀ (p : Fin 124) (e : Fin 5) (a : Fin 7),
    p.val.Prime → 3 ≤ p.val → 0 < e.val → smallRemainder p e a ∉ forbidden := by
  decide +kernel

private theorem prime_power_remainder {p a e : ℕ} (hp : p.Prime) (hp₃ : 3 ≤ p) (he : 0 < e) :
    sigma 1 (2^a*p^(2*e)) % Nat.totient (2^a*p^(2*e)) ∉ forbidden := by
  let m := 2^a*p^(2*e)
  let r := sigma 1 m % Nat.totient m
  let k := sigma 1 m / Nat.totient m
  let P := p^(2*e-1)
  intro hr
  change r ∈ forbidden at hr
  obtain ⟨hr₀,hr₁⟩ := remainder_range hr
  have hcn : (2:ℕ).Coprime p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have hc := hcn.pow a (2*e)
  have hS : sigma 1 m = (2^(a+1)-1)*sigma 1 (p^(2*e)) := by
    dsimp [m]
    rw [isMultiplicative_sigma.map_mul_of_coprime hc,sigma_two_pow]
  have hphi : Nat.totient m = twoTotient a * Nat.totient (p^(2*e)) := by
    dsimp [m]
    rw [Nat.totient_mul hc,two_totient_eq]
  have hqr : (2^(a+1)-1)*sigma 1 (p^(2*e)) = k*twoTotient a*Nat.totient (p^(2*e))+r := by
    calc
      _ = sigma 1 m := hS.symm
      _ = Nat.totient m * k+r := (Nat.div_add_mod (sigma 1 m) (Nat.totient m)).symm
      _ = _ := by rw [hphi]; ring
  have hP : p ≤ P := by
    simpa only [P,pow_one] using
      (pow_le_pow_right₀ hp.one_lt.le (by omega : 1 ≤ 2*e-1))
  have h₂ : 1 ≤ (2:ℕ)^(a+1) := Nat.one_le_pow _ _ (by decide)
  have hEq := quotient_equation hp he hqr
  change ((((2^(a+1)-1:ℕ):ℤ))*(p:ℤ)^2-(k:ℤ)*twoTotient a*((p:ℤ)-1)^2)*(P:ℤ) =
    (((2^(a+1)-1:ℕ):ℤ))+(r:ℤ)*((p:ℤ)-1) at hEq
  rw [Int.ofNat_sub h₂] at hEq
  push_cast at hEq
  have bounds : p ≤ 123 ∧ a ≤ 6 ∧ P ≤ 3600 := by
    cases a with
    | zero =>
      norm_num [twoTotient] at hEq
      have hpP : p ∣ P := dvd_pow_self _ (by omega)
      have hpPZ : (p:ℤ) ∣ P := Int.natCast_dvd_natCast.mpr hpP
      obtain ⟨hb,hc⟩ := odd_power_bounds (by exact_mod_cast hp₃) (by exact_mod_cast hP)
        hpPZ (by exact_mod_cast hr₀) (by exact_mod_cast hr₁) hEq
      exact ⟨by exact_mod_cast hb.trans (by decide : (60:ℤ) ≤ 123),by decide,by exact_mod_cast hc⟩
    | succ a =>
      have ha : twoTotient (a+1) = 2^a := by simp [twoTotient]
      rw [ha,show a+1+1 = a+2 by omega,pow_add] at hEq
      have hEq' : ((4*((2:ℕ)^a:ℕ)-1)*(p:ℤ)^2-(k:ℤ)*((2:ℕ)^a:ℕ)*((p:ℤ)-1)^2)*(P:ℤ) =
          4*((2:ℕ)^a:ℕ)-1+(r:ℤ)*((p:ℤ)-1) := by
        push_cast
        norm_num at hEq ⊢
        linarith only [hEq]
      obtain ⟨hb,hA,hc⟩ := even_power_bounds hp hp₃ hP (by positivity : 0 < (2:ℕ)^a) hr₁ hEq'
      have haBound : a ≤ 5 := by
        by_contra! hbad
        have hpow : (2:ℕ)^6 ≤ 2^a := pow_le_pow_right₀ (by decide) (by omega)
        omega
      exact ⟨hb,by omega,hc⟩
  obtain ⟨hpB,haB,hPB⟩ := bounds
  have heB : e ≤ 4 := by
    by_contra! hbad
    have hpow : (3:ℕ)^9 ≤ p^9 := pow_le_pow_left₀ (by decide) hp₃ _
    have hmono : p^9 ≤ P := pow_le_pow_right₀ hp.one_lt.le (by omega)
    omega
  apply checked_remainders ⟨p,by omega⟩ ⟨e,by omega⟩ ⟨a,by omega⟩ hp hp₃ he
  have hrCalc : r = smallRemainder p e a := by
    dsimp [r,smallRemainder]
    rw [hS,hphi,sigma_prime_pow_closed hp,odd_prime_totient hp he]
  rwa [← hrCalc]

private theorem two_power_remainder (a : ℕ) : sigma 1 (2^a) % Nat.totient (2^a) ∉ forbidden := by
  cases a with
  | zero => decide +kernel
  | succ a =>
    let A : ℕ := 2^a
    have hA : 0 < A := by positivity
    rw [sigma_two_pow,Nat.totient_prime_pow_succ Nat.prime_two]
    simp only [Nat.reduceSub,mul_one,show a+1+1=a+2 by omega,pow_add]
    change (A*4-1)%A ∉ forbidden
    have h : A*4-1 = (A-1)+A*3 := by omega
    rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show A-1<A by omega)]
    intro hf
    have hA' : A ≤ 62 := by have := (remainder_range hf).2; omega
    have ha : a ≤ 5 := by
      by_contra! hbad
      have hpow : (2:ℕ)^6 ≤ 2^a := pow_le_pow_right₀ (by decide) (by omega)
      omega
    have table : ∀ j : Fin 6, (2^j.val-1) ∉ forbidden := by decide +kernel
    exact table ⟨a,by omega⟩ hf

private def quotientRatio (m : ℕ) : ℚ := (sigma 1 m : ℚ)/(Nat.totient m : ℚ)

private theorem quotientRatio_mul {m n : ℕ} (hc : m.Coprime n) :
    quotientRatio (m*n) = quotientRatio m * quotientRatio n := by
  unfold quotientRatio
  rw [Nat.totient_mul hc,isMultiplicative_sigma.map_mul_of_coprime hc]
  push_cast
  rw [mul_div_mul_comm]

private theorem quotientRatio_formula {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    quotientRatio (p^(2*e)) = ((p:ℚ)^2-1/(p:ℚ)^(2*e-1))/((p:ℚ)-1)^2 := by
  let P : ℚ := (p:ℚ)^(2*e-1)
  have hp1 : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  have hP : 0 < P := by dsimp [P]; positivity
  have hpow : (p:ℚ)^(2*e+1) = (p:ℚ)^2*P := by
    dsimp [P]
    rw [← pow_add,show 2+(2*e-1)=2*e+1 by omega]
  have hσ₀ : (sigma 1 (p^(2*e)):ℚ)*((p:ℚ)-1)=(p:ℚ)^(2*e+1)-1 := by
    exact_mod_cast sigma_prime_pow_int hp (2*e)
  have hσ : (sigma 1 (p^(2*e)):ℚ)=((p:ℚ)^2*P-1)/((p:ℚ)-1) := by
    apply (eq_div_iff (show (p:ℚ)-1≠0 by linarith)).mpr
    simpa only [hpow] using hσ₀
  unfold quotientRatio
  rw [hσ,odd_prime_totient hp he]
  have hp1n := hp.one_lt.le
  push_cast [Nat.cast_sub hp1n]
  change _/(P*((p:ℚ)-1)) = ((p:ℚ)^2-1/P)/((p:ℚ)-1)^2
  field_simp

private theorem quotientRatio_mono {p e f : ℕ} (hp : p.Prime) (he : 0 < e) (hef : e ≤ f) :
    quotientRatio (p^(2*e)) ≤ quotientRatio (p^(2*f)) := by
  rw [quotientRatio_formula hp he,quotientRatio_formula hp (he.trans_le hef)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg ((p:ℚ)-1))
  apply sub_le_sub_left
  have hp1 : (1:ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0:ℚ) < p := by exact_mod_cast hp.pos
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ hp1 (by omega)

private theorem quotientRatio_upper {p e u : ℕ} (hp : p.Prime) (he : 0 < e) (hu : 1 < u) (hup : u ≤ p) :
    quotientRatio (p^(2*e)) ≤ ((u:ℚ)/((u:ℚ)-1))^2 := by
  have hp' : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  have hu' : (1:ℚ) < u := by exact_mod_cast hu
  have hup' : (u:ℚ) ≤ p := by exact_mod_cast hup
  have hfrac : (p:ℚ)/((p:ℚ)-1) ≤ (u:ℚ)/((u:ℚ)-1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith only [hup']
  calc
    _ ≤ ((p:ℚ)/((p:ℚ)-1))^2 := by
      rw [quotientRatio_formula hp he,div_pow]
      exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (sq_nonneg _)
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hfrac 2

private theorem sigma_pos_sub_phi {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    Nat.totient (p^(2*e))+1 ≤ sigma 1 (p^(2*e)) := by
  rw [odd_prime_totient hp he]
  have hw : p^(2*e)=p^(2*e-1)*p := by rw [←pow_succ,show 2*e-1+1=2*e by omega]
  have hd : p^(2*e) ≤ sigma 1 (p^(2*e)) := by
    rw [sigma_one_apply_prime_pow hp]
    exact Finset.single_le_sum (f := fun j : ℕ => p^j) (by simp) (by simp)
  have hpos : 0 < p^(2*e-1) := pow_pos hp.pos _
  have diff : p^(2*e-1)*p = p^(2*e-1)*(p-1)+p^(2*e-1) := by
    rw [← Nat.mul_succ,show (p-1).succ=p by have := hp.one_lt; omega]
  calc
    _ ≤ p^(2*e-1)*(p-1)+p^(2*e-1) := by omega
    _ = p^(2*e) := by rw [← diff,← hw]
    _ ≤ _ := hd

private theorem phi_prime_power_mono {p e f : ℕ} (hp : p.Prime) (he : 0 < e) (hef : e ≤ f) :
    Nat.totient (p^(2*e)) ≤ Nat.totient (p^(2*f)) := by
  rw [odd_prime_totient hp he,odd_prime_totient hp (he.trans_le hef)]
  exact Nat.mul_le_mul_right _ (pow_le_pow_right₀ hp.one_lt.le (by omega))

private theorem phi_square_lower {p e q : ℕ} (hp : p.Prime) (he : 0 < e) (_hq : 1 ≤ q) (hqp : q ≤ p) :
    q*(q-1) ≤ Nat.totient (p^(2*e)) := by
  have hm := phi_prime_power_mono hp (by decide : 0<(1:ℕ)) he
  rw [odd_prime_totient hp (by decide : 0<(1:ℕ))] at hm
  norm_num at hm
  exact (Nat.mul_le_mul hqp (Nat.sub_le_sub_right hqp 1)).trans hm

private theorem quotient_remainder_ratio {m : ℕ} (hm : 0 < m) :
    let k := sigma 1 m / Nat.totient m
    let r := sigma 1 m % Nat.totient m
    (k:ℚ) ≤ quotientRatio m ∧ quotientRatio m < (k:ℚ)+1 ∧
      (r:ℚ) = (quotientRatio m-k)*(Nat.totient m:ℚ) := by
  dsimp only
  let k := sigma 1 m / Nat.totient m
  let r := sigma 1 m % Nat.totient m
  have hphi := Nat.totient_pos.mpr hm
  have hφ : (0:ℚ) < Nat.totient m := by exact_mod_cast hphi
  have hrem : r < Nat.totient m := Nat.mod_lt _ hphi
  have hd : (sigma 1 m:ℚ) = (Nat.totient m:ℚ)*k+r := by
    exact_mod_cast (Nat.div_add_mod (sigma 1 m) (Nat.totient m)).symm
  have hremQ : (r:ℚ) < Nat.totient m := by exact_mod_cast hrem
  refine ⟨?_,?_,?_⟩
  · change (k:ℚ) ≤ quotientRatio m
    unfold quotientRatio
    apply (le_div_iff₀ hφ).mpr
    linarith only [hd,show (0:ℚ) ≤ r by positivity]
  · change quotientRatio m < (k:ℚ)+1
    unfold quotientRatio
    apply (div_lt_iff₀ hφ).mpr
    linarith only [hd,hremQ]
  · change (r:ℚ) = (quotientRatio m-k)*(Nat.totient m:ℚ)
    unfold quotientRatio
    field_simp
    linarith only [hd]

private theorem ratio_three_one : quotientRatio (3^(2*(1:ℕ))) = (13/6:ℚ) := by decide +kernel
private theorem ratio_three_two : quotientRatio (3^(2*(2:ℕ))) = (121/54:ℚ) := by decide +kernel
private theorem ratio_five_one : quotientRatio (5^(2*(1:ℕ))) = (31/20:ℚ) := by decide +kernel
private theorem ratio_seven_one : quotientRatio (7^(2*(1:ℕ))) = (57/42:ℚ) := by decide +kernel

set_option maxRecDepth 5000 in
private theorem odd_two_prime_remainder {p q e f : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp₃ : 3 ≤ p) (hpq : p < q) (he : 0 < e) (hf : 0 < f) :
    sigma 1 (p^(2*e)*q^(2*f)) % Nat.totient (p^(2*e)*q^(2*f)) ∉ forbidden := by
  let m := p^(2*e)*q^(2*f)
  let k := sigma 1 m / Nat.totient m
  let r := sigma 1 m % Nat.totient m
  intro hr
  change r ∈ forbidden at hr
  have hr₁ := (remainder_range hr).2
  have hrQ : (r:ℚ) ≤ 61 := by exact_mod_cast hr₁
  have hcop : (p^(2*e)).Coprime (q^(2*f)) := ((Nat.coprime_primes hp hq).mpr hpq.ne).pow _ _
  have hphi : Nat.totient m = Nat.totient (p^(2*e))*Nat.totient (q^(2*f)) := Nat.totient_mul hcop
  have hσ : sigma 1 m = sigma 1 (p^(2*e))*sigma 1 (q^(2*f)) := isMultiplicative_sigma.map_mul_of_coprime hcop
  have hρ : quotientRatio m = quotientRatio (p^(2*e))*quotientRatio (q^(2*f)) := quotientRatio_mul hcop
  have hm : 0 < m := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  obtain ⟨hklo,hkhi,hrEq⟩ := quotient_remainder_ratio hm
  change (k:ℚ) ≤ quotientRatio m at hklo
  change quotientRatio m < (k:ℚ)+1 at hkhi
  change (r:ℚ) = (quotientRatio m-k)*(Nat.totient m:ℚ) at hrEq
  have hpos (x : ℕ) : 0 ≤ quotientRatio x := by unfold quotientRatio; positivity
  have hkill (a b : ℚ) (j : ℕ)
      (hlo : a ≤ quotientRatio m) (hhi : quotientRatio m < (j:ℚ)+1)
      (hj : (j:ℚ) ≤ a) (hb : b ≤ Nat.totient m) (hb₀ : 0 ≤ b)
      (hgap : 61 < (a-j)*b) : False := by
    have hk₁ : (k:ℚ) < (j:ℚ)+1 := hklo.trans_lt hhi
    have hk₂ : (j:ℚ) < (k:ℚ)+1 := (hj.trans hlo).trans_lt hkhi
    have hk₁' : k < j+1 := by exact_mod_cast hk₁
    have hk₂' : j < k+1 := by exact_mod_cast hk₂
    have hkj : k=j := by omega
    have hf := mul_le_mul (sub_le_sub_right hlo (j:ℚ)) hb hb₀ (sub_nonneg.mpr (hj.trans hlo))
    rw [hkj] at hrEq
    linarith only [hf,hrEq,hrQ,hgap]
  have pp (a b : ℚ) (ha : a ≤ quotientRatio (p^(2*e))) (hb : b ≤ quotientRatio (q^(2*f)))
      (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) : a*b ≤ quotientRatio m := by
    rw [hρ]
    exact mul_le_mul ha hb hb₀ (hpos _)
  have pu (a b : ℚ) (ha : quotientRatio (p^(2*e)) ≤ a) (hb : quotientRatio (q^(2*f)) ≤ b)
      (ha₀ : 0 ≤ a) : quotientRatio m ≤ a*b := by
    rw [hρ]
    exact mul_le_mul ha hb (hpos _) ha₀
  have hqOdd : q%2=1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hpOdd : p%2=1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hlarge (c : ℕ) (hc : c ≤ Nat.totient (p^(2*e))) (d : ℕ) (hd : d ≤ Nat.totient (q^(2*f))) :
      ((c*d:ℕ):ℚ) ≤ Nat.totient m := by
    rw [hphi]
    exact_mod_cast Nat.mul_le_mul hc hd
  by_cases hq₁₁ : 11 ≤ q
  · have hφq : 110 ≤ Nat.totient (q^(2*f)) := phi_square_lower hq hf (by decide : 1≤11) hq₁₁
    have hqu : quotientRatio (q^(2*f)) ≤ (121/100:ℚ) := by
      have hh := quotientRatio_upper hq hf (by decide : 1<11) hq₁₁
      norm_num at hh
      exact hh
    by_cases hp3 : p=3
    · subst p
      have hpl : (13/6:ℚ) ≤ quotientRatio (3^(2*e)) := by
        have hh := quotientRatio_mono Nat.prime_three (by decide : 0<1) he
        rw [ratio_three_one] at hh
        exact hh
      have hql : (1:ℚ) ≤ quotientRatio (q^(2*f)) := by
        unfold quotientRatio
        have hqPos := Nat.totient_pos.mpr (pow_pos hq.pos (2*f))
        exact (one_le_div (by exact_mod_cast hqPos)).mpr
          (by exact_mod_cast (sigma_pos_sub_phi hq hf).trans' (Nat.le_add_right _ 1))
      have hpu : quotientRatio (3^(2*e)) ≤ (9/4:ℚ) := by
        have hh := quotientRatio_upper Nat.prime_three he (by decide : 1<3) (by decide : 3≤3)
        norm_num at hh
        exact hh
      have hlow := pp _ _ hpl hql (by norm_num) (by norm_num)
      have hhigh := pu _ _ hpu hqu (by norm_num)
      have hb := hlarge 6 (phi_square_lower Nat.prime_three he (by decide : 1≤3) (by decide : 3≤3)) 110 hφq
      norm_num at hlow hhigh hb
      exact hkill (13/6) 660 2 hlow (hhigh.trans_lt (by norm_num)) (by norm_num) (by exact_mod_cast hb) (by norm_num) (by norm_num)
    · have hpu : quotientRatio (p^(2*e)) ≤ (25/16:ℚ) := by
        have hh := quotientRatio_upper hp he (by decide : 1<5) (by omega : 5≤p)
        norm_num at hh
        exact hh
      have hhigh := pu _ _ hpu hqu (by norm_num)
      have hlt : (k:ℚ) < 2 := by linarith only [hhigh,hklo]
      have hk : k<2 := by exact_mod_cast hlt
      have hΦ : Nat.totient m ≤ sigma 1 m := by
        rw [hphi,hσ]
        exact Nat.mul_le_mul ((Nat.le_add_right _ 1).trans (sigma_pos_sub_phi hp he))
          ((Nat.le_add_right _ 1).trans (sigma_pos_sub_phi hq hf))
      have hl : 1 ≤ quotientRatio m := by
        unfold quotientRatio
        exact (one_le_div (by exact_mod_cast Nat.totient_pos.mpr hm)).mpr (by exact_mod_cast hΦ)
      have hk' : k=1 := by
        rcases Nat.eq_zero_or_pos k with hz | hpos
        · rw [hz] at hkhi
          norm_num at hkhi
          exact ((not_lt_of_ge hl) hkhi).elim
        · omega
      have hbig : Nat.totient m+110 ≤ sigma 1 m := by
        calc
          _ ≤ Nat.totient m+Nat.totient (q^(2*f)) := Nat.add_le_add_left hφq _
          _ = (Nat.totient (p^(2*e))+1)*Nat.totient (q^(2*f)) := by rw [hphi]; ring
          _ ≤ _ := by
            rw [hσ]
            exact Nat.mul_le_mul (sigma_pos_sub_phi hp he) ((Nat.le_add_right _ 1).trans (sigma_pos_sub_phi hq hf))
      have hM := Nat.div_add_mod (sigma 1 m) (Nat.totient m)
      change Nat.totient m*k+r=sigma 1 m at hM
      rw [hk',mul_one] at hM
      omega
  · have hq' : q=5 ∨ q=7 := by
      have hq9 : q≠9 := fun h => (by decide : ¬ (9:ℕ).Prime) (h ▸ hq)
      omega
    have hp' : p=3 ∨ p=5 := by omega
    rcases hq' with rfl | rfl <;> rcases hp' with rfl | rfl
    · have hpl := quotientRatio_mono Nat.prime_three (by decide : 0<1) he
      have hql := quotientRatio_mono (by decide : Nat.Prime 5) (by decide : 0<1) hf
      rw [ratio_three_one] at hpl
      rw [ratio_five_one] at hql
      have hpu := quotientRatio_upper Nat.prime_three he (by decide : 1<3) (by decide : 3≤3)
      have hqu := quotientRatio_upper (by decide : Nat.Prime 5) hf (by decide : 1<5) (by decide : 5≤5)
      norm_num at hpu hqu
      have hlo := pp _ _ hpl hql (by norm_num) (by norm_num)
      have hhi := pu _ _ hpu hqu (by norm_num)
      by_cases hb : e=1 ∧ f=1
      · obtain ⟨rfl,rfl⟩ := hb
        have hr43 : r=43 := by decide +kernel
        rw [hr43] at hr
        exact (by decide : 43 ∉ forbidden) hr
      · have hφ : (1080:ℚ) ≤ Nat.totient m := by
          by_cases he₂ : 2≤e
          · have hpl' := phi_prime_power_mono Nat.prime_three (by decide : 0<2) he₂
            norm_num [odd_prime_totient Nat.prime_three] at hpl'
            have h := hlarge 54 hpl' 20 (phi_square_lower (by decide : Nat.Prime 5) hf (by decide : 1≤5) (by decide : 5≤5))
            simpa using h
          · have hf₂ : 2≤f := by omega
            have hql' := phi_prime_power_mono (by decide : Nat.Prime 5) (by decide : 0<2) hf₂
            norm_num [odd_prime_totient (by decide : Nat.Prime 5)] at hql'
            have h := hlarge 6 (phi_square_lower Nat.prime_three he (by decide : 1≤3) (by decide : 3≤3)) 500 hql'
            norm_num at h
            exact_mod_cast (show (1080:ℕ) ≤ Nat.totient m from (by decide : 1080≤3000).trans h)
        norm_num at hlo hhi
        exact hkill (403/120) 1080 3 hlo (hhi.trans_lt (by norm_num)) (by norm_num) hφ (by norm_num) (by norm_num)
    · omega
    · have hqu := quotientRatio_upper (by decide : Nat.Prime 7) hf (by decide : 1<7) (by decide : 7≤7)
      have hql := quotientRatio_mono (by decide : Nat.Prime 7) (by decide : 0<1) hf
      rw [ratio_seven_one] at hql
      norm_num at hqu
      by_cases he₁ : e=1
      · subst e
        have hpr := ratio_three_one
        have hlo := pp _ _ hpr.ge hql (by norm_num) (by norm_num)
        have hhi := pu _ _ hpr.le hqu (by norm_num)
        have hb := hlarge 6 (phi_square_lower Nat.prime_three he (by decide : 1≤3) (by decide : 3≤3))
          42 (phi_square_lower (by decide : Nat.Prime 7) hf (by decide : 1≤7) (by decide : 7≤7))
        norm_num at hlo hhi hb
        exact hkill (247/84) 252 2 hlo (hhi.trans_lt (by norm_num)) (by norm_num) (by exact_mod_cast hb) (by norm_num) (by norm_num)
      · have he₂ : 2≤e := by omega
        have hpl := quotientRatio_mono Nat.prime_three (by decide : 0<2) he₂
        rw [ratio_three_two] at hpl
        have hpu := quotientRatio_upper Nat.prime_three he (by decide : 1<3) (by decide : 3≤3)
        norm_num at hpu
        have hlo := pp _ _ hpl hql (by norm_num) (by norm_num)
        have hhi := pu _ _ hpu hqu (by norm_num)
        have hφ := phi_prime_power_mono Nat.prime_three (by decide : 0<2) he₂
        norm_num [odd_prime_totient Nat.prime_three] at hφ
        have hb := hlarge 54 hφ 42 (phi_square_lower (by decide : Nat.Prime 7) hf (by decide : 1≤7) (by decide : 7≤7))
        norm_num at hlo hhi hb
        exact hkill (2299/756) 2268 3 hlo (hhi.trans_lt (by norm_num)) (by norm_num) (by exact_mod_cast hb) (by norm_num) (by norm_num)
    · have hpl := quotientRatio_mono (by decide : Nat.Prime 5) (by decide : 0<1) he
      have hql := quotientRatio_mono (by decide : Nat.Prime 7) (by decide : 0<1) hf
      rw [ratio_five_one] at hpl
      rw [ratio_seven_one] at hql
      have hpu := quotientRatio_upper (by decide : Nat.Prime 5) he (by decide : 1<5) (by decide : 5≤5)
      have hqu := quotientRatio_upper (by decide : Nat.Prime 7) hf (by decide : 1<7) (by decide : 7≤7)
      norm_num at hpu hqu
      have hlo := pp _ _ hpl hql (by norm_num) (by norm_num)
      have hhi := pu _ _ hpu hqu (by norm_num)
      have hb := hlarge 20 (phi_square_lower (by decide : Nat.Prime 5) he (by decide : 1≤5) (by decide : 5≤5))
        42 (phi_square_lower (by decide : Nat.Prime 7) hf (by decide : 1≤7) (by decide : 7≤7))
      norm_num at hlo hhi hb
      exact hkill (589/280) 840 2 hlo (hhi.trans_lt (by norm_num)) (by norm_num) (by exact_mod_cast hb) (by norm_num) (by norm_num)

private theorem odd_square_two_support {s : ℕ} (hs : 0 < s) (hodd : Odd s)
    (hsup : s.primeFactors.card = 2) : sigma 1 (s^2) % Nat.totient (s^2) ∉ forbidden := by
  obtain ⟨p,q,hne,hset⟩ := Finset.card_eq_two.mp hsup
  have hnos : ¬ 2 ∣ s := by
    intro hd
    have h₀ := Nat.mod_eq_zero_of_dvd hd
    have h₁ := Nat.odd_iff.mp hodd
    omega
  have data : ∀ p ∈ s.primeFactors, p.Prime ∧ 3 ≤ p ∧ 0 < s.factorization p := by
    intro p hmem
    have hp := Nat.prime_of_mem_primeFactors hmem
    have hd := Nat.dvd_of_mem_primeFactors hmem
    have hne : p ≠ 2 := fun h => hnos (h ▸ hd)
    have hm := hp.two_le
    exact ⟨hp,by omega,hp.factorization_pos_of_dvd hs.ne' hd⟩
  obtain ⟨hp,hp₃,he⟩ := data p (by rw [hset]; simp)
  obtain ⟨hq,hq₃,hf⟩ := data q (by rw [hset]; simp)
  have hprod := Nat.prod_primeFactors_pow_factorization hs.ne'
  rw [hset,Finset.prod_pair hne] at hprod
  have hpow : s^2=p^(2*s.factorization p)*q^(2*s.factorization q) := by
    nth_rw 1 [hprod]
    rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm (s.factorization p) 2,Nat.mul_comm (s.factorization q) 2]
  rw [hpow]
  rcases lt_or_gt_of_ne hne with h | h
  · exact odd_two_prime_remainder hp hq hp₃ h he hf
  · rw [mul_comm]
    exact odd_two_prime_remainder hq hp hq₃ h hf he

private theorem prime_power_ratio_formula {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    quotientRatio (p^e) = ((p:ℚ)^2-1/(p:ℚ)^(e-1))/((p:ℚ)-1)^2 := by
  let P : ℚ := (p:ℚ)^(e-1)
  have hp1 : (1:ℚ) < p := by exact_mod_cast hp.one_lt
  have hP : 0 < P := by dsimp [P]; positivity
  have hpow : (p:ℚ)^(e+1) = (p:ℚ)^2*P := by
    dsimp [P]
    rw [← pow_add,show 2+(e-1)=e+1 by omega]
  have hσ₀ : (sigma 1 (p^e):ℚ)*((p:ℚ)-1)=(p:ℚ)^(e+1)-1 := by
    exact_mod_cast sigma_prime_pow_int hp e
  have hσ : (sigma 1 (p^e):ℚ)=((p:ℚ)^2*P-1)/((p:ℚ)-1) := by
    apply (eq_div_iff (show (p:ℚ)-1≠0 by linarith)).mpr
    simpa only [hpow] using hσ₀
  unfold quotientRatio
  rw [hσ,Nat.totient_prime_pow hp he]
  push_cast [Nat.cast_sub hp.one_lt.le]
  change _/(P*((p:ℚ)-1)) = ((p:ℚ)^2-1/P)/((p:ℚ)-1)^2
  field_simp

private theorem prime_power_ratio_mono {p e f : ℕ} (hp : p.Prime) (he : 0 < e) (hef : e ≤ f) :
    quotientRatio (p^e) ≤ quotientRatio (p^f) := by
  rw [prime_power_ratio_formula hp he,prime_power_ratio_formula hp (he.trans_le hef)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg ((p:ℚ)-1))
  apply sub_le_sub_left
  have hp1 : (1:ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hp0 : (0:ℚ) < p := by exact_mod_cast hp.pos
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ hp1 (by omega)

private theorem prime_power_ratio_limit {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    quotientRatio (p^e) ≤ ((p:ℚ)/((p:ℚ)-1))^2 := by
  rw [prime_power_ratio_formula hp he,div_pow]
  exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (sq_nonneg _)

private theorem prime_power_phi_mono {p e f : ℕ} (hp : p.Prime) (he : 0 < e) (hef : e ≤ f) :
    Nat.totient (p^e) ≤ Nat.totient (p^f) := by
  rw [Nat.totient_prime_pow hp he,Nat.totient_prime_pow hp (he.trans_le hef)]
  exact Nat.mul_le_mul_right _ (pow_le_pow_right₀ hp.one_lt.le (by omega))


private structure SquareSlot where
  prime : ℕ
  lo : ℕ := 1
  fixed : Bool := false
deriving Repr

private def exponentFor (p e : ℕ) : ℕ := if p=2 then e else 2*e

private def phiSquare (p e : ℕ) : ℕ := p^(exponentFor p e-1)*(p-1)

private def sigmaSquare (p e : ℕ) : ℕ := (p^(exponentFor p e+1)-1)/(p-1)

private def productStats (a b : ℕ × ℕ) : ℕ × ℕ := (a.1*b.1,a.2*b.2)

private def slotStats (p e : ℕ) : ℕ × ℕ := (phiSquare p e,sigmaSquare p e)

private def lowerSquareStats : List SquareSlot → ℕ × ℕ
  | [] => (1,1)
  | s::ss => productStats (slotStats s.prime s.lo) (lowerSquareStats ss)

private def upperSquareStats : List SquareSlot → ℕ × ℕ
  | [] => (1,1)
  | s::ss => productStats (if s.fixed then slotStats s.prime s.lo
      else ((s.prime-1)^2,s.prime^2)) (upperSquareStats ss)

private def chooseSquareSlot (slots : List SquareSlot) : Option ℕ :=
  let chosen := slots.zipIdx.foldl (fun last (slot,i) =>
    if slot.fixed then last
    else
      let score := slot.prime^(exponentFor slot.prime slot.lo-1)
      match last with
      | none => some (i,score)
      | some (_,v) => if score < v then some (i,score) else last) none
  chosen.map Prod.fst

private def upperSquareReject (U : ℕ × ℕ) (k remaining q : ℕ) : Bool :=
  decide (U.2*q^(2*remaining) ≤ k*U.1*(q-1)^(2*remaining))

private def enlargeSquareLimit (U : ℕ × ℕ) (k remaining : ℕ) : ℕ → ℕ → ℕ
  | 0, q => q
  | fuel+1, q =>
    if upperSquareReject U k remaining q then q
    else enlargeSquareLimit U k remaining fuel (2*q)

private def narrowSquareLimit (U : ℕ × ℕ) (k remaining : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel+1, lo, hi =>
    if hi ≤ lo then hi
    else
      let q := (lo+hi)/2
      if upperSquareReject U k remaining q then narrowSquareLimit U k remaining fuel lo q
      else narrowSquareLimit U k remaining fuel (q+1) hi

private def squareLimit (U : ℕ × ℕ) (k remaining first : ℕ) : ℕ :=
  max first (narrowSquareLimit U k remaining 32 first (enlargeSquareLimit U k remaining 24 first))

private def oddCandidates (lo hi : ℕ) : List ℕ :=
  let first := lo+1-lo%2
  List.range' first ((hi-first+1)/2) 2

private def passesSquareWheel (q : ℕ) : Bool := decide (q≤19 ∨ q.Coprime 9699690)

private theorem prime_passes_square_wheel {q : ℕ} (hp : q.Prime) : passesSquareWheel q=true := by
  apply decide_eq_true
  by_cases h : q≤19
  · exact Or.inl h
  right
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  let wheel := [2,3,5,7,11,13,17,19]
  have hprod : wheel.prod=9699690 := by decide
  have fact (p : ℕ) (hm : p∈wheel) : Prime p := by
    apply Nat.prime_iff.mp
    simp only [wheel,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hm := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hp) fact (hprod.symm ▸ hd)
  simp only [wheel,List.mem_cons,List.not_mem_nil,or_false] at hm
  omega

private def checkSquareSupport (k : ℕ) : ℕ → List SquareSlot → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel+1, slots, remaining, next, postponed =>
    let L := lowerSquareStats slots
    let U := upperSquareStats slots
    let floor := (next*(next-1))^remaining
    let target := k*L.1*floor+61
    let allFixed := slots.all SquareSlot.fixed
    let splitExponent (_ : Unit) := match chooseSquareSlot slots with
      | none => false
      | some i =>
        checkSquareSupport k fuel (slots.modify i fun s => {s with fixed := true})
          remaining next (postponed+1) &&
        checkSquareSupport k fuel (slots.modify i fun s => {s with lo := s.lo+1})
          remaining next (postponed+1)
    if target < L.2*floor then true
    else if remaining=0 then
      if upperSquareReject U k 0 next then true
      else if allFixed then decide (L.2-k*L.1 ∉ forbidden)
      else splitExponent ()
    else if target = L.2*floor then true
    else
      let first := max next (2*L.2*floor/(target-L.2*floor)+1)
      let checkPrime q :=
        if passesSquareWheel q then
          checkSquareSupport k fuel (slots++[⟨q,1,false⟩]) (remaining-1) (q+2) 0 || decide (¬ q.Prime)
        else true
      if allFixed && decide (k*L.1 ≤ L.2) then
        (oddCandidates first ((61/L.2+1)/2)).all checkPrime
      else if upperSquareReject U k remaining first then true
      else if decide (U.2 < k*U.1) &&
          (allFixed || decide (3 ≤ postponed) || upperSquareReject U k remaining (first+32)) then
        let limit := squareLimit U k remaining first
        upperSquareReject U k remaining limit &&
        (oddCandidates first limit).all checkPrime
      else splitExponent ()


private def squareRatio (x : ℕ × ℕ) : ℚ := (x.2:ℚ)/(x.1:ℚ)

private theorem squareRatio_product (a b : ℕ×ℕ) :
    squareRatio (productStats a b)=squareRatio a*squareRatio b := by
  simp [squareRatio,productStats,Nat.cast_mul,mul_div_mul_comm]

private theorem exponentFor_pos {p e : ℕ} (he : 0 < e) : 0 < exponentFor p e := by
  unfold exponentFor
  split <;> omega

private theorem exponentFor_mono (p : ℕ) {e f : ℕ} (hef : e ≤ f) :
    exponentFor p e ≤ exponentFor p f := by
  by_cases h : p=2 <;> simp [exponentFor,h,hef,Nat.mul_le_mul_left]

private theorem slotStats_prime {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    slotStats p e = (Nat.totient (p^exponentFor p e),sigma 1 (p^exponentFor p e)) := by
  simp only [slotStats,phiSquare,sigmaSquare,Nat.totient_prime_pow hp (exponentFor_pos he),sigma_prime_pow_closed hp]

private theorem slotStats_value {p e : ℕ} (hp : p.Prime) (he : 0 < e) (hn : p≠2) :
    slotStats p e = (Nat.totient (p^(2*e)),sigma 1 (p^(2*e))) := by
  simpa only [exponentFor,if_neg hn] using slotStats_prime hp he

private theorem slotRatio_prime {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    squareRatio (slotStats p e)=quotientRatio (p^exponentFor p e) := by
  rw [slotStats_prime hp he]
  rfl

private theorem slotRatio {p e : ℕ} (hp : p.Prime) (he : 0 < e) (hn : p≠2) :
    squareRatio (slotStats p e)=quotientRatio (p^(2*e)) := by
  rw [slotStats_value hp he hn]
  rfl

private theorem quotientRatio_strong_lower {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    1+2/(p:ℚ) < quotientRatio (p^(2*e)) := by
  apply lt_of_lt_of_le _ (quotientRatio_mono hp (e:=1) (by decide) he)
  rw [quotientRatio_formula hp (e:=1) (by decide)]
  norm_num
  have hp₁ : (1:ℚ)<p := by exact_mod_cast hp.one_lt
  have hn : (p:ℚ)≠0 := by linarith
  have hd : 0<((p:ℚ)-1)^2 := by positivity
  apply (lt_div_iff₀ hd).mpr
  calc
    (1+2/(p:ℚ))*((p:ℚ)-1)^2 = (p:ℚ)^2-3+2/p := by field_simp; ring
    _ < _ := by
      have hlt : (p:ℚ)⁻¹ < 1 := by simpa only [one_div] using (div_lt_one (by positivity)).mpr hp₁
      rw [div_eq_mul_inv]
      linarith

private def squareActualStats : List (ℕ×ℕ) → ℕ×ℕ
  | [] => (1,1)
  | (p,e)::tail => productStats (slotStats p e) (squareActualStats tail)

private theorem squareStats_append (xs ys : List (ℕ×ℕ)) :
    squareActualStats (xs++ys)=productStats (squareActualStats xs) (squareActualStats ys) := by
  induction xs with
  | nil => simp [squareActualStats,productStats]
  | cons x xs ih =>
    simp [squareActualStats,ih,productStats,mul_assoc]

private def admittedSquare (s : SquareSlot) (z : ℕ×ℕ) : Prop :=
  s.prime=z.1 ∧ z.1.Prime ∧ 0 < s.lo ∧ s.lo ≤ z.2 ∧ (s.fixed=true → z.2=s.lo)

private theorem squareBox_bounds {slots : List SquareSlot} {xs : List (ℕ×ℕ)}
    (matched : List.Forall₂ admittedSquare slots xs) :
    0 < (lowerSquareStats slots).1 ∧ (lowerSquareStats slots).1 ≤ (squareActualStats xs).1 ∧
    0 < (upperSquareStats slots).1 ∧
    squareRatio (lowerSquareStats slots) ≤ squareRatio (squareActualStats xs) ∧
    squareRatio (squareActualStats xs) ≤ squareRatio (upperSquareStats slots) := by
  induction matched with
  | nil => norm_num [lowerSquareStats,upperSquareStats,squareActualStats,squareRatio]
  | @cons s z ss zs h hz ih =>
    obtain ⟨hp,hprime,hlo,hle,hfix⟩ := h
    obtain ⟨hlt,hφ,hut,hll,huu⟩ := ih
    have he := hlo.trans_le hle
    have hst : 0 < (slotStats z.1 s.lo).1 := by
      rw [slotStats_prime hprime hlo]
      exact Nat.totient_pos.mpr (pow_pos hprime.pos _)
    have hsb : (slotStats z.1 s.lo).1 ≤ (slotStats z.1 z.2).1 := by
      rw [slotStats_prime hprime hlo,slotStats_prime hprime he]
      exact prime_power_phi_mono hprime (exponentFor_pos hlo) (exponentFor_mono _ hle)
    have hsl : squareRatio (slotStats z.1 s.lo) ≤ squareRatio (slotStats z.1 z.2) := by
      rw [slotRatio_prime hprime hlo,slotRatio_prime hprime he]
      exact prime_power_ratio_mono hprime (exponentFor_pos hlo) (exponentFor_mono _ hle)
    have hsu : squareRatio (slotStats z.1 z.2) ≤
        squareRatio (if s.fixed then slotStats z.1 s.lo else ((z.1-1)^2,z.1^2)) := by
      split
      · rw [hfix (by assumption)]
      · rw [slotRatio_prime hprime he]
        simpa [squareRatio,Nat.cast_sub hprime.one_lt.le,div_pow] using
          (prime_power_ratio_limit hprime (exponentFor_pos he))
    have hu : 0 < (if s.fixed then slotStats z.1 s.lo else ((z.1-1)^2,z.1^2)).1 := by
      split
      · exact hst
      · exact pow_pos (Nat.sub_pos_of_lt hprime.one_lt) _
    simp only [lowerSquareStats,upperSquareStats,squareActualStats,hp,squareRatio_product]
    exact ⟨Nat.mul_pos hst hlt,Nat.mul_le_mul hsb hφ,Nat.mul_pos hu hut,
      mul_le_mul hsl hll (by unfold squareRatio; positivity) (by unfold squareRatio; positivity),
      mul_le_mul hsu huu (by unfold squareRatio; positivity) (by unfold squareRatio; positivity)⟩

private theorem squareSuffix_bounds {q : ℕ} {xs : List (ℕ×ℕ)} (hq : 3 ≤ q)
    (valid : ∀ z∈xs, z.1.Prime ∧ 0 < z.2) (after : ∀ z∈xs, q ≤ z.1) :
    (q*(q-1))^xs.length ≤ (squareActualStats xs).1 ∧
    squareRatio (squareActualStats xs) ≤ ((q:ℚ)/((q:ℚ)-1))^(2*xs.length) ∧
    (1:ℚ) ≤ squareRatio (squareActualStats xs) := by
  induction xs with
  | nil => norm_num [squareActualStats,squareRatio]
  | cons z xs ih =>
    obtain ⟨hp,he⟩ := valid z (by simp)
    have hzp := after z (by simp)
    have hn : z.1≠2 := by omega
    obtain ⟨hφ,hup,hlo⟩ := ih (fun y hy => valid y (by simp [hy])) (fun y hy => after y (by simp [hy]))
    have hpφ : q*(q-1) ≤ (slotStats z.1 z.2).1 := by
      rw [slotStats_value hp he hn]
      exact phi_square_lower hp he (by omega) hzp
    have hu := quotientRatio_upper hp he (by omega) hzp
    have hl : (1:ℚ) ≤ quotientRatio (z.1^(2*z.2)) := by
      have h := quotientRatio_strong_lower hp he
      linarith only [h,show 0≤(2:ℚ)/z.1 by positivity]
    constructor
    · simp only [squareActualStats,productStats,List.length_cons,pow_succ]
      rw [mul_comm ((q*(q-1))^xs.length)]
      exact Nat.mul_le_mul hpφ hφ
    simp only [squareActualStats,squareRatio_product,slotRatio hp he hn]
    constructor
    · rw [List.length_cons,show 2*(xs.length+1)=2+2*xs.length by omega,pow_add]
      exact mul_le_mul hu hup (by unfold squareRatio; positivity) (by positivity)
    · simpa only [one_mul] using mul_le_mul hl hlo (by norm_num) (by positivity)

private theorem squareStats_fixed {slots : List SquareSlot} {xs : List (ℕ×ℕ)}
    (matched : List.Forall₂ admittedSquare slots xs) (fixed : slots.all SquareSlot.fixed = true) :
    squareActualStats xs = lowerSquareStats slots := by
  induction matched with
  | nil => rfl
  | @cons s z ss zs h _ ih =>
    simp only [List.all_cons,Bool.and_eq_true] at fixed
    simp [squareActualStats,lowerSquareStats,h.1,h.2.2.2.2 fixed.1,ih fixed.2]

private theorem square_split {slots : List SquareSlot} {xs : List (ℕ×ℕ)} (i : ℕ)
    (matched : List.Forall₂ admittedSquare slots xs) :
    List.Forall₂ admittedSquare (slots.modify i fun s => {s with fixed := true}) xs ∨
    List.Forall₂ admittedSquare (slots.modify i fun s => {s with lo := s.lo+1}) xs := by
  induction matched generalizing i with
  | nil => exact Or.inl (by simp)
  | @cons s z ss zs h hz ih =>
    cases i with
    | zero =>
      obtain ⟨hp,hprime,hlo,hle,hfix⟩ := h
      by_cases he : z.2=s.lo
      · exact Or.inl (.cons ⟨hp,hprime,hlo,hle,fun _ => he⟩ hz)
      · exact Or.inr (.cons ⟨hp,hprime,by dsimp; omega,by dsimp; omega,
          fun hf => False.elim (he (hfix hf))⟩ hz)
    | succ i =>
      rcases ih i with h | h
      · exact Or.inl (.cons ‹admittedSquare s z› h)
      · exact Or.inr (.cons ‹admittedSquare s z› h)


private theorem squareLower_sigma_pos {slots : List SquareSlot} {xs : List (ℕ×ℕ)}
    (h : List.Forall₂ admittedSquare slots xs) : 0<(lowerSquareStats slots).2 := by
  induction h with
  | nil => decide
  | @cons s z ss zs hz _ ih =>
    have hp := hz.2.1
    have hl := hz.2.2.1
    simp only [lowerSquareStats,productStats,hz.1,slotStats_prime hp hl]
    exact Nat.mul_pos (sigma_pos 1 _ (pow_ne_zero _ hp.ne_zero)) ih

private theorem square_threshold {M : ℕ×ℕ} {k r D : ℕ}
    (hD : 0 < D) (hmin : D ≤ M.1) (hr : 0 < r) (hrMax : r ≤ 61)
    (eq : M.2=k*M.1+r) :
    (k:ℚ)<squareRatio M ∧ squareRatio M≤((k*D+61:ℕ):ℚ)/D := by
  have hD' : (0:ℚ)<D := by exact_mod_cast hD
  have hM' : (0:ℚ)<M.1 := by exact_mod_cast hD.trans_le hmin
  have hmin' : (D:ℚ)≤M.1 := by exact_mod_cast hmin
  have hr' : (0:ℚ)<r := by exact_mod_cast hr
  have hrMax' : (r:ℚ)≤61 := by exact_mod_cast hrMax
  have heq : squareRatio M=(k:ℚ)+(r:ℚ)/M.1 := by
    unfold squareRatio
    rw [eq]
    push_cast
    rw [add_div,mul_div_cancel_right₀ _ hM'.ne']
  constructor
  · rw [heq]
    linarith only [show 0<(r:ℚ)/M.1 by positivity]
  · rw [heq]
    calc
      _ ≤ (k:ℚ)+61/(D:ℚ) := by
        exact add_le_add_right ((div_le_div_of_nonneg_right hrMax' hM'.le).trans
          (div_le_div_of_nonneg_left (by norm_num) hD' hmin')) _
      _ = _ := by
        push_cast
        rw [add_div,mul_div_cancel_right₀ _ hD'.ne']

private theorem square_pref_lower {slots : List SquareSlot} {xs ys : List (ℕ×ℕ)} {next k r : ℕ}
    (hm : List.Forall₂ admittedSquare slots xs)
    (valid : ∀ z∈ys, z.1.Prime ∧ 0 < z.2)
    (next₀ : 3 ≤ next) (after : ∀ z∈ys, next ≤ z.1)
    (hr : 0 < r) (hrMax : r ≤ 61)
    (eq : (squareActualStats (xs++ys)).2=k*(squareActualStats (xs++ys)).1+r) :
    let L := lowerSquareStats slots
    let F := (next*(next-1))^ys.length
    let T := k*L.1*F+61
    L.2*F ≤ T ∧ (∀ z zs, ys=z::zs → L.2*F*(z.1+2)<T*z.1) := by
  let L := lowerSquareStats slots
  let F := (next*(next-1))^ys.length
  let D := L.1*F
  let A := L.2*F
  let T := k*L.1*F+61
  let M := productStats (squareActualStats xs) (squareActualStats ys)
  obtain ⟨hL,hφ,_,hlo,_⟩ := squareBox_bounds hm
  obtain ⟨hF,_,hsuf⟩ := squareSuffix_bounds next₀ valid after
  have hFpos : 0 < F := pow_pos (Nat.mul_pos (by omega) (by omega)) _
  have hD : 0 < D := Nat.mul_pos hL hFpos
  have hM : D ≤ M.1 := Nat.mul_le_mul hφ hF
  rw [squareStats_append] at eq
  have hbound := (square_threshold hD hM hr hrMax eq).2
  have ht : k*D+61=T := by simp [D,T,mul_assoc]
  rw [ht,squareRatio_product] at hbound
  have hD' : (0:ℚ)<D := by exact_mod_cast hD
  have hLF : squareRatio L=(A:ℚ)/D := by
    unfold squareRatio
    dsimp [A,D]
    push_cast
    exact (mul_div_mul_right _ _ (by exact_mod_cast hFpos.ne' : (F:ℚ)≠0)).symm
  have hLQ : (0:ℚ)<squareRatio L := by
    unfold squareRatio
    exact div_pos (by exact_mod_cast squareLower_sigma_pos hm) (by exact_mod_cast hL)
  have hpref : squareRatio L ≤ (T:ℚ)/D := by
    have hh := mul_le_mul hlo hsuf (by norm_num) (hLQ.trans_le hlo).le
    rw [mul_one] at hh
    exact hh.trans hbound
  change A ≤ T ∧ _
  constructor
  · rw [hLF] at hpref
    exact_mod_cast (div_le_div_iff_of_pos_right hD').mp hpref
  · intro z zs hys
    have hz' : z∈ys := by simp [hys]
    have hzn := after z hz'
    have hn : z.1≠2 := by omega
    obtain ⟨hp,he⟩ := valid z hz'
    have htail : ∀ t∈zs, t.1.Prime ∧ 0 < t.2 := fun t ht => valid t (by simp [hys,ht])
    have hafter : ∀ t∈zs, next ≤ t.1 := fun t ht => after t (by simp [hys,ht])
    have hy : 1+2/(z.1:ℚ) < squareRatio (squareActualStats ys) := by
      have h := quotientRatio_strong_lower hp he
      have hzs := (squareSuffix_bounds next₀ htail hafter).2.2
      have hu : 0 ≤ quotientRatio (z.1^(2*z.2)) := by unfold quotientRatio; positivity
      have hZ : quotientRatio (z.1^(2*z.2))*1 ≤
          quotientRatio (z.1^(2*z.2))*squareRatio (squareActualStats zs) :=
        mul_le_mul_of_nonneg_left hzs hu
      rw [mul_one] at hZ
      rw [hys,squareActualStats,squareRatio_product,slotRatio hp he hn]
      exact h.trans_le hZ
    have hX : 0 < squareRatio (squareActualStats xs) := hLQ.trans_le hlo
    have h₁ := mul_le_mul_of_nonneg_right hlo (show 0 ≤ 1+2/(z.1:ℚ) by positivity)
    have h₂ := mul_lt_mul_of_pos_left hy hX
    have htop : squareRatio L*(1+2/(z.1:ℚ))<(T:ℚ)/D := (h₁.trans_lt h₂).trans_le hbound
    have hzQ : (0:ℚ)<z.1 := by exact_mod_cast hp.pos
    rw [hLF] at htop
    have heQ : (A:ℚ)/D*(1+2/(z.1:ℚ))=((A:ℚ)*(z.1+2))/((D:ℚ)*z.1) := by
      field_simp
    rw [heQ,div_lt_div_iff₀ (mul_pos hD' hzQ) hD'] at htop
    have ht : (A:ℚ)*(z.1+2)<(T:ℚ)*z.1 :=
      lt_of_mul_lt_mul_right (by simpa only [mul_assoc,mul_left_comm,mul_comm] using htop) hD'.le
    exact_mod_cast ht

private theorem square_upper_impossible {slots : List SquareSlot}
    {xs ys : List (ℕ×ℕ)} {q k r : ℕ} (hm : List.Forall₂ admittedSquare slots xs)
    (valid : ∀ z∈ys, z.1.Prime ∧ 0 < z.2) (hq : 3 ≤ q) (after : ∀ z∈ys, q ≤ z.1)
    (hup : upperSquareReject (upperSquareStats slots) k ys.length q = true)
    (hr : 0 < r) (eq : (squareActualStats (xs++ys)).2=k*(squareActualStats (xs++ys)).1+r) : False := by
  let U := upperSquareStats slots
  let F := (q*(q-1))^ys.length
  let D := U.1*(q-1)^(2*ys.length)
  let N := U.2*q^(2*ys.length)
  let M := productStats (squareActualStats xs) (squareActualStats ys)
  obtain ⟨hL,hφ,hU,_,hhi⟩ := squareBox_bounds hm
  obtain ⟨hF,hsuf,_⟩ := squareSuffix_bounds hq valid after
  have hFpos : 0 < F := pow_pos (Nat.mul_pos (by omega) (by omega)) _
  have hM : 0 < M.1 := Nat.mul_pos (hL.trans_le hφ) (hFpos.trans_le hF)
  have hD : 0 < D := Nat.mul_pos hU (pow_pos (Nat.sub_pos_of_lt (by omega)) _)
  have hD' : (0:ℚ)<D := by exact_mod_cast hD
  have hcap : (N:ℚ)/D≤(k:ℚ) := by
    apply (div_le_iff₀ hD').mpr
    have hnat : N ≤ k*D := by
      simpa only [N,D,mul_assoc] using (of_decide_eq_true hup)
    exact_mod_cast hnat
  have htop : squareRatio M≤(N:ℚ)/D := by
    rw [squareRatio_product]
    have h := mul_le_mul hhi hsuf (by unfold squareRatio; positivity) (by unfold squareRatio; positivity)
    have hq₁ : 1 ≤ q := by omega
    dsimp [N,D]
    push_cast [Nat.cast_sub hq₁]
    rw [mul_div_mul_comm,← div_pow]
    exact h
  rw [squareStats_append] at eq
  have he : (M.2:ℚ)=(k:ℚ)*M.1+r := by exact_mod_cast eq
  have hmin : (k:ℚ)<squareRatio M := by
    apply (lt_div_iff₀ (by exact_mod_cast hM)).mpr
    have hr' : (0:ℚ)<r := by exact_mod_cast hr
    linarith only [he,hr']
  exact hmin.not_ge (htop.trans hcap)


private theorem prime_square_gap {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    Nat.totient (p^(2*e))+(2*p+1) ≤ sigma 1 (p^(2*e)) := by
  have hde : 2 ≤ 2*e := by omega
  let d := 2*e-2
  have hd : d+2=2*e := by dsimp [d]; omega
  rw [← hd,sigma_one_apply_prime_pow hp,Finset.sum_range_succ,Finset.sum_range_succ,
    Nat.totient_prime_pow hp (by omega)]
  have hpow : p ≤ p^(d+1) := by
    simpa only [pow_one] using (pow_le_pow_right₀ hp.one_lt.le (by omega : 1 ≤ d+1))
  have hs : 1≤∑ i ∈ Finset.range (d+1), p^i := by
    have h : p^0≤∑ i ∈ Finset.range (d+1), p^i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    simpa only [pow_zero] using h
  have hpow' : p^(d+2)=p^(d+1)*(p-1)+p^(d+1) := by
    rw [pow_succ,←Nat.mul_succ,show (p-1).succ=p by have := hp.one_lt; omega]
  simp only [show d+2-1=d+1 by omega,hpow']
  omega

private theorem square_suffix_gap {q : ℕ} {z : ℕ×ℕ} {ys : List (ℕ×ℕ)}
    (hp : z.1.Prime) (he : 0 < z.2) (hq : 3 ≤ q) (hz : q ≤ z.1)
    (valid : ∀ x∈ys, x.1.Prime ∧ 0 < x.2) (after : ∀ x∈ys, q ≤ x.1) :
    (squareActualStats (z::ys)).1+(2*z.1+1) ≤ (squareActualStats (z::ys)).2 := by
  obtain ⟨hφ,_,hlo⟩ := squareSuffix_bounds hq valid after
  have hφ₀ : 0 < (q*(q-1))^ys.length := pow_pos (Nat.mul_pos (by omega) (by omega)) _
  have hpos := hφ₀.trans_le hφ
  have hposQ : (0:ℚ)<(squareActualStats ys).1 := by exact_mod_cast hpos
  have hle : (squareActualStats ys).1≤(squareActualStats ys).2 := by
    have h := (le_div_iff₀ hposQ).mp hlo
    rw [one_mul] at h
    exact_mod_cast h
  have hgap : (slotStats z.1 z.2).1+(2*z.1+1) ≤ (slotStats z.1 z.2).2 := by
    rw [slotStats_value hp he (by omega)]
    exact prime_square_gap hp he
  have h := Nat.mul_le_mul hgap hle
  rw [Nat.add_mul] at h
  have hm : 2*z.1+1 ≤ (2*z.1+1)*(squareActualStats ys).1 := by
    simpa using Nat.mul_le_mul_left (2*z.1+1) hpos
  simp only [squareActualStats,productStats]
  omega


private theorem in_odd_candidates {lo hi q : ℕ} (hlo : lo ≤ q) (hhi : q < hi) (hodd : q%2=1) :
    q∈oddCandidates lo hi := by
  unfold oddCandidates
  apply List.mem_range'.mpr
  refine ⟨(q-(lo+1-lo%2))/2, ?_, ?_⟩ <;> omega

private theorem check_square_support_sound {k r : ℕ} (fuel : ℕ)
    {slots : List SquareSlot} {xs ys : List (ℕ×ℕ)} {remaining next postponed : ℕ}
    (matched : List.Forall₂ admittedSquare slots xs)
    (valid : ∀ z∈ys, z.1.Prime ∧ 0 < z.2)
    (ordered : ys.Pairwise (fun x y => x.1+2 ≤ y.1))
    (after : ∀ z∈ys, next ≤ z.1) (next₀ : 3 ≤ next) (hsize : ys.length=remaining)
    (hr : 0 < r) (hrMax : r ≤ 61) (hrAllowed : r∈forbidden)
    (checked : checkSquareSupport k fuel slots remaining next postponed=true) :
    (squareActualStats (xs++ys)).2≠k*(squareActualStats (xs++ys)).1+r := by
  induction fuel generalizing slots xs ys remaining next postponed with
  | zero => simp [checkSquareSupport] at checked
  | succ fuel ih =>
    intro eq
    let L := lowerSquareStats slots
    let U := upperSquareStats slots
    let F := (next*(next-1))^remaining
    let T := k*L.1*F+61
    let A := L.2*F
    have ⟨hA,hstrict⟩ := square_pref_lower matched valid (by omega) after hr hrMax eq
    simp only [hsize] at hA hstrict
    change A ≤ T at hA
    have hl : ¬ T < A := not_lt_of_ge hA
    have upper (q : ℕ) (hq : 3 ≤ q) (hs : ∀ z∈ys, q ≤ z.1)
        (hc : upperSquareReject U k remaining q=true) : False :=
      square_upper_impossible matched valid hq hs (by simpa only [hsize] using hc) hr eq
    let splitExponent :=
      match chooseSquareSlot slots with
      | none => false
      | some i =>
        checkSquareSupport k fuel (slots.modify i fun s => {s with fixed := true})
          remaining next (postponed+1) &&
        checkSquareSupport k fuel (slots.modify i fun s => {s with lo := s.lo+1})
          remaining next (postponed+1)
    have splitSound (hc : splitExponent=true) : False := by
      cases hi : chooseSquareSlot slots with
      | none => simp [splitExponent,hi] at hc
      | some i =>
        simp only [splitExponent,hi,Bool.and_eq_true] at hc
        rcases square_split i matched with hs | hs
        · exact ih hs valid ordered after next₀ hsize hc.1 eq
        · exact ih hs valid ordered after next₀ hsize hc.2 eq
    rw [checkSquareSupport,if_neg hl] at checked
    by_cases hz : remaining=0
    · have hy : ys=[] := List.length_eq_zero_iff.mp (hsize.trans hz)
      simp only [if_pos hz] at checked
      by_cases hu : upperSquareReject U k 0 next=true
      · exact upper next (by omega) after (by simpa only [hz] using hu)
      rw [if_neg hu] at checked
      by_cases hf : slots.all SquareSlot.fixed=true
      · have hc : L.2-k*L.1∉forbidden := of_decide_eq_true (by simpa only [if_pos hf] using checked)
        have hv := squareStats_fixed matched hf
        rw [hy,List.append_nil,hv] at eq
        change L.2=k*L.1+r at eq
        apply hc
        rwa [eq,Nat.add_sub_cancel_left]
      · exact splitSound (by simpa only [if_neg hf] using checked)
    rw [if_neg hz] at checked
    cases ys with
    | nil => simp at hsize; exact hz hsize.symm
    | cons z rest =>
      have hznext := after z (by simp)
      have hb : ∀ y∈rest, z.1+2 ≤ y.1 := (List.pairwise_cons.mp ordered).1
      have hall (q : ℕ) (h : q ≤ z.1) : ∀ y∈z::rest, q ≤ y.1 := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact h
        · have := hb y hy
          omega
      have he : A*(z.1+2)<T*z.1 := hstrict z rest rfl
      have ht : A < T := by
        by_contra! hn
        have hmul := Nat.mul_le_mul_right z.1 hn
        rw [Nat.mul_add] at he
        omega
      have hDiff : 0 < T-A := Nat.sub_pos_of_lt ht
      have hpart : T*z.1=A*z.1+(T-A)*z.1 := by rw [← Nat.add_mul,Nat.add_sub_of_le hA]
      have hcut : 2*A/(T-A)<z.1 := by
        apply (Nat.div_lt_iff_lt_mul hDiff).mpr
        rw [Nat.mul_add,hpart] at he
        rw [mul_comm z.1, mul_comm 2 A]
        omega
      rw [if_neg ht.ne'] at checked
      let first := max next (2*L.2*F/(T-A)+1)
      have hfnext : next ≤ first := le_max_left _ _
      have hformat : 2*L.2*F=2*A := mul_assoc _ _ _
      have hfirst : first ≤ z.1 := max_le hznext (by rw [hformat]; omega)
      let checkPrime (q : ℕ) :=
        if passesSquareWheel q then
          checkSquareSupport k fuel (slots++[⟨q,1,false⟩]) (remaining-1) (q+2) 0 || decide (¬ q.Prime)
        else true
      have covers (limit : ℕ) (validCheck : (oddCandidates first limit).all checkPrime=true)
          (hq : z.1 < limit) : False := by
        obtain ⟨hp,hepos⟩ := valid z (by simp)
        have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
        have hzmem := in_odd_candidates hfirst hq hodd
        have hc := List.all_eq_true.mp validCheck z.1 hzmem
        simp [checkPrime,prime_passes_square_wheel hp,hp] at hc
        have ha : admittedSquare ⟨z.1,1,false⟩ z := ⟨rfl,hp,Nat.one_pos,hepos,by simp⟩
        have hm := List.rel_append matched (.cons ha .nil)
        have hsz : rest.length=remaining-1 := by simp only [List.length_cons] at hsize; omega
        have hn := ih hm (fun z hz => valid z (List.mem_cons_of_mem _ hz))
          (List.pairwise_cons.mp ordered).2 hb (by omega) hsz hc
        rw [List.append_assoc,List.singleton_append] at hn
        exact hn eq
      by_cases hlarge : (slots.all SquareSlot.fixed && decide (k*L.1 ≤ L.2))=true
      · rw [if_pos hlarge] at checked
        simp only [Bool.and_eq_true,decide_eq_true_eq] at hlarge
        have hσ : 0 < L.2 := squareLower_sigma_pos matched
        obtain ⟨hp,hepos⟩ := valid z (by simp)
        have hgap := square_suffix_gap hp hepos next₀ hznext
          (fun y hy => valid y (List.mem_cons_of_mem _ hy))
          (fun y hy => after y (List.mem_cons_of_mem _ hy))
        let Y := squareActualStats (z::rest)
        change Y.1+(2*z.1+1)≤Y.2 at hgap
        have hs := squareStats_fixed matched hlarge.1
        rw [squareStats_append,hs] at eq
        change L.2*Y.2=k*(L.1*Y.1)+r at eq
        have ha := Nat.mul_le_mul_right Y.1 hlarge.2
        rw [mul_assoc] at ha
        have hb := Nat.mul_le_mul_left L.2 hgap
        rw [Nat.mul_add] at hb
        have hn : (2*z.1+1)*L.2 ≤ 61 := by rw [mul_comm]; omega
        have hdiv : 2*z.1+1 ≤ 61/L.2 := (Nat.le_div_iff_mul_le hσ).mpr hn
        exact covers ((61/L.2+1)/2) checked (by omega)
      rw [if_neg hlarge] at checked
      by_cases hu : upperSquareReject U k remaining first=true
      · exact upper first (by omega) (hall first hfirst) hu
      rw [if_neg hu] at checked
      by_cases hrun : (decide (U.2 < k*U.1) &&
          (slots.all SquareSlot.fixed || decide (3 ≤ postponed) ||
            upperSquareReject U k remaining (first+32))) = true
      · rw [if_pos hrun] at checked
        let limit := squareLimit U k remaining first
        have hlimit : first ≤ limit := le_max_left _ _
        simp only [Bool.and_eq_true] at checked
        obtain ⟨hc,hallcheck⟩ := checked
        by_cases hq : limit ≤ z.1
        · exact upper limit (by omega) (hall limit hq) hc
        exact covers limit hallcheck (lt_of_not_ge hq)
      · rw [if_neg hrun] at checked
        exact splitSound checked


private theorem square_actual_products (s : ℕ) (L : List ℕ) :
    squareActualStats (L.map fun q => (q,s.factorization q)) =
        ((L.map fun q => phiSquare q (s.factorization q)).prod,
          (L.map fun q => sigmaSquare q (s.factorization q)).prod) := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    simp only [List.map_cons,List.prod_cons,squareActualStats,ih,productStats,slotStats]

private theorem square_actual_factorization {s : ℕ} (hs : 0 < s) (noTwo : ¬2∣s) :
    squareActualStats ((s.primeFactors.sort (·≤·)).map fun q => (q,s.factorization q)) =
      (Nat.totient (s^2),sigma 1 (s^2)) := by
  let L := s.primeFactors.sort (·≤·)
  have hlist : L.toFinset=s.primeFactors := Finset.sort_toFinset _ _
  have hnd : L.Nodup := Finset.sort_nodup _ _
  have hm : s^2≠0 := pow_ne_zero _ hs.ne'
  rw [square_actual_products]
  apply Prod.ext
  · change (L.map fun q => phiSquare q (s.factorization q)).prod=Nat.totient (s^2)
    rw [← List.prod_toFinset _ hnd,hlist,Nat.totient_eq_prod_factorization hm]
    unfold Finsupp.prod
    rw [Nat.support_factorization,Nat.primeFactors_pow s (by decide : (2:ℕ)≠0)]
    apply Finset.prod_congr rfl
    intro p hp
    have hn : p≠2 := fun h => noTwo (h ▸ Nat.dvd_of_mem_primeFactors hp)
    simp [phiSquare,exponentFor,hn,Nat.factorization_pow,smul_eq_mul]
  · change (L.map fun q => sigmaSquare q (s.factorization q)).prod=sigma 1 (s^2)
    rw [← List.prod_toFinset _ hnd,hlist,sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k:=1) hm,
      Nat.primeFactors_pow s (by decide : (2:ℕ)≠0)]
    apply Finset.prod_congr rfl
    intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    have hn : p≠2 := fun he => noTwo (he ▸ Nat.dvd_of_mem_primeFactors hp)
    rw [show sigmaSquare p (s.factorization p)=sigma 1 (p^(2*s.factorization p)) from
      by simp [sigmaSquare,exponentFor,hn,sigma_prime_pow_closed h],sigma_one_apply_prime_pow h]
    simp [Nat.factorization_pow,smul_eq_mul]

private theorem support_list_four {α : Type} (L : List α) (h : L.length=4) :
    ∃ p q v t : α, L=[p,q,v,t] := by
  rcases L with _ | ⟨p,_ | ⟨q,_ | ⟨v,_ | ⟨t,_ | ⟨w,ws⟩⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact ⟨p,q,v,t,rfl⟩
  · simp at h

private theorem four_support_quotient {p q v t e f g j k r : ℕ}
    (hp₃ : 3 ≤ p) (hq₅ : 5 ≤ q) (hv₇ : 7 ≤ v) (ht₁₁ : 11 ≤ t)
    (valid : ∀ z∈[(p,e),(q,f),(v,g),(t,j)], z.1.Prime ∧ 0 < z.2)
    (hr : 0 < r) (hrMax : r ≤ 61)
    (eq : (squareActualStats [(p,e),(q,f),(v,g),(t,j)]).2 =
      k*(squareActualStats [(p,e),(q,f),(v,g),(t,j)]).1+r) : 2 ≤ k ∧ k ≤ 5 := by
  let M := squareActualStats [(p,e),(q,f),(v,g),(t,j)]
  let Y := squareActualStats [(q,f),(v,g),(t,j)]
  obtain ⟨hp,he⟩ := valid (p,e) (by simp)
  obtain ⟨hq,hf⟩ := valid (q,f) (by simp)
  obtain ⟨hv,hg⟩ := valid (v,g) (by simp)
  obtain ⟨ht,hj⟩ := valid (t,j) (by simp)
  have tailValid : ∀ z∈[(q,f),(v,g),(t,j)], z.1.Prime ∧ 0 < z.2 :=
    fun z hz => valid z (List.mem_cons_of_mem _ hz)
  have tailAfter : ∀ z∈[(q,f),(v,g),(t,j)], 3 ≤ z.1 := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> dsimp <;> omega
  obtain ⟨hφ,_,hY⟩ := squareSuffix_bounds (q:=3) (by decide) tailValid tailAfter
  change 216 ≤ Y.1 at hφ
  have hφp : 0<(slotStats p e).1 := by
    simp only [slotStats_value hp he (by omega)]
    exact Nat.totient_pos.mpr (pow_pos hp.pos _)
  have hφY : (0:ℚ)<Y.1 := by exact_mod_cast (show 0 < Y.1 by omega)
  have hY' : Y.1 ≤ Y.2 := by
    have hy := (le_div_iff₀ hφY).mp hY
    rw [one_mul] at hy
    exact_mod_cast hy
  have hplus : (slotStats p e).1+1≤(slotStats p e).2 := by
    simpa only [slotStats_value hp he (by omega)] using sigma_pos_sub_phi hp he
  have hmul := Nat.mul_le_mul hplus hY'
  rw [Nat.add_mul,one_mul] at hmul
  have hgap : M.1+216 ≤ M.2 := by
    change _ ≤ (slotStats p e).2*Y.2
    exact (Nat.add_le_add_left hφ _).trans hmul
  have hM : 0 < M.1 := Nat.mul_pos hφp (show 0 < Y.1 by omega)
  have hk₂ : 2 ≤ k := by
    by_contra! hk
    have hsmall := Nat.mul_le_mul_right M.1 (show k ≤ 1 by omega)
    change M.2=k*M.1+r at eq
    omega
  have hratio := (square_threshold hM (le_refl M.1) hr hrMax eq).1
  have htop : squareRatio M < 6 := by
    simp only [M,squareActualStats,squareRatio_product,slotRatio hp he (by omega),slotRatio hq hf (by omega),
      slotRatio hv hg (by omega),slotRatio ht hj (by omega),show squareRatio (1,1)=1 by norm_num [squareRatio],mul_one]
    calc
      _ ≤ (9/4:ℚ)*((25/16:ℚ)*((49/36:ℚ)*(121/100:ℚ))) := by
        have bp := quotientRatio_upper hp he (u:=3) (by decide) hp₃
        have bq := quotientRatio_upper hq hf (u:=5) (by decide) hq₅
        have bv := quotientRatio_upper hv hg (u:=7) (by decide) hv₇
        have bt := quotientRatio_upper ht hj (u:=11) (by decide) ht₁₁
        norm_num at bp bq bv bt
        have h₁ := mul_le_mul bv bt (by unfold quotientRatio; positivity) (by norm_num)
        have h₂ := mul_le_mul bq h₁ (by unfold quotientRatio; positivity) (by norm_num)
        exact mul_le_mul bp h₂ (by unfold quotientRatio; positivity) (by norm_num)
      _ < _ := by norm_num
  have hk₆ : k < 6 := by exact_mod_cast hratio.trans htop
  exact ⟨hk₂,by omega⟩

private theorem odd_square_four_support
    (certified : ∀ k : ℕ, 2 ≤ k → k ≤ 5 → checkSquareSupport k 40 [] 4 3 0=true)
    {s : ℕ} (hs : 0 < s) (ho : Odd s) (hcard : s.primeFactors.card=4) :
    sigma 1 (s^2) % Nat.totient (s^2) ∉ forbidden := by
  intro hf
  let m := s^2
  let k := sigma 1 m / Nat.totient m
  let r := sigma 1 m % Nat.totient m
  let L := s.primeFactors.sort (·≤·)
  let support := L.map fun q => (q,s.factorization q)
  have hsize : L.length=4 := by simp [L,hcard]
  obtain ⟨p,q,v,t,hL⟩ := support_list_four L hsize
  have hmem (x : ℕ) : x∈L ↔ x∈s.primeFactors := Finset.mem_sort _
  have noTwo : ¬ 2∣s := by
    intro h
    have h₂ := Nat.mod_eq_zero_of_dvd h
    have h' := Nat.odd_iff.mp ho
    omega
  have hdata : ∀ x∈L, x.Prime ∧ 3 ≤ x ∧ x%2=1 ∧ 0 < s.factorization x := by
    intro x hx
    have hm := (hmem x).mp hx
    have hp := Nat.prime_of_mem_primeFactors hm
    have hd := Nat.dvd_of_mem_primeFactors hm
    have hne : x≠2 := fun h => noTwo (h ▸ hd)
    have hp₂ := hp.two_le
    exact ⟨hp,by omega,Nat.odd_iff.mp (hp.odd_of_ne_two hne),hp.factorization_pos_of_dvd hs.ne' hd⟩
  have hvalid : ∀ z∈support, z.1.Prime ∧ 0 < z.2 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact ⟨(hdata x hx).1,(hdata x hx).2.2.2⟩
  have hafter : ∀ z∈support, 3 ≤ z.1 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact (hdata x hx).2.1
  have horder : support.Pairwise (fun x y => x.1+2 ≤ y.1) := by
    apply List.pairwise_map.mpr
    have hlt : L.Pairwise (·<·) := (Finset.sortedLT_sort s.primeFactors).pairwise
    have hodd : ∀ x∈L, x%2=1 := fun x hx => (hdata x hx).2.2.1
    have hboth : L.Pairwise (fun x y => x < y ∧ x%2=1 ∧ y%2=1) :=
      hlt.and (List.pairwise_of_forall_mem_list fun x hx y hy => ⟨hodd x hx,hodd y hy⟩)
    apply hboth.imp
    rintro a b ⟨hab,ha,hb⟩
    dsimp
    omega
  have hsupport : support=[(p,s.factorization p),(q,s.factorization q),
      (v,s.factorization v),(t,s.factorization t)] := by simp [support,hL]
  have hgap := horder
  rw [hsupport] at hgap
  have hpq := (List.pairwise_cons.mp hgap).1 (q,s.factorization q) (by simp)
  have hqv := (List.pairwise_cons.mp (List.pairwise_cons.mp hgap).2).1 (v,s.factorization v) (by simp)
  have hvt := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hgap).2).2).1
    (t,s.factorization t) (by simp)
  dsimp at hpq hqv hvt
  obtain ⟨_,hp₃,_,_⟩ := hdata p (by simp [hL])
  obtain ⟨ht,_,_,_⟩ := hdata t (by simp [hL])
  have ht9 : t≠9 := fun h => (by decide : ¬ (9:ℕ).Prime) (h ▸ ht)
  have hrange := remainder_range hf
  have hpos : 0 < r := by change 5 ≤ r ∧ r ≤ 61 at hrange; omega
  have hrMax : r ≤ 61 := hrange.2
  have hexact : squareActualStats support=(Nat.totient m,sigma 1 m) := square_actual_factorization hs noTwo
  have eq : (squareActualStats support).2=k*(squareActualStats support).1+r := by
    rw [hexact]
    simpa only [k,r,mul_comm] using (Nat.div_add_mod (sigma 1 m) (Nat.totient m)).symm
  have hq₅ : 5 ≤ q := by omega
  have hv₇ : 7 ≤ v := by omega
  have ht₁₁ : 11 ≤ t := by omega
  have hk := four_support_quotient hp₃ hq₅ hv₇ ht₁₁
    (by simpa only [hsupport] using hvalid) hpos hrMax (by simpa only [hsupport] using eq)
  exact check_square_support_sound 40 List.Forall₂.nil hvalid horder hafter (by decide)
    (by simp [support,hsize]) hpos hrMax hf (certified k hk.1 hk.2) eq


private theorem three_support_quotient {p q v e f g k r : ℕ}
    (hp₃ : 3 ≤ p) (hq₅ : 5 ≤ q) (hv₇ : 7 ≤ v)
    (valid : ∀ z∈[(p,e),(q,f),(v,g)], z.1.Prime ∧ 0 < z.2)
    (hr : 0 < r) (hrMax : r ≤ 61)
    (eq : (squareActualStats [(p,e),(q,f),(v,g)]).2 =
      k*(squareActualStats [(p,e),(q,f),(v,g)]).1+r) : 2 ≤ k ∧ k ≤ 4 := by
  let M := squareActualStats [(p,e),(q,f),(v,g)]
  let Y := squareActualStats [(q,f),(v,g)]
  obtain ⟨hp,he⟩ := valid (p,e) (by simp)
  obtain ⟨hq,hf⟩ := valid (q,f) (by simp)
  obtain ⟨hv,hg⟩ := valid (v,g) (by simp)
  have tailValid : ∀ z∈[(q,f),(v,g)], z.1.Prime ∧ 0 < z.2 :=
    fun z hz => valid z (List.mem_cons_of_mem _ hz)
  have tailAfter : ∀ z∈[(q,f),(v,g)], 5 ≤ z.1 := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> dsimp <;> omega
  obtain ⟨hφ,_,hY⟩ := squareSuffix_bounds (q:=5) (by decide) tailValid tailAfter
  change 400 ≤ Y.1 at hφ
  have hφp : 0<(slotStats p e).1 := by
    simp only [slotStats_value hp he (by omega)]
    exact Nat.totient_pos.mpr (pow_pos hp.pos _)
  have hφY : (0:ℚ)<Y.1 := by exact_mod_cast (show 0 < Y.1 by omega)
  have hY' : Y.1 ≤ Y.2 := by
    have hy := (le_div_iff₀ hφY).mp hY
    rw [one_mul] at hy
    exact_mod_cast hy
  have hplus : (slotStats p e).1+1≤(slotStats p e).2 := by
    simpa only [slotStats_value hp he (by omega)] using sigma_pos_sub_phi hp he
  have hmul := Nat.mul_le_mul hplus hY'
  rw [Nat.add_mul,one_mul] at hmul
  have hgap : M.1+400 ≤ M.2 := by
    change _ ≤ (slotStats p e).2*Y.2
    exact (Nat.add_le_add_left hφ _).trans hmul
  have hM : 0 < M.1 := Nat.mul_pos hφp (show 0 < Y.1 by omega)
  have hk₂ : 2 ≤ k := by
    by_contra! hk
    have hsmall := Nat.mul_le_mul_right M.1 (show k ≤ 1 by omega)
    change M.2=k*M.1+r at eq
    omega
  have hratio := (square_threshold hM (le_refl M.1) hr hrMax eq).1
  have htop : squareRatio M < 5 := by
    simp only [M,squareActualStats,squareRatio_product,slotRatio hp he (by omega),slotRatio hq hf (by omega),
      slotRatio hv hg (by omega),show squareRatio (1,1)=1 by norm_num [squareRatio],mul_one]
    calc
      _ ≤ (9/4:ℚ)*((25/16:ℚ)*(49/36:ℚ)) := by
        have bp := quotientRatio_upper hp he (u:=3) (by decide) hp₃
        have bq := quotientRatio_upper hq hf (u:=5) (by decide) hq₅
        have bv := quotientRatio_upper hv hg (u:=7) (by decide) hv₇
        norm_num at bp bq bv
        have hh := mul_le_mul bq bv (by unfold quotientRatio; positivity) (by norm_num)
        exact mul_le_mul bp hh (by unfold quotientRatio; positivity) (by norm_num)
      _ < _ := by norm_num
  have hk₅ : k < 5 := by exact_mod_cast hratio.trans htop
  exact ⟨hk₂,by omega⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem three_support_k2 : checkSquareSupport 2 40 [] 3 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem three_support_k3 : checkSquareSupport 3 40 [] 3 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem three_support_k4 : checkSquareSupport 4 40 [] 3 3 0=true := by decide +kernel

private theorem three_support_checked (k : ℕ) (hk₁ : 2 ≤ k) (hk₂ : k ≤ 4) :
    checkSquareSupport k 40 [] 3 3 0=true := by
  have h : k=2 ∨ k=3 ∨ k=4 := by omega
  rcases h with rfl | rfl | rfl
  · exact three_support_k2
  · exact three_support_k3
  · exact three_support_k4

private theorem list_of_length_three {α : Type} (s : List α) (hs : s.length=3) :
    ∃ p q v : α, s=[p,q,v] := by
  rcases s with _ | ⟨p,_ | ⟨q,_ | ⟨v,_ | ⟨t,rest⟩⟩⟩⟩
  · simp at hs
  · simp at hs
  · simp at hs
  · exact ⟨p,q,v,rfl⟩
  · simp at hs

private theorem odd_square_three_support
    {s : ℕ} (hs : 0 < s) (ho : Odd s) (hcard : s.primeFactors.card=3) :
    sigma 1 (s^2) % Nat.totient (s^2) ∉ forbidden := by
  intro hf
  let m := s^2
  let k := sigma 1 m / Nat.totient m
  let r := sigma 1 m % Nat.totient m
  let L := s.primeFactors.sort (·≤·)
  let support := L.map fun q => (q,s.factorization q)
  have hsize : L.length=3 := by simp [L,hcard]
  obtain ⟨p,q,v,hL⟩ := list_of_length_three L hsize
  have hmem (x : ℕ) : x∈L ↔ x∈s.primeFactors := Finset.mem_sort _
  have noTwo : ¬ 2∣s := by
    intro h
    have h₂ := Nat.mod_eq_zero_of_dvd h
    have h' := Nat.odd_iff.mp ho
    omega
  have hdata : ∀ x∈L, x.Prime ∧ 3 ≤ x ∧ x%2=1 ∧ 0 < s.factorization x := by
    intro x hx
    have hm := (hmem x).mp hx
    have hp := Nat.prime_of_mem_primeFactors hm
    have hd := Nat.dvd_of_mem_primeFactors hm
    have hne : x≠2 := fun h => noTwo (h ▸ hd)
    have hp₂ := hp.two_le
    exact ⟨hp,by omega,Nat.odd_iff.mp (hp.odd_of_ne_two hne),hp.factorization_pos_of_dvd hs.ne' hd⟩
  have hvalid : ∀ z∈support, z.1.Prime ∧ 0 < z.2 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact ⟨(hdata x hx).1,(hdata x hx).2.2.2⟩
  have hafter : ∀ z∈support, 3 ≤ z.1 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact (hdata x hx).2.1
  have horder : support.Pairwise (fun x y => x.1+2 ≤ y.1) := by
    apply List.pairwise_map.mpr
    have hlt : L.Pairwise (·<·) := (Finset.sortedLT_sort s.primeFactors).pairwise
    have hodd : ∀ x∈L, x%2=1 := fun x hx => (hdata x hx).2.2.1
    have hboth : L.Pairwise (fun x y => x < y ∧ x%2=1 ∧ y%2=1) :=
      hlt.and (List.pairwise_of_forall_mem_list fun x hx y hy => ⟨hodd x hx,hodd y hy⟩)
    apply hboth.imp
    rintro a b ⟨hab,ha,hb⟩
    dsimp
    omega
  have hsupport : support=[(p,s.factorization p),(q,s.factorization q),
      (v,s.factorization v)] := by simp [support,hL]
  have hgap := horder
  rw [hsupport] at hgap
  have hpq := (List.pairwise_cons.mp hgap).1 (q,s.factorization q) (by simp)
  have hqv := (List.pairwise_cons.mp (List.pairwise_cons.mp hgap).2).1 (v,s.factorization v) (by simp)
  dsimp at hpq hqv
  obtain ⟨_,hp₃,_,_⟩ := hdata p (by simp [hL])
  have hrange := remainder_range hf
  have hpos : 0 < r := by change 5 ≤ r ∧ r ≤ 61 at hrange; omega
  have hrMax : r ≤ 61 := hrange.2
  have hexact : squareActualStats support=(Nat.totient m,sigma 1 m) := square_actual_factorization hs noTwo
  have eq : (squareActualStats support).2=k*(squareActualStats support).1+r := by
    rw [hexact]
    simpa only [k,r,mul_comm] using (Nat.div_add_mod (sigma 1 m) (Nat.totient m)).symm
  have hq₅ : 5 ≤ q := by omega
  have hv₇ : 7 ≤ v := by omega
  have hk := three_support_quotient hp₃ hq₅ hv₇
    (by simpa only [hsupport] using hvalid) hpos hrMax (by simpa only [hsupport] using eq)
  exact check_square_support_sound 40 List.Forall₂.nil hvalid horder hafter (by decide)
    (by simp [support,hsize]) hpos hrMax hf (three_support_checked k hk.1 hk.2) eq


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem square_support_k2 : checkSquareSupport 2 40 [] 4 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem square_support_k3 : checkSquareSupport 3 40 [] 4 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem square_support_k4 : checkSquareSupport 4 40 [] 4 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem square_support_k5 : checkSquareSupport 5 40 [] 4 3 0=true := by decide +kernel

private theorem square_support_four_checked (k : ℕ) (h₁ : 2 ≤ k) (h₂ : k ≤ 5) :
    checkSquareSupport k 40 [] 4 3 0=true := by
  have h : k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact square_support_k2
  · exact square_support_k3
  · exact square_support_k4
  · exact square_support_k5


private theorem two_support_list {α : Type} (L : List α) (h : L.length=2) :
    ∃ p q : α, L=[p,q] := by
  rcases L with _ | ⟨p,_ | ⟨q,_ | ⟨v,vs⟩⟩⟩
  · simp at h
  · simp at h
  · exact ⟨p,q,rfl⟩
  · simp at h

private theorem two_power_ratio_bounds {a : ℕ} (ha : 0 < a) :
    (3:ℚ)≤quotientRatio (2^a) ∧ quotientRatio (2^a)≤4 := by
  have h := prime_power_ratio_mono Nat.prime_two (e:=1) (by decide) ha
  have hbase : quotientRatio (2^(1:ℕ))=3 := by decide +kernel
  rw [hbase] at h
  refine ⟨h,?_⟩
  have ht := prime_power_ratio_limit Nat.prime_two ha
  norm_num at ht
  exact ht

private theorem even_two_support_case
    {a s : ℕ} (ha : 0 < a) (hs : 0 < s) (noTwo : ¬2∣s) (hcard : s.primeFactors.card=2)
    {slot : SquareSlot} (hslot : admittedSquare slot (2,a))
    (certified : ∀ k : ℕ, k = sigma 1 (2^a*s^2)/Nat.totient (2^a*s^2) → 3≤k → k≤14 →
      checkSquareSupport k 50 [slot] 2 3 0=true) :
    sigma 1 (2^a*s^2)%Nat.totient (2^a*s^2)∉forbidden := by
  intro hf
  let m := 2^a*s^2
  let k := sigma 1 m/Nat.totient m
  let r := sigma 1 m%Nat.totient m
  let L := s.primeFactors.sort (·≤·)
  let support := L.map fun q => (q,s.factorization q)
  have hsize : L.length=2 := by simp [L,hcard]
  obtain ⟨p,q,hL⟩ := two_support_list L hsize
  have hmem (x : ℕ) : x∈L ↔ x∈s.primeFactors := Finset.mem_sort _
  have hdata : ∀ x∈L, x.Prime ∧ 3 ≤ x ∧ x%2=1 ∧ 0 < s.factorization x := by
    intro x hx
    have hm := (hmem x).mp hx
    have hp := Nat.prime_of_mem_primeFactors hm
    have hd := Nat.dvd_of_mem_primeFactors hm
    have hne : x≠2 := fun h => noTwo (h ▸ hd)
    have hp₂ := hp.two_le
    exact ⟨hp,by omega,Nat.odd_iff.mp (hp.odd_of_ne_two hne),hp.factorization_pos_of_dvd hs.ne' hd⟩
  obtain ⟨hp,hp₃,hpo,he⟩ := hdata p (by simp [hL])
  obtain ⟨hq,hq₃,hqo,hf'⟩ := hdata q (by simp [hL])
  have hlt : L.Pairwise (·<·) := (Finset.sortedLT_sort s.primeFactors).pairwise
  rw [hL] at hlt
  have hpq := (List.pairwise_cons.mp hlt).1 q (by simp)
  have hgap : p+2 ≤ q := by omega
  have hq₅ : 5 ≤ q := by omega
  have hsupport : support=[(p,s.factorization p),(q,s.factorization q)] := by simp [support,hL]
  have hvalid : ∀ z∈support, z.1.Prime ∧ 0 < z.2 := by
    intro z hz
    rw [hsupport] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨hp,he⟩
    · exact ⟨hq,hf'⟩
  have hafter : ∀ z∈support, 3 ≤ z.1 := by
    intro z hz
    rw [hsupport] at hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl
    · exact hp₃
    · exact hq₃
  have horder : support.Pairwise (fun x y => x.1+2 ≤ y.1) := by simp [hsupport,hgap]
  have hm : 0 < m := Nat.mul_pos (pow_pos (by decide) _) (pow_pos hs _)
  have hc : (2^a).Coprime (s^2) := (Nat.prime_two.coprime_iff_not_dvd.mpr noTwo).pow _ _
  have htail := square_actual_factorization hs noTwo
  have hx : slotStats 2 a=(Nat.totient (2^a),sigma 1 (2^a)) := by
    simpa [exponentFor] using slotStats_prime Nat.prime_two ha
  have hexact : squareActualStats ([(2,a)]++support)=(Nat.totient m,sigma 1 m) := by
    change productStats (slotStats 2 a) (squareActualStats support)=_
    rw [hx,htail]
    simp only [m,productStats,Nat.totient_mul hc,isMultiplicative_sigma.map_mul_of_coprime hc]
  have hk := quotient_remainder_ratio hm
  change (k:ℚ)≤quotientRatio m ∧ quotientRatio m<(k:ℚ)+1 ∧ _ at hk
  have hpBound := quotientRatio_upper hp he (u:=3) (by decide) hp₃
  have hqBound := quotientRatio_upper hq hf' (u:=5) (by decide) hq₅
  have haBound := two_power_ratio_bounds ha
  have hratio : quotientRatio m =
      quotientRatio (2^a)* (quotientRatio (p^(2*s.factorization p)) *
        quotientRatio (q^(2*s.factorization q))) := by
    have hh : quotientRatio m=squareRatio (squareActualStats ([(2,a)]++support)) := by
      rw [hexact]
      rfl
    rw [hh,hsupport]
    simp only [List.singleton_append,squareActualStats,squareRatio_product,slotRatio hp he (by omega),
      slotRatio hq hf' (by omega),hx,show squareRatio (1,1)=1 by norm_num [squareRatio],mul_one]
    rfl
  have htailBound := (squareSuffix_bounds (q:=3) (by decide) hvalid hafter).2.2
  have htlo : (1:ℚ)≤quotientRatio (s^2) := by
    rw [htail] at htailBound
    exact htailBound
  have hlo : (3:ℚ)≤quotientRatio m := by
    rw [show quotientRatio m=quotientRatio (2^a)*quotientRatio (s^2) from quotientRatio_mul hc]
    simpa only [mul_one] using
      mul_le_mul haBound.1 htlo (by norm_num) (by unfold quotientRatio; positivity)
  have hhi : quotientRatio m < 15 := by
    rw [hratio]
    norm_num at hpBound hqBound
    calc
      _ ≤ (4:ℚ)*((9/4:ℚ)*(25/16:ℚ)) :=
        mul_le_mul haBound.2 (mul_le_mul hpBound hqBound (by unfold quotientRatio; positivity) (by norm_num))
          (by unfold quotientRatio; positivity) (by norm_num)
      _ < _ := by norm_num
  have hk₃ : 3 ≤ k := by
    have hi : (3:ℚ)<(k:ℚ)+1 := hlo.trans_lt hk.2.1
    have hi' : 3 < k+1 := by exact_mod_cast hi
    omega
  have hk₁₄ : k ≤ 14 := by
    have hi : (k:ℚ)<15 := hk.1.trans_lt hhi
    have hi' : k < 15 := by exact_mod_cast hi
    omega
  have hrange := remainder_range hf
  have hr : 0 < r := by change 5 ≤ r ∧ r ≤ 61 at hrange; omega
  have heq : (squareActualStats ([(2,a)]++support)).2=k*(squareActualStats ([(2,a)]++support)).1+r := by
    rw [hexact]
    simpa only [k,r,mul_comm] using (Nat.div_add_mod (sigma 1 m) (Nat.totient m)).symm
  exact check_square_support_sound 50 (.cons hslot .nil) hvalid horder hafter (by decide)
    (by simp [support,hsize]) hr hrange.2 hf (certified k rfl hk₃ hk₁₄) heq


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_two_quotient_3 : checkSquareSupport 3 50 [⟨2,1,false⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_two_quotient_5 : checkSquareSupport 5 50 [⟨2,1,false⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_two_quotient_6 : checkSquareSupport 6 50 [⟨2,1,false⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_two_quotient_7 : checkSquareSupport 7 50 [⟨2,1,false⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_two_quotient_8 : checkSquareSupport 8 50 [⟨2,1,false⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_two_quotient_10 : checkSquareSupport 10 50 [⟨2,1,false⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_two_quotient_11 : checkSquareSupport 11 50 [⟨2,1,false⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_two_quotient_12 : checkSquareSupport 12 50 [⟨2,1,false⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_two_quotient_13 : checkSquareSupport 13 50 [⟨2,1,false⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_two_quotient_14 : checkSquareSupport 14 50 [⟨2,1,false⟩] 2 3 0=true := by decide +kernel

private theorem even_two_support_checked (k : ℕ) (h₁ : 3 ≤ k) (h₂ : k ≤ 14)
    (h₄ : k≠4) (h₉ : k≠9) : checkSquareSupport k 50 [⟨2,1,false⟩] 2 3 0=true := by
  have hc : k=3 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact even_two_quotient_3
  · exact even_two_quotient_5
  · exact even_two_quotient_6
  · exact even_two_quotient_7
  · exact even_two_quotient_8
  · exact even_two_quotient_10
  · exact even_two_quotient_11
  · exact even_two_quotient_12
  · exact even_two_quotient_13
  · exact even_two_quotient_14


set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_boundary_9_1 : checkSquareSupport 9 50 [⟨2,1,true⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_boundary_9_2 : checkSquareSupport 9 50 [⟨2,2,true⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_boundary_9_3 : checkSquareSupport 9 50 [⟨2,3,true⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_boundary_9_4 : checkSquareSupport 9 50 [⟨2,4,true⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_boundary_9_5 : checkSquareSupport 9 50 [⟨2,5,true⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_boundary_9_6 : checkSquareSupport 9 50 [⟨2,6,true⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_boundary_9_7 : checkSquareSupport 9 50 [⟨2,7,true⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_boundary_9_8 : checkSquareSupport 9 50 [⟨2,8,true⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_boundary_9_9 : checkSquareSupport 9 50 [⟨2,9,true⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_boundary_9_10 : checkSquareSupport 9 50 [⟨2,10,true⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_boundary_4_1 : checkSquareSupport 4 50 [⟨2,1,true⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_boundary_4_2 : checkSquareSupport 4 50 [⟨2,2,true⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_boundary_4_3 : checkSquareSupport 4 50 [⟨2,3,true⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_boundary_4_4 : checkSquareSupport 4 50 [⟨2,4,true⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_boundary_4_5 : checkSquareSupport 4 50 [⟨2,5,true⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_boundary_4_6 : checkSquareSupport 4 50 [⟨2,6,true⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_boundary_4_7 : checkSquareSupport 4 50 [⟨2,7,true⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_boundary_4_8 : checkSquareSupport 4 50 [⟨2,8,true⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_boundary_4_9 : checkSquareSupport 4 50 [⟨2,9,true⟩] 2 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem even_boundary_4_10 : checkSquareSupport 4 50 [⟨2,10,true⟩] 2 3 0=true := by decide +kernel

private theorem even_boundary_checked (k a : ℕ) (hk : k=4 ∨ k=9) (ha : 0<a) (hlim : a≤10) :
    checkSquareSupport k 50 [⟨2,a,true⟩] 2 3 0=true := by
  have h : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  rcases hk with rfl | rfl
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact even_boundary_4_1
    · exact even_boundary_4_2
    · exact even_boundary_4_3
    · exact even_boundary_4_4
    · exact even_boundary_4_5
    · exact even_boundary_4_6
    · exact even_boundary_4_7
    · exact even_boundary_4_8
    · exact even_boundary_4_9
    · exact even_boundary_4_10
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact even_boundary_9_1
    · exact even_boundary_9_2
    · exact even_boundary_9_3
    · exact even_boundary_9_4
    · exact even_boundary_9_5
    · exact even_boundary_9_6
    · exact even_boundary_9_7
    · exact even_boundary_9_8
    · exact even_boundary_9_9
    · exact even_boundary_9_10

private theorem two_power_ratio_formula {a : ℕ} (ha : 0 < a) :
    quotientRatio (2^a)=4-1/(2:ℚ)^(a-1) := by
  rw [prime_power_ratio_formula Nat.prime_two ha]
  norm_num

private theorem quotient_nine_first_prime {a p q e f : ℕ}
    (ha : 0 < a) (hp : p.Prime) (hq : q.Prime) (hp₃ : 3 ≤ p) (hpq : p+2 ≤ q)
    (he : 0 < e) (hf : 0 < f)
    (hr : (9:ℚ) ≤ quotientRatio (2^a)*(quotientRatio (p^(2*e))*quotientRatio (q^(2*f)))) :
    p=3 := by
  by_contra h
  have hp₄ : p≠4 := fun ha => (by decide : ¬ (4:ℕ).Prime) (ha ▸ hp)
  have hp₅ : 5 ≤ p := by omega
  have hq₇ : 7 ≤ q := by omega
  have h₂ := prime_power_ratio_limit Nat.prime_two ha
  have hₚ := quotientRatio_upper hp he (u:=5) (by decide) hp₅
  have h_q := quotientRatio_upper hq hf (u:=7) (by decide) hq₇
  norm_num at h₂ hₚ h_q
  have htop : quotientRatio (2^a)*(quotientRatio (p^(2*e))*quotientRatio (q^(2*f))) ≤ 
      4*((25/16:ℚ)*(49/36:ℚ)) :=
    mul_le_mul h₂ (mul_le_mul hₚ h_q (by unfold quotientRatio; positivity) (by norm_num))
      (by unfold quotientRatio; positivity) (by norm_num)
  linarith only [hr,htop]

private theorem quotient_four_first_prime_upper {a p q e f : ℕ}
    (ha : 0 < a) (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) (he : 0 < e) (hf : 0 < f)
    (hr : (4:ℚ)<quotientRatio (2^a)*(quotientRatio (p^(2*e))*quotientRatio (q^(2*f)))) :
    p < 16*2^(a-1) := by
  by_contra! hn
  let A : ℚ := (2:ℚ)^(a-1)
  let x : ℚ := 1/(p:ℚ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hp₁ : (1:ℚ)<p := by exact_mod_cast hp.one_lt
  have hp₀ : (0:ℚ)<p := by linarith
  have hx : 0 < x := by dsimp [x]; positivity
  have hx₁ : x < 1 := (div_lt_one hp₀).mpr hp₁
  have hbase : (16:ℚ)*A ≤ p := by
    change (16:ℚ)*(2:ℚ)^(a-1) ≤ p
    exact_mod_cast hn
  have hsmall : 16*x ≤ 1/A := by
    change 16*(1/(p:ℚ)) ≤ 1/A
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ hp₀ hA]
    simpa using hbase
  have hBern : 1-4*x ≤ (1-x)^4 := by
    have ident : (1-x)^4-(1-4*x)=x^2*((x-2)^2+2) := by ring
    rw [← sub_nonneg,ident]
    positivity
  have htwo := two_power_ratio_formula ha
  change quotientRatio (2^a)=4-1/A at htwo
  have hb : (4:ℚ)-1/A ≤ 4*(1-x)^4 := by linarith only [hsmall,hBern]
  have hRat : (((p:ℚ)/((p:ℚ)-1))^2)^2 = 1/(1-x)^4 := by
    rw [← pow_mul]
    norm_num
    have heq : (p:ℚ)/((p:ℚ)-1)=1/(1-x) := by
      dsimp [x]
      field_simp
    rw [heq,div_pow,one_pow,one_div]
  have hₚ := quotientRatio_upper hp he hp.one_lt le_rfl
  have h_q := quotientRatio_upper hq hf hp.one_lt hpq
  have hprod := mul_le_mul hₚ h_q (by unfold quotientRatio; positivity) (by positivity)
  rw [← pow_two] at hprod
  have hQ : 0 ≤ quotientRatio (2^a) := by unfold quotientRatio; positivity
  have htop := mul_le_mul_of_nonneg_left hprod hQ
  rw [htwo,hRat,mul_one_div] at htop
  rw [htwo] at hr
  have hbound := (div_le_iff₀ (pow_pos (sub_pos.mpr hx₁) _)).mpr hb
  exact hr.not_ge (htop.trans hbound)

private theorem quotient_four_first_prime_lower {a p q e f r : ℕ}
    (ha : 5 ≤ a) (hp : p.Prime) (hq : q.Prime) (hp₃ : 3 ≤ p) (hpq : p+2 ≤ q) (he : 0 < e) (hf : 0 < f)
    (hrMax : r ≤ 61)
    (heq : (squareActualStats [(2,a),(p,e),(q,f)]).2=
      4*(squareActualStats [(2,a),(p,e),(q,f)]).1+r)
    (hr : quotientRatio (2^a)*(quotientRatio (p^(2*e))*quotientRatio (q^(2*f)))<5) :
    8*2^(a-1)-2 < p := by
  by_contra! hsmall
  let A : ℚ := (2:ℚ)^(a-1)
  have hA : 0 < A := by dsimp [A]; positivity
  have hpQ : (0:ℚ)<p := by exact_mod_cast hp.pos
  have hQ2pos : 0 < quotientRatio (2^a) := by
    have h := (two_power_ratio_bounds (by omega : 0 < a)).1
    linarith
  have ht := two_power_ratio_formula (by omega : 0 < a)
  change quotientRatio (2^a)=4-1/A at ht
  have hsmallQ : (p:ℚ) ≤ 8*A-2 := by
    have hs : (2:ℕ) ≤ 8*2^(a-1) := (by decide : 2 ≤ 8*1).trans
      (Nat.mul_le_mul_left 8 (Nat.one_le_pow _ _ (by decide)))
    have hh : (p:ℚ) ≤ ((8*2^(a-1)-2:ℕ):ℚ) := by exact_mod_cast hsmall
    simpa [A,Nat.cast_sub hs] using hh
  have h₀ : (4:ℚ) ≤ (4-1/A)*(1+2/(p:ℚ)) := by
    field_simp [hA.ne',hpQ.ne']
    nlinarith only [hsmallQ]
  have h₁ : (4:ℚ)<quotientRatio (2^a)*quotientRatio (p^(2*e)) := by
    rw [← ht] at h₀
    exact h₀.trans_lt (mul_lt_mul_of_pos_left (quotientRatio_strong_lower hp he) hQ2pos)
  have hqNonneg : (1:ℚ) ≤ quotientRatio (q^(2*f)) := by
    have h := quotientRatio_strong_lower hq hf
    have hh : 0 ≤ (2:ℚ)/q := by positivity
    linarith only [h,hh]
  by_cases hq₁₁ : 11 ≤ q
  · let X := productStats (slotStats 2 a) (slotStats p e)
    let Y := slotStats q f
    have hx₂ : slotStats 2 a=(Nat.totient (2^a),sigma 1 (2^a)) := by
      simpa [exponentFor] using slotStats_prime Nat.prime_two (by omega : 0 < a)
    have hxp := slotStats_value hp he (by omega : p≠2)
    have hyq := slotStats_value hq hf (by omega : q≠2)
    have hXpos : (0:ℚ)<X.1 := by
      dsimp [X,productStats]
      rw [hx₂,hxp]
      exact_mod_cast Nat.mul_pos (Nat.totient_pos.mpr (pow_pos (by decide : 0<(2:ℕ)) a))
        (Nat.totient_pos.mpr (pow_pos hp.pos (2*e)))
    have hYpos : (0:ℚ)<Y.1 := by
      rw [show Y=slotStats q f by rfl,hyq]
      exact_mod_cast (Nat.totient_pos.mpr (pow_pos hq.pos _))
    have hgt : 4*X.1 < X.2 := by
      have hh : (4:ℚ)<squareRatio X := by
        dsimp [X]
        rw [squareRatio_product,slotRatio hp he (by omega),hx₂]
        exact h₁
      exact_mod_cast (lt_div_iff₀ hXpos).mp hh
    have hYmono : Y.1 ≤ Y.2 := by
      have hh : (1:ℚ) ≤ squareRatio Y := by
        rw [show Y=slotStats q f by rfl,slotRatio hq hf (by omega)]
        exact hqNonneg
      have hh' := (le_div_iff₀ hYpos).mp hh
      rw [one_mul] at hh'
      exact_mod_cast hh'
    have hYsize : 110 ≤ Y.1 := by
      rw [show Y=slotStats q f by rfl,hyq]
      exact phi_square_lower hq hf (q:=11) (by decide) hq₁₁
    have hR : X.2*Y.2 = 4*(X.1*Y.1)+r := by
      simpa [X,Y,squareActualStats,productStats,mul_assoc] using heq
    have hmul := Nat.mul_le_mul (show 4*X.1+1 ≤ X.2 by omega) hYmono
    rw [Nat.add_mul,one_mul,mul_assoc] at hmul
    omega
  · have hp₈ : p≠8 := fun hp' => (by decide : ¬ (8:ℕ).Prime) (hp' ▸ hp)
    have hp₇ : p ≤ 7 := by omega
    have hmin : (63/16:ℚ) ≤ quotientRatio (2^a) := by
      have h := prime_power_ratio_mono Nat.prime_two (e:=5) (by decide) ha
      have hcert : quotientRatio (2^(5:ℕ))=63/16 := by decide +kernel
      rwa [hcert] at h
    have hp₇q : (p:ℚ) ≤ 7 := by exact_mod_cast hp₇
    have hpLower : (9/7:ℚ)<quotientRatio (p^(2*e)) := by
      have h : (2/7:ℚ) ≤ 2/(p:ℚ) := div_le_div_of_nonneg_left (by norm_num) hpQ hp₇q
      have h' := quotientRatio_strong_lower hp he
      linarith only [h,h']
    have hL₁ := mul_le_mul hmin hpLower.le (by norm_num) hQ2pos.le
    have hL₂ := mul_le_mul_of_nonneg_left hqNonneg (show 0 ≤ quotientRatio (p^(2*e)) by unfold quotientRatio; positivity)
    rw [mul_one] at hL₂
    have hL₃ := hL₁.trans (mul_le_mul_of_nonneg_left hL₂ hQ2pos.le)
    linarith only [hL₃,hr]

private theorem quotient_nine_second_prime_upper {a q e f : ℕ}
    (ha : 0 < a) (hq : q.Prime) (he : 0 < e) (hf : 0 < f)
    (hr : (9:ℚ)<quotientRatio (2^a)*(quotientRatio (3^(2*e))*quotientRatio (q^(2*f)))) :
    q < 8*2^(a-1) := by
  by_contra! h
  let A : ℚ := (2:ℚ)^(a-1)
  let X : ℚ := quotientRatio (2^a)*quotientRatio (3^(2*e))
  have hA : 0 < A := by dsimp [A]; positivity
  have hq₀ : (0:ℚ)<q := by exact_mod_cast hq.pos
  have hq₁ : (1:ℚ)<q := by exact_mod_cast hq.one_lt
  have hb : (8:ℚ)*A ≤ q := by
    change (8:ℚ)*(2:ℚ)^(a-1) ≤ q
    exact_mod_cast h
  have hsmall : (2:ℚ)/q ≤ 1/(4*A) := by
    rw [div_le_div_iff₀ hq₀ (by positivity : (0:ℚ)<4*A)]
    linarith only [hb]
  have hQ2 := two_power_ratio_formula ha
  change quotientRatio (2^a)=4-1/A at hQ2
  have hQ3 := quotientRatio_upper (by decide : (3:ℕ).Prime) he (by decide : 1<(3:ℕ)) le_rfl
  norm_num at hQ3
  have hXq : X ≤ 9*(1-2/(q:ℚ)) := by
    calc
      X ≤ quotientRatio (2^a)*(9/4:ℚ) := by
        exact mul_le_mul_of_nonneg_left hQ3 (by unfold quotientRatio; positivity)
      _ = 9*(1-1/(4*A)) := by
        rw [hQ2]
        field_simp <;> ring
      _ ≤ _ := by linarith only [hsmall]
  have hmul := mul_le_mul_of_nonneg_right hXq (sq_nonneg (q:ℚ))
  have heq : (1-2/(q:ℚ))*(q:ℚ)^2=(q:ℚ)^2-2*q := by
    field_simp <;> ring
  have hmid : X*(q:ℚ)^2 ≤ 9*((q:ℚ)^2-2*q) := by
    simpa only [mul_assoc,heq] using hmul
  have hnum : X*(q:ℚ)^2 ≤ 9*((q:ℚ)-1)^2 := by
    exact hmid.trans (mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (1:ℚ)]) (by norm_num))
  have hcap : X*((q:ℚ)/((q:ℚ)-1))^2 ≤ 9 := by
    rw [div_pow,← mul_div_assoc]
    exact (div_le_iff₀ (pow_pos (sub_pos.mpr hq₁) _)).mpr hnum
  have hX : 0 ≤ X := by dsimp [X]; unfold quotientRatio; positivity
  rw [←mul_assoc] at hr
  exact hr.not_ge ((mul_le_mul_of_nonneg_left (quotientRatio_upper hq hf hq.one_lt le_rfl) hX).trans hcap)


private theorem two_odd_prime_support {s : ℕ} (hs : 0 < s) (noTwo : ¬2∣s)
    (hcard : s.primeFactors.card=2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p+2 ≤ q ∧ s.minFac=p ∧ s.primeFactors.sup id=q ∧
      0 < s.factorization p ∧ 0 < s.factorization q ∧
      (s.primeFactors.sort (· ≤ ·)).map (fun q => (q,s.factorization q))=
        [(p,s.factorization p),(q,s.factorization q)] := by
  let L := s.primeFactors.sort (· ≤ ·)
  have hsize : L.length=2 := by simp [L,hcard]
  obtain ⟨p,q,hL⟩ := two_support_list L hsize
  have hmem (x : ℕ) : x∈L ↔ x∈s.primeFactors := Finset.mem_sort _
  have hdata : ∀ x∈L, x.Prime ∧ 3 ≤ x ∧ x%2=1 ∧ 0 < s.factorization x := by
    intro x hx
    have hm := (hmem x).mp hx
    have hp := Nat.prime_of_mem_primeFactors hm
    have hd := Nat.dvd_of_mem_primeFactors hm
    have hne : x≠2 := fun h => noTwo (h ▸ hd)
    have hp₂ := hp.two_le
    exact ⟨hp,by omega,Nat.odd_iff.mp (hp.odd_of_ne_two hne),hp.factorization_pos_of_dvd hs.ne' hd⟩
  obtain ⟨hp,hp₃,hpo,he⟩ := hdata p (by simp [hL])
  obtain ⟨hq,hq₃,hqo,hf⟩ := hdata q (by simp [hL])
  have hlt : L.Pairwise (·<·) := (Finset.sortedLT_sort s.primeFactors).pairwise
  rw [hL] at hlt
  have hpq := (List.pairwise_cons.mp hlt).1 q (by simp)
  have hgap : p+2 ≤ q := by omega
  have hnotOne : s≠1 := by intro h; subst s; simp at hcard
  have hminP : s.minFac.Prime := Nat.minFac_prime hnotOne
  have hminD : s.minFac∣s := Nat.minFac_dvd s
  have hminL : s.minFac∈L := (hmem _).mpr (Nat.mem_primeFactors.mpr ⟨hminP,hminD,hs.ne'⟩)
  rw [hL] at hminL
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hminL
  have hpD : p∣s := Nat.dvd_of_mem_primeFactors ((hmem p).mp (by simp [hL]))
  have hle := Nat.minFac_le_of_dvd hp.two_le hpD
  have hmin : s.minFac=p := by omega
  have hset : s.primeFactors = {p,q} := by
    have h : L.toFinset=s.primeFactors := Finset.sort_toFinset _ _
    rw [hL] at h
    simpa using h.symm
  have hmax : s.primeFactors.sup id=q := by
    simp [hset,sup_eq_right.mpr hpq.le]
  refine ⟨p,q,hp,hq,hp₃,hgap,hmin,hmax,he,hf,?_⟩
  change L.map (fun q => (q,s.factorization q))=_
  simp [hL]

private theorem even_square_actual_factorization {a s : ℕ}
    (ha : 0 < a) (hs : 0 < s) (noTwo : ¬2∣s) :
    squareActualStats ([(2,a)]++(s.primeFactors.sort (· ≤ ·)).map (fun q => (q,s.factorization q))) =
      (Nat.totient (2^a*s^2),sigma 1 (2^a*s^2)) := by
  have hc : (2^a).Coprime (s^2) := (Nat.prime_two.coprime_iff_not_dvd.mpr noTwo).pow _ _
  have htail := square_actual_factorization hs noTwo
  have hx : slotStats 2 a=(Nat.totient (2^a),sigma 1 (2^a)) := by
    simpa [exponentFor] using slotStats_prime Nat.prime_two ha
  change productStats (slotStats 2 a)
    (squareActualStats ((s.primeFactors.sort (· ≤ ·)).map (fun q => (q,s.factorization q))))=_
  rw [hx,htail]
  simp only [productStats,Nat.totient_mul hc,isMultiplicative_sigma.map_mul_of_coprime hc]

private theorem even_quotient_window {a s : ℕ} (ha : 5 ≤ a) (hs : 0 < s)
    (noTwo : ¬2∣s) (hcard : s.primeFactors.card=2) :
    let m := 2^a*s^2
    let k := sigma 1 m/Nat.totient m
    (k=4 ∨ k=9) → sigma 1 m%Nat.totient m∈forbidden →
    (k=4 ∧ 8*2^(a-1)-2 < s.minFac ∧ s.minFac < 16*2^(a-1)) ∨ (k=9 ∧ s.minFac=3 ∧ s.primeFactors.sup id < 8*2^(a-1)) := by
  let m := 2^a*s^2
  let k := sigma 1 m/Nat.totient m
  let r := sigma 1 m%Nat.totient m
  change (k=4 ∨ k=9) → r∈forbidden → _
  intro hk hf
  obtain ⟨p,q,hp,hq,hp₃,hpq,hmin,hmax,he,hf',hL⟩ := two_odd_prime_support hs noTwo hcard
  have hapos : 0 < a := by omega
  have hstats := even_square_actual_factorization hapos hs noTwo
  rw [hL,List.singleton_append] at hstats
  change squareActualStats [(2,a),(p,s.factorization p),(q,s.factorization q)]=
    (Nat.totient m,sigma 1 m) at hstats
  have hx : slotStats 2 a=(Nat.totient (2^a),sigma 1 (2^a)) := by
    simpa [exponentFor] using slotStats_prime Nat.prime_two hapos
  have hratio : quotientRatio m =
      quotientRatio (2^a)* (quotientRatio (p^(2*s.factorization p)) *
        quotientRatio (q^(2*s.factorization q))) := by
    have hh : quotientRatio m=squareRatio (squareActualStats [(2,a),(p,s.factorization p),(q,s.factorization q)]) := by
      rw [hstats]
      rfl
    rw [hh]
    simp only [squareActualStats,squareRatio_product,slotRatio hp he (by omega),
      slotRatio hq hf' (by omega),hx,show squareRatio (1,1)=1 by norm_num [squareRatio],mul_one]
    rfl
  have hEq : (squareActualStats [(2,a),(p,s.factorization p),(q,s.factorization q)]).2 =
      k*(squareActualStats [(2,a),(p,s.factorization p),(q,s.factorization q)]).1+r := by
    rw [hstats]
    simpa only [k,r,mul_comm] using (Nat.div_add_mod (sigma 1 m) (Nat.totient m)).symm
  have hm : 0 < m := Nat.mul_pos (pow_pos (by decide) _) (pow_pos hs _)
  have hR := quotient_remainder_ratio hm
  change (k:ℚ) ≤ quotientRatio m ∧ quotientRatio m<(k:ℚ)+1 ∧ _ at hR
  have hrange := remainder_range hf
  have hr : (0:ℚ)<r := by exact_mod_cast (show 0 < r from (by decide : 0 < 5).trans_le hrange.1)
  have hphi : (0:ℚ)<Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr hm
  have hlt : (k:ℚ)<quotientRatio m := by
    have h := hR.2.2
    change (r:ℚ)=(quotientRatio m-(k:ℚ))*(Nat.totient m:ℚ) at h
    have hz : 0 < (quotientRatio m-(k:ℚ))*(Nat.totient m:ℚ) := by rwa [←h]
    exact sub_pos.mp (pos_of_mul_pos_left hz hphi.le)
  rcases hk with hk | hk
  · have hlt₅ : quotientRatio m < 5 := by
      have ht := hR.2.1
      rw [hk] at ht
      norm_num at ht
      exact ht
    rw [hk] at hlt
    rw [hratio] at hlt₅ hlt
    rw [hk] at hEq
    exact Or.inl ⟨hk,hmin ▸ quotient_four_first_prime_lower ha hp hq hp₃ hpq he hf' hrange.2 hEq hlt₅,
      hmin ▸ quotient_four_first_prime_upper hapos hp hq (by omega) he hf' hlt⟩
  · have hr : (9:ℚ) ≤ quotientRatio m := by simpa [hk] using hR.1
    rw [hratio] at hr
    have hpEq := quotient_nine_first_prime hapos hp hq hp₃ hpq he hf' hr
    have h₃e : 0 < s.factorization 3 := hpEq ▸ he
    rw [hk,hratio,hpEq] at hlt
    refine Or.inr ⟨hk,hmin.trans hpEq,?_⟩
    rw [hmax]
    exact quotient_nine_second_prime_upper hapos hq h₃e hf' hlt


private theorem square_support_bound_product {xs : List (ℕ×ℕ)} {lower : List ℕ}
    (h : List.Forall₂ (fun (z : ℕ×ℕ) b => z.1.Prime ∧ 0 < z.2 ∧ 3 ≤ b ∧ b ≤ z.1) xs lower) :
    squareRatio (squareActualStats xs) ≤ (lower.map fun b : ℕ => ((b:ℚ)/((b:ℚ)-1))^2).prod := by
  induction h with
  | nil => norm_num [squareActualStats,squareRatio]
  | @cons z b zs bs hz hs ih =>
    obtain ⟨hp,he,hb,hle⟩ := hz
    simp only [squareActualStats,squareRatio_product,slotRatio hp he (by omega),List.map_cons,List.prod_cons]
    exact mul_le_mul (quotientRatio_upper hp he (by omega) hle) ih
      (by unfold squareRatio; positivity) (by positivity)

private theorem square_support_ratio_gap {z : ℕ×ℕ} {xs : List (ℕ×ℕ)} {k r : ℕ}
    (prime : z.1.Prime) (hthree : 3 ≤ z.1) (exp : 0 < z.2)
    (valid : ∀ z∈xs, z.1.Prime ∧ 0 < z.2) (after : ∀ x∈xs, 3 ≤ x.1)
    (hsize : 3 ≤ xs.length) (hrMax : r ≤ 61)
    (heq : (squareActualStats (z::xs)).2 = k*(squareActualStats (z::xs)).1+r) :
    2 ≤ k := by
  have hphi : 216 ≤ (squareActualStats xs).1 := by
    have hlo := (squareSuffix_bounds (q:=3) (by decide) valid after).1
    exact (pow_le_pow_right₀ (by decide : 1 ≤ (6:ℕ)) hsize).trans hlo
  let X := slotStats z.1 z.2
  let Y := squareActualStats xs
  let M := squareActualStats (z::xs)
  have hYpos : (0:ℚ)<Y.1 := by
    exact_mod_cast (show 0 < Y.1 from (by decide : 0 < 216).trans_le hphi)
  have hY : Y.1 ≤ Y.2 := by
    have hh := (le_div_iff₀ hYpos).mp (squareSuffix_bounds (q:=3) (by decide) valid after).2.2
    rw [one_mul] at hh
    exact_mod_cast hh
  have hX : X.1+1 ≤ X.2 := by
    dsimp [X]
    rw [slotStats_value prime exp (by omega)]
    exact sigma_pos_sub_phi prime exp
  have hmul := Nat.mul_le_mul hX hY
  rw [Nat.add_mul,one_mul] at hmul
  have hgap : M.1+216 ≤ M.2 := (Nat.add_le_add_left hphi _).trans hmul
  change M.2=k*M.1+r at heq
  by_contra! hn
  have hh := Nat.mul_le_mul_right M.1 (by omega : k ≤ 1)
  omega

private theorem five_support_list {α : Type} (L : List α) (h : L.length=5) :
    ∃ p q v t w : α, L=[p,q,v,t,w] := by
  rcases L with _ | ⟨p,_ | ⟨q,_ | ⟨v,_ | ⟨t,_ | ⟨w,_ | ⟨z,zs⟩⟩⟩⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · simp at h
  · exact ⟨p,q,v,t,w,rfl⟩
  · simp at h

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem odd_five_quotient_six_checked : checkSquareSupport 6 50 [] 5 3 0=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem odd_five_no_three_quotient_three_checked : checkSquareSupport 3 50 [] 5 5 0=true := by decide +kernel

private theorem odd_five_quotient_constraints {s : ℕ} (hs : 0 < s) (ho : Odd s)
    (hcard : s.primeFactors.card=5) (hf : sigma 1 (s^2)%Nat.totient (s^2)∈forbidden) :
    let k := sigma 1 (s^2)/Nat.totient (s^2)
    k ≤ 5 ∧ (3∣s ∨ k=2) := by
  let m := s^2
  let k := sigma 1 m/Nat.totient m
  let r := sigma 1 m%Nat.totient m
  let L := s.primeFactors.sort (· ≤ ·)
  let support := L.map fun q => (q,s.factorization q)
  have hLen : L.length=5 := by simp [L,hcard]
  obtain ⟨p,q,v,t,w,hL⟩ := five_support_list L hLen
  have hsup : support=[(p,s.factorization p),(q,s.factorization q),(v,s.factorization v),
      (t,s.factorization t),(w,s.factorization w)] := by simp [support,hL]
  have hmem (x : ℕ) : x∈L ↔ x∈s.primeFactors := Finset.mem_sort _
  have noTwo : ¬2∣s := by
    intro h
    have h₂ := Nat.mod_eq_zero_of_dvd h
    have h' := Nat.odd_iff.mp ho
    omega
  have hdata : ∀ x∈L, x.Prime ∧ 3 ≤ x ∧ x%2=1 ∧ 0 < s.factorization x := by
    intro x hx
    have hm := (hmem x).mp hx
    have hp := Nat.prime_of_mem_primeFactors hm
    have hd := Nat.dvd_of_mem_primeFactors hm
    have hne : x≠2 := fun h => noTwo (h ▸ hd)
    have hp₂ := hp.two_le
    exact ⟨hp,by omega,Nat.odd_iff.mp (hp.odd_of_ne_two hne),hp.factorization_pos_of_dvd hs.ne' hd⟩
  obtain ⟨hp,hp₃,hpo,hpe⟩ := hdata p (by simp [hL])
  obtain ⟨hq,_,hqo,hqe⟩ := hdata q (by simp [hL])
  obtain ⟨hv,_,hvo,hve⟩ := hdata v (by simp [hL])
  obtain ⟨ht,_,hto,hte⟩ := hdata t (by simp [hL])
  obtain ⟨hw,_,hwo,hwe⟩ := hdata w (by simp [hL])
  have horder : support.Pairwise (fun x y => x.1+2 ≤ y.1) := by
    apply List.pairwise_map.mpr
    have hlt : L.Pairwise (·<·) := (Finset.sortedLT_sort s.primeFactors).pairwise
    have hodd : ∀ x∈L, x%2=1 := fun x hx => (hdata x hx).2.2.1
    have hboth : L.Pairwise (fun x y => x < y ∧ x%2=1 ∧ y%2=1) :=
      hlt.and (List.pairwise_of_forall_mem_list fun x hx y hy => ⟨hodd x hx,hodd y hy⟩)
    apply hboth.imp
    rintro a b ⟨hab,ha,hb⟩
    dsimp
    omega
  have hpos := horder
  rw [hsup] at hpos
  obtain ⟨h₁,hpos⟩ := List.pairwise_cons.mp hpos
  obtain ⟨h₂,hpos⟩ := List.pairwise_cons.mp hpos
  obtain ⟨h₃,hpos⟩ := List.pairwise_cons.mp hpos
  obtain ⟨h₄,_⟩ := List.pairwise_cons.mp hpos
  have hpq : p+2 ≤ q := h₁ (q,s.factorization q) (by simp)
  have hqv : q+2 ≤ v := h₂ (v,s.factorization v) (by simp)
  have hvt : v+2 ≤ t := h₃ (t,s.factorization t) (by simp)
  have htw : t+2 ≤ w := h₄ (w,s.factorization w) (by simp)
  have hq₅ : 5 ≤ q := by omega
  have hv₇ : 7 ≤ v := by omega
  have ht9 : t≠9 := fun h => (by decide : ¬ (9:ℕ).Prime) (h ▸ ht)
  have ht₁₁ : 11 ≤ t := by omega
  have hw₁₃ : 13 ≤ w := by omega
  have hvalid : ∀ z∈support, z.1.Prime ∧ 0 < z.2 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact ⟨(hdata x hx).1,(hdata x hx).2.2.2⟩
  have hafter : ∀ z∈support, 3 ≤ z.1 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact (hdata x hx).2.1
  have hStats : squareActualStats support=(Nat.totient m,sigma 1 m) := square_actual_factorization hs noTwo
  have eq : (squareActualStats support).2=k*(squareActualStats support).1+r := by
    rw [hStats]
    simpa only [k,r,mul_comm] using (Nat.div_add_mod (sigma 1 m) (Nat.totient m)).symm
  have hrange := remainder_range hf
  have hr : 0 < r := by change 5 ≤ r ∧ r ≤ 61 at hrange; omega
  have hsize : support.length=5 := by simp [support,hLen]
  have hk₂ : 2 ≤ k := by
    rw [hsup] at eq hvalid hafter
    exact square_support_ratio_gap hp hp₃ hpe
      (fun z hz => hvalid z (List.mem_cons_of_mem _ hz)) (fun z hz => hafter z (List.mem_cons_of_mem _ hz))
      (by simp) hrange.2 eq
  have hR := (quotient_remainder_ratio (pow_pos hs 2 : 0 < m)).1
  change (k:ℚ) ≤ quotientRatio m at hR
  have hratio : squareRatio (squareActualStats support) = quotientRatio m := by rw [hStats]; rfl
  have hi : (k:ℚ) ≤ squareRatio (squareActualStats support) := by rwa [hratio]
  have hbound (B : List ℕ)
      (hB : List.Forall₂ (fun (z : ℕ×ℕ) b => z.1.Prime ∧ 0 < z.2 ∧ 3 ≤ b ∧ b ≤ z.1) support B) :
      (k:ℚ) ≤ (B.map fun b : ℕ => ((b:ℚ)/((b:ℚ)-1))^2).prod :=
    hi.trans (square_support_bound_product hB)
  have h₇ : (k:ℚ)<7 := by
    refine (hbound [3,5,7,11,13] ?_).trans_lt (by norm_num)
    rw [hsup]
    refine .cons ⟨hp,hpe,by decide,hp₃⟩ (.cons ⟨hq,hqe,by decide,hq₅⟩
      (.cons ⟨hv,hve,by decide,hv₇⟩ (.cons ⟨ht,hte,by decide,ht₁₁⟩
      (.cons ⟨hw,hwe,by decide,hw₁₃⟩ .nil))))
  have hk₇ : k < 7 := by exact_mod_cast h₇
  have hk₅ : k ≤ 5 := by
    by_contra! hk
    have hk₆ : k=6 := by omega
    have hc : checkSquareSupport k 50 [] 5 3 0=true := by
      simpa only [hk₆] using odd_five_quotient_six_checked
    exact check_square_support_sound 50 List.Forall₂.nil hvalid horder hafter
      (by decide) hsize hr hrange.2 hf hc eq
  refine ⟨hk₅,?_⟩
  by_cases h₃ : 3∣s
  · exact Or.inl h₃
  right
  have hafter₅ : ∀ z∈support, 5 ≤ z.1 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    have hxdata := hdata x hx
    have hdiv := Nat.dvd_of_mem_primeFactors ((hmem x).mp hx)
    have hx₃ : x≠3 := fun h => h₃ (h ▸ hdiv)
    omega
  have hp₅ : 5 ≤ p := hafter₅ (p,s.factorization p) (by simp [hsup])
  have hq₇ : 7 ≤ q := by omega
  have hv9 : v≠9 := fun h => (by decide : ¬ (9:ℕ).Prime) (h ▸ hv)
  have hv₁₁ : 11 ≤ v := by omega
  have ht₁₃ : 13 ≤ t := by omega
  have hw15 : w≠15 := fun h => (by decide : ¬ (15:ℕ).Prime) (h ▸ hw)
  have hw₁₇ : 17 ≤ w := by omega
  have h₄ : (k:ℚ)<4 := by
    refine (hbound [5,7,11,13,17] ?_).trans_lt (by norm_num)
    rw [hsup]
    refine .cons ⟨hp,hpe,by decide,hp₅⟩ (.cons ⟨hq,hqe,by decide,hq₇⟩
      (.cons ⟨hv,hve,by decide,hv₁₁⟩ (.cons ⟨ht,hte,by decide,ht₁₃⟩
      (.cons ⟨hw,hwe,by decide,hw₁₇⟩ .nil))))
  have hk₄ : k < 4 := by exact_mod_cast h₄
  change k=2
  by_contra hk
  have hk₃ : k=3 := by omega
  have hc : checkSquareSupport k 50 [] 5 5 0=true := by
    simpa only [hk₃] using odd_five_no_three_quotient_three_checked
  exact check_square_support_sound 50 List.Forall₂.nil hvalid horder hafter₅
    (by decide) hsize hr hrange.2 hf hc eq


end SigmaTotientRemainder

namespace OMA.R_oeis_a072808_R1_H2_R1

open ArithmeticFunction SigmaTotientRemainder

/-- Odd squares with at least five distinct prime divisors. -/
def H1 : Prop := ∀ s : ℕ, 0 < s → Odd s → 5 ≤ (ordCompl[2] s).primeFactors.card →
    ((ordCompl[2] s).primeFactors.card = 5 →
      let k := sigma 1 (s^2) / Nat.totient (s^2)
      k ≤ 5 ∧ (3 ∣ s ∨ k = 2)) →
    sigma 1 (s^2) % Nat.totient (s^2) ∉ ({5, 21, 25, 29, 37, 41, 45, 49, 53, 55, 57, 61} : Finset ℕ)

/-- The even case with at least three distinct odd prime factors. -/
def H2 : Prop := ∀ s : ℕ, 0 < s → 3 ≤ (ordCompl[2] s).primeFactors.card →
    ∀ m : ℕ, ((Even s ∧ m = s^2) ∨ m = 2*s^2) →
    sigma 1 m % Nat.totient m ∉ forbidden

/-- The even case with exactly two odd prime factors and a limiting quotient. -/
def H3 : Prop := ∀ a t : ℕ, 10 < a → 0 < t → ¬ 2 ∣ t → t.primeFactors.card = 2 →
    let m := 2^a*t^2
    let k := sigma 1 m / Nat.totient m
    ((k = 4 ∧ 8*2^(a-1)-2 < t.minFac ∧ t.minFac < 16*2^(a-1)) ∨
      (k = 9 ∧ t.minFac = 3 ∧ t.primeFactors.sup id < 8*2^(a-1))) →
    sigma 1 m % Nat.totient m ∉ forbidden

theorem main : H1 → H2 → H3 → OMA.R_oeis_a072808_R1.H2 := by
  intro hodd heven boundary s hs m hm
  let b := s.factorization 2
  let t := ordCompl[2] s
  change sigma 1 m % Nat.totient m ∉ forbidden
  have ht : 0 < t := Nat.ordCompl_pos 2 hs.ne'
  have hno : ¬ 2 ∣ t := Nat.not_dvd_ordCompl Nat.prime_two hs.ne'
  have heq : 2^b*t=s := Nat.mul_div_cancel' (Nat.ordProj_dvd s 2)
  have hsquare : s^2=2^(2*b)*t^2 := by
    nth_rw 1 [← heq]
    rw [mul_pow,←pow_mul,Nat.mul_comm b 2]
  have evenCase (hcard : 2 ≤ t.primeFactors.card)
      (hmE : (Even s ∧ m=s^2) ∨ m=2*s^2) :
      sigma 1 m % Nat.totient m ∉ forbidden := by
    by_cases hlarge : 3 ≤ t.primeFactors.card
    · exact heven s hs hlarge m hmE
    have htwo : t.primeFactors.card=2 := by omega
    obtain ⟨a,ha,hma⟩ : ∃ a : ℕ, 0 < a ∧ m=2^a*t^2 := by
      rcases hmE with ⟨hE,hEsub⟩ | htwice
      · have hpos : 0 < b := Nat.prime_two.factorization_pos_of_dvd hs.ne' (even_iff_two_dvd.mp hE)
        exact ⟨2*b,by omega,hEsub.trans hsquare⟩
      · refine ⟨2*b+1,by omega,?_⟩
        rw [htwice,hsquare,pow_succ]
        ring
    rw [hma]
    let k := sigma 1 (2^a*t^2)/Nat.totient (2^a*t^2)
    by_cases hk : k=4 ∨ k=9
    · by_cases hsmall : a≤10
      · have hslot : admittedSquare ⟨2,a,true⟩ (2,a) := ⟨rfl,Nat.prime_two,ha,le_rfl,by simp⟩
        exact even_two_support_case ha ht hno htwo hslot
          (fun k' h _ _ => even_boundary_checked k' a (h.symm ▸ hk) ha hsmall)
      · intro hf
        exact boundary a t (by omega) ht hno htwo (even_quotient_window (by omega) ht hno htwo hk hf) hf
    · have hslot : admittedSquare ⟨2,1,false⟩ (2,a) := ⟨rfl,Nat.prime_two,Nat.one_pos,ha,by simp⟩
      exact even_two_support_case ha ht hno htwo hslot (fun k' h h₁ h₂ =>
        even_two_support_checked k' h₁ h₂ (fun h₄ => hk (Or.inl (h.symm.trans h₄)))
          (fun h₉ => hk (Or.inr (h.symm.trans h₉))))
  by_cases hlarge : 2 ≤ t.primeFactors.card
  · rcases hm with h | h
    · rcases Nat.even_or_odd s with hE | hO
      · exact evenCase hlarge (Or.inl ⟨hE,h⟩)
      · rw [h]
        have hn : ¬ 2 ∣ s := by
          intro hd
          have h₀ := Nat.mod_eq_zero_of_dvd hd
          have h₁ := Nat.odd_iff.mp hO
          omega
        have hf : s.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hn
        have hts : t=s := by simp [t,hf]
        by_cases hcards : 5 ≤ t.primeFactors.card
        · intro bad
          exact hodd s hs hO hcards (fun hcard =>
            odd_five_quotient_constraints hs hO (hts ▸ (show t.primeFactors.card = 5 from hcard)) bad) bad
        by_cases hfour : t.primeFactors.card=4
        · rw [hts] at hfour
          exact odd_square_four_support square_support_four_checked hs hO hfour
        · by_cases hthree : t.primeFactors.card=3
          · rw [hts] at hthree
            exact odd_square_three_support hs hO hthree
          · have htwo : t.primeFactors.card=2 := by omega
            rw [hts] at htwo
            exact odd_square_two_support hs hO htwo
    · exact evenCase hlarge (Or.inr h)
  obtain ⟨a,ha⟩ : ∃ a : ℕ, m=2^a*t^2 := by
    rcases hm with h₁ | h₂
    · exact ⟨2*b,h₁.trans hsquare⟩
    · refine ⟨2*b+1,?_⟩
      rw [h₂,hsquare,pow_succ]
      ring
  by_cases ht₁ : t=1
  · rw [ha,ht₁,one_pow,mul_one]
    exact two_power_remainder a
  have hcard : t.primeFactors.card=1 := by
    have hp := (Nat.nonempty_primeFactors.mpr (by omega : 1<t)).card_pos
    omega
  obtain ⟨p,hpSet⟩ := Finset.card_eq_one.mp hcard
  have hpMem : p∈t.primeFactors := by rw [hpSet]; simp
  have hprime := Nat.prime_of_mem_primeFactors hpMem
  have hd := Nat.dvd_of_mem_primeFactors hpMem
  have hp₃ : 3 ≤ p := by
    have hp₂ := hprime.two_le
    by_contra! hsmall
    have hpTwo : p=2 := by omega
    exact hno (hpTwo ▸ hd)
  have hep := hprime.factorization_pos_of_dvd ht.ne' hd
  have htPow := Nat.prod_primeFactors_pow_factorization ht.ne'
  rw [hpSet,Finset.prod_singleton] at htPow
  have hmPow : m=2^a*p^(2*t.factorization p) := by
    rw [ha]
    conv_lhs => rw [htPow]
    rw [← pow_mul,Nat.mul_comm (t.factorization p) 2]
  rw [hmPow]
  exact prime_power_remainder hprime hp₃ hep

end OMA.R_oeis_a072808_R1_H2_R1
