import OMAReductions.R_oeis_a234451_R1_H2_R1_H4_R1
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

-- Credit: @shayan621993
-- Acknowledgments: @ordinarybob (lead on the proof desk).
-- The Pocklington, cubic bound and totient table soundness proofs are adapted
-- from @jiyongparkphysics's earlier band, https://github.com/lefttosolve2/open-math-agents/pull/250014.
-- Factor candidates come from FactorDB. Each prime and arithmetic check is
-- certified independently in Lean. OEIS A057732 identifies candidate exponents.

namespace TotientCertificate

private lemma twoPow_eq_shiftLeft (k : ℕ) : 2 ^ k = 1 <<< k := by
  rw [Nat.shiftLeft_eq, one_mul]

private def modPow (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | d + 1, e =>
    ((modPow b m d (e/2))^2 * (if e%2=0 then 1 else b)) % m

private lemma modPow_spec (b m : ℕ) : ∀ d e, e < 2^d →
    modPow b m d e = b^e % m := by
  intro d
  induction d with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    simp [this,modPow]
  | succ d ih =>
    intro e he
    have hsmall : e/2 < 2^d := by rw [pow_succ] at he; omega
    rw [modPow,ih _ hsmall]
    by_cases h : e%2=0
    · rw [if_pos h,mul_one,← Nat.pow_mod,← pow_mul, Nat.div_mul_cancel (by omega : 2 ∣ e)]
    · rw [if_neg h,Nat.mul_mod,← Nat.pow_mod,← Nat.mul_mod,← pow_mul,← pow_succ]
      congr 2
      omega

private lemma cubicPrime {n F S P t : ℕ} (hn : 2 ≤ n) (hF : 1 < F)
    (hs : S < F) (hP : P + 1 < F) (ht : 0 < t)
    (hnval : n = (F * P + S) * F + 1)
    (hforbid : ∀ a b : Fin t, (a.val + b.val) % t = S % t →
      (a.val * b.val) % t = P % t → False)
    (hall : ∀ p, p.Prime → p ∣ n → F ∣ p - 1) : n.Prime := by
  have residue (x : ℕ) : x ∣ n → x ≡ 1 [MOD F] := by
    induction x using Nat.recOnMul with
    | zero => intro h; simp at h; omega
    | one => intro _; rfl
    | prime p hp =>
      intro h
      rcases hall p hp h with ⟨k, hk⟩
      have hpe : p = F*k + 1 := by have := hp.one_lt; omega
      rw [hpe]
      simp [Nat.ModEq]
    | mul x y hx hy =>
      intro h
      exact one_mul (1 : ℕ) ▸ (hx (dvd_trans (dvd_mul_right x y) h)).mul
        (hy (dvd_trans (dvd_mul_left y x) h))
  by_contra hnot
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ n := Nat.minFac_dvd n
  obtain ⟨q, hpq⟩ := hpd
  have hp1 := hp.one_lt
  have hq1 : 1 < q := by
    by_contra! hq
    interval_cases q <;> simp_all
  have hq : q ∣ n := ⟨p, by rwa [mul_comm]⟩
  obtain ⟨a, ha⟩ := hall p hp ⟨q,hpq⟩
  have hpr : p = F*a+1 := by omega
  have hqrmod : q % F = 1 := by simpa [Nat.ModEq, Nat.mod_eq_of_lt hF] using residue q hq
  let b := q / F
  have hqr : q = F*b+1 := by dsimp [b]; have := Nat.div_add_mod q F; omega
  have ha0 : a ≠ 0 := by rintro rfl; simp_all
  have hb0 : b ≠ 0 := by intro h; simp [h] at hqr; omega
  have hx : F*(a*b)+(a+b) = F*P+S := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < F)
    nlinarith only [hnval,hpq,hpr,hqr,show n = (F*a+1)*(F*b+1) by rw [← hpr,← hqr,hpq]]
  have hprod : a*b ≤ P := by
    by_contra! he
    have := Nat.mul_le_mul_left F he
    nlinarith
  have hab : a+b ≤ a*b+1 := by
    obtain ⟨a',rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha0
    obtain ⟨b',hbb⟩ := Nat.exists_eq_succ_of_ne_zero hb0
    rw [hbb]
    nlinarith
  have hsum : a+b = S := by
    have h := congrArg (· % F) hx
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (show a+b < F by omega),Nat.mod_eq_of_lt hs] using h
  have hPR : a*b = P := by
    rw [hsum] at hx
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < F) (by omega)
  apply hforbid ⟨a%t,Nat.mod_lt _ ht⟩ ⟨b%t,Nat.mod_lt _ ht⟩
  · dsimp; rw [← Nat.add_mod, hsum]
  · dsimp; rw [← Nat.mul_mod, hPR]

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249019 (Pocklington order argument).
private lemma pocklington_step {n q k a r u v p : ℕ}
    (hn : 2 ≤ n) (hq : q.Prime) (hk : 1 ≤ k) (hqk : q ^ k ∣ n - 1)
    (ht1 : a ^ (n - 1) % n = 1)
    (ht2 : a ^ ((n - 1) / q) % n = r)
    (h2a : 0 < r)
    (h2b : u * (r - 1) = v * n + 1)
    (hp : p.Prime) (hpn : p ∣ n) : q ^ k ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn_pos : 0 < n := by omega
  have hpow1 : (a : ZMod p) ^ (n - 1) = 1 := by
    have hmodn : a ^ (n - 1) ≡ 1 [MOD n] := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < n)]
      exact ht1
    have hmodp : a ^ (n - 1) ≡ 1 [MOD p] := hmodn.of_dvd hpn
    have hcast := (ZMod.natCast_eq_natCast_iff (a ^ (n - 1)) 1 p).mpr hmodp
    simpa using hcast
  have hpow2 : (a : ZMod p) ^ ((n - 1) / q) ≠ 1 := by
    intro heq
    have hr_lt : r < n := by rw [← ht2]; exact Nat.mod_lt _ hn_pos
    have hr_mod : a ^ ((n - 1) / q) ≡ r [MOD n] := by
      rw [Nat.ModEq, ht2, Nat.mod_eq_of_lt hr_lt]
    have h1p : a ^ ((n - 1) / q) ≡ 1 [MOD p] :=
      (ZMod.natCast_eq_natCast_iff (a ^ ((n - 1) / q)) 1 p).mp (by simpa using heq)
    have hr_p : r ≡ 1 [MOD p] := (hr_mod.of_dvd hpn).symm.trans h1p
    rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hr_p
    have hpdvd : p ∣ r - 1 := ⟨r / p, by have hdm := Nat.div_add_mod r p; omega⟩
    have hp_lhs : p ∣ u * (r - 1) := dvd_mul_of_dvd_right hpdvd u
    rw [h2b] at hp_lhs
    have hp1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpn v)).mp hp_lhs
    exact hp.not_dvd_one hp1
  have ha_ne0 : (a : ZMod p) ≠ 0 := by
    intro h0
    have hn1_ne : n - 1 ≠ 0 := by omega
    rw [h0, zero_pow hn1_ne] at hpow1
    exact zero_ne_one hpow1
  have hdvd_n1 : orderOf (a : ZMod p) ∣ n - 1 := orderOf_dvd_of_pow_eq_one hpow1
  have hndvd_q : ¬ orderOf (a : ZMod p) ∣ (n - 1) / q := by
    intro hd
    exact hpow2 (orderOf_dvd_iff_pow_eq_one.mp hd)
  have hdvd_p1 : orderOf (a : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha_ne0)
  have hd_ne0 : orderOf (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hdvd_p1
    have := hp.two_le
    omega
  have hn1_ne0 : n - 1 ≠ 0 := by omega
  have hqn1 : q ∣ n - 1 := dvd_trans (dvd_pow_self q (by omega)) hqk
  have hdiv_ne0 : (n - 1) / q ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨hq.ne_zero, Nat.le_of_dvd (by omega) hqn1⟩
  have hfac_ge : (n - 1).factorization q ≤ (orderOf (a : ZMod p)).factorization q := by
    by_contra hlt
    have hle_div : (orderOf (a : ZMod p)).factorization ≤ ((n - 1) / q).factorization := by
      intro r
      rw [Nat.factorization_div hqn1, Finsupp.tsub_apply, hq.factorization, Finsupp.single_apply]
      by_cases hrq : q = r
      · subst hrq; simp only [ite_true]; omega
      · simp only [if_neg hrq, Nat.sub_zero]
        exact (Nat.factorization_le_iff_dvd hd_ne0 hn1_ne0).mpr hdvd_n1 r
    exact hndvd_q ((Nat.factorization_le_iff_dvd hd_ne0 hdiv_ne0).mp hle_div)
  have hk_le : k ≤ (n - 1).factorization q := (hq.pow_dvd_iff_le_factorization hn1_ne0).mp hqk
  have hqk_ord : q ^ k ∣ orderOf (a : ZMod p) :=
    (hq.pow_dvd_iff_le_factorization hd_ne0).mpr (le_trans hk_le hfac_ge)
  exact dvd_trans hqk_ord hdvd_p1

private lemma coprime_of_bezout {a b u v : ℕ} (h : u * a = v * b + 1) : Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd1 : Nat.gcd a b ∣ u * a := dvd_mul_of_dvd_right (Nat.gcd_dvd_left a b) u
  have hd2 : Nat.gcd a b ∣ v * b := dvd_mul_of_dvd_right (Nat.gcd_dvd_right a b) v
  rw [h] at hd1
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hd2).mp hd1)

private lemma prime_of_all_dvd_sub_one {n F : ℕ} (hn : 2 ≤ n) (hF : n < F * F)
    (hall : ∀ p, p.Prime → p ∣ n → F ∣ p - 1) : n.Prime := by
  by_contra hnotp
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hpn : n.minFac ∣ n := Nat.minFac_dvd n
  have hF_dvd : F ∣ n.minFac - 1 := hall n.minFac hp hpn
  have hF_lt : F < n.minFac := by
    have hpos : 0 < n.minFac - 1 := by have := hp.two_le; omega
    have hle := Nat.le_of_dvd hpos hF_dvd
    omega
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnotp
  nlinarith


private lemma evalModPow {b n e d r : ℕ} (hd : e < 1 <<< d)
    (h : modPow b n d e = r) : b^e % n = r :=
  (modPow_spec b n d e (by rw [twoPow_eq_shiftLeft]; exact hd)).symm.trans h

private lemma certPrime0 : Nat.Prime 2 := by norm_num

private lemma certPrime1 : Nat.Prime 3 := by norm_num

private lemma certPrime2 : Nat.Prime 17 := by norm_num

private lemma certPrime3 : Nat.Prime 19 := by norm_num

private lemma certPrime4 : Nat.Prime 29 := by norm_num

private lemma certPrime5 : Nat.Prime 31 := by norm_num

private lemma certPrime6 : Nat.Prime 37 := by norm_num

private lemma certPrime9 : Nat.Prime 151 := by norm_num

private lemma certPrime11 : Nat.Prime 179 := by norm_num

private lemma certPrime12 : Nat.Prime 181 := by norm_num

private lemma certPrime13 : Nat.Prime 223 := by norm_num

private lemma certPrime14 : Nat.Prime 293 := by norm_num

private lemma certPrime16 : Nat.Prime 347 := by norm_num

private lemma certPrime18 : Nat.Prime 811 := by norm_num

private lemma certPrime20 : Nat.Prime 881 := by norm_num

private lemma certPrime21 : Nat.Prime 1013 := by norm_num

private lemma certPrime23 : Nat.Prime 2179 := by norm_num

private lemma certPrime24 : Nat.Prime 2281 := by norm_num

private lemma certPrime25 : Nat.Prime 3257 := by norm_num

private lemma certPrime26 : Nat.Prime 6971 := by norm_num

private lemma certPrime28 : Nat.Prime 10559 := by norm_num

private lemma certPrime33 : Nat.Prime 22153 := by norm_num

private lemma certPrime35 : Nat.Prime 29501 := by norm_num

private lemma certPrime36 : Nat.Prime 33751 := by norm_num

private lemma certPrime37 : Nat.Prime 68713 := by norm_num

private lemma certPrime38 : Nat.Prime 78137 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime40 : Nat.Prime 177007 := by
  refine prime_of_all_dvd_sub_one (F := 29501) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (177007 - 1) % 177007 = 1 := evalModPow (d := 18) (by decide +kernel) (by decide +kernel)
  have factor0 : 29501 ^ 1 ∣ p-1 :=
    pocklington_step (n := 177007) (a := 2) (r := 64) (u := 30906) (v := 11)
      (by decide +kernel) certPrime35 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 3) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 29501 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime42 : Nat.Prime 247531 := by
  refine prime_of_all_dvd_sub_one (F := 8251) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (247531 - 1) % 247531 = 1 := evalModPow (d := 18) (by decide +kernel) (by decide +kernel)
  have factor0 : 223 ^ 1 ∣ p-1 :=
    pocklington_step (n := 247531) (a := 2) (r := 13394) (u := 117306) (v := 6347)
      (by decide +kernel) certPrime13 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 11) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 223 ∣ p-1 := factor0
  have fermat3 : 3 ^ (247531 - 1) % 247531 = 1 := evalModPow (d := 18) (by decide +kernel) (by decide +kernel)
  have factor1 : 37 ^ 1 ∣ p-1 :=
    pocklington_step (n := 247531) (a := 3) (r := 208276) (u := 185705) (v := 156254)
      (by decide +kernel) certPrime6 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 13) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 223 37 := coprime_of_bezout (u := 1) (v := 6) (by decide +kernel)
  have product1 : 8251 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime45 : Nat.Prime 335567 := by
  refine prime_of_all_dvd_sub_one (F := 2179) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (335567 - 1) % 335567 = 1 := evalModPow (d := 19) (by decide +kernel) (by decide +kernel)
  have factor0 : 2179 ^ 1 ∣ p-1 :=
    pocklington_step (n := 335567) (a := 2) (r := 100770) (u := 292476) (v := 87829)
      (by decide +kernel) certPrime23 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 8) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 2179 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime49 : Nat.Prime 840943 := by
  refine prime_of_all_dvd_sub_one (F := 14499) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (840943 - 1) % 840943 = 1 := evalModPow (d := 20) (by decide +kernel) (by decide +kernel)
  have factor0 : 179 ^ 1 ∣ p-1 :=
    pocklington_step (n := 840943) (a := 2) (r := 600906) (u := 753215) (v := 538218)
      (by decide +kernel) certPrime11 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 13) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 179 ∣ p-1 := factor0
  have factor1 : 3 ^ 4 ∣ p-1 :=
    pocklington_step (n := 840943) (a := 2) (r := 381368) (u := 153191) (v := 69472)
      (by decide +kernel) certPrime1 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 19) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 179 81 := coprime_of_bezout (u := 62) (v := 137) (by decide +kernel)
  have product1 : 14499 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime52 : Nat.Prime 1770071 := by
  refine prime_of_all_dvd_sub_one (F := 177007) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1770071 - 1) % 1770071 = 1 := evalModPow (d := 21) (by decide +kernel) (by decide +kernel)
  have factor0 : 177007 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1770071) (a := 2) (r := 1024) (u := 1366917) (v := 790)
      (by decide +kernel) certPrime40 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 4) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 177007 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime53 : Nat.Prime 1963127 := by
  refine prime_of_all_dvd_sub_one (F := 5249) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1963127 - 1) % 1963127 = 1 := evalModPow (d := 21) (by decide +kernel) (by decide +kernel)
  have factor0 : 181 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1963127) (a := 2) (r := 1624163) (u := 1228083) (v := 1016035)
      (by decide +kernel) certPrime12 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 181 ∣ p-1 := factor0
  have factor1 : 29 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1963127) (a := 2) (r := 917275) (u := 761836) (v := 355969)
      (by decide +kernel) certPrime4 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 17) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 181 29 := coprime_of_bezout (u := 25) (v := 156) (by decide +kernel)
  have product1 : 5249 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime54 : Nat.Prime 2031563 := by
  refine prime_of_all_dvd_sub_one (F := 78137) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (2031563 - 1) % 2031563 = 1 := evalModPow (d := 21) (by decide +kernel) (by decide +kernel)
  have factor0 : 78137 ^ 1 ∣ p-1 :=
    pocklington_step (n := 2031563) (a := 2) (r := 67285) (u := 636275) (v := 21073)
      (by decide +kernel) certPrime38 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 5) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 78137 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime56 : Nat.Prime 2342257 := by
  refine prime_of_all_dvd_sub_one (F := 6971) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (2342257 - 1) % 2342257 = 1 := evalModPow (d := 22) (by decide +kernel) (by decide +kernel)
  have factor0 : 6971 ^ 1 ∣ p-1 :=
    pocklington_step (n := 2342257) (a := 2) (r := 1838917) (u := 235947) (v := 185243)
      (by decide +kernel) certPrime26 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 9) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 6971 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime57 : Nat.Prime 4051709 := by
  refine prime_of_all_dvd_sub_one (F := 3257) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (4051709 - 1) % 4051709 = 1 := evalModPow (d := 22) (by decide +kernel) (by decide +kernel)
  have factor0 : 3257 ^ 1 ∣ p-1 :=
    pocklington_step (n := 4051709) (a := 2) (r := 2444789) (u := 1842355) (v := 1111671)
      (by decide +kernel) certPrime25 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 11) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 3257 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime59 : Nat.Prime 9658709 := by
  refine prime_of_all_dvd_sub_one (F := 22153) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (9658709 - 1) % 9658709 = 1 := evalModPow (d := 24) (by decide +kernel) (by decide +kernel)
  have factor0 : 22153 ^ 1 ∣ p-1 :=
    pocklington_step (n := 9658709) (a := 2) (r := 2143143) (u := 3454132) (v := 766427)
      (by decide +kernel) certPrime33 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 9) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 22153 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime60 : Nat.Prime 9858517 := by
  refine prime_of_all_dvd_sub_one (F := 821543) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (9858517 - 1) % 9858517 = 1 := evalModPow (d := 24) (by decide +kernel) (by decide +kernel)
  have factor0 : 1013 ^ 1 ∣ p-1 :=
    pocklington_step (n := 9858517) (a := 2) (r := 9603584) (u := 1533957) (v := 1494290)
      (by decide +kernel) certPrime21 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1013 ∣ p-1 := factor0
  have factor1 : 811 ^ 1 ∣ p-1 :=
    pocklington_step (n := 9858517) (a := 2) (r := 6717486) (u := 4141668) (v := 2822087)
      (by decide +kernel) certPrime18 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 1013 811 := coprime_of_bezout (u := 269) (v := 336) (by decide +kernel)
  have product1 : 821543 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime61 : Nat.Prime 15705017 := by
  refine prime_of_all_dvd_sub_one (F := 1963127) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (15705017 - 1) % 15705017 = 1 := evalModPow (d := 24) (by decide +kernel) (by decide +kernel)
  have factor0 : 1963127 ^ 1 ∣ p-1 :=
    pocklington_step (n := 15705017) (a := 2) (r := 256) (u := 12440837) (v := 202)
      (by decide +kernel) certPrime53 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 4) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1963127 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime62 : Nat.Prime 73215361 := by
  refine prime_of_all_dvd_sub_one (F := 28544) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (73215361 - 1) % 73215361 = 1 := evalModPow (d := 27) (by decide +kernel) (by decide +kernel)
  have factor0 : 223 ^ 1 ∣ p-1 :=
    pocklington_step (n := 73215361) (a := 2) (r := 60794668) (u := 65041641) (v := 54007586)
      (by decide +kernel) certPrime13 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 19) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 223 ∣ p-1 := factor0
  have fermat11 : 11 ^ (73215361 - 1) % 73215361 = 1 := evalModPow (d := 27) (by decide +kernel) (by decide +kernel)
  have factor1 : 2 ^ 7 ∣ p-1 :=
    pocklington_step (n := 73215361) (a := 11) (r := 73215360) (u := 36607680) (v := 36607679)
      (by decide +kernel) certPrime0 (by decide +kernel) (by decide +kernel) fermat11 (evalModPow (d := 26) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 223 128 := coprime_of_bezout (u := 31) (v := 54) (by decide +kernel)
  have product1 : 28544 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime63 : Nat.Prime 109227967 := by
  refine prime_of_all_dvd_sub_one (F := 791507) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (109227967 - 1) % 109227967 = 1 := evalModPow (d := 27) (by decide +kernel) (by decide +kernel)
  have factor0 : 2281 ^ 1 ∣ p-1 :=
    pocklington_step (n := 109227967) (a := 2) (r := 42737312) (u := 63013620) (v := 24655157)
      (by decide +kernel) certPrime24 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 16) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 2281 ∣ p-1 := factor0
  have factor1 : 347 ^ 1 ∣ p-1 :=
    pocklington_step (n := 109227967) (a := 2) (r := 54346043) (u := 73708286) (v := 36673333)
      (by decide +kernel) certPrime16 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 19) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 2281 347 := coprime_of_bezout (u := 279) (v := 1834) (by decide +kernel)
  have product1 : 791507 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime65 : Nat.Prime 223259497 := by
  refine prime_of_all_dvd_sub_one (F := 9302479) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (223259497 - 1) % 223259497 = 1 := evalModPow (d := 28) (by decide +kernel) (by decide +kernel)
  have factor0 : 10559 ^ 1 ∣ p-1 :=
    pocklington_step (n := 223259497) (a := 2) (r := 188394336) (u := 117413593) (v := 99077782)
      (by decide +kernel) certPrime28 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 15) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 10559 ∣ p-1 := factor0
  have factor1 : 881 ^ 1 ∣ p-1 :=
    pocklington_step (n := 223259497) (a := 2) (r := 216423263) (u := 181143511) (v := 175596873)
      (by decide +kernel) certPrime20 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 18) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 10559 881 := coprime_of_bezout (u := 271) (v := 3248) (by decide +kernel)
  have product1 : 9302479 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime69 : Nat.Prime 1564303511 := by
  refine prime_of_all_dvd_sub_one (F := 2031563) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1564303511 - 1) % 1564303511 = 1 := evalModPow (d := 31) (by decide +kernel) (by decide +kernel)
  have factor0 : 2031563 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1564303511) (a := 2) (r := 302151372) (u := 950813866) (v := 183653435)
      (by decide +kernel) certPrime54 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 10) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 2031563 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime72 : Nat.Prime 49106713081 := by
  refine prime_of_all_dvd_sub_one (F := 4051709) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (49106713081 - 1) % 49106713081 = 1 := evalModPow (d := 36) (by decide +kernel) (by decide +kernel)
  have factor0 : 4051709 ^ 1 ∣ p-1 :=
    pocklington_step (n := 49106713081) (a := 2) (r := 14774077134) (u := 43224878912) (v := 13004488695)
      (by decide +kernel) certPrime57 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 14) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 4051709 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime73 : Nat.Prime 219256122131 := by
  refine prime_of_all_dvd_sub_one (F := 98321131) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (219256122131 - 1) % 219256122131 = 1 := evalModPow (d := 38) (by decide +kernel) (by decide +kernel)
  have factor0 : 335567 ^ 1 ∣ p-1 :=
    pocklington_step (n := 219256122131) (a := 3) (r := 208399723861) (u := 134624397269) (v := 127958512369)
      (by decide +kernel) certPrime45 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 20) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 335567 ∣ p-1 := factor0
  have factor1 : 293 ^ 1 ∣ p-1 :=
    pocklington_step (n := 219256122131) (a := 3) (r := 198591088661) (u := 161694753801) (v := 146454917089)
      (by decide +kernel) certPrime14 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 30) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 335567 293 := coprime_of_bezout (u := 268) (v := 306935) (by decide +kernel)
  have product1 : 98321131 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime74 : Nat.Prime 1091227530649 := by
  refine prime_of_all_dvd_sub_one (F := 1770071) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1091227530649 - 1) % 1091227530649 = 1 := evalModPow (d := 40) (by decide +kernel) (by decide +kernel)
  have factor0 : 1770071 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1091227530649) (a := 2) (r := 232621136507) (u := 431676625652) (v := 92022153439)
      (by decide +kernel) certPrime52 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 20) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1770071 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime77 : Nat.Prime 10276957080911 := by
  refine prime_of_all_dvd_sub_one (F := 79053516007) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (10276957080911 - 1) % 10276957080911 = 1 := evalModPow (d := 44) (by decide +kernel) (by decide +kernel)
  have factor0 : 2342257 ^ 1 ∣ p-1 :=
    pocklington_step (n := 10276957080911) (a := 2) (r := 3719467033736) (u := 1427250087195) (v := 516554618884)
      (by decide +kernel) certPrime56 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 23) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 2342257 ∣ p-1 := factor0
  have factor1 : 33751 ^ 1 ∣ p-1 :=
    pocklington_step (n := 10276957080911) (a := 2) (r := 6551375806010) (u := 2266373892421) (v := 1444772705508)
      (by decide +kernel) certPrime36 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 29) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 2342257 33751 := coprime_of_bezout (u := 24556) (v := 1704141) (by decide +kernel)
  have product1 : 79053516007 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime78 : Nat.Prime 27620616419603 := by
  refine prime_of_all_dvd_sub_one (F := 57783716359) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (27620616419603 - 1) % 27620616419603 = 1 := evalModPow (d := 45) (by decide +kernel) (by decide +kernel)
  have factor0 : 840943 ^ 1 ∣ p-1 :=
    pocklington_step (n := 27620616419603) (a := 2) (r := 22177257177883) (u := 17970621272562) (v := 14429043999361)
      (by decide +kernel) certPrime49 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 25) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 840943 ∣ p-1 := factor0
  have factor1 : 68713 ^ 1 ∣ p-1 :=
    pocklington_step (n := 27620616419603) (a := 2) (r := 25977053895222) (u := 14503557759704) (v := 13640524739661)
      (by decide +kernel) certPrime37 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 29) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 840943 68713 := coprime_of_bezout (u := 66390) (v := 812513) (by decide +kernel)
  have product1 : 57783716359 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime79 : Nat.Prime 288261499551551 := by
  refine prime_of_all_dvd_sub_one (F := 223259497) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (288261499551551 - 1) % 288261499551551 = 1 := evalModPow (d := 49) (by decide +kernel) (by decide +kernel)
  have factor0 : 223259497 ^ 1 ∣ p-1 :=
    pocklington_step (n := 288261499551551) (a := 2) (r := 72431615721676) (u := 72294500843979) (v := 18165476527624)
      (by decide +kernel) certPrime65 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 21) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 223259497 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime80 : Nat.Prime 3411949750862453 := by
  refine prime_of_all_dvd_sub_one (F := 10276957080911) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (3411949750862453 - 1) % 3411949750862453 = 1 := evalModPow (d := 52) (by decide +kernel) (by decide +kernel)
  have factor0 : 10276957080911 ^ 1 ∣ p-1 :=
    pocklington_step (n := 3411949750862453) (a := 2) (r := 1637665319748601) (u := 476734370060969) (v := 228822638546683)
      (by decide +kernel) certPrime77 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 9) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 10276957080911 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime83 : Nat.Prime 11524858912584067291 := by
  refine prime_of_all_dvd_sub_one (F := 49106713081) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (11524858912584067291 - 1) % 11524858912584067291 = 1 := evalModPow (d := 64) (by decide +kernel) (by decide +kernel)
  have factor0 : 49106713081 ^ 1 ∣ p-1 :=
    pocklington_step (n := 11524858912584067291) (a := 2) (r := 6406128475729991047) (u := 1091425579062017161) (v := 606672284164353455)
      (by decide +kernel) certPrime72 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 28) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 49106713081 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime84 : Nat.Prime 17183116922032061537 := by
  refine prime_of_all_dvd_sub_one (F := 27620616419603) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (17183116922032061537 - 1) % 17183116922032061537 = 1 := evalModPow (d := 64) (by decide +kernel) (by decide +kernel)
  have factor0 : 27620616419603 ^ 1 ∣ p-1 :=
    pocklington_step (n := 17183116922032061537) (a := 2) (r := 16716276838556049359) (u := 16480439161658702868) (v := 16032689802281112439)
      (by decide +kernel) certPrime78 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 20) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 27620616419603 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime87 : Nat.Prime 95793901205214230429 := by
  refine prime_of_all_dvd_sub_one (F := 3411949750862453) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (95793901205214230429 - 1) % 95793901205214230429 = 1 := evalModPow (d := 67) (by decide +kernel) (by decide +kernel)
  have factor0 : 3411949750862453 ^ 1 ∣ p-1 :=
    pocklington_step (n := 95793901205214230429) (a := 2) (r := 24258301651725852655) (u := 86481534559280257983) (v := 21900090989602400389)
      (by decide +kernel) certPrime80 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 15) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 3411949750862453 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime88 : Nat.Prime 137464935376256492297 := by
  refine prime_of_all_dvd_sub_one (F := 17183116922032061537) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (137464935376256492297 - 1) % 137464935376256492297 = 1 := evalModPow (d := 67) (by decide +kernel) (by decide +kernel)
  have factor0 : 17183116922032061537 ^ 1 ∣ p-1 :=
    pocklington_step (n := 137464935376256492297) (a := 2) (r := 256) (u := 52290583260772077462) (v := 97)
      (by decide +kernel) certPrime84 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 4) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 17183116922032061537 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime89 : Nat.Prime 433609232242339480009 := by
  refine prime_of_all_dvd_sub_one (F := 95220546874553) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (433609232242339480009 - 1) % 433609232242339480009 = 1 := evalModPow (d := 69) (by decide +kernel) (by decide +kernel)
  have factor0 : 9858517 ^ 1 ∣ p-1 :=
    pocklington_step (n := 433609232242339480009) (a := 2) (r := 177558716777101748255) (u := 97989857372659032602) (v := 40125883026716726323)
      (by decide +kernel) certPrime60 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 46) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 9858517 ∣ p-1 := factor0
  have factor1 : 9658709 ^ 1 ∣ p-1 :=
    pocklington_step (n := 433609232242339480009) (a := 2) (r := 361972384371385184423) (u := 100261703676729847556) (v := 83697405964640516959)
      (by decide +kernel) certPrime59 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 46) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 9858517 9658709 := coprime_of_bezout (u := 4034404) (v := 4117863) (by decide +kernel)
  have product1 : 95220546874553 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime90 : Nat.Prime 4340301546362831119363 := by
  refine prime_of_all_dvd_sub_one (F := 1715427078610439) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (4340301546362831119363 - 1) % 4340301546362831119363 = 1 := evalModPow (d := 72) (by decide +kernel) (by decide +kernel)
  have factor0 : 109227967 ^ 1 ∣ p-1 :=
    pocklington_step (n := 4340301546362831119363) (a := 3) (r := 359341501279321609189) (u := 4167252119055976632541) (v := 345014422771128571889)
      (by decide +kernel) certPrime63 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 46) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 109227967 ∣ p-1 := factor0
  have factor1 : 15705017 ^ 1 ∣ p-1 :=
    pocklington_step (n := 4340301546362831119363) (a := 3) (r := 898530431684408315914) (u := 1515642159410140573759) (v := 313768660823834238482)
      (by decide +kernel) certPrime61 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 48) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 109227967 15705017 := coprime_of_bezout (u := 5515096) (v := 38357343) (by decide +kernel)
  have product1 : 1715427078610439 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime91 : Nat.Prime 359536923665754964581979 := by
  refine prime_of_all_dvd_sub_one (F := 1091227530649) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (359536923665754964581979 - 1) % 359536923665754964581979 = 1 := evalModPow (d := 79) (by decide +kernel) (by decide +kernel)
  have factor0 : 1091227530649 ^ 1 ∣ p-1 :=
    pocklington_step (n := 359536923665754964581979) (a := 2) (r := 265766100456942419478026) (u := 201100783676781477741333) (v := 148651689322177773613556)
      (by decide +kernel) certPrime74 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 39) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1091227530649 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime92 : Nat.Prime 1276677770900412638227817 := by
  refine prime_of_all_dvd_sub_one (F := 11524858912584067291) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1276677770900412638227817 - 1) % 1276677770900412638227817 = 1 := evalModPow (d := 81) (by decide +kernel) (by decide +kernel)
  have factor0 : 11524858912584067291 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1276677770900412638227817) (a := 2) (r := 423278011871776960172133) (u := 763919676653148694929205) (v := 253274874313370077892027)
      (by decide +kernel) certPrime83 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 17) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 11524858912584067291 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime93 : Nat.Prime 3179222890800833067425989 := by
  refine prime_of_all_dvd_sub_one (F := 433609232242339480009) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (3179222890800833067425989 - 1) % 3179222890800833067425989 = 1 := evalModPow (d := 82) (by decide +kernel) (by decide +kernel)
  have factor0 : 433609232242339480009 ^ 1 ∣ p-1 :=
    pocklington_step (n := 3179222890800833067425989) (a := 2) (r := 696355349596526808422552) (u := 994888649391957260679262) (v := 217913640236290679785149)
      (by decide +kernel) certPrime89 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 13) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 433609232242339480009 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime95 : Nat.Prime 5437119521861678005855981879 := by
  refine prime_of_all_dvd_sub_one (F := 137464935376256492297) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (5437119521861678005855981879 - 1) % 5437119521861678005855981879 = 1 := evalModPow (d := 93) (by decide +kernel) (by decide +kernel)
  have factor0 : 137464935376256492297 ^ 1 ∣ p-1 :=
    pocklington_step (n := 5437119521861678005855981879) (a := 2) (r := 866346988592579437249419113) (u := 536119258134893083963679158) (v := 85424884066668216529917705)
      (by decide +kernel) certPrime88 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 26) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 137464935376256492297 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime97 : Nat.Prime 511804017852681310526505413177 := by
  refine prime_of_all_dvd_sub_one (F := 3179222890800833067425989) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (511804017852681310526505413177 - 1) % 511804017852681310526505413177 = 1 := evalModPow (d := 99) (by decide +kernel) (by decide +kernel)
  have factor0 : 3179222890800833067425989 ^ 1 ∣ p-1 :=
    pocklington_step (n := 511804017852681310526505413177) (a := 2) (r := 242777917707098240527582042755) (u := 336540322856595338203237914503) (v := 159640323165881787343253045493)
      (by decide +kernel) certPrime93 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 18) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 3179222890800833067425989 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime99 : Nat.Prime 25865330291713695951513306330987067 := by
  refine prime_of_all_dvd_sub_one (F := 450928475834616154795561) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (25865330291713695951513306330987067 - 1) % 25865330291713695951513306330987067 = 1 := evalModPow (d := 115) (by decide +kernel) (by decide +kernel)
  have factor0 : 288261499551551 ^ 1 ∣ p-1 :=
    pocklington_step (n := 25865330291713695951513306330987067) (a := 2) (r := 5630490385223044959487431112753695) (u := 23650430206119747185608657323015276) (v := 5148340205986336320871806093853829)
      (by decide +kernel) certPrime79 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 67) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 288261499551551 ∣ p-1 := factor0
  have factor1 : 1564303511 ^ 1 ∣ p-1 :=
    pocklington_step (n := 25865330291713695951513306330987067) (a := 2) (r := 19718805293138608002647360688939696) (u := 6327054569826589256980747142283657) (v := 4823520741254269858501215710743442)
      (by decide +kernel) certPrime69 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 84) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 288261499551551 1564303511 := coprime_of_bezout (u := 1545085331) (v := 284720075942580) (by decide +kernel)
  have product1 : 450928475834616154795561 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime102 : Nat.Prime 103024048370501198337324673288399958339713137079 := by
  refine prime_of_all_dvd_sub_one (F := 25865330291713695951513306330987067) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (103024048370501198337324673288399958339713137079 - 1) % 103024048370501198337324673288399958339713137079 = 1 := evalModPow (d := 157) (by decide +kernel) (by decide +kernel)
  have factor0 : 25865330291713695951513306330987067 ^ 1 ∣ p-1 :=
    pocklington_step (n := 103024048370501198337324673288399958339713137079) (a := 2) (r := 12603631178531504365671384922591406508718746289) (u := 21350125516779325205450074748595893586386353197) (v := 2611905782047379152023524924059764983641379465)
      (by decide +kernel) certPrime99 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 42) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 25865330291713695951513306330987067 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime104 : Nat.Prime 20493495920905043950407650450918171260318303154708405513 := by
  refine prime_of_all_dvd_sub_one (F := 5437119521861678005855981879) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (20493495920905043950407650450918171260318303154708405513 - 1) % 20493495920905043950407650450918171260318303154708405513 = 1 := evalModPow (d := 184) (by decide +kernel) (by decide +kernel)
  have factor0 : 5437119521861678005855981879 ^ 1 ∣ p-1 :=
    pocklington_step (n := 20493495920905043950407650450918171260318303154708405513) (a := 3) (r := 20108234473857587406278122985643141773316312859316962320) (u := 15269242703567776281102827719101844630959696655935075684) (v := 14982193067819950855595045708695048220080546469360024515)
      (by decide +kernel) certPrime95 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 92) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 5437119521861678005855981879 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime109 : Nat.Prime 263795137141972062662153089796643209248594977992548695676123709277694006006523 := by
  refine prime_of_all_dvd_sub_one (F := 103024048370501198337324673288399958339713137079) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (263795137141972062662153089796643209248594977992548695676123709277694006006523 - 1) % 263795137141972062662153089796643209248594977992548695676123709277694006006523 = 1 := evalModPow (d := 258) (by decide +kernel) (by decide +kernel)
  have factor0 : 103024048370501198337324673288399958339713137079 ^ 1 ∣ p-1 :=
    pocklington_step (n := 263795137141972062662153089796643209248594977992548695676123709277694006006523) (a := 2) (r := 218171112078115766551478538521009488412270806732176844886009371671484652161923) (u := 176869336361287595223262215576395073434957684265794516379159456563839958582894) (v := 146279344738992864351078971426191167273159860995261814358385760500280811309729)
      (by decide +kernel) certPrime102 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 102) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 103024048370501198337324673288399958339713137079 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime110 : Nat.Prime 293871382506952011533037035969518970427204683596378965535499016882750133696091 := by
  refine prime_of_all_dvd_sub_one (F := 459012798261987863527145613166447577416774709843) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (293871382506952011533037035969518970427204683596378965535499016882750133696091 - 1) % 293871382506952011533037035969518970427204683596378965535499016882750133696091 = 1 := evalModPow (d := 258) (by decide +kernel) (by decide +kernel)
  have factor0 : 1276677770900412638227817 ^ 1 ∣ p-1 :=
    pocklington_step (n := 293871382506952011533037035969518970427204683596378965535499016882750133696091) (a := 2) (r := 89127770386749693189651014081419317092657466115615272558407227602567248055604) (u := 252190889666131352268101356973004075821280461400298007836396854305537220323668) (v := 76486561964778403346029297976265312477079267260371967494841043445782036748833)
      (by decide +kernel) certPrime92 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 178) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1276677770900412638227817 ∣ p-1 := factor0
  have factor1 : 359536923665754964581979 ^ 1 ∣ p-1 :=
    pocklington_step (n := 293871382506952011533037035969518970427204683596378965535499016882750133696091) (a := 2) (r := 112196440272530255380181203108959096591253801932887616006293942548297852534033) (u := 46356547012249839152910195995034424705912633679834927084666872903731890274619) (v := 17698353319509056935572734647283167525145429426069448214588369132092316482877)
      (by decide +kernel) certPrime91 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 180) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 1276677770900412638227817 359536923665754964581979 := coprime_of_bezout (u := 203483059788558457525525) (v := 722546926580369600183956) (by decide +kernel)
  have product1 : 459012798261987863527145613166447577416774709843 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime111 : Nat.Prime 1582770822851832375972918538779859255491569867955292174056742255666164036039139 := by
  refine prime_of_all_dvd_sub_one (F := 263795137141972062662153089796643209248594977992548695676123709277694006006523) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (1582770822851832375972918538779859255491569867955292174056742255666164036039139 - 1) % 1582770822851832375972918538779859255491569867955292174056742255666164036039139 = 1 := evalModPow (d := 260) (by decide +kernel) (by decide +kernel)
  have factor0 : 263795137141972062662153089796643209248594977992548695676123709277694006006523 ^ 1 ∣ p-1 :=
    pocklington_step (n := 1582770822851832375972918538779859255491569867955292174056742255666164036039139) (a := 2) (r := 64) (u := 728577045439732363543089486105014577924690891598467826153103578005059635637064) (v := 29)
      (by decide +kernel) certPrime109 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 3) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 263795137141972062662153089796643209248594977992548695676123709277694006006523 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime112 : Nat.Prime 6569219371254732517358520700675274065542933944782036355798878299758337821064139 := by
  refine prime_of_all_dvd_sub_one (F := 49027703522611453699234489659729618648820730962933) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (6569219371254732517358520700675274065542933944782036355798878299758337821064139 - 1) % 6569219371254732517358520700675274065542933944782036355798878299758337821064139 = 1 := evalModPow (d := 262) (by decide +kernel) (by decide +kernel)
  have factor0 : 511804017852681310526505413177 ^ 1 ∣ p-1 :=
    pocklington_step (n := 6569219371254732517358520700675274065542933944782036355798878299758337821064139) (a := 2) (r := 4333058935131626866590117711030894899000733202921320804562994190061724700296102) (u := 141192768209099500244848482330965482382014387910348721772378529279343104570729) (v := 93130789411825208945981392506798510690885345804752932667065424073370702731652)
      (by decide +kernel) certPrime97 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 164) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 511804017852681310526505413177 ∣ p-1 := factor0
  have factor1 : 95793901205214230429 ^ 1 ∣ p-1 :=
    pocklington_step (n := 6569219371254732517358520700675274065542933944782036355798878299758337821064139) (a := 2) (r := 4920389543668153839286335830761425773319162593363833952429438091070508362892908) (u := 6499634975880903115580113434460777825511134702888993262162802376784881256758488) (v := 4868270362978582010524195845332795112933897335775485970009266869284191706935285)
      (by decide +kernel) certPrime87 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 196) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 511804017852681310526505413177 95793901205214230429 := coprime_of_bezout (u := 15556610171192913059) (v := 83115266103715579588674991698) (by decide +kernel)
  have product1 : 49027703522611453699234489659729618648820730962933 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime114 : Nat.Prime 4169018347391726478312667431146149278964795032194239586465459101424676070927092127 := by
  refine prime_of_all_dvd_sub_one (F := 1582770822851832375972918538779859255491569867955292174056742255666164036039139) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (4169018347391726478312667431146149278964795032194239586465459101424676070927092127 - 1) % 4169018347391726478312667431146149278964795032194239586465459101424676070927092127 = 1 := evalModPow (d := 272) (by decide +kernel) (by decide +kernel)
  have factor0 : 1582770822851832375972918538779859255491569867955292174056742255666164036039139 ^ 1 ∣ p-1 :=
    pocklington_step (n := 4169018347391726478312667431146149278964795032194239586465459101424676070927092127) (a := 2) (r := 3412812436338047594539080937965619824762051823540516614808543508678529229238573548) (u := 3866828561758746457418010753452480583186798810538840447606033715866428232357471002) (v := 3165435962404372444362321681555980510569899105936544172022369296774492503208761859)
      (by decide +kernel) certPrime111 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 12) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 1582770822851832375972918538779859255491569867955292174056742255666164036039139 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime115 : Nat.Prime 2889240211072989375512673181459500295640951834328894128226139921032517282281006227428433 := by
  refine prime_of_all_dvd_sub_one (F := 293871382506952011533037035969518970427204683596378965535499016882750133696091) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (2889240211072989375512673181459500295640951834328894128226139921032517282281006227428433 - 1) % 2889240211072989375512673181459500295640951834328894128226139921032517282281006227428433 = 1 := evalModPow (d := 291) (by decide +kernel) (by decide +kernel)
  have factor0 : 293871382506952011533037035969518970427204683596378965535499016882750133696091 ^ 1 ∣ p-1 :=
    pocklington_step (n := 2889240211072989375512673181459500295640951834328894128226139921032517282281006227428433) (a := 3) (r := 198668085196032217249862218983938345455646333835723341699277048780004894641045136573954) (u := 2801019207092064737517714812268970945751456419919563470183959147177392915510904381132804) (v := 192601889014838660717582765452320561300328306650443245634011631919538682115488588072467)
      (by decide +kernel) certPrime110 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 34) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 293871382506952011533037035969518970427204683596378965535499016882750133696091 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime116 : Nat.Prime 56377694445208154141927654613855613062927113955212040908548454699046039020893338370875013074480485757794923 := by
  refine prime_of_all_dvd_sub_one (F := 6569219371254732517358520700675274065542933944782036355798878299758337821064139) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (56377694445208154141927654613855613062927113955212040908548454699046039020893338370875013074480485757794923 - 1) % 56377694445208154141927654613855613062927113955212040908548454699046039020893338370875013074480485757794923 = 1 := evalModPow (d := 355) (by decide +kernel) (by decide +kernel)
  have factor0 : 6569219371254732517358520700675274065542933944782036355798878299758337821064139 ^ 1 ∣ p-1 :=
    pocklington_step (n := 56377694445208154141927654613855613062927113955212040908548454699046039020893338370875013074480485757794923) (a := 3) (r := 5465733634504192081504079559566732416310369235433477735619852796780500974361345055556852196144159724770205) (u := 38687452455137935999310954147980999015247977784599059980878813009060808530943905819147639944688173285487200) (v := 3750690981569607856270947896686469048672861561213554597327732015669420328919929116751882433965957941687613)
      (by decide +kernel) certPrime112 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 93) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 6569219371254732517358520700675274065542933944782036355798878299758337821064139 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime118 : Nat.Prime 43766481000954324888777694411649304169704223360449059530193339488437339098752108371594939128395965955177514659691912507861357499166414817 := by
  refine prime_of_all_dvd_sub_one (F := 4169018347391726478312667431146149278964795032194239586465459101424676070927092127) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat3 : 3 ^ (43766481000954324888777694411649304169704223360449059530193339488437339098752108371594939128395965955177514659691912507861357499166414817 - 1) % 43766481000954324888777694411649304169704223360449059530193339488437339098752108371594939128395965955177514659691912507861357499166414817 = 1 := evalModPow (d := 454) (by decide +kernel) (by decide +kernel)
  have factor0 : 4169018347391726478312667431146149278964795032194239586465459101424676070927092127 ^ 1 ∣ p-1 :=
    pocklington_step (n := 43766481000954324888777694411649304169704223360449059530193339488437339098752108371594939128395965955177514659691912507861357499166414817) (a := 3) (r := 1870332782038426811293124355621312769392908975661560220064429311491230633411037659362808709892045107300096879817915124105344431224700168) (u := 6781275061492639730815388289433164805094968192139769534708548495313097840679839276175942304736123136068827994628150468493568643104847187) (v := 289793484910353555318254867574049190441371345669956614356737092575978594566410867951566032841877580897926299929971324052000575023346884)
      (by decide +kernel) certPrime114 (by decide +kernel) (by decide +kernel) fermat3 (evalModPow (d := 183) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 4169018347391726478312667431146149278964795032194239586465459101424676070927092127 ∣ p-1 := factor0
  exact product0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime120 : Nat.Prime 13908976937465711096600078626398891812899776992581064189424841418012806069803436530898321493204542046513744141264739720678439654956272568290463281503027843811211021823392143699745652883624633068305241252378852532749105598230661075510635812896975954309914377965895883760737161220166774910038167424447676066270684312523561526010025345027 := by
  refine prime_of_all_dvd_sub_one (F := 126451876805119252959661548967232013601866431183534308908427174011662073024932261126233275630388431500884665768427172907593022873289431612806891303891687570778305960728323476541491713906981621716831593952842244282430058291761) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (13908976937465711096600078626398891812899776992581064189424841418012806069803436530898321493204542046513744141264739720678439654956272568290463281503027843811211021823392143699745652883624633068305241252378852532749105598230661075510635812896975954309914377965895883760737161220166774910038167424447676066270684312523561526010025345027 - 1) % 13908976937465711096600078626398891812899776992581064189424841418012806069803436530898321493204542046513744141264739720678439654956272568290463281503027843811211021823392143699745652883624633068305241252378852532749105598230661075510635812896975954309914377965895883760737161220166774910038167424447676066270684312523561526010025345027 = 1 := evalModPow (d := 1111) (by decide +kernel) (by decide +kernel)
  have factor0 : 43766481000954324888777694411649304169704223360449059530193339488437339098752108371594939128395965955177514659691912507861357499166414817 ^ 1 ∣ p-1 :=
    pocklington_step (n := 13908976937465711096600078626398891812899776992581064189424841418012806069803436530898321493204542046513744141264739720678439654956272568290463281503027843811211021823392143699745652883624633068305241252378852532749105598230661075510635812896975954309914377965895883760737161220166774910038167424447676066270684312523561526010025345027) (a := 2) (r := 11151576495520225175866499632548209141437907054632446301303425327946656239581216045075592776883434224514527220029767837937505588135455221978326312484856284771981374426513575375625833120423487728038789576782093747126864269335870278898814480780134922840313852403862230365460453346371602760573885692052536377560380217731144678745537721671) (u := 7068177184731031908100198546289291826456079031624178829152442088964652246870977004408745375548763890744972785143759065703354458105194823254627403172643743830103374007036422311433278314054648486897783011829210932332886397008804971405790169357959161547017631998549809261368274637134204271069959998752772337957569247150250894115011399360) (v := 5666938619123237377453006942802281378199906479291381365441033355145014874133339010810454386094559372193491355878304753216447477262285671586841642285092521992377087981173658595131152898935197549972883515837132431233627239348015834510139513714707041986177390319416131158172102594835886091241974401484044912712826902022830800327842087637)
      (by decide +kernel) certPrime118 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 657) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 43766481000954324888777694411649304169704223360449059530193339488437339098752108371594939128395965955177514659691912507861357499166414817 ∣ p-1 := factor0
  have factor1 : 2889240211072989375512673181459500295640951834328894128226139921032517282281006227428433 ^ 1 ∣ p-1 :=
    pocklington_step (n := 13908976937465711096600078626398891812899776992581064189424841418012806069803436530898321493204542046513744141264739720678439654956272568290463281503027843811211021823392143699745652883624633068305241252378852532749105598230661075510635812896975954309914377965895883760737161220166774910038167424447676066270684312523561526010025345027) (a := 2) (r := 7430918623005182418515583027485739340355381694937419033250460074674749466846513029427788630510933488978536458873200777099964256314186141352335102313983482467714794239364801134037995970653246179854382379067630883161019559155418117140365942043254533674086466486981016982783470647104267827156393664716836665227546880402505310865124539698) (u := 1320295827828435410541449555668883820683828669845537772690591792975200283264737736249371157079272136337017513258215050908552188175818279274716365897093224953585425116766434484922810777552364331957108652146111843225608381685920529543223446808766690897501377651109636119903657399877398173709127400792213515317337609259512171031073202200) (v := 705372573338523527098734303233938604427768624610856594196269675670388287175137440423516680498493331115880301874635395846964900355317192346779829844256021441868181885805319109801956974852602897626584979812182881627431874700703754110334298844159159017981457990750394975927384127982334043017860655323713491486014581480554740493360406237)
      (by decide +kernel) certPrime115 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 820) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 43766481000954324888777694411649304169704223360449059530193339488437339098752108371594939128395965955177514659691912507861357499166414817 2889240211072989375512673181459500295640951834328894128226139921032517282281006227428433 := coprime_of_bezout (u := 2660264163979542514006227466875745985522712218641986157647109633295148897633196782936604) (v := 40297930419254076813276201561708055584614541370972611616689380983518492880239453307993341728632117797843806224074943112604868258427520299) (by decide +kernel)
  have product1 : 126451876805119252959661548967232013601866431183534308908427174011662073024932261126233275630388431500884665768427172907593022873289431612806891303891687570778305960728323476541491713906981621716831593952842244282430058291761 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  exact product1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
private lemma certPrime121 : Nat.Prime 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259 := by
  refine cubicPrime (F := 20444390074939191007840126502819109129308568651949006242183041913679097082356552590915976160922501586342997576410360803400290004476996345839416198629645026028372474471379646911873341282619801524257812853563474802) (S := 19027763696753342491613645119532955159090297323293832766699848681326428338928722994097776482797114201308337077760417805765522699475662280060031515451357249970448432978144040681662237948569203453937954625359531203) (P := 70320666129279363798834439620255268218903612873401537437030044542596585393342710609935915751603363671966850330382216695574632112398761798339737112346041609858764624598357189985955963) (t := 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have fermat2 : 2 ^ (29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259 - 1) % 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259 = 1 := evalModPow (d := 2009) (by decide +kernel) (by decide +kernel)
  have factor0 : 56377694445208154141927654613855613062927113955212040908548454699046039020893338370875013074480485757794923 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 1441625551620946207457047248965470564389409402762599425351899271770152486754603572858292749407121294799521382886109218432483724841735885920951358771024074388875133195838728359133394904816598365487713957814579248102010938727242778940239768140272732049115017023904043303944787151704207238698653386395562539715004896670726405043813324961545705362881081240218020580890563808812339613362097391705622103753096981189750689463763295609245995676947875873602296241889696917032013083832737239149601214606532040530530249816043864749923789142830956448547370731158089349992504331483805366992267219257895847114418377784) (u := 20894149654554867941497326125550504800888459659703966097970092028120759756736666601015894183302634471538015356937106681711297368168485171009077596285583134356556800906351811431892683723626811323863147144470730381443650366524204592539608657308179498049666878587538194160623750372693796457132489610202256081004802907642174406083068641301950010498353652588746769487977290312887670569498142150752233942093429210608896532194821900913198063176326945603995410979461764852168550337761593364027957812534281022812862715597901282433970777304177816146722385920722086587462654750239068143077128143488422956377801572870) (v := 1024815956867009186935229203120017744836232750260080976914730176703489897481836640192175338003493279570083143387496164835586869427203095560347659558482503197534706283398077393483492060528814199542922667317741122058322458630238962224811625636495151140031031194920514057184085443510999651736600025256498634059321455110315422108197755803665720747396637259310015445845476651759025059372902565803142683335020355397949518735414576957882055238635971861276109970176323052636840712432776018598994798463127403506074330691965009394590772594493042356502338163565067563305831761311163432424658776575469249076569946051)
      (by decide +kernel) certPrime116 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 1654) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have product0 : 56377694445208154141927654613855613062927113955212040908548454699046039020893338370875013074480485757794923 ∣ p-1 := factor0
  have factor1 : 20493495920905043950407650450918171260318303154708405513 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 8435892936387385179319295601882251813105136151422319521059317123109426183261715351528212396734815309247116230718475785277411449802991529425966912577832823498923356340632358444596595496884512550087830013484921554078832159027958823524074148566893340105104496429580549858459445737708769513591495662908655896163652580586219213100312254320393270627519767109889378719782650534773687170600683422352282634918296269596348348753120073071116748390371006048132327708496267100787110965866603156572759480030280786823689127865267082759785407102566324695435146972914063018219807828325271000001972757446067937091582982484) (u := 22757483286861533082765019282176132321777413081718744133238300862912288408386542906189767930627806977086918384614556102659731410509770413330993972024646603765004260848424014341330093632434456553067183528544179748887781163357411735686599038273099255112911115265451414001132513769090917704733324632730604303414249700088506752532015212670763268385748636606230947520006959159628003862383425242201522928041514151663128751188696245653396265583956410922043494101143281884688205771264649375197230416382666628929398701063293957518479379920931283822561446085441326279044830017047692068139317738055022356013711269915) (v := 6531666446618682449905741903201152709663969449098548961273846184869403937878327687999651927925404489058282654623046039781340531901977810066986392563175097384099940036736428519671533883302228024434350528168001882583045122914658046597735588950457022139788684107155297076404056552630561123986991545025757445454301187662660290561726827812841315468194273918083216176430716009049659667933462488647519504168552979254329509610667996971585040691459339634568406523150369536242767418963996159893433515525487959379858072985861914814122728888247359572171316319399284653954241223408041841617438562619990583486559697216)
      (by decide +kernel) certPrime104 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 1825) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop1 : Nat.Coprime 56377694445208154141927654613855613062927113955212040908548454699046039020893338370875013074480485757794923 20493495920905043950407650450918171260318303154708405513 := coprime_of_bezout (u := 1074359182072737949807042753) (v := 2955566679549013542297149911198397867886749769743320614609755429233124809255386) (by decide +kernel)
  have product1 : 1155376051142904261753892129723354230062378263993303232441221485043851055318416425942907969362355972577059823664520523378614464310612642696580239797827048176610499 ∣ p-1 := cop1.mul_dvd_of_dvd_of_dvd product0 factor1
  have factor2 : 4340301546362831119363 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 17634439250482862941618659688439874220070103199513121254120781701904362095350875268997577054658529471582439405654112076360244020771209297087665815634057374727552989736563816433621309427125128260367394540621105354201108400246397906769471711980990196894803550981482943557673006551698126887012141781076510014981182456734382591167988305339440467743744618428843398412734389589309861857469190102355344029545280802780755046287427298236756075793914883422397320276668143799489089979810527818210419977714968983668814007229378570852706125106251239123647974890084877259321397885100239407688813376462139560936851396348) (u := 2955746628310978633977961578222175826613091866082665483031425851273666951906802745874299914960352158343044519182952331627535796629012638831611894922744119259192735677538699187222497883019053594695267884513812085947822077424497792417655014913635946275187428761379108692210640421500524147950624157974164000901721894618696614843786930151957579824822625928665044900862669417622270875758406688624329408078930723544823278969479522871487152375194987361796855238979407379950436445832520890643309353317072463586697691259338526381408966376925219027299947746685241037867243511383923125966887503183829808401083045242) (v := 1773362676994674362372229687254741970355443477195241456577889813513085047379442606828089701506334801988816891293304983893533574643733171141469549281376125806641769178432977168709514181470373592978523074956641204588005567407311470393548431035464717566210587401736432344090184291710133398835241676434808887780719983100097849665809094292274721869444845772067312613601855489161561697423933374512582398461710759714769848439599045474903904208269248345139087118035885350283132091509109309162019190300878821667495366781659320965930215875888464232109360612500572532942980816825932530226733462334711054848666753247)
      (by decide +kernel) certPrime90 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 1937) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop2 : Nat.Coprime 1155376051142904261753892129723354230062378263993303232441221485043851055318416425942907969362355972577059823664520523378614464310612642696580239797827048176610499 4340301546362831119363 := coprime_of_bezout (u := 623835163204443913852) (v := 166063163982520843637811695260930125629854005873366075783522876660135357695289547705571499826222319194993646861373185586280286820036746411063136923468409231234769) (by decide +kernel)
  have product2 : 5014680461406128820141789370922414748094860674463423884250041895826777179713719977333227833372585353233583283670608960564542880871463174044955022977459239819551578554529169467427992137 ∣ p-1 := cop2.mul_dvd_of_dvd_of_dvd product1 factor2
  have factor3 : 219256122131 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 6217680253633683185046488846187729112322229654351786987569528560018523323624800710154870783760065139566607189592064344347110784115154189281317105181488221737694999594778812229339821602130801220882511096436670599746385719425907478711105365755575347856509669868736577406022704922429385596033750133946963929507614317488225021502689189378342664841689967962545925516043380166229889699378780552243690508776380368097860570063569362065070321517279448253529846644126083046538402665649444985053318056586060815473303480744096227439305495736489121044336369794449683100245414700979871837336849617279588913177849278273) (u := 5347930048711328732858544336294954891441051379581518921011513220298037090308656584501050827493194456106856545949382362681451038191714373563197799689397440681576753435356238252522631211388748865108193825636254789949104127634847283638010375481030098630420662466296902351265303043766875781054980797977483456677379338568332838530013116142351813651108025664752066245939543951503469740293777611507519586648369510662349169735289635652800894394865765178390485559668176977121502580192664092011595837481735751778067008955974376681209099316077620417908668329097391419515444167368593243175765107492605238289261991765) (v := 1131313082381154384704292503053364277465739531004603093299921052702176876130761644977565850877000095293113321590943088736713383246945651449159128265906629137258593627464769265763495919286004649702462767184085497608018337649738910037763133772197656427586462746455677106621455618959121206059601048110843313514603865895884421309767397204242799814306667696943908524173244000970360059624236161069463624122931111844391331813027792861212244026541352385804800320418986541605361677575747332332697219031639638476142247514572418451737161410584581494351043169924559646248330980302772224857823585891237821006687784981)
      (by decide +kernel) certPrime73 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 1971) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop3 : Nat.Coprime 5014680461406128820141789370922414748094860674463423884250041895826777179713719977333227833372585353233583283670608960564542880871463174044955022977459239819551578554529169467427992137 219256122131 := coprime_of_bezout (u := 144295919526) (v := 3300240473446537611446363809521310715480956440379580381078004081186524773636511879111822160963447169874453211972797957708105658310617268297632755517107287012063885458715900508355351031) (by decide +kernel)
  have product3 : 1099499391694001612580927103047842628133722371613581500057549593253262636535435122966508753518388091835804312215243056232682376596540113401069567802347714345950019309205688023952388070438179683947 ∣ p-1 := cop3.mul_dvd_of_dvd_of_dvd product2 factor3
  have factor4 : 73215361 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 27669607196603404761161220830627702999434913457789490242259036833898899249665127280433174248159264865102606612222099902891735566560930812117463617618578415152976965267250289065588930231494968095157695184027390815846080182026834171971519998582248055783218677755205626475598662905289128366042679604228012526605516007239110354387481211705679241845134868068398859825189326307578019743911164967906757337276404329877845474621504386443927314768298998058347230197004104581466338523973129435816123238116530592502144469978164593838444658667064531405310763737837124014393178149465334162396411282905969685270223637804) (u := 25170812133607069553204325832702403854942695413433904916540724466231686874759881874095201462006496395003044403779706695876213099727816551195281222972525111910175389498375713340374409120020156912363119815356353896720895905536044659754329819241331581647383210185737542322050968110569011799147972931747911609728052577052807998118685520494374356572779854660285063102538936205527362746353749813395603568940048534258008412515162415392263911113867269800500192604461981450707948432462519710133593994147671768939316992014108206157590452834391608899178584020624101463993974958590295723011717703907720889150703758799) (v := 23695666499436272026969160156666336028733373025106627428505488126625606143199803275909954739882810583200256123443684333147181629884371870565026983345647879964223908504397463684798896987764068380992091246935735697621262029444652787488097591263175522039686036321507621028988504001979082346706407892201193100640752674385995771977670530301066207337000961724924262571937033369881535174920029413279913877172480754532496618167751362894642562758816916314789399052768387983219545123985835089163736134720502719074709128023122931379068318131757550859469436781838694153874415258781684554284553349308768185985318020844)
      (by decide +kernel) certPrime62 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 1982) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop4 : Nat.Coprime 1099499391694001612580927103047842628133722371613581500057549593253262636535435122966508753518388091835804312215243056232682376596540113401069567802347714345950019309205688023952388070438179683947 73215361 := coprime_of_bezout (u := 57842221) (v := 868635842739749731607037570700267214003514740185695563637804043490481818337620608246280106703907825732565721282274199635869328704154051425215639887343870530711601242222144354905350043251835582926) (by decide +kernel)
  have product4 : 80500244882156729599694719564331998289999239711464522029635014245440788361753671820072329298508804281859565444195730064819140200853635753640246192762864553363609551680465071927050739389224753743045509867 ∣ p-1 := cop4.mul_dvd_of_dvd_of_dvd product3 factor4
  have factor5 : 247531 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 8989751889918580198826813035728684300868329612776968802871439572003205339087059025955955167148998377674842093649859477785717369864938525692167832943019979120041367612930386632272877366510863346830297970670900156772559305927017778667164185443637363025800977853509683788000132232937633292173042924157947116825442241383364768966466466584745445071994564284921331597499475251664874951472825540644114049611078918056862405525358138606871759595495896093623384108475840054598261140886306941635441130108951916165259321333990287278715890840848752646690657122763087138198143564888777654830324884326896223446412853135) (u := 3543910548179129768668738585809776893984740984737455126992352890933816268618881419011709686506727994647787314208858450445029949228309498149509579871018557428540281665215919702240378849749664425588084026118272922500379740481499751624784933772836725933882855692278071860849879412822537826869367555051424341415626490132247976949128235748365163475944129681707487980530115796640000204676449406612131848273192913329036436419054925866189272619255657892440530516150803224411757820904444089651943652015618369500057879912651463348854793189457123120319495406157563068571596673103891367756283649650447478747081352084) (v := 1083924826926279640807944065684631359849148664253183355186994445008093170260145935948624445915170941440108668377474535520146533282746058446277973903019632142217768287277982699022546885486768941740760665852882435858168198589790462784271439300066792096859100312034222314157657919392948208247457541018734168286024373172907680746811112796461582725640643607326641712087572430544544938667003434563795606967333339838873584314747086947436035751876568980561567844092108915618457083070957982630207793128232020664324314190663454086418833140593437262227906576827200095982195230059982725595196167759594920570049924445)
      (by decide +kernel) certPrime42 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 1991) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop5 : Nat.Coprime 80500244882156729599694719564331998289999239711464522029635014245440788361753671820072329298508804281859565444195730064819140200853635753640246192762864553363609551680465071927050739389224753743045509867 247531 := coprime_of_bezout (u := 11368) (v := 3697018893877363651782320485140552724954496030961490425170547696822502563704811685205417662698603759028887452357955405088106078847918568774748692969075567272937585124705701256273811382722596363893578405) (by decide +kernel)
  have product5 : 19926306115925137434542033628478663868721801805018524602517584711188203783973248139294323743589182832692980093967213258674746593057501311734323780340784625758647635937017199719174796571754192518769798102888377 ∣ p-1 := cop5.mul_dvd_of_dvd_of_dvd product4 factor5
  have factor6 : 3 ^ 3 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 14696072899510457910180264975074329395485666586735298566113827031369808145822340017365241424851280254956108347379039523500123122699047108242251921358933160773008638610599971840088163730974725743542902654728126239332046779346737710585256579333179693308275839559444787047544912589519783891140629020412202497491365045448625012843100649255268154626934714949366316847707378478222727046036444549475137033395952237097577337268512772850252862011337719579576636258941036289288836002451594652415649991554593690959231470102917061332098505471546829652789586683833659452883926194167982591226046357086464963301731205121) (u := 24493454832517429850300441625123882325809444311225497610189711718949680243037233362275402374752133758260180578965065872500205204498411847070419868931555267955014397684333286400146939551624542905904837757880210398886744632244562850975427632221966155513793065932407978412574854315866306485234381700687004333926985558883813039819842265025736614202994397800987719079574436719872725066507006494199172233663887476976962370617679984693667147455809841719202255608765256768565790525115091157886430983862592865532300232248461506197891120832858996070019115039396065560616853308287986885587383703800964334126907785218) (v := 12246727416258714925150220812561941162904722155612748805094855859474840121518616681137701187376066879130090289482532936250102602249205923535209934465777633977507198842166643200073469775812271452952418878940105199443372316122281425487713816110983077756896532966203989206287427157933153242617190850343502095529585633690751790014917861846080936341176418531586696623094660336532954204178670367207665070441401898843620015099051646537147860906968680962417296480550602153831063101017642771779181742790350579738269095814397529219337111091312436931383250339278602305665242077196209039928147501071236585692333430101)
      (by decide +kernel) certPrime1 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 2007) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop6 : Nat.Coprime 19926306115925137434542033628478663868721801805018524602517584711188203783973248139294323743589182832692980093967213258674746593057501311734323780340784625758647635937017199719174796571754192518769798102888377 27 := coprime_of_bezout (u := 4) (v := 2952045350507427768080301278293135387958785452595336978150753290546400560588629353969529443494693752991552606513661223507369865638148342479159078569005129742021871990669214773211080973593213706484414533761241) (by decide +kernel)
  have product6 : 538010265129978710732634907968923924455488648735500164267974787202081502167277699760946741076907936482710462537114757984218158012552535416826742069201184895483486170299464392417719507437363198006784548777986179 ∣ p-1 := cop6.mul_dvd_of_dvd_of_dvd product5 factor6
  have factor7 : 19 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 13220594280759395902582527113687078220003989995821286510457923358722782529041733194329531760363735240257695322970134344071044039083002406994096095565862802801726857654889487825493102126653986362521705360865827985748463249626655545258521397519066373420674714560650677766231760966202963880018221039081717774599435830717754536101528950386358977096009874540035250958374308436005178279727773432031274534571486916610174673801349716133780582287046999557098904901356557406168923276752444989788473595746697343185161498022805981587760866073528500258923658836774095413904901484609037602951702810459970614652436230602) (u := 19330826068479991663206955143723850532183056699797988857406300245958492820983104565503648235680742529397556765389052128636878647609383477623053815865438946412880628210846920909397041685179407813775599896855331054060721237504029193585853760653972524818267021720671726528464612720799059032965546974783633062238712320124181812720869387712521798417314696845361117356798998422714070062368555649485793668538359858629944532177271236353327426116882603976807493769340487878399099087736874911260094883922198100530440950278955725997549879384203203697910951259237280386262279242309342184049419849721374898643138551128) (v := 8695010235415148326811817898461936758098235287356222018749670733413916954107129434380779994537969671148665931046740819073069803829472963052203828967347875442272931575632130715953744810416938412911249334887128146167620304998526354649065640012745398708460208934563390218211898553539071465972064628489655677701312946208903951421443661282305917352926556281155327915012667555429344393160526801751439330427498879139860756971965198447897476862170272633713882038627185313066811758289125479032696642764286577614529389278249197018373187274830464479234633836410130173728639646147145731472461943120423014451406293853)
      (by decide +kernel) certPrime3 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 2004) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop7 : Nat.Coprime 538010265129978710732634907968923924455488648735500164267974787202081502167277699760946741076907936482710462537114757984218158012552535416826742069201184895483486170299464392417719507437363198006784548777986179 19 := coprime_of_bezout (u := 12) (v := 339795956924197080462716783980373004919255988675052735327141970864472527684596441954282152259099749357501344760283005042664099797401601315890573938442853618200096528610188037316454425749913598741127083438728113) (by decide +kernel)
  have product7 : 10222195037469595503920063251409554564654284325974503121091520956839548541178276295457988080461250793171498788205180401700145002238498172919708099314822513014186237235689823455936670641309900762128906426781737401 ∣ p-1 := cop7.mul_dvd_of_dvd_of_dvd product6 factor7
  have factor8 : 2 ^ 1 ∣ p-1 :=
    pocklington_step (n := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259) (a := 2) (r := 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520258) (u := 14696072899510457910180264975074329395485666586735298566113827031369808145822340017365241424851280254956108347379039523500123122699047108242251921358933160773008638610599971840088163730974725743542902654728126239332046779346737710585256579333179693308275839559444787047544912589519783891140629020412202583212053620350010688717104574055412999539319651392054912347738448106306817040926244005345442289064602444671410741520258787821875717396461207456197233847539467765831034596299478021012490490523728714592688694474716929987628644661687302977141155300336976022455747686505323874664699578081559660947075760129) (v := 14696072899510457910180264975074329395485666586735298566113827031369808145822340017365241424851280254956108347379039523500123122699047108242251921358933160773008638610599971840088163730974725743542902654728126239332046779346737710585256579333179693308275839559444787047544912589519783891140629020412202583212053620350010688717104574055412999539319651392054912347738448106306817040926244005345442289064602444671410741520258787821875717396461207456197233847539467765831034596299478021012490490523728714592688694474716929987628644661687302977141155300336976022455747686505323874664699578081559660947075760128)
      (by decide +kernel) certPrime0 (by decide +kernel) (by decide +kernel) fermat2 (evalModPow (d := 2008) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hp hpn
  have cop8 : Nat.Coprime 10222195037469595503920063251409554564654284325974503121091520956839548541178276295457988080461250793171498788205180401700145002238498172919708099314822513014186237235689823455936670641309900762128906426781737401 2 := coprime_of_bezout (u := 1) (v := 5111097518734797751960031625704777282327142162987251560545760478419774270589138147728994040230625396585749394102590200850072501119249086459854049657411256507093118617844911727968335320654950381064453213390868700) (by decide +kernel)
  have product8 : 20444390074939191007840126502819109129308568651949006242183041913679097082356552590915976160922501586342997576410360803400290004476996345839416198629645026028372474471379646911873341282619801524257812853563474802 ∣ p-1 := cop8.mul_dvd_of_dvd_of_dvd product7 factor8
  exact product8

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/249019 (totient recurrence and finite witness reflection).

private abbrev Quad (p d : ℕ) := QuadraticAlgebra (ZMod p) (d : ZMod p) 0

private def basisRoot (p d : ℕ) : Quad p d := ⟨0, 1⟩

private lemma root_sq (p d : ℕ) :
    basisRoot p d ^ 2 = QuadraticAlgebra.C (d : ZMod p) := by
  ext <;> simp [basisRoot, pow_two, QuadraticAlgebra.C]

private lemma lucasFrobenius {p d : ℕ} [Fact p.Prime] (hp : p % 2 = 1)
    (z : Quad p d) :
    z ^ p = ⟨z.re, z.im * (d : ZMod p) ^ ((p - 1) / 2)⟩ := by
  have : CharP (Quad p d) p :=
    charP_of_injective_algebraMap QuadraticAlgebra.algebraMap_injective p
  have hs : p = 2 * ((p - 1) / 2) + 1 := by omega
  have hroot : basisRoot p d ^ p =
      QuadraticAlgebra.C ((d : ZMod p) ^ ((p - 1) / 2)) * basisRoot p d := by
    conv_lhs => arg 2; rw [hs]
    rw [pow_succ, pow_mul, root_sq, QuadraticAlgebra.C_pow]
  have hdecomp : z = QuadraticAlgebra.C z.re + QuadraticAlgebra.C z.im * basisRoot p d := by
    ext <;> simp [basisRoot, QuadraticAlgebra.C]
  conv_lhs => rw [hdecomp]
  rw [add_pow_char, mul_pow, ← QuadraticAlgebra.C_pow, ← QuadraticAlgebra.C_pow,
    ZMod.pow_card, ZMod.pow_card, hroot, ← mul_assoc, ← QuadraticAlgebra.C_mul]
  ext <;> simp [basisRoot, QuadraticAlgebra.C]

private lemma normOneExponent {p d : ℕ} [Fact p.Prime] (hp : p % 2 = 1)
    (hd : (d : ZMod p) ≠ 0) :
    ∃ e : ℕ, (e = p - 1 ∨ e = p + 1) ∧
      ∀ z : Quad p d, z.norm = 1 → z ^ e = 1 := by
  have he : p - 1 = ((p - 1) / 2) * 2 := by omega
  have hs : ((d : ZMod p) ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, ← he, ZMod.pow_card_sub_one_eq_one hd]
  have hsign := sq_eq_one_iff.mp hs
  rcases hsign with hplus | hminus
  · refine ⟨p - 1, Or.inl rfl, ?_⟩
    intro z hz
    have hpow := lucasFrobenius hp z
    rw [hplus, mul_one] at hpow
    have hunit : IsUnit z := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (hz ▸ isUnit_one)
    have hpst : p = (p - 1) + 1 := by omega
    have hpow' : z ^ (p - 1) * z = z := by
      rw [← pow_succ, ← hpst]
      exact hpow
    exact hunit.mul_right_cancel (by simpa only [one_mul] using hpow')
  · refine ⟨p + 1, Or.inr rfl, ?_⟩
    intro z hz
    have hpow := lucasFrobenius hp z
    rw [hminus, mul_neg_one] at hpow
    have hstar : z ^ p = star z := by
      rw [hpow]
      cases z
      simp [QuadraticAlgebra.star_mk]
    have hnorm := QuadraticAlgebra.algebraMap_norm_eq_mul_star z
    rw [hz, map_one] at hnorm
    rw [pow_succ, hstar, mul_comm, ← hnorm]

private lemma order_prime_power_dvd {M : Type*} [Monoid M] {z : M} {N q k E : ℕ}
    (hN : N ≠ 0) (hq : q.Prime) (hk : 1 ≤ k) (hdvd : q ^ k ∣ N)
    (hNpow : z ^ N = 1) (hneq : z ^ (N / q) ≠ 1) (hE : z ^ E = 1) :
    q ^ k ∣ E := by
  have horderN := orderOf_dvd_of_pow_eq_one hNpow
  have horderE := orderOf_dvd_of_pow_eq_one hE
  have horder : orderOf z ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at horderN
    exact hN horderN
  have hqN := dvd_trans (dvd_pow_self q (by omega : k ≠ 0)) hdvd
  have hdiv : N / q ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨hq.ne_zero, Nat.le_of_dvd (by omega) hqN⟩
  have hfac : (N / q).factorization =
      N.factorization - Finsupp.single q 1 := by
    rw [Nat.factorization_div hqN, hq.factorization]
  have hge : N.factorization q ≤ (orderOf z).factorization q := by
    by_contra! hlt
    have hsub : (orderOf z).factorization ≤ (N / q).factorization := by
      intro r
      rw [hfac, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hr : q = r
      · subst r
        simp only [ite_true]
        omega
      · simp only [if_neg hr, Nat.sub_zero]
        exact (Nat.factorization_le_iff_dvd horder hN).mpr horderN r
    exact hneq (orderOf_dvd_iff_pow_eq_one.mp
      ((Nat.factorization_le_iff_dvd horder hdiv).mp hsub))
  exact dvd_trans
    (hq.pow_dvd_iff_le_factorization horder |>.mpr
      ((hq.pow_dvd_iff_le_factorization hN).mp hdvd |>.trans hge))
    horderE

private def quadReduce {n p d : ℕ} (hp : p ∣ n) : Quad n d →+* Quad p d where
  toFun z := ⟨ZMod.castHom hp (ZMod p) z.re, ZMod.castHom hp (ZMod p) z.im⟩
  map_zero' := by ext <;> simp [-ZMod.castHom_apply]
  map_one' := by
    ext <;> simp [-ZMod.castHom_apply, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' z w := by ext <;> simp [-ZMod.castHom_apply]
  map_mul' z w := by ext <;> simp [-ZMod.castHom_apply]

private lemma quadReduce_norm {n p d : ℕ} (hp : p ∣ n) (z : Quad n d) :
    (quadReduce hp z).norm = ZMod.castHom hp (ZMod p) z.norm := by
  simp [quadReduce, QuadraticAlgebra.norm_def, -ZMod.castHom_apply]

private lemma lucasStep {n p d q k E : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (hq : q.Prime) (hk : 1 ≤ k) (hqdvd : q ^ k ∣ n + 1) (z : Quad n d)
    (hz : z.norm = 1) (hpow : z ^ (n + 1) = 1)
    {r : ℕ} (him : (z ^ ((n + 1) / q)).im = (r : ZMod n)) (hr : r.Coprime n)
    (hE : ∀ w : Quad p d, w.norm = 1 → w ^ E = 1) : q ^ k ∣ E := by
  let w := quadReduce hp z
  have hw : w.norm = 1 := by
    dsimp [w]
    rw [quadReduce_norm, hz, map_one]
  have hwN : w ^ (n + 1) = 1 := by
    dsimp [w]
    rw [← map_pow, hpow, map_one]
  have hwr : (w ^ ((n + 1) / q)).im = (r : ZMod p) := by
    dsimp [w]
    rw [← map_pow]
    change ZMod.castHom hp (ZMod p) ((z ^ ((n + 1) / q)).im) = (r : ZMod p)
    rw [him, map_natCast]
  have hne : w ^ ((n + 1) / q) ≠ 1 := by
    intro heq
    rw [heq, QuadraticAlgebra.im_one] at hwr
    have hpr := (ZMod.natCast_eq_zero_iff r p).mp hwr.symm
    have hpc : p ∣ r.gcd n := Nat.dvd_gcd hpr hp
    rw [hr.gcd_eq_one, Nat.dvd_one] at hpc
    exact (Fact.out : p.Prime).ne_one hpc
  exact order_prime_power_dvd (by omega) hq hk hqdvd hwN hne (hE w hw)

private lemma residueObstruction {n A B r s L : ℕ}
    (hn : 2 ≤ n) (hc : A.Coprime B) (hB : 1 < B)
    (hr : 0 < r ∧ r < A * B) (hgcd : (A * B).Coprime r) (hnd : ¬ r ∣ n)
    (hrA : r ≡ 1 [MOD A]) (hrB : r ≡ B - 1 [MOD B])
    (hs : n = A * B * s + r) (hL : n < (A * B)^2 * (L + 1))
    (hleft : L < s % B) (hright : s % B + L < B)
    (hall : ∀ p, p.Prime → p ∣ n → A ∣ p - 1 ∧ (B ∣ p - 1 ∨ B ∣ p + 1)) :
    n.Prime := by
  let M := A * B
  have hM : 1 < M := lt_of_le_of_lt (Nat.succ_le_of_lt hr.1) hr.2
  by_contra hnp
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ n := Nat.minFac_dvd n
  obtain ⟨q, hpq⟩ := hpd
  have hp1 := hp.one_lt
  have hq1 : 1 < q := by
    by_contra! hq
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with h0 | h1
    · rw [h0, mul_zero] at hpq
      omega
    · rw [h1, mul_one] at hpq
      exact hnp (hpq.symm ▸ hp)
  obtain ⟨hpa, hpb⟩ := hall p hp ⟨q, hpq⟩
  have hpa' : p ≡ 1 [MOD A] := (Nat.modEq_of_dvd' (by omega : 1 ≤ p) hpa).symm
  have hnr : n ≡ r [MOD M] := by
    change n % M = r % M
    rw [hs]
    change (M * s + r) % M = r % M
    simp
  have hprodM : p * q ≡ r [MOD M] := by rwa [← hpq]
  have hpair : ∃ x y : ℕ, n = x * y ∧ 1 < x ∧ 1 < y ∧
      x ≡ 1 [MOD M] ∧ y ≡ r [MOD M] := by
    rcases hpb with hpb | hpb
    · have hpb' : p ≡ 1 [MOD B] :=
        (Nat.modEq_of_dvd' (by omega : 1 ≤ p) hpb).symm
      have hpM : p ≡ 1 [MOD M] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hpa', hpb'⟩
      have hqM : q ≡ r [MOD M] := by
        simpa only [one_mul] using (hpM.mul_right q).symm.trans hprodM
      exact ⟨p, q, hpq, hp1, hq1, hpM, hqM⟩
    · have hpb0 : p + 1 ≡ 0 [MOD B] := Nat.modEq_zero_iff_dvd.mpr hpb
      have hrb0 : r + 1 ≡ 0 [MOD B] := by
        have hh := hrB.add_right 1
        have hB' : B - 1 + 1 = B := by omega
        rw [hB'] at hh
        exact hh.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl B))
      have hpM : p ≡ r [MOD M] := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨hpa'.trans hrA.symm, Nat.ModEq.add_right_cancel' 1 (hpb0.trans hrb0.symm)⟩
      have hqr : r * q ≡ r * 1 [MOD M] := by
        simpa only [mul_one] using (hpM.mul_right q).symm.trans hprodM
      have hqM := Nat.ModEq.cancel_left_of_coprime hgcd.gcd_eq_one hqr
      exact ⟨q, p, by simpa [mul_comm] using hpq, hq1, hp1, hqM, hpM⟩
  obtain ⟨x, y, hxy, hx, hy, hxM, hyM⟩ := hpair
  let a := x / M
  let b := y / M
  have hax : x = M * a + 1 := by
    have hh := Nat.div_add_mod x M
    change M * a + x % M = x at hh
    change x % M = 1 % M at hxM
    rw [Nat.mod_eq_of_lt hM] at hxM
    rw [hxM] at hh
    exact hh.symm
  have hby : y = M * b + r := by
    have hh := Nat.div_add_mod y M
    change M * b + y % M = y at hh
    change y % M = r % M at hyM
    rw [Nat.mod_eq_of_lt hr.2] at hyM
    rw [hyM] at hh
    exact hh.symm
  have ha : 0 < a := by
    by_contra hna
    have ha0 := Nat.eq_zero_of_not_pos hna
    have hx' : x = 1 := by simpa only [ha0, mul_zero, zero_add] using hax
    omega
  have hb : 0 < b := by
    by_contra hnb
    have hb0 := Nat.eq_zero_of_not_pos hnb
    have hy' : y = r := by simpa only [hb0, mul_zero, zero_add] using hby
    exact hnd ⟨x, by simpa only [hy', mul_comm r x] using hxy⟩
  have hprod : M^2 * (a * b) ≤ n := by
    calc
      M^2 * (a * b) = (M * a) * (M * b) := by ring
      _ ≤ x * y := Nat.mul_le_mul (by omega) (by omega)
      _ = n := hxy.symm
  have hab : a * b ≤ L := by
    have h := lt_of_le_of_lt hprod hL
    have hh := Nat.lt_of_mul_lt_mul_left h
    omega
  have haL := (Nat.le_mul_of_pos_right a hb).trans hab
  have hbL := (Nat.le_mul_of_pos_left b ha).trans hab
  have hsum : s = M * (a * b) + r * a + b := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < M)
    have hn' : n = (M * a + 1) * (M * b + r) := by rw [← hax, ← hby, hxy]
    change n = M * s + r at hs
    nlinarith only [hs, hn']
  have hsB : s ≡ r * a + b [MOD B] := by
    change s % B = (r * a + b) % B
    rw [hsum, add_assoc]
    have hm : M * (a * b) = (A * (a * b)) * B := by dsimp [M]; ring
    rw [hm]
    simp
  have hsB' : (s : ℤ) ≡ (b : ℤ) - a [ZMOD (B : ℤ)] := by
    have hs' := Int.natCast_modEq_iff.mpr hsB
    simp only [Int.natCast_add, Int.natCast_mul] at hs'
    have hr' := Int.natCast_modEq_iff.mpr hrB
    have hr'' : (r : ℤ) ≡ -1 [ZMOD (B : ℤ)] := by
      apply hr'.trans
      apply Int.modEq_iff_dvd.mpr
      have hsub : (-1 : ℤ) - ((B - 1 : ℕ) : ℤ) = -(B : ℤ) := by omega
      rw [hsub]
      exact dvd_neg.mpr (dvd_refl _)
    have h := (hr''.mul_right (a : ℤ)).add_right (b : ℤ)
    simpa [sub_eq_add_neg, add_comm] using hs'.trans h
  let t := s % B
  have ht : (t : ℤ) ≡ (s : ℤ) [ZMOD (B : ℤ)] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_mod _ _)
  have hdvd := (ht.trans hsB').symm.dvd
  have hzero := Int.eq_zero_of_dvd_of_nonneg_of_lt
    (by omega : 0 ≤ (t : ℤ) - ((b : ℤ) - a))
    (by omega : (t : ℤ) - ((b : ℤ) - a) < (B : ℤ)) hdvd
  omega

private def toQuad (n d : ℕ) (z : ℕ × ℕ) : Quad n d := ⟨z.1, z.2⟩

private lemma toQuad_one (n d : ℕ) : toQuad n d (1, 0) = 1 := by
  ext <;> simp [toQuad, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private def quadMul (n d : ℕ) (z w : ℕ × ℕ) : ℕ × ℕ :=
  ((z.1 * w.1 + d * z.2 * w.2) % n, (z.1 * w.2 + z.2 * w.1) % n)

private lemma quadMul_spec (n d : ℕ) (z w : ℕ × ℕ) :
    toQuad n d (quadMul n d z w) = toQuad n d z * toQuad n d w := by
  ext <;> simp [toQuad, quadMul, ZMod.natCast_mod]

private def quadPow (n d : ℕ) (z : ℕ × ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 0)
  | fuel + 1, e =>
    if e = 0 then (1, 0)
    else
      let w := quadPow n d z fuel (e / 2)
      let square := quadMul n d w w
      if e % 2 = 0 then square else quadMul n d square z

private lemma quadPow_spec (n d : ℕ) (z : ℕ × ℕ) :
    ∀ fuel e : ℕ, e < 2^fuel → toQuad n d (quadPow n d z fuel e) = (toQuad n d z)^e := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := by simpa using he
    subst e
    simp [quadPow, toQuad_one]
  | succ fuel ih =>
    intro e he
    by_cases he0 : e = 0
    · subst e
      simp [quadPow, toQuad_one]
    · have hhalf : e / 2 < 2^fuel := by rw [pow_succ] at he; omega
      rw [quadPow, if_neg he0]
      by_cases heven : e % 2 = 0
      · rw [if_pos heven, quadMul_spec, ih _ hhalf, ← pow_add]
        congr 1
        omega
      · rw [if_neg heven, quadMul_spec, quadMul_spec, ih _ hhalf, ← pow_add, ← pow_succ]
        congr 1
        omega

private lemma primeExtra123 : Nat.Prime 43261 := by norm_num

private lemma primeExtra124 : Nat.Prime 11777 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra122 : Nat.Prime 822483573029482582502791155518873 := by
  refine cubicPrime (F := 2865342498328) (S := 1937259100185)
    (P := 100178413) (t := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 37 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 822483573029482582502791155518873) (a := 2) (r := 709135188512161292644734254940197)
      (u := 664526788932597970969476646596999) (v := 572946798202141271751487686655411) (by decide +kernel) certPrime6
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 110) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 105) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 19 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 822483573029482582502791155518873) (a := 3) (r := 45104271599527913322137770284931)
      (u := 59718259848080690452378794983092) (v := 3274896545006694739669847062783) (by decide +kernel) certPrime3
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 110) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 106) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 2 ^ 3 ∣ p - 1 :=
    pocklington_step (n := 822483573029482582502791155518873) (a := 3) (r := 822483573029482582502791155518872)
      (u := 411241786514741291251395577759436) (v := 411241786514741291251395577759435) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 110) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 109) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor3 : 43261 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 822483573029482582502791155518873) (a := 3) (r := 338754134882540365565189308366771)
      (u := 708542187448251746019925023857319) (v := 291825397621906674607966831950373) (by decide +kernel) primeExtra123
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 110) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 94) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor4 : 11777 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 822483573029482582502791155518873) (a := 3) (r := 355132973046140627298315430255092)
      (u := 548139816149829575826866676011454) (v := 236676486847325851237534045433281) (by decide +kernel) primeExtra124
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 110) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 96) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 37 ∣ p - 1 := factor0
  have joined1 : 703 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 37 19) joined0 factor1
  have joined2 : 5624 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 703 8) joined1 factor2
  have joined3 : 243299864 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 5624 43261) joined2 factor3
  have joined4 : 2865342498328 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 243299864 11777) joined3 factor4
  exact joined4

private lemma primeExtra125 : Nat.Prime 1093 := by norm_num

private lemma primeExtra126 : Nat.Prime 51481 := by norm_num

private lemma primeExtra127 : Nat.Prime 8101 := by norm_num

private lemma primeExtra128 : Nat.Prime 4733 := by norm_num

private lemma primeExtra129 : Nat.Prime 1613 := by norm_num

private lemma primeExtra130 : Nat.Prime 1301 := by norm_num

private lemma primeExtra131 : Nat.Prime 701 := by norm_num

private lemma primeExtra132 : Nat.Prime 521 := by norm_num

private lemma primeExtra134 : Nat.Prime 15361 := by norm_num

private lemma primeExtra135 : Nat.Prime 5 := by norm_num

private lemma primeExtra136 : Nat.Prime 13 := by norm_num

private lemma primeExtra138 : Nat.Prime 3697 := by norm_num

private lemma primeExtra141 : Nat.Prime 7 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra140 : Nat.Prime 829840313 := by
  refine cubicPrime (F := 952) (S := 601)
    (P := 915) (t := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 17 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 829840313) (a := 2) (r := 283256061)
      (u := 91648454) (v := 31283103) (by decide +kernel) certPrime2
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 30) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 26) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 2 ^ 3 ∣ p - 1 :=
    pocklington_step (n := 829840313) (a := 3) (r := 829840312)
      (u := 414920156) (v := 414920155) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 30) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 29) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 7 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 829840313) (a := 2) (r := 133668176)
      (u := 162420616) (v := 26162223) (by decide +kernel) primeExtra141
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 30) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 27) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 17 ∣ p - 1 := factor0
  have joined1 : 136 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 17 8) joined0 factor1
  have joined2 : 952 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 136 7) joined1 factor2
  exact joined2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra139 : Nat.Prime 2117073669399967 := by
  refine prime_of_all_dvd_sub_one (F := 4979041878)
    (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 3 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 2117073669399967) (a := 2) (r := 369098173517640)
      (u := 1288349721760764) (v := 224615485057085) (by decide +kernel) certPrime1
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 51) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 50) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 2 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 2117073669399967) (a := 3) (r := 2117073669399966)
      (u := 1058536834699983) (v := 1058536834699982) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 51) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 50) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 829840313 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 2117073669399967) (a := 2) (r := 900457447401763)
      (u := 637580462909600) (v := 271182852275297) (by decide +kernel) primeExtra140
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 51) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 22) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 3 ∣ p - 1 := factor0
  have joined1 : 6 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 3 2) joined0 factor1
  have joined2 : 4979041878 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 6 829840313) joined1 factor2
  exact joined2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra137 : Nat.Prime 646685933164897373816539663 := by
  refine prime_of_all_dvd_sub_one (F := 140882784403890203982)
    (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 3 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 646685933164897373816539663) (a := 3) (r := 2642881084920228832880300)
      (u := 214681017359992381661219787) (v := 877360046004713045838824) (by decide +kernel) certPrime1
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 90) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 88) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 2 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 646685933164897373816539663) (a := 3) (r := 646685933164897373816539662)
      (u := 323342966582448686908269831) (v := 323342966582448686908269830) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 90) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 89) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 3697 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 646685933164897373816539663) (a := 2) (r := 114091487884618574398693859)
      (u := 485999720245965341458020308) (v := 85742442120249224145892201) (by decide +kernel) primeExtra138
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 90) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 78) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor3 : 2117073669399967 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 646685933164897373816539663) (a := 2) (r := 21416864096834832130056567)
      (u := 502287237901215175184157027) (v := 16634686112712854000862287) (by decide +kernel) primeExtra139
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 90) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 39) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 9 ∣ p - 1 := factor0
  have joined1 : 18 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 9 2) joined0 factor1
  have joined2 : 66546 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 18 3697) joined1 factor2
  have joined3 : 140882784403890203982 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 66546 2117073669399967) joined2 factor3
  exact joined3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra133 : Nat.Prime 89295869413431533471180244960220417186167213322759001 := by
  refine prime_of_all_dvd_sub_one (F := 129138654051497851269546254923459000)
    (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 2 ^ 3 ∣ p - 1 :=
    pocklington_step (n := 89295869413431533471180244960220417186167213322759001) (a := 3) (r := 89295869413431533471180244960220417186167213322759000)
      (u := 44647934706715766735590122480110208593083606661379500) (v := 44647934706715766735590122480110208593083606661379499) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 176) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 175) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 15361 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 89295869413431533471180244960220417186167213322759001) (a := 3) (r := 69735322252994240418493034158232923169553717994363815)
      (u := 38011228601971856114352892073997008503899230058697907) (v := 29684746822029681230451532056650096150374427092914297) (by decide +kernel) primeExtra134
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 176) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 162) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 5 ^ 3 ∣ p - 1 :=
    pocklington_step (n := 89295869413431533471180244960220417186167213322759001) (a := 5) (r := 31576278435221699508108851936638337104802663643330212)
      (u := 57534792155894632199559342723003675305161346283349701) (v := 20345113707508985765448342366249697378179098886426910) (by decide +kernel) primeExtra135
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 176) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 174) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor3 : 13 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 89295869413431533471180244960220417186167213322759001) (a := 2) (r := 79827786866922736012939261899788280247519726752353273)
      (u := 70740181487089683784360684181288250260018545084707944) (v := 63239567157732654964253484468134904258074296275639767) (by decide +kernel) primeExtra136
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 176) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 173) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor4 : 646685933164897373816539663 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 89295869413431533471180244960220417186167213322759001) (a := 3) (r := 18584794775261051837367165745541290728565597042336752)
      (u := 44091553182772873610370409484871862286848834579554998) (v := 9176599910018752710788163671284845573345266057908497) (by decide +kernel) primeExtra137
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 176) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 87) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 8 ∣ p - 1 := factor0
  have joined1 : 122888 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 8 15361) joined0 factor1
  have joined2 : 15361000 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 122888 125) joined1 factor2
  have joined3 : 199693000 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 15361000 13) joined2 factor3
  have joined4 : 129138654051497851269546254923459000 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 199693000 646685933164897373816539663) joined3 factor4
  exact joined4

private lemma primeExtra143 : Nat.Prime 331 := by norm_num

private lemma primeExtra144 : Nat.Prime 41 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra142 : Nat.Prime 1038213793447841940908293355871461401 := by
  refine cubicPrime (F := 1029118786200) (S := 988492371097)
    (P := 980292730725) (t := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 151 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 1038213793447841940908293355871461401) (a := 3) (r := 60994842132791402663013579733624127)
      (u := 980192183122191513682440884231600861) (v := 57586084722286837308065160602993485) (by decide +kernel) certPrime9
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 120) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 113) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 3 ^ 4 ∣ p - 1 :=
    pocklington_step (n := 1038213793447841940908293355871461401) (a := 3) (r := 813172150788459776252242730039343710)
      (u := 75013880886460721552016875277372563) (v := 58753986167779702550222837011623766) (by decide +kernel) certPrime1
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 120) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 119) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 31 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 1038213793447841940908293355871461401) (a := 3) (r := 898745252554888192441403203276600058)
      (u := 891150676780216764339481014807499730) (v := 771437872547907113559605487237532009) (by decide +kernel) certPrime5
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 120) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 115) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor3 : 2 ^ 3 ∣ p - 1 :=
    pocklington_step (n := 1038213793447841940908293355871461401) (a := 29) (r := 1038213793447841940908293355871461400)
      (u := 519106896723920970454146677935730700) (v := 519106896723920970454146677935730699) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 120) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 119) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor4 : 331 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 1038213793447841940908293355871461401) (a := 3) (r := 819660615455987198879228143768010295)
      (u := 462387977216987921548511838788879935) (v := 365051221990112838891589697169306289) (by decide +kernel) primeExtra143
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 120) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 112) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor5 : 41 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 1038213793447841940908293355871461401) (a := 5) (r := 323696896483143558131675627717150605)
      (u := 465051905555386378661454213424091379) (v := 144995047727049120048789796308461915) (by decide +kernel) primeExtra144
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 120) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 115) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor6 : 5 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 1038213793447841940908293355871461401) (a := 2) (r := 40564819207303340847894502834176)
      (u := 987860361159977268624125463010490852) (v := 38597423002287464576306332028499) (by decide +kernel) primeExtra135
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 120) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 118) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 151 ∣ p - 1 := factor0
  have joined1 : 12231 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 151 81) joined0 factor1
  have joined2 : 379161 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 12231 31) joined1 factor2
  have joined3 : 3033288 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 379161 8) joined2 factor3
  have joined4 : 1004018328 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 3033288 331) joined3 factor4
  have joined5 : 41164751448 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 1004018328 41) joined4 factor5
  have joined6 : 1029118786200 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 41164751448 25) joined5 factor6
  exact joined6

private lemma primeExtra146 : Nat.Prime 1973 := by norm_num

private lemma primeExtra147 : Nat.Prime 23 := by norm_num

private lemma primeExtra149 : Nat.Prime 1283 := by norm_num

private lemma primeExtra152 : Nat.Prime 2777 := by norm_num

private lemma primeExtra153 : Nat.Prime 211 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra151 : Nat.Prime 29812407960047 := by
  refine cubicPrime (F := 1171894) (S := 829735)
    (P := 21) (t := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 2 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 29812407960047) (a := 5) (r := 29812407960046)
      (u := 14906203980023) (v := 14906203980022) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 45) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 44) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 2777 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 29812407960047) (a := 2) (r := 19655312607941)
      (u := 27732052328237) (v := 18283734695357) (by decide +kernel) primeExtra152
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 45) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 34) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 211 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 29812407960047) (a := 2) (r := 18094740885165)
      (u := 14717994183434) (v := 8933135876025) (by decide +kernel) primeExtra153
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 45) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 38) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 2 ∣ p - 1 := factor0
  have joined1 : 5554 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 2 2777) joined0 factor1
  have joined2 : 1171894 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 5554 211) joined1 factor2
  exact joined2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra150 : Nat.Prime 536623343280847 := by
  refine prime_of_all_dvd_sub_one (F := 536623343280846)
    (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 3 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 536623343280847) (a := 2) (r := 315811639028030)
      (u := 73603901417605) (v := 43317103209552) (by decide +kernel) certPrime1
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 49) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 48) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 2 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 536623343280847) (a := 3) (r := 536623343280846)
      (u := 268311671640423) (v := 268311671640422) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 49) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 48) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 29812407960047 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 536623343280847) (a := 2) (r := 262144)
      (u := 410677767029129) (v := 200618) (by decide +kernel) primeExtra151
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 49) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 5) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 9 ∣ p - 1 := factor0
  have joined1 : 18 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 9 2) joined0 factor1
  have joined2 : 536623343280846 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 18 29812407960047) joined1 factor2
  exact joined2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra148 : Nat.Prime 1376975498858653403 := by
  refine prime_of_all_dvd_sub_one (F := 1376975498858653402)
    (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 2 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 1376975498858653403) (a := 2) (r := 1376975498858653402)
      (u := 688487749429326701) (v := 688487749429326700) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 61) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 60) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 1283 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 1376975498858653403) (a := 2) (r := 466862369750240226)
      (u := 559549598834071222) (v := 189714814766857583) (by decide +kernel) primeExtra149
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 61) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 50) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 536623343280847 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 1376975498858653403) (a := 2) (r := 1259262532441001739)
      (u := 83144316005070086) (v := 76036590351392289) (by decide +kernel) primeExtra150
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 61) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 12) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 2 ∣ p - 1 := factor0
  have joined1 : 2566 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 2 1283) joined0 factor1
  have joined2 : 1376975498858653402 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 2566 536623343280847) joined1 factor2
  exact joined2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra145 : Nat.Prime 276505365946489396265921196884370221 := by
  refine prime_of_all_dvd_sub_one (F := 113724103516126435650021340)
    (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 2 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 276505365946489396265921196884370221) (a := 2) (r := 276505365946489396265921196884370220)
      (u := 138252682973244698132960598442185110) (v := 138252682973244698132960598442185109) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 118) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 117) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 1973 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 276505365946489396265921196884370221) (a := 3) (r := 12864905078100699458208289125847355)
      (u := 224949725729527103305213734348365401) (v := 10466187008519772404614406512880493) (by decide +kernel) primeExtra146
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 118) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 107) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 23 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 276505365946489396265921196884370221) (a := 3) (r := 172659402945346375071371808062424703)
      (u := 165474161988774469283310383247258049) (v := 103327723547298024779991331767107857) (by decide +kernel) primeExtra147
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 118) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 114) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor3 : 13 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 276505365946489396265921196884370221) (a := 2) (r := 155063568668901376038864679613821531)
      (u := 24717839539268069976834118195681233) (v := 13861707152135080944872480270624509) (by decide +kernel) primeExtra136
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 118) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 115) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor4 : 7 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 276505365946489396265921196884370221) (a := 2) (r := 80729134476525470470933258567297964)
      (u := 29822982595970832488444117243645879) (v := 8707185714967769460485934880490156) (by decide +kernel) primeExtra141
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 118) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 115) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor5 : 5 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 276505365946489396265921196884370221) (a := 2) (r := 246298611010917266790967377625996865)
      (u := 46136703428609489112875045142414461) (v := 41096511571092767420796977737874843) (by decide +kernel) primeExtra135
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 118) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 116) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor6 : 1376975498858653403 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 276505365946489396265921196884370221) (a := 3) (r := 28780321461271763948890052457035810)
      (u := 241269167815047724635565988095479384) (v := 25112728588979333001679892675809555) (by decide +kernel) primeExtra148
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 118) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 58) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 4 ∣ p - 1 := factor0
  have joined1 : 7892 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 4 1973) joined0 factor1
  have joined2 : 181516 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 7892 23) joined1 factor2
  have joined3 : 2359708 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 181516 13) joined2 factor3
  have joined4 : 16517956 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 2359708 7) joined3 factor4
  have joined5 : 82589780 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 16517956 5) joined4 factor5
  have joined6 : 113724103516126435650021340 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 82589780 1376975498858653403) joined5 factor6
  exact joined6

private lemma primeExtra157 : Nat.Prime 67121 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra156 : Nat.Prime 81729368961938941 := by
  refine cubicPrime (F := 24969012) (S := 2291423)
    (P := 131) (t := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 31 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 81729368961938941) (a := 2) (r := 10676341537985599)
      (u := 43934365739215881) (v := 5739164511414257) (by decide +kernel) certPrime5
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 57) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 52) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 2 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 81729368961938941) (a := 2) (r := 81729368961938940)
      (u := 40864684480969470) (v := 40864684480969469) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 57) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 56) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 3 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 81729368961938941) (a := 2) (r := 3593235066499270)
      (u := 80531623939772517) (v := 3540576157357592) (by decide +kernel) certPrime1
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 57) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 55) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor3 : 67121 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 81729368961938941) (a := 2) (r := 49264797369256158)
      (u := 25742370710171171) (v := 15516976246708206) (by decide +kernel) primeExtra157
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 57) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 41) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 31 ∣ p - 1 := factor0
  have joined1 : 124 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 31 4) joined0 factor1
  have joined2 : 372 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 124 3) joined1 factor2
  have joined3 : 24969012 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 372 67121) joined2 factor3
  exact joined3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra155 : Nat.Prime 347621278423283221269395511187 := by
  refine prime_of_all_dvd_sub_one (F := 490376213771633646)
    (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 3 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 347621278423283221269395511187) (a := 2) (r := 101072518254169799027050882653)
      (u := 198056679530798881170580046573) (v := 57585909148121188311890386185) (by decide +kernel) certPrime1
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 99) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 97) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 2 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 347621278423283221269395511187) (a := 2) (r := 347621278423283221269395511186)
      (u := 173810639211641610634697755593) (v := 173810639211641610634697755592) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 99) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 98) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 81729368961938941 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 347621278423283221269395511187) (a := 2) (r := 174091424999030455387533783264)
      (u := 10707178392210387945500716975) (v := 5362237756196814222214547152) (by decide +kernel) primeExtra156
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 99) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 42) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 3 ∣ p - 1 := factor0
  have joined1 : 6 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 3 2) joined0 factor1
  have joined2 : 490376213771633646 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 6 81729368961938941) joined1 factor2
  exact joined2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra154 : Nat.Prime 6778614929254022814753212468146501 := by
  refine prime_of_all_dvd_sub_one (F := 6778614929254022814753212468146500)
    (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 2 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 6778614929254022814753212468146501) (a := 2) (r := 6778614929254022814753212468146500)
      (u := 3389307464627011407376606234073250) (v := 3389307464627011407376606234073249) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 113) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 112) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 3 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 6778614929254022814753212468146501) (a := 3) (r := 6516643925514945324142208469220107)
      (u := 2346861977664366768454738822357631) (v := 2256163539363569294675766792326385) (by decide +kernel) certPrime1
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 113) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 111) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 5 ^ 3 ∣ p - 1 :=
    pocklington_step (n := 6778614929254022814753212468146501) (a := 3) (r := 1756399222707503154939789154615568)
      (u := 5398844560014350886527169993335929) (v := 1398888487942385106374584679603742) (by decide +kernel) primeExtra135
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 113) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 111) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor3 : 13 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 6778614929254022814753212468146501) (a := 2) (r := 76344171371293439791731601285924)
      (u := 5447610801683830966336686535227226) (v := 61353733314016130093829841429097) (by decide +kernel) primeExtra136
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 113) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 109) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor4 : 347621278423283221269395511187 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 6778614929254022814753212468146501) (a := 3) (r := 6692574035111778152053882230847208)
      (u := 2829526300987037581299195810655709) (v := 2793611150845485774225287307121762) (by decide +kernel) primeExtra155
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 113) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 15) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 4 ∣ p - 1 := factor0
  have joined1 : 12 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 4 3) joined0 factor1
  have joined2 : 1500 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 12 125) joined1 factor2
  have joined3 : 19500 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 1500 13) joined2 factor3
  have joined4 : 6778614929254022814753212468146500 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 19500 347621278423283221269395511187) joined3 factor4
  exact joined4

private lemma primeExtra159 : Nat.Prime 157 := by norm_num

private lemma primeExtra161 : Nat.Prime 2707 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra160 : Nat.Prime 199416596687197 := by
  refine cubicPrime (F := 942036) (S := 670747)
    (P := 224) (t := 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 29 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 199416596687197) (a := 2) (r := 144517213799329)
      (u := 168195673971759) (v := 121891410139883) (by decide +kernel) certPrime4
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 48) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 43) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 2 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 199416596687197) (a := 2) (r := 199416596687196)
      (u := 99708298343598) (v := 99708298343597) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 48) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 47) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 3 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 199416596687197) (a := 7) (r := 89584624161322)
      (u := 169555055300089) (v := 76169818139744) (by decide +kernel) certPrime1
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 48) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 46) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor3 : 2707 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 199416596687197) (a := 2) (r := 137743655126899)
      (u := 126438409787542) (v := 87335201793095) (by decide +kernel) primeExtra161
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 48) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 37) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 29 ∣ p - 1 := factor0
  have joined1 : 116 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 29 4) joined0 factor1
  have joined2 : 348 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 116 3) joined1 factor2
  have joined3 : 942036 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 348 2707) joined2 factor3
  exact joined3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra158 : Nat.Prime 2430065924693517198550322751963101 := by
  refine prime_of_all_dvd_sub_one (F := 416401795542536055700)
    (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 19 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 2430065924693517198550322751963101) (a := 3) (r := 1327002856644009270728706720988807)
      (u := 2330027631500887395967196652905672) (v := 1272374256040446048066461390401531) (by decide +kernel) certPrime3
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 111) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 107) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 2 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 2430065924693517198550322751963101) (a := 2) (r := 2430065924693517198550322751963100)
      (u := 1215032962346758599275161375981550) (v := 1215032962346758599275161375981549) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 111) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 110) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 157 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 2430065924693517198550322751963101) (a := 3) (r := 34894328704657867657558093258424)
      (u := 2153050722360831483806949431916350) (v := 30916552041004941298753843014149) (by decide +kernel) primeExtra159
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 111) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 104) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor3 : 5 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 2430065924693517198550322751963101) (a := 2) (r := 2430065924692336606929605340659677)
      (u := 531143148522716419524548775079607) (v := 531143148522458375845908053251231) (by decide +kernel) primeExtra135
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 111) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 109) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor4 : 7 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 2430065924693517198550322751963101) (a := 2) (r := 1267650600228229401496703205376)
      (u := 2299878392480974629566904410107421) (v := 1199737914537500411162402278474) (by decide +kernel) primeExtra141
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 111) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 109) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor5 : 199416596687197 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 2430065924693517198550322751963101) (a := 3) (r := 1114515396554569520253860507791401)
      (u := 1470921172003868818206246265729267) (v := 674617209622888148787982060476899) (by decide +kernel) primeExtra160
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 111) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 64) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 19 ∣ p - 1 := factor0
  have joined1 : 76 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 19 4) joined0 factor1
  have joined2 : 11932 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 76 157) joined1 factor2
  have joined3 : 298300 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 11932 25) joined2 factor3
  have joined4 : 2088100 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 298300 7) joined3 factor4
  have joined5 : 416401795542536055700 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 2088100 199416596687197) joined4 factor5
  exact joined5

private lemma primeExtra163 : Nat.Prime 63601 := by norm_num

private lemma primeExtra164 : Nat.Prime 509 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra162 : Nat.Prime 667410374883859254051810171126401 := by
  refine cubicPrime (F := 103593308800) (S := 51137726753)
    (P := 62191286945) (t := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 2 ^ 7 ∣ p - 1 :=
    pocklington_step (n := 667410374883859254051810171126401) (a := 3) (r := 667410374883859254051810171126400)
      (u := 333705187441929627025905085563200) (v := 333705187441929627025905085563199) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 110) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 109) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 63601 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 667410374883859254051810171126401) (a := 3) (r := 628756217575370351884633848910493)
      (u := 427778759440227853602587253730982) (v := 403003256866552332317459044267943) (by decide +kernel) primeExtra163
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 110) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 94) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 509 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 667410374883859254051810171126401) (a := 3) (r := 315437554990284908679372002050337)
      (u := 468564792379337113584616835954287) (v := 221457349218445703089694283272031) (by decide +kernel) primeExtra164
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 110) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 101) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor3 : 5 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 667410374883859254051810171126401) (a := 2) (r := 599061886386044844269471531881596)
      (u := 15353004891526161238278079510819) (v := 13780726848323776579039820490704) (by decide +kernel) primeExtra135
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 110) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 107) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 128 ∣ p - 1 := factor0
  have joined1 : 8140928 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 128 63601) joined0 factor1
  have joined2 : 4143732352 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 8140928 509) joined1 factor2
  have joined3 : 103593308800 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 4143732352 25) joined2 factor3
  exact joined3

private lemma primeExtra166 : Nat.Prime 1061 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra165 : Nat.Prime 139864810400361867053688001 := by
  refine cubicPrime (F := 2317224000) (S := 1288094387)
    (P := 26047882) (t := 9)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 2 ^ 6 ∣ p - 1 :=
    pocklington_step (n := 139864810400361867053688001) (a := 11) (r := 139864810400361867053688000)
      (u := 69932405200180933526844000) (v := 69932405200180933526843999) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 87) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 86) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 3 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 139864810400361867053688001) (a := 3) (r := 80753424886230437500196307)
      (u := 66325398638164432202393231) (v := 38294143334873062817324685) (by decide +kernel) certPrime1
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 87) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 86) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 1061 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 139864810400361867053688001) (a := 3) (r := 90909738848456993225024866)
      (u := 33463536428513541698806535) (v := 21750727355607400404980774) (by decide +kernel) primeExtra166
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 87) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 77) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor3 : 5 ^ 3 ∣ p - 1 :=
    pocklington_step (n := 139864810400361867053688001) (a := 3) (r := 122281420316605200672014692)
      (u := 58687248346910022340885492) (v := 51309261148613626209714971) (by decide +kernel) primeExtra135
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 87) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 85) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor4 : 13 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 139864810400361867053688001) (a := 2) (r := 60394367165275821395457386)
      (u := 125242247794322623968341808) (v := 54080267053900832936500079) (by decide +kernel) primeExtra136
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 87) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 84) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor5 : 7 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 139864810400361867053688001) (a := 2) (r := 17925788966042803314489072)
      (u := 25376214731587539182754222) (v := 3252345380752382809539761) (by decide +kernel) primeExtra141
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 87) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 85) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 64 ∣ p - 1 := factor0
  have joined1 : 192 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 64 3) joined0 factor1
  have joined2 : 203712 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 192 1061) joined1 factor2
  have joined3 : 25464000 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 203712 125) joined2 factor3
  have joined4 : 331032000 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 25464000 13) joined3 factor4
  have joined5 : 2317224000 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 331032000 7) joined4 factor5
  exact joined5

private lemma primeExtra168 : Nat.Prime 11 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra170 : Nat.Prime 2852249 := by
  refine cubicPrime (F := 961) (S := 85)
    (P := 3) (t := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 31 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 2852249) (a := 2) (r := 2553189)
      (u := 166112) (v := 148695) (by decide +kernel) certPrime5
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 22) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 17) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 961 ∣ p - 1 := factor0
  exact joined0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra169 : Nat.Prime 5704499 := by
  refine prime_of_all_dvd_sub_one (F := 5704498)
    (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 2 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 5704499) (a := 2) (r := 5704498)
      (u := 2852249) (v := 2852248) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 23) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 22) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 2852249 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 5704499) (a := 2) (r := 4)
      (u := 1901500) (v := 1) (by decide +kernel) primeExtra170
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 23) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 2) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 2 ∣ p - 1 := factor0
  have joined1 : 5704498 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 2 2852249) joined0 factor1
  exact joined1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra167 : Nat.Prime 556338525912325157 := by
  refine prime_of_all_dvd_sub_one (F := 845110117852)
    (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 37 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 556338525912325157) (a := 3) (r := 512740342324162412)
      (u := 167213692759389243) (v := 154109776823631496) (by decide +kernel) certPrime6
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 59) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 54) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 2 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 556338525912325157) (a := 2) (r := 556338525912325156)
      (u := 278169262956162578) (v := 278169262956162577) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 59) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 58) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 13 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 556338525912325157) (a := 2) (r := 72057594037927936)
      (u := 74354288015673664) (v := 9630451337207827) (by decide +kernel) primeExtra136
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 59) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 56) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor3 : 11 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 556338525912325157) (a := 3) (r := 423938827911028182)
      (u := 295693613649739140) (v := 225323248620754327) (by decide +kernel) primeExtra168
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 59) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 56) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor4 : 7 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 556338525912325157) (a := 2) (r := 391174976276289738)
      (u := 306016817293635333) (v := 215167772263624060) (by decide +kernel) primeExtra141
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 59) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 57) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor5 : 5704499 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 556338525912325157) (a := 3) (r := 53616980812615272)
      (u := 254272159982370779) (v := 24505413319345644) (by decide +kernel) primeExtra169
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 59) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 37) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 37 ∣ p - 1 := factor0
  have joined1 : 148 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 37 4) joined0 factor1
  have joined2 : 1924 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 148 13) joined1 factor2
  have joined3 : 21164 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 1924 11) joined2 factor3
  have joined4 : 148148 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 21164 7) joined3 factor4
  have joined5 : 845110117852 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 148148 5704499) joined4 factor5
  exact joined5

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra171 : Nat.Prime 12997501575909761 := by
  refine cubicPrime (F := 40874624) (S := 31862247)
    (P := 7) (t := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 2 ^ 7 ∣ p - 1 :=
    pocklington_step (n := 12997501575909761) (a := 3) (r := 12997501575909760)
      (u := 6498750787954880) (v := 6498750787954879) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 54) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 53) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 19 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 12997501575909761) (a := 3) (r := 9416787438124708)
      (u := 10373474618110473) (v := 7515660213850810) (by decide +kernel) certPrime3
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 54) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 50) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 7 ^ 5 ∣ p - 1 :=
    pocklington_step (n := 12997501575909761) (a := 3) (r := 4478414219419121)
      (u := 1310893319993873) (v := 451680905758319) (by decide +kernel) primeExtra141
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 54) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 51) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 128 ∣ p - 1 := factor0
  have joined1 : 2432 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 128 19) joined0 factor1
  have joined2 : 40874624 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 2432 16807) joined1 factor2
  exact joined2

private lemma primeExtra173 : Nat.Prime 2953 := by norm_num

private lemma primeExtra174 : Nat.Prime 1543 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra172 : Nat.Prime 8861085190774909 := by
  refine prime_of_all_dvd_sub_one (F := 164033244)
    (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 3 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 8861085190774909) (a := 3) (r := 1487481189284429)
      (u := 2457868000496826) (v := 412594206891203) (by decide +kernel) certPrime1
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 53) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 52) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 2 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 8861085190774909) (a := 2) (r := 8861085190774908)
      (u := 4430542595387454) (v := 4430542595387453) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 53) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 52) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 2953 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 8861085190774909) (a := 3) (r := 3286425713301444)
      (u := 3458799302301624) (v := 1282809804838259) (by decide +kernel) primeExtra173
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 53) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 42) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor3 : 1543 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 8861085190774909) (a := 3) (r := 8252438248070915)
      (u := 6251907978983657) (v := 5822479235714533) (by decide +kernel) primeExtra174
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 53) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 43) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 9 ∣ p - 1 := factor0
  have joined1 : 36 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 9 4) joined0 factor1
  have joined2 : 106308 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 36 2953) joined1 factor2
  have joined3 : 164033244 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 106308 1543) joined2 factor3
  exact joined3

private lemma primeExtra176 : Nat.Prime 43 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra175 : Nat.Prime 504360902692921 := by
  refine cubicPrime (F := 217752) (S := 206813)
    (P := 10636) (t := 7)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 2 ^ 3 ∣ p - 1 :=
    pocklington_step (n := 504360902692921) (a := 11) (r := 504360902692920)
      (u := 252180451346460) (v := 252180451346459) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 49) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 48) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 3 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 504360902692921) (a := 5) (r := 242625651428031)
      (u := 255365384652603) (v := 122844955809809) (by decide +kernel) certPrime1
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 49) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 48) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 211 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 504360902692921) (a := 3) (r := 301691936041558)
      (u := 59991285006872) (v := 35884793652143) (by decide +kernel) primeExtra153
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 49) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 42) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor3 : 43 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 504360902692921) (a := 3) (r := 76106931100142)
      (u := 340625510168401) (v := 51399626923740) (by decide +kernel) primeExtra176
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 49) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 44) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 8 ∣ p - 1 := factor0
  have joined1 : 24 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 8 3) joined0 factor1
  have joined2 : 5064 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 24 211) joined1 factor2
  have joined3 : 217752 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 5064 43) joined2 factor3
  exact joined3

private lemma primeExtra178 : Nat.Prime 23609 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra177 : Nat.Prime 108140989558681 := by
  refine cubicPrime (F := 1699848) (S := 723659)
    (P := 37) (t := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 3 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 108140989558681) (a := 5) (r := 46712802699469)
      (u := 92570055325524) (v := 39986750148551) (by decide +kernel) certPrime1
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 47) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 46) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 2 ^ 3 ∣ p - 1 :=
    pocklington_step (n := 108140989558681) (a := 11) (r := 108140989558680)
      (u := 54070494779340) (v := 54070494779339) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 47) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 46) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 23609 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 108140989558681) (a := 3) (r := 27458299228747)
      (u := 10679667100567) (v := 2711696056301) (by decide +kernel) primeExtra178
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 47) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 33) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 9 ∣ p - 1 := factor0
  have joined1 : 72 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 9 8) joined0 factor1
  have joined2 : 1699848 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 72 23609) joined1 factor2
  exact joined2

private lemma primeExtra180 : Nat.Prime 34283 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra179 : Nat.Prime 2892634981601 := by
  refine prime_of_all_dvd_sub_one (F := 20844064)
    (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 2 ^ 5 ∣ p - 1 :=
    pocklington_step (n := 2892634981601) (a := 3) (r := 2892634981600)
      (u := 1446317490800) (v := 1446317490799) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 42) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 41) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 19 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 2892634981601) (a := 3) (r := 166791507490)
      (u := 891703201689) (v := 51416276920) (by decide +kernel) certPrime3
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 42) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 38) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 34283 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 2892634981601) (a := 3) (r := 1082321942599)
      (u := 172335853476) (v := 64481995447) (by decide +kernel) primeExtra180
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 42) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 27) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 32 ∣ p - 1 := factor0
  have joined1 : 608 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 32 19) joined0 factor1
  have joined2 : 20844064 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 608 34283) joined1 factor2
  exact joined2

private lemma primeExtra182 : Nat.Prime 40063 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra181 : Nat.Prime 17812009801 := by
  refine prime_of_all_dvd_sub_one (F := 54806184)
    (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 19 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 17812009801) (a := 3) (r := 11796830954)
      (u := 8005166435) (v := 5301793354) (by decide +kernel) certPrime3
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 35) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 30) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 3 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 17812009801) (a := 3) (r := 1257545553)
      (u := 11455491349) (v := 808769047) (by decide +kernel) certPrime1
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 35) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 33) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 2 ^ 3 ∣ p - 1 :=
    pocklington_step (n := 17812009801) (a := 7) (r := 17812009800)
      (u := 8906004900) (v := 8906004899) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 35) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 34) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor3 : 40063 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 17812009801) (a := 3) (r := 5850629948)
      (u := 6230621923) (v := 2046544080) (by decide +kernel) primeExtra182
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 35) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 19) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 19 ∣ p - 1 := factor0
  have joined1 : 171 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 19 9) joined0 factor1
  have joined2 : 1368 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 171 8) joined1 factor2
  have joined3 : 54806184 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 1368 40063) joined2 factor3
  exact joined3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra183 : Nat.Prime 2273429341 := by
  refine cubicPrime (F := 3276) (S := 2729)
    (P := 211) (t := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 3 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 2273429341) (a := 5) (r := 1177608740)
      (u := 365273533) (v := 189207246) (by decide +kernel) certPrime1
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 32) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 30) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 2 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 2273429341) (a := 2) (r := 2273429340)
      (u := 1136714670) (v := 1136714669) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 32) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 31) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 13 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 2273429341) (a := 2) (r := 2089736667)
      (u := 1417131747) (v := 1302627761) (by decide +kernel) primeExtra136
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 32) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 28) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor3 : 7 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 2273429341) (a := 2) (r := 466166581)
      (u := 2191922368) (v := 449453579) (by decide +kernel) primeExtra141
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 32) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 29) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 9 ∣ p - 1 := factor0
  have joined1 : 36 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 9 4) joined0 factor1
  have joined2 : 468 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 36 13) joined1 factor2
  have joined3 : 3276 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 468 7) joined2 factor3
  exact joined3

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra184 : Nat.Prime 47392381 := by
  refine cubicPrime (F := 1044) (S := 503)
    (P := 43) (t := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 29 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 47392381) (a := 3) (r := 5715218)
      (u := 33167901) (v := 3999836) (by decide +kernel) certPrime4
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 26) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 21) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 3 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 47392381) (a := 3) (r := 38384718)
      (u := 18800014) (v := 15226777) (by decide +kernel) certPrime1
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 26) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 24) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 2 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 47392381) (a := 2) (r := 47392380)
      (u := 23696190) (v := 23696189) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 26) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 25) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 29 ∣ p - 1 := factor0
  have joined1 : 261 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 29 9) joined0 factor1
  have joined2 : 1044 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 261 4) joined1 factor2
  exact joined2

private lemma primeExtra186 : Nat.Prime 1381 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra185 : Nat.Prime 34110701 := by
  refine prime_of_all_dvd_sub_one (F := 104956)
    (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 19 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 34110701) (a := 3) (r := 31770330)
      (u := 18865889) (v := 17571480) (by decide +kernel) certPrime3
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 26) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 21) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 2 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 34110701) (a := 2) (r := 34110700)
      (u := 17055350) (v := 17055349) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 26) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 25) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor2 : 1381 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 34110701) (a := 3) (r := 4118971)
      (u := 22022713) (v := 2659309) (by decide +kernel) primeExtra186
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 26) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 15) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 19 ∣ p - 1 := factor0
  have joined1 : 76 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 19 4) joined0 factor1
  have joined2 : 104956 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 76 1381) joined1 factor2
  exact joined2

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra187 : Nat.Prime 7416361 := by
  refine cubicPrime (F := 243) (S := 145)
    (P := 125) (t := 2)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 3 ^ 5 ∣ p - 1 :=
    pocklington_step (n := 7416361) (a := 3) (r := 7206419)
      (u := 69980) (v := 67999) (by decide +kernel) certPrime1
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 23) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 22) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 243 ∣ p - 1 := factor0
  exact joined0

private lemma primeExtra189 : Nat.Prime 53 := by norm_num

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra188 : Nat.Prime 5305301 := by
  refine cubicPrime (F := 212) (S := 9)
    (P := 118) (t := 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 2 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 5305301) (a := 2) (r := 5305300)
      (u := 2652650) (v := 2652649) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 23) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 22) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 53 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 5305301) (a := 3) (r := 4728320)
      (u := 2542146) (v := 2265673) (by decide +kernel) primeExtra189
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 23) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 17) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 4 ∣ p - 1 := factor0
  have joined1 : 212 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 4 53) joined0 factor1
  exact joined1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra190 : Nat.Prime 666901 := by
  refine cubicPrime (F := 513) (S := 274)
    (P := 2) (t := 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 3 ^ 3 ∣ p - 1 :=
    pocklington_step (n := 666901) (a := 3) (r := 345720)
      (u := 329360) (v := 170739) (by decide +kernel) certPrime1
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 20) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 18) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 19 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 666901) (a := 3) (r := 200236)
      (u := 597255) (v := 179324) (by decide +kernel) certPrime3
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 20) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 16) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 27 ∣ p - 1 := factor0
  have joined1 : 513 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 27 19) joined0 factor1
  exact joined1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra191 : Nat.Prime 500501 := by
  refine cubicPrime (F := 500) (S := 1)
    (P := 2) (t := 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 2 ^ 2 ∣ p - 1 :=
    pocklington_step (n := 500501) (a := 2) (r := 500500)
      (u := 250250) (v := 250249) (by decide +kernel) certPrime0
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 19) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 18) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have factor1 : 5 ^ 3 ∣ p - 1 :=
    pocklington_step (n := 500501) (a := 5) (r := 220357)
      (u := 338344) (v := 148963) (by decide +kernel) primeExtra135
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 19) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 17) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 4 ∣ p - 1 := factor0
  have joined1 : 500 ∣ p - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 4 125) joined0 factor1
  exact joined1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma primeExtra192 : Nat.Prime 268501 := by
  refine cubicPrime (F := 179) (S := 68)
    (P := 8) (t := 3)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_
  intro p hp hpn
  have factor0 : 179 ^ 1 ∣ p - 1 :=
    pocklington_step (n := 268501) (a := 3) (r := 153973)
      (u := 91361) (v := 52391) (by decide +kernel) certPrime11
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 19) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 11) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have joined0 : 179 ∣ p - 1 := factor0
  exact joined0

private def candidate : ℕ := 194330184252122018442256255086958626932898171037356266624558633937058299465538142927122323238576828938481477823518944368775664833785040305784465910054205531838776569498482945479714154753453284464311853588660909563521133401437281331671014674625070595945059735010792605372045136030802234037817523091544077427812860787335596964043723268314584204371385260101257646054814721432512153137349518689696819297072974962825093945082602448149209820841554165109983475129131086895908086258188315908045410157997514468627402010352691901226336903043867088935999648010471581347225103414257636370394936495146105016187725748845994081788653367113044439697212267929578583283236250023077712592649629282626077416518586583811913186167168778541171338740783704345326220371845234191417632503625667589499630265791589462469912781971783920368446862309455940439106080572698290407712697167932282228313681788840403866873800593004153933188740423233600718933113174923124417696810226268583766370897109614674567796486568106278549186413790632908295306920235412673766111040818677554469264257788891116294568094469219809241346051278467300555690921873260760030294475413013842503136739461430408020032757968460766383396914934313548730229702834149279373607785676863288619486302228665272492265612714915378117903187782167311841088278853306590619787682590258890752651575146926576082311581656683688005543805083909930090499
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma candidate_eq : candidate = 2 ^ 4552 + 3 := by
  rw [twoPow_eq_shiftLeft]
  decide +kernel
private def pellPoint : ℕ × ℕ := (candidate - 3, candidate - 2)

private lemma pellNorm : (toQuad candidate 2 pellPoint).norm = 1 := by
  have heq : (pellPoint.1 * pellPoint.1) % candidate =
      (2 * pellPoint.2 * pellPoint.2 + 1) % candidate := by decide +kernel
  have h := congrArg (fun x : ℕ => (x : ZMod candidate)) heq
  simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h
  exact sub_eq_iff_eq_add.mpr h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellFull : (toQuad candidate 2 pellPoint) ^ (candidate + 1) = 1 := by
  rw [← quadPow_spec candidate 2 pellPoint 4554 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel), ← toQuad_one]
  exact congrArg (toQuad candidate 2)
    (show quadPow candidate 2 pellPoint 4554 (candidate + 1) = (1, 0) by decide +kernel)

private def imag0 : ℕ := 9720069917863634147109780628446013233122200375516322224638611006430682306526918120717689036533674464767883985741726773562477129615949305369210083342676688827619913239830097076915446585664685115878071403491462306027682445587256414481238935723541087182949208057898682750193210798917561089884243768766828062416683936098223016218501170424726411074757874139800770845880708693963533427954718043081385835075686860487489311724972163346988997466240908312737137404079173592890067906936389231482448043165118784292653121423916821899140933668318281608079913818890041529215905851131925719654517898447098974605872965575384766340366960139891862800724327579048020389185807765357727939574820190389748404494641601053148659422467016348712361565855770530608307196770488333525332240397248624397100513107165346142831744221188347826906413937419389759239843522105504756336464921652999314383998894585904558856995298955403324032012003015102965937626505371320974949470691523413733694331755120861316596883336165065397611791237089140475156069898744319477283083713017127569116756820171805655129516075643355667265048162185686404250385842884964595693457803211677664587204596263830062969012307115465588045764542077022029994834284946851818373438373897508055779325542279433801419353205560885667768962137461849368214958387171936265541778358999178095804335075989523366154645216790786643382112462941957781881
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart0 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 1093)).im =
      (imag0 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4542 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag1 : ℕ := 17560108884507373088896009810272243702300608053851721320555832725638545378911224080837440148886208098141012550353196700039345155388154748785539953081036561587051639703167377838422391935461458733884489752698962940953370881734432558451256838854488152531801857513263444072506383159127775432748500874233944615366875615372302031272626510050218357342666788171945284414149857116942526300853631830132486993681867010231909000100255607509078969825238424036744541273042235950458197896100422876722079358442351912295608402567210094158644970528292520411588703488966414476973177620028915726778367649565358424395615817374992729264750570613358022928020180723875106499805267098791456423637420318986741591823981985247119553258759956428350751749096171178963292113748062537646608603765835811233698129320309600511486897058736347873882778701610193669456653616573701235308414907229290046159398627295005206476840858066434060531740078680259340778202902865153806165017307348644742122975276399203993075831667071362023652064824358726409903355982767436541747061075509040279552555064085319159126717580343760239603635652756728281307539931114349529460937361501765182795511424960626666333378949785514718147117346805121595251203718800245062726946198758561473357792717477499732448183613450187624401120225983922150333407825191187022900379862491657968872957797995501876203277900889008749814091642969562459340
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart1 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 51481)).im =
      (imag1 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4537 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag2 : ℕ := 169563583722794953099465144744553222762186347384001732220142181405799575231435317264797852148665697511489648812116110448433993987174386380591053825875884863175042422530902487574186072665519688941899315411437817035923815127161433038225372691799257319101289694576122410201973518805422874065822415686116250040175490753155403618464899138226409044511825963316710271020129916203653345191699598785259144467830624440585886768152744082360184047381899189604627656895759595807971942010653731994289067659162359576683806065680346183120741131571776344297091314254806698862459396758565172791455505445840743081285819886962689162008381168886455515627994148687513816005243778749718522783251731626783825228871771949136417511625089598414427170987415653002739216058047169545917561612736674806177099769355036956031794224833379696863342924407075599442338770119209867323309390869651580764391349543566056516346183012315416782308716896424702067197808490016753798586614238637826467181645081547137580831380269721124316761951143604318311000951474643477135709238497527408006741096909330688896324742816042475068790551720718574642253411275654844571452803051298136536648302166468666709646199756964229700072557588208505237475594660363948988147036102819293498669047574371763478688948396250876155443266080567786342200620619652588728773454466661800257757238211622753276085064064606558651794241129722929488221
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart2 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 8101)).im =
      (imag2 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4540 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag3 : ℕ := 128382459777235238532929895524644232757005200747403496580268918437303716690541968399433607897196634766832839152136491808237778873209637590509644530020103719748920048929087988560323257068256343012596777961483171285777056506139930808889847438198129506519830117698457747099240232807963622512740027895382383250765103894680839391301800334430775820121868976054470940210150371206804579266334350863542120754968646986777483539832493053151291638503861600934374836808743505306594514803101911396705011649708899938029024902934640514175802494613546258298504836590429272159475590585241546036098180956176780052275157174942045288253944033870175140714117143808953379563900859176898551363705301101159953655792378255273056541482598333982306541109481974605296858025066254837948170964279709006631594045782961213448705946240636805314824469113739748720449056732860206559728419034817380093560683055045601214359664586641001732687895508290953890632551353532215555050790124040781787740164275429265997350355170814439194064549692010328404040284971175445464257986611490958486097869775767405090077729748803713912348916947089238684868625431039188810352496554529259867088909401332079323159952659886854273845104924905933124873038156826891347552510758513560029633877346995071565210287496591777278045505099777965425261002150975980143873680868897844027890306845327157146036955285596619297585503823519075159675
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart3 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 4733)).im =
      (imag3 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4540 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag4 : ℕ := 55840398413847399597941242523322239241633720296586746548797633217240119814076612277278902053597275840867336848457786696848332933359155893509434873655128327145327000435722647786140458700747240170653602256587303272076926982252060731160400099260649028622754766334874730718823916903271842973395799263575373511664344568291120805863437800363897982340280948535867848653725928923129740789292460020234536079808957579421301283205809236957074401160470717199226929101292014866058198013513209807996375001457052456310097407207692126971186240037873800332972661517285281118320232236617888250909270165329908155169941164240126338210484627020191579131701337308322949533857642698920986186767604114543470687175758603368289455732133852092577105984768750974396987055369399082737479638369043437460278133235176021832331078208622485881892304693528363172336762793944924442088321264471162500207833410915923951183654564184979089440142396992136908153521963643466431760215849727061531557035739568109954832837702396503196664787059270898427567991675780684770896308709910164532351741499491701449795112313731254179289252670335702103887382514378158048825561379433640352639881851122866532749651266272494393641670997525101013465895215255983838305705518564735668231742015688387758030916135011891858404651189622757511241017406847827667835973702166455754827066757889623257382199594049971601091248093449665817117
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart4 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 1613)).im =
      (imag4 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4542 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag5 : ℕ := 151934866731623956918080367014249879080032733698774518678077326283683143102746118764030584300865541903384431193057334750157325203455173633116219728791388656675413789340920608706247049869708956973678973209985724371560022975105104787151259269469503622677391516854624651526960190649496435598872489963309460510811014015206940692019559012115583780796586706159276932088571070037844891978199541557973162963822110063399854451633815552970768880333487336712245573475585239745169921809433701262113218391955396301193226048446900163530953765577403420273932542847793294872426654011580283673956607294375428768044317947526279435863458537353781285836563882635089154941262363584864449407335197926674978548962444734617803000087917993540569308023614242161148473408412516496122494017338036554988938433818932440193647200431802735534332618394761508760892396327492589792700993589204429530887006732243370651657036059370001668894243557632676130075686200048722357548507471400072187154405689324265347639026735144756932412497239542424571452148874376605964240638325583772561595736277750730787306538497454458143955928209153830321399751191880049302739672573427275062995956989778977634647772311204303169871366869597040069792051543125560033988149098558506517957819385565192682001380415228482182211927192710762259193826047637450004727826092114943637779422255668116681374391342308819992438389835113233680801
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart5 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 1301)).im =
      (imag5 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4542 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag6 : ℕ := 51906415230338519442033265056515396654817306876642201277870247437447688712192622974288003477528307966461567789981534463229039824915695032261730522842574604052780177656673527532978657779883996807482572250441006407417148513718376731259930147744732282305664354594268002295365564350367994368011232697434162956223723187191323665625541335688330720348151702975958936573197744439213397809196677013004019141397631245742477863101382287713484626583482116180712305301557970776779305289122211755136622623766837917171371110140202083787166193891659135529917836120139044718779813834760073638459609992842564612901074749089872759090464094650329887562688334839494588581859114593378815105565796288669668166757605301670966140528042989280572270581456441646212278670395885140471591545593024767208237729569468706416444480019069013883038175377648939230877089856480064518122435111429648155432587796344047660972648219938420642113445333433778853824620585287975143234863421993290249211442986183458738369804069156008053225730122830533232474287531058271021706631699680464948836850844788979645525075969306216696436922158612327384087608040762171518888945565674820576739133806073850612227478962572354804358854129552483904559436870395596378903728666267564673099813864004817815417614577765289572561351033217151993416758508655710778147092647686424528710346523040914475970882611680199895864318367250900628501
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart6 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 701)).im =
      (imag6 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4543 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag7 : ℕ := 185278155259891606995578412548758211300145828878651150047172781012915155287916324782215711770642375877135293713574261973955743550216380290144873344502046977376654514796861396048882148455698850791487541821820056155905659733265099894569772614684292803546708168055748082458335458511937609492412056809521327733472345977107885237161989726473164325126837835958958266738104022801989504290695076423185182301999734102659743800473399109883853467232246949501119415845193417173771765569411441017393978044173273491950165654100033830890845357684531537886220143501150181234006565056737298125734783444700483146943185957454859093453341605320932916961575310064908451495506381467266033444812915256122086011699930328760242776195845312786674457253240767892026344258506107683231188110451422844238098992774925742452157711698384823486876751057852811645928465400592243206671566827249872335970533913184932322989959233708391907620396076053452109078295336327436607706530100501726903995666635466046163501385332837037023534688589667780373512560426688913091249478759784290871426010297167855272077712361711507876544955181879786549541601851651193883415192865552293711110105144052592095321117932052587555223419723378636895227448072428765816632299475776610907760682672096128978845942280831329852696313896267036997770605466275090609241880132958703794371028980329114111068850232828495464454486081764429333189
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart7 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 521)).im =
      (imag7 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4543 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag8 : ℕ := 134512283008660799430190528557938557528526609770983109369228509478753898495687435463384407803190132203929117204146394815790243345867584259188205997217232277047698866561739484590391218107478447717840107432402154180110072940107002971752880137470543102283264197865203485612072699915883603979379089381140302680234301380985867376847988988651444771575234274381281032543585973407191355703763978319092211303364406449205968344824698951758433172800568491052789645238752900763752297642714110302020940756772228402938466861020164253607681489148397962317791372831611393464021831164901740202629465840903387971362658367271944153407682060795962019140271176582174123174725392624536709085690882422972017207017872615633325450055787986082416422293233277425281633172681718436153286160062307985646874522024336649283791241667125889762893200421588007892810067714315132049839670800320637266835373711300110517834946931432203139317278395268110051610153077179940875450447308578212366520874083213172623320563679734799939900300590942649291811349512534561158854842427017979813021130627735913578064584016337314958303031974798248611456787788385063262260802415658720828926085533666417145215471156702706574919807269792260900474827869459209739629842615442524094020003130256318535674477692503209085248414880560198588734327378725047788981853585776602956756935010939223113310824484813216131639848068361653906928
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart8 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 89295869413431533471180244960220417186167213322759001)).im =
      (imag8 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4377 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag9 : ℕ := 112791857709929780058831474056107392974876736966594233370344082589904976984482379743626419755522651760007544067100624327682738708690935298535733744690347066466654666293929003745941365889582440867640699553568797799791059254081964228889755530163835049754872212750087283891372538649947055994139695420385900807097920644003480247995650997192367016907519262281441835008289986073386199128047527343275360689339681225431508736892582827242003752156875894420990753175777779393634890033174418343188138955974684471697680698196419751115398293236759950297279617863902146219501226716755921795297135001565281592768109329168656682292370318903938462291914776998079245658037141711071599589390295700716594629359306462177864012387642704750744411894945623346463425555669404374034428567148317714577164633057651340260342825227262941917191280667005286896432426394181289032056358202575592623032979671363719131019552990329555732843324095939310693334153638783343323892158865360658803972548596152661084906396589561447150745359352264052241777821598678284084963695588555265898429024243232368407873965938568009131648115497680784559407292450660862774022436729160545349067634380607540763559623686727462243975369985089729846619751853584276265193782132690761975551293121080922333510186245404393770108113357442023703613707919339687996875969009942753289114879173298551358683254864517727188903974069934497194112
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart9 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 1038213793447841940908293355871461401)).im =
      (imag9 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4433 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag10 : ℕ := 102156578752934672797767806498845306025297666810204619826974071635567847562247479339654348482675988781743936828569285856172642756095943432674790114485893921922324462618860245108162691419121719763441803220749716741270845020206668723397589709021891460211030786131515608851434999930584969979796118221347540500202840736592781205735556205390704138903206429005464569578365484206292231468660086423326024863053353870900868265461987016609645813562521750506964459085174395376509103474928707127683631373085504250797444906935061660160496938657350697948522087616774239909268856117487221949582437419149176687621250392451045362249145873555583539252185581195931843536602557555223818245062144331375605006285337324884695538483160037267178726485307948930493259466109814207811032134741846491594682930296349128574317589617713414680507530050543772590601776845604144642791057549241735335127135547792617365767292037308711300761954025163794385216684098560557940771765321167076374014298039507977891157429570379391376004010212306794362607931527346216646055880418992840019741763033188073433421640491546207830120920696700656101231610941646839265577049206872105304918922569705465277165393780711355445103636795870725419632755193648896053329735785751217420979015313070853259779380822662691479020696308925177352568960138801365813979675172236744459542974817122913293882721610157557303605698160492470938995
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart10 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 276505365946489396265921196884370221)).im =
      (imag10 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4435 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag11 : ℕ := 166778808666413783815075855574910953502812809550133967842148121076390416770028758527016545086134062630434224475755550567375847701669842030314590536306381022567233626860259339448018188680239008093397588304151315344492818539498454256493165727261009526546238813001616528777418991019408992367872530254595410843174810365825401990045119483680735147333667216358182406700488308207186285715235271889163426820319686710167869906869851530701803381594403332798548455272711645204840780301973266251270111487153134860139861020078562510669134730045496758053658601410051268834028068576858346196543311913187567062373263514895121845932460450852997794112891746623794856775126867960984473521213439392044295929502820965135901951440958520064135177597620342923166475721044077866891669563085399823257735105081063158306578715036722749619266087500614737430098887150749982617668543505924974204547871239485698842832224976748878048174862634023972408923247077221159903636606509623026047508333328496723515660098720939647411291748437108123393357483467331495251267067678771056344170701114656121816996438300214470743057188536413297666548147128775466014854964747591108428920313393913399175059000880570788746047766142852731083353674018015014414419929139283380397597616740153320208718977018739486633609516019358094361418405301703879274743016043925435058077833489822232500271105020745967138842254605567460829237
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart11 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 6778614929254022814753212468146501)).im =
      (imag11 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4440 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag12 : ℕ := 23620021880527822711128260353489987025892332595525390780386182550803790712735951481714176164018101121617881929733335045866123877406967623661863094912557444144587665342396086490660542186695876080097283803834990596755367053099028793993489307328318192370460401461625920874818869120523418111527539281799073393336223648326187133726664866774562968898731785129784567482421446344150101611764872385900410139818862373588583458921462054172324884462334796686204073889206334138957652454281163124820084468091434621062336400380410650124097734495762438402041177860090394848439395352296128607949179597240156626216797864076352079677709147102161492415665868096240555420653966836956285741461193314812731964754128066157923434060450135255724699334066035560548885785883878023981615663084718267351459501011376912126997730368473803484149560035991228724067393119598171816463800668879359237135552922050826391534510612242811513880514317899185321793563827987871106686846622922854720747686406448849531511323955316811375094308472620916683575200695557671940107762409504848926973996016906626723716086633767944520721501393680458838483054500939694106004573828463655676702494786509288858819315607829993372071353196541855746161391721455614394343170135086747074367724784200117173077893057981852890916722464008817316419769429100188720418245060335236587935559262428082536493739326707297137587151684860784826775
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart12 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 2430065924693517198550322751963101)).im =
      (imag12 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4442 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag13 : ℕ := 88253520751515557973489397681902437737096328220077538051669678839250003059052617954489512006034385139130474960793584136149103164715441074242547638194809949038136453428259963608676696400430474449158881922695069963520739042013906566111716967393091890311339147858512359780680760886903863841085297889081752412948465394638175560746920912858130320010528045663435810190531794097847875793133868741214442473267025209709633102909185536265905461857855386295075736268101103422611450706548686991351576733978003953831025015003637367683374088341191090059431103469205896014015114745340301257902449162694780790917324214774199401739930918220522477356645781381443773527138145726636640260310793866393626994066409142765036426227922971638065748025915748859803857467329318484653155274114186097031615965355273337985621331376504654384506543655488192907150850299645385155915963241886462956540372145409035975180657340909009304582188725108672727687102209567797054280310931131341012665331553623421411811614957960119914867679757148087314376502229105159325563534748325425002449668722630835684900737094829003975270391358889585466054702260116347007385104547788289428229376170303095764824429183779671271209369198362099369530462326383422241651504182993464979706438163836936682121475523380303962566687117122769811667877806231103861924859490819645125230473338035717975408171050106595915004221314707466803471
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart13 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 667410374883859254051810171126401)).im =
      (imag13 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4443 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag14 : ℕ := 46975333473426686037684017440227182500677905732991339648573686849308129971654327069060844810867740556016781479455167712399664886246654735291497106741475104213653822728988001118997635960803040134248685896557771466504280213432293033482849201737138662634668525769846214092029508023309661650207129218726965278168531739763336130082969472775649125675420385383778754382385343261652612331200360021677166058673437697180654383996293300256428841865458692582656278082272129894194417806701650666582216829998954514171866918037430428299877642051094379113578091323591717488824421171317270437826194818183184839016515663191169998570213686144320480354100779517276165491155022783708798611948380664948459735253698871843850356881792450095985402743829988943061610286916909840348258840077662168467683275991321995612381239779022551862460153400609434920026209342005964392096290142545113114541767287628050957568457433975204704069260348847334119785425147300843772774162004682829250316985143074402956521811595133411701381636158193685983819947351617311841999182692338951409053515788531253230990196539639375656259533066783731524948588090570466184380285629697431980587668078519112275268808027292574288206388577419939575074774236140346591240273157494762421125538636432669165262746060937066117622177018165290388234161342617566563229625683007510089216161029299351223431053043111912399827153893525448585651
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart14 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 139864810400361867053688001)).im =
      (imag14 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4466 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag15 : ℕ := 54232254663334200396670812069226475403515943584441606635748159544504894272021042321225837589814806430701551421828628376874200464215467314206155432418770908936903596057357180734289757560170591496304510820316378729680992931058520209396902831107379794843416360294526695026871459524459676210322956864867604529235229399398586676108386094551545887510368855049565261478347860136697200563497564618764066353111673319533519047668222600639330159769312703418711467262617848983911575826263695674517561653914667445708320020941111164520632906523189992277589863966931586043952065009659553768089959124255241641103313085467905772949496691137941477190234878257156361052310881088634437989263103835642942329287461440725720179906896363674945871824960473590918116015218952948158947059249924146342160471084782367547187909303986634036901182884669117496283177338082347377768931077111806569970348709384180379969105614566945042764341394929403807499788322104611042310894889222686856478426004720846722028905912085374938546859572464505265912439806072474614453395741859525940833571641850397793214807653050204291185237264497322772274937428466937273217838489963113060154353721690231606833322440498389808400712002057525330258925686669186878398768152846793657108518779228355245633853788438470206710920708145175069569520061417998577474394506392494509871277347231479130770849513536256812778827877738609958454
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart15 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 556338525912325157)).im =
      (imag15 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4494 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag16 : ℕ := 99760853676278105153321201960073602743956620792502957570783125261766747742601116981522663660302728950572207618187415651455195956762398931058122978113035280362381062688712361882487465739855807223376653258982110038625168431932948050355608623731879849633630389780872127065522758419293192275733203914631651587255870691324204978946287756242435214772221194319628966117560636742829426322378461036817632043601357797654908200606654679705048311499410745276880135058087041059604332425766950654884587274336888081138346231994482642588293354921470767855678973285374398336479875842678700990588243200414627985059944459452179911346587326016260714894300291835812926010375953061212065593051361466533335631789359338374193523077129355409157684735662669813795849912082193481900227595556252095315672153051153516118775367245238138802072047649759411844000345936277918782212583929992197593908018263052875600779825806325495935254834305647215603110711884058051263749641648317414970696097702054190579147267997452115907202489561884012428344749001175195193488723715749564136241591938680796693766708002908916440023820535670399947999805820033531580168302224077640108221101979667208187619911012651148442247213047810807956914248934223137984890743335242812313762812141498304797943971818905494243071855677154982204563094650892504293895564387757030582467249850194472134953128095337458240051964262072913509234
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart16 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 12997501575909761)).im =
      (imag16 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4499 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag17 : ℕ := 73992325646075225650407407584356437325690523826745036964097003106820884033654007813716877369438401597442074346015240552004718127815383055688914061736949224222060897372615683710455627836764991596908527892533661667632743662188336246134113798175017307934332256570554181154128575054858330077970615464419442329247474712091741450111847806392272554036404235665805201242409256440853741015618355849955978251256781280843287899665784445120570479629719465858880908003276902607231765197594333582551878113640219819382828235105254273859772572429841906269573298740382196130690111748568991918529513522851274756534257673122011520609755571476788395682000600774000322767707781253236992259773791205796573706493224809143515765339804682640890308345512437572076866529638605885679797305571094284371940210595301191085910591286178672379499868642688459215100882413307063990531836900068264362870206785092699132866633244462004739638882843357770713018170372656736041631843387869935458228474410688850039977616902330409653971810014045740863844452746577381584004031068788378844558828640148958965546479210716934153320016379157193346317251133496724005029960008402620932546860946414125850716471027682114653868187008115350773506237617656561716279456421498514799775860737754217051735618365000349973818889730230002168189197603002230254691332772021787746127941474203993279444427029667252298642585164269026206547
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart17 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 8861085190774909)).im =
      (imag17 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4500 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag18 : ℕ := 104402933238588121936243531012949509039287236289434856431907228042139502356754683528163032551287949873427553235210051118047142138240833694741988151423912277829793437230818011666712249733372082870356524326161636081210386008423185416974751731803631086650822276611040460484869088467835159197550292915447987396635338649667288867154512968313473367495674380757298760044665047667101675370818051106692892030473407690107860551035683354135530557875947893873447551966509369323903472461028796133583971747366597281783371404686136585694164414918405091953580479323084552790221880875376918185526240705195726991664339617859322315007829292463815058089580885182378308328451004364284819106794384722852378885145539922506571281081878813106572910730154918302061146233159122833456851337347029603827360505419654999073909535536073279269447254567904723757226611025952866495356109708426080075210982889200688219254605407323746456890568917147154207925708802484109477292951190474469095016910731735235217686640213997400123793468486040329252383241335709482198951617732991556905069195203320133213980363159943113386664657189092312765034184735978146554588920247218681494258404338364732518608484513936673364112661904840805060557111093807960084320867861182235356438426035630628585087214251371829899633918531359830314989442002849599918906748626360487506255944705826601642111484078059497756576298608529954467607
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart18 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 504360902692921)).im =
      (imag18 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4504 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag19 : ℕ := 179711549594951964346447784354671063330611900389506300188774285013365339994910743480275589625679670165137713950606323872404160689713729733834769950389845154058984382783749374157043350135406721575368657530884702702878885149401325454011061211751143013561224300540629318685324614424130643272333307843712211058871505598892417334272133762062655762195343832623023176817038660365081780679530742285941467646090156998384843480168183457973504666656204732163641331272154678350166681461769420936333974980831241249549511497536388935673532358732215453612307382898597040484998765441566390073279865745209032845823397036158961470539930000775283472578312104989177174957807523659086461305000188146295707271014670759363793533529370097284699917844921931240675887231298225530019723668247691085878430764508932500697848707152943223447042137799876640576794485251968793763448644324491930593154335909406704381683666424448482636906528993034489496565349844225771255791434795339356074619401087200318460744253767226338738490779008585883806825690614790657277465993316522756077911478476626849323571529602055073324809449501513720362731106545831953481723435312790602853635987043230171621726579495692899270900307496062506227236525908974836069036254284807617075578701883622812442184467791012805034706214543546125022210764463636538598729797927391339568198104441737385573652264856785195365468589341079053246405
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart19 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 108140989558681)).im =
      (imag19 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4506 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag20 : ℕ := 128099675188008847890628689869474606461337304540318340317395315175397376692143709706816737167112307741996907039364984079531680597765074510407882043444886262755551459440476343439769352178626591751390564370860312720927356889525525586570415462447620629197536293792031512693683192354974503862095239051500633444104587197297453783073453989441489621443672815044733525125136400650226627586317300237082821837592126201747984244600954459780800398339219856301611178778105568083466596654764095229264529348395802699741446312866525693056698527710816252148809004874700734185018952133869838211779860733713240274486570624551977743546359826779339768700475269303317510880506558093120847225811445591731812579756734308637776665399695099231307970181716219118684227932747623787933612762649234352413554165905585364584234272413284941368684050876371731181613102358278904976126215851324428054709797233581782381351954856075787454663239744686246667457073968018121124294091456622875924961422315004504586151727481975579804790925579794237994977404639079937864938712389600129115263955551826465548042644448705538397269747086148240584781112932847905466574907843557808076227713418394964738629259006768915902527051887060736485561559954531168834274340571020869971236722907951336751391006424938358017645491203355092231197642134723835514270972485476465481378319061883818991134620129750110673870544725877847352161
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart20 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 2892634981601)).im =
      (imag20 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4511 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag21 : ℕ := 187100785575590768823505821361346482245630803345331040296234834286905175053582298454594392055590184718472974037107492709385773991354156775663533874180713629461086612777823827581789234772067578707315119182184597327158684249417860920185507027143008271748051440034529479261756658915358890651653007496573560694937352205594372405670727665158988015610247998672718634609316583396426218144520865209601882350618550273237117275010638823395440530521597909537290020500034862475569717617834876586502801832111000849599063978168352661820916170819266295347652572081526029778227748257654637888840756125669147998361585982876048342675082913927813856095681839185653801697391542709439031145175886659369948452295276927092790535254865513501853815360168830123233954460144436636930151938693266533911959409717984348960846434777776328270232911405174480248240309546348151605224661480556824345927562250582098754984473168292924357763747996035082274757334495632870254734211582228719556736682406170767255015438589229308518754660559160928475582283520378950822216877060547987512420008966394265204963829904159747732684335487581670060762226963189867332705890646940784918005730068184538122031731875176716961075873199833214171246217434735188466724246964683602013561254722163879324405379643786037071969839881521724477485769696821020080754353922115295233215495164185374975857023887764593609468871695091873242496
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart21 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 17812009801)).im =
      (imag21 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4518 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag22 : ℕ := 107301587478541391341530844184862574000309777391295524438366358741345549662735896183838665824713318053975408923047405080529111079305095031213443552255290693600121808601678454252495393167256485783048278928165152086359080690328321750835509352871927912043244295382361204621462666894029435812139737136117596814772737226339190361604385172309732588522304568783331053372647549547606553047815704465669446380348746627320358768389008858106473321232051984132926706455897095079657579269846648118318297498567714214301989521226790437256481031737772886363812807014155671278687761929077035470474449619136200806034546325458292137605643545281050105666359863203981233964606650961937128745677349429587111379759005947556172456298321660369161145322837208081574322349530114004721562409973895402772410699987874819898954303186085124532781478314174281848474236015439258677010032602453439548567858796590796595363529345681641247872663370544301068136905209912552679264284975661761983585611326379272899214077522770814102369667540139340298923448355188669000825767420769040615969876948007015422774246554190164183540389616552761180099191896361876420785514494198506875803157809527631577484735717302202364261316643167860155928622261891463124610832024315720704266980003342870274051331833255633141176077566866432298452641571227811801431464958349502432876415479406701340562125387127373961280761256740942519157
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart22 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 2273429341)).im =
      (imag22 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4521 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag23 : ℕ := 18025940322499315269723521384818332525197924914802890151348588160616743355719990936566576343477679989903550316776231387682333429052223798225229484970368880103956137250695667694759988509430092856384826308690247926085149644526506113883556879802336325124910378252868741292259949668069621198769259430312943821815470998112537472541123541112478008454966275543762778142605819066143977106474895886061425442216936701628181497296474028288955314534341709304117146898761467688966243691106993505299741326315652925215983376855710576345295665867948248111380426175598123333177028431859236707471941506193952940280454313719814655224011843415481034860758332592134565081551604005184358096241642133610875718331850227866713523831786989286969099673032063101739006202922780202848763935767284592719502574451531204429778937973225457451840229292767616073571649829982778939918628174362827415270324447470620108946114222651330823849711155040395201134732293605458158972818898731565054522924207550376378440684315202226475961357085581772854990218646472557286297260298354329675304876976746295177393933250825820960961244804169793245414761213985346930363988043984196494329494829302259402279664644524931841602525431814985991941311720441378717556903434184250565122056885849779407053023766227147797201453378791841983925386391258554229394296088981467426664174789591088067533987256289533818815916037280621727299
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart23 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 47392381)).im =
      (imag23 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4527 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag24 : ℕ := 143911345536998958209455632735371702322723562605534788424178310767678736179033950427826106493917239339356328774278321794188031024147480670941264366644858339923092013093951124501264597792797665929676482781777913955000951958173352309886725440234006297599457230460853111661356250805045275561462676900983318105149290198688944944608772537040825479327055743743409230589892437216595400708903083822799321901582424749646202242368542952038188152475612753022070778675360399892426000293269863315237024578226733222365226787357589116733052173469793778119753514854108350007253876697867274053397755401338715582396070034095042048003509166596239154056600507875623041222402288467868009656863983985101268209894344183279453787923441543445699908748843609183848801130706688522224223762734902054409817996279893306478225365310564358368882314388578453279977735149134661989222589637623172794741031927146641970408545376269047837522158491586727732336904007661606867903515421389176108291640059149277502473363951696791938326720312275650589706139547399399109141757223558041098768735768996055479115992647701861304622420458144072098542731630924530573066792771852086381422366352227165387009195975960099986787547652722702371209728824575942620173437209835002624106628084088135461978805545383274584612742685575260167876920028642314557261886321880303771888245837435133393195679393580769149830216437916936153755
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart24 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 34110701)).im =
      (imag24 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4527 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag25 : ℕ := 126974141703809113196613053634312943707710483742073109958558145561718431945018143480017618454351143517643385822209726274939024736311045652856090333054561262058413347556417965416047467807823267128922116567881606467348446692212765871918041987016061701892266234437429670396521766816086992594705408649582146059066122602437353830173954447079609743802375756313759781949398410757414315783190534109255994807511455847270720049758979921678984072299206080647203247089689325203319539449609742814441468940156130362973414223816751358840909827413802460870783604733354451837540807736757100322680115131959251734650778361587262797760342058720233176445077474131754022774780066104960296336866178340095427982041885289989080427440690938303631788611660334353915655986136045782063898502229940554688141527702570426459524531644680498718778304375848636473072058867078706613960547730631294123894462120145562956053186493745392061385485855505644573483881693268019217771556208274777838625984968174433753228456943702212330190159585792887185428377919251513630544872129632186948935921938866727582743986595620380520815621421631630371904130238403785572218002145882138604504811517929499341097715443008951585903990599358937691498760395828994808811860612007988383024138416406147807991577002554060326146889944613015311441434873481513919228844157536690177463147391112447085279755649963549827790792357248053321474
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart25 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 7416361)).im =
      (imag25 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4530 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag26 : ℕ := 51388982803643499242526304567410009948870866586784493974362357737413541595557082408927380985907101735426395421063051426556604807833107458965212528739779697193205148111124094165100537150206260451035650061248241744959113208987619842691123062485441848114531611380735051604718513414943571077491605305543183151413083646436788712529732641365024510953543502604016526366237005880353619919764727763347965631112128235372536918738644905496592362889494461034319030037788226784174789585193974976780039791599739413971373861517577849782729878553061321867626825074839472480287613200366015551990938487625434285253071668970872546264795966223974989029303123418082901916949987903900035539030814640041721325878850663929365733846077011718771291128458289866241919645460971355751915059455392296267052053482123195540239183897589472585719562094896136380815096818962482423735711245352558294045380121085497666448414864202936453948313005567389806626716403237422814342841171162352365533586748190453197464238532080844834770142900388651088950743782755556385758149109943398448960875703614552251189113589573782365374212258493949898598818451013246136927718741633041623750088915322381588937029027814957667572162080374736679142969940439198071296988415661558649907661630158563247616458639186187094265003217625379818068318447797979533018107212290454479811653435491647717555802216154104510904252643838378867827
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart26 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 5305301)).im =
      (imag26 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4530 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag27 : ℕ := 168611145368551914509896408362464568435549585750453604981766329156484573966393445669076220527263054180041173802876636004254870998796667381936129874720130513723918937494551347613647866030502847342287819988987657667318907929059236581660919450243761325148608783127055029856889539618965565194056641307915106132424560612086140068992712737730491418346506821686792420539493762524137107440217910917456750326498881664938090405731179070541783308147291028514803772225003866155533625650261442849617964682822917492979565426607581600334917188714028435261731748524872871456140174294408224299752219484412564318883339818266573048076753990205341266244318113697948594245456267136231474422693310894581504104207956526607677222975171584323950941595334959516673150775771144898827659970745586014526533163529312703251947349147099160433635614788232112531002653324824812917264909297603230981229230379172809826253879231549784201924832757271402466144744246355937422724945941169101849674739880028222024095687608941053236346915293376051128330205411076089661571353664769529020954025287890132011785380608360728550184532064507337502317011044469181617020607659399431064235854862215002698579060830429036516708722754179282206736267766715862734819160667483826707591038908455144244645856475731139402893886755619393735586568836364298613049768640869719971492468903254158626408259690643268520677400469259620418414
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart27 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 666901)).im =
      (imag27 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4533 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag28 : ℕ := 110055867948006196198399413297405229338624580649748166733931283358885713515290491923598657046201081085516370349817256264945350939167470422531712650992965417696359247466370214865401898512202897082887410447514651092433618163714216605074140121434099744791982949008507235830750933558030485322987344281948133522981704608502901818841663073310048722535690527479109189321725154536152870631104228031638193593796315113015732780999987354126356242654334308479454200173669653871908486488042330326698679219670639929269249903410593118692388620464509131262279134290146711208322846812982469180512361468298485598620095953221940506878435471895628031530322311270547702395713706404528795608776962516539660395732402061821334560071460580363104288804385975146505229038138070955316361061675494246684681532738652587798054224231087066399411971077030345842299839026187269847314820079868478350606565683793638786518625721779428696386673773984942378667410051775365359811111907807969850834747336013547560556574933333516245070166033850711217596271798133636105771713673709081807513219036793433608546912107329508462240788411716361646959960400022545794151998111693139967445638471717404992815501905344773755800330020875073009923697361271588487604443043103492698668902054710474940957452101802043111414260457092644267353864270488413327175213014961343179308081018534991304796769037148707016761280741755036938053
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart28 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 500501)).im =
      (imag28 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4534 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

private def imag29 : ℕ := 190027191680360422699850181551914829019818916925892803460556717543840762119591826848597204691976183119356471267462030652291871070114740769574148557510734354490763641836060794694820622460107216420073333742614210410877185909989807175214178600084167406639674055829393044432973579793002784888881261298256744330039072801736192790103125317875236279499432933177424118821625127292102740833997181811030878031357971810928028177690974530255167529989391554847041417808380927057154114136731423213899331774619398698670528324014048449512440879117770896747867802605643183110751031866546235102279488624704864262979644111459053950109563289182431191765435191054499350670680592782506605215784055590654250584452963460508721029275186188164073763627322607933591911556294479626723508179580318122034506936476283480131026322119079292054164680485617528970481521780788854356114171046785113595567942267807024718932393340532248266772553917681374323025712859708323600779904563337548688503217895884509852398532740667816174790546992982511899431872627832666688464877664880131623768355870250023376060184891952116947364179513892837935981957507286212532251157071665131703984815061548807232750328978090490451642126591688423890466244665464602569317829348331248856978773667633811112588910201680043423521639505450685672454598682903496463087251098532368945921706339839526880737445232589652019489296216981407589960
set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma pellPart29 :
    ((toQuad candidate 2 pellPoint) ^ ((candidate + 1) / 268501)).im =
      (imag29 : ZMod candidate) := by
  rw [← quadPow_spec candidate 2 pellPoint 4534 _
    (by rw [twoPow_eq_shiftLeft]; decide +kernel)]
  change ((quadPow candidate 2 pellPoint _ _).2 : ZMod candidate) = _
  apply congrArg (fun x : ℕ => (x : ZMod candidate))
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma prime4552 : (2 ^ 4552 + 3).Prime := by
  rw [← candidate_eq]
  refine residueObstruction (A := 822483573029482582502791155518873) (B := 166237879343514098485073768278315035954350312585364129461255728329287430063759409436642850585835214791773458009671568359854295123887059852626651070026858944587757066165477770809981185465447461150711034231243071578595444910232461982887520581904433451912955013984588491222273592838299288231579819536573413432169173339666306583434231419793468226512305665085829129040072875472526844770236341942957628140877118552364471138309100333555593855653)
    (r := 85437803284535007931065881868416145463824476782451669081262697145394841373649996347199860879845525836564240472604742996496711726548497842682274642270145411080306693921554652548534465091253799792963057504423389044982015659374391339962431137179479666361005653505552161773410694061053514838769895387583309588740999506979048424502511153614070564708718343049209141263432020644448781531406100362116587710818089728338781265184475149459978553987061583649986217257754377990249359) (s := 1421291109970633089968323372602232064409286840971847049728566559100364905133342009146030961021113988383486754172991458716421624429308129532810021601459069031147023943661394585647782707634272227888755302474791773597680848606278897954759164133641825083534635549763452935662885932730960820773722927818840827677938719165058054623198376198196236144272952393829683248342959124238159954158690329848582215716378859658034068458052217256600881501397806411974095596757003983566060201610947242645807450069454735768405474090670651377151852143374484832832144437857807733254227702332092112436824744117118460082273032989800676636759865755446686838051037291857645576087678058561553153865010666373714226240630667333338397261170783595756841268756164785172311354500948312657312362099356484297602125830605795065620193384851029057331619380233294094376822141699286044139144566883503703130325735807869953491326054340050413060) (L := 10395031667652503626861982920631865764982399051683866765542675512727267262066499038076939567262174171803333715876627106817346930820343620929589310781257582893725529167635448763736498023429005453041772555783544715243877751273614398631675603542626408865269408252778092630023827620206732459612626697198291683020057248997943865587153210200452292005283197458750448385646309072234367637426051099664914780059636043228845018725701990046684)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  intro p hp hpn
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by
    intro h; rw [h] at hpn; exact (by decide +kernel : ¬ 2 ∣ candidate) hpn)
  have hpFact : Fact p.Prime := ⟨hp⟩
  have hTwo : ((2 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have h' := (Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp hdvd
    omega
  obtain ⟨E, hE, hnorm⟩ := normOneExponent hodd hTwo
  have factor0 : 822483573029482582502791155518873 ^ 1 ∣ p - 1 :=
    pocklington_step (n := candidate) (a := 2) (r := 124849146365680899597227765004036552726222330264653816607597279052685484957469504937742181521418427027536209886445198047516456008644420227975206961003975452848507910436757855708269084451512625627051222187961447551885025913053245905018267650619739228368843208375154569061241025830076887960875826634707692518938817148979721718251289620783367728840265736584743064883794267264461279793650925780370374120686284134857414384844757695283978423455074397487314934932405013672522926362560624310900980827618308611601263626870575512942505148114222027048699831821668946986421108132510206520443337676446685351996845406644034043821135814830612278117556181933925896514248680195567977794300823866720752478245187498555668372258201248332001760201745211460640096640943628739877145578124742643464863303150412988768087123134821272417693526680246390750516212109073359503420901148754256706170848267123312940722683719163174672431816662110445868006197072020014603598518951527178238190412059210364117133729652541479637829203215934793393709023104741234752427578740701634098683073203290952641071736784753720874194219901799775315684459018263644394214341572939679381577056718094351124914089801876693950526432175711920494126150411819574330744014466028114352155051247129535787931220335721325811184149789100078177483539503965555406641125543498282639417992036647763084616622530341991315388568822359541789094)
      (u := 74153593869458404357621112608718065580604135810164710376278557731202068687610169935860439657254208977453205526558460632265616244850625667954861121636663260457905454758263530964941903454585744316709899183520582019015753926921630805638678754249325054516036520123771810282721581632590333811165421632571747332839074990210512002683169539527367605488601354764774867020675273767483725409725065424165984114350264470219486164511091430795734574518987484398891375232550597021926558262120996181235055393696523674238775172103101862734987281783084178954594327880585554432474577633339520227159713434797135734740051227709526780778548715754821774387972225232774073504116504733685616060785043698690899231789725001673240100199256488677678600416864984252849768375427612573264670235827530064892974526963524657071847779083513677004028125026464932771108877088457104240155196097954760712997173419788991571957024807122798125661511645236094750528215477696843598487648197379115007080570739560942481188050362314149950592602126044904107024172799955421472016837812148519273344811801627197407610862784830616500817318073124544696691898009370786112379642603613556249087569101202522930335531174112588435072269372906721207146662221949880662384758020577251658261198061753438550986484229681441193747620914078194410560262043667726226862002587432893320048979927590592970884112829522020732391424991268628294780) (v := 47640632515111588385811340033100542406418658804209099518664690347940383228229131497908126708630918126463983559876052395606018437510472720913514558246510186020658349984996109376972263850291818688962259939473670606526325868941110335260549626770890072759495364418399760599585294637457760169346152651268066845552719758898762712249009535535711326903273965553015449489658721261733389417180655929660632606748284468736848867796100913770425465116044039176453791606396518675331970605661762685916658562759789950267944091830940720878837945848721764831009952028003822384348445155898926978929827536276820839179030151976103899460332823493152711934778417111417506721513665697709478409617808850190592953409508657074601882184634927611829708902394594612352932940432621453846913046649397300325146945663566848067219711963368745058647215042029613855717661008186681971892810822775186137175468638323972396834619047086940383275892655117045752530209049912197647823270942101636856320761074078518813413001539169094168729987217350805082434244759756503862272369878995495446224581026399843302937278701640869872650221064017906301873183937653059163153989502622237439729238503795255535466393575518897308235129732542959014488069129315557906543635613002646155768211031238668105030910411785173550580265228598991671471387888939398261061872627229182426406584295043437494464680658092280014592497711432791635961) (by decide +kernel) primeExtra122
      (by decide +kernel) (by decide +kernel)
      (evalModPow (d := 4553) (by decide +kernel) (by decide +kernel))
      (evalModPow (d := 4443) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) hp hpn
  have minusJoined0 : 822483573029482582502791155518873 ∣ p - 1 := factor0
  have pellFactor0 : 1093^2 ∣ E :=
    lucasStep hpn primeExtra125 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart0
      (by decide +kernel) hnorm
  have pellFactor1 : 51481^1 ∣ E :=
    lucasStep hpn primeExtra126 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart1
      (by decide +kernel) hnorm
  have pellFactor2 : 8101^1 ∣ E :=
    lucasStep hpn primeExtra127 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart2
      (by decide +kernel) hnorm
  have pellFactor3 : 4733^1 ∣ E :=
    lucasStep hpn primeExtra128 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart3
      (by decide +kernel) hnorm
  have pellFactor4 : 1613^1 ∣ E :=
    lucasStep hpn primeExtra129 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart4
      (by decide +kernel) hnorm
  have pellFactor5 : 1301^1 ∣ E :=
    lucasStep hpn primeExtra130 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart5
      (by decide +kernel) hnorm
  have pellFactor6 : 701^1 ∣ E :=
    lucasStep hpn primeExtra131 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart6
      (by decide +kernel) hnorm
  have pellFactor7 : 521^1 ∣ E :=
    lucasStep hpn primeExtra132 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart7
      (by decide +kernel) hnorm
  have pellFactor8 : 89295869413431533471180244960220417186167213322759001^1 ∣ E :=
    lucasStep hpn primeExtra133 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart8
      (by decide +kernel) hnorm
  have pellFactor9 : 1038213793447841940908293355871461401^1 ∣ E :=
    lucasStep hpn primeExtra142 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart9
      (by decide +kernel) hnorm
  have pellFactor10 : 276505365946489396265921196884370221^1 ∣ E :=
    lucasStep hpn primeExtra145 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart10
      (by decide +kernel) hnorm
  have pellFactor11 : 6778614929254022814753212468146501^1 ∣ E :=
    lucasStep hpn primeExtra154 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart11
      (by decide +kernel) hnorm
  have pellFactor12 : 2430065924693517198550322751963101^1 ∣ E :=
    lucasStep hpn primeExtra158 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart12
      (by decide +kernel) hnorm
  have pellFactor13 : 667410374883859254051810171126401^1 ∣ E :=
    lucasStep hpn primeExtra162 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart13
      (by decide +kernel) hnorm
  have pellFactor14 : 139864810400361867053688001^1 ∣ E :=
    lucasStep hpn primeExtra165 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart14
      (by decide +kernel) hnorm
  have pellFactor15 : 556338525912325157^1 ∣ E :=
    lucasStep hpn primeExtra167 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart15
      (by decide +kernel) hnorm
  have pellFactor16 : 12997501575909761^1 ∣ E :=
    lucasStep hpn primeExtra171 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart16
      (by decide +kernel) hnorm
  have pellFactor17 : 8861085190774909^1 ∣ E :=
    lucasStep hpn primeExtra172 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart17
      (by decide +kernel) hnorm
  have pellFactor18 : 504360902692921^1 ∣ E :=
    lucasStep hpn primeExtra175 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart18
      (by decide +kernel) hnorm
  have pellFactor19 : 108140989558681^1 ∣ E :=
    lucasStep hpn primeExtra177 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart19
      (by decide +kernel) hnorm
  have pellFactor20 : 2892634981601^1 ∣ E :=
    lucasStep hpn primeExtra179 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart20
      (by decide +kernel) hnorm
  have pellFactor21 : 17812009801^1 ∣ E :=
    lucasStep hpn primeExtra181 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart21
      (by decide +kernel) hnorm
  have pellFactor22 : 2273429341^1 ∣ E :=
    lucasStep hpn primeExtra183 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart22
      (by decide +kernel) hnorm
  have pellFactor23 : 47392381^1 ∣ E :=
    lucasStep hpn primeExtra184 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart23
      (by decide +kernel) hnorm
  have pellFactor24 : 34110701^1 ∣ E :=
    lucasStep hpn primeExtra185 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart24
      (by decide +kernel) hnorm
  have pellFactor25 : 7416361^1 ∣ E :=
    lucasStep hpn primeExtra187 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart25
      (by decide +kernel) hnorm
  have pellFactor26 : 5305301^1 ∣ E :=
    lucasStep hpn primeExtra188 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart26
      (by decide +kernel) hnorm
  have pellFactor27 : 666901^1 ∣ E :=
    lucasStep hpn primeExtra190 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart27
      (by decide +kernel) hnorm
  have pellFactor28 : 500501^1 ∣ E :=
    lucasStep hpn primeExtra191 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart28
      (by decide +kernel) hnorm
  have pellFactor29 : 268501^1 ∣ E :=
    lucasStep hpn primeExtra192 (by decide +kernel) (by decide +kernel)
      (toQuad candidate 2 pellPoint) pellNorm pellFull pellPart29
      (by decide +kernel) hnorm
  have plusJoined0 : 1194649 ∣ E := pellFactor0
  have plusJoined1 : 61501725169 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 1194649 51481) plusJoined0 pellFactor1
  have plusJoined2 : 498225475594069 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 61501725169 8101) plusJoined1 pellFactor2
  have plusJoined3 : 2358101175986728577 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 498225475594069 4733) plusJoined2 pellFactor3
  have plusJoined4 : 3803617196866593194701 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 2358101175986728577 1613) plusJoined3 pellFactor4
  have plusJoined5 : 4948505973123437746306001 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 3803617196866593194701 1301) plusJoined4 pellFactor5
  have plusJoined6 : 3468902687159529860160506701 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 4948505973123437746306001 701) plusJoined5 pellFactor6
  have plusJoined7 : 1807298300010115057143623991221 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 3468902687159529860160506701 521) plusJoined6 pellFactor7
  have plusJoined8 : 161384272988820040430663601401554576623646739565036881483460204061284029999122730221 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 1807298300010115057143623991221 89295869413431533471180244960220417186167213322759001) plusJoined7 pellFactor8
  have plusJoined9 : 167551378262544946817319639233386312484210992750896170685516542734866220107094932411140945028085571071153504704337699621 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 161384272988820040430663601401554576623646739565036881483460204061284029999122730221 1038213793447841940908293355871461401) plusJoined8 pellFactor9
  have plusJoined10 : 46328855161323659203867714351074593880716033843943849140158388971992115348266483525004917512384868804620608859612815474077743324986058067404737788455386241 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 167551378262544946817319639233386312484210992750896170685516542734866220107094932411140945028085571071153504704337699621 276505365946489396265921196884370221) plusJoined9 pellFactor10
  have plusJoined11 : 314045469251795845872619274259507620861367098154631436600297922863596483480871219730890629035566297051228209356148212415884176014125922432954142992654816531054381212863907043223355327692741 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 46328855161323659203867714351074593880716033843943849140158388971992115348266483525004917512384868804620608859612815474077743324986058067404737788455386241 6778614929254022814753212468146501) plusJoined10 pellFactor11
  have plusJoined12 : 763151193633174794912735121381450293551632628901636010699639935469106885203457357877724607047835967956194497823131018247485177168132713870801891053354010354441069567773024896748859726259697234402920091881550449306697549841 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 314045469251795845872619274259507620861367098154631436600297922863596483480871219730890629035566297051228209356148212415884176014125922432954142992654816531054381212863907043223355327692741 2430065924693517198550322751963101) plusJoined11 pellFactor12
  have plusJoined13 : 509335024235781853413448262544754167989258691030714452990620517181085482951849360999944065236315008566494548836166486999626584012828838044178402029215291348833597639552843459618798767081318478866052659526488759285284051917330307197720768459359109808452241 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 763151193633174794912735121381450293551632628901636010699639935469106885203457357877724607047835967956194497823131018247485177168132713870801891053354010354441069567773024896748859726259697234402920091881550449306697549841 667410374883859254051810171126401) plusJoined12 pellFactor13
  have plusJoined14 : 71238046595001345387992843013486307884692762347021850934581551754158508996818498383116302557403768072096363443160243466173502006315725663980728398835043360837165537163386949888964953543694945494921805520940519547591479390128235809395228623606961070353575722676001933849240723260241 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 509335024235781853413448262544754167989258691030714452990620517181085482951849360999944065236315008566494548836166486999626584012828838044178402029215291348833597639552843459618798767081318478866052659526488759285284051917330307197720768459359109808452241 139864810400361867053688001) plusJoined13 pellFactor14
  have plusJoined15 : 39632469831536582910329408838991324053421090440570336996725370631442418444905520206586157706120567038615078714598593286022083196713195907355493473793647023120730991403886079833052009740393852835849389782617884182456237230389807677512129619434800930696044210832589985476606080779847826263717922182837 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 71238046595001345387992843013486307884692762347021850934581551754158508996818498383116302557403768072096363443160243466173502006315725663980728398835043360837165537163386949888964953543694945494921805520940519547591479390128235809395228623606961070353575722676001933849240723260241 556338525912325157) plusJoined14 pellFactor15
  have plusJoined16 : 515123089092592796433533128358692849110445593101694823673522484981109448170500235658153601127164486645170524601361684354328382660545535060261574332406789506217744585324660131221260037532681672787701112112160033982666759702280731991367658632709088261239924406077184274852682558367831974779355197196657626071254971957 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 39632469831536582910329408838991324053421090440570336996725370631442418444905520206586157706120567038615078714598593286022083196713195907355493473793647023120730991403886079833052009740393852835849389782617884182456237230389807677512129619434800930696044210832589985476606080779847826263717922182837 12997501575909761) plusJoined15 pellFactor16
  have plusJoined17 : 4564549576184598085023517214365094935974780436345520450057952720916131996266918774454328944806708688201323225751379121113910525451341090722210273870986175853344482309696723469417510989344225106147937161061835577119426960876642919565201827501972872553489912066839252156386859638966323872748056163373127764385020081083288135894226913 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 515123089092592796433533128358692849110445593101694823673522484981109448170500235658153601127164486645170524601361684354328382660545535060261574332406789506217744585324660131221260037532681672787701112112160033982666759702280731991367658632709088261239924406077184274852682558367831974779355197196657626071254971957 8861085190774909) plusJoined16 pellFactor17
  have plusJoined18 : 2302180344631053865549341723122287210918948458257761112583649362369221257318170884829789528521087876396865530670664292179850529345304344832586525087562284463881054772916994821997348580332816895275209136769601435031772913644032782801422929998982660295103760120568512865867043031912188623975526929533985906587143267008712840949823960845319132782873 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 4564549576184598085023517214365094935974780436345520450057952720916131996266918774454328944806708688201323225751379121113910525451341090722210273870986175853344482309696723469417510989344225106147937161061835577119426960876642919565201827501972872553489912066839252156386859638966323872748056163373127764385020081083288135894226913 504360902692921) plusJoined17 pellFactor18
  have plusJoined19 : 248960060610947422251600646896380090146509226399428547248440423415172779344009388416271564383705793893156690860012701383931399534905807941356922926456569463467816688071945796546711815003237470419889019101350080059732868629863222248129945385649517832925184113385902031493423712392008107062996046587209905569372067857025065793008361196398687308785946903665270513 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 2302180344631053865549341723122287210918948458257761112583649362369221257318170884829789528521087876396865530670664292179850529345304344832586525087562284463881054772916994821997348580332816895275209136769601435031772913644032782801422929998982660295103760120568512865867043031912188623975526929533985906587143267008712840949823960845319132782873 108140989558681) plusJoined18 pellFactor19
  have plusJoined20 : 720150580344731741583937215227910119814450437500287739246906623361492962161994630111072959170080296022328402625662885334334711130698441711715022436344673886083806367156633685358167020328939136003469454512695726387845263430119351966865938427275427866078061339833566220681768222847553486473612407367729664038585518934729024688754555363783879210910589727331152689834442831313 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 248960060610947422251600646896380090146509226399428547248440423415172779344009388416271564383705793893156690860012701383931399534905807941356922926456569463467816688071945796546711815003237470419889019101350080059732868629863222248129945385649517832925184113385902031493423712392008107062996046587209905569372067857025065793008361196398687308785946903665270513 2892634981601) plusJoined19 pellFactor20
  have plusJoined21 : 12827329195296199739808888941808181502882075494183863151786033134246728208021970501247801267363543058706694822408981447697109036474504435744495196155106229873073516519180163705766421161494030134426269893784259957351114159488712775833584722519692446877050944016194673231566184487370974829939705127909205386973722505442064467035267114623115576950539570357912409283958608778721345698713 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 720150580344731741583937215227910119814450437500287739246906623361492962161994630111072959170080296022328402625662885334334711130698441711715022436344673886083806367156633685358167020328939136003469454512695726387845263430119351966865938427275427866078061339833566220681768222847553486473612407367729664038585518934729024688754555363783879210910589727331152689834442831313 17812009801) plusJoined20 pellFactor21
  have plusJoined22 : 29162026559252299674278093852917161422505586491454669337999104281394703841369499310173228512961264503380685522397362725119264564397377582656184558172568889965336038304752373433872672761103827503942856177714090111013431569222193182901627241385612259026371435678165349292549851197008218130157410898676945510741319939864021534971503540156601109473499965033211942774152301827085283774458280138133 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 12827329195296199739808888941808181502882075494183863151786033134246728208021970501247801267363543058706694822408981447697109036474504435744495196155106229873073516519180163705766421161494030134426269893784259957351114159488712775833584722519692446877050944016194673231566184487370974829939705127909205386973722505442064467035267114623115576950539570357912409283958608778721345698713 2273429341) plusJoined21 pellFactor22
  have plusJoined23 : 1382057873428204061289563323831208075573886729631472933495471327762589015832346873086966821686323685585993236318639847664050456675719553798100890587231048581984282320369418592432372012982554573625138842202429867609480845046006052979676603743725904098048484127176605614670603009421919533755527607283650197561292227032932796777574319917950439445190819746340658045702822840216221888132244880911131764673 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 29162026559252299674278093852917161422505586491454669337999104281394703841369499310173228512961264503380685522397362725119264564397377582656184558172568889965336038304752373433872672761103827503942856177714090111013431569222193182901627241385612259026371435678165349292549851197008218130157410898676945510741319939864021534971503540156601109473499965033211942774152301827085283774458280138133 47392381) plusJoined22 pellFactor23
  have plusJoined24 : 47142962885205313701633968959772513134686253642327013424056907315382672904941450316154472251462503028241825072087464570353973576578923659460433846654752716096539840929707447150301504455616037277109597129853266687496585870591643717379907706997714940643206525565367168316950152744091280061994209309298014077604168329944487783973601131999551972733509940312322030740213324758586320175734453591540223196363065773 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 1382057873428204061289563323831208075573886729631472933495471327762589015832346873086966821686323685585993236318639847664050456675719553798100890587231048581984282320369418592432372012982554573625138842202429867609480845046006052979676603743725904098048484127176605614670603009421919533755527607283650197561292227032932796777574319917950439445190819746340658045702822840216221888132244880911131764673 34110701) plusJoined23 pellFactor24
  have plusJoined25 : 349629231366284165529563803668467435284074878749062011604652109194418755407964479408165697981328700421034570033451660828454965828370442849999642623410288508302450311217286052455057215885957009836501808879555702783748867083806913391471369701777280174903591791148492017786264751755321549891851436147314728982594527439635431366038240464917329268053866514444632928222519233419914000084830147972608841244802382839312053 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 47142962885205313701633968959772513134686253642327013424056907315382672904941450316154472251462503028241825072087464570353973576578923659460433846654752716096539840929707447150301504455616037277109597129853266687496585870591643717379907706997714940643206525565367168316950152744091280061994209309298014077604168329944487783973601131999551972733509940312322030740213324758586320175734453591540223196363065773 7416361) plusJoined24 pellFactor25
  have plusJoined26 : 1854888310796778749668160377166123952880037738302277439228172439561259017484629360568620885666041135672415125433041129644862958664219538822545954009621227033385497938551378911375867502496983610242602883150515749534325648288587901422686449150208706289196200433171885850453488173752259173962789316043784978986087729020025293661674043176766371883135446072949625518731859511581903164564049468869229658064891326479785074092953 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 349629231366284165529563803668467435284074878749062011604652109194418755407964479408165697981328700421034570033451660828454965828370442849999642623410288508302450311217286052455057215885957009836501808879555702783748867083806913391471369701777280174903591791148492017786264751755321549891851436147314728982594527439635431366038240464917329268053866514444632928222519233419914000084830147972608841244802382839312053 5305301) plusJoined25 pellFactor26
  have plusJoined27 : 1237026869358682544932445823692465230299650047711527126498707428115843200019516805192573837271568499421069319566420562401288751996126674660294719274970405929791821960717853147375477413282740866654402105375962103880191309169307560046691015624723336432971235265082763845553281716563555395374958157658916246270800892571183888368264081068628670175234912121496178208067795840133482802350929154838358128193134090520695145697664448653 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 1854888310796778749668160377166123952880037738302277439228172439561259017484629360568620885666041135672415125433041129644862958664219538822545954009621227033385497938551378911375867502496983610242602883150515749534325648288587901422686449150208706289196200433171885850453488173752259173962789316043784978986087729020025293661674043176766371883135446072949625518731859511581903164564049468869229658064891326479785074092953 666901) plusJoined26 pellFactor27
  have plusJoined28 : 619133185140889972421234067203902540230205148529667038339729566479407637452968180515688398128257305528744615512313057902407421662813396794152167291841963138266736683161246218114573820825425086501394908142774408954139630430547603110928900011189654608038536221409188387463263052421776038940561932866445240174782117532770107312204540838929718051375248751720958689316139885782648276059442392925753081518791805439698441116826754215275153 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 1237026869358682544932445823692465230299650047711527126498707428115843200019516805192573837271568499421069319566420562401288751996126674660294719274970405929791821960717853147375477413282740866654402105375962103880191309169307560046691015624723336432971235265082763845553281716563555395374958157658916246270800892571183888368264081068628670175234912121496178208067795840133482802350929154838358128193134090520695145697664448653 500501) plusJoined27 pellFactor28
  have plusJoined29 : 166237879343514098485073768278315035954350312585364129461255728329287430063759409436642850585835214791773458009671568359854295123887059852626651070026858944587757066165477770809981185465447461150711034231243071578595444910232461982887520581904433451912955013984588491222273592838299288231579819536573413432169173339666306583434231419793468226512305665085829129040072875472526844770236341942957628140877118552364471138309100333555593855653 ∣ E :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide +kernel : Nat.Coprime 619133185140889972421234067203902540230205148529667038339729566479407637452968180515688398128257305528744615512313057902407421662813396794152167291841963138266736683161246218114573820825425086501394908142774408954139630430547603110928900011189654608038536221409188387463263052421776038940561932866445240174782117532770107312204540838929718051375248751720958689316139885782648276059442392925753081518791805439698441116826754215275153 268501) plusJoined28 pellFactor29
  refine ⟨minusJoined0, ?_⟩
  rcases hE with h | h <;> rw [h] at plusJoined29
  · exact Or.inl plusJoined29
  · exact Or.inr plusJoined29

private def eVal (i : ℕ) : ℕ := [1110, 2008, 4552].getD i 0

private def fastPhi : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n =>
    if n ≤ 1 then n
    else
      let p := n.minFac
      let q := n / p
      (if q % p = 0 then p else p - 1) * fastPhi fuel q

private lemma fastPhi_spec : ∀ fuel n : ℕ, n < 2^fuel → fastPhi fuel n = n.totient := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have h0 : n = 0 := by simpa using hn
    simp [h0, fastPhi]
  | succ fuel ih =>
    intro n hn
    by_cases hsmall : n ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsmall with h0 | h1
      · simp [h0, fastPhi]
      · simp [h1, fastPhi]
    · let p := n.minFac
      let q := n / p
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpd : p ∣ n := Nat.minFac_dvd n
      have hnq : n = p * q := (Nat.mul_div_cancel' hpd).symm
      have hq : q < 2^fuel := by
        have hbound := Nat.mul_le_mul_right q hp.two_le
        rw [← hnq] at hbound
        rw [pow_succ] at hn
        omega
      rw [fastPhi, if_neg hsmall]
      change (if q % p = 0 then p else p - 1) * fastPhi fuel q = n.totient
      rw [ih q hq]
      by_cases hd : p ∣ q
      · rw [if_pos (Nat.mod_eq_zero_of_dvd hd), hnq, Nat.totient_mul_of_prime_of_dvd hp hd]
      · have h : q % p ≠ 0 := fun hm => hd (Nat.dvd_of_mod_eq_zero hm)
        rw [if_neg h, hnq, Nat.totient_mul_of_prime_of_not_dvd hp hd]

private def checkTree(f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => checkTree f d lo && checkTree f d (lo + 2 ^ d)

private lemma checkTree_sound (f : ℕ → Bool) (d lo : ℕ) (h : checkTree f d lo = true) :
    ∀ x, lo ≤ x → x < lo + 2 ^ d → f x = true := by
  induction d generalizing lo with
  | zero =>
    intro x h1 h2
    have heq : x = lo := by omega
    subst heq
    exact h
  | succ d ih =>
    intro x h1 h2
    simp only [checkTree, Bool.and_eq_true] at h
    by_cases hlt : x < lo + 2 ^ d
    · exact ih lo h.1 x h1 hlt
    · exact ih (lo + 2 ^ d) h.2 x (by omega) (by rw [pow_succ] at h2; omega)

private lemma bothTrue {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by simp [ha, hb]

private def witnessChunks : Array ℕ := #[
  0x20100f0c0d90004d04cb2247d0e6a03b700e10018c12a884ec026e21df802d0005d017e208500df4003d00bd00964041803a5049122a340ef88170461fa248001b4004d008121dfc091401b903ce0107402a0816442cea10680d58940d4118a21bc12f0003d01e9223e403140135012e22408079801cd00ab00964043400bd492820d7002700349024d00e540d1086f7009900b141ba88775495200f54028889c0054f002ac0d10064b00e7228041c140395036e21d84024005ef05b50060c011403e700b7208900188017d02132252522f4855e008e20f780af4054f43d7a20c10daa8a1800af00f54045887200115008f40208008503190099401588ac303ce011040b148990439da13f00c980627042d017142aa803650085015b404b888d0002e20c400714006d011d00db41c140093030b21e1c0318042d009b21f2001c08110007d0062413d4840c02bd010ec03540045021d00204052806270111226fc01a0810002bd0126c02e800d5008f011b50ffe012d00b72429c192c00c30061013d40e8c03a504f524ec0008487e1034921950138c802800af2223c0b14026d4787a0088033c04e3006522fac006401c5021d010ec03f0023d0016002f401f003e102c50096c01e802ed40a680f840d94002104e30026404b09083024500db503520019029d20f080a3491e9009b003840268054f02ce22c501494032f03c521e1c035401a7056100bb40e5400c54bd40068413a4036503450173403900077,
  0x3f005541494036b028100e340714815000f2003f4007804fb003900d9411dc80ae01892073000d801830549002d4006080e00315005f411c40189449ba5100005002a70477220680b2403a50011204c80040036b0296014940a300135004d0081412988212033d005ac0098842000250004410b48120418b808e40ed8039f4b92011d418f0003f040500e652f488d05064b000e400fc87910213201d000f88336002e00f0c03388558056d009d400e403a5003f00a2411f4039500360009509a6028905d321de80ed804bf001d00b1411f4004502d20073400d80307435280174010800ad012e205c0121803ad4ba8012b40168022d416da085813b880e0002600134009402f341b3800740150880c0037005ac04b403c30421000fc009801c50025000f400c80039049b003540a5803a5029521020126c003f0237012b400b00475012e000e4011803a5002900a541ef0002542a3a1f3402ac004b004122cc0018c03a54be900ff4126c02c302d200095054204750525212700174817000a20031400e00037036e013740bac036d049b001a400d08164035e229b812d880780365000a406d481e0069f0087502b282c000ce20a401278029f03ce214c0013489a2003e2019800f4049b045121f1c081404e502d200f0c0d90899600fe228c40b488370045100104055486f102d2005540bf88050058b0018c021400fd003e00ff400f4005d02a521e040c34015504d1223440d58054f009321e4816ec0205,
  0xd121f2011b4040505c5009340298037d02ed0119404d4811000fd20fa0099800fd002124e70112885684cd721c6c05ac024d00d9222700cf80405026e2352010d4013500190180c03c8021d0453008740058927200d1003b402b4022d043d011940bb089580453000841514929c023d00874112802b700b500065054a8996012d0119c07148a5a042d200c010d403ad03352456d0fba021d0717200a1235c00ad02fb2254c10f88022034500da40e98021d045f0139409b405b5026e003e410f88a40043b00da5307c8a1900b500b840f740603026e008741d948dcf0063016ec06e4037b46d3802a40eb403ff026e204b0192c01c5005d0192d22d0879c06a500274096c8f730345010ec126c89a201350093411d482f004f520f600954049b03fd00f341134011742c1a2ec12960816845958071408f403ff004d0097109ea028d0106222dc03f800ad40a8a312c0054920302bf004a403f484b0001222b85214480f604e300af400e405bb000e00a54003487ca00360087400f80015003d208a00e78873d00d500cb41380000d419ca4e9002b4813806b1203700b24835000ce204c81380039503350036409e8006342b0a0ca1401086ad00260017400948322031d01494005400ad00ce00df510c2076b0012000fd0b8e022d026e0013404b80039000e2210400188854000522cac00100015485f00015313c816800c5000f403f4000d4a6122a341320002502e100345313c8228028d22b5804d4883c,
  0x239011050bda022f42e380a3401e0037b00a100d5410ec008502c300d1502b28814043b00bac03f4032d02d200cb410ec88604d94015b4094084f804c5207f80d94034500a1205a010ec006d01b900cb409408078008e011b401980345426ea2e5c24188ac3016b00e34171489ca047d214a00180032d0241002c41680039500ed00d140218013504c5206a106d2032d024121d8808b486aa039521ffd11b282a20055225a0119c80500129204e0165001fd029f00cb401408132049b007f4023805254085a1b401290804000f900f840d48024d04b920ac121a001554134a0481104a016b02ed21cf4011000d506b7204600db804470117220e00100026f012921b2d522000cf049b228412d44044702c5003241290819850dd2041108e6024705d900d15329c042f0391222c0055484ce0183250d0062400cf076521bb00d94042f01cd0032410440467011700f0c02b48add429e80154119c03514467a25d81494026f03650028408788b2b0155212c1150e033f05ef22b2c109881cc01c52432c0970024500ce203400e7803c3019d213381c14031d032f002840714886800a90082405ac040505c5228e50202022d48c821ffc10b486e9041700af415d489a74355a1b8c1dac049b5848003f402788140009d21ca10ffe86e9025921c901d940467032f21b8d0e0e034902ae00bb40bb486f1026e00ab402b4842400d900f250f22024d06210093404d405bb042121ab804b802c34a6000d4523480315,
  0xd10087403f80245002e22cd808748530021d000f4028802f10259202b8126c86d44b302199402ac88f24110a085802f488b9006320f500f0c0045008d21cf409b8895807cb008140d9402f1005d2290907320365021e00f0c08748a90434fa83b9314086204ab800cc411040245021e00dec035485d400b521ba002ac93a74165804d40f0c8228039e010ed0e0e8b11004d006e408788074021d2342c1494828000a22218c0db4015503b7208580890031540f0a30a00f60afb203650073509ba042d03c32294c021403a5012e225c000f88692003d00e0410b484f845e0a17f013b8034502a700bd51056024502ae015540e94036d006d2185120c886f102a7004a4017800634183a37012cc88839434f8017536c4032d030748c840214024500b121a85096a011747cc0091401b4043b41798013408780245021d00e0408b0883903d5216d8035481cc02c5218f80f48039502c9000f40d6000ab05012336d37d0864141de802340f3000bd00cf225fc0714863405b221e4c08b489704b32009f401b4027b00c920d700a1881700507002ac08d803ff416180a2419c88644008e00c852438037b0501002140f38035100d520ac80f90036500c9003440a2400bd050100bb50482037b00ce214c010ec864900fd010ec17bc865207fb001b405f80085414f802ac149488a802c300dec04d48664043b002d505a2064b47e200c9403c889c802d200c840d2401c5020e227080980006d4b5000d1401d802ed,
  0x41dea1371066602c7017d006c40d8084e80135230d80cf483c005cd219c0028888b701f6008d40074046702bd00b1c093401c5054f219913ea089b5034921cc508ca84f44192803f406f887e4419080754011402c701f6218d8126c036541848055513ba001d05cd21924017403c34a43222910d3e02ed026f24ef007f0861c049b22cad04e28a03024721870118801c503ad006d5033686bf008521d780e780155020e007b50792874001292199401348440002e2126007f485fb4788007b40e2886af01fd00bad2c0885a44a1222b7121c4909e023d227fc11b88752039e0192c09580045419f806352e84968c003e22e0c00f48a6d011700b34018c8971006d007051fd8893d005d212600e288710006321a44017402050591007040bb401554b140018c0f0c8704005d00bad2c44005d438ba2cac0d948400034f002f415b485c0036b0126d2c180205004d00b8408b4004d003500814013404e5012d23648093400ab024d00d9506ba0387004d200c00e94003d023621dc105aa0155059100b240830887b024d0072400f801cd003d200812c5003a3003e213a800f486114b11007241080859002d200bac00f803a5003d002150e4286a149c5009341104006300bd000d40114877e462e801750986040b033d218d91656005d415680bad14820063041d001b4086002eb024d001340e9484c002bd00bac02f4004d00d9009140b90900b03fd211c00e94039500ab000f5056e869b4c0d23a3408b4003d,
  0x4008a47a11ea48d11052500644073402f74c62000840cb401d901cd015b50832024d04fb00064073488094d9d009340cb4847040ea8113407148791020500a640eb4029d472e00cf410ec846400fd00a4404b8873000ce00eb403540603036d20bc00cd802bd413081434055531d703c922f491d80052b027d0066403c801c5027b00bad036a01a5007d218f80914029d012e0066505528847024521ffd030a882d4322a11c0023887b7480000b140d38029f4225a2b3904ba8454062720f710ad688754160a115005548e4940c680d4529f085e0415da4104018c03a5003f21bd00d088a314742219cd21c8881b006522ab40174049b003921d6c0ea0022d028d016d400d8846c062722390096888a2012e002b51b4e85d141d8a235407788490035124b500df4037b01b9009b40e58013503dd0101401348500026e00354001803c3000500964001085360025000140d24025b049b009740c7402a9034f009540e40003f49b80126c00540155012e000e401140205001222b6000f4016b001522085204801ff000e234ec003402a903cd001f505e2001500190009400388743000d21c400058000d0475000540de084b803dd010ed27c8005d4178800351f2402af022f001940de089e100bd000640a7801c5002e008b40a10004d042d231680db00245022721abd0a4201cd0369210780c5404774845228840db0003d037b00cb52dd0004503692132810b885b40183228e40554039500ab232412dc800d5,
  0x331004f40bac8532036e002140db401754109a14f007e8031b46ec21e881158893f48e0220e504ce042d030f00794071403454dd7008f407348d8202ed001b509a28930410c80735054293bf4265a1000021485f0006d21ac13c6c83200447218510de2027f026e008140bc40245036e009e4079085d003db20a180ab885ed049b2142002b487f40063221ed0982856e47d6002f408d80525016b20df00dec016b005d222f806d085b801d523140071488be01b100b1401b400ab4ba2013d404d401d5037b20e310d5202eb01ed216991662838c01be009fd43e484de042f007340d940279004d216640cf0825004e520eb1258800bd423580eb4091482480229215d00d4401b5046700214033801d503e120c410a460333024d002ac0b48036b478701a9400f882c0003d00c751c24857801b5007e4192c021b40a8801b408148d8f412a80bb4074087af0205007e40c9001b5471800dec08140063012e00614074089a84a9d001740c480085024500c250cb2897503a5231ac071089a2035522b900d14844001c10013523600349417b807c40710899600d5213f01014006d01c121ded2348018d0345000f408788715021d218880c90020340d480b950b4a01c300ad00764119c0345015521b480d14020341b0a46200638030d018d00df408788d56021d004d40cb48a820021200a00f3400ad049b22b0c0728032d01c9200801d9401f140e58126c055484000019006440728052501c921618005802f3,
  0x40b003f407c403a501c3209d010ec01cd47b4008940b1487de03ed224f51ed0021f00bd2109002148208018e2193806340253456b806740e54908003a320a30180c84a0018500bac087401db02af00e5408780243021d006f40bac84204f1b219f810b4839002af20e380764853000ab005741494829c018e2218c063487d902c7003540e78029702592157401b482a2025b20cd00288837805b520dd008b4869b40a7a17a00b1c0245025500ce5420401ab043b00b25390c868f41a68057405f804e546bb005552c8000bd02c7009140650029701a5009340f0c01970191013d50406019304f520b30065087140379002ac0bac838c019122a4807148dac008e219d00d9404e34080a0d0103f60395008521c1c093401ab41308058509ba023d00bd00a540f188c6b4bd500bac0850881b04e300d940f38023d4188808741248008501a6014940054019340ee80e540914023d0012225600bac8bf046cd21db806700253000e21c400034876e00ab21b5816ec0015006d0104409108b91429ba0c2002f4000d01ff20b000dec028d00fd20f50028800d503ff225e40d94026d4aa220c290a32024540e4a35291f7086704169802f51b64029d023520c7003c8022d40cc8096c06a0831c04e920c6802ac0255023500a240bac00ab021e00dec08748c94038120b691d80026d416d80815040e036500a223559031685fe05bb007952608015501e12258c0bac833200850096d2cc8858c02eb212511ffc0255,
  0x197011f51994877e00fd207f80238008501552085809a8039501e521de91be0805002f700624087884da021d206d1115e8284404ea11e803c801c50555006a40590006d0166208a1041a013d0161218012114015d037b00d9405a801f502052124809f086f101e5212310cb282164091a07290a8e037b0166216f40af8036542dc807d40598813840f7a22d00770849e047500815144681e841538084c089882d0077d003540eb40315026e20b280b58019d01cd2135004b88120409a804f405a802a3042d00b140ab0013d4922233300610019f40af804f40608020500d52115902be024502c300bf51cf4042d03c3215380af4028b4a79210a9029a8f69021b00ad40700820203450073502a202130015210780a680245029900cb40048843841ba80bb521a0015502c522ec000388763000d22d4805d4015d0291000540680049b01f900db40a38822401cd00034055401cd453ea0f6002f4021301f9208b00a2080d0469400bac07548270032d00e5407d081544878218b90372850c029f010ed1e44826440f1a0cb0068002734b3821df8138c019d02452211409348140013d20b0002ac86c6017e221700ae0882f01f12178806100205040b21c4006080219017e209180ae0825400a2008950982824042fb80d9408b4021f016b20ce813b087d0022d205910c12855140c1a118803540219012e007140a988a4b01be008640610811004650067402388551416aa12600a9885e401d900bf50262015d,
  0x432f809340cb401c5472d0077405800115032d21658035401c500a2203a00990846440ffa091802f4013f404c808b51d208240024d227b809c080ec013d209012c30011546b2229b404f4826a42b4804540dec8230013d008f5233001150351005b4051801bf025300874099001b54a4c20a3802ac87a844c68046407348288413aa05a124c400fd4a5800bad2078810c469d214c0021482a600a22340008f403ad02d220b88073081120243200f11d4482dc0253011d408f401430146224600820018d405ba00c00eb4026740bca127008f40155037d200a11904840606a5007c40530802201bd2008009180173031d0084c0d24015502432203001b4831200d5204f009000155019d20c012ae8813c04710076402140237012e204800954835040a880f0c10b485140405204600418834202c5221140d1400bd40f0808c4053881c0008e0091406c885094791005d4096c012501e500a74057481ba0309002ac08b4049b0045004e4095484ce02ed008dd01428214027f2160c01b403c3024d00695077a02ed4cd80080406880205027920680071483ba4cd8205e00cb48206409080bac0820024d0645212c006c80085026e20988097800bd0197007a40c34818403c32034000b80345015d2061009788182023d0084d1cd000d54784002ac0db8006d02052235009fc019d466420fa80688857b02e5001140914032d49ce2061809e401cd02d20192c06e8021d40b280e551bc401e9015d20a0009a88060,
  0x2fd22fad1fe4018948d2003c5061286c1011600a74045482ec052b205000458023d01152007000f80155003d016d40454801c01e620068047001894a302011805548032011900cb51a6c012d0339200b005548060017520ac00a80006303650069c02b4803440108017405a801a14bee004b407d40395046d2027004c08e0e029700e54054880c602050013403f480444bfc202412dd0804001f500f7404a080ba4172a040101fe84a040f0800f40490808203b10052406e080e400f2231fc09488500012e203791e448490460820170081402a3420080c340b2803650365214fc04f0809a012e00d9404e8022b0139211910e76835c012e0069d053284fc402280404049401a10045202f9052289cb40d8a0ff00934020541dea02d80d94818c0189004540948014902c90069d0da285740213229c0066801a14020a00c008a08590414c8068404a8860446f8200a12b1c01a140d480c3408b8015546c42008006408094029720248005403a54214805d40bb8024500122067918448424022500af4067482a0000e005740034010d492e20649090a0015021f0011406f885fa019f229081494000d03ad0091405748ba40297203811ffc01cb4239805ac0734010d4832207c802f4856f02190043405d800ad402fa034009188134021e008940874880c022500e5404f401fb46382309c0900014904e5207c904420163021f005240a5801c502952047809c00149481a003f402ac84240441203512ea08636,
  0x4bac206d803d000fd01cb2095003e001ef00f1210a007208170012e0060c03d0024d4355805240878017d00f100694096081640395006b5085687a8403d805552c6883d8016b2085006f087b3021b007452114848b01dd20c8006f88216036d22d2806d88206466a0126d255800fd01d723c511abc049b01750093406c0817c483e006b402b400e548de21ef405248fcf48b4003f4071481ee4a04006b51850816c023720f08055481fe017e005740c3084f900fe005c40d2483c4032d004f404408600015d20bb0084c895d4b78221791ef8012d02310081403f881cc4a82006040d2093e842eb810ed1d6c83c201bf218d80458861301150060408dc83fe0101005c404000205409da084806d488570106005140ac801554b06005c51d0000e500ce20ad0052402eb016322a6d19c48128039521f7d1bb0812402b5004c5039201b9010600395023a8957012e007351f288533041121538052401c54a12002b40840011f0116006e404548bc145cf20cb00434833601ab00515096601cd477e2066005c884000201004c51f60841446ce008140bac02ed016d224a805b0817002b5004c404340603006320c40084c011f010d0060c0634816402eb205c12fac017d005d003c40b28011f0015213f00874884f02fd200b000480183019321cc0080403ad4919005f4003881a8000d235840e5400ad466500054079801350116014940454884f004d000351dbc01a74296803c410ec83d400fd00685017288b1,
  0x47880036405d000d100ce2148403f400eb0171003440338037b4089a1a8405b8852248d721295293c80d001712147004b803454aec002d405b885b900f2010ed259400b50273203080ab8877f0175002d408e8015501cd0084c0338015551f4006740350032d00d6221b4096c81d002bd00bac03f480d04160a1c100578027f014500934095481c445f2009e410b4036d022b2008122e484b000fd22908060c84d000f2004d517b4892101a72252d2c0401354008a0f7005f484c4496a0071403948d050183217a403c88901014547bf40870854e0131009b50352024d017d21cfc091401350145005740714039540bc804d51814858d04f500e540e54025b46082163406008902012e0095404d9286941d8a0ac804d0043b02452288c069c84ed011f203600478883d458a2186404d08108403b804d40624876b00fe005ad0352021d04e300315060201414b192158c0a50019d46e8203d8039480be45980031500c2828e02ce226e807e080b6011f00714047881cc40a9a1e1d1ca801a700e5216310bee8500011f00684047880dc0225223ac0554043b4875505540cb482240365005ad2af884ea021f005540bb486a8459c00424069c8092475421020055086e2459921fb803e0016b45a820dc00684022d019d0083403d0015d4355807640a3481d400f1225ec069c80b0022d00835077e810001a721e0c073481c8486c210a8068480a44adb0074404b4835200ad210d003e001ef476a00754068485f0,
  0x43b880bb4067481324719005740238859001d9003b500e2833401a72242114b000ed015d212bd09a2826045292048002b0024d0135201d00b48018300d92046004d48074012e005f403648250012e0025402b4816400d92166005ac00ad00d1252bd07de8172481200eb40344842748d8205b004d488f300d10084d29500349013521ee402b481a44722229b0070888e74db900d1402e0021d01d100914035400f9021d002a4071482c0039521acc02c800a901d1203800b4885c4030d0027404f8877a0135005652618009d020521b6505d281a400b5203400708039501b50041402d40205016b4736c0698034500b5004b4070802450155216980814870543d6803d402f0816847342049007f8829003ad00624057487d103a5216591e64032d4130a1ed0060c00ad00ce217a1209088ab01ad4a8ad15288150030d2204c05f400d7464c212c143e487b301ad225280eb480ae47912204d177400ad02ae004a515448a3340bba27510b36010b40e3a0ac00630019d0365004a526d8895d049b00bb406380117018d23d5c078001c5486e0045d00ee824402a3217c004b801170109230840f0c88b90149201991ad881184505a0e480ab8803c01cd23ffc063000ad00c5204c905aa88f1008e201d12a6880304ace2112405d0805000c5004d515748028017121e040338812001812008805b800ad00ce010ed2e84015d01b9210d12b140135015d0036500ae860102bd215f1002200d9049b0034521ac84b7,
  0x862157800f800af003d001c501ee80e04020a16dc0420925c00a224efc02f88862439aa1cec067400d546cb20f50084c009b008623c6c0934006300ed2060802d8034544f40017403b4008f406180bad05aa8ae1025524719160c00cf44f421aac03d884b140908013405f8869942e3a1a640260032d008e003f502ca0155028d0033c0250873d00ce000f4024800c9012d213dc0214842d01160047402a4888045a821aac0878013b00d52187003e4858346c40033c023886d1037b00284026000c941dfa23992350883d009e0068402508228010521aac0248823a47f4008a4040800a100ce0047516e888d7403ba01d114088d77432c8072401b4024500d500444087482f8012921aa402b400d500cd21f9004a400a100f500e9500c2885c0129004f4032000db4a1a20d700450021b009520690057400bd01c520908091484094518203891a9882d8450b003551a48036d010b00e5403f802eb00a9002ac045c01350395207e002a484850117002e408b400db469b21b0d06de822402d20071519e88424418d8052402788654009d20cb0046881cc009e209780274880803450067408d886ae42a8a040101fe008540908069d2bb08370020d002e402900135453022004055485c000cb207212bac8334020d21640023803c3047522a710f1e006d4a7a006e4031089dd01c521610039881b6024d00455077a83204a74008f5185000a9032d218f002b4049b00a6208990eee8ae34559010ec0418009d,
  0x5e20eb00cb40155007d222b001c081b44061a030801a083b94632002d4028801cd007d212150616006d013b2274401a000c300612040002b8858346250033c01b4815404052246c011400c3006121cec03180155019d0060c087486e9011d208900914008d46f82192c02c48140006521ba514c08ae146322276c0d9400bd00fd21cc002e886860065002651f8881a400b700525196085c3006d206d0043800a1013d0026401b48849002e2126003c883c700910039522d8811004672091923c0847200cf2175c0698824001a5206190b8e007747ff002f40814004500c92195c033800bd026e21f44033c007701492133804d40085040522f05160000ab006d0018403240245009b002ac0268012d49c4001f52d2883d1432c80184033c89bc49f0214454cd4006d0351001f401d002af4965208a0032486080071002f517b4815001830019518b8049b49820021403908b314952202a115b00085017d00195182800ab0076212880354824241eca02712324813800db2059113488e43473a001b4036088d900632024001f0006d027f2023001e8852147d622634039081dc005d212611850808200d520890028400e7008e0021403788118015500385312c89e200db0055402f484310115201c003608614483820e59260881c04034a01a0028400b1004d001b50a8683f142fa8071402f8891c4160a0730021803a5017e225cc0714843900b9210e407148931018900bb402ac00b745ed21a1c126c81a0,
  0x6f201100134005d45452010001b08794003e20bd000f4856942a1a282d289803c300d9006340204004d003e0149400f485e501352112d1444807845cc009351d780035003e0018c00f4003d01c5000d51480005d005b2073002ac021b44720018c02151fd5032d21c2c0914005d41f4a50c80348004d467c0018d1ad8838f00a20055529a8005d022920f740348004d46ac206180130003d0093217dc012803a5004900874033c004d006220ab004b4003d00c3007c529dc008700b5009340324022d46102100c01b4003d00c32100c04588168011521df80dec84400056001d4005481cc0081007651a5c006f001220fbc02d08710021b207f8021483ef000e21010003400bd46862100002d0001501550024d1f58005b043b205c00914000d46f80087402a0847045d4002ad22b887d10351205911744008141c48012402a08464483e004a524788419013521e992c1804054494006940234840447d800a7401b482140099222dc0188011701c92186c0270898d001523ba113b80085009920818004801c5026e23034024003ad449301014003888d9000d216b4015800bd49a1000540240810401f1211d40934006d00ab0003402300135493f22fbc02ac022d036e002ac0208020500bd205000e54009345f6203b80288850a008600e940208840d00a200314033801a7017e00365021601550077002040214885600e1003451a0801b9026e219f010148206007723ea001c0008500ab2387d2f648216,
  0x44db000b5213c87dd00d500045296c00270019509300cb4002300c5233240058865945382159521880045026e003c50a0e004d45380008402b087ad03c320c511d80025549280006510b48b1249be00d151640003d00d521eb51624037b002e005d400fc0395036e009b40db489194211a1aac0074018344f72180c00e48603001d005f5158c859d0036007f4073400454581223c91b0488b9012e009552cdc835f003921ced06c284c1462c2046000d8001d46b22166d14848550004b00075184c84794110a18a001080365002600d14009486750069204100ab8915e4d1a00934010800ad00fd000fd1874858c0129229cc00980039002521ed001691e71471200cb5187480ee4443003d400c8003f0037216ec0150024503ad000e524b4002542e380e5400b001c5002e004b401388b81002920ca8023886750117226c000b0004b445800094012000d7002920c78011801d501c52207c01340045457522680012000cb004121f2001180037027f217040554837341a0a1ca405f4015500412119c023800370279000a400e08d2c4878222cc018c01b5003e001a400d083770603000a400e0027f4470007540174875240d8801a400d087b40087003140554832a482a21990017487e941d78018d062e883947a0214152f48005d421e809340174022d003e2018000f4018d45540010400d48d924a20213dc024c004d0035004d40d2486d50075001040134856947790057401c80155012e0018d1e44003d,
  0x4074a0c751f78853d4724224052a888616005d21a5c06d4871b024d219f10fb083cd006521bc51fc885f700ab20da003e001ef43f82244007148362019d2198001b487e140cda2d6d231493bf00f12150c028885b9004d0126d1160889746c22150c087880ae021d005d40a74893b01b50074523f885514652218f803c800bd00a921aac0054854f45742100d0fd48a2d00124cd5c00f80315003d21d340e948704000e002ac003487e140dfa29f002780015009d20fbd16e482b400ad006b40634000d049b001f405540063008521aad0d56024500ce00175020287710105201d008788385021d21a6c040885f102d200d152a0c00854184801351d808606008e2156d19c089624700217e504ea024d06a520ad0063801c5018d000f40054889600f500cb525ec006d001221a1d10248799006d21ddc0018866d0005005c4001085e000060001400140015000420e0c018c00054aa6003b52c08000d441248c840554043b493a4907c017485f7012e002f51ba4021d000f215b50482016b483100934003083504742008f4002886870012490d40020000f48b8005140054862d000e2069000351f1500122165c0134001549682165c004884c3000e21c0c0034000d002d004c400380015000d488b40060855f00cb00055276c000d0027216140050803c414c800340060011f001100d14004088d34148c8f5c0050037b44340027407140155001100e9400408028002100044006886a1002e001b401148020,
  0x49b20d551948006301812283d0a6e87dd00450017401b4871241e4a17900eb4015544492076109a31ed943a9240a510dc81d24265801351b0483a9024d008140054874d450823db11ebc884f00120028522c000bd4509000f405b88a2b000e231a40034861c021320501282c001547652100400b8019d4457002ad1e18000d03a521c2c02b40213020e2234502a68ad101fd00bad1c408220016b20ea405788c6f43bc001150696824243d0005ad0ee4856102790073520b884c9445e20efc018c8350456e2193d1448008503c32044102128a984686208080174820043c4241051898884341b4a08914088830144b82040101fe88e442dca19c510c4006d444e20908087883f10145003f402f483fe00ce21de91ea92d274569219b4013403454abf20c1506d2024543c722a1d1e911e1d418da1581055a849e024d21a2004d4822400ce2197c04d887b44520802b404d0032d43ce20f7002ac86f3003e2127c00f48a4f424aa14c125ec83ef448e215110f44024546f1236550f448ba100a20067408b489ba017520efd09ba825444390018c09b800fd017d21971024e005d416aa170407148584011f20efc0478891541d8a218d14e08ac8024d219300e94004d02d200cb520400349428ca0ad112c489c044ac21d3515c88863007d008651f08003d45c8219ed1804013543f8219ec035400ad012e210cc0214865900bd20ea402b48ef401d5005750337310502ed0083405f941df0063214c51f5c0135,
  0x447820c7500e2859700152065112c4892900b5213a8004884704165a336d20e4020500a222f30003800bd000d001b50c128074019d00054057485c703450034401888319448500034101487ff436d002ad1bb4873000cf211c10f588e0d46ed20c2d0fa2015543a023c54093484c000c921190015883194554002d541108687437320c2d12b08871463b4a6050dd802130085206a11aa401cd437c004a402140085032d2132d1b400093445820911085284820365226a1260886f4438820849100c011740bca19f1100c015500ce002050f74006d01d121aad17c88300024d224c402f483d343822144114b486824214a12091c1401c5006d23bb11d208d4d451120d6401b488d4003f217011f50840e00fd21694070884b300a120cd902268424003920c7d229883a34485228a400d883af021e002f40875286945532162c03c800bd015d0036409b4824e442a24381148401c5006300345207000ab410aa1b880e94844b487a002ad041e83c5005d2132c009802eb00250093404d48999441e20de514d884d10405006740218003f0175002d4071482a80245000e403f481a8026d2074008780135021d0021404d484cb004d014951e6800854583207112a209293469b00095103488f100f2206600214844941b1a2391182883d9439e001b410ec0155408480bad1448006d025b00d9400f88791003d2233c0630013d00ad2060110112011025521ffd236000cf47c4005751000849f44720032511600205,
  0x19217c410ec852b492e009e40058000d00bd210d405540045465a20b851ac080e6024500085053282874332005240db880ae02050006403548779019d2282114f081000129216d1127c8415433220ac107268361012e217b51e98020500632110121c48366433220a340c54015547200069d1ac08371005d226ad162401a100d9202e00288858502d2218f1116080b2005d00d9409148601453600455057685eb00d1213c5119c83e903a5201d112888f1e46a121f8402f488e4004d20a5519f88597032d22fe519b483e9478321ea50cf401cd004d21e45149083e944c400524073483fc47982100100ae825445e6209f11a1c822602eb218f800f88697003d22cf402ac8c99466d20f452b6084fc42aaa1aac00f8037b003d2117d11cc845f01cd22251044280e800a2007c405540063026e2038804d4014945f2001751f4531d145182150c06740063015d0045410ec87e84358001751aac8817016b00134091482a5006d217c5238c839d40ffa306d19c48389037b0013404f4049b43da000f53d988477447200d14055484840093211c51d1c01c500d9000f4149489dd456b002f40214011502192143103c287674668220950d6484e100d100cb512b085e000bd4757d1fc000ab46b90069402f48212012e004d5170c8112008121e99012285f54368005d405ac850c01cd2277505aa84ea020d21525059600d5436248c3c0bac882a039522e3801b4844800ab4a5dc0d9487ff45c30021402ac8523,
  0x44e220f50091482ff008e20945148484b147062304808148a23037b20f851168049b42ea468b50ba8817044722124401b484b5418d802f521a401c54785215400bac81640149207f917880085447921e1d19a88228002e22794071400ab012e224a90f6887df02132141c045800bd00854a99d09068361471b208591b8c006d00d5211f102a2004545ed007540d14836842f5002ad05aa8501438220a6c052400d546e921e250bf0830147920021517848785006320ec121e0807844344812c0bac845740a8a0c7d16288478005d006d5235c01c5006d20ac50e8082654304001b51e6c0085043b214010c048060017520bb40cb484c54784202b913888269034520d7007348269464e21c1d1ee08050004d002f51c1c006d430520c0404588198008e006350dd80155449020f140d24804041baa2e050c2800ab446a21305085284b9456e238d11100841101292104400f880ae003d210ad06128a414648238a11fa0885c013520cb11204043b4642210a807148074011620efc04548f4b4332223dc06f8006343fe002151304890343b20017522b8840d011720f94087801c5021d20c400114886f446f220a002388154402b8013525c400d54698001b40bac0155475020f4d1ced211d4268a01d005548e6a4569000f5099681404948204510c7482f2431d2114d0ca0901147aa20f4000548164434921c851a60858c0012214c10c888858002e20f1100ae8361000e20ebc0034843d43dc2114d1c500015,
  0x438820874041888634118a1cec08b403a546d72171c017400ad00652066111a8842401a720c7d190884c2008520fbd0c648601455e21e6409b8847901a14eaa10c64837142b42189c0e9484ed024520600081487174142a189c013401b942b420e7c02f4842347022130d02da839942e021144055484d94597219c109ba8a01437921261028600fd006320a9c0b488611006d2199104620245003e22b5000f48d11005d20d850ebc82a745a82055002ac82f0495e22e75161489794e94001f51558822800bd21825077a857845680018d1970855100a2205010fa0005d45c420efd0c7c83ab004d208591aad2a2b01a1001950ea400ab484547b6402f4004d47d421b19235c82f9435823ffc05549011008e0039505828428012e006252344003d437420edc00f883c5003d20edc069c848142d422a3002888a6c4403204400734852143da0021402ac83c301f1010ec0214840c426ea27250b380063459d2040101fe028d42d4001750cc88b0500a2008b5112c851d4770001b51cd8848f44362090518c8012d4eac001350e20025b43ef214dd20608591460c009551de884fc00bd214c50e0800d542f0000f50dc484e700852102001b483dc41a5a31c513b4866c45b5003940dec871c438223fe516c88751418da15cc05548ffc47d421361107c01554300a1a580214825100ab20f091aa400bd45c121a7d185801cd434021aa10f688ca5442e21311139c884640bcc884c011482d1006d002ac041884d8,
  0x426620cd109951e3b44b42182d062283700015212cd0dd801354332000f400480245003e2341400f4006d464620c80003885be000d20a190d60853741d780055184483c9445220980073486b444fe0003509e0897b469c0018c05f884d741dea0f2509d0005d42b4209410336835c02d220d350e248a694124a0921198084f8448820d2d0e08004d46e42084403f482d5458020cb114e08852450420bb0018c834b00ce222211148003d427a209951ad4855845c121c2c0174824800f221f2106e2835142c920d4402b48659455b209bd0336832c467e209bc0358860944b82108d35a0888801d5229a410ec87d1435820c4510b88ac3034520b0001348534446a214c9154082ad451c2162105aa82f2027f20cb115048870456321305099682ad42982148804b482ec027920da40554851c43bf2266401148879003e2217800f483ac43d349d6d1920851000e520bc80714862d429800bac05f885af00bd20a4115a081fe42f94c12d1948847001b50018d020285c3416fa0ec119f8005d452520bfc0054829b471420eed038e82d5001220e91100c8857002e20ac10a58004d000e20780003485df00ab2151d1b04001545312176504ce82a243a00050511a8000d40e5c99750c28004540e3cc414028884dd007d226e9210482b043af20ebd150c8361431d225ed0f14829000fe008f5107084174142a0a8918188d4100e523a5c035484dd432e217110ce087f9018922d8c06388a08018d20ac0018c8451,
  0x212112c091481ed42ff0081402f482a842c220de111cc8341422c4f38510548390001920e391be083b7405da0db0005881bb049b2096400f886ea003d20e65105486094238000851ca4884f023d005240338837842600006402ad2729423221625153081c1455422e7d08c80063471a206a1098085f54090801751614841900a20073402b48323423621bf50246822943c4219990ad086c94250001350b9802eb447121b0d0c048381434f4a7e50e008381433e004f5094002134248000f5101883bd445420f610f448429025b46c4c0b488317448620efc05ac81d046ab00bad0dd0885c0255210a5168c863c448020b6c06e481c4424121d10021486c344fa211c1279881cf44882219404d482a7022d21ce1132c87dd006321191123c8408406ea0be117c88242449e004d50ae80205005d21c5d0b80821545d82123d077a00ad483e2083d1278867c42f020b91024282db497e2111d20e4837b00ce2102001b482da0525006750a6c82a143d12080807148200004d209d40814832142514c0891aac8cf9446a210bc00548242457c008f512f11d7100122193d0b2000bd439820b68018c01cd000e473f4003483bd43820067400f80015003d20d8c017483bd4084802ad1344000d02eb20891171c846843b622464060c8825036521729132c835240a9a09040914006343bf0057405f400ad44d400175135125ed45500091401348ca544d1213440e94849541e9a170d146000850189001350e7484f8,
  0xce0032402388172005d20a4500c2818543e4205b10b188110019d2070d20c88453430a20f951e308361452e0045502168170013d0071512e08100407fa137522a0824600a921c2d0e608164004d2090112c801d54256002851a7c845643e1214fd02b2818d019d206351040821b42da2066802788221009d2108d02768247440e211110f448190429220ef400f91e79003d204c1069601b549a70035523ac835d4085a04a12124852842f0204913c3083f900ce20fdd0ce082210135205d91980006344f1207c50de884dd4754001750cc8825d4088a2b350ba401354374209750c38015542982214910b8018d043b00135080801c5466820765080081e14322207fd14b48a9b4085a0909163882b84269000f4005483f7424d003b50e00814800120055510448241015d21a1d0ce88e1f000e207fc00348419427e20f651e100015445c21f840bac8224442c46f45098c000d421820ff50838850a421820701404481b10155206950b4881ba023d2127d108c81e1015d21d7d1034834b4232207850ec0842442c24747517f40135405ca0da5033684dd43f4216091694836f4332206810b8001a743c5002a512e8821242e0006850e9085430063217ad0b38829f43a10027404d4879b446820e2509e2875f005d20b2d205081b142242061108780155421d206c4053883ed44e42102402b403a54224213f113848429471b20e410efc824443112285c04b883a847aa21ead37d4836f004d218d805f88a17,
  0x11520d5d0698815141a522b750d41193142a2003150a8401c54351211950d7a861b41b4204e116bc80a0422020784055481324020a23dd08a4837f4406207810db08a4101a7208f521348180436920ccd0aa0811041b400e950fd8808800cf2119106c48138423c2046004d480800155204c905aa810000c920d5d123081e042752083d1e14815d433a20859141c88f7021320411121801c5437a22905360c853045f821a851404811841d02093d120082224200205850c58860100ce208710df880ee41bb20ccd00aa822843112096c0e948104012e206610980825541c420381205884c144414c00d0704830901cd2085913dc82e500d5220ad0a008258453c2034111c80155440e2060108540205023d2072404b801a7008e224dc04d4010d00a100684081481cc41ca20c240554026d488021ba506368110429e20b41092080d000ed47a2d08c8818044f72130509288b6d47290096d0ee88100406180435075e0255458e205510efc82e50245207210dc48645404ca05c1074883fc026e215880bac015545f1206f10eb881cc41d3205000218013540bcc77bd130484dd44d1206c10f14815401c520bdc091400d54284477bd0132827f44cb20d9900ee852d41dea09e5092881f941e820f3d0ab48140012e4a6a90b548299426e80525185881ec41b8a0e350b5481704030a07550998817f42652044117d483c0403bca9e909bc8164454c2085509bc82990063205f0073400cf42c62040101fe8291,
  0x45490d403f88f1b42a8216310216829143f00018d18f91c79425d20cb103c2005d455420b950754015541d501015088485df421b217d50ed00135432320b550aa8004d497b2019801b40085433221e9805548060437b0093507c086d5425020c0400b8003d42144c56d2f0801c541a0008140714805000a12062d07a0006d4248225a5036200bd430e219f108fc804400c50011507888040423f20ba5070c8bd3420620aed077a84dd4214002ac0754817301c52123d0f2401c5008e0087505be86a1433c007150b9086ab02eb2078405548e9d4110a0a4513a8897b4214201e1083083a10021007340218813341824ab050b1883bd012e22a850b600085477620b4c043401830019217dc0bac860942c8005f40058813742062111d03fe80d243242084c04d40155418a000850c84006d043b2014006d48785428a00065078482a2010d207fd1b1882af41d920111180400d5418e201010634015540f0a02d10ea083b141944796d119800cf442e20d7407148cad012e00325114083634142c6f950784818045542148507b889a14336202711e50817941a5a1ab5132080f041dfa1ffd11800155419c2024005f887af419c0055506648179426c004b50664871b40d8a08850e4080824130802850e388179497620a5d127083b1018e205a006348154426220d2d0cfc80cc434d201c10f4c832742b0214850d5084d14034a01a10d2c80c04976210900354814041e4205410d2d1a1b448d497f404588168,
  0x42ac200f109388221017d208ac00f880f1003d47c5503368a9b012e010ed11d083330063211ac013482d54230200a11804836141cc4c4f107b88022005d20081073000634152003f409b48362429a001750a648cfd418820ebd06a0016b4008a1f4402f4812d003e00d1400f5248c41e10013405548e0141882037109a0831b004d209450ab088d942b420d5d171c81e14188000f4071486e902d20018d11588497023d203200554005d413a21d4402ac87ad4139006e5053280fb009320b7c00f885b9003d003f50522004d44440071505e5284c00a2202c10d80837142882071d277484dd41f021b050a44003d4052a029005540063428e20b7d17d4022d0155001740814812b0081009150a9c848d42882196402f483f9012e20fdd0a208483414c0013510bc018342f321bc506d0830944e0005f508f0837541b14959d0544803c4158000f500f68470012e2058c02148357414e205c1061c01c5012d206fc018c81bf418720a65079480284388205910f6c810d4714200880174802000ce213e1072800fd00a2207140188810f41dc22de51798901d012e204fd0022816d44c1223c404b918eb42b4207ec035481fb42322163401b48285417000554013489ba43e420bfd05c0826142e821de90d1084c100cf20d7107e48ae34215004b5057487e842e22050d0800811900c92077407340093414ca050d058481d7003e20ea400f482614148c703d108c8563434122b0d074889c9429800205080c8299,
  0x4221206cd0394820d432a235ad0c08854f0183204d400f88d6b003d21bc503b0847b40f44cb6907688179017d2161503c4013541d7208c50850830942b0219b40418829140f82057d0508006300fd2057c011481d100ce001750a708213049b20f0903c4850a020520c6d0848015540f147b7d0818814d417c0013403c88151021d2051d07628109420420f4d0ca883bd4172205c0033881094338000f50c3881ad4172478a505b4855b412b2059107251961002e2054c071487d94090a429d0c78834d003f20d550c4882b200fd2054d140881ad41ea205e507b925210039206b510200045424e20aa400d887d94214209a50404869103a54848803c881814582210310636856701552040d0c24858c41e12040d04fc8ae3421620bc50b5481714262203dd0858829901b9203dc00980135002520ec4071482914270202b90aa0827501c520c0d07fc003f00fd20d2d1e1c817101cd000e5043481b942c6205c50b8086b342f420f71021600ad410f004d5062c831b418b207fc03c8016b012d00095112c8c3943e4208e403f486f100632105c055481274458492611bf881e341d8226d50b948131005d2054404b880df42e5462e50464807400f2205150bdc84174155495ed078402eb41282047d06d0820741ae2114505cc8131412420575067c85f5423d204c4018c80e5004d204b108188357402ba1e45090c016b48592047c017518c14240212dd0a28811f018321ea50e58037b42be203a5122081b1,
  0x40a621ac1054c82b2419d213751694828540ac211cd0620893d40a72042d054c80b941744ad650276891b418100bad05c4815401892102512908089416e202e50c20867b00ad203a5058884f1432c204a10569301041742049106408140012e0071401b480ed408ea14350a20812140e022364005481ff0245200f1037482df001221aac02b4854b41f8218f517d483c9000e200c00034879b016b4875808b4001540bc200a102f08459435d212150ac8000d006320081060c8b2b440e20a1404d480cd4220002ad05d886f1003f21ca505f481b14008a0aed0a648c3f00ce21471056080f50039202ed0514833640c22109000d800ad418021441098484f1013521ced040c85be428e20985040c809d004d23a5d06480085016b206c50514817940bca035c005520574136208a1132c81650012002b400988d4d00252032d03dc84f3000e228440034006d01b90055400f80015003d008150338836902d2000e50848000d40d4217c504d887c841aa2110904c4815100ce228750f3880a74131214c50b2c006341bc00095047c0245411e001751590842900632193506c401c541b621e410b6c842841b0234ed0d5c82e5005d0013507ec013540da2048d047c8207411e22509148482bb40e800735047880eb024d000f405ac86d742ca240ed06fc826740e221b5d06fc838541bf2073132b800ad004d204853520819540e22063d0ccc8a8741402063d09f8875e475c238ad0da4879341a820eac02b490d1,
  0x40e423a5d0350000d48c02099d082885e840d820f2507a8830901cd23415039080990405229550268823a40aa2132d01c4873b407920ebd03788099032d21a6d0dd4812140db20b7d043121554168217290360852d408f2099d05948222407420c250e0082e540a0201dd01c4815f423821be50df8815140e92066d0484823140be201dd02f282674076208f501d802eb42762027c018c806100ce218f10284812f40b621a6c02b489e1415820ac0017480614150207e102e481e3408821a3d02f8016b40b64a14904a880e7408846525063c89ab40b92038502a280714080203fd02d884dd4250207f9074488614080203fc0134806741c2208c410ec854141fe20751073880b14142a02c5191483e340864720506b880914138207210abc806b40982206d090481e0417a204ec02f480b7003e201e400f489b5409222664033880af40982100404d480f74280206c106b482614094204250ca88071409220a450260811140b80018d12c8809b43b020b7d0250005d42f44ac0c02ac812140b22282c0838808f4278204750c78853441ad2033d06b8004d4274212c5057c80c900a22044402b4854140b0003f502a485434121214890620003d452d205f108ac8198413521f9d0bfc8b9f40c4234ed06e0817241582036c05548510409e205b004d4812700ad25989053481a9433800915044880a141042036d03ac8cb740eb20405051c81bf433221e45051c84854144224550d0400ad4144004d4021480b9,
  0x462a21825009880334025204b101040085404620e4d0178801f4096218550850803f403120315010485434421200e50648804140382042d03108b13402b203dd066c006d4034211f5030c8762403848d2d03a0826140602009501f88069403420f5102e000d5408421aad038887dd41bf22cdd06e11901419a00554033880f64075204150154830140b4200c501c881b342e4009140338802b40504851102b08b81403a203d501b088fd42412152504ec804141132037104c281e140a8205e501ec83ef406e225c514f88636008e4e1b5300083b140a8207fd056484d101c52014503fc01c542002081d37b08361405b23d2d03fc849b406e46a3c091480cb40e722b0c04d48645409c217d402391f21037b202c10264810940e120ec503e881b14058007150dd48447404720291013083d1408c219f10128805540492312d044482c141092290509608654020520415116880874058004d514dc815340822066d027c00d5427e22a1d240480a54052004d50f3c87334082201d506c481b14111471e500f6806f40ae2214901dc83bf4127201ed0a9c8a8940fc21c5d33c0861142a90035501dc805f013520b4d02c4805b00fd2290506d1326240cc20b2d02e880474070201ed024480cb406822a1d0efc015541212012503688357447820ccc03c889b740682030c005484b340af48e1d0d5d1fcf00122293d033c8bdc40742030d01848541000e20f4c003484314c2d005550324001540de20654071485d7,
  0x40b62212d06c401c540b12042d2ec8844b490e22e45033082af00a220d5d040c00ab413e2042c02f489dd429120b6d05d888eb4bc42120d0a388f694065202650b688b81423e4878903012e6b423c21e4503dc840348eb207300bac824f41ae225ed08c482994151204ec04b88b67436c0021402ac810941054878d0da483ef4098479a90408807743b421bc5058128c0409420efc021485e100a249edd0ca08da740c5001b502a8811d4153212d4023882e545380055504988da740e621e6403548111419623ad50b54888940da21191028083ef41764cfb5057681f94195201f509f0881f013521bc50ef48a0b42102098505200155418f225d401b487b701352272501d883c540032155500088003421a20194021484734005205c00554897b4018200152f4c81214177218c511e485c740142036d005400bd401e4a011004488d54010003550ce0826740aca070d040802eb400e21d25003480ff0155002ad0cc88011031520b7d0aec849f408d224650044800d4010225ec01b480b940b8202c501a403a540f5216a50310882d404e2459d00f0801140b22233d01a48e9d41bf20bc90a18814d4048007150984008540462051d07b000bd4033208c403548291012e22f3500c084f14158220b53288842b40392210d327119fc4054002ad00d8006d40d42042500a0814a008e2099d021684b1401f210510294806900d52072404b88b2b40d7485a1008087c14048210210b548825404621c5d0484844b,
  0x15545f850c2482c101c50013501808c4b40aa4739402ac86bd404c227e50ea91a30404a49d4800f88521003d000f5008883b1447e20ac5008081cc00a22021c05548498417a48ad50885167e4064200f10140803341c90055507b0006340572066d02088075003e0017400f4843b418da01bd0dd486014194200a0011482074058204c50110802200bd001350b7c82b240772017d010080a540520018d0445246d408849d8c04b8005d4008800f501c086c1485e2258c0214849502eb20755137480494080203fd0c10004d41b4224e501a1264d00ab2125500e88ae3002e21a4504840155012e234451380003d40612015504f887c840fc21ffc0288817041ec206d5053481794487203c502700045026e49ded0778805740992258c01b483b14112481652450831f41444b75102b2864541b320d0d06e11e5b43672042d02408c9940d420265166c830146b023229023085d140b820635078400bd40e447cc407148121437520f4d1305278140b2222c510a483410085215a5020883b141ea002ad036c815940b24a6790386807740d849e1d1838830947f32338503c0815900d52066d1f208c9940772108d1d3888c94268208a106688cfd41b42018514e08c5d433246da002f4842342622022526c800854085a24a50ab08216006d20d5d064082e501550071501a11c1045d22147516c88c5d407d219f12ef8845140be22acd0a44006d4061460890498850a427c49f6802ac88e44114002f506a51f16,
  0x45be2292d02e0859940992040504d11b7748390007526ac86974090225bd01dc8151409022d6d06391f2e408c20b7c05548785401e205650a608057407000355023083ab01c52166404b88fff4018201ed0b808749408200bad066c81cc4014203e51b5882f3411f2132c01148863401020ac91c28822141222030d01848d05405700814071485f543c94a33101dc80114158221bd0fc482b140774695d40ec00ad40702048515a4816d006321aad05448909428820c6d01c0879140b8207fd1d808231005d2181503fc01c5002e208350b088099012e20b5501a0810b42c22030d018537b343182030d01848159463023049121480c340610073500e8004541142050d47b9152e004d20d3503e081ef4bac20c6d099c829f4444201dd03d08170435722f05042c825100634af5d0348845b4585216bd32708057453e46a0d021c8099005d21e3c00f88061003d2026502b2881b417820d6502948cfd4112216150e5881b1407e4602132d087a940c3214290ccc8537512b21c5d0e400063475c201dd0e388771004d0017501d4859742062042d082880774072206b53828853740cc230e501bc863f00630013502d08061406c216151484015543332085914b8825b005d2018400f883c5003d000f5070d1ec440c046945285c843b4bac4acc100f081a9408421aac018c8601411446b2106548b594085a0605016c0063424c4ac88017486a9004d0017501ec83f9447220fdd00c001c54588205c507a88350,
  0x40b8204551ebc8d8f410120efd04011b914644200f10f6800850015204ed09e88ba9432a20da400491b8b41ad200c1056481594098220e4003882b7000d200a117c9198140940005512f0006d4092200810a608c8a4234000352c04811d41214b1a115c080db0063211310a608eb54008a0dbc0714811144d42356506a489f1005d488cc033888d3438020f153fe48127440320ac90f8086f900154a0ed0060877a421220eac004883094298202e5005088494cae2127c003884f8000d21a5d004112ee004d0005514f085c744d22178d10e0841f439c000350f4126c744d12004522c084dd41282036d0b9401c542ac2116502388249409621305030c89c942122137400f91dc2003d20ef401152ea14504203a50f44871b41d521375015c897b40d22240511c883f240d22300d0ff080b942b0208ad03480063403c20e350a652ca94084001750b951a21429c474e402b48ca5401e4b2bd21b084dd425e004d500cd2189445e0013501ec834d002e214f50a84867b40c32282d042d188602eb4a1ad10a481514288000f4011482f04010234150f448299403a20e1515a0004540572223d10c48291012e23c0d0264801140204686902d08228430e21cd50f28819b0155223ac023885194064200cd0298827540902015d0c38015540a8208590d748543408c49ffd02a08179002e464d10582886f001d2312d0564834b40582072d0fc082e9409c2071d0ee083864082216e5026480a5405221a8500e80045,
  0x41b420efd0de883bf01c52209506c48b8b437a2044514b4881b431e22f050b948261]

private def witK (x : ℕ) : ℕ :=
  (witnessChunks[x/256]?.getD 0 >>> (17 * (x%256))) &&& 32767

private def witEIdx (x : ℕ) : ℕ :=
  (witnessChunks[x/256]?.getD 0 >>> (17 * (x%256) + 15)) &&& 3

private def checkWit (i : ℕ) : Bool :=
  if 10000 ≤ i then true
  else
    let n := i + 15001
    let k := witK i
    let ei := witEIdx i
    0 < k && k < n && ei < 3 && 3 * fastPhi 15 k + fastPhi 15 (n - k) == 6 * eVal ei

private lemma checkWitTile_8_0 : checkTree checkWit 8 0 = true := by decide +kernel
private lemma checkWitTile_8_1 : checkTree checkWit 8 256 = true := by decide +kernel
private lemma checkWitTile_8_2 : checkTree checkWit 8 512 = true := by decide +kernel
private lemma checkWitTile_8_3 : checkTree checkWit 8 768 = true := by decide +kernel
private lemma checkWitTile_8_4 : checkTree checkWit 8 1024 = true := by decide +kernel
private lemma checkWitTile_8_5 : checkTree checkWit 8 1280 = true := by decide +kernel
private lemma checkWitTile_8_6 : checkTree checkWit 8 1536 = true := by decide +kernel
private lemma checkWitTile_8_7 : checkTree checkWit 8 1792 = true := by decide +kernel
private lemma checkWitTile_8_8 : checkTree checkWit 8 2048 = true := by decide +kernel
private lemma checkWitTile_8_9 : checkTree checkWit 8 2304 = true := by decide +kernel
private lemma checkWitTile_8_10 : checkTree checkWit 8 2560 = true := by decide +kernel
private lemma checkWitTile_8_11 : checkTree checkWit 8 2816 = true := by decide +kernel
private lemma checkWitTile_8_12 : checkTree checkWit 8 3072 = true := by decide +kernel
private lemma checkWitTile_8_13 : checkTree checkWit 8 3328 = true := by decide +kernel
private lemma checkWitTile_8_14 : checkTree checkWit 8 3584 = true := by decide +kernel
private lemma checkWitTile_8_15 : checkTree checkWit 8 3840 = true := by decide +kernel
private lemma checkWitTile_8_16 : checkTree checkWit 8 4096 = true := by decide +kernel
private lemma checkWitTile_8_17 : checkTree checkWit 8 4352 = true := by decide +kernel
private lemma checkWitTile_8_18 : checkTree checkWit 8 4608 = true := by decide +kernel
private lemma checkWitTile_8_19 : checkTree checkWit 8 4864 = true := by decide +kernel
private lemma checkWitTile_8_20 : checkTree checkWit 8 5120 = true := by decide +kernel
private lemma checkWitTile_8_21 : checkTree checkWit 8 5376 = true := by decide +kernel
private lemma checkWitTile_8_22 : checkTree checkWit 8 5632 = true := by decide +kernel
private lemma checkWitTile_8_23 : checkTree checkWit 8 5888 = true := by decide +kernel
private lemma checkWitTile_8_24 : checkTree checkWit 8 6144 = true := by decide +kernel
private lemma checkWitTile_8_25 : checkTree checkWit 8 6400 = true := by decide +kernel
private lemma checkWitTile_8_26 : checkTree checkWit 8 6656 = true := by decide +kernel
private lemma checkWitTile_8_27 : checkTree checkWit 8 6912 = true := by decide +kernel
private lemma checkWitTile_8_28 : checkTree checkWit 8 7168 = true := by decide +kernel
private lemma checkWitTile_8_29 : checkTree checkWit 8 7424 = true := by decide +kernel
private lemma checkWitTile_8_30 : checkTree checkWit 8 7680 = true := by decide +kernel
private lemma checkWitTile_8_31 : checkTree checkWit 8 7936 = true := by decide +kernel
private lemma checkWitTile_8_32 : checkTree checkWit 8 8192 = true := by decide +kernel
private lemma checkWitTile_8_33 : checkTree checkWit 8 8448 = true := by decide +kernel
private lemma checkWitTile_8_34 : checkTree checkWit 8 8704 = true := by decide +kernel
private lemma checkWitTile_8_35 : checkTree checkWit 8 8960 = true := by decide +kernel
private lemma checkWitTile_8_36 : checkTree checkWit 8 9216 = true := by decide +kernel
private lemma checkWitTile_8_37 : checkTree checkWit 8 9472 = true := by decide +kernel
private lemma checkWitTile_8_38 : checkTree checkWit 8 9728 = true := by decide +kernel
private lemma checkWitTile_8_39 : checkTree checkWit 8 9984 = true := by decide +kernel
private lemma checkWitTile_8_40 : checkTree checkWit 8 10240 = true := by decide +kernel
private lemma checkWitTile_8_41 : checkTree checkWit 8 10496 = true := by decide +kernel
private lemma checkWitTile_8_42 : checkTree checkWit 8 10752 = true := by decide +kernel
private lemma checkWitTile_8_43 : checkTree checkWit 8 11008 = true := by decide +kernel
private lemma checkWitTile_8_44 : checkTree checkWit 8 11264 = true := by decide +kernel
private lemma checkWitTile_8_45 : checkTree checkWit 8 11520 = true := by decide +kernel
private lemma checkWitTile_8_46 : checkTree checkWit 8 11776 = true := by decide +kernel
private lemma checkWitTile_8_47 : checkTree checkWit 8 12032 = true := by decide +kernel
private lemma checkWitTile_8_48 : checkTree checkWit 8 12288 = true := by decide +kernel
private lemma checkWitTile_8_49 : checkTree checkWit 8 12544 = true := by decide +kernel
private lemma checkWitTile_8_50 : checkTree checkWit 8 12800 = true := by decide +kernel
private lemma checkWitTile_8_51 : checkTree checkWit 8 13056 = true := by decide +kernel
private lemma checkWitTile_8_52 : checkTree checkWit 8 13312 = true := by decide +kernel
private lemma checkWitTile_8_53 : checkTree checkWit 8 13568 = true := by decide +kernel
private lemma checkWitTile_8_54 : checkTree checkWit 8 13824 = true := by decide +kernel
private lemma checkWitTile_8_55 : checkTree checkWit 8 14080 = true := by decide +kernel
private lemma checkWitTile_8_56 : checkTree checkWit 8 14336 = true := by decide +kernel
private lemma checkWitTile_8_57 : checkTree checkWit 8 14592 = true := by decide +kernel
private lemma checkWitTile_8_58 : checkTree checkWit 8 14848 = true := by decide +kernel
private lemma checkWitTile_8_59 : checkTree checkWit 8 15104 = true := by decide +kernel
private lemma checkWitTile_8_60 : checkTree checkWit 8 15360 = true := by decide +kernel
private lemma checkWitTile_8_61 : checkTree checkWit 8 15616 = true := by decide +kernel
private lemma checkWitTile_8_62 : checkTree checkWit 8 15872 = true := by decide +kernel
private lemma checkWitTile_8_63 : checkTree checkWit 8 16128 = true := by decide +kernel
private lemma checkWitTile_9_0 : checkTree checkWit 9 0 = true := bothTrue checkWitTile_8_0 checkWitTile_8_1
private lemma checkWitTile_9_1 : checkTree checkWit 9 512 = true := bothTrue checkWitTile_8_2 checkWitTile_8_3
private lemma checkWitTile_9_2 : checkTree checkWit 9 1024 = true := bothTrue checkWitTile_8_4 checkWitTile_8_5
private lemma checkWitTile_9_3 : checkTree checkWit 9 1536 = true := bothTrue checkWitTile_8_6 checkWitTile_8_7
private lemma checkWitTile_9_4 : checkTree checkWit 9 2048 = true := bothTrue checkWitTile_8_8 checkWitTile_8_9
private lemma checkWitTile_9_5 : checkTree checkWit 9 2560 = true := bothTrue checkWitTile_8_10 checkWitTile_8_11
private lemma checkWitTile_9_6 : checkTree checkWit 9 3072 = true := bothTrue checkWitTile_8_12 checkWitTile_8_13
private lemma checkWitTile_9_7 : checkTree checkWit 9 3584 = true := bothTrue checkWitTile_8_14 checkWitTile_8_15
private lemma checkWitTile_9_8 : checkTree checkWit 9 4096 = true := bothTrue checkWitTile_8_16 checkWitTile_8_17
private lemma checkWitTile_9_9 : checkTree checkWit 9 4608 = true := bothTrue checkWitTile_8_18 checkWitTile_8_19
private lemma checkWitTile_9_10 : checkTree checkWit 9 5120 = true := bothTrue checkWitTile_8_20 checkWitTile_8_21
private lemma checkWitTile_9_11 : checkTree checkWit 9 5632 = true := bothTrue checkWitTile_8_22 checkWitTile_8_23
private lemma checkWitTile_9_12 : checkTree checkWit 9 6144 = true := bothTrue checkWitTile_8_24 checkWitTile_8_25
private lemma checkWitTile_9_13 : checkTree checkWit 9 6656 = true := bothTrue checkWitTile_8_26 checkWitTile_8_27
private lemma checkWitTile_9_14 : checkTree checkWit 9 7168 = true := bothTrue checkWitTile_8_28 checkWitTile_8_29
private lemma checkWitTile_9_15 : checkTree checkWit 9 7680 = true := bothTrue checkWitTile_8_30 checkWitTile_8_31
private lemma checkWitTile_9_16 : checkTree checkWit 9 8192 = true := bothTrue checkWitTile_8_32 checkWitTile_8_33
private lemma checkWitTile_9_17 : checkTree checkWit 9 8704 = true := bothTrue checkWitTile_8_34 checkWitTile_8_35
private lemma checkWitTile_9_18 : checkTree checkWit 9 9216 = true := bothTrue checkWitTile_8_36 checkWitTile_8_37
private lemma checkWitTile_9_19 : checkTree checkWit 9 9728 = true := bothTrue checkWitTile_8_38 checkWitTile_8_39
private lemma checkWitTile_9_20 : checkTree checkWit 9 10240 = true := bothTrue checkWitTile_8_40 checkWitTile_8_41
private lemma checkWitTile_9_21 : checkTree checkWit 9 10752 = true := bothTrue checkWitTile_8_42 checkWitTile_8_43
private lemma checkWitTile_9_22 : checkTree checkWit 9 11264 = true := bothTrue checkWitTile_8_44 checkWitTile_8_45
private lemma checkWitTile_9_23 : checkTree checkWit 9 11776 = true := bothTrue checkWitTile_8_46 checkWitTile_8_47
private lemma checkWitTile_9_24 : checkTree checkWit 9 12288 = true := bothTrue checkWitTile_8_48 checkWitTile_8_49
private lemma checkWitTile_9_25 : checkTree checkWit 9 12800 = true := bothTrue checkWitTile_8_50 checkWitTile_8_51
private lemma checkWitTile_9_26 : checkTree checkWit 9 13312 = true := bothTrue checkWitTile_8_52 checkWitTile_8_53
private lemma checkWitTile_9_27 : checkTree checkWit 9 13824 = true := bothTrue checkWitTile_8_54 checkWitTile_8_55
private lemma checkWitTile_9_28 : checkTree checkWit 9 14336 = true := bothTrue checkWitTile_8_56 checkWitTile_8_57
private lemma checkWitTile_9_29 : checkTree checkWit 9 14848 = true := bothTrue checkWitTile_8_58 checkWitTile_8_59
private lemma checkWitTile_9_30 : checkTree checkWit 9 15360 = true := bothTrue checkWitTile_8_60 checkWitTile_8_61
private lemma checkWitTile_9_31 : checkTree checkWit 9 15872 = true := bothTrue checkWitTile_8_62 checkWitTile_8_63
private lemma checkWitTile_10_0 : checkTree checkWit 10 0 = true := bothTrue checkWitTile_9_0 checkWitTile_9_1
private lemma checkWitTile_10_1 : checkTree checkWit 10 1024 = true := bothTrue checkWitTile_9_2 checkWitTile_9_3
private lemma checkWitTile_10_2 : checkTree checkWit 10 2048 = true := bothTrue checkWitTile_9_4 checkWitTile_9_5
private lemma checkWitTile_10_3 : checkTree checkWit 10 3072 = true := bothTrue checkWitTile_9_6 checkWitTile_9_7
private lemma checkWitTile_10_4 : checkTree checkWit 10 4096 = true := bothTrue checkWitTile_9_8 checkWitTile_9_9
private lemma checkWitTile_10_5 : checkTree checkWit 10 5120 = true := bothTrue checkWitTile_9_10 checkWitTile_9_11
private lemma checkWitTile_10_6 : checkTree checkWit 10 6144 = true := bothTrue checkWitTile_9_12 checkWitTile_9_13
private lemma checkWitTile_10_7 : checkTree checkWit 10 7168 = true := bothTrue checkWitTile_9_14 checkWitTile_9_15
private lemma checkWitTile_10_8 : checkTree checkWit 10 8192 = true := bothTrue checkWitTile_9_16 checkWitTile_9_17
private lemma checkWitTile_10_9 : checkTree checkWit 10 9216 = true := bothTrue checkWitTile_9_18 checkWitTile_9_19
private lemma checkWitTile_10_10 : checkTree checkWit 10 10240 = true := bothTrue checkWitTile_9_20 checkWitTile_9_21
private lemma checkWitTile_10_11 : checkTree checkWit 10 11264 = true := bothTrue checkWitTile_9_22 checkWitTile_9_23
private lemma checkWitTile_10_12 : checkTree checkWit 10 12288 = true := bothTrue checkWitTile_9_24 checkWitTile_9_25
private lemma checkWitTile_10_13 : checkTree checkWit 10 13312 = true := bothTrue checkWitTile_9_26 checkWitTile_9_27
private lemma checkWitTile_10_14 : checkTree checkWit 10 14336 = true := bothTrue checkWitTile_9_28 checkWitTile_9_29
private lemma checkWitTile_10_15 : checkTree checkWit 10 15360 = true := bothTrue checkWitTile_9_30 checkWitTile_9_31
private lemma checkWitTile_11_0 : checkTree checkWit 11 0 = true := bothTrue checkWitTile_10_0 checkWitTile_10_1
private lemma checkWitTile_11_1 : checkTree checkWit 11 2048 = true := bothTrue checkWitTile_10_2 checkWitTile_10_3
private lemma checkWitTile_11_2 : checkTree checkWit 11 4096 = true := bothTrue checkWitTile_10_4 checkWitTile_10_5
private lemma checkWitTile_11_3 : checkTree checkWit 11 6144 = true := bothTrue checkWitTile_10_6 checkWitTile_10_7
private lemma checkWitTile_11_4 : checkTree checkWit 11 8192 = true := bothTrue checkWitTile_10_8 checkWitTile_10_9
private lemma checkWitTile_11_5 : checkTree checkWit 11 10240 = true := bothTrue checkWitTile_10_10 checkWitTile_10_11
private lemma checkWitTile_11_6 : checkTree checkWit 11 12288 = true := bothTrue checkWitTile_10_12 checkWitTile_10_13
private lemma checkWitTile_11_7 : checkTree checkWit 11 14336 = true := bothTrue checkWitTile_10_14 checkWitTile_10_15
private lemma checkWitTile_12_0 : checkTree checkWit 12 0 = true := bothTrue checkWitTile_11_0 checkWitTile_11_1
private lemma checkWitTile_12_1 : checkTree checkWit 12 4096 = true := bothTrue checkWitTile_11_2 checkWitTile_11_3
private lemma checkWitTile_12_2 : checkTree checkWit 12 8192 = true := bothTrue checkWitTile_11_4 checkWitTile_11_5
private lemma checkWitTile_12_3 : checkTree checkWit 12 12288 = true := bothTrue checkWitTile_11_6 checkWitTile_11_7
private lemma checkWitTile_13_0 : checkTree checkWit 13 0 = true := bothTrue checkWitTile_12_0 checkWitTile_12_1
private lemma checkWitTile_13_1 : checkTree checkWit 13 8192 = true := bothTrue checkWitTile_12_2 checkWitTile_12_3
private lemma checkWit_all : checkTree checkWit 14 0 = true := bothTrue checkWitTile_13_0 checkWitTile_13_1

set_option maxRecDepth 50000 in
set_option maxHeartbeats 20000000 in
private lemma prime_eVal (i : ℕ) (hi : i < 3) : (2 ^ eVal i + 3).Prime := by
  interval_cases i
  · have h : 2 ^ eVal 0 + 3 = 13908976937465711096600078626398891812899776992581064189424841418012806069803436530898321493204542046513744141264739720678439654956272568290463281503027843811211021823392143699745652883624633068305241252378852532749105598230661075510635812896975954309914377965895883760737161220166774910038167424447676066270684312523561526010025345027 := by
      rw [twoPow_eq_shiftLeft]
      decide +kernel
    rw [h]
    exact certPrime120
  · have h : 2 ^ eVal 1 + 3 = 29392145799020915820360529950148658790971333173470597132227654062739616291644680034730482849702560509912216694758079047000246245398094216484503842717866321546017277221199943680176327461949451487085805309456252478664093558693475421170513158666359386616551679118889574095089825179039567782281258040824405166424107240700021377434209148110825999078639302784109824695476896212613634081852488010690884578129204889342821483040517575643751434792922414912394467695078935531662069192598956042024980981047457429185377388949433859975257289323374605954282310600673952044911495373010647749329399156163119321894151520259 := by
      rw [twoPow_eq_shiftLeft]
      decide +kernel
    rw [h]
    exact certPrime121
  · rw [show eVal 2 = 4552 by rfl]
    exact prime4552

end TotientCertificate

open TotientCertificate in
theorem OMA.solution : OMA.R_oeis_a234451_R1_H2_R1_H4_R1.H1 := by
  intro n hlo hhi
  set i := n - 15001
  have hi_lt : i < 10000 := by omega
  have hchk := checkTree_sound checkWit 14 0 checkWit_all i (Nat.zero_le i) (by omega)
  unfold checkWit at hchk
  have hnotge : ¬ (10000 ≤ i) := by omega
  rw [if_neg (by simpa using hnotge)] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨hk_pos, hk_lt⟩, hei⟩, heq⟩ := hchk
  have hn_eq : i + 15001 = n := by omega
  rw [hn_eq] at hk_lt heq
  set k := witK i
  set m := n - k
  set ei := witEIdx i
  refine ⟨k, m, eVal ei, hk_pos, by omega, by omega, ?_, prime_eVal ei hei⟩
  rw [fastPhi_spec 15 k (by omega), fastPhi_spec 15 m (by omega)] at heq
  exact heq

