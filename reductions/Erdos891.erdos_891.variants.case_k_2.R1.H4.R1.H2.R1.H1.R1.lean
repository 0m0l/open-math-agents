import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H2_R1
import Mathlib

-- Original submission by TheBeems in #232394. Source before individual review:
-- https://github.com/lefttosolve2/open-math-agents/blob/7a20111d7d1ec179a8e35359191fdef3c27dbd13/reductions/Erdos891.erdos_891.variants.case_k_2.R1.H4.R1.H2.R1.H1.R1.lean
/-!
For `M = 2*3^b` with prime `b ≥ 5`, every window with offset `i ≤ 1`
contains `M+4`. When `b ≡ 1 (mod 4)`, the odd cofactor `3^b+2` is
divisible by five. It cannot be a power of five: modulo nine the
exponent on five would be `5` modulo six, and modulo seven this would
force `b ≡ 0 (mod 6)`. If `b ≡ 5 (mod 6)`, the cofactor is divisible
by seven, whose powers are all one modulo three. Thus a bad window
with `i ≤ 1` requires `b ≡ 7 (mod 12)`.

Both `M+2` and `M+3` occur at every offset. In a bad window their
cofactors must be prime powers: `3^b+1 = 4*p^e` and
`2*3^(b-1)+1 = q^d`. The order of `-3` modulo `p` is `b`, so
`p ≡ 1 (mod 2*b)`. The exponent `e` is odd by a difference of squares.
The exponent `d` is odd by reduction modulo eight. If `d > 1`, the
odd cofactor of `q^d-1` after removing `q-1` is a power of three and
exceeds `d`. Lifting the exponent bounds that cofactor by `d`.
-/

namespace OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H2_R1_H1_R1

open Finset Filter
open scoped ArithmeticFunction.omega
open OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1
open OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H2_R1

private theorem prime_not_dvd_smaller {b c : ℕ} (hb : b.Prime) (hc : 1 < c) (hcb : c < b) :
    ¬ c ∣ b := by
  intro hd
  rcases (Nat.dvd_prime hb).mp hd with h | h <;> omega

private theorem three_pow_add_two_not_five_pow {b : ℕ} (hb : b.Prime) (hb5 : 5 ≤ b) (t : ℕ) :
    3^b+2 ≠ 5^t := by
  intro h
  have h3d : 9 ∣ 3^b := by
    refine ⟨3^(b-2), ?_⟩
    calc
      3^b = 3^(2+(b-2)) := congrArg (fun u : ℕ => 3^u) (by omega)
      _ = _ := by rw [pow_add] <;> rfl
  have h9 : 5^t%9 = 2 := by
    rw [← h, Nat.add_mod, Nat.mod_eq_zero_of_dvd h3d] <;> decide
  have ht : t%6 = 5 := by
    rw [pow_mod_period 5 (k := 6) (m := 9) (by decide) (by decide)] at h9
    have htlt := Nat.mod_lt t (by decide : 0 < 6)
    generalize hr : t%6 = r at h9 htlt ⊢
    interval_cases r <;> norm_num at h9 <;> decide
  have h5 : 5^t%7 = 3 := by
    rw [pow_mod_period 5 (k := 6) (m := 7) (by decide) (by decide), ht] <;> decide
  have h7 := congrArg (fun n : ℕ => n%7) h
  change (3^b+2)%7 = 5^t%7 at h7
  rw [Nat.add_mod, h5] at h7
  have hb7 : 3^b%7 = 1 := by omega
  have hb6 : b%6 = 0 := by
    rw [pow_mod_period 3 (k := 6) (m := 7) (by decide) (by decide)] at hb7
    have hblt := Nat.mod_lt b (by decide : 0 < 6)
    generalize hr : b%6 = r at hb7 hblt ⊢
    interval_cases r <;> norm_num at hb7 <;> decide
  exact prime_not_dvd_smaller hb (by decide : 1 < 3) (by omega)
    (Nat.dvd_of_mod_eq_zero (by omega : b%3 = 0))

private theorem three_pow_add_two_not_seven_pow {b : ℕ} (hb : 0 < b) (t : ℕ) :
    3^b+2 ≠ 7^t := by
  intro h
  have hd : 3 ∣ 3^b := dvd_pow_self 3 hb.ne'
  have hr := congrArg (fun n : ℕ => n%3) h
  change (3^b+2)%3 = 7^t%3 at hr
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.pow_mod] at hr
  norm_num at hr

private theorem plus_four_good {b : ℕ} (hb : b.Prime) (hb5 : 5 ≤ b)
    (hclass : b%4 = 1 ∨ b%6 = 5) : 3 ≤ ω (2*3^b+4) := by
  let A := 3^b+2
  have hlarge : 2 ≤ A := Nat.le_add_left 2 (3^b)
  have htwo : ¬ 2 ∣ A := by
    intro hd
    have hmod := Nat.mod_eq_zero_of_dvd hd
    have ho : 3^b%2 = 1 := by rw [Nat.pow_mod] <;> norm_num
    change (3^b+2)%2 = 0 at hmod
    omega
  have hmul : 2*3^b+4 = 2*A := by dsimp only [A]; ring
  have hgood (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hcd : c ∣ A)
      (hcnot : ∀ t, A ≠ c^t) : 3 ≤ ω (2*A) := by
    obtain ⟨p,hp,hpd,hpc⟩ := exists_prime_ne hlarge hcnot
    have hp2 : p ≠ 2 := fun h => htwo (h ▸ hpd)
    exact three_le_omega (by omega) Nat.prime_two hc hp hc2.symm hp2.symm hpc.symm
      (dvd_mul_right 2 A) (dvd_mul_of_dvd_right hcd 2) (dvd_mul_of_dvd_right hpd 2)
  rw [hmul]
  rcases hclass with h | h
  · have h5 : 5 ∣ A := by
      apply Nat.dvd_of_mod_eq_zero
      change (3^b+2)%5 = 0
      rw [Nat.add_mod, pow_mod_period 3 (k := 4) (m := 5) (by decide) (by decide), h] <;> decide
    exact hgood 5 (by decide) (by decide) h5 (three_pow_add_two_not_five_pow hb hb5)
  · have h7 : 7 ∣ A := by
      apply Nat.dvd_of_mod_eq_zero
      change (3^b+2)%7 = 0
      rw [Nat.add_mod, pow_mod_period 3 (k := 6) (m := 7) (by decide) (by decide), h] <;> decide
    exact hgood 7 (by decide) (by decide) h7 (three_pow_add_two_not_seven_pow hb.pos)

private theorem cofactor_prime_power {a n c : ℕ} (hc : c.Prime) (ha : 1 < a)
    (hca : ¬ c ∣ a) (hn : n ≠ 0) (hcd : c ∣ n) (had : a ∣ n) (hbad : ¬ 3 ≤ ω n) :
    ∃ p e : ℕ, p.Prime ∧ p ≠ c ∧ 0 < e ∧ a = p^e := by
  obtain ⟨p,hp,hpa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  have hpc : p ≠ c := fun h => hca (h ▸ hpa)
  by_cases h : ∃ e : ℕ, a = p^e
  · obtain ⟨e,he⟩ := h
    refine ⟨p,e,hp,hpc,?_,he⟩
    by_contra! hzero
    rw [show e=0 by omega, pow_zero] at he
    omega
  · obtain ⟨q,hq,hqa,hqp⟩ := exists_prime_ne (by omega : 2 ≤ a) fun e he => h ⟨e,he⟩
    have hqc : q ≠ c := fun h => hca (h ▸ hqa)
    exact (hbad (three_le_omega hn hc hp hq hpc.symm hqc.symm hqp.symm hcd
      (hpa.trans had) (hqa.trans had))).elim

private theorem prime_two_b_dvd_sub_one {b p : ℕ} (hb : b.Prime) (hbo : Odd b)
    (hp : p.Prime) (hp₂ : p ≠ 2) (hpd : p ∣ 3^b+1) : 2*b ∣ p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have hsum : (3 : ZMod p)^b+1 = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (3^b+1) p).mpr hpd
    simpa using h
  have h3 : (3 : ZMod p)^b = -1 := by linear_combination hsum
  let x : ZMod p := -3
  have hx : x^b = 1 := by
    dsimp only [x]
    rw [hbo.neg_pow, h3, neg_neg]
  have hx1 : x ≠ 1 := by
    intro h
    change -(3 : ZMod p) = 1 at h
    have hc : ((4 : ℕ) : ZMod p) = 0 := by
      change (4 : ZMod p) = 0
      linear_combination -h
    have hd := (ZMod.natCast_eq_zero_iff 4 p).mp hc
    exact hp₂ (Nat.prime_eq_prime_of_dvd_pow hp Nat.prime_two (show p ∣ 2^2 from hd))
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow hb.ne_zero] at hx
    exact zero_ne_one hx
  have ho : orderOf x = b := by
    rcases (Nat.dvd_prime hb).mp (orderOf_dvd_of_pow_eq_one hx) with h | h
    · exact (hx1 (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have hbd : b ∣ p-1 := by
    rw [← ho]
    exact ZMod.orderOf_dvd_card_sub_one hx0
  have h2d : 2 ∣ p-1 := by
    obtain ⟨k,hk⟩ := hp.even_sub_one hp₂
    exact ⟨k, by omega⟩
  have hpar := Nat.odd_iff.mp hbo
  exact Nat.Prime.dvd_mul_of_dvd_ne (by omega : 2 ≠ b) Nat.prime_two hb h2d hbd

private theorem exponent_of_plus_one_odd {b p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (h : 3^b+1 = 4*p^e) : Odd e := by
  rcases Nat.even_or_odd e with hEven | hOdd
  · obtain ⟨d,hd⟩ := hEven
    have hd0 : d ≠ 0 := by omega
    let t := p^d
    have ht : 2 ≤ t := hp.two_le.trans (Nat.le_self_pow hd0 p)
    rw [hd, pow_add] at h
    change 3^b+1 = 4*(t*t) at h
    have hfac : (2*t-1)*(2*t+1) = 3^b := by
      have hpoly : 2*t*(2*t+1) = 4*(t*t)+2*t := by ring
      rw [Nat.sub_mul, hpoly, one_mul]
      have cancel (x y z : ℕ) (hz : z + 1 = x) : x + y - (y + 1) = z := by omega
      exact cancel _ _ _ h
    have hthree (s : ℕ) (hs : 1 < s) (hsd : s ∣ 3^b) : 3 ∣ s := by
      obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (show s ≠ 1 by omega)
      have heq := Nat.prime_eq_prime_of_dvd_pow hq (by decide : Nat.Prime 3) (hqd.trans hsd)
      simpa only [heq] using hqd
    have hleft : 3 ∣ 2*t-1 := hthree _ (by omega) ⟨2*t+1,hfac.symm⟩
    have hright : 3 ∣ 2*t+1 := hthree _ (by omega) ⟨2*t-1, by rw [mul_comm]; exact hfac.symm⟩
    obtain ⟨u,hu⟩ := hleft
    obtain ⟨v,hv⟩ := hright
    omega
  · exact hOdd

private theorem odd_square_mod_eight {q : ℕ} (hq : Odd q) : q^2%8 = 1 := by
  have hpar : q%8%2 = 1 := by
    have h := Nat.odd_iff.mp hq
    omega
  have hlt := Nat.mod_lt q (by decide : 0 < 8)
  rw [Nat.pow_mod]
  generalize hre : q%8 = r at hpar hlt ⊢
  interval_cases r <;> norm_num at hpar <;> decide

private theorem odd_exponent_of_residue_three {q d : ℕ} (hq : Odd q) (h : q^d%8 = 3) :
    Odd d := by
  rw [pow_mod_period q (k := 2) (m := 8) (by decide) (odd_square_mod_eight hq)] at h
  have hd : d%2 = 1 := by
    by_contra hnot
    rw [show d%2=0 by omega, pow_zero] at h
    norm_num at h
  exact Nat.odd_iff.mpr hd

private theorem cofactor_exponent_eq_one {q d m : ℕ} (hq : q.Prime) (hqo : Odd q)
    (hd : 0 < d) (hdo : Odd d) (hm : 0 < m) (h8 : q^d%8 = 3)
    (h : 2*3^m+1 = q^d) : d = 1 := by
  by_contra hdone
  have hd2 : 2 ≤ d := by omega
  have hq2 := hq.two_le
  have hqpar := Nat.odd_iff.mp hqo
  have hqge : 3 ≤ q := by omega
  have hq3 : q%3 = 1 := by
    have hpow : 3^m%3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 hm.ne')
    have hmod : q^d%3 = 1 := by rw [← h]; omega
    rw [Nat.pow_mod] at hmod
    have hlt := Nat.mod_lt q (by decide : 0 < 3)
    generalize he : q%3 = r at hmod hlt ⊢
    interval_cases r
    · rw [zero_pow hd.ne'] at hmod
      norm_num at hmod
    · rfl
    · rw [pow_mod_period 2 (k := 2) (m := 3) (by decide) (by decide), Nat.odd_iff.mp hdo] at hmod
      norm_num at hmod
  have hqsub : q^d-1 = 2*3^m := by omega
  obtain ⟨c,hfac⟩ := Nat.sub_one_dvd_pow_sub_one q d
  have hc0 : c ≠ 0 := by
    intro he
    rw [he, mul_zero] at hfac
    rw [hfac] at hqsub
    exact (by positivity : 0 < 2*3^m).ne' hqsub.symm
  have hcodd : Odd c := by
    rw [Nat.odd_iff]
    by_contra hpar
    obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero (by omega : c%2=0)
    obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero (by omega : (q-1)%2=0)
    have hfour : 4 ∣ q^d-1 := ⟨v*k, by rw [hfac,hv,hk]; ring⟩
    have hbad := Nat.mod_eq_zero_of_dvd hfour
    omega
  have hcdiv : c ∣ 2*3^m := ⟨q-1, hqsub.symm.trans (hfac.trans (mul_comm _ _))⟩
  have hc3 := (Nat.coprime_two_right.mpr hcodd).dvd_mul_left.mp hcdiv
  have primeThree : Nat.Prime 3 := by decide
  obtain ⟨v,_,hv⟩ := (Nat.dvd_prime_pow primeThree).mp hc3
  have hcproj : 3^c.factorization 3 = c := by rw [hv, Nat.factorization_pow_self primeThree]
  letI : Fact (Nat.Prime 3) := ⟨primeThree⟩
  have hmod : 3 ∣ q-1 := Nat.dvd_of_mod_eq_zero (by omega)
  have hnot : ¬ 3 ∣ q := fun he => by have hzero := Nat.mod_eq_zero_of_dvd he; omega
  have hval := padicValNat.pow_sub_pow (x := q) (y := 1) (p := 3)
    (by decide) hq.one_lt hmod hnot hd.ne'
  rw [one_pow,hfac,padicValNat.mul (by omega) hc0] at hval
  have hsame : c.factorization 3 = d.factorization 3 := by
    rw [Nat.factorization_def c primeThree, Nat.factorization_def d primeThree]
    omega
  have hcle : c ≤ d := by
    rw [← hcproj,hsame]
    exact Nat.ordProj_le 3 hd.ne'
  have hlarge := cofactor_growth (x := q) (v := d) hqge hd2
  have hscale : (q+1)*d = (q-1)*d+2*d := by
    rw [← add_mul, show q-1+2 = q+1 by omega]
  rw [hscale] at hlarge
  have hle := Nat.mul_le_mul_left (q-1) hcle
  omega

private theorem necessary_cofactors {b : ℕ} (hb : b.Prime) (hb5 : 5 ≤ b)
    (hb2 : ¬ 3 ≤ ω (2*3^b+2)) (hb3 : ¬ 3 ≤ ω (2*3^b+3)) :
    (2*3^(b-1)+1).Prime ∧
      ∃ p e : ℕ, p.Prime ∧ Odd e ∧ 2*b ∣ p-1 ∧ 3^b+1 = 4*p^e := by
  have ho : Odd b := hb.odd_of_ne_two (by omega)
  have h8 : 3^b%8 = 3 := pow_three_mod_eight ho
  have hlarge : 9 ≤ 3^b := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show 2 ≤ b by omega)
  let A := (3^b+1)/4
  have hA : 4*A = 3^b+1 := by
    dsimp only [A]
    omega
  have hAodd : ¬ 2 ∣ A := by
    intro h
    have ha := Nat.mod_eq_zero_of_dvd h
    omega
  obtain ⟨p,e,hp,hp₂,he,hpe⟩ := cofactor_prime_power Nat.prime_two
    (show 1 < A by omega) hAodd (show 2*3^b+2 ≠ 0 by omega)
    ⟨3^b+1, by ring⟩ ⟨8, by omega⟩ hb2
  have hpeq : 3^b+1 = 4*p^e := by rw [← hA, hpe]
  have hpd : p ∣ 3^b+1 := by
    rw [hpeq]
    exact dvd_mul_of_dvd_right (dvd_pow_self p he.ne') 4
  let B := 2*3^(b-1)+1
  have hexp : 3^b = 3^(b-1)*3 := calc
    3^b = 3^(b-1+1) := congrArg (fun u : ℕ => 3^u) (by omega)
    _ = _ := pow_succ _ _
  have hBfac : 2*3^b+3 = 3*B := by
    dsimp only [B]
    rw [hexp]
    ring
  have hB8 : B%8 = 3 := by
    have hpar := Nat.odd_iff.mp ho
    have hThree : 3^(b-1)%8 = 1 := by
      rw [pow_mod_period 3 (k := 2) (m := 8) (by decide) (by decide),
        show (b-1)%2=0 by omega] <;> decide
    dsimp only [B]
    omega
  have hB3 : ¬ 3 ∣ B := by
    intro h
    have hm := Nat.mod_eq_zero_of_dvd h
    have hp := Nat.mod_eq_zero_of_dvd (dvd_pow_self 3 (show b-1 ≠ 0 by omega))
    change (2*3^(b-1)+1)%3 = 0 at hm
    omega
  obtain ⟨q,d,hq,_,hd,hqe⟩ := cofactor_prime_power (by decide : Nat.Prime 3)
    (show 1 < B by omega) hB3 (show 2*3^b+3 ≠ 0 by omega)
    ⟨B,hBfac⟩ ⟨3, hBfac.trans (mul_comm _ _)⟩ hb3
  have hqodd : Odd q := by
    apply hq.odd_of_ne_two
    intro h
    have hv : q ∣ B := hqe.symm ▸ dvd_pow_self q hd.ne'
    have hmod := Nat.mod_eq_zero_of_dvd (show 2 ∣ B from h ▸ hv)
    omega
  have hqd : q^d%8 = 3 := by rw [← hqe]; exact hB8
  have hdodd := odd_exponent_of_residue_three hqodd hqd
  have hdone := cofactor_exponent_eq_one hq hqodd hd hdodd (by omega : 0 < b-1) hqd hqe
  rw [hdone, pow_one] at hqe
  have hBprime : B.Prime := by rwa [hqe]
  exact ⟨hBprime,
    p,e,hp,exponent_of_plus_one_odd hp he hpeq,prime_two_b_dvd_sub_one hb ho hp hp₂ hpd,hpeq⟩

/-- Offsets zero and one with prime exponent seven modulo twelve. -/
def H1 : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ b : ℕ, 0 < b → M = 2*3^b → b.Prime → b%12 = 7 →
    (2*3^(b-1)+1).Prime →
    (∃ p e : ℕ, p.Prime ∧ Odd e ∧ 2*b ∣ p-1 ∧ 3^b+1 = 4*p^e) →
    ∀ i : ℕ, i ≤ 1 → ∃ m ∈ Ico (M-i) (M-i+6), 3 ≤ ω m

/-- Offset two with a prime second cofactor and a prime-power first cofactor. -/
def H2 : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ b : ℕ, 0 < b → M = 2*3^b → b.Prime →
    (2*3^(b-1)+1).Prime →
    (∃ p e : ℕ, p.Prime ∧ Odd e ∧ 2*b ∣ p-1 ∧ 3^b+1 = 4*p^e) →
    ∃ m ∈ Ico (M-2) (M-2+6), 3 ≤ ω m

theorem main : H1 → H2 → OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2
  filter_upwards [h1,h2,eventually_gt_atTop (54 : ℕ)] with M h₁ h₂ hM54
  intro b hb0 hM hb i hi
  have hb5 : 5 ≤ b := by
    by_contra! hsmall
    interval_cases b <;> norm_num at hb <;> norm_num at hM <;> omega
  by_contra hbad
  have hbad_at (j : ℕ) (hj : j ∈ Ico (M-i) (M-i+6)) : ¬ 3 ≤ ω j :=
    fun h => hbad ⟨j,hj,h⟩
  have hb2 := hbad_at (M+2) (mem_Ico.mpr ⟨by omega,by omega⟩)
  have hb3 := hbad_at (M+3) (mem_Ico.mpr ⟨by omega,by omega⟩)
  rw [hM] at hb2 hb3
  have hforms := necessary_cofactors hb hb5 hb2 hb3
  by_cases hI : i=2
  · subst i
    exact hbad (h₂ b hb0 hM hb hforms.1 hforms.2)
  have hi1 : i ≤ 1 := by omega
  by_cases hc : b%12=7
  · exact hbad (h₁ b hb0 hM hb hc hforms.1 hforms.2 i hi1)
  have hpar := (hb.eq_two_or_odd).resolve_left (by omega)
  have hmod3 : b%3 ≠ 0 := by
    intro h
    exact prime_not_dvd_smaller hb (by decide : 1 < 3) (by omega) (Nat.dvd_of_mod_eq_zero h)
  have hclass : b%4=1 ∨ b%6=5 := by omega
  exact hbad_at (M+4) (mem_Ico.mpr ⟨by omega,by omega⟩)
    (hM.symm ▸ plus_four_good hb hb5 hclass)

end OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R1_H2_R1_H1_R1
