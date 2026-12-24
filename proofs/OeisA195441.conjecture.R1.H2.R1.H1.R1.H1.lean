import OMAReductions.R_OeisA195441_conjecture_R1_H2_R1_H1_R1

-- Step OeisA195441.conjecture.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction OeisA195441.conjecture.R1.H2.R1.H1.R1
-- Credit: @minimumnz
/-! Restrictions on the exponent of the Mersenne prime. -/
namespace Mer
open Nat

lemma periodic {r d m : ℕ} (h : 2^d % r = 1) (hr : 1 < r) :
    2^m % r = 2^(m%d) % r := by
  have hpow : 2^d ≡ 1 [MOD r] := by rw [Nat.ModEq,h,mod_eq_of_lt hr]
  have hp := (hpow.pow (m/d)).mul_left (2^(m%d))
  rw [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at hp
  exact hp

lemma exponent {q : ℕ} (hq : q.Prime) (h : 61 < q) (hr : q % 30 = 1)
    (hf : Nat.maxPrimeFac (q+1) = 2) :
    ∃ m : ℕ, q+1 = 2^m ∧ m.Prime ∧ 5 < m ∧ m%4=1 := by
  have he : q+1 = 2^(q+1).primeFactorsList.length := by
    refine eq_prime_pow_of_unique_prime_dvd (by omega) ?_
    intro p hp hd
    have := le_maxPrimeFac (by omega) hp hd
    have := hp.two_le
    omega
  generalize (q+1).primeFactorsList.length = m at he
  have hm : 5 < m := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    omega
  have hp := (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=m) (by omega) (by rwa [← he,Nat.add_sub_cancel])).2
  refine ⟨m,he,hp,hm,?_⟩
  have ht : 2^(m%4)%5 = 2 := by rw [← periodic (by decide : 2^4%5=1) (by decide),← he];omega
  have : m%4 < 4 := mod_lt _ (by decide)
  interval_cases m%4 <;> norm_num at *

lemma exceptional {m t q : ℕ} (he : q+1=2^m) (hp : m.Prime)
    (hm : 5 < m) (hr : m%4=1) (ht : m-1 = 2^t) : q%175=171 := by
  have ht4 : t%4=0 := by
    have hs : 2^(t%4)%5 = (m-1)%5 := by
      rw [← periodic (by decide : 2^4%5=1) (by decide),← ht]
    have hu : 2^(t%2)%3 = (m-1)%3 := by
      rw [← periodic (by decide : 2^2%3=1) (by decide),← ht]
    have h3 : ¬ 3 ∣ m := fun h => by rcases hp.eq_one_or_self_of_dvd 3 h with h|h <;> omega
    have h5 : ¬ 5 ∣ m := fun h => by rcases hp.eq_one_or_self_of_dvd 5 h with h|h <;> omega
    have : t%4 < 4 := mod_lt _ (by decide)
    have : t%2 < 2 := mod_lt _ (by decide)
    rw [Nat.dvd_iff_mod_eq_zero] at h3 h5
    have h2 : t%2=0 := by
      by_contra! hh
      rw [show t%2 = 1 by omega] at hu
      norm_num at hu
      omega
    by_contra! hh
    have h4 : t%4=2 := by omega
    rw [h4] at hs
    norm_num at hs
    omega
  have h15 : (m-1)%15 = 1 := by
    rw [ht,periodic (by decide : 2^4%15=1) (by decide),ht4]
    decide
  have h60 : m%60 = 17 := by omega
  have h175 := periodic (m:=m) (by decide : 2^60%175=1) (by decide)
  rw [← he,h60] at h175
  norm_num at h175
  omega
end Mer
/-! Residue obstruction for a short base seven expansion. -/
namespace Mer
open Nat

lemma split25 (L : List ℕ) :
    ∃ a b c d : ℕ, a+b+c+d = L.sum ∧ ofDigits 7 L ≡ a+7*b+24*c+18*d [MOD 25] := by
  induction L with
  | nil => exact ⟨0,0,0,0,rfl,by decide⟩
  | cons x L ih =>
    obtain ⟨a,b,c,d,h,he⟩ := ih
    refine ⟨x+d,a,b,c,by simp only [List.sum_cons];omega,?_⟩
    rw [ofDigits_cons]
    apply ((he.mul_left 7).add_left x).trans
    unfold Nat.ModEq
    omega

lemma seven {q : ℕ} (hq : 61 < q) (hr : q % 30 = 1) (he : q % 175 = 171) :
    ¬7 ∣ q-1 ∧ 7 ≤ (digits 7 (q-2)).sum := by
  constructor
  · rw [Nat.dvd_iff_mod_eq_zero];omega
  have hm := Nat.modEq_digits_sum 6 7 (by decide) (q-2)
  unfold Nat.ModEq at hm
  by_contra! h
  have h0 : (q-2)%7 = 1 := by omega
  rw [digits_def' (by decide : 1 < 7) (by omega),List.sum_cons,h0] at hm h
  obtain ⟨a,b,c,d,hs,hd⟩ := split25 (digits 7 ((q-2)/7))
  rw [ofDigits_digits] at hd
  unfold Nat.ModEq at hd
  have hsum : a+b+c+d = 4 := by omega
  have hval : (a+7*b+24*c+18*d)%25 = 24 := by omega
  clear * - hsum hval
  have hc : c ≤ 4 := by omega
  have hd : d ≤ 4 := by omega
  interval_cases c <;> interval_cases d <;> omega
end Mer
/-! A failed witness among factors of q+3 is simple and has p−1 a power of two. -/
namespace Mer
open Nat

lemma bad_factor {p q : ℕ} (hq : 61 < q) (hr : q % 8 = 7)
    (hp : 8 < p) (h8 : p % 8 = 1) (hd : p ∣ q+3)
    (hs : (digits p (q-2)).sum < p) :
    p-1 ∣ q+1 ∧ ¬ p*p ∣ q+3 := by
  obtain ⟨w,hw⟩ := hd
  have hw0 : 0 < w := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hw;omega)
  have hpw : p ≤ p*w := Nat.le_mul_of_pos_right _ hw0
  have hde : q-2 = (p-5) + p*(w-1) := by rw [Nat.mul_sub,mul_one];omega
  have hl := Nat.modEq_digits_sum 8 p h8 (q-2)
  unfold Nat.ModEq at hl
  have hex : digits p (q-2) = (p-5) :: digits p (w-1) := by
    rw [hde, digits_add p (by omega) _ _ (by omega) (.inl (by omega))]
  have hv : (digits p (q-2)).sum = p-4 := by
    have hge : p-5 ≤ (digits p (q-2)).sum := by rw [hex,List.sum_cons];omega
    omega
  constructor
  · have hm := Nat.modEq_digits_sum (p-1) p (by
      rw [Nat.mod_eq_sub_mod (by omega : p-1 ≤ p),show p-(p-1)=1 by omega, mod_eq_of_lt (by omega)]) (q-2)
    rw [hv] at hm
    have ht := hm.add_right 3
    rw [show q-2+3 = q+1 by omega,show p-4+3 = p-1 by omega] at ht
    unfold Nat.ModEq at ht
    rw [Nat.mod_self] at ht
    exact Nat.dvd_iff_mod_eq_zero.mpr ht
  · intro hh
    rw [hw] at hh
    obtain ⟨u,hu⟩ := Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < p) hh
    have hu0 : 0 < u := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hu;omega)
    have hpu : p ≤ p*u := Nat.le_mul_of_pos_right _ hu0
    have he : w-1 = p-1 + p*(u-1) := by rw [Nat.mul_sub,mul_one];omega
    rw [hex,List.sum_cons,he,digits_add p (by omega) _ _ (by omega) (.inl (by omega)),
      List.sum_cons] at hv
    omega
end Mer
/-! Multiplicative orders of prime divisors of the plus neighbor. -/
namespace Mer
open Nat

lemma eight {p u : ℕ} (hp : p.Prime) (h2 : 2 < p) (h4 : 4 ∣ u)
    (hd : p ∣ 2^u+1) : 8 < p ∧ p%8=1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨h2⟩
  obtain ⟨v,rfl⟩ := h4
  let a : ZMod p := 2^v
  have h : a^4 = -1 := by
    rw [← add_eq_zero_iff_eq_neg]
    rw [← ZMod.natCast_eq_zero_iff] at hd
    simpa [a,Nat.mul_comm 4 v,pow_mul] using hd
  have hn : a ≠ 0 := by
    intro hz
    rw [hz] at h
    simp at h
  have ho : orderOf a = 8 := by
    apply orderOf_eq_prime_pow (p:=2) (n:=2)
    · exact h ▸ ZMod.neg_one_ne_one
    · change a^(4*2) = 1
      rw [pow_mul,h];ring
  have hd' := ZMod.orderOf_dvd_card_sub_one hn
  rw [ho] at hd'
  omega

lemma pull {p t d m : ℕ} (hp : p.Prime) (h2 : 2 < p) (ho : Odd d)
    (hd : p ∣ 2^(2^t*d)+1) (hm : p-1 ∣ 2^m) :
    p ∣ 2^(2^t)+1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨h2⟩
  let z : ZMod p := -(2^(2^t : ℕ))
  have hz : z^d = 1 := by
    rw [← ZMod.natCast_eq_zero_iff] at hd
    push_cast at hd
    rw [pow_mul] at hd
    dsimp [z]
    rw [ho.neg_pow,add_eq_zero_iff_eq_neg.mp hd,neg_neg]
  have hn : z ≠ 0 := by
    intro h
    have hd0 : d ≠ 0 := by obtain ⟨k,hk⟩ := ho; omega
    rw [h,zero_pow hd0] at hz
    exact zero_ne_one hz
  have h1 := orderOf_dvd_of_pow_eq_one hz
  have h2' := (ZMod.orderOf_dvd_card_sub_one hn).trans hm
  have he : orderOf z = 1 :=
    Nat.eq_one_of_dvd_coprimes (ho.coprime_two_left.pow_left m) h2' h1
  have hh := pow_orderOf_eq_one z
  rw [he,pow_one] at hh
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  dsimp [z] at hh
  apply add_eq_zero_iff_eq_neg.mpr
  simpa using congrArg Neg.neg hh
end Mer

open Nat Mer

theorem OMA.solution : OMA.R_OeisA195441_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro q hq h hr hf
  obtain ⟨m,he,hp,hm,hr4⟩ := exponent hq h hr hf
  obtain ⟨t,d,ho,ht⟩ := Nat.exists_eq_two_pow_mul_odd (show m-1 ≠ 0 by omega)
  by_cases hd : d = 1
  · rw [hd,mul_one] at ht
    exact ⟨7,by decide,seven h hr (exceptional he hp hm hr4 ht)⟩
  -- In the other case strip the factor belonging to the power-of-two
  -- part of m−1. Any prime of the remaining quotient will work.
  have hu : 2^t < m-1 := by
    have hd' : 1 < d := by obtain ⟨k,hk⟩ := ho;omega
    rw [ht]
    exact lt_mul_of_one_lt_right (by positivity) hd'
  have hdiv : 2^(2^t)+1 ∣ 2^(m-1)+1 := by
    rw [ht,pow_mul]
    simpa using ho.nat_add_dvd_pow_add_pow (2^(2^t)) 1
  obtain ⟨w,hw⟩ := hdiv
  have hw1 : w ≠ 1 := by
    intro h1
    rw [h1,mul_one] at hw
    have hlt : (2:ℕ)^(2^t) < 2^(m-1) := pow_lt_pow_right₀ (by decide) hu
    omega
  obtain ⟨p,hprime,hw'⟩ := Nat.exists_prime_and_dvd hw1
  have hy : p ∣ 2^(m-1)+1 := by rw [hw];exact dvd_mul_of_dvd_right hw' _
  have htwo : 2 < p := by
    have := hprime.two_le
    by_contra! hs
    rw [show p = 2 by omega] at hy
    have heven : 2 ∣ 2^(m-1) := dvd_pow_self 2 (by omega)
    omega
  obtain ⟨h8,hres⟩ := eight hprime htwo (show 4 ∣ m-1 by omega) hy
  have hq3 : q+3 = 2*(2^(m-1)+1) := by
    have hex : 2^(m-1)*2 = q+1 := by rw [← pow_succ,Nat.sub_add_cancel (by omega),he]
    omega
  have hplus : p ∣ q+3 := by rw [hq3];exact dvd_mul_of_dvd_right hy _
  refine ⟨p,hprime,?_,?_⟩
  · intro hminus
    have h4 := Nat.dvd_sub hplus hminus
    rw [show q+3-(q-1) = 4 by omega] at h4
    have := Nat.le_of_dvd (by decide : 0 < 4) h4
    omega
  · by_contra! hs
    have h8q : 8 ∣ q+1 := by rw [he];exact pow_dvd_pow 2 (show 3 ≤ m by omega)
    obtain ⟨hminus,hns⟩ := bad_factor h (by omega) h8 hres hplus hs
    rw [he] at hminus
    rw [ht] at hy
    have hh := pull hprime htwo ho hy hminus
    apply hns
    rw [hq3,hw]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul hh hw') _
