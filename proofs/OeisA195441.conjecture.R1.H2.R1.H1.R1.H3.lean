import OMAReductions.R_OeisA195441_conjecture_R1_H2_R1_H1_R1

-- Step OeisA195441.conjecture.R1.H2.R1.H1.R1.H3: hypothesis H3 of reduction OeisA195441.conjecture.R1.H2.R1.H1.R1
-- Credit: @minimumnz
/-! Multiplicative orders of prime divisors of the plus neighbor. -/
namespace Tri
open Nat

lemma eight {p u : ℕ} (hp : p.Prime) (h2 : 2 < p) (h4 : 4 ∣ u)
    (hd : p ∣ 3^u+1) : 8 < p ∧ p%8=1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨h2⟩
  obtain ⟨v,rfl⟩ := h4
  let a : ZMod p := 3^v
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

lemma ninth {a : ℕ} (ha : 3 ∣ a) (ha3 : 3 ≤ a) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ∣ a^9+1 ∧ 9 ∣ p-1 := by
  have h3 : 3 ≤ a^3 := le_trans ha3 (Nat.le_self_pow (by decide : 3 ≠ 0) a)
  have h6 : a^6 = a^3 * a^3 := by ring
  have hle : a^3 < a^6 := by rw [h6];nlinarith
  let b := a^6-a^3+1
  have hbe : b+a^3 = a^6+1 := by dsimp [b];omega
  have hfac : a^9+1 = b*(a^3+1) := by
    have h : (a^6+1)*(a^3+1) = (b+a^3)*(a^3+1) := by rw [hbe]
    nlinarith
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  have hodd : ¬2 ∣ b := by
    rw [h6] at hbe
    have hm := Nat.mod_two_eq_zero_or_one (a^3)
    have hv : a^3*a^3%2 = a^3%2 := by rw [Nat.mul_mod];rcases hm with h|h <;> rw [h]
    omega
  have h2 : 2 < p := by
    have := hp.two_le
    by_contra! h
    exact hodd ((show p=2 by omega) ▸ hd)
  have hh : p ∣ a^9+1 := by rw [hfac];exact dvd_mul_of_dvd_left hd _
  have h3p : p ≠ 3 := by
    rintro rfl
    have hd' : 3 ∣ a^9 := dvd_pow ha (by decide : 9 ≠ 0)
    have hbad : 3 ∣ 1 := (Nat.dvd_add_right hd').mp hh
    omega
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : (3 : ZMod p) ≠ 0 := by
    have hn : ¬p ∣ 3 := fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 3) h
      omega
    simpa [← ZMod.natCast_eq_zero_iff] using hn
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hh
  push_cast at he
  have hpow : ((a:ZMod p)^2)^9 = 1 := by
    rw [← pow_mul,mul_comm,pow_mul,add_eq_zero_iff_eq_neg.mp he]
    ring
  have hn : ((a:ZMod p)^2)^3 ≠ 1 := by
    intro h
    rw [← pow_mul] at h
    have hq := congrArg (Nat.cast (R:=ZMod p)) hbe
    push_cast at hq
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_add,h] at hq
    have hz : (a:ZMod p)^6 = (1+1)^2 := by rw [← hq,← pow_mul]
    rw [h] at hz
    exact hp3 (by linear_combination -hz)
  have horder : orderOf ((a:ZMod p)^2) = 9 :=
    orderOf_eq_prime_pow (p:=3) (n:=1) hn hpow
  have hne : (a:ZMod p)^2 ≠ 0 := by
    intro hz
    rw [hz] at hpow
    simp at hpow
  exact ⟨p,hp,h2,hh,horder ▸ ZMod.orderOf_dvd_card_sub_one hne⟩
end Tri
/-! Fixed bases for all but one class of exponents. -/
namespace Tri
open Nat

lemma periodic {r d m : ℕ} (h : 3^d % r = 1) (hr : 1 < r) :
    3^m % r = 3^(m%d) % r := by
  have hpow : 3^d ≡ 1 [MOD r] := by rw [Nat.ModEq,h,mod_eq_of_lt hr]
  have hp := (hpow.pow (m/d)).mul_left (3^(m%d))
  rw [one_pow,mul_one,← pow_mul,← pow_add,Nat.mod_add_div] at hp
  exact hp

lemma above_units {p n : ℕ} (hp : 1 < p) (h : p ≤ n) :
    n%p < (digits p n).sum := by
  rw [digits_def' hp (by omega),List.sum_cons]
  have hb : 0 < n/p := Nat.div_pos h (by omega)
  have hz : ∀ L : List ℕ, L.sum = 0 → ofDigits p L = 0 := by
    intro L
    induction L with
    | nil => exact fun _ => rfl
    | cons x l ih =>
      intro hh
      rw [List.sum_cons] at hh
      rw [ofDigits_cons,ih (by omega),mul_zero,add_zero];omega
  by_contra! hh
  have he := hz (digits p (n/p)) (by omega)
  rw [ofDigits_digits] at he
  omega

lemma small {m q : ℕ} (he : q+2=3^m) (h : 61 < q) (hr : m%4=1)
    (h9 : 9 ∣ q+2) (h1 : m%18 ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ q-1 ∧ p ≤ (digits p (q-2)).sum := by
  have h4 : (q+2)%4=3 := by
    rw [he,periodic (by decide : 3^2%4=1) (by decide),show m%2=1 by omega]
    decide
  by_cases h3 : m%18=3
  · have h37 : (q+2)%37=27 := by
      rw [he,periodic (by decide : 3^18%37=1) (by decide),h3]
      decide
    have hm := Nat.modEq_digits_sum 36 37 (by decide) (q-2)
    unfold Nat.ModEq at hm
    have hu := above_units (by decide : 1 < 37) (show 37 ≤ q-2 by omega)
    refine ⟨37,by decide,?_,?_⟩
    · rw [Nat.dvd_iff_mod_eq_zero];omega
    · omega
  · have h19 : 5 < (q-2)%19 ∧ (q-1)%19 ≠ 0 := by
      have hm := periodic (m:=m) (by decide : 3^18%19=1) (by decide)
      rw [← he] at hm
      have ht : m%18 ∈ ([5,7,9,11,13,15,17] : List ℕ) := by simp;omega
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with hh|hh|hh|hh|hh|hh|hh <;> rw [hh] at hm <;> norm_num at hm <;> clear * - hm h <;> omega
    have hm := Nat.modEq_digits_sum 18 19 (by decide) (q-2)
    unfold Nat.ModEq at hm
    have hu := above_units (by decide : 1 < 19) (show 19 ≤ q-2 by omega)
    exact ⟨19,by decide,fun h => h19.2 (dvd_iff_mod_eq_zero.mp h),by omega⟩
end Tri

open Nat Tri

lemma Tri.big {q p : ℕ} (h : 61 < q) (h8 : q%8=1) (h9 : 9 ∣ q+2)
    (hp : 8 < p) (hp8 : p%8=1) (hp9 : 9 ∣ p-1) (hd : p ∣ q+5) :
    ¬p ∣ q-1 ∧ p ≤ (digits p (q-2)).sum := by
  constructor
  · intro hh
    have h6 := Nat.dvd_sub hd hh
    rw [show q+5-(q-1) = 6 by omega] at h6
    have := Nat.le_of_dvd (by decide : 0 < 6) h6
    omega
  by_contra! hs
  have hu : p-7 ≤ (digits p (q-2)).sum := by
    obtain ⟨w,hw⟩ := hd
    have hw0 : 0 < w := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hw;omega)
    have hpw : p ≤ p*w := Nat.le_mul_of_pos_right _ hw0
    have he : q-2 = (p-7) + p*(w-1) := by rw [Nat.mul_sub,mul_one];omega
    rw [he,digits_add p (by omega) _ _ (by omega) (.inl (by omega)),List.sum_cons]
    omega
  have ha := Nat.modEq_digits_sum 8 p hp8 (q-2)
  have hb := Nat.modEq_digits_sum 9 p (by omega) (q-2)
  unfold Nat.ModEq at ha hb
  have hv : (digits p (q-2)).sum = p-2 := by omega
  omega

theorem OMA.solution : OMA.R_OeisA195441_conjecture_R1_H2_R1_H1_R1.H3 := by
  intro q _ h hr hf
  let m := (q+2).primeFactorsList.length
  have he : q+2 = 3^m := by
    refine eq_prime_pow_of_unique_prime_dvd (by omega) ?_
    intro p hp hd
    have := le_maxPrimeFac (by omega) hp hd
    have := hp.two_le
    by_contra! hn
    rw [show p=2 by omega] at hd
    omega
  have hm : 3 < m := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 3) hh
    omega
  have h4 : m%4=1 := by
    have hu := periodic (m:=m) (by decide : 3^4%5=1) (by decide)
    rw [← he] at hu
    have : m%4 < 4 := mod_lt _ (by decide)
    interval_cases m%4 <;> norm_num at hu <;> omega
  have h9 : 9 ∣ q+2 := by rw [he];exact pow_dvd_pow 3 (show 2 ≤ m by omega)
  by_cases hg : m%18=1
  · obtain ⟨u,hu⟩ := (show 9 ∣ m-1 by omega)
    have hu' : u ≠ 0 := by omega
    have ha : 3 ∣ 3^u := dvd_pow_self 3 hu'
    obtain ⟨p,hp,hp2,hd,hp9⟩ := ninth ha (Nat.le_of_dvd (by positivity) ha)
    rw [← pow_mul,mul_comm u 9,← hu] at hd
    obtain ⟨hp8,hpr⟩ := eight hp hp2 (by omega : 4 ∣ m-1) hd
    have h8 : q%8=1 := by
      have hh := periodic (m:=m) (by decide : 3^2%8=1) (by decide)
      rw [← he,show m%2=1 by omega] at hh
      norm_num at hh
      omega
    have h5 : q+5 = 3*(3^(m-1)+1) := by
      have ht : 3^(m-1)*3 = q+2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega),he]
      omega
    exact ⟨p,hp,big h h8 h9 hp8 hpr hp9 (by rw [h5];exact dvd_mul_of_dvd_right hd _)⟩
  · exact small he h h4 h9 hg
