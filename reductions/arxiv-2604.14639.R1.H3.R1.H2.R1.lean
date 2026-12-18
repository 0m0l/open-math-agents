import OMAReductions.R_arxiv_2604_14639_R1_H3_R1
import Mathlib

/-! Exact base-power congruences for a Glasby–Paseman adjacent tie. -/

namespace GlasbyTieDigits

open Finset


private theorem row_one (n r l a : ℕ) : ∃ W, (∑ i ∈ range (r+1), (n.choose i * a^i)^l) = 1 + a^l*W := by
  refine ⟨∑ i ∈ range r, (n.choose (i+1) * a^i)^l, ?_⟩
  rw [sum_range_succ', mul_sum]
  simp only [Nat.choose_zero_right, pow_zero, mul_one, one_pow, add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ a, ← mul_assoc, mul_pow]
  rw [mul_comm]

private theorem row_three (n r l a : ℕ) (hr : 2 ≤ r) :
    ∃ W, (∑ i ∈ range (r+1), (n.choose i * a^i)^l) = 1 + (a^l)*n^l + (a^l)^2*(n.choose 2)^l + (a^l)^3*W := by
  let B := a^l
  let c := fun i : ℕ => (n.choose i)^l * B^i
  refine ⟨∑ j ∈ range (r-2), (n.choose (j+3))^l * B^j, ?_⟩
  have hrow : (∑ i ∈ range (r+1), (n.choose i * a^i)^l) = ∑ i ∈ range (r+1), c i := by
    apply sum_congr rfl
    intro i _
    dsimp [c,B]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i l]
  rw [hrow, show r+1=3+(r-2) by omega, sum_range_add, mul_sum]
  have hsum : ∑ j ∈ range (r-2), c (3+j) =
      ∑ j ∈ range (r-2), B^3*((n.choose (j+3))^l*B^j) := by
    apply sum_congr rfl
    intro j _
    simp only [c,pow_add,add_comm 3 j]
    ring
  rw [hsum, sum_range_succ, sum_range_succ, sum_range_succ]
  simp [c, B, Nat.choose_one_right]
  ring

/-- A ratio tie forces the first two nonconstant coefficients of the
denominator difference to cancel modulo the square of the power base. -/
theorem tie_second_digit {m a l r : ℕ} (ha : 0 < a) (hr : 2 ≤ r)
    (ht : let R := fun n j : ℕ => ∑ i ∈ range (j+1), (n.choose i*a^i)^l
      R m r * R (r+1) (r+1) = R m (r+1) * R r r) :
    ((a : ℤ)^l)^2 ∣ ((r : ℤ)+1)^l - (r : ℤ)^l +
      (a : ℤ)^l * ((((r+1).choose 2 : ℕ) : ℤ)^l - ((r.choose 2 : ℕ) : ℤ)^l) := by
  let B := a^l
  let row := fun n j : ℕ => ∑ i ∈ range (j+1), (n.choose i*a^i)^l
  let N := row m r
  let D := row r r
  let T := row (r+1) (r+1)
  let v := (m.choose (r+1))^l * B^(r+1)
  have hB : 0 < B := pow_pos ha _
  have hn : row m (r+1) = N+v := by
    change (∑ i ∈ range ((r+1)+1), (m.choose i*a^i)^l) =
      (∑ i ∈ range (r+1), (m.choose i*a^i)^l) + (m.choose (r+1))^l * B^(r+1)
    rw [sum_range_succ]
    congr 1
    dsimp only [B]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (r+1) l]
  change N*T = row m (r+1) * D at ht
  rw [hn, add_mul] at ht
  have hNpos : 0 < N := by obtain ⟨W,hW⟩ := row_one m r l a; change N = _ at hW; omega
  have hDT : D ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ hNpos
    omega
  have hDvd : B^3 ∣ v := dvd_mul_of_dvd_right (Nat.pow_dvd_pow B (by omega)) _
  have hdiff : N*(T-D) = v*D := by rw [Nat.mul_sub, ht]; omega
  have hco : (B^3).Coprime N := by
    obtain ⟨W,hW⟩ := row_one m r l a
    change N = 1+B*W at hW
    rw [hW]
    exact (by simp : B.Coprime (1+B*W)).pow_left 3
  have hd : B^3 ∣ T-D := hco.dvd_of_dvd_mul_left (by
    rw [hdiff]
    exact dvd_mul_of_dvd_left hDvd _)
  obtain ⟨k,hk⟩ := hd
  obtain ⟨U,hU⟩ := row_three r r l a hr
  obtain ⟨W,hW⟩ := row_three (r+1) (r+1) l a (by omega)
  have hu : (D:ℤ) = 1 + (B:ℤ)*(r:ℤ)^l + (B:ℤ)^2*(r.choose 2:ℤ)^l + (B:ℤ)^3*U := by
    exact_mod_cast hU
  have hw : (T:ℤ) = 1 + (B:ℤ)*((r:ℤ)+1)^l + (B:ℤ)^2*((r+1).choose 2:ℤ)^l +
      (B:ℤ)^3*W := by exact_mod_cast hW
  have hki : (T:ℤ)-(D:ℤ) = (B:ℤ)^3*k := by
    exact_mod_cast (show T-D=B^3*k from hk)
  change (B:ℤ)^2 ∣ ((r:ℤ)+1)^l-(r:ℤ)^l +
    (B:ℤ)*(((r+1).choose 2:ℤ)^l-(r.choose 2:ℤ)^l)
  refine ⟨(k:ℤ)-W+U, ?_⟩
  apply mul_left_cancel₀ (show (B:ℤ) ≠ 0 by exact_mod_cast hB.ne')
  rw [hw,hu] at hki
  linear_combination hki

/-- Reduce the exponent of the first-digit obstruction modulo every odd
prime factor before applying the exact lifting-the-exponent identity. -/
theorem first_digit_gcd {a l r p e : ℕ} (hp : p.Prime) (hpo : Odd p)
    (he : 0 < e) (hl : 0 < l) (hpa : p^e ∣ a)
    (hd : a^l ∣ (r+1)^l - r^l) :
    let d := Nat.gcd l (p-1)
    2 ≤ d ∧ p^(e*l - padicValNat p l) ∣ (r+1)^d - r^d := by
  let _ : Fact p.Prime := ⟨hp⟩
  let d := Nat.gcd l (p-1)
  change 2 ≤ d ∧ _
  have hp1 : 0 < p-1 := by have := hp.one_lt; omega
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ hl
  have hev : p^(e*l) ∣ (r+1)^l-r^l := by
    rw [pow_mul]
    exact (pow_dvd_pow_of_dvd hpa l).trans hd
  have hpD : p ∣ (r+1)^l-r^l := (dvd_pow_self _ (Nat.mul_pos he hl).ne').trans hev
  have hlt := Nat.pow_lt_pow_left (Nat.lt_succ_self r) hl.ne'
  have hz := (ZMod.natCast_eq_zero_iff _ p).2 hpD
  rw [Nat.cast_sub hlt.le] at hz
  push_cast at hz
  have hlEq := sub_eq_zero.mp hz
  have hrU : (r : ZMod p) ≠ 0 := by
    intro hh
    rw [hh,zero_pow hl.ne'] at hlEq
    exact (pow_ne_zero l (by simp)) hlEq
  have hsU : (r : ZMod p)+1 ≠ 0 := by
    intro hs
    rw [hs,zero_pow hl.ne'] at hlEq
    exact (pow_ne_zero l hrU) hlEq.symm
  let z : ZMod p := ((r : ZMod p)+1) / (r : ZMod p)
  have hzU : z ≠ 0 := div_ne_zero hsU hrU
  have hzpow : z^l = 1 := by
    dsimp [z]
    rw [div_pow,hlEq,div_self (pow_ne_zero _ hrU)]
  have hpord := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hzU)
  have hlord := orderOf_dvd_iff_pow_eq_one.mpr hzpow
  have hzd : z^d = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd hlord hpord)
  have heqd : ((r:ZMod p)+1)^d = (r:ZMod p)^d := by
    have hh : ((r:ZMod p)+1)^d / (r:ZMod p)^d = 1 := by simpa [z,div_pow] using hzd
    exact (div_eq_iff (pow_ne_zero _ hrU)).mp hh |>.trans (one_mul _)
  have hlt' := Nat.pow_lt_pow_left (Nat.lt_succ_self r) hdpos.ne'
  have hpBase : p ∣ (r+1)^d-r^d := by
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [Nat.cast_sub hlt'.le]
    push_cast
    exact sub_eq_zero.mpr heqd
  have hd2 : 2 ≤ d := by
    by_contra! hbad
    have hOne : d = 1 := by omega
    rw [hOne,pow_one,pow_one,Nat.add_sub_cancel_left] at hpBase
    exact hp.not_dvd_one hpBase
  refine ⟨hd2,?_⟩
  obtain ⟨k,hk⟩ := Nat.gcd_dvd_left l (p-1)
  change l = d*k at hk
  have hk0 : k ≠ 0 := by intro h; simp [h] at hk; omega
  have hsN : ¬ p ∣ (r+1)^d := by
    intro hpDiv
    apply hsU
    exact_mod_cast (ZMod.natCast_eq_zero_iff (r+1) p).2 (hp.dvd_of_dvd_pow hpDiv)
  have hval := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (Nat.sub_ne_zero_of_lt hlt)).mp hev
  rw [hk, pow_mul, pow_mul, padicValNat.pow_sub_pow hpo hlt' hpBase hsN hk0] at hval
  have hkl : padicValNat p k ≤ padicValNat p l := by
    have hlval := padicValNat.mul (p := p) hdpos.ne' hk0
    have hlval' : padicValNat p l = padicValNat p d + padicValNat p k := by
      simpa only [← hk] using hlval
    omega
  apply (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (Nat.sub_ne_zero_of_lt hlt')).mpr
  have hevle : e*l ≤ padicValNat p ((r+1)^d-r^d) + padicValNat p l := by
    simpa only [← hk] using (hval.trans (Nat.add_le_add_left hkl _))
  exact Nat.sub_le_iff_le_add.mpr hevle

private theorem choose_two_mod_three (n : ℕ) (hn : 1 ≤ n) :
    (n.choose 2 : ZMod 3) * 2 = (n : ZMod 3) * ((n:ZMod 3)-1) := by
  have h := congrArg (fun z : ℕ => (z:ZMod 3)) (Nat.choose_succ_right_eq n 1)
  simpa [Nat.choose_one_right, Nat.cast_sub hn] using h

/-- At a two-digit tie with weight divisible by three, the first
valuation is exact. In particular excessive divisibility of `2*r+1`
contradicts the next digit. -/
theorem three_exact {a l r : ℕ} (ha : 0 < a) (h3 : 3 ∣ a) (hl : 0 < l) (hr : 2 ≤ r)
    (hf : a^l ∣ (r+1)^l-r^l)
    (hs : ((a:ℤ)^l)^2 ∣ ((r:ℤ)+1)^l-(r:ℤ)^l +
      (a:ℤ)^l*(((r+1).choose 2:ℤ)^l-(r.choose 2:ℤ)^l)) :
    padicValNat 3 (2*r+1) + padicValNat 3 l = l*padicValNat 3 a := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hg := first_digit_gcd (p := 3) (e := 1) Nat.prime_three (by decide)
    (by decide) hl (by simpa using h3) hf
  have hD := Nat.gcd_le_right l (by decide : 0 < 3-1)
  have hd : Nat.gcd l (3-1) = 2 := by dsimp only at hg; omega
  obtain ⟨k,hk⟩ := (show 2 ∣ l from hd ▸ Nat.gcd_dvd_left l (3-1))
  have hk0 : k ≠ 0 := by intro h; simp [h] at hk; omega
  have hvalLt : padicValNat 3 l < l := by
    have hpow (j : ℕ) : j < 3^j := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ]; omega
    exact (hpow _).trans_le (Nat.le_of_dvd hl (pow_padicValNat_dvd))
  have hbase : (r+1)^2-r^2 = 2*r+1 := by
    rw [show (r+1)^2 = r^2+(2*r+1) by ring, Nat.add_sub_cancel_left]
  have h3r : 3 ∣ 2*r+1 := by
    dsimp only at hg
    rw [hd,one_mul,hbase] at hg
    exact (dvd_pow_self 3 (by omega)).trans hg.2
  have hrmod : r % 3 = 1 := by omega
  have hR : (r:ZMod 3) = 1 := by rw [← ZMod.natCast_mod r 3, hrmod]; rfl
  have c0 : (r.choose 2:ZMod 3) = 0 := by
    apply mul_right_cancel₀ (show (2:ZMod 3) ≠ 0 by decide)
    rw [choose_two_mod_three r (by omega), hR]; norm_num
  have c1 : ((r+1).choose 2:ZMod 3) = 1 := by
    apply mul_right_cancel₀ (show (2:ZMod 3) ≠ 0 by decide)
    rw [choose_two_mod_three (r+1) (by omega)]
    push_cast
    rw [hR]
    norm_num
  let B := a^l
  let Δ := (r+1)^l-r^l
  let C := ((r+1).choose 2:ℤ)^l-(r.choose 2:ℤ)^l
  have hB : 0 < B := pow_pos ha _
  have hlt := Nat.pow_lt_pow_left (Nat.lt_succ_self r) hl.ne'
  obtain ⟨w,hw⟩ := hf
  have hw0 : w ≠ 0 := by
    have hpos : 0 < Δ := Nat.sub_pos_of_lt hlt
    change Δ=B*w at hw
    intro h
    rw [h,mul_zero] at hw
    omega
  have hwi : ((r:ℤ)+1)^l-(r:ℤ)^l = (B:ℤ)*w := by
    have hcast := congrArg (fun n : ℕ => (n:ℤ)) (show Δ=B*w from hw)
    simpa only [Δ,Nat.cast_sub hlt.le,Nat.cast_add,Nat.cast_succ,Nat.cast_pow,Nat.cast_mul,Nat.cast_one] using hcast
  have hsum : (B:ℤ) ∣ (w:ℤ)+C := by
    apply (mul_dvd_mul_iff_left (show (B:ℤ) ≠ 0 by exact_mod_cast hB.ne')).mp
    rw [← pow_two, mul_add, ← hwi]
    exact hs
  have hB3 : 3 ∣ B := h3.trans (dvd_pow_self _ hl.ne')
  have hsum3 : (3:ℤ) ∣ (w:ℤ)+C := (by exact_mod_cast hB3 : (3:ℤ) ∣ (B:ℤ)).trans hsum
  have hnc : ¬ 3 ∣ w := by
    intro hw3
    have hw3i : (3:ℤ) ∣ (w:ℤ) := by exact_mod_cast hw3
    have hc3 : (3:ℤ) ∣ C := by
      simpa [add_comm (w:ℤ) C] using hsum3.sub hw3i
    have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd C 3).mpr hc3
    dsimp [C] at hzero
    push_cast at hzero
    rw [c0,c1,zero_pow hl.ne',one_pow,sub_zero] at hzero
    exact (by decide : (1:ZMod 3) ≠ 0) hzero
  have hvalΔ : padicValNat 3 Δ = l*padicValNat 3 a := by
    rw [show Δ=B*w from hw, padicValNat.mul hB.ne' hw0,
      padicValNat.eq_zero_of_not_dvd hnc, add_zero]
    exact padicValNat.pow _ _
  have hlt2 := Nat.pow_lt_pow_left (Nat.lt_succ_self r) (by decide : 2 ≠ 0)
  have h3D : 3 ∣ (r+1)^2-r^2 := by rw [hbase]; exact h3r
  have hunit : ¬ 3 ∣ (r+1)^2 := by
    intro h
    have h' := Nat.prime_three.dvd_of_dvd_pow h
    omega
  have hL := padicValNat.pow_sub_pow (p := 3) (by decide) hlt2 h3D hunit hk0
  have hΔ : ((r+1)^2)^k-(r^2)^k = Δ := by dsimp [Δ]; rw [← pow_mul, ← pow_mul, ← hk]
  rw [hΔ,hbase,hvalΔ] at hL
  have hvalL : padicValNat 3 l = padicValNat 3 k := by
    rw [hk, padicValNat.mul (by decide : (2:ℕ) ≠ 0) hk0,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬ (3:ℕ) ∣ 2), zero_add]
  rw [hvalL]
  exact hL.symm

end GlasbyTieDigits

namespace OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1

open Finset OMA.S_arxiv_2604_14639 GlasbyTieDigits

private theorem sum_positive (n r l a : ℕ) :
    0 < ∑ i ∈ range (r+1), (n.choose i * a^i)^l := by
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,mem_range.mpr (Nat.succ_pos r),by simp⟩

/-- The weight-one case, where the base-power digit tests are vacuous. -/
def H1 : Prop := ∀ l m r : ℕ, 0 < l → 2 ≤ m → l < m^3*(m+1) →
  m%2+1 < m/2 → 1 ≤ r → 2*r+2 ≤ m → (m+3)/3 = r →
  x m l 1 (r-1) ≤ x m l 1 r → x m l 1 r ≠ x m l 1 (r+1)

/-- The odd-weight case with the second-digit test and exact ternary
valuation whenever the weight is divisible by three. -/
def H2 : Prop := ∀ l a m r : ℕ, 0 < l → 3 ≤ a → Odd a → 2 ≤ m →
  l < m^3*(m+1) → a*(m%2+1) < m/2 → 2 ≤ r → 2*r+2 ≤ m →
  (a*m+a+2)/(2*a+1) = r →
  (a : ℤ)^l ∣ ((r:ℤ)+1)^l-(r:ℤ)^l →
  (((a:ℤ)^l)^2 ∣ ((r:ℤ)+1)^l-(r:ℤ)^l +
    (a:ℤ)^l*(((r+1).choose 2:ℤ)^l-(r.choose 2:ℤ)^l)) →
  (∀ p e : ℕ, p.Prime → Odd p → 0 < e → p^e ∣ a →
    let d := Nat.gcd l (p-1)
    2 ≤ d ∧ p^(e*l-padicValNat p l) ∣ (r+1)^d-r^d) →
  (3 ∣ a → padicValNat 3 (2*r+1)+padicValNat 3 l = l*padicValNat 3 a) →
  x m l (a:ℝ) (r-1) ≤ x m l (a:ℝ) r →
  x m l (a:ℝ) r ≠ x m l (a:ℝ) (r+1)

theorem main : H1 → H2 → OMA.R_arxiv_2604_14639_R1_H3_R1.H2 := by
  intro hOne hOdd l a m r hl ha hoa hm hlb hw hr hrm hloc hf hascent
  by_cases ha1 : a = 1
  · subst a
    have hleft : x m l 1 (r-1) ≤ x m l 1 r := by
      simpa only [Nat.cast_one] using hascent
    simpa only [Nat.cast_one] using hOne l m r hl hm hlb (by simpa using hw) hr hrm
      (by simpa only [one_mul,mul_one,Nat.add_assoc] using hloc) hleft
  have ha3 : 3 ≤ a := by have := Nat.odd_iff.mp hoa; omega
  have hrl : 2 ≤ r := by
    have he := Nat.div_mul_le_self (a*m+a+2) (2*a+1)
    have hh := Nat.lt_mul_div_succ (a*m+a+2) (by omega : 0 < 2*a+1)
    rw [hloc] at hh
    by_contra! hs
    have hr1 : r = 1 := by omega
    rw [hr1] at hh hrm
    nlinarith [Nat.mul_le_mul_left a (show 4 ≤ m by omega)]
  have hlt := Nat.pow_lt_pow_left (Nat.lt_succ_self r) hl.ne'
  have hfn : a^l ∣ (r+1)^l-r^l := by
    exact_mod_cast (show ((a^l:ℕ):ℤ) ∣ ((((r+1)^l-r^l):ℕ):ℤ) from by
      simpa [Nat.cast_sub hlt.le] using hf)
  intro ht
  let R := fun n j : ℕ => ∑ i ∈ range (j+1), (n.choose i*a^i)^l
  have ht' : (R m r:ℝ)/(R r r:ℝ) = (R m (r+1):ℝ)/(R (r+1) (r+1):ℝ) := by
    simpa [x,R] using ht
  have hpos (n j : ℕ) : (R n j:ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (sum_positive n j l a))
  have hcross : R m r * R (r+1) (r+1) = R m (r+1) * R r r := by
    exact_mod_cast (div_eq_div_iff (hpos r r) (hpos (r+1) (r+1))).mp ht'
  have hs := tie_second_digit ha hrl hcross
  have hg (p e : ℕ) (hp : p.Prime) (hpo : Odd p) (he : 0 < e) (hpa : p^e ∣ a) :=
    first_digit_gcd hp hpo he hl hpa hfn
  have h3 (hd : 3 ∣ a) := three_exact ha hd hl hrl hfn hs
  exact (hOdd l a m r hl ha3 hoa hm hlb hw hrl hrm hloc hf hs hg h3 hascent) ht

end OMA.R_arxiv_2604_14639_R1_H3_R1_H2_R1
