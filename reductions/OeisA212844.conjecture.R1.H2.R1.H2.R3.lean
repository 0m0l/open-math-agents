import OMAReductions.R_OeisA212844_conjecture_R1_H2_R1
import Mathlib

/-!
# Completing a short modulus by a prime

Reduction OeisA212844.conjecture.R1.H2.R1.H2.R3 of step OeisA212844.conjecture.R1.H2.R1.H2
Credit: @cngilliland

Write B = 2^v and T = 2^(B+2-v). Any odd divisor m of
gcd(T-h, (2^B)^2-1) gives the right residue at B*m modulo m, and
every odd multiple retains that property. Even when m is too small,
an odd prime q not dividing m can complete the index if it divides
2^(B*m+2)-B*h. Separately, two primes can certify each other using
the two shifted powers, without dividing the original difference.

For example, at v = 8 one can take m = 2^128+1, h = 3*m-2^122 and
q = 7. Then T-h = m*(2^122-3) and m < h < 7*m. The new prime does
not divide the original difference.

The exponent simplification for primes follows the parent chain (R1).
-/

open OeisA212844
namespace OMA.R_OeisA212844_conjecture_R1_H2_R1_H2_R3
/-- Multiplying the exponent by the modulus preserves the power mod a prime. -/
private theorem drop_prime (C p : ℕ) (hp : p.Prime) :
    2^(C*p+2) ≡ 2^(C+2) [MOD p] := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  push_cast
  rw [pow_add, pow_add, Nat.mul_comm C p, pow_mul, ZMod.pow_card]

private theorem combine {v h m q : ℕ} (hm : Odd m) (hq : Odd q)
    (hc : m.Coprime q) (big : h < m*q)
    (left : 2^(2^v*(m*q)+2) ≡ 2^v*h [MOD m])
    (right : 2^(2^v*(m*q)+2) ≡ 2^v*h [MOD q]) :
    a (2^v*(m*q)) = 2^v*h := by
  have hp : 0 < 2^v := by positivity
  apply Nat.mod_eq_of_modEq _ (Nat.mul_lt_mul_of_pos_left big hp)
  apply (Nat.modEq_and_modEq_iff_modEq_mul ((hm.mul hq).coprime_two_left.pow_left v)).mp
  have he : v ≤ 2^v*(m*q)+2 := by
    have := v.lt_two_pow_self
    have := Nat.le_mul_of_pos_right (2^v) (by omega : 0 < m*q)
    omega
  exact ⟨(Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 he)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm,
    (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨left,right⟩⟩

/-- A pair of mutual prime divisors of the shifted powers. Neither prime
is required to divide the original difference. -/
private theorem prime_pair {v h p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (op : Odd p) (oq : Odd q) (ne : p ≠ q) (big : h < p*q)
    (left : 2^(2^v*q+2) ≡ 2^v*h [MOD p])
    (right : 2^(2^v*p+2) ≡ 2^v*h [MOD q]) :
    a (2^v*(p*q)) = 2^v*h := by
  apply combine op oq ((Nat.coprime_primes hp hq).mpr ne) big
  · rw [mul_comm p q, ← mul_assoc]
    exact (drop_prime _ _ hp).trans left
  · rw [← mul_assoc]
    exact (drop_prime _ _ hq).trans right

private theorem odd_power {m b : ℕ} (hb : b^2 ≡ 1 [MOD m]) {r : ℕ} (hr : Odd r) :
    b^r ≡ b [MOD m] := by
  obtain ⟨k,rfl⟩ := hr
  rw [pow_succ, pow_mul]
  simpa only [one_pow, one_mul] using (hb.pow k).mul_right b

/-- A small odd modulus can be completed by a prime, even when the power
is an arbitrary square root of one on that modulus. -/
private theorem extend {v h m q : ℕ} (hm : Odd m) (hq : q.Prime) (oq : Odd q)
    (hc : m.Coprime q) (big : h < m*q)
    (period : (2^(2^v*m))^2 ≡ 1 [MOD m])
    (left : 2^(2^v*m+2) ≡ 2^v*h [MOD m])
    (right : 2^(2^v*m+2) ≡ 2^v*h [MOD q]) :
    a (2^v*(m*q)) = 2^v*h := by
  apply combine hm oq hc big
  · rw [← mul_assoc, pow_add, pow_mul (2:ℕ) (2^v*m)]
    rw [pow_add] at left
    exact ((odd_power period oq).mul_right _).trans left
  · rw [← mul_assoc]
    exact (drop_prime _ _ hq).trans right

private theorem lifts {v h m : ℕ} (hm : Odd m) (lt : h < 2^(2^v+2-v))
    (hd : m ∣ Nat.gcd (2^(2^v+2-v)-h) ((2^(2^v))^2-1)) :
    (2^(2^v*m))^2 ≡ 1 [MOD m] ∧ 2^(2^v*m+2) ≡ 2^v*h [MOD m] := by
  have dh := dvd_trans hd (Nat.gcd_dvd_left _ _)
  have dp := dvd_trans hd (Nat.gcd_dvd_right _ _)
  have he : (2^(2^v))^2 ≡ 1 [MOD m] :=
    ((Nat.modEq_iff_dvd' (by positivity : 0 < (2^(2^v))^2)).mpr dp).symm
  have reduce : 2^(2^v*m) ≡ 2^(2^v) [MOD m] := by
    rw [pow_mul]
    exact odd_power he hm
  refine ⟨(reduce.pow 2).trans he, ?_⟩
  have hs : 2^v+2 = v+(2^v+2-v) := by have := v.lt_two_pow_self; omega
  have res : 2^(2^v+2) ≡ 2^v*h [MOD m] := by
    rw [hs,pow_add]
    exact ((Nat.modEq_iff_dvd' lt.le).mpr dh).symm.mul_left _
  rw [pow_add] at res ⊢
  exact (reduce.mul_right _).trans res

private theorem direct {v h m : ℕ} (hm : Odd m) (big : h < m)
    (left : 2^(2^v*m+2) ≡ 2^v*h [MOD m]) : a (2^v*m) = 2^v*h := by
  have ha : v ≤ 2^v*m+2 := by
    have := v.lt_two_pow_self
    have := Nat.le_mul_of_pos_right (2^v) (by omega : 0 < m)
    omega
  apply Nat.mod_eq_of_modEq _ (Nat.mul_lt_mul_of_pos_left big (by positivity))
  exact (Nat.modEq_and_modEq_iff_modEq_mul (hm.coprime_two_left.pow_left v)).mp
    ⟨(Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 ha)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm, left⟩

private lemma modpow {b d m n r : ℕ} (base : b^d ≡ 1 [MOD m]) (hr : n ≡ r [MOD d])
    (small : r < d) : b^n ≡ b^r [MOD m] := by
  have e : n%d = r := Eq.trans hr (Nat.mod_eq_of_lt small)
  conv_lhs => rw [← Nat.mod_add_div n d, pow_add, pow_mul]
  simpa only [e,one_pow,mul_one] using (base.pow (n/d)).mul_left (b^(n%d))

private lemma residues (v A m : ℕ) (hv : v ≡ 2 [MOD 6])
    (ha : 2^v = 2*A) (hm : m = 2^A+1) :
    2^v ≡ 4 [MOD 7] ∧ m ≡ 5 [MOD 7] ∧ 2^(2^v*m+2) ≡ 2 [MOD 7] := by
  have t : 2^v ≡ 4 [MOD 7] :=
    modpow (b:=2) (by decide : 2^6 ≡ 1 [MOD 7]) hv (by decide)
  have u : 2^v ≡ 1 [MOD 3] := (modpow (b:=2)
    (by decide : 2^6 ≡ 1 [MOD 3]) hv (by decide)).trans (by decide)
  have a3 : A ≡ 2 [MOD 3] := by
    rw [ha] at u
    unfold Nat.ModEq at u ⊢
    omega
  have a2 : A ≡ 0 [MOD 2] := by
    have v2 : 2 ≤ v := by unfold Nat.ModEq at hv; omega
    have d : 4 ∣ 2^v := pow_dvd_pow 2 v2
    rw [ha] at d
    unfold Nat.ModEq
    omega
  have m3 : m ≡ 2 [MOD 3] := by
    rw [hm]
    exact (modpow (b:=2) (by decide : 2^2 ≡ 1 [MOD 3]) a2 (by decide)).add_right 1
  refine ⟨t, ?_, ?_⟩
  · rw [hm]
    exact (modpow (b:=2) (by decide : 2^3 ≡ 1 [MOD 7]) a3 (by decide)).add_right 1
  · have d : 2^v*m+2 ≡ 1 [MOD 3] := ((u.mul m3).add_right 2).trans (by decide)
    exact modpow (b:=2) (by decide : 2^3 ≡ 1 [MOD 7]) d (by decide)

private lemma family_index {v A m h : ℕ} (hv : v ≡ 2 [MOD 6])
    (ha : 2^v = 2*A) (hm : m = 2^A+1) (om : Odd m)
    (big : h < m*7) (et : 2^v*h + 4*m = 3*2^v*m + 4) :
    a (2^v*(m*7)) = 2^v*h := by
  obtain ⟨v7,m7,right⟩ := residues v A m hv ha hm
  have prime : Nat.Prime 7 := by decide
  have co : m.Coprime 7 := by
    apply (prime.coprime_iff_not_dvd.mpr _).symm
    intro d
    have h0 := (Nat.modEq_zero_iff_dvd.mpr d).symm.trans m7
    exact (by decide : ¬ 0 ≡ 5 [MOD 7]) h0
  have p : 2^(2^v) ≡ 1 [MOD m] := by
    have em : (2:ZMod m)^A+1 = 0 := by
      rw [hm]
      simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
        ZMod.natCast_self (2^A+1)
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast
    rw [ha, mul_comm 2 A, pow_mul, eq_neg_of_add_eq_zero_left em]
    norm_num
  have pm : 2^(2^v*m) ≡ 1 [MOD m] := by
    rw [pow_mul]
    simpa only [one_pow] using p.pow m
  have ez (k : ℕ) : k*m ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
  apply extend om prime (by decide) co big (by simpa using pm.pow 2)
  · have res : 2^v*h ≡ 4 [MOD m] := by
      apply Nat.ModEq.add_right_cancel (ez 4)
      rw [et,add_zero]
      simpa only [zero_add] using (ez (3*2^v)).add_right 4
    rw [pow_add]
    exact (pm.mul_right 4).trans res.symm
  · apply right.trans
    symm
    apply Nat.ModEq.add_right_cancel (m7.mul_left 4)
    rw [et]
    exact ((((v7.mul_left 3).mul m7).add_right 4).trans (by decide))

/-- A doubly exponential family strictly inside the smooth-difference range.
The odd modulus m is too small by itself. Multiplying it by seven works. -/
theorem fermat_family (k : ℕ) :
    let v := 6*k+8
    let A := 2^(v-1)
    let m := 2^A+1
    let r := 2^(A+2-v)
    let h := 3*m-r
    Odd h ∧ 13 ≤ h ∧ 300 < 2^v*h ∧ m < h ∧ h < 2^(2^v+2-v) ∧
      2^(2^v+2-v)-h = m*(r-3) ∧
      (∀ p : ℕ, p.Prime → p ∣ 2^(2^v+2-v)-h → p ≤ h) ∧
      a (2^v*(m*7)) = 2^v*h := by
  intro v A m r h
  have hv : 8 ≤ v := by unfold v; omega
  have ha : 2^v = 2*A := by
    unfold A
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ v)]
  have va : v ≤ A := by
    have u : v-1 < 2^(v-1) := Nat.lt_two_pow_self
    unfold A
    omega
  have ma : m = 2^A+1 := rfl
  have ml : 257 ≤ m := by
    have : 2^8 ≤ (2:ℕ)^A := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have rl : 4 ≤ r := by
    change (2:ℕ)^2 ≤ 2^(A+2-v)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ru : r ≤ 2^A := Nat.pow_le_pow_right (by decide) (by omega)
  have op (i : ℕ) (hi : 1 ≤ i) : 2 ∣ 2^i := dvd_pow_self _ (by omega)
  have om : Odd m := by have := op A (by omega); rw [Nat.odd_iff]; omega
  have oh : Odd h := by
    have := op (A+2-v) (by omega)
    rw [Nat.odd_iff] at om ⊢
    unfold h r
    omega
  have high : m < h := by unfold h; omega
  have diff : 2^(2^v+2-v) = h + m*(r-3) := by
    rw [show 2^v+2-v = A+(A+2-v) by omega, pow_add]
    change 2^A * r = h + m*(r-3)
    have er : r = r-3+3 := by omega
    have eh : h+r = 3*m := by unfold h; omega
    nlinarith [congrArg (fun x => x*r) ma, congrArg (fun y => m*y) er]
  have dp : 0 < m*(r-3) := Nat.mul_pos (by omega) (by omega)
  have sz : 300 < 2^v*h := by
    have : 2 ≤ 2^v := by have := v.lt_two_pow_self; omega
    nlinarith
  refine ⟨oh,by omega,sz,high,by omega,by omega,?_,?_⟩
  · intro p hp hd
    rw [diff,Nat.add_sub_cancel_left] at hd
    rcases hp.dvd_mul.mp hd with h1|h1
    · exact (Nat.le_of_dvd (by omega) h1).trans high.le
    · exact (Nat.le_of_dvd (by omega) h1).trans (by omega)
  · apply family_index (by unfold v Nat.ModEq; omega) ha ma om (by unfold h; omega)
    have prod : 2^v*r = 4*2^A := by
      unfold r
      rw [← pow_add, show v+(A+2-v) = 2+A by omega, pow_add]
      rfl
    have eh : h+r = 3*m := by unfold h; omega
    nlinarith [congrArg (fun t => 2^v*t) eh]

/-- No nontrivial common divisor to start the construction, and no
two distinct odd primes satisfy the reciprocal tests above the bound. -/
def H1 : Prop := ∀ h v : ℕ, Odd h → 13 ≤ h → 0 < v → 300 < 2^v*h →
    h < 2^(2^v+2-v) →
    (∀ p : ℕ, p.Prime → p ∣ 2^(2^v+2-v)-h → p ≤ h) →
    Nat.gcd (2^(2^v+2-v)-h) ((2^(2^v))^2-1) = 1 →
    (∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q → p ≠ q →
      2^(2^v*q+2) ≡ 2^v*h [MOD p] → 2^(2^v*p+2) ≡ 2^v*h [MOD q] → p*q ≤ h) →
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h

/-- A nontrivial common divisor exists, but every odd divisor and every
extension of it by a fresh prime stay below the necessary size. -/
def H2 : Prop := ∀ h v : ℕ, Odd h → 13 ≤ h → 0 < v → 300 < 2^v*h →
    h < 2^(2^v+2-v) →
    (∀ p : ℕ, p.Prime → p ∣ 2^(2^v+2-v)-h → p ≤ h) →
    1 < Nat.gcd (2^(2^v+2-v)-h) ((2^(2^v))^2-1) →
    (∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q → p ≠ q →
      2^(2^v*q+2) ≡ 2^v*h [MOD p] → 2^(2^v*p+2) ≡ 2^v*h [MOD q] → p*q ≤ h) →
    (∀ m : ℕ, Odd m → m ∣ Nat.gcd (2^(2^v+2-v)-h) ((2^(2^v))^2-1) →
      m ≤ h ∧ ∀ q : ℕ, q.Prime → Odd q → m.Coprime q →
        2^(2^v*m+2) ≡ 2^v*h [MOD q] → m*q ≤ h) →
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2^v*h

theorem main : H1 → H2 → OMA.R_OeisA212844_conjecture_R1_H2_R1.H2 := by
  intro first second h v ho hh hv large lt smooth
  by_contra fail
  have bound (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (op : Odd p) (oq : Odd q)
      (ne : p ≠ q) (a : 2^(2^v*q+2) ≡ 2^v*h [MOD p])
      (b : 2^(2^v*p+2) ≡ 2^v*h [MOD q]) : p*q ≤ h := by
    by_contra! big
    exact fail ⟨_, Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (Nat.mul_pos hp.pos hq.pos)),
      prime_pair hp hq op oq ne big a b⟩
  have pos : 0 < Nat.gcd (2^(2^v+2-v)-h) ((2^(2^v))^2-1) :=
    Nat.gcd_pos_of_pos_left _ (Nat.sub_pos_of_lt lt)
  rcases (show 1 ≤ Nat.gcd (2^(2^v+2-v)-h) ((2^(2^v))^2-1) from pos).eq_or_lt with e|e
  · exact fail (first h v ho hh hv large lt smooth e.symm bound)
  apply fail
  apply second h v ho hh hv large lt smooth e bound
  intro m hm hd
  obtain ⟨period,left⟩ := lifts hm lt hd
  have mp : 0 < m := by obtain ⟨t,ht⟩ := hm; omega
  constructor
  · by_contra! big
    exact fail ⟨_,Nat.succ_le_of_lt (Nat.mul_pos (by positivity) mp),direct hm big left⟩
  · intro q hq oq hc right
    by_contra! big
    exact fail ⟨_,Nat.succ_le_of_lt (Nat.mul_pos (by positivity) (Nat.mul_pos mp hq.pos)),
      extend hm hq oq hc big period left right⟩

end OMA.R_OeisA212844_conjecture_R1_H2_R1_H2_R3

