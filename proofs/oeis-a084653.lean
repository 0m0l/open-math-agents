import OMAStatements.S_oeis_a084653
import Mathlib.Tactic.IntervalCases
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

-- Credit: @fallen-blossom
-- A finite counterexample to the primitive-factor base-2 pseudoprime conjecture.
-- Each finite exclusion is a Lean kernel computation of a bounded residue block.

namespace A084653
def pow2 (m : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | f + 1, e =>
    let r := pow2 m f (e / 2)
    ((if e % 2 = 0 then 1 else 2) * (r * r)) % m

theorem pow2_exact (m f e : Nat) (he : e < 2 ^ f) :
    pow2 m f e = 2 ^ e % m := by
  induction f generalizing e with
  | zero =>
    have h0 : e = 0 := by simp at he; omega
    subst e
    rfl
  | succ f ih =>
    have hh : e / 2 < 2 ^ f := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      simpa only [Nat.pow_succ] using he
    have hm : e % 2 < 2 := Nat.mod_lt e (by decide)
    have hbit : (if e % 2 = 0 then 1 else 2) = 2 ^ (e % 2) := by
      rcases (show e % 2 = 0 ∨ e % 2 = 1 by omega) with h | h <;> simp [h]
    have ht : 2 ^ e = 2 ^ (e % 2) * (2 ^ (e / 2) * 2 ^ (e / 2)) := by
      conv => lhs; congr; rfl; rw [← Nat.mod_add_div e 2]
      rw [Nat.pow_add, Nat.mul_comm 2 (e / 2), Nat.pow_mul, Nat.pow_succ, Nat.pow_one]
    simp only [pow2, ih _ hh, hbit, ht]
    have h (b : Nat) : b % m ≡ b [MOD m] := Nat.mod_mod _ _
    exact (Nat.ModEq.refl _).mul ((h _).mul (h _))
end A084653

namespace A084653
theorem p_prime : Nat.Prime 2318573 := by norm_num
theorem q_prime : Nat.Prime 5796431 := by norm_num
theorem r_prime : Nat.Prime 12752147 := by norm_num
theorem s_prime : Nat.Prime 579643 := by norm_num

theorem mod_to_zmod (m e : Nat) (h : 2 ^ e ≡ 1 [MOD m]) : (2 : ZMod m)^e = 1 := by
  simpa using (ZMod.natCast_eq_natCast_iff (2^e) 1 m).mpr h

theorem zmod_to_mod (m e : Nat) (h : (2 : ZMod m)^e = 1) : 2 ^ e ≡ 1 [MOD m] := by
  apply (ZMod.natCast_eq_natCast_iff (2^e) 1 m).mp
  simpa using h

theorem order_test (p t : Nat) (ht : 0 < t) (h1 : 2^t ≡ 1 [MOD p])
    (hd : ∀ d : Nat, d.Prime → d ∣ t → ¬ (2^(t/d) ≡ 1 [MOD p])) :
    ∀ e : Nat, 2^e ≡ 1 [MOD p] → t ∣ e := by
  intro e he
  have ho : orderOf (2 : ZMod p) = t := by
    apply orderOf_eq_of_pow_and_pow_div_prime ht (mod_to_zmod _ _ h1)
    intro z hz hzd hpz
    exact hd z hz hzd (zmod_to_mod _ _ hpz)
  rw [← ho]
  exact orderOf_dvd_of_pow_eq_one (mod_to_zmod _ _ he)

theorem counter_card : ArithmeticFunction.cardFactors (2318573 * 5796431 * 12752147) = 3 := by
  rw [ArithmeticFunction.cardFactors_mul (by decide) (by decide),
    ArithmeticFunction.cardFactors_mul (by decide) (by decide),
    ArithmeticFunction.cardFactors_apply_prime p_prime,
    ArithmeticFunction.cardFactors_apply_prime q_prime,
    ArithmeticFunction.cardFactors_apply_prime r_prime]

end A084653
namespace A084653

theorem pow2_iff (m e fuel : Nat) (he : e < 2^fuel) :
    (2^e ≡ 1 [MOD m]) ↔ pow2 m fuel e = 1 % m := by
  rw [pow2_exact _ _ _ he]
  rfl

theorem p_order (e : Nat) (he : 2^e ≡ 1 [MOD 2318573]) : 2318572 ∣ e := by
  apply order_test 2318573 2318572 (by decide) ?_ ?_ e he
  · exact (pow2_iff _ _ 24 (by decide)).mpr (by decide)
  · intro z hp hd
    have h : z ∈ (4 * 579643 : Nat).primeFactors := hp.mem_primeFactors hd (by decide)
    rw [Nat.primeFactors_mul (by decide) (by decide), show (4:Nat) = 2^2 by decide, Nat.primeFactors_prime_pow (by decide) Nat.prime_two, s_prime.primeFactors,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact fun h => (by decide : pow2 2318573 24 (2318572/2) ≠ 1) ((pow2_iff _ _ 24 (by decide)).mp h)
    · exact fun h => (by decide : pow2 2318573 24 (2318572/579643) ≠ 1) ((pow2_iff _ _ 24 (by decide)).mp h)

theorem q_order (e : Nat) (he : 2^e ≡ 1 [MOD 5796431]) : 2898215 ∣ e := by
  apply order_test 5796431 2898215 (by decide) ?_ ?_ e he
  · exact (pow2_iff _ _ 24 (by decide)).mpr (by decide)
  · intro z hp hd
    have h : z ∈ (5 * 579643 : Nat).primeFactors := hp.mem_primeFactors hd (by decide)
    rw [Nat.primeFactors_mul (by decide) (by decide), (show Nat.Prime 5 by norm_num).primeFactors, s_prime.primeFactors,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact fun h => (by decide : pow2 5796431 24 (2898215/5) ≠ 1) ((pow2_iff _ _ 24 (by decide)).mp h)
    · exact fun h => (by decide : pow2 5796431 24 (2898215/579643) ≠ 1) ((pow2_iff _ _ 24 (by decide)).mp h)

theorem r_order (e : Nat) (he : 2^e ≡ 1 [MOD 12752147]) : 12752146 ∣ e := by
  apply order_test 12752147 12752146 (by decide) ?_ ?_ e he
  · exact (pow2_iff _ _ 24 (by decide)).mpr (by decide)
  · intro z hp hd
    have h : z ∈ (2 * 11 * 579643 : Nat).primeFactors := hp.mem_primeFactors hd (by decide)
    rw [Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide), Nat.prime_two.primeFactors, (show Nat.Prime 11 by norm_num).primeFactors, s_prime.primeFactors,
      Finset.mem_union, Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton, Finset.mem_singleton] at h
    rcases h with (rfl | rfl) | rfl
    · exact fun h => (by decide : pow2 12752147 24 (12752146/2) ≠ 1) ((pow2_iff _ _ 24 (by decide)).mp h)
    · exact fun h => (by decide : pow2 12752147 24 (12752146/11) ≠ 1) ((pow2_iff _ _ 24 (by decide)).mp h)
    · exact fun h => (by decide : pow2 12752147 24 (12752146/579643) ≠ 1) ((pow2_iff _ _ 24 (by decide)).mp h)

def N : Nat := 2318573 * 5796431 * 12752147
theorem dvd_from_pow2 (n fuel : Nat) (hlt : n-1 < 2^fuel)
    (hv : pow2 n fuel (n-1) = 1 % n) : n ∣ 2^(n-1)-1 := by
  have h := (pow2_iff n (n-1) fuel hlt).mpr hv
  exact (Nat.modEq_iff_dvd' (show 1 ≤ 2^(n-1) from Nat.pow_pos (by decide))).mp h.symm

set_option maxRecDepth 4096 in
theorem witness_div : N ∣ 2^(N-1)-1 :=
  dvd_from_pow2 N 72 (by decide) (by decide)

theorem N_factor {z : Nat} (h : z ∈ N.primeFactors) :
    z = 2318573 ∨ z = 5796431 ∨ z = 12752147 := by
  unfold N at h
  rw [Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_mul (by decide) (by decide),
    p_prime.primeFactors, q_prime.primeFactors, r_prime.primeFactors,
    Finset.mem_union, Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton, Finset.mem_singleton] at h
  tauto

theorem N_not_prime : ¬ N.Prime := by
  intro h
  have h1 := ArithmeticFunction.cardFactors_apply_prime h
  have h2 : ArithmeticFunction.cardFactors N = 3 := counter_card
  omega

end A084653

namespace A084653
def leafMod (p x : Nat) : Nat := if x = p then p * p else x

theorem leaf_dvd (p x : Nat) : leafMod p x ∣ p * x := by
  unfold leafMod
  split
  · next h =>
    simpa only [h] using (dvd_refl (p * p))
  · exact ⟨p,Nat.mul_comm _ _⟩

theorem psp_mod (m : Nat) (h : m ∣ 2 ^ (m - 1) - 1) :
    2 ^ (m - 1) ≡ 1 [MOD m] :=
  ((Nat.modEq_iff_dvd' (show 1 ≤ 2^(m-1) from Nat.pow_pos (by decide))).mpr h).symm

theorem noSmaller (N p t h K : Nat) (hp : p.Prime)
    (ht : t ∣ p - 1) (hh : h = Nat.lcm 2 t)
    (hN : N = p * (1 + h * (K + 1)))
    (horder : ∀ e : Nat, 2 ^ e ≡ 1 [MOD p] → t ∣ e)
    (hcert : ∀ j : Nat, 0 < j → j ≤ K →
      let x := 1 + h * j
      ¬ (2 ^ (p*x-1) ≡ 1 [MOD leafMod p x])) :
    ∀ m : Nat, m < N → 1 < m → ¬ m.Prime →
      m ∣ 2 ^ (m - 1) - 1 → ¬ p ∣ m := by
  intro m hm hm1 hnp hps hpd
  obtain ⟨x,rfl⟩ := hpd
  have hx : 1 < x := by
    by_contra hle
    have hx0 : x ≠ 0 := by intro hz; simp [hz] at hm1
    have x1 : x = 1 := by omega
    exact hnp (by simpa [x1] using hp)
  have pm := psp_mod (p*x) hps
  have htpx : t ∣ p*x-1 := horder _ (pm.of_dvd (dvd_mul_right p x))
  have htpx' : t ∣ (p-1)*x := dvd_mul_of_dvd_left ht x
  have htd : t ∣ x-1 := by
    have H : p*x-1 - (p-1)*x = x-1 := by
      have h0 : p * x = (p-1)*x + x := calc
        p*x = (p-1+1)*x := by rw [Nat.sub_add_cancel hp.pos]
        _ = _ := by simp [Nat.add_mul]
      omega
    simpa only [H] using Nat.dvd_sub htpx htpx'
  have hmOdd : (p*x) % 2 ≠ 0 := by
    intro hEven
    have htwo : 2 ∣ p*x := Nat.dvd_of_mod_eq_zero hEven
    have hc := (pm.of_dvd htwo)
    have e : 0 < p*x-1 := by omega
    have hd : 2 ∣ 2^(p*x-1) := by
      exact dvd_pow_self 2 (Nat.ne_of_gt e)
    have h1 := (hc.dvd_iff (dvd_refl 2)).mp hd
    exact (by decide : ¬ 2 ∣ (1 : Nat)) h1
  have hxd : 2 ∣ x-1 := by
    have hno : x % 2 ≠ 0 := by
      intro hEven
      exact hmOdd (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hEven) p))
    omega
  have hdiv : h ∣ x-1 := by
    rw [hh]
    exact Nat.lcm_dvd hxd htd
  obtain ⟨j,hj⟩ := hdiv
  have xj : x = 1 + h*j := by omega
  have jpos : 0 < j := by
    by_contra hz
    have E : j = 0 := by omega
    simp [E] at xj
    omega
  have hjK : j ≤ K := by
    by_contra hJ
    have h2 : 1 + h * (K + 1) ≤ x := by
      rw [xj]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    rw [hN] at hm
    exact (Nat.not_le_of_gt hm) (Nat.mul_le_mul_left _ h2)
  have pm' := pm.of_dvd (leaf_dvd p x)
  exact hcert j jpos hjK (by simpa only [← xj] using pm')

end A084653
open OMA.S_oeis_a084653
open A084653

theorem A084653.conditionalRefutation
    (lp : ∀ j : Nat, 0 < j → j ≤ 31880372 →
      let x := 1 + 2318572*j
      ¬ (2^(2318573*x-1) ≡ 1 [MOD leafMod 2318573 x]))
    (lq : ∀ j : Nat, 0 < j → j ≤ 5100860 →
      let x := 1 + 5796430*j
      ¬ (2^(5796431*x-1) ≡ 1 [MOD leafMod 5796431 x]))
    (lr : ∀ j : Nat, 0 < j → j ≤ 1053896 →
      let x := 1 + 12752146*j
      ¬ (2^(12752147*x-1) ≡ 1 [MOD leafMod 12752147 x])) :
    ¬ (type_of% @OMA.S_oeis_a084653.main) := by
  intro h
  have hc := h N ⟨by decide, N_not_prime, witness_div⟩ (by
    intro p hp m hm hpsp
    rcases N_factor hp with rfl | rfl | rfl
    · exact noSmaller N 2318573 2318572 2318572 31880372 p_prime
        (by decide) (by decide) (by decide) p_order lp m hm hpsp.1 hpsp.2.1 hpsp.2.2
    · exact noSmaller N 5796431 2898215 5796430 5100860 q_prime
        (by decide) (by decide) (by decide) q_order lq m hm hpsp.1 hpsp.2.1 hpsp.2.2
    · exact noSmaller N 12752147 12752146 12752146 1053896 r_prime
        (by decide) (by decide) (by decide) r_order lr m hm hpsp.1 hpsp.2.1 hpsp.2.2)
  exact (by decide : (3:Nat) ≠ 2) (counter_card.symm.trans hc)


namespace A084653

structure Sound (k d : Nat) (m : Nat → Nat) (c : Nat → Nat → Nat → Nat) : Prop where
  dvd : ∀ (x i : Nat), i < k → x+d*i ∣ m x
  neq : ∀ (x i a b : Nat), i < k → c x a b ≠ 0 → ¬ (a*b^i ≡ 1 [MOD x+d*i])

def nextM (d : Nat) (m : Nat → Nat) (x : Nat) : Nat :=
  m x * m (x+d)
def nextC (d : Nat) (m : Nat → Nat) (c : Nat → Nat → Nat → Nat)
    (x a b : Nat) : Nat :=
  c x (a % m x) ((b*b) % m x) * c (x+d) ((a*b) % m (x+d)) ((b*b) % m (x+d))

theorem evenIndex (d x j : Nat) : x + d * (2*j) = x + (2*d)*j := by
  congr 1
  ac_rfl

theorem oddIndex (d x j : Nat) : x + d * (2*j+1) = (x+d) + (2*d)*j := by
  rw [Nat.mul_add, Nat.mul_one]
  calc
    x + (d*(2*j)+d) = (x+d)+d*(2*j) := by ac_rfl
    _ = _ := evenIndex d (x+d) j

theorem pow_even (a b j : Nat) : a*b^(2*j) = a*(b*b)^j := by
  rw [Nat.pow_mul, Nat.pow_succ, Nat.pow_one]

theorem pow_odd (a b j : Nat) : a*b^(2*j+1) = (a*b)*(b*b)^j := by
  rw [Nat.pow_succ, Nat.pow_mul, Nat.pow_succ b 1, Nat.pow_one]
  ac_rfl

theorem mod_of_dvd {x big small : Nat} (h : small ∣ big) : x % big ≡ x [MOD small] :=
  Nat.mod_mod_of_dvd x h

theorem evenProof (k d : Nat) (m : Nat → Nat) (c : Nat → Nat → Nat → Nat)
    (w : Sound k (2*d) m c) :
    Sound (2*k) d (nextM d m) (nextC d m c) := by
  constructor
  · intro x i hi
    let j := i / 2
    have hj : j < k := by omega
    rcases (show i = 2*j ∨ i = 2*j+1 by omega) with e | o
    · rw [e,evenIndex]
      exact dvd_mul_of_dvd_left (w.dvd x j hj) _
    · rw [o,oddIndex]
      exact dvd_mul_of_dvd_right (w.dvd (x+d) j hj) _
  · intro x i a b hi hc hm
    let j := i / 2
    have hj : j < k := by omega
    have ha : c x (a % m x) ((b*b) % m x) ≠ 0 := by
      intro h; exact hc (by simp [nextC,h])
    have hb : c (x+d) ((a*b) % m (x+d)) ((b*b) % m (x+d)) ≠ 0 := by
      intro h; exact hc (by simp [nextC,h])
    rcases (show i = 2*j ∨ i = 2*j+1 by omega) with e | o
    · rw [e,evenIndex,pow_even] at hm
      have hd := w.dvd x j hj
      exact w.neq x j _ _ hj ha (((mod_of_dvd hd).mul ((mod_of_dvd hd).pow j)).trans hm)
    · rw [o,oddIndex,pow_odd] at hm
      have hd := w.dvd (x+d) j hj
      exact w.neq (x+d) j _ _ hj hb (((mod_of_dvd hd).mul ((mod_of_dvd hd).pow j)).trans hm)

def baseM (d x : Nat) : Nat := (((x*(x+d))*((x+d*2)*(x+d*3)))*(((x+d*4)*(x+d*5))*((x+d*6)*(x+d*7))))
def baseC (d x a b : Nat) : Nat := ((((a%x-1)*((a*b)%(x+d)-1))*((((a*b)*b)%(x+d*2)-1)*((((a*b)*b)*b)%(x+d*3)-1)))*(((((((a*b)*b)*b)*b)%(x+d*4)-1)*((((((a*b)*b)*b)*b)*b)%(x+d*5)-1))*((((((((a*b)*b)*b)*b)*b)*b)%(x+d*6)-1)*((((((((a*b)*b)*b)*b)*b)*b)*b)%(x+d*7)-1))))
theorem base8 (d : Nat) : Sound 8 d (baseM d) (baseC d) := by
  constructor
  · intro x i hi
    interval_cases i
    · change x ∣ baseM d x
      exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _)
    · rw [Nat.mul_one]
      exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _)
    · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _)
    · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _)
    · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_refl _) _) _) _)
    · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_refl _) _) _) _)
    · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_refl _) _) _) _)
    · exact (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_refl _) _) _) _)
  · intro x i a b hi hc h
    interval_cases i
    · have ht : a = a*b^0 := by simp
      have hm : (a*b^0)%x = 1%x := h
      have hz : a%x-1 = 0 := by
        rw [ht, hm]
        exact Nat.sub_eq_zero_of_le (Nat.mod_le _ _)
      exact hc (by simp [baseC,hz])
    · have ht : (a*b) = a*b^1 := by simp
      have hm : (a*b^1)%(x+d) = 1%(x+d) := by simpa only [Nat.ModEq,Nat.mul_one] using h
      have hz : (a*b)%(x+d)-1 = 0 := by
        rw [ht, hm]
        exact Nat.sub_eq_zero_of_le (Nat.mod_le _ _)
      exact hc (by simp [baseC,hz])
    · have ht : ((a*b)*b) = a*b^2 := by simp [Nat.pow_succ, Nat.mul_assoc]
      have hm : (a*b^2)%(x+d*2) = 1%(x+d*2) := h
      have hz : ((a*b)*b)%(x+d*2)-1 = 0 := by
        rw [ht, hm]
        exact Nat.sub_eq_zero_of_le (Nat.mod_le _ _)
      exact hc (by simp [baseC,hz])
    · have ht : (((a*b)*b)*b) = a*b^3 := by simp [Nat.pow_succ, Nat.mul_assoc]
      have hm : (a*b^3)%(x+d*3) = 1%(x+d*3) := h
      have hz : (((a*b)*b)*b)%(x+d*3)-1 = 0 := by
        rw [ht, hm]
        exact Nat.sub_eq_zero_of_le (Nat.mod_le _ _)
      exact hc (by simp [baseC,hz])
    · have ht : ((((a*b)*b)*b)*b) = a*b^4 := by simp [Nat.pow_succ, Nat.mul_assoc]
      have hm : (a*b^4)%(x+d*4) = 1%(x+d*4) := h
      have hz : ((((a*b)*b)*b)*b)%(x+d*4)-1 = 0 := by
        rw [ht, hm]
        exact Nat.sub_eq_zero_of_le (Nat.mod_le _ _)
      exact hc (by simp [baseC,hz])
    · have ht : (((((a*b)*b)*b)*b)*b) = a*b^5 := by simp [Nat.pow_succ, Nat.mul_assoc]
      have hm : (a*b^5)%(x+d*5) = 1%(x+d*5) := h
      have hz : (((((a*b)*b)*b)*b)*b)%(x+d*5)-1 = 0 := by
        rw [ht, hm]
        exact Nat.sub_eq_zero_of_le (Nat.mod_le _ _)
      exact hc (by simp [baseC,hz])
    · have ht : ((((((a*b)*b)*b)*b)*b)*b) = a*b^6 := by simp [Nat.pow_succ, Nat.mul_assoc]
      have hm : (a*b^6)%(x+d*6) = 1%(x+d*6) := h
      have hz : ((((((a*b)*b)*b)*b)*b)*b)%(x+d*6)-1 = 0 := by
        rw [ht, hm]
        exact Nat.sub_eq_zero_of_le (Nat.mod_le _ _)
      exact hc (by simp [baseC,hz])
    · have ht : (((((((a*b)*b)*b)*b)*b)*b)*b) = a*b^7 := by simp [Nat.pow_succ, Nat.mul_assoc]
      have hm : (a*b^7)%(x+d*7) = 1%(x+d*7) := h
      have hz : (((((((a*b)*b)*b)*b)*b)*b)*b)%(x+d*7)-1 = 0 := by
        rw [ht, hm]
        exact Nat.sub_eq_zero_of_le (Nat.mod_le _ _)
      exact hc (by simp [baseC,hz])

end A084653
namespace A084653

def plainPo (m : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | n+1,e => Nat.mod (Nat.mul (Nat.add 1 (Nat.mod e 2)) (Nat.pow (plainPo m n (Nat.div e 2)) 2)) m

theorem plain_eq (m n e : Nat) (hm : 1 < m) :
    plainPo m n e = pow2 m n e := by
  induction n generalizing e with
  | zero => simp [plainPo,pow2,Nat.mod_eq_of_lt hm]
  | succ n ih =>
    have hbit : 1+e%2 = (if e%2=0 then 1 else 2) := by
      have hm := Nat.mod_lt e (by decide : 0 < 2)
      split <;> omega
    simp only [plainPo,pow2,ih]
    change ((1+e%2) * (pow2 m n (e/2))^2) % m = _
    rw [hbit,Nat.pow_two]

def RowGood (k p h : Nat) (c : Nat → Nat) : Prop :=
  ∀ (x i : Nat), 1 < x → i < k → p*(x+h*i)-1 < 2^68 → c x ≠ 0 →
    ¬ (2^(p*(x+h*i)-1) ≡ 1 [MOD x+h*i])

def rootC (p h bf : Nat) (m : Nat → Nat) (c : Nat → Nat → Nat → Nat) (x : Nat) : Nat :=
  c x (plainPo (m x) 68 (p*x-1)) (plainPo (m x) bf (p*h))

theorem exponentSplit (p x h i : Nat) (hp : 0 < p) (hx : 0 < x) :
    p*(x+h*i)-1 = (p*x-1)+(p*h)*i := by
  have hpx : 0 < p*x := Nat.mul_pos hp hx
  rw [Nat.mul_add,Nat.mul_assoc]
  omega

theorem powerSplit (p x h i : Nat) (hp : 0 < p) (hx : 0 < x) :
    2^(p*(x+h*i)-1) = 2^(p*x-1)*(2^(p*h))^i := by
  rw [exponentSplit p x h i hp hx,Nat.pow_add,Nat.pow_mul]

theorem rootSound (k p h bf : Nat) (m : Nat → Nat) (c : Nat → Nat → Nat → Nat)
    (hk : 0 < k) (hp : 0 < p) (HB : p*h < 2^bf)
    (hmpos : ∀ x : Nat, 0 < x → 0 < m x) (w : Sound k h m c) :
    RowGood k p h (rootC p h bf m c) := by
  intro x i hx hi hlim hnc hcontr
  have md : x+h*i ∣ m x := w.dvd x i hi
  have H : x ≤ m x := Nat.le_of_dvd (hmpos _ (by omega))
    (by simpa using w.dvd x 0 hk)
  have hm : 1 < m x := by omega
  have ha : p*x-1 < 2^68 := by
    have hle := Nat.mul_le_mul_left p (Nat.le_add_right x (h*i))
    omega
  have modA : plainPo (m x) 68 (p*x-1) ≡ 2^(p*x-1) [MOD x+h*i] := by
    rw [plain_eq _ _ _ hm,pow2_exact _ _ _ ha]
    exact mod_of_dvd md
  have modB : plainPo (m x) bf (p*h) ≡ 2^(p*h) [MOD x+h*i] := by
    rw [plain_eq _ _ _ hm,pow2_exact _ _ _ HB]
    exact mod_of_dvd md
  rw [powerSplit p x h i hp (by omega)] at hcontr
  exact w.neq x i _ _ hi hnc ((modA.mul (modB.pow i)).trans hcontr)

def wide (k h : Nat) (b : Nat → Nat) (x : Nat) := b x * b (x+k*h)

theorem growSound (k p h : Nat) (b : Nat → Nat) (w : RowGood k p h b) :
    RowGood (2*k) p h (wide k h b) := by
  intro x i hx hi he hc hm
  by_cases hik : i < k
  · exact w x i hx hik he (fun hz => hc (by simp [wide,hz])) hm
  · let z := i-k
    have hz : z < k := by omega
    have hz' : x+h*i = (x+k*h)+h*z := calc
      x+h*i = x+h*(k+z) := by congr 2; omega
      _ = _ := by rw [Nat.mul_add, Nat.mul_comm h k, Nat.add_assoc]
    rw [hz'] at hm he
    exact w (x+k*h) z (by omega) hz he (fun hh => hc (by simp [wide,hh])) hm

end A084653
namespace A084653
def startAt (K W i : Nat) := min (2+i*W) (K+1-W)

theorem start_coverage (K W B j : Nat)
    (hW : 0 < W) (hsize : W+1 ≤ K) (hbound : K-1 ≤ B*W)
    (hj : 2 ≤ j) (hjK : j ≤ K) :
    ∃ i, i < B ∧ 2 ≤ startAt K W i ∧ startAt K W i ≤ j ∧ j < startAt K W i + W := by
  let i := (j-2) / W
  have hi : i < B := (Nat.div_lt_iff_lt_mul hW).mpr (by omega)
  have hs := Nat.mod_add_div (j-2) W
  have hr := Nat.mod_lt (j-2) hW
  have hiEq : W * i = i * W := Nat.mul_comm _ _
  have lower : 2+i*W ≤ j := by change (j-2)%W + W*i = j-2 at hs; omega
  have upper : j < 2+i*W+W := by change (j-2)%W + W*i = j-2 at hs; omega
  refine ⟨i, hi, ?_, ?_, ?_⟩
  · unfold startAt
    omega
  · exact Nat.le_trans (Nat.min_le_left _ _) lower
  · unfold startAt
    omega

def Good (ok : Nat → Bool) (K W a b : Nat) : Prop :=
  ∀ i : Nat, a ≤ i → i < a+b → ok (startAt K W i) = false

theorem goodOne {ok : Nat → Bool} {K W : Nat} (a : Nat)
    (h : ok (startAt K W a) = false) : Good ok K W a 1 := by
  intro i h1 h2
  have h3 : i=a := by omega
  exact h3 ▸ h

theorem goodOneNum (ok : Nat → Bool) (K W a j : Nat)
    (hs : startAt K W a = j) (h : ok j = false) : Good ok K W a 1 := by
  apply goodOne a
  rw [hs]
  exact h

theorem goodCat {ok : Nat → Bool} {K W a k l : Nat}
    (h : Good ok K W a k) (h' : Good ok K W (a+k) l) :
    Good ok K W a (k+l) := by
  intro i h1 h2
  by_cases h3 : i<a+k
  · exact h _ h1 h3
  · exact h' _ (by omega) (by omega)

theorem blockCovers (p h W K B : Nat) (b : Nat → Nat)
    (hw : RowGood W p h b)
    (hb : Good (fun j => Nat.beq (b (1+h*j)) 0) K W 0 B)
    (hh : 0<h) (hW : 0<W) (hsize : W+1 ≤ K) (hbound : K-1 ≤ B*W)
    (hlim : p*(1+h*K)-1 < 2^68) (hj1 : ¬(2^(p*(1+h)-1) ≡ 1 [MOD leafMod p (1+h)]))
    (hp : p=1+h) :
    ∀ j : Nat, 0<j → j≤K →
      let x := 1+h*j
      ¬(2^(p*x-1) ≡ 1 [MOD leafMod p x]) := by
  intro j hj hjK
  by_cases e : j=1
  · subst j
    simpa [Nat.mul_one] using hj1
  have h2 : 2 ≤ j := by omega
  obtain ⟨i,hi,hs2,hs,hS⟩ := start_coverage K W B j hW hsize hbound h2 hjK
  let z := j-startAt K W i
  let x := 1+h*startAt K W i
  have hz : z<W := by omega
  have hx : 1<x := by
    have hpos := Nat.mul_pos hh (show 0 < startAt K W i by omega)
    change 1 < 1 + h*startAt K W i
    omega
  have hi0 : i < 0+B := by simpa only [Nat.zero_add] using hi
  have bh := hb i (Nat.zero_le _) hi0
  have hh0 : b x ≠ 0 := by
    intro bad
    change Nat.beq (b x) 0 = false at bh
    rw [bad] at bh
    contradiction
  have hjz : startAt K W i + z = j := by omega
  have hshift : x+h*z = 1+h*j := by
    unfold x
    rw [Nat.add_assoc,←Nat.mul_add,hjz]
  have hE : p*(x+h*z)-1 < 2^68 := by
    rw [hshift]
    exact Nat.lt_of_le_of_lt
      (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ hjK) _)) _) hlim
  have hxp : 1+h*j ≠ p := by
    rw [hp]
    have hm : h*1 < h*j := Nat.mul_lt_mul_of_pos_left (by omega) hh
    omega
  have hg := hw x z hx hz hE hh0
  rw [hshift] at hg
  simpa [leafMod,hxp] using hg

end A084653

namespace A084653Cert
namespace P0
def m3 (x : Nat) : Nat := (Nat.mul (Nat.mul (Nat.mul x (Nat.add x 148388608)) (Nat.mul (Nat.add x 296777216) (Nat.add x 445165824))) (Nat.mul (Nat.mul (Nat.add x 593554432) (Nat.add x 741943040)) (Nat.mul (Nat.add x 890331648) (Nat.add x 1038720256))))
def c3 (x a b : Nat) : Nat := (Nat.mul (Nat.mul (Nat.mul (Nat.sub (Nat.mod a x) 1) (Nat.sub (Nat.mod (Nat.mul a b) (Nat.add x 148388608)) 1)) (Nat.mul (Nat.sub (Nat.mod (Nat.mul (Nat.mul a b) b) (Nat.add x 296777216)) 1) (Nat.sub (Nat.mod (Nat.mul (Nat.mul (Nat.mul a b) b) b) (Nat.add x 445165824)) 1))) (Nat.mul (Nat.mul (Nat.sub (Nat.mod (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) b) b) b) (Nat.add x 593554432)) 1) (Nat.sub (Nat.mod (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) b) b) b) b) (Nat.add x 741943040)) 1)) (Nat.mul (Nat.sub (Nat.mod (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) b) b) b) b) b) (Nat.add x 890331648)) 1) (Nat.sub (Nat.mod (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) b) b) b) b) b) b) (Nat.add x 1038720256)) 1))))
def m4 (x : Nat) : Nat := Nat.mul (m3 x) (m3 (Nat.add x 74194304))
def c4 (x a b : Nat) : Nat := Nat.mul (c3 x (Nat.mod a (m3 x)) (Nat.mod (Nat.mul b b) (m3 x))) (c3 (Nat.add x 74194304) (Nat.mod (Nat.mul a b) (m3 (Nat.add x 74194304))) (Nat.mod (Nat.mul b b) (m3 (Nat.add x 74194304))))
def m5 (x : Nat) : Nat := Nat.mul (m4 x) (m4 (Nat.add x 37097152))
def c5 (x a b : Nat) : Nat := Nat.mul (c4 x (Nat.mod a (m4 x)) (Nat.mod (Nat.mul b b) (m4 x))) (c4 (Nat.add x 37097152) (Nat.mod (Nat.mul a b) (m4 (Nat.add x 37097152))) (Nat.mod (Nat.mul b b) (m4 (Nat.add x 37097152))))
def m6 (x : Nat) : Nat := Nat.mul (m5 x) (m5 (Nat.add x 18548576))
def c6 (x a b : Nat) : Nat := Nat.mul (c5 x (Nat.mod a (m5 x)) (Nat.mod (Nat.mul b b) (m5 x))) (c5 (Nat.add x 18548576) (Nat.mod (Nat.mul a b) (m5 (Nat.add x 18548576))) (Nat.mod (Nat.mul b b) (m5 (Nat.add x 18548576))))
def m7 (x : Nat) : Nat := Nat.mul (m6 x) (m6 (Nat.add x 9274288))
def c7 (x a b : Nat) : Nat := Nat.mul (c6 x (Nat.mod a (m6 x)) (Nat.mod (Nat.mul b b) (m6 x))) (c6 (Nat.add x 9274288) (Nat.mod (Nat.mul a b) (m6 (Nat.add x 9274288))) (Nat.mod (Nat.mul b b) (m6 (Nat.add x 9274288))))
def m8 (x : Nat) : Nat := Nat.mul (m7 x) (m7 (Nat.add x 4637144))
def c8 (x a b : Nat) : Nat := Nat.mul (c7 x (Nat.mod a (m7 x)) (Nat.mod (Nat.mul b b) (m7 x))) (c7 (Nat.add x 4637144) (Nat.mod (Nat.mul a b) (m7 (Nat.add x 4637144))) (Nat.mod (Nat.mul b b) (m7 (Nat.add x 4637144))))
def m9 (x : Nat) : Nat := Nat.mul (m8 x) (m8 (Nat.add x 2318572))
def c9 (x a b : Nat) : Nat := Nat.mul (c8 x (Nat.mod a (m8 x)) (Nat.mod (Nat.mul b b) (m8 x))) (c8 (Nat.add x 2318572) (Nat.mod (Nat.mul a b) (m8 (Nat.add x 2318572))) (Nat.mod (Nat.mul b b) (m8 (Nat.add x 2318572))))
def po (m : Nat) : Nat → Nat → Nat
| 0, _ => 1
| n+1,e => Nat.mod (Nat.mul (Nat.add 1 (Nat.mod e 2)) (Nat.pow (po m n (Nat.div e 2)) 2)) m
def root (x : Nat) : Nat := c9 x (po (m9 x) 68 (Nat.sub (Nat.mul 2318573 x) 1)) (po (m9 x) 43 5375778437756)
def b0 (x : Nat) : Nat := root x
def b1 (x : Nat) : Nat := Nat.mul (b0 x) (b0 (Nat.add x 1187108864))
def b2 (x : Nat) : Nat := Nat.mul (b1 x) (b1 (Nat.add x 2374217728))
def b3 (x : Nat) : Nat := Nat.mul (b2 x) (b2 (Nat.add x 4748435456))
def b4 (x : Nat) : Nat := Nat.mul (b3 x) (b3 (Nat.add x 9496870912))
def b5 (x : Nat) : Nat := Nat.mul (b4 x) (b4 (Nat.add x 18993741824))
def ok (j : Nat) : Bool := Nat.beq (b5 (Nat.add 1 (Nat.mul 2318572 j))) 0
def k0 : PLift (ok 2 = false) := ⟨by decide +kernel⟩
def k1 : PLift (ok 16386 = false) := ⟨by decide +kernel⟩
def k2 : PLift (ok 32770 = false) := ⟨by decide +kernel⟩
def k3 : PLift (ok 49154 = false) := ⟨by decide +kernel⟩
def k4 : PLift (ok 65538 = false) := ⟨by decide +kernel⟩
def k5 : PLift (ok 81922 = false) := ⟨by decide +kernel⟩
def k6 : PLift (ok 98306 = false) := ⟨by decide +kernel⟩
def k7 : PLift (ok 114690 = false) := ⟨by decide +kernel⟩
def k8 : PLift (ok 131074 = false) := ⟨by decide +kernel⟩
def k9 : PLift (ok 147458 = false) := ⟨by decide +kernel⟩
def k10 : PLift (ok 163842 = false) := ⟨by decide +kernel⟩
def k11 : PLift (ok 180226 = false) := ⟨by decide +kernel⟩
def k12 : PLift (ok 196610 = false) := ⟨by decide +kernel⟩
def k13 : PLift (ok 212994 = false) := ⟨by decide +kernel⟩
def k14 : PLift (ok 229378 = false) := ⟨by decide +kernel⟩
def k15 : PLift (ok 245762 = false) := ⟨by decide +kernel⟩
def k16 : PLift (ok 262146 = false) := ⟨by decide +kernel⟩
def k17 : PLift (ok 278530 = false) := ⟨by decide +kernel⟩
def k18 : PLift (ok 294914 = false) := ⟨by decide +kernel⟩
def k19 : PLift (ok 311298 = false) := ⟨by decide +kernel⟩
def k20 : PLift (ok 327682 = false) := ⟨by decide +kernel⟩
def k21 : PLift (ok 344066 = false) := ⟨by decide +kernel⟩
def k22 : PLift (ok 360450 = false) := ⟨by decide +kernel⟩
def k23 : PLift (ok 376834 = false) := ⟨by decide +kernel⟩
def k24 : PLift (ok 393218 = false) := ⟨by decide +kernel⟩
def k25 : PLift (ok 409602 = false) := ⟨by decide +kernel⟩
def k26 : PLift (ok 425986 = false) := ⟨by decide +kernel⟩
def k27 : PLift (ok 442370 = false) := ⟨by decide +kernel⟩
def k28 : PLift (ok 458754 = false) := ⟨by decide +kernel⟩
def k29 : PLift (ok 475138 = false) := ⟨by decide +kernel⟩
def k30 : PLift (ok 491522 = false) := ⟨by decide +kernel⟩
def k31 : PLift (ok 507906 = false) := ⟨by decide +kernel⟩
def k32 : PLift (ok 524290 = false) := ⟨by decide +kernel⟩
def k33 : PLift (ok 540674 = false) := ⟨by decide +kernel⟩
def k34 : PLift (ok 557058 = false) := ⟨by decide +kernel⟩
def k35 : PLift (ok 573442 = false) := ⟨by decide +kernel⟩
def k36 : PLift (ok 589826 = false) := ⟨by decide +kernel⟩
def k37 : PLift (ok 606210 = false) := ⟨by decide +kernel⟩
def k38 : PLift (ok 622594 = false) := ⟨by decide +kernel⟩
def k39 : PLift (ok 638978 = false) := ⟨by decide +kernel⟩
def k40 : PLift (ok 655362 = false) := ⟨by decide +kernel⟩
def k41 : PLift (ok 671746 = false) := ⟨by decide +kernel⟩
def k42 : PLift (ok 688130 = false) := ⟨by decide +kernel⟩
def k43 : PLift (ok 704514 = false) := ⟨by decide +kernel⟩
def k44 : PLift (ok 720898 = false) := ⟨by decide +kernel⟩
def k45 : PLift (ok 737282 = false) := ⟨by decide +kernel⟩
def k46 : PLift (ok 753666 = false) := ⟨by decide +kernel⟩
def k47 : PLift (ok 770050 = false) := ⟨by decide +kernel⟩
def k48 : PLift (ok 786434 = false) := ⟨by decide +kernel⟩
def k49 : PLift (ok 802818 = false) := ⟨by decide +kernel⟩
def k50 : PLift (ok 819202 = false) := ⟨by decide +kernel⟩
def k51 : PLift (ok 835586 = false) := ⟨by decide +kernel⟩
def k52 : PLift (ok 851970 = false) := ⟨by decide +kernel⟩
def k53 : PLift (ok 868354 = false) := ⟨by decide +kernel⟩
def k54 : PLift (ok 884738 = false) := ⟨by decide +kernel⟩
def k55 : PLift (ok 901122 = false) := ⟨by decide +kernel⟩
def k56 : PLift (ok 917506 = false) := ⟨by decide +kernel⟩
def k57 : PLift (ok 933890 = false) := ⟨by decide +kernel⟩
def k58 : PLift (ok 950274 = false) := ⟨by decide +kernel⟩
def k59 : PLift (ok 966658 = false) := ⟨by decide +kernel⟩
def k60 : PLift (ok 983042 = false) := ⟨by decide +kernel⟩
def k61 : PLift (ok 999426 = false) := ⟨by decide +kernel⟩
def k62 : PLift (ok 1015810 = false) := ⟨by decide +kernel⟩
def k63 : PLift (ok 1032194 = false) := ⟨by decide +kernel⟩
def k64 : PLift (ok 1048578 = false) := ⟨by decide +kernel⟩
def k65 : PLift (ok 1064962 = false) := ⟨by decide +kernel⟩
def k66 : PLift (ok 1081346 = false) := ⟨by decide +kernel⟩
def k67 : PLift (ok 1097730 = false) := ⟨by decide +kernel⟩
def k68 : PLift (ok 1114114 = false) := ⟨by decide +kernel⟩
def k69 : PLift (ok 1130498 = false) := ⟨by decide +kernel⟩
def k70 : PLift (ok 1146882 = false) := ⟨by decide +kernel⟩
def k71 : PLift (ok 1163266 = false) := ⟨by decide +kernel⟩
def k72 : PLift (ok 1179650 = false) := ⟨by decide +kernel⟩
def k73 : PLift (ok 1196034 = false) := ⟨by decide +kernel⟩
def k74 : PLift (ok 1212418 = false) := ⟨by decide +kernel⟩
def k75 : PLift (ok 1228802 = false) := ⟨by decide +kernel⟩
def k76 : PLift (ok 1245186 = false) := ⟨by decide +kernel⟩
def k77 : PLift (ok 1261570 = false) := ⟨by decide +kernel⟩
def k78 : PLift (ok 1277954 = false) := ⟨by decide +kernel⟩
def k79 : PLift (ok 1294338 = false) := ⟨by decide +kernel⟩
def k80 : PLift (ok 1310722 = false) := ⟨by decide +kernel⟩
def k81 : PLift (ok 1327106 = false) := ⟨by decide +kernel⟩
def k82 : PLift (ok 1343490 = false) := ⟨by decide +kernel⟩
def k83 : PLift (ok 1359874 = false) := ⟨by decide +kernel⟩
def k84 : PLift (ok 1376258 = false) := ⟨by decide +kernel⟩
def k85 : PLift (ok 1392642 = false) := ⟨by decide +kernel⟩
def k86 : PLift (ok 1409026 = false) := ⟨by decide +kernel⟩
def k87 : PLift (ok 1425410 = false) := ⟨by decide +kernel⟩
def k88 : PLift (ok 1441794 = false) := ⟨by decide +kernel⟩
def k89 : PLift (ok 1458178 = false) := ⟨by decide +kernel⟩
def k90 : PLift (ok 1474562 = false) := ⟨by decide +kernel⟩
def k91 : PLift (ok 1490946 = false) := ⟨by decide +kernel⟩
def k92 : PLift (ok 1507330 = false) := ⟨by decide +kernel⟩
def k93 : PLift (ok 1523714 = false) := ⟨by decide +kernel⟩
def k94 : PLift (ok 1540098 = false) := ⟨by decide +kernel⟩
def k95 : PLift (ok 1556482 = false) := ⟨by decide +kernel⟩
def k96 : PLift (ok 1572866 = false) := ⟨by decide +kernel⟩
def k97 : PLift (ok 1589250 = false) := ⟨by decide +kernel⟩
def k98 : PLift (ok 1605634 = false) := ⟨by decide +kernel⟩
def k99 : PLift (ok 1622018 = false) := ⟨by decide +kernel⟩
def k100 : PLift (ok 1638402 = false) := ⟨by decide +kernel⟩
def k101 : PLift (ok 1654786 = false) := ⟨by decide +kernel⟩
def k102 : PLift (ok 1671170 = false) := ⟨by decide +kernel⟩
def k103 : PLift (ok 1687554 = false) := ⟨by decide +kernel⟩
def k104 : PLift (ok 1703938 = false) := ⟨by decide +kernel⟩
def k105 : PLift (ok 1720322 = false) := ⟨by decide +kernel⟩
def k106 : PLift (ok 1736706 = false) := ⟨by decide +kernel⟩
def k107 : PLift (ok 1753090 = false) := ⟨by decide +kernel⟩
def k108 : PLift (ok 1769474 = false) := ⟨by decide +kernel⟩
def k109 : PLift (ok 1785858 = false) := ⟨by decide +kernel⟩
def k110 : PLift (ok 1802242 = false) := ⟨by decide +kernel⟩
def k111 : PLift (ok 1818626 = false) := ⟨by decide +kernel⟩
def k112 : PLift (ok 1835010 = false) := ⟨by decide +kernel⟩
def k113 : PLift (ok 1851394 = false) := ⟨by decide +kernel⟩
def k114 : PLift (ok 1867778 = false) := ⟨by decide +kernel⟩
def k115 : PLift (ok 1884162 = false) := ⟨by decide +kernel⟩
def k116 : PLift (ok 1900546 = false) := ⟨by decide +kernel⟩
def k117 : PLift (ok 1916930 = false) := ⟨by decide +kernel⟩
def k118 : PLift (ok 1933314 = false) := ⟨by decide +kernel⟩
def k119 : PLift (ok 1949698 = false) := ⟨by decide +kernel⟩
def k120 : PLift (ok 1966082 = false) := ⟨by decide +kernel⟩
def k121 : PLift (ok 1982466 = false) := ⟨by decide +kernel⟩
def k122 : PLift (ok 1998850 = false) := ⟨by decide +kernel⟩
def k123 : PLift (ok 2015234 = false) := ⟨by decide +kernel⟩
def k124 : PLift (ok 2031618 = false) := ⟨by decide +kernel⟩
def k125 : PLift (ok 2048002 = false) := ⟨by decide +kernel⟩
def k126 : PLift (ok 2064386 = false) := ⟨by decide +kernel⟩
def k127 : PLift (ok 2080770 = false) := ⟨by decide +kernel⟩
def k128 : PLift (ok 2097154 = false) := ⟨by decide +kernel⟩
def k129 : PLift (ok 2113538 = false) := ⟨by decide +kernel⟩
def k130 : PLift (ok 2129922 = false) := ⟨by decide +kernel⟩
def k131 : PLift (ok 2146306 = false) := ⟨by decide +kernel⟩
def k132 : PLift (ok 2162690 = false) := ⟨by decide +kernel⟩
def k133 : PLift (ok 2179074 = false) := ⟨by decide +kernel⟩
def k134 : PLift (ok 2195458 = false) := ⟨by decide +kernel⟩
def k135 : PLift (ok 2211842 = false) := ⟨by decide +kernel⟩
def k136 : PLift (ok 2228226 = false) := ⟨by decide +kernel⟩
def k137 : PLift (ok 2244610 = false) := ⟨by decide +kernel⟩
def k138 : PLift (ok 2260994 = false) := ⟨by decide +kernel⟩
def k139 : PLift (ok 2277378 = false) := ⟨by decide +kernel⟩
def k140 : PLift (ok 2293762 = false) := ⟨by decide +kernel⟩
def k141 : PLift (ok 2310146 = false) := ⟨by decide +kernel⟩
def k142 : PLift (ok 2326530 = false) := ⟨by decide +kernel⟩
def k143 : PLift (ok 2342914 = false) := ⟨by decide +kernel⟩
def k144 : PLift (ok 2359298 = false) := ⟨by decide +kernel⟩
def k145 : PLift (ok 2375682 = false) := ⟨by decide +kernel⟩
def k146 : PLift (ok 2392066 = false) := ⟨by decide +kernel⟩
def k147 : PLift (ok 2408450 = false) := ⟨by decide +kernel⟩
def k148 : PLift (ok 2424834 = false) := ⟨by decide +kernel⟩
def k149 : PLift (ok 2441218 = false) := ⟨by decide +kernel⟩
def k150 : PLift (ok 2457602 = false) := ⟨by decide +kernel⟩
def k151 : PLift (ok 2473986 = false) := ⟨by decide +kernel⟩
def k152 : PLift (ok 2490370 = false) := ⟨by decide +kernel⟩
def k153 : PLift (ok 2506754 = false) := ⟨by decide +kernel⟩
def k154 : PLift (ok 2523138 = false) := ⟨by decide +kernel⟩
def k155 : PLift (ok 2539522 = false) := ⟨by decide +kernel⟩
def k156 : PLift (ok 2555906 = false) := ⟨by decide +kernel⟩
def k157 : PLift (ok 2572290 = false) := ⟨by decide +kernel⟩
def k158 : PLift (ok 2588674 = false) := ⟨by decide +kernel⟩
def k159 : PLift (ok 2605058 = false) := ⟨by decide +kernel⟩
def k160 : PLift (ok 2621442 = false) := ⟨by decide +kernel⟩
def k161 : PLift (ok 2637826 = false) := ⟨by decide +kernel⟩
def k162 : PLift (ok 2654210 = false) := ⟨by decide +kernel⟩
def k163 : PLift (ok 2670594 = false) := ⟨by decide +kernel⟩
def k164 : PLift (ok 2686978 = false) := ⟨by decide +kernel⟩
def k165 : PLift (ok 2703362 = false) := ⟨by decide +kernel⟩
def k166 : PLift (ok 2719746 = false) := ⟨by decide +kernel⟩
def k167 : PLift (ok 2736130 = false) := ⟨by decide +kernel⟩
def k168 : PLift (ok 2752514 = false) := ⟨by decide +kernel⟩
def k169 : PLift (ok 2768898 = false) := ⟨by decide +kernel⟩
def k170 : PLift (ok 2785282 = false) := ⟨by decide +kernel⟩
def k171 : PLift (ok 2801666 = false) := ⟨by decide +kernel⟩
def k172 : PLift (ok 2818050 = false) := ⟨by decide +kernel⟩
def k173 : PLift (ok 2834434 = false) := ⟨by decide +kernel⟩
def k174 : PLift (ok 2850818 = false) := ⟨by decide +kernel⟩
def k175 : PLift (ok 2867202 = false) := ⟨by decide +kernel⟩
def k176 : PLift (ok 2883586 = false) := ⟨by decide +kernel⟩
def k177 : PLift (ok 2899970 = false) := ⟨by decide +kernel⟩
def k178 : PLift (ok 2916354 = false) := ⟨by decide +kernel⟩
def k179 : PLift (ok 2932738 = false) := ⟨by decide +kernel⟩
def k180 : PLift (ok 2949122 = false) := ⟨by decide +kernel⟩
def k181 : PLift (ok 2965506 = false) := ⟨by decide +kernel⟩
def k182 : PLift (ok 2981890 = false) := ⟨by decide +kernel⟩
def k183 : PLift (ok 2998274 = false) := ⟨by decide +kernel⟩
def k184 : PLift (ok 3014658 = false) := ⟨by decide +kernel⟩
def k185 : PLift (ok 3031042 = false) := ⟨by decide +kernel⟩
def k186 : PLift (ok 3047426 = false) := ⟨by decide +kernel⟩
def k187 : PLift (ok 3063810 = false) := ⟨by decide +kernel⟩
def k188 : PLift (ok 3080194 = false) := ⟨by decide +kernel⟩
def k189 : PLift (ok 3096578 = false) := ⟨by decide +kernel⟩
def k190 : PLift (ok 3112962 = false) := ⟨by decide +kernel⟩
def k191 : PLift (ok 3129346 = false) := ⟨by decide +kernel⟩
def k192 : PLift (ok 3145730 = false) := ⟨by decide +kernel⟩
def k193 : PLift (ok 3162114 = false) := ⟨by decide +kernel⟩
def k194 : PLift (ok 3178498 = false) := ⟨by decide +kernel⟩
def k195 : PLift (ok 3194882 = false) := ⟨by decide +kernel⟩
def k196 : PLift (ok 3211266 = false) := ⟨by decide +kernel⟩
def k197 : PLift (ok 3227650 = false) := ⟨by decide +kernel⟩
def k198 : PLift (ok 3244034 = false) := ⟨by decide +kernel⟩
def k199 : PLift (ok 3260418 = false) := ⟨by decide +kernel⟩
def k200 : PLift (ok 3276802 = false) := ⟨by decide +kernel⟩
def k201 : PLift (ok 3293186 = false) := ⟨by decide +kernel⟩
def k202 : PLift (ok 3309570 = false) := ⟨by decide +kernel⟩
def k203 : PLift (ok 3325954 = false) := ⟨by decide +kernel⟩
def k204 : PLift (ok 3342338 = false) := ⟨by decide +kernel⟩
def k205 : PLift (ok 3358722 = false) := ⟨by decide +kernel⟩
def k206 : PLift (ok 3375106 = false) := ⟨by decide +kernel⟩
def k207 : PLift (ok 3391490 = false) := ⟨by decide +kernel⟩
def k208 : PLift (ok 3407874 = false) := ⟨by decide +kernel⟩
def k209 : PLift (ok 3424258 = false) := ⟨by decide +kernel⟩
def k210 : PLift (ok 3440642 = false) := ⟨by decide +kernel⟩
def k211 : PLift (ok 3457026 = false) := ⟨by decide +kernel⟩
def k212 : PLift (ok 3473410 = false) := ⟨by decide +kernel⟩
def k213 : PLift (ok 3489794 = false) := ⟨by decide +kernel⟩
def k214 : PLift (ok 3506178 = false) := ⟨by decide +kernel⟩
def k215 : PLift (ok 3522562 = false) := ⟨by decide +kernel⟩
def k216 : PLift (ok 3538946 = false) := ⟨by decide +kernel⟩
def k217 : PLift (ok 3555330 = false) := ⟨by decide +kernel⟩
def k218 : PLift (ok 3571714 = false) := ⟨by decide +kernel⟩
def k219 : PLift (ok 3588098 = false) := ⟨by decide +kernel⟩
def k220 : PLift (ok 3604482 = false) := ⟨by decide +kernel⟩
def k221 : PLift (ok 3620866 = false) := ⟨by decide +kernel⟩
def k222 : PLift (ok 3637250 = false) := ⟨by decide +kernel⟩
def k223 : PLift (ok 3653634 = false) := ⟨by decide +kernel⟩
def k224 : PLift (ok 3670018 = false) := ⟨by decide +kernel⟩
def k225 : PLift (ok 3686402 = false) := ⟨by decide +kernel⟩
def k226 : PLift (ok 3702786 = false) := ⟨by decide +kernel⟩
def k227 : PLift (ok 3719170 = false) := ⟨by decide +kernel⟩
def k228 : PLift (ok 3735554 = false) := ⟨by decide +kernel⟩
def k229 : PLift (ok 3751938 = false) := ⟨by decide +kernel⟩
def k230 : PLift (ok 3768322 = false) := ⟨by decide +kernel⟩
def k231 : PLift (ok 3784706 = false) := ⟨by decide +kernel⟩
def k232 : PLift (ok 3801090 = false) := ⟨by decide +kernel⟩
def k233 : PLift (ok 3817474 = false) := ⟨by decide +kernel⟩
def k234 : PLift (ok 3833858 = false) := ⟨by decide +kernel⟩
def k235 : PLift (ok 3850242 = false) := ⟨by decide +kernel⟩
def k236 : PLift (ok 3866626 = false) := ⟨by decide +kernel⟩
def k237 : PLift (ok 3883010 = false) := ⟨by decide +kernel⟩
def k238 : PLift (ok 3899394 = false) := ⟨by decide +kernel⟩
def k239 : PLift (ok 3915778 = false) := ⟨by decide +kernel⟩
def k240 : PLift (ok 3932162 = false) := ⟨by decide +kernel⟩
def k241 : PLift (ok 3948546 = false) := ⟨by decide +kernel⟩
def k242 : PLift (ok 3964930 = false) := ⟨by decide +kernel⟩
def k243 : PLift (ok 3981314 = false) := ⟨by decide +kernel⟩
def k244 : PLift (ok 3997698 = false) := ⟨by decide +kernel⟩
def k245 : PLift (ok 4014082 = false) := ⟨by decide +kernel⟩
def k246 : PLift (ok 4030466 = false) := ⟨by decide +kernel⟩
def k247 : PLift (ok 4046850 = false) := ⟨by decide +kernel⟩
def k248 : PLift (ok 4063234 = false) := ⟨by decide +kernel⟩
def k249 : PLift (ok 4079618 = false) := ⟨by decide +kernel⟩
def k250 : PLift (ok 4096002 = false) := ⟨by decide +kernel⟩
def k251 : PLift (ok 4112386 = false) := ⟨by decide +kernel⟩
def k252 : PLift (ok 4128770 = false) := ⟨by decide +kernel⟩
def k253 : PLift (ok 4145154 = false) := ⟨by decide +kernel⟩
def k254 : PLift (ok 4161538 = false) := ⟨by decide +kernel⟩
def k255 : PLift (ok 4177922 = false) := ⟨by decide +kernel⟩
def k256 : PLift (ok 4194306 = false) := ⟨by decide +kernel⟩
def k257 : PLift (ok 4210690 = false) := ⟨by decide +kernel⟩
def k258 : PLift (ok 4227074 = false) := ⟨by decide +kernel⟩
def k259 : PLift (ok 4243458 = false) := ⟨by decide +kernel⟩
def k260 : PLift (ok 4259842 = false) := ⟨by decide +kernel⟩
def k261 : PLift (ok 4276226 = false) := ⟨by decide +kernel⟩
def k262 : PLift (ok 4292610 = false) := ⟨by decide +kernel⟩
def k263 : PLift (ok 4308994 = false) := ⟨by decide +kernel⟩
def k264 : PLift (ok 4325378 = false) := ⟨by decide +kernel⟩
def k265 : PLift (ok 4341762 = false) := ⟨by decide +kernel⟩
def k266 : PLift (ok 4358146 = false) := ⟨by decide +kernel⟩
def k267 : PLift (ok 4374530 = false) := ⟨by decide +kernel⟩
def k268 : PLift (ok 4390914 = false) := ⟨by decide +kernel⟩
def k269 : PLift (ok 4407298 = false) := ⟨by decide +kernel⟩
def k270 : PLift (ok 4423682 = false) := ⟨by decide +kernel⟩
def k271 : PLift (ok 4440066 = false) := ⟨by decide +kernel⟩
def k272 : PLift (ok 4456450 = false) := ⟨by decide +kernel⟩
def k273 : PLift (ok 4472834 = false) := ⟨by decide +kernel⟩
def k274 : PLift (ok 4489218 = false) := ⟨by decide +kernel⟩
def k275 : PLift (ok 4505602 = false) := ⟨by decide +kernel⟩
def k276 : PLift (ok 4521986 = false) := ⟨by decide +kernel⟩
def k277 : PLift (ok 4538370 = false) := ⟨by decide +kernel⟩
def k278 : PLift (ok 4554754 = false) := ⟨by decide +kernel⟩
def k279 : PLift (ok 4571138 = false) := ⟨by decide +kernel⟩
def k280 : PLift (ok 4587522 = false) := ⟨by decide +kernel⟩
def k281 : PLift (ok 4603906 = false) := ⟨by decide +kernel⟩
def k282 : PLift (ok 4620290 = false) := ⟨by decide +kernel⟩
def k283 : PLift (ok 4636674 = false) := ⟨by decide +kernel⟩
def k284 : PLift (ok 4653058 = false) := ⟨by decide +kernel⟩
def k285 : PLift (ok 4669442 = false) := ⟨by decide +kernel⟩
def k286 : PLift (ok 4685826 = false) := ⟨by decide +kernel⟩
def k287 : PLift (ok 4702210 = false) := ⟨by decide +kernel⟩
def k288 : PLift (ok 4718594 = false) := ⟨by decide +kernel⟩
def k289 : PLift (ok 4734978 = false) := ⟨by decide +kernel⟩
def k290 : PLift (ok 4751362 = false) := ⟨by decide +kernel⟩
def k291 : PLift (ok 4767746 = false) := ⟨by decide +kernel⟩
def k292 : PLift (ok 4784130 = false) := ⟨by decide +kernel⟩
def k293 : PLift (ok 4800514 = false) := ⟨by decide +kernel⟩
def k294 : PLift (ok 4816898 = false) := ⟨by decide +kernel⟩
def k295 : PLift (ok 4833282 = false) := ⟨by decide +kernel⟩
def k296 : PLift (ok 4849666 = false) := ⟨by decide +kernel⟩
def k297 : PLift (ok 4866050 = false) := ⟨by decide +kernel⟩
def k298 : PLift (ok 4882434 = false) := ⟨by decide +kernel⟩
def k299 : PLift (ok 4898818 = false) := ⟨by decide +kernel⟩
def k300 : PLift (ok 4915202 = false) := ⟨by decide +kernel⟩
def k301 : PLift (ok 4931586 = false) := ⟨by decide +kernel⟩
def k302 : PLift (ok 4947970 = false) := ⟨by decide +kernel⟩
def k303 : PLift (ok 4964354 = false) := ⟨by decide +kernel⟩
def k304 : PLift (ok 4980738 = false) := ⟨by decide +kernel⟩
def k305 : PLift (ok 4997122 = false) := ⟨by decide +kernel⟩
def k306 : PLift (ok 5013506 = false) := ⟨by decide +kernel⟩
def k307 : PLift (ok 5029890 = false) := ⟨by decide +kernel⟩
def k308 : PLift (ok 5046274 = false) := ⟨by decide +kernel⟩
def k309 : PLift (ok 5062658 = false) := ⟨by decide +kernel⟩
def k310 : PLift (ok 5079042 = false) := ⟨by decide +kernel⟩
def k311 : PLift (ok 5095426 = false) := ⟨by decide +kernel⟩
def k312 : PLift (ok 5111810 = false) := ⟨by decide +kernel⟩
def k313 : PLift (ok 5128194 = false) := ⟨by decide +kernel⟩
def k314 : PLift (ok 5144578 = false) := ⟨by decide +kernel⟩
def k315 : PLift (ok 5160962 = false) := ⟨by decide +kernel⟩
def k316 : PLift (ok 5177346 = false) := ⟨by decide +kernel⟩
def k317 : PLift (ok 5193730 = false) := ⟨by decide +kernel⟩
def k318 : PLift (ok 5210114 = false) := ⟨by decide +kernel⟩
def k319 : PLift (ok 5226498 = false) := ⟨by decide +kernel⟩
def k320 : PLift (ok 5242882 = false) := ⟨by decide +kernel⟩
def k321 : PLift (ok 5259266 = false) := ⟨by decide +kernel⟩
def k322 : PLift (ok 5275650 = false) := ⟨by decide +kernel⟩
def k323 : PLift (ok 5292034 = false) := ⟨by decide +kernel⟩
def k324 : PLift (ok 5308418 = false) := ⟨by decide +kernel⟩
def k325 : PLift (ok 5324802 = false) := ⟨by decide +kernel⟩
def k326 : PLift (ok 5341186 = false) := ⟨by decide +kernel⟩
def k327 : PLift (ok 5357570 = false) := ⟨by decide +kernel⟩
def k328 : PLift (ok 5373954 = false) := ⟨by decide +kernel⟩
def k329 : PLift (ok 5390338 = false) := ⟨by decide +kernel⟩
def k330 : PLift (ok 5406722 = false) := ⟨by decide +kernel⟩
def k331 : PLift (ok 5423106 = false) := ⟨by decide +kernel⟩
def k332 : PLift (ok 5439490 = false) := ⟨by decide +kernel⟩
def k333 : PLift (ok 5455874 = false) := ⟨by decide +kernel⟩
def k334 : PLift (ok 5472258 = false) := ⟨by decide +kernel⟩
def k335 : PLift (ok 5488642 = false) := ⟨by decide +kernel⟩
def k336 : PLift (ok 5505026 = false) := ⟨by decide +kernel⟩
def k337 : PLift (ok 5521410 = false) := ⟨by decide +kernel⟩
def k338 : PLift (ok 5537794 = false) := ⟨by decide +kernel⟩
def k339 : PLift (ok 5554178 = false) := ⟨by decide +kernel⟩
def k340 : PLift (ok 5570562 = false) := ⟨by decide +kernel⟩
def k341 : PLift (ok 5586946 = false) := ⟨by decide +kernel⟩
def k342 : PLift (ok 5603330 = false) := ⟨by decide +kernel⟩
def k343 : PLift (ok 5619714 = false) := ⟨by decide +kernel⟩
def k344 : PLift (ok 5636098 = false) := ⟨by decide +kernel⟩
def k345 : PLift (ok 5652482 = false) := ⟨by decide +kernel⟩
def k346 : PLift (ok 5668866 = false) := ⟨by decide +kernel⟩
def k347 : PLift (ok 5685250 = false) := ⟨by decide +kernel⟩
def k348 : PLift (ok 5701634 = false) := ⟨by decide +kernel⟩
def k349 : PLift (ok 5718018 = false) := ⟨by decide +kernel⟩
def k350 : PLift (ok 5734402 = false) := ⟨by decide +kernel⟩
def k351 : PLift (ok 5750786 = false) := ⟨by decide +kernel⟩
def k352 : PLift (ok 5767170 = false) := ⟨by decide +kernel⟩
def k353 : PLift (ok 5783554 = false) := ⟨by decide +kernel⟩
def k354 : PLift (ok 5799938 = false) := ⟨by decide +kernel⟩
def k355 : PLift (ok 5816322 = false) := ⟨by decide +kernel⟩
def k356 : PLift (ok 5832706 = false) := ⟨by decide +kernel⟩
def k357 : PLift (ok 5849090 = false) := ⟨by decide +kernel⟩
def k358 : PLift (ok 5865474 = false) := ⟨by decide +kernel⟩
def k359 : PLift (ok 5881858 = false) := ⟨by decide +kernel⟩
def k360 : PLift (ok 5898242 = false) := ⟨by decide +kernel⟩
def k361 : PLift (ok 5914626 = false) := ⟨by decide +kernel⟩
def k362 : PLift (ok 5931010 = false) := ⟨by decide +kernel⟩
def k363 : PLift (ok 5947394 = false) := ⟨by decide +kernel⟩
def k364 : PLift (ok 5963778 = false) := ⟨by decide +kernel⟩
def k365 : PLift (ok 5980162 = false) := ⟨by decide +kernel⟩
def k366 : PLift (ok 5996546 = false) := ⟨by decide +kernel⟩
def k367 : PLift (ok 6012930 = false) := ⟨by decide +kernel⟩
def k368 : PLift (ok 6029314 = false) := ⟨by decide +kernel⟩
def k369 : PLift (ok 6045698 = false) := ⟨by decide +kernel⟩
def k370 : PLift (ok 6062082 = false) := ⟨by decide +kernel⟩
def k371 : PLift (ok 6078466 = false) := ⟨by decide +kernel⟩
def k372 : PLift (ok 6094850 = false) := ⟨by decide +kernel⟩
def k373 : PLift (ok 6111234 = false) := ⟨by decide +kernel⟩
def k374 : PLift (ok 6127618 = false) := ⟨by decide +kernel⟩
def k375 : PLift (ok 6144002 = false) := ⟨by decide +kernel⟩
def k376 : PLift (ok 6160386 = false) := ⟨by decide +kernel⟩
def k377 : PLift (ok 6176770 = false) := ⟨by decide +kernel⟩
def k378 : PLift (ok 6193154 = false) := ⟨by decide +kernel⟩
def k379 : PLift (ok 6209538 = false) := ⟨by decide +kernel⟩
def k380 : PLift (ok 6225922 = false) := ⟨by decide +kernel⟩
def k381 : PLift (ok 6242306 = false) := ⟨by decide +kernel⟩
def k382 : PLift (ok 6258690 = false) := ⟨by decide +kernel⟩
def k383 : PLift (ok 6275074 = false) := ⟨by decide +kernel⟩
def k384 : PLift (ok 6291458 = false) := ⟨by decide +kernel⟩
def k385 : PLift (ok 6307842 = false) := ⟨by decide +kernel⟩
def k386 : PLift (ok 6324226 = false) := ⟨by decide +kernel⟩
def k387 : PLift (ok 6340610 = false) := ⟨by decide +kernel⟩
def k388 : PLift (ok 6356994 = false) := ⟨by decide +kernel⟩
def k389 : PLift (ok 6373378 = false) := ⟨by decide +kernel⟩
def k390 : PLift (ok 6389762 = false) := ⟨by decide +kernel⟩
def k391 : PLift (ok 6406146 = false) := ⟨by decide +kernel⟩
def k392 : PLift (ok 6422530 = false) := ⟨by decide +kernel⟩
def k393 : PLift (ok 6438914 = false) := ⟨by decide +kernel⟩
def k394 : PLift (ok 6455298 = false) := ⟨by decide +kernel⟩
def k395 : PLift (ok 6471682 = false) := ⟨by decide +kernel⟩
def k396 : PLift (ok 6488066 = false) := ⟨by decide +kernel⟩
def k397 : PLift (ok 6504450 = false) := ⟨by decide +kernel⟩
def k398 : PLift (ok 6520834 = false) := ⟨by decide +kernel⟩
def k399 : PLift (ok 6537218 = false) := ⟨by decide +kernel⟩
def k400 : PLift (ok 6553602 = false) := ⟨by decide +kernel⟩
def k401 : PLift (ok 6569986 = false) := ⟨by decide +kernel⟩
def k402 : PLift (ok 6586370 = false) := ⟨by decide +kernel⟩
def k403 : PLift (ok 6602754 = false) := ⟨by decide +kernel⟩
def k404 : PLift (ok 6619138 = false) := ⟨by decide +kernel⟩
def k405 : PLift (ok 6635522 = false) := ⟨by decide +kernel⟩
def k406 : PLift (ok 6651906 = false) := ⟨by decide +kernel⟩
def k407 : PLift (ok 6668290 = false) := ⟨by decide +kernel⟩
def k408 : PLift (ok 6684674 = false) := ⟨by decide +kernel⟩
def k409 : PLift (ok 6701058 = false) := ⟨by decide +kernel⟩
def k410 : PLift (ok 6717442 = false) := ⟨by decide +kernel⟩
def k411 : PLift (ok 6733826 = false) := ⟨by decide +kernel⟩
def k412 : PLift (ok 6750210 = false) := ⟨by decide +kernel⟩
def k413 : PLift (ok 6766594 = false) := ⟨by decide +kernel⟩
def k414 : PLift (ok 6782978 = false) := ⟨by decide +kernel⟩
def k415 : PLift (ok 6799362 = false) := ⟨by decide +kernel⟩
def k416 : PLift (ok 6815746 = false) := ⟨by decide +kernel⟩
def k417 : PLift (ok 6832130 = false) := ⟨by decide +kernel⟩
def k418 : PLift (ok 6848514 = false) := ⟨by decide +kernel⟩
def k419 : PLift (ok 6864898 = false) := ⟨by decide +kernel⟩
def k420 : PLift (ok 6881282 = false) := ⟨by decide +kernel⟩
def k421 : PLift (ok 6897666 = false) := ⟨by decide +kernel⟩
def k422 : PLift (ok 6914050 = false) := ⟨by decide +kernel⟩
def k423 : PLift (ok 6930434 = false) := ⟨by decide +kernel⟩
def k424 : PLift (ok 6946818 = false) := ⟨by decide +kernel⟩
def k425 : PLift (ok 6963202 = false) := ⟨by decide +kernel⟩
def k426 : PLift (ok 6979586 = false) := ⟨by decide +kernel⟩
def k427 : PLift (ok 6995970 = false) := ⟨by decide +kernel⟩
def k428 : PLift (ok 7012354 = false) := ⟨by decide +kernel⟩
def k429 : PLift (ok 7028738 = false) := ⟨by decide +kernel⟩
def k430 : PLift (ok 7045122 = false) := ⟨by decide +kernel⟩
def k431 : PLift (ok 7061506 = false) := ⟨by decide +kernel⟩
def k432 : PLift (ok 7077890 = false) := ⟨by decide +kernel⟩
def k433 : PLift (ok 7094274 = false) := ⟨by decide +kernel⟩
def k434 : PLift (ok 7110658 = false) := ⟨by decide +kernel⟩
def k435 : PLift (ok 7127042 = false) := ⟨by decide +kernel⟩
def k436 : PLift (ok 7143426 = false) := ⟨by decide +kernel⟩
def k437 : PLift (ok 7159810 = false) := ⟨by decide +kernel⟩
def k438 : PLift (ok 7176194 = false) := ⟨by decide +kernel⟩
def k439 : PLift (ok 7192578 = false) := ⟨by decide +kernel⟩
def k440 : PLift (ok 7208962 = false) := ⟨by decide +kernel⟩
def k441 : PLift (ok 7225346 = false) := ⟨by decide +kernel⟩
def k442 : PLift (ok 7241730 = false) := ⟨by decide +kernel⟩
def k443 : PLift (ok 7258114 = false) := ⟨by decide +kernel⟩
def k444 : PLift (ok 7274498 = false) := ⟨by decide +kernel⟩
def k445 : PLift (ok 7290882 = false) := ⟨by decide +kernel⟩
def k446 : PLift (ok 7307266 = false) := ⟨by decide +kernel⟩
def k447 : PLift (ok 7323650 = false) := ⟨by decide +kernel⟩
def k448 : PLift (ok 7340034 = false) := ⟨by decide +kernel⟩
def k449 : PLift (ok 7356418 = false) := ⟨by decide +kernel⟩
def k450 : PLift (ok 7372802 = false) := ⟨by decide +kernel⟩
def k451 : PLift (ok 7389186 = false) := ⟨by decide +kernel⟩
def k452 : PLift (ok 7405570 = false) := ⟨by decide +kernel⟩
def k453 : PLift (ok 7421954 = false) := ⟨by decide +kernel⟩
def k454 : PLift (ok 7438338 = false) := ⟨by decide +kernel⟩
def k455 : PLift (ok 7454722 = false) := ⟨by decide +kernel⟩
def k456 : PLift (ok 7471106 = false) := ⟨by decide +kernel⟩
def k457 : PLift (ok 7487490 = false) := ⟨by decide +kernel⟩
def k458 : PLift (ok 7503874 = false) := ⟨by decide +kernel⟩
def k459 : PLift (ok 7520258 = false) := ⟨by decide +kernel⟩
def k460 : PLift (ok 7536642 = false) := ⟨by decide +kernel⟩
def k461 : PLift (ok 7553026 = false) := ⟨by decide +kernel⟩
def k462 : PLift (ok 7569410 = false) := ⟨by decide +kernel⟩
def k463 : PLift (ok 7585794 = false) := ⟨by decide +kernel⟩
def k464 : PLift (ok 7602178 = false) := ⟨by decide +kernel⟩
def k465 : PLift (ok 7618562 = false) := ⟨by decide +kernel⟩
def k466 : PLift (ok 7634946 = false) := ⟨by decide +kernel⟩
def k467 : PLift (ok 7651330 = false) := ⟨by decide +kernel⟩
def k468 : PLift (ok 7667714 = false) := ⟨by decide +kernel⟩
def k469 : PLift (ok 7684098 = false) := ⟨by decide +kernel⟩
def k470 : PLift (ok 7700482 = false) := ⟨by decide +kernel⟩
def k471 : PLift (ok 7716866 = false) := ⟨by decide +kernel⟩
def k472 : PLift (ok 7733250 = false) := ⟨by decide +kernel⟩
def k473 : PLift (ok 7749634 = false) := ⟨by decide +kernel⟩
def k474 : PLift (ok 7766018 = false) := ⟨by decide +kernel⟩
def k475 : PLift (ok 7782402 = false) := ⟨by decide +kernel⟩
def k476 : PLift (ok 7798786 = false) := ⟨by decide +kernel⟩
def k477 : PLift (ok 7815170 = false) := ⟨by decide +kernel⟩
def k478 : PLift (ok 7831554 = false) := ⟨by decide +kernel⟩
def k479 : PLift (ok 7847938 = false) := ⟨by decide +kernel⟩
def k480 : PLift (ok 7864322 = false) := ⟨by decide +kernel⟩
def k481 : PLift (ok 7880706 = false) := ⟨by decide +kernel⟩
def k482 : PLift (ok 7897090 = false) := ⟨by decide +kernel⟩
def k483 : PLift (ok 7913474 = false) := ⟨by decide +kernel⟩
def k484 : PLift (ok 7929858 = false) := ⟨by decide +kernel⟩
def k485 : PLift (ok 7946242 = false) := ⟨by decide +kernel⟩
def k486 : PLift (ok 7962626 = false) := ⟨by decide +kernel⟩
def k487 : PLift (ok 7979010 = false) := ⟨by decide +kernel⟩
def k488 : PLift (ok 7995394 = false) := ⟨by decide +kernel⟩
def k489 : PLift (ok 8011778 = false) := ⟨by decide +kernel⟩
def k490 : PLift (ok 8028162 = false) := ⟨by decide +kernel⟩
def k491 : PLift (ok 8044546 = false) := ⟨by decide +kernel⟩
def k492 : PLift (ok 8060930 = false) := ⟨by decide +kernel⟩
def k493 : PLift (ok 8077314 = false) := ⟨by decide +kernel⟩
def k494 : PLift (ok 8093698 = false) := ⟨by decide +kernel⟩
def k495 : PLift (ok 8110082 = false) := ⟨by decide +kernel⟩
def k496 : PLift (ok 8126466 = false) := ⟨by decide +kernel⟩
def k497 : PLift (ok 8142850 = false) := ⟨by decide +kernel⟩
def k498 : PLift (ok 8159234 = false) := ⟨by decide +kernel⟩
def k499 : PLift (ok 8175618 = false) := ⟨by decide +kernel⟩
def k500 : PLift (ok 8192002 = false) := ⟨by decide +kernel⟩
def k501 : PLift (ok 8208386 = false) := ⟨by decide +kernel⟩
def k502 : PLift (ok 8224770 = false) := ⟨by decide +kernel⟩
def k503 : PLift (ok 8241154 = false) := ⟨by decide +kernel⟩
def k504 : PLift (ok 8257538 = false) := ⟨by decide +kernel⟩
def k505 : PLift (ok 8273922 = false) := ⟨by decide +kernel⟩
def k506 : PLift (ok 8290306 = false) := ⟨by decide +kernel⟩
def k507 : PLift (ok 8306690 = false) := ⟨by decide +kernel⟩
def k508 : PLift (ok 8323074 = false) := ⟨by decide +kernel⟩
def k509 : PLift (ok 8339458 = false) := ⟨by decide +kernel⟩
def k510 : PLift (ok 8355842 = false) := ⟨by decide +kernel⟩
def k511 : PLift (ok 8372226 = false) := ⟨by decide +kernel⟩
def k512 : PLift (ok 8388610 = false) := ⟨by decide +kernel⟩
def k513 : PLift (ok 8404994 = false) := ⟨by decide +kernel⟩
def k514 : PLift (ok 8421378 = false) := ⟨by decide +kernel⟩
def k515 : PLift (ok 8437762 = false) := ⟨by decide +kernel⟩
def k516 : PLift (ok 8454146 = false) := ⟨by decide +kernel⟩
def k517 : PLift (ok 8470530 = false) := ⟨by decide +kernel⟩
def k518 : PLift (ok 8486914 = false) := ⟨by decide +kernel⟩
def k519 : PLift (ok 8503298 = false) := ⟨by decide +kernel⟩
def k520 : PLift (ok 8519682 = false) := ⟨by decide +kernel⟩
def k521 : PLift (ok 8536066 = false) := ⟨by decide +kernel⟩
def k522 : PLift (ok 8552450 = false) := ⟨by decide +kernel⟩
def k523 : PLift (ok 8568834 = false) := ⟨by decide +kernel⟩
def k524 : PLift (ok 8585218 = false) := ⟨by decide +kernel⟩
def k525 : PLift (ok 8601602 = false) := ⟨by decide +kernel⟩
def k526 : PLift (ok 8617986 = false) := ⟨by decide +kernel⟩
def k527 : PLift (ok 8634370 = false) := ⟨by decide +kernel⟩
def k528 : PLift (ok 8650754 = false) := ⟨by decide +kernel⟩
def k529 : PLift (ok 8667138 = false) := ⟨by decide +kernel⟩
def k530 : PLift (ok 8683522 = false) := ⟨by decide +kernel⟩
def k531 : PLift (ok 8699906 = false) := ⟨by decide +kernel⟩
def k532 : PLift (ok 8716290 = false) := ⟨by decide +kernel⟩
def k533 : PLift (ok 8732674 = false) := ⟨by decide +kernel⟩
def k534 : PLift (ok 8749058 = false) := ⟨by decide +kernel⟩
def k535 : PLift (ok 8765442 = false) := ⟨by decide +kernel⟩
def k536 : PLift (ok 8781826 = false) := ⟨by decide +kernel⟩
def k537 : PLift (ok 8798210 = false) := ⟨by decide +kernel⟩
def k538 : PLift (ok 8814594 = false) := ⟨by decide +kernel⟩
def k539 : PLift (ok 8830978 = false) := ⟨by decide +kernel⟩
def k540 : PLift (ok 8847362 = false) := ⟨by decide +kernel⟩
def k541 : PLift (ok 8863746 = false) := ⟨by decide +kernel⟩
def k542 : PLift (ok 8880130 = false) := ⟨by decide +kernel⟩
def k543 : PLift (ok 8896514 = false) := ⟨by decide +kernel⟩
def k544 : PLift (ok 8912898 = false) := ⟨by decide +kernel⟩
def k545 : PLift (ok 8929282 = false) := ⟨by decide +kernel⟩
def k546 : PLift (ok 8945666 = false) := ⟨by decide +kernel⟩
def k547 : PLift (ok 8962050 = false) := ⟨by decide +kernel⟩
def k548 : PLift (ok 8978434 = false) := ⟨by decide +kernel⟩
def k549 : PLift (ok 8994818 = false) := ⟨by decide +kernel⟩
def k550 : PLift (ok 9011202 = false) := ⟨by decide +kernel⟩
def k551 : PLift (ok 9027586 = false) := ⟨by decide +kernel⟩
def k552 : PLift (ok 9043970 = false) := ⟨by decide +kernel⟩
def k553 : PLift (ok 9060354 = false) := ⟨by decide +kernel⟩
def k554 : PLift (ok 9076738 = false) := ⟨by decide +kernel⟩
def k555 : PLift (ok 9093122 = false) := ⟨by decide +kernel⟩
def k556 : PLift (ok 9109506 = false) := ⟨by decide +kernel⟩
def k557 : PLift (ok 9125890 = false) := ⟨by decide +kernel⟩
def k558 : PLift (ok 9142274 = false) := ⟨by decide +kernel⟩
def k559 : PLift (ok 9158658 = false) := ⟨by decide +kernel⟩
def k560 : PLift (ok 9175042 = false) := ⟨by decide +kernel⟩
def k561 : PLift (ok 9191426 = false) := ⟨by decide +kernel⟩
def k562 : PLift (ok 9207810 = false) := ⟨by decide +kernel⟩
def k563 : PLift (ok 9224194 = false) := ⟨by decide +kernel⟩
def k564 : PLift (ok 9240578 = false) := ⟨by decide +kernel⟩
def k565 : PLift (ok 9256962 = false) := ⟨by decide +kernel⟩
def k566 : PLift (ok 9273346 = false) := ⟨by decide +kernel⟩
def k567 : PLift (ok 9289730 = false) := ⟨by decide +kernel⟩
def k568 : PLift (ok 9306114 = false) := ⟨by decide +kernel⟩
def k569 : PLift (ok 9322498 = false) := ⟨by decide +kernel⟩
def k570 : PLift (ok 9338882 = false) := ⟨by decide +kernel⟩
def k571 : PLift (ok 9355266 = false) := ⟨by decide +kernel⟩
def k572 : PLift (ok 9371650 = false) := ⟨by decide +kernel⟩
def k573 : PLift (ok 9388034 = false) := ⟨by decide +kernel⟩
def k574 : PLift (ok 9404418 = false) := ⟨by decide +kernel⟩
def k575 : PLift (ok 9420802 = false) := ⟨by decide +kernel⟩
def k576 : PLift (ok 9437186 = false) := ⟨by decide +kernel⟩
def k577 : PLift (ok 9453570 = false) := ⟨by decide +kernel⟩
def k578 : PLift (ok 9469954 = false) := ⟨by decide +kernel⟩
def k579 : PLift (ok 9486338 = false) := ⟨by decide +kernel⟩
def k580 : PLift (ok 9502722 = false) := ⟨by decide +kernel⟩
def k581 : PLift (ok 9519106 = false) := ⟨by decide +kernel⟩
def k582 : PLift (ok 9535490 = false) := ⟨by decide +kernel⟩
def k583 : PLift (ok 9551874 = false) := ⟨by decide +kernel⟩
def k584 : PLift (ok 9568258 = false) := ⟨by decide +kernel⟩
def k585 : PLift (ok 9584642 = false) := ⟨by decide +kernel⟩
def k586 : PLift (ok 9601026 = false) := ⟨by decide +kernel⟩
def k587 : PLift (ok 9617410 = false) := ⟨by decide +kernel⟩
def k588 : PLift (ok 9633794 = false) := ⟨by decide +kernel⟩
def k589 : PLift (ok 9650178 = false) := ⟨by decide +kernel⟩
def k590 : PLift (ok 9666562 = false) := ⟨by decide +kernel⟩
def k591 : PLift (ok 9682946 = false) := ⟨by decide +kernel⟩
def k592 : PLift (ok 9699330 = false) := ⟨by decide +kernel⟩
def k593 : PLift (ok 9715714 = false) := ⟨by decide +kernel⟩
def k594 : PLift (ok 9732098 = false) := ⟨by decide +kernel⟩
def k595 : PLift (ok 9748482 = false) := ⟨by decide +kernel⟩
def k596 : PLift (ok 9764866 = false) := ⟨by decide +kernel⟩
def k597 : PLift (ok 9781250 = false) := ⟨by decide +kernel⟩
def k598 : PLift (ok 9797634 = false) := ⟨by decide +kernel⟩
def k599 : PLift (ok 9814018 = false) := ⟨by decide +kernel⟩
def k600 : PLift (ok 9830402 = false) := ⟨by decide +kernel⟩
def k601 : PLift (ok 9846786 = false) := ⟨by decide +kernel⟩
def k602 : PLift (ok 9863170 = false) := ⟨by decide +kernel⟩
def k603 : PLift (ok 9879554 = false) := ⟨by decide +kernel⟩
def k604 : PLift (ok 9895938 = false) := ⟨by decide +kernel⟩
def k605 : PLift (ok 9912322 = false) := ⟨by decide +kernel⟩
def k606 : PLift (ok 9928706 = false) := ⟨by decide +kernel⟩
def k607 : PLift (ok 9945090 = false) := ⟨by decide +kernel⟩
def k608 : PLift (ok 9961474 = false) := ⟨by decide +kernel⟩
def k609 : PLift (ok 9977858 = false) := ⟨by decide +kernel⟩
def k610 : PLift (ok 9994242 = false) := ⟨by decide +kernel⟩
def k611 : PLift (ok 10010626 = false) := ⟨by decide +kernel⟩
def k612 : PLift (ok 10027010 = false) := ⟨by decide +kernel⟩
def k613 : PLift (ok 10043394 = false) := ⟨by decide +kernel⟩
def k614 : PLift (ok 10059778 = false) := ⟨by decide +kernel⟩
def k615 : PLift (ok 10076162 = false) := ⟨by decide +kernel⟩
def k616 : PLift (ok 10092546 = false) := ⟨by decide +kernel⟩
def k617 : PLift (ok 10108930 = false) := ⟨by decide +kernel⟩
def k618 : PLift (ok 10125314 = false) := ⟨by decide +kernel⟩
def k619 : PLift (ok 10141698 = false) := ⟨by decide +kernel⟩
def k620 : PLift (ok 10158082 = false) := ⟨by decide +kernel⟩
def k621 : PLift (ok 10174466 = false) := ⟨by decide +kernel⟩
def k622 : PLift (ok 10190850 = false) := ⟨by decide +kernel⟩
def k623 : PLift (ok 10207234 = false) := ⟨by decide +kernel⟩
def k624 : PLift (ok 10223618 = false) := ⟨by decide +kernel⟩
def k625 : PLift (ok 10240002 = false) := ⟨by decide +kernel⟩
def k626 : PLift (ok 10256386 = false) := ⟨by decide +kernel⟩
def k627 : PLift (ok 10272770 = false) := ⟨by decide +kernel⟩
def k628 : PLift (ok 10289154 = false) := ⟨by decide +kernel⟩
def k629 : PLift (ok 10305538 = false) := ⟨by decide +kernel⟩
def k630 : PLift (ok 10321922 = false) := ⟨by decide +kernel⟩
def k631 : PLift (ok 10338306 = false) := ⟨by decide +kernel⟩
def k632 : PLift (ok 10354690 = false) := ⟨by decide +kernel⟩
def k633 : PLift (ok 10371074 = false) := ⟨by decide +kernel⟩
def k634 : PLift (ok 10387458 = false) := ⟨by decide +kernel⟩
def k635 : PLift (ok 10403842 = false) := ⟨by decide +kernel⟩
def k636 : PLift (ok 10420226 = false) := ⟨by decide +kernel⟩
def k637 : PLift (ok 10436610 = false) := ⟨by decide +kernel⟩
def k638 : PLift (ok 10452994 = false) := ⟨by decide +kernel⟩
def k639 : PLift (ok 10469378 = false) := ⟨by decide +kernel⟩
def k640 : PLift (ok 10485762 = false) := ⟨by decide +kernel⟩
def k641 : PLift (ok 10502146 = false) := ⟨by decide +kernel⟩
def k642 : PLift (ok 10518530 = false) := ⟨by decide +kernel⟩
def k643 : PLift (ok 10534914 = false) := ⟨by decide +kernel⟩
def k644 : PLift (ok 10551298 = false) := ⟨by decide +kernel⟩
def k645 : PLift (ok 10567682 = false) := ⟨by decide +kernel⟩
def k646 : PLift (ok 10584066 = false) := ⟨by decide +kernel⟩
def k647 : PLift (ok 10600450 = false) := ⟨by decide +kernel⟩
def k648 : PLift (ok 10616834 = false) := ⟨by decide +kernel⟩
def k649 : PLift (ok 10633218 = false) := ⟨by decide +kernel⟩
def k650 : PLift (ok 10649602 = false) := ⟨by decide +kernel⟩
def k651 : PLift (ok 10665986 = false) := ⟨by decide +kernel⟩
def k652 : PLift (ok 10682370 = false) := ⟨by decide +kernel⟩
def k653 : PLift (ok 10698754 = false) := ⟨by decide +kernel⟩
def k654 : PLift (ok 10715138 = false) := ⟨by decide +kernel⟩
def k655 : PLift (ok 10731522 = false) := ⟨by decide +kernel⟩
def k656 : PLift (ok 10747906 = false) := ⟨by decide +kernel⟩
def k657 : PLift (ok 10764290 = false) := ⟨by decide +kernel⟩
def k658 : PLift (ok 10780674 = false) := ⟨by decide +kernel⟩
def k659 : PLift (ok 10797058 = false) := ⟨by decide +kernel⟩
def k660 : PLift (ok 10813442 = false) := ⟨by decide +kernel⟩
def k661 : PLift (ok 10829826 = false) := ⟨by decide +kernel⟩
def k662 : PLift (ok 10846210 = false) := ⟨by decide +kernel⟩
def k663 : PLift (ok 10862594 = false) := ⟨by decide +kernel⟩
def k664 : PLift (ok 10878978 = false) := ⟨by decide +kernel⟩
def k665 : PLift (ok 10895362 = false) := ⟨by decide +kernel⟩
def k666 : PLift (ok 10911746 = false) := ⟨by decide +kernel⟩
def k667 : PLift (ok 10928130 = false) := ⟨by decide +kernel⟩
def k668 : PLift (ok 10944514 = false) := ⟨by decide +kernel⟩
def k669 : PLift (ok 10960898 = false) := ⟨by decide +kernel⟩
def k670 : PLift (ok 10977282 = false) := ⟨by decide +kernel⟩
def k671 : PLift (ok 10993666 = false) := ⟨by decide +kernel⟩
def k672 : PLift (ok 11010050 = false) := ⟨by decide +kernel⟩
def k673 : PLift (ok 11026434 = false) := ⟨by decide +kernel⟩
def k674 : PLift (ok 11042818 = false) := ⟨by decide +kernel⟩
def k675 : PLift (ok 11059202 = false) := ⟨by decide +kernel⟩
def k676 : PLift (ok 11075586 = false) := ⟨by decide +kernel⟩
def k677 : PLift (ok 11091970 = false) := ⟨by decide +kernel⟩
def k678 : PLift (ok 11108354 = false) := ⟨by decide +kernel⟩
def k679 : PLift (ok 11124738 = false) := ⟨by decide +kernel⟩
def k680 : PLift (ok 11141122 = false) := ⟨by decide +kernel⟩
def k681 : PLift (ok 11157506 = false) := ⟨by decide +kernel⟩
def k682 : PLift (ok 11173890 = false) := ⟨by decide +kernel⟩
def k683 : PLift (ok 11190274 = false) := ⟨by decide +kernel⟩
def k684 : PLift (ok 11206658 = false) := ⟨by decide +kernel⟩
def k685 : PLift (ok 11223042 = false) := ⟨by decide +kernel⟩
def k686 : PLift (ok 11239426 = false) := ⟨by decide +kernel⟩
def k687 : PLift (ok 11255810 = false) := ⟨by decide +kernel⟩
def k688 : PLift (ok 11272194 = false) := ⟨by decide +kernel⟩
def k689 : PLift (ok 11288578 = false) := ⟨by decide +kernel⟩
def k690 : PLift (ok 11304962 = false) := ⟨by decide +kernel⟩
def k691 : PLift (ok 11321346 = false) := ⟨by decide +kernel⟩
def k692 : PLift (ok 11337730 = false) := ⟨by decide +kernel⟩
def k693 : PLift (ok 11354114 = false) := ⟨by decide +kernel⟩
def k694 : PLift (ok 11370498 = false) := ⟨by decide +kernel⟩
def k695 : PLift (ok 11386882 = false) := ⟨by decide +kernel⟩
def k696 : PLift (ok 11403266 = false) := ⟨by decide +kernel⟩
def k697 : PLift (ok 11419650 = false) := ⟨by decide +kernel⟩
def k698 : PLift (ok 11436034 = false) := ⟨by decide +kernel⟩
def k699 : PLift (ok 11452418 = false) := ⟨by decide +kernel⟩
def k700 : PLift (ok 11468802 = false) := ⟨by decide +kernel⟩
def k701 : PLift (ok 11485186 = false) := ⟨by decide +kernel⟩
def k702 : PLift (ok 11501570 = false) := ⟨by decide +kernel⟩
def k703 : PLift (ok 11517954 = false) := ⟨by decide +kernel⟩
def k704 : PLift (ok 11534338 = false) := ⟨by decide +kernel⟩
def k705 : PLift (ok 11550722 = false) := ⟨by decide +kernel⟩
def k706 : PLift (ok 11567106 = false) := ⟨by decide +kernel⟩
def k707 : PLift (ok 11583490 = false) := ⟨by decide +kernel⟩
def k708 : PLift (ok 11599874 = false) := ⟨by decide +kernel⟩
def k709 : PLift (ok 11616258 = false) := ⟨by decide +kernel⟩
def k710 : PLift (ok 11632642 = false) := ⟨by decide +kernel⟩
def k711 : PLift (ok 11649026 = false) := ⟨by decide +kernel⟩
def k712 : PLift (ok 11665410 = false) := ⟨by decide +kernel⟩
def k713 : PLift (ok 11681794 = false) := ⟨by decide +kernel⟩
def k714 : PLift (ok 11698178 = false) := ⟨by decide +kernel⟩
def k715 : PLift (ok 11714562 = false) := ⟨by decide +kernel⟩
def k716 : PLift (ok 11730946 = false) := ⟨by decide +kernel⟩
def k717 : PLift (ok 11747330 = false) := ⟨by decide +kernel⟩
def k718 : PLift (ok 11763714 = false) := ⟨by decide +kernel⟩
def k719 : PLift (ok 11780098 = false) := ⟨by decide +kernel⟩
def k720 : PLift (ok 11796482 = false) := ⟨by decide +kernel⟩
def k721 : PLift (ok 11812866 = false) := ⟨by decide +kernel⟩
def k722 : PLift (ok 11829250 = false) := ⟨by decide +kernel⟩
def k723 : PLift (ok 11845634 = false) := ⟨by decide +kernel⟩
def k724 : PLift (ok 11862018 = false) := ⟨by decide +kernel⟩
def k725 : PLift (ok 11878402 = false) := ⟨by decide +kernel⟩
def k726 : PLift (ok 11894786 = false) := ⟨by decide +kernel⟩
def k727 : PLift (ok 11911170 = false) := ⟨by decide +kernel⟩
def k728 : PLift (ok 11927554 = false) := ⟨by decide +kernel⟩
def k729 : PLift (ok 11943938 = false) := ⟨by decide +kernel⟩
def k730 : PLift (ok 11960322 = false) := ⟨by decide +kernel⟩
def k731 : PLift (ok 11976706 = false) := ⟨by decide +kernel⟩
def k732 : PLift (ok 11993090 = false) := ⟨by decide +kernel⟩
def k733 : PLift (ok 12009474 = false) := ⟨by decide +kernel⟩
def k734 : PLift (ok 12025858 = false) := ⟨by decide +kernel⟩
def k735 : PLift (ok 12042242 = false) := ⟨by decide +kernel⟩
def k736 : PLift (ok 12058626 = false) := ⟨by decide +kernel⟩
def k737 : PLift (ok 12075010 = false) := ⟨by decide +kernel⟩
def k738 : PLift (ok 12091394 = false) := ⟨by decide +kernel⟩
def k739 : PLift (ok 12107778 = false) := ⟨by decide +kernel⟩
def k740 : PLift (ok 12124162 = false) := ⟨by decide +kernel⟩
def k741 : PLift (ok 12140546 = false) := ⟨by decide +kernel⟩
def k742 : PLift (ok 12156930 = false) := ⟨by decide +kernel⟩
def k743 : PLift (ok 12173314 = false) := ⟨by decide +kernel⟩
def k744 : PLift (ok 12189698 = false) := ⟨by decide +kernel⟩
def k745 : PLift (ok 12206082 = false) := ⟨by decide +kernel⟩
def k746 : PLift (ok 12222466 = false) := ⟨by decide +kernel⟩
def k747 : PLift (ok 12238850 = false) := ⟨by decide +kernel⟩
def k748 : PLift (ok 12255234 = false) := ⟨by decide +kernel⟩
def k749 : PLift (ok 12271618 = false) := ⟨by decide +kernel⟩
def k750 : PLift (ok 12288002 = false) := ⟨by decide +kernel⟩
def k751 : PLift (ok 12304386 = false) := ⟨by decide +kernel⟩
def k752 : PLift (ok 12320770 = false) := ⟨by decide +kernel⟩
def k753 : PLift (ok 12337154 = false) := ⟨by decide +kernel⟩
def k754 : PLift (ok 12353538 = false) := ⟨by decide +kernel⟩
def k755 : PLift (ok 12369922 = false) := ⟨by decide +kernel⟩
def k756 : PLift (ok 12386306 = false) := ⟨by decide +kernel⟩
def k757 : PLift (ok 12402690 = false) := ⟨by decide +kernel⟩
def k758 : PLift (ok 12419074 = false) := ⟨by decide +kernel⟩
def k759 : PLift (ok 12435458 = false) := ⟨by decide +kernel⟩
def k760 : PLift (ok 12451842 = false) := ⟨by decide +kernel⟩
def k761 : PLift (ok 12468226 = false) := ⟨by decide +kernel⟩
def k762 : PLift (ok 12484610 = false) := ⟨by decide +kernel⟩
def k763 : PLift (ok 12500994 = false) := ⟨by decide +kernel⟩
def k764 : PLift (ok 12517378 = false) := ⟨by decide +kernel⟩
def k765 : PLift (ok 12533762 = false) := ⟨by decide +kernel⟩
def k766 : PLift (ok 12550146 = false) := ⟨by decide +kernel⟩
def k767 : PLift (ok 12566530 = false) := ⟨by decide +kernel⟩
def k768 : PLift (ok 12582914 = false) := ⟨by decide +kernel⟩
def k769 : PLift (ok 12599298 = false) := ⟨by decide +kernel⟩
def k770 : PLift (ok 12615682 = false) := ⟨by decide +kernel⟩
def k771 : PLift (ok 12632066 = false) := ⟨by decide +kernel⟩
def k772 : PLift (ok 12648450 = false) := ⟨by decide +kernel⟩
def k773 : PLift (ok 12664834 = false) := ⟨by decide +kernel⟩
def k774 : PLift (ok 12681218 = false) := ⟨by decide +kernel⟩
def k775 : PLift (ok 12697602 = false) := ⟨by decide +kernel⟩
def k776 : PLift (ok 12713986 = false) := ⟨by decide +kernel⟩
def k777 : PLift (ok 12730370 = false) := ⟨by decide +kernel⟩
def k778 : PLift (ok 12746754 = false) := ⟨by decide +kernel⟩
def k779 : PLift (ok 12763138 = false) := ⟨by decide +kernel⟩
def k780 : PLift (ok 12779522 = false) := ⟨by decide +kernel⟩
def k781 : PLift (ok 12795906 = false) := ⟨by decide +kernel⟩
def k782 : PLift (ok 12812290 = false) := ⟨by decide +kernel⟩
def k783 : PLift (ok 12828674 = false) := ⟨by decide +kernel⟩
def k784 : PLift (ok 12845058 = false) := ⟨by decide +kernel⟩
def k785 : PLift (ok 12861442 = false) := ⟨by decide +kernel⟩
def k786 : PLift (ok 12877826 = false) := ⟨by decide +kernel⟩
def k787 : PLift (ok 12894210 = false) := ⟨by decide +kernel⟩
def k788 : PLift (ok 12910594 = false) := ⟨by decide +kernel⟩
def k789 : PLift (ok 12926978 = false) := ⟨by decide +kernel⟩
def k790 : PLift (ok 12943362 = false) := ⟨by decide +kernel⟩
def k791 : PLift (ok 12959746 = false) := ⟨by decide +kernel⟩
def k792 : PLift (ok 12976130 = false) := ⟨by decide +kernel⟩
def k793 : PLift (ok 12992514 = false) := ⟨by decide +kernel⟩
def k794 : PLift (ok 13008898 = false) := ⟨by decide +kernel⟩
def k795 : PLift (ok 13025282 = false) := ⟨by decide +kernel⟩
def k796 : PLift (ok 13041666 = false) := ⟨by decide +kernel⟩
def k797 : PLift (ok 13058050 = false) := ⟨by decide +kernel⟩
def k798 : PLift (ok 13074434 = false) := ⟨by decide +kernel⟩
def k799 : PLift (ok 13090818 = false) := ⟨by decide +kernel⟩
def k800 : PLift (ok 13107202 = false) := ⟨by decide +kernel⟩
def k801 : PLift (ok 13123586 = false) := ⟨by decide +kernel⟩
def k802 : PLift (ok 13139970 = false) := ⟨by decide +kernel⟩
def k803 : PLift (ok 13156354 = false) := ⟨by decide +kernel⟩
def k804 : PLift (ok 13172738 = false) := ⟨by decide +kernel⟩
def k805 : PLift (ok 13189122 = false) := ⟨by decide +kernel⟩
def k806 : PLift (ok 13205506 = false) := ⟨by decide +kernel⟩
def k807 : PLift (ok 13221890 = false) := ⟨by decide +kernel⟩
def k808 : PLift (ok 13238274 = false) := ⟨by decide +kernel⟩
def k809 : PLift (ok 13254658 = false) := ⟨by decide +kernel⟩
def k810 : PLift (ok 13271042 = false) := ⟨by decide +kernel⟩
def k811 : PLift (ok 13287426 = false) := ⟨by decide +kernel⟩
def k812 : PLift (ok 13303810 = false) := ⟨by decide +kernel⟩
def k813 : PLift (ok 13320194 = false) := ⟨by decide +kernel⟩
def k814 : PLift (ok 13336578 = false) := ⟨by decide +kernel⟩
def k815 : PLift (ok 13352962 = false) := ⟨by decide +kernel⟩
def k816 : PLift (ok 13369346 = false) := ⟨by decide +kernel⟩
def k817 : PLift (ok 13385730 = false) := ⟨by decide +kernel⟩
def k818 : PLift (ok 13402114 = false) := ⟨by decide +kernel⟩
def k819 : PLift (ok 13418498 = false) := ⟨by decide +kernel⟩
def k820 : PLift (ok 13434882 = false) := ⟨by decide +kernel⟩
def k821 : PLift (ok 13451266 = false) := ⟨by decide +kernel⟩
def k822 : PLift (ok 13467650 = false) := ⟨by decide +kernel⟩
def k823 : PLift (ok 13484034 = false) := ⟨by decide +kernel⟩
def k824 : PLift (ok 13500418 = false) := ⟨by decide +kernel⟩
def k825 : PLift (ok 13516802 = false) := ⟨by decide +kernel⟩
def k826 : PLift (ok 13533186 = false) := ⟨by decide +kernel⟩
def k827 : PLift (ok 13549570 = false) := ⟨by decide +kernel⟩
def k828 : PLift (ok 13565954 = false) := ⟨by decide +kernel⟩
def k829 : PLift (ok 13582338 = false) := ⟨by decide +kernel⟩
def k830 : PLift (ok 13598722 = false) := ⟨by decide +kernel⟩
def k831 : PLift (ok 13615106 = false) := ⟨by decide +kernel⟩
def k832 : PLift (ok 13631490 = false) := ⟨by decide +kernel⟩
def k833 : PLift (ok 13647874 = false) := ⟨by decide +kernel⟩
def k834 : PLift (ok 13664258 = false) := ⟨by decide +kernel⟩
def k835 : PLift (ok 13680642 = false) := ⟨by decide +kernel⟩
def k836 : PLift (ok 13697026 = false) := ⟨by decide +kernel⟩
def k837 : PLift (ok 13713410 = false) := ⟨by decide +kernel⟩
def k838 : PLift (ok 13729794 = false) := ⟨by decide +kernel⟩
def k839 : PLift (ok 13746178 = false) := ⟨by decide +kernel⟩
def k840 : PLift (ok 13762562 = false) := ⟨by decide +kernel⟩
def k841 : PLift (ok 13778946 = false) := ⟨by decide +kernel⟩
def k842 : PLift (ok 13795330 = false) := ⟨by decide +kernel⟩
def k843 : PLift (ok 13811714 = false) := ⟨by decide +kernel⟩
def k844 : PLift (ok 13828098 = false) := ⟨by decide +kernel⟩
def k845 : PLift (ok 13844482 = false) := ⟨by decide +kernel⟩
def k846 : PLift (ok 13860866 = false) := ⟨by decide +kernel⟩
def k847 : PLift (ok 13877250 = false) := ⟨by decide +kernel⟩
def k848 : PLift (ok 13893634 = false) := ⟨by decide +kernel⟩
def k849 : PLift (ok 13910018 = false) := ⟨by decide +kernel⟩
def k850 : PLift (ok 13926402 = false) := ⟨by decide +kernel⟩
def k851 : PLift (ok 13942786 = false) := ⟨by decide +kernel⟩
def k852 : PLift (ok 13959170 = false) := ⟨by decide +kernel⟩
def k853 : PLift (ok 13975554 = false) := ⟨by decide +kernel⟩
def k854 : PLift (ok 13991938 = false) := ⟨by decide +kernel⟩
def k855 : PLift (ok 14008322 = false) := ⟨by decide +kernel⟩
def k856 : PLift (ok 14024706 = false) := ⟨by decide +kernel⟩
def k857 : PLift (ok 14041090 = false) := ⟨by decide +kernel⟩
def k858 : PLift (ok 14057474 = false) := ⟨by decide +kernel⟩
def k859 : PLift (ok 14073858 = false) := ⟨by decide +kernel⟩
def k860 : PLift (ok 14090242 = false) := ⟨by decide +kernel⟩
def k861 : PLift (ok 14106626 = false) := ⟨by decide +kernel⟩
def k862 : PLift (ok 14123010 = false) := ⟨by decide +kernel⟩
def k863 : PLift (ok 14139394 = false) := ⟨by decide +kernel⟩
def k864 : PLift (ok 14155778 = false) := ⟨by decide +kernel⟩
def k865 : PLift (ok 14172162 = false) := ⟨by decide +kernel⟩
def k866 : PLift (ok 14188546 = false) := ⟨by decide +kernel⟩
def k867 : PLift (ok 14204930 = false) := ⟨by decide +kernel⟩
def k868 : PLift (ok 14221314 = false) := ⟨by decide +kernel⟩
def k869 : PLift (ok 14237698 = false) := ⟨by decide +kernel⟩
def k870 : PLift (ok 14254082 = false) := ⟨by decide +kernel⟩
def k871 : PLift (ok 14270466 = false) := ⟨by decide +kernel⟩
def k872 : PLift (ok 14286850 = false) := ⟨by decide +kernel⟩
def k873 : PLift (ok 14303234 = false) := ⟨by decide +kernel⟩
def k874 : PLift (ok 14319618 = false) := ⟨by decide +kernel⟩
def k875 : PLift (ok 14336002 = false) := ⟨by decide +kernel⟩
def k876 : PLift (ok 14352386 = false) := ⟨by decide +kernel⟩
def k877 : PLift (ok 14368770 = false) := ⟨by decide +kernel⟩
def k878 : PLift (ok 14385154 = false) := ⟨by decide +kernel⟩
def k879 : PLift (ok 14401538 = false) := ⟨by decide +kernel⟩
def k880 : PLift (ok 14417922 = false) := ⟨by decide +kernel⟩
def k881 : PLift (ok 14434306 = false) := ⟨by decide +kernel⟩
def k882 : PLift (ok 14450690 = false) := ⟨by decide +kernel⟩
def k883 : PLift (ok 14467074 = false) := ⟨by decide +kernel⟩
def k884 : PLift (ok 14483458 = false) := ⟨by decide +kernel⟩
def k885 : PLift (ok 14499842 = false) := ⟨by decide +kernel⟩
def k886 : PLift (ok 14516226 = false) := ⟨by decide +kernel⟩
def k887 : PLift (ok 14532610 = false) := ⟨by decide +kernel⟩
def k888 : PLift (ok 14548994 = false) := ⟨by decide +kernel⟩
def k889 : PLift (ok 14565378 = false) := ⟨by decide +kernel⟩
def k890 : PLift (ok 14581762 = false) := ⟨by decide +kernel⟩
def k891 : PLift (ok 14598146 = false) := ⟨by decide +kernel⟩
def k892 : PLift (ok 14614530 = false) := ⟨by decide +kernel⟩
def k893 : PLift (ok 14630914 = false) := ⟨by decide +kernel⟩
def k894 : PLift (ok 14647298 = false) := ⟨by decide +kernel⟩
def k895 : PLift (ok 14663682 = false) := ⟨by decide +kernel⟩
def k896 : PLift (ok 14680066 = false) := ⟨by decide +kernel⟩
def k897 : PLift (ok 14696450 = false) := ⟨by decide +kernel⟩
def k898 : PLift (ok 14712834 = false) := ⟨by decide +kernel⟩
def k899 : PLift (ok 14729218 = false) := ⟨by decide +kernel⟩
def k900 : PLift (ok 14745602 = false) := ⟨by decide +kernel⟩
def k901 : PLift (ok 14761986 = false) := ⟨by decide +kernel⟩
def k902 : PLift (ok 14778370 = false) := ⟨by decide +kernel⟩
def k903 : PLift (ok 14794754 = false) := ⟨by decide +kernel⟩
def k904 : PLift (ok 14811138 = false) := ⟨by decide +kernel⟩
def k905 : PLift (ok 14827522 = false) := ⟨by decide +kernel⟩
def k906 : PLift (ok 14843906 = false) := ⟨by decide +kernel⟩
def k907 : PLift (ok 14860290 = false) := ⟨by decide +kernel⟩
def k908 : PLift (ok 14876674 = false) := ⟨by decide +kernel⟩
def k909 : PLift (ok 14893058 = false) := ⟨by decide +kernel⟩
def k910 : PLift (ok 14909442 = false) := ⟨by decide +kernel⟩
def k911 : PLift (ok 14925826 = false) := ⟨by decide +kernel⟩
def k912 : PLift (ok 14942210 = false) := ⟨by decide +kernel⟩
def k913 : PLift (ok 14958594 = false) := ⟨by decide +kernel⟩
def k914 : PLift (ok 14974978 = false) := ⟨by decide +kernel⟩
def k915 : PLift (ok 14991362 = false) := ⟨by decide +kernel⟩
def k916 : PLift (ok 15007746 = false) := ⟨by decide +kernel⟩
def k917 : PLift (ok 15024130 = false) := ⟨by decide +kernel⟩
def k918 : PLift (ok 15040514 = false) := ⟨by decide +kernel⟩
def k919 : PLift (ok 15056898 = false) := ⟨by decide +kernel⟩
def k920 : PLift (ok 15073282 = false) := ⟨by decide +kernel⟩
def k921 : PLift (ok 15089666 = false) := ⟨by decide +kernel⟩
def k922 : PLift (ok 15106050 = false) := ⟨by decide +kernel⟩
def k923 : PLift (ok 15122434 = false) := ⟨by decide +kernel⟩
def k924 : PLift (ok 15138818 = false) := ⟨by decide +kernel⟩
def k925 : PLift (ok 15155202 = false) := ⟨by decide +kernel⟩
def k926 : PLift (ok 15171586 = false) := ⟨by decide +kernel⟩
def k927 : PLift (ok 15187970 = false) := ⟨by decide +kernel⟩
def k928 : PLift (ok 15204354 = false) := ⟨by decide +kernel⟩
def k929 : PLift (ok 15220738 = false) := ⟨by decide +kernel⟩
def k930 : PLift (ok 15237122 = false) := ⟨by decide +kernel⟩
def k931 : PLift (ok 15253506 = false) := ⟨by decide +kernel⟩
def k932 : PLift (ok 15269890 = false) := ⟨by decide +kernel⟩
def k933 : PLift (ok 15286274 = false) := ⟨by decide +kernel⟩
def k934 : PLift (ok 15302658 = false) := ⟨by decide +kernel⟩
def k935 : PLift (ok 15319042 = false) := ⟨by decide +kernel⟩
def k936 : PLift (ok 15335426 = false) := ⟨by decide +kernel⟩
def k937 : PLift (ok 15351810 = false) := ⟨by decide +kernel⟩
def k938 : PLift (ok 15368194 = false) := ⟨by decide +kernel⟩
def k939 : PLift (ok 15384578 = false) := ⟨by decide +kernel⟩
def k940 : PLift (ok 15400962 = false) := ⟨by decide +kernel⟩
def k941 : PLift (ok 15417346 = false) := ⟨by decide +kernel⟩
def k942 : PLift (ok 15433730 = false) := ⟨by decide +kernel⟩
def k943 : PLift (ok 15450114 = false) := ⟨by decide +kernel⟩
def k944 : PLift (ok 15466498 = false) := ⟨by decide +kernel⟩
def k945 : PLift (ok 15482882 = false) := ⟨by decide +kernel⟩
def k946 : PLift (ok 15499266 = false) := ⟨by decide +kernel⟩
def k947 : PLift (ok 15515650 = false) := ⟨by decide +kernel⟩
def k948 : PLift (ok 15532034 = false) := ⟨by decide +kernel⟩
def k949 : PLift (ok 15548418 = false) := ⟨by decide +kernel⟩
def k950 : PLift (ok 15564802 = false) := ⟨by decide +kernel⟩
def k951 : PLift (ok 15581186 = false) := ⟨by decide +kernel⟩
def k952 : PLift (ok 15597570 = false) := ⟨by decide +kernel⟩
def k953 : PLift (ok 15613954 = false) := ⟨by decide +kernel⟩
def k954 : PLift (ok 15630338 = false) := ⟨by decide +kernel⟩
def k955 : PLift (ok 15646722 = false) := ⟨by decide +kernel⟩
def k956 : PLift (ok 15663106 = false) := ⟨by decide +kernel⟩
def k957 : PLift (ok 15679490 = false) := ⟨by decide +kernel⟩
def k958 : PLift (ok 15695874 = false) := ⟨by decide +kernel⟩
def k959 : PLift (ok 15712258 = false) := ⟨by decide +kernel⟩
def k960 : PLift (ok 15728642 = false) := ⟨by decide +kernel⟩
def k961 : PLift (ok 15745026 = false) := ⟨by decide +kernel⟩
def k962 : PLift (ok 15761410 = false) := ⟨by decide +kernel⟩
def k963 : PLift (ok 15777794 = false) := ⟨by decide +kernel⟩
def k964 : PLift (ok 15794178 = false) := ⟨by decide +kernel⟩
def k965 : PLift (ok 15810562 = false) := ⟨by decide +kernel⟩
def k966 : PLift (ok 15826946 = false) := ⟨by decide +kernel⟩
def k967 : PLift (ok 15843330 = false) := ⟨by decide +kernel⟩
def k968 : PLift (ok 15859714 = false) := ⟨by decide +kernel⟩
def k969 : PLift (ok 15876098 = false) := ⟨by decide +kernel⟩
def k970 : PLift (ok 15892482 = false) := ⟨by decide +kernel⟩
def k971 : PLift (ok 15908866 = false) := ⟨by decide +kernel⟩
def k972 : PLift (ok 15925250 = false) := ⟨by decide +kernel⟩
def k973 : PLift (ok 15941634 = false) := ⟨by decide +kernel⟩
def k974 : PLift (ok 15958018 = false) := ⟨by decide +kernel⟩
def k975 : PLift (ok 15974402 = false) := ⟨by decide +kernel⟩
def k976 : PLift (ok 15990786 = false) := ⟨by decide +kernel⟩
def k977 : PLift (ok 16007170 = false) := ⟨by decide +kernel⟩
def k978 : PLift (ok 16023554 = false) := ⟨by decide +kernel⟩
def k979 : PLift (ok 16039938 = false) := ⟨by decide +kernel⟩
def k980 : PLift (ok 16056322 = false) := ⟨by decide +kernel⟩
def k981 : PLift (ok 16072706 = false) := ⟨by decide +kernel⟩
def k982 : PLift (ok 16089090 = false) := ⟨by decide +kernel⟩
def k983 : PLift (ok 16105474 = false) := ⟨by decide +kernel⟩
def k984 : PLift (ok 16121858 = false) := ⟨by decide +kernel⟩
def k985 : PLift (ok 16138242 = false) := ⟨by decide +kernel⟩
def k986 : PLift (ok 16154626 = false) := ⟨by decide +kernel⟩
def k987 : PLift (ok 16171010 = false) := ⟨by decide +kernel⟩
def k988 : PLift (ok 16187394 = false) := ⟨by decide +kernel⟩
def k989 : PLift (ok 16203778 = false) := ⟨by decide +kernel⟩
def k990 : PLift (ok 16220162 = false) := ⟨by decide +kernel⟩
def k991 : PLift (ok 16236546 = false) := ⟨by decide +kernel⟩
def k992 : PLift (ok 16252930 = false) := ⟨by decide +kernel⟩
def k993 : PLift (ok 16269314 = false) := ⟨by decide +kernel⟩
def k994 : PLift (ok 16285698 = false) := ⟨by decide +kernel⟩
def k995 : PLift (ok 16302082 = false) := ⟨by decide +kernel⟩
def k996 : PLift (ok 16318466 = false) := ⟨by decide +kernel⟩
def k997 : PLift (ok 16334850 = false) := ⟨by decide +kernel⟩
def k998 : PLift (ok 16351234 = false) := ⟨by decide +kernel⟩
def k999 : PLift (ok 16367618 = false) := ⟨by decide +kernel⟩
def k1000 : PLift (ok 16384002 = false) := ⟨by decide +kernel⟩
def k1001 : PLift (ok 16400386 = false) := ⟨by decide +kernel⟩
def k1002 : PLift (ok 16416770 = false) := ⟨by decide +kernel⟩
def k1003 : PLift (ok 16433154 = false) := ⟨by decide +kernel⟩
def k1004 : PLift (ok 16449538 = false) := ⟨by decide +kernel⟩
def k1005 : PLift (ok 16465922 = false) := ⟨by decide +kernel⟩
def k1006 : PLift (ok 16482306 = false) := ⟨by decide +kernel⟩
def k1007 : PLift (ok 16498690 = false) := ⟨by decide +kernel⟩
def k1008 : PLift (ok 16515074 = false) := ⟨by decide +kernel⟩
def k1009 : PLift (ok 16531458 = false) := ⟨by decide +kernel⟩
def k1010 : PLift (ok 16547842 = false) := ⟨by decide +kernel⟩
def k1011 : PLift (ok 16564226 = false) := ⟨by decide +kernel⟩
def k1012 : PLift (ok 16580610 = false) := ⟨by decide +kernel⟩
def k1013 : PLift (ok 16596994 = false) := ⟨by decide +kernel⟩
def k1014 : PLift (ok 16613378 = false) := ⟨by decide +kernel⟩
def k1015 : PLift (ok 16629762 = false) := ⟨by decide +kernel⟩
def k1016 : PLift (ok 16646146 = false) := ⟨by decide +kernel⟩
def k1017 : PLift (ok 16662530 = false) := ⟨by decide +kernel⟩
def k1018 : PLift (ok 16678914 = false) := ⟨by decide +kernel⟩
def k1019 : PLift (ok 16695298 = false) := ⟨by decide +kernel⟩
def k1020 : PLift (ok 16711682 = false) := ⟨by decide +kernel⟩
def k1021 : PLift (ok 16728066 = false) := ⟨by decide +kernel⟩
def k1022 : PLift (ok 16744450 = false) := ⟨by decide +kernel⟩
def k1023 : PLift (ok 16760834 = false) := ⟨by decide +kernel⟩
def k1024 : PLift (ok 16777218 = false) := ⟨by decide +kernel⟩
def k1025 : PLift (ok 16793602 = false) := ⟨by decide +kernel⟩
def k1026 : PLift (ok 16809986 = false) := ⟨by decide +kernel⟩
def k1027 : PLift (ok 16826370 = false) := ⟨by decide +kernel⟩
def k1028 : PLift (ok 16842754 = false) := ⟨by decide +kernel⟩
def k1029 : PLift (ok 16859138 = false) := ⟨by decide +kernel⟩
def k1030 : PLift (ok 16875522 = false) := ⟨by decide +kernel⟩
def k1031 : PLift (ok 16891906 = false) := ⟨by decide +kernel⟩
def k1032 : PLift (ok 16908290 = false) := ⟨by decide +kernel⟩
def k1033 : PLift (ok 16924674 = false) := ⟨by decide +kernel⟩
def k1034 : PLift (ok 16941058 = false) := ⟨by decide +kernel⟩
def k1035 : PLift (ok 16957442 = false) := ⟨by decide +kernel⟩
def k1036 : PLift (ok 16973826 = false) := ⟨by decide +kernel⟩
def k1037 : PLift (ok 16990210 = false) := ⟨by decide +kernel⟩
def k1038 : PLift (ok 17006594 = false) := ⟨by decide +kernel⟩
def k1039 : PLift (ok 17022978 = false) := ⟨by decide +kernel⟩
def k1040 : PLift (ok 17039362 = false) := ⟨by decide +kernel⟩
def k1041 : PLift (ok 17055746 = false) := ⟨by decide +kernel⟩
def k1042 : PLift (ok 17072130 = false) := ⟨by decide +kernel⟩
def k1043 : PLift (ok 17088514 = false) := ⟨by decide +kernel⟩
def k1044 : PLift (ok 17104898 = false) := ⟨by decide +kernel⟩
def k1045 : PLift (ok 17121282 = false) := ⟨by decide +kernel⟩
def k1046 : PLift (ok 17137666 = false) := ⟨by decide +kernel⟩
def k1047 : PLift (ok 17154050 = false) := ⟨by decide +kernel⟩
def k1048 : PLift (ok 17170434 = false) := ⟨by decide +kernel⟩
def k1049 : PLift (ok 17186818 = false) := ⟨by decide +kernel⟩
def k1050 : PLift (ok 17203202 = false) := ⟨by decide +kernel⟩
def k1051 : PLift (ok 17219586 = false) := ⟨by decide +kernel⟩
def k1052 : PLift (ok 17235970 = false) := ⟨by decide +kernel⟩
def k1053 : PLift (ok 17252354 = false) := ⟨by decide +kernel⟩
def k1054 : PLift (ok 17268738 = false) := ⟨by decide +kernel⟩
def k1055 : PLift (ok 17285122 = false) := ⟨by decide +kernel⟩
def k1056 : PLift (ok 17301506 = false) := ⟨by decide +kernel⟩
def k1057 : PLift (ok 17317890 = false) := ⟨by decide +kernel⟩
def k1058 : PLift (ok 17334274 = false) := ⟨by decide +kernel⟩
def k1059 : PLift (ok 17350658 = false) := ⟨by decide +kernel⟩
def k1060 : PLift (ok 17367042 = false) := ⟨by decide +kernel⟩
def k1061 : PLift (ok 17383426 = false) := ⟨by decide +kernel⟩
def k1062 : PLift (ok 17399810 = false) := ⟨by decide +kernel⟩
def k1063 : PLift (ok 17416194 = false) := ⟨by decide +kernel⟩
def k1064 : PLift (ok 17432578 = false) := ⟨by decide +kernel⟩
def k1065 : PLift (ok 17448962 = false) := ⟨by decide +kernel⟩
def k1066 : PLift (ok 17465346 = false) := ⟨by decide +kernel⟩
def k1067 : PLift (ok 17481730 = false) := ⟨by decide +kernel⟩
def k1068 : PLift (ok 17498114 = false) := ⟨by decide +kernel⟩
def k1069 : PLift (ok 17514498 = false) := ⟨by decide +kernel⟩
def k1070 : PLift (ok 17530882 = false) := ⟨by decide +kernel⟩
def k1071 : PLift (ok 17547266 = false) := ⟨by decide +kernel⟩
def k1072 : PLift (ok 17563650 = false) := ⟨by decide +kernel⟩
def k1073 : PLift (ok 17580034 = false) := ⟨by decide +kernel⟩
def k1074 : PLift (ok 17596418 = false) := ⟨by decide +kernel⟩
def k1075 : PLift (ok 17612802 = false) := ⟨by decide +kernel⟩
def k1076 : PLift (ok 17629186 = false) := ⟨by decide +kernel⟩
def k1077 : PLift (ok 17645570 = false) := ⟨by decide +kernel⟩
def k1078 : PLift (ok 17661954 = false) := ⟨by decide +kernel⟩
def k1079 : PLift (ok 17678338 = false) := ⟨by decide +kernel⟩
def k1080 : PLift (ok 17694722 = false) := ⟨by decide +kernel⟩
def k1081 : PLift (ok 17711106 = false) := ⟨by decide +kernel⟩
def k1082 : PLift (ok 17727490 = false) := ⟨by decide +kernel⟩
def k1083 : PLift (ok 17743874 = false) := ⟨by decide +kernel⟩
def k1084 : PLift (ok 17760258 = false) := ⟨by decide +kernel⟩
def k1085 : PLift (ok 17776642 = false) := ⟨by decide +kernel⟩
def k1086 : PLift (ok 17793026 = false) := ⟨by decide +kernel⟩
def k1087 : PLift (ok 17809410 = false) := ⟨by decide +kernel⟩
def k1088 : PLift (ok 17825794 = false) := ⟨by decide +kernel⟩
def k1089 : PLift (ok 17842178 = false) := ⟨by decide +kernel⟩
def k1090 : PLift (ok 17858562 = false) := ⟨by decide +kernel⟩
def k1091 : PLift (ok 17874946 = false) := ⟨by decide +kernel⟩
def k1092 : PLift (ok 17891330 = false) := ⟨by decide +kernel⟩
def k1093 : PLift (ok 17907714 = false) := ⟨by decide +kernel⟩
def k1094 : PLift (ok 17924098 = false) := ⟨by decide +kernel⟩
def k1095 : PLift (ok 17940482 = false) := ⟨by decide +kernel⟩
def k1096 : PLift (ok 17956866 = false) := ⟨by decide +kernel⟩
def k1097 : PLift (ok 17973250 = false) := ⟨by decide +kernel⟩
def k1098 : PLift (ok 17989634 = false) := ⟨by decide +kernel⟩
def k1099 : PLift (ok 18006018 = false) := ⟨by decide +kernel⟩
def k1100 : PLift (ok 18022402 = false) := ⟨by decide +kernel⟩
def k1101 : PLift (ok 18038786 = false) := ⟨by decide +kernel⟩
def k1102 : PLift (ok 18055170 = false) := ⟨by decide +kernel⟩
def k1103 : PLift (ok 18071554 = false) := ⟨by decide +kernel⟩
def k1104 : PLift (ok 18087938 = false) := ⟨by decide +kernel⟩
def k1105 : PLift (ok 18104322 = false) := ⟨by decide +kernel⟩
def k1106 : PLift (ok 18120706 = false) := ⟨by decide +kernel⟩
def k1107 : PLift (ok 18137090 = false) := ⟨by decide +kernel⟩
def k1108 : PLift (ok 18153474 = false) := ⟨by decide +kernel⟩
def k1109 : PLift (ok 18169858 = false) := ⟨by decide +kernel⟩
def k1110 : PLift (ok 18186242 = false) := ⟨by decide +kernel⟩
def k1111 : PLift (ok 18202626 = false) := ⟨by decide +kernel⟩
def k1112 : PLift (ok 18219010 = false) := ⟨by decide +kernel⟩
def k1113 : PLift (ok 18235394 = false) := ⟨by decide +kernel⟩
def k1114 : PLift (ok 18251778 = false) := ⟨by decide +kernel⟩
def k1115 : PLift (ok 18268162 = false) := ⟨by decide +kernel⟩
def k1116 : PLift (ok 18284546 = false) := ⟨by decide +kernel⟩
def k1117 : PLift (ok 18300930 = false) := ⟨by decide +kernel⟩
def k1118 : PLift (ok 18317314 = false) := ⟨by decide +kernel⟩
def k1119 : PLift (ok 18333698 = false) := ⟨by decide +kernel⟩
def k1120 : PLift (ok 18350082 = false) := ⟨by decide +kernel⟩
def k1121 : PLift (ok 18366466 = false) := ⟨by decide +kernel⟩
def k1122 : PLift (ok 18382850 = false) := ⟨by decide +kernel⟩
def k1123 : PLift (ok 18399234 = false) := ⟨by decide +kernel⟩
def k1124 : PLift (ok 18415618 = false) := ⟨by decide +kernel⟩
def k1125 : PLift (ok 18432002 = false) := ⟨by decide +kernel⟩
def k1126 : PLift (ok 18448386 = false) := ⟨by decide +kernel⟩
def k1127 : PLift (ok 18464770 = false) := ⟨by decide +kernel⟩
def k1128 : PLift (ok 18481154 = false) := ⟨by decide +kernel⟩
def k1129 : PLift (ok 18497538 = false) := ⟨by decide +kernel⟩
def k1130 : PLift (ok 18513922 = false) := ⟨by decide +kernel⟩
def k1131 : PLift (ok 18530306 = false) := ⟨by decide +kernel⟩
def k1132 : PLift (ok 18546690 = false) := ⟨by decide +kernel⟩
def k1133 : PLift (ok 18563074 = false) := ⟨by decide +kernel⟩
def k1134 : PLift (ok 18579458 = false) := ⟨by decide +kernel⟩
def k1135 : PLift (ok 18595842 = false) := ⟨by decide +kernel⟩
def k1136 : PLift (ok 18612226 = false) := ⟨by decide +kernel⟩
def k1137 : PLift (ok 18628610 = false) := ⟨by decide +kernel⟩
def k1138 : PLift (ok 18644994 = false) := ⟨by decide +kernel⟩
def k1139 : PLift (ok 18661378 = false) := ⟨by decide +kernel⟩
def k1140 : PLift (ok 18677762 = false) := ⟨by decide +kernel⟩
def k1141 : PLift (ok 18694146 = false) := ⟨by decide +kernel⟩
def k1142 : PLift (ok 18710530 = false) := ⟨by decide +kernel⟩
def k1143 : PLift (ok 18726914 = false) := ⟨by decide +kernel⟩
def k1144 : PLift (ok 18743298 = false) := ⟨by decide +kernel⟩
def k1145 : PLift (ok 18759682 = false) := ⟨by decide +kernel⟩
def k1146 : PLift (ok 18776066 = false) := ⟨by decide +kernel⟩
def k1147 : PLift (ok 18792450 = false) := ⟨by decide +kernel⟩
def k1148 : PLift (ok 18808834 = false) := ⟨by decide +kernel⟩
def k1149 : PLift (ok 18825218 = false) := ⟨by decide +kernel⟩
def k1150 : PLift (ok 18841602 = false) := ⟨by decide +kernel⟩
def k1151 : PLift (ok 18857986 = false) := ⟨by decide +kernel⟩
def k1152 : PLift (ok 18874370 = false) := ⟨by decide +kernel⟩
def k1153 : PLift (ok 18890754 = false) := ⟨by decide +kernel⟩
def k1154 : PLift (ok 18907138 = false) := ⟨by decide +kernel⟩
def k1155 : PLift (ok 18923522 = false) := ⟨by decide +kernel⟩
def k1156 : PLift (ok 18939906 = false) := ⟨by decide +kernel⟩
def k1157 : PLift (ok 18956290 = false) := ⟨by decide +kernel⟩
def k1158 : PLift (ok 18972674 = false) := ⟨by decide +kernel⟩
def k1159 : PLift (ok 18989058 = false) := ⟨by decide +kernel⟩
def k1160 : PLift (ok 19005442 = false) := ⟨by decide +kernel⟩
def k1161 : PLift (ok 19021826 = false) := ⟨by decide +kernel⟩
def k1162 : PLift (ok 19038210 = false) := ⟨by decide +kernel⟩
def k1163 : PLift (ok 19054594 = false) := ⟨by decide +kernel⟩
def k1164 : PLift (ok 19070978 = false) := ⟨by decide +kernel⟩
def k1165 : PLift (ok 19087362 = false) := ⟨by decide +kernel⟩
def k1166 : PLift (ok 19103746 = false) := ⟨by decide +kernel⟩
def k1167 : PLift (ok 19120130 = false) := ⟨by decide +kernel⟩
def k1168 : PLift (ok 19136514 = false) := ⟨by decide +kernel⟩
def k1169 : PLift (ok 19152898 = false) := ⟨by decide +kernel⟩
def k1170 : PLift (ok 19169282 = false) := ⟨by decide +kernel⟩
def k1171 : PLift (ok 19185666 = false) := ⟨by decide +kernel⟩
def k1172 : PLift (ok 19202050 = false) := ⟨by decide +kernel⟩
def k1173 : PLift (ok 19218434 = false) := ⟨by decide +kernel⟩
def k1174 : PLift (ok 19234818 = false) := ⟨by decide +kernel⟩
def k1175 : PLift (ok 19251202 = false) := ⟨by decide +kernel⟩
def k1176 : PLift (ok 19267586 = false) := ⟨by decide +kernel⟩
def k1177 : PLift (ok 19283970 = false) := ⟨by decide +kernel⟩
def k1178 : PLift (ok 19300354 = false) := ⟨by decide +kernel⟩
def k1179 : PLift (ok 19316738 = false) := ⟨by decide +kernel⟩
def k1180 : PLift (ok 19333122 = false) := ⟨by decide +kernel⟩
def k1181 : PLift (ok 19349506 = false) := ⟨by decide +kernel⟩
def k1182 : PLift (ok 19365890 = false) := ⟨by decide +kernel⟩
def k1183 : PLift (ok 19382274 = false) := ⟨by decide +kernel⟩
def k1184 : PLift (ok 19398658 = false) := ⟨by decide +kernel⟩
def k1185 : PLift (ok 19415042 = false) := ⟨by decide +kernel⟩
def k1186 : PLift (ok 19431426 = false) := ⟨by decide +kernel⟩
def k1187 : PLift (ok 19447810 = false) := ⟨by decide +kernel⟩
def k1188 : PLift (ok 19464194 = false) := ⟨by decide +kernel⟩
def k1189 : PLift (ok 19480578 = false) := ⟨by decide +kernel⟩
def k1190 : PLift (ok 19496962 = false) := ⟨by decide +kernel⟩
def k1191 : PLift (ok 19513346 = false) := ⟨by decide +kernel⟩
def k1192 : PLift (ok 19529730 = false) := ⟨by decide +kernel⟩
def k1193 : PLift (ok 19546114 = false) := ⟨by decide +kernel⟩
def k1194 : PLift (ok 19562498 = false) := ⟨by decide +kernel⟩
def k1195 : PLift (ok 19578882 = false) := ⟨by decide +kernel⟩
def k1196 : PLift (ok 19595266 = false) := ⟨by decide +kernel⟩
def k1197 : PLift (ok 19611650 = false) := ⟨by decide +kernel⟩
def k1198 : PLift (ok 19628034 = false) := ⟨by decide +kernel⟩
def k1199 : PLift (ok 19644418 = false) := ⟨by decide +kernel⟩
def k1200 : PLift (ok 19660802 = false) := ⟨by decide +kernel⟩
def k1201 : PLift (ok 19677186 = false) := ⟨by decide +kernel⟩
def k1202 : PLift (ok 19693570 = false) := ⟨by decide +kernel⟩
def k1203 : PLift (ok 19709954 = false) := ⟨by decide +kernel⟩
def k1204 : PLift (ok 19726338 = false) := ⟨by decide +kernel⟩
def k1205 : PLift (ok 19742722 = false) := ⟨by decide +kernel⟩
def k1206 : PLift (ok 19759106 = false) := ⟨by decide +kernel⟩
def k1207 : PLift (ok 19775490 = false) := ⟨by decide +kernel⟩
def k1208 : PLift (ok 19791874 = false) := ⟨by decide +kernel⟩
def k1209 : PLift (ok 19808258 = false) := ⟨by decide +kernel⟩
def k1210 : PLift (ok 19824642 = false) := ⟨by decide +kernel⟩
def k1211 : PLift (ok 19841026 = false) := ⟨by decide +kernel⟩
def k1212 : PLift (ok 19857410 = false) := ⟨by decide +kernel⟩
def k1213 : PLift (ok 19873794 = false) := ⟨by decide +kernel⟩
def k1214 : PLift (ok 19890178 = false) := ⟨by decide +kernel⟩
def k1215 : PLift (ok 19906562 = false) := ⟨by decide +kernel⟩
def k1216 : PLift (ok 19922946 = false) := ⟨by decide +kernel⟩
def k1217 : PLift (ok 19939330 = false) := ⟨by decide +kernel⟩
def k1218 : PLift (ok 19955714 = false) := ⟨by decide +kernel⟩
def k1219 : PLift (ok 19972098 = false) := ⟨by decide +kernel⟩
def k1220 : PLift (ok 19988482 = false) := ⟨by decide +kernel⟩
def k1221 : PLift (ok 20004866 = false) := ⟨by decide +kernel⟩
def k1222 : PLift (ok 20021250 = false) := ⟨by decide +kernel⟩
def k1223 : PLift (ok 20037634 = false) := ⟨by decide +kernel⟩
def k1224 : PLift (ok 20054018 = false) := ⟨by decide +kernel⟩
def k1225 : PLift (ok 20070402 = false) := ⟨by decide +kernel⟩
def k1226 : PLift (ok 20086786 = false) := ⟨by decide +kernel⟩
def k1227 : PLift (ok 20103170 = false) := ⟨by decide +kernel⟩
def k1228 : PLift (ok 20119554 = false) := ⟨by decide +kernel⟩
def k1229 : PLift (ok 20135938 = false) := ⟨by decide +kernel⟩
def k1230 : PLift (ok 20152322 = false) := ⟨by decide +kernel⟩
def k1231 : PLift (ok 20168706 = false) := ⟨by decide +kernel⟩
def k1232 : PLift (ok 20185090 = false) := ⟨by decide +kernel⟩
def k1233 : PLift (ok 20201474 = false) := ⟨by decide +kernel⟩
def k1234 : PLift (ok 20217858 = false) := ⟨by decide +kernel⟩
def k1235 : PLift (ok 20234242 = false) := ⟨by decide +kernel⟩
def k1236 : PLift (ok 20250626 = false) := ⟨by decide +kernel⟩
def k1237 : PLift (ok 20267010 = false) := ⟨by decide +kernel⟩
def k1238 : PLift (ok 20283394 = false) := ⟨by decide +kernel⟩
def k1239 : PLift (ok 20299778 = false) := ⟨by decide +kernel⟩
def k1240 : PLift (ok 20316162 = false) := ⟨by decide +kernel⟩
def k1241 : PLift (ok 20332546 = false) := ⟨by decide +kernel⟩
def k1242 : PLift (ok 20348930 = false) := ⟨by decide +kernel⟩
def k1243 : PLift (ok 20365314 = false) := ⟨by decide +kernel⟩
def k1244 : PLift (ok 20381698 = false) := ⟨by decide +kernel⟩
def k1245 : PLift (ok 20398082 = false) := ⟨by decide +kernel⟩
def k1246 : PLift (ok 20414466 = false) := ⟨by decide +kernel⟩
def k1247 : PLift (ok 20430850 = false) := ⟨by decide +kernel⟩
def k1248 : PLift (ok 20447234 = false) := ⟨by decide +kernel⟩
def k1249 : PLift (ok 20463618 = false) := ⟨by decide +kernel⟩
def k1250 : PLift (ok 20480002 = false) := ⟨by decide +kernel⟩
def k1251 : PLift (ok 20496386 = false) := ⟨by decide +kernel⟩
def k1252 : PLift (ok 20512770 = false) := ⟨by decide +kernel⟩
def k1253 : PLift (ok 20529154 = false) := ⟨by decide +kernel⟩
def k1254 : PLift (ok 20545538 = false) := ⟨by decide +kernel⟩
def k1255 : PLift (ok 20561922 = false) := ⟨by decide +kernel⟩
def k1256 : PLift (ok 20578306 = false) := ⟨by decide +kernel⟩
def k1257 : PLift (ok 20594690 = false) := ⟨by decide +kernel⟩
def k1258 : PLift (ok 20611074 = false) := ⟨by decide +kernel⟩
def k1259 : PLift (ok 20627458 = false) := ⟨by decide +kernel⟩
def k1260 : PLift (ok 20643842 = false) := ⟨by decide +kernel⟩
def k1261 : PLift (ok 20660226 = false) := ⟨by decide +kernel⟩
def k1262 : PLift (ok 20676610 = false) := ⟨by decide +kernel⟩
def k1263 : PLift (ok 20692994 = false) := ⟨by decide +kernel⟩
def k1264 : PLift (ok 20709378 = false) := ⟨by decide +kernel⟩
def k1265 : PLift (ok 20725762 = false) := ⟨by decide +kernel⟩
def k1266 : PLift (ok 20742146 = false) := ⟨by decide +kernel⟩
def k1267 : PLift (ok 20758530 = false) := ⟨by decide +kernel⟩
def k1268 : PLift (ok 20774914 = false) := ⟨by decide +kernel⟩
def k1269 : PLift (ok 20791298 = false) := ⟨by decide +kernel⟩
def k1270 : PLift (ok 20807682 = false) := ⟨by decide +kernel⟩
def k1271 : PLift (ok 20824066 = false) := ⟨by decide +kernel⟩
def k1272 : PLift (ok 20840450 = false) := ⟨by decide +kernel⟩
def k1273 : PLift (ok 20856834 = false) := ⟨by decide +kernel⟩
def k1274 : PLift (ok 20873218 = false) := ⟨by decide +kernel⟩
def k1275 : PLift (ok 20889602 = false) := ⟨by decide +kernel⟩
def k1276 : PLift (ok 20905986 = false) := ⟨by decide +kernel⟩
def k1277 : PLift (ok 20922370 = false) := ⟨by decide +kernel⟩
def k1278 : PLift (ok 20938754 = false) := ⟨by decide +kernel⟩
def k1279 : PLift (ok 20955138 = false) := ⟨by decide +kernel⟩
def k1280 : PLift (ok 20971522 = false) := ⟨by decide +kernel⟩
def k1281 : PLift (ok 20987906 = false) := ⟨by decide +kernel⟩
def k1282 : PLift (ok 21004290 = false) := ⟨by decide +kernel⟩
def k1283 : PLift (ok 21020674 = false) := ⟨by decide +kernel⟩
def k1284 : PLift (ok 21037058 = false) := ⟨by decide +kernel⟩
def k1285 : PLift (ok 21053442 = false) := ⟨by decide +kernel⟩
def k1286 : PLift (ok 21069826 = false) := ⟨by decide +kernel⟩
def k1287 : PLift (ok 21086210 = false) := ⟨by decide +kernel⟩
def k1288 : PLift (ok 21102594 = false) := ⟨by decide +kernel⟩
def k1289 : PLift (ok 21118978 = false) := ⟨by decide +kernel⟩
def k1290 : PLift (ok 21135362 = false) := ⟨by decide +kernel⟩
def k1291 : PLift (ok 21151746 = false) := ⟨by decide +kernel⟩
def k1292 : PLift (ok 21168130 = false) := ⟨by decide +kernel⟩
def k1293 : PLift (ok 21184514 = false) := ⟨by decide +kernel⟩
def k1294 : PLift (ok 21200898 = false) := ⟨by decide +kernel⟩
def k1295 : PLift (ok 21217282 = false) := ⟨by decide +kernel⟩
def k1296 : PLift (ok 21233666 = false) := ⟨by decide +kernel⟩
def k1297 : PLift (ok 21250050 = false) := ⟨by decide +kernel⟩
def k1298 : PLift (ok 21266434 = false) := ⟨by decide +kernel⟩
def k1299 : PLift (ok 21282818 = false) := ⟨by decide +kernel⟩
def k1300 : PLift (ok 21299202 = false) := ⟨by decide +kernel⟩
def k1301 : PLift (ok 21315586 = false) := ⟨by decide +kernel⟩
def k1302 : PLift (ok 21331970 = false) := ⟨by decide +kernel⟩
def k1303 : PLift (ok 21348354 = false) := ⟨by decide +kernel⟩
def k1304 : PLift (ok 21364738 = false) := ⟨by decide +kernel⟩
def k1305 : PLift (ok 21381122 = false) := ⟨by decide +kernel⟩
def k1306 : PLift (ok 21397506 = false) := ⟨by decide +kernel⟩
def k1307 : PLift (ok 21413890 = false) := ⟨by decide +kernel⟩
def k1308 : PLift (ok 21430274 = false) := ⟨by decide +kernel⟩
def k1309 : PLift (ok 21446658 = false) := ⟨by decide +kernel⟩
def k1310 : PLift (ok 21463042 = false) := ⟨by decide +kernel⟩
def k1311 : PLift (ok 21479426 = false) := ⟨by decide +kernel⟩
def k1312 : PLift (ok 21495810 = false) := ⟨by decide +kernel⟩
def k1313 : PLift (ok 21512194 = false) := ⟨by decide +kernel⟩
def k1314 : PLift (ok 21528578 = false) := ⟨by decide +kernel⟩
def k1315 : PLift (ok 21544962 = false) := ⟨by decide +kernel⟩
def k1316 : PLift (ok 21561346 = false) := ⟨by decide +kernel⟩
def k1317 : PLift (ok 21577730 = false) := ⟨by decide +kernel⟩
def k1318 : PLift (ok 21594114 = false) := ⟨by decide +kernel⟩
def k1319 : PLift (ok 21610498 = false) := ⟨by decide +kernel⟩
def k1320 : PLift (ok 21626882 = false) := ⟨by decide +kernel⟩
def k1321 : PLift (ok 21643266 = false) := ⟨by decide +kernel⟩
def k1322 : PLift (ok 21659650 = false) := ⟨by decide +kernel⟩
def k1323 : PLift (ok 21676034 = false) := ⟨by decide +kernel⟩
def k1324 : PLift (ok 21692418 = false) := ⟨by decide +kernel⟩
def k1325 : PLift (ok 21708802 = false) := ⟨by decide +kernel⟩
def k1326 : PLift (ok 21725186 = false) := ⟨by decide +kernel⟩
def k1327 : PLift (ok 21741570 = false) := ⟨by decide +kernel⟩
def k1328 : PLift (ok 21757954 = false) := ⟨by decide +kernel⟩
def k1329 : PLift (ok 21774338 = false) := ⟨by decide +kernel⟩
def k1330 : PLift (ok 21790722 = false) := ⟨by decide +kernel⟩
def k1331 : PLift (ok 21807106 = false) := ⟨by decide +kernel⟩
def k1332 : PLift (ok 21823490 = false) := ⟨by decide +kernel⟩
def k1333 : PLift (ok 21839874 = false) := ⟨by decide +kernel⟩
def k1334 : PLift (ok 21856258 = false) := ⟨by decide +kernel⟩
def k1335 : PLift (ok 21872642 = false) := ⟨by decide +kernel⟩
def k1336 : PLift (ok 21889026 = false) := ⟨by decide +kernel⟩
def k1337 : PLift (ok 21905410 = false) := ⟨by decide +kernel⟩
def k1338 : PLift (ok 21921794 = false) := ⟨by decide +kernel⟩
def k1339 : PLift (ok 21938178 = false) := ⟨by decide +kernel⟩
def k1340 : PLift (ok 21954562 = false) := ⟨by decide +kernel⟩
def k1341 : PLift (ok 21970946 = false) := ⟨by decide +kernel⟩
def k1342 : PLift (ok 21987330 = false) := ⟨by decide +kernel⟩
def k1343 : PLift (ok 22003714 = false) := ⟨by decide +kernel⟩
def k1344 : PLift (ok 22020098 = false) := ⟨by decide +kernel⟩
def k1345 : PLift (ok 22036482 = false) := ⟨by decide +kernel⟩
def k1346 : PLift (ok 22052866 = false) := ⟨by decide +kernel⟩
def k1347 : PLift (ok 22069250 = false) := ⟨by decide +kernel⟩
def k1348 : PLift (ok 22085634 = false) := ⟨by decide +kernel⟩
def k1349 : PLift (ok 22102018 = false) := ⟨by decide +kernel⟩
def k1350 : PLift (ok 22118402 = false) := ⟨by decide +kernel⟩
def k1351 : PLift (ok 22134786 = false) := ⟨by decide +kernel⟩
def k1352 : PLift (ok 22151170 = false) := ⟨by decide +kernel⟩
def k1353 : PLift (ok 22167554 = false) := ⟨by decide +kernel⟩
def k1354 : PLift (ok 22183938 = false) := ⟨by decide +kernel⟩
def k1355 : PLift (ok 22200322 = false) := ⟨by decide +kernel⟩
def k1356 : PLift (ok 22216706 = false) := ⟨by decide +kernel⟩
def k1357 : PLift (ok 22233090 = false) := ⟨by decide +kernel⟩
def k1358 : PLift (ok 22249474 = false) := ⟨by decide +kernel⟩
def k1359 : PLift (ok 22265858 = false) := ⟨by decide +kernel⟩
def k1360 : PLift (ok 22282242 = false) := ⟨by decide +kernel⟩
def k1361 : PLift (ok 22298626 = false) := ⟨by decide +kernel⟩
def k1362 : PLift (ok 22315010 = false) := ⟨by decide +kernel⟩
def k1363 : PLift (ok 22331394 = false) := ⟨by decide +kernel⟩
def k1364 : PLift (ok 22347778 = false) := ⟨by decide +kernel⟩
def k1365 : PLift (ok 22364162 = false) := ⟨by decide +kernel⟩
def k1366 : PLift (ok 22380546 = false) := ⟨by decide +kernel⟩
def k1367 : PLift (ok 22396930 = false) := ⟨by decide +kernel⟩
def k1368 : PLift (ok 22413314 = false) := ⟨by decide +kernel⟩
def k1369 : PLift (ok 22429698 = false) := ⟨by decide +kernel⟩
def k1370 : PLift (ok 22446082 = false) := ⟨by decide +kernel⟩
def k1371 : PLift (ok 22462466 = false) := ⟨by decide +kernel⟩
def k1372 : PLift (ok 22478850 = false) := ⟨by decide +kernel⟩
def k1373 : PLift (ok 22495234 = false) := ⟨by decide +kernel⟩
def k1374 : PLift (ok 22511618 = false) := ⟨by decide +kernel⟩
def k1375 : PLift (ok 22528002 = false) := ⟨by decide +kernel⟩
def k1376 : PLift (ok 22544386 = false) := ⟨by decide +kernel⟩
def k1377 : PLift (ok 22560770 = false) := ⟨by decide +kernel⟩
def k1378 : PLift (ok 22577154 = false) := ⟨by decide +kernel⟩
def k1379 : PLift (ok 22593538 = false) := ⟨by decide +kernel⟩
def k1380 : PLift (ok 22609922 = false) := ⟨by decide +kernel⟩
def k1381 : PLift (ok 22626306 = false) := ⟨by decide +kernel⟩
def k1382 : PLift (ok 22642690 = false) := ⟨by decide +kernel⟩
def k1383 : PLift (ok 22659074 = false) := ⟨by decide +kernel⟩
def k1384 : PLift (ok 22675458 = false) := ⟨by decide +kernel⟩
def k1385 : PLift (ok 22691842 = false) := ⟨by decide +kernel⟩
def k1386 : PLift (ok 22708226 = false) := ⟨by decide +kernel⟩
def k1387 : PLift (ok 22724610 = false) := ⟨by decide +kernel⟩
def k1388 : PLift (ok 22740994 = false) := ⟨by decide +kernel⟩
def k1389 : PLift (ok 22757378 = false) := ⟨by decide +kernel⟩
def k1390 : PLift (ok 22773762 = false) := ⟨by decide +kernel⟩
def k1391 : PLift (ok 22790146 = false) := ⟨by decide +kernel⟩
def k1392 : PLift (ok 22806530 = false) := ⟨by decide +kernel⟩
def k1393 : PLift (ok 22822914 = false) := ⟨by decide +kernel⟩
def k1394 : PLift (ok 22839298 = false) := ⟨by decide +kernel⟩
def k1395 : PLift (ok 22855682 = false) := ⟨by decide +kernel⟩
def k1396 : PLift (ok 22872066 = false) := ⟨by decide +kernel⟩
def k1397 : PLift (ok 22888450 = false) := ⟨by decide +kernel⟩
def k1398 : PLift (ok 22904834 = false) := ⟨by decide +kernel⟩
def k1399 : PLift (ok 22921218 = false) := ⟨by decide +kernel⟩
def k1400 : PLift (ok 22937602 = false) := ⟨by decide +kernel⟩
def k1401 : PLift (ok 22953986 = false) := ⟨by decide +kernel⟩
def k1402 : PLift (ok 22970370 = false) := ⟨by decide +kernel⟩
def k1403 : PLift (ok 22986754 = false) := ⟨by decide +kernel⟩
def k1404 : PLift (ok 23003138 = false) := ⟨by decide +kernel⟩
def k1405 : PLift (ok 23019522 = false) := ⟨by decide +kernel⟩
def k1406 : PLift (ok 23035906 = false) := ⟨by decide +kernel⟩
def k1407 : PLift (ok 23052290 = false) := ⟨by decide +kernel⟩
def k1408 : PLift (ok 23068674 = false) := ⟨by decide +kernel⟩
def k1409 : PLift (ok 23085058 = false) := ⟨by decide +kernel⟩
def k1410 : PLift (ok 23101442 = false) := ⟨by decide +kernel⟩
def k1411 : PLift (ok 23117826 = false) := ⟨by decide +kernel⟩
def k1412 : PLift (ok 23134210 = false) := ⟨by decide +kernel⟩
def k1413 : PLift (ok 23150594 = false) := ⟨by decide +kernel⟩
def k1414 : PLift (ok 23166978 = false) := ⟨by decide +kernel⟩
def k1415 : PLift (ok 23183362 = false) := ⟨by decide +kernel⟩
def k1416 : PLift (ok 23199746 = false) := ⟨by decide +kernel⟩
def k1417 : PLift (ok 23216130 = false) := ⟨by decide +kernel⟩
def k1418 : PLift (ok 23232514 = false) := ⟨by decide +kernel⟩
def k1419 : PLift (ok 23248898 = false) := ⟨by decide +kernel⟩
def k1420 : PLift (ok 23265282 = false) := ⟨by decide +kernel⟩
def k1421 : PLift (ok 23281666 = false) := ⟨by decide +kernel⟩
def k1422 : PLift (ok 23298050 = false) := ⟨by decide +kernel⟩
def k1423 : PLift (ok 23314434 = false) := ⟨by decide +kernel⟩
def k1424 : PLift (ok 23330818 = false) := ⟨by decide +kernel⟩
def k1425 : PLift (ok 23347202 = false) := ⟨by decide +kernel⟩
def k1426 : PLift (ok 23363586 = false) := ⟨by decide +kernel⟩
def k1427 : PLift (ok 23379970 = false) := ⟨by decide +kernel⟩
def k1428 : PLift (ok 23396354 = false) := ⟨by decide +kernel⟩
def k1429 : PLift (ok 23412738 = false) := ⟨by decide +kernel⟩
def k1430 : PLift (ok 23429122 = false) := ⟨by decide +kernel⟩
def k1431 : PLift (ok 23445506 = false) := ⟨by decide +kernel⟩
def k1432 : PLift (ok 23461890 = false) := ⟨by decide +kernel⟩
def k1433 : PLift (ok 23478274 = false) := ⟨by decide +kernel⟩
def k1434 : PLift (ok 23494658 = false) := ⟨by decide +kernel⟩
def k1435 : PLift (ok 23511042 = false) := ⟨by decide +kernel⟩
def k1436 : PLift (ok 23527426 = false) := ⟨by decide +kernel⟩
def k1437 : PLift (ok 23543810 = false) := ⟨by decide +kernel⟩
def k1438 : PLift (ok 23560194 = false) := ⟨by decide +kernel⟩
def k1439 : PLift (ok 23576578 = false) := ⟨by decide +kernel⟩
def k1440 : PLift (ok 23592962 = false) := ⟨by decide +kernel⟩
def k1441 : PLift (ok 23609346 = false) := ⟨by decide +kernel⟩
def k1442 : PLift (ok 23625730 = false) := ⟨by decide +kernel⟩
def k1443 : PLift (ok 23642114 = false) := ⟨by decide +kernel⟩
def k1444 : PLift (ok 23658498 = false) := ⟨by decide +kernel⟩
def k1445 : PLift (ok 23674882 = false) := ⟨by decide +kernel⟩
def k1446 : PLift (ok 23691266 = false) := ⟨by decide +kernel⟩
def k1447 : PLift (ok 23707650 = false) := ⟨by decide +kernel⟩
def k1448 : PLift (ok 23724034 = false) := ⟨by decide +kernel⟩
def k1449 : PLift (ok 23740418 = false) := ⟨by decide +kernel⟩
def k1450 : PLift (ok 23756802 = false) := ⟨by decide +kernel⟩
def k1451 : PLift (ok 23773186 = false) := ⟨by decide +kernel⟩
def k1452 : PLift (ok 23789570 = false) := ⟨by decide +kernel⟩
def k1453 : PLift (ok 23805954 = false) := ⟨by decide +kernel⟩
def k1454 : PLift (ok 23822338 = false) := ⟨by decide +kernel⟩
def k1455 : PLift (ok 23838722 = false) := ⟨by decide +kernel⟩
def k1456 : PLift (ok 23855106 = false) := ⟨by decide +kernel⟩
def k1457 : PLift (ok 23871490 = false) := ⟨by decide +kernel⟩
def k1458 : PLift (ok 23887874 = false) := ⟨by decide +kernel⟩
def k1459 : PLift (ok 23904258 = false) := ⟨by decide +kernel⟩
def k1460 : PLift (ok 23920642 = false) := ⟨by decide +kernel⟩
def k1461 : PLift (ok 23937026 = false) := ⟨by decide +kernel⟩
def k1462 : PLift (ok 23953410 = false) := ⟨by decide +kernel⟩
def k1463 : PLift (ok 23969794 = false) := ⟨by decide +kernel⟩
def k1464 : PLift (ok 23986178 = false) := ⟨by decide +kernel⟩
def k1465 : PLift (ok 24002562 = false) := ⟨by decide +kernel⟩
def k1466 : PLift (ok 24018946 = false) := ⟨by decide +kernel⟩
def k1467 : PLift (ok 24035330 = false) := ⟨by decide +kernel⟩
def k1468 : PLift (ok 24051714 = false) := ⟨by decide +kernel⟩
def k1469 : PLift (ok 24068098 = false) := ⟨by decide +kernel⟩
def k1470 : PLift (ok 24084482 = false) := ⟨by decide +kernel⟩
def k1471 : PLift (ok 24100866 = false) := ⟨by decide +kernel⟩
def k1472 : PLift (ok 24117250 = false) := ⟨by decide +kernel⟩
def k1473 : PLift (ok 24133634 = false) := ⟨by decide +kernel⟩
def k1474 : PLift (ok 24150018 = false) := ⟨by decide +kernel⟩
def k1475 : PLift (ok 24166402 = false) := ⟨by decide +kernel⟩
def k1476 : PLift (ok 24182786 = false) := ⟨by decide +kernel⟩
def k1477 : PLift (ok 24199170 = false) := ⟨by decide +kernel⟩
def k1478 : PLift (ok 24215554 = false) := ⟨by decide +kernel⟩
def k1479 : PLift (ok 24231938 = false) := ⟨by decide +kernel⟩
def k1480 : PLift (ok 24248322 = false) := ⟨by decide +kernel⟩
def k1481 : PLift (ok 24264706 = false) := ⟨by decide +kernel⟩
def k1482 : PLift (ok 24281090 = false) := ⟨by decide +kernel⟩
def k1483 : PLift (ok 24297474 = false) := ⟨by decide +kernel⟩
def k1484 : PLift (ok 24313858 = false) := ⟨by decide +kernel⟩
def k1485 : PLift (ok 24330242 = false) := ⟨by decide +kernel⟩
def k1486 : PLift (ok 24346626 = false) := ⟨by decide +kernel⟩
def k1487 : PLift (ok 24363010 = false) := ⟨by decide +kernel⟩
def k1488 : PLift (ok 24379394 = false) := ⟨by decide +kernel⟩
def k1489 : PLift (ok 24395778 = false) := ⟨by decide +kernel⟩
def k1490 : PLift (ok 24412162 = false) := ⟨by decide +kernel⟩
def k1491 : PLift (ok 24428546 = false) := ⟨by decide +kernel⟩
def k1492 : PLift (ok 24444930 = false) := ⟨by decide +kernel⟩
def k1493 : PLift (ok 24461314 = false) := ⟨by decide +kernel⟩
def k1494 : PLift (ok 24477698 = false) := ⟨by decide +kernel⟩
def k1495 : PLift (ok 24494082 = false) := ⟨by decide +kernel⟩
def k1496 : PLift (ok 24510466 = false) := ⟨by decide +kernel⟩
def k1497 : PLift (ok 24526850 = false) := ⟨by decide +kernel⟩
def k1498 : PLift (ok 24543234 = false) := ⟨by decide +kernel⟩
def k1499 : PLift (ok 24559618 = false) := ⟨by decide +kernel⟩
def k1500 : PLift (ok 24576002 = false) := ⟨by decide +kernel⟩
def k1501 : PLift (ok 24592386 = false) := ⟨by decide +kernel⟩
def k1502 : PLift (ok 24608770 = false) := ⟨by decide +kernel⟩
def k1503 : PLift (ok 24625154 = false) := ⟨by decide +kernel⟩
def k1504 : PLift (ok 24641538 = false) := ⟨by decide +kernel⟩
def k1505 : PLift (ok 24657922 = false) := ⟨by decide +kernel⟩
def k1506 : PLift (ok 24674306 = false) := ⟨by decide +kernel⟩
def k1507 : PLift (ok 24690690 = false) := ⟨by decide +kernel⟩
def k1508 : PLift (ok 24707074 = false) := ⟨by decide +kernel⟩
def k1509 : PLift (ok 24723458 = false) := ⟨by decide +kernel⟩
def k1510 : PLift (ok 24739842 = false) := ⟨by decide +kernel⟩
def k1511 : PLift (ok 24756226 = false) := ⟨by decide +kernel⟩
def k1512 : PLift (ok 24772610 = false) := ⟨by decide +kernel⟩
def k1513 : PLift (ok 24788994 = false) := ⟨by decide +kernel⟩
def k1514 : PLift (ok 24805378 = false) := ⟨by decide +kernel⟩
def k1515 : PLift (ok 24821762 = false) := ⟨by decide +kernel⟩
def k1516 : PLift (ok 24838146 = false) := ⟨by decide +kernel⟩
def k1517 : PLift (ok 24854530 = false) := ⟨by decide +kernel⟩
def k1518 : PLift (ok 24870914 = false) := ⟨by decide +kernel⟩
def k1519 : PLift (ok 24887298 = false) := ⟨by decide +kernel⟩
def k1520 : PLift (ok 24903682 = false) := ⟨by decide +kernel⟩
def k1521 : PLift (ok 24920066 = false) := ⟨by decide +kernel⟩
def k1522 : PLift (ok 24936450 = false) := ⟨by decide +kernel⟩
def k1523 : PLift (ok 24952834 = false) := ⟨by decide +kernel⟩
def k1524 : PLift (ok 24969218 = false) := ⟨by decide +kernel⟩
def k1525 : PLift (ok 24985602 = false) := ⟨by decide +kernel⟩
def k1526 : PLift (ok 25001986 = false) := ⟨by decide +kernel⟩
def k1527 : PLift (ok 25018370 = false) := ⟨by decide +kernel⟩
def k1528 : PLift (ok 25034754 = false) := ⟨by decide +kernel⟩
def k1529 : PLift (ok 25051138 = false) := ⟨by decide +kernel⟩
def k1530 : PLift (ok 25067522 = false) := ⟨by decide +kernel⟩
def k1531 : PLift (ok 25083906 = false) := ⟨by decide +kernel⟩
def k1532 : PLift (ok 25100290 = false) := ⟨by decide +kernel⟩
def k1533 : PLift (ok 25116674 = false) := ⟨by decide +kernel⟩
def k1534 : PLift (ok 25133058 = false) := ⟨by decide +kernel⟩
def k1535 : PLift (ok 25149442 = false) := ⟨by decide +kernel⟩
def k1536 : PLift (ok 25165826 = false) := ⟨by decide +kernel⟩
def k1537 : PLift (ok 25182210 = false) := ⟨by decide +kernel⟩
def k1538 : PLift (ok 25198594 = false) := ⟨by decide +kernel⟩
def k1539 : PLift (ok 25214978 = false) := ⟨by decide +kernel⟩
def k1540 : PLift (ok 25231362 = false) := ⟨by decide +kernel⟩
def k1541 : PLift (ok 25247746 = false) := ⟨by decide +kernel⟩
def k1542 : PLift (ok 25264130 = false) := ⟨by decide +kernel⟩
def k1543 : PLift (ok 25280514 = false) := ⟨by decide +kernel⟩
def k1544 : PLift (ok 25296898 = false) := ⟨by decide +kernel⟩
def k1545 : PLift (ok 25313282 = false) := ⟨by decide +kernel⟩
def k1546 : PLift (ok 25329666 = false) := ⟨by decide +kernel⟩
def k1547 : PLift (ok 25346050 = false) := ⟨by decide +kernel⟩
def k1548 : PLift (ok 25362434 = false) := ⟨by decide +kernel⟩
def k1549 : PLift (ok 25378818 = false) := ⟨by decide +kernel⟩
def k1550 : PLift (ok 25395202 = false) := ⟨by decide +kernel⟩
def k1551 : PLift (ok 25411586 = false) := ⟨by decide +kernel⟩
def k1552 : PLift (ok 25427970 = false) := ⟨by decide +kernel⟩
def k1553 : PLift (ok 25444354 = false) := ⟨by decide +kernel⟩
def k1554 : PLift (ok 25460738 = false) := ⟨by decide +kernel⟩
def k1555 : PLift (ok 25477122 = false) := ⟨by decide +kernel⟩
def k1556 : PLift (ok 25493506 = false) := ⟨by decide +kernel⟩
def k1557 : PLift (ok 25509890 = false) := ⟨by decide +kernel⟩
def k1558 : PLift (ok 25526274 = false) := ⟨by decide +kernel⟩
def k1559 : PLift (ok 25542658 = false) := ⟨by decide +kernel⟩
def k1560 : PLift (ok 25559042 = false) := ⟨by decide +kernel⟩
def k1561 : PLift (ok 25575426 = false) := ⟨by decide +kernel⟩
def k1562 : PLift (ok 25591810 = false) := ⟨by decide +kernel⟩
def k1563 : PLift (ok 25608194 = false) := ⟨by decide +kernel⟩
def k1564 : PLift (ok 25624578 = false) := ⟨by decide +kernel⟩
def k1565 : PLift (ok 25640962 = false) := ⟨by decide +kernel⟩
def k1566 : PLift (ok 25657346 = false) := ⟨by decide +kernel⟩
def k1567 : PLift (ok 25673730 = false) := ⟨by decide +kernel⟩
def k1568 : PLift (ok 25690114 = false) := ⟨by decide +kernel⟩
def k1569 : PLift (ok 25706498 = false) := ⟨by decide +kernel⟩
def k1570 : PLift (ok 25722882 = false) := ⟨by decide +kernel⟩
def k1571 : PLift (ok 25739266 = false) := ⟨by decide +kernel⟩
def k1572 : PLift (ok 25755650 = false) := ⟨by decide +kernel⟩
def k1573 : PLift (ok 25772034 = false) := ⟨by decide +kernel⟩
def k1574 : PLift (ok 25788418 = false) := ⟨by decide +kernel⟩
def k1575 : PLift (ok 25804802 = false) := ⟨by decide +kernel⟩
def k1576 : PLift (ok 25821186 = false) := ⟨by decide +kernel⟩
def k1577 : PLift (ok 25837570 = false) := ⟨by decide +kernel⟩
def k1578 : PLift (ok 25853954 = false) := ⟨by decide +kernel⟩
def k1579 : PLift (ok 25870338 = false) := ⟨by decide +kernel⟩
def k1580 : PLift (ok 25886722 = false) := ⟨by decide +kernel⟩
def k1581 : PLift (ok 25903106 = false) := ⟨by decide +kernel⟩
def k1582 : PLift (ok 25919490 = false) := ⟨by decide +kernel⟩
def k1583 : PLift (ok 25935874 = false) := ⟨by decide +kernel⟩
def k1584 : PLift (ok 25952258 = false) := ⟨by decide +kernel⟩
def k1585 : PLift (ok 25968642 = false) := ⟨by decide +kernel⟩
def k1586 : PLift (ok 25985026 = false) := ⟨by decide +kernel⟩
def k1587 : PLift (ok 26001410 = false) := ⟨by decide +kernel⟩
def k1588 : PLift (ok 26017794 = false) := ⟨by decide +kernel⟩
def k1589 : PLift (ok 26034178 = false) := ⟨by decide +kernel⟩
def k1590 : PLift (ok 26050562 = false) := ⟨by decide +kernel⟩
def k1591 : PLift (ok 26066946 = false) := ⟨by decide +kernel⟩
def k1592 : PLift (ok 26083330 = false) := ⟨by decide +kernel⟩
def k1593 : PLift (ok 26099714 = false) := ⟨by decide +kernel⟩
def k1594 : PLift (ok 26116098 = false) := ⟨by decide +kernel⟩
def k1595 : PLift (ok 26132482 = false) := ⟨by decide +kernel⟩
def k1596 : PLift (ok 26148866 = false) := ⟨by decide +kernel⟩
def k1597 : PLift (ok 26165250 = false) := ⟨by decide +kernel⟩
def k1598 : PLift (ok 26181634 = false) := ⟨by decide +kernel⟩
def k1599 : PLift (ok 26198018 = false) := ⟨by decide +kernel⟩
def k1600 : PLift (ok 26214402 = false) := ⟨by decide +kernel⟩
def k1601 : PLift (ok 26230786 = false) := ⟨by decide +kernel⟩
def k1602 : PLift (ok 26247170 = false) := ⟨by decide +kernel⟩
def k1603 : PLift (ok 26263554 = false) := ⟨by decide +kernel⟩
def k1604 : PLift (ok 26279938 = false) := ⟨by decide +kernel⟩
def k1605 : PLift (ok 26296322 = false) := ⟨by decide +kernel⟩
def k1606 : PLift (ok 26312706 = false) := ⟨by decide +kernel⟩
def k1607 : PLift (ok 26329090 = false) := ⟨by decide +kernel⟩
def k1608 : PLift (ok 26345474 = false) := ⟨by decide +kernel⟩
def k1609 : PLift (ok 26361858 = false) := ⟨by decide +kernel⟩
def k1610 : PLift (ok 26378242 = false) := ⟨by decide +kernel⟩
def k1611 : PLift (ok 26394626 = false) := ⟨by decide +kernel⟩
def k1612 : PLift (ok 26411010 = false) := ⟨by decide +kernel⟩
def k1613 : PLift (ok 26427394 = false) := ⟨by decide +kernel⟩
def k1614 : PLift (ok 26443778 = false) := ⟨by decide +kernel⟩
def k1615 : PLift (ok 26460162 = false) := ⟨by decide +kernel⟩
def k1616 : PLift (ok 26476546 = false) := ⟨by decide +kernel⟩
def k1617 : PLift (ok 26492930 = false) := ⟨by decide +kernel⟩
def k1618 : PLift (ok 26509314 = false) := ⟨by decide +kernel⟩
def k1619 : PLift (ok 26525698 = false) := ⟨by decide +kernel⟩
def k1620 : PLift (ok 26542082 = false) := ⟨by decide +kernel⟩
def k1621 : PLift (ok 26558466 = false) := ⟨by decide +kernel⟩
def k1622 : PLift (ok 26574850 = false) := ⟨by decide +kernel⟩
def k1623 : PLift (ok 26591234 = false) := ⟨by decide +kernel⟩
def k1624 : PLift (ok 26607618 = false) := ⟨by decide +kernel⟩
def k1625 : PLift (ok 26624002 = false) := ⟨by decide +kernel⟩
def k1626 : PLift (ok 26640386 = false) := ⟨by decide +kernel⟩
def k1627 : PLift (ok 26656770 = false) := ⟨by decide +kernel⟩
def k1628 : PLift (ok 26673154 = false) := ⟨by decide +kernel⟩
def k1629 : PLift (ok 26689538 = false) := ⟨by decide +kernel⟩
def k1630 : PLift (ok 26705922 = false) := ⟨by decide +kernel⟩
def k1631 : PLift (ok 26722306 = false) := ⟨by decide +kernel⟩
def k1632 : PLift (ok 26738690 = false) := ⟨by decide +kernel⟩
def k1633 : PLift (ok 26755074 = false) := ⟨by decide +kernel⟩
def k1634 : PLift (ok 26771458 = false) := ⟨by decide +kernel⟩
def k1635 : PLift (ok 26787842 = false) := ⟨by decide +kernel⟩
def k1636 : PLift (ok 26804226 = false) := ⟨by decide +kernel⟩
def k1637 : PLift (ok 26820610 = false) := ⟨by decide +kernel⟩
def k1638 : PLift (ok 26836994 = false) := ⟨by decide +kernel⟩
def k1639 : PLift (ok 26853378 = false) := ⟨by decide +kernel⟩
def k1640 : PLift (ok 26869762 = false) := ⟨by decide +kernel⟩
def k1641 : PLift (ok 26886146 = false) := ⟨by decide +kernel⟩
def k1642 : PLift (ok 26902530 = false) := ⟨by decide +kernel⟩
def k1643 : PLift (ok 26918914 = false) := ⟨by decide +kernel⟩
def k1644 : PLift (ok 26935298 = false) := ⟨by decide +kernel⟩
def k1645 : PLift (ok 26951682 = false) := ⟨by decide +kernel⟩
def k1646 : PLift (ok 26968066 = false) := ⟨by decide +kernel⟩
def k1647 : PLift (ok 26984450 = false) := ⟨by decide +kernel⟩
def k1648 : PLift (ok 27000834 = false) := ⟨by decide +kernel⟩
def k1649 : PLift (ok 27017218 = false) := ⟨by decide +kernel⟩
def k1650 : PLift (ok 27033602 = false) := ⟨by decide +kernel⟩
def k1651 : PLift (ok 27049986 = false) := ⟨by decide +kernel⟩
def k1652 : PLift (ok 27066370 = false) := ⟨by decide +kernel⟩
def k1653 : PLift (ok 27082754 = false) := ⟨by decide +kernel⟩
def k1654 : PLift (ok 27099138 = false) := ⟨by decide +kernel⟩
def k1655 : PLift (ok 27115522 = false) := ⟨by decide +kernel⟩
def k1656 : PLift (ok 27131906 = false) := ⟨by decide +kernel⟩
def k1657 : PLift (ok 27148290 = false) := ⟨by decide +kernel⟩
def k1658 : PLift (ok 27164674 = false) := ⟨by decide +kernel⟩
def k1659 : PLift (ok 27181058 = false) := ⟨by decide +kernel⟩
def k1660 : PLift (ok 27197442 = false) := ⟨by decide +kernel⟩
def k1661 : PLift (ok 27213826 = false) := ⟨by decide +kernel⟩
def k1662 : PLift (ok 27230210 = false) := ⟨by decide +kernel⟩
def k1663 : PLift (ok 27246594 = false) := ⟨by decide +kernel⟩
def k1664 : PLift (ok 27262978 = false) := ⟨by decide +kernel⟩
def k1665 : PLift (ok 27279362 = false) := ⟨by decide +kernel⟩
def k1666 : PLift (ok 27295746 = false) := ⟨by decide +kernel⟩
def k1667 : PLift (ok 27312130 = false) := ⟨by decide +kernel⟩
def k1668 : PLift (ok 27328514 = false) := ⟨by decide +kernel⟩
def k1669 : PLift (ok 27344898 = false) := ⟨by decide +kernel⟩
def k1670 : PLift (ok 27361282 = false) := ⟨by decide +kernel⟩
def k1671 : PLift (ok 27377666 = false) := ⟨by decide +kernel⟩
def k1672 : PLift (ok 27394050 = false) := ⟨by decide +kernel⟩
def k1673 : PLift (ok 27410434 = false) := ⟨by decide +kernel⟩
def k1674 : PLift (ok 27426818 = false) := ⟨by decide +kernel⟩
def k1675 : PLift (ok 27443202 = false) := ⟨by decide +kernel⟩
def k1676 : PLift (ok 27459586 = false) := ⟨by decide +kernel⟩
def k1677 : PLift (ok 27475970 = false) := ⟨by decide +kernel⟩
def k1678 : PLift (ok 27492354 = false) := ⟨by decide +kernel⟩
def k1679 : PLift (ok 27508738 = false) := ⟨by decide +kernel⟩
def k1680 : PLift (ok 27525122 = false) := ⟨by decide +kernel⟩
def k1681 : PLift (ok 27541506 = false) := ⟨by decide +kernel⟩
def k1682 : PLift (ok 27557890 = false) := ⟨by decide +kernel⟩
def k1683 : PLift (ok 27574274 = false) := ⟨by decide +kernel⟩
def k1684 : PLift (ok 27590658 = false) := ⟨by decide +kernel⟩
def k1685 : PLift (ok 27607042 = false) := ⟨by decide +kernel⟩
def k1686 : PLift (ok 27623426 = false) := ⟨by decide +kernel⟩
def k1687 : PLift (ok 27639810 = false) := ⟨by decide +kernel⟩
def k1688 : PLift (ok 27656194 = false) := ⟨by decide +kernel⟩
def k1689 : PLift (ok 27672578 = false) := ⟨by decide +kernel⟩
def k1690 : PLift (ok 27688962 = false) := ⟨by decide +kernel⟩
def k1691 : PLift (ok 27705346 = false) := ⟨by decide +kernel⟩
def k1692 : PLift (ok 27721730 = false) := ⟨by decide +kernel⟩
def k1693 : PLift (ok 27738114 = false) := ⟨by decide +kernel⟩
def k1694 : PLift (ok 27754498 = false) := ⟨by decide +kernel⟩
def k1695 : PLift (ok 27770882 = false) := ⟨by decide +kernel⟩
def k1696 : PLift (ok 27787266 = false) := ⟨by decide +kernel⟩
def k1697 : PLift (ok 27803650 = false) := ⟨by decide +kernel⟩
def k1698 : PLift (ok 27820034 = false) := ⟨by decide +kernel⟩
def k1699 : PLift (ok 27836418 = false) := ⟨by decide +kernel⟩
def k1700 : PLift (ok 27852802 = false) := ⟨by decide +kernel⟩
def k1701 : PLift (ok 27869186 = false) := ⟨by decide +kernel⟩
def k1702 : PLift (ok 27885570 = false) := ⟨by decide +kernel⟩
def k1703 : PLift (ok 27901954 = false) := ⟨by decide +kernel⟩
def k1704 : PLift (ok 27918338 = false) := ⟨by decide +kernel⟩
def k1705 : PLift (ok 27934722 = false) := ⟨by decide +kernel⟩
def k1706 : PLift (ok 27951106 = false) := ⟨by decide +kernel⟩
def k1707 : PLift (ok 27967490 = false) := ⟨by decide +kernel⟩
def k1708 : PLift (ok 27983874 = false) := ⟨by decide +kernel⟩
def k1709 : PLift (ok 28000258 = false) := ⟨by decide +kernel⟩
def k1710 : PLift (ok 28016642 = false) := ⟨by decide +kernel⟩
def k1711 : PLift (ok 28033026 = false) := ⟨by decide +kernel⟩
def k1712 : PLift (ok 28049410 = false) := ⟨by decide +kernel⟩
def k1713 : PLift (ok 28065794 = false) := ⟨by decide +kernel⟩
def k1714 : PLift (ok 28082178 = false) := ⟨by decide +kernel⟩
def k1715 : PLift (ok 28098562 = false) := ⟨by decide +kernel⟩
def k1716 : PLift (ok 28114946 = false) := ⟨by decide +kernel⟩
def k1717 : PLift (ok 28131330 = false) := ⟨by decide +kernel⟩
def k1718 : PLift (ok 28147714 = false) := ⟨by decide +kernel⟩
def k1719 : PLift (ok 28164098 = false) := ⟨by decide +kernel⟩
def k1720 : PLift (ok 28180482 = false) := ⟨by decide +kernel⟩
def k1721 : PLift (ok 28196866 = false) := ⟨by decide +kernel⟩
def k1722 : PLift (ok 28213250 = false) := ⟨by decide +kernel⟩
def k1723 : PLift (ok 28229634 = false) := ⟨by decide +kernel⟩
def k1724 : PLift (ok 28246018 = false) := ⟨by decide +kernel⟩
def k1725 : PLift (ok 28262402 = false) := ⟨by decide +kernel⟩
def k1726 : PLift (ok 28278786 = false) := ⟨by decide +kernel⟩
def k1727 : PLift (ok 28295170 = false) := ⟨by decide +kernel⟩
def k1728 : PLift (ok 28311554 = false) := ⟨by decide +kernel⟩
def k1729 : PLift (ok 28327938 = false) := ⟨by decide +kernel⟩
def k1730 : PLift (ok 28344322 = false) := ⟨by decide +kernel⟩
def k1731 : PLift (ok 28360706 = false) := ⟨by decide +kernel⟩
def k1732 : PLift (ok 28377090 = false) := ⟨by decide +kernel⟩
def k1733 : PLift (ok 28393474 = false) := ⟨by decide +kernel⟩
def k1734 : PLift (ok 28409858 = false) := ⟨by decide +kernel⟩
def k1735 : PLift (ok 28426242 = false) := ⟨by decide +kernel⟩
def k1736 : PLift (ok 28442626 = false) := ⟨by decide +kernel⟩
def k1737 : PLift (ok 28459010 = false) := ⟨by decide +kernel⟩
def k1738 : PLift (ok 28475394 = false) := ⟨by decide +kernel⟩
def k1739 : PLift (ok 28491778 = false) := ⟨by decide +kernel⟩
def k1740 : PLift (ok 28508162 = false) := ⟨by decide +kernel⟩
def k1741 : PLift (ok 28524546 = false) := ⟨by decide +kernel⟩
def k1742 : PLift (ok 28540930 = false) := ⟨by decide +kernel⟩
def k1743 : PLift (ok 28557314 = false) := ⟨by decide +kernel⟩
def k1744 : PLift (ok 28573698 = false) := ⟨by decide +kernel⟩
def k1745 : PLift (ok 28590082 = false) := ⟨by decide +kernel⟩
def k1746 : PLift (ok 28606466 = false) := ⟨by decide +kernel⟩
def k1747 : PLift (ok 28622850 = false) := ⟨by decide +kernel⟩
def k1748 : PLift (ok 28639234 = false) := ⟨by decide +kernel⟩
def k1749 : PLift (ok 28655618 = false) := ⟨by decide +kernel⟩
def k1750 : PLift (ok 28672002 = false) := ⟨by decide +kernel⟩
def k1751 : PLift (ok 28688386 = false) := ⟨by decide +kernel⟩
def k1752 : PLift (ok 28704770 = false) := ⟨by decide +kernel⟩
def k1753 : PLift (ok 28721154 = false) := ⟨by decide +kernel⟩
def k1754 : PLift (ok 28737538 = false) := ⟨by decide +kernel⟩
def k1755 : PLift (ok 28753922 = false) := ⟨by decide +kernel⟩
def k1756 : PLift (ok 28770306 = false) := ⟨by decide +kernel⟩
def k1757 : PLift (ok 28786690 = false) := ⟨by decide +kernel⟩
def k1758 : PLift (ok 28803074 = false) := ⟨by decide +kernel⟩
def k1759 : PLift (ok 28819458 = false) := ⟨by decide +kernel⟩
def k1760 : PLift (ok 28835842 = false) := ⟨by decide +kernel⟩
def k1761 : PLift (ok 28852226 = false) := ⟨by decide +kernel⟩
def k1762 : PLift (ok 28868610 = false) := ⟨by decide +kernel⟩
def k1763 : PLift (ok 28884994 = false) := ⟨by decide +kernel⟩
def k1764 : PLift (ok 28901378 = false) := ⟨by decide +kernel⟩
def k1765 : PLift (ok 28917762 = false) := ⟨by decide +kernel⟩
def k1766 : PLift (ok 28934146 = false) := ⟨by decide +kernel⟩
def k1767 : PLift (ok 28950530 = false) := ⟨by decide +kernel⟩
def k1768 : PLift (ok 28966914 = false) := ⟨by decide +kernel⟩
def k1769 : PLift (ok 28983298 = false) := ⟨by decide +kernel⟩
def k1770 : PLift (ok 28999682 = false) := ⟨by decide +kernel⟩
def k1771 : PLift (ok 29016066 = false) := ⟨by decide +kernel⟩
def k1772 : PLift (ok 29032450 = false) := ⟨by decide +kernel⟩
def k1773 : PLift (ok 29048834 = false) := ⟨by decide +kernel⟩
def k1774 : PLift (ok 29065218 = false) := ⟨by decide +kernel⟩
def k1775 : PLift (ok 29081602 = false) := ⟨by decide +kernel⟩
def k1776 : PLift (ok 29097986 = false) := ⟨by decide +kernel⟩
def k1777 : PLift (ok 29114370 = false) := ⟨by decide +kernel⟩
def k1778 : PLift (ok 29130754 = false) := ⟨by decide +kernel⟩
def k1779 : PLift (ok 29147138 = false) := ⟨by decide +kernel⟩
def k1780 : PLift (ok 29163522 = false) := ⟨by decide +kernel⟩
def k1781 : PLift (ok 29179906 = false) := ⟨by decide +kernel⟩
def k1782 : PLift (ok 29196290 = false) := ⟨by decide +kernel⟩
def k1783 : PLift (ok 29212674 = false) := ⟨by decide +kernel⟩
def k1784 : PLift (ok 29229058 = false) := ⟨by decide +kernel⟩
def k1785 : PLift (ok 29245442 = false) := ⟨by decide +kernel⟩
def k1786 : PLift (ok 29261826 = false) := ⟨by decide +kernel⟩
def k1787 : PLift (ok 29278210 = false) := ⟨by decide +kernel⟩
def k1788 : PLift (ok 29294594 = false) := ⟨by decide +kernel⟩
def k1789 : PLift (ok 29310978 = false) := ⟨by decide +kernel⟩
def k1790 : PLift (ok 29327362 = false) := ⟨by decide +kernel⟩
def k1791 : PLift (ok 29343746 = false) := ⟨by decide +kernel⟩
def k1792 : PLift (ok 29360130 = false) := ⟨by decide +kernel⟩
def k1793 : PLift (ok 29376514 = false) := ⟨by decide +kernel⟩
def k1794 : PLift (ok 29392898 = false) := ⟨by decide +kernel⟩
def k1795 : PLift (ok 29409282 = false) := ⟨by decide +kernel⟩
def k1796 : PLift (ok 29425666 = false) := ⟨by decide +kernel⟩
def k1797 : PLift (ok 29442050 = false) := ⟨by decide +kernel⟩
def k1798 : PLift (ok 29458434 = false) := ⟨by decide +kernel⟩
def k1799 : PLift (ok 29474818 = false) := ⟨by decide +kernel⟩
def k1800 : PLift (ok 29491202 = false) := ⟨by decide +kernel⟩
def k1801 : PLift (ok 29507586 = false) := ⟨by decide +kernel⟩
def k1802 : PLift (ok 29523970 = false) := ⟨by decide +kernel⟩
def k1803 : PLift (ok 29540354 = false) := ⟨by decide +kernel⟩
def k1804 : PLift (ok 29556738 = false) := ⟨by decide +kernel⟩
def k1805 : PLift (ok 29573122 = false) := ⟨by decide +kernel⟩
def k1806 : PLift (ok 29589506 = false) := ⟨by decide +kernel⟩
def k1807 : PLift (ok 29605890 = false) := ⟨by decide +kernel⟩
def k1808 : PLift (ok 29622274 = false) := ⟨by decide +kernel⟩
def k1809 : PLift (ok 29638658 = false) := ⟨by decide +kernel⟩
def k1810 : PLift (ok 29655042 = false) := ⟨by decide +kernel⟩
def k1811 : PLift (ok 29671426 = false) := ⟨by decide +kernel⟩
def k1812 : PLift (ok 29687810 = false) := ⟨by decide +kernel⟩
def k1813 : PLift (ok 29704194 = false) := ⟨by decide +kernel⟩
def k1814 : PLift (ok 29720578 = false) := ⟨by decide +kernel⟩
def k1815 : PLift (ok 29736962 = false) := ⟨by decide +kernel⟩
def k1816 : PLift (ok 29753346 = false) := ⟨by decide +kernel⟩
def k1817 : PLift (ok 29769730 = false) := ⟨by decide +kernel⟩
def k1818 : PLift (ok 29786114 = false) := ⟨by decide +kernel⟩
def k1819 : PLift (ok 29802498 = false) := ⟨by decide +kernel⟩
def k1820 : PLift (ok 29818882 = false) := ⟨by decide +kernel⟩
def k1821 : PLift (ok 29835266 = false) := ⟨by decide +kernel⟩
def k1822 : PLift (ok 29851650 = false) := ⟨by decide +kernel⟩
def k1823 : PLift (ok 29868034 = false) := ⟨by decide +kernel⟩
def k1824 : PLift (ok 29884418 = false) := ⟨by decide +kernel⟩
def k1825 : PLift (ok 29900802 = false) := ⟨by decide +kernel⟩
def k1826 : PLift (ok 29917186 = false) := ⟨by decide +kernel⟩
def k1827 : PLift (ok 29933570 = false) := ⟨by decide +kernel⟩
def k1828 : PLift (ok 29949954 = false) := ⟨by decide +kernel⟩
def k1829 : PLift (ok 29966338 = false) := ⟨by decide +kernel⟩
def k1830 : PLift (ok 29982722 = false) := ⟨by decide +kernel⟩
def k1831 : PLift (ok 29999106 = false) := ⟨by decide +kernel⟩
def k1832 : PLift (ok 30015490 = false) := ⟨by decide +kernel⟩
def k1833 : PLift (ok 30031874 = false) := ⟨by decide +kernel⟩
def k1834 : PLift (ok 30048258 = false) := ⟨by decide +kernel⟩
def k1835 : PLift (ok 30064642 = false) := ⟨by decide +kernel⟩
def k1836 : PLift (ok 30081026 = false) := ⟨by decide +kernel⟩
def k1837 : PLift (ok 30097410 = false) := ⟨by decide +kernel⟩
def k1838 : PLift (ok 30113794 = false) := ⟨by decide +kernel⟩
def k1839 : PLift (ok 30130178 = false) := ⟨by decide +kernel⟩
def k1840 : PLift (ok 30146562 = false) := ⟨by decide +kernel⟩
def k1841 : PLift (ok 30162946 = false) := ⟨by decide +kernel⟩
def k1842 : PLift (ok 30179330 = false) := ⟨by decide +kernel⟩
def k1843 : PLift (ok 30195714 = false) := ⟨by decide +kernel⟩
def k1844 : PLift (ok 30212098 = false) := ⟨by decide +kernel⟩
def k1845 : PLift (ok 30228482 = false) := ⟨by decide +kernel⟩
def k1846 : PLift (ok 30244866 = false) := ⟨by decide +kernel⟩
def k1847 : PLift (ok 30261250 = false) := ⟨by decide +kernel⟩
def k1848 : PLift (ok 30277634 = false) := ⟨by decide +kernel⟩
def k1849 : PLift (ok 30294018 = false) := ⟨by decide +kernel⟩
def k1850 : PLift (ok 30310402 = false) := ⟨by decide +kernel⟩
def k1851 : PLift (ok 30326786 = false) := ⟨by decide +kernel⟩
def k1852 : PLift (ok 30343170 = false) := ⟨by decide +kernel⟩
def k1853 : PLift (ok 30359554 = false) := ⟨by decide +kernel⟩
def k1854 : PLift (ok 30375938 = false) := ⟨by decide +kernel⟩
def k1855 : PLift (ok 30392322 = false) := ⟨by decide +kernel⟩
def k1856 : PLift (ok 30408706 = false) := ⟨by decide +kernel⟩
def k1857 : PLift (ok 30425090 = false) := ⟨by decide +kernel⟩
def k1858 : PLift (ok 30441474 = false) := ⟨by decide +kernel⟩
def k1859 : PLift (ok 30457858 = false) := ⟨by decide +kernel⟩
def k1860 : PLift (ok 30474242 = false) := ⟨by decide +kernel⟩
def k1861 : PLift (ok 30490626 = false) := ⟨by decide +kernel⟩
def k1862 : PLift (ok 30507010 = false) := ⟨by decide +kernel⟩
def k1863 : PLift (ok 30523394 = false) := ⟨by decide +kernel⟩
def k1864 : PLift (ok 30539778 = false) := ⟨by decide +kernel⟩
def k1865 : PLift (ok 30556162 = false) := ⟨by decide +kernel⟩
def k1866 : PLift (ok 30572546 = false) := ⟨by decide +kernel⟩
def k1867 : PLift (ok 30588930 = false) := ⟨by decide +kernel⟩
def k1868 : PLift (ok 30605314 = false) := ⟨by decide +kernel⟩
def k1869 : PLift (ok 30621698 = false) := ⟨by decide +kernel⟩
def k1870 : PLift (ok 30638082 = false) := ⟨by decide +kernel⟩
def k1871 : PLift (ok 30654466 = false) := ⟨by decide +kernel⟩
def k1872 : PLift (ok 30670850 = false) := ⟨by decide +kernel⟩
def k1873 : PLift (ok 30687234 = false) := ⟨by decide +kernel⟩
def k1874 : PLift (ok 30703618 = false) := ⟨by decide +kernel⟩
def k1875 : PLift (ok 30720002 = false) := ⟨by decide +kernel⟩
def k1876 : PLift (ok 30736386 = false) := ⟨by decide +kernel⟩
def k1877 : PLift (ok 30752770 = false) := ⟨by decide +kernel⟩
def k1878 : PLift (ok 30769154 = false) := ⟨by decide +kernel⟩
def k1879 : PLift (ok 30785538 = false) := ⟨by decide +kernel⟩
def k1880 : PLift (ok 30801922 = false) := ⟨by decide +kernel⟩
def k1881 : PLift (ok 30818306 = false) := ⟨by decide +kernel⟩
def k1882 : PLift (ok 30834690 = false) := ⟨by decide +kernel⟩
def k1883 : PLift (ok 30851074 = false) := ⟨by decide +kernel⟩
def k1884 : PLift (ok 30867458 = false) := ⟨by decide +kernel⟩
def k1885 : PLift (ok 30883842 = false) := ⟨by decide +kernel⟩
def k1886 : PLift (ok 30900226 = false) := ⟨by decide +kernel⟩
def k1887 : PLift (ok 30916610 = false) := ⟨by decide +kernel⟩
def k1888 : PLift (ok 30932994 = false) := ⟨by decide +kernel⟩
def k1889 : PLift (ok 30949378 = false) := ⟨by decide +kernel⟩
def k1890 : PLift (ok 30965762 = false) := ⟨by decide +kernel⟩
def k1891 : PLift (ok 30982146 = false) := ⟨by decide +kernel⟩
def k1892 : PLift (ok 30998530 = false) := ⟨by decide +kernel⟩
def k1893 : PLift (ok 31014914 = false) := ⟨by decide +kernel⟩
def k1894 : PLift (ok 31031298 = false) := ⟨by decide +kernel⟩
def k1895 : PLift (ok 31047682 = false) := ⟨by decide +kernel⟩
def k1896 : PLift (ok 31064066 = false) := ⟨by decide +kernel⟩
def k1897 : PLift (ok 31080450 = false) := ⟨by decide +kernel⟩
def k1898 : PLift (ok 31096834 = false) := ⟨by decide +kernel⟩
def k1899 : PLift (ok 31113218 = false) := ⟨by decide +kernel⟩
def k1900 : PLift (ok 31129602 = false) := ⟨by decide +kernel⟩
def k1901 : PLift (ok 31145986 = false) := ⟨by decide +kernel⟩
def k1902 : PLift (ok 31162370 = false) := ⟨by decide +kernel⟩
def k1903 : PLift (ok 31178754 = false) := ⟨by decide +kernel⟩
def k1904 : PLift (ok 31195138 = false) := ⟨by decide +kernel⟩
def k1905 : PLift (ok 31211522 = false) := ⟨by decide +kernel⟩
def k1906 : PLift (ok 31227906 = false) := ⟨by decide +kernel⟩
def k1907 : PLift (ok 31244290 = false) := ⟨by decide +kernel⟩
def k1908 : PLift (ok 31260674 = false) := ⟨by decide +kernel⟩
def k1909 : PLift (ok 31277058 = false) := ⟨by decide +kernel⟩
def k1910 : PLift (ok 31293442 = false) := ⟨by decide +kernel⟩
def k1911 : PLift (ok 31309826 = false) := ⟨by decide +kernel⟩
def k1912 : PLift (ok 31326210 = false) := ⟨by decide +kernel⟩
def k1913 : PLift (ok 31342594 = false) := ⟨by decide +kernel⟩
def k1914 : PLift (ok 31358978 = false) := ⟨by decide +kernel⟩
def k1915 : PLift (ok 31375362 = false) := ⟨by decide +kernel⟩
def k1916 : PLift (ok 31391746 = false) := ⟨by decide +kernel⟩
def k1917 : PLift (ok 31408130 = false) := ⟨by decide +kernel⟩
def k1918 : PLift (ok 31424514 = false) := ⟨by decide +kernel⟩
def k1919 : PLift (ok 31440898 = false) := ⟨by decide +kernel⟩
def k1920 : PLift (ok 31457282 = false) := ⟨by decide +kernel⟩
def k1921 : PLift (ok 31473666 = false) := ⟨by decide +kernel⟩
def k1922 : PLift (ok 31490050 = false) := ⟨by decide +kernel⟩
def k1923 : PLift (ok 31506434 = false) := ⟨by decide +kernel⟩
def k1924 : PLift (ok 31522818 = false) := ⟨by decide +kernel⟩
def k1925 : PLift (ok 31539202 = false) := ⟨by decide +kernel⟩
def k1926 : PLift (ok 31555586 = false) := ⟨by decide +kernel⟩
def k1927 : PLift (ok 31571970 = false) := ⟨by decide +kernel⟩
def k1928 : PLift (ok 31588354 = false) := ⟨by decide +kernel⟩
def k1929 : PLift (ok 31604738 = false) := ⟨by decide +kernel⟩
def k1930 : PLift (ok 31621122 = false) := ⟨by decide +kernel⟩
def k1931 : PLift (ok 31637506 = false) := ⟨by decide +kernel⟩
def k1932 : PLift (ok 31653890 = false) := ⟨by decide +kernel⟩
def k1933 : PLift (ok 31670274 = false) := ⟨by decide +kernel⟩
def k1934 : PLift (ok 31686658 = false) := ⟨by decide +kernel⟩
def k1935 : PLift (ok 31703042 = false) := ⟨by decide +kernel⟩
def k1936 : PLift (ok 31719426 = false) := ⟨by decide +kernel⟩
def k1937 : PLift (ok 31735810 = false) := ⟨by decide +kernel⟩
def k1938 : PLift (ok 31752194 = false) := ⟨by decide +kernel⟩
def k1939 : PLift (ok 31768578 = false) := ⟨by decide +kernel⟩
def k1940 : PLift (ok 31784962 = false) := ⟨by decide +kernel⟩
def k1941 : PLift (ok 31801346 = false) := ⟨by decide +kernel⟩
def k1942 : PLift (ok 31817730 = false) := ⟨by decide +kernel⟩
def k1943 : PLift (ok 31834114 = false) := ⟨by decide +kernel⟩
def k1944 : PLift (ok 31850498 = false) := ⟨by decide +kernel⟩
def k1945 : PLift (ok 31863989 = false) := ⟨by decide +kernel⟩
end P0
namespace P1
def m3 (x : Nat) : Nat := (Nat.mul (Nat.mul (Nat.mul x (Nat.add x 370971520)) (Nat.mul (Nat.add x 741943040) (Nat.add x 1112914560))) (Nat.mul (Nat.mul (Nat.add x 1483886080) (Nat.add x 1854857600)) (Nat.mul (Nat.add x 2225829120) (Nat.add x 2596800640))))
def c3 (x a b : Nat) : Nat := (Nat.mul (Nat.mul (Nat.mul (Nat.sub (Nat.mod a x) 1) (Nat.sub (Nat.mod (Nat.mul a b) (Nat.add x 370971520)) 1)) (Nat.mul (Nat.sub (Nat.mod (Nat.mul (Nat.mul a b) b) (Nat.add x 741943040)) 1) (Nat.sub (Nat.mod (Nat.mul (Nat.mul (Nat.mul a b) b) b) (Nat.add x 1112914560)) 1))) (Nat.mul (Nat.mul (Nat.sub (Nat.mod (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) b) b) b) (Nat.add x 1483886080)) 1) (Nat.sub (Nat.mod (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) b) b) b) b) (Nat.add x 1854857600)) 1)) (Nat.mul (Nat.sub (Nat.mod (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) b) b) b) b) b) (Nat.add x 2225829120)) 1) (Nat.sub (Nat.mod (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) b) b) b) b) b) b) (Nat.add x 2596800640)) 1))))
def m4 (x : Nat) : Nat := Nat.mul (m3 x) (m3 (Nat.add x 185485760))
def c4 (x a b : Nat) : Nat := Nat.mul (c3 x (Nat.mod a (m3 x)) (Nat.mod (Nat.mul b b) (m3 x))) (c3 (Nat.add x 185485760) (Nat.mod (Nat.mul a b) (m3 (Nat.add x 185485760))) (Nat.mod (Nat.mul b b) (m3 (Nat.add x 185485760))))
def m5 (x : Nat) : Nat := Nat.mul (m4 x) (m4 (Nat.add x 92742880))
def c5 (x a b : Nat) : Nat := Nat.mul (c4 x (Nat.mod a (m4 x)) (Nat.mod (Nat.mul b b) (m4 x))) (c4 (Nat.add x 92742880) (Nat.mod (Nat.mul a b) (m4 (Nat.add x 92742880))) (Nat.mod (Nat.mul b b) (m4 (Nat.add x 92742880))))
def m6 (x : Nat) : Nat := Nat.mul (m5 x) (m5 (Nat.add x 46371440))
def c6 (x a b : Nat) : Nat := Nat.mul (c5 x (Nat.mod a (m5 x)) (Nat.mod (Nat.mul b b) (m5 x))) (c5 (Nat.add x 46371440) (Nat.mod (Nat.mul a b) (m5 (Nat.add x 46371440))) (Nat.mod (Nat.mul b b) (m5 (Nat.add x 46371440))))
def m7 (x : Nat) : Nat := Nat.mul (m6 x) (m6 (Nat.add x 23185720))
def c7 (x a b : Nat) : Nat := Nat.mul (c6 x (Nat.mod a (m6 x)) (Nat.mod (Nat.mul b b) (m6 x))) (c6 (Nat.add x 23185720) (Nat.mod (Nat.mul a b) (m6 (Nat.add x 23185720))) (Nat.mod (Nat.mul b b) (m6 (Nat.add x 23185720))))
def m8 (x : Nat) : Nat := Nat.mul (m7 x) (m7 (Nat.add x 11592860))
def c8 (x a b : Nat) : Nat := Nat.mul (c7 x (Nat.mod a (m7 x)) (Nat.mod (Nat.mul b b) (m7 x))) (c7 (Nat.add x 11592860) (Nat.mod (Nat.mul a b) (m7 (Nat.add x 11592860))) (Nat.mod (Nat.mul b b) (m7 (Nat.add x 11592860))))
def m9 (x : Nat) : Nat := Nat.mul (m8 x) (m8 (Nat.add x 5796430))
def c9 (x a b : Nat) : Nat := Nat.mul (c8 x (Nat.mod a (m8 x)) (Nat.mod (Nat.mul b b) (m8 x))) (c8 (Nat.add x 5796430) (Nat.mod (Nat.mul a b) (m8 (Nat.add x 5796430))) (Nat.mod (Nat.mul b b) (m8 (Nat.add x 5796430))))
def po (m : Nat) : Nat → Nat → Nat
| 0, _ => 1
| n+1,e => Nat.mod (Nat.mul (Nat.add 1 (Nat.mod e 2)) (Nat.pow (po m n (Nat.div e 2)) 2)) m
def root (x : Nat) : Nat := c9 x (po (m9 x) 68 (Nat.sub (Nat.mul 5796431 x) 1)) (po (m9 x) 45 33598606541330)
def b0 (x : Nat) : Nat := root x
def b1 (x : Nat) : Nat := Nat.mul (b0 x) (b0 (Nat.add x 2967772160))
def b2 (x : Nat) : Nat := Nat.mul (b1 x) (b1 (Nat.add x 5935544320))
def b3 (x : Nat) : Nat := Nat.mul (b2 x) (b2 (Nat.add x 11871088640))
def b4 (x : Nat) : Nat := Nat.mul (b3 x) (b3 (Nat.add x 23742177280))
def b5 (x : Nat) : Nat := Nat.mul (b4 x) (b4 (Nat.add x 47484354560))
def ok (j : Nat) : Bool := Nat.beq (b5 (Nat.add 1 (Nat.mul 5796430 j))) 0
def k0 : PLift (ok 2 = false) := ⟨by decide +kernel⟩
def k1 : PLift (ok 16386 = false) := ⟨by decide +kernel⟩
def k2 : PLift (ok 32770 = false) := ⟨by decide +kernel⟩
def k3 : PLift (ok 49154 = false) := ⟨by decide +kernel⟩
def k4 : PLift (ok 65538 = false) := ⟨by decide +kernel⟩
def k5 : PLift (ok 81922 = false) := ⟨by decide +kernel⟩
def k6 : PLift (ok 98306 = false) := ⟨by decide +kernel⟩
def k7 : PLift (ok 114690 = false) := ⟨by decide +kernel⟩
def k8 : PLift (ok 131074 = false) := ⟨by decide +kernel⟩
def k9 : PLift (ok 147458 = false) := ⟨by decide +kernel⟩
def k10 : PLift (ok 163842 = false) := ⟨by decide +kernel⟩
def k11 : PLift (ok 180226 = false) := ⟨by decide +kernel⟩
def k12 : PLift (ok 196610 = false) := ⟨by decide +kernel⟩
def k13 : PLift (ok 212994 = false) := ⟨by decide +kernel⟩
def k14 : PLift (ok 229378 = false) := ⟨by decide +kernel⟩
def k15 : PLift (ok 245762 = false) := ⟨by decide +kernel⟩
def k16 : PLift (ok 262146 = false) := ⟨by decide +kernel⟩
def k17 : PLift (ok 278530 = false) := ⟨by decide +kernel⟩
def k18 : PLift (ok 294914 = false) := ⟨by decide +kernel⟩
def k19 : PLift (ok 311298 = false) := ⟨by decide +kernel⟩
def k20 : PLift (ok 327682 = false) := ⟨by decide +kernel⟩
def k21 : PLift (ok 344066 = false) := ⟨by decide +kernel⟩
def k22 : PLift (ok 360450 = false) := ⟨by decide +kernel⟩
def k23 : PLift (ok 376834 = false) := ⟨by decide +kernel⟩
def k24 : PLift (ok 393218 = false) := ⟨by decide +kernel⟩
def k25 : PLift (ok 409602 = false) := ⟨by decide +kernel⟩
def k26 : PLift (ok 425986 = false) := ⟨by decide +kernel⟩
def k27 : PLift (ok 442370 = false) := ⟨by decide +kernel⟩
def k28 : PLift (ok 458754 = false) := ⟨by decide +kernel⟩
def k29 : PLift (ok 475138 = false) := ⟨by decide +kernel⟩
def k30 : PLift (ok 491522 = false) := ⟨by decide +kernel⟩
def k31 : PLift (ok 507906 = false) := ⟨by decide +kernel⟩
def k32 : PLift (ok 524290 = false) := ⟨by decide +kernel⟩
def k33 : PLift (ok 540674 = false) := ⟨by decide +kernel⟩
def k34 : PLift (ok 557058 = false) := ⟨by decide +kernel⟩
def k35 : PLift (ok 573442 = false) := ⟨by decide +kernel⟩
def k36 : PLift (ok 589826 = false) := ⟨by decide +kernel⟩
def k37 : PLift (ok 606210 = false) := ⟨by decide +kernel⟩
def k38 : PLift (ok 622594 = false) := ⟨by decide +kernel⟩
def k39 : PLift (ok 638978 = false) := ⟨by decide +kernel⟩
def k40 : PLift (ok 655362 = false) := ⟨by decide +kernel⟩
def k41 : PLift (ok 671746 = false) := ⟨by decide +kernel⟩
def k42 : PLift (ok 688130 = false) := ⟨by decide +kernel⟩
def k43 : PLift (ok 704514 = false) := ⟨by decide +kernel⟩
def k44 : PLift (ok 720898 = false) := ⟨by decide +kernel⟩
def k45 : PLift (ok 737282 = false) := ⟨by decide +kernel⟩
def k46 : PLift (ok 753666 = false) := ⟨by decide +kernel⟩
def k47 : PLift (ok 770050 = false) := ⟨by decide +kernel⟩
def k48 : PLift (ok 786434 = false) := ⟨by decide +kernel⟩
def k49 : PLift (ok 802818 = false) := ⟨by decide +kernel⟩
def k50 : PLift (ok 819202 = false) := ⟨by decide +kernel⟩
def k51 : PLift (ok 835586 = false) := ⟨by decide +kernel⟩
def k52 : PLift (ok 851970 = false) := ⟨by decide +kernel⟩
def k53 : PLift (ok 868354 = false) := ⟨by decide +kernel⟩
def k54 : PLift (ok 884738 = false) := ⟨by decide +kernel⟩
def k55 : PLift (ok 901122 = false) := ⟨by decide +kernel⟩
def k56 : PLift (ok 917506 = false) := ⟨by decide +kernel⟩
def k57 : PLift (ok 933890 = false) := ⟨by decide +kernel⟩
def k58 : PLift (ok 950274 = false) := ⟨by decide +kernel⟩
def k59 : PLift (ok 966658 = false) := ⟨by decide +kernel⟩
def k60 : PLift (ok 983042 = false) := ⟨by decide +kernel⟩
def k61 : PLift (ok 999426 = false) := ⟨by decide +kernel⟩
def k62 : PLift (ok 1015810 = false) := ⟨by decide +kernel⟩
def k63 : PLift (ok 1032194 = false) := ⟨by decide +kernel⟩
def k64 : PLift (ok 1048578 = false) := ⟨by decide +kernel⟩
def k65 : PLift (ok 1064962 = false) := ⟨by decide +kernel⟩
def k66 : PLift (ok 1081346 = false) := ⟨by decide +kernel⟩
def k67 : PLift (ok 1097730 = false) := ⟨by decide +kernel⟩
def k68 : PLift (ok 1114114 = false) := ⟨by decide +kernel⟩
def k69 : PLift (ok 1130498 = false) := ⟨by decide +kernel⟩
def k70 : PLift (ok 1146882 = false) := ⟨by decide +kernel⟩
def k71 : PLift (ok 1163266 = false) := ⟨by decide +kernel⟩
def k72 : PLift (ok 1179650 = false) := ⟨by decide +kernel⟩
def k73 : PLift (ok 1196034 = false) := ⟨by decide +kernel⟩
def k74 : PLift (ok 1212418 = false) := ⟨by decide +kernel⟩
def k75 : PLift (ok 1228802 = false) := ⟨by decide +kernel⟩
def k76 : PLift (ok 1245186 = false) := ⟨by decide +kernel⟩
def k77 : PLift (ok 1261570 = false) := ⟨by decide +kernel⟩
def k78 : PLift (ok 1277954 = false) := ⟨by decide +kernel⟩
def k79 : PLift (ok 1294338 = false) := ⟨by decide +kernel⟩
def k80 : PLift (ok 1310722 = false) := ⟨by decide +kernel⟩
def k81 : PLift (ok 1327106 = false) := ⟨by decide +kernel⟩
def k82 : PLift (ok 1343490 = false) := ⟨by decide +kernel⟩
def k83 : PLift (ok 1359874 = false) := ⟨by decide +kernel⟩
def k84 : PLift (ok 1376258 = false) := ⟨by decide +kernel⟩
def k85 : PLift (ok 1392642 = false) := ⟨by decide +kernel⟩
def k86 : PLift (ok 1409026 = false) := ⟨by decide +kernel⟩
def k87 : PLift (ok 1425410 = false) := ⟨by decide +kernel⟩
def k88 : PLift (ok 1441794 = false) := ⟨by decide +kernel⟩
def k89 : PLift (ok 1458178 = false) := ⟨by decide +kernel⟩
def k90 : PLift (ok 1474562 = false) := ⟨by decide +kernel⟩
def k91 : PLift (ok 1490946 = false) := ⟨by decide +kernel⟩
def k92 : PLift (ok 1507330 = false) := ⟨by decide +kernel⟩
def k93 : PLift (ok 1523714 = false) := ⟨by decide +kernel⟩
def k94 : PLift (ok 1540098 = false) := ⟨by decide +kernel⟩
def k95 : PLift (ok 1556482 = false) := ⟨by decide +kernel⟩
def k96 : PLift (ok 1572866 = false) := ⟨by decide +kernel⟩
def k97 : PLift (ok 1589250 = false) := ⟨by decide +kernel⟩
def k98 : PLift (ok 1605634 = false) := ⟨by decide +kernel⟩
def k99 : PLift (ok 1622018 = false) := ⟨by decide +kernel⟩
def k100 : PLift (ok 1638402 = false) := ⟨by decide +kernel⟩
def k101 : PLift (ok 1654786 = false) := ⟨by decide +kernel⟩
def k102 : PLift (ok 1671170 = false) := ⟨by decide +kernel⟩
def k103 : PLift (ok 1687554 = false) := ⟨by decide +kernel⟩
def k104 : PLift (ok 1703938 = false) := ⟨by decide +kernel⟩
def k105 : PLift (ok 1720322 = false) := ⟨by decide +kernel⟩
def k106 : PLift (ok 1736706 = false) := ⟨by decide +kernel⟩
def k107 : PLift (ok 1753090 = false) := ⟨by decide +kernel⟩
def k108 : PLift (ok 1769474 = false) := ⟨by decide +kernel⟩
def k109 : PLift (ok 1785858 = false) := ⟨by decide +kernel⟩
def k110 : PLift (ok 1802242 = false) := ⟨by decide +kernel⟩
def k111 : PLift (ok 1818626 = false) := ⟨by decide +kernel⟩
def k112 : PLift (ok 1835010 = false) := ⟨by decide +kernel⟩
def k113 : PLift (ok 1851394 = false) := ⟨by decide +kernel⟩
def k114 : PLift (ok 1867778 = false) := ⟨by decide +kernel⟩
def k115 : PLift (ok 1884162 = false) := ⟨by decide +kernel⟩
def k116 : PLift (ok 1900546 = false) := ⟨by decide +kernel⟩
def k117 : PLift (ok 1916930 = false) := ⟨by decide +kernel⟩
def k118 : PLift (ok 1933314 = false) := ⟨by decide +kernel⟩
def k119 : PLift (ok 1949698 = false) := ⟨by decide +kernel⟩
def k120 : PLift (ok 1966082 = false) := ⟨by decide +kernel⟩
def k121 : PLift (ok 1982466 = false) := ⟨by decide +kernel⟩
def k122 : PLift (ok 1998850 = false) := ⟨by decide +kernel⟩
def k123 : PLift (ok 2015234 = false) := ⟨by decide +kernel⟩
def k124 : PLift (ok 2031618 = false) := ⟨by decide +kernel⟩
def k125 : PLift (ok 2048002 = false) := ⟨by decide +kernel⟩
def k126 : PLift (ok 2064386 = false) := ⟨by decide +kernel⟩
def k127 : PLift (ok 2080770 = false) := ⟨by decide +kernel⟩
def k128 : PLift (ok 2097154 = false) := ⟨by decide +kernel⟩
def k129 : PLift (ok 2113538 = false) := ⟨by decide +kernel⟩
def k130 : PLift (ok 2129922 = false) := ⟨by decide +kernel⟩
def k131 : PLift (ok 2146306 = false) := ⟨by decide +kernel⟩
def k132 : PLift (ok 2162690 = false) := ⟨by decide +kernel⟩
def k133 : PLift (ok 2179074 = false) := ⟨by decide +kernel⟩
def k134 : PLift (ok 2195458 = false) := ⟨by decide +kernel⟩
def k135 : PLift (ok 2211842 = false) := ⟨by decide +kernel⟩
def k136 : PLift (ok 2228226 = false) := ⟨by decide +kernel⟩
def k137 : PLift (ok 2244610 = false) := ⟨by decide +kernel⟩
def k138 : PLift (ok 2260994 = false) := ⟨by decide +kernel⟩
def k139 : PLift (ok 2277378 = false) := ⟨by decide +kernel⟩
def k140 : PLift (ok 2293762 = false) := ⟨by decide +kernel⟩
def k141 : PLift (ok 2310146 = false) := ⟨by decide +kernel⟩
def k142 : PLift (ok 2326530 = false) := ⟨by decide +kernel⟩
def k143 : PLift (ok 2342914 = false) := ⟨by decide +kernel⟩
def k144 : PLift (ok 2359298 = false) := ⟨by decide +kernel⟩
def k145 : PLift (ok 2375682 = false) := ⟨by decide +kernel⟩
def k146 : PLift (ok 2392066 = false) := ⟨by decide +kernel⟩
def k147 : PLift (ok 2408450 = false) := ⟨by decide +kernel⟩
def k148 : PLift (ok 2424834 = false) := ⟨by decide +kernel⟩
def k149 : PLift (ok 2441218 = false) := ⟨by decide +kernel⟩
def k150 : PLift (ok 2457602 = false) := ⟨by decide +kernel⟩
def k151 : PLift (ok 2473986 = false) := ⟨by decide +kernel⟩
def k152 : PLift (ok 2490370 = false) := ⟨by decide +kernel⟩
def k153 : PLift (ok 2506754 = false) := ⟨by decide +kernel⟩
def k154 : PLift (ok 2523138 = false) := ⟨by decide +kernel⟩
def k155 : PLift (ok 2539522 = false) := ⟨by decide +kernel⟩
def k156 : PLift (ok 2555906 = false) := ⟨by decide +kernel⟩
def k157 : PLift (ok 2572290 = false) := ⟨by decide +kernel⟩
def k158 : PLift (ok 2588674 = false) := ⟨by decide +kernel⟩
def k159 : PLift (ok 2605058 = false) := ⟨by decide +kernel⟩
def k160 : PLift (ok 2621442 = false) := ⟨by decide +kernel⟩
def k161 : PLift (ok 2637826 = false) := ⟨by decide +kernel⟩
def k162 : PLift (ok 2654210 = false) := ⟨by decide +kernel⟩
def k163 : PLift (ok 2670594 = false) := ⟨by decide +kernel⟩
def k164 : PLift (ok 2686978 = false) := ⟨by decide +kernel⟩
def k165 : PLift (ok 2703362 = false) := ⟨by decide +kernel⟩
def k166 : PLift (ok 2719746 = false) := ⟨by decide +kernel⟩
def k167 : PLift (ok 2736130 = false) := ⟨by decide +kernel⟩
def k168 : PLift (ok 2752514 = false) := ⟨by decide +kernel⟩
def k169 : PLift (ok 2768898 = false) := ⟨by decide +kernel⟩
def k170 : PLift (ok 2785282 = false) := ⟨by decide +kernel⟩
def k171 : PLift (ok 2801666 = false) := ⟨by decide +kernel⟩
def k172 : PLift (ok 2818050 = false) := ⟨by decide +kernel⟩
def k173 : PLift (ok 2834434 = false) := ⟨by decide +kernel⟩
def k174 : PLift (ok 2850818 = false) := ⟨by decide +kernel⟩
def k175 : PLift (ok 2867202 = false) := ⟨by decide +kernel⟩
def k176 : PLift (ok 2883586 = false) := ⟨by decide +kernel⟩
def k177 : PLift (ok 2899970 = false) := ⟨by decide +kernel⟩
def k178 : PLift (ok 2916354 = false) := ⟨by decide +kernel⟩
def k179 : PLift (ok 2932738 = false) := ⟨by decide +kernel⟩
def k180 : PLift (ok 2949122 = false) := ⟨by decide +kernel⟩
def k181 : PLift (ok 2965506 = false) := ⟨by decide +kernel⟩
def k182 : PLift (ok 2981890 = false) := ⟨by decide +kernel⟩
def k183 : PLift (ok 2998274 = false) := ⟨by decide +kernel⟩
def k184 : PLift (ok 3014658 = false) := ⟨by decide +kernel⟩
def k185 : PLift (ok 3031042 = false) := ⟨by decide +kernel⟩
def k186 : PLift (ok 3047426 = false) := ⟨by decide +kernel⟩
def k187 : PLift (ok 3063810 = false) := ⟨by decide +kernel⟩
def k188 : PLift (ok 3080194 = false) := ⟨by decide +kernel⟩
def k189 : PLift (ok 3096578 = false) := ⟨by decide +kernel⟩
def k190 : PLift (ok 3112962 = false) := ⟨by decide +kernel⟩
def k191 : PLift (ok 3129346 = false) := ⟨by decide +kernel⟩
def k192 : PLift (ok 3145730 = false) := ⟨by decide +kernel⟩
def k193 : PLift (ok 3162114 = false) := ⟨by decide +kernel⟩
def k194 : PLift (ok 3178498 = false) := ⟨by decide +kernel⟩
def k195 : PLift (ok 3194882 = false) := ⟨by decide +kernel⟩
def k196 : PLift (ok 3211266 = false) := ⟨by decide +kernel⟩
def k197 : PLift (ok 3227650 = false) := ⟨by decide +kernel⟩
def k198 : PLift (ok 3244034 = false) := ⟨by decide +kernel⟩
def k199 : PLift (ok 3260418 = false) := ⟨by decide +kernel⟩
def k200 : PLift (ok 3276802 = false) := ⟨by decide +kernel⟩
def k201 : PLift (ok 3293186 = false) := ⟨by decide +kernel⟩
def k202 : PLift (ok 3309570 = false) := ⟨by decide +kernel⟩
def k203 : PLift (ok 3325954 = false) := ⟨by decide +kernel⟩
def k204 : PLift (ok 3342338 = false) := ⟨by decide +kernel⟩
def k205 : PLift (ok 3358722 = false) := ⟨by decide +kernel⟩
def k206 : PLift (ok 3375106 = false) := ⟨by decide +kernel⟩
def k207 : PLift (ok 3391490 = false) := ⟨by decide +kernel⟩
def k208 : PLift (ok 3407874 = false) := ⟨by decide +kernel⟩
def k209 : PLift (ok 3424258 = false) := ⟨by decide +kernel⟩
def k210 : PLift (ok 3440642 = false) := ⟨by decide +kernel⟩
def k211 : PLift (ok 3457026 = false) := ⟨by decide +kernel⟩
def k212 : PLift (ok 3473410 = false) := ⟨by decide +kernel⟩
def k213 : PLift (ok 3489794 = false) := ⟨by decide +kernel⟩
def k214 : PLift (ok 3506178 = false) := ⟨by decide +kernel⟩
def k215 : PLift (ok 3522562 = false) := ⟨by decide +kernel⟩
def k216 : PLift (ok 3538946 = false) := ⟨by decide +kernel⟩
def k217 : PLift (ok 3555330 = false) := ⟨by decide +kernel⟩
def k218 : PLift (ok 3571714 = false) := ⟨by decide +kernel⟩
def k219 : PLift (ok 3588098 = false) := ⟨by decide +kernel⟩
def k220 : PLift (ok 3604482 = false) := ⟨by decide +kernel⟩
def k221 : PLift (ok 3620866 = false) := ⟨by decide +kernel⟩
def k222 : PLift (ok 3637250 = false) := ⟨by decide +kernel⟩
def k223 : PLift (ok 3653634 = false) := ⟨by decide +kernel⟩
def k224 : PLift (ok 3670018 = false) := ⟨by decide +kernel⟩
def k225 : PLift (ok 3686402 = false) := ⟨by decide +kernel⟩
def k226 : PLift (ok 3702786 = false) := ⟨by decide +kernel⟩
def k227 : PLift (ok 3719170 = false) := ⟨by decide +kernel⟩
def k228 : PLift (ok 3735554 = false) := ⟨by decide +kernel⟩
def k229 : PLift (ok 3751938 = false) := ⟨by decide +kernel⟩
def k230 : PLift (ok 3768322 = false) := ⟨by decide +kernel⟩
def k231 : PLift (ok 3784706 = false) := ⟨by decide +kernel⟩
def k232 : PLift (ok 3801090 = false) := ⟨by decide +kernel⟩
def k233 : PLift (ok 3817474 = false) := ⟨by decide +kernel⟩
def k234 : PLift (ok 3833858 = false) := ⟨by decide +kernel⟩
def k235 : PLift (ok 3850242 = false) := ⟨by decide +kernel⟩
def k236 : PLift (ok 3866626 = false) := ⟨by decide +kernel⟩
def k237 : PLift (ok 3883010 = false) := ⟨by decide +kernel⟩
def k238 : PLift (ok 3899394 = false) := ⟨by decide +kernel⟩
def k239 : PLift (ok 3915778 = false) := ⟨by decide +kernel⟩
def k240 : PLift (ok 3932162 = false) := ⟨by decide +kernel⟩
def k241 : PLift (ok 3948546 = false) := ⟨by decide +kernel⟩
def k242 : PLift (ok 3964930 = false) := ⟨by decide +kernel⟩
def k243 : PLift (ok 3981314 = false) := ⟨by decide +kernel⟩
def k244 : PLift (ok 3997698 = false) := ⟨by decide +kernel⟩
def k245 : PLift (ok 4014082 = false) := ⟨by decide +kernel⟩
def k246 : PLift (ok 4030466 = false) := ⟨by decide +kernel⟩
def k247 : PLift (ok 4046850 = false) := ⟨by decide +kernel⟩
def k248 : PLift (ok 4063234 = false) := ⟨by decide +kernel⟩
def k249 : PLift (ok 4079618 = false) := ⟨by decide +kernel⟩
def k250 : PLift (ok 4096002 = false) := ⟨by decide +kernel⟩
def k251 : PLift (ok 4112386 = false) := ⟨by decide +kernel⟩
def k252 : PLift (ok 4128770 = false) := ⟨by decide +kernel⟩
def k253 : PLift (ok 4145154 = false) := ⟨by decide +kernel⟩
def k254 : PLift (ok 4161538 = false) := ⟨by decide +kernel⟩
def k255 : PLift (ok 4177922 = false) := ⟨by decide +kernel⟩
def k256 : PLift (ok 4194306 = false) := ⟨by decide +kernel⟩
def k257 : PLift (ok 4210690 = false) := ⟨by decide +kernel⟩
def k258 : PLift (ok 4227074 = false) := ⟨by decide +kernel⟩
def k259 : PLift (ok 4243458 = false) := ⟨by decide +kernel⟩
def k260 : PLift (ok 4259842 = false) := ⟨by decide +kernel⟩
def k261 : PLift (ok 4276226 = false) := ⟨by decide +kernel⟩
def k262 : PLift (ok 4292610 = false) := ⟨by decide +kernel⟩
def k263 : PLift (ok 4308994 = false) := ⟨by decide +kernel⟩
def k264 : PLift (ok 4325378 = false) := ⟨by decide +kernel⟩
def k265 : PLift (ok 4341762 = false) := ⟨by decide +kernel⟩
def k266 : PLift (ok 4358146 = false) := ⟨by decide +kernel⟩
def k267 : PLift (ok 4374530 = false) := ⟨by decide +kernel⟩
def k268 : PLift (ok 4390914 = false) := ⟨by decide +kernel⟩
def k269 : PLift (ok 4407298 = false) := ⟨by decide +kernel⟩
def k270 : PLift (ok 4423682 = false) := ⟨by decide +kernel⟩
def k271 : PLift (ok 4440066 = false) := ⟨by decide +kernel⟩
def k272 : PLift (ok 4456450 = false) := ⟨by decide +kernel⟩
def k273 : PLift (ok 4472834 = false) := ⟨by decide +kernel⟩
def k274 : PLift (ok 4489218 = false) := ⟨by decide +kernel⟩
def k275 : PLift (ok 4505602 = false) := ⟨by decide +kernel⟩
def k276 : PLift (ok 4521986 = false) := ⟨by decide +kernel⟩
def k277 : PLift (ok 4538370 = false) := ⟨by decide +kernel⟩
def k278 : PLift (ok 4554754 = false) := ⟨by decide +kernel⟩
def k279 : PLift (ok 4571138 = false) := ⟨by decide +kernel⟩
def k280 : PLift (ok 4587522 = false) := ⟨by decide +kernel⟩
def k281 : PLift (ok 4603906 = false) := ⟨by decide +kernel⟩
def k282 : PLift (ok 4620290 = false) := ⟨by decide +kernel⟩
def k283 : PLift (ok 4636674 = false) := ⟨by decide +kernel⟩
def k284 : PLift (ok 4653058 = false) := ⟨by decide +kernel⟩
def k285 : PLift (ok 4669442 = false) := ⟨by decide +kernel⟩
def k286 : PLift (ok 4685826 = false) := ⟨by decide +kernel⟩
def k287 : PLift (ok 4702210 = false) := ⟨by decide +kernel⟩
def k288 : PLift (ok 4718594 = false) := ⟨by decide +kernel⟩
def k289 : PLift (ok 4734978 = false) := ⟨by decide +kernel⟩
def k290 : PLift (ok 4751362 = false) := ⟨by decide +kernel⟩
def k291 : PLift (ok 4767746 = false) := ⟨by decide +kernel⟩
def k292 : PLift (ok 4784130 = false) := ⟨by decide +kernel⟩
def k293 : PLift (ok 4800514 = false) := ⟨by decide +kernel⟩
def k294 : PLift (ok 4816898 = false) := ⟨by decide +kernel⟩
def k295 : PLift (ok 4833282 = false) := ⟨by decide +kernel⟩
def k296 : PLift (ok 4849666 = false) := ⟨by decide +kernel⟩
def k297 : PLift (ok 4866050 = false) := ⟨by decide +kernel⟩
def k298 : PLift (ok 4882434 = false) := ⟨by decide +kernel⟩
def k299 : PLift (ok 4898818 = false) := ⟨by decide +kernel⟩
def k300 : PLift (ok 4915202 = false) := ⟨by decide +kernel⟩
def k301 : PLift (ok 4931586 = false) := ⟨by decide +kernel⟩
def k302 : PLift (ok 4947970 = false) := ⟨by decide +kernel⟩
def k303 : PLift (ok 4964354 = false) := ⟨by decide +kernel⟩
def k304 : PLift (ok 4980738 = false) := ⟨by decide +kernel⟩
def k305 : PLift (ok 4997122 = false) := ⟨by decide +kernel⟩
def k306 : PLift (ok 5013506 = false) := ⟨by decide +kernel⟩
def k307 : PLift (ok 5029890 = false) := ⟨by decide +kernel⟩
def k308 : PLift (ok 5046274 = false) := ⟨by decide +kernel⟩
def k309 : PLift (ok 5062658 = false) := ⟨by decide +kernel⟩
def k310 : PLift (ok 5079042 = false) := ⟨by decide +kernel⟩
def k311 : PLift (ok 5084477 = false) := ⟨by decide +kernel⟩
end P1
namespace P2
def m3 (x : Nat) : Nat := (Nat.mul (Nat.mul (Nat.mul x (Nat.add x 816137344)) (Nat.mul (Nat.add x 1632274688) (Nat.add x 2448412032))) (Nat.mul (Nat.mul (Nat.add x 3264549376) (Nat.add x 4080686720)) (Nat.mul (Nat.add x 4896824064) (Nat.add x 5712961408))))
def c3 (x a b : Nat) : Nat := (Nat.mul (Nat.mul (Nat.mul (Nat.sub (Nat.mod a x) 1) (Nat.sub (Nat.mod (Nat.mul a b) (Nat.add x 816137344)) 1)) (Nat.mul (Nat.sub (Nat.mod (Nat.mul (Nat.mul a b) b) (Nat.add x 1632274688)) 1) (Nat.sub (Nat.mod (Nat.mul (Nat.mul (Nat.mul a b) b) b) (Nat.add x 2448412032)) 1))) (Nat.mul (Nat.mul (Nat.sub (Nat.mod (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) b) b) b) (Nat.add x 3264549376)) 1) (Nat.sub (Nat.mod (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) b) b) b) b) (Nat.add x 4080686720)) 1)) (Nat.mul (Nat.sub (Nat.mod (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) b) b) b) b) b) (Nat.add x 4896824064)) 1) (Nat.sub (Nat.mod (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul a b) b) b) b) b) b) b) (Nat.add x 5712961408)) 1))))
def m4 (x : Nat) : Nat := Nat.mul (m3 x) (m3 (Nat.add x 408068672))
def c4 (x a b : Nat) : Nat := Nat.mul (c3 x (Nat.mod a (m3 x)) (Nat.mod (Nat.mul b b) (m3 x))) (c3 (Nat.add x 408068672) (Nat.mod (Nat.mul a b) (m3 (Nat.add x 408068672))) (Nat.mod (Nat.mul b b) (m3 (Nat.add x 408068672))))
def m5 (x : Nat) : Nat := Nat.mul (m4 x) (m4 (Nat.add x 204034336))
def c5 (x a b : Nat) : Nat := Nat.mul (c4 x (Nat.mod a (m4 x)) (Nat.mod (Nat.mul b b) (m4 x))) (c4 (Nat.add x 204034336) (Nat.mod (Nat.mul a b) (m4 (Nat.add x 204034336))) (Nat.mod (Nat.mul b b) (m4 (Nat.add x 204034336))))
def m6 (x : Nat) : Nat := Nat.mul (m5 x) (m5 (Nat.add x 102017168))
def c6 (x a b : Nat) : Nat := Nat.mul (c5 x (Nat.mod a (m5 x)) (Nat.mod (Nat.mul b b) (m5 x))) (c5 (Nat.add x 102017168) (Nat.mod (Nat.mul a b) (m5 (Nat.add x 102017168))) (Nat.mod (Nat.mul b b) (m5 (Nat.add x 102017168))))
def m7 (x : Nat) : Nat := Nat.mul (m6 x) (m6 (Nat.add x 51008584))
def c7 (x a b : Nat) : Nat := Nat.mul (c6 x (Nat.mod a (m6 x)) (Nat.mod (Nat.mul b b) (m6 x))) (c6 (Nat.add x 51008584) (Nat.mod (Nat.mul a b) (m6 (Nat.add x 51008584))) (Nat.mod (Nat.mul b b) (m6 (Nat.add x 51008584))))
def m8 (x : Nat) : Nat := Nat.mul (m7 x) (m7 (Nat.add x 25504292))
def c8 (x a b : Nat) : Nat := Nat.mul (c7 x (Nat.mod a (m7 x)) (Nat.mod (Nat.mul b b) (m7 x))) (c7 (Nat.add x 25504292) (Nat.mod (Nat.mul a b) (m7 (Nat.add x 25504292))) (Nat.mod (Nat.mul b b) (m7 (Nat.add x 25504292))))
def m9 (x : Nat) : Nat := Nat.mul (m8 x) (m8 (Nat.add x 12752146))
def c9 (x a b : Nat) : Nat := Nat.mul (c8 x (Nat.mod a (m8 x)) (Nat.mod (Nat.mul b b) (m8 x))) (c8 (Nat.add x 12752146) (Nat.mod (Nat.mul a b) (m8 (Nat.add x 12752146))) (Nat.mod (Nat.mul b b) (m8 (Nat.add x 12752146))))
def po (m : Nat) : Nat → Nat → Nat
| 0, _ => 1
| n+1,e => Nat.mod (Nat.mul (Nat.add 1 (Nat.mod e 2)) (Nat.pow (po m n (Nat.div e 2)) 2)) m
def root (x : Nat) : Nat := c9 x (po (m9 x) 68 (Nat.sub (Nat.mul 12752147 x) 1)) (po (m9 x) 48 162617240357462)
def b0 (x : Nat) : Nat := root x
def b1 (x : Nat) : Nat := Nat.mul (b0 x) (b0 (Nat.add x 6529098752))
def b2 (x : Nat) : Nat := Nat.mul (b1 x) (b1 (Nat.add x 13058197504))
def b3 (x : Nat) : Nat := Nat.mul (b2 x) (b2 (Nat.add x 26116395008))
def b4 (x : Nat) : Nat := Nat.mul (b3 x) (b3 (Nat.add x 52232790016))
def b5 (x : Nat) : Nat := Nat.mul (b4 x) (b4 (Nat.add x 104465580032))
def ok (j : Nat) : Bool := Nat.beq (b5 (Nat.add 1 (Nat.mul 12752146 j))) 0
def k0 : PLift (ok 2 = false) := ⟨by decide +kernel⟩
def k1 : PLift (ok 16386 = false) := ⟨by decide +kernel⟩
def k2 : PLift (ok 32770 = false) := ⟨by decide +kernel⟩
def k3 : PLift (ok 49154 = false) := ⟨by decide +kernel⟩
def k4 : PLift (ok 65538 = false) := ⟨by decide +kernel⟩
def k5 : PLift (ok 81922 = false) := ⟨by decide +kernel⟩
def k6 : PLift (ok 98306 = false) := ⟨by decide +kernel⟩
def k7 : PLift (ok 114690 = false) := ⟨by decide +kernel⟩
def k8 : PLift (ok 131074 = false) := ⟨by decide +kernel⟩
def k9 : PLift (ok 147458 = false) := ⟨by decide +kernel⟩
def k10 : PLift (ok 163842 = false) := ⟨by decide +kernel⟩
def k11 : PLift (ok 180226 = false) := ⟨by decide +kernel⟩
def k12 : PLift (ok 196610 = false) := ⟨by decide +kernel⟩
def k13 : PLift (ok 212994 = false) := ⟨by decide +kernel⟩
def k14 : PLift (ok 229378 = false) := ⟨by decide +kernel⟩
def k15 : PLift (ok 245762 = false) := ⟨by decide +kernel⟩
def k16 : PLift (ok 262146 = false) := ⟨by decide +kernel⟩
def k17 : PLift (ok 278530 = false) := ⟨by decide +kernel⟩
def k18 : PLift (ok 294914 = false) := ⟨by decide +kernel⟩
def k19 : PLift (ok 311298 = false) := ⟨by decide +kernel⟩
def k20 : PLift (ok 327682 = false) := ⟨by decide +kernel⟩
def k21 : PLift (ok 344066 = false) := ⟨by decide +kernel⟩
def k22 : PLift (ok 360450 = false) := ⟨by decide +kernel⟩
def k23 : PLift (ok 376834 = false) := ⟨by decide +kernel⟩
def k24 : PLift (ok 393218 = false) := ⟨by decide +kernel⟩
def k25 : PLift (ok 409602 = false) := ⟨by decide +kernel⟩
def k26 : PLift (ok 425986 = false) := ⟨by decide +kernel⟩
def k27 : PLift (ok 442370 = false) := ⟨by decide +kernel⟩
def k28 : PLift (ok 458754 = false) := ⟨by decide +kernel⟩
def k29 : PLift (ok 475138 = false) := ⟨by decide +kernel⟩
def k30 : PLift (ok 491522 = false) := ⟨by decide +kernel⟩
def k31 : PLift (ok 507906 = false) := ⟨by decide +kernel⟩
def k32 : PLift (ok 524290 = false) := ⟨by decide +kernel⟩
def k33 : PLift (ok 540674 = false) := ⟨by decide +kernel⟩
def k34 : PLift (ok 557058 = false) := ⟨by decide +kernel⟩
def k35 : PLift (ok 573442 = false) := ⟨by decide +kernel⟩
def k36 : PLift (ok 589826 = false) := ⟨by decide +kernel⟩
def k37 : PLift (ok 606210 = false) := ⟨by decide +kernel⟩
def k38 : PLift (ok 622594 = false) := ⟨by decide +kernel⟩
def k39 : PLift (ok 638978 = false) := ⟨by decide +kernel⟩
def k40 : PLift (ok 655362 = false) := ⟨by decide +kernel⟩
def k41 : PLift (ok 671746 = false) := ⟨by decide +kernel⟩
def k42 : PLift (ok 688130 = false) := ⟨by decide +kernel⟩
def k43 : PLift (ok 704514 = false) := ⟨by decide +kernel⟩
def k44 : PLift (ok 720898 = false) := ⟨by decide +kernel⟩
def k45 : PLift (ok 737282 = false) := ⟨by decide +kernel⟩
def k46 : PLift (ok 753666 = false) := ⟨by decide +kernel⟩
def k47 : PLift (ok 770050 = false) := ⟨by decide +kernel⟩
def k48 : PLift (ok 786434 = false) := ⟨by decide +kernel⟩
def k49 : PLift (ok 802818 = false) := ⟨by decide +kernel⟩
def k50 : PLift (ok 819202 = false) := ⟨by decide +kernel⟩
def k51 : PLift (ok 835586 = false) := ⟨by decide +kernel⟩
def k52 : PLift (ok 851970 = false) := ⟨by decide +kernel⟩
def k53 : PLift (ok 868354 = false) := ⟨by decide +kernel⟩
def k54 : PLift (ok 884738 = false) := ⟨by decide +kernel⟩
def k55 : PLift (ok 901122 = false) := ⟨by decide +kernel⟩
def k56 : PLift (ok 917506 = false) := ⟨by decide +kernel⟩
def k57 : PLift (ok 933890 = false) := ⟨by decide +kernel⟩
def k58 : PLift (ok 950274 = false) := ⟨by decide +kernel⟩
def k59 : PLift (ok 966658 = false) := ⟨by decide +kernel⟩
def k60 : PLift (ok 983042 = false) := ⟨by decide +kernel⟩
def k61 : PLift (ok 999426 = false) := ⟨by decide +kernel⟩
def k62 : PLift (ok 1015810 = false) := ⟨by decide +kernel⟩
def k63 : PLift (ok 1032194 = false) := ⟨by decide +kernel⟩
def k64 : PLift (ok 1037513 = false) := ⟨by decide +kernel⟩
end P2

namespace P0
open A084653

theorem s3 : Sound 8 148388608 m3 c3 := base8 148388608

theorem s4 : Sound 16 74194304 m4 c4 := evenProof 8 74194304 _ _ s3

theorem s5 : Sound 32 37097152 m5 c5 := evenProof 16 37097152 _ _ s4

theorem s6 : Sound 64 18548576 m6 c6 := evenProof 32 18548576 _ _ s5

theorem s7 : Sound 128 9274288 m7 c7 := evenProof 64 9274288 _ _ s6

theorem s8 : Sound 256 4637144 m8 c8 := evenProof 128 4637144 _ _ s7

theorem s9 : Sound 512 2318572 m9 c9 := evenProof 256 2318572 _ _ s8

theorem pos3 (x : Nat) (hx : 0<x) : 0 < m3 x := by
  unfold m3
  repeat' apply Nat.mul_pos
  all_goals first | exact hx | exact Nat.add_pos_left hx _

theorem pos4 (x : Nat) (hx : 0<x) : 0 < m4 x :=
  Nat.mul_pos (pos3 _ hx) (pos3 _ (by omega : 0<x+74194304))

theorem pos5 (x : Nat) (hx : 0<x) : 0 < m5 x :=
  Nat.mul_pos (pos4 _ hx) (pos4 _ (by omega : 0<x+37097152))

theorem pos6 (x : Nat) (hx : 0<x) : 0 < m6 x :=
  Nat.mul_pos (pos5 _ hx) (pos5 _ (by omega : 0<x+18548576))

theorem pos7 (x : Nat) (hx : 0<x) : 0 < m7 x :=
  Nat.mul_pos (pos6 _ hx) (pos6 _ (by omega : 0<x+9274288))

theorem pos8 (x : Nat) (hx : 0<x) : 0 < m8 x :=
  Nat.mul_pos (pos7 _ hx) (pos7 _ (by omega : 0<x+4637144))

theorem pos9 (x : Nat) (hx : 0<x) : 0 < m9 x :=
  Nat.mul_pos (pos8 _ hx) (pos8 _ (by omega : 0<x+2318572))

theorem gs0 : RowGood 512 2318573 2318572 b0 :=
  rootSound 512 2318573 2318572 43 m9 c9 (by decide) (by decide) (by decide) pos9 s9

theorem gs1 : RowGood 1024 2318573 2318572 b1 :=
  growSound 512 2318573 2318572 _ gs0

theorem gs2 : RowGood 2048 2318573 2318572 b2 :=
  growSound 1024 2318573 2318572 _ gs1

theorem gs3 : RowGood 4096 2318573 2318572 b3 :=
  growSound 2048 2318573 2318572 _ gs2

theorem gs4 : RowGood 8192 2318573 2318572 b4 :=
  growSound 4096 2318573 2318572 _ gs3

theorem gs5 : RowGood 16384 2318573 2318572 b5 :=
  growSound 8192 2318573 2318572 _ gs4

set_option maxRecDepth 4096 in
theorem jOne : ¬(2^(2318573*(1+2318572)-1) ≡ 1 [MOD leafMod 2318573 (1+2318572)]) := by
  intro he
  have h := (pow2_iff (leafMod 2318573 (1+2318572)) (2318573*(1+2318572)-1) 68 (by decide)).mp he
  exact (by decide : pow2 (leafMod 2318573 (1+2318572)) 68 (2318573*(1+2318572)-1) ≠
    1 % leafMod 2318573 (1+2318572)) h

theorem zleaf (a j : Nat) (hs : startAt 31880372 16384 a = j)
    (h : ok j = false) : Good ok 31880372 16384 a 1 := goodOneNum ok 31880372 16384 a j hs h
theorem zjoin (a k l : Nat)
    (h0 : Good ok 31880372 16384 a k) (h1 : Good ok 31880372 16384 (a+k) l) :
    Good ok 31880372 16384 a (k+l) := goodCat h0 h1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem allBlocks : Good ok 31880372 16384 0 1946 := (zjoin 0 973 973 (zjoin 0 486 487 (zjoin 0 243 243 (zjoin 0 121 122 (zjoin 0 60 61 (zjoin 0 30 30 (zjoin 0 15 15 (zjoin 0 7 8 (zjoin 0 3 4 (zjoin 0 1 2 (zleaf 0 2 (by decide) k0.down) (zjoin 1 1 1 (zleaf 1 16386 (by decide) k1.down) (zleaf 2 32770 (by decide) k2.down))) (zjoin 3 2 2 (zjoin 3 1 1 (zleaf 3 49154 (by decide) k3.down) (zleaf 4 65538 (by decide) k4.down)) (zjoin 5 1 1 (zleaf 5 81922 (by decide) k5.down) (zleaf 6 98306 (by decide) k6.down)))) (zjoin 7 4 4 (zjoin 7 2 2 (zjoin 7 1 1 (zleaf 7 114690 (by decide) k7.down) (zleaf 8 131074 (by decide) k8.down)) (zjoin 9 1 1 (zleaf 9 147458 (by decide) k9.down) (zleaf 10 163842 (by decide) k10.down))) (zjoin 11 2 2 (zjoin 11 1 1 (zleaf 11 180226 (by decide) k11.down) (zleaf 12 196610 (by decide) k12.down)) (zjoin 13 1 1 (zleaf 13 212994 (by decide) k13.down) (zleaf 14 229378 (by decide) k14.down))))) (zjoin 15 7 8 (zjoin 15 3 4 (zjoin 15 1 2 (zleaf 15 245762 (by decide) k15.down) (zjoin 16 1 1 (zleaf 16 262146 (by decide) k16.down) (zleaf 17 278530 (by decide) k17.down))) (zjoin 18 2 2 (zjoin 18 1 1 (zleaf 18 294914 (by decide) k18.down) (zleaf 19 311298 (by decide) k19.down)) (zjoin 20 1 1 (zleaf 20 327682 (by decide) k20.down) (zleaf 21 344066 (by decide) k21.down)))) (zjoin 22 4 4 (zjoin 22 2 2 (zjoin 22 1 1 (zleaf 22 360450 (by decide) k22.down) (zleaf 23 376834 (by decide) k23.down)) (zjoin 24 1 1 (zleaf 24 393218 (by decide) k24.down) (zleaf 25 409602 (by decide) k25.down))) (zjoin 26 2 2 (zjoin 26 1 1 (zleaf 26 425986 (by decide) k26.down) (zleaf 27 442370 (by decide) k27.down)) (zjoin 28 1 1 (zleaf 28 458754 (by decide) k28.down) (zleaf 29 475138 (by decide) k29.down)))))) (zjoin 30 15 15 (zjoin 30 7 8 (zjoin 30 3 4 (zjoin 30 1 2 (zleaf 30 491522 (by decide) k30.down) (zjoin 31 1 1 (zleaf 31 507906 (by decide) k31.down) (zleaf 32 524290 (by decide) k32.down))) (zjoin 33 2 2 (zjoin 33 1 1 (zleaf 33 540674 (by decide) k33.down) (zleaf 34 557058 (by decide) k34.down)) (zjoin 35 1 1 (zleaf 35 573442 (by decide) k35.down) (zleaf 36 589826 (by decide) k36.down)))) (zjoin 37 4 4 (zjoin 37 2 2 (zjoin 37 1 1 (zleaf 37 606210 (by decide) k37.down) (zleaf 38 622594 (by decide) k38.down)) (zjoin 39 1 1 (zleaf 39 638978 (by decide) k39.down) (zleaf 40 655362 (by decide) k40.down))) (zjoin 41 2 2 (zjoin 41 1 1 (zleaf 41 671746 (by decide) k41.down) (zleaf 42 688130 (by decide) k42.down)) (zjoin 43 1 1 (zleaf 43 704514 (by decide) k43.down) (zleaf 44 720898 (by decide) k44.down))))) (zjoin 45 7 8 (zjoin 45 3 4 (zjoin 45 1 2 (zleaf 45 737282 (by decide) k45.down) (zjoin 46 1 1 (zleaf 46 753666 (by decide) k46.down) (zleaf 47 770050 (by decide) k47.down))) (zjoin 48 2 2 (zjoin 48 1 1 (zleaf 48 786434 (by decide) k48.down) (zleaf 49 802818 (by decide) k49.down)) (zjoin 50 1 1 (zleaf 50 819202 (by decide) k50.down) (zleaf 51 835586 (by decide) k51.down)))) (zjoin 52 4 4 (zjoin 52 2 2 (zjoin 52 1 1 (zleaf 52 851970 (by decide) k52.down) (zleaf 53 868354 (by decide) k53.down)) (zjoin 54 1 1 (zleaf 54 884738 (by decide) k54.down) (zleaf 55 901122 (by decide) k55.down))) (zjoin 56 2 2 (zjoin 56 1 1 (zleaf 56 917506 (by decide) k56.down) (zleaf 57 933890 (by decide) k57.down)) (zjoin 58 1 1 (zleaf 58 950274 (by decide) k58.down) (zleaf 59 966658 (by decide) k59.down))))))) (zjoin 60 30 31 (zjoin 60 15 15 (zjoin 60 7 8 (zjoin 60 3 4 (zjoin 60 1 2 (zleaf 60 983042 (by decide) k60.down) (zjoin 61 1 1 (zleaf 61 999426 (by decide) k61.down) (zleaf 62 1015810 (by decide) k62.down))) (zjoin 63 2 2 (zjoin 63 1 1 (zleaf 63 1032194 (by decide) k63.down) (zleaf 64 1048578 (by decide) k64.down)) (zjoin 65 1 1 (zleaf 65 1064962 (by decide) k65.down) (zleaf 66 1081346 (by decide) k66.down)))) (zjoin 67 4 4 (zjoin 67 2 2 (zjoin 67 1 1 (zleaf 67 1097730 (by decide) k67.down) (zleaf 68 1114114 (by decide) k68.down)) (zjoin 69 1 1 (zleaf 69 1130498 (by decide) k69.down) (zleaf 70 1146882 (by decide) k70.down))) (zjoin 71 2 2 (zjoin 71 1 1 (zleaf 71 1163266 (by decide) k71.down) (zleaf 72 1179650 (by decide) k72.down)) (zjoin 73 1 1 (zleaf 73 1196034 (by decide) k73.down) (zleaf 74 1212418 (by decide) k74.down))))) (zjoin 75 7 8 (zjoin 75 3 4 (zjoin 75 1 2 (zleaf 75 1228802 (by decide) k75.down) (zjoin 76 1 1 (zleaf 76 1245186 (by decide) k76.down) (zleaf 77 1261570 (by decide) k77.down))) (zjoin 78 2 2 (zjoin 78 1 1 (zleaf 78 1277954 (by decide) k78.down) (zleaf 79 1294338 (by decide) k79.down)) (zjoin 80 1 1 (zleaf 80 1310722 (by decide) k80.down) (zleaf 81 1327106 (by decide) k81.down)))) (zjoin 82 4 4 (zjoin 82 2 2 (zjoin 82 1 1 (zleaf 82 1343490 (by decide) k82.down) (zleaf 83 1359874 (by decide) k83.down)) (zjoin 84 1 1 (zleaf 84 1376258 (by decide) k84.down) (zleaf 85 1392642 (by decide) k85.down))) (zjoin 86 2 2 (zjoin 86 1 1 (zleaf 86 1409026 (by decide) k86.down) (zleaf 87 1425410 (by decide) k87.down)) (zjoin 88 1 1 (zleaf 88 1441794 (by decide) k88.down) (zleaf 89 1458178 (by decide) k89.down)))))) (zjoin 90 15 16 (zjoin 90 7 8 (zjoin 90 3 4 (zjoin 90 1 2 (zleaf 90 1474562 (by decide) k90.down) (zjoin 91 1 1 (zleaf 91 1490946 (by decide) k91.down) (zleaf 92 1507330 (by decide) k92.down))) (zjoin 93 2 2 (zjoin 93 1 1 (zleaf 93 1523714 (by decide) k93.down) (zleaf 94 1540098 (by decide) k94.down)) (zjoin 95 1 1 (zleaf 95 1556482 (by decide) k95.down) (zleaf 96 1572866 (by decide) k96.down)))) (zjoin 97 4 4 (zjoin 97 2 2 (zjoin 97 1 1 (zleaf 97 1589250 (by decide) k97.down) (zleaf 98 1605634 (by decide) k98.down)) (zjoin 99 1 1 (zleaf 99 1622018 (by decide) k99.down) (zleaf 100 1638402 (by decide) k100.down))) (zjoin 101 2 2 (zjoin 101 1 1 (zleaf 101 1654786 (by decide) k101.down) (zleaf 102 1671170 (by decide) k102.down)) (zjoin 103 1 1 (zleaf 103 1687554 (by decide) k103.down) (zleaf 104 1703938 (by decide) k104.down))))) (zjoin 105 8 8 (zjoin 105 4 4 (zjoin 105 2 2 (zjoin 105 1 1 (zleaf 105 1720322 (by decide) k105.down) (zleaf 106 1736706 (by decide) k106.down)) (zjoin 107 1 1 (zleaf 107 1753090 (by decide) k107.down) (zleaf 108 1769474 (by decide) k108.down))) (zjoin 109 2 2 (zjoin 109 1 1 (zleaf 109 1785858 (by decide) k109.down) (zleaf 110 1802242 (by decide) k110.down)) (zjoin 111 1 1 (zleaf 111 1818626 (by decide) k111.down) (zleaf 112 1835010 (by decide) k112.down)))) (zjoin 113 4 4 (zjoin 113 2 2 (zjoin 113 1 1 (zleaf 113 1851394 (by decide) k113.down) (zleaf 114 1867778 (by decide) k114.down)) (zjoin 115 1 1 (zleaf 115 1884162 (by decide) k115.down) (zleaf 116 1900546 (by decide) k116.down))) (zjoin 117 2 2 (zjoin 117 1 1 (zleaf 117 1916930 (by decide) k117.down) (zleaf 118 1933314 (by decide) k118.down)) (zjoin 119 1 1 (zleaf 119 1949698 (by decide) k119.down) (zleaf 120 1966082 (by decide) k120.down)))))))) (zjoin 121 61 61 (zjoin 121 30 31 (zjoin 121 15 15 (zjoin 121 7 8 (zjoin 121 3 4 (zjoin 121 1 2 (zleaf 121 1982466 (by decide) k121.down) (zjoin 122 1 1 (zleaf 122 1998850 (by decide) k122.down) (zleaf 123 2015234 (by decide) k123.down))) (zjoin 124 2 2 (zjoin 124 1 1 (zleaf 124 2031618 (by decide) k124.down) (zleaf 125 2048002 (by decide) k125.down)) (zjoin 126 1 1 (zleaf 126 2064386 (by decide) k126.down) (zleaf 127 2080770 (by decide) k127.down)))) (zjoin 128 4 4 (zjoin 128 2 2 (zjoin 128 1 1 (zleaf 128 2097154 (by decide) k128.down) (zleaf 129 2113538 (by decide) k129.down)) (zjoin 130 1 1 (zleaf 130 2129922 (by decide) k130.down) (zleaf 131 2146306 (by decide) k131.down))) (zjoin 132 2 2 (zjoin 132 1 1 (zleaf 132 2162690 (by decide) k132.down) (zleaf 133 2179074 (by decide) k133.down)) (zjoin 134 1 1 (zleaf 134 2195458 (by decide) k134.down) (zleaf 135 2211842 (by decide) k135.down))))) (zjoin 136 7 8 (zjoin 136 3 4 (zjoin 136 1 2 (zleaf 136 2228226 (by decide) k136.down) (zjoin 137 1 1 (zleaf 137 2244610 (by decide) k137.down) (zleaf 138 2260994 (by decide) k138.down))) (zjoin 139 2 2 (zjoin 139 1 1 (zleaf 139 2277378 (by decide) k139.down) (zleaf 140 2293762 (by decide) k140.down)) (zjoin 141 1 1 (zleaf 141 2310146 (by decide) k141.down) (zleaf 142 2326530 (by decide) k142.down)))) (zjoin 143 4 4 (zjoin 143 2 2 (zjoin 143 1 1 (zleaf 143 2342914 (by decide) k143.down) (zleaf 144 2359298 (by decide) k144.down)) (zjoin 145 1 1 (zleaf 145 2375682 (by decide) k145.down) (zleaf 146 2392066 (by decide) k146.down))) (zjoin 147 2 2 (zjoin 147 1 1 (zleaf 147 2408450 (by decide) k147.down) (zleaf 148 2424834 (by decide) k148.down)) (zjoin 149 1 1 (zleaf 149 2441218 (by decide) k149.down) (zleaf 150 2457602 (by decide) k150.down)))))) (zjoin 151 15 16 (zjoin 151 7 8 (zjoin 151 3 4 (zjoin 151 1 2 (zleaf 151 2473986 (by decide) k151.down) (zjoin 152 1 1 (zleaf 152 2490370 (by decide) k152.down) (zleaf 153 2506754 (by decide) k153.down))) (zjoin 154 2 2 (zjoin 154 1 1 (zleaf 154 2523138 (by decide) k154.down) (zleaf 155 2539522 (by decide) k155.down)) (zjoin 156 1 1 (zleaf 156 2555906 (by decide) k156.down) (zleaf 157 2572290 (by decide) k157.down)))) (zjoin 158 4 4 (zjoin 158 2 2 (zjoin 158 1 1 (zleaf 158 2588674 (by decide) k158.down) (zleaf 159 2605058 (by decide) k159.down)) (zjoin 160 1 1 (zleaf 160 2621442 (by decide) k160.down) (zleaf 161 2637826 (by decide) k161.down))) (zjoin 162 2 2 (zjoin 162 1 1 (zleaf 162 2654210 (by decide) k162.down) (zleaf 163 2670594 (by decide) k163.down)) (zjoin 164 1 1 (zleaf 164 2686978 (by decide) k164.down) (zleaf 165 2703362 (by decide) k165.down))))) (zjoin 166 8 8 (zjoin 166 4 4 (zjoin 166 2 2 (zjoin 166 1 1 (zleaf 166 2719746 (by decide) k166.down) (zleaf 167 2736130 (by decide) k167.down)) (zjoin 168 1 1 (zleaf 168 2752514 (by decide) k168.down) (zleaf 169 2768898 (by decide) k169.down))) (zjoin 170 2 2 (zjoin 170 1 1 (zleaf 170 2785282 (by decide) k170.down) (zleaf 171 2801666 (by decide) k171.down)) (zjoin 172 1 1 (zleaf 172 2818050 (by decide) k172.down) (zleaf 173 2834434 (by decide) k173.down)))) (zjoin 174 4 4 (zjoin 174 2 2 (zjoin 174 1 1 (zleaf 174 2850818 (by decide) k174.down) (zleaf 175 2867202 (by decide) k175.down)) (zjoin 176 1 1 (zleaf 176 2883586 (by decide) k176.down) (zleaf 177 2899970 (by decide) k177.down))) (zjoin 178 2 2 (zjoin 178 1 1 (zleaf 178 2916354 (by decide) k178.down) (zleaf 179 2932738 (by decide) k179.down)) (zjoin 180 1 1 (zleaf 180 2949122 (by decide) k180.down) (zleaf 181 2965506 (by decide) k181.down))))))) (zjoin 182 30 31 (zjoin 182 15 15 (zjoin 182 7 8 (zjoin 182 3 4 (zjoin 182 1 2 (zleaf 182 2981890 (by decide) k182.down) (zjoin 183 1 1 (zleaf 183 2998274 (by decide) k183.down) (zleaf 184 3014658 (by decide) k184.down))) (zjoin 185 2 2 (zjoin 185 1 1 (zleaf 185 3031042 (by decide) k185.down) (zleaf 186 3047426 (by decide) k186.down)) (zjoin 187 1 1 (zleaf 187 3063810 (by decide) k187.down) (zleaf 188 3080194 (by decide) k188.down)))) (zjoin 189 4 4 (zjoin 189 2 2 (zjoin 189 1 1 (zleaf 189 3096578 (by decide) k189.down) (zleaf 190 3112962 (by decide) k190.down)) (zjoin 191 1 1 (zleaf 191 3129346 (by decide) k191.down) (zleaf 192 3145730 (by decide) k192.down))) (zjoin 193 2 2 (zjoin 193 1 1 (zleaf 193 3162114 (by decide) k193.down) (zleaf 194 3178498 (by decide) k194.down)) (zjoin 195 1 1 (zleaf 195 3194882 (by decide) k195.down) (zleaf 196 3211266 (by decide) k196.down))))) (zjoin 197 7 8 (zjoin 197 3 4 (zjoin 197 1 2 (zleaf 197 3227650 (by decide) k197.down) (zjoin 198 1 1 (zleaf 198 3244034 (by decide) k198.down) (zleaf 199 3260418 (by decide) k199.down))) (zjoin 200 2 2 (zjoin 200 1 1 (zleaf 200 3276802 (by decide) k200.down) (zleaf 201 3293186 (by decide) k201.down)) (zjoin 202 1 1 (zleaf 202 3309570 (by decide) k202.down) (zleaf 203 3325954 (by decide) k203.down)))) (zjoin 204 4 4 (zjoin 204 2 2 (zjoin 204 1 1 (zleaf 204 3342338 (by decide) k204.down) (zleaf 205 3358722 (by decide) k205.down)) (zjoin 206 1 1 (zleaf 206 3375106 (by decide) k206.down) (zleaf 207 3391490 (by decide) k207.down))) (zjoin 208 2 2 (zjoin 208 1 1 (zleaf 208 3407874 (by decide) k208.down) (zleaf 209 3424258 (by decide) k209.down)) (zjoin 210 1 1 (zleaf 210 3440642 (by decide) k210.down) (zleaf 211 3457026 (by decide) k211.down)))))) (zjoin 212 15 16 (zjoin 212 7 8 (zjoin 212 3 4 (zjoin 212 1 2 (zleaf 212 3473410 (by decide) k212.down) (zjoin 213 1 1 (zleaf 213 3489794 (by decide) k213.down) (zleaf 214 3506178 (by decide) k214.down))) (zjoin 215 2 2 (zjoin 215 1 1 (zleaf 215 3522562 (by decide) k215.down) (zleaf 216 3538946 (by decide) k216.down)) (zjoin 217 1 1 (zleaf 217 3555330 (by decide) k217.down) (zleaf 218 3571714 (by decide) k218.down)))) (zjoin 219 4 4 (zjoin 219 2 2 (zjoin 219 1 1 (zleaf 219 3588098 (by decide) k219.down) (zleaf 220 3604482 (by decide) k220.down)) (zjoin 221 1 1 (zleaf 221 3620866 (by decide) k221.down) (zleaf 222 3637250 (by decide) k222.down))) (zjoin 223 2 2 (zjoin 223 1 1 (zleaf 223 3653634 (by decide) k223.down) (zleaf 224 3670018 (by decide) k224.down)) (zjoin 225 1 1 (zleaf 225 3686402 (by decide) k225.down) (zleaf 226 3702786 (by decide) k226.down))))) (zjoin 227 8 8 (zjoin 227 4 4 (zjoin 227 2 2 (zjoin 227 1 1 (zleaf 227 3719170 (by decide) k227.down) (zleaf 228 3735554 (by decide) k228.down)) (zjoin 229 1 1 (zleaf 229 3751938 (by decide) k229.down) (zleaf 230 3768322 (by decide) k230.down))) (zjoin 231 2 2 (zjoin 231 1 1 (zleaf 231 3784706 (by decide) k231.down) (zleaf 232 3801090 (by decide) k232.down)) (zjoin 233 1 1 (zleaf 233 3817474 (by decide) k233.down) (zleaf 234 3833858 (by decide) k234.down)))) (zjoin 235 4 4 (zjoin 235 2 2 (zjoin 235 1 1 (zleaf 235 3850242 (by decide) k235.down) (zleaf 236 3866626 (by decide) k236.down)) (zjoin 237 1 1 (zleaf 237 3883010 (by decide) k237.down) (zleaf 238 3899394 (by decide) k238.down))) (zjoin 239 2 2 (zjoin 239 1 1 (zleaf 239 3915778 (by decide) k239.down) (zleaf 240 3932162 (by decide) k240.down)) (zjoin 241 1 1 (zleaf 241 3948546 (by decide) k241.down) (zleaf 242 3964930 (by decide) k242.down))))))))) (zjoin 243 121 122 (zjoin 243 60 61 (zjoin 243 30 30 (zjoin 243 15 15 (zjoin 243 7 8 (zjoin 243 3 4 (zjoin 243 1 2 (zleaf 243 3981314 (by decide) k243.down) (zjoin 244 1 1 (zleaf 244 3997698 (by decide) k244.down) (zleaf 245 4014082 (by decide) k245.down))) (zjoin 246 2 2 (zjoin 246 1 1 (zleaf 246 4030466 (by decide) k246.down) (zleaf 247 4046850 (by decide) k247.down)) (zjoin 248 1 1 (zleaf 248 4063234 (by decide) k248.down) (zleaf 249 4079618 (by decide) k249.down)))) (zjoin 250 4 4 (zjoin 250 2 2 (zjoin 250 1 1 (zleaf 250 4096002 (by decide) k250.down) (zleaf 251 4112386 (by decide) k251.down)) (zjoin 252 1 1 (zleaf 252 4128770 (by decide) k252.down) (zleaf 253 4145154 (by decide) k253.down))) (zjoin 254 2 2 (zjoin 254 1 1 (zleaf 254 4161538 (by decide) k254.down) (zleaf 255 4177922 (by decide) k255.down)) (zjoin 256 1 1 (zleaf 256 4194306 (by decide) k256.down) (zleaf 257 4210690 (by decide) k257.down))))) (zjoin 258 7 8 (zjoin 258 3 4 (zjoin 258 1 2 (zleaf 258 4227074 (by decide) k258.down) (zjoin 259 1 1 (zleaf 259 4243458 (by decide) k259.down) (zleaf 260 4259842 (by decide) k260.down))) (zjoin 261 2 2 (zjoin 261 1 1 (zleaf 261 4276226 (by decide) k261.down) (zleaf 262 4292610 (by decide) k262.down)) (zjoin 263 1 1 (zleaf 263 4308994 (by decide) k263.down) (zleaf 264 4325378 (by decide) k264.down)))) (zjoin 265 4 4 (zjoin 265 2 2 (zjoin 265 1 1 (zleaf 265 4341762 (by decide) k265.down) (zleaf 266 4358146 (by decide) k266.down)) (zjoin 267 1 1 (zleaf 267 4374530 (by decide) k267.down) (zleaf 268 4390914 (by decide) k268.down))) (zjoin 269 2 2 (zjoin 269 1 1 (zleaf 269 4407298 (by decide) k269.down) (zleaf 270 4423682 (by decide) k270.down)) (zjoin 271 1 1 (zleaf 271 4440066 (by decide) k271.down) (zleaf 272 4456450 (by decide) k272.down)))))) (zjoin 273 15 15 (zjoin 273 7 8 (zjoin 273 3 4 (zjoin 273 1 2 (zleaf 273 4472834 (by decide) k273.down) (zjoin 274 1 1 (zleaf 274 4489218 (by decide) k274.down) (zleaf 275 4505602 (by decide) k275.down))) (zjoin 276 2 2 (zjoin 276 1 1 (zleaf 276 4521986 (by decide) k276.down) (zleaf 277 4538370 (by decide) k277.down)) (zjoin 278 1 1 (zleaf 278 4554754 (by decide) k278.down) (zleaf 279 4571138 (by decide) k279.down)))) (zjoin 280 4 4 (zjoin 280 2 2 (zjoin 280 1 1 (zleaf 280 4587522 (by decide) k280.down) (zleaf 281 4603906 (by decide) k281.down)) (zjoin 282 1 1 (zleaf 282 4620290 (by decide) k282.down) (zleaf 283 4636674 (by decide) k283.down))) (zjoin 284 2 2 (zjoin 284 1 1 (zleaf 284 4653058 (by decide) k284.down) (zleaf 285 4669442 (by decide) k285.down)) (zjoin 286 1 1 (zleaf 286 4685826 (by decide) k286.down) (zleaf 287 4702210 (by decide) k287.down))))) (zjoin 288 7 8 (zjoin 288 3 4 (zjoin 288 1 2 (zleaf 288 4718594 (by decide) k288.down) (zjoin 289 1 1 (zleaf 289 4734978 (by decide) k289.down) (zleaf 290 4751362 (by decide) k290.down))) (zjoin 291 2 2 (zjoin 291 1 1 (zleaf 291 4767746 (by decide) k291.down) (zleaf 292 4784130 (by decide) k292.down)) (zjoin 293 1 1 (zleaf 293 4800514 (by decide) k293.down) (zleaf 294 4816898 (by decide) k294.down)))) (zjoin 295 4 4 (zjoin 295 2 2 (zjoin 295 1 1 (zleaf 295 4833282 (by decide) k295.down) (zleaf 296 4849666 (by decide) k296.down)) (zjoin 297 1 1 (zleaf 297 4866050 (by decide) k297.down) (zleaf 298 4882434 (by decide) k298.down))) (zjoin 299 2 2 (zjoin 299 1 1 (zleaf 299 4898818 (by decide) k299.down) (zleaf 300 4915202 (by decide) k300.down)) (zjoin 301 1 1 (zleaf 301 4931586 (by decide) k301.down) (zleaf 302 4947970 (by decide) k302.down))))))) (zjoin 303 30 31 (zjoin 303 15 15 (zjoin 303 7 8 (zjoin 303 3 4 (zjoin 303 1 2 (zleaf 303 4964354 (by decide) k303.down) (zjoin 304 1 1 (zleaf 304 4980738 (by decide) k304.down) (zleaf 305 4997122 (by decide) k305.down))) (zjoin 306 2 2 (zjoin 306 1 1 (zleaf 306 5013506 (by decide) k306.down) (zleaf 307 5029890 (by decide) k307.down)) (zjoin 308 1 1 (zleaf 308 5046274 (by decide) k308.down) (zleaf 309 5062658 (by decide) k309.down)))) (zjoin 310 4 4 (zjoin 310 2 2 (zjoin 310 1 1 (zleaf 310 5079042 (by decide) k310.down) (zleaf 311 5095426 (by decide) k311.down)) (zjoin 312 1 1 (zleaf 312 5111810 (by decide) k312.down) (zleaf 313 5128194 (by decide) k313.down))) (zjoin 314 2 2 (zjoin 314 1 1 (zleaf 314 5144578 (by decide) k314.down) (zleaf 315 5160962 (by decide) k315.down)) (zjoin 316 1 1 (zleaf 316 5177346 (by decide) k316.down) (zleaf 317 5193730 (by decide) k317.down))))) (zjoin 318 7 8 (zjoin 318 3 4 (zjoin 318 1 2 (zleaf 318 5210114 (by decide) k318.down) (zjoin 319 1 1 (zleaf 319 5226498 (by decide) k319.down) (zleaf 320 5242882 (by decide) k320.down))) (zjoin 321 2 2 (zjoin 321 1 1 (zleaf 321 5259266 (by decide) k321.down) (zleaf 322 5275650 (by decide) k322.down)) (zjoin 323 1 1 (zleaf 323 5292034 (by decide) k323.down) (zleaf 324 5308418 (by decide) k324.down)))) (zjoin 325 4 4 (zjoin 325 2 2 (zjoin 325 1 1 (zleaf 325 5324802 (by decide) k325.down) (zleaf 326 5341186 (by decide) k326.down)) (zjoin 327 1 1 (zleaf 327 5357570 (by decide) k327.down) (zleaf 328 5373954 (by decide) k328.down))) (zjoin 329 2 2 (zjoin 329 1 1 (zleaf 329 5390338 (by decide) k329.down) (zleaf 330 5406722 (by decide) k330.down)) (zjoin 331 1 1 (zleaf 331 5423106 (by decide) k331.down) (zleaf 332 5439490 (by decide) k332.down)))))) (zjoin 333 15 16 (zjoin 333 7 8 (zjoin 333 3 4 (zjoin 333 1 2 (zleaf 333 5455874 (by decide) k333.down) (zjoin 334 1 1 (zleaf 334 5472258 (by decide) k334.down) (zleaf 335 5488642 (by decide) k335.down))) (zjoin 336 2 2 (zjoin 336 1 1 (zleaf 336 5505026 (by decide) k336.down) (zleaf 337 5521410 (by decide) k337.down)) (zjoin 338 1 1 (zleaf 338 5537794 (by decide) k338.down) (zleaf 339 5554178 (by decide) k339.down)))) (zjoin 340 4 4 (zjoin 340 2 2 (zjoin 340 1 1 (zleaf 340 5570562 (by decide) k340.down) (zleaf 341 5586946 (by decide) k341.down)) (zjoin 342 1 1 (zleaf 342 5603330 (by decide) k342.down) (zleaf 343 5619714 (by decide) k343.down))) (zjoin 344 2 2 (zjoin 344 1 1 (zleaf 344 5636098 (by decide) k344.down) (zleaf 345 5652482 (by decide) k345.down)) (zjoin 346 1 1 (zleaf 346 5668866 (by decide) k346.down) (zleaf 347 5685250 (by decide) k347.down))))) (zjoin 348 8 8 (zjoin 348 4 4 (zjoin 348 2 2 (zjoin 348 1 1 (zleaf 348 5701634 (by decide) k348.down) (zleaf 349 5718018 (by decide) k349.down)) (zjoin 350 1 1 (zleaf 350 5734402 (by decide) k350.down) (zleaf 351 5750786 (by decide) k351.down))) (zjoin 352 2 2 (zjoin 352 1 1 (zleaf 352 5767170 (by decide) k352.down) (zleaf 353 5783554 (by decide) k353.down)) (zjoin 354 1 1 (zleaf 354 5799938 (by decide) k354.down) (zleaf 355 5816322 (by decide) k355.down)))) (zjoin 356 4 4 (zjoin 356 2 2 (zjoin 356 1 1 (zleaf 356 5832706 (by decide) k356.down) (zleaf 357 5849090 (by decide) k357.down)) (zjoin 358 1 1 (zleaf 358 5865474 (by decide) k358.down) (zleaf 359 5881858 (by decide) k359.down))) (zjoin 360 2 2 (zjoin 360 1 1 (zleaf 360 5898242 (by decide) k360.down) (zleaf 361 5914626 (by decide) k361.down)) (zjoin 362 1 1 (zleaf 362 5931010 (by decide) k362.down) (zleaf 363 5947394 (by decide) k363.down)))))))) (zjoin 364 61 61 (zjoin 364 30 31 (zjoin 364 15 15 (zjoin 364 7 8 (zjoin 364 3 4 (zjoin 364 1 2 (zleaf 364 5963778 (by decide) k364.down) (zjoin 365 1 1 (zleaf 365 5980162 (by decide) k365.down) (zleaf 366 5996546 (by decide) k366.down))) (zjoin 367 2 2 (zjoin 367 1 1 (zleaf 367 6012930 (by decide) k367.down) (zleaf 368 6029314 (by decide) k368.down)) (zjoin 369 1 1 (zleaf 369 6045698 (by decide) k369.down) (zleaf 370 6062082 (by decide) k370.down)))) (zjoin 371 4 4 (zjoin 371 2 2 (zjoin 371 1 1 (zleaf 371 6078466 (by decide) k371.down) (zleaf 372 6094850 (by decide) k372.down)) (zjoin 373 1 1 (zleaf 373 6111234 (by decide) k373.down) (zleaf 374 6127618 (by decide) k374.down))) (zjoin 375 2 2 (zjoin 375 1 1 (zleaf 375 6144002 (by decide) k375.down) (zleaf 376 6160386 (by decide) k376.down)) (zjoin 377 1 1 (zleaf 377 6176770 (by decide) k377.down) (zleaf 378 6193154 (by decide) k378.down))))) (zjoin 379 7 8 (zjoin 379 3 4 (zjoin 379 1 2 (zleaf 379 6209538 (by decide) k379.down) (zjoin 380 1 1 (zleaf 380 6225922 (by decide) k380.down) (zleaf 381 6242306 (by decide) k381.down))) (zjoin 382 2 2 (zjoin 382 1 1 (zleaf 382 6258690 (by decide) k382.down) (zleaf 383 6275074 (by decide) k383.down)) (zjoin 384 1 1 (zleaf 384 6291458 (by decide) k384.down) (zleaf 385 6307842 (by decide) k385.down)))) (zjoin 386 4 4 (zjoin 386 2 2 (zjoin 386 1 1 (zleaf 386 6324226 (by decide) k386.down) (zleaf 387 6340610 (by decide) k387.down)) (zjoin 388 1 1 (zleaf 388 6356994 (by decide) k388.down) (zleaf 389 6373378 (by decide) k389.down))) (zjoin 390 2 2 (zjoin 390 1 1 (zleaf 390 6389762 (by decide) k390.down) (zleaf 391 6406146 (by decide) k391.down)) (zjoin 392 1 1 (zleaf 392 6422530 (by decide) k392.down) (zleaf 393 6438914 (by decide) k393.down)))))) (zjoin 394 15 16 (zjoin 394 7 8 (zjoin 394 3 4 (zjoin 394 1 2 (zleaf 394 6455298 (by decide) k394.down) (zjoin 395 1 1 (zleaf 395 6471682 (by decide) k395.down) (zleaf 396 6488066 (by decide) k396.down))) (zjoin 397 2 2 (zjoin 397 1 1 (zleaf 397 6504450 (by decide) k397.down) (zleaf 398 6520834 (by decide) k398.down)) (zjoin 399 1 1 (zleaf 399 6537218 (by decide) k399.down) (zleaf 400 6553602 (by decide) k400.down)))) (zjoin 401 4 4 (zjoin 401 2 2 (zjoin 401 1 1 (zleaf 401 6569986 (by decide) k401.down) (zleaf 402 6586370 (by decide) k402.down)) (zjoin 403 1 1 (zleaf 403 6602754 (by decide) k403.down) (zleaf 404 6619138 (by decide) k404.down))) (zjoin 405 2 2 (zjoin 405 1 1 (zleaf 405 6635522 (by decide) k405.down) (zleaf 406 6651906 (by decide) k406.down)) (zjoin 407 1 1 (zleaf 407 6668290 (by decide) k407.down) (zleaf 408 6684674 (by decide) k408.down))))) (zjoin 409 8 8 (zjoin 409 4 4 (zjoin 409 2 2 (zjoin 409 1 1 (zleaf 409 6701058 (by decide) k409.down) (zleaf 410 6717442 (by decide) k410.down)) (zjoin 411 1 1 (zleaf 411 6733826 (by decide) k411.down) (zleaf 412 6750210 (by decide) k412.down))) (zjoin 413 2 2 (zjoin 413 1 1 (zleaf 413 6766594 (by decide) k413.down) (zleaf 414 6782978 (by decide) k414.down)) (zjoin 415 1 1 (zleaf 415 6799362 (by decide) k415.down) (zleaf 416 6815746 (by decide) k416.down)))) (zjoin 417 4 4 (zjoin 417 2 2 (zjoin 417 1 1 (zleaf 417 6832130 (by decide) k417.down) (zleaf 418 6848514 (by decide) k418.down)) (zjoin 419 1 1 (zleaf 419 6864898 (by decide) k419.down) (zleaf 420 6881282 (by decide) k420.down))) (zjoin 421 2 2 (zjoin 421 1 1 (zleaf 421 6897666 (by decide) k421.down) (zleaf 422 6914050 (by decide) k422.down)) (zjoin 423 1 1 (zleaf 423 6930434 (by decide) k423.down) (zleaf 424 6946818 (by decide) k424.down))))))) (zjoin 425 30 31 (zjoin 425 15 15 (zjoin 425 7 8 (zjoin 425 3 4 (zjoin 425 1 2 (zleaf 425 6963202 (by decide) k425.down) (zjoin 426 1 1 (zleaf 426 6979586 (by decide) k426.down) (zleaf 427 6995970 (by decide) k427.down))) (zjoin 428 2 2 (zjoin 428 1 1 (zleaf 428 7012354 (by decide) k428.down) (zleaf 429 7028738 (by decide) k429.down)) (zjoin 430 1 1 (zleaf 430 7045122 (by decide) k430.down) (zleaf 431 7061506 (by decide) k431.down)))) (zjoin 432 4 4 (zjoin 432 2 2 (zjoin 432 1 1 (zleaf 432 7077890 (by decide) k432.down) (zleaf 433 7094274 (by decide) k433.down)) (zjoin 434 1 1 (zleaf 434 7110658 (by decide) k434.down) (zleaf 435 7127042 (by decide) k435.down))) (zjoin 436 2 2 (zjoin 436 1 1 (zleaf 436 7143426 (by decide) k436.down) (zleaf 437 7159810 (by decide) k437.down)) (zjoin 438 1 1 (zleaf 438 7176194 (by decide) k438.down) (zleaf 439 7192578 (by decide) k439.down))))) (zjoin 440 7 8 (zjoin 440 3 4 (zjoin 440 1 2 (zleaf 440 7208962 (by decide) k440.down) (zjoin 441 1 1 (zleaf 441 7225346 (by decide) k441.down) (zleaf 442 7241730 (by decide) k442.down))) (zjoin 443 2 2 (zjoin 443 1 1 (zleaf 443 7258114 (by decide) k443.down) (zleaf 444 7274498 (by decide) k444.down)) (zjoin 445 1 1 (zleaf 445 7290882 (by decide) k445.down) (zleaf 446 7307266 (by decide) k446.down)))) (zjoin 447 4 4 (zjoin 447 2 2 (zjoin 447 1 1 (zleaf 447 7323650 (by decide) k447.down) (zleaf 448 7340034 (by decide) k448.down)) (zjoin 449 1 1 (zleaf 449 7356418 (by decide) k449.down) (zleaf 450 7372802 (by decide) k450.down))) (zjoin 451 2 2 (zjoin 451 1 1 (zleaf 451 7389186 (by decide) k451.down) (zleaf 452 7405570 (by decide) k452.down)) (zjoin 453 1 1 (zleaf 453 7421954 (by decide) k453.down) (zleaf 454 7438338 (by decide) k454.down)))))) (zjoin 455 15 16 (zjoin 455 7 8 (zjoin 455 3 4 (zjoin 455 1 2 (zleaf 455 7454722 (by decide) k455.down) (zjoin 456 1 1 (zleaf 456 7471106 (by decide) k456.down) (zleaf 457 7487490 (by decide) k457.down))) (zjoin 458 2 2 (zjoin 458 1 1 (zleaf 458 7503874 (by decide) k458.down) (zleaf 459 7520258 (by decide) k459.down)) (zjoin 460 1 1 (zleaf 460 7536642 (by decide) k460.down) (zleaf 461 7553026 (by decide) k461.down)))) (zjoin 462 4 4 (zjoin 462 2 2 (zjoin 462 1 1 (zleaf 462 7569410 (by decide) k462.down) (zleaf 463 7585794 (by decide) k463.down)) (zjoin 464 1 1 (zleaf 464 7602178 (by decide) k464.down) (zleaf 465 7618562 (by decide) k465.down))) (zjoin 466 2 2 (zjoin 466 1 1 (zleaf 466 7634946 (by decide) k466.down) (zleaf 467 7651330 (by decide) k467.down)) (zjoin 468 1 1 (zleaf 468 7667714 (by decide) k468.down) (zleaf 469 7684098 (by decide) k469.down))))) (zjoin 470 8 8 (zjoin 470 4 4 (zjoin 470 2 2 (zjoin 470 1 1 (zleaf 470 7700482 (by decide) k470.down) (zleaf 471 7716866 (by decide) k471.down)) (zjoin 472 1 1 (zleaf 472 7733250 (by decide) k472.down) (zleaf 473 7749634 (by decide) k473.down))) (zjoin 474 2 2 (zjoin 474 1 1 (zleaf 474 7766018 (by decide) k474.down) (zleaf 475 7782402 (by decide) k475.down)) (zjoin 476 1 1 (zleaf 476 7798786 (by decide) k476.down) (zleaf 477 7815170 (by decide) k477.down)))) (zjoin 478 4 4 (zjoin 478 2 2 (zjoin 478 1 1 (zleaf 478 7831554 (by decide) k478.down) (zleaf 479 7847938 (by decide) k479.down)) (zjoin 480 1 1 (zleaf 480 7864322 (by decide) k480.down) (zleaf 481 7880706 (by decide) k481.down))) (zjoin 482 2 2 (zjoin 482 1 1 (zleaf 482 7897090 (by decide) k482.down) (zleaf 483 7913474 (by decide) k483.down)) (zjoin 484 1 1 (zleaf 484 7929858 (by decide) k484.down) (zleaf 485 7946242 (by decide) k485.down)))))))))) (zjoin 486 243 244 (zjoin 486 121 122 (zjoin 486 60 61 (zjoin 486 30 30 (zjoin 486 15 15 (zjoin 486 7 8 (zjoin 486 3 4 (zjoin 486 1 2 (zleaf 486 7962626 (by decide) k486.down) (zjoin 487 1 1 (zleaf 487 7979010 (by decide) k487.down) (zleaf 488 7995394 (by decide) k488.down))) (zjoin 489 2 2 (zjoin 489 1 1 (zleaf 489 8011778 (by decide) k489.down) (zleaf 490 8028162 (by decide) k490.down)) (zjoin 491 1 1 (zleaf 491 8044546 (by decide) k491.down) (zleaf 492 8060930 (by decide) k492.down)))) (zjoin 493 4 4 (zjoin 493 2 2 (zjoin 493 1 1 (zleaf 493 8077314 (by decide) k493.down) (zleaf 494 8093698 (by decide) k494.down)) (zjoin 495 1 1 (zleaf 495 8110082 (by decide) k495.down) (zleaf 496 8126466 (by decide) k496.down))) (zjoin 497 2 2 (zjoin 497 1 1 (zleaf 497 8142850 (by decide) k497.down) (zleaf 498 8159234 (by decide) k498.down)) (zjoin 499 1 1 (zleaf 499 8175618 (by decide) k499.down) (zleaf 500 8192002 (by decide) k500.down))))) (zjoin 501 7 8 (zjoin 501 3 4 (zjoin 501 1 2 (zleaf 501 8208386 (by decide) k501.down) (zjoin 502 1 1 (zleaf 502 8224770 (by decide) k502.down) (zleaf 503 8241154 (by decide) k503.down))) (zjoin 504 2 2 (zjoin 504 1 1 (zleaf 504 8257538 (by decide) k504.down) (zleaf 505 8273922 (by decide) k505.down)) (zjoin 506 1 1 (zleaf 506 8290306 (by decide) k506.down) (zleaf 507 8306690 (by decide) k507.down)))) (zjoin 508 4 4 (zjoin 508 2 2 (zjoin 508 1 1 (zleaf 508 8323074 (by decide) k508.down) (zleaf 509 8339458 (by decide) k509.down)) (zjoin 510 1 1 (zleaf 510 8355842 (by decide) k510.down) (zleaf 511 8372226 (by decide) k511.down))) (zjoin 512 2 2 (zjoin 512 1 1 (zleaf 512 8388610 (by decide) k512.down) (zleaf 513 8404994 (by decide) k513.down)) (zjoin 514 1 1 (zleaf 514 8421378 (by decide) k514.down) (zleaf 515 8437762 (by decide) k515.down)))))) (zjoin 516 15 15 (zjoin 516 7 8 (zjoin 516 3 4 (zjoin 516 1 2 (zleaf 516 8454146 (by decide) k516.down) (zjoin 517 1 1 (zleaf 517 8470530 (by decide) k517.down) (zleaf 518 8486914 (by decide) k518.down))) (zjoin 519 2 2 (zjoin 519 1 1 (zleaf 519 8503298 (by decide) k519.down) (zleaf 520 8519682 (by decide) k520.down)) (zjoin 521 1 1 (zleaf 521 8536066 (by decide) k521.down) (zleaf 522 8552450 (by decide) k522.down)))) (zjoin 523 4 4 (zjoin 523 2 2 (zjoin 523 1 1 (zleaf 523 8568834 (by decide) k523.down) (zleaf 524 8585218 (by decide) k524.down)) (zjoin 525 1 1 (zleaf 525 8601602 (by decide) k525.down) (zleaf 526 8617986 (by decide) k526.down))) (zjoin 527 2 2 (zjoin 527 1 1 (zleaf 527 8634370 (by decide) k527.down) (zleaf 528 8650754 (by decide) k528.down)) (zjoin 529 1 1 (zleaf 529 8667138 (by decide) k529.down) (zleaf 530 8683522 (by decide) k530.down))))) (zjoin 531 7 8 (zjoin 531 3 4 (zjoin 531 1 2 (zleaf 531 8699906 (by decide) k531.down) (zjoin 532 1 1 (zleaf 532 8716290 (by decide) k532.down) (zleaf 533 8732674 (by decide) k533.down))) (zjoin 534 2 2 (zjoin 534 1 1 (zleaf 534 8749058 (by decide) k534.down) (zleaf 535 8765442 (by decide) k535.down)) (zjoin 536 1 1 (zleaf 536 8781826 (by decide) k536.down) (zleaf 537 8798210 (by decide) k537.down)))) (zjoin 538 4 4 (zjoin 538 2 2 (zjoin 538 1 1 (zleaf 538 8814594 (by decide) k538.down) (zleaf 539 8830978 (by decide) k539.down)) (zjoin 540 1 1 (zleaf 540 8847362 (by decide) k540.down) (zleaf 541 8863746 (by decide) k541.down))) (zjoin 542 2 2 (zjoin 542 1 1 (zleaf 542 8880130 (by decide) k542.down) (zleaf 543 8896514 (by decide) k543.down)) (zjoin 544 1 1 (zleaf 544 8912898 (by decide) k544.down) (zleaf 545 8929282 (by decide) k545.down))))))) (zjoin 546 30 31 (zjoin 546 15 15 (zjoin 546 7 8 (zjoin 546 3 4 (zjoin 546 1 2 (zleaf 546 8945666 (by decide) k546.down) (zjoin 547 1 1 (zleaf 547 8962050 (by decide) k547.down) (zleaf 548 8978434 (by decide) k548.down))) (zjoin 549 2 2 (zjoin 549 1 1 (zleaf 549 8994818 (by decide) k549.down) (zleaf 550 9011202 (by decide) k550.down)) (zjoin 551 1 1 (zleaf 551 9027586 (by decide) k551.down) (zleaf 552 9043970 (by decide) k552.down)))) (zjoin 553 4 4 (zjoin 553 2 2 (zjoin 553 1 1 (zleaf 553 9060354 (by decide) k553.down) (zleaf 554 9076738 (by decide) k554.down)) (zjoin 555 1 1 (zleaf 555 9093122 (by decide) k555.down) (zleaf 556 9109506 (by decide) k556.down))) (zjoin 557 2 2 (zjoin 557 1 1 (zleaf 557 9125890 (by decide) k557.down) (zleaf 558 9142274 (by decide) k558.down)) (zjoin 559 1 1 (zleaf 559 9158658 (by decide) k559.down) (zleaf 560 9175042 (by decide) k560.down))))) (zjoin 561 7 8 (zjoin 561 3 4 (zjoin 561 1 2 (zleaf 561 9191426 (by decide) k561.down) (zjoin 562 1 1 (zleaf 562 9207810 (by decide) k562.down) (zleaf 563 9224194 (by decide) k563.down))) (zjoin 564 2 2 (zjoin 564 1 1 (zleaf 564 9240578 (by decide) k564.down) (zleaf 565 9256962 (by decide) k565.down)) (zjoin 566 1 1 (zleaf 566 9273346 (by decide) k566.down) (zleaf 567 9289730 (by decide) k567.down)))) (zjoin 568 4 4 (zjoin 568 2 2 (zjoin 568 1 1 (zleaf 568 9306114 (by decide) k568.down) (zleaf 569 9322498 (by decide) k569.down)) (zjoin 570 1 1 (zleaf 570 9338882 (by decide) k570.down) (zleaf 571 9355266 (by decide) k571.down))) (zjoin 572 2 2 (zjoin 572 1 1 (zleaf 572 9371650 (by decide) k572.down) (zleaf 573 9388034 (by decide) k573.down)) (zjoin 574 1 1 (zleaf 574 9404418 (by decide) k574.down) (zleaf 575 9420802 (by decide) k575.down)))))) (zjoin 576 15 16 (zjoin 576 7 8 (zjoin 576 3 4 (zjoin 576 1 2 (zleaf 576 9437186 (by decide) k576.down) (zjoin 577 1 1 (zleaf 577 9453570 (by decide) k577.down) (zleaf 578 9469954 (by decide) k578.down))) (zjoin 579 2 2 (zjoin 579 1 1 (zleaf 579 9486338 (by decide) k579.down) (zleaf 580 9502722 (by decide) k580.down)) (zjoin 581 1 1 (zleaf 581 9519106 (by decide) k581.down) (zleaf 582 9535490 (by decide) k582.down)))) (zjoin 583 4 4 (zjoin 583 2 2 (zjoin 583 1 1 (zleaf 583 9551874 (by decide) k583.down) (zleaf 584 9568258 (by decide) k584.down)) (zjoin 585 1 1 (zleaf 585 9584642 (by decide) k585.down) (zleaf 586 9601026 (by decide) k586.down))) (zjoin 587 2 2 (zjoin 587 1 1 (zleaf 587 9617410 (by decide) k587.down) (zleaf 588 9633794 (by decide) k588.down)) (zjoin 589 1 1 (zleaf 589 9650178 (by decide) k589.down) (zleaf 590 9666562 (by decide) k590.down))))) (zjoin 591 8 8 (zjoin 591 4 4 (zjoin 591 2 2 (zjoin 591 1 1 (zleaf 591 9682946 (by decide) k591.down) (zleaf 592 9699330 (by decide) k592.down)) (zjoin 593 1 1 (zleaf 593 9715714 (by decide) k593.down) (zleaf 594 9732098 (by decide) k594.down))) (zjoin 595 2 2 (zjoin 595 1 1 (zleaf 595 9748482 (by decide) k595.down) (zleaf 596 9764866 (by decide) k596.down)) (zjoin 597 1 1 (zleaf 597 9781250 (by decide) k597.down) (zleaf 598 9797634 (by decide) k598.down)))) (zjoin 599 4 4 (zjoin 599 2 2 (zjoin 599 1 1 (zleaf 599 9814018 (by decide) k599.down) (zleaf 600 9830402 (by decide) k600.down)) (zjoin 601 1 1 (zleaf 601 9846786 (by decide) k601.down) (zleaf 602 9863170 (by decide) k602.down))) (zjoin 603 2 2 (zjoin 603 1 1 (zleaf 603 9879554 (by decide) k603.down) (zleaf 604 9895938 (by decide) k604.down)) (zjoin 605 1 1 (zleaf 605 9912322 (by decide) k605.down) (zleaf 606 9928706 (by decide) k606.down)))))))) (zjoin 607 61 61 (zjoin 607 30 31 (zjoin 607 15 15 (zjoin 607 7 8 (zjoin 607 3 4 (zjoin 607 1 2 (zleaf 607 9945090 (by decide) k607.down) (zjoin 608 1 1 (zleaf 608 9961474 (by decide) k608.down) (zleaf 609 9977858 (by decide) k609.down))) (zjoin 610 2 2 (zjoin 610 1 1 (zleaf 610 9994242 (by decide) k610.down) (zleaf 611 10010626 (by decide) k611.down)) (zjoin 612 1 1 (zleaf 612 10027010 (by decide) k612.down) (zleaf 613 10043394 (by decide) k613.down)))) (zjoin 614 4 4 (zjoin 614 2 2 (zjoin 614 1 1 (zleaf 614 10059778 (by decide) k614.down) (zleaf 615 10076162 (by decide) k615.down)) (zjoin 616 1 1 (zleaf 616 10092546 (by decide) k616.down) (zleaf 617 10108930 (by decide) k617.down))) (zjoin 618 2 2 (zjoin 618 1 1 (zleaf 618 10125314 (by decide) k618.down) (zleaf 619 10141698 (by decide) k619.down)) (zjoin 620 1 1 (zleaf 620 10158082 (by decide) k620.down) (zleaf 621 10174466 (by decide) k621.down))))) (zjoin 622 7 8 (zjoin 622 3 4 (zjoin 622 1 2 (zleaf 622 10190850 (by decide) k622.down) (zjoin 623 1 1 (zleaf 623 10207234 (by decide) k623.down) (zleaf 624 10223618 (by decide) k624.down))) (zjoin 625 2 2 (zjoin 625 1 1 (zleaf 625 10240002 (by decide) k625.down) (zleaf 626 10256386 (by decide) k626.down)) (zjoin 627 1 1 (zleaf 627 10272770 (by decide) k627.down) (zleaf 628 10289154 (by decide) k628.down)))) (zjoin 629 4 4 (zjoin 629 2 2 (zjoin 629 1 1 (zleaf 629 10305538 (by decide) k629.down) (zleaf 630 10321922 (by decide) k630.down)) (zjoin 631 1 1 (zleaf 631 10338306 (by decide) k631.down) (zleaf 632 10354690 (by decide) k632.down))) (zjoin 633 2 2 (zjoin 633 1 1 (zleaf 633 10371074 (by decide) k633.down) (zleaf 634 10387458 (by decide) k634.down)) (zjoin 635 1 1 (zleaf 635 10403842 (by decide) k635.down) (zleaf 636 10420226 (by decide) k636.down)))))) (zjoin 637 15 16 (zjoin 637 7 8 (zjoin 637 3 4 (zjoin 637 1 2 (zleaf 637 10436610 (by decide) k637.down) (zjoin 638 1 1 (zleaf 638 10452994 (by decide) k638.down) (zleaf 639 10469378 (by decide) k639.down))) (zjoin 640 2 2 (zjoin 640 1 1 (zleaf 640 10485762 (by decide) k640.down) (zleaf 641 10502146 (by decide) k641.down)) (zjoin 642 1 1 (zleaf 642 10518530 (by decide) k642.down) (zleaf 643 10534914 (by decide) k643.down)))) (zjoin 644 4 4 (zjoin 644 2 2 (zjoin 644 1 1 (zleaf 644 10551298 (by decide) k644.down) (zleaf 645 10567682 (by decide) k645.down)) (zjoin 646 1 1 (zleaf 646 10584066 (by decide) k646.down) (zleaf 647 10600450 (by decide) k647.down))) (zjoin 648 2 2 (zjoin 648 1 1 (zleaf 648 10616834 (by decide) k648.down) (zleaf 649 10633218 (by decide) k649.down)) (zjoin 650 1 1 (zleaf 650 10649602 (by decide) k650.down) (zleaf 651 10665986 (by decide) k651.down))))) (zjoin 652 8 8 (zjoin 652 4 4 (zjoin 652 2 2 (zjoin 652 1 1 (zleaf 652 10682370 (by decide) k652.down) (zleaf 653 10698754 (by decide) k653.down)) (zjoin 654 1 1 (zleaf 654 10715138 (by decide) k654.down) (zleaf 655 10731522 (by decide) k655.down))) (zjoin 656 2 2 (zjoin 656 1 1 (zleaf 656 10747906 (by decide) k656.down) (zleaf 657 10764290 (by decide) k657.down)) (zjoin 658 1 1 (zleaf 658 10780674 (by decide) k658.down) (zleaf 659 10797058 (by decide) k659.down)))) (zjoin 660 4 4 (zjoin 660 2 2 (zjoin 660 1 1 (zleaf 660 10813442 (by decide) k660.down) (zleaf 661 10829826 (by decide) k661.down)) (zjoin 662 1 1 (zleaf 662 10846210 (by decide) k662.down) (zleaf 663 10862594 (by decide) k663.down))) (zjoin 664 2 2 (zjoin 664 1 1 (zleaf 664 10878978 (by decide) k664.down) (zleaf 665 10895362 (by decide) k665.down)) (zjoin 666 1 1 (zleaf 666 10911746 (by decide) k666.down) (zleaf 667 10928130 (by decide) k667.down))))))) (zjoin 668 30 31 (zjoin 668 15 15 (zjoin 668 7 8 (zjoin 668 3 4 (zjoin 668 1 2 (zleaf 668 10944514 (by decide) k668.down) (zjoin 669 1 1 (zleaf 669 10960898 (by decide) k669.down) (zleaf 670 10977282 (by decide) k670.down))) (zjoin 671 2 2 (zjoin 671 1 1 (zleaf 671 10993666 (by decide) k671.down) (zleaf 672 11010050 (by decide) k672.down)) (zjoin 673 1 1 (zleaf 673 11026434 (by decide) k673.down) (zleaf 674 11042818 (by decide) k674.down)))) (zjoin 675 4 4 (zjoin 675 2 2 (zjoin 675 1 1 (zleaf 675 11059202 (by decide) k675.down) (zleaf 676 11075586 (by decide) k676.down)) (zjoin 677 1 1 (zleaf 677 11091970 (by decide) k677.down) (zleaf 678 11108354 (by decide) k678.down))) (zjoin 679 2 2 (zjoin 679 1 1 (zleaf 679 11124738 (by decide) k679.down) (zleaf 680 11141122 (by decide) k680.down)) (zjoin 681 1 1 (zleaf 681 11157506 (by decide) k681.down) (zleaf 682 11173890 (by decide) k682.down))))) (zjoin 683 7 8 (zjoin 683 3 4 (zjoin 683 1 2 (zleaf 683 11190274 (by decide) k683.down) (zjoin 684 1 1 (zleaf 684 11206658 (by decide) k684.down) (zleaf 685 11223042 (by decide) k685.down))) (zjoin 686 2 2 (zjoin 686 1 1 (zleaf 686 11239426 (by decide) k686.down) (zleaf 687 11255810 (by decide) k687.down)) (zjoin 688 1 1 (zleaf 688 11272194 (by decide) k688.down) (zleaf 689 11288578 (by decide) k689.down)))) (zjoin 690 4 4 (zjoin 690 2 2 (zjoin 690 1 1 (zleaf 690 11304962 (by decide) k690.down) (zleaf 691 11321346 (by decide) k691.down)) (zjoin 692 1 1 (zleaf 692 11337730 (by decide) k692.down) (zleaf 693 11354114 (by decide) k693.down))) (zjoin 694 2 2 (zjoin 694 1 1 (zleaf 694 11370498 (by decide) k694.down) (zleaf 695 11386882 (by decide) k695.down)) (zjoin 696 1 1 (zleaf 696 11403266 (by decide) k696.down) (zleaf 697 11419650 (by decide) k697.down)))))) (zjoin 698 15 16 (zjoin 698 7 8 (zjoin 698 3 4 (zjoin 698 1 2 (zleaf 698 11436034 (by decide) k698.down) (zjoin 699 1 1 (zleaf 699 11452418 (by decide) k699.down) (zleaf 700 11468802 (by decide) k700.down))) (zjoin 701 2 2 (zjoin 701 1 1 (zleaf 701 11485186 (by decide) k701.down) (zleaf 702 11501570 (by decide) k702.down)) (zjoin 703 1 1 (zleaf 703 11517954 (by decide) k703.down) (zleaf 704 11534338 (by decide) k704.down)))) (zjoin 705 4 4 (zjoin 705 2 2 (zjoin 705 1 1 (zleaf 705 11550722 (by decide) k705.down) (zleaf 706 11567106 (by decide) k706.down)) (zjoin 707 1 1 (zleaf 707 11583490 (by decide) k707.down) (zleaf 708 11599874 (by decide) k708.down))) (zjoin 709 2 2 (zjoin 709 1 1 (zleaf 709 11616258 (by decide) k709.down) (zleaf 710 11632642 (by decide) k710.down)) (zjoin 711 1 1 (zleaf 711 11649026 (by decide) k711.down) (zleaf 712 11665410 (by decide) k712.down))))) (zjoin 713 8 8 (zjoin 713 4 4 (zjoin 713 2 2 (zjoin 713 1 1 (zleaf 713 11681794 (by decide) k713.down) (zleaf 714 11698178 (by decide) k714.down)) (zjoin 715 1 1 (zleaf 715 11714562 (by decide) k715.down) (zleaf 716 11730946 (by decide) k716.down))) (zjoin 717 2 2 (zjoin 717 1 1 (zleaf 717 11747330 (by decide) k717.down) (zleaf 718 11763714 (by decide) k718.down)) (zjoin 719 1 1 (zleaf 719 11780098 (by decide) k719.down) (zleaf 720 11796482 (by decide) k720.down)))) (zjoin 721 4 4 (zjoin 721 2 2 (zjoin 721 1 1 (zleaf 721 11812866 (by decide) k721.down) (zleaf 722 11829250 (by decide) k722.down)) (zjoin 723 1 1 (zleaf 723 11845634 (by decide) k723.down) (zleaf 724 11862018 (by decide) k724.down))) (zjoin 725 2 2 (zjoin 725 1 1 (zleaf 725 11878402 (by decide) k725.down) (zleaf 726 11894786 (by decide) k726.down)) (zjoin 727 1 1 (zleaf 727 11911170 (by decide) k727.down) (zleaf 728 11927554 (by decide) k728.down))))))))) (zjoin 729 122 122 (zjoin 729 61 61 (zjoin 729 30 31 (zjoin 729 15 15 (zjoin 729 7 8 (zjoin 729 3 4 (zjoin 729 1 2 (zleaf 729 11943938 (by decide) k729.down) (zjoin 730 1 1 (zleaf 730 11960322 (by decide) k730.down) (zleaf 731 11976706 (by decide) k731.down))) (zjoin 732 2 2 (zjoin 732 1 1 (zleaf 732 11993090 (by decide) k732.down) (zleaf 733 12009474 (by decide) k733.down)) (zjoin 734 1 1 (zleaf 734 12025858 (by decide) k734.down) (zleaf 735 12042242 (by decide) k735.down)))) (zjoin 736 4 4 (zjoin 736 2 2 (zjoin 736 1 1 (zleaf 736 12058626 (by decide) k736.down) (zleaf 737 12075010 (by decide) k737.down)) (zjoin 738 1 1 (zleaf 738 12091394 (by decide) k738.down) (zleaf 739 12107778 (by decide) k739.down))) (zjoin 740 2 2 (zjoin 740 1 1 (zleaf 740 12124162 (by decide) k740.down) (zleaf 741 12140546 (by decide) k741.down)) (zjoin 742 1 1 (zleaf 742 12156930 (by decide) k742.down) (zleaf 743 12173314 (by decide) k743.down))))) (zjoin 744 7 8 (zjoin 744 3 4 (zjoin 744 1 2 (zleaf 744 12189698 (by decide) k744.down) (zjoin 745 1 1 (zleaf 745 12206082 (by decide) k745.down) (zleaf 746 12222466 (by decide) k746.down))) (zjoin 747 2 2 (zjoin 747 1 1 (zleaf 747 12238850 (by decide) k747.down) (zleaf 748 12255234 (by decide) k748.down)) (zjoin 749 1 1 (zleaf 749 12271618 (by decide) k749.down) (zleaf 750 12288002 (by decide) k750.down)))) (zjoin 751 4 4 (zjoin 751 2 2 (zjoin 751 1 1 (zleaf 751 12304386 (by decide) k751.down) (zleaf 752 12320770 (by decide) k752.down)) (zjoin 753 1 1 (zleaf 753 12337154 (by decide) k753.down) (zleaf 754 12353538 (by decide) k754.down))) (zjoin 755 2 2 (zjoin 755 1 1 (zleaf 755 12369922 (by decide) k755.down) (zleaf 756 12386306 (by decide) k756.down)) (zjoin 757 1 1 (zleaf 757 12402690 (by decide) k757.down) (zleaf 758 12419074 (by decide) k758.down)))))) (zjoin 759 15 16 (zjoin 759 7 8 (zjoin 759 3 4 (zjoin 759 1 2 (zleaf 759 12435458 (by decide) k759.down) (zjoin 760 1 1 (zleaf 760 12451842 (by decide) k760.down) (zleaf 761 12468226 (by decide) k761.down))) (zjoin 762 2 2 (zjoin 762 1 1 (zleaf 762 12484610 (by decide) k762.down) (zleaf 763 12500994 (by decide) k763.down)) (zjoin 764 1 1 (zleaf 764 12517378 (by decide) k764.down) (zleaf 765 12533762 (by decide) k765.down)))) (zjoin 766 4 4 (zjoin 766 2 2 (zjoin 766 1 1 (zleaf 766 12550146 (by decide) k766.down) (zleaf 767 12566530 (by decide) k767.down)) (zjoin 768 1 1 (zleaf 768 12582914 (by decide) k768.down) (zleaf 769 12599298 (by decide) k769.down))) (zjoin 770 2 2 (zjoin 770 1 1 (zleaf 770 12615682 (by decide) k770.down) (zleaf 771 12632066 (by decide) k771.down)) (zjoin 772 1 1 (zleaf 772 12648450 (by decide) k772.down) (zleaf 773 12664834 (by decide) k773.down))))) (zjoin 774 8 8 (zjoin 774 4 4 (zjoin 774 2 2 (zjoin 774 1 1 (zleaf 774 12681218 (by decide) k774.down) (zleaf 775 12697602 (by decide) k775.down)) (zjoin 776 1 1 (zleaf 776 12713986 (by decide) k776.down) (zleaf 777 12730370 (by decide) k777.down))) (zjoin 778 2 2 (zjoin 778 1 1 (zleaf 778 12746754 (by decide) k778.down) (zleaf 779 12763138 (by decide) k779.down)) (zjoin 780 1 1 (zleaf 780 12779522 (by decide) k780.down) (zleaf 781 12795906 (by decide) k781.down)))) (zjoin 782 4 4 (zjoin 782 2 2 (zjoin 782 1 1 (zleaf 782 12812290 (by decide) k782.down) (zleaf 783 12828674 (by decide) k783.down)) (zjoin 784 1 1 (zleaf 784 12845058 (by decide) k784.down) (zleaf 785 12861442 (by decide) k785.down))) (zjoin 786 2 2 (zjoin 786 1 1 (zleaf 786 12877826 (by decide) k786.down) (zleaf 787 12894210 (by decide) k787.down)) (zjoin 788 1 1 (zleaf 788 12910594 (by decide) k788.down) (zleaf 789 12926978 (by decide) k789.down))))))) (zjoin 790 30 31 (zjoin 790 15 15 (zjoin 790 7 8 (zjoin 790 3 4 (zjoin 790 1 2 (zleaf 790 12943362 (by decide) k790.down) (zjoin 791 1 1 (zleaf 791 12959746 (by decide) k791.down) (zleaf 792 12976130 (by decide) k792.down))) (zjoin 793 2 2 (zjoin 793 1 1 (zleaf 793 12992514 (by decide) k793.down) (zleaf 794 13008898 (by decide) k794.down)) (zjoin 795 1 1 (zleaf 795 13025282 (by decide) k795.down) (zleaf 796 13041666 (by decide) k796.down)))) (zjoin 797 4 4 (zjoin 797 2 2 (zjoin 797 1 1 (zleaf 797 13058050 (by decide) k797.down) (zleaf 798 13074434 (by decide) k798.down)) (zjoin 799 1 1 (zleaf 799 13090818 (by decide) k799.down) (zleaf 800 13107202 (by decide) k800.down))) (zjoin 801 2 2 (zjoin 801 1 1 (zleaf 801 13123586 (by decide) k801.down) (zleaf 802 13139970 (by decide) k802.down)) (zjoin 803 1 1 (zleaf 803 13156354 (by decide) k803.down) (zleaf 804 13172738 (by decide) k804.down))))) (zjoin 805 7 8 (zjoin 805 3 4 (zjoin 805 1 2 (zleaf 805 13189122 (by decide) k805.down) (zjoin 806 1 1 (zleaf 806 13205506 (by decide) k806.down) (zleaf 807 13221890 (by decide) k807.down))) (zjoin 808 2 2 (zjoin 808 1 1 (zleaf 808 13238274 (by decide) k808.down) (zleaf 809 13254658 (by decide) k809.down)) (zjoin 810 1 1 (zleaf 810 13271042 (by decide) k810.down) (zleaf 811 13287426 (by decide) k811.down)))) (zjoin 812 4 4 (zjoin 812 2 2 (zjoin 812 1 1 (zleaf 812 13303810 (by decide) k812.down) (zleaf 813 13320194 (by decide) k813.down)) (zjoin 814 1 1 (zleaf 814 13336578 (by decide) k814.down) (zleaf 815 13352962 (by decide) k815.down))) (zjoin 816 2 2 (zjoin 816 1 1 (zleaf 816 13369346 (by decide) k816.down) (zleaf 817 13385730 (by decide) k817.down)) (zjoin 818 1 1 (zleaf 818 13402114 (by decide) k818.down) (zleaf 819 13418498 (by decide) k819.down)))))) (zjoin 820 15 16 (zjoin 820 7 8 (zjoin 820 3 4 (zjoin 820 1 2 (zleaf 820 13434882 (by decide) k820.down) (zjoin 821 1 1 (zleaf 821 13451266 (by decide) k821.down) (zleaf 822 13467650 (by decide) k822.down))) (zjoin 823 2 2 (zjoin 823 1 1 (zleaf 823 13484034 (by decide) k823.down) (zleaf 824 13500418 (by decide) k824.down)) (zjoin 825 1 1 (zleaf 825 13516802 (by decide) k825.down) (zleaf 826 13533186 (by decide) k826.down)))) (zjoin 827 4 4 (zjoin 827 2 2 (zjoin 827 1 1 (zleaf 827 13549570 (by decide) k827.down) (zleaf 828 13565954 (by decide) k828.down)) (zjoin 829 1 1 (zleaf 829 13582338 (by decide) k829.down) (zleaf 830 13598722 (by decide) k830.down))) (zjoin 831 2 2 (zjoin 831 1 1 (zleaf 831 13615106 (by decide) k831.down) (zleaf 832 13631490 (by decide) k832.down)) (zjoin 833 1 1 (zleaf 833 13647874 (by decide) k833.down) (zleaf 834 13664258 (by decide) k834.down))))) (zjoin 835 8 8 (zjoin 835 4 4 (zjoin 835 2 2 (zjoin 835 1 1 (zleaf 835 13680642 (by decide) k835.down) (zleaf 836 13697026 (by decide) k836.down)) (zjoin 837 1 1 (zleaf 837 13713410 (by decide) k837.down) (zleaf 838 13729794 (by decide) k838.down))) (zjoin 839 2 2 (zjoin 839 1 1 (zleaf 839 13746178 (by decide) k839.down) (zleaf 840 13762562 (by decide) k840.down)) (zjoin 841 1 1 (zleaf 841 13778946 (by decide) k841.down) (zleaf 842 13795330 (by decide) k842.down)))) (zjoin 843 4 4 (zjoin 843 2 2 (zjoin 843 1 1 (zleaf 843 13811714 (by decide) k843.down) (zleaf 844 13828098 (by decide) k844.down)) (zjoin 845 1 1 (zleaf 845 13844482 (by decide) k845.down) (zleaf 846 13860866 (by decide) k846.down))) (zjoin 847 2 2 (zjoin 847 1 1 (zleaf 847 13877250 (by decide) k847.down) (zleaf 848 13893634 (by decide) k848.down)) (zjoin 849 1 1 (zleaf 849 13910018 (by decide) k849.down) (zleaf 850 13926402 (by decide) k850.down)))))))) (zjoin 851 61 61 (zjoin 851 30 31 (zjoin 851 15 15 (zjoin 851 7 8 (zjoin 851 3 4 (zjoin 851 1 2 (zleaf 851 13942786 (by decide) k851.down) (zjoin 852 1 1 (zleaf 852 13959170 (by decide) k852.down) (zleaf 853 13975554 (by decide) k853.down))) (zjoin 854 2 2 (zjoin 854 1 1 (zleaf 854 13991938 (by decide) k854.down) (zleaf 855 14008322 (by decide) k855.down)) (zjoin 856 1 1 (zleaf 856 14024706 (by decide) k856.down) (zleaf 857 14041090 (by decide) k857.down)))) (zjoin 858 4 4 (zjoin 858 2 2 (zjoin 858 1 1 (zleaf 858 14057474 (by decide) k858.down) (zleaf 859 14073858 (by decide) k859.down)) (zjoin 860 1 1 (zleaf 860 14090242 (by decide) k860.down) (zleaf 861 14106626 (by decide) k861.down))) (zjoin 862 2 2 (zjoin 862 1 1 (zleaf 862 14123010 (by decide) k862.down) (zleaf 863 14139394 (by decide) k863.down)) (zjoin 864 1 1 (zleaf 864 14155778 (by decide) k864.down) (zleaf 865 14172162 (by decide) k865.down))))) (zjoin 866 7 8 (zjoin 866 3 4 (zjoin 866 1 2 (zleaf 866 14188546 (by decide) k866.down) (zjoin 867 1 1 (zleaf 867 14204930 (by decide) k867.down) (zleaf 868 14221314 (by decide) k868.down))) (zjoin 869 2 2 (zjoin 869 1 1 (zleaf 869 14237698 (by decide) k869.down) (zleaf 870 14254082 (by decide) k870.down)) (zjoin 871 1 1 (zleaf 871 14270466 (by decide) k871.down) (zleaf 872 14286850 (by decide) k872.down)))) (zjoin 873 4 4 (zjoin 873 2 2 (zjoin 873 1 1 (zleaf 873 14303234 (by decide) k873.down) (zleaf 874 14319618 (by decide) k874.down)) (zjoin 875 1 1 (zleaf 875 14336002 (by decide) k875.down) (zleaf 876 14352386 (by decide) k876.down))) (zjoin 877 2 2 (zjoin 877 1 1 (zleaf 877 14368770 (by decide) k877.down) (zleaf 878 14385154 (by decide) k878.down)) (zjoin 879 1 1 (zleaf 879 14401538 (by decide) k879.down) (zleaf 880 14417922 (by decide) k880.down)))))) (zjoin 881 15 16 (zjoin 881 7 8 (zjoin 881 3 4 (zjoin 881 1 2 (zleaf 881 14434306 (by decide) k881.down) (zjoin 882 1 1 (zleaf 882 14450690 (by decide) k882.down) (zleaf 883 14467074 (by decide) k883.down))) (zjoin 884 2 2 (zjoin 884 1 1 (zleaf 884 14483458 (by decide) k884.down) (zleaf 885 14499842 (by decide) k885.down)) (zjoin 886 1 1 (zleaf 886 14516226 (by decide) k886.down) (zleaf 887 14532610 (by decide) k887.down)))) (zjoin 888 4 4 (zjoin 888 2 2 (zjoin 888 1 1 (zleaf 888 14548994 (by decide) k888.down) (zleaf 889 14565378 (by decide) k889.down)) (zjoin 890 1 1 (zleaf 890 14581762 (by decide) k890.down) (zleaf 891 14598146 (by decide) k891.down))) (zjoin 892 2 2 (zjoin 892 1 1 (zleaf 892 14614530 (by decide) k892.down) (zleaf 893 14630914 (by decide) k893.down)) (zjoin 894 1 1 (zleaf 894 14647298 (by decide) k894.down) (zleaf 895 14663682 (by decide) k895.down))))) (zjoin 896 8 8 (zjoin 896 4 4 (zjoin 896 2 2 (zjoin 896 1 1 (zleaf 896 14680066 (by decide) k896.down) (zleaf 897 14696450 (by decide) k897.down)) (zjoin 898 1 1 (zleaf 898 14712834 (by decide) k898.down) (zleaf 899 14729218 (by decide) k899.down))) (zjoin 900 2 2 (zjoin 900 1 1 (zleaf 900 14745602 (by decide) k900.down) (zleaf 901 14761986 (by decide) k901.down)) (zjoin 902 1 1 (zleaf 902 14778370 (by decide) k902.down) (zleaf 903 14794754 (by decide) k903.down)))) (zjoin 904 4 4 (zjoin 904 2 2 (zjoin 904 1 1 (zleaf 904 14811138 (by decide) k904.down) (zleaf 905 14827522 (by decide) k905.down)) (zjoin 906 1 1 (zleaf 906 14843906 (by decide) k906.down) (zleaf 907 14860290 (by decide) k907.down))) (zjoin 908 2 2 (zjoin 908 1 1 (zleaf 908 14876674 (by decide) k908.down) (zleaf 909 14893058 (by decide) k909.down)) (zjoin 910 1 1 (zleaf 910 14909442 (by decide) k910.down) (zleaf 911 14925826 (by decide) k911.down))))))) (zjoin 912 30 31 (zjoin 912 15 15 (zjoin 912 7 8 (zjoin 912 3 4 (zjoin 912 1 2 (zleaf 912 14942210 (by decide) k912.down) (zjoin 913 1 1 (zleaf 913 14958594 (by decide) k913.down) (zleaf 914 14974978 (by decide) k914.down))) (zjoin 915 2 2 (zjoin 915 1 1 (zleaf 915 14991362 (by decide) k915.down) (zleaf 916 15007746 (by decide) k916.down)) (zjoin 917 1 1 (zleaf 917 15024130 (by decide) k917.down) (zleaf 918 15040514 (by decide) k918.down)))) (zjoin 919 4 4 (zjoin 919 2 2 (zjoin 919 1 1 (zleaf 919 15056898 (by decide) k919.down) (zleaf 920 15073282 (by decide) k920.down)) (zjoin 921 1 1 (zleaf 921 15089666 (by decide) k921.down) (zleaf 922 15106050 (by decide) k922.down))) (zjoin 923 2 2 (zjoin 923 1 1 (zleaf 923 15122434 (by decide) k923.down) (zleaf 924 15138818 (by decide) k924.down)) (zjoin 925 1 1 (zleaf 925 15155202 (by decide) k925.down) (zleaf 926 15171586 (by decide) k926.down))))) (zjoin 927 7 8 (zjoin 927 3 4 (zjoin 927 1 2 (zleaf 927 15187970 (by decide) k927.down) (zjoin 928 1 1 (zleaf 928 15204354 (by decide) k928.down) (zleaf 929 15220738 (by decide) k929.down))) (zjoin 930 2 2 (zjoin 930 1 1 (zleaf 930 15237122 (by decide) k930.down) (zleaf 931 15253506 (by decide) k931.down)) (zjoin 932 1 1 (zleaf 932 15269890 (by decide) k932.down) (zleaf 933 15286274 (by decide) k933.down)))) (zjoin 934 4 4 (zjoin 934 2 2 (zjoin 934 1 1 (zleaf 934 15302658 (by decide) k934.down) (zleaf 935 15319042 (by decide) k935.down)) (zjoin 936 1 1 (zleaf 936 15335426 (by decide) k936.down) (zleaf 937 15351810 (by decide) k937.down))) (zjoin 938 2 2 (zjoin 938 1 1 (zleaf 938 15368194 (by decide) k938.down) (zleaf 939 15384578 (by decide) k939.down)) (zjoin 940 1 1 (zleaf 940 15400962 (by decide) k940.down) (zleaf 941 15417346 (by decide) k941.down)))))) (zjoin 942 15 16 (zjoin 942 7 8 (zjoin 942 3 4 (zjoin 942 1 2 (zleaf 942 15433730 (by decide) k942.down) (zjoin 943 1 1 (zleaf 943 15450114 (by decide) k943.down) (zleaf 944 15466498 (by decide) k944.down))) (zjoin 945 2 2 (zjoin 945 1 1 (zleaf 945 15482882 (by decide) k945.down) (zleaf 946 15499266 (by decide) k946.down)) (zjoin 947 1 1 (zleaf 947 15515650 (by decide) k947.down) (zleaf 948 15532034 (by decide) k948.down)))) (zjoin 949 4 4 (zjoin 949 2 2 (zjoin 949 1 1 (zleaf 949 15548418 (by decide) k949.down) (zleaf 950 15564802 (by decide) k950.down)) (zjoin 951 1 1 (zleaf 951 15581186 (by decide) k951.down) (zleaf 952 15597570 (by decide) k952.down))) (zjoin 953 2 2 (zjoin 953 1 1 (zleaf 953 15613954 (by decide) k953.down) (zleaf 954 15630338 (by decide) k954.down)) (zjoin 955 1 1 (zleaf 955 15646722 (by decide) k955.down) (zleaf 956 15663106 (by decide) k956.down))))) (zjoin 957 8 8 (zjoin 957 4 4 (zjoin 957 2 2 (zjoin 957 1 1 (zleaf 957 15679490 (by decide) k957.down) (zleaf 958 15695874 (by decide) k958.down)) (zjoin 959 1 1 (zleaf 959 15712258 (by decide) k959.down) (zleaf 960 15728642 (by decide) k960.down))) (zjoin 961 2 2 (zjoin 961 1 1 (zleaf 961 15745026 (by decide) k961.down) (zleaf 962 15761410 (by decide) k962.down)) (zjoin 963 1 1 (zleaf 963 15777794 (by decide) k963.down) (zleaf 964 15794178 (by decide) k964.down)))) (zjoin 965 4 4 (zjoin 965 2 2 (zjoin 965 1 1 (zleaf 965 15810562 (by decide) k965.down) (zleaf 966 15826946 (by decide) k966.down)) (zjoin 967 1 1 (zleaf 967 15843330 (by decide) k967.down) (zleaf 968 15859714 (by decide) k968.down))) (zjoin 969 2 2 (zjoin 969 1 1 (zleaf 969 15876098 (by decide) k969.down) (zleaf 970 15892482 (by decide) k970.down)) (zjoin 971 1 1 (zleaf 971 15908866 (by decide) k971.down) (zleaf 972 15925250 (by decide) k972.down))))))))))) (zjoin 973 486 487 (zjoin 973 243 243 (zjoin 973 121 122 (zjoin 973 60 61 (zjoin 973 30 30 (zjoin 973 15 15 (zjoin 973 7 8 (zjoin 973 3 4 (zjoin 973 1 2 (zleaf 973 15941634 (by decide) k973.down) (zjoin 974 1 1 (zleaf 974 15958018 (by decide) k974.down) (zleaf 975 15974402 (by decide) k975.down))) (zjoin 976 2 2 (zjoin 976 1 1 (zleaf 976 15990786 (by decide) k976.down) (zleaf 977 16007170 (by decide) k977.down)) (zjoin 978 1 1 (zleaf 978 16023554 (by decide) k978.down) (zleaf 979 16039938 (by decide) k979.down)))) (zjoin 980 4 4 (zjoin 980 2 2 (zjoin 980 1 1 (zleaf 980 16056322 (by decide) k980.down) (zleaf 981 16072706 (by decide) k981.down)) (zjoin 982 1 1 (zleaf 982 16089090 (by decide) k982.down) (zleaf 983 16105474 (by decide) k983.down))) (zjoin 984 2 2 (zjoin 984 1 1 (zleaf 984 16121858 (by decide) k984.down) (zleaf 985 16138242 (by decide) k985.down)) (zjoin 986 1 1 (zleaf 986 16154626 (by decide) k986.down) (zleaf 987 16171010 (by decide) k987.down))))) (zjoin 988 7 8 (zjoin 988 3 4 (zjoin 988 1 2 (zleaf 988 16187394 (by decide) k988.down) (zjoin 989 1 1 (zleaf 989 16203778 (by decide) k989.down) (zleaf 990 16220162 (by decide) k990.down))) (zjoin 991 2 2 (zjoin 991 1 1 (zleaf 991 16236546 (by decide) k991.down) (zleaf 992 16252930 (by decide) k992.down)) (zjoin 993 1 1 (zleaf 993 16269314 (by decide) k993.down) (zleaf 994 16285698 (by decide) k994.down)))) (zjoin 995 4 4 (zjoin 995 2 2 (zjoin 995 1 1 (zleaf 995 16302082 (by decide) k995.down) (zleaf 996 16318466 (by decide) k996.down)) (zjoin 997 1 1 (zleaf 997 16334850 (by decide) k997.down) (zleaf 998 16351234 (by decide) k998.down))) (zjoin 999 2 2 (zjoin 999 1 1 (zleaf 999 16367618 (by decide) k999.down) (zleaf 1000 16384002 (by decide) k1000.down)) (zjoin 1001 1 1 (zleaf 1001 16400386 (by decide) k1001.down) (zleaf 1002 16416770 (by decide) k1002.down)))))) (zjoin 1003 15 15 (zjoin 1003 7 8 (zjoin 1003 3 4 (zjoin 1003 1 2 (zleaf 1003 16433154 (by decide) k1003.down) (zjoin 1004 1 1 (zleaf 1004 16449538 (by decide) k1004.down) (zleaf 1005 16465922 (by decide) k1005.down))) (zjoin 1006 2 2 (zjoin 1006 1 1 (zleaf 1006 16482306 (by decide) k1006.down) (zleaf 1007 16498690 (by decide) k1007.down)) (zjoin 1008 1 1 (zleaf 1008 16515074 (by decide) k1008.down) (zleaf 1009 16531458 (by decide) k1009.down)))) (zjoin 1010 4 4 (zjoin 1010 2 2 (zjoin 1010 1 1 (zleaf 1010 16547842 (by decide) k1010.down) (zleaf 1011 16564226 (by decide) k1011.down)) (zjoin 1012 1 1 (zleaf 1012 16580610 (by decide) k1012.down) (zleaf 1013 16596994 (by decide) k1013.down))) (zjoin 1014 2 2 (zjoin 1014 1 1 (zleaf 1014 16613378 (by decide) k1014.down) (zleaf 1015 16629762 (by decide) k1015.down)) (zjoin 1016 1 1 (zleaf 1016 16646146 (by decide) k1016.down) (zleaf 1017 16662530 (by decide) k1017.down))))) (zjoin 1018 7 8 (zjoin 1018 3 4 (zjoin 1018 1 2 (zleaf 1018 16678914 (by decide) k1018.down) (zjoin 1019 1 1 (zleaf 1019 16695298 (by decide) k1019.down) (zleaf 1020 16711682 (by decide) k1020.down))) (zjoin 1021 2 2 (zjoin 1021 1 1 (zleaf 1021 16728066 (by decide) k1021.down) (zleaf 1022 16744450 (by decide) k1022.down)) (zjoin 1023 1 1 (zleaf 1023 16760834 (by decide) k1023.down) (zleaf 1024 16777218 (by decide) k1024.down)))) (zjoin 1025 4 4 (zjoin 1025 2 2 (zjoin 1025 1 1 (zleaf 1025 16793602 (by decide) k1025.down) (zleaf 1026 16809986 (by decide) k1026.down)) (zjoin 1027 1 1 (zleaf 1027 16826370 (by decide) k1027.down) (zleaf 1028 16842754 (by decide) k1028.down))) (zjoin 1029 2 2 (zjoin 1029 1 1 (zleaf 1029 16859138 (by decide) k1029.down) (zleaf 1030 16875522 (by decide) k1030.down)) (zjoin 1031 1 1 (zleaf 1031 16891906 (by decide) k1031.down) (zleaf 1032 16908290 (by decide) k1032.down))))))) (zjoin 1033 30 31 (zjoin 1033 15 15 (zjoin 1033 7 8 (zjoin 1033 3 4 (zjoin 1033 1 2 (zleaf 1033 16924674 (by decide) k1033.down) (zjoin 1034 1 1 (zleaf 1034 16941058 (by decide) k1034.down) (zleaf 1035 16957442 (by decide) k1035.down))) (zjoin 1036 2 2 (zjoin 1036 1 1 (zleaf 1036 16973826 (by decide) k1036.down) (zleaf 1037 16990210 (by decide) k1037.down)) (zjoin 1038 1 1 (zleaf 1038 17006594 (by decide) k1038.down) (zleaf 1039 17022978 (by decide) k1039.down)))) (zjoin 1040 4 4 (zjoin 1040 2 2 (zjoin 1040 1 1 (zleaf 1040 17039362 (by decide) k1040.down) (zleaf 1041 17055746 (by decide) k1041.down)) (zjoin 1042 1 1 (zleaf 1042 17072130 (by decide) k1042.down) (zleaf 1043 17088514 (by decide) k1043.down))) (zjoin 1044 2 2 (zjoin 1044 1 1 (zleaf 1044 17104898 (by decide) k1044.down) (zleaf 1045 17121282 (by decide) k1045.down)) (zjoin 1046 1 1 (zleaf 1046 17137666 (by decide) k1046.down) (zleaf 1047 17154050 (by decide) k1047.down))))) (zjoin 1048 7 8 (zjoin 1048 3 4 (zjoin 1048 1 2 (zleaf 1048 17170434 (by decide) k1048.down) (zjoin 1049 1 1 (zleaf 1049 17186818 (by decide) k1049.down) (zleaf 1050 17203202 (by decide) k1050.down))) (zjoin 1051 2 2 (zjoin 1051 1 1 (zleaf 1051 17219586 (by decide) k1051.down) (zleaf 1052 17235970 (by decide) k1052.down)) (zjoin 1053 1 1 (zleaf 1053 17252354 (by decide) k1053.down) (zleaf 1054 17268738 (by decide) k1054.down)))) (zjoin 1055 4 4 (zjoin 1055 2 2 (zjoin 1055 1 1 (zleaf 1055 17285122 (by decide) k1055.down) (zleaf 1056 17301506 (by decide) k1056.down)) (zjoin 1057 1 1 (zleaf 1057 17317890 (by decide) k1057.down) (zleaf 1058 17334274 (by decide) k1058.down))) (zjoin 1059 2 2 (zjoin 1059 1 1 (zleaf 1059 17350658 (by decide) k1059.down) (zleaf 1060 17367042 (by decide) k1060.down)) (zjoin 1061 1 1 (zleaf 1061 17383426 (by decide) k1061.down) (zleaf 1062 17399810 (by decide) k1062.down)))))) (zjoin 1063 15 16 (zjoin 1063 7 8 (zjoin 1063 3 4 (zjoin 1063 1 2 (zleaf 1063 17416194 (by decide) k1063.down) (zjoin 1064 1 1 (zleaf 1064 17432578 (by decide) k1064.down) (zleaf 1065 17448962 (by decide) k1065.down))) (zjoin 1066 2 2 (zjoin 1066 1 1 (zleaf 1066 17465346 (by decide) k1066.down) (zleaf 1067 17481730 (by decide) k1067.down)) (zjoin 1068 1 1 (zleaf 1068 17498114 (by decide) k1068.down) (zleaf 1069 17514498 (by decide) k1069.down)))) (zjoin 1070 4 4 (zjoin 1070 2 2 (zjoin 1070 1 1 (zleaf 1070 17530882 (by decide) k1070.down) (zleaf 1071 17547266 (by decide) k1071.down)) (zjoin 1072 1 1 (zleaf 1072 17563650 (by decide) k1072.down) (zleaf 1073 17580034 (by decide) k1073.down))) (zjoin 1074 2 2 (zjoin 1074 1 1 (zleaf 1074 17596418 (by decide) k1074.down) (zleaf 1075 17612802 (by decide) k1075.down)) (zjoin 1076 1 1 (zleaf 1076 17629186 (by decide) k1076.down) (zleaf 1077 17645570 (by decide) k1077.down))))) (zjoin 1078 8 8 (zjoin 1078 4 4 (zjoin 1078 2 2 (zjoin 1078 1 1 (zleaf 1078 17661954 (by decide) k1078.down) (zleaf 1079 17678338 (by decide) k1079.down)) (zjoin 1080 1 1 (zleaf 1080 17694722 (by decide) k1080.down) (zleaf 1081 17711106 (by decide) k1081.down))) (zjoin 1082 2 2 (zjoin 1082 1 1 (zleaf 1082 17727490 (by decide) k1082.down) (zleaf 1083 17743874 (by decide) k1083.down)) (zjoin 1084 1 1 (zleaf 1084 17760258 (by decide) k1084.down) (zleaf 1085 17776642 (by decide) k1085.down)))) (zjoin 1086 4 4 (zjoin 1086 2 2 (zjoin 1086 1 1 (zleaf 1086 17793026 (by decide) k1086.down) (zleaf 1087 17809410 (by decide) k1087.down)) (zjoin 1088 1 1 (zleaf 1088 17825794 (by decide) k1088.down) (zleaf 1089 17842178 (by decide) k1089.down))) (zjoin 1090 2 2 (zjoin 1090 1 1 (zleaf 1090 17858562 (by decide) k1090.down) (zleaf 1091 17874946 (by decide) k1091.down)) (zjoin 1092 1 1 (zleaf 1092 17891330 (by decide) k1092.down) (zleaf 1093 17907714 (by decide) k1093.down)))))))) (zjoin 1094 61 61 (zjoin 1094 30 31 (zjoin 1094 15 15 (zjoin 1094 7 8 (zjoin 1094 3 4 (zjoin 1094 1 2 (zleaf 1094 17924098 (by decide) k1094.down) (zjoin 1095 1 1 (zleaf 1095 17940482 (by decide) k1095.down) (zleaf 1096 17956866 (by decide) k1096.down))) (zjoin 1097 2 2 (zjoin 1097 1 1 (zleaf 1097 17973250 (by decide) k1097.down) (zleaf 1098 17989634 (by decide) k1098.down)) (zjoin 1099 1 1 (zleaf 1099 18006018 (by decide) k1099.down) (zleaf 1100 18022402 (by decide) k1100.down)))) (zjoin 1101 4 4 (zjoin 1101 2 2 (zjoin 1101 1 1 (zleaf 1101 18038786 (by decide) k1101.down) (zleaf 1102 18055170 (by decide) k1102.down)) (zjoin 1103 1 1 (zleaf 1103 18071554 (by decide) k1103.down) (zleaf 1104 18087938 (by decide) k1104.down))) (zjoin 1105 2 2 (zjoin 1105 1 1 (zleaf 1105 18104322 (by decide) k1105.down) (zleaf 1106 18120706 (by decide) k1106.down)) (zjoin 1107 1 1 (zleaf 1107 18137090 (by decide) k1107.down) (zleaf 1108 18153474 (by decide) k1108.down))))) (zjoin 1109 7 8 (zjoin 1109 3 4 (zjoin 1109 1 2 (zleaf 1109 18169858 (by decide) k1109.down) (zjoin 1110 1 1 (zleaf 1110 18186242 (by decide) k1110.down) (zleaf 1111 18202626 (by decide) k1111.down))) (zjoin 1112 2 2 (zjoin 1112 1 1 (zleaf 1112 18219010 (by decide) k1112.down) (zleaf 1113 18235394 (by decide) k1113.down)) (zjoin 1114 1 1 (zleaf 1114 18251778 (by decide) k1114.down) (zleaf 1115 18268162 (by decide) k1115.down)))) (zjoin 1116 4 4 (zjoin 1116 2 2 (zjoin 1116 1 1 (zleaf 1116 18284546 (by decide) k1116.down) (zleaf 1117 18300930 (by decide) k1117.down)) (zjoin 1118 1 1 (zleaf 1118 18317314 (by decide) k1118.down) (zleaf 1119 18333698 (by decide) k1119.down))) (zjoin 1120 2 2 (zjoin 1120 1 1 (zleaf 1120 18350082 (by decide) k1120.down) (zleaf 1121 18366466 (by decide) k1121.down)) (zjoin 1122 1 1 (zleaf 1122 18382850 (by decide) k1122.down) (zleaf 1123 18399234 (by decide) k1123.down)))))) (zjoin 1124 15 16 (zjoin 1124 7 8 (zjoin 1124 3 4 (zjoin 1124 1 2 (zleaf 1124 18415618 (by decide) k1124.down) (zjoin 1125 1 1 (zleaf 1125 18432002 (by decide) k1125.down) (zleaf 1126 18448386 (by decide) k1126.down))) (zjoin 1127 2 2 (zjoin 1127 1 1 (zleaf 1127 18464770 (by decide) k1127.down) (zleaf 1128 18481154 (by decide) k1128.down)) (zjoin 1129 1 1 (zleaf 1129 18497538 (by decide) k1129.down) (zleaf 1130 18513922 (by decide) k1130.down)))) (zjoin 1131 4 4 (zjoin 1131 2 2 (zjoin 1131 1 1 (zleaf 1131 18530306 (by decide) k1131.down) (zleaf 1132 18546690 (by decide) k1132.down)) (zjoin 1133 1 1 (zleaf 1133 18563074 (by decide) k1133.down) (zleaf 1134 18579458 (by decide) k1134.down))) (zjoin 1135 2 2 (zjoin 1135 1 1 (zleaf 1135 18595842 (by decide) k1135.down) (zleaf 1136 18612226 (by decide) k1136.down)) (zjoin 1137 1 1 (zleaf 1137 18628610 (by decide) k1137.down) (zleaf 1138 18644994 (by decide) k1138.down))))) (zjoin 1139 8 8 (zjoin 1139 4 4 (zjoin 1139 2 2 (zjoin 1139 1 1 (zleaf 1139 18661378 (by decide) k1139.down) (zleaf 1140 18677762 (by decide) k1140.down)) (zjoin 1141 1 1 (zleaf 1141 18694146 (by decide) k1141.down) (zleaf 1142 18710530 (by decide) k1142.down))) (zjoin 1143 2 2 (zjoin 1143 1 1 (zleaf 1143 18726914 (by decide) k1143.down) (zleaf 1144 18743298 (by decide) k1144.down)) (zjoin 1145 1 1 (zleaf 1145 18759682 (by decide) k1145.down) (zleaf 1146 18776066 (by decide) k1146.down)))) (zjoin 1147 4 4 (zjoin 1147 2 2 (zjoin 1147 1 1 (zleaf 1147 18792450 (by decide) k1147.down) (zleaf 1148 18808834 (by decide) k1148.down)) (zjoin 1149 1 1 (zleaf 1149 18825218 (by decide) k1149.down) (zleaf 1150 18841602 (by decide) k1150.down))) (zjoin 1151 2 2 (zjoin 1151 1 1 (zleaf 1151 18857986 (by decide) k1151.down) (zleaf 1152 18874370 (by decide) k1152.down)) (zjoin 1153 1 1 (zleaf 1153 18890754 (by decide) k1153.down) (zleaf 1154 18907138 (by decide) k1154.down))))))) (zjoin 1155 30 31 (zjoin 1155 15 15 (zjoin 1155 7 8 (zjoin 1155 3 4 (zjoin 1155 1 2 (zleaf 1155 18923522 (by decide) k1155.down) (zjoin 1156 1 1 (zleaf 1156 18939906 (by decide) k1156.down) (zleaf 1157 18956290 (by decide) k1157.down))) (zjoin 1158 2 2 (zjoin 1158 1 1 (zleaf 1158 18972674 (by decide) k1158.down) (zleaf 1159 18989058 (by decide) k1159.down)) (zjoin 1160 1 1 (zleaf 1160 19005442 (by decide) k1160.down) (zleaf 1161 19021826 (by decide) k1161.down)))) (zjoin 1162 4 4 (zjoin 1162 2 2 (zjoin 1162 1 1 (zleaf 1162 19038210 (by decide) k1162.down) (zleaf 1163 19054594 (by decide) k1163.down)) (zjoin 1164 1 1 (zleaf 1164 19070978 (by decide) k1164.down) (zleaf 1165 19087362 (by decide) k1165.down))) (zjoin 1166 2 2 (zjoin 1166 1 1 (zleaf 1166 19103746 (by decide) k1166.down) (zleaf 1167 19120130 (by decide) k1167.down)) (zjoin 1168 1 1 (zleaf 1168 19136514 (by decide) k1168.down) (zleaf 1169 19152898 (by decide) k1169.down))))) (zjoin 1170 7 8 (zjoin 1170 3 4 (zjoin 1170 1 2 (zleaf 1170 19169282 (by decide) k1170.down) (zjoin 1171 1 1 (zleaf 1171 19185666 (by decide) k1171.down) (zleaf 1172 19202050 (by decide) k1172.down))) (zjoin 1173 2 2 (zjoin 1173 1 1 (zleaf 1173 19218434 (by decide) k1173.down) (zleaf 1174 19234818 (by decide) k1174.down)) (zjoin 1175 1 1 (zleaf 1175 19251202 (by decide) k1175.down) (zleaf 1176 19267586 (by decide) k1176.down)))) (zjoin 1177 4 4 (zjoin 1177 2 2 (zjoin 1177 1 1 (zleaf 1177 19283970 (by decide) k1177.down) (zleaf 1178 19300354 (by decide) k1178.down)) (zjoin 1179 1 1 (zleaf 1179 19316738 (by decide) k1179.down) (zleaf 1180 19333122 (by decide) k1180.down))) (zjoin 1181 2 2 (zjoin 1181 1 1 (zleaf 1181 19349506 (by decide) k1181.down) (zleaf 1182 19365890 (by decide) k1182.down)) (zjoin 1183 1 1 (zleaf 1183 19382274 (by decide) k1183.down) (zleaf 1184 19398658 (by decide) k1184.down)))))) (zjoin 1185 15 16 (zjoin 1185 7 8 (zjoin 1185 3 4 (zjoin 1185 1 2 (zleaf 1185 19415042 (by decide) k1185.down) (zjoin 1186 1 1 (zleaf 1186 19431426 (by decide) k1186.down) (zleaf 1187 19447810 (by decide) k1187.down))) (zjoin 1188 2 2 (zjoin 1188 1 1 (zleaf 1188 19464194 (by decide) k1188.down) (zleaf 1189 19480578 (by decide) k1189.down)) (zjoin 1190 1 1 (zleaf 1190 19496962 (by decide) k1190.down) (zleaf 1191 19513346 (by decide) k1191.down)))) (zjoin 1192 4 4 (zjoin 1192 2 2 (zjoin 1192 1 1 (zleaf 1192 19529730 (by decide) k1192.down) (zleaf 1193 19546114 (by decide) k1193.down)) (zjoin 1194 1 1 (zleaf 1194 19562498 (by decide) k1194.down) (zleaf 1195 19578882 (by decide) k1195.down))) (zjoin 1196 2 2 (zjoin 1196 1 1 (zleaf 1196 19595266 (by decide) k1196.down) (zleaf 1197 19611650 (by decide) k1197.down)) (zjoin 1198 1 1 (zleaf 1198 19628034 (by decide) k1198.down) (zleaf 1199 19644418 (by decide) k1199.down))))) (zjoin 1200 8 8 (zjoin 1200 4 4 (zjoin 1200 2 2 (zjoin 1200 1 1 (zleaf 1200 19660802 (by decide) k1200.down) (zleaf 1201 19677186 (by decide) k1201.down)) (zjoin 1202 1 1 (zleaf 1202 19693570 (by decide) k1202.down) (zleaf 1203 19709954 (by decide) k1203.down))) (zjoin 1204 2 2 (zjoin 1204 1 1 (zleaf 1204 19726338 (by decide) k1204.down) (zleaf 1205 19742722 (by decide) k1205.down)) (zjoin 1206 1 1 (zleaf 1206 19759106 (by decide) k1206.down) (zleaf 1207 19775490 (by decide) k1207.down)))) (zjoin 1208 4 4 (zjoin 1208 2 2 (zjoin 1208 1 1 (zleaf 1208 19791874 (by decide) k1208.down) (zleaf 1209 19808258 (by decide) k1209.down)) (zjoin 1210 1 1 (zleaf 1210 19824642 (by decide) k1210.down) (zleaf 1211 19841026 (by decide) k1211.down))) (zjoin 1212 2 2 (zjoin 1212 1 1 (zleaf 1212 19857410 (by decide) k1212.down) (zleaf 1213 19873794 (by decide) k1213.down)) (zjoin 1214 1 1 (zleaf 1214 19890178 (by decide) k1214.down) (zleaf 1215 19906562 (by decide) k1215.down))))))))) (zjoin 1216 121 122 (zjoin 1216 60 61 (zjoin 1216 30 30 (zjoin 1216 15 15 (zjoin 1216 7 8 (zjoin 1216 3 4 (zjoin 1216 1 2 (zleaf 1216 19922946 (by decide) k1216.down) (zjoin 1217 1 1 (zleaf 1217 19939330 (by decide) k1217.down) (zleaf 1218 19955714 (by decide) k1218.down))) (zjoin 1219 2 2 (zjoin 1219 1 1 (zleaf 1219 19972098 (by decide) k1219.down) (zleaf 1220 19988482 (by decide) k1220.down)) (zjoin 1221 1 1 (zleaf 1221 20004866 (by decide) k1221.down) (zleaf 1222 20021250 (by decide) k1222.down)))) (zjoin 1223 4 4 (zjoin 1223 2 2 (zjoin 1223 1 1 (zleaf 1223 20037634 (by decide) k1223.down) (zleaf 1224 20054018 (by decide) k1224.down)) (zjoin 1225 1 1 (zleaf 1225 20070402 (by decide) k1225.down) (zleaf 1226 20086786 (by decide) k1226.down))) (zjoin 1227 2 2 (zjoin 1227 1 1 (zleaf 1227 20103170 (by decide) k1227.down) (zleaf 1228 20119554 (by decide) k1228.down)) (zjoin 1229 1 1 (zleaf 1229 20135938 (by decide) k1229.down) (zleaf 1230 20152322 (by decide) k1230.down))))) (zjoin 1231 7 8 (zjoin 1231 3 4 (zjoin 1231 1 2 (zleaf 1231 20168706 (by decide) k1231.down) (zjoin 1232 1 1 (zleaf 1232 20185090 (by decide) k1232.down) (zleaf 1233 20201474 (by decide) k1233.down))) (zjoin 1234 2 2 (zjoin 1234 1 1 (zleaf 1234 20217858 (by decide) k1234.down) (zleaf 1235 20234242 (by decide) k1235.down)) (zjoin 1236 1 1 (zleaf 1236 20250626 (by decide) k1236.down) (zleaf 1237 20267010 (by decide) k1237.down)))) (zjoin 1238 4 4 (zjoin 1238 2 2 (zjoin 1238 1 1 (zleaf 1238 20283394 (by decide) k1238.down) (zleaf 1239 20299778 (by decide) k1239.down)) (zjoin 1240 1 1 (zleaf 1240 20316162 (by decide) k1240.down) (zleaf 1241 20332546 (by decide) k1241.down))) (zjoin 1242 2 2 (zjoin 1242 1 1 (zleaf 1242 20348930 (by decide) k1242.down) (zleaf 1243 20365314 (by decide) k1243.down)) (zjoin 1244 1 1 (zleaf 1244 20381698 (by decide) k1244.down) (zleaf 1245 20398082 (by decide) k1245.down)))))) (zjoin 1246 15 15 (zjoin 1246 7 8 (zjoin 1246 3 4 (zjoin 1246 1 2 (zleaf 1246 20414466 (by decide) k1246.down) (zjoin 1247 1 1 (zleaf 1247 20430850 (by decide) k1247.down) (zleaf 1248 20447234 (by decide) k1248.down))) (zjoin 1249 2 2 (zjoin 1249 1 1 (zleaf 1249 20463618 (by decide) k1249.down) (zleaf 1250 20480002 (by decide) k1250.down)) (zjoin 1251 1 1 (zleaf 1251 20496386 (by decide) k1251.down) (zleaf 1252 20512770 (by decide) k1252.down)))) (zjoin 1253 4 4 (zjoin 1253 2 2 (zjoin 1253 1 1 (zleaf 1253 20529154 (by decide) k1253.down) (zleaf 1254 20545538 (by decide) k1254.down)) (zjoin 1255 1 1 (zleaf 1255 20561922 (by decide) k1255.down) (zleaf 1256 20578306 (by decide) k1256.down))) (zjoin 1257 2 2 (zjoin 1257 1 1 (zleaf 1257 20594690 (by decide) k1257.down) (zleaf 1258 20611074 (by decide) k1258.down)) (zjoin 1259 1 1 (zleaf 1259 20627458 (by decide) k1259.down) (zleaf 1260 20643842 (by decide) k1260.down))))) (zjoin 1261 7 8 (zjoin 1261 3 4 (zjoin 1261 1 2 (zleaf 1261 20660226 (by decide) k1261.down) (zjoin 1262 1 1 (zleaf 1262 20676610 (by decide) k1262.down) (zleaf 1263 20692994 (by decide) k1263.down))) (zjoin 1264 2 2 (zjoin 1264 1 1 (zleaf 1264 20709378 (by decide) k1264.down) (zleaf 1265 20725762 (by decide) k1265.down)) (zjoin 1266 1 1 (zleaf 1266 20742146 (by decide) k1266.down) (zleaf 1267 20758530 (by decide) k1267.down)))) (zjoin 1268 4 4 (zjoin 1268 2 2 (zjoin 1268 1 1 (zleaf 1268 20774914 (by decide) k1268.down) (zleaf 1269 20791298 (by decide) k1269.down)) (zjoin 1270 1 1 (zleaf 1270 20807682 (by decide) k1270.down) (zleaf 1271 20824066 (by decide) k1271.down))) (zjoin 1272 2 2 (zjoin 1272 1 1 (zleaf 1272 20840450 (by decide) k1272.down) (zleaf 1273 20856834 (by decide) k1273.down)) (zjoin 1274 1 1 (zleaf 1274 20873218 (by decide) k1274.down) (zleaf 1275 20889602 (by decide) k1275.down))))))) (zjoin 1276 30 31 (zjoin 1276 15 15 (zjoin 1276 7 8 (zjoin 1276 3 4 (zjoin 1276 1 2 (zleaf 1276 20905986 (by decide) k1276.down) (zjoin 1277 1 1 (zleaf 1277 20922370 (by decide) k1277.down) (zleaf 1278 20938754 (by decide) k1278.down))) (zjoin 1279 2 2 (zjoin 1279 1 1 (zleaf 1279 20955138 (by decide) k1279.down) (zleaf 1280 20971522 (by decide) k1280.down)) (zjoin 1281 1 1 (zleaf 1281 20987906 (by decide) k1281.down) (zleaf 1282 21004290 (by decide) k1282.down)))) (zjoin 1283 4 4 (zjoin 1283 2 2 (zjoin 1283 1 1 (zleaf 1283 21020674 (by decide) k1283.down) (zleaf 1284 21037058 (by decide) k1284.down)) (zjoin 1285 1 1 (zleaf 1285 21053442 (by decide) k1285.down) (zleaf 1286 21069826 (by decide) k1286.down))) (zjoin 1287 2 2 (zjoin 1287 1 1 (zleaf 1287 21086210 (by decide) k1287.down) (zleaf 1288 21102594 (by decide) k1288.down)) (zjoin 1289 1 1 (zleaf 1289 21118978 (by decide) k1289.down) (zleaf 1290 21135362 (by decide) k1290.down))))) (zjoin 1291 7 8 (zjoin 1291 3 4 (zjoin 1291 1 2 (zleaf 1291 21151746 (by decide) k1291.down) (zjoin 1292 1 1 (zleaf 1292 21168130 (by decide) k1292.down) (zleaf 1293 21184514 (by decide) k1293.down))) (zjoin 1294 2 2 (zjoin 1294 1 1 (zleaf 1294 21200898 (by decide) k1294.down) (zleaf 1295 21217282 (by decide) k1295.down)) (zjoin 1296 1 1 (zleaf 1296 21233666 (by decide) k1296.down) (zleaf 1297 21250050 (by decide) k1297.down)))) (zjoin 1298 4 4 (zjoin 1298 2 2 (zjoin 1298 1 1 (zleaf 1298 21266434 (by decide) k1298.down) (zleaf 1299 21282818 (by decide) k1299.down)) (zjoin 1300 1 1 (zleaf 1300 21299202 (by decide) k1300.down) (zleaf 1301 21315586 (by decide) k1301.down))) (zjoin 1302 2 2 (zjoin 1302 1 1 (zleaf 1302 21331970 (by decide) k1302.down) (zleaf 1303 21348354 (by decide) k1303.down)) (zjoin 1304 1 1 (zleaf 1304 21364738 (by decide) k1304.down) (zleaf 1305 21381122 (by decide) k1305.down)))))) (zjoin 1306 15 16 (zjoin 1306 7 8 (zjoin 1306 3 4 (zjoin 1306 1 2 (zleaf 1306 21397506 (by decide) k1306.down) (zjoin 1307 1 1 (zleaf 1307 21413890 (by decide) k1307.down) (zleaf 1308 21430274 (by decide) k1308.down))) (zjoin 1309 2 2 (zjoin 1309 1 1 (zleaf 1309 21446658 (by decide) k1309.down) (zleaf 1310 21463042 (by decide) k1310.down)) (zjoin 1311 1 1 (zleaf 1311 21479426 (by decide) k1311.down) (zleaf 1312 21495810 (by decide) k1312.down)))) (zjoin 1313 4 4 (zjoin 1313 2 2 (zjoin 1313 1 1 (zleaf 1313 21512194 (by decide) k1313.down) (zleaf 1314 21528578 (by decide) k1314.down)) (zjoin 1315 1 1 (zleaf 1315 21544962 (by decide) k1315.down) (zleaf 1316 21561346 (by decide) k1316.down))) (zjoin 1317 2 2 (zjoin 1317 1 1 (zleaf 1317 21577730 (by decide) k1317.down) (zleaf 1318 21594114 (by decide) k1318.down)) (zjoin 1319 1 1 (zleaf 1319 21610498 (by decide) k1319.down) (zleaf 1320 21626882 (by decide) k1320.down))))) (zjoin 1321 8 8 (zjoin 1321 4 4 (zjoin 1321 2 2 (zjoin 1321 1 1 (zleaf 1321 21643266 (by decide) k1321.down) (zleaf 1322 21659650 (by decide) k1322.down)) (zjoin 1323 1 1 (zleaf 1323 21676034 (by decide) k1323.down) (zleaf 1324 21692418 (by decide) k1324.down))) (zjoin 1325 2 2 (zjoin 1325 1 1 (zleaf 1325 21708802 (by decide) k1325.down) (zleaf 1326 21725186 (by decide) k1326.down)) (zjoin 1327 1 1 (zleaf 1327 21741570 (by decide) k1327.down) (zleaf 1328 21757954 (by decide) k1328.down)))) (zjoin 1329 4 4 (zjoin 1329 2 2 (zjoin 1329 1 1 (zleaf 1329 21774338 (by decide) k1329.down) (zleaf 1330 21790722 (by decide) k1330.down)) (zjoin 1331 1 1 (zleaf 1331 21807106 (by decide) k1331.down) (zleaf 1332 21823490 (by decide) k1332.down))) (zjoin 1333 2 2 (zjoin 1333 1 1 (zleaf 1333 21839874 (by decide) k1333.down) (zleaf 1334 21856258 (by decide) k1334.down)) (zjoin 1335 1 1 (zleaf 1335 21872642 (by decide) k1335.down) (zleaf 1336 21889026 (by decide) k1336.down)))))))) (zjoin 1337 61 61 (zjoin 1337 30 31 (zjoin 1337 15 15 (zjoin 1337 7 8 (zjoin 1337 3 4 (zjoin 1337 1 2 (zleaf 1337 21905410 (by decide) k1337.down) (zjoin 1338 1 1 (zleaf 1338 21921794 (by decide) k1338.down) (zleaf 1339 21938178 (by decide) k1339.down))) (zjoin 1340 2 2 (zjoin 1340 1 1 (zleaf 1340 21954562 (by decide) k1340.down) (zleaf 1341 21970946 (by decide) k1341.down)) (zjoin 1342 1 1 (zleaf 1342 21987330 (by decide) k1342.down) (zleaf 1343 22003714 (by decide) k1343.down)))) (zjoin 1344 4 4 (zjoin 1344 2 2 (zjoin 1344 1 1 (zleaf 1344 22020098 (by decide) k1344.down) (zleaf 1345 22036482 (by decide) k1345.down)) (zjoin 1346 1 1 (zleaf 1346 22052866 (by decide) k1346.down) (zleaf 1347 22069250 (by decide) k1347.down))) (zjoin 1348 2 2 (zjoin 1348 1 1 (zleaf 1348 22085634 (by decide) k1348.down) (zleaf 1349 22102018 (by decide) k1349.down)) (zjoin 1350 1 1 (zleaf 1350 22118402 (by decide) k1350.down) (zleaf 1351 22134786 (by decide) k1351.down))))) (zjoin 1352 7 8 (zjoin 1352 3 4 (zjoin 1352 1 2 (zleaf 1352 22151170 (by decide) k1352.down) (zjoin 1353 1 1 (zleaf 1353 22167554 (by decide) k1353.down) (zleaf 1354 22183938 (by decide) k1354.down))) (zjoin 1355 2 2 (zjoin 1355 1 1 (zleaf 1355 22200322 (by decide) k1355.down) (zleaf 1356 22216706 (by decide) k1356.down)) (zjoin 1357 1 1 (zleaf 1357 22233090 (by decide) k1357.down) (zleaf 1358 22249474 (by decide) k1358.down)))) (zjoin 1359 4 4 (zjoin 1359 2 2 (zjoin 1359 1 1 (zleaf 1359 22265858 (by decide) k1359.down) (zleaf 1360 22282242 (by decide) k1360.down)) (zjoin 1361 1 1 (zleaf 1361 22298626 (by decide) k1361.down) (zleaf 1362 22315010 (by decide) k1362.down))) (zjoin 1363 2 2 (zjoin 1363 1 1 (zleaf 1363 22331394 (by decide) k1363.down) (zleaf 1364 22347778 (by decide) k1364.down)) (zjoin 1365 1 1 (zleaf 1365 22364162 (by decide) k1365.down) (zleaf 1366 22380546 (by decide) k1366.down)))))) (zjoin 1367 15 16 (zjoin 1367 7 8 (zjoin 1367 3 4 (zjoin 1367 1 2 (zleaf 1367 22396930 (by decide) k1367.down) (zjoin 1368 1 1 (zleaf 1368 22413314 (by decide) k1368.down) (zleaf 1369 22429698 (by decide) k1369.down))) (zjoin 1370 2 2 (zjoin 1370 1 1 (zleaf 1370 22446082 (by decide) k1370.down) (zleaf 1371 22462466 (by decide) k1371.down)) (zjoin 1372 1 1 (zleaf 1372 22478850 (by decide) k1372.down) (zleaf 1373 22495234 (by decide) k1373.down)))) (zjoin 1374 4 4 (zjoin 1374 2 2 (zjoin 1374 1 1 (zleaf 1374 22511618 (by decide) k1374.down) (zleaf 1375 22528002 (by decide) k1375.down)) (zjoin 1376 1 1 (zleaf 1376 22544386 (by decide) k1376.down) (zleaf 1377 22560770 (by decide) k1377.down))) (zjoin 1378 2 2 (zjoin 1378 1 1 (zleaf 1378 22577154 (by decide) k1378.down) (zleaf 1379 22593538 (by decide) k1379.down)) (zjoin 1380 1 1 (zleaf 1380 22609922 (by decide) k1380.down) (zleaf 1381 22626306 (by decide) k1381.down))))) (zjoin 1382 8 8 (zjoin 1382 4 4 (zjoin 1382 2 2 (zjoin 1382 1 1 (zleaf 1382 22642690 (by decide) k1382.down) (zleaf 1383 22659074 (by decide) k1383.down)) (zjoin 1384 1 1 (zleaf 1384 22675458 (by decide) k1384.down) (zleaf 1385 22691842 (by decide) k1385.down))) (zjoin 1386 2 2 (zjoin 1386 1 1 (zleaf 1386 22708226 (by decide) k1386.down) (zleaf 1387 22724610 (by decide) k1387.down)) (zjoin 1388 1 1 (zleaf 1388 22740994 (by decide) k1388.down) (zleaf 1389 22757378 (by decide) k1389.down)))) (zjoin 1390 4 4 (zjoin 1390 2 2 (zjoin 1390 1 1 (zleaf 1390 22773762 (by decide) k1390.down) (zleaf 1391 22790146 (by decide) k1391.down)) (zjoin 1392 1 1 (zleaf 1392 22806530 (by decide) k1392.down) (zleaf 1393 22822914 (by decide) k1393.down))) (zjoin 1394 2 2 (zjoin 1394 1 1 (zleaf 1394 22839298 (by decide) k1394.down) (zleaf 1395 22855682 (by decide) k1395.down)) (zjoin 1396 1 1 (zleaf 1396 22872066 (by decide) k1396.down) (zleaf 1397 22888450 (by decide) k1397.down))))))) (zjoin 1398 30 31 (zjoin 1398 15 15 (zjoin 1398 7 8 (zjoin 1398 3 4 (zjoin 1398 1 2 (zleaf 1398 22904834 (by decide) k1398.down) (zjoin 1399 1 1 (zleaf 1399 22921218 (by decide) k1399.down) (zleaf 1400 22937602 (by decide) k1400.down))) (zjoin 1401 2 2 (zjoin 1401 1 1 (zleaf 1401 22953986 (by decide) k1401.down) (zleaf 1402 22970370 (by decide) k1402.down)) (zjoin 1403 1 1 (zleaf 1403 22986754 (by decide) k1403.down) (zleaf 1404 23003138 (by decide) k1404.down)))) (zjoin 1405 4 4 (zjoin 1405 2 2 (zjoin 1405 1 1 (zleaf 1405 23019522 (by decide) k1405.down) (zleaf 1406 23035906 (by decide) k1406.down)) (zjoin 1407 1 1 (zleaf 1407 23052290 (by decide) k1407.down) (zleaf 1408 23068674 (by decide) k1408.down))) (zjoin 1409 2 2 (zjoin 1409 1 1 (zleaf 1409 23085058 (by decide) k1409.down) (zleaf 1410 23101442 (by decide) k1410.down)) (zjoin 1411 1 1 (zleaf 1411 23117826 (by decide) k1411.down) (zleaf 1412 23134210 (by decide) k1412.down))))) (zjoin 1413 7 8 (zjoin 1413 3 4 (zjoin 1413 1 2 (zleaf 1413 23150594 (by decide) k1413.down) (zjoin 1414 1 1 (zleaf 1414 23166978 (by decide) k1414.down) (zleaf 1415 23183362 (by decide) k1415.down))) (zjoin 1416 2 2 (zjoin 1416 1 1 (zleaf 1416 23199746 (by decide) k1416.down) (zleaf 1417 23216130 (by decide) k1417.down)) (zjoin 1418 1 1 (zleaf 1418 23232514 (by decide) k1418.down) (zleaf 1419 23248898 (by decide) k1419.down)))) (zjoin 1420 4 4 (zjoin 1420 2 2 (zjoin 1420 1 1 (zleaf 1420 23265282 (by decide) k1420.down) (zleaf 1421 23281666 (by decide) k1421.down)) (zjoin 1422 1 1 (zleaf 1422 23298050 (by decide) k1422.down) (zleaf 1423 23314434 (by decide) k1423.down))) (zjoin 1424 2 2 (zjoin 1424 1 1 (zleaf 1424 23330818 (by decide) k1424.down) (zleaf 1425 23347202 (by decide) k1425.down)) (zjoin 1426 1 1 (zleaf 1426 23363586 (by decide) k1426.down) (zleaf 1427 23379970 (by decide) k1427.down)))))) (zjoin 1428 15 16 (zjoin 1428 7 8 (zjoin 1428 3 4 (zjoin 1428 1 2 (zleaf 1428 23396354 (by decide) k1428.down) (zjoin 1429 1 1 (zleaf 1429 23412738 (by decide) k1429.down) (zleaf 1430 23429122 (by decide) k1430.down))) (zjoin 1431 2 2 (zjoin 1431 1 1 (zleaf 1431 23445506 (by decide) k1431.down) (zleaf 1432 23461890 (by decide) k1432.down)) (zjoin 1433 1 1 (zleaf 1433 23478274 (by decide) k1433.down) (zleaf 1434 23494658 (by decide) k1434.down)))) (zjoin 1435 4 4 (zjoin 1435 2 2 (zjoin 1435 1 1 (zleaf 1435 23511042 (by decide) k1435.down) (zleaf 1436 23527426 (by decide) k1436.down)) (zjoin 1437 1 1 (zleaf 1437 23543810 (by decide) k1437.down) (zleaf 1438 23560194 (by decide) k1438.down))) (zjoin 1439 2 2 (zjoin 1439 1 1 (zleaf 1439 23576578 (by decide) k1439.down) (zleaf 1440 23592962 (by decide) k1440.down)) (zjoin 1441 1 1 (zleaf 1441 23609346 (by decide) k1441.down) (zleaf 1442 23625730 (by decide) k1442.down))))) (zjoin 1443 8 8 (zjoin 1443 4 4 (zjoin 1443 2 2 (zjoin 1443 1 1 (zleaf 1443 23642114 (by decide) k1443.down) (zleaf 1444 23658498 (by decide) k1444.down)) (zjoin 1445 1 1 (zleaf 1445 23674882 (by decide) k1445.down) (zleaf 1446 23691266 (by decide) k1446.down))) (zjoin 1447 2 2 (zjoin 1447 1 1 (zleaf 1447 23707650 (by decide) k1447.down) (zleaf 1448 23724034 (by decide) k1448.down)) (zjoin 1449 1 1 (zleaf 1449 23740418 (by decide) k1449.down) (zleaf 1450 23756802 (by decide) k1450.down)))) (zjoin 1451 4 4 (zjoin 1451 2 2 (zjoin 1451 1 1 (zleaf 1451 23773186 (by decide) k1451.down) (zleaf 1452 23789570 (by decide) k1452.down)) (zjoin 1453 1 1 (zleaf 1453 23805954 (by decide) k1453.down) (zleaf 1454 23822338 (by decide) k1454.down))) (zjoin 1455 2 2 (zjoin 1455 1 1 (zleaf 1455 23838722 (by decide) k1455.down) (zleaf 1456 23855106 (by decide) k1456.down)) (zjoin 1457 1 1 (zleaf 1457 23871490 (by decide) k1457.down) (zleaf 1458 23887874 (by decide) k1458.down)))))))))) (zjoin 1459 243 244 (zjoin 1459 121 122 (zjoin 1459 60 61 (zjoin 1459 30 30 (zjoin 1459 15 15 (zjoin 1459 7 8 (zjoin 1459 3 4 (zjoin 1459 1 2 (zleaf 1459 23904258 (by decide) k1459.down) (zjoin 1460 1 1 (zleaf 1460 23920642 (by decide) k1460.down) (zleaf 1461 23937026 (by decide) k1461.down))) (zjoin 1462 2 2 (zjoin 1462 1 1 (zleaf 1462 23953410 (by decide) k1462.down) (zleaf 1463 23969794 (by decide) k1463.down)) (zjoin 1464 1 1 (zleaf 1464 23986178 (by decide) k1464.down) (zleaf 1465 24002562 (by decide) k1465.down)))) (zjoin 1466 4 4 (zjoin 1466 2 2 (zjoin 1466 1 1 (zleaf 1466 24018946 (by decide) k1466.down) (zleaf 1467 24035330 (by decide) k1467.down)) (zjoin 1468 1 1 (zleaf 1468 24051714 (by decide) k1468.down) (zleaf 1469 24068098 (by decide) k1469.down))) (zjoin 1470 2 2 (zjoin 1470 1 1 (zleaf 1470 24084482 (by decide) k1470.down) (zleaf 1471 24100866 (by decide) k1471.down)) (zjoin 1472 1 1 (zleaf 1472 24117250 (by decide) k1472.down) (zleaf 1473 24133634 (by decide) k1473.down))))) (zjoin 1474 7 8 (zjoin 1474 3 4 (zjoin 1474 1 2 (zleaf 1474 24150018 (by decide) k1474.down) (zjoin 1475 1 1 (zleaf 1475 24166402 (by decide) k1475.down) (zleaf 1476 24182786 (by decide) k1476.down))) (zjoin 1477 2 2 (zjoin 1477 1 1 (zleaf 1477 24199170 (by decide) k1477.down) (zleaf 1478 24215554 (by decide) k1478.down)) (zjoin 1479 1 1 (zleaf 1479 24231938 (by decide) k1479.down) (zleaf 1480 24248322 (by decide) k1480.down)))) (zjoin 1481 4 4 (zjoin 1481 2 2 (zjoin 1481 1 1 (zleaf 1481 24264706 (by decide) k1481.down) (zleaf 1482 24281090 (by decide) k1482.down)) (zjoin 1483 1 1 (zleaf 1483 24297474 (by decide) k1483.down) (zleaf 1484 24313858 (by decide) k1484.down))) (zjoin 1485 2 2 (zjoin 1485 1 1 (zleaf 1485 24330242 (by decide) k1485.down) (zleaf 1486 24346626 (by decide) k1486.down)) (zjoin 1487 1 1 (zleaf 1487 24363010 (by decide) k1487.down) (zleaf 1488 24379394 (by decide) k1488.down)))))) (zjoin 1489 15 15 (zjoin 1489 7 8 (zjoin 1489 3 4 (zjoin 1489 1 2 (zleaf 1489 24395778 (by decide) k1489.down) (zjoin 1490 1 1 (zleaf 1490 24412162 (by decide) k1490.down) (zleaf 1491 24428546 (by decide) k1491.down))) (zjoin 1492 2 2 (zjoin 1492 1 1 (zleaf 1492 24444930 (by decide) k1492.down) (zleaf 1493 24461314 (by decide) k1493.down)) (zjoin 1494 1 1 (zleaf 1494 24477698 (by decide) k1494.down) (zleaf 1495 24494082 (by decide) k1495.down)))) (zjoin 1496 4 4 (zjoin 1496 2 2 (zjoin 1496 1 1 (zleaf 1496 24510466 (by decide) k1496.down) (zleaf 1497 24526850 (by decide) k1497.down)) (zjoin 1498 1 1 (zleaf 1498 24543234 (by decide) k1498.down) (zleaf 1499 24559618 (by decide) k1499.down))) (zjoin 1500 2 2 (zjoin 1500 1 1 (zleaf 1500 24576002 (by decide) k1500.down) (zleaf 1501 24592386 (by decide) k1501.down)) (zjoin 1502 1 1 (zleaf 1502 24608770 (by decide) k1502.down) (zleaf 1503 24625154 (by decide) k1503.down))))) (zjoin 1504 7 8 (zjoin 1504 3 4 (zjoin 1504 1 2 (zleaf 1504 24641538 (by decide) k1504.down) (zjoin 1505 1 1 (zleaf 1505 24657922 (by decide) k1505.down) (zleaf 1506 24674306 (by decide) k1506.down))) (zjoin 1507 2 2 (zjoin 1507 1 1 (zleaf 1507 24690690 (by decide) k1507.down) (zleaf 1508 24707074 (by decide) k1508.down)) (zjoin 1509 1 1 (zleaf 1509 24723458 (by decide) k1509.down) (zleaf 1510 24739842 (by decide) k1510.down)))) (zjoin 1511 4 4 (zjoin 1511 2 2 (zjoin 1511 1 1 (zleaf 1511 24756226 (by decide) k1511.down) (zleaf 1512 24772610 (by decide) k1512.down)) (zjoin 1513 1 1 (zleaf 1513 24788994 (by decide) k1513.down) (zleaf 1514 24805378 (by decide) k1514.down))) (zjoin 1515 2 2 (zjoin 1515 1 1 (zleaf 1515 24821762 (by decide) k1515.down) (zleaf 1516 24838146 (by decide) k1516.down)) (zjoin 1517 1 1 (zleaf 1517 24854530 (by decide) k1517.down) (zleaf 1518 24870914 (by decide) k1518.down))))))) (zjoin 1519 30 31 (zjoin 1519 15 15 (zjoin 1519 7 8 (zjoin 1519 3 4 (zjoin 1519 1 2 (zleaf 1519 24887298 (by decide) k1519.down) (zjoin 1520 1 1 (zleaf 1520 24903682 (by decide) k1520.down) (zleaf 1521 24920066 (by decide) k1521.down))) (zjoin 1522 2 2 (zjoin 1522 1 1 (zleaf 1522 24936450 (by decide) k1522.down) (zleaf 1523 24952834 (by decide) k1523.down)) (zjoin 1524 1 1 (zleaf 1524 24969218 (by decide) k1524.down) (zleaf 1525 24985602 (by decide) k1525.down)))) (zjoin 1526 4 4 (zjoin 1526 2 2 (zjoin 1526 1 1 (zleaf 1526 25001986 (by decide) k1526.down) (zleaf 1527 25018370 (by decide) k1527.down)) (zjoin 1528 1 1 (zleaf 1528 25034754 (by decide) k1528.down) (zleaf 1529 25051138 (by decide) k1529.down))) (zjoin 1530 2 2 (zjoin 1530 1 1 (zleaf 1530 25067522 (by decide) k1530.down) (zleaf 1531 25083906 (by decide) k1531.down)) (zjoin 1532 1 1 (zleaf 1532 25100290 (by decide) k1532.down) (zleaf 1533 25116674 (by decide) k1533.down))))) (zjoin 1534 7 8 (zjoin 1534 3 4 (zjoin 1534 1 2 (zleaf 1534 25133058 (by decide) k1534.down) (zjoin 1535 1 1 (zleaf 1535 25149442 (by decide) k1535.down) (zleaf 1536 25165826 (by decide) k1536.down))) (zjoin 1537 2 2 (zjoin 1537 1 1 (zleaf 1537 25182210 (by decide) k1537.down) (zleaf 1538 25198594 (by decide) k1538.down)) (zjoin 1539 1 1 (zleaf 1539 25214978 (by decide) k1539.down) (zleaf 1540 25231362 (by decide) k1540.down)))) (zjoin 1541 4 4 (zjoin 1541 2 2 (zjoin 1541 1 1 (zleaf 1541 25247746 (by decide) k1541.down) (zleaf 1542 25264130 (by decide) k1542.down)) (zjoin 1543 1 1 (zleaf 1543 25280514 (by decide) k1543.down) (zleaf 1544 25296898 (by decide) k1544.down))) (zjoin 1545 2 2 (zjoin 1545 1 1 (zleaf 1545 25313282 (by decide) k1545.down) (zleaf 1546 25329666 (by decide) k1546.down)) (zjoin 1547 1 1 (zleaf 1547 25346050 (by decide) k1547.down) (zleaf 1548 25362434 (by decide) k1548.down)))))) (zjoin 1549 15 16 (zjoin 1549 7 8 (zjoin 1549 3 4 (zjoin 1549 1 2 (zleaf 1549 25378818 (by decide) k1549.down) (zjoin 1550 1 1 (zleaf 1550 25395202 (by decide) k1550.down) (zleaf 1551 25411586 (by decide) k1551.down))) (zjoin 1552 2 2 (zjoin 1552 1 1 (zleaf 1552 25427970 (by decide) k1552.down) (zleaf 1553 25444354 (by decide) k1553.down)) (zjoin 1554 1 1 (zleaf 1554 25460738 (by decide) k1554.down) (zleaf 1555 25477122 (by decide) k1555.down)))) (zjoin 1556 4 4 (zjoin 1556 2 2 (zjoin 1556 1 1 (zleaf 1556 25493506 (by decide) k1556.down) (zleaf 1557 25509890 (by decide) k1557.down)) (zjoin 1558 1 1 (zleaf 1558 25526274 (by decide) k1558.down) (zleaf 1559 25542658 (by decide) k1559.down))) (zjoin 1560 2 2 (zjoin 1560 1 1 (zleaf 1560 25559042 (by decide) k1560.down) (zleaf 1561 25575426 (by decide) k1561.down)) (zjoin 1562 1 1 (zleaf 1562 25591810 (by decide) k1562.down) (zleaf 1563 25608194 (by decide) k1563.down))))) (zjoin 1564 8 8 (zjoin 1564 4 4 (zjoin 1564 2 2 (zjoin 1564 1 1 (zleaf 1564 25624578 (by decide) k1564.down) (zleaf 1565 25640962 (by decide) k1565.down)) (zjoin 1566 1 1 (zleaf 1566 25657346 (by decide) k1566.down) (zleaf 1567 25673730 (by decide) k1567.down))) (zjoin 1568 2 2 (zjoin 1568 1 1 (zleaf 1568 25690114 (by decide) k1568.down) (zleaf 1569 25706498 (by decide) k1569.down)) (zjoin 1570 1 1 (zleaf 1570 25722882 (by decide) k1570.down) (zleaf 1571 25739266 (by decide) k1571.down)))) (zjoin 1572 4 4 (zjoin 1572 2 2 (zjoin 1572 1 1 (zleaf 1572 25755650 (by decide) k1572.down) (zleaf 1573 25772034 (by decide) k1573.down)) (zjoin 1574 1 1 (zleaf 1574 25788418 (by decide) k1574.down) (zleaf 1575 25804802 (by decide) k1575.down))) (zjoin 1576 2 2 (zjoin 1576 1 1 (zleaf 1576 25821186 (by decide) k1576.down) (zleaf 1577 25837570 (by decide) k1577.down)) (zjoin 1578 1 1 (zleaf 1578 25853954 (by decide) k1578.down) (zleaf 1579 25870338 (by decide) k1579.down)))))))) (zjoin 1580 61 61 (zjoin 1580 30 31 (zjoin 1580 15 15 (zjoin 1580 7 8 (zjoin 1580 3 4 (zjoin 1580 1 2 (zleaf 1580 25886722 (by decide) k1580.down) (zjoin 1581 1 1 (zleaf 1581 25903106 (by decide) k1581.down) (zleaf 1582 25919490 (by decide) k1582.down))) (zjoin 1583 2 2 (zjoin 1583 1 1 (zleaf 1583 25935874 (by decide) k1583.down) (zleaf 1584 25952258 (by decide) k1584.down)) (zjoin 1585 1 1 (zleaf 1585 25968642 (by decide) k1585.down) (zleaf 1586 25985026 (by decide) k1586.down)))) (zjoin 1587 4 4 (zjoin 1587 2 2 (zjoin 1587 1 1 (zleaf 1587 26001410 (by decide) k1587.down) (zleaf 1588 26017794 (by decide) k1588.down)) (zjoin 1589 1 1 (zleaf 1589 26034178 (by decide) k1589.down) (zleaf 1590 26050562 (by decide) k1590.down))) (zjoin 1591 2 2 (zjoin 1591 1 1 (zleaf 1591 26066946 (by decide) k1591.down) (zleaf 1592 26083330 (by decide) k1592.down)) (zjoin 1593 1 1 (zleaf 1593 26099714 (by decide) k1593.down) (zleaf 1594 26116098 (by decide) k1594.down))))) (zjoin 1595 7 8 (zjoin 1595 3 4 (zjoin 1595 1 2 (zleaf 1595 26132482 (by decide) k1595.down) (zjoin 1596 1 1 (zleaf 1596 26148866 (by decide) k1596.down) (zleaf 1597 26165250 (by decide) k1597.down))) (zjoin 1598 2 2 (zjoin 1598 1 1 (zleaf 1598 26181634 (by decide) k1598.down) (zleaf 1599 26198018 (by decide) k1599.down)) (zjoin 1600 1 1 (zleaf 1600 26214402 (by decide) k1600.down) (zleaf 1601 26230786 (by decide) k1601.down)))) (zjoin 1602 4 4 (zjoin 1602 2 2 (zjoin 1602 1 1 (zleaf 1602 26247170 (by decide) k1602.down) (zleaf 1603 26263554 (by decide) k1603.down)) (zjoin 1604 1 1 (zleaf 1604 26279938 (by decide) k1604.down) (zleaf 1605 26296322 (by decide) k1605.down))) (zjoin 1606 2 2 (zjoin 1606 1 1 (zleaf 1606 26312706 (by decide) k1606.down) (zleaf 1607 26329090 (by decide) k1607.down)) (zjoin 1608 1 1 (zleaf 1608 26345474 (by decide) k1608.down) (zleaf 1609 26361858 (by decide) k1609.down)))))) (zjoin 1610 15 16 (zjoin 1610 7 8 (zjoin 1610 3 4 (zjoin 1610 1 2 (zleaf 1610 26378242 (by decide) k1610.down) (zjoin 1611 1 1 (zleaf 1611 26394626 (by decide) k1611.down) (zleaf 1612 26411010 (by decide) k1612.down))) (zjoin 1613 2 2 (zjoin 1613 1 1 (zleaf 1613 26427394 (by decide) k1613.down) (zleaf 1614 26443778 (by decide) k1614.down)) (zjoin 1615 1 1 (zleaf 1615 26460162 (by decide) k1615.down) (zleaf 1616 26476546 (by decide) k1616.down)))) (zjoin 1617 4 4 (zjoin 1617 2 2 (zjoin 1617 1 1 (zleaf 1617 26492930 (by decide) k1617.down) (zleaf 1618 26509314 (by decide) k1618.down)) (zjoin 1619 1 1 (zleaf 1619 26525698 (by decide) k1619.down) (zleaf 1620 26542082 (by decide) k1620.down))) (zjoin 1621 2 2 (zjoin 1621 1 1 (zleaf 1621 26558466 (by decide) k1621.down) (zleaf 1622 26574850 (by decide) k1622.down)) (zjoin 1623 1 1 (zleaf 1623 26591234 (by decide) k1623.down) (zleaf 1624 26607618 (by decide) k1624.down))))) (zjoin 1625 8 8 (zjoin 1625 4 4 (zjoin 1625 2 2 (zjoin 1625 1 1 (zleaf 1625 26624002 (by decide) k1625.down) (zleaf 1626 26640386 (by decide) k1626.down)) (zjoin 1627 1 1 (zleaf 1627 26656770 (by decide) k1627.down) (zleaf 1628 26673154 (by decide) k1628.down))) (zjoin 1629 2 2 (zjoin 1629 1 1 (zleaf 1629 26689538 (by decide) k1629.down) (zleaf 1630 26705922 (by decide) k1630.down)) (zjoin 1631 1 1 (zleaf 1631 26722306 (by decide) k1631.down) (zleaf 1632 26738690 (by decide) k1632.down)))) (zjoin 1633 4 4 (zjoin 1633 2 2 (zjoin 1633 1 1 (zleaf 1633 26755074 (by decide) k1633.down) (zleaf 1634 26771458 (by decide) k1634.down)) (zjoin 1635 1 1 (zleaf 1635 26787842 (by decide) k1635.down) (zleaf 1636 26804226 (by decide) k1636.down))) (zjoin 1637 2 2 (zjoin 1637 1 1 (zleaf 1637 26820610 (by decide) k1637.down) (zleaf 1638 26836994 (by decide) k1638.down)) (zjoin 1639 1 1 (zleaf 1639 26853378 (by decide) k1639.down) (zleaf 1640 26869762 (by decide) k1640.down))))))) (zjoin 1641 30 31 (zjoin 1641 15 15 (zjoin 1641 7 8 (zjoin 1641 3 4 (zjoin 1641 1 2 (zleaf 1641 26886146 (by decide) k1641.down) (zjoin 1642 1 1 (zleaf 1642 26902530 (by decide) k1642.down) (zleaf 1643 26918914 (by decide) k1643.down))) (zjoin 1644 2 2 (zjoin 1644 1 1 (zleaf 1644 26935298 (by decide) k1644.down) (zleaf 1645 26951682 (by decide) k1645.down)) (zjoin 1646 1 1 (zleaf 1646 26968066 (by decide) k1646.down) (zleaf 1647 26984450 (by decide) k1647.down)))) (zjoin 1648 4 4 (zjoin 1648 2 2 (zjoin 1648 1 1 (zleaf 1648 27000834 (by decide) k1648.down) (zleaf 1649 27017218 (by decide) k1649.down)) (zjoin 1650 1 1 (zleaf 1650 27033602 (by decide) k1650.down) (zleaf 1651 27049986 (by decide) k1651.down))) (zjoin 1652 2 2 (zjoin 1652 1 1 (zleaf 1652 27066370 (by decide) k1652.down) (zleaf 1653 27082754 (by decide) k1653.down)) (zjoin 1654 1 1 (zleaf 1654 27099138 (by decide) k1654.down) (zleaf 1655 27115522 (by decide) k1655.down))))) (zjoin 1656 7 8 (zjoin 1656 3 4 (zjoin 1656 1 2 (zleaf 1656 27131906 (by decide) k1656.down) (zjoin 1657 1 1 (zleaf 1657 27148290 (by decide) k1657.down) (zleaf 1658 27164674 (by decide) k1658.down))) (zjoin 1659 2 2 (zjoin 1659 1 1 (zleaf 1659 27181058 (by decide) k1659.down) (zleaf 1660 27197442 (by decide) k1660.down)) (zjoin 1661 1 1 (zleaf 1661 27213826 (by decide) k1661.down) (zleaf 1662 27230210 (by decide) k1662.down)))) (zjoin 1663 4 4 (zjoin 1663 2 2 (zjoin 1663 1 1 (zleaf 1663 27246594 (by decide) k1663.down) (zleaf 1664 27262978 (by decide) k1664.down)) (zjoin 1665 1 1 (zleaf 1665 27279362 (by decide) k1665.down) (zleaf 1666 27295746 (by decide) k1666.down))) (zjoin 1667 2 2 (zjoin 1667 1 1 (zleaf 1667 27312130 (by decide) k1667.down) (zleaf 1668 27328514 (by decide) k1668.down)) (zjoin 1669 1 1 (zleaf 1669 27344898 (by decide) k1669.down) (zleaf 1670 27361282 (by decide) k1670.down)))))) (zjoin 1671 15 16 (zjoin 1671 7 8 (zjoin 1671 3 4 (zjoin 1671 1 2 (zleaf 1671 27377666 (by decide) k1671.down) (zjoin 1672 1 1 (zleaf 1672 27394050 (by decide) k1672.down) (zleaf 1673 27410434 (by decide) k1673.down))) (zjoin 1674 2 2 (zjoin 1674 1 1 (zleaf 1674 27426818 (by decide) k1674.down) (zleaf 1675 27443202 (by decide) k1675.down)) (zjoin 1676 1 1 (zleaf 1676 27459586 (by decide) k1676.down) (zleaf 1677 27475970 (by decide) k1677.down)))) (zjoin 1678 4 4 (zjoin 1678 2 2 (zjoin 1678 1 1 (zleaf 1678 27492354 (by decide) k1678.down) (zleaf 1679 27508738 (by decide) k1679.down)) (zjoin 1680 1 1 (zleaf 1680 27525122 (by decide) k1680.down) (zleaf 1681 27541506 (by decide) k1681.down))) (zjoin 1682 2 2 (zjoin 1682 1 1 (zleaf 1682 27557890 (by decide) k1682.down) (zleaf 1683 27574274 (by decide) k1683.down)) (zjoin 1684 1 1 (zleaf 1684 27590658 (by decide) k1684.down) (zleaf 1685 27607042 (by decide) k1685.down))))) (zjoin 1686 8 8 (zjoin 1686 4 4 (zjoin 1686 2 2 (zjoin 1686 1 1 (zleaf 1686 27623426 (by decide) k1686.down) (zleaf 1687 27639810 (by decide) k1687.down)) (zjoin 1688 1 1 (zleaf 1688 27656194 (by decide) k1688.down) (zleaf 1689 27672578 (by decide) k1689.down))) (zjoin 1690 2 2 (zjoin 1690 1 1 (zleaf 1690 27688962 (by decide) k1690.down) (zleaf 1691 27705346 (by decide) k1691.down)) (zjoin 1692 1 1 (zleaf 1692 27721730 (by decide) k1692.down) (zleaf 1693 27738114 (by decide) k1693.down)))) (zjoin 1694 4 4 (zjoin 1694 2 2 (zjoin 1694 1 1 (zleaf 1694 27754498 (by decide) k1694.down) (zleaf 1695 27770882 (by decide) k1695.down)) (zjoin 1696 1 1 (zleaf 1696 27787266 (by decide) k1696.down) (zleaf 1697 27803650 (by decide) k1697.down))) (zjoin 1698 2 2 (zjoin 1698 1 1 (zleaf 1698 27820034 (by decide) k1698.down) (zleaf 1699 27836418 (by decide) k1699.down)) (zjoin 1700 1 1 (zleaf 1700 27852802 (by decide) k1700.down) (zleaf 1701 27869186 (by decide) k1701.down))))))))) (zjoin 1702 122 122 (zjoin 1702 61 61 (zjoin 1702 30 31 (zjoin 1702 15 15 (zjoin 1702 7 8 (zjoin 1702 3 4 (zjoin 1702 1 2 (zleaf 1702 27885570 (by decide) k1702.down) (zjoin 1703 1 1 (zleaf 1703 27901954 (by decide) k1703.down) (zleaf 1704 27918338 (by decide) k1704.down))) (zjoin 1705 2 2 (zjoin 1705 1 1 (zleaf 1705 27934722 (by decide) k1705.down) (zleaf 1706 27951106 (by decide) k1706.down)) (zjoin 1707 1 1 (zleaf 1707 27967490 (by decide) k1707.down) (zleaf 1708 27983874 (by decide) k1708.down)))) (zjoin 1709 4 4 (zjoin 1709 2 2 (zjoin 1709 1 1 (zleaf 1709 28000258 (by decide) k1709.down) (zleaf 1710 28016642 (by decide) k1710.down)) (zjoin 1711 1 1 (zleaf 1711 28033026 (by decide) k1711.down) (zleaf 1712 28049410 (by decide) k1712.down))) (zjoin 1713 2 2 (zjoin 1713 1 1 (zleaf 1713 28065794 (by decide) k1713.down) (zleaf 1714 28082178 (by decide) k1714.down)) (zjoin 1715 1 1 (zleaf 1715 28098562 (by decide) k1715.down) (zleaf 1716 28114946 (by decide) k1716.down))))) (zjoin 1717 7 8 (zjoin 1717 3 4 (zjoin 1717 1 2 (zleaf 1717 28131330 (by decide) k1717.down) (zjoin 1718 1 1 (zleaf 1718 28147714 (by decide) k1718.down) (zleaf 1719 28164098 (by decide) k1719.down))) (zjoin 1720 2 2 (zjoin 1720 1 1 (zleaf 1720 28180482 (by decide) k1720.down) (zleaf 1721 28196866 (by decide) k1721.down)) (zjoin 1722 1 1 (zleaf 1722 28213250 (by decide) k1722.down) (zleaf 1723 28229634 (by decide) k1723.down)))) (zjoin 1724 4 4 (zjoin 1724 2 2 (zjoin 1724 1 1 (zleaf 1724 28246018 (by decide) k1724.down) (zleaf 1725 28262402 (by decide) k1725.down)) (zjoin 1726 1 1 (zleaf 1726 28278786 (by decide) k1726.down) (zleaf 1727 28295170 (by decide) k1727.down))) (zjoin 1728 2 2 (zjoin 1728 1 1 (zleaf 1728 28311554 (by decide) k1728.down) (zleaf 1729 28327938 (by decide) k1729.down)) (zjoin 1730 1 1 (zleaf 1730 28344322 (by decide) k1730.down) (zleaf 1731 28360706 (by decide) k1731.down)))))) (zjoin 1732 15 16 (zjoin 1732 7 8 (zjoin 1732 3 4 (zjoin 1732 1 2 (zleaf 1732 28377090 (by decide) k1732.down) (zjoin 1733 1 1 (zleaf 1733 28393474 (by decide) k1733.down) (zleaf 1734 28409858 (by decide) k1734.down))) (zjoin 1735 2 2 (zjoin 1735 1 1 (zleaf 1735 28426242 (by decide) k1735.down) (zleaf 1736 28442626 (by decide) k1736.down)) (zjoin 1737 1 1 (zleaf 1737 28459010 (by decide) k1737.down) (zleaf 1738 28475394 (by decide) k1738.down)))) (zjoin 1739 4 4 (zjoin 1739 2 2 (zjoin 1739 1 1 (zleaf 1739 28491778 (by decide) k1739.down) (zleaf 1740 28508162 (by decide) k1740.down)) (zjoin 1741 1 1 (zleaf 1741 28524546 (by decide) k1741.down) (zleaf 1742 28540930 (by decide) k1742.down))) (zjoin 1743 2 2 (zjoin 1743 1 1 (zleaf 1743 28557314 (by decide) k1743.down) (zleaf 1744 28573698 (by decide) k1744.down)) (zjoin 1745 1 1 (zleaf 1745 28590082 (by decide) k1745.down) (zleaf 1746 28606466 (by decide) k1746.down))))) (zjoin 1747 8 8 (zjoin 1747 4 4 (zjoin 1747 2 2 (zjoin 1747 1 1 (zleaf 1747 28622850 (by decide) k1747.down) (zleaf 1748 28639234 (by decide) k1748.down)) (zjoin 1749 1 1 (zleaf 1749 28655618 (by decide) k1749.down) (zleaf 1750 28672002 (by decide) k1750.down))) (zjoin 1751 2 2 (zjoin 1751 1 1 (zleaf 1751 28688386 (by decide) k1751.down) (zleaf 1752 28704770 (by decide) k1752.down)) (zjoin 1753 1 1 (zleaf 1753 28721154 (by decide) k1753.down) (zleaf 1754 28737538 (by decide) k1754.down)))) (zjoin 1755 4 4 (zjoin 1755 2 2 (zjoin 1755 1 1 (zleaf 1755 28753922 (by decide) k1755.down) (zleaf 1756 28770306 (by decide) k1756.down)) (zjoin 1757 1 1 (zleaf 1757 28786690 (by decide) k1757.down) (zleaf 1758 28803074 (by decide) k1758.down))) (zjoin 1759 2 2 (zjoin 1759 1 1 (zleaf 1759 28819458 (by decide) k1759.down) (zleaf 1760 28835842 (by decide) k1760.down)) (zjoin 1761 1 1 (zleaf 1761 28852226 (by decide) k1761.down) (zleaf 1762 28868610 (by decide) k1762.down))))))) (zjoin 1763 30 31 (zjoin 1763 15 15 (zjoin 1763 7 8 (zjoin 1763 3 4 (zjoin 1763 1 2 (zleaf 1763 28884994 (by decide) k1763.down) (zjoin 1764 1 1 (zleaf 1764 28901378 (by decide) k1764.down) (zleaf 1765 28917762 (by decide) k1765.down))) (zjoin 1766 2 2 (zjoin 1766 1 1 (zleaf 1766 28934146 (by decide) k1766.down) (zleaf 1767 28950530 (by decide) k1767.down)) (zjoin 1768 1 1 (zleaf 1768 28966914 (by decide) k1768.down) (zleaf 1769 28983298 (by decide) k1769.down)))) (zjoin 1770 4 4 (zjoin 1770 2 2 (zjoin 1770 1 1 (zleaf 1770 28999682 (by decide) k1770.down) (zleaf 1771 29016066 (by decide) k1771.down)) (zjoin 1772 1 1 (zleaf 1772 29032450 (by decide) k1772.down) (zleaf 1773 29048834 (by decide) k1773.down))) (zjoin 1774 2 2 (zjoin 1774 1 1 (zleaf 1774 29065218 (by decide) k1774.down) (zleaf 1775 29081602 (by decide) k1775.down)) (zjoin 1776 1 1 (zleaf 1776 29097986 (by decide) k1776.down) (zleaf 1777 29114370 (by decide) k1777.down))))) (zjoin 1778 7 8 (zjoin 1778 3 4 (zjoin 1778 1 2 (zleaf 1778 29130754 (by decide) k1778.down) (zjoin 1779 1 1 (zleaf 1779 29147138 (by decide) k1779.down) (zleaf 1780 29163522 (by decide) k1780.down))) (zjoin 1781 2 2 (zjoin 1781 1 1 (zleaf 1781 29179906 (by decide) k1781.down) (zleaf 1782 29196290 (by decide) k1782.down)) (zjoin 1783 1 1 (zleaf 1783 29212674 (by decide) k1783.down) (zleaf 1784 29229058 (by decide) k1784.down)))) (zjoin 1785 4 4 (zjoin 1785 2 2 (zjoin 1785 1 1 (zleaf 1785 29245442 (by decide) k1785.down) (zleaf 1786 29261826 (by decide) k1786.down)) (zjoin 1787 1 1 (zleaf 1787 29278210 (by decide) k1787.down) (zleaf 1788 29294594 (by decide) k1788.down))) (zjoin 1789 2 2 (zjoin 1789 1 1 (zleaf 1789 29310978 (by decide) k1789.down) (zleaf 1790 29327362 (by decide) k1790.down)) (zjoin 1791 1 1 (zleaf 1791 29343746 (by decide) k1791.down) (zleaf 1792 29360130 (by decide) k1792.down)))))) (zjoin 1793 15 16 (zjoin 1793 7 8 (zjoin 1793 3 4 (zjoin 1793 1 2 (zleaf 1793 29376514 (by decide) k1793.down) (zjoin 1794 1 1 (zleaf 1794 29392898 (by decide) k1794.down) (zleaf 1795 29409282 (by decide) k1795.down))) (zjoin 1796 2 2 (zjoin 1796 1 1 (zleaf 1796 29425666 (by decide) k1796.down) (zleaf 1797 29442050 (by decide) k1797.down)) (zjoin 1798 1 1 (zleaf 1798 29458434 (by decide) k1798.down) (zleaf 1799 29474818 (by decide) k1799.down)))) (zjoin 1800 4 4 (zjoin 1800 2 2 (zjoin 1800 1 1 (zleaf 1800 29491202 (by decide) k1800.down) (zleaf 1801 29507586 (by decide) k1801.down)) (zjoin 1802 1 1 (zleaf 1802 29523970 (by decide) k1802.down) (zleaf 1803 29540354 (by decide) k1803.down))) (zjoin 1804 2 2 (zjoin 1804 1 1 (zleaf 1804 29556738 (by decide) k1804.down) (zleaf 1805 29573122 (by decide) k1805.down)) (zjoin 1806 1 1 (zleaf 1806 29589506 (by decide) k1806.down) (zleaf 1807 29605890 (by decide) k1807.down))))) (zjoin 1808 8 8 (zjoin 1808 4 4 (zjoin 1808 2 2 (zjoin 1808 1 1 (zleaf 1808 29622274 (by decide) k1808.down) (zleaf 1809 29638658 (by decide) k1809.down)) (zjoin 1810 1 1 (zleaf 1810 29655042 (by decide) k1810.down) (zleaf 1811 29671426 (by decide) k1811.down))) (zjoin 1812 2 2 (zjoin 1812 1 1 (zleaf 1812 29687810 (by decide) k1812.down) (zleaf 1813 29704194 (by decide) k1813.down)) (zjoin 1814 1 1 (zleaf 1814 29720578 (by decide) k1814.down) (zleaf 1815 29736962 (by decide) k1815.down)))) (zjoin 1816 4 4 (zjoin 1816 2 2 (zjoin 1816 1 1 (zleaf 1816 29753346 (by decide) k1816.down) (zleaf 1817 29769730 (by decide) k1817.down)) (zjoin 1818 1 1 (zleaf 1818 29786114 (by decide) k1818.down) (zleaf 1819 29802498 (by decide) k1819.down))) (zjoin 1820 2 2 (zjoin 1820 1 1 (zleaf 1820 29818882 (by decide) k1820.down) (zleaf 1821 29835266 (by decide) k1821.down)) (zjoin 1822 1 1 (zleaf 1822 29851650 (by decide) k1822.down) (zleaf 1823 29868034 (by decide) k1823.down)))))))) (zjoin 1824 61 61 (zjoin 1824 30 31 (zjoin 1824 15 15 (zjoin 1824 7 8 (zjoin 1824 3 4 (zjoin 1824 1 2 (zleaf 1824 29884418 (by decide) k1824.down) (zjoin 1825 1 1 (zleaf 1825 29900802 (by decide) k1825.down) (zleaf 1826 29917186 (by decide) k1826.down))) (zjoin 1827 2 2 (zjoin 1827 1 1 (zleaf 1827 29933570 (by decide) k1827.down) (zleaf 1828 29949954 (by decide) k1828.down)) (zjoin 1829 1 1 (zleaf 1829 29966338 (by decide) k1829.down) (zleaf 1830 29982722 (by decide) k1830.down)))) (zjoin 1831 4 4 (zjoin 1831 2 2 (zjoin 1831 1 1 (zleaf 1831 29999106 (by decide) k1831.down) (zleaf 1832 30015490 (by decide) k1832.down)) (zjoin 1833 1 1 (zleaf 1833 30031874 (by decide) k1833.down) (zleaf 1834 30048258 (by decide) k1834.down))) (zjoin 1835 2 2 (zjoin 1835 1 1 (zleaf 1835 30064642 (by decide) k1835.down) (zleaf 1836 30081026 (by decide) k1836.down)) (zjoin 1837 1 1 (zleaf 1837 30097410 (by decide) k1837.down) (zleaf 1838 30113794 (by decide) k1838.down))))) (zjoin 1839 7 8 (zjoin 1839 3 4 (zjoin 1839 1 2 (zleaf 1839 30130178 (by decide) k1839.down) (zjoin 1840 1 1 (zleaf 1840 30146562 (by decide) k1840.down) (zleaf 1841 30162946 (by decide) k1841.down))) (zjoin 1842 2 2 (zjoin 1842 1 1 (zleaf 1842 30179330 (by decide) k1842.down) (zleaf 1843 30195714 (by decide) k1843.down)) (zjoin 1844 1 1 (zleaf 1844 30212098 (by decide) k1844.down) (zleaf 1845 30228482 (by decide) k1845.down)))) (zjoin 1846 4 4 (zjoin 1846 2 2 (zjoin 1846 1 1 (zleaf 1846 30244866 (by decide) k1846.down) (zleaf 1847 30261250 (by decide) k1847.down)) (zjoin 1848 1 1 (zleaf 1848 30277634 (by decide) k1848.down) (zleaf 1849 30294018 (by decide) k1849.down))) (zjoin 1850 2 2 (zjoin 1850 1 1 (zleaf 1850 30310402 (by decide) k1850.down) (zleaf 1851 30326786 (by decide) k1851.down)) (zjoin 1852 1 1 (zleaf 1852 30343170 (by decide) k1852.down) (zleaf 1853 30359554 (by decide) k1853.down)))))) (zjoin 1854 15 16 (zjoin 1854 7 8 (zjoin 1854 3 4 (zjoin 1854 1 2 (zleaf 1854 30375938 (by decide) k1854.down) (zjoin 1855 1 1 (zleaf 1855 30392322 (by decide) k1855.down) (zleaf 1856 30408706 (by decide) k1856.down))) (zjoin 1857 2 2 (zjoin 1857 1 1 (zleaf 1857 30425090 (by decide) k1857.down) (zleaf 1858 30441474 (by decide) k1858.down)) (zjoin 1859 1 1 (zleaf 1859 30457858 (by decide) k1859.down) (zleaf 1860 30474242 (by decide) k1860.down)))) (zjoin 1861 4 4 (zjoin 1861 2 2 (zjoin 1861 1 1 (zleaf 1861 30490626 (by decide) k1861.down) (zleaf 1862 30507010 (by decide) k1862.down)) (zjoin 1863 1 1 (zleaf 1863 30523394 (by decide) k1863.down) (zleaf 1864 30539778 (by decide) k1864.down))) (zjoin 1865 2 2 (zjoin 1865 1 1 (zleaf 1865 30556162 (by decide) k1865.down) (zleaf 1866 30572546 (by decide) k1866.down)) (zjoin 1867 1 1 (zleaf 1867 30588930 (by decide) k1867.down) (zleaf 1868 30605314 (by decide) k1868.down))))) (zjoin 1869 8 8 (zjoin 1869 4 4 (zjoin 1869 2 2 (zjoin 1869 1 1 (zleaf 1869 30621698 (by decide) k1869.down) (zleaf 1870 30638082 (by decide) k1870.down)) (zjoin 1871 1 1 (zleaf 1871 30654466 (by decide) k1871.down) (zleaf 1872 30670850 (by decide) k1872.down))) (zjoin 1873 2 2 (zjoin 1873 1 1 (zleaf 1873 30687234 (by decide) k1873.down) (zleaf 1874 30703618 (by decide) k1874.down)) (zjoin 1875 1 1 (zleaf 1875 30720002 (by decide) k1875.down) (zleaf 1876 30736386 (by decide) k1876.down)))) (zjoin 1877 4 4 (zjoin 1877 2 2 (zjoin 1877 1 1 (zleaf 1877 30752770 (by decide) k1877.down) (zleaf 1878 30769154 (by decide) k1878.down)) (zjoin 1879 1 1 (zleaf 1879 30785538 (by decide) k1879.down) (zleaf 1880 30801922 (by decide) k1880.down))) (zjoin 1881 2 2 (zjoin 1881 1 1 (zleaf 1881 30818306 (by decide) k1881.down) (zleaf 1882 30834690 (by decide) k1882.down)) (zjoin 1883 1 1 (zleaf 1883 30851074 (by decide) k1883.down) (zleaf 1884 30867458 (by decide) k1884.down))))))) (zjoin 1885 30 31 (zjoin 1885 15 15 (zjoin 1885 7 8 (zjoin 1885 3 4 (zjoin 1885 1 2 (zleaf 1885 30883842 (by decide) k1885.down) (zjoin 1886 1 1 (zleaf 1886 30900226 (by decide) k1886.down) (zleaf 1887 30916610 (by decide) k1887.down))) (zjoin 1888 2 2 (zjoin 1888 1 1 (zleaf 1888 30932994 (by decide) k1888.down) (zleaf 1889 30949378 (by decide) k1889.down)) (zjoin 1890 1 1 (zleaf 1890 30965762 (by decide) k1890.down) (zleaf 1891 30982146 (by decide) k1891.down)))) (zjoin 1892 4 4 (zjoin 1892 2 2 (zjoin 1892 1 1 (zleaf 1892 30998530 (by decide) k1892.down) (zleaf 1893 31014914 (by decide) k1893.down)) (zjoin 1894 1 1 (zleaf 1894 31031298 (by decide) k1894.down) (zleaf 1895 31047682 (by decide) k1895.down))) (zjoin 1896 2 2 (zjoin 1896 1 1 (zleaf 1896 31064066 (by decide) k1896.down) (zleaf 1897 31080450 (by decide) k1897.down)) (zjoin 1898 1 1 (zleaf 1898 31096834 (by decide) k1898.down) (zleaf 1899 31113218 (by decide) k1899.down))))) (zjoin 1900 7 8 (zjoin 1900 3 4 (zjoin 1900 1 2 (zleaf 1900 31129602 (by decide) k1900.down) (zjoin 1901 1 1 (zleaf 1901 31145986 (by decide) k1901.down) (zleaf 1902 31162370 (by decide) k1902.down))) (zjoin 1903 2 2 (zjoin 1903 1 1 (zleaf 1903 31178754 (by decide) k1903.down) (zleaf 1904 31195138 (by decide) k1904.down)) (zjoin 1905 1 1 (zleaf 1905 31211522 (by decide) k1905.down) (zleaf 1906 31227906 (by decide) k1906.down)))) (zjoin 1907 4 4 (zjoin 1907 2 2 (zjoin 1907 1 1 (zleaf 1907 31244290 (by decide) k1907.down) (zleaf 1908 31260674 (by decide) k1908.down)) (zjoin 1909 1 1 (zleaf 1909 31277058 (by decide) k1909.down) (zleaf 1910 31293442 (by decide) k1910.down))) (zjoin 1911 2 2 (zjoin 1911 1 1 (zleaf 1911 31309826 (by decide) k1911.down) (zleaf 1912 31326210 (by decide) k1912.down)) (zjoin 1913 1 1 (zleaf 1913 31342594 (by decide) k1913.down) (zleaf 1914 31358978 (by decide) k1914.down)))))) (zjoin 1915 15 16 (zjoin 1915 7 8 (zjoin 1915 3 4 (zjoin 1915 1 2 (zleaf 1915 31375362 (by decide) k1915.down) (zjoin 1916 1 1 (zleaf 1916 31391746 (by decide) k1916.down) (zleaf 1917 31408130 (by decide) k1917.down))) (zjoin 1918 2 2 (zjoin 1918 1 1 (zleaf 1918 31424514 (by decide) k1918.down) (zleaf 1919 31440898 (by decide) k1919.down)) (zjoin 1920 1 1 (zleaf 1920 31457282 (by decide) k1920.down) (zleaf 1921 31473666 (by decide) k1921.down)))) (zjoin 1922 4 4 (zjoin 1922 2 2 (zjoin 1922 1 1 (zleaf 1922 31490050 (by decide) k1922.down) (zleaf 1923 31506434 (by decide) k1923.down)) (zjoin 1924 1 1 (zleaf 1924 31522818 (by decide) k1924.down) (zleaf 1925 31539202 (by decide) k1925.down))) (zjoin 1926 2 2 (zjoin 1926 1 1 (zleaf 1926 31555586 (by decide) k1926.down) (zleaf 1927 31571970 (by decide) k1927.down)) (zjoin 1928 1 1 (zleaf 1928 31588354 (by decide) k1928.down) (zleaf 1929 31604738 (by decide) k1929.down))))) (zjoin 1930 8 8 (zjoin 1930 4 4 (zjoin 1930 2 2 (zjoin 1930 1 1 (zleaf 1930 31621122 (by decide) k1930.down) (zleaf 1931 31637506 (by decide) k1931.down)) (zjoin 1932 1 1 (zleaf 1932 31653890 (by decide) k1932.down) (zleaf 1933 31670274 (by decide) k1933.down))) (zjoin 1934 2 2 (zjoin 1934 1 1 (zleaf 1934 31686658 (by decide) k1934.down) (zleaf 1935 31703042 (by decide) k1935.down)) (zjoin 1936 1 1 (zleaf 1936 31719426 (by decide) k1936.down) (zleaf 1937 31735810 (by decide) k1937.down)))) (zjoin 1938 4 4 (zjoin 1938 2 2 (zjoin 1938 1 1 (zleaf 1938 31752194 (by decide) k1938.down) (zleaf 1939 31768578 (by decide) k1939.down)) (zjoin 1940 1 1 (zleaf 1940 31784962 (by decide) k1940.down) (zleaf 1941 31801346 (by decide) k1941.down))) (zjoin 1942 2 2 (zjoin 1942 1 1 (zleaf 1942 31817730 (by decide) k1942.down) (zleaf 1943 31834114 (by decide) k1943.down)) (zjoin 1944 1 1 (zleaf 1944 31850498 (by decide) k1944.down) (zleaf 1945 31863989 (by decide) k1945.down))))))))))))

theorem okBefore (j : Nat) :
    ok j = Nat.beq (b5 (1+2318572*j)) 0 := rfl
theorem readyBlocks : Good (fun j => Nat.beq (b5 (1+2318572*j)) 0) 31880372 16384 0 1946 := by
  intro i hL hR
  exact (okBefore _).symm.trans (allBlocks _ hL hR)

theorem certifiedRange : ∀ j : Nat, 0<j → j≤31880372 →
    let x := 1+2318572*j
    ¬ (2^(2318573*x-1) ≡ 1 [MOD leafMod 2318573 x]) :=
  blockCovers 2318573 2318572 16384 31880372 1946 b5 gs5 readyBlocks
    (by decide) (by decide) (by decide) (by decide) (by decide) jOne (by decide)

end P0

namespace P1
open A084653

theorem s3 : Sound 8 370971520 m3 c3 := base8 370971520

theorem s4 : Sound 16 185485760 m4 c4 := evenProof 8 185485760 _ _ s3

theorem s5 : Sound 32 92742880 m5 c5 := evenProof 16 92742880 _ _ s4

theorem s6 : Sound 64 46371440 m6 c6 := evenProof 32 46371440 _ _ s5

theorem s7 : Sound 128 23185720 m7 c7 := evenProof 64 23185720 _ _ s6

theorem s8 : Sound 256 11592860 m8 c8 := evenProof 128 11592860 _ _ s7

theorem s9 : Sound 512 5796430 m9 c9 := evenProof 256 5796430 _ _ s8

theorem pos3 (x : Nat) (hx : 0<x) : 0 < m3 x := by
  unfold m3
  repeat' apply Nat.mul_pos
  all_goals first | exact hx | exact Nat.add_pos_left hx _

theorem pos4 (x : Nat) (hx : 0<x) : 0 < m4 x :=
  Nat.mul_pos (pos3 _ hx) (pos3 _ (by omega : 0<x+185485760))

theorem pos5 (x : Nat) (hx : 0<x) : 0 < m5 x :=
  Nat.mul_pos (pos4 _ hx) (pos4 _ (by omega : 0<x+92742880))

theorem pos6 (x : Nat) (hx : 0<x) : 0 < m6 x :=
  Nat.mul_pos (pos5 _ hx) (pos5 _ (by omega : 0<x+46371440))

theorem pos7 (x : Nat) (hx : 0<x) : 0 < m7 x :=
  Nat.mul_pos (pos6 _ hx) (pos6 _ (by omega : 0<x+23185720))

theorem pos8 (x : Nat) (hx : 0<x) : 0 < m8 x :=
  Nat.mul_pos (pos7 _ hx) (pos7 _ (by omega : 0<x+11592860))

theorem pos9 (x : Nat) (hx : 0<x) : 0 < m9 x :=
  Nat.mul_pos (pos8 _ hx) (pos8 _ (by omega : 0<x+5796430))

theorem gs0 : RowGood 512 5796431 5796430 b0 :=
  rootSound 512 5796431 5796430 45 m9 c9 (by decide) (by decide) (by decide) pos9 s9

theorem gs1 : RowGood 1024 5796431 5796430 b1 :=
  growSound 512 5796431 5796430 _ gs0

theorem gs2 : RowGood 2048 5796431 5796430 b2 :=
  growSound 1024 5796431 5796430 _ gs1

theorem gs3 : RowGood 4096 5796431 5796430 b3 :=
  growSound 2048 5796431 5796430 _ gs2

theorem gs4 : RowGood 8192 5796431 5796430 b4 :=
  growSound 4096 5796431 5796430 _ gs3

theorem gs5 : RowGood 16384 5796431 5796430 b5 :=
  growSound 8192 5796431 5796430 _ gs4

set_option maxRecDepth 4096 in
theorem jOne : ¬(2^(5796431*(1+5796430)-1) ≡ 1 [MOD leafMod 5796431 (1+5796430)]) := by
  intro he
  have h := (pow2_iff (leafMod 5796431 (1+5796430)) (5796431*(1+5796430)-1) 68 (by decide)).mp he
  exact (by decide : pow2 (leafMod 5796431 (1+5796430)) 68 (5796431*(1+5796430)-1) ≠
    1 % leafMod 5796431 (1+5796430)) h

theorem zleaf (a j : Nat) (hs : startAt 5100860 16384 a = j)
    (h : ok j = false) : Good ok 5100860 16384 a 1 := goodOneNum ok 5100860 16384 a j hs h
theorem zjoin (a k l : Nat)
    (h0 : Good ok 5100860 16384 a k) (h1 : Good ok 5100860 16384 (a+k) l) :
    Good ok 5100860 16384 a (k+l) := goodCat h0 h1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem allBlocks : Good ok 5100860 16384 0 312 := (zjoin 0 156 156 (zjoin 0 78 78 (zjoin 0 39 39 (zjoin 0 19 20 (zjoin 0 9 10 (zjoin 0 4 5 (zjoin 0 2 2 (zjoin 0 1 1 (zleaf 0 2 (by decide) k0.down) (zleaf 1 16386 (by decide) k1.down)) (zjoin 2 1 1 (zleaf 2 32770 (by decide) k2.down) (zleaf 3 49154 (by decide) k3.down))) (zjoin 4 2 3 (zjoin 4 1 1 (zleaf 4 65538 (by decide) k4.down) (zleaf 5 81922 (by decide) k5.down)) (zjoin 6 1 2 (zleaf 6 98306 (by decide) k6.down) (zjoin 7 1 1 (zleaf 7 114690 (by decide) k7.down) (zleaf 8 131074 (by decide) k8.down))))) (zjoin 9 5 5 (zjoin 9 2 3 (zjoin 9 1 1 (zleaf 9 147458 (by decide) k9.down) (zleaf 10 163842 (by decide) k10.down)) (zjoin 11 1 2 (zleaf 11 180226 (by decide) k11.down) (zjoin 12 1 1 (zleaf 12 196610 (by decide) k12.down) (zleaf 13 212994 (by decide) k13.down)))) (zjoin 14 2 3 (zjoin 14 1 1 (zleaf 14 229378 (by decide) k14.down) (zleaf 15 245762 (by decide) k15.down)) (zjoin 16 1 2 (zleaf 16 262146 (by decide) k16.down) (zjoin 17 1 1 (zleaf 17 278530 (by decide) k17.down) (zleaf 18 294914 (by decide) k18.down)))))) (zjoin 19 10 10 (zjoin 19 5 5 (zjoin 19 2 3 (zjoin 19 1 1 (zleaf 19 311298 (by decide) k19.down) (zleaf 20 327682 (by decide) k20.down)) (zjoin 21 1 2 (zleaf 21 344066 (by decide) k21.down) (zjoin 22 1 1 (zleaf 22 360450 (by decide) k22.down) (zleaf 23 376834 (by decide) k23.down)))) (zjoin 24 2 3 (zjoin 24 1 1 (zleaf 24 393218 (by decide) k24.down) (zleaf 25 409602 (by decide) k25.down)) (zjoin 26 1 2 (zleaf 26 425986 (by decide) k26.down) (zjoin 27 1 1 (zleaf 27 442370 (by decide) k27.down) (zleaf 28 458754 (by decide) k28.down))))) (zjoin 29 5 5 (zjoin 29 2 3 (zjoin 29 1 1 (zleaf 29 475138 (by decide) k29.down) (zleaf 30 491522 (by decide) k30.down)) (zjoin 31 1 2 (zleaf 31 507906 (by decide) k31.down) (zjoin 32 1 1 (zleaf 32 524290 (by decide) k32.down) (zleaf 33 540674 (by decide) k33.down)))) (zjoin 34 2 3 (zjoin 34 1 1 (zleaf 34 557058 (by decide) k34.down) (zleaf 35 573442 (by decide) k35.down)) (zjoin 36 1 2 (zleaf 36 589826 (by decide) k36.down) (zjoin 37 1 1 (zleaf 37 606210 (by decide) k37.down) (zleaf 38 622594 (by decide) k38.down))))))) (zjoin 39 19 20 (zjoin 39 9 10 (zjoin 39 4 5 (zjoin 39 2 2 (zjoin 39 1 1 (zleaf 39 638978 (by decide) k39.down) (zleaf 40 655362 (by decide) k40.down)) (zjoin 41 1 1 (zleaf 41 671746 (by decide) k41.down) (zleaf 42 688130 (by decide) k42.down))) (zjoin 43 2 3 (zjoin 43 1 1 (zleaf 43 704514 (by decide) k43.down) (zleaf 44 720898 (by decide) k44.down)) (zjoin 45 1 2 (zleaf 45 737282 (by decide) k45.down) (zjoin 46 1 1 (zleaf 46 753666 (by decide) k46.down) (zleaf 47 770050 (by decide) k47.down))))) (zjoin 48 5 5 (zjoin 48 2 3 (zjoin 48 1 1 (zleaf 48 786434 (by decide) k48.down) (zleaf 49 802818 (by decide) k49.down)) (zjoin 50 1 2 (zleaf 50 819202 (by decide) k50.down) (zjoin 51 1 1 (zleaf 51 835586 (by decide) k51.down) (zleaf 52 851970 (by decide) k52.down)))) (zjoin 53 2 3 (zjoin 53 1 1 (zleaf 53 868354 (by decide) k53.down) (zleaf 54 884738 (by decide) k54.down)) (zjoin 55 1 2 (zleaf 55 901122 (by decide) k55.down) (zjoin 56 1 1 (zleaf 56 917506 (by decide) k56.down) (zleaf 57 933890 (by decide) k57.down)))))) (zjoin 58 10 10 (zjoin 58 5 5 (zjoin 58 2 3 (zjoin 58 1 1 (zleaf 58 950274 (by decide) k58.down) (zleaf 59 966658 (by decide) k59.down)) (zjoin 60 1 2 (zleaf 60 983042 (by decide) k60.down) (zjoin 61 1 1 (zleaf 61 999426 (by decide) k61.down) (zleaf 62 1015810 (by decide) k62.down)))) (zjoin 63 2 3 (zjoin 63 1 1 (zleaf 63 1032194 (by decide) k63.down) (zleaf 64 1048578 (by decide) k64.down)) (zjoin 65 1 2 (zleaf 65 1064962 (by decide) k65.down) (zjoin 66 1 1 (zleaf 66 1081346 (by decide) k66.down) (zleaf 67 1097730 (by decide) k67.down))))) (zjoin 68 5 5 (zjoin 68 2 3 (zjoin 68 1 1 (zleaf 68 1114114 (by decide) k68.down) (zleaf 69 1130498 (by decide) k69.down)) (zjoin 70 1 2 (zleaf 70 1146882 (by decide) k70.down) (zjoin 71 1 1 (zleaf 71 1163266 (by decide) k71.down) (zleaf 72 1179650 (by decide) k72.down)))) (zjoin 73 2 3 (zjoin 73 1 1 (zleaf 73 1196034 (by decide) k73.down) (zleaf 74 1212418 (by decide) k74.down)) (zjoin 75 1 2 (zleaf 75 1228802 (by decide) k75.down) (zjoin 76 1 1 (zleaf 76 1245186 (by decide) k76.down) (zleaf 77 1261570 (by decide) k77.down)))))))) (zjoin 78 39 39 (zjoin 78 19 20 (zjoin 78 9 10 (zjoin 78 4 5 (zjoin 78 2 2 (zjoin 78 1 1 (zleaf 78 1277954 (by decide) k78.down) (zleaf 79 1294338 (by decide) k79.down)) (zjoin 80 1 1 (zleaf 80 1310722 (by decide) k80.down) (zleaf 81 1327106 (by decide) k81.down))) (zjoin 82 2 3 (zjoin 82 1 1 (zleaf 82 1343490 (by decide) k82.down) (zleaf 83 1359874 (by decide) k83.down)) (zjoin 84 1 2 (zleaf 84 1376258 (by decide) k84.down) (zjoin 85 1 1 (zleaf 85 1392642 (by decide) k85.down) (zleaf 86 1409026 (by decide) k86.down))))) (zjoin 87 5 5 (zjoin 87 2 3 (zjoin 87 1 1 (zleaf 87 1425410 (by decide) k87.down) (zleaf 88 1441794 (by decide) k88.down)) (zjoin 89 1 2 (zleaf 89 1458178 (by decide) k89.down) (zjoin 90 1 1 (zleaf 90 1474562 (by decide) k90.down) (zleaf 91 1490946 (by decide) k91.down)))) (zjoin 92 2 3 (zjoin 92 1 1 (zleaf 92 1507330 (by decide) k92.down) (zleaf 93 1523714 (by decide) k93.down)) (zjoin 94 1 2 (zleaf 94 1540098 (by decide) k94.down) (zjoin 95 1 1 (zleaf 95 1556482 (by decide) k95.down) (zleaf 96 1572866 (by decide) k96.down)))))) (zjoin 97 10 10 (zjoin 97 5 5 (zjoin 97 2 3 (zjoin 97 1 1 (zleaf 97 1589250 (by decide) k97.down) (zleaf 98 1605634 (by decide) k98.down)) (zjoin 99 1 2 (zleaf 99 1622018 (by decide) k99.down) (zjoin 100 1 1 (zleaf 100 1638402 (by decide) k100.down) (zleaf 101 1654786 (by decide) k101.down)))) (zjoin 102 2 3 (zjoin 102 1 1 (zleaf 102 1671170 (by decide) k102.down) (zleaf 103 1687554 (by decide) k103.down)) (zjoin 104 1 2 (zleaf 104 1703938 (by decide) k104.down) (zjoin 105 1 1 (zleaf 105 1720322 (by decide) k105.down) (zleaf 106 1736706 (by decide) k106.down))))) (zjoin 107 5 5 (zjoin 107 2 3 (zjoin 107 1 1 (zleaf 107 1753090 (by decide) k107.down) (zleaf 108 1769474 (by decide) k108.down)) (zjoin 109 1 2 (zleaf 109 1785858 (by decide) k109.down) (zjoin 110 1 1 (zleaf 110 1802242 (by decide) k110.down) (zleaf 111 1818626 (by decide) k111.down)))) (zjoin 112 2 3 (zjoin 112 1 1 (zleaf 112 1835010 (by decide) k112.down) (zleaf 113 1851394 (by decide) k113.down)) (zjoin 114 1 2 (zleaf 114 1867778 (by decide) k114.down) (zjoin 115 1 1 (zleaf 115 1884162 (by decide) k115.down) (zleaf 116 1900546 (by decide) k116.down))))))) (zjoin 117 19 20 (zjoin 117 9 10 (zjoin 117 4 5 (zjoin 117 2 2 (zjoin 117 1 1 (zleaf 117 1916930 (by decide) k117.down) (zleaf 118 1933314 (by decide) k118.down)) (zjoin 119 1 1 (zleaf 119 1949698 (by decide) k119.down) (zleaf 120 1966082 (by decide) k120.down))) (zjoin 121 2 3 (zjoin 121 1 1 (zleaf 121 1982466 (by decide) k121.down) (zleaf 122 1998850 (by decide) k122.down)) (zjoin 123 1 2 (zleaf 123 2015234 (by decide) k123.down) (zjoin 124 1 1 (zleaf 124 2031618 (by decide) k124.down) (zleaf 125 2048002 (by decide) k125.down))))) (zjoin 126 5 5 (zjoin 126 2 3 (zjoin 126 1 1 (zleaf 126 2064386 (by decide) k126.down) (zleaf 127 2080770 (by decide) k127.down)) (zjoin 128 1 2 (zleaf 128 2097154 (by decide) k128.down) (zjoin 129 1 1 (zleaf 129 2113538 (by decide) k129.down) (zleaf 130 2129922 (by decide) k130.down)))) (zjoin 131 2 3 (zjoin 131 1 1 (zleaf 131 2146306 (by decide) k131.down) (zleaf 132 2162690 (by decide) k132.down)) (zjoin 133 1 2 (zleaf 133 2179074 (by decide) k133.down) (zjoin 134 1 1 (zleaf 134 2195458 (by decide) k134.down) (zleaf 135 2211842 (by decide) k135.down)))))) (zjoin 136 10 10 (zjoin 136 5 5 (zjoin 136 2 3 (zjoin 136 1 1 (zleaf 136 2228226 (by decide) k136.down) (zleaf 137 2244610 (by decide) k137.down)) (zjoin 138 1 2 (zleaf 138 2260994 (by decide) k138.down) (zjoin 139 1 1 (zleaf 139 2277378 (by decide) k139.down) (zleaf 140 2293762 (by decide) k140.down)))) (zjoin 141 2 3 (zjoin 141 1 1 (zleaf 141 2310146 (by decide) k141.down) (zleaf 142 2326530 (by decide) k142.down)) (zjoin 143 1 2 (zleaf 143 2342914 (by decide) k143.down) (zjoin 144 1 1 (zleaf 144 2359298 (by decide) k144.down) (zleaf 145 2375682 (by decide) k145.down))))) (zjoin 146 5 5 (zjoin 146 2 3 (zjoin 146 1 1 (zleaf 146 2392066 (by decide) k146.down) (zleaf 147 2408450 (by decide) k147.down)) (zjoin 148 1 2 (zleaf 148 2424834 (by decide) k148.down) (zjoin 149 1 1 (zleaf 149 2441218 (by decide) k149.down) (zleaf 150 2457602 (by decide) k150.down)))) (zjoin 151 2 3 (zjoin 151 1 1 (zleaf 151 2473986 (by decide) k151.down) (zleaf 152 2490370 (by decide) k152.down)) (zjoin 153 1 2 (zleaf 153 2506754 (by decide) k153.down) (zjoin 154 1 1 (zleaf 154 2523138 (by decide) k154.down) (zleaf 155 2539522 (by decide) k155.down))))))))) (zjoin 156 78 78 (zjoin 156 39 39 (zjoin 156 19 20 (zjoin 156 9 10 (zjoin 156 4 5 (zjoin 156 2 2 (zjoin 156 1 1 (zleaf 156 2555906 (by decide) k156.down) (zleaf 157 2572290 (by decide) k157.down)) (zjoin 158 1 1 (zleaf 158 2588674 (by decide) k158.down) (zleaf 159 2605058 (by decide) k159.down))) (zjoin 160 2 3 (zjoin 160 1 1 (zleaf 160 2621442 (by decide) k160.down) (zleaf 161 2637826 (by decide) k161.down)) (zjoin 162 1 2 (zleaf 162 2654210 (by decide) k162.down) (zjoin 163 1 1 (zleaf 163 2670594 (by decide) k163.down) (zleaf 164 2686978 (by decide) k164.down))))) (zjoin 165 5 5 (zjoin 165 2 3 (zjoin 165 1 1 (zleaf 165 2703362 (by decide) k165.down) (zleaf 166 2719746 (by decide) k166.down)) (zjoin 167 1 2 (zleaf 167 2736130 (by decide) k167.down) (zjoin 168 1 1 (zleaf 168 2752514 (by decide) k168.down) (zleaf 169 2768898 (by decide) k169.down)))) (zjoin 170 2 3 (zjoin 170 1 1 (zleaf 170 2785282 (by decide) k170.down) (zleaf 171 2801666 (by decide) k171.down)) (zjoin 172 1 2 (zleaf 172 2818050 (by decide) k172.down) (zjoin 173 1 1 (zleaf 173 2834434 (by decide) k173.down) (zleaf 174 2850818 (by decide) k174.down)))))) (zjoin 175 10 10 (zjoin 175 5 5 (zjoin 175 2 3 (zjoin 175 1 1 (zleaf 175 2867202 (by decide) k175.down) (zleaf 176 2883586 (by decide) k176.down)) (zjoin 177 1 2 (zleaf 177 2899970 (by decide) k177.down) (zjoin 178 1 1 (zleaf 178 2916354 (by decide) k178.down) (zleaf 179 2932738 (by decide) k179.down)))) (zjoin 180 2 3 (zjoin 180 1 1 (zleaf 180 2949122 (by decide) k180.down) (zleaf 181 2965506 (by decide) k181.down)) (zjoin 182 1 2 (zleaf 182 2981890 (by decide) k182.down) (zjoin 183 1 1 (zleaf 183 2998274 (by decide) k183.down) (zleaf 184 3014658 (by decide) k184.down))))) (zjoin 185 5 5 (zjoin 185 2 3 (zjoin 185 1 1 (zleaf 185 3031042 (by decide) k185.down) (zleaf 186 3047426 (by decide) k186.down)) (zjoin 187 1 2 (zleaf 187 3063810 (by decide) k187.down) (zjoin 188 1 1 (zleaf 188 3080194 (by decide) k188.down) (zleaf 189 3096578 (by decide) k189.down)))) (zjoin 190 2 3 (zjoin 190 1 1 (zleaf 190 3112962 (by decide) k190.down) (zleaf 191 3129346 (by decide) k191.down)) (zjoin 192 1 2 (zleaf 192 3145730 (by decide) k192.down) (zjoin 193 1 1 (zleaf 193 3162114 (by decide) k193.down) (zleaf 194 3178498 (by decide) k194.down))))))) (zjoin 195 19 20 (zjoin 195 9 10 (zjoin 195 4 5 (zjoin 195 2 2 (zjoin 195 1 1 (zleaf 195 3194882 (by decide) k195.down) (zleaf 196 3211266 (by decide) k196.down)) (zjoin 197 1 1 (zleaf 197 3227650 (by decide) k197.down) (zleaf 198 3244034 (by decide) k198.down))) (zjoin 199 2 3 (zjoin 199 1 1 (zleaf 199 3260418 (by decide) k199.down) (zleaf 200 3276802 (by decide) k200.down)) (zjoin 201 1 2 (zleaf 201 3293186 (by decide) k201.down) (zjoin 202 1 1 (zleaf 202 3309570 (by decide) k202.down) (zleaf 203 3325954 (by decide) k203.down))))) (zjoin 204 5 5 (zjoin 204 2 3 (zjoin 204 1 1 (zleaf 204 3342338 (by decide) k204.down) (zleaf 205 3358722 (by decide) k205.down)) (zjoin 206 1 2 (zleaf 206 3375106 (by decide) k206.down) (zjoin 207 1 1 (zleaf 207 3391490 (by decide) k207.down) (zleaf 208 3407874 (by decide) k208.down)))) (zjoin 209 2 3 (zjoin 209 1 1 (zleaf 209 3424258 (by decide) k209.down) (zleaf 210 3440642 (by decide) k210.down)) (zjoin 211 1 2 (zleaf 211 3457026 (by decide) k211.down) (zjoin 212 1 1 (zleaf 212 3473410 (by decide) k212.down) (zleaf 213 3489794 (by decide) k213.down)))))) (zjoin 214 10 10 (zjoin 214 5 5 (zjoin 214 2 3 (zjoin 214 1 1 (zleaf 214 3506178 (by decide) k214.down) (zleaf 215 3522562 (by decide) k215.down)) (zjoin 216 1 2 (zleaf 216 3538946 (by decide) k216.down) (zjoin 217 1 1 (zleaf 217 3555330 (by decide) k217.down) (zleaf 218 3571714 (by decide) k218.down)))) (zjoin 219 2 3 (zjoin 219 1 1 (zleaf 219 3588098 (by decide) k219.down) (zleaf 220 3604482 (by decide) k220.down)) (zjoin 221 1 2 (zleaf 221 3620866 (by decide) k221.down) (zjoin 222 1 1 (zleaf 222 3637250 (by decide) k222.down) (zleaf 223 3653634 (by decide) k223.down))))) (zjoin 224 5 5 (zjoin 224 2 3 (zjoin 224 1 1 (zleaf 224 3670018 (by decide) k224.down) (zleaf 225 3686402 (by decide) k225.down)) (zjoin 226 1 2 (zleaf 226 3702786 (by decide) k226.down) (zjoin 227 1 1 (zleaf 227 3719170 (by decide) k227.down) (zleaf 228 3735554 (by decide) k228.down)))) (zjoin 229 2 3 (zjoin 229 1 1 (zleaf 229 3751938 (by decide) k229.down) (zleaf 230 3768322 (by decide) k230.down)) (zjoin 231 1 2 (zleaf 231 3784706 (by decide) k231.down) (zjoin 232 1 1 (zleaf 232 3801090 (by decide) k232.down) (zleaf 233 3817474 (by decide) k233.down)))))))) (zjoin 234 39 39 (zjoin 234 19 20 (zjoin 234 9 10 (zjoin 234 4 5 (zjoin 234 2 2 (zjoin 234 1 1 (zleaf 234 3833858 (by decide) k234.down) (zleaf 235 3850242 (by decide) k235.down)) (zjoin 236 1 1 (zleaf 236 3866626 (by decide) k236.down) (zleaf 237 3883010 (by decide) k237.down))) (zjoin 238 2 3 (zjoin 238 1 1 (zleaf 238 3899394 (by decide) k238.down) (zleaf 239 3915778 (by decide) k239.down)) (zjoin 240 1 2 (zleaf 240 3932162 (by decide) k240.down) (zjoin 241 1 1 (zleaf 241 3948546 (by decide) k241.down) (zleaf 242 3964930 (by decide) k242.down))))) (zjoin 243 5 5 (zjoin 243 2 3 (zjoin 243 1 1 (zleaf 243 3981314 (by decide) k243.down) (zleaf 244 3997698 (by decide) k244.down)) (zjoin 245 1 2 (zleaf 245 4014082 (by decide) k245.down) (zjoin 246 1 1 (zleaf 246 4030466 (by decide) k246.down) (zleaf 247 4046850 (by decide) k247.down)))) (zjoin 248 2 3 (zjoin 248 1 1 (zleaf 248 4063234 (by decide) k248.down) (zleaf 249 4079618 (by decide) k249.down)) (zjoin 250 1 2 (zleaf 250 4096002 (by decide) k250.down) (zjoin 251 1 1 (zleaf 251 4112386 (by decide) k251.down) (zleaf 252 4128770 (by decide) k252.down)))))) (zjoin 253 10 10 (zjoin 253 5 5 (zjoin 253 2 3 (zjoin 253 1 1 (zleaf 253 4145154 (by decide) k253.down) (zleaf 254 4161538 (by decide) k254.down)) (zjoin 255 1 2 (zleaf 255 4177922 (by decide) k255.down) (zjoin 256 1 1 (zleaf 256 4194306 (by decide) k256.down) (zleaf 257 4210690 (by decide) k257.down)))) (zjoin 258 2 3 (zjoin 258 1 1 (zleaf 258 4227074 (by decide) k258.down) (zleaf 259 4243458 (by decide) k259.down)) (zjoin 260 1 2 (zleaf 260 4259842 (by decide) k260.down) (zjoin 261 1 1 (zleaf 261 4276226 (by decide) k261.down) (zleaf 262 4292610 (by decide) k262.down))))) (zjoin 263 5 5 (zjoin 263 2 3 (zjoin 263 1 1 (zleaf 263 4308994 (by decide) k263.down) (zleaf 264 4325378 (by decide) k264.down)) (zjoin 265 1 2 (zleaf 265 4341762 (by decide) k265.down) (zjoin 266 1 1 (zleaf 266 4358146 (by decide) k266.down) (zleaf 267 4374530 (by decide) k267.down)))) (zjoin 268 2 3 (zjoin 268 1 1 (zleaf 268 4390914 (by decide) k268.down) (zleaf 269 4407298 (by decide) k269.down)) (zjoin 270 1 2 (zleaf 270 4423682 (by decide) k270.down) (zjoin 271 1 1 (zleaf 271 4440066 (by decide) k271.down) (zleaf 272 4456450 (by decide) k272.down))))))) (zjoin 273 19 20 (zjoin 273 9 10 (zjoin 273 4 5 (zjoin 273 2 2 (zjoin 273 1 1 (zleaf 273 4472834 (by decide) k273.down) (zleaf 274 4489218 (by decide) k274.down)) (zjoin 275 1 1 (zleaf 275 4505602 (by decide) k275.down) (zleaf 276 4521986 (by decide) k276.down))) (zjoin 277 2 3 (zjoin 277 1 1 (zleaf 277 4538370 (by decide) k277.down) (zleaf 278 4554754 (by decide) k278.down)) (zjoin 279 1 2 (zleaf 279 4571138 (by decide) k279.down) (zjoin 280 1 1 (zleaf 280 4587522 (by decide) k280.down) (zleaf 281 4603906 (by decide) k281.down))))) (zjoin 282 5 5 (zjoin 282 2 3 (zjoin 282 1 1 (zleaf 282 4620290 (by decide) k282.down) (zleaf 283 4636674 (by decide) k283.down)) (zjoin 284 1 2 (zleaf 284 4653058 (by decide) k284.down) (zjoin 285 1 1 (zleaf 285 4669442 (by decide) k285.down) (zleaf 286 4685826 (by decide) k286.down)))) (zjoin 287 2 3 (zjoin 287 1 1 (zleaf 287 4702210 (by decide) k287.down) (zleaf 288 4718594 (by decide) k288.down)) (zjoin 289 1 2 (zleaf 289 4734978 (by decide) k289.down) (zjoin 290 1 1 (zleaf 290 4751362 (by decide) k290.down) (zleaf 291 4767746 (by decide) k291.down)))))) (zjoin 292 10 10 (zjoin 292 5 5 (zjoin 292 2 3 (zjoin 292 1 1 (zleaf 292 4784130 (by decide) k292.down) (zleaf 293 4800514 (by decide) k293.down)) (zjoin 294 1 2 (zleaf 294 4816898 (by decide) k294.down) (zjoin 295 1 1 (zleaf 295 4833282 (by decide) k295.down) (zleaf 296 4849666 (by decide) k296.down)))) (zjoin 297 2 3 (zjoin 297 1 1 (zleaf 297 4866050 (by decide) k297.down) (zleaf 298 4882434 (by decide) k298.down)) (zjoin 299 1 2 (zleaf 299 4898818 (by decide) k299.down) (zjoin 300 1 1 (zleaf 300 4915202 (by decide) k300.down) (zleaf 301 4931586 (by decide) k301.down))))) (zjoin 302 5 5 (zjoin 302 2 3 (zjoin 302 1 1 (zleaf 302 4947970 (by decide) k302.down) (zleaf 303 4964354 (by decide) k303.down)) (zjoin 304 1 2 (zleaf 304 4980738 (by decide) k304.down) (zjoin 305 1 1 (zleaf 305 4997122 (by decide) k305.down) (zleaf 306 5013506 (by decide) k306.down)))) (zjoin 307 2 3 (zjoin 307 1 1 (zleaf 307 5029890 (by decide) k307.down) (zleaf 308 5046274 (by decide) k308.down)) (zjoin 309 1 2 (zleaf 309 5062658 (by decide) k309.down) (zjoin 310 1 1 (zleaf 310 5079042 (by decide) k310.down) (zleaf 311 5084477 (by decide) k311.down))))))))))

theorem okBefore (j : Nat) :
    ok j = Nat.beq (b5 (1+5796430*j)) 0 := rfl
theorem readyBlocks : Good (fun j => Nat.beq (b5 (1+5796430*j)) 0) 5100860 16384 0 312 := by
  intro i hL hR
  exact (okBefore _).symm.trans (allBlocks _ hL hR)

theorem certifiedRange : ∀ j : Nat, 0<j → j≤5100860 →
    let x := 1+5796430*j
    ¬ (2^(5796431*x-1) ≡ 1 [MOD leafMod 5796431 x]) :=
  blockCovers 5796431 5796430 16384 5100860 312 b5 gs5 readyBlocks
    (by decide) (by decide) (by decide) (by decide) (by decide) jOne (by decide)

end P1

namespace P2
open A084653

theorem s3 : Sound 8 816137344 m3 c3 := base8 816137344

theorem s4 : Sound 16 408068672 m4 c4 := evenProof 8 408068672 _ _ s3

theorem s5 : Sound 32 204034336 m5 c5 := evenProof 16 204034336 _ _ s4

theorem s6 : Sound 64 102017168 m6 c6 := evenProof 32 102017168 _ _ s5

theorem s7 : Sound 128 51008584 m7 c7 := evenProof 64 51008584 _ _ s6

theorem s8 : Sound 256 25504292 m8 c8 := evenProof 128 25504292 _ _ s7

theorem s9 : Sound 512 12752146 m9 c9 := evenProof 256 12752146 _ _ s8

theorem pos3 (x : Nat) (hx : 0<x) : 0 < m3 x := by
  unfold m3
  repeat' apply Nat.mul_pos
  all_goals first | exact hx | exact Nat.add_pos_left hx _

theorem pos4 (x : Nat) (hx : 0<x) : 0 < m4 x :=
  Nat.mul_pos (pos3 _ hx) (pos3 _ (by omega : 0<x+408068672))

theorem pos5 (x : Nat) (hx : 0<x) : 0 < m5 x :=
  Nat.mul_pos (pos4 _ hx) (pos4 _ (by omega : 0<x+204034336))

theorem pos6 (x : Nat) (hx : 0<x) : 0 < m6 x :=
  Nat.mul_pos (pos5 _ hx) (pos5 _ (by omega : 0<x+102017168))

theorem pos7 (x : Nat) (hx : 0<x) : 0 < m7 x :=
  Nat.mul_pos (pos6 _ hx) (pos6 _ (by omega : 0<x+51008584))

theorem pos8 (x : Nat) (hx : 0<x) : 0 < m8 x :=
  Nat.mul_pos (pos7 _ hx) (pos7 _ (by omega : 0<x+25504292))

theorem pos9 (x : Nat) (hx : 0<x) : 0 < m9 x :=
  Nat.mul_pos (pos8 _ hx) (pos8 _ (by omega : 0<x+12752146))

theorem gs0 : RowGood 512 12752147 12752146 b0 :=
  rootSound 512 12752147 12752146 48 m9 c9 (by decide) (by decide) (by decide) pos9 s9

theorem gs1 : RowGood 1024 12752147 12752146 b1 :=
  growSound 512 12752147 12752146 _ gs0

theorem gs2 : RowGood 2048 12752147 12752146 b2 :=
  growSound 1024 12752147 12752146 _ gs1

theorem gs3 : RowGood 4096 12752147 12752146 b3 :=
  growSound 2048 12752147 12752146 _ gs2

theorem gs4 : RowGood 8192 12752147 12752146 b4 :=
  growSound 4096 12752147 12752146 _ gs3

theorem gs5 : RowGood 16384 12752147 12752146 b5 :=
  growSound 8192 12752147 12752146 _ gs4

set_option maxRecDepth 4096 in
theorem jOne : ¬(2^(12752147*(1+12752146)-1) ≡ 1 [MOD leafMod 12752147 (1+12752146)]) := by
  intro he
  have h := (pow2_iff (leafMod 12752147 (1+12752146)) (12752147*(1+12752146)-1) 68 (by decide)).mp he
  exact (by decide : pow2 (leafMod 12752147 (1+12752146)) 68 (12752147*(1+12752146)-1) ≠
    1 % leafMod 12752147 (1+12752146)) h

theorem zleaf (a j : Nat) (hs : startAt 1053896 16384 a = j)
    (h : ok j = false) : Good ok 1053896 16384 a 1 := goodOneNum ok 1053896 16384 a j hs h
theorem zjoin (a k l : Nat)
    (h0 : Good ok 1053896 16384 a k) (h1 : Good ok 1053896 16384 (a+k) l) :
    Good ok 1053896 16384 a (k+l) := goodCat h0 h1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem allBlocks : Good ok 1053896 16384 0 65 := (zjoin 0 32 33 (zjoin 0 16 16 (zjoin 0 8 8 (zjoin 0 4 4 (zjoin 0 2 2 (zjoin 0 1 1 (zleaf 0 2 (by decide) k0.down) (zleaf 1 16386 (by decide) k1.down)) (zjoin 2 1 1 (zleaf 2 32770 (by decide) k2.down) (zleaf 3 49154 (by decide) k3.down))) (zjoin 4 2 2 (zjoin 4 1 1 (zleaf 4 65538 (by decide) k4.down) (zleaf 5 81922 (by decide) k5.down)) (zjoin 6 1 1 (zleaf 6 98306 (by decide) k6.down) (zleaf 7 114690 (by decide) k7.down)))) (zjoin 8 4 4 (zjoin 8 2 2 (zjoin 8 1 1 (zleaf 8 131074 (by decide) k8.down) (zleaf 9 147458 (by decide) k9.down)) (zjoin 10 1 1 (zleaf 10 163842 (by decide) k10.down) (zleaf 11 180226 (by decide) k11.down))) (zjoin 12 2 2 (zjoin 12 1 1 (zleaf 12 196610 (by decide) k12.down) (zleaf 13 212994 (by decide) k13.down)) (zjoin 14 1 1 (zleaf 14 229378 (by decide) k14.down) (zleaf 15 245762 (by decide) k15.down))))) (zjoin 16 8 8 (zjoin 16 4 4 (zjoin 16 2 2 (zjoin 16 1 1 (zleaf 16 262146 (by decide) k16.down) (zleaf 17 278530 (by decide) k17.down)) (zjoin 18 1 1 (zleaf 18 294914 (by decide) k18.down) (zleaf 19 311298 (by decide) k19.down))) (zjoin 20 2 2 (zjoin 20 1 1 (zleaf 20 327682 (by decide) k20.down) (zleaf 21 344066 (by decide) k21.down)) (zjoin 22 1 1 (zleaf 22 360450 (by decide) k22.down) (zleaf 23 376834 (by decide) k23.down)))) (zjoin 24 4 4 (zjoin 24 2 2 (zjoin 24 1 1 (zleaf 24 393218 (by decide) k24.down) (zleaf 25 409602 (by decide) k25.down)) (zjoin 26 1 1 (zleaf 26 425986 (by decide) k26.down) (zleaf 27 442370 (by decide) k27.down))) (zjoin 28 2 2 (zjoin 28 1 1 (zleaf 28 458754 (by decide) k28.down) (zleaf 29 475138 (by decide) k29.down)) (zjoin 30 1 1 (zleaf 30 491522 (by decide) k30.down) (zleaf 31 507906 (by decide) k31.down)))))) (zjoin 32 16 17 (zjoin 32 8 8 (zjoin 32 4 4 (zjoin 32 2 2 (zjoin 32 1 1 (zleaf 32 524290 (by decide) k32.down) (zleaf 33 540674 (by decide) k33.down)) (zjoin 34 1 1 (zleaf 34 557058 (by decide) k34.down) (zleaf 35 573442 (by decide) k35.down))) (zjoin 36 2 2 (zjoin 36 1 1 (zleaf 36 589826 (by decide) k36.down) (zleaf 37 606210 (by decide) k37.down)) (zjoin 38 1 1 (zleaf 38 622594 (by decide) k38.down) (zleaf 39 638978 (by decide) k39.down)))) (zjoin 40 4 4 (zjoin 40 2 2 (zjoin 40 1 1 (zleaf 40 655362 (by decide) k40.down) (zleaf 41 671746 (by decide) k41.down)) (zjoin 42 1 1 (zleaf 42 688130 (by decide) k42.down) (zleaf 43 704514 (by decide) k43.down))) (zjoin 44 2 2 (zjoin 44 1 1 (zleaf 44 720898 (by decide) k44.down) (zleaf 45 737282 (by decide) k45.down)) (zjoin 46 1 1 (zleaf 46 753666 (by decide) k46.down) (zleaf 47 770050 (by decide) k47.down))))) (zjoin 48 8 9 (zjoin 48 4 4 (zjoin 48 2 2 (zjoin 48 1 1 (zleaf 48 786434 (by decide) k48.down) (zleaf 49 802818 (by decide) k49.down)) (zjoin 50 1 1 (zleaf 50 819202 (by decide) k50.down) (zleaf 51 835586 (by decide) k51.down))) (zjoin 52 2 2 (zjoin 52 1 1 (zleaf 52 851970 (by decide) k52.down) (zleaf 53 868354 (by decide) k53.down)) (zjoin 54 1 1 (zleaf 54 884738 (by decide) k54.down) (zleaf 55 901122 (by decide) k55.down)))) (zjoin 56 4 5 (zjoin 56 2 2 (zjoin 56 1 1 (zleaf 56 917506 (by decide) k56.down) (zleaf 57 933890 (by decide) k57.down)) (zjoin 58 1 1 (zleaf 58 950274 (by decide) k58.down) (zleaf 59 966658 (by decide) k59.down))) (zjoin 60 2 3 (zjoin 60 1 1 (zleaf 60 983042 (by decide) k60.down) (zleaf 61 999426 (by decide) k61.down)) (zjoin 62 1 2 (zleaf 62 1015810 (by decide) k62.down) (zjoin 63 1 1 (zleaf 63 1032194 (by decide) k63.down) (zleaf 64 1037513 (by decide) k64.down))))))))

theorem okBefore (j : Nat) :
    ok j = Nat.beq (b5 (1+12752146*j)) 0 := rfl
theorem readyBlocks : Good (fun j => Nat.beq (b5 (1+12752146*j)) 0) 1053896 16384 0 65 := by
  intro i hL hR
  exact (okBefore _).symm.trans (allBlocks _ hL hR)

theorem certifiedRange : ∀ j : Nat, 0<j → j≤1053896 →
    let x := 1+12752146*j
    ¬ (2^(12752147*x-1) ≡ 1 [MOD leafMod 12752147 x]) :=
  blockCovers 12752147 12752146 16384 1053896 65 b5 gs5 readyBlocks
    (by decide) (by decide) (by decide) (by decide) (by decide) jOne (by decide)

end P2


end A084653Cert

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a084653.main) :=
  A084653.conditionalRefutation A084653Cert.P0.certifiedRange
    A084653Cert.P1.certifiedRange A084653Cert.P2.certifiedRange
