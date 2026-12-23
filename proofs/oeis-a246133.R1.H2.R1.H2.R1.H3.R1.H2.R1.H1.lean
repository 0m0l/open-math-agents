import OMAReductions.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella
/-!
Use the split suggested by @Pampasgras in the reduction. For large
least factors the two primes are separated by a factor greater than
two. A factorial for each interval of possible larger primes contains
each of them exactly once. Taking a gcd with its cube tests all the
possible larger factors simultaneously.
-/
namespace CompositeCore

open Nat

private def cb : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 * (2*n+1) * cb n / (n+1)

private theorem cb_eq (n : ℕ) : cb n = n.centralBinom := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cb, ih, ← Nat.succ_mul_centralBinom_succ, Nat.mul_div_cancel_left _ (by omega : 0 < n+1)]
private def small (a : ℕ) : ℕ :=
  let t := a * (a + 15)
  (((t * (t + 14)) * ((t + 26) * (t + 36))) * (((t + 44) * (t + 50)) * ((t + 54) * (t + 56))))

private theorem small_eq (a : ℕ) : small a = a.ascFactorial 16 := by
  unfold small
  simp only [Nat.ascFactorial_succ, Nat.ascFactorial_zero]
  ring

private def tree : ℕ → ℕ → ℕ
  | 0, a => small a
  | k+1, a => tree k a * tree k (a + 16 * 2^k)

private theorem tree_eq (k a : ℕ) : tree k a = a.ascFactorial (16 * 2^k) := by
  induction k generalizing a with
  | zero => simpa only [tree, pow_zero, mul_one] using small_eq a
  | succ k ih =>
    rw [tree, ih, ih, Nat.ascFactorial_mul_ascFactorial]
    congr 1
    ring

private def span (k a : ℕ) : ℕ :=
  if k < 4 then a.ascFactorial (2^k) else tree (k-4) a

private theorem span_eq (k a : ℕ) : span k a = a.ascFactorial (2^k) := by
  unfold span
  split
  · rfl
  · rename_i h
    rw [tree_eq]
    have hpow : 16 * 2^(k-4) = (2:ℕ)^k := by
      rw [show (16:ℕ) = 2^4 by decide, ← pow_add, show 4 + (k-4) = k by omega]
    rw [hpow]

private def allTo (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => allTo f k && f k

private theorem allTo_ok {f : ℕ → Bool} {n i : ℕ}
    (h : allTo f n = true) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allTo, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with hi|hi
    · exact hi.symm ▸ h.2
    · exact ih h.1 hi

private def bandTerm (a b : ℕ) (p : ℕ) : Bool :=
  b % Nat.gcd (cb p - 2) a == 0

private def band (i w : ℕ) : Bool :=
  let z := span (i+1) 1 * (2^(i+1)+1)
  allTo (fun j => bandTerm (z^3) (z^2) (j+216)) w

private theorem band_sound {i w p q : ℕ} (b : band i w = true)
    (hq : q.Prime) (h₀ : 216 ≤ p) (h₁ : p < w + 216)
    (lo : 2^i + 2 ≤ q) (hi : q ≤ 2^(i+1) + 1)
    (h : p.centralBinom ≡ 2 [MOD q^3]) : False := by
  let m := 2^(i+1)+1
  have hqe : q ∣ m.factorial := hq.dvd_factorial.mpr hi
  have hqd : q^3 ∣ p.centralBinom - 2 :=
    (Nat.modEq_iff_dvd' (Nat.two_le_centralBinom p (by omega))).mp h.symm
  unfold band at b
  have hb := allTo_ok b (show p-216 < w by omega)
  rw [Nat.sub_add_cancel h₀] at hb
  have he : span (i+1) 1 * (2^(i+1)+1) = m.factorial := by
    rw [span_eq, Nat.one_ascFactorial, Nat.mul_comm, Nat.factorial_succ]
  simp only [bandTerm, he, cb_eq, beq_iff_eq] at hb
  have hq3 : q ^ 3 ∣ m.factorial ^ 2 :=
    dvd_trans (Nat.dvd_gcd hqd (pow_dvd_pow_of_dvd hqe 3)) (Nat.dvd_of_mod_eq_zero hb)
  have hv := (hq.pow_dvd_iff_le_factorization (by positivity : m.factorial^2 ≠ 0)).mp hq3
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hv
  have hh : m / (q-1) < 2 := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < q-1)).mpr
    dsimp [m]
    rw [pow_succ]
    omega
  have hh' := Nat.factorization_factorial_le_div_pred hq m
  omega

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
private theorem b8 : band 8 41 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
private theorem b9 : band 9 297 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
private theorem b10 : band 10 809 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
private theorem b11 : band 11 1833 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
private theorem b12 : band 12 2225 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
private theorem b13 : band 13 1005 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
private theorem b14 : band 14 395 = true := by decide +kernel

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 8192 in
private theorem b15 : band 15 90 = true := by decide +kernel

private theorem large {p q : ℕ} (h₀ : 216 ≤ p) (hq : q.Prime)
    (pq : p*q < 10000000) (hne : 2*p < q)
    (h : p.centralBinom ≡ 2 [MOD q^3]) : False := by
  by_cases u8 : q ≤ 513
  · have l8 : 258 ≤ q := by omega
    have d8 := Nat.mul_le_mul_left p l8
    exact band_sound b8 hq h₀ (by omega) l8 u8 h
  by_cases u9 : q ≤ 1025
  · have l9 : 514 ≤ q := by omega
    have d9 := Nat.mul_le_mul_left p l9
    exact band_sound b9 hq h₀ (by omega) l9 u9 h
  by_cases u10 : q ≤ 2049
  · have l10 : 1026 ≤ q := by omega
    have d10 := Nat.mul_le_mul_left p l10
    exact band_sound b10 hq h₀ (by omega) l10 u10 h
  by_cases u11 : q ≤ 4097
  · have l11 : 2050 ≤ q := by omega
    have d11 := Nat.mul_le_mul_left p l11
    exact band_sound b11 hq h₀ (by omega) l11 u11 h
  by_cases u12 : q ≤ 8193
  · have l12 : 4098 ≤ q := by omega
    have d12 := Nat.mul_le_mul_left p l12
    exact band_sound b12 hq h₀ (by omega) l12 u12 h
  by_cases u13 : q ≤ 16385
  · have l13 : 8194 ≤ q := by omega
    have d13 := Nat.mul_le_mul_left p l13
    exact band_sound b13 hq h₀ (by omega) l13 u13 h
  by_cases u14 : q ≤ 32769
  · have l14 : 16386 ≤ q := by omega
    have d14 := Nat.mul_le_mul_left p l14
    exact band_sound b14 hq h₀ (by omega) l14 u14 h
  by_cases u15 : q ≤ 65537
  · have l15 : 32770 ≤ q := by omega
    have d15 := Nat.mul_le_mul_left p l15
    exact band_sound b15 hq h₀ (by omega) l15 u15 h
  have := Nat.mul_le_mul_right q h₀
  omega


/-- Structural trial division, used only on the surviving digit strings. -/
private def trial : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, m, d => if m < d*d then m else if m % d = 0 then d else trial k m (d+1)

private def pick (m : ℕ) : ℕ :=
  if 4096 < m ∧ Nat.gcd m (span 12 1) = 1 then m else trial 4096 m 2

private def strip : ℕ → ℕ → ℕ → ℕ
  | 0, _, m => m
  | k+1, p, m => if m % p = 0 then strip k p (m / p) else m

private def residue : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k+1, p, m =>
    if m = 0 then 1 else
      let d := m % p
      if 2*d < p then cb d * residue k p (m/p) % p else 0

private def reject : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k+1, n, m =>
    if 1 < m then
      let q := pick m
      if 1 < q then
        let r := strip 24 q n
        if residue 24 q r ≠ 2 % q then true
        else if 5 ≤ q ∧ r ≤ 3200 ∧ cb r % (q^3) ≠ 2 % (q^3) then true
        else reject k n (m/q)
      else false
    else false

private def leaf (p t x r : ℕ) : Bool :=
  if r ≠ 2 then true
  else if x ≤ 1 ∨ x%2 = 0 ∨ x%p = 0 then true
  else if Nat.gcd x (p-1).factorial ≠ 1 then true
  else reject 24 (t*x) x

/-- The current partial cofactor is x. Extend it by one digit of weight w,
tracking the product r of the previous central binomial coefficients mod p. -/
private def treeDigits : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, p, t, _, _, x, r => leaf p t x r
  | k+1, p, t, u, w, x, r =>
    if u < w then leaf p t x r
    else allTo (fun d => treeDigits k p t u (w*p) (x+w*d) (r*cb d%p))
      (min (p/2) ((u-x)/w) + 1)

private def powers : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, p, t =>
    if 9999999 < t then true else
      treeDigits 24 p t (9999999/t) 1 0 1 && powers k p (t*p)

private def testPrime (p : ℕ) : Bool :=
  if 3 ≤ p ∧ pick p = p then powers 24 p p else true


private theorem trial_eq {k m d : ℕ} (hm : 1 < m)
    (hd : 2 ≤ d) (hl : d ≤ m.minFac) (hw : 1 < trial k m d) :
    trial k m d = m.minFac := by
  induction k generalizing d with
  | zero => simp [trial] at hw
  | succ k ih =>
    rw [trial] at hw ⊢
    split <;> simp_all only [if_pos]
    · rename_i h
      have hprime : m.Prime := by
        by_contra hc
        have he := Nat.minFac_sq_le_self (by omega : 0 < m) hc
        nlinarith [Nat.mul_self_le_mul_self hl]
      exact hprime.minFac_eq.symm
    · split <;> simp_all only [if_pos]
      · rename_i hm0
        exact le_antisymm hl (Nat.minFac_le_of_dvd hd (Nat.dvd_of_mod_eq_zero hm0))
      · rename_i hm0
        apply ih (by omega) _ hw
        exact lt_of_le_of_ne hl (fun he => hm0 (Nat.mod_eq_zero_of_dvd (he.symm ▸ m.minFac_dvd)))

private theorem pick_eq {m : ℕ} (hm : 1 < m) (hmax : m < 10000000)
    (hw : 1 < pick m) : pick m = m.minFac := by
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  unfold pick at hw ⊢
  split
  · rename_i g
    apply Eq.symm
    apply Nat.Prime.minFac_eq
    by_contra hc
    have h := Nat.minFac_sq_le_self (by omega : 0 < m) hc
    have hl : m.minFac ≤ 4096 := by nlinarith
    have he := g.2
    rw [span_eq, Nat.one_ascFactorial] at he
    have hd := Nat.dvd_gcd (Nat.minFac_dvd m)
      (Nat.dvd_factorial hp.pos (show m.minFac ≤ 2^12 by exact hl))
    rw [he] at hd
    exact hp.ne_one (Nat.eq_one_of_dvd_one hd)
  · rename_i h
    rw [if_neg h] at hw
    exact trial_eq hm le_rfl hp.two_le hw

private theorem pick_small_prime {p : ℕ} (hp : p.Prime) (hs : p ≤ 215) :
    pick p = p := by
  have htrial (k d : ℕ) (hd : 2 ≤ d) (hl : d ≤ p) (ha : p < d+k) : trial k p d = p := by
    induction k generalizing d with
    | zero =>
      -- This case is unreachable once the trial reaches a divisor.
      simp only [Nat.add_zero] at ha
      exact False.elim (by omega)
    | succ k ih =>
      rw [trial]
      split
      · rfl
      · rename_i h
        split
        · rename_i he
          exact le_antisymm (Nat.le_of_dvd hp.pos (Nat.dvd_of_mod_eq_zero he))
            (hp.minFac_eq ▸ Nat.minFac_le_of_dvd hd (Nat.dvd_of_mod_eq_zero he))
        · rename_i hnd
          have hne : d ≠ p := fun e => hnd (by simp [e])
          exact ih (d+1) (by omega) (by omega) (by omega)
  unfold pick
  split
  · rfl
  · exact htrial _ _ le_rfl hp.two_le (by omega)

private theorem strip_eq {p n k : ℕ} (hp : p.Prime) (hn : 0 < n) (hb : n < 2^k) :
    strip k p n = n / p ^ n.factorization p := by
  induction k generalizing n with
  | zero => simp only [pow_zero] at hb; omega
  | succ k ih =>
    rw [strip]
    split
    · rename_i hm
      have hd := Nat.dvd_of_mod_eq_zero hm
      have hq : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
      have he : p * (n/p) = n := Nat.mul_div_cancel' hd
      have hq2 : n/p < 2^k := by
        rw [pow_succ] at hb
        nlinarith [Nat.mul_le_mul_right (n/p) hp.two_le]
      have hfact : n.factorization p = 1 + (n/p).factorization p := by
        have hj := Nat.factorization_mul hp.ne_zero hq.ne'
        rw [he] at hj
        rw [hj, Finsupp.add_apply, hp.factorization_self]
      rw [ih hq hq2, hfact, pow_add, pow_one, Nat.div_div_eq_div_mul]
    · rename_i hm
      rw [Nat.factorization_eq_zero_of_not_dvd (fun h => hm (Nat.mod_eq_zero_of_dvd h)),
        pow_zero, Nat.div_one]

private def passes (p m : ℕ) : Prop :=
  (∀ d ∈ Nat.digits p m, 2*d < p) ∧
  ((Nat.digits p m).map Nat.centralBinom).prod ≡ 2 [MOD p]

private def core (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n →
    let m := n / p ^ n.factorization p
    passes p m ∧ (5 ≤ p → m.centralBinom ≡ 2 [MOD p^3])

private theorem residue_eq {p m k : ℕ} (hp : p.Prime)
    (hb : m < 2^k) (ha : ∀ d ∈ Nat.digits p m, 2*d < p) :
    residue k p m = ((Nat.digits p m).map Nat.centralBinom).prod % p := by
  have h1 := hp.one_lt
  induction k generalizing m with
  | zero =>
    rw [pow_zero] at hb
    obtain rfl : m = 0 := by omega
    simp [residue, Nat.mod_eq_of_lt h1]
  | succ k ih =>
    rw [residue]
    split
    · subst m; simp [Nat.mod_eq_of_lt h1]
    · rename_i hm
      rw [Nat.digits_eq_cons_digits_div h1 hm] at ha ⊢
      have hlo := ha _ (List.mem_cons_self)
      have hhi : m / p < 2^k := by
        rw [pow_succ] at hb
        exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by nlinarith [Nat.mul_le_mul_left (2^k) hp.two_le])
      simp only [if_pos hlo, cb_eq, ih hhi (fun d h => ha d (List.mem_cons_of_mem _ h)),
        List.map_cons, List.prod_cons, Nat.mul_mod_mod]

private theorem reject_sound {k n m : ℕ} (hn : 0 < n) (hi : n < 10000000) (hm : 0 < m)
    (hd : m ∣ n) (hc : core n) (hw : reject k n m = true) : False := by
  induction k generalizing m with
  | zero => simp [reject] at hw
  | succ k ih =>
    rw [reject] at hw
    split at hw
    · rename_i h
      dsimp only at hw
      split at hw
      · rename_i hq
        have he := pick_eq h (lt_of_le_of_lt (Nat.le_of_dvd hn hd) hi) hq
        have hp : (pick m).Prime := he.symm ▸ Nat.minFac_prime (by omega : m ≠ 1)
        have hmd : pick m ∣ m := he.symm ▸ m.minFac_dvd
        have hx := hc _ hp (dvd_trans hmd hd)
        let r := n / pick m ^ n.factorization (pick m)
        have hr : r < 2^24 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega : n < 2^24)
        rw [strip_eq hp hn (by omega : n < 2^24)] at hw
        have hyv : residue 24 (pick m) r = 2 % pick m :=
          (residue_eq hp hr hx.1.1).trans hx.1.2
        rw [if_neg (not_not.mpr hyv)] at hw
        split at hw
        · rename_i ha
          rw [cb_eq] at ha
          exact ha.2.2 (hx.2 ha.1)
        · exact ih (Nat.div_pos (Nat.le_of_dvd hm hmd) hp.pos)
            (dvd_trans (Nat.div_dvd_of_dvd hmd) hd) hw
      · contradiction
    · contradiction


private theorem tree_ok {p t u k w x r m : ℕ}
    (hp : 2 < p) (hw : 0 < w) (hr : r < p) (hi : x+w*m ≤ u) (hm : m < 2^k)
    (ha : ∀ d ∈ Nat.digits p m, 2*d < p)
    (hb : (r * ((Nat.digits p m).map Nat.centralBinom).prod) % p = 2)
    (h : treeDigits k p t u w x r = true) : leaf p t (x+w*m) 2 = true := by
  induction k generalizing w x r m with
  | zero =>
    rw [pow_zero] at hm
    obtain rfl : m = 0 := by omega
    simp [Nat.mod_eq_of_lt hr] at hb
    subst r
    simpa [treeDigits] using h
  | succ k ih =>
    rw [treeDigits] at h
    split at h
    · rename_i he
      obtain rfl : m = 0 := by nlinarith
      simp [Nat.mod_eq_of_lt hr] at hb
      subst r
      simpa using h
    · let d := m % p
      let a := m / p
      have hdec : d + p*a = m := Nat.mod_add_div _ _
      have hhalf : 2*d < p := by
        by_cases hm0 : m = 0
        · simp [d, hm0]; omega
        rw [Nat.digits_eq_cons_digits_div (by omega : 1 < p) hm0] at ha
        exact ha _ List.mem_cons_self
      have htail : ∀ j ∈ Nat.digits p a, 2*j < p := by
        by_cases hm0 : m = 0
        · simp [a, hm0]
        rw [Nat.digits_eq_cons_digits_div (by omega : 1 < p) hm0] at ha
        exact fun j hj => ha j (List.mem_cons_of_mem _ hj)
      have hid : x+w*d+w*p*a = x+w*m := by
        rw [mul_assoc, add_assoc, ← mul_add, hdec]
      have hd : d < min (p/2) ((u-x)/w) + 1 := by
        apply Nat.lt_succ_of_le
        refine le_min (by omega) ((Nat.le_div_iff_mul_le hw).mpr ?_)
        rw [mul_comm]
        omega
      have hb' : (r*cb d%p * ((Nat.digits p a).map Nat.centralBinom).prod) % p = 2 := by
        rw [Nat.mod_mul_mod, mul_assoc, cb_eq]
        by_cases hm0 : m = 0
        · simpa [d, a, hm0] using hb
        rw [Nat.digits_eq_cons_digits_div (by omega : 1 < p) hm0,
          List.map_cons, List.prod_cons] at hb
        exact hb
      have hm' : a < 2^k := by
        rw [pow_succ] at hm
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr
        nlinarith [Nat.mul_le_mul_left (2^k) hp.le]
      have hnext := allTo_ok h hd
      rw [← hid]
      exact ih (Nat.mul_pos hw (by omega)) (Nat.mod_lt _ (by omega)) (hid ▸ hi)
        hm' htail hb' hnext

private theorem powers_ok {p t k j m : ℕ} (hp : 2 < p) (ht : 0 < t) (hj : j < k)
    (hm : 0 < m) (hi : t*p^j*m ≤ 9999999) (hd : passes p m)
    (h : powers k p t = true) : leaf p (t*p^j) m 2 = true := by
  induction k generalizing t j with
  | zero => omega
  | succ k ih =>
    have hpj : 0 < p^j := by positivity
    have hl : t ≤ 9999999 := by
      nlinarith [Nat.le_mul_of_pos_right t hpj, Nat.le_mul_of_pos_right (t*p^j) hm]
    rw [powers, if_neg (by omega : ¬ 9999999 < t), Bool.and_eq_true] at h
    cases j with
    | zero =>
      rw [pow_zero, mul_one] at hi ⊢
      have hb : (0:ℕ)+1*m ≤ 9999999/t := by
        rw [zero_add, one_mul, Nat.le_div_iff_mul_le ht, mul_comm]
        exact hi
      have hm' : m < 2^24 := by nlinarith [Nat.le_mul_of_pos_left m ht]
      have he : (1 * ((Nat.digits p m).map Nat.centralBinom).prod) % p = 2 := by
        rw [one_mul, show ((Nat.digits p m).map Nat.centralBinom).prod % p = 2%p from hd.2,
          Nat.mod_eq_of_lt hp]
      simpa only [zero_add, one_mul] using
        tree_ok hp (by decide : 0 < 1) (by omega : 1 < p) hb hm' hd.1 he h.1
    | succ j =>
      rw [pow_succ', ← mul_assoc] at hi ⊢
      exact ih (by positivity) (by omega) hi h.2


private theorem small_contra {n p : ℕ} (hn : 1 < n) (hi : n < 10000000)
    (hnp : ¬ IsPrimePow n) (hc : core n) (hp : p.Prime) (hl : 2 < p)
    (he : p = n.minFac) (htest : testPrime p = true) (hlim : p ≤ 215) : False := by
  have hnn : n ≠ 0 := by omega
  have hpn : p ∣ n := he.symm ▸ Nat.minFac_dvd n
  let v := n.factorization p
  let t := p^v
  let m := n / t
  have hv : 0 < v := hp.factorization_pos_of_dvd hnn hpn
  have ht : 0 < t := pow_pos hp.pos _
  have htd : t ∣ n := (hp.pow_dvd_iff_le_factorization hnn).mpr le_rfl
  have hm : t*m = n := Nat.mul_div_cancel' htd
  have hm0 : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) htd) ht
  have hm1 : 1 < m := by
    by_contra! H
    have heq : m = 1 := by omega
    rw [heq, mul_one] at hm
    apply hnp
    rw [isPrimePow_iff_minFac_pow_factorization_eq (by omega : n ≠ 1), ← he]
    exact hm
  have hpm : ¬ p ∣ m := by
    intro hu
    have hf := Nat.mul_dvd_mul_left t hu
    rw [hm] at hf
    apply Nat.pow_succ_factorization_not_dvd hnn hp
    rw [pow_succ]
    exact hf
  have hmd : m ∣ n := ⟨t, by rw [mul_comm,hm]⟩
  have hodd : m%2 ≠ 0 := by
    intro ha
    have hle := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2)
      (dvd_trans (Nat.dvd_of_mod_eq_zero ha) hmd)
    omega
  have hcop : Nat.gcd m (p-1).factorial = 1 := by
    by_contra h
    let q := (Nat.gcd m (p-1).factorial).minFac
    have hq : q.Prime := Nat.minFac_prime h
    have hqg : q ∣ Nat.gcd m (p-1).factorial := Nat.minFac_dvd _
    have hqn := dvd_trans (dvd_trans hqg (Nat.gcd_dvd_left _ _)) hmd
    have hh := hq.dvd_factorial.mp (dvd_trans hqg (Nat.gcd_dvd_right _ _))
    have := Nat.minFac_le_of_dvd hq.two_le hqn
    omega
  have hvb : v < 24 := by
    by_contra! ha
    have hn1 := Nat.le_of_dvd (by omega : 0 < n) htd
    have hle : (2:ℕ)^24 ≤ p^v :=
      le_trans (Nat.pow_le_pow_left hp.two_le 24) (Nat.pow_le_pow_right hp.pos ha)
    change p^v ≤ n at hn1
    omega
  rw [testPrime, if_pos ⟨hl,pick_small_prime hp hlim⟩] at htest
  have hv' : p*p^(v-1) = t := by
    rw [← pow_succ', show (v-1).succ = v by omega]
  have hs := powers_ok hl hp.pos (show v-1 < 24 by omega) hm0
    (show p*p^(v-1)*m ≤ 9999999 by rw [hv',hm]; omega) (hc p hp hpn).1 htest
  have hpm' : m%p ≠ 0 := fun hh => hpm (Nat.dvd_of_mod_eq_zero hh)
  rw [hv', leaf, if_neg (by simp), if_neg (by omega), if_neg (by simp [hcop]), hm] at hs
  exact reject_sound (by omega) hi hm0 hmd hc hs

private theorem large_contra {n p : ℕ} (hn : 1 < n) (hi : n < 10000000)
    (hnp : ¬ IsPrimePow n) (hc : core n) (hp : p.Prime)
    (he : p = n.minFac) (hlo : 216 ≤ p) : False := by
  let q := n / p
  have hpn : p ∣ n := he.symm ▸ Nat.minFac_dvd n
  have hq0 : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
  have hprod : p*q = n := Nat.mul_div_cancel' hpn
  have hq1 : q ≠ 1 := by
    intro hu
    apply hnp
    rw [isPrimePow_iff_pow_succ]
    exact ⟨p, 0, hp.prime, by simpa [hu] using hprod⟩
  have hqd : q ∣ n := ⟨p, by rw [mul_comm,hprod]⟩
  have hq : q.Prime := by
    by_contra hcq
    have hmin := Nat.minFac_prime hq1
    have he' := Nat.minFac_le_of_dvd hmin.two_le (dvd_trans q.minFac_dvd hqd)
    have hsq : 216^2 ≤ q := le_trans (Nat.pow_le_pow_left (by omega : 216 ≤ q.minFac) 2)
      (Nat.minFac_sq_le_self hq0 hcq)
    have := Nat.mul_le_mul hlo hsq
    omega
  have hpq : p < q := by
    have hl := Nat.minFac_le_of_dvd hq.two_le hqd
    apply lt_of_le_of_ne (by omega)
    intro hu
    apply hnp
    rw [isPrimePow_iff_pow_succ]
    exact ⟨p,1,hp.prime, by rw [← hprod, ← hu, pow_two]⟩
  have hnd : ¬ q ∣ p := fun h => hpq.not_ge (Nat.le_of_dvd hp.pos h)
  have hval : n.factorization q = 1 := by
    rw [← hprod, Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, hq.factorization_self, zero_add]
  have hv : n / q ^ n.factorization q = p := by
    rw [hval, pow_one, ← hprod, Nat.mul_div_cancel _ hq0]
  have hh := hc q hq hqd
  dsimp only at hh
  rw [hv] at hh
  have h2 := hh.1.1 p (by rw [Nat.digits_of_lt q p hp.ne_zero hpq]; simp)
  exact large hlo hq (by omega) h2 (hh.2 (by omega))

private theorem finish (cert : ∀ p : ℕ, 3 ≤ p → p ≤ 215 → testPrime p = true)
    {n : ℕ} (ho : Odd n) (hn : 1 < n) (hi : n < 10000000)
    (hnp : ¬ IsPrimePow n) (hc : core n) : False := by
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  have hl : 2 < n.minFac := by
    have hh := hp.two_le
    have hd := Nat.minFac_dvd n
    by_contra! hu
    rw [show n.minFac = 2 by omega] at hd
    obtain ⟨k,hk⟩ := ho
    omega
  by_cases hs : n.minFac ≤ 215
  · exact small_contra hn hi hnp hc hp hl rfl (cert _ hl hs) hs
  · exact large_contra hn hi hnp hc hp rfl (by omega)

private theorem both {x y : Bool} (ha : x = true) (hb : y = true) : (x && y) = true :=
  by simp [ha,hb]

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node3_3_3_0 : treeDigits 23 3 3 3333333 3 0 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node3_3_81_1 : treeDigits 20 3 3 3333333 81 1 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node3_3_81_28 : treeDigits 20 3 3 3333333 81 28 1 = true := by decide +kernel

private theorem node3_3_27_1 : treeDigits 21 3 3 3333333 27 1 2 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 3333333 < 27)]
  exact (both (both rfl node3_3_81_1) node3_3_81_28)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node3_3_81_10 : treeDigits 20 3 3 3333333 81 10 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node3_3_81_37 : treeDigits 20 3 3 3333333 81 37 2 = true := by decide +kernel

private theorem node3_3_27_10 : treeDigits 21 3 3 3333333 27 10 1 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 3333333 < 27)]
  exact (both (both rfl node3_3_81_10) node3_3_81_37)

private theorem node3_3_9_1 : treeDigits 22 3 3 3333333 9 1 2 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 3333333 < 9)]
  exact (both (both rfl node3_3_27_1) node3_3_27_10)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node3_3_81_4 : treeDigits 20 3 3 3333333 81 4 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node3_3_81_31 : treeDigits 20 3 3 3333333 81 31 2 = true := by decide +kernel

private theorem node3_3_27_4 : treeDigits 21 3 3 3333333 27 4 1 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 3333333 < 27)]
  exact (both (both rfl node3_3_81_4) node3_3_81_31)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node3_3_81_13 : treeDigits 20 3 3 3333333 81 13 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node3_3_81_40 : treeDigits 20 3 3 3333333 81 40 1 = true := by decide +kernel

private theorem node3_3_27_13 : treeDigits 21 3 3 3333333 27 13 2 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 3333333 < 27)]
  exact (both (both rfl node3_3_81_13) node3_3_81_40)

private theorem node3_3_9_4 : treeDigits 22 3 3 3333333 9 4 1 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 3333333 < 9)]
  exact (both (both rfl node3_3_27_4) node3_3_27_13)

private theorem node3_3_3_1 : treeDigits 23 3 3 3333333 3 1 2 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 3333333 < 3)]
  exact (both (both rfl node3_3_9_1) node3_3_9_4)

private theorem node3_3_1_0 : treeDigits 24 3 3 3333333 1 0 1 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 3333333 < 1)]
  exact (both (both rfl node3_3_3_0) node3_3_3_1)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node3_9_3_0 : treeDigits 23 3 9 1111111 3 0 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node3_9_27_1 : treeDigits 21 3 9 1111111 27 1 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node3_9_27_10 : treeDigits 21 3 9 1111111 27 10 1 = true := by decide +kernel

private theorem node3_9_9_1 : treeDigits 22 3 9 1111111 9 1 2 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 1111111 < 9)]
  exact (both (both rfl node3_9_27_1) node3_9_27_10)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node3_9_27_4 : treeDigits 21 3 9 1111111 27 4 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node3_9_27_13 : treeDigits 21 3 9 1111111 27 13 2 = true := by decide +kernel

private theorem node3_9_9_4 : treeDigits 22 3 9 1111111 9 4 1 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 1111111 < 9)]
  exact (both (both rfl node3_9_27_4) node3_9_27_13)

private theorem node3_9_3_1 : treeDigits 23 3 9 1111111 3 1 2 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 1111111 < 3)]
  exact (both (both rfl node3_9_9_1) node3_9_9_4)

private theorem node3_9_1_0 : treeDigits 24 3 9 1111111 1 0 1 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 1111111 < 1)]
  exact (both (both rfl node3_9_3_0) node3_9_3_1)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node3_27_3_0 : treeDigits 23 3 27 370370 3 0 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node3_27_3_1 : treeDigits 23 3 27 370370 3 1 2 = true := by decide +kernel

private theorem node3_27_1_0 : treeDigits 24 3 27 370370 1 0 1 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 370370 < 1)]
  exact (both (both rfl node3_27_3_0) node3_27_3_1)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow3_81 : powers 21 3 81 = true := by decide +kernel

private theorem pow3_27 : powers 22 3 27 = true := by
  rw [powers, if_neg (by decide : ¬ 9999999 < 27)]
  exact both node3_27_1_0 pow3_81

private theorem pow3_9 : powers 23 3 9 = true := by
  rw [powers, if_neg (by decide : ¬ 9999999 < 9)]
  exact both node3_9_1_0 pow3_27

private theorem pow3_3 : powers 24 3 3 = true := by
  rw [powers, if_neg (by decide : ¬ 9999999 < 3)]
  exact both node3_3_1_0 pow3_9

private theorem p3 : testPrime 3 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 3 ∧ pick 3 = 3)]
  exact pow3_3

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node5_5_5_0 : treeDigits 23 5 5 1999999 5 0 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node5_5_25_1 : treeDigits 22 5 5 1999999 25 1 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node5_5_25_6 : treeDigits 22 5 5 1999999 25 6 4 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node5_5_25_11 : treeDigits 22 5 5 1999999 25 11 2 = true := by decide +kernel

private theorem node5_5_5_1 : treeDigits 23 5 5 1999999 5 1 2 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 1999999 < 5)]
  exact (both (both (both rfl node5_5_25_1) node5_5_25_6) node5_5_25_11)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node5_5_25_2 : treeDigits 22 5 5 1999999 25 2 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node5_5_25_7 : treeDigits 22 5 5 1999999 25 7 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node5_5_25_12 : treeDigits 22 5 5 1999999 25 12 1 = true := by decide +kernel

private theorem node5_5_5_2 : treeDigits 23 5 5 1999999 5 2 1 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 1999999 < 5)]
  exact (both (both (both rfl node5_5_25_2) node5_5_25_7) node5_5_25_12)

private theorem node5_5_1_0 : treeDigits 24 5 5 1999999 1 0 1 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 1999999 < 1)]
  exact (both (both (both rfl node5_5_5_0) node5_5_5_1) node5_5_5_2)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node5_25_5_0 : treeDigits 23 5 25 399999 5 0 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node5_25_5_1 : treeDigits 23 5 25 399999 5 1 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node5_25_5_2 : treeDigits 23 5 25 399999 5 2 1 = true := by decide +kernel

private theorem node5_25_1_0 : treeDigits 24 5 25 399999 1 0 1 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 399999 < 1)]
  exact (both (both (both rfl node5_25_5_0) node5_25_5_1) node5_25_5_2)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow5_125 : powers 22 5 125 = true := by decide +kernel

private theorem pow5_25 : powers 23 5 25 = true := by
  rw [powers, if_neg (by decide : ¬ 9999999 < 25)]
  exact both node5_25_1_0 pow5_125

private theorem pow5_5 : powers 24 5 5 = true := by
  rw [powers, if_neg (by decide : ¬ 9999999 < 5)]
  exact both node5_5_1_0 pow5_25

private theorem p5 : testPrime 5 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 5 ∧ pick 5 = 5)]
  exact pow5_5

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node7_7_7_0 : treeDigits 23 7 7 1428571 7 0 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node7_7_49_1 : treeDigits 22 7 7 1428571 49 1 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node7_7_49_8 : treeDigits 22 7 7 1428571 49 8 4 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node7_7_49_15 : treeDigits 22 7 7 1428571 49 15 5 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node7_7_49_22 : treeDigits 22 7 7 1428571 49 22 5 = true := by decide +kernel

private theorem node7_7_7_1 : treeDigits 23 7 7 1428571 7 1 2 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 1428571 < 7)]
  exact (both (both (both (both rfl node7_7_49_1) node7_7_49_8) node7_7_49_15) node7_7_49_22)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node7_7_49_2 : treeDigits 22 7 7 1428571 49 2 6 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node7_7_49_9 : treeDigits 22 7 7 1428571 49 9 5 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node7_7_49_16 : treeDigits 22 7 7 1428571 49 16 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node7_7_49_23 : treeDigits 22 7 7 1428571 49 23 1 = true := by decide +kernel

private theorem node7_7_7_2 : treeDigits 23 7 7 1428571 7 2 6 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 1428571 < 7)]
  exact (both (both (both (both rfl node7_7_49_2) node7_7_49_9) node7_7_49_16) node7_7_49_23)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node7_7_49_3 : treeDigits 22 7 7 1428571 49 3 6 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node7_7_49_10 : treeDigits 22 7 7 1428571 49 10 5 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node7_7_49_17 : treeDigits 22 7 7 1428571 49 17 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node7_7_49_24 : treeDigits 22 7 7 1428571 49 24 1 = true := by decide +kernel

private theorem node7_7_7_3 : treeDigits 23 7 7 1428571 7 3 6 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 1428571 < 7)]
  exact (both (both (both (both rfl node7_7_49_3) node7_7_49_10) node7_7_49_17) node7_7_49_24)

private theorem node7_7_1_0 : treeDigits 24 7 7 1428571 1 0 1 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 1428571 < 1)]
  exact (both (both (both (both rfl node7_7_7_0) node7_7_7_1) node7_7_7_2) node7_7_7_3)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node7_49_7_0 : treeDigits 23 7 49 204081 7 0 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node7_49_7_1 : treeDigits 23 7 49 204081 7 1 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node7_49_7_2 : treeDigits 23 7 49 204081 7 2 6 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node7_49_7_3 : treeDigits 23 7 49 204081 7 3 6 = true := by decide +kernel

private theorem node7_49_1_0 : treeDigits 24 7 49 204081 1 0 1 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 204081 < 1)]
  exact (both (both (both (both rfl node7_49_7_0) node7_49_7_1) node7_49_7_2) node7_49_7_3)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow7_343 : powers 22 7 343 = true := by decide +kernel

private theorem pow7_49 : powers 23 7 49 = true := by
  rw [powers, if_neg (by decide : ¬ 9999999 < 49)]
  exact both node7_49_1_0 pow7_343

private theorem pow7_7 : powers 24 7 7 = true := by
  rw [powers, if_neg (by decide : ¬ 9999999 < 7)]
  exact both node7_7_1_0 pow7_49

private theorem p7 : testPrime 7 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 7 ∧ pick 7 = 7)]
  exact pow7_7

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node11_11_11_0 : treeDigits 23 11 11 909090 11 0 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node11_11_11_1 : treeDigits 23 11 11 909090 11 1 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node11_11_11_2 : treeDigits 23 11 11 909090 11 2 6 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node11_11_11_3 : treeDigits 23 11 11 909090 11 3 9 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node11_11_11_4 : treeDigits 23 11 11 909090 11 4 4 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node11_11_11_5 : treeDigits 23 11 11 909090 11 5 10 = true := by decide +kernel

private theorem node11_11_1_0 : treeDigits 24 11 11 909090 1 0 1 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 909090 < 1)]
  exact (both (both (both (both (both (both rfl node11_11_11_0) node11_11_11_1) node11_11_11_2) node11_11_11_3) node11_11_11_4) node11_11_11_5)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node11_121_1_0 : treeDigits 24 11 121 82644 1 0 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow11_1331 : powers 22 11 1331 = true := by decide +kernel

private theorem pow11_121 : powers 23 11 121 = true := by
  rw [powers, if_neg (by decide : ¬ 9999999 < 121)]
  exact both node11_121_1_0 pow11_1331

private theorem pow11_11 : powers 24 11 11 = true := by
  rw [powers, if_neg (by decide : ¬ 9999999 < 11)]
  exact both node11_11_1_0 pow11_121

private theorem p11 : testPrime 11 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 11 ∧ pick 11 = 11)]
  exact pow11_11

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node13_13_13_0 : treeDigits 23 13 13 769230 13 0 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node13_13_13_1 : treeDigits 23 13 13 769230 13 1 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node13_13_13_2 : treeDigits 23 13 13 769230 13 2 6 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node13_13_13_3 : treeDigits 23 13 13 769230 13 3 7 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node13_13_13_4 : treeDigits 23 13 13 769230 13 4 5 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node13_13_13_5 : treeDigits 23 13 13 769230 13 5 5 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node13_13_13_6 : treeDigits 23 13 13 769230 13 6 1 = true := by decide +kernel

private theorem node13_13_1_0 : treeDigits 24 13 13 769230 1 0 1 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 769230 < 1)]
  exact (both (both (both (both (both (both (both rfl node13_13_13_0) node13_13_13_1) node13_13_13_2) node13_13_13_3) node13_13_13_4) node13_13_13_5) node13_13_13_6)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node13_169_1_0 : treeDigits 24 13 169 59171 1 0 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow13_2197 : powers 22 13 2197 = true := by decide +kernel

private theorem pow13_169 : powers 23 13 169 = true := by
  rw [powers, if_neg (by decide : ¬ 9999999 < 169)]
  exact both node13_169_1_0 pow13_2197

private theorem pow13_13 : powers 24 13 13 = true := by
  rw [powers, if_neg (by decide : ¬ 9999999 < 13)]
  exact both node13_13_1_0 pow13_169

private theorem p13 : testPrime 13 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 13 ∧ pick 13 = 13)]
  exact pow13_13

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node17_17_17_0 : treeDigits 23 17 17 588235 17 0 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node17_17_17_1 : treeDigits 23 17 17 588235 17 1 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node17_17_17_2 : treeDigits 23 17 17 588235 17 2 6 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node17_17_17_3 : treeDigits 23 17 17 588235 17 3 3 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node17_17_17_4 : treeDigits 23 17 17 588235 17 4 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node17_17_17_5 : treeDigits 23 17 17 588235 17 5 14 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node17_17_17_6 : treeDigits 23 17 17 588235 17 6 6 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node17_17_17_7 : treeDigits 23 17 17 588235 17 7 15 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node17_17_17_8 : treeDigits 23 17 17 588235 17 8 1 = true := by decide +kernel

private theorem node17_17_1_0 : treeDigits 24 17 17 588235 1 0 1 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 588235 < 1)]
  exact (both (both (both (both (both (both (both (both (both rfl node17_17_17_0) node17_17_17_1) node17_17_17_2) node17_17_17_3) node17_17_17_4) node17_17_17_5) node17_17_17_6) node17_17_17_7) node17_17_17_8)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node17_289_1_0 : treeDigits 24 17 289 34602 1 0 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow17_4913 : powers 22 17 4913 = true := by decide +kernel

private theorem pow17_289 : powers 23 17 289 = true := by
  rw [powers, if_neg (by decide : ¬ 9999999 < 289)]
  exact both node17_289_1_0 pow17_4913

private theorem pow17_17 : powers 24 17 17 = true := by
  rw [powers, if_neg (by decide : ¬ 9999999 < 17)]
  exact both node17_17_1_0 pow17_289

private theorem p17 : testPrime 17 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 17 ∧ pick 17 = 17)]
  exact pow17_17

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node19_19_19_0 : treeDigits 23 19 19 526315 19 0 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node19_19_19_1 : treeDigits 23 19 19 526315 19 1 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node19_19_19_2 : treeDigits 23 19 19 526315 19 2 6 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node19_19_19_3 : treeDigits 23 19 19 526315 19 3 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node19_19_19_4 : treeDigits 23 19 19 526315 19 4 13 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node19_19_19_5 : treeDigits 23 19 19 526315 19 5 5 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node19_19_19_6 : treeDigits 23 19 19 526315 19 6 12 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node19_19_19_7 : treeDigits 23 19 19 526315 19 7 12 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node19_19_19_8 : treeDigits 23 19 19 526315 19 8 7 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node19_19_19_9 : treeDigits 23 19 19 526315 19 9 18 = true := by decide +kernel

private theorem node19_19_1_0 : treeDigits 24 19 19 526315 1 0 1 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 526315 < 1)]
  exact (both (both (both (both (both (both (both (both (both (both rfl node19_19_19_0) node19_19_19_1) node19_19_19_2) node19_19_19_3) node19_19_19_4) node19_19_19_5) node19_19_19_6) node19_19_19_7) node19_19_19_8) node19_19_19_9)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node19_361_1_0 : treeDigits 24 19 361 27700 1 0 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow19_6859 : powers 22 19 6859 = true := by decide +kernel

private theorem pow19_361 : powers 23 19 361 = true := by
  rw [powers, if_neg (by decide : ¬ 9999999 < 361)]
  exact both node19_361_1_0 pow19_6859

private theorem pow19_19 : powers 24 19 19 = true := by
  rw [powers, if_neg (by decide : ¬ 9999999 < 19)]
  exact both node19_19_1_0 pow19_361

private theorem p19 : testPrime 19 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 19 ∧ pick 19 = 19)]
  exact pow19_19

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node23_23_23_0 : treeDigits 23 23 23 434782 23 0 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node23_23_23_1 : treeDigits 23 23 23 434782 23 1 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node23_23_23_2 : treeDigits 23 23 23 434782 23 2 6 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node23_23_23_3 : treeDigits 23 23 23 434782 23 3 20 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node23_23_23_4 : treeDigits 23 23 23 434782 23 4 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node23_23_23_5 : treeDigits 23 23 23 434782 23 5 22 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node23_23_23_6 : treeDigits 23 23 23 434782 23 6 4 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node23_23_23_7 : treeDigits 23 23 23 434782 23 7 5 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node23_23_23_8 : treeDigits 23 23 23 434782 23 8 13 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node23_23_23_9 : treeDigits 23 23 23 434782 23 9 21 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node23_23_23_10 : treeDigits 23 23 23 434782 23 10 20 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node23_23_23_11 : treeDigits 23 23 23 434782 23 11 22 = true := by decide +kernel

private theorem node23_23_1_0 : treeDigits 24 23 23 434782 1 0 1 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 434782 < 1)]
  exact (both (both (both (both (both (both (both (both (both (both (both (both rfl node23_23_23_0) node23_23_23_1) node23_23_23_2) node23_23_23_3) node23_23_23_4) node23_23_23_5) node23_23_23_6) node23_23_23_7) node23_23_23_8) node23_23_23_9) node23_23_23_10) node23_23_23_11)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow23_529 : powers 23 23 529 = true := by decide +kernel

private theorem pow23_23 : powers 24 23 23 = true := by
  rw [powers, if_neg (by decide : ¬ 9999999 < 23)]
  exact both node23_23_1_0 pow23_529

private theorem p23 : testPrime 23 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 23 ∧ pick 23 = 23)]
  exact pow23_23

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node29_29_29_0 : treeDigits 23 29 29 344827 29 0 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node29_29_29_1 : treeDigits 23 29 29 344827 29 1 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node29_29_29_2 : treeDigits 23 29 29 344827 29 2 6 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node29_29_29_3 : treeDigits 23 29 29 344827 29 3 20 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node29_29_29_4 : treeDigits 23 29 29 344827 29 4 12 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node29_29_29_5 : treeDigits 23 29 29 344827 29 5 20 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node29_29_29_6 : treeDigits 23 29 29 344827 29 6 25 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node29_29_29_7 : treeDigits 23 29 29 344827 29 7 10 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node29_29_29_8 : treeDigits 23 29 29 344827 29 8 23 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node29_29_29_9 : treeDigits 23 29 29 344827 29 9 16 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node29_29_29_10 : treeDigits 23 29 29 344827 29 10 26 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node29_29_29_11 : treeDigits 23 29 29 344827 29 11 7 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node29_29_29_12 : treeDigits 23 29 29 344827 29 12 22 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node29_29_29_13 : treeDigits 23 29 29 344827 29 13 11 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node29_29_29_14 : treeDigits 23 29 29 344827 29 14 1 = true := by decide +kernel

private theorem node29_29_1_0 : treeDigits 24 29 29 344827 1 0 1 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 344827 < 1)]
  exact (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both rfl node29_29_29_0) node29_29_29_1) node29_29_29_2) node29_29_29_3) node29_29_29_4) node29_29_29_5) node29_29_29_6) node29_29_29_7) node29_29_29_8) node29_29_29_9) node29_29_29_10) node29_29_29_11) node29_29_29_12) node29_29_29_13) node29_29_29_14)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow29_841 : powers 23 29 841 = true := by decide +kernel

private theorem pow29_29 : powers 24 29 29 = true := by
  rw [powers, if_neg (by decide : ¬ 9999999 < 29)]
  exact both node29_29_1_0 pow29_841

private theorem p29 : testPrime 29 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 29 ∧ pick 29 = 29)]
  exact pow29_29

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node31_31_31_0 : treeDigits 23 31 31 322580 31 0 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node31_31_31_1 : treeDigits 23 31 31 322580 31 1 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node31_31_31_2 : treeDigits 23 31 31 322580 31 2 6 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node31_31_31_3 : treeDigits 23 31 31 322580 31 3 20 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node31_31_31_4 : treeDigits 23 31 31 322580 31 4 8 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node31_31_31_5 : treeDigits 23 31 31 322580 31 5 4 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node31_31_31_6 : treeDigits 23 31 31 322580 31 6 25 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node31_31_31_7 : treeDigits 23 31 31 322580 31 7 22 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node31_31_31_8 : treeDigits 23 31 31 322580 31 8 5 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node31_31_31_9 : treeDigits 23 31 31 322580 31 9 12 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node31_31_31_10 : treeDigits 23 31 31 322580 31 10 27 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node31_31_31_11 : treeDigits 23 31 31 322580 31 11 27 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node31_31_31_12 : treeDigits 23 31 31 322580 31 12 26 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node31_31_31_13 : treeDigits 23 31 31 322580 31 13 7 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node31_31_31_14 : treeDigits 23 31 31 322580 31 14 27 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node31_31_31_15 : treeDigits 23 31 31 322580 31 15 30 = true := by decide +kernel

private theorem node31_31_1_0 : treeDigits 24 31 31 322580 1 0 1 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 322580 < 1)]
  exact (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both rfl node31_31_31_0) node31_31_31_1) node31_31_31_2) node31_31_31_3) node31_31_31_4) node31_31_31_5) node31_31_31_6) node31_31_31_7) node31_31_31_8) node31_31_31_9) node31_31_31_10) node31_31_31_11) node31_31_31_12) node31_31_31_13) node31_31_31_14) node31_31_31_15)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow31_961 : powers 23 31 961 = true := by decide +kernel

private theorem pow31_31 : powers 24 31 31 = true := by
  rw [powers, if_neg (by decide : ¬ 9999999 < 31)]
  exact both node31_31_1_0 pow31_961

private theorem p31 : testPrime 31 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 31 ∧ pick 31 = 31)]
  exact pow31_31

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node37_37_37_0 : treeDigits 23 37 37 270270 37 0 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node37_37_37_1 : treeDigits 23 37 37 270270 37 1 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node37_37_37_2 : treeDigits 23 37 37 270270 37 2 6 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node37_37_37_3 : treeDigits 23 37 37 270270 37 3 20 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node37_37_37_4 : treeDigits 23 37 37 270270 37 4 33 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node37_37_37_5 : treeDigits 23 37 37 270270 37 5 30 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node37_37_37_6 : treeDigits 23 37 37 270270 37 6 36 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node37_37_37_7 : treeDigits 23 37 37 270270 37 7 28 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node37_37_37_8 : treeDigits 23 37 37 270270 37 8 31 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node37_37_37_9 : treeDigits 23 37 37 270270 37 9 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node37_37_37_10 : treeDigits 23 37 37 270270 37 10 15 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node37_37_37_11 : treeDigits 23 37 37 270270 37 11 27 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node37_37_37_12 : treeDigits 23 37 37 270270 37 12 11 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node37_37_37_13 : treeDigits 23 37 37 270270 37 13 11 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node37_37_37_14 : treeDigits 23 37 37 270270 37 14 16 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node37_37_37_15 : treeDigits 23 37 37 270270 37 15 15 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node37_37_37_16 : treeDigits 23 37 37 270270 37 16 35 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node37_37_37_17 : treeDigits 23 37 37 270270 37 17 14 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node37_37_37_18 : treeDigits 23 37 37 270270 37 18 1 = true := by decide +kernel

private theorem node37_37_1_0 : treeDigits 24 37 37 270270 1 0 1 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 270270 < 1)]
  exact (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both rfl node37_37_37_0) node37_37_37_1) node37_37_37_2) node37_37_37_3) node37_37_37_4) node37_37_37_5) node37_37_37_6) node37_37_37_7) node37_37_37_8) node37_37_37_9) node37_37_37_10) node37_37_37_11) node37_37_37_12) node37_37_37_13) node37_37_37_14) node37_37_37_15) node37_37_37_16) node37_37_37_17) node37_37_37_18)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow37_1369 : powers 23 37 1369 = true := by decide +kernel

private theorem pow37_37 : powers 24 37 37 = true := by
  rw [powers, if_neg (by decide : ¬ 9999999 < 37)]
  exact both node37_37_1_0 pow37_1369

private theorem p37 : testPrime 37 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 37 ∧ pick 37 = 37)]
  exact pow37_37

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node41_41_41_0 : treeDigits 23 41 41 243902 41 0 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node41_41_41_1 : treeDigits 23 41 41 243902 41 1 2 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node41_41_41_2 : treeDigits 23 41 41 243902 41 2 6 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node41_41_41_3 : treeDigits 23 41 41 243902 41 3 20 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node41_41_41_4 : treeDigits 23 41 41 243902 41 4 29 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node41_41_41_5 : treeDigits 23 41 41 243902 41 5 6 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node41_41_41_6 : treeDigits 23 41 41 243902 41 6 22 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node41_41_41_7 : treeDigits 23 41 41 243902 41 7 29 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node41_41_41_8 : treeDigits 23 41 41 243902 41 8 37 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node41_41_41_9 : treeDigits 23 41 41 243902 41 9 35 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node41_41_41_10 : treeDigits 23 41 41 243902 41 10 10 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node41_41_41_11 : treeDigits 23 41 41 243902 41 11 27 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node41_41_41_12 : treeDigits 23 41 41 243902 41 12 1 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node41_41_41_13 : treeDigits 23 41 41 243902 41 13 7 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node41_41_41_14 : treeDigits 23 41 41 243902 41 14 27 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node41_41_41_15 : treeDigits 23 41 41 243902 41 15 6 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node41_41_41_16 : treeDigits 23 41 41 243902 41 16 13 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node41_41_41_17 : treeDigits 23 41 41 243902 41 17 36 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node41_41_41_18 : treeDigits 23 41 41 243902 41 18 17 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node41_41_41_19 : treeDigits 23 41 41 243902 41 19 36 = true := by decide +kernel

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem node41_41_41_20 : treeDigits 23 41 41 243902 41 20 1 = true := by decide +kernel

private theorem node41_41_1_0 : treeDigits 24 41 41 243902 1 0 1 = true := by
  rw [treeDigits, if_neg (by decide : ¬ 243902 < 1)]
  exact (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both rfl node41_41_41_0) node41_41_41_1) node41_41_41_2) node41_41_41_3) node41_41_41_4) node41_41_41_5) node41_41_41_6) node41_41_41_7) node41_41_41_8) node41_41_41_9) node41_41_41_10) node41_41_41_11) node41_41_41_12) node41_41_41_13) node41_41_41_14) node41_41_41_15) node41_41_41_16) node41_41_41_17) node41_41_41_18) node41_41_41_19) node41_41_41_20)

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow41_1681 : powers 23 41 1681 = true := by decide +kernel

private theorem pow41_41 : powers 24 41 41 = true := by
  rw [powers, if_neg (by decide : ¬ 9999999 < 41)]
  exact both node41_41_1_0 pow41_1681

private theorem p41 : testPrime 41 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 41 ∧ pick 41 = 41)]
  exact pow41_41

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow43_43 : powers 24 43 43 = true := by decide +kernel

private theorem p43 : testPrime 43 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 43 ∧ pick 43 = 43)]
  exact pow43_43

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow47_47 : powers 24 47 47 = true := by decide +kernel

private theorem p47 : testPrime 47 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 47 ∧ pick 47 = 47)]
  exact pow47_47

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow53_53 : powers 24 53 53 = true := by decide +kernel

private theorem p53 : testPrime 53 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 53 ∧ pick 53 = 53)]
  exact pow53_53

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow59_59 : powers 24 59 59 = true := by decide +kernel

private theorem p59 : testPrime 59 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 59 ∧ pick 59 = 59)]
  exact pow59_59

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow61_61 : powers 24 61 61 = true := by decide +kernel

private theorem p61 : testPrime 61 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 61 ∧ pick 61 = 61)]
  exact pow61_61

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow67_67 : powers 24 67 67 = true := by decide +kernel

private theorem p67 : testPrime 67 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 67 ∧ pick 67 = 67)]
  exact pow67_67

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow71_71 : powers 24 71 71 = true := by decide +kernel

private theorem p71 : testPrime 71 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 71 ∧ pick 71 = 71)]
  exact pow71_71

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow73_73 : powers 24 73 73 = true := by decide +kernel

private theorem p73 : testPrime 73 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 73 ∧ pick 73 = 73)]
  exact pow73_73

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow79_79 : powers 24 79 79 = true := by decide +kernel

private theorem p79 : testPrime 79 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 79 ∧ pick 79 = 79)]
  exact pow79_79

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow83_83 : powers 24 83 83 = true := by decide +kernel

private theorem p83 : testPrime 83 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 83 ∧ pick 83 = 83)]
  exact pow83_83

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow89_89 : powers 24 89 89 = true := by decide +kernel

private theorem p89 : testPrime 89 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 89 ∧ pick 89 = 89)]
  exact pow89_89

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow97_97 : powers 24 97 97 = true := by decide +kernel

private theorem p97 : testPrime 97 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 97 ∧ pick 97 = 97)]
  exact pow97_97

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow101_101 : powers 24 101 101 = true := by decide +kernel

private theorem p101 : testPrime 101 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 101 ∧ pick 101 = 101)]
  exact pow101_101

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow103_103 : powers 24 103 103 = true := by decide +kernel

private theorem p103 : testPrime 103 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 103 ∧ pick 103 = 103)]
  exact pow103_103

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow107_107 : powers 24 107 107 = true := by decide +kernel

private theorem p107 : testPrime 107 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 107 ∧ pick 107 = 107)]
  exact pow107_107

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow109_109 : powers 24 109 109 = true := by decide +kernel

private theorem p109 : testPrime 109 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 109 ∧ pick 109 = 109)]
  exact pow109_109

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow113_113 : powers 24 113 113 = true := by decide +kernel

private theorem p113 : testPrime 113 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 113 ∧ pick 113 = 113)]
  exact pow113_113

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow127_127 : powers 24 127 127 = true := by decide +kernel

private theorem p127 : testPrime 127 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 127 ∧ pick 127 = 127)]
  exact pow127_127

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow131_131 : powers 24 131 131 = true := by decide +kernel

private theorem p131 : testPrime 131 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 131 ∧ pick 131 = 131)]
  exact pow131_131

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow137_137 : powers 24 137 137 = true := by decide +kernel

private theorem p137 : testPrime 137 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 137 ∧ pick 137 = 137)]
  exact pow137_137

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow139_139 : powers 24 139 139 = true := by decide +kernel

private theorem p139 : testPrime 139 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 139 ∧ pick 139 = 139)]
  exact pow139_139

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow149_149 : powers 24 149 149 = true := by decide +kernel

private theorem p149 : testPrime 149 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 149 ∧ pick 149 = 149)]
  exact pow149_149

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow151_151 : powers 24 151 151 = true := by decide +kernel

private theorem p151 : testPrime 151 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 151 ∧ pick 151 = 151)]
  exact pow151_151

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow157_157 : powers 24 157 157 = true := by decide +kernel

private theorem p157 : testPrime 157 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 157 ∧ pick 157 = 157)]
  exact pow157_157

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow163_163 : powers 24 163 163 = true := by decide +kernel

private theorem p163 : testPrime 163 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 163 ∧ pick 163 = 163)]
  exact pow163_163

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow167_167 : powers 24 167 167 = true := by decide +kernel

private theorem p167 : testPrime 167 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 167 ∧ pick 167 = 167)]
  exact pow167_167

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow173_173 : powers 24 173 173 = true := by decide +kernel

private theorem p173 : testPrime 173 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 173 ∧ pick 173 = 173)]
  exact pow173_173

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow179_179 : powers 24 179 179 = true := by decide +kernel

private theorem p179 : testPrime 179 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 179 ∧ pick 179 = 179)]
  exact pow179_179

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow181_181 : powers 24 181 181 = true := by decide +kernel

private theorem p181 : testPrime 181 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 181 ∧ pick 181 = 181)]
  exact pow181_181

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow191_191 : powers 24 191 191 = true := by decide +kernel

private theorem p191 : testPrime 191 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 191 ∧ pick 191 = 191)]
  exact pow191_191

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow193_193 : powers 24 193 193 = true := by decide +kernel

private theorem p193 : testPrime 193 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 193 ∧ pick 193 = 193)]
  exact pow193_193

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow197_197 : powers 24 197 197 = true := by decide +kernel

private theorem p197 : testPrime 197 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 197 ∧ pick 197 = 197)]
  exact pow197_197

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow199_199 : powers 24 199 199 = true := by decide +kernel

private theorem p199 : testPrime 199 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 199 ∧ pick 199 = 199)]
  exact pow199_199

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 16384 in
private theorem pow211_211 : powers 24 211 211 = true := by decide +kernel

private theorem p211 : testPrime 211 = true := by
  rw [testPrime, if_pos (by decide : 3 ≤ 211 ∧ pick 211 = 211)]
  exact pow211_211


private theorem primeChecks (p : ℕ) (lo : 3 ≤ p) (hi : p ≤ 215) :
    testPrime p = true := by
  have hx : ∀ j : Fin 216, 3 ≤ j.val → pick j.val = j.val →
      j.val ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] : List ℕ) := by decide +kernel
  by_cases he : pick p = p
  · have hp := hx ⟨p, by omega⟩ lo he
    change p ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211] : List ℕ) at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p3
    · exact p5
    · exact p7
    · exact p11
    · exact p13
    · exact p17
    · exact p19
    · exact p23
    · exact p29
    · exact p31
    · exact p37
    · exact p41
    · exact p43
    · exact p47
    · exact p53
    · exact p59
    · exact p61
    · exact p67
    · exact p71
    · exact p73
    · exact p79
    · exact p83
    · exact p89
    · exact p97
    · exact p101
    · exact p103
    · exact p107
    · exact p109
    · exact p113
    · exact p127
    · exact p131
    · exact p137
    · exact p139
    · exact p149
    · exact p151
    · exact p157
    · exact p163
    · exact p167
    · exact p173
    · exact p179
    · exact p181
    · exact p191
    · exact p193
    · exact p197
    · exact p199
    · exact p211
  · simp [testPrime,he]

end CompositeCore

theorem OMA.solution : OMA.R_oeis_a246133_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro n ho hn hi hnp hd hc
  exact CompositeCore.finish CompositeCore.primeChecks ho hn hi hnp
    (fun p hp hpn => ⟨hd p hp hpn, fun h5 => hc p hp h5 hpn⟩)
