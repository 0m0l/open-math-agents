import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R3.H2.R1.H1.R1.H4.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H2.R3.H2.R1.H1.R1.H4.R1.H2.R1.H2.R1.H2.R1
-- Credit: @winsid96

/-!
# Odd weird numbers below 10^21 with fifth prime 43 or 47

The given step fixes the first four primes as 3, 7, 13, 23 and gives
3 exponent three. There are four more prime powers after the fifth.

First certify an integer search. With prefix product m and divisor sum s,
the gcd of 2m and s must divide the excess. For k remaining primes at
least z the remaining abundancy ratio is at most (z/(z-1))^k. At the
last prime, exponent one gives a divisibility test. Higher exponents
force the prime to equal 1 + floor(s/(2m-s)). The search checks these
conditions only. All bounds used to terminate the scans are proved below.

Then scale the divisors below each threshold to prove subset-sum
coverage. A central interval beginning at 19 leaves three possible
excesses, each dividing 18. The exponent of 13 must be even, since
7 divides the divisor sum of every odd power of 13. The size limit
leaves 2, 4 and 6, precisely the cases of the search.
-/

namespace OddBranch

def geom (p a : Nat) : Nat := (p^(a+1) - 1)/(p-1)

def powers (check : Nat → Nat → Bool) (m s p minRest : Nat) : Nat → Nat → Bool
  | 0, a => decide (10^21 ≤ m*p^a*minRest)
  | fuel+1, a =>
    decide (10^21 ≤ m*p^a*minRest) ||
      (check (m*p^a) (s*geom p a) && powers check m s p minRest fuel (a+1))

def misses (s d : Nat) : Bool :=
  (s-2) % d != 0 && (s-6) % d != 0 && (s-18) % d != 0

def lastCheck (m s b : Nat) : Bool :=
  let d := 2*m-s
  let p := s/d+1
  misses s d && (decide (p < b) || p%2 == 0 || decide (10^21 ≤ m*p^2) || misses s p)

def scan (stop pass : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, p => stop p ||
      ((Nat.gcd p 60415263063373835637355132068513997507264512000000000 != 1 || pass p) &&
        scan stop pass fuel (p+2))

def walk : Nat → (Nat → Bool) → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | 1, _, m, s, b => decide (2*m ≤ s) || 18 % (Nat.gcd (2*m) s) != 0 || lastCheck m s b
  | k+2, gate, m, s, b =>
    let r := s/(2*m-s)
    decide (2*m ≤ s) || 18 % (Nat.gcd (2*m) s) != 0 ||
    scan (fun p => decide (10^21 ≤ m*p^(k+2)) || decide (s*p^(k+2) ≤ 2*m*(p-1)^(k+2)))
      (fun p => !gate p || powers (fun u v => walk (k+1) (fun _ => true) u v (p+2))
        m s p (p^(k+1)) 14 1)
      5000 (max b (2*((r-1)/2)+1))

def checkCase (p j lo hi : Nat) : Bool :=
  powers (fun m s =>
    powers (fun u v =>
      powers (fun a b => walk 4 (fun x => decide (lo ≤ x ∧ x < hi)) a b (p+2)) u v p (45^4) 12 1)
       m s 23 (p*45^4) 12 1)
    (27*13^j) (40*geom 13 j) 7 (23*p*45^4) 12 1

open Finset

def valP (xs : List (ℕ × ℕ)) : ℕ := (xs.map fun x => x.1^x.2).prod

def sigP (xs : List (ℕ × ℕ)) : ℕ := (xs.map fun x => geom x.1 x.2).prod

def ordered (xs : List (ℕ × ℕ)) (b : ℕ) : Prop :=
  xs.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) b

lemma powers_ok {test : ℕ → ℕ → Bool} {m s p r a e fuel : ℕ}
    (h : powers test m s p r fuel a = true) (pos : 1 < p) (ae : a ≤ e)
    (size : m*p^e*r < 10^21) : test (m*p^e) (s*geom p e) = true := by
  induction fuel generalizing a with
  | zero =>
    have bad := Nat.mul_le_mul_right r (Nat.mul_le_mul_left m
      (Nat.pow_le_pow_right pos.le ae))
    rw [powers, decide_eq_true_eq] at h
    omega
  | succ f ih =>
    have bad := Nat.mul_le_mul_right r (Nat.mul_le_mul_left m
      (Nat.pow_le_pow_right pos.le ae))
    rw [powers, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
    rcases h with big | ⟨here, next⟩
    · omega
    rcases ae.eq_or_lt with rfl | less
    · exact here
    · exact ih next less

lemma scan_ok {stop pass : ℕ → Bool} {a p fuel : ℕ}
    (h : scan stop pass fuel a = true) (ap : a ≤ p) (pa : Odd a) (pp : Odd p)
    (hp : 43 < p) (pr : p.Prime)
    (more : ∀ z, a ≤ z → z ≤ p → stop z ≠ true) : pass p = true := by
  induction fuel generalizing a with
  | zero => simp [scan] at h
  | succ f ih =>
    rw [scan, Bool.or_eq_true, Bool.and_eq_true] at h
    obtain ⟨here, next⟩ := h.resolve_left (more a le_rfl ap)
    rcases ap.eq_or_lt with rfl | less
    · have co : Nat.gcd a 60415263063373835637355132068513997507264512000000000 = 1 := by
        rw [show (60415263063373835637355132068513997507264512000000000:ℕ) = Nat.factorial 43 by decide]
        exact pr.coprime_factorial_of_lt hp
      simpa only [co, bne_self_eq_false, Bool.false_or] using here
    · obtain ⟨u, hu⟩ := pa
      obtain ⟨v, hv⟩ := pp
      exact ih next (by omega) ⟨u+1, by omega⟩ (fun z az zp => more z (by omega) zp)

lemma geom_eq (p a : ℕ) (hp : 2 ≤ p) : geom p a = ∑ k ∈ range (a+1), p^k :=
  (Nat.geomSum_eq hp _).symm

lemma geom_scale (p a : ℕ) (hp : 2 ≤ p) : geom p a * (p-1) + 1 = p^a*p := by
  rw [geom_eq p a hp, ← pow_succ]
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p)] using geom_sum_mul_add (p-1) (a+1)

lemma geom_step (p a : ℕ) (hp : 2 ≤ p) : geom p (a+1) = geom p a + p^(a+1) := by
  rw [geom_eq p (a+1) hp, geom_eq p a hp, sum_range_succ]

lemma geom_low (p a : ℕ) (hp : 2 ≤ p) : p^a ≤ geom p a := by
  cases a with
  | zero => simp [geom_eq p _ hp]
  | succ a => rw [geom_step p a hp]; omega

lemma geom_more (p a : ℕ) (hp : 2 ≤ p) (ha : 0 < a) : p^a < geom p a := by
  cases a with
  | zero => omega
  | succ a =>
    rw [geom_step p a hp]
    have := geom_low p a hp
    have : 0 < p^a := Nat.pow_pos (by omega)
    omega

lemma geom_lower (p a : ℕ) (hp : 2 ≤ p) (ha : 0 < a) :
    (p+1)*p^a ≤ geom p a*p := by
  cases a with
  | zero => omega
  | succ a =>
    rw [geom_step p a hp]
    have low := Nat.mul_le_mul_right p (geom_low p a hp)
    rw [← pow_succ] at low
    nlinarith only [low]

lemma geom_upper {p z a : ℕ} (hp : 2 ≤ p) (hz : 1 ≤ z) (le : z ≤ p) :
    (z-1)*geom p a ≤ z*p^a := by
  have eq := geom_scale p a hp
  have low := geom_low p a hp
  have one : p-1+1 = p := by omega
  have two : z-1+1 = z := by omega
  nlinarith only [eq, congrArg (· * geom p a) one, congrArg (· * geom p a) two,
    Nat.mul_le_mul_left (p-z) low, congrArg (· * geom p a) (Nat.sub_add_cancel le),
    congrArg (· * p^a) (Nat.sub_add_cancel le)]

lemma divisor_bounds {xs : List (ℕ × ℕ)} {b z : ℕ}
    (ok : ordered xs b) (hz : 1 ≤ z) (le : z ≤ b) :
    z^xs.length ≤ valP xs ∧ valP xs ≤ sigP xs ∧
    (z-1)^xs.length * sigP xs ≤ z^xs.length * valP xs := by
  induction xs generalizing b with
  | nil => simp [valP, sigP]
  | cons x xs ih =>
    rcases x with ⟨p,a⟩
    obtain ⟨bp, large, _, _, ha, rest⟩ := ok
    change b ≤ p at bp
    change 2 < p at large
    change 0 < a at ha
    obtain ⟨lo, mid, hi⟩ := ih rest (by omega)
    have h1 := Nat.pow_le_pow_right (by omega : 1 ≤ p) ha
    rw [pow_one] at h1
    rw [List.length_cons, pow_succ, pow_succ]
    change _ ≤ p^a * valP xs ∧ p^a * valP xs ≤ geom p a * sigP xs ∧
      _ * (geom p a * sigP xs) ≤ _ * (p^a * valP xs)
    refine ⟨?_, Nat.mul_le_mul (geom_low p a (by omega)) mid, ?_⟩
    · rw [mul_comm _ z]
      exact Nat.mul_le_mul (by omega) lo
    · convert Nat.mul_le_mul hi (geom_upper (a := a) (p := p) (by omega) hz (by omega)) using 1 <;> ring

lemma one_more {p a b : ℕ} {xs : List (ℕ × ℕ)} (hp : 2 < p) (ha : 0 < a)
    (h : ordered xs b) (hb : 1 ≤ b) :
    valP ((p,a)::xs) < sigP ((p,a)::xs) := by
  obtain ⟨low, mid, _⟩ := divisor_bounds h (z := 1) le_rfl hb
  rw [one_pow] at low
  exact Nat.mul_lt_mul_of_lt_of_le (geom_more p a hp.le ha) mid (low.trans mid)

lemma passes_gcd {m s v w E : ℕ} (he : E = 2 ∨ E = 6 ∨ E = 18)
    (eq : s*w = 2*m*v + E) : 18 % (Nat.gcd (2*m) s) = 0 := by
  have first : Nat.gcd (2*m) s ∣ s*w := dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have second : Nat.gcd (2*m) s ∣ 2*m*v := dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have hd : Nat.gcd (2*m) s ∣ E := by
    rw [eq] at first
    exact (Nat.dvd_add_right second).mp first
  exact Nat.mod_eq_zero_of_dvd (hd.trans (by rcases he with rfl | rfl | rfl <;> decide))

lemma prefix_deficit {m s v w E : ℕ} (hm : 27 ≤ m) (he : E ≤ 18)
    (lt : v < w) (eq : s*w = 2*m*v+E) : s < 2*m := by
  by_contra! bad
  have := Nat.mul_le_mul bad lt
  rw [Nat.mul_succ] at this
  omega

lemma stop_false {z k m s v w E : ℕ} (hz : 1 < z) (he : 0 < E)
    (eq : s*w = 2*m*v+E) (size : m*v < 10^21)
    (lo : z^k ≤ v) (hi : (z-1)^k * w ≤ z^k * v) :
    (decide (10^21 ≤ m*z^k) || decide (s*z^k ≤ 2*m*(z-1)^k)) ≠ true := by
  rw [ne_eq, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  rintro (bad | bad)
  · exact (not_le.mpr size) (bad.trans (Nat.mul_le_mul_left m lo))
  · have less : 2*m*v*(z-1)^k < s*w*(z-1)^k :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    have opp : s*w*(z-1)^k ≤ 2*m*v*(z-1)^k := calc
      _ = s*((z-1)^k*w) := by ring
      _ ≤ s*(z^k*v) := Nat.mul_le_mul_left s hi
      _ = s*z^k*v := (mul_assoc _ _ _).symm
      _ ≤ 2*m*(z-1)^k*v := Nat.mul_le_mul_right _ bad
      _ = _ := by ring
    exact less.not_ge opp

lemma first_min {p a m s v w E : ℕ} (hp : 2 ≤ p) (ha : 0 < a)
    (he : E ≤ 18) (lo : 19 ≤ v) (mid : v ≤ w) (defic : s < 2*m)
    (eq : s*(geom p a*w) = 2*m*(p^a*v)+E) :
    s/(2*m-s) ≤ p := by
  have size : E*p < p^a*v := by
    have hh := Nat.pow_le_pow_right (by omega : 1 ≤ p) ha
    rw [pow_one] at hh
    rw [mul_comm E]
    exact Nat.mul_lt_mul_of_le_of_lt hh (by omega) (by omega)
  have key : s*(p+1) ≤ 2*m*p := by
    by_contra! bad
    have low : (2*m*p+1)*(p^a*v) ≤ s*(geom p a*w)*p := calc
      _ ≤ s*(p+1)*(p^a*v) := Nat.mul_le_mul_right _ bad
      _ = s*((p+1)*p^a*v) := by ring
      _ ≤ s*(geom p a*p*w) := Nat.mul_le_mul_left s (Nat.mul_le_mul (geom_lower p a hp ha) mid)
      _ = _ := by ring
    rw [eq] at low
    nlinarith only [size, low]
  have rel : s ≤ (2*m-s)*p := by
    rw [Nat.sub_mul]
    rw [Nat.mul_succ] at key
    omega
  exact (Nat.div_le_div_right rel).trans
    (le_of_eq (Nat.mul_div_cancel_left _ (by omega : 0 < 2*m-s)))

lemma factor_mod {p a m s E : ℕ} (hp : 2 ≤ p)
    (eq : s*geom p (a+1) = 2*m*p^(a+1)+E) : (s-E)%p = 0 := by
  have step : geom p (a+1) = geom p a * p + 1 := by
    rw [geom_step p a hp, pow_succ]
    have h := geom_scale p a hp
    have h' : geom p a * (p-1) + geom p a = geom p a * p := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    omega
  have div : p ∣ s*geom p (a+1)-E := by
    rw [eq, Nat.add_sub_cancel, pow_succ, ← mul_assoc]
    exact dvd_mul_left p _
  have div' : p ∣ s*geom p (a+1)-s := by
    rw [step, Nat.mul_succ, Nat.add_sub_cancel, ← mul_assoc]
    exact dvd_mul_left p _
  have aux : s ≤ s*geom p (a+1) := by rw [step, Nat.mul_succ]; omega
  have both := Nat.dvd_sub div div'
  rw [show s*geom p (a+1)-E-(s*geom p (a+1)-s) = s-E by omega] at both
  exact Nat.mod_eq_zero_of_dvd both

lemma high_power {p a m s E : ℕ} (hp : 2 ≤ p) (hs : E < s)
    (defic : s < 2*m)
    (eq : s*geom p (a+2) = 2*m*p^(a+2)+E) : s/(2*m-s)+1 = p := by
  have plus : 2*m-s+s = 2*m := Nat.sub_add_cancel defic.le
  have pos : 0 < 2*m-s := by omega
  have lb : s < (2*m-s)*p := by
    have key := eq
    rw [geom_step p (a+1) hp, mul_add, pow_succ p (a+1)] at key
    have extra := Nat.mul_le_mul_left s (geom_more p (a+1) hp (by omega))
    rw [Nat.mul_succ] at extra
    apply Nat.lt_of_mul_lt_mul_right (a := p^(a+1))
    nlinarith only [key, extra, hs, congrArg (· * (p^(a+1)*p)) plus]
  have ub : (2*m-s)*(p-1) < s := by
    have less : 2*m*(p-1) < s*p := by
      apply Nat.lt_of_mul_lt_mul_right (a := p^(a+2))
      have eq' := congrArg (· * (p-1)) eq
      have idn := congrArg (s * ·) (geom_scale p (a+2) hp)
      nlinarith only [eq', idn, show 0 < s by omega, Nat.zero_le (E*(p-1))]
    have h1 := congrArg (· * (p-1)) plus
    have h2 : s*(p-1)+s = s*p := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    nlinarith only [less, h1, h2]
  have lt := (Nat.div_lt_iff_lt_mul pos).2 (by rw [mul_comm]; exact lb : s < p*(2*m-s))
  have ge := (Nat.le_div_iff_mul_le pos).2 (by rw [mul_comm]; exact ub.le : (p-1)*(2*m-s) ≤ s)
  omega

lemma forbid_mod {s d E : ℕ} (h : misses s d = true) (he : E = 2 ∨ E = 6 ∨ E = 18) :
    (s-E)%d ≠ 0 := by
  simp only [misses, Bool.and_eq_true, bne_iff_ne] at h
  rcases he with rfl | rfl | rfl
  · exact h.1.1
  · exact h.1.2
  · exact h.2

lemma last_ok {p a m s b E : ℕ} (hp : 2 ≤ p) (ha : 0 < a) (bp : b ≤ p) (op : Odd p)
    (hs : E < s) (defic : s < 2*m) (he : E = 2 ∨ E = 6 ∨ E = 18)
    (eq : s*geom p a = 2*m*p^a+E) (size : m*p^a < 10^21)
    (pass : lastCheck m s b = true) : False := by
  unfold lastCheck at pass
  rw [Bool.and_eq_true] at pass
  obtain ⟨single, multiple⟩ := pass
  rcases a with _ | _ | a
  · omega
  · rw [show geom p 1 = 1+p by simp [geom_eq p _ hp, sum_range_succ], pow_one,
      mul_add, mul_one] at eq
    apply forbid_mod single he
    rw [show s-E = (2*m-s)*p by rw [Nat.sub_mul]; omega]
    exact Nat.mul_mod_right _ _
  · rw [high_power hp hs defic eq] at multiple
    have lt : m*p^2 < 10^21 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left m
        (Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega))) size
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at multiple
    obtain ⟨u, hu⟩ := op
    rcases multiple with ((bad | bad) | bad) | modp
    · omega
    · omega
    · omega
    · exact forbid_mod modp he (factor_mod hp eq)

lemma walk_ok {xs : List (ℕ × ℕ)} {m s b E : ℕ} {gate : ℕ → Bool}
    (hm : 27 ≤ m) (hs : 27 ≤ s) (hb : 45 ≤ b) (odd : Odd b)
    (he : E = 2 ∨ E = 6 ∨ E = 18) (ok : ordered xs b)
    (allowed : ∀ x ys, xs = x::ys → gate x.1 = true)
    (size : m*valP xs < 10^21) (eq : s*sigP xs = 2*m*valP xs+E)
    (h : walk xs.length gate m s b = true) : False := by
  induction xs generalizing m s b gate with
  | nil => simp [walk] at h
  | cons x xs ih =>
    rcases x with ⟨p,a⟩
    obtain ⟨bp, hp, pr, op, ha, rest⟩ := ok
    change b ≤ p at bp
    change 2 < p at hp
    change p.Prime at pr
    change Odd p at op
    change 0 < a at ha
    change ordered xs (p+2) at rest
    have defic := prefix_deficit hm (by omega : E ≤ 18)
      (one_more hp ha rest (by omega)) eq
    have g := passes_gcd he eq
    have allow : gate p = true := allowed _ _ rfl
    change m*(p^a*valP xs) < 10^21 at size
    change s*(geom p a*sigP xs) = 2*m*(p^a*valP xs)+E at eq
    cases xs with
    | nil =>
      simp only [List.length_nil, List.length_cons, walk, decide_eq_false defic.not_ge,
        g, bne_self_eq_false, Bool.false_or] at h
      simp only [valP, sigP, List.map_nil, List.prod_nil, mul_one] at eq size
      exact last_ok hp.le ha bp op (by omega) defic he eq size h
    | cons y ys =>
      have low := divisor_bounds rest (by omega : 1 ≤ p) (by omega)
      have v : 19 ≤ valP (y::ys) := by
        refine le_trans ?_ low.1
        have := Nat.pow_le_pow_right (by omega : 1 ≤ p)
          (show 1 ≤ (y::ys).length by simp)
        rw [pow_one] at this
        omega
      have threshold := first_min hp.le ha (by omega) v low.2.1 defic eq
      let start := max b (2*((s/(2*m-s)-1)/2)+1)
      have ls : b ≤ start := le_max_left _ _
      have sp : start ≤ p := max_le bp (by omega)
      have os : Odd start := by
        rcases max_choice b (2*((s/(2*m-s)-1)/2)+1) with e | e
        · rw [show start = b from e]; exact odd
        · exact ⟨_, e⟩
      rw [List.length_cons, List.length_cons, walk] at h
      simp only [g, bne_self_eq_false, decide_eq_false defic.not_ge, Bool.false_or] at h
      have test := scan_ok h sp os op (by omega) pr (by
        intro z az zp
        obtain ⟨lo, _, hi⟩ := divisor_bounds
          (xs := (p,a)::y::ys) (b := z)
          (show ordered ((p,a)::y::ys) z from ⟨zp,hp,pr,op,ha,rest⟩) (by omega : 1 ≤ z) (le_refl z)
        exact stop_false (by omega) (by omega : 0 < E) eq size lo hi)
      simp only [allow, Bool.not_true, Bool.false_or] at test
      have smaller := powers_ok (e := a) test (by omega) ha (by
        change m*p^a*p^(y::ys).length < 10^21
        exact lt_of_le_of_lt (Nat.mul_le_mul_left (m*p^a) low.1)
          (by rw [mul_assoc]; exact size))
      apply ih (m := m*p^a) (s := s*geom p a) (b := p+2) (gate := fun _ => true)
      · exact hm.trans (Nat.le_mul_of_pos_right m (Nat.pow_pos (by omega)))
      · exact hs.trans (Nat.le_mul_of_pos_right s
          ((Nat.pow_pos (by omega : 0 < p)).trans_le (geom_low p a hp.le)))
      · omega
      · obtain ⟨u, hu⟩ := op
        exact ⟨u+1, by omega⟩
      · exact rest
      · exact fun _ _ _ => rfl
      · rw [mul_assoc]; exact size
      · rw [mul_assoc, ← mul_assoc 2 m, mul_assoc (2*m)]
        exact eq
      · exact smaller

def Covered (p j lo hi : ℕ) : Prop :=
  ∀ q : ℕ, lo ≤ q → q < hi → ∃ a b : ℕ, a ≤ q ∧ q < b ∧ checkCase p j a b = true

theorem block {p j a b : ℕ} (h : checkCase p j a b = true) : Covered p j a b :=
  fun _ l u => ⟨a, b, l, u, h⟩

theorem splice {p j a b : ℕ} (mid : ℕ) (h : checkCase p j a mid = true)
    (rest : Covered p j mid b) : Covered p j a b := by
  intro q aq qb
  by_cases t : q < mid
  · exact block h q aq t
  · exact rest q (by omega) qb

lemma suffix_head {xs : List (ℕ × ℕ)} {b : ℕ}
    (ok : ordered xs b) (len : xs.length = 4) (hb : 45 ≤ b) :
    ∃ q : ℕ, q ≤ valP xs ∧ ∀ x ys, xs = x::ys → x.1 = q := by
  cases xs with
  | nil => simp at len
  | cons x xs =>
    have h : ordered (x::xs) x.1 :=
      ⟨le_rfl, ok.2⟩
    have bp : b ≤ x.1 := ok.1
    have lo := (divisor_bounds h (z := x.1) (by omega) le_rfl).1
    have small := Nat.pow_le_pow_right (by omega : 1 ≤ x.1)
      (show 1 ≤ (x::xs).length by simp)
    rw [pow_one] at small
    refine ⟨x.1, small.trans lo, ?_⟩
    intro y ys eq
    exact congrArg Prod.fst (List.cons.inj eq).1.symm

lemma arithmetic {p i j k l E : ℕ} {ys : List (ℕ × ℕ)}
    (hp : p = 43 ∨ p = 47) (hi : 0 < i) (hk : 0 < k) (hl : 0 < l)
    (ok : ordered ys (p+2)) (len : ys.length = 4)
    (he : E = 2 ∨ E = 6 ∨ E = 18) (cases : Covered p j 0 (10^21))
    (size : 27*13^j*7^i*23^k*p^l*valP ys < 10^21)
    (eq : 40*geom 13 j*geom 7 i*geom 23 k*geom p l*sigP ys =
      2*(27*13^j*7^i*23^k*p^l)*valP ys+E) : False := by
  have pos : 43 ≤ p := by omega
  have low := (divisor_bounds ok (by decide : 1 ≤ 45) (by omega)).1
  rw [len] at low
  have mp : 27 ≤ 27*13^j*7^i*23^k*p^l := by
    iterate 4 apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    exact le_rfl
  have sg : 27 ≤ 40*geom 13 j*geom 7 i*geom 23 k*geom p l := by
    have positive : ∀ q a : ℕ, 2 ≤ q → 0 < geom q a :=
      fun q a h => (Nat.pow_pos (by omega : 0 < q)).trans_le (geom_low q a h)
    iterate 4 apply le_trans _ (Nat.le_mul_of_pos_right _ (positive _ _ (by omega)))
    exact (by decide : 27 ≤ 40)
  obtain ⟨q, qle, head⟩ := suffix_head ok len (by omega)
  have lt : q < 10^21 := lt_of_le_of_lt
    (qle.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 27*13^j*7^i*23^k*p^l))) size
  obtain ⟨a,b,aq,qb,test⟩ := cases q (Nat.zero_le _) lt
  have h1 := Nat.pow_le_pow_right (by omega : 1 ≤ p) hl
  have h2 := Nat.pow_le_pow_right (by decide : 1 ≤ 23) hk
  rw [pow_one] at h1 h2
  unfold checkCase at test
  have t1 := powers_ok test (by decide) hi (by
    apply lt_of_le_of_lt _ size
    rw [mul_assoc (27*13^j*7^i*23^k), mul_assoc (27*13^j*7^i), mul_assoc 23]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 (Nat.mul_le_mul h1 low)))
  have t2 := powers_ok t1 (by decide) hk (by
    apply lt_of_le_of_lt _ size
    rw [mul_assoc (27*13^j*7^i*23^k)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 low))
  have t3 := powers_ok t2 (by omega) hl
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ low) size)
  have op : Odd (p+2) := by rcases hp with rfl | rfl <;> decide
  rw [← len] at t3
  exact walk_ok mp sg (by omega) op he ok (by
    intro x xs hx
    simp only [head x xs hx, decide_eq_true_eq]
    exact ⟨aq, qb⟩) size eq t3

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 12000 in
theorem certified :
    Covered 43 2 0 (10^21) ∧
    Covered 43 4 0 (10^21) ∧
    Covered 43 6 0 (10^21) ∧
    Covered 47 2 0 (10^21) ∧
    Covered 47 4 0 (10^21) ∧
    Covered 47 6 0 (10^21) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine splice 61 (by decide +kernel) ?_
    refine splice 68 (by decide +kernel) ?_
    refine splice 73 (by decide +kernel) ?_
    refine splice 79 (by decide +kernel) ?_
    refine splice 83 (by decide +kernel) ?_
    refine splice 109 (by decide +kernel) ?_
    exact block (by decide +kernel)
  · refine splice 61 (by decide +kernel) ?_
    refine splice 67 (by decide +kernel) ?_
    refine splice 73 (by decide +kernel) ?_
    refine splice 79 (by decide +kernel) ?_
    refine splice 101 (by decide +kernel) ?_
    exact block (by decide +kernel)
  · exact block (by decide +kernel)
  · refine splice 71 (by decide +kernel) ?_
    refine splice 79 (by decide +kernel) ?_
    exact block (by decide +kernel)
  · refine splice 68 (by decide +kernel) ?_
    refine splice 83 (by decide +kernel) ?_
    exact block (by decide +kernel)
  · exact block (by decide +kernel)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H4.R1.H1.lean (via LTS Wiki)
-- Adapt divisorSum_eq of OddWeirdSubproblems, writing the sums explicitly.
lemma divisor_formula (fs : List (ℕ × ℕ))
    (valid : (∀ x ∈ fs, x.1.Prime) ∧ fs.Pairwise (fun x y => x.1 < y.1)) :
    (fs.map fun x => ∑ r ∈ range (x.2+1), x.1^r).prod =
      ∑ d ∈ (fs.map fun x : ℕ × ℕ => x.1^x.2).prod.divisors, d := by
  induction fs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, order⟩ := valid
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp order
    have primes : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hx := hp x (by simp)
    have cop : (x.1 ^ x.2).Coprime (xs.map fun x : ℕ × ℕ => x.1^x.2).prod := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ hx (primes y hy) (head y hy).ne
    rcases x with ⟨p,e⟩
    simp only [List.map_cons, List.prod_cons]
    rw [cop.sum_divisors_mul, ← ih ⟨primes, tail⟩, Nat.sum_divisors_prime_pow hx]

lemma seven_odd_sum {j : ℕ} (hj : Odd j) :
    7 ∣ ∑ r ∈ range (j+1), (13:ℕ)^r := by
  obtain ⟨a, rfl⟩ := hj
  induction a with
  | zero => decide
  | succ a ih =>
    rw [show 2*(a+1)+1+1 = 2*a+1+1+1+1 by omega,
      sum_range_succ, sum_range_succ, add_assoc, pow_succ (13:ℕ) (2*a+1+1)]
    apply dvd_add ih
    exact ⟨2 * 13^(2*a+1+1), by ring⟩

lemma classify {n S E : ℕ} (ho : Odd n) (h4 : 4 ∣ S)
    (eq : S = 2*n+E) (pos : 0 < E) (low : E < 19) (ne10 : E ≠ 10) (ne14 : E ≠ 14) :
    E = 2 ∨ E = 6 ∨ E = 18 := by
  obtain ⟨a, ha⟩ := ho
  omega

set_option maxHeartbeats 1000000 in
lemma excess_small {n S : ℕ} (hn : 19 ≤ n) (odd : Odd n) (h4 : 4 ∣ S)
    (hs : S = ∑ d ∈ n.divisors, d) (hw : n.Weird)
    (three : 3 ∣ n) (seven : 7 ∣ n) (thirteen : 13 ∣ n)
    (cover : ∀ t : ℕ, 19 ≤ t → t+19 ≤ ∑ d ∈ n.properDivisors, d →
      ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t) :
    ∃ E : ℕ, (E = 2 ∨ E = 6 ∨ E = 18) ∧ S = 2*n+E := by
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  have large : n < ∑ d ∈ n.properDivisors, d := hw.1
  let E := S - 2*n
  have pos : 0 < E := by unfold E; omega
  have eq : S = 2*n+E := by unfold E; omega
  have miss (T : Finset ℕ) (ht : T ⊆ n.properDivisors)
      (hts : ∑ d ∈ T, d = E) : False := by
    apply hw.2
    refine ⟨hw.pos, n.properDivisors \ T, sdiff_subset, ?_⟩
    have hsum := sum_sdiff (f := fun d : ℕ => d) ht
    omega
  have low : E < 19 := by
    by_contra! ge
    obtain ⟨T, ht, hts⟩ := cover E ge (by omega)
    exact miss T ht hts
  have ne10 : E ≠ 10 := by
    intro h
    apply miss {3, 7}
    · exact insert_subset_iff.mpr
        ⟨Nat.mem_properDivisors.mpr ⟨three, lt_of_lt_of_le (by decide) hn⟩,
          singleton_subset_iff.mpr (Nat.mem_properDivisors.mpr
            ⟨seven, lt_of_lt_of_le (by decide) hn⟩)⟩
    · rw [sum_pair (by decide : (3:ℕ) ≠ 7), h]
  have ne14 : E ≠ 14 := by
    intro h
    apply miss {1, 13}
    · exact insert_subset_iff.mpr
        ⟨Nat.mem_properDivisors.mpr ⟨one_dvd _, lt_of_lt_of_le (by decide) hn⟩,
          singleton_subset_iff.mpr (Nat.mem_properDivisors.mpr
            ⟨thirteen, lt_of_lt_of_le (by decide) hn⟩)⟩
    · rw [sum_pair (by decide : (1:ℕ) ≠ 13), h]
  exact ⟨E, classify odd h4 eq pos low ne10 ne14, eq⟩

lemma step_lower {s : Finset ℕ} {a b : ℕ} (h : a ∈ s) (ab : a < b) :
    (∑ d ∈ s.filter (· < a), d) + a ≤ ∑ d ∈ s.filter (· < b), d := by
  have sub : insert a (s.filter (· < a)) ⊆ s.filter (· < b) := by
    intro d hd
    rcases mem_insert.mp hd with rfl | lt
    · exact mem_filter.mpr ⟨h, ab⟩
    obtain ⟨hs, hl⟩ := mem_filter.mp lt
    exact mem_filter.mpr ⟨hs, hl.trans ab⟩
  rw [add_comm, ← sum_insert (s := s.filter (· < a)) (a := a) (f := fun d => d) (by simp)]
  exact sum_le_sum_of_subset sub

set_option maxHeartbeats 1500000 in
lemma seed_mass (a : ℕ) (lo : 24 ≤ a) (hi : 3*a ≤ 56511) :
    a+37 ≤ ∑ d ∈ (56511:ℕ).properDivisors.filter (· < a), d := by
  let s := (56511:ℕ).properDivisors
  let F (x : ℕ) := ∑ d ∈ s.filter (· < x), d
  change a+37 ≤ F a
  by_contra! fail
  have step {b i : ℕ} (j : ℕ) (hd : i ∣ 56511) (ij : i < j) (bj : j+37 ≤ b+i)
      (old : b ≤ F i ∧ i < a) : b+i ≤ F j ∧ j < a := by
    have mem : i ∈ s := Nat.mem_properDivisors.mpr ⟨hd, by omega⟩
    have first : F i + i ≤ F a := step_lower mem old.2
    have second : F i + i ≤ F j := step_lower mem ij
    omega
  have init : 54 ≤ F 23 ∧ 23 < a := by
    let A : Finset ℕ := {1,3,7,9,13,21}
    have sub : A ⊆ s.filter (· < 23) := by
      simp only [A, insert_subset_iff, singleton_subset_iff, mem_filter, s, Nat.mem_properDivisors]
      decide
    have total : ∑ d ∈ A, d = 54 := by decide
    exact ⟨total ▸ sum_le_sum_of_subset (f := fun d : ℕ => d) sub, by omega⟩
  have h27 := step 27 (i := 23) (b := 54) (by decide) (by decide) (by decide) init
  have h39 := step 39 (i := 27) (b := 77) (by decide) (by decide) (by decide) h27
  have h63 := step 63 (i := 39) (b := 104) (by decide) (by decide) (by decide) h39
  have h69 := step 69 (i := 63) (b := 143) (by decide) (by decide) (by decide) h63
  have h91 := step 91 (i := 69) (b := 206) (by decide) (by decide) (by decide) h69
  have h117 := step 117 (i := 91) (b := 275) (by decide) (by decide) (by decide) h91
  have h161 := step 161 (i := 117) (b := 366) (by decide) (by decide) (by decide) h117
  have h189 := step 189 (i := 161) (b := 483) (by decide) (by decide) (by decide) h161
  have h207 := step 207 (i := 189) (b := 644) (by decide) (by decide) (by decide) h189
  have h273 := step 273 (i := 207) (b := 833) (by decide) (by decide) (by decide) h207
  have h299 := step 299 (i := 273) (b := 1040) (by decide) (by decide) (by decide) h273
  have h351 := step 351 (i := 299) (b := 1313) (by decide) (by decide) (by decide) h299
  have h483 := step 483 (i := 351) (b := 1612) (by decide) (by decide) (by decide) h351
  have h621 := step 621 (i := 483) (b := 1963) (by decide) (by decide) (by decide) h483
  have h819 := step 819 (i := 621) (b := 2446) (by decide) (by decide) (by decide) h621
  have h897 := step 897 (i := 819) (b := 3067) (by decide) (by decide) (by decide) h819
  have h1449 := step 1449 (i := 897) (b := 3886) (by decide) (by decide) (by decide) h897
  have h2093 := step 2093 (i := 1449) (b := 4783) (by decide) (by decide) (by decide) h1449
  have h2457 := step 2457 (i := 2093) (b := 6232) (by decide) (by decide) (by decide) h2093
  have h2691 := step 2691 (i := 2457) (b := 8325) (by decide) (by decide) (by decide) h2457
  have h4347 := step 4347 (i := 2691) (b := 10782) (by decide) (by decide) (by decide) h2691
  have h6279 := step 6279 (i := 4347) (b := 13473) (by decide) (by decide) (by decide) h4347
  have h18837 := step 18837 (i := 6279) (b := 17820) (by decide) (by decide) (by decide) h6279
  omega

/-- When the threshold is too high for the old divisors, scale those
below the threshold divided by p, rounding the new threshold up. -/
lemma raise_mass {m p : ℕ} (hp : 0 < p) (hm : 3 ∣ m) (size : 72*p ≤ m)
    (mass : ∀ a : ℕ, 24 ≤ a → 3*a ≤ m →
      a+37 ≤ ∑ d ∈ m.properDivisors.filter (· < a), d)
    (a : ℕ) (lo : 24 ≤ a) (hi : 3*a ≤ m*p) :
    a+37 ≤ ∑ d ∈ (m*p).properDivisors.filter (· < a), d := by
  by_cases ha : 3*a ≤ m
  · refine (mass a lo ha).trans (sum_le_sum_of_subset ?_)
    intro d h
    obtain ⟨hd, lt⟩ := mem_filter.mp h
    obtain ⟨dvd, sm⟩ := Nat.mem_properDivisors.mp hd
    exact mem_filter.mpr ⟨Nat.mem_properDivisors.mpr
      ⟨dvd_mul_of_dvd_left dvd _, sm.trans_le (Nat.le_mul_of_pos_right _ hp)⟩, lt⟩
  let b := (a-1)/p + 1
  have left : (b-1)*p ≤ a-1 := by
    dsimp [b]
    exact Nat.div_mul_le_self _ _
  have right : a ≤ b*p := by
    have h := Nat.mod_lt (a-1) hp
    have eq := Nat.div_add_mod (a-1) p
    dsimp [b]
    rw [Nat.add_mul, one_mul, Nat.mul_comm _ p]
    omega
  have low : 24 ≤ b := by
    by_contra! h
    have := Nat.mul_le_mul_right p h.le
    omega
  have high : 3*b ≤ m := by
    obtain ⟨q, hq⟩ := hm
    have lim : a ≤ q*p := by rw [hq, mul_assoc] at hi; omega
    by_contra! h
    have := Nat.mul_le_mul_right p (show q ≤ b-1 by omega)
    omega
  let U := m.properDivisors.filter (· < b)
  have sub : U.image (· * p) ⊆ (m*p).properDivisors.filter (· < a) := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := mem_image.mp he
    obtain ⟨div, lt⟩ := mem_filter.mp hd
    obtain ⟨dvd, sm⟩ := Nat.mem_properDivisors.mp div
    refine mem_filter.mpr ⟨Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_right dvd p, Nat.mul_lt_mul_of_pos_right sm hp⟩, ?_⟩
    have := Nat.mul_le_mul_right p (show d ≤ b-1 by omega)
    omega
  have mul := Nat.mul_le_mul_right p (mass b low high)
  apply le_trans _ (sum_le_sum_of_subset (f := fun d : ℕ => d) sub)
  rw [sum_image (fun _ _ _ _ h => mul_right_cancel₀ hp.ne' h), ← sum_mul]
  refine le_trans ?_ mul
  rw [Nat.add_mul]
  omega

/-- The first seven divisors already cover 19 through 58. -/
lemma starting_interval (t : ℕ) (lo : 19 ≤ t) (hi : t ≤ 58) :
    ∃ T ⊆ ({1,3,7,9,13,21,23} : Finset ℕ), ∑ d ∈ T, d = t := by
  interval_cases t
  · exact ⟨{3,7,9}, by decide, by decide⟩
  · exact ⟨{1,3,7,9}, by decide, by decide⟩
  · exact ⟨{1,7,13}, by decide, by decide⟩
  · exact ⟨{9,13}, by decide, by decide⟩
  · exact ⟨{3,7,13}, by decide, by decide⟩
  · exact ⟨{1,3,7,13}, by decide, by decide⟩
  · exact ⟨{3,9,13}, by decide, by decide⟩
  · exact ⟨{1,3,9,13}, by decide, by decide⟩
  · exact ⟨{1,3,23}, by decide, by decide⟩
  · exact ⟨{7,21}, by decide, by decide⟩
  · exact ⟨{7,9,13}, by decide, by decide⟩
  · exact ⟨{1,7,9,13}, by decide, by decide⟩
  · exact ⟨{3,7,21}, by decide, by decide⟩
  · exact ⟨{3,7,9,13}, by decide, by decide⟩
  · exact ⟨{1,3,7,9,13}, by decide, by decide⟩
  · exact ⟨{1,3,9,21}, by decide, by decide⟩
  · exact ⟨{1,13,21}, by decide, by decide⟩
  · exact ⟨{1,3,9,23}, by decide, by decide⟩
  · exact ⟨{7,9,21}, by decide, by decide⟩
  · exact ⟨{1,7,9,21}, by decide, by decide⟩
  · exact ⟨{7,9,23}, by decide, by decide⟩
  · exact ⟨{3,7,9,21}, by decide, by decide⟩
  · exact ⟨{1,3,7,9,21}, by decide, by decide⟩
  · exact ⟨{1,7,13,21}, by decide, by decide⟩
  · exact ⟨{9,13,21}, by decide, by decide⟩
  · exact ⟨{3,7,13,21}, by decide, by decide⟩
  · exact ⟨{1,3,7,13,21}, by decide, by decide⟩
  · exact ⟨{3,9,13,21}, by decide, by decide⟩
  · exact ⟨{1,3,9,13,21}, by decide, by decide⟩
  · exact ⟨{3,9,13,23}, by decide, by decide⟩
  · exact ⟨{1,3,9,13,23}, by decide, by decide⟩
  · exact ⟨{7,9,13,21}, by decide, by decide⟩
  · exact ⟨{1,7,9,13,21}, by decide, by decide⟩
  · exact ⟨{7,9,13,23}, by decide, by decide⟩
  · exact ⟨{3,7,9,13,21}, by decide, by decide⟩
  · exact ⟨{1,3,7,9,13,21}, by decide, by decide⟩
  · exact ⟨{3,7,9,13,23}, by decide, by decide⟩
  · exact ⟨{1,3,7,9,13,23}, by decide, by decide⟩
  · exact ⟨{1,3,9,21,23}, by decide, by decide⟩
  · exact ⟨{1,13,21,23}, by decide, by decide⟩

/-- Remove the largest available divisor outside the seed. Translating
the old interval by that divisor leaves no gap, since the sum of the
smaller divisors exceeds the new divisor by at least 37. -/
lemma extend_interval (D : Finset ℕ)
    (base : ({1,3,7,9,13,21,23} : Finset ℕ) ⊆ D)
    (mass : ∀ a ∈ D, 24 ≤ a → a+37 ≤ ∑ d ∈ D.filter (· < a), d) :
    ∀ t : ℕ, 19 ≤ t → t+19 ≤ ∑ d ∈ D, d → ∃ T ⊆ D, ∑ d ∈ T, d = t := by
  let A : Finset ℕ := {1,3,7,9,13,21,23}
  change A ⊆ D at base
  have total : ∑ d ∈ A, d = 77 := by decide
  have out : ∀ d ∈ A, d < 24 := by decide
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    intro t lo hi
    by_cases h : (D \ A).Nonempty
    · let a := (D \ A).max' h
      obtain ⟨ha, haA⟩ : a ∈ D ∧ a ∉ A := mem_sdiff.mp (max'_mem (D \ A) h)
      have old : A ⊆ D.erase a := by
        intro d hd
        exact mem_erase.mpr ⟨fun eq => haA (eq ▸ hd), base hd⟩
      have lower (b : ℕ) (hb : b ≤ a) :
          D.filter (· < b) ⊆ D.erase a := by
        intro d hd
        obtain ⟨mem, lt⟩ := mem_filter.mp hd
        exact mem_erase.mpr ⟨(lt.trans_le hb).ne, mem⟩
      have prior (b : ℕ) (hb : b ∈ D.erase a) (large : 24 ≤ b) :
          b+37 ≤ ∑ d ∈ (D.erase a).filter (· < b), d := by
        have mem := (mem_erase.mp hb).2
        have nb : b ∉ A := fun w => (out b w).not_ge large
        have le : b ≤ a := le_max' _ _ (mem_sdiff.mpr ⟨mem, nb⟩)
        apply (mass b mem large).trans
        exact sum_le_sum_of_subset fun d hd =>
          mem_filter.mpr ⟨lower b le hd, (mem_filter.mp hd).2⟩
      have gap : a+37 ≤ ∑ d ∈ D.erase a, d := by
        by_cases big : 24 ≤ a
        · exact (mass a ha big).trans (sum_le_sum_of_subset (lower a le_rfl))
        · have := sum_le_sum_of_subset (f := fun d : ℕ => d) old
          omega
      have recov := ih (D.erase a) (erase_ssubset ha) prior old
      by_cases small : t + 19 ≤ ∑ d ∈ D.erase a, d
      · obtain ⟨T, sub, eq⟩ := recov t lo small
        exact ⟨T, sub.trans (erase_subset _ _), eq⟩
      · have all : (∑ d ∈ D.erase a, d) + a = ∑ d ∈ D, d := sum_erase_add _ _ ha
        obtain ⟨T, sub, eq⟩ := recov (t-a) (by omega) (by omega)
        refine ⟨insert a T, insert_subset_iff.mpr ⟨ha, sub.trans (erase_subset _ _)⟩, ?_⟩
        rw [sum_insert (show a ∉ T from fun ht => (mem_erase.mp (sub ht)).1 rfl), eq]
        omega
    · have eq : D = A :=
        Subset.antisymm (fun d hd => by
          by_contra ha
          exact h ⟨d, mem_sdiff.mpr ⟨hd, ha⟩⟩) base
      rw [eq] at hi ⊢
      exact starting_interval t lo (by omega)

lemma proper_third {n a : ℕ} (odd : Odd n) (ha : a ∈ n.properDivisors) : 3*a ≤ n := by
  obtain ⟨⟨m, hm⟩, lt⟩ := Nat.mem_properDivisors.mp ha
  have large : 3 ≤ m := by
    obtain ⟨k, hk⟩ := odd
    by_contra! bad
    interval_cases m <;> omega
  exact (Nat.mul_le_mul_right a large).trans (by rw [mul_comm, ← hm])

lemma central_of_mass {n : ℕ} (odd : Odd n) (base : 56511 ∣ n)
    (mass : ∀ a : ℕ, 24 ≤ a → 3*a ≤ n →
      a+37 ≤ ∑ d ∈ n.properDivisors.filter (· < a), d) :
    ∀ t : ℕ, 19 ≤ t → t+19 ≤ ∑ d ∈ n.properDivisors, d →
      ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = t := by
  apply extend_interval
  · have seed : ∀ d ∈ ({1,3,7,9,13,21,23} : Finset ℕ), d ∣ 56511 ∧ d < 56511 := by decide
    intro d hd
    obtain ⟨dvd, lt⟩ := seed d hd
    exact Nat.mem_properDivisors.mpr ⟨dvd.trans base, lt.trans_le (Nat.le_of_dvd odd.pos base)⟩
  · exact fun a ha lo => mass a lo (proper_third odd ha)

lemma raise_power {m p : ℕ} (e : ℕ) (hp : 0 < p) (size : 72*p ≤ m)
    (start : (56511 ∣ m ∧
      ∀ a : ℕ, 24 ≤ a → 3*a ≤ m →
        a+37 ≤ ∑ d ∈ (m).properDivisors.filter (· < a), d)) :
    (56511 ∣ m*p^e ∧
      ∀ a : ℕ, 24 ≤ a → 3*a ≤ m*p^e →
        a+37 ≤ ∑ d ∈ (m*p^e).properDivisors.filter (· < a), d) := by
  induction e with
  | zero => simpa using start
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    exact ⟨dvd_mul_of_dvd_left ih.1 _, raise_mass hp
      (dvd_trans (by decide : 3 ∣ 56511) ih.1)
      (size.trans (Nat.le_mul_of_pos_right _ (pow_pos hp e))) ih.2⟩

lemma prefix_mass {p i j k l : ℕ} (hp : p = 43 ∨ p = 47)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) :
    let m := 3^3*(7^i*(13^j*(23^k*p^l)))
    2429973 ≤ m ∧ (56511 ∣ m ∧
      ∀ a : ℕ, 24 ≤ a → 3*a ≤ m →
        a+37 ≤ ∑ d ∈ (m).properDivisors.filter (· < a), d) := by
  intro m
  have large : 43 ≤ p := by omega
  have low (q e : ℕ) (hq : 0 < q) (he : 0 < e) : q ≤ q^e := by
    simpa using Nat.pow_le_pow_right hq he
  have pos : 0 < p := by omega
  refine ⟨Nat.mul_le_mul_left (3^3) (Nat.mul_le_mul (low 7 i (by decide) hi)
    (Nat.mul_le_mul (low 13 j (by decide) hj)
      (Nat.mul_le_mul (low 23 k (by decide) hk) (large.trans (low p l pos hl))))), ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hm : m = 56511*7^i*13^j*23^k*p^l := by
    dsimp [m]
    ring
  rw [hm]
  have u := raise_power (m := 56511) (p := 7) i (by decide) (by decide) ⟨dvd_refl _, seed_mass⟩
  have m₁ := Nat.le_mul_of_pos_right 56511 (by positivity : 0 < (7:ℕ)^i)
  have v := raise_power (p := 13) j (by decide) (by omega) u
  have m₂ := m₁.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < (13:ℕ)^j))
  have w := raise_power (p := 23) k (by decide) (by omega) v
  have m₃ := m₂.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < (23:ℕ)^k))
  exact raise_power l pos (by omega) w

/-- The size ceiling keeps each new prime within the range of the preceding product. -/
lemma four_mass {m a b c d u v w z : ℕ}
    (lim0 : 2429973 ≤ m) (pass0 : (56511 ∣ m ∧
      ∀ a : ℕ, 24 ≤ a → 3*a ≤ m →
        a+37 ≤ ∑ d ∈ (m).properDivisors.filter (· < a), d))
    (a47 : 47 ≤ a) (ab : a+2 ≤ b) (bc : b+2 ≤ c) (cd : c+2 ≤ d)
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hz : 0 < z)
    (size : m*a^u*b^v*c^w*d^z < 10^21) :
    (56511 ∣ m*a^u*b^v*c^w*d^z ∧
      ∀ u₀ : ℕ, 24 ≤ u₀ → 3*u₀ ≤ m*a^u*b^v*c^w*d^z →
        u₀+37 ≤ ∑ d ∈ (m*a^u*b^v*c^w*d^z).properDivisors.filter (· < u₀), d) := by
  have pow0 : a ≤ a^u := by simpa using Nat.pow_le_pow_right (show 0 < a by omega) hu
  have pow1 : b ≤ b^v := by simpa using Nat.pow_le_pow_right (show 0 < b by omega) hv
  have pow2 : c ≤ c^w := by simpa using Nat.pow_le_pow_right (show 0 < c by omega) hw
  have pow3 : d ≤ d^z := by simpa using Nat.pow_le_pow_right (show 0 < d by omega) hz
  have size0 : 72*a ≤ m := by
    by_contra! bad
    have val : 5000 ≤ a := by omega
    have contrad :=
      (Nat.mul_le_mul
        (Nat.mul_le_mul
        (Nat.mul_le_mul
        (Nat.mul_le_mul
        lim0
        ((show 5000 ≤ a by omega).trans pow0))
        ((show 5000 ≤ b by omega).trans pow1))
        ((show 5000 ≤ c by omega).trans pow2))
        ((show 5000 ≤ d by omega).trans pow3)).trans_lt size
    exact (by decide : ¬ 2429973*5000*5000*5000*5000 < (10:ℕ)^21) contrad
  have pass1 := raise_power (p := a) u (by omega) size0 pass0
  have lim1 : 114208731 ≤ m*a^u :=
    Nat.mul_le_mul lim0 ((show 47 ≤ a by omega).trans pow0)
  have size1 : 72*b ≤ m*a^u := by
    by_contra! bad
    have val : 25000 ≤ b := by omega
    have contrad :=
      (Nat.mul_le_mul
        (Nat.mul_le_mul
        (Nat.mul_le_mul
        lim1
        ((show 25000 ≤ b by omega).trans pow1))
        ((show 25000 ≤ c by omega).trans pow2))
        ((show 25000 ≤ d by omega).trans pow3)).trans_lt size
    exact (by decide : ¬ 114208731*25000*25000*25000 < (10:ℕ)^21) contrad
  have pass2 := raise_power (p := b) v (by omega) size1 pass1
  have lim2 : 5596227819 ≤ m*a^u*b^v :=
    Nat.mul_le_mul lim1 ((show 49 ≤ b by omega).trans pow1)
  have size2 : 72*c ≤ m*a^u*b^v := by
    by_contra! bad
    have val : 500000 ≤ c := by omega
    have contrad :=
      (Nat.mul_le_mul
        (Nat.mul_le_mul
        lim2
        ((show 500000 ≤ c by omega).trans pow2))
        ((show 500000 ≤ d by omega).trans pow3)).trans_lt size
    exact (by decide : ¬ 5596227819*500000*500000 < (10:ℕ)^21) contrad
  have pass3 := raise_power (p := c) w (by omega) size2 pass2
  have lim3 : 285407618769 ≤ m*a^u*b^v*c^w :=
    Nat.mul_le_mul lim2 ((show 51 ≤ c by omega).trans pow2)
  have size3 : 72*d ≤ m*a^u*b^v*c^w := by
    by_contra! bad
    have val : 3800000000 ≤ d := by omega
    have contrad :=
      (Nat.mul_le_mul
        lim3
        ((show 3800000000 ≤ d by omega).trans pow3)).trans_lt size
    exact (by decide : ¬ 285407618769*3800000000 < (10:ℕ)^21) contrad
  have pass4 := raise_power (p := d) z (by omega) size3 pass3
  exact pass4

lemma tail_bound (p : ℕ) (ys : List (ℕ × ℕ)) (hp : 43 ≤ p)
    (fit : (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) (p+2))) (len : ys.length = 4) :
    let t := (ys.map fun x : ℕ × ℕ => x.1^x.2).prod
    Odd t ∧ 47*(53*(59*61)) ≤ t ∧
    ∀ m : ℕ, 2429973 ≤ m → (56511 ∣ m ∧
      ∀ a : ℕ, 24 ≤ a → 3*a ≤ m →
        a+37 ≤ ∑ d ∈ (m).properDivisors.filter (· < a), d) →
      m*t < 10^21 → (56511 ∣ m*t ∧
      ∀ a : ℕ, 24 ≤ a → 3*a ≤ m*t →
        a+37 ≤ ∑ d ∈ (m*t).properDivisors.filter (· < a), d) := by
  obtain _ | ⟨⟨a, i⟩, ys⟩ := ys
  · simp at len
  obtain _ | ⟨⟨b, j⟩, ys⟩ := ys
  · simp at len
  obtain _ | ⟨⟨c, k⟩, ys⟩ := ys
  · simp at len
  obtain _ | ⟨⟨d, l⟩, ys⟩ := ys
  · simp at len
  simp only [List.length_cons] at len
  have nil : ys = [] := List.length_eq_zero_iff.mp (by omega)
  subst ys
  simp only [List.foldr_cons, List.foldr_nil] at fit
  obtain ⟨ha, _, pa, oa, hi, hb, _, pb, ob, hj, hc, _, pc, oc, hk,
    hd, _, _, od, hl, _⟩ := fit
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  refine ⟨(oa.pow).mul ((ob.pow).mul ((oc.pow).mul (od.pow))), ?_⟩
  have ne (q x : ℕ) (h : q.Prime) (no : ¬ x.Prime) : q ≠ x := fun e => no (e ▸ h)
  have a47 : 47 ≤ a := by
    obtain ⟨v, hv⟩ := oa
    have := ne a 45 pa (by decide)
    omega
  have b53 : 53 ≤ b := by
    obtain ⟨v, hv⟩ := ob
    have := ne b 49 pb (by decide)
    have := ne b 51 pb (by decide)
    omega
  have c59 : 59 ≤ c := by
    obtain ⟨v, hv⟩ := oc
    have := ne c 55 pc (by decide)
    have := ne c 57 pc (by decide)
    omega
  have lift {u v w : ℕ} (le : u ≤ v) (hu : 0 < u) (hw : 0 < w) : u ≤ v^w :=
    le.trans (by simpa using Nat.pow_le_pow_right (hu.trans_le le) hw)
  constructor
  · exact Nat.mul_le_mul (lift a47 (by decide) hi) (Nat.mul_le_mul (lift b53 (by decide) hj)
      (Nat.mul_le_mul (lift c59 (by decide) hk) (lift (by omega) (by decide) hl)))
  · intro m hm pass size
    simp only [← mul_assoc] at size ⊢
    exact four_mass hm pass a47 hb hc hd hi hj hk hl size

lemma prefix_size {p i j k l t : ℕ} (hp : p = 43 ∨ p = 47)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (lo : 47*(53*(59*61)) ≤ t)
    (hn : 3^3*(7^i*(13^j*(23^k*(p^l*t)))) < 10^21) :
    19 ≤ 3^3*(7^i*(13^j*(23^k*(p^l*t)))) ∧ j ≤ 7 := by
  have prod (a : ℕ) (le : a ≤ j) :
      3^3*(7*(13^a*(23*(43*(47*(53*(59*61))))))) ≤ 3^3*(7^i*(13^j*(23^k*(p^l*t)))) := by
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul ?_ (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) le) (Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ lo))))
    · simpa using Nat.pow_le_pow_right (by decide : 0 < 7) hi
    · simpa using Nat.pow_le_pow_right (by decide : 0 < 23) hk
    · exact (show 43 ≤ p by omega).trans
        (by simpa using Nat.pow_le_pow_right (show 0 < p by omega) hl)
  refine ⟨le_trans (by decide : 19 ≤ (3:ℕ)^3*(7*(13^1*(23*(43*(47*(53*(59*61)))))))) (prod 1 hj), ?_⟩
  by_contra! bad
  have absurd := (prod 8 bad).trans_lt hn
  exact (by decide : ¬ 3^3*(7*(13^8*(23*(43*(47*(53*(59*61))))))) < (10:ℕ)^21) absurd

set_option maxHeartbeats 1200000 in

lemma branch
    (p : ℕ) (hp : p = 43 ∨ p = 47) (xs ys : List (ℕ × ℕ))
    (fit : List.Forall₂ (fun (s : ℕ × ℕ × Bool) x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,3,true),(7,1,false),(13,1,false),(23,1,false),(p,1,false)] xs ∧
      (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) (p+2)) ∧ ys.length = 4)
    (valid : (∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) :
    let n := ((xs ++ ys).map fun (r,e) => r^e).prod
    n < 10^21 → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False := by
  obtain ⟨fit, rest, len⟩ := fit
  obtain ⟨⟨a,r⟩, xs1, ha, fit1, rfl⟩ := List.forall₂_cons_left_iff.mp fit
  obtain ⟨⟨b,i⟩, xs2, hb, fit2, rfl⟩ := List.forall₂_cons_left_iff.mp fit1
  obtain ⟨⟨c,j⟩, xs3, hc, fit3, rfl⟩ := List.forall₂_cons_left_iff.mp fit2
  obtain ⟨⟨d,k⟩, xs4, hd, fit4, rfl⟩ := List.forall₂_cons_left_iff.mp fit3
  obtain ⟨⟨f,l⟩, xs5, hf, fit5, rfl⟩ := List.forall₂_cons_left_iff.mp fit4
  have nil : xs5 = [] := List.forall₂_nil_left_iff.mp fit5
  subst xs5
  have ha' : 3 = a := ha.2.1
  have hb' : 7 = b := hb.2.1
  have hc' : 13 = c := hc.2.1
  have hd' : 23 = d := hd.2.1
  have hf' : p = f := hf.2.1
  have hr : 3 = r := ha.2.2.2 rfl
  subst a b c d f r
  have hi : 0 < i := hb.2.2.1
  have hj : 0 < j := hc.2.2.1
  have hk : 0 < k := hd.2.2.1
  have hl : 0 < l := hf.2.2.1
  clear ha hb hc hd hf fit fit1 fit2 fit3 fit4 fit5
  intro n size weird _proper
  let fs := [(3,3),(7,i),(13,j),(23,k),(p,l)] ++ ys
  let S := (fs.map fun x => ∑ r ∈ range (x.2+1), x.1^r).prod
  let t := (ys.map fun x : ℕ × ℕ => x.1 ^ x.2).prod
  have eq : n = 3^3*(7^i*(13^j*(23^k*(p^l*t)))) := rfl
  have hs : S = ∑ x ∈ n.divisors, x := divisor_formula fs valid
  obtain ⟨odd, low, liftTail⟩ := tail_bound p ys (by omega) rest len
  have bounds := prefix_size hp hi hj hk hl low (eq ▸ size)
  have hn : 19 ≤ n := eq.symm ▸ bounds.1
  have hj7 := bounds.2
  have op : Odd p := by rcases hp with rfl | rfl <;> decide
  have on : Odd n := by
    rw [eq]
    exact ((by decide : Odd (3:ℕ)).pow).mul
      (((by decide : Odd (7:ℕ)).pow).mul (((by decide : Odd (13:ℕ)).pow).mul
        (((by decide : Odd (23:ℕ)).pow).mul ((op.pow).mul odd))))
  have four : 4 ∣ S := by
    dsimp only [S, fs, List.cons_append, List.nil_append, List.map_cons, List.prod_cons]
    exact dvd_mul_of_dvd_left (by decide : 4 ∣ ∑ r ∈ range (3+1), (3:ℕ)^r) _
  have three : 3 ∣ n := eq.symm ▸ dvd_mul_of_dvd_left (by decide : 3 ∣ (3:ℕ)^3) _
  have seven : 7 ∣ n := by
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ hi.ne') _) _
  have thirteen : 13 ∣ n := by
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (dvd_pow_self _ hj.ne') _) _) _
  have pass : (56511 ∣ n ∧
      ∀ a : ℕ, 24 ≤ a → 3*a ≤ n →
        a+37 ≤ ∑ d ∈ (n).properDivisors.filter (· < a), d) := by
    have first := prefix_mass hp hi hj hk hl
    have split : n = 3^3*(7^i*(13^j*(23^k*p^l)))*t := by rw [eq]; simp only [mul_assoc]
    rw [split] at size ⊢
    exact liftTail _ first.1 first.2 size
  have cover := central_of_mass on pass.1 pass.2
  obtain ⟨E, small, hE⟩ := excess_small hn on four hs weird three seven thirteen cover
  have even : ¬ Odd j := by
    intro ho
    have h7 : 7 ∣ S := by
      dsimp only [S, fs, List.cons_append, List.nil_append, List.map_cons, List.prod_cons]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (seven_odd_sum ho) _) _) _
    omega
  have parity : j % 2 = 0 := by
    by_contra h
    exact even ⟨j / 2, by omega⟩
  have possible : j = 2 ∨ j = 4 ∨ j = 6 := by omega
  have ranges : Covered p j 0 (10^21) := by
    obtain ⟨a,b,c,d,e,f⟩ := certified
    rcases hp with rfl | rfl <;> rcases possible with rfl | rfl | rfl
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e
    · exact f
  have product : S = sigP fs := by
    unfold S sigP
    apply congrArg List.prod
    apply List.map_congr_left
    intro x hx
    exact (geom_eq x.1 x.2 (valid.1 x hx).two_le).symm
  have num : n = 27*13^j*7^i*23^k*p^l*valP ys := by
    rw [eq]
    change 27*(7^i*(13^j*(23^k*(p^l*valP ys)))) = _
    ac_rfl
  have sig : S = 40*geom 13 j*geom 7 i*geom 23 k*geom p l*sigP ys := by
    rw [product]
    change 40*(geom 7 i*(geom 13 j*(geom 23 k*(geom p l*sigP ys)))) = _
    ac_rfl
  refine arithmetic hp hi hk hl rest len small ranges (num ▸ size) ?_
  rw [← sig, mul_assoc 2, ← num]
  exact hE

end OddBranch

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R3_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact ⟨OddBranch.branch 43 (.inl rfl), OddBranch.branch 47 (.inr rfl)⟩
