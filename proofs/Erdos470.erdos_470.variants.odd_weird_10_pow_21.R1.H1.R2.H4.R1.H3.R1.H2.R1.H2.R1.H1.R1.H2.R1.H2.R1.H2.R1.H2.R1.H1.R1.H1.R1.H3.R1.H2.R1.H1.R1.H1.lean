import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Credit: @kimihiro64
-- Slot unpacking follows @bdolan02 in PR 231544.
-- Use the supplied cutoff at 49 when the exponent of 41 is one.
-- Otherwise the square factor or a small first prime creates enough
-- pressure from deficiency of proper divisors to exceed the size bound.
-- Four-variable inequality adapted from my proof in PR 268663.

namespace SixAfter41

lemma sigma_prime {p : ℕ} (hp : p.Prime) : (∑ d ∈ p.divisors, d) = p + 1 := by
  have h : (∑ d ∈ (p ^ 1).divisors, d) = ∑ i ∈ Finset.range (1 + 1), p ^ i :=
    Nat.sum_divisors_prime_pow hp
  simpa [Finset.sum_range_succ, Nat.add_comm] using h


lemma small_sum {m : ℕ} (hd : m.Deficient) :
    (∑ i ∈ m.divisors, i) < 2 * m := by
  have h : (∑ i ∈ m.properDivisors, i) < m := hd
  have hm : m ≠ 0 := by omega
  rw [← Nat.insert_self_properDivisors hm, Finset.sum_insert Nat.self_notMem_properDivisors]
  omega

lemma base_coprime {p : ℕ} (hp : p.Prime) (hl : 43 ≤ p) :
    p.Coprime 3493815 := by
  rw [show 3493815 = 3 * 5 * 13 * 19 * 23 * 41 by decide]
  have h : ∀ k : ℕ, 0 < k → k ≤ 41 → p.Coprime k := by
    intro k hk le
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk (by omega))
  have c0 : p.Coprime (3) := by
    exact h 3 (by decide) (by decide)
  have c1 : p.Coprime (5) := by
    exact h 5 (by decide) (by decide)
  have c2 : p.Coprime (13) := by
    exact h 13 (by decide) (by decide)
  have c3 : p.Coprime (19) := by
    exact h 19 (by decide) (by decide)
  have c4 : p.Coprime (23) := by
    exact h 23 (by decide) (by decide)
  have c5 : p.Coprime (41) := by
    exact h 41 (by decide) (by decide)
  exact (((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5)

set_option maxHeartbeats 1500000 in
lemma sigma_base : (∑ d ∈ Nat.divisors 3493815, d) = 6773760 := by
  rw [show 3493815 = 3 * 5 * 13 * 19 * 23 * 41 by decide,
    (show Nat.Coprime (3 * 5 * 13 * 19 * 23) (41) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13 * 19) (23) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5 * 13) (19) by decide).sum_divisors_mul,
    (show Nat.Coprime (3 * 5) (13) by decide).sum_divisors_mul,
    (show Nat.Coprime (3) (5) by decide).sum_divisors_mul,
    sigma_prime (show Nat.Prime 3 by norm_num),
    sigma_prime (show Nat.Prime 5 by norm_num),
    sigma_prime (show Nat.Prime 13 by norm_num),
    sigma_prime (show Nat.Prime 19 by norm_num),
    sigma_prime (show Nat.Prime 23 by norm_num),
    sigma_prime (show Nat.Prime 41 by norm_num)]

lemma cop_square {p : ℕ} (hp : p.Prime) (lo : 43 ≤ p) : p.Coprime 143246415 := by
  rw [show 143246415 = 3493815 * 41 by decide]
  exact (base_coprime hp lo).mul_right
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))

lemma sigma_square : (∑ d ∈ Nat.divisors 143246415, d) = 277885440 := by
  have base : (∑ d ∈ Nat.divisors 85215, d) = 161280 := by
    rw [show 85215 = 3 * 5 * 13 * 19 * 23 by decide,
      (show Nat.Coprime (3 * 5 * 13 * 19) 23 by decide).sum_divisors_mul,
      (show Nat.Coprime (3 * 5 * 13) 19 by decide).sum_divisors_mul,
      (show Nat.Coprime (3 * 5) 13 by decide).sum_divisors_mul,
      (show Nat.Coprime 3 5 by decide).sum_divisors_mul,
      sigma_prime (show Nat.Prime 3 by norm_num),
      sigma_prime (show Nat.Prime 5 by norm_num),
      sigma_prime (show Nat.Prime 13 by norm_num),
      sigma_prime (show Nat.Prime 19 by norm_num),
      sigma_prime (show Nat.Prime 23 by norm_num)]
  have b : (∑ d ∈ ((41 : ℕ)^2).divisors, d) = 1723 := by
    rw [Nat.sum_divisors_prime_pow (show Nat.Prime 41 by norm_num)]
    norm_num [Finset.sum_range_succ]
  rw [show 143246415 = 85215 * 41^2 by decide,
    (show Nat.Coprime 85215 (41^2) by decide).sum_divisors_mul, base, b]

set_option maxHeartbeats 2000000 in
lemma four {m p q r s : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (key : m * (p*q*(r+s)+r*s*(p+q)) < 4 * (p*q*r*s)) :
    m^4 ≤ p*q*r*s ∧ 4 * m^2 < (p+q)*(r+s) := by
  have square (x y : ℕ) : 4*x*y ≤ (x+y)*(x+y) := by
    have h : 4*(x : ℤ)*y ≤ (x+(y : ℤ))*(x+y) := by
      nlinarith only [sq_nonneg ((x : ℤ) - y)]
    exact_mod_cast h
  have step : m^2 * ((p+q)*(r+s)) < 4 * (p*q*r*s) := by
    refine Nat.lt_of_mul_lt_mul_left
      (show 4*(p*q*r*s)*(m^2*((p+q)*(r+s))) < 4*(p*q*r*s)*(4*(p*q*r*s)) from ?_)
    have a1 := Nat.mul_le_mul_left (m^2) (square (p*q*(r+s)) (r*s*(p+q)))
    have a2 := Nat.mul_le_mul_right (m * (p*q*(r+s)+r*s*(p+q))) key.le
    have pp := hp.pos
    have qq := hq.pos
    have rr := hr.pos
    have xx := hs.pos
    have a3 := Nat.mul_lt_mul_of_pos_left key (show 0 < 4 * (p*q*r*s) by positivity)
    linarith only [a1, a2, a3]
  have long : 4 * m^2 < (p+q)*(r+s) := by
    by_contra! bad
    have z := Nat.mul_le_mul (square p q) (square r s)
    linarith only [step, z, Nat.mul_le_mul_left ((p+q)*(r+s)) bad]
  have h := Nat.mul_le_mul_left (m^2) long.le
  exact ⟨by linarith only [h, step], long⟩

lemma expand4 (p q r s : ℕ) :
    p*q*r*s + (p*q*(r+s)+r*s*(p+q)) ≤ (p+1)*(q+1)*(r+1)*(s+1) := by
  linarith only [Nat.zero_le p, Nat.zero_le q, Nat.zero_le r, Nat.zero_le s,
    Nat.zero_le (p*q), Nat.zero_le (p*r), Nat.zero_le (q*r), Nat.zero_le (p*s),
    Nat.zero_le (q*s), Nat.zero_le (r*s)]

set_option maxHeartbeats 1500000 in
lemma five {B S : ℕ} {p q r s t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (lo : 43 ≤ p) (gq : p + 2 ≤ q) (gr : q + 2 ≤ r) (gs : r + 2 ≤ s)
    (gt : s + 2 ≤ t)
    (cop : ∀ {z : ℕ}, z.Prime → 43 ≤ z → z.Coprime B)
    (sigma : (∑ d ∈ Nat.divisors B, d) = S)
    (hd : Nat.Deficient (B*p*q*r*s*t)) :
    S*(p+1)*(q+1)*(r+1)*(s+1)*(t+1) < 2 * (B*p*q*r*s*t) := by
  have small := small_sum hd
  have cp : Nat.Coprime (B) p :=
    (cop hp (by omega)).symm
  have cq : Nat.Coprime (B * p) q :=
    ((cop hq (by omega)).mul_right
      ((Nat.coprime_primes hq hp).mpr (by omega))).symm
  have cr : Nat.Coprime (B * p * q) r :=
    (((cop hr (by omega)).mul_right
      ((Nat.coprime_primes hr hp).mpr (by omega))).mul_right
      ((Nat.coprime_primes hr hq).mpr (by omega))).symm
  have cs : Nat.Coprime (B * p * q * r) s :=
    ((((cop hs (by omega)).mul_right
      ((Nat.coprime_primes hs hp).mpr (by omega))).mul_right
      ((Nat.coprime_primes hs hq).mpr (by omega))).mul_right
      ((Nat.coprime_primes hs hr).mpr (by omega))).symm
  have ct : Nat.Coprime (B*p*q*r*s) t :=
    (((((cop ht (by omega)).mul_right ((Nat.coprime_primes ht hp).mpr (by omega))).mul_right
      ((Nat.coprime_primes ht hq).mpr (by omega))).mul_right
      ((Nat.coprime_primes ht hr).mpr (by omega))).mul_right
      ((Nat.coprime_primes ht hs).mpr (by omega))).symm
  rw [ct.sum_divisors_mul, cs.sum_divisors_mul, cr.sum_divisors_mul, cq.sum_divisors_mul,
    cp.sum_divisors_mul, sigma, sigma_prime hp, sigma_prime hq, sigma_prime hr,
    sigma_prime hs, sigma_prime ht] at small
  exact small

set_option maxHeartbeats 3000000 in
lemma small_first {p q r s t u : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (lo : 43 ≤ p) (gq : p + 2 ≤ q) (gr : q + 2 ≤ r) (gs : r + 2 ≤ s)
    (gt : s + 2 ≤ t) (gu : t + 2 ≤ u)
    (low : p < 49) (hd : Nat.Deficient (3493815*p*q*r*s*t)) :
    10^21 ≤ 3493815*p*q*r*s*t*u := by
  have small := five hp hq hr hs ht lo gq gr gs gt base_coprime sigma_base hd
  have k := Nat.mul_le_mul_left (6773760*(p+1)) (expand4 q r s t)
  have alt : p = 43 ∨ p = 47 := by
    interval_cases p <;> first | decide | norm_num at hp
  have key : 367*(q*r*(s+t)+s*t*(q+r)) < 4*(q*r*s*t) := by
    rcases alt with rfl | rfl <;>
      linarith only [small, k, Nat.zero_le (q*r*s*t)]
  obtain ⟨prod, long⟩ := four hq hr hs ht key
  have last : 367 ≤ u := by
    by_contra! bad
    have w := Nat.mul_le_mul (show q+r ≤ 2*367 by omega) (show s+t ≤ 2*367 by omega)
    linarith only [w, long]
  have result := Nat.mul_le_mul (Nat.mul_le_mul_left 3493815 lo) (Nat.mul_le_mul prod last)
  exact le_trans (by decide) (le_trans result (by apply le_of_eq; ring))

set_option maxHeartbeats 3000000 in
lemma square_case {p q r s t u : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime) (ht : t.Prime)
    (lo : 43 ≤ p) (gq : p + 2 ≤ q) (gr : q + 2 ≤ r) (gs : r + 2 ≤ s)
    (gt : s + 2 ≤ t) (gu : t + 2 ≤ u)
    (hd : Nat.Deficient (143246415*p*q*r*s*t)) :
    10^21 ≤ 143246415*p*q*r*s*t*u := by
  have small := five hp hq hr hs ht lo gq gr gs gt cop_square sigma_square hd
  have ex := Nat.mul_le_mul_right (t+1) (expand4 p q r s)
  have low : 160 ≤ t := by
    by_contra! bad
    have hp' := Nat.mul_le_mul_right (q*r*s*t) (show p ≤ 160 by omega)
    have hq' := Nat.mul_le_mul_right (p*r*s*t) (show q ≤ 160 by omega)
    have hr' := Nat.mul_le_mul_right (p*q*s*t) (show r ≤ 160 by omega)
    have hs' := Nat.mul_le_mul_right (p*q*r*t) (show s ≤ 160 by omega)
    have ht' := Nat.mul_le_mul_right (p*q*r*s) bad.le
    linarith only [small, ex, hp', hq', hr', hs', ht', Nat.zero_le (p*q*r*s*t),
      Nat.zero_le (p*q*(r+s)+r*s*(p+q))]
  have key : 129 * (p*q*(r+s)+r*s*(p+q)) < 4 * (p*q*r*s) := by
    have pt := ht.pos
    refine Nat.lt_of_mul_lt_mul_left
      (show t*(129 * (p*q*(r+s)+r*s*(p+q))) < t*(4 * (p*q*r*s)) from ?_)
    linarith only [small, ex, Nat.zero_le (p*q*r*s*t), Nat.zero_le (p*q*r*s),
      Nat.zero_le (p*q*(r+s)+r*s*(p+q))]
  have prod := (four hp hq hr hs key).1
  have result := Nat.mul_le_mul_left 143246415
    (Nat.mul_le_mul prod (Nat.mul_le_mul low (show 160 ≤ u by omega)))
  exact le_trans (by decide) (le_trans result (by apply le_of_eq; ring))

end SixAfter41

set_option maxHeartbeats 4500000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1
  intro fits closed _ same xs ys hfit hpair n hlt hw hproper
  obtain ⟨s0, htail, hlen⟩ := hfit
  rcases List.forall₂_cons_left_iff.mp s0 with ⟨⟨x0, e0⟩, xs0, h0, s1, rfl⟩
  have hx0 : x0 = 3 := h0.2.1.symm
  have he0 : 1 ≤ e0 := h0.2.2.1
  subst x0
  rcases List.forall₂_cons_left_iff.mp s1 with ⟨⟨x1, e1⟩, xs1, h1, s2, rfl⟩
  have hx1 : x1 = 5 := h1.2.1.symm
  have he1 : 1 ≤ e1 := h1.2.2.1
  subst x1
  rcases List.forall₂_cons_left_iff.mp s2 with ⟨⟨x2, e2⟩, xs2, h2, s3, rfl⟩
  have hx2 : x2 = 13 := h2.2.1.symm
  have he2 : 1 ≤ e2 := h2.2.2.1
  subst x2
  rcases List.forall₂_cons_left_iff.mp s3 with ⟨⟨x3, e3⟩, xs3, h3, s4, rfl⟩
  have hx3 : x3 = 19 := h3.2.1.symm
  have he3 : 1 ≤ e3 := h3.2.2.1
  subst x3
  rcases List.forall₂_cons_left_iff.mp s4 with ⟨⟨x4, e4⟩, xs4, h4, s5, rfl⟩
  have hx4 : x4 = 23 := h4.2.1.symm
  have he4 : 1 ≤ e4 := h4.2.2.1
  subst x4
  rcases List.forall₂_cons_left_iff.mp s5 with ⟨⟨x5, e5⟩, xs5, h5, s6, rfl⟩
  have hx5 : x5 = 41 := h5.2.1.symm
  have he5 : 1 ≤ e5 := h5.2.2.1
  subst x5
  rcases List.forall₂_nil_left_iff.mp s6 with rfl
  rcases ys with _ | ⟨⟨p,a⟩, _ | ⟨⟨q,b⟩, _ | ⟨⟨r,c⟩, _ | ⟨⟨s,d⟩, _ | ⟨⟨t,e⟩, _ | ⟨⟨u,f⟩, _ | _⟩⟩⟩⟩⟩⟩ <;> try simp at hlen
  simp only [List.foldr] at htail
  have lo : 43 ≤ p := htail.1
  by_cases hcase : 49 ≤ p ∧ e5 = 1
  · refine same [(3,e0),(5,e1),(13,e2),(19,e3),(23,e4),(41,e5)]
      [(p,a),(q,b),(r,c),(s,d),(t,e),(u,f)] ⟨?_, ?_, rfl⟩ hpair hlt hw hproper
    · exact .cons h0 (.cons h1 (.cons h2 (.cons h3 (.cons h4
        (.cons ⟨h5.1, rfl, he5, fun _ => hcase.2.symm⟩ .nil)))))
    · exact ⟨hcase.1, htail.2⟩
  obtain ⟨_, _, hp, _, ha, gq, _, hq, _, hb, gr, _, hr, _, hc,
    gs, _, hs, _, hd, gt, _, ht, _, he, gu, _, hu, _, hf, _⟩ := htail
  have hn : n = 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 41^e5 * p^a * q^b * r^c * s^d * t^e * u^f := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  rw [hn] at hlt hproper
  have dp : p ∣ p^a := by simpa using (pow_dvd_pow p ha)
  have posp := hp.pos
  have dq : q ∣ q^b := by simpa using (pow_dvd_pow q hb)
  have posq := hq.pos
  have dr : r ∣ r^c := by simpa using (pow_dvd_pow r hc)
  have posr := hr.pos
  have ds : s ∣ s^d := by simpa using (pow_dvd_pow s hd)
  have poss := hs.pos
  have dt : t ∣ t^e := by simpa using (pow_dvd_pow t he)
  have post := ht.pos
  have du : u ∣ u^f := by simpa using (pow_dvd_pow u hf)
  have posu := hu.pos
  have derive (B : ℕ) (hB : 0 < B)
      (div : B ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 41^e5) :
      Nat.Deficient (B*p*q*r*s*t) ∧ B*p*q*r*s*t*u < 10^21 := by
    have dv : B*p*q*r*s*t*u ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 * 41^e5 * p^a * q^b * r^c * s^d * t^e * u^f :=
      (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul div dp) dq) dr) ds) dt) du)
    have le := Nat.le_of_dvd (by positivity) dv
    refine ⟨hproper _ (Nat.mem_properDivisors.mpr
      ⟨dvd_trans (dvd_mul_right _ _) dv, lt_of_lt_of_le ?_ le⟩), lt_of_le_of_lt le hlt⟩
    simpa using Nat.mul_lt_mul_of_pos_left (show 1 < u by omega)
      (show 0 < B*p*q*r*s*t by positivity)
  have v : 3 * 5 * 13 * 19 * 23 ∣ 3^e0 * 5^e1 * 13^e2 * 19^e3 * 23^e4 :=
    (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (pow_dvd_pow 3 he0) (pow_dvd_pow 5 he1)) (pow_dvd_pow 13 he2)) (pow_dvd_pow 19 he3)) (pow_dvd_pow 23 he4))
  by_cases low : p < 49
  · obtain ⟨defic, upper⟩ := derive 3493815 (by decide)
      (Nat.mul_dvd_mul v (pow_dvd_pow 41 he5))
    exact (not_le_of_gt upper) (SixAfter41.small_first hp hq hr hs ht lo gq gr gs gt gu low defic)
  have h2 : 2 ≤ e5 := by omega
  obtain ⟨defic, upper⟩ := derive 143246415 (by decide)
    (Nat.mul_dvd_mul v (pow_dvd_pow 41 h2))
  exact (not_le_of_gt upper) (SixAfter41.square_case hp hq hr hs ht lo gq gr gs gt gu defic)
