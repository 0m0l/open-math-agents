import OMAReductions.R_oeis_a065657_R1_H2_R1_H1_R1_H1_R1

/-!
A065657, six distinct prime factors including 5, 7 and 11.
https://oeis.org/A065657

We exclude this support altogether. Compare against 79648627647 for
eleven digits and 400546363773 times a suitable power of three thereafter.
Write the other primes as p < q < t. Cross multiplication bounds p, then
gives bounds on q and t by integer division. In the wider eleven-digit
window we also need the bound on the radical. The kernel checks the
remaining intervals with small-prime sieves.
-/

namespace Phi29

open OMA.S_oeis_a065657

/- Adapted from the comparison argument in
OMAReductions.R_oeis_a065657_R1_H2_R1_H1_R1_H1_R1, using separate
competitors for eleven digits and for twelve or more digits. -/
private theorem golden_bounds :
    (161803398874989 / 10^14 : ℝ) < Real.goldenRatio ∧
    Real.goldenRatio < 161803398874990 / 10^14 := by
  have hlo : (223606797749978 / 10^14 : ℝ) < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hhi : Real.sqrt 5 < (223606797749980 / 10^14 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold Real.goldenRatio
  constructor <;> linarith

set_option maxRecDepth 4096 in
private theorem totient_first : (79648627647 : ℕ).totient = 49225559040 := by
  rw [show (79648627647 : ℕ) = 3 * (17 * (71 * (1129 * 19483))) by decide,
      Nat.totient_mul (by decide : (3 : ℕ).Coprime (17 * (71 * (1129 * 19483)))),
      Nat.totient_mul (by decide : (17 : ℕ).Coprime (71 * (1129 * 19483))),
      Nat.totient_mul (by decide : (71 : ℕ).Coprime (1129 * 19483)),
      Nat.totient_mul (by decide : (1129 : ℕ).Coprime 19483),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 17),
      Nat.totient_prime (by norm_num : Nat.Prime 71),
      Nat.totient_prime (by norm_num : Nat.Prime 1129),
      Nat.totient_prime (by norm_num : Nat.Prime 19483)]

private theorem first_distance :
    OMA.S_oeis_a065657.dist 79648627647 = 79648627647 / 49225559040 - Real.goldenRatio := by
  unfold OMA.S_oeis_a065657.dist
  rw [totient_first]
  push_cast
  exact abs_of_nonneg (by linarith [golden_bounds.2])

set_option maxRecDepth 4096 in
private theorem totient_candidate (t : ℕ) : (400546363773 * 3 ^ t).totient = 247551266880 * 3 ^ t := by
  induction t with
  | zero =>
    change (400546363773 : ℕ).totient = 247551266880
    rw [show (400546363773 : ℕ) = 3 * (19 * (47 * (8677 * 17231))) by decide,
      Nat.totient_mul (by decide : (3 : ℕ).Coprime (19 * (47 * (8677 * 17231)))),
      Nat.totient_mul (by decide : (19 : ℕ).Coprime (47 * (8677 * 17231))),
      Nat.totient_mul (by decide : (47 : ℕ).Coprime (8677 * 17231)),
      Nat.totient_mul (by decide : (8677 : ℕ).Coprime 17231),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 19),
      Nat.totient_prime (by norm_num : Nat.Prime 47),
      Nat.totient_prime (by norm_num : Nat.Prime 8677),
      Nat.totient_prime (by norm_num : Nat.Prime 17231)]
  | succ t ih =>
    have hd : 3 ∣ 400546363773 * 3 ^ t := dvd_mul_of_dvd_left (by decide : (3 : ℕ) ∣ 400546363773) _
    calc
      (400546363773 * 3 ^ (t + 1)).totient = (3 * (400546363773 * 3 ^ t)).totient := by
        congr 1
        rw [pow_succ]
        ring
      _ = 3 * (400546363773 * 3 ^ t).totient := Nat.totient_mul_of_prime_of_dvd (by decide) hd
      _ = 247551266880 * 3 ^ (t + 1) := by
        rw [ih, pow_succ]
        ring

private theorem candidate_distance (t : ℕ) :
    OMA.S_oeis_a065657.dist (400546363773 * 3 ^ t) = 400546363773 / 247551266880 - Real.goldenRatio := by
  unfold OMA.S_oeis_a065657.dist
  rw [totient_candidate]
  push_cast
  have hr : ((400546363773 : ℝ) * 3 ^ t) / (247551266880 * 3 ^ t) = 400546363773 / 247551266880 := by
    field_simp [pow_ne_zero t (by norm_num : (3 : ℝ) ≠ 0)]
  have hpos : 0 ≤ (400546363773 / 247551266880 : ℝ) - Real.goldenRatio := by
    linarith [golden_bounds.2]
  rw [hr, abs_of_nonneg hpos]

private theorem digit_candidate {r : ℕ} (hr : 12 ≤ r) :
    ∃ t : ℕ, 10 ^ (r - 1) ≤ 400546363773 * 3 ^ t ∧ 400546363773 * 3 ^ t < 10 ^ r := by
  have hex : ∃ t : ℕ, 10 ^ (r - 1) ≤ 400546363773 * 3 ^ t := by
    have pow_bound (t : ℕ) : t ≤ 3 ^ t := by
      induction t with
      | zero => decide
      | succ t ih =>
        have hpos : 0 < (3 : ℕ) ^ t := by positivity
        rw [pow_succ]
        omega
    let t := 10 ^ (r - 1)
    exact ⟨t, (pow_bound t).trans (by omega : 3 ^ t ≤ 400546363773 * 3 ^ t)⟩
  let k := Nat.find hex
  refine ⟨k, Nat.find_spec hex, ?_⟩
  cases he : k with
  | zero =>
    have hcap : 1000000000000 ≤ (10 : ℕ) ^ r :=
      Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) hr
    simpa [he] using (show (400546363773 : ℕ) < 10 ^ r by omega)
  | succ j =>
    have hlt : j < Nat.find hex := by change j < k; omega
    have hj : 400546363773 * 3 ^ j < 10 ^ (r - 1) := Nat.lt_of_not_ge (Nat.find_min hex hlt)
    calc
      400546363773 * 3 ^ (j + 1) = 3 * (400546363773 * 3 ^ j) := by rw [pow_succ]; ring
      _ < 3 * 10 ^ (r - 1) := Nat.mul_lt_mul_of_pos_left hj (by decide)
      _ ≤ 10 * 10 ^ (r - 1) := Nat.mul_le_mul_right _ (by decide)
      _ = 10 ^ r := by
        calc
          10 * 10 ^ (r - 1) = 10 ^ (r - 1 + 1) := by rw [pow_succ, Nat.mul_comm]
          _ = 10 ^ r := congrArg (fun t : ℕ => 10 ^ t) (by omega)


theorem window {r n : ℕ} (hr : 11 ≤ r) (hn : n ∈ M r) :
    ((1618033988749 - (if r = 11 then 104 else 13) : ℕ) : ℚ)/10^12 ≤ (n : ℚ)/n.totient ∧
    (n : ℚ)/n.totient ≤ ((1618033988750 + (if r = 11 then 104 else 13) : ℕ) : ℚ)/10^12 := by
  have hR : ((1618033988749 - (if r = 11 then 104 else 13) : ℕ) : ℝ)/10^12 ≤ (n : ℝ)/n.totient ∧
      (n : ℝ)/n.totient ≤ ((1618033988750 + (if r = 11 then 104 else 13) : ℕ) : ℝ)/10^12 := by
    by_cases he : r = 11
    · subst r
      rw [if_pos rfl]
      have hdist := hn.2.2 79648627647 (by decide) (by decide)
      rw [first_distance] at hdist
      unfold OMA.S_oeis_a065657.dist at hdist
      have hb := abs_le.mp hdist
      norm_num
      constructor <;> linarith [hb.1, hb.2, golden_bounds.1]
    · rw [if_neg he]
      obtain ⟨t, hlow, hhigh⟩ := digit_candidate (r := r) (by omega)
      have hdist := hn.2.2 (400546363773 * 3 ^ t) hlow hhigh
      rw [candidate_distance] at hdist
      unfold OMA.S_oeis_a065657.dist at hdist
      have hb := abs_le.mp hdist
      norm_num
      constructor <;> linarith [hb.1, hb.2, golden_bounds.1]
  constructor
  · apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] using hR.1
  · apply (Rat.cast_le (K := ℝ)).mp
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] using hR.2

end Phi29

namespace Phi29

open Finset

-- Adapted from base_subset, base_prod, ratio_euler and radical_rest in
-- reductions/oeis-a065657.R1.H2.R1.H1.R1.H1.R1.lean.
theorem support {n : ℕ} (hn : 0 < n) (hc : n.primeFactors.card = 6)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h11 : 11 ∣ n) :
    ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ t.Prime ∧ p < q ∧ q < t ∧ 385*p*q*t ≤ n ∧
      (n : ℚ)/n.totient = (385 : ℚ)*p*q*t/(240*(p-1:ℕ)*(q-1:ℕ)*(t-1:ℕ)) := by
  let base : Finset ℕ := {5,7,11}
  have hb : base ⊆ n.primeFactors := by
    intro a ha
    simp only [base, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact (by decide : Nat.Prime 5).mem_primeFactors h5 hn.ne'
    · exact (by decide : Nat.Prime 7).mem_primeFactors h7 hn.ne'
    · exact (by decide : Nat.Prime 11).mem_primeFactors h11 hn.ne'
  let s := n.primeFactors \ base
  have hs : s.card = 3 := by
    dsimp only [s]
    rw [card_sdiff_of_subset hb, hc, show base.card = 3 by decide]
  let f := s.orderEmbOfFin hs
  have hprime (i : Fin 3) : (f i).Prime :=
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp (s.orderEmbOfFin_mem hs i)).1
  refine ⟨f 0, f 1, f 2, hprime 0, hprime 1, hprime 2, f.strictMono (by decide : (0 : Fin 3) < 1),
    f.strictMono (by decide : (1 : Fin 3) < 2), ?_, ?_⟩
  all_goals
    have hp (g : ℕ → ℕ) :
        (∏ a ∈ n.primeFactors, g a) = g 5*g 7*g 11*g (f 0)*g (f 1)*g (f 2) := by
      have hrest : (∏ a ∈ s, g a) = ∏ i : Fin 3, g (f i) := by
        have he : univ.image f = s := s.image_orderEmbOfFin_univ hs
        rw [← he, prod_image f.injective.injOn]
      have hbase : (∏ a ∈ base, g a) = g 5 * (g 7 * g 11) := by
        unfold base
        rw [prod_insert (by decide : (5 : ℕ) ∉ ({7,11} : Finset ℕ)),
          prod_pair (by decide : (7 : ℕ) ≠ 11)]
      rw [← prod_sdiff hb, hbase, hrest, Fin.prod_univ_three]
      ring
    have hnum : (∏ a ∈ n.primeFactors, a) = 385 * f 0 * f 1 * f 2 := hp (fun a => a)
  · rw [← hnum]
    exact Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  · have hden : (∏ a ∈ n.primeFactors, (a-1)) =
        240 * (f 0-1) * (f 1-1) * (f 2-1) := hp (fun a => a-1)
    have hpos : 0 < ∏ a ∈ n.primeFactors, (a-1) :=
      prod_pos fun a ha => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors ha).one_lt
    rw [hden] at hpos
    have he := Nat.totient_mul_prod_primeFactors n
    rw [hnum, hden] at he
    apply (div_eq_div_iff (by exact_mod_cast (Nat.totient_pos.mpr hn).ne')
      (by exact_mod_cast hpos.ne')).mpr
    exact_mod_cast he.symm.trans (mul_comm _ _)

end Phi29

namespace Phi29

private theorem upper_cross {A B q t : ℕ} (ha : 0 < A) (hq : 1 < q) (ht : 1 < t)
    (h : A*q*t ≤ B*(q-1)*(t-1)) :
    A ≤ B ∧ B ≤ (B-A)*q ∧ B*(q-1) ≤ (B*(q-1)-A*q)*t := by
  have hq' : A*q ≤ B*(q-1) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < t by omega)
    exact h.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have hb : A ≤ B := Nat.le_of_mul_le_mul_right
    (hq'.trans (Nat.mul_le_mul_left B (Nat.sub_le q 1))) (by omega)
  have hpos := Nat.mul_pos ha (show 0 < q by omega)
  have htpos := Nat.mul_pos hpos (show 0 < t by omega)
  rw [Nat.mul_sub, Nat.mul_one] at hq'
  rw [Nat.mul_sub (B*(q-1)), Nat.mul_one] at h
  refine ⟨hb, ?_, ?_⟩
  · rw [Nat.sub_mul]
    omega
  · rw [Nat.sub_mul]
    omega

private theorem lower_cross {A B q t : ℕ} (hq : 1 < q) (hqt : q < t)
    (h : B*(q-1)*(t-1) ≤ A*q*t) :
    B*q ≤ A*q + 2*B ∧ (B*(q-1)-A*q)*t ≤ B*(q-1) := by
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (show 0 < t by omega)
    have ht : B*(q-1) ≤ B*t := Nat.mul_le_mul_left B (by omega)
    have he : B*q*t = B*(q-1)*(t-1) + B*(q-1) + B*t := by
      conv => lhs; rw [show q = (q-1)+1 by omega]
      rw [show B*(q-1)*(t-1) + B*(q-1) = B*(q-1)*t by
        rw [← Nat.mul_succ, show (t-1).succ = t by omega]]
      ring
    rw [Nat.add_mul, Nat.mul_assoc 2]
    omega
  · rw [Nat.sub_mul]
    rw [Nat.mul_sub (B*(q-1)), Nat.mul_one] at h
    omega

theorem bounds {p q t d : ℕ} (hd : d = 104 ∨ d = 13)
    (hp : p.Prime) (hpq : p < q) (hqt : q < t)
    (hw : ((1618033988749-d : ℕ) : ℚ)/10^12 ≤
      (385 : ℚ)*p*q*t/(240*(p-1:ℕ)*(q-1:ℕ)*(t-1:ℕ)) ∧
      (385 : ℚ)*p*q*t/(240*(p-1:ℕ)*(q-1:ℕ)*(t-1:ℕ)) ≤
      ((1618033988750+d : ℕ) : ℚ)/10^12) :
    127 ≤ p ∧ p ≤ 352 ∧
    240*(p-1)*(1618033988750+d) ≤ (240*(p-1)*(1618033988750+d)-385*p*10^12)*q ∧
    (240*(p-1)*(1618033988749-d)-385*p*10^12)*q ≤ 2*(240*(p-1)*(1618033988749-d)) ∧
    240*(p-1)*(1618033988750+d)*(q-1) ≤ (240*(p-1)*(1618033988750+d)*(q-1)-385*p*10^12*q)*t ∧
    (240*(p-1)*(1618033988749-d)*(q-1)-385*p*10^12*q)*t ≤ 240*(p-1)*(1618033988749-d)*(q-1) := by
  have hp2 := hp.two_le
  have hq : 1 < q := by omega
  have ht : 1 < t := by omega
  have hden : (0:ℚ) < 240*(p-1:ℕ)*(q-1:ℕ)*(t-1:ℕ) := by
    have : 0 < p-1 := by omega
    have : 0 < q-1 := by omega
    have : 0 < t-1 := by omega
    positivity
  have lo : 240*(p-1)*(1618033988749-d)*(q-1)*(t-1) ≤ 385*p*10^12*q*t := by
    have hx := (div_le_div_iff₀ (by norm_num) hden).mp hw.1
    have hy : (↑(1618033988749-d : ℕ) : ℚ) * (240*(p-1:ℕ)*(q-1:ℕ)*(t-1:ℕ)) ≤
        385*p*q*t*10^12 := hx
    exact_mod_cast (show (240:ℚ)*(p-1:ℕ)*(1618033988749-d:ℕ)*(q-1:ℕ)*(t-1:ℕ) ≤
      385*p*10^12*q*t by linarith only [hy])
  have up : 385*p*10^12*q*t ≤ 240*(p-1)*(1618033988750+d)*(q-1)*(t-1) := by
    have hx := (div_le_div_iff₀ hden (by norm_num)).mp hw.2
    exact_mod_cast (show (385:ℚ)*p*10^12*q*t ≤
      240*(p-1:ℕ)*(1618033988750+d:ℕ)*(q-1:ℕ)*(t-1:ℕ) by linarith only [hx])
  obtain ⟨ha,h1,h3⟩ := upper_cross (by positivity) hq ht up
  obtain ⟨hb,h4⟩ := lower_cross hq hqt lo
  have h2 : (240*(p-1)*(1618033988749-d)-385*p*10^12)*q ≤ 2*(240*(p-1)*(1618033988749-d)) := by
    rw [Nat.sub_mul]; omega
  have hmin : 117 ≤ p := by rcases hd with rfl|rfl <;> norm_num at ha <;> omega
  have hmax := (Nat.mul_le_mul_left _ hpq.le).trans h2
  have hmax' : p ≤ 352 := by
    rw [Nat.sub_mul] at hmax
    have hx : 240*(p-1)*(1618033988749-d)*p ≤ 385*p*10^12*p + 2*(240*(p-1)*(1618033988749-d)) := by omega
    have hy : p-1+1 = p := by omega
    rcases hd with rfl|rfl <;> norm_num at hx <;> nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p)]
  refine ⟨?_, hmax', h1, h2, h3, h4⟩
  by_contra! he
  interval_cases p <;> revert hp <;> decide

end Phi29

namespace Phi29

private def band (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range (hi + 1 - lo)).all fun k => f (lo + k)

private def sift (a n : ℕ) := Nat.gcd n (Nat.factorial a) == 1

private def forbid (d p q t : ℕ) : Bool :=
  (d == 104 && decide (10^11 ≤ 385*p*q*t)) || (decide (193 < t) && !sift 193 t)

private def scan (n x y a b : ℕ) (f : ℕ → Bool) : Bool :=
  decide (0 < b) && band (max (n+1) ((x-1)/a+1)) (y/b) f

private def testQ (d p q : ℕ) : Bool :=
  let x := 240*(p-1)*(1618033988750+d)*(q-1)
  let y := 240*(p-1)*(1618033988749-d)*(q-1)
  let z := 385*p*10^12*q
  !sift 60 q || scan q x y (x-z) (y-z) (forbid d p q)

private def testP (d p : ℕ) : Bool :=
  let x := 240*(p-1)*(1618033988750+d)
  let y := 240*(p-1)*(1618033988749-d)
  let z := 385*p*10^12
  !sift 60 p || scan p x (2*y) (x-z) (y-z) (testQ d p)

private theorem in_band {lo hi n : ℕ} {f : ℕ → Bool}
    (h : band lo hi f = true) (hlo : lo ≤ n) (hhi : n ≤ hi) : f n = true := by
  have h' : f (lo + (n-lo)) = true :=
    List.all_eq_true.mp h (n-lo) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le hlo] at h'

private theorem in_scan {n x y a b m : ℕ} {f : ℕ → Bool}
    (h : scan n x y a b f = true) (hm : n < m) (hx : 0 < x)
    (ha : x ≤ a*m) (hb : b*m ≤ y) : f m = true := by
  simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
  have hpos : 0 < a := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_mul] at ha
    omega
  rw [mul_comm a] at ha
  rw [mul_comm b] at hb
  apply in_band h.2 (max_le (by omega) ?_) ((Nat.le_div_iff_mul_le h.1).mpr hb)
  exact (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)

private theorem sift_prime {a p : ℕ} (hp : p.Prime) (ha : a < p) : sift a p = true := by
  unfold sift
  apply beq_iff_eq.mpr
  exact hp.coprime_iff_not_dvd.mpr (fun h => (not_le.mpr ha) (hp.dvd_factorial.mp h))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem checkedP {d p : ℕ} (hd : d = 104 ∨ d = 13)
    (hl : 127 ≤ p) (hu : p ≤ 352) : testP d p = true := by
  rcases hd with rfl | rfl
  · by_cases h127 : p ≤ 127
    · exact in_band (show band 127 127 (testP 104) = true by decide +kernel) (by omega) h127
    by_cases h131 : p ≤ 131
    · exact in_band (show band 128 131 (testP 104) = true by decide +kernel) (by omega) h131
    by_cases h140 : p ≤ 140
    · exact in_band (show band 132 140 (testP 104) = true by decide +kernel) (by omega) h140
    by_cases h153 : p ≤ 153
    · exact in_band (show band 141 153 (testP 104) = true by decide +kernel) (by omega) h153
    by_cases h180 : p ≤ 180
    · exact in_band (show band 154 180 (testP 104) = true by decide +kernel) (by omega) h180
    by_cases h215 : p ≤ 215
    · exact in_band (show band 181 215 (testP 104) = true by decide +kernel) (by omega) h215
    by_cases h267 : p ≤ 267
    · exact in_band (show band 216 267 (testP 104) = true by decide +kernel) (by omega) h267
    exact in_band (show band 268 352 (testP 104) = true by decide +kernel) (by omega) hu
  · by_cases h127 : p ≤ 127
    · exact in_band (show band 127 127 (testP 13) = true by decide +kernel) (by omega) h127
    by_cases h131 : p ≤ 131
    · exact in_band (show band 128 131 (testP 13) = true by decide +kernel) (by omega) h131
    by_cases h140 : p ≤ 140
    · exact in_band (show band 132 140 (testP 13) = true by decide +kernel) (by omega) h140
    by_cases h153 : p ≤ 153
    · exact in_band (show band 141 153 (testP 13) = true by decide +kernel) (by omega) h153
    by_cases h180 : p ≤ 180
    · exact in_band (show band 154 180 (testP 13) = true by decide +kernel) (by omega) h180
    by_cases h215 : p ≤ 215
    · exact in_band (show band 181 215 (testP 13) = true by decide +kernel) (by omega) h215
    by_cases h267 : p ≤ 267
    · exact in_band (show band 216 267 (testP 13) = true by decide +kernel) (by omega) h267
    exact in_band (show band 268 352 (testP 13) = true by decide +kernel) (by omega) hu

theorem cert {p q t d : ℕ} (hd : d = 104 ∨ d = 13) (hp : p.Prime) (hq : q.Prime)
    (ht : t.Prime) (hl : 127 ≤ p) (hu : p ≤ 352) (hpq : p < q) (hqt : q < t)
    (hn : d = 104 → 385*p*q*t < 10^11)
    (h1 : 240*(p-1)*(1618033988750+d) ≤ (240*(p-1)*(1618033988750+d)-385*p*10^12)*q)
    (h2 : (240*(p-1)*(1618033988749-d)-385*p*10^12)*q ≤ 2*(240*(p-1)*(1618033988749-d)))
    (h3 : 240*(p-1)*(1618033988750+d)*(q-1) ≤
      (240*(p-1)*(1618033988750+d)*(q-1)-385*p*10^12*q)*t)
    (h4 : (240*(p-1)*(1618033988749-d)*(q-1)-385*p*10^12*q)*t ≤
      240*(p-1)*(1618033988749-d)*(q-1)) : False := by
  have hm := checkedP hd hl hu
  simp only [testP, sift_prime hp (show 60 < p by omega), Bool.not_true, Bool.false_or] at hm
  have hpos : 0 < p-1 := by omega
  have hpos' : 0 < q-1 := by omega
  have hq' := in_scan hm hpq (by positivity) h1 h2
  simp only [testQ, sift_prime hq (show 60 < q by omega), Bool.not_true, Bool.false_or] at hq'
  have ht' := in_scan hq' hqt (by positivity) h3 h4
  simp only [forbid, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ht'
  rcases ht' with ⟨he,hu'⟩ | ⟨hg,hs⟩
  · exact (not_le.mpr (hn he)) hu'
  · rw [sift_prime ht hg] at hs
    contradiction

end Phi29


theorem OMA.solution : OMA.R_oeis_a065657_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro r hr n hn _ hc h5 h7 h11 _
  have hn0 : 0 < n := lt_of_lt_of_le (pow_pos (by decide : 0 < (10 : ℕ)) _) hn.1
  obtain ⟨p,q,t,hp,hq,ht,hpq,hqt,hrad,heq⟩ := Phi29.support hn0 hc h5 h7 h11
  have hw := Phi29.window hr hn
  rw [heq] at hw
  let d : ℕ := if r = 11 then 104 else 13
  have hd : d = 104 ∨ d = 13 := by unfold d; split <;> simp
  obtain ⟨hl,hu,h1,h2,h3,h4⟩ := Phi29.bounds hd hp hpq hqt hw
  have hsize : d = 104 → 385*p*q*t < 10^11 := by
    intro he
    have hr' : r = 11 := by
      by_contra h
      simp [d, h] at he
    rw [← hr']
    exact lt_of_le_of_lt hrad hn.2.1
  exact (Phi29.cert hd hp hq ht hl hu hpq hqt hsize h1 h2 h3 h4).elim
