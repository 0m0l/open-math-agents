import OMAReductions.R_oeis_a065657_R1_H2_R1_H1_R1_H2_R1

/-!
A065657, six distinct prime factors including 5 and 7 but excluding 11.
https://oeis.org/A065657

Assume 3 does not divide the minimizer. Its four other prime factors
are then at least 13. Four comparison supports give rational windows
for the totient ratio, using the digit bound in the first three windows.
For the last window, multiplication by powers of three supplies
arbitrarily large competitors without changing their ratio.

At each stage with k primes left, the next prime m satisfies
x ≤ (x-z)m and (y-z)m ≤ ky. The gap estimate follows by induction
on the ordered factors. The kernel checks the resulting finite ranges.
This extends the three-variable interval method in PR #298374.
-/

namespace Phi30

open OMA.S_oeis_a065657

/- Adapted from the comparison argument in
OMAReductions.R_oeis_a065657_R1_H2_R1_H1_R1_H1_R1, using separate
competitors for four digit ranges. -/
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
private theorem totient_79648627647 : (79648627647 : ℕ).totient = 49225559040 := by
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

set_option maxRecDepth 4096 in
private theorem totient_98845053 : (98845053 : ℕ).totient = 61089600 := by
  rw [show (98845053 : ℕ) = 3 * (23 * (53 * (151 * 179))) by decide,
      Nat.totient_mul (by decide : (3 : ℕ).Coprime (23 * (53 * (151 * 179)))),
      Nat.totient_mul (by decide : (23 : ℕ).Coprime (53 * (151 * 179))),
      Nat.totient_mul (by decide : (53 : ℕ).Coprime (151 * 179)),
      Nat.totient_mul (by decide : (151 : ℕ).Coprime 179),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 23),
      Nat.totient_prime (by norm_num : Nat.Prime 53),
      Nat.totient_prime (by norm_num : Nat.Prime 151),
      Nat.totient_prime (by norm_num : Nat.Prime 179)]

set_option maxRecDepth 4096 in
private theorem totient_7508684661 : (7508684661 : ℕ).totient = 4640622336 := by
  rw [show (7508684661 : ℕ) = 3 * (17 * (107 * (179 * 7687))) by decide,
      Nat.totient_mul (by decide : (3 : ℕ).Coprime (17 * (107 * (179 * 7687)))),
      Nat.totient_mul (by decide : (17 : ℕ).Coprime (107 * (179 * 7687))),
      Nat.totient_mul (by decide : (107 : ℕ).Coprime (179 * 7687)),
      Nat.totient_mul (by decide : (179 : ℕ).Coprime 7687),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 17),
      Nat.totient_prime (by norm_num : Nat.Prime 107),
      Nat.totient_prime (by norm_num : Nat.Prime 179),
      Nat.totient_prime (by norm_num : Nat.Prime 7687)]

set_option maxRecDepth 4096 in
private theorem totient_6311577443001 : (6311577443001 : ℕ).totient = 3900769382400 := by
  rw [show (6311577443001 : ℕ) = 3 * (17 * (67 * (12953 * 142601))) by decide,
      Nat.totient_mul (by decide : (3 : ℕ).Coprime (17 * (67 * (12953 * 142601)))),
      Nat.totient_mul (by decide : (17 : ℕ).Coprime (67 * (12953 * 142601))),
      Nat.totient_mul (by decide : (67 : ℕ).Coprime (12953 * 142601)),
      Nat.totient_mul (by decide : (12953 : ℕ).Coprime 142601),
      Nat.totient_prime (by norm_num : Nat.Prime 3),
      Nat.totient_prime (by norm_num : Nat.Prime 17),
      Nat.totient_prime (by norm_num : Nat.Prime 67),
      Nat.totient_prime (by norm_num : Nat.Prime 12953),
      Nat.totient_prime (by norm_num : Nat.Prime 142601)]


private theorem digit_candidate {x r : ℕ} (hx : 0 < x) (hcap : x < 10^r) (hr : 0 < r) :
    ∃ t : ℕ, 10 ^ (r - 1) ≤ x * 3 ^ t ∧ x * 3 ^ t < 10 ^ r := by
  have hex : ∃ t : ℕ, 10 ^ (r - 1) ≤ x * 3 ^ t := by
    have pow_bound (t : ℕ) : t ≤ 3 ^ t := by
      induction t with
      | zero => decide
      | succ t ih =>
        have hpos : 0 < (3 : ℕ) ^ t := by positivity
        rw [pow_succ]
        omega
    let t := 10 ^ (r - 1)
    exact ⟨t, (pow_bound t).trans (Nat.le_mul_of_pos_left _ hx)⟩
  let k := Nat.find hex
  refine ⟨k, Nat.find_spec hex, ?_⟩
  cases he : k with
  | zero =>
    simpa [he] using hcap
  | succ j =>
    have hlt : j < Nat.find hex := by change j < k; omega
    have hj : x * 3 ^ j < 10 ^ (r - 1) := Nat.lt_of_not_ge (Nat.find_min hex hlt)
    calc
      x * 3 ^ (j + 1) = 3 * (x * 3 ^ j) := by rw [pow_succ]; ring
      _ < 3 * 10 ^ (r - 1) := Nat.mul_lt_mul_of_pos_left hj (by decide)
      _ ≤ 10 * 10 ^ (r - 1) := Nat.mul_le_mul_right _ (by decide)
      _ = 10 ^ r := by
        calc
          10 * 10 ^ (r - 1) = 10 ^ (r - 1 + 1) := by rw [pow_succ, Nat.mul_comm]
          _ = 10 ^ r := congrArg (fun t : ℕ => 10 ^ t) (by omega)



private theorem compare_ratio {r n : ℕ} (hr : 0 < r) (hn : n ∈ M r) (x y d : ℕ)
    (hx : 0 < x) (hcap : x < 10^r) (h3 : 3 ∣ x) (hy : x.totient = y)
    (hd : d ≤ 161803398874989)
    (hl : ((161803398874990 : ℝ) - d)/10^14 ≤ (x : ℝ)/y)
    (hu : (x : ℝ)/y ≤ ((161803398874989 : ℝ) + d)/10^14) :
    ((161803398874989 - d : ℕ) : ℚ)/10^14 ≤ (n : ℚ)/n.totient ∧
    (n : ℚ)/n.totient ≤ ((161803398874990 + d : ℕ) : ℚ)/10^14 := by
  obtain ⟨t, hlow, hhigh⟩ := digit_candidate hx hcap hr
  have ht (k : ℕ) : (x * 3^k).totient = y * 3^k := by
    induction k with
    | zero => simpa using hy
    | succ k ih =>
      have hdiv : 3 ∣ x * 3^k := dvd_mul_of_dvd_left h3 _
      rw [show x * 3^(k+1) = 3 * (x * 3^k) by rw [pow_succ]; ring,
        Nat.totient_mul_of_prime_of_dvd (by decide) hdiv, ih, pow_succ]
      ring
  have hdist := hn.2.2 (x * 3^t) hlow hhigh
  unfold OMA.S_oeis_a065657.dist at hdist
  rw [ht, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (by positivity)] at hdist
  obtain ⟨hlo, hhi⟩ := golden_bounds
  have hb : |(x : ℝ)/y - Real.goldenRatio| ≤ (d : ℝ)/10^14 := by
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨ha, hb'⟩ := abs_le.mp (hdist.trans hb)
  constructor
  · apply (Rat.cast_le (K := ℝ)).mp
    rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat,
      Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Nat.cast_sub hd, Nat.cast_ofNat]
    linarith
  · apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    linarith

theorem window {r n : ℕ} (hr : 8 ≤ r) (hn : n ∈ M r) :
    ∃ d N : ℕ, ((d = 6300000 ∧ N = 10^9) ∨ (d = 164000 ∧ N = 10^11) ∨
      (d = 10400 ∧ N = 10^12) ∨ (d = 75 ∧ N = 0)) ∧ (N = 0 ∨ n < N) ∧
      ((161803398874989 - d : ℕ) : ℚ)/10^14 ≤ (n : ℚ)/n.totient ∧
      (n : ℚ)/n.totient ≤ ((161803398874990 + d : ℕ) : ℚ)/10^14 := by
  have low (a : ℕ) (ha : a ≤ r) : 10^a ≤ (10 : ℕ)^r :=
    Nat.pow_le_pow_right (by decide) ha
  have high (b : ℕ) (hb : r ≤ b) : n < 10^b :=
    hn.2.1.trans_le (Nat.pow_le_pow_right (by decide) hb)
  by_cases h9 : r ≤ 9
  · refine ⟨6300000, 10^9, by decide, Or.inr (high 9 h9), ?_⟩
    exact compare_ratio (by omega) hn 98845053 61089600 6300000 (by decide)
      (lt_of_lt_of_le (by decide) (low 8 (by omega))) (by decide)
      totient_98845053 (by decide) (by norm_num) (by norm_num)
  by_cases h11 : r ≤ 11
  · refine ⟨164000, 10^11, by decide, Or.inr (high 11 h11), ?_⟩
    exact compare_ratio (by omega) hn 7508684661 4640622336 164000 (by decide)
      (lt_of_lt_of_le (by decide) (low 10 (by omega))) (by decide)
      totient_7508684661 (by decide) (by norm_num) (by norm_num)
  by_cases h12 : r ≤ 12
  · refine ⟨10400, 10^12, by decide, Or.inr (high 12 h12), ?_⟩
    exact compare_ratio (by omega) hn 79648627647 49225559040 10400 (by decide)
      (lt_of_lt_of_le (by decide) (low 12 (by omega))) (by decide)
      totient_79648627647 (by decide) (by norm_num) (by norm_num)
  refine ⟨75, 0, by decide, Or.inl rfl, ?_⟩
  exact compare_ratio (by omega) hn 6311577443001 3900769382400 75 (by decide)
    (lt_of_lt_of_le (by decide) (low 13 (by omega))) (by decide)
    totient_6311577443001 (by decide) (by norm_num) (by norm_num)

end Phi30

namespace Phi30

open Finset

-- Adapted from base_subset, base_prod, ratio_euler and radical_rest in
-- reductions/oeis-a065657.R1.H2.R1.H1.R1.H1.R1.lean.
theorem support {n : ℕ} (hn : 0 < n) (hc : n.primeFactors.card = 6)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h2 : ¬2 ∣ n) (h3 : ¬3 ∣ n) (h11 : ¬11 ∣ n) :
    ∃ p q s t : ℕ, p.Prime ∧ q.Prime ∧ s.Prime ∧ t.Prime ∧ 13 ≤ p ∧ p < q ∧ q < s ∧ s < t ∧ 35*p*q*s*t ≤ n ∧
      (n : ℚ)/n.totient = (35 : ℚ)*p*q*s*t/(24*(p-1:ℕ)*(q-1:ℕ)*(s-1:ℕ)*(t-1:ℕ)) := by
  let base : Finset ℕ := {5,7}
  have hb : base ⊆ n.primeFactors := by
    intro a ha
    simp only [base, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact (by decide : Nat.Prime 5).mem_primeFactors h5 hn.ne'
    · exact (by decide : Nat.Prime 7).mem_primeFactors h7 hn.ne'
  let s := n.primeFactors \ base
  have hs : s.card = 4 := by
    dsimp only [s]
    rw [card_sdiff_of_subset hb, hc, show base.card = 2 by decide]
  let f := s.orderEmbOfFin hs
  have hprime (i : Fin 4) : (f i).Prime :=
    Nat.prime_of_mem_primeFactors (mem_sdiff.mp (s.orderEmbOfFin_mem hs i)).1
  have hmin : 13 ≤ f 0 := by
    have he : ∀ a : Fin 13, a.val.Prime → a.val ∉ base →
        a.val = 2 ∨ a.val = 3 ∨ a.val = 11 := by decide
    have hm := mem_sdiff.mp (s.orderEmbOfFin_mem hs 0)
    have hd : f 0 ∣ n := Nat.dvd_of_mem_primeFactors hm.1
    by_contra! h
    rcases he ⟨f 0, h⟩ (hprime 0) hm.2 with h' | h' | h'
    · exact h2 (h' ▸ hd)
    · exact h3 (h' ▸ hd)
    · exact h11 (h' ▸ hd)
  refine ⟨f 0, f 1, f 2, f 3, hprime 0, hprime 1, hprime 2, hprime 3, hmin,
    f.strictMono (by decide : (0 : Fin 4) < 1),
    f.strictMono (by decide : (1 : Fin 4) < 2), f.strictMono (by decide : (2 : Fin 4) < 3), ?_, ?_⟩
  all_goals
    have hp (g : ℕ → ℕ) :
        (∏ a ∈ n.primeFactors, g a) = g 5*g 7*g (f 0)*g (f 1)*g (f 2)*g (f 3) := by
      have hrest : (∏ a ∈ s, g a) = ∏ i : Fin 4, g (f i) := by
        have he : univ.image f = s := s.image_orderEmbOfFin_univ hs
        rw [← he, prod_image f.injective.injOn]
      have hbase : (∏ a ∈ base, g a) = g 5 * g 7 := by
        unfold base
        rw [prod_pair (by decide : (5 : ℕ) ≠ 7)]
      rw [← prod_sdiff hb, hbase, hrest, Fin.prod_univ_four]
      ring
    have hnum : (∏ a ∈ n.primeFactors, a) = 35 * f 0 * f 1 * f 2 * f 3 := hp (fun a => a)
  · rw [← hnum]
    exact Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  · have hden : (∏ a ∈ n.primeFactors, (a-1)) =
        24 * (f 0-1) * (f 1-1) * (f 2-1) * (f 3-1) := hp (fun a => a-1)
    have hpos : 0 < ∏ a ∈ n.primeFactors, (a-1) :=
      prod_pos fun a ha => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors ha).one_lt
    rw [hden] at hpos
    have he := Nat.totient_mul_prod_primeFactors n
    rw [hnum, hden] at he
    apply (div_eq_div_iff (by exact_mod_cast (Nat.totient_pos.mpr hn).ne')
      (by exact_mod_cast hpos.ne')).mpr
    exact_mod_cast he.symm.trans (mul_comm _ _)

end Phi30

namespace Phi30

def Fits (x y z k m : ℕ) : Prop := x ≤ (x-z)*m ∧ (y-z)*m ≤ k*y

private def band (lo hi : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range (hi + 1 - lo)).all fun k => f (lo + k)

private def sift (a n : ℕ) := Nat.gcd n (Nat.factorial (min (n-1) a)) == 1

private def scan (n x y z k N w a : ℕ) (f : ℕ → Bool) : Bool :=
  let hi := k*y/(y-z)
  decide (0 < y-z) && band (max (n+1) ((x-1)/(x-z)+1))
    (if N = 0 then hi else min hi ((N-1)/w)) fun m => !sift a m || f m

private def testS (d N p q s : ℕ) : Bool :=
  scan s (24*(161803398874990+d)*(p-1)*(q-1)*(s-1))
    (24*(161803398874989-d)*(p-1)*(q-1)*(s-1)) (35*10^14*p*q*s)
    1 N (35*p*q*s) 79 (fun _ => false)

private def testQ (d N p q : ℕ) : Bool :=
  scan q (24*(161803398874990+d)*(p-1)*(q-1))
    (24*(161803398874989-d)*(p-1)*(q-1)) (35*10^14*p*q)
    2 0 1 79 (testS d N p q)

private def testP (d N p : ℕ) : Bool :=
  scan p (24*(161803398874990+d)*(p-1))
    (24*(161803398874989-d)*(p-1)) (35*10^14*p)
    3 0 1 41 (testQ d N p)

private def trial (d N : ℕ) : Bool :=
  scan 12 (24*(161803398874990+d)) (24*(161803398874989-d)) (35*10^14)
    4 0 1 11 (testP d N)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem case1 : trial 6300000 (10^9) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem case2 : trial 164000 (10^11) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem case3 : trial 10400 (10^12) = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem case4 : trial 75 0 = true := by decide +kernel

private theorem in_band {lo hi n : ℕ} {f : ℕ → Bool}
    (h : band lo hi f = true) (hlo : lo ≤ n) (hhi : n ≤ hi) : f n = true := by
  have h' : f (lo + (n-lo)) = true :=
    List.all_eq_true.mp h (n-lo) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le hlo] at h'

private theorem sift_prime {p : ℕ} (a : ℕ) (hp : p.Prime) : sift a p = true := by
  unfold sift
  apply beq_iff_eq.mpr
  have hpos := hp.pos
  exact hp.coprime_iff_not_dvd.mpr (fun h => by have := hp.dvd_factorial.mp h; omega)

private theorem in_scan {n x y z k N w a m : ℕ} {f : ℕ → Bool}
    (h : scan n x y z k N w a f = true) (hm : n < m) (hp : m.Prime)
    (hx : 0 < x) (hw : 0 < w) (hn : N = 0 ∨ w*m < N) (hf : Fits x y z k m) :
    f m = true := by
  simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ha,hb⟩ := hf
  have hpos : 0 < x-z := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, zero_mul] at ha
    omega
  rw [mul_comm (x-z)] at ha
  rw [mul_comm (y-z)] at hb
  have hlo : max (n+1) ((x-1)/(x-z)+1) ≤ m :=
    max_le (by omega) ((Nat.div_lt_iff_lt_mul hpos).mpr (by omega))
  have hhi : m ≤ k*y/(y-z) := (Nat.le_div_iff_mul_le h.1).mpr hb
  have hh : m ≤ (if N = 0 then k*y/(y-z) else min (k*y/(y-z)) ((N-1)/w)) := by
    split
    · exact hhi
    · refine le_min hhi ((Nat.le_div_iff_mul_le hw).mpr ?_)
      rw [mul_comm m]
      omega
  have hh' := in_band h.2 hlo hh
  simpa only [sift_prime a hp, Bool.not_true, Bool.false_or] using hh'

theorem cert {p q s t d N : ℕ}
    (hd : (d = 6300000 ∧ N = 10^9) ∨ (d = 164000 ∧ N = 10^11) ∨
      (d = 10400 ∧ N = 10^12) ∨ (d = 75 ∧ N = 0))
    (hp : p.Prime) (hq : q.Prime) (hs : s.Prime) (ht : t.Prime)
    (hl : 13 ≤ p) (hpq : p < q) (hqs : q < s) (hst : s < t)
    (hn : N = 0 ∨ 35*p*q*s*t < N)
    (h1 : Fits (24*(161803398874990+d)) (24*(161803398874989-d)) (35*10^14) 4 p)
    (h2 : Fits (24*(161803398874990+d)*(p-1)) (24*(161803398874989-d)*(p-1)) (35*10^14*p) 3 q)
    (h3 : Fits (24*(161803398874990+d)*(p-1)*(q-1))
      (24*(161803398874989-d)*(p-1)*(q-1)) (35*10^14*p*q) 2 s)
    (h4 : Fits (24*(161803398874990+d)*(p-1)*(q-1)*(s-1))
      (24*(161803398874989-d)*(p-1)*(q-1)*(s-1)) (35*10^14*p*q*s) 1 t) : False := by
  have hh : trial d N = true := by
    rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact case1
    · exact case2
    · exact case3
    · exact case4
  have hp1 : 0 < p-1 := by omega
  have hq1 : 0 < q-1 := by omega
  have hs1 : 0 < s-1 := by omega
  have hp' := in_scan hh hl hp (by positivity) (by decide) (.inl rfl) h1
  have hq' := in_scan hp' hpq hq (by positivity) (by decide) (.inl rfl) h2
  have hs' := in_scan hq' hqs hs (by positivity) (by decide) (.inl rfl) h3
  have ht' : false = true := in_scan hs' hst ht (by positivity) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hp.pos) hq.pos) hs.pos) hn h4
  exact Bool.false_ne_true ht'

end Phi30

namespace Phi30

private theorem gap_step {p q k A B : ℕ} (hp : 1 ≤ p) (hpq : p < q)
    (hg : q*A ≤ (q-1)*B + k*A) :
    p*(q*A) ≤ (p-1)*((q-1)*B) + (k+1)*(q*A) := by
  have hle := Nat.mul_le_mul_right (k*A) (show p-1 ≤ q by omega)
  calc
    _ = (p-1)*(q*A) + q*A := by rw [← Nat.succ_mul, show (p-1).succ = p by omega]
    _ ≤ (p-1)*((q-1)*B + k*A) + q*A := Nat.add_le_add_right (Nat.mul_le_mul_left _ hg) _
    _ = (p-1)*((q-1)*B) + (p-1)*(k*A) + q*A := by ring
    _ ≤ (p-1)*((q-1)*B) + q*(k*A) + q*A := by omega
    _ = _ := by ring

private theorem constrain {x y z m k A B : ℕ}
    (hz : 0 < z) (hm : 0 < m) (ha : 0 < A) (hba : B ≤ A)
    (hg : m*A ≤ (m-1)*B + k*A)
    (hl : y*((m-1)*B) ≤ z*(m*A)) (hu : z*(m*A) ≤ x*((m-1)*B)) :
    Fits x y z k m := by
  have h1 : z*m ≤ x*(m-1) := by
    apply Nat.le_of_mul_le_mul_right _ ha
    rw [Nat.mul_assoc, Nat.mul_assoc x]
    exact hu.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hba))
  have h2 : y*m ≤ z*m + k*y := by
    apply Nat.le_of_mul_le_mul_right _ ha
    calc
      _ = y*(m*A) := by ring
      _ ≤ y*((m-1)*B + k*A) := Nat.mul_le_mul_left _ hg
      _ = y*((m-1)*B) + y*(k*A) := by ring
      _ ≤ z*(m*A) + y*(k*A) := Nat.add_le_add_right hl _
      _ = _ := by ring
  have hpos := Nat.mul_pos hz hm
  rw [Nat.mul_sub, Nat.mul_one] at h1
  unfold Fits
  rw [Nat.sub_mul, Nat.sub_mul]
  omega

theorem ranges {p q s t d : ℕ} (hp : 13 ≤ p) (hpq : p < q) (hqs : q < s) (hst : s < t)
    (hw : ((161803398874989-d : ℕ) : ℚ)/10^14 ≤
      (35 : ℚ)*p*q*s*t/(24*(p-1:ℕ)*(q-1:ℕ)*(s-1:ℕ)*(t-1:ℕ)) ∧
      (35 : ℚ)*p*q*s*t/(24*(p-1:ℕ)*(q-1:ℕ)*(s-1:ℕ)*(t-1:ℕ)) ≤
      ((161803398874990+d : ℕ) : ℚ)/10^14) :
    let x := 24*(161803398874990+d)
    let y := 24*(161803398874989-d)
    let z := 35*10^14
    Fits x y z 4 p ∧ Fits (x*(p-1)) (y*(p-1)) (z*p) 3 q ∧
    Fits (x*(p-1)*(q-1)) (y*(p-1)*(q-1)) (z*p*q) 2 s ∧
    Fits (x*(p-1)*(q-1)*(s-1)) (y*(p-1)*(q-1)*(s-1)) (z*p*q*s) 1 t := by
  intro x y z
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hs0 : 0 < s := by omega
  have ht0 : 0 < t := by omega
  have hz : 0 < z := by decide
  have hden : (0:ℚ) < 24*(p-1:ℕ)*(q-1:ℕ)*(s-1:ℕ)*(t-1:ℕ) := by
    have : 0 < p-1 := by omega
    have : 0 < q-1 := by omega
    have : 0 < s-1 := by omega
    have : 0 < t-1 := by omega
    positivity
  have lo : y*((p-1)*((q-1)*((s-1)*((t-1)*1)))) ≤ z*(p*(q*(s*(t*1)))) := by
    have hx := (div_le_div_iff₀ (by norm_num) hden).mp hw.1
    unfold y z
    exact_mod_cast (show (24:ℚ)*(161803398874989-d:ℕ)*((p-1:ℕ)*((q-1:ℕ)*((s-1:ℕ)*((t-1:ℕ)*(1:ℚ))))) ≤
      35*10^14*(p*(q*(s*(t*(1:ℚ))))) by linarith only [hx])
  have up : z*(p*(q*(s*(t*1)))) ≤ x*((p-1)*((q-1)*((s-1)*((t-1)*1)))) := by
    have hx := (div_le_div_iff₀ hden (by norm_num)).mp hw.2
    unfold x z
    exact_mod_cast (show (35:ℚ)*10^14*(p*(q*(s*(t*(1:ℚ))))) ≤
      24*(161803398874990+d:ℕ)*((p-1:ℕ)*((q-1:ℕ)*((s-1:ℕ)*((t-1:ℕ)*(1:ℚ))))) by linarith only [hx])
  have gt : t*1 ≤ (t-1)*1 + 1*1 := by omega
  have gs := gap_step hs0 hst gt
  have gq := gap_step hq0 hqs gs
  have gp := gap_step hp0 hpq gq
  have lt : (t-1)*1 ≤ t*1 := by omega
  have ls := Nat.mul_le_mul (Nat.sub_le s 1) lt
  have lq := Nat.mul_le_mul (Nat.sub_le q 1) ls
  refine ⟨constrain hz hp0 (by positivity) lq gp lo up, ?_⟩
  rw [← Nat.mul_assoc, ← Nat.mul_assoc z] at lo
  rw [← Nat.mul_assoc, ← Nat.mul_assoc x] at up
  refine ⟨constrain (by positivity) hq0 (by positivity) ls gq lo up, ?_⟩
  rw [← Nat.mul_assoc, ← Nat.mul_assoc (z*p)] at lo
  rw [← Nat.mul_assoc, ← Nat.mul_assoc (x*(p-1))] at up
  refine ⟨constrain (by positivity) hs0 (by positivity) lt gs lo up, ?_⟩
  rw [← Nat.mul_assoc, ← Nat.mul_assoc (z*p*q)] at lo
  rw [← Nat.mul_assoc, ← Nat.mul_assoc (x*(p-1)*(q-1))] at up
  exact constrain (by positivity) ht0 (by decide) (le_refl 1) gt lo up

end Phi30

theorem OMA.solution : OMA.R_oeis_a065657_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro r hr n hn h2 hc h5 h7 h11 _
  by_contra h3
  have hn0 : 0 < n := lt_of_lt_of_le (pow_pos (by decide : 0 < (10 : ℕ)) _) hn.1
  obtain ⟨p,q,s,t,hp,hq,hs,ht,hl,hpq,hqs,hst,hrad,heq⟩ :=
    Phi30.support hn0 hc h5 h7 h2 h3 h11
  obtain ⟨d,N,hd,hN,hw⟩ := Phi30.window hr hn
  rw [heq] at hw
  obtain ⟨h1,h2',h3',h4⟩ := Phi30.ranges hl hpq hqs hst hw
  have hsize : N = 0 ∨ 35*p*q*s*t < N :=
    hN.imp_right (fun he => lt_of_le_of_lt hrad he)
  exact Phi30.cert hd hp hq hs ht hl hpq hqs hst hsize h1 h2' h3' h4
