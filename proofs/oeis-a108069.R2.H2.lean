import OMAReductions.R_oeis_a108069_R2

/- Proof of the single-right-block case. Licensed under Apache-2.0. -/

namespace H2Work

theorem small_exponent_bound (m k u : ℕ) (hk : 2 ≤ k) (hu : u ≤ m) :
    (m + k).descFactorial k + u ≤ (m + k + 1) ^ k := by
  have hp := Nat.descFactorial_le_pow (m + k) k
  have hb := pow_add_mul_le_add_pow (R := ℕ) (a := m + k) (b := 1)
    (by omega) (by omega) k
  have he : m + k ≤ (m + k) ^ (k - 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < m + k) (by omega : 1 ≤ k - 1)
  norm_num only [Nat.cast_id, mul_one] at hb
  nlinarith

theorem bernoulli_size_bound (m d k : ℕ) (hd : 0 < d) (hm : d < m)
    (hpow : (m + 1 - d) ^ d ≤ (m + k + 1) ^ (d - 1)) :
    m + k ≤ d * (d + k) := by
  let b : ℤ := m + k + 1
  let q : ℤ := d + k
  have hb : 0 ≤ b := by dsimp [b]; omega
  have hbern := pow_add_mul_le_add_pow (R := ℤ) (a := b) (b := -q)
    hb (by dsimp [b, q]; omega) d
  have hbase : b + -q = ((m + 1 - d : ℕ) : ℤ) := by
    dsimp [b, q]
    omega
  rw [hbase] at hbern
  have hpow' : (((m + 1 - d) : ℕ) : ℤ) ^ d ≤ b ^ (d - 1) := by
    dsimp [b]
    exact_mod_cast hpow
  have hbpos : 0 < b := by dsimp [b]; omega
  have hpower : 0 < b ^ (d - 1) := pow_pos hbpos _
  have hsplit : b ^ d = b * b ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega]
    rw [pow_succ, mul_comm]
  rw [hsplit] at hbern
  have hsmall : b ≤ (d : ℤ) * q + 1 := by nlinarith
  dsimp [b, q] at hsmall
  exact_mod_cast (show (m : ℤ) + k ≤ (d : ℤ) * (d + k) by omega)

theorem collision_size_bound (m d k u : ℕ)
    (hk : 2 ≤ k) (hu : 2 ≤ u) (hdm : d < m) (hku : k * u < d)
    (heq : m.descFactorial d =
      ((m + k).descFactorial k + u).descFactorial u) :
    m + k ≤ d * (d + k) := by
  have hum : u ≤ m := by nlinarith
  have hupper := small_exponent_bound m k u hk hum
  have hlower := Nat.pow_sub_le_descFactorial m d
  rw [heq] at hlower
  have h1 := hlower.trans (Nat.descFactorial_le_pow _ _)
  have h2 := Nat.pow_le_pow_left hupper u
  have h3 : ((m + k + 1) ^ k) ^ u ≤ (m + k + 1) ^ (d - 1) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact bernoulli_size_bound m d k (by nlinarith) hdm (h1.trans (h2.trans h3))

theorem exponential_domination (L : ℕ) (hL : 12 ≤ L) :
    16 * L ^ 2 + 32 * L + 20 < 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    rw [pow_succ 2 L]
    nlinarith

theorem collision_log_bound (m d k u : ℕ) (hk : 2 ≤ k) (hu : 2 ≤ u)
    (hdm : d < m) (hku : k * u < d) (hsize : m + k ≤ d * (d + k)) :
    Nat.log 2 ((m + k).descFactorial k + u) ≤
      k * (2 * Nat.log 2 d + 3) := by
  let L := Nat.log 2 d
  have hdpos : d ≠ 0 := by nlinarith
  have hklt : k < d := by nlinarith
  have hum : u ≤ m := by nlinarith
  have hdpow : d < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) d
  have hsq : (d + 1) ^ 2 ≤ (2 ^ (L + 1)) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hid : 2 ^ (2 * L + 3) = 2 * (2 ^ (L + 1)) ^ 2 := by
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  have hbpow : m + k + 1 < 2 ^ (2 * L + 3) := by
    rw [hid]
    nlinarith
  have htop := small_exponent_bound m k u hk hum
  have hstrict : ((m + k + 1) ^ k) < (2 ^ (2 * L + 3)) ^ k :=
    Nat.pow_lt_pow_left hbpow (by omega)
  have hlt : (m + k).descFactorial k + u < 2 ^ (k * (2 * L + 3)) := by
    simpa only [← pow_mul, Nat.mul_comm (2 * L + 3) k] using htop.trans_lt hstrict
  have hh := Nat.log_lt_of_lt_pow (by omega : (m + k).descFactorial k + u ≠ 0) hlt
  exact hh.le

theorem collision_log_sharp (m d k u : ℕ) (hk : 2 ≤ k) (hu : 2 ≤ u)
    (hdm : d < m) (hku : k * u < d) (hsize : m + k ≤ d * (d + k)) :
    Nat.log 2 ((m + k).descFactorial k + u) ≤
      k * (Nat.log2 (d * (d + k) + 1) + 1) := by
  have hum : u ≤ m := by nlinarith
  have hB : d * (d + k) + 1 < 2 ^ (Nat.log2 (d * (d + k) + 1) + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have hb := (Nat.add_le_add_right hsize 1).trans_lt hB
  have hp := (small_exponent_bound m k u hk hum).trans_lt
    (Nat.pow_lt_pow_left hb (by omega : k ≠ 0))
  rw [← pow_mul, Nat.mul_comm _ k] at hp
  exact (Nat.log_lt_of_lt_pow (by omega : (m + k).descFactorial k + u ≠ 0) hp).le

theorem length_tail_bound (d k u : ℕ) (hk : 2 ≤ k)
    (hku : k * u < d)
    (hklog : k / 2 ≤ Nat.log 2 d)
    (hval : d / 2 + d / 4 ≤ u + k * (2 * Nat.log 2 d + 3)) :
    d < 4096 := by
  let L := Nat.log 2 d
  have hkb : k ≤ 2 * L + 1 := by dsimp [L]; omega
  have hu : 2 * u < d := by nlinarith
  have hkbound : k * (2 * L + 3) ≤ (2 * L + 1) * (2 * L + 3) :=
    Nat.mul_le_mul_right _ hkb
  have hd2 : d < 2 * (d / 2 + 1) := Nat.lt_mul_div_succ d (by decide)
  have hd4 : d < 4 * (d / 4 + 1) := Nat.lt_mul_div_succ d (by decide)
  have hsize : d ≤ 16 * L ^ 2 + 32 * L + 20 := by
    change d / 2 + d / 4 ≤ u + k * (2 * L + 3) at hval
    nlinarith
  have hdpos : d ≠ 0 := by omega
  have hpow : 2 ^ L ≤ d := Nat.pow_log_le_self 2 hdpos
  have hL : L < 12 := by
    by_contra h
    have hh := exponential_domination L (by omega)
    omega
  have hdlt : d < 2 ^ 12 := Nat.lt_pow_of_log_lt (by decide) hL
  norm_num at hdlt
  exact hdlt

end H2Work

namespace LtsH2

theorem valuation_mono {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) :
    padicValNat 2 a ≤ padicValNat 2 b := by
  exact (padicValNat_dvd_iff_le hb).mp (pow_padicValNat_dvd.trans h)

theorem choose_valuation_le_log (c u : ℕ) :
    padicValNat 2 ((c + u).choose u) ≤ Nat.log 2 (c + u) := by
  rw [padicValNat_choose' (Nat.lt_succ_self (Nat.log 2 (c + u)))]
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem asc_valuation_le (c u : ℕ) :
    padicValNat 2 ((c + 1).ascFactorial u) ≤
      padicValNat 2 u.factorial + Nat.log 2 (c + u) := by
  rw [Nat.ascFactorial_eq_factorial_mul_choose,
    padicValNat.mul (Nat.factorial_ne_zero _) (Nat.choose_ne_zero (by omega))]
  exact Nat.add_le_add_left (choose_valuation_le_log c u) _

theorem main_valuation_bound {c d u : ℕ}
    (h : d.factorial ∣ (c + 1).ascFactorial u) :
    padicValNat 2 d.factorial ≤
      padicValNat 2 u.factorial + Nat.log 2 (c + u) := by
  exact (valuation_mono (Nat.ascFactorial_pos c u).ne' h).trans (asc_valuation_le c u)

theorem factorial_val_recur (n : ℕ) :
    padicValNat 2 n.factorial = padicValNat 2 (n / 2).factorial + n / 2 := by
  rw [← padicValNat_mul_div_factorial (p := 2) n, padicValNat_factorial_mul]

theorem factorial_val_lower (n : ℕ) :
    n / 2 + n / 4 ≤ padicValNat 2 n.factorial := by
  rw [factorial_val_recur n, factorial_val_recur (n / 2)]
  simp only [Nat.div_div_eq_div_mul]
  omega

theorem factorial_val_lower_half (n : ℕ) :
    n / 2 ≤ padicValNat 2 n.factorial := by
  exact (Nat.le_add_right _ _).trans (factorial_val_lower n)

theorem carry_free {c u v i : ℕ} (hc : 2 ^ v ∣ c) (hu : u < 2 ^ v) :
    u % 2 ^ i + c % 2 ^ i < 2 ^ i := by
  by_cases hiv : i ≤ v
  · have hi : 2 ^ i ∣ c := (pow_dvd_pow 2 hiv).trans hc
    rw [Nat.mod_eq_zero_of_dvd hi, Nat.add_zero]
    exact Nat.mod_lt _ (by positivity)
  · have hvi : v ≤ i := by omega
    have hdiv : 2 ^ v ∣ 2 ^ i := pow_dvd_pow 2 hvi
    have hrem : 2 ^ v ∣ c % 2 ^ i := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.mod_mod_of_dvd c hdiv, Nat.mod_eq_zero_of_dvd hc]
    obtain ⟨x, hx⟩ := hrem
    obtain ⟨y, hy⟩ := hdiv
    have hxy : x < y := (Nat.mul_lt_mul_left (by positivity : 0 < 2 ^ v)).mp (by
      rw [← hx, ← hy]
      exact Nat.mod_lt _ (by positivity))
    have hle : 2 ^ v * (x + 1) ≤ 2 ^ v * y := Nat.mul_le_mul_left _ (by omega)
    have humod : u % 2 ^ i ≤ u := Nat.mod_le _ _
    rw [hx, hy]
    rw [hy] at humod
    nlinarith

theorem choose_valuation_zero {c u v : ℕ} (hc : 2 ^ v ∣ c) (hu : u < 2 ^ v) :
    padicValNat 2 ((c + u).choose u) = 0 := by
  rw [padicValNat_choose' (Nat.lt_succ_self (Nat.log 2 (c + u)))]
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro i hi
  exact Nat.not_le_of_lt (carry_free hc hu)

theorem asc_valuation_eq_of_lt {c u v : ℕ} (hc : 2 ^ v ∣ c) (hu : u < 2 ^ v) :
    padicValNat 2 ((c + 1).ascFactorial u) = padicValNat 2 u.factorial := by
  rw [Nat.ascFactorial_eq_factorial_mul_choose,
    padicValNat.mul (Nat.factorial_ne_zero _) (Nat.choose_ne_zero (by omega)),
    choose_valuation_zero hc hu, Nat.add_zero]

theorem width_lower {c d k u : ℕ} (hk : 2 ≤ k) (hu : 0 < u) (hdu : k * u < d)
    (hkc : k.factorial ∣ c) (hd : d.factorial ∣ (c + 1).ascFactorial u) :
    2 ^ padicValNat 2 k.factorial ≤ u := by
  by_contra h
  have hu' : u < 2 ^ padicValNat 2 k.factorial := by omega
  have he := asc_valuation_eq_of_lt (pow_padicValNat_dvd.trans hkc) hu'
  have hval := valuation_mono (Nat.ascFactorial_pos c u).ne' hd
  rw [he] at hval
  have h2u : 2 * u ≤ d := by nlinarith
  have hfactor := Nat.factorial_dvd_factorial h2u
  have hmono := valuation_mono (Nat.factorial_ne_zero d) hfactor
  rw [padicValNat_factorial_mul] at hmono
  omega

end LtsH2

namespace LtsH2


def vFactAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else vFactAux fuel (n / 2) + n / 2

def vFact (n : ℕ) : ℕ := vFactAux (Nat.log2 n + 1) n

theorem vFactAux_eq (fuel n : ℕ) (hn : n < 2 ^ fuel) :
    vFactAux fuel n = padicValNat 2 n.factorial := by
  induction fuel generalizing n with
  | zero =>
    have h : n = 0 := by norm_num at hn; omega
    simp [h, vFactAux]
  | succ fuel ih =>
    rw [vFactAux]
    by_cases h : n = 0
    · simp [h]
    · rw [if_neg h, ih (n / 2) (by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
        simpa only [pow_succ] using hn), factorial_val_recur n]

theorem vFact_eq (n : ℕ) : vFact n = padicValNat 2 n.factorial :=
  vFactAux_eq (Nat.log2 n + 1) n (by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) n)


theorem vFact_mono {a b : ℕ} (h : a ≤ b) : vFact a ≤ vFact b := by
  rw [vFact_eq, vFact_eq]
  exact valuation_mono (Nat.factorial_ne_zero b) (Nat.factorial_dvd_factorial h)


theorem analytic_pre_bounds {d k u : ℕ} (hd' : d < 4096)
    (hk : 2 ≤ k) (hk' : k < 24) (hku : k * u < d)
    (hwidth : 2 ^ padicValNat 2 k.factorial ≤ u)
    (hval : padicValNat 2 d.factorial ≤ padicValNat 2 u.factorial +
      k * (Nat.log2 (d * (d + k) + 1) + 1)) : d < 704 ∧ k < 8 := by
  have hb : d * (d + k) + 1 < 2 ^ 25 := by
    have hh := Nat.mul_le_mul (show d ≤ 4095 by omega) (show d + k ≤ 4118 by omega)
    norm_num at hh ⊢
    omega
  have hl := Nat.log_lt_of_lt_pow (by omega : d * (d + k) + 1 ≠ 0) hb
  rw [← Nat.log2_eq_log_two] at hl
  have hle : Nat.log2 (d * (d + k) + 1) + 1 ≤ 25 := by omega
  have hv : d / 2 + d / 4 ≤ u + 25 * k := by
    have hh := (factorial_val_lower d).trans hval
    have huval := padicValNat_factorial_le 2 u
    have hm := Nat.mul_le_mul_left k hle
    nlinarith
  have hk12 : k < 12 := by
    by_contra h
    have hm := vFact_mono (show 12 ≤ k by omega)
    have he : vFact 12 = 10 := by decide
    rw [he, vFact_eq] at hm
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    norm_num at hp
    nlinarith
  have hk8 : k < 8 := by
    by_contra h
    have hm := vFact_mono (show 8 ≤ k by omega)
    have he : vFact 8 = 7 := by decide
    rw [he, vFact_eq] at hm
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    norm_num at hp
    have hu128 : 128 ≤ u := hp.trans hwidth
    have h8u : 8 * u < d := by nlinarith
    have hd1024 : 1024 < d := by nlinarith
    omega
  have hu2 : 2 * u < d := by nlinarith
  exact ⟨by omega, hk8⟩


def feasible (d k : ℕ) : Bool := decide
  (5 ≤ d ∧ 2 ≤ k ∧ k * 2 ^ vFact k < d ∧
    vFact d ≤ vFact ((d - 1) / k) + k * (Nat.log2 (d * (d + k) + 1) + 1))

def boundCertificate : Bool :=
  (List.range 704).all fun d => (List.range 8).all fun k =>
    !feasible d k || decide (d < 128 ∧ k < 8)

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 20000 in
theorem boundCertificate_correct : boundCertificate = true := by decide +kernel

theorem small_bounds {d k u : ℕ} (hd : 5 ≤ d) (hd' : d < 4096)
    (hk : 2 ≤ k) (hk' : k < 24) (hku : k * u < d)
    (hwidth : 2 ^ padicValNat 2 k.factorial ≤ u)
    (hval : padicValNat 2 d.factorial ≤ padicValNat 2 u.factorial +
      k * (Nat.log2 (d * (d + k) + 1) + 1)) : d < 128 ∧ k < 8 := by
  obtain ⟨hd704, hk8⟩ := analytic_pre_bounds hd' hk hk' hku hwidth hval
  have humax : u ≤ (d - 1) / k := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_comm]
    omega
  have hvmono := vFact_mono humax
  have hf : feasible d k = true := by
    simp only [feasible, decide_eq_true_eq, vFact_eq]
    rw [vFact_eq, vFact_eq] at hvmono
    refine ⟨hd, hk, ?_, ?_⟩
    · nlinarith
    · omega
  have h := boundCertificate_correct
  dsimp only [boundCertificate] at h
  have h1 := List.all_eq_true.mp h d (List.mem_range.mpr hd704)
  have h2 := List.all_eq_true.mp h1 k (List.mem_range.mpr hk8)
  simpa [hf] using h2


def cutTable : ℕ → List (ℕ × ℕ × ℕ)
  | 5 => [(2, 2, 8)]
  | 6 => [(2, 2, 7)]
  | 7 => [(2, 2, 7), (2, 3, 13), (3, 2, 13)]
  | 8 => [(2, 3, 10), (3, 2, 10)]
  | 9 => [(2, 3, 9), (2, 4, 18), (3, 2, 9)]
  | 10 => [(2, 4, 13), (3, 3, 22)]
  | 11 => [(2, 4, 12), (2, 5, 24), (3, 3, 16)]
  | 12 => [(2, 4, 12), (2, 5, 17), (3, 3, 14)]
  | 13 => [(2, 5, 15), (2, 6, 31), (3, 3, 13), (3, 4, 32)]
  | 14 => [(2, 5, 15), (2, 6, 22), (3, 4, 22)]
  | 15 => [(2, 5, 15), (2, 6, 19), (2, 7, 38), (3, 4, 19)]
  | 16 => [(2, 6, 17), (2, 7, 26), (3, 4, 18), (3, 5, 43)]
  | 17 => [(2, 6, 17), (2, 7, 22), (2, 8, 46), (3, 4, 17), (3, 5, 29)]
  | 18 => [(2, 7, 21), (2, 8, 31), (3, 5, 24)]
  | 19 => [(2, 7, 20), (2, 8, 26), (2, 9, 55), (3, 5, 22), (3, 6, 56)]
  | 20 => [(2, 7, 20), (2, 8, 24), (2, 9, 36), (3, 5, 21), (3, 6, 37)]
  | 21 => [(2, 8, 23), (2, 9, 30), (2, 10, 64), (3, 5, 21), (3, 6, 30)]
  | 22 => [(2, 8, 22), (2, 9, 27), (2, 10, 42), (3, 6, 27), (3, 7, 70)]
  | 23 => [(2, 9, 26), (2, 10, 34), (2, 11, 73), (3, 6, 26), (3, 7, 45)]
  | 24 => [(2, 9, 25), (2, 10, 31), (2, 11, 47), (3, 6, 25), (3, 7, 37)]
  | 25 => [(2, 9, 25), (2, 10, 29), (2, 11, 39), (2, 12, 83), (3, 6, 25), (3, 7, 33), (3, 8, 85)]
  | 26 => [(2, 10, 28), (2, 11, 34), (2, 12, 53), (3, 7, 31), (3, 8, 54)]
  | 27 => [(2, 10, 27), (2, 11, 32), (2, 12, 43), (2, 13, 94), (3, 7, 29), (3, 8, 44)]
  | 28 => [(2, 11, 31), (2, 12, 38), (2, 13, 60), (3, 7, 29), (3, 8, 38), (3, 9, 101)]
  | 29 => [(2, 11, 30), (2, 12, 35), (2, 13, 48), (2, 14, 105), (3, 7, 29), (3, 8, 36), (3, 9, 64)]
  | 30 => [(2, 11, 30), (2, 12, 34), (2, 13, 42), (2, 14, 66), (3, 8, 34), (3, 9, 51)]
  | 31 => [(2, 12, 33), (2, 13, 39), (2, 14, 53), (2, 15, 117), (3, 8, 33), (3, 9, 45), (3, 10, 119)]
  | 32 => [(2, 12, 32), (2, 13, 37), (2, 14, 46), (2, 15, 73), (3, 8, 33), (3, 9, 41), (3, 10, 74)]
  | 33 => [(2, 13, 36), (2, 14, 42), (2, 15, 58), (2, 16, 129), (3, 8, 33), (3, 9, 39), (3, 10, 59), (4, 8, 133)]
  | 34 => [(2, 13, 35), (2, 14, 40), (2, 15, 50), (2, 16, 80), (3, 9, 37), (3, 10, 51), (3, 11, 137), (4, 8, 83)]
  | 35 => [(2, 13, 35), (2, 14, 39), (2, 15, 46), (2, 16, 63), (2, 17, 141), (3, 9, 37), (3, 10, 46), (3, 11, 85), (4, 8, 65)]
  | 36 => [(2, 16, 55), (2, 17, 88), (3, 9, 36), (3, 10, 44), (3, 11, 67), (4, 8, 56)]
  | 37 => [(2, 16, 50), (2, 17, 69), (2, 18, 154), (3, 10, 42), (3, 11, 58), (3, 12, 157), (4, 8, 51), (4, 9, 160)]
  | 38 => [(2, 16, 47), (2, 17, 59), (2, 18, 95), (3, 10, 41), (3, 11, 52), (3, 12, 97), (4, 8, 47), (4, 9, 98)]
  | 39 => [(2, 16, 45), (2, 17, 54), (2, 18, 75), (2, 19, 168), (3, 10, 40), (3, 11, 49), (3, 12, 75), (4, 8, 45), (4, 9, 76)]
  | 40 => [(2, 18, 64), (2, 19, 103), (3, 10, 40), (3, 11, 47), (3, 12, 65), (3, 13, 178), (4, 8, 44), (4, 9, 65)]
  | 41 => [(2, 18, 58), (2, 19, 80), (2, 20, 182), (3, 11, 45), (3, 12, 58), (3, 13, 109), (4, 8, 43), (4, 9, 59), (4, 10, 188), (5, 8, 191)]
  | 42 => [(2, 20, 111), (3, 11, 44), (3, 12, 54), (3, 13, 84), (4, 8, 43), (4, 9, 55), (4, 10, 114), (5, 8, 116)]
  | 43 => [(2, 20, 86), (2, 21, 196), (3, 11, 44), (3, 12, 52), (3, 13, 72), (3, 14, 199), (4, 8, 43), (4, 9, 52), (4, 10, 88), (5, 8, 89)]
  | 44 => [(3, 11, 44), (3, 12, 50), (3, 13, 65), (3, 14, 121), (4, 9, 50), (4, 10, 75), (5, 8, 76)]
  | 45 => [(2, 20, 66), (2, 21, 93), (2, 22, 211), (3, 12, 49), (3, 13, 60), (3, 14, 94), (4, 9, 49), (4, 10, 67), (4, 11, 218), (5, 8, 68)]
  | 46 => [(2, 20, 61), (2, 21, 79), (2, 22, 128), (3, 12, 48), (3, 13, 57), (3, 14, 79), (3, 15, 222), (4, 9, 48), (4, 10, 62), (4, 11, 131), (5, 8, 63), (5, 9, 229)]
  | 47 => [(2, 20, 58), (2, 21, 71), (2, 22, 99), (2, 23, 227), (3, 12, 48), (3, 13, 54), (3, 14, 71), (3, 15, 134), (4, 9, 48), (4, 10, 59), (4, 11, 101), (5, 8, 59), (5, 9, 138)]
  | 48 => [(3, 12, 48), (3, 13, 53), (3, 14, 66), (3, 15, 103), (4, 9, 48), (4, 10, 56), (4, 11, 85), (5, 8, 57), (5, 9, 105)]
  | 49 => [(2, 24, 243), (3, 13, 52), (3, 14, 62), (3, 15, 87), (3, 16, 246), (4, 10, 55), (4, 11, 76), (4, 12, 249), (5, 8, 55), (5, 9, 89)]
  | 50 => [(3, 14, 59), (3, 15, 78), (3, 16, 148), (4, 10, 54), (4, 11, 70), (4, 12, 150), (5, 8, 54), (5, 9, 79)]
  | 51 => [(3, 14, 58), (3, 15, 72), (3, 16, 113), (4, 10, 53), (4, 11, 66), (4, 12, 114), (5, 8, 53), (5, 9, 73), (5, 10, 270)]
  | 52 => [(3, 16, 96), (3, 17, 271), (4, 10, 53), (4, 11, 63), (4, 12, 96), (5, 8, 53), (5, 9, 68), (5, 10, 161)]
  | 53 => [(3, 16, 85), (3, 17, 162), (4, 10, 53), (4, 11, 61), (4, 12, 86), (4, 13, 283), (5, 8, 53), (5, 9, 65), (5, 10, 123)]
  | 54 => [(3, 16, 78), (3, 17, 124), (4, 11, 59), (4, 12, 78), (4, 13, 169), (5, 9, 63), (5, 10, 103)]
  | 55 => [(3, 16, 73), (3, 17, 104), (3, 18, 297), (4, 11, 58), (4, 12, 73), (4, 13, 129), (5, 9, 61), (5, 10, 91)]
  | 56 => [(4, 11, 58), (4, 12, 70), (4, 13, 108), (5, 9, 60), (5, 10, 83), (5, 11, 313)]
  | 57 => [(4, 11, 58), (4, 12, 67), (4, 13, 95), (4, 14, 318), (5, 9, 59), (5, 10, 78), (5, 11, 186)]
  | 58 => [(4, 11, 58), (4, 12, 65), (4, 13, 87), (4, 14, 189), (5, 9, 59), (5, 10, 74), (5, 11, 141)]
  | 59 => [(4, 12, 64), (4, 13, 81), (4, 14, 143), (5, 9, 59), (5, 10, 71), (5, 11, 118)]
  | 60 => [(4, 12, 63), (4, 13, 77), (4, 14, 120), (5, 10, 69), (5, 11, 104)]
  | 61 => [(4, 12, 63), (4, 13, 74), (4, 14, 106), (4, 15, 356), (5, 10, 67), (5, 11, 94), (5, 12, 360)]
  | 62 => [(4, 12, 62), (4, 13, 72), (4, 14, 96), (4, 15, 210), (5, 10, 66), (5, 11, 88), (5, 12, 212)]
  | 63 => [(3, 20, 157), (4, 13, 70), (4, 14, 89), (4, 15, 159), (5, 10, 65), (5, 11, 83), (5, 12, 160)]
  | 64 => [(4, 14, 85), (4, 15, 132), (5, 10, 65), (5, 11, 80), (5, 12, 133)]
  | 65 => [(4, 14, 81), (4, 15, 116), (4, 16, 395), (5, 10, 65), (5, 11, 77), (5, 12, 117)]
  | 66 => [(4, 16, 232), (5, 11, 75), (5, 12, 106), (5, 13, 409)]
  | 67 => [(4, 16, 175), (5, 11, 73), (5, 12, 98), (5, 13, 240)]
  | 68 => [(4, 16, 145), (5, 11, 72), (5, 12, 93), (5, 13, 181)]
  | 69 => [(4, 16, 127), (4, 17, 435), (5, 11, 72), (5, 12, 88), (5, 13, 150)]
  | 70 => [(4, 16, 115), (4, 17, 255), (5, 11, 71), (5, 12, 85), (5, 13, 131)]
  | 71 => [(4, 16, 107), (4, 17, 192), (5, 11, 71), (5, 12, 83), (5, 13, 118), (5, 14, 461)]
  | 72 => [(5, 12, 81), (5, 13, 109), (5, 14, 270)]
  | 73 => [(5, 12, 79), (5, 13, 103), (5, 14, 202)]
  | 74 => [(5, 12, 78), (5, 13, 98), (5, 14, 167)]
  | 75 => [(5, 12, 78), (5, 13, 94), (5, 14, 145)]
  | 76 => [(5, 12, 77), (5, 13, 91), (5, 14, 131), (5, 15, 516)]
  | 77 => [(5, 12, 77), (5, 13, 89), (5, 14, 121), (5, 15, 300)]
  | 78 => [(5, 13, 87), (5, 14, 113), (5, 15, 224)]
  | 79 => [(5, 13, 86), (5, 14, 107), (5, 15, 185)]
  | 81 => [(5, 16, 573)]
  | 82 => [(5, 16, 333)]
  | 83 => [(5, 16, 247)]
  | 89 => [(5, 16, 128), (5, 17, 223)]
  | 91 => [(5, 18, 695)]
  | 97 => [(6, 16, 780)]
  | 98 => [(6, 16, 448)]
  | 99 => [(6, 16, 330)]
  | 100 => [(6, 16, 269)]
  | 101 => [(6, 16, 232)]
  | 102 => [(6, 16, 207)]
  | 103 => [(6, 16, 188), (6, 17, 862)]
  | 113 => [(7, 16, 1014)]
  | 114 => [(7, 16, 578)]
  | 115 => [(7, 16, 423)]
  | 116 => [(7, 16, 343)]
  | 117 => [(7, 16, 294)]
  | 118 => [(7, 16, 260)]
  | 119 => [(7, 16, 236)]
  | 125 => [(7, 16, 170), (7, 17, 285)]
  | 126 => [(7, 16, 165), (7, 17, 258)]
  | 127 => [(7, 16, 160), (7, 17, 238), (7, 18, 1235)]
  | _ => []

def cutoff (d k u : ℕ) : ℕ :=
  (((cutTable d).find? fun e => e.1 == k && e.2.1 == u).getD (0, 0, 0)).2.2


def crossingCheck (d k u : ℕ) : Bool :=
  let s := cutoff d k u
  decide ((((d + 1).ascFactorial k + 1).ascFactorial u ≤ d.descFactorial d) ∨
    (d ≤ s ∧ s.descFactorial d < ((s + 1).ascFactorial k + 1).ascFactorial u ∧
      ((s + 2).ascFactorial k + 1).ascFactorial u < (s + 1).descFactorial d))

def crossingCertificate : Bool :=
  (List.range 128).all fun d => (List.range 8).all fun k =>
    (List.range 64).all fun u =>
      if 5 ≤ d ∧ 2 ≤ k ∧ 2 ≤ u ∧ k * u < d ∧ 2 ^ vFact k ≤ u ∧
        vFact d ≤ vFact u + k * (Nat.log2 (d * (d + k) + 1) + 1)
      then crossingCheck d k u else true

set_option maxHeartbeats 200000000 in
set_option maxRecDepth 20000 in
theorem crossingCertificate_correct : crossingCertificate = true := by
  unfold crossingCertificate
  apply List.all_eq_true.mpr
  intro d hd
  have hd' : d < 128 := List.mem_range.mp hd
  interval_cases d <;> decide +kernel

theorem certified_crossing (d k u : ℕ) (hd : 5 ≤ d) (hd' : d < 128)
    (hk : 2 ≤ k) (hk' : k < 8) (hu : 2 ≤ u) (hu' : u < 64) (hku : k * u < d)
    (hwidth : 2 ^ padicValNat 2 k.factorial ≤ u)
    (hval : padicValNat 2 d.factorial ≤ padicValNat 2 u.factorial +
      k * (Nat.log2 (d * (d + k) + 1) + 1)) :
    ((d + 1).ascFactorial k + 1).ascFactorial u ≤ d.descFactorial d ∨
      ∃ s : ℕ, d ≤ s ∧
        s.descFactorial d < ((s + 1).ascFactorial k + 1).ascFactorial u ∧
        ((s + 2).ascFactorial k + 1).ascFactorial u < (s + 1).descFactorial d := by
  have hc := crossingCertificate_correct
  dsimp only [crossingCertificate] at hc
  have hdrow := List.all_eq_true.mp hc d (List.mem_range.mpr hd')
  have hkrow := List.all_eq_true.mp hdrow k (List.mem_range.mpr hk')
  have hurow := List.all_eq_true.mp hkrow u (List.mem_range.mpr hu')
  have htest : 5 ≤ d ∧ 2 ≤ k ∧ 2 ≤ u ∧ k * u < d ∧ 2 ^ vFact k ≤ u ∧
      vFact d ≤ vFact u + k * (Nat.log2 (d * (d + k) + 1) + 1) := by
    simpa only [vFact_eq] using And.intro hd (And.intro hk
      (And.intro hu (And.intro hku (And.intro hwidth hval))))
  rw [if_pos htest] at hurow
  dsimp only [crossingCheck] at hurow
  have h := of_decide_eq_true hurow
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr ⟨cutoff d k u, h⟩

end LtsH2

namespace H2Work

theorem strict_ratio_power (x d k u : ℕ) (hd : d < x) (hku : k * u < d)
    (hk : 0 < k) (hu : 0 < u) :
    (x + k) ^ u * (x - d) < x ^ (u + 1) := by
  have hxi : (0 : ℤ) < x := by omega
  have hki : (0 : ℤ) < k := by omega
  have hdi : (0 : ℤ) < d := by omega
  have hgap : (0 : ℤ) < d - k * u := by
    have hi : (k : ℤ) * u < d := by exact_mod_cast hku
    linarith
  have hb := pow_add_mul_le_add_pow (R := ℤ) (a := (x : ℤ) + k) (b := -(k : ℤ))
    (by omega) (by omega) u
  have he : (x : ℤ) + k + -(k : ℤ) = x := by ring
  rw [he] at hb
  have hp : (0 : ℤ) < ((x : ℤ) + k) ^ (u - 1) := pow_pos (by omega) _
  have hs : ((x : ℤ) + k) ^ u = ((x : ℤ) + k) * ((x : ℤ) + k) ^ (u - 1) := by
    conv_lhs => rw [show u = (u - 1) + 1 by omega]
    rw [pow_succ, mul_comm]
  rw [hs] at hb
  have hh := mul_le_mul_of_nonneg_left hb hxi.le
  have hpos : (0 : ℤ) < ((x : ℤ) + k) ^ (u - 1) *
      ((x : ℤ) * ((d : ℤ) - k * u) + k * d) := by positivity
  have hresult : (((x : ℤ) + k) ^ u) * ((x : ℤ) - d) < (x : ℤ) ^ (u + 1) := by
    rw [hs, pow_succ]
    nlinarith
  rw [← Nat.cast_add, ← Nat.cast_pow, ← Nat.cast_sub hd.le,
    ← Nat.cast_mul, ← Nat.cast_pow] at hresult
  exact_mod_cast hresult

theorem ratio_power_le (x k u : ℕ) (hux : u * k ≤ x) :
    (x - u * k) * (x + k) ^ u ≤ x ^ (u + 1) := by
  by_cases hu : u = 0
  · simp [hu]
  have hup : 0 < u := by omega
  have hb := pow_add_mul_le_add_pow (R := ℤ) (a := (x : ℤ) + k) (b := -(k : ℤ))
    (by omega) (by omega) u
  have he : (x : ℤ) + k + -(k : ℤ) = x := by ring
  rw [he] at hb
  have hs : ((x : ℤ) + k) ^ u = ((x : ℤ) + k) * ((x : ℤ) + k) ^ (u - 1) := by
    conv_lhs => rw [show u = (u - 1) + 1 by omega]
    rw [pow_succ, mul_comm]
  rw [hs] at hb
  have hh := mul_le_mul_of_nonneg_left hb (show (0 : ℤ) ≤ x by omega)
  have hp : (0 : ℤ) ≤ ((x : ℤ) + k) ^ (u - 1) := pow_nonneg (by omega) _
  have hz : (0 : ℤ) ≤ ((x : ℤ) + k) ^ (u - 1) * u * k ^ 2 := by positivity
  have hresult : ((x : ℤ) - u * k) * (((x : ℤ) + k) ^ u) ≤ (x : ℤ) ^ (u + 1) := by
    rw [hs, pow_succ]
    nlinarith
  have hcast : ((x - u * k : ℕ) : ℤ) = (x : ℤ) - u * k := by
    rw [Nat.cast_sub hux, Nat.cast_mul]
  rw [← hcast, ← Nat.cast_add, ← Nat.cast_pow, ← Nat.cast_mul,
    ← Nat.cast_pow] at hresult
  exact_mod_cast hresult

end H2Work

namespace LtsH2

theorem upper_ratio_bound (x k u : ℕ) :
    x ^ u * ((x + 1).ascFactorial k + 1).ascFactorial u ≤
      (x + k) ^ u * (x.ascFactorial k + 1).ascFactorial u := by
  have hc := Nat.succ_ascFactorial x k
  induction u with
  | zero => simp
  | succ u ih =>
    have hf : x * ((x + 1).ascFactorial k + 1 + u) ≤
        (x + k) * (x.ascFactorial k + 1 + u) := by
      change x * (x + 1).ascFactorial k = (x + k) * x.ascFactorial k at hc
      nlinarith
    simp only [Nat.ascFactorial_succ, pow_succ]
    calc
      _ = (x * ((x + 1).ascFactorial k + 1 + u)) *
          (x ^ u * ((x + 1).ascFactorial k + 1).ascFactorial u) := by ring
      _ ≤ ((x + k) * (x.ascFactorial k + 1 + u)) *
          ((x + k) ^ u * (x.ascFactorial k + 1).ascFactorial u) :=
        Nat.mul_le_mul hf ih
      _ = _ := by ring

theorem block_ratio_step (m d k u : ℕ) (hdm : d ≤ m)
    (hku : k * u < d) (hk : 0 < k) (hu : 0 < u) :
    m.descFactorial d * ((m + 2).ascFactorial k + 1).ascFactorial u <
      (m + 1).descFactorial d * ((m + 1).ascFactorial k + 1).ascFactorial u := by
  have hpow := H2Work.strict_ratio_power (m + 1) d k u (by omega) hku hk hu
  have hb := upper_ratio_bound (m + 1) k u
  have hp : 0 < ((m + 1).ascFactorial k + 1).ascFactorial u :=
    Nat.ascFactorial_pos _ _
  have hx : 0 < (m + 1) ^ u := by positivity
  have hz : 0 < m + 1 - d := by omega
  have ha : 0 < m.descFactorial d := Nat.descFactorial_pos.mpr hdm
  have hratio : (m + 1 - d) * ((m + 2).ascFactorial k + 1).ascFactorial u <
      (m + 1) * ((m + 1).ascFactorial k + 1).ascFactorial u := by
    apply (Nat.mul_lt_mul_left hx).mp
    calc
      _ = (m + 1 - d) * ((m + 1) ^ u *
          ((m + 1 + 1).ascFactorial k + 1).ascFactorial u) := by ring
      _ ≤ (m + 1 - d) * ((m + 1 + k) ^ u *
          ((m + 1).ascFactorial k + 1).ascFactorial u) := Nat.mul_le_mul_left _ hb
      _ = ((m + 1 + k) ^ u * (m + 1 - d)) *
          ((m + 1).ascFactorial k + 1).ascFactorial u := by ring
      _ < (m + 1) ^ (u + 1) *
          ((m + 1).ascFactorial k + 1).ascFactorial u :=
        Nat.mul_lt_mul_of_pos_right hpow hp
      _ = _ := by rw [pow_succ]; ring
  have hr := Nat.succ_descFactorial m d
  apply (Nat.mul_lt_mul_left hz).mp
  calc
    _ = m.descFactorial d * ((m + 1 - d) *
        ((m + 2).ascFactorial k + 1).ascFactorial u) := by ring
    _ < m.descFactorial d * ((m + 1) *
        ((m + 1).ascFactorial k + 1).ascFactorial u) :=
      Nat.mul_lt_mul_of_pos_left hratio ha
    _ = ((m + 1 - d) * (m + 1).descFactorial d) *
        ((m + 1).ascFactorial k + 1).ascFactorial u := by rw [hr]; ring
    _ = _ := by ring

theorem cross_mono_of_step (A B : ℕ → ℕ) (d : ℕ)
    (hB : ∀ n, d ≤ n → 0 < B n)
    (hstep : ∀ n, d ≤ n → A n * B (n + 1) ≤ A (n + 1) * B n)
    {m n : ℕ} (hdm : d ≤ m) (hmn : m ≤ n) : A m * B n ≤ A n * B m := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have hdn : d ≤ n := hdm.trans hmn
    apply (Nat.mul_le_mul_left_iff (hB n hdn)).mp
    calc
      _ = (A m * B n) * B (n + 1) := by ring
      _ ≤ (A n * B m) * B (n + 1) := Nat.mul_le_mul_right _ ih
      _ = B m * (A n * B (n + 1)) := by ring
      _ ≤ B m * (A (n + 1) * B n) := Nat.mul_le_mul_left _ (hstep n hdn)
      _ = _ := by ring

theorem boundary_no_collision (m d k u : ℕ) (hdm : d < m)
    (hku : k * u < d) (hk : 0 < k) (hu : 0 < u)
    (hcut : ((d + 1).ascFactorial k + 1).ascFactorial u ≤ d.descFactorial d ∨
      ∃ s, d ≤ s ∧
        s.descFactorial d < ((s + 1).ascFactorial k + 1).ascFactorial u ∧
        ((s + 2).ascFactorial k + 1).ascFactorial u < (s + 1).descFactorial d) :
    m.descFactorial d ≠ ((m + 1).ascFactorial k + 1).ascFactorial u := by
  let A : ℕ → ℕ := fun n => n.descFactorial d
  let B : ℕ → ℕ := fun n => ((n + 1).ascFactorial k + 1).ascFactorial u
  have hB (n : ℕ) (_ : d ≤ n) : 0 < B n := Nat.ascFactorial_pos _ _
  have hstep (n : ℕ) (hn : d ≤ n) : A n * B (n + 1) < A (n + 1) * B n :=
    block_ratio_step n d k u hn hku hk hu
  have hmono {i j : ℕ} (hi : d ≤ i) (hij : i ≤ j) : A i * B j ≤ A j * B i :=
    cross_mono_of_step A B d hB (fun n hn => (hstep n hn).le) hi hij
  change A m ≠ B m
  change B d ≤ A d ∨ ∃ s, d ≤ s ∧ A s < B s ∧ B (s + 1) < A (s + 1) at hcut
  intro heq
  have hBm := hB m hdm.le
  rcases hcut with hzero | ⟨s, hds, hlo, hhi⟩
  · have hs := hstep d le_rfl
    have hA : 0 < A d := Nat.descFactorial_pos.mpr le_rfl
    have hnext : B (d + 1) < A (d + 1) := by
      nlinarith
    have hm := hmono (show d ≤ d + 1 by omega) (show d + 1 ≤ m by omega)
    rw [heq] at hm
    nlinarith
  · by_cases hms : m ≤ s
    · have hm := hmono hdm.le hms
      rw [heq] at hm
      nlinarith
    · have hm := hmono (show d ≤ s + 1 by omega) (show s + 1 ≤ m by omega)
      rw [heq] at hm
      nlinarith

end LtsH2

namespace LtsH2

theorem standardized_constraints (m d k u : ℕ)
    (hk : 2 ≤ k) (hu : 2 ≤ u) (hdm : d < m) (hku : k * u < d)
    (heq : m.descFactorial d = ((m + k).descFactorial k + u).descFactorial u)
    (hdiv : d.factorial ∣ ((m + k).descFactorial k + u).descFactorial u) :
    5 ≤ d ∧ d < 4096 ∧ k < 24 ∧ m + k ≤ d * (d + k) ∧
      2 ^ padicValNat 2 k.factorial ≤ u ∧
      padicValNat 2 d.factorial ≤
        padicValNat 2 u.factorial + k * (2 * Nat.log 2 d + 3) := by
  have hda : d.factorial ∣ ((m + k).descFactorial k + 1).ascFactorial u := by
    simpa only [Nat.add_descFactorial_eq_ascFactorial] using hdiv
  have hw := width_lower hk (by omega : 0 < u) hku
    (Nat.factorial_dvd_descFactorial (m + k) k) hda
  have hs := H2Work.collision_size_bound m d k u hk hu hdm hku heq
  have hl := H2Work.collision_log_bound m d k u hk hu hdm hku hs
  have hv := (main_valuation_bound hda).trans (Nat.add_le_add_left hl _)
  have hum : u < d := by nlinarith
  have hkpow : 2 ^ (k / 2) ≤ d :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (factorial_val_lower_half k)).trans
      (hw.trans hum.le)
  have hklog : k / 2 ≤ Nat.log 2 d := Nat.le_log_of_pow_le (by decide) hkpow
  have hval : d / 2 + d / 4 ≤ u + k * (2 * Nat.log 2 d + 3) :=
    (factorial_val_lower d).trans (hv.trans (Nat.add_le_add_right (padicValNat_factorial_le 2 u) _))
  have hdb := H2Work.length_tail_bound d k u hk hku hklog hval
  have hdpos : d ≠ 0 := by omega
  have hlog : Nat.log 2 d < 12 := Nat.log_lt_of_lt_pow hdpos (by norm_num; exact hdb)
  have hkb : k < 24 := by omega
  exact ⟨by nlinarith, hdb, hkb, hs, hw, hv⟩

end LtsH2

namespace LtsH2

theorem no_collision (m d k u : ℕ)
    (hk : 2 ≤ k) (hu : 2 ≤ u) (hdm : d < m) (hku : k * u < d)
    (heq : m.descFactorial d = ((m + k).descFactorial k + u).descFactorial u)
    (hdiv : d.factorial ∣ ((m + k).descFactorial k + u).descFactorial u) : False := by
  obtain ⟨hd, hd', hk', hsize, hwidth, hval⟩ :=
    standardized_constraints m d k u hk hu hdm hku heq hdiv
  have hda : d.factorial ∣ ((m + k).descFactorial k + 1).ascFactorial u := by
    simpa only [Nat.add_descFactorial_eq_ascFactorial] using hdiv
  have hum : u ≤ m := by nlinarith
  have hp := H2Work.small_exponent_bound m k u hk hum
  have hb : m + k + 1 < 2 ^ (Nat.log2 (d * (d + k) + 1) + 1) := by
    have hh := Nat.lt_pow_succ_log_self (b := 2) (by decide) (d * (d + k) + 1)
    rw [← Nat.log2_eq_log_two] at hh
    exact (show m + k + 1 ≤ d * (d + k) + 1 by omega).trans_lt hh
  have hstrict := Nat.pow_lt_pow_left hb (by omega : k ≠ 0)
  have htop : (m + k).descFactorial k + u <
      2 ^ (k * (Nat.log2 (d * (d + k) + 1) + 1)) := by
    simpa only [← pow_mul, Nat.mul_comm (Nat.log2 (d * (d + k) + 1) + 1) k]
      using hp.trans_lt hstrict
  have hlog := Nat.log_lt_of_lt_pow
    (by omega : (m + k).descFactorial k + u ≠ 0) htop
  have hvalSharp : padicValNat 2 d.factorial ≤ padicValNat 2 u.factorial +
      k * (Nat.log2 (d * (d + k) + 1) + 1) :=
    (main_valuation_bound hda).trans (Nat.add_le_add_left hlog.le _)
  obtain ⟨hds, hks⟩ := small_bounds hd hd' hk hk' hku hwidth hvalSharp
  have hus : u < 64 := by nlinarith
  have hcut := certified_crossing d k u hd hds hk hks hu hus hku hwidth hvalSharp
  have hne := boundary_no_collision m d k u hdm hku (by omega) (by omega) hcut
  apply hne
  simpa only [Nat.add_descFactorial_eq_ascFactorial] using heq

end LtsH2

namespace LtsH2

theorem h2_bridge
    (hc : ∀ m d k u : ℕ,
      2 ≤ k → 2 ≤ u → d < m → k * u < d →
      m.descFactorial d = ((m + k).descFactorial k + u).descFactorial u →
      d.factorial ∣ ((m + k).descFactorial k + u).descFactorial u → False) :
    ∀ left middle right top : ℕ,
      1 ≤ left → left < middle → middle < right →
      let center := right.descFactorial (right - middle)
      right ≤ center - 1 → center + 2 ≤ top → top < 2 * (center - 1) →
      (right - middle) * (top - center) < middle - left →
      (middle - left).factorial ∣ top.descFactorial (top - center) →
      (∀ prime : ℕ, prime.Prime → prime ∣ top.descFactorial (top - center) → prime ≤ middle) →
      middle.descFactorial (middle - left) ≠ top.descFactorial (top - center) := by
  intro left middle right top hleft hlm hmr
  dsimp only
  intro hright htop hband hslope hdiv hsmooth heq
  have hk : 2 ≤ right - middle := by
    by_contra h
    have hone : right - middle = 1 := by omega
    rw [hone, Nat.descFactorial_one] at hright
    omega
  have hu : 2 ≤ top - right.descFactorial (right - middle) := by omega
  have hdm : middle - left < middle := by omega
  have hr : middle + (right - middle) = right := by omega
  have ht : right.descFactorial (right - middle) +
      (top - right.descFactorial (right - middle)) = top := by omega
  apply hc middle (middle - left) (right - middle)
    (top - right.descFactorial (right - middle)) hk hu hdm hslope
  · simpa only [hr, ht] using heq
  · simpa only [hr, ht] using hdiv

end LtsH2

theorem OMA.solution : OMA.R_oeis_a108069_R2.H2 :=
  LtsH2.h2_bridge LtsH2.no_collision
