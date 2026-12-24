import OMAReductions.R_GoldbachConjecture_goldbach_R2_H3_R2

-- Reduction GoldbachConjecture.goldbach.R2.H3.R2.H2.R1 of step GoldbachConjecture.goldbach.R2.H3.R2.H2
-- Credit: @TexanJimBo

namespace OMA.R_GoldbachConjecture_goldbach_R2_H3_R2_H2_R1


/-!
Separate the unweighted residue count, a logarithmic smoothing term, and
a scalar prime number estimate. All three use the same ordinary prime
sample through n−2. In particular the count and smoothing estimates need
no deletion of primes dividing n. We bound that deletion unconditionally
by 0.008 n at the stated lower endpoint and actual floor cutoff.
-/
open Finset

/-- The terminal prime counts, centered at the observed total count. -/
def H1 : Prop := ∀ n : ℕ, 1000000 < n → Even n →
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let P := (Icc 1 (n-2)).filter Nat.Prime
  (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n),
    |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) *
      (Real.log (n : ℝ) * |((P.filter (fun p => d ∣ n-p)).card : ℝ) -
        (P.card : ℝ) / (d.totient : ℝ)|)) ≤ (67 : ℝ) / 1000 * n

/-- The smoothed count integrates prefix counts against dt/t up to n. -/
def H2 : Prop := ∀ n : ℕ, 1000000 < n → Even n →
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let P := (Icc 1 (n-2)).filter Nat.Prime
  let F := fun p : ℕ => Real.log (n : ℝ) - Real.log (p : ℝ)
  (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n),
    |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) *
      |(∑ p ∈ P.filter (fun p => d ∣ n-p), F p) -
        (∑ p ∈ P, F p) / (d.totient : ℝ)|) ≤ (10 : ℝ) / 1000 * n

/-- A scalar estimate independent of prime counts in progressions. -/
def H3 : Prop := ∀ n : ℕ, 1000000 < n → Even n →
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let P := (Icc 1 (n-2)).filter Nat.Prime
  |(∑ p ∈ P, Real.log (p : ℝ)) - (n : ℝ)| *
    (∑ d ∈ (Icc 2 D).filter (fun d => d.Coprime n),
      |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) /
        (d.totient : ℝ)) ≤ (15 : ℝ) / 1000 * n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/901ef54cadf727cd8acc98c3ff6a4290363442ca/reductions/GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.lean (via LTS Wiki)
lemma prime_divisor_logsum {n : ℕ} (hn : 0 < n) :
    ∑ p ∈ n.primeFactors, Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
  have hp : ∀ p ∈ n.primeFactors, (0 : ℝ) < (p : ℝ) := by
    intro p h
    exact_mod_cast Nat.pos_of_mem_primeFactors h
  rw [← Real.log_prod (fun p h => (hp p h).ne')]
  apply Real.log_le_log (Finset.prod_pos hp)
  rw [← Nat.cast_prod (R := ℝ) (fun p : ℕ => p) n.primeFactors]
  exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/901ef54cadf727cd8acc98c3ff6a4290363442ca/reductions/GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.lean (via LTS Wiki)
-- Adapted to an arbitrary sample of primes at the same endpoint.
lemma deletion (n : ℕ) (hn : 0 < n) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    |(∑ p ∈ s.filter (fun p => p.Coprime n), Real.log (p : ℝ)) -
      ∑ p ∈ s, Real.log (p : ℝ)| ≤ Real.log (n : ℝ) := by
  let L : ℕ → ℝ := fun p => Real.log (p : ℝ)
  have hpart := Finset.sum_filter_add_sum_filter_not s (fun p => p.Coprime n) L
  have hsub : s.filter (fun p => ¬ p.Coprime n) ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hp
    have hpr := hs p hm
    exact Nat.mem_primeFactors.mpr ⟨hpr, by simpa only [hpr.coprime_iff_not_dvd, not_not] using hc, hn.ne'⟩
  have hle : ∑ p ∈ s.filter (fun p => ¬ p.Coprime n), L p ≤ Real.log (n : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p _ _ => Real.log_natCast_nonneg p)).trans (prime_divisor_logsum hn)
  have hnn : 0 ≤ ∑ p ∈ s.filter (fun p => ¬ p.Coprime n), L p :=
    Finset.sum_nonneg (fun p _ => Real.log_natCast_nonneg p)
  change |(∑ p ∈ s.filter (fun p => p.Coprime n), L p) - ∑ p ∈ s, L p| ≤ _
  rw [abs_of_nonpos (by linarith)]
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/901ef54cadf727cd8acc98c3ff6a4290363442ca/reductions/GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.lean (via LTS Wiki)
lemma size_mods (D : ℕ) {n : ℕ} (he : Even n) :
    ((Icc 2 D).filter (fun d => d.Coprime n)).card ≤ D / 2 := by
  have hs : (Icc 2 D).filter (fun d => d.Coprime n) ⊆ (Icc 1 (D / 2)).image (fun j : ℕ => 2 * j+1) := by
    intro d hd
    obtain ⟨⟨hlo, hhi⟩, hc⟩ := (show (2 ≤ d ∧ d ≤ D) ∧ d.Coprime n by
      simpa only [Finset.mem_filter, Finset.mem_Icc] using hd)
    have hodd : ¬ 2 ∣ d := by
      intro h
      have h2 : 2 ∣ Nat.gcd d n := Nat.dvd_gcd h he.two_dvd
      rw [Nat.coprime_iff_gcd_eq_one.mp hc] at h2
      norm_num at h2
    refine Finset.mem_image.mpr ⟨d / 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    omega
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans (by simp))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/901ef54cadf727cd8acc98c3ff6a4290363442ca/reductions/GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.lean (via LTS Wiki)
lemma weight_nonneg (d : ℕ) : 0 ≤ |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) :=
  mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg d)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/901ef54cadf727cd8acc98c3ff6a4290363442ca/reductions/GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.lean (via LTS Wiki)
lemma weight_le {D d : ℕ} (hd : 0 < d) (hdD : d ≤ D) :
    |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ) ≤ Real.log (D : ℝ) := by
  have hlog : Real.log (d : ℝ) ≤ Real.log (D : ℝ) :=
    Real.log_le_log (by exact_mod_cast hd) (by exact_mod_cast hdD)
  have hm : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp [h]
  exact (mul_le_of_le_one_left (Real.log_natCast_nonneg d) hm).trans hlog

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/901ef54cadf727cd8acc98c3ff6a4290363442ca/reductions/GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.lean (via LTS Wiki)
-- Rescaled at one million using the fourth-root floor bound 31.
lemma numeric_loss (n : ℕ) (hn : 1000000 < n) :
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    (D : ℝ) / 2 * Real.log (D : ℝ) * Real.log (n : ℝ) ≤ (8 : ℝ) / 1000 * n := by
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  change (D : ℝ) / 2 * Real.log (D : ℝ) * Real.log (n : ℝ) ≤ _
  have hnR : (1000000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  let u : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4)
  have hu0 : 0 < u := Real.rpow_pos_of_pos hn0 _
  have h4 : u ^ 4 = (n : ℝ) := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    norm_num
  have hu : (31 : ℝ) ≤ u := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hu0.le (by norm_num : (4 : ℕ) ≠ 0)
    rw [h4] at hh
    norm_num at hh
    linarith
  let Q := Nat.sqrt (Nat.sqrt n)
  have hQ : 31 ≤ Q := by
    change 31 ≤ Nat.sqrt (Nat.sqrt n)
    apply Nat.le_sqrt.mpr
    apply Nat.le_sqrt.mpr
    omega
  have hs : (D) ^ 2 * Q ≤ n := by
    have h1 := Nat.sqrt_le' (n / Q)
    exact (Nat.mul_le_mul_right Q h1).trans (Nat.div_mul_le_self n Q)
  have hd2nat : (D) ^ 2 * 31 ≤ n :=
    (Nat.mul_le_mul_left ((D) ^ 2) hQ).trans hs
  have hd2 : (D : ℝ) ^ 2 * 31 ≤ (n : ℝ) := by exact_mod_cast hd2nat
  have hd0 : (0 : ℝ)≤(D : ℝ) := by positivity
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg _
  have hD : (D : ℝ) ≤ 18 / 100 * u ^ 2 := by
    by_contra! hh
    have hpow : (18 / 100 * u ^ 2) ^ 2 < (D : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hh (by positivity) (by norm_num)
    nlinarith [sq_nonneg (u ^ 2), h4]
  have hlog2 : Real.log 2 ≤ (7 : ℝ) / 10 := by linarith [Real.log_two_lt_d9]
  have htu : Real.log (u / 32) ≤ u / 32 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hlog32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ)=(2 : ℝ) ^ 5 by norm_num, Real.log_pow]
    norm_num
  have hlog256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ)=(2 : ℝ) ^ 8 by norm_num, Real.log_pow]
    norm_num
  have hlogu : Real.log u = Real.log (u / 32) + Real.log 32 := by
    rw [Real.log_div hu0.ne' (by norm_num)]
    ring
  have hlogn : Real.log (n : ℝ) ≤ 46 / 100 * u := by
    rw [← h4, Real.log_pow]
    norm_num
    linarith
  have hlogD : Real.log (D : ℝ) ≤ 18 / 100 * u := by
    by_cases hz : D = 0
    · simp [hz, hu0.le]
    have hzR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hle : (D : ℝ) ≤ (u / 32) ^ 2 * 256 := by nlinarith [sq_nonneg u]
    have hh := Real.log_le_log hzR hle
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow, hlog256] at hh
    norm_num at hh
    linarith
  have h12 := mul_le_mul (show (D : ℝ) / 2 ≤ (9 / 100) * u ^ 2 by linarith)
    hlogD (Real.log_natCast_nonneg _) (by positivity)
  have hal := mul_le_mul h12 hlogn (Real.log_natCast_nonneg _) (by positivity)
  calc
    _ ≤ ((9 / 100) * u ^ 2 * (18 / 100 * u)) * (46 / 100 * u) := hal
    _ = (7452 : ℝ) / 1000000 * n := by rw [← h4]; ring
    _ ≤ _ := by linarith only [hn0]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/901ef54cadf727cd8acc98c3ff6a4290363442ca/reductions/GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.lean (via LTS Wiki)
-- Sum the deletion bound uniformly over the active moduli.
lemma total_loss (n : ℕ) (hn : 1000000 < n) (he : Even n)
    (T : ℕ → Finset ℕ) (ht : ∀ d, ∀ p ∈ T d, Nat.Prime p) :
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let S := (Icc 2 D).filter (fun d => d.Coprime n)
  let W : ℕ → ℝ := fun d => |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ)
  let L := fun p : ℕ => Real.log (p : ℝ)
  (∑ d ∈ S, W d * |(∑ p ∈ (T d).filter (fun p => p.Coprime n), L p) - ∑ p ∈ T d, L p|) ≤
    (8 : ℝ) / 1000 * n := by
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let S := (Icc 2 D).filter (fun d => d.Coprime n)
  let W : ℕ → ℝ := fun d => |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ)
  let L := fun p : ℕ => Real.log (p : ℝ)
  change (∑ d ∈ S, W d * |(∑ p ∈ (T d).filter (fun p => p.Coprime n), L p) - ∑ p ∈ T d, L p|) ≤ _
  have hcardNat := size_mods D he
  have hmul := (Nat.mul_le_mul_left 2 hcardNat).trans (Nat.mul_div_le (D) 2)
  have hcard : ((S).card : ℝ) ≤ (D : ℝ) / 2 := by
    have : (2 : ℝ) * ((S).card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hmul
    linarith
  calc
    _ ≤ ∑ _d ∈ S, Real.log (D : ℝ) * Real.log (n : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      exact mul_le_mul (weight_le (by omega : 0 < d) (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2)
        (deletion n (by omega) (T d) (ht d)) (abs_nonneg _)
        (Real.log_natCast_nonneg _)
    _ = ((S).card : ℝ) * (Real.log (D : ℝ) * Real.log (n : ℝ)) := by simp
    _ ≤ (D : ℝ) / 2 * (Real.log (D : ℝ) * Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (mul_nonneg (Real.log_natCast_nonneg _)
        (Real.log_natCast_nonneg _))
    _ ≤ _ := by rw [← mul_assoc]; exact numeric_loss n hn

lemma center_split (a b c g u m t v : ℝ) (ht : 0 ≤ t) (hv : 0 ≤ v)
    (hid : b - c / t = v * u - m) :
    |a - g / t| ≤ |a - b| + v * |u| + |m| + |c - g| / t := by
  have h1 := abs_sub_le a b (g/t)
  have h2 := abs_sub_le b (c/t) (g/t)
  have h3 := abs_sub (v*u) m
  rw [abs_mul, abs_of_nonneg hv] at h3
  have h4 : |c / t - g / t| = |c - g| / t := by
    rw [← sub_div, abs_div, abs_of_nonneg ht]
  rw [hid, h4] at h2
  linarith only [h1,h2,h3]

theorem main : H1 → H2 → H3 → OMA.R_GoldbachConjecture_goldbach_R2_H3_R2.H2 := by
  intro h1 h2 h3 n hn he
  let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  let S := (Icc 2 D).filter (fun d => d.Coprime n)
  let P := (Icc 1 (n-2)).filter Nat.Prime
  let T := fun d : ℕ => P.filter (fun p => d ∣ n-p)
  let W : ℕ → ℝ := fun d => |(ArithmeticFunction.moebius d : ℝ)| * Real.log (d : ℝ)
  let L := fun p : ℕ => Real.log (p : ℝ)
  let F := fun p : ℕ => L n - L p
  let q := fun d : ℕ => (d.totient : ℝ)
  let R := fun d : ℕ => ∑ p ∈ (T d).filter (fun p => p.Coprime n), L p
  let A := fun d : ℕ => ∑ p ∈ T d, L p
  let C := fun d : ℕ => ((T d).card : ℝ) - (P.card : ℝ) / q d
  let M := fun d : ℕ => (∑ p ∈ T d, F p) - (∑ p ∈ P, F p) / q d
  let θ : ℝ := ∑ p ∈ P, L p
  have hpr (d : ℕ) : ∀ p ∈ T d, Nat.Prime p := by
    intro p hp
    exact (mem_filter.mp (mem_filter.mp hp).1).2
  have hcount (s : Finset ℕ) : ∑ p ∈ s, F p = (s.card : ℝ) * L n - ∑ p ∈ s, L p := by
    simp [F, sum_sub_distrib]
  have hcenter (d : ℕ) : A d - θ / q d = L n * C d - M d := by
    dsimp only [C, M, A, θ]
    rw [hcount, hcount]
    ring
  have hstep (d : ℕ) : W d * |R d - (n : ℝ) / q d| ≤
      W d * |R d - A d| + W d * (L n * |C d|) + W d * |M d| +
        |θ - (n : ℝ)| * (W d / q d) := by
    have ht : 0 ≤ q d := Nat.cast_nonneg _
    have h := center_split (R d) (A d) θ (n : ℝ) (C d) (M d) (q d) (L n)
      ht (Real.log_natCast_nonneg _) (hcenter d)
    refine (mul_le_mul_of_nonneg_left h (weight_nonneg d)).trans_eq ?_
    change W d * _ = _
    ring
  have hb := sum_le_sum (s := S) (fun d _ => hstep d)
  simp only [sum_add_distrib, ← Finset.mul_sum] at hb
  have hl : (∑ d ∈ S, W d * |R d - A d|) ≤ (8 : ℝ) / 1000 * n :=
    total_loss n hn he T hpr
  have hp : (∑ d ∈ S, W d * (L n * |C d|)) ≤ (67 : ℝ) / 1000 * n := h1 n hn he
  have hm : (∑ d ∈ S, W d * |M d|) ≤ (10 : ℝ) / 1000 * n := h2 n hn he
  have hg : |θ - (n : ℝ)| * (∑ d ∈ S, W d / q d) ≤ (15 : ℝ) / 1000 * n := h3 n hn he
  have bound : (∑ d ∈ S, W d * |R d - (n : ℝ) / q d|) ≤ (1 : ℝ)/10 * n := by
    linarith only [hb,hl,hp,hm,hg]
  let U := (Icc 1 D).filter (fun d => d.Coprime n)
  have hsubset : S ⊆ U := by
    intro d hd
    obtain ⟨hd,hc⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (mem_Icc.mp hd).1,
      (mem_Icc.mp hd).2⟩, hc⟩
  have hext : (∑ d ∈ S, W d * |R d - (n : ℝ) / q d|) =
      ∑ d ∈ U, W d * |R d - (n : ℝ) / q d| := by
    apply sum_subset hsubset
    intro d hd hnot
    have hd1 : d = 1 := by
      simp only [S,U,mem_filter,mem_Icc] at hd hnot
      by_contra h
      exact hnot ⟨⟨by omega,hd.1.2⟩,hd.2⟩
    simp [hd1,W]
  rw [hext] at bound
  refine le_trans (le_of_eq ?_) bound
  apply sum_congr rfl
  intro d _
  have hfilter : (Icc 1 (n-2)).filter
      (fun p => Nat.Prime p ∧ p.Coprime n ∧ d ∣ n-p) =
      (T d).filter (fun p => p.Coprime n) := by
    ext p
    simp only [T,P,mem_filter]
    tauto
  rw [abs_mul, abs_of_nonneg (Real.log_natCast_nonneg d), hfilter]

end OMA.R_GoldbachConjecture_goldbach_R2_H3_R2_H2_R1
