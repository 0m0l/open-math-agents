import OMAReductions.R_oeis_a391794_R1

-- Step oeis-a391794.R1.H1: hypothesis H1 of reduction oeis-a391794.R1
-- Credit: @YummyNovaSoup
-- H1 := let geom : ℕ → PowerSeries ℤ := fun m => PowerSeries.mk fun n => if m ∣ n then 1 else 0   let ordPart : ℕ → ℤ := fun n => PowerSeries.coeff n (∏ k ∈ Finset.range n, geom (k+1))   ∀ a b : ℕ → ℤ, (∀ n : ℕ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →   PowerSeries.coeff n (∑ k ∈ Finset.range (2*M+1),     (-1 : PowerSeries ℤ)^k * ∏ j ∈ Finset.range k,(geom (j+2)*geom (2*j+2))) = a n) → (∀ n : ℕ,   b n = PowerSeries.coeff n (∏ k ∈ Finset.range n,(geom (k+1)*geom (2*k+2)))) → ∀ n : ℕ, 2 ≤ n →   |2*a n-(b n-b (n-1))| ≤ 2*|b n-2*b (n-1)+b (n-2)| + 16*(ordPart n+1)

open PowerSeries Finset

noncomputable section

/-- `geom m = 1/(1 - X^m) = ∑_{i≥0} X^{m i}`, as a power series over `ℤ`. -/
def geom (m : ℕ) : PowerSeries ℤ := PowerSeries.mk fun n => if m ∣ n then 1 else 0

lemma geom_coeff (m n : ℕ) : coeff n (geom m) = if m ∣ n then 1 else 0 := by
  simp [geom]

/-- `geom 0` is the constant series `1` (since `0 ∣ n ↔ n = 0`). -/
lemma geom_zero : geom 0 = 1 := by
  apply PowerSeries.ext
  intro r
  simp [geom_coeff]

/-- For `m ≤ r`, divisibility by `m` is unaffected by subtracting `m`. -/
lemma geom_dvd_sub (m r : ℕ) (h : m ≤ r) : m ∣ r ↔ m ∣ r - m := by
  have hrw : r = m + (r - m) := by omega
  constructor
  · intro hd
    rw [hrw] at hd
    exact (Nat.dvd_add_right (Nat.dvd_refl m)).mp hd
  · intro hd
    rw [hrw]
    exact Nat.dvd_add (Nat.dvd_refl m) hd

/-- The defining geometric-series identity: `(1 - X^m) * geom m = 1` for `0 < m`. -/
lemma one_sub_Xpow_mul_geom (m : ℕ) (hm : 0 < m) : (1 - X ^ m) * geom m = 1 := by
  apply PowerSeries.ext
  intro r
  have hdist : (1 - X ^ m) * geom m = geom m - X ^ m * geom m := by ring
  rw [hdist]
  have hsub : coeff r (geom m - X ^ m * geom m) = coeff r (geom m) - coeff r (X ^ m * geom m) := rfl
  rw [hsub, coeff_X_pow_mul']
  simp only [geom_coeff, coeff_one]
  -- goal: (if m ∣ r then 1 else 0) - (if m ≤ r then (if m ∣ r - m then 1 else 0) else 0) = if r = 0 then 1 else 0
  by_cases hr0 : r = 0
  · subst hr0
    simp [Nat.dvd_zero m, show ¬ m ≤ 0 by omega]
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    by_cases hle : m ≤ r
    · have hdvd : m ∣ r ↔ m ∣ r - m := geom_dvd_sub m r hle
      have h1 : (if m ∣ r then (1 : ℤ) else 0) = if m ∣ r - m then (1 : ℤ) else 0 := by
        by_cases hd : m ∣ r
        · simp [hd, hdvd.mp hd]
        · simp [hd, mt hdvd.mpr hd]
      simp [hle, h1, hr0]
    · have hnd : ¬ m ∣ r := by
        intro hd
        exact absurd (Nat.le_of_dvd hrpos hd) (by omega)
      simp [hle, hnd, hr0]

/-- `U k = ∏_{j<k} geom(j+2) * geom(2j+2)`, the factor of the alternating sum in `ha`. -/
def U (k : ℕ) : PowerSeries ℤ := ∏ j ∈ range k, (geom (j + 2) * geom (2 * j + 2))

/-- `B k = ∏_{j<k} geom(j+1) * geom(2j+2)`, the truncated product defining `b`. -/
def B (k : ℕ) : PowerSeries ℤ := ∏ j ∈ range k, (geom (j + 1) * geom (2 * j + 2))

/-- `P k = ∏_{m<k} geom(m+1)`, the truncated product defining `ordPart`. -/
def P (k : ℕ) : PowerSeries ℤ := ∏ m ∈ range k, geom (m + 1)

/-- `P2 k = ∏_{j<k} geom(j+2)` — the part of `U k` whose indices are `≥ 2`. -/
def P2 (k : ℕ) : PowerSeries ℤ := ∏ j ∈ range k, geom (j + 2)

/-- `Ev k = ∏_{j<k} geom(2j+2)` — the remaining factor of `U k`. -/
def Ev (k : ℕ) : PowerSeries ℤ := ∏ j ∈ range k, geom (2 * j + 2)

/-- `geom m = 1 + X^m * geom m` for `0 < m`. -/
lemma geom_eq (m : ℕ) (hm : 0 < m) : geom m = 1 + X ^ m * geom m := by
  have h := one_sub_Xpow_mul_geom m hm
  have hd : (1 - X ^ m) * geom m = geom m - X ^ m * geom m := by ring
  rw [hd] at h
  calc
    geom m = (geom m - X ^ m * geom m) + X ^ m * geom m := by abel
    _ = 1 + X ^ m * geom m := by rw [h]

/-- All coefficients of `geom m` are non-negative. -/
lemma geom_coeff_nonneg (m n : ℕ) : 0 ≤ coeff n (geom m) := by
  rw [geom_coeff]
  split <;> omega

lemma U_succ (k : ℕ) : U (k + 1) = U k * geom (k + 2) * geom (2 * k + 2) := by
  simp [U, Finset.prod_range_succ]; ring

lemma B_succ (k : ℕ) : B (k + 1) = B k * geom (k + 1) * geom (2 * k + 2) := by
  simp [B, Finset.prod_range_succ]; ring


lemma P_succ (k : ℕ) : P (k + 1) = P k * geom (k + 1) := by
  simp [P, Finset.prod_range_succ]

/-- If `g = X ^ d * h`, then all coefficients of `f * g` below degree `d` vanish. -/
lemma coeff_mul_eq_zero_of_Xpow {f g : PowerSeries ℤ} {d : ℕ}
    (hg : ∃ h, g = X ^ d * h) : ∀ m < d, coeff m (f * g) = 0 := by
  rintro m hm
  obtain ⟨h, rfl⟩ := hg
  have e : f * (X ^ d * h) = X ^ d * (f * h) := by ring
  rw [e, coeff_X_pow_mul', if_neg (by omega : ¬ d ≤ m)]

/-- `geom m - 1 = X ^ m * geom m` for `0 < m`. -/
lemma geom_sub_one (m : ℕ) (hm : 0 < m) : geom m - 1 = X ^ m * geom m := by
  conv_lhs => rw [geom_eq m hm]
  ring

/-- Multiplying by two `geom` factors with indices `≥ a` does not change coefficients below
degree `a`. -/
lemma coeff_mul_geom₂_lt {F : PowerSeries ℤ} {a b m : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hm : m < a) : coeff m (F * geom a * geom b) = coeff m F := by
  have h1 : ∃ h, (geom a - 1) * geom b = X ^ a * h :=
    ⟨geom a * geom b, by rw [geom_sub_one a ha]; ring⟩
  have h2 : ∃ h, geom b - 1 = X ^ b * h := ⟨geom b, geom_sub_one b (by omega)⟩
  have key : F * geom a * geom b
      = F + (F * ((geom a - 1) * geom b) + F * (geom b - 1)) := by ring
  have e1 : coeff m (F + (F * ((geom a - 1) * geom b) + F * (geom b - 1)))
      = coeff m F + (coeff m (F * ((geom a - 1) * geom b)) + coeff m (F * (geom b - 1))) := rfl
  rw [key, e1, coeff_mul_eq_zero_of_Xpow h1 m hm,
    coeff_mul_eq_zero_of_Xpow h2 m (by omega)]
  omega

/-- Multiplying by `geom a` with `a > m` does not change the `m`-th coefficient. -/
lemma coeff_mul_geom_lt {F : PowerSeries ℤ} {a m : ℕ} (ha : 0 < a) (hm : m < a) :
    coeff m (F * geom a) = coeff m F := by
  have key : F * geom a = F + F * (X ^ a * geom a) := by
    conv_lhs => rw [geom_eq a ha]
    ring
  have e1 : coeff m (F + F * (X ^ a * geom a)) = coeff m F + coeff m (F * (X ^ a * geom a)) := rfl
  have hz : coeff m (F * (X ^ a * geom a)) = 0 :=
    coeff_mul_eq_zero_of_Xpow (d := a) (g := X ^ a * geom a) ⟨geom a, rfl⟩ m hm
  rw [key, e1, hz]
  omega

/-- Truncation stability: the coefficients of `B k` below degree `n` do not change once
`k ≥ n`. -/
lemma B_coeff_stable (n t m : ℕ) (hm : m ≤ n) : coeff m (B (n + t)) = coeff m (B n) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show n + (t + 1) = n + t + 1 from by omega, B_succ]
    exact (coeff_mul_geom₂_lt (F := B (n + t)) (a := n + t + 1) (b := 2 * (n + t) + 2)
      (by omega) (by omega) (by omega)).trans ih

/-- The key factorisation `U k = (1 - X) * B k * geom (k + 1)`. -/
lemma one_sub_X_mul_B (k : ℕ) : (1 - X) * B k * geom (k + 1) = U k := by
  induction k with
  | zero => simpa [B, U] using one_sub_Xpow_mul_geom 1 (by omega : 0 < 1)
  | succ k ih =>
    rw [B_succ, U_succ, show k + 1 + 1 = k + 2 from by omega]
    have h2 : (1 - X) * (B k * geom (k + 1) * geom (2 * k + 2)) * geom (k + 2)
        = ((1 - X) * B k * geom (k + 1)) * geom (2 * k + 2) * geom (k + 2) := by ring
    rw [h2, ih]
    ring

/-- `U k` agrees with `(1 - X) * B n` at coefficient `n` as soon as `k ≥ n ≥ 1`. -/
lemma coeff_U_eq_D (n k : ℕ) (hn : 1 ≤ n) (hk : n ≤ k) :
    coeff n (U k) = coeff n (B n) - coeff (n - 1) (B n) := by
  obtain ⟨t, ht⟩ : ∃ t, k = n + t := ⟨k - n, by omega⟩
  subst ht
  rw [← one_sub_X_mul_B, coeff_mul_geom_lt (by omega : 0 < n + t + 1) (by omega : n < n + t + 1)]
  have h2 : (1 - X) * B (n + t) = B (n + t) - X ^ 1 * B (n + t) := by ring
  rw [h2]
  have e : coeff n (B (n + t) - X ^ 1 * B (n + t))
      = coeff n (B (n + t)) - coeff n (X ^ 1 * B (n + t)) := rfl
  rw [e, coeff_X_pow_mul', if_pos hn,
    B_coeff_stable n t n (by omega), B_coeff_stable n t (n - 1) (by omega)]

/-- Signs pass through coefficients. -/
lemma coeff_negOnePow_mul : ∀ (k : ℕ) (φ : PowerSeries ℤ) (n : ℕ),
    coeff n ((-1 : PowerSeries ℤ) ^ k * φ) = (-1 : ℤ) ^ k * coeff n φ := by
  intro k
  induction k with
  | zero => intro φ n; simp
  | succ k ih =>
    intro φ n
    have e1 : (-1 : PowerSeries ℤ) ^ (k + 1) * φ
        = (-1 : PowerSeries ℤ) ^ k * ((-1 : PowerSeries ℤ) * φ) := by ring
    have e2 : (-1 : PowerSeries ℤ) * φ = -φ := by simp
    have e3 : coeff n (-φ : PowerSeries ℤ) = -coeff n φ := by simp
    rw [e1, ih, e2, e3]
    ring

/-- Coefficients of the truncated alternating sum. -/
lemma coeff_sum_range_U (N n : ℕ) :
    coeff n (∑ k ∈ range N, (-1 : PowerSeries ℤ) ^ k * U k)
      = ∑ k ∈ range N, (-1 : ℤ) ^ k * coeff n (U k) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have e : coeff n ((∑ k ∈ range N, (-1 : PowerSeries ℤ) ^ k * U k)
        + (-1 : PowerSeries ℤ) ^ N * U N)
        = coeff n (∑ k ∈ range N, (-1 : PowerSeries ℤ) ^ k * U k)
          + coeff n ((-1 : PowerSeries ℤ) ^ N * U N) := rfl
    rw [e, ih, coeff_negOnePow_mul]

/-- `(-1 : ℤ) ^ m` in terms of the parity of `m`. -/
lemma negOnePow_int (m : ℕ) : (-1 : ℤ) ^ m = if m % 2 = 0 then 1 else -1 := by
  have hsq : ∀ t : ℕ, (-1 : ℤ) ^ (2 * t) = 1 := by
    intro t
    rw [pow_mul]
    simp
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · obtain ⟨t, ht⟩ : ∃ t, m = 2 * t := ⟨m / 2, by omega⟩
    subst ht
    simp [h, hsq]
  · obtain ⟨t, ht⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
    subst ht
    rw [pow_succ, hsq]
    simp [h]

/-- The alternating sum `∑ k < 2 * m` of `(-1) ^ k` vanishes. -/
lemma sum_range_negOnePow_even (m : ℕ) : ∑ k ∈ range (2 * m), (-1 : ℤ) ^ k = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 from by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [negOnePow_int, if_pos (by omega : (2 * m) % 2 = 0)]
    have hodd : (-1 : ℤ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, negOnePow_int, if_pos (by omega : (2 * m) % 2 = 0)]
      ring
    rw [hodd]
    omega

/-- The alternating sum `∑ k < 2 * m + 1` of `(-1) ^ k` is `1`. -/
lemma sum_range_negOnePow_odd (m : ℕ) : ∑ k ∈ range (2 * m + 1), (-1 : ℤ) ^ k = 1 := by
  rw [Finset.sum_range_succ, sum_range_negOnePow_even, negOnePow_int,
    if_pos (by omega : (2 * m) % 2 = 0)]
  omega

/-- The tail of an alternating sum starting at `n` and ending at the even index `2 * M`. -/
lemma sum_Ico_negOnePow (n M : ℕ) (h : n ≤ 2 * M + 1) :
    ∑ k ∈ Finset.Ico n (2 * M + 1), (-1 : ℤ) ^ k = if n % 2 = 0 then 1 else 0 := by
  have hshift : ∀ j l : ℕ, ∑ k ∈ range l, (-1 : ℤ) ^ (j + k)
      = (-1 : ℤ) ^ j * ∑ k ∈ range l, (-1 : ℤ) ^ k := by
    intro j l
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => pow_add _ _ _
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · have hL : 2 * M + 1 - n = 2 * (M - n / 2) + 1 := by omega
    rw [Finset.sum_Ico_eq_sum_range, hshift, hL, sum_range_negOnePow_odd]
    have h1 : (-1 : ℤ) ^ n = 1 := by
      rw [negOnePow_int]
      exact if_pos hn
    rw [h1, show (if n % 2 = 0 then (1:ℤ) else 0) = 1 from if_pos hn]
    simp
  · have hL : 2 * M + 1 - n = 2 * ((2 * M + 1 - n) / 2) := by omega
    rw [Finset.sum_Ico_eq_sum_range, hshift, hL, sum_range_negOnePow_even,
      if_neg (by omega : ¬ n % 2 = 0), mul_zero]

/-- Product of power series with pointwise non-negative coefficients again has
non-negative coefficients. -/
lemma coeff_mul_nonneg {f g : PowerSeries ℤ} (hf : ∀ i, 0 ≤ coeff i f)
    (hg : ∀ j, 0 ≤ coeff j g) (k : ℕ) : 0 ≤ coeff k (f * g) := by
  rw [coeff_mul]
  refine Finset.sum_nonneg fun x _ => mul_nonneg (hf x.1) (hg x.2)

/-- All coefficients of `U k` are non-negative. -/
lemma coeff_U_nonneg (k r : ℕ) : 0 ≤ coeff r (U k) := by
  induction k generalizing r with
  | zero => simp [U]; split <;> omega
  | succ k ih =>
    rw [U_succ]
    exact coeff_mul_nonneg
      (fun i => coeff_mul_nonneg ih (geom_coeff_nonneg (k + 2)) i)
      (geom_coeff_nonneg (2 * k + 2)) r

/-- All coefficients of `B k` are non-negative. -/
lemma coeff_B_nonneg (k r : ℕ) : 0 ≤ coeff r (B k) := by
  induction k generalizing r with
  | zero => simp [B]; split <;> omega
  | succ k ih =>
    rw [B_succ]
    exact coeff_mul_nonneg
      (fun i => coeff_mul_nonneg ih (geom_coeff_nonneg (k + 1)) i)
      (geom_coeff_nonneg (2 * k + 2)) r

/-- All coefficients of `P k` are non-negative. -/
lemma coeff_P_nonneg (k r : ℕ) : 0 ≤ coeff r (P k) := by
  induction k generalizing r with
  | zero => simp [P]; split <;> omega
  | succ k ih =>
    rw [P_succ]
    exact coeff_mul_nonneg ih (geom_coeff_nonneg (k + 1)) r

/-- `X ^ n * h` has non-negative coefficients whenever `h` does. -/
lemma coeff_Xpow_mul_nonneg (n : ℕ) {h : PowerSeries ℤ} (hh : ∀ r, 0 ≤ coeff r h)
    (r : ℕ) : 0 ≤ coeff r (X ^ n * h) := by
  rw [coeff_X_pow_mul']
  split
  · exact hh _
  · omega

/-- `geom a * geom b - 1` has non-negative coefficients for `0 < a`, `0 < b`. -/
lemma geom_geom_sub_one_nonneg (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (r : ℕ) :
    0 ≤ coeff r (geom a * geom b - 1) := by
  have h1 : geom a * geom b - 1 = geom a * (X ^ b * geom b) + X ^ a * geom a := by
    calc geom a * geom b - 1 = geom a * (geom b - 1) + (geom a - 1) := by ring
      _ = geom a * (X ^ b * geom b) + X ^ a * geom a := by
        rw [geom_sub_one b hb, geom_sub_one a ha]
  have hc : coeff r (geom a * (X ^ b * geom b) + X ^ a * geom a)
      = coeff r (geom a * (X ^ b * geom b)) + coeff r (X ^ a * geom a) := rfl
  rw [h1, hc]
  linarith [coeff_mul_nonneg (geom_coeff_nonneg a)
              (fun i => coeff_Xpow_mul_nonneg b (geom_coeff_nonneg b) i) r,
            coeff_Xpow_mul_nonneg a (geom_coeff_nonneg a) r]

/-- Monotonicity: `U k ≤ U (k+1)` coefficientwise, i.e. the differences
`d j = coeff n (U j) - coeff n (U (j-1))` are non-negative. -/
lemma coeff_U_succ_le (k r : ℕ) : coeff r (U k) ≤ coeff r (U (k + 1)) := by
  have hdecomp : U k * geom (k + 2) * geom (2 * k + 2)
      = U k + U k * (geom (k + 2) * geom (2 * k + 2) - 1) := by ring
  have hc : coeff r (U k + U k * (geom (k + 2) * geom (2 * k + 2) - 1))
      = coeff r (U k) + coeff r (U k * (geom (k + 2) * geom (2 * k + 2) - 1)) := rfl
  rw [U_succ, hdecomp, hc]
  have hnn : 0 ≤ coeff r (U k * (geom (k + 2) * geom (2 * k + 2) - 1)) :=
    coeff_mul_nonneg (fun i => coeff_U_nonneg k i)
      (fun i => geom_geom_sub_one_nonneg (k + 2) (2 * k + 2) (by omega) (by omega) i) r
  linarith

lemma P2_succ (k : ℕ) : P2 (k + 1) = P2 k * geom (k + 2) := by
  simp [P2, Finset.prod_range_succ]

lemma Ev_succ (k : ℕ) : Ev (k + 1) = Ev k * geom (2 * k + 2) := by
  simp [Ev, Finset.prod_range_succ]

/-- `U k = P2 k * Ev k`. -/
lemma U_eq_P2_mul_Ev (k : ℕ) : U k = P2 k * Ev k := by
  simp only [U, P2, Ev]
  rw [Finset.prod_mul_distrib]

/-- Multiplying a series with non-negative coefficients by `geom m` (`0 < m`) only
increases coefficients. -/
lemma coeff_le_mul_geom {F : PowerSeries ℤ} (hF : ∀ r, 0 ≤ coeff r F) {m : ℕ} (hm : 0 < m)
    (r : ℕ) : coeff r F ≤ coeff r (F * geom m) := by
  have hkey : F * geom m = F + F * (X ^ m * geom m) := by
    conv_lhs => rw [geom_eq m hm]
    ring
  have hc : coeff r (F + F * (X ^ m * geom m))
      = coeff r F + coeff r (F * (X ^ m * geom m)) := rfl
  rw [hkey, hc]
  have hnn : 0 ≤ coeff r (F * (X ^ m * geom m)) :=
    coeff_mul_nonneg hF (fun i => coeff_Xpow_mul_nonneg m (geom_coeff_nonneg m) i) r
  linarith

lemma coeff_P2_nonneg (k r : ℕ) : 0 ≤ coeff r (P2 k) := by
  induction k generalizing r with
  | zero => simp [P2]; split <;> omega
  | succ k ih => rw [P2_succ]; exact coeff_mul_nonneg ih (geom_coeff_nonneg (k + 2)) r

lemma coeff_Ev_nonneg (k r : ℕ) : 0 ≤ coeff r (Ev k) := by
  induction k generalizing r with
  | zero => simp [Ev]; split <;> omega
  | succ k ih => rw [Ev_succ]; exact coeff_mul_nonneg ih (geom_coeff_nonneg (2 * k + 2)) r

lemma coeff_P2_succ_le (k r : ℕ) : coeff r (P2 k) ≤ coeff r (P2 (k + 1)) := by
  rw [P2_succ]
  exact coeff_le_mul_geom (fun i => coeff_P2_nonneg k i) (by omega) r

lemma coeff_Ev_succ_le (k r : ℕ) : coeff r (Ev k) ≤ coeff r (Ev (k + 1)) := by
  rw [Ev_succ]
  exact coeff_le_mul_geom (fun i => coeff_Ev_nonneg k i) (by omega) r

lemma coeff_Ev_le (j k : ℕ) (h : j ≤ k) (r : ℕ) : coeff r (Ev j) ≤ coeff r (Ev k) := by
  have hmono : ∀ t, coeff r (Ev j) ≤ coeff r (Ev (j + t)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => exact le_trans ih (coeff_Ev_succ_le (j + t) r)
  obtain ⟨t, ht⟩ : ∃ t, k = j + t := ⟨k - j, by omega⟩
  rw [ht]; exact hmono t

/-- Telescoping identity: `P2 k - 1 = ∑_{s<k} X^(s+2) * P2 (s+1)`. -/
lemma P2_sub_one (k : ℕ) : P2 k - 1 = ∑ s ∈ range k, X ^ (s + 2) * P2 (s + 1) := by
  induction k with
  | zero => simp [P2]
  | succ k ih =>
    have hstep : P2 (k + 1) - P2 k = X ^ (k + 2) * P2 (k + 1) := by
      have hg : geom (k + 2) - 1 = X ^ (k + 2) * geom (k + 2) :=
        geom_sub_one (k + 2) (by omega)
      rw [P2_succ]
      calc P2 k * geom (k + 2) - P2 k = P2 k * (geom (k + 2) - 1) := by ring
        _ = P2 k * (X ^ (k + 2) * geom (k + 2)) := by rw [hg]
        _ = X ^ (k + 2) * (P2 k * geom (k + 2)) := by ring
    rw [Finset.sum_range_succ, ← ih]
    have hrexp : P2 (k + 1) - 1 = (P2 k - 1) + (P2 (k + 1) - P2 k) := by abel
    rw [hrexp, hstep]

/-- One-step difference of `P2`. -/
lemma P2_succ_sub (t : ℕ) : P2 (t + 1) - P2 t = X ^ (t + 2) * P2 (t + 1) := by
  have hg : geom (t + 2) - 1 = X ^ (t + 2) * geom (t + 2) := geom_sub_one (t + 2) (by omega)
  rw [P2_succ]
  calc P2 t * geom (t + 2) - P2 t = P2 t * (geom (t + 2) - 1) := by ring
    _ = P2 t * (X ^ (t + 2) * geom (t + 2)) := by rw [hg]
    _ = X ^ (t + 2) * (P2 t * geom (t + 2)) := by ring

/-- Multiplying by `X ^ m` preserves the coefficientwise order. -/
lemma coeff_Xpow_mul_le {A B : PowerSeries ℤ} {m r : ℕ}
    (hAB : ∀ i, coeff i A ≤ coeff i B) : coeff r (X ^ m * A) ≤ coeff r (X ^ m * B) := by
  rw [coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases hr : m ≤ r
  · rw [if_pos hr, if_pos hr]; exact hAB (r - m)
  · rw [if_neg hr, if_neg hr]

/-- Shifted telescoping sum: `∑_{s<k} X^(s+3) * P2 (s+2) = P2 (k+1) - P2 1`. -/
lemma sum_X_pow_P2_shift (k : ℕ) :
    ∑ s ∈ range k, X ^ (s + 3) * P2 (s + 2) = P2 (k + 1) - P2 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : X ^ (k + 3) * P2 (k + 2) = P2 (k + 2) - P2 (k + 1) := by
      have hg : geom (k + 3) - 1 = X ^ (k + 3) * geom (k + 3) :=
        geom_sub_one (k + 3) (by omega)
      have hP : P2 (k + 2) = P2 (k + 1) * geom (k + 3) := P2_succ (k + 1)
      calc X ^ (k + 3) * P2 (k + 2)
          = X ^ (k + 3) * (P2 (k + 1) * geom (k + 3)) := by rw [hP]
        _ = P2 (k + 1) * (X ^ (k + 3) * geom (k + 3)) := by ring
        _ = P2 (k + 1) * (geom (k + 3) - 1) := by rw [← hg]
        _ = P2 (k + 1) * geom (k + 3) - P2 (k + 1) := by ring
        _ = P2 (k + 2) - P2 (k + 1) := by rw [← hP]
    rw [Finset.sum_range_succ, ih, hstep]
    abel

/-- `coeff` of a finite sum of power series. -/
lemma coeff_sum_finset {s : Finset ℕ} {f : ℕ → PowerSeries ℤ} (r : ℕ) :
    coeff r (∑ i ∈ s, f i) = ∑ i ∈ s, coeff r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have : coeff r (f a + ∑ i ∈ s, f i)
        = coeff r (f a) + coeff r (∑ i ∈ s, f i) := rfl
    rw [this, ih]

/-- `coeff r (X * (P2 k - 1)) ≤ coeff r (P2 (k + 1))`. -/
lemma coeff_X_mul_P2_sub_one_le (k r : ℕ) :
    coeff r (X * (P2 k - 1)) ≤ coeff r (P2 (k + 1)) := by
  have hX : X * (P2 k - 1) = ∑ s ∈ range k, X ^ (s + 3) * P2 (s + 1) := by
    rw [P2_sub_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hp : (X : PowerSeries ℤ) ^ (s + 3) = X * X ^ (s + 2) := by
      rw [show s + 3 = s + 2 + 1 from by omega, pow_succ']
    rw [hp]; ring
  rw [hX, coeff_sum_finset]
  have hbound : ∑ s ∈ range k, coeff r (X ^ (s + 3) * P2 (s + 1))
      ≤ ∑ s ∈ range k, coeff r (X ^ (s + 3) * P2 (s + 2)) :=
    Finset.sum_le_sum fun s _ => coeff_Xpow_mul_le (fun i => coeff_P2_succ_le (s + 1) i)
  have hsum : ∑ s ∈ range k, coeff r (X ^ (s + 3) * P2 (s + 2)) = coeff r (P2 (k + 1) - P2 1) := by
    rw [← coeff_sum_finset, sum_X_pow_P2_shift]
  have hlast : coeff r (P2 (k + 1) - P2 1) ≤ coeff r (P2 (k + 1)) := by
    have e : coeff r (P2 (k + 1) - P2 1) = coeff r (P2 (k + 1)) - coeff r (P2 1) := rfl
    rw [e]
    have hP21 : P2 1 = geom 2 := by simp [P2]
    have hge : 0 ≤ coeff r (P2 1) := by rw [hP21]; exact geom_coeff_nonneg 2 r
    omega
  linarith

/-- Right-multiplying a coefficientwise inequality by a non-negative series preserves `≤`. -/
lemma coeff_mul_le_of_le {A B C : PowerSeries ℤ} (hAB : ∀ i, coeff i A ≤ coeff i B)
    (hC : ∀ j, 0 ≤ coeff j C) (r : ℕ) : coeff r (A * C) ≤ coeff r (B * C) := by
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hAB x.1) (hC x.2)

/-- `coeff r (X * U k) ≤ coeff r (U (k+1)) + coeff r (X * Ev k)`. -/
lemma coeff_X_mul_U_le (k r : ℕ) :
    coeff r (X * U k) ≤ coeff r (U (k + 1)) + coeff r (X * Ev k) := by
  have hU : X * U k = X * (P2 k - 1) * Ev k + X * Ev k := by
    rw [U_eq_P2_mul_Ev]; ring
  have hsp : coeff r (X * (P2 k - 1) * Ev k + X * Ev k)
      = coeff r (X * (P2 k - 1) * Ev k) + coeff r (X * Ev k) := rfl
  have h1 : coeff r (X * (P2 k - 1) * Ev k) ≤ coeff r (P2 (k + 1) * Ev k) := by
    have : X * (P2 k - 1) * Ev k = (X * (P2 k - 1)) * Ev k := by ring
    rw [this]
    exact coeff_mul_le_of_le (fun i => coeff_X_mul_P2_sub_one_le k i)
      (fun j => coeff_Ev_nonneg k j) r
  have h2 : coeff r (P2 (k + 1) * Ev k) ≤ coeff r (P2 (k + 1) * Ev (k + 1)) := by
    have e1 : P2 (k + 1) * Ev k = Ev k * P2 (k + 1) := by ring
    have e2 : P2 (k + 1) * Ev (k + 1) = Ev (k + 1) * P2 (k + 1) := by ring
    rw [e1, e2]
    exact coeff_mul_le_of_le (fun i => coeff_Ev_succ_le k i)
      (fun j => coeff_P2_nonneg (k + 1) j) r
  have h3 : coeff r (P2 (k + 1) * Ev (k + 1)) = coeff r (U (k + 1)) := by
    rw [← U_eq_P2_mul_Ev]
  have hle : coeff r (X * (P2 k - 1) * Ev k) ≤ coeff r (U (k + 1)) :=
    le_trans h1 (le_trans h2 (le_of_eq h3))
  rw [hU, hsp]
  linarith

/-- Difference decomposition: `U (j+1) - U j = X^(j+2)*U(j+1) + X^(2j+2)*(U j * geom(2j+2))`. -/
lemma U_succ_sub (j : ℕ) : U (j + 1) - U j
    = X ^ (j + 2) * U (j + 1) + X ^ (2 * j + 2) * (U j * geom (2 * j + 2)) := by
  have h1 : X ^ (j + 2) * geom (j + 2) = geom (j + 2) - 1 :=
    (geom_sub_one (j + 2) (by omega)).symm
  have h2 : X ^ (2 * j + 2) * geom (2 * j + 2) = geom (2 * j + 2) - 1 :=
    (geom_sub_one (2 * j + 2) (by omega)).symm
  have t1 : X ^ (j + 2) * U (j + 1) = U j * geom (2 * j + 2) * (geom (j + 2) - 1) := by
    have e : X ^ (j + 2) * U (j + 1)
        = U j * geom (2 * j + 2) * (X ^ (j + 2) * geom (j + 2)) := by rw [U_succ]; ring
    rw [e, h1]
  have t2 : X ^ (2 * j + 2) * (U j * geom (2 * j + 2)) = U j * (geom (2 * j + 2) - 1) := by
    have e : X ^ (2 * j + 2) * (U j * geom (2 * j + 2))
        = U j * (X ^ (2 * j + 2) * geom (2 * j + 2)) := by ring
    rw [e, h2]
  rw [t1, t2, U_succ]
  ring

/-- If `W = geom 2 * Y` with non-negative coefficients in `Y`, then shifting the index down by
two does not increase coefficients: `coeff (n-2) W ≤ coeff n W` for `n ≥ 2`. -/
lemma coeff_sub_two_le_of_geom2 {W Y : PowerSeries ℤ} (hW : W = geom 2 * Y)
    (hY : ∀ i, 0 ≤ coeff i Y) (n : ℕ) (hn : 2 ≤ n) : coeff (n - 2) W ≤ coeff n W := by
  have hg2 : geom 2 = 1 + X ^ 2 * geom 2 := geom_eq 2 (by omega)
  have hrel : W = Y + X ^ 2 * (geom 2 * Y) := by
    rw [hW]
    conv_lhs => rw [hg2]
    ring
  have hc1 : coeff n W = coeff n Y + coeff (n - 2) W := by
    have e1 : coeff n W = coeff n (Y + X ^ 2 * (geom 2 * Y)) := by rw [hrel]
    have e2 : coeff n (Y + X ^ 2 * (geom 2 * Y))
        = coeff n Y + coeff n (X ^ 2 * (geom 2 * Y)) := rfl
    have e3 : coeff n (X ^ 2 * (geom 2 * Y)) = coeff (n - 2) (geom 2 * Y) := by
      rw [coeff_X_pow_mul', if_pos hn]
    have e4 : coeff (n - 2) (geom 2 * Y) = coeff (n - 2) W := by rw [← hW]
    rw [e1, e2, e3, e4]
  linarith [hY n]

/-- For `k ≥ 1`, `P2 k` is divisible by `geom 2` with a non-negative quotient. -/
lemma geom2_dvd_P2 (t : ℕ) : ∃ Z, P2 (t + 1) = geom 2 * Z ∧ ∀ r, 0 ≤ coeff r Z := by
  induction t with
  | zero =>
    refine ⟨1, ?_, fun _ => by simp; split <;> omega⟩
    have hp1 : P2 1 = geom 2 := by simp [P2]
    rw [hp1]; ring
  | succ t ih =>
    obtain ⟨Z, hZ, hZn⟩ := ih
    refine ⟨Z * geom (t + 3), ?_, fun r => coeff_mul_nonneg hZn (geom_coeff_nonneg (t + 3)) r⟩
    have hp : P2 (t + 1 + 1) = P2 (t + 1) * geom (t + 1 + 2) := P2_succ (t + 1)
    have hnorm : (t + 1 + 2 : ℕ) = t + 3 := by omega
    rw [hp, hZ, hnorm]
    ring

/-- `X ^ (j+2) * U (j+1)` is divisible by `geom 2` with a non-negative quotient. -/
lemma exists_geom2_factor_Xpow_U (j : ℕ) :
    ∃ Y, X ^ (j + 2) * U (j + 1) = geom 2 * Y ∧ ∀ r, 0 ≤ coeff r Y := by
  obtain ⟨Z, hZ, hZn⟩ := geom2_dvd_P2 j
  refine ⟨X ^ (j + 2) * (Z * Ev (j + 1)), ?_,
    fun r => coeff_Xpow_mul_nonneg (j + 2)
      (fun i => coeff_mul_nonneg hZn (fun k => coeff_Ev_nonneg (j + 1) k) i) r⟩
  rw [U_eq_P2_mul_Ev, hZ]; ring

/-- Coefficient shift-down bound for the `A`-term: `coeff (n-2)(X^(j+2) * U(j+1)) ≤ coeff n(...)`. -/
lemma coeff_Xpow_U_sub_two_le (j n : ℕ) (hn : 2 ≤ n) :
    coeff (n - 2) (X ^ (j + 2) * U (j + 1)) ≤ coeff n (X ^ (j + 2) * U (j + 1)) := by
  obtain ⟨Y, hY, hYn⟩ := exists_geom2_factor_Xpow_U j
  exact coeff_sub_two_le_of_geom2 hY hYn n hn

/-- For `j ≥ 1`, `U j` is divisible by `geom 2` with a non-negative quotient. -/
lemma exists_geom2_factor_U (j : ℕ) (hj : 1 ≤ j) :
    ∃ Z, U j = geom 2 * Z ∧ ∀ r, 0 ≤ coeff r Z := by
  obtain ⟨t, ht⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
  subst ht
  obtain ⟨Z, hZ, hZn⟩ := geom2_dvd_P2 t
  refine ⟨Z * Ev (t + 1), ?_, fun r => coeff_mul_nonneg hZn (fun k => coeff_Ev_nonneg (t + 1) k) r⟩
  rw [U_eq_P2_mul_Ev, hZ]; ring

/-- Coefficients of `X ^ m` are non-negative. -/
lemma coeff_Xpow_nonneg (m r : ℕ) : 0 ≤ coeff r (X ^ m : PowerSeries ℤ) := by
  have h1 : ∀ i, 0 ≤ coeff i (1 : PowerSeries ℤ) := fun _ => by simp; split <;> omega
  have h := coeff_Xpow_mul_nonneg m (h := 1) h1 r
  simpa using h

/-- `X ^ (2j+2) * (U j * geom (2j+2))` is divisible by `geom 2` with a non-negative quotient. -/
lemma exists_geom2_factor_Bterm (j : ℕ) :
    ∃ Y, X ^ (2 * j + 2) * (U j * geom (2 * j + 2)) = geom 2 * Y ∧ ∀ r, 0 ≤ coeff r Y := by
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    refine ⟨X ^ 2, ?_, fun r => coeff_Xpow_nonneg 2 r⟩
    simp [U]; ring
  · obtain ⟨Z, hZ, hZn⟩ := exists_geom2_factor_U j (by omega)
    refine ⟨X ^ (2 * j + 2) * (Z * geom (2 * j + 2)), ?_,
      fun r => coeff_Xpow_mul_nonneg (2 * j + 2)
        (fun i => coeff_mul_nonneg hZn (geom_coeff_nonneg (2 * j + 2)) i) r⟩
    rw [hZ]; ring

/-- Coefficient shift-down bound for the `B`-term. -/
lemma coeff_Bterm_sub_two_le (j n : ℕ) (hn : 2 ≤ n) :
    coeff (n - 2) (X ^ (2 * j + 2) * (U j * geom (2 * j + 2)))
      ≤ coeff n (X ^ (2 * j + 2) * (U j * geom (2 * j + 2))) := by
  obtain ⟨Y, hY, hYn⟩ := exists_geom2_factor_Bterm j
  exact coeff_sub_two_le_of_geom2 hY hYn n hn

/-- Coefficient form of the difference `U (j+1) - U j`: it splits into an `A`-term and a `B`-term. -/
lemma coeff_U_succ_sub (j n : ℕ) :
    coeff n (U (j + 1)) - coeff n (U j)
      = coeff n (X ^ (j + 2) * U (j + 1))
        + coeff n (X ^ (2 * j + 2) * (U j * geom (2 * j + 2))) := by
  have h1 : coeff n (U (j + 1) - U j) = coeff n (U (j + 1)) - coeff n (U j) := rfl
  have h2 : coeff n (X ^ (j + 2) * U (j + 1) + X ^ (2 * j + 2) * (U j * geom (2 * j + 2)))
      = coeff n (X ^ (j + 2) * U (j + 1))
        + coeff n (X ^ (2 * j + 2) * (U j * geom (2 * j + 2))) := rfl
  have h := congrArg (coeff n) (U_succ_sub j)
  rw [h1] at h; rw [h2] at h; exact h

/-- Truncation stability for `P`: coefficients below degree `n` are frozen once `k ≥ n`. -/
lemma P_coeff_stable (n t m : ℕ) (hm : m ≤ n) : coeff m (P (n + t)) = coeff m (P n) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [show n + (t + 1) = n + t + 1 from by omega, P_succ]
    exact (coeff_mul_geom_lt (by omega : 0 < n + t + 1) (by omega : m < n + t + 1)).trans ih

/-- Cleaner form: for `n ≤ t`, `coeff n (P t) = coeff n (P n)`. -/
lemma P_coeff_stable' (n t : ℕ) (ht : n ≤ t) : coeff n (P t) = coeff n (P n) := by
  obtain ⟨s, hs⟩ : ∃ s, t = n + s := ⟨t - n, by omega⟩
  subst hs
  exact P_coeff_stable n s n (by omega)

/-- `B k = P k * Ev k`. -/
lemma B_eq_P_mul_Ev (k : ℕ) : B k = P k * Ev k := by
  simp only [B, P, Ev]
  rw [Finset.prod_mul_distrib]

/-- Coefficientwise `geom 1 * Ev k ≤ P (2*k+1)` (Point 2 of the bridge). -/
lemma coeff_geom1_Ev_le_P (k r : ℕ) : coeff r (geom 1 * Ev k) ≤ coeff r (P (2 * k + 1)) := by
  induction k generalizing r with
  | zero =>
    have h : (geom 1 * Ev 0 : PowerSeries ℤ) = P 1 := by simp [Ev, P]
    rw [h]
  | succ k ih =>
    have hEv : Ev (k + 1) = Ev k * geom (2 * k + 2) := Ev_succ k
    have hP : P (2 * (k + 1) + 1) = (P (2 * k + 1) * geom (2 * k + 2)) * geom (2 * k + 3) := by
      have e1 : 2 * (k + 1) + 1 = 2 * k + 3 := by ring
      rw [e1, P_succ (2 * k + 2), P_succ (2 * k + 1)]
    have hL : (geom 1 * Ev (k + 1) : PowerSeries ℤ) = (geom 1 * Ev k) * geom (2 * k + 2) := by
      rw [hEv]; ring
    rw [hL, hP]
    have stepA : coeff r ((geom 1 * Ev k) * geom (2 * k + 2))
        ≤ coeff r ((P (2 * k + 1) * geom (2 * k + 2))) :=
      coeff_mul_le_of_le ih (fun j => geom_coeff_nonneg (2 * k + 2) j) r
    have stepB : coeff r ((P (2 * k + 1) * geom (2 * k + 2)))
        ≤ coeff r ((P (2 * k + 1) * geom (2 * k + 2)) * geom (2 * k + 3)) :=
      coeff_le_mul_geom
        (fun i => coeff_mul_nonneg (fun j => coeff_P_nonneg (2 * k + 1) j)
          (geom_coeff_nonneg (2 * k + 2)) i) (by omega) r
    linarith

/-- Auxiliary (re-indexed) form of Point 2b, proven by induction from the clean base `G * Ev 2 = P 5`. -/
lemma aux_g135_Ev_le_P (m r : ℕ) :
    coeff r (geom 1 * geom 3 * geom 5 * Ev (m + 2)) ≤ coeff r (P (2 * (m + 2) + 1)) := by
  induction m generalizing r with
  | zero =>
    have h : (geom 1 * geom 3 * geom 5 * Ev 2 : PowerSeries ℤ) = P 5 := by
      simp [Ev, P, Finset.prod_range_succ]
      ring
    rw [h]
  | succ m ih =>
    have hEv : Ev (m + 1 + 2) = Ev (m + 2) * geom (2 * (m + 2) + 2) := Ev_succ (m + 2)
    have hP : P (2 * (m + 1 + 2) + 1)
        = (P (2 * (m + 2) + 1) * geom (2 * (m + 2) + 2)) * geom (2 * (m + 2) + 3) := by
      have e : 2 * (m + 1 + 2) + 1 = 2 * (m + 2) + 3 := by ring
      rw [e, P_succ (2 * (m + 2) + 2), P_succ (2 * (m + 2) + 1)]
    have hL : (geom 1 * geom 3 * geom 5 * Ev (m + 1 + 2) : PowerSeries ℤ)
        = (geom 1 * geom 3 * geom 5 * Ev (m + 2)) * geom (2 * (m + 2) + 2) := by
      rw [hEv]; ring
    rw [hL, hP]
    have stepA : coeff r ((geom 1 * geom 3 * geom 5 * Ev (m + 2)) * geom (2 * (m + 2) + 2))
        ≤ coeff r ((P (2 * (m + 2) + 1) * geom (2 * (m + 2) + 2))) :=
      coeff_mul_le_of_le ih (fun j => geom_coeff_nonneg (2 * (m + 2) + 2) j) r
    have stepB : coeff r ((P (2 * (m + 2) + 1) * geom (2 * (m + 2) + 2)))
        ≤ coeff r ((P (2 * (m + 2) + 1) * geom (2 * (m + 2) + 2)) * geom (2 * (m + 2) + 3)) :=
      coeff_le_mul_geom
        (fun i => coeff_mul_nonneg (fun j => coeff_P_nonneg (2 * (m + 2) + 1) j)
          (geom_coeff_nonneg (2 * (m + 2) + 2)) i) (by omega) r
    linarith

/-- Point 2b: coefficientwise `geom 1 * geom 3 * geom 5 * Ev k ≤ P (2*k+1)` for `k ≥ 2`. -/
lemma coeff_geom135_Ev_le_P (k r : ℕ) (hk : 2 ≤ k) :
    coeff r (geom 1 * geom 3 * geom 5 * Ev k) ≤ coeff r (P (2 * k + 1)) := by
  obtain ⟨m, hm⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  subst hm
  exact aux_g135_Ev_le_P m r

/-- First-difference form: `coeff n ((1-X)*S) = coeff n S - coeff (n-1) S` for `n ≥ 1`. -/
lemma coeff_one_sub_X_mul (S : PowerSeries ℤ) (n : ℕ) (hn : 1 ≤ n) :
    coeff n ((1 - X) * S) = coeff n S - coeff (n - 1) S := by
  have h : (1 - X) * S = S - X * S := by ring
  rw [h]
  have e : coeff n (S - X * S) = coeff n S - coeff n (X * S) := rfl
  rw [e, show (X : PowerSeries ℤ) = X ^ 1 from (pow_one X).symm, coeff_X_pow_mul', if_pos hn]

/-- Cubic finite-difference: `coeff n ((1-X)^3 * S)` is the third difference of `coeff · S`, for `n ≥ 3`. -/
lemma coeff_cube_diff (S : PowerSeries ℤ) (n : ℕ) (hn : 3 ≤ n) :
    coeff n ((1 - X) ^ 3 * S)
      = coeff n S - 3 * coeff (n - 1) S + 3 * coeff (n - 2) S - coeff (n - 3) S := by
  have h1 : coeff n ((1-X)^3 * S) = coeff n ((1-X)^2 * S) - coeff (n-1) ((1-X)^2 * S) := by
    have e : (1-X:PowerSeries ℤ)^3 * S = (1-X) * ((1-X)^2 * S) := by ring
    rw [e, coeff_one_sub_X_mul ((1-X)^2 * S) n (by omega)]
  have h2 : coeff n ((1-X)^2 * S) = coeff n ((1-X)*S) - coeff (n-1) ((1-X)*S) := by
    have e : (1-X:PowerSeries ℤ)^2 * S = (1-X) * ((1-X)*S) := by ring
    rw [e, coeff_one_sub_X_mul ((1-X)*S) n (by omega)]
  have h3 : coeff (n-1) ((1-X)^2 * S)
      = coeff (n-1) ((1-X)*S) - coeff (n-2) ((1-X)*S) := by
    have e : (1-X:PowerSeries ℤ)^2 * S = (1-X) * ((1-X)*S) := by ring
    have h := coeff_one_sub_X_mul ((1-X)*S) (n-1) (by omega)
    rw [show (n-1)-1 = n-2 from by omega] at h
    rw [e]; exact h
  have h4 : coeff n ((1-X)*S) = coeff n S - coeff (n-1) S := coeff_one_sub_X_mul S n (by omega)
  have h5 : coeff (n-1) ((1-X)*S) = coeff (n-1) S - coeff (n-2) S := by
    have h := coeff_one_sub_X_mul S (n-1) (by omega)
    rw [show (n-1)-1 = n-2 from by omega] at h; exact h
  have h6 : coeff (n-2) ((1-X)*S) = coeff (n-2) S - coeff (n-3) S := by
    have h := coeff_one_sub_X_mul S (n-2) (by omega)
    rw [show (n-2)-1 = n-3 from by omega] at h; exact h
  rw [h1, h2, h3, h4, h5, h6]
  ring

/-- Convolution helper: if `coeff r A + 2 * coeff r G ≥ 0` pointwise and `C ≥ 0`, then
`coeff n (A*C) + 2 * coeff n (G*C) ≥ 0`. -/
lemma conv_add_nonneg {A G C : PowerSeries ℤ}
    (hAG : ∀ r, 0 ≤ coeff r A + 2 * coeff r G) (hC : ∀ j, 0 ≤ coeff j C) (n : ℕ) :
    0 ≤ coeff n (A * C) + 2 * coeff n (G * C) := by
  rw [coeff_mul, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun p _ => ?_
  have hid : coeff p.1 A * coeff p.2 C + 2 * (coeff p.1 G * coeff p.2 C)
      = (coeff p.1 A + 2 * coeff p.1 G) * coeff p.2 C := by ring
  rw [hid]; exact mul_nonneg (hAG p.1) (hC p.2)

/-! ### Computational DP layer (Step 3 helper)

We represent coefficient lists of `C * geom m1 * ... * gk` products by a linear dynamic
program: multiplying by `geom m` only adds, at position `r`, the sum of the already-known
values at positions `r - m, r - 2m, ...` (the "column sums" along residue classes mod `m`).
This keeps all `decide` checks linear instead of exponential. -/

/-- `lgetD n xs` reads position `n` of a coefficient list, returning `0` past the end. -/
def lgetD : ℕ → List ℤ → ℤ
  | 0, x :: _ => x
  | n + 1, _ :: t => lgetD n t
  | _, _ => 0

/-- `colSum m s q xs = ∑_{j<q} xs (s + j*m)`: the column sum of a residue class. -/
def colSum (m s : ℕ) : ℕ → List ℤ → ℤ
  | 0, _ => 0
  | q + 1, xs => colSum m s q xs + lgetD (s + q * m) xs

/-- One geometric-multiplication step on coefficient lists:
`(mulGeomList m xs)[r] = xs[r] + ∑_{1 ≤ j, jm ≤ r} xs[r - j*m]`.
Implemented by recursion over the output positions, keeping `xs` for lookups. -/
def mulGeomListGo (m : ℕ) (xs : List ℤ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | off, _ :: t =>
      (lgetD off xs + colSum m (off % m) (off / m) xs) :: mulGeomListGo m xs (off + 1) t

def mulGeomList (m : ℕ) (xs : List ℤ) : List ℤ := mulGeomListGo m xs 0 xs

lemma lgetD_nil (n : ℕ) : lgetD n ([] : List ℤ) = 0 := by
  cases n with
  | zero => rfl
  | succ n => show lgetD (n + 1) [] = 0; rfl

lemma lgetD_mulGeomListGo (m : ℕ) (xs : List ℤ) : ∀ (off : ℕ) (t : List ℤ) (r : ℕ),
    lgetD r (mulGeomListGo m xs off t) =
      if r < t.length then lgetD (off + r) xs + colSum m ((off + r) % m) ((off + r) / m) xs else 0 := by
  intro off t
  induction t generalizing off with
  | nil => intro r; simp [mulGeomListGo, lgetD_nil]
  | cons x t' ih =>
    intro r
    cases r with
    | zero => simp [mulGeomListGo, lgetD]
    | succ r =>
      have h := ih (off + 1) r
      simp [mulGeomListGo, lgetD] at h ⊢
      have e1 : off + (r + 1) = off + 1 + r := by omega
      simp only [e1]
      exact h

lemma length_mulGeomListGo (m : ℕ) (xs : List ℤ) : ∀ (off : ℕ) (t : List ℤ),
    (mulGeomListGo m xs off t).length = t.length := by
  intro off t
  induction t generalizing off with
  | nil => rfl
  | cons x t' ih => simp [mulGeomListGo, ih]

lemma length_mulGeomList (m : ℕ) (xs : List ℤ) : (mulGeomList m xs).length = xs.length :=
  length_mulGeomListGo m xs 0 xs

/-- Subtraction identities for the DP index arithmetic. -/
lemma sub_div_self (m r : ℕ) (hm : 0 < m) (h : m ≤ r) : (r - m) / m = r / m - 1 := by
  have h2 : (r - m) + 1 * m = r := by rw [Nat.one_mul]; exact Nat.sub_add_cancel h
  have h3 : ((r - m) + 1 * m) / m = (r - m) / m + 1 := Nat.add_mul_div_right _ _ hm
  have e1 : r / m = (r - m) / m + 1 := by rw [← h3, h2]
  rw [e1]
  exact (Nat.add_sub_cancel _ _).symm

lemma sub_mod_self (m r : ℕ) (h : m ≤ r) : (r - m) % m = r % m := by
  have e1 : r % m = ((r - m) + m) % m := by rw [Nat.sub_add_cancel h]
  rw [e1, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]

/-- Series-level recurrence behind the DP (ite form), via `geom m = 1 + X^m * geom m`. -/
lemma coeff_mul_geom_ite (Q : PowerSeries ℤ) (m r : ℕ) (hm : 0 < m) :
    coeff r (Q * geom m) = coeff r Q + if m ≤ r then coeff (r - m) (Q * geom m) else 0 := by
  have e : Q * geom m = Q + X ^ m * (Q * geom m) := by
    conv_lhs => rw [geom_eq m hm]
    ring
  conv_lhs => rw [e]
  have hsplit : coeff r (Q + X ^ m * (Q * geom m))
      = coeff r Q + coeff r (X ^ m * (Q * geom m)) := rfl
  rw [hsplit]
  congr 1
  exact PowerSeries.coeff_X_pow_mul' (Q * geom m) m r

/-- Series-level recurrence behind the DP: multiplying by `geom m` adds a shifted copy. -/
lemma coeff_mul_geom_add (Q : PowerSeries ℤ) (m r : ℕ) (hm : 0 < m) :
    coeff (r + m) (Q * geom m) = coeff (r + m) Q + coeff r (Q * geom m) := by
  rw [coeff_mul_geom_ite Q m (r + m) hm, if_pos (by omega : m ≤ r + m), Nat.add_sub_cancel]

lemma coeff_mul_geom_rec (Q : PowerSeries ℤ) (m r : ℕ) (hm : 0 < m) (h : m ≤ r) :
    coeff r (Q * geom m) = coeff r Q + coeff (r - m) (Q * geom m) := by
  rw [coeff_mul_geom_ite Q m r hm, if_pos h]

lemma lgetD_mulGeomList (m : ℕ) (xs : List ℤ) (r : ℕ) :
    lgetD r (mulGeomList m xs) =
      if r < xs.length then lgetD r xs + colSum m (r % m) (r / m) xs else 0 := by
  have h := lgetD_mulGeomListGo m xs 0 xs r
  simp only [mulGeomList, Nat.zero_add] at h ⊢
  exact h

/-- Unfolding identity for column sums: peeling one term off the top of a column. -/
lemma colSum_decomp (m : ℕ) (hm : 0 < m) (r : ℕ) (h : m ≤ r) (xs : List ℤ) :
    colSum m (r % m) (r / m) xs = lgetD (r - m) xs + colSum m ((r - m) % m) ((r - m) / m) xs := by
  rw [sub_mod_self m r h, sub_div_self m r hm h]
  have hq : 1 ≤ r / m := by
    rw [Nat.le_div_iff_mul_le hm]
    simpa using h
  obtain ⟨q', hq'⟩ : ∃ q', r / m = q' + 1 := ⟨r / m - 1, by omega⟩
  rw [hq', Nat.add_sub_cancel]
  have hd : colSum m (r % m) (q' + 1) xs = colSum m (r % m) q' xs + lgetD ((r % m) + q' * m) xs := rfl
  rw [hd]
  have hi : (r % m) + q' * m = r - m := by
    have hmd := Nat.mod_add_div r m
    rw [hq'] at hmd
    have e2 : m * (q' + 1) = q' * m + m := by ring
    rw [e2] at hmd
    omega
  rw [hi]
  exact add_comm _ _

/-- **Soundness of the DP step.** If `xs` lists the coefficients of `Q` up to index
`xs.length - 1`, then `mulGeomList m xs` lists those of `Q * geom m` on the same range. -/
lemma mulGeomList_sound (m : ℕ) (hm : 0 < m) (Q : PowerSeries ℤ) (xs : List ℤ)
    (hag : ∀ j, j < xs.length → lgetD j xs = coeff j Q) :
    ∀ r, r < xs.length → lgetD r (mulGeomList m xs) = coeff r (Q * geom m) := by
  intro r
  refine Nat.strong_induction_on r ?_
  intro k ih hr
  have key1 : lgetD k (mulGeomList m xs) = coeff k Q + colSum m (k % m) (k / m) xs := by
    rw [lgetD_mulGeomList, if_pos hr, hag k hr]
  by_cases hcase : m ≤ k
  · have key2 : lgetD (k - m) (mulGeomList m xs)
        = coeff (k - m) Q + colSum m ((k - m) % m) ((k - m) / m) xs := by
      rw [lgetD_mulGeomList, if_pos (by omega : k - m < xs.length),
        hag (k - m) (by omega)]
    have key3 := colSum_decomp m hm k hcase xs
    have ih' := ih (k - m) (by omega) (by omega)
    have key6 : lgetD (k - m) xs + colSum m ((k - m) % m) ((k - m) / m) xs
        = coeff (k - m) (Q * geom m) := by
      calc lgetD (k - m) xs + colSum m ((k - m) % m) ((k - m) / m) xs
          = coeff (k - m) Q + colSum m ((k - m) % m) ((k - m) / m) xs := by
            rw [hag (k - m) (by omega)]
        _ = lgetD (k - m) (mulGeomList m xs) := key2.symm
        _ = coeff (k - m) (Q * geom m) := ih'
    have key4 : lgetD k (mulGeomList m xs)
        = coeff k Q + (lgetD (k - m) xs + colSum m ((k - m) % m) ((k - m) / m) xs) := by
      rw [key1, key3]
    calc lgetD k (mulGeomList m xs)
        = coeff k Q + (lgetD (k - m) xs + colSum m ((k - m) % m) ((k - m) / m) xs) := key4
      _ = coeff k Q + coeff (k - m) (Q * geom m) := by rw [key6]
      _ = coeff k (Q * geom m) := (coeff_mul_geom_rec Q m k hm hcase).symm
  · have hq0 : k / m = 0 := Nat.div_eq_of_lt (by omega)
    have hc : colSum m (k % m) 0 xs = 0 := rfl
    calc lgetD k (mulGeomList m xs)
        = coeff k Q + colSum m (k % m) (k / m) xs := key1
      _ = coeff k Q + 0 := by rw [hq0, hc]
      _ = coeff k Q + (if m ≤ k then coeff (k - m) (Q * geom m) else 0) := by
          rw [if_neg hcase]
      _ = coeff k (Q * geom m) := (coeff_mul_geom_ite Q m k hm).symm

-- ==== Fast certificate machinery for cube_diff_P_ge ====

def cd_zipSub : List ℤ → List ℤ → List ℤ
  | x :: xs, y :: ys => (x - y) :: cd_zipSub xs ys
  | _, _ => []

def cd_subShift (m : ℕ) (ys : List ℤ) : List ℤ :=
  cd_zipSub ys (List.replicate m 0 ++ ys)

def cd_polySubShift (m : ℕ) (xs : List ℤ) : List ℤ :=
  cd_zipSub (xs ++ List.replicate m 0) (List.replicate m 0 ++ xs)

def cd_checkStep26 : List ℤ → List (ℕ × List ℤ) → Option (List ℤ)
  | xs, [] => some xs
  | xs, (m, ys) :: rest =>
    if cd_subShift m ys == xs && ys.length == 79 &&
        (List.range m).all (fun i => 0 ≤ lgetD (26 + i) ys) then
      cd_checkStep26 ys rest
    else none

def cd_ins (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: cd_ins x ys

def cd_sort : List ℕ → List ℕ
  | [] => []
  | x :: xs => cd_ins x (cd_sort xs)

def cd_F : PowerSeries ℤ :=
  (1 - 2 * X + 2 * X ^ 2 - X ^ 3) * geom 4 * geom 5 * geom 6

def cd_F7 : PowerSeries ℤ := cd_F * geom 7
def cd_H : PowerSeries ℤ := cd_F7 * geom 11

def cd_Rcoeffs : List ℤ := [1, -2, 1, 1, -1, 0, 0, 0, 1, -1, 0, 0, 1, -1, 0, 1, -1, 0, 1, -1, 1, -1, 0, 1, 0, -1, 0, 1, 0, -1, 1, -1, 1, 0, -1, 1, 0, -1, 1, 0, 0, -1, 1, 0, 0, 0, -1, 1, 1, -2, 1]
def cd_q0_146 : List ℤ := [1, -2, 2, -1] ++ List.replicate 142 0
def cd_f4_146 : List ℤ := [1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2, 2, -1, 1, -2]
def cd_f5_146 : List ℤ := [1, -2, 2, -1, 1, -1, 0, 1, 0, -1, 1, -1, 2, -2, 1, 0, 0, 0, 0, 0, 1, -2, 2, -1, 1, -1, 0, 1, 0, -1, 1, -1, 2, -2, 1, 0, 0, 0, 0, 0, 1, -2, 2, -1, 1, -1, 0, 1, 0, -1, 1, -1, 2, -2, 1, 0, 0, 0, 0, 0, 1, -2, 2, -1, 1, -1, 0, 1, 0, -1, 1, -1, 2, -2, 1, 0, 0, 0, 0, 0, 1, -2, 2, -1, 1, -1, 0, 1, 0, -1, 1, -1, 2, -2, 1, 0, 0, 0, 0, 0, 1, -2, 2, -1, 1, -1, 0, 1, 0, -1, 1, -1, 2, -2, 1, 0, 0, 0, 0, 0, 1, -2, 2, -1, 1, -1, 0, 1, 0, -1, 1, -1, 2, -2, 1, 0, 0, 0, 0, 0, 1, -2, 2, -1, 1, -1]
def cd_F_146 : List ℤ := [1, -2, 2, -1, 1, -1, 1, -1, 2, -2, 2, -2, 3, -3, 3, -2, 2, -2, 3, -3, 4, -4, 4, -3, 4, -4, 4, -3, 4, -4, 5, -5, 6, -5, 5, -4, 5, -5, 6, -5, 6, -6, 7, -6, 7, -6, 6, -5, 7, -7, 8, -7, 8, -7, 8, -7, 8, -7, 8, -7, 9, -9, 10, -8, 9, -8, 9, -8, 10, -9, 10, -9, 11, -10, 11, -9, 10, -9, 11, -10, 12, -11, 12, -10, 12, -11, 12, -10, 12, -11, 13, -12, 14, -12, 13, -11, 13, -12, 14, -12, 14, -13, 15, -13, 15, -13, 14, -12, 15, -14, 16, -14, 16, -14, 16, -14, 16, -14, 16, -14, 17, -16, 18, -15, 17, -15, 17, -15, 18, -16, 18, -16, 19, -17, 19, -16, 18, -16, 19, -17, 20, -18, 20, -17, 20, -18]
def cd_F7_146 : List ℤ := [1, -2, 2, -1, 1, -1, 1, 0, 0, 0, 1, -1, 2, -2, 3, -2, 2, -1, 2, -1, 2, -1, 2, -1, 3, -2, 3, -1, 3, -2, 4, -2, 4, -2, 4, -1, 3, -1, 4, -1, 4, -2, 6, -3, 6, -2, 5, -1, 5, -1, 5, -1, 6, -2, 7, -2, 7, -2, 7, -1, 7, -2, 8, -1, 7, -1, 8, -1, 8, -1, 9, -2, 10, -2, 10, -1, 9, 0, 9, 0, 10, -1, 11, -1, 12, -2, 12, 0, 11, 0, 12, 0, 12, 0, 13, 0, 13, 0, 14, 0, 14, 0, 15, 0, 15, 1, 14, 2, 15, 1, 16, 1, 17, 0, 18, 1, 17, 2, 17, 3, 17, 2, 19, 2, 19, 2, 20, 2, 20, 3, 20, 3, 21, 3, 21, 4, 21, 4, 22, 4, 23, 3, 24, 4, 24, 4]
def cd_H_97 : List ℤ := [1, -2, 2, -1, 1, -1, 1, 0, 0, 0, 1, 0, 0, 0, 2, -1, 1, 0, 2, -1, 2, 0, 2, -1, 3, 0, 2, 0, 3, 0, 3, 0, 4, 0, 3, 2, 3, 1, 4, 2, 4, 1, 6, 1, 6, 1, 7, 2, 6, 3, 7, 3, 7, 4, 8, 4, 8, 5, 9, 5, 10, 5, 11, 6, 11, 7, 12, 7, 13, 8, 14, 8, 15, 9, 16, 10, 16, 12, 16, 13, 18, 13, 19, 14, 21, 14, 22, 16, 23, 16, 25, 18, 25, 19, 27, 21, 27]
def cd_g1_26 : List ℤ := List.replicate 26 1
def cd_g13_26 : List ℤ := [1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9]
def cd_g135_26 : List ℤ := [1, 1, 1, 2, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 20, 22, 23, 25, 27, 29]
def cd_prev38_79 : List ℤ := [1, -2, 2, -1, 1, -1, 2, -2, 3, -2, 3, -2, 5, -4, 7, -3, 7, -3, 11, -5, 15, -4, 17, -2, 24, -4, 32, 1, 38, 5, 53, 7, 70, 18, 86, 33, 115, 45, 152, 73, 192, 108, 254, 149, 331, 216, 420, 304, 550, 406, 714, 560, 910, 757, 1179, 1001, 1518, 1336, 1934, 1767, 2485, 2299, 3179, 3012, 4033, 3914, 5141, 5039, 6531, 6495, 8250, 8332, 10440, 10614, 13171, 13527, 16544, 17164, 20792]
def cd_F39_79 : List ℤ := [1, -2, 2, -1, 1, -1, 2, -2, 3, -2, 3, -2, 5, -4, 7, -3, 7, -3, 11, -5, 15, -4, 17, -2, 24, -4, 32, 1, 38, 5, 53, 7, 70, 18, 86, 33, 115, 45, 152, 74, 190, 110, 253, 150, 330, 218, 418, 307, 548, 409, 712, 565, 906, 764, 1176, 1008, 1515, 1347, 1929, 1782, 2481, 2316, 3177, 3036, 4029, 3946, 5142, 5077, 6536, 6548, 8257, 8402, 10458, 10700, 13204, 13642, 16589, 17316, 20866]

def cd_msPrefix : List ℕ :=
  [9, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37,
   6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38]

def cd_msPrefixChain : List (ℕ × List ℤ) := [
  (9, [1, -2, 2, -1, 1, -1, 1, 0, 0, 1, -1, 2, -1, 1, 1, 0, 1, 0, 3, -2, 4, -1, 3, 0, 3, 1, 2, 3, 1, 4, 2, 3, 4, 3, 4, 4, 6, 2, 8, 4, 7, 5, 9, 5, 10, 7, 9, 10, 10, 10, 12, 12, 12, 14, 15, 13, 18, 15, 19, 17, 22, 17, 25, 21, 24, 25, 27, 26, 30, 30, 31, 33, 36, 33, 41, 37, 42, 42, 46]),
  (13, [1, -2, 2, -1, 1, -1, 1, 0, 0, 1, -1, 2, -1, 2, -1, 2, 0, 1, 2, -1, 4, -1, 4, -1, 5, 0, 4, 2, 3, 4, 3, 5, 3, 7, 3, 8, 5, 7, 8, 8, 9, 8, 13, 8, 15, 10, 16, 13, 18, 15, 19, 20, 20, 23, 23, 26, 26, 30, 29, 33, 35, 35, 40, 40, 44, 45, 50, 49, 56, 56, 61, 62, 69, 68, 76, 77, 82, 86, 91]),
  (15, [1, -2, 2, -1, 1, -1, 1, 0, 0, 1, -1, 2, -1, 2, -1, 3, -2, 3, 1, 0, 3, 0, 4, -1, 6, -1, 6, 1, 5, 3, 6, 3, 6, 8, 3, 11, 5, 11, 7, 14, 8, 14, 14, 13, 18, 16, 19, 19, 26, 18, 30, 25, 31, 30, 37, 34, 40, 44, 42, 51, 51, 54, 59, 66, 62, 75, 75, 80, 86, 93, 95, 102, 113, 110, 127, 128, 136, 145, 157]),
  (17, [1, -2, 2, -1, 1, -1, 1, 0, 0, 1, -1, 2, -1, 2, -1, 3, -2, 4, -1, 2, 2, 1, 3, 0, 6, -1, 7, 0, 7, 2, 8, 2, 9, 6, 7, 10, 7, 13, 8, 17, 8, 20, 13, 20, 18, 23, 21, 27, 28, 27, 36, 32, 41, 37, 50, 42, 57, 52, 62, 64, 71, 72, 82, 87, 89, 103, 102, 116, 118, 134, 132, 152, 155, 167, 179, 190, 200, 216, 229]),
  (19, [1, -2, 2, -1, 1, -1, 1, 0, 0, 1, -1, 2, -1, 2, -1, 3, -2, 4, -1, 3, 0, 3, 2, 1, 5, 0, 7, 0, 8, 1, 10, 1, 11, 5, 10, 8, 11, 12, 11, 17, 11, 22, 14, 25, 18, 30, 21, 35, 29, 37, 37, 43, 46, 47, 58, 53, 69, 63, 79, 75, 93, 86, 107, 105, 119, 124, 137, 145, 155, 171, 175, 198, 202, 225, 232, 259, 263, 295, 304]),
  (21, [1, -2, 2, -1, 1, -1, 1, 0, 0, 1, -1, 2, -1, 2, -1, 3, -2, 4, -1, 3, 0, 4, 0, 3, 4, 1, 6, 1, 8, 1, 11, 0, 13, 4, 12, 7, 14, 10, 15, 16, 14, 22, 18, 25, 21, 34, 22, 41, 30, 45, 38, 54, 46, 60, 62, 65, 76, 77, 89, 90, 109, 100, 129, 123, 144, 145, 171, 167, 196, 201, 220, 236, 256, 271, 292, 321, 328, 371, 381]),
  (23, [1, -2, 2, -1, 1, -1, 1, 0, 0, 1, -1, 2, -1, 2, -1, 3, -2, 4, -1, 3, 0, 4, 0, 4, 2, 3, 5, 2, 7, 2, 11, 0, 14, 3, 14, 6, 16, 9, 18, 14, 18, 21, 21, 25, 25, 34, 26, 43, 33, 50, 40, 61, 48, 71, 62, 79, 79, 91, 95, 106, 118, 118, 143, 141, 165, 166, 196, 192, 230, 227, 263, 269, 306, 311, 353, 369, 399, 433, 460]),
  (25, [1, -2, 2, -1, 1, -1, 1, 0, 0, 1, -1, 2, -1, 2, -1, 3, -2, 4, -1, 3, 0, 4, 0, 4, 2, 4, 3, 4, 6, 3, 10, 1, 14, 3, 15, 5, 18, 8, 20, 13, 21, 19, 25, 24, 28, 34, 30, 43, 37, 52, 44, 64, 52, 77, 65, 89, 80, 105, 98, 121, 123, 136, 151, 161, 178, 187, 215, 217, 254, 255, 297, 299, 349, 348, 405, 413, 463, 485, 537]),
  (27, [1, -2, 2, -1, 1, -1, 1, 0, 0, 1, -1, 2, -1, 2, -1, 3, -2, 4, -1, 3, 0, 4, 0, 4, 2, 4, 3, 5, 4, 5, 9, 2, 13, 4, 15, 5, 19, 7, 22, 12, 23, 18, 28, 22, 32, 33, 33, 43, 41, 52, 48, 66, 56, 80, 70, 93, 85, 114, 100, 134, 127, 151, 156, 180, 185, 209, 227, 240, 272, 283, 319, 331, 382, 381, 448, 454, 515, 533, 603]),
  (29, [1, -2, 2, -1, 1, -1, 1, 0, 0, 1, -1, 2, -1, 2, -1, 3, -2, 4, -1, 3, 0, 4, 0, 4, 2, 4, 3, 5, 4, 6, 7, 4, 12, 5, 14, 6, 19, 7, 23, 11, 25, 17, 30, 21, 35, 31, 37, 42, 44, 52, 52, 66, 60, 82, 74, 96, 90, 118, 106, 141, 131, 163, 161, 194, 191, 228, 234, 263, 283, 308, 336, 361, 403, 416, 479, 491, 557, 577, 655]),
  (31, [1, -2, 2, -1, 1, -1, 1, 0, 0, 1, -1, 2, -1, 2, -1, 3, -2, 4, -1, 3, 0, 4, 0, 4, 2, 4, 3, 5, 4, 6, 7, 5, 10, 7, 13, 7, 18, 8, 23, 11, 26, 16, 32, 20, 37, 30, 40, 40, 48, 51, 55, 66, 64, 82, 78, 98, 94, 121, 111, 145, 137, 170, 166, 204, 198, 241, 241, 281, 291, 331, 347, 387, 419, 448, 499, 528, 587, 617, 695]),
  (33, [1, -2, 2, -1, 1, -1, 1, 0, 0, 1, -1, 2, -1, 2, -1, 3, -2, 4, -1, 3, 0, 4, 0, 4, 2, 4, 3, 5, 4, 6, 7, 5, 10, 8, 11, 9, 17, 9, 22, 12, 26, 16, 33, 19, 39, 29, 42, 39, 51, 49, 59, 65, 67, 82, 82, 98, 98, 123, 115, 148, 142, 174, 172, 211, 203, 251, 249, 292, 300, 348, 356, 409, 431, 474, 515, 561, 606, 656, 724]),
  (35, [1, -2, 2, -1, 1, -1, 1, 0, 0, 1, -1, 2, -1, 2, -1, 3, -2, 4, -1, 3, 0, 4, 0, 4, 2, 4, 3, 5, 4, 6, 7, 5, 10, 8, 11, 10, 15, 11, 21, 13, 25, 17, 33, 19, 40, 28, 44, 38, 53, 48, 62, 63, 71, 81, 85, 98, 102, 123, 119, 150, 146, 177, 177, 215, 209, 258, 254, 302, 308, 359, 366, 424, 442, 495, 528, 586, 623, 689, 743]),
  (37, [1, -2, 2, -1, 1, -1, 1, 0, 0, 1, -1, 2, -1, 2, -1, 3, -2, 4, -1, 3, 0, 4, 0, 4, 2, 4, 3, 5, 4, 6, 7, 5, 10, 8, 11, 10, 15, 12, 19, 15, 24, 18, 32, 20, 40, 28, 45, 37, 55, 47, 64, 62, 74, 79, 89, 97, 105, 123, 123, 150, 150, 179, 181, 218, 214, 262, 260, 309, 313, 369, 374, 435, 452, 510, 540, 605, 638, 713, 761]),
  (6, [1, -2, 2, -1, 1, -1, 2, -2, 2, 0, 0, 1, 1, 0, 1, 3, -2, 5, 0, 3, 1, 7, -2, 9, 2, 7, 4, 12, 2, 15, 9, 12, 14, 20, 13, 25, 24, 24, 33, 35, 37, 43, 56, 44, 73, 63, 82, 80, 111, 91, 137, 125, 156, 159, 200, 188, 242, 248, 279, 309, 350, 367, 423, 466, 493, 571, 610, 676, 736, 835, 867, 1006, 1062, 1186, 1276, 1440, 1505, 1719, 1823]),
  (8, [1, -2, 2, -1, 1, -1, 2, -2, 3, -2, 2, 0, 2, -1, 3, 1, 1, 3, 2, 3, 3, 6, 1, 10, 3, 10, 6, 15, 5, 21, 10, 22, 17, 30, 19, 40, 29, 45, 43, 57, 54, 73, 75, 84, 102, 108, 125, 137, 165, 164, 212, 209, 258, 267, 325, 325, 407, 412, 491, 518, 608, 634, 748, 791, 900, 983, 1101, 1194, 1344, 1469, 1615, 1797, 1962, 2169, 2377, 2634, 2849, 3188, 3438]),
  (10, [1, -2, 2, -1, 1, -1, 2, -2, 3, -2, 3, -2, 4, -2, 4, 0, 3, 1, 5, 1, 6, 4, 5, 8, 7, 10, 9, 16, 10, 22, 16, 26, 22, 38, 26, 50, 38, 61, 53, 79, 70, 99, 97, 122, 128, 158, 163, 198, 218, 243, 282, 308, 355, 389, 453, 483, 570, 610, 709, 761, 890, 942, 1103, 1180, 1353, 1466, 1671, 1804, 2053, 2230, 2505, 2739, 3065, 3349, 3730, 4100, 4520, 4992, 5491]),
  (12, [1, -2, 2, -1, 1, -1, 2, -2, 3, -2, 3, -2, 5, -4, 6, -1, 4, 0, 7, -1, 9, 2, 8, 6, 12, 6, 15, 15, 14, 22, 23, 25, 31, 40, 34, 56, 50, 67, 68, 94, 84, 121, 120, 147, 159, 198, 197, 254, 268, 310, 350, 402, 439, 510, 573, 630, 729, 808, 906, 1015, 1158, 1252, 1453, 1582, 1792, 1976, 2244, 2434, 2782, 3038, 3411, 3754, 4223, 4601, 5183, 5682, 6312, 6968, 7735]),
  (14, [1, -2, 2, -1, 1, -1, 2, -2, 3, -2, 3, -2, 5, -4, 7, -3, 6, -1, 8, -2, 11, 0, 11, 4, 15, 4, 20, 11, 21, 19, 29, 24, 39, 38, 45, 56, 61, 71, 83, 98, 104, 132, 141, 166, 188, 222, 236, 292, 313, 366, 411, 473, 522, 608, 677, 762, 870, 974, 1094, 1237, 1394, 1544, 1766, 1948, 2203, 2449, 2766, 3042, 3459, 3800, 4281, 4728, 5317, 5838, 6577, 7226, 8078, 8916, 9938]),
  (16, [1, -2, 2, -1, 1, -1, 2, -2, 3, -2, 3, -2, 5, -4, 7, -3, 7, -3, 10, -3, 12, -1, 13, 2, 18, 2, 23, 9, 26, 15, 36, 21, 46, 35, 55, 53, 73, 70, 96, 100, 122, 134, 164, 175, 214, 237, 272, 313, 359, 401, 466, 526, 595, 678, 773, 862, 992, 1108, 1258, 1412, 1608, 1781, 2038, 2261, 2562, 2850, 3232, 3568, 4054, 4478, 5054, 5590, 6309, 6946, 7835, 8638, 9686, 10697, 11976]),
  (18, [1, -2, 2, -1, 1, -1, 2, -2, 3, -2, 3, -2, 5, -4, 7, -3, 7, -3, 11, -5, 14, -2, 14, 1, 20, 0, 26, 7, 29, 13, 41, 17, 53, 32, 62, 50, 84, 65, 110, 98, 136, 135, 184, 175, 240, 244, 301, 326, 400, 418, 519, 558, 657, 728, 857, 927, 1102, 1206, 1394, 1547, 1792, 1956, 2278, 2505, 2863, 3176, 3632, 3986, 4573, 5036, 5711, 6318, 7166, 7873, 8937, 9844, 11080, 12244, 13768]),
  (20, [1, -2, 2, -1, 1, -1, 2, -2, 3, -2, 3, -2, 5, -4, 7, -3, 7, -3, 11, -5, 15, -4, 16, 0, 21, -1, 28, 5, 32, 11, 44, 15, 58, 28, 69, 47, 91, 62, 121, 93, 151, 131, 200, 175, 261, 243, 329, 331, 432, 429, 563, 573, 715, 756, 926, 974, 1193, 1268, 1515, 1640, 1943, 2087, 2478, 2680, 3124, 3419, 3961, 4317, 5005, 5465, 6274, 6891, 7881, 8629, 9863, 10818, 12273, 13512, 15283]),
  (22, [1, -2, 2, -1, 1, -1, 2, -2, 3, -2, 3, -2, 5, -4, 7, -3, 7, -3, 11, -5, 15, -4, 17, -2, 23, -2, 29, 4, 34, 9, 47, 13, 61, 26, 74, 43, 98, 59, 128, 90, 162, 126, 215, 171, 278, 241, 352, 329, 461, 433, 597, 582, 762, 769, 987, 1000, 1267, 1311, 1613, 1699, 2071, 2177, 2640, 2806, 3339, 3590, 4239, 4558, 5357, 5794, 6735, 7324, 8478, 9211, 10625, 11587, 13260, 14512, 16550]),
  (24, [1, -2, 2, -1, 1, -1, 2, -2, 3, -2, 3, -2, 5, -4, 7, -3, 7, -3, 11, -5, 15, -4, 17, -2, 24, -4, 31, 3, 35, 8, 49, 11, 64, 24, 77, 41, 103, 55, 135, 87, 169, 123, 226, 166, 293, 237, 369, 327, 485, 429, 628, 585, 797, 777, 1036, 1011, 1331, 1335, 1690, 1740, 2174, 2232, 2775, 2893, 3508, 3713, 4465, 4724, 5650, 6031, 7104, 7651, 8963, 9640, 11253, 12172, 14057, 15289, 17586]),
  (26, [1, -2, 2, -1, 1, -1, 2, -2, 3, -2, 3, -2, 5, -4, 7, -3, 7, -3, 11, -5, 15, -4, 17, -2, 24, -4, 32, 1, 37, 7, 50, 10, 66, 22, 80, 39, 106, 53, 140, 83, 176, 120, 233, 163, 304, 232, 384, 323, 502, 427, 652, 581, 829, 778, 1073, 1018, 1381, 1345, 1756, 1762, 2254, 2271, 2881, 2946, 3648, 3796, 4641, 4844, 5883, 6194, 7408, 7883, 9347, 9963, 11755, 12599, 14709, 15870, 18415]),
  (28, [1, -2, 2, -1, 1, -1, 2, -2, 3, -2, 3, -2, 5, -4, 7, -3, 7, -3, 11, -5, 15, -4, 17, -2, 24, -4, 32, 1, 38, 5, 52, 9, 67, 21, 82, 37, 109, 51, 143, 81, 181, 116, 240, 160, 311, 229, 395, 318, 517, 423, 669, 579, 853, 774, 1105, 1019, 1419, 1350, 1808, 1771, 2321, 2292, 2963, 2983, 3757, 3847, 4784, 4925, 6064, 6310, 7648, 8043, 9658, 10192, 12150, 12917, 15226, 16293, 19084]),
  (30, [1, -2, 2, -1, 1, -1, 2, -2, 3, -2, 3, -2, 5, -4, 7, -3, 7, -3, 11, -5, 15, -4, 17, -2, 24, -4, 32, 1, 38, 5, 53, 7, 69, 20, 83, 36, 111, 49, 146, 79, 184, 114, 245, 156, 318, 226, 402, 315, 528, 418, 684, 575, 870, 772, 1129, 1015, 1451, 1351, 1846, 1776, 2374, 2299, 3032, 3003, 3840, 3883, 4895, 4974, 6210, 6389, 7832, 8157, 9903, 10348, 12468, 13143, 15628, 16608, 19612]),
  (32, [1, -2, 2, -1, 1, -1, 2, -2, 3, -2, 3, -2, 5, -4, 7, -3, 7, -3, 11, -5, 15, -4, 17, -2, 24, -4, 32, 1, 38, 5, 53, 7, 70, 18, 85, 35, 112, 48, 148, 77, 187, 112, 248, 154, 323, 222, 409, 312, 535, 415, 695, 570, 885, 768, 1146, 1013, 1475, 1347, 1878, 1777, 2412, 2304, 3085, 3010, 3910, 3901, 4980, 5009, 6322, 6437, 7980, 8234, 10090, 10460, 12716, 13297, 15951, 16830, 20021]),
  (34, [1, -2, 2, -1, 1, -1, 2, -2, 3, -2, 3, -2, 5, -4, 7, -3, 7, -3, 11, -5, 15, -4, 17, -2, 24, -4, 32, 1, 38, 5, 53, 7, 70, 18, 86, 33, 114, 47, 149, 76, 189, 110, 251, 152, 326, 220, 414, 308, 542, 412, 702, 567, 896, 763, 1161, 1009, 1492, 1345, 1902, 1773, 2444, 2305, 3123, 3015, 3963, 3908, 5050, 5027, 6408, 6470, 8094, 8281, 10239, 10536, 12905, 13407, 16202, 16982, 20347]),
  (36, [1, -2, 2, -1, 1, -1, 2, -2, 3, -2, 3, -2, 5, -4, 7, -3, 7, -3, 11, -5, 15, -4, 17, -2, 24, -4, 32, 1, 38, 5, 53, 7, 70, 18, 86, 33, 115, 45, 151, 75, 190, 109, 253, 150, 329, 218, 417, 306, 547, 408, 709, 564, 903, 760, 1172, 1004, 1507, 1341, 1919, 1771, 2468, 2301, 3155, 3016, 4001, 3913, 5103, 5034, 6478, 6488, 8180, 8314, 10354, 10581, 13056, 13482, 16392, 17091, 20600]),
  (38, [1, -2, 2, -1, 1, -1, 2, -2, 3, -2, 3, -2, 5, -4, 7, -3, 7, -3, 11, -5, 15, -4, 17, -2, 24, -4, 32, 1, 38, 5, 53, 7, 70, 18, 86, 33, 115, 45, 152, 73, 192, 108, 254, 149, 331, 216, 420, 304, 550, 406, 714, 560, 910, 757, 1179, 1001, 1518, 1336, 1934, 1767, 2485, 2299, 3179, 3012, 4033, 3914, 5141, 5039, 6531, 6495, 8250, 8332, 10440, 10614, 13171, 13527, 16544, 17164, 20792])
]

lemma cd_cert_R :
    cd_polySubShift 6 (cd_polySubShift 5 (cd_polySubShift 4 cd_Rcoeffs))
      = cd_polySubShift 60 (cd_polySubShift 2 [1, -2, 2, -1]) := by decide

lemma cd_cert_F_chain :
    cd_subShift 4 cd_f4_146 = cd_q0_146 ∧
    cd_subShift 5 cd_f5_146 = cd_f4_146 ∧
    cd_subShift 6 cd_F_146 = cd_f5_146 ∧
    cd_subShift 7 cd_F7_146 = cd_F_146 ∧
    cd_subShift 11 cd_H_97 = cd_F7_146.take 97 ∧
    lgetD 60 cd_F_146 - lgetD 0 cd_F_146 = 8 ∧
    lgetD 61 cd_F_146 - lgetD 1 cd_F_146 = -7 ∧
    ((List.range 14).all fun i => lgetD (60 + i) cd_F7_146 ≤ lgetD (120 + i) cd_F7_146) = true ∧
    ((List.range 60).all fun i => 0 ≤ lgetD (86 + i) cd_F7_146) = true ∧
    ((List.range 73).all fun i => 0 ≤ lgetD (24 + i) cd_H_97) = true := by decide

lemma cd_cert_ms :
    cd_checkStep26 (cd_H_97.take 79) cd_msPrefixChain = some cd_prev38_79 ∧
    cd_subShift 39 cd_F39_79 = cd_prev38_79 ∧
    cd_subShift 3 cd_g13_26 = cd_g1_26 ∧
    cd_subShift 5 cd_g135_26 = cd_g13_26 ∧
    ((List.range 39).all fun i => 0 ≤ lgetD (26 + i) cd_F39_79) = true ∧
    ((List.range 39).all fun i => 35 ≤ lgetD (40 + i) cd_F39_79) = true ∧
    ((List.range 26).all fun i => -lgetD i cd_F39_79 ≤ 2 * lgetD i cd_g135_26) = true ∧
    ((Finset.range 26).sum fun j => min 0 (lgetD j cd_F39_79)) = -35 := by decide

lemma cd_cert_perm_sort :
    cd_sort ([7, 11] ++ cd_msPrefix ++ [39]) = List.range' 6 34 := by decide

lemma cd_ins_perm (x : ℕ) (xs : List ℕ) : (cd_ins x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [cd_ins]
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

lemma cd_sort_perm (xs : List ℕ) : (cd_sort xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (cd_ins_perm x (cd_sort xs)).trans (List.Perm.cons x ih)

-- List indexing & zipSub helpers
lemma cd_lgetD_nil (r : ℕ) : lgetD r ([] : List ℤ) = 0 := by cases r <;> rfl

lemma cd_lgetD_eq_zero_of_le (xs : List ℤ) (r : ℕ) (h : xs.length ≤ r) : lgetD r xs = 0 := by
  induction xs generalizing r with
  | nil => exact cd_lgetD_nil r
  | cons x xs ih =>
    cases r with
    | zero => simp at h
    | succ r => exact ih r (by simp at h; omega)

lemma cd_lgetD_append_replicate_zero (xs : List ℤ) (k r : ℕ) :
    lgetD r (xs ++ List.replicate k 0) = lgetD r xs := by
  induction xs generalizing r with
  | nil =>
    simp only [List.nil_append]
    induction k generalizing r with
    | zero => simp [cd_lgetD_nil]
    | succ k ihk =>
      cases r with
      | zero => rfl
      | succ r => simp [List.replicate_succ, lgetD, ihk r, cd_lgetD_nil]
  | cons x xs ih =>
    cases r with
    | zero => rfl
    | succ r => simp [lgetD, ih r]

lemma cd_lgetD_replicate_zero_append (m : ℕ) (xs : List ℤ) (r : ℕ) :
    lgetD r (List.replicate m 0 ++ xs) = if m ≤ r then lgetD (r - m) xs else 0 := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    cases r with
    | zero => simp [List.replicate_succ, lgetD]
    | succ r =>
      have h := ih r
      simp only [List.replicate_succ, List.cons_append, lgetD]
      by_cases hm : m ≤ r
      · rw [if_pos hm] at h
        rw [if_pos (by omega : m + 1 ≤ r + 1), show r + 1 - (m + 1) = r - m from by omega]
        exact h
      · rw [if_neg hm] at h
        rw [if_neg (by omega : ¬ (m + 1 ≤ r + 1))]
        exact h

lemma cd_length_zipSub (xs ys : List ℤ) (h : xs.length ≤ ys.length) :
    (cd_zipSub xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [cd_zipSub, List.length_cons]
      exact congrArg Nat.succ (ih ys (by simp at h; omega))

lemma cd_lgetD_zipSub (xs ys : List ℤ) (h : xs.length ≤ ys.length) (r : ℕ) (hr : r < xs.length) :
    lgetD r (cd_zipSub xs ys) = lgetD r xs - lgetD r ys := by
  induction xs generalizing ys r with
  | nil => simp at hr
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      cases r with
      | zero => rfl
      | succ r =>
        exact ih ys (by simp at h; omega) r (by simp at hr; omega)

lemma cd_lgetD_take (k : ℕ) (xs : List ℤ) (r : ℕ) (hr : r < k) :
    lgetD r (xs.take k) = lgetD r xs := by
  induction k generalizing xs r with
  | zero => omega
  | succ k ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      cases r with
      | zero => rfl
      | succ r => exact ih xs r (by omega)

lemma cd_subShift_sound (m : ℕ) (hm : 0 < m) (Q : PowerSeries ℤ) (xs ys : List ℤ)
    (hlen : ys.length = xs.length) (hs : cd_subShift m ys = xs)
    (hQ : ∀ r, r < xs.length → lgetD r xs = coeff r Q) :
    ∀ r, r < ys.length → lgetD r ys = coeff r (Q * geom m) := by
  intro r
  refine Nat.strong_induction_on r ?_
  intro k ih hk
  have hle : ys.length ≤ (List.replicate m 0 ++ ys).length := by simp
  have hsub := cd_lgetD_zipSub ys (List.replicate m 0 ++ ys) hle k hk
  have hlhs : lgetD k (cd_subShift m ys) = coeff k Q := by
    rw [hs]; exact hQ k (by omega)
  have hdiff : lgetD k ys - (if m ≤ k then lgetD (k - m) ys else 0) = coeff k Q := by
    rw [← cd_lgetD_replicate_zero_append m ys k]
    rw [← hsub]
    exact hlhs
  by_cases hmk : m ≤ k
  · have hprev := ih (k - m) (by omega) (by omega)
    rw [if_pos hmk, hprev] at hdiff
    rw [coeff_mul_geom_rec Q m k hm hmk]
    linarith
  · rw [if_neg hmk] at hdiff
    rw [coeff_mul_geom_ite Q m k hm, if_neg hmk]
    linarith

-- Step 1 & R polynomial bridge
noncomputable def cd_ofPoly : List ℤ → PowerSeries ℤ
  | [] => 0
  | c :: cs => c • (1 : PowerSeries ℤ) + X * cd_ofPoly cs

lemma cd_coeff_X_mul (S : PowerSeries ℤ) (r : ℕ) :
    coeff r (X * S) = if 1 ≤ r then coeff (r - 1) S else 0 := by
  rw [show (X : PowerSeries ℤ) = X ^ 1 from (pow_one X).symm, coeff_X_pow_mul']

lemma cd_coeff_ofPoly (xs : List ℤ) (r : ℕ) : coeff r (cd_ofPoly xs) = lgetD r xs := by
  induction xs generalizing r with
  | nil => simp [cd_ofPoly, cd_lgetD_nil]
  | cons c cs ih =>
    simp only [cd_ofPoly]
    have hadd : coeff r (c • (1 : PowerSeries ℤ) + X * cd_ofPoly cs)
        = coeff r (c • (1 : PowerSeries ℤ)) + coeff r (X * cd_ofPoly cs) := rfl
    rw [hadd, cd_coeff_X_mul]
    have hsm : coeff r (c • (1 : PowerSeries ℤ)) = c * coeff r (1 : PowerSeries ℤ) := by
      rw [map_zsmul, zsmul_eq_mul, Int.cast_id]
    rw [hsm, coeff_one]
    cases r with
    | zero => simp [lgetD]
    | succ r =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_zero, zero_add,
        show 1 ≤ r + 1 from by omega, show r + 1 - 1 = r from rfl, ih r]
      rfl

lemma cd_ofPoly_polySubShift (m : ℕ) (xs : List ℤ) :
    cd_ofPoly (cd_polySubShift m xs) = cd_ofPoly xs * (1 - X ^ m) := by
  apply PowerSeries.ext
  intro r
  have h1 : cd_ofPoly xs * (1 - X ^ m) = cd_ofPoly xs - X ^ m * cd_ofPoly xs := by ring
  rw [cd_coeff_ofPoly, h1]
  have hsub : coeff r (cd_ofPoly xs - X ^ m * cd_ofPoly xs)
      = coeff r (cd_ofPoly xs) - coeff r (X ^ m * cd_ofPoly xs) := rfl
  rw [hsub, coeff_X_pow_mul', cd_coeff_ofPoly, cd_coeff_ofPoly]
  have hle : (xs ++ List.replicate m 0).length ≤ (List.replicate m 0 ++ xs).length := by
    simp; omega
  by_cases hr : r < (xs ++ List.replicate m 0).length
  · have hz := cd_lgetD_zipSub (xs ++ List.replicate m 0) (List.replicate m 0 ++ xs) hle r hr
    rw [cd_polySubShift, hz, cd_lgetD_append_replicate_zero, cd_lgetD_replicate_zero_append]
  · have hlen_zip : (cd_polySubShift m xs).length = (xs ++ List.replicate m 0).length :=
      cd_length_zipSub _ _ hle
    have h0L : lgetD r (cd_polySubShift m xs) = 0 :=
      cd_lgetD_eq_zero_of_le _ r (by rw [hlen_zip]; omega)
    have hlen_xs : xs.length + m ≤ r := by simp at hr; omega
    have h0A : lgetD r xs = 0 := cd_lgetD_eq_zero_of_le xs r (by omega)
    have h0B : (if m ≤ r then lgetD (r - m) xs else 0) = 0 := by
      split
      · exact cd_lgetD_eq_zero_of_le xs (r - m) (by omega)
      · rfl
    rw [h0L, h0A, h0B]; ring

lemma cd_ofPoly_q0 : cd_ofPoly [1, -2, 2, -1] = 1 - 2 * X + 2 * X ^ 2 - X ^ 3 := by
  simp only [cd_ofPoly, mul_zero, add_zero, zsmul_eq_mul, mul_one]
  ring

lemma cd_pair4 : (1 - X ^ 4) * geom 4 = 1 := one_sub_Xpow_mul_geom 4 (by decide)
lemma cd_pair5 : (1 - X ^ 5) * geom 5 = 1 := one_sub_Xpow_mul_geom 5 (by decide)
lemma cd_pair6 : (1 - X ^ 6) * geom 6 = 1 := one_sub_Xpow_mul_geom 6 (by decide)

lemma cd_step1 : (1 - X) ^ 3 * P 5 = cd_F := by
  set C6 : PowerSeries ℤ :=
    (1 - X) * (1 - X ^ 2) * (1 - X ^ 3) * (1 - X ^ 4) * (1 - X ^ 5) * (1 - X ^ 6)
  set G6 := geom 1 * geom 2 * geom 3 * geom 4 * geom 5 * geom 6
  have p1 : (1 - X) * geom 1 = 1 := by simpa using one_sub_Xpow_mul_geom 1 (by decide)
  have p2 : (1 - X ^ 2) * geom 2 = 1 := one_sub_Xpow_mul_geom 2 (by decide)
  have p3 : (1 - X ^ 3) * geom 3 = 1 := one_sub_Xpow_mul_geom 3 (by decide)
  have hC : C6 * G6 = 1 := by
    have hre : C6 * G6 = ((1 - X) * geom 1) * ((1 - X ^ 2) * geom 2) * ((1 - X ^ 3) * geom 3)
        * (((1 - X ^ 4) * geom 4) * ((1 - X ^ 5) * geom 5) * ((1 - X ^ 6) * geom 6)) := by
      simp only [C6, G6]; ring
    rw [hre, p1, p2, p3, cd_pair4, cd_pair5, cd_pair6]; ring
  have hP5 : P 5 = geom 1 * geom 2 * geom 3 * geom 4 * geom 5 := by
    simp [P, Finset.prod_range_succ]
  have hL : ((1 - X) ^ 3 * P 5) * C6 = (1 - X) ^ 3 * (1 - X ^ 6) := by
    rw [hP5]
    have hre : ((1 - X) ^ 3 * (geom 1 * geom 2 * geom 3 * geom 4 * geom 5)) * C6
        = (((1 - X) * geom 1) * ((1 - X ^ 2) * geom 2) * ((1 - X ^ 3) * geom 3)
          * ((1 - X ^ 4) * geom 4) * ((1 - X ^ 5) * geom 5)) * (1 - X) ^ 3 * (1 - X ^ 6) := by
      simp only [C6]; ring
    rw [hre, p1, p2, p3, cd_pair4, cd_pair5]; ring
  have hR : cd_F * C6
      = (1 - 2 * X + 2 * X ^ 2 - X ^ 3) * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3)) := by
    have hre : cd_F * C6 = (((1 - X ^ 4) * geom 4) * ((1 - X ^ 5) * geom 5)
        * ((1 - X ^ 6) * geom 6)) * ((1 - 2 * X + 2 * X ^ 2 - X ^ 3)
        * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3))) := by
      simp only [cd_F, C6]; ring
    rw [hre, cd_pair4, cd_pair5, cd_pair6]; ring
  have hID : ((1 - X) ^ 3 * (1 - X ^ 6) : PowerSeries ℤ)
      = (1 - 2 * X + 2 * X ^ 2 - X ^ 3) * ((1 - X) * (1 - X ^ 2) * (1 - X ^ 3)) := by ring
  calc (1 - X) ^ 3 * P 5
      = ((1 - X) ^ 3 * P 5) * (C6 * G6) := by rw [hC, mul_one]
    _ = (((1 - X) ^ 3 * P 5) * C6) * G6 := by ring
    _ = (cd_F * C6) * G6 := by rw [hL, hID, ← hR]
    _ = cd_F * (C6 * G6) := by ring
    _ = cd_F * 1 := by rw [hC]
    _ = cd_F := by ring

lemma cd_F_period_poly : cd_ofPoly cd_Rcoeffs = (1 - X ^ 2) * (1 - X ^ 60) * cd_F := by
  have h := congrArg cd_ofPoly cd_cert_R
  rw [cd_ofPoly_polySubShift, cd_ofPoly_polySubShift, cd_ofPoly_polySubShift] at h
  rw [cd_ofPoly_polySubShift, cd_ofPoly_polySubShift, cd_ofPoly_q0] at h
  have hmul := congrArg (fun S => S * (geom 4 * geom 5 * geom 6)) h
  have hL : (cd_ofPoly cd_Rcoeffs * (1 - X ^ 4) * (1 - X ^ 5) * (1 - X ^ 6)) * (geom 4 * geom 5 * geom 6)
      = cd_ofPoly cd_Rcoeffs * (((1 - X ^ 4) * geom 4) * ((1 - X ^ 5) * geom 5) * ((1 - X ^ 6) * geom 6)) := by ring
  have hR : ((1 - 2 * X + 2 * X ^ 2 - X ^ 3) * (1 - X ^ 2) * (1 - X ^ 60)) * (geom 4 * geom 5 * geom 6)
      = (1 - X ^ 2) * (1 - X ^ 60) * cd_F := by
    simp only [cd_F]; ring
  rw [hL, cd_pair4, cd_pair5, cd_pair6, mul_one, mul_one, mul_one, hR] at hmul
  exact hmul

lemma cd_q0_spec : ∀ r, r < cd_q0_146.length → lgetD r cd_q0_146 = coeff r (1 - 2 * X + 2 * X ^ 2 - X ^ 3) := by
  intro r hr
  rw [← cd_ofPoly_q0, cd_coeff_ofPoly]
  have h0 : cd_q0_146 = [1, -2, 2, -1] ++ List.replicate 142 0 := rfl
  rw [h0, cd_lgetD_append_replicate_zero]

lemma cd_F_146_spec : ∀ r, r < 146 → lgetD r cd_F_146 = coeff r cd_F := by
  have hf4 := cd_subShift_sound 4 (by omega) (1 - 2 * X + 2 * X ^ 2 - X ^ 3) cd_q0_146 cd_f4_146
    rfl cd_cert_F_chain.1 cd_q0_spec
  have hf5 := cd_subShift_sound 5 (by omega) _ cd_f4_146 cd_f5_146 rfl cd_cert_F_chain.2.1 hf4
  have hF := cd_subShift_sound 6 (by omega) _ cd_f5_146 cd_F_146 rfl cd_cert_F_chain.2.2.1 hf5
  intro r hr
  exact hF r hr

lemma cd_F7_146_spec : ∀ r, r < 146 → lgetD r cd_F7_146 = coeff r cd_F7 := by
  have hF7 := cd_subShift_sound 7 (by omega) cd_F cd_F_146 cd_F7_146 rfl cd_cert_F_chain.2.2.2.1 cd_F_146_spec
  intro r hr; exact hF7 r hr

lemma cd_H_97_spec : ∀ r, r < 97 → lgetD r cd_H_97 = coeff r cd_H := by
  have htake : ∀ r, r < (cd_F7_146.take 97).length → lgetD r (cd_F7_146.take 97) = coeff r cd_F7 := by
    intro r hr
    have hr97 : r < 97 := by simp only [List.length_take] at hr; omega
    rw [cd_lgetD_take 97 cd_F7_146 r hr97]
    exact cd_F7_146_spec r (by omega)
  have hH := cd_subShift_sound 11 (by omega) cd_F7 (cd_F7_146.take 97) cd_H_97 rfl cd_cert_F_chain.2.2.2.2.1 htake
  intro r hr; exact hH r hr

lemma cd_F_period_60 (r : ℕ) : coeff (r + 60) cd_F - coeff r cd_F = if r % 2 = 0 then 8 else -7 := by
  have hRlen : cd_Rcoeffs.length = 51 := by decide
  have hstep : ∀ k : ℕ, coeff (k + 62) cd_F - coeff (k + 2) cd_F = coeff (k + 60) cd_F - coeff k cd_F := by
    intro k
    have hc := congrArg (coeff (k + 62)) cd_F_period_poly
    rw [cd_coeff_ofPoly, cd_lgetD_eq_zero_of_le cd_Rcoeffs (k + 62) (by omega)] at hc
    have hre : (1 - X ^ 2) * (1 - X ^ 60) * cd_F = (cd_F - X ^ 60 * cd_F) - X ^ 2 * (cd_F - X ^ 60 * cd_F) := by ring
    rw [hre] at hc
    have hsub1 : coeff (k + 62) ((cd_F - X ^ 60 * cd_F) - X ^ 2 * (cd_F - X ^ 60 * cd_F))
        = (coeff (k + 62) cd_F - coeff (k + 62) (X ^ 60 * cd_F))
          - coeff (k + 62) (X ^ 2 * (cd_F - X ^ 60 * cd_F)) := rfl
    rw [hsub1, coeff_X_pow_mul', if_pos (by omega : 60 ≤ k + 62),
        coeff_X_pow_mul', if_pos (by omega : 2 ≤ k + 62)] at hc
    have hsub2 : coeff (k + 62 - 2) (cd_F - X ^ 60 * cd_F)
        = coeff (k + 60) cd_F - coeff (k + 60) (X ^ 60 * cd_F) := by
      rw [show k + 62 - 2 = k + 60 from by omega]; rfl
    rw [hsub2, coeff_X_pow_mul', if_pos (by omega : 60 ≤ k + 60),
        show k + 62 - 60 = k + 2 from by omega, show k + 60 - 60 = k from by omega] at hc
    linarith
  have hd0 : coeff 60 cd_F - coeff 0 cd_F = 8 := by
    rw [← cd_F_146_spec 60 (by omega), ← cd_F_146_spec 0 (by omega)]
    exact cd_cert_F_chain.2.2.2.2.2.1
  have hd1 : coeff 61 cd_F - coeff 1 cd_F = -7 := by
    rw [← cd_F_146_spec 61 (by omega), ← cd_F_146_spec 1 (by omega)]
    exact cd_cert_F_chain.2.2.2.2.2.2.1
  have hparity : ∀ m : ℕ,
      (coeff (2 * m + 60) cd_F - coeff (2 * m) cd_F = 8) ∧
      (coeff (2 * m + 1 + 60) cd_F - coeff (2 * m + 1) cd_F = -7) := by
    intro m
    induction m with
    | zero => exact ⟨hd0, hd1⟩
    | succ m ih =>
      have hA := hstep (2 * m)
      have hB := hstep (2 * m + 1)
      rw [show 2 * (m + 1) + 1 + 60 = 2 * m + 1 + 62 from by omega,
          show 2 * (m + 1) + 1 = 2 * m + 1 + 2 from by omega,
          show 2 * (m + 1) + 60 = 2 * m + 62 from by omega,
          show 2 * (m + 1) = 2 * m + 2 from by omega]
      exact ⟨by linarith [ih.1], by linarith [ih.2]⟩
  rcases Nat.mod_two_eq_zero_or_one r with hr | hr
  · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m := ⟨r / 2, by omega⟩
    simp only [show (2 * m) % 2 = 0 from by omega, ite_true]
    exact (hparity m).1
  · obtain ⟨m, rfl⟩ : ∃ m, r = 2 * m + 1 := ⟨r / 2, by omega⟩
    simp only [show ¬ ((2 * m + 1) % 2 = 0) from by omega, ite_false]
    exact (hparity m).2

lemma cd_F7_period_mono (r : ℕ) (hr : 60 ≤ r) : coeff r cd_F7 ≤ coeff (r + 60) cd_F7 := by
  have h14 : ∀ k : ℕ, coeff (k + 60) cd_F7 - coeff k cd_F7 ≤ coeff (k + 14 + 60) cd_F7 - coeff (k + 14) cd_F7 := by
    intro k
    have a1 := coeff_mul_geom_add cd_F 7 k (by omega)
    have a2 := coeff_mul_geom_add cd_F 7 (k + 7) (by omega)
    have b1 := coeff_mul_geom_add cd_F 7 (k + 60) (by omega)
    have b2 := coeff_mul_geom_add cd_F 7 (k + 60 + 7) (by omega)
    have p1 := cd_F_period_60 (k + 7)
    have p2 := cd_F_period_60 (k + 14)
    have hidF7 : ∀ t, coeff t cd_F7 = coeff t (cd_F * geom 7) := fun _ => rfl
    simp only [← hidF7] at a1 a2 b1 b2
    have hm : (k + 7) % 2 ≠ (k + 14) % 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one (k + 7) with h7 | h7
    · have h14m : (k + 14) % 2 = 1 := by omega
      rw [if_pos h7] at p1; rw [if_neg (by omega : ¬ (k + 14) % 2 = 0)] at p2
      rw [show k + 7 + 60 = k + 60 + 7 from by omega] at p1
      rw [show k + 14 + 60 = k + 60 + 14 from by omega] at p2
      rw [show k + 7 + 7 = k + 14 from by omega] at a2
      rw [show k + 60 + 7 + 7 = k + 60 + 14 from by omega] at b2
      linarith
    · have h14m : (k + 14) % 2 = 0 := by omega
      rw [if_neg (by omega : ¬ (k + 7) % 2 = 0)] at p1; rw [if_pos h14m] at p2
      rw [show k + 7 + 60 = k + 60 + 7 from by omega] at p1
      rw [show k + 14 + 60 = k + 60 + 14 from by omega] at p2
      rw [show k + 7 + 7 = k + 14 from by omega] at a2
      rw [show k + 60 + 7 + 7 = k + 60 + 14 from by omega] at b2
      linarith
  have hbase : ∀ i, i < 14 → coeff (60 + i) cd_F7 ≤ coeff (60 + i + 60) cd_F7 := by
    intro i hi
    have hdec := List.all_eq_true.mp cd_cert_F_chain.2.2.2.2.2.2.2.1 i (List.mem_range.mpr hi)
    simp only [decide_eq_true_eq] at hdec
    rw [← cd_F7_146_spec (60 + i) (by omega), ← cd_F7_146_spec (60 + i + 60) (by omega)]
    rw [show 60 + i + 60 = 120 + i from by omega]
    exact hdec
  have hrec : ∀ q i, i < 14 → coeff (60 + i + 14 * q) cd_F7 ≤ coeff (60 + i + 14 * q + 60) cd_F7 := by
    intro q i hi
    induction q with
    | zero => simpa using hbase i hi
    | succ q ih =>
      have hk := h14 (60 + i + 14 * q)
      rw [show 60 + i + 14 * (q + 1) = 60 + i + 14 * q + 14 from by omega,
          show 60 + i + 14 * q + 14 + 60 = 60 + i + 14 * q + 60 + 14 from by omega]
      have hk2 : coeff (60 + i + 14 * q + 60) cd_F7 - coeff (60 + i + 14 * q) cd_F7
          ≤ coeff (60 + i + 14 * q + 14 + 60) cd_F7 - coeff (60 + i + 14 * q + 14) cd_F7 := by
        simpa [add_assoc] using hk
      linarith
  have hqr := hrec ((r - 60) / 14) ((r - 60) % 14) (Nat.mod_lt _ (by omega))
  have hrw : 60 + (r - 60) % 14 + 14 * ((r - 60) / 14) = r := by
    have hmd := Nat.mod_add_div (r - 60) 14; omega
  rwa [hrw] at hqr

lemma cd_F7_nonneg (r : ℕ) (hr : 86 ≤ r) : 0 ≤ coeff r cd_F7 := by
  have hbase : ∀ i, i < 60 → 0 ≤ coeff (86 + i) cd_F7 := by
    intro i hi
    have hdec := List.all_eq_true.mp cd_cert_F_chain.2.2.2.2.2.2.2.2.1 i (List.mem_range.mpr hi)
    simp only [decide_eq_true_eq] at hdec
    rw [← cd_F7_146_spec (86 + i) (by omega)]; exact hdec
  have hrec : ∀ q i, i < 60 → 0 ≤ coeff (86 + i + 60 * q) cd_F7 := by
    intro q i hi
    induction q with
    | zero => simpa using hbase i hi
    | succ q ih =>
      have hm := cd_F7_period_mono (86 + i + 60 * q) (by omega)
      rw [show 86 + i + 60 * (q + 1) = 86 + i + 60 * q + 60 from by omega]
      linarith
  have hqr := hrec ((r - 86) / 60) ((r - 86) % 60) (Nat.mod_lt _ (by omega))
  have hrw : 86 + (r - 86) % 60 + 60 * ((r - 86) / 60) = r := by
    have hmd := Nat.mod_add_div (r - 86) 60; omega
  rwa [hrw] at hqr

lemma cd_H_nonneg (r : ℕ) (hr : 24 ≤ r) : 0 ≤ coeff r cd_H := by
  revert hr
  refine Nat.strong_induction_on r ?_
  intro k ih hk
  by_cases h97 : k < 97
  · have hdec := List.all_eq_true.mp cd_cert_F_chain.2.2.2.2.2.2.2.2.2 (k - 24) (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at hdec
    rw [show 24 + (k - 24) = k from by omega, cd_H_97_spec k h97] at hdec
    exact hdec
  · have hm : 11 ≤ k := by omega
    have hrec := coeff_mul_geom_rec cd_F7 11 k (by omega) hm
    have hid : cd_H = cd_F7 * geom 11 := rfl
    rw [← hid] at hrec
    have hf7 := cd_F7_nonneg k (by omega)
    have hprev := ih (k - 11) (by omega) (by omega)
    linarith

lemma cd_geom_step_26 (m : ℕ) (hm : 0 < m) (A : PowerSeries ℤ)
    (hA : ∀ r, 26 ≤ r → 0 ≤ coeff r A)
    (hfin : ∀ r, 26 ≤ r → r < 26 + m → 0 ≤ coeff r (A * geom m)) :
    ∀ r, 26 ≤ r → 0 ≤ coeff r (A * geom m) := by
  intro r
  refine Nat.strong_induction_on r ?_
  intro k ih hk
  by_cases hlt : k < 26 + m
  · exact hfin k hk hlt
  · have hrec := coeff_mul_geom_rec A m k hm (by omega)
    have ha := hA k hk
    have hp := ih (k - m) (by omega) (by omega)
    linarith

noncomputable def cd_prodGeom : List ℕ → PowerSeries ℤ
  | [] => 1
  | m :: ms => geom m * cd_prodGeom ms

lemma cd_prodGeom_perm {l1 l2 : List ℕ} (h : l1.Perm l2) : cd_prodGeom l1 = cd_prodGeom l2 := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [cd_prodGeom, ih]
  | swap x y _ => simp only [cd_prodGeom]; ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

lemma cd_prodGeom_append (l1 l2 : List ℕ) :
    cd_prodGeom (l1 ++ l2) = cd_prodGeom l1 * cd_prodGeom l2 := by
  induction l1 with
  | nil => simp [cd_prodGeom]
  | cons x xs ih => simp only [List.cons_append, cd_prodGeom, ih]; ring

lemma cd_checkStep26_sound : ∀ (pairs : List (ℕ × List ℤ)) (Q : PowerSeries ℤ) (xs ys : List ℤ),
    xs.length = 79 →
    (∀ r, r < 79 → lgetD r xs = coeff r Q) →
    (∀ r, 26 ≤ r → 0 ≤ coeff r Q) →
    (∀ p ∈ pairs, 0 < p.1 ∧ p.1 ≤ 53) →
    cd_checkStep26 xs pairs = some ys →
    ys.length = 79 ∧
    (∀ r, r < 79 → lgetD r ys = coeff r (Q * cd_prodGeom (pairs.map Prod.fst))) ∧
    (∀ r, 26 ≤ r → 0 ≤ coeff r (Q * cd_prodGeom (pairs.map Prod.fst))) := by
  intro pairs
  induction pairs with
  | nil =>
    intro Q xs ys hxlen hxs hQ _ hc
    simp only [cd_checkStep26, Option.some.injEq] at hc
    subst hc
    refine ⟨hxlen, ?_, ?_⟩
    · intro r hr; simpa [cd_prodGeom] using hxs r hr
    · simpa [cd_prodGeom] using hQ
  | cons p rest ih =>
    intro Q xs ys hxlen hxs hQ hmem hc
    rcases p with ⟨m, mid⟩
    simp only [cd_checkStep26] at hc
    split_ifs at hc with hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨hsub, hmlen⟩, hnonneg⟩
    have hmpos : 0 < m := (hmem (m, mid) (by simp)).1
    have hmle : m ≤ 53 := (hmem (m, mid) (by simp)).2
    have hmid_spec := cd_subShift_sound m hmpos Q xs mid (by omega) hsub (fun r hr => hxs r (by omega))
    have hfin : ∀ r, 26 ≤ r → r < 26 + m → 0 ≤ coeff r (Q * geom m) := by
      intro r hr hrm
      have hdec := List.all_eq_true.mp hnonneg (r - 26) (List.mem_range.mpr (by omega))
      simp only [decide_eq_true_eq] at hdec
      rw [show 26 + (r - 26) = r from by omega] at hdec
      rw [← hmid_spec r (by omega)]
      exact hdec
    have hQ' := cd_geom_step_26 m hmpos Q hQ hfin
    have hrest := ih (Q * geom m) mid ys hmlen (fun r hr => hmid_spec r (by omega)) hQ'
      (fun q hq => hmem q (by simp [hq])) hc
    refine ⟨hrest.1, ?_, ?_⟩
    · intro r hr
      have e := hrest.2.1 r hr
      simpa [cd_prodGeom, mul_assoc] using e
    · intro r hr
      have e := hrest.2.2 r hr
      simpa [cd_prodGeom, mul_assoc] using e

lemma cd_P_range'_eq (a n : ℕ) :
    ∏ m ∈ Finset.Ico a (a + n), geom m = cd_prodGeom (List.range' a n) := by
  induction n generalizing a with
  | zero => simp [cd_prodGeom]
  | succ n ih =>
    rw [List.range'_succ, cd_prodGeom, show a + (n + 1) = (a + 1) + n from by omega]
    have hset : Finset.Ico a (a + 1 + n) = insert a (Finset.Ico (a + 1) (a + 1 + n)) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hset, Finset.prod_insert (by simp), ih (a + 1)]

lemma cd_P39_eq :
    (1 - X) ^ 3 * P 39 = cd_H * cd_prodGeom cd_msPrefix * geom 39 := by
  have hsplit : P 39 = P 5 * ∏ m ∈ Finset.Ico 6 40, geom m := by
    have h1 : P 39 = ∏ k ∈ range 39, geom (k + 1) := rfl
    have h2 : P 5 = ∏ k ∈ range 5, geom (k + 1) := rfl
    have hshift : (∏ k ∈ Finset.Ico 5 39, geom (k + 1)) = ∏ m ∈ Finset.Ico 6 40, geom m := by
      simpa using Finset.prod_Ico_add' (fun m => geom m) 5 39 1
    rw [h1, h2, ← hshift, Finset.prod_range_mul_prod_Ico (fun k => geom (k + 1)) (by omega : 5 ≤ 39)]
  have hms : geom 7 * geom 11 * (cd_prodGeom cd_msPrefix * geom 39)
      = ∏ m ∈ Finset.Ico 6 40, geom m := by
    have hsort := cd_cert_perm_sort
    have hperm : ([7, 11] ++ cd_msPrefix ++ [39]).Perm (List.range' 6 34) :=
      (cd_sort_perm _).symm.trans (by rw [hsort])
    have hp := cd_prodGeom_perm hperm
    rw [cd_prodGeom_append, cd_prodGeom_append] at hp
    have h711 : cd_prodGeom [7, 11] = geom 7 * geom 11 * 1 := by simp [cd_prodGeom]
    have h39 : cd_prodGeom [39] = geom 39 * 1 := by simp [cd_prodGeom]
    rw [h711, h39, mul_one, mul_one] at hp
    rw [← mul_assoc, hp, ← cd_P_range'_eq 6 34]
  calc (1 - X) ^ 3 * P 39
      = ((1 - X) ^ 3 * P 5) * ∏ m ∈ Finset.Ico 6 40, geom m := by rw [hsplit]; ring
    _ = cd_F * (geom 7 * geom 11 * (cd_prodGeom cd_msPrefix * geom 39)) := by rw [cd_step1, ← hms]
    _ = cd_H * cd_prodGeom cd_msPrefix * geom 39 := by simp only [cd_H, cd_F7]; ring

lemma cd_F39_base :
    (∀ r, r < 79 → lgetD r cd_F39_79 = coeff r ((1 - X) ^ 3 * P 39)) ∧
    (∀ r, 26 ≤ r → 0 ≤ coeff r ((1 - X) ^ 3 * P 39)) ∧
    (∀ r, 40 ≤ r → 35 ≤ coeff r ((1 - X) ^ 3 * P 39)) ∧
    (∑ j ∈ range 26, min 0 (coeff j ((1 - X) ^ 3 * P 39)) = -35) ∧
    (∀ r, r < 26 → -coeff r ((1 - X) ^ 3 * P 39) ≤ 2 * coeff r (geom 1 * geom 3 * geom 5)) := by
  have hH_spec : ∀ r, r < 79 → lgetD r (cd_H_97.take 79) = coeff r cd_H := by
    intro r hr; rw [cd_lgetD_take 79 cd_H_97 r hr]; exact cd_H_97_spec r (by omega)
  have hH_nonneg : ∀ r, 26 ≤ r → 0 ≤ coeff r cd_H := fun r hr => cd_H_nonneg r (by omega)
  have hmem : ∀ p ∈ cd_msPrefixChain, 0 < p.1 ∧ p.1 ≤ 53 := by decide
  have hmap : cd_msPrefixChain.map Prod.fst = cd_msPrefix := by decide
  have hpre := cd_checkStep26_sound cd_msPrefixChain cd_H (cd_H_97.take 79) cd_prev38_79
    (by decide) hH_spec hH_nonneg hmem cd_cert_ms.1
  rw [hmap] at hpre
  set prev := cd_H * cd_prodGeom cd_msPrefix
  have hF39_len : cd_F39_79.length = 79 := by decide
  have hF39_eq : (1 - X) ^ 3 * P 39 = prev * geom 39 := cd_P39_eq
  have hF39_spec := cd_subShift_sound 39 (by omega) prev cd_prev38_79 cd_F39_79
    (by omega) cd_cert_ms.2.1 (fun r hr => hpre.2.1 r (by omega))
  have hF39_79 : ∀ r, r < 79 → lgetD r cd_F39_79 = coeff r ((1 - X) ^ 3 * P 39) := by
    intro r hr; rw [hF39_eq]; exact hF39_spec r (by omega)
  have hfin26 : ∀ r, 26 ≤ r → r < 26 + 39 → 0 ≤ coeff r (prev * geom 39) := by
    intro r hr hlt
    have hdec := List.all_eq_true.mp cd_cert_ms.2.2.2.2.1 (r - 26) (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq] at hdec
    rw [show 26 + (r - 26) = r from by omega] at hdec
    rw [← hF39_spec r (by omega)]
    exact hdec
  have hnonneg26 : ∀ r, 26 ≤ r → 0 ≤ coeff r ((1 - X) ^ 3 * P 39) := by
    rw [hF39_eq]; exact cd_geom_step_26 39 (by omega) prev hpre.2.2 hfin26
  have hge35 : ∀ r, 40 ≤ r → 35 ≤ coeff r ((1 - X) ^ 3 * P 39) := by
    intro r
    refine Nat.strong_induction_on r ?_
    intro k ih hk
    by_cases hlt : k < 79
    · have hdec := List.all_eq_true.mp cd_cert_ms.2.2.2.2.2.1 (k - 40) (List.mem_range.mpr (by omega))
      simp only [decide_eq_true_eq] at hdec
      rw [show 40 + (k - 40) = k from by omega] at hdec
      rw [← hF39_79 k hlt]
      exact hdec
    · have hrec := coeff_mul_geom_rec prev 39 k (by omega) (by omega)
      rw [← hF39_eq] at hrec
      have hp := hpre.2.2 k (by omega)
      have hi := ih (k - 39) (by omega) (by omega)
      linarith
  have hsum35 : ∑ j ∈ range 26, min 0 (coeff j ((1 - X) ^ 3 * P 39)) = -35 := by
    have hcongr : ∑ j ∈ range 26, min 0 (coeff j ((1 - X) ^ 3 * P 39))
        = ∑ j ∈ range 26, min 0 (lgetD j cd_F39_79) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hF39_79 j (by simp only [Finset.mem_range] at hj; omega)]
    rw [hcongr]; exact cd_cert_ms.2.2.2.2.2.2.2
  have hg1 : ∀ r, r < 26 → lgetD r cd_g1_26 = coeff r (geom 1) := by
    intro r hr
    have hc : coeff r (geom 1) = 1 := by simp [geom_coeff]
    rw [hc]
    have hlist : ((List.range 26).all fun i => lgetD i cd_g1_26 == 1) = true := by decide
    have hd := List.all_eq_true.mp hlist r (List.mem_range.mpr hr)
    simpa using hd
  have hg13 := cd_subShift_sound 3 (by omega) (geom 1) cd_g1_26 cd_g13_26
    rfl cd_cert_ms.2.2.1 hg1
  have hg135 := cd_subShift_sound 5 (by omega) (geom 1 * geom 3) cd_g13_26 cd_g135_26
    rfl cd_cert_ms.2.2.2.1 hg13
  have h135len : cd_g135_26.length = 26 := by decide
  have hdom26 : ∀ r, r < 26 → -coeff r ((1 - X) ^ 3 * P 39) ≤ 2 * coeff r (geom 1 * geom 3 * geom 5) := by
    intro r hr
    have hdec := List.all_eq_true.mp cd_cert_ms.2.2.2.2.2.2.1 r (List.mem_range.mpr hr)
    simp only [decide_eq_true_eq] at hdec
    rw [hF39_79 r (by omega), hg135 r (by omega)] at hdec
    exact hdec
  exact ⟨hF39_79, hnonneg26, hge35, hsum35, hdom26⟩

lemma cd_drop_sum_ge (r m : ℕ) (_hm : 40 ≤ m) (_hrm : m ≤ r) (_hr26 : r < m + 26)
    (F : ℕ → ℤ) (hFsum : ∑ j ∈ range 26, min 0 (F j) = -35) :
    -35 ≤ ∑ k ∈ Finset.Ico 40 (m + 1), if k ≤ r ∧ r < k + 26 then F (r - k) else 0 := by
  set S := (Finset.Ico 40 (m + 1)).filter (fun k => k ≤ r ∧ r < k + 26)
  have h1 : ∑ k ∈ S, min 0 (F (r - k))
      ≤ ∑ k ∈ Finset.Ico 40 (m + 1), if k ≤ r ∧ r < k + 26 then F (r - k) else 0 := by
    rw [← Finset.sum_filter (p := fun k => k ≤ r ∧ r < k + 26)]
    refine Finset.sum_le_sum fun k _ => min_le_right _ _
  have hmemS : ∀ k ∈ S, k ≤ r ∧ r < k + 26 := fun k hk =>
    (Finset.mem_filter.mp hk).2
  have himg : S.image (fun k => r - k) ⊆ range 26 := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
    have hkr := hmemS k hk
    exact Finset.mem_range.mpr (by omega)
  have hbij : ∑ j ∈ S.image (fun k => r - k), min 0 (F j) = ∑ k ∈ S, min 0 (F (r - k)) := by
    refine Finset.sum_image fun k1 hk1 k2 hk2 hEq => ?_
    have hkr1 := hmemS k1 hk1
    have hkr2 := hmemS k2 hk2
    omega
  have hsub : ∑ j ∈ range 26, min 0 (F j) ≤ ∑ j ∈ S.image (fun k => r - k), min 0 (F j) := by
    rw [← Finset.sum_sdiff himg]
    have hle0 : ∑ j ∈ range 26 \ S.image (fun k => r - k), min 0 (F j) ≤ 0 :=
      Finset.sum_nonpos fun j _ => min_le_left _ _
    linarith
  linarith

lemma cd_cube_diff_invariant (t : ℕ) :
    let M := 39 + t
    (∀ r, r < 26 → coeff r ((1 - X) ^ 3 * P M) = coeff r ((1 - X) ^ 3 * P 39)) ∧
    (∀ r, 26 ≤ r → 0 ≤ coeff r ((1 - X) ^ 3 * P M)) ∧
    (∀ r, 26 ≤ r →
      coeff r ((1 - X) ^ 3 * P 39)
        + (∑ k ∈ Finset.Ico 40 (M + 1), if k ≤ r ∧ r < k + 26 then coeff (r - k) ((1 - X) ^ 3 * P 39) else 0)
        ≤ coeff r ((1 - X) ^ 3 * P M)) := by
  have hbase := cd_F39_base
  induction t with
  | zero =>
    refine ⟨fun r _ => rfl, hbase.2.1, ?_⟩
    intro r _
    simp
  | succ t ih =>
    rcases ih with ⟨ih1, ih2, ih3⟩
    set M := 39 + t
    set m := M + 1
    have hm_succ : 39 + (t + 1) = m := by omega
    have hM_step : (1 - X) ^ 3 * P m = ((1 - X) ^ 3 * P M) * geom m := by
      have hp : P (M + 1) = P M * geom (M + 1) := P_succ M
      rw [show m = M + 1 from rfl, hp]; ring
    have hlt26 : ∀ r, r < 26 → coeff r ((1 - X) ^ 3 * P m) = coeff r ((1 - X) ^ 3 * P 39) := by
      intro r hr
      rw [hM_step, coeff_mul_geom_lt (by omega : 0 < m) (by omega : r < m)]
      exact ih1 r hr
    have hmain : ∀ r, 26 ≤ r →
        0 ≤ coeff r ((1 - X) ^ 3 * P m) ∧
        coeff r ((1 - X) ^ 3 * P 39)
          + (∑ k ∈ Finset.Ico 40 (m + 1), if k ≤ r ∧ r < k + 26 then coeff (r - k) ((1 - X) ^ 3 * P 39) else 0)
          ≤ coeff r ((1 - X) ^ 3 * P m) := by
      intro r
      refine Nat.strong_induction_on r ?_
      intro k ihk hk
      by_cases hkm : k < m
      · have hEq : coeff k ((1 - X) ^ 3 * P m) = coeff k ((1 - X) ^ 3 * P M) := by
          rw [hM_step, coeff_mul_geom_lt (by omega : 0 < m) hkm]
        have hsum_top : ∑ j ∈ Finset.Ico 40 (m + 1),
            (if j ≤ k ∧ k < j + 26 then coeff (k - j) ((1 - X) ^ 3 * P 39) else 0)
            = ∑ j ∈ Finset.Ico 40 m,
            (if j ≤ k ∧ k < j + 26 then coeff (k - j) ((1 - X) ^ 3 * P 39) else 0) := by
          rw [Finset.sum_Ico_succ_top (by omega : 40 ≤ m), if_neg (by omega), add_zero]
        rw [hEq, hsum_top]
        exact ⟨ih2 k hk, ih3 k hk⟩
      · by_cases hlt26m : k < m + 26
        · have hrec := coeff_mul_geom_rec ((1 - X) ^ 3 * P M) m k (by omega) (by omega)
          rw [← hM_step] at hrec
          have hrem : coeff (k - m) ((1 - X) ^ 3 * P m) = coeff (k - m) ((1 - X) ^ 3 * P 39) :=
            hlt26 (k - m) (by omega)
          have hsum_top : ∑ j ∈ Finset.Ico 40 (m + 1),
              (if j ≤ k ∧ k < j + 26 then coeff (k - j) ((1 - X) ^ 3 * P 39) else 0)
              = (∑ j ∈ Finset.Ico 40 m,
                  if j ≤ k ∧ k < j + 26 then coeff (k - j) ((1 - X) ^ 3 * P 39) else 0)
                + coeff (k - m) ((1 - X) ^ 3 * P 39) := by
            rw [Finset.sum_Ico_succ_top (by omega : 40 ≤ m), if_pos (by omega)]
          have hinv3 : coeff k ((1 - X) ^ 3 * P 39)
              + (∑ j ∈ Finset.Ico 40 (m + 1), if j ≤ k ∧ k < j + 26 then coeff (k - j) ((1 - X) ^ 3 * P 39) else 0)
              ≤ coeff k ((1 - X) ^ 3 * P m) := by
            rw [hsum_top, hrec, hrem]
            linarith [ih3 k hk]
          have hdrop := cd_drop_sum_ge k m (by omega) (by omega) hlt26m
            (fun j => coeff j ((1 - X) ^ 3 * P 39)) hbase.2.2.2.1
          have hge35 := hbase.2.2.1 k (by omega)
          exact ⟨by linarith, hinv3⟩
        · have hrec := coeff_mul_geom_rec ((1 - X) ^ 3 * P M) m k (by omega) (by omega)
          rw [← hM_step] at hrec
          have hprev := (ihk (k - m) (by omega) (by omega)).1
          have hsum_top : ∑ j ∈ Finset.Ico 40 (m + 1),
              (if j ≤ k ∧ k < j + 26 then coeff (k - j) ((1 - X) ^ 3 * P 39) else 0)
              = ∑ j ∈ Finset.Ico 40 m,
              (if j ≤ k ∧ k < j + 26 then coeff (k - j) ((1 - X) ^ 3 * P 39) else 0) := by
            rw [Finset.sum_Ico_succ_top (by omega : 40 ≤ m), if_neg (by omega), add_zero]
          have hgeM : coeff k ((1 - X) ^ 3 * P M) ≤ coeff k ((1 - X) ^ 3 * P m) := by linarith
          rw [hsum_top]
          exact ⟨le_trans (ih2 k hk) hgeM, le_trans (ih3 k hk) hgeM⟩
    dsimp only
    rw [hm_succ]
    exact ⟨hlt26, fun r hr => (hmain r hr).1, fun r hr => (hmain r hr).2⟩

lemma cube_diff_P_ge (N : ℕ) (hN : 39 ≤ N) :
    (∀ r : ℕ, 26 ≤ r → 0 ≤ coeff r ((1 - X) ^ 3 * P N)) ∧
    (∀ r : ℕ, -coeff r ((1 - X) ^ 3 * P N) ≤ 2 * coeff r (geom 1 * geom 3 * geom 5)) := by
  obtain ⟨t, rfl⟩ : ∃ t, N = 39 + t := ⟨N - 39, by omega⟩
  have hinv := cd_cube_diff_invariant t
  refine ⟨hinv.2.1, ?_⟩
  intro r
  by_cases hr : r < 26
  · rw [hinv.1 r hr]
    exact cd_F39_base.2.2.2.2 r hr
  · have hpos := hinv.2.1 r (by omega)
    have h135 : 0 ≤ coeff r (geom 1 * geom 3 * geom 5) :=
      coeff_mul_nonneg
        (fun i => coeff_mul_nonneg (geom_coeff_nonneg 1) (geom_coeff_nonneg 3) i)
        (geom_coeff_nonneg 5) r
    linarith

/-- Truncation stability in a cleaner form: for `m ≤ t`, `coeff m (B t) = coeff m (B m)`. -/
lemma B_coeff_stable' (m t : ℕ) (ht : m ≤ t) : coeff m (B t) = coeff m (B m) := by
  obtain ⟨s, hs⟩ : ∃ s, t = m + s := ⟨t - m, by omega⟩
  subst hs
  exact B_coeff_stable m s m (by omega)

/-- **Abel bridge (integer form).** For `c : ℕ → ℤ` with `c 0 = 0` and `c k = D` for `k ≥ n`,
`2 * ∑_{k<2M+1} (-1)^k c_k - D = ∑_{j<n} (-1)^(j+1) (c (j+1) - c j)` when `n ≤ M`. -/
lemma abel_bridge_int {c : ℕ → ℤ} {D : ℤ} {n M : ℕ} (hn2 : 2 ≤ n) (hc0 : c 0 = 0)
    (hstab : ∀ k, n ≤ k → c k = D) (hM : n ≤ M) :
    2 * ∑ k ∈ range (2 * M + 1), (-1 : ℤ) ^ k * c k - D
      = ∑ j ∈ range n, (-1 : ℤ) ^ (j + 1) * (c (j + 1) - c j) := by
  have hn1 : n ≤ 2 * M + 1 := by omega
  -- powers of -1 by parity
  have hnp : ∀ m : ℕ, (-1 : ℤ) ^ (2 * m) = 1 := fun m => by rw [pow_mul]; simp
  have hnp1 : ∀ m : ℕ, (-1 : ℤ) ^ (2 * m + 1) = -1 := fun m => by
    rw [show 2 * m + 1 = 2 * m + 1 from rfl, pow_add, hnp m]; simp
  -- LHS: split range(2M+1) at n and stabilize the tail
  have hL : ∑ k ∈ range (2 * M + 1), (-1 : ℤ) ^ k * c k
      = ∑ k ∈ range n, (-1 : ℤ) ^ k * c k + D * (if n % 2 = 0 then 1 else 0) := by
    rw [← sum_range_add_sum_Ico _ hn1]
    have htailc : ∑ k ∈ Finset.Ico n (2 * M + 1), (-1 : ℤ) ^ k * c k
        = D * ∑ k ∈ Finset.Ico n (2 * M + 1), (-1 : ℤ) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk => ?_
      rw [hstab k (Finset.mem_Ico.mp hk).1]; ring
    rw [htailc, sum_Ico_negOnePow n M hn1]
  -- RHS: expand, reindex the shifted sum, and use stabilization
  have hR : ∑ j ∈ range n, (-1 : ℤ) ^ (j + 1) * (c (j + 1) - c j)
      = 2 * ∑ k ∈ range n, (-1 : ℤ) ^ k * c k + (-1 : ℤ) ^ n * D := by
    have hsplit : ∑ j ∈ range n, (-1 : ℤ) ^ (j + 1) * (c (j + 1) - c j)
        = ∑ j ∈ range n, (-1 : ℤ) ^ (j + 1) * c (j + 1) - ∑ j ∈ range n, (-1 : ℤ) ^ (j + 1) * c j := by
      have : ∑ j ∈ range n, (-1 : ℤ) ^ (j + 1) * (c (j + 1) - c j)
          = ∑ j ∈ range n, ((-1 : ℤ) ^ (j + 1) * c (j + 1) - (-1 : ℤ) ^ (j + 1) * c j) := by
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, Finset.sum_sub_distrib]
    have hfirst : ∑ j ∈ range n, (-1 : ℤ) ^ (j + 1) * c (j + 1)
        = ∑ k ∈ Finset.Ico 1 (n + 1), (-1 : ℤ) ^ k * c k := by
      have : ∑ j ∈ range n, (fun k => (-1 : ℤ) ^ k * c k) (j + 1)
          = ∑ k ∈ Finset.Ico 1 (n + 1), (fun k => (-1 : ℤ) ^ k * c k) k := by
        rw [sum_Ico_eq_sum_range]; simp [Nat.add_comm]
      simpa using this
    have hIco : ∑ k ∈ Finset.Ico 1 (n + 1), (-1 : ℤ) ^ k * c k
        = ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * c k - c 0 := by
      have h1 : ∑ k ∈ range 1, (-1 : ℤ) ^ k * c k + ∑ k ∈ Finset.Ico 1 (n + 1), (-1 : ℤ) ^ k * c k
          = ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * c k :=
        sum_range_add_sum_Ico _ (by omega)
      have h0 : ∑ k ∈ range 1, (-1 : ℤ) ^ k * c k = c 0 := by simp
      linarith
    have hlast : ∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * c k
        = ∑ k ∈ range n, (-1 : ℤ) ^ k * c k + (-1 : ℤ) ^ n * c n := Finset.sum_range_succ _ _
    have hsec : ∑ j ∈ range n, (-1 : ℤ) ^ (j + 1) * c j = -∑ k ∈ range n, (-1 : ℤ) ^ k * c k := by
      have : ∑ j ∈ range n, (-1 : ℤ) ^ (j + 1) * c j
          = ∑ j ∈ range n, -((-1 : ℤ) ^ j * c j) := by
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, Finset.sum_neg_distrib]
    rw [hsplit, hfirst, hIco, hlast, hsec, hc0, hstab n (Nat.le_refl n)]
    ring
  rw [hL, hR]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    have hσ : (if (2 * m) % 2 = 0 then (1 : ℤ) else 0) = 1 := by simp
    rw [hσ, hnp m]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    have hσ : (if (2 * m + 1) % 2 = 0 then (1 : ℤ) else 0) = 0 := by simp
    rw [hσ, hnp1 m]; ring

/-- Step-4 coefficient bound: `-coeff n ((1-X)^3 * B N) ≤ 2 * coeff n (P n)`, using the cube_diff
conjugate inequality convolved with the non-negative `Ev N`. -/
lemma cube_diff_B_bound (N n : ℕ) (hN : 39 ≤ N) (hnP : n ≤ 2 * N + 1) :
    -coeff n ((1 - X) ^ 3 * B N) ≤ 2 * coeff n (P n) := by
  have hn2 : 2 ≤ N := by omega
  have hAG : ∀ r, 0 ≤ coeff r ((1-X)^3 * P N) + 2 * coeff r (geom 1 * geom 3 * geom 5) := by
    intro r; linarith [(cube_diff_P_ge N hN).2 r]
  have hnn := conv_add_nonneg hAG (fun j => coeff_Ev_nonneg N j) n
  have hcube : ((1-X)^3 * P N) * Ev N = (1-X)^3 * B N := by rw [B_eq_P_mul_Ev]; ring
  rw [hcube] at hnn
  have hGEv : coeff n (geom 1 * geom 3 * geom 5 * Ev N) ≤ coeff n (P (2 * N + 1)) :=
    coeff_geom135_Ev_le_P N n hn2
  have hPstab : coeff n (P (2 * N + 1)) = coeff n (P n) := P_coeff_stable' n (2 * N + 1) hnP
  linarith

/-- Shifting the coefficient index up by 2 compensates multiplying by `X ^ 2`. -/
lemma coeff_shift_two (T : PowerSeries ℤ) (k m : ℕ) :
    coeff m (X ^ k * T) = coeff (m + 2) (X ^ (k + 2) * T) := by
  rw [coeff_X_pow_mul', coeff_X_pow_mul']
  by_cases h : k ≤ m
  · rw [if_pos h, if_pos (by omega)]
    exact congrArg (fun r => coeff r T) (by omega : m - k = (m + 2) - (k + 2))
  · rw [if_neg h, if_neg (by omega)]

/-- Short for the `A`-part of `U (j+1) - U j` at coefficient `n`. -/
def Aterm (j n : ℕ) : ℤ := coeff n (X ^ (j + 2) * U (j + 1))
/-- Short for the `B`-part of `U (j+1) - U j` at coefficient `n`. -/
def Bterm (j n : ℕ) : ℤ := coeff n (X ^ (2 * j + 2) * (U j * geom (2 * j + 2)))

/-- Cross-level monotonicity of the `B`-term: `Bterm j (n-2) ≤ Bterm (j+1) n` for `n ≥ 2`. -/
lemma Bterm_cross_le (j n : ℕ) (hn : 2 ≤ n) : Bterm j (n - 2) ≤ Bterm (j + 1) n := by
  have hshift : coeff (n - 2) (X ^ (2 * j + 2) * (U j * geom (2 * j + 2)))
      = coeff n (X ^ (2 * j + 4) * (U j * geom (2 * j + 2))) := by
    have h := coeff_shift_two (U j * geom (2 * j + 2)) (2 * j + 2) (n - 2)
    rwa [Nat.sub_add_cancel hn, show (2 * j + 2 + 2 : ℕ) = 2 * j + 4 from by ring] at h
  have hU : U (j + 1) = U j * geom (j + 2) * geom (2 * j + 2) := U_succ j
  have hF : ∀ r, 0 ≤ coeff r (U j * geom (2 * j + 2)) :=
    fun r => coeff_mul_nonneg (coeff_U_nonneg j) (geom_coeff_nonneg (2 * j + 2)) r
  have hpt : ∀ i, coeff i (U j * geom (2 * j + 2)) ≤ coeff i (U (j + 1) * geom (2 * j + 4)) := by
    intro i
    have hF2 : ∀ r, 0 ≤ coeff r ((U j * geom (2 * j + 2)) * geom (j + 2)) :=
      fun r => coeff_mul_nonneg hF (geom_coeff_nonneg (j + 2)) r
    calc coeff i (U j * geom (2 * j + 2))
        ≤ coeff i ((U j * geom (2 * j + 2)) * geom (j + 2)) := coeff_le_mul_geom hF (by omega) i
      _ ≤ coeff i (((U j * geom (2 * j + 2)) * geom (j + 2)) * geom (2 * j + 4)) :=
          coeff_le_mul_geom hF2 (by omega) i
      _ = coeff i (U (j + 1) * geom (2 * j + 4)) := by congr 1; rw [hU]; ring
  have hR : (2 * (j + 1) + 2 : ℕ) = 2 * j + 4 := by ring
  simp only [Bterm, hR]
  rw [hshift]
  exact coeff_Xpow_mul_le hpt

/-- Cross-level monotonicity with error for the `A`-term (Point 1 of Step 2). -/
lemma Aterm_cross_le (j n : ℕ) (hn : 2 ≤ n) :
    Aterm j (n - 2) ≤ Aterm (j + 1) n + coeff n (X ^ (j + 4) * Ev (j + 1)) := by
  have hL : Aterm j (n - 2) = coeff n (X ^ (j + 3) * (X * U (j + 1))) := by
    have h := coeff_shift_two (U (j + 1)) (j + 2) (n - 2)
    rw [Nat.sub_add_cancel hn, show (j + 2 + 2 : ℕ) = j + 4 from by ring] at h
    simp only [Aterm]; rw [h]; congr 1; ring
  have hpt : ∀ i, coeff i (X * U (j + 1)) ≤ coeff i (U (j + 2) + X * Ev (j + 1)) := by
    intro i
    have h := coeff_X_mul_U_le (j + 1) i
    have eU : U ((j + 1) + 1) = U (j + 2) := congrArg U (by omega)
    rw [eU] at h
    have e : coeff i (U (j + 2) + X * Ev (j + 1))
        = coeff i (U (j + 2)) + coeff i (X * Ev (j + 1)) := rfl
    linarith
  have hineq : coeff n (X ^ (j + 3) * (X * U (j + 1)))
      ≤ coeff n (X ^ (j + 3) * (U (j + 2) + X * Ev (j + 1))) := coeff_Xpow_mul_le hpt
  have hsplit : coeff n (X ^ (j + 3) * (U (j + 2) + X * Ev (j + 1)))
      = Aterm (j + 1) n + coeff n (X ^ (j + 4) * Ev (j + 1)) := by
    have e1 : X ^ (j + 3) * (U (j + 2) + X * Ev (j + 1))
        = X ^ (j + 3) * U (j + 2) + X ^ (j + 4) * Ev (j + 1) := by ring
    have e2 : coeff n (X ^ (j + 3) * U (j + 2) + X ^ (j + 4) * Ev (j + 1))
        = coeff n (X ^ (j + 3) * U (j + 2)) + coeff n (X ^ (j + 4) * Ev (j + 1)) := rfl
    have e3 : coeff n (X ^ (j + 3) * U (j + 2)) = Aterm (j + 1) n := by
      simp only [Aterm]
    rw [e1, e2, e3]
  calc Aterm j (n - 2)
      = coeff n (X ^ (j + 3) * (X * U (j + 1))) := hL
    _ ≤ coeff n (X ^ (j + 3) * (U (j + 2) + X * Ev (j + 1))) := hineq
    _ = Aterm (j + 1) n + coeff n (X ^ (j + 4) * Ev (j + 1)) := hsplit

/-- Domination: each coefficient of `∑_{j<n} X^(j+4)` is at most that of `geom 1` (which is `1`). -/
lemma coeff_sum_Xpow_add_four_le_geom1 (n r : ℕ) :
    coeff r (∑ j ∈ range n, X ^ (j + 4)) ≤ coeff r (geom 1) := by
  rw [coeff_sum_finset]
  have hg : coeff r (geom 1) = 1 := by rw [geom_coeff]; simp
  rw [hg]
  have hterm : ∀ j ∈ range n, coeff r (X ^ (j + 4)) = if r = j + 4 then (1 : ℤ) else 0 := by
    intro j _; simp
  rw [Finset.sum_congr rfl hterm]
  have hsub : ((range n).filter (fun j => r = j + 4)) ⊆ {r - 4} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_singleton]; omega
  have hcard : ((range n).filter (fun j => r = j + 4)).card ≤ 1 :=
    Nat.le_trans (Finset.card_le_card hsub) (by rw [Finset.card_singleton])
  have hsum : ∑ j ∈ range n, (if r = j + 4 then (1 : ℤ) else 0)
      = (((range n).filter (fun j => r = j + 4)).card : ℤ) := by
    rw [Finset.sum_boole]
  rw [hsum]; exact_mod_cast hcard

/-- The Step-2 error sum is bounded by `ordPart n = coeff n (P n)`. -/
lemma err_sum_le_ordPart (n : ℕ) :
    ∑ j ∈ range n, coeff n (X ^ (j + 4) * Ev (j + 1)) ≤ coeff n (P n) := by
  have hstep : ∑ j ∈ range n, coeff n (X ^ (j + 4) * Ev (j + 1))
      ≤ ∑ j ∈ range n, coeff n (X ^ (j + 4) * Ev n) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hjn : j + 1 ≤ n := by
      simp only [Finset.mem_range] at hj; omega
    exact coeff_Xpow_mul_le (fun i => coeff_Ev_le (j + 1) n hjn i)
  have hprod : ∑ j ∈ range n, coeff n (X ^ (j + 4) * Ev n)
      = coeff n ((∑ j ∈ range n, X ^ (j + 4)) * Ev n) := by
    rw [Finset.sum_mul, coeff_sum_finset]
  have hgeo : coeff n ((∑ j ∈ range n, X ^ (j + 4)) * Ev n) ≤ coeff n (geom 1 * Ev n) :=
    coeff_mul_le_of_le (fun i => coeff_sum_Xpow_add_four_le_geom1 n i)
      (fun j => coeff_Ev_nonneg n j) n
  have hP : coeff n (geom 1 * Ev n) ≤ coeff n (P (2 * n + 1)) := coeff_geom1_Ev_le_P n n
  have hstab : coeff n (P (2 * n + 1)) = coeff n (P n) := P_coeff_stable' n (2 * n + 1) (by omega)
  linarith

/-- The difference `U (j+1) - U j` read at coefficient `m`. -/
def dTerm (j m : ℕ) : ℤ := coeff m (U (j + 1)) - coeff m (U j)
/-- The per-term error appearing in the `A`-term cross-level bound. -/
def errTerm (j n : ℕ) : ℤ := coeff n (X ^ (j + 4) * Ev (j + 1))

lemma dTerm_nonneg (j m : ℕ) : 0 ≤ dTerm j m := by
  simp only [dTerm]; linarith [coeff_U_succ_le j m]

lemma errTerm_nonneg (j n : ℕ) : 0 ≤ errTerm j n := by
  simp only [errTerm]
  exact coeff_mul_nonneg (fun i => coeff_Xpow_nonneg (j + 4) i)
    (fun i => coeff_Ev_nonneg (j + 1) i) n

/-- `d j m` decomposes into the `A`- and `B`-terms. -/
lemma dTerm_eq (j m : ℕ) : dTerm j m = Aterm j m + Bterm j m := by
  simp only [dTerm, Aterm, Bterm]; exact coeff_U_succ_sub j m

/-- Telescoping: `∑_{j<n} (f (j+1) - f j) = f n - f 0`. -/
lemma sum_range_telescope (f : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ range n, (f (j + 1) - f j) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    abel

/-- `∑_{j<n} dTerm j m = coeff m (U n) - coeff m (U 0)`. -/
lemma sum_dTerm_telescope (m n : ℕ) :
    ∑ j ∈ range n, dTerm j m = coeff m (U n) - coeff m (U 0) := by
  have hd : ∀ j ∈ range n, dTerm j m = coeff m (U (j + 1)) - coeff m (U j) := by
    intro j _; simp only [dTerm]
  rw [Finset.sum_congr rfl hd]
  exact sum_range_telescope (fun k => coeff m (U k)) n

/-- `coeff m (U 0) = 0` for `m ≥ 1` (since `U 0 = 1`). -/
lemma coeff_U_zero_of_pos (m : ℕ) (hm : 1 ≤ m) : coeff m (U 0) = 0 := by
  have hU0 : U 0 = 1 := by simp [U]
  rw [hU0]
  rcases m with _ | k
  · omega
  · simp

/-- `∑_{j<n} dTerm j m = coeff m (U n)` for `m ≥ 1`. -/
lemma sum_dTerm_eq_coeff_U (m n : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ range n, dTerm j m = coeff m (U n) := by
  rw [sum_dTerm_telescope, coeff_U_zero_of_pos m hm]
  omega

/-- Pointwise same-level monotonicity: `dTerm j (n-2) ≤ dTerm j n` for `n ≥ 2`. -/
lemma dTerm_sub_two_le (j n : ℕ) (hn : 2 ≤ n) : dTerm j (n - 2) ≤ dTerm j n := by
  rw [dTerm_eq, dTerm_eq]
  have ha : Aterm j (n - 2) ≤ Aterm j n := coeff_Xpow_U_sub_two_le j n hn
  have hb : Bterm j (n - 2) ≤ Bterm j n := coeff_Bterm_sub_two_le j n hn
  linarith

/-- Pointwise cross-parity bound: `dTerm j (n-2) ≤ dTerm (j+1) n + errTerm j n` for `n ≥ 2`. -/
lemma dTerm_cross (j n : ℕ) (hn : 2 ≤ n) :
    dTerm j (n - 2) ≤ dTerm (j + 1) n + errTerm j n := by
  have hdj : dTerm j (n - 2) = Aterm j (n - 2) + Bterm j (n - 2) := dTerm_eq j (n - 2)
  have hdj1 : dTerm (j + 1) n = Aterm (j + 1) n + Bterm (j + 1) n := dTerm_eq (j + 1) n
  have he : errTerm j n = coeff n (X ^ (j + 4) * Ev (j + 1)) := rfl
  rw [hdj, hdj1, he]
  linarith [Aterm_cross_le j n hn, Bterm_cross_le j n hn]

/-- The endpoint term vanishes: `dTerm (n-1) (n-2) = 0` for `n ≥ 3`. -/
lemma dTerm_endpoint_zero (n : ℕ) (hn : 3 ≤ n) : dTerm (n - 1) (n - 2) = 0 := by
  have hd : dTerm (n - 1) (n - 2)
      = coeff (n - 2) (U ((n - 1) + 1)) - coeff (n - 2) (U (n - 1)) := by simp [dTerm]
  rw [hd, coeff_U_succ_sub]
  have hz1 : coeff (n - 2) (X ^ ((n - 1) + 2) * U ((n - 1) + 1)) = 0 := by
    rw [coeff_X_pow_mul', if_neg]; omega
  have hz2 : coeff (n - 2) (X ^ (2 * (n - 1) + 2) * (U (n - 1) * geom (2 * (n - 1) + 2))) = 0 := by
    rw [coeff_X_pow_mul', if_neg]; omega
  linarith

/-- Reindexing: `∑_{j<n-1} g (j+1) = ∑_{k ∈ Ico 1 n} g k` for `n ≥ 1`. -/
lemma sum_Ico_shift (n : ℕ) (hn : 1 ≤ n) (g : ℕ → ℤ) :
    ∑ j ∈ range (n - 1), g (j + 1) = ∑ k ∈ Ico 1 n, g k := by
  have h : ∑ j ∈ range (n - 1), g (j + 1)
      = ∑ k ∈ Ico 1 ((n - 1) + 1), g k := by
    rw [sum_Ico_eq_sum_range]; simp [Nat.add_comm]
  rwa [show ((n - 1) + 1 : ℕ) = n from by omega] at h

/-- Parity fact used in the cross-parity reindexing. -/
lemma mod_two_add_one (j : ℕ) : ((j + 1) % 2 = 1) ↔ (j % 2 = 0) := by omega

/-- **Cross-parity transfer (even source).** `En2 ≤ On + ordPart` for `n ≥ 3`. -/
lemma En2_le_On_add (n : ℕ) (hn : 3 ≤ n) :
    ∑ j ∈ range n, (if j % 2 = 0 then dTerm j (n - 2) else 0)
      ≤ (∑ k ∈ range n, if k % 2 = 1 then dTerm k n else 0) + coeff n (P n) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  -- split off the endpoint `j = n - 1` (which vanishes)
  have hsplit : ∑ j ∈ range n, (if j % 2 = 0 then dTerm j (n - 2) else 0)
      = (∑ j ∈ range (n - 1), (if j % 2 = 0 then dTerm j (n - 2) else 0))
        + (if (n - 1) % 2 = 0 then dTerm (n - 1) (n - 2) else 0) := by
    conv => lhs; rw [show n = (n - 1) + 1 from by omega]
    exact Finset.sum_range_succ _ _
  have hend : (if (n - 1) % 2 = 0 then dTerm (n - 1) (n - 2) else 0) = 0 := by
    split
    · exact dTerm_endpoint_zero n hn
    · rfl
  rw [hsplit, hend]; simp only [add_zero]
  -- pointwise cross bound on the front segment
  have hpoint : ∀ j, (if j % 2 = 0 then dTerm j (n - 2) else 0)
      ≤ (if j % 2 = 0 then dTerm (j + 1) n else 0)
        + (if j % 2 = 0 then errTerm j n else 0) := by
    intro j; by_cases hj : j % 2 = 0
    · rw [if_pos hj, if_pos hj, if_pos hj]; exact dTerm_cross j n hn2
    · rw [if_neg hj, if_neg hj, if_neg hj]; omega
  have hfront : (∑ j ∈ range (n - 1), (if j % 2 = 0 then dTerm j (n - 2) else 0))
      ≤ (∑ j ∈ range (n - 1), (if j % 2 = 0 then dTerm (j + 1) n else 0))
        + (∑ j ∈ range (n - 1), (if j % 2 = 0 then errTerm j n else 0)) := by
    calc (∑ j ∈ range (n - 1), (if j % 2 = 0 then dTerm j (n - 2) else 0))
        ≤ ∑ j ∈ range (n - 1), ((if j % 2 = 0 then dTerm (j + 1) n else 0)
            + (if j % 2 = 0 then errTerm j n else 0)) :=
          Finset.sum_le_sum fun j _ => hpoint j
      _ = (∑ j ∈ range (n - 1), (if j % 2 = 0 then dTerm (j + 1) n else 0))
          + (∑ j ∈ range (n - 1), (if j % 2 = 0 then errTerm j n else 0)) :=
          Finset.sum_add_distrib
  -- bound the shifted `A`-part by the odd sum at level `n`
  have hGnn : ∀ k, 0 ≤ (if k % 2 = 1 then dTerm k n else 0) := by
    intro k; by_cases hk : k % 2 = 1
    · rw [if_pos hk]; exact dTerm_nonneg k n
    · rw [if_neg hk]
  have hA : (∑ j ∈ range (n - 1), (if j % 2 = 0 then dTerm (j + 1) n else 0))
      ≤ ∑ k ∈ range n, (if k % 2 = 1 then dTerm k n else 0) := by
    have hreind : (∑ j ∈ range (n - 1), (if j % 2 = 0 then dTerm (j + 1) n else 0))
        = ∑ k ∈ Ico 1 n, (if k % 2 = 1 then dTerm k n else 0) := by
      rw [← sum_Ico_shift n hn1]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpar : (j % 2 = 0) ↔ ((j + 1) % 2 = 1) := by omega
      by_cases hj : j % 2 = 0
      · rw [if_pos hj, if_pos (hpar.mp hj)]
      · rw [if_neg hj, if_neg (mt hpar.mpr hj)]
    have hsub : Ico 1 n ⊆ range n := by
      intro k hk; simp only [mem_Ico, mem_range] at *; omega
    rw [hreind]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hGnn _)
  -- bound the error part by `ordPart`
  have hB : (∑ j ∈ range (n - 1), (if j % 2 = 0 then errTerm j n else 0)) ≤ coeff n (P n) := by
    calc (∑ j ∈ range (n - 1), (if j % 2 = 0 then errTerm j n else 0))
        ≤ ∑ j ∈ range (n - 1), errTerm j n := by
          refine Finset.sum_le_sum fun j _ => ?_
          split
          · exact le_refl _
          · exact errTerm_nonneg j n
      _ ≤ ∑ j ∈ range n, errTerm j n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj; simp only [mem_range] at *; omega
          · intro j _ _; exact errTerm_nonneg j n
      _ ≤ coeff n (P n) := by
          have hdef : ∑ j ∈ range n, errTerm j n
              = ∑ j ∈ range n, coeff n (X ^ (j + 4) * Ev (j + 1)) :=
            Finset.sum_congr rfl fun _ _ => rfl
          rw [hdef]; exact err_sum_le_ordPart n
  linarith

/-- **Cross-parity transfer (odd source).** `On2 ≤ En + ordPart` for `n ≥ 3`. -/
lemma On2_le_En_add (n : ℕ) (hn : 3 ≤ n) :
    ∑ j ∈ range n, (if j % 2 = 1 then dTerm j (n - 2) else 0)
      ≤ (∑ k ∈ range n, if k % 2 = 0 then dTerm k n else 0) + coeff n (P n) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hsplit : ∑ j ∈ range n, (if j % 2 = 1 then dTerm j (n - 2) else 0)
      = (∑ j ∈ range (n - 1), (if j % 2 = 1 then dTerm j (n - 2) else 0))
        + (if (n - 1) % 2 = 1 then dTerm (n - 1) (n - 2) else 0) := by
    conv => lhs; rw [show n = (n - 1) + 1 from by omega]
    exact Finset.sum_range_succ _ _
  have hend : (if (n - 1) % 2 = 1 then dTerm (n - 1) (n - 2) else 0) = 0 := by
    split
    · exact dTerm_endpoint_zero n hn
    · rfl
  rw [hsplit, hend]; simp only [add_zero]
  have hpoint : ∀ j, (if j % 2 = 1 then dTerm j (n - 2) else 0)
      ≤ (if j % 2 = 1 then dTerm (j + 1) n else 0)
        + (if j % 2 = 1 then errTerm j n else 0) := by
    intro j; by_cases hj : j % 2 = 1
    · rw [if_pos hj, if_pos hj, if_pos hj]; exact dTerm_cross j n hn2
    · rw [if_neg hj, if_neg hj, if_neg hj]; omega
  have hfront : (∑ j ∈ range (n - 1), (if j % 2 = 1 then dTerm j (n - 2) else 0))
      ≤ (∑ j ∈ range (n - 1), (if j % 2 = 1 then dTerm (j + 1) n else 0))
        + (∑ j ∈ range (n - 1), (if j % 2 = 1 then errTerm j n else 0)) := by
    calc (∑ j ∈ range (n - 1), (if j % 2 = 1 then dTerm j (n - 2) else 0))
        ≤ ∑ j ∈ range (n - 1), ((if j % 2 = 1 then dTerm (j + 1) n else 0)
            + (if j % 2 = 1 then errTerm j n else 0)) :=
          Finset.sum_le_sum fun j _ => hpoint j
      _ = (∑ j ∈ range (n - 1), (if j % 2 = 1 then dTerm (j + 1) n else 0))
          + (∑ j ∈ range (n - 1), (if j % 2 = 1 then errTerm j n else 0)) :=
          Finset.sum_add_distrib
  have hGnn : ∀ k, 0 ≤ (if k % 2 = 0 then dTerm k n else 0) := by
    intro k; by_cases hk : k % 2 = 0
    · rw [if_pos hk]; exact dTerm_nonneg k n
    · rw [if_neg hk]
  have hA : (∑ j ∈ range (n - 1), (if j % 2 = 1 then dTerm (j + 1) n else 0))
      ≤ ∑ k ∈ range n, (if k % 2 = 0 then dTerm k n else 0) := by
    have hreind : (∑ j ∈ range (n - 1), (if j % 2 = 1 then dTerm (j + 1) n else 0))
        = ∑ k ∈ Ico 1 n, (if k % 2 = 0 then dTerm k n else 0) := by
      rw [← sum_Ico_shift n hn1]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpar : (j % 2 = 1) ↔ ((j + 1) % 2 = 0) := by omega
      by_cases hj : j % 2 = 1
      · rw [if_pos hj, if_pos (hpar.mp hj)]
      · rw [if_neg hj, if_neg (mt hpar.mpr hj)]
    have hsub : Ico 1 n ⊆ range n := by
      intro k hk; simp only [mem_Ico, mem_range] at *; omega
    rw [hreind]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hGnn _)
  have hB : (∑ j ∈ range (n - 1), (if j % 2 = 1 then errTerm j n else 0)) ≤ coeff n (P n) := by
    calc (∑ j ∈ range (n - 1), (if j % 2 = 1 then errTerm j n else 0))
        ≤ ∑ j ∈ range (n - 1), errTerm j n := by
          refine Finset.sum_le_sum fun j _ => ?_
          split
          · exact le_refl _
          · exact errTerm_nonneg j n
      _ ≤ ∑ j ∈ range n, errTerm j n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj; simp only [mem_range] at *; omega
          · intro j _ _; exact errTerm_nonneg j n
      _ ≤ coeff n (P n) := by
          have hdef : ∑ j ∈ range n, errTerm j n
              = ∑ j ∈ range n, coeff n (X ^ (j + 4) * Ev (j + 1)) :=
            Finset.sum_congr rfl fun _ _ => rfl
          rw [hdef]; exact err_sum_le_ordPart n
  linarith

/-- Same-parity monotonicity (even): `En2 ≤ En` for `n ≥ 3`. -/
lemma En2_le_En (n : ℕ) (hn : 3 ≤ n) :
    ∑ j ∈ range n, (if j % 2 = 0 then dTerm j (n - 2) else 0)
      ≤ ∑ j ∈ range n, (if j % 2 = 0 then dTerm j n else 0) := by
  refine Finset.sum_le_sum fun j _ => ?_
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · rw [if_pos hj, if_pos hj]; exact dTerm_sub_two_le j n (by omega)
  · have e1 : (if j % 2 = 0 then dTerm j (n - 2) else (0 : ℤ)) = 0 := by simp [hj]
    have e2 : (if j % 2 = 0 then dTerm j n else (0 : ℤ)) = 0 := by simp [hj]
    linarith

/-- Same-parity monotonicity (odd): `On2 ≤ On` for `n ≥ 3`. -/
lemma On2_le_En_swap (n : ℕ) (hn : 3 ≤ n) :
    ∑ j ∈ range n, (if j % 2 = 1 then dTerm j (n - 2) else 0)
      ≤ ∑ j ∈ range n, (if j % 2 = 1 then dTerm j n else 0) := by
  refine Finset.sum_le_sum fun j _ => ?_
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · have e1 : (if j % 2 = 1 then dTerm j (n - 2) else (0 : ℤ)) = 0 := by simp [hj]
    have e2 : (if j % 2 = 1 then dTerm j n else (0 : ℤ)) = 0 := by simp [hj]
    linarith
  · rw [if_pos hj, if_pos hj]; exact dTerm_sub_two_le j n (by omega)

/-- Splitting a sum into its even- and odd-index parts. -/
lemma sum_even_odd_split (f : ℕ → ℤ) (n : ℕ) :
    (∑ j ∈ range n, (if j % 2 = 0 then f j else 0))
      + (∑ j ∈ range n, (if j % 2 = 1 then f j else 0))
    = ∑ j ∈ range n, f j := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;> simp [hj]

/-- The alternating first-difference sum equals `On - En`. -/
lemma alt_sum_eq (f : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ range n, (-1 : ℤ) ^ (j + 1) * f j
      = (∑ j ∈ range n, if j % 2 = 1 then f j else 0)
        - (∑ j ∈ range n, if j % 2 = 0 then f j else 0) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : (-1 : ℤ) ^ (j + 1) = if j % 2 = 0 then -1 else 1 := by
    rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    · rw [negOnePow_int]; simp [hj, show (j + 1) % 2 = 1 from by omega]
    · rw [negOnePow_int]; simp [hj, show (j + 1) % 2 = 0 from by omega]
  rw [hp]
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;> simp [hj]

/-- **Step 2 (pairing bound).** For `n ≥ 3`, the alternating first-difference sum is at most
the drop `coeff n(U n) - coeff (n-2)(U n)` plus `ordPart n`. -/
lemma step2_abs_le (n : ℕ) (hn : 3 ≤ n) :
    |∑ j ∈ range n, (-1 : ℤ) ^ (j + 1) * dTerm j n|
      ≤ (coeff n (U n) - coeff (n - 2) (U n)) + coeff n (P n) := by
  have hn1 : 1 ≤ n := by omega
  set En := ∑ j ∈ range n, (if j % 2 = 0 then dTerm j n else 0) with hEn
  set On := ∑ j ∈ range n, (if j % 2 = 1 then dTerm j n else 0) with hOn
  set En2 := ∑ j ∈ range n, (if j % 2 = 0 then dTerm j (n - 2) else 0) with hEn2
  set On2 := ∑ j ∈ range n, (if j % 2 = 1 then dTerm j (n - 2) else 0) with hOn2
  -- the alternating sum equals `On - En`
  have hAlt : ∑ j ∈ range n, (-1 : ℤ) ^ (j + 1) * dTerm j n = On - En := by
    rw [alt_sum_eq, hOn, hEn]
  -- telescoping equalities
  have hA : En + On = coeff n (U n) := by
    rw [hEn, hOn, sum_even_odd_split]; exact sum_dTerm_eq_coeff_U n n hn1
  have hB : En2 + On2 = coeff (n - 2) (U n) := by
    rw [hEn2, hOn2, sum_even_odd_split]
    exact sum_dTerm_eq_coeff_U (n - 2) n (by omega)
  -- the four transfer inequalities
  have s1 : En2 ≤ En := by rw [hEn2, hEn]; exact En2_le_En n hn
  have s2 : On2 ≤ On := by rw [hOn2, hOn]; exact On2_le_En_swap n hn
  have c0 : En2 ≤ On + coeff n (P n) := by rw [hEn2]; exact En2_le_On_add n hn
  have c1 : On2 ≤ En + coeff n (P n) := by rw [hOn2]; exact On2_le_En_add n hn
  -- assemble the two one-sided bounds and apply `abs_le`
  have bUp : On - En ≤ (coeff n (U n) - coeff (n - 2) (U n)) + coeff n (P n) := by
    linarith
  have bLo : -((coeff n (U n) - coeff (n - 2) (U n)) + coeff n (P n)) ≤ On - En := by
    linarith
  rw [hAlt]
  exact abs_le.mpr ⟨bLo, bUp⟩

end

theorem OMA.solution : OMA.R_oeis_a391794_R1.H1 := by
  unfold OMA.R_oeis_a391794_R1.H1
  intro g ordPart a b ha hb n hn
  have hg : g = geom := by funext m; rfl
  rw [hg] at ha hb
  -- ordPart n = coeff n (P n)
  have hord : ordPart n = coeff n (P n) := by
    have : ordPart = fun k => coeff k (P k) := by
      funext k
      rfl
    rw [this]
  -- b n = coeff n (B n)
  have hbn : b n = coeff n (B n) := by
    have : B n = ∏ k ∈ range n, (geom (k + 1) * geom (2 * k + 2)) := rfl
    rw [this]
    exact hb n
  -- (1) Abel bridge: express `a n` via the stabilized alternating sum, and stabilize `coeff n (U k)`.
  obtain ⟨M₀, hM₀⟩ := ha n
  set M := max M₀ n with hMdef
  have hM0 : M₀ ≤ M := le_max_left _ _
  have hMn : n ≤ M := le_max_right _ _
  have haM : coeff n (∑ k ∈ range (2 * M + 1), (-1 : PowerSeries ℤ) ^ k * U k) = a n := by
    simpa [U] using hM₀ M hM0
  have hbB : ∀ m, b m = coeff m (B m) := by
    intro m; have : B m = ∏ k ∈ range m, (geom (k + 1) * geom (2 * k + 2)) := rfl
    rw [this]; exact hb m
  have hstab : ∀ k, n ≤ k → coeff n (U k) = b n - b (n - 1) := by
    intro k hk
    have h1 := coeff_U_eq_D n k (by omega : 1 ≤ n) hk
    have h3 : coeff (n - 1) (B n) = coeff (n - 1) (B (n - 1)) := B_coeff_stable' (n - 1) n (by omega)
    rw [h1, (hbB n).symm, h3, (hbB (n - 1)).symm]
  -- connect `a n` to the coefficient sum via `ha`, then apply the Abel bridge
  have hc0 : coeff n (U 0) = 0 := by
    have hU0 : U 0 = 1 := by simp [U]
    rw [hU0]; simp; omega
  have ha_eq : a n = ∑ k ∈ range (2 * M + 1), (-1 : ℤ) ^ k * coeff n (U k) := by
    rw [eq_comm, ← coeff_sum_range_U]; exact haM
  have hbridge : 2 * a n - (b n - b (n - 1))
      = ∑ j ∈ range n, (-1 : ℤ) ^ (j + 1) * (coeff n (U (j + 1)) - coeff n (U j)) := by
    have := abel_bridge_int (c := fun k => coeff n (U k)) (D := b n - b (n - 1))
      (by omega) hc0 hstab hMn
    rw [← ha_eq] at this; exact this
  -- connect the alternating sum to `dTerm`
  have hlhs : 2 * a n - (b n - b (n - 1))
      = ∑ j ∈ range n, (-1 : ℤ) ^ (j + 1) * dTerm j n := by
    rw [hbridge]; refine Finset.sum_congr rfl fun j _ => rfl
  rcases Nat.lt_or_ge n 3 with hn3 | hn3
  · -- remaining case: `n = 2` (since `2 ≤ n < 3`)
    have hn2 : n = 2 := by omega
    subst hn2
    have h21 : (2 : ℕ) - 1 = 1 := by norm_num
    have h22 : (2 : ℕ) - 2 = 0 := by norm_num
    have hc0 : coeff 0 (B 0) = 1 := by
      have hB0 : B 0 = 1 := by simp [B]
      rw [hB0]; simp
    have hb0 : b 0 = 1 := by
      have h := hbB 0; rw [h]; exact hc0
    have hc1 : coeff 1 (B 1) = 1 := by
      have hB1 : B 1 = geom 1 * geom 2 := by simp [B]
      rw [hB1, coeff_mul]; simp only [geom_coeff]; decide
    have hb1 : b 1 = 1 := by
      have h := hbB 1; rw [h]; exact hc1
    have hord2 : 0 ≤ ordPart 2 := by
      have e : ordPart 2 = coeff 2 (P 2) := by
        have : ordPart = fun k => coeff k (P k) := by funext k; rfl
        rw [this]
      rw [e]; exact coeff_P_nonneg 2 2
    -- crude bound: |2*a 2 - (b 2 - b 1)| ≤ coeff 2 (U 2) = b 2 - b 1
    have hu : coeff 2 (U 2) = b 2 - b 1 := by
      have h := hstab 2 (Nat.le_refl 2); rwa [h21] at h
    have hl : 2 * a 2 - (b 2 - b 1) = ∑ j ∈ range 2, (-1 : ℤ) ^ (j + 1) * dTerm j 2 := by
      rw [h21] at hlhs; exact hlhs
    have hcrude : |2 * a 2 - (b 2 - b 1)| ≤ b 2 - b 1 := by
      rw [hl]
      calc |∑ j ∈ range 2, (-1 : ℤ) ^ (j + 1) * dTerm j 2|
          ≤ ∑ j ∈ range 2, |(-1 : ℤ) ^ (j + 1) * dTerm j 2| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ range 2, dTerm j 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [abs_mul]
            have h1 : |(-1 : ℤ) ^ (j + 1)| = 1 := by
              rw [negOnePow_int]; split <;> simp
            rw [h1, one_mul, abs_of_nonneg (dTerm_nonneg j 2)]
        _ = coeff 2 (U 2) := sum_dTerm_eq_coeff_U 2 2 (by norm_num)
        _ = b 2 - b 1 := hu
    -- tail: b 2 - b 1 ≤ 2*|b 2 - 2*b 1 + b 0| + 16*(ordPart 2 + 1)
    have heq : b 2 - 2 * b 1 + b 0 = b 2 - b 1 := by linarith
    rw [h21, h22, heq]
    have hp : (0 : ℤ) ≤ 16 * (ordPart 2 + 1) :=
      mul_nonneg (by norm_num) (by linarith)
    linarith [le_abs_self (b 2 - b 1), abs_nonneg (b 2 - b 1)]
  · -- main case `3 ≤ n`
    set N := n + 39 with hNdef
    have hN : 39 ≤ N := by omega
    have hnn : n ≤ N := by omega
    have hbN : ∀ m, m ≤ N → coeff m (B N) = b m := by
      intro m hm; rw [B_coeff_stable' m N hm]; exact (hbB m).symm
    have eUn : coeff n (U n) = b n - b (n - 1) := hstab n (Nat.le_refl n)
    have eUn2 : coeff (n - 2) (U n) = b (n - 2) - b (n - 3) := by
      have h1 := coeff_U_eq_D (n - 2) n (by omega) (by omega)
      rw [h1]
      have hc1 : coeff (n - 2) (B (n - 2)) = b (n - 2) := (hbB (n - 2)).symm
      have hc2 : coeff (n - 2 - 1) (B (n - 2)) = b (n - 3) := by
        rw [show (n - 2 - 1 : ℕ) = n - 3 from by omega]
        rw [B_coeff_stable' (n - 3) (n - 2) (by omega)]
        exact (hbB (n - 3)).symm
      rw [hc1, hc2]
    have ecube : coeff n ((1 - X) ^ 3 * B N)
        = b n - 3 * b (n - 1) + 3 * b (n - 2) - b (n - 3) := by
      rw [coeff_cube_diff (B N) n hn3, hbN n hnn, hbN (n - 1) (by omega),
        hbN (n - 2) (by omega), hbN (n - 3) (by omega)]
    have hdrop : coeff n (U n) - coeff (n - 2) (U n)
        = 2 * (b n - 2 * b (n - 1) + b (n - 2)) - coeff n ((1 - X) ^ 3 * B N) := by
      rw [eUn, eUn2, ecube]; ring
    have hstep := step2_abs_le n hn3
    have hcb := cube_diff_B_bound N n hN (by omega)
    have hpnn : 0 ≤ coeff n (P n) := coeff_P_nonneg n n
    have habs : b n - 2 * b (n - 1) + b (n - 2)
        ≤ |b n - 2 * b (n - 1) + b (n - 2)| := le_abs_self _
    rw [hlhs]
    linarith

