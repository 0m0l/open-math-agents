import OMAReductions.R_mo_514243_R2
-- Credit: the pivot/cone wedge certificate technique follows the merged
-- proofs/mse-4815847.R1.H1.lean by @YOHSUKE-TAKAHASHI (twin problem); the code, the packed-digit
-- row sums, the pivot encoding and the kernel computation here are independent.

namespace MO514243H1
open Finset

/-- Prefix sums of row `r` of Pascal's triangle. -/
def g (r K : ℕ) : ℕ := ∑ j ∈ range (K + 1), r.choose j

/-- `M` ones in base `2^w`. -/
def Gw (w M : ℕ) : ℕ := (2 ^ (w * M) - 1) / (2 ^ w - 1)

/-- Packed prefix sums of row `r` in base `2^w`: digit `K < M` is `g r K` when `r < w`. -/
def Vw (w M r : ℕ) : ℕ := Gw w M * (2 ^ w + 1) ^ r

lemma Gw_eq (w M : ℕ) (hw : 1 ≤ w) : Gw w M = ∑ i ∈ range M, (2 ^ w) ^ i := by
  have h2 : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
  rw [Nat.geomSum_eq h2 M, ← pow_mul]; rfl

lemma g_zero_right (r : ℕ) : g r 0 = 1 := by simp [g]

lemma g_zero_left (K : ℕ) : g 0 K = 1 := by
  unfold g
  rw [Finset.sum_range_succ']
  simp

lemma g_succ (r K : ℕ) : g (r + 1) (K + 1) = g r (K + 1) + g r K := by
  unfold g
  rw [Finset.sum_range_succ' (fun j => (r+1).choose j)]
  simp only [Nat.choose_succ_succ', Finset.sum_add_distrib, Nat.choose_zero_right]
  rw [Finset.sum_range_succ' (fun j => r.choose j) (K + 1)]
  simp only [Nat.choose_zero_right]
  ring

lemma g_le (r K : ℕ) : g r K ≤ 2 ^ r := by
  unfold g
  rw [← Nat.sum_range_choose r]
  rcases le_or_gt K r with h | h
  · exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
  · apply le_of_eq
    symm
    apply Finset.sum_subset (Finset.range_subset_range.mpr (by omega : r + 1 ≤ K + 1))
    intro j _ hj
    simp only [Finset.mem_range, not_lt] at hj
    exact Nat.choose_eq_zero_of_lt (by omega)

lemma g_lt (w r K : ℕ) (hr : r < w) : g r K < 2 ^ w :=
  lt_of_le_of_lt (g_le r K) (Nat.pow_lt_pow_right (by norm_num) hr)

lemma sum_lt (b : ℕ) (hb : 0 < b) (f : ℕ → ℕ) (hf : ∀ i, f i < b) (N : ℕ) :
    ∑ i ∈ range N, f i * b ^ i < b ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : f N * b ^ N ≤ (b - 1) * b ^ N := Nat.mul_le_mul_right _ (by have := hf N; omega)
    have h2 : (b - 1) * b ^ N + b ^ N = b ^ N * b := by
      rw [mul_comm (b ^ N) b]
      zify [Nat.one_le_iff_ne_zero.mpr hb.ne']
      ring
    omega

lemma extract (b : ℕ) (hb : 0 < b) (f : ℕ → ℕ) (hf : ∀ i, f i < b) (N K : ℕ) (hK : K < N) :
    (∑ i ∈ range N, f i * b ^ i) / b ^ K % b = f K := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge K N with h | h
    · have e : f N * b ^ N = b ^ K * (f N * b ^ (N - K)) := by
        rw [mul_comm (b ^ K), mul_assoc, ← pow_add]; congr 2; omega
      rw [e, Nat.add_mul_div_left _ _ (pow_pos hb K), Nat.add_mod]
      have : f N * b ^ (N - K) % b = 0 := by
        apply Nat.mod_eq_zero_of_dvd
        exact Dvd.dvd.mul_left (dvd_pow_self b (by omega)) _
      rw [this, add_zero, Nat.mod_mod, ih h]
    · have hK' : K = N := by omega
      subst hK'
      rw [mul_comm, Nat.add_mul_div_left _ _ (pow_pos hb K),
        Nat.div_eq_of_lt (sum_lt b hb f hf K), zero_add, Nat.mod_eq_of_lt (hf K)]

lemma low_rep (w M r : ℕ) (hw : 1 ≤ w) (hM : 1 ≤ M) :
    ∃ Z, Vw w M r = (∑ K ∈ range M, g r K * (2 ^ w) ^ K) + (2 ^ w) ^ M * Z := by
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  induction r with
  | zero => exact ⟨0, by simp [Vw, Gw_eq w _ hw, g_zero_left]⟩
  | succ r ih =>
    obtain ⟨Z, hZ⟩ := ih
    refine ⟨(2 ^ w + 1) * Z + g r M', ?_⟩
    have hV : Vw w (M' + 1) (r + 1) = (2 ^ w + 1) * Vw w (M' + 1) r := by unfold Vw; ring
    rw [hV, hZ]
    have e1 : (∑ K ∈ range (M' + 1), g (r+1) K * (2 ^ w) ^ K) =
        1 + ∑ K ∈ range M', (g r (K+1) + g r K) * (2 ^ w) ^ (K+1) := by
      rw [Finset.sum_range_succ']
      simp only [g_succ, g_zero_right, pow_zero, mul_one]
      ring
    have e2 : (∑ K ∈ range (M' + 1), g r K * (2 ^ w) ^ K) =
        1 + ∑ K ∈ range M', g r (K+1) * (2 ^ w) ^ (K+1) := by
      rw [Finset.sum_range_succ']
      simp only [g_zero_right, pow_zero, mul_one]
      ring
    have e3 : 2 ^ w * (∑ K ∈ range (M' + 1), g r K * (2 ^ w) ^ K) =
        (∑ K ∈ range M', g r K * (2 ^ w) ^ (K+1)) + g r M' * (2 ^ w) ^ (M' + 1) := by
      calc 2 ^ w * (∑ K ∈ range (M' + 1), g r K * (2 ^ w) ^ K)
          = ∑ K ∈ range (M' + 1), g r K * (2 ^ w) ^ (K+1) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun K _ => by ring)
        _ = (∑ K ∈ range M', g r K * (2 ^ w) ^ (K+1)) + g r M' * (2 ^ w) ^ (M' + 1) :=
            Finset.sum_range_succ _ _
    have e4 : (∑ K ∈ range M', (g r (K+1) + g r K) * (2 ^ w) ^ (K+1)) =
        (∑ K ∈ range M', g r (K+1) * (2 ^ w) ^ (K+1)) +
          ∑ K ∈ range M', g r K * (2 ^ w) ^ (K+1) := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro K _; ring
    have : (2 ^ w + 1) * ((∑ K ∈ range (M' + 1), g r K * (2 ^ w) ^ K) + (2 ^ w) ^ (M' + 1) * Z) =
        (∑ K ∈ range (M' + 1), g r K * (2 ^ w) ^ K) +
          2 ^ w * (∑ K ∈ range (M' + 1), g r K * (2 ^ w) ^ K)
          + (2 ^ w) ^ (M' + 1) * ((2 ^ w + 1) * Z) := by ring
    rw [this, e3, e1, e4, e2]
    ring

theorem digit (w M r K : ℕ) (hr : r < w) (hK : K < M) :
    Vw w M r / (2 ^ w) ^ K % 2 ^ w = g r K := by
  obtain ⟨Z, hZ⟩ := low_rep w M r (by omega) (by omega)
  have hb : 0 < 2 ^ w := by positivity
  rw [hZ]
  have e : (2 ^ w) ^ M * Z = (2 ^ w) ^ K * ((2 ^ w) ^ (M - K) * Z) := by
    rw [← mul_assoc, ← pow_add]; congr 2; omega
  rw [e, Nat.add_mul_div_left _ _ (pow_pos hb K), Nat.add_mod]
  have : (2 ^ w) ^ (M - K) * Z % 2 ^ w = 0 :=
    Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _)
  rw [this, add_zero, Nat.mod_mod]
  exact extract (2 ^ w) hb (g r) (fun i => g_lt w r i hr) M K hK

lemma V_succ_div (w M r : ℕ) : Vw w M (r + 1) / (2 ^ w + 1) = Vw w M r := by
  have : Vw w M (r + 1) = Vw w M r * (2 ^ w + 1) := by unfold Vw; ring
  rw [this, Nat.mul_div_cancel _ (by positivity)]

/-- Interval sums of a row from two digits. -/
theorem interval_digits (w M r lo hi : ℕ) (hr : r < w) (h1 : 1 ≤ lo) (h2 : lo ≤ hi) (h3 : hi < M) :
    Vw w M r / (2 ^ w) ^ hi % 2 ^ w - Vw w M r / (2 ^ w) ^ (lo - 1) % 2 ^ w =
      ∑ k ∈ Icc lo hi, r.choose k := by
  rw [digit w M r hi hr h3, digit w M r (lo - 1) hr (by omega)]
  unfold g
  have hlo : lo - 1 + 1 = lo := by omega
  rw [hlo, ← Finset.sum_range_add_sum_Ico _ (show lo ≤ hi + 1 by omega)]
  have : Finset.Ico lo (hi + 1) = Finset.Icc lo hi := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [this]; omega

open OMA.S_mo_514243

/-! ## Wedges -/

/-- The closed wedge at `(r0,k0)` cut out by two normals. -/
def inW (a1 b1 a2 b2 r0 k0 : ℤ) (r k : ℕ) : Prop :=
  a1 * ((r:ℤ) - r0) + b1 * ((k:ℤ) - k0) ≤ 0 ∧ a2 * ((r:ℤ) - r0) + b2 * ((k:ℤ) - k0) ≤ 0

instance (a1 b1 a2 b2 r0 k0 : ℤ) (r k : ℕ) : Decidable (inW a1 b1 a2 b2 r0 k0 r k) := by
  unfold inW; infer_instance

def wmass (n : ℕ) (a1 b1 a2 b2 r0 k0 : ℤ) : ℕ :=
  ∑ q ∈ (cells n).filter (fun q => inW a1 b1 a2 b2 r0 k0 q.1 q.2), q.1.choose q.2

def rowMass (a1 b1 a2 b2 r0 k0 : ℤ) (r : ℕ) : ℕ :=
  ∑ k ∈ (Icc 1 (r - 1)).filter (fun k => inW a1 b1 a2 b2 r0 k0 r k), r.choose k

lemma mass_rows (n : ℕ) (a1 b1 a2 b2 r0 k0 : ℤ) :
    wmass n a1 b1 a2 b2 r0 k0 = ∑ r ∈ Icc 2 (n + 1), rowMass a1 b1 a2 b2 r0 k0 r := by
  unfold wmass rowMass cells
  rw [Finset.filter_filter, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  rw [Finset.mem_Icc] at hr
  have e : Icc 1 (r - 1) = (range (n + 1)).filter (fun k => 1 ≤ k ∧ k < r) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
  rw [e, Finset.filter_filter, Finset.sum_filter]

/-- Total weight. -/
def Tsum (n : ℕ) : ℕ := ∑ q ∈ cells n, q.1.choose q.2

/-- Closed form of the total weight used by the checker. -/
def Tf (n : ℕ) : ℕ := 2 ^ (n + 2) - 2 * n - 4

lemma row_total (r : ℕ) (hr : 1 ≤ r) : ∑ k ∈ Icc 1 (r - 1), r.choose k + 2 = 2 ^ r := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have h := Nat.sum_range_choose (s + 1)
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Nat.choose_self, Nat.choose_zero_right] at h
  have e : Icc 1 (s + 1 - 1) = Ico 1 (s + 1) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [e, Finset.sum_Ico_eq_sum_range]
  have hc : ∀ k, 1 + k = k + 1 := fun k => Nat.add_comm 1 k
  simp only [hc, Nat.add_sub_cancel]
  omega

lemma sum_rows_closed (n : ℕ) : ∑ r ∈ Icc 2 (n + 1), (2 ^ r - 2) = 2 ^ (n + 2) - 2 * n - 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have h2 : 2 * n + 4 ≤ 2 ^ (n + 2) := by
      have : n < 2 ^ n := Nat.lt_two_pow_self
      have e : (2:ℕ) ^ (n + 2) = 4 * 2 ^ n := by ring
      omega
    have e1 : (2:ℕ) ^ (n + 1 + 1) = 4 * 2 ^ n := by ring
    have e2 : (2:ℕ) ^ (n + 1 + 2) = 8 * 2 ^ n := by ring
    have e3 : (2:ℕ) ^ (n + 2) = 4 * 2 ^ n := by ring
    have e4 : (2:ℕ) ^ (n + 3) = 8 * 2 ^ n := by ring
    omega

lemma Tsum_eq (n : ℕ) : Tsum n = Tf n := by
  have h0 : Tsum n = wmass n 0 0 0 0 0 0 := by
    unfold Tsum wmass
    congr 1
    ext q; simp [inW]
  rw [h0, mass_rows]
  have hrow : ∀ r ∈ Icc 2 (n + 1), rowMass 0 0 0 0 0 0 r = 2 ^ r - 2 := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    unfold rowMass
    have : (Icc 1 (r - 1)).filter (fun k => inW 0 0 0 0 0 0 r k) = Icc 1 (r - 1) := by
      ext k; simp [inW]
    rw [this]
    have := row_total r (by omega)
    omega
  rw [Finset.sum_congr rfl hrow, sum_rows_closed]
  rfl

/-- The wedge certificate: a pivot both of whose closed wedges carry more than half of the
weight excludes every cut whose normal lies in the cone. -/
theorem wedge (n : ℕ) (u v d : ℤ) (a1 b1 a2 b2 r0 k0 : ℤ)
    (hD : 0 < a1 * b2 - a2 * b1) (hA : 0 ≤ u * b2 - a2 * v) (hB : 0 ≤ a1 * v - u * b1)
    (hm : Tsum n < 2 * wmass n a1 b1 a2 b2 r0 k0)
    (hp : Tsum n < 2 * wmass n (-a1) (-b1) (-a2) (-b2) r0 k0) :
    (∑ q ∈ (cells n).filter (fun q => d < u * (q.1:ℤ) + v * q.2), q.1.choose q.2) ≠
      ∑ q ∈ (cells n).filter (fun q => u * (q.1:ℤ) + v * q.2 ≤ d), q.1.choose q.2 := by
  have key : ∀ y1 y2 : ℤ, a1 * y1 + b1 * y2 ≤ 0 → a2 * y1 + b2 * y2 ≤ 0 → u * y1 + v * y2 ≤ 0 := by
    intro y1 y2 h1 h2
    have e : (a1 * b2 - a2 * b1) * (u * y1 + v * y2) =
        (u * b2 - a2 * v) * (a1 * y1 + b1 * y2) + (a1 * v - u * b1) * (a2 * y1 + b2 * y2) := by ring
    by_contra hc
    push Not at hc
    have h3 := mul_pos hD hc
    have h4 := mul_nonpos_of_nonneg_of_nonpos hA h1
    have h5 := mul_nonpos_of_nonneg_of_nonpos hB h2
    linarith
  have htot : (∑ q ∈ (cells n).filter (fun q => d < u * (q.1:ℤ) + v * q.2), q.1.choose q.2) +
      (∑ q ∈ (cells n).filter (fun q => u * (q.1:ℤ) + v * q.2 ≤ d), q.1.choose q.2) = Tsum n := by
    rw [add_comm]
    unfold Tsum
    rw [← Finset.sum_filter_add_sum_filter_not (cells n) (fun q => u * (q.1:ℤ) + v * q.2 ≤ d)]
    congr 2
    ext q; simp
  intro heq
  by_cases hP : u * r0 + v * k0 ≤ d
  · have hsub : (cells n).filter (fun q => inW a1 b1 a2 b2 r0 k0 q.1 q.2) ⊆
        (cells n).filter (fun q => u * (q.1:ℤ) + v * q.2 ≤ d) := by
      intro q hq
      obtain ⟨hc, h1, h2⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_filter.mpr ⟨hc, ?_⟩
      have := key _ _ h1 h2
      linarith
    have := Finset.sum_le_sum_of_subset (f := fun q : ℕ × ℕ => q.1.choose q.2) hsub
    unfold wmass at hm
    omega
  · push Not at hP
    have hsub : (cells n).filter (fun q => inW (-a1) (-b1) (-a2) (-b2) r0 k0 q.1 q.2) ⊆
        (cells n).filter (fun q => d < u * (q.1:ℤ) + v * q.2) := by
      intro q hq
      obtain ⟨hc, h1, h2⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_filter.mpr ⟨hc, ?_⟩
      have := key (-((q.1:ℤ) - r0)) (-((q.2:ℤ) - k0)) (by linarith) (by linarith)
      linarith
    have := Finset.sum_le_sum_of_subset (f := fun q : ℕ × ℕ => q.1.choose q.2) hsub
    unfold wmass at hp
    omega

/-! ## Covering the half-circle of normals -/

def cross (x y : ℤ × ℤ) : ℤ := x.1 * y.2 - x.2 * y.1

/-! ## Rows of a wedge from two digits, in natural-number arithmetic

A normal `(a, b)` is passed as `a = ap - an`, `b = bp - bn` with natural parts. -/

/-- `(ap - an) (r - r0) + (bp - bn) (k - k0) ≤ 0`, both sides moved to be natural. -/
def nle (ap an bp bn r0 k0 r k : ℕ) : Bool :=
  Nat.ble (ap * r + an * r0 + bp * k + bn * k0) (an * r + ap * r0 + bn * k + bp * k0)

lemma nle_sound (ap an bp bn r0 k0 r k : ℕ) (h : nle ap an bp bn r0 k0 r k = true) :
    ((ap:ℤ) - an) * ((r:ℤ) - r0) + ((bp:ℤ) - bn) * ((k:ℤ) - k0) ≤ 0 := by
  have h1 := Nat.le_of_ble_eq_true h
  have h2 : ((ap * r + an * r0 + bp * k + bn * k0 : ℕ) : ℤ) ≤
      ((an * r + ap * r0 + bn * k + bp * k0 : ℕ) : ℤ) := by exact_mod_cast h1
  push_cast at h2
  nlinarith [h2]

/-- Largest `k` allowed by one inequality (only used to propose an interval). -/
def hiN (ap an bp bn r0 k0 r : ℕ) : ℕ :=
  if 0 < bp ∧ bn = 0 then ((an * r + ap * r0 + bp * k0) - (ap * r + an * r0)) / bp else r - 1

/-- Smallest `k` allowed by one inequality (only used to propose an interval). -/
def loN (ap an bp bn r0 k0 r : ℕ) : ℕ :=
  if 0 < bn ∧ bp = 0 then ((bn * k0 + ap * r + an * r0) - (an * r + ap * r0) + bn - 1) / bn else 1

/-- Weight of the row cells `lo ≤ k ≤ hi`, provided the interval is checked to lie in the
wedge (both endpoints satisfy both inequalities). -/
def rowLBc (w ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r lo hi W : ℕ) : ℕ :=
  if (Nat.ble 1 lo && Nat.ble lo hi && Nat.ble hi (r - 1) &&
      nle ap1 an1 bp1 bn1 r0 k0 r lo && nle ap2 an2 bp2 bn2 r0 k0 r lo &&
      nle ap1 an1 bp1 bn1 r0 k0 r hi && nle ap2 an2 bp2 bn2 r0 k0 r hi) = true then
    W >>> (w * hi) % 2 ^ w - W >>> (w * (lo - 1)) % 2 ^ w
  else 0

def rowLB (w ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r W : ℕ) : ℕ :=
  rowLBc w ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r
    (max 1 (max (loN ap1 an1 bp1 bn1 r0 k0 r) (loN ap2 an2 bp2 bn2 r0 k0 r)))
    (min (r - 1) (min (hiN ap1 an1 bp1 bn1 r0 k0 r) (hiN ap2 an2 bp2 bn2 r0 k0 r))) W

lemma conv (a b y k0 lo hi k : ℤ) (h1 : a * y + b * (lo - k0) ≤ 0) (h2 : a * y + b * (hi - k0) ≤ 0)
    (hk1 : lo ≤ k) (hk2 : k ≤ hi) : a * y + b * (k - k0) ≤ 0 := by
  rcases le_total 0 b with hb | hb
  · have := mul_le_mul_of_nonneg_left (show k - k0 ≤ hi - k0 by linarith) hb
    linarith
  · have := mul_le_mul_of_nonpos_left (show lo - k0 ≤ k - k0 by linarith) hb
    linarith

lemma shift_digit (w W K : ℕ) : W >>> (w * K) = W / (2 ^ w) ^ K := by
  rw [Nat.shiftRight_eq_div_pow, ← pow_mul]

/-- Integer form of a wedge with natural parts. -/
abbrev rowMassN (ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r : ℕ) : ℕ :=
  rowMass ((ap1:ℤ) - an1) ((bp1:ℤ) - bn1) ((ap2:ℤ) - an2) ((bp2:ℤ) - bn2) r0 k0 r

lemma rowLBc_le (w M ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r lo hi : ℕ) (hr : r < w) (hM : r ≤ M) :
    rowLBc w ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r lo hi (Vw w M r) ≤
      rowMassN ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r := by
  unfold rowLBc
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hl1⟩, hl2⟩, hh1⟩, hh2⟩ := h
    have h1' := Nat.le_of_ble_eq_true h1
    have h2' := Nat.le_of_ble_eq_true h2
    have h3' := Nat.le_of_ble_eq_true h3
    rw [shift_digit, shift_digit, interval_digits w M r lo hi hr h1' h2' (by omega)]
    unfold rowMassN rowMass
    apply Finset.sum_le_sum_of_subset
    intro k hk
    rw [Finset.mem_Icc] at hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    have hk1 : (lo:ℤ) ≤ (k:ℤ) := by exact_mod_cast hk.1
    have hk2 : (k:ℤ) ≤ (hi:ℤ) := by exact_mod_cast hk.2
    exact ⟨conv _ _ _ _ _ _ _ (nle_sound _ _ _ _ _ _ _ _ hl1) (nle_sound _ _ _ _ _ _ _ _ hh1) hk1 hk2,
      conv _ _ _ _ _ _ _ (nle_sound _ _ _ _ _ _ _ _ hl2) (nle_sound _ _ _ _ _ _ _ _ hh2) hk1 hk2⟩
  · exact Nat.zero_le _

lemma rowMass_le_sum (a1 b1 a2 b2 r0 k0 : ℤ) (r : ℕ) :
    rowMass a1 b1 a2 b2 r0 k0 r ≤ ∑ r' ∈ Icc 2 r, rowMass a1 b1 a2 b2 r0 k0 r' := by
  rcases Nat.lt_or_ge r 2 with h | h
  · have : rowMass a1 b1 a2 b2 r0 k0 r = 0 := by
      unfold rowMass
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_filter, Finset.mem_Icc] at hk
      omega
    omega
  · exact Finset.single_le_sum (f := fun r' => rowMass a1 b1 a2 b2 r0 k0 r')
      (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨h, le_refl r⟩)

/-! ## All rows above a row inside the wedge: three corners suffice -/

lemma tri (a b r0 k0 r x z : ℤ) (h1 : a * (2 - r0) + b * (1 - k0) ≤ 0)
    (h2 : a * (r - r0) + b * (1 - k0) ≤ 0) (h3 : a * (r - r0) + b * (r - 1 - k0) ≤ 0)
    (hx1 : 2 ≤ x) (hx2 : x ≤ r) (hz1 : 1 ≤ z) (hz2 : z ≤ x - 1) :
    a * (x - r0) + b * (z - k0) ≤ 0 := by
  have e : (r - 2) * (a * (x - r0) + b * (z - k0)) =
      (r - x) * (a * (2 - r0) + b * (1 - k0)) + (x - z - 1) * (a * (r - r0) + b * (1 - k0)) +
        (z - 1) * (a * (r - r0) + b * (r - 1 - k0)) := by ring
  have t1 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r - x by linarith) h1
  have t2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x - z - 1 by linarith) h2
  have t3 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ z - 1 by linarith) h3
  rcases eq_or_lt_of_le (show 2 ≤ r by linarith) with hr | hr
  · have hx : x = 2 := by linarith
    have hz : z = 1 := by linarith
    subst hx hz; exact h1
  · by_contra hc
    push Not at hc
    have := mul_pos (show 0 < r - 2 by linarith) hc
    linarith

def cornersOK (ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r : ℕ) : Bool :=
  nle ap1 an1 bp1 bn1 r0 k0 2 1 && nle ap1 an1 bp1 bn1 r0 k0 r 1 &&
    nle ap1 an1 bp1 bn1 r0 k0 r (r - 1) &&
  nle ap2 an2 bp2 bn2 r0 k0 2 1 && nle ap2 an2 bp2 bn2 r0 k0 r 1 &&
    nle ap2 an2 bp2 bn2 r0 k0 r (r - 1)

lemma corners_sum (ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r : ℕ) (hr : 2 ≤ r)
    (h : cornersOK ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r = true) :
    ∑ r' ∈ Icc 2 r, rowMassN ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r' = 2 ^ (r + 1) - 2 * r - 2 := by
  simp only [cornersOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have c1 := nle_sound _ _ _ _ _ _ _ _ h1
  have c2 := nle_sound _ _ _ _ _ _ _ _ h2
  have c3 := nle_sound _ _ _ _ _ _ _ _ h3
  have c4 := nle_sound _ _ _ _ _ _ _ _ h4
  have c5 := nle_sound _ _ _ _ _ _ _ _ h5
  have c6 := nle_sound _ _ _ _ _ _ _ _ h6
  have hcast : (((r - 1 : ℕ)) : ℤ) = (r:ℤ) - 1 := by omega
  rw [hcast] at c3 c6
  push_cast at c1 c4
  have hrow : ∀ r' ∈ Icc 2 r, rowMassN ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r' = 2 ^ r' - 2 := by
    intro r' hr'
    rw [Finset.mem_Icc] at hr'
    unfold rowMassN rowMass
    have : (Icc 1 (r' - 1)).filter (fun k => inW ((ap1:ℤ) - an1) ((bp1:ℤ) - bn1) ((ap2:ℤ) - an2)
        ((bp2:ℤ) - bn2) r0 k0 r' k) = Icc 1 (r' - 1) := by
      apply Finset.filter_true_of_mem
      intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨tri _ _ _ _ _ _ _ c1 c2 c3 (by omega) (by omega) (by omega) (by omega),
        tri _ _ _ _ _ _ _ c4 c5 c6 (by omega) (by omega) (by omega) (by omega)⟩
    rw [this]
    have := row_total r' (by omega)
    omega
  rw [Finset.sum_congr rfl hrow]
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [sum_rows_closed]
  have : (2:ℕ) ^ (s + 1 + 1) = 2 ^ (s + 2) := rfl
  omega

/-! ## Summing the rows of a wedge from the bottom row upwards -/

def wgo (w T ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, r, W, acc =>
    if cornersOK ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r = true then
      Nat.blt T (2 * (acc + (2 ^ (r + 1) - 2 * r - 2)))
    else if Nat.blt T (2 * (acc + rowLB w ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r W)) = true then true
    else if Nat.ble r 2 = true then false
    else wgo w T ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 f (r - 1) (W / (2 ^ w + 1))
      (acc + rowLB w ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r W)

lemma wgo_sound (w M T ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 : ℕ) : ∀ (f r acc : ℕ), 2 ≤ r →
    r < w → r ≤ M →
    wgo w T ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 f r (Vw w M r) acc = true →
      T < 2 * (acc + ∑ r' ∈ Icc 2 r, rowMassN ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r') := by
  intro f
  induction f with
  | zero => intro r acc _ _ _ h; simp [wgo] at h
  | succ f ih =>
    intro r acc hr2 hr hM h
    simp only [wgo] at h
    have hl : rowLB w ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r (Vw w M r) ≤
        rowMassN ap1 an1 bp1 bn1 ap2 an2 bp2 bn2 r0 k0 r :=
      rowLBc_le w M _ _ _ _ _ _ _ _ _ _ r _ _ hr hM
    have hs := rowMass_le_sum ((ap1:ℤ) - an1) ((bp1:ℤ) - bn1) ((ap2:ℤ) - an2) ((bp2:ℤ) - bn2) r0 k0 r
    split_ifs at h with h0 h1 h2
    · rw [corners_sum _ _ _ _ _ _ _ _ _ _ r hr2 h0]
      have := Nat.blt_eq.mp h
      omega
    · have := Nat.blt_eq.mp h1
      unfold rowMassN at hl ⊢
      omega
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      have h2' : ¬ s + 1 ≤ 2 := fun hh => h2 (Nat.ble_eq.mpr hh)
      rw [Nat.add_sub_cancel, V_succ_div] at h
      have := ih s _ (by omega) (by omega) (by omega) h
      rw [Finset.sum_Icc_succ_top (by omega)]
      unfold rowMassN at hl this ⊢
      omega

/-- The wedge check for `cells n`, in base `2^(n+2)` with `n+1` digits. -/
def wcheck (n T : ℕ) (a1 b1 a2 b2 : ℤ) (r0 k0 : ℕ) : Bool :=
  wgo (n + 2) T a1.toNat (-a1).toNat b1.toNat (-b1).toNat a2.toNat (-a2).toNat b2.toNat (-b2).toNat
    r0 k0 (n + 1) (n + 1) (Vw (n + 2) (n + 1) (n + 1)) 0

lemma wcheck_sound (n T : ℕ) (a1 b1 a2 b2 : ℤ) (r0 k0 : ℕ) (hn : 1 ≤ n)
    (h : wcheck n T a1 b1 a2 b2 r0 k0 = true) : T < 2 * wmass n a1 b1 a2 b2 r0 k0 := by
  rw [mass_rows]
  have := wgo_sound (n + 2) (n + 1) T _ _ _ _ _ _ _ _ r0 k0 (n + 1) (n + 1) 0 (by omega) (by omega)
    (le_refl _) h
  simp only [rowMassN, Int.toNat_sub_toNat_neg] at this
  omega

/-! ## Cones from a list of pivots -/

abbrev Cone := (ℤ × ℤ) × (ℤ × ℤ) × (ℕ × ℕ)

def chainOK : ℤ × ℤ → List Cone → Bool
  | s, [] => decide (s = (-1, 0))
  | s, c :: cs => decide (c.1 = s) && chainOK c.2.1 cs

lemma cover (w : ℤ × ℤ) (hv : 0 ≤ w.2) : ∀ (cs : List Cone) (c : Cone) (s : ℤ × ℤ),
    chainOK s (c :: cs) = true → 0 ≤ cross s w →
      ∃ c' ∈ c :: cs, 0 ≤ cross c'.1 w ∧ 0 ≤ cross w c'.2.1 := by
  intro cs
  induction cs with
  | nil =>
    intro c s h hs
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨c, by simp, by rw [h.1]; exact hs, ?_⟩
    rw [h.2]; unfold cross; simp; exact hv
  | cons c2 cs ih =>
    intro c s h hs
    rw [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hc : 0 ≤ cross w c.2.1
    · exact ⟨c, by simp, by rw [h.1]; exact hs, hc⟩
    · have : 0 ≤ cross c.2.1 w := by unfold cross at hc ⊢; linarith
      obtain ⟨c', hc', h'⟩ := ih c2 c.2.1 h.2 this
      exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩

def perpN (P Q : ℕ × ℕ) : ℤ × ℤ :=
  if (Q.1:ℤ) - P.1 < 0 then ((Q.2:ℤ) - P.2, -((Q.1:ℤ) - P.1))
  else if (Q.1:ℤ) - P.1 = 0 ∧ (Q.2:ℤ) - P.2 = 0 then (0, 1)
  else (-((Q.2:ℤ) - P.2), (Q.1:ℤ) - P.1)

def conesGo : ℤ × ℤ → List (ℕ × ℕ) → List Cone
  | _, [] => []
  | s, [P] => [(s, (-1, 0), P)]
  | s, P :: Q :: rest => (s, perpN P Q, P) :: conesGo (perpN P Q) (Q :: rest)

def coneOK (n T : ℕ) (c : Cone) : Bool :=
  decide (0 < c.1.1 * c.2.1.2 - c.2.1.1 * c.1.2) &&
  wcheck n T c.1.1 c.1.2 c.2.1.1 c.2.1.2 c.2.2.1 c.2.2.2 &&
  wcheck n T (-c.1.1) (-c.1.2) (-c.2.1.1) (-c.2.1.2) c.2.2.1 c.2.2.2

def check (n : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  chainOK (1, 0) (conesGo (1, 0) ps) && (conesGo (1, 0) ps).all (coneOK n (Tf n))

theorem main_of_check (n : ℕ) (hn1 : 1 ≤ n) (ps : List (ℕ × ℕ))
    (h : check n ps = true) (u v d : ℤ) (hv : 0 ≤ v) :
    (∑ q ∈ (cells n).filter (fun q => d < u * (q.1:ℤ) + v * q.2), q.1.choose q.2) ≠
      ∑ q ∈ (cells n).filter (fun q => u * (q.1:ℤ) + v * q.2 ≤ d), q.1.choose q.2 := by
  unfold check at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hc, ha⟩ := h
  generalize conesGo (1, 0) ps = cs at hc ha
  cases cs with
  | nil => simp [chainOK] at hc
  | cons c cs =>
    obtain ⟨c', hmem, hB, hA⟩ := cover (u, v) hv cs c (1, 0) hc (by simp [cross]; exact hv)
    have hok := List.all_eq_true.mp ha c' hmem
    simp only [coneOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hD, hm⟩, hp⟩ := hok
    have hm' := wcheck_sound n _ _ _ _ _ _ _ hn1 hm
    have hp' := wcheck_sound n _ _ _ _ _ _ _ hn1 hp
    rw [← Tsum_eq] at hm' hp'
    simp only [cross] at hA hB
    exact wedge n u v d _ _ _ _ _ _ hD (by linarith) (by linarith) hm' hp'


/-! ## Half of the normals suffice

The mirror `(r, k) ↦ (r, r - k)` of the cells turns the cut `(u, v, d)` into the cut
`(-u - v, v, -d - 1)` with the two sides exchanged. So for `0 ≤ v` it is enough to cover the
normals between `(1, 0)` and `(-1, 2)`; the chain of cones only has to end at a normal `e` with
`0 ≤ e.2` and `2 e.1 + e.2 ≤ 0`. -/

def conesPairs : ℤ × ℤ → List (ℕ × ℕ) → List Cone
  | _, [] => []
  | _, [_] => []
  | s, P :: Q :: rest => (s, perpN P Q, P) :: conesPairs (perpN P Q) (Q :: rest)

def chainE : ℤ × ℤ → List Cone → Bool
  | s, [] => decide (0 ≤ s.2 ∧ 2 * s.1 + s.2 ≤ 0)
  | s, c :: cs => decide (c.1 = s) && chainE c.2.1 cs

lemma cover2 (w : ℤ × ℤ) (hv : 0 ≤ w.2) (hw : 0 ≤ 2 * w.1 + w.2) :
    ∀ (cs : List Cone) (c : Cone) (s : ℤ × ℤ),
    chainE s (c :: cs) = true → 0 ≤ cross s w →
      ∃ c' ∈ c :: cs, 0 ≤ cross c'.1 w ∧ 0 ≤ cross w c'.2.1 := by
  intro cs
  induction cs with
  | nil =>
    intro c s h hs
    simp only [chainE, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨c, by simp, by rw [h.1]; exact hs, ?_⟩
    obtain ⟨h1, h2⟩ := h.2
    unfold cross
    nlinarith [mul_nonneg hw h1, mul_nonneg hv (show 0 ≤ -(2 * c.2.1.1 + c.2.1.2) by linarith)]
  | cons c2 cs ih =>
    intro c s h hs
    rw [chainE, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hc : 0 ≤ cross w c.2.1
    · exact ⟨c, by simp, by rw [h.1]; exact hs, hc⟩
    · have : 0 ≤ cross c.2.1 w := by unfold cross at hc ⊢; linarith
      obtain ⟨c', hc', h'⟩ := ih c2 c.2.1 h.2 this
      exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩

def check2 (n : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  chainE (1, 0) (conesPairs (1, 0) ps) && (conesPairs (1, 0) ps).all (coneOK n (Tf n))

theorem main_of_check2 (n : ℕ) (hn1 : 1 ≤ n) (ps : List (ℕ × ℕ))
    (h : check2 n ps = true) (u v d : ℤ) (hv : 0 ≤ v) (hw : 0 ≤ 2 * u + v) :
    (∑ q ∈ (cells n).filter (fun q => d < u * (q.1:ℤ) + v * q.2), q.1.choose q.2) ≠
      ∑ q ∈ (cells n).filter (fun q => u * (q.1:ℤ) + v * q.2 ≤ d), q.1.choose q.2 := by
  unfold check2 at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hc, ha⟩ := h
  generalize conesPairs (1, 0) ps = cs at hc ha
  cases cs with
  | nil => simp [chainE] at hc
  | cons c cs =>
    obtain ⟨c', hmem, hB, hA⟩ := cover2 (u, v) hv hw cs c (1, 0) hc (by simp [cross]; exact hv)
    have hok := List.all_eq_true.mp ha c' hmem
    simp only [coneOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hD, hm⟩, hp⟩ := hok
    have hm' := wcheck_sound n _ _ _ _ _ _ _ hn1 hm
    have hp' := wcheck_sound n _ _ _ _ _ _ _ hn1 hp
    rw [← Tsum_eq] at hm' hp'
    simp only [cross] at hA hB
    exact wedge n u v d _ _ _ _ _ _ hD (by linarith) (by linarith) hm' hp'

lemma mem_cells_mirror (n : ℕ) (q : ℕ × ℕ) (hq : q ∈ cells n) : (q.1, q.1 - q.2) ∈ cells n := by
  unfold cells at hq ⊢
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hq ⊢
  omega

lemma sum_mirror (n : ℕ) (p : ℕ × ℕ → Prop) [DecidablePred p] :
    ∑ q ∈ (cells n).filter p, q.1.choose q.2 =
      ∑ q ∈ (cells n).filter (fun q => p (q.1, q.1 - q.2)), q.1.choose q.2 := by
  have hc : ∀ q ∈ cells n, q.2 < q.1 := by
    intro q hq
    unfold cells at hq
    simp only [Finset.mem_filter] at hq
    exact hq.2.2
  refine Finset.sum_nbij' (fun q => (q.1, q.1 - q.2)) (fun q => (q.1, q.1 - q.2)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    have h1 := hc q hq.1
    refine ⟨mem_cells_mirror n q hq.1, ?_⟩
    have e : (q.1, q.1 - (q.1 - q.2)) = q := by ext <;> simp; omega
    simpa [e] using hq.2
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨mem_cells_mirror n q hq.1, hq.2⟩
  · intro q hq
    have h1 := hc q (Finset.mem_filter.mp hq).1
    ext <;> simp; omega
  · intro q hq
    have h1 := hc q (Finset.mem_filter.mp hq).1
    ext <;> simp; omega
  · intro q hq
    have h1 := hc q (Finset.mem_filter.mp hq).1
    exact (Nat.choose_symm h1.le).symm

theorem pos_case (n : ℕ) (hn1 : 1 ≤ n) (ps : List (ℕ × ℕ)) (h : check2 n ps = true)
    (u v d : ℤ) (hv : 0 ≤ v) :
    (∑ q ∈ (cells n).filter (fun q => d < u * (q.1:ℤ) + v * q.2), q.1.choose q.2) ≠
      ∑ q ∈ (cells n).filter (fun q => u * (q.1:ℤ) + v * q.2 ≤ d), q.1.choose q.2 := by
  rcases le_or_gt 0 (2 * u + v) with hw | hw
  · exact main_of_check2 n hn1 ps h u v d hv hw
  · have h' := main_of_check2 n hn1 ps h (-u - v) v (-d - 1) hv (by linarith)
    have hc : ∀ q ∈ cells n, q.2 < q.1 := by
      intro q hq
      unfold cells at hq
      simp only [Finset.mem_filter] at hq
      exact hq.2.2
    rw [sum_mirror n (fun q : ℕ × ℕ => d < u * (q.1:ℤ) + v * q.2),
      sum_mirror n (fun q : ℕ × ℕ => u * (q.1:ℤ) + v * q.2 ≤ d)]
    have e1 : (cells n).filter (fun q : ℕ × ℕ => d < u * (q.1:ℤ) + v * ((q.1 - q.2 : ℕ) : ℤ)) =
        (cells n).filter (fun q : ℕ × ℕ => (-u - v) * (q.1:ℤ) + v * q.2 ≤ -d - 1) := by
      refine Finset.filter_congr (fun q hq => ?_)
      have h1 := hc q hq
      have e : u * (q.1:ℤ) + v * ((q.1 - q.2 : ℕ) : ℤ) = -((-u - v) * (q.1:ℤ) + v * q.2) := by
        push_cast [Nat.cast_sub h1.le]; ring
      rw [e]; generalize (-u - v) * (q.1:ℤ) + v * q.2 = t; omega
    have e2 : (cells n).filter (fun q : ℕ × ℕ => u * (q.1:ℤ) + v * ((q.1 - q.2 : ℕ) : ℤ) ≤ d) =
        (cells n).filter (fun q : ℕ × ℕ => -d - 1 < (-u - v) * (q.1:ℤ) + v * q.2) := by
      refine Finset.filter_congr (fun q hq => ?_)
      have h1 := hc q hq
      have e : u * (q.1:ℤ) + v * ((q.1 - q.2 : ℕ) : ℤ) = -((-u - v) * (q.1:ℤ) + v * q.2) := by
        push_cast [Nat.cast_sub h1.le]; ring
      rw [e]; generalize (-u - v) * (q.1:ℤ) + v * q.2 = t; omega
    rw [e1, e2]
    exact Ne.symm h'


/-! ## Decoding the pivot lists

The left half of the pivot list alternates the bottom-row cells `(R, j)`, `j = 1, …, R/2`,
with short groups of other pivots; by default the group after `(R, j)` is the single cell
`(R - 1, x - 1)` where `x` is the last pivot column used in row `R - 1`. The data lists only the
exceptions: `j, 0` (the group is `(R - 1, x - 2)`) or `j, c, δ₁, k₁, …, δ_c, k_c` (the group is
`(R - δ₁, k₁), …`). The right half would be the mirror image `(r, k) ↦ (r, r - k)`; only its
first cell is used. The decoding is not trusted: the checker verifies whatever list it
produces. -/

def takePairs (R : ℕ) : ℕ → List ℕ → List (ℕ × ℕ) × List ℕ
  | 0, l => ([], l)
  | c + 1, δ :: k :: l => ((R - δ, k) :: (takePairs R c l).1, (takePairs R c l).2)
  | _ + 1, l => ([], l)

def lastX (R : ℕ) : ℕ → List (ℕ × ℕ) → ℕ
  | x, [] => x
  | x, P :: t => lastX R (if P.1 = R - 1 then P.2 else x) t

def defaultGroup (R m j x : ℕ) : List (ℕ × ℕ) :=
  if j = m ∧ R % 2 = 0 then [] else [(R - 1, x - 1)]

def groupOf (R m j x : ℕ) : List ℕ → List (ℕ × ℕ) × List ℕ
  | j' :: c :: t =>
    if j' = j then (if c = 0 then ([(R - 1, x - 2)], t) else takePairs R c t)
    else (defaultGroup R m j x, j' :: c :: t)
  | l => (defaultGroup R m j x, l)

def dgo (R m : ℕ) : ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ)
  | 0, _, _, _ => []
  | f + 1, j, x, ins =>
    (R, j) :: ((groupOf R m j x ins).1 ++
      (if j < m then dgo R m f (j + 1) (lastX R x (groupOf R m j x ins).1) (groupOf R m j x ins).2
       else []))

/-- The pivots for the first half of the normals: the left half of the list and one more. -/
def halfOf (R : ℕ) (ins : List ℕ) : List (ℕ × ℕ) :=
  dgo R (R / 2) (R / 2) 1 (R - 1) ins ++
    (((dgo R (R / 2) (R / 2) 1 (R - 1) ins).dropLast.map (fun P => (P.1, P.1 - P.2))).reverse.take 1)

def tbl : List (List ℕ) := [
  [],
  [],
  [],
  [2,1,2,3],
  [2,1,2,4,3,0],
  [2,0,3,1,3,4],
  [2,0,3,2,1,4,3,5,4,1,1,4],
  [2,0,4,1,4,5],
  [2,0,4,2,1,5,4,6,5,1,1,5],
  [2,0,5,1,5,6],
  [2,0,5,2,1,6,5,7,6,1,1,6],
  [2,0,6,1,6,7],
  [2,0,6,2,1,7,6,8,7,1,1,7],
  [2,0,7,1,7,8],
  [2,0,7,2,1,8,7,9,8,1,1,8],
  [2,0,8,1,8,9],
  [2,0,8,2,1,9,8,10,9,1,1,9],
  [2,0,9,1,9,10],
  [2,0,9,2,1,10,9,11,10,1,1,10],
  [2,0,10,1,10,11],
  [2,0,10,2,1,11,10,12,11,1,1,11],
  [2,0,11,1,11,12],
  [2,0,11,2,1,12,11,13,12,1,1,12],
  [2,0,12,1,12,13],
  [2,0,12,2,1,13,12,14,13,1,1,13],
  [2,0,13,1,13,14],
  [2,0,12,1,2,17,13,2,1,14,13,15,14,1,1,14],
  [2,0,14,1,14,15],
  [2,0,13,1,2,18,14,2,1,15,14,16,15,1,1,15],
  [2,0,13,1,2,20,14,0,15,1,15,16],
  [2,0,14,1,2,19,15,2,1,16,15,17,16,1,1,16],
  [2,0,14,1,2,21,15,2,3,20,1,17,16,1,16,17],
  [2,0,14,1,2,23,15,1,2,20,16,2,1,17,16,18,17,1,1,17],
  [2,0,15,1,2,21,16,2,3,21,1,18,17,1,17,18],
  [2,0,15,1,2,23,16,1,2,21,17,2,1,18,17,19,18,1,1,18],
  [2,0,16,1,2,22,17,3,2,20,5,24,1,19,18,1,18,19],
  [2,0,16,1,2,24,17,1,3,24,18,2,1,19,18,20,19,1,1,19],
  [2,0,16,1,2,26,17,1,2,23,18,1,2,21,19,1,19,20],
  [2,0,17,0,18,1,3,24,19,2,1,20,19,21,20,1,1,20],
  [2,0,17,0,18,1,2,24,19,1,2,22,20,1,20,21],
  [2,0,17,1,2,29,18,1,1,22,19,1,3,25,20,2,1,21,20,22,21,1,1,21],
  [2,0,18,0,19,1,2,25,20,1,2,23,21,1,21,22],
  [2,0,18,0,20,1,3,26,21,2,1,22,21,23,22,1,1,22],
  [2,0,19,0,20,2,1,23,3,28,21,1,2,24,22,1,22,23],
  [2,0,19,0,21,1,2,25,22,2,1,23,22,24,23,1,1,23],
  [2,0,19,0,22,1,2,25,23,1,23,24],
  [2,0,20,0,22,1,2,26,23,2,1,24,23,25,24,1,1,24],
  [2,0,20,0,23,1,2,26,24,1,24,25],
  [2,0,21,0,23,1,2,27,24,2,1,25,24,26,25,1,1,25],
  [2,0,21,0,24,1,2,27,25,1,25,26],
  [2,0,21,0,24,1,2,28,25,2,1,26,25,27,26,1,1,26],
  [2,0,22,0,25,1,2,28,26,1,26,27],
  [2,0,22,0,25,1,2,29,26,2,1,27,26,28,27,1,1,27],
  [2,0,22,0,26,1,2,29,27,1,27,28],
  [2,0,23,0,26,1,2,30,27,2,1,28,27,29,28,1,1,28],
  [2,0,23,0,27,1,2,30,28,1,28,29],
  [2,0,24,0,27,1,2,31,28,2,1,29,28,30,29,1,1,29],
  [2,0,24,0,28,1,2,31,29,1,29,30],
  [2,0,24,0,28,1,2,32,29,2,1,30,29,31,30,1,1,30],
  [2,0,25,0,29,1,2,32,30,1,30,31],
  [2,0,25,0,29,1,2,33,30,2,1,31,30,32,31,1,1,31],
  [2,0,26,0,30,1,2,33,31,1,31,32],
  [2,0,26,0,30,1,2,34,31,2,1,32,31,33,32,1,1,32],
  [2,0,26,0,31,1,2,34,32,1,32,33],
  [2,0,27,0,31,1,2,35,32,2,1,33,32,34,33,1,1,33],
  [2,0,27,0,32,1,2,35,33,1,33,34],
  [2,0,27,0,32,1,2,36,33,2,1,34,33,35,34,1,1,34],
  [2,0,28,0,33,1,2,36,34,1,34,35],
  [2,0,28,0,33,1,2,37,34,2,1,35,34,36,35,1,1,35],
  [2,0,29,0,34,1,2,37,35,1,35,36],
  [2,0,29,0,34,1,2,38,35,2,1,36,35,37,36,1,1,36],
  [2,0,29,0,35,1,2,38,36,1,36,37],
  [2,0,30,0,35,1,2,39,36,2,1,37,36,38,37,1,1,37],
  [2,0,30,0,36,1,2,39,37,1,37,38],
  [2,0,31,0,36,1,2,40,37,2,1,38,37,39,38,1,1,38],
  [2,0,31,0,37,1,2,40,38,1,38,39],
  [2,0,31,0,37,1,2,41,38,2,1,39,38,40,39,1,1,39],
  [2,0,32,0,38,1,2,41,39,1,39,40],
  [2,0,32,0,38,1,2,42,39,2,1,40,39,41,40,1,1,40],
  [2,0,32,0,39,1,2,42,40,1,40,41],
  [2,0,33,0,39,1,2,43,40,2,1,41,40,42,41,1,1,41],
  [2,0,33,0,40,1,2,43,41,1,41,42],
  [2,0,34,0,40,1,2,44,41,2,1,42,41,43,42,1,1,42],
  [2,0,34,0,41,1,2,44,42,1,42,43],
  [2,0,34,0,41,1,2,45,42,2,1,43,42,44,43,1,1,43],
  [2,0,35,0,42,1,2,45,43,1,43,44],
  [2,0,35,0,40,1,2,51,41,0,42,1,2,46,43,2,1,44,43,45,44,1,1,44],
  [2,0,36,0,41,1,2,50,42,0,43,1,2,46,44,1,44,45],
  [2,0,36,0,41,1,2,52,42,0,43,1,2,47,44,2,1,45,44,46,45,1,1,45],
  [2,0,36,0,42,1,2,51,43,0,44,1,2,47,45,1,45,46],
  [2,0,37,0,42,1,2,53,43,0,44,1,2,48,45,2,1,46,45,47,46,1,1,46],
  [2,0,37,0,42,1,2,55,43,1,2,52,44,1,1,47,45,1,2,48,46,1,46,47],
  [2,0,37,0,43,1,2,54,44,0,45,1,2,49,46,2,1,47,46,48,47,1,1,47],
  [2,0,38,0,43,1,2,56,44,1,2,53,45,1,1,48,46,2,5,53,2,49,47,1,47,48],
  [2,0,38,0,44,1,2,55,45,2,3,56,1,49,46,3,1,48,6,57,2,50,47,2,1,48,47,49,48,1,1,48],
  [2,0,39,0,44,1,3,62,45,1,2,54,46,1,1,49,47,2,5,54,2,50,48,1,48,49],
  [2,0,39,0,44,1,2,59,45,1,3,60,46,2,3,57,1,50,47,3,1,49,5,56,2,51,48,2,1,49,48,50,49,1,1,49],
  [2,0,39,0,45,1,2,57,46,1,2,55,47,1,1,50,48,2,5,55,2,51,49,1,49,50],
  [2,0,40,0,45,1,2,59,46,1,2,56,47,1,2,54,48,2,1,50,4,55,49,2,1,50,49,51,50,1,1,50],
  [2,0,40,0,46,1,2,58,47,1,2,56,48,1,1,51,49,2,6,57,2,52,50,1,50,51],
  [2,0,41,0,46,1,2,60,47,1,2,57,48,1,2,55,49,2,1,51,4,56,50,2,1,51,50,52,51,1,1,51],
  [2,0,41,0,46,1,2,63,47,1,2,59,48,1,2,57,49,1,1,52,50,1,3,54,51,1,51,52],
  [2,0,41,0,47,1,2,61,48,1,2,58,49,1,2,56,50,2,1,52,4,57,51,2,1,52,51,53,52,1,1,52],
  [2,0,42,0,47,1,2,63,48,1,2,60,49,1,3,62,50,1,1,53,51,1,3,55,52,1,52,53],
  [2,0,42,0,48,0,49,1,2,59,50,1,2,57,51,2,1,53,4,58,52,2,1,53,52,54,53,1,1,53],
  [2,0,42,0,48,1,2,64,49,2,1,55,3,66,50,1,3,63,52,1,3,56,53,1,53,54],
  [2,0,43,0,49,0,50,1,2,60,51,1,2,58,52,2,1,54,4,59,53,2,1,54,53,55,54,1,1,54],
  [2,0,43,0,49,0,51,1,3,63,53,1,3,57,54,1,54,55],
  [2,0,44,0,49,1,2,68,50,1,1,57,51,1,2,61,52,1,2,59,53,2,1,55,4,60,54,2,1,55,54,56,55,1,1,55],
  [2,0,44,0,50,0,52,1,3,64,54,1,3,58,55,1,55,56],
  [2,0,44,0,50,1,2,68,51,1,1,58,52,1,2,62,53,1,2,60,54,2,1,56,6,64,55,2,1,56,55,57,56,1,1,56],
  [2,0,45,0,51,0,53,1,2,61,55,1,3,59,56,1,56,57],
  [2,0,45,0,51,0,53,1,2,63,54,1,2,61,55,2,1,57,5,63,56,2,1,57,56,58,57,1,1,57],
  [2,0,45,0,52,0,54,1,2,62,56,1,3,60,57,1,57,58],
  [2,0,46,0,52,0,54,1,2,64,55,1,2,62,56,2,1,58,5,64,57,2,1,58,57,59,58,1,1,58],
  [2,0,46,0,52,1,2,73,53,1,1,61,55,1,2,63,57,1,3,61,58,1,58,59],
  [2,0,47,0,53,0,55,2,1,60,3,69,56,1,2,63,57,2,1,59,5,65,58,2,1,59,58,60,59,1,1,59],
  [2,0,47,0,53,0,56,1,2,64,58,1,3,62,59,1,59,60],
  [2,0,47,0,54,0,57,1,2,64,58,2,1,60,3,63,59,2,1,60,59,61,60,1,1,60],
  [2,0,48,0,54,0,57,1,2,65,59,1,3,63,60,1,60,61],
  [2,0,48,0,55,0,58,1,2,65,59,2,1,61,3,64,60,2,1,61,60,62,61,1,1,61],
  [2,0,49,0,55,0,58,1,2,66,60,1,3,64,61,1,61,62],
  [2,0,49,0,55,1,2,78,56,1,1,65,59,1,2,66,60,2,1,62,3,65,61,2,1,62,61,63,62,1,1,62],
  [2,0,49,0,56,0,59,1,2,67,61,1,3,65,62,1,62,63],
  [2,0,50,0,56,0,60,1,2,67,61,2,1,63,3,66,62,2,1,63,62,64,63,1,1,63],
  [2,0,50,0,57,0,60,1,2,68,62,1,3,66,63,1,63,64],
  [2,0,50,0,57,0,61,1,2,68,62,2,1,64,3,67,63,2,1,64,63,65,64,1,1,64],
  [2,0,51,0,58,0,61,1,2,69,63,1,3,67,64,1,64,65],
  [2,0,51,0,58,0,62,1,2,69,63,2,1,65,3,68,64,2,1,65,64,66,65,1,1,65],
  [2,0,52,0,58,1,2,83,59,1,1,69,62,1,2,70,64,1,3,68,65,1,65,66],
  [2,0,52,0,59,0,63,1,2,70,64,2,1,66,3,69,65,2,1,66,65,67,66,1,1,66],
  [2,0,52,0,59,0,63,1,2,71,65,1,3,69,66,1,66,67],
  [2,0,53,0,60,0,64,1,2,71,65,2,1,67,3,70,66,2,1,67,66,68,67,1,1,67],
  [2,0,53,0,60,0,64,1,2,72,66,1,3,70,67,1,67,68],
  [2,0,54,0,61,0,65,1,2,72,66,2,1,68,3,71,67,2,1,68,67,69,68,1,1,68],
  [2,0,54,0,61,0,65,1,2,73,66,2,5,80,1,69,67,1,3,71,68,1,68,69],
  [2,0,54,0,62,0,66,1,3,76,67,2,1,69,3,72,68,2,1,69,68,70,69,1,1,69],
  [2,0,55,0,62,0,66,1,2,74,67,2,4,78,1,70,68,1,3,72,69,1,69,70],
  [2,0,55,0,62,0,67,1,3,77,68,2,1,70,3,73,69,2,1,70,69,71,70,1,1,70],
  [2,0,55,0,63,0,67,1,2,75,68,2,4,79,1,71,69,1,3,73,70,1,70,71],
  [2,0,56,0,63,0,68,1,3,78,69,2,1,71,3,74,70,2,1,71,70,72,71,1,1,71],
  [2,0,56,0,64,0,68,1,2,76,69,2,3,77,1,72,70,1,3,74,71,1,71,72],
  [2,0,57,0,64,0,69,1,3,79,70,2,1,72,3,75,71,2,1,72,71,73,72,1,1,72],
  [2,0,57,0,65,0,69,1,2,77,70,2,3,78,1,73,71,1,3,75,72,1,72,73],
  [2,0,57,0,65,0,70,1,3,80,71,2,1,73,3,76,72,2,1,73,72,74,73,1,1,73],
  [2,0,58,0,65,0,70,1,2,78,71,2,3,79,1,74,72,1,3,76,73,1,73,74],
  [2,0,58,0,66,0,71,1,3,81,72,2,1,74,3,77,73,2,1,74,73,75,74,1,1,74],
  [2,0,59,0,66,0,71,1,2,79,72,2,3,80,1,75,73,1,3,77,74,1,74,75],
  [2,0,59,0,67,0,72,1,3,82,73,2,1,75,3,78,74,2,1,75,74,76,75,1,1,75],
  [2,0,59,0,67,0,72,2,1,76,4,87,73,2,3,81,1,76,74,1,3,78,75,1,75,76],
  [2,0,60,0,68,0,73,1,4,86,74,2,1,76,3,79,75,2,1,76,75,77,76,1,1,76],
  [2,0,60,0,68,0,73,2,1,77,5,91,74,2,3,82,1,77,75,1,3,79,76,1,76,77],
  [2,0,60,0,68,0,74,1,4,87,75,2,1,77,3,80,76,2,1,77,76,78,77,1,1,77],
  [2,0,61,0,69,0,74,2,1,78,3,85,75,2,3,83,1,78,76,1,3,80,77,1,77,78],
  [2,0,61,0,69,0,75,1,5,90,76,2,1,78,3,81,77,2,1,78,77,79,78,1,1,78],
  [2,0,62,0,70,0,75,2,1,79,3,86,76,2,3,84,1,79,77,1,3,81,78,1,78,79],
  [2,0,62,0,70,0,76,1,4,88,77,2,1,79,3,82,78,2,1,79,78,80,79,1,1,79],
  [2,0,62,0,71,0,76,2,1,80,3,87,77,2,3,85,1,80,78,1,3,82,79,1,79,80],
  [2,0,63,0,71,0,77,1,4,89,78,2,1,80,3,83,79,2,1,80,79,81,80,1,1,80],
  [2,0,63,0,71,0,77,2,1,81,3,88,78,2,3,86,1,81,79,1,3,83,80,1,80,81],
  [2,0,63,0,72,0,78,1,3,87,79,2,1,81,3,84,80,2,1,81,80,82,81,1,1,81],
  [2,0,64,0,72,0,78,2,1,82,3,89,79,2,3,87,1,82,80,1,3,84,81,1,81,82],
  [2,0,64,0,73,0,79,1,3,88,80,2,1,82,3,85,81,2,1,82,81,83,82,1,1,82],
  [2,0,65,0,73,0,79,2,1,83,3,90,80,2,3,88,1,83,81,1,3,85,82,1,82,83],
  [2,0,65,0,74,0,80,1,3,89,81,2,1,83,3,86,82,2,1,83,82,84,83,1,1,83],
  [2,0,65,0,74,0,80,2,1,84,3,91,81,2,3,89,1,84,82,1,3,86,83,1,83,84],
  [2,0,66,0,74,0,81,1,3,90,82,2,1,84,3,87,83,2,1,84,83,85,84,1,1,84],
  [2,0,66,0,75,0,81,2,1,85,4,95,82,2,3,90,1,85,83,1,3,87,84,1,84,85],
  [2,0,67,0,75,0,82,1,3,91,83,2,1,85,3,88,84,2,1,85,84,86,85,1,1,85],
  [2,0,67,0,76,0,82,2,1,86,4,96,83,2,5,96,1,86,84,1,3,88,85,1,85,86],
  [2,0,67,0,76,0,83,1,3,92,84,2,1,86,3,89,85,2,1,86,85,87,86,1,1,86],
  [2,0,68,0,77,0,83,2,1,87,5,100,84,2,6,99,1,87,85,1,3,89,86,1,86,87],
  [2,0,68,0,77,0,84,1,3,93,85,2,1,87,3,90,86,2,1,87,86,88,87,1,1,87],
  [2,0,68,0,78,0,85,2,4,95,1,88,86,1,3,90,87,1,87,88],
  [2,0,69,0,78,0,85,1,3,94,86,2,1,88,3,91,87,2,1,88,87,89,88,1,1,88],
  [2,0,69,0,78,0,86,2,4,96,1,89,87,1,3,91,88,1,88,89],
  [2,0,70,0,79,0,86,1,3,95,87,2,1,89,3,92,88,2,1,89,88,90,89,1,1,89],
  [2,0,70,0,79,0,84,1,2,99,85,0,87,2,4,97,1,90,88,1,3,92,89,1,89,90],
  [2,0,70,0,80,0,87,1,3,96,88,2,1,90,3,93,89,2,1,90,89,91,90,1,1,90],
  [2,0,71,0,80,0,85,1,2,100,86,0,88,2,4,98,1,91,89,1,3,93,90,1,90,91],
  [2,0,71,0,81,0,85,1,2,102,86,2,4,112,1,93,88,1,3,97,89,2,1,91,3,94,90,2,1,91,90,92,91,1,1,91],
  [2,0,72,0,81,0,86,1,2,101,87,0,89,2,4,99,1,92,90,1,3,94,91,1,91,92],
  [2,0,72,0,81,0,86,1,2,103,87,1,2,100,88,1,1,93,89,1,3,98,90,2,1,92,3,95,91,2,1,92,91,93,92,1,1,92],
  [2,0,72,0,82,0,87,1,2,102,88,0,90,2,4,100,1,93,91,1,3,95,92,1,92,93],
  [2,0,73,0,82,0,87,1,2,104,88,1,2,101,89,1,1,94,90,1,3,99,91,2,1,93,3,96,92,2,1,93,92,94,93,1,1,93],
  [2,0,73,0,83,0,87,1,2,106,88,1,2,103,89,1,1,95,91,3,2,96,5,103,1,94,92,1,3,96,93,1,93,94],
  [2,0,73,0,83,0,88,1,2,105,89,1,2,102,90,1,1,95,91,1,3,100,92,2,1,94,3,97,93,2,1,94,93,95,94,1,1,94],
  [2,0,74,0,84,0,88,1,2,107,89,1,2,104,90,1,1,96,92,3,2,97,5,104,1,95,93,1,3,97,94,1,94,95],
  [2,0,74,0,84,0,89,1,2,106,90,1,2,103,91,1,1,96,92,1,3,101,93,2,1,95,3,98,94,2,1,95,94,96,95,1,1,95],
  [2,0,75,0,84,0,89,1,2,108,90,1,2,105,91,1,1,97,93,3,2,98,6,107,1,96,94,1,3,98,95,1,95,96],
  [2,0,75,0,85,0,90,1,3,114,91,1,2,104,92,1,1,97,93,1,3,102,94,2,1,96,3,99,95,2,1,96,95,97,96,1,1,96],
  [2,0,75,0,85,0,90,1,2,109,91,1,2,106,92,2,3,109,1,98,94,1,2,99,95,1,3,99,96,1,96,97],
  [2,0,76,0,86,0,90,1,2,111,91,1,2,107,92,1,2,105,93,1,1,98,94,2,2,100,5,108,95,2,1,97,3,100,96,2,1,97,96,98,97,1,1,97],
  [2,0,76,0,86,0,91,1,2,109,92,1,3,114,93,2,3,110,1,99,95,1,2,100,96,1,3,100,97,1,97,98],
  [2,0,77,0,87,0,91,1,2,112,92,1,2,108,93,1,2,106,94,1,1,99,95,1,2,101,96,2,1,98,3,101,97,2,1,98,97,99,98,1,1,98],
  [2,0,77,0,87,0,92,1,2,110,93,1,2,107,94,2,4,116,1,100,96,1,2,101,97,1,3,101,98,1,98,99],
  [2,0,77,0,87,0,92,1,3,122,93,1,2,109,94,1,2,107,95,1,1,100,96,1,2,102,97,2,1,99,3,102,98,2,1,99,98,100,99,1,1,99],
  [2,0,78,0,88,0,93,1,2,111,94,1,2,108,95,1,2,106,96,1,1,100,97,1,2,102,98,1,3,102,99,1,99,100],
  [2,0,78,0,88,0,93,1,2,113,94,1,2,110,95,1,2,108,96,1,1,101,97,1,2,103,98,2,1,100,3,103,99,2,1,100,99,101,100,1,1,100],
  [2,0,78,0,89,0,93,1,2,116,94,1,2,112,95,1,2,109,96,1,2,107,97,1,1,101,98,1,2,103,99,1,3,103,100,1,100,101],
  [2,0,79,0,89,0,94,1,2,114,95,1,2,111,96,1,2,109,97,1,1,102,98,1,2,104,99,2,1,101,3,104,100,2,1,101,100,102,101,1,1,101],
  [2,0,79,0,90,0,94,1,2,117,95,1,2,113,96,1,2,110,97,1,2,108,98,1,1,102,99,1,2,104,100,1,3,104,101,1,101,102],
  [2,0,80,0,90,0,95,1,2,115,96,1,2,112,97,1,2,110,98,1,1,103,99,1,2,105,100,2,1,102,3,105,101,2,1,102,101,103,102,1,1,102],
  [2,0,80,0,90,0,95,1,2,117,96,1,1,105,97,1,2,111,98,1,2,109,99,0,100,1,2,105,101,1,3,105,102,1,102,103],
  [2,0,80,0,91,0,96,0,97,1,2,113,98,1,3,117,99,0,100,1,2,106,101,2,1,103,3,106,102,2,1,103,102,104,103,1,1,103],
  [2,0,81,0,91,0,96,1,2,118,97,1,1,106,98,1,2,112,99,1,2,110,100,0,101,1,2,106,102,1,3,106,103,1,103,104],
  [2,0,81,0,92,0,97,0,98,1,2,114,99,1,3,118,100,0,101,1,2,107,102,2,1,104,3,107,103,2,1,104,103,105,104,1,1,104],
  [2,0,81,0,92,0,97,1,2,119,98,1,1,107,99,1,2,113,100,1,2,111,101,0,102,1,2,107,103,1,3,107,104,1,104,105],
  [2,0,82,0,93,0,97,1,2,122,98,1,1,108,100,1,3,118,102,1,2,108,103,2,1,105,3,108,104,2,1,105,104,106,105,1,1,105],
  [2,0,82,0,93,0,98,0,100,1,2,114,101,1,2,112,102,0,103,1,2,108,104,1,3,108,105,1,105,106],
  [2,0,83,0,93,0,98,1,2,123,99,1,1,109,101,1,3,119,103,1,2,109,104,2,1,106,3,109,105,2,1,106,105,107,106,1,1,106],
  [2,0,83,0,94,0,99,0,101,1,2,115,102,1,2,113,103,0,104,1,2,109,105,1,3,109,106,1,106,107],
  [2,0,83,0,94,0,99,1,2,123,100,1,1,110,102,1,2,114,104,1,2,110,105,2,1,107,3,110,106,2,1,107,106,108,107,1,1,107],
  [2,0,84,0,95,0,100,0,102,1,2,116,103,1,2,114,104,0,105,1,2,110,106,1,3,110,107,1,107,108],
  [2,0,84,0,95,0,100,1,2,124,101,1,1,111,103,1,2,115,105,1,2,111,106,2,1,108,3,111,107,2,1,108,107,109,108,1,1,108],
  [2,0,85,0,96,0,101,0,103,1,2,117,104,1,2,115,105,0,106,1,2,111,107,2,7,116,3,111,108,1,108,109],
  [2,0,85,0,96,0,101,0,104,1,2,116,106,1,2,112,107,2,1,109,3,112,108,2,1,109,108,110,109,1,1,109],
  [2,0,85,0,97,0,101,1,2,128,102,1,1,113,104,1,2,118,105,1,2,116,106,0,107,1,2,112,108,2,7,117,3,112,109,1,109,110],
  [2,0,86,0,97,0,102,0,105,1,2,117,107,1,2,113,108,2,1,110,3,113,109,2,1,110,109,111,110,1,1,110],
  [2,0,86,0,97,0,102,1,2,128,103,1,1,114,105,1,2,119,106,1,2,117,107,0,108,1,2,113,109,2,7,118,3,113,110,1,110,111],
  [2,0,86,0,98,0,103,0,106,1,2,118,108,1,2,114,109,2,1,111,3,114,110,2,1,111,110,112,111,1,1,111],
  [2,0,87,0,98,0,103,1,2,129,104,1,1,115,106,2,1,113,3,126,107,1,2,118,109,1,2,114,110,2,8,120,3,114,111,1,111,112],
  [2,0,87,0,99,0,104,0,107,1,2,119,109,1,2,115,110,2,1,112,3,115,111,2,1,112,111,113,112,1,1,112],
  [2,0,88,0,99,0,104,0,107,2,1,114,3,127,108,1,2,119,110,1,2,115,111,1,4,116,112,1,112,113],
  [2,0,88,0,100,0,105,0,108,1,2,120,110,1,2,116,111,2,1,113,3,116,112,2,1,113,112,114,113,1,1,113],
  [2,0,88,0,100,0,105,0,109,1,2,120,111,1,2,116,112,1,4,117,113,1,113,114],
  [2,0,89,0,100,0,106,0,109,1,2,121,111,1,2,117,112,2,1,114,3,117,113,2,1,114,113,115,114,1,1,114],
  [2,0,89,0,101,0,106,0,110,1,2,121,112,1,2,117,113,1,4,118,114,1,114,115],
  [2,0,90,0,101,0,106,1,2,134,107,1,1,119,110,1,2,122,111,2,4,130,1,116,112,1,2,118,113,2,1,115,3,118,114,2,1,115,114,116,115,1,1,115],
  [2,0,90,0,102,0,107,0,111,1,2,122,113,1,2,118,114,1,4,119,115,1,115,116],
  [2,0,90,0,102,0,107,0,111,1,2,123,112,2,3,126,1,117,113,1,2,119,114,2,1,116,3,119,115,2,1,116,115,117,116,1,1,116],
  [2,0,91,0,103,0,108,0,112,1,2,123,114,1,2,119,115,1,4,120,116,1,116,117],
  [2,0,91,0,103,0,108,0,112,1,2,124,113,2,3,127,1,118,114,1,2,120,115,2,1,117,3,120,116,2,1,117,116,118,117,1,1,117],
  [2,0,91,0,103,0,109,0,113,1,2,124,115,1,2,120,116,1,4,121,117,1,117,118],
  [2,0,92,0,104,0,109,0,113,1,2,125,114,2,3,128,1,119,115,1,2,121,116,2,1,118,6,125,117,2,1,118,117,119,118,1,1,118],
  [2,0,92,0,104,0,110,0,114,1,2,125,116,1,2,121,117,1,4,122,118,1,118,119],
  [2,0,93,0,105,0,110,0,114,1,2,126,115,2,3,129,1,120,116,1,2,122,117,2,1,119,6,126,118,2,1,119,118,120,119,1,1,119],
  [2,0,93,0,105,0,110,1,2,141,111,1,1,124,115,1,3,131,117,1,2,122,118,1,4,123,119,1,119,120],
  [2,0,93,0,106,0,111,0,115,1,2,127,116,2,3,130,1,121,117,1,2,123,118,2,1,120,6,127,119,2,1,120,119,121,120,1,1,120],
  [2,0,94,0,106,0,111,0,116,1,3,132,118,1,2,123,119,1,4,124,120,1,120,121],
  [2,0,94,0,106,0,112,0,116,1,2,128,117,2,3,131,1,122,118,1,2,124,119,2,1,121,6,128,120,2,1,121,120,122,121,1,1,121],
  [2,0,94,0,107,0,112,0,117,1,3,133,119,1,2,124,120,1,4,125,121,1,121,122],
  [2,0,95,0,107,0,113,0,117,1,2,129,118,2,3,132,1,123,119,1,2,125,120,2,1,122,6,129,121,2,1,122,121,123,122,1,1,122],
  [2,0,95,0,108,0,113,0,118,1,3,134,120,1,2,125,121,1,4,126,122,1,122,123],
  [2,0,96,0,108,0,114,0,118,1,2,130,119,2,4,137,1,124,120,1,2,126,121,2,1,123,6,130,122,2,1,123,122,124,123,1,1,123],
  [2,0,96,0,109,0,114,0,119,1,3,135,121,1,2,126,122,1,4,127,123,1,123,124],
  [2,0,96,0,109,0,115,0,119,1,2,131,120,2,4,138,1,125,121,1,2,127,122,2,1,124,6,131,123,2,1,124,123,125,124,1,1,124],
  [2,0,97,0,109,0,115,0,120,1,4,141,122,1,2,127,123,1,4,128,124,1,124,125]]

/-- The pivot list used for `n` (bottom row `R = n + 1`). -/
def pivots (n : ℕ) : List (ℕ × ℕ) :=
  if n ≤ 1 then [(2, 1), (3, 2)] else halfOf (n + 1) (tbl.getD (n - 2) [])

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
/-- All 249 certificates, checked one after the other by the kernel. -/
theorem allChecks (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 249) : check2 n (pivots n) = true := by
  interval_cases n <;> decide +kernel

end MO514243H1

open MO514243H1 OMA.S_mo_514243 in
theorem OMA.solution : OMA.R_mo_514243_R2.H1 := by
  intro n hn1 hn2 u v d _ _ _
  rcases le_or_gt 0 v with hv | hv
  · exact pos_case n hn1 (pivots n) (allChecks n hn1 hn2) u v d hv
  · have h : (∑ q ∈ (cells n).filter (fun q => -d - 1 < -u * (q.1:ℤ) + -v * q.2),
          q.1.choose q.2) ≠
        ∑ q ∈ (cells n).filter (fun q => -u * (q.1:ℤ) + -v * q.2 ≤ -d - 1), q.1.choose q.2 :=
      pos_case n hn1 (pivots n) (allChecks n hn1 hn2) (-u) (-v) (-d - 1) (by omega)
    have e1 : (cells n).filter (fun q : ℕ × ℕ => -d - 1 < -u * (q.1:ℤ) + -v * q.2) =
        (cells n).filter (fun q : ℕ × ℕ => u * (q.1:ℤ) + v * q.2 ≤ d) := by
      refine Finset.filter_congr (fun q _ => ?_)
      have e : -u * (q.1:ℤ) + -v * q.2 = -(u * q.1 + v * q.2) := by ring
      rw [e]; generalize u * (q.1:ℤ) + v * q.2 = t; omega
    have e2 : (cells n).filter (fun q : ℕ × ℕ => -u * (q.1:ℤ) + -v * q.2 ≤ -d - 1) =
        (cells n).filter (fun q : ℕ × ℕ => d < u * (q.1:ℤ) + v * q.2) := by
      refine Finset.filter_congr (fun q _ => ?_)
      have e : -u * (q.1:ℤ) + -v * q.2 = -(u * q.1 + v * q.2) := by ring
      rw [e]; generalize u * (q.1:ℤ) + v * q.2 = t; omega
    rw [e1, e2] at h
    exact Ne.symm h
