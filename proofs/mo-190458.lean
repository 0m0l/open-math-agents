import OMAStatements.S_mo_190458
import Mathlib

/-! mo-190458: proof of all four parts. Binomial facts, Stirling bounds at the mode, a local
expansion of log-ratios of binomial masses, and the infinite-product bookkeeping. -/
namespace OMA.P190458
open OMA.S_mo_190458 Filter Topology

theorem binMass_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) : 0 ≤ binMass n p k := by
  unfold binMass
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem binMass_sum (n : ℕ) (p : ℝ) : ∑ k ∈ Finset.range (n + 1), binMass n p k = 1 := by
  have h := add_pow p (1 - p) n
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  rw [h]
  rfl

theorem binMass_le_one {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) : binMass n p k ≤ 1 := by
  by_cases hk : k ≤ n
  · rw [← binMass_sum n p]
    exact Finset.single_le_sum (f := fun k => binMass n p k)
      (fun i _ => binMass_nonneg hp0 hp1 i) (Finset.mem_range.2 (by omega))
  · unfold binMass
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem binMass_pos {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : k ≤ n) :
    0 < binMass n p k := by
  unfold binMass
  have : 0 < 1 - p := by linarith
  have : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  positivity

/-- Consecutive ratio. -/
theorem binMass_succ {n : ℕ} (p : ℝ) {i : ℕ} (hi : i < n) :
    binMass n p (i + 1) * ((i + 1) * (1 - p)) = binMass n p i * ((n - i) * p) := by
  unfold binMass
  have h := Nat.choose_succ_right_eq n i
  have h' : ((n.choose (i + 1) : ℕ) : ℝ) * (i + 1) = (n.choose i : ℝ) * ((n : ℝ) - i) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) h
    push_cast [Nat.cast_sub hi.le] at this
    linarith
  have e : n - i = (n - (i + 1)) + 1 := by omega
  rw [e, pow_succ]
  calc p ^ (i + 1) * ((1 - p) ^ (n - (i + 1))) * (n.choose (i + 1) : ℝ) * ((i + 1) * (1 - p))
      = p ^ i * p * (1 - p) ^ (n - (i + 1)) * (1 - p) * ((n.choose (i + 1) : ℝ) * (i + 1)) := by ring
    _ = p ^ i * p * (1 - p) ^ (n - (i + 1)) * (1 - p) * ((n.choose i : ℝ) * ((n : ℝ) - i)) := by rw [h']
    _ = _ := by ring

/-! Stirling bounds at a near-central point. -/

theorem stirling_le {n : ℕ} (hn : n ≠ 0) : Stirling.stirlingSeq n ≤ Real.exp 1 / √2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have := Stirling.stirlingSeq'_antitone (Nat.zero_le k)
  simpa using this

theorem stirling_pos {n : ℕ} (hn : n ≠ 0) : 0 < Stirling.stirlingSeq n :=
  lt_of_lt_of_le (Real.sqrt_pos.2 Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq hn)

theorem fact_eq {n : ℕ} (hn : n ≠ 0) :
    (n.factorial : ℝ) = Stirling.stirlingSeq n * (√(2 * n : ℝ) * (n / Real.exp 1) ^ n) := by
  unfold Stirling.stirlingSeq
  have : 0 < √(2 * n : ℝ) * (n / Real.exp 1) ^ n := by
    have : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    positivity
  field_simp

/-- The exact Stirling identity for a binomial probability. -/
theorem binMass_stirling {n m : ℕ} {p : ℝ} (hm : m ≠ 0) (hmn : m < n) :
    binMass n p m * (Stirling.stirlingSeq m * Stirling.stirlingSeq (n - m) *
        (√(2 * m : ℝ) * √(2 * (n - m : ℕ) : ℝ)))
      = Stirling.stirlingSeq n * √(2 * n : ℝ) *
        ((n * p / m) ^ m * (n * (1 - p) / (n - m : ℕ)) ^ (n - m)) := by
  have hnm : n - m ≠ 0 := by omega
  have hn : n ≠ 0 := by omega
  have hc : (n.choose m : ℝ) * (m.factorial * (n - m).factorial) = n.factorial := by
    rw [Nat.cast_choose ℝ hmn.le]
    have : (0 : ℝ) < m.factorial * (n - m).factorial := by positivity
    field_simp
  rw [fact_eq hm, fact_eq hnm, fact_eq hn] at hc
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hnm' : (0 : ℝ) < (n - m : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hnm
  have he := Real.exp_pos 1
  set e := Real.exp 1
  set M : ℝ := ((m : ℕ) : ℝ)
  set K : ℝ := ((n - m : ℕ) : ℝ)
  have hN : (n : ℝ) = M + K := by
    simp only [M, K]; rw [Nat.cast_sub hmn.le]; ring
  have hpow : ((n : ℝ) / e) ^ n = ((n : ℝ) / e) ^ m * ((n : ℝ) / e) ^ (n - m) := by
    rw [← pow_add]; congr 1; omega
  -- reduce to an identity of powers
  have h1 : ((n : ℝ) / e) ^ m * p ^ m = (M / e) ^ m * ((n : ℝ) * p / M) ^ m := by
    rw [← mul_pow, ← mul_pow]; congr 1; field_simp
  have h2 : ((n : ℝ) / e) ^ (n - m) * (1 - p) ^ (n - m)
      = (K / e) ^ (n - m) * ((n : ℝ) * (1 - p) / K) ^ (n - m) := by
    rw [← mul_pow, ← mul_pow]; congr 1; field_simp
  have hpos : 0 < (M / e) ^ m * (K / e) ^ (n - m) := by positivity
  unfold binMass
  apply mul_right_cancel₀ hpos.ne'
  calc p ^ m * (1 - p) ^ (n - m) * (n.choose m : ℝ) *
        (Stirling.stirlingSeq m * Stirling.stirlingSeq (n - m) * (√(2 * M) * √(2 * K))) *
        ((M / e) ^ m * (K / e) ^ (n - m))
      = p ^ m * (1 - p) ^ (n - m) * ((n.choose m : ℝ) *
        (Stirling.stirlingSeq m * (√(2 * M) * (M / e) ^ m) *
          (Stirling.stirlingSeq (n - m) * (√(2 * K) * (K / e) ^ (n - m))))) := by ring
    _ = p ^ m * (1 - p) ^ (n - m) * (Stirling.stirlingSeq n * (√(2 * (n : ℝ)) * ((n : ℝ) / e) ^ n)) := by
        rw [hc]
    _ = Stirling.stirlingSeq n * √(2 * (n : ℝ)) * ((((n : ℝ) / e) ^ m * p ^ m) *
          (((n : ℝ) / e) ^ (n - m) * (1 - p) ^ (n - m))) := by rw [hpow]; ring
    _ = _ := by rw [h1, h2]; ring

/-- The exponential factor lies in `[exp(-δ²/(npq)), 1]`. -/
theorem expo_bounds {n m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hm : m ≠ 0) (hmn : m < n) :
    Real.exp (-((m - n * p) ^ 2 / (n * p * (1 - p)))) ≤
        (n * p / m) ^ m * (n * (1 - p) / (n - m : ℕ)) ^ (n - m) ∧
      (n * p / m) ^ m * (n * (1 - p) / (n - m : ℕ)) ^ (n - m) ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hnm : n - m ≠ 0 := by omega
  have hK : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hnm
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq : 0 < 1 - p := by linarith
  set K : ℝ := ((n - m : ℕ) : ℝ) with hKdef
  have hNK : K = n - m := by rw [hKdef, Nat.cast_sub hmn.le]
  have hK' : (n : ℝ) - m ≠ 0 := by rw [← hNK]; exact hK.ne'
  have ha : 0 < (n : ℝ) * p / m := by positivity
  have hb : 0 < (n : ℝ) * (1 - p) / K := by positivity
  have hE : 0 < ((n : ℝ) * p / m) ^ m * ((n : ℝ) * (1 - p) / K) ^ (n - m) := by positivity
  have hlog : Real.log (((n : ℝ) * p / m) ^ m * ((n : ℝ) * (1 - p) / K) ^ (n - m))
      = m * Real.log ((n : ℝ) * p / m) + K * Real.log ((n : ℝ) * (1 - p) / K) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  constructor
  · rw [← Real.exp_log hE, Real.exp_le_exp, hlog]
    -- log x ≥ 1 - 1/x
    have l1 : 1 - m / ((n : ℝ) * p) ≤ Real.log ((n : ℝ) * p / m) := by
      have := Real.one_sub_inv_le_log_of_pos ha
      rwa [inv_div] at this
    have l2 : 1 - K / ((n : ℝ) * (1 - p)) ≤ Real.log ((n : ℝ) * (1 - p) / K) := by
      have := Real.one_sub_inv_le_log_of_pos hb
      rwa [inv_div] at this
    have hnp : 0 < (n : ℝ) * p := by positivity
    have hnq : 0 < (n : ℝ) * (1 - p) := by positivity
    have e1 : (m : ℝ) * (1 - m / ((n : ℝ) * p)) + K * (1 - K / ((n : ℝ) * (1 - p)))
        = -((m - n * p) ^ 2 / (n * p * (1 - p))) := by
      rw [hNK]; field_simp; ring
    calc -((m - n * p) ^ 2 / (n * p * (1 - p)))
        = (m : ℝ) * (1 - m / ((n : ℝ) * p)) + K * (1 - K / ((n : ℝ) * (1 - p))) := e1.symm
      _ ≤ _ := by gcongr
  · rw [← Real.exp_log hE, Real.exp_le_one_iff, hlog]
    have l1 := Real.log_le_sub_one_of_pos ha
    have l2 := Real.log_le_sub_one_of_pos hb
    have e1 : (m : ℝ) * ((n : ℝ) * p / m - 1) + K * ((n : ℝ) * (1 - p) / K - 1) = 0 := by
      rw [hNK]; field_simp; ring
    calc (m : ℝ) * Real.log ((n : ℝ) * p / m) + K * Real.log ((n : ℝ) * (1 - p) / K)
        ≤ (m : ℝ) * ((n : ℝ) * p / m - 1) + K * ((n : ℝ) * (1 - p) / K - 1) := by gcongr
      _ = 0 := e1

end OMA.P190458

namespace OMA.P190458
open OMA.S_mo_190458 Filter Topology

theorem log1p_err {x : ℝ} (hx : |x| ≤ 1 / 2) : |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 1
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, div_one, sub_neg_eq_add,
    abs_neg] at h
  have h1 : |x| ^ 2 / (1 - |x|) ≤ 2 * x ^ 2 := by
    rw [div_le_iff₀ (by linarith), sq_abs]
    nlinarith [sq_nonneg x]
  have h2 : |Real.log (1 + x) - x| = |-x + Real.log (1 + x)| := by ring_nf
  rw [h2, add_comm 1 x]
  rw [add_comm 1 x] at h2
  linarith [h, h1, show |-x + Real.log (x + 1)| ≤ |x| ^ 2 / (1 - |x|) by
    simpa [add_comm] using h]

theorem tele (g : ℕ → ℝ) (ε : ℝ) (m : ℕ) :
    ∀ t : ℕ, (∀ i, m ≤ i → i < m + t → |g (i + 1) - g i| ≤ ε) → |g (m + t) - g m| ≤ t * ε := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro h
    have h1 := ih (fun i hi hi' => h i hi (by omega))
    have h2 := h (m + t) (by omega) (by omega)
    rw [show m + (t + 1) = m + t + 1 by ring]
    calc |g (m + t + 1) - g m| = |(g (m + t + 1) - g (m + t)) + (g (m + t) - g m)| := by ring_nf
      _ ≤ |g (m + t + 1) - g (m + t)| + |g (m + t) - g m| := abs_add_le _ _
      _ ≤ ε + t * ε := add_le_add h2 h1
      _ = ((t + 1 : ℕ) : ℝ) * ε := by push_cast; ring

set_option maxHeartbeats 1000000 in
/-- One step of the local expansion. -/
theorem step_bound {n i : ℕ} {p B : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) (hi : i < n)
    (hs : |(i : ℝ) - n * p| ≤ B) (hB : (B + 1) / (n * p) ≤ 1 / 2) :
    |(Real.log (binMass n p (i + 1)) - Real.log (binMass n p i))
        + (2 * ((i : ℝ) - n * p) + 1) / (2 * (n * p * (1 - p)))|
      ≤ 4 * (B + 1) ^ 2 / (n * p) ^ 2 + 1 / (2 * (n * p * (1 - p))) := by
  have hp1 : p < 1 := by linarith
  have hq : 1 / 2 ≤ 1 - p := by linarith
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnp : 0 < (n : ℝ) * p := by positivity
  have hnq : 0 < (n : ℝ) * (1 - p) := by nlinarith
  have hpq : (n : ℝ) * p ≤ n * (1 - p) := by nlinarith
  have hv : 0 < (n : ℝ) * p * (1 - p) := by nlinarith
  set s : ℝ := (i : ℝ) - n * p with hsdef
  set x : ℝ := -s / (n * (1 - p)) with hx
  set y : ℝ := (s + 1) / (n * p) with hy
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) hs
  have hxb : |x| ≤ B / (n * p) := by
    rw [hx, abs_div, abs_neg, abs_of_pos hnq]
    calc |s| / (n * (1 - p)) ≤ B / (n * (1 - p)) := by gcongr
      _ ≤ B / (n * p) := by gcongr
  have hyb : |y| ≤ (B + 1) / (n * p) := by
    rw [hy, abs_div, abs_of_pos hnp]
    gcongr
    calc |s + 1| ≤ |s| + |1| := abs_add_le _ _
      _ ≤ B + 1 := by simp; linarith
  have hx2 : |x| ≤ 1 / 2 := by
    have : B / (n * p) ≤ (B + 1) / (n * p) := by gcongr; linarith
    linarith
  have hy2 : |y| ≤ 1 / 2 := by linarith
  -- the ratio
  have hbi := binMass_pos hp0 hp1 hi.le (n := n)
  have hbi1 := binMass_pos hp0 hp1 (show i + 1 ≤ n by omega) (n := n)
  have hrat := binMass_succ (n := n) p hi
  have hni : ((n : ℝ) - i) * p = n * (1 - p) * (1 + x) * p := by
    rw [hx, hsdef]; field_simp; ring
  have hi1 : ((i : ℝ) + 1) * (1 - p) = n * p * (1 + y) * (1 - p) := by
    rw [hy, hsdef]; field_simp; ring
  have h1x : 0 < 1 + x := by linarith [neg_abs_le x]
  have h1y : 0 < 1 + y := by linarith [neg_abs_le y]
  have hlog : Real.log (binMass n p (i + 1)) - Real.log (binMass n p i)
      = Real.log (1 + x) - Real.log (1 + y) := by
    have e : binMass n p (i + 1) = binMass n p i * ((1 + x) / (1 + y)) := by
      have h2 : binMass n p (i + 1) * (n * p * (1 + y) * (1 - p))
          = binMass n p i * (n * (1 - p) * (1 + x) * p) := by rw [← hni, ← hi1]; exact hrat
      field_simp
      nlinarith [h2]
    rw [e, Real.log_mul hbi.ne' (by positivity), Real.log_div h1x.ne' h1y.ne']
    ring
  have hxy : x - y = -(s + (1 - p)) / (n * p * (1 - p)) := by
    rw [hx, hy]; field_simp; ring
  rw [hlog]
  have ex := log1p_err hx2
  have ey := log1p_err hy2
  have key : Real.log (1 + x) - Real.log (1 + y) + (2 * s + 1) / (2 * (n * p * (1 - p)))
      = (Real.log (1 + x) - x) - (Real.log (1 + y) - y) + (p - 1 / 2) / (n * p * (1 - p)) := by
    have : (2 * s + 1) / (2 * (n * p * (1 - p))) = (s + 1 / 2) / (n * p * (1 - p)) := by
      field_simp
    rw [this]
    have : x - y + (s + 1 / 2) / (n * p * (1 - p)) = (p - 1 / 2) / (n * p * (1 - p)) := by
      rw [hxy]; field_simp; ring
    linarith
  rw [key]
  have hx3 : x ^ 2 ≤ (B + 1) ^ 2 / (n * p) ^ 2 := by
    rw [← sq_abs]
    have : |x| ≤ (B + 1) / (n * p) := by
      have : B / (n * p) ≤ (B + 1) / (n * p) := by gcongr; linarith
      linarith
    calc |x| ^ 2 ≤ ((B + 1) / (n * p)) ^ 2 := by gcongr
      _ = _ := by rw [div_pow]
  have hy3 : y ^ 2 ≤ (B + 1) ^ 2 / (n * p) ^ 2 := by
    rw [← sq_abs]
    calc |y| ^ 2 ≤ ((B + 1) / (n * p)) ^ 2 := by gcongr
      _ = _ := by rw [div_pow]
  have hlast : |(p - 1 / 2) / (n * p * (1 - p))| ≤ 1 / (2 * (n * p * (1 - p))) := by
    rw [abs_div, abs_of_pos hv, abs_of_nonpos (by linarith)]
    rw [div_le_div_iff₀ hv (by positivity)]
    nlinarith
  calc |(Real.log (1 + x) - x) - (Real.log (1 + y) - y) + (p - 1 / 2) / (n * p * (1 - p))|
      ≤ |Real.log (1 + x) - x| + |Real.log (1 + y) - y| + |(p - 1 / 2) / (n * p * (1 - p))| := by
        have := abs_add_le ((Real.log (1 + x) - x) - (Real.log (1 + y) - y))
          ((p - 1 / 2) / (n * p * (1 - p)))
        have := abs_sub (Real.log (1 + x) - x) (Real.log (1 + y) - y)
        linarith
    _ ≤ 2 * x ^ 2 + 2 * y ^ 2 + 1 / (2 * (n * p * (1 - p))) := by linarith
    _ ≤ _ := by
        have : 4 * (B + 1) ^ 2 / (n * p) ^ 2 = 4 * ((B + 1) ^ 2 / (n * p) ^ 2) := by ring
        linarith

end OMA.P190458

namespace OMA.P190458
open OMA.S_mo_190458 Filter Topology

theorem arithB {A σ N : ℝ} (hA : 0 ≤ A) (hσ : 2 * (A + 3) ≤ σ) (hN : σ ^ 2 ≤ N) :
    (A * σ + 1 + 1) / N ≤ 1 / 2 := by
  have hσ0 : 0 < σ := by linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  rw [div_le_iff₀ hN0]
  have : (A * σ + 2) * 2 ≤ σ ^ 2 := by nlinarith only [hA, hσ, hσ0]
  linarith

theorem arithE {A σ N : ℝ} (hA : 0 ≤ A) (hσ : 2 * (A + 3) ≤ σ) (hN : σ ^ 2 ≤ N) :
    (A * σ + 1) * (4 * (A * σ + 1 + 1) ^ 2 / N ^ 2 + 1 / (2 * σ ^ 2))
      ≤ (A + 1) * (4 * (A + 3) ^ 2 + 1) / σ := by
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 1 ≤ σ := by linarith
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN
  have h1 : 4 * (A * σ + 1 + 1) ^ 2 / N ^ 2 ≤ 4 * (A + 2) ^ 2 / σ ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hb : A * σ + 1 + 1 ≤ (A + 2) * σ := by nlinarith only [hσ1, hA]
    have hb0 : 0 ≤ A * σ + 1 + 1 := by positivity
    have h3 : (A * σ + 1 + 1) ^ 2 ≤ ((A + 2) * σ) ^ 2 := by gcongr
    have h4 : σ ^ 2 * σ ^ 2 ≤ N ^ 2 := by
      have : 0 ≤ σ ^ 2 := by positivity
      calc σ ^ 2 * σ ^ 2 ≤ N * N := mul_le_mul hN hN this hN0.le
        _ = N ^ 2 := by ring
    calc 4 * (A * σ + 1 + 1) ^ 2 * σ ^ 2 ≤ 4 * ((A + 2) * σ) ^ 2 * σ ^ 2 := by gcongr
      _ = 4 * (A + 2) ^ 2 * (σ ^ 2 * σ ^ 2) := by ring
      _ ≤ 4 * (A + 2) ^ 2 * N ^ 2 := by gcongr
  have h2 : 1 / (2 * σ ^ 2) ≤ 1 / σ ^ 2 := by
    gcongr; nlinarith only [hσ0]
  have hε2 : 4 * (A * σ + 1 + 1) ^ 2 / N ^ 2 + 1 / (2 * σ ^ 2) ≤ (4 * (A + 2) ^ 2 + 1) / σ ^ 2 := by
    have : (4 * (A + 2) ^ 2 + 1) / σ ^ 2 = 4 * (A + 2) ^ 2 / σ ^ 2 + 1 / σ ^ 2 := by ring
    linarith
  calc (A * σ + 1) * (4 * (A * σ + 1 + 1) ^ 2 / N ^ 2 + 1 / (2 * σ ^ 2))
      ≤ ((A + 1) * σ) * ((4 * (A + 2) ^ 2 + 1) / σ ^ 2) := by
        apply mul_le_mul (by nlinarith only [hσ1, hA]) hε2 (by positivity) (by positivity)
    _ = (A + 1) * (4 * (A + 2) ^ 2 + 1) / σ := by field_simp
    _ ≤ (A + 1) * (4 * (A + 3) ^ 2 + 1) / σ := by
        have h1 : (4 * (A + 2) ^ 2 + 1) ≤ (4 * (A + 3) ^ 2 + 1) := by nlinarith only [hA]
        have h2 : (A + 1) * (4 * (A + 2) ^ 2 + 1) ≤ (A + 1) * (4 * (A + 3) ^ 2 + 1) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        exact div_le_div_of_nonneg_right h2 hσ0.le

theorem local_ratio {n k m : ℕ} {p A : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) (hA : 0 ≤ A)
    (hk : k ≤ n) (hm : m ≤ n)
    (hkc : |(k : ℝ) - n * p| ≤ A * √(n * p * (1 - p))) (hmc : |(m : ℝ) - n * p| ≤ 1)
    (hσ : 2 * (A + 3) ≤ √(n * p * (1 - p))) :
    |(Real.log (binMass n p k) - Real.log (binMass n p m))
        + (((k : ℝ) - n * p) ^ 2 - ((m : ℝ) - n * p) ^ 2) / (2 * (n * p * (1 - p)))|
      ≤ (A + 1) * (4 * (A + 3) ^ 2 + 1) / √(n * p * (1 - p)) := by
  set v := (n : ℝ) * p * (1 - p) with hv
  set σ := √v with hσdef
  have hσ6 : 6 ≤ σ := by linarith
  have hσpos : 0 < σ := by linarith
  have hvσ : v = σ ^ 2 := by
    rw [hσdef, Real.sq_sqrt]
    have : 0 < v := by
      by_contra h
      push Not at h
      have : σ = 0 := by rw [hσdef]; exact Real.sqrt_eq_zero'.2 h
      linarith
    exact this.le
  have hvpos : 0 < v := by rw [hvσ]; positivity
  have hn : (0 : ℝ) < n := by
    by_contra h
    push Not at h
    have : (n : ℝ) = 0 := le_antisymm h (Nat.cast_nonneg n)
    rw [hv, this] at hvpos; simp at hvpos
  have hnp : v ≤ n * p := by
    rw [hv]; have : 0 < (n : ℝ) * p := by positivity
    nlinarith
  set B := A * σ + 1 with hBdef
  have hnp2 : σ ^ 2 ≤ n * p := by rw [← hvσ]; exact hnp
  have hB : (B + 1) / (n * p) ≤ 1 / 2 := by rw [hBdef]; exact arithB hA hσ hnp2
  set g : ℕ → ℝ := fun i => Real.log (binMass n p i) + ((i : ℝ) - n * p) ^ 2 / (2 * v) with hg
  set ε := 4 * (B + 1) ^ 2 / (n * p) ^ 2 + 1 / (2 * v) with hε
  have hstep : ∀ i, i < n → |(i : ℝ) - n * p| ≤ B → |g (i + 1) - g i| ≤ ε := by
    intro i hi hiB
    have h := step_bound hp0 hp hi hiB hB
    have e : g (i + 1) - g i = (Real.log (binMass n p (i + 1)) - Real.log (binMass n p i))
        + (2 * ((i : ℝ) - n * p) + 1) / (2 * (n * p * (1 - p))) := by
      simp only [hg]; push_cast; rw [← hv]; field_simp; ring
    rw [e]; exact h
  have hkB : |(k : ℝ) - n * p| ≤ B := by rw [hBdef]; linarith
  have hmB : |(m : ℝ) - n * p| ≤ B := by
    rw [hBdef]; have : 0 ≤ A * σ := by positivity
    linarith
  have hmain : |g k - g m| ≤ (A * σ + 1) * ε := by
    have hε0 : 0 ≤ ε := by rw [hε]; positivity
    have hkm : |(k : ℝ) - m| ≤ A * σ + 1 := by
      calc |(k : ℝ) - m| = |((k : ℝ) - n * p) - ((m : ℝ) - n * p)| := by ring_nf
        _ ≤ |(k : ℝ) - n * p| + |(m : ℝ) - n * p| := abs_sub _ _
        _ ≤ A * σ + 1 := by linarith
    rcases le_or_gt m k with hmk | hmk
    · have := tele g ε m (k - m) (fun i hi hi' => by
        apply hstep i (by omega)
        rw [abs_le] at hkB hmB ⊢
        have : (m : ℝ) ≤ i := by exact_mod_cast hi
        have : (i : ℝ) ≤ k := by exact_mod_cast (show i ≤ k by omega)
        constructor <;> linarith)
      rw [show m + (k - m) = k by omega] at this
      have hmk' : (m : ℝ) ≤ k := by exact_mod_cast hmk
      have hc : ((k - m : ℕ) : ℝ) = |(k : ℝ) - m| := by
        rw [Nat.cast_sub hmk, abs_of_nonneg (by linarith)]
      rw [hc] at this
      calc |g k - g m| ≤ |(k : ℝ) - m| * ε := this
        _ ≤ (A * σ + 1) * ε := by gcongr
    · have := tele g ε k (m - k) (fun i hi hi' => by
        apply hstep i (by omega)
        rw [abs_le] at hkB hmB ⊢
        have : (k : ℝ) ≤ i := by exact_mod_cast hi
        have : (i : ℝ) ≤ m := by exact_mod_cast (show i ≤ m by omega)
        constructor <;> linarith)
      rw [show k + (m - k) = m by omega] at this
      have hmk' : (k : ℝ) ≤ m := by exact_mod_cast hmk.le
      have hc : ((m - k : ℕ) : ℝ) = |(k : ℝ) - m| := by
        rw [Nat.cast_sub hmk.le, abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [hc, abs_sub_comm] at this
      calc |g k - g m| ≤ |(k : ℝ) - m| * ε := this
        _ ≤ (A * σ + 1) * ε := by gcongr
  have e2 : (Real.log (binMass n p k) - Real.log (binMass n p m))
        + (((k : ℝ) - n * p) ^ 2 - ((m : ℝ) - n * p) ^ 2) / (2 * (n * p * (1 - p))) = g k - g m := by
    simp only [hg]; rw [← hv]; ring
  rw [e2]
  refine le_trans hmain ?_
  have := arithE hA hσ hnp2
  rw [hε, hBdef, hvσ]
  exact this

end OMA.P190458

namespace OMA.P190458
open OMA.S_mo_190458 Filter Topology

theorem prob_pos (j : ℕ) : 0 < prob j := by unfold prob; positivity
theorem prob_le_half (j : ℕ) : prob j ≤ 1 / 2 := by
  unfold prob
  calc (1 / 2 : ℝ) ^ (j + 1) ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = 1 / 2 := by norm_num
theorem prob_lt_one (j : ℕ) : prob j < 1 := by linarith [prob_le_half j]

theorem prob_eq (j : ℕ) : prob j = 1 / 2 ^ (j + 1) := by unfold prob; rw [one_div_pow]

theorem mode_le (n j : ℕ) : (mode n j : ℝ) ≤ (n + 1) * prob j := by
  unfold mode
  have := Nat.cast_div_le (α := ℝ) (m := n + 1) (n := 2 ^ (j + 1))
  rw [prob_eq]; push_cast at this ⊢
  calc _ ≤ ((n : ℝ) + 1) / 2 ^ (j + 1) := this
    _ = _ := by ring

theorem mode_gt (n j : ℕ) : (n + 1) * prob j - 1 < (mode n j : ℝ) := by
  unfold mode
  rw [prob_eq]
  have h2 : (0 : ℝ) < 2 ^ (j + 1) := by positivity
  have hd := Nat.lt_div_mul_add (a := n + 1) (show 0 < 2 ^ (j + 1) by positivity)
  have : ((n + 1 : ℕ) : ℝ) < (((n + 1) / 2 ^ (j + 1) : ℕ) : ℝ) * 2 ^ (j + 1) + 2 ^ (j + 1) := by
    exact_mod_cast hd
  push_cast at this
  rw [sub_lt_iff_lt_add, mul_one_div, div_lt_iff₀ h2]
  linarith

theorem mode_close (n j : ℕ) : |(mode n j : ℝ) - n * prob j| ≤ 1 := by
  have h1 := mode_le n j
  have h2 := mode_gt n j
  have h3 := prob_le_half j
  have h4 := prob_pos j
  rw [abs_le]; constructor <;> nlinarith

theorem mode_le_n {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : mode n j ≤ n := by
  have h := mode_le n j
  have h3 := prob_le_half j
  have : (mode n j : ℝ) ≤ n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [prob_pos j]
  exact_mod_cast this

/-- The mode dominates the mass at zero. -/
theorem zero_le_mode {n m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hm : (m : ℝ) ≤ (n + 1) * p)
    (hmn : m ≤ n) : binMass n p 0 ≤ binMass n p m := by
  have key : ∀ i, i ≤ m → binMass n p 0 ≤ binMass n p i := by
    intro i
    induction i with
    | zero => intro _; exact le_rfl
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hr := binMass_succ (n := n) p (show i < n by omega)
      have hbi := binMass_nonneg hp0.le hp1.le i (n := n)
      have hq : 0 < ((i : ℝ) + 1) * (1 - p) := by
        have : 0 < 1 - p := by linarith
        positivity
      have hii : ((i : ℝ) + 1) ≤ m := by exact_mod_cast hi
      have hle : ((i : ℝ) + 1) * (1 - p) ≤ ((n : ℝ) - i) * p := by nlinarith
      have : binMass n p i ≤ binMass n p (i + 1) := by
        by_contra hc
        push Not at hc
        have : binMass n p (i + 1) * (((i : ℝ) + 1) * (1 - p)) < binMass n p i * (((i : ℝ) + 1) * (1 - p)) :=
          mul_lt_mul_of_pos_right hc hq
        nlinarith
      linarith
  exact key m le_rfl

theorem binMass_zero (n : ℕ) (p : ℝ) : binMass n p 0 = (1 - p) ^ n := by
  unfold binMass; simp

theorem one_sub_ge_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-2 * x) ≤ 1 - x := by
  have hpos : 0 < 1 - x := by linarith
  rw [← Real.exp_log hpos, Real.exp_le_exp]
  have := Real.one_sub_inv_le_log_of_pos hpos
  have h2 : -2 * x ≤ 1 - (1 - x)⁻¹ := by
    rw [show 1 - (1 - x)⁻¹ = -x / (1 - x) by field_simp; ring]
    rw [le_div_iff₀ hpos]; nlinarith
  linarith

theorem modal_factor_ge (n j : ℕ) : Real.exp (-2 * n * prob j) ≤ binMass n (prob j) (mode n j) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hm : mode 0 j = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
    rw [hm]; unfold binMass; simp
  have h0 := zero_le_mode (prob_pos j) (prob_lt_one j) (mode_le n j) (mode_le_n hn j)
  rw [binMass_zero] at h0
  refine le_trans ?_ h0
  have := one_sub_ge_exp (prob_pos j).le (prob_le_half j)
  calc Real.exp (-2 * n * prob j) = Real.exp (-2 * prob j) ^ n := by
        rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ (1 - prob j) ^ n := by gcongr

theorem sum_prob_Ico (J d : ℕ) : ∑ j ∈ Finset.Ico J d, prob j ≤ 1 / 2 ^ J := by
  rcases le_or_gt d J with h | h
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]; positivity
  have : ∑ j ∈ Finset.Ico J d, prob j = (1 / 2 ^ J) * ∑ i ∈ Finset.range (d - J), (1 / 2 : ℝ) ^ (i + 1) := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold prob
    rw [show J + i + 1 = J + (i + 1) by ring, pow_add]
    simp [one_div_pow]
  rw [this]
  have hs : ∑ i ∈ Finset.range (d - J), (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := by
    have := geom_sum_eq (x := (1 / 2 : ℝ)) (by norm_num) (d - J)
    have e : ∑ i ∈ Finset.range (d - J), (1 / 2 : ℝ) ^ (i + 1)
        = (1 / 2) * ∑ i ∈ Finset.range (d - J), (1 / 2 : ℝ) ^ i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [e, this]
    have : (0 : ℝ) ≤ (1 / 2) ^ (d - J) := by positivity
    have : ((1 / 2 : ℝ) ^ (d - J) - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2) ^ (d - J) := by
      field_simp; ring
    rw [this]; linarith
  calc 1 / 2 ^ J * ∑ i ∈ Finset.range (d - J), (1 / 2 : ℝ) ^ (i + 1) ≤ 1 / 2 ^ J * 1 := by
        gcongr
    _ = 1 / 2 ^ J := by ring

/-- Tail product lower bound for the modal factors. -/
theorem tail_ge (n J d : ℕ) :
    Real.exp (-2 * n / 2 ^ J) ≤ ∏ j ∈ Finset.Ico J d, binMass n (prob j) (mode n j) := by
  calc Real.exp (-2 * n / 2 ^ J) ≤ Real.exp (-2 * n * ∑ j ∈ Finset.Ico J d, prob j) := by
        rw [Real.exp_le_exp]
        have := sum_prob_Ico J d
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        rw [show -2 * (n : ℝ) / 2 ^ J = -2 * n * (1 / 2 ^ J) by ring]
        nlinarith
    _ = ∏ j ∈ Finset.Ico J d, Real.exp (-2 * n * prob j) := by
        rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ _ := Finset.prod_le_prod (fun j _ => (Real.exp_pos _).le) (fun j _ => modal_factor_ge n j)

theorem fac_mem (n j : ℕ) (k : ℕ) : 0 ≤ binMass n (prob j) k ∧ binMass n (prob j) k ≤ 1 :=
  ⟨binMass_nonneg (prob_pos j).le (prob_lt_one j).le k, binMass_le_one (prob_pos j).le (prob_lt_one j).le k⟩

theorem cyl_nonneg (n : ℕ) (k : ℕ → ℕ) (d : ℕ) : 0 ≤ cylinder n prob k d :=
  Finset.prod_nonneg fun j _ => (fac_mem n j (k j)).1

theorem cyl_antitone (n : ℕ) (k : ℕ → ℕ) : Antitone (cylinder n prob k) := by
  apply antitone_nat_of_succ_le
  intro d
  unfold cylinder
  rw [Finset.prod_range_succ]
  have := fac_mem n d (k d)
  have h0 : 0 ≤ ∏ j ∈ Finset.range d, binMass n (prob j) (k j) :=
    Finset.prod_nonneg fun j _ => (fac_mem n j (k j)).1
  nlinarith

theorem pm_le (n : ℕ) (k : ℕ → ℕ) (d : ℕ) : pointMass n prob k ≤ cylinder n prob k d :=
  ciInf_le ⟨0, by rintro _ ⟨d, rfl⟩; exact cyl_nonneg n k d⟩ d

theorem pm_nonneg (n : ℕ) (k : ℕ → ℕ) : 0 ≤ pointMass n prob k :=
  le_ciInf fun d => cyl_nonneg n k d

/-- Lower bound for the modal mass through a head product and the tail bound. -/
theorem modal_ge (n J : ℕ) :
    (∏ j ∈ Finset.range J, binMass n (prob j) (mode n j)) * Real.exp (-2 * n / 2 ^ J)
      ≤ modalMass n := by
  unfold modalMass pointMass
  apply le_ciInf
  intro d
  unfold cylinder
  have hT1 : Real.exp (-2 * n / 2 ^ J) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (0 : ℝ) < 2 ^ J := by positivity
    rw [neg_mul, neg_div]; linarith [div_nonneg this.le this.le, div_nonneg (by linarith : (0:ℝ) ≤ 2 * n) this.le]
  rcases le_or_gt d J with h | h
  · rw [← Finset.prod_range_mul_prod_Ico _ h]
    have h0 : 0 ≤ ∏ j ∈ Finset.range d, binMass n (prob j) (mode n j) :=
      Finset.prod_nonneg fun j _ => (fac_mem n j _).1
    have h1 : ∏ j ∈ Finset.Ico d J, binMass n (prob j) (mode n j) ≤ 1 :=
      Finset.prod_le_one (fun j _ => (fac_mem n j _).1) (fun j _ => (fac_mem n j _).2)
    have h2 : 0 ≤ ∏ j ∈ Finset.Ico d J, binMass n (prob j) (mode n j) :=
      Finset.prod_nonneg fun j _ => (fac_mem n j _).1
    have h3 := (Real.exp_pos (-2 * n / 2 ^ J)).le
    calc (∏ j ∈ Finset.range d, binMass n (prob j) (mode n j)) *
          (∏ j ∈ Finset.Ico d J, binMass n (prob j) (mode n j)) * Real.exp (-2 * n / 2 ^ J)
        ≤ (∏ j ∈ Finset.range d, binMass n (prob j) (mode n j)) * 1 * 1 := by gcongr
      _ = _ := by ring
  · rw [← Finset.prod_range_mul_prod_Ico _ h.le]
    have h0 : 0 ≤ ∏ j ∈ Finset.range J, binMass n (prob j) (mode n j) :=
      Finset.prod_nonneg fun j _ => (fac_mem n j _).1
    exact mul_le_mul_of_nonneg_left (tail_ge n J d) h0

theorem part1 : ∀ n : ℕ, 0 < n → ∀ k, pointMass n (fun _ => 1/2) k = 0 := by
  intro n hn k
  have hb : ∀ i, binMass n (1 / 2) i ≤ 1 / 2 := by
    intro i
    unfold binMass
    by_cases hi : i ≤ n
    · have e : (1 / 2 : ℝ) ^ i * (1 - 1 / 2) ^ (n - i) = 1 / 2 ^ n := by
        rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add, show i + (n - i) = n by omega,
          one_div_pow]
      rw [e]
      have hc : n.choose i ≤ 2 ^ (n - 1) := by
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · subst h0; simp; exact Nat.one_le_two_pow
        · obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
          rw [Nat.choose_succ_succ, Nat.succ_sub_one, ← Nat.sum_range_choose n']
          by_cases hi' : i' + 1 ≤ n'
          · have := Finset.add_le_sum (f := fun x => n'.choose x) (s := Finset.range (n' + 1))
              (i := i') (j := i' + 1) (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.2 (by omega)) (Finset.mem_range.2 (by omega)) (by omega)
            simpa using this
          · rw [Nat.choose_eq_zero_of_lt (show n' < i' + 1 by omega), add_zero]
            exact Finset.single_le_sum (f := fun x => n'.choose x) (fun _ _ => Nat.zero_le _)
              (Finset.mem_range.2 (by omega))
      have hc' : (n.choose i : ℝ) ≤ 2 ^ (n - 1) := by exact_mod_cast hc
      have h2 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [h2]
      have : (0 : ℝ) < 2 ^ (n - 1) := by positivity
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      linarith
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have hb0 : ∀ i, 0 ≤ binMass n (1 / 2) i := fun i => binMass_nonneg (by norm_num) (by norm_num) i
  have hcyl : ∀ d, cylinder n (fun _ => 1 / 2) k d ≤ (1 / 2) ^ d := by
    intro d
    unfold cylinder
    calc ∏ j ∈ Finset.range d, binMass n (1 / 2) (k j) ≤ ∏ j ∈ Finset.range d, (1 / 2 : ℝ) :=
          Finset.prod_le_prod (fun j _ => hb0 _) (fun j _ => hb _)
      _ = _ := by simp
  have hnn : ∀ d, 0 ≤ cylinder n (fun _ => 1 / 2) k d := fun d =>
    Finset.prod_nonneg fun j _ => hb0 _
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have := ciInf_le (f := fun d => cylinder n (fun _ => 1 / 2) k d) ⟨0, by
      rintro _ ⟨d, rfl⟩; exact hnn d⟩ d
    unfold pointMass
    linarith [hcyl d]
  · exact le_ciInf hnn

theorem part2 : ∀ n, 0 < modalMass n := by
  intro n
  have := modal_ge n 0
  simp only [Finset.range_zero, Finset.prod_empty, one_mul, pow_zero, div_one] at this
  exact lt_of_lt_of_le (Real.exp_pos _) this

end OMA.P190458

namespace OMA.P190458
open OMA.S_mo_190458 Filter Topology

theorem inf_shift (f : ℕ → ℝ) (hf : Antitone f) (h0 : ∀ d, 0 ≤ f d) (D : ℕ) :
    ⨅ d, f d = ⨅ d, f (D + d) := by
  have hb : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨d, rfl⟩; exact h0 d⟩
  have hb' : BddBelow (Set.range fun d => f (D + d)) := ⟨0, by rintro _ ⟨d, rfl⟩; exact h0 _⟩
  apply le_antisymm
  · exact le_ciInf fun d => ciInf_le hb (D + d)
  · exact le_ciInf fun d => le_trans (ciInf_le hb' d) (hf (by omega))

theorem factor (n D : ℕ) (k : ℕ → ℕ) (hk : ∀ j, D ≤ j → k j = mode n j)
    (hpos : ∀ j, j < D → 0 < binMass n (prob j) (mode n j)) :
    pointMass n prob k
      = (∏ j ∈ Finset.range D, binMass n (prob j) (k j) / binMass n (prob j) (mode n j))
        * modalMass n := by
  set ρ := ∏ j ∈ Finset.range D, binMass n (prob j) (k j) / binMass n (prob j) (mode n j)
  have hρ : 0 ≤ ρ := Finset.prod_nonneg fun j _ => div_nonneg (fac_mem n j _).1 (fac_mem n j _).1
  have hc : ∀ d, cylinder n prob k (D + d) = ρ * cylinder n prob (mode n) (D + d) := by
    intro d
    unfold cylinder
    rw [Finset.prod_range_add, Finset.prod_range_add]
    have e1 : ∏ x ∈ Finset.range d, binMass n (prob (D + x)) (k (D + x))
        = ∏ x ∈ Finset.range d, binMass n (prob (D + x)) (mode n (D + x)) := by
      apply Finset.prod_congr rfl; intro x _; rw [hk (D + x) (by omega)]
    rw [e1]
    have e2 : ∏ x ∈ Finset.range D, binMass n (prob x) (k x)
        = ρ * ∏ x ∈ Finset.range D, binMass n (prob x) (mode n x) := by
      simp only [ρ]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro x hx
      have := hpos x (Finset.mem_range.1 hx)
      field_simp
    rw [e2]; ring
  unfold modalMass pointMass
  rw [inf_shift _ (cyl_antitone n k) (cyl_nonneg n k) D,
    inf_shift _ (cyl_antitone n (mode n)) (cyl_nonneg n (mode n)) D, Real.mul_iInf_of_nonneg hρ]
  exact congrArg _ (funext hc)

theorem pow_dim_sq {n : ℕ} (hn : n ≠ 0) : ((2 : ℝ) ^ dim n) ^ 2 ≤ n := by
  have h1 : 2 ^ (2 * dim n) ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) (by unfold dim; omega)
  have h2 := Nat.pow_log_le_self 2 hn
  have : (2 : ℕ) ^ (2 * dim n) ≤ n := le_trans h1 h2
  rw [← pow_mul, mul_comm]
  exact_mod_cast this

theorem var_ge {n j : ℕ} : (n : ℝ) / 2 ^ (j + 2) ≤ variance n j := by
  unfold variance
  rw [prob_eq]
  have hq : 1 / 2 ≤ 1 - 1 / (2 : ℝ) ^ (j + 1) := by
    have := prob_le_half j; rw [prob_eq] at this; linarith
  have : (n : ℝ) / 2 ^ (j + 2) = n * (1 / 2 ^ (j + 1)) * (1 / 2) := by
    rw [pow_succ]; field_simp
  rw [this]
  have : 0 ≤ (n : ℝ) * (1 / 2 ^ (j + 1)) := by positivity
  gcongr

theorem var_le {n j : ℕ} : variance n j ≤ n := by
  unfold variance
  have := prob_pos j; have := prob_lt_one j
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : prob j * (1 - prob j) ≤ 1 := by nlinarith
  nlinarith

theorem sqrt_two_pow (k : ℕ) : √((2 : ℝ) ^ k) = √2 ^ k := by
  have : (2 : ℝ) ^ k = (√2 ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
  rw [this, Real.sqrt_sq (by positivity)]

theorem inv_sqrt_var {n j : ℕ} (hn : 0 < n) :
    1 / √(variance n j) ≤ √2 ^ (j + 2) / √n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := var_ge (n := n) (j := j)
  have hpos : 0 < (n : ℝ) / 2 ^ (j + 2) := by positivity
  have h2 : √((n : ℝ) / 2 ^ (j + 2)) ≤ √(variance n j) := Real.sqrt_le_sqrt h1
  have h3 : √((n : ℝ) / 2 ^ (j + 2)) = √n / √2 ^ (j + 2) := by
    rw [Real.sqrt_div' _ (by positivity), sqrt_two_pow]
  rw [h3] at h2
  have h4 : 0 < √(n : ℝ) / √2 ^ (j + 2) := by positivity
  calc 1 / √(variance n j) ≤ 1 / (√n / √2 ^ (j + 2)) := one_div_le_one_div_of_le h4 h2
    _ = _ := by rw [one_div_div]

theorem sum_inv_sqrt_var {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ Finset.range (dim n), 1 / √(variance n j) ≤ 5 / √(√n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : (1 : ℝ) < √2 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hr14 : (1.4 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  calc ∑ j ∈ Finset.range (dim n), 1 / √(variance n j)
      ≤ ∑ j ∈ Finset.range (dim n), √2 ^ (j + 2) / √n :=
        Finset.sum_le_sum fun j _ => inv_sqrt_var hn
    _ = (2 / √n) * ∑ j ∈ Finset.range (dim n), √2 ^ j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
        rw [pow_add, show √2 ^ 2 = (2 : ℝ) by rw [sq]; exact hr2]; ring
    _ ≤ (2 / √n) * (√2 ^ dim n / (√2 - 1)) := by
        gcongr
        rw [geom_sum_eq hr.ne']
        have : 0 < √2 - 1 := by linarith
        gcongr
        linarith
    _ ≤ 5 / √(√n) := by
        -- √2 ^ dim ≤ √√n
        have hX := pow_dim_sq hn.ne'
        have hs : √2 ^ dim n ≤ √(√n) := by
          have e : √2 ^ dim n = √(√(((2 : ℝ) ^ dim n) ^ 2)) := by
            rw [Real.sqrt_sq (by positivity), sqrt_two_pow]
          rw [e]
          exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hX)
        have hsn : √(n : ℝ) = √(√n) * √(√n) := (Real.mul_self_sqrt (Real.sqrt_nonneg _)).symm
        have hq : 0 < √(√(n : ℝ)) := by positivity
        rw [hsn]
        have h1 : 2 / (√2 - 1) ≤ 5 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        calc 2 / (√√(n : ℝ) * √√(n : ℝ)) * (√2 ^ dim n / (√2 - 1))
            = (2 / (√2 - 1)) * (√2 ^ dim n / √√(n : ℝ)) / √√(n : ℝ) := by
              have : √2 - 1 ≠ 0 := by linarith
              field_simp
          _ ≤ 5 * 1 / √√(n : ℝ) := by
              gcongr
              rw [div_le_one hq]; exact hs
          _ = _ := by rw [Real.sqrt_mul_self hq.le]; ring

end OMA.P190458

namespace OMA.P190458
open OMA.S_mo_190458 Filter Topology

theorem part4 : ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ k : ℕ → ℕ, central n A k → (∀ j, dim n ≤ j → k j = mode n j) →
        |(pointMass n prob k / modalMass n) / gaussRatio n k - 1| ≤
          C / Real.sqrt (Real.sqrt n) := by
  intro A hA
  set CA := (A + 1) * (4 * (A + 3) ^ 2 + 1) with hCA
  have hCA0 : 0 < CA := by positivity
  refine ⟨10 * CA, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (⌈max (64 * (A + 3) ^ 4) ((5 * CA) ^ 4)⌉₊ + 1)] with n hn
  intro k hk htail
  have hnR : max (64 * (A + 3) ^ 4) ((5 * CA) ^ 4) ≤ (n : ℝ) := by
    have := Nat.le_ceil (max (64 * (A + 3) ^ 4) ((5 * CA) ^ 4))
    have h2 : ((⌈max (64 * (A + 3) ^ 4) ((5 * CA) ^ 4)⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : _ ≤ n)
    linarith
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn64 : 64 * (A + 3) ^ 4 ≤ (n : ℝ) := le_trans (le_max_left _ _) hnR
  have hn5 : (5 * CA) ^ 4 ≤ (n : ℝ) := le_trans (le_max_right _ _) hnR
  have hsqn : 8 * (A + 3) ^ 2 ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by positivity) hnpos.le]; nlinarith
  have hqq : 5 * CA ≤ √(√(n : ℝ)) := by
    rw [Real.le_sqrt (by positivity) (Real.sqrt_nonneg _), Real.le_sqrt (by positivity) hnpos.le]
    nlinarith
  set D := dim n with hD
  have hX := pow_dim_sq hn0.ne'
  have hXs : (2 : ℝ) ^ D ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by positivity) hnpos.le]; exact hX
  -- facts per coordinate
  have hv : ∀ j, j < D → 2 * (A + 3) ≤ √(n * prob j * (1 - prob j)) := by
    intro j hj
    have h1 := var_ge (n := n) (j := j)
    unfold variance at h1
    have h2 : (2 : ℝ) ^ (j + 2) ≤ 2 * √(n : ℝ) := by
      calc (2 : ℝ) ^ (j + 2) ≤ 2 ^ (D + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 2 * 2 ^ D := by ring
        _ ≤ 2 * √(n : ℝ) := by linarith
    have h3 : √(n : ℝ) / 2 ≤ (n : ℝ) / 2 ^ (j + 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hnpos.le
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    rw [Real.le_sqrt (by positivity) (by nlinarith [prob_pos j, prob_lt_one j])]
    nlinarith
  have hkn : ∀ j, j < D → k j ≤ n := by
    intro j hj
    have h1 := hk j hj
    have h2 : variance n j ≤ n := var_le
    have h3 : √(variance n j) ≤ √(n : ℝ) := Real.sqrt_le_sqrt h2
    have h4 := prob_le_half j
    rw [abs_le] at h1
    have h5 : A * √(n : ℝ) ≤ n / 2 := by
      have : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hnpos.le
      have : 2 * A ≤ √(n : ℝ) := by nlinarith
      nlinarith [Real.sqrt_nonneg (n : ℝ)]
    have : (k j : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hmpos : ∀ j, 0 < binMass n (prob j) (mode n j) := fun j =>
    binMass_pos (prob_pos j) (prob_lt_one j) (mode_le_n hn1 j)
  have hkpos : ∀ j, j < D → 0 < binMass n (prob j) (k j) := fun j hj =>
    binMass_pos (prob_pos j) (prob_lt_one j) (hkn j hj)
  -- the local estimate per coordinate
  set T : ℕ → ℝ := fun j => (Real.log (binMass n (prob j) (k j)) - Real.log (binMass n (prob j) (mode n j)))
      + (((k j : ℝ) - n * prob j) ^ 2 - ((mode n j : ℝ) - n * prob j) ^ 2) /
        (2 * (n * prob j * (1 - prob j))) with hT
  have hTj : ∀ j, j < D → |T j| ≤ CA * (1 / √(variance n j)) := by
    intro j hj
    have := local_ratio (prob_pos j) (prob_le_half j) hA.le (hkn j hj) (mode_le_n hn1 j)
      (hk j hj) (mode_close n j) (hv j hj)
    unfold variance
    rw [hCA, mul_one_div]; exact this
  have hsum : |∑ j ∈ Finset.range D, T j| ≤ 5 * CA / √(√(n : ℝ)) := by
    calc |∑ j ∈ Finset.range D, T j| ≤ ∑ j ∈ Finset.range D, |T j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range D, CA * (1 / √(variance n j)) :=
          Finset.sum_le_sum fun j hj => hTj j (Finset.mem_range.1 hj)
      _ = CA * ∑ j ∈ Finset.range D, 1 / √(variance n j) := by rw [Finset.mul_sum]
      _ ≤ CA * (5 / √(√(n : ℝ))) := by gcongr; exact sum_inv_sqrt_var hn0
      _ = 5 * CA / √(√(n : ℝ)) := by ring
  have hqpos : 0 < √(√(n : ℝ)) := by positivity
  have hsum1 : |∑ j ∈ Finset.range D, T j| ≤ 1 := by
    refine le_trans hsum ?_
    rw [div_le_one hqpos]; exact hqq
  -- identify the ratio
  have hfac := factor n D k htail (fun j _ => hmpos j)
  have hmm := part2 n
  have hratio : pointMass n prob k / modalMass n =
      Real.exp (∑ j ∈ Finset.range D,
        (Real.log (binMass n (prob j) (k j)) - Real.log (binMass n (prob j) (mode n j)))) := by
    rw [hfac, mul_div_assoc, div_self hmm.ne', mul_one, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro j hj
    rw [Real.exp_sub, Real.exp_log (hkpos j (Finset.mem_range.1 hj)), Real.exp_log (hmpos j)]
  have hgauss : gaussRatio n k = Real.exp (-(1 / 2 : ℝ) * ∑ j ∈ Finset.range D,
      (((k j : ℝ) - n * prob j) ^ 2 - ((mode n j : ℝ) - n * prob j) ^ 2) /
        (n * prob j * (1 - prob j))) := rfl
  have hfinal : (pointMass n prob k / modalMass n) / gaussRatio n k = Real.exp (∑ j ∈ Finset.range D, T j) := by
    rw [hratio, hgauss, ← Real.exp_sub]
    congr 1
    simp only [hT, Finset.sum_add_distrib]
    rw [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have : (n : ℝ) * prob j * (1 - prob j) ≠ 0 := by
      have := prob_pos j; have := prob_lt_one j
      have : 0 < 1 - prob j := by linarith
      positivity
    field_simp
  rw [hfinal]
  calc |Real.exp (∑ j ∈ Finset.range D, T j) - 1| ≤ 2 * |∑ j ∈ Finset.range D, T j| :=
        Real.abs_exp_sub_one_le hsum1
    _ ≤ 2 * (5 * CA / √(√(n : ℝ))) := by gcongr
    _ = 10 * CA / √(√(n : ℝ)) := by ring

end OMA.P190458

namespace OMA.P190458
open OMA.S_mo_190458 Filter Topology

theorem F_bounds {n : ℕ} (hn : n ≠ 0) :
    Real.pi ≤ Stirling.stirlingSeq n ^ 2 ∧ Stirling.stirlingSeq n ^ 2 ≤ Real.exp 1 ^ 2 / 2 := by
  have h1 := Stirling.sqrt_pi_le_stirlingSeq hn
  have h2 := stirling_le hn
  have h0 : 0 ≤ √Real.pi := Real.sqrt_nonneg _
  constructor
  · calc Real.pi = √Real.pi ^ 2 := (Real.sq_sqrt Real.pi_pos.le).symm
      _ ≤ _ := by gcongr
  · calc Stirling.stirlingSeq n ^ 2 ≤ (Real.exp 1 / √2) ^ 2 := by gcongr; linarith
      _ = _ := by rw [div_pow, Real.sq_sqrt (by norm_num)]

theorem core_lower {b x y z E e π m K n N : ℝ}
    (hsq : b ^ 2 * (y * z * (4 * m * K)) = x * (2 * n) * E ^ 2)
    (hx : π ≤ x) (hy : y ≤ e ^ 2 / 2) (hz : z ≤ e ^ 2 / 2) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z)
    (hE : 1 ≤ e * E) (hm : m ≤ 2 * N) (hK : K ≤ n) (hm0 : 0 ≤ m) (hK0 : 0 ≤ K) (hn : 0 < n) (hN : 0 < N)
    (he : e < 2.72) (he0 : 0 < e) (hpi : 3.14 < π) : 1 / 200 ≤ b ^ 2 * N := by
  have hyz : y * z ≤ (e ^ 2 / 2) * (e ^ 2 / 2) := mul_le_mul hy hz hz0 (by positivity)
  have hmK : m * K ≤ 2 * N * n := mul_le_mul hm hK hK0 (by positivity)
  have hP : y * z * (4 * m * K) ≤ (e ^ 2 / 2) * (e ^ 2 / 2) * (4 * (2 * N * n)) :=
    mul_le_mul hyz (by linarith) (by positivity) (by positivity)
  have hE2 : 1 ≤ e ^ 2 * E ^ 2 := by nlinarith
  have he6 : e ^ 6 ≤ 200 * π := by
    have : e ^ 6 ≤ 2.72 ^ 6 := by gcongr
    nlinarith
  -- b² y z 4 m K e² = x 2n E² e² ≥ π 2n
  have h1 : π * (2 * n) ≤ b ^ 2 * (y * z * (4 * m * K)) * e ^ 2 := by
    rw [hsq]
    have : π * (2 * n) ≤ x * (2 * n) := by gcongr
    have : x * (2 * n) ≤ x * (2 * n) * (e ^ 2 * E ^ 2) := by
      have : 0 ≤ x * (2 * n) := by nlinarith
      nlinarith
    nlinarith
  have hb0 : 0 ≤ b ^ 2 := sq_nonneg b
  have h2 : b ^ 2 * (y * z * (4 * m * K)) * e ^ 2 ≤ b ^ 2 * (e ^ 4 * (2 * N * n)) * e ^ 2 := by
    have : y * z * (4 * m * K) ≤ e ^ 4 * (2 * N * n) := by nlinarith
    gcongr
  have h3 : π * (2 * n) ≤ b ^ 2 * N * (2 * n) * e ^ 6 := by nlinarith
  by_contra hc
  push Not at hc
  have : b ^ 2 * N * (2 * n) * e ^ 6 < 1 / 200 * (2 * n) * (200 * π) := by
    have h4 : b ^ 2 * N * (2 * n) < 1 / 200 * (2 * n) := by
      have : 0 < 2 * n := by linarith
      nlinarith
    have : 0 < e ^ 6 := by positivity
    calc b ^ 2 * N * (2 * n) * e ^ 6 < 1 / 200 * (2 * n) * e ^ 6 := by gcongr
      _ ≤ 1 / 200 * (2 * n) * (200 * π) := by gcongr
  nlinarith

theorem core_upper {b x y z E e π m K n N : ℝ}
    (hsq : b ^ 2 * (y * z * (4 * m * K)) = x * (2 * n) * E ^ 2)
    (hx : x ≤ e ^ 2 / 2) (hy : π ≤ y) (hz : π ≤ z) (hE : E ≤ 1) (hE0 : 0 ≤ E)
    (hm : N / 2 ≤ m) (hK : n / 4 ≤ K) (hn : 0 < n) (hN : 0 < N)
    (he : e < 2.72) (he0 : 0 < e) (hpi : 3.14 < π) : b ^ 2 * N ≤ 2 := by
  have hpi0 : 0 < π := by linarith
  have hyz : π * π ≤ y * z := mul_le_mul hy hz hpi0.le (by linarith)
  have hmK : (N / 2) * (n / 4) ≤ m * K := mul_le_mul hm hK (by positivity) (by linarith)
  have hP : π * π * (4 * ((N / 2) * (n / 4))) ≤ y * z * (4 * m * K) :=
    mul_le_mul hyz (by linarith) (by positivity) (by nlinarith)
  have hQ : x * (2 * n) * E ^ 2 ≤ e ^ 2 / 2 * (2 * n) := by
    have : E ^ 2 ≤ 1 := by nlinarith
    have : 0 ≤ x * (2 * n) ∨ x * (2 * n) < 0 := le_or_gt 0 _
    rcases this with h | h
    · calc x * (2 * n) * E ^ 2 ≤ x * (2 * n) * 1 := by gcongr
        _ ≤ e ^ 2 / 2 * (2 * n) := by nlinarith
    · nlinarith [sq_nonneg E]
  have hb0 : 0 ≤ b ^ 2 := sq_nonneg b
  -- b² π² n N / 2 ≤ b² y z 4 m K = Q ≤ e² n
  have h1 : b ^ 2 * (π * π * (4 * ((N / 2) * (n / 4)))) ≤ e ^ 2 / 2 * (2 * n) := by
    calc b ^ 2 * (π * π * (4 * ((N / 2) * (n / 4)))) ≤ b ^ 2 * (y * z * (4 * m * K)) := by gcongr
      _ = _ := hsq
      _ ≤ _ := hQ
  have hpe : e ^ 2 ≤ π * π := by nlinarith
  by_contra hc
  push Not at hc
  have : 2 * (π * π * n / 2) < b ^ 2 * N * (π * π * n / 2) := by
    have : 0 < π * π * n / 2 := by positivity
    nlinarith
  nlinarith

theorem mid_bound {n j : ℕ} (h2 : 2 ≤ (n : ℝ) * prob j) :
    1 / 200 ≤ binMass n (prob j) (mode n j) ^ 2 * (n * prob j) ∧
      binMass n (prob j) (mode n j) ^ 2 * (n * prob j) ≤ 2 := by
  set p := prob j with hpdef
  set m := mode n j with hmdef
  have hp0 : 0 < p := prob_pos j
  have hp : p ≤ 1 / 2 := prob_le_half j
  have hp1 : p < 1 := by linarith
  have hnp : 0 < (n : ℝ) * p := by linarith
  have hn4 : (4 : ℝ) ≤ n := by nlinarith
  have hmle := mode_le n j
  have hmgt := mode_gt n j
  rw [← hmdef, ← hpdef] at hmle hmgt
  have hm1 : (n : ℝ) * p / 2 ≤ m := by nlinarith
  have hm2 : (m : ℝ) ≤ 2 * (n * p) := by nlinarith
  have hm0 : m ≠ 0 := by
    intro h; rw [h] at hm1; push_cast at hm1; linarith
  have hmn : m < n := by
    have : (m : ℝ) < n := by nlinarith
    exact_mod_cast this
  set K : ℕ := n - m with hKdef
  have hKR : (K : ℝ) = n - m := by rw [hKdef, Nat.cast_sub hmn.le]
  have hK1 : (n : ℝ) / 4 ≤ K := by rw [hKR]; nlinarith
  have hK2 : (K : ℝ) ≤ n := by rw [hKR]; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have hK0 : K ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hid := binMass_stirling (p := p) hm0 hmn
  rw [← hKdef] at hid
  have hE := expo_bounds hp0 hp1 hm0 hmn
  rw [← hKdef] at hE
  set E := ((n : ℝ) * p / m) ^ m * ((n : ℝ) * (1 - p) / K) ^ (n - m) with hEdef
  have hδ : (m - n * p) ^ 2 / (n * p * (1 - p)) ≤ 1 := by
    have hc := mode_close n j
    rw [← hmdef, ← hpdef] at hc
    have : ((m : ℝ) - n * p) ^ 2 ≤ 1 := by
      have := sq_abs ((m : ℝ) - n * p)
      nlinarith [abs_nonneg ((m : ℝ) - n * p)]
    rw [div_le_one (by nlinarith)]
    nlinarith
  have hE1 : Real.exp (-1) ≤ E := le_trans (Real.exp_le_exp.2 (by linarith)) hE.1
  have hE2 : E ≤ 1 := hE.2
  have hEpos : 0 < E := lt_of_lt_of_le (Real.exp_pos _) hE1
  obtain ⟨Fn1, Fn2⟩ := F_bounds hn0
  obtain ⟨Fm1, Fm2⟩ := F_bounds hm0
  obtain ⟨FK1, FK2⟩ := F_bounds hK0
  set b := binMass n p m
  set Fn := Stirling.stirlingSeq n
  set Fm := Stirling.stirlingSeq m
  set FK := Stirling.stirlingSeq K
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hKpos : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK0
  -- square the identity
  have hsq : b ^ 2 * (Fm ^ 2 * FK ^ 2 * (4 * m * K)) = Fn ^ 2 * (2 * n) * E ^ 2 := by
    have := congrArg (fun x => x ^ 2) hid
    have e1 : (√(2 * (m : ℝ)) * √(2 * (K : ℝ))) ^ 2 = 4 * m * K := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    have e2 : √(2 * (n : ℝ)) ^ 2 = 2 * n := Real.sq_sqrt (by positivity)
    calc b ^ 2 * (Fm ^ 2 * FK ^ 2 * (4 * m * K))
        = (b * (Fm * FK * (√(2 * (m : ℝ)) * √(2 * (K : ℝ))))) ^ 2 := by rw [mul_pow, mul_pow, mul_pow, e1]
      _ = (Fn * √(2 * (n : ℝ)) * E) ^ 2 := this
      _ = Fn ^ 2 * (2 * n) * E ^ 2 := by rw [mul_pow, mul_pow, e2]
  have he1 : Real.exp 1 < 2.72 := by have := Real.exp_one_lt_d9; linarith
  have he0 := Real.exp_pos 1
  have hpi1 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hem1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  rw [hem1] at hE1
  have hE1' : 1 ≤ Real.exp 1 * E := by
    have := mul_le_mul_of_nonneg_left hE1 he0.le
    rwa [mul_inv_cancel₀ he0.ne'] at this
  constructor
  · exact core_lower hsq Fn1 Fm2 FK2 (le_trans Real.pi_pos.le Fm1) (le_trans Real.pi_pos.le FK1)
      hE1' hm2 hK2 hmR.le hKpos.le (by positivity) hnp he1 he0 hpi1
  · exact core_upper hsq Fn2 Fm1 FK1 hE2 hEpos.le hm1 hK1 (by positivity) hnp he1 he0 hpi1

theorem mid_log {n j : ℕ} (h2 : 2 ≤ (n : ℝ) * prob j) :
    |Real.log (binMass n (prob j) (mode n j)) + 1 / 2 * Real.log (n * prob j)| ≤ 3 := by
  obtain ⟨h1, h3⟩ := mid_bound h2
  have hnp : 0 < (n : ℝ) * prob j := by linarith
  set b := binMass n (prob j) (mode n j)
  have hb : 0 < b := by
    rcases (sq_nonneg b).lt_or_eq with h | h
    · have : b ≠ 0 := by intro hb; rw [hb] at h; simp at h
      have hb0 : 0 ≤ b := binMass_nonneg (prob_pos j).le (prob_lt_one j).le _
      exact lt_of_le_of_ne hb0 (Ne.symm this)
    · rw [← h] at h1; simp at h1; linarith
  have hx : 0 < b ^ 2 * (n * prob j) := by positivity
  have hlog : Real.log (b ^ 2 * (n * prob j)) = 2 * Real.log b + Real.log (n * prob j) := by
    rw [Real.log_mul (by positivity) hnp.ne', Real.log_pow]; push_cast; ring
  have hup : Real.log (b ^ 2 * (n * prob j)) ≤ 6 := by
    calc Real.log (b ^ 2 * (n * prob j)) ≤ Real.log 2 := Real.log_le_log hx h3
      _ ≤ 6 := by have := Real.log_two_lt_d9; linarith
  have hlo : -6 ≤ Real.log (b ^ 2 * (n * prob j)) := by
    have : Real.log (1 / 200) ≤ Real.log (b ^ 2 * (n * prob j)) := Real.log_le_log (by norm_num) h1
    have h200 : Real.log (1 / 200) = -Real.log 200 := by rw [one_div, Real.log_inv]
    have : Real.log 200 ≤ 6 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.exp_one_gt_d9
      have : (2.7182818283 : ℝ) ^ 6 ≤ Real.exp 1 ^ 6 := by gcongr
      rw [← Real.exp_nat_mul] at this
      norm_num at this ⊢
      linarith
    linarith
  rw [abs_le]; constructor <;> linarith

end OMA.P190458

namespace OMA.P190458
open OMA.S_mo_190458 Filter Topology

theorem sum_succ_id (J : ℕ) : ∑ j ∈ Finset.range J, ((j : ℝ) + 1) = J * (J + 1) / 2 := by
  induction J with
  | zero => simp
  | succ J ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

set_option maxHeartbeats 1000000 in
theorem est3 {n : ℕ} (hn : 4 ≤ n) :
    |Real.log (modalMass n) + Real.log n ^ 2 / (4 * Real.log 2)| ≤ 9 + 6 * Real.log n := by
  set L := Nat.log 2 n with hL
  have hn0 : n ≠ 0 := by omega
  have hL1 : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hn0
  have hL2 : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hL2' : 2 ≤ L := by
    rw [hL]; exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
  set J := L - 1 with hJ
  have hJL : J + 1 = L := by omega
  set lam := Real.log 2 with hlam
  have hlam0 : 0 < lam := Real.log_pos (by norm_num)
  have hlam1 : lam < 0.7 := by have := Real.log_two_lt_d9; linarith
  have hlam2 : 0.69 < lam := by have := Real.log_two_gt_d9; linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlogn1 : (L : ℝ) * lam ≤ Real.log n := by
    have : ((2 : ℝ) ^ L) ≤ n := by exact_mod_cast hL1
    have := Real.log_le_log (by positivity) this
    rwa [Real.log_pow] at this
  have hlogn2 : Real.log n < ((L : ℝ) + 1) * lam := by
    have : (n : ℝ) < 2 ^ (L + 1) := by exact_mod_cast hL2
    have := Real.log_lt_log hnR this
    rw [Real.log_pow] at this; push_cast at this; linarith
  -- head factors
  have h2 : ∀ j, j < J → 2 ≤ (n : ℝ) * prob j := by
    intro j hj
    rw [prob_eq]
    have : (2 : ℝ) ^ (j + 2) ≤ n := by
      have : 2 ^ (j + 2) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast le_trans this hL1
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    calc 2 * (2 : ℝ) ^ (j + 1) = 2 ^ (j + 2) := by ring
      _ ≤ n := this
  have hbpos : ∀ j, j < J → 0 < binMass n (prob j) (mode n j) := fun j _ =>
    binMass_pos (prob_pos j) (prob_lt_one j) (mode_le_n (by omega) j)
  set P := ∏ j ∈ Finset.range J, binMass n (prob j) (mode n j) with hP
  have hPpos : 0 < P := Finset.prod_pos fun j hj => hbpos j (Finset.mem_range.1 hj)
  have hlogP : Real.log P = ∑ j ∈ Finset.range J, Real.log (binMass n (prob j) (mode n j)) :=
    Real.log_prod (fun j hj => (hbpos j (Finset.mem_range.1 hj)).ne')
  have hlogp : ∀ j, Real.log ((n : ℝ) * prob j) = Real.log n - ((j : ℝ) + 1) * lam := by
    intro j
    rw [Real.log_mul hnR.ne' (prob_pos j).ne', prob_eq, one_div, Real.log_inv, Real.log_pow]
    push_cast; ring
  set S := ∑ j ∈ Finset.range J, (-(1 / 2) * (Real.log n - ((j : ℝ) + 1) * lam)) with hS
  have hPS : |Real.log P - S| ≤ 3 * J := by
    rw [hlogP, hS, ← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range J, (Real.log (binMass n (prob j) (mode n j)) -
            -(1 / 2) * (Real.log n - ((j : ℝ) + 1) * lam))|
        ≤ ∑ j ∈ Finset.range J, |Real.log (binMass n (prob j) (mode n j)) -
            -(1 / 2) * (Real.log n - ((j : ℝ) + 1) * lam)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range J, (3 : ℝ) := by
          apply Finset.sum_le_sum; intro j hj
          have := mid_log (h2 j (Finset.mem_range.1 hj))
          rw [hlogp] at this
          have e : Real.log (binMass n (prob j) (mode n j)) - -(1 / 2) * (Real.log n - ((j : ℝ) + 1) * lam)
              = Real.log (binMass n (prob j) (mode n j)) + 1 / 2 * (Real.log n - ((j : ℝ) + 1) * lam) := by ring
          rw [e]; exact this
      _ = 3 * J := by simp; ring
  have hSform : S = -(1 / 2) * (J * Real.log n - lam * (J * (J + 1) / 2)) := by
    rw [hS, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_succ_id]
    simp; ring
  -- modal mass between P e^{-8} and P
  have hMle : modalMass n ≤ P := pm_le n (mode n) J
  have hMge : P * Real.exp (-8) ≤ modalMass n := by
    refine le_trans ?_ (modal_ge n J)
    gcongr
    rw [neg_mul, neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
    have : (n : ℝ) < 2 ^ (L + 1) := by exact_mod_cast hL2
    have e : (2 : ℝ) ^ (L + 1) = 4 * 2 ^ J := by rw [← hJL]; ring
    nlinarith
  have hMpos : 0 < modalMass n := part2 n
  have hlogM1 : Real.log (modalMass n) ≤ Real.log P := Real.log_le_log hMpos hMle
  have hlogM2 : Real.log P - 8 ≤ Real.log (modalMass n) := by
    have := Real.log_le_log (by positivity) hMge
    rwa [Real.log_mul hPpos.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  -- the quadratic identity
  set u := Real.log n - lam * J with hu
  have hu1 : lam ≤ u := by
    have : (L : ℝ) = J + 1 := by exact_mod_cast hJL.symm
    rw [hu]; rw [this] at hlogn1; nlinarith
  have hu2 : u ≤ 2 * lam := by
    have : (L : ℝ) = J + 1 := by exact_mod_cast hJL.symm
    rw [hu]; rw [this] at hlogn2; nlinarith
  have hquad : S + Real.log n ^ 2 / (4 * lam) = (u ^ 2 + lam ^ 2 * J) / (4 * lam) := by
    rw [hSform, hu]; field_simp; ring
  have hq0 : 0 ≤ (u ^ 2 + lam ^ 2 * J) / (4 * lam) := by positivity
  have hq1 : (u ^ 2 + lam ^ 2 * J) / (4 * lam) ≤ lam * (4 + J) / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have : u ^ 2 ≤ 4 * lam ^ 2 := by nlinarith
    nlinarith
  have hJlog : (J : ℝ) * lam ≤ Real.log n := by
    have : (J : ℝ) ≤ L := by exact_mod_cast (show J ≤ L by omega)
    nlinarith
  have hlogn0 : 0 ≤ Real.log n := le_trans (by positivity) hJlog
  have hJ6 : (J : ℝ) ≤ 1.45 * Real.log n := by
    have : (J : ℝ) * 0.69 ≤ (J : ℝ) * lam := by gcongr
    nlinarith
  have hlJ : lam * (4 + J) / 4 ≤ 0.7 + 0.175 * J := by
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    nlinarith only [hlam1, hJ0, hlam0]
  have hPS' := abs_le.1 hPS
  rw [abs_le]
  constructor
  · linarith [hPS'.1, hPS'.2, hlogM1, hlogM2, hquad, hq0, hq1, hJ6, hlJ, hlogn0]
  · linarith [hPS'.1, hPS'.2, hlogM1, hlogM2, hquad, hq0, hq1, hJ6, hlJ, hlogn0]

theorem part3 : Tendsto (fun n : ℕ => Real.log (modalMass n) / (Real.log n)^2) atTop
    (𝓝 (-(1 / (4 * Real.log 2)))) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n : ℕ => (Real.log n)⁻¹) atTop (𝓝 0) := hlog.inv_tendsto_atTop
  have hg : Tendsto (fun n : ℕ => 9 * ((Real.log n)⁻¹) ^ 2 + 6 * (Real.log n)⁻¹) atTop (𝓝 0) := by
    have := (hinv.pow 2).const_mul 9 |>.add (hinv.const_mul 6)
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hg
  filter_upwards [eventually_ge_atTop 4, hlog.eventually_gt_atTop 0] with n hn hpos
  have h := est3 hn
  rw [Real.norm_eq_abs]
  have hlam : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : Real.log (modalMass n) / Real.log n ^ 2 - -(1 / (4 * Real.log 2))
      = (Real.log (modalMass n) + Real.log n ^ 2 / (4 * Real.log 2)) / Real.log n ^ 2 := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos (by positivity : 0 < Real.log n ^ 2)]
  calc |Real.log (modalMass n) + Real.log n ^ 2 / (4 * Real.log 2)| / Real.log n ^ 2
      ≤ (9 + 6 * Real.log n) / Real.log n ^ 2 := by gcongr
    _ = 9 * ((Real.log n)⁻¹) ^ 2 + 6 * (Real.log n)⁻¹ := by field_simp

end OMA.P190458

theorem OMA.solution : type_of% @OMA.S_mo_190458.main :=
  ⟨OMA.P190458.part1, OMA.P190458.part2, OMA.P190458.part3, OMA.P190458.part4⟩
