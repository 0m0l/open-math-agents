import OMAStatements.S_mo_507693
import Mathlib

open Filter Topology Finset Real MeasureTheory

namespace OMA.P_mo_507693

/-- Rising factorial `(s)_n` as a real number. -/
noncomputable def P (s : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval s

lemma P_zero (s : ℝ) : P s 0 = 1 := by simp [P]

lemma P_succ (s : ℝ) (n : ℕ) : P s (n + 1) = P s n * (s + n) := by
  simp [P, ascPochhammer_succ_eval]

lemma P_add (s : ℝ) (m n : ℕ) : P s (m + n) = P s m * P (s + m) n := by
  induction n with
  | zero => simp [P_zero]
  | succ n ih =>
    rw [← add_assoc, P_succ, ih, P_succ]
    push_cast
    ring

lemma P_succ_left (s : ℝ) (n : ℕ) : P s (n + 1) = s * P (s + 1) n := by
  rw [add_comm n 1, P_add, P_succ, P_zero]
  push_cast
  ring

lemma P_ne_zero {s : ℝ} (hs : ∀ k : ℕ, s ≠ -k) (n : ℕ) : P s n ≠ 0 := by
  induction n with
  | zero => simp [P_zero]
  | succ n ih =>
    rw [P_succ]
    refine mul_ne_zero ih ?_
    intro h
    exact hs n (by linarith)

lemma P_pos {s : ℝ} (hs : 0 < s) (n : ℕ) : 0 < P s n := by
  induction n with
  | zero => simp [P_zero]
  | succ n ih =>
    rw [P_succ]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    positivity

lemma P_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (n : ℕ) : P s n ≤ P t n := by
  induction n with
  | zero => simp [P_zero]
  | succ n ih =>
    rw [P_succ, P_succ]
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact mul_le_mul ih (by linarith) (by linarith) ((P_pos (by linarith) n).le)

lemma P_ge {s : ℝ} (hs : 1 ≤ s) (n : ℕ) (hn : 1 ≤ n) : s ≤ P s n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [P_succ, P_zero]
    · rw [P_succ]
      have h1 := ih hpos
      have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith

lemma P_neg_nat {k n : ℕ} (h : k < n) : P (-(k : ℝ)) n = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show k + r + 1 = (k + 1) + r by ring, P_add, P_succ]
  simp

/-- The hypergeometric coefficient `(a)_n (b)_n / ((c)_n n!)`. -/
noncomputable def T (a b c : ℝ) (n : ℕ) : ℝ :=
  ((n.factorial : ℝ))⁻¹ * P a n * P b n * (P c n)⁻¹

lemma T_zero (a b c : ℝ) : T a b c 0 = 1 := by simp [T, P_zero]

lemma T_succ (a b c : ℝ) (n : ℕ) :
    T a b c (n + 1) = T a b c n * ((a + n) * (b + n) / ((c + n) * (n + 1))) := by
  simp only [T, P_succ, Nat.factorial_succ, Nat.cast_mul, mul_inv, div_eq_mul_inv]
  push_cast
  ring

lemma hyp_eq (a b c x : ℝ) : ordinaryHypergeometric a b c x = ∑' n, T a b c n * x ^ n := by
  rw [ordinaryHypergeometric_eq_tsum]
  rfl

lemma one_le_radius {a b c : ℝ} (hc : ∀ k : ℕ, c ≠ -k) :
    (1 : ENNReal) ≤ (ordinaryHypergeometricSeries ℝ a b c).radius := by
  by_cases ha : ∃ k : ℕ, a = -k
  · obtain ⟨k, rfl⟩ := ha
    rw [ordinaryHypergeometric_radius_top_of_neg_nat₁]
    exact le_top
  by_cases hb : ∃ k : ℕ, b = -k
  · obtain ⟨k, rfl⟩ := hb
    rw [ordinaryHypergeometric_radius_top_of_neg_nat₂]
    exact le_top
  push Not at ha hb
  rw [ordinaryHypergeometricSeries_radius_eq_one]
  intro kn
  refine ⟨fun h => ha kn (by linarith), fun h => hb kn (by linarith), fun h => hc kn (by linarith)⟩

lemma summable_T {a b c x : ℝ} (hc : ∀ k : ℕ, c ≠ -k) (hx : |x| < 1) :
    Summable (fun n => |T a b c n * x ^ n|) := by
  have hmem : x ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a b c).radius := by
    refine lt_of_lt_of_le ?_ (one_le_radius hc)
    rw [edist_dist, Real.dist_eq, sub_zero]
    exact ENNReal.ofReal_lt_one.mpr hx
  have := (ordinaryHypergeometricSeries ℝ a b c).summable_norm_apply hmem
  refine this.congr fun n => ?_
  rw [ordinaryHypergeometricSeries_apply_eq, Real.norm_eq_abs, smul_eq_mul]
  rfl


/-! ## Clausen's identity (parametric) -/

/-- `h_j(a) = (a/2)_j^2 / ((a+1/2)_j j!)`. -/
noncomputable def hC (a : ℝ) (j : ℕ) : ℝ := T (a / 2) (a / 2) (a + 1 / 2) j

/-- `s_n(a) = (a)_n^3 / ((2a)_n (a+1/2)_n n!)`. -/
noncomputable def sC (a : ℝ) (n : ℕ) : ℝ :=
  ((n.factorial : ℝ))⁻¹ * P a n ^ 3 * (P (2 * a) n)⁻¹ * (P (a + 1 / 2) n)⁻¹

lemma sC_zero (a : ℝ) : sC a 0 = 1 := by simp [sC, P_zero]

lemma hC_zero (a : ℝ) : hC a 0 = 1 := by simp [hC, T_zero]

lemma clausen_alg (a c x y u v u' v' : ℝ) (hc : c = a + 1 / 2) (h1 : c + x ≠ 0) (h2 : c + y ≠ 0)
    (h3 : x + 1 ≠ 0) (h4 : y + 1 ≠ 0)
    (hu : u' = u * ((a / 2 + x) * (a / 2 + x) / ((c + x) * (x + 1))))
    (hv : v' = v * ((a / 2 + y) * (a / 2 + y) / ((c + y) * (y + 1)))) :
    -(a + (x + y)) ^ 3 * (u * v) + (2 * a + (x + y)) * (c + (x + y)) * ((x + y) + 1) * (u * v')
      = (-(x + 1) * (2 * a + 2 * (x + 1) - 1) * (2 * a - 2 * (x + 1) + 3 * (x + y) + 2) / 2) * u' * v
        - (-x * (2 * a + 2 * x - 1) * (2 * a - 2 * x + 3 * (x + y) + 2) / 2) * u * v' := by
  subst hu hv
  have key : (-(a + (x + y)) ^ 3 * (u * v) + (2 * a + (x + y)) * (c + (x + y)) * ((x + y) + 1) *
      (u * (v * ((a / 2 + y) * (a / 2 + y) / ((c + y) * (y + 1)))))
      - ((-(x + 1) * (2 * a + 2 * (x + 1) - 1) * (2 * a - 2 * (x + 1) + 3 * (x + y) + 2) / 2) *
        (u * ((a / 2 + x) * (a / 2 + x) / ((c + x) * (x + 1)))) * v
        - (-x * (2 * a + 2 * x - 1) * (2 * a - 2 * x + 3 * (x + y) + 2) / 2) * u *
          (v * ((a / 2 + y) * (a / 2 + y) / ((c + y) * (y + 1)))))) *
      ((c + x) * (x + 1) * ((c + y) * (y + 1))) = 0 := by
    field_simp
    subst hc
    ring
  have hD : (c + x) * (x + 1) * ((c + y) * (y + 1)) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero h1 h3) (mul_ne_zero h2 h4)
  have := (mul_eq_zero.mp key).resolve_right hD
  linarith

/-- The certificate. -/
noncomputable def cX (a : ℝ) (n j : ℕ) : ℝ :=
  -(j : ℝ) * (2 * a + 2 * j - 1) * (2 * a - 2 * j + 3 * n + 2) / 2

lemma clausen_rec {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ((2 * a + n) * (a + 1 / 2 + n) * (n + 1)) * ∑ j ∈ range (n + 2), hC a j * hC a (n + 1 - j)
      = (a + n) ^ 3 * ∑ j ∈ range (n + 1), hC a j * hC a (n - j) := by
  set F : ℕ → ℝ := fun j => cX a n j * hC a j * hC a (n + 1 - j) with hF
  have hterm : ∀ j ∈ range (n + 1), -(a + n) ^ 3 * (hC a j * hC a (n - j)) +
      ((2 * a + n) * (a + 1 / 2 + n) * (n + 1)) * (hC a j * hC a (n + 1 - j)) = F (j + 1) - F j := by
    intro j hj
    rw [mem_range] at hj
    obtain ⟨m, rfl⟩ : ∃ m, n = j + m := ⟨n - j, by omega⟩
    have e1 : j + m - j = m := by omega
    have e2 : j + m + 1 - j = m + 1 := by omega
    have e3 : j + m + 1 - (j + 1) = m := by omega
    simp only [hF, cX, e1, e2, e3]
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have := clausen_alg a (a + 1 / 2) j m (hC a j) (hC a m) (hC a (j + 1)) (hC a (m + 1)) rfl
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by rw [hC, hC, T_succ]) (by rw [hC, hC, T_succ])
    push_cast
    linear_combination this
  have hsum := sum_congr rfl hterm
  rw [sum_range_sub, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  have hF0 : F 0 = 0 := by simp [hF, cX]
  have hFn : F (n + 1) = -((2 * a + n) * (a + 1 / 2 + n) * (n + 1)) * hC a (n + 1) := by
    simp only [hF, cX, show n + 1 - (n + 1) = 0 by omega, hC_zero]
    push_cast
    ring
  rw [sum_range_succ _ (n + 1), show n + 1 - (n + 1) = 0 by omega, hC_zero]
  rw [hF0, hFn] at hsum
  linear_combination hsum

lemma sC_succ {a : ℝ} (ha : 0 < a) (n : ℕ) :
    sC a (n + 1) * ((2 * a + n) * (a + 1 / 2 + n) * (n + 1)) = sC a n * (a + n) ^ 3 := by
  have h1 := P_pos (s := 2 * a) (by linarith) n
  have h2 := P_pos (s := a + 1 / 2) (by linarith) n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h3 : (0 : ℝ) < 2 * a + n := by linarith
  have h4 : (0 : ℝ) < a + 1 / 2 + n := by linarith
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  simp only [sC, P_succ, Nat.factorial_succ, Nat.cast_mul]
  push_cast
  field_simp

theorem clausen_coeff {a : ℝ} (ha : 0 < a) (n : ℕ) :
    ∑ j ∈ range (n + 1), hC a j * hC a (n - j) = sC a n := by
  induction n with
  | zero => simp [hC_zero, sC_zero]
  | succ n ih =>
    have hr := clausen_rec ha n
    have hs := sC_succ ha n
    rw [ih] at hr
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hp : ((2 * a + n) * (a + 1 / 2 + n) * (n + 1)) ≠ 0 := by positivity
    apply mul_left_cancel₀ hp
    linear_combination hr - hs

lemma P_one (n : ℕ) : P 1 n = n.factorial := by
  induction n with
  | zero => simp [P_zero]
  | succ n ih =>
    rw [P_succ, ih, Nat.factorial_succ]
    push_cast
    ring

lemma hC_nonneg {a : ℝ} (ha : 0 < a) (j : ℕ) : 0 ≤ hC a j := by
  have h1 := P_pos (s := a / 2) (by linarith) j
  have h2 := P_pos (s := a + 1 / 2) (by linarith) j
  simp only [hC, T]
  positivity

lemma hC_le_one {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 2) (j : ℕ) : hC a j ≤ 1 := by
  have h1 := P_pos (s := a / 2) (by linarith) j
  have h2 := P_pos (s := a + 1 / 2) (by linarith) j
  have hf : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  have e : hC a j = (P (a / 2) j / j.factorial) * (P (a / 2) j / P (a + 1 / 2) j) := by
    simp only [hC, T]
    field_simp
  have b1 : P (a / 2) j / j.factorial ≤ 1 := by
    rw [div_le_one hf, ← P_one]
    exact P_mono (by linarith) (by linarith) j
  have b2 : P (a / 2) j / P (a + 1 / 2) j ≤ 1 := by
    rw [div_le_one h2]
    exact P_mono (by linarith) (by linarith) j
  rw [e]
  calc (P (a / 2) j / j.factorial) * (P (a / 2) j / P (a + 1 / 2) j) ≤ 1 * 1 := by
        apply mul_le_mul b1 b2 (by positivity) (by norm_num)
    _ = 1 := by norm_num

lemma sC_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < sC a n := by
  have h0 := P_pos ha n
  have h1 := P_pos (s := 2 * a) (by linarith) n
  have h2 := P_pos (s := a + 1 / 2) (by linarith) n
  simp only [sC]
  positivity

lemma sC_le_one {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (n : ℕ) : sC a n ≤ 1 := by
  have h0 := P_pos ha n
  have h1 := P_pos (s := 2 * a) (by linarith) n
  have h2 := P_pos (s := a + 1 / 2) (by linarith) n
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have e : sC a n = (P a n / n.factorial) * (P a n / P (2 * a) n) * (P a n / P (a + 1 / 2) n) := by
    simp only [sC]
    field_simp
  have b1 : P a n / n.factorial ≤ 1 := by
    rw [div_le_one hf, ← P_one]
    exact P_mono ha ha1 n
  have b2 : P a n / P (2 * a) n ≤ 1 := by
    rw [div_le_one h1]
    exact P_mono ha (by linarith) n
  have b3 : P a n / P (a + 1 / 2) n ≤ 1 := by
    rw [div_le_one h2]
    exact P_mono ha (by linarith) n
  rw [e]
  have c1 : 0 ≤ P a n / n.factorial := by positivity
  have c2 : 0 ≤ P a n / P (2 * a) n := by positivity
  calc (P a n / n.factorial) * (P a n / P (2 * a) n) * (P a n / P (a + 1 / 2) n) ≤ 1 * 1 * 1 := by
        apply mul_le_mul (mul_le_mul b1 b2 c2 (by norm_num)) b3 (by positivity) (by norm_num)
    _ = 1 := by norm_num

theorem clausen_series {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∑' n, sC a n * (1 / 4) ^ n = (∑' j, hC a j * (1 / 4) ^ j) ^ 2 := by
  have hs : Summable fun j => ‖hC a j * (1 / 4 : ℝ) ^ j‖ := by
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
    have h0 := hC_nonneg ha j
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc hC a j * (1 / 4 : ℝ) ^ j ≤ 1 * (1 / 4) ^ j := by
          gcongr
          exact hC_le_one ha (by linarith) j
      _ = (1 / 4) ^ j := one_mul _
  rw [sq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs hs]
  refine tsum_congr fun n => ?_
  rw [← clausen_coeff ha n, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  have : (1 / 4 : ℝ) ^ n = (1 / 4) ^ j * (1 / 4) ^ (n - j) := by
    rw [← pow_add]
    congr 1
    omega
  rw [this]
  ring

/-! ## Derivatives in the parameter -/

/-- `Σ_{i<n} 1/(s+i)`, the log-derivative of `(s)_n`. -/
noncomputable def Dg (s : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, 1 / (s + i)

lemma P_hasDerivAt {s : ℝ} (hs : 0 < s) (n : ℕ) :
    HasDerivAt (fun x => P x n) (P s n * Dg s n) s := by
  induction n with
  | zero => simpa [P_zero, Dg] using hasDerivAt_const s (1 : ℝ)
  | succ n ih =>
    have h1 : HasDerivAt (fun x => P x n * (x + n)) (P s n * Dg s n * (s + n) + P s n * 1) s :=
      ih.mul ((hasDerivAt_id s).add_const _)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hsn : s + n ≠ 0 := by positivity
    convert h1 using 1
    · ext x
      rw [P_succ]
    · rw [P_succ, Dg, Dg, sum_range_succ]
      field_simp

lemma P_comp_hasDerivAt {c d a : ℝ} (hpos : 0 < c * a + d) (n : ℕ) :
    HasDerivAt (fun x => P (c * x + d) n) (P (c * a + d) n * Dg (c * a + d) n * c) a := by
  have h1 : HasDerivAt (fun x => c * x + d) c a := by
    simpa using ((hasDerivAt_id a).const_mul c).add_const d
  exact (P_hasDerivAt hpos n).comp a h1

/-- Log-derivative of `s_n`. -/
noncomputable def sL (a : ℝ) (n : ℕ) : ℝ := 3 * Dg a n - 2 * Dg (2 * a) n - Dg (a + 1 / 2) n

lemma sC_hasDerivAt {a : ℝ} (ha : 0 < a) (n : ℕ) :
    HasDerivAt (fun x => sC x n) (sC a n * sL a n) a := by
  have h1 : HasDerivAt (fun x => P x n) (P a n * Dg a n) a := P_hasDerivAt ha n
  have h2 : HasDerivAt (fun x => P (2 * x + 0) n) (P (2 * a + 0) n * Dg (2 * a + 0) n * 2) a :=
    P_comp_hasDerivAt (by linarith) n
  have h3 : HasDerivAt (fun x => P (1 * x + 1 / 2) n)
      (P (1 * a + 1 / 2) n * Dg (1 * a + 1 / 2) n * 1) a :=
    P_comp_hasDerivAt (by linarith) n
  simp only [add_zero, one_mul, mul_one] at h2 h3
  have hp0 := P_pos ha n
  have hp2 := P_pos (s := 2 * a) (by linarith) n
  have hp3 := P_pos (s := a + 1 / 2) (by linarith) n
  have e1 := (h1.pow 3).const_mul ((n.factorial : ℝ))⁻¹
  have e2 := e1.mul (h2.inv hp2.ne')
  have e3 := e2.mul (h3.inv hp3.ne')
  apply HasDerivAt.congr_deriv e3
  simp only [sC, sL, Pi.mul_apply, Pi.pow_apply, Pi.inv_apply]
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  field_simp
  ring

lemma Dg_nonneg {s : ℝ} (hs : 0 < s) (n : ℕ) : 0 ≤ Dg s n := by
  unfold Dg
  refine sum_nonneg fun i _ => ?_
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  positivity

lemma Dg_le {s : ℝ} (hs : 2 / 5 ≤ s) (n : ℕ) : Dg s n ≤ 5 / 2 * n := by
  unfold Dg
  calc ∑ i ∈ range n, 1 / (s + i) ≤ ∑ i ∈ range n, (5 / 2 : ℝ) := by
        refine sum_le_sum fun i _ => ?_
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
        rw [div_le_iff₀ (by linarith)]
        nlinarith
    _ = 5 / 2 * n := by simp; ring

lemma sL_abs_le {a : ℝ} (ha : 2 / 5 ≤ a) (n : ℕ) : |sL a n| ≤ 15 * n := by
  have h1 := Dg_nonneg (s := a) (by linarith) n
  have h2 := Dg_nonneg (s := 2 * a) (by linarith) n
  have h3 := Dg_nonneg (s := a + 1 / 2) (by linarith) n
  have g1 := Dg_le (s := a) ha n
  have g2 := Dg_le (s := 2 * a) (by linarith) n
  have g3 := Dg_le (s := a + 1 / 2) (by linarith) n
  unfold sL
  rw [abs_le]
  constructor <;> nlinarith

/-- The series `S(a) = Σ s_n(a) 4^{-n}`. -/
noncomputable def Sser (a : ℝ) : ℝ := ∑' n, sC a n * (1 / 4) ^ n

theorem Sser_hasDerivAt :
    HasDerivAt Sser (∑' n, sC (1 / 2) n * sL (1 / 2) n * (1 / 4) ^ n) (1 / 2) := by
  have hu : Summable fun n : ℕ => 15 * ((n : ℝ) ^ 1 * (1 / 4) ^ n) :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)).mul_left 15
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun n a => sC a n * (1 / 4 : ℝ) ^ n)
    (g' := fun n a => sC a n * sL a n * (1 / 4 : ℝ) ^ n) (t := Set.Ioo (2 / 5 : ℝ) (3 / 5))
    (y₀ := 1 / 2) (y := 1 / 2) hu isOpen_Ioo isPreconnected_Ioo
    (fun n y hy => (sC_hasDerivAt (by linarith [hy.1]) n).mul_const _)
    (fun n y hy => by
      have h1 := sC_pos (a := y) (by linarith [hy.1]) n
      have h2 := sC_le_one (a := y) (by linarith [hy.1]) (by linarith [hy.2]) n
      have h3 := sL_abs_le (a := y) hy.1.le n
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h1,
        abs_of_pos (by positivity : (0 : ℝ) < (1 / 4) ^ n)]
      have h4 : (0 : ℝ) ≤ (1 / 4) ^ n := by positivity
      calc sC y n * |sL y n| * (1 / 4) ^ n ≤ 1 * (15 * n) * (1 / 4) ^ n := by gcongr
        _ = 15 * ((n : ℝ) ^ 1 * (1 / 4) ^ n) := by ring)
    (by norm_num) (by
      refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1))
      · have := sC_pos (a := 1 / 2) (by norm_num) n
        positivity
      · have := sC_le_one (a := 1 / 2) (by norm_num) (by norm_num) n
        have h4 : (0 : ℝ) ≤ (1 / 4) ^ n := by positivity
        calc sC (1 / 2) n * (1 / 4) ^ n ≤ 1 * (1 / 4) ^ n := by gcongr
          _ = (1 / 4) ^ n := one_mul _) (by norm_num)
  exact key


/-! ## Real Beta integrals -/

lemma beta_integrand_eq {p q x : ℝ} (hx : x ∈ Set.uIcc (0 : ℝ) 1) :
    ((x ^ (p - 1) * (1 - x) ^ (q - 1) : ℝ) : ℂ) =
      (x : ℂ) ^ ((p : ℂ) - 1) * (1 - (x : ℂ)) ^ ((q : ℂ) - 1) := by
  rw [Set.uIcc_of_le zero_le_one] at hx
  obtain ⟨h0, h1⟩ := hx
  push_cast
  rw [Complex.ofReal_cpow h0, Complex.ofReal_cpow (by linarith)]
  push_cast
  ring_nf

lemma beta_intervalIntegrable {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntervalIntegrable (fun x : ℝ => x ^ (p - 1) * (1 - x) ^ (q - 1)) volume 0 1 := by
  have hc := Complex.betaIntegral_convergent (u := (p : ℂ)) (v := (q : ℂ)) (by simpa using hp)
    (by simpa using hq)
  have hn := hc.norm
  rw [intervalIntegrable_iff] at hn ⊢
  refine hn.congr_fun (fun x hx => ?_) measurableSet_uIoc
  rw [Set.uIoc_of_le zero_le_one] at hx
  have hx' : x ∈ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le zero_le_one]; exact ⟨hx.1.le, hx.2⟩
  simp only
  rw [← beta_integrand_eq hx', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  have h0 : 0 ≤ x := hx.1.le
  have h1 : 0 ≤ 1 - x := by linarith [hx.2]
  positivity

theorem beta_real {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ x in (0 : ℝ)..1, x ^ (p - 1) * (1 - x) ^ (q - 1) =
      Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (p : ℂ)) (t := (q : ℂ))
    (by simpa using hp) (by simpa using hq)
  have hB : Complex.betaIntegral (p : ℂ) (q : ℂ) =
      ((∫ x in (0 : ℝ)..1, x ^ (p - 1) * (1 - x) ^ (q - 1) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx => ?_
    exact (beta_integrand_eq hx).symm
  rw [hB, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal] at h
  have h' : Real.Gamma p * Real.Gamma q =
      Real.Gamma (p + q) * ∫ x in (0 : ℝ)..1, x ^ (p - 1) * (1 - x) ^ (q - 1) := by
    exact_mod_cast h
  have hG : Real.Gamma (p + q) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp
  linarith

/-! ## Triplication formula (Bohr–Mollerup) -/

/-- Auxiliary function for the triplication formula. -/
noncomputable def triGamma (s : ℝ) : ℝ :=
  Real.Gamma (s / 3) * Real.Gamma ((s + 1) / 3) * Real.Gamma ((s + 2) / 3) * 3 ^ (s - 1 / 2) /
    (2 * π)

lemma triGamma_add_one (s : ℝ) (hs : s ≠ 0) : triGamma (s + 1) = s * triGamma s := by
  have h3 : (s / 3) ≠ 0 := div_ne_zero hs (by norm_num)
  simp only [triGamma]
  rw [show (s + 1 + 1) / 3 = (s + 2) / 3 by ring, show (s + 1 + 2) / 3 = s / 3 + 1 by ring,
    Real.Gamma_add_one h3, show s + 1 - 1 / 2 = (s - 1 / 2) + 1 by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_one, show (s + 1) / 3 = (s + 1) / 3 by rfl]
  field_simp

lemma triGamma_one : triGamma 1 = 1 := by
  simp only [triGamma]
  rw [show (1 : ℝ) / 3 = 1 / 3 by rfl, show ((1 : ℝ) + 1) / 3 = 1 - 1 / 3 by ring,
    show ((1 : ℝ) + 2) / 3 = 1 by ring, Real.Gamma_one, Real.Gamma_mul_Gamma_one_sub]
  have hs : Real.sin (π * (1 / 3)) = √3 / 2 := by
    rw [show π * (1 / 3) = π / 3 by ring, Real.sin_pi_div_three]
  rw [hs, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  have h3 : (0 : ℝ) < √3 := by positivity
  field_simp

lemma convex_logGamma_aff (c : ℝ) (hc : 0 ≤ c) :
    ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ => Real.log (Real.Gamma ((x + c) / 3))) := by
  have h := Real.convexOn_log_Gamma.comp_affineMap
    ((DistribSMul.toLinearMap ℝ ℝ (1 / 3 : ℝ)).toAffineMap + AffineMap.const ℝ ℝ (c / 3))
  refine (h.subset ?_ (convex_Ioi 0)).congr ?_
  · intro x hx
    simp only [Set.mem_preimage, AffineMap.coe_add, LinearMap.coe_toAffineMap, AffineMap.coe_const,
      Pi.add_apply, DistribSMul.toLinearMap_apply, Function.const_apply, smul_eq_mul, Set.mem_Ioi]
    have : 0 < x := hx
    positivity
  · intro x _
    simp only [Function.comp_apply, AffineMap.coe_add, LinearMap.coe_toAffineMap,
      AffineMap.coe_const, Pi.add_apply, DistribSMul.toLinearMap_apply, Function.const_apply,
      smul_eq_mul]
    congr 2
    ring

lemma triGamma_log_convex : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (Real.log ∘ triGamma) := by
  have hlin : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ => (x - 1 / 2) * Real.log 3 - Real.log (2 * π)) := by
    have := (convexOn_id (convex_Ioi (0 : ℝ))).smul (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
    refine (this.add_const (-(1 / 2 * Real.log 3) - Real.log (2 * π))).congr ?_
    intro x _
    simp only [id, smul_eq_mul, Pi.add_apply]
    ring
  have h0 := convex_logGamma_aff 0 le_rfl
  have h1 := convex_logGamma_aff 1 zero_le_one
  have h2 := convex_logGamma_aff 2 zero_le_two
  refine (((h0.add h1).add h2).add hlin).congr ?_
  intro x hx
  have hx' : 0 < x := hx
  have g0 : 0 < Real.Gamma ((x + 0) / 3) := Real.Gamma_pos_of_pos (by positivity)
  have g1 : 0 < Real.Gamma ((x + 1) / 3) := Real.Gamma_pos_of_pos (by positivity)
  have g2 : 0 < Real.Gamma ((x + 2) / 3) := Real.Gamma_pos_of_pos (by positivity)
  have g3 : (0 : ℝ) < 3 ^ (x - 1 / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hpi : (0 : ℝ) < 2 * π := by positivity
  simp only [Function.comp_apply, triGamma, Pi.add_apply]
  rw [show x / 3 = (x + 0) / 3 by ring]
  rw [Real.log_div (by positivity) hpi.ne', Real.log_mul (by positivity) g3.ne',
    Real.log_mul (by positivity) g2.ne', Real.log_mul g0.ne' g1.ne', Real.log_rpow (by norm_num)]
  ring

theorem triplication {s : ℝ} (hs : 0 < s) : triGamma s = Real.Gamma s := by
  refine Real.eq_Gamma_of_log_convex triGamma_log_convex
    (fun {y} hy => triGamma_add_one y hy.ne') (fun {y} hy => ?_) triGamma_one hs
  have g0 : 0 < Real.Gamma (y / 3) := Real.Gamma_pos_of_pos (by positivity)
  have g1 : 0 < Real.Gamma ((y + 1) / 3) := Real.Gamma_pos_of_pos (by positivity)
  have g2 : 0 < Real.Gamma ((y + 2) / 3) := Real.Gamma_pos_of_pos (by positivity)
  have g3 : (0 : ℝ) < 3 ^ (y - 1 / 2) := Real.rpow_pos_of_pos (by norm_num) _
  simp only [triGamma]
  positivity

/-! ## Digamma relations -/

lemma Gamma_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt Real.Gamma (deriv Real.Gamma s) s :=
  (Real.differentiableAt_Gamma (fun m => by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    intro h; linarith)).hasDerivAt

/-- `ψ(1/6) - ψ(5/6) = -√3 π` from the reflection formula. -/
theorem digamma_refl :
    deriv Real.Gamma (1 / 6) * Real.Gamma (5 / 6) - Real.Gamma (1 / 6) * deriv Real.Gamma (5 / 6)
      = -(2 * √3 * π ^ 2) := by
  have hA := Gamma_hasDerivAt (s := 1 / 6) (by norm_num)
  have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) (1 / 6) := by
    simpa using (hasDerivAt_id' (1 / 6 : ℝ)).const_sub 1
  have hB : HasDerivAt (fun x => Real.Gamma (1 - x)) (deriv Real.Gamma (5 / 6) * (-1)) (1 / 6) := by
    have hG := Gamma_hasDerivAt (s := 5 / 6) (by norm_num)
    rw [show (5 : ℝ) / 6 = 1 - 1 / 6 by norm_num] at hG
    have := HasDerivAt.comp (h := fun x : ℝ => 1 - x) (1 / 6) hG h2
    rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num] at this
    exact this
  have hL : HasDerivAt (fun x => Real.Gamma x * Real.Gamma (1 - x))
      (deriv Real.Gamma (1 / 6) * Real.Gamma (1 - 1 / 6) +
        Real.Gamma (1 / 6) * (deriv Real.Gamma (5 / 6) * (-1))) (1 / 6) := hA.mul hB
  have hs : HasDerivAt (fun x => Real.sin (π * x)) (Real.cos (π * (1 / 6)) * π) (1 / 6) := by
    have h1 : HasDerivAt (fun x : ℝ => π * x) π (1 / 6) := by
      simpa using (hasDerivAt_id' (1 / 6 : ℝ)).const_mul π
    exact (Real.hasDerivAt_sin (π * (1 / 6))).comp (1 / 6) h1
  have hne : Real.sin (π * (1 / 6)) ≠ 0 := by
    rw [show π * (1 / 6) = π / 6 by ring, Real.sin_pi_div_six]; norm_num
  have hR : HasDerivAt (fun x => π / Real.sin (π * x))
      ((0 * Real.sin (π * (1 / 6)) - π * (Real.cos (π * (1 / 6)) * π)) /
        Real.sin (π * (1 / 6)) ^ 2) (1 / 6) := (hasDerivAt_const (1 / 6 : ℝ) π).div hs hne
  have heq : (fun x => Real.Gamma x * Real.Gamma (1 - x)) = fun x => π / Real.sin (π * x) := by
    ext x; exact Real.Gamma_mul_Gamma_one_sub x
  rw [heq] at hL
  have hu := hL.unique hR
  rw [show π * (1 / 6) = π / 6 by ring, Real.sin_pi_div_six, Real.cos_pi_div_six,
    show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num] at hu
  linear_combination hu


lemma Gamma_div3_hasDerivAt (d : ℝ) {a : ℝ} (h : 0 < (a + d) / 3) :
    HasDerivAt (fun x => Real.Gamma ((x + d) / 3)) (deriv Real.Gamma ((a + d) / 3) * (1 / 3)) a := by
  have h1 : HasDerivAt (fun x : ℝ => (x + d) / 3) (1 / 3) a := by
    simpa using ((hasDerivAt_id a).add_const d).div_const 3
  exact (Gamma_hasDerivAt h).comp a h1

lemma Gamma_sixth_mul : Real.Gamma (1 / 6) * Real.Gamma (5 / 6) = 2 * π := by
  have := Real.Gamma_mul_Gamma_one_sub (1 / 6)
  rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num, show π * (1 / 6) = π / 6 by ring,
    Real.sin_pi_div_six] at this
  rw [this]
  ring

/-- `ψ(1/2) = ln 3 + (ψ(1/6) + ψ(1/2) + ψ(5/6))/3` (derivative of the triplication formula). -/
theorem digamma_trip :
    6 * π * deriv Real.Gamma (1 / 2) =
      deriv Real.Gamma (1 / 6) * Real.Gamma (1 / 2) * Real.Gamma (5 / 6) +
        Real.Gamma (1 / 6) * deriv Real.Gamma (1 / 2) * Real.Gamma (5 / 6) +
        Real.Gamma (1 / 6) * Real.Gamma (1 / 2) * deriv Real.Gamma (5 / 6) +
      6 * π * Real.Gamma (1 / 2) * Real.log 3 := by
  have h0 := Gamma_div3_hasDerivAt 0 (a := 1 / 2) (by norm_num)
  have h1 := Gamma_div3_hasDerivAt 1 (a := 1 / 2) (by norm_num)
  have h2 := Gamma_div3_hasDerivAt 2 (a := 1 / 2) (by norm_num)
  have hsub : HasDerivAt (fun x : ℝ => x - 1 / 2) 1 (1 / 2) := by
    simpa using (hasDerivAt_id' (1 / 2 : ℝ)).sub_const (1 / 2)
  have h3 : HasDerivAt (fun x : ℝ => (3 : ℝ) ^ (x - 1 / 2))
      ((3 : ℝ) ^ ((1 / 2 : ℝ) - 1 / 2) * Real.log 3 * 1) (1 / 2) :=
    HasDerivAt.comp (h := fun x : ℝ => x - 1 / 2) (1 / 2)
      (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 3) ((1 / 2 : ℝ) - 1 / 2)).hasDerivAt
      hsub
  have hT := (((h0.mul h1).mul h2).mul h3).div_const (2 * π)
  have heq : (fun x => Real.Gamma ((x + 0) / 3) * Real.Gamma ((x + 1) / 3) *
      Real.Gamma ((x + 2) / 3) * (3 : ℝ) ^ (x - 1 / 2) / (2 * π)) =ᶠ[𝓝 (1 / 2 : ℝ)] Real.Gamma := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
    rw [← triplication hx, triGamma, add_zero]
  have hG := hT.congr_of_eventuallyEq heq.symm
  have hu := (Gamma_hasDerivAt (s := 1 / 2) (by norm_num)).unique hG
  have e0 : ((1 : ℝ) / 2 + 0) / 3 = 1 / 6 := by norm_num
  have e1 : ((1 : ℝ) / 2 + 1) / 3 = 1 / 2 := by norm_num
  have e2 : ((1 : ℝ) / 2 + 2) / 3 = 5 / 6 := by norm_num
  have e3 : (3 : ℝ) ^ ((1 / 2 : ℝ) - 1 / 2) = 1 := by norm_num
  simp only [Pi.mul_apply, e0, e1, e2, e3] at hu
  have hs := Gamma_sixth_mul
  have hpi : (2 * π) ≠ 0 := by positivity
  rw [eq_div_iff hpi] at hu
  linear_combination 3 * hu + 3 * Real.Gamma (1 / 2) * Real.log 3 * hs

/-! ## The Beta-log integral -/

lemma log_abs_le_rpow {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    |Real.log x| ≤ 24 * x ^ (-(1 / 24 : ℝ)) := by
  have h := Real.abs_log_mul_self_rpow_lt x (1 / 24) h0 h1 (by norm_num)
  have hp : 0 < x ^ (1 / 24 : ℝ) := Real.rpow_pos_of_pos h0 _
  rw [abs_mul, abs_of_pos hp] at h
  rw [Real.rpow_neg h0.le, ← div_eq_mul_inv, le_div_iff₀ hp]
  linarith

theorem beta_log_deriv :
    IntervalIntegrable (fun x : ℝ => x ^ ((1 : ℝ) / 6 - 1) * (1 - x) ^ ((1 : ℝ) / 2 - 1) *
        (Real.log (1 - x) - Real.log x)) volume 0 1 ∧
    ∫ x in (0 : ℝ)..1, x ^ ((1 : ℝ) / 6 - 1) * (1 - x) ^ ((1 : ℝ) / 2 - 1) *
        (Real.log (1 - x) - Real.log x) =
      (Real.Gamma (1 / 6) * deriv Real.Gamma (1 / 2) - deriv Real.Gamma (1 / 6) * Real.Gamma (1 / 2))
        / Real.Gamma (2 / 3) := by
  set F : ℝ → ℝ → ℝ := fun e x => x ^ (((1 : ℝ) / 6 - e) - 1) * (1 - x) ^ (((1 : ℝ) / 2 + e) - 1)
    with hF
  set G : ℝ → ℝ → ℝ := fun e x => F e x * (Real.log (1 - x) - Real.log x) with hG
  set bound : ℝ → ℝ := fun x => 24 * (x ^ ((1 : ℝ) / 12 - 1) * (1 - x) ^ ((11 : ℝ) / 24 - 1) +
    x ^ ((1 : ℝ) / 8 - 1) * (1 - x) ^ ((5 : ℝ) / 12 - 1)) with hb
  have hball : Metric.ball (0 : ℝ) (1 / 24) ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 (by norm_num)
  have hmeas : ∀ e, AEStronglyMeasurable (F e) (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    intro e
    refine Measurable.aestronglyMeasurable ?_
    exact (measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)
  have hint0 : IntervalIntegrable (F 0) volume 0 1 := by
    have := beta_intervalIntegrable (p := 1 / 6) (q := 1 / 2) (by norm_num) (by norm_num)
    simpa [hF] using this
  have hmeasG : AEStronglyMeasurable (G 0) (volume.restrict (Set.uIoc (0 : ℝ) 1)) := by
    refine Measurable.aestronglyMeasurable ?_
    exact ((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).mul
      ((Real.measurable_log.comp (measurable_const.sub measurable_id)).sub Real.measurable_log)
  have hbint : IntervalIntegrable bound volume 0 1 := by
    have i1 := beta_intervalIntegrable (p := 1 / 12) (q := 11 / 24) (by norm_num) (by norm_num)
    have i2 := beta_intervalIntegrable (p := 1 / 8) (q := 5 / 12) (by norm_num) (by norm_num)
    exact (i1.add i2).const_mul 24
  have hne : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ (1 : ℝ) := by
    simp [ae_iff, measure_singleton]
  have hbound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ e ∈ Metric.ball (0 : ℝ) (1 / 24),
      ‖G e t‖ ≤ bound t := by
    filter_upwards [hne] with t ht1 ht e he
    rw [Set.uIoc_of_le zero_le_one] at ht
    obtain ⟨t0, t1⟩ := ht
    have t1' : t < 1 := lt_of_le_of_ne t1 ht1
    have u0 : 0 < 1 - t := by linarith
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at he
    have A1 : t ^ (((1 : ℝ) / 6 - e) - 1) ≤ t ^ (-(7 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge t0 t1 (by linarith)
    have A2 : (1 - t) ^ (((1 : ℝ) / 2 + e) - 1) ≤ (1 - t) ^ (-(13 / 24 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge u0 (by linarith) (by linarith)
    have L1 := log_abs_le_rpow t0 t1
    have L2 := log_abs_le_rpow u0 (by linarith)
    have p1 : 0 < t ^ (((1 : ℝ) / 6 - e) - 1) := Real.rpow_pos_of_pos t0 _
    have p2 : 0 < (1 - t) ^ (((1 : ℝ) / 2 + e) - 1) := Real.rpow_pos_of_pos u0 _
    have q1 : 0 < t ^ (-(7 / 8 : ℝ)) := Real.rpow_pos_of_pos t0 _
    have q2 : 0 < (1 - t) ^ (-(13 / 24 : ℝ)) := Real.rpow_pos_of_pos u0 _
    have r1 : 0 < t ^ (-(1 / 24 : ℝ)) := Real.rpow_pos_of_pos t0 _
    have r2 : 0 < (1 - t) ^ (-(1 / 24 : ℝ)) := Real.rpow_pos_of_pos u0 _
    have c1 : t ^ ((1 : ℝ) / 12 - 1) = t ^ (-(7 / 8 : ℝ)) * t ^ (-(1 / 24 : ℝ)) := by
      rw [← Real.rpow_add t0]; norm_num
    have c2 : (1 - t) ^ ((11 : ℝ) / 24 - 1) = (1 - t) ^ (-(13 / 24 : ℝ)) := by norm_num
    have c3 : t ^ ((1 : ℝ) / 8 - 1) = t ^ (-(7 / 8 : ℝ)) := by norm_num
    have c4 : (1 - t) ^ ((5 : ℝ) / 12 - 1) =
        (1 - t) ^ (-(13 / 24 : ℝ)) * (1 - t) ^ (-(1 / 24 : ℝ)) := by
      rw [← Real.rpow_add u0]; norm_num
    simp only [hG, hF, hb, c1, c2, c3, c4, Real.norm_eq_abs]
    rw [abs_mul, abs_mul, abs_of_pos p1, abs_of_pos p2]
    have hlog : |Real.log (1 - t) - Real.log t| ≤ |Real.log t| + |Real.log (1 - t)| := by
      rw [add_comm]; exact abs_sub _ _
    calc t ^ (((1 : ℝ) / 6 - e) - 1) * (1 - t) ^ (((1 : ℝ) / 2 + e) - 1) *
          |Real.log (1 - t) - Real.log t|
        ≤ t ^ (-(7 / 8 : ℝ)) * (1 - t) ^ (-(13 / 24 : ℝ)) * (|Real.log t| + |Real.log (1 - t)|) := by
          gcongr
      _ ≤ t ^ (-(7 / 8 : ℝ)) * (1 - t) ^ (-(13 / 24 : ℝ)) *
          (24 * t ^ (-(1 / 24 : ℝ)) + 24 * (1 - t) ^ (-(1 / 24 : ℝ))) := by gcongr
      _ = _ := by ring
  have hdiff : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ e ∈ Metric.ball (0 : ℝ) (1 / 24),
      HasDerivAt (fun e => F e t) (G e t) e := by
    filter_upwards [hne] with t ht1 ht e _
    rw [Set.uIoc_of_le zero_le_one] at ht
    obtain ⟨t0, t1⟩ := ht
    have t1' : t < 1 := lt_of_le_of_ne t1 ht1
    have u0 : 0 < 1 - t := by linarith
    have d1 : HasDerivAt (fun e => t ^ (((1 : ℝ) / 6 - e) - 1))
        (t ^ (((1 : ℝ) / 6 - e) - 1) * Real.log t * (-1)) e :=
      HasDerivAt.comp (h := fun e : ℝ => ((1 : ℝ) / 6 - e) - 1) e
        (Real.hasStrictDerivAt_const_rpow t0 (((1 : ℝ) / 6 - e) - 1)).hasDerivAt
        (((hasDerivAt_id' e).const_sub (1 / 6)).sub_const 1)
    have d2 : HasDerivAt (fun e => (1 - t) ^ (((1 : ℝ) / 2 + e) - 1))
        ((1 - t) ^ (((1 : ℝ) / 2 + e) - 1) * Real.log (1 - t) * 1) e :=
      HasDerivAt.comp (h := fun e : ℝ => ((1 : ℝ) / 2 + e) - 1) e
        (Real.hasStrictDerivAt_const_rpow u0 (((1 : ℝ) / 2 + e) - 1)).hasDerivAt
        (((hasDerivAt_id' e).const_add (1 / 2)).sub_const 1)
    refine (d1.mul d2).congr_deriv ?_
    (try simp only [hG, hF])
    ring
  obtain ⟨hint, hder⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) hball (Filter.Eventually.of_forall hmeas) hint0 hmeasG
    hbound hbint hdiff
  have hval : (fun e => ∫ x in (0 : ℝ)..1, F e x) =ᶠ[𝓝 (0 : ℝ)]
      fun e => Real.Gamma (1 / 6 - e) * Real.Gamma (1 / 2 + e) / Real.Gamma (2 / 3) := by
    filter_upwards [hball] with e he
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at he
    have := beta_real (p := 1 / 6 - e) (q := 1 / 2 + e) (by linarith) (by linarith)
    rw [show (1 : ℝ) / 6 - e + (1 / 2 + e) = 2 / 3 by ring] at this
    simpa [hF] using this
  have g1 : HasDerivAt (fun e => Real.Gamma (1 / 6 - e)) (deriv Real.Gamma (1 / 6) * (-1)) 0 := by
    have h := Gamma_hasDerivAt (s := 1 / 6) (by norm_num)
    have h' : HasDerivAt Real.Gamma (deriv Real.Gamma (1 / 6)) ((fun e : ℝ => 1 / 6 - e) 0) := by
      simpa using h
    exact HasDerivAt.comp (h := fun e : ℝ => 1 / 6 - e) (0 : ℝ) h'
      ((hasDerivAt_id' (0 : ℝ)).const_sub (1 / 6))
  have g2 : HasDerivAt (fun e => Real.Gamma (1 / 2 + e)) (deriv Real.Gamma (1 / 2) * 1) 0 := by
    have h := Gamma_hasDerivAt (s := 1 / 2) (by norm_num)
    have h' : HasDerivAt Real.Gamma (deriv Real.Gamma (1 / 2)) ((fun e : ℝ => 1 / 2 + e) 0) := by
      simpa using h
    exact HasDerivAt.comp (h := fun e : ℝ => 1 / 2 + e) (0 : ℝ) h'
      ((hasDerivAt_id' (0 : ℝ)).const_add (1 / 2))
  have hR := (g1.mul g2).div_const (Real.Gamma (2 / 3))
  have hu := (hder.congr_of_eventuallyEq hval.symm).unique hR
  have e0 : ∫ x in (0 : ℝ)..1, G 0 x = ∫ x in (0 : ℝ)..1, x ^ ((1 : ℝ) / 6 - 1) *
      (1 - x) ^ ((1 : ℝ) / 2 - 1) * (Real.log (1 - x) - Real.log x) := by
    simp [hG, hF]
  have e1 : (fun x => G 0 x) = fun x : ℝ => x ^ ((1 : ℝ) / 6 - 1) * (1 - x) ^ ((1 : ℝ) / 2 - 1) *
      (Real.log (1 - x) - Real.log x) := by
    funext x
    simp [hG, hF]
  refine ⟨?_, ?_⟩
  · have h2 : IntervalIntegrable (fun x => G 0 x) volume 0 1 := hint
    rw [e1] at h2
    exact h2
  · rw [← e0, hu]
    simp only [sub_zero, add_zero]
    ring


/-! ## The elliptic integrals: `t = 4√3 (y-1)/(y-1+√3)^2` -/

/-- The modulus `k_3^2 = (2 - √3)/4`. -/
noncomputable def w0 : ℝ := (2 - √3) / 4

lemma sqrt3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma sqrt3_pos : 0 < √3 := by positivity

lemma sqrt3_lt_two : √3 < 2 := by nlinarith [sqrt3_sq, sqrt3_pos]

lemma one_lt_sqrt3 : 1 < √3 := by nlinarith [sqrt3_sq, sqrt3_pos]

lemma w0_pos : 0 < w0 := by unfold w0; linarith [sqrt3_lt_two]

lemma w0_lt : w0 < 1 / 4 := by unfold w0; linarith [one_lt_sqrt3]

/-- `x^{-1/2} = 1/√x` for `x > 0`. -/
lemma rpow_neg_half {x : ℝ} (hx : 0 < x) : x ^ (-(1 / 2 : ℝ)) = (√x)⁻¹ := by
  rw [Real.rpow_neg hx.le, Real.sqrt_eq_rpow]

/-- The Euler integrand at `a = 1/2`. -/
noncomputable def fT (t : ℝ) : ℝ :=
  t ^ ((1 : ℝ) / 2 - 1) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - w0 * t) ^ (-(1 / 2 : ℝ))

/-- `(y^3-1)^{-1/2}`. -/
noncomputable def fY (y : ℝ) : ℝ := (y ^ 3 - 1) ^ (-(1 / 2 : ℝ))

lemma fT_eq {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    fT t = (√(t * (1 - t) * (1 - w0 * t)))⁻¹ := by
  have hw : 0 < 1 - w0 * t := by nlinarith [w0_pos, w0_lt]
  have h1' : 0 < 1 - t := by linarith
  unfold fT
  rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, rpow_neg_half h0, rpow_neg_half h1',
    rpow_neg_half hw, Real.sqrt_mul (by positivity), Real.sqrt_mul h0.le, mul_inv, mul_inv]

lemma fY_eq {y : ℝ} (hy : 1 < y) : fY y = (√(y ^ 3 - 1))⁻¹ := by
  have : 0 < y ^ 3 - 1 := by nlinarith [pow_lt_pow_left₀ hy zero_le_one (by norm_num : (3 : ℕ) ≠ 0)]
  unfold fY
  rw [rpow_neg_half this]

noncomputable def phi (y : ℝ) : ℝ := 4 * √3 * (y - 1) / (y - 1 + √3) ^ 2

noncomputable def dphi (y : ℝ) : ℝ := 4 * √3 * (√3 - (y - 1)) / (y - 1 + √3) ^ 3

lemma den_pos {y : ℝ} (hy : 1 < y) : 0 < y - 1 + √3 := by linarith [sqrt3_pos]

lemma phi_hasDerivAt {y : ℝ} (hy : 1 < y) : HasDerivAt phi (dphi y) y := by
  have hd := (den_pos hy).ne'
  have h1 : HasDerivAt (fun y => 4 * √3 * (y - 1)) (4 * √3 * 1) y :=
    ((hasDerivAt_id' y).sub_const 1).const_mul (4 * √3)
  have h2 : HasDerivAt (fun y => (y - 1 + √3) ^ 2) (↑2 * (y - 1 + √3) ^ (2 - 1) * 1) y :=
    (((hasDerivAt_id' y).sub_const 1).add_const √3).pow 2
  refine (h1.div h2 (pow_ne_zero 2 hd)).congr_deriv ?_
  unfold dphi
  field_simp
  ring

lemma one_sub_phi {y : ℝ} (hy : 1 < y) :
    1 - phi y = (√3 - (y - 1)) ^ 2 / (y - 1 + √3) ^ 2 := by
  have hd := (den_pos hy).ne'
  unfold phi
  field_simp
  ring

lemma one_sub_w0_phi {y : ℝ} (hy : 1 < y) :
    1 - w0 * phi y = (y ^ 2 + y + 1) / (y - 1 + √3) ^ 2 := by
  have hd := (den_pos hy).ne'
  have key : 1 - w0 * phi y - (y ^ 2 + y + 1) / (y - 1 + √3) ^ 2 =
      (√3 ^ 2 - 3) * (y / (y - 1 + √3) ^ 2) := by
    unfold w0 phi
    field_simp
    ring
  rw [sqrt3_sq, sub_self, zero_mul] at key
  linarith

lemma phi_div {y : ℝ} (hy : 1 < y) :
    phi y / (1 - w0 * phi y) = 4 * √3 * (y - 1) / (y ^ 2 + y + 1) := by
  have hd := (den_pos hy).ne'
  have hq : 0 < y ^ 2 + y + 1 := by nlinarith
  rw [one_sub_w0_phi hy]
  unfold phi
  field_simp

lemma phi_mem {y : ℝ} (hy : y ∈ Set.Ioo 1 (1 + √3)) : phi y ∈ Set.Ioo 0 1 := by
  obtain ⟨h1, h2⟩ := hy
  have hd := den_pos h1
  constructor
  · unfold phi
    have : 0 < y - 1 := by linarith
    positivity
  · have := one_sub_phi h1
    have hpos : 0 < (√3 - (y - 1)) ^ 2 / (y - 1 + √3) ^ 2 := by
      have : 0 < √3 - (y - 1) := by linarith
      positivity
    linarith

lemma phi_injOn : Set.InjOn phi (Set.Ioo 1 (1 + √3)) := by
  intro y1 hy1 y2 hy2 h
  obtain ⟨a1, b1⟩ := hy1
  obtain ⟨a2, b2⟩ := hy2
  have d1 := (den_pos a1).ne'
  have d2 := (den_pos a2).ne'
  unfold phi at h
  rw [div_eq_div_iff (pow_ne_zero 2 d1) (pow_ne_zero 2 d2)] at h
  have hr := sqrt3_sq
  have hs := sqrt3_pos
  have key : (y1 - y2) * (4 * √3 * (3 - (y1 - 1) * (y2 - 1))) = 0 := by
    linear_combination h + (-(4 * √3 * (y1 - y2))) * hr
  rcases mul_eq_zero.mp key with h' | h'
  · linarith
  · exfalso
    have u1 : 0 < y1 - 1 := by linarith
    have u2 : 0 < y2 - 1 := by linarith
    have : (y1 - 1) * (y2 - 1) < √3 * √3 := mul_lt_mul'' (by linarith) (by linarith) u1.le u2.le
    have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have : 0 < 4 * √3 * (3 - (y1 - 1) * (y2 - 1)) := by
      have : 0 < 3 - (y1 - 1) * (y2 - 1) := by linarith
      positivity
    linarith

lemma phi_image : phi '' Set.Ioo 1 (1 + √3) = Set.Ioo 0 1 := by
  ext t
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact phi_mem hy
  · rintro ⟨t0, t1⟩
    set s := √(1 - t) with hs
    have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hs2 : s ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
    have hs1 : s < 1 := by nlinarith
    refine ⟨1 + √3 * (1 - s) / (1 + s), ⟨?_, ?_⟩, ?_⟩
    · have : 0 < √3 * (1 - s) / (1 + s) := by
        have : 0 < 1 - s := by linarith
        have := sqrt3_pos
        positivity
      linarith
    · have h3 := sqrt3_pos
      have : √3 * (1 - s) / (1 + s) < √3 := by
        rw [div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    · have h3 := sqrt3_pos
      have hr := sqrt3_sq
      unfold phi
      have hne : (1 + √3 * (1 - s) / (1 + s) - 1 + √3) ≠ 0 := by
        have : 0 ≤ √3 * (1 - s) / (1 + s) := by
          have : 0 ≤ 1 - s := by linarith
          positivity
        linarith
      rw [div_eq_iff (pow_ne_zero 2 hne)]
      field_simp
      linear_combination (4 * (1 + s) ^ 2 * (s ^ 2 - 1 + t) - 4 * s ^ 2 - 4 * t + 4) * hr +
        (-(4 * √3 ^ 2 * (1 + s) ^ 2) + 12 * s ^ 2 + 24 * s) * hs2


/-! ### Change of variables `t = phi y` on `(1, 1+√3)` -/

/-- `log(t/(1-w0 t))` in the `y` variable. -/
noncomputable def Lg (y : ℝ) : ℝ := Real.log (4 * √3 * (y - 1) / (y ^ 2 + y + 1))

lemma cov_phi (g : ℝ → ℝ) :
    ∫ t in Set.Ioo (0 : ℝ) 1, g t = ∫ y in Set.Ioo 1 (1 + √3), |dphi y| * g (phi y) := by
  rw [← phi_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun y hy => (phi_hasDerivAt hy.1).hasDerivWithinAt) phi_injOn g]
  simp only [smul_eq_mul]

lemma integrable_phi (g : ℝ → ℝ) :
    IntegrableOn g (Set.Ioo (0 : ℝ) 1) ↔
      IntegrableOn (fun y => |dphi y| * g (phi y)) (Set.Ioo 1 (1 + √3)) := by
  rw [← phi_image, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun y hy => (phi_hasDerivAt hy.1).hasDerivWithinAt) phi_injOn g]
  simp only [smul_eq_mul]

lemma cube_sub_one_pos {y : ℝ} (hy : 1 < y) : 0 < y ^ 3 - 1 := by
  nlinarith [pow_lt_pow_left₀ hy zero_le_one (by norm_num : (3 : ℕ) ≠ 0)]

lemma dphi_fT {y : ℝ} (hy : y ∈ Set.Ioo 1 (1 + √3)) :
    |dphi y| * fT (phi y) = 2 * √(√3) * fY y := by
  have hy' := hy
  obtain ⟨h1, h2⟩ := hy
  have hD := den_pos h1
  have hru : 0 < √3 - (y - 1) := by linarith
  have hpm := phi_mem hy'
  have hY := cube_sub_one_pos h1
  rw [fT_eq hpm.1 hpm.2, fY_eq h1, one_sub_phi h1, one_sub_w0_phi h1]
  have hdphi : 0 < dphi y := by unfold dphi; positivity
  rw [abs_of_pos hdphi]
  have hP : phi y * ((√3 - (y - 1)) ^ 2 / (y - 1 + √3) ^ 2) * ((y ^ 2 + y + 1) / (y - 1 + √3) ^ 2) =
      (2 * √(√3) * √(y ^ 3 - 1) * (√3 - (y - 1)) / (y - 1 + √3) ^ 3) ^ 2 := by
    have hq : √(√3) ^ 2 = √3 := Real.sq_sqrt sqrt3_pos.le
    have hs : √(y ^ 3 - 1) ^ 2 = y ^ 3 - 1 := Real.sq_sqrt hY.le
    rw [div_pow, mul_pow, mul_pow, mul_pow, hq, hs]
    unfold phi
    field_simp
    ring
  have hq0 : 0 < √(√3) := Real.sqrt_pos.mpr sqrt3_pos
  have hs0 : 0 < √(y ^ 3 - 1) := Real.sqrt_pos.mpr hY
  rw [hP, Real.sqrt_sq (by positivity)]
  unfold dphi
  have hqq : √(√3) * √(√3) = √3 := Real.mul_self_sqrt sqrt3_pos.le
  set q := √(√3) with hqdef
  clear_value q
  field_simp
  rw [← hqq]
  ring

lemma dphi_fT_log {y : ℝ} (hy : y ∈ Set.Ioo 1 (1 + √3)) :
    |dphi y| * (fT (phi y) * (Real.log (phi y) - Real.log (1 - w0 * phi y))) =
      2 * √(√3) * (fY y * Lg y) := by
  have hpm := phi_mem hy
  have hw : 0 < 1 - w0 * phi y := by nlinarith [w0_pos, w0_lt, hpm.1, hpm.2]
  rw [← Real.log_div hpm.1.ne' hw.ne', phi_div hy.1, ← mul_assoc, dphi_fT hy]
  unfold Lg
  ring

/-! ### The involution `y ↦ (y+2)/(y-1)` -/

noncomputable def iota (y : ℝ) : ℝ := (y + 2) / (y - 1)

noncomputable def diota (y : ℝ) : ℝ := -3 / (y - 1) ^ 2

lemma iota_hasDerivAt {y : ℝ} (hy : 1 < y) : HasDerivAt iota (diota y) y := by
  have hd : y - 1 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun y : ℝ => y + 2) 1 y := (hasDerivAt_id' y).add_const 2
  have h2 : HasDerivAt (fun y : ℝ => y - 1) 1 y := (hasDerivAt_id' y).sub_const 1
  refine (h1.div h2 hd).congr_deriv ?_
  unfold diota
  field_simp
  ring

lemma iota_sub_one {y : ℝ} (hy : 1 < y) : iota y - 1 = 3 / (y - 1) := by
  have hd : y - 1 ≠ 0 := by linarith
  unfold iota
  field_simp
  ring

lemma iota_injOn : Set.InjOn iota (Set.Ioo 1 (1 + √3)) := by
  intro y1 hy1 y2 hy2 h
  have e1 := iota_sub_one hy1.1
  have e2 := iota_sub_one hy2.1
  have d1 : y1 - 1 ≠ 0 := by linarith [hy1.1]
  have d2 : y2 - 1 ≠ 0 := by linarith [hy2.1]
  have : 3 / (y1 - 1) = 3 / (y2 - 1) := by rw [← e1, ← e2, h]
  rw [div_eq_div_iff d1 d2] at this
  linarith

lemma iota_image : iota '' Set.Ioo 1 (1 + √3) = Set.Ioi (1 + √3) := by
  have h3 := sqrt3_pos
  have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  ext z
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    have e := iota_sub_one h1
    have hu : 0 < y - 1 := by linarith
    have : √3 < 3 / (y - 1) := by
      rw [lt_div_iff₀ hu]
      nlinarith
    show 1 + √3 < iota y
    linarith
  · intro hz
    have hz' : 1 + √3 < z := hz
    have hu : 0 < z - 1 := by linarith
    refine ⟨1 + 3 / (z - 1), ⟨?_, ?_⟩, ?_⟩
    · have : 0 < 3 / (z - 1) := by positivity
      linarith
    · have : 3 / (z - 1) < √3 := by
        rw [div_lt_iff₀ hu]
        nlinarith
      linarith
    · unfold iota
      field_simp
      ring

lemma cov_iota (g : ℝ → ℝ) :
    ∫ y in Set.Ioi (1 + √3), g y = ∫ y in Set.Ioo 1 (1 + √3), |diota y| * g (iota y) := by
  rw [← iota_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun y hy => (iota_hasDerivAt hy.1).hasDerivWithinAt) iota_injOn g]
  simp only [smul_eq_mul]

lemma integrable_iota (g : ℝ → ℝ) :
    IntegrableOn g (Set.Ioi (1 + √3)) ↔
      IntegrableOn (fun y => |diota y| * g (iota y)) (Set.Ioo 1 (1 + √3)) := by
  rw [← iota_image, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun y hy => (iota_hasDerivAt hy.1).hasDerivWithinAt) iota_injOn g]
  simp only [smul_eq_mul]

lemma diota_fY {y : ℝ} (hy : 1 < y) : |diota y| * fY (iota y) = fY y := by
  have hu : 0 < y - 1 := by linarith
  have hY := cube_sub_one_pos hy
  have hi : 1 < iota y := by
    have := iota_sub_one hy
    have : 0 < 3 / (y - 1) := by positivity
    linarith
  rw [fY_eq hi, fY_eq hy]
  have hs0 : 0 < √(y ^ 3 - 1) := Real.sqrt_pos.mpr hY
  have e : iota y ^ 3 - 1 = (3 * √(y ^ 3 - 1) / (y - 1) ^ 2) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hY.le]
    unfold iota
    field_simp
    ring
  rw [e, Real.sqrt_sq (by positivity)]
  unfold diota
  rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by positivity)]
  field_simp

lemma iota_sq {y : ℝ} (hy : 1 < y) :
    iota y ^ 2 + iota y + 1 = 3 * (y ^ 2 + y + 1) / (y - 1) ^ 2 := by
  have hu : y - 1 ≠ 0 := by linarith
  unfold iota
  field_simp
  ring

lemma Lg_iota {y : ℝ} (hy : 1 < y) : Lg (iota y) = Lg y := by
  have hu : y - 1 ≠ 0 := by linarith
  have hq : y ^ 2 + y + 1 ≠ 0 := by nlinarith
  unfold Lg
  congr 1
  rw [iota_sub_one hy, iota_sq hy]
  field_simp

lemma log_iota_sub_one {y : ℝ} (hy : 1 < y) :
    Real.log (iota y - 1) = Real.log 3 - Real.log (y - 1) := by
  have hu : 0 < y - 1 := by linarith
  rw [iota_sub_one hy, Real.log_div (by norm_num) hu.ne']


/-! ### The substitution `s = y^{-3}` on `(1, ∞)` -/

noncomputable def sig (y : ℝ) : ℝ := (y ^ 3)⁻¹

noncomputable def dsig (y : ℝ) : ℝ := -3 * (y ^ 4)⁻¹

/-- The Beta integrand `s^{1/6-1}(1-s)^{1/2-1}`. -/
noncomputable def gB (s : ℝ) : ℝ := s ^ ((1 : ℝ) / 6 - 1) * (1 - s) ^ ((1 : ℝ) / 2 - 1)

lemma sig_hasDerivAt {y : ℝ} (hy : 0 < y) : HasDerivAt sig (dsig y) y := by
  have h := ((hasDerivAt_id' y).pow 3).inv (pow_ne_zero 3 hy.ne')
  refine h.congr_deriv ?_
  unfold dsig
  simp only [Pi.pow_apply]
  field_simp
  ring

lemma sig_injOn : Set.InjOn sig (Set.Ioi 1) := by
  intro y1 hy1 y2 hy2 h
  have a1 : (0 : ℝ) ≤ y1 := by linarith [show (1 : ℝ) < y1 from hy1]
  have a2 : (0 : ℝ) ≤ y2 := by linarith [show (1 : ℝ) < y2 from hy2]
  unfold sig at h
  have := inv_injective h
  exact (pow_left_inj₀ a1 a2 (by norm_num)).mp this

lemma sig_image : sig '' Set.Ioi 1 = Set.Ioo 0 1 := by
  ext s
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : (1 : ℝ) < y := hy
    have h3 : 1 < y ^ 3 := one_lt_pow₀ hy' (by norm_num)
    exact ⟨by unfold sig; positivity, by unfold sig; exact inv_lt_one_of_one_lt₀ h3⟩
  · rintro ⟨s0, s1⟩
    refine ⟨s ^ (-(1 / 3 : ℝ)), ?_, ?_⟩
    · exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg s0 s1 (by norm_num)
    · unfold sig
      rw [← Real.rpow_natCast, ← Real.rpow_mul s0.le]
      norm_num
      rw [Real.rpow_neg_one, inv_inv]

lemma cov_sig (g : ℝ → ℝ) :
    ∫ s in Set.Ioo (0 : ℝ) 1, g s = ∫ y in Set.Ioi 1, |dsig y| * g (sig y) := by
  rw [← sig_image, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun y hy => (sig_hasDerivAt (lt_trans zero_lt_one hy)).hasDerivWithinAt) sig_injOn g]
  simp only [smul_eq_mul]

lemma integrable_sig (g : ℝ → ℝ) :
    IntegrableOn g (Set.Ioo (0 : ℝ) 1) ↔
      IntegrableOn (fun y => |dsig y| * g (sig y)) (Set.Ioi 1) := by
  rw [← sig_image, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun y hy => (sig_hasDerivAt (lt_trans zero_lt_one hy)).hasDerivWithinAt) sig_injOn g]
  simp only [smul_eq_mul]

lemma dsig_gB {y : ℝ} (hy : 1 < y) : |dsig y| * gB (sig y) = 3 * fY y := by
  have y0 : 0 < y := by linarith
  have hZ : 0 < y ^ 3 := by positivity
  have hY := cube_sub_one_pos hy
  unfold gB sig fY dsig
  have e1 : 1 - (y ^ 3)⁻¹ = (y ^ 3 - 1) / y ^ 3 := by field_simp
  rw [e1, Real.inv_rpow hZ.le, Real.div_rpow hY.le hZ.le]
  have e2 : (y ^ 3) ^ ((1 : ℝ) / 6 - 1) = y ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul y0.le]; norm_num
  have e3 : (y ^ 3) ^ ((1 : ℝ) / 2 - 1) = y ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul y0.le]; norm_num
  have e4 : (y ^ 3 - 1) ^ ((1 : ℝ) / 2 - 1) = (y ^ 3 - 1) ^ (-(1 / 2 : ℝ)) := by norm_num
  rw [e2, e3, e4]
  have e5 : y ^ (-(5 / 2 : ℝ)) * y ^ (-(3 / 2 : ℝ)) = (y ^ 4)⁻¹ := by
    rw [← Real.rpow_add y0]; norm_num
  have p1 : 0 < y ^ (-(5 / 2 : ℝ)) := Real.rpow_pos_of_pos y0 _
  have p2 : 0 < y ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos y0 _
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by positivity)]
  have hy4 : (0 : ℝ) < y ^ 4 := by positivity
  field_simp
  rw [mul_assoc, e5, mul_inv_cancel₀ hy4.ne']

lemma sig_log {y : ℝ} (hy : 1 < y) :
    Real.log (1 - sig y) - Real.log (sig y) = Real.log (y ^ 3 - 1) := by
  have y0 : 0 < y := by linarith
  have hZ : 0 < y ^ 3 := by positivity
  have hY := cube_sub_one_pos hy
  unfold sig
  have e1 : 1 - (y ^ 3)⁻¹ = (y ^ 3 - 1) / y ^ 3 := by field_simp
  rw [e1, Real.log_div hY.ne' hZ.ne', Real.log_inv]
  ring


/-! ## Euler's integral for `2F1(a, a; a+1/2; w0)` and its derivative at `a = 1/2` -/

lemma Gamma_add_nat {s : ℝ} (hs : ∀ k : ℕ, s ≠ -k) (j : ℕ) :
    Real.Gamma (s + j) = P s j * Real.Gamma s := by
  induction j with
  | zero => simp [P_zero]
  | succ j ih =>
    have h : s + j ≠ 0 := fun h => hs j (by linarith)
    rw [show s + ((j + 1 : ℕ) : ℝ) = (s + j) + 1 by push_cast; ring, Real.Gamma_add_one h, ih,
      P_succ]
    ring

lemma binom_hasSum {a x : ℝ} (hx : |x| < 1) :
    HasSum (fun n => ((n.factorial : ℝ))⁻¹ * P a n * x ^ n) ((1 - x) ^ (-a)) := by
  have hps := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -a)
  have hmem : (-x) ∈ Metric.eball (0 : ℝ) 1 := by
    show edist (-x) 0 < 1
    rw [edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hx
  have h := hps.hasSum hmem
  have hb : binomialSeries ℝ (-a) = (ordinaryHypergeometricSeries ℝ (-(-a)) (1 : ℝ) 1).compContinuousLinearMap
      (-(ContinuousLinearMap.id ℝ ℝ)) :=
    binomialSeries_eq_ordinaryHypergeometricSeries (fun k => by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      intro h; linarith)
  rw [hb] at h
  simp only [neg_neg, zero_add] at h
  have key : ∀ n : ℕ, ((ordinaryHypergeometricSeries ℝ a (1 : ℝ) 1).compContinuousLinearMap
      (-(ContinuousLinearMap.id ℝ ℝ)) n) (fun _ => -x) = ((n.factorial : ℝ))⁻¹ * P a n * x ^ n := by
    intro n
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply]
    have e : ((-(ContinuousLinearMap.id ℝ ℝ)) ∘ fun _ : Fin n => -x) = fun _ => x := by
      funext i; simp
    rw [e, ordinaryHypergeometricSeries_apply_eq, smul_eq_mul]
    have hp1 : (ascPochhammer ℝ n).eval (1 : ℝ) = n.factorial := P_one n
    rw [hp1]
    have hf : (n.factorial : ℝ) ≠ 0 := by positivity
    simp only [P]
    field_simp
  simp only [key] at h
  rw [sub_eq_add_neg]
  exact h

/-- The Euler integrand. -/
noncomputable def eI (a t : ℝ) : ℝ := t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - w0 * t) ^ (-a)

/-- Euler's integral. -/
noncomputable def Eint (a : ℝ) : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, eI a t

/-- The Gamma prefactor. -/
noncomputable def Cf (a : ℝ) : ℝ := Real.Gamma (a + 1 / 2) / (Real.Gamma a * √π)

lemma beta_setIntegral {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∫ x in Set.Ioo (0 : ℝ) 1, x ^ (p - 1) * (1 - x) ^ (q - 1) =
      Real.Gamma p * Real.Gamma q / Real.Gamma (p + q) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact beta_real hp hq

lemma beta_integrableOn {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun x : ℝ => x ^ (p - 1) * (1 - x) ^ (q - 1)) (Set.Ioo (0 : ℝ) 1) := by
  have := beta_intervalIntegrable hp hq
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at this
  exact this

lemma eI_nonneg {a t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ eI a t := by
  obtain ⟨h0, h1⟩ := ht
  have hw : 0 < 1 - w0 * t := by nlinarith [w0_pos, w0_lt]
  have h1' : 0 < 1 - t := by linarith
  unfold eI
  positivity

theorem euler {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ordinaryHypergeometric a a (a + 1 / 2) w0 = Cf a * Eint a := by
  have hc : ∀ k : ℕ, a + 1 / 2 ≠ -k := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    intro h; linarith
  rw [hyp_eq]
  set f : ℕ → ℝ → ℝ := fun m t => ((m.factorial : ℝ))⁻¹ * P a m * w0 ^ m *
    (t ^ ((a + m) - 1) * (1 - t) ^ ((1 : ℝ) / 2 - 1)) with hf
  have hfint : ∀ m, ∫ t in Set.Ioo (0 : ℝ) 1, f m t =
      ((m.factorial : ℝ))⁻¹ * P a m * w0 ^ m *
        (Real.Gamma (a + m) * Real.Gamma (1 / 2) / Real.Gamma (a + m + 1 / 2)) := by
    intro m
    simp only [hf]
    rw [integral_const_mul, beta_setIntegral (by positivity) (by norm_num)]
  have hterm : ∀ m, T a a (a + 1 / 2) m * w0 ^ m = Cf a * ∫ t in Set.Ioo (0 : ℝ) 1, f m t := by
    intro m
    rw [hfint m]
    have hG1 : Real.Gamma (a + m) = P a m * Real.Gamma a := Gamma_add_nat (fun k => by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      intro h; linarith) m
    have hG2 : Real.Gamma (a + m + 1 / 2) = P (a + 1 / 2) m * Real.Gamma (a + 1 / 2) := by
      rw [show a + (m : ℝ) + 1 / 2 = (a + 1 / 2) + m by ring]
      exact Gamma_add_nat hc m
    have ga := Real.Gamma_pos_of_pos ha
    have gb := Real.Gamma_pos_of_pos (show (0 : ℝ) < a + 1 / 2 by linarith)
    have p1 := P_pos ha m
    have p2 := P_pos (s := a + 1 / 2) (by linarith) m
    have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    rw [hG1, hG2, Real.Gamma_one_half_eq]
    simp only [T, Cf]
    have hfac : (0 : ℝ) < (m.factorial : ℝ) := by positivity
    field_simp
  have hmeas : ∀ m, Integrable (f m) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro m
    exact (beta_integrableOn (p := a + m) (q := 1 / 2) (by positivity) (by norm_num)).const_mul _
  have hnorm : ∀ m, ∫ t in Set.Ioo (0 : ℝ) 1, ‖f m t‖ = ∫ t in Set.Ioo (0 : ℝ) 1, f m t := by
    intro m
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    obtain ⟨h0, h1⟩ := ht
    have h1' : 0 < 1 - t := by linarith
    have p1 := P_pos ha m
    simp only [hf, Real.norm_eq_abs]
    rw [abs_of_nonneg]
    have := w0_pos
    positivity
  have hCf : 0 < Cf a := by
    have ga := Real.Gamma_pos_of_pos ha
    have gb := Real.Gamma_pos_of_pos (show (0 : ℝ) < a + 1 / 2 by linarith)
    have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    unfold Cf; positivity
  have hsumT : Summable fun m => T a a (a + 1 / 2) m * w0 ^ m := by
    have := summable_T (a := a) (b := a) (c := a + 1 / 2) (x := w0) hc
      (by rw [abs_of_pos w0_pos]; linarith [w0_lt])
    exact this.of_abs
  have hsum : Summable fun m => ∫ t in Set.Ioo (0 : ℝ) 1, ‖f m t‖ := by
    simp_rw [hnorm]
    have : (fun m => ∫ t in Set.Ioo (0 : ℝ) 1, f m t) = fun m => (Cf a)⁻¹ * (T a a (a + 1 / 2) m * w0 ^ m) := by
      funext m; rw [hterm m]; field_simp
    rw [this]
    exact hsumT.mul_left _
  have hswap := integral_tsum_of_summable_integral_norm hmeas hsum
  have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∑' m, f m t = eI a t := by
    intro t ht
    obtain ⟨h0, h1⟩ := ht
    have hx : |w0 * t| < 1 := by
      rw [abs_of_pos (by have := w0_pos; positivity)]; nlinarith [w0_pos, w0_lt]
    have hb := (binom_hasSum (a := a) hx).tsum_eq
    have e : ∀ m : ℕ, f m t = (t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) *
        (((m.factorial : ℝ))⁻¹ * P a m * (w0 * t) ^ m) := by
      intro m
      simp only [hf]
      rw [show (a + m) - 1 = (a - 1) + (m : ℝ) by ring, Real.rpow_add h0, Real.rpow_natCast,
        show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num, mul_pow]
      ring
    simp_rw [e]
    rw [tsum_mul_left, hb]
    rfl
  calc ∑' n, T a a (a + 1 / 2) n * w0 ^ n = ∑' n, Cf a * ∫ t in Set.Ioo (0 : ℝ) 1, f n t := by
        congr 1; funext n; exact hterm n
    _ = Cf a * ∑' n, ∫ t in Set.Ioo (0 : ℝ) 1, f n t := tsum_mul_left
    _ = Cf a * ∫ t in Set.Ioo (0 : ℝ) 1, ∑' n, f n t := by rw [hswap]
    _ = Cf a * Eint a := by
        unfold Eint
        congr 1
        exact setIntegral_congr_fun measurableSet_Ioo hpt

lemma eI_half (t : ℝ) : eI (1 / 2) t = fT t := by
  unfold eI fT
  rfl

theorem Eint_hasDerivAt :
    IntegrableOn (fun t => fT t * (Real.log t - Real.log (1 - w0 * t))) (Set.Ioo (0 : ℝ) 1) ∧
      HasDerivAt Eint (∫ t in Set.Ioo (0 : ℝ) 1, fT t * (Real.log t - Real.log (1 - w0 * t)))
        (1 / 2) := by
  set G : ℝ → ℝ → ℝ := fun a t => eI a t * (Real.log t - Real.log (1 - w0 * t)) with hG
  set bound : ℝ → ℝ := fun t => 48 * (t ^ ((43 : ℝ) / 120 - 1) * (1 - t) ^ ((1 : ℝ) / 2 - 1)) +
    2 * (t ^ ((2 : ℝ) / 5 - 1) * (1 - t) ^ ((1 : ℝ) / 2 - 1)) with hb
  have hball : Metric.ball (1 / 2 : ℝ) (1 / 10) ∈ 𝓝 (1 / 2 : ℝ) := Metric.ball_mem_nhds _ (by norm_num)
  have hmeasF : ∀ a, AEStronglyMeasurable (eI a) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro a
    refine Measurable.aestronglyMeasurable ?_
    exact ((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).mul
      ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const _)
  have hint0 : Integrable (eI (1 / 2)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hB := beta_integrableOn (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num)
    refine Integrable.mono' (hB.const_mul 2) (hmeasF _) ?_
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
    obtain ⟨h0, h1⟩ := ht
    have h1' : 0 < 1 - t := by linarith
    have hw0 : 0 < 1 - w0 * t := by nlinarith [w0_pos, w0_lt]
    have hw1 : 1 - w0 * t ≤ 1 := by nlinarith [w0_pos]
    have hw2 : 1 / 2 ≤ 1 - w0 * t := by nlinarith [w0_pos, w0_lt]
    have q1 : (1 - w0 * t) ^ (-(1 / 2 : ℝ)) ≤ 2 := by
      calc (1 - w0 * t) ^ (-(1 / 2 : ℝ)) ≤ (1 - w0 * t) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge hw0 hw1 (by norm_num)
        _ = (1 - w0 * t)⁻¹ := Real.rpow_neg_one _
        _ ≤ 2 := by rw [inv_le_comm₀ hw0 (by norm_num)]; linarith
    have p1 : 0 < t ^ ((1 : ℝ) / 2 - 1) := Real.rpow_pos_of_pos h0 _
    have p2 : 0 < (1 - t) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos h1' _
    have p3 : 0 < (1 - w0 * t) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hw0 _
    rw [Real.norm_eq_abs, abs_of_nonneg (eI_nonneg ⟨h0, h1⟩)]
    unfold eI
    rw [show (1 : ℝ) / 2 - 1 = -(1 / 2) by norm_num] at p1 ⊢
    calc t ^ (-(1 / 2) : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - w0 * t) ^ (-(1 / 2 : ℝ))
        ≤ t ^ (-(1 / 2) : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ)) * 2 := by gcongr
      _ = 2 * (t ^ (-(1 / 2) : ℝ) * (1 - t) ^ (-(1 / 2 : ℝ))) := by ring
  have hmeasG : AEStronglyMeasurable (G (1 / 2)) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    refine Measurable.aestronglyMeasurable ?_
    exact (((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).mul
      ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const _)).mul
      (Real.measurable_log.sub (Real.measurable_log.comp
        (measurable_const.sub (measurable_const.mul measurable_id))))
  have hbint : Integrable bound (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have i1 := beta_integrableOn (p := 43 / 120) (q := 1 / 2) (by norm_num) (by norm_num)
    have i2 := beta_integrableOn (p := 2 / 5) (q := 1 / 2) (by norm_num) (by norm_num)
    exact (i1.const_mul 48).add (i2.const_mul 2)
  have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∀ a ∈ Metric.ball (1 / 2 : ℝ) (1 / 10), ‖G a t‖ ≤ bound t := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht a ha => ?_
    obtain ⟨h0, h1⟩ := ht
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha
    have h1' : 0 < 1 - t := by linarith
    have hw0 : 0 < 1 - w0 * t := by nlinarith [w0_pos, w0_lt]
    have hw1 : 1 - w0 * t ≤ 1 := by nlinarith [w0_pos]
    have hw2 : 1 / 2 ≤ 1 - w0 * t := by nlinarith [w0_pos, w0_lt]
    have A1 : t ^ (a - 1) ≤ t ^ ((2 : ℝ) / 5 - 1) :=
      Real.rpow_le_rpow_of_exponent_ge h0 h1.le (by linarith)
    have A3 : (1 - w0 * t) ^ (-a) ≤ 2 := by
      calc (1 - w0 * t) ^ (-a) ≤ (1 - w0 * t) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge hw0 hw1 (by linarith)
        _ = (1 - w0 * t)⁻¹ := Real.rpow_neg_one _
        _ ≤ 2 := by rw [inv_le_comm₀ hw0 (by norm_num)]; linarith
    have L1 := log_abs_le_rpow h0 h1.le
    have L2 : |Real.log (1 - w0 * t)| ≤ 1 := by
      rw [abs_le]
      constructor
      · have := Real.log_le_sub_one_of_pos (inv_pos.mpr hw0)
        rw [Real.log_inv] at this
        have : (1 - w0 * t)⁻¹ ≤ 2 := by rw [inv_le_comm₀ hw0 (by norm_num)]; linarith
        linarith
      · have := Real.log_le_sub_one_of_pos hw0
        linarith
    have p1 : 0 < t ^ (a - 1) := Real.rpow_pos_of_pos h0 _
    have p2 : 0 < (1 - t) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos h1' _
    have p3 : 0 < (1 - w0 * t) ^ (-a) := Real.rpow_pos_of_pos hw0 _
    have p4 : 0 < t ^ ((2 : ℝ) / 5 - 1) := Real.rpow_pos_of_pos h0 _
    have p5 : 0 < t ^ (-(1 / 24 : ℝ)) := Real.rpow_pos_of_pos h0 _
    have c1 : t ^ ((43 : ℝ) / 120 - 1) = t ^ ((2 : ℝ) / 5 - 1) * t ^ (-(1 / 24 : ℝ)) := by
      rw [← Real.rpow_add h0]; norm_num
    have c2 : (1 - t) ^ ((1 : ℝ) / 2 - 1) = (1 - t) ^ (-(1 / 2 : ℝ)) := by norm_num
    simp only [hG, hb, eI, c1, c2, Real.norm_eq_abs]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos p1, abs_of_pos p2, abs_of_pos p3]
    have hlog : |Real.log t - Real.log (1 - w0 * t)| ≤ |Real.log t| + |Real.log (1 - w0 * t)| :=
      abs_sub _ _
    calc t ^ (a - 1) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - w0 * t) ^ (-a) *
          |Real.log t - Real.log (1 - w0 * t)|
        ≤ t ^ ((2 : ℝ) / 5 - 1) * (1 - t) ^ (-(1 / 2 : ℝ)) * 2 *
          (24 * t ^ (-(1 / 24 : ℝ)) + 1) := by
          gcongr
          linarith
      _ = _ := by ring
  have hdiff : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      ∀ a ∈ Metric.ball (1 / 2 : ℝ) (1 / 10), HasDerivAt (fun a => eI a t) (G a t) a := by
    refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht a _ => ?_
    obtain ⟨h0, h1⟩ := ht
    have hw0 : 0 < 1 - w0 * t := by nlinarith [w0_pos, w0_lt]
    have d1 : HasDerivAt (fun a => t ^ (a - 1)) (t ^ (a - 1) * Real.log t * 1) a :=
      HasDerivAt.comp (h := fun a : ℝ => a - 1) a
        (Real.hasStrictDerivAt_const_rpow h0 (a - 1)).hasDerivAt ((hasDerivAt_id' a).sub_const 1)
    have d2 : HasDerivAt (fun a => (1 - w0 * t) ^ (-a))
        ((1 - w0 * t) ^ (-a) * Real.log (1 - w0 * t) * (-1)) a :=
      HasDerivAt.comp (h := fun a : ℝ => -a) a
        (Real.hasStrictDerivAt_const_rpow hw0 (-a)).hasDerivAt (hasDerivAt_id' a).neg
    refine ((d1.mul_const ((1 - t) ^ (-(1 / 2 : ℝ)))).mul d2).congr_deriv ?_
    (try simp only [hG, eI])
    ring
  obtain ⟨hI, hD⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball
    (Filter.Eventually.of_forall hmeasF) hint0 hmeasG hbound hbint hdiff
  have e1 : (fun t => G (1 / 2) t) = fun t => fT t * (Real.log t - Real.log (1 - w0 * t)) := by
    funext t; simp only [hG, eI_half]
  refine ⟨?_, ?_⟩
  · have : IntegrableOn (G (1 / 2)) (Set.Ioo (0 : ℝ) 1) := hI
    rw [show G (1 / 2) = fun t => G (1 / 2) t from rfl, e1] at this
    exact this
  · have hD' : HasDerivAt (fun a => ∫ t in Set.Ioo (0 : ℝ) 1, eI a t)
        (∫ t in Set.Ioo (0 : ℝ) 1, G (1 / 2) t) (1 / 2) := hD
    rw [e1] at hD'
    exact hD'

/-! ## The Gamma prefactor -/

theorem dup_deriv :
    deriv Real.Gamma (1 / 2) = √π * deriv Real.Gamma 1 - 2 * √π * Real.log 2 := by
  have hA := Gamma_hasDerivAt (s := 1 / 2) (by norm_num)
  have hB0 := Gamma_hasDerivAt (s := 1) (by norm_num)
  have hB : HasDerivAt (fun s => Real.Gamma (s + 1 / 2)) (deriv Real.Gamma 1 * 1) (1 / 2) := by
    have h' : HasDerivAt Real.Gamma (deriv Real.Gamma 1) ((fun s : ℝ => s + 1 / 2) (1 / 2)) := by
      show HasDerivAt Real.Gamma (deriv Real.Gamma 1) (1 / 2 + 1 / 2)
      rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num]; exact hB0
    exact HasDerivAt.comp (h := fun s : ℝ => s + 1 / 2) (1 / 2) h' ((hasDerivAt_id' _).add_const _)
  have hC : HasDerivAt (fun s => Real.Gamma (2 * s)) (deriv Real.Gamma 1 * 2) (1 / 2) := by
    have h' : HasDerivAt Real.Gamma (deriv Real.Gamma 1) ((fun s : ℝ => 2 * s) (1 / 2)) := by
      show HasDerivAt Real.Gamma (deriv Real.Gamma 1) (2 * (1 / 2))
      rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num]; exact hB0
    exact HasDerivAt.comp (h := fun s : ℝ => 2 * s) (1 / 2) h' (by
      simpa using (hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2)
  have hD : HasDerivAt (fun s : ℝ => (2 : ℝ) ^ (1 - 2 * s))
      ((2 : ℝ) ^ (1 - 2 * (1 / 2 : ℝ)) * Real.log 2 * (-2)) (1 / 2) := by
    have hlin : HasDerivAt (fun s : ℝ => 1 - 2 * s) (-2) (1 / 2) := by
      simpa using ((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2).const_sub 1
    exact HasDerivAt.comp (h := fun s : ℝ => 1 - 2 * s) (1 / 2)
      (Real.hasStrictDerivAt_const_rpow (by norm_num : (0 : ℝ) < 2) (1 - 2 * (1 / 2 : ℝ))).hasDerivAt hlin
  have hL : HasDerivAt (fun s => Real.Gamma s * Real.Gamma (s + 1 / 2))
      (deriv Real.Gamma (1 / 2) * Real.Gamma (1 / 2 + 1 / 2) +
        Real.Gamma (1 / 2) * (deriv Real.Gamma 1 * 1)) (1 / 2) := hA.mul hB
  have hR : HasDerivAt (fun s => Real.Gamma (2 * s) * (2 : ℝ) ^ (1 - 2 * s) * √π)
      ((deriv Real.Gamma 1 * 2 * (2 : ℝ) ^ (1 - 2 * (1 / 2 : ℝ)) +
        Real.Gamma (2 * (1 / 2)) * ((2 : ℝ) ^ (1 - 2 * (1 / 2 : ℝ)) * Real.log 2 * (-2))) * √π)
      (1 / 2) := (hC.mul hD).mul_const √π
  have heq : (fun s => Real.Gamma s * Real.Gamma (s + 1 / 2)) =
      fun s => Real.Gamma (2 * s) * (2 : ℝ) ^ (1 - 2 * s) * √π := by
    funext s; exact Real.Gamma_mul_Gamma_add_half s
  rw [heq] at hL
  have hu := hL.unique hR
  have e1 : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
  have e2 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  have e3 : (2 : ℝ) ^ (1 - 2 * (1 / 2 : ℝ)) = 1 := by norm_num
  rw [e1, e3, e2, Real.Gamma_one, Real.Gamma_one_half_eq] at hu
  linear_combination hu

theorem Cf_hasDerivAt : HasDerivAt Cf (2 * Real.log 2 / π) (1 / 2) := by
  have hA0 := Gamma_hasDerivAt (s := 1) (by norm_num)
  have hA : HasDerivAt (fun a => Real.Gamma (a + 1 / 2)) (deriv Real.Gamma 1 * 1) (1 / 2) := by
    have h' : HasDerivAt Real.Gamma (deriv Real.Gamma 1) ((fun s : ℝ => s + 1 / 2) (1 / 2)) := by
      show HasDerivAt Real.Gamma (deriv Real.Gamma 1) (1 / 2 + 1 / 2)
      rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num]; exact hA0
    exact HasDerivAt.comp (h := fun s : ℝ => s + 1 / 2) (1 / 2) h' ((hasDerivAt_id' _).add_const _)
  have hB := (Gamma_hasDerivAt (s := 1 / 2) (by norm_num)).mul_const √π
  have hpi : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  have hne : Real.Gamma (1 / 2) * √π ≠ 0 := by rw [Real.Gamma_one_half_eq]; positivity
  have h := hA.div hB hne
  refine h.congr_deriv ?_
  rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.Gamma_one, Real.Gamma_one_half_eq, dup_deriv]
  have hpi2 : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
  set r := √π with hr
  clear_value r
  rw [← hpi2]
  field_simp
  ring

lemma Cf_half : Cf (1 / 2) = 1 / π := by
  unfold Cf
  rw [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.Gamma_one, Real.Gamma_one_half_eq,
    Real.mul_self_sqrt Real.pi_pos.le]


/-! ### Assembly of the elliptic integrals -/

lemma fT_integrable : IntegrableOn fT (Set.Ioo (0 : ℝ) 1) := by
  have h := (beta_integrableOn (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num)).const_mul 2
  refine Integrable.mono' h ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    exact ((measurable_id.pow_const _).mul ((measurable_const.sub measurable_id).pow_const _)).mul
      ((measurable_const.sub (measurable_const.mul measurable_id)).pow_const _)
  · refine (ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_
    have h0 := ht.1
    have h1 := ht.2
    have h1' : 0 < 1 - t := by linarith
    have hw0 : 0 < 1 - w0 * t := by nlinarith [w0_pos, w0_lt]
    have hw1 : 1 - w0 * t ≤ 1 := by nlinarith [w0_pos]
    have hw2 : 1 / 2 ≤ 1 - w0 * t := by nlinarith [w0_pos, w0_lt]
    have q1 : (1 - w0 * t) ^ (-(1 / 2 : ℝ)) ≤ 2 := by
      calc (1 - w0 * t) ^ (-(1 / 2 : ℝ)) ≤ (1 - w0 * t) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge hw0 hw1 (by norm_num)
        _ = (1 - w0 * t)⁻¹ := Real.rpow_neg_one _
        _ ≤ 2 := by rw [inv_le_comm₀ hw0 (by norm_num)]; linarith
    have p1 : 0 < t ^ ((1 : ℝ) / 2 - 1) := Real.rpow_pos_of_pos h0 _
    have p2 : 0 < (1 - t) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos h1' _
    have p3 : 0 < (1 - w0 * t) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hw0 _
    have e : (1 - t) ^ ((1 : ℝ) / 2 - 1) = (1 - t) ^ (-(1 / 2 : ℝ)) := by norm_num
    unfold fT
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), e]
    calc t ^ ((1 : ℝ) / 2 - 1) * (1 - t) ^ (-(1 / 2 : ℝ)) * (1 - w0 * t) ^ (-(1 / 2 : ℝ))
        ≤ t ^ ((1 : ℝ) / 2 - 1) * (1 - t) ^ (-(1 / 2 : ℝ)) * 2 := by gcongr
      _ = 2 * (t ^ ((1 : ℝ) / 2 - 1) * (1 - t) ^ (-(1 / 2 : ℝ))) := by ring

lemma q4_pos : 0 < √(√3) := Real.sqrt_pos.mpr sqrt3_pos

lemma split_Ioi (g : ℝ → ℝ) (h1 : IntegrableOn g (Set.Ioo 1 (1 + √3)))
    (h2 : IntegrableOn g (Set.Ioi (1 + √3))) :
    ∫ y in Set.Ioi 1, g y = (∫ y in Set.Ioo 1 (1 + √3), g y) + ∫ y in Set.Ioi (1 + √3), g y := by
  have hle : (1 : ℝ) ≤ 1 + √3 := by linarith [sqrt3_pos]
  have hunion : Set.Ioi (1 : ℝ) = Set.Ioc 1 (1 + √3) ∪ Set.Ioi (1 + √3) :=
    (Set.Ioc_union_Ioi_eq_Ioi hle).symm
  have hdisj : Disjoint (Set.Ioc (1 : ℝ) (1 + √3)) (Set.Ioi (1 + √3)) :=
    Set.disjoint_left.mpr fun x hx hx' => by
      simp only [Set.mem_Ioc, Set.mem_Ioi] at hx hx'
      linarith [hx.2]
  have h1' : IntegrableOn g (Set.Ioc 1 (1 + √3)) := (integrableOn_Ioc_iff_integrableOn_Ioo).mpr h1
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi h1' h2, integral_Ioc_eq_integral_Ioo]
  try rfl

lemma integrableOn_Ioi_of_split (g : ℝ → ℝ) (h1 : IntegrableOn g (Set.Ioo 1 (1 + √3)))
    (h2 : IntegrableOn g (Set.Ioi (1 + √3))) : IntegrableOn g (Set.Ioi 1) := by
  have hle : (1 : ℝ) ≤ 1 + √3 := by linarith [sqrt3_pos]
  rw [← Set.Ioc_union_Ioi_eq_Ioi hle]
  exact ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr h1).union h2

lemma fY_int_Y1 : IntegrableOn fY (Set.Ioo 1 (1 + √3)) := by
  have h := (integrable_phi fT).mp fT_integrable
  have h2 : IntegrableOn (fun y => 2 * √(√3) * fY y) (Set.Ioo 1 (1 + √3)) :=
    IntegrableOn.congr_fun h (fun y hy => dphi_fT hy) measurableSet_Ioo
  have hq := q4_pos
  have h3 : IntegrableOn (fun y => (2 * √(√3))⁻¹ * (2 * √(√3) * fY y)) (Set.Ioo 1 (1 + √3)) :=
    h2.const_mul (2 * √(√3))⁻¹
  refine IntegrableOn.congr_fun h3 (fun y _ => ?_) measurableSet_Ioo
  field_simp

lemma fY_int_Y2 : IntegrableOn fY (Set.Ioi (1 + √3)) := by
  rw [integrable_iota]
  exact IntegrableOn.congr_fun fY_int_Y1 (fun y hy => (diota_fY hy.1).symm) measurableSet_Ioo

lemma fY_int : IntegrableOn fY (Set.Ioi 1) := integrableOn_Ioi_of_split _ fY_int_Y1 fY_int_Y2

theorem A_twice : ∫ y in Set.Ioi 1, fY y = 2 * ∫ y in Set.Ioo 1 (1 + √3), fY y := by
  have e1 : ∫ y in Set.Ioi 1, fY y =
      (∫ y in Set.Ioo 1 (1 + √3), fY y) + ∫ y in Set.Ioi (1 + √3), fY y :=
    split_Ioi _ fY_int_Y1 fY_int_Y2
  have e2 : ∫ y in Set.Ioi (1 + √3), fY y = ∫ y in Set.Ioo 1 (1 + √3), fY y := by
    rw [cov_iota fY]
    exact setIntegral_congr_fun measurableSet_Ioo (fun y hy => diota_fY hy.1)
  rw [e1, e2]
  ring

theorem I0_eq : ∫ t in Set.Ioo (0 : ℝ) 1, fT t = √(√3) * ∫ y in Set.Ioi 1, fY y := by
  have e1 : ∫ t in Set.Ioo (0 : ℝ) 1, fT t = ∫ y in Set.Ioo 1 (1 + √3), 2 * √(√3) * fY y := by
    rw [cov_phi]
    exact setIntegral_congr_fun measurableSet_Ioo (fun y hy => dphi_fT hy)
  have e2 : ∫ y in Set.Ioo 1 (1 + √3), 2 * √(√3) * fY y =
      2 * √(√3) * ∫ y in Set.Ioo 1 (1 + √3), fY y := integral_const_mul _ _
  rw [e1, e2, A_twice]
  ring

theorem A_eq : ∫ y in Set.Ioi 1, fY y =
    Real.Gamma (1 / 6) * Real.Gamma (1 / 2) / (3 * Real.Gamma (2 / 3)) := by
  have h : ∫ s in Set.Ioo (0 : ℝ) 1, gB s =
      Real.Gamma (1 / 6) * Real.Gamma (1 / 2) / Real.Gamma (2 / 3) := by
    have := beta_setIntegral (p := 1 / 6) (q := 1 / 2) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / 6 + 1 / 2 = 2 / 3 by norm_num] at this
    unfold gB
    exact this
  have h2 : ∫ s in Set.Ioo (0 : ℝ) 1, gB s = ∫ y in Set.Ioi 1, 3 * fY y := by
    rw [cov_sig]
    exact setIntegral_congr_fun measurableSet_Ioi (fun y hy => dsig_gB hy)
  have h3 : ∫ y in Set.Ioi 1, 3 * fY y = 3 * ∫ y in Set.Ioi 1, fY y := integral_const_mul _ _
  have hG : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  rw [h2, h3] at h
  have hX : (∫ y in Set.Ioi 1, fY y) =
      (Real.Gamma (1 / 6) * Real.Gamma (1 / 2) / Real.Gamma (2 / 3)) / 3 := by linarith
  rw [hX]
  field_simp

theorem M_int_and_eq :
    IntegrableOn (fun y => fY y * Real.log (y ^ 3 - 1)) (Set.Ioi 1) ∧
    ∫ y in Set.Ioi 1, fY y * Real.log (y ^ 3 - 1) =
      (Real.Gamma (1 / 6) * deriv Real.Gamma (1 / 2) - deriv Real.Gamma (1 / 6) * Real.Gamma (1 / 2))
        / (3 * Real.Gamma (2 / 3)) := by
  obtain ⟨hint, hval⟩ := beta_log_deriv
  have hint' : IntegrableOn (fun s => gB s * (Real.log (1 - s) - Real.log s)) (Set.Ioo (0 : ℝ) 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hint
    exact hint
  have hval' : ∫ s in Set.Ioo (0 : ℝ) 1, gB s * (Real.log (1 - s) - Real.log s) =
      (Real.Gamma (1 / 6) * deriv Real.Gamma (1 / 2) - deriv Real.Gamma (1 / 6) * Real.Gamma (1 / 2))
        / Real.Gamma (2 / 3) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact hval
  have hpt : ∀ y ∈ Set.Ioi (1 : ℝ),
      |dsig y| * (gB (sig y) * (Real.log (1 - sig y) - Real.log (sig y))) =
        3 * (fY y * Real.log (y ^ 3 - 1)) := by
    intro y hy
    rw [← mul_assoc, dsig_gB hy, sig_log hy]
    ring
  have hG : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · have h1 := (integrable_sig _).mp hint'
    have h2 : IntegrableOn (fun y => 3 * (fY y * Real.log (y ^ 3 - 1))) (Set.Ioi 1) :=
      IntegrableOn.congr_fun h1 hpt measurableSet_Ioi
    have h3 : IntegrableOn (fun y => 1 / 3 * (3 * (fY y * Real.log (y ^ 3 - 1)))) (Set.Ioi 1) :=
      h2.const_mul (1 / 3)
    refine IntegrableOn.congr_fun h3 (fun y _ => ?_) measurableSet_Ioi
    ring
  · have h1 : ∫ s in Set.Ioo (0 : ℝ) 1, gB s * (Real.log (1 - s) - Real.log s) =
        ∫ y in Set.Ioi 1, 3 * (fY y * Real.log (y ^ 3 - 1)) := by
      rw [cov_sig]
      exact setIntegral_congr_fun measurableSet_Ioi hpt
    have h2 : ∫ y in Set.Ioi 1, 3 * (fY y * Real.log (y ^ 3 - 1)) =
        3 * ∫ y in Set.Ioi 1, fY y * Real.log (y ^ 3 - 1) := integral_const_mul _ _
    rw [h1, h2] at hval'
    have hX : (∫ y in Set.Ioi 1, fY y * Real.log (y ^ 3 - 1)) =
        ((Real.Gamma (1 / 6) * deriv Real.Gamma (1 / 2) - deriv Real.Gamma (1 / 6) * Real.Gamma (1 / 2))
          / Real.Gamma (2 / 3)) / 3 := by linarith
    rw [hX]
    field_simp

theorem I1_eq (hL : IntegrableOn (fun t => fT t * (Real.log t - Real.log (1 - w0 * t)))
      (Set.Ioo (0 : ℝ) 1)) :
    ∫ t in Set.Ioo (0 : ℝ) 1, fT t * (Real.log t - Real.log (1 - w0 * t)) =
      √(√3) * ((Real.log (4 * √3) + Real.log 3) * (∫ y in Set.Ioi 1, fY y) -
        ∫ y in Set.Ioi 1, fY y * Real.log (y ^ 3 - 1)) := by
  have hq := q4_pos
  have hpt1 : ∀ y ∈ Set.Ioo 1 (1 + √3),
      |dphi y| * (fun t => fT t * (Real.log t - Real.log (1 - w0 * t))) (phi y) =
        2 * √(√3) * (fY y * Lg y) := fun y hy => dphi_fT_log hy
  have hLg1 : IntegrableOn (fun y => fY y * Lg y) (Set.Ioo 1 (1 + √3)) := by
    have h : IntegrableOn (fun y => 2 * √(√3) * (fY y * Lg y)) (Set.Ioo 1 (1 + √3)) :=
      IntegrableOn.congr_fun ((integrable_phi _).mp hL) hpt1 measurableSet_Ioo
    have h' : IntegrableOn (fun y => (2 * √(√3))⁻¹ * (2 * √(√3) * (fY y * Lg y)))
        (Set.Ioo 1 (1 + √3)) := h.const_mul _
    refine IntegrableOn.congr_fun h' (fun y _ => ?_) measurableSet_Ioo
    field_simp
  have hpt2 : ∀ y ∈ Set.Ioo 1 (1 + √3), |diota y| * (fY (iota y) * Lg (iota y)) = fY y * Lg y := by
    intro y hy
    rw [← mul_assoc, diota_fY hy.1, Lg_iota hy.1]
  have hLg2 : IntegrableOn (fun y => fY y * Lg y) (Set.Ioi (1 + √3)) := by
    rw [integrable_iota]
    exact IntegrableOn.congr_fun hLg1 (fun y hy => (hpt2 y hy).symm) measurableSet_Ioo
  have hLg : IntegrableOn (fun y => fY y * Lg y) (Set.Ioi 1) :=
    integrableOn_Ioi_of_split _ hLg1 hLg2
  -- the integral as an integral over (1, ∞)
  have hI : ∫ t in Set.Ioo (0 : ℝ) 1, fT t * (Real.log t - Real.log (1 - w0 * t)) =
      √(√3) * ∫ y in Set.Ioi 1, fY y * Lg y := by
    have e1 : ∫ t in Set.Ioo (0 : ℝ) 1, fT t * (Real.log t - Real.log (1 - w0 * t)) =
        ∫ y in Set.Ioo 1 (1 + √3), 2 * √(√3) * (fY y * Lg y) := by
      rw [cov_phi]
      exact setIntegral_congr_fun measurableSet_Ioo hpt1
    have e2 : ∫ y in Set.Ioo 1 (1 + √3), 2 * √(√3) * (fY y * Lg y) =
        2 * √(√3) * ∫ y in Set.Ioo 1 (1 + √3), fY y * Lg y := integral_const_mul _ _
    have e3 : ∫ y in Set.Ioi 1, fY y * Lg y =
        (∫ y in Set.Ioo 1 (1 + √3), fY y * Lg y) + ∫ y in Set.Ioi (1 + √3), fY y * Lg y :=
      split_Ioi _ hLg1 hLg2
    have e4 : ∫ y in Set.Ioi (1 + √3), fY y * Lg y = ∫ y in Set.Ioo 1 (1 + √3), fY y * Lg y := by
      rw [cov_iota (fun y => fY y * Lg y)]
      exact setIntegral_congr_fun measurableSet_Ioo hpt2
    rw [e1, e2, e3, e4]
    ring
  -- decompose Lg
  obtain ⟨hM, _⟩ := M_int_and_eq
  have hdec : ∀ y ∈ Set.Ioi (1 : ℝ), fY y * Lg y =
      Real.log (4 * √3) * fY y + 2 * (fY y * Real.log (y - 1)) - fY y * Real.log (y ^ 3 - 1) := by
    intro y hy
    have hy' : (1 : ℝ) < y := hy
    have hu : 0 < y - 1 := by linarith
    have hq2 : 0 < y ^ 2 + y + 1 := by nlinarith
    have h43 : (0 : ℝ) < 4 * √3 := by have := sqrt3_pos; positivity
    unfold Lg
    rw [Real.log_div (by positivity) hq2.ne', Real.log_mul h43.ne' hu.ne',
      show y ^ 3 - 1 = (y - 1) * (y ^ 2 + y + 1) by ring, Real.log_mul hu.ne' hq2.ne']
    ring
  have hJint : IntegrableOn (fun y => fY y * Real.log (y - 1)) (Set.Ioi 1) := by
    have h : IntegrableOn (fun y => 1 / 2 * ((fY y * Lg y - Real.log (4 * √3) * fY y) +
        fY y * Real.log (y ^ 3 - 1))) (Set.Ioi 1) :=
      ((hLg.sub (fY_int.const_mul (Real.log (4 * √3)))).add hM).const_mul (1 / 2)
    refine IntegrableOn.congr_fun h (fun y hy => ?_) measurableSet_Ioi
    rw [hdec y hy]
    ring
  have hJ1 : IntegrableOn (fun y => fY y * Real.log (y - 1)) (Set.Ioo 1 (1 + √3)) :=
    hJint.mono_set (fun y hy => (show (1 : ℝ) < y from hy.1))
  have hJ2 : IntegrableOn (fun y => fY y * Real.log (y - 1)) (Set.Ioi (1 + √3)) :=
    hJint.mono_set (fun y hy => (show (1 : ℝ) < y by
      have : (1 : ℝ) + √3 < y := hy
      linarith [sqrt3_pos]))
  have hpt3 : ∀ y ∈ Set.Ioo 1 (1 + √3),
      |diota y| * (fY (iota y) * Real.log (iota y - 1)) = Real.log 3 * fY y - fY y * Real.log (y - 1) := by
    intro y hy
    rw [← mul_assoc, diota_fY hy.1, log_iota_sub_one hy.1]
    ring
  have hJ : ∫ y in Set.Ioi 1, fY y * Real.log (y - 1) = Real.log 3 / 2 * ∫ y in Set.Ioi 1, fY y := by
    have e1 : ∫ y in Set.Ioi 1, fY y * Real.log (y - 1) =
        (∫ y in Set.Ioo 1 (1 + √3), fY y * Real.log (y - 1)) +
          ∫ y in Set.Ioi (1 + √3), fY y * Real.log (y - 1) := split_Ioi _ hJ1 hJ2
    have e2 : ∫ y in Set.Ioi (1 + √3), fY y * Real.log (y - 1) =
        ∫ y in Set.Ioo 1 (1 + √3), (Real.log 3 * fY y - fY y * Real.log (y - 1)) := by
      rw [cov_iota (fun y => fY y * Real.log (y - 1))]
      exact setIntegral_congr_fun measurableSet_Ioo hpt3
    have e3 : ∫ y in Set.Ioo 1 (1 + √3), (Real.log 3 * fY y - fY y * Real.log (y - 1)) =
        (∫ y in Set.Ioo 1 (1 + √3), Real.log 3 * fY y) -
          ∫ y in Set.Ioo 1 (1 + √3), fY y * Real.log (y - 1) :=
      integral_sub (fY_int_Y1.const_mul (Real.log 3)) hJ1
    have e4 : ∫ y in Set.Ioo 1 (1 + √3), Real.log 3 * fY y =
        Real.log 3 * ∫ y in Set.Ioo 1 (1 + √3), fY y := integral_const_mul _ _
    rw [e1, e2, e3, e4, A_twice]
    ring
  have iA : IntegrableOn (fun y => Real.log (4 * √3) * fY y) (Set.Ioi 1) := fY_int.const_mul _
  have iB : IntegrableOn (fun y => 2 * (fY y * Real.log (y - 1))) (Set.Ioi 1) := hJint.const_mul 2
  have iAB : IntegrableOn (fun y => Real.log (4 * √3) * fY y + 2 * (fY y * Real.log (y - 1)))
      (Set.Ioi 1) := iA.add iB
  have f1 : ∫ y in Set.Ioi 1, fY y * Lg y = ∫ y in Set.Ioi 1,
      (Real.log (4 * √3) * fY y + 2 * (fY y * Real.log (y - 1)) - fY y * Real.log (y ^ 3 - 1)) :=
    setIntegral_congr_fun measurableSet_Ioi hdec
  have f2 : ∫ y in Set.Ioi 1,
      (Real.log (4 * √3) * fY y + 2 * (fY y * Real.log (y - 1)) - fY y * Real.log (y ^ 3 - 1)) =
      (∫ y in Set.Ioi 1, (Real.log (4 * √3) * fY y + 2 * (fY y * Real.log (y - 1)))) -
        ∫ y in Set.Ioi 1, fY y * Real.log (y ^ 3 - 1) := integral_sub iAB hM
  have f3 : ∫ y in Set.Ioi 1, (Real.log (4 * √3) * fY y + 2 * (fY y * Real.log (y - 1))) =
      (∫ y in Set.Ioi 1, Real.log (4 * √3) * fY y) + ∫ y in Set.Ioi 1, 2 * (fY y * Real.log (y - 1)) :=
    integral_add iA iB
  have f4 : ∫ y in Set.Ioi 1, Real.log (4 * √3) * fY y =
      Real.log (4 * √3) * ∫ y in Set.Ioi 1, fY y := integral_const_mul _ _
  have f5 : ∫ y in Set.Ioi 1, 2 * (fY y * Real.log (y - 1)) =
      2 * ∫ y in Set.Ioi 1, fY y * Real.log (y - 1) := integral_const_mul _ _
  rw [hI, f1, f2, f3, f4, f5, hJ]
  ring


section Kummer

variable {α β : ℝ}

lemma T_succ_mul (a b c : ℝ) (n : ℕ) (hc : c + n ≠ 0) :
    ((n : ℝ) + 1) * (c + n) * T a b c (n + 1) = T a b c n * ((a + n) * (b + n)) := by
  rw [T_succ]
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Terms of the coefficient of `z^n` in `F(α/2, β/2; γ; 4z(1-z))`. -/
noncomputable def KF (α β : ℝ) (n m : ℕ) : ℝ :=
  if m ≤ n then (-1 : ℝ) ^ (n - m) * (Nat.choose m (n - m) : ℝ) * 4 ^ m *
    T (α / 2) (β / 2) ((α + β + 1) / 2) m else 0

/-- The telescoping certificate. -/
noncomputable def KG (α β : ℝ) (n m : ℕ) : ℝ :=
  if m ≤ n + 1 then (-1 : ℝ) ^ (n + 1 - m) * (m : ℝ) * (Nat.choose (m - 1) (n + 1 - m) : ℝ) *
    4 ^ m * T (α / 2) (β / 2) ((α + β + 1) / 2) m * ((α + β + 2 * m - 1) / 2) else 0

lemma choose_rel1 (m k : ℕ) :
    (Nat.choose m (k + 1) : ℝ) * (k + 1) = Nat.choose m k * ((m : ℝ) - k) := by
  rcases le_or_gt k m with h | h
  · have h1 := Nat.choose_succ_right_eq m k
    have h2 : ((Nat.choose m (k + 1) * (k + 1) : ℕ) : ℝ) = ((Nat.choose m k * (m - k) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast [Nat.cast_sub h] at h2
    linarith
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma choose_rel2 (m k : ℕ) :
    (m : ℝ) * (Nat.choose (m - 1) (k + 1) : ℝ) = Nat.choose m (k + 1) * ((m : ℝ) - k - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 := Nat.choose_mul_succ_eq m' (k + 1)
  rcases le_or_gt (k + 1) (m' + 1) with h | h
  · have h2 : ((Nat.choose m' (k + 1) * (m' + 1) : ℕ) : ℝ) =
        ((Nat.choose (m' + 1) (k + 1) * (m' + 1 - (k + 1)) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h2 ⊢
    rw [Nat.cast_sub (by omega : k ≤ m')] at h2
    linear_combination h2
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma kummer_term (hγ : ∀ j : ℕ, (α + β + 1) / 2 ≠ -j) (m k : ℕ) :
    (α + ((m + k : ℕ) : ℝ)) * (β + ((m + k : ℕ) : ℝ)) * KF α β (m + k) m +
      (-((α + β + 1) / 2 + ((m + k : ℕ) : ℝ)) * (((m + k : ℕ) : ℝ) + 1)) * KF α β (m + k + 1) m =
      KG α β (m + k) (m + 1) - KG α β (m + k) m := by
  simp only [KF, KG, if_pos (show m ≤ m + k by omega), if_pos (show m ≤ m + k + 1 by omega),
    if_pos (show m + 1 ≤ m + k + 1 by omega)]
  rw [show m + k - m = k by omega, show m + k + 1 - m = k + 1 by omega,
    show m + k + 1 - (m + 1) = k by omega, show m + 1 - 1 = m by omega]
  have hY := choose_rel1 m k
  have hZ := choose_rel2 m k
  have hc : (α + β + 1) / 2 + (m : ℝ) ≠ 0 := fun h => hγ m (by linarith)
  have hT := T_succ_mul (α / 2) (β / 2) ((α + β + 1) / 2) m hc
  rw [pow_succ (-1 : ℝ) k, pow_succ (4 : ℝ) m]
  push_cast
  linear_combination
    (T (α / 2) (β / 2) ((α + β + 1) / 2) m * 4 ^ m * (-1 : ℝ) ^ k *
      (α + β + k + 3 * m)) * hY +
    (-(T (α / 2) (β / 2) ((α + β + 1) / 2) m * 4 ^ m * (-1 : ℝ) ^ k *
      (α + β + 2 * m - 1) / 2)) * hZ +
    (-4 * 4 ^ m * (Nat.choose m k : ℝ) * (-1 : ℝ) ^ k) * hT

lemma kummer_edge (n : ℕ) :
    (α + n) * (β + n) * KF α β n (n + 1) +
      (-((α + β + 1) / 2 + n) * ((n : ℝ) + 1)) * KF α β (n + 1) (n + 1) =
      KG α β n (n + 2) - KG α β n (n + 1) := by
  simp only [KF, KG, if_neg (show ¬ (n + 1 ≤ n) by omega), if_pos (show n + 1 ≤ n + 1 by omega),
    if_neg (show ¬ (n + 2 ≤ n + 1) by omega)]
  rw [show n + 1 - (n + 1) = 0 by omega, show n + 1 - 1 = n by omega]
  simp
  ring

lemma kummer_rec (hγ : ∀ j : ℕ, (α + β + 1) / 2 ≠ -j) (n : ℕ) :
    (α + n) * (β + n) * ∑ m ∈ range (n + 1), KF α β n m +
      (-((α + β + 1) / 2 + n) * ((n : ℝ) + 1)) * ∑ m ∈ range (n + 2), KF α β (n + 1) m = 0 := by
  have hsplit : ∑ m ∈ range (n + 1), KF α β n m = ∑ m ∈ range (n + 2), KF α β n m := by
    rw [sum_range_succ _ (n + 1)]
    simp [KF]
  rw [hsplit, mul_sum, mul_sum, ← sum_add_distrib]
  have hterm : ∀ m ∈ range (n + 2), (α + n) * (β + n) * KF α β n m +
      (-((α + β + 1) / 2 + n) * ((n : ℝ) + 1)) * KF α β (n + 1) m =
      KG α β n (m + 1) - KG α β n m := by
    intro m hm
    rw [mem_range] at hm
    rcases Nat.lt_or_ge m (n + 1) with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp h)
      have := kummer_term (α := α) (β := β) hγ m k
      push_cast at this ⊢
      linarith
    · have hm' : m = n + 1 := by omega
      subst hm'
      exact kummer_edge n
  rw [sum_congr rfl hterm, sum_range_sub]
  simp [KG]

theorem kummer_coeff (hγ : ∀ j : ℕ, (α + β + 1) / 2 ≠ -j) (n : ℕ) :
    ∑ m ∈ range (n + 1), KF α β n m = T α β ((α + β + 1) / 2) n := by
  induction n with
  | zero => simp [KF, T_zero]
  | succ n ih =>
    have hrec := kummer_rec (α := α) (β := β) hγ n
    rw [ih] at hrec
    have hc : (α + β + 1) / 2 + (n : ℝ) ≠ 0 := fun h => hγ n (by linarith)
    have hT := T_succ_mul α β ((α + β + 1) / 2) n hc
    have hne : ((α + β + 1) / 2 + (n : ℝ)) * ((n : ℝ) + 1) ≠ 0 := mul_ne_zero hc (by positivity)
    apply mul_left_cancel₀ hne
    linear_combination -hrec - hT

end Kummer
section KummerSeries

variable {α β : ℝ}

lemma hasSum_antidiag {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    HasSum (fun n => ∑ ij ∈ antidiagonal n, f ij) (∑' p, f p) := by
  have h1 : HasSum (f ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) (∑' p, f p) :=
    (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).hasSum_iff.mpr hf.hasSum
  refine h1.sigma fun n => ?_
  have h2 := hasSum_fintype (fun c : antidiagonal n => f c.1)
  rw [Finset.sum_coe_sort (antidiagonal n) f] at h2
  exact h2

lemma F_analyticAt {a b c x : ℝ} (hc : ∀ k : ℕ, c ≠ -k) (hx : |x| < 1) :
    AnalyticAt ℝ (ordinaryHypergeometric a b c) x := by
  have hr : (0 : ENNReal) < (ordinaryHypergeometricSeries ℝ a b c).radius :=
    lt_of_lt_of_le zero_lt_one (one_le_radius hc)
  have hps := (ordinaryHypergeometricSeries ℝ a b c).hasFPowerSeriesOnBall hr
  have hmem : x ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ a b c).radius := by
    refine lt_of_lt_of_le ?_ (one_le_radius hc)
    rw [edist_dist, Real.dist_eq, sub_zero]
    exact ENNReal.ofReal_lt_one.mpr hx
  exact hps.analyticAt_of_mem hmem

lemma finite_tsum_choose (m : ℕ) (g : ℕ → ℝ) :
    ∑' i, (Nat.choose m i : ℝ) * g i = ∑ i ∈ range (m + 1), (Nat.choose m i : ℝ) * g i := by
  refine tsum_eq_sum fun i hi => ?_
  rw [mem_range, not_lt] at hi
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

lemma kummer_small (hγ : ∀ j : ℕ, (α + β + 1) / 2 ≠ -j) {z : ℝ} (hz : |z| < 1 / 5) :
    ∑' n, T α β ((α + β + 1) / 2) n * z ^ n =
      ∑' m, T (α / 2) (β / 2) ((α + β + 1) / 2) m * (4 * z * (1 - z)) ^ m := by
  set γ := (α + β + 1) / 2 with hγdef
  set f : ℕ × ℕ → ℝ := fun p => T (α / 2) (β / 2) γ p.1 * 4 ^ p.1 *
    ((Nat.choose p.1 p.2 : ℝ) * ((-1) ^ p.2 * z ^ (p.1 + p.2))) with hf
  have hz0 := abs_nonneg z
  have hx1 : |4 * |z| * (1 + |z|)| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hsumT := summable_T (a := α / 2) (b := β / 2) hγ hx1
  have hinner : ∀ m : ℕ, ∑' i, |f (m, i)| =
      |T (α / 2) (β / 2) γ m * (4 * |z| * (1 + |z|)) ^ m| := by
    intro m
    have e : ∀ i, |f (m, i)| = |T (α / 2) (β / 2) γ m| * 4 ^ m * |z| ^ m *
        ((Nat.choose m i : ℝ) * |z| ^ i) := by
      intro i
      simp only [hf, abs_mul, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast, pow_add]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      ring
    simp_rw [e]
    rw [tsum_mul_left, finite_tsum_choose]
    have hb : ∑ i ∈ range (m + 1), (Nat.choose m i : ℝ) * |z| ^ i = (1 + |z|) ^ m := by
      rw [add_comm (1 : ℝ) |z|, add_pow]
      refine sum_congr rfl fun i _ => ?_
      ring
    rw [hb, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (4 * |z| * (1 + |z|)) ^ m),
      mul_pow, mul_pow]
    ring
  have hfin : ∀ m : ℕ, Summable fun i => f (m, i) := by
    intro m
    refine summable_of_ne_finset_zero (s := range (m + 1)) fun i hi => ?_
    rw [mem_range, not_lt] at hi
    simp [hf, Nat.choose_eq_zero_of_lt (show m < i by omega)]
  have habs : Summable fun p => |f p| := by
    rw [summable_prod_of_nonneg (fun p => abs_nonneg (f p))]
    refine ⟨fun m => (hfin m).abs, ?_⟩
    simp_rw [hinner]
    exact hsumT
  have hsum : Summable f := habs.of_abs
  -- first evaluation: fibres over the first coordinate
  have h1 : ∑' p, f p = ∑' m, T (α / 2) (β / 2) γ m * (4 * z * (1 - z)) ^ m := by
    rw [hsum.tsum_prod' hfin]
    refine tsum_congr fun m => ?_
    have e : ∀ i, f (m, i) = T (α / 2) (β / 2) γ m * 4 ^ m * z ^ m *
        ((Nat.choose m i : ℝ) * (-z) ^ i) := by
      intro i
      simp only [hf]
      rw [neg_pow z i, pow_add]
      ring
    simp_rw [e]
    rw [tsum_mul_left, finite_tsum_choose]
    have hb : ∑ i ∈ range (m + 1), (Nat.choose m i : ℝ) * (-z) ^ i = (1 - z) ^ m := by
      rw [sub_eq_neg_add, add_pow]
      refine sum_congr rfl fun i _ => ?_
      ring
    rw [hb, mul_pow, mul_pow]
    ring
  -- second evaluation: antidiagonals
  have h2 : ∑' p, f p = ∑' n, T α β γ n * z ^ n := by
    rw [← (hasSum_antidiag hsum).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← kummer_coeff hγ n, sum_mul]
    refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    simp only [hf, KF, if_pos (show m ≤ n by omega), show m + (n - m) = n by omega]
    ring
  rw [← h1, h2]

lemma kummer_eq (hγ : ∀ j : ℕ, (α + β + 1) / 2 ≠ -j) {z : ℝ} (hz : z ∈ Set.Ioo (-1 / 5 : ℝ) (1 / 2)) :
    ordinaryHypergeometric α β ((α + β + 1) / 2) z =
      ordinaryHypergeometric (α / 2) (β / 2) ((α + β + 1) / 2) (4 * z * (1 - z)) := by
  set U := Set.Ioo (-1 / 5 : ℝ) (1 / 2)
  have hw : ∀ y ∈ U, |4 * y * (1 - y)| < 1 := by
    intro y hy
    obtain ⟨h1, h2⟩ := hy
    rw [abs_lt]
    constructor <;> nlinarith
  have hf : AnalyticOnNhd ℝ (ordinaryHypergeometric α β ((α + β + 1) / 2)) U := by
    intro y hy
    obtain ⟨h1, h2⟩ := hy
    exact F_analyticAt hγ (by rw [abs_lt]; constructor <;> linarith)
  have hg : AnalyticOnNhd ℝ
      (fun y => ordinaryHypergeometric (α / 2) (β / 2) ((α + β + 1) / 2) (4 * y * (1 - y))) U := by
    intro y hy
    have h1 : AnalyticAt ℝ (fun y : ℝ => 4 * y * (1 - y)) y := by fun_prop
    exact (F_analyticAt (x := 4 * y * (1 - y)) hγ (hw y hy)).comp_of_eq h1 rfl
  have hev : (fun y : ℝ => ordinaryHypergeometric α β ((α + β + 1) / 2) y) =ᶠ[𝓝 (0 : ℝ)]
      (fun y => ordinaryHypergeometric (α / 2) (β / 2) ((α + β + 1) / 2) (4 * y * (1 - y))) := by
    have hmem : Set.Ioo (-1 / 5 : ℝ) (1 / 5) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hmem] with y hy
    obtain ⟨h1, h2⟩ := hy
    rw [hyp_eq, hyp_eq]
    exact kummer_small hγ (by rw [abs_lt]; constructor <;> linarith)
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_Ioo
    (by norm_num [U]) hev hz

end KummerSeries

lemma fact_two_mul (j : ℕ) : (((2 * j).factorial : ℕ) : ℝ) = 4 ^ j * j.factorial * P (1 / 2) j := by
  induction j with
  | zero => simp [P_zero]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ j, P_succ]
    push_cast
    rw [ih]
    ring


/-! ## Final assembly -/

lemma w0_one_sub : 4 * w0 * (1 - w0) = 1 / 4 := by
  have hr := sqrt3_sq
  unfold w0
  linear_combination (-1 / 4 : ℝ) * hr

theorem S_eq_G2 {a : ℝ} (ha : 0 < a) (ha1 : a < 1) : Sser a = (Cf a * Eint a) ^ 2 := by
  have hc : ∀ k : ℕ, (a + a + 1) / 2 ≠ -k := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    intro h; linarith
  have hz : w0 ∈ Set.Ioo (-1 / 5 : ℝ) (1 / 2) := ⟨by linarith [w0_pos], by linarith [w0_lt]⟩
  have hk := kummer_eq (α := a) (β := a) hc hz
  rw [show (a + a + 1) / 2 = a + 1 / 2 by ring, w0_one_sub] at hk
  have hH : ∑' j, hC a j * (1 / 4 : ℝ) ^ j = ordinaryHypergeometric (a / 2) (a / 2) (a + 1 / 2) (1 / 4) := by
    rw [hyp_eq]; rfl
  unfold Sser
  rw [clausen_series ha ha1.le, hH, ← hk, euler ha ha1]

lemma Dg_one (k : ℕ) : Dg 1 k = (harmonic k : ℝ) := by
  unfold Dg
  rw [harmonic]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rw [one_div, add_comm]

lemma Dg_half (k : ℕ) : Dg (1 / 2) k = 2 * (harmonic (2 * k) : ℝ) - harmonic k := by
  induction k with
  | zero => simp [Dg]
  | succ k ih =>
    unfold Dg at ih ⊢
    rw [sum_range_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by ring, harmonic_succ, harmonic_succ,
      harmonic_succ]
    push_cast
    have h1 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h2 : (2 : ℝ) * k + 1 ≠ 0 := by positivity
    have h3 : (2 : ℝ) * k + 1 + 1 ≠ 0 := by positivity
    have h4 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h5 : (1 : ℝ) / 2 + k ≠ 0 := by positivity
    have h6 : (1 : ℝ) + 2 * k ≠ 0 := by positivity
    field_simp
    ring

lemma sL_half (k : ℕ) : sL (1 / 2) k = 6 * ((harmonic (2 * k) : ℝ) - harmonic k) := by
  unfold sL
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Dg_one,
    Dg_half]
  ring

lemma sC_half (k : ℕ) : sC (1 / 2) k * (1 / 4) ^ k = (Nat.choose (2 * k) k : ℝ) ^ 3 / 256 ^ k := by
  have hC : (Nat.choose (2 * k) k : ℝ) * k.factorial * k.factorial = (2 * k).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rw [show 2 * k - k = k by omega] at this
    exact_mod_cast this
  have hf := fact_two_mul k
  have hk : (0 : ℝ) < k.factorial := by positivity
  have hP := P_pos (s := 1 / 2) (by norm_num) k
  have hCv : (Nat.choose (2 * k) k : ℝ) = 4 ^ k * P (1 / 2) k / k.factorial := by
    rw [eq_div_iff hk.ne']
    have e : ((Nat.choose (2 * k) k : ℝ) * k.factorial - 4 ^ k * P (1 / 2) k) * k.factorial = 0 := by
      linear_combination hC + hf
    have := (mul_eq_zero.mp e).resolve_right hk.ne'
    linarith
  unfold sC
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, P_one, hCv,
    show (256 : ℝ) = 4 * 4 * 4 * 4 by norm_num, mul_pow, mul_pow, mul_pow, one_div_pow]
  field_simp

theorem psi_diff : Real.Gamma (1 / 6) * deriv Real.Gamma (1 / 2) -
    deriv Real.Gamma (1 / 6) * Real.Gamma (1 / 2) =
      Real.Gamma (1 / 6) * Real.Gamma (1 / 2) * (3 / 2 * Real.log 3 + √3 / 2 * π) := by
  have hR1 := digamma_refl
  have hR2 := digamma_trip
  have hR3 := Gamma_sixth_mul
  have hc : 0 < Real.Gamma (5 / 6) := Real.Gamma_pos_of_pos (by norm_num)
  have key : 2 * Real.Gamma (5 / 6) * ((Real.Gamma (1 / 6) * deriv Real.Gamma (1 / 2) -
      deriv Real.Gamma (1 / 6) * Real.Gamma (1 / 2)) -
      Real.Gamma (1 / 6) * Real.Gamma (1 / 2) * (3 / 2 * Real.log 3 + √3 / 2 * π)) = 0 := by
    linear_combination (-Real.Gamma (1 / 2)) * hR1 + hR2 +
      (3 * deriv Real.Gamma (1 / 2) - 3 * Real.Gamma (1 / 2) * Real.log 3 -
        √3 * π * Real.Gamma (1 / 2)) * hR3
  have h2c : 2 * Real.Gamma (5 / 6) ≠ 0 := by positivity
  have := (mul_eq_zero.mp key).resolve_left h2c
  linarith

lemma A_gamma : Real.Gamma (1 / 6) * Real.Gamma (1 / 2) / (3 * Real.Gamma (2 / 3)) =
    (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.Gamma (1 / 3) ^ 3 / (4 * π) := by
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / 6)
  rw [show (1 : ℝ) - 2 * (1 / 6) = 2 / 3 by norm_num, show (2 : ℝ) * (1 / 6) = 1 / 3 by norm_num,
    show (1 : ℝ) / 6 + 1 / 2 = 2 / 3 by norm_num] at hdup
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 3)
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show π * (1 / 3) = π / 3 by ring,
    Real.sin_pi_div_three] at hrefl
  rw [Real.Gamma_one_half_eq]
  set g13 := Real.Gamma (1 / 3) with h13
  set g23 := Real.Gamma (2 / 3) with h23
  set g16 := Real.Gamma (1 / 6) with h16
  set u := (2 : ℝ) ^ ((2 : ℝ) / 3) with hu
  have hg23 : 0 < g23 := Real.Gamma_pos_of_pos (by norm_num)
  have hpi : 0 < π := Real.pi_pos
  have hp2 : √π * √π = π := Real.mul_self_sqrt hpi.le
  have hr2 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hr0 : 0 < √3 := sqrt3_pos
  have h2' : 3 * (g13 * g23) ^ 2 = 4 * π ^ 2 := by
    have e : g13 * g23 * √3 = 2 * π := by
      rw [hrefl]; field_simp
    have : (g13 * g23 * √3) ^ 2 = (2 * π) ^ 2 := by rw [e]
    linear_combination this - (g13 * g23) ^ 2 * hr2
  have h1 : g16 * g23 = g13 * u * √π := by linear_combination hdup
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have key : g23 * (g16 * √π * (4 * π) - u * g13 ^ 3 * (3 * g23)) = 0 := by
    linear_combination (4 * π * √π) * h1 + (4 * π * u * g13) * hp2 - (u * g13) * h2'
  have := (mul_eq_zero.mp key).resolve_left hg23.ne'
  linarith

theorem main_hasSum :
    HasSum
      (fun k : ℕ =>
        ((harmonic (2 * k) : ℝ) - (harmonic k : ℝ)) *
          ((Nat.choose (2 * k) k : ℝ) ^ 3 / (256 : ℝ) ^ k))
      (((Real.log 256 - Real.sqrt 3 * Real.pi) / 6) *
        ((Real.sqrt 3 * Real.Gamma (1 / 3) ^ 6) /
          (4 * Real.rpow 2 (2 / 3) * Real.pi ^ 4))) := by
  set D := ∑' n, sC (1 / 2) n * sL (1 / 2) n * (1 / 4 : ℝ) ^ n with hDdef
  -- summability
  have hsum : Summable fun n : ℕ => sC (1 / 2) n * sL (1 / 2) n * (1 / 4 : ℝ) ^ n := by
    have hu : Summable fun n : ℕ => 15 * ((n : ℝ) ^ 1 * (1 / 4) ^ n) :=
      (summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 4 : ℝ)‖ < 1)).mul_left 15
    refine Summable.of_norm_bounded hu fun n => ?_
    have h1 := sC_pos (a := 1 / 2) (by norm_num) n
    have h2 := sC_le_one (a := 1 / 2) (by norm_num) (by norm_num) n
    have h3 := sL_abs_le (a := 1 / 2) (by norm_num) n
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos h1,
      abs_of_pos (by positivity : (0 : ℝ) < (1 / 4) ^ n)]
    have h4 : (0 : ℝ) ≤ (1 / 4) ^ n := by positivity
    calc sC (1 / 2) n * |sL (1 / 2) n| * (1 / 4) ^ n ≤ 1 * (15 * n) * (1 / 4) ^ n := by gcongr
      _ = 15 * ((n : ℝ) ^ 1 * (1 / 4) ^ n) := by ring
  have hHS : HasSum (fun k : ℕ =>
      ((harmonic (2 * k) : ℝ) - (harmonic k : ℝ)) * ((Nat.choose (2 * k) k : ℝ) ^ 3 / (256 : ℝ) ^ k))
      (1 / 6 * D) := by
    have := hsum.hasSum.mul_left (1 / 6)
    have e : (fun k : ℕ => ((harmonic (2 * k) : ℝ) - (harmonic k : ℝ)) *
        ((Nat.choose (2 * k) k : ℝ) ^ 3 / (256 : ℝ) ^ k)) =
        fun i => 1 / 6 * (sC (1 / 2) i * sL (1 / 2) i * (1 / 4 : ℝ) ^ i) := by
      funext k
      rw [show sC (1 / 2) k * sL (1 / 2) k * (1 / 4 : ℝ) ^ k =
        (sC (1 / 2) k * (1 / 4 : ℝ) ^ k) * sL (1 / 2) k by ring, sC_half, sL_half]
      ring
    rw [e]
    exact this
  -- the derivative identity
  have hS := Sser_hasDerivAt
  obtain ⟨hLint, hE⟩ := Eint_hasDerivAt
  set I1 := ∫ t in Set.Ioo (0 : ℝ) 1, fT t * (Real.log t - Real.log (1 - w0 * t)) with hI1
  have hCE : HasDerivAt (fun a => (Cf a * Eint a) ^ 2)
      (2 * (Cf (1 / 2) * Eint (1 / 2)) * (2 * Real.log 2 / π * Eint (1 / 2) + Cf (1 / 2) * I1))
      (1 / 2) := by
    have h := (Cf_hasDerivAt.mul hE).pow 2
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply]
    ring
  have hev : Sser =ᶠ[𝓝 (1 / 2 : ℝ)] fun a => (Cf a * Eint a) ^ 2 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      with a ha
    exact S_eq_G2 ha.1 ha.2
  have hD := (hCE.congr_of_eventuallyEq hev).unique hS
  -- values
  have hE0 : Eint (1 / 2) = ∫ t in Set.Ioo (0 : ℝ) 1, fT t := by
    unfold Eint
    exact setIntegral_congr_fun measurableSet_Ioo (fun t _ => eI_half t)
  have hI0 := I0_eq
  have hI1v := I1_eq hLint
  obtain ⟨_, hMv⟩ := M_int_and_eq
  have hAv := A_eq
  have hpsi := psi_diff
  set A := ∫ y in Set.Ioi 1, fY y with hA
  set M := ∫ y in Set.Ioi 1, fY y * Real.log (y ^ 3 - 1) with hM
  set q := √(√3) with hq
  have hq2 : q * q = √3 := Real.mul_self_sqrt sqrt3_pos.le
  have hpi : 0 < π := Real.pi_pos
  have hG16 : 0 < Real.Gamma (1 / 6) := Real.Gamma_pos_of_pos (by norm_num)
  have hG12 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hG23 : 0 < Real.Gamma (2 / 3) := Real.Gamma_pos_of_pos (by norm_num)
  -- M = A * psi
  have hMA : M = A * (3 / 2 * Real.log 3 + √3 / 2 * π) := by
    rw [hMv, hAv, hpsi]
    field_simp
  have hlog43 : Real.log (4 * √3) = 2 * Real.log 2 + Real.log 3 / 2 := by
    rw [Real.log_mul (by norm_num) sqrt3_pos.ne', Real.log_sqrt (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  have hlog256 : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    push_cast
    ring
  -- D in closed form
  have hD2 : D = 2 * (q * q) * A ^ 2 *
      (2 * Real.log 2 + (Real.log (4 * √3) + Real.log 3) - (3 / 2 * Real.log 3 + √3 / 2 * π)) / π ^ 2 := by
    rw [hDdef, ← hD, hE0, hI0, hI1, hI1v, Cf_half, hMA]
    field_simp
    ring
  rw [hq2, hlog43] at hD2
  -- A in Gamma(1/3)
  set u := (2 : ℝ) ^ ((2 : ℝ) / 3) with hu
  have hAg : A = u * Real.Gamma (1 / 3) ^ 3 / (4 * π) := by rw [hAv, A_gamma]
  have hu0 : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
  have hu3 : u ^ 3 = 4 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((2 : ℝ) / 3) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hu2 : u ^ 2 = 4 / u := by
    rw [eq_div_iff hu0.ne']
    linear_combination hu3
  have hrp : Real.rpow 2 (2 / 3) = u := rfl
  rw [hrp, hlog256]
  convert hHS using 1
  rw [hD2, hAg, show (u * Real.Gamma (1 / 3) ^ 3 / (4 * π)) ^ 2 =
    u ^ 2 * Real.Gamma (1 / 3) ^ 6 / (16 * π ^ 2) by ring, hu2]
  field_simp
  ring

end OMA.P_mo_507693

open OMA.P_mo_507693 in
theorem OMA.solution : type_of% @OMA.S_mo_507693.main := by
  exact main_hasSum
