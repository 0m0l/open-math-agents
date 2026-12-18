import OMAStatements.S_oeis_a360578

/-!
# Asymptotics of OEIS A360578

We prove existence and uniqueness of the formal power series solution `A` to
`A(x - x A'(x) A(x)) = x` with `A(0) = 0, A'(0) = 1`, derive the Lagrange inversion
representation for `n a_n`, and use a renewal recurrence for the normalized coefficients.
The Lagrange representation corresponds to formula (3) in the OEIS entry for A360578.
-/

open scoped BigOperators
open OMA.S_oeis_a360578 PowerSeries Filter Topology

namespace OMA.P_oeis_a360578

/-! ## The omega constant and exponential moments -/

noncomputable def alphaW (w : ℝ) : ℝ :=
  2 * (2 * w - 1 + 1 / (1 + w))

lemma w_pos_lt_one {w : ℝ} (hw : w * Real.exp w = 1) : 0 < w ∧ w < 1 := by
  have hpos : 0 < w := by
    by_contra hle
    have hle' : w ≤ 0 := not_lt.mp hle
    have : w * Real.exp w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle' (Real.exp_pos w).le
    linarith
  have hlt1 : w < 1 := by
    by_contra hge
    have hge' : 1 ≤ w := not_lt.mp hge
    have hexp : Real.exp 1 ≤ Real.exp w := Real.exp_le_exp.mpr hge'
    have h1 : 1 < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have : 1 < w * Real.exp w := by nlinarith
    linarith
  exact ⟨hpos, hlt1⟩

lemma exp_one_lt : Real.exp 1 < 272 / 100 := by
  have h := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 7) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h
  linarith

lemma exp_one_div_two_lt : Real.exp (1 / 2) < 165 / 100 := by
  have h := Real.exp_bound' (x := 1 / 2) (by norm_num) (by norm_num) (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h
  linarith

lemma w_bounds {w : ℝ} (hw : w * Real.exp w = 1) :
    5671 / 10000 < w ∧ w < 5672 / 10000 := by
  obtain ⟨hpos, _⟩ := w_pos_lt_one hw
  have hlo : 5671 / 10000 < w := by
    have h1 := Real.exp_bound' (x := 5671 / 10000) (by norm_num) (by norm_num) (n := 6) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h1
    norm_num [Nat.factorial] at h1
    have hprod : (5671 / 10000 : ℝ) * Real.exp (5671 / 10000) < 1 := by linarith
    by_contra hle
    have hwle : w ≤ 5671 / 10000 := not_lt.mp hle
    have hexp : Real.exp w ≤ Real.exp (5671 / 10000) := Real.exp_le_exp.mpr hwle
    have : w * Real.exp w ≤ (5671 / 10000 : ℝ) * Real.exp (5671 / 10000) :=
      mul_le_mul hwle hexp (Real.exp_pos _).le (by norm_num)
    linarith
  have hhi : w < 5672 / 10000 := by
    have h2 := Real.sum_le_exp_of_nonneg (x := 5672 / 10000) (by norm_num) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h2
    norm_num [Nat.factorial] at h2
    have hprod : 1 < (5672 / 10000 : ℝ) * Real.exp (5672 / 10000) := by linarith
    by_contra hle
    have hwge : 5672 / 10000 ≤ w := not_lt.mp hle
    have hexp : Real.exp (5672 / 10000) ≤ Real.exp w := Real.exp_le_exp.mpr hwge
    have : (5672 / 10000 : ℝ) * Real.exp (5672 / 10000) ≤ w * Real.exp w :=
      mul_le_mul hwge hexp (Real.exp_pos _).le hpos.le
    linarith
  exact ⟨hlo, hhi⟩

lemma alphaW_eq {w : ℝ} (hw : w * Real.exp w = 1) :
    alphaW w = (4 * w ^ 2 + 2 * w) / (1 + w) := by
  obtain ⟨hpos, _⟩ := w_pos_lt_one hw
  have h1w : (1 + w) ≠ 0 := by linarith
  unfold alphaW
  field_simp [h1w]
  ring

lemma alphaW_mul {w : ℝ} (hw : w * Real.exp w = 1) :
    alphaW w * (1 + w) = 4 * w ^ 2 + 2 * w := by
  obtain ⟨hpos, _⟩ := w_pos_lt_one hw
  have h1w : (1 + w) ≠ 0 := by linarith
  rw [alphaW_eq hw, div_mul_cancel₀ _ h1w]

lemma alphaW_bounds {w : ℝ} (hw : w * Real.exp w = 1) :
    154 / 100 < alphaW w ∧ alphaW w < 155 / 100 := by
  obtain ⟨hlo, hhi⟩ := w_bounds hw
  have h1w : 0 < 1 + w := by linarith
  rw [alphaW_eq hw, lt_div_iff₀ h1w, div_lt_iff₀ h1w]
  constructor <;> nlinarith

lemma hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun a : ℕ => x ^ a / (a.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

lemma hasSum_mul_pow_div_factorial (x : ℝ) :
    HasSum (fun a : ℕ => (a : ℝ) * (x ^ a / (a.factorial : ℝ))) (x * Real.exp x) := by
  have h := hasSum_pow_div_factorial x
  have h1 : HasSum (fun a : ℕ => x * (x ^ a / (a.factorial : ℝ))) (x * Real.exp x) :=
    h.const_smul x
  have h2 : HasSum (fun a : ℕ => ((a + 1 : ℕ) : ℝ) * (x ^ (a + 1) / ((a + 1).factorial : ℝ)))
      (x * Real.exp x) := by
    refine h1.congr_fun fun a => ?_
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have ha : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [ha]
  rw [← hasSum_nat_add_iff' 1]
  simpa using h2

lemma hasSum_sq_pow_div_factorial (x : ℝ) :
    HasSum (fun a : ℕ => (a : ℝ) ^ 2 * (x ^ a / (a.factorial : ℝ)))
      ((x ^ 2 + x) * Real.exp x) := by
  have h0 := hasSum_pow_div_factorial x
  have h1 := hasSum_mul_pow_div_factorial x
  have hs : HasSum (fun a : ℕ => ((a + 1 : ℕ) : ℝ) * (x * (x ^ a / (a.factorial : ℝ))))
      (x * (x * Real.exp x + Real.exp x)) := by
    have := (h1.add h0).const_smul x
    refine this.congr_fun fun a => ?_
    push_cast
    ring
  have hs' : HasSum (fun a : ℕ => ((a + 1 : ℕ) : ℝ) ^ 2 * (x ^ (a + 1) / ((a + 1).factorial : ℝ)))
      ((x ^ 2 + x) * Real.exp x) := by
    have heq : x * (x * Real.exp x + Real.exp x) = (x ^ 2 + x) * Real.exp x := by ring
    rw [← heq]
    refine hs.congr_fun fun a => ?_
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have ha : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [ha]
    ring
  rw [← hasSum_nat_add_iff' 1]
  simpa using hs'

lemma hasSum_w_base {w : ℝ} (hw : w * Real.exp w = 1) :
    HasSum (fun a : ℕ => w ^ (a + 1) / (a.factorial : ℝ)) 1 := by
  have h := (hasSum_pow_div_factorial w).const_smul w
  rw [smul_eq_mul, hw] at h
  refine h.congr_fun fun a => ?_
  rw [pow_succ']
  ring

lemma hasSum_w_one {w : ℝ} (hw : w * Real.exp w = 1) :
    HasSum (fun a : ℕ => (a : ℝ) * (w ^ (a + 1) / (a.factorial : ℝ))) w := by
  have h := (hasSum_mul_pow_div_factorial w).const_smul w
  have heq : w • (w * Real.exp w) = w := by rw [smul_eq_mul, hw, mul_one]
  rw [heq] at h
  refine h.congr_fun fun a => ?_
  rw [smul_eq_mul, pow_succ']
  ring

lemma hasSum_w_two {w : ℝ} (hw : w * Real.exp w = 1) :
    HasSum (fun a : ℕ => (a : ℝ) ^ 2 * (w ^ (a + 1) / (a.factorial : ℝ))) (w ^ 2 + w) := by
  have h := (hasSum_sq_pow_div_factorial w).const_smul w
  have heq : w • ((w ^ 2 + w) * Real.exp w) = w ^ 2 + w := by
    rw [smul_eq_mul]
    calc w * ((w ^ 2 + w) * Real.exp w) = (w ^ 2 + w) * (w * Real.exp w) := by ring
      _ = w ^ 2 + w := by rw [hw, mul_one]
  rw [heq] at h
  refine h.congr_fun fun a => ?_
  rw [smul_eq_mul, pow_succ']
  ring

end OMA.P_oeis_a360578

/-! ## Formal power series and Lagrange inversion -/

namespace OMA.P_oeis_a360578

lemma coeff_mul_eq_range (F G : PowerSeries ℚ) (n : ℕ) :
    (F * G).coeff n = ∑ k ∈ Finset.range (n + 1), F.coeff k * G.coeff (n - k) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => F.coeff i * G.coeff j) n

lemma coeff_derivPS (F : PowerSeries ℚ) (m : ℕ) :
    (derivPS F).coeff m = ((m + 1 : ℕ) : ℚ) * F.coeff (m + 1) := by
  simp [derivPS]

lemma derivPS_sub (F G : PowerSeries ℚ) :
    derivPS (F - G) = derivPS F - derivPS G := by
  ext m
  simp only [coeff_derivPS, map_sub]
  ring

lemma derivPS_one : derivPS 1 = 0 := by
  ext m
  simp [coeff_derivPS, coeff_one]

lemma derivPS_X : derivPS X = 1 := by
  ext m
  simp only [coeff_derivPS, coeff_X, coeff_one]
  split_ifs with h1 h2 <;> norm_num at * <;> omega

lemma derivPS_mul (F G : PowerSeries ℚ) :
    derivPS (F * G) = derivPS F * G + F * derivPS G := by
  ext m
  rw [coeff_derivPS, map_add, coeff_mul_eq_range, coeff_mul_eq_range, coeff_mul_eq_range]
  have hL : ((m + 1 : ℕ) : ℚ) * ∑ k ∈ Finset.range (m + 2), F.coeff k * G.coeff (m + 1 - k) =
      ∑ k ∈ Finset.range (m + 2),
        ((k : ℚ) * F.coeff k * G.coeff (m + 1 - k) +
          F.coeff k * ((m + 1 - k : ℕ) : ℚ) * G.coeff (m + 1 - k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hnat : ((m + 1 : ℕ) : ℚ) = (k : ℚ) + ((m + 1 - k : ℕ) : ℚ) := by
      exact_mod_cast (Nat.add_sub_of_le hk').symm
    rw [hnat]
    ring
  rw [hL, Finset.sum_add_distrib]
  have h1 : ∑ k ∈ Finset.range (m + 2), (k : ℚ) * F.coeff k * G.coeff (m + 1 - k) =
      ∑ k ∈ Finset.range (m + 1), (derivPS F).coeff k * G.coeff (m - k) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_derivPS]
    have hsub : m + 1 - (k + 1) = m - k := by omega
    rw [hsub]
  have h2 : ∑ k ∈ Finset.range (m + 2), F.coeff k * ((m + 1 - k : ℕ) : ℚ) * G.coeff (m + 1 - k) =
      ∑ k ∈ Finset.range (m + 1), F.coeff k * (derivPS G).coeff (m - k) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : m + 1 - k = m - k + 1 := by omega
    rw [coeff_derivPS, hsub]
    ring
  rw [h1, h2]

lemma derivPS_pow (F : PowerSeries ℚ) :
    ∀ m : ℕ, derivPS (F ^ m) = (m : ℚ) • (F ^ (m - 1) * derivPS F)
  | 0 => by simp [derivPS_one]
  | k + 1 => by
    rw [pow_succ', derivPS_mul, derivPS_pow F k]
    rcases k with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hcomm : F * ((k : ℚ) + 1) • (F ^ k * derivPS F) =
          ((k : ℚ) + 1) • (F * F ^ k * derivPS F) := by
        rw [mul_smul_comm, mul_assoc]
      have hpow : F ^ (k + 1) = F * F ^ k := pow_succ' F k
      rw [hcomm, hpow]
      ext n
      simp only [map_add, coeff_smul, smul_eq_mul]
      ring

lemma coeff_X_mul_derivPS (F : PowerSeries ℚ) (m : ℕ) :
    (X * derivPS F).coeff m = (m : ℚ) * F.coeff m := by
  rcases m with _ | k
  · simp [coeff_zero_X_mul]
  · rw [coeff_succ_X_mul, coeff_derivPS]

lemma coeff_pow_eq_zero_of_lt {G : PowerSeries ℚ} (hG0 : G.coeff 0 = 0) :
    ∀ {m n : ℕ}, n < m → (G ^ m).coeff n = 0
  | 0, _, h => by omega
  | m + 1, n, h => by
    rw [pow_succ, coeff_mul_eq_range]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases eq_or_lt_of_le hk' with rfl | hkn
    · have h0 : G.coeff 0 = 0 := hG0
      rw [Nat.sub_self, h0, mul_zero]
    · have hlt : k < m := by omega
      rw [coeff_pow_eq_zero_of_lt hG0 hlt, zero_mul]

lemma coeff_pow_diag {G : PowerSeries ℚ} (hG0 : G.coeff 0 = 0) :
    ∀ m : ℕ, (G ^ m).coeff m = (G.coeff 1) ^ m
  | 0 => by simp [coeff_one]
  | m + 1 => by
    rw [pow_succ, coeff_mul_eq_range, Finset.sum_range_succ, Nat.sub_self]
    have h0 : ∑ k ∈ Finset.range (m + 1), (G ^ m).coeff k * G.coeff (m + 1 - k) =
        (G ^ m).coeff m * G.coeff 1 := by
      rw [Finset.sum_range_succ]
      have hzero : ∑ k ∈ Finset.range m, (G ^ m).coeff k * G.coeff (m + 1 - k) = 0 :=
        Finset.sum_eq_zero fun k hk => by
          rw [coeff_pow_eq_zero_of_lt hG0 (Finset.mem_range.mp hk), zero_mul]
      rw [hzero, zero_add, Nat.add_sub_cancel_left]
    rw [h0, hG0, mul_zero, add_zero, coeff_pow_diag hG0 m, pow_succ]

lemma derivPS_compPS {F G : PowerSeries ℚ} (hG0 : G.coeff 0 = 0) :
    derivPS (compPS F G) = compPS (derivPS F) G * derivPS G := by
  ext n
  rw [coeff_derivPS]
  simp only [compPS, coeff_mk]
  have hL : ((n + 1 : ℕ) : ℚ) * ∑ m ∈ Finset.range (n + 2), F.coeff m * (G ^ m).coeff (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        ((k + 1 : ℕ) : ℚ) * F.coeff (k + 1) * (G ^ k * derivPS G).coeff n := by
    rw [Finset.sum_range_succ', mul_add]
    have hm0 : ((n + 1 : ℕ) : ℚ) * (F.coeff 0 * (G ^ 0).coeff (n + 1)) = 0 := by
      simp [coeff_one]
    rw [hm0, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdp := congr_arg (fun p : PowerSeries ℚ => p.coeff n) (derivPS_pow G (k + 1))
    rw [coeff_derivPS, coeff_smul, smul_eq_mul] at hdp
    simp only [Nat.add_sub_cancel] at hdp
    calc ((n + 1 : ℕ) : ℚ) * (F.coeff (k + 1) * (G ^ (k + 1)).coeff (n + 1))
        = F.coeff (k + 1) * (((n + 1 : ℕ) : ℚ) * (G ^ (k + 1)).coeff (n + 1)) := by ring
      _ = F.coeff (k + 1) * (((k + 1 : ℕ) : ℚ) * (G ^ k * derivPS G).coeff n) := by rw [hdp]
      _ = ((k + 1 : ℕ) : ℚ) * F.coeff (k + 1) * (G ^ k * derivPS G).coeff n := by ring
  rw [hL, coeff_mul_eq_range]
  simp only [coeff_mk]
  have hR : ∑ k ∈ Finset.range (n + 1),
      (∑ m ∈ Finset.range (k + 1), (derivPS F).coeff m * (G ^ m).coeff k) *
        (derivPS G).coeff (n - k) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ m ∈ Finset.range (n + 1), (derivPS F).coeff m * (G ^ m).coeff k) *
          (derivPS G).coeff (n - k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    congr 1
    refine Finset.sum_subset (Finset.range_mono (by
      have := Finset.mem_range.mp hk
      omega)) fun m _ hm => ?_
    have hkm : k < m := by
      rw [Finset.mem_range] at hm
      omega
    rw [coeff_pow_eq_zero_of_lt hG0 hkm, mul_zero]
  rw [hR]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_derivPS, coeff_mul_eq_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma derivPS_mul_coeff_eq_of_eq_lt {A B : PowerSeries ℚ} (hA0 : A.coeff 0 = 0)
    (hB0 : B.coeff 0 = 0) {n : ℕ} (hAB : ∀ k < n, A.coeff k = B.coeff k) :
    ∀ k < n, (derivPS A * A).coeff k = (derivPS B * B).coeff k := by
  intro k hk
  rw [coeff_mul_eq_range, coeff_mul_eq_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rcases eq_or_lt_of_le hik with rfl | hik_lt
  · rw [Nat.sub_self, hA0, hB0, mul_zero, mul_zero]
  · have h1 : (derivPS A).coeff i = (derivPS B).coeff i := by
      simp only [coeff_derivPS]
      rw [hAB (i + 1) (by omega)]
    have h2 : A.coeff (k - i) = B.coeff (k - i) := hAB (k - i) (by omega)
    rw [h1, h2]

lemma G_coeff_eq_of_eq_lt {A B : PowerSeries ℚ} (hA0 : A.coeff 0 = 0)
    (hB0 : B.coeff 0 = 0) {n : ℕ} (hAB : ∀ k < n, A.coeff k = B.coeff k) :
    ∀ k ≤ n, (X - X * derivPS A * A).coeff k = (X - X * derivPS B * B).coeff k := by
  intro k hk
  rcases k with _ | k
  · simp [mul_assoc]
  · simp only [map_sub, coeff_X, mul_assoc, coeff_succ_X_mul]
    rw [derivPS_mul_coeff_eq_of_eq_lt hA0 hB0 hAB k (by omega)]

lemma pow_coeff_eq_of_eq_le {G1 G2 : PowerSeries ℚ} {n : ℕ}
    (hG : ∀ k ≤ n, G1.coeff k = G2.coeff k) :
    ∀ m, ∀ k ≤ n, (G1 ^ m).coeff k = (G2 ^ m).coeff k
  | 0, k, hk => rfl
  | m + 1, k, hk => by
    rw [pow_succ, pow_succ, coeff_mul_eq_range, coeff_mul_eq_range]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [pow_coeff_eq_of_eq_le hG m i (by omega), hG (k - i) (by omega)]

lemma G_coeff_zero (A : PowerSeries ℚ) : (X - X * derivPS A * A).coeff 0 = 0 := by
  simp [mul_assoc]

lemma G_coeff_one {A : PowerSeries ℚ} (hA0 : A.coeff 0 = 0) :
    (X - X * derivPS A * A).coeff 1 = 1 := by
  simp only [map_sub, coeff_X, ↓reduceIte, mul_assoc, coeff_succ_X_mul]
  have h0 : (derivPS A * A).coeff 0 = 0 := by
    rw [coeff_mul_eq_range, Finset.sum_range_one, Nat.sub_self, hA0, mul_zero]
  rw [h0, sub_zero]

noncomputable def aRec : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    let Atrunc : PowerSeries ℚ := PowerSeries.mk fun k => if _ : k < n + 2 then aRec k else 0
    let Gtrunc := X - X * derivPS Atrunc * Atrunc
    (- ∑ m ∈ Finset.Ico 1 (n + 2),
      (if _ : m < n + 2 then aRec m else 0) * (Gtrunc ^ m).coeff (n + 2))
termination_by n => n

lemma aRec_zero : aRec 0 = 0 := by rw [aRec]
lemma aRec_one : aRec 1 = 1 := by rw [aRec]

lemma exists_isSol : ∃ A : PowerSeries ℚ, IsSol A := by
  let A : PowerSeries ℚ := PowerSeries.mk aRec
  have hA0 : A.coeff 0 = 0 := by simp [A, aRec_zero]
  have hA1 : A.coeff 1 = 1 := by simp [A, aRec_one]
  refine ⟨A, hA0, hA1, ?_⟩
  ext n
  simp only [compPS, coeff_mk, coeff_X]
  rcases n with _ | _ | n
  · change ∑ m ∈ Finset.range 1, A.coeff m * ((X - X * derivPS A * A) ^ m).coeff 0 = 0
    simp [hA0]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, pow_one, coeff_one, one_ne_zero, ↓reduceIte, mul_zero, add_zero]
    rw [hA1, G_coeff_one hA0, mul_one]
  · have hG0 : (X - X * derivPS A * A).coeff 0 = 0 := G_coeff_zero A
    have hG1 : (X - X * derivPS A * A).coeff 1 = 1 := G_coeff_one hA0
    have hpow_n2 : ((X - X * derivPS A * A) ^ (n + 2)).coeff (n + 2) = 1 := by
      rw [coeff_pow_diag hG0 (n + 2), hG1, one_pow]
    rw [Finset.sum_range_succ, hpow_n2, mul_one]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      mul_zero, add_zero]
    have hsum : ∑ k ∈ Finset.range (n + 1),
        A.coeff (k + 1) * ((X - X * derivPS A * A) ^ (k + 1)).coeff (n + 2) =
        ∑ m ∈ Finset.Ico 1 (n + 2),
          aRec m * ((X - X * derivPS A * A) ^ m).coeff (n + 2) := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel, A, coeff_mk]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [add_comm 1 k]
    rw [hsum]
    let Atrunc : PowerSeries ℚ := PowerSeries.mk fun k => if _ : k < n + 2 then aRec k else 0
    have hAt0 : Atrunc.coeff 0 = 0 := by simp [Atrunc, aRec_zero]
    have hAB : ∀ k < n + 2, A.coeff k = Atrunc.coeff k := fun k hk => by
      simp [A, Atrunc, coeff_mk, hk]
    have hGeq : ∀ k ≤ n + 2,
        (X - X * derivPS A * A).coeff k = (X - X * derivPS Atrunc * Atrunc).coeff k :=
      G_coeff_eq_of_eq_lt hA0 hAt0 hAB
    have hpow_eq : ∑ m ∈ Finset.Ico 1 (n + 2),
        aRec m * ((X - X * derivPS A * A) ^ m).coeff (n + 2) =
        ∑ m ∈ Finset.Ico 1 (n + 2),
          (if _ : m < n + 2 then aRec m else 0) *
            ((X - X * derivPS Atrunc * Atrunc) ^ m).coeff (n + 2) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_lt : m < n + 2 := (Finset.mem_Ico.mp hm).2
      simp only [hm_lt, ↓reduceDIte]
      rw [pow_coeff_eq_of_eq_le hGeq m (n + 2) le_rfl]
    rw [hpow_eq]
    have hAn2 : A.coeff (n + 2) =
        - ∑ m ∈ Finset.Ico 1 (n + 2),
          (if _ : m < n + 2 then aRec m else 0) *
            ((X - X * derivPS Atrunc * Atrunc) ^ m).coeff (n + 2) := by
      simp only [A, coeff_mk]
      rw [aRec]
    rw [hAn2]
    have hn2 : 2 + n ≠ 1 := by omega
    simp [hn2]

lemma isSol_unique {A B : PowerSeries ℚ} (hA : IsSol A) (hB : IsSol B) : A = B := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · exact hA.1.trans hB.1.symm
    · exact hA.2.1.trans hB.2.1.symm
    · have hGA : (X - X * derivPS A * A).coeff 0 = 0 := G_coeff_zero A
      have hGA1 : (X - X * derivPS A * A).coeff 1 = 1 := G_coeff_one hA.1
      have hGB1 : (X - X * derivPS B * B).coeff 1 = 1 := G_coeff_one hB.1
      have hGeq : ∀ k ≤ n + 2,
          (X - X * derivPS A * A).coeff k = (X - X * derivPS B * B).coeff k :=
        G_coeff_eq_of_eq_lt hA.1 hB.1 ih
      have hcA := congr_arg (fun p : PowerSeries ℚ => p.coeff (n + 2)) hA.2.2
      have hcB := congr_arg (fun p : PowerSeries ℚ => p.coeff (n + 2)) hB.2.2
      simp only [compPS, coeff_mk] at hcA hcB
      rw [Finset.sum_range_succ, coeff_pow_diag hGA (n + 2), hGA1, one_pow, mul_one] at hcA
      rw [Finset.sum_range_succ, coeff_pow_diag (G_coeff_zero B) (n + 2), hGB1, one_pow, mul_one] at hcB
      have hsum : ∑ m ∈ Finset.range (n + 2), A.coeff m * ((X - X * derivPS A * A) ^ m).coeff (n + 2) =
          ∑ m ∈ Finset.range (n + 2), B.coeff m * ((X - X * derivPS B * B) ^ m).coeff (n + 2) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' : m < n + 2 := Finset.mem_range.mp hm
        rw [ih m hm', pow_coeff_eq_of_eq_le hGeq m (n + 2) le_rfl]
      linarith

section LagrangeInversion

variable {A : PowerSeries ℚ} (hA : IsSol A)

noncomputable def H_ps (A : PowerSeries ℚ) : PowerSeries ℚ := derivPS A * A
noncomputable def U_ps (A : PowerSeries ℚ) : PowerSeries ℚ := 1 - H_ps A
noncomputable def G_ps (A : PowerSeries ℚ) : PowerSeries ℚ := X * U_ps A

noncomputable def V_ps (A : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ s ∈ Finset.range (n + 1), ((H_ps A) ^ s).coeff n

lemma G_ps_eq (A : PowerSeries ℚ) : G_ps A = X - X * derivPS A * A := by
  simp only [G_ps, U_ps, H_ps]
  ring

lemma H_coeff_zero {A : PowerSeries ℚ} (hA : IsSol A) : (H_ps A).coeff 0 = 0 := by
  rw [H_ps, coeff_mul_eq_range, Finset.sum_range_one, Nat.sub_self, hA.1, mul_zero]

lemma H_coeff_one {A : PowerSeries ℚ} (hA : IsSol A) : (H_ps A).coeff 1 = 1 := by
  rw [H_ps, coeff_mul_eq_range, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_self, Nat.sub_zero, coeff_derivPS, zero_add, Nat.cast_one]
  rw [hA.1, hA.2.1]
  ring

lemma H_coeff_eq_sum {A : PowerSeries ℚ} (hA : IsSol A) {k : ℕ} (hk : 1 ≤ k) :
    (H_ps A).coeff k = ∑ j ∈ Finset.Icc 1 k, (j : ℚ) * A.coeff j * A.coeff (k + 1 - j) := by
  rw [H_ps, coeff_mul_eq_range, Finset.sum_range_succ, Nat.sub_self, hA.1, mul_zero, add_zero]
  have hIcc : Finset.Icc 1 k = Finset.image (fun i => i + 1) (Finset.range k) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_derivPS]
  have hsub : k - i = k + 1 - (i + 1) := by omega
  rw [hsub]

lemma H_coeff_symm {A : PowerSeries ℚ} (hA : IsSol A) {k : ℕ} (hk : 1 ≤ k) :
    (H_ps A).coeff k =
      ((k + 1 : ℕ) : ℚ) / 2 * ∑ j ∈ Finset.Icc 1 k, A.coeff j * A.coeff (k + 1 - j) := by
  have h1 := H_coeff_eq_sum hA hk
  have h2 : (H_ps A).coeff k =
      ∑ j ∈ Finset.Icc 1 k, ((k + 1 - j : ℕ) : ℚ) * A.coeff j * A.coeff (k + 1 - j) := by
    rw [h1]
    refine Finset.sum_bij (fun j _ => k + 1 - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro j1 hj1 j2 hj2 heq
      simp only [Finset.mem_Icc] at hj1 hj2
      omega
    · intro y hy
      simp only [Finset.mem_Icc] at hy
      exact ⟨k + 1 - y, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      have : k + 1 - (k + 1 - j) = j := by omega
      rw [this]
      ring
  have hsum : 2 * (H_ps A).coeff k =
      ((k + 1 : ℕ) : ℚ) * ∑ j ∈ Finset.Icc 1 k, A.coeff j * A.coeff (k + 1 - j) := by
    calc 2 * (H_ps A).coeff k = (H_ps A).coeff k + (H_ps A).coeff k := by ring
      _ = ∑ j ∈ Finset.Icc 1 k, ((j : ℚ) * A.coeff j * A.coeff (k + 1 - j) +
            ((k + 1 - j : ℕ) : ℚ) * A.coeff j * A.coeff (k + 1 - j)) := by
          nth_rw 1 [h1]
          nth_rw 1 [h2]
          rw [← Finset.sum_add_distrib]
      _ = ∑ j ∈ Finset.Icc 1 k, ((k + 1 : ℕ) : ℚ) * (A.coeff j * A.coeff (k + 1 - j)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          simp only [Finset.mem_Icc] at hj
          have hnat : (j : ℚ) + ((k + 1 - j : ℕ) : ℚ) = ((k + 1 : ℕ) : ℚ) := by
            exact_mod_cast (show j + (k + 1 - j) = k + 1 by omega)
          calc (j : ℚ) * A.coeff j * A.coeff (k + 1 - j) +
                ((k + 1 - j : ℕ) : ℚ) * A.coeff j * A.coeff (k + 1 - j)
              = ((j : ℚ) + ((k + 1 - j : ℕ) : ℚ)) * (A.coeff j * A.coeff (k + 1 - j)) := by ring
            _ = ((k + 1 : ℕ) : ℚ) * (A.coeff j * A.coeff (k + 1 - j)) := by rw [hnat]
      _ = ((k + 1 : ℕ) : ℚ) * ∑ j ∈ Finset.Icc 1 k, A.coeff j * A.coeff (k + 1 - j) := by
          rw [Finset.mul_sum]
  linarith

lemma U_mul_V_eq_one {A : PowerSeries ℚ} (hA : IsSol A) : U_ps A * V_ps A = 1 := by
  have hH0 : (H_ps A).coeff 0 = 0 := H_coeff_zero hA
  have hHV : H_ps A * V_ps A = V_ps A - 1 := by
    ext n
    rcases n with _ | n
    · rw [coeff_mul_eq_range, Finset.sum_range_one, Nat.sub_self, hH0, zero_mul]
      simp [V_ps, coeff_one]
    · simp only [map_sub, coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        sub_zero, V_ps, coeff_mk]
      rw [coeff_mul_eq_range]
      simp only [V_ps, coeff_mk]
      have h1 : ∑ k ∈ Finset.range (n + 2),
          (H_ps A).coeff k * ∑ s ∈ Finset.range (n + 1 - k + 1), (H_ps A ^ s).coeff (n + 1 - k) =
          ∑ k ∈ Finset.range (n + 2),
            (H_ps A).coeff k * ∑ s ∈ Finset.range (n + 1), (H_ps A ^ s).coeff (n + 1 - k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rcases k with _ | k
        · rw [hH0, zero_mul, zero_mul]
        · congr 1
          refine Finset.sum_subset (Finset.range_mono (by
            have := Finset.mem_range.mp hk
            omega)) fun s _ hs => ?_
          have hlt : n + 1 - (k + 1) < s := by
            rw [Finset.mem_range] at hs
            omega
          exact coeff_pow_eq_zero_of_lt hH0 hlt
      rw [h1]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have h2 : ∑ s ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (n + 2), (H_ps A).coeff k * (H_ps A ^ s).coeff (n + 1 - k) =
          ∑ s ∈ Finset.range (n + 1), (H_ps A ^ (s + 1)).coeff (n + 1) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [pow_succ', coeff_mul_eq_range]
      rw [h2]
      have hshift : ∑ s ∈ Finset.range (n + 1), (H_ps A ^ (s + 1)).coeff (n + 1) =
          ∑ s ∈ Finset.range (n + 2), (H_ps A ^ s).coeff (n + 1) := by
        symm
        rw [Finset.sum_range_succ']
        simp only [pow_zero, coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          add_zero]
      rw [hshift]
  calc U_ps A * V_ps A = (1 - H_ps A) * V_ps A := rfl
    _ = V_ps A - H_ps A * V_ps A := by ring
    _ = V_ps A - (V_ps A - 1) := by rw [hHV]
    _ = 1 := by ring

lemma V_pow_coeff {A : PowerSeries ℚ} (hA : IsSol A) :
    ∀ (k m : ℕ), (V_ps A ^ (k + 1)).coeff m =
      ∑ s ∈ Finset.range (m + 1), (Nat.choose (k + s) s : ℚ) * (H_ps A ^ s).coeff m
  | 0, m => by
    simp only [zero_add, pow_one, Nat.choose_self, Nat.cast_one, one_mul, V_ps, coeff_mk]
  | k + 1, m => by
    have hH0 : (H_ps A).coeff 0 = 0 := H_coeff_zero hA
    rw [pow_succ, coeff_mul_eq_range]
    have ih := V_pow_coeff hA k
    have hL : ∑ i ∈ Finset.range (m + 1),
        (V_ps A ^ (k + 1)).coeff i * (V_ps A).coeff (m - i) =
        ∑ i ∈ Finset.range (m + 1),
          (∑ a ∈ Finset.range (m + 1), (Nat.choose (k + a) a : ℚ) * (H_ps A ^ a).coeff i) *
            (∑ b ∈ Finset.range (m + 1), (H_ps A ^ b).coeff (m - i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ih i]
      simp only [V_ps, coeff_mk]
      congr 1
      · refine Finset.sum_subset (Finset.range_mono (by omega)) fun a _ ha => ?_
        have hlt : i < a := by rw [Finset.mem_range] at ha; omega
        rw [coeff_pow_eq_zero_of_lt hH0 hlt, mul_zero]
      · refine Finset.sum_subset (Finset.range_mono (by omega)) fun b _ hb => ?_
        have hlt : m - i < b := by rw [Finset.mem_range] at hb; omega
        exact coeff_pow_eq_zero_of_lt hH0 hlt
    rw [hL]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum1 : ∑ a ∈ Finset.range (m + 1),
        ∑ i ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
          (Nat.choose (k + a) a : ℚ) * (H_ps A ^ a).coeff i * (H_ps A ^ b).coeff (m - i) =
        ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
          (Nat.choose (k + a) a : ℚ) * (H_ps A ^ (a + b)).coeff m := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pow_add, coeff_mul_eq_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum1]
    have hsum2 : ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
          (Nat.choose (k + a) a : ℚ) * (H_ps A ^ (a + b)).coeff m =
        ∑ s ∈ Finset.range (m + 1),
          (∑ a ∈ Finset.range (s + 1), (Nat.choose (k + a) a : ℚ)) * (H_ps A ^ s).coeff m := by
      -- Both sides equal sum over (a, b) with a + b ≤ m since (H^s).coeff m = 0 for s > m
      have hL2 : ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
            (Nat.choose (k + a) a : ℚ) * (H_ps A ^ (a + b)).coeff m =
          ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1 - a),
            (Nat.choose (k + a) a : ℚ) * (H_ps A ^ (a + b)).coeff m := by
        refine Finset.sum_congr rfl fun a _ => ?_
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun b hb hnb => ?_
        have hlt : m < a + b := by
          rw [Finset.mem_range] at hb hnb
          omega
        rw [coeff_pow_eq_zero_of_lt hH0 hlt, mul_zero]
      rw [hL2]
      simp_rw [Finset.sum_mul]
      have hbi : ∑ s ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (s + 1),
            (Nat.choose (k + a) a : ℚ) * (H_ps A ^ s).coeff m =
          ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1 - a),
            (Nat.choose (k + a) a : ℚ) * (H_ps A ^ (a + b)).coeff m := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
        · rintro ⟨s, a⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
          omega
        · rintro ⟨s1, a1⟩ hp1 ⟨s2, a2⟩ hp2 heq
          simp only [Finset.mem_sigma, Finset.mem_range] at hp1 hp2
          have h1 : a1 = a2 := congr_arg Sigma.fst heq
          subst h1
          have h2 : s1 = s2 := by
            have := congr_arg Sigma.snd heq
            dsimp at this
            omega
          subst h2
          rfl
        · rintro ⟨a, b⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_range] at hp
          refine ⟨⟨a + b, a⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range]
            omega
          · ext <;> simp
        · rintro ⟨s, a⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_range] at hp
          have : a + (s - a) = s := by omega
          rw [this]
      exact hbi.symm
    rw [hsum2]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    have hhs := Nat.sum_range_add_choose s k
    have hhsQ : (∑ i ∈ Finset.range (s + 1), (Nat.choose (i + k) k : ℚ)) =
        (Nat.choose (s + k + 1) (k + 1) : ℚ) := by
      exact_mod_cast hhs
    calc ∑ a ∈ Finset.range (s + 1), (Nat.choose (k + a) a : ℚ)
        = ∑ a ∈ Finset.range (s + 1), (Nat.choose (a + k) k : ℚ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [add_comm k a, Nat.choose_symm_add]
      _ = (Nat.choose (s + k + 1) (k + 1) : ℚ) := hhsQ
      _ = (Nat.choose (k + 1 + s) s : ℚ) := by
          have : s + k + 1 = k + 1 + s := by omega
          rw [this, Nat.choose_symm_add]

lemma lagrange_inversion {A : PowerSeries ℚ} (hA : IsSol A) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℚ) * A.coeff n = (V_ps A ^ n).coeff (n - 1) := by
  have hG0 : (G_ps A).coeff 0 = 0 := by rw [G_ps_eq]; exact G_coeff_zero A
  have hcomp : compPS A (G_ps A) = X := by rw [G_ps_eq]; exact hA.2.2
  have hderiv : compPS (derivPS A) (G_ps A) * derivPS (G_ps A) = 1 := by
    have := congr_arg derivPS hcomp
    rwa [derivPS_compPS hG0, derivPS_X] at this
  have hmul := congr_arg (fun p : PowerSeries ℚ => (p * V_ps A ^ n).coeff (n - 1)) hderiv
  rw [one_mul] at hmul
  symm
  rw [← hmul]
  rw [mul_assoc, coeff_mul_eq_range]
  simp only [compPS, coeff_mk]
  have h1 : ∑ k ∈ Finset.range (n - 1 + 1),
      (∑ m ∈ Finset.range (k + 1), (derivPS A).coeff m * (G_ps A ^ m).coeff k) *
        (derivPS (G_ps A) * V_ps A ^ n).coeff (n - 1 - k) =
      ∑ k ∈ Finset.range (n - 1 + 1),
        (∑ m ∈ Finset.range n, (derivPS A).coeff m * (G_ps A ^ m).coeff k) *
          (derivPS (G_ps A) * V_ps A ^ n).coeff (n - 1 - k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    congr 1
    refine Finset.sum_subset (Finset.range_mono (by
      have := Finset.mem_range.mp hk
      omega)) fun m hm hnm => ?_
    have hkm : k < m := by
      rw [Finset.mem_range] at hnm
      omega
    rw [coeff_pow_eq_zero_of_lt hG0 hkm, mul_zero]
  rw [h1]
  have h1' : ∑ k ∈ Finset.range (n - 1 + 1),
      (∑ m ∈ Finset.range n, (derivPS A).coeff m * (G_ps A ^ m).coeff k) *
        (derivPS (G_ps A) * V_ps A ^ n).coeff (n - 1 - k) =
      ∑ k ∈ Finset.range (n - 1 + 1),
        ∑ m ∈ Finset.range n, (derivPS A).coeff m * (G_ps A ^ m).coeff k *
          (derivPS (G_ps A) * V_ps A ^ n).coeff (n - 1 - k) := by
    refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_mul]
  rw [h1', Finset.sum_comm]
  have h2 : ∑ m ∈ Finset.range n, ∑ k ∈ Finset.range (n - 1 + 1),
        (derivPS A).coeff m * (G_ps A ^ m).coeff k *
          (derivPS (G_ps A) * V_ps A ^ n).coeff (n - 1 - k) =
      ∑ m ∈ Finset.range n, (derivPS A).coeff m *
        (G_ps A ^ m * (derivPS (G_ps A) * V_ps A ^ n)).coeff (n - 1) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_mul_eq_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h2]
  have hUV : U_ps A * V_ps A = 1 := U_mul_V_eq_one hA
  have hV2U : V_ps A ^ 2 * derivPS (U_ps A) = - derivPS (V_ps A) := by
    have h0 := congr_arg derivPS hUV
    rw [derivPS_mul, derivPS_one] at h0
    have hmulV := congr_arg (fun p => p * V_ps A) h0
    simp only [zero_mul] at hmulV
    have hcalc : (derivPS (U_ps A) * V_ps A + U_ps A * derivPS (V_ps A)) * V_ps A =
        V_ps A ^ 2 * derivPS (U_ps A) + (U_ps A * V_ps A) * derivPS (V_ps A) := by ring
    rw [hcalc, hUV, one_mul] at hmulV
    exact eq_neg_of_add_eq_zero_left hmulV
  have hterm : ∀ m ∈ Finset.range n,
      (G_ps A ^ m * (derivPS (G_ps A) * V_ps A ^ n)).coeff (n - 1) =
        if m = n - 1 then 1 else 0 := by
    intro m hm
    have hm_lt : m < n := Finset.mem_range.mp hm
    let d := n - 1 - m
    have hnd : n = m + d + 1 := by omega
    have hGV : G_ps A * V_ps A = X := by
      rw [G_ps, mul_assoc, hUV, mul_one]
    have hdG : derivPS (G_ps A) = U_ps A + X * derivPS (U_ps A) := by
      rw [G_ps, derivPS_mul, derivPS_X, one_mul]
    have hpow : G_ps A ^ m * (derivPS (G_ps A) * V_ps A ^ n) =
        X ^ m * (V_ps A ^ d + X * (V_ps A ^ (d + 1) * derivPS (U_ps A))) := by
      calc G_ps A ^ m * (derivPS (G_ps A) * V_ps A ^ n)
          = (G_ps A * V_ps A) ^ m * (derivPS (G_ps A) * V_ps A ^ (d + 1)) := by
            rw [hnd, pow_add, pow_add, pow_one, mul_pow]
            ring
        _ = X ^ m * ((U_ps A + X * derivPS (U_ps A)) * (V_ps A * V_ps A ^ d)) := by
            rw [hGV, hdG, pow_succ']
        _ = X ^ m * ((U_ps A * V_ps A) * V_ps A ^ d +
              X * (V_ps A ^ (d + 1) * derivPS (U_ps A))) := by
            rw [pow_succ']
            ring
        _ = X ^ m * (V_ps A ^ d + X * (V_ps A ^ (d + 1) * derivPS (U_ps A))) := by
            rw [hUV, one_mul]
    rw [hpow]
    have hnm_eq : n - 1 = d + m := by omega
    rw [hnm_eq, coeff_X_pow_mul]
    rcases eq_or_ne d 0 with hd0 | hd0
    · have hmn1 : m = n - 1 := by omega
      simp [hd0, hmn1, coeff_one, coeff_zero_X_mul]
    · have hmn1 : m ≠ n - 1 := by omega
      simp only [hmn1, ↓reduceIte, map_add]
      have hVpow_d : V_ps A ^ (d + 1) * derivPS (U_ps A) =
          -(V_ps A ^ (d - 1) * derivPS (V_ps A)) := by
        calc V_ps A ^ (d + 1) * derivPS (U_ps A)
            = V_ps A ^ (d - 1) * (V_ps A ^ 2 * derivPS (U_ps A)) := by
              have : d + 1 = (d - 1) + 2 := by omega
              rw [this, pow_add]
              ring
          _ = V_ps A ^ (d - 1) * (- derivPS (V_ps A)) := by rw [hV2U]
          _ = -(V_ps A ^ (d - 1) * derivPS (V_ps A)) := by ring
      have hd_smul : (d : ℚ) • (X * (V_ps A ^ (d + 1) * derivPS (U_ps A))) =
          -(X * derivPS (V_ps A ^ d)) := by
        rw [hVpow_d, mul_neg, derivPS_pow (V_ps A) d, smul_neg, mul_smul_comm]
      have hc := congr_arg (fun p : PowerSeries ℚ => p.coeff d) hd_smul
      rw [coeff_smul, smul_eq_mul, map_neg, coeff_X_mul_derivPS] at hc
      have hdq : (d : ℚ) ≠ 0 := by positivity
      have hneg : (X * (V_ps A ^ (d + 1) * derivPS (U_ps A))).coeff d = -(V_ps A ^ d).coeff d := by
        exact mul_left_cancel₀ hdq (by linarith)
      rw [hneg, add_neg_cancel]
      simp [hd0]
  rw [Finset.sum_congr rfl fun m hm => by rw [hterm m hm]]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
  have hn1 : n - 1 < n := by omega
  simp only [hn1, ↓reduceIte, coeff_derivPS]
  have hn_eq : n - 1 + 1 = n := by omega
  rw [hn_eq]

lemma lagrange_formula {A : PowerSeries ℚ} (hA : IsSol A) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℚ) * A.coeff n =
      ∑ s ∈ Finset.Ico 1 n, (Nat.choose (n + s - 1) s : ℚ) * (H_ps A ^ s).coeff (n - 1) := by
  rw [lagrange_inversion hA (by omega)]
  have hn1 : n = (n - 1) + 1 := by omega
  nth_rw 2 [hn1]
  rw [V_pow_coeff hA (n - 1) (n - 1)]
  rw [Finset.sum_range_succ']
  have hH0 : (H_ps A).coeff 0 = 0 := H_coeff_zero hA
  have h0 : (Nat.choose (n - 1 + 0) 0 : ℚ) * (H_ps A ^ 0).coeff (n - 1) = 0 := by
    simp [coeff_one, show n - 1 ≠ 0 by omega]
  rw [h0, add_zero]
  have hIco : Finset.Ico 1 n = Finset.image (fun i => i + 1) (Finset.range (n - 1)) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [hIco, Finset.sum_image (fun a _ b _ h => by omega)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have heq1 : n - 1 + (s + 1) = n + (s + 1) - 1 := by omega
  rw [heq1]

lemma coeff_A_pos {A : PowerSeries ℚ} (hA : IsSol A) :
    ∀ n : ℕ, 1 ≤ n → 0 < A.coeff n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [hA.2.1]; norm_num
    · have hH_nonneg : ∀ k, k < n → 0 ≤ (H_ps A).coeff k := by
        intro k hkn
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk1
        · rw [H_coeff_zero hA]
        · rw [H_coeff_eq_sum hA hk1]
          refine Finset.sum_nonneg fun j hj => ?_
          simp only [Finset.mem_Icc] at hj
          have ha1 : 0 ≤ A.coeff j := (ih j (by omega) hj.1).le
          have ha2 : 0 ≤ A.coeff (k + 1 - j) := (ih (k + 1 - j) (by omega) (by omega)).le
          positivity
      have hHs_nonneg : ∀ s k, k < n → 0 ≤ (H_ps A ^ s).coeff k := by
        intro s
        induction s with
        | zero =>
          intro k _
          simp only [pow_zero, coeff_one]
          split_ifs <;> norm_num
        | succ s ihs =>
          intro k hkn
          rw [pow_succ, coeff_mul_eq_range]
          refine Finset.sum_nonneg fun i hi => ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact mul_nonneg (ihs i (by omega)) (hH_nonneg (k - i) (by omega))
      have hH1 : 0 < (H_ps A).coeff 1 := by rw [H_coeff_one hA]; norm_num
      have hHpow : 0 < (H_ps A ^ (n - 1)).coeff (n - 1) := by
        rw [coeff_pow_diag (H_coeff_zero hA) (n - 1), H_coeff_one hA, one_pow]
        norm_num
      have hsum : 0 < ∑ s ∈ Finset.Ico 1 n,
          (Nat.choose (n + s - 1) s : ℚ) * (H_ps A ^ s).coeff (n - 1) := by
        refine Finset.sum_pos' (fun s hs => ?_) ⟨n - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        · have hc : 0 ≤ (Nat.choose (n + s - 1) s : ℚ) := Nat.cast_nonneg _
          exact mul_nonneg hc (hHs_nonneg s (n - 1) (by omega))
        · have hc : 0 < (Nat.choose (n + (n - 1) - 1) (n - 1) : ℚ) := by
            exact_mod_cast Nat.choose_pos (by omega)
          exact mul_pos hc hHpow
      have hlag := lagrange_formula hA hn2
      have hnq : (0 : ℚ) < n := by positivity
      nlinarith

lemma coeff_V_pow_recurrence {A : PowerSeries ℚ} (hA : IsSol A) {n k : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (k : ℚ) * (V_ps A ^ n).coeff k =
      ∑ j ∈ Finset.Icc 1 k,
        ((n * j + (k - j) : ℕ) : ℚ) * (H_ps A).coeff j * (V_ps A ^ n).coeff (k - j) := by
  have hUV : U_ps A * V_ps A = 1 := U_mul_V_eq_one hA
  have h1 : (1 - H_ps A) * derivPS (V_ps A ^ n) = (n : ℚ) • (derivPS (H_ps A) * V_ps A ^ n) := by
    have hU_mul : U_ps A * derivPS (V_ps A ^ n) =
        (n : ℚ) • (U_ps A * V_ps A ^ (n - 1) * derivPS (V_ps A)) := by
      rw [derivPS_pow (V_ps A) n, mul_smul_comm, mul_assoc]
    have hdUV : derivPS (U_ps A) * V_ps A + U_ps A * derivPS (V_ps A) = 0 := by
      have := congr_arg derivPS hUV
      rwa [derivPS_mul, derivPS_one] at this
    have hdU : derivPS (U_ps A) = - derivPS (H_ps A) := by
      rw [U_ps, derivPS_sub, derivPS_one, zero_sub]
    have hU_dV : U_ps A * derivPS (V_ps A) = derivPS (H_ps A) * V_ps A := by
      rw [hdU] at hdUV
      have hadd : -(derivPS (H_ps A) * V_ps A) + U_ps A * derivPS (V_ps A) = 0 := by
        simpa [neg_mul] using hdUV
      exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact hadd)
    have hn1 : n = (n - 1) + 1 := by omega
    calc (1 - H_ps A) * derivPS (V_ps A ^ n)
        = U_ps A * derivPS (V_ps A ^ n) := rfl
      _ = (n : ℚ) • (V_ps A ^ (n - 1) * (U_ps A * derivPS (V_ps A))) := by
          rw [hU_mul]
          congr 1
          ring
      _ = (n : ℚ) • (V_ps A ^ (n - 1) * (derivPS (H_ps A) * V_ps A)) := by rw [hU_dV]
      _ = (n : ℚ) • (derivPS (H_ps A) * V_ps A ^ n) := by
          have hVn : V_ps A ^ (n - 1) * (derivPS (H_ps A) * V_ps A) =
              derivPS (H_ps A) * V_ps A ^ n := by
            conv_rhs => rw [hn1, pow_succ]
            ring
          rw [hVn]
  have hc := congr_arg (fun p : PowerSeries ℚ => p.coeff (k - 1)) h1
  have hIcc : Finset.Icc 1 k = Finset.image (fun i => i + 1) (Finset.range k) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨ha, hb⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  have hL : ((1 - H_ps A) * derivPS (V_ps A ^ n)).coeff (k - 1) =
      (k : ℚ) * (V_ps A ^ n).coeff k -
        ∑ j ∈ Finset.Icc 1 k, ((k - j : ℕ) : ℚ) * (H_ps A).coeff j * (V_ps A ^ n).coeff (k - j) := by
    rw [sub_mul, one_mul, map_sub, coeff_derivPS]
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1]
    congr 1
    rw [coeff_mul_eq_range]
    have hH0 : (H_ps A).coeff 0 = 0 := H_coeff_zero hA
    have hk_succ : k = (k - 1) + 1 := by omega
    rw [hk1]
    conv_lhs => rw [hk_succ, Finset.sum_range_succ']
    simp only [hH0, zero_mul, add_zero]
    rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
    conv_rhs => rw [hk_succ, Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < k - 1 := Finset.mem_range.mp hi
    rw [coeff_derivPS]
    have h1 : k - 1 + 1 - 1 - (i + 1) + 1 = k - (i + 1) := by omega
    have h2 : k - 1 + 1 - (i + 1) = k - (i + 1) := by omega
    have h3 : 1 + i = i + 1 := by omega
    simp only [h3, h1, h2]
    ring
  have hR : ((n : ℚ) • (derivPS (H_ps A) * V_ps A ^ n)).coeff (k - 1) =
      ∑ j ∈ Finset.Icc 1 k, ((n * j : ℕ) : ℚ) * (H_ps A).coeff j * (V_ps A ^ n).coeff (k - j) := by
    rw [coeff_smul, smul_eq_mul, coeff_mul_eq_range, Finset.mul_sum]
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq, hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < k := Finset.mem_range.mp hi
    rw [coeff_derivPS]
    have hsub : k - 1 - i = k - (i + 1) := by omega
    rw [hsub]
    push_cast
    ring
  rw [hL, hR] at hc
  have hsum_add : ∑ j ∈ Finset.Icc 1 k,
      ((n * j + (k - j) : ℕ) : ℚ) * (H_ps A).coeff j * (V_ps A ^ n).coeff (k - j) =
      (∑ j ∈ Finset.Icc 1 k, ((n * j : ℕ) : ℚ) * (H_ps A).coeff j * (V_ps A ^ n).coeff (k - j)) +
      (∑ j ∈ Finset.Icc 1 k, ((k - j : ℕ) : ℚ) * (H_ps A).coeff j * (V_ps A ^ n).coeff (k - j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  linarith

end LagrangeInversion

end OMA.P_oeis_a360578

/-! ## Normalization and renewal moments -/

namespace OMA.P_oeis_a360578

noncomputable def aR (A : PowerSeries ℚ) (n : ℕ) : ℝ :=
  ((A.coeff n : ℚ) : ℝ)

noncomputable def uSeq (A : PowerSeries ℚ) (w : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else aR A n * w ^ n / ((n.factorial : ℝ) * (n : ℝ) ^ (alphaW w))

noncomputable def pKer (w : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else w ^ k / (((k - 1).factorial : ℕ) : ℝ)

noncomputable def cKer (w : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else
    (w ^ k / (((k - 1).factorial : ℕ) : ℝ)) * (((k - 1 : ℕ) : ℝ) ^ 2 - alphaW w * (k : ℝ)) +
    (if 2 ≤ k then w ^ k / (((k - 2).factorial : ℕ) : ℝ) else 0) +
    (if 3 ≤ k then 3 * w ^ k / (((k - 3).factorial : ℕ) : ℝ) else 0)

noncomputable def qKer (w : ℝ) (j : ℕ) : ℝ :=
  ∑' m : ℕ, pKer w (j + 1 + m)

noncomputable def dKer (w : ℝ) (j : ℕ) : ℝ :=
  ∑' m : ℕ, cKer w (j + 1 + m)

lemma aR_pos {A : PowerSeries ℚ} (hA : IsSol A) {n : ℕ} (hn : 1 ≤ n) : 0 < aR A n := by
  unfold aR
  exact_mod_cast coeff_A_pos hA n hn

lemma uSeq_pos {A : PowerSeries ℚ} (hA : IsSol A) {w : ℝ} (hw : w * Real.exp w = 1)
    {n : ℕ} (hn : 1 ≤ n) : 0 < uSeq A w n := by
  obtain ⟨hwpos, _⟩ := w_pos_lt_one hw
  have hn0 : n ≠ 0 := by omega
  simp only [uSeq, hn0, ↓reduceIte]
  have ha := aR_pos hA hn
  have hf : (0 : ℝ) < n.factorial := by positivity
  have hrp : (0 : ℝ) < (n : ℝ) ^ (alphaW w) := Real.rpow_pos_of_pos (by positivity) _
  positivity

lemma pKer_nonneg {w : ℝ} (hw : w * Real.exp w = 1) (k : ℕ) : 0 ≤ pKer w k := by
  obtain ⟨hwpos, _⟩ := w_pos_lt_one hw
  unfold pKer
  split_ifs <;> positivity

lemma pKer_pos {w : ℝ} (hw : w * Real.exp w = 1) {k : ℕ} (hk : 1 ≤ k) : 0 < pKer w k := by
  obtain ⟨hwpos, _⟩ := w_pos_lt_one hw
  unfold pKer
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ↓reduceIte]
  positivity

lemma hasSum_pKer {w : ℝ} (hw : w * Real.exp w = 1) : HasSum (pKer w) 1 := by
  have h := hasSum_w_base hw
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, pKer, ↓reduceIte, sub_zero, zero_add]
  refine h.congr_fun fun a => ?_
  have ha1 : a + 1 ≠ 0 := by omega
  simp [ha1]

lemma summable_pKer {w : ℝ} (hw : w * Real.exp w = 1) : Summable (pKer w) :=
  (hasSum_pKer hw).summable

lemma hasSum_cKer {w : ℝ} (hw : w * Real.exp w = 1) : HasSum (cKer w) 0 := by
  have h0 := hasSum_w_base hw
  have h1 := hasSum_w_one hw
  have h2 := hasSum_w_two hw
  have ht1 : HasSum (fun k : ℕ =>
      if k = 0 then 0 else (w ^ k / (((k - 1).factorial : ℕ) : ℝ)) * (((k - 1 : ℕ) : ℝ) ^ 2 - alphaW w * (k : ℝ)))
      ((w ^ 2 + w) - alphaW w * (w + 1)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, ↓reduceIte, sub_zero]
    have hs := h2.sub ((h1.add h0).const_smul (alphaW w))
    simp only [smul_eq_mul] at hs
    refine hs.congr_fun fun a => ?_
    have ha1 : a + 1 ≠ 0 := by omega
    simp only [ha1, ↓reduceIte, Nat.add_sub_cancel]
    push_cast
    ring
  have ht2 : HasSum (fun k : ℕ => if 2 ≤ k then w ^ k / (((k - 2).factorial : ℕ) : ℝ) else 0) w := by
    rw [← hasSum_nat_add_iff' 2]
    have hfin2 : ∑ i ∈ Finset.range 2, (if 2 ≤ i then w ^ i / (((i - 2).factorial : ℕ) : ℝ) else 0) = 0 := by
      simp [Finset.sum_range_succ]
    rw [hfin2, sub_zero]
    have hs := h0.const_smul w
    rw [smul_eq_mul, mul_one] at hs
    refine hs.congr_fun fun a => ?_
    have ha2 : 2 ≤ a + 2 := by omega
    have hsub : a + 2 - 2 = a := by omega
    rw [if_pos ha2, hsub, pow_add, pow_succ]
    ring
  have ht3 : HasSum (fun k : ℕ => if 3 ≤ k then 3 * w ^ k / (((k - 3).factorial : ℕ) : ℝ) else 0)
      (3 * w ^ 2) := by
    rw [← hasSum_nat_add_iff' 3]
    have hfin3 : ∑ i ∈ Finset.range 3, (if 3 ≤ i then 3 * w ^ i / (((i - 3).factorial : ℕ) : ℝ) else 0) = 0 := by
      simp [Finset.sum_range_succ]
    rw [hfin3, sub_zero]
    have hs := h0.const_smul (3 * w ^ 2)
    rw [smul_eq_mul, mul_one] at hs
    refine hs.congr_fun fun a => ?_
    have ha3 : 3 ≤ a + 3 := by omega
    have hsub : a + 3 - 3 = a := by omega
    rw [if_pos ha3, hsub, pow_add]
    ring
  have hsum := (ht1.add ht2).add ht3
  have hzero : ((w ^ 2 + w) - alphaW w * (w + 1)) + w + 3 * w ^ 2 = 0 := by
    have ha := alphaW_mul hw
    linarith [ha]
  rw [hzero] at hsum
  refine hsum.congr_fun fun k => ?_
  unfold cKer
  rcases k with _ | k
  · norm_num
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]

lemma summable_abs_cKer {w : ℝ} (hw : w * Real.exp w = 1) : Summable (fun k => |cKer w k|) := by
  obtain ⟨hwpos, _⟩ := w_pos_lt_one hw
  have h1 : Summable (fun k : ℕ =>
      |if k = 0 then 0 else (w ^ k / (((k - 1).factorial : ℕ) : ℝ)) * (((k - 1 : ℕ) : ℝ) ^ 2 - alphaW w * (k : ℝ))|) := by
    rw [← summable_nat_add_iff 1]
    have hmaj : Summable (fun a : ℕ =>
        (a : ℝ) ^ 2 * (w ^ (a + 1) / (a.factorial : ℝ)) +
        |alphaW w| * ((a : ℝ) * (w ^ (a + 1) / (a.factorial : ℝ)) + w ^ (a + 1) / (a.factorial : ℝ))) := by
      exact (hasSum_w_two hw).summable.add
        (((hasSum_w_one hw).summable.add (hasSum_w_base hw).summable).mul_left |alphaW w|)
    refine Summable.of_nonneg_of_le (fun a => abs_nonneg _) (fun a => ?_) hmaj
    have ha1 : a + 1 ≠ 0 := by omega
    simp only [ha1, ↓reduceIte, Nat.add_sub_cancel]
    have hnn : 0 ≤ w ^ (a + 1) / (a.factorial : ℝ) := by positivity
    rw [abs_mul, abs_of_nonneg hnn]
    have ha_nn : (0 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have htri : |(a : ℝ) ^ 2 - alphaW w * ((a + 1 : ℕ) : ℝ)| ≤
        (a : ℝ) ^ 2 + |alphaW w| * ((a : ℝ) + 1) := by
      calc |(a : ℝ) ^ 2 - alphaW w * ((a + 1 : ℕ) : ℝ)|
          ≤ |(a : ℝ) ^ 2| + |alphaW w * ((a + 1 : ℕ) : ℝ)| := abs_sub _ _
        _ = (a : ℝ) ^ 2 + |alphaW w| * ((a : ℝ) + 1) := by
            rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg ha_nn]
            push_cast; rfl
    nlinarith
  have h2 : Summable (fun k : ℕ => |if 2 ≤ k then w ^ k / (((k - 2).factorial : ℕ) : ℝ) else 0|) := by
    rw [← summable_nat_add_iff 2]
    refine ((hasSum_w_base hw).summable.mul_left w).congr fun a => ?_
    have ha2 : 2 ≤ a + 2 := by omega
    have hsub : a + 2 - 2 = a := by omega
    rw [if_pos ha2, hsub, abs_of_nonneg (by positivity), pow_add, pow_succ]
    ring
  have h3 : Summable (fun k : ℕ => |if 3 ≤ k then 3 * w ^ k / (((k - 3).factorial : ℕ) : ℝ) else 0|) := by
    rw [← summable_nat_add_iff 3]
    refine ((hasSum_w_base hw).summable.mul_left (3 * w ^ 2)).congr fun a => ?_
    have ha3 : 3 ≤ a + 3 := by omega
    have hsub : a + 3 - 3 = a := by omega
    rw [if_pos ha3, hsub, abs_of_nonneg (by positivity), pow_add]
    ring
  refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) ((h1.add h2).add h3)
  unfold cKer
  rcases k with _ | k
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hab := abs_add_le
      ((w ^ (k + 1) / (((k + 1 - 1).factorial : ℕ) : ℝ)) * (((k + 1 - 1 : ℕ) : ℝ) ^ 2 - alphaW w * ((k + 1 : ℕ) : ℝ)) +
        if 2 ≤ k + 1 then w ^ (k + 1) / (((k + 1 - 2).factorial : ℕ) : ℝ) else 0)
      (if 3 ≤ k + 1 then 3 * w ^ (k + 1) / (((k + 1 - 3).factorial : ℕ) : ℝ) else 0)
    have ha := abs_add_le
      ((w ^ (k + 1) / (((k + 1 - 1).factorial : ℕ) : ℝ)) * (((k + 1 - 1 : ℕ) : ℝ) ^ 2 - alphaW w * ((k + 1 : ℕ) : ℝ)))
      (if 2 ≤ k + 1 then w ^ (k + 1) / (((k + 1 - 2).factorial : ℕ) : ℝ) else 0)
    linarith

lemma qKer_zero {w : ℝ} (hw : w * Real.exp w = 1) : qKer w 0 = 1 := by
  unfold qKer
  have h := hasSum_pKer hw
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.sum_range_one, pKer, ↓reduceIte, sub_zero] at h
  rw [← h.tsum_eq]
  congr 1; ext m; congr 1; omega

lemma qKer_sub_succ {w : ℝ} (hw : w * Real.exp w = 1) (j : ℕ) :
    qKer w j - qKer w (j + 1) = pKer w (j + 1) := by
  unfold qKer
  have hs : Summable (fun m : ℕ => pKer w (j + 1 + m)) :=
    (summable_pKer hw).comp_injective
      (show Function.Injective (fun m : ℕ => j + 1 + m) from fun a b h => by dsimp at h; omega)
  have hsplit := hs.tsum_eq_zero_add
  have heq : (∑' m : ℕ, pKer w (j + 1 + (m + 1))) = ∑' m : ℕ, pKer w (j + 1 + 1 + m) := by
    congr 1; ext m; ring_nf
  linarith [hsplit, heq]

lemma qKer_pos {w : ℝ} (hw : w * Real.exp w = 1) (j : ℕ) : 0 < qKer w j := by
  unfold qKer
  have hs : Summable (fun m : ℕ => pKer w (j + 1 + m)) :=
    (summable_pKer hw).comp_injective
      (show Function.Injective (fun m : ℕ => j + 1 + m) from fun a b h => by dsimp at h; omega)
  have h0 : 0 < pKer w (j + 1 + 0) := pKer_pos hw (by omega)
  have hle : pKer w (j + 1 + 0) ≤ ∑' m : ℕ, pKer w (j + 1 + m) :=
    hs.le_tsum 0 (fun m _ => pKer_nonneg hw _)
  linarith

lemma qKer_le {w : ℝ} (hw : w * Real.exp w = 1) (j : ℕ) :
    qKer w j ≤ w ^ j / (j.factorial : ℝ) := by
  obtain ⟨hwpos, _⟩ := w_pos_lt_one hw
  unfold qKer
  have hs : Summable (fun m : ℕ => pKer w (j + 1 + m)) :=
    (summable_pKer hw).comp_injective
      (show Function.Injective (fun m : ℕ => j + 1 + m) from fun a b h => by dsimp at h; omega)
  have hmaj : HasSum (fun m : ℕ => (w ^ (j + 1) / (j.factorial : ℝ)) * (w ^ m / (m.factorial : ℝ)))
      (w ^ j / (j.factorial : ℝ)) := by
    have h := (hasSum_pow_div_factorial w).const_smul (w ^ (j + 1) / (j.factorial : ℝ))
    rw [smul_eq_mul] at h
    have heq : (w ^ (j + 1) / (j.factorial : ℝ)) * Real.exp w = w ^ j / (j.factorial : ℝ) := by
      rw [pow_succ]
      calc (w ^ j * w / (j.factorial : ℝ)) * Real.exp w
          = (w ^ j / (j.factorial : ℝ)) * (w * Real.exp w) := by ring
        _ = w ^ j / (j.factorial : ℝ) := by rw [hw, mul_one]
    rwa [heq] at h
  refine hasSum_le (fun m => ?_) hs.hasSum hmaj
  have hnz : j + 1 + m ≠ 0 := by omega
  have hsub : j + 1 + m - 1 = j + m := by omega
  simp only [pKer, hnz, ↓reduceIte, hsub]
  have hfac : j.factorial * m.factorial ≤ (j + m).factorial := by
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j m)
    rw [Nat.add_sub_cancel_left] at hch
    have hc : 1 ≤ (j + m).choose j := Nat.choose_pos (Nat.le_add_right j m)
    nlinarith
  have hfacR : (j.factorial : ℝ) * (m.factorial : ℝ) ≤ ((j + m).factorial : ℝ) := by
    exact_mod_cast hfac
  have hnum : w ^ (j + 1 + m) = w ^ (j + 1) * w ^ m := by rw [pow_add]
  rw [hnum]
  have hf1 : (0 : ℝ) < (j + m).factorial := by positivity
  have hf2 : (0 : ℝ) < (j.factorial : ℝ) * (m.factorial : ℝ) := by positivity
  calc w ^ (j + 1) * w ^ m / ((j + m).factorial : ℝ)
      ≤ w ^ (j + 1) * w ^ m / ((j.factorial : ℝ) * (m.factorial : ℝ)) := by
        gcongr
    _ = (w ^ (j + 1) / (j.factorial : ℝ)) * (w ^ m / (m.factorial : ℝ)) := by ring

lemma hasSum_qKer {w : ℝ} (hw : w * Real.exp w = 1) : HasSum (qKer w) (1 + w) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => (qKer_pos hw j).le)]
  have hkp : HasSum (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * pKer w (j + 1)) (1 + w) := by
    rw [add_comm 1 w]
    have h := (hasSum_w_one hw).add (hasSum_w_base hw)
    refine h.congr_fun fun j => ?_
    have hj1 : j + 1 ≠ 0 := by omega
    simp only [pKer, hj1, ↓reduceIte, Nat.add_sub_cancel]
    push_cast
    ring
  have ht1 : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * pKer w (j + 1))
      atTop (nhds (1 + w)) := hkp.tendsto_sum_nat
  have ht2 : Tendsto (fun N : ℕ => (N : ℝ) * qKer w N) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (summable_pKer hw).tendsto_atTop_zero (fun N => by
        have := (qKer_pos hw N).le
        positivity) (fun N => ?_)
    rcases N with _ | N
    · simp [pKer_nonneg hw 0]
    · calc ((N + 1 : ℕ) : ℝ) * qKer w (N + 1)
          ≤ ((N + 1 : ℕ) : ℝ) * (w ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
            gcongr; exact qKer_le hw (N + 1)
        _ = pKer w (N + 1) := by
            simp only [pKer, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
            have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hN1]
  have hid : ∀ N : ℕ, ∑ j ∈ Finset.range N, qKer w j =
      (∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * pKer w (j + 1)) + (N : ℝ) * qKer w N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hsub := qKer_sub_succ hw N
      push_cast
      linear_combination ((N : ℝ) + 1) * hsub
  have ht3 := ht1.add ht2
  rw [add_zero] at ht3
  exact ht3.congr (fun N => (hid N).symm)

lemma dKer_zero {w : ℝ} (hw : w * Real.exp w = 1) : dKer w 0 = 0 := by
  unfold dKer
  have h := hasSum_cKer hw
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.sum_range_one, cKer, ↓reduceIte, sub_zero] at h
  rw [← h.tsum_eq]
  congr 1; ext m; congr 1; omega

lemma dKer_sub_succ {w : ℝ} (hw : w * Real.exp w = 1) (j : ℕ) :
    dKer w j - dKer w (j + 1) = cKer w (j + 1) := by
  unfold dKer
  have hs : Summable (fun m : ℕ => cKer w (j + 1 + m)) :=
    (hasSum_cKer hw).summable.comp_injective
      (show Function.Injective (fun m : ℕ => j + 1 + m) from fun a b h => by dsimp at h; omega)
  have hsplit := hs.tsum_eq_zero_add
  have heq : (∑' m : ℕ, cKer w (j + 1 + (m + 1))) = ∑' m : ℕ, cKer w (j + 1 + 1 + m) := by
    congr 1; ext m; ring_nf
  linarith [hsplit, heq]

lemma summable_abs_dKer {w : ℝ} (hw : w * Real.exp w = 1) : Summable (fun j => |dKer w j|) := by
  obtain ⟨hwpos, hw1⟩ := w_pos_lt_one hw
  have hpoly_sum : Summable (fun m : ℕ =>
      w ^ m / (m.factorial : ℝ) * (((m : ℝ) + 1) ^ 2 * 10 + 10)) := by
    have h0 := (hasSum_pow_div_factorial w).summable
    have h1 := (hasSum_mul_pow_div_factorial w).summable
    have h2 := (hasSum_sq_pow_div_factorial w).summable
    have hc := ((h2.mul_left (10 : ℝ)).add (h1.mul_left (20 : ℝ))).add (h0.mul_left (20 : ℝ))
    refine hc.congr fun m => ?_
    ring
  let Mm : ℝ := ∑' m : ℕ, w ^ m / (m.factorial : ℝ) * (((m : ℝ) + 1) ^ 2 * 10 + 10)
  have hmaj : Summable (fun j : ℕ =>
      (w ^ j / (j.factorial : ℝ) * (((j : ℝ) + 1) ^ 2 * 4 + 40)) * Mm) := by
    have h0 := (hasSum_pow_div_factorial w).summable
    have h1 := (hasSum_mul_pow_div_factorial w).summable
    have h2 := (hasSum_sq_pow_div_factorial w).summable
    have hc := (((h2.mul_left (4 : ℝ)).add (h1.mul_left (8 : ℝ))).add
      (h0.mul_left (44 : ℝ))).mul_right Mm
    refine hc.congr fun j => ?_
    ring
  refine Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => ?_) hmaj
  unfold dKer
  have hsa : Summable (fun m : ℕ => |cKer w (j + 1 + m)|) :=
    (summable_abs_cKer hw).comp_injective
      (show Function.Injective (fun m : ℕ => j + 1 + m) from fun a b h => by dsimp at h; omega)
  have hle1 : |∑' m : ℕ, cKer w (j + 1 + m)| ≤ ∑' m : ℕ, |cKer w (j + 1 + m)| := by
    calc |∑' m : ℕ, cKer w (j + 1 + m)|
        = ‖∑' m : ℕ, cKer w (j + 1 + m)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' m : ℕ, ‖cKer w (j + 1 + m)‖ :=
          norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using hsa)
      _ = ∑' m : ℕ, |cKer w (j + 1 + m)| := by simp only [Real.norm_eq_abs]
  have hcmaj : ∀ m : ℕ, |cKer w (j + 1 + m)| ≤
      (w ^ j / (j.factorial : ℝ) * (((j : ℝ) + 1) ^ 2 * 4 + 40)) *
        (w ^ m / (m.factorial : ℝ) * (((m : ℝ) + 1) ^ 2 * 10 + 10)) := by
    intro m
    have hfac : j.factorial * m.factorial ≤ (j + m).factorial := by
      have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right j m)
      rw [Nat.add_sub_cancel_left] at hch
      have hc : 1 ≤ (j + m).choose j := Nat.choose_pos (Nat.le_add_right j m)
      nlinarith
    have hfacR : (j.factorial : ℝ) * (m.factorial : ℝ) ≤ ((j + m).factorial : ℝ) := by
      exact_mod_cast hfac
    have hdiv : w ^ (j + 1 + m) / ((j + m).factorial : ℝ) ≤
        (w ^ j / (j.factorial : ℝ)) * (w ^ m / (m.factorial : ℝ)) * w := by
      have hf1 : (0 : ℝ) < (j + m).factorial := by positivity
      have hf2 : (0 : ℝ) < (j.factorial : ℝ) * (m.factorial : ℝ) := by positivity
      have hnum : w ^ (j + 1 + m) = w ^ j * w ^ m * w := by rw [pow_add, pow_add, pow_one]; ring
      rw [hnum]
      calc w ^ j * w ^ m * w / ((j + m).factorial : ℝ)
          ≤ w ^ j * w ^ m * w / ((j.factorial : ℝ) * (m.factorial : ℝ)) := by gcongr
        _ = (w ^ j / (j.factorial : ℝ)) * (w ^ m / (m.factorial : ℝ)) * w := by ring
    have hkc : |cKer w (j + 1 + m)| ≤
        (w ^ (j + 1 + m) / ((j + m).factorial : ℝ)) * (7 * ((j + m : ℝ) + 1) ^ 2) := by
      unfold cKer
      have hnz : j + 1 + m ≠ 0 := by omega
      have hsub : j + 1 + m - 1 = j + m := by omega
      simp only [hnz, ↓reduceIte, hsub]
      have halpha : |alphaW w| ≤ 2 := by
        obtain ⟨ha1, ha2⟩ := alphaW_bounds hw
        rw [abs_of_pos (by linarith)]
        linarith
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have ht1 : |(w ^ (j + 1 + m) / ((j + m).factorial : ℝ)) *
          (((j + m : ℕ) : ℝ) ^ 2 - alphaW w * ((j + 1 + m : ℕ) : ℝ))| ≤
          (w ^ (j + 1 + m) / ((j + m).factorial : ℝ)) *
            (((j + m : ℝ) + 1) ^ 2 + 2 * ((j + m : ℝ) + 1)) := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        gcongr
        calc |((j + m : ℕ) : ℝ) ^ 2 - alphaW w * ((j + 1 + m : ℕ) : ℝ)|
            ≤ |((j + m : ℕ) : ℝ) ^ 2| + |alphaW w * ((j + 1 + m : ℕ) : ℝ)| := abs_sub _ _
          _ ≤ ((j + m : ℝ) + 1) ^ 2 + 2 * ((j + m : ℝ) + 1) := by
              have hnn_jm1 : (0 : ℝ) ≤ ((j + 1 + m : ℕ) : ℝ) := Nat.cast_nonneg _
              rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_nonneg hnn_jm1]
              push_cast
              have h1 : ((j : ℝ) + m) ^ 2 ≤ ((j + m : ℝ) + 1) ^ 2 := by nlinarith
              have h2 : |alphaW w| * ((j : ℝ) + 1 + m) ≤ 2 * ((j + m : ℝ) + 1) := by
                nlinarith
              linarith
      have ht2 : |(if 2 ≤ j + 1 + m then w ^ (j + 1 + m) / (((j + 1 + m - 2).factorial : ℕ) : ℝ) else 0)| ≤
          (w ^ (j + 1 + m) / ((j + m).factorial : ℝ)) * ((j + m : ℝ) + 1) := by
        split_ifs with h2
        · rw [abs_of_nonneg (by positivity)]
          have hk1 : j + m = (j + 1 + m - 2) + 1 := by omega
          rw [hk1, Nat.factorial_succ, Nat.cast_mul]
          have hnz2 : ((j + 1 + m - 2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have heq : w ^ (j + 1 + m) / (((j + 1 + m - 2).factorial : ℕ) : ℝ) =
              (w ^ (j + 1 + m) / (((j + 1 + m - 2 + 1 : ℕ) : ℝ) *
                (((j + 1 + m - 2).factorial : ℕ) : ℝ))) * ((j + 1 + m - 2 + 1 : ℕ) : ℝ) := by
            field_simp [hnz2]
          rw [heq]
          gcongr
          have hle : j + 1 + m - 2 + 1 ≤ j + m + 1 := by omega
          have hleR : ((j + 1 + m - 2 + 1 : ℕ) : ℝ) ≤ (j + m : ℝ) + 1 := by exact_mod_cast hle
          exact hleR
        · simp; positivity
      have ht3 : |(if 3 ≤ j + 1 + m then 3 * w ^ (j + 1 + m) / (((j + 1 + m - 3).factorial : ℕ) : ℝ) else 0)| ≤
          (w ^ (j + 1 + m) / ((j + m).factorial : ℝ)) * (3 * ((j + m : ℝ) + 1) ^ 2) := by
        split_ifs with h3
        · rw [abs_of_nonneg (by positivity)]
          have hk2 : j + m = (j + 1 + m - 3) + 2 := by omega
          rw [hk2, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
          have hnz1 : ((j + 1 + m - 3 + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have hnz2 : ((j + 1 + m - 3 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have heq : 3 * w ^ (j + 1 + m) / (((j + 1 + m - 3).factorial : ℕ) : ℝ) =
              (w ^ (j + 1 + m) / (((j + 1 + m - 3 + 2 : ℕ) : ℝ) *
                (((j + 1 + m - 3 + 1 : ℕ) : ℝ) * (((j + 1 + m - 3).factorial : ℕ) : ℝ)))) *
                (3 * (((j + 1 + m - 3 + 2 : ℕ) : ℝ) * ((j + 1 + m - 3 + 1 : ℕ) : ℝ))) := by
            field_simp [hnz1, hnz2]
          rw [heq]
          gcongr
          have ha : ((j + 1 + m - 3 + 2 : ℕ) : ℝ) ≤ (j + m : ℝ) + 1 := by
            have : j + 1 + m - 3 + 2 ≤ j + m + 1 := by omega
            exact_mod_cast this
          have hb : ((j + 1 + m - 3 + 1 : ℕ) : ℝ) ≤ (j + m : ℝ) + 1 := by
            have : j + 1 + m - 3 + 1 ≤ j + m + 1 := by omega
            exact_mod_cast this
          nlinarith
        · simp; positivity
      have htri : |((w ^ (j + 1 + m) / ((j + m).factorial : ℝ)) *
          (((j + m : ℕ) : ℝ) ^ 2 - alphaW w * ((j + 1 + m : ℕ) : ℝ)) +
          (if 2 ≤ j + 1 + m then w ^ (j + 1 + m) / (((j + 1 + m - 2).factorial : ℕ) : ℝ) else 0)) +
          (if 3 ≤ j + 1 + m then 3 * w ^ (j + 1 + m) / (((j + 1 + m - 3).factorial : ℕ) : ℝ) else 0)| ≤
          |(w ^ (j + 1 + m) / ((j + m).factorial : ℝ)) *
          (((j + m : ℕ) : ℝ) ^ 2 - alphaW w * ((j + 1 + m : ℕ) : ℝ))| +
          |(if 2 ≤ j + 1 + m then w ^ (j + 1 + m) / (((j + 1 + m - 2).factorial : ℕ) : ℝ) else 0)| +
          |(if 3 ≤ j + 1 + m then 3 * w ^ (j + 1 + m) / (((j + 1 + m - 3).factorial : ℕ) : ℝ) else 0)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have h4 : (((j + m : ℝ) + 1) ^ 2 + 2 * ((j + m : ℝ) + 1)) + ((j + m : ℝ) + 1) +
          3 * ((j + m : ℝ) + 1) ^ 2 ≤ 7 * ((j + m : ℝ) + 1) ^ 2 := by
        have hx : 1 ≤ (j + m : ℝ) + 1 := by linarith
        have hdiff : 7 * ((j + m : ℝ) + 1) ^ 2 -
            ((((j + m : ℝ) + 1) ^ 2 + 2 * ((j + m : ℝ) + 1)) + ((j + m : ℝ) + 1) +
              3 * ((j + m : ℝ) + 1) ^ 2) =
            3 * ((j + m : ℝ) + 1) * (((j + m : ℝ) + 1) - 1) := by ring
        have hnn : 0 ≤ 3 * ((j + m : ℝ) + 1) * (((j + m : ℝ) + 1) - 1) := by
          have : 0 ≤ ((j + m : ℝ) + 1) - 1 := by linarith
          positivity
        linarith
      have hmul_le : (w ^ (j + 1 + m) / ((j + m).factorial : ℝ)) *
          ((((j + m : ℝ) + 1) ^ 2 + 2 * ((j + m : ℝ) + 1)) + ((j + m : ℝ) + 1) +
            3 * ((j + m : ℝ) + 1) ^ 2) ≤
          (w ^ (j + 1 + m) / ((j + m).factorial : ℝ)) * (7 * ((j + m : ℝ) + 1) ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      linarith
    have hjm : ((j + m : ℝ) + 1) ^ 2 ≤ ((j : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) ^ 2 := by
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have h1 : (j + m : ℝ) + 1 ≤ ((j : ℝ) + 1) * ((m : ℝ) + 1) := by
        linarith [mul_nonneg hj0 hm0]
      calc ((j + m : ℝ) + 1) ^ 2
          ≤ (((j : ℝ) + 1) * ((m : ℝ) + 1)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1 2
        _ = ((j : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) ^ 2 := by ring
    have h410 : (7 * ((j + m : ℝ) + 1) ^ 2) * w ≤
        (((j : ℝ) + 1) ^ 2 * 4 + 40) * (((m : ℝ) + 1) ^ 2 * 10 + 10) := by
      have hwle : w ≤ 1 := hw1.le
      calc (7 * ((j + m : ℝ) + 1) ^ 2) * w
          ≤ (7 * ((j + m : ℝ) + 1) ^ 2) * 1 := by gcongr
        _ ≤ 7 * (((j : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) ^ 2) := by linarith
        _ ≤ (((j : ℝ) + 1) ^ 2 * 4 + 40) * (((m : ℝ) + 1) ^ 2 * 10 + 10) := by
            have hdiff : (((j : ℝ) + 1) ^ 2 * 4 + 40) * (((m : ℝ) + 1) ^ 2 * 10 + 10) -
                7 * (((j : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) ^ 2) =
                33 * (((j : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) ^ 2) +
                40 * ((j : ℝ) + 1) ^ 2 + 400 * ((m : ℝ) + 1) ^ 2 + 400 := by ring
            have hnonneg : 0 ≤ 33 * (((j : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) ^ 2) +
                40 * ((j : ℝ) + 1) ^ 2 + 400 * ((m : ℝ) + 1) ^ 2 + 400 := by positivity
            linarith
    calc |cKer w (j + 1 + m)|
        ≤ (w ^ (j + 1 + m) / ((j + m).factorial : ℝ)) * (7 * ((j + m : ℝ) + 1) ^ 2) := hkc
      _ ≤ ((w ^ j / (j.factorial : ℝ)) * (w ^ m / (m.factorial : ℝ)) * w) *
            (7 * ((j + m : ℝ) + 1) ^ 2) := by gcongr
      _ = (w ^ j / (j.factorial : ℝ)) * (w ^ m / (m.factorial : ℝ)) *
            ((7 * ((j + m : ℝ) + 1) ^ 2) * w) := by ring
      _ ≤ (w ^ j / (j.factorial : ℝ)) * (w ^ m / (m.factorial : ℝ)) *
            ((((j : ℝ) + 1) ^ 2 * 4 + 40) * (((m : ℝ) + 1) ^ 2 * 10 + 10)) := by gcongr
      _ = (w ^ j / (j.factorial : ℝ) * (((j : ℝ) + 1) ^ 2 * 4 + 40)) *
            (w ^ m / (m.factorial : ℝ) * (((m : ℝ) + 1) ^ 2 * 10 + 10)) := by ring
  have htsum : ∑' m : ℕ, |cKer w (j + 1 + m)| ≤
      (w ^ j / (j.factorial : ℝ) * (((j : ℝ) + 1) ^ 2 * 4 + 40)) * Mm := by
    have hsm : Summable (fun m : ℕ =>
        (w ^ j / (j.factorial : ℝ) * (((j : ℝ) + 1) ^ 2 * 4 + 40)) *
          (w ^ m / (m.factorial : ℝ) * (((m : ℝ) + 1) ^ 2 * 10 + 10))) :=
      hpoly_sum.mul_left _
    have hle2 := hsa.tsum_le_tsum hcmaj hsm
    rwa [tsum_mul_left] at hle2
  exact hle1.trans htsum

/-! ## Factorial upper bounds and truncation of the Lagrange formula -/

lemma pow_div_exp_le_factorial (n : ℕ) : (n : ℝ) ^ n / Real.exp n ≤ (n.factorial : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (x := (n : ℝ)) (Nat.cast_nonneg n) (n + 1)
  have hle : (n : ℝ) ^ n / (n.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ => (n : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hle2 : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n := hle.trans hsum
  have hfac_pos : (0 : ℝ) < n.factorial := by positivity
  have hexp_pos : 0 < Real.exp n := Real.exp_pos _
  rw [div_le_iff₀ hexp_pos]
  rw [div_le_iff₀ hfac_pos] at hle2
  linarith

lemma factorial_le_exp_mul (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · simp [Real.exp_ne_zero]
    · have ih' := ih (by omega)
      have hn1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hn2 : (0 : ℝ) < (n + 2 : ℕ) := by positivity
      have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
      have hratio : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ Real.exp (-1 / ((n + 2 : ℕ) : ℝ)) := by
        have h := Real.add_one_le_exp (-1 / ((n + 2 : ℕ) : ℝ))
        have heq : -1 / ((n + 2 : ℕ) : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) := by
          push_cast
          field_simp [hn2.ne']
          ring
        linarith
      have hpow : (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) ^ (n + 2) ≤ (Real.exp 1)⁻¹ := by
        calc (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) ^ (n + 2)
            ≤ (Real.exp (-1 / ((n + 2 : ℕ) : ℝ))) ^ (n + 2) :=
              pow_le_pow_left₀ (by positivity) hratio (n + 2)
          _ = Real.exp (((n + 2 : ℕ) : ℝ) * (-1 / ((n + 2 : ℕ) : ℝ))) := by
              rw [← Real.exp_nat_mul]
          _ = Real.exp (-1) := by
              congr 1
              field_simp [hn2.ne']
          _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      have hkey : Real.exp 1 * ((n + 1 : ℕ) : ℝ) ^ (n + 2) ≤ ((n + 2 : ℕ) : ℝ) ^ (n + 2) := by
        rw [div_pow, div_le_iff₀ (pow_pos hn2 (n + 2))] at hpow
        have hpow2 : Real.exp 1 * ((n + 1 : ℕ) : ℝ) ^ (n + 2) ≤
            Real.exp 1 * ((Real.exp 1)⁻¹ * ((n + 2 : ℕ) : ℝ) ^ (n + 2)) :=
          mul_le_mul_of_nonneg_left hpow hexp1.le
        rwa [← mul_assoc, mul_inv_cancel₀ hexp1.ne', one_mul] at hpow2
      calc (((n + 2).factorial : ℕ) : ℝ)
          = ((n + 2 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
        _ ≤ ((n + 2 : ℕ) : ℝ) * (Real.exp 1 * ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) / Real.exp 1) ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left ih' hn2.le
        _ = ((n + 2 : ℕ) : ℝ) * (Real.exp 1 * ((n + 1 : ℕ) : ℝ) ^ (n + 2)) / (Real.exp 1) ^ (n + 1) := by
            rw [div_pow]
            ring
        _ ≤ ((n + 2 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) ^ (n + 2) / (Real.exp 1) ^ (n + 1) := by
            gcongr
        _ = Real.exp 1 * ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) / Real.exp 1) ^ (n + 2) := by
            rw [div_pow, pow_succ (Real.exp 1) (n + 1)]
            field_simp [hexp1.ne']

lemma sum_choose_mul_pow_le {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S < 1) :
    ∀ (m k : ℕ), 1 ≤ m →
      ∑ s ∈ Finset.range (k + 1), (Nat.choose (m - 1 + s) s : ℝ) * S ^ s ≤ ((1 - S) ^ m)⁻¹ := by
  have hgeom_le : ∀ k : ℕ, ∑ j ∈ Finset.range (k + 1), S ^ j ≤ (1 - S)⁻¹ := by
    intro k
    have hg : (1 - S) * ∑ j ∈ Finset.range (k + 1), S ^ j = 1 - S ^ (k + 1) := by
      induction k with
      | zero => simp
      | succ k ihk => rw [Finset.sum_range_succ, mul_add, ihk]; ring
    have h1S : 0 < 1 - S := by linarith
    rw [inv_eq_one_div, le_div_iff₀ h1S]
    linarith [pow_nonneg hS0 (k + 1)]
  intro m
  induction m with
  | zero => intro _ hm; omega
  | succ m ih =>
    intro k _
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simp only [Nat.reduceSub, zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_one]
      exact hgeom_le k
    · simp only [Nat.add_sub_cancel]
      have hid : ∀ s : ℕ, (Nat.choose (m + s) s : ℝ) =
          ∑ a ∈ Finset.range (s + 1), (Nat.choose (m - 1 + a) a : ℝ) := by
        intro s
        have hhs : (∑ a ∈ Finset.range (s + 1), (Nat.choose (a + (m - 1)) (m - 1) : ℝ)) =
            (Nat.choose (s + (m - 1) + 1) ((m - 1) + 1) : ℝ) := by
          exact_mod_cast Nat.sum_range_add_choose s (m - 1)
        have hm1 : (m - 1) + 1 = m := by omega
        have hms : s + (m - 1) + 1 = m + s := by omega
        rw [hm1, hms] at hhs
        calc (Nat.choose (m + s) s : ℝ)
            = (Nat.choose (m + s) m : ℝ) := by
              congr 1; exact Nat.choose_symm_add.symm
          _ = ∑ a ∈ Finset.range (s + 1), (Nat.choose (a + (m - 1)) (m - 1) : ℝ) := hhs.symm
          _ = ∑ a ∈ Finset.range (s + 1), (Nat.choose (m - 1 + a) a : ℝ) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [add_comm a (m - 1), Nat.choose_symm_add]
      calc ∑ s ∈ Finset.range (k + 1), (Nat.choose (m + s) s : ℝ) * S ^ s
          = ∑ s ∈ Finset.range (k + 1),
              (∑ a ∈ Finset.range (s + 1), (Nat.choose (m - 1 + a) a : ℝ)) * S ^ s := by
            refine Finset.sum_congr rfl fun s _ => by rw [hid s]
        _ = ∑ s ∈ Finset.range (k + 1),
              ∑ a ∈ Finset.range (k + 1),
                (if a ≤ s then (Nat.choose (m - 1 + a) a : ℝ) * S ^ s else 0) := by
            refine Finset.sum_congr rfl fun s hs => ?_
            have hs' : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
            rw [Finset.sum_mul, ← Finset.sum_filter]
            have hflt : Finset.filter (fun a => a ≤ s) (Finset.range (k + 1)) = Finset.range (s + 1) := by
              ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [hflt]
        _ = ∑ a ∈ Finset.range (k + 1),
              ∑ s ∈ Finset.range (k + 1),
                (if a ≤ s then (Nat.choose (m - 1 + a) a : ℝ) * S ^ s else 0) := Finset.sum_comm
        _ ≤ ∑ a ∈ Finset.range (k + 1),
              (Nat.choose (m - 1 + a) a : ℝ) * S ^ a * (1 - S)⁻¹ := by
            refine Finset.sum_le_sum fun a _ => ?_
            have hsub : ∑ s ∈ Finset.range (k + 1),
                  (if a ≤ s then (Nat.choose (m - 1 + a) a : ℝ) * S ^ s else 0) ≤
                (Nat.choose (m - 1 + a) a : ℝ) * S ^ a * ∑ j ∈ Finset.range (k + 1), S ^ j := by
              rw [Finset.mul_sum]
              have hflt : ∑ s ∈ Finset.range (k + 1),
                    (if a ≤ s then (Nat.choose (m - 1 + a) a : ℝ) * S ^ s else 0) =
                  ∑ j ∈ Finset.range (k + 1 - a), (Nat.choose (m - 1 + a) a : ℝ) * S ^ (a + j) := by
                rw [← Finset.sum_filter]
                refine Finset.sum_bij (fun s _ => s - a) ?_ ?_ ?_ ?_
                · intro s hs
                  simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
                  omega
                · intro s1 hs1 s2 hs2 heq
                  simp only [Finset.mem_filter, Finset.mem_range] at hs1 hs2
                  omega
                · intro j hj
                  simp only [Finset.mem_range] at hj
                  refine ⟨a + j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
                · intro s hs
                  simp only [Finset.mem_filter, Finset.mem_range] at hs
                  rw [Nat.add_sub_of_le hs.2]
              rw [hflt]
              have hsub_rng : Finset.range (k + 1 - a) ⊆ Finset.range (k + 1) :=
                Finset.range_mono (by omega)
              calc ∑ j ∈ Finset.range (k + 1 - a), (Nat.choose (m - 1 + a) a : ℝ) * S ^ (a + j)
                  = ∑ j ∈ Finset.range (k + 1 - a), (Nat.choose (m - 1 + a) a : ℝ) * S ^ a * S ^ j := by
                    refine Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
                _ ≤ ∑ j ∈ Finset.range (k + 1), (Nat.choose (m - 1 + a) a : ℝ) * S ^ a * S ^ j :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub_rng fun _ _ _ => by positivity
            exact hsub.trans (mul_le_mul_of_nonneg_left (hgeom_le k) (by positivity))
        _ = (∑ a ∈ Finset.range (k + 1), (Nat.choose (m - 1 + a) a : ℝ) * S ^ a) * (1 - S)⁻¹ := by
            rw [Finset.sum_mul]
        _ ≤ ((1 - S) ^ m)⁻¹ * (1 - S)⁻¹ :=
            mul_le_mul_of_nonneg_right (ih k hm_pos) (inv_nonneg.mpr (by linarith))
        _ = ((1 - S) ^ (m + 1))⁻¹ := by
            rw [pow_succ, mul_inv]

lemma coeff_pow_mul_pow_le {P : PowerSeries ℚ} (hP : ∀ k, 0 ≤ P.coeff k) {t : ℝ} (ht : 0 ≤ t)
    (N : ℕ) : ∀ s : ℕ,
      ∑ k ∈ Finset.range (N + 1), ((P ^ s).coeff k : ℝ) * t ^ k ≤
        (∑ j ∈ Finset.range (N + 1), (P.coeff j : ℝ) * t ^ j) ^ s
  | 0 => by
    simp only [pow_zero, coeff_one]
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, Rat.cast_one, pow_zero, mul_one, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, Rat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, le_refl]
  | s + 1 => by
    have ih := coeff_pow_mul_pow_le hP ht N s
    have hP_nn : ∀ k, 0 ≤ (P.coeff k : ℝ) := fun k => by exact_mod_cast hP k
    have hPs_nn : ∀ k, 0 ≤ ((P ^ s).coeff k : ℝ) := by
      clear ih
      induction s with
      | zero => intro k; simp [coeff_one]; split_ifs <;> norm_num
      | succ s ihs =>
        intro k
        rw [pow_succ, coeff_mul_eq_range]
        push_cast
        exact Finset.sum_nonneg fun i _ => mul_nonneg (ihs i) (hP_nn (k - i))
    calc ∑ k ∈ Finset.range (N + 1), ((P ^ (s + 1)).coeff k : ℝ) * t ^ k
        = ∑ k ∈ Finset.range (N + 1),
            (∑ i ∈ Finset.range (k + 1), ((P ^ s).coeff i : ℝ) * (P.coeff (k - i) : ℝ)) * t ^ k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [pow_succ, coeff_mul_eq_range]
          push_cast
          rfl
      _ = ∑ k ∈ Finset.range (N + 1),
            ∑ i ∈ Finset.range (N + 1),
              (if i ≤ k then ((P ^ s).coeff i : ℝ) * t ^ i * ((P.coeff (k - i) : ℝ) * t ^ (k - i)) else 0) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [Finset.sum_mul, ← Finset.sum_filter]
          have hflt : Finset.filter (fun i => i ≤ k) (Finset.range (N + 1)) = Finset.range (k + 1) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hflt]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow : t ^ k = t ^ i * t ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le hi']
          rw [hpow]
          ring
      _ = ∑ i ∈ Finset.range (N + 1),
            ∑ k ∈ Finset.range (N + 1),
              (if i ≤ k then ((P ^ s).coeff i : ℝ) * t ^ i * ((P.coeff (k - i) : ℝ) * t ^ (k - i)) else 0) :=
          Finset.sum_comm
      _ ≤ ∑ i ∈ Finset.range (N + 1),
            ((P ^ s).coeff i : ℝ) * t ^ i * (∑ j ∈ Finset.range (N + 1), (P.coeff j : ℝ) * t ^ j) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_filter]
          have hbij : ∑ k ∈ Finset.filter (fun k => i ≤ k) (Finset.range (N + 1)),
                ((P ^ s).coeff i : ℝ) * t ^ i * ((P.coeff (k - i) : ℝ) * t ^ (k - i)) =
              ∑ j ∈ Finset.range (N + 1 - i),
                ((P ^ s).coeff i : ℝ) * t ^ i * ((P.coeff j : ℝ) * t ^ j) := by
            refine Finset.sum_bij (fun k _ => k - i) ?_ ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
            · intro k1 hk1 k2 hk2 heq
              simp only [Finset.mem_filter, Finset.mem_range] at hk1 hk2; omega
            · intro j hj; simp only [Finset.mem_range] at hj
              refine ⟨i + j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
            · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk; rfl
          rw [hbij]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ =>
            mul_nonneg (mul_nonneg (hPs_nn i) (pow_nonneg ht i)) (mul_nonneg (hP_nn _) (pow_nonneg ht _))
      _ = (∑ i ∈ Finset.range (N + 1), ((P ^ s).coeff i : ℝ) * t ^ i) *
            (∑ j ∈ Finset.range (N + 1), (P.coeff j : ℝ) * t ^ j) := by
          rw [Finset.sum_mul]
      _ ≤ (∑ j ∈ Finset.range (N + 1), (P.coeff j : ℝ) * t ^ j) ^ s *
            (∑ j ∈ Finset.range (N + 1), (P.coeff j : ℝ) * t ^ j) :=
          mul_le_mul_of_nonneg_right ih (Finset.sum_nonneg fun j _ => mul_nonneg (hP_nn j) (pow_nonneg ht j))
      _ = (∑ j ∈ Finset.range (N + 1), (P.coeff j : ℝ) * t ^ j) ^ (s + 1) := by
          rw [pow_succ]

lemma coeff_pow_mul_pow_single_le {P : PowerSeries ℚ} (hP : ∀ k, 0 ≤ P.coeff k) {t : ℝ} (ht : 0 ≤ t)
    {k N : ℕ} (hkN : k ≤ N) (s : ℕ) :
    ((P ^ s).coeff k : ℝ) * t ^ k ≤ (∑ j ∈ Finset.range (N + 1), (P.coeff j : ℝ) * t ^ j) ^ s := by
  have hPs_nn : ∀ m : ℕ, 0 ≤ ((P ^ s).coeff m : ℝ) := by
    induction s with
    | zero => intro m; simp [coeff_one]; split_ifs <;> norm_num
    | succ s ihs =>
      intro m
      rw [pow_succ, coeff_mul_eq_range]; push_cast
      exact Finset.sum_nonneg fun i _ => mul_nonneg (ihs i) (by exact_mod_cast hP (m - i))
  have hsingle : ((P ^ s).coeff k : ℝ) * t ^ k ≤
      ∑ i ∈ Finset.range (N + 1), ((P ^ s).coeff i : ℝ) * t ^ i :=
    Finset.single_le_sum (f := fun i : ℕ => ((P ^ s).coeff i : ℝ) * t ^ i)
      (fun i _ => mul_nonneg (hPs_nn i) (pow_nonneg ht i))
      (Finset.mem_range.mpr (by omega))
  exact hsingle.trans (coeff_pow_mul_pow_le hP ht N s)

lemma catalan_factorial_eq (m : ℕ) :
    (catalan m : ℝ) * ((m + 1).factorial : ℝ) * (m.factorial : ℝ) = ((2 * m).factorial : ℝ) := by
  have hdiv : (m + 1) * catalan m = (2 * m).choose m := by
    rw [catalan_eq_centralBinom_div, Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom m),
      Nat.centralBinom_eq_two_mul_choose]
  have hch : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left m (by norm_num : 0 < 2))
    rw [show 2 * m - m = m by omega] at h
    exact h
  have hnat : catalan m * (m + 1).factorial * m.factorial = (2 * m).factorial := by
    calc catalan m * (m + 1).factorial * m.factorial
        = ((m + 1) * catalan m) * m.factorial * m.factorial := by
          rw [Nat.factorial_succ]; ring
      _ = (2 * m).choose m * m.factorial * m.factorial := by rw [hdiv]
      _ = (2 * m).factorial := hch
  exact_mod_cast hnat

lemma coeff_A_nonneg {A : PowerSeries ℚ} (hA : IsSol A) (n : ℕ) : 0 ≤ A.coeff n := by
  rcases n with _ | n
  · rw [hA.1]
  · exact (coeff_A_pos hA (n + 1) (by omega)).le

lemma H_coeff_nonneg {A : PowerSeries ℚ} (hA : IsSol A) (j : ℕ) : 0 ≤ (H_ps A).coeff j := by
  rcases j with _ | j
  · rw [H_coeff_zero hA]
  · rw [H_coeff_eq_sum hA (by omega)]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (coeff_A_nonneg hA i))
      (coeff_A_nonneg hA _)

lemma coeff_A_catalan_bound {A : PowerSeries ℚ} (hA : IsSol A) :
    ∀ n ≥ 1, aR A n ≤ (((2 * n - 2).factorial : ℝ) / (n.factorial : ℝ)) * 5 ^ (n - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · simp only [aR, hA.2.1, Rat.cast_one, Nat.mul_one, Nat.sub_self, Nat.factorial_zero,
        Nat.cast_one, Nat.factorial_one, div_one, pow_zero, mul_one, le_refl]
    · have hH_bd : ∀ j ∈ Finset.Icc 1 (n - 1),
          ((H_ps A).coeff j : ℝ) ≤ (((2 * j).factorial : ℝ) / (2 * (j : ℝ) * (j.factorial : ℝ))) * 5 ^ (j - 1) := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjn : j ≤ n - 1 := (Finset.mem_Icc.mp hj).2
        have hsym := H_coeff_symm hA hj1
        have hsymR : ((H_ps A).coeff j : ℝ) =
            ((j + 1 : ℕ) : ℝ) / 2 * ∑ i ∈ Finset.Icc 1 j, aR A i * aR A (j + 1 - i) := by
          have := congr_arg (Rat.cast : ℚ → ℝ) hsym
          push_cast at this ⊢
          exact this
        rw [hsymR]
        have hsum_le : ∑ i ∈ Finset.Icc 1 j, aR A i * aR A (j + 1 - i) ≤
            ((j - 1).factorial : ℝ) * (catalan j : ℝ) * 5 ^ (j - 1) := by
          have hterm : ∀ i ∈ Finset.Icc 1 j,
              aR A i * aR A (j + 1 - i) ≤
                ((j - 1).factorial : ℝ) * ((catalan (i - 1) : ℝ) * (catalan (j - i) : ℝ)) * 5 ^ (j - 1) := by
            intro i hi
            have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
            have hij : i ≤ j := (Finset.mem_Icc.mp hi).2
            have hi_lt : i < n := by omega
            have hji_lt : j + 1 - i < n := by omega
            have hji1 : 1 ≤ j + 1 - i := by omega
            have ha1 := ih i hi_lt hi1
            have ha2 := ih (j + 1 - i) hji_lt hji1
            have ha1_nn : 0 ≤ aR A i := (aR_pos hA hi1).le
            have ha2_nn : 0 ≤ aR A (j + 1 - i) := (aR_pos hA hji1).le
            have hcat1 : (((2 * i - 2).factorial : ℝ) / (i.factorial : ℝ)) =
                (catalan (i - 1) : ℝ) * ((i - 1).factorial : ℝ) := by
              have hc := catalan_factorial_eq (i - 1)
              have hi_eq1 : 2 * (i - 1) = 2 * i - 2 := by omega
              have hi_eq2 : (i - 1) + 1 = i := by omega
              rw [hi_eq1, hi_eq2] at hc
              have hfac_ne : (i.factorial : ℝ) ≠ 0 := by positivity
              rw [div_eq_iff hfac_ne]
              linarith
            have hcat2 : (((2 * (j + 1 - i) - 2).factorial : ℝ) / ((j + 1 - i).factorial : ℝ)) =
                (catalan (j - i) : ℝ) * ((j - i).factorial : ℝ) := by
              have hc := catalan_factorial_eq (j - i)
              have hji_eq1 : 2 * (j - i) = 2 * (j + 1 - i) - 2 := by omega
              have hji_eq2 : (j - i) + 1 = j + 1 - i := by omega
              rw [hji_eq1, hji_eq2] at hc
              have hfac_ne : ((j + 1 - i).factorial : ℝ) ≠ 0 := by positivity
              rw [div_eq_iff hfac_ne]
              linarith
            have hfac_le : ((i - 1).factorial : ℝ) * ((j - i).factorial : ℝ) ≤ ((j - 1).factorial : ℝ) := by
              have hch := Nat.choose_mul_factorial_mul_factorial (show i - 1 ≤ j - 1 by omega)
              have hsub : j - 1 - (i - 1) = j - i := by omega
              rw [hsub] at hch
              have hc1 : 1 ≤ (j - 1).choose (i - 1) := Nat.choose_pos (by omega)
              exact_mod_cast (by nlinarith : (i - 1).factorial * (j - i).factorial ≤ (j - 1).factorial)
            have hpow_eq : (5 : ℝ) ^ (i - 1) * (5 : ℝ) ^ (j + 1 - i - 1) = (5 : ℝ) ^ (j - 1) := by
              rw [← pow_add]
              congr 1; omega
            calc aR A i * aR A (j + 1 - i)
                ≤ ((((2 * i - 2).factorial : ℝ) / (i.factorial : ℝ)) * 5 ^ (i - 1)) *
                    ((((2 * (j + 1 - i) - 2).factorial : ℝ) / ((j + 1 - i).factorial : ℝ)) * 5 ^ (j + 1 - i - 1)) :=
                  mul_le_mul ha1 ha2 ha2_nn (by positivity)
              _ = ((catalan (i - 1) : ℝ) * (catalan (j - i) : ℝ)) *
                    (((i - 1).factorial : ℝ) * ((j - i).factorial : ℝ)) * 5 ^ (j - 1) := by
                  rw [hcat1, hcat2]
                  calc ((catalan (i - 1) : ℝ) * ((i - 1).factorial : ℝ) * 5 ^ (i - 1)) *
                        ((catalan (j - i) : ℝ) * ((j - i).factorial : ℝ) * 5 ^ (j + 1 - i - 1))
                      = ((catalan (i - 1) : ℝ) * (catalan (j - i) : ℝ)) *
                          (((i - 1).factorial : ℝ) * ((j - i).factorial : ℝ)) *
                          (5 ^ (i - 1) * 5 ^ (j + 1 - i - 1)) := by ring
                    _ = _ := by rw [hpow_eq]
              _ ≤ ((catalan (i - 1) : ℝ) * (catalan (j - i) : ℝ)) * ((j - 1).factorial : ℝ) * 5 ^ (j - 1) := by
                  gcongr
              _ = ((j - 1).factorial : ℝ) * ((catalan (i - 1) : ℝ) * (catalan (j - i) : ℝ)) * 5 ^ (j - 1) := by ring
          have hcat_sum : (∑ i ∈ Finset.Icc 1 j, (catalan (i - 1) : ℝ) * (catalan (j - i) : ℝ)) =
              (catalan j : ℝ) := by
            have hj_succ : j = (j - 1) + 1 := by omega
            have hsucc : catalan ((j - 1) + 1) =
                ∑ i : Fin ((j - 1) + 1), catalan i * catalan ((j - 1) - i) := catalan_succ (j - 1)
            have hfin : (∑ i : Fin ((j - 1) + 1), catalan i * catalan ((j - 1) - i)) =
                ∑ m ∈ Finset.range ((j - 1) + 1), catalan m * catalan ((j - 1) - m) :=
              Fin.sum_univ_eq_sum_range (fun m : ℕ => catalan m * catalan ((j - 1) - m)) ((j - 1) + 1)
            rw [hfin] at hsucc
            rw [← hj_succ] at hsucc
            have hIcc : Finset.Icc 1 j = Finset.image (fun m => m + 1) (Finset.range j) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
              constructor
              · intro ⟨ha, hb⟩; exact ⟨x - 1, by omega, by omega⟩
              · rintro ⟨m, hm, rfl⟩; omega
            have hnat : ∑ i ∈ Finset.Icc 1 j, catalan (i - 1) * catalan (j - i) = catalan j := by
              rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
              calc ∑ m ∈ Finset.range j, catalan (m + 1 - 1) * catalan (j - (m + 1))
                  = ∑ m ∈ Finset.range j, catalan m * catalan (j - 1 - m) := by
                    refine Finset.sum_congr rfl fun m _ => ?_
                    rw [Nat.add_sub_cancel, show j - (m + 1) = j - 1 - m by omega]
                _ = catalan j := hsucc.symm
            exact_mod_cast hnat
          calc ∑ i ∈ Finset.Icc 1 j, aR A i * aR A (j + 1 - i)
              ≤ ∑ i ∈ Finset.Icc 1 j,
                  ((j - 1).factorial : ℝ) * ((catalan (i - 1) : ℝ) * (catalan (j - i) : ℝ)) * 5 ^ (j - 1) :=
                Finset.sum_le_sum hterm
            _ = ((j - 1).factorial : ℝ) *
                  (∑ i ∈ Finset.Icc 1 j, (catalan (i - 1) : ℝ) * (catalan (j - i) : ℝ)) * 5 ^ (j - 1) := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
            _ = ((j - 1).factorial : ℝ) * (catalan j : ℝ) * 5 ^ (j - 1) := by rw [hcat_sum]
        have hc_eq : ((j + 1 : ℕ) : ℝ) / 2 * (((j - 1).factorial : ℝ) * (catalan j : ℝ)) =
            ((2 * j).factorial : ℝ) / (2 * (j : ℝ) * (j.factorial : ℝ)) := by
          have hc := catalan_factorial_eq j
          have hj_eq : j = (j - 1) + 1 := by omega
          have hfacj : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
            conv_lhs => rw [hj_eq, Nat.factorial_succ, Nat.cast_mul]
            rw [← hj_eq]
          have hfacj1 : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
          have hne1 : (j : ℝ) ≠ 0 := by positivity
          have hne2 : (j.factorial : ℝ) ≠ 0 := by positivity
          have hne3 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [hfacj1] at hc
          calc ((j + 1 : ℕ) : ℝ) / 2 * (((j - 1).factorial : ℝ) * (catalan j : ℝ))
              = ((j + 1 : ℕ) : ℝ) * ((j : ℝ) * ((j - 1).factorial : ℝ)) * (catalan j : ℝ) / (2 * (j : ℝ)) := by
                field_simp [hne1]
            _ = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) * (catalan j : ℝ) / (2 * (j : ℝ)) := by
                rw [← hfacj]
            _ = ((catalan j : ℝ) * (((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ)) * (j.factorial : ℝ)) /
                  (2 * (j : ℝ) * (j.factorial : ℝ)) := by
                field_simp [hne1, hne2]
            _ = ((2 * j).factorial : ℝ) / (2 * (j : ℝ) * (j.factorial : ℝ)) := by rw [hc]
        calc ((j + 1 : ℕ) : ℝ) / 2 * ∑ i ∈ Finset.Icc 1 j, aR A i * aR A (j + 1 - i)
            ≤ ((j + 1 : ℕ) : ℝ) / 2 * (((j - 1).factorial : ℝ) * (catalan j : ℝ) * 5 ^ (j - 1)) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = (((j + 1 : ℕ) : ℝ) / 2 * (((j - 1).factorial : ℝ) * (catalan j : ℝ))) * 5 ^ (j - 1) := by ring
          _ = (((2 * j).factorial : ℝ) / (2 * (j : ℝ) * (j.factorial : ℝ))) * 5 ^ (j - 1) := by rw [hc_eq]
      have hV_bd : ∀ k < n,
          ((V_ps A ^ n).coeff k : ℝ) ≤ (((n + k - 1).factorial : ℝ) / ((n - 1).factorial : ℝ)) * 5 ^ k := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ihk =>
          intro hkn
          rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk1
          · have hv0 : (V_ps A ^ n).coeff 0 = 1 := by
              have hn_eq : n = (n - 1) + 1 := by omega
              rw [hn_eq, V_pow_coeff hA (n - 1) 0, Finset.sum_range_one]
              simp
            simp [hv0, div_self (by positivity : ((n - 1).factorial : ℝ) ≠ 0)]
          · have hrec := coeff_V_pow_recurrence hA (by omega : 1 ≤ n) hk1
            have hrecR : (k : ℝ) * ((V_ps A ^ n).coeff k : ℝ) =
                ∑ j ∈ Finset.Icc 1 k,
                  ((n * j + (k - j) : ℕ) : ℝ) * ((H_ps A).coeff j : ℝ) * ((V_ps A ^ n).coeff (k - j) : ℝ) := by
              have := congr_arg (Rat.cast : ℚ → ℝ) hrec
              push_cast at this ⊢
              exact this
            let N : ℕ := n + k - 1
            have hN_ge_2k : 2 * k ≤ N := by omega
            have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
            let t : ℕ → ℝ := fun j => ((2 * j).factorial * (N - j).factorial : ℝ) / (j.factorial * N.factorial)
            have ht_le_one : ∀ j ∈ Finset.Icc 1 k, t j ≤ 1 := by
              intro j hj
              have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
              have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
              dsimp [t]
              have hden_pos : (0 : ℝ) < (j.factorial : ℝ) * (N.factorial : ℝ) := by positivity
              rw [div_le_one hden_pos]
              have hprod : (2 * j).factorial * (N - j).factorial ≤ j.factorial * N.factorial := by
                have h2jN : 2 * j ≤ N := by omega
                clear hrec hrecR hH_bd ihk
                have haux : ∀ m ≤ j, (j + m).factorial * (N - j).factorial ≤ (N - j + m).factorial * j.factorial := by
                  intro m hm
                  induction m with
                  | zero => simp [Nat.mul_comm]
                  | succ m ihm =>
                    have ih' := ihm (by omega)
                    have h1 : (j + (m + 1)).factorial = (j + m + 1) * (j + m).factorial := by
                      rw [show j + (m + 1) = (j + m) + 1 by omega, Nat.factorial_succ]
                    have h2 : (N - j + (m + 1)).factorial = (N - j + m + 1) * (N - j + m).factorial := by
                      rw [show N - j + (m + 1) = (N - j + m) + 1 by omega, Nat.factorial_succ]
                    have hle_mul : j + m + 1 ≤ N - j + m + 1 := by omega
                    calc (j + (m + 1)).factorial * (N - j).factorial
                        = (j + m + 1) * ((j + m).factorial * (N - j).factorial) := by rw [h1]; ring
                      _ ≤ (N - j + m + 1) * ((N - j + m).factorial * j.factorial) := Nat.mul_le_mul hle_mul ih'
                      _ = (N - j + (m + 1)).factorial * j.factorial := by rw [h2]; ring
                have hres := haux j le_rfl
                rwa [show j + j = 2 * j by omega, show N - j + j = N by omega, mul_comm (N.factorial)] at hres
              exact_mod_cast hprod
            have ht_small : ∀ j ∈ Finset.Icc 1 k, 3 * j ≤ N + 1 → t j ≤ 4 / (N : ℝ) := by
              intro j hj h3j
              have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
              have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
              rcases eq_or_lt_of_le hj1 with rfl | hj2
              · dsimp [t]
                have hN1 : N = (N - 1) + 1 := by omega
                have hfacN : (N.factorial : ℝ) = (N : ℝ) * ((N - 1).factorial : ℝ) := by
                  conv_lhs => rw [hN1, Nat.factorial_succ]
                  push_cast
                  rw [show ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) by exact_mod_cast hN1.symm]
                rw [hfacN]
                simp [Nat.factorial]
                have hne1 : ((N - 1).factorial : ℝ) ≠ 0 := by positivity
                have hne2 : (N : ℝ) ≠ 0 := hN_pos.ne'
                have heq : (2 : ℝ) * ((N - 1).factorial : ℝ) / ((N : ℝ) * ((N - 1).factorial : ℝ)) = 2 / (N : ℝ) := by
                  field_simp [hne1, hne2]
                rw [heq]
                exact div_le_div_of_nonneg_right (by norm_num) hN_pos.le
              · rcases eq_or_lt_of_le (show 2 ≤ j by omega) with rfl | hj3
                · have hN5 : 5 ≤ N := by omega
                  dsimp [t]
                  have hN2 : N = (N - 2) + 2 := by omega
                  have hfacN : (N.factorial : ℝ) = (N : ℝ) * ((N - 1 : ℕ) : ℝ) * ((N - 2).factorial : ℝ) := by
                    conv_lhs => rw [hN2, Nat.factorial_succ, Nat.factorial_succ]
                    push_cast
                    have ha : ((N - 2 : ℕ) : ℝ) + 1 + 1 = (N : ℝ) := by exact_mod_cast (show N - 2 + 1 + 1 = N by omega)
                    have hb : ((N - 2 : ℕ) : ℝ) + 1 = ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show N - 2 + 1 = N - 1 by omega)
                    rw [ha, hb]
                    ring
                  rw [hfacN]
                  norm_num [Nat.factorial]
                  have hne1 : ((N - 2).factorial : ℝ) ≠ 0 := by positivity
                  have hne2 : (N : ℝ) ≠ 0 := hN_pos.ne'
                  have hne3 : ((N - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N - 1 ≠ 0 by omega)
                  have heq : 24 * ((N - 2).factorial : ℝ) / (2 * ((N : ℝ) * ((N - 1 : ℕ) : ℝ) * ((N - 2).factorial : ℝ))) =
                      12 / ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) := by
                    field_simp [hne1, hne2, hne3]
                    ring
                  rw [heq, div_le_div_iff₀ (by positivity) hN_pos]
                  have hN1_ge4 : (4 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ N - 1 by omega)
                  nlinarith
                · have hN8 : 8 ≤ N := by omega
                  have hratio : ((2 * j).factorial * (N - j).factorial : ℝ) / (j.factorial * N.factorial) ≤
                      (2 * (j : ℝ) / (N : ℝ)) * (3 / 4 : ℝ) ^ (j - 1) := by
                    have hchain : ∀ m ≤ j,
                        ((2 * j).factorial : ℝ) * ((N - m).factorial : ℝ) ≤
                          (∏ i ∈ Finset.range m, (((2 * j - i : ℕ) : ℝ) / ((N - i : ℕ) : ℝ))) *
                            (((2 * j - m).factorial : ℝ) * (N.factorial : ℝ)) := by
                      intro m hm
                      induction m with
                      | zero => simp
                      | succ m ihm =>
                        have ih' := ihm (by omega)
                        have hm_lt_N : m < N := by omega
                        have hNm : N - m = (N - (m + 1)) + 1 := by omega
                        have hfacN : ((N - m).factorial : ℝ) = ((N - m : ℕ) : ℝ) * ((N - (m + 1)).factorial : ℝ) := by
                          conv_lhs => rw [hNm, Nat.factorial_succ]
                          push_cast
                          rw [show ((N - (m + 1) : ℕ) : ℝ) + 1 = ((N - m : ℕ) : ℝ) by exact_mod_cast hNm.symm]
                        have h2jm : 2 * j - m = (2 * j - (m + 1)) + 1 := by omega
                        have hfac2j : ((2 * j - m).factorial : ℝ) =
                            ((2 * j - m : ℕ) : ℝ) * ((2 * j - (m + 1)).factorial : ℝ) := by
                          conv_lhs => rw [h2jm, Nat.factorial_succ]
                          push_cast
                          rw [show ((2 * j - (m + 1) : ℕ) : ℝ) + 1 = ((2 * j - m : ℕ) : ℝ) by exact_mod_cast h2jm.symm]
                        have hneN : ((N - m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N - m ≠ 0 by omega)
                        have hposN : (0 : ℝ) < ((N - m : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - m by omega)
                        have hstep : ((2 * j).factorial : ℝ) * ((N - (m + 1)).factorial : ℝ) ≤
                            (((2 * j - m : ℕ) : ℝ) / ((N - m : ℕ) : ℝ)) *
                              ((∏ i ∈ Finset.range m, (((2 * j - i : ℕ) : ℝ) / ((N - i : ℕ) : ℝ))) *
                                (((2 * j - (m + 1)).factorial : ℝ) * (N.factorial : ℝ))) := by
                          have h1 : ((2 * j).factorial : ℝ) * ((N - m : ℕ) : ℝ) * ((N - (m + 1)).factorial : ℝ) =
                              ((2 * j).factorial : ℝ) * ((N - m).factorial : ℝ) := by rw [hfacN]; ring
                          have hmul_le : ((2 * j).factorial : ℝ) * ((N - m).factorial : ℝ) ≤
                              (∏ i ∈ Finset.range m, (((2 * j - i : ℕ) : ℝ) / ((N - i : ℕ) : ℝ))) *
                                (((2 * j - m : ℕ) : ℝ) * ((2 * j - (m + 1)).factorial : ℝ) * (N.factorial : ℝ)) := by
                            rw [← hfac2j]
                            calc ((2 * j).factorial : ℝ) * ((N - m).factorial : ℝ)
                                ≤ (∏ i ∈ Finset.range m, (((2 * j - i : ℕ) : ℝ) / ((N - i : ℕ) : ℝ))) *
                                    (((2 * j - m).factorial : ℝ) * (N.factorial : ℝ)) := ih'
                              _ = _ := by ring
                          rw [← h1] at hmul_le
                          calc ((2 * j).factorial : ℝ) * ((N - (m + 1)).factorial : ℝ)
                              = (((2 * j).factorial : ℝ) * ((N - m : ℕ) : ℝ) * ((N - (m + 1)).factorial : ℝ)) /
                                  ((N - m : ℕ) : ℝ) := by field_simp [hneN]
                            _ ≤ ((∏ i ∈ Finset.range m, (((2 * j - i : ℕ) : ℝ) / ((N - i : ℕ) : ℝ))) *
                                  (((2 * j - m : ℕ) : ℝ) * ((2 * j - (m + 1)).factorial : ℝ) * (N.factorial : ℝ))) /
                                  ((N - m : ℕ) : ℝ) := div_le_div_of_nonneg_right hmul_le hposN.le
                            _ = _ := by ring
                        rw [Finset.prod_range_succ]
                        calc ((2 * j).factorial : ℝ) * ((N - (m + 1)).factorial : ℝ)
                            ≤ (((2 * j - m : ℕ) : ℝ) / ((N - m : ℕ) : ℝ)) *
                                ((∏ i ∈ Finset.range m, (((2 * j - i : ℕ) : ℝ) / ((N - i : ℕ) : ℝ))) *
                                  (((2 * j - (m + 1)).factorial : ℝ) * (N.factorial : ℝ))) := hstep
                          _ = _ := by ring
                    have hj_chain := hchain j le_rfl
                    rw [show 2 * j - j = j by omega] at hj_chain
                    have hj_pos : 1 ≤ j := by omega
                    have hj_eq : j = (j - 1) + 1 := by omega
                    have hprod_split : ∏ i ∈ Finset.range j, (((2 * j - i : ℕ) : ℝ) / ((N - i : ℕ) : ℝ)) ≤
                        (2 * (j : ℝ) / (N : ℝ)) * (3 / 4 : ℝ) ^ (j - 1) := by
                      nth_rw 1 [hj_eq]
                      rw [Finset.prod_range_succ']
                      simp only [Nat.sub_zero]
                      have hprod_rest : ∏ i ∈ Finset.range (j - 1), (((2 * j - (i + 1) : ℕ) : ℝ) / ((N - (i + 1) : ℕ) : ℝ)) ≤
                          (3 / 4 : ℝ) ^ (j - 1) := by
                        calc ∏ i ∈ Finset.range (j - 1), (((2 * j - (i + 1) : ℕ) : ℝ) / ((N - (i + 1) : ℕ) : ℝ))
                            ≤ ∏ _i ∈ Finset.range (j - 1), (3 / 4 : ℝ) := by
                              refine Finset.prod_le_prod (fun i _ => by positivity) fun i hi => ?_
                              have hi' : i < j - 1 := Finset.mem_range.mp hi
                              have hden_pos : (0 : ℝ) < ((N - (i + 1) : ℕ) : ℝ) := by exact_mod_cast (show 0 < N - (i + 1) by omega)
                              rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
                              have hnat : (2 * j - (i + 1)) * 4 ≤ 3 * (N - (i + 1)) := by omega
                              exact_mod_cast hnat
                          _ = (3 / 4 : ℝ) ^ (j - 1) := by rw [Finset.prod_const, Finset.card_range]
                      have hterm0 : (((2 * j : ℕ) : ℝ) / (N : ℝ)) = 2 * (j : ℝ) / (N : ℝ) := by push_cast; ring
                      calc (∏ i ∈ Finset.range (j - 1), (((2 * j - (i + 1) : ℕ) : ℝ) / ((N - (i + 1) : ℕ) : ℝ))) *
                              (((2 * j : ℕ) : ℝ) / (N : ℝ))
                          ≤ (3 / 4 : ℝ) ^ (j - 1) * (((2 * j : ℕ) : ℝ) / (N : ℝ)) :=
                            mul_le_mul_of_nonneg_right hprod_rest (by positivity)
                        _ = (2 * (j : ℝ) / (N : ℝ)) * (3 / 4 : ℝ) ^ (j - 1) := by rw [hterm0]; ring
                    have hprod_le : ((2 * j).factorial : ℝ) * ((N - j).factorial : ℝ) ≤
                        (2 * (j : ℝ) / (N : ℝ)) * (3 / 4 : ℝ) ^ (j - 1) * ((j.factorial : ℝ) * (N.factorial : ℝ)) :=
                      hj_chain.trans (mul_le_mul_of_nonneg_right hprod_split (by positivity))
                    rw [div_le_iff₀ (by positivity)]
                    exact hprod_le
                  have hgeom_num : 2 * (j : ℝ) * (3 / 4 : ℝ) ^ (j - 1) ≤ 4 := by
                    have hnat : ∀ m : ℕ, 2 ≤ m → 2 * m * 3 ^ (m - 1) ≤ 4 ^ m := by
                      intro m hm
                      induction m with
                      | zero => omega
                      | succ m ihm =>
                        rcases lt_or_ge m 2 with hm_lt | hm2
                        · have : m = 1 := by omega
                          subst this; norm_num
                        · have ihm' := ihm hm2
                          rcases eq_or_lt_of_le hm2 with rfl | hm3
                          · norm_num
                          · have hm_eq : m = (m - 1) + 1 := by omega
                            have h3m : 3 ^ m = 3 * 3 ^ (m - 1) := by conv_lhs => rw [hm_eq, pow_succ']
                            have h2_le_m : 2 * 3 ^ m ≤ 2 * m * 3 ^ (m - 1) := by
                              rw [h3m]
                              have h6 : 6 ≤ 2 * m := by omega
                              calc 2 * (3 * 3 ^ (m - 1)) = 6 * 3 ^ (m - 1) := by ring
                                _ ≤ 2 * m * 3 ^ (m - 1) := Nat.mul_le_mul_right _ h6
                            calc 2 * (m + 1) * 3 ^ m
                                = 2 * m * 3 ^ m + 2 * 3 ^ m := by ring
                              _ = 2 * m * 3 ^ (m - 1) * 3 + 2 * 3 ^ m := by rw [h3m]; ring
                              _ ≤ 4 ^ m * 3 + 4 ^ m := Nat.add_le_add (Nat.mul_le_mul_right 3 ihm') (h2_le_m.trans ihm')
                              _ = 4 ^ (m + 1) := by rw [pow_succ]; ring
                    have hR : 2 * (j : ℝ) * (3 : ℝ) ^ (j - 1) ≤ (4 : ℝ) ^ j := by exact_mod_cast hnat j (by omega)
                    rw [div_pow]
                    have heq : 2 * (j : ℝ) * ((3 : ℝ) ^ (j - 1) / (4 : ℝ) ^ (j - 1)) =
                        (2 * (j : ℝ) * (3 : ℝ) ^ (j - 1)) / (4 : ℝ) ^ (j - 1) := by ring
                    rw [heq, div_le_iff₀ (by positivity)]
                    calc 2 * (j : ℝ) * (3 : ℝ) ^ (j - 1) ≤ (4 : ℝ) ^ j := hR
                      _ = 4 * (4 : ℝ) ^ (j - 1) := by
                          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
                  calc t j ≤ (2 * (j : ℝ) / (N : ℝ)) * (3 / 4 : ℝ) ^ (j - 1) := hratio
                    _ = (2 * (j : ℝ) * (3 / 4 : ℝ) ^ (j - 1)) / (N : ℝ) := by ring
                    _ ≤ 4 / (N : ℝ) := div_le_div_of_nonneg_right hgeom_num hN_pos.le
            have ht_tail : ∑ j ∈ (Finset.Icc 1 k).filter (fun j => ¬ 3 * j ≤ N + 1), t j ≤ 2 := by
              have hstep_tail : ∀ j, 2 ≤ j → j ≤ k → ¬ 3 * j ≤ N + 1 → t (j - 1) ≤ t j / 2 := by
                intro j hj2 hjk hbig
                dsimp [t]
                have hN_sub : N - (j - 1) = (N - j) + 1 := by omega
                have h2j : 2 * j = (2 * j - 2) + 2 := by omega
                have h2j1 : 2 * (j - 1) = 2 * j - 2 := by omega
                have hj_eq : j = (j - 1) + 1 := by omega
                have hfac_j : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
                  conv_lhs => rw [hj_eq, Nat.factorial_succ]
                  push_cast
                  rw [show ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) by exact_mod_cast hj_eq.symm]
                have hfac_Nj1 : ((N - (j - 1)).factorial : ℝ) = ((N - j + 1 : ℕ) : ℝ) * ((N - j).factorial : ℝ) := by
                  conv_lhs => rw [hN_sub, Nat.factorial_succ]
                  push_cast
                  rfl
                have hfac_2j : ((2 * j).factorial : ℝ) =
                    (2 * (j : ℝ)) * (((2 * j - 2 : ℕ) : ℝ) + 1) * ((2 * j - 2).factorial : ℝ) := by
                  conv_lhs => rw [h2j, Nat.factorial_succ, Nat.factorial_succ]
                  push_cast
                  rw [show ((2 * j - 2 : ℕ) : ℝ) + 1 + 1 = 2 * (j : ℝ) by
                    exact_mod_cast (show 2 * j - 2 + 1 + 1 = 2 * j by omega)]
                  ring
                rw [h2j1, hfac_Nj1, hfac_2j, hfac_j]
                have hne1 : ((j - 1).factorial : ℝ) ≠ 0 := by positivity
                have hne2 : (N.factorial : ℝ) ≠ 0 := by positivity
                have hne3 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
                have hineq : ((N - j + 1 : ℕ) : ℝ) ≤ ((2 * j - 2 : ℕ) : ℝ) + 1 := by
                  exact_mod_cast (show N - j + 1 ≤ 2 * j - 2 + 1 by omega)
                have hfac_nn : 0 ≤ ((2 * j - 2).factorial : ℝ) * ((N - j).factorial : ℝ) := by positivity
                have hden_pos : (0 : ℝ) < (j : ℝ) * ((j - 1).factorial : ℝ) * (N.factorial : ℝ) := by positivity
                calc ((2 * j - 2).factorial : ℝ) * (((N - j + 1 : ℕ) : ℝ) * ((N - j).factorial : ℝ)) /
                      (((j - 1).factorial : ℝ) * (N.factorial : ℝ))
                    = (((N - j + 1 : ℕ) : ℝ) * (j : ℝ)) * (((2 * j - 2).factorial : ℝ) * ((N - j).factorial : ℝ)) /
                        ((j : ℝ) * ((j - 1).factorial : ℝ) * (N.factorial : ℝ)) := by
                      field_simp [hne1, hne2, hne3]
                  _ ≤ ((((2 * j - 2 : ℕ) : ℝ) + 1) * (j : ℝ)) *
                        (((2 * j - 2).factorial : ℝ) * ((N - j).factorial : ℝ)) /
                        ((j : ℝ) * ((j - 1).factorial : ℝ) * (N.factorial : ℝ)) := by
                      gcongr
                  _ = (2 * (j : ℝ)) * (((2 * j - 2 : ℕ) : ℝ) + 1) * ((2 * j - 2).factorial : ℝ) *
                        ((N - j).factorial : ℝ) / ((j : ℝ) * ((j - 1).factorial : ℝ) * (N.factorial : ℝ)) / 2 := by
                      ring
              -- Geometric bound on suffix of Icc 1 k
              have hgeom_sum : ∀ m : ℕ, m ≤ k →
                  ∑ j ∈ (Finset.Icc 1 m).filter (fun j => ¬ 3 * j ≤ N + 1), t j ≤
                    if ∃ j ∈ Finset.Icc 1 m, ¬ 3 * j ≤ N + 1 then 2 * t m else 0 := by
                intro m hm
                induction m with
                | zero => simp
                | succ m ihm =>
                  have ihm' := ihm (by omega)
                  by_cases hbig : ¬ 3 * (m + 1) ≤ N + 1
                  · have hflt : (Finset.Icc 1 (m + 1)).filter (fun j => ¬ 3 * j ≤ N + 1) =
                        insert (m + 1) ((Finset.Icc 1 m).filter (fun j => ¬ 3 * j ≤ N + 1)) := by
                      ext j; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
                      constructor
                      · intro ⟨⟨h1, h2⟩, h3⟩
                        rcases eq_or_lt_of_le h2 with rfl | hlt
                        · left; rfl
                        · right; exact ⟨⟨h1, by omega⟩, h3⟩
                      · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
                        · exact ⟨⟨by omega, le_rfl⟩, hbig⟩
                        · exact ⟨⟨h1, by omega⟩, h3⟩
                    have hnot : (m + 1) ∉ (Finset.Icc 1 m).filter (fun j => ¬ 3 * j ≤ N + 1) := by
                      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
                    rw [hflt, Finset.sum_insert hnot, if_pos ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hbig⟩]
                    split_ifs at ihm' with hex
                    · have hm1 : 1 ≤ m := by
                        rcases hex with ⟨j, hj, _⟩; exact (Finset.mem_Icc.mp hj).1.trans (Finset.mem_Icc.mp hj).2
                      have hm2 : 2 ≤ m + 1 := by omega
                      have hst := hstep_tail (m + 1) hm2 hm hbig
                      rw [Nat.add_sub_cancel] at hst
                      linarith
                    · have ht_nn : 0 ≤ t (m + 1) := by dsimp [t]; positivity
                      linarith
                  · have hflt : (Finset.Icc 1 (m + 1)).filter (fun j => ¬ 3 * j ≤ N + 1) =
                        (Finset.Icc 1 m).filter (fun j => ¬ 3 * j ≤ N + 1) := by
                      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
                      constructor
                      · intro ⟨⟨h1, h2⟩, h3⟩
                        rcases eq_or_lt_of_le h2 with rfl | hlt
                        · exact absurd h3 hbig
                        · exact ⟨⟨h1, by omega⟩, h3⟩
                      · intro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
                    rw [hflt]
                    have hno : ¬ ∃ j ∈ Finset.Icc 1 (m + 1), ¬ 3 * j ≤ N + 1 := by
                      rintro ⟨j, hj, hjbig⟩
                      have hjle := (Finset.mem_Icc.mp hj).2
                      exact hjbig (by omega)
                    rw [if_neg hno]
                    split_ifs at ihm' with hex
                    · rcases hex with ⟨j, hj, hjbig⟩
                      exact absurd ((Finset.mem_Icc.mp hj).2) (by omega)
                    · exact ihm'
              have hres := hgeom_sum k le_rfl
              split_ifs at hres with hex
              · have htk := ht_le_one k (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)
                linarith
              · linarith
            have hsum_coef : ∑ j ∈ Finset.Icc 1 k,
                ((n * j + (k - j) : ℕ) : ℝ) / (2 * (j : ℝ)) * t j ≤ 5 * (k : ℝ) := by
              have hsplit : (Finset.Icc 1 k) =
                  (Finset.Icc 1 k).filter (fun j => 3 * j ≤ N + 1) ∪
                  (Finset.Icc 1 k).filter (fun j => ¬ 3 * j ≤ N + 1) := by
                ext j; simp only [Finset.mem_union, Finset.mem_filter]; tauto
              have hdisj : Disjoint ((Finset.Icc 1 k).filter (fun j => 3 * j ≤ N + 1))
                  ((Finset.Icc 1 k).filter (fun j => ¬ 3 * j ≤ N + 1)) := by
                rw [Finset.disjoint_left]; intro j hj1 hj2
                simp only [Finset.mem_filter] at hj1 hj2; exact hj2.2 hj1.2
              have hle_N2 : ∀ j ∈ Finset.Icc 1 k, ((n * j + (k - j) : ℕ) : ℝ) / (2 * (j : ℝ)) ≤ (N : ℝ) / 2 := by
                intro j hj
                have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
                have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
                have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
                rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
                have hkj_le : k - j ≤ k - 1 := by omega
                have h1 : n * j + (k - j) ≤ n * j + (k - 1) := by omega
                have h2 : k - 1 ≤ (k - 1) * j := Nat.le_mul_of_pos_right (k - 1) hj1
                have h3 : n * j + (k - 1) * j = N * j := by
                  have hN_eq : N = n + (k - 1) := by omega
                  rw [hN_eq]; ring
                have hnat : (n * j + (k - j)) * 2 ≤ N * (2 * j) := by linarith
                exact_mod_cast hnat
              rw [hsplit, Finset.sum_union hdisj]
              have hpart1 : ∑ j ∈ (Finset.Icc 1 k).filter (fun j => 3 * j ≤ N + 1),
                  ((n * j + (k - j) : ℕ) : ℝ) / (2 * (j : ℝ)) * t j ≤ 2 * (k : ℝ) := by
                calc ∑ j ∈ (Finset.Icc 1 k).filter (fun j => 3 * j ≤ N + 1),
                      ((n * j + (k - j) : ℕ) : ℝ) / (2 * (j : ℝ)) * t j
                    ≤ ∑ _j ∈ (Finset.Icc 1 k).filter (fun j => 3 * j ≤ N + 1), (2 : ℝ) := by
                      refine Finset.sum_le_sum fun j hj => ?_
                      have hj_icc := (Finset.mem_filter.mp hj).1
                      have h3j := (Finset.mem_filter.mp hj).2
                      have ht_nn : 0 ≤ t j := by dsimp [t]; positivity
                      calc ((n * j + (k - j) : ℕ) : ℝ) / (2 * (j : ℝ)) * t j
                          ≤ ((N : ℝ) / 2) * (4 / (N : ℝ)) :=
                            mul_le_mul (hle_N2 j hj_icc) (ht_small j hj_icc h3j) ht_nn (by positivity)
                        _ = 2 := by field_simp [hN_pos.ne']; ring
                  _ ≤ 2 * (k : ℝ) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                      have hcard : ((Finset.Icc 1 k).filter (fun j => 3 * j ≤ N + 1)).card ≤ k := by
                        calc ((Finset.Icc 1 k).filter (fun j => 3 * j ≤ N + 1)).card
                            ≤ (Finset.Icc 1 k).card := Finset.card_filter_le _ _
                          _ = k := by simp
                      have hcardR : (((Finset.Icc 1 k).filter (fun j => 3 * j ≤ N + 1)).card : ℝ) ≤ k := by
                        exact_mod_cast hcard
                      linarith
              have hpart2 : ∑ j ∈ (Finset.Icc 1 k).filter (fun j => ¬ 3 * j ≤ N + 1),
                  ((n * j + (k - j) : ℕ) : ℝ) / (2 * (j : ℝ)) * t j ≤ 3 * (k : ℝ) := by
                by_cases hne : ((Finset.Icc 1 k).filter (fun j => ¬ 3 * j ≤ N + 1)).Nonempty
                · rcases hne with ⟨j0, hj0⟩
                  have hj0_le := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj0).1).2
                  have hj0_big := (Finset.mem_filter.mp hj0).2
                  have hN_lt_3k : (N : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast (show N ≤ 3 * k by omega)
                  calc ∑ j ∈ (Finset.Icc 1 k).filter (fun j => ¬ 3 * j ≤ N + 1),
                        ((n * j + (k - j) : ℕ) : ℝ) / (2 * (j : ℝ)) * t j
                      ≤ ∑ j ∈ (Finset.Icc 1 k).filter (fun j => ¬ 3 * j ≤ N + 1),
                          ((N : ℝ) / 2) * t j := by
                        refine Finset.sum_le_sum fun j hj => ?_
                        exact mul_le_mul_of_nonneg_right (hle_N2 j (Finset.mem_filter.mp hj).1) (by dsimp [t]; positivity)
                    _ = ((N : ℝ) / 2) * ∑ j ∈ (Finset.Icc 1 k).filter (fun j => ¬ 3 * j ≤ N + 1), t j := by
                        rw [Finset.mul_sum]
                    _ ≤ ((N : ℝ) / 2) * 2 := mul_le_mul_of_nonneg_left ht_tail (by positivity)
                    _ = (N : ℝ) := by ring
                    _ ≤ 3 * (k : ℝ) := hN_lt_3k
                · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
                  positivity
              linarith
            have hrec_le : (k : ℝ) * ((V_ps A ^ n).coeff k : ℝ) ≤
                (k : ℝ) * ((((n + k - 1).factorial : ℝ) / ((n - 1).factorial : ℝ)) * 5 ^ k) := by
              have hterm_le : ∀ j ∈ Finset.Icc 1 k,
                  ((n * j + (k - j) : ℕ) : ℝ) * ((H_ps A).coeff j : ℝ) * ((V_ps A ^ n).coeff (k - j) : ℝ) ≤
                    ((((n + k - 1).factorial : ℝ) / ((n - 1).factorial : ℝ)) * 5 ^ (k - 1)) *
                      (((n * j + (k - j) : ℕ) : ℝ) / (2 * (j : ℝ)) * t j) := by
                intro j hj
                have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
                have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
                have hj_mem : j ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨hj1, by omega⟩
                have hHj := hH_bd j hj_mem
                have hVkj := ihk (k - j) (by omega) (by omega)
                have hHj_nn : 0 ≤ ((H_ps A).coeff j : ℝ) := by exact_mod_cast H_coeff_nonneg hA j
                have hVkj_nn : 0 ≤ ((V_ps A ^ n).coeff (k - j) : ℝ) := by
                  have hn_eq : n = (n - 1) + 1 := by omega
                  have hvc := congr_arg (Rat.cast : ℚ → ℝ) (V_pow_coeff hA (n - 1) (k - j))
                  rw [← hn_eq] at hvc
                  rw [hvc]
                  push_cast
                  exact Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _)
                    (by
                      clear hrec hrecR hH_bd ihk
                      have : ∀ (s m : ℕ), 0 ≤ ((H_ps A ^ s).coeff m : ℝ) := by
                        intro s
                        induction s with
                        | zero => intro m; simp [coeff_one]; split_ifs <;> norm_num
                        | succ s ihs =>
                          intro m; rw [pow_succ, coeff_mul_eq_range]; push_cast
                          exact Finset.sum_nonneg fun i _ => mul_nonneg (ihs i) (by exact_mod_cast H_coeff_nonneg hA (m - i))
                      exact this s (k - j))
                have hpow_eq : (5 : ℝ) ^ (j - 1) * (5 : ℝ) ^ (k - j) = (5 : ℝ) ^ (k - 1) := by
                  rw [← pow_add]; congr 1; omega
                have hN_eq : n + (k - j) - 1 = N - j := by omega
                calc ((n * j + (k - j) : ℕ) : ℝ) * ((H_ps A).coeff j : ℝ) * ((V_ps A ^ n).coeff (k - j) : ℝ)
                    ≤ ((n * j + (k - j) : ℕ) : ℝ) *
                        ((((2 * j).factorial : ℝ) / (2 * (j : ℝ) * (j.factorial : ℝ))) * 5 ^ (j - 1)) *
                        ((((N - j).factorial : ℝ) / ((n - 1).factorial : ℝ)) * 5 ^ (k - j)) := by
                      rw [hN_eq] at hVkj
                      exact mul_le_mul (mul_le_mul_of_nonneg_left hHj (Nat.cast_nonneg _)) hVkj hVkj_nn
                        (by positivity)
                  _ = (((N.factorial : ℝ) / ((n - 1).factorial : ℝ)) * 5 ^ (k - 1)) *
                        (((n * j + (k - j) : ℕ) : ℝ) / (2 * (j : ℝ)) * t j) := by
                      dsimp [t]
                      have hne1 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
                      have hne2 : (N.factorial : ℝ) ≠ 0 := by positivity
                      rw [← hpow_eq]
                      field_simp [hne1, hne2]
              calc (k : ℝ) * ((V_ps A ^ n).coeff k : ℝ)
                  = ∑ j ∈ Finset.Icc 1 k,
                      ((n * j + (k - j) : ℕ) : ℝ) * ((H_ps A).coeff j : ℝ) * ((V_ps A ^ n).coeff (k - j) : ℝ) := hrecR
                _ ≤ ∑ j ∈ Finset.Icc 1 k,
                      ((((N.factorial : ℝ) / ((n - 1).factorial : ℝ)) * 5 ^ (k - 1)) *
                        (((n * j + (k - j) : ℕ) : ℝ) / (2 * (j : ℝ)) * t j)) := Finset.sum_le_sum hterm_le
                _ = (((N.factorial : ℝ) / ((n - 1).factorial : ℝ)) * 5 ^ (k - 1)) *
                      ∑ j ∈ Finset.Icc 1 k, (((n * j + (k - j) : ℕ) : ℝ) / (2 * (j : ℝ)) * t j) := by
                    rw [Finset.mul_sum]
                _ ≤ (((N.factorial : ℝ) / ((n - 1).factorial : ℝ)) * 5 ^ (k - 1)) * (5 * (k : ℝ)) :=
                    mul_le_mul_of_nonneg_left hsum_coef (by positivity)
                _ = (k : ℝ) * ((((n + k - 1).factorial : ℝ) / ((n - 1).factorial : ℝ)) * 5 ^ k) := by
                    have hk_eq : k = (k - 1) + 1 := by omega
                    have hpow5 : (5 : ℝ) ^ k = (5 : ℝ) ^ (k - 1) * 5 := by
                      conv_lhs => rw [hk_eq, pow_succ]
                    rw [hpow5]
                    ring
            have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
            exact le_of_mul_le_mul_left hrec_le hk_pos
      have hV_top := hV_bd (n - 1) (by omega)
      have hlag := congr_arg (Rat.cast : ℚ → ℝ) (lagrange_inversion hA (by omega : 1 ≤ n))
      push_cast at hlag
      change (n : ℝ) * aR A n = ((V_ps A ^ n).coeff (n - 1) : ℝ) at hlag
      have htop_eq : n + (n - 1) - 1 = 2 * n - 2 := by omega
      rw [htop_eq] at hV_top
      have hfac_n : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
        have hn_eq : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hn_eq, Nat.factorial_succ, Nat.cast_mul]
        rw [← hn_eq]
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      rw [← hlag] at hV_top
      calc aR A n = ((n : ℝ) * aR A n) / (n : ℝ) := by field_simp [hn_pos.ne']
        _ ≤ (((((2 * n - 2).factorial : ℝ) / ((n - 1).factorial : ℝ)) * 5 ^ (n - 1))) / (n : ℝ) :=
            div_le_div_of_nonneg_right hV_top hn_pos.le
        _ = (((2 * n - 2).factorial : ℝ) / (n.factorial : ℝ)) * 5 ^ (n - 1) := by
            rw [hfac_n]; ring

lemma aR_le_fac_twenty {A : PowerSeries ℚ} (hA : IsSol A) :
    ∀ n ≥ 1, aR A n ≤ (n.factorial : ℝ) * 20 ^ n := by
  intro n hn1
  have hcat := coeff_A_catalan_bound hA n hn1
  have hcat_le : ((2 * n - 2).factorial : ℝ) / (n.factorial : ℝ) ≤ (n.factorial : ℝ) * 4 ^ (n - 1) := by
    have hc := catalan_factorial_eq (n - 1)
    have h1 : 2 * (n - 1) = 2 * n - 2 := by omega
    have h2 : (n - 1) + 1 = n := by omega
    rw [h1, h2] at hc
    have hch_le : catalan (n - 1) ≤ 4 ^ (n - 1) := by
      have hcb : catalan (n - 1) ≤ (2 * (n - 1)).choose (n - 1) := by
        rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose]
        exact Nat.div_le_self _ _
      have hsum : (2 * (n - 1)).choose (n - 1) ≤ 2 ^ (2 * (n - 1)) := by
        have hbin := Nat.sum_range_choose (2 * (n - 1))
        have hmem : n - 1 ∈ Finset.range (2 * (n - 1) + 1) := Finset.mem_range.mpr (by omega)
        exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem).trans hbin.le
      calc catalan (n - 1) ≤ 2 ^ (2 * (n - 1)) := hcb.trans hsum
        _ = 4 ^ (n - 1) := by rw [pow_mul]; norm_num
    have hchR : (catalan (n - 1) : ℝ) ≤ 4 ^ (n - 1) := by exact_mod_cast hch_le
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [div_le_iff₀ (by positivity)]
    calc ((2 * n - 2).factorial : ℝ)
        = (catalan (n - 1) : ℝ) * (n.factorial : ℝ) * ((n - 1).factorial : ℝ) := hc.symm
      _ ≤ 4 ^ (n - 1) * (n.factorial : ℝ) * (n.factorial : ℝ) := by
          have hfac_mono : ((n - 1).factorial : ℝ) ≤ (n.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (by omega)
          gcongr
      _ = (n.factorial : ℝ) * 4 ^ (n - 1) * (n.factorial : ℝ) := by ring
  calc aR A n ≤ (((2 * n - 2).factorial : ℝ) / (n.factorial : ℝ)) * 5 ^ (n - 1) := hcat
    _ ≤ ((n.factorial : ℝ) * 4 ^ (n - 1)) * 5 ^ (n - 1) := by gcongr
    _ = (n.factorial : ℝ) * 20 ^ (n - 1) := by rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ (n.factorial : ℝ) * 20 ^ n := by
        gcongr
        · norm_num
        · omega

lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have h1 : 1 + 2 * x + 2 * x ^ 2 ≤ Real.exp (2 * x) := by
    have hs := Real.sum_le_exp_of_nonneg (x := 2 * x) (by linarith) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_one] at hs
    norm_num [Nat.factorial] at hs
    linarith
  have h2 : 1 ≤ (1 - x) * Real.exp (2 * x) := by
    have hpoly : 1 ≤ (1 - x) * (1 + 2 * x + 2 * x ^ 2) := by
      have : (1 - x) * (1 + 2 * x + 2 * x ^ 2) - 1 = x * (1 - 2 * x ^ 2) := by ring
      have hsq : 0 ≤ 1 - 2 * x ^ 2 := by nlinarith
      nlinarith
    have hmul : (1 - x) * (1 + 2 * x + 2 * x ^ 2) ≤ (1 - x) * Real.exp (2 * x) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  have he : Real.exp (-2 * x) = (Real.exp (2 * x))⁻¹ := by
    rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
  rw [he, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith

lemma coeff_A_two {A : PowerSeries ℚ} (hA : IsSol A) : A.coeff 2 = 1 := by
  have hlag := lagrange_formula hA (by omega : 2 ≤ 2)
  have hIco : Finset.Ico 1 2 = {1} := by decide
  rw [hIco, Finset.sum_singleton] at hlag
  simp only [Nat.reduceAdd, Nat.reduceSub, Nat.choose_succ_self_right, Nat.cast_ofNat, pow_one,
    H_coeff_one hA, mul_one] at hlag
  linarith

lemma H_coeff_two {A : PowerSeries ℚ} (hA : IsSol A) : (H_ps A).coeff 2 = 3 := by
  have hsym := H_coeff_symm hA (by omega : 1 ≤ 2)
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  rw [hIcc, Finset.sum_pair (by omega)] at hsym
  norm_num [hA.2.1, coeff_A_two hA] at hsym
  exact hsym

lemma coeff_X_pow_mul_eq (F : PowerSeries ℚ) (j r : ℕ) :
    (X ^ j * F).coeff r = if j ≤ r then F.coeff (r - j) else 0 := by
  split_ifs with h
  · have hr : r = (r - j) + j := by omega
    conv_lhs => rw [hr]
    exact coeff_X_pow_mul F j (r - j)
  · rw [coeff_mul_eq_range]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [coeff_X_pow, if_neg (by omega), zero_mul]

noncomputable def invOneSub (P : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => ∑ s ∈ Finset.range (m + 1), (P ^ s).coeff m

lemma invOneSub_pow_coeff {P : PowerSeries ℚ} (hP0 : P.coeff 0 = 0) :
    ∀ (k m : ℕ), ((invOneSub P) ^ (k + 1)).coeff m =
      ∑ s ∈ Finset.range (m + 1), (Nat.choose (k + s) s : ℚ) * (P ^ s).coeff m
  | 0, m => by
    simp only [zero_add, pow_one, Nat.choose_self, Nat.cast_one, one_mul, invOneSub, coeff_mk]
  | k + 1, m => by
    rw [pow_succ, coeff_mul_eq_range]
    have ih := invOneSub_pow_coeff hP0 k
    have hL : ∑ i ∈ Finset.range (m + 1),
        ((invOneSub P) ^ (k + 1)).coeff i * (invOneSub P).coeff (m - i) =
        ∑ i ∈ Finset.range (m + 1),
          (∑ a ∈ Finset.range (m + 1), (Nat.choose (k + a) a : ℚ) * (P ^ a).coeff i) *
            (∑ b ∈ Finset.range (m + 1), (P ^ b).coeff (m - i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ih i]
      simp only [invOneSub, coeff_mk]
      congr 1
      · refine Finset.sum_subset (Finset.range_mono (by omega)) fun a _ ha => ?_
        have hlt : i < a := by rw [Finset.mem_range] at ha; omega
        rw [coeff_pow_eq_zero_of_lt hP0 hlt, mul_zero]
      · refine Finset.sum_subset (Finset.range_mono (by omega)) fun b _ hb => ?_
        have hlt : m - i < b := by rw [Finset.mem_range] at hb; omega
        exact coeff_pow_eq_zero_of_lt hP0 hlt
    rw [hL]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum1 : ∑ a ∈ Finset.range (m + 1),
        ∑ i ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
          (Nat.choose (k + a) a : ℚ) * (P ^ a).coeff i * (P ^ b).coeff (m - i) =
        ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
          (Nat.choose (k + a) a : ℚ) * (P ^ (a + b)).coeff m := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pow_add, coeff_mul_eq_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum1]
    have hsum2 : ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
          (Nat.choose (k + a) a : ℚ) * (P ^ (a + b)).coeff m =
        ∑ s ∈ Finset.range (m + 1),
          (∑ a ∈ Finset.range (s + 1), (Nat.choose (k + a) a : ℚ)) * (P ^ s).coeff m := by
      have hL2 : ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1),
            (Nat.choose (k + a) a : ℚ) * (P ^ (a + b)).coeff m =
          ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1 - a),
            (Nat.choose (k + a) a : ℚ) * (P ^ (a + b)).coeff m := by
        refine Finset.sum_congr rfl fun a _ => ?_
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun b hb hnb => ?_
        have hlt : m < a + b := by rw [Finset.mem_range] at hb hnb; omega
        rw [coeff_pow_eq_zero_of_lt hP0 hlt, mul_zero]
      rw [hL2]
      simp_rw [Finset.sum_mul]
      have hbi : ∑ s ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (s + 1),
            (Nat.choose (k + a) a : ℚ) * (P ^ s).coeff m =
          ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1 - a),
            (Nat.choose (k + a) a : ℚ) * (P ^ (a + b)).coeff m := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
        · rintro ⟨s, a⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
        · rintro ⟨s1, a1⟩ hp1 ⟨s2, a2⟩ hp2 heq
          simp only [Finset.mem_sigma, Finset.mem_range] at hp1 hp2
          have h1 : a1 = a2 := congr_arg Sigma.fst heq
          subst h1
          have h2 : s1 = s2 := by have := congr_arg Sigma.snd heq; dsimp at this; omega
          subst h2; rfl
        · rintro ⟨a, b⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
          refine ⟨⟨a + b, a⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range]; omega
          · ext <;> simp
        · rintro ⟨s, a⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
          have : a + (s - a) = s := by omega
          rw [this]
      exact hbi.symm
    rw [hsum2]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    have hhsQ : (∑ i ∈ Finset.range (s + 1), (Nat.choose (i + k) k : ℚ)) =
        (Nat.choose (s + k + 1) (k + 1) : ℚ) := by
      exact_mod_cast Nat.sum_range_add_choose s k
    calc ∑ a ∈ Finset.range (s + 1), (Nat.choose (k + a) a : ℚ)
        = ∑ a ∈ Finset.range (s + 1), (Nat.choose (a + k) k : ℚ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [add_comm k a, Nat.choose_symm_add]
      _ = (Nat.choose (s + k + 1) (k + 1) : ℚ) := hhsQ
      _ = (Nat.choose (k + 1 + s) s : ℚ) := by
          have : s + k + 1 = k + 1 + s := by omega
          rw [this, Nat.choose_symm_add]

lemma choose_add_mul_choose_eq (k j q : ℕ) :
    Nat.choose (k + j + q) (j + q) * Nat.choose (j + q) q =
      Nat.choose (k + q) q * Nat.choose (k + q + j) j := by
  have hden_pos : 0 < q.factorial * j.factorial * k.factorial * (j + q).factorial * (k + q).factorial := by
    positivity
  refine Nat.mul_right_cancel hden_pos ?_
  have hc1 := Nat.choose_mul_factorial_mul_factorial (show j + q ≤ k + j + q by omega)
  have hc2 := Nat.choose_mul_factorial_mul_factorial (show q ≤ j + q by omega)
  have hc3 := Nat.choose_mul_factorial_mul_factorial (show q ≤ k + q by omega)
  have hc4 := Nat.choose_mul_factorial_mul_factorial (show j ≤ k + q + j by omega)
  rw [show k + j + q - (j + q) = k by omega] at hc1
  rw [show j + q - q = j by omega] at hc2
  rw [show k + q - q = k by omega] at hc3
  rw [show k + q + j - j = k + q by omega] at hc4
  have heq : k + j + q = k + q + j := by omega
  calc (Nat.choose (k + j + q) (j + q) * Nat.choose (j + q) q) *
        (q.factorial * j.factorial * k.factorial * (j + q).factorial * (k + q).factorial)
      = (Nat.choose (k + j + q) (j + q) * (j + q).factorial * k.factorial) *
          (Nat.choose (j + q) q * q.factorial * j.factorial) * (k + q).factorial := by ring
    _ = (k + j + q).factorial * (j + q).factorial * (k + q).factorial := by rw [hc1, hc2]
    _ = (k + q + j).factorial * (k + q).factorial * (j + q).factorial := by rw [heq]; ring
    _ = (Nat.choose (k + q) q * q.factorial * k.factorial) *
          (Nat.choose (k + q + j) j * j.factorial * (k + q).factorial) * (j + q).factorial := by
        rw [hc3, hc4]; ring
    _ = (Nat.choose (k + q) q * Nat.choose (k + q + j) j) *
          (q.factorial * j.factorial * k.factorial * (j + q).factorial * (k + q).factorial) := by ring

lemma invOneSub_add_X_pow_coeff {Q : PowerSeries ℚ} (hQ0 : Q.coeff 0 = 0) (k r : ℕ) :
    ((invOneSub (X + Q)) ^ (k + 1)).coeff r =
      ∑ q ∈ Finset.range (r + 1), (Nat.choose (k + q) q : ℚ) *
        ∑ j ∈ Finset.range (r + 1), (Nat.choose (k + q + j) j : ℚ) * (Q ^ q).coeff (r - j) := by
  have hXQ0 : (X + Q).coeff 0 = 0 := by
    rw [map_add, show (X : PowerSeries ℚ).coeff 0 = 0 by simp, hQ0, add_zero]
  rw [invOneSub_pow_coeff hXQ0 k r]
  have hpow : ∀ s : ℕ, ((X + Q) ^ s).coeff r =
      ∑ q ∈ Finset.range (s + 1), (Nat.choose s q : ℚ) *
        (if s - q ≤ r then (Q ^ q).coeff (r - (s - q)) else 0) := by
    intro s
    rw [add_comm X Q, add_pow]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' : q ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have heq : Q ^ q * X ^ (s - q) * ((Nat.choose s q : ℕ) : PowerSeries ℚ) =
        (Nat.choose s q : ℕ) • (X ^ (s - q) * Q ^ q) := by
      rw [nsmul_eq_mul]; ring
    rw [heq, map_nsmul, nsmul_eq_mul, coeff_X_pow_mul_eq]
  simp_rw [hpow, Finset.mul_sum]
  have hLHS : ∑ s ∈ Finset.range (r + 1), ∑ q ∈ Finset.range (s + 1),
        (Nat.choose (k + s) s : ℚ) *
          ((Nat.choose s q : ℚ) * (if s - q ≤ r then (Q ^ q).coeff (r - (s - q)) else 0)) =
      ∑ q ∈ Finset.range (r + 1), ∑ j ∈ Finset.range (r + 1 - q),
        (Nat.choose (k + j + q) (j + q) : ℚ) * (Nat.choose (j + q) q : ℚ) *
          (Q ^ q).coeff (r - j) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨s, q⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
    · rintro ⟨s1, q1⟩ hp1 ⟨s2, q2⟩ hp2 heq
      simp only [Finset.mem_sigma, Finset.mem_range] at hp1 hp2
      have h1 : q1 = q2 := congr_arg Sigma.fst heq
      subst h1
      have h2 : s1 = s2 := by have := congr_arg Sigma.snd heq; dsimp at this; omega
      subst h2; rfl
    · rintro ⟨q, j⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
      refine ⟨⟨j + q, q⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · ext <;> simp
    · rintro ⟨s, q⟩ hp; simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hsq : s - q ≤ r := by omega
      have hadd : s - q + q = s := by omega
      rw [if_pos hsq, hadd, show k + (s - q) + q = k + s by omega]
      ring
  rw [hLHS]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' : q ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  have hsub : ∑ j ∈ Finset.range (r + 1 - q),
        (Nat.choose (k + j + q) (j + q) : ℚ) * (Nat.choose (j + q) q : ℚ) * (Q ^ q).coeff (r - j) =
      ∑ j ∈ Finset.range (r + 1),
        (Nat.choose (k + q) q : ℚ) * ((Nat.choose (k + q + j) j : ℚ) * (Q ^ q).coeff (r - j)) := by
    have hterm : ∀ j,
        (Nat.choose (k + j + q) (j + q) : ℚ) * (Nat.choose (j + q) q : ℚ) * (Q ^ q).coeff (r - j) =
        (Nat.choose (k + q) q : ℚ) * ((Nat.choose (k + q + j) j : ℚ) * (Q ^ q).coeff (r - j)) := by
      intro j
      have hc : (Nat.choose (k + j + q) (j + q) : ℚ) * (Nat.choose (j + q) q : ℚ) =
          (Nat.choose (k + q) q : ℚ) * (Nat.choose (k + q + j) j : ℚ) := by
        exact_mod_cast choose_add_mul_choose_eq k j q
      rw [← mul_assoc, hc, mul_assoc]
    simp_rw [hterm]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnj => ?_
    have hlt : r - j < q := by rw [Finset.mem_range] at hj hnj; omega
    rw [coeff_pow_eq_zero_of_lt hQ0 hlt, mul_zero, mul_zero]
  exact hsub

noncomputable def Hle (A : PowerSeries ℚ) (M : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => if j ≤ M then (H_ps A).coeff j else 0

noncomputable def Hgt (A : PowerSeries ℚ) (M : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => if M < j then (H_ps A).coeff j else 0

noncomputable def Htilde (A : PowerSeries ℚ) (M : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => if 2 ≤ j ∧ j ≤ M then (H_ps A).coeff j else 0

noncomputable def Vle (A : PowerSeries ℚ) (M : ℕ) : PowerSeries ℚ :=
  invOneSub (Hle A M)

lemma Hle_add_Hgt (A : PowerSeries ℚ) (M : ℕ) : Hle A M + Hgt A M = H_ps A := by
  ext j
  simp only [map_add, Hle, Hgt, coeff_mk]
  split_ifs with h1 h2 <;> first | omega | ring

lemma Hle_coeff_zero {A : PowerSeries ℚ} (hA : IsSol A) (M : ℕ) : (Hle A M).coeff 0 = 0 := by
  simp only [Hle, coeff_mk, Nat.zero_le, ↓reduceIte, H_coeff_zero hA]

lemma Hle_coeff_nonneg {A : PowerSeries ℚ} (hA : IsSol A) (M j : ℕ) : 0 ≤ (Hle A M).coeff j := by
  simp only [Hle, coeff_mk]
  split_ifs
  · exact H_coeff_nonneg hA j
  · exact le_rfl

lemma Htilde_coeff_zero (A : PowerSeries ℚ) (M : ℕ) : (Htilde A M).coeff 0 = 0 := by
  simp [Htilde]

lemma Htilde_coeff_one (A : PowerSeries ℚ) (M : ℕ) : (Htilde A M).coeff 1 = 0 := by
  simp [Htilde]

lemma Htilde_coeff_two {A : PowerSeries ℚ} (hA : IsSol A) {M : ℕ} (hM : 2 ≤ M) :
    (Htilde A M).coeff 2 = 3 := by
  simp only [Htilde, coeff_mk, le_refl, true_and, hM, ↓reduceIte, H_coeff_two hA]

lemma Htilde_coeff_nonneg {A : PowerSeries ℚ} (hA : IsSol A) (M j : ℕ) : 0 ≤ (Htilde A M).coeff j := by
  simp only [Htilde, coeff_mk]
  split_ifs
  · exact H_coeff_nonneg hA j
  · exact le_rfl

lemma Hle_eq_X_add_Htilde {A : PowerSeries ℚ} (hA : IsSol A) {M : ℕ} (hM : 1 ≤ M) :
    Hle A M = X + Htilde A M := by
  ext j
  simp only [Hle, map_add, coeff_X, Htilde, coeff_mk]
  rcases j with _ | _ | j
  · simp [H_coeff_zero hA]
  · simp [hM, H_coeff_one hA]
  · have h2 : 2 ≤ j + 2 := by omega
    have hne : j + 2 ≠ 1 := by omega
    simp [h2, hne]

lemma coeff_pow_Hgt_eq_zero (A : PowerSeries ℚ) (M : ℕ) :
    ∀ (q d : ℕ), d < q * (M + 1) → (Hgt A M ^ q).coeff d = 0
  | 0, _, h => by omega
  | q + 1, d, h => by
    rw [pow_succ, coeff_mul_eq_range]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hlt : i < q * (M + 1)
    · rw [coeff_pow_Hgt_eq_zero A M q i hlt, zero_mul]
    · have hmul : (q + 1) * (M + 1) = q * (M + 1) + (M + 1) := by ring
      have hdi : d - i ≤ M := by omega
      simp only [Hgt, coeff_mk, show ¬ (M < d - i) by omega, ↓reduceIte, mul_zero]

lemma choose_succ_mul_succ (n t : ℕ) :
    Nat.choose (n + t) (t + 1) * (t + 1) = n * Nat.choose (n + t) t := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.choose_eq_zero_of_lt (by omega : t < t + 1)]
  · have hpos : 0 < t.factorial * (n - 1).factorial := by positivity
    refine Nat.mul_right_cancel hpos ?_
    have hc1 := Nat.choose_mul_factorial_mul_factorial (show t + 1 ≤ n + t by omega)
    have hc2 := Nat.choose_mul_factorial_mul_factorial (show t ≤ n + t by omega)
    rw [show n + t - (t + 1) = n - 1 by omega] at hc1
    rw [show n + t - t = n by omega] at hc2
    have hfac_t : (t + 1).factorial = (t + 1) * t.factorial := Nat.factorial_succ t
    have hfac_n : n.factorial = n * (n - 1).factorial := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ, show (n - 1) + 1 = n by omega]
    calc (Nat.choose (n + t) (t + 1) * (t + 1)) * (t.factorial * (n - 1).factorial)
        = Nat.choose (n + t) (t + 1) * (t + 1).factorial * (n - 1).factorial := by rw [hfac_t]; ring
      _ = (n + t).factorial := hc1
      _ = Nat.choose (n + t) t * t.factorial * n.factorial := hc2.symm
      _ = (n * Nat.choose (n + t) t) * (t.factorial * (n - 1).factorial) := by rw [hfac_n]; ring

/-- At degree `n - 1`, a Lagrange product contains at most one factor of degree
strictly larger than `(n - 1) / 2`. -/
lemma lagrange_split {A : PowerSeries ℚ} (hA : IsSol A) {n : ℕ} (hn : 2 ≤ n) :
    let M := (n - 1) / 2
    aR A n = ((Vle A M ^ n).coeff (n - 1) : ℝ) / (n : ℝ) +
      ∑ r ∈ Finset.range (n - 1 - M),
        ((Vle A M ^ (n + 1)).coeff r : ℝ) * ((H_ps A).coeff (n - 1 - r) : ℝ) := by
  intro M
  have hlag := lagrange_inversion hA (by omega : 1 ≤ n)
  have hn1 : n = (n - 1) + 1 := by omega
  have hV : (V_ps A ^ n).coeff (n - 1) =
      ∑ s ∈ Finset.range n, (Nat.choose (n - 1 + s) s : ℚ) * (H_ps A ^ s).coeff (n - 1) := by
    rw [show V_ps A ^ n = V_ps A ^ ((n - 1) + 1) by rw [← hn1], V_pow_coeff hA (n - 1) (n - 1), ← hn1]
  rw [hV] at hlag
  have hH_eq : H_ps A = Hle A M + Hgt A M := (Hle_add_Hgt A M).symm
  have hHle0 : (Hle A M).coeff 0 = 0 := Hle_coeff_zero hA M
  have hpow_expand : ∀ s : ℕ, ((H_ps A) ^ s).coeff (n - 1) =
      (Hle A M ^ s).coeff (n - 1) +
      (if 1 ≤ s then (s : ℚ) * (Hle A M ^ (s - 1) * Hgt A M).coeff (n - 1) else 0) := by
    intro s
    rw [hH_eq, add_comm (Hle A M) (Hgt A M), add_pow, map_sum]
    rcases s with _ | s
    · simp
    · have h2_lt : n - 1 < 2 * (M + 1) := by dsimp [M]; omega
      have hzero : ∀ q ∈ Finset.range (s + 2), q ≥ 2 →
          (Hgt A M ^ q * Hle A M ^ (s + 1 - q) * ((Nat.choose (s + 1) q : ℕ) : PowerSeries ℚ)).coeff (n - 1) = 0 := by
        intro q _ hq2
        have heq : Hgt A M ^ q * Hle A M ^ (s + 1 - q) * ((Nat.choose (s + 1) q : ℕ) : PowerSeries ℚ) =
            (Nat.choose (s + 1) q : ℕ) • (Hle A M ^ (s + 1 - q) * Hgt A M ^ q) := by
          rw [nsmul_eq_mul]; ring
        rw [heq, map_nsmul, nsmul_eq_mul, coeff_mul_eq_range]
        have hsum0 : ∑ i ∈ Finset.range (n - 1 + 1),
            (Hle A M ^ (s + 1 - q)).coeff i * (Hgt A M ^ q).coeff (n - 1 - i) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hlt : n - 1 - i < q * (M + 1) := by
            have h2q : 2 * (M + 1) ≤ q * (M + 1) := Nat.mul_le_mul_right _ hq2
            omega
          rw [coeff_pow_Hgt_eq_zero A M q (n - 1 - i) hlt, mul_zero]
        rw [hsum0, mul_zero]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have htail0 : ∑ q ∈ Finset.range s,
          (Hgt A M ^ (q + 1 + 1) * Hle A M ^ (s + 1 - (q + 1 + 1)) *
            ((Nat.choose (s + 1) (q + 1 + 1) : ℕ) : PowerSeries ℚ)).coeff (n - 1) = 0 :=
        Finset.sum_eq_zero fun q hq => hzero (q + 2) (Finset.mem_range.mpr (by
          have := Finset.mem_range.mp hq; omega)) (by omega)
      simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one,
        pow_one] at *
      rw [htail0, zero_add]
      simp only [zero_add, pow_one]
      have heq0 : (Hle A M ^ (s + 1) * 1).coeff (n - 1) = (Hle A M ^ (s + 1)).coeff (n - 1) := by
        rw [mul_one]
      have heq1 : (Hgt A M * Hle A M ^ s * ((Nat.choose (s + 1) 1 : ℕ) : PowerSeries ℚ)).coeff (n - 1) =
          ((s + 1 : ℕ) : ℚ) * (Hle A M ^ s * Hgt A M).coeff (n - 1) := by
        rw [Nat.choose_one_right]
        have h' : Hgt A M * Hle A M ^ s * ((s + 1 : ℕ) : PowerSeries ℚ) =
            (s + 1 : ℕ) • (Hle A M ^ s * Hgt A M) := by
          rw [nsmul_eq_mul]; ring
        rw [h', map_nsmul, nsmul_eq_mul]
      rw [Nat.add_sub_cancel, if_pos (by omega : 1 ≤ s + 1), heq0, heq1]
      ring
  have hsplit_q : (n : ℚ) * A.coeff n =
      (Vle A M ^ n).coeff (n - 1) +
      (n : ℚ) * ∑ r ∈ Finset.range (n - 1 - M),
        (Vle A M ^ (n + 1)).coeff r * (H_ps A).coeff (n - 1 - r) := by
    rw [hlag]
    simp_rw [hpow_expand, mul_add, Finset.sum_add_distrib]
    have hVle_n : ∑ s ∈ Finset.range n, (Nat.choose (n - 1 + s) s : ℚ) * (Hle A M ^ s).coeff (n - 1) =
        (Vle A M ^ n).coeff (n - 1) := by
      rw [show Vle A M ^ n = Vle A M ^ ((n - 1) + 1) by rw [← hn1],
        Vle, invOneSub_pow_coeff hHle0 (n - 1) (n - 1), ← hn1]
    rw [hVle_n]
    congr 1
    nth_rw 1 [hn1]
    rw [Finset.sum_range_succ', if_neg (by omega), mul_zero, add_zero]
    have hterm_s : ∀ t ∈ Finset.range (n - 1),
        (Nat.choose (n - 1 + (t + 1)) (t + 1) : ℚ) *
          (if 1 ≤ t + 1 then ((t + 1 : ℕ) : ℚ) * (Hle A M ^ (t + 1 - 1) * Hgt A M).coeff (n - 1) else 0) =
        (n : ℚ) * ((Nat.choose (n + t) t : ℚ) * (Hle A M ^ t * Hgt A M).coeff (n - 1)) := by
      intro t _
      rw [if_pos (by omega), Nat.add_sub_cancel]
      have hch : (Nat.choose (n - 1 + (t + 1)) (t + 1) : ℚ) * ((t + 1 : ℕ) : ℚ) =
          (n : ℚ) * (Nat.choose (n + t) t : ℚ) := by
        rw [show n - 1 + (t + 1) = n + t by omega]
        exact_mod_cast choose_succ_mul_succ n t
      calc (Nat.choose (n - 1 + (t + 1)) (t + 1) : ℚ) *
            (((t + 1 : ℕ) : ℚ) * (Hle A M ^ t * Hgt A M).coeff (n - 1))
          = ((Nat.choose (n - 1 + (t + 1)) (t + 1) : ℚ) * ((t + 1 : ℕ) : ℚ)) *
              (Hle A M ^ t * Hgt A M).coeff (n - 1) := by ring
        _ = (n : ℚ) * ((Nat.choose (n + t) t : ℚ) * (Hle A M ^ t * Hgt A M).coeff (n - 1)) := by
            rw [hch]; ring
    rw [Finset.sum_congr rfl hterm_s, ← Finset.mul_sum]
    congr 1
    have hmul_sum : ∑ t ∈ Finset.range (n - 1),
          (Nat.choose (n + t) t : ℚ) * (Hle A M ^ t * Hgt A M).coeff (n - 1) =
        ∑ t ∈ Finset.range (n - 1), ∑ r ∈ Finset.range (n - 1 - M),
          (Nat.choose (n + t) t : ℚ) * (Hle A M ^ t).coeff r * (Hgt A M).coeff (n - 1 - r) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [coeff_mul_eq_range, Finset.mul_sum]
      simp_rw [← mul_assoc]
      symm
      refine Finset.sum_subset (Finset.range_mono (show n - 1 - M ≤ n - 1 + 1 by
        have : M = (n - 1) / 2 := rfl; omega)) fun r hr hnr => ?_
      rw [Finset.mem_range] at hr hnr
      have hleM : ¬ M < n - 1 - r := by omega
      simp only [Hgt, coeff_mk, hleM, ↓reduceIte, mul_zero]
    rw [hmul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' : r < n - 1 - M := Finset.mem_range.mp hr
    have hMlt : M < n - 1 - r := by omega
    have hHgt_r : (Hgt A M).coeff (n - 1 - r) = (H_ps A).coeff (n - 1 - r) := by
      simp [Hgt, hMlt]
    rw [hHgt_r]
    have hsum_t : ∑ t ∈ Finset.range (n - 1),
          (Nat.choose (n + t) t : ℚ) * (Hle A M ^ t).coeff r * (H_ps A).coeff (n - 1 - r) =
        (Vle A M ^ (n + 1)).coeff r * (H_ps A).coeff (n - 1 - r) := by
      rw [← Finset.sum_mul]
      congr 1
      rw [Vle, invOneSub_pow_coeff hHle0 n r]
      symm
      refine Finset.sum_subset (Finset.range_mono (by have : M = (n - 1) / 2 := rfl; omega)) fun t ht hnt => ?_
      have hlt : r < t := by rw [Finset.mem_range] at ht hnt; omega
      rw [coeff_pow_eq_zero_of_lt hHle0 hlt, mul_zero]
    exact hsum_t
  have hsplitR := congr_arg (Rat.cast : ℚ → ℝ) hsplit_q
  push_cast at hsplitR
  change (n : ℝ) * aR A n = ((Vle A M ^ n).coeff (n - 1) : ℝ) +
    (n : ℝ) * ∑ r ∈ Finset.range (n - 1 - M),
      ((Vle A M ^ (n + 1)).coeff r : ℝ) * ((H_ps A).coeff (n - 1 - r) : ℝ) at hsplitR
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  calc aR A n = ((n : ℝ) * aR A n) / (n : ℝ) := by field_simp [hn_pos.ne']
    _ = (((Vle A M ^ n).coeff (n - 1) : ℝ) +
          (n : ℝ) * ∑ r ∈ Finset.range (n - 1 - M),
            ((Vle A M ^ (n + 1)).coeff r : ℝ) * ((H_ps A).coeff (n - 1 - r) : ℝ)) / (n : ℝ) := by
        rw [hsplitR]
    _ = ((Vle A M ^ n).coeff (n - 1) : ℝ) / (n : ℝ) +
          ∑ r ∈ Finset.range (n - 1 - M),
            ((Vle A M ^ (n + 1)).coeff r : ℝ) * ((H_ps A).coeff (n - 1 - r) : ℝ) := by
        field_simp [hn_pos.ne']

noncomputable def E1 (A : PowerSeries ℚ) (n M r : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * ∑ d ∈ Finset.Icc 3 r,
    (Nat.choose (n + 1 + (r - d)) (r - d) : ℝ) * ((Htilde A M).coeff d : ℝ)

noncomputable def E2 (A : PowerSeries ℚ) (n M r : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 2 r, (Nat.choose (n + q) q : ℝ) *
    ∑ j ∈ Finset.range (r + 1),
      (Nat.choose (n + q + j) j : ℝ) * ((Htilde A M ^ q).coeff (r - j) : ℝ)

lemma E1_nonneg {A : PowerSeries ℚ} (hA : IsSol A) (n M r : ℕ) : 0 ≤ E1 A n M r := by
  unfold E1
  refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun d _ => ?_)
  exact mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast Htilde_coeff_nonneg hA M d)

lemma E2_nonneg {A : PowerSeries ℚ} (hA : IsSol A) (n M r : ℕ) : 0 ≤ E2 A n M r := by
  unfold E2
  have hpow_nn : ∀ q m : ℕ, 0 ≤ ((Htilde A M ^ q).coeff m : ℝ) := by
    intro q
    induction q with
    | zero => intro m; simp [coeff_one]; split_ifs <;> norm_num
    | succ q ihq =>
      intro m; rw [pow_succ, coeff_mul_eq_range]; push_cast
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (ihq i) (by exact_mod_cast Htilde_coeff_nonneg hA M (m - i))
  refine Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) ?_
  exact Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hpow_nn q (r - j))

lemma Vle_pow_split {A : PowerSeries ℚ} (hA : IsSol A) {n M r : ℕ} (hM : 2 ≤ M) :
    ((Vle A M ^ (n + 1)).coeff r : ℝ) =
      (Nat.choose (n + r) r : ℝ) +
      (if 2 ≤ r then 3 * ((n + 1 : ℕ) : ℝ) * (Nat.choose (n + r - 1) (r - 2) : ℝ) else 0) +
      E1 A n M r + E2 A n M r := by
  have hHle : Hle A M = X + Htilde A M := Hle_eq_X_add_Htilde hA (by omega)
  have hQ0 : (Htilde A M).coeff 0 = 0 := Htilde_coeff_zero A M
  have hv : Vle A M = invOneSub (X + Htilde A M) := by rw [Vle, hHle]
  have hc_q : (Vle A M ^ (n + 1)).coeff r =
      ∑ q ∈ Finset.range (r + 1), (Nat.choose (n + q) q : ℚ) *
        ∑ j ∈ Finset.range (r + 1), (Nat.choose (n + q + j) j : ℚ) * (Htilde A M ^ q).coeff (r - j) := by
    rw [hv]
    exact invOneSub_add_X_pow_coeff hQ0 n r
  have hc := congr_arg (Rat.cast : ℚ → ℝ) hc_q
  push_cast at hc
  rw [hc, Finset.sum_range_succ']
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, coeff_one]
  have hq0 : ∑ j ∈ Finset.range (r + 1),
      (Nat.choose (n + j) j : ℝ) * (((if r - j = 0 then (1 : ℚ) else 0) : ℚ) : ℝ) =
      (Nat.choose (n + r) r : ℝ) := by
    rw [Finset.sum_range_succ]
    have h0 : ∑ j ∈ Finset.range r,
        (Nat.choose (n + j) j : ℝ) * (((if r - j = 0 then (1 : ℚ) else 0) : ℚ) : ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj => by
        rw [if_neg (by rw [Finset.mem_range] at hj; omega), Rat.cast_zero, mul_zero]
    rw [h0, zero_add, Nat.sub_self, if_pos rfl, Rat.cast_one, mul_one]
  rw [hq0]
  rcases r with _ | r
  · simp [E1, E2]
  · rw [Finset.sum_range_succ']
    have hq1_term : (Nat.choose (n + 1) 1 : ℝ) *
        ∑ j ∈ Finset.range (r + 1 + 1),
          (Nat.choose (n + 1 + j) j : ℝ) * (((Htilde A M ^ 1).coeff (r + 1 - j) : ℚ) : ℝ) =
        (if 2 ≤ r + 1 then 3 * ((n + 1 : ℕ) : ℝ) * (Nat.choose (n + (r + 1) - 1) (r + 1 - 2) : ℝ) else 0) +
          E1 A n M (r + 1) := by
      simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, pow_one]
      have hreindex : ∑ j ∈ Finset.range (r + 1 + 1),
            (Nat.choose (n + 1 + j) j : ℝ) * ((Htilde A M).coeff (r + 1 - j) : ℝ) =
          ∑ d ∈ Finset.range (r + 1 + 1),
            (Nat.choose (n + 1 + (r + 1 - d)) (r + 1 - d) : ℝ) * ((Htilde A M).coeff d : ℝ) := by
        refine Finset.sum_bij (fun j _ => r + 1 - j) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
        · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_range] at hj1 hj2; omega
        · intro d hd; simp only [Finset.mem_range] at hd
          exact ⟨r + 1 - d, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j hj; simp only [Finset.mem_range] at hj
          rw [show r + 1 - (r + 1 - j) = j by omega]
      rw [hreindex, Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Htilde_coeff_zero, Rat.cast_zero, mul_zero, add_zero]
      rw [Htilde_coeff_one, Rat.cast_zero, mul_zero, add_zero]
      rcases r with _ | r
      · simp [E1]
      · rw [Finset.sum_range_succ']
        have h2 : 2 ≤ r + 1 + 1 := by omega
        rw [if_pos h2, Htilde_coeff_two hA hM]
        have hsub2 : r + 1 + 1 - 2 = r := by omega
        have hsub1 : n + (r + 1 + 1) - 1 = n + 1 + r := by omega
        rw [hsub2, hsub1]
        have hIcc : Finset.Icc 3 (r + 1 + 1) = Finset.image (fun d => d + 3) (Finset.range r) := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h3, hle⟩; exact ⟨d - 3, by omega, by omega⟩
          · rintro ⟨a, ha, rfl⟩; omega
        have hE1_eq : E1 A n M (r + 1 + 1) = ((n + 1 : ℕ) : ℝ) *
            ∑ d ∈ Finset.range r,
              (Nat.choose (n + 1 + (r + 1 + 1 - (d + 1 + 1 + 1))) (r + 1 + 1 - (d + 1 + 1 + 1)) : ℝ) *
                ((Htilde A M).coeff (d + 1 + 1 + 1) : ℝ) := by
          unfold E1
          rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
        rw [hE1_eq]
        push_cast
        ring
    have hq2_eq : ∑ q ∈ Finset.range r,
        (Nat.choose (n + (q + 1 + 1)) (q + 1 + 1) : ℝ) *
          ∑ j ∈ Finset.range (r + 1 + 1),
            (Nat.choose (n + (q + 1 + 1) + j) j : ℝ) *
              (((Htilde A M ^ (q + 1 + 1)).coeff (r + 1 - j) : ℚ) : ℝ) =
        E2 A n M (r + 1) := by
      unfold E2
      have hIcc : Finset.Icc 2 (r + 1) = Finset.image (fun q => q + 2) (Finset.range r) := by
        ext q; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h2, hle⟩; exact ⟨q - 2, by omega, by omega⟩
        · rintro ⟨a, ha, rfl⟩; omega
      rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
    rw [hq1_term, hq2_eq]
    ring

lemma pow_mul_geom_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (p : ℕ) :
    ∃ C r : ℝ, 0 < C ∧ 0 ≤ r ∧ r < 1 ∧ ∀ m : ℕ, (m : ℝ) ^ p * δ ^ m ≤ C * r ^ m := by
  let y : ℝ := (1 - δ) / 2
  have hy0 : 0 < y := by dsimp [y]; linarith
  have hy_le : y ≤ 1 / 2 := by dsimp [y]; linarith
  have h1y : 0 < 1 - y := by linarith
  let r : ℝ := δ * Real.exp y
  have hr0 : 0 ≤ r := mul_nonneg hδ0 (Real.exp_pos y).le
  have hexp_y : Real.exp y ≤ (1 - y)⁻¹ := by
    have h1 := Real.add_one_le_exp (-y)
    have h2 : 1 - y ≤ (Real.exp y)⁻¹ := by
      rw [Real.exp_neg] at h1
      linarith
    rw [← inv_inv (Real.exp y)]
    exact inv_anti₀ h1y h2
  have hr1 : r < 1 := by
    have hδ_eq : δ = 1 - 2 * y := by dsimp [y]; ring
    calc r = δ * Real.exp y := rfl
      _ ≤ δ * (1 - y)⁻¹ := mul_le_mul_of_nonneg_left hexp_y hδ0
      _ = (1 - 2 * y) / (1 - y) := by rw [hδ_eq, div_eq_mul_inv]
      _ < 1 := by rw [div_lt_one h1y]; linarith
  refine ⟨(p.factorial : ℝ) / y ^ p, r, by positivity, hr0, hr1, fun m => ?_⟩
  have hsum := Real.sum_le_exp_of_nonneg (x := y * (m : ℝ)) (by positivity) (p + 1)
  have hterm : (y * (m : ℝ)) ^ p / (p.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (p + 1), (y * (m : ℝ)) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ => (y * (m : ℝ)) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self p))
  have hexp_m : Real.exp (y * (m : ℝ)) = (Real.exp y) ^ m := by
    rw [mul_comm, Real.exp_nat_mul]
  have hpow_le : (m : ℝ) ^ p ≤ ((p.factorial : ℝ) / y ^ p) * (Real.exp y) ^ m := by
    have h1 : (y * (m : ℝ)) ^ p / (p.factorial : ℝ) ≤ (Real.exp y) ^ m := hterm.trans (hsum.trans_eq hexp_m)
    rw [mul_pow, div_le_iff₀ (by positivity)] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hy0 p)]
    linarith
  calc (m : ℝ) ^ p * δ ^ m
      ≤ (((p.factorial : ℝ) / y ^ p) * (Real.exp y) ^ m) * δ ^ m :=
        mul_le_mul_of_nonneg_right hpow_le (pow_nonneg hδ0 m)
    _ = ((p.factorial : ℝ) / y ^ p) * (δ * Real.exp y) ^ m := by
        rw [mul_pow]; ring

lemma sum_pow_mul_geom_bound {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (p : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, ∑ m ∈ Finset.range N, (m : ℝ) ^ p * δ ^ m ≤ K := by
  obtain ⟨C, r, hC, hr0, hr1, hle⟩ := pow_mul_geom_le hδ0 hδ1 p
  have h1r : 0 < 1 - r := by linarith
  have hgeom : ∀ N : ℕ, ∑ m ∈ Finset.range N, r ^ m ≤ (1 - r)⁻¹ := by
    intro N
    have hg : (1 - r) * ∑ m ∈ Finset.range N, r ^ m = 1 - r ^ N := by
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    rw [inv_eq_one_div, le_div_iff₀ h1r]
    linarith [pow_nonneg hr0 N]
  refine ⟨C / (1 - r), div_pos hC h1r, fun N => ?_⟩
  calc ∑ m ∈ Finset.range N, (m : ℝ) ^ p * δ ^ m
      ≤ ∑ m ∈ Finset.range N, C * r ^ m := Finset.sum_le_sum fun m _ => hle m
    _ = C * ∑ m ∈ Finset.range N, r ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left (hgeom N) hC.le
    _ = C / (1 - r) := (div_eq_mul_inv C (1 - r)).symm

lemma summable_pow_mul_geom {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (p : ℕ) :
    Summable (fun m : ℕ => (m : ℝ) ^ p * δ ^ m) := by
  obtain ⟨C, r, _, hr0, hr1, hle⟩ := pow_mul_geom_le hδ0 hδ1 p
  exact Summable.of_nonneg_of_le (fun m => by positivity) hle
    ((summable_geometric_of_lt_one hr0 hr1).mul_left C)

lemma choose_succ_ge_succ {j i : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    j + 1 ≤ Nat.choose (j + 1) i := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le hi with rfl | hi2
    · simp
    · rcases eq_or_lt_of_le hij with rfl | hij_lt
      · simp
      · rw [show (j + 1 + 1) = (j + 1) + 1 by rfl, show i = (i - 1) + 1 by omega, Nat.choose_succ_succ]
        have h1 : 1 ≤ Nat.choose (j + 1) (i - 1) := Nat.choose_pos (by omega)
        have h2 : j + 1 ≤ Nat.choose (j + 1) i := ih (by omega) (by omega)
        rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hi]
        omega

lemma fac_mul_fac_le_fac {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    i.factorial * (j + 1 - i).factorial ≤ j.factorial := by
  have hch : j + 1 ≤ Nat.choose (j + 1) i := choose_succ_ge_succ hi hij
  have hfac := Nat.choose_mul_factorial_mul_factorial (show i ≤ j + 1 by omega)
  have hmul : i.factorial * (j + 1 - i).factorial * (j + 1) ≤ (j + 1) * j.factorial := by
    calc i.factorial * (j + 1 - i).factorial * (j + 1)
        ≤ i.factorial * (j + 1 - i).factorial * Nat.choose (j + 1) i :=
          Nat.mul_le_mul_left _ hch
      _ = Nat.choose (j + 1) i * i.factorial * (j + 1 - i).factorial := by ring
      _ = (j + 1).factorial := hfac
      _ = (j + 1) * j.factorial := Nat.factorial_succ j
  have hmul2 : (j + 1) * (i.factorial * (j + 1 - i).factorial) ≤ (j + 1) * j.factorial := by
    linarith
  exact Nat.le_of_mul_le_mul_left hmul2 (by omega)

lemma H_coeff_le_of_exp {A : PowerSeries ℚ} (hA : IsSol A) {C R : ℝ}
    (hC : 1 ≤ C) (hR : 1 ≤ R) (hbd : ∀ m ≥ 1, aR A m ≤ C * (m.factorial : ℝ) * R ^ m) :
    ∀ j ≥ 1, ((H_ps A).coeff j : ℝ) ≤ C ^ 2 * R * (j : ℝ) ^ 2 * (j.factorial : ℝ) * R ^ j := by
  intro j hj1
  have hsym := congr_arg (Rat.cast : ℚ → ℝ) (H_coeff_symm hA hj1)
  push_cast at hsym
  have hsym' : ((H_ps A).coeff j : ℝ) =
      ((j : ℝ) + 1) / 2 * ∑ i ∈ Finset.Icc 1 j, aR A i * aR A (j + 1 - i) := hsym
  rw [hsym']
  have hsum_le : ∑ i ∈ Finset.Icc 1 j, aR A i * aR A (j + 1 - i) ≤
      (j : ℝ) * (C ^ 2 * (j.factorial : ℝ) * R ^ (j + 1)) := by
    calc ∑ i ∈ Finset.Icc 1 j, aR A i * aR A (j + 1 - i)
        ≤ ∑ _i ∈ Finset.Icc 1 j, C ^ 2 * (j.factorial : ℝ) * R ^ (j + 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hij : i ≤ j := (Finset.mem_Icc.mp hi).2
          have h1 := hbd i hi1
          have h2 := hbd (j + 1 - i) (by omega)
          have h1_nn : 0 ≤ aR A i := (aR_pos hA hi1).le
          have h2_nn : 0 ≤ aR A (j + 1 - i) := (aR_pos hA (by omega)).le
          have hfac : (i.factorial : ℝ) * ((j + 1 - i).factorial : ℝ) ≤ (j.factorial : ℝ) := by
            exact_mod_cast fac_mul_fac_le_fac hi1 hij
          have hpow : R ^ i * R ^ (j + 1 - i) = R ^ (j + 1) := by
            rw [← pow_add]; congr 1; omega
          calc aR A i * aR A (j + 1 - i)
              ≤ (C * (i.factorial : ℝ) * R ^ i) * (C * ((j + 1 - i).factorial : ℝ) * R ^ (j + 1 - i)) :=
                mul_le_mul h1 h2 h2_nn (by positivity)
            _ = C ^ 2 * ((i.factorial : ℝ) * ((j + 1 - i).factorial : ℝ)) * (R ^ i * R ^ (j + 1 - i)) := by ring
            _ ≤ C ^ 2 * (j.factorial : ℝ) * R ^ (j + 1) := by rw [hpow]; gcongr
      _ = (j : ℝ) * (C ^ 2 * (j.factorial : ℝ) * R ^ (j + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; simp
  have hj_half : ((j : ℝ) + 1) / 2 ≤ (j : ℝ) := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    linarith
  calc ((j : ℝ) + 1) / 2 * ∑ i ∈ Finset.Icc 1 j, aR A i * aR A (j + 1 - i)
      ≤ ((j : ℝ) + 1) / 2 * ((j : ℝ) * (C ^ 2 * (j.factorial : ℝ) * R ^ (j + 1))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (j : ℝ) * ((j : ℝ) * (C ^ 2 * (j.factorial : ℝ) * R ^ (j + 1))) := by gcongr
    _ = C ^ 2 * R * (j : ℝ) ^ 2 * (j.factorial : ℝ) * R ^ j := by rw [pow_succ]; ring

lemma Htilde_sum_bound {A : PowerSeries ℚ} (hA : IsSol A) {C R θ : ℝ}
    (hC : 1 ≤ C) (hR : 1 ≤ R) (hbd : ∀ m ≥ 1, aR A m ≤ C * (m.factorial : ℝ) * R ^ m)
    (hθ0 : 0 < θ) (hθ : R * θ < 2 * Real.exp 1) (k0 : ℕ) (hk0 : 1 ≤ k0) :
    ∃ C_Q : ℝ, 0 < C_Q ∧ ∀ n ≥ 5,
      ∑ j ∈ Finset.Icc k0 ((n - 1) / 2), ((H_ps A).coeff j : ℝ) * (θ / (n : ℝ)) ^ j ≤ C_Q / (n : ℝ) ^ k0 := by
  let c : ℝ := R * θ / Real.exp 1
  have hc0 : 0 < c := div_pos (mul_pos (by linarith) hθ0) (Real.exp_pos 1)
  have hc2 : c < 2 := (div_lt_iff₀ (Real.exp_pos 1)).mpr (by linarith)
  let δ : ℝ := max (1 / 4) (c / 2)
  have hδ0 : 0 ≤ δ := le_trans (by norm_num) (le_max_left _ _)
  have hδ14 : 1 / 4 ≤ δ := le_max_left _ _
  have hδc : c / 2 ≤ δ := le_max_right _ _
  have hδ1 : δ < 1 := max_lt (by norm_num) (by linarith)
  obtain ⟨K, hK_pos, hK⟩ := sum_pow_mul_geom_bound hδ0 hδ1 (k0 + 3)
  let C_Q : ℝ := C ^ 2 * R * Real.exp 1 * (4 * c) ^ k0 * (k0 : ℝ) ^ (k0 + 3) * 4 * K
  refine ⟨C_Q, by positivity, fun n hn5 => ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let M : ℕ := (n - 1) / 2
  have hterm : ∀ j ∈ Finset.Icc k0 M,
      ((H_ps A).coeff j : ℝ) * (θ / (n : ℝ)) ^ j ≤
        (C ^ 2 * R * Real.exp 1 * (4 * c) ^ k0 * (k0 : ℝ) ^ (k0 + 3) * 4 / (n : ℝ) ^ k0) *
          (((j - k0 + 1 : ℕ) : ℝ) ^ (k0 + 3) * δ ^ (j - k0 + 1)) := by
    intro j hj
    have hj_k0 : k0 ≤ j := (Finset.mem_Icc.mp hj).1
    have hj_M : j ≤ M := (Finset.mem_Icc.mp hj).2
    have hj1 : 1 ≤ j := by omega
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast hj1
    have hHj := H_coeff_le_of_exp hA hC hR hbd j hj1
    have hfac := factorial_le_exp_mul j hj1
    let x : ℝ := c * (j : ℝ) / (n : ℝ)
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have h2jn : 2 * (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 * j ≤ n by dsimp [M] at hj_M; omega)
    have hx_le_c2 : x ≤ c / 2 := by
      dsimp [x]
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hx_le_δ : x ≤ δ := hx_le_c2.trans hδc
    have hxj : x ^ j ≤ (4 * c * (j : ℝ) / (n : ℝ)) ^ k0 * δ ^ (j - k0) := by
      have hsplit : x ^ j = x ^ k0 * x ^ (j - k0) := by
        rw [← pow_add]; congr 1; omega
      have hpow_tail : x ^ (j - k0) ≤ δ ^ (j - k0) := pow_le_pow_left₀ hx0 hx_le_δ _
      have hpow_head : x ^ k0 ≤ (4 * c * (j : ℝ) / (n : ℝ)) ^ k0 := by
        by_cases hx14 : x ≤ 1 / 4
        · refine pow_le_pow_left₀ hx0 ?_ k0
          dsimp [x]
          gcongr
          linarith
        · have hx_gt : 1 / 4 < x := lt_of_not_ge hx14
          have h1_le : 1 ≤ 4 * c * (j : ℝ) / (n : ℝ) := by
            dsimp [x] at hx_gt
            rw [show 4 * c * (j : ℝ) / (n : ℝ) = 4 * (c * (j : ℝ) / (n : ℝ)) by ring]
            linarith
          have hx_le1 : x ≤ 1 := hx_le_δ.trans hδ1.le
          calc x ^ k0 ≤ 1 ^ k0 := pow_le_pow_left₀ hx0 hx_le1 k0
            _ = 1 := one_pow k0
            _ ≤ (4 * c * (j : ℝ) / (n : ℝ)) ^ k0 := one_le_pow₀ h1_le
      calc x ^ j = x ^ k0 * x ^ (j - k0) := hsplit
        _ ≤ (4 * c * (j : ℝ) / (n : ℝ)) ^ k0 * δ ^ (j - k0) :=
          mul_le_mul hpow_head hpow_tail (pow_nonneg hx0 _) (by positivity)
    have hjk0 : (j : ℝ) ≤ (k0 : ℝ) * ((j - k0 + 1 : ℕ) : ℝ) := by
      have hnat : j ≤ k0 * (j - k0 + 1) := by
        have h1 : j = (j - k0) + k0 := by omega
        have h2 : j - k0 ≤ k0 * (j - k0) := Nat.le_mul_of_pos_left _ hk0
        nlinarith
      exact_mod_cast hnat
    have hjpow : (j : ℝ) ^ (k0 + 3) ≤ (k0 : ℝ) ^ (k0 + 3) * ((j - k0 + 1 : ℕ) : ℝ) ^ (k0 + 3) := by
      calc (j : ℝ) ^ (k0 + 3)
          ≤ ((k0 : ℝ) * ((j - k0 + 1 : ℕ) : ℝ)) ^ (k0 + 3) :=
            pow_le_pow_left₀ hj_pos.le hjk0 (k0 + 3)
        _ = (k0 : ℝ) ^ (k0 + 3) * ((j - k0 + 1 : ℕ) : ℝ) ^ (k0 + 3) := mul_pow _ _ _
    have hδ_step : δ ^ (j - k0) ≤ 4 * δ ^ (j - k0 + 1) := by
      rw [pow_succ]
      calc δ ^ (j - k0) = (4 * (1 / 4)) * δ ^ (j - k0) := by ring
        _ ≤ (4 * δ) * δ ^ (j - k0) := by gcongr
        _ = 4 * (δ ^ (j - k0) * δ) := by ring
    have hexp_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    calc ((H_ps A).coeff j : ℝ) * (θ / (n : ℝ)) ^ j
        ≤ (C ^ 2 * R * (j : ℝ) ^ 2 * (j.factorial : ℝ) * R ^ j) * (θ / (n : ℝ)) ^ j := by
          gcongr
      _ ≤ (C ^ 2 * R * (j : ℝ) ^ 2 * (Real.exp 1 * (j : ℝ) * ((j : ℝ) / Real.exp 1) ^ j) * R ^ j) *
            (θ / (n : ℝ)) ^ j := by gcongr
      _ = (C ^ 2 * R * Real.exp 1) * (j : ℝ) ^ 3 * x ^ j := by
          dsimp [x, c]
          rw [div_pow, div_pow, div_pow, mul_pow, div_pow]
          field_simp [hexp_ne, hn_pos.ne']
          ring
      _ ≤ (C ^ 2 * R * Real.exp 1) * (j : ℝ) ^ 3 *
            ((4 * c * (j : ℝ) / (n : ℝ)) ^ k0 * δ ^ (j - k0)) := by gcongr
      _ = (C ^ 2 * R * Real.exp 1 * (4 * c) ^ k0 / (n : ℝ) ^ k0) *
            ((j : ℝ) ^ (k0 + 3) * δ ^ (j - k0)) := by
          rw [mul_div_assoc, mul_pow, div_pow, pow_add]
          ring
      _ ≤ (C ^ 2 * R * Real.exp 1 * (4 * c) ^ k0 / (n : ℝ) ^ k0) *
            (((k0 : ℝ) ^ (k0 + 3) * ((j - k0 + 1 : ℕ) : ℝ) ^ (k0 + 3)) * (4 * δ ^ (j - k0 + 1))) := by
          gcongr
      _ = (C ^ 2 * R * Real.exp 1 * (4 * c) ^ k0 * (k0 : ℝ) ^ (k0 + 3) * 4 / (n : ℝ) ^ k0) *
            (((j - k0 + 1 : ℕ) : ℝ) ^ (k0 + 3) * δ ^ (j - k0 + 1)) := by ring
  by_cases hkM : k0 ≤ M
  · have hsum_tail : ∑ j ∈ Finset.Icc k0 M, ((j - k0 + 1 : ℕ) : ℝ) ^ (k0 + 3) * δ ^ (j - k0 + 1) ≤ K := by
      have hbij : ∑ j ∈ Finset.Icc k0 M, ((j - k0 + 1 : ℕ) : ℝ) ^ (k0 + 3) * δ ^ (j - k0 + 1) =
          ∑ m ∈ Finset.Icc 1 (M - k0 + 1), (m : ℝ) ^ (k0 + 3) * δ ^ m := by
        refine Finset.sum_bij (fun j _ => j - k0 + 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Icc] at hj1 hj2; omega
        · intro m hm; simp only [Finset.mem_Icc] at hm
          exact ⟨m - 1 + k0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j _; rfl
      rw [hbij]
      have hsub : Finset.Icc 1 (M - k0 + 1) ⊆ Finset.range (M - k0 + 2) := by
        intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (hK (M - k0 + 2))
    calc ∑ j ∈ Finset.Icc k0 M, ((H_ps A).coeff j : ℝ) * (θ / (n : ℝ)) ^ j
        ≤ ∑ j ∈ Finset.Icc k0 M,
            (C ^ 2 * R * Real.exp 1 * (4 * c) ^ k0 * (k0 : ℝ) ^ (k0 + 3) * 4 / (n : ℝ) ^ k0) *
              (((j - k0 + 1 : ℕ) : ℝ) ^ (k0 + 3) * δ ^ (j - k0 + 1)) :=
          Finset.sum_le_sum hterm
      _ = (C ^ 2 * R * Real.exp 1 * (4 * c) ^ k0 * (k0 : ℝ) ^ (k0 + 3) * 4 / (n : ℝ) ^ k0) *
            ∑ j ∈ Finset.Icc k0 M, ((j - k0 + 1 : ℕ) : ℝ) ^ (k0 + 3) * δ ^ (j - k0 + 1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (C ^ 2 * R * Real.exp 1 * (4 * c) ^ k0 * (k0 : ℝ) ^ (k0 + 3) * 4 / (n : ℝ) ^ k0) * K :=
          mul_le_mul_of_nonneg_left hsum_tail (by positivity)
      _ = C_Q / (n : ℝ) ^ k0 := by dsimp [C_Q]; ring
  · have hemp : Finset.Icc k0 M = ∅ := Finset.Icc_eq_empty hkM
    rw [hemp, Finset.sum_empty]
    positivity

lemma Hle_sum_bound {A : PowerSeries ℚ} (hA : IsSol A) {C R θ : ℝ}
    (hC : 1 ≤ C) (hR : 1 ≤ R) (hbd : ∀ m ≥ 1, aR A m ≤ C * (m.factorial : ℝ) * R ^ m)
    (hθ0 : 0 < θ) (hθ : R * θ < 2 * Real.exp 1) :
    ∃ N1 : ℕ, 5 ≤ N1 ∧ ∀ n ≥ N1,
      let M := (n - 1) / 2
      ∑ j ∈ Finset.range (n + 1), ((Hle A M).coeff j : ℝ) * (θ / (n : ℝ)) ^ j ≤ (θ + 1) / (n : ℝ) ∧
        (θ + 1) / (n : ℝ) ≤ 1 / 2 := by
  obtain ⟨C_Q2, hCQ2, hQ2⟩ := Htilde_sum_bound hA hC hR hbd hθ0 hθ 2 (by omega)
  let N1 : ℕ := max 5 (Nat.ceil (max C_Q2 (2 * (θ + 1))) + 1)
  refine ⟨N1, le_max_left _ _, fun n hn => ?_⟩
  intro M
  have hn5 : 5 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge : max C_Q2 (2 * (θ + 1)) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (max C_Q2 (2 * (θ + 1))) + 1 ≤ n := (le_max_right _ _).trans hn
    have h2 : (Nat.ceil (max C_Q2 (2 * (θ + 1))) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil _ ≤ n)
    exact (Nat.le_ceil _).trans h2
  have hCQ2_le : C_Q2 ≤ (n : ℝ) := (le_max_left _ _).trans hn_ge
  have hθ_le : 2 * (θ + 1) ≤ (n : ℝ) := (le_max_right _ _).trans hn_ge
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hMn : M ≤ n := by dsimp [M]; omega
  have hsum_split : ∑ j ∈ Finset.range (n + 1), ((Hle A M).coeff j : ℝ) * (θ / (n : ℝ)) ^ j =
      θ / (n : ℝ) + ∑ j ∈ Finset.Icc 2 M, ((H_ps A).coeff j : ℝ) * (θ / (n : ℝ)) ^ j := by
    have hsub : Finset.range (M + 1) ⊆ Finset.range (n + 1) := Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub (fun j hj hnj => by
      have hMj : M < j := by rw [Finset.mem_range] at hj hnj; omega
      simp [Hle, show ¬ (j ≤ M) by omega])]
    have hcast_eq : ∀ j : ℕ, (((if j ≤ M then (H_ps A).coeff j else 0 : ℚ) : ℝ)) =
        if j ≤ M then ((H_ps A).coeff j : ℝ) else 0 := fun j => by split_ifs <;> simp
    simp_rw [Hle, coeff_mk, hcast_eq]
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_le, ↓reduceIte, H_coeff_zero hA, Rat.cast_zero, zero_mul, add_zero, pow_zero]
    have hIcc : Finset.Icc 2 M = Finset.image (fun j => j + 2) (Finset.range (M - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h2, hM⟩; exact ⟨j - 2, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    have hsum_eq : ∑ j ∈ Finset.range (M - 1),
          (if j + 1 + 1 ≤ M then ((H_ps A).coeff (j + 1 + 1) : ℝ) else 0) * (θ / (n : ℝ)) ^ (j + 1 + 1) =
        ∑ j ∈ Finset.Icc 2 M, ((H_ps A).coeff j : ℝ) * (θ / (n : ℝ)) ^ j := by
      rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < M - 1 := Finset.mem_range.mp hj
      have hj2 : j + 2 ≤ M := by omega
      rw [show j + 1 + 1 = j + 2 by omega, if_pos hj2]
    have hrange_eq : ∑ j ∈ Finset.range M,
          (if j + 1 ≤ M then ((H_ps A).coeff (j + 1) : ℝ) else 0) * (θ / (n : ℝ)) ^ (j + 1) =
        (if 1 ≤ M then ((H_ps A).coeff 1 : ℝ) else 0) * (θ / (n : ℝ)) ^ 1 +
          ∑ j ∈ Finset.Icc 2 M, ((H_ps A).coeff j : ℝ) * (θ / (n : ℝ)) ^ j := by
      nth_rw 1 [show M = (M - 1) + 1 by omega]
      rw [Finset.sum_range_succ', hsum_eq, add_comm]
    rw [hrange_eq, if_pos hM1, H_coeff_one hA, Rat.cast_one, pow_one, one_mul]
  have hQ2_n := hQ2 n hn5
  have hCQ2_div : C_Q2 / (n : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    calc C_Q2 * (n : ℝ) ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hCQ2_le hn_pos.le
      _ = 1 * (n : ℝ) ^ 2 := by ring
  constructor
  · rw [hsum_split, show (θ + 1) / (n : ℝ) = θ / (n : ℝ) + 1 / (n : ℝ) by ring]
    linarith
  · rw [div_le_iff₀ hn_pos]
    linarith

lemma one_sub_inv_pow_le_exp {x θ : ℝ} {n m : ℕ} (hn : 1 ≤ n) (hx0 : 0 ≤ x)
    (hx_le : x ≤ (θ + 1) / (n : ℝ)) (hx_half : (θ + 1) / (n : ℝ) ≤ 1 / 2) (hm : m ≤ 2 * n) :
    ((1 - x) ^ m)⁻¹ ≤ Real.exp (4 * (θ + 1)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hx1 : x ≤ 1 / 2 := hx_le.trans hx_half
  have h1x_pos : 0 < 1 - x := by linarith
  have hexp := exp_neg_two_mul_le_one_sub hx0 hx1
  have hpow : Real.exp (-(2 * (m : ℝ) * x)) ≤ (1 - x) ^ m := by
    calc Real.exp (-(2 * (m : ℝ) * x))
        = Real.exp ((m : ℝ) * (-2 * x)) := by congr 1; ring
      _ = (Real.exp (-2 * x)) ^ m := Real.exp_nat_mul (-2 * x) m
      _ ≤ (1 - x) ^ m := pow_le_pow_left₀ (Real.exp_pos _).le hexp m
  have hm_le : (m : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hm
  have hθ_nn : 0 ≤ θ + 1 := by
    have hmul : 0 ≤ (θ + 1) / (n : ℝ) * (n : ℝ) := mul_nonneg (hx0.trans hx_le) hn_pos.le
    rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul
    exact hmul
  have h2mx : 2 * (m : ℝ) * x ≤ 4 * (θ + 1) := by
    calc 2 * (m : ℝ) * x ≤ 2 * (2 * (n : ℝ)) * ((θ + 1) / (n : ℝ)) := by
          gcongr
      _ = 4 * (θ + 1) := by field_simp [hn_pos.ne']; ring
  have hexp_le : Real.exp (-4 * (θ + 1)) ≤ (1 - x) ^ m := by
    calc Real.exp (-4 * (θ + 1))
        ≤ Real.exp (-(2 * (m : ℝ) * x)) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ (1 - x) ^ m := hpow
  rw [inv_eq_one_div, div_le_iff₀ (pow_pos h1x_pos m)]
  calc 1 = Real.exp (4 * (θ + 1)) * Real.exp (-4 * (θ + 1)) := by
        rw [← Real.exp_add]
        simp
    _ ≤ Real.exp (4 * (θ + 1)) * (1 - x) ^ m :=
        mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le

lemma Vle_top_bound {A : PowerSeries ℚ} (hA : IsSol A) {C R θ : ℝ}
    (hC : 1 ≤ C) (hR : 1 ≤ R) (hbd : ∀ m ≥ 1, aR A m ≤ C * (m.factorial : ℝ) * R ^ m)
    (hθ0 : 0 < θ) (hθ : R * θ < 2 * Real.exp 1) :
    ∃ N1 : ℕ, 5 ≤ N1 ∧ ∃ C_top : ℝ, 0 < C_top ∧ ∀ n ≥ N1,
      let M := (n - 1) / 2
      ((Vle A M ^ n).coeff (n - 1) : ℝ) ≤ C_top * (n.factorial : ℝ) * (Real.exp 1 / θ) ^ n := by
  obtain ⟨N1, hN1_5, hHle_bd⟩ := Hle_sum_bound hA hC hR hbd hθ0 hθ
  refine ⟨N1, hN1_5, θ * Real.exp (4 * (θ + 1)), by positivity, fun n hn => ?_⟩
  intro M
  have hn5 : 5 ≤ n := hN1_5.trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hS_le, hhalf⟩ := hHle_bd n hn
  let t : ℝ := θ / (n : ℝ)
  have ht_pos : 0 < t := div_pos hθ0 hn_pos
  let S : ℝ := ∑ j ∈ Finset.range (n + 1), ((Hle A M).coeff j : ℝ) * t ^ j
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ =>
    mul_nonneg (by exact_mod_cast Hle_coeff_nonneg hA M j) (pow_nonneg ht_pos.le j)
  have hS1 : S < 1 := lt_of_le_of_lt (hS_le.trans hhalf) (by norm_num)
  have hn_eq : n = (n - 1) + 1 := by omega
  have hV_q0 : (Vle A M ^ n).coeff (n - 1) =
      ∑ s ∈ Finset.range (n - 1 + 1), (Nat.choose (n - 1 + s) s : ℚ) * (Hle A M ^ s).coeff (n - 1) := by
    rw [show Vle A M ^ n = Vle A M ^ ((n - 1) + 1) by rw [← hn_eq],
      Vle, invOneSub_pow_coeff (Hle_coeff_zero hA M) (n - 1) (n - 1)]
  have hV_q := congr_arg (Rat.cast : ℚ → ℝ) hV_q0
  push_cast at hV_q
  rw [← hn_eq] at hV_q
  have hpow_single : ((Vle A M ^ n).coeff (n - 1) : ℝ) * t ^ (n - 1) ≤ ((1 - S) ^ n)⁻¹ := by
    rw [hV_q, Finset.sum_mul]
    have hterm : ∑ s ∈ Finset.range n,
          (Nat.choose (n - 1 + s) s : ℝ) * ((Hle A M ^ s).coeff (n - 1) : ℝ) * t ^ (n - 1) ≤
        ∑ s ∈ Finset.range n, (Nat.choose (n - 1 + s) s : ℝ) * S ^ s := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact coeff_pow_mul_pow_single_le (Hle_coeff_nonneg hA M) ht_pos.le (by omega) s
    refine hterm.trans ?_
    nth_rw 1 [hn_eq]
    exact sum_choose_mul_pow_le hS_nn hS1 n (n - 1) (by omega)
  have hinv_le : ((1 - S) ^ n)⁻¹ ≤ Real.exp (4 * (θ + 1)) :=
    one_sub_inv_pow_le_exp (by omega) hS_nn hS_le hhalf (by omega)
  have hV_mul_t : ((Vle A M ^ n).coeff (n - 1) : ℝ) * t ^ (n - 1) ≤ Real.exp (4 * (θ + 1)) :=
    hpow_single.trans hinv_le
  have ht_inv : (t ^ (n - 1))⁻¹ = θ * ((n : ℝ) / θ) ^ n / (n : ℝ) := by
    dsimp [t]
    have hn_pow : (n : ℝ) ^ n = (n : ℝ) * (n : ℝ) ^ (n - 1) := by
      conv_lhs => arg 2; rw [← Nat.sub_add_cancel (by omega : 1 ≤ n)]
      exact pow_succ' _ _
    have hθ_pow : θ ^ n = θ * θ ^ (n - 1) := by
      conv_lhs => arg 2; rw [← Nat.sub_add_cancel (by omega : 1 ≤ n)]
      exact pow_succ' _ _
    rw [div_pow, inv_div, div_pow, hn_pow, hθ_pow]
    field_simp [hθ0.ne', hn_pos.ne']
  have hfac_n := pow_div_exp_le_factorial n
  have hexp_pos : 0 < Real.exp n := Real.exp_pos _
  have hnn_le : (n : ℝ) ^ n ≤ (n.factorial : ℝ) * (Real.exp 1) ^ n := by
    rw [div_le_iff₀ hexp_pos] at hfac_n
    rwa [← Real.exp_nat_mul, mul_one]
  calc ((Vle A M ^ n).coeff (n - 1) : ℝ)
      = (((Vle A M ^ n).coeff (n - 1) : ℝ) * t ^ (n - 1)) * (t ^ (n - 1))⁻¹ := by
        field_simp [(pow_pos ht_pos (n - 1)).ne']
    _ ≤ Real.exp (4 * (θ + 1)) * (θ * ((n : ℝ) / θ) ^ n / (n : ℝ)) := by
        rw [ht_inv]
        exact mul_le_mul_of_nonneg_right hV_mul_t (by positivity)
    _ ≤ Real.exp (4 * (θ + 1)) * (θ * ((n : ℝ) / θ) ^ n / 1) := by
        have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        gcongr
    _ = θ * Real.exp (4 * (θ + 1)) * ((n : ℝ) ^ n / θ ^ n) := by rw [div_one, div_pow]; ring
    _ ≤ θ * Real.exp (4 * (θ + 1)) * (((n.factorial : ℝ) * (Real.exp 1) ^ n) / θ ^ n) := by
        gcongr
    _ = (θ * Real.exp (4 * (θ + 1))) * (n.factorial : ℝ) * (Real.exp 1 / θ) ^ n := by
        rw [div_pow]; ring

lemma fac_div_pow_le {n r : ℕ} (hr : r ≤ n / 2) :
    (n : ℝ) ^ r * ((n - r).factorial : ℝ) / (n.factorial : ℝ) ≤ 2 ^ r := by
  induction r with
  | zero => simp [div_self (by positivity : (n.factorial : ℝ) ≠ 0)]
  | succ r ih =>
    have ih' := ih (by omega)
    have hfac : ((n - r).factorial : ℝ) = ((n - r : ℕ) : ℝ) * ((n - (r + 1)).factorial : ℝ) := by
      have hsub : n - r = (n - (r + 1)) + 1 := by omega
      conv_lhs => rw [hsub, Nat.factorial_succ]
      push_cast
      rw [show ((n - (r + 1) : ℕ) : ℝ) + 1 = ((n - r : ℕ) : ℝ) by exact_mod_cast hsub.symm]
    have hne : ((n - r : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - r ≠ 0 by omega)
    have hpos : (0 : ℝ) < ((n - r : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - r by omega)
    have hratio : (n : ℝ) / ((n - r : ℕ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hpos]
      exact_mod_cast (show n ≤ 2 * (n - r) by omega)
    calc (n : ℝ) ^ (r + 1) * ((n - (r + 1)).factorial : ℝ) / (n.factorial : ℝ)
        = ((n : ℝ) ^ r * ((n - r).factorial : ℝ) / (n.factorial : ℝ)) * ((n : ℝ) / ((n - r : ℕ) : ℝ)) := by
          rw [pow_succ, hfac]
          field_simp [hne]
      _ ≤ 2 ^ r * 2 := mul_le_mul ih' hratio (by positivity) (by positivity)
      _ = 2 ^ (r + 1) := by rw [pow_succ]

lemma Vle_coeff_geom_bound {A : PowerSeries ℚ} (hA : IsSol A) {C R θ : ℝ}
    (hC : 1 ≤ C) (hR : 1 ≤ R) (hbd : ∀ m ≥ 1, aR A m ≤ C * (m.factorial : ℝ) * R ^ m)
    (hθ0 : 0 < θ) (hθ : R * θ < 2 * Real.exp 1) :
    ∃ N1 : ℕ, 5 ≤ N1 ∧ ∃ C_v : ℝ, 0 < C_v ∧ ∀ n ≥ N1, ∀ r ≤ n / 2,
      let M := (n - 1) / 2
      ((Vle A M ^ (n + 1)).coeff r : ℝ) * (((n - r).factorial : ℝ) / (n.factorial : ℝ)) ≤
        C_v * (2 / θ) ^ r := by
  obtain ⟨N1, hN1_5, hHle_bd⟩ := Hle_sum_bound hA hC hR hbd hθ0 hθ
  refine ⟨N1, hN1_5, Real.exp (4 * (θ + 1)), Real.exp_pos _, fun n hn r hr => ?_⟩
  intro M
  have hn5 : 5 ≤ n := hN1_5.trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hS_le, hhalf⟩ := hHle_bd n hn
  let t : ℝ := θ / (n : ℝ)
  have ht_pos : 0 < t := div_pos hθ0 hn_pos
  let S : ℝ := ∑ j ∈ Finset.range (n + 1), ((Hle A M).coeff j : ℝ) * t ^ j
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ =>
    mul_nonneg (by exact_mod_cast Hle_coeff_nonneg hA M j) (pow_nonneg ht_pos.le j)
  have hS1 : S < 1 := lt_of_le_of_lt (hS_le.trans hhalf) (by norm_num)
  have hV_q0 : (Vle A M ^ (n + 1)).coeff r =
      ∑ s ∈ Finset.range (r + 1), (Nat.choose (n + s) s : ℚ) * (Hle A M ^ s).coeff r := by
    rw [Vle]; exact invOneSub_pow_coeff (Hle_coeff_zero hA M) n r
  have hV_q := congr_arg (Rat.cast : ℚ → ℝ) hV_q0
  push_cast at hV_q
  have hpow_single : ((Vle A M ^ (n + 1)).coeff r : ℝ) * t ^ r ≤ ((1 - S) ^ (n + 1))⁻¹ := by
    rw [hV_q, Finset.sum_mul]
    have hterm : ∑ s ∈ Finset.range (r + 1),
          (Nat.choose (n + s) s : ℝ) * ((Hle A M ^ s).coeff r : ℝ) * t ^ r ≤
        ∑ s ∈ Finset.range (r + 1), (Nat.choose (n + s) s : ℝ) * S ^ s := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact coeff_pow_mul_pow_single_le (Hle_coeff_nonneg hA M) ht_pos.le (by omega) s
    exact hterm.trans (sum_choose_mul_pow_le hS_nn hS1 (n + 1) r (by omega))
  have hinv_le : ((1 - S) ^ (n + 1))⁻¹ ≤ Real.exp (4 * (θ + 1)) :=
    one_sub_inv_pow_le_exp (by omega) hS_nn hS_le hhalf (by omega)
  have hV_mul_t : ((Vle A M ^ (n + 1)).coeff r : ℝ) * t ^ r ≤ Real.exp (4 * (θ + 1)) :=
    hpow_single.trans hinv_le
  have hfac := fac_div_pow_le hr
  calc ((Vle A M ^ (n + 1)).coeff r : ℝ) * (((n - r).factorial : ℝ) / (n.factorial : ℝ))
      = (((Vle A M ^ (n + 1)).coeff r : ℝ) * t ^ r) *
          (((n : ℝ) ^ r * ((n - r).factorial : ℝ) / (n.factorial : ℝ)) / θ ^ r) := by
        dsimp [t]
        rw [div_pow]
        field_simp [hθ0.ne', hn_pos.ne']
    _ ≤ Real.exp (4 * (θ + 1)) * (2 ^ r / θ ^ r) := by
        gcongr
    _ = Real.exp (4 * (θ + 1)) * (2 / θ) ^ r := by rw [div_pow]

lemma choose_add_succ_le (n s : ℕ) :
    Nat.choose (n + s + 1) (s + 1) ≤ (n + 1) * Nat.choose (n + 1 + s) s := by
  have hid := choose_succ_mul_succ (n + 1) s
  rw [show n + 1 + s = n + s + 1 by omega] at hid ⊢
  calc Nat.choose (n + s + 1) (s + 1)
      ≤ Nat.choose (n + s + 1) (s + 1) * (s + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ = (n + 1) * Nat.choose (n + s + 1) s := hid

lemma choose_add_two_le (n s : ℕ) :
    Nat.choose (n + s + 2) (s + 2) ≤ (n + 1) * (n + 2) * Nat.choose (n + 2 + s) s := by
  have h1 := choose_add_succ_le n (s + 1)
  have h2 := choose_add_succ_le (n + 1) s
  rw [show n + (s + 1) + 1 = n + s + 2 by omega, show n + 1 + (s + 1) = (n + 1) + s + 1 by omega] at h1
  rw [show n + 1 + 1 + s = n + 2 + s by omega] at h2
  calc Nat.choose (n + s + 2) (s + 2)
      ≤ (n + 1) * Nat.choose ((n + 1) + s + 1) (s + 1) := h1
    _ ≤ (n + 1) * ((n + 2) * Nat.choose (n + 2 + s) s) := Nat.mul_le_mul_left _ h2
    _ = (n + 1) * (n + 2) * Nat.choose (n + 2 + s) s := by ring

lemma Htilde_SQ_le {A : PowerSeries ℚ} (hA : IsSol A) {θ C_Q2 : ℝ} (hθ0 : 0 ≤ θ)
    (hQ2 : ∀ n : ℕ, 5 ≤ n → ∑ j ∈ Finset.Icc 2 ((n - 1) / 2),
      ((H_ps A).coeff j : ℝ) * (θ / (n : ℝ)) ^ j ≤ C_Q2 / (n : ℝ) ^ 2)
    {n r : ℕ} (hn5 : 5 ≤ n) :
    let M := (n - 1) / 2
    ∑ j ∈ Finset.range (r + 1), ((Htilde A M).coeff j : ℝ) * (θ / (n : ℝ)) ^ j ≤
      C_Q2 / (n : ℝ) ^ 2 := by
  intro M
  have hM2 : 2 ≤ M := by have : M = (n - 1) / 2 := rfl; omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ht_nn : 0 ≤ θ / (n : ℝ) := div_nonneg hθ0 hn_pos.le
  have h1 : ∑ j ∈ Finset.range (r + 1), ((Htilde A M).coeff j : ℝ) * (θ / (n : ℝ)) ^ j ≤
      ∑ j ∈ Finset.range (M + 1), ((Htilde A M).coeff j : ℝ) * (θ / (n : ℝ)) ^ j := by
    by_cases hrM : r ≤ M
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun j _ _ => mul_nonneg (by exact_mod_cast Htilde_coeff_nonneg hA M j) (pow_nonneg ht_nn j))
    · refine le_of_eq (symm (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnj => ?_))
      have hMj : M < j := by rw [Finset.mem_range] at hnj; omega
      simp [Htilde, show ¬ (2 ≤ j ∧ j ≤ M) by omega]
  have h2 : ∑ j ∈ Finset.range (M + 1), ((Htilde A M).coeff j : ℝ) * (θ / (n : ℝ)) ^ j =
      ∑ j ∈ Finset.Icc 2 M, ((H_ps A).coeff j : ℝ) * (θ / (n : ℝ)) ^ j := by
    rw [Finset.sum_range_succ']
    simp only [Htilde_coeff_zero, Rat.cast_zero, zero_mul, add_zero]
    have hIcc : Finset.Icc 2 M = Finset.image (fun j => j + 2) (Finset.range (M - 1)) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h2, hM⟩; exact ⟨j - 2, by omega, by omega⟩
      · rintro ⟨a, _, rfl⟩; omega
    have hM_eq : M = (M - 1) + 1 := by omega
    nth_rw 1 [hM_eq]
    rw [Finset.sum_range_succ', Htilde_coeff_one]
    simp only [Rat.cast_zero, zero_mul, add_zero]
    calc ∑ x ∈ Finset.range (M - 1),
          ((Htilde A M).coeff (x + 1 + 1) : ℝ) * (θ / (n : ℝ)) ^ (x + 1 + 1)
        = ∑ x ∈ Finset.range (M - 1),
            ((Htilde A M).coeff (x + 2) : ℝ) * (θ / (n : ℝ)) ^ (x + 2) := by
          refine Finset.sum_congr rfl fun x _ => by rw [show x + 1 + 1 = x + 2 by omega]
      _ = ∑ j ∈ Finset.Icc 2 M, ((H_ps A).coeff j : ℝ) * (θ / (n : ℝ)) ^ j := by
          rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j < M - 1 := Finset.mem_range.mp hj
          simp only [Htilde, coeff_mk, show 2 ≤ j + 2 ∧ j + 2 ≤ M by omega, and_self, ↓reduceIte]
  exact (h1.trans_eq h2).trans (hQ2 n hn5)

lemma E1_E2_geom_bound {A : PowerSeries ℚ} (hA : IsSol A) {C R θ : ℝ}
    (hC : 1 ≤ C) (hR : 1 ≤ R) (hbd : ∀ m ≥ 1, aR A m ≤ C * (m.factorial : ℝ) * R ^ m)
    (hθ0 : 0 < θ) (hθ : R * θ < 2 * Real.exp 1) :
    ∃ N1 : ℕ, 5 ≤ N1 ∧ ∃ C_e2 : ℝ, 0 < C_e2 ∧ ∀ n ≥ N1, ∀ r ≤ n / 2,
      let M := (n - 1) / 2
      (E1 A n M r + E2 A n M r) * (((n - r).factorial : ℝ) / (n.factorial : ℝ)) ≤
        (C_e2 / (n : ℝ) ^ 2) * (2 / θ) ^ r := by
  obtain ⟨C_Q2, hCQ2, hQ2⟩ := Htilde_sum_bound hA hC hR hbd hθ0 hθ 2 (by omega)
  obtain ⟨C_Q3, hCQ3, hQ3⟩ := Htilde_sum_bound hA hC hR hbd hθ0 hθ 3 (by omega)
  let N1 : ℕ := max 5 (Nat.ceil (max (4 * C_Q2) (4 * θ + 2)) + 1)
  let C_e2 : ℝ := 2 * C_Q3 * Real.exp (4 * θ + 4) + 24 * C_Q2 ^ 2 * Real.exp (4 * θ + 6)
  refine ⟨N1, le_max_left _ _, C_e2, by positivity, fun n hn r hr => ?_⟩
  intro M
  have hn5 : 5 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hM2 : 2 ≤ M := by dsimp [M]; omega
  have hceil : max (4 * C_Q2) (4 * θ + 2) ≤ (n : ℝ) := by
    have h1 : Nat.ceil (max (4 * C_Q2) (4 * θ + 2)) + 1 ≤ n := (le_max_right _ _).trans hn
    have h2 : (Nat.ceil (max (4 * C_Q2) (4 * θ + 2)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil _ ≤ n)
    exact (Nat.le_ceil _).trans h2
  have hCQ2_n : 4 * C_Q2 ≤ (n : ℝ) := (le_max_left _ _).trans hceil
  have hθ_n : 4 * θ + 2 ≤ (n : ℝ) := (le_max_right _ _).trans hceil
  let t : ℝ := θ / (n : ℝ)
  have ht_pos : 0 < t := div_pos hθ0 hn_pos
  have ht_le : t ≤ 1 / 4 := by dsimp [t]; rw [div_le_iff₀ hn_pos]; linarith
  have ht_half : t ≤ (θ + 1) / (n : ℝ) ∧ (θ + 1) / (n : ℝ) ≤ 1 / 2 := by
    refine ⟨div_le_div_of_nonneg_right (by linarith) hn_pos.le, ?_⟩
    rw [div_le_iff₀ hn_pos]; linarith
  have h1t_ge : 3 / 4 ≤ 1 - t := by linarith
  have h1t_pos : 0 < 1 - t := by linarith
  have h1t_inv1 : ((1 - t) ^ (n + 1))⁻¹ ≤ Real.exp (4 * (θ + 1)) :=
    one_sub_inv_pow_le_exp (by omega) ht_pos.le ht_half.1 ht_half.2 (by omega)
  have h1t_inv2 : ((1 - t) ^ (n + 2))⁻¹ ≤ Real.exp (4 * (θ + 1)) :=
    one_sub_inv_pow_le_exp (by omega) ht_pos.le ht_half.1 ht_half.2 (by omega)
  have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * n)
  have hn2_le : ((n + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 2 ≤ 2 * n)
  have hE1_t : E1 A n M r * t ^ r ≤ (2 * C_Q3 * Real.exp (4 * θ + 4)) / (n : ℝ) ^ 2 := by
    unfold E1
    rw [mul_assoc, Finset.sum_mul]
    have hterm : ∑ d ∈ Finset.Icc 3 r,
          (Nat.choose (n + 1 + (r - d)) (r - d) : ℝ) * ((Htilde A M).coeff d : ℝ) * t ^ r ≤
        ((1 - t) ^ (n + 2))⁻¹ * ∑ d ∈ Finset.Icc 3 M, ((H_ps A).coeff d : ℝ) * t ^ d := by
      calc ∑ d ∈ Finset.Icc 3 r,
            (Nat.choose (n + 1 + (r - d)) (r - d) : ℝ) * ((Htilde A M).coeff d : ℝ) * t ^ r
          = ∑ d ∈ Finset.Icc 3 r,
              ((Nat.choose (n + 1 + (r - d)) (r - d) : ℝ) * t ^ (r - d)) *
                (((Htilde A M).coeff d : ℝ) * t ^ d) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            have hd' : d ≤ r := (Finset.mem_Icc.mp hd).2
            rw [show t ^ r = t ^ (r - d) * t ^ d by rw [← pow_add, Nat.sub_add_cancel hd']]
            ring
        _ ≤ ∑ d ∈ Finset.Icc 3 r, ((1 - t) ^ (n + 2))⁻¹ * (((Htilde A M).coeff d : ℝ) * t ^ d) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hd1 : 3 ≤ d := (Finset.mem_Icc.mp hd).1
            have hdr : d ≤ r := (Finset.mem_Icc.mp hd).2
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by exact_mod_cast Htilde_coeff_nonneg hA M d) (pow_nonneg ht_pos.le d))
            have hle1 : (Nat.choose (n + 1 + (r - d)) (r - d) : ℝ) * t ^ (r - d) ≤
                ∑ j ∈ Finset.range (r + 1), (Nat.choose (n + 1 + j) j : ℝ) * t ^ j :=
              Finset.single_le_sum (f := fun j => (Nat.choose (n + 1 + j) j : ℝ) * t ^ j)
                (fun j _ => by positivity) (Finset.mem_range.mpr (by omega))
            have hsc := sum_choose_mul_pow_le ht_pos.le (ht_le.trans_lt (by norm_num)) (n + 2) r (by omega)
            rw [show n + 2 - 1 = n + 1 by omega] at hsc
            exact hle1.trans hsc
        _ = ((1 - t) ^ (n + 2))⁻¹ * ∑ d ∈ Finset.Icc 3 r, ((Htilde A M).coeff d : ℝ) * t ^ d :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ ((1 - t) ^ (n + 2))⁻¹ * ∑ d ∈ Finset.Icc 3 M, ((H_ps A).coeff d : ℝ) * t ^ d := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            by_cases hrM : r ≤ M
            · have hsub : Finset.Icc 3 r ⊆ Finset.Icc 3 M := by
                intro d hd; simp only [Finset.mem_Icc] at hd ⊢; omega
              have heq : ∑ d ∈ Finset.Icc 3 r, ((Htilde A M).coeff d : ℝ) * t ^ d =
                  ∑ d ∈ Finset.Icc 3 r, ((H_ps A).coeff d : ℝ) * t ^ d := by
                refine Finset.sum_congr rfl fun d hd => ?_
                have hd_mem : 2 ≤ d ∧ d ≤ M := by
                  have := Finset.mem_Icc.mp hd; omega
                simp only [Htilde, coeff_mk, hd_mem, and_self, ↓reduceIte]
              rw [heq]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
                mul_nonneg (by exact_mod_cast H_coeff_nonneg hA d) (pow_nonneg ht_pos.le d)
            · have hsub : Finset.Icc 3 M ⊆ Finset.Icc 3 r := by
                intro d hd; simp only [Finset.mem_Icc] at hd ⊢; omega
              have heq1 : ∑ d ∈ Finset.Icc 3 r, ((Htilde A M).coeff d : ℝ) * t ^ d =
                  ∑ d ∈ Finset.Icc 3 M, ((Htilde A M).coeff d : ℝ) * t ^ d := by
                symm
                refine Finset.sum_subset hsub fun d hd hnd => ?_
                simp only [Finset.mem_Icc] at hd hnd
                simp only [Htilde, coeff_mk, show ¬ (2 ≤ d ∧ d ≤ M) by omega,
                  ↓reduceIte, Rat.cast_zero, zero_mul]
              rw [heq1]
              refine le_of_eq (Finset.sum_congr rfl fun d hd => ?_)
              have hd_mem : 2 ≤ d ∧ d ≤ M := by have := Finset.mem_Icc.mp hd; omega
              simp only [Htilde, coeff_mk, hd_mem, and_self, ↓reduceIte]
    have hQ3_n := hQ3 n hn5
    have hsum_Q3_nn : 0 ≤ ∑ d ∈ Finset.Icc 3 M, ((H_ps A).coeff d : ℝ) * t ^ d :=
      Finset.sum_nonneg fun d _ => mul_nonneg (by exact_mod_cast H_coeff_nonneg hA d) (pow_nonneg ht_pos.le d)
    calc ((n + 1 : ℕ) : ℝ) * (∑ d ∈ Finset.Icc 3 r,
          (Nat.choose (n + 1 + (r - d)) (r - d) : ℝ) * ((Htilde A M).coeff d : ℝ) * t ^ r)
        ≤ ((n + 1 : ℕ) : ℝ) * (((1 - t) ^ (n + 2))⁻¹ * ∑ d ∈ Finset.Icc 3 M, ((H_ps A).coeff d : ℝ) * t ^ d) :=
          mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg _)
      _ ≤ (2 * (n : ℝ)) * (Real.exp (4 * (θ + 1)) * (C_Q3 / (n : ℝ) ^ 3)) :=
          mul_le_mul hn1_le (mul_le_mul h1t_inv2 hQ3_n hsum_Q3_nn (Real.exp_pos _).le)
            (mul_nonneg (by positivity) hsum_Q3_nn) (by positivity)
      _ = (2 * C_Q3 * Real.exp (4 * θ + 4)) / (n : ℝ) ^ 2 := by
          field_simp [hn_pos.ne']
  let SQ : ℝ := ∑ j ∈ Finset.range (r + 1), ((Htilde A M).coeff j : ℝ) * t ^ j
  have hSQ_nn : 0 ≤ SQ := Finset.sum_nonneg fun j _ =>
    mul_nonneg (by exact_mod_cast Htilde_coeff_nonneg hA M j) (pow_nonneg ht_pos.le j)
  have hSQ_le : SQ ≤ C_Q2 / (n : ℝ) ^ 2 := Htilde_SQ_le hA hθ0.le hQ2 hn5
  let u : ℝ := SQ / (1 - t)
  have hu_nn : 0 ≤ u := div_nonneg hSQ_nn h1t_pos.le
  have hu_le : u ≤ (2 * C_Q2) / (n : ℝ) ^ 2 := by
    dsimp [u]
    rw [div_le_div_iff₀ h1t_pos (by positivity)]
    calc SQ * (n : ℝ) ^ 2 ≤ (C_Q2 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hSQ_le (by positivity)
      _ = C_Q2 := by field_simp [hn_pos.ne']
      _ = 2 * C_Q2 * (1 / 2) := by ring
      _ ≤ 2 * C_Q2 * (1 - t) := by gcongr; linarith
  have hu_half : u ≤ 1 / (2 * (n : ℝ)) := by
    have h2C : 2 * C_Q2 ≤ (n : ℝ) / 2 := by linarith
    calc u ≤ (2 * C_Q2) / (n : ℝ) ^ 2 := hu_le
      _ ≤ ((n : ℝ) / 2) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right h2C (by positivity)
      _ = 1 / (2 * (n : ℝ)) := by field_simp [hn_pos.ne']
  have hu1 : u < 1 := hu_half.trans_lt (by rw [div_lt_one (by positivity)]; linarith)
  have hu_inv : ((1 - u) ^ (n + 3))⁻¹ ≤ Real.exp 2 := by
    have hu_12 : u ≤ 1 / 2 := hu_half.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have hexp := exp_neg_two_mul_le_one_sub hu_nn hu_12
    have hn3_le : ((n + 3 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + 3 ≤ 2 * n)
    have h2u : 2 * ((n + 3 : ℕ) : ℝ) * u ≤ 2 := by
      calc 2 * ((n + 3 : ℕ) : ℝ) * u ≤ 2 * (2 * (n : ℝ)) * (1 / (2 * (n : ℝ))) := by gcongr
        _ = 2 := by field_simp [hn_pos.ne']
    have hpow : Real.exp (-2) ≤ (1 - u) ^ (n + 3) := by
      calc Real.exp (-2) ≤ Real.exp (((n + 3 : ℕ) : ℝ) * (-2 * u)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-2 * u)) ^ (n + 3) := Real.exp_nat_mul (-2 * u) (n + 3)
        _ ≤ (1 - u) ^ (n + 3) := pow_le_pow_left₀ (Real.exp_pos _).le hexp (n + 3)
    rw [inv_eq_one_div, div_le_iff₀ (pow_pos (by linarith) (n + 3))]
    calc 1 = Real.exp 2 * Real.exp (-2) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ ≤ Real.exp 2 * (1 - u) ^ (n + 3) := mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
  have hE2_t : E2 A n M r * t ^ r ≤ (24 * C_Q2 ^ 2 * Real.exp (4 * θ + 6)) / (n : ℝ) ^ 2 := by
    unfold E2
    rw [Finset.sum_mul]
    have hq_le : ∀ q ∈ Finset.Icc 2 r,
        (Nat.choose (n + q) q : ℝ) *
          (∑ j ∈ Finset.range (r + 1), (Nat.choose (n + q + j) j : ℝ) *
            ((Htilde A M ^ q).coeff (r - j) : ℝ)) * t ^ r ≤
          ((1 - t) ^ (n + 1))⁻¹ * ((Nat.choose (n + q) q : ℝ) * u ^ q) := by
      intro q hq
      have hinner : (∑ j ∈ Finset.range (r + 1), (Nat.choose (n + q + j) j : ℝ) *
            ((Htilde A M ^ q).coeff (r - j) : ℝ)) * t ^ r ≤
          ((1 - t) ^ (n + 1 + q))⁻¹ * SQ ^ q := by
        rw [Finset.sum_mul]
        calc ∑ j ∈ Finset.range (r + 1), (Nat.choose (n + q + j) j : ℝ) *
              ((Htilde A M ^ q).coeff (r - j) : ℝ) * t ^ r
            = ∑ j ∈ Finset.range (r + 1), ((Nat.choose (n + q + j) j : ℝ) * t ^ j) *
                (((Htilde A M ^ q).coeff (r - j) : ℝ) * t ^ (r - j)) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj' : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [show t ^ r = t ^ j * t ^ (r - j) by rw [← pow_add, Nat.add_sub_of_le hj']]
              ring
          _ ≤ ∑ j ∈ Finset.range (r + 1), ((Nat.choose (n + q + j) j : ℝ) * t ^ j) * SQ ^ q := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj' : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact coeff_pow_mul_pow_single_le (Htilde_coeff_nonneg hA M) ht_pos.le (by omega) q
          _ = (∑ j ∈ Finset.range (r + 1), (Nat.choose (n + q + j) j : ℝ) * t ^ j) * SQ ^ q :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ ((1 - t) ^ (n + 1 + q))⁻¹ * SQ ^ q := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hSQ_nn q)
              have hsc := sum_choose_mul_pow_le ht_pos.le (ht_le.trans_lt (by norm_num)) (n + 1 + q) r (by omega)
              rw [show n + 1 + q - 1 = n + q by omega] at hsc
              exact hsc
      have hpow_inv : ((1 - t) ^ (n + 1 + q))⁻¹ * SQ ^ q = ((1 - t) ^ (n + 1))⁻¹ * u ^ q := by
        dsimp [u]; rw [pow_add, mul_inv, div_pow]
        field_simp [(pow_pos h1t_pos q).ne']
      calc (Nat.choose (n + q) q : ℝ) *
            (∑ j ∈ Finset.range (r + 1), (Nat.choose (n + q + j) j : ℝ) *
              ((Htilde A M ^ q).coeff (r - j) : ℝ)) * t ^ r
          = (Nat.choose (n + q) q : ℝ) *
              ((∑ j ∈ Finset.range (r + 1), (Nat.choose (n + q + j) j : ℝ) *
                ((Htilde A M ^ q).coeff (r - j) : ℝ)) * t ^ r) := by ring
        _ ≤ (Nat.choose (n + q) q : ℝ) * (((1 - t) ^ (n + 1 + q))⁻¹ * SQ ^ q) :=
            mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg _)
        _ = ((1 - t) ^ (n + 1))⁻¹ * ((Nat.choose (n + q) q : ℝ) * u ^ q) := by
            rw [hpow_inv]; ring
    have hsum_q : ∑ q ∈ Finset.Icc 2 r, (Nat.choose (n + q) q : ℝ) * u ^ q ≤
        ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * u ^ 2 * ((1 - u) ^ (n + 3))⁻¹ := by
      rcases lt_or_ge r 2 with hr2 | hr2
      · have h_emp : Finset.Icc 2 r = ∅ := Finset.Icc_eq_empty (by omega)
        rw [h_emp, Finset.sum_empty]; positivity
      · have hIcc : Finset.Icc 2 r = Finset.image (fun s => s + 2) (Finset.range (r - 1)) := by
          ext q; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨q - 2, by omega, by omega⟩
          · rintro ⟨a, _, rfl⟩; omega
        rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
        calc ∑ s ∈ Finset.range (r - 1), (Nat.choose (n + (s + 2)) (s + 2) : ℝ) * u ^ (s + 2)
            ≤ ∑ s ∈ Finset.range (r - 1),
                (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * u ^ 2) *
                  ((Nat.choose (n + 2 + s) s : ℝ) * u ^ s) := by
              refine Finset.sum_le_sum fun s _ => ?_
              have hch : (Nat.choose (n + (s + 2)) (s + 2) : ℝ) ≤
                  ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * (Nat.choose (n + 2 + s) s : ℝ) := by
                exact_mod_cast choose_add_two_le n s
              rw [pow_add]
              calc (Nat.choose (n + (s + 2)) (s + 2) : ℝ) * (u ^ s * u ^ 2)
                  ≤ (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * (Nat.choose (n + 2 + s) s : ℝ)) *
                      (u ^ s * u ^ 2) := by gcongr
                _ = (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * u ^ 2) *
                      ((Nat.choose (n + 2 + s) s : ℝ) * u ^ s) := by ring
          _ = (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * u ^ 2) *
                ∑ s ∈ Finset.range (r - 1), (Nat.choose (n + 2 + s) s : ℝ) * u ^ s :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * u ^ 2) * ((1 - u) ^ (n + 3))⁻¹ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hr1 : r - 1 = (r - 2) + 1 := by omega
              nth_rw 1 [hr1]
              simpa [Nat.add_sub_cancel] using sum_choose_mul_pow_le hu_nn hu1 (n + 3) (r - 2) (by omega)
    calc ∑ q ∈ Finset.Icc 2 r,
          (Nat.choose (n + q) q : ℝ) *
            (∑ j ∈ Finset.range (r + 1), (Nat.choose (n + q + j) j : ℝ) *
              ((Htilde A M ^ q).coeff (r - j) : ℝ)) * t ^ r
        ≤ ((1 - t) ^ (n + 1))⁻¹ * ∑ q ∈ Finset.Icc 2 r, (Nat.choose (n + q) q : ℝ) * u ^ q :=
          (Finset.sum_le_sum hq_le).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ Real.exp (4 * (θ + 1)) * (((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) * u ^ 2 * ((1 - u) ^ (n + 3))⁻¹) :=
          mul_le_mul h1t_inv1 hsum_q (Finset.sum_nonneg fun _ _ => by positivity) (Real.exp_pos _).le
      _ ≤ Real.exp (4 * (θ + 1)) * ((2 * (n : ℝ)) * (2 * (n : ℝ)) * ((2 * C_Q2) / (n : ℝ) ^ 2) ^ 2 * Real.exp 2) := by
          gcongr
      _ = (16 * C_Q2 ^ 2 * (Real.exp (4 * (θ + 1)) * Real.exp 2)) / (n : ℝ) ^ 2 := by
          rw [div_pow]; field_simp [hn_pos.ne']; ring
      _ ≤ (24 * C_Q2 ^ 2 * Real.exp (4 * θ + 6)) / (n : ℝ) ^ 2 := by
          rw [← Real.exp_add, show 4 * (θ + 1) + 2 = 4 * θ + 6 by ring]
          gcongr; norm_num
  have hfac := fac_div_pow_le hr
  have hE12_nn : 0 ≤ E1 A n M r + E2 A n M r := add_nonneg (E1_nonneg hA n M r) (E2_nonneg hA n M r)
  calc (E1 A n M r + E2 A n M r) * (((n - r).factorial : ℝ) / (n.factorial : ℝ))
      = ((E1 A n M r * t ^ r + E2 A n M r * t ^ r)) *
          (((n : ℝ) ^ r * ((n - r).factorial : ℝ) / (n.factorial : ℝ)) / θ ^ r) := by
        dsimp [t]; rw [div_pow]; field_simp [hθ0.ne', hn_pos.ne']
    _ ≤ ((2 * C_Q3 * Real.exp (4 * θ + 4)) / (n : ℝ) ^ 2 +
          (24 * C_Q2 ^ 2 * Real.exp (4 * θ + 6)) / (n : ℝ) ^ 2) * (2 ^ r / θ ^ r) := by
        gcongr
    _ = (C_e2 / (n : ℝ) ^ 2) * (2 / θ) ^ r := by
        dsimp [C_e2]; rw [div_pow, ← add_div]

noncomputable def prodRatio (n m : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 m, ((n + j : ℕ) : ℝ) / ((n - j + 1 : ℕ) : ℝ)

lemma choose_mul_fac_ratio {n m : ℕ} (hm : m ≤ n) :
    (Nat.choose (n + m) m : ℝ) * (((n - m).factorial : ℝ) / (n.factorial : ℝ)) =
      prodRatio n m / (m.factorial : ℝ) := by
  induction m with
  | zero =>
    simp [prodRatio, div_self (by positivity : (n.factorial : ℝ) ≠ 0)]
  | succ m ih =>
    have ih' := ih (by omega)
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (m + 1) ∉ Finset.Icc 1 m := by simp [Finset.mem_Icc]
    have hprod_succ : prodRatio n (m + 1) =
        prodRatio n m * (((n + (m + 1) : ℕ) : ℝ) / ((n - (m + 1) + 1 : ℕ) : ℝ)) := by
      unfold prodRatio
      rw [hIcc, Finset.prod_insert hnot, mul_comm]
    have hch : ((m + 1 : ℕ) : ℝ) * (Nat.choose (n + (m + 1)) (m + 1) : ℝ) =
        ((n + (m + 1) : ℕ) : ℝ) * (Nat.choose (n + m) m : ℝ) := by
      have hfac1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ n + (m + 1) by omega)
      have hfac2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ n + m by omega)
      rw [show n + (m + 1) - (m + 1) = n by omega] at hfac1
      rw [show n + m - m = n by omega] at hfac2
      have hpos : 0 < m.factorial * n.factorial := by positivity
      have hnat : (m + 1) * Nat.choose (n + (m + 1)) (m + 1) =
          (n + (m + 1)) * Nat.choose (n + m) m := by
        refine Nat.mul_right_cancel hpos ?_
        calc ((m + 1) * Nat.choose (n + (m + 1)) (m + 1)) * (m.factorial * n.factorial)
            = Nat.choose (n + (m + 1)) (m + 1) * ((m + 1) * m.factorial) * n.factorial := by ring
          _ = Nat.choose (n + (m + 1)) (m + 1) * (m + 1).factorial * n.factorial := by
              rw [Nat.factorial_succ]
          _ = (n + (m + 1)).factorial := hfac1
          _ = (n + (m + 1)) * (n + m).factorial := by
              rw [show n + (m + 1) = (n + m) + 1 by omega, Nat.factorial_succ]
          _ = (n + (m + 1)) * (Nat.choose (n + m) m * m.factorial * n.factorial) := by rw [hfac2]
          _ = ((n + (m + 1)) * Nat.choose (n + m) m) * (m.factorial * n.factorial) := by ring
      exact_mod_cast hnat
    have hfac_nm : ((n - m).factorial : ℝ) =
        ((n - (m + 1) + 1 : ℕ) : ℝ) * ((n - (m + 1)).factorial : ℝ) := by
      have heq : n - m = (n - (m + 1)) + 1 := by omega
      have heq2 : n - (m + 1) + 1 = n - m := heq.symm
      rw [← heq2]
      conv_lhs => rw [Nat.factorial_succ]
      push_cast
      have hcast : ((n - (m + 1) : ℕ) : ℝ) + 1 = ((n - (m + 1) + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast]
    have hfac_m1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hne1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : (m.factorial : ℝ) ≠ 0 := by positivity
    have hne3 : (n.factorial : ℝ) ≠ 0 := by positivity
    have hne4 : ((n - (m + 1) + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - (m + 1) + 1 ≠ 0 by omega)
    rw [hprod_succ, hfac_m1]
    calc (Nat.choose (n + (m + 1)) (m + 1) : ℝ) * (((n - (m + 1)).factorial : ℝ) / (n.factorial : ℝ))
        = (((m + 1 : ℕ) : ℝ) * (Nat.choose (n + (m + 1)) (m + 1) : ℝ)) *
            ((n - (m + 1)).factorial : ℝ) / (((m + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) := by
          field_simp [hne1, hne3]
      _ = (((n + (m + 1) : ℕ) : ℝ) * (Nat.choose (n + m) m : ℝ)) *
            ((n - (m + 1)).factorial : ℝ) / (((m + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) := by rw [hch]
      _ = ((Nat.choose (n + m) m : ℝ) * (((n - m).factorial : ℝ) / (n.factorial : ℝ))) *
            (((n + (m + 1) : ℕ) : ℝ) / ((n - (m + 1) + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
          rw [hfac_nm]
          field_simp [hne1, hne3, hne4]
      _ = (prodRatio n m / (m.factorial : ℝ)) *
            (((n + (m + 1) : ℕ) : ℝ) / ((n - (m + 1) + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
          rw [ih']
      _ = prodRatio n m * (((n + (m + 1) : ℕ) : ℝ) / ((n - (m + 1) + 1 : ℕ) : ℝ)) /
            (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)) := by ring

lemma prod_one_add_approx {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hS : ∑ i ∈ s, x i ≤ 1 / 2) :
    1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) ∧
      ∏ i ∈ s, (1 + x i) ≤ 1 + ∑ i ∈ s, x i + 2 * (∑ i ∈ s, x i) ^ 2 := by
  have hlo : ∀ (t : Finset ι), (∀ i ∈ t, 0 ≤ x i) → 1 + ∑ i ∈ t, x i ≤ ∏ i ∈ t, (1 + x i) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have ha0 : 0 ≤ x a := ht a (Finset.mem_insert_self a t)
      have htsum : 0 ≤ ∑ i ∈ t, x i := Finset.sum_nonneg fun i hi => ht i (Finset.mem_insert_of_mem hi)
      have ih' := ih (fun i hi => ht i (Finset.mem_insert_of_mem hi))
      calc 1 + (x a + ∑ i ∈ t, x i)
          ≤ 1 + x a + ∑ i ∈ t, x i + x a * ∑ i ∈ t, x i := by linarith [mul_nonneg ha0 htsum]
        _ = (1 + x a) * (1 + ∑ i ∈ t, x i) := by ring
        _ ≤ (1 + x a) * ∏ i ∈ t, (1 + x i) := mul_le_mul_of_nonneg_left ih' (by linarith)
  have hsub_prod : ∀ (t : Finset ι), (∀ i ∈ t, 0 ≤ x i) → (∀ i ∈ t, x i ≤ 1) →
      1 - ∑ i ∈ t, x i ≤ ∏ i ∈ t, (1 - x i) ∧ 0 ≤ ∏ i ∈ t, (1 - x i) := by
    intro t ht0 ht1
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      have ha0 : 0 ≤ x a := ht0 a (Finset.mem_insert_self a t)
      have ha1 : x a ≤ 1 := ht1 a (Finset.mem_insert_self a t)
      have htsum : 0 ≤ ∑ i ∈ t, x i := Finset.sum_nonneg fun i hi => ht0 i (Finset.mem_insert_of_mem hi)
      obtain ⟨ih1, ih2⟩ := ih (fun i hi => ht0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => ht1 i (Finset.mem_insert_of_mem hi))
      refine ⟨?_, mul_nonneg (by linarith) ih2⟩
      calc 1 - (x a + ∑ i ∈ t, x i)
          ≤ 1 - x a - ∑ i ∈ t, x i + x a * ∑ i ∈ t, x i := by linarith [mul_nonneg ha0 htsum]
        _ = (1 - x a) * (1 - ∑ i ∈ t, x i) := by ring
        _ ≤ (1 - x a) * ∏ i ∈ t, (1 - x i) := mul_le_mul_of_nonneg_left ih1 (by linarith)
  have hx1 : ∀ i ∈ s, x i ≤ 1 := fun i hi => by
    have hle : x i ≤ ∑ j ∈ s, x j := Finset.single_le_sum hx hi
    linarith
  obtain ⟨hsub_le, _⟩ := hsub_prod s hx hx1
  let S : ℝ := ∑ i ∈ s, x i
  have hS0 : 0 ≤ S := Finset.sum_nonneg hx
  have hprod_mul : (∏ i ∈ s, (1 + x i)) * (∏ i ∈ s, (1 - x i)) ≤ 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_one (fun i hi => by
      have := hx i hi; have := hx1 i hi
      nlinarith) fun i hi => ?_
    have : (1 + x i) * (1 - x i) = 1 - (x i) ^ 2 := by ring
    linarith [sq_nonneg (x i)]
  have h1S_pos : 0 < 1 - S := by dsimp [S]; linarith
  have hprod_sub_pos : 0 < ∏ i ∈ s, (1 - x i) := lt_of_lt_of_le h1S_pos hsub_le
  have hhi : ∏ i ∈ s, (1 + x i) ≤ 1 + S + 2 * S ^ 2 := by
    have h1 : ∏ i ∈ s, (1 + x i) ≤ (1 - S)⁻¹ := by
      have hle1 : (∏ i ∈ s, (1 + x i)) * (1 - S) ≤ (∏ i ∈ s, (1 + x i)) * (∏ i ∈ s, (1 - x i)) :=
        mul_le_mul_of_nonneg_left hsub_le (Finset.prod_nonneg fun i hi => by linarith [hx i hi])
      rw [inv_eq_one_div, le_div_iff₀ h1S_pos]
      exact hle1.trans hprod_mul
    have h2 : (1 - S)⁻¹ ≤ 1 + S + 2 * S ^ 2 := by
      rw [inv_eq_one_div, div_le_iff₀ h1S_pos]
      have hdiff : (1 + S + 2 * S ^ 2) * (1 - S) - 1 = S ^ 2 * (1 - 2 * S) := by ring
      have hnn : 0 ≤ S ^ 2 * (1 - 2 * S) := mul_nonneg (sq_nonneg S) (by dsimp [S]; linarith)
      linarith
    exact h1.trans h2
  exact ⟨hlo s hx, hhi⟩

lemma sum_Icc_odd_eq_sq (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (2 * j - 1) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (m + 1) ∉ Finset.Icc 1 m := by simp [Finset.mem_Icc]
    rw [hIcc, Finset.sum_insert hnot, ih, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
    ring

lemma prodRatio_approx {n m : ℕ} (hn : 4 ≤ n) (hm : 4 * m ^ 2 ≤ n) :
    1 + (m : ℝ) ^ 2 / (n : ℝ) ≤ prodRatio n m ∧
      prodRatio n m ≤ 1 + (m : ℝ) ^ 2 / (n : ℝ) + 12 * (m : ℝ) ^ 4 / (n : ℝ) ^ 2 := by
  have hm_le_n : 4 * m ≤ n := by
    have : m ≤ m ^ 2 := Nat.le_self_pow (by omega) m
    omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let x : ℕ → ℝ := fun j => ((2 * j - 1 : ℕ) : ℝ) / ((n - j + 1 : ℕ) : ℝ)
  have hprod_eq : prodRatio n m = ∏ j ∈ Finset.Icc 1 m, (1 + x j) := by
    unfold prodRatio
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    have hden_ne : ((n - j + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show n - j + 1 ≠ 0 by omega)
    have hnum : ((n + j : ℕ) : ℝ) = ((n - j + 1 : ℕ) : ℝ) + ((2 * j - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show n + j = (n - j + 1) + (2 * j - 1) by omega)
    dsimp [x]
    rw [hnum, add_div, div_self hden_ne]
  have hx_nn : ∀ j ∈ Finset.Icc 1 m, 0 ≤ x j := fun j _ => by dsimp [x]; positivity
  have hden_bounds : ∀ j ∈ Finset.Icc 1 m,
      (n : ℝ) / 2 ≤ ((n - j + 1 : ℕ) : ℝ) ∧ ((n - j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    constructor
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast (show n ≤ (n - j + 1) * 2 by omega)
    · exact_mod_cast (show n - j + 1 ≤ n by omega)
  have hsum_odd : ∑ j ∈ Finset.Icc 1 m, ((2 * j - 1 : ℕ) : ℝ) = (m : ℝ) ^ 2 := by
    have h := sum_Icc_odd_eq_sq m
    exact_mod_cast h
  have hS_lo : (m : ℝ) ^ 2 / (n : ℝ) ≤ ∑ j ∈ Finset.Icc 1 m, x j := by
    calc (m : ℝ) ^ 2 / (n : ℝ)
        = ∑ j ∈ Finset.Icc 1 m, ((2 * j - 1 : ℕ) : ℝ) / (n : ℝ) := by
          rw [← Finset.sum_div, hsum_odd]
      _ ≤ ∑ j ∈ Finset.Icc 1 m, x j := by
          refine Finset.sum_le_sum fun j hj => ?_
          dsimp [x]
          have hpos : (0 : ℝ) < ((n - j + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - j + 1 by
            have := Finset.mem_Icc.mp hj; omega)
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos (hden_bounds j hj).2
  have hS_hi_2 : ∑ j ∈ Finset.Icc 1 m, x j ≤ 2 * (m : ℝ) ^ 2 / (n : ℝ) := by
    calc ∑ j ∈ Finset.Icc 1 m, x j
        ≤ ∑ j ∈ Finset.Icc 1 m, ((2 * j - 1 : ℕ) : ℝ) / ((n : ℝ) / 2) := by
          refine Finset.sum_le_sum fun j hj => ?_
          dsimp [x]
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (hden_bounds j hj).1
      _ = (m : ℝ) ^ 2 / ((n : ℝ) / 2) := by rw [← Finset.sum_div, hsum_odd]
      _ = 2 * (m : ℝ) ^ 2 / (n : ℝ) := by ring
  have hS_half : ∑ j ∈ Finset.Icc 1 m, x j ≤ 1 / 2 := by
    have hm4 : 4 * (m : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hm
    have h2m : 2 * (m : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact hS_hi_2.trans h2m
  obtain ⟨hlo, hhi⟩ := prod_one_add_approx (Finset.Icc 1 m) x hx_nn hS_half
  have hS_hi_sharp : ∑ j ∈ Finset.Icc 1 m, x j ≤ (m : ℝ) ^ 2 / (n : ℝ) + 4 * (m : ℝ) ^ 4 / (n : ℝ) ^ 2 := by
    have hterm_diff : ∀ j ∈ Finset.Icc 1 m,
        x j ≤ ((2 * j - 1 : ℕ) : ℝ) / (n : ℝ) + 4 * (m : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
      have hden_pos : (0 : ℝ) < ((n - j + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - j + 1 by omega)
      have hdiff : x j - ((2 * j - 1 : ℕ) : ℝ) / (n : ℝ) =
          ((2 * j - 1 : ℕ) : ℝ) * ((j - 1 : ℕ) : ℝ) / ((n : ℝ) * ((n - j + 1 : ℕ) : ℝ)) := by
        dsimp [x]
        have hsub : (n : ℝ) - ((n - j + 1 : ℕ) : ℝ) = ((j - 1 : ℕ) : ℝ) := by
          have hnat : (n : ℝ) = ((n - j + 1 : ℕ) : ℝ) + ((j - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show n = (n - j + 1) + (j - 1) by omega)
          linarith
        field_simp [hn_pos.ne', hden_pos.ne']
        linear_combination ((2 * j - 1 : ℕ) : ℝ) * hsub
      have h2j : ((2 * j - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show 2 * j - 1 ≤ 2 * m by omega)
      have hj1R : ((j - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show j - 1 ≤ m by omega)
      have hnum_le : ((2 * j - 1 : ℕ) : ℝ) * ((j - 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
        calc ((2 * j - 1 : ℕ) : ℝ) * ((j - 1 : ℕ) : ℝ) ≤ (2 * (m : ℝ)) * (m : ℝ) :=
              mul_le_mul h2j hj1R (Nat.cast_nonneg _) (by positivity)
          _ = 2 * (m : ℝ) ^ 2 := by ring
      have hden_ge : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) * ((n - j + 1 : ℕ) : ℝ) := by
        have := (hden_bounds j hj).1
        calc (n : ℝ) ^ 2 / 2 = (n : ℝ) * ((n : ℝ) / 2) := by ring
          _ ≤ (n : ℝ) * ((n - j + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left this hn_pos.le
      have hm_ge1 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      have hm23 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
        · simp
        · have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
          calc (m : ℝ) ^ 2 = (m : ℝ) ^ 2 * 1 := by ring
            _ ≤ (m : ℝ) ^ 2 * (m : ℝ) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
            _ = (m : ℝ) ^ 3 := by ring
      have hdiv_le : ((2 * j - 1 : ℕ) : ℝ) * ((j - 1 : ℕ) : ℝ) / ((n : ℝ) * ((n - j + 1 : ℕ) : ℝ)) ≤
          4 * (m : ℝ) ^ 3 / (n : ℝ) ^ 2 := by
        calc ((2 * j - 1 : ℕ) : ℝ) * ((j - 1 : ℕ) : ℝ) / ((n : ℝ) * ((n - j + 1 : ℕ) : ℝ))
            ≤ (2 * (m : ℝ) ^ 2) / ((n : ℝ) ^ 2 / 2) :=
              div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
          _ = 4 * (m : ℝ) ^ 2 / (n : ℝ) ^ 2 := by ring
          _ ≤ 4 * (m : ℝ) ^ 3 / (n : ℝ) ^ 2 := by gcongr
      linarith
    calc ∑ j ∈ Finset.Icc 1 m, x j
        ≤ ∑ j ∈ Finset.Icc 1 m, (((2 * j - 1 : ℕ) : ℝ) / (n : ℝ) + 4 * (m : ℝ) ^ 3 / (n : ℝ) ^ 2) :=
          Finset.sum_le_sum hterm_diff
      _ = (∑ j ∈ Finset.Icc 1 m, ((2 * j - 1 : ℕ) : ℝ) / (n : ℝ)) +
            (m : ℝ) * (4 * (m : ℝ) ^ 3 / (n : ℝ) ^ 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; simp
      _ = (m : ℝ) ^ 2 / (n : ℝ) + 4 * (m : ℝ) ^ 4 / (n : ℝ) ^ 2 := by
          rw [← Finset.sum_div, hsum_odd]; ring
  rw [hprod_eq]
  constructor
  · calc 1 + (m : ℝ) ^ 2 / (n : ℝ) ≤ 1 + ∑ i ∈ Finset.Icc 1 m, x i := by gcongr
      _ ≤ ∏ i ∈ Finset.Icc 1 m, (1 + x i) := hlo
  · have hS_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 m, x j := Finset.sum_nonneg hx_nn
    have hsq : 2 * (∑ j ∈ Finset.Icc 1 m, x j) ^ 2 ≤ 8 * (m : ℝ) ^ 4 / (n : ℝ) ^ 2 := by
      calc 2 * (∑ j ∈ Finset.Icc 1 m, x j) ^ 2
          ≤ 2 * (2 * (m : ℝ) ^ 2 / (n : ℝ)) ^ 2 := by gcongr
        _ = 8 * (m : ℝ) ^ 4 / (n : ℝ) ^ 2 := by ring
    calc ∏ i ∈ Finset.Icc 1 m, (1 + x i)
        ≤ 1 + ∑ i ∈ Finset.Icc 1 m, x i + 2 * (∑ i ∈ Finset.Icc 1 m, x i) ^ 2 := hhi
      _ ≤ 1 + ((m : ℝ) ^ 2 / (n : ℝ) + 4 * (m : ℝ) ^ 4 / (n : ℝ) ^ 2) + 8 * (m : ℝ) ^ 4 / (n : ℝ) ^ 2 := by
          gcongr
      _ = 1 + (m : ℝ) ^ 2 / (n : ℝ) + 12 * (m : ℝ) ^ 4 / (n : ℝ) ^ 2 := by ring

lemma exp_one_gt : (27 : ℝ) / 10 < Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num [Nat.factorial] at h
  linarith

lemma H_coeff_split {A : PowerSeries ℚ} (hA : IsSol A) {m : ℕ} (hm : 4 ≤ m) :
    ((H_ps A).coeff m : ℝ) =
      ((m + 1 : ℕ) : ℝ) * aR A m + ((m + 1 : ℕ) : ℝ) * aR A (m - 1) +
      ((m + 1 : ℕ) : ℝ) / 2 * ∑ i ∈ Finset.Icc 3 (m - 2), aR A i * aR A (m + 1 - i) := by
  have hsym := congr_arg (Rat.cast : ℚ → ℝ) (H_coeff_symm hA (by omega : 1 ≤ m))
  push_cast at hsym
  have hsym' : ((H_ps A).coeff m : ℝ) =
      ((m + 1 : ℕ) : ℝ) / 2 * ∑ i ∈ Finset.Icc 1 m, aR A i * aR A (m + 1 - i) := by
    simpa [aR] using hsym
  rw [hsym']
  have hsplit1 : ∑ i ∈ Finset.Icc 1 m, aR A i * aR A (m + 1 - i) =
      aR A 1 * aR A m + aR A 2 * aR A (m - 1) +
      (∑ i ∈ Finset.Icc 3 (m - 2), aR A i * aR A (m + 1 - i)) +
      aR A (m - 1) * aR A 2 + aR A m * aR A 1 := by
    have hIcc1 : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc2 : Finset.Icc 2 m = insert 2 (Finset.Icc 3 m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc3 : Finset.Icc 3 m = insert m (Finset.Icc 3 (m - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc4 : Finset.Icc 3 (m - 1) = insert (m - 1) (Finset.Icc 3 (m - 2)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc1, Finset.sum_insert (by simp), hIcc2, Finset.sum_insert (by simp),
      hIcc3, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      hIcc4, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega,
      show m + 1 - m = 1 by omega, show m + 1 - (m - 1) = 2 by omega]
    ring
  have ha1 : aR A 1 = 1 := by simp [aR, hA.2.1]
  have ha2 : aR A 2 = 1 := by simp [aR, coeff_A_two hA]
  rw [hsplit1, ha1, ha2]
  ring

lemma fac_ratio_mid_eq_gen : ∀ (m i : ℕ), 1 ≤ i → i ≤ m →
    ((i.factorial : ℝ) * ((m + 1 - i).factorial : ℝ)) / (m.factorial : ℝ) =
      ∏ t ∈ Finset.range (i - 1), ((i - t : ℕ) : ℝ) / ((m - t : ℕ) : ℝ) := by
  intro m i
  induction i generalizing m with
  | zero => intro h; omega
  | succ i ih =>
    intro _ him
    rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi_pos
    · simp [div_self (by positivity : (m.factorial : ℝ) ≠ 0)]
    · have hm1 : 1 ≤ m := by omega
      have ih' := ih (m - 1) hi_pos (by omega)
      have hfac_m : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
        have heq : m = (m - 1) + 1 := by omega
        conv_lhs => rw [heq, Nat.factorial_succ]
        push_cast
        have : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast heq.symm
        rw [this]
      have hfac_i : ((i + 1).factorial : ℝ) = ((i + 1 : ℕ) : ℝ) * (i.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hm_sub : (m - 1) + 1 - i = m + 1 - (i + 1) := by omega
      have hprod : ∏ t ∈ Finset.range i, ((i + 1 - t : ℕ) : ℝ) / ((m - t : ℕ) : ℝ) =
          (((i + 1 : ℕ) : ℝ) / (m : ℝ)) *
            ∏ t ∈ Finset.range (i - 1), ((i - t : ℕ) : ℝ) / ((m - 1 - t : ℕ) : ℝ) := by
        nth_rw 1 [show i = (i - 1) + 1 by omega, Finset.prod_range_succ']
        simp only [Nat.sub_zero, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun t _ => ?_
        rw [show i + 1 - (t + 1) = i - t by omega, show m - (t + 1) = m - 1 - t by omega]
      rw [Nat.add_sub_cancel, hprod, ← ih', hm_sub, hfac_i, hfac_m]
      have hne1 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
      have hne2 : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
      field_simp [hne1, hne2]

lemma fac_ratio_mid_bound {m i : ℕ} (hm : 7 ≤ m) (hi4 : 4 ≤ i) (hi_half : 2 * i ≤ m + 1) :
    ((i.factorial : ℝ) * ((m + 1 - i).factorial : ℝ)) / (m.factorial : ℝ) ≤
      (24 / (m : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (i - 4) := by
  have him : i ≤ m := by omega
  rw [fac_ratio_mid_eq_gen m i (by omega) him]
  have hi_eq : i - 1 = (i - 4) + 3 := by omega
  rw [hi_eq, Finset.prod_range_succ, Finset.prod_range_succ]
  have h1 : ∏ t ∈ Finset.range (i - 4 + 1), ((i - t : ℕ) : ℝ) / ((m - t : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) ^ (i - 4) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.sub_zero]
    have h0 : (i : ℝ) / (m : ℝ) ≤ 1 := by
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      rw [div_le_one hm_pos]; exact_mod_cast him
    have hrest : ∏ t ∈ Finset.range (i - 4), ((i - (t + 1) : ℕ) : ℝ) / ((m - (t + 1) : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) ^ (i - 4) := by
      calc ∏ t ∈ Finset.range (i - 4), ((i - (t + 1) : ℕ) : ℝ) / ((m - (t + 1) : ℕ) : ℝ)
          ≤ ∏ _t ∈ Finset.range (i - 4), (1 / 2 : ℝ) := by
            refine Finset.prod_le_prod (fun _ _ => by positivity) fun t ht => ?_
            have ht' : t < i - 4 := Finset.mem_range.mp ht
            have hden_pos : (0 : ℝ) < ((m - (t + 1) : ℕ) : ℝ) := by
              exact_mod_cast (show 0 < m - (t + 1) by omega)
            rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
            exact_mod_cast (show (i - (t + 1)) * 2 ≤ 1 * (m - (t + 1)) by omega)
        _ = (1 / 2 : ℝ) ^ (i - 4) := by rw [Finset.prod_const, Finset.card_range]
    calc (∏ t ∈ Finset.range (i - 4), ((i - (t + 1) : ℕ) : ℝ) / ((m - (t + 1) : ℕ) : ℝ)) *
          ((i : ℝ) / (m : ℝ))
        ≤ (1 / 2 : ℝ) ^ (i - 4) * 1 := mul_le_mul hrest h0 (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) ^ (i - 4) := mul_one _
  have h2 : ((i - (i - 4 + 1) : ℕ) : ℝ) / ((m - (i - 4 + 1) : ℕ) : ℝ) ≤ 6 / (m : ℝ) := by
    have hden_pos : (0 : ℝ) < ((m - (i - 4 + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < m - (i - 4 + 1) by omega)
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    rw [div_le_div_iff₀ hden_pos hm_pos]
    have hnum : i - (i - 4 + 1) = 3 := by omega
    rw [hnum]
    exact_mod_cast (show 3 * m ≤ 6 * (m - (i - 4 + 1)) by omega)
  have h3 : ((i - (i - 4 + 2) : ℕ) : ℝ) / ((m - (i - 4 + 2) : ℕ) : ℝ) ≤ 4 / (m : ℝ) := by
    have hden_pos : (0 : ℝ) < ((m - (i - 4 + 2) : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < m - (i - 4 + 2) by omega)
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    rw [div_le_div_iff₀ hden_pos hm_pos]
    have hnum : i - (i - 4 + 2) = 2 := by omega
    rw [hnum]
    exact_mod_cast (show 2 * m ≤ 4 * (m - (i - 4 + 2)) by omega)
  calc (∏ t ∈ Finset.range (i - 4 + 1), ((i - t : ℕ) : ℝ) / ((m - t : ℕ) : ℝ)) *
        (((i - (i - 4 + 1) : ℕ) : ℝ) / ((m - (i - 4 + 1) : ℕ) : ℝ)) *
        (((i - (i - 4 + 2) : ℕ) : ℝ) / ((m - (i - 4 + 2) : ℕ) : ℝ))
      ≤ (1 / 2 : ℝ) ^ (i - 4) * (6 / (m : ℝ)) * (4 / (m : ℝ)) := by gcongr
    _ = (24 / (m : ℝ) ^ 2) * (1 / 2 : ℝ) ^ (i - 4) := by ring

/-! ## The normalized coefficient recurrence -/

lemma aR_nonneg {A : PowerSeries ℚ} (hA : IsSol A) (n : ℕ) : 0 ≤ aR A n := by
  unfold aR
  exact_mod_cast coeff_A_nonneg hA n

noncomputable def scaleA (s β : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * (n : ℝ) ^ β / s ^ n

noncomputable def normalizedA (A : PowerSeries ℚ) (s β : ℝ) (n : ℕ) : ℝ :=
  aR A n / scaleA s β n

lemma scaleA_pos {s : ℝ} (hs : 0 < s) (β : ℝ) {n : ℕ} (hn : 0 < n) :
    0 < scaleA s β n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  unfold scaleA
  positivity

lemma aR_eq_normalizedA (A : PowerSeries ℚ) {s : ℝ} (hs : 0 < s) (β : ℝ) {n : ℕ} (hn : 0 < n) :
    aR A n = normalizedA A s β n * scaleA s β n := by
  exact (div_mul_cancel₀ _ (scaleA_pos hs β hn).ne').symm

lemma normalizedA_nonneg {A : PowerSeries ℚ} (hA : IsSol A) {s : ℝ} (hs : 0 < s)
    (β : ℝ) {n : ℕ} (hn : 0 < n) : 0 ≤ normalizedA A s β n :=
  div_nonneg (aR_nonneg hA n) (scaleA_pos hs β hn).le

lemma H_mid_symmetric_le {A : PowerSeries ℚ} (hA : IsSol A) (m : ℕ) :
    (∑ i ∈ Finset.Icc 3 (m - 2), aR A i * aR A (m + 1 - i)) ≤
      2 * ∑ i ∈ Finset.Icc 3 ((m + 1) / 2), aR A i * aR A (m + 1 - i) := by
  let f := fun i => aR A i * aR A (m + 1 - i)
  change (∑ i ∈ _, f i) ≤ 2 * ∑ i ∈ _, f i
  have hf : ∀ i, 0 ≤ f i := fun i => mul_nonneg (aR_nonneg hA _) (aR_nonneg hA _)
  let U := (Finset.Icc 3 (m - 2)).filter (fun i => (m + 1) / 2 < i)
  have heq : ∑ i ∈ U, f i = ∑ j ∈ U.image (fun i => m + 1 - i), f j := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
      change aR A i * aR A (m + 1 - i) = aR A (m + 1 - i) * aR A (m + 1 - (m + 1 - i))
      rw [show m + 1 - (m + 1 - i) = i by omega, mul_comm]
    · intro i hi j hj hij
      have hi' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
      have hj' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
      change m + 1 - i = m + 1 - j at hij
      omega
  have hU : U.image (fun i => m + 1 - i) ⊆ Finset.Icc 3 ((m + 1) / 2) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hi, hmid⟩ := Finset.mem_filter.mp hi
    have hb := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hL : (Finset.Icc 3 (m - 2)).filter (fun i => ¬ ((m + 1) / 2 < i)) ⊆
      Finset.Icc 3 ((m + 1) / 2) := by
    intro i hi
    obtain ⟨hi, hmid⟩ := Finset.mem_filter.mp hi
    have hb := Finset.mem_Icc.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun i => (m + 1) / 2 < i)]
  change (∑ i ∈ U, f i) + _ ≤ _
  rw [heq, two_mul]
  exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hU (fun i _ _ => hf i))
    (Finset.sum_le_sum_of_subset_of_nonneg hL (fun i _ _ => hf i))

lemma fac_ratio_mid_bound' {m i : ℕ} (hm : 7 ≤ m) (hi : 3 ≤ i) (hhalf : 2 * i ≤ m + 1) :
    (i.factorial : ℝ) * ((m + 1 - i).factorial : ℝ) / (m.factorial : ℝ) ≤
      48 / (m : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (i - 3) := by
  rcases eq_or_lt_of_le hi with rfl | hi
  · rw [fac_ratio_mid_eq_gen m 3 (by omega) (by omega)]
    norm_num [Finset.prod_range_succ]
    have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hp' : (0 : ℝ) < (m - 1 : ℕ) := by exact_mod_cast (show 0 < m - 1 by omega)
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
    have hmR : (7 : ℝ) ≤ m := by exact_mod_cast hm
    rw [div_le_div_iff₀ (mul_pos hp hp') (by positivity), hcast]
    nlinarith
  · have h := fac_ratio_mid_bound hm (show 4 ≤ i by omega) hhalf
    rw [show i - 3 = (i - 4) + 1 by omega, pow_succ]
    convert h using 1 <;> ring

lemma H_mid_bound' {A : PowerSeries ℚ} (hA : IsSol A) {C R s β : ℝ}
    (hC : 1 ≤ C) (hRs : 0 ≤ R * s) (hs : 0 < s) (hRs' : R * s ≤ 3 / 2) (hβ : 0 ≤ β)
    (hfixed : ∀ i ≥ 1, aR A i ≤ C * (i.factorial : ℝ) * R ^ i) :
    ∃ K : ℝ, 0 < K ∧ ∀ (B : ℝ) (n m : ℕ), 0 ≤ B →
      (∀ j, 4 ≤ j → j < n → normalizedA A s β j ≤ B) → 7 ≤ m → m < n →
      ((m + 1 : ℕ) : ℝ) / 2 * ∑ i ∈ Finset.Icc 3 (m - 2), aR A i * aR A (m + 1 - i) ≤
        ((m + 1 : ℕ) : ℝ) * (B * (K / (m : ℝ) ^ 2) * scaleA s β m) := by
  refine ⟨648 * C / s, by positivity, ?_⟩
  intro B n m hB hbound hm hmn
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  let S := Finset.Icc 3 ((m + 1) / 2)
  let D := B * (162 * C / s / (m : ℝ) ^ 2) * scaleA s β m
  have hD : 0 ≤ D := by
    have := (scaleA_pos hs β hm0).le
    dsimp [D]
    positivity
  have hsum : ∑ i ∈ S, aR A i * aR A (m + 1 - i) ≤ D * 4 := by
    calc
      _ ≤ ∑ i ∈ S, D * (3 / 4 : ℝ) ^ (i - 3) := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hi3, hih⟩ := Finset.mem_Icc.mp hi
        let j := m + 1 - i
        have hj4 : 4 ≤ j := by dsimp [j]; omega
        have hjm : j ≤ m := by dsimp [j]; omega
        have hij : i + j = m + 1 := by dsimp [j]; omega
        have hjs : 0 < s ^ j := pow_pos hs _
        have hms : 0 < s ^ m := pow_pos hs _
        have hsj : 0 < scaleA s β j := scaleA_pos hs β (by omega)
        have hjpow : (j : ℝ) ^ β ≤ (m : ℝ) ^ β :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hjm) hβ
        have hjbd : aR A j ≤ B * scaleA s β j := by
          rw [aR_eq_normalizedA A hs β (show 0 < j by omega)]
          exact mul_le_mul_of_nonneg_right (hbound j hj4 (by omega)) hsj.le
        have hfr := fac_ratio_mid_bound' hm hi3 (by omega : 2 * i ≤ m + 1)
        have hfr' : (i.factorial : ℝ) * (j.factorial : ℝ) ≤
            (48 / (m : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (i - 3)) * (m.factorial : ℝ) :=
          (div_le_iff₀ (by positivity)).mp hfr
        have hpower : R ^ i / s ^ j = (R * s) ^ i / s / s ^ m := by
          rw [mul_pow]
          have he : s ^ (i + j) = s * s ^ m := by rw [hij, pow_succ']
          rw [pow_add] at he
          field_simp
          rw [mul_assoc, ← he]
          ring
        have hrp : (R * s) ^ i ≤ (3 / 2 : ℝ) ^ i := pow_le_pow_left₀ hRs hRs' _
        calc
          aR A i * aR A (m + 1 - i) ≤ (C * (i.factorial : ℝ) * R ^ i) * (B * scaleA s β j) := by
            exact mul_le_mul (hfixed i (by omega)) hjbd (aR_nonneg hA _) ((aR_nonneg hA i).trans (hfixed i (by omega)))
          _ = C * B * ((i.factorial : ℝ) * (j.factorial : ℝ)) * (j : ℝ) ^ β * (R ^ i / s ^ j) := by
            unfold scaleA; ring
          _ ≤ C * B * ((48 / (m : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (i - 3)) * (m.factorial : ℝ)) *
                (m : ℝ) ^ β * ((3 / 2 : ℝ) ^ i / s / s ^ m) := by
            rw [hpower]
            gcongr
          _ = D * (3 / 4 : ℝ) ^ (i - 3) := by
            rw [show i = (i - 3) + 3 by omega, pow_add]
            simp only [Nat.add_sub_cancel]
            dsimp [D, scaleA]
            rw [show (3 / 4 : ℝ) = (1 / 2) * (3 / 2) by norm_num, mul_pow]
            ring
      _ ≤ D * 4 := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ hD
        have hsub : S ⊆ Finset.Icc 3 (m + 3) := by
          intro i hi
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hi
          exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
        have he : Finset.Icc 3 (m + 3) = (Finset.range (m+1)).image (fun i => i + 3) := by
          ext i
          simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · intro hi; exact ⟨i-3, by omega, by omega⟩
          · rintro ⟨j, hj, rfl⟩; omega
        rw [he, Finset.sum_image (fun _ _ _ _ h => by omega)]
        simp only [Nat.add_sub_cancel]
        exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).sum_le_tsum _
          (fun _ _ => by positivity) |>.trans_eq (by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)
  have hsym := H_mid_symmetric_le hA m
  have h := mul_le_mul_of_nonneg_left (hsym.trans (mul_le_mul_of_nonneg_left hsum (by norm_num)))
    (show 0 ≤ ((m + 1 : ℕ) : ℝ) / 2 by positivity)
  refine h.trans_eq ?_
  dsimp [D]
  ring

noncomputable def leadMass (s : ℝ) (r : ℕ) : ℝ := s ^ (r + 1) / (r.factorial : ℝ)

noncomputable def curvature (n r : ℕ) : ℝ := 3 * (r : ℝ) * ((r - 1 : ℕ) : ℝ) / ((n : ℝ) + r)

noncomputable def binomialV (n r : ℕ) : ℝ :=
  ((n + r).choose r : ℝ) +
    if 2 ≤ r then 3 * ((n + 1 : ℕ) : ℝ) * ((n + r - 1).choose (r - 2) : ℝ) else 0

lemma binomialV_nonneg (n r : ℕ) : 0 ≤ binomialV n r := by
  unfold binomialV; split_ifs <;> positivity

lemma binomialV_eq (n r : ℕ) :
    binomialV n r = ((n + r).choose r : ℝ) * (1 + curvature n r) := by
  rcases r with _ | _ | r
  · simp [binomialV, curvature]
  · simp [binomialV, curvature]
  · change binomialV n (r + 2) = ((n + (r + 2)).choose (r + 2) : ℝ) * _
    have h1 := Nat.add_one_mul_choose_eq (n + (r + 1)) r
    have h2 := Nat.choose_succ_right_eq (n + (r + 2)) (r + 1)
    have h1' : ((n : ℝ) + (r + 2 : ℕ)) * ((n + (r + 1)).choose r : ℝ) =
        ((n + (r + 2)).choose (r + 1) : ℝ) * (r + 1 : ℕ) := by
      exact_mod_cast h1
    have h2' : ((n + (r + 2)).choose (r + 2) : ℝ) * (r + 2 : ℕ) =
        ((n + (r + 2)).choose (r + 1) : ℝ) * (n + 1 : ℕ) := by
      rw [show n + (r + 2) - (r + 1) = n + 1 by omega] at h2
      exact_mod_cast h2
    rw [binomialV, if_pos (by omega : 2 ≤ r + 2), curvature,
      show n + (r + 2) - 1 = n + (r + 1) by omega,
      show r + 2 - 2 = r by omega, show r + 2 - 1 = r + 1 by omega]
    have hd : (n : ℝ) + (r + 2 : ℕ) ≠ 0 := by positivity
    field_simp [hd]
    linear_combination 3 * (↑(n + 1) : ℝ) * h1' - 3 * (↑(r + 1) : ℝ) * h2'

noncomputable def facScale (s : ℝ) (n r : ℕ) : ℝ :=
  ((n - r).factorial : ℝ) / (n.factorial : ℝ) * s ^ (r + 1)

lemma binomialV_mul_scale {s : ℝ} {n r : ℕ} (hr : r ≤ n) :
    binomialV n r * facScale s n r = leadMass s r * prodRatio n r * (1 + curvature n r) := by
  rw [binomialV_eq, facScale, leadMass]
  linear_combination (1 + curvature n r) * s ^ (r + 1) * choose_mul_fac_ratio hr

abbrev halfLength (n : ℕ) : ℕ := n - 1 - (n - 1) / 2

noncomputable def powerRatio (β : ℝ) (n k : ℕ) : ℝ := (((n - k : ℕ) : ℝ) / (n : ℝ)) ^ β

lemma powerRatio_nonneg (β : ℝ) (n k : ℕ) : 0 ≤ powerRatio β n k := by
  unfold powerRatio; positivity

lemma powerRatio_le_one {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    powerRatio β n k ≤ 1 := by
  rw [powerRatio, ← Real.one_rpow β]
  refine Real.rpow_le_rpow (by positivity) ?_ hβ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  exact (div_le_one hnR).mpr (by exact_mod_cast Nat.sub_le n k)

noncomputable def firstWeight (s β : ℝ) (n r : ℕ) : ℝ :=
  if r < halfLength n then binomialV n r * facScale s n r * powerRatio β n (r + 1) else 0

noncomputable def secondWeight (s β : ℝ) (n r : ℕ) : ℝ :=
  if r < halfLength n then
    binomialV n r * facScale s n r * (s / ((n - (r+1) : ℕ) : ℝ)) * powerRatio β n (r + 2) else 0

noncomputable def rawWeight (s β : ℝ) (n k : ℕ) : ℝ :=
  (if 1 ≤ k then firstWeight s β n (k - 1) else 0) +
    if 2 ≤ k then secondWeight s β n (k - 2) else 0

lemma rawWeight_nonneg {s : ℝ} (hs : 0 ≤ s) (β : ℝ) (n k : ℕ) : 0 ≤ rawWeight s β n k := by
  have hf (r : ℕ) : 0 ≤ facScale s n r := by unfold facScale; positivity
  have h₁ (r : ℕ) : 0 ≤ firstWeight s β n r := by
    unfold firstWeight
    split_ifs
    · exact mul_nonneg (mul_nonneg (binomialV_nonneg _ _) (hf _)) (powerRatio_nonneg ..)
    · exact le_rfl
  have h₂ (r : ℕ) : 0 ≤ secondWeight s β n r := by
    unfold secondWeight
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (binomialV_nonneg _ _) (hf _)) (by positivity))
        (powerRatio_nonneg ..)
    · exact le_rfl
  unfold rawWeight
  split_ifs <;> first | exact add_nonneg (h₁ _) (h₂ _) | simpa using h₁ (k-1) | simpa using h₂ (k-2) | norm_num

lemma sum_rawWeight (s β : ℝ) {n : ℕ} (hn : 14 ≤ n) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 (n - 4), rawWeight s β n k * f k =
      ∑ r ∈ Finset.range (halfLength n),
        (firstWeight s β n r * f (r + 1) + secondWeight s β n r * f (r + 2)) := by
  unfold rawWeight
  simp only [add_mul, Finset.sum_add_distrib]
  congr 1
  · have hset : Finset.Icc 1 (n - 4) = (Finset.range (n - 4)).image (fun r => r + 1) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hi; exact ⟨i - 1, by omega, by omega⟩
      · rintro ⟨r, hr, rfl⟩; omega
    rw [hset, Finset.sum_image (fun _ _ _ _ h => by omega)]
    simp only [Nat.le_add_left, if_true, Nat.add_sub_cancel]
    refine Finset.sum_subset (Finset.range_mono (by dsimp [halfLength]; omega : halfLength n ≤ n - 4)) ?_ |>.symm
    intro r _ hr
    simp [firstWeight, show ¬ r < halfLength n by simpa using hr]
  · have hset : Finset.Icc 1 (n - 4) = insert 1 (Finset.Icc 2 (n - 4)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hset' : Finset.Icc 2 (n - 4) = (Finset.range (n - 5)).image (fun r => r + 2) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hi; exact ⟨i - 2, by omega, by omega⟩
      · rintro ⟨r, hr, rfl⟩; omega
    rw [hset, Finset.sum_insert (by simp), hset', Finset.sum_image (fun _ _ _ _ h => by omega)]
    simp only [Nat.reduceLeDiff, ↓reduceIte, zero_mul, zero_add, Nat.le_add_left, if_true,
      Nat.add_sub_cancel]
    refine Finset.sum_subset (Finset.range_mono (by dsimp [halfLength]; omega : halfLength n ≤ n - 5)) ?_ |>.symm
    intro r _ hr
    simp [secondWeight, show ¬ r < halfLength n by simpa using hr]

lemma norm_first_factor {s β : ℝ} (hs : 0 < s) {n r : ℕ} (hr : r + 1 < n) :
    ((n - r : ℕ) : ℝ) * scaleA s β (n - (r+1)) / scaleA s β n =
      facScale s n r * powerRatio β n (r+1) := by
  have hf : ((n - r).factorial : ℝ) =
      ((n - r : ℕ) : ℝ) * ((n - (r + 1)).factorial : ℝ) := by
    have he : n - r = (n - (r+1)) + 1 := by omega
    nth_rw 1 [he]
    rw [Nat.factorial_succ, Nat.cast_mul, ← he]
  have hs_pow : s ^ n = s ^ (r + 1) * s ^ (n - (r + 1)) := by
    rw [← pow_add]; congr 1; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnp : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hnR _
  rw [facScale, powerRatio, Real.div_rpow (by positivity) (by positivity), scaleA, scaleA, hf]
  nth_rw 1 [hs_pow]
  field_simp [(pow_pos hs _).ne', hnp.ne']

lemma norm_second_factor {s β : ℝ} (hs : 0 < s) {n r : ℕ} (hr : r + 2 < n) :
    ((n - r : ℕ) : ℝ) * scaleA s β (n - (r+2)) / scaleA s β n =
      facScale s n r * (s / ((n - (r+1) : ℕ) : ℝ)) * powerRatio β n (r+2) := by
  have hf : ((n - r).factorial : ℝ) = ((n - r : ℕ) : ℝ) * ((n - (r + 1) : ℕ) : ℝ) *
      ((n - (r + 2)).factorial : ℝ) := by
    have he : n - r = (n - (r+1)) + 1 := by omega
    have he' : n - (r+1) = (n - (r+2)) + 1 := by omega
    nth_rw 1 [he]
    rw [Nat.factorial_succ, Nat.cast_mul, ← he]
    nth_rw 1 [he']
    rw [Nat.factorial_succ, Nat.cast_mul, ← he', mul_assoc]
  have hs_pow : s ^ n = s ^ (r + 1) * s * s ^ (n - (r + 2)) := by
    rw [← pow_succ, ← pow_add]; congr 1; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hrR : (0 : ℝ) < (n - (r+1) : ℕ) := by exact_mod_cast (show 0 < n - (r+1) by omega)
  have hnp : 0 < (n : ℝ) ^ β := Real.rpow_pos_of_pos hnR _
  rw [facScale, powerRatio, Real.div_rpow (by positivity) (by positivity), scaleA, scaleA, hf]
  nth_rw 1 [hs_pow]
  field_simp [(pow_pos hs _).ne', hnp.ne', hrR.ne']

noncomputable def middleH (A : PowerSeries ℚ) (m : ℕ) : ℝ :=
  ((m + 1 : ℕ) : ℝ) / 2 * ∑ i ∈ Finset.Icc 3 (m - 2), aR A i * aR A (m + 1 - i)

lemma middleH_nonneg {A : PowerSeries ℚ} (hA : IsSol A) (m : ℕ) : 0 ≤ middleH A m := by
  unfold middleH
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  exact mul_nonneg (aR_nonneg hA i) (aR_nonneg hA _)

noncomputable def topResidual (A : PowerSeries ℚ) (s β : ℝ) (n : ℕ) : ℝ :=
  ((Vle A ((n - 1) / 2) ^ n).coeff (n - 1) : ℝ) / (n : ℝ) / scaleA s β n

lemma Vle_coeff_nonneg {A : PowerSeries ℚ} (hA : IsSol A) (M k r : ℕ) :
    0 ≤ ((Vle A M ^ (k + 1)).coeff r : ℝ) := by
  rw [Vle, invOneSub_pow_coeff (Hle_coeff_zero hA M)]
  push_cast
  have hpow : ∀ q j, 0 ≤ (Hle A M ^ q).coeff j := by
    intro q
    induction q with
    | zero => intro j; simp [coeff_one]; split_ifs <;> norm_num
    | succ q ih =>
      intro j
      rw [pow_succ, coeff_mul_eq_range]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (ih i) (Hle_coeff_nonneg hA M _)
  exact Finset.sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hpow q r)

lemma topResidual_nonneg {A : PowerSeries ℚ} (hA : IsSol A) {s β : ℝ} (hs : 0 < s)
    {n : ℕ} (hn : 0 < n) : 0 ≤ topResidual A s β n := by
  unfold topResidual
  refine div_nonneg (div_nonneg ?_ (Nat.cast_nonneg _)) (scaleA_pos hs β hn).le
  have h := Vle_coeff_nonneg hA ((n-1)/2) (n-1) (n-1)
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h

lemma exp_coeff_bounds {A : PowerSeries ℚ} (hA : IsSol A) {C R s β : ℝ}
    (hC : 1 ≤ C) (hR : 1 ≤ R) (hs : 0 < s) (hRs : R * s ≤ 3 / 2) (hβ : 0 ≤ β)
    (hbd : ∀ i ≥ 1, aR A i ≤ C * (i.factorial : ℝ) * R ^ i) :
    ∃ (N : ℕ) (D U V : ℝ), 14 ≤ N ∧ 0 < D ∧ 0 < U ∧ 0 < V ∧ ∀ n ≥ N,
      topResidual A s β n ≤ D * (Real.exp 1 / 3) ^ n ∧
      ∀ r ≤ n / 2,
        let M := (n - 1) / 2
        ((Vle A M ^ (n + 1)).coeff r : ℝ) * facScale s n r ≤ U * (2 / 3 : ℝ) ^ r ∧
        (E1 A n M r + E2 A n M r) * facScale s n r ≤ V / (n : ℝ) ^ 2 * (2 / 3 : ℝ) ^ r := by
  have ht : 0 < 3 * s := by positivity
  have hRt : R * (3 * s) < 2 * Real.exp 1 := by
    nlinarith [exp_one_gt]
  obtain ⟨N₁, hN₁, D, hD, htop⟩ := Vle_top_bound hA hC hR hbd ht hRt
  obtain ⟨N₂, hN₂, U, hU, hVle⟩ := Vle_coeff_geom_bound hA hC hR hbd ht hRt
  obtain ⟨N₃, hN₃, V, hV, hE⟩ := E1_E2_geom_bound hA hC hR hbd ht hRt
  refine ⟨max 14 (max N₁ (max N₂ N₃)), D, U*s, V*s, le_max_left .., hD, by positivity, by positivity, ?_⟩
  intro n hn
  have hn14 : 14 ≤ n := (le_max_left ..).trans hn
  have h1 : N₁ ≤ n := by omega
  have h2 : N₂ ≤ n := by omega
  have h3 : N₃ ≤ n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : (1 : ℝ) ≤ (n : ℝ)^β := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) hβ
  have hg (r : ℕ) : (2 / (3 * s)) ^ r * s ^ (r + 1) = s * (2 / 3) ^ r := by
    rw [pow_succ, ← mul_assoc, ← mul_pow, show 2 / (3 * s) * s = 2/3 by field_simp]
    ring
  refine ⟨?_, fun r hr => ?_⟩
  · have hh := htop n h1
    have hh' : ((Vle A ((n-1)/2) ^ n).coeff (n-1) : ℝ) ≤
        D * (Real.exp 1 / 3) ^ n * (n : ℝ) * scaleA s β n := by
      refine hh.trans ?_
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hnp : (1 : ℝ) ≤ (n : ℝ) * (n : ℝ)^β := one_le_mul_of_one_le_of_one_le hn1 hp
      have he : (Real.exp 1 / (3*s)) ^ n = (Real.exp 1 / 3) ^ n / s ^ n := by
        rw [← div_pow]; congr 1; field_simp
      rw [he, scaleA]
      calc D * (n.factorial : ℝ) * ((Real.exp 1 / 3)^n / s^n)
          = (D * (Real.exp 1 / 3)^n * (n.factorial : ℝ) / s^n) * 1 := by ring
        _ ≤ (D * (Real.exp 1 / 3)^n * (n.factorial : ℝ) / s^n) * ((n : ℝ) * (n : ℝ)^β) := by
          gcongr
        _ = D * (Real.exp 1 / 3)^n * (n : ℝ) * ((n.factorial : ℝ) * (n : ℝ)^β / s^n) := by ring
    exact (div_le_iff₀ (scaleA_pos hs β (by omega))).mpr ((div_le_iff₀ hnR).mpr (hh'.trans_eq (by ring)))
  · dsimp only
    have hv := mul_le_mul_of_nonneg_right (hVle n h2 r hr) (pow_nonneg hs.le (r+1))
    have he := mul_le_mul_of_nonneg_right (hE n h3 r hr) (pow_nonneg hs.le (r+1))
    rw [mul_assoc, mul_assoc, hg] at hv he
    exact ⟨hv.trans_eq (by ring), he.trans_eq (by ring)⟩

lemma normalized_H_split {A : PowerSeries ℚ} (hA : IsSol A) {s β : ℝ} (hs : 0 < s)
    {n r : ℕ} (hr : r < halfLength n) (hn : 14 ≤ n) :
    let m := n - (r + 1)
    ((H_ps A).coeff m : ℝ) / scaleA s β n = facScale s n r *
      (powerRatio β n (r+1) * normalizedA A s β m +
       (s / (m : ℝ)) * powerRatio β n (r+2) * normalizedA A s β (n - (r+2)) +
       powerRatio β n (r+1) * (middleH A m / (((m+1 : ℕ) : ℝ) * scaleA s β m))) := by
  intro m
  have hrL : r < n - 1 - (n - 1) / 2 := hr
  have hm : 7 ≤ m := by dsimp [m]; omega
  have hf := norm_first_factor (β := β) hs (show r+1 < n by omega)
  have hg := norm_second_factor (β := β) hs (show r+2 < n by omega)
  change ((n-r : ℕ) : ℝ) * scaleA s β m / scaleA s β n = _ at hf
  have hnmr : n - r = m+1 := by dsimp [m]; omega
  rw [hnmr] at hf hg
  have hsplit := H_coeff_split hA (show 4 ≤ m by omega)
  rw [show m - 1 = n - (r+2) by dsimp [m]; omega] at hsplit
  rw [hsplit]
  have hpos : 0 < ((m+1 : ℕ) : ℝ) * scaleA s β m := by
    have := scaleA_pos hs β (show 0 < m by omega)
    positivity
  have hx : ((m+1 : ℕ) : ℝ) * aR A m / scaleA s β n =
      facScale s n r * (powerRatio β n (r+1) * normalizedA A s β m) := by
    calc
      _ = (((m+1 : ℕ) : ℝ) * scaleA s β m / scaleA s β n) * normalizedA A s β m := by
        nth_rw 1 [aR_eq_normalizedA A hs β (show 0 < m by omega)]
        ring
      _ = _ := by rw [hf]; ring
  have hy : ((m+1 : ℕ) : ℝ) * aR A (n-(r+2)) / scaleA s β n =
      facScale s n r * ((s/(m:ℝ)) * powerRatio β n (r+2) * normalizedA A s β (n-(r+2))) := by
    calc
      _ = (((m+1 : ℕ) : ℝ) * scaleA s β (n-(r+2)) / scaleA s β n) * normalizedA A s β (n-(r+2)) := by
        nth_rw 1 [aR_eq_normalizedA A hs β (show 0 < n-(r+2) by omega)]
        ring
      _ = _ := by rw [hg]; ring
  have hz : middleH A m / scaleA s β n =
      (facScale s n r * powerRatio β n (r+1)) * (middleH A m / (((m+1 : ℕ) : ℝ) * scaleA s β m)) := by
    rw [← hf]
    field_simp [hpos.ne', (scaleA_pos hs β (show 0 < n by omega)).ne', (scaleA_pos hs β (show 0 < m by omega)).ne']
  change (((m+1 : ℕ) : ℝ) * aR A m + ((m+1 : ℕ) : ℝ) * aR A (n-(r+2)) + middleH A m) /
      scaleA s β n = _
  rw [add_div, add_div, hx, hy, hz]
  ring

/-- The two endpoint pairs of the convolution for `A' A` give the renewal weights.
The remaining convolution terms are bounded using an upper bound on the earlier normalized
coefficients. The term from the truncated series alone decays geometrically. -/
lemma normalized_remainder {A : PowerSeries ℚ} (hA : IsSol A) {C R s β : ℝ}
    (hC : 1 ≤ C) (hR : 1 ≤ R) (hs : 0 < s) (hs1 : s ≤ 1) (hRs : R * s ≤ 3 / 2) (hβ : 0 ≤ β)
    (hbd : ∀ i ≥ 1, aR A i ≤ C * (i.factorial : ℝ) * R ^ i) :
    ∃ (N : ℕ) (D K U : ℝ), 14 ≤ N ∧ 0 < D ∧ 0 < K ∧ 0 < U ∧ ∀ n ≥ N,
      (∀ r < halfLength n,
        0 ≤ firstWeight s β n r ∧ 0 ≤ secondWeight s β n r ∧
        firstWeight s β n r ≤ U * (2 / 3 : ℝ) ^ r ∧
        secondWeight s β n r ≤ U * (2 / 3 : ℝ) ^ r) ∧
      topResidual A s β n ≤ D * (Real.exp 1 / 3) ^ n ∧
      let e := normalizedA A s β n -
        (∑ k ∈ Finset.Icc 1 (n - 4), rawWeight s β n k * normalizedA A s β (n-k)) -
          topResidual A s β n
      0 ≤ e ∧ ∀ B ≥ 0, (∀ j, 4 ≤ j → j < n → normalizedA A s β j ≤ B) →
        e ≤ B * K / (n : ℝ) ^ 2 := by
  obtain ⟨N, D, U, V, hN, hD, hU, hV, hest⟩ := exp_coeff_bounds hA hC hR hs hRs hβ hbd
  obtain ⟨K₀, hK₀, hmid⟩ := H_mid_bound' hA hC (mul_nonneg (by linarith) hs.le) hs hRs hβ hbd
  let K := 4 * K₀ * U + 2 * V
  refine ⟨N, D, 3*K, U, hN, hD, by dsimp [K]; positivity, hU, ?_⟩
  intro n hn
  have hn14 := hN.trans hn
  have hn0 : 0 < n := by omega
  obtain ⟨htop, hv⟩ := hest n hn
  let M := (n - 1) / 2
  have hnonneg (r : ℕ) : 0 ≤ facScale s n r := by unfold facScale; positivity
  have hbin (r : ℕ) : binomialV n r ≤ ((Vle A M ^ (n+1)).coeff r : ℝ) := by
    rw [Vle_pow_split hA (by dsimp [M]; omega : 2 ≤ M)]
    unfold binomialV
    linarith [E1_nonneg hA n M r, E2_nonneg hA n M r]
  have hsm (r : ℕ) (hr : r < halfLength n) : 0 ≤ s / ((n - (r+1) : ℕ) : ℝ) ∧
      s / ((n - (r+1) : ℕ) : ℝ) ≤ 1 := by
    have hrL : r < n - 1 - (n - 1) / 2 := hr
    have hm : (1 : ℝ) ≤ (n - (r+1) : ℕ) := by exact_mod_cast (show 1 ≤ n-(r+1) by omega)
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (hs1.trans hm)⟩
  have hweights : ∀ r < halfLength n,
      0 ≤ firstWeight s β n r ∧ 0 ≤ secondWeight s β n r ∧
      firstWeight s β n r ≤ U * (2 / 3 : ℝ) ^ r ∧
      secondWeight s β n r ≤ U * (2 / 3 : ℝ) ^ r := by
    intro r hr
    have hrL : r < n - 1 - (n - 1) / 2 := hr
    simp only [firstWeight, secondWeight, if_pos hr]
    have hvg := (hv r (by omega)).1
    have hbg := (mul_le_mul_of_nonneg_right (hbin r) (hnonneg r)).trans hvg
    have hp₁ := powerRatio_nonneg β n (r+1)
    have hp₂ := powerRatio_nonneg β n (r+2)
    have hb := mul_nonneg (binomialV_nonneg n r) (hnonneg r)
    refine ⟨mul_nonneg hb hp₁, mul_nonneg (mul_nonneg hb (hsm r hr).1) hp₂, ?_, ?_⟩
    · exact (mul_le_of_le_one_right hb (powerRatio_le_one hβ hn0 _)).trans hbg
    · exact (mul_le_of_le_one_right (mul_nonneg hb (hsm r hr).1)
        (powerRatio_le_one hβ hn0 _)).trans ((mul_le_of_le_one_right hb (hsm r hr).2).trans hbg)
  refine ⟨hweights, htop, ?_⟩
  dsimp only
  rw [sum_rawWeight s β hn14]
  have hlag := lagrange_split hA (by omega : 2 ≤ n)
  change aR A n = _ + ∑ r ∈ Finset.range (halfLength n),
    ((Vle A M ^ (n+1)).coeff r : ℝ) * ((H_ps A).coeff (n-1-r) : ℝ) at hlag
  let F := fun r =>
    let m := n - (r+1)
    let p := powerRatio β n (r + 1)
    let q := powerRatio β n (r + 2)
    let x := p * normalizedA A s β m
    let y := (s / (m : ℝ)) * q * normalizedA A s β (n - (r + 2))
    let z := p * (middleH A m / (((m+1 : ℕ) : ℝ) * scaleA s β m))
    (((Vle A M ^ (n+1)).coeff r : ℝ) * facScale s n r) * z +
      ((E1 A n M r + E2 A n M r) * facScale s n r) * (x+y)
  have hex : normalizedA A s β n -
      (∑ r ∈ Finset.range (halfLength n), (firstWeight s β n r * normalizedA A s β (n-(r+1)) +
       secondWeight s β n r * normalizedA A s β (n-(r+2)))) - topResidual A s β n =
        ∑ r ∈ Finset.range (halfLength n), F r := by
    rw [normalizedA, hlag, add_div, Finset.sum_div]
    change topResidual A s β n + _ - _ - topResidual A s β n = _
    rw [show ∀ a b c : ℝ, a + b - c - a = b - c by intros; ring, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.mp hr
    have hrL : r < n - 1 - (n - 1) / 2 := hr'
    rw [show n - 1 - r = n-(r+1) by omega, mul_div_assoc, normalized_H_split hA hs hr' hn14,
      firstWeight, secondWeight, if_pos hr', if_pos hr']
    dsimp only [F]
    rw [Vle_pow_split hA (by dsimp [M]; omega : 2 ≤ M)]
    unfold binomialV
    ring
  rw [hex]
  have hpieces (r : ℕ) (hr : r < halfLength n) :
      0 ≤ F r ∧ ∀ B ≥ 0, (∀ j, 4 ≤ j → j < n → normalizedA A s β j ≤ B) →
        F r ≤ B * K / (n : ℝ) ^ 2 * (2 / 3 : ℝ) ^ r := by
    have hrL : r < n - 1 - (n - 1) / 2 := hr
    let m := n - (r+1)
    let p := powerRatio β n (r+1)
    let q := powerRatio β n (r+2)
    have hm : 7 ≤ m := by dsimp [m]; omega
    have hm2 : n ≤ 2*m := by dsimp [m]; omega
    have hmp : 0 < ((m+1 : ℕ) : ℝ) * scaleA s β m := by
      have := scaleA_pos hs β (show 0 < m by omega)
      positivity
    have hp : 0 ≤ p := powerRatio_nonneg β n _
    have hq : 0 ≤ q := powerRatio_nonneg β n _
    have hp1 : p ≤ 1 := powerRatio_le_one hβ hn0 _
    have hq1 : q ≤ 1 := powerRatio_le_one hβ hn0 _
    have hsm0 : 0 ≤ s / (m : ℝ) := (hsm r hr).1
    have hsm1 : s / (m : ℝ) ≤ 1 := (hsm r hr).2
    have hx : 0 ≤ normalizedA A s β m := normalizedA_nonneg hA hs β (by omega)
    have hy : 0 ≤ normalizedA A s β (n-(r+2)) := normalizedA_nonneg hA hs β (by omega)
    have hz : 0 ≤ middleH A m := middleH_nonneg hA m
    have hv0 := Vle_coeff_nonneg hA M n r
    have he0 := add_nonneg (E1_nonneg hA n M r) (E2_nonneg hA n M r)
    have hF : F r = (((Vle A M ^ (n+1)).coeff r : ℝ) * facScale s n r) *
        (p * (middleH A m / (((m+1 : ℕ) : ℝ) * scaleA s β m))) +
        ((E1 A n M r + E2 A n M r) * facScale s n r) *
          (p * normalizedA A s β m + (s / (m : ℝ)) * q * normalizedA A s β (n-(r+2))) := rfl
    rw [hF]
    refine ⟨by have := hnonneg r; positivity, ?_⟩
    intro B hB hb
    have hx' : p * normalizedA A s β m ≤ B :=
      (mul_le_of_le_one_left hx hp1).trans (hb m (by omega) (by dsimp [m]; omega))
    have hy' : (s / (m : ℝ)) * q * normalizedA A s β (n-(r+2)) ≤ B := by
      calc _ ≤ 1 * 1 * normalizedA A s β (n-(r+2)) := by gcongr
           _ ≤ B := by simpa using hb (n-(r+2)) (by omega) (by omega)
    have hz' : middleH A m / (((m+1 : ℕ) : ℝ) * scaleA s β m) ≤ B * (K₀ / (m : ℝ) ^ 2) := by
      rw [div_le_iff₀ hmp]
      exact (hmid B n m hB hb hm (by dsimp [m]; omega)).trans_eq (by ring)
    have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hmidR : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm2
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hsq : (n : ℝ)^2 ≤ 4 * (m : ℝ)^2 := by
      nlinarith only [pow_le_pow_left₀ hnR.le hmidR 2]
    have hz'' : p * (middleH A m / (((m+1 : ℕ) : ℝ) * scaleA s β m)) ≤
        4 * B * K₀ / (n : ℝ)^2 := by
      refine (mul_le_of_le_one_left (div_nonneg hz hmp.le) hp1).trans (hz'.trans ?_)
      rw [← mul_div_assoc]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ ≤ (B*K₀) * (4 * (m : ℝ)^2) := by gcongr
           _ = _ := by ring
    obtain ⟨hVg, hEg⟩ := hv r (by omega)
    calc _ ≤ (U * (2 / 3 : ℝ)^r) * (4*B*K₀/(n : ℝ)^2) +
                (V/(n : ℝ)^2 * (2 / 3 : ℝ)^r) * (B+B) := by
            have := hnonneg r
            gcongr
          _ = _ := by dsimp [K]; ring
  refine ⟨Finset.sum_nonneg fun r hr => (hpieces r (Finset.mem_range.mp hr)).1, ?_⟩
  intro B hB hb
  have hsum : ∑ r ∈ Finset.range (halfLength n), (2 / 3 : ℝ)^r ≤ 3 := by
    refine (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).sum_le_tsum _
      (fun _ _ => by positivity) |>.trans_eq ?_
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  calc
    _ ≤ ∑ r ∈ Finset.range (halfLength n), B * K / (n : ℝ)^2 * (2 / 3 : ℝ)^r :=
      Finset.sum_le_sum fun r hr => (hpieces r (Finset.mem_range.mp hr)).2 B hB hb
    _ ≤ B * K / (n : ℝ)^2 * 3 := by rw [← Finset.mul_sum]; gcongr
    _ = _ := by ring

/-! ## First-order expansion of the renewal weights -/

lemma rpow_one_sub_quadratic {β x : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 2) (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    |(1-x)^β - 1 + β*x| ≤ 8*x^2 := by
  let f : ℝ → ℝ := fun t => (1-t)^β - 1 + β*t
  let g : ℝ → ℝ := fun t => -β * (1-t)^(β-1) + β
  let h : ℝ → ℝ := fun t => β*(β-1)*(1-t)^(β-2)
  have hpos (t : ℝ) (ht : t ∈ Set.Icc 0 x) : 0 < 1-t := by linarith [ht.2]
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 x) : HasDerivWithinAt f (g t) (Set.Icc 0 x) t := by
    apply HasDerivAt.hasDerivWithinAt
    have H := (Real.hasDerivAt_rpow_const (p := β) (Or.inl (hpos t ht).ne')).comp t
      ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t))
    convert (H.sub_const 1).add ((hasDerivAt_id t).const_mul β) using 1
    · funext y
      simp [f, Function.comp_def]
    · dsimp [g]
      ring
  have hd' (t : ℝ) (ht : t ∈ Set.Icc 0 x) : HasDerivWithinAt g (h t) (Set.Icc 0 x) t := by
    apply HasDerivAt.hasDerivWithinAt
    have H := (Real.hasDerivAt_rpow_const (p := β-1) (Or.inl (hpos t ht).ne')).comp t
      ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t))
    convert (H.const_mul (-β)).add_const β using 1 <;> simp [g, h, Function.comp_def, show β-1-1=β-2 by ring] <;> ring
  have hb (t : ℝ) (ht : t ∈ Set.Icc 0 x) : ‖h t‖ ≤ 8 := by
    have hp : (1-t)^(β-2) ≤ 4 := by
      refine (Real.rpow_le_rpow_of_exponent_ge (hpos t ht) (by linarith [ht.1]) (by linarith : -2 ≤ β-2)).trans ?_
      have hh := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1/2) (show (1:ℝ)/2 ≤ 1-t by linarith [ht.2])
        (by norm_num : (0:ℝ) ≤ 2)
      rw [Real.rpow_neg (hpos t ht).le, Real.rpow_two]
      rw [Real.rpow_two, Real.rpow_two] at hh
      rw [inv_le_comm₀ (by positivity) (by norm_num : (0:ℝ) < 4)]
      exact (by norm_num : (4:ℝ)⁻¹ = (1/2)^2) ▸ hh
    have hβ1 : |β - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, show h t = β * (β - 1) * (1 - t) ^ (β - 2) by rfl,
      abs_mul, abs_mul, abs_of_nonneg hβ, abs_of_nonneg (Real.rpow_nonneg (hpos t ht).le _)]
    have hpow0 := Real.rpow_nonneg (hpos t ht).le (β-2)
    calc _ ≤ (2:ℝ) * 1 * 4 := by gcongr
         _ = _ := by norm_num
  have hzero : (0:ℝ) ∈ Set.Icc 0 x := ⟨le_rfl, hx⟩
  have hb' (t : ℝ) (ht : t ∈ Set.Icc 0 x) : ‖g t‖ ≤ 8*x := by
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd' hb (convex_Icc 0 x) hzero ht
    have hg : g 0 = 0 := by simp [g]
    rw [hg, sub_zero, sub_zero, Real.norm_of_nonneg ht.1] at H
    exact H.trans (mul_le_mul_of_nonneg_left ht.2 (by norm_num))
  have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb' (convex_Icc 0 x) hzero
    (show x ∈ Set.Icc 0 x from ⟨hx, le_rfl⟩)
  have hf : f 0 = 0 := by simp [f]
  rw [hf, sub_zero, sub_zero, Real.norm_of_nonneg hx, Real.norm_eq_abs] at H
  exact H.trans_eq (by ring)

lemma product_quadratic_bound {d P C T x y z : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1/4) (hx : 0 ≤ x) (hxd : x ≤ d)
    (hy : 0 ≤ y) (hyd : y ≤ 3*d) (hz : 0 ≤ z) (hzd : z ≤ 2*d)
    (hC : 0 ≤ C) (hCy : C ≤ y) (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (hP : |P-1-x| ≤ 12*d^2) (hC' : |C-y| ≤ 3*d^2) (hT' : |T-1+z| ≤ 8*d^2) :
    |P*(1+C)*T - (1+x+y-z)| ≤ 70*d^2 := by
  have hds := mul_nonneg hd (sub_nonneg.mpr hd')
  have hP1 : |P-1| ≤ 4*d := by
    have H := abs_add_le (P-1-x) x
    rw [abs_of_nonneg hx, show P-1-x+x = P-1 by ring] at H
    nlinarith only [H, hP, hxd, hds]
  have hT2 : |T-1| ≤ 4*d := by
    have H := abs_sub (T-1+z) z
    rw [abs_of_nonneg hz, show T-1+z-z = T-1 by ring] at H
    nlinarith only [H, hT', hzd, hds]
  have hmain : |P-1-x + (C-y) + (T-1+z)| ≤ 23*d^2 := by
    have H := (abs_add_le _ (T-1+z)).trans (add_le_add (abs_add_le (P-1-x) (C-y)) le_rfl)
    linarith only [H, hP, hC', hT']
  have hCd : C ≤ 3*d := hCy.trans hyd
  have hcross : |(P-1)*C*T + (P-1)*(T-1) + C*(T-1)| ≤ 40*d^2 := by
    have H := (abs_add_le _ (C*(T-1))).trans (add_le_add (abs_add_le ((P-1)*C*T) ((P-1)*(T-1))) le_rfl)
    refine H.trans ?_
    simp only [abs_mul, abs_of_nonneg hC, abs_of_nonneg hT]
    calc _ ≤ (4*d)*(3*d)*1 + (4*d)*(4*d) + (3*d)*(4*d) := by gcongr
         _ = _ := by ring
  rw [show P*(1+C)*T - (1+x+y-z) =
    (P-1-x + (C-y) + (T-1+z)) + ((P-1)*C*T + (P-1)*(T-1) + C*(T-1)) by ring]
  have H := (abs_add_le _ _).trans (add_le_add hmain hcross)
  nlinarith only [H, sq_nonneg d]

noncomputable def firstCorrection (β : ℝ) (r : ℕ) : ℝ :=
  (r : ℝ)^2 + 3*(r : ℝ)*((r-1 : ℕ) : ℝ) - β*((r+1 : ℕ) : ℝ)

lemma prodRatio_weight_approx {n r k : ℕ} (hn : 14 ≤ n) (hr : 4*(r+2)^2 ≤ n)
    (hk : k ≤ r+2) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 2) :
    |prodRatio n r * (1+curvature n r) * powerRatio β n k -
      (1+((r:ℝ)^2 + 3*(r:ℝ)*((r-1:ℕ):ℝ)-β*(k:ℝ))/(n:ℝ))| ≤
      70*(((r+2:ℕ):ℝ)^2/(n:ℝ))^2 := by
  let t : ℝ := (r+2 : ℕ)
  let d : ℝ := t^2/(n:ℝ)
  let x : ℝ := (r:ℝ)^2 / (n:ℝ)
  let y : ℝ := 3*(r:ℝ)*((r-1:ℕ):ℝ)/(n:ℝ)
  let z : ℝ := β*(k:ℝ)/(n:ℝ)
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht1 : 1 ≤ t := by dsimp [t]; exact_mod_cast (show 1 ≤ r+2 by omega)
  have hrt : (r:ℝ) ≤ t := by dsimp [t]; exact_mod_cast (show r ≤ r+2 by omega)
  have hkt : (k:ℝ) ≤ t := by dsimp [t]; exact_mod_cast hk
  have hts : t ≤ t^2 := by nlinarith only [mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ t-1 by linarith)]
  have hdd : d ≤ 1/4 := by
    rw [show d = t^2/(n:ℝ) by rfl, div_le_iff₀ hnR]
    have h := (show 4*t^2 ≤ (n:ℝ) by dsimp [t]; exact_mod_cast hr)
    linarith
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hxd : x ≤ d := by dsimp [x,d]; gcongr
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hyd : y ≤ 3*d := by
    have hr' : (((r-1:ℕ):ℝ)) ≤ t := by dsimp [t]; exact_mod_cast (show r-1 ≤ r+2 by omega)
    calc y = 3*((r:ℝ)*((r-1:ℕ):ℝ)/(n:ℝ)) := by dsimp [y]; ring
         _ ≤ 3*d := by
           apply mul_le_mul_of_nonneg_left _ (by norm_num)
           dsimp [d]
           rw [pow_two]
           gcongr
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hkd : (k:ℝ)/(n:ℝ) ≤ d := by dsimp [d]; gcongr; exact hkt.trans hts
  have hzd : z ≤ 2*d := by
    rw [show z = β*((k:ℝ)/(n:ℝ)) by dsimp [z]; ring]
    gcongr
  have hc0 : 0 ≤ curvature n r := by unfold curvature; positivity
  have hcy : curvature n r ≤ y := by
    dsimp [curvature,y]
    exact div_le_div_of_nonneg_left (by positivity) hnR (by linarith [Nat.cast_nonneg (α := ℝ) r])
  have hcp : |curvature n r-y| ≤ 3*d^2 := by
    have hnr : (0:ℝ) < (n:ℝ)+r := by positivity
    have he : |curvature n r-y| = y*((r:ℝ)/((n:ℝ)+r)) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hcy)]
      dsimp [curvature,y]
      field_simp [hnR.ne', hnr.ne']
      ring
    have hle : (r:ℝ)/((n:ℝ)+r) ≤ d := by
      calc _ ≤ (r:ℝ)/(n:ℝ) :=
             div_le_div_of_nonneg_left (by positivity) hnR (by linarith [Nat.cast_nonneg (α := ℝ) r])
           _ ≤ d := by
             dsimp [d]
             gcongr
             exact hrt.trans hts
    rw [he]
    calc _ ≤ (3*d)*d := by gcongr
         _ = _ := by ring
  have hn4 : 4*r^2 ≤ n := (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega : r ≤ r+2) 2)).trans hr
  obtain ⟨hplo, hphi⟩ := prodRatio_approx (by omega : 4 ≤ n) hn4
  have hp : |prodRatio n r-1-x| ≤ 12*d^2 := by
    change 1 + x ≤ prodRatio n r at hplo
    rw [abs_of_nonneg (by linarith only [hplo])]
    have he : 12*(r:ℝ)^4/(n:ℝ)^2 = 12*x^2 := by dsimp [x]; ring
    rw [he] at hphi
    change prodRatio n r ≤ 1 + x + 12*x^2 at hphi
    nlinarith only [hphi, pow_le_pow_left₀ hx0 hxd 2]
  have hkr : k ≤ n := by
    have hh := Nat.le_self_pow (by decide : 2 ≠ 0) (r+2)
    omega
  have hratio : powerRatio β n k = (1-(k:ℝ)/(n:ℝ))^β := by
    rw [powerRatio, Nat.cast_sub hkr, sub_div, div_self hnR.ne']
  have htaylor := rpow_one_sub_quadratic hβ hβ' (show 0 ≤ (k:ℝ)/(n:ℝ) by positivity)
    (show (k:ℝ)/(n:ℝ) ≤ 1/2 by linarith only [hkd,hdd])
  have htaylor' : |powerRatio β n k-1+z| ≤ 8*d^2 := by
    rw [hratio, show z = β*((k:ℝ)/(n:ℝ)) by dsimp [z]; ring]
    exact htaylor.trans (by gcongr)
  convert product_quadratic_bound hd0 hdd hx0 hxd hy0 hyd hz0 hzd hc0 hcy
    (powerRatio_nonneg β n k) (powerRatio_le_one hβ (by omega) k) hp hcp htaylor' using 1
  congr 2
  dsimp [x, y, z]
  ring

lemma leadMass_geom {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 2/3) (r : ℕ) :
    0 ≤ leadMass s r ∧ leadMass s r ≤ (2/3 : ℝ)^r := by
  have hfac : (1:ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
  refine ⟨by unfold leadMass; positivity, ?_⟩
  unfold leadMass
  rw [pow_succ]
  calc _ ≤ (2/3:ℝ)^r * 1 / 1 := by
        gcongr
        · linarith
       _ = _ := by ring

lemma firstCorrection_bound {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 2) (r : ℕ) :
    |firstCorrection β r| ≤ 6 * (((r+2:ℕ):ℝ)^2) := by
  have hr0 : (0:ℝ) ≤ r := by positivity
  have hr₁ : ((r-1:ℕ):ℝ) ≤ (r:ℝ) := by exact_mod_cast Nat.sub_le r 1
  have h₁ : (r:ℝ)^2 + 3*(r:ℝ)*((r-1:ℕ):ℝ) ≤ 4*(r:ℝ)^2 := by
    nlinarith only [mul_nonneg hr0 (sub_nonneg.mpr hr₁)]
  have h₂ : β*((r+1:ℕ):ℝ) ≤ 2*((r+1:ℕ):ℝ) := by gcongr
  unfold firstCorrection
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)^2 + 3*(r:ℝ)*((r-1:ℕ):ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ β*((r+1:ℕ):ℝ))]
  push_cast at h₂ ⊢
  nlinarith only [h₁, h₂, hr0]

lemma firstWeight_quadratic {s β : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 2/3) (hβ : 0 ≤ β) (hβ' : β ≤ 2)
    {n r : ℕ} (hn : 14 ≤ n) (hr : 4*(r+2)^2 ≤ n) :
    |firstWeight s β n r - leadMass s r * (1+firstCorrection β r/(n:ℝ))| ≤
      (70 / (n:ℝ)^2) * (((r+2:ℕ):ℝ)^4) * (2/3:ℝ)^r := by
  have hr4 : 4*(r+2) ≤ n :=
    (Nat.mul_le_mul_left 4 (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans hr
  have hL : r < halfLength n := by dsimp [halfLength]; omega
  have h := prodRatio_weight_approx hn hr (show r+1 ≤ r+2 by omega) hβ hβ'
  change |prodRatio n r * (1+curvature n r) * powerRatio β n (r+1) -
    (1+firstCorrection β r/(n:ℝ))| ≤ _ at h
  simp only [firstWeight, if_pos hL]
  rw [binomialV_mul_scale (s := s) (show r ≤ n by omega)]
  rw [show ∀ (a b c d e : ℝ), a*b*c*d - a*e = a*(b*c*d-e) by intros; ring,
    abs_mul, abs_of_nonneg (leadMass_geom hs hs' r).1]
  calc _ ≤ (2/3:ℝ)^r * (70*((((r+2:ℕ):ℝ)^2)/(n:ℝ))^2) :=
        mul_le_mul (leadMass_geom hs hs' r).2 h (abs_nonneg _) (by positivity)
       _ = _ := by ring

lemma secondWeight_quadratic {s β : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 2/3) (hβ : 0 ≤ β) (hβ' : β ≤ 2)
    {n r : ℕ} (hn : 14 ≤ n) (hr : 4*(r+2)^2 ≤ n) :
    |secondWeight s β n r - leadMass s r * s/(n:ℝ)| ≤
      (50 / (n:ℝ)^2) * (((r+2:ℕ):ℝ)^2) * (2/3:ℝ)^r := by
  have hr4 : 4*(r+2) ≤ n :=
    (Nat.mul_le_mul_left 4 (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans hr
  have hL : r < halfLength n := by dsimp [halfLength]; omega
  let t : ℝ := ((r+2:ℕ):ℝ)
  let d : ℝ := t^2/(n:ℝ)
  let m : ℕ := n-(r+1)
  let F : ℝ := prodRatio n r * (1+curvature n r) * powerRatio β n (r+2)
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmR : (0:ℝ) < m := by dsimp [m]; exact_mod_cast (show 0 < n-(r+1) by omega)
  have hnm : (n:ℝ) ≤ 2*(m:ℝ) := by dsimp [m]; exact_mod_cast (show n ≤ 2*(n-(r+1)) by omega)
  have ht1 : 1 ≤ t := by dsimp [t]; exact_mod_cast (show 1 ≤ r+2 by omega)
  have hts : t ≤ t^2 := by nlinarith only [mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ t-1 by linarith)]
  have hrt : (r:ℝ) ≤ t := by dsimp [t]; exact_mod_cast (show r ≤ r+2 by omega)
  have hdd : d ≤ 1/4 := by
    change t^2/(n:ℝ) ≤ _
    rw [div_le_iff₀ hnR]
    have h : 4*t^2 ≤ (n:ℝ) := by dsimp [t]; exact_mod_cast hr
    linarith
  have hd0 : 0 ≤ d := by dsimp [d]; positivity
  have hX : |((r:ℝ)^2 + 3*(r:ℝ)*((r-1:ℕ):ℝ) - β*t) / (n:ℝ)| ≤ 6*d := by
    have h₁ : ((r-1:ℕ):ℝ) ≤ (r:ℝ) := by exact_mod_cast Nat.sub_le r 1
    have h₂ : (r:ℝ)^2 + 3*(r:ℝ)*((r-1:ℕ):ℝ) ≤ 4*t^2 := by
      have H := mul_nonneg (Nat.cast_nonneg (α := ℝ) r) (sub_nonneg.mpr h₁)
      nlinarith only [H, pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) r) hrt 2]
    have h₃ : β*t ≤ 2*t^2 := by
      have H := mul_le_mul_of_nonneg_right hβ' (show 0 ≤ t by linarith)
      linarith only [hts,H]
    rw [abs_div, abs_of_nonneg hnR.le]
    dsimp [d]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hnR.le
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)^2 + 3*(r:ℝ)*((r-1:ℕ):ℝ)),
      abs_of_nonneg (mul_nonneg hβ (by linarith))]
    linarith only [h₂,h₃]
  have hF : |F-1| ≤ 24*d := by
    have H := prodRatio_weight_approx hn hr (le_rfl : r+2 ≤ r+2) hβ hβ'
    let x := ((r:ℝ)^2 + 3*(r:ℝ)*((r-1:ℕ):ℝ) - β*t) / (n:ℝ)
    change |F-(1+x)| ≤ 70*d^2 at H
    have H' := (abs_add_le (F-(1+x)) x).trans (add_le_add H hX)
    rw [show F-(1+x)+x = F-1 by ring] at H'
    nlinarith only [H', mul_nonneg hd0 (sub_nonneg.mpr hdd)]
  have hmS : s/(m:ℝ) ≤ 2/(n:ℝ) := by
    rw [div_le_div_iff₀ hmR hnR]
    exact (mul_le_of_le_one_left hnR.le (by linarith)).trans hnm
  have hD : |s/(m:ℝ)-s/(n:ℝ)| ≤ 2*t^2/(n:ℝ)^2 := by
    have hmn : (m:ℝ) ≤ n := by dsimp [m]; exact_mod_cast (Nat.sub_le n (r+1))
    have hnn : s/(n:ℝ) ≤ s/(m:ℝ) := div_le_div_of_nonneg_left hs hmR hmn
    have hrT : ((r+1:ℕ):ℝ) ≤ t := by dsimp [t]; exact_mod_cast (show r+1 ≤ r+2 by omega)
    have he : (n:ℝ) - m = ((r+1:ℕ):ℝ) := by
      dsimp [m]; rw [Nat.cast_sub (show r+1 ≤ n by omega)]; ring
    have hsub : s/(m:ℝ)-s/(n:ℝ) = s * ((r+1:ℕ):ℝ) / ((m:ℝ)*(n:ℝ)) := by
      field_simp [hmR.ne', hnR.ne']; linear_combination s * he
    rw [abs_of_nonneg (sub_nonneg.mpr hnn), hsub, div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod : s * ((r+1:ℕ):ℝ) ≤ t^2 :=
      (mul_le_of_le_one_left (by positivity) (by linarith : s ≤ 1)).trans (hrT.trans hts)
    calc _ ≤ t^2*(n:ℝ)^2 := by gcongr
         _ ≤ t^2*((2*(m:ℝ))*(n:ℝ)) := by nlinarith only [mul_nonneg (sq_nonneg t) (mul_nonneg (sub_nonneg.mpr hnm) hnR.le)]
         _ = _ := by ring
  have hmain : |F*(s/(m:ℝ))-s/(n:ℝ)| ≤ 50*t^2/(n:ℝ)^2 := by
    rw [show F*(s/(m:ℝ))-s/(n:ℝ) = (F-1)*(s/(m:ℝ))+(s/(m:ℝ)-s/(n:ℝ)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (show 0 ≤ s/(m:ℝ) by positivity)]
    calc _ ≤ 24*d * (2/(n:ℝ)) + 2*t^2/(n:ℝ)^2 := by gcongr
         _ = _ := by dsimp [d]; ring
  simp only [secondWeight, if_pos hL]
  rw [binomialV_mul_scale (s := s) (show r ≤ n by omega)]
  change |leadMass s r * prodRatio n r * (1+curvature n r) * (s/(m:ℝ)) * powerRatio β n (r+2) - _| ≤ _
  rw [show leadMass s r * prodRatio n r * (1+curvature n r) * (s/(m:ℝ)) * powerRatio β n (r+2) -
    leadMass s r * s/(n:ℝ) = leadMass s r * (F*(s/(m:ℝ))-s/(n:ℝ)) by dsimp [F]; ring,
    abs_mul, abs_of_nonneg (leadMass_geom hs hs' r).1]
  calc _ ≤ (2/3:ℝ)^r * (50*t^2/(n:ℝ)^2) :=
        mul_le_mul (leadMass_geom hs hs' r).2 hmain (abs_nonneg _) (by positivity)
       _ = _ := by ring

lemma weight_pair_approx {s β U : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 2/3) (hβ : 0 ≤ β) (hβ' : β ≤ 2)
    (hU : 0 < U) {n : ℕ} (hn : 14 ≤ n)
    (hweights : ∀ r < halfLength n, 0 ≤ firstWeight s β n r ∧ 0 ≤ secondWeight s β n r ∧
      firstWeight s β n r ≤ U*(2/3:ℝ)^r ∧ secondWeight s β n r ≤ U*(2/3:ℝ)^r) (r : ℕ) :
    let K := 100 + 16*(U+8)
    let bound := K/(n:ℝ)^2 * (((r+2:ℕ):ℝ)^6) * (2/3:ℝ)^r
    |firstWeight s β n r - leadMass s r * (1+firstCorrection β r/(n:ℝ))| ≤ bound ∧
    |secondWeight s β n r - leadMass s r * s/(n:ℝ)| ≤ bound := by
  intro K bound
  let t : ℝ := ((r+2:ℕ):ℝ)
  have ht1 : 1 ≤ t := by dsimp [t]; exact_mod_cast (show 1 ≤ r+2 by omega)
  have ht0 : 0 ≤ t := by linarith
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hk70 : 70 ≤ K := by dsimp [K]; linarith
  by_cases h : 4*(r+2)^2 ≤ n
  · have H₁ := firstWeight_quadratic hs hs' hβ hβ' hn h
    have H₂ := secondWeight_quadratic hs hs' hβ hβ' hn h
    constructor
    · refine H₁.trans ?_
      change 70/(n:ℝ)^2 * t^4 * (2/3:ℝ)^r ≤ K/(n:ℝ)^2 * t^6 * (2/3:ℝ)^r
      gcongr
      decide
    · refine H₂.trans ?_
      change 50/(n:ℝ)^2 * t^2 * (2/3:ℝ)^r ≤ K/(n:ℝ)^2 * t^6 * (2/3:ℝ)^r
      have h50 : (50:ℝ) ≤ K := by linarith
      gcongr
      decide
  · have H : (n:ℝ) ≤ 4*t^2 := by dsimp [t]; exact_mod_cast (le_of_lt (not_le.mp h))
    have H' : (n:ℝ)^2 ≤ 16*t^4 := by
      have := pow_le_pow_left₀ hn0.le H 2
      nlinarith only [this]
    have hL : 1 ≤ 16*t^4/(n:ℝ)^2 := (le_div_iff₀ (by positivity)).mpr (by simpa using H')
    have hw : 0 ≤ firstWeight s β n r ∧ 0 ≤ secondWeight s β n r ∧
        firstWeight s β n r ≤ U*(2/3:ℝ)^r ∧ secondWeight s β n r ≤ U*(2/3:ℝ)^r := by
      by_cases hr : r < halfLength n
      · exact hweights r hr
      · simp only [firstWeight, secondWeight, if_neg hr, le_refl, true_and]
        exact ⟨by positivity, by positivity⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hw
    obtain ⟨hp0, hp⟩ := leadMass_geom hs hs' r
    have ht2 : 1 ≤ t^2 := one_le_pow₀ ht1
    have hAbs : |1+firstCorrection β r/(n:ℝ)| ≤ 7*t^2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_one, abs_div, abs_of_nonneg hn0.le]
      have H := div_le_div_of_nonneg_right (firstCorrection_bound hβ hβ' r) hn0.le
      have H' : 6*t^2/(n:ℝ) ≤ 6*t^2 := div_le_self (by positivity) hn1
      linarith only [H,H',ht2]
    have hb : (U+8)*t^2*(2/3:ℝ)^r ≤ bound := by
      calc _ ≤ ((U+8)*t^2*(2/3:ℝ)^r) * (16*t^4/(n:ℝ)^2) := by
              exact le_mul_of_one_le_right (by positivity) hL
           _ = (16*(U+8))/(n:ℝ)^2 * t^6 * (2/3:ℝ)^r := by ring
           _ ≤ bound := by
              change _ ≤ K/(n:ℝ)^2*t^6*(2/3:ℝ)^r
              gcongr
              dsimp [K]
              linarith
    constructor
    · refine ((abs_sub _ _).trans ?_).trans hb
      rw [abs_of_nonneg h₁, abs_mul, abs_of_nonneg hp0]
      calc _ ≤ U*(2/3:ℝ)^r + (2/3:ℝ)^r*(7*t^2) := by gcongr
           _ ≤ U*(2/3:ℝ)^r*t^2 + (2/3:ℝ)^r*(8*t^2) :=
              add_le_add (le_mul_of_one_le_right (by positivity) ht2)
                (mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg t]) (by positivity))
           _ = _ := by ring
    · refine ((abs_sub _ _).trans ?_).trans hb
      rw [abs_of_nonneg h₂, abs_of_nonneg (by positivity : 0 ≤ leadMass s r*s/(n:ℝ))]
      have hS : s/(n:ℝ) ≤ 1 := (div_le_one hn0).mpr (by linarith)
      rw [mul_div_assoc]
      calc _ ≤ U*(2/3:ℝ)^r + (2/3:ℝ)^r*1 := by gcongr
           _ ≤ U*(2/3:ℝ)^r*t^2 + (2/3:ℝ)^r*(8*t^2) :=
              add_le_add (le_mul_of_one_le_right (by positivity) ht2)
                (mul_le_mul_of_nonneg_left (by linarith only [ht2]) (by positivity))
           _ = _ := by ring

noncomputable def generalCorrection (s β : ℝ) (k : ℕ) : ℝ :=
  (if 1 ≤ k then leadMass s (k-1)*firstCorrection β (k-1) else 0) +
    if 2 ≤ k then s*leadMass s (k-2) else 0

lemma pKer_eq_leadMass (s : ℝ) (k : ℕ) :
    pKer s k = if 1 ≤ k then leadMass s (k-1) else 0 := by
  cases k <;> simp [pKer, leadMass]

lemma generalCorrection_eq (s : ℝ) (k : ℕ) : generalCorrection s (alphaW s) k = cKer s k := by
  rcases k with _ | _ | _ | r
  · simp [generalCorrection, cKer]
  · simp [generalCorrection, cKer, firstCorrection, leadMass]
  · norm_num [generalCorrection, cKer, firstCorrection, leadMass] <;> ring
  · change generalCorrection s (alphaW s) (r+3) = cKer s (r+3)
    have he1 : r+3-1=r+2 := by omega
    have he2 : r+3-2=r+1 := by omega
    have he3 : r+3-3=r := by omega
    simp only [generalCorrection, cKer, if_pos (show 1 ≤ r+3 by omega), if_pos (show 2 ≤ r+3 by omega),
      if_pos (show 3 ≤ r+3 by omega), if_neg (show r+3 ≠ 0 by omega), he1, he2, he3,
      firstCorrection, leadMass]
    rw [show r+2-1=r+1 by omega, show r+2+1=r+3 by omega, pow_succ s (r+2),
      show r+1+1=r+2 by omega]
    rw [show ((r+2).factorial : ℝ) = ((r+2:ℕ):ℝ)*((r+1:ℕ):ℝ)*(r.factorial:ℝ) by
      simp only [show r+2=r+1+1 by omega, Nat.factorial_succ, Nat.cast_mul]; ring]
    field_simp [show ((r+2:ℕ):ℝ) ≠ 0 by positivity, show ((r+1:ℕ):ℝ) ≠ 0 by positivity]
    ring

lemma geom_shift_le {r k : ℕ} (h₁ : r ≤ k) (h₂ : k ≤ r+2) (p : ℕ) :
    (((r+2:ℕ):ℝ)^p) * (2/3:ℝ)^r ≤ (9/4:ℝ) * (((k+2:ℕ):ℝ)^p) * (2/3:ℝ)^k := by
  have h₃ : (((r+2:ℕ):ℝ)^p) ≤ (((k+2:ℕ):ℝ)^p) := by
    gcongr
  have h₄ : (2/3:ℝ)^r ≤ (9/4)*(2/3:ℝ)^k := by
    calc (2/3:ℝ)^r = (9/4)*(2/3:ℝ)^(r+2) := by rw [pow_add]; norm_num; ring
         _ ≤ _ := by
           exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h₂) (by norm_num)
  calc _ ≤ (((k+2:ℕ):ℝ)^p) * ((9/4)*(2/3:ℝ)^k) := mul_le_mul h₃ h₄ (by positivity) (by positivity)
       _ = _ := by ring

lemma generalCorrection_bound {s β : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 2/3) (hβ : 0 ≤ β) (hβ' : β ≤ 2) (k : ℕ) :
    |generalCorrection s β k| ≤ 20 * (((k+2:ℕ):ℝ)^2) * (2/3:ℝ)^k := by
  have hG : ∀ r ≤ k, k ≤ r+2 →
      |leadMass s r * firstCorrection β r| ≤ 14 * (((k+2:ℕ):ℝ)^2) * (2/3:ℝ)^k := by
    intro r hr hr'
    obtain ⟨hg₀,hg⟩ := leadMass_geom hs hs' r
    rw [abs_mul, abs_of_nonneg hg₀]
    calc _ ≤ (2/3:ℝ)^r * (6*(((r+2:ℕ):ℝ)^2)) :=
           mul_le_mul hg (firstCorrection_bound hβ hβ' r) (abs_nonneg _) (by positivity)
         _ = 6 * ((((r+2:ℕ):ℝ)^2) * (2/3:ℝ)^r) := by ring
         _ ≤ 6 * ((9/4) * (((k+2:ℕ):ℝ)^2) * (2/3:ℝ)^k) := by
           exact mul_le_mul_of_nonneg_left (geom_shift_le hr hr' 2) (by norm_num)
         _ ≤ _ := by nlinarith only [show 0 ≤ (((k+2:ℕ):ℝ)^2) * (2/3:ℝ)^k by positivity]
  have hS : ∀ r ≤ k, k ≤ r+2 →
      |s*leadMass s r| ≤ 6 * (((k+2:ℕ):ℝ)^2) * (2/3:ℝ)^k := by
    intro r hr hr'
    obtain ⟨hg₀,hg⟩ := leadMass_geom hs hs' r
    have ht : 1 ≤ (((k+2:ℕ):ℝ)^2) := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k+2 by omega))
    rw [abs_of_nonneg (mul_nonneg hs hg₀)]
    calc _ ≤ (2/3:ℝ)^r := (mul_le_of_le_one_left hg₀ (by linarith)).trans hg
         _ ≤ (9/4)*(2/3:ℝ)^k := by simpa using geom_shift_le hr hr' 0
         _ ≤ (6:ℝ)*(2/3:ℝ)^k * (((k+2:ℕ):ℝ)^2) := by
           exact (mul_le_mul_of_nonneg_right (by norm_num : (9/4:ℝ) ≤ 6) (by positivity)).trans
             (le_mul_of_one_le_right (by positivity) ht)
         _ = _ := by ring
  unfold generalCorrection
  refine (abs_add_le ..).trans ?_
  have h₁ : |if 1 ≤ k then leadMass s (k-1)*firstCorrection β (k-1) else 0| ≤
      14 * (((k+2:ℕ):ℝ)^2) * (2/3:ℝ)^k := by
    split_ifs with hk
    · exact hG _ (by omega) (by omega)
    · rw [abs_zero]; positivity
  have h₂ : |if 2 ≤ k then s*leadMass s (k-2) else 0| ≤
      6 * (((k+2:ℕ):ℝ)^2) * (2/3:ℝ)^k := by
    split_ifs with hk
    · exact hS _ (by omega) (by omega)
    · rw [abs_zero]; positivity
  exact (add_le_add h₁ h₂).trans_eq (by ring)

lemma pKer_bound {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 2/3) (k : ℕ) :
    0 ≤ pKer s k ∧ pKer s k ≤ 3*(2/3:ℝ)^k := by
  rw [pKer_eq_leadMass]
  split_ifs with hk
  · obtain ⟨h₁,h₂⟩ := leadMass_geom hs hs' (k-1)
    refine ⟨h₁,h₂.trans ?_⟩
    have h := geom_shift_le (show k-1 ≤ k by omega) (show k ≤ k-1+2 by omega) 0
    simp only [pow_zero, one_mul, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · exact ⟨le_rfl, by positivity⟩

lemma rawWeight_quadratic {s β U : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 2/3) (hβ : 0 ≤ β) (hβ' : β ≤ 2)
    (hU : 0 < U) {n : ℕ} (hn : 14 ≤ n)
    (hweights : ∀ r < halfLength n, 0 ≤ firstWeight s β n r ∧ 0 ≤ secondWeight s β n r ∧
      firstWeight s β n r ≤ U*(2/3:ℝ)^r ∧ secondWeight s β n r ≤ U*(2/3:ℝ)^r) (k : ℕ) :
    |rawWeight s β n k - (pKer s k + generalCorrection s β k/(n:ℝ))| ≤
      5*(100 + 16*(U+8))/(n:ℝ)^2 * (((k+2:ℕ):ℝ)^6) * (2/3:ℝ)^k := by
  let K := 100 + 16*(U+8)
  have hK : 0 ≤ K/(n:ℝ)^2 := by dsimp [K]; positivity
  have hshift (r : ℕ) (h₁ : r ≤ k) (h₂ : k ≤ r+2) :
      K/(n:ℝ)^2 * (((r+2:ℕ):ℝ)^6) * (2/3:ℝ)^r ≤
        (9/4)*(K/(n:ℝ)^2) * (((k+2:ℕ):ℝ)^6) * (2/3:ℝ)^k := by
    have H := mul_le_mul_of_nonneg_left (geom_shift_le h₁ h₂ 6) hK
    simpa only [← mul_assoc, mul_comm (K/(n:ℝ)^2) (9/4)] using H
  let f := if 1 ≤ k then firstWeight s β n (k-1) - leadMass s (k-1)*(1+firstCorrection β (k-1)/(n:ℝ)) else 0
  let g := if 2 ≤ k then secondWeight s β n (k-2) - leadMass s (k-2)*s/(n:ℝ) else 0
  have hf : |f| ≤ (9/4)*(K/(n:ℝ)^2) * (((k+2:ℕ):ℝ)^6) * (2/3:ℝ)^k := by
    dsimp [f]
    split_ifs with hk
    · exact (weight_pair_approx hs hs' hβ hβ' hU hn hweights (k-1)).1.trans (hshift _ (by omega) (by omega))
    · rw [abs_zero]; positivity
  have hg : |g| ≤ (9/4)*(K/(n:ℝ)^2) * (((k+2:ℕ):ℝ)^6) * (2/3:ℝ)^k := by
    dsimp [g]
    split_ifs with hk
    · exact (weight_pair_approx hs hs' hβ hβ' hU hn hweights (k-2)).2.trans (hshift _ (by omega) (by omega))
    · rw [abs_zero]; positivity
  have he : rawWeight s β n k - (pKer s k + generalCorrection s β k/(n:ℝ)) = f + g := by
    rw [rawWeight, pKer_eq_leadMass, generalCorrection]
    dsimp [f,g]
    split_ifs <;> ring
  rw [he]
  refine ((abs_add_le f g).trans (add_le_add hf hg)).trans ?_
  have h0 : 0 ≤ K/(n:ℝ)^2 * (((k+2:ℕ):ℝ)^6) * (2/3:ℝ)^k := by positivity
  calc _ = (9/2:ℝ)*(K/(n:ℝ)^2 * (((k+2:ℕ):ℝ)^6) * (2/3:ℝ)^k) := by ring
       _ ≤ 5*(K/(n:ℝ)^2 * (((k+2:ℕ):ℝ)^6) * (2/3:ℝ)^k) :=
        mul_le_mul_of_nonneg_right (by norm_num) h0
       _ = _ := by change _ = 5*K/(n:ℝ)^2 * (((k+2:ℕ):ℝ)^6) * (2/3:ℝ)^k; ring

lemma summable_shifted_geom (p : ℕ) :
    Summable (fun k : ℕ => (((k+2:ℕ):ℝ)^p) * (2/3:ℝ)^k) := by
  have h := (summable_nat_add_iff 2).mpr
    (summable_pow_mul_geom (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num) p)
  refine (h.mul_left (9/4 : ℝ)).congr fun k => ?_
  rw [pow_add]
  norm_num
  ring

lemma hasSum_pKer_general (s : ℝ) : HasSum (pKer s) (s * Real.exp s) := by
  have h := (hasSum_pow_div_factorial s).const_smul s
  rw [smul_eq_mul] at h
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, pKer, ↓reduceIte, sub_zero]
  refine h.congr_fun fun r => ?_
  simp [pow_succ', smul_eq_mul]
  ring

lemma weight_row_estimates {s β : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 2/3) (hβ : 0 ≤ β) (hβ' : β ≤ 2)
    {N : ℕ} (hN : 14 ≤ N) {U : ℝ} (hU : 0 < U)
    (hweights : ∀ n ≥ N, ∀ r < halfLength n, 0 ≤ firstWeight s β n r ∧ 0 ≤ secondWeight s β n r ∧
      firstWeight s β n r ≤ U*(2/3:ℝ)^r ∧ secondWeight s β n r ≤ U*(2/3:ℝ)^r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≥ N,
      ((∑ k ∈ Finset.Icc 1 (n-4), |rawWeight s β n k - (pKer s k + generalCorrection s β k/(n:ℝ))|) +
        (∑' k : ℕ, if n-3 ≤ k then pKer s k + |generalCorrection s β k|/(n:ℝ) else 0) ≤ C/(n:ℝ)^2) ∧
      (∑ k ∈ Finset.Icc 1 (n-4), rawWeight s β n k) ≤ s * Real.exp s + C/(n:ℝ) := by
  let K := 5*(100+16*(U+8))
  let f := fun k : ℕ => (((k+2:ℕ):ℝ)^6) * (2/3:ℝ)^k
  have hf : Summable f := summable_shifted_geom 6
  have hf0 : ∀ k, 0 ≤ f k := by intro k; dsimp [f]; positivity
  let S := ∑' k, f k
  have hS : 0 ≤ S := tsum_nonneg hf0
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨(K+100)*S + 1, by positivity, ?_⟩
  intro n hn
  have hn14 := hN.trans hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsum_fin (D : ℝ) (hD : 0 ≤ D) : ∑ k ∈ Finset.Icc 1 (n-4), D*f k ≤ D*S := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ (fun k _ => hf0 k)) hD
  have hE k : |rawWeight s β n k - (pKer s k + generalCorrection s β k/(n:ℝ))| ≤ K/(n:ℝ)^2 * f k := by
    have H := rawWeight_quadratic hs hs' hβ hβ' hU hn14 (hweights n hn) k
    exact H.trans_eq (by dsimp [K,f]; ring)
  have hEs : (∑ k ∈ Finset.Icc 1 (n-4), |rawWeight s β n k - (pKer s k + generalCorrection s β k/(n:ℝ))|) ≤
      K/(n:ℝ)^2*S :=
    (Finset.sum_le_sum (fun k _ => hE k)).trans (hsum_fin _ (by positivity))
  have hc k := generalCorrection_bound hs hs' hβ hβ' k
  have hpf k := pKer_bound hs hs' k
  have hc' (k : ℕ) : |generalCorrection s β k| ≤ 20*f k := by
    have ht : 1 ≤ (((k+2:ℕ):ℝ)) := by exact_mod_cast (show 1 ≤ k+2 by omega)
    refine (hc k).trans ?_
    dsimp [f]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : 2 ≤ (6:ℕ))) (by norm_num)) (by positivity)
  let g := fun k : ℕ => if n-3 ≤ k then pKer s k + |generalCorrection s β k|/(n:ℝ) else 0
  have hg0 : ∀ k, 0 ≤ g k := by
    intro k
    dsimp [g]
    split_ifs <;> first | exact add_nonneg (hpf k).1 (by positivity) | exact le_rfl
  have hg : ∀ k, g k ≤ 92/(n:ℝ)^2 * f k := by
    intro k
    dsimp [g]
    split_ifs with hk
    · let t : ℝ := ((k+2:ℕ):ℝ)
      have ht1 : 1 ≤ t := by dsimp [t]; exact_mod_cast (show 1 ≤ k+2 by omega)
      have hnt : (n:ℝ) ≤ 2*t := by dsimp [t]; exact_mod_cast (show n ≤ 2*(k+2) by omega)
      have hnt2 : (n:ℝ)^2 ≤ 4*t^2 := by nlinarith only [pow_le_pow_left₀ hn0.le hnt 2]
      have hdiv : 1 ≤ 4*t^2/(n:ℝ)^2 := (le_div_iff₀ (by positivity)).mpr (by simpa using hnt2)
      have ht2 : 1 ≤ t^2 := one_le_pow₀ ht1
      calc _ ≤ 3*(2/3:ℝ)^k + (20*t^2*(2/3:ℝ)^k) := by
            exact add_le_add (hpf k).2 ((div_le_self (abs_nonneg _) hn1).trans (hc k))
           _ ≤ 3*(2/3:ℝ)^k*t^2 + 20*t^2*(2/3:ℝ)^k := by
             exact add_le_add (le_mul_of_one_le_right (by positivity) ht2) le_rfl
           _ = 23*t^2*(2/3:ℝ)^k := by ring
           _ ≤ (23*t^2*(2/3:ℝ)^k)*(4*t^2/(n:ℝ)^2) := le_mul_of_one_le_right (by positivity) hdiv
           _ = 92/(n:ℝ)^2 * t^4 * (2/3:ℝ)^k := by ring
           _ ≤ _ := by
             change _ ≤ 92/(n:ℝ)^2 * (t^6 * (2/3:ℝ)^k)
             rw [← mul_assoc]
             exact mul_le_mul_of_nonneg_right
               (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 (by decide : 4 ≤ (6:ℕ))) (by positivity)) (by positivity)
    · positivity
  have hgsum : (∑' k, g k) ≤ 92/(n:ℝ)^2*S := by
    have hs' := hf.mul_left (92/(n:ℝ)^2)
    have hsG := Summable.of_nonneg_of_le hg0 hg hs'
    exact (hsG.tsum_le_tsum hg hs').trans_eq (tsum_mul_left ..)
  refine ⟨?_, ?_⟩
  · calc _ ≤ K/(n:ℝ)^2*S + 92/(n:ℝ)^2*S := add_le_add hEs hgsum
         _ = (K+92)*S/(n:ℝ)^2 := by ring
         _ ≤ ((K+100)*S + 1)/(n:ℝ)^2 := by gcongr <;> linarith
  · have hP := (hasSum_pKer_general s).summable.sum_le_tsum (Finset.Icc 1 (n-4))
      (fun k _ => (hpf k).1) |>.trans_eq (hasSum_pKer_general s).tsum_eq
    have H : ∀ k ∈ Finset.Icc 1 (n-4), rawWeight s β n k ≤
        pKer s k + 20/(n:ℝ)*f k + K/(n:ℝ)^2*f k := by
      intro k _
      have H₁ := (le_abs_self _).trans (hE k)
      have H₂ : generalCorrection s β k/(n:ℝ) ≤ 20/(n:ℝ)*f k :=
        (div_le_div_of_nonneg_right ((le_abs_self _).trans (hc' k)) hn0.le).trans_eq (by ring)
      linarith only [H₁,H₂]
    calc _ ≤ ∑ k ∈ Finset.Icc 1 (n-4), (pKer s k + 20/(n:ℝ)*f k + K/(n:ℝ)^2*f k) := Finset.sum_le_sum H
         _ ≤ s*Real.exp s + 20/(n:ℝ)*S + K/(n:ℝ)^2*S := by
           simp only [Finset.sum_add_distrib]
           exact add_le_add (add_le_add hP (hsum_fin _ (by positivity))) (hsum_fin _ (by positivity))
         _ ≤ s * Real.exp s + ((K+100)*S+1)/(n:ℝ) := by
           suffices 20/(n:ℝ)*S + K/(n:ℝ)^2*S ≤ ((K+100)*S+1)/(n:ℝ) by linarith
           have hdiv : K/(n:ℝ)^2 ≤ K/(n:ℝ) :=
             div_le_div_of_nonneg_left hK hn0 (by nlinarith only [mul_nonneg hn0.le (sub_nonneg.mpr hn1)])
           calc _ ≤ 20/(n:ℝ)*S + K/(n:ℝ)*S := add_le_add le_rfl (mul_le_mul_of_nonneg_right hdiv hS)
                _ = (K+20)*S/(n:ℝ) := by ring
                _ ≤ _ := by
                  apply div_le_div_of_nonneg_right _ hn0.le
                  nlinarith only [hS]

/-! ## From exponential bounds to the critical normalization -/

/-- For `s = 1 / R'`, the row sums approach `s * exp s < 1`. This gives a
uniform bound for the coefficients normalized by `n! * R'^n`. -/
lemma bootstrap_exp_step {A : PowerSeries ℚ} (hA : IsSol A) {C R R' : ℝ}
    (hC : 1 ≤ C) (hR : 1 ≤ R) (hR' : 5 / 2 ≤ R') (hRR' : R ≤ 3 / 2 * R')
    (hbd : ∀ n ≥ 1, aR A n ≤ C * (n.factorial : ℝ) * R ^ n) :
    ∃ C' : ℝ, 1 ≤ C' ∧ ∀ n ≥ 1, aR A n ≤ C' * (n.factorial : ℝ) * R' ^ n := by
  let s := R'⁻¹
  have hR'p : 0 < R' := by linarith
  have hs : 0 < s := inv_pos.mpr hR'p
  have hs' : s ≤ 2/5 := by
    change R'⁻¹ ≤ _
    rw [inv_le_comm₀ hR'p (by norm_num : 0 < (2:ℝ)/5)]
    norm_num
    linarith
  have hRs : R*s ≤ 3/2 := by
    change R*R'⁻¹ ≤ _
    rwa [← div_eq_mul_inv, div_le_iff₀ hR'p]
  obtain ⟨N, D, K, U, hN, hD, hK, hU, hrem⟩ :=
    normalized_remainder (β := 0) hA hC hR hs (by linarith) hRs le_rfl hbd
  obtain ⟨L, hL, hrow⟩ := weight_row_estimates hs.le (by linarith) (β := 0) le_rfl (by norm_num)
    hN hU (fun n hn => (hrem n hn).1)
  let μ := s*Real.exp s
  have hμ : μ < 1 := by
    have H := (Real.exp_le_exp.mpr (show s ≤ 1/2 by linarith)).trans_lt exp_one_div_two_lt
    have H' := mul_le_mul hs' H.le (Real.exp_pos s).le (by norm_num : (0:ℝ) ≤ 2/5)
    dsimp [μ]
    linarith only [H']
  let ε := (1-μ)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have heq : μ + 2*ε = 1 := by dsimp [ε]; ring
  obtain ⟨N', hN'⟩ := exists_nat_gt ((L+K)/ε)
  let M := max N N'
  let b := normalizedA A s 0
  let T := ∑ j ∈ Finset.Icc 1 M, b j
  have hT : 0 ≤ T := Finset.sum_nonneg fun j hj =>
    normalizedA_nonneg hA hs 0 (Finset.mem_Icc.mp hj).1
  let B := 1 + D/ε + T
  have hB : 1 ≤ B := by
    have hd := (div_pos hD hε).le
    dsimp [B]; linarith
  have hBD : D ≤ B*ε := by
    rw [← div_le_iff₀ hε]
    dsimp [B]; linarith
  have hbound : ∀ n ≥ 1, b n ≤ B := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn1
      by_cases hnM : n ≤ M
      · have ht : b n ≤ T := Finset.single_le_sum (f := b)
          (fun j hj => normalizedA_nonneg hA hs 0 (Finset.mem_Icc.mp hj).1)
          (Finset.mem_Icc.mpr ⟨hn1, hnM⟩)
        have hd := (div_pos hD hε).le
        dsimp [B]
        linarith
      · have hnN : N ≤ n := (le_max_left ..).trans (not_le.mp hnM).le
        have hnN' : N' ≤ n := (le_max_right ..).trans (not_le.mp hnM).le
        have hnR : (0:ℝ) < n := by exact_mod_cast hn1
        have hnR1 : (1:ℝ) ≤ n := by exact_mod_cast hn1
        have hNn : (N':ℝ) ≤ n := by exact_mod_cast hnN'
        have hgap : L/(n:ℝ) + K/(n:ℝ)^2 ≤ ε := by
          have hsquare : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith only [mul_nonneg hnR.le (sub_nonneg.mpr hnR1)]
          have hK' := div_le_div_of_nonneg_left hK.le hnR hsquare
          have hLK : (L+K)/(n:ℝ) ≤ ε := by
            apply (div_le_iff₀ hnR).mpr
            have H := (div_lt_iff₀ hε).mp (hN'.trans_le hNn)
            simpa only [mul_comm] using H.le
          rw [add_div] at hLK
          linarith only [hK',hLK]
        obtain ⟨_, htop, _, hlast⟩ := hrem n hnN
        have hprevious (j : ℕ) (hj : 4 ≤ j) (hjn : j < n) : b j ≤ B := ih j hjn (by omega)
        have hErr := hlast B (by linarith) hprevious
        change b n - (∑ k ∈ Finset.Icc 1 (n-4), rawWeight s 0 n k * b (n-k)) -
          topResidual A s 0 n ≤ B*K/(n:ℝ)^2 at hErr
        have hsum : (∑ k ∈ Finset.Icc 1 (n-4), rawWeight s 0 n k * b (n-k)) ≤ B*(μ+L/(n:ℝ)) := by
          calc _ ≤ ∑ k ∈ Finset.Icc 1 (n-4), rawWeight s 0 n k * B := by
                  refine Finset.sum_le_sum fun k hk => ?_
                  obtain ⟨hk₁,hk₂⟩ := Finset.mem_Icc.mp hk
                  exact mul_le_mul_of_nonneg_left (hprevious _ (by omega) (by omega)) (rawWeight_nonneg hs.le _ _ _)
               _ ≤ B*(μ+L/(n:ℝ)) := by
                  rw [← Finset.sum_mul, mul_comm _ B]
                  exact mul_le_mul_of_nonneg_left (hrow n hnN).2 (by linarith)
        have htopD : topResidual A s 0 n ≤ D := htop.trans
          (mul_le_of_le_one_right hD.le (pow_le_one₀ (by positivity) (by linarith [exp_one_lt])))
        have hgap' := mul_le_mul_of_nonneg_left hgap (show 0 ≤ B by linarith)
        have hB' : B*(μ+2*ε) = B := by rw [heq, mul_one]
        calc b n ≤ B*(μ+L/(n:ℝ)) + D + B*K/(n:ℝ)^2 := by
               linarith only [hErr,hsum,htopD]
             _ = B*μ + B*(L/(n:ℝ)+K/(n:ℝ)^2) + D := by ring
             _ ≤ B*μ + B*ε + B*ε := add_le_add (add_le_add le_rfl hgap') hBD
             _ = B*(μ+2*ε) := by ring
             _ = B := hB'
  refine ⟨B,hB,fun n hn => ?_⟩
  have H := (div_le_iff₀ (scaleA_pos hs 0 hn)).mp (hbound n hn)
  unfold scaleA at H
  simpa only [Real.rpow_zero, mul_one, s, inv_pow, div_inv_eq_mul, mul_assoc] using H

lemma aR_le_fac_five_halves {A : PowerSeries ℚ} (hA : IsSol A) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ n ≥ 1, aR A n ≤ C0 * (n.factorial : ℝ) * (5 / 2 : ℝ) ^ n := by
  have h20 : ∀ n ≥ 1, aR A n ≤ 1 * (n.factorial : ℝ) * (20 : ℝ) ^ n := by
    intro n hn; simpa using aR_le_fac_twenty hA n hn
  obtain ⟨C1, hC1, h14⟩ := bootstrap_exp_step hA le_rfl (by norm_num) (by norm_num : (5 / 2 : ℝ) ≤ 14) (by norm_num) h20
  obtain ⟨C2, hC2, h10⟩ := bootstrap_exp_step hA hC1 (by norm_num) (by norm_num : (5 / 2 : ℝ) ≤ 10) (by norm_num) h14
  obtain ⟨C3, hC3, h7⟩ := bootstrap_exp_step hA hC2 (by norm_num) (by norm_num : (5 / 2 : ℝ) ≤ 7) (by norm_num) h10
  obtain ⟨C4, hC4, h5⟩ := bootstrap_exp_step hA hC3 (by norm_num) (by norm_num : (5 / 2 : ℝ) ≤ 5) (by norm_num) h7
  obtain ⟨C5, hC5, h72⟩ := bootstrap_exp_step hA hC4 (by norm_num) (by norm_num : (5 / 2 : ℝ) ≤ 7 / 2) (by norm_num) h5
  exact bootstrap_exp_step hA hC5 (by norm_num) le_rfl (by norm_num) h72

lemma normalizedA_eq_uSeq (A : PowerSeries ℚ) (w : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    normalizedA A w (alphaW w) j = uSeq A w j := by
  rw [normalizedA, scaleA, div_div_eq_mul_div, uSeq, if_neg (by omega : j ≠ 0)]

/-- Place the nonnegative convolution remainder at an index maximizing the earlier
normalized coefficients. The added weight has size `O(n⁻²)` and the remaining additive
term is geometrically small. -/
lemma exists_renewal_kernel {A : PowerSeries ℚ} (hA : IsSol A) {w : ℝ} (hw : w * Real.exp w = 1) :
    ∃ (W : ℕ → ℕ → ℝ) (N0 : ℕ) (CW CΔ : ℝ),
      5 ≤ N0 ∧ 0 < CW ∧ 0 < CΔ ∧
      (∀ n ≥ N0, ∀ k ∈ Finset.Icc 1 (n - 4), 0 ≤ W n k) ∧
      (∀ n ≥ N0, 0 ≤ uSeq A w n - ∑ k ∈ Finset.Icc 1 (n - 4), W n k * uSeq A w (n - k)) ∧
      (∀ n ≥ N0, uSeq A w n - ∑ k ∈ Finset.Icc 1 (n - 4), W n k * uSeq A w (n - k) ≤
        CΔ * (n : ℝ) ^ (-(alphaW w - 1 / 2))) ∧
      (∀ n ≥ N0,
        (∑ k ∈ Finset.Icc 1 (n - 4), |W n k - (pKer w k + cKer w k / (n : ℝ))|) +
        (∑' k : ℕ, if n - 3 ≤ k then pKer w k + |cKer w k| / (n : ℝ) else 0) ≤
          CW / (n : ℝ) ^ 2) := by
  classical
  obtain ⟨hw0, hw1⟩ := w_pos_lt_one hw
  obtain ⟨_, hwb⟩ := w_bounds hw
  obtain ⟨hα₁,hα₂⟩ := alphaW_bounds hw
  have hβ : 0 ≤ alphaW w := by linarith
  have hβ' : alphaW w ≤ 2 := by linarith
  have h2w : w ≤ 2/3 := by linarith
  obtain ⟨C,hC,hbd⟩ := aR_le_fac_five_halves hA
  obtain ⟨N,D,K,U,hN,hD,hK,hU,hrem⟩ := normalized_remainder hA hC (by norm_num : (1:ℝ) ≤ 5/2)
    hw0 hw1.le (by linarith : (5/2:ℝ)*w ≤ 3/2) hβ hbd
  obtain ⟨L,hL,hrows⟩ := weight_row_estimates hw0.le h2w hβ hβ' hN hU (fun n hn => (hrem n hn).1)
  let u := uSeq A w
  let v := rawWeight w (alphaW w)
  let top := topResidual A w (alphaW w)
  let e := fun n => u n - (∑ k ∈ Finset.Icc 1 (n-4), v n k * u (n-k)) - top n
  have hpeak_ex (n : ℕ) (hn : 14 ≤ n) : ∃ j ∈ Finset.Icc 4 (n-1), ∀ i ∈ Finset.Icc 4 (n-1), u i ≤ u j :=
    Finset.exists_max_image (Finset.Icc 4 (n-1)) u ⟨4,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  let peak := fun n => if h : 14 ≤ n then Classical.choose (hpeak_ex n h) else 4
  have hpeak (n : ℕ) (hn : 14 ≤ n) : peak n ∈ Finset.Icc 4 (n-1) ∧
      ∀ i ∈ Finset.Icc 4 (n-1), u i ≤ u (peak n) := by
    dsimp only [peak]
    rw [dif_pos hn]
    exact Classical.choose_spec (hpeak_ex n hn)
  let addWeight := fun n k => if k = n-peak n then e n/u (peak n) else 0
  let W := fun n k => v n k + addWeight n k
  have hexp : Real.exp 1 / 3 < 1 := by linarith [exp_one_lt]
  obtain ⟨Q,q,hQ,_,_,hq⟩ := pow_mul_geom_le (show 0 ≤ Real.exp 1/3 by positivity) hexp 2
  refine ⟨W,N,L+K,D*Q,by omega,by positivity,by positivity,?_,?_,?_,?_⟩
  all_goals
    intro n hn
    have hn14 := hN.trans hn
    have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hb := Finset.mem_Icc.mp (hpeak n hn14).1
    have hu : 0 < u (peak n) := uSeq_pos hA hw (show 1 ≤ peak n by omega)
    have hlag : n-peak n ∈ Finset.Icc 1 (n-4) := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    obtain ⟨_,htop,he0,he⟩ := hrem n hn
    have hconv : normalizedA A w (alphaW w) n -
        (∑ k ∈ Finset.Icc 1 (n-4), v n k * normalizedA A w (alphaW w) (n-k)) - top n = e n := by
      dsimp only [e]
      rw [normalizedA_eq_uSeq A w (show 1 ≤ n by omega)]
      congr 2
      refine Finset.sum_congr rfl fun k hk => ?_
      have hh := (Finset.mem_Icc.mp hk).2
      rw [normalizedA_eq_uSeq A w (show 1 ≤ n-k by omega)]
    change 0 ≤ _ - (∑ k ∈ _, v n k * _) - top n at he0
    change ∀ B ≥ 0, _ → _ - (∑ k ∈ _, v n k * _) - top n ≤ _ at he
    rw [hconv] at he0 he
    have he' : e n ≤ u (peak n)*K/(n:ℝ)^2 := by
      refine he _ hu.le fun j hj₁ hj₂ => ?_
      rw [normalizedA_eq_uSeq A w (show 1 ≤ j by omega)]
      exact (hpeak n hn14).2 j (Finset.mem_Icc.mpr ⟨hj₁,by omega⟩)
    have hnn (k : ℕ) : 0 ≤ addWeight n k := by
      dsimp only [addWeight]
      split_ifs <;> positivity
    have hadd : e n/u (peak n) ≤ K/(n:ℝ)^2 := by
      exact (div_le_iff₀ hu).mpr (he'.trans_eq (by ring))
  · intro k _
    exact add_nonneg (rawWeight_nonneg hw0.le _ _ _) (hnn k)
  · have hresult : u n - (∑ k ∈ Finset.Icc 1 (n-4), W n k * u (n-k)) = top n := by
      have hd : (∑ k ∈ Finset.Icc 1 (n-4), addWeight n k * u (n-k)) = e n := by
        rw [Finset.sum_eq_single (n-peak n)]
        · simp only [addWeight, if_pos rfl, show n-(n-peak n)=peak n by omega]
          exact div_mul_cancel₀ _ hu.ne'
        · intro k hk hk'; simp [addWeight,hk']
        · exact fun H => (H hlag).elim
      simp only [W, add_mul, Finset.sum_add_distrib, hd]
      dsimp only [e]
      ring
    change 0 ≤ u n - ∑ k ∈ Finset.Icc 1 (n-4), W n k * u (n-k)
    rw [hresult]
    exact topResidual_nonneg hA hw0 (by omega)
  · have hresult : u n - (∑ k ∈ Finset.Icc 1 (n-4), W n k * u (n-k)) = top n := by
      have hd : (∑ k ∈ Finset.Icc 1 (n-4), addWeight n k * u (n-k)) = e n := by
        rw [Finset.sum_eq_single (n-peak n)]
        · simp only [addWeight, if_pos rfl, show n-(n-peak n)=peak n by omega]
          exact div_mul_cancel₀ _ hu.ne'
        · intro k hk hk'; simp [addWeight,hk']
        · exact fun H => (H hlag).elim
      simp only [W, add_mul, Finset.sum_add_distrib, hd]
      dsimp only [e]
      ring
    change u n - (∑ k ∈ Finset.Icc 1 (n-4), W n k * u (n-k)) ≤ _
    rw [hresult]
    have hsq : top n ≤ D*Q/(n:ℝ)^2 := by
      rw [le_div_iff₀ (by positivity)]
      have H := (hq n).trans (mul_le_of_le_one_right hQ.le (pow_le_one₀ (by assumption) (by linarith)))
      calc _ ≤ (D*(Real.exp 1/3)^n)*(n:ℝ)^2 := mul_le_mul_of_nonneg_right htop (by positivity)
           _ = D*((n:ℝ)^2*(Real.exp 1/3)^n) := by ring
           _ ≤ D*Q := mul_le_mul_of_nonneg_left H hD.le
    refine hsq.trans ?_
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.rpow_two, ← Real.rpow_neg hnp.le]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by linarith)
  · have hd : ∑ k ∈ Finset.Icc 1 (n-4), addWeight n k = e n/u (peak n) := by
      rw [Finset.sum_eq_single (n-peak n)]
      · simp [addWeight]
      · intro k hk hk'; simp [addWeight,hk']
      · exact fun H => (H hlag).elim
    have herr := (hrows n hn).1
    simp_rw [generalCorrection_eq] at herr
    have hsum : (∑ k ∈ Finset.Icc 1 (n-4), |W n k - (pKer w k + cKer w k/(n:ℝ))|) ≤
        (∑ k ∈ Finset.Icc 1 (n-4), |v n k - (pKer w k + cKer w k/(n:ℝ))|) + e n/u (peak n) := by
      rw [← hd, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      change |v n k + addWeight n k - _| ≤ _
      rw [add_sub_right_comm]
      exact (abs_add_le ..).trans_eq (by rw [abs_of_nonneg (hnn k)])
    have h := add_le_add hsum (le_refl (∑' k : ℕ, if n-3 ≤ k then pKer w k + |cKer w k|/(n:ℝ) else 0))
    linarith only [h,herr,hadd,show (L+K)/(n:ℝ)^2 = L/(n:ℝ)^2+K/(n:ℝ)^2 by ring]

/-! ## Boundedness and convergence of the normalized coefficients -/

lemma summable_ite_ge {f : ℕ → ℝ} (hf : Summable f) (m : ℕ) :
    Summable (fun k : ℕ => if m ≤ k then f k else 0) := by
  rw [← summable_nat_add_iff m]
  exact ((summable_nat_add_iff m).mpr hf).congr fun k => by
    simp [show m ≤ k + m by omega]

lemma tsum_ite_ge_eq_tsum_add {f : ℕ → ℝ} (hf : Summable f) (m : ℕ) :
    (∑' k : ℕ, if m ≤ k then f k else 0) = ∑' k : ℕ, f (k + m) := by
  have hs_add : Summable (fun k : ℕ => f (k + m)) := (summable_nat_add_iff m).mpr hf
  have hcomp : HasSum (fun k : ℕ => if m ≤ k then f k else 0) (∑' k : ℕ, f (k + m)) := by
    rw [← hasSum_nat_add_iff' m]
    have hfin : ∑ i ∈ Finset.range m, (if m ≤ i then f i else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [not_le.mpr (Finset.mem_range.mp hi)]
    rw [hfin, sub_zero]
    exact hs_add.hasSum.congr_fun fun k => by simp [show m ≤ k + m by omega]
  exact hcomp.tsum_eq

noncomputable def mSeqAux (m0 CW : ℝ) (N1 : ℕ) : ℕ → ℝ
  | 0 => m0
  | n + 1 => if n + 1 ≤ N1 then m0 else (1 - CW / ((n + 1 : ℕ) : ℝ) ^ 2) * mSeqAux m0 CW N1 n

noncomputable def MSeqAux (M0 CW CΔ α : ℝ) (N0 : ℕ) : ℕ → ℝ
  | 0 => M0
  | n + 1 => if n + 1 ≤ N0 then M0 else
      (1 + CW / ((n + 1 : ℕ) : ℝ) ^ 2) * MSeqAux M0 CW CΔ α N0 n +
        CΔ * ((n + 1 : ℕ) : ℝ) ^ (-(α - 1 / 2))

lemma exists_u_bounds {A : PowerSeries ℚ} (hA : IsSol A) {w : ℝ} (hw : w * Real.exp w = 1)
    (W : ℕ → ℕ → ℝ) (N0 : ℕ) (CW CΔ : ℝ) (hN0 : 5 ≤ N0) (hCW : 0 < CW) (hCΔ : 0 < CΔ)
    (hW_nn : ∀ n ≥ N0, ∀ k ∈ Finset.Icc 1 (n - 4), 0 ≤ W n k)
    (hΔ_nn : ∀ n ≥ N0, 0 ≤ uSeq A w n - ∑ k ∈ Finset.Icc 1 (n - 4), W n k * uSeq A w (n - k))
    (hΔ_le : ∀ n ≥ N0, uSeq A w n - ∑ k ∈ Finset.Icc 1 (n - 4), W n k * uSeq A w (n - k) ≤
      CΔ * (n : ℝ) ^ (-(alphaW w - 1 / 2)))
    (hW_apx : ∀ n ≥ N0,
      (∑ k ∈ Finset.Icc 1 (n - 4), |W n k - (pKer w k + cKer w k / (n : ℝ))|) +
      (∑' k : ℕ, if n - 3 ≤ k then pKer w k + |cKer w k| / (n : ℝ) else 0) ≤
        CW / (n : ℝ) ^ 2) :
    ∃ m M : ℝ, 0 < m ∧ (∀ n ≥ 1, m ≤ uSeq A w n) ∧ (∀ n ≥ 1, uSeq A w n ≤ M) := by
  have hsumW_err : ∀ n ≥ N0, |(∑ k ∈ Finset.Icc 1 (n - 4), W n k) - 1| ≤ CW / (n : ℝ) ^ 2 := by
    intro n hn
    have hp : HasSum (pKer w) 1 := hasSum_pKer hw
    have hc : HasSum (cKer w) 0 := hasSum_cKer hw
    have hpc : HasSum (fun k => pKer w k + cKer w k / (n : ℝ)) 1 := by
      have hc' := hc.div_const (n : ℝ)
      simpa using hp.add hc'
    have hsplit : (∑ k ∈ Finset.range (n - 3), (pKer w k + cKer w k / (n : ℝ))) +
        (∑' k : ℕ, if n - 3 ≤ k then pKer w k + cKer w k / (n : ℝ) else 0) = 1 := by
      have hs : Summable (fun k => pKer w k + cKer w k / (n : ℝ)) := hpc.summable
      have hts := hpc.tsum_eq
      rw [tsum_ite_ge_eq_tsum_add hs (n - 3), hs.sum_add_tsum_nat_add (n - 3), hts]
    have hrng : ∑ k ∈ Finset.range (n - 3), (pKer w k + cKer w k / (n : ℝ)) =
        ∑ k ∈ Finset.Icc 1 (n - 4), (pKer w k + cKer w k / (n : ℝ)) := by
      have hsub : n - 3 = (n - 4) + 1 := by omega
      rw [hsub, Finset.sum_range_succ']
      simp only [pKer, cKer, ↓reduceIte, zero_div, add_zero]
      have hIcc : Finset.Icc 1 (n - 4) = Finset.image (fun i => i + 1) (Finset.range (n - 4)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨ha, hb⟩; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩; omega
      rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
    rw [hrng] at hsplit
    have hdiff : (∑ k ∈ Finset.Icc 1 (n - 4), W n k) - 1 =
        (∑ k ∈ Finset.Icc 1 (n - 4), (W n k - (pKer w k + cKer w k / (n : ℝ)))) -
          (∑' k : ℕ, if n - 3 ≤ k then pKer w k + cKer w k / (n : ℝ) else 0) := by
      rw [Finset.sum_sub_distrib]
      linarith [hsplit]
    rw [hdiff]
    have habs1 : |∑ k ∈ Finset.Icc 1 (n - 4), (W n k - (pKer w k + cKer w k / (n : ℝ)))| ≤
        ∑ k ∈ Finset.Icc 1 (n - 4), |W n k - (pKer w k + cKer w k / (n : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    have hs_tail_maj : Summable (fun k : ℕ => if n - 3 ≤ k then pKer w k + |cKer w k| / (n : ℝ) else 0) :=
      summable_ite_ge ((summable_pKer hw).add ((summable_abs_cKer hw).div_const (n : ℝ))) (n - 3)
    have habs2 : |∑' k : ℕ, if n - 3 ≤ k then pKer w k + cKer w k / (n : ℝ) else 0| ≤
        ∑' k : ℕ, if n - 3 ≤ k then pKer w k + |cKer w k| / (n : ℝ) else 0 := by
      have hsa : Summable (fun k : ℕ => |if n - 3 ≤ k then pKer w k + cKer w k / (n : ℝ) else 0|) := by
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hs_tail_maj
        split_ifs with hk
        · refine (abs_add_le _ _).trans ?_
          rw [abs_of_nonneg (pKer_nonneg hw k), abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        · simp
      calc |∑' k : ℕ, if n - 3 ≤ k then pKer w k + cKer w k / (n : ℝ) else 0|
          ≤ ∑' k : ℕ, |if n - 3 ≤ k then pKer w k + cKer w k / (n : ℝ) else 0| := by
            simpa [Real.norm_eq_abs] using
              norm_tsum_le_tsum_norm (f := fun k : ℕ => if n - 3 ≤ k then pKer w k + cKer w k / (n : ℝ) else 0)
                (by simpa [Real.norm_eq_abs] using hsa)
        _ ≤ ∑' k : ℕ, if n - 3 ≤ k then pKer w k + |cKer w k| / (n : ℝ) else 0 := by
            refine hsa.tsum_le_tsum (fun k => ?_) hs_tail_maj
            split_ifs with hk
            · refine (abs_add_le _ _).trans ?_
              rw [abs_of_nonneg (pKer_nonneg hw k), abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
            · simp
    calc |(∑ k ∈ Finset.Icc 1 (n - 4), (W n k - (pKer w k + cKer w k / (n : ℝ)))) -
            (∑' k : ℕ, if n - 3 ≤ k then pKer w k + cKer w k / (n : ℝ) else 0)|
        ≤ |∑ k ∈ Finset.Icc 1 (n - 4), (W n k - (pKer w k + cKer w k / (n : ℝ)))| +
            |∑' k : ℕ, if n - 3 ≤ k then pKer w k + cKer w k / (n : ℝ) else 0| := abs_sub _ _
      _ ≤ (∑ k ∈ Finset.Icc 1 (n - 4), |W n k - (pKer w k + cKer w k / (n : ℝ))|) +
            (∑' k : ℕ, if n - 3 ≤ k then pKer w k + |cKer w k| / (n : ℝ) else 0) :=
          add_le_add habs1 habs2
      _ ≤ CW / (n : ℝ) ^ 2 := hW_apx n hn
  let N1 : ℕ := max N0 (Nat.ceil (2 * Real.sqrt CW) + 1)
  have hN0_N1 : N0 ≤ N1 := le_max_left _ _
  have h5_N1 : 5 ≤ N1 := hN0.trans hN0_N1
  have hCW_half : ∀ n ≥ N1, CW / (n : ℝ) ^ 2 ≤ 1 / 2 := by
    intro n hn
    have hceil : 2 * Real.sqrt CW ≤ (Nat.ceil (2 * Real.sqrt CW) : ℝ) := Nat.le_ceil _
    have hn_ge : (Nat.ceil (2 * Real.sqrt CW) + 1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (le_max_right _ _) hn)
    have h2sqrt : 2 * Real.sqrt CW ≤ (n : ℝ) := by linarith
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hsq : 4 * CW ≤ (n : ℝ) ^ 2 := by
      calc 4 * CW = (2 * Real.sqrt CW) ^ 2 := by rw [mul_pow, Real.sq_sqrt hCW.le]; ring
        _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2sqrt 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hfin_pos : 0 < (Finset.Icc 1 N1).card := by
    rw [Finset.card_pos]
    exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  let m0 : ℝ := ((Finset.Icc 1 N1).image (uSeq A w)).min' (Finset.image_nonempty.mpr
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩)
  have hm0_pos : 0 < m0 := by
    have hmem := Finset.min'_mem ((Finset.Icc 1 N1).image (uSeq A w))
      (Finset.image_nonempty.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩)
    rw [Finset.mem_image] at hmem
    rcases hmem with ⟨k, hk, hkeq⟩
    have hpos := uSeq_pos hA hw (Finset.mem_Icc.mp hk).1
    dsimp [m0]
    rw [← hkeq]
    exact hpos
  have hm0_le : ∀ k ∈ Finset.Icc 1 N1, m0 ≤ uSeq A w k := fun k hk =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hk)
  let mSeq : ℕ → ℝ := mSeqAux m0 CW N1
  have hmSeq_le_N1 : ∀ n ≤ N1, mSeq n = m0 := by
    intro n hn
    rcases n with _ | n
    · rfl
    · simp only [mSeq, mSeqAux, hn, ↓reduceIte]
  have hmSeq_pos : ∀ n, 0 < mSeq n := by
    intro n
    induction n with
    | zero => exact hm0_pos
    | succ n ih =>
      simp only [mSeq, mSeqAux]
      split_ifs with h
      · exact hm0_pos
      · have hgt : N1 < n + 1 := not_le.mp h
        have hle := hCW_half (n + 1) hgt.le
        have hpos : 0 < 1 - CW / ((n + 1 : ℕ) : ℝ) ^ 2 := by linarith
        exact mul_pos hpos ih
  have hmSeq_step_le : ∀ n, mSeq (n + 1) ≤ mSeq n := by
    intro n
    by_cases h1 : n + 1 ≤ N1
    · have h0 : n ≤ N1 := by omega
      rw [hmSeq_le_N1 (n + 1) h1, hmSeq_le_N1 n h0]
    · simp only [mSeq, mSeqAux, h1, ↓reduceIte]
      have hnn : 0 ≤ CW / ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hle1 : 1 - CW / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 := by linarith
      exact mul_le_of_le_one_left (hmSeq_pos n).le hle1
  have hmSeq_antitone : ∀ a b, a ≤ b → mSeq b ≤ mSeq a := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step b' _ ih => exact (hmSeq_step_le b').trans ih
  have hu_ge_mSeq : ∀ n, 1 ≤ n → mSeq n ≤ uSeq A w n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn1
      by_cases hleN1 : n ≤ N1
      · rw [hmSeq_le_N1 n hleN1]
        exact hm0_le n (Finset.mem_Icc.mpr ⟨hn1, hleN1⟩)
      · have hn_gt : N1 < n := not_le.mp hleN1
        have hn_ge_N0 : N0 ≤ n := hN0_N1.trans hn_gt.le
        have hΔ := hΔ_nn n hn_ge_N0
        have hn_prev : n = (n - 1) + 1 := by omega
        have hstep : mSeq n = (1 - CW / (n : ℝ) ^ 2) * mSeq (n - 1) := by
          conv_lhs => rw [hn_prev]
          dsimp [mSeq, mSeqAux]
          rw [if_neg (by omega), ← hn_prev]
        have hprev_bound : ∀ k ∈ Finset.Icc 1 (n - 4), mSeq (n - 1) ≤ uSeq A w (n - k) := by
          intro k hk
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hk2 := (Finset.mem_Icc.mp hk).2
          have hnk1 : 1 ≤ n - k := by omega
          have hnk_lt : n - k < n := by omega
          have hnk_le : n - k ≤ n - 1 := by omega
          exact (hmSeq_antitone (n - k) (n - 1) hnk_le).trans (ih (n - k) hnk_lt hnk1)
        have hsum_ge : (∑ k ∈ Finset.Icc 1 (n - 4), W n k) * mSeq (n - 1) ≤
            ∑ k ∈ Finset.Icc 1 (n - 4), W n k * uSeq A w (n - k) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_left (hprev_bound k hk) (hW_nn n hn_ge_N0 k hk)
        have hsumW_ge : 1 - CW / (n : ℝ) ^ 2 ≤ ∑ k ∈ Finset.Icc 1 (n - 4), W n k := by
          have := (abs_le.mp (hsumW_err n hn_ge_N0)).1
          linarith
        have hmul_le : (1 - CW / (n : ℝ) ^ 2) * mSeq (n - 1) ≤
            (∑ k ∈ Finset.Icc 1 (n - 4), W n k) * mSeq (n - 1) :=
          mul_le_mul_of_nonneg_right hsumW_ge (hmSeq_pos (n - 1)).le
        linarith
  have hs2 : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    have h2 := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    rw [← summable_nat_add_iff 1] at h2
    refine h2.congr fun k => ?_
    simp
  let S2 : ℝ := ∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ 2
  have hmSeq_exp : ∀ n, m0 * Real.exp (-2 * CW * ∑ k ∈ Finset.range n, 1 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤
      mSeq n := by
    intro n
    induction n with
    | zero => simp [mSeq, mSeqAux]
    | succ n ih =>
      by_cases h1 : n + 1 ≤ N1
      · rw [hmSeq_le_N1 (n + 1) h1]
        have hnn : 0 ≤ ∑ k ∈ Finset.range (n + 1), 1 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hexp : Real.exp (-2 * CW * ∑ k ∈ Finset.range (n + 1), 1 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith)
        nlinarith [hm0_pos]
      · simp only [mSeq, mSeqAux, h1, ↓reduceIte]
        have hgt : N1 < n + 1 := not_le.mp h1
        have hle := hCW_half (n + 1) hgt.le
        have hstep := exp_neg_two_mul_le_one_sub (by positivity : 0 ≤ CW / ((n + 1 : ℕ) : ℝ) ^ 2) hle
        rw [Finset.sum_range_succ, mul_add, Real.exp_add]
        have hterm : -2 * CW * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) = -2 * (CW / ((n + 1 : ℕ) : ℝ) ^ 2) := by
          ring
        rw [hterm]
        have hnn1 : 0 ≤ Real.exp (-2 * (CW / ((n + 1 : ℕ) : ℝ) ^ 2)) := (Real.exp_pos _).le
        have hnn2 : 0 ≤ 1 - CW / ((n + 1 : ℕ) : ℝ) ^ 2 := by linarith
        calc m0 * (Real.exp (-2 * CW * ∑ k ∈ Finset.range n, 1 / ((k + 1 : ℕ) : ℝ) ^ 2) *
                Real.exp (-2 * (CW / ((n + 1 : ℕ) : ℝ) ^ 2)))
            = (m0 * Real.exp (-2 * CW * ∑ k ∈ Finset.range n, 1 / ((k + 1 : ℕ) : ℝ) ^ 2)) *
                Real.exp (-2 * (CW / ((n + 1 : ℕ) : ℝ) ^ 2)) := by ring
          _ ≤ mSeq n * (1 - CW / ((n + 1 : ℕ) : ℝ) ^ 2) :=
              mul_le_mul ih hstep hnn1 (hmSeq_pos n).le
          _ = (1 - CW / ((n + 1 : ℕ) : ℝ) ^ 2) * mSeq n := by ring
  let m : ℝ := m0 * Real.exp (-2 * CW * S2)
  have hm_pos : 0 < m := mul_pos hm0_pos (Real.exp_pos _)
  have hm_le : ∀ n ≥ 1, m ≤ uSeq A w n := by
    intro n hn1
    have hsum_le : ∑ k ∈ Finset.range n, 1 / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ S2 :=
      hs2.sum_le_tsum (Finset.range n) (fun _ _ => by positivity)
    have hexp : Real.exp (-2 * CW * S2) ≤
        Real.exp (-2 * CW * ∑ k ∈ Finset.range n, 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hm1 : m ≤ m0 * Real.exp (-2 * CW * ∑ k ∈ Finset.range n, 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hexp hm0_pos.le
    exact hm1.trans ((hmSeq_exp n).trans (hu_ge_mSeq n hn1))
  -- Upper bound
  let M0 : ℝ := ((Finset.Icc 1 N0).image (uSeq A w)).max' (Finset.image_nonempty.mpr
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩)
  have hM0_pos : 0 < M0 := by
    have h1 : uSeq A w 1 ≤ M0 := Finset.le_max' _ _ (Finset.mem_image_of_mem _
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
    exact (uSeq_pos hA hw le_rfl).trans_le h1
  have hM0_ge : ∀ k ∈ Finset.Icc 1 N0, uSeq A w k ≤ M0 := fun k hk =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hk)
  let MSeq : ℕ → ℝ := MSeqAux M0 CW CΔ (alphaW w) N0
  have hMSeq_le_N0 : ∀ n ≤ N0, MSeq n = M0 := by
    intro n hn
    rcases n with _ | n
    · rfl
    · simp only [MSeq, MSeqAux, hn, ↓reduceIte]
  have hMSeq_step_ge : ∀ n, MSeq n ≤ MSeq (n + 1) := by
    intro n
    induction n with
    | zero =>
      by_cases h1 : 1 ≤ N0
      · rw [hMSeq_le_N0 (0 + 1) h1, hMSeq_le_N0 0 (Nat.zero_le _)]
      · omega
    | succ n ih =>
      by_cases h2 : n + 2 ≤ N0
      · rw [hMSeq_le_N0 (n + 2) h2, hMSeq_le_N0 (n + 1) (by omega)]
      · have hpos_M : 0 ≤ MSeq (n + 1) := by
          clear h2; induction (n + 1) with
          | zero => exact hM0_pos.le
          | succ k ihk =>
            by_cases hk : k + 1 ≤ N0
            · rw [hMSeq_le_N0 (k + 1) hk]; exact hM0_pos.le
            · change 0 ≤ MSeqAux M0 CW CΔ (alphaW w) N0 (k + 1)
              rw [MSeqAux, if_neg hk]
              change 0 ≤ (1 + CW / ((k + 1 : ℕ) : ℝ) ^ 2) * MSeq k +
                CΔ * ((k + 1 : ℕ) : ℝ) ^ (-(alphaW w - 1 / 2))
              have hrp : 0 ≤ CΔ * ((k + 1 : ℕ) : ℝ) ^ (-(alphaW w - 1 / 2)) :=
                mul_nonneg hCΔ.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              have hcw0 : 0 ≤ CW / ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
              nlinarith [ihk, hrp, hcw0]
        change MSeq (n + 1) ≤ MSeqAux M0 CW CΔ (alphaW w) N0 (n + 2)
        rw [MSeqAux, if_neg h2]
        change MSeq (n + 1) ≤ (1 + CW / ((n + 2 : ℕ) : ℝ) ^ 2) * MSeq (n + 1) +
          CΔ * ((n + 2 : ℕ) : ℝ) ^ (-(alphaW w - 1 / 2))
        have hrp : 0 ≤ CΔ * ((n + 2 : ℕ) : ℝ) ^ (-(alphaW w - 1 / 2)) :=
          mul_nonneg hCΔ.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        have hcw : 0 ≤ CW / ((n + 2 : ℕ) : ℝ) ^ 2 := by positivity
        nlinarith [hpos_M, hrp, hcw]
  have hMSeq_mono : ∀ a b, a ≤ b → MSeq a ≤ MSeq b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step b' _ ih => exact ih.trans (hMSeq_step_ge b')
  have hMSeq_nonneg : ∀ n, 0 ≤ MSeq n := fun n =>
    hM0_pos.le.trans (by rw [← hMSeq_le_N0 0 (Nat.zero_le _)]; exact hMSeq_mono 0 n (Nat.zero_le _))
  have hu_le_MSeq : ∀ n, 1 ≤ n → uSeq A w n ≤ MSeq n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn1
      by_cases hleN0 : n ≤ N0
      · rw [hMSeq_le_N0 n hleN0]
        exact hM0_ge n (Finset.mem_Icc.mpr ⟨hn1, hleN0⟩)
      · have hn_gt : N0 < n := not_le.mp hleN0
        have hΔ := hΔ_le n hn_gt.le
        have hn_prev : n = (n - 1) + 1 := by omega
        have hstep : MSeq n = (1 + CW / (n : ℝ) ^ 2) * MSeq (n - 1) +
            CΔ * (n : ℝ) ^ (-(alphaW w - 1 / 2)) := by
          conv_lhs => rw [hn_prev]
          dsimp [MSeq, MSeqAux]
          rw [if_neg (by omega), ← hn_prev]
        have hprev_bound : ∀ k ∈ Finset.Icc 1 (n - 4), uSeq A w (n - k) ≤ MSeq (n - 1) := by
          intro k hk
          have hk1 := (Finset.mem_Icc.mp hk).1
          have hk2 := (Finset.mem_Icc.mp hk).2
          have hnk1 : 1 ≤ n - k := by omega
          have hnk_lt : n - k < n := by omega
          have hnk_le : n - k ≤ n - 1 := by omega
          exact (ih (n - k) hnk_lt hnk1).trans (hMSeq_mono (n - k) (n - 1) hnk_le)
        have hsum_le : ∑ k ∈ Finset.Icc 1 (n - 4), W n k * uSeq A w (n - k) ≤
            (∑ k ∈ Finset.Icc 1 (n - 4), W n k) * MSeq (n - 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_left (hprev_bound k hk) (hW_nn n hn_gt.le k hk)
        have hsumW_le : ∑ k ∈ Finset.Icc 1 (n - 4), W n k ≤ 1 + CW / (n : ℝ) ^ 2 := by
          have := (abs_le.mp (hsumW_err n hn_gt.le)).2
          linarith
        have hmul_le : (∑ k ∈ Finset.Icc 1 (n - 4), W n k) * MSeq (n - 1) ≤
            (1 + CW / (n : ℝ) ^ 2) * MSeq (n - 1) :=
          mul_le_mul_of_nonneg_right hsumW_le (hMSeq_nonneg (n - 1))
        linarith
  have halpha_sub : 1 < alphaW w - 1 / 2 := by
    obtain ⟨ha1, _⟩ := alphaW_bounds hw
    linarith
  have hsr : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(alphaW w - 1 / 2))) := by
    have h := Real.summable_nat_rpow_inv.mpr halpha_sub
    rw [← summable_nat_add_iff 1] at h
    refine h.congr fun k => ?_
    rw [← Real.rpow_neg (Nat.cast_nonneg _)]
  let Sr : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(alphaW w - 1 / 2))
  have hMSeq_exp : ∀ n, MSeq n ≤
      (M0 + CΔ * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-(alphaW w - 1 / 2))) *
        Real.exp (CW * ∑ k ∈ Finset.range n, 1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    intro n
    induction n with
    | zero => simp [mSeq, MSeq, MSeqAux]
    | succ n ih =>
      by_cases h1 : n + 1 ≤ N0
      · rw [hMSeq_le_N0 (n + 1) h1]
        have hr1 : 0 ≤ ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ (-(alphaW w - 1 / 2)) :=
          Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
        have hr2 : 0 ≤ ∑ k ∈ Finset.range (n + 1), 1 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hexp : 1 ≤ Real.exp (CW * ∑ k ∈ Finset.range (n + 1), 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
          Real.one_le_exp (by nlinarith)
        have hA : M0 ≤ M0 + CΔ * ∑ k ∈ Finset.range (n + 1), ((k + 1 : ℕ) : ℝ) ^ (-(alphaW w - 1 / 2)) := by
          nlinarith [hCΔ, hr1]
        exact hA.trans (le_mul_of_one_le_right (by linarith [hM0_pos]) hexp)
      · simp only [MSeq, MSeqAux, h1, ↓reduceIte]
        have hstep : 1 + CW / ((n + 1 : ℕ) : ℝ) ^ 2 ≤
            Real.exp (CW / ((n + 1 : ℕ) : ℝ) ^ 2) := by
          linarith [Real.add_one_le_exp (CW / ((n + 1 : ℕ) : ℝ) ^ 2)]
        have hexp_ge1 : 1 ≤ Real.exp (CW * ∑ k ∈ Finset.range (n + 1), 1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
          have hr2 : 0 ≤ ∑ k ∈ Finset.range (n + 1), 1 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
            Finset.sum_nonneg fun _ _ => by positivity
          exact Real.one_le_exp (by nlinarith)
        have hterm1 : (1 + CW / ((n + 1 : ℕ) : ℝ) ^ 2) * MSeq n ≤
            (M0 + CΔ * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-(alphaW w - 1 / 2))) *
              Real.exp (CW * ∑ k ∈ Finset.range (n + 1), 1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
          rw [Finset.sum_range_succ, mul_add, Real.exp_add]
          calc (1 + CW / ((n + 1 : ℕ) : ℝ) ^ 2) * MSeq n
              ≤ Real.exp (CW / ((n + 1 : ℕ) : ℝ) ^ 2) *
                  ((M0 + CΔ * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-(alphaW w - 1 / 2))) *
                    Real.exp (CW * ∑ k ∈ Finset.range n, 1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
                  mul_le_mul hstep ih (hMSeq_nonneg n) (Real.exp_pos _).le
            _ = (M0 + CΔ * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-(alphaW w - 1 / 2))) *
                  (Real.exp (CW * ∑ k ∈ Finset.range n, 1 / ((k + 1 : ℕ) : ℝ) ^ 2) *
                    Real.exp (CW * (1 / ((n + 1 : ℕ) : ℝ) ^ 2))) := by ring
        have hterm2 : CΔ * ((n + 1 : ℕ) : ℝ) ^ (-(alphaW w - 1 / 2)) ≤
            (CΔ * ((n + 1 : ℕ) : ℝ) ^ (-(alphaW w - 1 / 2))) *
              Real.exp (CW * ∑ k ∈ Finset.range (n + 1), 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
          le_mul_of_one_le_right (mul_nonneg hCΔ.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hexp_ge1
        rw [Finset.sum_range_succ, mul_add]
        have hsum_add := add_le_add hterm1 hterm2
        refine hsum_add.trans_eq ?_
        ring
  let M : ℝ := (M0 + CΔ * Sr) * Real.exp (CW * S2)
  refine ⟨m, M, hm_pos, hm_le, fun n hn1 => ?_⟩
  have h1 : ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-(alphaW w - 1 / 2)) ≤ Sr :=
    hsr.sum_le_tsum (Finset.range n) (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h2 : ∑ k ∈ Finset.range n, 1 / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ S2 :=
    hs2.sum_le_tsum (Finset.range n) (fun _ _ => by positivity)
  have hexp : Real.exp (CW * ∑ k ∈ Finset.range n, 1 / ((k + 1 : ℕ) : ℝ) ^ 2) ≤
      Real.exp (CW * S2) := Real.exp_le_exp.mpr (by nlinarith)
  have hM1 : MSeq n ≤ (M0 + CΔ * Sr) * Real.exp (CW * S2) :=
    (hMSeq_exp n).trans (mul_le_mul (by nlinarith) hexp (Real.exp_pos _).le (by
      have hr1 : 0 ≤ Sr := tsum_nonneg fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      positivity))
  exact (hu_le_MSeq n hn1).trans hM1

noncomputable def Ssum (A : PowerSeries ℚ) (w : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, qKer w j * uSeq A w (n - j)

noncomputable def Tsum (A : PowerSeries ℚ) (w : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, dKer w j * uSeq A w (n - j)

noncomputable def Stilde (A : PowerSeries ℚ) (w : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else Ssum A w n + Tsum A w n / (n : ℝ)

lemma Ssum_sub_succ {A : PowerSeries ℚ} {w : ℝ} (hw : w * Real.exp w = 1) (n : ℕ) :
    Ssum A w (n + 1) - Ssum A w n =
      uSeq A w (n + 1) - ∑ k ∈ Finset.Icc 1 n, pKer w k * uSeq A w (n + 1 - k) := by
  unfold Ssum
  rw [Finset.sum_range_succ', qKer_zero hw, one_mul, Nat.sub_zero]
  have hIcc : Finset.Icc 1 n = Finset.image (fun i => i + 1) (Finset.range n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨ha, hb⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
  have hsub : (∑ j ∈ Finset.range n, qKer w (j + 1) * uSeq A w (n + 1 - (j + 1))) -
      ∑ j ∈ Finset.range n, qKer w j * uSeq A w (n - j) =
      - ∑ j ∈ Finset.range n, pKer w (j + 1) * uSeq A w (n + 1 - (j + 1)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : n + 1 - (j + 1) = n - j := by omega
    rw [h1]
    have hq := qKer_sub_succ hw j
    rw [← hq]
    ring
  linarith

lemma Tsum_sub_succ {w : ℝ} (hw : w * Real.exp w = 1) (A : PowerSeries ℚ) (n : ℕ) :
    Tsum A w (n + 1) - Tsum A w n =
      - ∑ k ∈ Finset.Icc 1 n, cKer w k * uSeq A w (n + 1 - k) := by
  unfold Tsum
  rw [Finset.sum_range_succ', dKer_zero hw, zero_mul, add_zero]
  have hIcc : Finset.Icc 1 n = Finset.image (fun i => i + 1) (Finset.range n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨ha, hb⟩; exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : n + 1 - (j + 1) = n - j := by omega
  rw [h1]
  have hd := dKer_sub_succ hw j
  rw [← hd]
  ring

lemma limsup_renewal_le {w : ℝ} (hw : w * Real.exp w = 1) (f : ℕ → ℝ) (B Lf Uf : ℝ)
    (hB : 0 ≤ B) (hfb : ∀ n, |f n| ≤ B)
    (hfd : Tendsto (fun n : ℕ => f (n + 1) - ∑ k ∈ Finset.Icc 1 n, pKer w k * f (n + 1 - k)) atTop (nhds 0))
    (hfs : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, qKer w j * f (n - j)) atTop (nhds Lf))
    (hfev : ∀ η > 0, ∀ᶠ n in atTop, f n < Uf + η)
    (hffreq : ∀ η > 0, ∃ᶠ n in atTop, Uf - η < f n) :
    (1 + w) * Uf ≤ Lf := by
  obtain ⟨hwpos, _⟩ := w_pos_lt_one hw
  by_contra hlt
  let gap : ℝ := (1 + w) * Uf - Lf
  have hgap : 0 < gap := by dsimp [gap]; linarith [not_le.mp hlt]
  have hq_tend := (hasSum_qKer hw).tendsto_sum_nat
  have hq_tail : Tendsto (fun K : ℕ => (1 + w) - ∑ j ∈ Finset.range K, qKer w j) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := 1 + w)).sub hq_tend
  have hp_tend := (hasSum_pKer hw).tendsto_sum_nat
  have hK_ev : ∀ᶠ K : ℕ in atTop,
      |(1 + w) - ∑ j ∈ Finset.range K, qKer w j| * (B + |Uf| + 1) < gap / 4 := by
    have hmul := hq_tail.abs.mul_const (B + |Uf| + 1)
    rw [abs_zero, zero_mul] at hmul
    exact hmul.eventually (gt_mem_nhds (by positivity))
  rcases (hK_ev.and (eventually_ge_atTop 1)).exists with ⟨K, hK_bd, hK1⟩
  let stepMul : ℝ := 5 / w
  have hstep_pos : 1 ≤ stepMul := by
    have hw1 : w < 1 := (w_pos_lt_one hw).2
    dsimp [stepMul]
    rw [le_div_iff₀ hwpos]
    linarith
  let δ0 : ℝ := gap / (4 * ((1 + w + 1) * stepMul ^ K))
  have hδ0_pos : 0 < δ0 := by positivity
  have h1_ev : ∀ᶠ n in atTop, f n < Uf + δ0 := hfev δ0 hδ0_pos
  have h2_ev : ∀ᶠ n in atTop,
      |f (n + 1) - ∑ k ∈ Finset.Icc 1 n, pKer w k * f (n + 1 - k)| < δ0 := by
    have hfd0 : Tendsto (fun n : ℕ => |f (n + 1) - ∑ k ∈ Finset.Icc 1 n, pKer w k * f (n + 1 - k)|)
        atTop (nhds 0) := by
      simpa using hfd.abs
    exact hfd0.eventually (gt_mem_nhds hδ0_pos)
  have h3_ev : ∀ᶠ n in atTop,
      |(∑ j ∈ Finset.range n, qKer w j * f (n - j)) - Lf| < gap / 4 := by
    have hfs0 : Tendsto (fun n : ℕ => |(∑ j ∈ Finset.range n, qKer w j * f (n - j)) - Lf|)
        atTop (nhds 0) := by
      simpa [sub_self] using (hfs.sub (tendsto_const_nhds (x := Lf))).abs
    exact hfs0.eventually (gt_mem_nhds (by positivity : 0 < gap / 4))
  have h4_ev : ∀ᶠ m in atTop,
      (1 - ∑ k ∈ Finset.Icc 1 m, pKer w k) * (B + |Uf| + 1) < δ0 := by
    have hp_icc : Tendsto (fun m : ℕ => 1 - ∑ k ∈ Finset.Icc 1 m, pKer w k) atTop (nhds 0) := by
      have ht : Tendsto (fun m : ℕ => 1 - ∑ k ∈ Finset.range (m + 1), pKer w k) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hp_tend.comp (tendsto_add_atTop_nat 1))
      refine ht.congr fun m => ?_
      congr 1
      rw [Finset.sum_range_succ']
      simp only [pKer, ↓reduceIte, add_zero]
      have hIcc : Finset.Icc 1 m = Finset.image (fun i => i + 1) (Finset.range m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨ha, hb⟩; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩; omega
      rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
    have hmul := hp_icc.mul_const (B + |Uf| + 1)
    rw [zero_mul] at hmul
    exact hmul.eventually (gt_mem_nhds hδ0_pos)
  rcases (h1_ev.and (h2_ev.and (h3_ev.and (h4_ev.and (eventually_ge_atTop 1))))).exists_forall_of_atTop with
    ⟨N1, hN1_all⟩
  have hN1_pos : 1 ≤ N1 := (hN1_all N1 le_rfl).2.2.2.2
  rcases ((hffreq δ0 hδ0_pos).and_eventually (eventually_ge_atTop (2 * N1 + K + 2))).exists with
    ⟨n, hn_gt, hn_ge⟩
  have hn_N1 : N1 ≤ n := by omega
  have hp_icc_le_one : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, pKer w k ≤ 1 := by
    intro m
    have hsum_rng : ∑ k ∈ Finset.Icc 1 m, pKer w k = ∑ k ∈ Finset.range (m + 1), pKer w k := by
      rw [Finset.sum_range_succ']
      simp only [pKer, ↓reduceIte, add_zero]
      have hIcc : Finset.Icc 1 m = Finset.image (fun i => i + 1) (Finset.range m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨ha, hb⟩; exact ⟨x - 1, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩; omega
      rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
    rw [hsum_rng, ← (hasSum_pKer hw).tsum_eq]
    exact (summable_pKer hw).sum_le_tsum (Finset.range (m + 1)) (fun _ _ => pKer_nonneg hw _)
  have hstep_back : ∀ j ≤ K, Uf - stepMul ^ j * δ0 ≤ f (n - j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Nat.sub_zero, pow_zero, one_mul]
      exact hn_gt.le
    | succ j ih =>
      intro hjK
      have ihj := ih (by omega)
      let m := n - (j + 1)
      have hm1 : N1 ≤ m := by omega
      have hm_ge : 2 * N1 + 1 ≤ m := by omega
      have hm_eq : n - j = m + 1 := by omega
      rw [hm_eq] at ihj
      have h2m := (hN1_all m hm1).2.1
      have h4m := (hN1_all m hm1).2.2.2.1
      have hdiff_m : f (m + 1) - ∑ k ∈ Finset.Icc 1 m, pKer w k * f (m + 1 - k) < δ0 :=
        (abs_lt.mp h2m).2
      let r := m + 1 - N1
      have hr_ge : N1 ≤ r := by omega
      have hr_ge2 : 2 ≤ r := by omega
      have hr_le : r ≤ m := by omega
      have h4r := (hN1_all r hr_ge).2.2.2.1
      have hp_split : ∑ k ∈ Finset.Icc 1 m, pKer w k * (f (m + 1 - k) - Uf) =
          w * (f m - Uf) +
          (∑ k ∈ Finset.Icc 2 r, pKer w k * (f (m + 1 - k) - Uf)) +
          (∑ k ∈ Finset.Icc (r + 1) m, pKer w k * (f (m + 1 - k) - Uf)) := by
        have h12 : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have h1_not : (1 : ℕ) ∉ Finset.Icc 2 m := by simp
        have hdisj : Disjoint (Finset.Icc 2 r) (Finset.Icc (r + 1) m) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_Icc] at hk1 hk2; omega
        have hunion : Finset.Icc 2 m = Finset.Icc 2 r ∪ Finset.Icc (r + 1) m := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        rw [h12, Finset.sum_insert h1_not, hunion, Finset.sum_union hdisj]
        have hp1 : pKer w 1 = w := by simp [pKer]
        rw [hp1, Nat.add_sub_cancel]
        ring
      have hsum_mid : ∑ k ∈ Finset.Icc 2 r, pKer w k * (f (m + 1 - k) - Uf) ≤ δ0 := by
        have hle1 : ∑ k ∈ Finset.Icc 2 r, pKer w k * (f (m + 1 - k) - Uf) ≤
            ∑ k ∈ Finset.Icc 2 r, pKer w k * δ0 := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_mem := Finset.mem_Icc.mp hk
          have hmk_ge : N1 ≤ m + 1 - k := by omega
          have h1mk := (hN1_all (m + 1 - k) hmk_ge).1
          exact mul_le_mul_of_nonneg_left (by linarith) (pKer_nonneg hw k)
        have hle2 : ∑ k ∈ Finset.Icc 2 r, pKer w k ≤ 1 := by
          have hsub : Finset.Icc 2 r ⊆ Finset.Icc 1 r := fun k hk => by
            simp only [Finset.mem_Icc] at hk ⊢; omega
          exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pKer_nonneg hw _).trans
            (hp_icc_le_one r)
        calc ∑ k ∈ Finset.Icc 2 r, pKer w k * (f (m + 1 - k) - Uf)
            ≤ ∑ k ∈ Finset.Icc 2 r, pKer w k * δ0 := hle1
          _ = (∑ k ∈ Finset.Icc 2 r, pKer w k) * δ0 := by rw [Finset.sum_mul]
          _ ≤ 1 * δ0 := mul_le_mul_of_nonneg_right hle2 hδ0_pos.le
          _ = δ0 := one_mul _
      have hsum_tail : ∑ k ∈ Finset.Icc (r + 1) m, pKer w k * (f (m + 1 - k) - Uf) ≤ δ0 := by
        have hle1 : ∑ k ∈ Finset.Icc (r + 1) m, pKer w k * (f (m + 1 - k) - Uf) ≤
            (∑ k ∈ Finset.Icc (r + 1) m, pKer w k) * (B + |Uf| + 1) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun k _ => ?_
          have hfb_k : f (m + 1 - k) - Uf ≤ B + |Uf| + 1 := by
            have h1 := (abs_le.mp (hfb (m + 1 - k))).2
            have h2 := neg_le_abs Uf
            linarith
          exact mul_le_mul_of_nonneg_left hfb_k (pKer_nonneg hw k)
        have hle2 : ∑ k ∈ Finset.Icc (r + 1) m, pKer w k ≤ 1 - ∑ k ∈ Finset.Icc 1 r, pKer w k := by
          have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Icc (r + 1) m) := by
            rw [Finset.disjoint_left]; intro k hk1 hk2
            simp only [Finset.mem_Icc] at hk1 hk2; omega
          have hunion : Finset.Icc 1 m = Finset.Icc 1 r ∪ Finset.Icc (r + 1) m := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hsum_u := Finset.sum_union hdisj (f := pKer w)
          rw [← hunion] at hsum_u
          linarith [hp_icc_le_one m]
        calc ∑ k ∈ Finset.Icc (r + 1) m, pKer w k * (f (m + 1 - k) - Uf)
            ≤ (∑ k ∈ Finset.Icc (r + 1) m, pKer w k) * (B + |Uf| + 1) := hle1
          _ ≤ (1 - ∑ k ∈ Finset.Icc 1 r, pKer w k) * (B + |Uf| + 1) :=
              mul_le_mul_of_nonneg_right hle2 (by positivity)
          _ ≤ δ0 := h4r.le
      have hdiff_shifted :
          (f (m + 1) - Uf) - ∑ k ∈ Finset.Icc 1 m, pKer w k * (f (m + 1 - k) - Uf) < 2 * δ0 := by
        have hid : (f (m + 1) - Uf) - ∑ k ∈ Finset.Icc 1 m, pKer w k * (f (m + 1 - k) - Uf) =
            (f (m + 1) - ∑ k ∈ Finset.Icc 1 m, pKer w k * f (m + 1 - k)) -
            (1 - ∑ k ∈ Finset.Icc 1 m, pKer w k) * Uf := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          ring
        have hUf_term : -(1 - ∑ k ∈ Finset.Icc 1 m, pKer w k) * Uf ≤ δ0 := by
          have h1p : 0 ≤ 1 - ∑ k ∈ Finset.Icc 1 m, pKer w k := by linarith [hp_icc_le_one m]
          have hle_abs : -(1 - ∑ k ∈ Finset.Icc 1 m, pKer w k) * Uf ≤
              (1 - ∑ k ∈ Finset.Icc 1 m, pKer w k) * (B + |Uf| + 1) := by
            have hUle : -Uf ≤ B + |Uf| + 1 := by linarith [neg_le_abs Uf]
            calc -(1 - ∑ k ∈ Finset.Icc 1 m, pKer w k) * Uf
                = (1 - ∑ k ∈ Finset.Icc 1 m, pKer w k) * (-Uf) := by ring
              _ ≤ (1 - ∑ k ∈ Finset.Icc 1 m, pKer w k) * (B + |Uf| + 1) :=
                  mul_le_mul_of_nonneg_left hUle h1p
          linarith [h4m]
        linarith [hid, hdiff_m, hUf_term]
      have hw_fm : -((5 * stepMul ^ j) * δ0) ≤ w * (f m - Uf) := by
        have h1sj : 1 ≤ stepMul ^ j := one_le_pow₀ hstep_pos
        have h4δ : 4 * δ0 ≤ 4 * (stepMul ^ j * δ0) := by nlinarith
        linarith [hdiff_shifted, hp_split, hsum_mid, hsum_tail, ihj, h4δ]
      have hdiv : -(stepMul ^ (j + 1) * δ0) ≤ f m - Uf := by
        have heq : (5 * stepMul ^ j) * δ0 / w = stepMul ^ (j + 1) * δ0 := by
          dsimp [stepMul]
          rw [pow_succ']
          ring
        rw [← heq, ← neg_div, div_le_iff₀ hwpos]
        linarith [hw_fm]
      linarith
  have hKn : K ≤ n := by omega
  have hq_le_1w : ∑ j ∈ Finset.range K, qKer w j ≤ 1 + w :=
    ((hasSum_qKer hw).summable.sum_le_tsum (Finset.range K) (fun j _ => (qKer_pos hw j).le)).trans
      (hasSum_qKer hw).tsum_eq.le
  have hq_range_n : ∑ j ∈ Finset.range n, qKer w j ≤ 1 + w :=
    ((hasSum_qKer hw).summable.sum_le_tsum (Finset.range n) (fun j _ => (qKer_pos hw j).le)).trans
      (hasSum_qKer hw).tsum_eq.le
  have hsplit_q : ∑ j ∈ Finset.range n, qKer w j * f (n - j) =
      (∑ j ∈ Finset.range K, qKer w j * f (n - j)) +
      ∑ j ∈ Finset.Ico K n, qKer w j * f (n - j) := by
    have hdisj : Disjoint (Finset.range K) (Finset.Ico K n) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
    have hunion : Finset.range n = Finset.range K ∪ Finset.Ico K n := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hunion, Finset.sum_union hdisj]
  have hmain_ge : (∑ j ∈ Finset.range K, qKer w j) * (Uf - stepMul ^ K * δ0) ≤
      ∑ j ∈ Finset.range K, qKer w j * f (n - j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjK : j ≤ K := (Finset.mem_range.mp hj).le
    have hpow : stepMul ^ j ≤ stepMul ^ K := pow_le_pow_right₀ hstep_pos hjK
    have hf_ge : Uf - stepMul ^ K * δ0 ≤ f (n - j) := by
      linarith [hstep_back j hjK, mul_le_mul_of_nonneg_right hpow hδ0_pos.le]
    exact mul_le_mul_of_nonneg_left hf_ge (qKer_pos hw j).le
  have htail_ge : -(((1 + w) - ∑ j ∈ Finset.range K, qKer w j) * B) ≤
      ∑ j ∈ Finset.Ico K n, qKer w j * f (n - j) := by
    have h1 : -(∑ j ∈ Finset.Ico K n, qKer w j) * B ≤
        ∑ j ∈ Finset.Ico K n, qKer w j * f (n - j) := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hfb_j : -B ≤ f (n - j) := (abs_le.mp (hfb (n - j))).1
      calc -(qKer w j * B) = qKer w j * (-B) := by ring
        _ ≤ qKer w j * f (n - j) := mul_le_mul_of_nonneg_left hfb_j (qKer_pos hw j).le
    have hsum_q_ico : ∑ j ∈ Finset.Ico K n, qKer w j ≤ (1 + w) - ∑ j ∈ Finset.range K, qKer w j := by
      have hdisj : Disjoint (Finset.range K) (Finset.Ico K n) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega
      have hunion : Finset.range n = Finset.range K ∪ Finset.Ico K n := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hsu := Finset.sum_union hdisj (f := qKer w)
      rw [← hunion] at hsu
      linarith [hq_range_n]
    nlinarith [h1, hsum_q_ico, hB]
  have hU_err : (1 + w) * Uf - |(1 + w) - ∑ j ∈ Finset.range K, qKer w j| * |Uf| ≤
      (∑ j ∈ Finset.range K, qKer w j) * Uf := by
    have habs : ((1 + w) - ∑ j ∈ Finset.range K, qKer w j) * Uf ≤
        |(1 + w) - ∑ j ∈ Finset.range K, qKer w j| * |Uf| := by
      calc ((1 + w) - ∑ j ∈ Finset.range K, qKer w j) * Uf
          ≤ |((1 + w) - ∑ j ∈ Finset.range K, qKer w j) * Uf| := le_abs_self _
        _ = |(1 + w) - ∑ j ∈ Finset.range K, qKer w j| * |Uf| := abs_mul _ _
    linarith
  have hδ0_err : (∑ j ∈ Finset.range K, qKer w j) * (stepMul ^ K * δ0) ≤ gap / 4 := by
    have h1 : (∑ j ∈ Finset.range K, qKer w j) * (stepMul ^ K * δ0) ≤
        (1 + w + 1) * (stepMul ^ K * δ0) :=
      mul_le_mul_of_nonneg_right (by linarith [hq_le_1w]) (by positivity)
    have h2 : (1 + w + 1) * (stepMul ^ K * δ0) = gap / 4 := by
      dsimp [δ0]
      have hden : 0 < (1 + w + 1) * stepMul ^ K := by positivity
      field_simp [hden.ne']
    linarith
  have hK_bd' : ((1 + w) - ∑ j ∈ Finset.range K, qKer w j) * B +
      |(1 + w) - ∑ j ∈ Finset.range K, qKer w j| * |Uf| < gap / 4 := by
    have hnn : (1 + w) - ∑ j ∈ Finset.range K, qKer w j =
        |(1 + w) - ∑ j ∈ Finset.range K, qKer w j| :=
      (abs_of_nonneg (by linarith [hq_le_1w])).symm
    nth_rw 1 [hnn]
    have h1 : |(1 + w) - ∑ j ∈ Finset.range K, qKer w j| * B +
        |(1 + w) - ∑ j ∈ Finset.range K, qKer w j| * |Uf| ≤
        |(1 + w) - ∑ j ∈ Finset.range K, qKer w j| * (B + |Uf| + 1) := by
      have ha : 0 ≤ |(1 + w) - ∑ j ∈ Finset.range K, qKer w j| := abs_nonneg _
      nlinarith
    exact h1.trans_lt hK_bd
  have h3n := (abs_lt.mp (hN1_all n hn_N1).2.2.1).2
  have hcalc : (1 + w) * Uf - gap / 2 < ∑ j ∈ Finset.range n, qKer w j * f (n - j) := by
    rw [hsplit_q]
    have hexp : (∑ j ∈ Finset.range K, qKer w j) * (Uf - stepMul ^ K * δ0) =
        (∑ j ∈ Finset.range K, qKer w j) * Uf -
        (∑ j ∈ Finset.range K, qKer w j) * (stepMul ^ K * δ0) := by ring
    linarith [hmain_ge, htail_ge, hU_err, hδ0_err, hK_bd', hexp]
  dsimp [gap] at hcalc
  linarith [h3n, hcalc, hgap]

lemma tendsto_uSeq {A : PowerSeries ℚ} (hA : IsSol A) {w : ℝ} (hw : w * Real.exp w = 1) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (uSeq A w) atTop (nhds c) := by
  obtain ⟨W, N0, CW, CΔ, hN0, hCW, hCΔ, hW_nn, hΔ_nn, hΔ_le, hW_apx⟩ :=
    exists_renewal_kernel hA hw
  obtain ⟨m, M, hm_pos, hm_le, hu_le⟩ :=
    exists_u_bounds hA hw W N0 CW CΔ hN0 hCW hCΔ hW_nn hΔ_nn hΔ_le hW_apx
  have hM_pos : 0 < M := hm_pos.trans_le ((hm_le 1 le_rfl).trans (hu_le 1 le_rfl))
  let δ : ℕ → ℝ := fun n =>
    uSeq A w n - ∑ k ∈ Finset.Icc 1 (n - 1), (pKer w k + cKer w k / (n : ℝ)) * uSeq A w (n - k)
  have hδ_bound : ∀ n ≥ N0, |δ n| ≤ CΔ * (n : ℝ) ^ (-(alphaW w - 1 / 2)) + M * CW / (n : ℝ) ^ 2 := by
    intro n hn
    have hn4 : n - 4 ≤ n - 1 := by omega
    have hsplit_sum : ∑ k ∈ Finset.Icc 1 (n - 1), (pKer w k + cKer w k / (n : ℝ)) * uSeq A w (n - k) =
        (∑ k ∈ Finset.Icc 1 (n - 4), (pKer w k + cKer w k / (n : ℝ)) * uSeq A w (n - k)) +
          ∑ k ∈ Finset.Icc (n - 3) (n - 1), (pKer w k + cKer w k / (n : ℝ)) * uSeq A w (n - k) := by
      have hdisj : Disjoint (Finset.Icc 1 (n - 4)) (Finset.Icc (n - 3) (n - 1)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2
        omega
      rw [← Finset.sum_union hdisj]
      congr 1
      ext k
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hδ_eq : δ n = (uSeq A w n - ∑ k ∈ Finset.Icc 1 (n - 4), W n k * uSeq A w (n - k)) +
        (∑ k ∈ Finset.Icc 1 (n - 4), (W n k - (pKer w k + cKer w k / (n : ℝ))) * uSeq A w (n - k)) -
        (∑ k ∈ Finset.Icc (n - 3) (n - 1), (pKer w k + cKer w k / (n : ℝ)) * uSeq A w (n - k)) := by
      unfold δ
      rw [hsplit_sum]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      ring
    have hb1 : |uSeq A w n - ∑ k ∈ Finset.Icc 1 (n - 4), W n k * uSeq A w (n - k)| ≤
        CΔ * (n : ℝ) ^ (-(alphaW w - 1 / 2)) := by
      rw [abs_of_nonneg (hΔ_nn n hn)]
      exact hΔ_le n hn
    have hb2 : |∑ k ∈ Finset.Icc 1 (n - 4), (W n k - (pKer w k + cKer w k / (n : ℝ))) * uSeq A w (n - k)| ≤
        M * ∑ k ∈ Finset.Icc 1 (n - 4), |W n k - (pKer w k + cKer w k / (n : ℝ))| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_mem := Finset.mem_Icc.mp hk
      have hnk1 : 1 ≤ n - k := by omega
      rw [abs_mul, mul_comm]
      have hu_abs : |uSeq A w (n - k)| ≤ M := by
        rw [abs_of_pos (uSeq_pos hA hw hnk1)]
        exact hu_le (n - k) hnk1
      exact mul_le_mul_of_nonneg_right hu_abs (abs_nonneg _)
    have hb3 : |∑ k ∈ Finset.Icc (n - 3) (n - 1), (pKer w k + cKer w k / (n : ℝ)) * uSeq A w (n - k)| ≤
        M * ∑' k : ℕ, if n - 3 ≤ k then pKer w k + |cKer w k| / (n : ℝ) else 0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle_sum : ∑ k ∈ Finset.Icc (n - 3) (n - 1), |(pKer w k + cKer w k / (n : ℝ)) * uSeq A w (n - k)| ≤
          M * ∑ k ∈ Finset.Icc (n - 3) (n - 1), (if n - 3 ≤ k then pKer w k + |cKer w k| / (n : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_mem := Finset.mem_Icc.mp hk
        have hnk1 : 1 ≤ n - k := by omega
        have hk_ge : n - 3 ≤ k := hk_mem.1
        simp only [hk_ge, ↓reduceIte]
        rw [abs_mul, mul_comm]
        have hu_abs : |uSeq A w (n - k)| ≤ M := by
          rw [abs_of_pos (uSeq_pos hA hw hnk1)]
          exact hu_le (n - k) hnk1
        have hpc_abs : |pKer w k + cKer w k / (n : ℝ)| ≤ pKer w k + |cKer w k| / (n : ℝ) := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_of_nonneg (pKer_nonneg hw k), abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        exact mul_le_mul hu_abs hpc_abs (abs_nonneg _) hM_pos.le
      have hs_tail : Summable (fun k : ℕ => if n - 3 ≤ k then pKer w k + |cKer w k| / (n : ℝ) else 0) :=
        summable_ite_ge ((summable_pKer hw).add ((summable_abs_cKer hw).div_const (n : ℝ))) (n - 3)
      have hfin_tsum : ∑ k ∈ Finset.Icc (n - 3) (n - 1),
          (if n - 3 ≤ k then pKer w k + |cKer w k| / (n : ℝ) else 0) ≤
          ∑' k : ℕ, if n - 3 ≤ k then pKer w k + |cKer w k| / (n : ℝ) else 0 :=
        hs_tail.sum_le_tsum _ (fun k _ => by
          split_ifs
          · have := pKer_nonneg hw k
            have := abs_nonneg (cKer w k)
            positivity
          · exact le_rfl)
      exact hle_sum.trans (mul_le_mul_of_nonneg_left hfin_tsum hM_pos.le)
    calc |δ n|
        ≤ |uSeq A w n - ∑ k ∈ Finset.Icc 1 (n - 4), W n k * uSeq A w (n - k)| +
            |∑ k ∈ Finset.Icc 1 (n - 4), (W n k - (pKer w k + cKer w k / (n : ℝ))) * uSeq A w (n - k)| +
            |∑ k ∈ Finset.Icc (n - 3) (n - 1), (pKer w k + cKer w k / (n : ℝ)) * uSeq A w (n - k)| := by
          rw [hδ_eq]
          calc |((uSeq A w n - ∑ k ∈ Finset.Icc 1 (n - 4), W n k * uSeq A w (n - k)) +
                  ∑ k ∈ Finset.Icc 1 (n - 4), (W n k - (pKer w k + cKer w k / (n : ℝ))) * uSeq A w (n - k)) -
                  ∑ k ∈ Finset.Icc (n - 3) (n - 1), (pKer w k + cKer w k / (n : ℝ)) * uSeq A w (n - k)|
              ≤ |(uSeq A w n - ∑ k ∈ Finset.Icc 1 (n - 4), W n k * uSeq A w (n - k)) +
                  ∑ k ∈ Finset.Icc 1 (n - 4), (W n k - (pKer w k + cKer w k / (n : ℝ))) * uSeq A w (n - k)| +
                  |∑ k ∈ Finset.Icc (n - 3) (n - 1), (pKer w k + cKer w k / (n : ℝ)) * uSeq A w (n - k)| :=
                abs_sub _ _
            _ ≤ |uSeq A w n - ∑ k ∈ Finset.Icc 1 (n - 4), W n k * uSeq A w (n - k)| +
                  |∑ k ∈ Finset.Icc 1 (n - 4), (W n k - (pKer w k + cKer w k / (n : ℝ))) * uSeq A w (n - k)| +
                  |∑ k ∈ Finset.Icc (n - 3) (n - 1), (pKer w k + cKer w k / (n : ℝ)) * uSeq A w (n - k)| := by
                linarith [abs_add_le (uSeq A w n - ∑ k ∈ Finset.Icc 1 (n - 4), W n k * uSeq A w (n - k))
                  (∑ k ∈ Finset.Icc 1 (n - 4), (W n k - (pKer w k + cKer w k / (n : ℝ))) * uSeq A w (n - k))]
      _ ≤ CΔ * (n : ℝ) ^ (-(alphaW w - 1 / 2)) +
            (M * ∑ k ∈ Finset.Icc 1 (n - 4), |W n k - (pKer w k + cKer w k / (n : ℝ))| +
             M * ∑' k : ℕ, if n - 3 ≤ k then pKer w k + |cKer w k| / (n : ℝ) else 0) := by
          linarith [hb1, hb2, hb3]
      _ ≤ CΔ * (n : ℝ) ^ (-(alphaW w - 1 / 2)) + M * (CW / (n : ℝ) ^ 2) := by
          have := hW_apx n hn
          nlinarith
      _ = CΔ * (n : ℝ) ^ (-(alphaW w - 1 / 2)) + M * CW / (n : ℝ) ^ 2 := by ring
  let Dabs : ℝ := ∑' j : ℕ, |dKer w j|
  have hT_bound : ∀ n, |Tsum A w n| ≤ M * Dabs := by
    intro n
    unfold Tsum
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∑ j ∈ Finset.range n, |dKer w j * uSeq A w (n - j)| ≤
        M * ∑ j ∈ Finset.range n, |dKer w j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j < n := Finset.mem_range.mp hj
      have hnj : 1 ≤ n - j := by omega
      rw [abs_mul, mul_comm, abs_of_pos (uSeq_pos hA hw hnj)]
      exact mul_le_mul_of_nonneg_right (hu_le (n - j) hnj) (abs_nonneg _)
    have h2 : ∑ j ∈ Finset.range n, |dKer w j| ≤ Dabs :=
      (summable_abs_dKer hw).sum_le_tsum (Finset.range n) (fun _ _ => abs_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hM_pos.le)
  have hStilde_diff : ∀ n ≥ 1,
      Stilde A w (n + 1) - Stilde A w n =
        δ (n + 1) - Tsum A w n / (((n + 1 : ℕ) : ℝ) * (n : ℝ)) := by
    intro n hn1
    have hn0 : n ≠ 0 := by omega
    have hn10 : n + 1 ≠ 0 := by omega
    simp only [Stilde, hn0, hn10, ↓reduceIte]
    have hS := Ssum_sub_succ hw (A := A) n
    have hT := Tsum_sub_succ hw A n
    have hδ : δ (n + 1) = uSeq A w (n + 1) -
        (∑ k ∈ Finset.Icc 1 n, pKer w k * uSeq A w (n + 1 - k) +
         (∑ k ∈ Finset.Icc 1 n, cKer w k * uSeq A w (n + 1 - k)) / ((n + 1 : ℕ) : ℝ)) := by
      unfold δ
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_div]
      rw [← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hnR : (n : ℝ) ≠ 0 := by positivity
    have hn1R : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hTdiv : Tsum A w (n + 1) / ((n + 1 : ℕ) : ℝ) - Tsum A w n / (n : ℝ) =
        (Tsum A w (n + 1) - Tsum A w n) / ((n + 1 : ℕ) : ℝ) -
          Tsum A w n / (((n + 1 : ℕ) : ℝ) * (n : ℝ)) := by
      field_simp [hnR, hn1R]
      push_cast
      ring
    rw [hT, neg_div] at hTdiv
    linarith [hS, hδ, hTdiv]
  have hsum_diff : Summable (fun n : ℕ => |Stilde A w (n + 1) - Stilde A w n|) := by
    have halpha_sub : 1 < alphaW w - 1 / 2 := by
      obtain ⟨ha1, _⟩ := alphaW_bounds hw
      linarith
    have hsr : Summable (fun n : ℕ => CΔ * ((n + 1 : ℕ) : ℝ) ^ (-(alphaW w - 1 / 2))) := by
      have h := Real.summable_nat_rpow_inv.mpr halpha_sub
      rw [← summable_nat_add_iff 1] at h
      exact (h.congr fun k => by rw [← Real.rpow_neg (Nat.cast_nonneg _)]).mul_left CΔ
    rw [← summable_nat_add_iff N0]
    have hs_maj : Summable (fun k : ℕ =>
        CΔ * ((k + N0 + 1 : ℕ) : ℝ) ^ (-(alphaW w - 1 / 2)) +
          (M * CW + M * Dabs) / ((k + N0 : ℕ) : ℝ) ^ 2) := by
      have h1 : Summable (fun k : ℕ => CΔ * ((k + N0 + 1 : ℕ) : ℝ) ^ (-(alphaW w - 1 / 2))) := by
        have hcomp := hsr.comp_injective
          (show Function.Injective (fun k : ℕ => k + N0) from fun a b h => by dsimp at h; omega)
        exact hcomp
      have h2 : Summable (fun k : ℕ => (M * CW + M * Dabs) / ((k + N0 : ℕ) : ℝ) ^ 2) := by
        have hb := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
        rw [← summable_nat_add_iff N0] at hb
        refine (hb.mul_left (M * CW + M * Dabs)).congr fun k => ?_
        simp [inv_pow]
        ring
      exact h1.add h2
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) hs_maj
    have hn_ge : N0 ≤ k + N0 := by omega
    have hn1_ge : N0 ≤ k + N0 + 1 := by omega
    have hn1_pos : 1 ≤ k + N0 := by omega
    have hkN0_pos : (0 : ℝ) < ((k + N0 : ℕ) : ℝ) := by exact_mod_cast hn1_pos
    rw [hStilde_diff (k + N0) hn1_pos]
    have hd1 := hδ_bound (k + N0 + 1) hn1_ge
    have hd2 : |Tsum A w (k + N0) / (((k + N0 + 1 : ℕ) : ℝ) * ((k + N0 : ℕ) : ℝ))| ≤
        M * Dabs / ((k + N0 : ℕ) : ℝ) ^ 2 := by
      rw [abs_div, abs_of_pos (mul_pos (by exact_mod_cast (show 0 < k + N0 + 1 by omega)) hkN0_pos)]
      have ht := hT_bound (k + N0)
      have hden : ((k + N0 : ℕ) : ℝ) ^ 2 ≤ ((k + N0 + 1 : ℕ) : ℝ) * ((k + N0 : ℕ) : ℝ) := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
        have hN00 : (0 : ℝ) ≤ (N0 : ℝ) := Nat.cast_nonneg _
        push_cast
        nlinarith
      have hnum_le : |Tsum A w (k + N0)| / (((k + N0 + 1 : ℕ) : ℝ) * ((k + N0 : ℕ) : ℝ)) ≤
          (M * Dabs) / (((k + N0 + 1 : ℕ) : ℝ) * ((k + N0 : ℕ) : ℝ)) := by gcongr
      have hden_le : (M * Dabs) / (((k + N0 + 1 : ℕ) : ℝ) * ((k + N0 : ℕ) : ℝ)) ≤
          (M * Dabs) / ((k + N0 : ℕ) : ℝ) ^ 2 := by
        have hmd : 0 ≤ M * Dabs := mul_nonneg hM_pos.le (tsum_nonneg fun _ => abs_nonneg _)
        have hpos1 : (0 : ℝ) < ((k + N0 : ℕ) : ℝ) ^ 2 := by positivity
        exact div_le_div_of_nonneg_left hmd hpos1 hden
      exact hnum_le.trans hden_le
    have hcw_le : M * CW / ((k + N0 + 1 : ℕ) : ℝ) ^ 2 ≤ M * CW / ((k + N0 : ℕ) : ℝ) ^ 2 := by
      have hmcw : 0 ≤ M * CW := mul_nonneg hM_pos.le hCW.le
      have hpos1 : (0 : ℝ) < ((k + N0 : ℕ) : ℝ) ^ 2 := by positivity
      have hden : ((k + N0 : ℕ) : ℝ) ^ 2 ≤ ((k + N0 + 1 : ℕ) : ℝ) ^ 2 := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
        have hN00 : (0 : ℝ) ≤ (N0 : ℝ) := Nat.cast_nonneg _
        push_cast
        nlinarith
      exact div_le_div_of_nonneg_left hmcw hpos1 hden
    have htri := abs_sub (δ (k + N0 + 1)) (Tsum A w (k + N0) / (((k + N0 + 1 : ℕ) : ℝ) * ((k + N0 : ℕ) : ℝ)))
    have hsum_eq : (M * CW + M * Dabs) / ((k + N0 : ℕ) : ℝ) ^ 2 =
        M * CW / ((k + N0 : ℕ) : ℝ) ^ 2 + M * Dabs / ((k + N0 : ℕ) : ℝ) ^ 2 := by ring
    linarith
  have hStilde_conv : ∃ L : ℝ, Tendsto (Stilde A w) atTop (nhds L) := by
    have hs_tel : Summable (fun n : ℕ => Stilde A w (n + 1) - Stilde A w n) :=
      hsum_diff.of_abs
    have ht := hs_tel.hasSum.tendsto_sum_nat
    have htel : ∀ N : ℕ, ∑ n ∈ Finset.range N, (Stilde A w (n + 1) - Stilde A w n) =
        Stilde A w N - Stilde A w 0 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    have ht2 := ht.congr htel
    have ht3 := ht2.add_const (Stilde A w 0)
    simp only [sub_add_cancel] at ht3
    exact ⟨(∑' n : ℕ, (Stilde A w (n + 1) - Stilde A w n)) + Stilde A w 0, ht3⟩
  rcases hStilde_conv with ⟨L, hL_tend⟩
  have hT_div_tend : Tendsto (fun n : ℕ => Tsum A w n / (n : ℝ)) atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ => (M * Dabs) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using hinv.neg) hinv ?_ ?_
    · intro n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have := (abs_le.mp (hT_bound n)).1
        have hn_pos : (0 : ℝ) < n := by positivity
        dsimp only
        rw [← neg_div, div_le_div_iff_of_pos_right hn_pos]
        linarith
    · intro n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have := (abs_le.mp (hT_bound n)).2
        have hn_pos : (0 : ℝ) < n := by positivity
        rw [div_le_div_iff_of_pos_right hn_pos]
        exact this
  have hS_tend : Tendsto (Ssum A w) atTop (nhds L) := by
    have hsub := hL_tend.sub hT_div_tend
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    simp [Stilde, hn0]
  have hL_pos : 0 < L := by
    have hq_sum := (hasSum_qKer hw).tendsto_sum_nat
    have h1w : (0 : ℝ) < (1 + w) * m := by
      have := (w_pos_lt_one hw).1
      positivity
    have hge : ∀ᶠ n in atTop, m * (∑ j ∈ Finset.range n, qKer w j) ≤ Ssum A w n := by
      filter_upwards [eventually_ge_atTop 1] with n _
      unfold Ssum
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j < n := Finset.mem_range.mp hj
      have hnj : 1 ≤ n - j := by omega
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hm_le (n - j) hnj) (qKer_pos hw j).le
    have ht_lo : Tendsto (fun n : ℕ => m * ∑ j ∈ Finset.range n, qKer w j) atTop (nhds (m * (1 + w))) :=
      hq_sum.const_mul m
    have hleL : m * (1 + w) ≤ L := by
      refine le_of_tendsto_of_tendsto ht_lo hS_tend ?_
      exact hge
    exact h1w.trans_le (by linarith)
  have hdiff_tend : Tendsto
      (fun n : ℕ => uSeq A w (n + 1) - ∑ k ∈ Finset.Icc 1 n, pKer w k * uSeq A w (n + 1 - k))
      atTop (nhds 0) := by
    have hs := (hS_tend.comp (tendsto_add_atTop_nat 1)).sub hS_tend
    rw [sub_self] at hs
    refine hs.congr fun n => ?_
    exact Ssum_sub_succ hw n
  let S_U : Set ℝ := {x : ℝ | ∀ᶠ n in atTop, uSeq A w n ≤ x}
  let S_I : Set ℝ := {x : ℝ | ∀ᶠ n in atTop, x ≤ uSeq A w n}
  have hS_U_ne : S_U.Nonempty := ⟨M, eventually_atTop.2 ⟨1, fun n hn => hu_le n hn⟩⟩
  have hS_I_ne : S_I.Nonempty := ⟨m, eventually_atTop.2 ⟨1, fun n hn => hm_le n hn⟩⟩
  have hS_U_bdd : BddBelow S_U := ⟨m, fun x hx => by
    rcases (hx.and (eventually_ge_atTop 1)).exists with ⟨n, hnx, hn1⟩
    exact (hm_le n hn1).trans hnx⟩
  have hS_I_bdd : BddAbove S_I := ⟨M, fun x hx => by
    rcases (hx.and (eventually_ge_atTop 1)).exists with ⟨n, hnx, hn1⟩
    exact hnx.trans (hu_le n hn1)⟩
  let U : ℝ := sInf S_U
  let I : ℝ := sSup S_I
  have hU_ev : ∀ η > 0, ∀ᶠ n in atTop, uSeq A w n < U + η := by
    intro η hη
    obtain ⟨x, hx_mem, hx_lt⟩ := exists_lt_of_csInf_lt hS_U_ne (by linarith : U < U + η / 2)
    filter_upwards [hx_mem] with n hn
    linarith
  have hU_freq : ∀ η > 0, ∃ᶠ n in atTop, U - η < uSeq A w n := by
    intro η hη
    by_contra hnot
    have hev : ∀ᶠ n in atTop, uSeq A w n ≤ U - η := by
      simpa [Filter.Frequently, not_lt] using hnot
    have hle : U ≤ U - η := csInf_le hS_U_bdd hev
    linarith
  have hI_ev : ∀ η > 0, ∀ᶠ n in atTop, I - η < uSeq A w n := by
    intro η hη
    obtain ⟨x, hx_mem, hx_gt⟩ := exists_lt_of_lt_csSup hS_I_ne (by linarith : I - η / 2 < I)
    filter_upwards [hx_mem] with n hn
    linarith
  have hI_freq : ∀ η > 0, ∃ᶠ n in atTop, uSeq A w n < I + η := by
    intro η hη
    by_contra hnot
    have hev : ∀ᶠ n in atTop, I + η ≤ uSeq A w n := by
      simpa [Filter.Frequently, not_lt] using hnot
    have hle : I + η ≤ I := le_csSup hS_I_bdd hev
    linarith
  have hI_le_U : I ≤ U := by
    by_contra hlt
    have hgap : 0 < I - U := by linarith [not_le.mp hlt]
    rcases ((hU_ev ((I - U) / 3) (by positivity)).and (hI_ev ((I - U) / 3) (by positivity))).exists with
      ⟨n, hn1, hn2⟩
    linarith
  have hu_abs_le : ∀ n : ℕ, |uSeq A w n| ≤ M := by
    intro n
    rcases n with _ | n
    · simp only [uSeq, ↓reduceIte, abs_zero]
      exact hM_pos.le
    · rw [abs_of_pos (uSeq_pos hA hw (by omega))]
      exact hu_le (n + 1) (by omega)
  have hU_le_L : (1 + w) * U ≤ L :=
    limsup_renewal_le hw (uSeq A w) M L U hM_pos.le hu_abs_le hdiff_tend hS_tend hU_ev hU_freq
  have hneg_diff : Tendsto
      (fun n : ℕ => (-uSeq A w (n + 1)) - ∑ k ∈ Finset.Icc 1 n, pKer w k * (-uSeq A w (n + 1 - k)))
      atTop (nhds 0) := by
    have hneg := hdiff_tend.neg
    rw [neg_zero] at hneg
    refine hneg.congr fun n => ?_
    simp only [mul_neg, Finset.sum_neg_distrib]
    ring
  have hneg_S : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, qKer w j * (-uSeq A w (n - j)))
      atTop (nhds (-L)) := by
    refine hS_tend.neg.congr fun n => ?_
    unfold Ssum
    simp only [mul_neg, Finset.sum_neg_distrib]
  have hnegU_ev : ∀ η > 0, ∀ᶠ n in atTop, -uSeq A w n < (-I) + η := by
    intro η hη
    filter_upwards [hI_ev η hη] with n hn
    linarith
  have hnegU_freq : ∀ η > 0, ∃ᶠ n in atTop, (-I) - η < -uSeq A w n := by
    intro η hη
    exact (hI_freq η hη).mono fun n hn => by linarith
  have hL_le_I : (1 + w) * (-I) ≤ -L :=
    limsup_renewal_le hw (fun n => -uSeq A w n) M (-L) (-I) hM_pos.le
      (fun n => by rw [abs_neg]; exact hu_abs_le n) hneg_diff hneg_S hnegU_ev hnegU_freq
  have hw_pos : 0 < 1 + w := by
    have := (w_pos_lt_one hw).1
    linarith
  have hIU_eq : I = L / (1 + w) ∧ U = L / (1 + w) := by
    have h1 : L ≤ (1 + w) * I := by linarith
    have h2 : (1 + w) * I ≤ (1 + w) * U := mul_le_mul_of_nonneg_left hI_le_U hw_pos.le
    have h3 : (1 + w) * I = L := by linarith
    have h4 : (1 + w) * U = L := by linarith
    have hI_eq : I = L / (1 + w) := mul_left_cancel₀ hw_pos.ne' (by rw [mul_div_cancel₀ _ hw_pos.ne']; exact h3)
    have hU_eq : U = L / (1 + w) := mul_left_cancel₀ hw_pos.ne' (by rw [mul_div_cancel₀ _ hw_pos.ne']; exact h4)
    exact ⟨hI_eq, hU_eq⟩
  let c : ℝ := L / (1 + w)
  have hc_pos : 0 < c := div_pos hL_pos hw_pos
  refine ⟨c, hc_pos, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev1 : ∀ᶠ n in atTop, c - ε < uSeq A w n := by
    dsimp [c]
    rw [← hIU_eq.1]
    exact hI_ev ε hε
  have hev2 : ∀ᶠ n in atTop, uSeq A w n < c + ε := by
    dsimp [c]
    rw [← hIU_eq.2]
    exact hU_ev ε hε
  rcases (hev1.and hev2).exists_forall_of_atTop with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(hN n hn).1], by linarith [(hN n hn).2]⟩

end OMA.P_oeis_a360578

theorem OMA.solution : type_of% @OMA.S_oeis_a360578.main := by
  refine ⟨OMA.P_oeis_a360578.exists_isSol, fun A hA w hw => ?_⟩
  obtain ⟨hwpos, _⟩ := OMA.P_oeis_a360578.w_pos_lt_one hw
  obtain ⟨c, hc_pos, hc_tend⟩ := OMA.P_oeis_a360578.tendsto_uSeq hA hw
  refine ⟨c, ?_⟩
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv : Filter.Tendsto (fun n : ℕ => OMA.P_oeis_a360578.uSeq A w n / c)
        Filter.atTop (nhds (c / c)) := hc_tend.div_const c
    rw [div_self hc_pos.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hrp_ne : (n : ℝ) ^ (2 * (2 * w - 1 + 1 / (1 + w))) ≠ 0 :=
      (Real.rpow_pos_of_pos hn_pos _).ne'
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := by positivity
    have hw_ne : w ^ n ≠ 0 := (pow_pos hwpos n).ne'
    simp only [Pi.div_apply, OMA.P_oeis_a360578.uSeq, OMA.P_oeis_a360578.aR,
      OMA.P_oeis_a360578.alphaW, hn0, ↓reduceIte]
    field_simp [hc_pos.ne', hfac_ne, hrp_ne, hw_ne]
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hrp_pos : 0 < (n : ℝ) ^ (2 * (2 * w - 1 + 1 / (1 + w))) :=
      Real.rpow_pos_of_pos hn_pos _
    have hfac_pos : (0 : ℝ) < n.factorial := by positivity
    have hw_pos : 0 < w ^ n := pow_pos hwpos n
    positivity
