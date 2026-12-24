import OMAReductions.R_oeis_a269043_R1

-- Reduction oeis-a269043.R1.H2.R1 of step oeis-a269043.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a269043_R1_H2_R1

open OMA.S_oeis_a269043

private lemma dusartLogCorrection_le (u : ℝ) (hu : 0 < u) :
    (Real.log u - 2) / u ≤ Real.exp (-3) := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hu (Real.exp_pos 3))
  rw [Real.log_div hu.ne' (Real.exp_ne_zero 3), Real.log_exp] at hlog
  rw [div_le_iff₀ hu, Real.exp_neg, inv_mul_eq_div]
  linarith only [hlog]

private lemma dusartExpNegThree_lt : Real.exp (-3) < 1 / 20 := by
  have he : (543 / 200 : ℝ) < Real.exp 1 :=
    lt_trans (by norm_num) Real.exp_one_gt_d9
  have h₃ : 20 < Real.exp 3 := by
    calc
      (20 : ℝ) < (543 / 200 : ℝ) ^ 3 := by norm_num
      _ < Real.exp 1 ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by decide)
      _ = Real.exp 3 := by simp [← Real.exp_nat_mul]
  rw [Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) h₃

/-- The real-variable consequence of the two estimates in Dusart, Propositions 6.6 and 6.7. -/
private lemma primeApprox_bounds_of_dusart (x p : ℝ) (hx : 688383 ≤ x)
    (hlower : x * (Real.log x + Real.log (Real.log x) - 1 +
      (Real.log (Real.log x) - 21 / 10) / Real.log x) ≤ p)
    (hupper : p ≤ x * (Real.log x + Real.log (Real.log x) - 1 +
      (Real.log (Real.log x) - 2) / Real.log x)) :
    let primeApprox := fun x : ℝ => x * (Real.log x + Real.log (Real.log x) - 1)
    primeApprox x ≤ p ∧ p ≤ primeApprox x + x / 20 := by
  intro primeApprox
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hlog_nine : 9 < Real.log x := by
    apply (Real.lt_log_iff_exp_lt hx_pos).2
    calc
      Real.exp 9 = Real.exp 1 ^ 9 := by simp [← Real.exp_nat_mul]
      _ < (3 : ℝ) ^ 9 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide)
      _ ≤ (688383 : ℝ) := by norm_num
      _ ≤ x := hx
  have hlog_pos : 0 < Real.log x := lt_trans (by norm_num) hlog_nine
  have hloglog : (21 / 10 : ℝ) ≤ Real.log (Real.log x) := by
    calc
      (21 / 10 : ℝ) ≤ Real.log 9 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
        norm_num
        linarith only [Real.log_three_gt_d9]
      _ ≤ Real.log (Real.log x) := Real.log_le_log (by norm_num) hlog_nine.le
  have hcorr_nonneg : 0 ≤ (Real.log (Real.log x) - 21 / 10) / Real.log x :=
    div_nonneg (sub_nonneg.mpr hloglog) hlog_pos.le
  have hcorr_le : (Real.log (Real.log x) - 2) / Real.log x ≤ 1 / 20 :=
    (dusartLogCorrection_le (Real.log x) hlog_pos).trans dusartExpNegThree_lt.le
  constructor
  · unfold primeApprox
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hcorr_nonneg) hx_pos.le).trans hlower
  · calc
      p ≤ x * (Real.log x + Real.log (Real.log x) - 1 +
        (Real.log (Real.log x) - 2) / Real.log x) := hupper
      _ ≤ x * (Real.log x + Real.log (Real.log x) - 1 + 1 / 20) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hcorr_le _) hx_pos.le
      _ = primeApprox x + x / 20 := by unfold primeApprox; ring

private theorem primeApprox_hasDerivAt {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun x : ℝ => x * (Real.log x + Real.log (Real.log x) - 1)) (Real.log x + Real.log (Real.log x) + (Real.log x)⁻¹) x := by
  have hx0 : x ≠ 0 := by linarith
  have hl0 := (Real.log_pos hx).ne'
  have hl := Real.hasDerivAt_log hx0
  convert (hasDerivAt_id x).mul ((hl.add (hl.log hl0)).sub_const 1) using 1 <;>
    first
    | rfl
    | simp only [Pi.add_apply, id_eq]
      field_simp
      ring

private theorem primeApproxSlope_hasDerivAt {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun y : ℝ => Real.log y + Real.log (Real.log y) + (Real.log y)⁻¹)
      ((1 + (Real.log x)⁻¹ - ((Real.log x)⁻¹)^2) / x) x := by
  have hx0 : x ≠ 0 := by linarith
  have hl0 := (Real.log_pos hx).ne'
  have hl := Real.hasDerivAt_log hx0
  convert (hl.add (hl.log hl0)).add (hl.inv hl0) using 1 <;>
    first
    | rfl
    | field_simp
      ring

private theorem primeApprox_spread (n t : ℝ) (hn : 1000000 ≤ n) (ht : 0 ≤ t)
    (ht' : t ≤ n / 4) :
    let primeApprox := fun x : ℝ => x * (Real.log x + Real.log (Real.log x) - 1)
    2 * primeApprox n ≤ primeApprox (n + t) + primeApprox (n - t) ∧
    primeApprox (n + t) + primeApprox (n - t) ≤ 2 * primeApprox n + n / 10 := by
  intro primeApprox
  let D := Set.Icc (3 * n / 4) (5 * n / 4)
  let C : ℝ := (3 / 2) / n
  let slope (x : ℝ) := Real.log x + Real.log (Real.log x) + (Real.log x)⁻¹
  let curvature (x : ℝ) := (1 + (Real.log x)⁻¹ - ((Real.log x)⁻¹)^2) / x
  have hn0 : 0 < n := by linarith
  have hC : 0 ≤ C := by positivity
  have hx1 (x : ℝ) (hx : x ∈ D) : 1 < x := by
    have := hx.1
    linarith
  have hlog (x : ℝ) (hx : x ∈ D) : 8 ≤ Real.log x := by
    have hlog3 : 1 ≤ Real.log 3 := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) Real.exp_one_lt_three.le
    have hpow : (3 : ℝ)^8 ≤ x := by
      have := hx.1
      norm_num
      linarith
    have h := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at h
    norm_num at h
    linarith
  have hcurvature (x : ℝ) (hx : x ∈ D) : 0 ≤ curvature x ∧ curvature x ≤ C := by
    have hx0 : 0 < x := by linarith [hx1 x hx]
    have hl := hlog x hx
    have hl0 : 0 < Real.log x := by linarith
    have hu0 : 0 ≤ (Real.log x)⁻¹ := by positivity
    have hu : (Real.log x)⁻¹ ≤ 1 / 8 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hl0 (by norm_num : (0 : ℝ) < 8)]
      linarith
    have husq : ((Real.log x)⁻¹)^2 ≤ (Real.log x)⁻¹ := by
      have h := mul_nonneg hu0 (show 0 ≤ 1 - (Real.log x)⁻¹ by linarith)
      nlinarith
    change 0 ≤ (1 + (Real.log x)⁻¹ - ((Real.log x)⁻¹)^2) / x ∧
      (1 + (Real.log x)⁻¹ - ((Real.log x)⁻¹)^2) / x ≤ (3 / 2) / n
    constructor
    · exact div_nonneg (by linarith) hx0.le
    · calc
        _ ≤ (9 / 8) / x := by
          apply div_le_div_of_nonneg_right _ hx0.le
          linarith [sq_nonneg ((Real.log x)⁻¹)]
        _ ≤ _ := by
          rw [div_le_div_iff₀ hx0 hn0]
          linarith [hx.1]
  have hf (x : ℝ) (hx : x ∈ D) : HasDerivAt primeApprox (slope x) x :=
    primeApprox_hasDerivAt (hx1 x hx)
  have hf' (x : ℝ) (hx : x ∈ D) : HasDerivAt slope (curvature x) x :=
    primeApproxSlope_hasDerivAt (hx1 x hx)
  have hconvex : ConvexOn ℝ D primeApprox :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (hf' x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (hcurvature x (interior_subset hx)).1)
  -- Subtracting the quadratic with curvature C bounds the midpoint remainder.
  let g (x : ℝ) := primeApprox x - C / 2 * (x - n)^2
  have hg (x : ℝ) (hx : x ∈ D) : HasDerivAt g (slope x - C * (x - n)) x := by
    convert (hf x hx).sub ((((hasDerivAt_id x).sub_const n).pow 2).const_mul (C / 2)) using 1 <;>
      first
      | rfl
      | simp only [id_eq]
        ring
  have hg' (x : ℝ) (hx : x ∈ D) :
      HasDerivAt (fun y => slope y - C * (y - n)) (curvature x - C) x := by
    convert (hf' x hx).sub (((hasDerivAt_id x).sub_const n).const_mul C) using 1 <;>
      first | rfl | ring
  have hconcave : ConcaveOn ℝ D g :=
    concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (fun x hx => (hg x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hg x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (hg' x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => sub_nonpos.mpr (hcurvature x (interior_subset hx)).2)
  have hp : n + t ∈ D := ⟨by linarith, by linarith⟩
  have hm : n - t ∈ D := ⟨by linarith, by linarith⟩
  have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid : (1 / 2 : ℝ) • (n + t) + (1 / 2 : ℝ) • (n - t) = n := by
    rw [smul_eq_mul, smul_eq_mul]
    ring
  have hlo := hconvex.2 hp hm hhalf hhalf hsum
  rw [hmid, smul_eq_mul, smul_eq_mul] at hlo
  have hhi := hconcave.2 hp hm hhalf hhalf hsum
  rw [hmid, smul_eq_mul, smul_eq_mul] at hhi
  dsimp only [g] at hhi
  have hrem : primeApprox (n + t) + primeApprox (n - t) ≤ 2 * primeApprox n + C * t^2 := by
    ring_nf at hhi ⊢
    linarith
  have ht2 : t^2 ≤ (n / 4)^2 := by gcongr
  have hbound : C * t^2 ≤ 3 * n / 32 := calc
    _ ≤ C * (n / 4)^2 := mul_le_mul_of_nonneg_left ht2 hC
    _ = _ := by
      dsimp [C]
      field_simp
      ring
  exact ⟨by linarith, by linarith⟩

private theorem collision_of_envelopes (f : ℝ → ℝ) (n : ℕ) (hn : 1000000 ≤ n)
    (hp : ∀ m : ℕ, 688383 ≤ m → f m ≤ (prime m : ℝ) ∧ (prime m : ℝ) ≤ f m + m / 20)
    (hspread : ∀ t : ℝ, 0 ≤ t → t ≤ (n : ℝ) / 4 →
      2 * f n ≤ f (n+t) + f (n-t) ∧ f (n+t) + f (n-t) ≤ 2 * f n + n / 10) :
    ∃ k l : ℕ, 1 ≤ k ∧ k < l ∧ l < n ∧ prime (n+k) + prime (n-k) = prime (n+l) + prime (n-l) := by
  let s := fun k : ℕ => prime (n+k) + prime (n-k)
  let a := ⌈2 * f n⌉₊
  have maps : Set.MapsTo s (Finset.Icc 1 (n/4) : Finset ℕ) (Finset.Icc a (a+n/5)) := by
    intro k hk
    obtain ⟨_, hk⟩ := Finset.mem_Icc.mp hk
    have km : k ≤ n := by omega
    have four : 4*k ≤ n := by omega
    have four' : (4 : ℝ)*k ≤ n := by exact_mod_cast four
    obtain ⟨lower, upper⟩ := hspread k (by positivity) (by linarith)
    obtain ⟨lp, up⟩ := hp (n+k) (by omega)
    obtain ⟨lm, um⟩ := hp (n-k) (by omega)
    rw [Nat.cast_add] at lp up
    rw [Nat.cast_sub km] at lm um
    have lower' : 2 * f n ≤ (s k : ℝ) := by dsimp [s]; push_cast; linarith
    have upper' : (s k : ℝ) ≤ 2 * f n + n / 5 := by dsimp [s]; push_cast; linarith
    refine Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr lower', ?_⟩
    have ha : 2 * f n ≤ (a : ℝ) := Nat.le_ceil _
    have five : (5 : ℝ) * s k ≤ 5 * a + n := by linarith
    have five' : 5 * s k ≤ 5 * a + n := by exact_mod_cast five
    omega
  have small : (Finset.Icc a (a+n/5)).card < (Finset.Icc 1 (n/4)).card := by simp only [Nat.card_Icc]; omega
  obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to small maps
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
  obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, hi₁, h, by omega, he⟩
  · exact ⟨j, i, hj₁, h, by omega, he.symm⟩

/-- The remaining finite interval. Only the first 51 offsets are needed. -/
def H1 : Prop := ∀ n : ℕ, 5000 < n → n < 1000000 →
  ∃ k l : ℕ, 1 ≤ k ∧ k < l ∧ l ≤ 51 ∧
    prime (n+k) + prime (n-k) = prime (n+l) + prime (n-l)

/-- Dusart, *Estimates of some functions over primes without R.H.*, Proposition 6.7,
restricted to the indices needed here. The source proves the lower bound from index 3. -/
def H2 : Prop := ∀ m : ℕ, 688383 ≤ m →
  (m : ℝ) * (Real.log m + Real.log (Real.log m) - 1 +
    (Real.log (Real.log m) - 21 / 10) / Real.log m) ≤ (prime m : ℝ)

/-- The companion upper bound is Proposition 6.6, https://arxiv.org/abs/1002.0442. -/
def H3 : Prop := ∀ m : ℕ, 688383 ≤ m →
  (prime m : ℝ) ≤ (m : ℝ) * (Real.log m + Real.log (Real.log m) - 1 +
    (Real.log (Real.log m) - 2) / Real.log m)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a269043_R1.H2 := by
  intro hfin hlo hup n hn
  by_cases h : n < 1000000
  · obtain ⟨k, l, hk, hkl, hl, he⟩ := hfin n hn h
    exact ⟨k, l, hk, hkl, by omega, he⟩
  · have hn' : 1000000 ≤ n := by omega
    apply collision_of_envelopes (fun x => x * (Real.log x + Real.log (Real.log x) - 1)) n hn'
    · intro m hm
      exact primeApprox_bounds_of_dusart m (prime m) (by exact_mod_cast hm) (hlo m hm) (hup m hm)
    · intro t ht ht'
      exact primeApprox_spread n t (by exact_mod_cast hn') ht ht'

end OMA.R_oeis_a269043_R1_H2_R1
