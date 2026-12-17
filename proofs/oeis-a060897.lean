import OMAStatements.S_oeis_a060897

/-!
# A060897: no formula of the A060900 (Gessel) shape

We refute `OMA.S_oeis_a060897.main`: there are no polynomials `P Q R S` over `ℚ` with
`a(2n) Q(n) = a(2n-1) P(n)` (n ≥ 1) and `a(2n+1) S(n) = a(2n) R(n)` (n ≥ 0), `Q, S` nonvanishing.

Outline.
* Combinatorics.  With `NW A m p` the number of walks of length `m` inside a region `A` ending at `p`,
  the operator `f ↦ f(m) - Σ_{j ≥ 1} c(j) f(m-j)` (`c` = first-quadrant excursions) maps the
  two-quadrant counts at a first-quadrant point to the first-quadrant counts (`L_id`).  Summing gives
  `a(2n) = 2 q(2n) + Σ_{k=1}^{n-1} c(2k) a(2n-2k)` with `q(2n) = C(2n,n) C(2n+1,n)` and
  `c(2k) = Cat(k) Cat(k+1)`, both from the reflection principle (`NW_Q1_eq_Refl`).
* Analysis.  With `W` the Wallis products, `a(2n)/16^n = 2 Σ_j d(j) qt(n-j)` where `d` is the renewal
  sequence of `ct k = c(2k)/16^k`.  Telescoping sums give `Σ ct = 8 - 64/(3π)` and
  `Σ k ct = 80/(3π) - 8`, and `f(n) = n a(2n)/16^n` satisfies `f(n) = L (1 + μ/n + o(1/n))` with
  `μ = (40 - 12π)/(32 - 9π) - 3/4`, which is irrational.
* If the formula existed, `f(n+1)/f(n)` would be a rational function with rational coefficients,
  which forces `μ ∈ ℚ` (`second_order_rational`).  Contradiction.
-/

noncomputable section

section PartA1

open Real Finset Filter Topology


namespace A060897

/-- Wallis partial products `W k = ∏_{i=1}^{k} 4i²/(4i²-1)`. -/
abbrev W : ℕ → ℝ := Real.Wallis.W

lemma W_zero : W 0 = 1 := by simp [W, Real.Wallis.W]

lemma W_pos (k : ℕ) : 0 < W k := Real.Wallis.W_pos k

lemma W_succ' (k : ℕ) :
    W (k + 1) = W k * ((2 * (k : ℝ) + 2) ^ 2 / ((2 * k + 1) * (2 * k + 3))) := by
  rw [W, Real.Wallis.W_succ]
  congr 1
  have h1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have h3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
  field_simp

lemma W_tendsto : Tendsto W atTop (𝓝 (π / 2)) := Real.Wallis.tendsto_W_nhds_pi_div_two

lemma W_ge_one (k : ℕ) : 1 ≤ W k := by
  induction k with
  | zero => simp [W_zero]
  | succ k ih =>
    rw [W_succ']
    have h : (1 : ℝ) ≤ (2 * (k : ℝ) + 2) ^ 2 / ((2 * k + 1) * (2 * k + 3)) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith

/-- `u n = 1/(4n+2)`. -/
def u (n : ℕ) : ℝ := 1 / (4 * (n : ℝ) + 2)

lemma u_pos (n : ℕ) : 0 < u n := by unfold u; positivity

lemma u_tendsto : Tendsto u atTop (𝓝 0) := by
  unfold u
  have : Tendsto (fun n : ℕ => 4 * (n : ℝ) + 2) atTop atTop := by
    apply tendsto_atTop_add_const_right
    exact Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  have h2 := this.inv_tendsto_atTop
  refine h2.congr' (Eventually.of_forall fun n => ?_)
  simp [one_div]

lemma W_lower (n : ℕ) : W n * (1 + u n) ≤ π / 2 := by
  have hmono : Monotone (fun n => W n * (1 + u n)) := by
    apply monotone_nat_of_le_succ
    intro k
    simp only [W_succ', u]
    have hW := W_pos k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hW.le
    have e : (2 * (k : ℝ) + 2) ^ 2 / ((2 * k + 1) * (2 * k + 3)) * (1 + 1 / (4 * ((k : ℝ) + 1) + 2))
        - (1 + 1 / (4 * (k : ℝ) + 2)) = 1 / (2 * (2 * k + 1) * (2 * k + 3) ^ 2) := by
      field_simp; ring
    have : 0 ≤ 1 / (2 * (2 * (k : ℝ) + 1) * (2 * k + 3) ^ 2) := by positivity
    linarith
  have hlim : Tendsto (fun n => W n * (1 + u n)) atTop (𝓝 (π / 2)) := by
    have := W_tendsto.mul ((tendsto_const_nhds (x := (1 : ℝ))).add u_tendsto)
    simpa using this
  exact hmono.ge_of_tendsto hlim n

lemma W_upper (n : ℕ) : π / 2 ≤ W n * (1 + u n + u n ^ 2) := by
  have hanti : Antitone (fun n => W n * (1 + u n + u n ^ 2)) := by
    apply antitone_nat_of_succ_le
    intro k
    simp only [W_succ', u]
    have hW := W_pos k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hW.le
    have e : (1 + 1 / (4 * (k : ℝ) + 2) + (1 / (4 * (k : ℝ) + 2)) ^ 2)
        - (2 * (k : ℝ) + 2) ^ 2 / ((2 * k + 1) * (2 * k + 3)) *
          (1 + 1 / (4 * ((k : ℝ) + 1) + 2) + (1 / (4 * ((k : ℝ) + 1) + 2)) ^ 2)
        = (8 * (k : ℝ) ^ 2 + 22 * k + 17) / (4 * (2 * k + 1) ^ 2 * (2 * k + 3) ^ 3) := by
      field_simp; ring
    have : 0 ≤ (8 * (k : ℝ) ^ 2 + 22 * k + 17) / (4 * (2 * k + 1) ^ 2 * (2 * k + 3) ^ 3) := by
      positivity
    linarith
  have hlim : Tendsto (fun n => W n * (1 + u n + u n ^ 2)) atTop (𝓝 (π / 2)) := by
    have := W_tendsto.mul (((tendsto_const_nhds (x := (1 : ℝ))).add u_tendsto).add
      (u_tendsto.pow 2))
    simpa using this
  exact hanti.le_of_tendsto hlim n

/-- `qt n = q(2n)/16^n`, with `q` the number of first-quadrant walks. -/
def qt (n : ℕ) : ℝ := 1 / (((n : ℝ) + 1) * W n)

/-- `ct k = c(2k)/16^k`, with `c` the number of first-quadrant excursions. -/
def ct (k : ℕ) : ℝ := 2 / (((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) * W k)

lemma ct_nonneg (k : ℕ) : 0 ≤ ct k := by
  unfold ct; have := W_pos k; positivity

lemma ct_zero : ct 0 = 1 := by simp [ct, W_zero]

lemma ct_le (k : ℕ) (hk : 1 ≤ k) : ct k ≤ 2 / (k : ℝ) ^ 3 := by
  unfold ct
  have hW := W_ge_one k
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by have := W_pos k; positivity) (by positivity)]
  have h1 : (k : ℝ) ^ 3 ≤ ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) := by nlinarith
  have h2 : ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) ≤ ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) * W k := by
    have : 0 ≤ ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) := by positivity
    nlinarith
  nlinarith

lemma qt_approx (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ qt n - 2 / π * (1 / n - 3 / (4 * (n : ℝ) ^ 2)) ∧
    qt n - 2 / π * (1 / n - 3 / (4 * (n : ℝ) ^ 2)) ≤ 1 / (n : ℝ) ^ 3 := by
  have hW := W_pos n
  have hlo := W_lower n
  have hhi := W_upper n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hpi := Real.pi_gt_three
  have hu := u_pos n
  have hqt : qt n = (1 / W n) / ((n : ℝ) + 1) := by unfold qt; rw [div_div, mul_comm]
  have hi1 : 2 / π * (1 + u n) ≤ 1 / W n := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hW]; nlinarith
  have hi2 : 1 / W n ≤ 2 / π * (1 + u n + u n ^ 2) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hW (by positivity)]; nlinarith
  have hq1 : 2 / π * (1 + u n) / ((n : ℝ) + 1) ≤ qt n := by
    rw [hqt]; exact div_le_div_of_nonneg_right hi1 (by positivity)
  have hq2 : qt n ≤ 2 / π * (1 + u n + u n ^ 2) / ((n : ℝ) + 1) := by
    rw [hqt]; exact div_le_div_of_nonneg_right hi2 (by positivity)
  have hudef : u n = 1 / (4 * (n : ℝ) + 2) := rfl
  have e3 : (1 + u n) / ((n : ℝ) + 1) - (1 / n - 3 / (4 * (n : ℝ) ^ 2))
      = (5 * (n : ℝ) + 3) / (4 * n ^ 2 * (n + 1) * (2 * n + 1)) := by
    rw [hudef]; field_simp; ring
  have e4 : 1 / (n : ℝ) ^ 3 - ((1 + u n + u n ^ 2) / ((n : ℝ) + 1) - (1 / n - 3 / (4 * (n : ℝ) ^ 2)))
      = (5 * (n : ℝ) ^ 3 + 21 * n ^ 2 + 17 * n + 4) / (4 * n ^ 3 * (n + 1) * (2 * n + 1) ^ 2) := by
    rw [hudef]; field_simp; ring
  have p3 : 0 ≤ (5 * (n : ℝ) + 3) / (4 * n ^ 2 * (n + 1) * (2 * n + 1)) := by positivity
  have p4 : 0 ≤ (5 * (n : ℝ) ^ 3 + 21 * n ^ 2 + 17 * n + 4) / (4 * n ^ 3 * (n + 1) * (2 * n + 1) ^ 2) := by
    positivity
  have h2pi : 2 / π ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h2pi0 : 0 ≤ 2 / π := by positivity
  constructor
  · have : 2 / π * (1 / n - 3 / (4 * (n : ℝ) ^ 2)) ≤ 2 / π * (1 + u n) / ((n : ℝ) + 1) := by
      rw [mul_div_assoc]; apply mul_le_mul_of_nonneg_left _ h2pi0; linarith
    linarith
  · have hd : 0 ≤ (1 + u n + u n ^ 2) / ((n : ℝ) + 1) - (1 / n - 3 / (4 * (n : ℝ) ^ 2)) := by
      have : (1 + u n) / ((n : ℝ) + 1) ≤ (1 + u n + u n ^ 2) / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      linarith
    have : 2 / π * (1 + u n + u n ^ 2) / ((n : ℝ) + 1) - 2 / π * (1 / n - 3 / (4 * (n : ℝ) ^ 2))
        ≤ 1 / (n : ℝ) ^ 3 := by
      have e : 2 / π * (1 + u n + u n ^ 2) / ((n : ℝ) + 1) - 2 / π * (1 / n - 3 / (4 * (n : ℝ) ^ 2))
          = 2 / π * ((1 + u n + u n ^ 2) / ((n : ℝ) + 1) - (1 / n - 3 / (4 * (n : ℝ) ^ 2))) := by ring
      rw [e]
      nlinarith
    linarith

lemma ct_sum (N : ℕ) :
    ∑ k ∈ range N, ct k = 8 - 8 * (4 * (N : ℝ) + 3) / (3 * ((N : ℝ) + 1) * W N) := by
  induction N with
  | zero => simp [W_zero]
  | succ N ih =>
    rw [sum_range_succ, ih, W_succ']
    unfold ct
    have hW := W_pos N
    push_cast
    field_simp
    ring

lemma kct_sum (N : ℕ) :
    ∑ k ∈ range N, (k : ℝ) * ct k = 8 * (5 * (N : ℝ) + 3) / (3 * ((N : ℝ) + 1) * W N) - 8 := by
  induction N with
  | zero => simp [W_zero]
  | succ N ih =>
    rw [sum_range_succ, ih, W_succ']
    unfold ct
    have hW := W_pos N
    push_cast
    field_simp
    ring

end A060897

end PartA1

section PartA2

open Real Finset Filter Topology


namespace A060897

/-- `s0 = Σ_{k ≥ 1} ct k = C(1/16) - 1`. -/
def s0 : ℝ := 7 - 64 / (3 * π)
/-- `C1 = Σ_{k ≥ 1} k ct k`. -/
def C1 : ℝ := 80 / (3 * π) - 8

lemma s0_pos : 0 < s0 := by
  unfold s0
  have := Real.pi_gt_d2
  rw [sub_pos, div_lt_iff₀ (by positivity)]; linarith

lemma s0_lt_one : s0 < 1 := by
  unfold s0
  have := Real.pi_lt_d2
  have hp := Real.pi_pos
  rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ (by positivity)]; linarith

lemma C1_pos : 0 < C1 := by
  unfold C1
  have := Real.pi_lt_d2
  have hp := Real.pi_pos
  rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith

lemma W_shift_tendsto : Tendsto (fun N : ℕ => W (N + 1)) atTop (𝓝 (π / 2)) :=
  W_tendsto.comp (tendsto_add_atTop_nat 1)

lemma ratfun_tendsto (a b : ℝ) :
    Tendsto (fun N : ℕ => (a * ((N : ℝ) + 1) + b) / ((N : ℝ) + 2)) atTop (𝓝 a) := by
  have h : ∀ N : ℕ, (a * ((N : ℝ) + 1) + b) / ((N : ℝ) + 2) = a + (b - a) * (1 / ((N : ℝ) + 2)) := by
    intro N; field_simp; ring
  simp_rw [h]
  have h0 : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 2)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr (fun N => ?_)
    simp only [Function.comp, Nat.cast_add, Nat.cast_one]; ring_nf
  have := (tendsto_const_nhds (x := a)).add (h0.const_mul (b - a))
  rw [mul_zero, add_zero] at this
  exact this

lemma ct_shift_sum (N : ℕ) : ∑ k ∈ range N, ct (k + 1) =
    7 - 8 * (4 * ((N : ℝ) + 1) + 3) / (3 * ((N : ℝ) + 2) * W (N + 1)) := by
  have h := ct_sum (N + 1)
  rw [sum_range_succ', ct_zero] at h
  push_cast at h
  have e : (N : ℝ) + 1 + 1 = N + 2 := by ring
  rw [e] at h
  linarith

lemma kct_shift_sum (N : ℕ) : ∑ k ∈ range N, ((k : ℝ) + 1) * ct (k + 1) =
    8 * (5 * ((N : ℝ) + 1) + 3) / (3 * ((N : ℝ) + 2) * W (N + 1)) - 8 := by
  have h := kct_sum (N + 1)
  rw [sum_range_succ'] at h
  push_cast at h
  have e : (N : ℝ) + 1 + 1 = N + 2 := by ring
  rw [e] at h
  simpa using h

lemma ct_hasSum : HasSum (fun k => ct (k + 1)) s0 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => ct_nonneg _)]
  simp_rw [ct_shift_sum]
  have h1 : Tendsto (fun N : ℕ => (4 * ((N : ℝ) + 1) + 3) / ((N : ℝ) + 2)) atTop (𝓝 4) :=
    ratfun_tendsto 4 3
  have h2 : Tendsto (fun N : ℕ => 8 / 3 * ((4 * ((N : ℝ) + 1) + 3) / ((N : ℝ) + 2)) / W (N + 1))
      atTop (𝓝 (8 / 3 * 4 / (π / 2))) :=
    (h1.const_mul (8 / 3)).div W_shift_tendsto (by positivity)
  have e : ∀ N : ℕ, 8 * (4 * ((N : ℝ) + 1) + 3) / (3 * ((N : ℝ) + 2) * W (N + 1))
      = 8 / 3 * ((4 * ((N : ℝ) + 1) + 3) / ((N : ℝ) + 2)) / W (N + 1) := by
    intro N; have := W_pos (N + 1); field_simp
  simp_rw [e]
  have : s0 = 7 - 8 / 3 * 4 / (π / 2) := by unfold s0; field_simp; ring
  rw [this]
  exact (tendsto_const_nhds).sub h2

lemma kct_hasSum : HasSum (fun k : ℕ => ((k : ℝ) + 1) * ct (k + 1)) C1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => mul_nonneg (by positivity) (ct_nonneg _))]
  simp_rw [kct_shift_sum]
  have h1 : Tendsto (fun N : ℕ => (5 * ((N : ℝ) + 1) + 3) / ((N : ℝ) + 2)) atTop (𝓝 5) :=
    ratfun_tendsto 5 3
  have h2 : Tendsto (fun N : ℕ => 8 / 3 * ((5 * ((N : ℝ) + 1) + 3) / ((N : ℝ) + 2)) / W (N + 1))
      atTop (𝓝 (8 / 3 * 5 / (π / 2))) :=
    (h1.const_mul (8 / 3)).div W_shift_tendsto (by positivity)
  have e : ∀ N : ℕ, 8 * (5 * ((N : ℝ) + 1) + 3) / (3 * ((N : ℝ) + 2) * W (N + 1))
      = 8 / 3 * ((5 * ((N : ℝ) + 1) + 3) / ((N : ℝ) + 2)) / W (N + 1) := by
    intro N; have := W_pos (N + 1); field_simp
  simp_rw [e]
  have : C1 = 8 / 3 * 5 / (π / 2) - 8 := by unfold C1; field_simp; ring
  rw [this]
  exact h2.sub tendsto_const_nhds

/-- `S' m = Σ_{k=1}^{m} ct k`. -/
def Sp (m : ℕ) : ℝ := ∑ k ∈ range m, ct (k + 1)

lemma Sp_le (m : ℕ) : Sp m ≤ s0 :=
  sum_le_hasSum (range m) (fun k _ => ct_nonneg _) ct_hasSum

lemma Sp_nonneg (m : ℕ) : 0 ≤ Sp m := sum_nonneg (fun k _ => ct_nonneg _)

lemma Sp_tendsto : Tendsto Sp atTop (𝓝 s0) :=
  HasSum.tendsto_sum_nat (f := fun k : ℕ => ct (k + 1)) ct_hasSum

lemma kSp_le (m : ℕ) : ∑ k ∈ range m, ((k : ℝ) + 1) * ct (k + 1) ≤ C1 :=
  sum_le_hasSum (range m) (fun k _ => mul_nonneg (by positivity) (ct_nonneg _)) kct_hasSum

/-- sums of `ct (j - i)` over `i < j` are at most `s0`. -/
lemma sum_ct_refl_le (j : ℕ) (T : Finset ℕ) (hT : T ⊆ range j) :
    ∑ i ∈ T, ct (j - i) ≤ s0 := by
  calc ∑ i ∈ T, ct (j - i) ≤ ∑ i ∈ range j, ct (j - i) :=
        sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => ct_nonneg _)
    _ = ∑ k ∈ range j, ct (k + 1) := by
        rw [← sum_range_reflect]
        apply sum_congr rfl; intro k hk; rw [mem_range] at hk; congr 1; omega
    _ ≤ s0 := Sp_le j

lemma sum_kct_refl_le (j : ℕ) (T : Finset ℕ) (hT : T ⊆ range j) :
    ∑ i ∈ T, ((j : ℝ) - i) * ct (j - i) ≤ C1 := by
  calc ∑ i ∈ T, ((j : ℝ) - i) * ct (j - i) ≤ ∑ i ∈ range j, ((j : ℝ) - i) * ct (j - i) := by
        apply sum_le_sum_of_subset_of_nonneg hT
        intro i hi _
        have : i < j := mem_range.mp hi
        apply mul_nonneg _ (ct_nonneg _)
        have : (i : ℝ) < j := by exact_mod_cast this
        linarith
    _ = ∑ k ∈ range j, ((k : ℝ) + 1) * ct (k + 1) := by
        rw [← sum_range_reflect]
        apply sum_congr rfl; intro k hk; rw [mem_range] at hk
        have e : j - (j - 1 - k) = k + 1 := by omega
        rw [e]
        have : ((j - 1 - k : ℕ) : ℝ) = (j : ℝ) - 1 - k := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
        rw [this]; ring
    _ ≤ C1 := kSp_le j

/-- The renewal identity for partial sums. -/
lemma renewal_partial (e g : ℕ → ℝ)
    (hrec : ∀ j, e j = g j + ∑ i ∈ range j, ct (j - i) * e i) (N : ℕ) :
    ∑ j ∈ range N, e j = ∑ j ∈ range N, g j + ∑ i ∈ range N, e i * Sp (N - 1 - i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, hrec N, sum_range_succ g, sum_range_succ (fun i => e i * Sp (N + 1 - 1 - i))]
    have h : ∀ i ∈ range N, e i * Sp (N + 1 - 1 - i) = e i * Sp (N - 1 - i) + ct (N - i) * e i := by
      intro i hi
      rw [mem_range] at hi
      have e1 : N + 1 - 1 - i = (N - 1 - i) + 1 := by omega
      rw [e1, Sp, sum_range_succ, ← Sp]
      have e2 : N - 1 - i + 1 = N - i := by omega
      rw [e2]; ring
    rw [sum_congr rfl h, sum_add_distrib]
    simp [Sp]
    ring

lemma renewal_hasSum (e g : ℕ → ℝ) (he : ∀ j, 0 ≤ e j) (hg : ∀ j, 0 ≤ g j) (G : ℝ)
    (hG : HasSum g G) (hrec : ∀ j, e j = g j + ∑ i ∈ range j, ct (j - i) * e i) :
    HasSum e (G / (1 - s0)) := by
  have hs1 : 0 < 1 - s0 := by linarith [s0_lt_one]
  have hP : ∀ N, ∑ j ∈ range N, e j ≤ G / (1 - s0) := by
    intro N
    have h := renewal_partial e g hrec N
    have h1 : ∑ j ∈ range N, g j ≤ G := sum_le_hasSum _ (fun j _ => hg j) hG
    have h2 : ∑ i ∈ range N, e i * Sp (N - 1 - i) ≤ s0 * ∑ i ∈ range N, e i := by
      rw [mul_sum]; apply sum_le_sum; intro i _
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (Sp_le _) (he i)
    rw [le_div_iff₀ hs1]; nlinarith
  have hsum : Summable e := summable_of_sum_range_le he hP
  have hE := hsum.hasSum
  set E := ∑' j, e j with hEdef
  have hEle : E ≤ G / (1 - s0) := tsum_le_of_sum_range_le he hP
  -- lower bound
  have hlow : ∀ I, G + s0 * ∑ i ∈ range I, e i ≤ E := by
    intro I
    have hlim1 : Tendsto (fun N => ∑ j ∈ range N, e j) atTop (𝓝 E) := hE.tendsto_sum_nat
    have hlim2 : Tendsto (fun N => ∑ j ∈ range N, g j + ∑ i ∈ range I, e i * Sp (N - 1 - i))
        atTop (𝓝 (G + ∑ i ∈ range I, e i * s0)) := by
      apply hG.tendsto_sum_nat.add
      apply tendsto_finsetSum
      intro i _
      apply Tendsto.const_mul
      exact Sp_tendsto.comp (tendsto_sub_atTop_nat (1 + i) |>.congr (fun N => by omega))
    have hev : ∀ᶠ N in atTop, ∑ j ∈ range N, g j + ∑ i ∈ range I, e i * Sp (N - 1 - i)
        ≤ ∑ j ∈ range N, e j := by
      filter_upwards [eventually_ge_atTop I] with N hN
      rw [renewal_partial e g hrec N]
      have : ∑ i ∈ range I, e i * Sp (N - 1 - i) ≤ ∑ i ∈ range N, e i * Sp (N - 1 - i) :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hN)
          (fun i _ _ => mul_nonneg (he i) (Sp_nonneg _))
      linarith
    have := le_of_tendsto_of_tendsto hlim2 hlim1 hev
    rw [← sum_mul] at this
    linarith
  have hlow' : G + s0 * E ≤ E := by
    have hlim : Tendsto (fun I => G + s0 * ∑ i ∈ range I, e i) atTop (𝓝 (G + s0 * E)) :=
      tendsto_const_nhds.add (hE.tendsto_sum_nat.const_mul s0)
    exact le_of_tendsto hlim (Eventually.of_forall hlow)
  have : E = G / (1 - s0) := by
    apply le_antisymm hEle
    rw [div_le_iff₀ hs1]; nlinarith
  rw [← this]; exact hE

/-- The renewal sequence `dd = 1/(1 - Σ_{k≥1} ct k z^k)`. -/
def dd : ℕ → ℝ
  | 0 => 1
  | j + 1 => ∑ i : Fin (j + 1), ct (j + 1 - i) * dd i
termination_by j => j
decreasing_by exact i.isLt

lemma dd_zero : dd 0 = 1 := by rw [dd]

lemma dd_succ (j : ℕ) : dd (j + 1) = ∑ i ∈ range (j + 1), ct (j + 1 - i) * dd i := by
  rw [dd, Fin.sum_univ_eq_sum_range (fun i => ct (j + 1 - i) * dd i)]

lemma dd_rec (j : ℕ) : dd j = (if j = 0 then 1 else 0) + ∑ i ∈ range j, ct (j - i) * dd i := by
  cases j with
  | zero => simp [dd_zero]
  | succ j => simp [dd_succ]

lemma dd_nonneg (j : ℕ) : 0 ≤ dd j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [dd_rec]
    apply add_nonneg (by split_ifs <;> norm_num)
    apply sum_nonneg; intro i hi
    exact mul_nonneg (ct_nonneg _) (ih i (mem_range.mp hi))

/-- `Dd = Σ dd = 1/(1-s0)`. -/
def Dd : ℝ := 1 / (1 - s0)

lemma dd_hasSum : HasSum dd Dd := by
  have h := renewal_hasSum dd (fun j => if j = 0 then 1 else 0) dd_nonneg
    (fun j => by split_ifs <;> norm_num) 1 (hasSum_ite_eq 0 1) dd_rec
  simpa [Dd] using h

lemma dd_le_Dd (j : ℕ) : dd j ≤ Dd := le_hasSum dd_hasSum j (fun i _ => dd_nonneg i)

lemma Dd_ge_one : 1 ≤ Dd := by have := dd_le_Dd 0; rwa [dd_zero] at this

/-- Cauchy product of nonnegative series in the `Σ_{i<j} u (j - i) v i` form. -/
lemma conv_hasSum (u v : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) (hu0 : u 0 = 0)
    (U V : ℝ) (hU : HasSum u U) (hV : HasSum v V) :
    HasSum (fun j => ∑ i ∈ range j, u (j - i) * v i) (U * V) := by
  have hUn : Summable (fun k => ‖u k‖) := by
    simpa [Real.norm_of_nonneg (hu _)] using hU.summable
  have hVn : Summable (fun k => ‖v k‖) := by
    simpa [Real.norm_of_nonneg (hv _)] using hV.summable
  have hS := summable_norm_sum_mul_range_of_summable_norm hVn hUn
  have hT := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hVn hUn
  have e : ∀ j, ∑ i ∈ range j, u (j - i) * v i = ∑ k ∈ range (j + 1), v k * u (j - k) := by
    intro j; rw [sum_range_succ]; simp [hu0, mul_comm]
  simp_rw [e]
  have hS' : Summable (fun j => ∑ k ∈ range (j + 1), v k * u (j - k)) := hS.of_norm
  convert hS'.hasSum using 1
  rw [← hT, hU.tsum_eq, hV.tsum_eq, mul_comm]

/-- `Dd1 = Σ j dd j = C1 Dd²`. -/
def Dd1 : ℝ := C1 * Dd / (1 - s0)

lemma jdd_hasSum : HasSum (fun j : ℕ => (j : ℝ) * dd j) Dd1 := by
  have hu : HasSum (fun k : ℕ => (k : ℝ) * ct k) C1 := by
    rw [← hasSum_nat_add_iff' 1]; simpa using kct_hasSum
  have hg := conv_hasSum (fun k : ℕ => (k : ℝ) * ct k) dd (fun k => mul_nonneg (by positivity) (ct_nonneg k))
    dd_nonneg (by simp) C1 Dd hu dd_hasSum
  apply renewal_hasSum (fun j : ℕ => (j : ℝ) * dd j) _ (fun j => mul_nonneg (by positivity) (dd_nonneg j))
    (fun j => sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (by positivity) (ct_nonneg _))
      (dd_nonneg _))) _ hg
  intro j
  rw [dd_rec j, mul_add, mul_sum, ← sum_add_distrib]
  have : (j : ℝ) * (if j = 0 then 1 else 0) = 0 := by split_ifs with h <;> simp [h]
  rw [this, zero_add]
  apply sum_congr rfl; intro i hi
  have hi' := mem_range.mp hi
  rw [Nat.cast_sub hi'.le]; ring

lemma dd_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ j : ℕ, 1 ≤ j → dd j ≤ K / (j : ℝ) ^ 3 := by
  have hs1 : 0 < 1 - s0 := by linarith [s0_lt_one]
  set θ : ℝ := (1 + s0) / 2 with hθ
  obtain ⟨J, hJ⟩ := exists_nat_gt (32 * C1 / (1 - s0))
  have hJpos : (0 : ℝ) < J := lt_of_le_of_lt (by have := C1_pos; positivity) hJ
  have hJ1 : 1 ≤ J := by exact_mod_cast hJpos
  set K : ℝ := max (Dd * (J : ℝ) ^ 3) (16 * Dd / (1 - θ)) with hK
  have hθ1 : 0 < 1 - θ := by rw [hθ]; linarith
  have hD := Dd_ge_one
  refine ⟨K, le_trans (by positivity) (le_max_left _ _), ?_⟩
  intro j hj
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  by_cases hjJ : j < J
  · -- small j
    have h1 : dd j ≤ Dd := dd_le_Dd j
    have h2 : Dd ≤ Dd * (J : ℝ) ^ 3 / (j : ℝ) ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      have : (j : ℝ) ^ 3 ≤ (J : ℝ) ^ 3 := by
        have : (j : ℝ) ≤ J := by exact_mod_cast hjJ.le
        exact pow_le_pow_left₀ (by positivity) this 3
      nlinarith
    have h3 : Dd * (J : ℝ) ^ 3 / (j : ℝ) ^ 3 ≤ K / (j : ℝ) ^ 3 :=
      div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  · push_neg at hjJ
    have hjJ' : (J : ℝ) ≤ j := by exact_mod_cast hjJ
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [dd_succ]
    set j := j' + 1 with hjdef
    rw [← sum_filter_add_sum_filter_not (range j) (fun i => 2 * i ≤ j)]
    -- part A
    have hA : ∑ i ∈ (range j).filter (fun i => 2 * i ≤ j), ct (j - i) * dd i ≤ 16 * Dd / (j : ℝ) ^ 3 := by
      have hb : ∀ i ∈ (range j).filter (fun i => 2 * i ≤ j), ct (j - i) ≤ 16 / (j : ℝ) ^ 3 := by
        intro i hi
        rw [mem_filter, mem_range] at hi
        have hk : 1 ≤ j - i := by omega
        have h1 := ct_le (j - i) hk
        have h2 : (j : ℝ) ≤ 2 * ((j - i : ℕ) : ℝ) := by
          rw [Nat.cast_sub hi.1.le]; have : (2 * i : ℝ) ≤ j := by exact_mod_cast hi.2
          linarith
        have h3 : (j : ℝ) ^ 3 ≤ 8 * ((j - i : ℕ) : ℝ) ^ 3 := by
          have := pow_le_pow_left₀ (by positivity) h2 3
          nlinarith
        calc ct (j - i) ≤ 2 / ((j - i : ℕ) : ℝ) ^ 3 := h1
          _ ≤ 16 / (j : ℝ) ^ 3 := by
            have hk' : (0 : ℝ) < ((j - i : ℕ) : ℝ) := by exact_mod_cast hk
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      calc ∑ i ∈ (range j).filter (fun i => 2 * i ≤ j), ct (j - i) * dd i
          ≤ ∑ i ∈ (range j).filter (fun i => 2 * i ≤ j), 16 / (j : ℝ) ^ 3 * dd i :=
            sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hb i hi) (dd_nonneg i))
        _ = 16 / (j : ℝ) ^ 3 * ∑ i ∈ (range j).filter (fun i => 2 * i ≤ j), dd i := by rw [mul_sum]
        _ ≤ 16 / (j : ℝ) ^ 3 * Dd := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact sum_le_hasSum _ (fun i _ => dd_nonneg i) dd_hasSum
        _ = 16 * Dd / (j : ℝ) ^ 3 := by ring
    -- part B
    have hB : ∑ i ∈ (range j).filter (fun i => ¬ 2 * i ≤ j), ct (j - i) * dd i ≤ θ * K / (j : ℝ) ^ 3 := by
      have hb : ∀ i ∈ (range j).filter (fun i => ¬ 2 * i ≤ j),
          ct (j - i) * dd i ≤ K / (j : ℝ) ^ 3 * (ct (j - i) + 16 / j * (((j : ℝ) - i) * ct (j - i))) := by
        intro i hi
        rw [mem_filter, mem_range] at hi
        have hi1 : 1 ≤ i := by omega
        have hdi := ih i (by omega) hi1
        have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi1
        have h2i : (j : ℝ) < 2 * i := by
          have : j < 2 * i := by omega
          exact_mod_cast this
        have hij : (i : ℝ) ≤ j := by exact_mod_cast hi.1.le
        -- 1/i³ ≤ (1 + 16 (j-i)/j)/j³
        have key : K / (i : ℝ) ^ 3 ≤ K / (j : ℝ) ^ 3 * (1 + 16 / j * ((j : ℝ) - i)) := by
          have hK0 : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
          set k : ℝ := (j : ℝ) - i with hkdef
          have hk0 : 0 ≤ k := by linarith
          have hki : k ≤ i := by linarith
          have hcube : (j : ℝ) ^ 3 ≤ (i : ℝ) ^ 3 + 7 * (i : ℝ) ^ 2 * k := by
            have : (j : ℝ) = i + k := by rw [hkdef]; ring
            rw [this]; nlinarith [mul_nonneg hk0 hk0, mul_nonneg (mul_nonneg hk0 hk0) hk0,
              mul_le_mul_of_nonneg_left hki (mul_nonneg hk0 hk0),
              mul_le_mul_of_nonneg_left hki (mul_nonneg hk0 (by positivity : (0:ℝ) ≤ i))]
          have h8 : 7 * (i : ℝ) ^ 2 * k ≤ (i : ℝ) ^ 3 * (16 / j * k) := by
            rw [show (i : ℝ) ^ 3 * (16 / j * k) = 16 * (i : ℝ) ^ 3 * k / j by ring,
              le_div_iff₀ (by positivity)]
            nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (i : ℝ)) hk0) (by positivity : (0:ℝ) ≤ i)]
          have : (j : ℝ) ^ 3 ≤ (i : ℝ) ^ 3 * (1 + 16 / j * k) := by nlinarith
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left this hK0]
        calc ct (j - i) * dd i ≤ ct (j - i) * (K / (i : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_left hdi (ct_nonneg _)
          _ ≤ ct (j - i) * (K / (j : ℝ) ^ 3 * (1 + 16 / j * ((j : ℝ) - i))) :=
              mul_le_mul_of_nonneg_left key (ct_nonneg _)
          _ = K / (j : ℝ) ^ 3 * (ct (j - i) + 16 / j * (((j : ℝ) - i) * ct (j - i))) := by ring
      have hK0 : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
      have hsub : (range j).filter (fun i => ¬ 2 * i ≤ j) ⊆ range j := filter_subset _ _
      calc ∑ i ∈ (range j).filter (fun i => ¬ 2 * i ≤ j), ct (j - i) * dd i
          ≤ ∑ i ∈ (range j).filter (fun i => ¬ 2 * i ≤ j),
              K / (j : ℝ) ^ 3 * (ct (j - i) + 16 / j * (((j : ℝ) - i) * ct (j - i))) := sum_le_sum hb
        _ = K / (j : ℝ) ^ 3 * (∑ i ∈ (range j).filter (fun i => ¬ 2 * i ≤ j), ct (j - i)
              + 16 / j * ∑ i ∈ (range j).filter (fun i => ¬ 2 * i ≤ j), ((j : ℝ) - i) * ct (j - i)) := by
            simp only [mul_add, mul_sum, sum_add_distrib]
        _ ≤ K / (j : ℝ) ^ 3 * (s0 + 16 / j * C1) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply add_le_add (sum_ct_refl_le j _ hsub)
            exact mul_le_mul_of_nonneg_left (sum_kct_refl_le j _ hsub) (by positivity)
        _ ≤ K / (j : ℝ) ^ 3 * θ := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have : 16 / (j : ℝ) * C1 ≤ (1 - s0) / 2 := by
              rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
              have h1 : 32 * C1 / (1 - s0) < j := lt_of_lt_of_le hJ hjJ'
              rw [div_lt_iff₀ hs1] at h1
              nlinarith
            rw [hθ]; linarith
        _ = θ * K / (j : ℝ) ^ 3 := by ring
    have hKθ : 16 * Dd ≤ (1 - θ) * K := by
      have := le_max_right (Dd * (J : ℝ) ^ 3) (16 * Dd / (1 - θ))
      rw [← hK] at this
      rw [div_le_iff₀ hθ1] at this; linarith
    have : 16 * Dd / (j : ℝ) ^ 3 + θ * K / (j : ℝ) ^ 3 ≤ K / (j : ℝ) ^ 3 := by
      rw [← add_div]; apply div_le_div_of_nonneg_right _ (by positivity); linarith
    linarith

end A060897

end PartA2

section PartA3

open Real Finset Filter Topology


namespace A060897

lemma harm_refl_le (n : ℕ) : ∑ j ∈ range n, 1 / ((n : ℝ) - j) ≤ 1 + Real.log n := by
  have h : ∑ j ∈ range n, 1 / ((n : ℝ) - j) = (harmonic n : ℝ) := by
    rw [harmonic]; push_cast
    rw [← sum_range_reflect]
    apply sum_congr rfl; intro j hj; rw [mem_range] at hj
    have : ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [this, one_div]; congr 1; ring
  rw [h]; exact harmonic_le_one_add_log n

lemma harm_le (n : ℕ) : ∑ j ∈ range n, 1 / (j : ℝ) ≤ 2 * (1 + Real.log n) := by
  have h1 : ∑ j ∈ range n, 1 / (j : ℝ) ≤ ∑ j ∈ range n, 2 / ((j : ℝ) + 1) := by
    apply sum_le_sum; intro j _
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp
    · have : (1 : ℝ) ≤ j := by exact_mod_cast h
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have h2 : ∑ j ∈ range n, 2 / ((j : ℝ) + 1) = 2 * (harmonic n : ℝ) := by
    rw [harmonic]; push_cast; rw [mul_sum]; apply sum_congr rfl; intro j _; field_simp
  have h3 := harmonic_le_one_add_log n
  linarith

lemma zeta2_le (n : ℕ) : ∑ j ∈ range n, 1 / (j : ℝ) ^ 2 ≤ 2 := by
  have h := sum_le_hasSum (range n) (fun j _ => by positivity) hasSum_zeta_two
  have hp := Real.pi_lt_d2
  have : π ^ 2 / 6 ≤ 2 := by
    have hp0 := Real.pi_pos
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  linarith

lemma zeta2_refl_le (n : ℕ) : ∑ j ∈ range n, 1 / ((n : ℝ) - j) ^ 2 ≤ 2 := by
  have h : ∑ j ∈ range n, 1 / ((n : ℝ) - j) ^ 2 = ∑ i ∈ range n, 1 / ((i : ℝ) + 1) ^ 2 := by
    rw [← sum_range_reflect]
    apply sum_congr rfl; intro j hj; rw [mem_range] at hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring_nf
  rw [h]
  have := zeta2_le (n + 1)
  rw [sum_range_succ'] at this
  simp at this
  push_cast at this ⊢
  simp only [one_div] at this ⊢
  linarith

lemma log_div_tendsto : Tendsto (fun n : ℕ => (1 + Real.log n) / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 1 / (1 * x + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 := h1.comp tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 1
  have := h3.add h2
  simp only [add_zero] at this
  refine this.congr (fun n => ?_)
  simp [Function.comp, add_div]

/-- remainder of the two-term expansion of `qt`. -/
def rq (m : ℕ) : ℝ := qt m - 2 / π * (1 / m - 3 / (4 * (m : ℝ) ^ 2))

def β (n : ℕ) : ℝ := 2 * ∑ j ∈ range n, dd j * qt (n - j)
def T1 (n : ℕ) : ℝ := ∑ j ∈ range n, (j : ℝ) * dd j * (n / ((n : ℝ) - j))
def T2 (n : ℕ) : ℝ := n * (Dd - ∑ j ∈ range n, dd j)
def T3 (n : ℕ) : ℝ := ∑ j ∈ range n, dd j * ((n : ℝ) ^ 2 / ((n : ℝ) - j) ^ 2)
def T4 (n : ℕ) : ℝ := 2 * (n : ℝ) ^ 2 * ∑ j ∈ range n, dd j * rq (n - j)

def Lc : ℝ := 4 / π * Dd

lemma main_identity (n : ℕ) :
    (n : ℝ) * ((n : ℝ) * β n - Lc) = 4 / π * (T1 n - T2 n - 3 / 4 * T3 n) + T4 n := by
  have hterm : ∀ j ∈ range n, 2 * (n : ℝ) ^ 2 * (dd j * qt (n - j)) =
      4 / π * ((n : ℝ) * dd j + (j : ℝ) * dd j * (n / ((n : ℝ) - j))
        - 3 / 4 * (dd j * ((n : ℝ) ^ 2 / ((n : ℝ) - j) ^ 2)))
      + 2 * (n : ℝ) ^ 2 * (dd j * rq (n - j)) := by
    intro j hj
    rw [mem_range] at hj
    have hc : ((n - j : ℕ) : ℝ) = (n : ℝ) - j := Nat.cast_sub hj.le
    have hpos : (0 : ℝ) < (n : ℝ) - j := by
      have : (j : ℝ) < n := by exact_mod_cast hj
      linarith
    unfold rq
    rw [hc]
    have hpi := Real.pi_pos
    field_simp
    ring
  have hsum : 2 * (n : ℝ) ^ 2 * ∑ j ∈ range n, dd j * qt (n - j) =
      4 / π * ((n : ℝ) * ∑ j ∈ range n, dd j + T1 n - 3 / 4 * T3 n) + T4 n := by
    rw [mul_sum, sum_congr rfl hterm]
    unfold T1 T3 T4
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  unfold β T2 Lc
  have : (n : ℝ) * ((n : ℝ) * (2 * ∑ j ∈ range n, dd j * qt (n - j)) - 4 / π * Dd)
      = 2 * (n : ℝ) ^ 2 * ∑ j ∈ range n, dd j * qt (n - j) - 4 / π * ((n : ℝ) * Dd) := by ring
  rw [this, hsum]
  ring

lemma T2_tendsto : Tendsto T2 atTop (𝓝 0) := by
  have hb : ∀ n, 0 ≤ T2 n ∧ T2 n ≤ Dd1 - ∑ j ∈ range n, (j : ℝ) * dd j := by
    intro n
    have h1 : HasSum (fun i => dd (i + n)) (Dd - ∑ j ∈ range n, dd j) :=
      (hasSum_nat_add_iff' n).mpr dd_hasSum
    have h2 : HasSum (fun i : ℕ => ((i + n : ℕ) : ℝ) * dd (i + n)) (Dd1 - ∑ j ∈ range n, (j : ℝ) * dd j) :=
      (hasSum_nat_add_iff' (f := fun j : ℕ => (j : ℝ) * dd j) n).mpr jdd_hasSum
    have h3 := h1.mul_left (n : ℝ)
    constructor
    · unfold T2
      exact mul_nonneg (Nat.cast_nonneg n) (h1.nonneg (fun i => dd_nonneg _))
    · unfold T2
      refine hasSum_le (fun i => ?_) h3 h2
      apply mul_le_mul_of_nonneg_right _ (dd_nonneg _)
      push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hlim : Tendsto (fun n => Dd1 - ∑ j ∈ range n, (j : ℝ) * dd j) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := Dd1)).sub (HasSum.tendsto_sum_nat (f := fun j : ℕ => (j : ℝ) * dd j)
      jdd_hasSum)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n => (hb n).1) (fun n => (hb n).2)

lemma T1_tendsto : Tendsto T1 atTop (𝓝 Dd1) := by
  obtain ⟨K, hK0, hK⟩ := dd_bound
  have hE : ∀ n, 1 ≤ n → 0 ≤ T1 n - ∑ j ∈ range n, (j : ℝ) * dd j ∧
      T1 n - ∑ j ∈ range n, (j : ℝ) * dd j ≤ 3 * K * ((1 + Real.log n) / n) := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e : T1 n - ∑ j ∈ range n, (j : ℝ) * dd j = ∑ j ∈ range n, (j : ℝ) ^ 2 * dd j / ((n : ℝ) - j) := by
      unfold T1; rw [← sum_sub_distrib]; apply sum_congr rfl; intro j hj; rw [mem_range] at hj
      have : (0 : ℝ) < (n : ℝ) - j := by have : (j : ℝ) < n := by exact_mod_cast hj
                                         linarith
      field_simp; ring
    rw [e]
    constructor
    · apply sum_nonneg; intro j hj; rw [mem_range] at hj
      have : (0 : ℝ) < (n : ℝ) - j := by have : (j : ℝ) < n := by exact_mod_cast hj
                                         linarith
      have := dd_nonneg j; positivity
    · have hb : ∀ j ∈ range n, (j : ℝ) ^ 2 * dd j / ((n : ℝ) - j) ≤ K / n * (1 / (j : ℝ) + 1 / ((n : ℝ) - j)) := by
        intro j hj; rw [mem_range] at hj
        have hpos : (0 : ℝ) < (n : ℝ) - j := by have : (j : ℝ) < n := by exact_mod_cast hj
                                                linarith
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0; simp; positivity
        · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h0
          have hd := hK j h0
          have e2 : K / n * (1 / (j : ℝ) + 1 / ((n : ℝ) - j)) = K / ((j : ℝ) * ((n : ℝ) - j)) := by
            field_simp; ring
          rw [e2]
          calc (j : ℝ) ^ 2 * dd j / ((n : ℝ) - j) ≤ (j : ℝ) ^ 2 * (K / (j : ℝ) ^ 3) / ((n : ℝ) - j) := by
                apply div_le_div_of_nonneg_right _ hpos.le
                exact mul_le_mul_of_nonneg_left hd (by positivity)
            _ = K / ((j : ℝ) * ((n : ℝ) - j)) := by field_simp
      calc ∑ j ∈ range n, (j : ℝ) ^ 2 * dd j / ((n : ℝ) - j)
          ≤ ∑ j ∈ range n, K / n * (1 / (j : ℝ) + 1 / ((n : ℝ) - j)) := sum_le_sum hb
        _ = K / n * (∑ j ∈ range n, 1 / (j : ℝ) + ∑ j ∈ range n, 1 / ((n : ℝ) - j)) := by
            rw [← mul_sum, sum_add_distrib]
        _ ≤ K / n * (2 * (1 + Real.log n) + (1 + Real.log n)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact add_le_add (harm_le n) (harm_refl_le n)
        _ = 3 * K * ((1 + Real.log n) / n) := by ring
  have hlim0 : Tendsto (fun n : ℕ => 3 * K * ((1 + Real.log n) / n)) atTop (𝓝 0) := by
    simpa using log_div_tendsto.const_mul (3 * K)
  have hE0 : Tendsto (fun n => T1 n - ∑ j ∈ range n, (j : ℝ) * dd j) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
    · filter_upwards [eventually_ge_atTop 1] with n hn using (hE n hn).1
    · filter_upwards [eventually_ge_atTop 1] with n hn using (hE n hn).2
  have := hE0.add (HasSum.tendsto_sum_nat (f := fun j : ℕ => (j : ℝ) * dd j) jdd_hasSum)
  simpa using this

lemma T3_tendsto : Tendsto T3 atTop (𝓝 Dd) := by
  obtain ⟨K, hK0, hK⟩ := dd_bound
  have hE : ∀ n, 1 ≤ n → 0 ≤ T3 n - ∑ j ∈ range n, dd j ∧
      T3 n - ∑ j ∈ range n, dd j ≤ 16 * K / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e : T3 n - ∑ j ∈ range n, dd j =
        ∑ j ∈ range n, dd j * ((j : ℝ) * (2 * n - j) / ((n : ℝ) - j) ^ 2) := by
      unfold T3; rw [← sum_sub_distrib]; apply sum_congr rfl; intro j hj; rw [mem_range] at hj
      have : (0 : ℝ) < (n : ℝ) - j := by have : (j : ℝ) < n := by exact_mod_cast hj
                                         linarith
      field_simp; ring
    rw [e]
    constructor
    · apply sum_nonneg; intro j hj; rw [mem_range] at hj
      have hj' : (j : ℝ) < n := by exact_mod_cast hj
      have : (0 : ℝ) < (n : ℝ) - j := by linarith
      have := dd_nonneg j
      apply mul_nonneg this
      apply div_nonneg _ (by positivity)
      apply mul_nonneg (by positivity); linarith
    · have hb : ∀ j ∈ range n, dd j * ((j : ℝ) * (2 * n - j) / ((n : ℝ) - j) ^ 2)
          ≤ 4 * K / n * (1 / (j : ℝ) ^ 2 + 1 / ((n : ℝ) - j) ^ 2) := by
        intro j hj; rw [mem_range] at hj
        have hj' : (j : ℝ) < n := by exact_mod_cast hj
        have hpos : (0 : ℝ) < (n : ℝ) - j := by linarith
        have hK4 : 0 ≤ 4 * K / (n : ℝ) := div_nonneg (by linarith) hn'.le
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0
          simp only [Nat.cast_zero, zero_mul, zero_div, mul_zero]
          exact mul_nonneg hK4 (by positivity)
        · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h0
          have hd := hK j h0
          have hX0 : 0 ≤ (j : ℝ) * (2 * n - j) / ((n : ℝ) - j) ^ 2 := by
            apply div_nonneg _ (by positivity); apply mul_nonneg (by positivity); linarith
          have hXY : (j : ℝ) * (2 * n - j) / ((n : ℝ) - j) ^ 2 ≤ (j : ℝ) * (2 * n) / ((n : ℝ) - j) ^ 2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
          have hK3 : 0 ≤ K / (j : ℝ) ^ 3 := div_nonneg hK0 (by positivity)
          have step1 : dd j * ((j : ℝ) * (2 * n - j) / ((n : ℝ) - j) ^ 2)
              ≤ (K / (j : ℝ) ^ 3) * ((j : ℝ) * (2 * n) / ((n : ℝ) - j) ^ 2) :=
            mul_le_mul hd hXY hX0 hK3
          have step2 : (K / (j : ℝ) ^ 3) * ((j : ℝ) * (2 * n) / ((n : ℝ) - j) ^ 2)
              = 2 * K / n * ((n : ℝ) / ((j : ℝ) * ((n : ℝ) - j))) ^ 2 := by
            field_simp
          have step3 : (n : ℝ) / ((j : ℝ) * ((n : ℝ) - j)) = 1 / (j : ℝ) + 1 / ((n : ℝ) - j) := by
            field_simp; ring
          have step4 : (1 / (j : ℝ) + 1 / ((n : ℝ) - j)) ^ 2 ≤ 2 * (1 / (j : ℝ) ^ 2 + 1 / ((n : ℝ) - j) ^ 2) := by
            have := sq_nonneg (1 / (j : ℝ) - 1 / ((n : ℝ) - j))
            rw [← one_div_pow, ← one_div_pow (a := (n : ℝ) - j)]; nlinarith
          rw [step2, step3] at step1
          calc dd j * ((j : ℝ) * (2 * n - j) / ((n : ℝ) - j) ^ 2)
              ≤ 2 * K / n * (1 / (j : ℝ) + 1 / ((n : ℝ) - j)) ^ 2 := step1
            _ ≤ 2 * K / n * (2 * (1 / (j : ℝ) ^ 2 + 1 / ((n : ℝ) - j) ^ 2)) :=
                mul_le_mul_of_nonneg_left step4 (by positivity)
            _ = 4 * K / n * (1 / (j : ℝ) ^ 2 + 1 / ((n : ℝ) - j) ^ 2) := by ring
      calc ∑ j ∈ range n, dd j * ((j : ℝ) * (2 * n - j) / ((n : ℝ) - j) ^ 2)
          ≤ ∑ j ∈ range n, 4 * K / n * (1 / (j : ℝ) ^ 2 + 1 / ((n : ℝ) - j) ^ 2) := sum_le_sum hb
        _ = 4 * K / n * (∑ j ∈ range n, 1 / (j : ℝ) ^ 2 + ∑ j ∈ range n, 1 / ((n : ℝ) - j) ^ 2) := by
            rw [← mul_sum, sum_add_distrib]
        _ ≤ 4 * K / n * (2 + 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact add_le_add (zeta2_le n) (zeta2_refl_le n)
        _ = 16 * K / n := by ring
  have hlim0 : Tendsto (fun n : ℕ => 16 * K / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (16 * K)
  have hE0 : Tendsto (fun n => T3 n - ∑ j ∈ range n, dd j) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
    · filter_upwards [eventually_ge_atTop 1] with n hn using (hE n hn).1
    · filter_upwards [eventually_ge_atTop 1] with n hn using (hE n hn).2
  have := hE0.add dd_hasSum.tendsto_sum_nat
  simpa using this

lemma T4_tendsto : Tendsto T4 atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := dd_bound
  have hE : ∀ n, 1 ≤ n → 0 ≤ T4 n ∧ T4 n ≤ (2 + 32 * K) / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hr : ∀ j ∈ range n, 0 ≤ rq (n - j) ∧ rq (n - j) ≤ 1 / ((n : ℝ) - j) ^ 3 := by
      intro j hj; rw [mem_range] at hj
      have h := qt_approx (n - j) (by omega)
      rw [Nat.cast_sub hj.le] at h
      unfold rq; rw [Nat.cast_sub hj.le]; exact h
    constructor
    · unfold T4
      apply mul_nonneg (by positivity)
      exact sum_nonneg (fun j hj => mul_nonneg (dd_nonneg j) (hr j hj).1)
    · have hb : ∀ j ∈ range n, dd j * rq (n - j) ≤
          (if j = 0 then 1 / (n : ℝ) ^ 3 else 0)
          + 4 * K / (n : ℝ) ^ 3 * (1 / (j : ℝ) ^ 2 + 1 / ((n : ℝ) - j) ^ 2) := by
        intro j hj
        have hj' : (j : ℝ) < n := by exact_mod_cast mem_range.mp hj
        have hpos : (0 : ℝ) < (n : ℝ) - j := by linarith
        have h1 : dd j * rq (n - j) ≤ dd j * (1 / ((n : ℝ) - j) ^ 3) :=
          mul_le_mul_of_nonneg_left (hr j hj).2 (dd_nonneg j)
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0; simp [dd_zero] at h1 ⊢
          have : 0 ≤ 4 * K / (n : ℝ) ^ 3 * ((n : ℝ) ^ 2)⁻¹ := by positivity
          linarith
        · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h0
          have hd := hK j h0
          have hnj : (1 : ℝ) ≤ (n : ℝ) - j := by
            have : j + 1 ≤ n := mem_range.mp hj
            have : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
            push_cast at this; linarith
          rw [if_neg (by omega), zero_add]
          have step1 : dd j * (1 / ((n : ℝ) - j) ^ 3) ≤ K / (j : ℝ) ^ 3 * (1 / ((n : ℝ) - j) ^ 3) :=
            mul_le_mul_of_nonneg_right hd (by positivity)
          have step2 : K / (j : ℝ) ^ 3 * (1 / ((n : ℝ) - j) ^ 3)
              = K / (n : ℝ) ^ 3 * (1 / (j : ℝ) + 1 / ((n : ℝ) - j)) ^ 3 := by
            field_simp; ring
          set x : ℝ := 1 / (j : ℝ) with hx
          set y : ℝ := 1 / ((n : ℝ) - j) with hy
          have hx0 : 0 ≤ x := by positivity
          have hy0 : 0 ≤ y := by positivity
          have hx1 : x ≤ 1 := by rw [hx, div_le_one (by positivity)]; exact hj1
          have hy1 : y ≤ 1 := by rw [hy, div_le_one (by positivity)]; exact hnj
          have step3 : (x + y) ^ 3 ≤ 4 * (x ^ 2 + y ^ 2) := by
            nlinarith [mul_nonneg hx0 hy0, sq_nonneg (x - y), mul_nonneg (mul_nonneg hx0 hy0) hx0,
              mul_nonneg (mul_nonneg hx0 hy0) hy0, mul_le_mul_of_nonneg_left hx1 (sq_nonneg x),
              mul_le_mul_of_nonneg_left hy1 (sq_nonneg y)]
          have hxx : x ^ 2 = 1 / (j : ℝ) ^ 2 := by rw [hx, div_pow, one_pow]
          have hyy : y ^ 2 = 1 / ((n : ℝ) - j) ^ 2 := by rw [hy, div_pow, one_pow]
          calc dd j * rq (n - j) ≤ K / (n : ℝ) ^ 3 * (x + y) ^ 3 := by linarith
            _ ≤ K / (n : ℝ) ^ 3 * (4 * (x ^ 2 + y ^ 2)) := mul_le_mul_of_nonneg_left step3 (by positivity)
            _ = 4 * K / (n : ℝ) ^ 3 * (1 / (j : ℝ) ^ 2 + 1 / ((n : ℝ) - j) ^ 2) := by rw [hxx, hyy]; ring
      have hs : ∑ j ∈ range n, dd j * rq (n - j) ≤ 1 / (n : ℝ) ^ 3 + 4 * K / (n : ℝ) ^ 3 * 4 := by
        calc ∑ j ∈ range n, dd j * rq (n - j)
            ≤ ∑ j ∈ range n, ((if j = 0 then 1 / (n : ℝ) ^ 3 else 0)
                + 4 * K / (n : ℝ) ^ 3 * (1 / (j : ℝ) ^ 2 + 1 / ((n : ℝ) - j) ^ 2)) := sum_le_sum hb
          _ = 1 / (n : ℝ) ^ 3 + 4 * K / (n : ℝ) ^ 3 *
                (∑ j ∈ range n, 1 / (j : ℝ) ^ 2 + ∑ j ∈ range n, 1 / ((n : ℝ) - j) ^ 2) := by
              rw [sum_add_distrib, sum_ite_eq' (range n) 0, if_pos (mem_range.mpr hn), ← mul_sum,
                sum_add_distrib]
          _ ≤ 1 / (n : ℝ) ^ 3 + 4 * K / (n : ℝ) ^ 3 * (2 + 2) := by
              apply add_le_add le_rfl
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact add_le_add (zeta2_le n) (zeta2_refl_le n)
          _ = 1 / (n : ℝ) ^ 3 + 4 * K / (n : ℝ) ^ 3 * 4 := by ring
      unfold T4
      calc 2 * (n : ℝ) ^ 2 * ∑ j ∈ range n, dd j * rq (n - j)
          ≤ 2 * (n : ℝ) ^ 2 * (1 / (n : ℝ) ^ 3 + 4 * K / (n : ℝ) ^ 3 * 4) :=
            mul_le_mul_of_nonneg_left hs (by positivity)
        _ = (2 + 32 * K) / n := by field_simp; ring
  have hlim0 : Tendsto (fun n : ℕ => (2 + 32 * K) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (2 + 32 * K)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
  · filter_upwards [eventually_ge_atTop 1] with n hn using (hE n hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn using (hE n hn).2

/-- The second-order asymptotics of `n β(n)`. -/
theorem beta_asymp :
    Tendsto (fun n : ℕ => (n : ℝ) * ((n : ℝ) * β n - Lc)) atTop
      (𝓝 (4 / π * (Dd1 - 3 / 4 * Dd))) := by
  have h := ((T1_tendsto.sub T2_tendsto).sub (T3_tendsto.const_mul (3 / 4))).const_mul (4 / π)
    |>.add T4_tendsto
  simp only [sub_zero, add_zero] at h
  refine h.congr (fun n => ?_)
  rw [main_identity]

end A060897

end PartA3

section PartA4

open Real Finset Filter Topology Polynomial


namespace A060897

lemma telesc (f : ℕ → ℝ) (n M : ℕ) :
    f (n + M) - f n = ∑ k ∈ range M, (f (n + k + 1) - f (n + k)) := by
  have := Finset.sum_range_sub (fun k => f (n + k)) M
  simp only [add_assoc] at this ⊢
  rw [this]; simp

lemma A_lower (n : ℕ) (hn : 1 ≤ n) (M : ℕ) :
    1 / (n : ℝ) - 1 / ((n : ℝ) + M) ≤ ∑ k ∈ range M, 1 / ((n : ℝ) + k) ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    have h : 1 / ((n : ℝ) + M) - 1 / ((n : ℝ) + (M + 1 : ℕ)) ≤ 1 / ((n : ℝ) + M) ^ 2 := by
      push_cast
      have hp : (0 : ℝ) < (n : ℝ) + M := by positivity
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma A_upper (n : ℕ) (hn : 2 ≤ n) (M : ℕ) :
    ∑ k ∈ range M, 1 / ((n : ℝ) + k) ^ 2 ≤ 1 / ((n : ℝ) - 1) - 1 / ((n : ℝ) + M - 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    have h : 1 / ((n : ℝ) + M) ^ 2 ≤ 1 / ((n : ℝ) + M - 1) - 1 / ((n : ℝ) + (M + 1 : ℕ) - 1) := by
      push_cast
      have hp : (1 : ℝ) ≤ (n : ℝ) + M - 1 := by have : (0:ℝ) ≤ M := by positivity
                                                linarith
      have e : (n : ℝ) + (M + 1) - 1 = (n : ℝ) + M := by ring
      rw [e, div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- If `n² (f(n+1) - f(n)) → G` and `f → L`, then `n (L - f n) → G`. -/
lemma tail_lim (f : ℕ → ℝ) (L G : ℝ) (hf : Tendsto f atTop (𝓝 L))
    (hg : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (f (n + 1) - f n)) atTop (𝓝 G)) :
    Tendsto (fun n : ℕ => (n : ℝ) * (L - f n)) atTop (𝓝 G) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hg) (ε / 4) (by positivity)
  obtain ⟨N2, hN2⟩ := exists_nat_gt (4 * |G| / ε + 2)
  refine ⟨max (max N 2) N2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnN2 : N2 ≤ n := le_trans (le_max_right _ _) hn
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith
  -- bound for every M
  have key : ∀ M : ℕ, |(n : ℝ) * (f (n + M) - f n) - G| ≤
      (n : ℝ) * (ε / 4) / ((n : ℝ) - 1) + |G| * (1 / ((n : ℝ) - 1) + (n : ℝ) / ((n : ℝ) + M)) := by
    intro M
    rw [telesc f n M]
    set A := ∑ k ∈ range M, 1 / ((n : ℝ) + k) ^ 2 with hA
    have hAlo := A_lower n (by omega) M
    have hAhi := A_upper n hn2 M
    have hAhi' : A ≤ 1 / ((n : ℝ) - 1) := by
      have : 0 ≤ 1 / ((n : ℝ) + M - 1) := by
        have : (0 : ℝ) ≤ M := by positivity
        apply div_nonneg zero_le_one; linarith
      linarith
    have hA0 : 0 ≤ A := sum_nonneg (fun k _ => by positivity)
    -- termwise: Δ_k = (G + e_k)/k², |e_k| ≤ ε/4
    have hterm : ∀ k ∈ range M, |(f (n + k + 1) - f (n + k)) - G * (1 / ((n : ℝ) + k) ^ 2)|
        ≤ ε / 4 * (1 / ((n : ℝ) + k) ^ 2) := by
      intro k _
      have h := hN (n + k) (by omega)
      rw [Real.dist_eq] at h
      push_cast at h
      have hp : (0 : ℝ) < ((n : ℝ) + k) ^ 2 := by positivity
      have e : (f (n + k + 1) - f (n + k)) - G * (1 / ((n : ℝ) + k) ^ 2)
          = (((n : ℝ) + k) ^ 2 * (f (n + k + 1) - f (n + k)) - G) / ((n : ℝ) + k) ^ 2 := by
        field_simp
      rw [e, abs_div, abs_of_pos hp, div_le_iff₀ hp]
      have : ε / 4 * (1 / ((n : ℝ) + k) ^ 2) * ((n : ℝ) + k) ^ 2 = ε / 4 := by field_simp
      rw [this]; exact h.le
    have hsum : |∑ k ∈ range M, (f (n + k + 1) - f (n + k)) - G * A| ≤ ε / 4 * A := by
      rw [hA, mul_sum, mul_sum, ← sum_sub_distrib]
      exact le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum hterm)
    have hnA : |(n : ℝ) * A - 1| ≤ 1 / ((n : ℝ) - 1) + (n : ℝ) / ((n : ℝ) + M) := by
      have h1 : (n : ℝ) * A ≤ (n : ℝ) / ((n : ℝ) - 1) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hAhi' hn0.le
      have h2 : 1 - (n : ℝ) / ((n : ℝ) + M) ≤ (n : ℝ) * A := by
        have := mul_le_mul_of_nonneg_left hAlo hn0.le
        have e : (n : ℝ) * (1 / (n : ℝ) - 1 / ((n : ℝ) + M)) = 1 - (n : ℝ) / ((n : ℝ) + M) := by
          field_simp
        linarith
      have h3 : (n : ℝ) / ((n : ℝ) - 1) = 1 + 1 / ((n : ℝ) - 1) := by
        have : (n : ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring
      have h4 : 0 ≤ (n : ℝ) / ((n : ℝ) + M) := by positivity
      have h5 : 0 ≤ 1 / ((n : ℝ) - 1) := by apply div_nonneg zero_le_one; linarith
      rw [abs_le]; constructor <;> linarith
    have e : (n : ℝ) * ∑ k ∈ range M, (f (n + k + 1) - f (n + k)) - G
        = (n : ℝ) * (∑ k ∈ range M, (f (n + k + 1) - f (n + k)) - G * A) + G * ((n : ℝ) * A - 1) := by ring
    rw [e]
    calc |(n : ℝ) * (∑ k ∈ range M, (f (n + k + 1) - f (n + k)) - G * A) + G * ((n : ℝ) * A - 1)|
        ≤ |(n : ℝ) * (∑ k ∈ range M, (f (n + k + 1) - f (n + k)) - G * A)| + |G * ((n : ℝ) * A - 1)| :=
          abs_add_le _ _
      _ = (n : ℝ) * |∑ k ∈ range M, (f (n + k + 1) - f (n + k)) - G * A| + |G| * |(n : ℝ) * A - 1| := by
          rw [abs_mul, abs_mul, abs_of_pos hn0]
      _ ≤ (n : ℝ) * (ε / 4 * A) + |G| * (1 / ((n : ℝ) - 1) + (n : ℝ) / ((n : ℝ) + M)) := by
          apply add_le_add (mul_le_mul_of_nonneg_left hsum hn0.le)
          exact mul_le_mul_of_nonneg_left hnA (abs_nonneg G)
      _ ≤ (n : ℝ) * (ε / 4) / ((n : ℝ) - 1) + |G| * (1 / ((n : ℝ) - 1) + (n : ℝ) / ((n : ℝ) + M)) := by
          apply add_le_add_left
          rw [mul_div_assoc, div_eq_mul_one_div (ε / 4)]
          apply mul_le_mul_of_nonneg_left _ hn0.le
          exact mul_le_mul_of_nonneg_left hAhi' (by positivity)
  -- pass to the limit M → ∞
  have hlimM : Tendsto (fun M : ℕ => |(n : ℝ) * (f (n + M) - f n) - G|) atTop
      (𝓝 |(n : ℝ) * (L - f n) - G|) := by
    apply Tendsto.abs
    apply Tendsto.sub_const
    apply Tendsto.const_mul
    exact (hf.comp (tendsto_add_atTop_nat n) |>.congr (fun M => by simp [add_comm])).sub_const _
  have hlimR : Tendsto (fun M : ℕ => (n : ℝ) * (ε / 4) / ((n : ℝ) - 1)
      + |G| * (1 / ((n : ℝ) - 1) + (n : ℝ) / ((n : ℝ) + M))) atTop
      (𝓝 ((n : ℝ) * (ε / 4) / ((n : ℝ) - 1) + |G| * (1 / ((n : ℝ) - 1) + 0))) := by
    apply Tendsto.const_add
    apply Tendsto.const_mul
    apply Tendsto.const_add
    have : Tendsto (fun M : ℕ => (n : ℝ) + M) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    exact this.const_div_atTop _
  have hfin := le_of_tendsto_of_tendsto hlimM hlimR (Eventually.of_forall key)
  rw [add_zero] at hfin
  rw [Real.dist_eq]
  have hb1 : (n : ℝ) * (ε / 4) / ((n : ℝ) - 1) ≤ ε / 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hb2 : |G| * (1 / ((n : ℝ) - 1)) < ε / 2 := by
    have hN2' : 4 * |G| / ε + 2 < n := lt_of_lt_of_le hN2 (by exact_mod_cast hnN2)
    rw [mul_one_div, div_lt_iff₀ (by linarith)]
    rw [div_add' _ _ _ hε.ne', div_lt_iff₀ hε] at hN2'
    nlinarith [abs_nonneg G]
  have e : (n : ℝ) * (L - f n) - G = (n : ℝ) * (L - f n) - G := rfl
  linarith

lemma tail_atTop_contra (f : ℕ → ℝ) (L ℓ : ℝ) (hf : Tendsto f atTop (𝓝 L))
    (hℓ : Tendsto (fun n : ℕ => (n : ℝ) * (L - f n)) atTop (𝓝 ℓ))
    (hg : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (f (n + 1) - f n)) atTop atTop) : False := by
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp hg) (|ℓ| + 1) |> eventually_atTop.mp
  have hlow : ∀ n, max N 1 ≤ n → |ℓ| + 1 ≤ (n : ℝ) * (L - f n) := by
    intro n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have key : ∀ M : ℕ, (|ℓ| + 1) * (1 / (n : ℝ) - 1 / ((n : ℝ) + M)) ≤ f (n + M) - f n := by
      intro M
      rw [telesc f n M]
      calc (|ℓ| + 1) * (1 / (n : ℝ) - 1 / ((n : ℝ) + M))
          ≤ (|ℓ| + 1) * ∑ k ∈ range M, 1 / ((n : ℝ) + k) ^ 2 :=
            mul_le_mul_of_nonneg_left (A_lower n hn1 M) (by positivity)
        _ = ∑ k ∈ range M, (|ℓ| + 1) / ((n : ℝ) + k) ^ 2 := by
            rw [mul_sum]; apply sum_congr rfl; intro k _; ring
        _ ≤ ∑ k ∈ range M, (f (n + k + 1) - f (n + k)) := by
            apply sum_le_sum; intro k _
            have h := hN (n + k) (by omega)
            push_cast at h
            rw [div_le_iff₀ (by positivity)]; linarith
    have hlimL : Tendsto (fun M : ℕ => (|ℓ| + 1) * (1 / (n : ℝ) - 1 / ((n : ℝ) + M))) atTop
        (𝓝 ((|ℓ| + 1) * (1 / (n : ℝ) - 0))) := by
      apply Tendsto.const_mul; apply Tendsto.const_sub
      have : Tendsto (fun M : ℕ => (n : ℝ) + M) atTop atTop :=
        tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
      have h3 := this.inv_tendsto_atTop
      refine h3.congr (fun M => ?_)
      simp only [Pi.inv_apply, one_div]
    have hlimR : Tendsto (fun M : ℕ => f (n + M) - f n) atTop (𝓝 (L - f n)) :=
      (hf.comp (tendsto_add_atTop_nat n) |>.congr (fun M => by simp [add_comm])).sub_const _
    have := le_of_tendsto_of_tendsto hlimL hlimR (Eventually.of_forall key)
    rw [sub_zero] at this
    have := mul_le_mul_of_nonneg_left this hn0.le
    have e : (n : ℝ) * ((|ℓ| + 1) * (1 / (n : ℝ))) = |ℓ| + 1 := by field_simp
    linarith
  have hev := (Metric.tendsto_atTop.mp hℓ) 1 one_pos
  obtain ⟨N3, hN3⟩ := hev
  have h1 := hlow (max (max N 1) N3) (le_max_left _ _)
  have h2 := hN3 (max (max N 1) N3) (le_max_right _ _)
  rw [Real.dist_eq, abs_lt] at h2
  have := le_abs_self ℓ
  linarith

lemma tail_atBot_contra (f : ℕ → ℝ) (L ℓ : ℝ) (hf : Tendsto f atTop (𝓝 L))
    (hℓ : Tendsto (fun n : ℕ => (n : ℝ) * (L - f n)) atTop (𝓝 ℓ))
    (hg : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (f (n + 1) - f n)) atTop atBot) : False := by
  apply tail_atTop_contra (fun n => - f n) (-L) (-ℓ) hf.neg
  · refine hℓ.neg.congr (fun n => ?_); ring
  · refine (tendsto_neg_atBot_atTop.comp hg).congr (fun n => ?_); simp; ring

lemma poly_eval_cast (p : ℚ[X]) (n : ℕ) :
    ((p.eval (n : ℚ) : ℚ) : ℝ) = (p.map (algebraMap ℚ ℝ)).eval (n : ℝ) := by
  rw [eval_map, eval₂_at_natCast]; rfl

/-- If the ratio `f(n+1)/f(n)` is a rational function with rational coefficients and
`f(n) = L + ℓ/n + o(1/n)` with `L ≠ 0`, then `ℓ/L` is rational. -/
theorem second_order_rational (f : ℕ → ℝ) (L ℓ : ℝ) (hL : L ≠ 0) (hf : Tendsto f atTop (𝓝 L))
    (hℓ : Tendsto (fun n : ℕ => (n : ℝ) * (f n - L)) atTop (𝓝 ℓ)) (U V : ℚ[X])
    (hV : ∀ n : ℕ, 1 ≤ n → V.eval (n : ℚ) ≠ 0)
    (hrec : ∀ n : ℕ, 1 ≤ n → f (n + 1) * ((V.eval (n : ℚ) : ℚ) : ℝ) = f n * ((U.eval (n : ℚ) : ℚ) : ℝ)) :
    ∃ r : ℚ, ℓ = L * r := by
  have hℓ' : Tendsto (fun n : ℕ => (n : ℝ) * (L - f n)) atTop (𝓝 (-ℓ)) :=
    hℓ.neg.congr (fun n => by ring)
  set Pq : ℚ[X] := X ^ 2 * (U - V) with hPq
  set P : ℝ[X] := Pq.map (algebraMap ℚ ℝ) with hP
  set Vr : ℝ[X] := V.map (algebraMap ℚ ℝ) with hVr
  have hV0 : V ≠ 0 := by
    intro h; apply hV 1 le_rfl; rw [h]; simp
  have hVr0 : Vr ≠ 0 := by
    rw [hVr]; exact (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hV0
  -- n² Δ_n = f n * P(n)/V(n)
  have hg : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ 2 * (f (n + 1) - f n) = f n * (P.eval (n : ℝ) / Vr.eval (n : ℝ)) := by
    intro n hn
    have h1 := hrec n hn
    have hv : ((V.eval (n : ℚ) : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hV n hn
    rw [hP, hVr, ← poly_eval_cast, ← poly_eval_cast, hPq]
    simp only [eval_mul, eval_pow, eval_X, eval_sub]
    push_cast
    field_simp
    linear_combination h1
  have hcomp : ∀ {l : Filter ℝ} (h : Tendsto (fun x => P.eval x / Vr.eval x) atTop l),
      Tendsto (fun n : ℕ => P.eval (n : ℝ) / Vr.eval (n : ℝ)) atTop l :=
    fun h => h.comp tendsto_natCast_atTop_atTop
  rcases lt_or_ge Vr.degree P.degree with hdeg | hdeg
  · -- degree too large: contradiction
    exfalso
    have hev : (fun n : ℕ => f n * (P.eval (n : ℝ) / Vr.eval (n : ℝ))) =ᶠ[atTop]
        (fun n : ℕ => (n : ℝ) ^ 2 * (f (n + 1) - f n)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn using (hg n hn).symm
    rcases le_or_gt 0 (P.leadingCoeff / Vr.leadingCoeff) with hs | hs
    · have h1 := hcomp (Polynomial.div_tendsto_atTop_of_degree_gt P Vr hdeg hVr0 hs)
      rcases lt_or_gt_of_ne hL with hL' | hL'
      · exact tail_atBot_contra f L (-ℓ) hf hℓ' ((hf.neg_mul_atTop hL' h1).congr' hev)
      · exact tail_atTop_contra f L (-ℓ) hf hℓ' ((hf.pos_mul_atTop hL' h1).congr' hev)
    · have h1 := hcomp (Polynomial.div_tendsto_atBot_of_degree_gt P Vr hdeg hVr0 hs.le)
      rcases lt_or_gt_of_ne hL with hL' | hL'
      · exact tail_atTop_contra f L (-ℓ) hf hℓ' ((hf.neg_mul_atBot hL' h1).congr' hev)
      · exact tail_atBot_contra f L (-ℓ) hf hℓ' ((hf.pos_mul_atBot hL' h1).congr' hev)
  · -- the rational function has a finite limit δ, which is rational
    set δq : ℚ := if Pq.degree = V.degree then Pq.leadingCoeff / V.leadingCoeff else 0 with hδq
    have hδ : Tendsto (fun n : ℕ => P.eval (n : ℝ) / Vr.eval (n : ℝ)) atTop (𝓝 (δq : ℝ)) := by
      have hdP : P.degree = Pq.degree := by rw [hP, degree_map]
      have hdV : Vr.degree = V.degree := by rw [hVr, degree_map]
      rcases eq_or_lt_of_le hdeg with he | hlt
      · have h := hcomp (Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq P Vr he)
        have hcond : Pq.degree = V.degree := by rw [← hdP, ← hdV]; exact he
        rw [hδq, if_pos hcond]
        rw [hP, hVr, leadingCoeff_map, leadingCoeff_map] at h
        push_cast; exact h
      · have h := hcomp (Polynomial.div_tendsto_atTop_zero_of_degree_lt P Vr hlt)
        have hcond : ¬ Pq.degree = V.degree := by
          rw [← hdP, ← hdV]; exact ne_of_lt hlt
        rw [hδq, if_neg hcond]; push_cast; exact h
    have hG : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (f (n + 1) - f n)) atTop (𝓝 (L * δq)) := by
      have := hf.mul hδ
      apply this.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn using (hg n hn).symm
    have h2 := tail_lim f L (L * δq) hf hG
    have := tendsto_nhds_unique hℓ' h2
    exact ⟨-δq, by push_cast; linarith⟩

lemma mu_irrational (r : ℚ) : Dd1 / Dd - 3 / 4 ≠ r := by
  intro h
  have hs1 : (1 : ℝ) - s0 ≠ 0 := by linarith [s0_lt_one]
  have hD : Dd ≠ 0 := by have := Dd_ge_one; linarith
  have e1 : Dd1 / Dd = C1 / (1 - s0) := by
    unfold Dd1; field_simp
  rw [e1] at h
  have hpi := Real.pi_pos
  have hp1 := Real.pi_gt_d2
  have hp2 := Real.pi_lt_d2
  have e2 : C1 / (1 - s0) = (80 - 24 * π) / (64 - 18 * π) := by
    unfold C1 s0
    have : (64 : ℝ) - 18 * π ≠ 0 := by linarith
    have : 3 * π ≠ 0 := by positivity
    field_simp; ring
  rw [e2] at h
  have hden : (64 : ℝ) - 18 * π ≠ 0 := by linarith
  set t : ℚ := r + 3 / 4 with ht
  have h2 : (80 - 24 * π) / (64 - 18 * π) = (t : ℝ) := by rw [ht]; push_cast; linarith
  have h' : (80 - 24 * π) = (t : ℝ) * (64 - 18 * π) := by
    rw [div_eq_iff hden] at h2; linarith
  by_cases h18 : (18 : ℚ) * t - 24 = 0
  · have : t = 4 / 3 := by linarith
    rw [this] at h'; push_cast at h'
    linarith
  · have hπ : π = ((64 * t - 80) / (18 * t - 24) : ℚ) := by
      have h18' : (18 : ℝ) * t - 24 ≠ 0 := by exact_mod_cast h18
      push_cast
      rw [eq_div_iff h18']
      linear_combination h'
    exact irrational_pi ⟨_, hπ.symm⟩

end A060897

end PartA4

section PartC1

open Finset OMA.S_oeis_a060897


namespace A060897

/-- Number of walks of length `n` from the origin, with every visited point in `A`, ending at `p`. -/
def NW (A : ℤ × ℤ → Prop) [DecidablePred A] : ℕ → ℤ × ℤ → ℕ
  | 0, p => if p = 0 then 1 else 0
  | n + 1, p => if A p then ∑ d : Fin 4, NW A n (p - stepVec d) else 0

lemma NW_zero (A : ℤ × ℤ → Prop) [DecidablePred A] (p : ℤ × ℤ) :
    NW A 0 p = if p = 0 then 1 else 0 := by rw [NW]

lemma NW_succ (A : ℤ × ℤ → Prop) [DecidablePred A] (n : ℕ) (p : ℤ × ℤ) :
    NW A (n + 1) p = if A p then ∑ d : Fin 4, NW A n (p - stepVec d) else 0 := by rw [NW]

lemma pos_zero {n : ℕ} (w : Fin n → Fin 4) : pos w 0 = 0 := by
  unfold pos; simp

lemma pos_snoc_le {n : ℕ} (w : Fin n → Fin 4) (d : Fin 4) (k : ℕ) (hk : k ≤ n) :
    pos (Fin.snoc (α := fun _ => Fin 4) w d) k = pos w k := by
  unfold pos
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]
  rw [if_neg (by omega), add_zero]

lemma pos_snoc_last {n : ℕ} (w : Fin n → Fin 4) (d : Fin 4) :
    pos (Fin.snoc (α := fun _ => Fin 4) w d) (n + 1) = pos w n + stepVec d := by
  unfold pos
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]
  rw [if_pos (by omega)]
  congr 1
  apply sum_congr rfl; intro i _
  rw [if_pos (by omega), if_pos i.isLt]

lemma card_eq_NW (A : ℤ × ℤ → Prop) [DecidablePred A] (hA : A 0) (n : ℕ) (p : ℤ × ℤ) :
    (univ.filter (fun w : Fin n → Fin 4 => (∀ k : Fin (n + 1), A (pos w k)) ∧ pos w n = p)).card
      = NW A n p := by
  induction n generalizing p with
  | zero =>
    rw [NW_zero]
    have hw : ∀ w : Fin 0 → Fin 4, pos w 0 = 0 := fun w => pos_zero w
    by_cases hp : p = 0
    · subst hp
      rw [if_pos rfl, card_eq_one]
      refine ⟨Fin.elim0, ?_⟩
      ext w
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro _; funext i; exact i.elim0
      · intro _
        refine ⟨fun k => ?_, hw w⟩
        have : (k : ℕ) = 0 := by omega
        rw [this, hw w]; exact hA
    · rw [if_neg hp, card_eq_zero, filter_eq_empty_iff]
      intro w _ h
      exact hp (h.2 ▸ (hw w).symm)
  | succ n ih =>
    rw [NW_succ, card_filter]
    rw [← (Fin.snocEquiv (fun _ => Fin 4)).sum_comp, Fintype.sum_prod_type]
    have key : ∀ (d : Fin 4) (w : Fin n → Fin 4),
        ((∀ k : Fin (n + 2), A (pos ((Fin.snocEquiv (fun _ => Fin 4)) (d, w)) k)) ∧
          pos ((Fin.snocEquiv (fun _ => Fin 4)) (d, w)) (n + 1) = p) ↔
        (A p ∧ ((∀ k : Fin (n + 1), A (pos w k)) ∧ pos w n = p - stepVec d)) := by
      intro d w
      have he : (Fin.snocEquiv (fun _ => Fin 4)) (d, w) = Fin.snoc (α := fun _ => Fin 4) w d := rfl
      rw [he, Fin.forall_fin_succ', pos_snoc_last]
      simp only [Fin.val_castSucc, Fin.val_last]
      have h1 : ∀ k : Fin (n + 1), pos (Fin.snoc (α := fun _ => Fin 4) w d) (k : ℕ) = pos w k :=
        fun k => pos_snoc_le w d k (by omega)
      simp only [h1, pos_snoc_last]
      constructor
      · rintro ⟨⟨h2, h3⟩, h4⟩
        refine ⟨h4 ▸ h3, h2, ?_⟩
        rw [← h4]; abel
      · rintro ⟨h2, h3, h4⟩
        have h5 : pos w n + stepVec d = p := by rw [h4]; abel
        exact ⟨⟨h3, h5 ▸ h2⟩, h5⟩
    simp_rw [key]
    by_cases hAp : A p
    · rw [if_pos hAp]
      apply sum_congr rfl; intro d _
      rw [← ih (p - stepVec d), card_filter]
      apply sum_congr rfl; intro w _
      simp [hAp]
    · rw [if_neg hAp]
      simp [hAp]

/-- The box `[-M, M]²`. -/
def box (M : ℕ) : Finset (ℤ × ℤ) := (Icc (-(M : ℤ)) M) ×ˢ (Icc (-(M : ℤ)) M)

lemma stepVec_abs (d : Fin 4) : |(stepVec d).1| + |(stepVec d).2| = 1 := by
  fin_cases d <;> simp [stepVec]

lemma pos_bound {n : ℕ} (w : Fin n → Fin 4) (k : ℕ) :
    |(pos w k).1| ≤ n ∧ |(pos w k).2| ≤ n := by
  unfold pos
  rw [Prod.fst_sum, Prod.snd_sum]
  have h1 : ∀ i : Fin n, |(if i.val < k then stepVec (w i) else 0).1| ≤ 1 := by
    intro i; split_ifs
    · have := stepVec_abs (w i); have := abs_nonneg (stepVec (w i)).2; linarith
    · simp
  have h2 : ∀ i : Fin n, |(if i.val < k then stepVec (w i) else 0).2| ≤ 1 := by
    intro i; split_ifs
    · have := stepVec_abs (w i); have := abs_nonneg (stepVec (w i)).1; linarith
    · simp
  constructor
  · calc |∑ i : Fin n, (if i.val < k then stepVec (w i) else 0).1|
        ≤ ∑ i : Fin n, |(if i.val < k then stepVec (w i) else 0).1| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (1 : ℤ) := sum_le_sum (fun i _ => h1 i)
      _ = n := by simp
  · calc |∑ i : Fin n, (if i.val < k then stepVec (w i) else 0).2|
        ≤ ∑ i : Fin n, |(if i.val < k then stepVec (w i) else 0).2| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (1 : ℤ) := sum_le_sum (fun i _ => h2 i)
      _ = n := by simp

lemma pos_mem_box {n : ℕ} (w : Fin n → Fin 4) : pos w n ∈ box n := by
  obtain ⟨h1, h2⟩ := pos_bound w n
  rw [abs_le] at h1 h2
  simp only [box, mem_product, mem_Icc]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma NW_support (A : ℤ × ℤ → Prop) [DecidablePred A] (m : ℕ) (p : ℤ × ℤ)
    (hp : (m : ℤ) < |p.1| + |p.2|) : NW A m p = 0 := by
  induction m generalizing p with
  | zero =>
    rw [NW_zero, if_neg]
    rintro rfl; simp at hp
  | succ m ih =>
    rw [NW_succ]
    split_ifs
    · apply sum_eq_zero; intro d _
      apply ih
      have h := stepVec_abs d
      have h1 := abs_sub (p.1) (stepVec d).1
      have h2 := abs_sub (p.2) (stepVec d).2
      have h3 : |p.1| ≤ |p.1 - (stepVec d).1| + |(stepVec d).1| := by
        have := abs_add_le (p.1 - (stepVec d).1) (stepVec d).1; simpa using this
      have h4 : |p.2| ≤ |p.2 - (stepVec d).2| + |(stepVec d).2| := by
        have := abs_add_le (p.2 - (stepVec d).2) (stepVec d).2; simpa using this
      simp only [Prod.fst_sub, Prod.snd_sub]
      push_cast at hp
      linarith
    · rfl

lemma NW_out_box (A : ℤ × ℤ → Prop) [DecidablePred A] (m M : ℕ) (hM : m ≤ M) (p : ℤ × ℤ)
    (hp : p ∉ box M) : NW A m p = 0 := by
  apply NW_support
  simp only [box, mem_product, mem_Icc, not_and_or, not_le] at hp
  have hM' : (m : ℤ) ≤ M := by exact_mod_cast hM
  have a1 := abs_nonneg p.1
  have a2 := abs_nonneg p.2
  rcases hp with (h | h) | (h | h)
  · have := neg_abs_le p.1; linarith
  · have := le_abs_self p.1; linarith
  · have := neg_abs_le p.2; linarith
  · have := le_abs_self p.2; linarith

lemma a_eq_sum (M : ℕ) (n : ℕ) (hM : n ≤ M) :
    a n = ∑ p ∈ box M, NW InQuadrants13 n p := by
  have h0 : InQuadrants13 0 := by simp [InQuadrants13]
  unfold a
  rw [card_eq_sum_card_fiberwise (f := fun w => pos w n) (t := box M)]
  · apply sum_congr rfl; intro p _
    rw [filter_filter]
    exact card_eq_NW InQuadrants13 h0 n p
  · intro w _
    show pos w n ∈ box M
    have h := pos_mem_box w
    simp only [box, mem_product, mem_Icc] at h ⊢
    have hM' : (n : ℤ) ≤ M := by exact_mod_cast hM
    exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩

end A060897

end PartC1

section PartC2

open Finset OMA.S_oeis_a060897


namespace A060897

/-- The closed first quadrant. -/
abbrev Q1 : ℤ × ℤ → Prop := fun p => 0 ≤ p.1 ∧ 0 ≤ p.2

abbrev RR : ℤ × ℤ → Prop := InQuadrants13

lemma sv0 : stepVec 0 = (1, 0) := rfl
lemma sv1 : stepVec 1 = (-1, 0) := rfl
lemma sv2 : stepVec 2 = (0, 1) := rfl
lemma sv3 : stepVec 3 = (0, -1) := rfl

lemma Q1_RR {p : ℤ × ℤ} (h : Q1 p) : RR p := by
  show 0 ≤ p.1 * p.2; exact mul_nonneg h.1 h.2

lemma RR_neg {p : ℤ × ℤ} : RR (-p) ↔ RR p := by
  show 0 ≤ (-p).1 * (-p).2 ↔ 0 ≤ p.1 * p.2
  simp

lemma RR_notQ1 {p : ℤ × ℤ} (h : RR p) (h' : ¬ Q1 p) : Q1 (-p) := by
  have h0 : 0 ≤ p.1 * p.2 := h
  simp only [Q1, not_and_or, not_le] at h'
  show 0 ≤ (-p).1 ∧ 0 ≤ (-p).2
  simp only [Prod.fst_neg, Prod.snd_neg, neg_nonneg]
  rcases h' with h1 | h1
  · constructor
    · linarith
    · by_contra h2; push_neg at h2; nlinarith
  · constructor
    · by_contra h2; push_neg at h2; nlinarith
    · linarith

lemma NW_off (A : ℤ × ℤ → Prop) [DecidablePred A] (hA : A 0) (m : ℕ) (p : ℤ × ℤ) (hp : ¬ A p) :
    NW A m p = 0 := by
  cases m with
  | zero => rw [NW_zero, if_neg]; rintro rfl; exact hp hA
  | succ m => rw [NW_succ, if_neg hp]

lemma RR0 : RR 0 := by show (0 : ℤ) ≤ 0 * 0; simp
lemma Q10 : Q1 0 := by simp [Q1]

lemma NW_RR_neg (m : ℕ) (p : ℤ × ℤ) : NW RR m (-p) = NW RR m p := by
  induction m generalizing p with
  | zero => simp [NW_zero]
  | succ m ih =>
    rw [NW_succ, NW_succ]
    by_cases hp : RR p
    · rw [if_pos (RR_neg.mpr hp), if_pos hp]
      simp only [Fin.sum_univ_four]
      have e0 : -p - stepVec 0 = -(p - stepVec 1) := by
        simp only [sv0, sv1]; ext <;> simp <;> ring
      have e1 : -p - stepVec 1 = -(p - stepVec 0) := by
        simp only [sv0, sv1]; ext <;> simp <;> ring
      have e2 : -p - stepVec 2 = -(p - stepVec 3) := by
        simp only [sv2, sv3]; ext <;> simp <;> ring
      have e3 : -p - stepVec 3 = -(p - stepVec 2) := by
        simp only [sv2, sv3]; ext <;> simp <;> ring
      rw [e0, e1, e2, e3, ih, ih, ih, ih]
      ring
    · rw [if_neg (fun h => hp (RR_neg.mp h)), if_neg hp]

/-- First-quadrant excursions: `c m = NW Q1 m 0`. -/
def cc (m : ℕ) : ℕ := NW Q1 m 0

lemma cc_succ (m : ℕ) : cc (m + 1) = NW Q1 m (1, 0) + NW Q1 m (0, 1) := by
  unfold cc
  rw [NW_succ, if_pos Q10]
  simp only [Fin.sum_univ_four, sv0, sv1, sv2, sv3]
  have h1 : NW Q1 m ((0 : ℤ × ℤ) - (1, 0)) = 0 := NW_off Q1 Q10 m _ (by simp [Q1])
  have h2 : NW Q1 m ((0 : ℤ × ℤ) - (0, 1)) = 0 := NW_off Q1 Q10 m _ (by simp [Q1])
  rw [h1, h2]
  have e1 : (0 : ℤ × ℤ) - (-1, 0) = (1, 0) := by ext <;> simp
  have e2 : (0 : ℤ × ℤ) - (0, -1) = (0, 1) := by ext <;> simp
  rw [e1, e2]; ring

lemma fin4 (d : Fin 4) : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by fin_cases d <;> simp

/-- Neighbours of a first-quadrant point that lie in the third quadrant only occur at the origin. -/
lemma nbr_Q3 (p : ℤ × ℤ) (hp : Q1 p) (d : Fin 4) (h : RR (p - stepVec d) ∧ ¬ Q1 (p - stepVec d)) :
    p = 0 := by
  obtain ⟨hx, hy⟩ := hp
  obtain ⟨hR, hQ⟩ := h
  have hR' : 0 ≤ (p - stepVec d).1 * (p - stepVec d).2 := hR
  simp only [Q1, not_and_or, not_le] at hQ
  rcases fin4 d with rfl | rfl | rfl | rfl <;>
    simp only [sv0, sv1, sv2, sv3, Prod.fst_sub, Prod.snd_sub] at hQ hR'
  · have hx0 : p.1 = 0 := by rcases hQ with h | h <;> omega
    rw [hx0] at hR'
    have : p.2 = 0 := by nlinarith
    exact Prod.ext hx0 this
  · rcases hQ with h | h <;> omega
  · have hy0 : p.2 = 0 := by rcases hQ with h | h <;> omega
    rw [hy0] at hR'
    have : p.1 = 0 := by nlinarith
    exact Prod.ext this hy0
  · rcases hQ with h | h <;> omega

theorem L_id (m : ℕ) (p : ℤ × ℤ) (hp : Q1 p) :
    NW RR m p = NW Q1 m p + ∑ j ∈ range m, cc (j + 1) * NW RR (m - 1 - j) p := by
  induction m generalizing p with
  | zero => simp [NW_zero]
  | succ m ih =>
    -- the bracket F
    set F : ℤ × ℤ → ℕ := fun q => NW Q1 m q + ∑ j ∈ range m, cc (j + 1) * NW RR (m - 1 - j) q with hF
    have hFq : ∀ q, F q + (if RR q ∧ ¬ Q1 q then NW Q1 m (-q) else 0) = NW RR m q := by
      intro q
      by_cases hq : Q1 q
      · rw [if_neg (fun h => h.2 hq), add_zero, hF]; exact (ih q hq).symm
      · by_cases hR : RR q
        · rw [if_pos ⟨hR, hq⟩]
          have h1 := ih (-q) (RR_notQ1 hR hq)
          simp only [NW_RR_neg] at h1
          rw [hF]; simp only
          rw [NW_off Q1 Q10 m q hq, zero_add, h1]; ring
        · rw [if_neg (fun h => hR h.1), add_zero, hF]; simp only
          rw [NW_off Q1 Q10 m q hq, NW_off RR RR0 m q hR, zero_add]
          apply sum_eq_zero; intro j _
          rw [NW_off RR RR0 _ q hR, mul_zero]
    have hE : ∑ d : Fin 4, (if RR (p - stepVec d) ∧ ¬ Q1 (p - stepVec d)
        then NW Q1 m (-(p - stepVec d)) else 0) = if p = 0 then cc (m + 1) else 0 := by
      by_cases hp0 : p = 0
      · subst hp0
        rw [if_pos rfl, cc_succ, Fin.sum_univ_four]
        have c0 : RR ((0 : ℤ × ℤ) - stepVec 0) ∧ ¬ Q1 ((0 : ℤ × ℤ) - stepVec 0) := by
          refine ⟨?_, ?_⟩
          · show (0 : ℤ) ≤ ((0 : ℤ × ℤ) - stepVec 0).1 * ((0 : ℤ × ℤ) - stepVec 0).2; simp [sv0]
          · simp [Q1, sv0]
        have c1 : ¬ (RR ((0 : ℤ × ℤ) - stepVec 1) ∧ ¬ Q1 ((0 : ℤ × ℤ) - stepVec 1)) := by simp [Q1, sv1]
        have c2 : RR ((0 : ℤ × ℤ) - stepVec 2) ∧ ¬ Q1 ((0 : ℤ × ℤ) - stepVec 2) := by
          refine ⟨?_, ?_⟩
          · show (0 : ℤ) ≤ ((0 : ℤ × ℤ) - stepVec 2).1 * ((0 : ℤ × ℤ) - stepVec 2).2; simp [sv2]
          · simp [Q1, sv2]
        have c3 : ¬ (RR ((0 : ℤ × ℤ) - stepVec 3) ∧ ¬ Q1 ((0 : ℤ × ℤ) - stepVec 3)) := by simp [Q1, sv3]
        rw [if_pos c0, if_neg c1, if_pos c2, if_neg c3]
        have e1 : -((0 : ℤ × ℤ) - stepVec 0) = (1, 0) := by ext <;> simp [sv0]
        have e2 : -((0 : ℤ × ℤ) - stepVec 2) = (0, 1) := by ext <;> simp [sv2]
        rw [e1, e2]; ring
      · rw [if_neg hp0]
        apply sum_eq_zero; intro d _
        rw [if_neg]
        intro h; exact hp0 (nbr_Q3 p hp d h)
    -- now compute
    have hRp : RR p := Q1_RR hp
    rw [NW_succ, if_pos hRp, NW_succ, if_pos hp]
    have hsplit : ∑ j ∈ range (m + 1), cc (j + 1) * NW RR (m + 1 - 1 - j) p
        = ∑ d : Fin 4, ∑ j ∈ range m, cc (j + 1) * NW RR (m - 1 - j) (p - stepVec d)
          + cc (m + 1) * (if p = 0 then 1 else 0) := by
      rw [sum_range_succ]
      congr 1
      · rw [sum_comm]
        apply sum_congr rfl; intro j hj
        rw [mem_range] at hj
        have e : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
        rw [e, NW_succ, if_pos hRp, mul_sum]
      · rw [show m + 1 - 1 - m = 0 by omega, NW_zero]
    rw [hsplit]
    have hsum := congrArg (fun f => f) (sum_congr rfl (fun d (_ : d ∈ (univ : Finset (Fin 4))) => hFq (p - stepVec d)))
    rw [sum_add_distrib, hE] at hsum
    rw [← hsum]
    simp only [hF]
    rw [sum_add_distrib]
    split_ifs <;> ring

/-- Points of `box M` in the first quadrant. -/
def boxQ (M : ℕ) : Finset (ℤ × ℤ) := (box M).filter Q1

lemma zero_mem_boxQ (M : ℕ) : (0 : ℤ × ℤ) ∈ boxQ M := by
  simp [boxQ, box, Q1]

lemma box_neg {M : ℕ} {p : ℤ × ℤ} (h : p ∈ box M) : -p ∈ box M := by
  simp only [box, mem_product, mem_Icc, Prod.fst_neg, Prod.snd_neg] at h ⊢
  omega

lemma a_plus_Z (m M : ℕ) (hm : m ≤ M) :
    a m + NW RR m 0 = 2 * ∑ p ∈ boxQ M, NW RR m p := by
  rw [a_eq_sum M m hm, ← sum_filter_add_sum_filter_not (box M) Q1]
  -- the third-quadrant part equals the first-quadrant part without the origin
  have h3 : ∑ p ∈ (box M).filter (fun p => ¬ Q1 p), NW RR m p
      = ∑ p ∈ (box M).filter (fun p => ¬ Q1 p ∧ RR p), NW RR m p := by
    symm
    apply sum_subset
    · intro p hp; simp only [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
    · intro p hp hp'
      simp only [mem_filter, not_and] at hp hp'
      apply NW_off RR RR0 m p
      intro hR; exact hp' hp.1 hp.2 hR
  have h4 : ∑ p ∈ (box M).filter (fun p => ¬ Q1 p ∧ RR p), NW RR m p
      = ∑ p ∈ (boxQ M).filter (fun p => p ≠ 0), NW RR m p := by
    apply sum_nbij' (fun p => -p) (fun p => -p)
    · intro p hp
      simp only [boxQ, mem_filter, coe_filter, Set.mem_ofPred_eq] at hp ⊢
      refine ⟨⟨box_neg hp.1, RR_notQ1 hp.2.2 hp.2.1⟩, ?_⟩
      intro h; apply hp.2.1; rw [neg_eq_zero] at h; rw [h]; exact Q10
    · intro p hp
      simp only [boxQ, mem_filter, coe_filter, Set.mem_ofPred_eq] at hp ⊢
      refine ⟨box_neg hp.1.1, ?_, RR_neg.mpr (Q1_RR hp.1.2)⟩
      intro h
      apply hp.2
      obtain ⟨h1a, h1b⟩ := hp.1.2
      obtain ⟨h2a, h2b⟩ := h
      rw [Prod.fst_neg] at h2a; rw [Prod.snd_neg] at h2b
      exact Prod.ext_iff.mpr ⟨by simp only [Prod.fst_zero]; omega, by simp only [Prod.snd_zero]; omega⟩
    · intro p _; simp
    · intro p _; simp
    · intro p _; exact (NW_RR_neg m p).symm
  have h5 : ∑ p ∈ boxQ M, NW RR m p = ∑ p ∈ (boxQ M).filter (fun p => p ≠ 0), NW RR m p + NW RR m 0 := by
    rw [← sum_filter_add_sum_filter_not (boxQ M) (fun p => p ≠ 0)]
    congr 1
    have : (boxQ M).filter (fun p => ¬ p ≠ 0) = {0} := by
      ext p; simp only [mem_filter, mem_singleton, not_not]
      constructor
      · exact fun h => h.2
      · intro h; subst h; exact ⟨zero_mem_boxQ M, rfl⟩
    rw [this, sum_singleton]
  rw [h3, h4]
  have : ∑ p ∈ (box M).filter Q1, NW RR m p = ∑ p ∈ boxQ M, NW RR m p := rfl
  rw [this, h5]
  ring

/-- Number of first-quadrant walks of length `m` (with the box `box M`, `M ≥ m`). -/
def qq (M m : ℕ) : ℕ := ∑ p ∈ boxQ M, NW Q1 m p

theorem a_rec (m : ℕ) :
    a m + cc m = 2 * qq m m + ∑ j ∈ range m, cc (j + 1) * a (m - 1 - j) := by
  have hSQ : ∀ k, ∑ p ∈ boxQ m, NW RR k p
      = qq m k + ∑ j ∈ range k, cc (j + 1) * ∑ p ∈ boxQ m, NW RR (k - 1 - j) p := by
    intro k
    unfold qq
    simp_rw [mul_sum]
    rw [sum_comm (s := range k), ← sum_add_distrib]
    apply sum_congr rfl; intro p hp
    have hq : Q1 p := (mem_filter.mp hp).2
    exact L_id k p hq
  have hZ : NW RR m 0 = cc m + ∑ j ∈ range m, cc (j + 1) * NW RR (m - 1 - j) 0 := L_id m 0 Q10
  have hA : ∀ j ∈ range m, a (m - 1 - j) + NW RR (m - 1 - j) 0
      = 2 * ∑ p ∈ boxQ m, NW RR (m - 1 - j) p :=
    fun j _ => a_plus_Z (m - 1 - j) m (by omega)
  have h0 := a_plus_Z m m le_rfl
  rw [hSQ m] at h0
  have h1 : ∑ j ∈ range m, cc (j + 1) * (2 * ∑ p ∈ boxQ m, NW RR (m - 1 - j) p)
      = ∑ j ∈ range m, cc (j + 1) * a (m - 1 - j)
        + ∑ j ∈ range m, cc (j + 1) * NW RR (m - 1 - j) 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro j hj
    rw [← hA j hj]; ring
  have h2 : 2 * (qq m m + ∑ j ∈ range m, cc (j + 1) * ∑ p ∈ boxQ m, NW RR (m - 1 - j) p)
      = 2 * qq m m + ∑ j ∈ range m, cc (j + 1) * (2 * ∑ p ∈ boxQ m, NW RR (m - 1 - j) p) := by
    rw [mul_add, mul_sum]; congr 1; apply sum_congr rfl; intro j _; ring
  rw [h2, h1, hZ] at h0
  omega

lemma NW_parity (A : ℤ × ℤ → Prop) [DecidablePred A] (m : ℕ) (p : ℤ × ℤ) (h : NW A m p ≠ 0) :
    ((m : ℤ) + p.1 + p.2) % 2 = 0 := by
  induction m generalizing p with
  | zero =>
    rw [NW_zero] at h; split_ifs at h with hp
    · subst hp; simp
    · exact absurd rfl h
  | succ m ih =>
    rw [NW_succ] at h; split_ifs at h with hA
    · obtain ⟨d, _, hd⟩ := exists_ne_zero_of_sum_ne_zero h
      have := ih _ hd
      push_cast
      rcases fin4 d with rfl | rfl | rfl | rfl <;>
        simp only [sv0, sv1, sv2, sv3, Prod.fst_sub, Prod.snd_sub] at this <;>
        simp at this <;> omega
    · exact absurd rfl h

lemma cc_odd (k : ℕ) : cc (2 * k + 1) = 0 := by
  by_contra h
  have := NW_parity Q1 (2 * k + 1) 0 h
  simp at this

end A060897

end PartC2

section PartC3

open Finset OMA.S_oeis_a060897


namespace A060897

/-- Binomial coefficient with an integer lower index (zero when negative). -/
def chooseZ (m : ℕ) (s : ℤ) : ℤ := if 0 ≤ s then (m.choose s.toNat : ℤ) else 0

lemma chooseZ_nat (m n : ℕ) : chooseZ m (n : ℤ) = (m.choose n : ℤ) := by
  simp [chooseZ]

lemma chooseZ_neg (m : ℕ) (s : ℤ) (hs : s < 0) : chooseZ m s = 0 := by
  simp [chooseZ, not_le.mpr hs]

lemma chooseZ_big (m : ℕ) (s : ℤ) (hs : (m : ℤ) < s) : chooseZ m s = 0 := by
  unfold chooseZ
  rw [if_pos (by omega)]
  have : m < s.toNat := by omega
  simp [Nat.choose_eq_zero_of_lt this]

lemma chooseZ_succ (m : ℕ) (s : ℤ) : chooseZ (m + 1) s = chooseZ m (s - 1) + chooseZ m s := by
  rcases lt_trichotomy s 0 with hs | hs | hs
  · rw [chooseZ_neg _ _ hs, chooseZ_neg _ _ (by omega), chooseZ_neg _ _ hs]; ring
  · subst hs; simp [chooseZ]
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, s = (t : ℤ) + 1 := ⟨(s - 1).toNat, by omega⟩
    have e : (t : ℤ) + 1 - 1 = (t : ℤ) := by ring
    rw [e, show (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) by push_cast; ring, chooseZ_nat, chooseZ_nat, chooseZ_nat,
      Nat.choose_succ_succ]
    push_cast; ring

lemma chooseZ_symm (m : ℕ) (s : ℤ) : chooseZ m ((m : ℤ) - s) = chooseZ m s := by
  rcases lt_or_ge s 0 with hs | hs
  · rw [chooseZ_neg _ _ hs, chooseZ_big _ _ (by omega)]
  rcases lt_or_ge (m : ℤ) s with hm | hm
  · rw [chooseZ_big _ _ hm, chooseZ_neg _ _ (by omega)]
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, s = (t : ℤ) := ⟨s.toNat, by omega⟩
  have ht : t ≤ m := by exact_mod_cast hm
  rw [show (m : ℤ) - (t : ℤ) = ((m - t : ℕ) : ℤ) by push_cast [ht]; ring, chooseZ_nat, chooseZ_nat,
    Nat.choose_symm ht]

/-- Free walks of length `m` from the origin to `(u, v)`. -/
def FF (m : ℕ) (u v : ℤ) : ℤ :=
  if ((m : ℤ) + u + v) % 2 = 0 then chooseZ m (((m : ℤ) + u + v) / 2) * chooseZ m (((m : ℤ) + u - v) / 2)
  else 0

lemma FF_succ (m : ℕ) (u v : ℤ) :
    FF (m + 1) u v = FF m (u - 1) v + FF m (u + 1) v + FF m u (v - 1) + FF m u (v + 1) := by
  unfold FF
  push_cast
  by_cases hp : ((m : ℤ) + 1 + u + v) % 2 = 0
  · rw [if_pos hp, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    set S := ((m : ℤ) + 1 + u + v) / 2 with hS
    set T := ((m : ℤ) + 1 + u - v) / 2 with hT
    have e1 : ((m : ℤ) + (u - 1) + v) / 2 = S - 1 := by omega
    have e2 : ((m : ℤ) + (u - 1) - v) / 2 = T - 1 := by omega
    have e3 : ((m : ℤ) + (u + 1) + v) / 2 = S := by omega
    have e4 : ((m : ℤ) + (u + 1) - v) / 2 = T := by omega
    have e5 : ((m : ℤ) + u + (v - 1)) / 2 = S - 1 := by omega
    have e6 : ((m : ℤ) + u - (v - 1)) / 2 = T := by omega
    have e7 : ((m : ℤ) + u + (v + 1)) / 2 = S := by omega
    have e8 : ((m : ℤ) + u - (v + 1)) / 2 = T - 1 := by omega
    rw [e1, e2, e3, e4, e5, e6, e7, e8, chooseZ_succ, chooseZ_succ]
    ring
  · rw [if_neg hp, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring

/-- The reflection-principle expression for first-quadrant walks. -/
def Refl (m : ℕ) (u v : ℤ) : ℤ :=
  FF m u v - FF m (-2 - u) v - FF m u (-2 - v) + FF m (-2 - u) (-2 - v)

lemma Refl_succ (m : ℕ) (u v : ℤ) :
    Refl (m + 1) u v = Refl m (u - 1) v + Refl m (u + 1) v + Refl m u (v - 1) + Refl m u (v + 1) := by
  unfold Refl
  simp only [FF_succ]
  have a1 : -2 - (u - 1) = -2 - u + 1 := by ring
  have a2 : -2 - (u + 1) = -2 - u - 1 := by ring
  have a3 : -2 - (v - 1) = -2 - v + 1 := by ring
  have a4 : -2 - (v + 1) = -2 - v - 1 := by ring
  rw [a1, a2, a3, a4]
  ring

lemma Refl_left (m : ℕ) (v : ℤ) : Refl m (-1) v = 0 := by
  unfold Refl; norm_num

lemma Refl_bot (m : ℕ) (u : ℤ) : Refl m u (-1) = 0 := by
  unfold Refl; norm_num

lemma FF_zero (u v : ℤ) : FF 0 u v = if u = 0 ∧ v = 0 then 1 else 0 := by
  unfold FF chooseZ
  simp only [Nat.cast_zero, zero_add]
  by_cases h : u = 0 ∧ v = 0
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg h]
    split_ifs with h1 h2 h3 <;> try rfl
    · have : (((u + v) / 2).toNat) ≠ 0 ∨ (((u - v) / 2).toNat) ≠ 0 := by omega
      rcases this with h4 | h4
      · simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero h4)]
      · simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero h4)]
    all_goals simp

lemma NW_Q1_eq_Refl (m : ℕ) (u v : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (NW Q1 m (u, v) : ℤ) = Refl m u v := by
  induction m generalizing u v with
  | zero =>
    rw [NW_zero]
    unfold Refl
    simp only [FF_zero]
    by_cases h : u = 0 ∧ v = 0
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have h' : (u, v) ≠ 0 := by intro h2; apply h; simp [Prod.ext_iff] at h2; exact h2
      rw [if_neg h', if_neg h, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  | succ m ih =>
    rw [NW_succ, if_pos ⟨hu, hv⟩, Refl_succ]
    simp only [Fin.sum_univ_four, sv0, sv1, sv2, sv3]
    push_cast
    have p0 : (u, v) - (1, 0) = (u - 1, v) := by ext <;> simp
    have p1 : (u, v) - (-1, 0) = (u + 1, v) := by ext <;> simp
    have p2 : (u, v) - (0, 1) = (u, v - 1) := by ext <;> simp
    have p3 : (u, v) - (0, -1) = (u, v + 1) := by ext <;> simp
    rw [p0, p1, p2, p3, ih (u + 1) v (by omega) hv, ih u (v + 1) hu (by omega)]
    have hl : (NW Q1 m (u - 1, v) : ℤ) = Refl m (u - 1) v := by
      rcases eq_or_lt_of_le hu with h | h
      · subst h
        rw [NW_off Q1 Q10 m _ (by simp [Q1])]
        simp [Refl_left]
      · exact ih (u - 1) v (by omega) hv
    have hb : (NW Q1 m (u, v - 1) : ℤ) = Refl m u (v - 1) := by
      rcases eq_or_lt_of_le hv with h | h
      · subst h
        rw [NW_off Q1 Q10 m _ (by simp [Q1])]
        simp [Refl_bot]
      · exact ih u (v - 1) hu (by omega)
    rw [hl, hb]

lemma FF_at (m : ℕ) (u v S T : ℤ) (h1 : (m : ℤ) + u + v = 2 * S) (h2 : (m : ℤ) + u - v = 2 * T) :
    FF m u v = chooseZ m S * chooseZ m T := by
  unfold FF
  rw [if_pos (by omega)]
  congr 2 <;> omega

lemma chooseZ_2k_sub (k j : ℕ) : chooseZ (2 * k) ((k : ℤ) - j) = ((2 * k).choose (k + j) : ℤ) := by
  have := chooseZ_symm (2 * k) ((k + j : ℕ) : ℤ)
  rw [chooseZ_nat] at this
  rw [← this]; congr 1; push_cast; ring

/-- First-quadrant excursions of length `2k`, as a binomial identity. -/
lemma cc_even (k : ℕ) :
    (cc (2 * k) : ℤ) + 2 * ((2 * k).choose (k + 1) : ℤ) ^ 2
      = ((2 * k).choose k : ℤ) ^ 2 + ((2 * k).choose k : ℤ) * ((2 * k).choose (k + 2) : ℤ) := by
  have h := NW_Q1_eq_Refl (2 * k) 0 0 le_rfl le_rfl
  have h0 : ((0 : ℤ), (0 : ℤ)) = (0 : ℤ × ℤ) := rfl
  rw [h0] at h
  unfold cc
  rw [h]
  unfold Refl
  rw [FF_at (2 * k) 0 0 k k (by push_cast; ring) (by push_cast; ring),
    FF_at (2 * k) (-2 - 0) 0 (k - 1) (k - 1) (by push_cast; ring) (by push_cast; ring),
    FF_at (2 * k) 0 (-2 - 0) (k - 1) (k + 1) (by push_cast; ring) (by push_cast; ring),
    FF_at (2 * k) (-2 - 0) (-2 - 0) (k - 2) k (by push_cast; ring) (by push_cast; ring)]
  have s1 : chooseZ (2 * k) ((k : ℤ) - 1) = ((2 * k).choose (k + 1) : ℤ) := by
    have := chooseZ_2k_sub k 1; push_cast at this; exact this
  have s2 : chooseZ (2 * k) ((k : ℤ) - 2) = ((2 * k).choose (k + 2) : ℤ) := by
    have := chooseZ_2k_sub k 2; push_cast at this; exact this
  have s3 : chooseZ (2 * k) ((k : ℤ) + 1) = ((2 * k).choose (k + 1) : ℤ) := by
    rw [← chooseZ_nat]; push_cast; ring_nf
  rw [s1, s2, s3, chooseZ_nat]
  ring

end A060897

end PartC3

section PartC4

open Finset OMA.S_oeis_a060897


namespace A060897

lemma FF_symm (m : ℕ) (u v : ℤ) : FF m u v = FF m v u := by
  unfold FF
  by_cases h : ((m : ℤ) + u + v) % 2 = 0
  · rw [if_pos h, if_pos (by omega)]
    have e1 : ((m : ℤ) + v + u) / 2 = ((m : ℤ) + u + v) / 2 := by ring_nf
    have e2 : ((m : ℤ) + v - u) / 2 = (m : ℤ) - ((m : ℤ) + u - v) / 2 := by omega
    rw [e1, e2, chooseZ_symm]
  · rw [if_neg h, if_neg (by omega)]

lemma Refl_symm (m : ℕ) (u v : ℤ) : Refl m u v = Refl m v u := by
  unfold Refl
  rw [FF_symm m u v, FF_symm m (-2 - u) v, FF_symm m u (-2 - v), FF_symm m (-2 - u) (-2 - v)]
  ring

/-- `gq m s = C(m,s)² - C(m,s-1) C(m,s+1)`. -/
def gq (m : ℕ) (s : ℤ) : ℤ := chooseZ m s ^ 2 - chooseZ m (s - 1) * chooseZ m (s + 1)

lemma Refl_axis (m : ℕ) (j : ℤ) :
    Refl m 0 j = gq m (((m : ℤ) + j + 1) / 2) - gq m (((m : ℤ) + (j + 1) + 1) / 2) := by
  by_cases h : ((m : ℤ) + j) % 2 = 0
  · obtain ⟨s, hs⟩ : ∃ s : ℤ, (m : ℤ) + j = 2 * s := ⟨((m : ℤ) + j) / 2, by omega⟩
    have e1 : ((m : ℤ) + j + 1) / 2 = s := by omega
    have e2 : ((m : ℤ) + (j + 1) + 1) / 2 = s + 1 := by omega
    rw [e1, e2]
    unfold Refl gq
    rw [FF_at m 0 j s ((m : ℤ) - s) (by omega) (by omega),
      FF_at m (-2 - 0) j (s - 1) ((m : ℤ) - (s + 1)) (by omega) (by omega),
      FF_at m 0 (-2 - j) ((m : ℤ) - (s + 1)) (s + 1) (by omega) (by omega),
      FF_at m (-2 - 0) (-2 - j) ((m : ℤ) - (s + 2)) s (by omega) (by omega)]
    rw [chooseZ_symm, chooseZ_symm, chooseZ_symm]
    have e3 : s + 1 - 1 = s := by ring
    have e4 : s + 1 + 1 = s + 2 := by ring
    rw [e3, e4]
    ring
  · have e1 : ((m : ℤ) + j + 1) / 2 = ((m : ℤ) + (j + 1) + 1) / 2 := by omega
    rw [e1, sub_self]
    unfold Refl FF
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring

lemma gq_big (m : ℕ) (s : ℤ) (hs : (m : ℤ) < s) : gq m s = 0 := by
  unfold gq
  rw [chooseZ_big _ _ hs, chooseZ_big m (s + 1) (by omega)]; ring

lemma X_formula (m M : ℕ) (hM : m + 1 ≤ M) :
    ∑ j ∈ range M, (NW Q1 m (0, (j : ℤ)) : ℤ) = gq m (((m : ℤ) + 1) / 2) := by
  have h : ∀ j ∈ range M, (NW Q1 m (0, (j : ℤ)) : ℤ)
      = gq m (((m : ℤ) + (j : ℤ) + 1) / 2) - gq m (((m : ℤ) + ((j + 1 : ℕ) : ℤ) + 1) / 2) := by
    intro j _
    rw [NW_Q1_eq_Refl m 0 j le_rfl (by positivity), Refl_axis]
    push_cast; ring_nf
  rw [sum_congr rfl h, sum_range_sub' (fun j : ℕ => gq m (((m : ℤ) + (j : ℤ) + 1) / 2))]
  simp only [Nat.cast_zero, add_zero]
  rw [gq_big m (((m : ℤ) + (M : ℤ) + 1) / 2) (by omega), sub_zero]

lemma X_formula' (m M : ℕ) (hM : m + 1 ≤ M) :
    ∑ i ∈ range M, (NW Q1 m ((i : ℤ), 0) : ℤ) = gq m (((m : ℤ) + 1) / 2) := by
  rw [← X_formula m M hM]
  apply sum_congr rfl; intro i _
  rw [NW_Q1_eq_Refl m _ _ (by positivity) le_rfl, NW_Q1_eq_Refl m _ _ le_rfl (by positivity), Refl_symm]

/-- First-quadrant walks, as a double sum over `[0, M)²`. -/
def Qs (M m : ℕ) : ℤ := ∑ i ∈ range M, ∑ j ∈ range M, (NW Q1 m ((i : ℤ), (j : ℤ)) : ℤ)

lemma NW_Q1_far (m i j : ℕ) (h : m < i ∨ m < j) : NW Q1 m ((i : ℤ), (j : ℤ)) = 0 := by
  apply NW_support
  rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ i), abs_of_nonneg (by positivity : (0 : ℤ) ≤ j)]
  omega

lemma Qs_indep (m M : ℕ) (hM : m + 1 ≤ M) : Qs M m = Qs (m + 1) m := by
  unfold Qs
  symm
  have hsub : range (m + 1) ⊆ range M := range_subset_range.mpr hM
  rw [sum_subset hsub]
  · apply sum_congr rfl; intro i hi
    apply sum_subset hsub
    intro j _ hj
    rw [mem_range, not_lt] at hj
    rw [NW_Q1_far m i j (by omega)]; rfl
  · intro i _ hi
    rw [mem_range, not_lt] at hi
    apply sum_eq_zero; intro j _
    rw [NW_Q1_far m i j (by omega)]; rfl

lemma NW_Q1_succ_nat (m i j : ℕ) :
    (NW Q1 (m + 1) ((i : ℤ), (j : ℤ)) : ℤ) =
      (NW Q1 m ((i : ℤ) - 1, (j : ℤ)) : ℤ) + NW Q1 m ((i : ℤ) + 1, (j : ℤ))
        + NW Q1 m ((i : ℤ), (j : ℤ) - 1) + NW Q1 m ((i : ℤ), (j : ℤ) + 1) := by
  rw [NW_succ, if_pos ⟨by positivity, by positivity⟩]
  simp only [Fin.sum_univ_four, sv0, sv1, sv2, sv3]
  have p0 : ((i : ℤ), (j : ℤ)) - (1, 0) = ((i : ℤ) - 1, (j : ℤ)) := by ext <;> simp
  have p1 : ((i : ℤ), (j : ℤ)) - (-1, 0) = ((i : ℤ) + 1, (j : ℤ)) := by ext <;> simp
  have p2 : ((i : ℤ), (j : ℤ)) - (0, 1) = ((i : ℤ), (j : ℤ) - 1) := by ext <;> simp
  have p3 : ((i : ℤ), (j : ℤ)) - (0, -1) = ((i : ℤ), (j : ℤ) + 1) := by ext <;> simp
  rw [p0, p1, p2, p3]; push_cast; ring

/-- shift sums: `Σ_{i<M} f(i-1) = Σ_{i<M} f i` when `f(-1) = 0` and `f(M-1) = 0`. -/
lemma shift_down (f : ℤ → ℤ) (M : ℕ) (h0 : f (-1) = 0) (hM : f (M : ℤ) = 0) :
    ∑ i ∈ range (M + 1), f ((i : ℤ) - 1) = ∑ i ∈ range (M + 1), f (i : ℤ) := by
  rw [sum_range_succ', sum_range_succ]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.cast_zero, zero_sub, h0, hM]

lemma shift_up (f : ℤ → ℤ) (M : ℕ) (hM : f (M : ℤ) = 0) :
    ∑ i ∈ range M, f ((i : ℤ) + 1) = ∑ i ∈ range M, f (i : ℤ) - f 0 := by
  have h := sum_range_succ' (fun i : ℕ => f (i : ℤ)) M
  rw [sum_range_succ] at h
  simp only [hM, add_zero, Nat.cast_add, Nat.cast_one, Nat.cast_zero] at h
  linarith

lemma Qs_rec (m : ℕ) : Qs (m + 3) (m + 1) = 4 * Qs (m + 3) m - 2 * gq m (((m : ℤ) + 1) / 2) := by
  unfold Qs
  simp_rw [NW_Q1_succ_nat]
  simp only [sum_add_distrib]
  have hoff1 : ∀ j : ℤ, (NW Q1 m (-1, j) : ℤ) = 0 := fun j => by
    rw [NW_off Q1 Q10 m _ (by simp [Q1])]; rfl
  have hoff2 : ∀ i : ℤ, (NW Q1 m (i, -1) : ℤ) = 0 := fun i => by
    rw [NW_off Q1 Q10 m _ (by simp [Q1])]; rfl
  have hfar1 : ∀ j : ℤ, (NW Q1 m (((m + 2 : ℕ) : ℤ), j) : ℤ) = 0 := fun j => by
    rw [NW_support]; · rfl
    push_cast; have := abs_nonneg j; rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ (m:ℤ) + 2)]; omega
  have hfar2 : ∀ i : ℤ, (NW Q1 m (i, ((m + 2 : ℕ) : ℤ)) : ℤ) = 0 := fun i => by
    rw [NW_support]; · rfl
    push_cast; have := abs_nonneg i; rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ (m:ℤ) + 2)]; omega
  have hfar1' : ∀ j : ℤ, (NW Q1 m (((m + 3 : ℕ) : ℤ), j) : ℤ) = 0 := fun j => by
    rw [NW_support]; · rfl
    push_cast; have := abs_nonneg j; rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ (m:ℤ) + 3)]; omega
  have hfar2' : ∀ i : ℤ, (NW Q1 m (i, ((m + 3 : ℕ) : ℤ)) : ℤ) = 0 := fun i => by
    rw [NW_support]; · rfl
    push_cast; have := abs_nonneg i; rw [abs_of_nonneg (by positivity : (0:ℤ) ≤ (m:ℤ) + 3)]; omega
  -- term 1: shift in i down
  have t1 : ∑ i ∈ range (m + 3), ∑ j ∈ range (m + 3), (NW Q1 m ((i : ℤ) - 1, (j : ℤ)) : ℤ)
      = ∑ i ∈ range (m + 3), ∑ j ∈ range (m + 3), (NW Q1 m ((i : ℤ), (j : ℤ)) : ℤ) := by
    rw [sum_comm, sum_comm (s := range (m + 3)) (t := range (m + 3))
      (f := fun i j => (NW Q1 m ((i : ℤ), (j : ℤ)) : ℤ))]
    apply sum_congr rfl; intro j _
    exact shift_down (fun x => (NW Q1 m (x, (j : ℤ)) : ℤ)) (m + 2) (hoff1 _) (hfar1 _)
  have t2 : ∑ i ∈ range (m + 3), ∑ j ∈ range (m + 3), (NW Q1 m ((i : ℤ) + 1, (j : ℤ)) : ℤ)
      = ∑ i ∈ range (m + 3), ∑ j ∈ range (m + 3), (NW Q1 m ((i : ℤ), (j : ℤ)) : ℤ)
        - ∑ j ∈ range (m + 3), (NW Q1 m (0, (j : ℤ)) : ℤ) := by
    rw [sum_comm, sum_comm (s := range (m + 3)) (t := range (m + 3))
      (f := fun i j => (NW Q1 m ((i : ℤ), (j : ℤ)) : ℤ)), ← sum_sub_distrib]
    apply sum_congr rfl; intro j _
    exact shift_up (fun x => (NW Q1 m (x, (j : ℤ)) : ℤ)) (m + 3) (hfar1' _)
  have t3 : ∑ i ∈ range (m + 3), ∑ j ∈ range (m + 3), (NW Q1 m ((i : ℤ), (j : ℤ) - 1) : ℤ)
      = ∑ i ∈ range (m + 3), ∑ j ∈ range (m + 3), (NW Q1 m ((i : ℤ), (j : ℤ)) : ℤ) := by
    apply sum_congr rfl; intro i _
    exact shift_down (fun y => (NW Q1 m ((i : ℤ), y) : ℤ)) (m + 2) (hoff2 _) (hfar2 _)
  have t4 : ∑ i ∈ range (m + 3), ∑ j ∈ range (m + 3), (NW Q1 m ((i : ℤ), (j : ℤ) + 1) : ℤ)
      = ∑ i ∈ range (m + 3), ∑ j ∈ range (m + 3), (NW Q1 m ((i : ℤ), (j : ℤ)) : ℤ)
        - ∑ i ∈ range (m + 3), (NW Q1 m ((i : ℤ), 0) : ℤ) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl; intro i _
    exact shift_up (fun y => (NW Q1 m ((i : ℤ), y) : ℤ)) (m + 3) (hfar2' _)
  rw [t1, t2, t3, t4, X_formula m (m + 3) (by omega), X_formula' m (m + 3) (by omega)]
  ring

/-- Closed form for first-quadrant walks: `C(m, ⌊m/2⌋) C(m+1, ⌊(m+1)/2⌋)`. -/
def Qf (m : ℕ) : ℤ := chooseZ m ((m : ℤ) / 2) * chooseZ (m + 1) (((m : ℤ) + 1) / 2)

lemma Qf_eval (m : ℕ) (a b : ℤ) (ha : (m : ℤ) / 2 = a) (hb : ((m : ℤ) + 1) / 2 = b) :
    Qf m = chooseZ m a * chooseZ (m + 1) b := by
  unfold Qf; rw [ha, hb]

lemma Qf_rec (m : ℕ) : Qf (m + 1) = 4 * Qf m - 2 * gq m (((m : ℤ) + 1) / 2) := by
  unfold gq
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · -- m = 2r
    rw [Qf_eval (2 * r + 1) r (r + 1) (by push_cast; omega) (by push_cast; omega),
      Qf_eval (2 * r) r r (by push_cast; omega) (by push_cast; omega)]
    have e : ((2 * r : ℕ) : ℤ) + 1 = 2 * (r : ℤ) + 1 := by push_cast; ring
    rw [show (((2 * r : ℕ) : ℤ) + 1) / 2 = (r : ℤ) by push_cast; omega]
    set x := chooseZ (2 * r) (r : ℤ) with hx
    set y := chooseZ (2 * r) ((r : ℤ) + 1) with hy
    have hD : chooseZ (2 * r) ((r : ℤ) - 1) = y := by
      rw [hy, ← chooseZ_symm (2 * r) ((r : ℤ) + 1)]; congr 1; push_cast; ring
    have hA : chooseZ (2 * r + 1) (r : ℤ) = y + x := by rw [chooseZ_succ, hD]
    have hB : chooseZ (2 * r + 1) ((r : ℤ) + 1) = y + x := by
      rw [← hA, ← chooseZ_symm (2 * r + 1) (r : ℤ)]; congr 1; push_cast; ring
    have hC : chooseZ (2 * r + 1 + 1) ((r : ℤ) + 1) = 2 * (y + x) := by
      rw [chooseZ_succ, show (r : ℤ) + 1 - 1 = r by ring, hA, hB]; ring
    rw [hA, hC, hD]
    ring
  · -- m = 2r+1
    rw [Qf_eval (2 * r + 1 + 1) (r + 1) (r + 1) (by push_cast; omega) (by push_cast; omega),
      Qf_eval (2 * r + 1) r (r + 1) (by push_cast; omega) (by push_cast; omega)]
    rw [show (((2 * r + 1 : ℕ) : ℤ) + 1) / 2 = (r : ℤ) + 1 by push_cast; omega]
    set X := chooseZ (2 * r + 1) (r : ℤ) with hX
    set Y := chooseZ (2 * r + 1) ((r : ℤ) - 1) with hY
    have h1 : chooseZ (2 * r + 1) ((r : ℤ) + 1) = X := by
      rw [hX, ← chooseZ_symm (2 * r + 1) (r : ℤ)]; congr 1; push_cast; ring
    have h2 : chooseZ (2 * r + 1) ((r : ℤ) + 1 + 1) = Y := by
      rw [hY, ← chooseZ_symm (2 * r + 1) ((r : ℤ) - 1)]; congr 1; push_cast; ring
    have h3 : chooseZ (2 * r + 1 + 1) ((r : ℤ) + 1) = 2 * X := by
      rw [chooseZ_succ, show (r : ℤ) + 1 - 1 = r by ring, h1]; ring
    have h4 : chooseZ (2 * r + 1 + 1) (r : ℤ) = Y + X := by rw [chooseZ_succ]
    have h5 : chooseZ (2 * r + 1 + 1 + 1) ((r : ℤ) + 1) = 3 * X + Y := by
      rw [chooseZ_succ, show (r : ℤ) + 1 - 1 = r by ring, h4, h3]; ring
    have h6 : (r : ℤ) + 1 - 1 = r := by ring
    rw [h6, h1, h2, h3, h5]
    ring

lemma Qs_closed (m : ℕ) : Qs (m + 1) m = Qf m := by
  induction m with
  | zero =>
    unfold Qs Qf
    rw [range_one, sum_singleton, sum_singleton, NW_zero]
    simp [chooseZ]
  | succ m ih =>
    rw [← Qs_indep (m + 1) (m + 3) (by omega), Qs_rec, Qs_indep m (m + 3) (by omega), ih, Qf_rec]

end A060897

end PartC4

section PartC5

open Finset OMA.S_oeis_a060897 Real Filter Topology


namespace A060897

lemma qq_eq_Qs (m : ℕ) : (qq m m : ℤ) = Qs (m + 1) m := by
  unfold qq Qs
  push_cast
  rw [← sum_product (s := range (m + 1)) (t := range (m + 1))
    (f := fun x : ℕ × ℕ => (NW Q1 m ((x.1 : ℤ), (x.2 : ℤ)) : ℤ))]
  apply sum_nbij' (fun p : ℤ × ℤ => ((p.1.toNat, p.2.toNat) : ℕ × ℕ))
    (fun x : ℕ × ℕ => (((x.1 : ℤ), (x.2 : ℤ)) : ℤ × ℤ))
  · intro p hp
    simp only [boxQ, box, mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_ofPred_eq] at hp
    simp only [mem_product, mem_range, coe_product, coe_range, Set.mem_prod, Set.mem_Iio]
    omega
  · intro x hx
    simp only [mem_product, mem_range, coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hx
    simp only [boxQ, box, mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_ofPred_eq]
    omega
  · intro p hp
    simp only [boxQ, box, mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_ofPred_eq] at hp
    ext <;> simp <;> omega
  · intro x _; simp
  · intro p hp
    simp only [boxQ, box, mem_filter, mem_product, mem_Icc, coe_filter, Set.mem_ofPred_eq] at hp
    have e1 : ((p.1.toNat : ℕ) : ℤ) = p.1 := by omega
    have e2 : ((p.2.toNat : ℕ) : ℤ) = p.2 := by omega
    simp only [e1, e2]

lemma invW (n : ℕ) : 1 / W n = (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) ^ 2 / 16 ^ n := by
  induction n with
  | zero => simp [W_zero]
  | succ n ih =>
    have hW := W_pos n
    have hc : ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ)
        = 2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    have hc' : (Nat.centralBinom (n + 1) : ℝ) = 2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) / ((n : ℝ) + 1) := by
      rw [eq_div_iff (by positivity)]; push_cast at hc; linarith
    rw [W_succ', hc']
    have : 1 / (W n * ((2 * (n : ℝ) + 2) ^ 2 / ((2 * n + 1) * (2 * n + 3))))
        = (1 / W n) * ((2 * n + 1) * (2 * n + 3)) / (2 * (n : ℝ) + 2) ^ 2 := by
      field_simp
    rw [this, ih]
    push_cast
    field_simp
    ring

lemma qt_formula (n : ℕ) :
    qt n = (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) ^ 2 / (((n : ℝ) + 1) * 16 ^ n) := by
  unfold qt
  have hW := W_pos n
  rw [show (1 : ℝ) / (((n : ℝ) + 1) * W n) = (1 / W n) / ((n : ℝ) + 1) by rw [div_div, mul_comm], invW]
  field_simp

lemma ct_formula (k : ℕ) :
    ct k = 2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) ^ 2
      / (((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2) * 16 ^ k) := by
  unfold ct
  have h := invW k
  have hW := W_pos k
  field_simp
  field_simp at h
  nlinarith [h]

lemma q_even_value (n : ℕ) :
    ((qq (2 * n) (2 * n) : ℕ) : ℝ) = (Nat.centralBinom n : ℝ) ^ 2 * (2 * (n : ℝ) + 1) / ((n : ℝ) + 1) := by
  have h1 := qq_eq_Qs (2 * n)
  rw [Qs_closed, Qf_eval (2 * n) n n (by push_cast; omega) (by push_cast; omega)] at h1
  have h2 : chooseZ (2 * n + 1) (n : ℤ) = chooseZ (2 * n) ((n : ℤ) - 1) + chooseZ (2 * n) (n : ℤ) := by
    rw [chooseZ_succ]
  have h3 := chooseZ_2k_sub n 1
  push_cast at h3
  rw [h2, h3, chooseZ_nat] at h1
  have h4 := Nat.choose_succ_right_eq (2 * n) n
  have h5 : 2 * n - n = n := by omega
  rw [h5] at h4
  have h6 : (((2 * n).choose (n + 1) : ℕ) : ℝ) = ((2 * n).choose n : ℝ) * n / ((n : ℝ) + 1) := by
    rw [eq_div_iff (by positivity)]; exact_mod_cast h4
  have h7 : ((qq (2 * n) (2 * n) : ℕ) : ℝ) = ((2 * n).choose n : ℝ) * (((2 * n).choose (n + 1) : ℝ) + ((2 * n).choose n : ℝ)) := by
    exact_mod_cast h1
  rw [h7, h6, Nat.centralBinom_eq_two_mul_choose]
  field_simp
  ring

lemma cc_even_value (k : ℕ) :
    ((cc (2 * k) : ℕ) : ℝ) = 2 * (2 * (k : ℝ) + 1) * (Nat.centralBinom k : ℝ) ^ 2
      / (((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 2)) := by
  have h := cc_even k
  have hR : ((cc (2 * k) : ℕ) : ℝ) + 2 * (((2 * k).choose (k + 1) : ℕ) : ℝ) ^ 2
      = (((2 * k).choose k : ℕ) : ℝ) ^ 2 + (((2 * k).choose k : ℕ) : ℝ) * (((2 * k).choose (k + 2) : ℕ) : ℝ) := by
    exact_mod_cast h
  have hy : (((2 * k).choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) = (((2 * k).choose k : ℕ) : ℝ) * k := by
    have := Nat.choose_succ_right_eq (2 * k) k
    rw [show 2 * k - k = k by omega] at this
    exact_mod_cast this
  have hz : (((2 * k).choose (k + 2) : ℕ) : ℝ) * ((k : ℝ) + 2)
      = (((2 * k).choose (k + 1) : ℕ) : ℝ) * ((k : ℝ) - 1) := by
    have := Nat.choose_succ_right_eq (2 * k) (k + 1)
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp
    · rw [show 2 * k - (k + 1) = k - 1 by omega] at this
      have e : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub h0]; simp
      have h' := congrArg (fun t : ℕ => (t : ℝ)) this
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, e] at h'
      rw [show (k : ℝ) + 2 = (k : ℝ) + 1 + 1 by ring]; exact h'
  set x : ℝ := (((2 * k).choose k : ℕ) : ℝ)
  set y : ℝ := (((2 * k).choose (k + 1) : ℕ) : ℝ)
  set z : ℝ := (((2 * k).choose (k + 2) : ℕ) : ℝ)
  have hy' : y = x * k / ((k : ℝ) + 1) := by rw [eq_div_iff (by positivity)]; exact hy
  have hz' : z = y * ((k : ℝ) - 1) / ((k : ℝ) + 2) := by rw [eq_div_iff (by positivity)]; exact hz
  have hcc : ((cc (2 * k) : ℕ) : ℝ) = x ^ 2 + x * z - 2 * y ^ 2 := by linarith
  rw [hcc, hz', hy', Nat.centralBinom_eq_two_mul_choose]
  field_simp
  ring

lemma sum_range_two_mul (h : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ range (2 * n), h j = ∑ i ∈ range n, (h (2 * i) + h (2 * i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

lemma a_zero : a 0 = 1 := by
  rw [a_eq_sum 0 0 le_rfl]
  have : box 0 = {(0, 0)} := by
    ext p; simp [box, Prod.ext_iff]
  rw [this, sum_singleton, NW_zero]; rfl

lemma a_even_rec (n : ℕ) (hn : 1 ≤ n) :
    a (2 * n) = 2 * qq (2 * n) (2 * n) + ∑ i ∈ range (n - 1), cc (2 * i + 2) * a (2 * n - 2 - 2 * i) := by
  have h := a_rec (2 * n)
  rw [sum_range_two_mul (fun j => cc (j + 1) * a (2 * n - 1 - j)) n] at h
  have h2 : ∀ i ∈ range n, cc (2 * i + 1) * a (2 * n - 1 - 2 * i) + cc (2 * i + 1 + 1) * a (2 * n - 1 - (2 * i + 1))
      = cc (2 * i + 2) * a (2 * n - 2 - 2 * i) := by
    intro i _
    rw [cc_odd, zero_mul, zero_add]
    congr 2; omega
  rw [sum_congr rfl h2] at h
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ, show 2 * (n' + 1) - 2 - 2 * n' = 0 by omega, a_zero, mul_one,
    show 2 * n' + 2 = 2 * (n' + 1) by ring] at h
  rw [show n' + 1 - 1 = n' by omega]
  omega

/-- The normalised even terms. -/
def bT (n : ℕ) : ℝ := if n = 0 then 0 else (a (2 * n) : ℝ) / 16 ^ n
def qT (n : ℕ) : ℝ := if n = 0 then 0 else 2 * qt n
def cT (k : ℕ) : ℝ := if k = 0 then 0 else ct k

lemma bT_rec (n : ℕ) : bT n = qT n + ∑ p ∈ antidiagonal n, cT p.1 * bT p.2 := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => cT i * bT j)]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; simp [bT, qT, cT]
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ', sum_range_succ]
  have hc0 : cT 0 = 0 := by simp [cT]
  have hb0 : bT 0 = 0 := by simp [bT]
  rw [hc0, zero_mul, add_zero, Nat.sub_self, hb0, mul_zero, add_zero]
  have hL : bT (n' + 1) = (a (2 * (n' + 1)) : ℝ) / 16 ^ (n' + 1) := by
    unfold bT; rw [if_neg (by omega)]
  have hQ : qT (n' + 1) = 2 * qt (n' + 1) := by unfold qT; rw [if_neg (by omega)]
  rw [hL, hQ]
  have hrec := a_even_rec (n' + 1) (by omega)
  rw [show n' + 1 - 1 = n' by omega] at hrec
  have hcast : (a (2 * (n' + 1)) : ℝ) = 2 * (qq (2 * (n' + 1)) (2 * (n' + 1)) : ℝ)
      + ∑ i ∈ range n', (cc (2 * i + 2) : ℝ) * (a (2 * (n' + 1) - 2 - 2 * i) : ℝ) := by
    exact_mod_cast hrec
  rw [hcast, add_div, sum_div]
  congr 1
  · rw [q_even_value, qt_formula]
    field_simp
  · apply sum_congr rfl; intro i hi
    rw [mem_range] at hi
    have hc : cT (i + 1) = ct (i + 1) := by unfold cT; rw [if_neg (by omega)]
    have hb : bT (n' + 1 - (i + 1)) = (a (2 * (n' - i)) : ℝ) / 16 ^ (n' - i) := by
      unfold bT; rw [if_neg (by omega), show n' + 1 - (i + 1) = n' - i by omega]
    rw [hc, hb]
    have e2 : 2 * (n' + 1) - 2 - 2 * i = 2 * (n' - i) := by omega
    have e3 : 2 * i + 2 = 2 * (i + 1) := by ring
    rw [e2, e3, cc_even_value, ct_formula]
    have e4 : (16 : ℝ) ^ (n' + 1) = 16 ^ (i + 1) * 16 ^ (n' - i) := by
      rw [← pow_add]; congr 1; omega
    rw [e4]
    push_cast
    field_simp

lemma dd_rec' (n : ℕ) : dd n = (if n = 0 then 1 else 0) + ∑ p ∈ antidiagonal n, cT p.1 * dd p.2 := by
  rw [dd_rec n, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => cT i * dd j), sum_range_succ']
  simp only [cT, if_pos, ite_true, zero_mul, add_zero, Nat.succ_ne_zero, if_false]
  congr 1
  rw [← sum_range_reflect]
  apply sum_congr rfl; intro i hi
  rw [mem_range] at hi
  rw [show n - (n - 1 - i) = i + 1 by omega, show n - (i + 1) = n - 1 - i by omega]

lemma bT_eq_beta (n : ℕ) (hn : 1 ≤ n) : bT n = β n := by
  let B : PowerSeries ℝ := PowerSeries.mk bT
  let Q : PowerSeries ℝ := PowerSeries.mk qT
  let C : PowerSeries ℝ := PowerSeries.mk cT
  let D : PowerSeries ℝ := PowerSeries.mk dd
  have e1 : B = Q + C * B := by
    ext m; simp only [B, Q, C, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mul]; exact bT_rec m
  have e2 : D = 1 + C * D := by
    ext m
    simp only [D, C, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_one]
    rw [dd_rec' m]
  have e3 : B = Q * D := by linear_combination D * e1 - B * e2
  have h := congrArg (PowerSeries.coeff n) e3
  simp only [B, Q, D, PowerSeries.coeff_mk, PowerSeries.coeff_mul] at h
  rw [h, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => qT i * dd j), sum_range_succ']
  simp only [qT, if_pos, ite_true, zero_mul, add_zero, Nat.succ_ne_zero, if_false]
  unfold β
  rw [mul_sum, ← sum_range_reflect]
  apply sum_congr rfl; intro i hi
  rw [mem_range] at hi
  rw [show n - 1 - i + 1 = n - i by omega, show n - (n - i) = i by omega]
  ring

end A060897

open A060897 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a060897.main) := by
  rintro ⟨P, Q, R, S, h1, h2⟩
  -- f n = n * β n, which equals n a(2n)/16^n for n ≥ 1
  set f : ℕ → ℝ := fun n => (n : ℝ) * β n with hf
  have hb : ∀ n : ℕ, 1 ≤ n → β n = (a (2 * n) : ℝ) / 16 ^ n := by
    intro n hn; rw [← bT_eq_beta n hn, bT, if_neg (by omega)]
  set ℓ0 : ℝ := 4 / π * (Dd1 - 3 / 4 * Dd) with hℓ0
  have hasymp : Tendsto (fun n : ℕ => (n : ℝ) * (f n - Lc)) atTop (𝓝 ℓ0) := beta_asymp
  have hLc : Lc ≠ 0 := by
    unfold Lc; have := Dd_ge_one; have := Real.pi_pos; positivity
  have hflim : Tendsto f atTop (𝓝 Lc) := by
    have h0 : Tendsto (fun n : ℕ => ((n : ℝ) * (f n - Lc)) * (1 / (n : ℝ))) atTop (𝓝 (ℓ0 * 0)) :=
      hasymp.mul (tendsto_const_div_atTop_nhds_zero_nat 1)
    rw [mul_zero] at h0
    have h1' : Tendsto (fun n : ℕ => f n - Lc) atTop (𝓝 0) := by
      apply h0.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (n : ℝ) ≠ 0 := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                               linarith
      field_simp
    simpa using h1'.add_const Lc
  -- the polynomials U, V
  set U : Polynomial ℚ := (Polynomial.X + 1) * P.comp (Polynomial.X + 1) * R with hU
  set V : Polynomial ℚ := 16 * Polynomial.X * Q.comp (Polynomial.X + 1) * S with hV
  have hVne : ∀ n : ℕ, 1 ≤ n → V.eval (n : ℚ) ≠ 0 := by
    intro n hn
    have hq := (h1 (n + 1) (by omega)).1
    have hs := (h2 n).1
    rw [hV]
    simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat]
    push_cast at hq
    have : (n : ℚ) ≠ 0 := by have : (1 : ℚ) ≤ n := by exact_mod_cast hn
                             linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) this) hq) hs
  have hrec : ∀ n : ℕ, 1 ≤ n →
      f (n + 1) * ((V.eval (n : ℚ) : ℚ) : ℝ) = f n * ((U.eval (n : ℚ) : ℚ) : ℝ) := by
    intro n hn
    have e1 := (h1 (n + 1) (by omega)).2
    have e2 := (h2 n).2
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega] at e1
    have e1' : (a (2 * (n + 1)) : ℝ) * ((Q.eval ((n : ℚ) + 1) : ℚ) : ℝ)
        = (a (2 * n + 1) : ℝ) * ((P.eval ((n : ℚ) + 1) : ℚ) : ℝ) := by
      have := congrArg (fun t : ℚ => (t : ℝ)) e1; push_cast at this ⊢; exact this
    have e2' : (a (2 * n + 1) : ℝ) * ((S.eval (n : ℚ) : ℚ) : ℝ)
        = (a (2 * n) : ℝ) * ((R.eval (n : ℚ) : ℚ) : ℝ) := by
      have := congrArg (fun t : ℚ => (t : ℝ)) e2; push_cast at this ⊢; exact this
    simp only [hf, hU, hV, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    rw [hb n hn, hb (n + 1) (by omega)]
    push_cast
    have h16 : (16 : ℝ) ^ (n + 1) = 16 * 16 ^ n := by ring
    rw [h16]
    field_simp
    linear_combination ((S.eval (n : ℚ) : ℚ) : ℝ) * e1' + ((P.eval ((n : ℚ) + 1) : ℚ) : ℝ) * e2'
  obtain ⟨r, hr⟩ := second_order_rational f Lc ℓ0 hLc hflim hasymp U V hVne hrec
  apply mu_irrational r
  have hD : Dd ≠ 0 := by have := Dd_ge_one; linarith
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [hℓ0] at hr
  unfold Lc at hr
  field_simp at hr
  field_simp
  linarith

end PartC5

