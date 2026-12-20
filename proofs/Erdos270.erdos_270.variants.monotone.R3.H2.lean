-- Credit: @longvvy
import OMAReductions.R_Erdos270_erdos_270_variants_monotone_R3

/-! Proof of `OMA.R_Erdos270_erdos_270_variants_monotone_R3.H2`:
strict rational brackets, height cap `f n ≤ (q.den + 1) * n`, and
binomial/lcm jump bound for monotone Erdős 270 series with rational sum. -/

open Filter Finset BigOperators Erdos270

namespace Erdos270H2Proof

private def d (v k : ℕ) : ℕ := (v + 1).ascFactorial k

private lemma d_pos (v k : ℕ) : 0 < d v k :=
  Nat.ascFactorial_pos v k

private lemma d_eq_prod (v k : ℕ) :
    d v k = ∏ i ∈ Finset.Icc (v + 1) (v + k), i := by
  induction k with
  | zero =>
    simp [d]
  | succ k ih =>
    rw [d, Nat.ascFactorial_succ, ← d, ih]
    have hle : v + 1 ≤ v + k + 1 := by omega
    rw [show v + (k + 1) = v + k + 1 by omega, Finset.prod_Icc_succ_top hle]
    ring

private lemma d_succ_right (v k : ℕ) :
    d v (k + 1) = (v + 1 + k) * d v k := by
  rw [d_eq_prod, d_eq_prod, show v + (k + 1) = v + k + 1 by omega,
    Finset.prod_Icc_succ_top (by omega)]
  ring

private lemma d_succ_left (v k : ℕ) :
    d v (k + 1) = (v + 1) * d (v + 1) k := by
  rw [d_eq_prod, d_eq_prod]
  rw [show Finset.Icc (v + 1) (v + (k + 1)) =
      insert (v + 1) (Finset.Icc (v + 1 + 1) (v + 1 + k)) by
        ext j; simp; omega]
  rw [Finset.prod_insert (by simp)]

private lemma d_add_right (v a b : ℕ) :
    d v (a + b) = d v a * d (v + a) b := by
  rw [d_eq_prod, d_eq_prod, d_eq_prod, ← Finset.prod_union]
  · congr 1; ext j; simp; omega
  · rw [Finset.disjoint_left]; intro j hj1 hj2; simp at hj1 hj2; omega

private lemma d_dvd_of_le (v a b : ℕ) (h : a ≤ b) :
    d v a ∣ d v b := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [d_add_right]
  exact dvd_mul_right _ _

private lemma d_mono_right (v a b : ℕ) (h : a ≤ b) :
    d v a ≤ d v b := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [d_add_right]
  exact Nat.le_mul_of_pos_right _ (d_pos _ _)

private lemma d_strictMono_right (v a b : ℕ) (hv : 1 ≤ v ∨ 1 ≤ a) (h : a < b) :
    d v a < d v b := by
  have hd_pos : 0 < d v a := d_pos v a
  have hfac : 2 ≤ v + 1 + a := by omega
  calc
    d v a = 1 * d v a := (one_mul _).symm
    _ < (v + 1 + a) * d v a := Nat.mul_lt_mul_of_pos_right (by omega) hd_pos
    _ = d v (a + 1) := (d_succ_right v a).symm
    _ ≤ d v b := d_mono_right v (a + 1) b h

private lemma d_step_dvd (c i : ℕ) :
    d i (c * i) ∣ d (i + 1) (c * (i + 1)) := by
  rw [d_eq_prod, d_eq_prod]
  have hcm : c * i ≤ c * (i + 1) := Nat.mul_le_mul_left c (by omega)
  have h1 : (i + 1) * ∏ j ∈ Finset.Icc (i + 2) (i + 1 + c * (i + 1)), j =
      ∏ j ∈ Finset.Icc (i + 1) (i + 1 + c * (i + 1)), j := by
    rw [show Finset.Icc (i + 1) (i + 1 + c * (i + 1)) =
        insert (i + 1) (Finset.Icc (i + 2) (i + 1 + c * (i + 1))) by
          ext j; simp; omega]
    rw [Finset.prod_insert (by simp)]
  have hsplit :
      ∏ j ∈ Finset.Icc (i + 1) (i + 1 + c * (i + 1)), j =
        (∏ j ∈ Finset.Icc (i + 1) (i + c * i), j) *
          (∏ j ∈ Finset.Icc (i + c * i + 1) (i + 1 + c * (i + 1)), j) := by
    rw [← Finset.prod_union]
    · congr 1; ext j; simp; omega
    · rw [Finset.disjoint_left]; intro j hj1 hj2; simp at hj1 hj2; omega
  have hlast :
      ∏ j ∈ Finset.Icc (i + c * i + 1) (i + 1 + c * (i + 1)), j =
        (∏ j ∈ Finset.Icc (i + c * i + 1) (i + c * i + c), j) * ((c + 1) * (i + 1)) := by
    rw [show i + 1 + c * (i + 1) = (i + c * i + c) + 1 by ring,
      Finset.prod_Icc_succ_top (by omega)]
    congr 1; ring
  have heq :
      (i + 1) * ∏ j ∈ Finset.Icc (i + 2) (i + 1 + c * (i + 1)), j =
        (i + 1) * ((∏ j ∈ Finset.Icc (i + 1) (i + c * i), j) *
          ((∏ j ∈ Finset.Icc (i + c * i + 1) (i + c * i + c), j) * (c + 1))) := by
    rw [h1, hsplit, hlast]; ring
  have hcancel :
      ∏ j ∈ Finset.Icc (i + 2) (i + 1 + c * (i + 1)), j =
        (∏ j ∈ Finset.Icc (i + 1) (i + c * i), j) *
          ((∏ j ∈ Finset.Icc (i + c * i + 1) (i + c * i + c), j) * (c + 1)) :=
    Nat.eq_of_mul_eq_mul_left (Nat.succ_pos i) heq
  rw [show i + 1 + 1 = i + 2 by omega, hcancel]
  exact dvd_mul_right _ _

private lemma d_mul_dvd_of_le (c i n : ℕ) (h : i ≤ n) :
    d i (c * i) ∣ d n (c * n) := by
  induction h with
  | refl => exact dvd_rfl
  | @step m _ ih => exact ih.trans (d_step_dvd c m)

private lemma factorial_mul_d (v k : ℕ) :
    v.factorial * d v k = (v + k).factorial := by
  induction k with
  | zero => simp [d]
  | succ k ih =>
    rw [d_succ_right, show v + (k + 1) = v + k + 1 by omega, Nat.factorial_succ]
    calc
      v.factorial * ((v + 1 + k) * d v k)
          = (v + k + 1) * (v.factorial * d v k) := by ring
      _ = (v + k + 1) * (v + k).factorial := by rw [ih]

private lemma d_eq_factorial_mul_choose (v k : ℕ) :
    d v k = k.factorial * (v + k).choose k := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos v)
  rw [factorial_mul_d]
  have hch := Nat.choose_mul_factorial_mul_factorial (show k ≤ v + k by omega)
  rw [show v + k - k = v by omega] at hch
  linarith

private lemma pow_le_d (v k : ℕ) :
    (v + 1) ^ k ≤ d v k := by
  induction k with
  | zero => simp [d]
  | succ k ih =>
    rw [pow_succ, d_succ_right]
    calc
      (v + 1) ^ k * (v + 1) ≤ d v k * (v + 1) := Nat.mul_le_mul_right _ ih
      _ ≤ d v k * (v + 1 + k) := Nat.mul_le_mul_left _ (by omega)
      _ = (v + 1 + k) * d v k := mul_comm _ _

private lemma choose_dvd_lcm_Icc (m k : ℕ) (hkm : k ≤ m) :
    m.choose k ∣ (Finset.Icc 1 m).lcm id := by
  by_cases hm : m = 0
  · subst hm
    have hk : k = 0 := by omega
    subst hk
    simp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hpos : m.choose k ≠ 0 := (Nat.choose_pos hkm).ne'
  have hlcm_pos : (Finset.Icc 1 m).lcm id ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    intro x hx
    simp only [Finset.mem_Icc] at hx
    exact (show x ≠ 0 by omega)
  rw [← Nat.factorization_le_iff_dvd hpos hlcm_pos]
  intro p
  by_cases hp : p.Prime
  · set e := (m.choose k).factorization p
    by_cases he : e = 0
    · simp [he]
    · have hpe_le : p ^ e ≤ m := Nat.pow_factorization_choose_le hm_pos
      have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
      have hmem : p ^ e ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hpe_pos, hpe_le⟩
      have hdvd : p ^ e ∣ (Finset.Icc 1 m).lcm id := Finset.dvd_lcm hmem
      exact (hp.pow_dvd_iff_le_factorization hlcm_pos).mp hdvd
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma term_eq_inv_d (f : ℕ → ℕ) (k : ℕ) :
    (∏ i ∈ Finset.Icc (k + 2) (k + 1 + f (k + 1)), (i : ℝ))⁻¹ =
      ((d (k + 1) (f (k + 1)) : ℕ) : ℝ)⁻¹ := by
  have heq : ∏ i ∈ Finset.Icc (k + 2) (k + 1 + f (k + 1)), (i : ℝ) =
      ((d (k + 1) (f (k + 1)) : ℕ) : ℝ) := by
    rw [d_eq_prod]
    push_cast
    rfl
  rw [heq]

private lemma telescope_step (v h : ℕ) (hh : 2 ≤ h) :
    ((d v h : ℕ) : ℝ)⁻¹ =
      (((h - 1) * d v (h - 1) : ℕ) : ℝ)⁻¹ -
        (((h - 1) * d (v + 1) (h - 1) : ℕ) : ℝ)⁻¹ := by
  have h1 : d v h = (v + h) * d v (h - 1) := by
    have := d_succ_right v (h - 1)
    rw [show h - 1 + 1 = h by omega, show v + 1 + (h - 1) = v + h by omega] at this
    exact this
  have h2 : d v h = (v + 1) * d (v + 1) (h - 1) := by
    have := d_succ_left v (h - 1)
    rw [show h - 1 + 1 = h by omega] at this
    exact this
  have hd0 : (d v (h - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (d_pos _ _).ne'
  have hd1 : (d (v + 1) (h - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (d_pos _ _).ne'
  have hd : (d v h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (d_pos _ _).ne'
  have hhm : ((h - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1R : (d v h : ℝ) = ((v : ℝ) + (h : ℝ)) * (d v (h - 1) : ℝ) := by exact_mod_cast h1
  have h2R : (d v h : ℝ) = ((v : ℝ) + 1) * (d (v + 1) (h - 1) : ℝ) := by exact_mod_cast h2
  have hhmR : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ h)]; simp
  push_cast
  field_simp [hd0, hd1, hd, hhm]
  rw [hhmR]
  have hkey : (d v (h - 1) : ℝ) * (d v h : ℝ) - (d (v + 1) (h - 1) : ℝ) * (d v h : ℝ) =
      (d v (h - 1) : ℝ) * ((v : ℝ) + 1) * (d (v + 1) (h - 1) : ℝ) -
        (d (v + 1) (h - 1) : ℝ) * ((v : ℝ) + (h : ℝ)) * (d v (h - 1) : ℝ) := by
    rw [show (d v (h - 1) : ℝ) * (d v h : ℝ) =
        (d v (h - 1) : ℝ) * (((v : ℝ) + 1) * (d (v + 1) (h - 1) : ℝ)) by rw [h2R]]
    rw [show (d (v + 1) (h - 1) : ℝ) * (d v h : ℝ) =
        (d (v + 1) (h - 1) : ℝ) * (((v : ℝ) + (h : ℝ)) * (d v (h - 1) : ℝ)) by rw [h1R]]
    ring
  linarith

private lemma hasSum_const_height (n h : ℕ) (hh : 2 ≤ h) :
    HasSum (fun k : ℕ => ((d (n + k) h : ℕ) : ℝ)⁻¹)
      ((((h - 1) * d n (h - 1) : ℕ) : ℝ)⁻¹) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => inv_nonneg.mpr (Nat.cast_nonneg _))]
  have hsum : ∀ M : ℕ,
      ∑ k ∈ Finset.range M, ((d (n + k) h : ℕ) : ℝ)⁻¹ =
        (((h - 1) * d n (h - 1) : ℕ) : ℝ)⁻¹ -
          (((h - 1) * d (n + M) (h - 1) : ℕ) : ℝ)⁻¹ := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, telescope_step (n + M) h hh,
        show n + M + 1 = n + (M + 1) by omega]
      ring
  simp_rw [hsum]
  have htend : Tendsto (fun M : ℕ => (((h - 1) * d (n + M) (h - 1) : ℕ) : ℝ)⁻¹) atTop (nhds 0) := by
    refine squeeze_zero (fun M => inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    intro M
    rw [one_div]
    refine inv_anti₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1) ?_
    have hle : M + 1 ≤ (h - 1) * d (n + M) (h - 1) := by
      have hd_ge : n + M + 1 ≤ d (n + M) (h - 1) := by
        have h1 := d_mono_right (n + M) 1 (h - 1) (by omega)
        rw [show d (n + M) 1 = n + M + 1 by rw [d, Nat.ascFactorial_succ]; simp] at h1
        exact h1
      calc
        M + 1 ≤ n + M + 1 := by omega
        _ ≤ d (n + M) (h - 1) := hd_ge
        _ ≤ (h - 1) * d (n + M) (h - 1) := Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast hle
  simpa using tendsto_const_nhds.sub htend

private lemma bracket_nat_lt (q pre : ℚ) (D M : ℕ)
    (hD : 0 < D) (hM : 0 < M)
    (hpre_int : ∃ z : ℤ, (D : ℚ) * pre = z)
    (hlo : pre < q) (hhi : q < pre + (M : ℚ)⁻¹) :
    M < q.den * D := by
  obtain ⟨z, hz⟩ := hpre_int
  have hmul_int : ((q.den * D : ℕ) : ℚ) * (q - pre) = ((D : ℤ) * q.num - (q.den : ℤ) * z : ℤ) := by
    push_cast
    have hq : (q.den : ℚ) * q = (q.num : ℚ) := by
      rw [mul_comm, Rat.mul_den_eq_num]
    calc
      (q.den : ℚ) * (D : ℚ) * (q - pre)
          = (D : ℚ) * ((q.den : ℚ) * q) - (q.den : ℚ) * ((D : ℚ) * pre) := by ring
      _ = (D : ℚ) * (q.num : ℚ) - (q.den : ℚ) * (z : ℚ) := by rw [hq, hz]
      _ = _ := by ring
  have hpos : (0 : ℚ) < ((q.den * D : ℕ) : ℚ) * (q - pre) :=
    mul_pos (Nat.cast_pos.mpr (Nat.mul_pos q.den_pos hD)) (sub_pos.mpr hlo)
  have hzpos : (0 : ℤ) < (D : ℤ) * q.num - (q.den : ℤ) * z := by
    rw [hmul_int] at hpos
    exact_mod_cast hpos
  have hge1 : (1 : ℚ) ≤ ((q.den * D : ℕ) : ℚ) * (q - pre) := by
    rw [hmul_int]
    exact_mod_cast hzpos
  have hlt : ((q.den * D : ℕ) : ℚ) * (q - pre) < ((q.den * D : ℕ) : ℚ) * (M : ℚ)⁻¹ := by
    refine mul_lt_mul_of_pos_left ?_ (Nat.cast_pos.mpr (Nat.mul_pos q.den_pos hD))
    linarith
  have h1lt : (1 : ℚ) < ((q.den * D : ℕ) : ℚ) * (M : ℚ)⁻¹ := lt_of_le_of_lt hge1 hlt
  have hMpos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  have hMlt : (M : ℚ) < ((q.den * D : ℕ) : ℚ) := by
    have := mul_lt_mul_of_pos_right h1lt hMpos
    field_simp [hMpos.ne'] at this
    linarith
  exact_mod_cast hMlt

private lemma mul_sum_inv_is_int (s : Finset ℕ) (g : ℕ → ℕ) (D : ℕ)
    (hpos : ∀ i ∈ s, 0 < g i)
    (hdvd : ∀ i ∈ s, g i ∣ D) :
    ∃ z : ℤ, (D : ℚ) * (∑ i ∈ s, ((g i : ℕ) : ℚ)⁻¹) = z := by
  refine ⟨∑ i ∈ s, ((D / g i : ℕ) : ℤ), ?_⟩
  rw [Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hg_dvd := hdvd i hi
  have hg0 : g i ≠ 0 := (hpos i hi).ne'
  have hq : (D : ℚ) = ((D / g i : ℕ) : ℚ) * ((g i : ℕ) : ℚ) := by
    exact_mod_cast (Nat.div_mul_cancel hg_dvd).symm
  have hg0Q : ((g i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg0
  rw [hq, Int.cast_natCast]
  field_simp [hg0Q]

end Erdos270H2Proof

open Erdos270H2Proof in
theorem OMA.solution : OMA.R_Erdos270_erdos_270_variants_monotone_R3.H2 := by
  intro f hf hft hf1 q hq
  -- Summability of the full series (from constant height 2 upper bound)
  have hge2 : ∀ k : ℕ, 2 ≤ f (k + 1) := fun k => by
    calc 2 = f 1 := hf1.symm
      _ ≤ f (k + 1) := hf (by omega)
  have hsum_full : Summable (fun k : ℕ => ((d (k + 1) (f (k + 1)) : ℕ) : ℝ)⁻¹) := by
    have hdom : Summable (fun k : ℕ => ((d (k + 1) 2 : ℕ) : ℝ)⁻¹) := by
      have h0 := (hasSum_const_height 1 2 (by norm_num)).summable
      simpa only [add_comm 1] using h0
    refine Summable.of_nonneg_of_le
      (fun k => inv_nonneg.mpr (Nat.cast_nonneg _))
      (fun k => inv_anti₀ (Nat.cast_pos.mpr (d_pos _ _))
        (Nat.cast_le.mpr (d_mono_right (k + 1) 2 (f (k + 1)) (hge2 k))))
      hdom
  have hseries_eq : series f = ∑' k : ℕ, ((d (k + 1) (f (k + 1)) : ℕ) : ℝ)⁻¹ := by
    unfold series
    congr 1; ext k; exact term_eq_inv_d f k
  -- First prove the two strict rational brackets for all n ≥ 1
  have hbrackets : ∀ n : ℕ, 1 ≤ n →
      let h := f n
      let pre : ℚ := ∑ i ∈ Finset.range (n - 1), ((d (i + 1) (f (i + 1)) : ℕ) : ℚ)⁻¹
      pre + ((d n h : ℕ) : ℚ)⁻¹ < q ∧
        q < pre + ((((h - 1) * d n (h - 1) : ℕ) : ℚ)⁻¹) := by
    intro n hn
    dsimp only
    set h := f n
    set pre : ℚ := ∑ i ∈ Finset.range (n - 1), ((d (i + 1) (f (i + 1)) : ℕ) : ℚ)⁻¹
    have hh2 : 2 ≤ h := by
      calc 2 = f 1 := hf1.symm
        _ ≤ f n := hf hn
    have hpreR : (pre : ℝ) = ∑ i ∈ Finset.range (n - 1), ((d (i + 1) (f (i + 1)) : ℕ) : ℝ)⁻¹ := by
      simp [pre]
    have hqR : (q : ℝ) = ∑' k : ℕ, ((d (k + 1) (f (k + 1)) : ℕ) : ℝ)⁻¹ := by
      rw [← hseries_eq, hq]
    -- Lower bracket
    have hloR : (pre : ℝ) + ((d n h : ℕ) : ℝ)⁻¹ < (q : ℝ) := by
      rw [hqR, ← hsum_full.sum_add_tsum_nat_add n]
      have hsplit : ∑ i ∈ Finset.range n, ((d (i + 1) (f (i + 1)) : ℕ) : ℝ)⁻¹ =
          (pre : ℝ) + ((d n h : ℕ) : ℝ)⁻¹ := by
        rw [show n = (n - 1) + 1 by omega, Finset.sum_range_succ, ← hpreR]
        simp [show n - 1 + 1 = n by omega, h]
      rw [hsplit]
      have htail_pos : 0 < ∑' k : ℕ, ((d (k + n + 1) (f (k + n + 1)) : ℕ) : ℝ)⁻¹ := by
        have htsum : Summable (fun k : ℕ => ((d (k + n + 1) (f (k + n + 1)) : ℕ) : ℝ)⁻¹) :=
          hsum_full.comp_injective (add_left_injective n)
        exact htsum.tsum_pos (fun k => inv_nonneg.mpr (Nat.cast_nonneg _)) 0
          (inv_pos.mpr (Nat.cast_pos.mpr (d_pos _ _)))
      linarith
    -- Upper bracket
    have hhiR : (q : ℝ) < (pre : ℝ) + ((((h - 1) * d n (h - 1) : ℕ) : ℝ)⁻¹) := by
      rw [hqR, ← hsum_full.sum_add_tsum_nat_add (n - 1), ← hpreR]
      suffices ∑' k : ℕ, ((d (k + (n - 1) + 1) (f (k + (n - 1) + 1)) : ℕ) : ℝ)⁻¹ <
          ((((h - 1) * d n (h - 1) : ℕ) : ℝ)⁻¹) by linarith
      rw [← (hasSum_const_height n h hh2).tsum_eq]
      have htsum_l : Summable (fun k : ℕ => ((d (k + (n - 1) + 1) (f (k + (n - 1) + 1)) : ℕ) : ℝ)⁻¹) :=
        hsum_full.comp_injective (add_left_injective (n - 1))
      have htsum_r : Summable (fun k : ℕ => ((d (n + k) h : ℕ) : ℝ)⁻¹) :=
        (hasSum_const_height n h hh2).summable
      have heq_idx : ∀ k : ℕ, k + (n - 1) + 1 = n + k := fun k => by omega
      obtain ⟨N, hN⟩ := (tendsto_atTop.mp hft (h + 1)).exists
      have hle_pt : ∀ k : ℕ,
          ((d (k + (n - 1) + 1) (f (k + (n - 1) + 1)) : ℕ) : ℝ)⁻¹ ≤
            ((d (n + k) h : ℕ) : ℝ)⁻¹ := fun k => by
        rw [heq_idx k]
        exact inv_anti₀ (Nat.cast_pos.mpr (d_pos _ _))
          (Nat.cast_le.mpr (d_mono_right (n + k) h (f (n + k)) (hf (by omega))))
      have hlt_pt :
          ((d (max N n - n + (n - 1) + 1) (f (max N n - n + (n - 1) + 1)) : ℕ) : ℝ)⁻¹ <
            ((d (n + (max N n - n)) h : ℕ) : ℝ)⁻¹ := by
        rw [heq_idx (max N n - n)]
        have hlt_f : h < f (n + (max N n - n)) := by
          have h1 : h + 1 ≤ f N := hN
          have h2 : f N ≤ f (n + (max N n - n)) := hf (by omega)
          omega
        exact inv_strictAnti₀ (Nat.cast_pos.mpr (d_pos _ _))
          (Nat.cast_lt.mpr (d_strictMono_right (n + (max N n - n)) h (f (n + (max N n - n)))
            (Or.inl (by omega)) hlt_f))
      exact htsum_l.tsum_lt_tsum hle_pt hlt_pt htsum_r
    exact ⟨Rat.cast_lt (K := ℝ).mp (by push_cast; exact hloR),
      Rat.cast_lt (K := ℝ).mp (by push_cast at hhiR ⊢; exact hhiR)⟩
  -- Height cap by strong induction on n
  have hcap : ∀ n : ℕ, 1 ≤ n → f n ≤ (q.den + 1) * n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst hn1
        rw [hf1]
        have := q.den_pos
        omega
      · by_contra hgt
        push Not at hgt
        set c := q.den + 1
        set h := f n
        set D := d n (h - 1)
        have hh2 : 2 ≤ h := by
          calc 2 = f 1 := hf1.symm
            _ ≤ f n := hf hn
        have hdvd : ∀ i ∈ Finset.range (n - 1), d (i + 1) (f (i + 1)) ∣ D := by
          intro i hi
          rw [Finset.mem_range] at hi
          have hi_lt : i + 1 < n := by omega
          have hfi : f (i + 1) ≤ c * (i + 1) := ih (i + 1) hi_lt (by omega)
          calc
            d (i + 1) (f (i + 1)) ∣ d (i + 1) (c * (i + 1)) := d_dvd_of_le _ _ _ hfi
            _ ∣ d n (c * n) := d_mul_dvd_of_le c (i + 1) n (by omega)
            _ ∣ d n (h - 1) := d_dvd_of_le _ _ _ (by omega)
        obtain ⟨hlo, hhi⟩ := hbrackets n hn
        have hlt_pre : (∑ i ∈ Finset.range (n - 1), ((d (i + 1) (f (i + 1)) : ℕ) : ℚ)⁻¹) < q := by
          have : (0 : ℚ) < ((d n h : ℕ) : ℚ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (d_pos _ _))
          linarith
        have hMlt : (h - 1) * D < q.den * D :=
          bracket_nat_lt q _ D ((h - 1) * D) (d_pos _ _)
            (Nat.mul_pos (by omega) (d_pos _ _))
            (mul_sum_inv_is_int _ _ D (fun _ _ => d_pos _ _) hdvd) hlt_pre hhi
        have hhm : h - 1 < q.den := Nat.lt_of_mul_lt_mul_right hMlt
        have : c * n ≥ q.den + 1 := by
          calc c * n ≥ c * 1 := Nat.mul_le_mul_left c hn
            _ = q.den + 1 := by ring
        omega
  -- Combine all four conjuncts
  intro n hn
  obtain ⟨hlo, hhi⟩ := hbrackets n hn
  refine ⟨hcap n hn, hlo, hhi, ?_⟩
  intro h1n
  refine ⟨hf (by omega), ?_⟩
  intro hold_lt
  set h := f n
  set old := f (n - 1)
  set L := (Finset.Icc 1 (n - 1 + old)).lcm id
  set D := old.factorial * L
  have hLpos : 0 < L := by
    refine Nat.pos_of_ne_zero ?_
    rw [Finset.lcm_ne_zero_iff]
    intro x hx
    simp only [Finset.mem_Icc] at hx
    dsimp [id]
    omega
  have hDpos : 0 < D := Nat.mul_pos (Nat.factorial_pos _) hLpos
  have hdvd : ∀ i ∈ Finset.range (n - 1), d (i + 1) (f (i + 1)) ∣ D := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hfk : f (i + 1) ≤ old := hf (by omega)
    have hsum_le : i + 1 + f (i + 1) ≤ n - 1 + old := by omega
    rw [d_eq_factorial_mul_choose]
    refine mul_dvd_mul (Nat.factorial_dvd_factorial hfk) ?_
    refine (choose_dvd_lcm_Icc (i + 1 + f (i + 1)) (f (i + 1)) (by omega)).trans ?_
    refine Finset.lcm_dvd fun x hx => ?_
    exact Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1, (Finset.mem_Icc.mp hx).2.trans hsum_le⟩)
  have hh2 : 2 ≤ h := by
    calc 2 = f 1 := hf1.symm
      _ ≤ f n := hf hn
  have hlt_pre : (∑ i ∈ Finset.range (n - 1), ((d (i + 1) (f (i + 1)) : ℕ) : ℚ)⁻¹) < q := by
    have : (0 : ℚ) < ((d n h : ℕ) : ℚ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (d_pos _ _))
    linarith
  have hMlt : (h - 1) * d n (h - 1) < q.den * D :=
    bracket_nat_lt q _ D ((h - 1) * d n (h - 1)) hDpos
      (Nat.mul_pos (by omega) (d_pos _ _))
      (mul_sum_inv_is_int _ _ D (fun _ _ => d_pos _ _) hdvd) hlt_pre hhi
  have hdn_ge : old.factorial * (n + old).choose old * (n + 1 + old) ^ (h - old - 1) ≤ d n (h - 1) := by
    have hsplit : h - 1 = old + (h - old - 1) := by omega
    rw [hsplit, d_add_right, d_eq_factorial_mul_choose,
      show n + 1 + old = n + old + 1 by omega]
    exact Nat.mul_le_mul_left _ (pow_le_d (n + old) (h - old - 1))
  have hmul : old.factorial * ((h - 1) * (n + old).choose old * (n + 1 + old) ^ (h - old - 1)) ≤
      old.factorial * (q.den * L) := by
    calc
      old.factorial * ((h - 1) * (n + old).choose old * (n + 1 + old) ^ (h - old - 1))
          = (h - 1) * (old.factorial * (n + old).choose old * (n + 1 + old) ^ (h - old - 1)) := by ring
      _ ≤ (h - 1) * d n (h - 1) := Nat.mul_le_mul_left _ hdn_ge
      _ ≤ q.den * D := Nat.le_of_lt hMlt
      _ = old.factorial * (q.den * L) := by simp [D]; ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos _)
