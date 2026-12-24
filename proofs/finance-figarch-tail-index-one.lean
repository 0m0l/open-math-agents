import OMAStatements.S_finance_figarch_tail_index_one
open MeasureTheory ProbabilityTheory Filter Topology OMA.S_finance_figarch_tail_index_one

namespace Fig

noncomputable def bb (d : ℝ) (m : ℕ) : ℝ := ∏ i ∈ Finset.range m, (1 - d / ((i : ℝ) + 1))

lemma bb_succ' (d : ℝ) (m : ℕ) : bb d (m+1) = bb d m * (1 - d / ((m:ℝ)+1)) := by
  simp [bb, Finset.prod_range_succ]

lemma coef_succ (d : ℝ) (m : ℕ) : coef d (m+1) = d / ((m:ℝ)+1) * bb d m := by
  induction m with
  | zero => simp [coef, bb]
  | succ m ih =>
    have h1 : coef d (m+1+1) = coef d (m+1) * (((m:ℝ)+1 - d) / ((m:ℝ)+2)) := by
      unfold coef
      rw [Finset.prod_Ico_succ_top (by omega), Nat.factorial_succ (m+1)]
      have : ((m+1).factorial : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring
    rw [h1, ih, bb_succ']
    push_cast
    field_simp
    ring

lemma bb_succ (d : ℝ) (m : ℕ) : bb d (m+1) = bb d m - coef d (m+1) := by
  rw [bb_succ', coef_succ]; ring

section
variable {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
include hd0 hd1

lemma fac_pos (m : ℕ) : 0 < 1 - d / ((m:ℝ)+1) := by
  have : d / ((m:ℝ)+1) < 1 := by
    rw [div_lt_one (by positivity)]
    have : (0:ℝ) ≤ m := by positivity
    linarith
  linarith

lemma bb_pos (m : ℕ) : 0 < bb d m := Finset.prod_pos fun i _ => fac_pos hd0 hd1 i

lemma coef_pos (m : ℕ) : 0 < coef d (m+1) := by
  rw [coef_succ]; have := bb_pos hd0 hd1 m; positivity

lemma bb_le (m : ℕ) : bb d m ≤ ((m:ℝ)+1) ^ (-d) := by
  induction m with
  | zero => simp [bb]
  | succ m ih =>
    rw [bb_succ']
    have h0 := fac_pos hd0 hd1 m
    have hm : (0:ℝ) < (m:ℝ)+1 := by positivity
    refine (mul_le_mul_of_nonneg_right ih h0.le).trans ?_
    have h2 : ((m:ℝ)+2) / ((m:ℝ)+1) = 1 + 1/((m:ℝ)+1) := by field_simp; ring
    have h3 : (((m:ℝ)+2) / ((m:ℝ)+1))^d ≤ 1 + d * (1/((m:ℝ)+1)) := by
      rw [h2]
      exact rpow_one_add_le_one_add_mul_self
        (by have : (0:ℝ) ≤ 1/((m:ℝ)+1) := by positivity
            linarith) hd0.le hd1.le
    rw [Real.div_rpow (by positivity) (by positivity)] at h3
    have h4 : (0:ℝ) < ((m:ℝ)+2)^d := by positivity
    have h5 : (0:ℝ) < ((m:ℝ)+1)^d := by positivity
    push_cast
    rw [show (m:ℝ)+1+1 = m+2 by ring, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    rw [div_le_iff₀ h5] at h3
    rw [inv_mul_le_iff₀ h5, ← div_eq_mul_inv, le_div_iff₀ h4]
    have e : d * (1/((m:ℝ)+1)) = d/((m:ℝ)+1) := by ring
    rw [e] at h3
    set t := d/((m:ℝ)+1)
    have ht : 0 < t := by positivity
    calc (1-t) * ((m:ℝ)+2)^d ≤ (1-t) * ((1+t) * ((m:ℝ)+1)^d) := by gcongr
      _ = (1 - t^2) * ((m:ℝ)+1)^d := by ring
      _ ≤ 1 * ((m:ℝ)+1)^d := by gcongr; nlinarith
      _ = _ := one_mul _

lemma bb_ge (m : ℕ) : (1-d) * ((m:ℝ)+1) ^ (-d) ≤ bb d (m+1) := by
  induction m with
  | zero => simp [bb]
  | succ m ih =>
    rw [bb_succ']
    have h0 := fac_pos hd0 hd1 (m+1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih h0.le)
    push_cast at h0 ⊢
    rw [show (m:ℝ)+1+1 = m+2 by ring] at *
    have h2 : ((m:ℝ)+1) / ((m:ℝ)+2) = 1 + (-(1/((m:ℝ)+2))) := by field_simp; ring
    have h3 : (((m:ℝ)+1) / ((m:ℝ)+2))^d ≤ 1 + d * (-(1/((m:ℝ)+2))) := by
      rw [h2]
      refine rpow_one_add_le_one_add_mul_self ?_ hd0.le hd1.le
      have : 1/((m:ℝ)+2) ≤ 1 := by
        rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ m := by positivity
        linarith
      linarith
    rw [Real.div_rpow (by positivity) (by positivity)] at h3
    have h4 : (0:ℝ) < ((m:ℝ)+2)^d := by positivity
    have h5 : (0:ℝ) < ((m:ℝ)+1)^d := by positivity
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [inv_mul_eq_div, le_div_iff₀ h5, inv_mul_eq_div]
    calc _ ≤ _ := h3
      _ = _ := by ring

lemma coef_le (m : ℕ) : coef d (m+1) ≤ ((m:ℝ)+1) ^ (-(1+d)) := by
  rw [coef_succ, neg_add, Real.rpow_add (by positivity), Real.rpow_neg_one, div_eq_mul_inv, mul_assoc]
  have h := bb_le hd0 hd1 m
  have := bb_pos hd0 hd1 m
  calc d * (((m:ℝ)+1)⁻¹ * bb d m) ≤ 1 * (((m:ℝ)+1)⁻¹ * ((m:ℝ)+1)^(-d)) := by gcongr
    _ = _ := one_mul _

lemma coef_ge (m : ℕ) : d*(1-d) * ((m:ℝ)+1) ^ (-(1+d)) ≤ coef d (m+1) := by
  have h : (1-d) * ((m:ℝ)+1)^(-d) ≤ bb d m := by
    cases m with
    | zero => simp [bb]; linarith
    | succ m =>
      refine le_trans ?_ (bb_ge hd0 hd1 m)
      have : (0:ℝ) ≤ 1-d := by linarith
      refine mul_le_mul_of_nonneg_left ?_ this
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
  rw [coef_succ, neg_add, Real.rpow_add (by positivity), Real.rpow_neg_one, div_eq_mul_inv]
  calc _ = d * ((m:ℝ)+1)⁻¹ * ((1-d) * ((m:ℝ)+1)^(-d)) := by ring
    _ ≤ _ := by gcongr

lemma bb_tendsto : Tendsto (bb d) atTop (𝓝 0) := by
  refine squeeze_zero (fun m => (bb_pos hd0 hd1 m).le) (bb_le hd0 hd1) ?_
  exact (tendsto_rpow_neg_atTop hd0).comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

lemma hasSum_tail (m : ℕ) : HasSum (fun j : ℕ => coef d (m + j + 1)) (bb d m) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => (coef_pos hd0 hd1 _).le)]
  have : ∀ n, ∑ j ∈ Finset.range n, coef d (m+j+1) = bb d m - bb d (m+n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, ← add_assoc, bb_succ]; ring
  simp_rw [this]
  have h := (bb_tendsto hd0 hd1).comp (tendsto_add_atTop_nat m)
  have : Tendsto (fun n => bb d m - bb d (m+n)) atTop (𝓝 (bb d m - 0)) := by
    refine tendsto_const_nhds.sub ?_
    simpa [Function.comp_def, add_comm] using h
  simpa using this

lemma hasSum_coef : HasSum (fun j : ℕ => coef d (j + 1)) 1 := by
  simpa [bb] using hasSum_tail hd0 hd1 0

lemma coef_anti (m : ℕ) : coef d (m+2) ≤ coef d (m+1) := by
  rw [show m+2 = (m+1)+1 by ring, coef_succ, coef_succ]
  have h1 : bb d (m+1) ≤ bb d m := by
    have := coef_pos hd0 hd1 m
    rw [bb_succ]; linarith
  have := bb_pos hd0 hd1 (m+1)
  push_cast
  gcongr
  linarith

lemma coef_antitone : Antitone (fun m : ℕ => coef d (m+1)) :=
  antitone_nat_of_succ_le (coef_anti hd0 hd1)

/-- comparison `a_{i} ≤ C (m+1)^2 a_{i+m}` -/
lemma coef_ratio (i m : ℕ) :
    coef d (i+1) ≤ (d*(1-d))⁻¹ * ((m:ℝ)+1)^2 * coef d (i+m+1) := by
  have h1 := coef_le hd0 hd1 i
  have h2 := coef_ge hd0 hd1 (i+m)
  have hc : 0 < d*(1-d) := mul_pos hd0 (by linarith)
  have h3 : ((i:ℝ)+1)^(-(1+d)) ≤ ((m:ℝ)+1)^2 * (((i+m:ℕ):ℝ)+1)^(-(1+d)) := by
    have hle : (((i+m:ℕ):ℝ)+1) ≤ ((i:ℝ)+1)*((m:ℝ)+1) := by
      push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (Nat.cast_nonneg (α:=ℝ) m)]
    have h4 : (((i:ℝ)+1)*((m:ℝ)+1))^(-(1+d)) ≤ (((i+m:ℕ):ℝ)+1)^(-(1+d)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
    rw [Real.mul_rpow (by positivity) (by positivity)] at h4
    have h5 : ((m:ℝ)+1)^(1+d) ≤ ((m:ℝ)+1)^2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α:=ℝ) m]) (by push_cast; linarith)
    have h6 : ((m:ℝ)+1)^(1+d) * ((m:ℝ)+1)^(-(1+d)) = 1 := by
      rw [← Real.rpow_add (by positivity)]; simp
    calc ((i:ℝ)+1)^(-(1+d)) = ((m:ℝ)+1)^(1+d) * (((i:ℝ)+1)^(-(1+d)) * ((m:ℝ)+1)^(-(1+d))) := by
          rw [mul_left_comm, h6, mul_one]
      _ ≤ ((m:ℝ)+1)^2 * (((i+m:ℕ):ℝ)+1)^(-(1+d)) := by gcongr
  calc coef d (i+1) ≤ ((m:ℝ)+1)^2 * (((i+m:ℕ):ℝ)+1)^(-(1+d)) := h1.trans h3
    _ = (d*(1-d))⁻¹ * ((m:ℝ)+1)^2 * (d*(1-d) * (((i+m:ℕ):ℝ)+1)^(-(1+d))) := by
          have := hc.ne'
          generalize d*(1-d) = q at *
          field_simp
    _ ≤ _ := by gcongr

lemma summable_rpow_coef {p : ℝ} (hp : 1 < p*(1+d)) (hp0 : 0 ≤ p) :
    Summable (fun j : ℕ => coef d (j+1) ^ p) := by
  have h : Summable (fun j : ℕ => ((j:ℝ)+1) ^ (-(p*(1+d)))) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow (p := -(p*(1+d))) |>.2 (by linarith))
    simpa using this
  refine Summable.of_nonneg_of_le (fun j => Real.rpow_nonneg (coef_pos hd0 hd1 j).le _) (fun j => ?_) h
  calc coef d (j+1)^p ≤ (((j:ℝ)+1)^(-(1+d)))^p :=
        Real.rpow_le_rpow (coef_pos hd0 hd1 j).le (coef_le hd0 hd1 j) hp0
    _ = _ := by rw [← Real.rpow_mul (by positivity)]; ring_nf

end

/-- block weights -/
noncomputable def bt (d : ℝ) (W : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, b => if b = 0 then 1 else 0
  | k+1, b => W b * ∑ c ∈ Finset.range b, coef d (b - c) * bt d W k c

end Fig

namespace Fig
section
variable {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)

lemma bt_zero_of_lt (d : ℝ) (W : ℕ → ℝ) : ∀ k b, b < k → bt d W k b = 0 := by
  intro k
  induction k with
  | zero => intro b hb; omega
  | succ k ih =>
    intro b hb
    simp only [bt]
    rw [Finset.sum_eq_zero, mul_zero]
    intro c hc
    rw [ih c (by have := Finset.mem_range.1 hc; omega), mul_zero]

noncomputable def RR (d : ℝ) (y : ℕ → ℝ) (M b : ℕ) : ℝ :=
  1 + ∑' j : ℕ, coef d (M - b + j + 1) * y (M + j + 1)

include hd0 hd1 in
lemma bt_nonneg {W : ℕ → ℝ} (hW : ∀ i, 0 ≤ W i) : ∀ k b, 0 ≤ bt d W k b := by
  intro k
  induction k with
  | zero => intro b; simp only [bt]; split_ifs <;> norm_num
  | succ k ih =>
    intro b
    simp only [bt]
    refine mul_nonneg (hW b) (Finset.sum_nonneg fun c hc => mul_nonneg ?_ (ih c))
    have := Finset.mem_range.1 hc
    obtain ⟨e, he⟩ : ∃ e, b - c = e + 1 := ⟨b-c-1, by omega⟩
    rw [he]; exact (coef_pos hd0 hd1 e).le

variable {y σ W : ℕ → ℝ} (hy0 : ∀ i, 0 ≤ y i) (hy : ∀ i, y (i+1) = W (i+1) * σ (i+1))
  (hσ : ∀ i, HasSum (fun j => coef d (j+1) * y (i+j+1)) (σ i - 1))

include hd0 hd1 hy0 hσ in
lemma RR_summable (M m : ℕ) : Summable (fun j => coef d (m + j + 1) * y (M + j + 1)) := by
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (coef_pos hd0 hd1 _).le (hy0 _)) (fun j => ?_)
    (hσ M).summable
  exact mul_le_mul_of_nonneg_right (coef_antitone hd0 hd1 (by omega : j ≤ m + j)) (hy0 _)

include hσ in
lemma RR_self (M : ℕ) : RR d y M M = σ M := by
  have := (hσ M).tsum_eq
  simp only [RR, Nat.sub_self, zero_add, this]; ring

include hd0 hd1 hy0 hσ in
lemma RR_step (M b : ℕ) (hb : b ≤ M) :
    RR d y M b = RR d y (M+1) b + coef d (M + 1 - b) * y (M+1) := by
  unfold RR
  rw [(RR_summable hd0 hd1 hy0 hσ M (M-b)).tsum_eq_zero_add]
  have e1 : M + 1 - b = M - b + 1 := by omega
  rw [e1]
  have : ∀ j, coef d (M - b + (j+1) + 1) * y (M + (j+1) + 1) = coef d (M - b + 1 + j + 1) * y (M+1+j+1) := by
    intro j; congr 2 <;> ring
  simp_rw [this]
  simp only [add_zero]; ring

include hd0 hd1 hy0 hy hσ in
lemma expansion (M : ℕ) :
    σ 0 = ∑ k ∈ Finset.range (M+1), ∑ b ∈ Finset.range (M+1), bt d W k b * RR d y M b := by
  induction M with
  | zero => simp [bt, RR_self hσ]
  | succ M ih =>
    have h1 : ∀ k ∈ Finset.range (M+1), ∑ b ∈ Finset.range (M+1), bt d W k b * RR d y M b
        = ∑ b ∈ Finset.range (M+1), bt d W k b * RR d y (M+1) b + bt d W (k+1) (M+1) * σ (M+1) := by
      intro k _
      simp only [bt]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [RR_step hd0 hd1 hy0 hσ M b (by have := Finset.mem_range.1 hb; omega), hy M]
      ring
    rw [ih, Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    have h2 : ∀ k, ∑ b ∈ Finset.range (M+1+1), bt d W k b * RR d y (M+1) b
        = ∑ b ∈ Finset.range (M+1), bt d W k b * RR d y (M+1) b + bt d W k (M+1) * σ (M+1) := by
      intro k; rw [Finset.sum_range_succ, RR_self hσ]
    simp_rw [h2]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_range_succ _ (M+1), left_eq_add]
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [bt_zero_of_lt d W _ _ (Finset.mem_range.1 hb), zero_mul]
    · rw [Finset.sum_range_succ' _ (M+1)]
      simp [bt]

include hd0 hd1 hy0 hσ in
lemma RR_le (M b : ℕ) : RR d y M b ≤ σ M := by
  rw [← RR_self hσ M]
  unfold RR
  refine add_le_add_right ?_ 1
  refine Summable.tsum_le_tsum (fun j => ?_) (RR_summable hd0 hd1 hy0 hσ M (M-b)) (RR_summable hd0 hd1 hy0 hσ M (M-M))
  exact mul_le_mul_of_nonneg_right (coef_antitone hd0 hd1 (by omega : M - M + j ≤ M - b + j)) (hy0 _)

include hd0 hd1 hy0 hσ in
lemma RR_ge (M b : ℕ) : σ M ≤ (d*(1-d))⁻¹ * ((M:ℝ)+1)^2 * RR d y M b := by
  rw [← RR_self hσ M]
  unfold RR
  have hc : 0 < d*(1-d) := mul_pos hd0 (by linarith)
  have hc1 : d*(1-d) ≤ 1 := by nlinarith
  have h1 : 1 ≤ (d*(1-d))⁻¹ * ((M:ℝ)+1)^2 := by
    have := (one_le_inv₀ hc).2 hc1
    have : 1 ≤ ((M:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) M]
    nlinarith
  rw [mul_add, mul_one]
  refine add_le_add h1 ?_
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun j => ?_) (RR_summable hd0 hd1 hy0 hσ M (M-M))
    ((RR_summable hd0 hd1 hy0 hσ M (M-b)).mul_left _)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hy0 _)
  have h2 := coef_ratio hd0 hd1 j (M-b)
  have h3 := coef_pos hd0 hd1 (M-b+j)
  rw [show j + (M-b) + 1 = M-b+j+1 by ring] at h2
  simp only [Nat.sub_self, zero_add]
  refine h2.trans ?_
  have : ((M-b:ℕ):ℝ) ≤ M := by exact_mod_cast Nat.sub_le _ _
  gcongr

include hd0 hd1 hy0 hσ in
lemma RR_one_le (M b : ℕ) : 1 ≤ RR d y M b := by
  unfold RR
  have : 0 ≤ ∑' j : ℕ, coef d (M - b + j + 1) * y (M + j + 1) :=
    tsum_nonneg fun j => mul_nonneg (coef_pos hd0 hd1 _).le (hy0 _)
  linarith
end
end Fig

namespace Fig
open scoped ENNReal

noncomputable abbrev gN (N : ℕ) : Measure (Fin N → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)

def qq {N : ℕ} (z : Fin N → ℝ) : ℝ := ∑ i, z i ^ 2

lemma qq_nonneg {N : ℕ} (z : Fin N → ℝ) : 0 ≤ qq z := Finset.sum_nonneg fun i _ => sq_nonneg _

lemma qq_smul {N : ℕ} (c : ℝ) (z : Fin N → ℝ) : qq (c • z) = c^2 * qq z := by
  simp [qq, Finset.mul_sum, mul_pow]

lemma qq_cont {N : ℕ} : Continuous (qq (N := N)) := by unfold qq; fun_prop

noncomputable def KN (N : ℕ) : ℝ := (√(2 * Real.pi))⁻¹ ^ N

lemma KN_pos (N : ℕ) : 0 < KN N := by unfold KN; have := Real.pi_pos; positivity

lemma prod_pdf {N : ℕ} (z : Fin N → ℝ) :
    ∏ i, gaussianPDFReal 0 1 (z i) = KN N * Real.exp (-(qq z)/2) := by
  simp only [gaussianPDFReal, Finset.prod_mul_distrib, ← Real.exp_sum, KN, qq]
  simp [Finset.sum_div, neg_div]

lemma exp_integrable (N : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : Fin N → ℝ => Real.exp (-(b * qq z))) := by
  have h : Integrable (fun z : Fin N → ℝ => ∏ i, Real.exp (-b * (z i)^2)) :=
    Integrable.fintype_prod (f := fun _ (x:ℝ) => Real.exp (-b * x^2)) (fun _ => integrable_exp_neg_mul_sq hb)
  refine h.congr (ae_of_all _ fun z => ?_)
  simp only [← Real.exp_sum, qq, Finset.mul_sum, ← Finset.sum_neg_distrib, neg_mul]

lemma gN_eq (N : ℕ) : gN N = (volume : Measure (Fin N → ℝ)).withDensity
    (fun z => ENNReal.ofReal (KN N * Real.exp (-(qq z)/2))) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hint : Integrable (fun z : Fin N → ℝ => KN N * Real.exp (-(qq z)/2)) := by
    refine ((exp_integrable N (b := 1/2) (by norm_num)).const_mul (KN N)).congr (ae_of_all _ fun z => ?_)
    simp only []; congr 2; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
    (ae_of_all _ fun z => by have := KN_pos N; positivity)]
  rw [← integral_indicator (MeasurableSet.univ_pi hs)]
  have : ∀ z : Fin N → ℝ, (Set.univ.pi s).indicator (fun z => KN N * Real.exp (-(qq z)/2)) z
      = ∏ i, (s i).indicator (gaussianPDFReal 0 1) (z i) := by
    intro z
    by_cases h : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem h, ← prod_pdf]
      exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (h i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem h]
      simp only [Set.mem_pi, Set.mem_univ, true_imp_iff, not_forall] at h
      obtain ⟨i, hi⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  simp_rw [this]
  rw [integral_fintype_prod_volume_eq_prod (f := fun i => (s i).indicator (gaussianPDFReal 0 1)),
    ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [integral_indicator (hs i), gaussianReal_apply_eq_integral 0 one_ne_zero]
  · intro i _
    exact integral_nonneg fun x => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _

lemma integral_gN {N : ℕ} (G : (Fin N → ℝ) → ℝ) :
    ∫ z, G z ∂(gN N) = ∫ z, KN N * Real.exp (-(qq z)/2) * G z := by
  rw [gN_eq, integral_withDensity_eq_integral_toReal_smul (by have hq := (qq_cont (N := N)).measurable; fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have := KN_pos N
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

lemma integrable_gN {N : ℕ} {G : (Fin N → ℝ) → ℝ} :
    Integrable G (gN N) ↔ Integrable (fun z => KN N * Real.exp (-(qq z)/2) * G z) := by
  rw [gN_eq, integrable_withDensity_iff_integrable_smul' (by have hq := (qq_cont (N := N)).measurable; fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun z => ?_)
  have := KN_pos N
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

lemma poly_exp (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
    (1+4*t)^m * Real.exp (-(t/8)) ≤ C * Real.exp (-(1/16*t)) := by
  refine ⟨(m.factorial : ℝ) * 64^m * Real.exp (1/64), by positivity, fun t ht => ?_⟩
  have h1 : ((1+4*t)/64)^m / m.factorial ≤ Real.exp ((1+4*t)/64) :=
    Real.pow_div_factorial_le_exp _ (by positivity) m
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h1
  calc (1+4*t)^m * Real.exp (-(t/8)) ≤ (Real.exp ((1+4*t)/64) * (64^m * m.factorial)) * Real.exp (-(t/8)) := by gcongr
    _ = (m.factorial : ℝ) * 64^m * (Real.exp ((1+4*t)/64) * Real.exp (-(t/8))) := by ring
    _ = (m.factorial : ℝ) * 64^m * (Real.exp (1/64) * Real.exp (-(1/16*t))) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ = _ := by ring

lemma poly_int (N m : ℕ) : Integrable (fun z : Fin N → ℝ => (1+4*qq z)^m * Real.exp (-(qq z/8))) := by
  obtain ⟨C, hC, h⟩ := poly_exp m
  refine ((exp_integrable N (b := 1/16) (by norm_num)).const_mul C).mono' (by have hq := (qq_cont (N := N)).measurable; fun_prop) (ae_of_all _ fun z => ?_)
  have := qq_nonneg z
  rw [Real.norm_of_nonneg (by positivity)]
  exact h _ (qq_nonneg z)

lemma poly_gN {N : ℕ} (m : ℕ) (C : ℝ) {G : (Fin N → ℝ) → ℝ} (hG : Measurable G)
    (hb : ∀ z, |G z| ≤ C * (1+4*qq z)^m) : Integrable G (gN N) := by
  rw [integrable_gN]
  refine ((poly_int N m).const_mul (KN N * C)).mono' (by have hq := (qq_cont (N := N)).measurable; fun_prop) (ae_of_all _ fun z => ?_)
  have h1 := KN_pos N
  have h2 := qq_nonneg z
  have hC : 0 ≤ C * (1+4*qq z)^m := (abs_nonneg _).trans (hb z)
  rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  calc _ ≤ KN N * Real.exp (-(qq z)/2) * (C * (1+4*qq z)^m) := by gcongr; exact hb z
    _ ≤ KN N * Real.exp (-(qq z/8)) * (C * (1+4*qq z)^m) := by gcongr; linarith
    _ = _ := by ring
end Fig

namespace Fig

/-- radial Gaussian integration by parts -/
lemma gibp {N : ℕ} (m : ℕ) (C : ℝ) {G D : (Fin N → ℝ) → ℝ} (hG : Measurable G) (hD : Measurable D)
    (hbG : ∀ z, |G z| ≤ C * (1+4*qq z)^m) (hbD : ∀ z, |D z| ≤ C * (1+qq z)^m)
    (hder : ∀ z, ∀ c : ℝ, 0 < c → HasDerivAt (fun c : ℝ => G (c • z)) (D (c • z) / c) c) :
    ∫ z, D z ∂(gN N) = ∫ z, G z * (qq z - N) ∂(gN N) := by
  have hs : Set.Ioo (1/2:ℝ) 2 ∈ 𝓝 (1:ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hC : 0 ≤ C := by simpa [qq] using (abs_nonneg _).trans (hbG 0)
  have h1 : HasDerivAt (fun c : ℝ => ∫ z, G (c • z) ∂(gN N)) (∫ z, D ((1:ℝ) • z) / 1 ∂(gN N)) 1 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gN N) (F := fun c z => G (c • z))
      (F' := fun c z => D (c • z) / c) (bound := fun z => 2 * C * (1+4*qq z)^m) hs ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun c => (hG.comp (measurable_const_smul c)).aestronglyMeasurable
    · simpa using poly_gN m C hG hbG
    · exact ((hD.comp (measurable_const_smul (1:ℝ))).div_const _).aestronglyMeasurable
    · refine ae_of_all _ fun z c hc => ?_
      have hc0 : (0:ℝ) < c := by linarith [hc.1]
      rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hc0.le, div_le_iff₀ hc0]
      have h3 := hbD (c • z)
      rw [qq_smul] at h3
      have h4 := qq_nonneg z
      have h5 : c^2 ≤ 4 := by nlinarith [hc.1, hc.2]
      calc _ ≤ _ := h3
        _ ≤ C * (1+4*qq z)^m := by gcongr
        _ ≤ (2*c) * (C * (1+4*qq z)^m) := le_mul_of_one_le_left (by positivity) (by linarith [hc.1])
        _ = _ := by ring
    · refine poly_gN m (2*C) (by have hq := (qq_cont (N := N)).measurable; fun_prop) fun z => ?_
      have := qq_nonneg z
      rw [abs_of_nonneg (by positivity)]
    · exact ae_of_all _ fun z c hc => hder z c (by linarith [hc.1])
  have h2 : HasDerivAt (fun c : ℝ => ∫ z, KN N * Real.exp (-(qq z)/(2*c^2)) * G z)
      (∫ z, KN N * (Real.exp (-(qq z)/(2*1^2)) * (qq z / 1^3)) * G z) 1 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun c z => KN N * Real.exp (-(qq z)/(2*c^2)) * G z)
      (F' := fun c z => KN N * (Real.exp (-(qq z)/(2*c^2)) * (qq z / c^3)) * G z)
      (bound := fun z => (KN N * 8 * C) * ((1+4*qq z)^(m+1) * Real.exp (-(qq z/8)))) hs ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun c => by have hq := (qq_cont (N := N)).measurable; fun_prop
    · have := integrable_gN.1 (poly_gN m C hG hbG)
      simpa using this
    · have hq := (qq_cont (N := N)).measurable; fun_prop
    · refine ae_of_all _ fun z c hc => ?_
      have hc0 : (0:ℝ) < c := by linarith [hc.1]
      have hK := KN_pos N
      have h4 := qq_nonneg z
      have h5 : c^2 ≤ 4 := by nlinarith [hc.1, hc.2]
      have h6 : 1/8 ≤ c^3 := by
        have := pow_le_pow_left₀ (by norm_num) hc.1.le 3
        norm_num at this ⊢; linarith
      rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
      have e1 : Real.exp (-(qq z)/(2*c^2)) ≤ Real.exp (-(qq z/8)) := by
        apply Real.exp_le_exp.2
        rw [neg_div, neg_le_neg_iff]
        gcongr; linarith
      have e2 : qq z / c^3 ≤ 8 * (1+4*qq z) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      calc _ ≤ KN N * (Real.exp (-(qq z/8)) * (8 * (1+4*qq z))) * (C * (1+4*qq z)^m) := by
            gcongr; exact hbG z
        _ = _ := by ring
    · exact (poly_int N (m+1)).const_mul _
    · refine ae_of_all _ fun z c hc => ?_
      have hc0 : c ≠ 0 := by linarith [hc.1]
      have : HasDerivAt (fun c : ℝ => -(qq z)/(2*c^2)) (qq z / c^3) c := by
        refine ((hasDerivAt_const c (-(qq z))).fun_div ((hasDerivAt_pow 2 c).const_mul 2)
          (by positivity)).congr_deriv ?_
        field_simp
        push_cast
        ring
      exact ((this.exp).const_mul _).mul_const _
  have h3 : ∀ c : ℝ, 0 < c → ∫ z, G (c • z) ∂(gN N) = (c^N)⁻¹ * ∫ z, KN N * Real.exp (-(qq z)/(2*c^2)) * G z := by
    intro c hc
    rw [integral_gN]
    have := Measure.integral_comp_smul_of_nonneg (volume : Measure (Fin N → ℝ))
      (fun z => KN N * Real.exp (-(qq z)/(2*c^2)) * G z) c (hR := hc.le)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, smul_eq_mul] at this
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    beta_reduce
    rw [qq_smul]
    congr 3
    field_simp
  have h4 : HasDerivAt (fun c : ℝ => (c^N)⁻¹ * ∫ z, KN N * Real.exp (-(qq z)/(2*c^2)) * G z)
      (-(N:ℝ) * (∫ z, KN N * Real.exp (-(qq z)/(2*1^2)) * G z)
        + ∫ z, KN N * (Real.exp (-(qq z)/(2*1^2)) * (qq z / 1^3)) * G z) 1 := by
    refine (((hasDerivAt_pow N (1:ℝ)).fun_inv (by simp)).fun_mul h2).congr_deriv ?_
    simp
  have h5 := h1.congr_of_eventuallyEq (f₁ := fun c : ℝ => (c^N)⁻¹ * ∫ z, KN N * Real.exp (-(qq z)/(2*c^2)) * G z)
    (by filter_upwards [hs] with c hc using (h3 c (by linarith [hc.1])).symm)
  have h6 := h5.unique h4
  simp only [one_smul, div_one, one_pow, mul_one] at h6
  rw [h6, ← integral_gN]
  have e : ∫ z, KN N * (Real.exp (-(qq z)/2) * qq z) * G z = ∫ z, G z * qq z ∂(gN N) := by
    rw [integral_gN]; exact integral_congr_ae (ae_of_all _ fun z => by beta_reduce; ring)
  rw [e, ← integral_const_mul, ← integral_add]
  · exact integral_congr_ae (ae_of_all _ fun z => by beta_reduce; ring)
  · exact (poly_gN m C hG hbG).const_mul _
  · refine poly_gN (m+1) C (by have hq := (qq_cont (N := N)).measurable; fun_prop) fun z => ?_
    have := qq_nonneg z
    rw [abs_mul, abs_of_nonneg this]
    calc _ ≤ (C * (1+4*qq z)^m) * (1+4*qq z) := by gcongr; exact hbG z; linarith
      _ = _ := by ring
end Fig

namespace Fig

noncomputable def gg (n θ H k : ℝ) : ℝ := 2 * n / (k + n) + θ + 2 * (k - H)^2 / (θ * n^2)

lemma gg_nonneg {n θ H k : ℝ} (hn : 0 < n) (hθ : 0 < θ) (hk : 0 ≤ k) : 0 ≤ gg n θ H k := by
  unfold gg; positivity

lemma alg_bound {K V2 H n θ A1 u v : ℝ} (hn : 0 < n) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hK : 0 ≤ K)
    (hV : K^2 ≤ V2) (hA : n / (K+n) ≤ A1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |u * (n/(K+n)) + v * (-1 + (V2-K^2)/(K+n)^2 + H/(K+n))| ≤
      (u+v) * (2*A1 + θ + 2*(V2 - 2*K*H + H^2)/(θ*n^2)) := by
  set B := K + n with hB
  have hB0 : 0 < B := by positivity
  have hBn : n ≤ B := by linarith
  set E2 := V2 - 2*K*H + H^2 with hE2
  have hE : (H-K)^2 ≤ E2 := by nlinarith
  have hE0 : 0 ≤ E2 := (sq_nonneg _).trans hE
  have e1 : (V2-K^2)/B^2 ≤ E2/(θ*n^2) := by
    have : V2 - K^2 ≤ E2 := by nlinarith [sq_nonneg (H-K)]
    have h2 : θ*n^2 ≤ B^2 := by
      calc θ*n^2 ≤ 1*n^2 := by gcongr
        _ ≤ B^2 := by rw [one_mul]; gcongr
    calc (V2-K^2)/B^2 ≤ E2/B^2 := by gcongr
      _ ≤ _ := by gcongr
  have e1' : 0 ≤ (V2-K^2)/B^2 := div_nonneg (by linarith) (by positivity)
  have e2 : |(H-K)/B| ≤ θ + E2/(θ*n^2) := by
    rw [abs_div, abs_of_pos hB0]
    have h1 : |H-K|/B ≤ |H-K|/n := by gcongr
    have h2 : |H-K|/n ≤ θ + (H-K)^2/(θ*n^2) := by
      have : θ + (H-K)^2/(θ*n^2) - |H-K|/n = ((θ - |H-K|/n/2)^2 + 3/4*(|H-K|/n)^2)/θ := by
        rw [← sq_abs (H-K)]; field_simp; ring
      have h3 : 0 ≤ ((θ - |H-K|/n/2)^2 + 3/4*(|H-K|/n)^2)/θ := by positivity
      linarith
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ ≤ _ := by gcongr
  have e3 : -1 + (V2-K^2)/B^2 + H/B = (V2-K^2)/B^2 + (H-K)/B - n/B := by
    have : (H-K)/B - n/B = H/B - 1 := by rw [← sub_div, div_sub_one hB0.ne']; congr 1; rw [hB]; ring
    linarith
  have hnB : 0 ≤ n/B := by positivity
  have e4 : |(V2-K^2)/B^2 + (H-K)/B - n/B| ≤ 2*A1 + θ + 2*E2/(θ*n^2) := by
    have := abs_le.1 e2
    have h5 : 2*E2/(θ*n^2) = E2/(θ*n^2) + E2/(θ*n^2) := by ring
    have h6 : 0 ≤ E2/(θ*n^2) := by positivity
    rw [h5, abs_le]; constructor <;> linarith [this.1, this.2]
  have e5 : n/B ≤ 2*A1 + θ + 2*E2/(θ*n^2) := by
    have h6 : 0 ≤ 2*E2/(θ*n^2) := by positivity
    linarith
  rw [e3]
  calc _ ≤ |u * (n/B)| + |v * ((V2-K^2)/B^2 + (H-K)/B - n/B)| := abs_add_le _ _
    _ = u * (n/B) + v * |(V2-K^2)/B^2 + (H-K)/B - n/B| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv, abs_of_nonneg hnB]
    _ ≤ u * (2*A1 + θ + 2*E2/(θ*n^2)) + v * (2*A1 + θ + 2*E2/(θ*n^2)) := by gcongr
    _ = _ := by ring

/-- the pointwise error estimate for finite weights -/
lemma weights_bound (N : ℕ) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) {H n θ u v : ℝ} (hn : 0 < n) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (h0 : 0 < ∑ k ∈ Finset.range (N+1), w k) :
    let M0 := ∑ k ∈ Finset.range (N+1), w k
    let M1 := ∑ k ∈ Finset.range (N+1), (k:ℝ) * w k
    let M2 := ∑ k ∈ Finset.range (N+1), (k:ℝ)^2 * w k
    |(u - v) - (u * (M1/(M1+n*M0)) - v * ((M2*M0 - M1^2)/(M1+n*M0)^2) - v * M0/(M1+n*M0) * H)| * M0 ≤
      (u+v) * ∑ k ∈ Finset.range (N+1), w k * gg n θ H k := by
  intro M0 M1 M2
  have hM1 : 0 ≤ M1 := Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg k) (hw k)
  have hM0' : 0 < M0 := h0
  have hM0ne : M0 ≠ 0 := h0.ne'
  set K := M1/M0 with hK
  set V2 := M2/M0 with hV2
  have hK0 : 0 ≤ K := by positivity
  have eM1 : M1 = K*M0 := by rw [hK]; field_simp
  have eM2 : M2 = V2*M0 := by rw [hV2]; field_simp
  have quad : ∀ c : ℝ, ∑ k ∈ Finset.range (N+1), w k * ((k:ℝ) - c)^2 = M0 * (V2 - 2*K*c + c^2) := by
    intro c
    have : ∀ k ∈ Finset.range (N+1), w k * ((k:ℝ) - c)^2 = (k:ℝ)^2 * w k - 2*c*((k:ℝ)*w k) + c^2 * w k := by
      intro k _; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change M2 - 2*c*M1 + c^2*M0 = _
    rw [eM2, eM1]; ring
  have hV : K^2 ≤ V2 := by
    have h1 := quad K
    have h2 : 0 ≤ ∑ k ∈ Finset.range (N+1), w k * ((k:ℝ) - K)^2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (sq_nonneg _)
    rw [h1] at h2
    have := nonneg_of_mul_nonneg_right h2 h0
    nlinarith
  set A := ∑ k ∈ Finset.range (N+1), w k * (n/(k+n)) with hAdef
  have hA : n/(K+n) ≤ A/M0 := by
    rw [le_div_iff₀ h0]
    have hB : 0 < K+n := by positivity
    have h1 : ∀ k ∈ Finset.range (N+1), w k * (n * (2/(K+n) - (k+n)/(K+n)^2)) ≤ w k * (n/(k+n)) := by
      intro k _
      refine mul_le_mul_of_nonneg_left ?_ (hw k)
      rw [div_eq_mul_one_div n]
      refine mul_le_mul_of_nonneg_left ?_ hn.le
      have hk : 0 < (k:ℝ)+n := by positivity
      have : 1/((k:ℝ)+n) - (2/(K+n) - (k+n)/(K+n)^2) = ((k+n) - (K+n))^2/((k+n)*(K+n)^2) := by
        field_simp; ring
      have h3 : 0 ≤ (((k:ℝ)+n) - (K+n))^2/((k+n)*(K+n)^2) := by positivity
      linarith
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum h1)
    have h2 : ∀ k ∈ Finset.range (N+1), w k * (n * (2/(K+n) - (k+n)/(K+n)^2)) =
        (n*(2/(K+n)) - n*n/(K+n)^2) * w k - n/(K+n)^2 * ((k:ℝ) * w k) := by
      intro k _; ring
    rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change _ = (n*(2/(K+n)) - n*n/(K+n)^2) * M0 - n/(K+n)^2 * M1
    rw [eM1]; field_simp; ring
  have key := alg_bound (H := H) hn hθ hθ1 hK0 hV hA hu hv
  have lhs : (u - v) - (u * (M1/(M1+n*M0)) - v * ((M2*M0 - M1^2)/(M1+n*M0)^2) - v * M0/(M1+n*M0) * H)
      = u * (n/(K+n)) + v * (-1 + (V2-K^2)/(K+n)^2 + H/(K+n)) := by
    rw [eM1, eM2]
    have hB : 0 < K+n := by positivity
    have h1 : K*M0 + n*M0 = (K+n)*M0 := by ring
    rw [h1]
    have hM0 : M0 ≠ 0 := h0.ne'
    field_simp
    ring
  rw [lhs]
  have rhs : ∑ k ∈ Finset.range (N+1), w k * gg n θ H k
      = (2*(A/M0) + θ + 2*(V2 - 2*K*H + H^2)/(θ*n^2)) * M0 := by
    have : ∀ k ∈ Finset.range (N+1), w k * gg n θ H k =
        2 * (w k * (n/(k+n))) + θ * w k + 2/(θ*n^2) * (w k * ((k:ℝ) - H)^2) := by
      intro k _; unfold gg; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, quad H]
    change 2*A + θ*M0 + _ = _
    have : 2*(A/M0)*M0 = 2*A := by field_simp
    rw [add_mul, add_mul, this]; ring
  rw [rhs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right key h0.le

/-- one-dimensional derivative along dilations -/
lemma dil_deriv (N : ℕ) (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (hw0 : 0 < w 0) {n x : ℝ} (hn : 0 < n) (hx : 0 < x)
    {f h : ℝ → ℝ} (hf : ∀ s, 0 < s → HasDerivAt f (h s / s) s) {c : ℝ} (hc : 0 < c) :
    let M0 := fun c : ℝ => ∑ k ∈ Finset.range (N+1), c^(2*k) * w k
    let M1 := fun c : ℝ => ∑ k ∈ Finset.range (N+1), (k:ℝ) * (c^(2*k) * w k)
    let M2 := fun c : ℝ => ∑ k ∈ Finset.range (N+1), (k:ℝ)^2 * (c^(2*k) * w k)
    HasDerivAt (fun c => x * f (M0 c / x) * M0 c / (M1 c + n * M0 c))
      (2 * (x * h (M0 c / x) * (M1 c/(M1 c+n*M0 c)) - x * f (M0 c / x) * ((M2 c*M0 c - M1 c^2)/(M1 c+n*M0 c)^2)) / c) c := by
  intro M0 M1 M2
  have p : ∀ k : ℕ, HasDerivAt (fun c : ℝ => c^(2*k) * w k) (2 * ((k:ℝ) * (c^(2*k) * w k)) / c) c := by
    intro k
    refine ((hasDerivAt_pow (2*k) c).mul_const (w k)).congr_deriv ?_
    rcases k with _ | k
    · simp
    · rw [show 2*(k+1) - 1 = 2*k+1 by omega, show 2*(k+1) = 2*k+1+1 by ring, pow_succ c (2*k+1)]
      field_simp; push_cast; ring
  have d0 : HasDerivAt M0 (2 * M1 c / c) c := by
    refine (HasDerivAt.fun_sum (u := Finset.range (N+1)) fun k _ => p k).congr_deriv ?_
    rw [← Finset.sum_div, ← Finset.mul_sum]
  have d1 : HasDerivAt M1 (2 * M2 c / c) c := by
    refine (HasDerivAt.fun_sum (u := Finset.range (N+1)) fun k _ => (p k).const_mul (k:ℝ)).congr_deriv ?_
    change _ = 2 * (∑ k ∈ Finset.range (N+1), (k:ℝ)^2 * (c^(2*k) * w k)) / c
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h0 : 0 < M0 c := by
    refine Finset.sum_pos' (fun k _ => mul_nonneg (by positivity) (hw k)) ⟨0, by simp, by simpa using hw0⟩
  have h1 : 0 ≤ M1 c := Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (by positivity) (hw k))
  have hB : M1 c + n * M0 c ≠ 0 := by positivity
  have df : HasDerivAt (fun c => f (M0 c / x)) (h (M0 c/x) / (M0 c/x) * (2 * M1 c / c / x)) c :=
    (hf (M0 c / x) (by positivity)).comp c (d0.div_const x)
  refine (((df.const_mul x).fun_mul d0).fun_div (d1.fun_add (d0.const_mul n)) hB).congr_deriv ?_
  have := h0.ne'
  field_simp
  ring
end Fig

namespace Fig
open scoped ENNReal

noncomputable def Wb {N : ℕ} (z : Fin N → ℝ) (i : ℕ) : ℝ :=
  if h : 1 ≤ i ∧ i ≤ N then (z ⟨i - 1, by omega⟩)^2 else 0

lemma Wb_nonneg {N : ℕ} (z : Fin N → ℝ) (i : ℕ) : 0 ≤ Wb z i := by
  unfold Wb; split_ifs <;> positivity

lemma Wb_smul {N : ℕ} (c : ℝ) (z : Fin N → ℝ) (i : ℕ) : Wb (c • z) i = c^2 * Wb z i := by
  unfold Wb; split_ifs <;> simp [mul_pow]

lemma Wb_meas {N : ℕ} (i : ℕ) : Measurable (fun z : Fin N → ℝ => Wb z i) := by
  unfold Wb; split_ifs <;> fun_prop

lemma bt_meas {N : ℕ} (d : ℝ) (k : ℕ) : ∀ b, Measurable (fun z : Fin N → ℝ => bt d (Wb z) k b) := by
  induction k with
  | zero => intro b; simp only [bt]; fun_prop
  | succ k ih =>
    intro b; simp only [bt]
    exact (Wb_meas b).mul (Finset.measurable_sum _ fun c _ => (ih c).const_mul _)

lemma bt_smul {N : ℕ} (d c : ℝ) (z : Fin N → ℝ) (k : ℕ) : ∀ b, bt d (Wb (c • z)) k b = c^(2*k) * bt d (Wb z) k b := by
  induction k with
  | zero => intro b; simp [bt]
  | succ k ih =>
    intro b; simp only [bt, ih, Wb_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- `S` as a function of the block -/
noncomputable def wk (d : ℝ) (R : ℕ → ℝ) {N : ℕ} (z : Fin N → ℝ) (k : ℕ) : ℝ :=
  ∑ b ∈ Finset.range (N+1), bt d (Wb z) k b * R b

noncomputable def SB (d : ℝ) (R : ℕ → ℝ) {N : ℕ} (z : Fin N → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N+1), wk d R z k

lemma wk_meas (d : ℝ) (R : ℕ → ℝ) {N : ℕ} (k : ℕ) : Measurable (fun z : Fin N → ℝ => wk d R z k) := by
  unfold wk; have hbt := fun b => bt_meas (N := N) d k b; fun_prop
lemma SB_meas (d : ℝ) (R : ℕ → ℝ) {N : ℕ} : Measurable (fun z : Fin N → ℝ => SB d R z) := by
  unfold SB; have hwk := wk_meas d R (N := N); fun_prop

end Fig

namespace Fig
open scoped ENNReal
lemma blockB {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (N : ℕ) (R : ℕ → ℝ) (hR : ∀ b, 1 ≤ R b)
    {n θ x Cf : ℝ} (hn : 0 < n) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) {f h : ℝ → ℝ}
    (hf : ∀ s, 0 < s → HasDerivAt f (h s / s) s) (hf0 : ∀ s, 0 ≤ f s) (hh0 : ∀ s, 0 ≤ h s)
    (hfC : ∀ s, f s ≤ Cf) (hhC : ∀ s, h s ≤ Cf) (hfm : Measurable f) (hhm : Measurable h) :
    ENNReal.ofReal |∫ z : Fin N → ℝ, (x * h (SB d R z / x) - x * f (SB d R z / x)) ∂(gN N)| ≤
      ∫⁻ z : Fin N → ℝ, ENNReal.ofReal ((x * h (SB d R z / x) + x * f (SB d R z / x)) / SB d R z *
        ∑ k ∈ Finset.range (N+1), wk d R z k * gg n θ ((qq z - N)/2) k) ∂(gN N) := by
  have hCf : 0 ≤ Cf := (hf0 0).trans (hfC 0)
  have hw : ∀ (z : Fin N → ℝ) k, 0 ≤ wk d R z k := fun z k => Finset.sum_nonneg fun b _ =>
    mul_nonneg (bt_nonneg hd0 hd1 (Wb_nonneg z) k b) (by linarith [hR b])
  have hw0 : ∀ (z : Fin N → ℝ), 0 < wk d R z 0 := by
    intro z
    have : wk d R z 0 = R 0 := by simp [wk, bt]
    rw [this]; linarith [hR 0]
  have hS : ∀ z : Fin N → ℝ, 0 < SB d R z := fun z =>
    Finset.sum_pos' (fun k _ => hw z k) ⟨0, by simp, hw0 z⟩
  set M1 : (Fin N → ℝ) → ℝ := fun z => ∑ k ∈ Finset.range (N+1), (k:ℝ) * wk d R z k with hM1
  set M2 : (Fin N → ℝ) → ℝ := fun z => ∑ k ∈ Finset.range (N+1), (k:ℝ)^2 * wk d R z k with hM2
  have hM1m : Measurable M1 := by rw [hM1]; have hwk := wk_meas d R (N := N); fun_prop
  have hM2m : Measurable M2 := by rw [hM2]; have hwk := wk_meas d R (N := N); fun_prop
  have hM10 : ∀ z, 0 ≤ M1 z := fun z => Finset.sum_nonneg fun k _ => mul_nonneg (Nat.cast_nonneg k) (hw z k)
  have hM20 : ∀ z, 0 ≤ M2 z := fun z => Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (hw z k)
  have hM2l : ∀ z, M2 z ≤ (N:ℝ)^2 * SB d R z := by
    intro z
    rw [hM2, SB, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have : (k:ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have := hw z k
    gcongr
  set G : (Fin N → ℝ) → ℝ := fun z => x * f (SB d R z / x) * SB d R z / (M1 z + n * SB d R z) with hG
  set D : (Fin N → ℝ) → ℝ := fun z => 2 * (x * h (SB d R z / x) * (M1 z/(M1 z+n*SB d R z))
    - x * f (SB d R z / x) * ((M2 z*SB d R z - M1 z^2)/(M1 z+n*SB d R z)^2)) with hD
  have hGm : Measurable G := by rw [hG]; have hSB := SB_meas d R (N := N); fun_prop
  have hDm : Measurable D := by rw [hD]; have hSB := SB_meas d R (N := N); fun_prop
  set C : ℝ := 2*(x*Cf*(1 + (1 + (N:ℝ)^2/n^2))) + x*Cf/n with hC
  have hC1 : 0 ≤ x*Cf/n := by positivity
  have hC2 : 0 ≤ 2*(x*Cf*(1 + (1 + (N:ℝ)^2/n^2))) := by positivity
  have hGb : ∀ z, |G z| ≤ x*Cf/n := by
    intro z
    have h1 := hS z; have h2 := hM10 z; have h3 := hf0 (SB d R z / x)
    rw [hG]; simp only
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hn]
    calc x * f (SB d R z / x) * SB d R z * n ≤ x * Cf * SB d R z * n := by gcongr; exact hfC _
      _ ≤ x * Cf * (M1 z + n * SB d R z) := by nlinarith [mul_nonneg (mul_nonneg hx.le hCf) h2]
  have hDb : ∀ z, |D z| ≤ 2*(x*Cf*(1 + (1 + (N:ℝ)^2/n^2))) := by
    intro z
    have h1 := hS z; have h2 := hM10 z; have h3 := hf0 (SB d R z / x); have h4 := hh0 (SB d R z / x)
    have hB : 0 < M1 z + n * SB d R z := by positivity
    have a1 : |M1 z/(M1 z+n*SB d R z)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one hB]; nlinarith
    have a2 : |(M2 z*SB d R z - M1 z^2)/(M1 z+n*SB d R z)^2| ≤ 1 + (N:ℝ)^2/n^2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (M1 z+n*SB d R z)^2), div_le_iff₀ (by positivity)]
      have b1 : |M2 z*SB d R z - M1 z^2| ≤ (N:ℝ)^2*SB d R z*SB d R z + M1 z^2 := by
        have := mul_le_mul_of_nonneg_right (hM2l z) h1.le
        have := mul_nonneg (hM20 z) h1.le
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (M1 z)]
      have b2 : M1 z^2 ≤ (M1 z+n*SB d R z)^2 := by gcongr; nlinarith
      have b3 : (n*SB d R z)^2 ≤ (M1 z+n*SB d R z)^2 := by gcongr; linarith
      have b4 : (N:ℝ)^2*SB d R z*SB d R z = (N:ℝ)^2/n^2 * (n*SB d R z)^2 := by field_simp
      calc _ ≤ _ := b1
        _ ≤ (N:ℝ)^2/n^2 * (M1 z+n*SB d R z)^2 + (M1 z+n*SB d R z)^2 := by rw [b4]; gcongr
        _ = _ := by ring
    rw [hD]; simp only
    rw [abs_mul, abs_two]
    gcongr
    calc _ ≤ |x * h (SB d R z / x) * (M1 z/(M1 z+n*SB d R z))| + |x * f (SB d R z / x) * ((M2 z*SB d R z - M1 z^2)/(M1 z+n*SB d R z)^2)| := abs_sub _ _
      _ ≤ x*Cf*1 + x*Cf*(1 + (N:ℝ)^2/n^2) := by
        rw [abs_mul (x * h _) _, abs_mul (x * f _) _, abs_of_nonneg (by positivity : 0 ≤ x * h (SB d R z / x)), abs_of_nonneg (by positivity : 0 ≤ x * f (SB d R z / x))]
        gcongr
        · exact hhC _
        · exact hfC _
      _ = _ := by ring
  have hder : ∀ z, ∀ c : ℝ, 0 < c → HasDerivAt (fun c : ℝ => G (c • z)) (D (c • z) / c) c := by
    intro z c hc
    have e : ∀ c : ℝ, ∀ k, wk d R (c • z) k = c^(2*k) * wk d R z k := by
      intro c k; simp only [wk, bt_smul, Finset.mul_sum, mul_assoc]
    have := dil_deriv N (wk d R z) (hw z) (hw0 z) hn hx hf hc
    simp only [← e] at this
    exact this
  have hI := gibp 0 C hGm hDm (fun z => by simpa using (hGb z).trans (by linarith)) (fun z => by simpa using (hDb z).trans (by linarith)) hder
  have iD : Integrable D (gN N) := poly_gN 0 C hDm (fun z => by simpa using (hDb z).trans (by linarith))
  have iG : Integrable (fun z => G z * (qq z - N)) (gN N) := by
    refine poly_gN 1 ((x*Cf/n)*(1+N)) (by have hq := (qq_cont (N := N)).measurable; fun_prop) fun z => ?_
    have := qq_nonneg z
    rw [abs_mul, pow_one, mul_assoc]
    refine mul_le_mul (hGb z) ?_ (abs_nonneg _) hC1
    have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
    rw [abs_le]; constructor <;> nlinarith
  have iU : Integrable (fun z => x * h (SB d R z / x) - x * f (SB d R z / x)) (gN N) := by
    refine poly_gN 0 (x*Cf) (by have hSB := SB_meas d R (N := N); fun_prop) fun z => ?_
    have h3 := hf0 (SB d R z / x); have h4 := hh0 (SB d R z / x)
    have h5 := mul_le_mul_of_nonneg_left (hfC (SB d R z / x)) hx.le
    have h6 := mul_le_mul_of_nonneg_left (hhC (SB d R z / x)) hx.le
    have h7 := mul_nonneg hx.le h3
    have h8 := mul_nonneg hx.le h4
    simp only [pow_zero, mul_one]
    rw [abs_le]; constructor <;> linarith
  have e : ∫ z : Fin N → ℝ, (x * h (SB d R z / x) - x * f (SB d R z / x)) ∂(gN N)
      = ∫ z : Fin N → ℝ, ((x * h (SB d R z / x) - x * f (SB d R z / x)) - (1/2 * D z - 1/2 * (G z * (qq z - N)))) ∂(gN N) := by
    have i2 : Integrable (fun z => 1/2 * D z - 1/2 * (G z * (qq z - N))) (gN N) :=
      (iD.const_mul _).sub (iG.const_mul _)
    rw [integral_sub iU i2, integral_sub (iD.const_mul _) (iG.const_mul _),
      integral_const_mul (1/2) D, integral_const_mul (1/2) (fun z => G z * (qq z - N)), hI]
    ring
  rw [e, ← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z => ?_)
  rw [Real.enorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 := hf0 (SB d R z / x); have h4 := hh0 (SB d R z / x)
  have key := weights_bound N (wk d R z) (hw z) (H := (qq z - N)/2) (u := x * h (SB d R z / x)) (v := x * f (SB d R z / x))
    hn hθ hθ1 (by positivity) (by positivity) (hS z)
  rw [div_mul_eq_mul_div (x * h (SB d R z / x) + x * f (SB d R z / x)), le_div_iff₀ (hS z)]
  refine le_trans (le_of_eq ?_) key
  congr 2
  rw [hD, hG]
  simp only [hM1, hM2, SB]
  ring
end Fig

namespace Fig
open scoped ENNReal

structure Sys {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (d : ℝ) (z S : ℕ → Ω → ℝ) : Prop where
  zm : ∀ i, Measurable (z i)
  Sm : ∀ i, Measurable (S i)
  recu : ∀ᵐ ω ∂P, ∀ i, HasSum (fun j => coef d (j+1) * (z (i+j+1) ω^2 * S (i+j+1) ω)) (S i ω - 1)
  one : ∀ᵐ ω ∂P, ∀ i, 1 ≤ S i ω
  law : ∀ i, P.map (S i) = P.map (S 0)
  zlaw : ∀ i, P.map (z i) = gaussianReal 0 1
  zind : iIndepFun z P
  block : ∀ M, IndepFun (fun ω (i : Fin M) => z (i+1) ω) (fun ω (j : ℕ) => (z (M+j+1) ω, S (M+j) ω)) P
  mom : ∀ p : ℝ, 0 < p → p < 1 → ∫⁻ ω, ENNReal.ofReal (S 0 ω ^ p) ∂P < ⊤

lemma lint_sq : ∫⁻ t : ℝ, ENNReal.ofReal (t^2) ∂(gaussianReal 0 1) = 1 := by
  have hi : Integrable (fun t : ℝ => t^2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun t => sq_nonneg t)]
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_sub (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp))] at h
  have h0 := integral_id_gaussianReal (μ := 0) (v := 1)
  simp only [id, Pi.pow_apply] at h h0
  rw [h0] at h
  simp at h
  rw [h]; simp

lemma lint_coef {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) : ∑' j : ℕ, ENNReal.ofReal (coef d (j+1)) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => (coef_pos hd0 hd1 j).le) (hasSum_coef hd0 hd1).summable,
    (hasSum_coef hd0 hd1).tsum_eq]; simp

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℝ} {z S : ℕ → Ω → ℝ}
  (hd0 : 0 < d) (hd1 : d < 1) (H : Sys P d z S)

include H in
lemma indep_one (i : ℕ) : IndepFun (z (i+1)) (S (i+1)) P := by
  have h := H.block (i+1)
  exact h.comp (φ := fun v : Fin (i+1) → ℝ => v ⟨i, by omega⟩) (ψ := fun w : ℕ → ℝ × ℝ => (w 0).2)
    (measurable_pi_apply _) (by fun_prop)

include H in
/-- integrate a function of `z_i, S_i` -/
lemma lint_pair (i : ℕ) {F : ℝ → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ ω, F (z (i+1) ω) (S (i+1) ω) ∂P = ∫⁻ ω, ∫⁻ t, F t (S 0 ω) ∂(gaussianReal 0 1) ∂P := by
  have h := (indepFun_iff_map_prod_eq_prod_map_map (H.zm _).aemeasurable (H.Sm _).aemeasurable).1 (indep_one H i)
  have h1 : ∫⁻ ω, F (z (i+1) ω) (S (i+1) ω) ∂P = ∫⁻ p, Function.uncurry F p ∂(P.map fun ω => (z (i+1) ω, S (i+1) ω)) := by
    rw [lintegral_map hF ((H.zm _).prodMk (H.Sm _))]; rfl
  have hp : IsProbabilityMeasure (P.map (S 0)) := Measure.isProbabilityMeasure_map (H.Sm 0).aemeasurable
  rw [h1, h, H.zlaw, H.law, lintegral_prod_symm' _ hF, lintegral_map (hF.lintegral_prod_left') (H.Sm 0)]
  rfl

noncomputable def phx (η x s : ℝ) : ℝ := s * min 1 ((s/x)^(-η))

lemma phx_anti {η x : ℝ} (hη : 0 < η) (hx : 0 < x) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    min 1 ((t/x)^(-η)) ≤ min 1 ((s/x)^(-η)) := by
  refine min_le_min le_rfl ?_
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)

lemma phx_eq {η x s : ℝ} (hx : 0 < x) (hs : 0 < s) : s * (s/x)^(-η) = x^η * s^(1-η) := by
  rw [Real.div_rpow hs.le hx.le, Real.rpow_neg hs.le, Real.rpow_neg hx.le, Real.rpow_sub hs, Real.rpow_one]
  field_simp

include hd0 hd1 H in
lemma potential {η ρ x : ℝ} (hη : 0 < η) (hη1 : η < 1) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hx : 0 < x)
    (hr : (∑' j, ENNReal.ofReal (coef d (j+1)^(1-η))) * ∫⁻ t, ENNReal.ofReal ((t^2)^(1-η)) ∂(gaussianReal 0 1)
      ≤ ENNReal.ofReal ρ) :
    ∫⁻ ω, (if x < S 0 ω then ENNReal.ofReal (x^η * S 0 ω^(1-η)) else 0) ∂P ≤ ENNReal.ofReal (1/(1-ρ)) := by
  have hm : ∀ s : ℝ, 0 ≤ min 1 ((s/x)^(-η)) ∨ s < 0 := by
    intro s
    rcases lt_or_ge s 0 with h | h
    · exact Or.inr h
    · exact Or.inl (le_min zero_le_one (Real.rpow_nonneg (by positivity) _))
  have s1 : ∀ᵐ ω ∂P, ENNReal.ofReal (phx η x (S 0 ω)) ≤
      1 + ∑' j, ENNReal.ofReal (phx η x (coef d (j+1) * (z (j+1) ω^2 * S (j+1) ω))) := by
    filter_upwards [H.recu, H.one] with ω h1 h2
    have h3 := h1 0
    simp only [zero_add] at h3
    set m := min 1 ((S 0 ω/x)^(-η)) with hmdef
    have hS0 : 0 < S 0 ω := by linarith [h2 0]
    have m0 : 0 ≤ m := le_min zero_le_one (Real.rpow_nonneg (by positivity) _)
    have m1 : m ≤ 1 := min_le_left _ _
    have ht0 : ∀ j, 0 ≤ coef d (j+1) * (z (j+1) ω^2 * S (j+1) ω) := fun j =>
      mul_nonneg (coef_pos hd0 hd1 j).le (mul_nonneg (sq_nonneg _) (by linarith [h2 (j+1)]))
    have h4 := h3.mul_right m
    have e : phx η x (S 0 ω) = m + ∑' j, coef d (j+1) * (z (j+1) ω^2 * S (j+1) ω) * m := by
      rw [h4.tsum_eq]; unfold phx; ring
    rw [e, ENNReal.ofReal_add m0 (tsum_nonneg fun j => mul_nonneg (ht0 j) m0),
      ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (ht0 j) m0) h4.summable]
    refine add_le_add (by simpa using ENNReal.ofReal_le_ofReal m1) (ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal ?_)
    unfold phx
    rcases (ht0 j).eq_or_lt with h5 | h5
    · rw [← h5]; simp
    · refine mul_le_mul_of_nonneg_left (phx_anti hη hx h5 ?_) h5.le
      have := le_hasSum h3 j (fun i _ => ht0 i)
      linarith
  have mph : Measurable (phx η x) := by unfold phx; fun_prop
  set Mp := ∫⁻ t, ENNReal.ofReal ((t^2)^(1-η)) ∂(gaussianReal 0 1) with hMp
  have s2 : ∫⁻ ω, ENNReal.ofReal (phx η x (S 0 ω)) ∂P ≤
      1 + ∫⁻ ω, min (ENNReal.ofReal (S 0 ω)) (ENNReal.ofReal (ρ * (x^η * S 0 ω^(1-η)))) ∂P := by
    calc _ ≤ ∫⁻ ω, (1 + ∑' j, ENNReal.ofReal (phx η x (coef d (j+1) * (z (j+1) ω^2 * S (j+1) ω)))) ∂P := lintegral_mono_ae s1
      _ = 1 + ∑' j, ∫⁻ ω, ENNReal.ofReal (phx η x (coef d (j+1) * (z (j+1) ω^2 * S (j+1) ω))) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_tsum]
        · simp
        · intro j
          have := H.zm (j+1); have := H.Sm (j+1)
          exact (by fun_prop : Measurable _).aemeasurable
      _ = 1 + ∑' j, ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (phx η x (coef d (j+1) * (t^2 * S 0 ω))) ∂(gaussianReal 0 1) ∂P := by
        congr 1; refine tsum_congr fun j => ?_
        exact lint_pair H j (F := fun t s => ENNReal.ofReal (phx η x (coef d (j+1) * (t^2 * s))))
          (by unfold Function.uncurry; fun_prop)
      _ = 1 + ∫⁻ ω, ∑' j, ∫⁻ t, ENNReal.ofReal (phx η x (coef d (j+1) * (t^2 * S 0 ω))) ∂(gaussianReal 0 1) ∂P := by
        rw [lintegral_tsum]
        intro j
        have h0 : Measurable (Function.uncurry fun (ω : Ω) (t:ℝ) => ENNReal.ofReal (phx η x (coef d (j+1) * (t^2 * S 0 ω)))) := by
          have := H.Sm 0
          unfold Function.uncurry; fun_prop
        exact h0.lintegral_prod_right'.aemeasurable
      _ ≤ _ := by
        gcongr 1 + ?_
        refine lintegral_mono_ae ?_
        filter_upwards [H.one] with ω h2
        have hs : 0 < S 0 ω := by linarith [h2 0]
        set s := S 0 ω
        refine le_min ?_ ?_
        · calc _ ≤ ∑' j, ∫⁻ t, ENNReal.ofReal (coef d (j+1)) * ENNReal.ofReal s * ENNReal.ofReal (t^2) ∂(gaussianReal 0 1) := by
                refine ENNReal.tsum_le_tsum fun j => lintegral_mono fun t => ?_
                have := coef_pos hd0 hd1 j
                rw [← ENNReal.ofReal_mul this.le, ← ENNReal.ofReal_mul (by positivity)]
                refine ENNReal.ofReal_le_ofReal ?_
                unfold phx
                calc _ ≤ coef d (j+1) * (t^2 * s) * 1 := by gcongr; exact min_le_left _ _
                  _ = _ := by ring
            _ = ENNReal.ofReal s := by
                simp_rw [lintegral_const_mul _ (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (t^2)), lint_sq, mul_one]
                rw [ENNReal.tsum_mul_right, lint_coef hd0 hd1, one_mul]
        · calc _ ≤ ∑' j, ∫⁻ t, ENNReal.ofReal (coef d (j+1)^(1-η)) * ENNReal.ofReal (x^η * s^(1-η)) * ENNReal.ofReal ((t^2)^(1-η)) ∂(gaussianReal 0 1) := by
                refine ENNReal.tsum_le_tsum fun j => lintegral_mono fun t => ?_
                have := coef_pos hd0 hd1 j
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                refine ENNReal.ofReal_le_ofReal ?_
                unfold phx
                rcases (sq_nonneg t).eq_or_lt with h5 | h5
                · rw [← h5]; simp only [zero_mul, mul_zero]; positivity
                · have h6 : 0 < coef d (j+1) * (t^2 * s) := by positivity
                  calc _ ≤ coef d (j+1) * (t^2 * s) * ((coef d (j+1) * (t^2 * s)/x)^(-η)) := by gcongr; exact min_le_right _ _
                    _ = _ := by
                      rw [phx_eq hx h6, Real.mul_rpow this.le (by positivity), Real.mul_rpow (by positivity) hs.le]; ring
            _ = (∑' j, ENNReal.ofReal (coef d (j+1)^(1-η))) * Mp * ENNReal.ofReal (x^η * s^(1-η)) := by
                simp_rw [lintegral_const_mul _ (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal ((t^2)^(1-η)))]
                rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]; ring
            _ ≤ ENNReal.ofReal ρ * ENNReal.ofReal (x^η * s^(1-η)) := by gcongr
            _ = _ := by rw [← ENNReal.ofReal_mul hρ.le]
  set Ψ := ∫⁻ ω, min (ENNReal.ofReal (S 0 ω)) (ENNReal.ofReal (ρ * (x^η * S 0 ω^(1-η)))) ∂P with hΨ
  have fin : Ψ ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (b := ENNReal.ofReal (ρ * x^η) * ∫⁻ ω, ENNReal.ofReal (S 0 ω^(1-η)) ∂P) ?_
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (H.mom _ (by linarith) (by linarith))))
    have := H.Sm 0
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono fun ω => (min_le_right _ _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
  set I := ∫⁻ ω, (if x < S 0 ω then ENNReal.ofReal (x^η * S 0 ω^(1-η)) else 0) ∂P with hI
  have s3 : Ψ + ENNReal.ofReal (1-ρ) * I ≤ ∫⁻ ω, ENNReal.ofReal (phx η x (S 0 ω)) ∂P := by
    have m0 := H.Sm 0
    have mI : Measurable fun ω => (if x < S 0 ω then ENNReal.ofReal (x^η * S 0 ω^(1-η)) else 0) :=
      Measurable.ite (measurableSet_lt measurable_const m0) (by fun_prop) measurable_const
    rw [hI, hΨ, ← lintegral_const_mul _ mI, ← lintegral_add_right _ (mI.const_mul _)]
    refine lintegral_mono_ae ?_
    filter_upwards [H.one] with ω h2
    have hs : 0 < S 0 ω := by linarith [h2 0]
    set s := S 0 ω
    split_ifs with h
    · have e : phx η x s = x^η * s^(1-η) := by
        unfold phx
        rw [min_eq_right, phx_eq hx hs]
        exact Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div hx).2 h.le) (by linarith)
      rw [e]
      calc _ ≤ ENNReal.ofReal (ρ * (x^η * s^(1-η))) + ENNReal.ofReal (1-ρ) * ENNReal.ofReal (x^η * s^(1-η)) := by
            gcongr; exact min_le_right _ _
        _ = _ := by
            have h7 : 0 ≤ 1-ρ := by linarith
            rw [← ENNReal.ofReal_mul h7, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    · have e : phx η x s = s := by
        unfold phx
        rw [min_eq_left, mul_one]
        rw [Real.rpow_neg (by positivity)]
        refine (one_le_inv₀ (by positivity)).2 (Real.rpow_le_one (by positivity) ?_ hη.le)
        rw [div_le_one hx]; exact not_lt.1 h
      rw [e, mul_zero, add_zero]; exact min_le_left _ _
  have s4 : ENNReal.ofReal (1-ρ) * I ≤ 1 := by
    have := s3.trans s2
    rw [add_comm 1 Ψ] at this
    exact (ENNReal.add_le_add_iff_left fin).1 this
  rw [one_div, ENNReal.ofReal_inv_of_pos (by linarith), ← one_div, ENNReal.le_div_iff_mul_le (Or.inl (by simp; linarith)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact s4
end
end Fig

namespace Fig
open scoped ENNReal

noncomputable def om (η s : ℝ) : ℝ := min (s^η) (s^(-η))

lemma om_nonneg {η s : ℝ} (hs : 0 ≤ s) : 0 ≤ om η s :=
  le_min (Real.rpow_nonneg hs _) (Real.rpow_nonneg hs _)

lemma om_meas {η : ℝ} : Measurable (om η) := by unfold om; fun_prop

lemma om_comp {η κ s r : ℝ} (hη : 0 < η) (hκ : 1 ≤ κ) (hs : 0 < s) (h1 : s ≤ r) (h2 : r ≤ κ * s) :
    om η s ≤ κ^η * om η r := by
  have hr : 0 < r := by linarith
  have hκ0 : 0 < κ := by linarith
  have hk1 : 1 ≤ κ^η := Real.one_le_rpow hκ hη.le
  unfold om
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine min_le_min ?_ ?_
  · calc s^η ≤ r^η := Real.rpow_le_rpow hs.le h1 hη.le
      _ ≤ κ^η * r^η := le_mul_of_one_le_left (by positivity) hk1
  · have : (κ*s)^(-η) ≤ r^(-η) := Real.rpow_le_rpow_of_nonpos hr h2 (by linarith)
    rw [Real.mul_rpow hκ0.le hs.le] at this
    calc s^(-η) = κ^η * (κ^(-η) * s^(-η)) := by
          rw [← mul_assoc, ← Real.rpow_add hκ0]; simp
      _ ≤ _ := by gcongr

/-- package of tail bounds for `S 0` -/
structure Tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : Ω → ℝ) (η C : ℝ) : Prop where
  pos : 0 < C
  tail : ∀ t : ℝ, 0 < t → P {ω | t < T ω} ≤ ENNReal.ofReal (C/t)
  trunc : ∀ y : ℝ, 0 < y → ∫⁻ ω, ENNReal.ofReal (min (T ω) y ^ (1+η)) ∂P ≤ ENNReal.ofReal (C * y^η)
  omb : ∀ y : ℝ, 0 < y → ∫⁻ ω, ENNReal.ofReal (T ω * om η (T ω / y)) ∂P ≤ ENNReal.ofReal C

lemma tail_of_potential {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → ℝ}
    (hT : Measurable T) (h1 : ∀ᵐ ω ∂P, 1 ≤ T ω) {η C : ℝ} (hη : 0 < η) (hη1 : η < 1) (hC : 0 < C)
    (hp : ∀ x : ℝ, 0 < x → ∫⁻ ω, (if x < T ω then ENNReal.ofReal (x^η * T ω^(1-η)) else 0) ∂P ≤ ENNReal.ofReal C) :
    ∃ C', Tail P T η C' := by
  have ht : ∀ t : ℝ, 0 < t → P {ω | t < T ω} ≤ ENNReal.ofReal (C/t) := by
    intro t ht
    have h2 : ENNReal.ofReal t * P {ω | t < T ω} ≤ ENNReal.ofReal C := by
      refine le_trans ?_ (hp t ht)
      rw [← lintegral_indicator_const (measurableSet_lt measurable_const hT)]
      refine lintegral_mono fun ω => ?_
      by_cases h : t < T ω
      · rw [Set.indicator_of_mem (by exact h), if_pos h]
        refine ENNReal.ofReal_le_ofReal ?_
        calc t = t^η * t^(1-η) := by rw [← Real.rpow_add ht]; simp
          _ ≤ _ := by gcongr
      · rw [Set.indicator_of_notMem (by exact h), if_neg h]
    rw [ENNReal.ofReal_div_of_pos ht, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using ht)) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h2
  set C2 := (1+η) * (C/η) with hC2
  have hC20 : 0 < C2 := by positivity
  have htr : ∀ y : ℝ, 0 < y → ∫⁻ ω, ENNReal.ofReal (min (T ω) y ^ (1+η)) ∂P ≤ ENNReal.ofReal (C2 * y^η) := by
    intro y hy
    have nn : 0 ≤ᵐ[P] fun ω => min (T ω) y := by
      filter_upwards [h1] with ω h
      show (0:ℝ) ≤ min (T ω) y
      exact le_min (by linarith) hy.le
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul P nn (by fun_prop) (by positivity : 0 < 1+η)]
    have hii : IntegrableOn (fun t : ℝ => t^(η-1)) (Set.Ioc 0 y) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.le).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have hI : ∫⁻ t in Set.Ioc (0:ℝ) y, ENNReal.ofReal (t^(η-1)) = ENNReal.ofReal (y^η/η) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hii]
      · rw [← intervalIntegral.integral_of_le hy.le, integral_rpow (Or.inl (by linarith))]
        simp [Real.zero_rpow hη.ne']
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact Real.rpow_nonneg ht.1.le _
    calc _ ≤ ENNReal.ofReal (1+η) * ∫⁻ t in Set.Ioi (0:ℝ), (Set.Ioc (0:ℝ) y).indicator (fun t => ENNReal.ofReal C * ENNReal.ofReal (t^(η-1))) t := by
          gcongr ENNReal.ofReal (1+η) * ?_
          refine setLIntegral_mono' measurableSet_Ioi fun t ht0 => ?_
          have ht0' : 0 < t := ht0
          by_cases hty : t ≤ y
          · rw [Set.indicator_of_mem (show t ∈ Set.Ioc (0:ℝ) y from ⟨ht0', hty⟩)]
            calc _ ≤ ENNReal.ofReal (C/t) * ENNReal.ofReal (t^(1+η-1)) := by
                  gcongr
                  refine (measure_mono fun ω hω => ?_).trans (ht t ht0')
                  have hω' : t < min (T ω) y := hω
                  exact lt_of_lt_of_le hω' (min_le_left _ _)
              _ = _ := by
                  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC.le]
                  congr 1
                  rw [show 1+η-1 = (η-1)+1 by ring, Real.rpow_add ht0', Real.rpow_one]; field_simp
          · have : {a | t < min (T a) y} = ∅ := by
              ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
              exact (min_le_right _ _).trans (not_le.1 hty).le
            rw [this]; simp
      _ = ENNReal.ofReal (1+η) * (ENNReal.ofReal C * ENNReal.ofReal (y^η/η)) := by
          rw [setLIntegral_indicator measurableSet_Ioc, Set.inter_eq_left.2 (fun t ht => ht.1), lintegral_const_mul _ (by fun_prop), hI]
      _ = _ := by
          rw [← ENNReal.ofReal_mul hC.le, ← ENNReal.ofReal_mul (by positivity), hC2]; congr 1; ring
  refine ⟨C + C2, by positivity, fun t ht0 => (ht t ht0).trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith)),
    fun y hy => (htr y hy).trans (ENNReal.ofReal_le_ofReal (by gcongr; linarith)), fun y hy => ?_⟩
  calc _ ≤ ∫⁻ ω, ((if y < T ω then ENNReal.ofReal (y^η * T ω^(1-η)) else 0) + ENNReal.ofReal (y^(-η)) * ENNReal.ofReal (min (T ω) y ^ (1+η))) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [h1] with ω h
        have hs : 0 < T ω := by linarith
        by_cases hy1 : y < T ω
        · rw [if_pos hy1]
          refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
          rw [← phx_eq hy hs]
          exact mul_le_mul_of_nonneg_left (min_le_right _ _) hs.le
        · rw [if_neg hy1, zero_add, min_eq_left (not_lt.1 hy1), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc _ ≤ T ω * (T ω / y)^η := mul_le_mul_of_nonneg_left (min_le_left _ _) hs.le
            _ = _ := by rw [Real.div_rpow hs.le hy.le, Real.rpow_neg hy.le, Real.rpow_add hs, Real.rpow_one]; field_simp
    _ ≤ ENNReal.ofReal C + ENNReal.ofReal (y^(-η)) * ENNReal.ofReal (C2 * y^η) := by
        have mI : Measurable fun ω => (if y < T ω then ENNReal.ofReal (y^η * T ω^(1-η)) else 0) :=
          Measurable.ite (measurableSet_lt measurable_const hT) (by fun_prop) measurable_const
        rw [lintegral_add_left mI, lintegral_const_mul _ (by fun_prop)]
        gcongr
        · exact hp y hy
        · exact htr y hy
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hC.le hC20.le]
        congr 2
        rw [mul_left_comm, ← Real.rpow_add hy]; simp

lemma bt_congr (d : ℝ) {W W' : ℕ → ℝ} (k : ℕ) : ∀ b, (∀ i, 1 ≤ i → i ≤ b → W i = W' i) → bt d W k b = bt d W' k b := by
  induction k with
  | zero => intro b _; rfl
  | succ k ih =>
    intro b hb
    simp only [bt]
    rcases Nat.eq_zero_or_pos b with rfl | h0
    · simp
    · rw [hb b h0 le_rfl]
      congr 1
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [ih c fun i h1 h2 => hb i h1 (h2.trans (Finset.mem_range.1 hc).le)]

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℝ} {z S : ℕ → Ω → ℝ}
  (hd0 : 0 < d) (hd1 : d < 1) (H : Sys P d z S)

def blk (z : ℕ → Ω → ℝ) (M : ℕ) (ω : Ω) : Fin M → ℝ := fun i => z (i+1) ω

def yy (z S : ℕ → Ω → ℝ) (ω : Ω) (i : ℕ) : ℝ := z i ω^2 * S i ω

include H in
lemma blk_meas (M : ℕ) : Measurable (blk z M) := measurable_pi_lambda _ fun _ => H.zm _

lemma Wb_blk (M i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ M) (ω : Ω) : Wb (blk z M ω) i = z i ω^2 := by
  unfold Wb blk
  rw [dif_pos ⟨h1, h2⟩]
  simp only
  congr 2; omega

include H in
lemma blk_law (M : ℕ) : P.map (blk z M) = gN M := by
  have h : iIndepFun (fun i : Fin M => z (i+1)) P :=
    H.zind.precomp (g := fun i : Fin M => (i:ℕ)+1) (fun a b hab => Fin.ext (by simpa using hab))
  have := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (H.zm _).aemeasurable)).1 h
  unfold blk
  rw [this]
  congr 1; funext i; exact H.zlaw _

noncomputable def beta (d : ℝ) {M : ℕ} (v : Fin M → ℝ) : ℝ := SB d (fun _ => 1) v

noncomputable def kap (d : ℝ) (M : ℕ) : ℝ := (d*(1-d))⁻¹ * ((M:ℝ)+1)^2

include hd0 hd1 in
lemma kap_one (M : ℕ) : 1 ≤ kap d M := by
  unfold kap
  have hc : 0 < d*(1-d) := mul_pos hd0 (by linarith)
  have hc1 : d*(1-d) ≤ 1 := by nlinarith
  have := (one_le_inv₀ hc).2 hc1
  have : 1 ≤ ((M:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) M]
  nlinarith

include hd0 hd1 in
lemma beta_one {M : ℕ} (v : Fin M → ℝ) : 1 ≤ beta d v := by
  have h0 : ∀ k, 0 ≤ wk d (fun _ => 1) v k := fun k => Finset.sum_nonneg fun b _ =>
    mul_nonneg (bt_nonneg hd0 hd1 (Wb_nonneg v) k b) zero_le_one
  have h1 : wk d (fun _ => 1) v 0 = 1 := by simp [wk, bt]
  have h2 : wk d (fun _ => 1) v 0 ≤ beta d v :=
    Finset.single_le_sum (f := wk d (fun _ => 1) v) (fun k _ => h0 k) (Finset.mem_range.2 (Nat.succ_pos _))
  linarith

include hd0 hd1 H in
lemma good : ∀ᵐ ω ∂P, (∀ i, 0 ≤ yy z S ω i) ∧ (∀ i, 1 ≤ S i ω) ∧
    ∀ M, S 0 ω = SB d (RR d (yy z S ω) M) (blk z M ω) ∧ (∀ b, 1 ≤ RR d (yy z S ω) M b) ∧
      S 0 ω ≤ beta d (blk z M ω) * S M ω ∧ beta d (blk z M ω) * S M ω ≤ kap d M * S 0 ω := by
  filter_upwards [H.recu, H.one] with ω h1 h2
  have hy0 : ∀ i, 0 ≤ yy z S ω i := fun i => mul_nonneg (sq_nonneg _) (by linarith [h2 i])
  have hy : ∀ i, yy z S ω (i+1) = (fun i => z i ω^2) (i+1) * (fun i => S i ω) (i+1) := fun i => rfl
  refine ⟨hy0, h2, fun M => ?_⟩
  have e := expansion (d := d) (σ := fun i => S i ω) (W := fun i => z i ω^2) hd0 hd1 hy0 hy h1 M
  have e2 : S 0 ω = SB d (RR d (yy z S ω) M) (blk z M ω) := by
    refine Eq.trans e ?_
    unfold SB wk
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b hb => ?_
    rw [bt_congr d k b fun i h3 h4 => (Wb_blk M i h3 (h4.trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb))) ω).symm]
  have hb := fun k b => bt_nonneg hd0 hd1 (Wb_nonneg (blk z M ω)) k b
  refine ⟨e2, RR_one_le hd0 hd1 hy0 h1 M, ?_, ?_⟩
  · rw [e2]
    unfold beta SB wk
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (RR_le hd0 hd1 hy0 h1 M b) (hb k b)
  · rw [e2]
    unfold beta SB wk
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_one, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (RR_ge hd0 hd1 hy0 h1 M b) (hb k b)

include H in
lemma lint_block (M : ℕ) {F : (Fin M → ℝ) → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F)) :
    ∫⁻ ω, F (blk z M ω) (S M ω) ∂P = ∫⁻ ω, ∫⁻ ω', F (blk z M ω) (S 0 ω') ∂P ∂P := by
  have hi : IndepFun (blk z M) (S M) P :=
    (H.block M).comp (φ := id) (ψ := fun w : ℕ → ℝ × ℝ => (w 0).2) measurable_id (by fun_prop)
  have h := (indepFun_iff_map_prod_eq_prod_map_map (blk_meas H M).aemeasurable (H.Sm _).aemeasurable).1 hi
  have hp : IsProbabilityMeasure (P.map (S 0)) := Measure.isProbabilityMeasure_map (H.Sm 0).aemeasurable
  have h1 : ∫⁻ ω, F (blk z M ω) (S M ω) ∂P = ∫⁻ p, Function.uncurry F p ∂(P.map fun ω => (blk z M ω, S M ω)) := by
    rw [lintegral_map hF ((blk_meas H M).prodMk (H.Sm _))]; rfl
  rw [h1, h, H.law, lintegral_prod _ hF.aemeasurable, lintegral_map (hF.lintegral_prod_right') (blk_meas H M)]
  refine lintegral_congr fun ω => ?_
  exact lintegral_map (f := fun s => F (blk z M ω) s) (hF.comp measurable_prodMk_left) (H.Sm 0)

include H in
lemma lint_next (N i : ℕ) (hi : N ≤ i) {Φ : (Fin N → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (blk z N ω) * ENNReal.ofReal (z (i+1) ω^2) ∂P = ∫⁻ ω, Φ (blk z N ω) ∂P := by
  have h : IndepFun (fun ω => Φ (blk z N ω)) (fun ω => ENNReal.ofReal (z (i+1) ω^2)) P := by
    have := (H.block N).comp (φ := Φ) (ψ := fun w : ℕ → ℝ × ℝ => ENNReal.ofReal ((w (i-N)).1^2)) hΦ (by fun_prop)
    have e : N + (i-N) + 1 = i+1 := by omega
    simp only [Function.comp_def, e] at this
    exact this
  have hz := H.zm (i+1)
  have e : ∫⁻ ω, ENNReal.ofReal (z (i+1) ω^2) ∂P = 1 := by
    rw [← lint_sq, ← H.zlaw (i+1), lintegral_map (by fun_prop) hz]
  have := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (hΦ.comp (blk_meas H N)).aemeasurable (by fun_prop) h
  simp only [Pi.mul_apply, Function.comp_def] at this
  rw [this, e, mul_one]

include hd0 hd1 H in
/-- loss lemma -/
lemma loss {η C : ℝ} (hη : 0 < η) (hT : Tail P (S 0) η C) (N i : ℕ) (hi : N ≤ i) {x : ℝ} (hx : 0 < x)
    {Φ : (Fin N → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (blk z N ω) * ENNReal.ofReal (yy z S ω (i+1)) * ENNReal.ofReal (om η (S 0 ω / x)) ∂P ≤
      ENNReal.ofReal (C * kap d (i+1)^η) * ∫⁻ ω, Φ (blk z N ω) ∂P := by
  set κ := kap d (i+1) with hκ
  have hκ1 : 1 ≤ κ := kap_one hd0 hd1 _
  let res : (Fin (i+1) → ℝ) → (Fin N → ℝ) := fun v j => v ⟨j, by omega⟩
  have hres : Measurable res := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  let F : (Fin (i+1) → ℝ) → ℝ → ℝ≥0∞ := fun v s =>
    ENNReal.ofReal (κ^η) * (Φ (res v) * ENNReal.ofReal ((v ⟨i, by omega⟩)^2)) * ENNReal.ofReal (s * om η (s/(x/beta d v)))
  have hb : Measurable (beta d (M := i+1)) := by unfold beta; have hSB := SB_meas d (fun _ => 1) (N := i+1); fun_prop
  have hF : Measurable (Function.uncurry F) := by
    unfold Function.uncurry; simp only [F]; have hom := om_meas (η := η); fun_prop
  calc _ ≤ ∫⁻ ω, F (blk z (i+1) ω) (S (i+1) ω) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [good hd0 hd1 H] with ω ⟨h0, h1, h2⟩
        obtain ⟨-, -, h3, h4⟩ := h2 (i+1)
        have hS0 : 0 < S 0 ω := by linarith [h1 0]
        have hS1 : 0 < S (i+1) ω := by linarith [h1 (i+1)]
        have hb1 := beta_one hd0 hd1 (blk z (i+1) ω)
        have hbp : 0 < beta d (blk z (i+1) ω) := by linarith
        have h5 : om η (S 0 ω / x) ≤ κ^η * om η (S (i+1) ω / (x/beta d (blk z (i+1) ω))) := by
          refine om_comp hη hκ1 (by positivity) ?_ ?_
          · rw [div_div_eq_mul_div, mul_comm (S (i+1) ω)]; gcongr
          · rw [div_div_eq_mul_div, mul_comm (S (i+1) ω), ← mul_div_assoc]; gcongr
        have e1 : Φ (res (blk z (i+1) ω)) = Φ (blk z N ω) := rfl
        have e2 : (blk z (i+1) ω ⟨i, by omega⟩) = z (i+1) ω := rfl
        simp only [F]
        rw [e1, e2]
        have o1 := om_nonneg (η := η) (s := S (i+1) ω / (x/beta d (blk z (i+1) ω))) (by positivity)
        calc _ ≤ Φ (blk z N ω) * ENNReal.ofReal (yy z S ω (i+1)) * ENNReal.ofReal (κ^η * om η (S (i+1) ω / (x/beta d (blk z (i+1) ω)))) := by
              gcongr
          _ = _ := by
              unfold yy
              rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hS1.le]
              ring
    _ = ∫⁻ ω, ∫⁻ ω', F (blk z (i+1) ω) (S 0 ω') ∂P ∂P := lint_block H (i+1) hF
    _ ≤ ∫⁻ ω, ENNReal.ofReal (κ^η) * (Φ (blk z N ω) * ENNReal.ofReal (z (i+1) ω^2)) * ENNReal.ofReal C ∂P := by
        refine lintegral_mono fun ω => ?_
        have hb1 := beta_one hd0 hd1 (blk z (i+1) ω)
        have hS := H.Sm 0
        simp only [F]
        rw [lintegral_const_mul _ (by have hom := om_meas (η := η); fun_prop)]
        exact mul_le_mul_right (hT.omb _ (div_pos hx (by linarith))) _
    _ = _ := by
        have hz := H.zm (i+1)
        have hm : Measurable fun ω => Φ (blk z N ω) * ENNReal.ofReal (z (i+1) ω^2) :=
          (hΦ.comp (blk_meas H N)).mul (by fun_prop)
        rw [lintegral_mul_const _ (hm.const_mul _), lintegral_const_mul _ hm, lint_next H N i hi hΦ,
          ENNReal.ofReal_mul hT.pos.le]
        ring
end
end Fig

namespace Fig
open scoped ENNReal

noncomputable def cv (d : ℝ) (k b : ℕ) : ℝ := bt d (fun _ => 1) k b

lemma bt_poly {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (N k : ℕ) :
    ∀ b, ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Fin N → ℝ, bt d (Wb v) k b ≤ C * (1+qq v)^k := by
  induction k with
  | zero => intro b; exact ⟨1, zero_le_one, fun v => by simp only [bt]; split_ifs <;> simp⟩
  | succ k ih =>
    intro b
    choose C hC0 hC using ih
    refine ⟨∑ c ∈ Finset.range b, |coef d (b-c)| * C c, Finset.sum_nonneg fun c _ => mul_nonneg (abs_nonneg _) (hC0 c), fun v => ?_⟩
    have hq := qq_nonneg v
    have hW : Wb v b ≤ 1 + qq v := by
      unfold Wb
      split_ifs with h
      · have := Finset.single_le_sum (f := fun i => v i^2) (fun i _ => sq_nonneg _) (Finset.mem_univ (⟨b-1, by omega⟩ : Fin N))
        unfold qq; linarith
      · positivity
    have h2 : ∑ c ∈ Finset.range b, coef d (b-c) * bt d (Wb v) k c ≤ (∑ c ∈ Finset.range b, |coef d (b-c)| * C c) * (1+qq v)^k := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun c _ => ?_
      have h3 := bt_nonneg hd0 hd1 (Wb_nonneg v) k c
      rw [mul_assoc]
      exact mul_le_mul (le_abs_self _) (hC c v) h3 (abs_nonneg _)
    have h4 : 0 ≤ ∑ c ∈ Finset.range b, coef d (b-c) * bt d (Wb v) k c := by
      refine Finset.sum_nonneg fun c hc => mul_nonneg ?_ (bt_nonneg hd0 hd1 (Wb_nonneg v) k c)
      obtain ⟨e, he⟩ : ∃ e, b - c = e + 1 := ⟨b-c-1, by have := Finset.mem_range.1 hc; omega⟩
      rw [he]; exact (coef_pos hd0 hd1 e).le
    simp only [bt]
    calc _ ≤ (1+qq v) * ((∑ c ∈ Finset.range b, |coef d (b-c)| * C c) * (1+qq v)^k) := mul_le_mul hW h2 h4 (by positivity)
      _ = _ := by ring

lemma bt_second {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1) (N k b : ℕ) :
    Integrable (fun v : Fin N → ℝ => bt d (Wb v) k b) (gN N) ∧
    Integrable (fun v : Fin N → ℝ => bt d (Wb v) k b * (qq v - N - 2*k)^2) (gN N) ∧
    ∫ v : Fin N → ℝ, bt d (Wb v) k b * (qq v - N - 2*k)^2 ∂(gN N) = 2*(N+2*k) * ∫ v : Fin N → ℝ, bt d (Wb v) k b ∂(gN N) := by
  obtain ⟨C, hC0, hC⟩ := bt_poly hd0 hd1 N k b
  have hb0 := fun v : Fin N → ℝ => bt_nonneg hd0 hd1 (Wb_nonneg v) k b
  have up : ∀ (v : Fin N → ℝ) (m : ℕ), (1+qq v)^m ≤ (1+4*qq v)^m := fun v m => by
    have := qq_nonneg v; gcongr; linarith
  have i0 : Integrable (fun v : Fin N → ℝ => bt d (Wb v) k b) (gN N) :=
    poly_gN k C (by have hbt := fun b => bt_meas (N := N) d k b; fun_prop) fun v => by
      rw [abs_of_nonneg (hb0 v)]; exact (hC v).trans (mul_le_mul_of_nonneg_left (up v k) hC0)
  have b1 : ∀ v : Fin N → ℝ, bt d (Wb v) k b * qq v ≤ C * (1+qq v)^(k+1) := fun v => by
    have := qq_nonneg v
    calc _ ≤ (C * (1+qq v)^k) * (1+qq v) := mul_le_mul (hC v) (by linarith) this (by positivity)
      _ = _ := by ring
  have b2 : ∀ v : Fin N → ℝ, bt d (Wb v) k b * qq v^2 ≤ C * (1+qq v)^(k+2) := fun v => by
    have := qq_nonneg v
    calc _ ≤ (C * (1+qq v)^k) * (1+qq v)^2 := mul_le_mul (hC v) (by gcongr; linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have i1 : Integrable (fun v : Fin N → ℝ => bt d (Wb v) k b * qq v) (gN N) :=
    poly_gN (k+1) C (by have hbt := fun b => bt_meas (N := N) d k b; have hq := (qq_cont (N := N)).measurable; fun_prop) fun v => by
      rw [abs_of_nonneg (mul_nonneg (hb0 v) (qq_nonneg v))]; exact (b1 v).trans (mul_le_mul_of_nonneg_left (up v _) hC0)
  have i2 : Integrable (fun v : Fin N → ℝ => bt d (Wb v) k b * qq v^2) (gN N) :=
    poly_gN (k+2) C (by have hbt := fun b => bt_meas (N := N) d k b; have hq := (qq_cont (N := N)).measurable; fun_prop) fun v => by
      rw [abs_of_nonneg (mul_nonneg (hb0 v) (sq_nonneg _))]; exact (b2 v).trans (mul_le_mul_of_nonneg_left (up v _) hC0)
  have pw : ∀ (v : Fin N → ℝ) (m : ℕ) (A c : ℝ), 0 < c → HasDerivAt (fun c : ℝ => c^(2*m) * A) (((2*m : ℕ):ℝ) * (c^(2*m) * A) / c) c := by
    intro v m A c hc
    refine ((hasDerivAt_pow (2*m) c).mul_const A).congr_deriv ?_
    rcases m with _ | m
    · simp
    · rw [show 2*(m+1) - 1 = 2*m+1 by omega, show 2*(m+1) = 2*m+1+1 by ring, pow_succ c (2*m+1)]
      field_simp
  have I1 : ∫ v : Fin N → ℝ, ((2*k:ℕ):ℝ) * bt d (Wb v) k b ∂(gN N) = ∫ v : Fin N → ℝ, bt d (Wb v) k b * (qq v - N) ∂(gN N) := by
    refine gibp k (C*(2*k+1)) (by have hbt := fun b => bt_meas (N := N) d k b; fun_prop) (by have hbt := fun b => bt_meas (N := N) d k b; fun_prop) (fun v => ?_) (fun v => ?_) (fun v c hc => ?_)
    · have := qq_nonneg v
      rw [abs_of_nonneg (hb0 v)]
      calc _ ≤ C * (1+4*qq v)^k := (hC v).trans (mul_le_mul_of_nonneg_left (up v _) hC0)
        _ ≤ C*(2*k+1) * (1+4*qq v)^k := by gcongr; nlinarith [mul_nonneg hC0 (Nat.cast_nonneg (α:=ℝ) k)]
    · have := qq_nonneg v
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hb0 v))]
      push_cast
      calc _ ≤ (2*(k:ℝ)) * (C * (1+qq v)^k) := by gcongr; exact hC v
        _ ≤ (2*(k:ℝ)+1) * (C * (1+qq v)^k) := by gcongr; linarith
        _ = _ := by ring
    · have := pw v k (bt d (Wb v) k b) c hc
      simp only [← bt_smul] at this
      exact this
  have I2 : ∫ v : Fin N → ℝ, ((2*(k+1):ℕ):ℝ) * (bt d (Wb v) k b * qq v) ∂(gN N) = ∫ v : Fin N → ℝ, (bt d (Wb v) k b * qq v) * (qq v - N) ∂(gN N) := by
    refine gibp (k+1) (C*(2*k+3)) (by have hbt := fun b => bt_meas (N := N) d k b; have hq := (qq_cont (N := N)).measurable; fun_prop) (by have hbt := fun b => bt_meas (N := N) d k b; have hq := (qq_cont (N := N)).measurable; fun_prop) (fun v => ?_) (fun v => ?_) (fun v c hc => ?_)
    · have := qq_nonneg v
      rw [abs_of_nonneg (mul_nonneg (hb0 v) (qq_nonneg v))]
      calc _ ≤ C * (1+4*qq v)^(k+1) := (b1 v).trans (mul_le_mul_of_nonneg_left (up v _) hC0)
        _ ≤ C*(2*k+3) * (1+4*qq v)^(k+1) := by gcongr; nlinarith [mul_nonneg hC0 (Nat.cast_nonneg (α:=ℝ) k)]
    · have := qq_nonneg v
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hb0 v) (qq_nonneg v)))]
      push_cast
      calc _ ≤ (2*((k:ℝ)+1)) * (C * (1+qq v)^(k+1)) := mul_le_mul_of_nonneg_left (b1 v) (by positivity)
        _ ≤ (2*(k:ℝ)+3) * (C * (1+qq v)^(k+1)) := by gcongr; linarith
        _ = _ := by ring
    · have := pw v (k+1) (bt d (Wb v) k b * qq v) c hc
      have e : ∀ c : ℝ, c^(2*(k+1)) * (bt d (Wb v) k b * qq v) = bt d (Wb (c • v)) k b * qq (c • v) := by
        intro c; rw [bt_smul, qq_smul]; ring
      simp only [e] at this
      exact this
  have e : ∀ v : Fin N → ℝ, bt d (Wb v) k b * (qq v - N - 2*k)^2 =
      bt d (Wb v) k b * qq v^2 - (2*(N+2*k)) * (bt d (Wb v) k b * qq v) + (N+2*k)^2 * bt d (Wb v) k b := fun v => by ring
  have i3 := (i2.sub (i1.const_mul (2*((N:ℝ)+2*k)))).add (i0.const_mul (((N:ℝ)+2*k)^2))
  refine ⟨i0, i3.congr (ae_of_all _ fun v => (e v).symm), ?_⟩
  simp_rw [e]
  have i4 : Integrable (fun v : Fin N → ℝ => bt d (Wb v) k b * qq v^2 - (2*(N+2*k)) * (bt d (Wb v) k b * qq v)) (gN N) :=
    i2.sub (i1.const_mul _)
  rw [integral_add i4 (i0.const_mul _), integral_sub i2 (i1.const_mul _), integral_const_mul, integral_const_mul]
  have e1 : ∀ v : Fin N → ℝ, bt d (Wb v) k b * (qq v - N) = bt d (Wb v) k b * qq v - N * bt d (Wb v) k b := fun v => by ring
  have e2 : ∀ v : Fin N → ℝ, bt d (Wb v) k b * qq v * (qq v - N) = bt d (Wb v) k b * qq v^2 - N * (bt d (Wb v) k b * qq v) := fun v => by ring
  simp_rw [e1] at I1
  simp_rw [e2] at I2
  rw [integral_sub i1 (i0.const_mul _), integral_const_mul, integral_const_mul] at I1
  rw [integral_sub i2 (i1.const_mul _), integral_const_mul, integral_const_mul] at I2
  push_cast at I1 I2
  set X0 := ∫ v : Fin N → ℝ, bt d (Wb v) k b ∂(gN N)
  set X1 := ∫ v : Fin N → ℝ, bt d (Wb v) k b * qq v ∂(gN N)
  set X2 := ∫ v : Fin N → ℝ, bt d (Wb v) k b * qq v^2 ∂(gN N)
  have r1 : X1 = (N+2*k) * X0 := by linarith
  have r2 : X2 = (2*(k+1)+N) * X1 := by linarith
  rw [r2, r1]; ring

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℝ} {z S : ℕ → Ω → ℝ}
  (hd0 : 0 < d) (hd1 : d < 1) (H : Sys P d z S)

include hd0 hd1 H in
lemma Ebt (k : ℕ) : ∀ b, ∫⁻ ω, ENNReal.ofReal (bt d (fun i => z i ω^2) k b) ∂P = ENNReal.ofReal (cv d k b) := by
  induction k with
  | zero => intro b; simp [bt, cv]
  | succ k ih =>
    intro b
    rcases b with _ | m
    · simp [bt, cv]
    · have hc : ∀ c ∈ Finset.range (m+1), 0 ≤ coef d (m+1-c) := fun c hc => by
        obtain ⟨e, he⟩ : ∃ e, m+1 - c = e + 1 := ⟨m-c, by have := Finset.mem_range.1 hc; omega⟩
        rw [he]; exact (coef_pos hd0 hd1 e).le
      let Φ : (Fin m → ℝ) → ℝ≥0∞ := fun v => ENNReal.ofReal (∑ c ∈ Finset.range (m+1), coef d (m+1-c) * bt d (Wb v) k c)
      have hΦ : Measurable Φ := by simp only [Φ]; have hbt := fun b => bt_meas (N := m) d k b; fun_prop
      have e : ∀ ω, ∑ c ∈ Finset.range (m+1), coef d (m+1-c) * bt d (fun i => z i ω^2) k c
          = ∑ c ∈ Finset.range (m+1), coef d (m+1-c) * bt d (Wb (blk z m ω)) k c := by
        intro ω
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [bt_congr d k c fun i h3 h4 => (Wb_blk m i h3 (h4.trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc))) ω).symm]
      calc _ = ∫⁻ ω, Φ (blk z m ω) * ENNReal.ofReal (z (m+1) ω^2) ∂P := by
            refine lintegral_congr fun ω => ?_
            simp only [bt, Φ]
            rw [ENNReal.ofReal_mul (sq_nonneg _), e, mul_comm]
        _ = ∫⁻ ω, Φ (blk z m ω) ∂P := lint_next H m m le_rfl hΦ
        _ = ∫⁻ ω, ∑ c ∈ Finset.range (m+1), ENNReal.ofReal (coef d (m+1-c)) * ENNReal.ofReal (bt d (fun i => z i ω^2) k c) ∂P := by
            refine lintegral_congr fun ω => ?_
            simp only [Φ]
            rw [← e, ENNReal.ofReal_sum_of_nonneg fun c hc' => mul_nonneg (hc c hc') (bt_nonneg hd0 hd1 (fun i => sq_nonneg _) k c)]
            exact Finset.sum_congr rfl fun c hc' => ENNReal.ofReal_mul (hc c hc')
        _ = ∑ c ∈ Finset.range (m+1), ENNReal.ofReal (coef d (m+1-c)) * ENNReal.ofReal (cv d k c) := by
            have hm : ∀ c, Measurable fun ω => bt d (fun i => z i ω^2) k c := by
              intro c
              have h1 : Measurable fun ω => bt d (Wb (blk z c ω)) k c := (bt_meas d k c).comp (blk_meas H c)
              have h2 : (fun ω => bt d (fun i => z i ω^2) k c) = fun ω => bt d (Wb (blk z c ω)) k c := by
                funext ω
                exact bt_congr d k c fun i h3 h4 => (Wb_blk c i h3 h4 ω).symm
              rw [h2]; exact h1
            rw [lintegral_finset_sum _ fun c _ => (hm c).ennreal_ofReal.const_mul _]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [lintegral_const_mul _ (hm c).ennreal_ofReal, ih]
        _ = _ := by
            unfold cv
            simp only [bt, one_mul]
            rw [ENNReal.ofReal_sum_of_nonneg fun c hc' => mul_nonneg (hc c hc') (bt_nonneg hd0 hd1 (fun i => zero_le_one) k c)]
            exact Finset.sum_congr rfl fun c hc' => (ENNReal.ofReal_mul (hc c hc')).symm

noncomputable def er (N n θ k : ℝ) : ℝ := 2*n/(k+n) + θ + 3*N/(θ*n^2)

include hd0 hd1 H in
lemma Egg (N k b : ℕ) (hk : k ≤ N) (hb : b ≤ N) {n θ : ℝ} (hn : 0 < n) (hθ : 0 < θ) :
    ∫⁻ ω, ENNReal.ofReal (bt d (Wb (blk z N ω)) k b * gg n θ ((qq (blk z N ω) - N)/2) k) ∂P
      ≤ ENNReal.ofReal (cv d k b * er N n θ k) := by
  obtain ⟨i0, i1, e⟩ := bt_second hd0 hd1 N k b
  have hb0 := fun v : Fin N → ℝ => bt_nonneg hd0 hd1 (Wb_nonneg v) k b
  have hcv : 0 ≤ cv d k b := bt_nonneg hd0 hd1 (fun _ => zero_le_one) k b
  have hE : ∫ v : Fin N → ℝ, bt d (Wb v) k b ∂(gN N) = cv d k b := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hb0) (bt_meas d k b).aestronglyMeasurable, ← blk_law H N,
      lintegral_map (bt_meas d k b).ennreal_ofReal (blk_meas H N)]
    have : ∀ ω, bt d (Wb (blk z N ω)) k b = bt d (fun i => z i ω^2) k b := fun ω =>
      bt_congr d k b fun i h3 h4 => Wb_blk N i h3 (h4.trans hb) ω
    simp_rw [this]
    rw [Ebt hd0 hd1 H, ENNReal.toReal_ofReal hcv]
  have hm : Measurable fun v : Fin N → ℝ => ENNReal.ofReal (bt d (Wb v) k b * gg n θ ((qq v - N)/2) k) := by
    unfold gg; have hbt := fun b => bt_meas (N := N) d k b; have hq := (qq_cont (N := N)).measurable; fun_prop
  rw [← lintegral_map (f := fun v : Fin N → ℝ => ENNReal.ofReal (bt d (Wb v) k b * gg n θ ((qq v - N)/2) k)) hm (blk_meas H N), blk_law H N]
  have eq : ∀ v : Fin N → ℝ, bt d (Wb v) k b * gg n θ ((qq v - N)/2) k
      = (2*n/(k+n)+θ) * bt d (Wb v) k b + (1/(2*(θ*n^2))) * (bt d (Wb v) k b * (qq v - N - 2*k)^2) := by
    intro v; unfold gg; field_simp; ring
  simp_rw [eq]
  have i4 : Integrable (fun v : Fin N → ℝ => (2*n/(k+n)+θ) * bt d (Wb v) k b
      + (1/(2*(θ*n^2))) * (bt d (Wb v) k b * (qq v - N - 2*k)^2)) (gN N) := (i0.const_mul _).add (i1.const_mul _)
  rw [← ofReal_integral_eq_lintegral_ofReal i4
    (ae_of_all _ fun v => by have := hb0 v; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_add (i0.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul, e, hE]
  have hkN : (k:ℝ) ≤ N := by exact_mod_cast hk
  unfold er
  have : 1/(2*(θ*n^2)) * (2*(N+2*k)*cv d k b) ≤ cv d k b * (3*N/(θ*n^2)) := by
    have e3 : 1/(2*(θ*n^2)) * (2*(N+2*k)*cv d k b) = cv d k b * ((N+2*k)/(θ*n^2)) := by field_simp
    rw [e3]; gcongr; linarith
  nlinarith
end
end Fig

namespace Fig
open scoped ENNReal

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℝ} {z S : ℕ → Ω → ℝ}
  (hd0 : 0 < d) (hd1 : d < 1) (H : Sys P d z S)

noncomputable def Rt (d : ℝ) (N : ℕ) (t : ℕ → ℝ × ℝ) (b : ℕ) : ℝ :=
  1 + (∑' j, ENNReal.ofReal (coef d (N-b+j+1) * ((t j).1^2 * (t (j+1)).2))).toReal

lemma Rt_meas (d : ℝ) (N b : ℕ) : Measurable (fun t => Rt d N t b) := by
  unfold Rt
  refine measurable_const.add (Measurable.ennreal_toReal (Measurable.ennreal_tsum fun j => ?_))
  fun_prop

def tl (z S : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℕ → ℝ × ℝ := fun j => (z (N+j+1) ω, S (N+j) ω)

include H in
lemma tl_meas (N : ℕ) : Measurable (tl z S N) := measurable_pi_lambda _ fun _ => (H.zm _).prodMk (H.Sm _)

lemma SBt_meas (d : ℝ) (N : ℕ) : Measurable (fun p : (Fin N → ℝ) × (ℕ → ℝ × ℝ) => SB d (Rt d N p.2) p.1) := by
  unfold SB wk
  exact Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun b _ =>
    ((bt_meas d k b).comp measurable_fst).mul ((Rt_meas d N b).comp measurable_snd)

lemma wkt_meas (d : ℝ) (N k : ℕ) : Measurable (fun p : (Fin N → ℝ) × (ℕ → ℝ × ℝ) => wk d (Rt d N p.2) p.1 k) := by
  unfold wk
  exact Finset.measurable_sum _ fun b _ =>
    ((bt_meas d k b).comp measurable_fst).mul ((Rt_meas d N b).comp measurable_snd)

include hd0 hd1 in
lemma Rt_eq {ω : Ω} {N : ℕ} (hy : ∀ i, 0 ≤ yy z S ω i) (b : ℕ) :
    Rt d N (tl z S N ω) b = RR d (yy z S ω) N b := by
  unfold Rt RR
  rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
  congr 1
  refine tsum_congr fun j => ?_
  have : (tl z S N ω j).1^2 * (tl z S N ω (j+1)).2 = yy z S ω (N+j+1) := rfl
  rw [this, ENNReal.toReal_ofReal (mul_nonneg (coef_pos hd0 hd1 _).le (hy _))]

include hd0 hd1 H in
lemma assembly {η C : ℝ} (hη : 0 < η) (hT : Tail P (S 0) η C) (N : ℕ)
    {n θ x Cf : ℝ} (hn : 0 < n) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hx : 0 < x) {f h : ℝ → ℝ}
    (hf : ∀ s, 0 < s → HasDerivAt f (h s / s) s) (hf0 : ∀ s, 0 ≤ f s) (hh0 : ∀ s, 0 ≤ h s)
    (hfC : ∀ s, f s ≤ Cf) (hhC : ∀ s, h s ≤ Cf) (hfm : Measurable f) (hhm : Measurable h)
    (hfh : ∀ s, 0 < s → h s + f s ≤ Cf * (s * om η s)) :
    ENNReal.ofReal |∫ ω, (x * h (S 0 ω / x) - x * f (S 0 ω / x)) ∂P| ≤
      ENNReal.ofReal Cf * ∑ k ∈ Finset.range (N+1), ∑ b ∈ Finset.range (N+1),
        (∫⁻ ω, ENNReal.ofReal (bt d (Wb (blk z N ω)) k b * gg n θ ((qq (blk z N ω) - N)/2) k) * ENNReal.ofReal (om η (S 0 ω / x)) ∂P
          + (∑' j, ENNReal.ofReal (coef d (N-b+j+1)) * ENNReal.ofReal (C * kap d (N+j+1)^η)) * ENNReal.ofReal (cv d k b * er N n θ k)) := by
  have hCf : 0 ≤ Cf := (hf0 0).trans (hfC 0)
  have hR1 : ∀ t b, 1 ≤ Rt d N t b := fun t b => by unfold Rt; have := ENNReal.toReal_nonneg (a := ∑' j, ENNReal.ofReal (coef d (N-b+j+1) * ((t j).1^2 * (t (j+1)).2))); linarith
  set F : (Fin N → ℝ) × (ℕ → ℝ × ℝ) → ℝ := fun p => x * h (SB d (Rt d N p.2) p.1 / x) - x * f (SB d (Rt d N p.2) p.1 / x) with hF
  have hSm := SBt_meas d N
  have hFm : Measurable F := by
    rw [hF]
    exact ((hhm.comp (hSm.div_const x)).const_mul x).sub ((hfm.comp (hSm.div_const x)).const_mul x)
  set ν := P.map (tl z S N) with hν
  have hνp : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (tl_meas H N).aemeasurable
  have hlaw : P.map (fun ω => (blk z N ω, tl z S N ω)) = (gN N).prod ν := by
    have hi : IndepFun (blk z N) (tl z S N) P := H.block N
    rw [(indepFun_iff_map_prod_eq_prod_map_map (blk_meas H N).aemeasurable (tl_meas H N).aemeasurable).1 hi, blk_law H N]
  have hpm : Measurable (fun ω => (blk z N ω, tl z S N ω)) := (blk_meas H N).prodMk (tl_meas H N)
  have hFb : ∀ p, ‖F p‖ ≤ x * Cf := by
    intro p
    have h5 := mul_le_mul_of_nonneg_left (hfC (SB d (Rt d N p.2) p.1 / x)) hx.le
    have h6 := mul_le_mul_of_nonneg_left (hhC (SB d (Rt d N p.2) p.1 / x)) hx.le
    have h7 := mul_nonneg hx.le (hf0 (SB d (Rt d N p.2) p.1 / x))
    have h8 := mul_nonneg hx.le (hh0 (SB d (Rt d N p.2) p.1 / x))
    rw [Real.norm_eq_abs, abs_le]; constructor <;> simp only [hF] <;> linarith
  have hFi : Integrable F ((gN N).prod ν) :=
    Integrable.of_bound hFm.aestronglyMeasurable (x*Cf) (ae_of_all _ hFb)
  have eA : ∫ ω, (x * h (S 0 ω / x) - x * f (S 0 ω / x)) ∂P = ∫ t, ∫ v, F (v, t) ∂(gN N) ∂ν := by
    rw [← integral_prod_symm F hFi, ← hlaw, integral_map hpm.aemeasurable hFm.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [good hd0 hd1 H] with ω ⟨h0, h1, h2⟩
    obtain ⟨e, -⟩ := h2 N
    have : Rt d N (tl z S N ω) = RR d (yy z S ω) N := funext fun b => Rt_eq hd0 hd1 h0 b
    simp only [hF]
    rw [this, ← e]
  set G : (Fin N → ℝ) × (ℕ → ℝ × ℝ) → ℝ≥0∞ := fun p => ENNReal.ofReal
      ((x * h (SB d (Rt d N p.2) p.1 / x) + x * f (SB d (Rt d N p.2) p.1 / x)) / SB d (Rt d N p.2) p.1 *
        ∑ k ∈ Finset.range (N+1), wk d (Rt d N p.2) p.1 k * gg n θ ((qq p.1 - N)/2) k) with hG
  have hggm : ∀ k : ℝ, Measurable (fun v : Fin N → ℝ => gg n θ ((qq v - N)/2) k) := fun k => by unfold gg; have hq := (qq_cont (N := N)).measurable; fun_prop
  have hGm : Measurable G := by
    rw [hG]
    refine Measurable.ennreal_ofReal (Measurable.mul (((( hhm.comp (hSm.div_const x)).const_mul x).add ((hfm.comp (hSm.div_const x)).const_mul x)).div hSm) ?_)
    exact Finset.measurable_sum _ fun k _ => (wkt_meas d N k).mul ((hggm k).comp measurable_fst)
  have s1 : ENNReal.ofReal |∫ ω, (x * h (S 0 ω / x) - x * f (S 0 ω / x)) ∂P| ≤ ∫⁻ ω, G (blk z N ω, tl z S N ω) ∂P := by
    calc _ ≤ ∫⁻ t, ENNReal.ofReal |∫ v, F (v, t) ∂(gN N)| ∂ν := by
          rw [eA, ← Real.enorm_eq_ofReal_abs]
          refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
          exact lintegral_congr fun t => Real.enorm_eq_ofReal_abs _
      _ ≤ ∫⁻ t, ∫⁻ v, G (v, t) ∂(gN N) ∂ν := lintegral_mono fun t =>
          blockB hd0 hd1 N (Rt d N t) (hR1 t) hn hθ hθ1 hx hf hf0 hh0 hfC hhC hfm hhm
      _ = _ := by rw [← lintegral_prod_symm' _ hGm, ← hlaw, lintegral_map hGm hpm]
  refine s1.trans ?_
  have mS := H.Sm 0
  let B : ℕ → ℕ → Ω → ℝ≥0∞ := fun k b ω => ENNReal.ofReal (bt d (Wb (blk z N ω)) k b * gg n θ ((qq (blk z N ω) - N)/2) k)
  let O : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (om η (S 0 ω / x))
  have mB : ∀ k b, Measurable (B k b) := fun k b =>
    (((bt_meas d k b).mul (hggm k)).comp (blk_meas H N)).ennreal_ofReal
  have mO : Measurable O := by simp only [O]; have hom := om_meas (η := η); fun_prop
  have mY : ∀ i, Measurable fun ω => ENNReal.ofReal (yy z S ω i) := fun i => by
    have := H.zm i; have := H.Sm i; unfold yy; fun_prop
  have s2 : ∀ᵐ ω ∂P, G (blk z N ω, tl z S N ω) ≤ ENNReal.ofReal Cf * ∑ k ∈ Finset.range (N+1), ∑ b ∈ Finset.range (N+1),
      (B k b ω * O ω + ∑' j, ENNReal.ofReal (coef d (N-b+j+1)) * (B k b ω * ENNReal.ofReal (yy z S ω (N+j+1)) * O ω)) := by
    filter_upwards [good hd0 hd1 H] with ω ⟨h0, h1, h2⟩
    obtain ⟨e, -⟩ := h2 N
    have eR : Rt d N (tl z S N ω) = RR d (yy z S ω) N := funext fun b => Rt_eq hd0 hd1 h0 b
    have e' : SB d (Rt d N (tl z S N ω)) (blk z N ω) = S 0 ω := by rw [eR, ← e]
    have hS0 : 0 < S 0 ω := by linarith [h1 0]
    have o0 := om_nonneg (η := η) (s := S 0 ω / x) (by positivity)
    have hb := fun k b => bt_nonneg hd0 hd1 (Wb_nonneg (blk z N ω)) k b
    have hg : ∀ k : ℕ, 0 ≤ gg n θ ((qq (blk z N ω) - N)/2) k := fun k => gg_nonneg hn hθ (Nat.cast_nonneg k)
    have hRp : ∀ b, 0 ≤ Rt d N (tl z S N ω) b := fun b => by linarith [hR1 (tl z S N ω) b]
    simp only [hG, e']
    have k1 : (x * h (S 0 ω / x) + x * f (S 0 ω / x)) / S 0 ω ≤ Cf * om η (S 0 ω / x) := by
      rw [div_le_iff₀ hS0]
      calc _ = x * (h (S 0 ω / x) + f (S 0 ω / x)) := by ring
        _ ≤ x * (Cf * (S 0 ω / x * om η (S 0 ω / x))) := by gcongr; exact hfh _ (by positivity)
        _ = _ := by field_simp
    have k2 : 0 ≤ ∑ k ∈ Finset.range (N+1), wk d (Rt d N (tl z S N ω)) (blk z N ω) k * gg n θ ((qq (blk z N ω) - N)/2) k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg (hb k b) (hRp b)) (hg k)
    calc _ ≤ ENNReal.ofReal (Cf * om η (S 0 ω / x) * ∑ k ∈ Finset.range (N+1), wk d (Rt d N (tl z S N ω)) (blk z N ω) k * gg n θ ((qq (blk z N ω) - N)/2) k) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right k1 k2)
      _ = ENNReal.ofReal Cf * (O ω * ∑ k ∈ Finset.range (N+1), ∑ b ∈ Finset.range (N+1), B k b ω * ENNReal.ofReal (Rt d N (tl z S N ω) b)) := by
          rw [mul_assoc, ENNReal.ofReal_mul hCf, ENNReal.ofReal_mul o0]
          congr 2
          have hwk : ∀ k : ℕ, 0 ≤ wk d (Rt d N (tl z S N ω)) (blk z N ω) k := fun k =>
            Finset.sum_nonneg fun b _ => mul_nonneg (hb k b) (hRp b)
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (hwk k) (hg k)]
          refine Finset.sum_congr rfl fun k _ => ?_
          unfold wk
          rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun b _ => mul_nonneg (mul_nonneg (hb k b) (hRp b)) (hg k)]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [B]
          rw [← ENNReal.ofReal_mul (mul_nonneg (hb k b) (hg k))]; congr 1; ring
      _ ≤ _ := by
          rw [Finset.mul_sum]
          refine mul_le_mul_right (Finset.sum_le_sum fun k _ => ?_) _
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun b _ => ?_
          have r1 : ENNReal.ofReal (Rt d N (tl z S N ω) b) ≤ 1 + ∑' j, ENNReal.ofReal (coef d (N-b+j+1)) * ENNReal.ofReal (yy z S ω (N+j+1)) := by
            unfold Rt
            rw [ENNReal.ofReal_add zero_le_one ENNReal.toReal_nonneg, ENNReal.ofReal_one]
            gcongr
            refine ENNReal.ofReal_toReal_le.trans (ENNReal.tsum_le_tsum fun j => ?_)
            rw [ENNReal.ofReal_mul (coef_pos hd0 hd1 _).le]
            exact le_rfl
          calc _ ≤ O ω * (B k b ω * (1 + ∑' j, ENNReal.ofReal (coef d (N-b+j+1)) * ENNReal.ofReal (yy z S ω (N+j+1)))) := by gcongr
            _ = B k b ω * O ω + (O ω * B k b ω) * ∑' j, ENNReal.ofReal (coef d (N-b+j+1)) * ENNReal.ofReal (yy z S ω (N+j+1)) := by ring
            _ = _ := by
              rw [← ENNReal.tsum_mul_left]
              congr 1
              exact tsum_congr fun j => by ring
  refine (lintegral_mono_ae s2).trans ?_
  have m3 : ∀ k b j, Measurable fun ω => ENNReal.ofReal (coef d (N-b+j+1)) * (B k b ω * ENNReal.ofReal (yy z S ω (N+j+1)) * O ω) :=
    fun k b j => (((mB k b).mul (mY _)).mul mO).const_mul _
  have m4 : ∀ k b, Measurable fun ω => ∑' j, ENNReal.ofReal (coef d (N-b+j+1)) * (B k b ω * ENNReal.ofReal (yy z S ω (N+j+1)) * O ω) :=
    fun k b => Measurable.ennreal_tsum (m3 k b)
  have m5 : ∀ k b, Measurable fun ω => B k b ω * O ω + ∑' j, ENNReal.ofReal (coef d (N-b+j+1)) * (B k b ω * ENNReal.ofReal (yy z S ω (N+j+1)) * O ω) :=
    fun k b => ((mB k b).mul mO).add (m4 k b)
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun b _ => m5 k b),
    lintegral_finset_sum _ (fun k _ => Finset.measurable_sum _ fun b _ => m5 k b)]
  refine mul_le_mul_right (Finset.sum_le_sum fun k hk => ?_) _
  rw [lintegral_finset_sum _ (fun b _ => m5 k b)]
  refine Finset.sum_le_sum fun b hb => ?_
  have mBO : Measurable fun ω => B k b ω * O ω := (mB k b).mul mO
  have mBYO : ∀ j, Measurable fun ω => B k b ω * ENNReal.ofReal (yy z S ω (N+j+1)) * O ω := fun j =>
    ((mB k b).mul (mY _)).mul mO
  rw [lintegral_add_left mBO, lintegral_tsum fun j => (m3 k b j).aemeasurable, ← ENNReal.tsum_mul_right]
  refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun j => ?_)
  rw [lintegral_const_mul _ (mBYO j), mul_assoc]
  refine mul_le_mul_right ?_ _
  have hΦ : Measurable fun v : Fin N → ℝ => ENNReal.ofReal (bt d (Wb v) k b * gg n θ ((qq v - N)/2) k) :=
    ((bt_meas d k b).mul (hggm k)).ennreal_ofReal
  refine (loss hd0 hd1 H hη hT N (N+j) (by omega) hx hΦ).trans ?_
  refine mul_le_mul_right ?_ _
  exact Egg hd0 hd1 H N k b (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)) hn hθ
end
end Fig

namespace Fig
open scoped ENNReal

section
variable {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)

lemma cv_swap (d : ℝ) (N k : ℕ) (g : ℕ → ℝ) :
    ∑ b ∈ Finset.range (N+1), cv d (k+1) b * g b =
      ∑ c ∈ Finset.range (N+1), cv d k c * ∑ j ∈ Finset.range (N-c), coef d (j+1) * g (c+j+1) := by
  have h1 : ∀ b ∈ Finset.range (N+1), cv d (k+1) b * g b = ∑ c ∈ Finset.range b, coef d (b-c) * cv d k c * g b := by
    intro b _
    simp only [cv, bt, one_mul, Finset.sum_mul]
  rw [Finset.sum_congr rfl h1,
    Finset.sum_comm' (t' := Finset.range (N+1)) (s' := fun c => Finset.Ico (c+1) (N+1))
      (by intro b c; simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
  have : N + 1 - (c+1) = N - c := by omega
  rw [this]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show c+1+j-c = j+1 by omega, show c+1+j = c+j+1 by ring]; ring

lemma coef_partial (d : ℝ) (M : ℕ) : ∑ j ∈ Finset.range M, coef d (j+1) = 1 - bb d M := by
  induction M with
  | zero => simp [bb]
  | succ M ih => rw [Finset.sum_range_succ, ih, bb_succ]; ring

include hd1 in
lemma bb_partial (M : ℕ) : ∑ i ∈ Finset.range M, bb d i = M * bb d M / (1-d) := by
  have h : 1 - d ≠ 0 := by linarith
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, ih, bb_succ']; push_cast; field_simp; ring

lemma abel (d : ℝ) (M : ℕ) : M * bb d M + ∑ j ∈ Finset.range M, coef d (j+1) * (j+1) = ∑ i ∈ Finset.range M, bb d i := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih, bb_succ]; push_cast; ring

include hd0 hd1 in
lemma cv_nonneg (k b : ℕ) : 0 ≤ cv d k b := bt_nonneg hd0 hd1 (fun _ => zero_le_one) k b

noncomputable def Qk (d : ℝ) (N k : ℕ) : ℝ := ∑ b ∈ Finset.range (N+1), cv d k b
noncomputable def qk (d : ℝ) (N k : ℕ) : ℝ := ∑ b ∈ Finset.range (N+1), cv d k b * bb d (N-b)

lemma Qk_zero (d : ℝ) (N : ℕ) : Qk d N 0 = 1 := by simp [Qk, cv, bt]

lemma qk_eq (d : ℝ) (N k : ℕ) : qk d N k = Qk d N k - Qk d N (k+1) := by
  have := cv_swap d N k (fun _ => 1)
  simp only [mul_one, coef_partial] at this
  unfold qk Qk
  rw [this, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun c _ => by ring

include hd0 hd1 in
lemma qk_nonneg (N k : ℕ) : 0 ≤ qk d N k :=
  Finset.sum_nonneg fun b _ => mul_nonneg (cv_nonneg hd0 hd1 k b) (bb_pos hd0 hd1 _).le

lemma qk_partial (d : ℝ) (N m : ℕ) : ∑ k ∈ Finset.range m, qk d N k = 1 - Qk d N m := by
  induction m with
  | zero => simp [Qk_zero]
  | succ m ih => rw [Finset.sum_range_succ, ih, qk_eq]; ring

include hd0 hd1 in
lemma Qk_nonneg (N k : ℕ) : 0 ≤ Qk d N k := Finset.sum_nonneg fun b _ => cv_nonneg hd0 hd1 k b

include hd0 hd1 in
lemma Qk_le (N k : ℕ) : Qk d N k ≤ 1 := by
  have := qk_partial d N k
  have h2 : 0 ≤ ∑ k ∈ Finset.range k, qk d N k := Finset.sum_nonneg fun k _ => qk_nonneg hd0 hd1 N k
  linarith

include hd0 hd1 in
lemma Qk_ge (N : ℕ) (hN : 0 < N) (m : ℕ) : 1 - Qk d N m ≤ m * (((N:ℝ)+1)^(-d) / (1-d)) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h1d : 0 < 1 - d := by linarith
  set δ := ((N:ℝ)+1)^(-d) / (1-d) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  let e : ℕ → ℝ := fun k => ∑ b ∈ Finset.range (N+1), cv d k b * (1 - b/N)
  have step : ∀ k, e k - δ ≤ e (k+1) := by
    intro k
    have h1 : ∀ c ∈ Finset.range (N+1), cv d k c * ((1 - c/N) - δ) ≤ cv d k c * ∑ j ∈ Finset.range (N-c), coef d (j+1) * (1 - ((c+j+1:ℕ):ℝ)/N) := by
      intro c hc
      refine mul_le_mul_of_nonneg_left ?_ (cv_nonneg hd0 hd1 k c)
      have hcN : c ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hc)
      have e1 : ∑ j ∈ Finset.range (N-c), coef d (j+1) * (1 - ((c+j+1:ℕ):ℝ)/N)
          = (1 - c/N) * ∑ j ∈ Finset.range (N-c), coef d (j+1) - 1/N * ∑ j ∈ Finset.range (N-c), coef d (j+1) * (j+1) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast; ring
      have e2 := abel d (N-c)
      have e3 : ∑ i ∈ Finset.range (N-c), bb d i ≤ N * bb d N / (1-d) := by
        rw [← bb_partial hd1 N]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _)) fun i _ _ => (bb_pos hd0 hd1 i).le
      have e4 : 1/(N:ℝ) * (N * bb d N / (1-d)) ≤ δ := by
        have : 1/(N:ℝ) * (N * bb d N / (1-d)) = bb d N / (1-d) := by field_simp
        rw [this]; exact div_le_div_of_nonneg_right (bb_le hd0 hd1 N) h1d.le
      have e5 : 1/(N:ℝ) * ∑ i ∈ Finset.range (N-c), bb d i ≤ 1/(N:ℝ) * (N * bb d N / (1-d)) := by gcongr
      have e6 : ((N-c:ℕ):ℝ) = N - c := Nat.cast_sub hcN
      rw [e1, coef_partial]
      rw [← e2, e6] at e5
      have e7 : 1/(N:ℝ) * ((N-c) * bb d (N-c) + ∑ j ∈ Finset.range (N-c), coef d (j+1) * (j+1))
          = (1-c/N) * bb d (N-c) + 1/N * ∑ j ∈ Finset.range (N-c), coef d (j+1) * (j+1) := by field_simp
      rw [e7] at e5
      linarith
    have h2 := Finset.sum_le_sum h1
    rw [← cv_swap d N k (fun b => 1 - (b:ℝ)/N)] at h2
    have h3 : ∑ c ∈ Finset.range (N+1), cv d k c * ((1 - c/N) - δ) = e k - δ * Qk d N k := by
      simp only [e, Qk]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [h3] at h2
    have := mul_le_mul_of_nonneg_left (Qk_le hd0 hd1 N k) hδ0
    simp only [e] at h2 ⊢
    linarith
  have h0 : e 0 = 1 := by simp [e, cv, bt]
  have h1 : 1 - m*δ ≤ e m := by
    induction m with
    | zero => simp [h0]
    | succ m ih => have := step m; push_cast; linarith
  have h2 : e m ≤ Qk d N m := by
    refine Finset.sum_le_sum fun b _ => ?_
    refine mul_le_of_le_one_right (cv_nonneg hd0 hd1 m b) ?_
    have : (0:ℝ) ≤ b/N := by positivity
    linarith
  linarith

include hd0 hd1 in
lemma er_sum (N : ℕ) (hN : 0 < N) (m : ℕ) (hm : 0 < m) {n θ : ℝ} (hn : 0 < n) (hθ : 0 < θ) :
    ∑ k ∈ Finset.range (N+1), qk d N k * er N n θ k ≤
      θ + 3*N/(θ*n^2) + 2*(m * (((N:ℝ)+1)^(-d) / (1-d))) + 2*n/m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hsum : ∀ L, ∑ k ∈ Finset.range L, qk d N k ≤ 1 := fun L => by
    rw [qk_partial]; linarith [Qk_nonneg hd0 hd1 N L]
  have a0 : 0 ≤ θ + 3*N/(θ*n^2) + 2*n/m := by positivity
  have h1 : ∀ k ∈ Finset.range (N+1), qk d N k * er N n θ k ≤ (θ + 3*N/(θ*n^2) + 2*n/m) * qk d N k + 2 * (if k < m then qk d N k else 0) := by
    intro k _
    have hq := qk_nonneg hd0 hd1 N k
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
    unfold er
    split_ifs with h
    · have : 2*n/((k:ℝ)+n) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
      have h3 : 0 ≤ 2*n/m := by positivity
      nlinarith
    · have h4 : (m:ℝ) ≤ k := by exact_mod_cast not_lt.1 h
      have : 2*n/((k:ℝ)+n) ≤ 2*n/m := by gcongr; linarith
      nlinarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 : ∑ k ∈ Finset.range (N+1), (if k < m then qk d N k else 0) ≤ 1 - Qk d N m := by
    rw [← qk_partial, ← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => qk_nonneg hd0 hd1 N i
    intro i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have h3 := Qk_ge hd0 hd1 N hN m
  have h4 := mul_le_mul_of_nonneg_left (hsum (N+1)) a0
  linarith

include hd0 hd1 in
lemma bb_ge' (m : ℕ) : (1-d) * ((m:ℝ)+1)^(-d) ≤ bb d m := by
  cases m with
  | zero => simp [bb]; linarith
  | succ m =>
    refine le_trans ?_ (bb_ge hd0 hd1 m)
    have : (0:ℝ) ≤ 1-d := by linarith
    refine mul_le_mul_of_nonneg_left ?_ this
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)

include hd0 hd1 in
lemma A_bound {η C : ℝ} (hη : 0 < η) (hηd : 2*η < d) (hC : 0 < C) : ∃ K : ℝ, 0 < K ∧ ∀ N b : ℕ, b ≤ N →
    (∑' j, ENNReal.ofReal (coef d (N-b+j+1)) * ENNReal.ofReal (C * kap d (N+j+1)^η)) ≤
      ENNReal.ofReal (K * ((N:ℝ)+2)^(4*η) * bb d (N-b)) := by
  set d' := d - 2*η with hd'
  have h0 : 0 < d' := by linarith
  have h1 : d' < 1 := by linarith
  have h1d : 0 < 1-d := by linarith
  have h1d' : 0 < 1-d' := by linarith
  set c0 := (d*(1-d))⁻¹ with hc0
  have hc0p : 0 < c0 := by positivity
  refine ⟨C * c0^η * (d'*(1-d'))⁻¹ * (1-d)⁻¹, by positivity, fun N b hb => ?_⟩
  set m := N - b with hm
  have hmN : (m:ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  set K1 := C * c0^η * ((N:ℝ)+2)^(2*η) * (d'*(1-d'))⁻¹ with hK1
  have hK1p : 0 ≤ K1 := by positivity
  have term : ∀ j : ℕ, coef d (m+j+1) * (C * kap d (N+j+1)^η) ≤ K1 * coef d' (m+j+1) := by
    intro j
    have t1 := coef_le hd0 hd1 (m+j)
    have t2 := coef_ge h0 h1 (m+j)
    have hcp := coef_pos hd0 hd1 (m+j)
    set l : ℝ := ((m+j:ℕ):ℝ)+1 with hl
    have hlp : 0 < l := by positivity
    have t3 : kap d (N+j+1)^η ≤ c0^η * (((N:ℝ)+2)^(2*η) * l^(2*η)) := by
      unfold kap
      rw [Real.mul_rpow hc0p.le (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.mul_rpow (by positivity) hlp.le, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [hl]; push_cast
      have : (0:ℝ) ≤ N := Nat.cast_nonneg _
      have : (0:ℝ) ≤ m := Nat.cast_nonneg _
      have : (0:ℝ) ≤ j := Nat.cast_nonneg _
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (Nat.cast_nonneg (α:=ℝ) j), mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (Nat.cast_nonneg (α:=ℝ) m)]
    have t4 : l^(-(1+d)) * l^(2*η) = l^(-(1+d')) := by
      rw [← Real.rpow_add hlp]; congr 1; rw [hd']; ring
    calc _ ≤ l^(-(1+d)) * (C * (c0^η * (((N:ℝ)+2)^(2*η) * l^(2*η)))) := by
          have : 0 ≤ kap d (N+j+1)^η := Real.rpow_nonneg (by linarith [kap_one hd0 hd1 (N+j+1)]) _
          gcongr
      _ = K1 * (d'*(1-d') * (l^(-(1+d)) * l^(2*η))) := by
          rw [hK1]; have : d'*(1-d') ≠ 0 := by positivity
          field_simp
      _ ≤ _ := by rw [t4]; gcongr
  have hs := hasSum_tail h0 h1 m
  calc _ ≤ ∑' j, ENNReal.ofReal (K1 * coef d' (m+j+1)) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        rw [← ENNReal.ofReal_mul (coef_pos hd0 hd1 _).le]
        exact ENNReal.ofReal_le_ofReal (term j)
    _ = ENNReal.ofReal (K1 * bb d' m) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg hK1p (coef_pos h0 h1 _).le) (hs.mul_left K1).summable, (hs.mul_left K1).tsum_eq]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have u1 := bb_le h0 h1 m
        have u2 := bb_ge' hd0 hd1 m
        have u3 : ((m:ℝ)+1)^(-d') ≤ ((N:ℝ)+2)^(2*η) * ((m:ℝ)+1)^(-d) := by
          rw [show -d' = 2*η + -d by rw [hd']; ring, Real.rpow_add (by positivity)]
          gcongr; linarith
        calc K1 * bb d' m ≤ K1 * (((N:ℝ)+2)^(2*η) * ((m:ℝ)+1)^(-d)) := by gcongr; exact u1.trans u3
          _ = C * c0^η * (d'*(1-d'))⁻¹ * (1-d)⁻¹ * (((N:ℝ)+2)^(2*η) * ((N:ℝ)+2)^(2*η)) * ((1-d) * ((m:ℝ)+1)^(-d)) := by
              rw [hK1]; field_simp
          _ ≤ _ := by
              rw [← Real.rpow_add (by positivity), show 2*η+2*η = 4*η by ring]; gcongr

include hd0 hd1 in
lemma param (hd2 : 1/2 < d) {η C : ℝ} (hη : 0 < η) (hη2 : 32*η ≤ d - 1/2) (hC : 0 < C) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (n θ : ℝ), 0 < n ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∑ k ∈ Finset.range (N+1), ∑ b ∈ Finset.range (N+1),
        (∑' j, ENNReal.ofReal (coef d (N-b+j+1)) * ENNReal.ofReal (C * kap d (N+j+1)^η)) * ENNReal.ofReal (cv d k b * er N n θ k) ≤ ENNReal.ofReal ε := by
  obtain ⟨K, hK, hA⟩ := A_bound hd0 hd1 hη (by linarith) hC
  set e := d - 1/2 with he
  have he0 : 0 < e := by linarith
  have h1d : 0 < 1-d := by linarith
  set K2 := K * 2 * (1 + 3 + 2*(2/(1-d)) + 2) with hK2
  have hlim : Tendsto (fun N : ℕ => K2 * ((N:ℝ)+1)^(-(e/8))) atTop (𝓝 (K2*0)) :=
    ((tendsto_rpow_neg_atTop (by positivity)).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)).const_mul _
  rw [mul_zero] at hlim
  obtain ⟨N, hN1, hN2⟩ := ((hlim.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 1)).exists
  set X := (N:ℝ)+1 with hX
  have hX1 : 1 ≤ X := by rw [hX]; linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hX0 : 0 < X := by linarith
  have mono : ∀ {a b : ℝ}, a ≤ b → X^a ≤ X^b := fun h => Real.rpow_le_rpow_of_exponent_le hX1 h
  set n := X^(1/2+e/2) with hn
  set θ := X^(-(e/2)) with hθ
  set m := ⌈X^(1/2+3*e/4)⌉₊ with hm
  have hnp : 0 < n := by positivity
  have hθp : 0 < θ := by positivity
  have hmr : 1 ≤ X^(1/2+3*e/4) := Real.one_le_rpow hX1 (by positivity)
  have hm1 : X^(1/2+3*e/4) ≤ m := Nat.le_ceil _
  have hm2 : (m:ℝ) ≤ 2 * X^(1/2+3*e/4) := by
    have := Nat.ceil_lt_add_one (a := X^(1/2+3*e/4)) (by positivity)
    linarith
  have hm0 : 0 < m := by
    have : (0:ℝ) < m := by linarith
    exact_mod_cast this
  have hθ1 : θ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
  refine ⟨N, n, θ, hnp, hθp, hθ1, ?_⟩
  have hercv : ∀ k b, 0 ≤ cv d k b * er N n θ k := fun k b => by
    have := cv_nonneg hd0 hd1 k b
    unfold er; positivity
  have b1 := er_sum hd0 hd1 N hN2 m hm0 hnp hθp
  have b2 : θ + 3*N/(θ*n^2) + 2*(m * (((N:ℝ)+1)^(-d) / (1-d))) + 2*n/m ≤ (1 + 3 + 2*(2/(1-d)) + 2) * X^(-(e/4)) := by
    have c1 : θ ≤ X^(-(e/4)) := mono (by linarith)
    have c2 : 3*N/(θ*n^2) ≤ 3 * X^(-(e/4)) := by
      have : θ*n^2 = X^(1+e/2) := by
        rw [hθ, hn, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0]; congr 1; push_cast; ring
      rw [this, div_le_iff₀ (by positivity), mul_assoc, ← Real.rpow_add hX0]
      have h5 : X^(1:ℝ) ≤ X^(-(e/4)+(1+e/2)) := mono (by linarith)
      rw [Real.rpow_one] at h5
      linarith
    have c3 : 2*(m * (X^(-d) / (1-d))) ≤ 2*(2/(1-d)) * X^(-(e/4)) := by
      have h5 : X^(1/2+3*e/4) * X^(-d) = X^(-(e/4)) := by rw [← Real.rpow_add hX0]; congr 1; rw [he]; ring
      calc _ ≤ 2*((2 * X^(1/2+3*e/4)) * (X^(-d) / (1-d))) := by gcongr
        _ = 2*(2/(1-d)) * (X^(1/2+3*e/4) * X^(-d)) := by ring
        _ = _ := by rw [h5]
    have c4 : 2*n/m ≤ 2 * X^(-(e/4)) := by
      have h5 : n = X^(-(e/4)) * X^(1/2+3*e/4) := by rw [← Real.rpow_add hX0, hn]; congr 1; ring
      rw [div_le_iff₀ (by linarith)]
      calc 2*n = 2 * X^(-(e/4)) * X^(1/2+3*e/4) := by rw [h5]; ring
        _ ≤ _ := by gcongr
    calc _ ≤ X^(-(e/4)) + 3 * X^(-(e/4)) + 2*(2/(1-d)) * X^(-(e/4)) + 2 * X^(-(e/4)) := by gcongr
      _ = _ := by ring
  have b3 : ((N:ℝ)+2)^(4*η) ≤ 2 * X^(e/8) := by
    calc ((N:ℝ)+2)^(4*η) ≤ (2*X)^(4*η) := by gcongr; rw [hX]; linarith [Nat.cast_nonneg (α:=ℝ) N]
      _ = 2^(4*η) * X^(4*η) := Real.mul_rpow (by norm_num) hX0.le
      _ ≤ 2^(1:ℝ) * X^(e/8) := by
          gcongr
          · norm_num
          · linarith
          · linarith
      _ = _ := by rw [Real.rpow_one]
  calc _ ≤ ∑ k ∈ Finset.range (N+1), ∑ b ∈ Finset.range (N+1),
        ENNReal.ofReal (K * ((N:ℝ)+2)^(4*η) * bb d (N-b)) * ENNReal.ofReal (cv d k b * er N n θ k) := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun b hb => ?_
        gcongr
        exact hA N b (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb))
    _ = ENNReal.ofReal (K * ((N:ℝ)+2)^(4*η) * ∑ k ∈ Finset.range (N+1), qk d N k * er N n θ k) := by
        have hbp := fun b => (bb_pos hd0 hd1 (N-b)).le
        have nn : ∀ k b, 0 ≤ (K * ((N:ℝ)+2)^(4*η) * bb d (N-b)) * (cv d k b * er N n θ k) := fun k b =>
          mul_nonneg (mul_nonneg (by positivity) (hbp b)) (hercv k b)
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [show K * ((N:ℝ)+2)^(4*η) * (qk d N k * er N n θ k) = ∑ b ∈ Finset.range (N+1), (K * ((N:ℝ)+2)^(4*η) * bb d (N-b)) * (cv d k b * er N n θ k) by
            unfold qk; rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring,
            ENNReal.ofReal_sum_of_nonneg fun b _ => nn k b]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (hbp b))]
        · intro k _
          have := qk_nonneg hd0 hd1 N k
          unfold er; positivity
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ hN1.le)
        calc _ ≤ K * (2 * X^(e/8)) * ((1 + 3 + 2*(2/(1-d)) + 2) * X^(-(e/4))) := by
              refine mul_le_mul (by gcongr) (b1.trans b2) ?_ (by positivity)
              refine Finset.sum_nonneg fun k _ => ?_
              have := qk_nonneg hd0 hd1 N k
              unfold er; positivity
          _ = K2 * (X^(e/8) * X^(-(e/4))) := by rw [hK2]; ring
          _ = _ := by rw [← Real.rpow_add hX0]; congr 2; ring
end
end Fig

namespace Fig
open scoped ENNReal

noncomputable def ff (s : ℝ) : ℝ := (gaussianReal 0 1).real {t : ℝ | 1 < s * t^2}
noncomputable def hh (s : ℝ) : ℝ := if 0 < s then gaussianPDFReal 0 1 (√s)⁻¹ * (√s)⁻¹ else 0

lemma ff_nonneg (s : ℝ) : 0 ≤ ff s := measureReal_nonneg
lemma ff_le_one (s : ℝ) : ff s ≤ 1 := measureReal_le_one
lemma hh_nonneg (s : ℝ) : 0 ≤ hh s := by
  unfold hh; split_ifs
  · exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (by positivity)
  · exact le_rfl

lemma ff_meas : Measurable ff := by
  unfold ff Measure.real
  refine Measurable.ennreal_toReal ?_
  have : MeasurableSet {p : ℝ × ℝ | 1 < p.1 * p.2^2} := measurableSet_lt measurable_const (by fun_prop)
  exact measurable_measure_prodMk_left this

lemma hh_meas : Measurable hh := by
  unfold hh
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((measurable_gaussianPDFReal 0 1).comp (by fun_prop)).mul (by fun_prop)

lemma ff_mono {s t : ℝ} (h : s ≤ t) : ff s ≤ ff t := by
  unfold ff
  refine measureReal_mono (fun u hu => ?_)
  have hu' : 1 < s * u^2 := hu
  show 1 < t * u^2
  have := mul_le_mul_of_nonneg_right h (sq_nonneg u)
  linarith

lemma ff_eq {s : ℝ} (hs : 0 < s) : ff s = 1 - ∫ t in (-(√s)⁻¹)..(√s)⁻¹, gaussianPDFReal 0 1 t := by
  have hr : 0 < (√s)⁻¹ := by positivity
  have e : {t : ℝ | 1 < s * t^2} = (Set.Icc (-(√s)⁻¹) (√s)⁻¹)ᶜ := by
    ext t
    rw [Set.mem_compl_iff, Set.mem_Icc, ← abs_le]
    have h1 : |t| ≤ (√s)⁻¹ ↔ s * t^2 ≤ 1 := by
      rw [← sq_le_sq₀ (abs_nonneg _) hr.le, sq_abs, inv_pow, Real.sq_sqrt hs.le, ← one_div, le_div_iff₀ hs, mul_comm]
    rw [h1, not_le]; rfl
  unfold ff
  rw [e, probReal_compl_eq_one_sub measurableSet_Icc, intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  congr 1
  unfold Measure.real
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal]
  exact integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _

lemma pdf_cont : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop

lemma pdf_even (t : ℝ) : gaussianPDFReal 0 1 (-t) = gaussianPDFReal 0 1 t := by simp [gaussianPDFReal]

lemma ff_deriv (s : ℝ) (hs : 0 < s) : HasDerivAt ff (hh s / s) s := by
  have hF : ∀ r : ℝ, HasDerivAt (fun r : ℝ => ∫ t in (0:ℝ)..r, gaussianPDFReal 0 1 t) (gaussianPDFReal 0 1 r) r := fun r =>
    intervalIntegral.integral_hasDerivAt_right (pdf_cont.intervalIntegrable _ _) (pdf_cont.stronglyMeasurableAtFilter _ _) pdf_cont.continuousAt
  have hsq : 0 < √s := Real.sqrt_pos.2 hs
  have hr : HasDerivAt (fun s : ℝ => (√s)⁻¹) (-(1/(2*√s))/(√s)^2) s := (Real.hasDerivAt_sqrt hs.ne').fun_inv hsq.ne'
  have h1 := (hF (√s)⁻¹).comp s hr
  have h2 := (hF (-(√s)⁻¹)).comp s hr.fun_neg
  have h3 := (h1.sub h2).const_sub 1
  have h4 : (fun s : ℝ => 1 - (((fun r : ℝ => ∫ t in (0:ℝ)..r, gaussianPDFReal 0 1 t) ∘ fun s : ℝ => (√s)⁻¹) - ((fun r : ℝ => ∫ t in (0:ℝ)..r, gaussianPDFReal 0 1 t) ∘ fun s : ℝ => -(√s)⁻¹)) s) =ᶠ[𝓝 s] ff := by
    filter_upwards [lt_mem_nhds hs] with u hu
    rw [ff_eq hu]
    simp only [Pi.sub_apply, Function.comp]
    rw [intervalIntegral.integral_interval_sub_left (pdf_cont.intervalIntegrable _ _) (pdf_cont.intervalIntegrable _ _)]
  refine (h3.congr_of_eventuallyEq h4.symm).congr_deriv ?_
  unfold hh
  rw [if_pos hs, pdf_even, Real.sq_sqrt hs.le]
  field_simp
  ring

lemma hh_bound {s : ℝ} (hs : 0 < s) : hh s ≤ 48 ∧ (s ≤ 1 → hh s ≤ 48 * s^2) := by
  have hsq : 0 < √s := Real.sqrt_pos.2 hs
  set r := (√s)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hrs : r^2 = s⁻¹ := by rw [hr, inv_pow, Real.sq_sqrt hs.le]
  have hp : gaussianPDFReal 0 1 r ≤ Real.exp (-(r^2)/2) := by
    unfold gaussianPDFReal
    have : (√(2*Real.pi*(1:NNReal)))⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
      have := Real.pi_gt_three
      push_cast; linarith
    calc _ ≤ 1 * Real.exp (-(r-0)^2/(2*(1:NNReal))) := by gcongr
      _ = _ := by simp
  have hh1 : hh s ≤ Real.exp (-(r^2)/2) * r := by
    unfold hh; rw [if_pos hs]; gcongr
  have he : Real.exp (-(r^2)/2) ≤ 48/r^6 := by
    have := Real.pow_div_factorial_le_exp (r^2/2) (by positivity) 3
    have e : Real.exp (-(r^2)/2) = (Real.exp (r^2/2))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    rw [e, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    refine le_trans (le_of_eq ?_) this
    norm_num [Nat.factorial]; field_simp; norm_num
  have he1 : Real.exp (-(r^2)/2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg r])
  have small : s ≤ 1 → hh s ≤ 48 * s^2 := by
    intro h1
    have hr1 : 1 ≤ r := (one_le_inv₀ hsq).2 (Real.sqrt_le_one.2 h1)
    calc _ ≤ _ := hh1
      _ ≤ 48/r^6 * r := by gcongr
      _ = 48/r^5 := by field_simp
      _ ≤ 48/r^4 := by gcongr <;> linarith
      _ = 48*s^2 := by rw [show r^4 = (r^2)^2 by ring, hrs]; field_simp
  refine ⟨?_, small⟩
  rcases le_or_gt s 1 with h1 | h1
  · refine (small h1).trans ?_; nlinarith
  · have : r ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 h1.le)
    calc _ ≤ _ := hh1
      _ ≤ 1 * 1 := by gcongr
      _ ≤ 48 := by norm_num

lemma ff_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ s, 0 < s → ff s ≤ M * s^2 := by
  have hi : Integrable (fun t : ℝ => t^4) (gaussianReal 0 1) := by
    have := (memLp_id_gaussianReal' (μ := 0) (v := 1) 4 (by simp)).integrable_norm_pow (by norm_num)
    refine this.congr (ae_of_all _ fun t => ?_)
    simp only [id, Real.norm_eq_abs]
    exact (show Even 4 by decide).pow_abs t
  refine ⟨∫ t, t^4 ∂(gaussianReal 0 1), integral_nonneg fun t => by positivity, fun s hs => ?_⟩
  have h := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 1) (f := fun t : ℝ => s^2 * t^4) (ae_of_all _ fun t => by positivity) (hi.const_mul _) 1
  rw [integral_const_mul, one_mul] at h
  rw [mul_comm]
  refine le_trans ?_ h
  unfold ff
  refine measureReal_mono (fun u hu => ?_)
  have hu' : 1 < s * u^2 := hu
  show 1 ≤ s^2 * u^4
  nlinarith

lemma fh_bounds {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) : ∃ Cf : ℝ, (∀ s, ff s ≤ Cf) ∧ (∀ s, hh s ≤ Cf) ∧
    ∀ s, 0 < s → hh s + ff s ≤ Cf * (s * om η s) := by
  obtain ⟨M, hM, hf⟩ := ff_bound
  refine ⟨49 + M, fun s => (ff_le_one s).trans (by linarith), fun s => ?_, fun s hs => ?_⟩
  · by_cases hs : 0 < s
    · exact (hh_bound hs).1.trans (by linarith)
    · unfold hh; rw [if_neg hs]; linarith
  · have h1 := hh_bound hs
    rcases le_or_gt s 1 with hs1 | hs1
    · have : s^2 ≤ s * om η s := by
        rw [sq]; refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) hs.le
        · calc s = s^(1:ℝ) := (Real.rpow_one s).symm
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hs hs1 hη1
        · exact hs1.trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs hs1 (by linarith))
      calc _ ≤ 48*s^2 + M*s^2 := add_le_add (h1.2 hs1) (hf s hs)
        _ ≤ (49+M)*s^2 := by nlinarith [sq_nonneg s]
        _ ≤ _ := by gcongr
    · have : 1 ≤ s * om η s := by
        unfold om
        rw [mul_min_of_nonneg _ _ hs.le]
        refine le_min ?_ ?_
        · have := Real.one_le_rpow hs1.le hη.le
          nlinarith
        · calc (1:ℝ) ≤ s^(1-η) := Real.one_le_rpow hs1.le (by linarith)
            _ = _ := by rw [Real.rpow_sub hs, Real.rpow_one, Real.rpow_neg hs.le]; rfl
      calc _ ≤ 48 + 1 := add_le_add h1.1 (ff_le_one s)
        _ ≤ (49+M)*1 := by linarith
        _ ≤ _ := by gcongr

lemma ff_one_pos : 0 < ff 1 := by
  unfold ff
  refine ENNReal.toReal_pos (ne_of_gt ?_) (measure_ne_top _ _)
  have hsub : Set.Ioo (1:ℝ) 2 ⊆ {t : ℝ | 1 < 1 * t^2} := fun t ht => by
    show 1 < 1 * t^2
    nlinarith [ht.1]
  have hac : (volume : Measure ℝ) ≪ gaussianReal 0 1 := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have := hac h0
  simp at this
end Fig

namespace Fig
open scoped ENNReal

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℝ} {z S : ℕ → Ω → ℝ}
  (hd0 : 0 < d) (hd1 : d < 1) (H : Sys P d z S)

include hd0 hd1 H in
lemma Wbeta (M : ℕ) (hM : 1 ≤ M) : ∫⁻ ω, ENNReal.ofReal (qq (blk z M ω) * beta d (blk z M ω)) ∂P ≤ ENNReal.ofReal (7*((M:ℝ)+1)^2) := by
  have hcv := fun k b => cv_nonneg hd0 hd1 k b
  have hM0 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hbn := fun (v : Fin M → ℝ) k b => bt_nonneg hd0 hd1 (Wb_nonneg v) k b
  have mt : ∀ k b, Measurable fun v : Fin M → ℝ => ENNReal.ofReal (qq v * bt d (Wb v) k b) := fun k b => by
    have := bt_meas (N := M) d k b
    have hq := (qq_cont (N := M)).measurable; fun_prop
  have term : ∀ k ∈ Finset.range (M+1), ∀ b ∈ Finset.range (M+1),
      ∫⁻ ω, ENNReal.ofReal (qq (blk z M ω) * bt d (Wb (blk z M ω)) k b) ∂P ≤ ENNReal.ofReal (7*((M:ℝ)+1) * cv d k b) := by
    intro k hk b hb
    have hkM : (k:ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hbM : b ≤ M := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
    obtain ⟨i0, i1, e⟩ := bt_second hd0 hd1 M k b
    have hE : ∫ v : Fin M → ℝ, bt d (Wb v) k b ∂(gN M) = cv d k b := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun v => hbn v k b) (bt_meas d k b).aestronglyMeasurable, ← blk_law H M,
        lintegral_map (bt_meas d k b).ennreal_ofReal (blk_meas H M)]
      have : ∀ ω, bt d (Wb (blk z M ω)) k b = bt d (fun i => z i ω^2) k b := fun ω =>
        bt_congr d k b fun i h3 h4 => Wb_blk M i h3 (h4.trans hbM) ω
      simp_rw [this]
      rw [Ebt hd0 hd1 H, ENNReal.toReal_ofReal (hcv k b)]
    have i2 : Integrable (fun v : Fin M → ℝ => ((M:ℝ)+2*k+1/2) * bt d (Wb v) k b + (1/2) * (bt d (Wb v) k b * (qq v - M - 2*k)^2)) (gN M) :=
      (i0.const_mul _).add (i1.const_mul _)
    rw [← lintegral_map (f := fun v : Fin M → ℝ => ENNReal.ofReal (qq v * bt d (Wb v) k b)) (mt k b) (blk_meas H M), blk_law H M]
    calc _ ≤ ∫⁻ v : Fin M → ℝ, ENNReal.ofReal (((M:ℝ)+2*k+1/2) * bt d (Wb v) k b + (1/2) * (bt d (Wb v) k b * (qq v - M - 2*k)^2)) ∂(gN M) := by
          refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
          have h1 : qq v ≤ ((M:ℝ)+2*k+1/2) + 1/2*(qq v - M - 2*k)^2 := by nlinarith [sq_nonneg (qq v - M - 2*k - 1)]
          calc _ ≤ (((M:ℝ)+2*k+1/2) + 1/2*(qq v - M - 2*k)^2) * bt d (Wb v) k b := mul_le_mul_of_nonneg_right h1 (hbn v k b)
            _ = _ := by ring
      _ = ENNReal.ofReal (((M:ℝ)+2*k+1/2) * cv d k b + 1/2 * (2*(M+2*k) * cv d k b)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun v => by have := hbn v k b; positivity),
            integral_add (i0.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul, e, hE]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_right (by linarith : (M:ℝ)+2*k+1/2 + (M+2*k) ≤ 7*((M:ℝ)+1)) (hcv k b)
          linarith
  have e : ∀ ω, ENNReal.ofReal (qq (blk z M ω) * beta d (blk z M ω)) =
      ∑ k ∈ Finset.range (M+1), ∑ b ∈ Finset.range (M+1), ENNReal.ofReal (qq (blk z M ω) * bt d (Wb (blk z M ω)) k b) := by
    intro ω
    have hq := qq_nonneg (blk z M ω)
    have nn := fun k b => mul_nonneg hq (hbn (blk z M ω) k b)
    unfold beta SB wk
    simp only [mul_one, Finset.mul_sum]
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun b _ => nn k b]
    exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_sum_of_nonneg fun b _ => nn k b
  simp_rw [e]
  have mt' : ∀ k b, Measurable fun ω => ENNReal.ofReal (qq (blk z M ω) * bt d (Wb (blk z M ω)) k b) := fun k b =>
    (mt k b).comp (blk_meas H M)
  rw [lintegral_finset_sum _ fun k _ => Finset.measurable_sum _ fun b _ => mt' k b]
  calc _ ≤ ∑ k ∈ Finset.range (M+1), ∑ b ∈ Finset.range (M+1), ENNReal.ofReal (7*((M:ℝ)+1) * cv d k b) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [lintegral_finset_sum _ fun b _ => mt' k b]
        exact Finset.sum_le_sum fun b hb => term k hk b hb
    _ = ENNReal.ofReal (∑ k ∈ Finset.range (M+1), 7*((M:ℝ)+1) * Qk d M k) := by
        have nn := fun k b => mul_nonneg (by positivity : 0 ≤ 7*((M:ℝ)+1)) (hcv k b)
        unfold Qk
        simp only [Finset.mul_sum]
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => Finset.sum_nonneg fun b _ => nn k b]
        exact Finset.sum_congr rfl fun k _ => (ENNReal.ofReal_sum_of_nonneg fun b _ => nn k b).symm
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ ∑ k ∈ Finset.range (M+1), 7*((M:ℝ)+1) * 1 := by
              refine Finset.sum_le_sum fun k _ => ?_
              have := Qk_le hd0 hd1 M k
              gcongr
          _ = _ := by simp; ring

include hd0 hd1 H in
lemma Wbeta_rpow {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (i : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (z (i+1) ω^2 * beta d (blk z (i+1) ω)^η) ∂P ≤ ENNReal.ofReal (8 * kap d (i+1)^η) := by
  set κ := kap d (i+1) with hκ
  have hκ1 : 1 ≤ κ := kap_one hd0 hd1 _
  have hκ2 : (((i+1:ℕ):ℝ)+1)^2 ≤ κ := by
    rw [hκ]; unfold kap
    have hc : 0 < d*(1-d) := mul_pos hd0 (by linarith)
    have := (one_le_inv₀ hc).2 (by nlinarith)
    exact le_mul_of_one_le_left (by positivity) this
  have hzm := H.zm (i+1)
  have mb : Measurable fun ω => ENNReal.ofReal (qq (blk z (i+1) ω) * beta d (blk z (i+1) ω)) := by
    have : Measurable fun v : Fin (i+1) → ℝ => ENNReal.ofReal (qq v * beta d v) := by unfold beta; have hSB := SB_meas d (fun _ => 1) (N := i+1); have hq := (qq_cont (N := i+1)).measurable; fun_prop
    exact this.comp (blk_meas H _)
  have e1 : ∫⁻ ω, ENNReal.ofReal (z (i+1) ω^2) ∂P = 1 := by
    rw [← lint_sq, ← H.zlaw (i+1), lintegral_map (by fun_prop) hzm]
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (κ^η) * ENNReal.ofReal (z (i+1) ω^2) + ENNReal.ofReal (κ^η/κ) * ENNReal.ofReal (qq (blk z (i+1) ω) * beta d (blk z (i+1) ω))) ∂P := by
        refine lintegral_mono fun ω => ?_
        have hb := beta_one hd0 hd1 (blk z (i+1) ω)
        set β := beta d (blk z (i+1) ω)
        have hq : z (i+1) ω^2 ≤ qq (blk z (i+1) ω) :=
          Finset.single_le_sum (f := fun j => blk z (i+1) ω j^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ (⟨i, by omega⟩ : Fin (i+1)))
        have hq0 := qq_nonneg (blk z (i+1) ω)
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : β^η ≤ κ^η * (1 + β/κ) := by
          have h2 : (β/κ)^η ≤ 1 + β/κ := by
            have h3 : 0 < β/κ := by positivity
            rcases le_total (β/κ) 1 with h4 | h4
            · linarith [Real.rpow_le_one h3.le h4 hη.le]
            · calc _ ≤ (β/κ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le h4 hη1
                _ ≤ _ := by rw [Real.rpow_one]; linarith
          calc β^η = κ^η * (β/κ)^η := by rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp
            _ ≤ _ := by gcongr
        calc _ ≤ z (i+1) ω^2 * (κ^η * (1 + β/κ)) := by gcongr
          _ = κ^η * z (i+1) ω^2 + κ^η/κ * (z (i+1) ω^2 * β) := by ring
          _ ≤ _ := by gcongr
    _ ≤ ENNReal.ofReal (κ^η) * 1 + ENNReal.ofReal (κ^η/κ) * ENNReal.ofReal (7*(((i+1:ℕ):ℝ)+1)^2) := by
        rw [lintegral_add_right _ (mb.const_mul _), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ mb, e1]
        gcongr
        exact Wbeta hd0 hd1 H (i+1) (by omega)
    _ ≤ _ := by
        rw [mul_one, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ ≤ κ^η + κ^η/κ * (7*κ) := by gcongr
          _ = _ := by field_simp; ring

include hd0 hd1 H in
/-- flux bound: `P (S₀ ≤ x)` is at most the mass crossing the level `x` -/
lemma flux {η C : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hT : Tail P (S 0) η C) {x r : ℝ} (hx : 0 < x) (hr : 0 < r) :
    P {ω | S 0 ω ≤ x} ≤ ENNReal.ofReal x * P {ω | x/r < S 0 ω}
      + ENNReal.ofReal (8 * r^(-η)) * ∑' j, ENNReal.ofReal (coef d (j+1)) * ENNReal.ofReal (C * kap d (j+1)^η) := by
  have mS := H.Sm
  have mY : ∀ i, Measurable fun ω => ENNReal.ofReal (yy z S ω i) := fun i => by
    have := H.zm i; unfold yy; fun_prop
  have mset : ∀ i (t : ℝ), MeasurableSet {ω | S i ω ≤ t} := fun i t => measurableSet_le (mS i) measurable_const
  let A : ℕ → ℝ≥0∞ := fun j => ∫⁻ ω, {ω | S 0 ω ≤ x}.indicator (fun ω => ENNReal.ofReal (yy z S ω (j+1))) ω ∂P
  let B : ℕ → ℝ≥0∞ := fun j => ∫⁻ ω, {ω | S (j+1) ω ≤ x ∧ x < S 0 ω}.indicator (fun ω => ENNReal.ofReal (yy z S ω (j+1))) ω ∂P
  let G : ℝ≥0∞ := ∫⁻ ω, {ω | S 0 ω ≤ x}.indicator (fun ω => ENNReal.ofReal (S 0 ω)) ω ∂P
  have hG : G ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (b := ∫⁻ _, ENNReal.ofReal x ∂P) (lintegral_mono fun ω => ?_) (by simp))
    by_cases h : S 0 ω ≤ x
    · rw [Set.indicator_of_mem (by exact h)]; exact ENNReal.ofReal_le_ofReal h
    · rw [Set.indicator_of_notMem (by exact h)]; exact zero_le
  have s1 : G = P {ω | S 0 ω ≤ x} + ∑' j, ENNReal.ofReal (coef d (j+1)) * A j := by
    have e : ∀ᵐ ω ∂P, {ω | S 0 ω ≤ x}.indicator (fun ω => ENNReal.ofReal (S 0 ω)) ω = {ω | S 0 ω ≤ x}.indicator (fun _ => (1:ℝ≥0∞)) ω +
        ∑' j, ENNReal.ofReal (coef d (j+1)) * {ω | S 0 ω ≤ x}.indicator (fun ω => ENNReal.ofReal (yy z S ω (j+1))) ω := by
      filter_upwards [good hd0 hd1 H, H.recu] with ω ⟨h0, h1, _⟩ h2
      by_cases h : S 0 ω ≤ x
      · simp only [Set.indicator_of_mem (show ω ∈ {ω | S 0 ω ≤ x} from h)]
        have h3 := h2 0
        simp only [zero_add] at h3
        have h4 : HasSum (fun j => coef d (j+1) * yy z S ω (j+1)) (S 0 ω - 1) := h3
        have h5 : S 0 ω = 1 + (S 0 ω - 1) := by ring
        conv_lhs => rw [h5]
        rw [ENNReal.ofReal_add zero_le_one (by linarith [h1 0]), ENNReal.ofReal_one, ← h4.tsum_eq,
          ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (coef_pos hd0 hd1 j).le (h0 _)) h4.summable]
        congr 1
        exact tsum_congr fun j => ENNReal.ofReal_mul (coef_pos hd0 hd1 j).le
      · simp only [Set.indicator_of_notMem (show ω ∉ {ω | S 0 ω ≤ x} from h), mul_zero, tsum_zero, add_zero]
    simp only [G]
    rw [lintegral_congr_ae e, lintegral_add_left (measurable_const.indicator (mset 0 x)), lintegral_indicator_const (mset 0 x), one_mul,
      lintegral_tsum fun j => (((mY (j+1)).indicator (mset 0 x)).const_mul _).aemeasurable]
    congr 1
    exact tsum_congr fun j => lintegral_const_mul _ ((mY (j+1)).indicator (mset 0 x))
  have pairE : ∀ j (t : Set ℝ), MeasurableSet t → ∫⁻ ω, {ω | S (j+1) ω ∈ t}.indicator (fun ω => ENNReal.ofReal (yy z S ω (j+1))) ω ∂P
      = ∫⁻ ω, {ω | S 0 ω ∈ t}.indicator (fun ω => ENNReal.ofReal (S 0 ω)) ω ∂P := by
    intro j t ht
    have hF : Measurable (Function.uncurry fun (u s : ℝ) => ENNReal.ofReal (u^2) * t.indicator (fun s => ENNReal.ofReal s) s) := by
      unfold Function.uncurry
      exact (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1^2)).mul ((ENNReal.measurable_ofReal.indicator ht).comp measurable_snd)
    have h := lint_pair H j hF
    refine Eq.trans (lintegral_congr fun ω => ?_) (h.trans (lintegral_congr fun ω => ?_))
    · by_cases h : S (j+1) ω ∈ t
      · rw [Set.indicator_of_mem (by exact h), Set.indicator_of_mem h]
        exact ENNReal.ofReal_mul (sq_nonneg _)
      · rw [Set.indicator_of_notMem (by exact h), Set.indicator_of_notMem h, mul_zero]
    · rw [lintegral_mul_const _ (by fun_prop), lint_sq, one_mul]; rfl
  have s2 : ∀ j, G ≤ A j + B j := by
    intro j
    have h := pairE j (Set.Iic x) measurableSet_Iic
    have : G = ∫⁻ ω, {ω | S (j+1) ω ∈ Set.Iic x}.indicator (fun ω => ENNReal.ofReal (yy z S ω (j+1))) ω ∂P := h.symm
    rw [this]
    simp only [A, B]
    rw [← lintegral_add_left ((mY (j+1)).indicator (mset 0 x))]
    refine lintegral_mono fun ω => ?_
    by_cases h1 : S (j+1) ω ≤ x
    · rw [Set.indicator_of_mem (by exact h1)]
      by_cases h2 : S 0 ω ≤ x
      · rw [Set.indicator_of_mem (by exact h2)]; exact le_self_add
      · rw [Set.indicator_of_mem (show ω ∈ {ω | S (j+1) ω ≤ x ∧ x < S 0 ω} from ⟨h1, not_le.1 h2⟩)]; exact le_add_self
    · rw [Set.indicator_of_notMem (by exact h1)]; exact zero_le
  have s3 : P {ω | S 0 ω ≤ x} ≤ ∑' j, ENNReal.ofReal (coef d (j+1)) * B j := by
    have h1 : G ≤ ∑' j, ENNReal.ofReal (coef d (j+1)) * A j + ∑' j, ENNReal.ofReal (coef d (j+1)) * B j := by
      rw [← ENNReal.tsum_add]
      calc G = ∑' j, ENNReal.ofReal (coef d (j+1)) * G := by rw [ENNReal.tsum_mul_right, lint_coef hd0 hd1, one_mul]
        _ ≤ _ := ENNReal.tsum_le_tsum fun j => by rw [← mul_add]; gcongr; exact s2 j
    have h2 : ∑' j, ENNReal.ofReal (coef d (j+1)) * A j ≠ ⊤ := by
      refine ne_top_of_le_ne_top hG ?_
      rw [s1]; exact le_add_self
    rw [s1, add_comm] at h1
    exact (ENNReal.add_le_add_iff_left h2).1 h1
  have s4 : ∀ j, B j ≤ ENNReal.ofReal x * P {ω | x/r < S 0 ω} + ENNReal.ofReal (8 * r^(-η)) * ENNReal.ofReal (C * kap d (j+1)^η) := by
    intro j
    let F : (Fin (j+1) → ℝ) → ℝ → ℝ≥0∞ := fun v s =>
      ENNReal.ofReal (x^(-η)) * ENNReal.ofReal ((v ⟨j, by omega⟩)^2 * beta d v^η) * ENNReal.ofReal (min s (x/r)^(1+η))
    have hb : Measurable (beta d (M := j+1)) := by unfold beta; have hSB := SB_meas d (fun _ => 1) (N := j+1); fun_prop
    have hF : Measurable (Function.uncurry F) := by unfold Function.uncurry; simp only [F]; fun_prop
    have hset : MeasurableSet (Set.Ioc (x/r) x) := measurableSet_Ioc
    have mI : Measurable fun ω => {ω | S (j+1) ω ∈ Set.Ioc (x/r) x}.indicator (fun ω => ENNReal.ofReal (yy z S ω (j+1))) ω :=
      (mY (j+1)).indicator ((mS (j+1)) hset)
    calc B j ≤ ∫⁻ ω, ({ω | S (j+1) ω ∈ Set.Ioc (x/r) x}.indicator (fun ω => ENNReal.ofReal (yy z S ω (j+1))) ω + F (blk z (j+1) ω) (S (j+1) ω)) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [good hd0 hd1 H] with ω ⟨h0, h1, h2⟩
          obtain ⟨-, -, h3, -⟩ := h2 (j+1)
          by_cases h : S (j+1) ω ≤ x ∧ x < S 0 ω
          · rw [Set.indicator_of_mem (by exact h)]
            by_cases h4 : x/r < S (j+1) ω
            · rw [Set.indicator_of_mem (show ω ∈ {ω | S (j+1) ω ∈ Set.Ioc (x/r) x} from ⟨h4, h.1⟩)]; exact le_self_add
            · refine le_trans ?_ le_add_self
              have hs : 0 < S (j+1) ω := by linarith [h1 (j+1)]
              have hb1 := beta_one hd0 hd1 (blk z (j+1) ω)
              have e2 : (blk z (j+1) ω ⟨j, by omega⟩) = z (j+1) ω := rfl
              simp only [F]
              rw [e2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), min_eq_left (not_lt.1 h4)]
              refine ENNReal.ofReal_le_ofReal ?_
              set β := beta d (blk z (j+1) ω)
              set s := S (j+1) ω
              have h5 : 1 ≤ (β * s / x)^η := Real.one_le_rpow ((one_le_div hx).2 (by linarith [h.2])) hη.le
              have h6 : (β * s / x)^η = x^(-η) * β^η * s^η := by
                rw [Real.div_rpow (by positivity) hx.le, Real.mul_rpow (by positivity) hs.le, Real.rpow_neg hx.le]; field_simp
              have h7 : s^(1+η) = s * s^η := by rw [Real.rpow_add hs, Real.rpow_one]
              rw [h7]
              calc yy z S ω (j+1) = (z (j+1) ω^2 * s) * 1 := by rw [mul_one]; rfl
                _ ≤ (z (j+1) ω^2 * s) * (β * s / x)^η := by gcongr
                _ = _ := by rw [h6]; ring
          · rw [Set.indicator_of_notMem (by exact h)]; exact zero_le
      _ = ∫⁻ ω, {ω | S 0 ω ∈ Set.Ioc (x/r) x}.indicator (fun ω => ENNReal.ofReal (S 0 ω)) ω ∂P + ∫⁻ ω, ∫⁻ ω', F (blk z (j+1) ω) (S 0 ω') ∂P ∂P := by
          rw [lintegral_add_left mI, pairE j _ hset, lint_block H (j+1) hF]
      _ ≤ _ := by
          refine add_le_add ?_ ?_
          · rw [← lintegral_indicator_const (measurableSet_lt measurable_const (mS 0))]
            refine lintegral_mono fun ω => ?_
            by_cases h : S 0 ω ∈ Set.Ioc (x/r) x
            · rw [Set.indicator_of_mem (by exact h), Set.indicator_of_mem (by exact h.1)]; exact ENNReal.ofReal_le_ofReal h.2
            · rw [Set.indicator_of_notMem (by exact h)]; exact zero_le
          · have hzm := H.zm (j+1)
            have mW : Measurable fun ω => ENNReal.ofReal (z (j+1) ω^2 * beta d (blk z (j+1) ω)^η) := by
              have := hb.comp (blk_meas H (j+1))
              exact ((hzm.pow_const 2).mul (this.pow_const η)).ennreal_ofReal
            calc _ ≤ ∫⁻ ω, ENNReal.ofReal (x^(-η)) * ENNReal.ofReal (z (j+1) ω^2 * beta d (blk z (j+1) ω)^η) * ENNReal.ofReal (C * (x/r)^η) ∂P := by
                  refine lintegral_mono fun ω => ?_
                  have := mS 0
                  simp only [F]
                  rw [lintegral_const_mul _ (by fun_prop)]
                  exact mul_le_mul_right (hT.trunc _ (by positivity)) _
              _ ≤ ENNReal.ofReal (x^(-η)) * ENNReal.ofReal (8 * kap d (j+1)^η) * ENNReal.ofReal (C * (x/r)^η) := by
                  rw [lintegral_mul_const _ (mW.const_mul _), lintegral_const_mul _ mW]
                  gcongr
                  exact Wbeta_rpow hd0 hd1 H hη hη1 j
              _ = _ := by
                  have hk : 0 ≤ kap d (j+1)^η := Real.rpow_nonneg (by linarith [kap_one hd0 hd1 (j+1)]) _
                  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  rw [Real.div_rpow hx.le hr.le, Real.rpow_neg hx.le, Real.rpow_neg hr.le]; field_simp
  refine s3.trans ?_
  calc _ ≤ ∑' j, (ENNReal.ofReal (coef d (j+1)) * (ENNReal.ofReal x * P {ω | x/r < S 0 ω}) + ENNReal.ofReal (8 * r^(-η)) * (ENNReal.ofReal (coef d (j+1)) * ENNReal.ofReal (C * kap d (j+1)^η))) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        refine (mul_le_mul_right (s4 j) _).trans (le_of_eq ?_)
        ring
    _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, lint_coef hd0 hd1, one_mul]

include hd0 hd1 H in
lemma lower {η C : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hηd : 2*η < d) (hT : Tail P (S 0) η C) :
    ∃ c x0 : ℝ, 0 < c ∧ 0 < x0 ∧ ∀ x, x0 ≤ x → c ≤ x * P.real {ω | x < S 0 ω} := by
  obtain ⟨K, hK, hA⟩ := A_bound hd0 hd1 hη hηd hT.pos
  have hA0 := hA 0 0 le_rfl
  simp only [Nat.sub_self, zero_add, Nat.cast_zero] at hA0
  set K' := K * (2:ℝ)^(4*η) * bb d 0 with hK'
  have hK'0 : 0 < K' := by have := bb_pos hd0 hd1 0; positivity
  have hlim : Tendsto (fun r : ℝ => 8 * r^(-η) * K') atTop (𝓝 (8*0*K')) :=
    ((tendsto_rpow_neg_atTop hη).const_mul 8).mul_const K'
  rw [mul_zero, zero_mul] at hlim
  obtain ⟨r, hr1, hr2⟩ := ((hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))).and (eventually_ge_atTop 1)).exists
  have hr0 : 0 < r := by linarith
  have hC := hT.pos
  refine ⟨1/(4*r), 2*C, by positivity, by positivity, fun y hy => ?_⟩
  have hy0 : 0 < y := by linarith
  have hx : 0 < y*r := by positivity
  have h1 := flux hd0 hd1 H hη hη1 hT hx hr0
  rw [mul_div_cancel_right₀ _ hr0.ne'] at h1
  have h2 : P {ω | S 0 ω ≤ y*r} ≤ ENNReal.ofReal (y*r) * P {ω | y < S 0 ω} + ENNReal.ofReal (1/4) := by
    refine h1.trans (add_le_add le_rfl ?_)
    calc _ ≤ ENNReal.ofReal (8*r^(-η)) * ENNReal.ofReal K' := by gcongr
      _ ≤ _ := by rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal hr1.le
  have h3 : P.real {ω | S 0 ω ≤ y*r} ≤ (y*r) * P.real {ω | y < S 0 ω} + 1/4 := by
    have := ENNReal.toReal_mono (by finiteness) h2
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal hx.le, ENNReal.toReal_ofReal (by norm_num)] at this
    exact this
  have h4 : P.real {ω | y*r < S 0 ω} ≤ 1/2 := by
    have := ENNReal.toReal_mono (by finiteness) (hT.tail (y*r) hx)
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    refine le_trans this ?_
    rw [div_le_iff₀ hx]; nlinarith
  have h5 : P.real {ω | S 0 ω ≤ y*r} = 1 - P.real {ω | y*r < S 0 ω} := by
    rw [← probReal_compl_eq_one_sub (measurableSet_lt measurable_const (H.Sm 0))]
    congr 1; ext ω
    show S 0 ω ≤ y*r ↔ ¬ (y*r < S 0 ω)
    exact not_lt.symm
  rw [div_le_iff₀ (by positivity)]
  nlinarith
end
end Fig

namespace Fig
open scoped ENNReal

lemma int_sq : ∫ t : ℝ, t^2 ∂(gaussianReal 0 1) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => sq_nonneg t) (by fun_prop), lint_sq]; simp

lemma int_even (k : ℕ) (hk : Even k) (hk0 : k ≠ 0) : Integrable (fun t : ℝ => t^k) (gaussianReal 0 1) := by
  have := (memLp_id_gaussianReal' (μ := 0) (v := 1) k (by simp)).integrable_norm_pow hk0
  refine this.congr (ae_of_all _ fun t => ?_)
  simp only [id, Real.norm_eq_abs]
  exact hk.pow_abs t

lemma int_four : ∫ t : ℝ, t^4 ∂(gaussianReal 0 1) = 3 := by
  have h1 : ∀ f : ℝ → ℝ, ∫ v : Fin 1 → ℝ, f (v 0) ∂(gN 1) = ∫ t, f t ∂(gaussianReal 0 1) := by
    intro f
    have := integral_fintype_prod_eq_pow (ι := Fin 1) (𝕜 := ℝ) f (μ := gaussianReal 0 1)
    simpa using this
  have hq : ∀ v : Fin 1 → ℝ, qq v = v 0^2 := fun v => by simp [qq]
  have h := gibp (N := 1) (G := fun v => qq v) (D := fun v => 2 * qq v) 1 2 (by have hq := (qq_cont (N := 1)).measurable; fun_prop) (by have hq := (qq_cont (N := 1)).measurable; fun_prop)
    (fun v => by have := qq_nonneg v; rw [abs_of_nonneg this]; linarith)
    (fun v => by have := qq_nonneg v; rw [abs_of_nonneg (by positivity)]; linarith)
    (fun v c hc => by
      have : HasDerivAt (fun c : ℝ => c^2 * qq v) (((2:ℕ):ℝ) * c^(2-1) * qq v) c := (hasDerivAt_pow 2 c).mul_const _
      simp only [qq_smul]
      refine this.congr_deriv ?_
      field_simp; push_cast; ring)
  simp only [hq] at h
  rw [h1 (fun t => 2 * t^2), h1 (fun t => t^2 * (t^2 - (1:ℕ)))] at h
  have e : ∀ t : ℝ, t^2 * (t^2 - (1:ℕ)) = t^4 - t^2 := fun t => by push_cast; ring
  simp_rw [e] at h
  rw [integral_sub (int_even 4 (by decide) (by norm_num)) (int_even 2 (by decide) (by norm_num)), integral_const_mul, int_sq] at h
  linarith

section
variable {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)

include hd0 hd1 in
lemma coef_le_one (j : ℕ) : coef d (j+1) ≤ 1 := by
  refine (coef_le hd0 hd1 j).trans (Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith))
  linarith [Nat.cast_nonneg (α:=ℝ) j]

include hd0 hd1 in
lemma coef_log_bound {δ : ℝ} (hδ : 0 < δ) (j : ℕ) {ε : ℝ} (hε : ε ≤ δ) :
    coef d (j+1)^(1-ε) * Real.log (1/coef d (j+1)) ≤ coef d (j+1)^(1-2*δ) / δ ∧ 0 ≤ coef d (j+1)^(1-ε) * Real.log (1/coef d (j+1)) := by
  have ha := coef_pos hd0 hd1 j
  have ha1 := coef_le_one hd0 hd1 j
  set a := coef d (j+1)
  have hl0 : 0 ≤ Real.log (1/a) := Real.log_nonneg ((one_le_div ha).2 ha1)
  refine ⟨?_, by positivity⟩
  have h1 : Real.log (1/a) ≤ (1/a)^δ/δ := Real.log_le_rpow_div (by positivity) hδ
  have h2 : a^(1-ε) ≤ a^(1-δ) := Real.rpow_le_rpow_of_exponent_ge ha ha1 (by linarith)
  calc _ ≤ a^(1-δ) * ((1/a)^δ/δ) := by gcongr
    _ = _ := by
      rw [one_div, Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, ← mul_div_assoc, ← Real.rpow_add ha]; congr 2; ring

include hd0 hd1 in
lemma summ_aux : Summable (fun j : ℕ => coef d (j+1)^(1-2*(d/8)) / (d/8)) := by
  refine (summable_rpow_coef hd0 hd1 ?_ (by linarith)).div_const _
  nlinarith

include hd0 hd1 in
lemma summ_ent : Summable (fun j : ℕ => coef d (j+1) * Real.log (1/coef d (j+1))) := by
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) (summ_aux hd0 hd1)
  · have := (coef_log_bound hd0 hd1 (δ := d/8) (by positivity) j (ε := 0) (by positivity)).2
    simpa using this
  · have := (coef_log_bound hd0 hd1 (δ := d/8) (by positivity) j (ε := 0) (by positivity)).1
    simpa using this

lemma ent_le : ∫ t : ℝ, t^2 * Real.log (t^2) ∂(gaussianReal 0 1) ≤ Real.log 3 := by
  by_cases hi : Integrable (fun t : ℝ => t^2 * Real.log (t^2)) (gaussianReal 0 1)
  · have i2 := int_even 2 (by decide) (by norm_num)
    have i4 := int_even 4 (by decide) (by norm_num)
    have ib : Integrable (fun t : ℝ => (Real.log 3 - 1) * t^2 + 1/3 * t^4) (gaussianReal 0 1) := (i2.const_mul _).add (i4.const_mul _)
    calc _ ≤ ∫ t : ℝ, ((Real.log 3 - 1) * t^2 + 1/3 * t^4) ∂(gaussianReal 0 1) := by
          refine integral_mono hi ib fun t => ?_
          rcases (sq_nonneg t).eq_or_lt with h | h
          · have : t = 0 := by nlinarith
            simp [this]
          · have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < t^2/3)
            rw [Real.log_div h.ne' (by norm_num)] at h1
            have := mul_le_mul_of_nonneg_left h1 h.le
            simp only
            nlinarith
      _ = _ := by
          rw [integral_add (i2.const_mul _) (i4.const_mul _), integral_const_mul, integral_const_mul, int_sq, int_four]; ring
  · rw [integral_undef hi]; exact Real.log_nonneg (by norm_num)

include hd0 hd1 in
lemma half_lt (hent : EntropyCondition d) : 1/2 < d := by
  by_contra hcon
  have hd2 : d ≤ 1/2 := not_lt.1 hcon
  have h1 := hent.trans_le ent_le
  have hs := summ_ent hd0 hd1
  have L2 : Real.log 2 ≤ Real.log (1/d) := Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hd0]; linarith)
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have lb : ∀ j : ℕ, Real.log (1/d) + Real.log ((j:ℝ)+1) ≤ Real.log (1/coef d (j+1)) := by
    intro j
    rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have ha := coef_pos hd0 hd1 j
    have h3 : bb d j ≤ 1 := (bb_le hd0 hd1 j).trans (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) j]) (by linarith))
    have h4 : coef d (j+1) ≤ d/((j:ℝ)+1) := by
      rw [coef_succ]; exact mul_le_of_le_one_right (by positivity) h3
    calc 1/d*((j:ℝ)+1) = 1/(d/((j:ℝ)+1)) := by field_simp
      _ ≤ _ := by gcongr
  rw [EntropyCondition] at hent
  rw [← hs.sum_add_tsum_nat_add 2] at h1
  have ht := hasSum_tail hd0 hd1 2
  have t1 : bb d 2 * (Real.log 2 + Real.log 3) ≤ ∑' j : ℕ, coef d (j+2+1) * Real.log (1/coef d (j+2+1)) := by
    rw [← (ht.mul_right _).tsum_eq]
    refine Summable.tsum_le_tsum (fun j => ?_) (ht.mul_right _).summable ((summable_nat_add_iff 2).2 hs)
    have h5 := lb (j+2)
    have h6 : Real.log 3 ≤ Real.log (((j+2:ℕ):ℝ)+1) := Real.log_le_log (by norm_num) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j])
    rw [show 2+j+1 = j+2+1 by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (coef_pos hd0 hd1 _).le
  have a0 := mul_le_mul_of_nonneg_left (lb 0) (coef_pos hd0 hd1 0).le
  have a1 := mul_le_mul_of_nonneg_left (lb 1) (coef_pos hd0 hd1 1).le
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h1
  have c0 : coef d (0+1) = d := by simp [coef]
  have c1 : coef d (1+1) = d*(1-d)/2 := by simp [coef, Nat.factorial]
  have b2 : bb d 2 = (1-d)*(1-d/2) := by simp [bb, Finset.prod_range_succ]; norm_num
  have e0 : Real.log (((0:ℕ):ℝ)+1) = 0 := by simp
  have e1 : Real.log (((1:ℕ):ℝ)+1) = Real.log 2 := by norm_num
  rw [e0] at a0
  rw [e1] at a1
  rw [b2] at t1
  have l23 : Real.log 3 ≤ 8/5 * Real.log 2 := by
    have : 5 * Real.log 3 ≤ 8 * Real.log 2 := by
      have e3 : 5 * Real.log 3 = Real.log (3^5) := by rw [Real.log_pow]; norm_num
      have e4 : 8 * Real.log 2 = Real.log (2^8) := by rw [Real.log_pow]; norm_num
      rw [e3, e4]
      exact Real.log_le_log (by positivity) (by norm_num)
    linarith
  set X0 := coef d (0+1) * Real.log (1/coef d (0+1)) with hX0
  set X1 := coef d (1+1) * Real.log (1/coef d (1+1)) with hX1
  rw [c0] at a0
  rw [c1] at a1
  set L := Real.log (1/d)
  have s1 := mul_le_mul_of_nonneg_left L2 hd0.le
  have s2 := mul_le_mul_of_nonneg_left L2 (by nlinarith : 0 ≤ d*(1-d)/2)
  have s3 := mul_le_mul_of_nonneg_left l23 (by nlinarith : 0 ≤ 1 - (1-d)*(1-d/2))
  have s4 := mul_nonneg (by nlinarith : 0 ≤ 1 - 19/10*d + 3/10*d^2) l2.le
  linarith

include hd0 hd1 in
lemma exists_rho (hent : EntropyCondition d) : ∃ δ : ℝ, 0 < δ ∧ ∀ η, 0 < η → η < δ → ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    (∑' j, ENNReal.ofReal (coef d (j+1)^(1-η))) * ∫⁻ t, ENNReal.ofReal ((t^2)^(1-η)) ∂(gaussianReal 0 1) ≤ ENNReal.ofReal ρ := by
  set A : ℝ → ℝ := fun ε => ∑' j : ℕ, coef d (j+1)^(1-ε) with hA
  set B : ℝ → ℝ := fun ε => ∫ t : ℝ, (t^2)^(1-ε) ∂(gaussianReal 0 1) with hB
  have hd8 : 0 < d/8 := by positivity
  have sA : ∀ ε, ε ≤ d/8 → Summable fun j : ℕ => coef d (j+1)^(1-ε) := fun ε h =>
    summable_rpow_coef hd0 hd1 (by nlinarith) (by linarith)
  have dA : HasDerivAt A (∑' j : ℕ, coef d (j+1)^(1-(0:ℝ)) * Real.log (1/coef d (j+1))) 0 := by
    refine hasDerivAt_tsum_of_isPreconnected (g := fun (j:ℕ) (ε:ℝ) => coef d (j+1)^(1-ε))
      (g' := fun (j:ℕ) (ε:ℝ) => coef d (j+1)^(1-ε) * Real.log (1/coef d (j+1))) (t := Set.Ioo (-(d/8)) (d/8))
      (summ_aux hd0 hd1) isOpen_Ioo isPreconnected_Ioo (fun j ε _ => ?_) (fun j ε hε => ?_) (y₀ := 0) ⟨by linarith, hd8⟩ (sA 0 hd8.le) ⟨by linarith, hd8⟩
    · refine (((hasDerivAt_id ε).const_sub 1).const_rpow (coef_pos hd0 hd1 j)).congr_deriv ?_
      rw [one_div, Real.log_inv]; simp; ring
    · have := coef_log_bound hd0 hd1 hd8 j hε.2.le
      rw [Real.norm_of_nonneg this.2]; exact this.1
  have ib : Integrable (fun t : ℝ => 2 + t^6) (gaussianReal 0 1) := (integrable_const _).add (int_even 6 (by decide) (by norm_num))
  have wb : ∀ w : ℝ, 0 ≤ w → ∀ ε ∈ Set.Ioo (-(1/2):ℝ) (1/2), |w^(1-ε) * -Real.log w| ≤ 2 + w^3 := by
    intro w hw ε hε
    rcases hw.eq_or_lt with h | h
    · rw [← h]; simp
    · rcases le_or_gt w 1 with h1 | h1
      · have h2 := Real.abs_log_mul_self_rpow_lt w (1/2) h h1 (by norm_num)
        rw [abs_mul, abs_neg]
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hw _)] at h2
        rw [abs_of_nonneg (Real.rpow_nonneg hw _)]
        have h3 : w^(1-ε) ≤ w^(1/2:ℝ) := Real.rpow_le_rpow_of_exponent_ge h h1 (by linarith [hε.2])
        have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (Real.log w))
        have : 0 ≤ w^3 := by positivity
        norm_num at h2 h4 ⊢
        linarith
      · have h3 : w^(1-ε) ≤ w^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le h1.le (by linarith [hε.1])
        have h4 : Real.log w ≤ w := (Real.log_le_sub_one_of_pos h).trans (by linarith)
        have h5 := Real.log_nonneg h1.le
        rw [abs_mul, abs_neg, abs_of_nonneg h5, abs_of_nonneg (Real.rpow_nonneg hw _)]
        rw [Real.rpow_two] at h3
        calc _ ≤ w^2 * w := mul_le_mul h3 h4 h5 (by positivity)
          _ ≤ _ := by nlinarith
  have mm : ∀ ε : ℝ, Measurable fun t : ℝ => (t^2)^(1-ε) := fun ε => by fun_prop
  have iB : ∀ ε ∈ Set.Icc (0:ℝ) (1/2), Integrable (fun t : ℝ => (t^2)^(1-ε)) (gaussianReal 0 1) := by
    intro ε hε
    refine ((integrable_const (1:ℝ)).add (int_even 2 (by decide) (by norm_num))).mono' (mm ε).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    have h0 := sq_nonneg t
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _)]
    show (t^2)^(1-ε) ≤ 1 + t^2
    rcases le_total (t^2) 1 with h | h
    · linarith [Real.rpow_le_one h0 h (by linarith [hε.2] : 0 ≤ 1-ε)]
    · calc _ ≤ (t^2)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le h (by linarith [hε.1])
        _ ≤ _ := by rw [Real.rpow_one]; linarith
  have dB : HasDerivAt B (∫ t : ℝ, (t^2)^(1-(0:ℝ)) * -Real.log (t^2) ∂(gaussianReal 0 1)) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := gaussianReal 0 1) (F := fun (ε t:ℝ) => (t^2)^(1-ε))
      (F' := fun (ε t:ℝ) => (t^2)^(1-ε) * -Real.log (t^2)) (bound := fun t => 2 + t^6) (s := Set.Ioo (-(1/2)) (1/2))
      (Ioo_mem_nhds (by norm_num) (by norm_num)) ?_ ?_ ?_ ?_ ib ?_).2
    · exact Eventually.of_forall fun ε => (mm ε).aestronglyMeasurable
    · exact iB 0 (by norm_num)
    · exact ((mm 0).mul (by fun_prop)).aestronglyMeasurable
    · refine ae_of_all _ fun t ε hε => ?_
      rw [Real.norm_eq_abs]
      refine (wb _ (sq_nonneg t) ε hε).trans (le_of_eq ?_); ring
    · refine ae_of_all _ fun t ε hε => ?_
      rcases (sq_nonneg t).eq_or_lt with h | h
      · rw [← h]
        have : ∀ᶠ e in 𝓝 ε, (0:ℝ)^(1-e) = 0 := by
          filter_upwards [Ioo_mem_nhds hε.1 hε.2] with e he
          exact Real.zero_rpow (by linarith [he.2])
        refine ((hasDerivAt_const ε (0:ℝ)).congr_of_eventuallyEq this).congr_deriv ?_
        simp
      · refine (((hasDerivAt_id ε).const_sub 1).const_rpow h).congr_deriv ?_
        simp; ring
  have A0 : A 0 = 1 := by simp only [hA, sub_zero, Real.rpow_one]; exact (hasSum_coef hd0 hd1).tsum_eq
  have B0 : B 0 = 1 := by simp only [hB, sub_zero, Real.rpow_one]; exact int_sq
  have dAB := dA.fun_mul dB
  rw [A0, B0] at dAB
  set D := (∑' j : ℕ, coef d (j+1)^(1-(0:ℝ)) * Real.log (1/coef d (j+1))) * 1 + 1 * ∫ t : ℝ, (t^2)^(1-(0:ℝ)) * -Real.log (t^2) ∂(gaussianReal 0 1) with hD
  have hDneg : D < 0 := by
    rw [hD]
    simp only [sub_zero, Real.rpow_one, mul_neg, mul_one, one_mul]
    rw [integral_neg]
    unfold EntropyCondition at hent
    linarith
  have hsl := (hasDerivAt_iff_tendsto_slope.1 dAB).eventually (gt_mem_nhds hDneg)
  have hsl2 : ∀ᶠ ε in 𝓝[>] (0:ℝ), slope (fun y => A y * B y) 0 ε < 0 :=
    hsl.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  obtain ⟨δ, hδ, hδ2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hsl2
  refine ⟨min δ (d/8), lt_min hδ hd8, fun η hη hη2 => ?_⟩
  have h1 : slope (fun y => A y * B y) 0 η < 0 := hδ2 ⟨hη, hη2.trans_le (min_le_left _ _)⟩
  have hη3 : η ≤ d/8 := hη2.le.trans (min_le_right _ _)
  rw [slope_def_field, A0, B0, sub_zero, div_neg_iff] at h1
  have h2 : A η * B η < 1 := by rcases h1 with h | h <;> linarith [h.1, h.2]
  have hB0 : 0 ≤ B η := integral_nonneg fun t => Real.rpow_nonneg (sq_nonneg t) _
  have hA0' : 0 ≤ A η := tsum_nonneg fun j => Real.rpow_nonneg (coef_pos hd0 hd1 j).le _
  refine ⟨max (A η * B η) (1/2), lt_max_of_lt_right (by norm_num), max_lt h2 (by norm_num), ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => Real.rpow_nonneg (coef_pos hd0 hd1 j).le _) (sA η hη3),
    ← ofReal_integral_eq_lintegral_ofReal (iB η ⟨hη.le, by linarith⟩) (ae_of_all _ fun t => Real.rpow_nonneg (sq_nonneg t) _),
    ← ENNReal.ofReal_mul hA0']
  exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
end
end Fig

namespace Fig
open scoped ENNReal

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℝ}
  (hd0 : 0 < d) (hd1 : d < 1) {z X s : ℤ → Ω → ℝ} (hz : IsGaussianNoise P z) (hX : IsFigarch P d z X s)

lemma past_mono (z : ℤ → Ω → ℝ) {m n : ℤ} (h : m ≤ n) : past z m ≤ past z n := by
  unfold past
  exact iSup_mono fun k => iSup_mono' fun hk => ⟨lt_of_lt_of_le hk h, le_rfl⟩

lemma past_z (z : ℤ → Ω → ℝ) {m n : ℤ} (h : m < n) : Measurable[past z n] (z m) := by
  have h1 : MeasurableSpace.comap (z m) inferInstance ≤ past z n := by
    unfold past
    exact le_iSup_of_le m (le_iSup_of_le h le_rfl)
  exact (comap_measurable (z m)).mono h1 le_rfl

include hz in
lemma past_le (n : ℤ) : past z n ≤ (inferInstance : MeasurableSpace Ω) := by
  unfold past
  exact iSup_le fun m => iSup_le fun _ => (hz.measurable m).comap_le

include hd0 hd1 hz hX in
lemma exists_sys : ∃ S : ℕ → Ω → ℝ, Sys P d (fun i => z (-(i:ℤ))) S ∧ ∀ i : ℕ, ∀ᵐ ω ∂P, X (-(i:ℤ)) ω^2 = z (-(i:ℤ)) ω^2 * S i ω := by
  set g : ℤ → Ω → ℝ := fun n => (hX.vol_causal n).mk (s n) with hg
  have hgm : ∀ n, Measurable[past z n] (g n) := fun n => (hX.vol_causal n).stronglyMeasurable_mk.measurable
  have hge : ∀ n, s n =ᵐ[P] g n := fun n => (hX.vol_causal n).ae_eq_mk
  let S : ℕ → Ω → ℝ := fun i ω => g (-(i:ℤ)) ω^2
  have hSp : ∀ i : ℕ, Measurable[past z (-(i:ℤ))] (S i) := fun i => (hgm _).pow_const 2
  have hSm : ∀ i, Measurable (S i) := fun i => (hSp i).mono (past_le hz _) le_rfl
  have hXe : ∀ i : ℕ, ∀ᵐ ω ∂P, X (-(i:ℤ)) ω^2 = z (-(i:ℤ)) ω^2 * S i ω := by
    intro i
    filter_upwards [hX.eq_mul (-(i:ℤ)), hge (-(i:ℤ))] with ω h1 h2
    rw [h1, h2]; simp only [S]; ring
  have hsum : ∀ᵐ ω ∂P, ∀ i : ℕ, HasSum (fun j : ℕ => coef d (j+1) * X (-(i:ℤ) - ((j:ℤ)+1)) ω^2) (S i ω - 1) := by
    rw [ae_all_iff]; intro i
    filter_upwards [hX.vol_eq (-(i:ℤ)), hge (-(i:ℤ))] with ω h1 h2
    rw [h2] at h1; exact h1
  have hrec : ∀ᵐ ω ∂P, ∀ i : ℕ, HasSum (fun j => coef d (j+1) * (z (-((i+j+1:ℕ):ℤ)) ω^2 * S (i+j+1) ω)) (S i ω - 1) := by
    filter_upwards [hsum, ae_all_iff.2 hXe] with ω h1 h2 i
    refine (h1 i).congr_fun ?_ |> id
    intro j
    rw [← h2 (i+j+1)]
    congr 3; push_cast; ring
  have hone : ∀ᵐ ω ∂P, ∀ i, 1 ≤ S i ω := by
    filter_upwards [hsum] with ω h1 i
    have := (h1 i).nonneg fun j => mul_nonneg (coef_pos hd0 hd1 j).le (sq_nonneg _)
    linarith
  -- stationarity
  let Ψ : (ℤ → ℝ) → ℝ := fun x => 1 + (∑' j : ℕ, ENNReal.ofReal (coef d (j+1) * x (-((j:ℤ)+1))^2)).toReal
  have hΨ : Measurable Ψ := by
    refine measurable_const.add (Measurable.ennreal_toReal (Measurable.ennreal_tsum fun j => ?_))
    fun_prop
  have hpm : ∀ k : ℤ, Measurable fun ω (n:ℤ) => X (n+k) ω := fun k => measurable_pi_lambda _ fun n => hX.measurable _
  have hSΨ : ∀ i : ℕ, S i =ᵐ[P] fun ω => Ψ (fun n => X (n + -(i:ℤ)) ω) := by
    intro i
    filter_upwards [hsum] with ω h1
    simp only [Ψ]
    have h2 := h1 i
    rw [ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top]
    have h3 : ∑' j : ℕ, (ENNReal.ofReal (coef d (j+1) * X (-((j:ℤ)+1) + -(i:ℤ)) ω^2)).toReal = S i ω - 1 := by
      rw [← h2.tsum_eq]
      refine tsum_congr fun j => ?_
      rw [ENNReal.toReal_ofReal (mul_nonneg (coef_pos hd0 hd1 j).le (sq_nonneg _))]
      congr 3; ring
    rw [h3]; ring
  have hlaw : ∀ i, P.map (S i) = P.map (S 0) := by
    have h1 : ∀ i : ℕ, P.map (S i) = (P.map fun ω (n:ℤ) => X n ω).map Ψ := by
      intro i
      rw [Measure.map_congr (hSΨ i), ← hX.stationary (-(i:ℤ)), Measure.map_map hΨ (hpm _)]; rfl
    intro i; rw [h1 i, h1 0]
  have hblock : ∀ M : ℕ, IndepFun (fun ω (i : Fin M) => z (-((i+1:ℕ):ℤ)) ω) (fun ω (j : ℕ) => (z (-((M+j+1:ℕ):ℤ)) ω, S (M+j) ω)) P := by
    intro M
    have hi := indep_iSup_of_disjoint (m := fun n => MeasurableSpace.comap (z n) inferInstance) (μ := P)
      (fun n => (hz.measurable n).comap_le) hz.indep (S := {n : ℤ | -(M:ℤ) ≤ n}) (T := {n : ℤ | n < -(M:ℤ)})
      (Set.disjoint_left.2 fun n h1 h2 => by
        have h1' : -(M:ℤ) ≤ n := h1
        have h2' : n < -(M:ℤ) := h2
        omega)
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hi ?_) ?_
    · have h1 : (⨆ n ∈ {n : ℤ | n < -(M:ℤ)}, MeasurableSpace.comap (z n) inferInstance) = past z (-(M:ℤ)) := rfl
      rw [h1]
      refine Measurable.comap_le ?_
      refine @measurable_pi_lambda _ _ _ (past z (-(M:ℤ))) _ _ fun j => ?_
      refine Measurable.prodMk (past_z z (by push_cast; omega)) ?_
      exact (hSp (M+j)).mono (past_mono z (by push_cast; omega)) le_rfl
    · refine Measurable.comap_le ?_
      refine @measurable_pi_lambda _ _ _ (_) _ _ fun i => ?_
      have h2 : MeasurableSpace.comap (z (-((i+1:ℕ):ℤ))) inferInstance ≤ ⨆ n ∈ {n : ℤ | -(M:ℤ) ≤ n}, MeasurableSpace.comap (z n) inferInstance :=
        le_iSup₂_of_le (-(((i:ℕ)+1:ℕ):ℤ)) (by have := i.2; simp only [Set.mem_ofPred_eq]; push_cast; omega) le_rfl
      exact (comap_measurable _).mono h2 le_rfl
  refine ⟨S, ⟨fun i => hz.measurable _, hSm, hrec, hone, hlaw, fun i => hz.law _, ?_, hblock, ?_⟩, hXe⟩
  · exact hz.indep.precomp (g := fun i : ℕ => -(i:ℤ)) (fun a b h => by simpa using h)
  · intro p hp hp1
    have hz1 := hz.measurable (-((0+1:ℕ):ℤ))
    have hind : IndepFun (z (-((0+1:ℕ):ℤ))) (S 1) P :=
      (hblock 1).comp (φ := fun v : Fin 1 → ℝ => v 0) (ψ := fun w : ℕ → ℝ × ℝ => (w 0).2) (by fun_prop) (by fun_prop)
    have hind2 : IndepFun (fun ω => ENNReal.ofReal ((z (-((0+1:ℕ):ℤ)) ω^2)^p)) (fun ω => ENNReal.ofReal (S 1 ω^p)) P :=
      hind.comp (φ := fun t => ENNReal.ofReal ((t^2)^p)) (ψ := fun t => ENNReal.ofReal (t^p)) (by fun_prop) (by fun_prop)
    have hS1 := hSm 1
    have hS0 := hSm 0
    have e1 : ∫⁻ ω, ENNReal.ofReal (S 0 ω^p) ∂P = ∫⁻ ω, ENNReal.ofReal (S 1 ω^p) ∂P := by
      have h1 := lintegral_map (μ := P) (f := fun t : ℝ => ENNReal.ofReal (t^p)) (by fun_prop) hS0
      have h2 := lintegral_map (μ := P) (f := fun t : ℝ => ENNReal.ofReal (t^p)) (by fun_prop) hS1
      rw [← h1, ← h2, hlaw 1]
    have e2 := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (μ := P) (by fun_prop) (by fun_prop) hind2
    have hXm := hX.measurable
    have fin : ∫⁻ ω, ENNReal.ofReal (|X (-((0+1:ℕ):ℤ)) ω|^(2*p)) ∂P < ⊤ := by
      have h3 : P.map (X (-((0+1:ℕ):ℤ))) = P.map (X 0) := by
        have h4 := congrArg (Measure.map (fun x : ℤ → ℝ => x 0)) (hX.stationary (-((0+1:ℕ):ℤ)))
        rw [Measure.map_map (by fun_prop) (hpm _), Measure.map_map (by fun_prop) (measurable_pi_lambda _ fun n => hXm n)] at h4
        simpa [Function.comp_def] using h4
      have h5 := lintegral_map (μ := P) (f := fun t : ℝ => ENNReal.ofReal (|t|^(2*p))) (by fun_prop) (hXm (-((0+1:ℕ):ℤ)))
      have h6 := lintegral_map (μ := P) (f := fun t : ℝ => ENNReal.ofReal (|t|^(2*p))) (by fun_prop) (hXm 0)
      rw [← h5, h3, h6]
      have := (hX.moments p hp hp1).lintegral_lt_top
      exact this
    have e3 : ∫⁻ ω, ENNReal.ofReal (|X (-((0+1:ℕ):ℤ)) ω|^(2*p)) ∂P = ∫⁻ ω, ENNReal.ofReal ((z (-((0+1:ℕ):ℤ)) ω^2)^p) * ENNReal.ofReal (S 1 ω^p) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hXe 1, hone] with ω h1 h2
      have hs1 : 0 ≤ S 1 ω := by linarith [h2 1]
      have h1' : X (-((0+1:ℕ):ℤ)) ω^2 = z (-((0+1:ℕ):ℤ)) ω^2 * S 1 ω := h1
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (sq_nonneg _) hs1, ← h1', Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs]
    rw [e3] at fin
    rw [e2] at fin
    rw [e1]
    have hne : ∫⁻ ω, ENNReal.ofReal ((z (-((0+1:ℕ):ℤ)) ω^2)^p) ∂P ≠ 0 := by
      have h7 := lintegral_map (μ := P) (f := fun t : ℝ => ENNReal.ofReal ((t^2)^p)) (by fun_prop) hz1
      rw [← h7, hz.law]
      intro h0
      rw [lintegral_eq_zero_iff (by fun_prop)] at h0
      have h8 : ∀ᵐ t ∂(gaussianReal 0 1), t = 0 := by
        filter_upwards [h0] with t ht
        by_contra hne
        have : 0 < (t^2)^p := by positivity
        have h9 : ENNReal.ofReal ((t^2)^p) = 0 := ht
        rw [ENNReal.ofReal_eq_zero] at h9
        linarith
      have h10 : ∫ t : ℝ, t^2 ∂(gaussianReal 0 1) = 0 := by
        rw [integral_congr_ae (g := fun _ => (0:ℝ)) (by filter_upwards [h8] with t ht; rw [ht]; norm_num)]; simp
      rw [int_sq] at h10
      norm_num at h10
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon, ENNReal.mul_top hne] at fin
    exact lt_irrefl _ fin
end
end Fig

namespace Fig
open scoped ENNReal

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℝ} {z S : ℕ → Ω → ℝ}
  (hd0 : 0 < d) (hd1 : d < 1) (H : Sys P d z S)

include hd0 hd1 H in
/-- the logarithmic derivative estimate -/
lemma key_small (hd2 : 1/2 < d) {η C : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hη2 : 32*η ≤ d - 1/2) (hT : Tail P (S 0) η C)
    {ε : ℝ} (hε : 0 < ε) : ∃ x0 : ℝ, 0 < x0 ∧ ∀ x, x0 ≤ x →
      |∫ ω, (x * hh (S 0 ω / x) - x * ff (S 0 ω / x)) ∂P| ≤ ε := by
  obtain ⟨Cf, h1, h2, h3⟩ := fh_bounds hη hη1
  have hCf : 0 ≤ Cf := (ff_nonneg 0).trans (h1 0)
  set ε1 := ε / (2*(Cf+1)) with hε1
  have hε1p : 0 < ε1 := by positivity
  obtain ⟨N, n, θ, hn, hθ, hθ1, hpar⟩ := param hd0 hd1 hd2 hη hη2 hT.pos hε1p
  have mS := H.Sm 0
  let B : ℕ → ℕ → Ω → ℝ≥0∞ := fun k b ω => ENNReal.ofReal (bt d (Wb (blk z N ω)) k b * gg n θ ((qq (blk z N ω) - N)/2) k)
  have hggm : ∀ k : ℝ, Measurable (fun v : Fin N → ℝ => gg n θ ((qq v - N)/2) k) := fun k => by unfold gg; have hq := (qq_cont (N := N)).measurable; fun_prop
  have mB : ∀ k b, Measurable (B k b) := fun k b =>
    (((bt_meas d k b).mul (hggm k)).comp (blk_meas H N)).ennreal_ofReal
  have lim1 : ∀ k ∈ Finset.range (N+1), ∀ b ∈ Finset.range (N+1),
      Tendsto (fun x : ℝ => ∫⁻ ω, B k b ω * ENNReal.ofReal (om η (S 0 ω / x)) ∂P) atTop (𝓝 0) := by
    intro k hk b hb
    have hfin : ∫⁻ ω, B k b ω ∂P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (Egg hd0 hd1 H N k b (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)) hn hθ)
    have := tendsto_lintegral_filter_of_dominated_convergence (μ := P) (l := (atTop : Filter ℝ))
      (F := fun (x:ℝ) ω => B k b ω * ENNReal.ofReal (om η (S 0 ω / x))) (f := fun _ => 0) (B k b)
      (Eventually.of_forall fun x => (mB k b).mul (by have hom := om_meas (η := η); fun_prop)) ?_ hfin ?_
    · simpa using this
    · filter_upwards [eventually_gt_atTop 0] with x hx
      filter_upwards [H.one] with ω h
      have hs : 0 < S 0 ω / x := div_pos (by linarith [h 0]) hx
      have : om η (S 0 ω / x) ≤ 1 := by
        unfold om
        rcases le_total (S 0 ω / x) 1 with h4 | h4
        · exact (min_le_left _ _).trans (Real.rpow_le_one hs.le h4 hη.le)
        · exact (min_le_right _ _).trans (Real.rpow_le_one_of_one_le_of_nonpos h4 (by linarith))
      calc _ ≤ B k b ω * ENNReal.ofReal 1 := by gcongr
        _ = _ := by simp
    · filter_upwards [H.one] with ω h
      have hs : 0 < S 0 ω := by linarith [h 0]
      have t1 : Tendsto (fun x : ℝ => (S 0 ω / x)^η) atTop (𝓝 0) := by
        have t2 : Tendsto (fun x : ℝ => S 0 ω / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
        have := t2.rpow_const (p := η) (Or.inr hη.le)
        rwa [Real.zero_rpow hη.ne'] at this
      have t3 : Tendsto (fun x : ℝ => ENNReal.ofReal (om η (S 0 ω / x))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal (squeeze_zero' ?_ ?_ t1)
        · filter_upwards [eventually_gt_atTop 0] with x hx using om_nonneg (by positivity)
        · exact Eventually.of_forall fun x => min_le_left _ _
      have := ENNReal.Tendsto.const_mul (a := B k b ω) t3 (Or.inr ENNReal.ofReal_ne_top)
      rwa [mul_zero] at this
  have lim2 : Tendsto (fun x : ℝ => ∑ k ∈ Finset.range (N+1), ∑ b ∈ Finset.range (N+1), ∫⁻ ω, B k b ω * ENNReal.ofReal (om η (S 0 ω / x)) ∂P) atTop (𝓝 0) := by
    have := tendsto_finset_sum (Finset.range (N+1)) fun k hk => tendsto_finset_sum (Finset.range (N+1)) fun b hb => lim1 k hk b hb
    simpa using this
  have ev := lim2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε1p))
  obtain ⟨x1, hx1⟩ := (ev.and (eventually_gt_atTop 0)).exists_forall_of_atTop
  refine ⟨max x1 1, lt_max_of_lt_right one_pos, fun x hx => ?_⟩
  obtain ⟨e1, e2⟩ := hx1 x ((le_max_left _ _).trans hx)
  have as := assembly hd0 hd1 H hη hT N hn hθ hθ1 e2 ff_deriv ff_nonneg hh_nonneg h1 h2 ff_meas hh_meas h3
  have : ENNReal.ofReal |∫ ω, (x * hh (S 0 ω / x) - x * ff (S 0 ω / x)) ∂P| ≤ ENNReal.ofReal ε := by
    refine as.trans ?_
    simp_rw [Finset.sum_add_distrib]
    calc _ ≤ ENNReal.ofReal Cf * (ENNReal.ofReal ε1 + ENNReal.ofReal ε1) := by
          gcongr
      _ = ENNReal.ofReal (Cf * (ε1 + ε1)) := by rw [← ENNReal.ofReal_add hε1p.le hε1p.le, ← ENNReal.ofReal_mul hCf]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have : Cf * (ε1 + ε1) = ε * (Cf/(Cf+1)) := by rw [hε1]; field_simp; ring
          rw [this]
          exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
  exact (ENNReal.ofReal_le_ofReal_iff hε.le).1 this

include H in
lemma U_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => ∫ ω, x * ff (S 0 ω / x) ∂P) (∫ ω, (ff (S 0 ω / x) - hh (S 0 ω / x)) ∂P) x := by
  have mS := H.Sm 0
  have mf := ff_meas
  have mh := hh_meas
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P) (F := fun (x:ℝ) ω => x * ff (S 0 ω / x))
    (F' := fun (x:ℝ) ω => ff (S 0 ω / x) - hh (S 0 ω / x)) (bound := fun _ => 49) (s := Set.Ioi 0) (Ioi_mem_nhds hx) ?_ ?_ ?_ ?_ (integrable_const _) ?_).2
  · exact Eventually.of_forall fun x => (by fun_prop : Measurable _).aestronglyMeasurable
  · refine Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable x (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hx.le (ff_nonneg _))]
    exact mul_le_of_le_one_right hx.le (ff_le_one _)
  · exact (by fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [H.one] with ω h1 x hx
    have hs : 0 < S 0 ω / x := div_pos (by linarith [h1 0]) hx
    have a1 := (hh_bound hs).1
    have a2 := hh_nonneg (S 0 ω / x)
    have a3 := ff_nonneg (S 0 ω / x)
    have a4 := ff_le_one (S 0 ω / x)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  · filter_upwards [H.one] with ω h1 x hx
    have hx' : (0:ℝ) < x := hx
    have hS : 0 < S 0 ω := by linarith [h1 0]
    have hs : 0 < S 0 ω / x := div_pos hS hx'
    have d1 : HasDerivAt (fun x : ℝ => S 0 ω / x) (-(S 0 ω) / x^2) x := by
      refine ((hasDerivAt_const x (S 0 ω)).fun_div (hasDerivAt_id x) hx'.ne').congr_deriv ?_
      simp
    have d2 := (hasDerivAt_id x).fun_mul ((ff_deriv _ hs).comp x d1)
    refine d2.congr_deriv ?_
    simp only [id, Function.comp]
    field_simp
    ring

include hd0 hd1 H in
lemma sys_main (hent : EntropyCondition d) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun x : ℝ => P.real {ω | x * y < z 1 ω^2 * S 1 ω} / P.real {ω | x < z 1 ω^2 * S 1 ω}) atTop (𝓝 (1/y)) := by
  have hd2 := half_lt hd0 hd1 hent
  obtain ⟨δ, hδ, hρ⟩ := exists_rho hd0 hd1 hent
  set η := min (δ/2) ((d-1/2)/32) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by linarith)
  have hη2 : 32*η ≤ d - 1/2 := by have := min_le_right (δ/2) ((d-1/2)/32); rw [← hηdef] at this; linarith
  have hη1 : η < 1 := by linarith
  obtain ⟨ρ, hρ0, hρ1, hr⟩ := hρ η hη (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hρ2 : 0 < 1/(1-ρ) := one_div_pos.2 (by linarith)
  obtain ⟨C, hT⟩ := tail_of_potential (H.Sm 0) (H.one.mono fun ω h => h 0) hη hη1 hρ2
    (fun x hx => potential hd0 hd1 H hη hη1 hρ0 hρ1 hx hr)
  obtain ⟨c, x1, hc, hx1, hlow⟩ := lower hd0 hd1 H hη hη1.le (by linarith) hT
  set U : ℝ → ℝ := fun x => ∫ ω, x * ff (S 0 ω / x) ∂P with hU
  have mS := H.Sm 0
  have mf := ff_meas
  have hV : ∀ x : ℝ, 0 < x → P.real {ω | x < z 1 ω^2 * S 1 ω} = U x / x := by
    intro x hx
    have hF : Measurable (Function.uncurry fun (t s : ℝ) => {p : ℝ × ℝ | x < p.1^2 * p.2}.indicator (fun _ => (1:ℝ≥0∞)) (t, s)) := by
      have : MeasurableSet {p : ℝ × ℝ | x < p.1^2 * p.2} := measurableSet_lt measurable_const (by fun_prop)
      exact measurable_const.indicator this
    have h1 := lint_pair H 0 hF
    have m1 : MeasurableSet {ω | x < z 1 ω^2 * S 1 ω} := by
      have := H.zm 1; have := H.Sm 1
      exact measurableSet_lt measurable_const (by fun_prop)
    have h2 : P {ω | x < z 1 ω^2 * S 1 ω} = ∫⁻ ω, gaussianReal 0 1 {t : ℝ | x < t^2 * S 0 ω} ∂P := by
      calc _ = ∫⁻ ω, {ω | x < z 1 ω^2 * S 1 ω}.indicator (fun _ => (1:ℝ≥0∞)) ω ∂P := by
            rw [lintegral_indicator_const m1, one_mul]
        _ = _ := h1
        _ = _ := by
            refine lintegral_congr fun ω => ?_
            have m2 : MeasurableSet {t : ℝ | x < t^2 * S 0 ω} := measurableSet_lt measurable_const (by fun_prop)
            rw [← one_mul (gaussianReal 0 1 {t : ℝ | x < t^2 * S 0 ω}), ← lintegral_indicator_const m2]
            rfl
    have h3 : ∀ ω, gaussianReal 0 1 {t : ℝ | x < t^2 * S 0 ω} = ENNReal.ofReal (ff (S 0 ω / x)) := by
      intro ω
      unfold ff
      rw [ofReal_measureReal]
      congr 1; ext t
      show x < t^2 * S 0 ω ↔ 1 < S 0 ω / x * t^2
      rw [div_mul_eq_mul_div, one_lt_div hx, mul_comm]
    simp only [hU]
    rw [integral_const_mul, mul_div_cancel_left₀ _ hx.ne', integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => ff_nonneg _) (by fun_prop : Measurable _).aestronglyMeasurable]
    unfold Measure.real
    rw [h2]; simp_rw [h3]
  have hUlow : ∀ x, x1 ≤ x → ff 1 * c ≤ U x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have h1 := hlow x hx
    have m1 : MeasurableSet {ω | x < S 0 ω} := measurableSet_lt measurable_const mS
    have h2 : ff 1 * P.real {ω | x < S 0 ω} ≤ ∫ ω, ff (S 0 ω / x) ∂P := by
      have : ∫ ω, {ω | x < S 0 ω}.indicator (fun _ => ff 1) ω ∂P = ff 1 * P.real {ω | x < S 0 ω} := by
        rw [integral_indicator_const _ m1, smul_eq_mul, mul_comm]
      rw [← this]
      refine integral_mono ((integrable_const _).indicator m1) (Integrable.of_bound (by fun_prop : Measurable _).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)) fun ω => ?_
      · rw [Real.norm_of_nonneg (ff_nonneg _)]; exact ff_le_one _
      · by_cases h : x < S 0 ω
        · rw [Set.indicator_of_mem (by exact h)]; exact ff_mono ((one_le_div hx0).2 h.le)
        · rw [Set.indicator_of_notMem (by exact h)]; exact ff_nonneg _
    simp only [hU]
    rw [integral_const_mul]
    calc _ ≤ ff 1 * (x * P.real {ω | x < S 0 ω}) := mul_le_mul_of_nonneg_left h1 (ff_nonneg _)
      _ = x * (ff 1 * P.real {ω | x < S 0 ω}) := by ring
      _ ≤ _ := by gcongr
  have hc' : 0 < ff 1 * c := mul_pos ff_one_pos hc
  have ratio : Tendsto (fun x : ℝ => U (x*y) / U x) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set m := min 1 y with hm
    have hm0 : 0 < m := lt_min one_pos hy
    set ε2 := ε * (ff 1 * c) * m / (2*(|y-1|+1)) with hε2
    have hε2p : 0 < ε2 := by positivity
    obtain ⟨x0, hx0, hsm⟩ := key_small hd0 hd1 H hd2 hη hη1.le hη2 hT hε2p
    refine ⟨max x1 (x0/m), fun x hx => ?_⟩
    have hxx1 : x1 ≤ x := (le_max_left _ _).trans hx
    have hx0' : 0 < x := by linarith
    have hxm : x0 ≤ x*m := by have := (le_max_right _ _).trans hx; rwa [div_le_iff₀ hm0] at this
    have hU0 : 0 < U x := hc'.trans_le (hUlow x hxx1)
    have mvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := U) (f' := fun u => ∫ ω, (ff (S 0 ω / u) - hh (S 0 ω / u)) ∂P)
      (s := Set.Ici (x*m)) (C := ε2/(x*m)) (x := x) (y := x*y)
      (fun u hu => by
        have hu' : x*m ≤ u := hu
        have hxm1 : 0 < x*m := by positivity
        exact (U_deriv H (hxm1.trans_le hu')).hasDerivWithinAt)
      (fun u hu => by
        have hu' : x*m ≤ u := hu
        have hxm0 : 0 < x*m := by positivity
        have hu0 : 0 < u := by linarith
        have h1 := hsm u (hxm.trans hu')
        have h2 : ∫ ω, (u * hh (S 0 ω / u) - u * ff (S 0 ω / u)) ∂P = -(u * ∫ ω, (ff (S 0 ω / u) - hh (S 0 ω / u)) ∂P) := by
          rw [← integral_const_mul, ← integral_neg]
          exact integral_congr_ae (ae_of_all _ fun ω => by beta_reduce; ring)
        rw [h2, abs_neg, abs_mul, abs_of_pos hu0] at h1
        rw [Real.norm_eq_abs, le_div_iff₀ hxm0, mul_comm]
        exact (mul_le_mul_of_nonneg_right hu' (abs_nonneg _)).trans h1)
      (convex_Ici _) (show x*m ≤ x from mul_le_of_le_one_right hx0'.le (min_le_left _ _))
      (show x*m ≤ x*y from mul_le_mul_of_nonneg_left (min_le_right _ _) hx0'.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show x*y - x = x*(y-1) by ring, abs_mul, abs_of_pos hx0'] at mvt
    have mvt2 : |U (x*y) - U x| ≤ ε/2 * (ff 1 * c) := by
      refine mvt.trans ?_
      have : ε2/(x*m) * (x*|y-1|) = ε/2 * (ff 1 * c) * (|y-1|/(|y-1|+1)) := by rw [hε2]; field_simp
      rw [this]
      refine mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    rw [Real.dist_eq, div_sub_one hU0.ne', abs_div, abs_of_pos hU0, div_lt_iff₀ hU0]
    have := hUlow x hxx1
    calc _ ≤ ε/2 * (ff 1 * c) := mvt2
      _ ≤ ε/2 * U x := by gcongr
      _ < ε * U x := by nlinarith
  have fin := ratio.mul_const (1/y)
  rw [one_mul] at fin
  refine fin.congr' ?_
  filter_upwards [eventually_gt_atTop x1] with x hx
  have hx0 : 0 < x := by linarith
  have hU0 : 0 < U x := hc'.trans_le (hUlow x hx.le)
  rw [hV x hx0, hV (x*y) (by positivity)]
  field_simp
end
end Fig

theorem OMA.solution : type_of% @OMA.S_finance_figarch_tail_index_one.main := by
  intro Ω _ P _ d hd0 hd1 hent z X s hz hX y hy
  obtain ⟨S, H, hXS⟩ := Fig.exists_sys hd0 hd1 hz hX
  have h := Fig.sys_main hd0 hd1 H hent hy
  have e : ∀ x : ℝ, P.real {ω | x < X 0 ω ^ 2} = P.real {ω | x < z (-((1:ℕ):ℤ)) ω^2 * S 1 ω} := by
    intro x
    have hXm := hX.measurable
    have m0 : MeasurableSet {t : ℝ | x < t^2} := measurableSet_lt measurable_const (by fun_prop)
    have h3 : P.map (X (-((1:ℕ):ℤ))) = P.map (X 0) := by
      have h4 := congrArg (Measure.map (fun x : ℤ → ℝ => x 0)) (hX.stationary (-((1:ℕ):ℤ)))
      rw [Measure.map_map (by fun_prop) (measurable_pi_lambda _ fun n => hXm _), Measure.map_map (by fun_prop) (measurable_pi_lambda _ fun n => hXm n)] at h4
      simpa [Function.comp_def] using h4
    have h5 : P {ω | x < X 0 ω ^ 2} = P {ω | x < X (-((1:ℕ):ℤ)) ω ^ 2} := by
      have a1 := Measure.map_apply (μ := P) (hXm 0) m0
      have a2 := Measure.map_apply (μ := P) (hXm (-((1:ℕ):ℤ))) m0
      rw [h3] at a2
      exact a1.symm.trans a2
    have h6 : P {ω | x < X (-((1:ℕ):ℤ)) ω ^ 2} = P {ω | x < z (-((1:ℕ):ℤ)) ω^2 * S 1 ω} := by
      refine measure_congr ?_
      filter_upwards [hXS 1] with ω h7
      show (x < X (-((1:ℕ):ℤ)) ω ^ 2) = (x < z (-((1:ℕ):ℤ)) ω^2 * S 1 ω)
      rw [h7]
    unfold Measure.real
    rw [h5, h6]
  simp_rw [e]
  exact h
