import OMAStatements.S_mo_370511

open Finset PowerSeries OMA.S_mo_370511

namespace OMA.P_mo_370511

/-- Multiplication of exponential generating series gives the binomial convolution. -/
private theorem labels_mul (f g : Series) (k : ℕ) :
    labels (f * g) k = split (labels f) (labels g) k := by
  rw [labels, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum, split]
  apply Finset.sum_congr rfl
  intro s hs
  have hchoose : (k.choose s : ℚ) * (s.factorial : ℚ) * ((k - s).factorial : ℚ) =
      (k.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hs))
  rw [← hchoose]
  simp only [labels]
  ring

private theorem labels_sum {ι : Type*} (s : Finset ι) (f : ι → Series) (r : ℕ) :
    labels (∑ i ∈ s, f i) r = ∑ i ∈ s, labels (f i) r := by
  simp only [labels, map_sum, Finset.mul_sum]

private theorem labels_mul_C (f : Series) (a : ℚ) (r : ℕ) :
    labels (f * C a) r = labels f r * a := by
  simp only [labels, coeff_mul_C, mul_assoc]

private theorem constantCoeff_eq_labels_zero (f : Series) : constantCoeff f = labels f 0 := by
  simp [labels, coeff_zero_eq_constantCoeff_apply]

private theorem labels_pow (f : Series) (j : ℕ) : labels (f ^ j) = lists (labels f) j := by
  induction j with
  | zero =>
    funext r
    by_cases hr : r = 0 <;> simp [hr, labels, lists]
  | succ j ih =>
    funext r
    rw [pow_succ, labels_mul, lists, ih]

private theorem labels_gap (e : ℚ) : labels (gap e) = firstBlock e := by
  funext r
  by_cases hr : r = 0
  · simp [hr, labels, gap, firstBlock]
  · have hfac : (r.factorial : ℚ) ≠ 0 := by positivity
    simp only [labels, gap, map_sub, coeff_one, coeff_mk, firstBlock, if_neg hr, zero_sub]
    field_simp

private theorem labels_removeT_gap (e : ℚ) : labels (removeT (gap e)) = distinguished e := by
  funext r
  have hfac : (r.factorial : ℚ) ≠ 0 := by positivity
  have hr : (r : ℚ) + 1 ≠ 0 := by positivity
  simp only [labels, removeT, coeff_mk, gap, map_sub, coeff_one, Nat.add_one_ne_zero, if_false,
    zero_sub, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, distinguished]
  field_simp

private theorem lt_order_pow {f : Series} (hf : constantCoeff f = 0) {r j : ℕ} (h : r < j) :
    (r : ℕ∞) < (f ^ j).order :=
  lt_of_lt_of_le (Nat.cast_lt.mpr h) (le_order_pow_of_constantCoeff_eq_zero j hf)

/-- A power of the gap contributes only from its exponent onwards. -/
private theorem labels_polylogFactor (m : ℤ) (e : ℚ) {r k : ℕ} (hr : r ≤ k) :
    labels (polylogFactor m (gap e)) r =
      ∑ j ∈ range (k + 1), lists (firstBlock e) j r / ((j + 1 : ℕ) : ℚ) ^ m := by
  have hz : constantCoeff (gap e) = 0 := by
    rw [constantCoeff_eq_labels_zero, labels_gap]
    simp [firstBlock]
  calc
    labels (polylogFactor m (gap e)) r =
        ∑ j ∈ range (r + 1), labels (gap e ^ j) r / ((j + 1 : ℕ) : ℚ) ^ m := by
      simp only [polylogFactor, labels, coeff_mk, Finset.mul_sum, mul_div_assoc]
    _ = ∑ j ∈ range (k + 1), labels (gap e ^ j) r / ((j + 1 : ℕ) : ℚ) ^ m := by
      refine Finset.sum_subset (range_mono (Nat.succ_le_succ hr)) ?_
      intro j _ hj
      have hj' : r < j := by simpa [Nat.lt_succ_iff] using hj
      rw [labels, coeff_of_lt_order r (lt_order_pow hz hj'), mul_zero, zero_div]
    _ = _ := by simp only [labels_pow, labels_gap]

private noncomputable def correctionSeries (d : ℚ) : Series :=
  1 - removeT (gap d) * C d⁻¹

private theorem labels_correctionSeries (d : ℚ) (hd : d ≠ 0) :
    labels (correctionSeries d) = correctionBlock d := by
  funext r
  have h : labels (correctionSeries d) r =
      labels 1 r - labels (removeT (gap d)) r / d := by
    simp only [correctionSeries, labels, map_sub, coeff_mul_C, mul_sub, mul_assoc, div_eq_mul_inv]
  rw [h, labels_removeT_gap]
  by_cases hr : r = 0
  · simp [hr, labels, distinguished, correctionBlock, hd]
  · have hr' : (r : ℚ) + 1 ≠ 0 := by positivity
    simp only [labels, coeff_one, if_neg hr, mul_zero, zero_sub, distinguished, correctionBlock]
    field_simp

/-- Through degree `k`, the reciprocal is a finite geometric sum of correction series. -/
private theorem labels_inverse (d : ℚ) (hd : d ≠ 0) {r k : ℕ} (hr : r ≤ k) :
    labels (removeT (gap d))⁻¹ r =
      (∑ j ∈ range (k + 1), lists (correctionBlock d) j r) / d := by
  have hf : constantCoeff (removeT (gap d)) = d := by
    rw [constantCoeff_eq_labels_zero, labels_removeT_gap]
    simp [distinguished]
  have hz : constantCoeff (correctionSeries d) = 0 := by
    rw [constantCoeff_eq_labels_zero, labels_correctionSeries d hd]
    simp [correctionBlock]
  have hprod : (∑ j ∈ range (k + 1), correctionSeries d ^ j) * C d⁻¹ =
      (removeT (gap d))⁻¹ * (1 - correctionSeries d ^ (k + 1)) := by
    rw [mul_comm ((removeT (gap d))⁻¹), eq_mul_inv_iff_mul_eq (hf.trans_ne hd),
      mul_assoc, mul_comm (C d⁻¹)]
    have heq : removeT (gap d) * C d⁻¹ = 1 - correctionSeries d := by
      simp [correctionSeries]
    rw [heq, geom_sum_mul_neg]
  have hcoeff := coeff_mul_one_sub_of_lt_order (φ := (removeT (gap d))⁻¹) r
    (lt_order_pow hz (Nat.lt_succ_of_le hr))
  rw [← hprod] at hcoeff
  calc
    labels (removeT (gap d))⁻¹ r =
        labels ((∑ j ∈ range (k + 1), correctionSeries d ^ j) * C d⁻¹) r := by
      simp only [labels, hcoeff]
    _ = _ := by
      simp only [labels_mul_C, labels_sum, labels_pow, labels_correctionSeries d hd, div_eq_mul_inv]

private theorem split_congr {f f' g g' : ℕ → ℚ} {k : ℕ}
    (hf : ∀ r ≤ k, f r = f' r) (hg : ∀ r ≤ k, g r = g' r) :
    split f g k = split f' g' k := by
  unfold split
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [hf s (Nat.le_of_lt_succ (mem_range.mp hs)), hg (k - s) (Nat.sub_le k s)]

private theorem labels_divisorSeries (m : ℤ) (e d : ℚ) (hd : d ≠ 0) (k : ℕ) :
    labels (divisorSeries m e d) k = countOne m e d k := by
  rw [divisorSeries, countOne, labels_mul]
  refine split_congr (fun s hs => ?_) (fun r hr => labels_inverse d hd hr)
  rw [labels_mul, labels_removeT_gap]
  exact split_congr (fun _ _ => rfl) (fun r hr => labels_polylogFactor m e (hr.trans hs))

end OMA.P_mo_370511

open OMA.P_mo_370511 in
theorem OMA.solution : type_of% @OMA.S_mo_370511.main := by
  intro m n k _
  rw [generatingSeries, labels_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  exact labels_divisorSeries m _ d (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne') k
