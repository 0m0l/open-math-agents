import OMAReductions.R_mo_388758_R1

-- Step mo-388758.R1.H2: hypothesis H2 of reduction mo-388758.R1
-- Credit: @para1lel
-- H2 := ∀ (V : Type) [Fintype V] [DecidableEq V] (k d : ℕ),     3 ≤ k → 1 ≤ d → 6 * k ^ 2 * d < Fintype.card V →     ∀ (E : Finset (Finset V)), IsUniformRegular E k d → ∀ s ∈ E,     let f : V → ℂ := fun v => (if v ∈ s then 1 else 0) - (k : ℂ) / Fintype.card V     (∑ v, f v) = 0 ∧ probL2Norm f ≤ Real.sqrt ((k : ℝ) / Fintype.card V) ∧       1 / 2 < ‖∑ e ∈ E, ∏ v ∈ e, f v‖

open Finset OMA.S_mo_388758

namespace EdgeTest

-- The incidence identities are due to @bigdegenenergy.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mo-388758.R1.lean#L50-L57 (via LTS Wiki)
private theorem incidence {V A : Type} [Fintype V] [DecidableEq V] [AddCommMonoid A]
    (E : Finset (Finset V)) (w : Finset V → V → A) :
    (∑ v, ∑ e ∈ E.filter (fun e => v ∈ e), w e v) = ∑ e ∈ E, ∑ v ∈ e, w e v := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/mo-388758.R1.lean#L100-L104 (via LTS Wiki)
private theorem incidence_regular {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} {k d : ℕ} (h : IsUniformRegular E k d) (w : V → ℝ) :
    (∑ e ∈ E, ∑ v ∈ e, w v) = (d : ℝ) * ∑ v, w v := by
  rw [← incidence E (fun _ v => w v)]
  simp_rw [Finset.sum_const, h.2, nsmul_eq_mul, ← Finset.mul_sum]

-- A different edge contains a vertex outside s. Keep its factor p and
-- one more factor, then use regularity to count the latter with multiplicity.
private theorem remainder {V : Type} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} {k d : ℕ} (hE : IsUniformRegular E k d) (hk : 2 ≤ k)
    {s : Finset V} (hs : s ∈ E) (f : V → ℂ) {p : ℝ} (hp : 0 ≤ p)
    (hbd : ∀ v, ‖f v‖ ≤ 1) (hout : ∀ v ∉ s, ‖f v‖ = p) :
    ‖∑ e ∈ E.erase s, ∏ v ∈ e, f v‖ ≤ p * (d * ∑ v, ‖f v‖) := by
  calc
    _ ≤ ∑ e ∈ E.erase s, ‖∏ v ∈ e, f v‖ := norm_sum_le _ _
    _ ≤ ∑ e ∈ E.erase s, p * ∑ v ∈ e, ‖f v‖ := by
      refine sum_le_sum fun e he => ?_
      obtain ⟨hne, heE⟩ := mem_erase.mp he
      have hec := hE.1 e heE
      obtain ⟨a, ha, has⟩ := not_subset.mp (show ¬e ⊆ s from fun h =>
        hne (eq_of_subset_of_card_le h (by rw [hE.1 s hs, hec])))
      obtain ⟨b, hb, hba⟩ := exists_mem_ne (show 1 < e.card by omega) a
      rw [norm_prod, ← mul_prod_erase e _ ha, hout a has]
      apply mul_le_mul_of_nonneg_left _ hp
      have hb' : b ∈ e.erase a := mem_erase.mpr ⟨hba, hb⟩
      calc
        _ ≤ ∏ v ∈ ({b} : Finset V), ‖f v‖ := prod_le_prod_of_subset_of_le_one
          (singleton_subset_iff.mpr hb') (fun _ _ => norm_nonneg _) (fun v _ _ => hbd v)
        _ = ‖f b‖ := prod_singleton _ _
        _ ≤ ∑ v ∈ e, ‖f v‖ := single_le_sum (fun _ _ => norm_nonneg _) hb
    _ ≤ ∑ e ∈ E, p * ∑ v ∈ e, ‖f v‖ := sum_le_sum_of_subset_of_nonneg
      (erase_subset _ _) (fun _ _ _ => mul_nonneg hp (sum_nonneg fun _ _ => norm_nonneg _))
    _ = _ := by rw [← mul_sum, incidence_regular hE]

end EdgeTest

open EdgeTest in
theorem OMA.solution : OMA.R_mo_388758_R1.H2 := by
  intro V _ _ k d hk hd hn E hE s hs f
  have hsk := hE.1 s hs
  let n : ℝ := Fintype.card V
  let p : ℝ := k / n
  have hn0 : 0 < Fintype.card V := by omega
  have hn' : 0 < n := by unfold n; exact_mod_cast hn0
  have hp : 0 ≤ p := by unfold p; positivity
  have hp1 : p ≤ 1 := by
    apply (div_le_one hn').mpr
    unfold n
    exact_mod_cast (show k ≤ Fintype.card V from hsk ▸ card_le_univ s)
  have hnp : n * p = k := mul_div_cancel₀ _ hn'.ne'
  have hf (v : V) : f v = (if v ∈ s then 1 else 0) - (p : ℂ) := by
    simp [f, p, n]
  have hin (v : V) (hv : v ∈ s) : ‖f v‖ = 1 - p := by
    rw [hf, if_pos hv, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp1)]
  have hout (v : V) (hv : v ∉ s) : ‖f v‖ = p := by
    rw [hf, if_neg hv, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hp]
  have hbd (v : V) : ‖f v‖ ≤ 1 := by
    by_cases hv : v ∈ s
    · rw [hin v hv]; exact sub_le_self _ hp
    · rw [hout v hv]; exact hp1
  have moments (r : ℕ) : (∑ v, ‖f v‖ ^ r) =
      (k : ℝ) * ((1 - p) ^ r - p ^ r) + n * p ^ r := by
    have point (v : V) : ‖f v‖ ^ r =
        (if v ∈ s then (1 - p) ^ r - p ^ r else 0) + p ^ r := by
      by_cases hv : v ∈ s
      · rw [hin v hv, if_pos hv, sub_add_cancel]
      · rw [hout v hv, if_neg hv, zero_add]
    simp_rw [point]
    rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, hsk, card_univ]
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hf]
    rw [sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, hsk, card_univ, mul_one, sub_eq_zero]
    simpa [n] using congrArg Complex.ofReal hnp.symm
  · apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ hn'.le
    rw [moments]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hp, congrArg (· * p) hnp]
  · have hsum : (∑ v, ‖f v‖) ≤ 2 * (k : ℝ) := by
      have h := moments 1
      simp only [pow_one, hnp] at h
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hp]
    have hr := remainder hE (by omega) hs f hp hbd hout
    have herr : ‖∑ e ∈ E.erase s, ∏ v ∈ e, f v‖ ≤ p * (d * (2 * k)) :=
      hr.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)) hp)
    have hmain : 1 - (k : ℝ) * p ≤ ‖∏ v ∈ s, f v‖ := by
      rw [norm_prod, prod_congr rfl hin, prod_const, hsk]
      simpa only [mul_neg, ← sub_eq_add_neg] using
        one_add_mul_le_pow (show -2 ≤ -p by linarith) k
    have hsize : 6 * (k : ℝ) * d * p < 1 := by
      rw [show p = (k : ℝ) / n from rfl, ← mul_div_assoc, div_lt_one hn']
      have h : 6 * (k : ℝ) ^ 2 * d < n := by unfold n; exact_mod_cast hn
      linarith
    have hkd : (k : ℝ) * p ≤ k * d * p :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by exact_mod_cast hd)) hp
    have htri := norm_le_norm_add_norm_sub (∑ e ∈ E, ∏ v ∈ e, f v) (∏ v ∈ s, f v)
    rw [← sum_erase_add E _ hs, add_sub_cancel_right] at htri
    rw [← sum_erase_add E _ hs]
    linarith

