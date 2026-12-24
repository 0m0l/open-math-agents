import OMAStatements.S_mo_421716
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace OMA.S_mo_421716

private lemma part1_riccati_coeffs (m : ℕ)
    (R₀ R₁ R₂ R₃ A₀ A₁ A₂ A₃ A₄ : Matrix (Fin m) (Fin m) ℝ) :
    ((2 : ℝ) • A₀ = 0 ∧
     (3 : ℝ) • A₁ + A₀ * A₀ + R₀ = 0 ∧
     (4 : ℝ) • A₂ + (A₀ * A₁ + A₁ * A₀) + R₁ = 0 ∧
     (5 : ℝ) • A₃ + (A₀ * A₂ + A₁ * A₁ + A₂ * A₀) + (1 / 2 : ℝ) • R₂ = 0 ∧
     (6 : ℝ) • A₄ + (A₀ * A₃ + A₁ * A₂ + A₂ * A₁ + A₃ * A₀) + (1 / 6 : ℝ) • R₃ = 0) ↔
    (A₀ = 0 ∧
     A₁ = -(1 / 3 : ℝ) • R₀ ∧
     A₂ = -(1 / 4 : ℝ) • R₁ ∧
     A₃ = -(1 / 10 : ℝ) • R₂ - (1 / 45 : ℝ) • (R₀ * R₀) ∧
     A₄ = -(1 / 36 : ℝ) • R₃ - (1 / 72 : ℝ) • (R₀ * R₁ + R₁ * R₀)) := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    have hA0 : A₀ = 0 := by
      rcases smul_eq_zero.mp h0 with h | h
      · norm_num at h
      · exact h
    subst hA0
    simp only [zero_mul, mul_zero, add_zero, zero_add] at h1 h2 h3 h4
    have hA1 : A₁ = -(1 / 3 : ℝ) • R₀ := by
      ext i j
      have hij := congr_fun (congr_fun h1 i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij
      simp only [Matrix.smul_apply, smul_eq_mul]
      linarith
    have hA2 : A₂ = -(1 / 4 : ℝ) • R₁ := by
      ext i j
      have hij := congr_fun (congr_fun h2 i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij
      simp only [Matrix.smul_apply, smul_eq_mul]
      linarith
    have hA1sq : A₁ * A₁ = (1 / 9 : ℝ) • (R₀ * R₀) := by
      rw [hA1, neg_smul, neg_mul, mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      norm_num
    have hA3 : A₃ = -(1 / 10 : ℝ) • R₂ - (1 / 45 : ℝ) • (R₀ * R₀) := by
      rw [hA1sq] at h3
      ext i j
      have hij := congr_fun (congr_fun h3 i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      linarith
    have hA12 : A₁ * A₂ + A₂ * A₁ = (1 / 12 : ℝ) • (R₀ * R₁ + R₁ * R₀) := by
      rw [hA1, hA2, neg_smul, neg_smul, neg_mul, mul_neg, neg_neg, neg_mul, mul_neg, neg_neg,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, smul_add]
      congr 1 <;> congr 1 <;> norm_num
    have hA4 : A₄ = -(1 / 36 : ℝ) • R₃ - (1 / 72 : ℝ) • (R₀ * R₁ + R₁ * R₀) := by
      rw [hA12] at h4
      ext i j
      have hij := congr_fun (congr_fun h4 i) j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hij
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      linarith
    exact ⟨rfl, hA1, hA2, hA3, hA4⟩
  · rintro ⟨hA0, hA1, hA2, hA3, hA4⟩
    subst hA0 hA1 hA2 hA3 hA4
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · ext i j
      simp only [zero_mul, add_zero, Matrix.add_apply, Matrix.smul_apply,
        Matrix.zero_apply, smul_eq_mul]
      ring
    · ext i j
      simp only [zero_mul, mul_zero, add_zero, Matrix.add_apply, Matrix.smul_apply,
        Matrix.zero_apply, smul_eq_mul]
      ring
    · have hsq : (-(1 / 3 : ℝ) • R₀) * (-(1 / 3 : ℝ) • R₀) = (1 / 9 : ℝ) • (R₀ * R₀) := by
        rw [neg_smul, neg_mul, mul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        norm_num
      simp only [zero_mul, mul_zero, zero_add, add_zero]
      rw [hsq]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.zero_apply, smul_eq_mul]
      ring
    · have h12 : (-(1 / 3 : ℝ) • R₀) * (-(1 / 4 : ℝ) • R₁) +
          (-(1 / 4 : ℝ) • R₁) * (-(1 / 3 : ℝ) • R₀) =
          (1 / 12 : ℝ) • (R₀ * R₁ + R₁ * R₀) := by
        rw [neg_smul, neg_smul, neg_mul, mul_neg, neg_neg, neg_mul, mul_neg, neg_neg,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, smul_add]
        congr 1 <;> congr 1 <;> norm_num
      simp only [zero_mul, mul_zero, zero_add, add_zero]
      rw [h12]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.zero_apply, smul_eq_mul]
      ring

private lemma part2_riccati_residual (m : ℕ) (R₀ R₁ R₂ : Matrix (Fin m) (Fin m) ℝ) :
    let S₃ : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r =>
      r⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) - (1 / 3 : ℝ) • (r • R₀) -
        (1 / 4 : ℝ) • (r ^ 2 • R₁) -
        r ^ 3 • ((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀))
    let S₃' : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r =>
      -(r ^ 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) - (1 / 3 : ℝ) • R₀ -
        (1 / 2 : ℝ) • (r • R₁) -
        (3 * r ^ 2) • ((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀))
    let Rtrunc : ℝ → Matrix (Fin m) (Fin m) ℝ := fun r =>
      R₀ + r • R₁ + (1 / 2 : ℝ) • (r ^ 2 • R₂)
    ∀ (r : ℝ), r ≠ 0 →
      (∀ i j : Fin m, HasDerivAt (fun t : ℝ => S₃ t i j) (S₃' r i j) r) ∧
      S₃' r + S₃ r * S₃ r + Rtrunc r =
        r ^ 3 •
          ((1 / 12 : ℝ) • (R₀ * R₁ + R₁ * R₀) +
           r • ((1 / 16 : ℝ) • (R₁ * R₁) +
             (1 / 3 : ℝ) • (R₀ * ((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀)) +
               ((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀)) * R₀)) +
           r ^ 2 • ((1 / 4 : ℝ) • (R₁ * ((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀)) +
             ((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀)) * R₁)) +
           r ^ 3 • (((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀)) *
             ((1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀)))) := by
  intro S₃ S₃' Rtrunc r hr
  let B : Matrix (Fin m) (Fin m) ℝ := (1 / 10 : ℝ) • R₂ + (1 / 45 : ℝ) • (R₀ * R₀)
  constructor
  · intro i j
    have hfun : (fun t : ℝ => S₃ t i j) = fun t : ℝ =>
        t⁻¹ * (1 : Matrix (Fin m) (Fin m) ℝ) i j - (1 / 3 : ℝ) * (t * R₀ i j) -
        (1 / 4 : ℝ) * (t ^ 2 * R₁ i j) - t ^ 3 * B i j := by
      ext t
      simp [S₃, B, smul_eq_mul]
      ring
    rw [hfun]
    have h0 := (hasDerivAt_inv hr).mul_const ((1 : Matrix (Fin m) (Fin m) ℝ) i j)
    have h1 := ((hasDerivAt_id r).mul_const (R₀ i j)).const_mul (1 / 3 : ℝ)
    have h2 := ((hasDerivAt_pow 2 r).mul_const (R₁ i j)).const_mul (1 / 4 : ℝ)
    have h3 := (hasDerivAt_pow 3 r).mul_const (B i j)
    have htot := ((h0.sub h1).sub h2).sub h3
    have hval : -(r ^ 2)⁻¹ * (1 : Matrix (Fin m) (Fin m) ℝ) i j -
        (1 / 3 : ℝ) * (1 * R₀ i j) -
        (1 / 4 : ℝ) * ((2 : ℝ) * r ^ (2 - 1) * R₁ i j) -
        (3 : ℝ) * r ^ (3 - 1) * B i j = S₃' r i j := by
      simp only [S₃', B, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul]
      ring
    exact hval ▸ htot
  · have hS3 : S₃ r = r⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) - (r / 3) • R₀ -
        (r ^ 2 / 4) • R₁ - r ^ 3 • B := by
      ext i j
      simp only [S₃, B, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hsq : S₃ r * S₃ r =
        (r ^ 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) - (2 / 3 : ℝ) • R₀ - (r / 2) • R₁ -
        (2 * r ^ 2) • B + (r ^ 2 / 9) • (R₀ * R₀) + (r ^ 3 / 12) • (R₀ * R₁ + R₁ * R₀) +
        (r ^ 4 / 16) • (R₁ * R₁) + (r ^ 4 / 3) • (R₀ * B + B * R₀) +
        (r ^ 5 / 4) • (R₁ * B + B * R₁) + r ^ 6 • (B * B) := by
      rw [hS3]
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      field_simp [hr]
      ring
    rw [hsq]
    change (-(r ^ 2)⁻¹ • (1 : Matrix (Fin m) (Fin m) ℝ) - (1 / 3 : ℝ) • R₀ -
        (1 / 2 : ℝ) • (r • R₁) - (3 * r ^ 2) • B) + _ +
        (R₀ + r • R₁ + (1 / 2 : ℝ) • (r ^ 2 • R₂)) =
      r ^ 3 • ((1 / 12 : ℝ) • (R₀ * R₁ + R₁ * R₀) +
        r • ((1 / 16 : ℝ) • (R₁ * R₁) + (1 / 3 : ℝ) • (R₀ * B + B * R₀)) +
        r ^ 2 • ((1 / 4 : ℝ) • (R₁ * B + B * R₁)) + r ^ 3 • (B * B))
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hBij : B i j = (1 / 10 : ℝ) * R₂ i j + (1 / 45 : ℝ) * (R₀ * R₀) i j := by
      simp [B, smul_eq_mul]
    rw [hBij]
    ring

private noncomputable def riccatiSeq {m : ℕ} (c : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    ℕ → Matrix (Fin m) (Fin m) ℝ
  | 0 => 0
  | k + 1 =>
    -(((k + 3 : ℕ) : ℝ)⁻¹) •
      ((∑ j : Fin (k + 1), riccatiSeq c j.val * riccatiSeq c (k - j.val)) + c k)
termination_by n => n
decreasing_by all_goals omega

private lemma riccatiSeq_zero {m : ℕ} (c : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    riccatiSeq c 0 = 0 := by
  rw [riccatiSeq]

private lemma riccatiSeq_succ {m : ℕ} (c : ℕ → Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    riccatiSeq c (k + 1) =
      -(((k + 3 : ℕ) : ℝ)⁻¹) •
        ((∑ j ∈ Finset.range (k + 1), riccatiSeq c j * riccatiSeq c (k - j)) + c k) := by
  rw [riccatiSeq, Fin.sum_univ_eq_sum_range (fun j => riccatiSeq c j * riccatiSeq c (k - j))]

private lemma part3_general_recursion (m : ℕ) (c : ℕ → Matrix (Fin m) (Fin m) ℝ) :
    ∃! A : ℕ → Matrix (Fin m) (Fin m) ℝ,
      A 0 = 0 ∧
      ∀ k : ℕ, ((k + 3 : ℕ) : ℝ) • A (k + 1) +
        (∑ j ∈ Finset.range (k + 1), A j * A (k - j)) + c k = 0 := by
  have hrec : ∀ k : ℕ, ((k + 3 : ℕ) : ℝ) • riccatiSeq c (k + 1) +
      (∑ j ∈ Finset.range (k + 1), riccatiSeq c j * riccatiSeq c (k - j)) + c k = 0 := by
    intro k
    rw [riccatiSeq_succ, smul_smul]
    have hne : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_neg, mul_inv_cancel₀ hne, neg_smul, one_smul]; abel
  refine ⟨riccatiSeq c, ⟨riccatiSeq_zero c, hrec⟩, fun A ⟨hA0, hArec⟩ => ?_⟩
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [riccatiSeq_zero]; exact hA0
    | succ k =>
      have hsum : ∑ j ∈ Finset.range (k + 1), A j * A (k - j) =
          ∑ j ∈ Finset.range (k + 1), riccatiSeq c j * riccatiSeq c (k - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < k + 1 := Finset.mem_range.mp hj
        have hklt : k - j < k + 1 := Nat.lt_succ_of_le (Nat.sub_le k j)
        rw [ih j hjlt, ih (k - j) hklt]
      have h1 := hArec k
      rw [hsum] at h1
      have h2 := hrec k
      have hsmul : ((k + 3 : ℕ) : ℝ) • A (k + 1) =
          ((k + 3 : ℕ) : ℝ) • riccatiSeq c (k + 1) := by
        have hdiff : ((k + 3 : ℕ) : ℝ) • A (k + 1) -
            ((k + 3 : ℕ) : ℝ) • riccatiSeq c (k + 1) = 0 := by
          calc ((k + 3 : ℕ) : ℝ) • A (k + 1) - ((k + 3 : ℕ) : ℝ) • riccatiSeq c (k + 1)
              = (((k + 3 : ℕ) : ℝ) • A (k + 1) +
                  (∑ j ∈ Finset.range (k + 1), riccatiSeq c j * riccatiSeq c (k - j)) + c k) -
                (((k + 3 : ℕ) : ℝ) • riccatiSeq c (k + 1) +
                  (∑ j ∈ Finset.range (k + 1), riccatiSeq c j * riccatiSeq c (k - j)) + c k) := by
                abel
            _ = 0 - 0 := by rw [h1, h2]
            _ = 0 := sub_self 0
        exact sub_eq_zero.mp hdiff
      have hne : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      exact smul_right_injective (Matrix (Fin m) (Fin m) ℝ) hne hsmul

private lemma tendsto_div_pow_succ_of_deriv {f f' : ℝ → ℝ} {n : ℕ} {L : ℝ}
    (hf0 : f 0 = 0)
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hlim : Filter.Tendsto (fun x : ℝ => f' x / x ^ n) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds L)) :
    Filter.Tendsto (fun x : ℝ => f x / x ^ (n + 1))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (L / ((n + 1 : ℕ) : ℝ))) := by
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
  intro ε hε
  have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨δ, hδ, hδ_spec⟩ := hlim (ε * ((n + 1 : ℕ) : ℝ)) (mul_pos hε hn1)
  refine ⟨δ, hδ, fun x hx_ne hx_dist => ?_⟩
  have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.mp hx_ne
  have hgx : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * t ^ n) t := by
    intro t
    simpa using hasDerivAt_pow (n + 1) t
  have hcont_f : Continuous f :=
    continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hcont_g : Continuous (fun s : ℝ => s ^ (n + 1)) := continuous_pow (n + 1)
  have hex : ∃ c : ℝ, c ≠ 0 ∧ dist c 0 < δ ∧
      f x / x ^ (n + 1) = (f' c / c ^ n) / ((n + 1 : ℕ) : ℝ) := by
    rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
    · obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hxneg
        hcont_f.continuousOn (fun t _ => hderiv t) (fun s => s ^ (n + 1))
        (fun t => ((n + 1 : ℕ) : ℝ) * t ^ n) hcont_g.continuousOn (fun t _ => hgx t)
      have hc0 : c ≠ 0 := ne_of_lt hc.2
      have hcdist : dist c 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_neg hc.2]
        rw [Real.dist_eq, sub_zero, abs_of_neg hxneg] at hx_dist
        linarith [hc.1]
      refine ⟨c, hc0, hcdist, ?_⟩
      simp only [hf0, zero_pow (Nat.succ_ne_zero n), zero_sub] at hratio
      have hcn : c ^ n ≠ 0 := pow_ne_zero n hc0
      have hxn : x ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hx0
      have hn1ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hn1
      field_simp [hxn, hcn, hn1ne]
      linarith
    · obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hxpos
        hcont_f.continuousOn (fun t _ => hderiv t) (fun s => s ^ (n + 1))
        (fun t => ((n + 1 : ℕ) : ℝ) * t ^ n) hcont_g.continuousOn (fun t _ => hgx t)
      have hc0 : c ≠ 0 := ne_of_gt hc.1
      have hcdist : dist c 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
        rw [Real.dist_eq, sub_zero, abs_of_pos hxpos] at hx_dist
        linarith [hc.2]
      refine ⟨c, hc0, hcdist, ?_⟩
      simp only [hf0, zero_pow (Nat.succ_ne_zero n), sub_zero] at hratio
      have hcn : c ^ n ≠ 0 := pow_ne_zero n hc0
      have hxn : x ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hx0
      have hn1ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hn1
      field_simp [hxn, hcn, hn1ne]
      linarith
  obtain ⟨c, hc0, hcdist, heq⟩ := hex
  have hclose := hδ_spec (Set.mem_compl_singleton_iff.mpr hc0) hcdist
  rw [heq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hn1, div_lt_iff₀ hn1]
  rw [Real.dist_eq] at hclose
  exact hclose

private lemma trig_num_tendsto :
    Filter.Tendsto
      (fun t : ℝ => (3 * t * Real.cos t - (3 - t ^ 2) * Real.sin t) / t ^ 5)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-(1 / 15 : ℝ))) := by
  let N0 : ℝ → ℝ := fun t => 3 * t * Real.cos t - (3 - t ^ 2) * Real.sin t
  let N1 : ℝ → ℝ := fun t => t ^ 2 * Real.cos t - t * Real.sin t
  let N2 : ℝ → ℝ := fun t => t * Real.cos t - (1 + t ^ 2) * Real.sin t
  let N3 : ℝ → ℝ := fun t => -(t ^ 2 * Real.cos t) - 3 * t * Real.sin t
  let N4 : ℝ → ℝ := fun t => -(5 * t * Real.cos t) + (t ^ 2 - 3) * Real.sin t
  let N5 : ℝ → ℝ := fun t => (t ^ 2 - 8) * Real.cos t + 7 * t * Real.sin t
  have h01 : ∀ t : ℝ, HasDerivAt N0 (N1 t) t := by
    intro t
    have ha := ((hasDerivAt_id t).const_mul 3).mul (Real.hasDerivAt_cos t)
    have hb := ((hasDerivAt_const t (3 : ℝ)).sub (hasDerivAt_pow 2 t)).mul (Real.hasDerivAt_sin t)
    have hval : 3 * 1 * Real.cos t + 3 * t * -Real.sin t -
        ((0 - (2 : ℝ) * t ^ (2 - 1)) * Real.sin t + (3 - t ^ 2) * Real.cos t) = N1 t := by
      simp only [N1]; ring
    exact hval ▸ ha.sub hb
  have h12 : ∀ t : ℝ, HasDerivAt N1 (N2 t) t := by
    intro t
    have ha := (hasDerivAt_pow 2 t).mul (Real.hasDerivAt_cos t)
    have hb := (hasDerivAt_id t).mul (Real.hasDerivAt_sin t)
    have hval : (2 : ℝ) * t ^ (2 - 1) * Real.cos t + t ^ 2 * -Real.sin t -
        (1 * Real.sin t + t * Real.cos t) = N2 t := by
      simp only [N2]; ring
    exact hval ▸ ha.sub hb
  have h23 : ∀ t : ℝ, HasDerivAt N2 (N3 t) t := by
    intro t
    have ha := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    have hb := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)).mul (Real.hasDerivAt_sin t)
    have hval : 1 * Real.cos t + t * -Real.sin t -
        ((0 + (2 : ℝ) * t ^ (2 - 1)) * Real.sin t + (1 + t ^ 2) * Real.cos t) = N3 t := by
      simp only [N3]; ring
    exact hval ▸ ha.sub hb
  have h34 : ∀ t : ℝ, HasDerivAt N3 (N4 t) t := by
    intro t
    have ha := ((hasDerivAt_pow 2 t).mul (Real.hasDerivAt_cos t)).neg
    have hb := ((hasDerivAt_id t).const_mul 3).mul (Real.hasDerivAt_sin t)
    have hval : -((2 : ℝ) * t ^ (2 - 1) * Real.cos t + t ^ 2 * -Real.sin t) -
        (3 * 1 * Real.sin t + 3 * t * Real.cos t) = N4 t := by
      simp only [N4]; ring
    exact hval ▸ ha.sub hb
  have h45 : ∀ t : ℝ, HasDerivAt N4 (N5 t) t := by
    intro t
    have ha := (((hasDerivAt_id t).const_mul 5).mul (Real.hasDerivAt_cos t)).neg
    have hb := ((hasDerivAt_pow 2 t).sub (hasDerivAt_const t (3 : ℝ))).mul (Real.hasDerivAt_sin t)
    have hval : -(5 * 1 * Real.cos t + 5 * t * -Real.sin t) +
        (((2 : ℝ) * t ^ (2 - 1) - 0) * Real.sin t + (t ^ 2 - 3) * Real.cos t) = N5 t := by
      simp only [N5]; ring
    exact hval ▸ ha.add hb
  have hlim5 : Filter.Tendsto (fun t : ℝ => N5 t / t ^ 0) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-8 : ℝ)) := by
    have hcos_cont : Continuous Real.cos :=
      continuous_iff_continuousAt.mpr fun t => (Real.hasDerivAt_cos t).continuousAt
    have hsin_cont : Continuous Real.sin :=
      continuous_iff_continuousAt.mpr fun t => (Real.hasDerivAt_sin t).continuousAt
    have hcont : Continuous N5 :=
      (((continuous_pow 2).sub continuous_const).mul hcos_cont).add
        ((continuous_const.mul continuous_id).mul hsin_cont)
    have h50 : N5 0 = -8 := by simp [N5]
    simpa [h50] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have hlim4 := tendsto_div_pow_succ_of_deriv (by simp [N4]) h45 hlim5
  have hlim3 := tendsto_div_pow_succ_of_deriv (by simp [N3]) h34 hlim4
  have hlim2 := tendsto_div_pow_succ_of_deriv (by simp [N2]) h23 hlim3
  have hlim1 := tendsto_div_pow_succ_of_deriv (by simp [N1]) h12 hlim2
  have hlim0 := tendsto_div_pow_succ_of_deriv (by simp [N0]) h01 hlim1
  convert hlim0 using 2
  norm_num

private lemma hyp_num_tendsto :
    Filter.Tendsto
      (fun t : ℝ => (3 * t * (Real.exp t + Real.exp (-t)) -
        (3 + t ^ 2) * (Real.exp t - Real.exp (-t))) / t ^ 5)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-(2 / 15 : ℝ))) := by
  let ch : ℝ → ℝ := fun t => Real.exp t + Real.exp (-t)
  let sh : ℝ → ℝ := fun t => Real.exp t - Real.exp (-t)
  have hch : ∀ t : ℝ, HasDerivAt ch (sh t) t := by
    intro t
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hval : Real.exp t + -Real.exp (-t) = sh t := by simp only [sh]; ring
    exact hval ▸ h1.add h2
  have hsh : ∀ t : ℝ, HasDerivAt sh (ch t) t := by
    intro t
    have h1 := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hval : Real.exp t - -Real.exp (-t) = ch t := by simp only [ch]; ring
    exact hval ▸ h1.sub h2
  let M0 : ℝ → ℝ := fun t => 3 * t * ch t - (3 + t ^ 2) * sh t
  let M1 : ℝ → ℝ := fun t => -(t ^ 2 * ch t) + t * sh t
  let M2 : ℝ → ℝ := fun t => -(t * ch t) + (1 - t ^ 2) * sh t
  let M3 : ℝ → ℝ := fun t => -(t ^ 2 * ch t) - 3 * t * sh t
  let M4 : ℝ → ℝ := fun t => -(5 * t * ch t) - (t ^ 2 + 3) * sh t
  let M5 : ℝ → ℝ := fun t => -((t ^ 2 + 8) * ch t) - 7 * t * sh t
  have h01 : ∀ t : ℝ, HasDerivAt M0 (M1 t) t := by
    intro t
    have ha := ((hasDerivAt_id t).const_mul 3).mul (hch t)
    have hb := ((hasDerivAt_const t (3 : ℝ)).add (hasDerivAt_pow 2 t)).mul (hsh t)
    have hval : 3 * 1 * ch t + 3 * t * sh t -
        ((0 + (2 : ℝ) * t ^ (2 - 1)) * sh t + (3 + t ^ 2) * ch t) = M1 t := by
      simp only [M1]; ring
    exact hval ▸ ha.sub hb
  have h12 : ∀ t : ℝ, HasDerivAt M1 (M2 t) t := by
    intro t
    have ha := ((hasDerivAt_pow 2 t).mul (hch t)).neg
    have hb := (hasDerivAt_id t).mul (hsh t)
    have hval : -((2 : ℝ) * t ^ (2 - 1) * ch t + t ^ 2 * sh t) +
        (1 * sh t + t * ch t) = M2 t := by
      simp only [M2]; ring
    exact hval ▸ ha.add hb
  have h23 : ∀ t : ℝ, HasDerivAt M2 (M3 t) t := by
    intro t
    have ha := ((hasDerivAt_id t).mul (hch t)).neg
    have hb := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).mul (hsh t)
    have hval : -(1 * ch t + t * sh t) +
        ((0 - (2 : ℝ) * t ^ (2 - 1)) * sh t + (1 - t ^ 2) * ch t) = M3 t := by
      simp only [M3]; ring
    exact hval ▸ ha.add hb
  have h34 : ∀ t : ℝ, HasDerivAt M3 (M4 t) t := by
    intro t
    have ha := ((hasDerivAt_pow 2 t).mul (hch t)).neg
    have hb := ((hasDerivAt_id t).const_mul 3).mul (hsh t)
    have hval : -((2 : ℝ) * t ^ (2 - 1) * ch t + t ^ 2 * sh t) -
        (3 * 1 * sh t + 3 * t * ch t) = M4 t := by
      simp only [M4]; ring
    exact hval ▸ ha.sub hb
  have h45 : ∀ t : ℝ, HasDerivAt M4 (M5 t) t := by
    intro t
    have ha := (((hasDerivAt_id t).const_mul 5).mul (hch t)).neg
    have hb := ((hasDerivAt_pow 2 t).add (hasDerivAt_const t (3 : ℝ))).mul (hsh t)
    have hval : -(5 * 1 * ch t + 5 * t * sh t) -
        (((2 : ℝ) * t ^ (2 - 1) + 0) * sh t + (t ^ 2 + 3) * ch t) = M5 t := by
      simp only [M5]; ring
    exact hval ▸ ha.sub hb
  have hlim5 : Filter.Tendsto (fun t : ℝ => M5 t / t ^ 0) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-16 : ℝ)) := by
    have hch_cont : Continuous ch := Real.continuous_exp.add (Real.continuous_exp.comp continuous_neg)
    have hsh_cont : Continuous sh := Real.continuous_exp.sub (Real.continuous_exp.comp continuous_neg)
    have hcont : Continuous M5 :=
      ((((continuous_pow 2).add continuous_const).mul hch_cont).neg).sub
        ((continuous_const.mul continuous_id).mul hsh_cont)
    have h50 : M5 0 = -16 := by simp [M5, ch, sh]; norm_num
    simpa [h50] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  have hlim4 := tendsto_div_pow_succ_of_deriv (by simp [M4, ch, sh]) h45 hlim5
  have hlim3 := tendsto_div_pow_succ_of_deriv (by simp [M3, ch, sh]) h34 hlim4
  have hlim2 := tendsto_div_pow_succ_of_deriv (by simp [M2, ch, sh]) h23 hlim3
  have hlim1 := tendsto_div_pow_succ_of_deriv (by simp [M1, ch, sh]) h12 hlim2
  have hlim0 := tendsto_div_pow_succ_of_deriv (by simp [M0, ch, sh]) h01 hlim1
  convert hlim0 using 2
  norm_num

private lemma part4_space_forms (lam : ℝ) (hlam : 0 < lam) :
    let sPos : ℝ → ℝ := fun r => lam * Real.cos (lam * r) / Real.sin (lam * r)
    let sNeg : ℝ → ℝ := fun r =>
      lam * (Real.exp (lam * r) + Real.exp (-(lam * r))) /
        (Real.exp (lam * r) - Real.exp (-(lam * r)))
    (∀ r : ℝ, Real.sin (lam * r) ≠ 0 → HasDerivAt sPos (-(sPos r ^ 2) - lam ^ 2) r) ∧
    Filter.Tendsto
      (fun r : ℝ => (sPos r - (r⁻¹ - lam ^ 2 / 3 * r)) / r ^ 3)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-(lam ^ 4 / 45))) ∧
    (∀ r : ℝ, r ≠ 0 → HasDerivAt sNeg (-(sNeg r ^ 2) + lam ^ 2) r) ∧
    Filter.Tendsto
      (fun r : ℝ => (sNeg r - (r⁻¹ + lam ^ 2 / 3 * r)) / r ^ 3)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (-(lam ^ 4 / 45))) := by
  intro sPos sNeg
  have hlam0 : lam ≠ 0 := ne_of_gt hlam
  have hscale : Filter.Tendsto (fun r : ℝ => lam * r)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hmul : Continuous (fun r : ℝ => lam * r) := continuous_const.mul continuous_id
      simpa using (hmul.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact Set.mem_compl_singleton_iff.mpr (mul_ne_zero hlam0 (Set.mem_compl_singleton_iff.mp hr))
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Spherical Riccati ODE
    intro r hsin
    have hlin : HasDerivAt (fun t : ℝ => lam * t) lam r := by
      simpa using (hasDerivAt_id r).const_mul lam
    have hnum := (hlin.cos).const_mul lam
    have hden := hlin.sin
    have hq := hnum.div hden hsin
    have hval : (lam * (-Real.sin (lam * r) * lam) * Real.sin (lam * r) -
        lam * Real.cos (lam * r) * (Real.cos (lam * r) * lam)) / Real.sin (lam * r) ^ 2 =
        -(sPos r ^ 2) - lam ^ 2 := by
      simp only [sPos]
      have hsc := Real.sin_sq_add_cos_sq (lam * r)
      field_simp [hsin]
      nlinarith [hsc]
    exact hval ▸ hq
  · -- Spherical r^3 asymptotic limit
    have hsin_div : Filter.Tendsto (fun t : ℝ => Real.sin t / t)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      have hd := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)
      simpa [Real.sin_zero, Real.cos_zero, smul_eq_mul, div_eq_inv_mul] using hd
    have hsin_ratio : Filter.Tendsto (fun t : ℝ => t / Real.sin t)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      simpa [inv_div] using hsin_div.inv₀ one_ne_zero
    have hsin_ev : ∀ᶠ r in nhdsWithin 0 {(0 : ℝ)}ᶜ, Real.sin (lam * r) ≠ 0 := by
      have hne_div : ∀ᶠ r in nhdsWithin 0 {(0 : ℝ)}ᶜ, Real.sin (lam * r) / (lam * r) ≠ 0 :=
        (hsin_div.comp hscale).eventually_ne one_ne_zero
      filter_upwards [hne_div] with r hr
      exact left_ne_zero_of_mul (by rwa [← div_eq_mul_inv])
    have hcomb_t : Filter.Tendsto
        (fun t : ℝ => lam ^ 4 / 3 *
          ((3 * t * Real.cos t - (3 - t ^ 2) * Real.sin t) / t ^ 5) * (t / Real.sin t))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (lam ^ 4 / 3 * (-(1 / 15 : ℝ)) * 1)) :=
      ((trig_num_tendsto.const_mul (lam ^ 4 / 3)).mul hsin_ratio)
    have hlim_val : lam ^ 4 / 3 * (-(1 / 15 : ℝ)) * 1 = -(lam ^ 4 / 45) := by ring
    rw [hlim_val] at hcomb_t
    refine (hcomb_t.comp hscale).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hsin_ev] with r hr hsin_ne
    have hr0 : r ≠ 0 := Set.mem_compl_singleton_iff.mp hr
    dsimp only [Function.comp_apply, sPos]
    field_simp [hr0, hlam0, hsin_ne]
  · -- Hyperbolic Riccati ODE
    intro r hr
    have hden_ne : Real.exp (lam * r) - Real.exp (-(lam * r)) ≠ 0 := by
      intro h0
      have heq : Real.exp (lam * r) = Real.exp (-(lam * r)) := sub_eq_zero.mp h0
      have hinj := Real.exp_injective heq
      have : lam * r = 0 := by linarith
      exact hr ((mul_eq_zero.mp this).resolve_left hlam0)
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (lam * t)) (Real.exp (lam * r) * lam) r := by
      have hlin : HasDerivAt (fun t : ℝ => lam * t) lam r := by
        simpa using (hasDerivAt_id r).const_mul lam
      exact hlin.exp
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(lam * t))) (Real.exp (-(lam * r)) * (-lam)) r := by
      have hlin : HasDerivAt (fun t : ℝ => -(lam * t)) (-lam) r := by
        simpa [neg_mul] using (hasDerivAt_id r).const_mul (-lam)
      exact hlin.exp
    have hq := ((h1.add h2).const_mul lam).div (h1.sub h2) hden_ne
    have hprod : Real.exp (lam * r) * Real.exp (-(lam * r)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hval : (lam * (Real.exp (lam * r) * lam + Real.exp (-(lam * r)) * -lam) *
        (Real.exp (lam * r) - Real.exp (-(lam * r))) -
        lam * (Real.exp (lam * r) + Real.exp (-(lam * r))) *
        (Real.exp (lam * r) * lam - Real.exp (-(lam * r)) * -lam)) /
        (Real.exp (lam * r) - Real.exp (-(lam * r))) ^ 2 = -(sNeg r ^ 2) + lam ^ 2 := by
      simp only [sNeg]
      field_simp [hden_ne]
      ring
    exact hval ▸ hq
  · -- Hyperbolic r^3 asymptotic limit
    have hsh_ratio : Filter.Tendsto (fun t : ℝ => t / (Real.exp t - Real.exp (-t)))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (1 / 2 : ℝ)) := by
      have hd0 : HasDerivAt (fun s : ℝ => Real.exp s - Real.exp (-s)) 2 0 := by
        have h1 := Real.hasDerivAt_exp 0
        have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-0)) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
        have hval : Real.exp 0 - -Real.exp (-0) = 2 := by simp; norm_num
        exact hval ▸ h1.sub h2
      have h1 : Filter.Tendsto (fun t : ℝ => (Real.exp t - Real.exp (-t)) / t)
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 2) := by
        have hd := hasDerivAt_iff_tendsto_slope_zero.mp hd0
        simpa [smul_eq_mul, div_eq_inv_mul] using hd
      simpa [inv_div, one_div] using h1.inv₀ (by norm_num : (2 : ℝ) ≠ 0)
    have hcomb_t : Filter.Tendsto
        (fun t : ℝ => lam ^ 4 / 3 *
          ((3 * t * (Real.exp t + Real.exp (-t)) -
            (3 + t ^ 2) * (Real.exp t - Real.exp (-t))) / t ^ 5) *
          (t / (Real.exp t - Real.exp (-t))))
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (lam ^ 4 / 3 * (-(2 / 15 : ℝ)) * (1 / 2 : ℝ))) :=
      ((hyp_num_tendsto.const_mul (lam ^ 4 / 3)).mul hsh_ratio)
    have hlim_val : lam ^ 4 / 3 * (-(2 / 15 : ℝ)) * (1 / 2 : ℝ) = -(lam ^ 4 / 45) := by ring
    rw [hlim_val] at hcomb_t
    refine (hcomb_t.comp hscale).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr0 : r ≠ 0 := Set.mem_compl_singleton_iff.mp hr
    have hden_ne : Real.exp (lam * r) - Real.exp (-(lam * r)) ≠ 0 := by
      intro h0
      have hinj := Real.exp_injective (sub_eq_zero.mp h0)
      have : lam * r = 0 := by linarith
      exact hr0 ((mul_eq_zero.mp this).resolve_left hlam0)
    dsimp only [Function.comp_apply, sNeg]
    field_simp [hr0, hlam0, hden_ne]

end OMA.S_mo_421716

theorem OMA.solution : type_of% @OMA.S_mo_421716.main :=
  ⟨OMA.S_mo_421716.part1_riccati_coeffs,
   OMA.S_mo_421716.part2_riccati_residual,
   OMA.S_mo_421716.part3_general_recursion,
   OMA.S_mo_421716.part4_space_forms⟩
