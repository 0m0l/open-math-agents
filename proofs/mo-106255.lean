import OMAStatements.S_mo_106255

namespace OMA.Mo106255Proof

open MeasureTheory Finset

/-- Convexity inequality for `t ↦ t ^ q` when `q > 1` on `[0, ∞)`. -/
private lemma rpow_convex_ineq {q x y : ℝ} (hq : 1 < q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ q + q * x ^ (q - 1) * (y - x) ≤ y ^ q := by
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [Real.zero_rpow hq0.ne', Real.zero_rpow hq1.ne', Real.rpow_nonneg hy]
  · rcases lt_trichotomy y x with hyx | rfl | hxy
    · have hcont : ContinuousOn (fun t : ℝ => t ^ q) (Set.Icc y x) :=
        (continuous_id.rpow_const fun _ => Or.inr hq0.le).continuousOn
      have hderiv : ∀ t ∈ Set.Ioo y x, HasDerivAt (fun t : ℝ => t ^ q) (q * t ^ (q - 1)) t := by
        intro t ht
        exact Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt hy ht.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ q) _ hyx hcont hderiv
      have hc0 : 0 ≤ c := le_trans hy hc.1.le
      have hpow : c ^ (q - 1) ≤ x ^ (q - 1) := Real.rpow_le_rpow hc0 hc.2.le hq1.le
      have hmul : q * c ^ (q - 1) * (x - y) ≤ q * x ^ (q - 1) * (x - y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hq0.le) (sub_nonneg.mpr hyx.le)
      have hsub : q * c ^ (q - 1) * (x - y) = x ^ q - y ^ q := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hyx.ne')]
      linarith
    · simp
    · have hcont : ContinuousOn (fun t : ℝ => t ^ q) (Set.Icc x y) :=
        (continuous_id.rpow_const fun _ => Or.inr hq0.le).continuousOn
      have hderiv : ∀ t ∈ Set.Ioo x y, HasDerivAt (fun t : ℝ => t ^ q) (q * t ^ (q - 1)) t := by
        intro t ht
        exact Real.hasDerivAt_rpow_const (Or.inl (lt_trans hx_pos ht.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ q) _ hxy hcont hderiv
      have hpow : x ^ (q - 1) ≤ c ^ (q - 1) := Real.rpow_le_rpow hx hc.1.le hq1.le
      have hmul : q * x ^ (q - 1) * (y - x) ≤ q * c ^ (q - 1) * (y - x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hq0.le) (sub_nonneg.mpr hxy.le)
      have hsub : q * c ^ (q - 1) * (y - x) = y ^ q - x ^ q := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hxy.ne')]
      linarith

/-- Explicit antiderivative of `s ↦ (1 - (s / X) ^ ε) ^ 2`. -/
private noncomputable def antideriv (ε X s : ℝ) : ℝ :=
  s - (2 / (ε + 1)) * X ^ (-ε) * s ^ (ε + 1) +
    (1 / (2 * ε + 1)) * X ^ (-(2 * ε)) * s ^ (2 * ε + 1)

private lemma antideriv_zero {ε X : ℝ} (hε : 0 < ε) : antideriv ε X 0 = 0 := by
  unfold antideriv
  have h1 : ε + 1 ≠ 0 := by linarith
  have h2 : 2 * ε + 1 ≠ 0 := by linarith
  simp [Real.zero_rpow h1, Real.zero_rpow h2]

private lemma antideriv_self {ε X : ℝ} (hε : 0 < ε) (hX : 0 < X) :
    antideriv ε X X = (2 * ε ^ 2 / ((ε + 1) * (2 * ε + 1))) * X := by
  unfold antideriv
  have h1 : X ^ (-ε) * X ^ (ε + 1) = X := by
    rw [← Real.rpow_add hX]
    have : -ε + (ε + 1) = 1 := by ring
    rw [this, Real.rpow_one]
  have h2 : X ^ (-(2 * ε)) * X ^ (2 * ε + 1) = X := by
    rw [← Real.rpow_add hX]
    have : -(2 * ε) + (2 * ε + 1) = 1 := by ring
    rw [this, Real.rpow_one]
  have h3 : (2 / (ε + 1)) * X ^ (-ε) * X ^ (ε + 1) = (2 / (ε + 1)) * X := by
    rw [mul_assoc, h1]
  have h4 : (1 / (2 * ε + 1)) * X ^ (-(2 * ε)) * X ^ (2 * ε + 1) = (1 / (2 * ε + 1)) * X := by
    rw [mul_assoc, h2]
  rw [h3, h4]
  have he1 : ε + 1 ≠ 0 := by linarith
  have he2 : 2 * ε + 1 ≠ 0 := by linarith
  field_simp
  ring

private lemma hasDerivAt_antideriv {ε X s : ℝ} (hε : 0 < ε) (hX : 0 < X) (hs : 0 < s) :
    HasDerivAt (antideriv ε X) ((1 - (s / X) ^ ε) ^ 2) s := by
  unfold antideriv
  have hd1 : HasDerivAt (fun t : ℝ => t) 1 s := hasDerivAt_id s
  have hd2 : HasDerivAt (fun t : ℝ => t ^ (ε + 1)) ((ε + 1) * s ^ ((ε + 1) - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  have hd3 : HasDerivAt (fun t : ℝ => t ^ (2 * ε + 1)) ((2 * ε + 1) * s ^ ((2 * ε + 1) - 1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.ne')
  have hd2' : HasDerivAt (fun t : ℝ => (2 / (ε + 1)) * X ^ (-ε) * t ^ (ε + 1))
      ((2 / (ε + 1)) * X ^ (-ε) * ((ε + 1) * s ^ ((ε + 1) - 1))) s :=
    hd2.const_mul _
  have hd3' : HasDerivAt (fun t : ℝ => (1 / (2 * ε + 1)) * X ^ (-(2 * ε)) * t ^ (2 * ε + 1))
      ((1 / (2 * ε + 1)) * X ^ (-(2 * ε)) * ((2 * ε + 1) * s ^ ((2 * ε + 1) - 1))) s :=
    hd3.const_mul _
  refine ((hd1.sub hd2').add hd3').congr_deriv ?_
  have he1 : ε + 1 ≠ 0 := by linarith
  have he2 : 2 * ε + 1 ≠ 0 := by linarith
  have hs1 : (ε + 1) - 1 = ε := by ring
  have hs2 : (2 * ε + 1) - 1 = 2 * ε := by ring
  rw [hs1, hs2]
  have hdiv1 : X ^ (-ε) * s ^ ε = (s / X) ^ ε := by
    rw [Real.div_rpow hs.le hX.le, Real.rpow_neg hX.le, div_eq_mul_inv, mul_comm]
  have hdiv2 : X ^ (-(2 * ε)) * s ^ (2 * ε) = ((s / X) ^ ε) ^ 2 := by
    rw [Real.div_rpow hs.le hX.le, Real.rpow_neg hX.le, div_eq_mul_inv, mul_comm]
    rw [show 2 * ε = ε * 2 by ring, Real.rpow_mul hs.le, Real.rpow_mul hX.le]
    rw [Real.rpow_two, Real.rpow_two]
    ring
  calc
    1 - (2 / (ε + 1)) * X ^ (-ε) * ((ε + 1) * s ^ ε) +
          (1 / (2 * ε + 1)) * X ^ (-(2 * ε)) * ((2 * ε + 1) * s ^ (2 * ε))
        = 1 - 2 * (X ^ (-ε) * s ^ ε) + (X ^ (-(2 * ε)) * s ^ (2 * ε)) := by
          field_simp
    _ = 1 - 2 * (s / X) ^ ε + ((s / X) ^ ε) ^ 2 := by rw [hdiv1, hdiv2]
    _ = (1 - (s / X) ^ ε) ^ 2 := by ring

/-- Lower Riemann step bound via MVT on `antideriv`. -/
private lemma antideriv_step_le {ε X a b : ℝ} (hε : 0 < ε) (hX : 0 < X)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbX : b ≤ X) :
    (1 - (b / X) ^ ε) ^ 2 * (b - a) ≤ antideriv ε X b - antideriv ε X a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn (antideriv ε X) (Set.Icc a b) := by
      unfold antideriv
      have hc1 : Continuous (fun t : ℝ => t ^ (ε + 1)) :=
        continuous_id.rpow_const fun _ => Or.inr (by linarith)
      have hc2 : Continuous (fun t : ℝ => t ^ (2 * ε + 1)) :=
        continuous_id.rpow_const fun _ => Or.inr (by linarith)
      exact ((continuous_id.sub (continuous_const.mul hc1)).add
        (continuous_const.mul hc2)).continuousOn
    have hderiv : ∀ s ∈ Set.Ioo a b, HasDerivAt (antideriv ε X) ((1 - (s / X) ^ ε) ^ 2) s :=
      fun s hs => hasDerivAt_antideriv hε hX (lt_of_le_of_lt ha hs.1)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (antideriv ε X) _ hlt hcont hderiv
    have hc_pos : 0 < c := lt_of_le_of_lt ha hc.1
    have hc_le : (c / X) ^ ε ≤ (b / X) ^ ε :=
      Real.rpow_le_rpow (div_nonneg hc_pos.le hX.le) (div_le_div_of_nonneg_right hc.2.le hX.le) hε.le
    have hb_le_one : (b / X) ^ ε ≤ 1 := by
      calc (b / X) ^ ε ≤ 1 ^ ε :=
            Real.rpow_le_rpow (div_nonneg (le_trans ha hab) hX.le)
              ((div_le_one hX).mpr hbX) hε.le
        _ = 1 := Real.one_rpow ε
    have h1 : 0 ≤ 1 - (b / X) ^ ε := sub_nonneg.mpr hb_le_one
    have h2 : 1 - (b / X) ^ ε ≤ 1 - (c / X) ^ ε := by linarith
    have hsq : (1 - (b / X) ^ ε) ^ 2 ≤ (1 - (c / X) ^ ε) ^ 2 := by nlinarith
    have hba : 0 < b - a := sub_pos.mpr hlt
    calc
      (1 - (b / X) ^ ε) ^ 2 * (b - a) ≤ (1 - (c / X) ^ ε) ^ 2 * (b - a) :=
        mul_le_mul_of_nonneg_right hsq hba.le
      _ = antideriv ε X b - antideriv ε X a := by
        rw [hslope, div_mul_cancel₀ _ hba.ne']

/-- Partial sum of squares up to index `m` (strictly below `m`). -/
private def partialSq {n : ℕ} (A : Fin n → ℝ) (m : ℕ) : ℝ :=
  ∑ j : Fin n with j.val < m, (A j) ^ 2

private lemma partialSq_zero {n : ℕ} (A : Fin n → ℝ) : partialSq A 0 = 0 := by
  simp [partialSq]

private lemma partialSq_self {n : ℕ} (A : Fin n → ℝ) :
    partialSq A n = ∑ j : Fin n, (A j) ^ 2 := by
  unfold partialSq
  congr 1
  ext j
  simp

private lemma partialSq_succ {n : ℕ} (A : Fin n → ℝ) (k : Fin n) :
    partialSq A (k.val + 1) = partialSq A k.val + (A k) ^ 2 := by
  unfold partialSq
  have hfilter : Finset.filter (fun j : Fin n => j.val < k.val + 1) Finset.univ =
      insert k (Finset.filter (fun j : Fin n => j.val < k.val) Finset.univ) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl (Fin.ext heq)
    · rintro (rfl | hlt)
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt hlt
  have hnotmem : k ∉ Finset.filter (fun j : Fin n => j.val < k.val) Finset.univ := by
    simp
  rw [hfilter, Finset.sum_insert hnotmem, add_comm]

private lemma partialSq_nonneg {n : ℕ} (A : Fin n → ℝ) (m : ℕ) : 0 ≤ partialSq A m := by
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma partialSq_le_total {n : ℕ} (A : Fin n → ℝ) (m : ℕ) :
    partialSq A m ≤ ∑ j : Fin n, (A j) ^ 2 := by
  unfold partialSq
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

/-- Pointwise Stein inequality with explicit martingale difference term. -/
private lemma pointwise_stein_ineq {n : ℕ} {q : ℝ} (hq : 1 < q) (A h : Fin n → ℝ) :
    (1 - 2 * (q - 1) ^ 2 / (2 * q - 1)) * (∑ k : Fin n, (A k) ^ 2) ^ q +
      2 * q * ∑ k : Fin n, (partialSq A (k.val + 1)) ^ (q - 1) * A k * h k ≤
      (∑ k : Fin n, (A k + h k) ^ 2) ^ q := by
  set X : ℝ := ∑ k : Fin n, (A k) ^ 2
  set Y : ℝ := ∑ k : Fin n, (A k + h k) ^ 2
  set ε : ℝ := q - 1
  have hε : 0 < ε := by linarith
  have hq0 : 0 < q := by linarith
  have hX_nonneg : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY_nonneg : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hX_nonneg with hX0 | hX_pos
  · have hA0 : ∀ k : Fin n, A k = 0 := by
      intro k
      have hk : (A k) ^ 2 ≤ X :=
        Finset.single_le_sum (f := fun j : Fin n => (A j) ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ k)
      have hsq : (A k) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsq
    have hsum0 : ∑ k : Fin n, (partialSq A (k.val + 1)) ^ ε * A k * h k = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      simp [hA0 k]
    rw [← hX0, Real.zero_rpow hq0.ne', hsum0]
    simp [Real.rpow_nonneg hY_nonneg]
  · have hconv : X ^ q + q * X ^ ε * (Y - X) ≤ Y ^ q :=
      rpow_convex_ineq hq hX_nonneg hY_nonneg
    have hYX : Y - X = ∑ k : Fin n, (2 * A k * h k + (h k) ^ 2) := by
      simp only [Y, X, ← Finset.sum_sub_distrib]
      congr 1
      ext k
      ring
    have hXeps_pos : 0 < X ^ ε := Real.rpow_pos_of_pos hX_pos ε
    -- Complete the square for each coordinate k
    have hterm : ∀ k : Fin n,
        2 * (partialSq A (k.val + 1)) ^ ε * A k * h k -
          X ^ ε * (1 - (partialSq A (k.val + 1) / X) ^ ε) ^ 2 * (A k) ^ 2 ≤
        X ^ ε * (2 * A k * h k + (h k) ^ 2) := by
      intro k
      set S := partialSq A (k.val + 1)
      have hS_nonneg : 0 ≤ S := partialSq_nonneg A _
      have hratio : X ^ ε * (1 - (S / X) ^ ε) = X ^ ε - S ^ ε := by
        rw [Real.div_rpow hS_nonneg hX_pos.le, mul_sub, mul_one, mul_div_cancel₀ _ hXeps_pos.ne']
      have hsq_nonneg : 0 ≤ (X ^ ε * h k + (X ^ ε - S ^ ε) * A k) ^ 2 / X ^ ε :=
        div_nonneg (sq_nonneg _) hXeps_pos.le
      have hexp :
          X ^ ε * (2 * A k * h k + (h k) ^ 2) -
            (2 * S ^ ε * A k * h k - X ^ ε * (1 - (S / X) ^ ε) ^ 2 * (A k) ^ 2) =
          (X ^ ε * h k + (X ^ ε - S ^ ε) * A k) ^ 2 / X ^ ε := by
        have h1 : X ^ ε * (1 - (S / X) ^ ε) ^ 2 = (X ^ ε - S ^ ε) ^ 2 / X ^ ε := by
          rw [← hratio]
          field_simp [hXeps_pos.ne']
        rw [h1]
        field_simp [hXeps_pos.ne']
        ring
      linarith
    have hsum_term :
        ∑ k : Fin n,
          (2 * (partialSq A (k.val + 1)) ^ ε * A k * h k -
            X ^ ε * (1 - (partialSq A (k.val + 1) / X) ^ ε) ^ 2 * (A k) ^ 2) ≤
        X ^ ε * (Y - X) := by
      rw [hYX, Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => hterm k
    -- Bound the telescoping sum via antideriv
    have htelesc :
        ∑ k : Fin n, (1 - (partialSq A (k.val + 1) / X) ^ ε) ^ 2 * (A k) ^ 2 ≤
          antideriv ε X X - antideriv ε X 0 := by
      have hstep : ∀ k : Fin n,
          (1 - (partialSq A (k.val + 1) / X) ^ ε) ^ 2 * (A k) ^ 2 ≤
            antideriv ε X (partialSq A (k.val + 1)) - antideriv ε X (partialSq A k.val) := by
        intro k
        have hdiff : (A k) ^ 2 = partialSq A (k.val + 1) - partialSq A k.val := by
          linarith [partialSq_succ A k]
        rw [hdiff]
        exact antideriv_step_le hε hX_pos (partialSq_nonneg A k.val)
          (by linarith [partialSq_succ A k, sq_nonneg (A k)]) (partialSq_le_total A _)
      have hsum_le := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hstep k
      have htel :
          ∑ k : Fin n, (antideriv ε X (partialSq A (k.val + 1)) - antideriv ε X (partialSq A k.val)) =
            antideriv ε X (partialSq A n) - antideriv ε X (partialSq A 0) := by
        rw [Fin.sum_univ_eq_sum_range (fun i => antideriv ε X (partialSq A (i + 1)) - antideriv ε X (partialSq A i)) n]
        exact Finset.sum_range_sub (fun i => antideriv ε X (partialSq A i)) n
      rw [htel, partialSq_self, partialSq_zero] at hsum_le
      exact hsum_le
    rw [antideriv_self hε hX_pos, antideriv_zero hε, sub_zero] at htelesc
    have hcoeff :
        q * (X ^ ε * ((2 * ε ^ 2 / ((ε + 1) * (2 * ε + 1))) * X)) =
          (2 * (q - 1) ^ 2 / (2 * q - 1)) * X ^ q := by
      have hXq : X ^ ε * X = X ^ q := by
        conv_lhs => rhs; rw [← Real.rpow_one X]
        rw [← Real.rpow_add hX_pos]
        congr 1
        ring
      have hq_eq : ε + 1 = q := by ring
      have h2q_eq : 2 * ε + 1 = 2 * q - 1 := by ring
      rw [hq_eq, h2q_eq]
      have hq_ne : q ≠ 0 := hq0.ne'
      have h2q_ne : 2 * q - 1 ≠ 0 := by linarith
      calc
        q * (X ^ ε * (2 * ε ^ 2 / (q * (2 * q - 1)) * X))
            = (q * (2 * ε ^ 2 / (q * (2 * q - 1)))) * (X ^ ε * X) := by ring
        _ = (2 * (q - 1) ^ 2 / (2 * q - 1)) * X ^ q := by
            rw [hXq]
            congr 1
            change q * (2 * (q - 1) ^ 2 / (q * (2 * q - 1))) = 2 * (q - 1) ^ 2 / (2 * q - 1)
            field_simp
    have hsum_split :
        ∑ k : Fin n,
          (2 * (partialSq A (k.val + 1)) ^ ε * A k * h k -
            X ^ ε * (1 - (partialSq A (k.val + 1) / X) ^ ε) ^ 2 * (A k) ^ 2) =
        2 * ∑ k : Fin n, (partialSq A (k.val + 1)) ^ ε * A k * h k -
          X ^ ε * ∑ k : Fin n, (1 - (partialSq A (k.val + 1) / X) ^ ε) ^ 2 * (A k) ^ 2 := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · congr 1; ext k; ring
      · congr 1; ext k; ring
    rw [hsum_split] at hsum_term
    have hmul_tel :
        X ^ ε * ∑ k : Fin n, (1 - (partialSq A (k.val + 1) / X) ^ ε) ^ 2 * (A k) ^ 2 ≤
          X ^ ε * ((2 * ε ^ 2 / ((ε + 1) * (2 * ε + 1))) * X) :=
      mul_le_mul_of_nonneg_left htelesc hXeps_pos.le
    have hq_step :
        q * (2 * ∑ k : Fin n, (partialSq A (k.val + 1)) ^ ε * A k * h k -
          X ^ ε * ((2 * ε ^ 2 / ((ε + 1) * (2 * ε + 1))) * X)) ≤
        q * (X ^ ε * (Y - X)) := by
      apply mul_le_mul_of_nonneg_left _ hq0.le
      linarith
    calc
      (1 - 2 * (q - 1) ^ 2 / (2 * q - 1)) * X ^ q +
          2 * q * ∑ k : Fin n, (partialSq A (k.val + 1)) ^ ε * A k * h k
          = X ^ q + q * (2 * ∑ k : Fin n, (partialSq A (k.val + 1)) ^ ε * A k * h k -
              X ^ ε * ((2 * ε ^ 2 / ((ε + 1) * (2 * ε + 1))) * X)) := by
            rw [mul_sub, hcoeff]
            ring
      _ ≤ X ^ q + q * (X ^ ε * (Y - X)) := by linarith
      _ = X ^ q + q * X ^ ε * (Y - X) := by ring
      _ ≤ Y ^ q := hconv

/-- Elementary bound `(∑ i, u i) ^ q ≤ n ^ q * ∑ i, (u i) ^ q` for `u i ≥ 0`, `q > 0`. -/
private lemma sum_rpow_le_card_rpow_mul_sum {n : ℕ} {q : ℝ} (hq : 0 < q)
    (u : Fin n → ℝ) (hu : ∀ i, 0 ≤ u i) :
    (∑ i : Fin n, u i) ^ q ≤ (n : ℝ) ^ q * ∑ i : Fin n, (u i) ^ q := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp [Real.zero_rpow hq.ne']
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ u hne
    have hsum_le : ∑ i : Fin n, u i ≤ (n : ℝ) * u i₀ := by
      calc ∑ i : Fin n, u i ≤ ∑ _ : Fin n, u i₀ :=
            Finset.sum_le_sum fun i _ => hi₀ i (Finset.mem_univ i)
        _ = (n : ℝ) * u i₀ := by simp
    calc
      (∑ i : Fin n, u i) ^ q ≤ ((n : ℝ) * u i₀) ^ q :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => hu i) hsum_le hq.le
      _ = (n : ℝ) ^ q * (u i₀) ^ q :=
        Real.mul_rpow (Nat.cast_nonneg n) (hu i₀)
      _ ≤ (n : ℝ) ^ q * ∑ i : Fin n, (u i) ^ q := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Nat.cast_nonneg n) q)
        exact Finset.single_le_sum (f := fun i => (u i) ^ q)
          (fun i _ => Real.rpow_nonneg (hu i) q) (Finset.mem_univ i₀)

/-- Integrability of `(∑ k, (g k ω)^2)^(p/2)` for `g k ∈ L^p`. -/
private lemma integrable_sum_sq_rpow {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} {p : ℝ} (hp : 2 < p) (g : Fin n → Ω → ℝ)
    (hg : ∀ k : Fin n, MemLp (g k) (ENNReal.ofReal p) μ) :
    Integrable (fun ω => (∑ k : Fin n, (g k ω) ^ 2) ^ (p / 2)) μ := by
  have hp0 : 0 < p := by linarith
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdom : Integrable (fun ω => (n : ℝ) ^ (p / 2) * ∑ k : Fin n, ‖g k ω‖ ^ p) μ := by
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro k _
    have hk := (hg k).integrable_norm_rpow hp_ne hp_top
    simpa [ENNReal.toReal_ofReal hp0.le] using hk
  have haesm : AEStronglyMeasurable (fun ω => (∑ k : Fin n, (g k ω) ^ 2) ^ (p / 2)) μ := by
    have hsum : AEStronglyMeasurable (fun ω => ∑ k : Fin n, (g k ω) ^ 2) μ := by
      have h := Finset.aestronglyMeasurable_sum Finset.univ fun k _ => ((hg k).aestronglyMeasurable.pow 2)
      convert h using 1
      ext ω
      simp
    exact (continuous_id.rpow_const fun _ => Or.inr (by linarith)).comp_aestronglyMeasurable hsum
  refine hdom.mono' haesm (Filter.Eventually.of_forall fun ω => ?_)
  have hnonneg : 0 ≤ (∑ k : Fin n, (g k ω) ^ 2) ^ (p / 2) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  rw [Real.norm_of_nonneg hnonneg]
  calc
    (∑ k : Fin n, (g k ω) ^ 2) ^ (p / 2)
        ≤ (n : ℝ) ^ (p / 2) * ∑ k : Fin n, ((g k ω) ^ 2) ^ (p / 2) :=
          sum_rpow_le_card_rpow_mul_sum (by linarith) (fun k => (g k ω) ^ 2) (fun _ => sq_nonneg _)
    _ = (n : ℝ) ^ (p / 2) * ∑ k : Fin n, ‖g k ω‖ ^ p := by
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [Real.norm_eq_abs, ← sq_abs (g k ω), ← Real.rpow_natCast |g k ω| 2,
            ← Real.rpow_mul (abs_nonneg _)]
        congr 1
        norm_num
        ring

/-- Orthogonality of `(partialSq A (k+1))^(p/2 - 1) * A k` against `f k - A k`. -/
private lemma condExp_term_integrable_and_zero {Ω : Type} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m)
    {n : ℕ} {p : ℝ} (hp : 2 < p) (f : Fin n → Ω → ℝ)
    (hf : ∀ k : Fin n, MemLp (f k) (ENNReal.ofReal p) μ) (k : Fin n) :
    let A : Fin n → Ω → ℝ := fun j => condExp (ℱ j) μ (f j)
    let S : Ω → ℝ := fun ω => partialSq (fun j => A j ω) (k.val + 1)
    let term : Ω → ℝ := fun ω => (S ω) ^ (p / 2 - 1) * A k ω * (f k ω - A k ω)
    Integrable term μ ∧ ∫ ω, term ω ∂μ = 0 := by
  intro A S term
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hA_lp : ∀ j : Fin n, MemLp (A j) (ENNReal.ofReal p) μ :=
    fun j => (hf j).condExp hp1
  have hfk_int : Integrable (f k) μ :=
    memLp_one_iff_integrable.mp ((hf k).mono_exponent hp1)
  have hAk_int : Integrable (A k) μ :=
    memLp_one_iff_integrable.mp ((hA_lp k).mono_exponent hp1)
  set g : Ω → ℝ := fun ω => (S ω) ^ (p / 2 - 1) * A k ω
  -- StronglyMeasurable[ℱ k] of g
  have hS_meas : StronglyMeasurable[ℱ k] S := by
    have hsub : ∀ j : Fin n, j.val < k.val + 1 → StronglyMeasurable[ℱ k] (fun ω => (A j ω) ^ 2) := by
      intro j hj
      have hjk : (j : ℕ) ≤ (k : ℕ) := Nat.lt_succ_iff.mp hj
      have hAj : StronglyMeasurable[ℱ j] (A j) := stronglyMeasurable_condExp
      exact (hAj.mono (ℱ.mono hjk)).pow 2
    have hsum_meas : StronglyMeasurable[ℱ k]
        (∑ j ∈ Finset.filter (fun j : Fin n => j.val < k.val + 1) Finset.univ, fun ω => (A j ω) ^ 2) :=
      Finset.stronglyMeasurable_sum _ fun j hj => hsub j (Finset.mem_filter.mp hj).2
    convert hsum_meas using 1
    ext ω
    simp [S, partialSq]
  have hAk_meas : StronglyMeasurable[ℱ k] (A k) := stronglyMeasurable_condExp
  have hg_meas : StronglyMeasurable[ℱ k] g :=
    ((continuous_id.rpow_const fun _ => Or.inr (by linarith)).comp_stronglyMeasurable hS_meas).mul hAk_meas
  have hg_aemeas : AEStronglyMeasurable g μ := (hg_meas.mono (ℱ.le k)).aestronglyMeasurable
  -- Integrability of g * u for any u ∈ L^p via weighted AM-GM
  have hg_mul_int : ∀ u : Ω → ℝ, MemLp u (ENNReal.ofReal p) μ → Integrable (fun ω => g ω * u ω) μ := by
    intro u hu
    have hX_int : Integrable (fun ω => (∑ j : Fin n, (A j ω) ^ 2) ^ (p / 2)) μ :=
      integrable_sum_sq_rpow μ hp A hA_lp
    have hu_int : Integrable (fun ω => ‖u ω‖ ^ p) μ := by
      have := hu.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      simpa [ENNReal.toReal_ofReal hp0.le] using this
    have hdom : Integrable (fun ω =>
        ((p - 1) / p) * (∑ j : Fin n, (A j ω) ^ 2) ^ (p / 2) + (1 / p) * ‖u ω‖ ^ p) μ :=
      (hX_int.const_mul _).add (hu_int.const_mul _)
    refine hdom.mono' (hg_aemeas.mul hu.aestronglyMeasurable) (Filter.Eventually.of_forall fun ω => ?_)
    have hS_nn : 0 ≤ S ω := partialSq_nonneg _ _
    have hAk_sq_le : (A k ω) ^ 2 ≤ S ω := by
      have := partialSq_succ (fun j => A j ω) k
      have hprev := partialSq_nonneg (fun j => A j ω) k.val
      linarith
    have hAk_abs_le : |A k ω| ≤ (S ω) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hAk_sq_le
    have hg_bound : |g ω| ≤ (S ω) ^ ((p - 1) / 2) := by
      simp only [g, abs_mul]
      rw [abs_of_nonneg (Real.rpow_nonneg hS_nn _)]
      rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
      · have hA0 : A k ω = 0 := by
          have : (A k ω) ^ 2 ≤ 0 := by linarith
          exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
        rw [← hS0, hA0, abs_zero, mul_zero, Real.zero_rpow (by linarith)]
      · calc
          (S ω) ^ (p / 2 - 1) * |A k ω|
              ≤ (S ω) ^ (p / 2 - 1) * (S ω) ^ (1 / 2 : ℝ) :=
                mul_le_mul_of_nonneg_left hAk_abs_le (Real.rpow_nonneg hS_nn _)
          _ = (S ω) ^ ((p - 1) / 2) := by
                rw [← Real.rpow_add hS_pos]
                congr 1; ring
    have hw1 : 0 ≤ (p - 1) / p := div_nonneg (by linarith) hp0.le
    have hw2 : 0 ≤ 1 / p := div_nonneg zero_le_one hp0.le
    have hw12 : (p - 1) / p + 1 / p = 1 := by field_simp; ring
    have hS_le_X : S ω ≤ ∑ j : Fin n, (A j ω) ^ 2 := partialSq_le_total _ _
    have hSp_le : (S ω) ^ (p / 2) ≤ (∑ j : Fin n, (A j ω) ^ 2) ^ (p / 2) :=
      Real.rpow_le_rpow hS_nn hS_le_X (by linarith)
    have hAMGM := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (Real.rpow_nonneg hS_nn (p / 2)) (Real.rpow_nonneg (norm_nonneg (u ω)) p) hw12
    have hpow1 : ((S ω) ^ (p / 2)) ^ ((p - 1) / p) = (S ω) ^ ((p - 1) / 2) := by
      rw [← Real.rpow_mul hS_nn]
      congr 1; field_simp
    have hpow2 : (‖u ω‖ ^ p) ^ (1 / p) = ‖u ω‖ := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
    rw [hpow1, hpow2] at hAMGM
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (u ω)]
    calc
      |g ω| * ‖u ω‖ ≤ (S ω) ^ ((p - 1) / 2) * ‖u ω‖ :=
        mul_le_mul_of_nonneg_right hg_bound (norm_nonneg _)
      _ ≤ (p - 1) / p * (S ω) ^ (p / 2) + 1 / p * ‖u ω‖ ^ p := hAMGM
      _ ≤ (p - 1) / p * (∑ j : Fin n, (A j ω) ^ 2) ^ (p / 2) + 1 / p * ‖u ω‖ ^ p := by
        gcongr
  have hgf_int : Integrable (fun ω => g ω * f k ω) μ := hg_mul_int (f k) (hf k)
  have hgA_int : Integrable (fun ω => g ω * A k ω) μ := hg_mul_int (A k) (hA_lp k)
  have hterm_eq : term = fun ω => g ω * f k ω - g ω * A k ω := by
    ext ω; simp only [term, g]; ring
  refine ⟨?_, ?_⟩
  · rw [hterm_eq]; exact hgf_int.sub hgA_int
  · rw [hterm_eq, integral_sub hgf_int hgA_int]
    have hce : condExp (ℱ k) μ (fun ω => g ω * f k ω) =ᵐ[μ] fun ω => g ω * A k ω :=
      condExp_mul_of_stronglyMeasurable_left hg_meas hgf_int hfk_int
    have hint_ce : ∫ ω, condExp (ℱ k) μ (fun ω => g ω * f k ω) ω ∂μ = ∫ ω, g ω * f k ω ∂μ :=
      integral_condExp (ℱ.le k)
    have hint_eq : ∫ ω, g ω * A k ω ∂μ = ∫ ω, g ω * f k ω ∂μ := by
      rw [← integral_congr_ae hce, hint_ce]
    linarith

/-- Explicit quadratic-in-`(p - 2)` upper bound for `IsSteinConstant p` when `2 < p < 3`. -/
private lemma isSteinConstant_explicit {p : ℝ} (hp2 : 2 < p) (hp3 : p < 3) :
    OMA.S_mo_106255.IsSteinConstant p
      ((1 - (p - 2) ^ 2 / (2 * (p - 1))) ^ (-(1 / p))) := by
  set c : ℝ := 1 - (p - 2) ^ 2 / (2 * (p - 1))
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hc_pos : 0 < c := by
    have hnum : (p - 2) ^ 2 < 2 * (p - 1) := by nlinarith
    have hdiv : (p - 2) ^ 2 / (2 * (p - 1)) < 1 := (div_lt_one (by linarith)).mpr hnum
    linarith
  set γ : ℝ := c ^ (-(1 / p))
  have hγ_nonneg : 0 ≤ γ := Real.rpow_nonneg hc_pos.le _
  refine ⟨hγ_nonneg, ?_⟩
  intro Ω m μ _ ℱ n f hf
  set q : ℝ := p / 2
  have hq : 1 < q := by dsimp only [q]; linarith
  have hp1_enn : (1 : ENNReal) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  set A : Fin n → Ω → ℝ := fun k => condExp (ℱ k) μ (f k)
  have hA_lp : ∀ k : Fin n, MemLp (A k) (ENNReal.ofReal p) μ :=
    fun k => (hf k).condExp hp1_enn
  set X : Ω → ℝ := fun ω => ∑ k : Fin n, (A k ω) ^ 2
  set Y : Ω → ℝ := fun ω => ∑ k : Fin n, (f k ω) ^ 2
  have hX_int : Integrable (fun ω => (X ω) ^ q) μ := integrable_sum_sq_rpow μ hp2 A hA_lp
  have hY_int : Integrable (fun ω => (Y ω) ^ q) μ := integrable_sum_sq_rpow μ hp2 f hf
  have hterms : ∀ k : Fin n,
      Integrable (fun ω => (partialSq (fun j => A j ω) (k.val + 1)) ^ (q - 1) * A k ω * (f k ω - A k ω)) μ ∧
      ∫ ω, (partialSq (fun j => A j ω) (k.val + 1)) ^ (q - 1) * A k ω * (f k ω - A k ω) ∂μ = 0 :=
    fun k => condExp_term_integrable_and_zero μ ℱ hp2 f hf k
  have hc_eq : 1 - 2 * (q - 1) ^ 2 / (2 * q - 1) = c := by
    simp only [c, q]
    have h1 : 2 * (p / 2) - 1 = p - 1 := by ring
    rw [h1]
    field_simp [hp1.ne']
  have hlhs_int : Integrable (fun ω =>
      c * (X ω) ^ q + 2 * q * ∑ k : Fin n,
        (partialSq (fun j => A j ω) (k.val + 1)) ^ (q - 1) * A k ω * (f k ω - A k ω)) μ := by
    refine (hX_int.const_mul c).add ((integrable_finsetSum Finset.univ fun k _ => (hterms k).1).const_mul (2 * q))
  have hpw : ∀ ω,
      c * (X ω) ^ q + 2 * q * ∑ k : Fin n,
        (partialSq (fun j => A j ω) (k.val + 1)) ^ (q - 1) * A k ω * (f k ω - A k ω) ≤
      (Y ω) ^ q := by
    intro ω
    have := pointwise_stein_ineq hq (fun k => A k ω) (fun k => f k ω - A k ω)
    rw [hc_eq] at this
    simpa [X, Y] using this
  have hint_le : c * ∫ ω, (X ω) ^ q ∂μ ≤ ∫ ω, (Y ω) ^ q ∂μ := by
    have h1 := integral_mono hlhs_int hY_int hpw
    rw [integral_add (hX_int.const_mul c)
          ((integrable_finsetSum Finset.univ fun k _ => (hterms k).1).const_mul (2 * q)),
        integral_const_mul, integral_const_mul,
        integral_finsetSum Finset.univ fun k _ => (hterms k).1] at h1
    have hzero : ∑ k : Fin n, ∫ ω,
        (partialSq (fun j => A j ω) (k.val + 1)) ^ (q - 1) * A k ω * (f k ω - A k ω) ∂μ = 0 :=
      Finset.sum_eq_zero fun k _ => (hterms k).2
    rw [hzero, mul_zero, add_zero] at h1
    exact h1
  have hγ_pow : γ ^ p = c⁻¹ := by
    simp only [γ]
    rw [← Real.rpow_mul hc_pos.le, neg_mul, one_div_mul_cancel hp0.ne', Real.rpow_neg_one]
  have hint_le' : ∫ ω, (X ω) ^ q ∂μ ≤ γ ^ p * ∫ ω, (Y ω) ^ q ∂μ := by
    rw [hγ_pow]
    have := mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hc_pos.le)
    rwa [inv_mul_cancel_left₀ hc_pos.ne'] at this
  -- Convert integral inequality to eLpNorm inequality
  have hp_ne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hp_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hel_eq : ∀ (g : Fin n → Ω → ℝ) (hg : ∀ k, MemLp (g k) (ENNReal.ofReal p) μ),
      eLpNorm (fun ω => Real.sqrt (∑ k : Fin n, (g k ω) ^ 2)) (ENNReal.ofReal p) μ =
        (ENNReal.ofReal (∫ ω, (∑ k : Fin n, (g k ω) ^ 2) ^ q ∂μ)) ^ (1 / p) := by
    intro g hg
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne hp_top, hp_toReal]
    congr 1
    have hG_int : Integrable (fun ω => (∑ k : Fin n, (g k ω) ^ 2) ^ q) μ :=
      integrable_sum_sq_rpow μ hp2 g hg
    rw [ofReal_integral_eq_lintegral_ofReal hG_int
      (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _)]
    apply lintegral_congr
    intro ω
    have hS_nn : 0 ≤ ∑ k : Fin n, (g k ω) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _), ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hp0.le]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hS_nn]
    congr 1; simp only [q]; ring
  rw [hel_eq A hA_lp, hel_eq f hf]
  have hY_int_nn : 0 ≤ ∫ ω, (Y ω) ^ q ∂μ :=
    integral_nonneg fun ω => Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
  have hofReal : ENNReal.ofReal (∫ ω, (X ω) ^ q ∂μ) ≤
      (ENNReal.ofReal γ) ^ p * ENNReal.ofReal (∫ ω, (Y ω) ^ q ∂μ) := by
    calc
      ENNReal.ofReal (∫ ω, (X ω) ^ q ∂μ)
          ≤ ENNReal.ofReal (γ ^ p * ∫ ω, (Y ω) ^ q ∂μ) := ENNReal.ofReal_le_ofReal hint_le'
      _ = ENNReal.ofReal (γ ^ p) * ENNReal.ofReal (∫ ω, (Y ω) ^ q ∂μ) :=
            ENNReal.ofReal_mul (Real.rpow_nonneg hγ_nonneg _)
      _ = (ENNReal.ofReal γ) ^ p * ENNReal.ofReal (∫ ω, (Y ω) ^ q ∂μ) := by
            rw [← ENNReal.ofReal_rpow_of_nonneg hγ_nonneg hp0.le]
  calc
    (ENNReal.ofReal (∫ ω, (X ω) ^ q ∂μ)) ^ (1 / p)
        ≤ ((ENNReal.ofReal γ) ^ p * ENNReal.ofReal (∫ ω, (Y ω) ^ q ∂μ)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hofReal (by positivity)
    _ = ((ENNReal.ofReal γ) ^ p) ^ (1 / p) * (ENNReal.ofReal (∫ ω, (Y ω) ^ q ∂μ)) ^ (1 / p) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = ENNReal.ofReal γ * (ENNReal.ofReal (∫ ω, (Y ω) ^ q ∂μ)) ^ (1 / p) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

end OMA.Mo106255Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106255.main) := by
  rintro ⟨M, hM, δ, hδ, h⟩
  set d : ℝ := min (δ / 2) (min (1 / 2) M)
  have hd_pos : 0 < d := lt_min (half_pos hδ) (lt_min (by norm_num) hM)
  have hd_lt_δ : d < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hd_le_half : d ≤ 1 / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hd_le_M : d ≤ M := le_trans (min_le_right _ _) (min_le_right _ _)
  set p : ℝ := 2 + d
  have hp2 : 2 < p := by linarith
  have hp_lt_δ : p < 2 + δ := by linarith
  have hp3 : p < 3 := by linarith
  have hlower : 1 + M * d ≤ OMA.S_mo_106255.steinConstant p := by
    simpa [p] using h p hp2 hp_lt_δ
  set c : ℝ := 1 - d ^ 2 / (2 * (1 + d))
  have hc_pos : 0 < c := by
    have hnum : d ^ 2 < 2 * (1 + d) := by nlinarith
    have hdiv : d ^ 2 / (2 * (1 + d)) < 1 := (div_lt_one (by linarith)).mpr hnum
    linarith
  have hupper_mem : OMA.S_mo_106255.IsSteinConstant p (c ^ (-(1 / p))) := by
    have := OMA.Mo106255Proof.isSteinConstant_explicit hp2 hp3
    have hceq : 1 - (p - 2) ^ 2 / (2 * (p - 1)) = c := by simp [p, c]; ring
    rwa [hceq] at this
  have hbdd : BddBelow {γ : ℝ | OMA.S_mo_106255.IsSteinConstant p γ} :=
    ⟨0, fun _ hγ => hγ.1⟩
  have hupper : OMA.S_mo_106255.steinConstant p ≤ c ^ (-(1 / p)) :=
    csInf_le hbdd hupper_mem
  have hineq : 1 + M * d ≤ c ^ (-(1 / p)) := le_trans hlower hupper
  -- Raise both sides to the power p > 0 to reach a contradiction
  have hp0 : 0 < p := by linarith
  have h1Md_pos : 0 < 1 + M * d := by nlinarith
  have hpow : (1 + M * d) ^ p ≤ (c ^ (-(1 / p))) ^ p :=
    Real.rpow_le_rpow h1Md_pos.le hineq hp0.le
  have hcpow : (c ^ (-(1 / p))) ^ p = c⁻¹ := by
    rw [← Real.rpow_mul hc_pos.le, neg_mul, one_div_mul_cancel hp0.ne', Real.rpow_neg_one]
  rw [hcpow] at hpow
  have hprod : (1 + M * d) ^ p * c ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hpow hc_pos.le
    rwa [inv_mul_cancel₀ hc_pos.ne'] at this
  have hsq_le : (1 + M * d) ^ 2 ≤ (1 + M * d) ^ p := by
    rw [← Real.rpow_natCast (1 + M * d) 2]
    exact Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by norm_num; linarith)
  have hstrict : 1 < (1 + M * d) ^ 2 * c := by
    have hc_ge : 1 - d ^ 2 / 2 ≤ c := by
      have : d ^ 2 / (2 * (1 + d)) ≤ d ^ 2 / 2 :=
        div_le_div_of_nonneg_left (sq_nonneg d) (by norm_num) (by linarith)
      linarith
    have h1 : (1 + M * d) ^ 2 * (1 - d ^ 2 / 2) ≤ (1 + M * d) ^ 2 * c :=
      mul_le_mul_of_nonneg_left hc_ge (sq_nonneg _)
    have h2 : 1 < (1 + M * d) ^ 2 * (1 - d ^ 2 / 2) := by
      have hMd : 0 < M * d := mul_pos hM hd_pos
      have hd2 : d ^ 2 ≤ d / 2 := by nlinarith
      have hMd2 : d ^ 2 ≤ M * d := by nlinarith
      nlinarith [sq_nonneg (M * d)]
    linarith
  have hle : (1 + M * d) ^ 2 * c ≤ (1 + M * d) ^ p * c :=
    mul_le_mul_of_nonneg_right hsq_le hc_pos.le
  linarith
