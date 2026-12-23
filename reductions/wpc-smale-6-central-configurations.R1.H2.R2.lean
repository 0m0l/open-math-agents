import OMAReductions.R_wpc_smale_6_central_configurations_R1

/-!
# Smale's 6th problem (n >= 3): prove Moulton (collinear, all n >= 3) and Lagrange (n = 3)

Reduces `OMA.R_wpc_smale_6_central_configurations_R1.H2` (finiteness of planar Newtonian
central configurations for `n >= 3` bodies) by proving inside `main`:
* affine similarity invariance and strict negativity of the central multiplier (`l < 0`),
* Lagrange's theorem (1772): every non-collinear 3-body central configuration is similar to
  one of the two equilateral triangles,
* Moulton's theorem (1910): for every `n >= 3`, there are only finitely many collinear central
  configurations up to direct affine similarity (discrete maximum principle on `y i - x i`).

The remaining open/hard core is split into two independent non-collinear hypotheses:
* `H1`: non-collinear central configurations for `n = 4` (Hampton-Moeckel 2006),
* `H2`: non-collinear central configurations for `n >= 5`.
-/

namespace OMA.R_wpc_smale_6_central_configurations_R1_H2_R2

open OMA.S_wpc_smale_6_central_configurations
open Finset

/-- Non-collinear planar central configurations for `n = 4` bodies (Hampton-Moeckel). -/
def H1 : Prop :=
  ∀ (m : Fin 4 → ℝ), (∀ i, 0 < m i) →
    ∃ T : Finset (Fin 4 → ℂ), ∀ q : Fin 4 → ℂ, IsCentralConfiguration m q →
      ¬ (∃ a b : ℂ, a ≠ 0 ∧ ∀ i : Fin 4, ∃ t : ℝ, q i = a * (t : ℂ) + b) →
      ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b

/-- Non-collinear planar central configurations for `n >= 5` bodies. -/
def H2 : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 5 ≤ n →
    ∃ T : Finset (Fin n → ℂ), ∀ q : Fin n → ℂ, IsCentralConfiguration m q →
      ¬ (∃ a b : ℂ, a ≠ 0 ∧ ∀ i : Fin n, ∃ t : ℝ, q i = a * (t : ℂ) + b) →
      ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b

lemma similarity_invariant (n : ℕ) (m : Fin n → ℝ) (q : Fin n → ℂ)
    (a b : ℂ) (hm : ∀ i, 0 < m i) (ha : a ≠ 0) (hq : IsCentralConfiguration m q) :
    IsCentralConfiguration m (fun i => a * q i + b) := by
  obtain ⟨hinj, l, hl⟩ := hq
  refine ⟨?_, l / ‖a‖ ^ 3, ?_⟩
  · intro i j hij
    apply hinj
    exact mul_left_cancel₀ ha (add_right_cancel hij)
  · intro i
    have hM_pos : 0 < ∑ k : Fin n, m k := Finset.sum_pos (fun k _ => hm k) ⟨i, mem_univ i⟩
    have hM_ne : (∑ k : Fin n, m k) ≠ 0 := ne_of_gt hM_pos
    have hcm : centreOfMass m (fun k => a * q k + b) = a * centreOfMass m q + b := by
      unfold centreOfMass
      have hsum : ∑ k : Fin n, m k • (a * q k + b) =
          a * (∑ k : Fin n, m k • q k) + (∑ k : Fin n, m k) • b := by
        simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.real_smul, Complex.real_smul]; ring
      rw [hsum, smul_add, smul_smul, inv_mul_cancel₀ hM_ne, one_smul]
      congr 1
      rw [Complex.real_smul, Complex.real_smul]; ring
    have ha_norm : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    have hsub : (a * q i + b) - centreOfMass m (fun k => a * q k + b) =
        a * (q i - centreOfMass m q) := by rw [hcm]; ring
    rw [hsub]
    have hlhs : ∑ j ∈ univ.erase i,
        (m j / ‖(a * q j + b) - (a * q i + b)‖ ^ 3) • ((a * q j + b) - (a * q i + b)) =
        (a * ((‖a‖ ^ 3)⁻¹ : ℂ)) *
          ∑ j ∈ univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hd : (a * q j + b) - (a * q i + b) = a * (q j - q i) := by ring
      rw [hd, norm_mul, mul_pow]
      simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
      field_simp [ha_norm]
    rw [hlhs, hl i]
    simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow]
    field_simp [ha_norm]

lemma canonical_normalization (n : ℕ) (m : Fin n → ℝ) (q : Fin n → ℂ)
    (hm : ∀ i, 0 < m i) (hn : 2 ≤ n) (hq : IsCentralConfiguration m q) :
    ∃ p : Fin n → ℂ, IsCentralConfiguration m p ∧
      p ⟨0, by omega⟩ = 0 ∧ p ⟨1, by omega⟩ = 1 ∧
      ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have ha : q i1 - q i0 ≠ 0 := sub_ne_zero.mpr (hq.1.ne h01.symm)
  let a : ℂ := q i1 - q i0
  have ha' : a ≠ 0 := ha
  let p : Fin n → ℂ := fun i => a⁻¹ * q i + (-(a⁻¹ * q i0))
  refine ⟨p, similarity_invariant n m q a⁻¹ (-(a⁻¹ * q i0)) hm (inv_ne_zero ha') hq,
    ?_, ?_, a, q i0, ha', ?_⟩
  · dsimp [p]; ring
  · dsimp [p, a]; field_simp [ha]; ring
  · intro i; dsimp [p]; field_simp [ha']; ring

lemma multiplier_neg (n : ℕ) (m : Fin n → ℝ) (q : Fin n → ℂ) (l : ℝ)
    (hm : ∀ i, 0 < m i) (hn : 2 ≤ n) (hinj : Function.Injective q)
    (hl : ∀ i, ∑ j ∈ univ.erase i, (m j / ‖q j - q i‖ ^ 3) • (q j - q i) =
      l • (q i - centreOfMass m q)) : l < 0 := by
  set c := centreOfMass m q
  set I := ∑ i : Fin n, m i * ‖q i - c‖ ^ 2
  set U := (2 : ℝ)⁻¹ * ∑ i : Fin n, ∑ j ∈ univ.erase i, m i * m j / ‖q j - q i‖
  have hdiag (f : Fin n → Fin n → ℝ) :
      ∑ i : Fin n, ∑ j ∈ univ.erase i, f i j =
      ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else f i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_erase_add _ _ (mem_univ i)]
    simp only [ite_true, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact (ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_erase.mp hj).1).symm
  let dot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im
  have hdot_smul (r : ℝ) (u v : ℂ) : dot (r • u) v = r * dot u v := by
    dsimp [dot]; simp; ring
  have hdot_self (u : ℂ) : dot u u = ‖u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hdot_sum (s : Finset (Fin n)) (f : Fin n → ℂ) (v : ℂ) :
      dot (∑ j ∈ s, f j) v = ∑ j ∈ s, dot (f j) v := by
    dsimp [dot]
    rw [Complex.re_sum, Complex.im_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  have h1 : l * I =
      ∑ i : Fin n, ∑ j ∈ univ.erase i,
        (m i * m j / ‖q j - q i‖ ^ 3) * dot (q j - q i) (q i - c) := by
    have hR : l * I = ∑ i : Fin n, m i * dot (l • (q i - c)) (q i - c) := by
      change l * (∑ i : Fin n, m i * ‖q i - c‖ ^ 2) = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hdot_smul, hdot_self]; ring
    rw [hR]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hl i, hdot_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdot_smul]; ring
  have hswap :
      ∑ i : Fin n, ∑ j ∈ univ.erase i,
        (m i * m j / ‖q j - q i‖ ^ 3) * dot (q j - q i) (q i - c) =
      ∑ i : Fin n, ∑ j ∈ univ.erase i,
        (m i * m j / ‖q j - q i‖ ^ 3) * dot (q i - q j) (q j - c) := by
    rw [hdiag, hdiag, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j = i
    · subst hji; simp
    · have hij : i ≠ j := Ne.symm hji
      simp only [hij, hji, ite_false]
      rw [norm_sub_rev (q i) (q j)]
      ring
  have h2 : 2 * (l * I) = - (2 * U) := by
    have hsum2 : 2 * (l * I) =
        ∑ i : Fin n, ∑ j ∈ univ.erase i,
          ((m i * m j / ‖q j - q i‖ ^ 3) * dot (q j - q i) (q i - c) +
           (m i * m j / ‖q j - q i‖ ^ 3) * dot (q i - q j) (q j - c)) := by
      calc 2 * (l * I)
          = l * I + l * I := by ring
        _ = (∑ i, ∑ j ∈ univ.erase i,
              (m i * m j / ‖q j - q i‖ ^ 3) * dot (q j - q i) (q i - c)) +
            (∑ i, ∑ j ∈ univ.erase i,
              (m i * m j / ‖q j - q i‖ ^ 3) * dot (q i - q j) (q j - c)) := by
              rw [h1, hswap]
        _ = _ := by simp only [← Finset.sum_add_distrib]
    rw [hsum2]
    have hneg : -(2 * U) = ∑ i : Fin n, ∑ j ∈ univ.erase i, -(m i * m j / ‖q j - q i‖) := by
      dsimp [U]; simp only [Finset.sum_neg_distrib]; ring
    rw [hneg]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have hne : ‖q j - q i‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hinj.ne (Finset.mem_erase.mp hj).1))
    have hinner : dot (q j - q i) (q i - c) + dot (q i - q j) (q j - c) =
        - ‖q j - q i‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [dot]
      ring
    calc (m i * m j / ‖q j - q i‖ ^ 3) * dot (q j - q i) (q i - c) +
         (m i * m j / ‖q j - q i‖ ^ 3) * dot (q i - q j) (q j - c)
        = (m i * m j / ‖q j - q i‖ ^ 3) *
            (dot (q j - q i) (q i - c) + dot (q i - q j) (q j - c)) := by ring
      _ = (m i * m j / ‖q j - q i‖ ^ 3) * (- ‖q j - q i‖ ^ 2) := by rw [hinner]
      _ = -(m i * m j / ‖q j - q i‖) := by field_simp [hne]
  have heq : l * I = - U := by linarith
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hU_pos : 0 < U := by
    dsimp [U]
    apply mul_pos (by norm_num)
    apply Finset.sum_pos'
    · intro i _
      apply Finset.sum_nonneg
      intro j _
      exact div_nonneg (mul_nonneg (le_of_lt (hm i)) (le_of_lt (hm j))) (norm_nonneg _)
    · refine ⟨i0, mem_univ i0, ?_⟩
      apply Finset.sum_pos'
      · intro j _
        exact div_nonneg (mul_nonneg (le_of_lt (hm i0)) (le_of_lt (hm j))) (norm_nonneg _)
      · refine ⟨i1, Finset.mem_erase.mpr ⟨h01.symm, mem_univ i1⟩, ?_⟩
        exact div_pos (mul_pos (hm i0) (hm i1))
          (norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne h01.symm)))
  have hI_pos : 0 < I := by
    dsimp [I]
    have hne : q i0 ≠ c ∨ q i1 ≠ c := by
      by_contra h
      have h0 : q i0 = c := not_ne_iff.mp (fun h0 => h (Or.inl h0))
      have h1 : q i1 = c := not_ne_iff.mp (fun h1 => h (Or.inr h1))
      exact h01 (hinj (h0.trans h1.symm))
    apply Finset.sum_pos'
    · intro i _; exact mul_nonneg (le_of_lt (hm i)) (sq_nonneg _)
    · rcases hne with h0 | h1'
      · exact ⟨i0, mem_univ i0, mul_pos (hm i0) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h0)))⟩
      · exact ⟨i1, mem_univ i1, mul_pos (hm i1) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h1')))⟩
  nlinarith

lemma lagrange_noncollinear_three (m : Fin 3 → ℝ) (hm : ∀ i, 0 < m i) :
    ∃ T : Finset (Fin 3 → ℂ), ∀ q : Fin 3 → ℂ, IsCentralConfiguration m q →
      ¬ (∃ a b : ℂ, a ≠ 0 ∧ ∀ i : Fin 3, ∃ t : ℝ, q i = a * (t : ℂ) + b) →
      ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b := by
  classical
  let pPlus : Fin 3 → ℂ := fun i =>
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => Complex.mk (1 / 2) (Real.sqrt 3 / 2)
  let pMinus : Fin 3 → ℂ := fun i =>
    match i with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => Complex.mk (1 / 2) (-(Real.sqrt 3 / 2))
  refine ⟨{pPlus, pMinus}, fun q hq hncol => ?_⟩
  obtain ⟨p, hp, hp0_raw, hp1_raw, a, b, ha, hqp⟩ :=
    canonical_normalization 3 m q hm (by omega) hq
  have hp0 : p 0 = 0 := hp0_raw
  have hp1 : p 1 = 1 := hp1_raw
  have hp_ncol : ¬ (∃ a' b' : ℂ, a' ≠ 0 ∧ ∀ i : Fin 3, ∃ t : ℝ, p i = a' * (t : ℂ) + b') := by
    intro hcol
    apply hncol
    obtain ⟨a', b', ha', hpt⟩ := hcol
    refine ⟨a * a', a * b' + b, mul_ne_zero ha ha', fun i => ?_⟩
    obtain ⟨t, ht⟩ := hpt i
    exact ⟨t, by rw [hqp i, ht]; ring⟩
  have him_ne : (p 2).im ≠ 0 := by
    intro him
    apply hp_ncol
    refine ⟨1, 0, one_ne_zero, fun i => ?_⟩
    match i with
    | ⟨0, _⟩ => exact ⟨0, by simpa using hp0⟩
    | ⟨1, _⟩ => exact ⟨1, by simpa using hp1⟩
    | ⟨2, _⟩ =>
      refine ⟨(p 2).re, ?_⟩
      apply Complex.ext <;> simp [him]
  obtain ⟨_, l, hl⟩ := hp
  set M := ∑ k : Fin 3, m k
  have hM_pos : 0 < M := by
    dsimp [M]; rw [Fin.sum_univ_three]; linarith [hm 0, hm 1, hm 2]
  have hc_re : (centreOfMass m p).re = M⁻¹ * (m 1 + m 2 * (p 2).re) := by
    unfold centreOfMass
    change (M⁻¹ • ∑ k : Fin 3, m k • p k).re = _
    rw [Fin.sum_univ_three, hp0, hp1]
    simp [Complex.real_smul]; ring
  have hc_im : (centreOfMass m p).im = M⁻¹ * (m 2 * (p 2).im) := by
    unfold centreOfMass
    change (M⁻¹ • ∑ k : Fin 3, m k • p k).im = _
    rw [Fin.sum_univ_three, hp0, hp1]
    simp [Complex.real_smul]
  have h0_eq := hl 0
  have h1_eq := hl 1
  have herase0 : (univ.erase (0 : Fin 3)) = {1, 2} := by decide
  have herase1 : (univ.erase (1 : Fin 3)) = {0, 2} := by decide
  rw [herase0] at h0_eq
  rw [herase1] at h1_eq
  have h0_im : (m 2 / ‖p 2‖ ^ 3) * (p 2).im = l * (-(M⁻¹ * (m 2 * (p 2).im))) := by
    have := congrArg Complex.im h0_eq
    simp only [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hp0, hp1, sub_zero,
      Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_im, zero_mul, add_zero,
      Complex.sub_im, hc_im] at this
    simpa [zero_sub] using this
  have h1_im : (m 2 / ‖p 2 - 1‖ ^ 3) * (p 2).im = l * (-(M⁻¹ * (m 2 * (p 2).im))) := by
    have := congrArg Complex.im h1_eq
    simp only [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), hp0, hp1, zero_sub,
      Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_im, Complex.neg_im, zero_mul, add_zero,
      Complex.sub_im, hc_im] at this
    simpa [sub_zero, zero_sub] using this
  have h0_re : m 1 + (m 2 / ‖p 2‖ ^ 3) * (p 2).re = l * (-(M⁻¹ * (m 1 + m 2 * (p 2).re))) := by
    have := congrArg Complex.re h0_eq
    simp only [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hp0, hp1, sub_zero, norm_one,
      one_pow, div_one, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_one, Complex.sub_re, Complex.zero_re, hc_re] at this
    simpa [zero_sub] using this
  have hm2_ne : m 2 ≠ 0 := ne_of_gt (hm 2)
  have hm1_ne : m 1 ≠ 0 := ne_of_gt (hm 1)
  have hr20 : 1 / ‖p 2‖ ^ 3 = -(l * M⁻¹) := by
    have hmul : (1 / ‖p 2‖ ^ 3) * (m 2 * (p 2).im) = (-(l * M⁻¹)) * (m 2 * (p 2).im) := by
      calc (1 / ‖p 2‖ ^ 3) * (m 2 * (p 2).im)
          = (m 2 / ‖p 2‖ ^ 3) * (p 2).im := by ring
        _ = l * (-(M⁻¹ * (m 2 * (p 2).im))) := h0_im
        _ = (-(l * M⁻¹)) * (m 2 * (p 2).im) := by ring
    exact mul_right_cancel₀ (mul_ne_zero hm2_ne him_ne) hmul
  have hr21 : 1 / ‖p 2 - 1‖ ^ 3 = -(l * M⁻¹) := by
    have hmul : (1 / ‖p 2 - 1‖ ^ 3) * (m 2 * (p 2).im) = (-(l * M⁻¹)) * (m 2 * (p 2).im) := by
      calc (1 / ‖p 2 - 1‖ ^ 3) * (m 2 * (p 2).im)
          = (m 2 / ‖p 2 - 1‖ ^ 3) * (p 2).im := by ring
        _ = l * (-(M⁻¹ * (m 2 * (p 2).im))) := h1_im
        _ = (-(l * M⁻¹)) * (m 2 * (p 2).im) := by ring
    exact mul_right_cancel₀ (mul_ne_zero hm2_ne him_ne) hmul
  have hlM : -(l * M⁻¹) = 1 := by
    have hsub : m 2 / ‖p 2‖ ^ 3 = m 2 * (-(l * M⁻¹)) := by
      rw [div_eq_mul_inv, ← one_div, hr20]
    rw [hsub] at h0_re
    have hmul : m 1 * 1 = m 1 * (-(l * M⁻¹)) := by linarith
    exact (mul_left_cancel₀ hm1_ne hmul).symm
  have hn20_cub : ‖p 2‖ ^ 3 = 1 := by
    rw [hlM, one_div] at hr20; exact inv_eq_one.mp hr20
  have hn21_cub : ‖p 2 - 1‖ ^ 3 = 1 := by
    rw [hlM, one_div] at hr21; exact inv_eq_one.mp hr21
  have hn20 : ‖p 2‖ = 1 := by
    have hnonneg : 0 ≤ ‖p 2‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖p 2‖ - 1)]
  have hn21 : ‖p 2 - 1‖ = 1 := by
    have hnonneg : 0 ≤ ‖p 2 - 1‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖p 2 - 1‖ - 1)]
  have hsq0 : (p 2).re ^ 2 + (p 2).im ^ 2 = 1 := by
    have h := Complex.sq_norm (p 2)
    rw [hn20, one_pow, Complex.normSq_apply] at h; nlinarith
  have hsq1 : ((p 2).re - 1) ^ 2 + (p 2).im ^ 2 = 1 := by
    have h := Complex.sq_norm (p 2 - 1)
    rw [hn21, one_pow, Complex.normSq_apply] at h
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h
    nlinarith
  have hre : (p 2).re = 1 / 2 := by linarith
  have him_sq : (p 2).im ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him_p | him_m
  · refine ⟨pPlus, by simp, a, b, ha, fun i => ?_⟩
    rw [hqp i]
    congr 2
    match i with
    | ⟨0, _⟩ => exact hp0
    | ⟨1, _⟩ => exact hp1
    | ⟨2, _⟩ => apply Complex.ext <;> simp [pPlus, hre, him_p]
  · refine ⟨pMinus, by simp, a, b, ha, fun i => ?_⟩
    rw [hqp i]
    congr 2
    match i with
    | ⟨0, _⟩ => exact hp0
    | ⟨1, _⟩ => exact hp1
    | ⟨2, _⟩ => apply Complex.ext <;> simp [pMinus, hre, him_m]

lemma real_force_mono {dx dy : ℝ} (hsign : (0 < dx ∧ 0 < dy) ∨ (dx < 0 ∧ dy < 0))
    (hle : dy ≤ dx) : dx / |dx| ^ 3 ≤ dy / |dy| ^ 3 := by
  rcases hsign with ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩
  · rw [abs_of_pos hdx, abs_of_pos hdy]
    have h1 : dx / dx ^ 3 = (dx ^ 2)⁻¹ := by field_simp [ne_of_gt hdx]
    have h2 : dy / dy ^ 3 = (dy ^ 2)⁻¹ := by field_simp [ne_of_gt hdy]
    rw [h1, h2]
    exact inv_anti₀ (sq_pos_of_pos hdy) (by nlinarith)
  · rw [abs_of_neg hdx, abs_of_neg hdy]
    have h1 : dx / (-dx) ^ 3 = -((-dx) ^ 2)⁻¹ := by field_simp [ne_of_lt hdx]
    have h2 : dy / (-dy) ^ 3 = -((-dy) ^ 2)⁻¹ := by field_simp [ne_of_lt hdy]
    rw [h1, h2]
    have hinv : ((-dy) ^ 2)⁻¹ ≤ ((-dx) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos (neg_pos.mpr hdx)) (by nlinarith)
    linarith

lemma real_force_strict {dx dy : ℝ} (hsign : (0 < dx ∧ 0 < dy) ∨ (dx < 0 ∧ dy < 0))
    (hlt : dy < dx) : dx / |dx| ^ 3 < dy / |dy| ^ 3 := by
  rcases hsign with ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩
  · rw [abs_of_pos hdx, abs_of_pos hdy]
    have h1 : dx / dx ^ 3 = (dx ^ 2)⁻¹ := by field_simp [ne_of_gt hdx]
    have h2 : dy / dy ^ 3 = (dy ^ 2)⁻¹ := by field_simp [ne_of_gt hdy]
    rw [h1, h2]
    exact inv_strictAnti₀ (sq_pos_of_pos hdy) (by nlinarith)
  · rw [abs_of_neg hdx, abs_of_neg hdy]
    have h1 : dx / (-dx) ^ 3 = -((-dx) ^ 2)⁻¹ := by field_simp [ne_of_lt hdx]
    have h2 : dy / (-dy) ^ 3 = -((-dy) ^ 2)⁻¹ := by field_simp [ne_of_lt hdy]
    rw [h1, h2]
    have hinv : ((-dy) ^ 2)⁻¹ < ((-dx) ^ 2)⁻¹ :=
      inv_strictAnti₀ (sq_pos_of_pos (neg_pos.mpr hdx)) (by nlinarith)
    linarith

lemma moulton_collinear_finite (n : ℕ) (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) (hn : 3 ≤ n) :
    ∃ T : Finset (Fin n → ℂ), ∀ q : Fin n → ℂ, IsCentralConfiguration m q →
      (∃ a b : ℂ, a ≠ 0 ∧ ∀ i : Fin n, ∃ t : ℝ, q i = a * (t : ℂ) + b) →
      ∃ p ∈ T, ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a * p i + b := by
  classical
  let IsNormReal (x : Fin n → ℝ) : Prop :=
    Function.Injective x ∧ (∑ k : Fin n, m k * x k = 0) ∧
    ∀ i : Fin n, ∑ j ∈ univ.erase i, m j * (x j - x i) / |x j - x i| ^ 3 = - x i
  let ord (x : Fin n → ℝ) : Fin n × Fin n → Bool := fun p => decide (x p.1 < x p.2)
  have huniq : ∀ x y : Fin n → ℝ, IsNormReal x → IsNormReal y → ord x = ord y → x = y := by
    intro x y ⟨hx_inj, hx_cm, hx_eq⟩ ⟨hy_inj, hy_cm, hy_eq⟩ hord
    by_contra hne
    have hex_ne : ∃ k : Fin n, y k - x k ≠ 0 := by
      by_contra hall
      exact hne (funext fun k => (sub_eq_zero.mp (not_ne_iff.mp fun hk => hall ⟨k, hk⟩)).symm)
    have hne_univ : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    obtain ⟨iMax, _, hiMax⟩ := exists_max_image univ (fun k => y k - x k) hne_univ
    obtain ⟨iMin, _, hiMin⟩ := exists_min_image univ (fun k => y k - x k) hne_univ
    have hsum_d : ∑ k : Fin n, m k * (y k - x k) = 0 := by
      have : ∑ k : Fin n, m k * (y k - x k) = (∑ k, m k * y k) - (∑ k, m k * x k) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, hy_cm, hx_cm, sub_self]
    have hdMax_pos : 0 < y iMax - x iMax := by
      by_contra hle_not
      have hle : y iMax - x iMax ≤ 0 := not_lt.mp hle_not
      obtain ⟨k0, hk0⟩ := hex_ne
      have hk0_lt : y k0 - x k0 < 0 := lt_of_le_of_ne (le_trans (hiMax k0 (mem_univ k0)) hle) hk0
      have hsum_neg : ∑ k : Fin n, m k * (y k - x k) < 0 := by
        have hpos : 0 < ∑ k : Fin n, -(m k * (y k - x k)) := by
          apply Finset.sum_pos'
          · intro k _
            have hdk : y k - x k ≤ 0 := le_trans (hiMax k (mem_univ k)) hle
            nlinarith [hm k]
          · exact ⟨k0, mem_univ k0, by nlinarith [hm k0]⟩
        rw [Finset.sum_neg_distrib] at hpos
        linarith
      linarith
    have hdMin_neg : y iMin - x iMin < 0 := by
      by_contra hge_not
      have hge : 0 ≤ y iMin - x iMin := not_lt.mp hge_not
      obtain ⟨k0, hk0⟩ := hex_ne
      have hk0_gt : 0 < y k0 - x k0 := lt_of_le_of_ne (le_trans hge (hiMin k0 (mem_univ k0))) hk0.symm
      have hsum_pos : 0 < ∑ k : Fin n, m k * (y k - x k) := by
        apply Finset.sum_pos'
        · intro k _
          have hdk : 0 ≤ y k - x k := le_trans hge (hiMin k (mem_univ k))
          nlinarith [hm k]
        · exact ⟨k0, mem_univ k0, by nlinarith [hm k0]⟩
      linarith
    have hmin_ne_max : iMin ≠ iMax := by
      intro h; subst h; linarith
    have hsame_lt : ∀ u v : Fin n, x u < x v ↔ y u < y v := by
      intro u v
      have := congrFun hord (u, v)
      simpa [ord] using this
    have hdiff_pos : 0 < ∑ j ∈ univ.erase iMax,
        (m j * (y j - y iMax) / |y j - y iMax| ^ 3 -
         m j * (x j - x iMax) / |x j - x iMax| ^ 3) := by
      apply Finset.sum_pos'
      · intro j hj
        have hji : j ≠ iMax := (Finset.mem_erase.mp hj).1
        have hle : (y j - y iMax) ≤ (x j - x iMax) := by
          have := hiMax j (mem_univ j); linarith
        have hsign : (0 < x j - x iMax ∧ 0 < y j - y iMax) ∨
            (x j - x iMax < 0 ∧ y j - y iMax < 0) := by
          rcases lt_or_gt_of_ne (hx_inj.ne hji) with hlt | hgt
          · right; exact ⟨sub_neg.mpr hlt, sub_neg.mpr ((hsame_lt j iMax).mp hlt)⟩
          · left; exact ⟨sub_pos.mpr hgt, sub_pos.mpr ((hsame_lt iMax j).mp hgt)⟩
        have hf := real_force_mono hsign hle
        have hmul := mul_le_mul_of_nonneg_left hf (le_of_lt (hm j))
        rw [← mul_div_assoc, ← mul_div_assoc] at hmul
        linarith
      · refine ⟨iMin, Finset.mem_erase.mpr ⟨hmin_ne_max, mem_univ iMin⟩, ?_⟩
        have hlt_d : (y iMin - y iMax) < (x iMin - x iMax) := by linarith
        have hsign : (0 < x iMin - x iMax ∧ 0 < y iMin - y iMax) ∨
            (x iMin - x iMax < 0 ∧ y iMin - y iMax < 0) := by
          rcases lt_or_gt_of_ne (hx_inj.ne hmin_ne_max) with hlt | hgt
          · right; exact ⟨sub_neg.mpr hlt, sub_neg.mpr ((hsame_lt iMin iMax).mp hlt)⟩
          · left; exact ⟨sub_pos.mpr hgt, sub_pos.mpr ((hsame_lt iMax iMin).mp hgt)⟩
        have hf := real_force_strict hsign hlt_d
        have hmul := mul_lt_mul_of_pos_left hf (hm iMin)
        rw [← mul_div_assoc, ← mul_div_assoc] at hmul
        linarith
    rw [Finset.sum_sub_distrib, hy_eq iMax, hx_eq iMax] at hdiff_pos
    linarith
  let S : Set (Fin n → ℝ) := {x | IsNormReal x}
  have hS_fin : S.Finite := by
    have hinj : Set.InjOn ord S := fun x hx y hy h => huniq x y hx hy h
    exact Set.Finite.of_finite_image (Set.toFinite (ord '' S)) hinj
  refine ⟨hS_fin.toFinset.image (fun x i => (x i : ℂ)), fun q hq hcol => ?_⟩
  obtain ⟨a0, b0, ha0, hqt⟩ := hcol
  let t0 : Fin n → ℝ := fun i => Classical.choose (hqt i)
  have ht0 : ∀ i, q i = a0 * (t0 i : ℂ) + b0 := fun i => Classical.choose_spec (hqt i)
  have hq1_eq : (fun i => (t0 i : ℂ)) = (fun i => a0⁻¹ * q i + (-(a0⁻¹ * b0))) := by
    funext i; rw [ht0 i]; field_simp [ha0]; ring
  have hq1 : IsCentralConfiguration m (fun i => (t0 i : ℂ)) := by
    rw [hq1_eq]
    exact similarity_invariant n m q a0⁻¹ (-(a0⁻¹ * b0)) hm (inv_ne_zero ha0) hq
  obtain ⟨hq1_inj, l, hl⟩ := hq1
  have hl_neg : l < 0 := multiplier_neg n m (fun i => (t0 i : ℂ)) l hm (by omega) hq1_inj hl
  have hnl_pos : 0 < -l := neg_pos.mpr hl_neg
  let r : ℝ := (-l) ^ ((3 : ℝ)⁻¹)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hnl_pos _
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hr_cub : r ^ 3 = -l := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnl_pos)]
    norm_num
  set M := ∑ k : Fin n, m k
  have hM_pos : 0 < M := Finset.sum_pos (fun k _ => hm k) ⟨⟨0, by omega⟩, mem_univ _⟩
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  let c0 : ℝ := M⁻¹ * ∑ k : Fin n, m k * t0 k
  let x : Fin n → ℝ := fun i => r * (t0 i - c0)
  have hx_mem : x ∈ S := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      apply hq1_inj
      have h1 : t0 i - c0 = t0 j - c0 := mul_left_cancel₀ hr_ne hij
      have h2 : t0 i = t0 j := sub_left_inj.mp h1
      exact congrArg Complex.ofReal h2
    · have h1 : ∑ k : Fin n, m k * x k = r * ((∑ k, m k * t0 k) - M * c0) := by
        dsimp [x, M]
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1]
      have hMc : M * c0 = ∑ k : Fin n, m k * t0 k := by
        dsimp [c0]; field_simp [hM_ne]
      rw [hMc, sub_self, mul_zero]
    · intro i
      have hcm_re : (centreOfMass m (fun k => (t0 k : ℂ))).re = c0 := by
        unfold centreOfMass
        change (M⁻¹ • ∑ k : Fin n, m k • (t0 k : ℂ)).re = c0
        simp [c0, Complex.real_smul, Finset.mul_sum]
      have hre := congrArg Complex.re (hl i)
      simp only [Complex.re_sum, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re, Complex.sub_im, zero_mul, sub_zero, hcm_re] at hre
      have hre' : ∑ j ∈ univ.erase i, m j * (t0 j - t0 i) / |t0 j - t0 i| ^ 3 = l * (t0 i - c0) := by
        rw [← hre]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnorm : ‖(t0 j : ℂ) - (t0 i : ℂ)‖ = |t0 j - t0 i| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [hnorm]; ring
      have hscale : ∑ j ∈ univ.erase i, m j * (x j - x i) / |x j - x i| ^ 3 =
          (r ^ 2)⁻¹ * ∑ j ∈ univ.erase i, m j * (t0 j - t0 i) / |t0 j - t0 i| ^ 3 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hdx : x j - x i = r * (t0 j - t0 i) := by dsimp [x]; ring
        rw [hdx, abs_mul, abs_of_pos hr_pos, mul_pow]
        field_simp [hr_ne]
      rw [hscale, hre']
      have hl_eq : l = -(r ^ 3) := by linarith [hr_cub]
      rw [hl_eq]
      dsimp [x]
      field_simp [hr_ne]
  refine ⟨fun i => (x i : ℂ), Finset.mem_image.mpr ⟨x, hS_fin.mem_toFinset.mpr hx_mem, rfl⟩,
    a0 * (r : ℂ)⁻¹, a0 * (c0 : ℂ) + b0, mul_ne_zero ha0 (inv_ne_zero (Complex.ofReal_ne_zero.mpr hr_ne)), ?_⟩
  intro i
  rw [ht0 i]
  dsimp [x]
  push_cast
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  field_simp [hrC]
  ring

theorem main : H1 → H2 → OMA.R_wpc_smale_6_central_configurations_R1.H2 := by
  classical
  intro h4 h5 n m hm hn
  obtain ⟨Tcol, hTcol⟩ := moulton_collinear_finite n m hm hn
  by_cases hn3 : n = 3
  · subst hn3
    obtain ⟨Tnc, hTnc⟩ := lagrange_noncollinear_three m hm
    refine ⟨Tcol ∪ Tnc, fun q hq => ?_⟩
    by_cases hcol : ∃ a b : ℂ, a ≠ 0 ∧ ∀ i : Fin 3, ∃ t : ℝ, q i = a * (t : ℂ) + b
    · obtain ⟨p, hp, hrep⟩ := hTcol q hq hcol
      exact ⟨p, mem_union_left Tnc hp, hrep⟩
    · obtain ⟨p, hp, hrep⟩ := hTnc q hq hcol
      exact ⟨p, mem_union_right Tcol hp, hrep⟩
  · by_cases hn4 : n = 4
    · subst hn4
      obtain ⟨Tnc, hTnc⟩ := h4 m hm
      refine ⟨Tcol ∪ Tnc, fun q hq => ?_⟩
      by_cases hcol : ∃ a b : ℂ, a ≠ 0 ∧ ∀ i : Fin 4, ∃ t : ℝ, q i = a * (t : ℂ) + b
      · obtain ⟨p, hp, hrep⟩ := hTcol q hq hcol
        exact ⟨p, mem_union_left Tnc hp, hrep⟩
      · obtain ⟨p, hp, hrep⟩ := hTnc q hq hcol
        exact ⟨p, mem_union_right Tcol hp, hrep⟩
    · obtain ⟨Tnc, hTnc⟩ := h5 n m hm (by omega)
      refine ⟨Tcol ∪ Tnc, fun q hq => ?_⟩
      by_cases hcol : ∃ a b : ℂ, a ≠ 0 ∧ ∀ i : Fin n, ∃ t : ℝ, q i = a * (t : ℂ) + b
      · obtain ⟨p, hp, hrep⟩ := hTcol q hq hcol
        exact ⟨p, mem_union_left Tnc hp, hrep⟩
      · obtain ⟨p, hp, hrep⟩ := hTnc q hq hcol
        exact ⟨p, mem_union_right Tcol hp, hrep⟩

end OMA.R_wpc_smale_6_central_configurations_R1_H2_R2
