import OMAStatements.S_mo_402209

namespace OMA

open MeasureTheory OMA.S_mo_402209
open scoped BigOperators

section ElementaryBounds

private lemma l1Norm_nonneg {d : ℕ} (k : Fin d → ℤ) (η : Fin d → ℝ) :
    0 ≤ l1Norm k η := by
  unfold l1Norm
  exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)

private lemma japaneseBracket_ge_one {d : ℕ} (k : Fin d → ℤ) (η : Fin d → ℝ) :
    1 ≤ japaneseBracket k η := by
  unfold japaneseBracket
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt (1 + (l1Norm k η) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg (l1Norm k η)])

private lemma japaneseBracket_pos {d : ℕ} (k : Fin d → ℤ) (η : Fin d → ℝ) :
    0 < japaneseBracket k η :=
  lt_of_lt_of_le zero_lt_one (japaneseBracket_ge_one k η)

private lemma l1Norm_le_bracket {d : ℕ} (k : Fin d → ℤ) (η : Fin d → ℝ) :
    l1Norm k η ≤ japaneseBracket k η := by
  unfold japaneseBracket
  calc l1Norm k η = Real.sqrt ((l1Norm k η) ^ 2) := (Real.sqrt_sq (l1Norm_nonneg k η)).symm
    _ ≤ Real.sqrt (1 + (l1Norm k η) ^ 2) := Real.sqrt_le_sqrt (by linarith)

private lemma sum_abs_le_bracket {d : ℕ} (k : Fin d → ℤ) (η : Fin d → ℝ) :
    (∑ j : Fin d, |(k j : ℝ)|) ≤ japaneseBracket k η := by
  calc (∑ j : Fin d, |(k j : ℝ)|)
      ≤ l1Norm k η := by
        unfold l1Norm
        linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun j : Fin d => |η j|)
          (fun _ _ => abs_nonneg _)]
    _ ≤ japaneseBracket k η := l1Norm_le_bracket k η

private lemma l1Norm_triangle {d : ℕ} (k ℓ : Fin d → ℤ) (η : Fin d → ℝ) (t : ℝ) :
    l1Norm k η ≤
      l1Norm ℓ (fun j => (ℓ j : ℝ) * t) +
        l1Norm (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t) := by
  unfold l1Norm
  have h1 : (∑ j : Fin d, |(k j : ℝ)|) ≤
      (∑ j : Fin d, |(ℓ j : ℝ)|) + ∑ j : Fin d, |((k - ℓ) j : ℝ)| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hk : (k j : ℝ) = (ℓ j : ℝ) + ((k - ℓ) j : ℝ) := by
      simp [Pi.sub_apply]
    rw [hk]
    exact abs_add_le _ _
  have h2 : (∑ j : Fin d, |η j|) ≤
      (∑ j : Fin d, |(ℓ j : ℝ) * t|) + ∑ j : Fin d, |η j - (ℓ j : ℝ) * t| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hη : η j = (ℓ j : ℝ) * t + (η j - (ℓ j : ℝ) * t) := by ring
    nth_rw 1 [hη]
    exact abs_add_le ((ℓ j : ℝ) * t) (η j - (ℓ j : ℝ) * t)
  linarith

private lemma sqrt_one_add_sq_add_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Real.sqrt (1 + (A + B) ^ 2) ≤ Real.sqrt (1 + A ^ 2) + Real.sqrt (1 + B ^ 2) := by
  have hAB : A * B ≤ Real.sqrt ((1 + A ^ 2) * (1 + B ^ 2)) := by
    calc A * B = Real.sqrt ((A * B) ^ 2) := (Real.sqrt_sq (mul_nonneg hA hB)).symm
      _ ≤ Real.sqrt ((1 + A ^ 2) * (1 + B ^ 2)) :=
        Real.sqrt_le_sqrt (by nlinarith)
  have hsq : 1 + (A + B) ^ 2 ≤ (Real.sqrt (1 + A ^ 2) + Real.sqrt (1 + B ^ 2)) ^ 2 := by
    have hA1 : 0 ≤ 1 + A ^ 2 := by positivity
    have hB1 : 0 ≤ 1 + B ^ 2 := by positivity
    have hm : Real.sqrt (1 + A ^ 2) * Real.sqrt (1 + B ^ 2) =
        Real.sqrt ((1 + A ^ 2) * (1 + B ^ 2)) := (Real.sqrt_mul hA1 _).symm
    nlinarith [Real.sq_sqrt hA1, Real.sq_sqrt hB1, hm, hAB]
  calc Real.sqrt (1 + (A + B) ^ 2)
      ≤ Real.sqrt ((Real.sqrt (1 + A ^ 2) + Real.sqrt (1 + B ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (1 + A ^ 2) + Real.sqrt (1 + B ^ 2) :=
      Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma bracket_subadditive {d : ℕ} (k ℓ : Fin d → ℤ) (η : Fin d → ℝ) (t : ℝ) :
    japaneseBracket k η ≤
      japaneseBracket ℓ (fun j => (ℓ j : ℝ) * t) +
        japaneseBracket (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t) := by
  have htri := l1Norm_triangle k ℓ η t
  have h1 : 1 + (l1Norm k η) ^ 2 ≤
      1 + (l1Norm ℓ (fun j => (ℓ j : ℝ) * t) +
        l1Norm (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)) ^ 2 := by
    nlinarith [l1Norm_nonneg k η]
  calc japaneseBracket k η
      ≤ Real.sqrt (1 + (l1Norm ℓ (fun j => (ℓ j : ℝ) * t) +
          l1Norm (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)) ^ 2) := Real.sqrt_le_sqrt h1
    _ ≤ japaneseBracket ℓ (fun j => (ℓ j : ℝ) * t) +
          japaneseBracket (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t) :=
        sqrt_one_add_sq_add_le (l1Norm_nonneg _ _) (l1Norm_nonneg _ _)

private lemma one_add_rpow_le {r s : ℝ} (hr : 0 ≤ r) (hs0 : 0 < s) (hs1 : s < 1) :
    (1 + r) ^ s ≤ 1 + s * r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  let f : ℝ → ℝ := fun u => (1 + u) ^ s - 1 - s * u
  have hderiv : ∀ u ∈ Set.Icc (0 : ℝ) r,
      HasDerivAt f (s * (1 + u) ^ (s - 1) - s) u := by
    intro u hu
    have h1u : 0 < 1 + u := by linarith [hu.1]
    have hpow : HasDerivAt (fun x : ℝ => (1 + x) ^ s) (s * (1 + u) ^ (s - 1) * 1) u := by
      simpa using ((hasDerivAt_id u).const_add 1).rpow_const (Or.inl h1u.ne')
    have hlin : HasDerivAt (fun x : ℝ => s * x) (s * 1) u :=
      (hasDerivAt_id u).const_mul s
    have hsub : HasDerivAt (fun x : ℝ => (1 + x) ^ s - 1 - s * x)
        (s * (1 + u) ^ (s - 1) * 1 - s * 1) u :=
      (hpow.sub_const 1).sub hlin
    convert hsub using 1
    ring
  have hcont : ContinuousOn f (Set.Icc 0 r) :=
    fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (Set.Ioo 0 r) :=
    fun u hu => (hderiv u (Set.Ioo_subset_Icc_self hu)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hr_pos hcont hdiff
  have hc_mem : c ∈ Set.Icc 0 r := Set.Ioo_subset_Icc_self hc
  have hfc : deriv f c = s * (1 + c) ^ (s - 1) - s := (hderiv c hc_mem).deriv
  have h1c : (1 : ℝ) ≤ 1 + c := by linarith [hc.1]
  have hpow_le : (1 + c) ^ (s - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1c (by linarith)
  have hneg : deriv f c ≤ 0 := by
    rw [hfc]
    nlinarith
  have hfr : f r - f 0 ≤ 0 := by
    have hdiv : (f r - f 0) / (r - 0) ≤ 0 := by rwa [← hslope]
    have hr0 : 0 < r - 0 := by linarith
    exact (div_nonpos_iff.mp hdiv).elim (fun h => by linarith) (fun h => h.1)
  have hf0 : f 0 = 0 := by simp [f]
  dsimp only [f] at hfr hf0
  linarith

private lemma rpow_add_le_sub_min {X Y s : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hs0 : 0 < s) (hs1 : s < 1) :
    (X + Y) ^ s ≤ X ^ s + Y ^ s - (1 - s) * (min X Y) ^ s := by
  suffices hmain : ∀ A B : ℝ, 0 ≤ B → B ≤ A →
      (A + B) ^ s ≤ A ^ s + B ^ s - (1 - s) * B ^ s by
    rcases le_total X Y with hXY | hYX
    · rw [min_eq_left hXY, add_comm X Y, add_comm (X ^ s) (Y ^ s)]
      exact hmain Y X hX hXY
    · rw [min_eq_right hYX]
      exact hmain X Y hY hYX
  intro A B hB hBA
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · simp [Real.zero_rpow hs0.ne']
  have hA_pos : 0 < A := lt_of_lt_of_le hB_pos hBA
  set r := B / A
  have hr_pos : 0 < r := div_pos hB_pos hA_pos
  have hr_le1 : r ≤ 1 := (div_le_one hA_pos).mpr hBA
  have h1 : (1 + r) ^ s ≤ 1 + s * r := one_add_rpow_le hr_pos.le hs0 hs1
  have h2 : r ≤ r ^ s := by
    calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
      _ ≤ r ^ s := Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le1 hs1.le
  have h3 : (1 + r) ^ s ≤ 1 + s * r ^ s := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hA_pos.le s)
  have hLHS : A ^ s * (1 + r) ^ s = (A + B) ^ s := by
    rw [← Real.mul_rpow hA_pos.le (by positivity)]
    congr 1
    dsimp only [r]
    field_simp [hA_pos.ne']
  have hRHS : A ^ s * (1 + s * r ^ s) = A ^ s + s * B ^ s := by
    have hrpow : A ^ s * r ^ s = B ^ s := by
      rw [← Real.mul_rpow hA_pos.le hr_pos.le]
      congr 1
      dsimp only [r]
      field_simp [hA_pos.ne']
    calc A ^ s * (1 + s * r ^ s) = A ^ s + s * (A ^ s * r ^ s) := by ring
      _ = A ^ s + s * B ^ s := by rw [hrpow]
  rw [hLHS, hRHS] at hmul
  linarith

private lemma rpow_sigma_add_le {X Y σ : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) (hσ : 0 ≤ σ) :
    (X + Y) ^ σ ≤ (2 : ℝ) ^ σ * X ^ σ * Y ^ σ := by
  have hXY : X + Y ≤ 2 * X * Y := by nlinarith
  calc (X + Y) ^ σ ≤ (2 * X * Y) ^ σ := Real.rpow_le_rpow (by linarith) hXY hσ
    _ = (2 * X) ^ σ * Y ^ σ := Real.mul_rpow (by linarith) (by linarith)
    _ = (2 : ℝ) ^ σ * X ^ σ * Y ^ σ := by rw [Real.mul_rpow (by norm_num) (by linarith)]

/-- Decay weight on $\mathbb{Z}^d$: $w(m) = e^{-\lambda(1-s)|m|_1^s}$. -/
private noncomputable def decayW {d : ℕ} (lam s : ℝ) (m : Fin d → ℤ) : ℝ :=
  Real.exp (-(lam * (1 - s)) * (∑ j : Fin d, |(m j : ℝ)|) ^ s)

private lemma decayW_pos {d : ℕ} (lam s : ℝ) (m : Fin d → ℤ) : 0 < decayW lam s m :=
  Real.exp_pos _

private lemma decayW_le_one {d : ℕ} {lam s : ℝ} (hlam : 0 < lam) (hs1 : s < 1) (m : Fin d → ℤ) :
    decayW lam s m ≤ 1 := by
  unfold decayW
  rw [Real.exp_le_one_iff]
  have h1 : 0 ≤ lam * (1 - s) := by nlinarith
  have h2 : 0 ≤ (∑ j : Fin d, |(m j : ℝ)|) ^ s :=
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) s
  nlinarith

private lemma gevrey_weight_pointwise {d : ℕ} {lam σ s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hσ : 0 ≤ σ) (hlam : 0 < lam)
    (k ℓ : Fin d → ℤ) (η : Fin d → ℝ) (t : ℝ) :
    Real.exp (lam * (japaneseBracket k η) ^ s) * (japaneseBracket k η) ^ σ ≤
      (2 : ℝ) ^ σ * (decayW lam s ℓ + decayW lam s (k - ℓ)) *
        (Real.exp (lam * (japaneseBracket ℓ (fun j => (ℓ j : ℝ) * t)) ^ s) *
          (japaneseBracket ℓ (fun j => (ℓ j : ℝ) * t)) ^ σ) *
        (Real.exp (lam * (japaneseBracket (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)) ^ s) *
          (japaneseBracket (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)) ^ σ) := by
  set X := japaneseBracket ℓ (fun j => (ℓ j : ℝ) * t)
  set Y := japaneseBracket (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)
  set Z := japaneseBracket k η
  have hX1 : 1 ≤ X := japaneseBracket_ge_one _ _
  have hY1 : 1 ≤ Y := japaneseBracket_ge_one _ _
  have hZ1 : 1 ≤ Z := japaneseBracket_ge_one _ _
  have hZle : Z ≤ X + Y := bracket_subadditive k ℓ η t
  have hZs : Z ^ s ≤ X ^ s + Y ^ s - (1 - s) * (min X Y) ^ s := by
    calc Z ^ s ≤ (X + Y) ^ s := Real.rpow_le_rpow (by linarith) hZle hs0.le
      _ ≤ X ^ s + Y ^ s - (1 - s) * (min X Y) ^ s :=
        rpow_add_le_sub_min (by linarith) (by linarith) hs0 hs1
  have hZσ : Z ^ σ ≤ (2 : ℝ) ^ σ * X ^ σ * Y ^ σ := by
    calc Z ^ σ ≤ (X + Y) ^ σ := Real.rpow_le_rpow (by linarith) hZle hσ
      _ ≤ (2 : ℝ) ^ σ * X ^ σ * Y ^ σ := rpow_sigma_add_le hX1 hY1 hσ
  have hexp_min :
      Real.exp (-(lam * (1 - s)) * (min X Y) ^ s) ≤ decayW lam s ℓ + decayW lam s (k - ℓ) := by
    have hc : 0 < lam * (1 - s) := mul_pos hlam (by linarith)
    have hX_bnd : Real.exp (-(lam * (1 - s)) * X ^ s) ≤ decayW lam s ℓ := by
      unfold decayW
      apply Real.exp_le_exp.mpr
      have hle : (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s ≤ X ^ s :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (sum_abs_le_bracket _ _) hs0.le
      nlinarith
    have hY_bnd : Real.exp (-(lam * (1 - s)) * Y ^ s) ≤ decayW lam s (k - ℓ) := by
      unfold decayW
      apply Real.exp_le_exp.mpr
      have hle : (∑ j : Fin d, |((k - ℓ) j : ℝ)|) ^ s ≤ Y ^ s :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (sum_abs_le_bracket _ _) hs0.le
      nlinarith
    rcases le_total X Y with hXY | hYX
    · rw [min_eq_left hXY]
      linarith [decayW_pos lam s (k - ℓ)]
    · rw [min_eq_right hYX]
      linarith [decayW_pos lam s ℓ]
  have hexp :
      Real.exp (lam * Z ^ s) ≤
        (decayW lam s ℓ + decayW lam s (k - ℓ)) *
          Real.exp (lam * X ^ s) * Real.exp (lam * Y ^ s) := by
    have h1 : lam * Z ^ s ≤ -(lam * (1 - s)) * (min X Y) ^ s + lam * X ^ s + lam * Y ^ s := by
      nlinarith
    calc Real.exp (lam * Z ^ s)
        ≤ Real.exp (-(lam * (1 - s)) * (min X Y) ^ s + lam * X ^ s + lam * Y ^ s) :=
          Real.exp_le_exp.mpr h1
      _ = Real.exp (-(lam * (1 - s)) * (min X Y) ^ s) *
            Real.exp (lam * X ^ s) * Real.exp (lam * Y ^ s) := by
          rw [Real.exp_add, Real.exp_add]
      _ ≤ (decayW lam s ℓ + decayW lam s (k - ℓ)) *
            Real.exp (lam * X ^ s) * Real.exp (lam * Y ^ s) := by
          gcongr
  have hmul := mul_le_mul hexp hZσ (Real.rpow_nonneg (by linarith) σ)
    (mul_nonneg (mul_nonneg (add_nonneg (decayW_pos lam s ℓ).le (decayW_pos lam s (k - ℓ)).le)
      (Real.exp_pos _).le) (Real.exp_pos _).le)
  linarith [hmul]

private lemma weight_sq_eq {d : ℕ} (lam σ s : ℝ) (k : Fin d → ℤ) (η : Fin d → ℝ) (z : ℂ) :
    (‖z‖ * (japaneseBracket k η) ^ σ * Real.exp (lam * (japaneseBracket k η) ^ s)) ^ 2 =
      ‖z‖ ^ 2 * (japaneseBracket k η) ^ (2 * σ) *
        Real.exp (2 * lam * (japaneseBracket k η) ^ s) := by
  have hb : 0 < japaneseBracket k η := japaneseBracket_pos k η
  have h1 : ((japaneseBracket k η) ^ σ) ^ 2 = (japaneseBracket k η) ^ (2 * σ) := by
    rw [← Real.rpow_natCast ((japaneseBracket k η) ^ σ) 2, ← Real.rpow_mul hb.le]
    ring_nf
  have h2 : (Real.exp (lam * (japaneseBracket k η) ^ s)) ^ 2 =
      Real.exp (2 * lam * (japaneseBracket k η) ^ s) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  calc (‖z‖ * (japaneseBracket k η) ^ σ * Real.exp (lam * (japaneseBracket k η) ^ s)) ^ 2
      = ‖z‖ ^ 2 * ((japaneseBracket k η) ^ σ) ^ 2 *
          (Real.exp (lam * (japaneseBracket k η) ^ s)) ^ 2 := by ring
    _ = ‖z‖ ^ 2 * (japaneseBracket k η) ^ (2 * σ) *
          Real.exp (2 * lam * (japaneseBracket k η) ^ s) := by rw [h1, h2]

end ElementaryBounds

section SummabilityDecay

private lemma summable_exp_neg_rpow_int {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    Summable (fun n : ℤ => Real.exp (-a * |(n : ℝ)| ^ s)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  suffices hnat : Summable (fun n : ℕ => Real.exp (-a * (n : ℝ) ^ s)) by
    refine ⟨?_, ?_⟩
    · refine hnat.congr fun n => ?_
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    · refine hnat.congr fun n => ?_
      simp [abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  rw [← summable_nat_add_iff 1]
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / s)
  have hNs : (2 : ℝ) ≤ (N : ℝ) * s := by
    have h1 : 2 < (N : ℝ) * s := (div_lt_iff₀ hs).mp hN
    linarith
  let C : ℝ := (N.factorial : ℝ) / a ^ N
  have hdom : Summable (fun n : ℕ => C * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    exact ((summable_nat_add_iff 1).mpr hbase).mul_left C
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hdom
  set m : ℝ := ((n + 1 : ℕ) : ℝ)
  have hm1 : (1 : ℝ) ≤ m := by
    dsimp only [m]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hm_pos : 0 < m := by linarith
  have hu_pos : 0 < a * m ^ s := mul_pos ha (Real.rpow_pos_of_pos hm_pos s)
  have hexp_ge : (a * m ^ s) ^ N / (N.factorial : ℝ) ≤ Real.exp (a * m ^ s) :=
    Real.pow_div_factorial_le_exp (a * m ^ s) hu_pos.le N
  have hfac_pos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hexp_le : Real.exp (-a * m ^ s) ≤ (N.factorial : ℝ) / (a * m ^ s) ^ N := by
    have hneg : -a * m ^ s = -(a * m ^ s) := by ring
    rw [hneg, Real.exp_neg, inv_eq_one_div]
    rw [div_le_div_iff₀ (Real.exp_pos _) (pow_pos hu_pos N)]
    have hmul := mul_le_mul_of_nonneg_left hexp_ge hfac_pos.le
    have hsimp : (N.factorial : ℝ) * ((a * m ^ s) ^ N / (N.factorial : ℝ)) = (a * m ^ s) ^ N := by
      field_simp [hfac_pos.ne']
    linarith
  have hpow_ge : a ^ N * m ^ 2 ≤ (a * m ^ s) ^ N := by
    rw [mul_pow, ← Real.rpow_natCast (m ^ s) N, ← Real.rpow_mul hm_pos.le]
    have hms : m ^ (2 : ℝ) ≤ m ^ (s * (N : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    have hm2 : m ^ (2 : ℝ) = m ^ (2 : ℕ) := Real.rpow_natCast m 2
    rw [hm2] at hms
    exact mul_le_mul_of_nonneg_left hms (pow_nonneg ha.le N)
  calc Real.exp (-a * m ^ s)
      ≤ (N.factorial : ℝ) / (a * m ^ s) ^ N := hexp_le
    _ ≤ (N.factorial : ℝ) / (a ^ N * m ^ 2) :=
        div_le_div_of_nonneg_left hfac_pos.le (by positivity) hpow_ge
    _ = C * (m ^ 2)⁻¹ := by
        dsimp only [C]
        field_simp [ha.ne', hm_pos.ne']

private lemma summable_pi_prod {α : Type*} (f : α → ℝ) (hf_nn : ∀ x, 0 ≤ f x) (hf : Summable f)
    (d : ℕ) : Summable (fun m : Fin d → α => ∏ j : Fin d, f (m j)) := by
  induction d with
  | zero => exact summable_of_hasFiniteSupport (Set.toFinite _)
  | succ d ih =>
      have h1 : (0 : α → ℝ) ≤ f := hf_nn
      have h2 : (0 : (Fin d → α) → ℝ) ≤ (fun m => ∏ j : Fin d, f (m j)) :=
        fun _ => Finset.prod_nonneg fun _ _ => hf_nn _
      have hprod := Summable.mul_of_nonneg hf ih h1 h2
      let e : α × (Fin d → α) ≃ (Fin (d + 1) → α) := Fin.consEquiv (fun _ : Fin (d + 1) => α)
      refine (e.summable_iff (f := fun m : Fin (d + 1) → α => ∏ j : Fin (d + 1), f (m j))).mp ?_
      refine hprod.congr fun p => ?_
      change f p.1 * ∏ j : Fin d, f (p.2 j) = ∏ j : Fin (d + 1), f (Fin.cons (α := fun _ => α) p.1 p.2 j)
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]

private lemma summable_exp_neg_l1_rpow {d : ℕ} (hd : 1 ≤ d) {c s : ℝ}
    (hc : 0 < c) (hs : 0 < s) :
    Summable (fun m : Fin d → ℤ => Real.exp (-c * (∑ j : Fin d, |(m j : ℝ)|) ^ s)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have h1d : Summable (fun n : ℤ => Real.exp (-(c / (d : ℝ)) * |(n : ℝ)| ^ s)) :=
    summable_exp_neg_rpow_int (div_pos hc hd_pos) hs
  have hdom := summable_pi_prod (fun n : ℤ => Real.exp (-(c / (d : ℝ)) * |(n : ℝ)| ^ s))
    (fun _ => (Real.exp_pos _).le) h1d d
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun m => ?_) hdom
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  set S : ℝ := ∑ j : Fin d, |(m j : ℝ)|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hsum_le : (∑ j : Fin d, |(m j : ℝ)| ^ s) ≤ (d : ℝ) * S ^ s := by
    calc (∑ j : Fin d, |(m j : ℝ)| ^ s)
        ≤ ∑ _j : Fin d, S ^ s := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact Real.rpow_le_rpow (abs_nonneg _)
            (Finset.single_le_sum (f := fun i : Fin d => |(m i : ℝ)|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ j)) hs.le
      _ = (d : ℝ) * S ^ s := by simp
  have hmul : (c / (d : ℝ)) * (∑ j : Fin d, |(m j : ℝ)| ^ s) ≤ c * S ^ s := by
    calc (c / (d : ℝ)) * (∑ j : Fin d, |(m j : ℝ)| ^ s)
        ≤ (c / (d : ℝ)) * ((d : ℝ) * S ^ s) :=
          mul_le_mul_of_nonneg_left hsum_le (div_pos hc hd_pos).le
      _ = c * S ^ s := by field_simp [hd_pos.ne']
  rw [← Finset.mul_sum]
  linarith

private lemma summable_decayW {d : ℕ} (hd : 1 ≤ d) {lam s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 < lam) :
    Summable (decayW (d := d) lam s) :=
  summable_exp_neg_l1_rpow hd (mul_pos hlam (by linarith)) hs0

end SummabilityDecay

section FourierInequality

private lemma summable_of_tsum_ofReal_ne_top {ι : Type*} {f : ι → ℝ}
    (hf_nn : ∀ i, 0 ≤ f i) (hfin : (∑' i, ENNReal.ofReal (f i)) ≠ ⊤) :
    Summable f ∧ ∑' i, f i ≤ (∑' i, ENNReal.ofReal (f i)).toReal := by
  set B : ℝ := (∑' i, ENNReal.ofReal (f i)).toReal
  have hB_eq : ENNReal.ofReal B = ∑' i, ENNReal.ofReal (f i) := ENNReal.ofReal_toReal hfin
  have hfin_le : ∀ S : Finset ι, ∑ i ∈ S, f i ≤ B := by
    intro S
    have hle : ENNReal.ofReal (∑ i ∈ S, f i) ≤ ENNReal.ofReal B := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hf_nn i), hB_eq]
      exact ENNReal.sum_le_tsum S
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle
  have hsum : Summable f := summable_of_sum_le hf_nn hfin_le
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_le⟩

private lemma weighted_cauchy_schwarz_tsum {ι : Type*} {w a : ι → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (ha_nn : ∀ i, 0 ≤ a i)
    (hw_sum : Summable w) (hwa2_sum : Summable (fun i => w i * a i ^ 2)) :
    Summable (fun i => w i * a i) ∧
      (∑' i, w i * a i) ^ 2 ≤ (∑' i, w i) * (∑' i, w i * a i ^ 2) := by
  have hwa_sum : Summable (fun i => w i * a i) := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hw_nn i) (ha_nn i)) (fun i => ?_)
      (hw_sum.add hwa2_sum)
    have h1 : a i ≤ 1 + a i ^ 2 := by nlinarith [sq_nonneg (a i - 1 / 2)]
    have := mul_le_mul_of_nonneg_left h1 (hw_nn i)
    linarith
  refine ⟨hwa_sum, ?_⟩
  have hfin : ∀ S : Finset ι,
      (∑ i ∈ S, w i * a i) ^ 2 ≤ (∑' i, w i) * (∑' i, w i * a i ^ 2) := by
    intro S
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (w i))
      (fun i => Real.sqrt (w i) * a i)
    have hlhs : ∑ i ∈ S, Real.sqrt (w i) * (Real.sqrt (w i) * a i) = ∑ i ∈ S, w i * a i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nn i)]
    have hr1 : ∑ i ∈ S, (Real.sqrt (w i)) ^ 2 = ∑ i ∈ S, w i :=
      Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hw_nn i)
    have hr2 : ∑ i ∈ S, (Real.sqrt (w i) * a i) ^ 2 = ∑ i ∈ S, w i * a i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw_nn i)]
    rw [hlhs, hr1, hr2] at hcs
    have hle1 : ∑ i ∈ S, w i ≤ ∑' i, w i := hw_sum.sum_le_tsum S (fun i _ => hw_nn i)
    have hle2 : ∑ i ∈ S, w i * a i ^ 2 ≤ ∑' i, w i * a i ^ 2 :=
      hwa2_sum.sum_le_tsum S (fun i _ => mul_nonneg (hw_nn i) (sq_nonneg _))
    exact hcs.trans (mul_le_mul hle1 hle2
      (Finset.sum_nonneg fun i _ => mul_nonneg (hw_nn i) (sq_nonneg _))
      (tsum_nonneg hw_nn))
  have htend : Filter.Tendsto (fun S : Finset ι => (∑ i ∈ S, w i * a i) ^ 2)
      Filter.atTop (nhds ((∑' i, w i * a i) ^ 2)) :=
    (continuous_pow 2).continuousAt.tendsto.comp hwa_sum.hasSum
  exact le_of_tendsto htend (Filter.Eventually.of_forall hfin)

private lemma aestronglyMeasurable_tsum_of_ae_summable {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [Countable ι] {F : ι → α → ℂ}
    (hmeas : ∀ i, AEStronglyMeasurable (F i) μ)
    (hsum : ∀ᵐ x ∂μ, Summable (fun i => F i x)) :
    AEStronglyMeasurable (fun x => ∑' i, F i x) μ := by
  classical
  let _ : Encodable ι := Encodable.ofCountable ι
  let s : ℕ → Finset ι := fun n =>
    (Finset.range n).biUnion fun k => (Encodable.decode (α := ι) k).toFinset
  have hfin_meas : ∀ n, AEStronglyMeasurable (fun x => ∑ i ∈ s n, F i x) μ :=
    fun n => Finset.aestronglyMeasurable_fun_sum (s n) (fun i _ => hmeas i)
  have hcofinal : Filter.Tendsto s Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro S
    refine ⟨S.sup (fun i => Encodable.encode i + 1), fun n hn i hi => ?_⟩
    have hlt : Encodable.encode i < n :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((Finset.le_sup (f := fun i => Encodable.encode i + 1) hi).trans hn)
    simp only [s, Finset.mem_biUnion, Finset.mem_range, Option.mem_toFinset]
    exact ⟨Encodable.encode i, hlt, Encodable.encodek i⟩
  have htend : ∀ᵐ x ∂μ, Filter.Tendsto (fun n => ∑ i ∈ s n, F i x) Filter.atTop (nhds (∑' i, F i x)) := by
    filter_upwards [hsum] with x hx
    exact hx.hasSum.comp hcofinal
  exact aestronglyMeasurable_of_tendsto_ae Filter.atTop hfin_meas htend

private lemma continuous_japaneseBracket {d : ℕ} (k : Fin d → ℤ) :
    Continuous (fun η : Fin d → ℝ => japaneseBracket k η) := by
  unfold japaneseBracket l1Norm
  fun_prop

private lemma fourier_gevrey_ineq {d : ℕ} (hd : 1 ≤ d) {s σ lam : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hσ : 0 ≤ σ) (hlam : 0 < lam) :
    let W : ℝ := ∑' m : Fin d → ℤ, decayW lam s m
    0 < (2 : ℝ) ^ (2 * σ + 2) * W ∧
    ∀ (t : ℝ) (rhat : (Fin d → ℤ) → ℂ) (ghat : (Fin d → ℤ) → (Fin d → ℝ) → ℂ),
      MemGevreyF lam σ s t rhat →
      MemGevreyG lam σ s ghat →
      let term : (Fin d → ℤ) → (Fin d → ℝ) → (Fin d → ℤ) → ℂ := fun k η ℓ =>
        ((Real.exp (lam * (japaneseBracket k η) ^ s) * (japaneseBracket k η) ^ σ : ℝ) : ℂ) *
          rhat ℓ * ghat (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)
      (∀ k, ∀ᵐ η ∂volume, Summable (term k η)) ∧
      (∀ k, Integrable (fun η => ‖∑' ℓ, term k η ℓ‖ ^ 2) volume) ∧
      Summable (fun k => ∫ η, ‖∑' ℓ, term k η ℓ‖ ^ 2) ∧
      (∑' k : Fin d → ℤ, ∫ η : Fin d → ℝ, ‖∑' ℓ : Fin d → ℤ, term k η ℓ‖ ^ 2) ≤
        ((2 : ℝ) ^ (2 * σ + 2) * W) * gevreyFNormSq lam σ s t rhat * gevreyGNormSq lam σ s ghat := by
  have hw_sum : Summable (decayW (d := d) lam s) := summable_decayW hd hs0 hs1 hlam
  set W : ℝ := ∑' m : Fin d → ℤ, decayW lam s m
  have hW_pos : 0 < W := by
    have h0 : decayW (d := d) lam s 0 ≤ W :=
      hw_sum.le_tsum 0 (fun m _ => (decayW_pos lam s m).le)
    exact lt_of_lt_of_le (decayW_pos lam s 0) h0
  have hC_pos : 0 < (2 : ℝ) ^ (2 * σ + 2) * W := by positivity
  refine ⟨hC_pos, ?_⟩
  intro t rhat ghat hrF hgG
  dsimp only
  let term : (Fin d → ℤ) → (Fin d → ℝ) → (Fin d → ℤ) → ℂ := fun k η ℓ =>
    ((Real.exp (lam * (japaneseBracket k η) ^ s) * (japaneseBracket k η) ^ σ : ℝ) : ℂ) *
      rhat ℓ * ghat (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)
  let R : (Fin d → ℤ) → ℝ := fun ℓ =>
    ‖rhat ℓ‖ * (japaneseBracket ℓ (fun j => (ℓ j : ℝ) * t)) ^ σ *
      Real.exp (lam * (japaneseBracket ℓ (fun j => (ℓ j : ℝ) * t)) ^ s)
  let G : (Fin d → ℤ) → (Fin d → ℝ) → ℝ := fun m ξ =>
    ‖ghat m ξ‖ * (japaneseBracket m ξ) ^ σ *
      Real.exp (lam * (japaneseBracket m ξ) ^ s)
  have hR_nn : ∀ ℓ, 0 ≤ R ℓ := fun ℓ => by
    dsimp only [R]
    have := japaneseBracket_pos ℓ (fun j => (ℓ j : ℝ) * t)
    positivity
  have hG_nn : ∀ m ξ, 0 ≤ G m ξ := fun m ξ => by
    dsimp only [G]
    have := japaneseBracket_pos m ξ
    positivity
  have hR2_eq : ∀ ℓ, R ℓ ^ 2 =
      ‖rhat ℓ‖ ^ 2 * (japaneseBracket ℓ (fun j => (ℓ j : ℝ) * t)) ^ (2 * σ) *
        Real.exp (2 * lam * (japaneseBracket ℓ (fun j => (ℓ j : ℝ) * t)) ^ s) :=
    fun ℓ => weight_sq_eq lam σ s ℓ _ (rhat ℓ)
  have hG2_eq : ∀ m ξ, G m ξ ^ 2 =
      ‖ghat m ξ‖ ^ 2 * (japaneseBracket m ξ) ^ (2 * σ) *
        Real.exp (2 * lam * (japaneseBracket m ξ) ^ s) :=
    fun m ξ => weight_sq_eq lam σ s m ξ (ghat m ξ)
  have hR2_sum : Summable (fun ℓ => R ℓ ^ 2) := by
    unfold MemGevreyF at hrF
    simpa only [hR2_eq] using hrF
  have hF_eq : ∑' ℓ, R ℓ ^ 2 = gevreyFNormSq lam σ s t rhat := by
    unfold gevreyFNormSq
    congr 1; ext ℓ; exact hR2_eq ℓ
  have hF_nn : 0 ≤ gevreyFNormSq lam σ s t rhat := by
    rw [← hF_eq]; exact tsum_nonneg fun _ => sq_nonneg _
  have hG2_int : ∀ m, Integrable (fun ξ => G m ξ ^ 2) volume := fun m => by
    simpa only [hG2_eq] using hgG.2.1 m
  have hG2_sum : Summable (fun m => ∫ ξ, G m ξ ^ 2) := by
    simpa only [hG2_eq] using hgG.2.2
  have hG_eq : ∑' m, ∫ ξ, G m ξ ^ 2 = gevreyGNormSq lam σ s ghat := by
    unfold gevreyGNormSq
    congr 1; ext m; congr 1; ext ξ; exact hG2_eq m ξ
  have hG_nn_tot : 0 ≤ gevreyGNormSq lam σ s ghat := by
    rw [← hG_eq]
    exact tsum_nonneg fun m => integral_nonneg fun ξ => sq_nonneg _
  have hG_meas : ∀ m, AEMeasurable (fun ξ => ENNReal.ofReal (G m ξ ^ 2)) volume :=
    fun m => (hG2_int m).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hG_lint : ∀ m, ∫⁻ ξ, ENNReal.ofReal (G m ξ ^ 2) ∂volume = ENNReal.ofReal (∫ ξ, G m ξ ^ 2) :=
    fun m => (ofReal_integral_eq_lintegral_ofReal (hG2_int m)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
  have hG_tsum_enn : (∑' m : Fin d → ℤ, ∫⁻ ξ, ENNReal.ofReal (G m ξ ^ 2) ∂volume) =
      ENNReal.ofReal (gevreyGNormSq lam σ s ghat) := by
    simp_rw [hG_lint]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => integral_nonneg fun _ => sq_nonneg _) hG2_sum, hG_eq]
  have hF_tsum_enn : (∑' ℓ : Fin d → ℤ, ENNReal.ofReal (R ℓ ^ 2)) =
      ENNReal.ofReal (gevreyFNormSq lam σ s t rhat) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hR2_sum, hF_eq]
  -- Define the two ENNReal majorants A_enn and B_enn
  let A_enn : (Fin d → ℤ) → (Fin d → ℝ) → ENNReal := fun k η =>
    ∑' ℓ : Fin d → ℤ, ENNReal.ofReal
      (decayW lam s ℓ * R ℓ ^ 2 * G (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t) ^ 2)
  let B_enn : (Fin d → ℤ) → (Fin d → ℝ) → ENNReal := fun k η =>
    ∑' m : Fin d → ℤ, ENNReal.ofReal
      (decayW lam s m * R (k - m) ^ 2 * G m (fun j => η j - ((k - m) j : ℝ) * t) ^ 2)
  have hshift_meas : ∀ (m : Fin d → ℤ) (v : Fin d → ℝ),
      AEMeasurable (fun η : Fin d → ℝ => ENNReal.ofReal (G m (fun j => η j - v j) ^ 2)) volume := by
    intro m v
    exact (hG_meas m).comp_quasiMeasurePreserving (measurePreserving_sub_right volume v).quasiMeasurePreserving
  have hshift_lint : ∀ (m : Fin d → ℤ) (v : Fin d → ℝ),
      ∫⁻ η : Fin d → ℝ, ENNReal.ofReal (G m (fun j => η j - v j) ^ 2) ∂volume =
        ∫⁻ ξ : Fin d → ℝ, ENNReal.ofReal (G m ξ ^ 2) ∂volume := by
    intro m v
    have hfun : (fun η : Fin d → ℝ => ENNReal.ofReal (G m (fun j => η j - v j) ^ 2)) =
        (fun η : Fin d → ℝ => ENNReal.ofReal (G m (η - v) ^ 2)) := rfl
    rw [hfun]
    exact lintegral_sub_right_eq_self (fun ξ => ENNReal.ofReal (G m ξ ^ 2)) v
  have hA_term_meas : ∀ k ℓ, AEMeasurable (fun η : Fin d → ℝ =>
      ENNReal.ofReal (decayW lam s ℓ * R ℓ ^ 2 *
        G (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t) ^ 2)) volume := by
    intro k ℓ
    have hrewrite : (fun η : Fin d → ℝ =>
        ENNReal.ofReal (decayW lam s ℓ * R ℓ ^ 2 *
          G (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t) ^ 2)) =
        (fun η : Fin d → ℝ =>
          ENNReal.ofReal (decayW lam s ℓ * R ℓ ^ 2) *
            ENNReal.ofReal (G (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t) ^ 2)) := by
      ext η
      exact ENNReal.ofReal_mul (mul_nonneg (decayW_pos lam s ℓ).le (sq_nonneg _))
    rw [hrewrite]
    exact (hshift_meas (k - ℓ) _).const_mul _
  have hB_term_meas : ∀ k m, AEMeasurable (fun η : Fin d → ℝ =>
      ENNReal.ofReal (decayW lam s m * R (k - m) ^ 2 *
        G m (fun j => η j - ((k - m) j : ℝ) * t) ^ 2)) volume := by
    intro k m
    have hrewrite : (fun η : Fin d → ℝ =>
        ENNReal.ofReal (decayW lam s m * R (k - m) ^ 2 *
          G m (fun j => η j - ((k - m) j : ℝ) * t) ^ 2)) =
        (fun η : Fin d → ℝ =>
          ENNReal.ofReal (decayW lam s m * R (k - m) ^ 2) *
            ENNReal.ofReal (G m (fun j => η j - ((k - m) j : ℝ) * t) ^ 2)) := by
      ext η
      exact ENNReal.ofReal_mul (mul_nonneg (decayW_pos lam s m).le (sq_nonneg _))
    rw [hrewrite]
    exact (hshift_meas m _).const_mul _
  have hA_meas : ∀ k, AEMeasurable (A_enn k) volume :=
    fun k => AEMeasurable.tsum (fun ℓ => hA_term_meas k ℓ)
  have hB_meas : ∀ k, AEMeasurable (B_enn k) volume :=
    fun k => AEMeasurable.tsum (fun m => hB_term_meas k m)
  -- Tonelli bound for A_enn
  have hA_tot : (∑' k : Fin d → ℤ, ∫⁻ η : Fin d → ℝ, A_enn k η ∂volume) ≤
      ENNReal.ofReal (gevreyFNormSq lam σ s t rhat * gevreyGNormSq lam σ s ghat) := by
    have hstep1 : ∀ k, ∫⁻ η, A_enn k η ∂volume =
        ∑' ℓ, ENNReal.ofReal (decayW lam s ℓ * R ℓ ^ 2) *
          ∫⁻ ξ, ENNReal.ofReal (G (k - ℓ) ξ ^ 2) ∂volume := by
      intro k
      dsimp only [A_enn]
      rw [lintegral_tsum (fun ℓ => hA_term_meas k ℓ)]
      congr 1; ext ℓ
      have hmul : ∀ η : Fin d → ℝ,
          ENNReal.ofReal (decayW lam s ℓ * R ℓ ^ 2 *
            G (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t) ^ 2) =
          ENNReal.ofReal (decayW lam s ℓ * R ℓ ^ 2) *
            ENNReal.ofReal (G (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t) ^ 2) :=
        fun η => ENNReal.ofReal_mul (mul_nonneg (decayW_pos lam s ℓ).le (sq_nonneg _))
      simp_rw [hmul]
      rw [lintegral_const_mul'' _ (hshift_meas (k - ℓ) _)]
      rw [hshift_lint (k - ℓ) (fun j => (ℓ j : ℝ) * t)]
    simp_rw [hstep1]
    rw [ENNReal.tsum_comm]
    have hinner : ∀ ℓ : Fin d → ℤ,
        (∑' k : Fin d → ℤ, ENNReal.ofReal (decayW lam s ℓ * R ℓ ^ 2) *
          ∫⁻ ξ, ENNReal.ofReal (G (k - ℓ) ξ ^ 2) ∂volume) =
        ENNReal.ofReal (decayW lam s ℓ * R ℓ ^ 2) *
          ENNReal.ofReal (gevreyGNormSq lam σ s ghat) := by
      intro ℓ
      rw [ENNReal.tsum_mul_left]
      congr 1
      have hsub := Equiv.tsum_eq (Equiv.subRight ℓ)
        (fun m : Fin d → ℤ => ∫⁻ ξ, ENNReal.ofReal (G m ξ ^ 2) ∂volume)
      simpa [hG_tsum_enn] using hsub
    simp_rw [hinner]
    rw [ENNReal.tsum_mul_right]
    have hF_le : (∑' ℓ, ENNReal.ofReal (decayW lam s ℓ * R ℓ ^ 2)) ≤
        ENNReal.ofReal (gevreyFNormSq lam σ s t rhat) := by
      rw [← hF_tsum_enn]
      refine ENNReal.tsum_le_tsum fun ℓ => ENNReal.ofReal_le_ofReal ?_
      have hw1 := decayW_le_one hlam hs1 ℓ
      nlinarith [sq_nonneg (R ℓ)]
    calc (∑' ℓ, ENNReal.ofReal (decayW lam s ℓ * R ℓ ^ 2)) *
          ENNReal.ofReal (gevreyGNormSq lam σ s ghat)
        ≤ ENNReal.ofReal (gevreyFNormSq lam σ s t rhat) *
            ENNReal.ofReal (gevreyGNormSq lam σ s ghat) := by gcongr
      _ = ENNReal.ofReal (gevreyFNormSq lam σ s t rhat * gevreyGNormSq lam σ s ghat) :=
          (ENNReal.ofReal_mul hF_nn).symm
  -- Tonelli bound for B_enn
  have hB_tot : (∑' k : Fin d → ℤ, ∫⁻ η : Fin d → ℝ, B_enn k η ∂volume) ≤
      ENNReal.ofReal (gevreyFNormSq lam σ s t rhat * gevreyGNormSq lam σ s ghat) := by
    have hstep1 : ∀ k, ∫⁻ η, B_enn k η ∂volume =
        ∑' m, ENNReal.ofReal (decayW lam s m * R (k - m) ^ 2) *
          ∫⁻ ξ, ENNReal.ofReal (G m ξ ^ 2) ∂volume := by
      intro k
      dsimp only [B_enn]
      rw [lintegral_tsum (fun m => hB_term_meas k m)]
      congr 1; ext m
      have hmul : ∀ η : Fin d → ℝ,
          ENNReal.ofReal (decayW lam s m * R (k - m) ^ 2 *
            G m (fun j => η j - ((k - m) j : ℝ) * t) ^ 2) =
          ENNReal.ofReal (decayW lam s m * R (k - m) ^ 2) *
            ENNReal.ofReal (G m (fun j => η j - ((k - m) j : ℝ) * t) ^ 2) :=
        fun η => ENNReal.ofReal_mul (mul_nonneg (decayW_pos lam s m).le (sq_nonneg _))
      simp_rw [hmul]
      rw [lintegral_const_mul'' _ (hshift_meas m _)]
      rw [hshift_lint m (fun j => ((k - m) j : ℝ) * t)]
    simp_rw [hstep1]
    rw [ENNReal.tsum_comm]
    have hinner : ∀ m : Fin d → ℤ,
        (∑' k : Fin d → ℤ, ENNReal.ofReal (decayW lam s m * R (k - m) ^ 2) *
          ∫⁻ ξ, ENNReal.ofReal (G m ξ ^ 2) ∂volume) =
        ENNReal.ofReal (decayW lam s m) * ENNReal.ofReal (gevreyFNormSq lam σ s t rhat) *
          ∫⁻ ξ, ENNReal.ofReal (G m ξ ^ 2) ∂volume := by
      intro m
      have hsplit : ∀ k : Fin d → ℤ,
          ENNReal.ofReal (decayW lam s m * R (k - m) ^ 2) *
            ∫⁻ ξ, ENNReal.ofReal (G m ξ ^ 2) ∂volume =
          ENNReal.ofReal (R (k - m) ^ 2) *
            (ENNReal.ofReal (decayW lam s m) * ∫⁻ ξ, ENNReal.ofReal (G m ξ ^ 2) ∂volume) := by
        intro k
        rw [ENNReal.ofReal_mul (decayW_pos lam s m).le]
        ring
      simp_rw [hsplit]
      rw [ENNReal.tsum_mul_right]
      have hsub : (∑' k : Fin d → ℤ, ENNReal.ofReal (R (k - m) ^ 2)) =
          ∑' ℓ : Fin d → ℤ, ENNReal.ofReal (R ℓ ^ 2) :=
        Equiv.tsum_eq (Equiv.subRight m) (fun ℓ : Fin d → ℤ => ENNReal.ofReal (R ℓ ^ 2))
      rw [hsub, hF_tsum_enn]
      ring
    simp_rw [hinner]
    have hB_le : (∑' m : Fin d → ℤ, ENNReal.ofReal (decayW lam s m) *
          ENNReal.ofReal (gevreyFNormSq lam σ s t rhat) *
          ∫⁻ ξ, ENNReal.ofReal (G m ξ ^ 2) ∂volume) ≤
        ENNReal.ofReal (gevreyFNormSq lam σ s t rhat) *
          ∑' m : Fin d → ℤ, ∫⁻ ξ, ENNReal.ofReal (G m ξ ^ 2) ∂volume := by
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun m => ?_
      have hw1 : ENNReal.ofReal (decayW lam s m) ≤ 1 := by
        simpa using ENNReal.ofReal_le_ofReal (decayW_le_one hlam hs1 m)
      calc ENNReal.ofReal (decayW lam s m) * ENNReal.ofReal (gevreyFNormSq lam σ s t rhat) *
              ∫⁻ ξ, ENNReal.ofReal (G m ξ ^ 2) ∂volume
          ≤ 1 * ENNReal.ofReal (gevreyFNormSq lam σ s t rhat) *
              ∫⁻ ξ, ENNReal.ofReal (G m ξ ^ 2) ∂volume := by gcongr
        _ = ENNReal.ofReal (gevreyFNormSq lam σ s t rhat) *
              ∫⁻ ξ, ENNReal.ofReal (G m ξ ^ 2) ∂volume := by ring
    exact hB_le.trans (by rw [hG_tsum_enn, ← ENNReal.ofReal_mul hF_nn])
  -- Each k has finite lintegral of A_enn + B_enn
  have hAB_k_fin : ∀ k, ∫⁻ η, (A_enn k η + B_enn k η) ∂volume ≠ ⊤ := by
    intro k
    rw [lintegral_add_left' (hA_meas k)]
    have hAk : ∫⁻ η, A_enn k η ∂volume ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.le_tsum k).trans hA_tot)
    have hBk : ∫⁻ η, B_enn k η ∂volume ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.le_tsum k).trans hB_tot)
    exact ENNReal.add_ne_top.mpr ⟨hAk, hBk⟩
  -- Pointwise norm bound and a.e. summability + Cauchy-Schwarz
  have hpt : ∀ k η, A_enn k η < ⊤ → B_enn k η < ⊤ →
      Summable (term k η) ∧
      ENNReal.ofReal (‖∑' ℓ, term k η ℓ‖ ^ 2) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (2 * σ + 1) * W) * (A_enn k η + B_enn k η) := by
    intro k η hA_lt hB_lt
    have hA_sum := summable_of_tsum_ofReal_ne_top
      (fun ℓ => mul_nonneg (mul_nonneg (decayW_pos lam s ℓ).le (sq_nonneg _)) (sq_nonneg _))
      hA_lt.ne
    have hB_sum := summable_of_tsum_ofReal_ne_top
      (fun m => mul_nonneg (mul_nonneg (decayW_pos lam s m).le (sq_nonneg _)) (sq_nonneg _))
      hB_lt.ne
    have hA_cs := weighted_cauchy_schwarz_tsum
      (w := decayW lam s)
      (a := fun ℓ => R ℓ * G (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t))
      (fun ℓ => (decayW_pos lam s ℓ).le)
      (fun ℓ => mul_nonneg (hR_nn ℓ) (hG_nn _ _))
      hw_sum
      (hA_sum.1.congr fun ℓ => by ring)
    have hB_cs := weighted_cauchy_schwarz_tsum
      (w := decayW lam s)
      (a := fun m => R (k - m) * G m (fun j => η j - ((k - m) j : ℝ) * t))
      (fun m => (decayW_pos lam s m).le)
      (fun m => mul_nonneg (hR_nn _) (hG_nn _ _))
      hw_sum
      (hB_sum.1.congr fun m => by ring)
    -- Reindex B's sum from m to ℓ = k - m via Equiv.subLeft k
    let ek : (Fin d → ℤ) ≃ (Fin d → ℤ) := Equiv.subLeft k
    have hB_cs_ℓ : Summable (fun ℓ => decayW lam s (k - ℓ) *
        (R ℓ * G (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t))) := by
      have h := (ek.summable_iff).mpr hB_cs.1
      refine h.congr fun ℓ => ?_
      simp [ek]
    have hB_tsum_eq : (∑' ℓ, decayW lam s (k - ℓ) *
        (R ℓ * G (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t))) =
        ∑' m, decayW lam s m * (R (k - m) * G m (fun j => η j - ((k - m) j : ℝ) * t)) := by
      have h := Equiv.tsum_eq ek (fun m => decayW lam s m *
        (R (k - m) * G m (fun j => η j - ((k - m) j : ℝ) * t)))
      simpa [ek] using h
    -- Pointwise norm of term k η ℓ
    have hnorm_le : ∀ ℓ, ‖term k η ℓ‖ ≤
        (2 : ℝ) ^ σ * (decayW lam s ℓ * (R ℓ * G (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)) +
          decayW lam s (k - ℓ) * (R ℓ * G (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t))) := by
      intro ℓ
      have hwpt := gevrey_weight_pointwise hs0 hs1 hσ hlam k ℓ η t
      have hpos_w : 0 ≤ Real.exp (lam * (japaneseBracket k η) ^ s) * (japaneseBracket k η) ^ σ :=
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (japaneseBracket_pos k η).le σ)
      have hnt : ‖term k η ℓ‖ =
          (Real.exp (lam * (japaneseBracket k η) ^ s) * (japaneseBracket k η) ^ σ) *
            ‖rhat ℓ‖ * ‖ghat (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)‖ := by
        dsimp only [term]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos_w]
      rw [hnt]
      have hmul := mul_le_mul_of_nonneg_right hwpt
        (mul_nonneg (norm_nonneg (rhat ℓ)) (norm_nonneg (ghat (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t))))
      have hsimp :
          ((2 : ℝ) ^ σ * (decayW lam s ℓ + decayW lam s (k - ℓ)) *
            (Real.exp (lam * (japaneseBracket ℓ (fun j => (ℓ j : ℝ) * t)) ^ s) *
              (japaneseBracket ℓ (fun j => (ℓ j : ℝ) * t)) ^ σ) *
            (Real.exp (lam * (japaneseBracket (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)) ^ s) *
              (japaneseBracket (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)) ^ σ)) *
            (‖rhat ℓ‖ * ‖ghat (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)‖) =
          (2 : ℝ) ^ σ * (decayW lam s ℓ * (R ℓ * G (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)) +
            decayW lam s (k - ℓ) * (R ℓ * G (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t))) := by
        dsimp only [R, G]; ring
      linarith
    have hdom_sum : Summable (fun ℓ => (2 : ℝ) ^ σ *
        (decayW lam s ℓ * (R ℓ * G (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)) +
          decayW lam s (k - ℓ) * (R ℓ * G (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)))) :=
      (hA_cs.1.add hB_cs_ℓ).mul_left ((2 : ℝ) ^ σ)
    have hnorm_sum : Summable (fun ℓ => ‖term k η ℓ‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hdom_sum
    have hterm_sum : Summable (term k η) := hnorm_sum.of_norm
    refine ⟨hterm_sum, ?_⟩
    set S1 := ∑' ℓ, decayW lam s ℓ * (R ℓ * G (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t))
    set S2 := ∑' m, decayW lam s m * (R (k - m) * G m (fun j => η j - ((k - m) j : ℝ) * t))
    have hS1_nn : 0 ≤ S1 := tsum_nonneg fun ℓ =>
      mul_nonneg (decayW_pos lam s ℓ).le (mul_nonneg (hR_nn ℓ) (hG_nn _ _))
    have hS2_nn : 0 ≤ S2 := tsum_nonneg fun m =>
      mul_nonneg (decayW_pos lam s m).le (mul_nonneg (hR_nn _) (hG_nn _ _))
    have hnorm_tsum : ‖∑' ℓ, term k η ℓ‖ ≤ (2 : ℝ) ^ σ * (S1 + S2) := by
      calc ‖∑' ℓ, term k η ℓ‖
          ≤ ∑' ℓ, ‖term k η ℓ‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' ℓ, (2 : ℝ) ^ σ *
              (decayW lam s ℓ * (R ℓ * G (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)) +
                decayW lam s (k - ℓ) * (R ℓ * G (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t))) :=
            hnorm_sum.tsum_le_tsum hnorm_le hdom_sum
        _ = (2 : ℝ) ^ σ * (S1 + S2) := by
            rw [tsum_mul_left, hA_cs.1.tsum_add hB_cs_ℓ, hB_tsum_eq]
    have hsq_real : ‖∑' ℓ, term k η ℓ‖ ^ 2 ≤
        ((2 : ℝ) ^ (2 * σ + 1) * W) * ((A_enn k η).toReal + (B_enn k η).toReal) := by
      have h2pow : ((2 : ℝ) ^ σ) ^ 2 * 2 = (2 : ℝ) ^ (2 * σ + 1) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ σ) 2, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
        ring_nf
      have hS1_sq : S1 ^ 2 ≤ W * (A_enn k η).toReal := by
        have h1 := hA_cs.2
        have heq : (∑' ℓ, decayW lam s ℓ * (R ℓ * G (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)) ^ 2) =
            ∑' ℓ, decayW lam s ℓ * R ℓ ^ 2 * G (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t) ^ 2 := by
          congr 1; ext ℓ; ring
        rw [heq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hA_sum.2 hW_pos.le)
      have hS2_sq : S2 ^ 2 ≤ W * (B_enn k η).toReal := by
        have h1 := hB_cs.2
        have heq : (∑' m, decayW lam s m * (R (k - m) * G m (fun j => η j - ((k - m) j : ℝ) * t)) ^ 2) =
            ∑' m, decayW lam s m * R (k - m) ^ 2 * G m (fun j => η j - ((k - m) j : ℝ) * t) ^ 2 := by
          congr 1; ext m; ring
        rw [heq] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hB_sum.2 hW_pos.le)
      have hsq1 : ‖∑' ℓ, term k η ℓ‖ ^ 2 ≤ ((2 : ℝ) ^ σ * (S1 + S2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_tsum 2
      have hsq2 : (S1 + S2) ^ 2 ≤ 2 * (S1 ^ 2 + S2 ^ 2) := by nlinarith [sq_nonneg (S1 - S2)]
      calc ‖∑' ℓ, term k η ℓ‖ ^ 2
          ≤ ((2 : ℝ) ^ σ) ^ 2 * (S1 + S2) ^ 2 := by linarith [mul_pow ((2 : ℝ) ^ σ) (S1 + S2) 2]
        _ ≤ ((2 : ℝ) ^ σ) ^ 2 * (2 * (S1 ^ 2 + S2 ^ 2)) := by
            exact mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
        _ = (2 : ℝ) ^ (2 * σ + 1) * (S1 ^ 2 + S2 ^ 2) := by rw [← h2pow]; ring
        _ ≤ (2 : ℝ) ^ (2 * σ + 1) * (W * (A_enn k η).toReal + W * (B_enn k η).toReal) := by
            exact mul_le_mul_of_nonneg_left (add_le_add hS1_sq hS2_sq) (by positivity)
        _ = ((2 : ℝ) ^ (2 * σ + 1) * W) * ((A_enn k η).toReal + (B_enn k η).toReal) := by ring
    calc ENNReal.ofReal (‖∑' ℓ, term k η ℓ‖ ^ 2)
        ≤ ENNReal.ofReal (((2 : ℝ) ^ (2 * σ + 1) * W) * ((A_enn k η).toReal + (B_enn k η).toReal)) :=
          ENNReal.ofReal_le_ofReal hsq_real
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * σ + 1) * W) *
            (ENNReal.ofReal (A_enn k η).toReal + ENNReal.ofReal (B_enn k η).toReal) := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * σ + 1) * W) * (A_enn k η + B_enn k η) := by
          rw [ENNReal.ofReal_toReal hA_lt.ne, ENNReal.ofReal_toReal hB_lt.ne]
  -- Extract a.e. finiteness of A_enn and B_enn
  have hAB_ae : ∀ k, ∀ᵐ η ∂volume, A_enn k η < ⊤ ∧ B_enn k η < ⊤ := by
    intro k
    have hlt := ae_lt_top' ((hA_meas k).add (hB_meas k)) (hAB_k_fin k)
    filter_upwards [hlt] with η hη
    exact ⟨lt_of_le_of_lt le_self_add hη, lt_of_le_of_lt le_add_self hη⟩
  have h_ae_sum : ∀ k, ∀ᵐ η ∂volume, Summable (term k η) := by
    intro k
    filter_upwards [hAB_ae k] with η hη
    exact (hpt k η hη.1 hη.2).1
  have h_term_meas : ∀ k ℓ, AEStronglyMeasurable (fun η => term k η ℓ) volume := by
    intro k ℓ
    have h1 : Continuous (fun η : Fin d → ℝ =>
        ((Real.exp (lam * (japaneseBracket k η) ^ s) * (japaneseBracket k η) ^ σ : ℝ) : ℂ) * rhat ℓ) := by
      have hc := continuous_japaneseBracket k
      have hcs : Continuous (fun η : Fin d → ℝ => (japaneseBracket k η) ^ s) :=
        hc.rpow_const fun η => Or.inl (japaneseBracket_pos k η).ne'
      have hcσ : Continuous (fun η : Fin d → ℝ => (japaneseBracket k η) ^ σ) :=
        hc.rpow_const fun η => Or.inl (japaneseBracket_pos k η).ne'
      exact (Complex.continuous_ofReal.comp ((Real.continuous_exp.comp (continuous_const.mul hcs)).mul hcσ)).mul
        continuous_const
    have h2 : AEStronglyMeasurable (fun η : Fin d → ℝ => ghat (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)) volume :=
      (hgG.1 (k - ℓ)).comp_measurePreserving (measurePreserving_sub_right volume (fun j => (ℓ j : ℝ) * t))
    exact h1.aestronglyMeasurable.mul h2
  have h_tsum_meas : ∀ k, AEStronglyMeasurable (fun η => ‖∑' ℓ, term k η ℓ‖ ^ 2) volume := by
    intro k
    have hm := aestronglyMeasurable_tsum_of_ae_summable (h_term_meas k) (h_ae_sum k)
    exact (hm.norm).pow 2
  have h_lint_le : ∀ k, ∫⁻ η, ENNReal.ofReal (‖∑' ℓ, term k η ℓ‖ ^ 2) ∂volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ (2 * σ + 1) * W) * ∫⁻ η, (A_enn k η + B_enn k η) ∂volume := by
    intro k
    calc ∫⁻ η, ENNReal.ofReal (‖∑' ℓ, term k η ℓ‖ ^ 2) ∂volume
        ≤ ∫⁻ η, ENNReal.ofReal ((2 : ℝ) ^ (2 * σ + 1) * W) * (A_enn k η + B_enn k η) ∂volume := by
          refine lintegral_mono_ae ?_
          filter_upwards [hAB_ae k] with η hη
          exact (hpt k η hη.1 hη.2).2
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * σ + 1) * W) * ∫⁻ η, (A_enn k η + B_enn k η) ∂volume :=
          lintegral_const_mul'' _ ((hA_meas k).add (hB_meas k))
  have h_int : ∀ k, Integrable (fun η => ‖∑' ℓ, term k η ℓ‖ ^ 2) volume := by
    intro k
    refine ⟨h_tsum_meas k, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    exact lt_of_le_of_lt (h_lint_le k)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr (hAB_k_fin k)))
  have h_enn_sum_le :
      (∑' k : Fin d → ℤ, ENNReal.ofReal (∫ η, ‖∑' ℓ, term k η ℓ‖ ^ 2)) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (2 * σ + 2) * W) *
          gevreyFNormSq lam σ s t rhat * gevreyGNormSq lam σ s ghat) := by
    have hconv : ∀ k, ENNReal.ofReal (∫ η, ‖∑' ℓ, term k η ℓ‖ ^ 2) =
        ∫⁻ η, ENNReal.ofReal (‖∑' ℓ, term k η ℓ‖ ^ 2) ∂volume :=
      fun k => ofReal_integral_eq_lintegral_ofReal (h_int k)
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    simp_rw [hconv]
    calc (∑' k, ∫⁻ η, ENNReal.ofReal (‖∑' ℓ, term k η ℓ‖ ^ 2) ∂volume)
        ≤ ∑' k, ENNReal.ofReal ((2 : ℝ) ^ (2 * σ + 1) * W) * ∫⁻ η, (A_enn k η + B_enn k η) ∂volume :=
          ENNReal.tsum_le_tsum h_lint_le
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * σ + 1) * W) *
            ∑' k, (∫⁻ η, A_enn k η ∂volume + ∫⁻ η, B_enn k η ∂volume) := by
          rw [ENNReal.tsum_mul_left]
          congr 1; congr 1; funext k; exact lintegral_add_left' (hA_meas k) (B_enn k)
      _ = ENNReal.ofReal ((2 : ℝ) ^ (2 * σ + 1) * W) *
            ((∑' k, ∫⁻ η, A_enn k η ∂volume) + ∑' k, ∫⁻ η, B_enn k η ∂volume) := by
          rw [ENNReal.tsum_add]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (2 * σ + 1) * W) *
            (ENNReal.ofReal (gevreyFNormSq lam σ s t rhat * gevreyGNormSq lam σ s ghat) +
              ENNReal.ofReal (gevreyFNormSq lam σ s t rhat * gevreyGNormSq lam σ s ghat)) := by
          gcongr
      _ = ENNReal.ofReal (((2 : ℝ) ^ (2 * σ + 2) * W) *
            gevreyFNormSq lam σ s t rhat * gevreyGNormSq lam σ s ghat) := by
          have h2eq : (2 : ℝ) ^ (2 * σ + 1) * 2 = (2 : ℝ) ^ (2 * σ + 2) := by
            rw [← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
            ring_nf
          rw [← ENNReal.ofReal_add (mul_nonneg hF_nn hG_nn_tot) (mul_nonneg hF_nn hG_nn_tot),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          calc ((2 : ℝ) ^ (2 * σ + 1) * W) *
                (gevreyFNormSq lam σ s t rhat * gevreyGNormSq lam σ s ghat +
                  gevreyFNormSq lam σ s t rhat * gevreyGNormSq lam σ s ghat)
              = ((2 : ℝ) ^ (2 * σ + 1) * 2 * W) *
                  gevreyFNormSq lam σ s t rhat * gevreyGNormSq lam σ s ghat := by ring
            _ = ((2 : ℝ) ^ (2 * σ + 2) * W) *
                  gevreyFNormSq lam σ s t rhat * gevreyGNormSq lam σ s ghat := by rw [h2eq]
  have houter := summable_of_tsum_ofReal_ne_top
    (fun k => integral_nonneg fun _ => sq_nonneg _)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_enn_sum_le)
  have hfinal_le : (∑' k, ∫ η, ‖∑' ℓ, term k η ℓ‖ ^ 2) ≤
      ((2 : ℝ) ^ (2 * σ + 2) * W) * gevreyFNormSq lam σ s t rhat * gevreyGNormSq lam σ s ghat := by
    refine houter.2.trans ?_
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_enn_sum_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at hto
  exact ⟨h_ae_sum, h_int, houter.1, hfinal_le⟩

end FourierInequality

section PhysicalSpace

private lemma torus_periodic_zsmul {d : ℕ} {f : (Fin d → ℝ) → ℂ}
    (hf : ∀ x j, f (Function.update x j (x j + 2 * Real.pi)) = f x)
    (x : Fin d → ℝ) (j : Fin d) (m : ℤ) :
    f (Function.update x j (x j + (m : ℝ) * (2 * Real.pi))) = f x := by
  have hstep_pos : ∀ n : ℕ, f (Function.update x j (x j + (n : ℝ) * (2 * Real.pi))) = f x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : x j + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) =
          (x j + (n : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [h1]
      have h2 := hf (Function.update x j (x j + (n : ℝ) * (2 * Real.pi))) j
      simp only [Function.update_idem, Function.update_self] at h2
      rw [h2, ih]
  have hstep_neg : ∀ n : ℕ, f (Function.update x j (x j - (n : ℝ) * (2 * Real.pi))) = f x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : x j - ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
          x j - (n : ℝ) * (2 * Real.pi) := by push_cast; ring
      have h2 := hf (Function.update x j (x j - ((n + 1 : ℕ) : ℝ) * (2 * Real.pi))) j
      simp only [Function.update_idem, Function.update_self] at h2
      rw [← h2, h1, ih]
  cases m with
  | ofNat n => simpa using hstep_pos n
  | negSucc n =>
    have h1 : x j + ((Int.negSucc n : ℤ) : ℝ) * (2 * Real.pi) =
        x j - ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [h1]
    exact hstep_neg (n + 1)

private lemma torus_periodic_bdd {d : ℕ} {r : (Fin d → ℝ) → ℝ}
    (hr_cont : Continuous r) (hr_per : IsTorusPeriodic r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Fin d → ℝ, |r x| ≤ M := by
  have hcomp : IsCompact (torusCube d) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hne : (torusCube d).Nonempty :=
    ⟨0, fun _ _ => ⟨le_rfl, by positivity⟩⟩
  obtain ⟨x₀, _, hx₀⟩ := hcomp.exists_isMaxOn hne (hr_cont.abs.continuousOn)
  refine ⟨|r x₀|, abs_nonneg _, fun x => ?_⟩
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let shift : Fin d → ℝ := fun j => x j - (⌊x j / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
  have hshift_mem : shift ∈ torusCube d := by
    intro j _
    dsimp only [shift]
    have hfl := Int.floor_le (x j / (2 * Real.pi))
    have hlt := Int.lt_floor_add_one (x j / (2 * Real.pi))
    constructor
    · have := (le_div_iff₀ h2pi_pos).mp hfl; linarith
    · have := (div_lt_iff₀ h2pi_pos).mp hlt; linarith
  have hshift_eq : (r shift : ℂ) = (r x : ℂ) := by
    have hperC : ∀ (y : Fin d → ℝ) (j : Fin d),
        (r (Function.update y j (y j + 2 * Real.pi)) : ℂ) = (r y : ℂ) :=
      fun y j => congrArg Complex.ofReal (hr_per y j)
    suffices h : ∀ (k : ℕ) (hk : k ≤ d),
        (r (fun j : Fin d => if (j : ℕ) < k then shift j else x j) : ℂ) = (r x : ℂ) by
      simpa [Fin.is_lt] using h d le_rfl
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      let j₀ : Fin d := ⟨k, hk⟩
      let y : Fin d → ℝ := fun j => if (j : ℕ) < k then shift j else x j
      have hy_j0 : y j₀ = x j₀ := by simp [y, j₀]
      have hupd : (fun j : Fin d => if (j : ℕ) < k + 1 then shift j else x j) =
          Function.update y j₀ (y j₀ + (-(⌊x j₀ / (2 * Real.pi)⌋) : ℤ) * (2 * Real.pi)) := by
        ext j
        by_cases hje : j = j₀
        · subst hje
          simp [Function.update_self, hy_j0, shift, j₀]
          ring
        · have hjne : (j : ℕ) ≠ k := fun h => hje (Fin.ext h)
          have hiff : (j : ℕ) < k + 1 ↔ (j : ℕ) < k := by omega
          simp [Function.update_of_ne hje, y, hiff]
      rw [hupd, torus_periodic_zsmul (f := fun z => (r z : ℂ)) hperC y j₀ _, ih (Nat.le_of_succ_le hk)]
  have hr_eq : r shift = r x := Complex.ofReal_injective hshift_eq
  rw [← hr_eq]
  exact hx₀ hshift_mem

private lemma summable_norm_torusFourier {d : ℕ} (hd : 1 ≤ d) {lam σ s t : ℝ}
    (hs0 : 0 < s) (hσ : 0 ≤ σ) (hlam : 0 < lam)
    {rhat : (Fin d → ℤ) → ℂ} (hrF : MemGevreyF lam σ s t rhat) :
    Summable (fun ℓ : Fin d → ℤ => ‖rhat ℓ‖) := by
  have hdec : Summable (fun ℓ : Fin d → ℤ => Real.exp (-(2 * lam) * (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s)) :=
    summable_exp_neg_l1_rpow hd (by linarith) hs0
  have hdom : Summable (fun ℓ : Fin d → ℤ =>
      (Real.exp (-(2 * lam) * (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s) +
        ‖rhat ℓ‖ ^ 2 * (japaneseBracket ℓ (fun j => (ℓ j : ℝ) * t)) ^ (2 * σ) *
          Real.exp (2 * lam * (japaneseBracket ℓ (fun j => (ℓ j : ℝ) * t)) ^ s)) / 2) :=
    (hdec.add hrF).div_const 2
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ℓ => ?_) hdom
  set X := japaneseBracket ℓ (fun j => (ℓ j : ℝ) * t)
  have hX1 : 1 ≤ X := japaneseBracket_ge_one _ _
  have hXσ : 1 ≤ X ^ (2 * σ) := Real.one_le_rpow hX1 (by linarith)
  have hS_le : (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s ≤ X ^ s :=
    Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => abs_nonneg _) (sum_abs_le_bracket _ _) hs0.le
  have ha_ge : Real.exp (lam * (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s) ≤ Real.exp (lam * X ^ s) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hprod : ‖rhat ℓ‖ = Real.exp (-lam * (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s) *
      (‖rhat ℓ‖ * Real.exp (lam * (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s)) := by
    have : Real.exp (-lam * (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s) *
        Real.exp (lam * (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s) = 1 := by
      rw [← Real.exp_add]; simp
    calc ‖rhat ℓ‖ = 1 * ‖rhat ℓ‖ := (one_mul _).symm
      _ = (Real.exp (-lam * (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s) *
            Real.exp (lam * (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s)) * ‖rhat ℓ‖ := by rw [this]
      _ = Real.exp (-lam * (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s) *
            (‖rhat ℓ‖ * Real.exp (lam * (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s)) := by ring
  have hamgm : ‖rhat ℓ‖ ≤
      (Real.exp (-lam * (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s) ^ 2 +
        (‖rhat ℓ‖ * Real.exp (lam * (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s)) ^ 2) / 2 := by
    nth_rw 1 [hprod]
    nlinarith [sq_nonneg (Real.exp (-lam * (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s) -
      ‖rhat ℓ‖ * Real.exp (lam * (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s))]
  have hsq1 : Real.exp (-lam * (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s) ^ 2 =
      Real.exp (-(2 * lam) * (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq2 : (‖rhat ℓ‖ * Real.exp (lam * (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s)) ^ 2 ≤
      ‖rhat ℓ‖ ^ 2 * X ^ (2 * σ) * Real.exp (2 * lam * X ^ s) := by
    have h1 : Real.exp (lam * (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s) ^ 2 ≤ Real.exp (2 * lam * X ^ s) := by
      rw [sq, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    rw [mul_pow]
    calc ‖rhat ℓ‖ ^ 2 * Real.exp (lam * (∑ j : Fin d, |(ℓ j : ℝ)|) ^ s) ^ 2
        ≤ ‖rhat ℓ‖ ^ 2 * Real.exp (2 * lam * X ^ s) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ ≤ ‖rhat ℓ‖ ^ 2 * X ^ (2 * σ) * Real.exp (2 * lam * X ^ s) := by
          have : ‖rhat ℓ‖ ^ 2 ≤ ‖rhat ℓ‖ ^ 2 * X ^ (2 * σ) :=
            le_mul_of_one_le_right (sq_nonneg _) hXσ
          exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
  linarith

private lemma torus_fourier_inversion_1d (g : ℝ → ℂ)
    (hg_cont : Continuous g)
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_sum : Summable (fun k : ℤ =>
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ y in Set.Icc (0 : ℝ) (2 * Real.pi),
          g y * Complex.exp (-Complex.I * (((k : ℝ) * y : ℝ) : ℂ))))
    (x : ℝ) :
    g x = ∑' k : ℤ,
      ((2 * Real.pi : ℂ)⁻¹ *
        ∫ y in Set.Icc (0 : ℝ) (2 * Real.pi),
          g y * Complex.exp (-Complex.I * (((k : ℝ) * y : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (((k : ℝ) * x : ℝ) : ℂ)) := by
  have : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hlift_cont : Continuous (hg_per.lift) := continuous_quot_lift _ hg_cont
  let G : C(AddCircle (2 * Real.pi), ℂ) := ⟨hg_per.lift, hlift_cont⟩
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  have hcoeff : ∀ k : ℤ,
      fourierCoeff G k = (2 * Real.pi : ℂ)⁻¹ *
        ∫ y in Set.Icc (0 : ℝ) (2 * Real.pi),
          g y * Complex.exp (-Complex.I * (((k : ℝ) * y : ℝ) : ℂ)) := by
    intro k
    rw [fourierCoeff_eq_intervalIntegral (f := G) (n := k) (a := 0)]
    rw [zero_add, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      ← integral_Icc_eq_integral_Ioc]
    have h1 : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by
      push_cast; simp
    rw [Complex.real_smul, h1]
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    change fourier (-k) (y : AddCircle (2 * Real.pi)) * G (y : AddCircle (2 * Real.pi)) = _
    rw [fourier_coe_apply]
    have hGy : G (y : AddCircle (2 * Real.pi)) = g y := rfl
    rw [hGy, mul_comm]
    congr 1
    congr 1
    push_cast
    field_simp [h2pi_ne]
  have hG_sum : Summable (fourierCoeff (⇑G)) := by
    rw [show fourierCoeff (⇑G) = fun k : ℤ => (2 * Real.pi : ℂ)⁻¹ *
        ∫ y in Set.Icc (0 : ℝ) (2 * Real.pi),
          g y * Complex.exp (-Complex.I * (((k : ℝ) * y : ℝ) : ℂ)) from funext hcoeff]
    exact hg_sum
  have hhas := has_pointwise_sum_fourier_series_of_summable hG_sum (x : AddCircle (2 * Real.pi))
  have hGx : G (x : AddCircle (2 * Real.pi)) = g x := rfl
  rw [← hGx, ← hhas.tsum_eq]
  congr 1; ext k
  change fourierCoeff (⇑G) k * fourier k (x : AddCircle (2 * Real.pi)) = _
  rw [hcoeff k, fourier_coe_apply]
  congr 1; congr 1
  push_cast
  field_simp [h2pi_ne]

private lemma torus_fourier_inversion :
    ∀ (n : ℕ) (f : (Fin n → ℝ) → ℂ),
      Continuous f →
      (∀ x j, f (Function.update x j (x j + 2 * Real.pi)) = f x) →
      Summable (fun ℓ : Fin n → ℤ =>
        ‖∫ y in torusCube n, f y *
          Complex.exp (-Complex.I * ((∑ j : Fin n, (ℓ j : ℝ) * y j : ℝ) : ℂ))‖) →
      ∀ x : Fin n → ℝ,
        f x = ((2 * Real.pi) ^ n : ℂ)⁻¹ *
          ∑' ℓ : Fin n → ℤ,
            (∫ y in torusCube n, f y *
              Complex.exp (-Complex.I * ((∑ j : Fin n, (ℓ j : ℝ) * y j : ℝ) : ℂ))) *
              Complex.exp (Complex.I * ((∑ j : Fin n, (ℓ j : ℝ) * x j : ℝ) : ℂ))
  | 0, f, _, _, _, x => by
    have hcube : torusCube 0 = Set.univ := by ext y; simp [torusCube]
    rw [hcube, Measure.restrict_univ]
    have hconst : ∀ y : Fin 0 → ℝ, f y = f x := fun y => congrArg f (Subsingleton.elim y x)
    have hvol : (volume : Measure (Fin 0 → ℝ)).real Set.univ = 1 := by
      have hv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        have hu : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
        rw [hu, show (volume : Measure (Fin 0 → ℝ)) = Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) from rfl,
          Measure.pi_pi]
        simp
      simp [Measure.real_def, hv]
    simp [hconst, tsum_fintype, hvol]
  | n + 1, f, hf_cont, hf_per, hf_sum, x => by
    let Fhat : (Fin (n + 1) → ℤ) → ℂ := fun ℓ =>
      ∫ y in torusCube (n + 1), f y *
        Complex.exp (-Complex.I * ((∑ j : Fin (n + 1), (ℓ j : ℝ) * y j : ℝ) : ℂ))
    have hcons_cont : Continuous (fun p : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) := by
      refine continuous_pi fun j => ?_
      refine Fin.cases (motive := fun j => Continuous (fun p : ℝ × (Fin n → ℝ) =>
          Fin.cons (α := fun _ => ℝ) p.1 p.2 j)) ?_ ?_ j
      · exact continuous_fst
      · intro i; exact (continuous_apply i).comp continuous_snd
    -- 1D slice Fourier coefficients
    let c : ℤ → (Fin n → ℝ) → ℂ := fun k₀ x' =>
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ y₀ in Set.Icc (0 : ℝ) (2 * Real.pi),
          f (Fin.cons (α := fun _ => ℝ) y₀ x') * Complex.exp (-Complex.I * (((k₀ : ℝ) * y₀ : ℝ) : ℂ))
    have hc_cont : ∀ k₀ : ℤ, Continuous (c k₀) := by
      intro k₀
      dsimp only [c]
      apply continuous_const.mul
      rw [continuous_iff_continuousAt]
      intro x'
      let K : Set (Fin n → ℝ) := Metric.closedBall x' 1
      have hK_comp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ K) :=
        isCompact_Icc.prod (isCompact_closedBall x' 1)
      have hmap_cont : Continuous (fun p : ℝ × (Fin n → ℝ) =>
          f (Fin.cons (α := fun _ => ℝ) p.1 p.2) *
            Complex.exp (-Complex.I * (((k₀ : ℝ) * p.1 : ℝ) : ℂ))) :=
        (hf_cont.comp hcons_cont).mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_fst))))
      obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hmap_cont.continuousOn
      have hcont_at : ContinuousAt (fun z' : Fin n → ℝ =>
          ∫ y₀ in Set.Icc (0 : ℝ) (2 * Real.pi),
            f (Fin.cons (α := fun _ => ℝ) y₀ z') *
              Complex.exp (-Complex.I * (((k₀ : ℝ) * y₀ : ℝ) : ℂ))) x' := by
        refine continuousAt_of_dominated (bound := fun _ => M) ?_ ?_ ?_ ?_
        · exact Filter.Eventually.of_forall fun z' =>
            (hmap_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        · filter_upwards [Metric.closedBall_mem_nhds x' zero_lt_one] with z' hz'
          filter_upwards [ae_restrict_mem measurableSet_Icc] with y₀ hy₀
          exact hM (y₀, z') ⟨hy₀, hz'⟩
        · exact integrableOn_const (hs := measure_Icc_lt_top.ne)
        · exact Filter.Eventually.of_forall fun y₀ =>
            (hmap_cont.comp (continuous_const.prodMk continuous_id)).continuousAt
      exact hcont_at
    have hc_per : ∀ k₀ x' j, c k₀ (Function.update x' j (x' j + 2 * Real.pi)) = c k₀ x' := by
      intro k₀ x' j
      dsimp only [c]
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun y₀ _ => ?_
      have hcons_upd : Fin.cons (α := fun _ => ℝ) y₀ (Function.update x' j (x' j + 2 * Real.pi)) =
          Function.update (Fin.cons (α := fun _ => ℝ) y₀ x') j.succ
            ((Fin.cons (α := fun _ => ℝ) y₀ x') j.succ + 2 * Real.pi) := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
        · intro m
          by_cases hm : m = j
          · subst hm; simp
          · simp [Function.update_of_ne hm, Function.update_of_ne (Fin.succ_injective _ |>.ne hm)]
      rw [hcons_upd, hf_per]
    -- Compute the n-dimensional torus Fourier coefficient of c k₀
    have hc_fourier : ∀ (k₀ : ℤ) (ℓ' : Fin n → ℤ),
        (∫ y' in torusCube n, c k₀ y' *
          Complex.exp (-Complex.I * ((∑ j : Fin n, (ℓ' j : ℝ) * y' j : ℝ) : ℂ))) =
        (2 * Real.pi : ℂ)⁻¹ * Fhat (Fin.cons (α := fun _ => ℤ) k₀ ℓ') := by
      intro k₀ ℓ'
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hmp : MeasurePreserving e volume volume :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hpre : e ⁻¹' (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ torusCube n) = torusCube (n + 1) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_prod, torusCube, Set.mem_univ_pi, e,
          MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
        constructor
        · rintro ⟨h0, h'⟩ j
          refine Fin.cases ?_ ?_ j
          · simpa using h0
          · intro i; exact h' i
        · intro hy
          exact ⟨hy 0, fun i => hy i.succ⟩
      have hinv : ∀ p : ℝ × (Fin n → ℝ), e.symm p = Fin.cons (α := fun _ => ℝ) p.1 p.2 := by
        intro p; ext j
        refine Fin.cases ?_ ?_ j
        · simp [e]
        · intro i; simp [e, Fin.cons_succ]
      let integrand : ℝ × (Fin n → ℝ) → ℂ := fun p =>
        f (Fin.cons (α := fun _ => ℝ) p.1 p.2) *
          Complex.exp (-Complex.I * ((∑ j : Fin (n + 1),
            ((Fin.cons (α := fun _ => ℤ) k₀ ℓ' j : ℤ) : ℝ) *
              (Fin.cons (α := fun _ => ℝ) p.1 p.2) j : ℝ) : ℂ))
      have hint_cont : Continuous integrand := by
        refine (hf_cont.comp hcons_cont).mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp ?_)))
        exact continuous_finsetSum _ fun j _ => continuous_const.mul ((continuous_apply j).comp hcons_cont)
      have hint_prod : IntegrableOn integrand (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ torusCube n) volume :=
        hint_cont.continuousOn.integrableOn_compact
          (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc))
      have hFhat_prod : Fhat (Fin.cons (α := fun _ => ℤ) k₀ ℓ') =
          ∫ p in Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ torusCube n, integrand p := by
        dsimp only [Fhat]
        rw [← hpre]
        have hch := hmp.setIntegral_preimage_emb e.measurableEmbedding
          (fun p => integrand p) (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ torusCube n)
        rw [← hch]
        refine setIntegral_congr_fun (by
          rw [hpre]; exact MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun y _ => ?_
        have hye : Fin.cons (α := fun _ => ℝ) (e y).1 (e y).2 = y := by
          rw [← hinv (e y), e.symm_apply_apply]
        simp [integrand, hye]
      rw [hFhat_prod]
      have hprod_eq : (∫ p in Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ torusCube n, integrand p) =
          ∫ y' in torusCube n, ∫ y₀ in Set.Icc (0 : ℝ) (2 * Real.pi), integrand (y₀, y') := by
        have hμ : (volume : Measure (ℝ × (Fin n → ℝ))).restrict (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ torusCube n) =
            ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) (2 * Real.pi))).prod
              ((volume : Measure (Fin n → ℝ)).restrict (torusCube n)) := by
          rw [Measure.volume_eq_prod, Measure.prod_restrict]
        rw [hμ]
        exact integral_prod_symm integrand (by rwa [← hμ])
      rw [hprod_eq, ← integral_const_mul]
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun y' _ => ?_
      dsimp only [c]
      rw [mul_assoc, mul_comm (∫ y₀ in Set.Icc 0 (2 * Real.pi), _), ← integral_const_mul]
      congr 1
      refine setIntegral_congr_fun measurableSet_Icc fun y₀ _ => ?_
      dsimp only [integrand]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hexp :
          Complex.exp (-Complex.I * ((∑ j : Fin n, (ℓ' j : ℝ) * y' j : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * (((k₀ : ℝ) * y₀ : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * (((k₀ : ℝ) * y₀ + ∑ j : Fin n, (ℓ' j : ℝ) * y' j : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc Complex.exp (-Complex.I * ((∑ j : Fin n, (ℓ' j : ℝ) * y' j : ℝ) : ℂ)) *
            (f (Fin.cons (α := fun _ => ℝ) y₀ y') * Complex.exp (-Complex.I * (((k₀ : ℝ) * y₀ : ℝ) : ℂ)))
          = f (Fin.cons (α := fun _ => ℝ) y₀ y') *
              (Complex.exp (-Complex.I * ((∑ j : Fin n, (ℓ' j : ℝ) * y' j : ℝ) : ℂ)) *
                Complex.exp (-Complex.I * (((k₀ : ℝ) * y₀ : ℝ) : ℂ))) := by ring
        _ = f (Fin.cons (α := fun _ => ℝ) y₀ y') *
              Complex.exp (-Complex.I * (((k₀ : ℝ) * y₀ + ∑ j : Fin n, (ℓ' j : ℝ) * y' j : ℝ) : ℂ)) := by
            rw [hexp]
    -- Apply induction hypothesis to each c k₀
    have hFhat_prod_sum : Summable (fun p : ℤ × (Fin n → ℤ) => ‖Fhat (Fin.cons (α := fun _ => ℤ) p.1 p.2)‖) := by
      let eZ : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) := Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)
      have h := (eZ.summable_iff).mpr hf_sum
      refine h.congr fun p => ?_
      rfl
    have hc_inv : ∀ (k₀ : ℤ) (x' : Fin n → ℝ),
        c k₀ x' = ((2 * Real.pi) ^ (n + 1) : ℂ)⁻¹ *
          ∑' ℓ' : Fin n → ℤ, Fhat (Fin.cons (α := fun _ => ℤ) k₀ ℓ') *
            Complex.exp (Complex.I * ((∑ j : Fin n, (ℓ' j : ℝ) * x' j : ℝ) : ℂ)) := by
      intro k₀ x'
      have hslice_sum : Summable (fun ℓ' : Fin n → ℤ =>
          ‖∫ y' in torusCube n, c k₀ y' *
            Complex.exp (-Complex.I * ((∑ j : Fin n, (ℓ' j : ℝ) * y' j : ℝ) : ℂ))‖) := by
        have h1 : Summable (fun ℓ' : Fin n → ℤ => ‖Fhat (Fin.cons (α := fun _ => ℤ) k₀ ℓ')‖) :=
          hFhat_prod_sum.prod_factor k₀
        have h2 := h1.mul_left ‖(2 * Real.pi : ℂ)⁻¹‖
        refine h2.congr fun ℓ' => ?_
        rw [hc_fourier k₀ ℓ', norm_mul]
      have hih := torus_fourier_inversion n (c k₀) (hc_cont k₀) (hc_per k₀) hslice_sum x'
      rw [hih]
      simp_rw [hc_fourier k₀, mul_assoc, tsum_mul_left]
      rw [← mul_assoc]
      congr 1
      rw [pow_succ, mul_inv]
      ring
    -- Show Summable (fun k₀ => c k₀ (Fin.tail x))
    have hc_k0_sum : Summable (fun k₀ : ℤ => c k₀ (Fin.tail x)) := by
      have hnorm_sum : Summable (fun k₀ : ℤ => ‖c k₀ (Fin.tail x)‖) := by
        have hrow_sum : ∀ k₀ : ℤ, Summable (fun ℓ' : Fin n → ℤ => ‖Fhat (Fin.cons (α := fun _ => ℤ) k₀ ℓ')‖) :=
          fun k₀ => hFhat_prod_sum.prod_factor k₀
        have houter : Summable (fun k₀ : ℤ =>
            ((2 * Real.pi) ^ (n + 1))⁻¹ * ∑' ℓ' : Fin n → ℤ, ‖Fhat (Fin.cons (α := fun _ => ℤ) k₀ ℓ')‖) :=
          (hFhat_prod_sum.hasSum.prod_fiberwise (fun k₀ => (hrow_sum k₀).hasSum)).summable.mul_left _
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k₀ => ?_) houter
        rw [hc_inv k₀ (Fin.tail x), norm_mul]
        have h1 : ‖((2 * Real.pi) ^ (n + 1) : ℂ)⁻¹‖ = ((2 * Real.pi) ^ (n + 1))⁻¹ := by
          have hcast : ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by push_cast; rfl
          rw [norm_inv, norm_pow, ← hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [h1]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hterm_norm : ∀ ℓ' : Fin n → ℤ,
            ‖Fhat (Fin.cons (α := fun _ => ℤ) k₀ ℓ') *
              Complex.exp (Complex.I * ((∑ j : Fin n, (ℓ' j : ℝ) * Fin.tail x j : ℝ) : ℂ))‖ =
            ‖Fhat (Fin.cons (α := fun _ => ℤ) k₀ ℓ')‖ := by
          intro ℓ'
          rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
        have hs' : Summable (fun ℓ' : Fin n → ℤ =>
            ‖Fhat (Fin.cons (α := fun _ => ℤ) k₀ ℓ') *
              Complex.exp (Complex.I * ((∑ j : Fin n, (ℓ' j : ℝ) * Fin.tail x j : ℝ) : ℂ))‖) := by
          simpa only [hterm_norm] using hrow_sum k₀
        calc ‖∑' ℓ' : Fin n → ℤ, Fhat (Fin.cons (α := fun _ => ℤ) k₀ ℓ') *
                Complex.exp (Complex.I * ((∑ j : Fin n, (ℓ' j : ℝ) * Fin.tail x j : ℝ) : ℂ))‖
            ≤ ∑' ℓ' : Fin n → ℤ, ‖Fhat (Fin.cons (α := fun _ => ℤ) k₀ ℓ') *
                Complex.exp (Complex.I * ((∑ j : Fin n, (ℓ' j : ℝ) * Fin.tail x j : ℝ) : ℂ))‖ :=
              norm_tsum_le_tsum_norm hs'
          _ = ∑' ℓ' : Fin n → ℤ, ‖Fhat (Fin.cons (α := fun _ => ℤ) k₀ ℓ')‖ := by simp_rw [hterm_norm]
      exact hnorm_sum.of_norm
    -- Apply 1D Fourier inversion to y₀ ↦ f (Fin.cons y₀ (Fin.tail x)) at x 0
    have h1d_cont : Continuous (fun y₀ : ℝ => f (Fin.cons (α := fun _ => ℝ) y₀ (Fin.tail x))) :=
      hf_cont.comp (hcons_cont.comp (continuous_id.prodMk continuous_const))
    have h1d_per : Function.Periodic (fun y₀ : ℝ => f (Fin.cons (α := fun _ => ℝ) y₀ (Fin.tail x))) (2 * Real.pi) := by
      intro y₀
      have hupd : Fin.cons (α := fun _ => ℝ) (y₀ + 2 * Real.pi) (Fin.tail x) =
          Function.update (Fin.cons (α := fun _ => ℝ) y₀ (Fin.tail x)) 0
            ((Fin.cons (α := fun _ => ℝ) y₀ (Fin.tail x)) 0 + 2 * Real.pi) := by
        ext j; refine Fin.cases ?_ ?_ j <;> simp
      dsimp only
      rw [hupd, hf_per]
    have h1d := torus_fourier_inversion_1d (fun y₀ => f (Fin.cons (α := fun _ => ℝ) y₀ (Fin.tail x)))
      h1d_cont h1d_per hc_k0_sum (x 0)
    have hx_cons : Fin.cons (α := fun _ => ℝ) (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
    rw [hx_cons] at h1d
    rw [h1d]
    -- Combine the double sum back into ∑' ℓ : Fin (n + 1) → ℤ
    have hstep : ∀ k₀ : ℤ,
        c k₀ (Fin.tail x) * Complex.exp (Complex.I * (((k₀ : ℝ) * x 0 : ℝ) : ℂ)) =
        ((2 * Real.pi) ^ (n + 1) : ℂ)⁻¹ *
          ∑' ℓ' : Fin n → ℤ, Fhat (Fin.cons (α := fun _ => ℤ) k₀ ℓ') *
            Complex.exp (Complex.I * ((∑ j : Fin (n + 1),
              ((Fin.cons (α := fun _ => ℤ) k₀ ℓ' j : ℤ) : ℝ) * x j : ℝ) : ℂ)) := by
      intro k₀
      rw [hc_inv k₀ (Fin.tail x), mul_assoc, ← tsum_mul_right]
      congr 1; congr 1; ext ℓ'
      rw [mul_assoc, ← Complex.exp_add, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
      congr 1; congr 1
      push_cast; ring
    change ∑' k₀ : ℤ, c k₀ (Fin.tail x) * Complex.exp (Complex.I * (((k₀ : ℝ) * x 0 : ℝ) : ℂ)) = _
    simp_rw [hstep]
    rw [tsum_mul_left]
    congr 1
    have hprod_term_sum : Summable (fun p : ℤ × (Fin n → ℤ) =>
        Fhat (Fin.cons (α := fun _ => ℤ) p.1 p.2) *
          Complex.exp (Complex.I * ((∑ j : Fin (n + 1),
            ((Fin.cons (α := fun _ => ℤ) p.1 p.2 j : ℤ) : ℝ) * x j : ℝ) : ℂ))) := by
      refine Summable.of_norm ?_
      refine hFhat_prod_sum.congr fun p => ?_
      rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [← hprod_term_sum.tsum_prod' (fun k₀ => hprod_term_sum.prod_factor k₀)]
    let eZ : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) := Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)
    have hre := Equiv.tsum_eq eZ (fun ℓ : Fin (n + 1) → ℤ =>
      Fhat ℓ * Complex.exp (Complex.I * ((∑ j : Fin (n + 1), (ℓ j : ℝ) * x j : ℝ) : ℂ)))
    rw [← hre]
    rfl

private lemma continuous_phaseSpaceFourier {d : ℕ}
    {f : (Fin d → ℝ) × (Fin d → ℝ) → ℂ}
    (hf : IntegrableOn f (torusCube d ×ˢ (Set.univ : Set (Fin d → ℝ))) volume)
    (k : Fin d → ℤ) :
    Continuous (phaseSpaceFourier f k) := by
  unfold phaseSpaceFourier
  apply continuous_const.mul
  refine continuous_of_dominated (bound := fun p => ‖f p‖) ?_ ?_ hf.norm ?_
  · intro η
    have hcont : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
        Complex.exp (-Complex.I * ((∑ j : Fin d, ((k j : ℝ) * p.1 j + p.2 j * η j) : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_finsetSum _ fun j _ =>
          (continuous_const.mul ((continuous_apply j).comp continuous_fst)).add
          (((continuous_apply j).comp continuous_snd).mul continuous_const))))
    exact hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · intro η
    refine Filter.Eventually.of_forall fun p => ?_
    rw [norm_mul]
    have h1 : ‖Complex.exp (-Complex.I * ((∑ j : Fin d, ((k j : ℝ) * p.1 j + p.2 j * η j) : ℝ) : ℂ))‖ = 1 := by
      have harg : -Complex.I * ((∑ j : Fin d, ((k j : ℝ) * p.1 j + p.2 j * η j) : ℝ) : ℂ) =
          ((-(∑ j : Fin d, ((k j : ℝ) * p.1 j + p.2 j * η j)) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul]
  · refine Filter.Eventually.of_forall fun p => ?_
    exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_finsetSum _ fun j _ =>
        continuous_const.add (continuous_const.mul (continuous_apply j)))))).mul continuous_const

end PhysicalSpace

theorem main_proof : type_of% @OMA.S_mo_402209.main := by
  intro d hd s σ lam hs0 hs1 hσ hlam
  obtain ⟨hC_pos, hPart1⟩ := fourier_gevrey_ineq (d := d) hd hs0 hs1 hσ hlam
  refine ⟨_, hC_pos, hPart1, ?_⟩
  intro t r g hr_cont hr_per hrF hg_int hgG
  dsimp only
  let h : (Fin d → ℝ) × (Fin d → ℝ) → ℂ := fun p => (r (fun j => p.1 j + t * p.2 j) : ℂ) * g p
  let S : Set ((Fin d → ℝ) × (Fin d → ℝ)) := torusCube d ×ˢ (Set.univ : Set (Fin d → ℝ))
  -- Step 1: h is integrable on S
  obtain ⟨M, hM_nn, hM_bdd⟩ := torus_periodic_bdd hr_cont hr_per
  have hr_shift_cont : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
      (r (fun j => p.1 j + t * p.2 j) : ℂ)) :=
    Complex.continuous_ofReal.comp (hr_cont.comp (continuous_pi fun j =>
      ((continuous_apply j).comp continuous_fst).add
      (continuous_const.mul ((continuous_apply j).comp continuous_snd))))
  have hh_int : IntegrableOn h S volume := by
    refine Integrable.bdd_mul (c := M) hg_int hr_shift_cont.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun p => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hM_bdd _
  -- Step 2: Fourier inversion of r and moving-frame Fourier convolution identity
  have hrhat_sum : Summable (fun ℓ : Fin d → ℤ => ‖torusFourier r ℓ‖) :=
    summable_norm_torusFourier hd hs0 hσ hlam hrF
  have hr_inv : ∀ x : Fin d → ℝ,
      (r x : ℂ) = ((2 * Real.pi) ^ d : ℂ)⁻¹ *
        ∑' ℓ : Fin d → ℤ, torusFourier r ℓ *
          Complex.exp (Complex.I * ((∑ j : Fin d, (ℓ j : ℝ) * x j : ℝ) : ℂ)) := by
    intro x
    exact torus_fourier_inversion d (fun y => (r y : ℂ))
      (Complex.continuous_ofReal.comp hr_cont)
      (fun y j => congrArg Complex.ofReal (hr_per y j))
      hrhat_sum x
  have hconv : ∀ k η, phaseSpaceFourier h k η = ((2 * Real.pi) ^ d : ℂ)⁻¹ *
      ∑' ℓ : Fin d → ℤ, torusFourier r ℓ *
        phaseSpaceFourier g (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t) := by
    intro k η
    let μ := volume.restrict S
    let F : (Fin d → ℤ) → (Fin d → ℝ) × (Fin d → ℝ) → ℂ := fun ℓ p =>
      torusFourier r ℓ *
        (Complex.exp (-Complex.I * ((∑ j : Fin d,
          (((k - ℓ) j : ℝ) * p.1 j + p.2 j * (η j - (ℓ j : ℝ) * t)) : ℝ) : ℂ)) * g p)
    have hF_norm : ∀ ℓ p, ‖F ℓ p‖ = ‖torusFourier r ℓ‖ * ‖g p‖ := by
      intro ℓ p
      dsimp only [F]
      rw [norm_mul, norm_mul]
      have h1 : ‖Complex.exp (-Complex.I * ((∑ j : Fin d,
          (((k - ℓ) j : ℝ) * p.1 j + p.2 j * (η j - (ℓ j : ℝ) * t)) : ℝ) : ℂ))‖ = 1 := by
        have harg : -Complex.I * ((∑ j : Fin d,
            (((k - ℓ) j : ℝ) * p.1 j + p.2 j * (η j - (ℓ j : ℝ) * t)) : ℝ) : ℂ) =
            ((-(∑ j : Fin d, (((k - ℓ) j : ℝ) * p.1 j + p.2 j * (η j - (ℓ j : ℝ) * t))) : ℝ) : ℂ) *
              Complex.I := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [h1, one_mul]
    have hF_int : ∀ ℓ, Integrable (F ℓ) μ := by
      intro ℓ
      have hcont : Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) =>
          torusFourier r ℓ * Complex.exp (-Complex.I * ((∑ j : Fin d,
            (((k - ℓ) j : ℝ) * p.1 j + p.2 j * (η j - (ℓ j : ℝ) * t)) : ℝ) : ℂ))) :=
        continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun j _ =>
            (continuous_const.mul ((continuous_apply j).comp continuous_fst)).add
            (((continuous_apply j).comp continuous_snd).mul continuous_const)))))
      have hmeas : AEStronglyMeasurable (F ℓ) μ := by
        have hrew : F ℓ = fun p => (torusFourier r ℓ * Complex.exp (-Complex.I * ((∑ j : Fin d,
            (((k - ℓ) j : ℝ) * p.1 j + p.2 j * (η j - (ℓ j : ℝ) * t)) : ℝ) : ℂ))) * g p := by
          ext p; dsimp only [F]; ring
        rw [hrew]
        exact hcont.aestronglyMeasurable.mul hg_int.aestronglyMeasurable
      refine Integrable.mono' (hg_int.norm.const_mul ‖torusFourier r ℓ‖) hmeas ?_
      exact Filter.Eventually.of_forall fun p => (hF_norm ℓ p).le
    have hF_norm_sum : Summable (fun ℓ => ∫ p, ‖F ℓ p‖ ∂μ) := by
      have heq : ∀ ℓ, (∫ p, ‖F ℓ p‖ ∂μ) = ‖torusFourier r ℓ‖ * ∫ p, ‖g p‖ ∂μ := by
        intro ℓ
        simp_rw [hF_norm ℓ, integral_const_mul]
      simp_rw [heq]
      exact hrhat_sum.mul_right _
    have hhas := hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
    have hpoint : ∀ p : (Fin d → ℝ) × (Fin d → ℝ),
        Complex.exp (-Complex.I * ((∑ j : Fin d, ((k j : ℝ) * p.1 j + p.2 j * η j) : ℝ) : ℂ)) * h p =
        ((2 * Real.pi) ^ d : ℂ)⁻¹ * ∑' ℓ, F ℓ p := by
      intro p
      dsimp only [h]
      rw [hr_inv (fun j => p.1 j + t * p.2 j)]
      have hmul :
          Complex.exp (-Complex.I * ((∑ j : Fin d, ((k j : ℝ) * p.1 j + p.2 j * η j) : ℝ) : ℂ)) *
            (((2 * Real.pi) ^ d : ℂ)⁻¹ *
              (∑' ℓ : Fin d → ℤ, torusFourier r ℓ *
                Complex.exp (Complex.I * ((∑ j : Fin d, (ℓ j : ℝ) * (p.1 j + t * p.2 j) : ℝ) : ℂ))) *
              g p) =
          ((2 * Real.pi) ^ d : ℂ)⁻¹ *
            ((Complex.exp (-Complex.I * ((∑ j : Fin d, ((k j : ℝ) * p.1 j + p.2 j * η j) : ℝ) : ℂ)) *
              g p) *
              ∑' ℓ : Fin d → ℤ, torusFourier r ℓ *
                Complex.exp (Complex.I * ((∑ j : Fin d, (ℓ j : ℝ) * (p.1 j + t * p.2 j) : ℝ) : ℂ))) := by
        ring
      rw [hmul, ← tsum_mul_left]
      congr 1; congr 1; ext ℓ
      dsimp only [F]
      have hexp :
          Complex.exp (-Complex.I * ((∑ j : Fin d, ((k j : ℝ) * p.1 j + p.2 j * η j) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((∑ j : Fin d, (ℓ j : ℝ) * (p.1 j + t * p.2 j) : ℝ) : ℂ)) =
          Complex.exp (-Complex.I * ((∑ j : Fin d,
            (((k - ℓ) j : ℝ) * p.1 j + p.2 j * (η j - (ℓ j : ℝ) * t)) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        have hsum_eq :
            -(∑ j : Fin d, ((k j : ℝ) * p.1 j + p.2 j * η j)) +
              (∑ j : Fin d, (ℓ j : ℝ) * (p.1 j + t * p.2 j)) =
            -(∑ j : Fin d, (((k - ℓ) j : ℝ) * p.1 j + p.2 j * (η j - (ℓ j : ℝ) * t))) := by
          rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.sub_apply, Int.cast_sub]
          ring
        calc -Complex.I * ((∑ j : Fin d, ((k j : ℝ) * p.1 j + p.2 j * η j) : ℝ) : ℂ) +
              Complex.I * ((∑ j : Fin d, (ℓ j : ℝ) * (p.1 j + t * p.2 j) : ℝ) : ℂ)
            = Complex.I * ((-(∑ j : Fin d, ((k j : ℝ) * p.1 j + p.2 j * η j)) +
                ∑ j : Fin d, (ℓ j : ℝ) * (p.1 j + t * p.2 j) : ℝ) : ℂ) := by
              push_cast; ring
          _ = Complex.I * ((-(∑ j : Fin d,
                (((k - ℓ) j : ℝ) * p.1 j + p.2 j * (η j - (ℓ j : ℝ) * t))) : ℝ) : ℂ) := by
              rw [hsum_eq]
          _ = -Complex.I * ((∑ j : Fin d,
                (((k - ℓ) j : ℝ) * p.1 j + p.2 j * (η j - (ℓ j : ℝ) * t)) : ℝ) : ℂ) := by
              push_cast; ring
      calc Complex.exp (-Complex.I * ((∑ j : Fin d, ((k j : ℝ) * p.1 j + p.2 j * η j) : ℝ) : ℂ)) *
            g p * (torusFourier r ℓ *
              Complex.exp (Complex.I * ((∑ j : Fin d, (ℓ j : ℝ) * (p.1 j + t * p.2 j) : ℝ) : ℂ)))
          = torusFourier r ℓ * ((Complex.exp (-Complex.I *
              ((∑ j : Fin d, ((k j : ℝ) * p.1 j + p.2 j * η j) : ℝ) : ℂ)) *
              Complex.exp (Complex.I *
                ((∑ j : Fin d, (ℓ j : ℝ) * (p.1 j + t * p.2 j) : ℝ) : ℂ))) * g p) := by ring
        _ = torusFourier r ℓ * (Complex.exp (-Complex.I * ((∑ j : Fin d,
              (((k - ℓ) j : ℝ) * p.1 j + p.2 j * (η j - (ℓ j : ℝ) * t)) : ℝ) : ℂ)) * g p) := by
            rw [hexp]
    unfold phaseSpaceFourier
    change ((2 * Real.pi) ^ d : ℂ)⁻¹ * ∫ p, _ ∂μ = _
    simp_rw [hpoint, integral_const_mul, ← hhas.tsum_eq]
    rw [← tsum_mul_left]
    congr 1; congr 1; ext ℓ
    dsimp only [F]
    rw [integral_const_mul]
    ring
  -- Step 3: Apply Part 1 to deduce MemGevreyG and the norm bound for phaseSpaceFourier h
  obtain ⟨h_ae_sum, h_int, h_sum, h_ineq⟩ := hPart1 t (torusFourier r) (phaseSpaceFourier g) hrF hgG
  have hpoint_sq : ∀ k η,
      ‖phaseSpaceFourier h k η‖ ^ 2 * (japaneseBracket k η) ^ (2 * σ) *
        Real.exp (2 * lam * (japaneseBracket k η) ^ s) =
      ((2 * Real.pi) ^ (2 * d))⁻¹ *
        ‖∑' ℓ : Fin d → ℤ,
          ((Real.exp (lam * (japaneseBracket k η) ^ s) * (japaneseBracket k η) ^ σ : ℝ) : ℂ) *
            torusFourier r ℓ * phaseSpaceFourier g (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)‖ ^ 2 := by
    intro k η
    rw [hconv k η]
    have hnorm_c : ‖((2 * Real.pi) ^ d : ℂ)⁻¹‖ ^ 2 = ((2 * Real.pi) ^ (2 * d))⁻¹ := by
      have hcast : ((2 * Real.pi : ℝ) : ℂ) = (2 * Real.pi : ℂ) := by push_cast; rfl
      rw [norm_inv, norm_pow, ← hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_pow, ← pow_mul, mul_comm d 2]
    have hpull :
        ((Real.exp (lam * (japaneseBracket k η) ^ s) * (japaneseBracket k η) ^ σ : ℝ) : ℂ) *
          (∑' ℓ : Fin d → ℤ, torusFourier r ℓ *
            phaseSpaceFourier g (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)) =
        ∑' ℓ : Fin d → ℤ,
          ((Real.exp (lam * (japaneseBracket k η) ^ s) * (japaneseBracket k η) ^ σ : ℝ) : ℂ) *
            torusFourier r ℓ * phaseSpaceFourier g (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t) := by
      rw [← tsum_mul_left]
      congr 1; ext ℓ; ring
    have hw_nn : 0 ≤ Real.exp (lam * (japaneseBracket k η) ^ s) * (japaneseBracket k η) ^ σ :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (japaneseBracket_pos k η).le σ)
    have h1 := weight_sq_eq lam σ s k η
      (((2 * Real.pi) ^ d : ℂ)⁻¹ *
        ∑' ℓ : Fin d → ℤ, torusFourier r ℓ *
          phaseSpaceFourier g (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t))
    rw [← h1, norm_mul]
    have h2 :
        ‖∑' ℓ : Fin d → ℤ, torusFourier r ℓ *
            phaseSpaceFourier g (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)‖ *
          (japaneseBracket k η) ^ σ * Real.exp (lam * (japaneseBracket k η) ^ s) =
        ‖∑' ℓ : Fin d → ℤ,
            ((Real.exp (lam * (japaneseBracket k η) ^ s) * (japaneseBracket k η) ^ σ : ℝ) : ℂ) *
              torusFourier r ℓ * phaseSpaceFourier g (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)‖ := by
      rw [← hpull, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn]
      ring
    calc (‖((2 * Real.pi) ^ d : ℂ)⁻¹‖ *
            ‖∑' ℓ : Fin d → ℤ, torusFourier r ℓ *
              phaseSpaceFourier g (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)‖ *
            (japaneseBracket k η) ^ σ * Real.exp (lam * (japaneseBracket k η) ^ s)) ^ 2
        = ‖((2 * Real.pi) ^ d : ℂ)⁻¹‖ ^ 2 *
            (‖∑' ℓ : Fin d → ℤ, torusFourier r ℓ *
                phaseSpaceFourier g (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)‖ *
              (japaneseBracket k η) ^ σ * Real.exp (lam * (japaneseBracket k η) ^ s)) ^ 2 := by
          ring
      _ = ((2 * Real.pi) ^ (2 * d))⁻¹ *
            ‖∑' ℓ : Fin d → ℤ,
              ((Real.exp (lam * (japaneseBracket k η) ^ s) * (japaneseBracket k η) ^ σ : ℝ) : ℂ) *
                torusFourier r ℓ * phaseSpaceFourier g (k - ℓ) (fun j => η j - (ℓ j : ℝ) * t)‖ ^ 2 := by
          rw [hnorm_c, h2]
  have hh_mem : MemGevreyG lam σ s (phaseSpaceFourier h) := by
    refine ⟨fun k => (continuous_phaseSpaceFourier hh_int k).aestronglyMeasurable, ?_, ?_⟩
    · intro k
      simp_rw [hpoint_sq k]
      exact (h_int k).const_mul _
    · simp_rw [hpoint_sq, integral_const_mul]
      exact h_sum.mul_left _
  have hh_norm : gevreyGNormSq lam σ s (phaseSpaceFourier h) ≤
      ((2 * Real.pi) ^ (2 * d))⁻¹ *
        ((2 : ℝ) ^ (2 * σ + 2) * ∑' m : Fin d → ℤ, decayW lam s m) *
          gevreyFNormSq lam σ s t (torusFourier r) *
          gevreyGNormSq lam σ s (phaseSpaceFourier g) := by
    change (∑' k : Fin d → ℤ, ∫ η : Fin d → ℝ,
      ‖phaseSpaceFourier h k η‖ ^ 2 * (japaneseBracket k η) ^ (2 * σ) *
        Real.exp (2 * lam * (japaneseBracket k η) ^ s)) ≤ _
    simp_rw [hpoint_sq, integral_const_mul]
    rw [tsum_mul_left]
    calc ((2 * Real.pi) ^ (2 * d))⁻¹ * _
        ≤ ((2 * Real.pi) ^ (2 * d))⁻¹ *
            (((2 : ℝ) ^ (2 * σ + 2) * ∑' m : Fin d → ℤ, decayW lam s m) *
              gevreyFNormSq lam σ s t (torusFourier r) *
              gevreyGNormSq lam σ s (phaseSpaceFourier g)) :=
          mul_le_mul_of_nonneg_left h_ineq (by positivity)
      _ = _ := by ring
  exact ⟨hh_int, hconv, hh_mem, hh_norm⟩

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_402209.main := OMA.main_proof
