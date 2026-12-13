import OMAStatements.S_mo_207503

/-!
# Non-associativity of the Vladimirov convolution on p-adic distributions

We prove `OMA.S_mo_207503.main` by taking `p = 3` and normalizing additive Haar measure `μ`
on `ℚ_[3]` so that `μ (B 0) = 1`, where `B n = closedBall 0 (3^n)`.
Writing `e n` for `3^(-n) • 1_{B n}` and `d n = e n - e (n + 1)`, we set:
- `f φ = ∫ x, φ x ∂μ` (the constant distribution `1`),
- `g φ = 5 * ∑' n, 2^(-n) * d n φ`,
- `h φ = ∑' n, 2^n * d n φ`.
Using exact Fubini / translation identities for `e m (outerTest (e n) k φ)` and
`f (outerTest (e n) k φ)`, we prove `IsConv f g 0` (so `IsConv 0 h 0`), while
`IsConv g h (5 • e 0)` and `IsConv f (5 • e 0) (5 • f)`, contradicting `5 • f = 0`.
-/

open MeasureTheory TopologicalSpace Set Filter Metric OMA.S_mo_207503
open scoped ENNReal Pointwise

namespace OMA.P_mo_207503
noncomputable section

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instMeasurableSpacePadicThree : MeasurableSpace ℚ_[3] := borel ℚ_[3]
local instance instBorelSpacePadicThree : BorelSpace ℚ_[3] := ⟨rfl⟩

private def B (n : ℕ) : Set ℚ_[3] :=
  Metric.closedBall (0 : ℚ_[3]) ((3 : ℝ) ^ n)

private lemma B_clopen (n : ℕ) : IsClopen (B n) :=
  IsUltrametricDist.isClopen_closedBall 0 (by positivity)

private lemma B_measurable (n : ℕ) : MeasurableSet (B n) :=
  isClosed_closedBall.measurableSet

private lemma B_compact (n : ℕ) : IsCompact (B n) :=
  isCompact_closedBall 0 _

private lemma zero_mem_B (n : ℕ) : (0 : ℚ_[3]) ∈ B n :=
  mem_closedBall_self (by positivity)

private lemma B_mono {m n : ℕ} (hmn : m ≤ n) : B m ⊆ B n :=
  closedBall_subset_closedBall (pow_le_pow_right₀ (by norm_num) hmn)

private lemma B_inter (m n : ℕ) : B m ∩ B n = B (min m n) := by
  ext x
  simp only [B, mem_inter_iff, mem_closedBall, dist_zero_right]
  rcases le_total m n with h | h
  · rw [min_eq_left h]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, hx.trans (pow_le_pow_right₀ (by norm_num) h)⟩⟩
  · rw [min_eq_right h]
    exact ⟨fun hx => hx.2, fun hx => ⟨hx.trans (pow_le_pow_right₀ (by norm_num) h), hx⟩⟩

private lemma norm_add_le_max_padic (x y : ℚ_[3]) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [dist_eq_norm] using IsUltrametricDist.dist_triangle_max x 0 (-y)

private lemma B_add_mem {m n : ℕ} (hmn : m ≤ n) {x y : ℚ_[3]} (hx : x ∈ B m) (hy : y ∈ B n) :
    x + y ∈ B n := by
  simp only [B, mem_closedBall, dist_zero_right] at hx hy ⊢
  have h1 : ‖x‖ ≤ (3 : ℝ) ^ n := hx.trans (pow_le_pow_right₀ (by norm_num) hmn)
  exact (norm_add_le_max_padic x y).trans (max_le h1 hy)

private lemma add_mem_B_iff {m n : ℕ} (hmn : m ≤ n) {x : ℚ_[3]} (hx : x ∈ B m) (y : ℚ_[3]) :
    x + y ∈ B n ↔ y ∈ B n := by
  constructor
  · intro hxy
    have hx' : -x ∈ B m := by simpa [B, mem_closedBall, dist_zero_right, norm_neg] using hx
    have h := B_add_mem hmn hx' hxy
    simpa [neg_add_cancel_left] using h
  · exact B_add_mem hmn hx

private noncomputable def K0 : PositiveCompacts ℚ_[3] where
  carrier := B 0
  isCompact' := B_compact 0
  interior_nonempty' := ⟨0, by rw [(B_clopen 0).isOpen.interior_eq]; exact zero_mem_B 0⟩

private noncomputable abbrev mu : Measure ℚ_[3] :=
  Measure.addHaarMeasure K0

private lemma mu_B_zero : mu (B 0) = 1 :=
  Measure.addHaarMeasure_self

private lemma mu_add_left (a : ℚ_[3]) (s : Set ℚ_[3]) :
    mu ((fun y => a + y) '' s) = mu s := by
  have heq : (fun y => a + y) '' s = (fun y => -a + y) ⁻¹' s := by
    ext y
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨z, hz, rfl⟩; simpa using hz
    · intro hy; exact ⟨-a + y, hy, by simp⟩
  rw [heq]
  exact MeasureTheory.measure_preimage_add mu (-a) s

private lemma norm_three_zpow (k : ℤ) : ‖((3 : ℚ_[3]) ^ k)‖ = (3 : ℝ) ^ (-k) := by
  simpa using Padic.norm_p_zpow (p := 3) k

private lemma norm_fin3_sub_eq_one {i j : Fin 3} (hij : i ≠ j) :
    ‖((i : ℚ_[3]) - (j : ℚ_[3]))‖ = 1 := by
  have hle : ‖((i : ℤ) - (j : ℤ) : ℚ_[3])‖ ≤ 1 := by
    simpa using Padic.norm_int_le_one ((i : ℤ) - (j : ℤ))
  have hnot : ¬ (‖((i : ℤ) - (j : ℤ) : ℚ_[3])‖ < 1) := by
    intro hlt
    have hdvd : (3 : ℤ) ∣ ((i : ℤ) - (j : ℤ)) := by
      have hz : ‖((i : ℤ) - (j : ℤ) : ℤ_[3])‖ < 1 := by
        change ‖(((i : ℤ) - (j : ℤ) : ℤ_[3]) : ℚ_[3])‖ < 1
        exact_mod_cast hlt
      exact (PadicInt.pow_p_dvd_int_iff (p := 3) 1 _).mp (by
        simpa using (PadicInt.norm_lt_one_iff_dvd (p := 3) _).mp hz)
    fin_cases i <;> fin_cases j <;> simp_all
  have hge : 1 ≤ ‖((i : ℤ) - (j : ℤ) : ℚ_[3])‖ := not_lt.mp hnot
  simpa using le_antisymm hle hge

private lemma B_succ_eq_iUnion (n : ℕ) :
    B (n + 1) = ⋃ i : Fin 3, (fun y => (i : ℚ_[3]) * (3 : ℚ_[3]) ^ (-(n + 1 : ℤ)) + y) '' B n := by
  let c : Fin 3 → ℚ_[3] := fun i => (i : ℚ_[3]) * (3 : ℚ_[3]) ^ (-(n + 1 : ℤ))
  ext x
  simp only [mem_iUnion, mem_image]
  constructor
  · intro hx
    simp only [B, mem_closedBall, dist_zero_right] at hx
    have hyn : ‖(3 : ℚ_[3]) ^ (n + 1 : ℤ) * x‖ ≤ 1 := by
      rw [norm_mul, norm_three_zpow]
      have h1 : (3 : ℝ) ^ (-(n + 1 : ℤ)) * ‖x‖ ≤ (3 : ℝ) ^ (-(n + 1 : ℤ)) * (3 : ℝ) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      calc (3 : ℝ) ^ (-(n + 1 : ℤ)) * ‖x‖
          ≤ (3 : ℝ) ^ (-(n + 1 : ℤ)) * (3 : ℝ) ^ (n + 1) := h1
        _ = 1 := by rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
    let z : ℤ_[3] := ⟨(3 : ℚ_[3]) ^ (n + 1 : ℤ) * x, hyn⟩
    let k : ℕ := z.appr 1
    have hk : k < 3 := by simpa [k] using z.appr_lt 1
    have hnorm_diff : ‖(z : ℚ_[3]) - (k : ℚ_[3])‖ ≤ (3 : ℝ) ^ (-1 : ℤ) := by
      have hz_mem := (PadicInt.norm_le_pow_iff_mem_span_pow (z - (k : ℤ_[3])) 1).mpr (z.appr_spec 1)
      have hcast : ((z - (k : ℤ_[3]) : ℤ_[3]) : ℚ_[3]) = (z : ℚ_[3]) - (k : ℚ_[3]) := by
        push_cast; rfl
      rw [← hcast]
      change ‖z - (k : ℤ_[3])‖ ≤ (3 : ℝ) ^ (-1 : ℤ)
      simpa using hz_mem
    refine ⟨⟨k, hk⟩, x - c ⟨k, hk⟩, ?_, by ring⟩
    simp only [B, mem_closedBall, dist_zero_right]
    have hfac : x - c ⟨k, hk⟩ = (3 : ℚ_[3]) ^ (-(n + 1 : ℤ)) * ((z : ℚ_[3]) - (k : ℚ_[3])) := by
      dsimp [c, z]
      have h3 : (3 : ℚ_[3]) ^ (-(n + 1 : ℤ)) * (3 : ℚ_[3]) ^ (n + 1 : ℤ) = 1 := by
        rw [← zpow_add₀ (by norm_num)]; simp
      calc x - (k : ℚ_[3]) * (3 : ℚ_[3]) ^ (-(n + 1 : ℤ))
          = (3 : ℚ_[3]) ^ (-(n + 1 : ℤ)) * ((3 : ℚ_[3]) ^ (n + 1 : ℤ) * x) -
              (3 : ℚ_[3]) ^ (-(n + 1 : ℤ)) * (k : ℚ_[3]) := by
            rw [← mul_assoc, h3, one_mul, mul_comm (k : ℚ_[3])]
        _ = (3 : ℚ_[3]) ^ (-(n + 1 : ℤ)) * ((3 : ℚ_[3]) ^ (n + 1 : ℤ) * x - (k : ℚ_[3])) := by ring
    rw [hfac, norm_mul, norm_three_zpow, neg_neg]
    calc (3 : ℝ) ^ (n + 1 : ℤ) * ‖(z : ℚ_[3]) - (k : ℚ_[3])‖
        ≤ (3 : ℝ) ^ (n + 1 : ℤ) * (3 : ℝ) ^ (-1 : ℤ) :=
          mul_le_mul_of_nonneg_left hnorm_diff (by positivity)
      _ = (3 : ℝ) ^ n := by
          rw [← zpow_add₀ (by norm_num), ← zpow_natCast]
          congr 1; omega
  · rintro ⟨i, y, hy, rfl⟩
    have hci : c i ∈ B (n + 1) := by
      simp only [B, mem_closedBall, dist_zero_right, c, norm_mul, norm_three_zpow, neg_neg]
      have hi : ‖(i : ℚ_[3])‖ ≤ 1 := by
        simpa using Padic.norm_int_le_one (i : ℤ)
      calc ‖(i : ℚ_[3])‖ * (3 : ℝ) ^ (n + 1 : ℤ) ≤ 1 * (3 : ℝ) ^ (n + 1 : ℤ) :=
            mul_le_mul_of_nonneg_right hi (by positivity)
        _ = (3 : ℝ) ^ (n + 1) := by norm_cast; ring
    exact B_add_mem (le_refl _) hci (B_mono (Nat.le_succ n) hy)

private lemma mu_B (n : ℕ) : mu (B n) = (3 : ℝ≥0∞) ^ n := by
  induction n with
  | zero => simpa using mu_B_zero
  | succ n ih =>
    let f_tr : Fin 3 → Set ℚ_[3] := fun i =>
      (fun y => (i : ℚ_[3]) * (3 : ℚ_[3]) ^ (-(n + 1 : ℤ)) + y) '' B n
    have hdisj : Pairwise (fun i j => Disjoint (f_tr i) (f_tr j)) := by
      intro i j hij
      rw [Set.disjoint_left]
      rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
      have hdiff : ((i : ℚ_[3]) - (j : ℚ_[3])) * (3 : ℚ_[3]) ^ (-(n + 1 : ℤ)) = y₂ - y₁ := by
        dsimp only at heq
        linear_combination -heq
      have hnorm_lhs : ‖((i : ℚ_[3]) - (j : ℚ_[3])) * (3 : ℚ_[3]) ^ (-(n + 1 : ℤ))‖ =
          (3 : ℝ) ^ (n + 1) := by
        rw [norm_mul, norm_fin3_sub_eq_one hij, one_mul, norm_three_zpow, neg_neg]
        norm_cast
      have hnorm_rhs : ‖y₂ - y₁‖ ≤ (3 : ℝ) ^ n := by
        have hy₁' : -y₁ ∈ B n := by simpa [B, mem_closedBall, dist_zero_right, norm_neg] using hy₁
        have hsum := B_add_mem (le_refl n) hy₂ hy₁'
        simpa [B, mem_closedBall, dist_zero_right, sub_eq_add_neg] using hsum
      rw [hdiff] at hnorm_lhs
      have hlt : (3 : ℝ) ^ n < (3 : ℝ) ^ (n + 1) := by
        rw [pow_succ]
        have : 0 < (3 : ℝ) ^ n := by positivity
        linarith
      linarith
    have hmeas : ∀ i : Fin 3, MeasurableSet (f_tr i) := by
      intro i
      have heq : f_tr i = (fun y => -((i : ℚ_[3]) * (3 : ℚ_[3]) ^ (-(n + 1 : ℤ))) + y) ⁻¹' B n := by
        ext y; simp only [f_tr, mem_image, mem_preimage]; constructor
        · rintro ⟨z, hz, rfl⟩; simpa using hz
        · intro hy; exact ⟨_, hy, by simp⟩
      rw [heq]
      exact (B_measurable n).preimage (measurable_const_add _)
    rw [B_succ_eq_iUnion, measure_iUnion hdisj hmeas]
    have hconst : ∀ i : Fin 3, mu (f_tr i) = mu (B n) := fun i => mu_add_left _ _
    simp only [hconst, tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ih,
      pow_succ', Nat.cast_ofNat]

private lemma mu_real_B (n : ℕ) : mu.real (B n) = (3 : ℝ) ^ n := by
  simp only [Measure.real, mu_B]
  norm_cast

private lemma test_continuous (φ : TestSpace 3) : Continuous φ.1 :=
  φ.2.1.continuous

private lemma test_integrable (φ : TestSpace 3) : Integrable φ.1 mu :=
  (test_continuous φ).integrable_of_hasCompactSupport φ.2.2

private lemma test_integrableOn (φ : TestSpace 3) (s : Set ℚ_[3]) : IntegrableOn φ.1 s mu :=
  (test_integrable φ).integrableOn

private noncomputable def fDist : TestSpace 3 →ₗ[ℝ] ℝ where
  toFun φ := ∫ x, φ.1 x ∂mu
  map_add' φ ψ := integral_add (test_integrable φ) (test_integrable ψ)
  map_smul' c φ := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact integral_smul c φ.1

private noncomputable def eDist (n : ℕ) : TestSpace 3 →ₗ[ℝ] ℝ where
  toFun φ := (3 : ℝ) ^ (-(n : ℤ)) * ∫ x in B n, φ.1 x ∂mu
  map_add' φ ψ := by
    have heq : (fun x => (φ + ψ).1 x) = fun x => φ.1 x + ψ.1 x := rfl
    rw [heq, integral_add (test_integrableOn φ _) (test_integrableOn ψ _), mul_add]
  map_smul' c φ := by
    have heq : (fun x => (c • φ).1 x) = fun x => c • φ.1 x := rfl
    simp only [RingHom.id_apply]
    rw [heq, integral_smul]
    simp only [smul_eq_mul]
    ring

private noncomputable def dDist (n : ℕ) : TestSpace 3 →ₗ[ℝ] ℝ :=
  eDist n - eDist (n + 1)

private lemma abs_eDist_le (n : ℕ) (φ : TestSpace 3) :
    |eDist n φ| ≤ (3 : ℝ) ^ (-(n : ℤ)) * ∫ x, |φ.1 x| ∂mu := by
  dsimp [eDist]
  have h1 : |∫ x in B n, φ.1 x ∂mu| ≤ ∫ x in B n, |φ.1 x| ∂mu := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => φ.1 x)
  have h2 : ∫ x in B n, |φ.1 x| ∂mu ≤ ∫ x, |φ.1 x| ∂mu :=
    setIntegral_le_integral (test_integrable φ).abs (Eventually.of_forall fun _ => abs_nonneg _)
  rw [abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)

private lemma abs_dDist_le (n : ℕ) (φ : TestSpace 3) :
    |dDist n φ| ≤ 2 * (3 : ℝ) ^ (-(n : ℤ)) * ∫ x, |φ.1 x| ∂mu := by
  dsimp [dDist, LinearMap.sub_apply]
  have h1 := abs_eDist_le n φ
  have h2 := abs_eDist_le (n + 1) φ
  have h3 : (3 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) ≤ (3 : ℝ) ^ (-(n : ℤ)) := by
    have : (-(n + 1 : ℤ)) ≤ -(n : ℤ) := by omega
    exact zpow_le_zpow_right₀ (by norm_num) this
  have hi : 0 ≤ ∫ x, |φ.1 x| ∂mu := integral_nonneg fun _ => abs_nonneg _
  calc |eDist n φ - eDist (n + 1) φ| ≤ |eDist n φ| + |eDist (n + 1) φ| := abs_sub _ _
    _ ≤ (3 : ℝ) ^ (-(n : ℤ)) * ∫ x, |φ.1 x| ∂mu +
          (3 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) * ∫ x, |φ.1 x| ∂mu := add_le_add h1 h2
    _ ≤ 2 * (3 : ℝ) ^ (-(n : ℤ)) * ∫ x, |φ.1 x| ∂mu := by nlinarith

private lemma pow_inv_six (n : ℕ) :
    (2 : ℝ) ^ (-(n : ℤ)) * (3 : ℝ) ^ (-(n : ℤ)) = (1 / 6 : ℝ) ^ n := by
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow, ← mul_pow,
    show (2 : ℝ)⁻¹ * 3⁻¹ = 1 / 6 by norm_num]

private lemma pow_two_thirds (n : ℕ) :
    (2 : ℝ) ^ n * (3 : ℝ) ^ (-(n : ℤ)) = (2 / 3 : ℝ) ^ n := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow, show (2 : ℝ) * 3⁻¹ = 2 / 3 by norm_num]

private lemma summable_g_term (φ : TestSpace 3) :
    Summable (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ)) * dDist n φ) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 6 : ℝ) < 1)).mul_left
      (2 * ∫ x, |φ.1 x| ∂mu)) ?_
  · intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc (2 : ℝ) ^ (-(n : ℤ)) * |dDist n φ|
        ≤ (2 : ℝ) ^ (-(n : ℤ)) * (2 * (3 : ℝ) ^ (-(n : ℤ)) * ∫ x, |φ.1 x| ∂mu) :=
          mul_le_mul_of_nonneg_left (abs_dDist_le n φ) (by positivity)
      _ = (2 * ∫ x, |φ.1 x| ∂mu) * ((2 : ℝ) ^ (-(n : ℤ)) * (3 : ℝ) ^ (-(n : ℤ))) := by ring
      _ = (2 * ∫ x, |φ.1 x| ∂mu) * (1 / 6 : ℝ) ^ n := by rw [pow_inv_six]

private lemma summable_h_term (φ : TestSpace 3) :
    Summable (fun n : ℕ => (2 : ℝ) ^ n * dDist n φ) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)).mul_left
      (2 * ∫ x, |φ.1 x| ∂mu)) ?_
  · intro n
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc (2 : ℝ) ^ n * |dDist n φ|
        ≤ (2 : ℝ) ^ n * (2 * (3 : ℝ) ^ (-(n : ℤ)) * ∫ x, |φ.1 x| ∂mu) :=
          mul_le_mul_of_nonneg_left (abs_dDist_le n φ) (by positivity)
      _ = (2 * ∫ x, |φ.1 x| ∂mu) * ((2 : ℝ) ^ n * (3 : ℝ) ^ (-(n : ℤ))) := by ring
      _ = (2 * ∫ x, |φ.1 x| ∂mu) * (2 / 3 : ℝ) ^ n := by rw [pow_two_thirds]

private lemma nat_le_three_pow (n : ℕ) : (n : ℝ) ≤ (3 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : 1 ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have h2 : (n : ℝ) + 1 ≤ 3 * (3 : ℝ) ^ n := by linarith
    simpa [pow_succ'] using h2

private lemma tsum_ite_ge_const_mul_pow (k : ℕ) (c r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (∑' n : ℕ, if k ≤ n then c * r ^ n else 0) = c * r ^ k * (1 - r)⁻¹ := by
  induction k with
  | zero =>
    simp only [Nat.zero_le, ↓reduceIte, pow_zero, mul_one, tsum_mul_left,
      tsum_geometric_of_lt_one hr0 hr1]
  | succ k ih =>
    have hsum_k : Summable (fun n : ℕ => if k ≤ n then c * r ^ n else 0) :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left |c|) fun n => by
        by_cases hkn : k ≤ n
        · rw [if_pos hkn, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 n)]
        · rw [if_neg hkn, norm_zero]
          exact mul_nonneg (abs_nonneg c) (pow_nonneg hr0 n)
    have hsum_succ : Summable (fun n : ℕ => if k + 1 ≤ n then c * r ^ n else 0) :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left |c|) fun n => by
        by_cases hkn : k + 1 ≤ n
        · rw [if_pos hkn, Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 n)]
        · rw [if_neg hkn, norm_zero]
          exact mul_nonneg (abs_nonneg c) (pow_nonneg hr0 n)
    have hsum_pt : Summable (fun n : ℕ => if n = k then c * r ^ k else 0) :=
      summable_of_ne_finset_zero (s := {k}) fun n hn => by
        simp only [Finset.mem_singleton] at hn; simp [hn]
    have hsplit : (fun n : ℕ => if k ≤ n then c * r ^ n else 0) =
        fun n : ℕ => (if n = k then c * r ^ k else 0) + (if k + 1 ≤ n then c * r ^ n else 0) := by
      ext n
      rcases lt_trichotomy n k with h | rfl | h
      · have h1 : ¬ (k ≤ n) := by omega
        have h2 : ¬ (k + 1 ≤ n) := by omega
        simp [h1, h.ne, h2]
      · simp
      · have h1 : k ≤ n := h.le
        have h2 : k + 1 ≤ n := h
        simp [h1, h.ne', h2]
    have hadd := hsum_pt.tsum_add hsum_succ
    rw [← hsplit, ih] at hadd
    rw [tsum_ite_eq] at hadd
    have hne : 1 - r ≠ 0 := by linarith
    calc ∑' n : ℕ, (if k + 1 ≤ n then c * r ^ n else 0)
        = c * r ^ k * (1 - r)⁻¹ - c * r ^ k := by linarith
      _ = c * r ^ (k + 1) * (1 - r)⁻¹ := by
          field_simp [hne]
          rw [pow_succ]
          ring

private noncomputable def gDist : TestSpace 3 →ₗ[ℝ] ℝ where
  toFun φ := 5 * ∑' n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) * dDist n φ
  map_add' φ ψ := by
    simp only [map_add, mul_add]
    rw [Summable.tsum_add (summable_g_term φ) (summable_g_term ψ), mul_add]
  map_smul' c φ := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    have heq : (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ)) * (c * dDist n φ)) =
        fun n : ℕ => c * ((2 : ℝ) ^ (-(n : ℤ)) * dDist n φ) := by
      ext n; ring
    rw [heq, tsum_mul_left, mul_left_comm]

private noncomputable def hDist : TestSpace 3 →ₗ[ℝ] ℝ where
  toFun φ := ∑' n : ℕ, (2 : ℝ) ^ n * dDist n φ
  map_add' φ ψ := by
    simp only [map_add, mul_add]
    exact Summable.tsum_add (summable_h_term φ) (summable_h_term ψ)
  map_smul' c φ := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply]
    have heq : (fun n : ℕ => (2 : ℝ) ^ n * (c * dDist n φ)) =
        fun n : ℕ => c * ((2 : ℝ) ^ n * dDist n φ) := by
      ext n; ring
    rw [heq, tsum_mul_left]

private lemma eDist_outerTest_eDist (m n k : ℕ) (φ : TestSpace 3) :
    eDist m (outerTest (eDist n) k φ) =
      (3 : ℝ) ^ ((↑(min n k) : ℤ) - n) * eDist (max m (min n k)) φ := by
  dsimp [eDist, outerTest, innerTest]
  have hinner : ∀ x : ℚ_[3], (∫ y in B n, (Metric.closedBall (0 : ℚ_[3]) ((3 : ℝ) ^ k)).indicator
      (fun y => φ.1 (x + y)) y ∂mu) = ∫ y in B (min n k), φ.1 (x + y) ∂mu := by
    intro x
    change ∫ y in B n, (B k).indicator (fun y => φ.1 (x + y)) y ∂mu = _
    rw [setIntegral_indicator (B_measurable k), B_inter]
  simp_rw [hinner, MeasureTheory.integral_const_mul]
  let r := min n k
  have hcont : Continuous (fun p : ℚ_[3] × ℚ_[3] => φ.1 (p.1 + p.2)) :=
    (test_continuous φ).comp continuous_add
  have hint_prod : Integrable (Function.uncurry fun x y : ℚ_[3] => φ.1 (x + y))
      ((mu.restrict (B m)).prod (mu.restrict (B r))) := by
    have hcomp : IsCompact (B m ×ˢ B r) := (B_compact m).prod (B_compact r)
    have hion := hcont.continuousOn.integrableOn_compact (μ := mu.prod mu) hcomp
    rw [Measure.prod_restrict]
    exact hion
  rcases le_total m r with hmr | hrm
  · rw [max_eq_right hmr]
    have hconst : ∀ x ∈ B m, (∫ y in B r, φ.1 (x + y) ∂mu) = ∫ z in B r, φ.1 z ∂mu := by
      intro x hx
      rw [← integral_indicator (B_measurable r)]
      have heq_ind : (fun y : ℚ_[3] => (B r).indicator φ.1 (x + y)) =
          (fun y : ℚ_[3] => (B r).indicator (fun y => φ.1 (x + y)) y) := by
        ext y
        by_cases hy : y ∈ B r
        · rw [Set.indicator_of_mem ((add_mem_B_iff hmr hx y).mpr hy), Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem (mt (add_mem_B_iff hmr hx y).mp hy), Set.indicator_of_notMem hy]
      rw [← integral_indicator (B_measurable r), ← heq_ind]
      exact MeasureTheory.integral_add_left_eq_self (μ := mu) ((B r).indicator φ.1) x
    rw [setIntegral_congr_fun (B_measurable m) hconst, MeasureTheory.setIntegral_const,
      smul_eq_mul, mu_real_B m]
    have hpow : (3 : ℝ) ^ (-(m : ℤ)) * ((3 : ℝ) ^ (-(n : ℤ)) * ((3 : ℝ) ^ m * ∫ z in B r, φ.1 z ∂mu)) =
        (3 : ℝ) ^ ((r : ℤ) - n) * ((3 : ℝ) ^ (-(r : ℤ)) * ∫ z in B r, φ.1 z ∂mu) := by
      have hpow1 : (3 : ℝ) ^ (-(m : ℤ)) * (3 : ℝ) ^ m = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
      have hpow2 : (3 : ℝ) ^ ((r : ℤ) - n) * (3 : ℝ) ^ (-(r : ℤ)) = (3 : ℝ) ^ (-(n : ℤ)) := by
        rw [← zpow_add₀ (by norm_num)]; congr 1; ring
      calc (3 : ℝ) ^ (-(m : ℤ)) * ((3 : ℝ) ^ (-(n : ℤ)) * ((3 : ℝ) ^ m * ∫ z in B r, φ.1 z ∂mu))
          = ((3 : ℝ) ^ (-(m : ℤ)) * (3 : ℝ) ^ m) * (3 : ℝ) ^ (-(n : ℤ)) * ∫ z in B r, φ.1 z ∂mu := by ring
        _ = (3 : ℝ) ^ (-(n : ℤ)) * ∫ z in B r, φ.1 z ∂mu := by rw [hpow1, one_mul]
        _ = (3 : ℝ) ^ ((r : ℤ) - n) * ((3 : ℝ) ^ (-(r : ℤ)) * ∫ z in B r, φ.1 z ∂mu) := by
            rw [← mul_assoc, hpow2]
    exact hpow
  · rw [max_eq_left hrm]
    rw [integral_integral_swap hint_prod]
    have hconst : ∀ y ∈ B r, (∫ x in B m, φ.1 (x + y) ∂mu) = ∫ z in B m, φ.1 z ∂mu := by
      intro y hy
      rw [← integral_indicator (B_measurable m)]
      have heq_ind : (fun x : ℚ_[3] => (B m).indicator φ.1 (x + y)) =
          (fun x : ℚ_[3] => (B m).indicator (fun x => φ.1 (x + y)) x) := by
        ext x
        by_cases hx : x ∈ B m
        · have hyx : y + x = x + y := add_comm y x
          have hmem : x + y ∈ B m := hyx ▸ (add_mem_B_iff hrm hy x).mpr hx
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hx]
        · have hnot : x + y ∉ B m := by
            intro hmem
            have hyx : y + x = x + y := add_comm y x
            exact hx ((add_mem_B_iff hrm hy x).mp (hyx ▸ hmem))
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hx]
      rw [← integral_indicator (B_measurable m), ← heq_ind]
      exact MeasureTheory.integral_add_right_eq_self (μ := mu) ((B m).indicator φ.1) y
    rw [setIntegral_congr_fun (B_measurable r) hconst, MeasureTheory.setIntegral_const,
      smul_eq_mul, mu_real_B r]
    have hpow : (3 : ℝ) ^ ((r : ℤ) - n) = (3 : ℝ) ^ (-(n : ℤ)) * (3 : ℝ) ^ r := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
    rw [hpow]; ring

private lemma dDist_outerTest_dDist (m n k : ℕ) (φ : TestSpace 3) :
    dDist m (outerTest (dDist n) k φ) =
      if m < k ∧ n < k then (if m = n then dDist n φ else 0)
      else if k ≤ m ∧ k ≤ n then (2 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) * dDist m φ
      else 0 := by
  have houter_sub : outerTest (dDist n) k φ = outerTest (eDist n) k φ - outerTest (eDist (n + 1)) k φ := by
    ext x; rfl
  rw [houter_sub, map_sub]
  dsimp [dDist, LinearMap.sub_apply]
  rw [eDist_outerTest_eDist m n k φ, eDist_outerTest_eDist (m + 1) n k φ,
    eDist_outerTest_eDist m (n + 1) k φ, eDist_outerTest_eDist (m + 1) (n + 1) k φ]
  by_cases hm : m < k <;> by_cases hn : n < k
  · simp only [hm, hn, and_self, ↓reduceIte]
    have hmin1 : min n k = n := min_eq_left hn.le
    have hmin2 : min (n + 1) k = n + 1 := min_eq_left hn
    rw [hmin1, hmin2, sub_self, zpow_zero, one_mul, sub_self, zpow_zero, one_mul]
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · rw [if_neg hlt.ne, max_eq_right hlt.le, max_eq_right hlt,
        max_eq_right (by omega), max_eq_right (by omega)]
      ring
    · rw [if_pos rfl, max_self, max_eq_left (Nat.le_succ m),
        max_eq_right (Nat.le_succ m), max_self]
      ring
    · rw [if_neg hgt.ne', max_eq_left hgt.le, max_eq_left (by omega),
        max_eq_left hgt, max_eq_left (by omega)]
      ring
  · have hkn : k ≤ n := not_lt.mp hn
    simp only [hm, hn, and_false, ↓reduceIte, not_le.mpr hm, false_and]
    have hmin1 : min n k = k := min_eq_right hkn
    have hmin2 : min (n + 1) k = k := min_eq_right (le_trans hkn (Nat.le_succ n))
    rw [hmin1, hmin2, max_eq_right hm.le, max_eq_right hm]
    ring
  · have hkm : k ≤ m := not_lt.mp hm
    simp only [hm, hn, false_and, ↓reduceIte, not_le.mpr hn, and_false]
    have hmin1 : min n k = n := min_eq_left hn.le
    have hmin2 : min (n + 1) k = n + 1 := min_eq_left hn
    rw [hmin1, hmin2, sub_self, zpow_zero, one_mul, sub_self, zpow_zero, one_mul,
      max_eq_left (le_trans hn.le hkm), max_eq_left (le_trans hn.le (le_trans hkm (Nat.le_succ m))),
      max_eq_left (le_trans hn hkm), max_eq_left (le_trans hn (le_trans hkm (Nat.le_succ m)))]
    ring
  · have hkm : k ≤ m := not_lt.mp hm
    have hkn : k ≤ n := not_lt.mp hn
    simp only [hm, hn, ↓reduceIte, hkm, hkn, and_self]
    have hmin1 : min n k = k := min_eq_right hkn
    have hmin2 : min (n + 1) k = k := min_eq_right (le_trans hkn (Nat.le_succ n))
    rw [hmin1, hmin2, max_eq_left hkm, max_eq_left (le_trans hkm (Nat.le_succ m))]
    have hpow : (3 : ℝ) ^ ((k : ℤ) - ↑(n + 1)) = (1 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) := by
      have hexp : (k : ℤ) - ↑(n + 1) = ((k : ℤ) - n) + (-1) := by omega
      rw [hexp, zpow_add₀ (by norm_num), zpow_neg_one]
      ring
    rw [hpow]
    ring

private lemma fDist_outerTest_eDist (n k : ℕ) (φ : TestSpace 3) :
    fDist (outerTest (eDist n) k φ) = (3 : ℝ) ^ ((↑(min n k) : ℤ) - n) * fDist φ := by
  dsimp [fDist, outerTest, innerTest, eDist]
  have hinner : ∀ x : ℚ_[3], (∫ y in B n, (Metric.closedBall (0 : ℚ_[3]) ((3 : ℝ) ^ k)).indicator
      (fun y => φ.1 (x + y)) y ∂mu) = ∫ y in B (min n k), φ.1 (x + y) ∂mu := by
    intro x
    change ∫ y in B n, (B k).indicator (fun y => φ.1 (x + y)) y ∂mu = _
    rw [setIntegral_indicator (B_measurable k), B_inter]
  simp_rw [hinner, MeasureTheory.integral_const_mul]
  let r := min n k
  obtain ⟨R, hR⟩ := φ.2.2.isBounded.subset_closedBall (0 : ℚ_[3])
  obtain ⟨K, hK⟩ := exists_nat_ge R
  have hRK : R ≤ (3 : ℝ) ^ K := hK.trans (nat_le_three_pow K)
  let M := max K r
  have hsupp : ∀ x ∉ B M, (∫ y in B r, φ.1 (x + y) ∂mu) = 0 := by
    intro x hx
    have hzero : ∀ y ∈ B r, φ.1 (x + y) = 0 := by
      intro y hy
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hxy : ‖x + y‖ ≤ (3 : ℝ) ^ K := by
        have h1 : ‖x + y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hmem
        exact h1.trans hRK
      have hxyB : x + y ∈ B M := by
        have : ‖x + y‖ ≤ (3 : ℝ) ^ M := hxy.trans (pow_le_pow_right₀ (by norm_num) (le_max_left K r))
        simpa [B, mem_closedBall, dist_zero_right] using this
      have hyB : -y ∈ B M := by
        have hy' : ‖-y‖ ≤ (3 : ℝ) ^ r := by simpa [B, mem_closedBall, dist_zero_right, norm_neg] using hy
        have : ‖-y‖ ≤ (3 : ℝ) ^ M := hy'.trans (pow_le_pow_right₀ (by norm_num) (le_max_right K r))
        simpa [B, mem_closedBall, dist_zero_right] using this
      have hxB : x ∈ B M := by
        have hsum := B_add_mem (le_refl M) hxyB hyB
        simpa using hsum
      exact hx hxB
    rw [setIntegral_eq_zero_of_forall_eq_zero hzero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have hcont : Continuous (fun p : ℚ_[3] × ℚ_[3] => φ.1 (p.1 + p.2)) :=
    (test_continuous φ).comp continuous_add
  have hint_prod : Integrable (Function.uncurry fun x y : ℚ_[3] => φ.1 (x + y))
      ((mu.restrict (B M)).prod (mu.restrict (B r))) := by
    have hcomp : IsCompact (B M ×ˢ B r) := (B_compact M).prod (B_compact r)
    have hion := hcont.continuousOn.integrableOn_compact (μ := mu.prod mu) hcomp
    rw [Measure.prod_restrict]
    exact hion
  rw [integral_integral_swap hint_prod]
  have hrow : ∀ y ∈ B r, (∫ x in B M, φ.1 (x + y) ∂mu) = ∫ z, φ.1 z ∂mu := by
    intro y hy
    have hsupp_y : ∀ x ∉ B M, φ.1 (x + y) = 0 := by
      intro x hx
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hxy : x + y ∈ B M := by
        have h1 : ‖x + y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hmem
        have h2 : ‖x + y‖ ≤ (3 : ℝ) ^ M :=
          h1.trans (hRK.trans (pow_le_pow_right₀ (by norm_num) (le_max_left K r)))
        simpa [B, mem_closedBall, dist_zero_right] using h2
      have hy' : -y ∈ B M := by
        have : ‖-y‖ ≤ (3 : ℝ) ^ r := by simpa [B, mem_closedBall, dist_zero_right, norm_neg] using hy
        simpa [B, mem_closedBall, dist_zero_right] using
          this.trans (pow_le_pow_right₀ (by norm_num) (le_max_right K r))
      exact hx (by simpa using B_add_mem (le_refl M) hxy hy')
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_y]
    exact MeasureTheory.integral_add_right_eq_self (μ := mu) φ.1 y
  rw [setIntegral_congr_fun (B_measurable r) hrow, MeasureTheory.setIntegral_const,
    smul_eq_mul, mu_real_B r]
  have hpow : (3 : ℝ) ^ (-(n : ℤ)) * ((3 : ℝ) ^ r * ∫ z, φ.1 z ∂mu) =
      (3 : ℝ) ^ ((r : ℤ) - n) * ∫ z, φ.1 z ∂mu := by
    have hp : (3 : ℝ) ^ (-(n : ℤ)) * (3 : ℝ) ^ r = (3 : ℝ) ^ ((r : ℤ) - n) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
    rw [← mul_assoc, hp]
  exact hpow

private lemma fDist_outerTest_dDist (n k : ℕ) (φ : TestSpace 3) :
    fDist (outerTest (dDist n) k φ) =
      if k ≤ n then (2 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) * fDist φ else 0 := by
  have houter_sub : outerTest (dDist n) k φ = outerTest (eDist n) k φ - outerTest (eDist (n + 1)) k φ := by
    ext x; rfl
  rw [houter_sub, map_sub, fDist_outerTest_eDist n k φ, fDist_outerTest_eDist (n + 1) k φ]
  by_cases hkn : k ≤ n
  · rw [if_pos hkn, min_eq_right hkn, min_eq_right (le_trans hkn (Nat.le_succ n))]
    have hpow : (3 : ℝ) ^ ((k : ℤ) - ↑(n + 1)) = (1 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) := by
      have hexp : (k : ℤ) - ↑(n + 1) = ((k : ℤ) - n) + (-1) := by omega
      rw [hexp, zpow_add₀ (by norm_num), zpow_neg_one]
      ring
    rw [hpow]; ring
  · have hnk : n < k := not_le.mp hkn
    rw [if_neg hkn, min_eq_left hnk.le, min_eq_left hnk, sub_self, sub_self, zpow_zero]
    ring

private lemma norm_outer_dDist_bound (n k : ℕ) (φ : TestSpace 3) (x : ℚ_[3]) :
    ‖(outerTest (dDist n) k φ).1 x‖ ≤
      2 * (3 : ℝ) ^ (-(n : ℤ)) * ∫ y in B k, |φ.1 (x + y)| ∂mu := by
  change |dDist n (innerTest k φ x)| ≤ _
  have h := abs_dDist_le n (innerTest k φ x)
  have heq : ∫ y, |(innerTest k φ x).1 y| ∂mu = ∫ y in B k, |φ.1 (x + y)| ∂mu := by
    have hind : (fun y : ℚ_[3] => |(innerTest k φ x).1 y|) =
        (B k).indicator (fun y => |φ.1 (x + y)|) := by
      ext y
      by_cases hy : y ∈ B k
      · have hy' : y ∈ closedBall (0 : ℚ_[3]) ((3 : ℝ) ^ k) := hy
        simp [innerTest, B, hy']
      · have hy' : y ∉ closedBall (0 : ℚ_[3]) ((3 : ℝ) ^ k) := hy
        simp [innerTest, B, hy']
    rw [hind, integral_indicator (B_measurable k)]
  rwa [heq] at h

private lemma integral_abs_inner_le (k : ℕ) (φ : TestSpace 3) :
    Integrable (fun x : ℚ_[3] => ∫ y in B k, |φ.1 (x + y)| ∂mu) mu ∧
    ∫ x, (∫ y in B k, |φ.1 (x + y)| ∂mu) ∂mu = (3 : ℝ) ^ k * ∫ z, |φ.1 z| ∂mu := by
  obtain ⟨R, hR⟩ := φ.2.2.isBounded.subset_closedBall (0 : ℚ_[3])
  obtain ⟨K, hK⟩ := exists_nat_ge R
  have hRK : R ≤ (3 : ℝ) ^ K := hK.trans (nat_le_three_pow K)
  let M := max K k
  have hsupp : ∀ x ∉ B M, (∫ y in B k, |φ.1 (x + y)| ∂mu) = 0 := by
    intro x hx
    have hzero : ∀ y ∈ B k, |φ.1 (x + y)| = 0 := by
      intro y hy
      rw [abs_eq_zero]
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hxyB : x + y ∈ B M := by
        have h1 : ‖x + y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hmem
        have h2 : ‖x + y‖ ≤ (3 : ℝ) ^ M :=
          h1.trans (hRK.trans (pow_le_pow_right₀ (by norm_num) (le_max_left K k)))
        simpa [B, mem_closedBall, dist_zero_right] using h2
      have hy' : -y ∈ B M := by
        have : ‖-y‖ ≤ (3 : ℝ) ^ k := by simpa [B, mem_closedBall, dist_zero_right, norm_neg] using hy
        simpa [B, mem_closedBall, dist_zero_right] using
          this.trans (pow_le_pow_right₀ (by norm_num) (le_max_right K k))
      exact hx (by simpa using B_add_mem (le_refl M) hxyB hy')
    exact setIntegral_eq_zero_of_forall_eq_zero hzero
  have hcont_g : Continuous (fun x : ℚ_[3] => ∫ y in B k, |φ.1 (x + y)| ∂mu) := by
    have heq_f : (fun x : ℚ_[3] => ∫ y in B k, |φ.1 (x + y)| ∂mu) =
        (outerTest fDist k ⟨fun z => |φ.1 z|, φ.2.1.comp abs, φ.2.2.comp_left abs_zero⟩).1 := by
      ext x
      dsimp [outerTest, fDist, innerTest]
      rw [← integral_indicator (B_measurable k)]
      rfl
    rw [heq_f]
    exact (outerTest fDist k ⟨fun z => |φ.1 z|, φ.2.1.comp abs,
      φ.2.2.comp_left abs_zero⟩).2.1.continuous
  have hcomp_g : HasCompactSupport (fun x : ℚ_[3] => ∫ y in B k, |φ.1 (x + y)| ∂mu) := by
    refine HasCompactSupport.of_support_subset_isCompact (B_compact M) ?_
    intro x hx
    by_contra hnot
    exact hx (hsupp x hnot)
  have hint_g : Integrable (fun x : ℚ_[3] => ∫ y in B k, |φ.1 (x + y)| ∂mu) mu :=
    hcont_g.integrable_of_hasCompactSupport hcomp_g
  refine ⟨hint_g, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
  have hcont : Continuous (fun p : ℚ_[3] × ℚ_[3] => |φ.1 (p.1 + p.2)|) :=
    ((test_continuous φ).abs).comp continuous_add
  have hint_prod : Integrable (Function.uncurry fun x y : ℚ_[3] => |φ.1 (x + y)|)
      ((mu.restrict (B M)).prod (mu.restrict (B k))) := by
    have hcomp : IsCompact (B M ×ˢ B k) := (B_compact M).prod (B_compact k)
    have hion := hcont.continuousOn.integrableOn_compact (μ := mu.prod mu) hcomp
    rw [Measure.prod_restrict]
    exact hion
  rw [integral_integral_swap hint_prod]
  have hrow : ∀ y ∈ B k, (∫ x in B M, |φ.1 (x + y)| ∂mu) = ∫ z, |φ.1 z| ∂mu := by
    intro y hy
    have hsupp_y : ∀ x ∉ B M, |φ.1 (x + y)| = 0 := by
      intro x hx
      rw [abs_eq_zero]
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hxy : x + y ∈ B M := by
        have h1 : ‖x + y‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hmem
        have h2 : ‖x + y‖ ≤ (3 : ℝ) ^ M :=
          h1.trans (hRK.trans (pow_le_pow_right₀ (by norm_num) (le_max_left K k)))
        simpa [B, mem_closedBall, dist_zero_right] using h2
      have hy' : -y ∈ B M := by
        have : ‖-y‖ ≤ (3 : ℝ) ^ k := by simpa [B, mem_closedBall, dist_zero_right, norm_neg] using hy
        simpa [B, mem_closedBall, dist_zero_right] using
          this.trans (pow_le_pow_right₀ (by norm_num) (le_max_right K k))
      exact hx (by simpa using B_add_mem (le_refl M) hxy hy')
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_y]
    exact MeasureTheory.integral_add_right_eq_self (μ := mu) (fun z => |φ.1 z|) y
  rw [setIntegral_congr_fun (B_measurable k) hrow, MeasureTheory.setIntegral_const,
    smul_eq_mul, mu_real_B k]

private lemma isConv_f_g_zero : IsConv fDist gDist 0 := by
  intro φ
  have hf_eq : ∀ k : ℕ, fDist (outerTest gDist k φ) =
      5 * ∑' n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) * fDist (outerTest (dDist n) k φ) := by
    intro k
    dsimp [fDist]
    have heq_fn : (outerTest gDist k φ).1 =
        fun x => 5 * ∑' n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) * (outerTest (dDist n) k φ).1 x := rfl
    rw [heq_fn, integral_const_mul]
    congr 1
    let F : ℕ → ℚ_[3] → ℝ := fun n x => (2 : ℝ) ^ (-(n : ℤ)) * (outerTest (dDist n) k φ).1 x
    have hF_int : ∀ n : ℕ, Integrable (F n) mu := fun n =>
      (test_integrable (outerTest (dDist n) k φ)).const_mul _
    obtain ⟨hg_int, hg_eq⟩ := integral_abs_inner_le k φ
    have hF_sum : Summable (fun n : ℕ => ∫ x, ‖F n x‖ ∂mu) := by
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 6 : ℝ) < 1)).mul_left
          (2 * ((3 : ℝ) ^ k * ∫ z, |φ.1 z| ∂mu)))
      have hle : ∀ x : ℚ_[3], ‖F n x‖ ≤
          2 * (1 / 6 : ℝ) ^ n * ∫ y in B k, |φ.1 (x + y)| ∂mu := by
        intro x
        dsimp [F]
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have h1 : ‖(outerTest (dDist n) k φ).1 x‖ ≤
            2 * (3 : ℝ) ^ (-(n : ℤ)) * ∫ y in B k, |φ.1 (x + y)| ∂mu :=
          norm_outer_dDist_bound n k φ x
        calc (2 : ℝ) ^ (-(n : ℤ)) * |(outerTest (dDist n) k φ).1 x|
            ≤ (2 : ℝ) ^ (-(n : ℤ)) * (2 * (3 : ℝ) ^ (-(n : ℤ)) * ∫ y in B k, |φ.1 (x + y)| ∂mu) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * ((2 : ℝ) ^ (-(n : ℤ)) * (3 : ℝ) ^ (-(n : ℤ))) * ∫ y in B k, |φ.1 (x + y)| ∂mu := by ring
          _ = 2 * (1 / 6 : ℝ) ^ n * ∫ y in B k, |φ.1 (x + y)| ∂mu := by rw [pow_inv_six]
      have h_int_le := integral_mono (hF_int n).norm (hg_int.const_mul _) hle
      rw [integral_const_mul, hg_eq] at h_int_le
      calc ∫ x, ‖F n x‖ ∂mu ≤ 2 * (1 / 6 : ℝ) ^ n * ((3 : ℝ) ^ k * ∫ z, |φ.1 z| ∂mu) := h_int_le
        _ = 2 * ((3 : ℝ) ^ k * ∫ z, |φ.1 z| ∂mu) * (1 / 6 : ℝ) ^ n := by ring
    rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    congr 1; ext n; dsimp [F]; rw [integral_const_mul]
  simp_rw [hf_eq, fDist_outerTest_dDist]
  let C : ℝ := 5 * ((2 / 3 : ℝ) * (6 / 5 : ℝ) * |fDist φ|)
  have hnorm_le : ∀ k : ℕ, ‖5 * ∑' n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) *
      (if k ≤ n then (2 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) * fDist φ else 0)‖ ≤
      C * (1 / 2 : ℝ) ^ k := by
    intro k
    have hsplit : (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ)) *
        (if k ≤ n then (2 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) * fDist φ else 0)) =
        fun n : ℕ => if k ≤ n then ((2 / 3 : ℝ) * (3 : ℝ) ^ k * fDist φ) * (1 / 6 : ℝ) ^ n else 0 := by
      ext n
      split_ifs
      · have hpow : (2 : ℝ) ^ (-(n : ℤ)) * (3 : ℝ) ^ ((k : ℤ) - n) = (3 : ℝ) ^ k * (1 / 6 : ℝ) ^ n := by
          rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_natCast,
            mul_left_comm ((2 : ℝ) ^ (-(n : ℤ))), pow_inv_six]
        calc (2 : ℝ) ^ (-(n : ℤ)) * ((2 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) * fDist φ)
            = (2 / 3 : ℝ) * ((2 : ℝ) ^ (-(n : ℤ)) * (3 : ℝ) ^ ((k : ℤ) - n)) * fDist φ := by ring
          _ = (2 / 3 : ℝ) * ((3 : ℝ) ^ k * (1 / 6 : ℝ) ^ n) * fDist φ := by rw [hpow]
          _ = ((2 / 3 : ℝ) * (3 : ℝ) ^ k * fDist φ) * (1 / 6 : ℝ) ^ n := by ring
      · ring
    rw [hsplit, tsum_ite_ge_const_mul_pow k _ (1 / 6) (by norm_num) (by norm_num)]
    have hgeom_val : (1 - (1 / 6 : ℝ))⁻¹ = 6 / 5 := by norm_num
    rw [hgeom_val, Real.norm_eq_abs]
    have hpow2 : (3 : ℝ) ^ k * (1 / 6 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by
      rw [← mul_pow]; ring
    have hcalc : |5 * (((2 / 3 : ℝ) * (3 : ℝ) ^ k * fDist φ * (1 / 6 : ℝ) ^ k) * (6 / 5))| =
        C * (1 / 2 : ℝ) ^ k := by
      calc |5 * (((2 / 3 : ℝ) * (3 : ℝ) ^ k * fDist φ * (1 / 6 : ℝ) ^ k) * (6 / 5))|
          = |5 * ((2 / 3 : ℝ) * (6 / 5 : ℝ) * fDist φ) * ((3 : ℝ) ^ k * (1 / 6 : ℝ) ^ k)| := by
            congr 1; ring
        _ = C * (1 / 2 : ℝ) ^ k := by
            rw [hpow2, abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5),
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 / 3 : ℝ) * (6 / 5 : ℝ)),
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)]
    exact le_of_eq hcalc
  have htend : Tendsto (fun k : ℕ => C * (1 / 2 : ℝ) ^ k) atTop (nhds 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using tendsto_const_nhds.mul hp
  rw [LinearMap.zero_apply]
  exact squeeze_zero_norm hnorm_le htend

private lemma isConv_g_h_five_e0 : IsConv gDist hDist ((5 : ℝ) • eDist 0) := by
  intro φ
  have hd_outer : ∀ m k : ℕ, dDist m (outerTest hDist k φ) =
      ∑' n : ℕ, (2 : ℝ) ^ n * dDist m (outerTest (dDist n) k φ) := by
    intro m k
    have he_outer : ∀ j : ℕ, eDist j (outerTest hDist k φ) =
        ∑' n : ℕ, (2 : ℝ) ^ n * eDist j (outerTest (dDist n) k φ) := by
      intro j
      dsimp [eDist]
      have heq_fn : (outerTest hDist k φ).1 =
          fun x => ∑' n : ℕ, (2 : ℝ) ^ n * (outerTest (dDist n) k φ).1 x := rfl
      rw [heq_fn]
      let F : ℕ → ℚ_[3] → ℝ := fun n x => (2 : ℝ) ^ n * (outerTest (dDist n) k φ).1 x
      have hF_int : ∀ n : ℕ, Integrable (F n) (mu.restrict (B j)) := fun n =>
        (test_integrableOn (outerTest (dDist n) k φ) (B j)).const_mul _
      obtain ⟨hg_int, hg_eq⟩ := integral_abs_inner_le k φ
      have hF_sum : Summable (fun n : ℕ => ∫ x in B j, ‖F n x‖ ∂mu) := by
        refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
          (fun n => ?_) ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)).mul_left
            (2 * ((3 : ℝ) ^ k * ∫ z, |φ.1 z| ∂mu)))
        have hle : ∀ x : ℚ_[3], ‖F n x‖ ≤
            2 * (2 / 3 : ℝ) ^ n * ∫ y in B k, |φ.1 (x + y)| ∂mu := by
          intro x
          dsimp [F]
          rw [abs_mul, abs_of_nonneg (by positivity)]
          have h1 := norm_outer_dDist_bound n k φ x
          calc (2 : ℝ) ^ n * |(outerTest (dDist n) k φ).1 x|
              ≤ (2 : ℝ) ^ n * (2 * (3 : ℝ) ^ (-(n : ℤ)) * ∫ y in B k, |φ.1 (x + y)| ∂mu) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 2 * ((2 : ℝ) ^ n * (3 : ℝ) ^ (-(n : ℤ))) * ∫ y in B k, |φ.1 (x + y)| ∂mu := by ring
            _ = 2 * (2 / 3 : ℝ) ^ n * ∫ y in B k, |φ.1 (x + y)| ∂mu := by rw [pow_two_thirds]
        have h_set_le : ∫ x in B j, ‖F n x‖ ∂mu ≤ ∫ x, ‖F n x‖ ∂mu :=
          setIntegral_le_integral ((test_integrable (outerTest (dDist n) k φ)).const_mul _).norm
            (Eventually.of_forall fun _ => norm_nonneg _)
        have h_all_le := integral_mono ((test_integrable (outerTest (dDist n) k φ)).const_mul _).norm
          (hg_int.const_mul _) hle
        rw [integral_const_mul, hg_eq] at h_all_le
        calc ∫ x in B j, ‖F n x‖ ∂mu ≤ ∫ x, ‖F n x‖ ∂mu := h_set_le
          _ ≤ 2 * (2 / 3 : ℝ) ^ n * ((3 : ℝ) ^ k * ∫ z, |φ.1 z| ∂mu) := h_all_le
          _ = 2 * ((3 : ℝ) ^ k * ∫ z, |φ.1 z| ∂mu) * (2 / 3 : ℝ) ^ n := by ring
      have hsum_int := integral_tsum_of_summable_integral_norm hF_int hF_sum
      rw [← hsum_int, ← tsum_mul_left]
      congr 1
      ext n
      rw [integral_const_mul]
      ring
    have hs_e : ∀ j : ℕ, Summable (fun n : ℕ => (2 : ℝ) ^ n * eDist j (outerTest (dDist n) k φ)) := by
      intro j
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)).mul_left
          (2 * (3 : ℝ) ^ k * ∫ z, |φ.1 z| ∂mu)) ?_
      · intro n
        have houter_sub : outerTest (dDist n) k φ = outerTest (eDist n) k φ - outerTest (eDist (n + 1)) k φ := by
          ext x; rfl
        rw [houter_sub, map_sub, eDist_outerTest_eDist, eDist_outerTest_eDist]
        have he1 := abs_eDist_le (max j (min n k)) φ
        have he2 := abs_eDist_le (max j (min (n + 1) k)) φ
        have hmin1_le : (↑(min n k) : ℤ) ≤ k := Int.ofNat_le.mpr (min_le_right n k)
        have hmin2_le : (↑(min (n + 1) k) : ℤ) ≤ k := Int.ofNat_le.mpr (min_le_right (n + 1) k)
        have hzp1 : (3 : ℝ) ^ ((↑(min n k) : ℤ) - n) ≤ (3 : ℝ) ^ ((k : ℤ) - n) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hzp2 : (3 : ℝ) ^ ((↑(min (n + 1) k) : ℤ) - ↑(n + 1)) ≤ (3 : ℝ) ^ ((k : ℤ) - n) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have hm1 : (3 : ℝ) ^ (-(↑(max j (min n k)) : ℤ)) ≤ 1 := by
          have : -(↑(max j (min n k)) : ℤ) ≤ 0 := by omega
          exact (zpow_le_zpow_right₀ (by norm_num) this).trans_eq (zpow_zero _)
        have hm2 : (3 : ℝ) ^ (-(↑(max j (min (n + 1) k)) : ℤ)) ≤ 1 := by
          have : -(↑(max j (min (n + 1) k)) : ℤ) ≤ 0 := by omega
          exact (zpow_le_zpow_right₀ (by norm_num) this).trans_eq (zpow_zero _)
        have hi : 0 ≤ ∫ z, |φ.1 z| ∂mu := integral_nonneg fun _ => abs_nonneg _
        have h3k_n : (3 : ℝ) ^ ((k : ℤ) - n) = (3 : ℝ) ^ k * (3 : ℝ) ^ (-(n : ℤ)) := by
          rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_natCast]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        have habs_sub := abs_sub ((3 : ℝ) ^ ((↑(min n k) : ℤ) - n) * eDist (max j (min n k)) φ)
          ((3 : ℝ) ^ ((↑(min (n + 1) k) : ℤ) - ↑(n + 1)) * eDist (max j (min (n + 1) k)) φ)
        have hterm1 : |(3 : ℝ) ^ ((↑(min n k) : ℤ) - n) * eDist (max j (min n k)) φ| ≤
            (3 : ℝ) ^ k * (3 : ℝ) ^ (-(n : ℤ)) * ∫ z, |φ.1 z| ∂mu := by
          rw [abs_mul, abs_of_nonneg (by positivity), ← h3k_n]
          calc (3 : ℝ) ^ ((↑(min n k) : ℤ) - n) * |eDist (max j (min n k)) φ|
              ≤ (3 : ℝ) ^ ((k : ℤ) - n) * ((3 : ℝ) ^ (-(↑(max j (min n k)) : ℤ)) * ∫ z, |φ.1 z| ∂mu) :=
                mul_le_mul hzp1 he1 (abs_nonneg _) (by positivity)
            _ ≤ (3 : ℝ) ^ ((k : ℤ) - n) * (1 * ∫ z, |φ.1 z| ∂mu) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm1 hi) (by positivity)
            _ = (3 : ℝ) ^ ((k : ℤ) - n) * ∫ z, |φ.1 z| ∂mu := by ring
        have hterm2 : |(3 : ℝ) ^ ((↑(min (n + 1) k) : ℤ) - ↑(n + 1)) * eDist (max j (min (n + 1) k)) φ| ≤
            (3 : ℝ) ^ k * (3 : ℝ) ^ (-(n : ℤ)) * ∫ z, |φ.1 z| ∂mu := by
          rw [abs_mul, abs_of_nonneg (by positivity), ← h3k_n]
          calc (3 : ℝ) ^ ((↑(min (n + 1) k) : ℤ) - ↑(n + 1)) * |eDist (max j (min (n + 1) k)) φ|
              ≤ (3 : ℝ) ^ ((k : ℤ) - n) * ((3 : ℝ) ^ (-(↑(max j (min (n + 1) k)) : ℤ)) * ∫ z, |φ.1 z| ∂mu) :=
                mul_le_mul hzp2 he2 (abs_nonneg _) (by positivity)
            _ ≤ (3 : ℝ) ^ ((k : ℤ) - n) * (1 * ∫ z, |φ.1 z| ∂mu) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm2 hi) (by positivity)
            _ = (3 : ℝ) ^ ((k : ℤ) - n) * ∫ z, |φ.1 z| ∂mu := by ring
        have hsum_bd : |(3 : ℝ) ^ ((↑(min n k) : ℤ) - n) * eDist (max j (min n k)) φ -
              (3 : ℝ) ^ ((↑(min (n + 1) k) : ℤ) - ↑(n + 1)) * eDist (max j (min (n + 1) k)) φ| ≤
            2 * ((3 : ℝ) ^ k * (3 : ℝ) ^ (-(n : ℤ)) * ∫ z, |φ.1 z| ∂mu) :=
          habs_sub.trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
        calc (2 : ℝ) ^ n * |_ - _|
            ≤ (2 : ℝ) ^ n * (2 * ((3 : ℝ) ^ k * (3 : ℝ) ^ (-(n : ℤ)) * ∫ z, |φ.1 z| ∂mu)) :=
              mul_le_mul_of_nonneg_left hsum_bd (by positivity)
          _ = (2 * (3 : ℝ) ^ k * ∫ z, |φ.1 z| ∂mu) * ((2 : ℝ) ^ n * (3 : ℝ) ^ (-(n : ℤ))) := by ring
          _ = (2 * (3 : ℝ) ^ k * ∫ z, |φ.1 z| ∂mu) * (2 / 3 : ℝ) ^ n := by rw [pow_two_thirds]
    change eDist m (outerTest hDist k φ) - eDist (m + 1) (outerTest hDist k φ) =
      ∑' n : ℕ, (2 : ℝ) ^ n * (eDist m (outerTest (dDist n) k φ) - eDist (m + 1) (outerTest (dDist n) k φ))
    rw [he_outer m, he_outer (m + 1), ← Summable.tsum_sub (hs_e m) (hs_e (m + 1))]
    congr 1; ext n; ring
  have hformula : ∀ k : ℕ, gDist (outerTest hDist k φ) =
      5 * (eDist 0 φ - eDist k φ) +
      5 * (∑' m : ℕ, ∑' n : ℕ, if k ≤ m ∧ k ≤ n then
        (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ n * ((2 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) * dDist m φ) else 0) := by
    intro k
    dsimp [gDist]
    simp_rw [hd_outer, dDist_outerTest_dDist]
    have hterm_eq : ∀ m : ℕ, (2 : ℝ) ^ (-(m : ℤ)) * ∑' n : ℕ, (2 : ℝ) ^ n *
        (if m < k ∧ n < k then (if m = n then dDist n φ else 0)
         else if k ≤ m ∧ k ≤ n then (2 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) * dDist m φ else 0) =
        (if m < k then dDist m φ else 0) +
        ∑' n : ℕ, (if k ≤ m ∧ k ≤ n then
          (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ n * ((2 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) * dDist m φ) else 0) := by
      intro m
      by_cases hm : m < k
      · rw [if_pos hm]
        have hfin : (fun n : ℕ => (2 : ℝ) ^ n *
            (if m < k ∧ n < k then (if m = n then dDist n φ else 0)
             else if k ≤ m ∧ k ≤ n then (2 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) * dDist m φ else 0)) =
            fun n : ℕ => if n = m then (2 : ℝ) ^ m * dDist m φ else 0 := by
          ext n
          by_cases hnm : n = m
          · subst hnm; simp [hm]
          · by_cases hn : n < k <;> simp [hm, hn, hnm, Ne.symm hnm, not_le.mpr hm]
        have hzero : (fun n : ℕ => if k ≤ m ∧ k ≤ n then
            (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ n * ((2 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) * dDist m φ) else 0) =
            fun _ : ℕ => (0 : ℝ) := by
          ext n; simp [not_le.mpr hm]
        rw [hfin, hzero, tsum_ite_eq, tsum_zero, add_zero]
        have h2m : (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ m = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
        rw [← mul_assoc, h2m, one_mul]
      · have hkm : k ≤ m := not_lt.mp hm
        rw [if_neg hm, zero_add, ← tsum_mul_left]
        congr 1; ext n
        by_cases hn : k ≤ n
        · simp [hm, hkm, hn, not_lt.mpr hn]; ring
        · simp [hm, hkm, hn]
    simp_rw [hterm_eq]
    have hs_fin : Summable (fun m : ℕ => if m < k then dDist m φ else 0) :=
      summable_of_ne_finset_zero (s := Finset.range k) fun m hm => by
        rw [Finset.mem_range] at hm; simp [hm]
    have hs_tail : Summable (fun m : ℕ => ∑' n : ℕ, if k ≤ m ∧ k ≤ n then
        (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ n * ((2 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) * dDist m φ) else 0) := by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 6 : ℝ) < 1)).mul_left
          (8 * (3 : ℝ) ^ k * ∫ z, |φ.1 z| ∂mu)) ?_
      · intro m
        have hbound_n : ∀ n : ℕ, ‖if k ≤ m ∧ k ≤ n then
            (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ n * ((2 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) * dDist m φ) else 0‖ ≤
            (4 / 3 * (3 : ℝ) ^ k * (∫ z, |φ.1 z| ∂mu) * (1 / 6 : ℝ) ^ m) * (2 / 3 : ℝ) ^ n := by
          intro n
          split_ifs
          · have hpn : (2 : ℝ) ^ n * (3 : ℝ) ^ ((k : ℤ) - n) = (3 : ℝ) ^ k * (2 / 3 : ℝ) ^ n := by
              rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_natCast,
                mul_left_comm ((2 : ℝ) ^ n), pow_two_thirds]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), abs_of_nonneg (by positivity)]
            calc (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ n * ((2 / 3) * (3 : ℝ) ^ ((k : ℤ) - n) * |dDist m φ|)
                ≤ (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ n * ((2 / 3) * (3 : ℝ) ^ ((k : ℤ) - n) *
                    (2 * (3 : ℝ) ^ (-(m : ℤ)) * ∫ z, |φ.1 z| ∂mu)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_dDist_le m φ) (by positivity))
                    (by positivity)
              _ = (4 / 3 : ℝ) * ((2 : ℝ) ^ (-(m : ℤ)) * (3 : ℝ) ^ (-(m : ℤ))) *
                    ((2 : ℝ) ^ n * (3 : ℝ) ^ ((k : ℤ) - n)) * (∫ z, |φ.1 z| ∂mu) := by ring
              _ = (4 / 3 * (3 : ℝ) ^ k * (∫ z, |φ.1 z| ∂mu) * (1 / 6 : ℝ) ^ m) * (2 / 3 : ℝ) ^ n := by
                  rw [pow_inv_six, hpn]; ring
          · rw [norm_zero]
            have hi : 0 ≤ ∫ z, |φ.1 z| ∂mu := integral_nonneg fun _ => abs_nonneg _
            positivity
        have hsum_n : Summable (fun n : ℕ => if k ≤ m ∧ k ≤ n then
            (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ n * ((2 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) * dDist m φ) else 0) :=
          Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (2 / 3 : ℝ) < 1)).mul_left
            (4 / 3 * (3 : ℝ) ^ k * (∫ z, |φ.1 z| ∂mu) * (1 / 6 : ℝ) ^ m)) hbound_n
        have hle_sum := norm_tsum_le_tsum_norm hsum_n.norm
        have hsum_bd := hsum_n.norm.tsum_le_tsum hbound_n
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hsum_bd
        have hgeom3 : (1 - (2 / 3 : ℝ))⁻¹ = 3 := by norm_num
        rw [hgeom3] at hsum_bd
        have hi : 0 ≤ ∫ z, |φ.1 z| ∂mu := integral_nonneg fun _ => abs_nonneg _
        calc ‖∑' n : ℕ, _‖ ≤ ∑' n : ℕ, ‖_‖ := hle_sum
          _ ≤ (4 / 3 * (3 : ℝ) ^ k * (∫ z, |φ.1 z| ∂mu) * (1 / 6 : ℝ) ^ m) * 3 := hsum_bd
          _ ≤ (8 * (3 : ℝ) ^ k * ∫ z, |φ.1 z| ∂mu) * (1 / 6 : ℝ) ^ m := by
              have : 0 ≤ (3 : ℝ) ^ k * (∫ z, |φ.1 z| ∂mu) * (1 / 6 : ℝ) ^ m := by positivity
              linarith
    rw [Summable.tsum_add hs_fin hs_tail, mul_add]
    congr 1
    rw [tsum_eq_sum (s := Finset.range k) (fun m hm => by rw [Finset.mem_range] at hm; simp [hm])]
    have hsum_tel : ∑ m ∈ Finset.range k, (if m < k then dDist m φ else 0) = eDist 0 φ - eDist k φ := by
      calc ∑ m ∈ Finset.range k, (if m < k then dDist m φ else 0)
          = ∑ m ∈ Finset.range k, (eDist m φ - eDist (m + 1) φ) := by
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [Finset.mem_range] at hm; rw [if_pos hm]; rfl
        _ = eDist 0 φ - eDist k φ := Finset.sum_range_sub' (fun m => eDist m φ) k
    rw [hsum_tel]
  simp_rw [hformula]
  have he_tend : Tendsto (fun k : ℕ => 5 * (eDist 0 φ - eDist k φ)) atTop (nhds (5 * eDist 0 φ)) := by
    have hbound : ∀ k : ℕ, ‖eDist k φ‖ ≤ (∫ x, |φ.1 x| ∂mu) * (1 / 3 : ℝ) ^ k := by
      intro k
      have heq : (3 : ℝ) ^ (-(k : ℤ)) * ∫ x, |φ.1 x| ∂mu = (∫ x, |φ.1 x| ∂mu) * (1 / 3 : ℝ) ^ k := by
        rw [zpow_neg, zpow_natCast, ← inv_pow, one_div]; ring
      rw [Real.norm_eq_abs, ← heq]
      exact abs_eDist_le k φ
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1)
    have hek : Tendsto (fun k : ℕ => eDist k φ) atTop (nhds 0) :=
      squeeze_zero_norm hbound (by simpa using tendsto_const_nhds.mul hp)
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.sub hek)
  have htail_tend : Tendsto (fun k : ℕ => 5 * ∑' m : ℕ, ∑' n : ℕ,
      if k ≤ m ∧ k ≤ n then
        (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ n * ((2 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) * dDist m φ)
      else 0) atTop (nhds 0) := by
    let C : ℝ := 5 * (4 / 3 * (6 / 5) * 3 * ∫ z, |φ.1 z| ∂mu)
    have htail_bd : ∀ k : ℕ, ‖5 * ∑' m : ℕ, ∑' n : ℕ,
        if k ≤ m ∧ k ≤ n then
          (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ n * ((2 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) * dDist m φ)
        else 0‖ ≤ C * (1 / 3 : ℝ) ^ k := by
      intro k
      have hm_bd : ∀ m : ℕ, ‖∑' n : ℕ, if k ≤ m ∧ k ≤ n then
          (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ n * ((2 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) * dDist m φ) else 0‖ ≤
          if k ≤ m then (4 / 3 * 3 * (∫ z, |φ.1 z| ∂mu) * (3 : ℝ) ^ k * (1 / 6 : ℝ) ^ m * (2 / 3 : ℝ) ^ k) else 0 := by
        intro m
        by_cases hkm : k ≤ m
        · rw [if_pos hkm]
          have hbound_n : ∀ n : ℕ, ‖if k ≤ m ∧ k ≤ n then
              (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ n * ((2 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) * dDist m φ) else 0‖ ≤
              if k ≤ n then (4 / 3 * (∫ z, |φ.1 z| ∂mu) * (3 : ℝ) ^ k * (1 / 6 : ℝ) ^ m) * (2 / 3 : ℝ) ^ n else 0 := by
            intro n
            by_cases hkn : k ≤ n
            · rw [if_pos ⟨hkm, hkn⟩, if_pos hkn]
              have hpn : (2 : ℝ) ^ n * (3 : ℝ) ^ ((k : ℤ) - n) = (3 : ℝ) ^ k * (2 / 3 : ℝ) ^ n := by
                rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_natCast,
                  mul_left_comm ((2 : ℝ) ^ n), pow_two_thirds]
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
                abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
                abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3), abs_of_nonneg (by positivity)]
              calc (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ n * ((2 / 3) * (3 : ℝ) ^ ((k : ℤ) - n) * |dDist m φ|)
                  ≤ (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ n * ((2 / 3) * (3 : ℝ) ^ ((k : ℤ) - n) *
                      (2 * (3 : ℝ) ^ (-(m : ℤ)) * ∫ z, |φ.1 z| ∂mu)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_dDist_le m φ) (by positivity))
                      (by positivity)
                _ = (4 / 3 : ℝ) * ((2 : ℝ) ^ (-(m : ℤ)) * (3 : ℝ) ^ (-(m : ℤ))) *
                      ((2 : ℝ) ^ n * (3 : ℝ) ^ ((k : ℤ) - n)) * (∫ z, |φ.1 z| ∂mu) := by ring
                _ = (4 / 3 * (∫ z, |φ.1 z| ∂mu) * (3 : ℝ) ^ k * (1 / 6 : ℝ) ^ m) * (2 / 3 : ℝ) ^ n := by
                    rw [pow_inv_six, hpn]; ring
            · simp [hkn]
          have hs_dom : Summable (fun n : ℕ => if k ≤ n then
              (4 / 3 * (∫ z, |φ.1 z| ∂mu) * (3 : ℝ) ^ k * (1 / 6 : ℝ) ^ m) * (2 / 3 : ℝ) ^ n else 0) :=
            Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
              (fun n => by split_ifs <;> [exact le_refl _; exact by positivity])
              ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
          have hs_n : Summable (fun n : ℕ => if k ≤ m ∧ k ≤ n then
              (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ n * ((2 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) * dDist m φ) else 0) :=
            Summable.of_norm_bounded hs_dom hbound_n
          have h1 := (norm_tsum_le_tsum_norm hs_n.norm).trans (hs_n.norm.tsum_le_tsum hbound_n hs_dom)
          have hshift_n : (∑' n : ℕ, if k ≤ n then
              (4 / 3 * (∫ z, |φ.1 z| ∂mu) * (3 : ℝ) ^ k * (1 / 6 : ℝ) ^ m) * (2 / 3 : ℝ) ^ n else 0) =
              (4 / 3 * (∫ z, |φ.1 z| ∂mu) * (3 : ℝ) ^ k * (1 / 6 : ℝ) ^ m) * (2 / 3 : ℝ) ^ k * 3 := by
            rw [tsum_ite_ge_const_mul_pow k _ (2 / 3) (by norm_num) (by norm_num)]
            have h3 : (1 - (2 / 3 : ℝ))⁻¹ = 3 := by norm_num
            rw [h3]
          rw [hshift_n] at h1
          exact h1.trans_eq (by ring)
        · simp [hkm]
      have hs_m_dom : Summable (fun m : ℕ => if k ≤ m then
          (4 / 3 * 3 * (∫ z, |φ.1 z| ∂mu) * (3 : ℝ) ^ k * (2 / 3 : ℝ) ^ k) * (1 / 6 : ℝ) ^ m else 0) :=
        Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
          (fun m => by split_ifs <;> [exact le_refl _; exact by positivity])
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 6 : ℝ) < 1)).mul_left _)
      have hs_m : Summable (fun m : ℕ => ∑' n : ℕ, if k ≤ m ∧ k ≤ n then
          (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ n * ((2 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) * dDist m φ) else 0) :=
        Summable.of_norm_bounded hs_m_dom fun m => by
          calc ‖∑' n : ℕ, _‖ ≤ if k ≤ m then
                (4 / 3 * 3 * (∫ z, |φ.1 z| ∂mu) * (3 : ℝ) ^ k * (1 / 6 : ℝ) ^ m * (2 / 3 : ℝ) ^ k) else 0 := hm_bd m
            _ = if k ≤ m then (4 / 3 * 3 * (∫ z, |φ.1 z| ∂mu) * (3 : ℝ) ^ k * (2 / 3 : ℝ) ^ k) * (1 / 6 : ℝ) ^ m else 0 := by
                split_ifs <;> ring
      have htot : ‖∑' m : ℕ, ∑' n : ℕ, if k ≤ m ∧ k ≤ n then
            (2 : ℝ) ^ (-(m : ℤ)) * (2 : ℝ) ^ n * ((2 / 3 : ℝ) * (3 : ℝ) ^ ((k : ℤ) - n) * dDist m φ) else 0‖ ≤
          ∑' m : ℕ, if k ≤ m then
            (4 / 3 * 3 * (∫ z, |φ.1 z| ∂mu) * (3 : ℝ) ^ k * (2 / 3 : ℝ) ^ k) * (1 / 6 : ℝ) ^ m else 0 :=
        (norm_tsum_le_tsum_norm hs_m.norm).trans (hs_m.norm.tsum_le_tsum (fun m => by
          calc ‖∑' n : ℕ, _‖ ≤ _ := hm_bd m
            _ = _ := by split_ifs <;> ring) hs_m_dom)
      have hshift_m : (∑' m : ℕ, if k ≤ m then
          (4 / 3 * 3 * (∫ z, |φ.1 z| ∂mu) * (3 : ℝ) ^ k * (2 / 3 : ℝ) ^ k) * (1 / 6 : ℝ) ^ m else 0) =
          (4 / 3 * 3 * (∫ z, |φ.1 z| ∂mu) * (3 : ℝ) ^ k * (2 / 3 : ℝ) ^ k) * (1 / 6 : ℝ) ^ k * (6 / 5) := by
        rw [tsum_ite_ge_const_mul_pow k _ (1 / 6) (by norm_num) (by norm_num)]
        have h65 : (1 - (1 / 6 : ℝ))⁻¹ = 6 / 5 := by norm_num
        rw [h65]
      rw [hshift_m] at htot
      have hpow_tot : (3 : ℝ) ^ k * (2 / 3 : ℝ) ^ k * (1 / 6 : ℝ) ^ k = (1 / 3 : ℝ) ^ k := by
        rw [← mul_pow, ← mul_pow]; ring
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5)]
      calc 5 * ‖∑' m : ℕ, _‖ ≤ 5 * ((4 / 3 * 3 * (∫ z, |φ.1 z| ∂mu) * (3 : ℝ) ^ k * (2 / 3 : ℝ) ^ k) *
              (1 / 6 : ℝ) ^ k * (6 / 5)) := mul_le_mul_of_nonneg_left htot (by norm_num)
        _ = C * ((3 : ℝ) ^ k * (2 / 3 : ℝ) ^ k * (1 / 6 : ℝ) ^ k) := by dsimp [C]; ring
        _ = C * (1 / 3 : ℝ) ^ k := by rw [hpow_tot]
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1)
    exact squeeze_zero_norm htail_bd (by simpa using tendsto_const_nhds.mul hp)
  simpa [LinearMap.smul_apply, smul_eq_mul] using he_tend.add htail_tend

private lemma isConv_f_five_e0 : IsConv fDist ((5 : ℝ) • eDist 0) ((5 : ℝ) • fDist) := by
  intro φ
  have heq : ∀ k : ℕ, fDist (outerTest ((5 : ℝ) • eDist 0) k φ) = ((5 : ℝ) • fDist) φ := by
    intro k
    have houter : outerTest ((5 : ℝ) • eDist 0) k φ = (5 : ℝ) • outerTest (eDist 0) k φ := by
      ext x; simp [outerTest]
    rw [houter, map_smul, fDist_outerTest_eDist]
    simp
  simp_rw [heq]
  exact tendsto_const_nhds

private lemma five_fDist_ne_zero : (5 : ℝ) • fDist ≠ 0 := by
  have hcl : IsLocallyConstant ((B 0).indicator (fun _ : ℚ_[3] => (1 : ℝ))) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    by_cases hx : x ∈ B 0
    · filter_upwards [(B_clopen 0).isOpen.mem_nhds hx] with z hz
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hx]
    · filter_upwards [(B_clopen 0).isClosed.isOpen_compl.mem_nhds hx] with z hz
      rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hx]
  have hcomp : HasCompactSupport ((B 0).indicator (fun _ : ℚ_[3] => (1 : ℝ))) :=
    HasCompactSupport.of_support_subset_isCompact (B_compact 0) Set.support_indicator_subset
  let φ0 : TestSpace 3 := ⟨(B 0).indicator (fun _ : ℚ_[3] => (1 : ℝ)), hcl, hcomp⟩
  have hval : ((5 : ℝ) • fDist) φ0 = 5 := by
    have hint : ∫ _x in B 0, (1 : ℝ) ∂mu = mu.real (B 0) • (1 : ℝ) :=
      MeasureTheory.setIntegral_const (1 : ℝ)
    rw [LinearMap.smul_apply, smul_eq_mul]
    dsimp [fDist, φ0]
    rw [integral_indicator (B_measurable 0), hint, smul_eq_mul, mu_real_B 0]
    norm_num
  intro heq
  have := congrArg (fun L : TestSpace 3 →ₗ[ℝ] ℝ => L φ0) heq
  rw [hval, LinearMap.zero_apply] at this
  norm_num at this

end
end OMA.P_mo_207503

/-- Proof of `OMA.S_mo_207503.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_207503.main := by
  intro hall
  have hconv0 : IsConv (0 : TestSpace 3 →ₗ[ℝ] ℝ) OMA.P_mo_207503.hDist 0 := fun _ =>
    tendsto_const_nhds
  have heq := hall 3 OMA.P_mo_207503.fDist OMA.P_mo_207503.gDist OMA.P_mo_207503.hDist
    0 ((5 : ℝ) • OMA.P_mo_207503.eDist 0) 0 ((5 : ℝ) • OMA.P_mo_207503.fDist)
    OMA.P_mo_207503.isConv_f_g_zero hconv0
    OMA.P_mo_207503.isConv_g_h_five_e0 OMA.P_mo_207503.isConv_f_five_e0
  exact OMA.P_mo_207503.five_fDist_ne_zero heq.symm
