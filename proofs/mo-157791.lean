import OMAStatements.S_mo_157791
import Mathlib

/-!
# Disproof of MO-157791

Credit: @Andyi955

We prove `¬ (type_of% @OMA.S_mo_157791.main)`: there is no family of Borel probability
distributions `μ lam` (`lam > 0`) on `[0, ∞)` with CDFs `F(t)^lam` (where `F = cdf (μ 1)`
vanishes on `(-∞, 0]` and maps `[0, ∞)` onto `[0, 1)`) that is closed under additive convolution.

## Proof outline
1. Form an i.i.d. sequence `X_i ~ μ 1` via `Measure.infinitePi`. By additive closure, the partial
   sum `S_k = X_0 + ... + X_{k-1}` has law `μ (g k)` for some `g k > 0`, so
   `P{S_k ≤ t} = F(t)^(g k)`.
2. Laplace transform + Markov inequality at `t₀ > 0` with `F(t₀) = 1/2` gives `g k / k → ∞`.
3. A two-case union bound on `{S_k > t}` combined with dyadic induction proves `1 - F(t) = O(t⁻³)`,
   whence `X_0 ∈ L²(P)` with positive mean `m` and positive variance `v`.
4. By the Central Limit Theorem and the Portmanteau theorem, for every `z ∈ ℝ`,
   `F(n m + z √n)^(g n) → Φ(z)` where `Φ(z) = (gaussianReal 0 v).real (Iic z)`.
   Comparing `S_n` and `S_{n + r_n}` with `r_n = ⌊√n / m⌋` at `t_n = n m + z √n` shows that
   `g (n + r_n) / g n → log (Φ (z - 1)) / log (Φ z)`, independent of `z`.
5. Hence `Φ(z - 1) = Φ(z)^L` for all `z ∈ ℝ` with `L > 1`, so `Φ(-n) = Φ(0)^(L^n)` decays
   doubly exponentially, contradicting the Gaussian density lower bound on `[-n-1, -n]`.
-/

namespace MO157791Proof

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real ENNReal NNReal

section Elementary

private lemma nat_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ m ihm =>
    push_cast
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith

private lemma exp_neg_le_one_sub_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hpos : 0 < 1 + x := by linarith
  have hprod : 1 ≤ (1 - x / 2) * (1 + x) := by
    have : (1 - x / 2) * (1 + x) - 1 = x * (1 - x) / 2 := by ring
    nlinarith
  have hinv : (Real.exp x)⁻¹ ≤ (1 + x)⁻¹ := inv_anti₀ hpos h1
  rw [Real.exp_neg]
  calc (Real.exp x)⁻¹ ≤ (1 + x)⁻¹ := hinv
    _ ≤ 1 - x / 2 := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      exact hprod

private lemma one_sub_rpow_ge {q g : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hg : 1 ≤ g) (hgq : g * q ≤ 1) :
    g * q / 2 ≤ 1 - (1 - q) ^ g := by
  have h1 : 1 - q ≤ Real.exp (-q) := by linarith [Real.add_one_le_exp (-q)]
  have h2 : (1 - q) ^ g ≤ (Real.exp (-q)) ^ g :=
    Real.rpow_le_rpow (by linarith) h1 (by linarith)
  have h3 : (Real.exp (-q)) ^ g = Real.exp (-(g * q)) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have h4 : Real.exp (-(g * q)) ≤ 1 - g * q / 2 :=
    exp_neg_le_one_sub_half (by positivity) hgq
  linarith

private lemma cubic_le_pow_one_add {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (hn : 3 ≤ n) :
    ((n.choose 3 : ℝ) * δ ^ 3) ≤ (1 + δ) ^ n := by
  rw [add_comm, add_pow]
  have hmem : 3 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hnonneg : ∀ i ∈ Finset.range (n + 1), 0 ≤ δ ^ i * 1 ^ (n - i) * (n.choose i : ℝ) := by
    intro i _
    positivity
  have hle := Finset.single_le_sum hnonneg hmem
  simpa [mul_comm, mul_left_comm, mul_assoc] using hle

private lemma gaussianPDFReal_ge_of_sq_le (v : ℝ≥0) (hv : v ≠ 0) {x M : ℝ}
    (hsq : x ^ 2 ≤ M ^ 2) :
    (√(2 * π * v))⁻¹ * Real.exp (-(M ^ 2) / (2 * v)) ≤ gaussianPDFReal 0 v x := by
  unfold gaussianPDFReal
  rw [sub_zero]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end Elementary

section GaussianImpossibility

private noncomputable def gaussCDF (v : ℝ≥0) (z : ℝ) : ℝ :=
  (gaussianReal 0 v).real (Set.Iic z)

private lemma gaussCDF_eq_integral (v : ℝ≥0) (hv : v ≠ 0) (z : ℝ) :
    gaussCDF v z = ∫ x in Set.Iic z, gaussianPDFReal 0 v x := by
  unfold gaussCDF
  rw [Measure.real, gaussianReal_apply_eq_integral 0 hv (Set.Iic z)]
  rw [ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Iic (fun x _ => gaussianPDFReal_nonneg 0 v x)

private lemma gaussCDF_pos (v : ℝ≥0) (hv : v ≠ 0) (z : ℝ) : 0 < gaussCDF v z := by
  rw [gaussCDF_eq_integral v hv z]
  have hsub : Set.Icc (z - 1) z ⊆ Set.Iic z := fun x hx => hx.2
  have hint : IntegrableOn (gaussianPDFReal 0 v) (Set.Iic z) volume :=
    (integrable_gaussianPDFReal 0 v).integrableOn
  have hle : ∫ x in Set.Icc (z - 1) z, gaussianPDFReal 0 v x ≤
      ∫ x in Set.Iic z, gaussianPDFReal 0 v x :=
    setIntegral_mono_set hint (ae_of_all _ (gaussianPDFReal_nonneg 0 v)) hsub.eventuallyLE
  have hbound : ∀ x ∈ Set.Icc (z - 1) z,
      (√(2 * π * v))⁻¹ * Real.exp (-((|z| + 1) ^ 2) / (2 * v)) ≤ gaussianPDFReal 0 v x := by
    intro x hx
    apply gaussianPDFReal_ge_of_sq_le v hv
    have hax : |x| ≤ |z| + 1 := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, neg_abs_le z, le_abs_self z]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg x) hax 2
  have hcpos : 0 < (√(2 * π * v))⁻¹ * Real.exp (-((|z| + 1) ^ 2) / (2 * v)) := by positivity
  have hconst : ∫ _x in Set.Icc (z - 1) z,
      ((√(2 * π * v))⁻¹ * Real.exp (-((|z| + 1) ^ 2) / (2 * v))) ≤
      ∫ x in Set.Icc (z - 1) z, gaussianPDFReal 0 v x :=
    setIntegral_mono_on (integrableOn_const (by simp))
      (hint.mono_set hsub) measurableSet_Icc hbound
  have hmeas : volume.real (Set.Icc (z - 1) z) = 1 := by
    rw [Real.volume_real_Icc]
    simp
  rw [setIntegral_const, smul_eq_mul, hmeas, one_mul] at hconst
  linarith

private lemma gaussCDF_lt_one (v : ℝ≥0) (hv : v ≠ 0) (z : ℝ) : gaussCDF v z < 1 := by
  have hsum : (gaussianReal 0 v).real (Set.Iic z) + (gaussianReal 0 v).real (Set.Ioi z) = 1 := by
    have hdisj : Disjoint (Set.Iic z) (Set.Ioi z) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge (show x ≤ z from hx1) (show z < x from hx2)
    have h := measureReal_union (μ := gaussianReal 0 v) hdisj measurableSet_Ioi
    rw [Set.Iic_union_Ioi, probReal_univ] at h
    exact h.symm
  have hpos : 0 < (gaussianReal 0 v).real (Set.Ioi z) := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 hv (Set.Ioi z),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
        (fun x _ => gaussianPDFReal_nonneg 0 v x))]
    have hsub : Set.Icc (z + 1) (z + 2) ⊆ Set.Ioi z := fun x hx => by
      change z < x
      linarith [hx.1]
    have hint : IntegrableOn (gaussianPDFReal 0 v) (Set.Ioi z) volume :=
      (integrable_gaussianPDFReal 0 v).integrableOn
    have hle : ∫ x in Set.Icc (z + 1) (z + 2), gaussianPDFReal 0 v x ≤
        ∫ x in Set.Ioi z, gaussianPDFReal 0 v x :=
      setIntegral_mono_set hint (ae_of_all _ (gaussianPDFReal_nonneg 0 v)) hsub.eventuallyLE
    have hbound : ∀ x ∈ Set.Icc (z + 1) (z + 2),
        (√(2 * π * v))⁻¹ * Real.exp (-((|z| + 2) ^ 2) / (2 * v)) ≤ gaussianPDFReal 0 v x := by
      intro x hx
      apply gaussianPDFReal_ge_of_sq_le v hv
      have hax : |x| ≤ |z| + 2 := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2, neg_abs_le z, le_abs_self z]
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg x) hax 2
    have hcpos : 0 < (√(2 * π * v))⁻¹ * Real.exp (-((|z| + 2) ^ 2) / (2 * v)) := by positivity
    have hconst : ∫ _x in Set.Icc (z + 1) (z + 2),
        ((√(2 * π * v))⁻¹ * Real.exp (-((|z| + 2) ^ 2) / (2 * v))) ≤
        ∫ x in Set.Icc (z + 1) (z + 2), gaussianPDFReal 0 v x :=
      setIntegral_mono_on (integrableOn_const (by simp))
        (hint.mono_set hsub) measurableSet_Icc hbound
    have hmeas : volume.real (Set.Icc (z + 1) (z + 2)) = 1 := by
      rw [Real.volume_real_Icc]
      norm_num
    rw [setIntegral_const, smul_eq_mul, hmeas, one_mul] at hconst
    linarith
  unfold gaussCDF
  linarith

private lemma gaussCDF_strictMono (v : ℝ≥0) (hv : v ≠ 0) : StrictMono (gaussCDF v) := by
  intro a b hab
  have hdiff : gaussCDF v b - gaussCDF v a = ∫ x in Set.Ioc a b, gaussianPDFReal 0 v x := by
    rw [gaussCDF_eq_integral v hv b, gaussCDF_eq_integral v hv a]
    have hunion : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := Set.Iic_union_Ioc_eq_Iic hab.le
    have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge (show x ≤ a from hx1) hx2.1
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
      (integrable_gaussianPDFReal 0 v).integrableOn
      (integrable_gaussianPDFReal 0 v).integrableOn]
    ring
  have hpos : 0 < ∫ x in Set.Ioc a b, gaussianPDFReal 0 v x := by
    have hbound : ∀ x ∈ Set.Ioc a b,
        (√(2 * π * v))⁻¹ * Real.exp (-((max |a| |b|) ^ 2) / (2 * v)) ≤ gaussianPDFReal 0 v x := by
      intro x hx
      apply gaussianPDFReal_ge_of_sq_le v hv
      have hax : |x| ≤ max |a| |b| := by
        rw [abs_le]
        constructor
        · linarith [hx.1, neg_abs_le a, le_max_left |a| |b|]
        · linarith [hx.2, le_abs_self b, le_max_right |a| |b|]
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg x) hax 2
    have hconst : ∫ _x in Set.Ioc a b,
        ((√(2 * π * v))⁻¹ * Real.exp (-((max |a| |b|) ^ 2) / (2 * v))) ≤
        ∫ x in Set.Ioc a b, gaussianPDFReal 0 v x :=
      setIntegral_mono_on (integrableOn_const (by simp))
        (integrable_gaussianPDFReal 0 v).integrableOn measurableSet_Ioc hbound
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab.le] at hconst
    have h1 : 0 < (b - a) * ((√(2 * π * v))⁻¹ * Real.exp (-((max |a| |b|) ^ 2) / (2 * v))) := by
      have : 0 < b - a := by linarith
      positivity
    linarith
  linarith

private lemma gaussCDF_continuous (v : ℝ≥0) (hv : v ≠ 0) : Continuous (gaussCDF v) := by
  have hlip : ∀ a b : ℝ, a ≤ b → gaussCDF v b - gaussCDF v a ≤ (√(2 * π * v))⁻¹ * (b - a) := by
    intro a b hab
    rw [gaussCDF_eq_integral v hv b, gaussCDF_eq_integral v hv a]
    have hunion : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := Set.Iic_union_Ioc_eq_Iic hab
    have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => not_lt_of_ge (show x ≤ a from hx1) hx2.1
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
      (integrable_gaussianPDFReal 0 v).integrableOn
      (integrable_gaussianPDFReal 0 v).integrableOn, add_sub_cancel_left]
    have hle : ∫ x in Set.Ioc a b, gaussianPDFReal 0 v x ≤
        ∫ _x in Set.Ioc a b, (√(2 * π * v))⁻¹ := by
      refine setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn
        (integrableOn_const (by simp)) measurableSet_Ioc (fun x _ => ?_)
      unfold gaussianPDFReal
      rw [sub_zero]
      have hexp : Real.exp (-x ^ 2 / (2 * v)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hvpos : (0 : ℝ) < 2 * v := by positivity
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hvpos.le
      calc (√(2 * π * v))⁻¹ * Real.exp (-x ^ 2 / (2 * v))
          ≤ (√(2 * π * v))⁻¹ * 1 := by gcongr
        _ = (√(2 * π * v))⁻¹ := mul_one _
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab, mul_comm] at hle
    exact hle
  rw [Metric.continuous_iff]
  intro a ε hε
  set K : ℝ := (√(2 * π * v))⁻¹
  have hK : 0 < K := by positivity
  refine ⟨ε / K, div_pos hε hK, fun b hab => ?_⟩
  rw [Real.dist_eq] at hab ⊢
  rcases le_total a b with h | h
  · have h1 : 0 ≤ gaussCDF v b - gaussCDF v a :=
      sub_nonneg.mpr ((gaussCDF_strictMono v hv).monotone h)
    rw [abs_of_nonneg h1]
    have h2 : gaussCDF v b - gaussCDF v a ≤ K * (b - a) := hlip a b h
    have h3 : b - a < ε / K := by rwa [abs_of_nonneg (sub_nonneg.mpr h)] at hab
    calc gaussCDF v b - gaussCDF v a ≤ K * (b - a) := h2
      _ < K * (ε / K) := mul_lt_mul_of_pos_left h3 hK
      _ = ε := mul_div_cancel₀ ε hK.ne'
  · have h1 : gaussCDF v b - gaussCDF v a ≤ 0 :=
      sub_nonpos.mpr ((gaussCDF_strictMono v hv).monotone h)
    rw [abs_of_nonpos h1, neg_sub]
    have h2 : gaussCDF v a - gaussCDF v b ≤ K * (a - b) := hlip b a h
    have h3 : a - b < ε / K := by
      rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub] at hab
      exact hab
    calc gaussCDF v a - gaussCDF v b ≤ K * (a - b) := h2
      _ < K * (ε / K) := mul_lt_mul_of_pos_left h3 hK
      _ = ε := mul_div_cancel₀ ε hK.ne'

private lemma gaussCDF_neg_nat_ge (v : ℝ≥0) (hv : v ≠ 0) (n : ℕ) :
    (√(2 * π * v))⁻¹ * Real.exp (-((n : ℝ) + 1) ^ 2 / (2 * v)) ≤ gaussCDF v (-(n : ℝ)) := by
  rw [gaussCDF_eq_integral v hv (-(n : ℝ))]
  have hsub : Set.Icc (-(n : ℝ) - 1) (-(n : ℝ)) ⊆ Set.Iic (-(n : ℝ)) := fun x hx => hx.2
  have hint : IntegrableOn (gaussianPDFReal 0 v) (Set.Iic (-(n : ℝ))) volume :=
    (integrable_gaussianPDFReal 0 v).integrableOn
  have hle : ∫ x in Set.Icc (-(n : ℝ) - 1) (-(n : ℝ)), gaussianPDFReal 0 v x ≤
      ∫ x in Set.Iic (-(n : ℝ)), gaussianPDFReal 0 v x :=
    setIntegral_mono_set hint (ae_of_all _ (gaussianPDFReal_nonneg 0 v)) hsub.eventuallyLE
  have hbound : ∀ x ∈ Set.Icc (-(n : ℝ) - 1) (-(n : ℝ)),
      (√(2 * π * v))⁻¹ * Real.exp (-((n : ℝ) + 1) ^ 2 / (2 * v)) ≤ gaussianPDFReal 0 v x := by
    intro x hx
    apply gaussianPDFReal_ge_of_sq_le v hv
    have hx1 : -((n : ℝ) + 1) ≤ x := by linarith [hx.1]
    have hx2 : x ≤ 0 := by linarith [hx.2, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith
  have hconst : ∫ _x in Set.Icc (-(n : ℝ) - 1) (-(n : ℝ)),
      ((√(2 * π * v))⁻¹ * Real.exp (-((n : ℝ) + 1) ^ 2 / (2 * v))) ≤
      ∫ x in Set.Icc (-(n : ℝ) - 1) (-(n : ℝ)), gaussianPDFReal 0 v x :=
    setIntegral_mono_on (integrableOn_const (by simp))
      (hint.mono_set hsub) measurableSet_Icc hbound
  have hmeas : volume.real (Set.Icc (-(n : ℝ) - 1) (-(n : ℝ))) = 1 := by
    rw [Real.volume_real_Icc]
    ring_nf
    simp
  rw [setIntegral_const, smul_eq_mul, hmeas, one_mul] at hconst
  linarith

private lemma no_power_shift_gaussian (v : ℝ≥0) (hv : v ≠ 0) (L : ℝ)
    (hL : ∀ z : ℝ, gaussCDF v z ^ L = gaussCDF v (z - 1)) : False := by
  have h0pos : 0 < gaussCDF v 0 := gaussCDF_pos v hv 0
  have h0lt1 : gaussCDF v 0 < 1 := gaussCDF_lt_one v hv 0
  have hlog0 : Real.log (gaussCDF v 0) < 0 := Real.log_neg h0pos h0lt1
  have hLgt1 : 1 < L := by
    have h1 : gaussCDF v 0 ^ L = gaussCDF v (-1) := by simpa using hL 0
    have hlt : gaussCDF v (-1) < gaussCDF v 0 := gaussCDF_strictMono v hv (by norm_num)
    have hlog1 : Real.log (gaussCDF v (-1)) < Real.log (gaussCDF v 0) :=
      Real.log_lt_log (gaussCDF_pos v hv (-1)) hlt
    rw [← h1, Real.log_rpow h0pos] at hlog1
    nlinarith
  have hiter : ∀ n : ℕ, gaussCDF v (-(n : ℝ)) = gaussCDF v 0 ^ (L ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := hL (-(n : ℝ))
      have hcast : -((n + 1 : ℕ) : ℝ) = -(n : ℝ) - 1 := by push_cast; ring
      rw [hcast, ← hstep, ih, ← Real.rpow_mul h0pos.le, pow_succ]
  set c : ℝ := -Real.log (gaussCDF v 0)
  have hc : 0 < c := by linarith
  set δ : ℝ := L - 1
  have hδ : 0 < δ := by linarith
  have hineq : ∀ n : ℕ, L ^ n * c ≤ ((n : ℝ) + 1) ^ 2 / (2 * v) + Real.log (√(2 * π * v)) := by
    intro n
    have hlb := gaussCDF_neg_nat_ge v hv n
    rw [hiter n] at hlb
    have hpos_l : 0 < (√(2 * π * v))⁻¹ * Real.exp (-((n : ℝ) + 1) ^ 2 / (2 * v)) := by positivity
    have hlog := Real.log_le_log hpos_l hlb
    rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_exp,
      Real.log_rpow h0pos, neg_div] at hlog
    dsimp [c]
    linarith
  set A : ℝ := 1 / (2 * v)
  set B : ℝ := Real.log (√(2 * π * v))
  have hA : 0 < A := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((12 * (A + |B| + 1)) / (δ ^ 3 * c) + 10)
  have hN10 : (10 : ℝ) < N := by
    have hpos : 0 < (12 * (A + |B| + 1)) / (δ ^ 3 * c) := by positivity
    linarith
  have hN3 : 3 ≤ N := by
    exact_mod_cast (by linarith : (3 : ℝ) ≤ N)
  have hpow : ((N.choose 3 : ℝ) * δ ^ 3) ≤ L ^ N := by
    have h := cubic_le_pow_one_add hδ N hN3
    simpa [δ] using h
  have hch : ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)) / 6 = (N.choose 3 : ℝ) := by
    have h1 : N.choose 3 * 6 = N * (N - 1) * (N - 2) := by
      have hcf := Nat.choose_mul_factorial_mul_factorial hN3
      have h3 : Nat.factorial 3 = 6 := by decide
      have hfact : N * (N - 1) * (N - 2) * (N - 3).factorial = N.factorial := by
        obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
        simp [Nat.factorial_succ]
        ring
      rw [h3] at hcf
      have hmul : N.choose 3 * 6 * (N - 3).factorial =
          N * (N - 1) * (N - 2) * (N - 3).factorial := by
        linarith
      exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (N - 3)) hmul
    have hcast : ((N.choose 3 : ℝ) * 6) = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) := by
      have h2 : ((N.choose 3 * 6 : ℕ) : ℝ) = ((N * (N - 1) * (N - 2) : ℕ) : ℝ) := by
        exact_mod_cast h1
      push_cast [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_sub (by omega : 2 ≤ N)] at h2
      exact h2
    linarith
  have hquad : ((N : ℝ) + 1) ^ 2 ≤ 2 * ((N : ℝ) - 1) * ((N : ℝ) - 2) := by nlinarith
  have hbig : (A + |B| + 1) * (2 * ((N : ℝ) - 1) * ((N : ℝ) - 2)) <
      ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)) / 6 * (δ ^ 3 * c) := by
    have hpos1 : 0 < ((N : ℝ) - 1) * ((N : ℝ) - 2) := by nlinarith
    have hNgt : (12 * (A + |B| + 1)) / (δ ^ 3 * c) < N := by linarith
    have hmul : 12 * (A + |B| + 1) < (N : ℝ) * (δ ^ 3 * c) := by
      rwa [div_lt_iff₀ (by positivity)] at hNgt
    nlinarith
  have hboundN := hineq N
  have hAB : ((N : ℝ) + 1) ^ 2 / (2 * v) + B ≤ (A + |B| + 1) * (((N : ℝ) + 1) ^ 2) := by
    have h1 : ((N : ℝ) + 1) ^ 2 / (2 * v) = A * ((N : ℝ) + 1) ^ 2 := by
      dsimp [A]; ring
    have h2 : B ≤ |B| := le_abs_self B
    have h3 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
    have h4 : 0 ≤ |B| := abs_nonneg B
    have h5 : B ≤ (|B| + 1) * ((N : ℝ) + 1) ^ 2 := by nlinarith
    linarith
  have hstep1 : (A + |B| + 1) * (((N : ℝ) + 1) ^ 2) ≤
      (A + |B| + 1) * (2 * ((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
    have hposA : 0 ≤ A + |B| + 1 := by positivity
    nlinarith
  have hstep2 : ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)) / 6 * (δ ^ 3 * c) ≤ L ^ N * c := by
    rw [hch]
    nlinarith
  linarith

end GaussianImpossibility

section MainDisproof

private lemma map_add_eq_conv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hind : IndepFun f g P) :
    P.map (fun ω => f ω + g ω) = Measure.conv (P.map f) (P.map g) := by
  have hprod : P.map (fun ω => (f ω, g ω)) = (P.map f).prod (P.map g) :=
    hind.map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable
  have hcomp : (fun p : ℝ × ℝ => p.1 + p.2) ∘ (fun ω => (f ω, g ω)) = fun ω => f ω + g ω := rfl
  unfold Measure.conv
  rw [← hprod, Measure.map_map (by fun_prop) (hf.prodMk hg), hcomp]

private lemma step1_superlinear
    (μ1 : Measure ℝ) [IsProbabilityMeasure μ1]
    (g : ℕ → ℝ)
    (hzero : ∀ t : ℝ, t ≤ 0 → cdf μ1 t = 0)
    (t₀ : ℝ) (ht₀_eq : cdf μ1 t₀ = 1 / 2)
    (hS_prob_le : ∀ k, 1 ≤ k → ∀ t : ℝ,
      (Measure.infinitePi (fun _ : ℕ => μ1)).real
        {ω : ℕ → ℝ | (∑ i ∈ Finset.range k, ω i) ≤ t} = (cdf μ1 t) ^ g k) :
    ∀ M : ℝ, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → M * (k : ℝ) ≤ g k := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => μ1)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  let S : ℕ → (ℕ → ℝ) → ℝ := fun k ω => ∑ i ∈ Finset.range k, ω i
  have hX_meas : ∀ i, Measurable (X i) := fun i => measurable_pi_apply i
  have hS_meas : ∀ k, Measurable (S k) := fun k =>
    Finset.measurable_sum (Finset.range k) (fun i _ => hX_meas i)
  have hX_map : ∀ i, P.map (X i) = μ1 := fun i => Measure.infinitePi_map_eval (fun _ : ℕ => μ1) i
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ1) (X := fun _ x => x) (fun _ => measurable_id)
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i =>
    ⟨(hX_meas i).aemeasurable, (hX_meas 0).aemeasurable, by rw [hX_map i, hX_map 0]⟩
  have hS_indep_X : ∀ k, IndepFun (S k) (X k) P := fun k => by
    have hSeq : S k = ∑ j ∈ Finset.range k, X j := by ext ω; simp [S, X]
    rw [hSeq]
    exact hindep.indepFun_finsetSum_of_notMem hX_meas (by simp : k ∉ Finset.range k)
  have hX_prob_le : ∀ i t, P.real {ω | X i ω ≤ t} = cdf μ1 t := by
    intro i t
    have hset : {ω | X i ω ≤ t} = X i ⁻¹' Set.Iic t := rfl
    rw [hset, Measure.real, ← Measure.map_apply (hX_meas i) measurableSet_Iic,
      hX_map i, ← Measure.real, ← cdf_eq_real]
  have hX_prob_gt : ∀ i t, P.real {ω | t < X i ω} = 1 - cdf μ1 t := by
    intro i t
    have hcompl : {ω | t < X i ω} = {ω | X i ω ≤ t}ᶜ := by ext ω; simp
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_le (hX_meas i) measurable_const),
      hX_prob_le i t]
  have hX_nonneg_ae : ∀ i, ∀ᵐ ω ∂P, 0 ≤ X i ω := by
    intro i
    have hpos : ∀ᵐ ω ∂P, 0 < X i ω := by
      rw [ae_iff]
      have hset : {ω | ¬ (0 < X i ω)} = X i ⁻¹' Set.Iic 0 := by ext ω; simp
      rw [hset, ← Measure.map_apply (hX_meas i) measurableSet_Iic, hX_map i,
        ← ofReal_cdf μ1 0, hzero 0 le_rfl, ENNReal.ofReal_zero]
    exact hpos.mono (fun _ h => h.le)
  let φ : ℝ → ℝ := fun s => ∫ ω, Real.exp (-s * X 0 ω) ∂P
  have hφ_int : ∀ s : ℝ, 0 ≤ s → ∀ i, Integrable (fun ω => Real.exp (-s * X i ω)) P := by
    intro s hs i
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [hX_nonneg_ae i] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith
  have hφ_pos : ∀ s : ℝ, 0 ≤ s → 0 < φ s := by
    intro s hs
    have hle : ∫ _ω in {ω | X 0 ω ≤ t₀}, Real.exp (-s * t₀) ∂P ≤
        ∫ ω in {ω | X 0 ω ≤ t₀}, Real.exp (-s * X 0 ω) ∂P := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (hφ_int s hs 0).integrableOn (measurableSet_le (hX_meas 0) measurable_const) ?_
      intro ω hω
      exact Real.exp_le_exp.mpr (by nlinarith [show X 0 ω ≤ t₀ from hω])
    have hle2 : ∫ ω in {ω | X 0 ω ≤ t₀}, Real.exp (-s * X 0 ω) ∂P ≤
        ∫ ω, Real.exp (-s * X 0 ω) ∂P :=
      setIntegral_le_integral (hφ_int s hs 0) (ae_of_all _ (fun ω => (Real.exp_pos _).le))
    rw [setIntegral_const, smul_eq_mul, hX_prob_le 0 t₀, ht₀_eq] at hle
    have hpos_l : 0 < (1 / 2 : ℝ) * Real.exp (-s * t₀) := by positivity
    exact lt_of_lt_of_le hpos_l (hle.trans hle2)
  have hφ_tendsto : Tendsto φ atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hrc : ContinuousWithinAt (cdf μ1) (Set.Ici 0) 0 := (cdf μ1).right_continuous 0
    have hF0 : cdf μ1 0 = 0 := hzero 0 le_rfl
    rw [Metric.continuousWithinAt_iff] at hrc
    obtain ⟨δ0, hδ0, hδ_spec⟩ := hrc (ε / 2) (by linarith)
    set δ : ℝ := δ0 / 2
    have hδ_pos : 0 < δ := by positivity
    have hFδ : cdf μ1 δ < ε / 2 := by
      have h1 := hδ_spec (show δ ∈ Set.Ici (0 : ℝ) from hδ_pos.le)
        (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; dsimp [δ]; linarith)
      rw [Real.dist_eq, hF0, sub_zero, abs_of_nonneg (cdf_nonneg μ1 δ)] at h1
      exact h1
    set s0 : ℝ := max 1 ((Real.log (2 / ε) + 1) / δ)
    refine ⟨s0, fun s hs => ?_⟩
    have hs_pos : 0 ≤ s := le_trans zero_le_one (le_trans (le_max_left 1 _) hs)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hφ_pos s hs_pos)]
    have hsplit : φ s = (∫ ω in {ω | X 0 ω ≤ δ}, Real.exp (-s * X 0 ω) ∂P) +
        (∫ ω in {ω | δ < X 0 ω}, Real.exp (-s * X 0 ω) ∂P) := by
      have hcompl : {ω | δ < X 0 ω} = {ω | X 0 ω ≤ δ}ᶜ := by ext ω; simp
      rw [hcompl]
      exact (integral_add_compl (measurableSet_le (hX_meas 0) measurable_const)
        (hφ_int s hs_pos 0)).symm
    have hpart1 : ∫ ω in {ω | X 0 ω ≤ δ}, Real.exp (-s * X 0 ω) ∂P ≤ cdf μ1 δ := by
      have h1 : ∫ ω in {ω | X 0 ω ≤ δ}, Real.exp (-s * X 0 ω) ∂P ≤
          ∫ _ω in {ω | X 0 ω ≤ δ}, (1 : ℝ) ∂P := by
        refine setIntegral_mono_ae_restrict (hφ_int s hs_pos 0).integrableOn
          (integrableOn_const (by simp)) ?_
        filter_upwards [ae_restrict_of_ae (hX_nonneg_ae 0)] with ω hω
        rw [Real.exp_le_one_iff]
        nlinarith
      rw [setIntegral_const, smul_eq_mul, mul_one, hX_prob_le 0 δ] at h1
      exact h1
    have hpart2 : ∫ ω in {ω | δ < X 0 ω}, Real.exp (-s * X 0 ω) ∂P ≤ Real.exp (-s * δ) := by
      have h1 : ∫ ω in {ω | δ < X 0 ω}, Real.exp (-s * X 0 ω) ∂P ≤
          ∫ _ω in {ω | δ < X 0 ω}, Real.exp (-s * δ) ∂P := by
        refine setIntegral_mono_on (hφ_int s hs_pos 0).integrableOn
          (integrableOn_const (by simp))
          (measurableSet_lt measurable_const (hX_meas 0)) ?_
        intro ω hω
        exact Real.exp_le_exp.mpr (by nlinarith [show δ < X 0 ω from hω])
      rw [setIntegral_const, smul_eq_mul] at h1
      have hmeas_le : P.real {ω | δ < X 0 ω} ≤ 1 := by
        rw [hX_prob_gt 0 δ]
        linarith [cdf_nonneg μ1 δ]
      calc ∫ ω in {ω | δ < X 0 ω}, Real.exp (-s * X 0 ω) ∂P
          ≤ P.real {ω | δ < X 0 ω} * Real.exp (-s * δ) := h1
        _ ≤ 1 * Real.exp (-s * δ) := by gcongr
        _ = Real.exp (-s * δ) := one_mul _
    have hexp_lt : Real.exp (-s * δ) < ε / 2 := by
      have hs2 : (Real.log (2 / ε) + 1) / δ ≤ s := le_trans (le_max_right _ _) hs
      have hmul : Real.log (2 / ε) + 1 ≤ s * δ := (div_le_iff₀ hδ_pos).mp hs2
      have hlt : -s * δ < Real.log (ε / 2) := by
        have hlog_inv : Real.log (2 / ε) = -Real.log (ε / 2) := by
          rw [Real.log_div (by positivity) (by positivity),
            Real.log_div (by positivity) (by positivity)]
          ring
        linarith
      calc Real.exp (-s * δ) < Real.exp (Real.log (ε / 2)) := Real.exp_lt_exp.mpr hlt
        _ = ε / 2 := Real.exp_log (by positivity)
    linarith
  have hS_laplace : ∀ s : ℝ, 0 ≤ s → ∀ k : ℕ,
      ∫ ω, Real.exp (-s * S k ω) ∂P = φ s ^ k := by
    intro s hs k
    induction k with
    | zero =>
      simp [S, probReal_univ]
    | succ k ih =>
      have hdecomp : (fun ω => Real.exp (-s * S (k + 1) ω)) =
          (fun ω => Real.exp (-s * S k ω)) * (fun ω => Real.exp (-s * X k ω)) := by
        ext ω
        simp only [S, X, Finset.sum_range_succ, Pi.mul_apply, mul_add, Real.exp_add]
      have hind_exp : IndepFun (fun ω => Real.exp (-s * S k ω))
          (fun ω => Real.exp (-s * X k ω)) P :=
        (hS_indep_X k).comp (by fun_prop : Measurable (fun x : ℝ => Real.exp (-s * x)))
          (by fun_prop : Measurable (fun x : ℝ => Real.exp (-s * x)))
      have hm1 : AEStronglyMeasurable (fun ω => Real.exp (-s * S k ω)) P := by fun_prop
      have hm2 : AEStronglyMeasurable (fun ω => Real.exp (-s * X k ω)) P := by fun_prop
      have hXk_eq : ∫ ω, Real.exp (-s * X k ω) ∂P = φ s :=
        ((hident k).comp (u := fun x => Real.exp (-s * x)) (by fun_prop)).integral_eq
      rw [hdecomp, hind_exp.integral_mul_eq_mul_integral hm1 hm2, ih, hXk_eq, pow_succ]
  intro M
  set M' : ℝ := max M 1
  have hM' : 1 ≤ M' := le_max_right M 1
  set ε : ℝ := Real.exp (-(2 * M' * Real.log 2))
  have hε : 0 < ε := Real.exp_pos _
  rw [Metric.tendsto_atTop] at hφ_tendsto
  obtain ⟨s0, hs0⟩ := hφ_tendsto ε hε
  set s : ℝ := max s0 1
  have hs_pos : 0 ≤ s := le_trans zero_le_one (le_max_right s0 1)
  have hφs_lt : φ s < ε := by
    have h1 := hs0 s (le_max_left s0 1)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hφ_pos s hs_pos)] at h1
    exact h1
  have hlog_φ : Real.log (φ s) < -(2 * M' * Real.log 2) := by
    calc Real.log (φ s) < Real.log ε := Real.log_lt_log (hφ_pos s hs_pos) hφs_lt
      _ = -(2 * M' * Real.log 2) := Real.log_exp _
  obtain ⟨N, hN⟩ := exists_nat_gt (s * t₀ / (M' * Real.log 2) + 1)
  refine ⟨max N 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
  have hkN : N ≤ k := le_trans (le_max_left N 1) hk
  have hS_int : Integrable (fun ω => Real.exp (-s * S k ω)) P := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    have hS_nonneg : ∀ᵐ ω ∂P, 0 ≤ S k ω := by
      have hall : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range k, 0 ≤ X i ω :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr (fun i _ => hX_nonneg_ae i)
      filter_upwards [hall] with ω hω
      exact Finset.sum_nonneg (fun i hi => hω i hi)
    filter_upwards [hS_nonneg] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith
  have hmarkov : Real.exp (-s * t₀) * (1 / 2 : ℝ) ^ g k ≤ φ s ^ k := by
    have h1 : ∫ _ω in {ω | S k ω ≤ t₀}, Real.exp (-s * t₀) ∂P ≤
        ∫ ω in {ω | S k ω ≤ t₀}, Real.exp (-s * S k ω) ∂P := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        hS_int.integrableOn (measurableSet_le (hS_meas k) measurable_const) ?_
      intro ω hω
      exact Real.exp_le_exp.mpr (by nlinarith [show S k ω ≤ t₀ from hω])
    have h2 : ∫ ω in {ω | S k ω ≤ t₀}, Real.exp (-s * S k ω) ∂P ≤
        ∫ ω, Real.exp (-s * S k ω) ∂P :=
      setIntegral_le_integral hS_int (ae_of_all _ (fun ω => (Real.exp_pos _).le))
    rw [setIntegral_const, smul_eq_mul, hS_prob_le k hk1 t₀, ht₀_eq, mul_comm] at h1
    rw [hS_laplace s hs_pos k] at h2
    exact h1.trans h2
  have hlog := Real.log_le_log (by positivity) hmarkov
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_rpow (by norm_num), Real.log_pow] at hlog
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  rw [hlog_half] at hlog
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hks : s * t₀ / (M' * Real.log 2) < (k : ℝ) := by
    have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkN
    linarith
  have hst : s * t₀ < (k : ℝ) * (M' * Real.log 2) := by
    rwa [div_lt_iff₀ (by positivity)] at hks
  have hgk_mul : M' * (k : ℝ) * Real.log 2 ≤ g k * Real.log 2 := by nlinarith
  have hgk_M' : M' * (k : ℝ) ≤ g k := le_of_mul_le_mul_right hgk_mul hlog2_pos
  have hM_le : M ≤ M' := le_max_left M 1
  nlinarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]

private lemma step2_memLp
    (μ1 : Measure ℝ) [IsProbabilityMeasure μ1]
    (g : ℕ → ℝ)
    (hzero : ∀ t : ℝ, t ≤ 0 → cdf μ1 t = 0)
    (hS_prob_le : ∀ k, 1 ≤ k → ∀ t : ℝ,
      (Measure.infinitePi (fun _ : ℕ => μ1)).real
        {ω : ℕ → ℝ | (∑ i ∈ Finset.range k, ω i) ≤ t} = (cdf μ1 t) ^ g k)
    (hg_superlinear : ∀ M : ℝ, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → M * (k : ℝ) ≤ g k) :
    MemLp (fun ω : ℕ → ℝ => ω 0) 2 (Measure.infinitePi (fun _ : ℕ => μ1)) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => μ1)
  let F : ℝ → ℝ := fun t => cdf μ1 t
  let q : ℝ → ℝ := fun t => 1 - F t
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  let S : ℕ → (ℕ → ℝ) → ℝ := fun k ω => ∑ i ∈ Finset.range k, ω i
  have hX_meas : ∀ i, Measurable (X i) := fun i => measurable_pi_apply i
  have hS_meas : ∀ k, Measurable (S k) := fun k =>
    Finset.measurable_sum (Finset.range k) (fun i _ => hX_meas i)
  have hX_map : ∀ i, P.map (X i) = μ1 := fun i => Measure.infinitePi_map_eval (fun _ : ℕ => μ1) i
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ1) (X := fun _ x => x) (fun _ => measurable_id)
  have hq_nonneg : ∀ t, 0 ≤ q t := fun t => by dsimp [q, F]; linarith [cdf_le_one μ1 t]
  have hq_le_one : ∀ t, q t ≤ 1 := fun t => by dsimp [q, F]; linarith [cdf_nonneg μ1 t]
  have hq_anti : Antitone q := fun a b hab => by dsimp [q, F]; linarith [monotone_cdf μ1 hab]
  have hq_tendsto : Tendsto q atTop (𝓝 0) := by
    have h1 : Tendsto F atTop (𝓝 1) := tendsto_cdf_atTop μ1
    simpa [q] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hX_prob_le : ∀ i t, P.real {ω | X i ω ≤ t} = F t := by
    intro i t
    have hset : {ω | X i ω ≤ t} = X i ⁻¹' Set.Iic t := rfl
    rw [hset, Measure.real, ← Measure.map_apply (hX_meas i) measurableSet_Iic,
      hX_map i, ← Measure.real, ← cdf_eq_real]
  have hX_prob_gt : ∀ i t, P.real {ω | t < X i ω} = q t := by
    intro i t
    have hcompl : {ω | t < X i ω} = {ω | X i ω ≤ t}ᶜ := by ext ω; simp
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_le (hX_meas i) measurable_const),
      hX_prob_le i t]
  have hS_prob_gt : ∀ k, 1 ≤ k → ∀ t : ℝ, P.real {ω | t < S k ω} = 1 - F t ^ g k := by
    intro k hk t
    have hcompl : {ω | t < S k ω} = {ω | S k ω ≤ t}ᶜ := by ext ω; simp
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_le (hS_meas k) measurable_const),
      hS_prob_le k hk t]
  have hX_nonneg_ae : ∀ᵐ ω ∂P, 0 ≤ X 0 ω := by
    have hpos : ∀ᵐ ω ∂P, 0 < X 0 ω := by
      rw [ae_iff]
      have hset : {ω | ¬ (0 < X 0 ω)} = X 0 ⁻¹' Set.Iic 0 := by ext ω; simp
      rw [hset, ← Measure.map_apply (hX_meas 0) measurableSet_Iic, hX_map 0,
        ← ofReal_cdf μ1 0, hzero 0 le_rfl, ENNReal.ofReal_zero]
    exact hpos.mono (fun _ h => h.le)
  obtain ⟨N32, hN32⟩ := hg_superlinear 32
  set k0 : ℕ := max N32 2
  have hk0_ge2 : 2 ≤ k0 := le_max_right N32 2
  have hk0_ge1 : 1 ≤ k0 := by omega
  have hgk0_ge : 32 * (k0 : ℝ) ≤ g k0 := hN32 k0 (le_max_left N32 2)
  have hgk0_ge1 : 1 ≤ g k0 := by
    have : (2 : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast hk0_ge2
    linarith
  have hk0_pos : (0 : ℝ) < (k0 : ℝ) := by positivity
  have htwo_case : ∀ t : ℝ, 0 < t →
      1 - F t ^ g k0 ≤ (k0 : ℝ) * q (t / 2) + (k0 : ℝ) ^ 2 * q (t / (2 * k0)) ^ 2 := by
    intro t ht
    rw [← hS_prob_gt k0 hk0_ge1 t]
    let E1 : Set (ℕ → ℝ) := ⋃ i ∈ Finset.range k0, {ω | t / 2 < X i ω}
    let E2 : Set (ℕ → ℝ) := ⋃ i ∈ Finset.range k0, ⋃ j ∈ (Finset.range k0).erase i,
      ({ω | t / (2 * k0) < X i ω} ∩ {ω | t / (2 * k0) < X j ω})
    have hcov : {ω | t < S k0 ω} ⊆ E1 ∪ E2 := by
      intro ω hω
      change t < ∑ i ∈ Finset.range k0, X i ω at hω
      by_cases h1 : ∃ i ∈ Finset.range k0, t / 2 < X i ω
      · left
        obtain ⟨i, hi, hxi⟩ := h1
        exact Set.mem_biUnion hi hxi
      · right
        push Not at h1
        let bad := (Finset.range k0).filter (fun i => t / (2 * k0) < X i ω)
        have hbad_gt1 : 1 < bad.card := by
          by_contra hle1
          push Not at hle1
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1c
          · have hsum_le : ∑ i ∈ Finset.range k0, X i ω ≤
                ∑ _i ∈ Finset.range k0, (t / (2 * k0)) := by
              refine Finset.sum_le_sum (fun i hi => ?_)
              by_contra hgt
              push Not at hgt
              have hmem : i ∈ bad := Finset.mem_filter.mpr ⟨hi, hgt⟩
              have := Finset.card_pos.mpr ⟨i, hmem⟩
              omega
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
            have hsimp : (k0 : ℝ) * (t / (2 * k0)) = t / 2 := by field_simp
            linarith
          · obtain ⟨i0, hi0_eq⟩ := Finset.card_eq_one.mp h1c
            have hi0_mem : i0 ∈ Finset.range k0 :=
              (Finset.mem_filter.mp (hi0_eq ▸ Finset.mem_singleton_self i0)).1
            have hsum_split : ∑ i ∈ Finset.range k0, X i ω =
                X i0 ω + ∑ i ∈ (Finset.range k0).erase i0, X i ω :=
              (Finset.add_sum_erase _ _ hi0_mem).symm
            have hrest : ∑ i ∈ (Finset.range k0).erase i0, X i ω ≤
                ∑ _i ∈ (Finset.range k0).erase i0, (t / (2 * k0)) := by
              refine Finset.sum_le_sum (fun i hi => ?_)
              have hi_ne : i ≠ i0 := (Finset.mem_erase.mp hi).1
              have hi_r : i ∈ Finset.range k0 := (Finset.mem_erase.mp hi).2
              by_contra hgt
              push Not at hgt
              have hmem : i ∈ bad := Finset.mem_filter.mpr ⟨hi_r, hgt⟩
              rw [hi0_eq, Finset.mem_singleton] at hmem
              exact hi_ne hmem
            rw [Finset.sum_const, Finset.card_erase_of_mem hi0_mem, Finset.card_range,
              nsmul_eq_mul] at hrest
            have hxi0 : X i0 ω ≤ t / 2 := h1 i0 hi0_mem
            have hcard_le : ((k0 - 1 : ℕ) : ℝ) ≤ (k0 : ℝ) - 1 := by
              rw [Nat.cast_sub hk0_ge1]; norm_num
            have hbound2 : ((k0 - 1 : ℕ) : ℝ) * (t / (2 * k0)) < t / 2 := by
              have hpos_frac : 0 < t / (2 * k0) := by positivity
              have hmul_lt : ((k0 - 1 : ℕ) : ℝ) * (t / (2 * k0)) <
                  (k0 : ℝ) * (t / (2 * k0)) := by
                have hlt : ((k0 - 1 : ℕ) : ℝ) < (k0 : ℝ) := by linarith
                exact mul_lt_mul_of_pos_right hlt hpos_frac
              have hsimp : (k0 : ℝ) * (t / (2 * k0)) = t / 2 := by field_simp
              linarith
            linarith
        obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hbad_gt1
        have hi_r : i ∈ Finset.range k0 := (Finset.mem_filter.mp hi).1
        have hxi : t / (2 * k0) < X i ω := (Finset.mem_filter.mp hi).2
        have hj_r : j ∈ Finset.range k0 := (Finset.mem_filter.mp hj).1
        have hxj : t / (2 * k0) < X j ω := (Finset.mem_filter.mp hj).2
        have hj_er : j ∈ (Finset.range k0).erase i := Finset.mem_erase.mpr ⟨hij.symm, hj_r⟩
        exact Set.mem_biUnion hi_r (Set.mem_biUnion hj_er ⟨hxi, hxj⟩)
    have hP_le : P.real {ω | t < S k0 ω} ≤ P.real E1 + P.real E2 := by
      calc P.real {ω | t < S k0 ω}
          ≤ P.real (E1 ∪ E2) := measureReal_mono hcov
        _ ≤ P.real E1 + P.real E2 := measureReal_union_le E1 E2
    have hE1_le : P.real E1 ≤ (k0 : ℝ) * q (t / 2) := by
      calc P.real E1
          ≤ ∑ i ∈ Finset.range k0, P.real {ω | t / 2 < X i ω} :=
            measureReal_biUnion_finset_le _ _
        _ = ∑ _i ∈ Finset.range k0, q (t / 2) :=
            Finset.sum_congr rfl (fun i _ => hX_prob_gt i (t / 2))
        _ = (k0 : ℝ) * q (t / 2) := by simp
    have hE2_le : P.real E2 ≤ (k0 : ℝ) ^ 2 * q (t / (2 * k0)) ^ 2 := by
      have hinner : ∀ i ∈ Finset.range k0, ∀ j ∈ (Finset.range k0).erase i,
          P.real ({ω | t / (2 * k0) < X i ω} ∩ {ω | t / (2 * k0) < X j ω}) =
            q (t / (2 * k0)) ^ 2 := by
        intro i _ j hj
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        have hind_ij : IndepFun (X i) (X j) P := hindep.indepFun hij
        have h1 : P ({ω | t / (2 * k0) < X i ω} ∩ {ω | t / (2 * k0) < X j ω}) =
            P {ω | t / (2 * k0) < X i ω} * P {ω | t / (2 * k0) < X j ω} := by
          have := hind_ij.measure_inter_preimage_eq_mul (Set.Ioi (t / (2 * k0)))
            (Set.Ioi (t / (2 * k0))) measurableSet_Ioi measurableSet_Ioi
          simpa [Set.preimage] using this
        rw [Measure.real, h1, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
          hX_prob_gt i _, hX_prob_gt j _, sq]
      calc P.real E2
          ≤ ∑ i ∈ Finset.range k0, P.real (⋃ j ∈ (Finset.range k0).erase i,
              ({ω | t / (2 * k0) < X i ω} ∩ {ω | t / (2 * k0) < X j ω})) :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ i ∈ Finset.range k0, ∑ j ∈ (Finset.range k0).erase i,
              P.real ({ω | t / (2 * k0) < X i ω} ∩ {ω | t / (2 * k0) < X j ω}) :=
            Finset.sum_le_sum (fun i _ => measureReal_biUnion_finset_le _ _)
        _ = ∑ i ∈ Finset.range k0, ∑ _j ∈ (Finset.range k0).erase i, q (t / (2 * k0)) ^ 2 :=
            Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => hinner i hi j hj))
        _ ≤ ∑ _i ∈ Finset.range k0, ((k0 : ℝ) * q (t / (2 * k0)) ^ 2) := by
            refine Finset.sum_le_sum (fun i hi => ?_)
            rw [Finset.sum_const, Finset.card_erase_of_mem hi, Finset.card_range, nsmul_eq_mul]
            have hle : ((k0 - 1 : ℕ) : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast Nat.sub_le k0 1
            gcongr
        _ = (k0 : ℝ) ^ 2 * q (t / (2 * k0)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
    linarith
  set ε0 : ℝ := min ((g k0)⁻¹) (g k0 / (4 * (k0 : ℝ) ^ 2 * (2 * (k0 : ℝ)) ^ 6))
  have hε0_pos : 0 < ε0 := by positivity
  rw [Metric.tendsto_atTop] at hq_tendsto
  obtain ⟨T0, hT0⟩ := hq_tendsto ε0 hε0_pos
  set T1 : ℝ := max 1 (2 * (k0 : ℝ) * max T0 1)
  have hT1_ge1 : 1 ≤ T1 := le_max_left 1 _
  have hT1_pos : 0 < T1 := by linarith
  have hq_base : q (T1 / (2 * k0)) ≤ ε0 := by
    have hge : T0 ≤ T1 / (2 * k0) := by
      have h1 : 2 * (k0 : ℝ) * max T0 1 ≤ T1 := le_max_right 1 _
      have h2 : max T0 1 ≤ T1 / (2 * k0) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      exact le_trans (le_max_left T0 1) h2
    have hdist := hT0 (T1 / (2 * k0)) hge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hq_nonneg _)] at hdist
    exact hdist.le
  set C0 : ℝ := ε0 * T1 ^ 3
  have hC0_pos : 0 < C0 := by positivity
  have hdyadic : ∀ n : ℕ, ∀ t : ℝ, T1 / (2 * k0) ≤ t → t ≤ (2 : ℝ) ^ n * T1 →
      q t ≤ C0 / t ^ 3 := by
    intro n
    induction n with
    | zero =>
      intro t ht1 ht2
      simp only [pow_zero, one_mul] at ht2
      have ht_pos : 0 < t := by
        have : 0 < T1 / (2 * k0) := by positivity
        linarith
      calc q t ≤ q (T1 / (2 * k0)) := hq_anti ht1
        _ ≤ ε0 := hq_base
        _ = C0 / T1 ^ 3 := by dsimp [C0]; field_simp
        _ ≤ C0 / t ^ 3 := by gcongr
    | succ n ih =>
      intro t ht1 ht2
      by_cases hle : t ≤ (2 : ℝ) ^ n * T1
      · exact ih t ht1 hle
      · push Not at hle
        have ht_ge_T1 : T1 ≤ t := by
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          nlinarith
        have ht_pos : 0 < t := by linarith
        have hqt_le_ε0 : q t ≤ ε0 := (hq_anti ht1).trans hq_base
        have hgkq_le1 : g k0 * q t ≤ 1 := by
          have h1 : q t ≤ (g k0)⁻¹ := hqt_le_ε0.trans (min_le_left _ _)
          have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g k0)
          rwa [mul_inv_cancel₀ (by linarith)] at h2
        have hlb : g k0 * q t / 2 ≤ 1 - F t ^ g k0 := by
          have hF_eq : F t = 1 - q t := by dsimp [q]; ring
          rw [hF_eq]
          exact one_sub_rpow_ge (hq_nonneg t) (hq_le_one t) hgk0_ge1 hgkq_le1
        have hub := htwo_case t ht_pos
        have ht2_in1 : T1 / (2 * k0) ≤ t / 2 := by
          have h1 : (1 : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast hk0_ge1
          have h2 : T1 / (2 * k0) ≤ T1 / 2 := by gcongr; linarith
          linarith
        have ht2_in2 : t / 2 ≤ (2 : ℝ) ^ n * T1 := by rw [pow_succ] at ht2; linarith
        have hq_half : q (t / 2) ≤ C0 / (t / 2) ^ 3 := ih (t / 2) ht2_in1 ht2_in2
        have ht2k_in1 : T1 / (2 * k0) ≤ t / (2 * k0) := by gcongr
        have ht2k_in2 : t / (2 * k0) ≤ (2 : ℝ) ^ n * T1 := by
          have h2k_ge2 : (2 : ℝ) ≤ 2 * (k0 : ℝ) := by
            have : (1 : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast hk0_ge1
            linarith
          have h1 : t / (2 * k0) ≤ t / 2 := by gcongr
          exact h1.trans ht2_in2
        have hq_2k : q (t / (2 * k0)) ≤ C0 / (t / (2 * k0)) ^ 3 :=
          ih (t / (2 * k0)) ht2k_in1 ht2k_in2
        have hterm1 : (k0 : ℝ) * q (t / 2) ≤ (g k0 / 4) * (C0 / t ^ 3) := by
          have h1 : C0 / (t / 2) ^ 3 = 8 * (C0 / t ^ 3) := by field_simp; ring
          have h2 : (k0 : ℝ) * q (t / 2) ≤ (k0 : ℝ) * (8 * (C0 / t ^ 3)) := by
            rw [← h1]; gcongr
          have h3 : (k0 : ℝ) * 8 ≤ g k0 / 4 := by linarith
          have hpos_C : 0 ≤ C0 / t ^ 3 := by positivity
          calc (k0 : ℝ) * q (t / 2) ≤ (k0 : ℝ) * (8 * (C0 / t ^ 3)) := h2
            _ = ((k0 : ℝ) * 8) * (C0 / t ^ 3) := by ring
            _ ≤ (g k0 / 4) * (C0 / t ^ 3) := by gcongr
        have hterm2 : (k0 : ℝ) ^ 2 * q (t / (2 * k0)) ^ 2 ≤ (g k0 / 4) * (C0 / t ^ 3) := by
          have h1 : C0 / (t / (2 * k0)) ^ 3 = (2 * (k0 : ℝ)) ^ 3 * (C0 / t ^ 3) := by
            field_simp
          have h2 : q (t / (2 * k0)) ^ 2 ≤ ((2 * (k0 : ℝ)) ^ 3 * (C0 / t ^ 3)) ^ 2 := by
            rw [← h1]
            exact pow_le_pow_left₀ (hq_nonneg _) hq_2k 2
          have hCt3 : C0 / t ^ 3 ≤ ε0 := by
            calc C0 / t ^ 3 ≤ C0 / T1 ^ 3 := by gcongr
              _ = ε0 := by dsimp [C0]; field_simp
          have hε0_le : ε0 ≤ g k0 / (4 * (k0 : ℝ) ^ 2 * (2 * (k0 : ℝ)) ^ 6) := min_le_right _ _
          have hcoeff : (k0 : ℝ) ^ 2 * (2 * (k0 : ℝ)) ^ 6 * (C0 / t ^ 3) ≤ g k0 / 4 := by
            have h3 : (k0 : ℝ) ^ 2 * (2 * (k0 : ℝ)) ^ 6 * ε0 ≤ g k0 / 4 := by
              have hpos_den : (0 : ℝ) < 4 * (k0 : ℝ) ^ 2 * (2 * (k0 : ℝ)) ^ 6 := by positivity
              have hmul := mul_le_mul_of_nonneg_left hε0_le hpos_den.le
              rw [mul_div_cancel₀ _ hpos_den.ne'] at hmul
              linarith
            have h4 : (k0 : ℝ) ^ 2 * (2 * (k0 : ℝ)) ^ 6 * (C0 / t ^ 3) ≤
                (k0 : ℝ) ^ 2 * (2 * (k0 : ℝ)) ^ 6 * ε0 := by gcongr
            exact h4.trans h3
          have hpos_C : 0 ≤ C0 / t ^ 3 := by positivity
          calc (k0 : ℝ) ^ 2 * q (t / (2 * k0)) ^ 2
              ≤ (k0 : ℝ) ^ 2 * ((2 * (k0 : ℝ)) ^ 3 * (C0 / t ^ 3)) ^ 2 := by gcongr
            _ = ((k0 : ℝ) ^ 2 * (2 * (k0 : ℝ)) ^ 6 * (C0 / t ^ 3)) * (C0 / t ^ 3) := by ring
            _ ≤ (g k0 / 4) * (C0 / t ^ 3) := by gcongr
        have hcomb : g k0 * q t / 2 ≤ (g k0 / 2) * (C0 / t ^ 3) := by linarith
        have hgk0_pos : 0 < g k0 := by linarith
        nlinarith
  have hq_cube : ∀ t : ℝ, T1 ≤ t → q t ≤ C0 / t ^ 3 := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (t / T1)
    have hpow_ge : (n : ℝ) ≤ (2 : ℝ) ^ n := nat_le_two_pow n
    have ht_le : t ≤ (2 : ℝ) ^ n * T1 := by
      have : t < (n : ℝ) * T1 := (div_lt_iff₀ hT1_pos).mp hn
      nlinarith
    have ht_ge : T1 / (2 * k0) ≤ t := by
      have h1 : (1 : ℝ) ≤ 2 * (k0 : ℝ) := by
        have : (1 : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast hk0_ge1
        linarith
      have h2 : T1 / (2 * k0) ≤ T1 := div_le_self hT1_pos.le h1
      linarith
    exact hdyadic n t ht_ge ht_le
  rw [memLp_two_iff_integrable_sq (hX_meas 0).aestronglyMeasurable]
  refine ⟨((hX_meas 0).pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  let A0 : Set (ℕ → ℝ) := {ω | X 0 ω ≤ T1}
  let An : ℕ → Set (ℕ → ℝ) := fun n =>
    {ω | (2 : ℝ) ^ n * T1 < X 0 ω ∧ X 0 ω ≤ (2 : ℝ) ^ (n + 1) * T1}
  have hcov_ae : ∀ᵐ ω ∂P, ω ∈ A0 ∪ ⋃ n : ℕ, An n := by
    filter_upwards [hX_nonneg_ae] with ω hω
    by_cases hle : X 0 ω ≤ T1
    · exact Or.inl hle
    · right
      push Not at hle
      have hex : ∃ n : ℕ, X 0 ω ≤ (2 : ℝ) ^ (n + 1) * T1 := by
        obtain ⟨n, hn⟩ := exists_nat_gt (X 0 ω / T1)
        refine ⟨n, ?_⟩
        have hpow_ge : (n : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
          have h1 := nat_le_two_pow n
          rw [pow_succ]; linarith
        have : X 0 ω < (n : ℝ) * T1 := (div_lt_iff₀ hT1_pos).mp hn
        nlinarith
      classical
      have hm : X 0 ω ≤ (2 : ℝ) ^ (Nat.find hex + 1) * T1 := Nat.find_spec hex
      have hm_gt : (2 : ℝ) ^ (Nat.find hex) * T1 < X 0 ω := by
        cases hfind : Nat.find hex with
        | zero => simpa using hle
        | succ m' =>
          have hlt : m' < Nat.find hex := by omega
          exact lt_of_not_ge (Nat.find_min hex hlt)
      exact Set.mem_iUnion.mpr ⟨Nat.find hex, hm_gt, hm⟩
  have hpt : ∀ᵐ ω ∂P, ENNReal.ofReal ‖X 0 ω ^ 2‖ ≤
      A0.indicator (fun _ => ENNReal.ofReal (T1 ^ 2)) ω +
      ∑' n : ℕ, (An n).indicator (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * T1) ^ 2)) ω := by
    filter_upwards [hX_nonneg_ae, hcov_ae] with ω hω hmem
    rcases hmem with h0 | hU
    · refine le_trans ?_ le_self_add
      rw [Set.indicator_of_mem h0]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ hω h0 2
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hU
      refine le_trans ?_ le_add_self
      refine le_trans ?_ (ENNReal.le_tsum n)
      rw [Set.indicator_of_mem hn]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ hω hn.2 2
  have hsplit : (∫⁻ ω, ENNReal.ofReal ‖X 0 ω ^ 2‖ ∂P) ≤
      (∫⁻ _ω in A0, ENNReal.ofReal (T1 ^ 2) ∂P) +
      ∑' n : ℕ, ∫⁻ _ω in An n, ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * T1) ^ 2) ∂P := by
    calc ∫⁻ ω, ENNReal.ofReal ‖X 0 ω ^ 2‖ ∂P
        ≤ ∫⁻ ω, (A0.indicator (fun _ => ENNReal.ofReal (T1 ^ 2)) ω +
            ∑' n : ℕ, (An n).indicator
              (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * T1) ^ 2)) ω) ∂P :=
          lintegral_mono_ae hpt
      _ = (∫⁻ ω, A0.indicator (fun _ => ENNReal.ofReal (T1 ^ 2)) ω ∂P) +
          ∫⁻ ω, (∑' n : ℕ, (An n).indicator
            (fun _ => ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * T1) ^ 2)) ω) ∂P :=
          lintegral_add_left
            (measurable_const.indicator (measurableSet_le (hX_meas 0) measurable_const)) _
      _ = (∫⁻ _ω in A0, ENNReal.ofReal (T1 ^ 2) ∂P) +
          ∑' n : ℕ, ∫⁻ _ω in An n, ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * T1) ^ 2) ∂P := by
          congr 1
          · exact lintegral_indicator (measurableSet_le (hX_meas 0) measurable_const) _
          · rw [lintegral_tsum]
            · refine tsum_congr (fun n => ?_)
              exact lintegral_indicator
                ((measurableSet_lt measurable_const (hX_meas 0)).inter
                  (measurableSet_le (hX_meas 0) measurable_const)) _
            · intro n
              exact (measurable_const.indicator
                ((measurableSet_lt measurable_const (hX_meas 0)).inter
                  (measurableSet_le (hX_meas 0) measurable_const))).aemeasurable
  have hterm0_lt : (∫⁻ _ω in A0, ENNReal.ofReal (T1 ^ 2) ∂P) < ⊤ := by
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P _)
  have hseries_lt : (∑' n : ℕ,
      ∫⁻ _ω in An n, ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * T1) ^ 2) ∂P) < ⊤ := by
    have hterm_le : ∀ n : ℕ,
        (∫⁻ _ω in An n, ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * T1) ^ 2) ∂P) ≤
        ENNReal.ofReal ((4 * C0 / T1) * (1 / 2 : ℝ) ^ n) := by
      intro n
      rw [setLIntegral_const]
      have hsub : An n ⊆ {ω | (2 : ℝ) ^ n * T1 < X 0 ω} := fun _ h => h.1
      have hmeas_eq : P {ω | (2 : ℝ) ^ n * T1 < X 0 ω} =
          ENNReal.ofReal (q ((2 : ℝ) ^ n * T1)) := by
        rw [← hX_prob_gt 0 ((2 : ℝ) ^ n * T1), Measure.real,
          ENNReal.ofReal_toReal (measure_ne_top P _)]
      have hge : T1 ≤ (2 : ℝ) ^ n * T1 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        nlinarith
      have hq_le := hq_cube ((2 : ℝ) ^ n * T1) hge
      calc ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * T1) ^ 2) * P (An n)
          ≤ ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * T1) ^ 2) *
            P {ω | (2 : ℝ) ^ n * T1 < X 0 ω} := by gcongr
        _ = ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * T1) ^ 2) *
            ENNReal.ofReal (q ((2 : ℝ) ^ n * T1)) := by rw [hmeas_eq]
        _ = ENNReal.ofReal ((((2 : ℝ) ^ (n + 1) * T1) ^ 2) * q ((2 : ℝ) ^ n * T1)) :=
            (ENNReal.ofReal_mul (sq_nonneg _)).symm
        _ ≤ ENNReal.ofReal ((((2 : ℝ) ^ (n + 1) * T1) ^ 2) *
            (C0 / ((2 : ℝ) ^ n * T1) ^ 3)) := by
            apply ENNReal.ofReal_le_ofReal
            gcongr
        _ = ENNReal.ofReal ((4 * C0 / T1) * (1 / 2 : ℝ) ^ n) := by
            congr 1
            rw [pow_succ, one_div, inv_pow]
            field_simp
            ring
    have hgeom : (∑' n : ℕ, ENNReal.ofReal ((4 * C0 / T1) * (1 / 2 : ℝ) ^ n)) < ⊤ := by
      have hsum : Summable (fun n : ℕ => (4 * C0 / T1) * (1 / 2 : ℝ) ^ n) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm_le) hgeom
  exact lt_of_le_of_lt hsplit (ENNReal.add_lt_top.mpr ⟨hterm0_lt, hseries_lt⟩)

private lemma step3_clt_contradiction
    (μ1 : Measure ℝ) [IsProbabilityMeasure μ1]
    (g : ℕ → ℝ) (hg_pos : ∀ k, 1 ≤ k → 0 < g k)
    (hF_lt_one : ∀ t, cdf μ1 t < 1)
    (hS_prob_le : ∀ k, 1 ≤ k → ∀ t : ℝ,
      (Measure.infinitePi (fun _ : ℕ => μ1)).real
        {ω : ℕ → ℝ | (∑ i ∈ Finset.range k, ω i) ≤ t} = (cdf μ1 t) ^ g k)
    (hX0_memLp : MemLp (fun ω : ℕ → ℝ => ω 0) 2 (Measure.infinitePi (fun _ : ℕ => μ1)))
    (hm_pos : 0 < (Measure.infinitePi (fun _ : ℕ => μ1))[fun ω : ℕ → ℝ => ω 0])
    (hvar_ne : Var[fun ω : ℕ → ℝ => ω 0; Measure.infinitePi (fun _ : ℕ => μ1)] ≠ 0) :
    False := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => μ1)
  let F : ℝ → ℝ := fun t => cdf μ1 t
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  let S : ℕ → (ℕ → ℝ) → ℝ := fun k ω => ∑ i ∈ Finset.range k, ω i
  have hX_meas : ∀ i, Measurable (X i) := fun i => measurable_pi_apply i
  have hS_meas : ∀ k, Measurable (S k) := fun k =>
    Finset.measurable_sum (Finset.range k) (fun i _ => hX_meas i)
  have hX_map : ∀ i, P.map (X i) = μ1 := fun i => Measure.infinitePi_map_eval (fun _ : ℕ => μ1) i
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ1) (X := fun _ x => x) (fun _ => measurable_id)
  have hident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i =>
    ⟨(hX_meas i).aemeasurable, (hX_meas 0).aemeasurable, by rw [hX_map i, hX_map 0]⟩
  set m : ℝ := P[X 0]
  have hvar_pos : 0 < Var[X 0; P] := lt_of_le_of_ne (variance_nonneg _ _) hvar_ne.symm
  set v : ℝ≥0 := Var[X 0; P].toNNReal
  have hv_ne : v ≠ 0 := by
    intro hv0
    have : Var[X 0; P] ≤ 0 := Real.toNNReal_eq_zero.mp hv0
    linarith
  have hY_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  have hclt : TendstoInDistribution
      (fun (n : ℕ) ω => (√(n : ℝ))⁻¹ * (S n ω - (n : ℝ) * m)) atTop (id : ℝ → ℝ)
      (fun _ => P) (gaussianReal 0 v) :=
    tendstoInDistribution_inv_sqrt_mul_sum_sub hY_law hX0_memLp hindep hident
  have hclt_cdf : ∀ z : ℝ,
      Tendsto (fun n : ℕ => F ((n : ℝ) * m + z * √(n : ℝ)) ^ g n) atTop (𝓝 (gaussCDF v z)) := by
    intro z
    have hfront : (gaussianReal 0 v) (frontier (Set.Iic z)) = 0 := by
      rw [frontier_Iic]
      have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv_ne
      exact measure_singleton z
    have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
      hclt.tendsto (E := Set.Iic z) (by simpa [Measure.map_id] using hfront)
    have hne_top : (gaussianReal 0 v).map id (Set.Iic z) ≠ ⊤ := by
      rw [Measure.map_id]
      exact measure_ne_top (gaussianReal 0 v) (Set.Iic z)
    have hlim_real : Tendsto (fun n : ℕ =>
        (P.map (fun ω => (√(n : ℝ))⁻¹ * (S n ω - (n : ℝ) * m))).real (Set.Iic z))
        atTop (𝓝 (gaussCDF v z)) := by
      have hcomp := (ENNReal.continuousAt_toReal hne_top).tendsto.comp hlim
      simpa [Measure.real, gaussCDF, Measure.map_id, Function.comp_def] using hcomp
    refine hlim_real.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hmeas_Z : Measurable (fun ω => (√(n : ℝ))⁻¹ * (S n ω - (n : ℝ) * m)) := by
      have := hS_meas n; fun_prop
    rw [Measure.real, Measure.map_apply hmeas_Z measurableSet_Iic, ← Measure.real, ← hS_prob_le n hn]
    congr 1
    ext ω
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
    rw [inv_mul_le_iff₀ hsq_pos, sub_le_iff_le_add']
    constructor <;> intro h <;> linarith
  let r : ℕ → ℕ := fun n => Nat.floor (√(n : ℝ) / m)
  have hr_tendsto : Tendsto (fun n : ℕ => ((r n : ℝ) * m) / √(n : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 - m / √(n : ℝ)) atTop (𝓝 1) := by
      have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have hdiv : Tendsto (fun n : ℕ => m / √(n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsq
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      have hfl : √(n : ℝ) / m - 1 < (r n : ℝ) := Nat.sub_one_lt_floor (√(n : ℝ) / m)
      have hmul : √(n : ℝ) - m < (r n : ℝ) * m := by
        have := mul_lt_mul_of_pos_right hfl hm_pos
        rw [sub_mul, div_mul_cancel₀ _ hm_pos.ne', one_mul] at this
        exact this
      rw [le_div_iff₀ hsq_pos, sub_mul, one_mul, div_mul_cancel₀ _ hsq_pos.ne']
      exact hmul.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      have hfl : (r n : ℝ) ≤ √(n : ℝ) / m := Nat.floor_le (by positivity)
      rw [div_le_one hsq_pos]
      have := mul_le_mul_of_nonneg_right hfl hm_pos.le
      rwa [div_mul_cancel₀ _ hm_pos.ne'] at this
  have hratio_sqrt : Tendsto (fun n : ℕ => √(n : ℝ) / √((n + r n : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hr_over_n : Tendsto (fun n : ℕ => (r n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (1 / m) / √(n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      refine squeeze_zero' ?_ ?_ h0
      · exact Eventually.of_forall (fun n => by positivity)
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
        have hfl : (r n : ℝ) ≤ √(n : ℝ) / m := Nat.floor_le (by positivity)
        have h1 : (r n : ℝ) / (n : ℝ) ≤ (√(n : ℝ) / m) / (n : ℝ) := by gcongr
        have h2 : (√(n : ℝ) / m) / (n : ℝ) = (1 / m) / √(n : ℝ) := by
          have hsq2 : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          rw [div_div, div_div, div_eq_div_iff (by positivity) (by positivity)]
          calc √(n : ℝ) * (m * √(n : ℝ)) = m * (√(n : ℝ) * √(n : ℝ)) := by ring
            _ = m * (n : ℝ) := by rw [hsq2]
            _ = 1 * (m * (n : ℝ)) := by ring
        linarith
    have hdenom : Tendsto (fun n : ℕ => √(1 + (r n : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => 1 + (r n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hr_over_n
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp h1
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / √(1 + (r n : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun n : ℕ => (√(1 + (r n : ℝ) / (n : ℝ)))⁻¹) atTop (𝓝 1) := by
        simpa using hdenom.inv₀ one_ne_zero
      simpa [one_div] using h0
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hcast : ((n + r n : ℕ) : ℝ) = (n : ℝ) * (1 + (r n : ℝ) / (n : ℝ)) := by
      push_cast
      rw [mul_add, mul_one, mul_div_cancel₀ _ hn_pos.ne']
    have hpos_d : 0 < √(1 + (r n : ℝ) / (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    rw [hcast, Real.sqrt_mul hn_pos.le, div_mul_eq_div_div, div_self hsq_pos.ne']
  have hshift_cdf : ∀ z : ℝ,
      Tendsto (fun n : ℕ => F ((n : ℝ) * m + z * √(n : ℝ)) ^ g (n + r n))
        atTop (𝓝 (gaussCDF v (z - 1))) := by
    intro z
    let z' : ℕ → ℝ := fun n =>
      (z * √(n : ℝ) - (r n : ℝ) * m) / √((n + r n : ℕ) : ℝ)
    have hz'_lim : Tendsto z' atTop (𝓝 (z - 1)) := by
      have hlim : Tendsto (fun n : ℕ =>
          (z - ((r n : ℝ) * m) / √(n : ℝ)) * (√(n : ℝ) / √((n + r n : ℕ) : ℝ)))
          atTop (𝓝 ((z - 1) * 1)) :=
        ((tendsto_const_nhds (x := z)).sub hr_tendsto).mul hratio_sqrt
      rw [mul_one] at hlim
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      dsimp [z']
      rw [sub_mul, mul_div_assoc', mul_div_assoc', div_mul_cancel₀ _ hsq_pos.ne', sub_div]
    have hsubseq : Tendsto (fun n : ℕ => n + r n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_right n (r n)) tendsto_id
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont := Metric.continuousAt_iff.mp
      ((gaussCDF_continuous v hv_ne).continuousAt (x := z - 1)) ε hε
    obtain ⟨δ, hδ, hδ_spec⟩ := hcont
    have hlim_lo : Tendsto (fun n : ℕ =>
        F (((n + r n : ℕ) : ℝ) * m + (z - 1 - δ / 2) * √((n + r n : ℕ) : ℝ)) ^ g (n + r n))
        atTop (𝓝 (gaussCDF v (z - 1 - δ / 2))) :=
      (hclt_cdf (z - 1 - δ / 2)).comp hsubseq
    have hlim_hi : Tendsto (fun n : ℕ =>
        F (((n + r n : ℕ) : ℝ) * m + (z - 1 + δ / 2) * √((n + r n : ℕ) : ℝ)) ^ g (n + r n))
        atTop (𝓝 (gaussCDF v (z - 1 + δ / 2))) :=
      (hclt_cdf (z - 1 + δ / 2)).comp hsubseq
    have hlo_close : gaussCDF v (z - 1) - gaussCDF v (z - 1 - δ / 2) < ε := by
      have h1 := hδ_spec (show dist (z - 1 - δ / 2) (z - 1) < δ by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq, abs_sub_comm] at h1
      exact lt_of_le_of_lt (le_abs_self _) h1
    have hhi_close : gaussCDF v (z - 1 + δ / 2) - gaussCDF v (z - 1) < ε := by
      have h1 := hδ_spec (show dist (z - 1 + δ / 2) (z - 1) < δ by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq] at h1
      exact lt_of_le_of_lt (le_abs_self _) h1
    have hev_z' : ∀ᶠ n in atTop, z - 1 - δ / 2 ≤ z' n ∧ z' n ≤ z - 1 + δ / 2 := by
      obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp hz'_lim (δ / 2) (by positivity)
      filter_upwards [Filter.eventually_ge_atTop N0] with n hn
      have hd := hN0 n hn
      rw [Real.dist_eq, abs_lt] at hd
      constructor <;> linarith
    have hev_lo : ∀ᶠ n in atTop,
        gaussCDF v (z - 1) - ε <
        F (((n + r n : ℕ) : ℝ) * m + (z - 1 - δ / 2) * √((n + r n : ℕ) : ℝ)) ^ g (n + r n) := by
      have hgap : 0 < ε - (gaussCDF v (z - 1) - gaussCDF v (z - 1 - δ / 2)) := by linarith
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hlim_lo _ hgap
      filter_upwards [Filter.eventually_ge_atTop N1] with n hn
      have hd := hN1 n hn
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    have hev_hi : ∀ᶠ n in atTop,
        F (((n + r n : ℕ) : ℝ) * m + (z - 1 + δ / 2) * √((n + r n : ℕ) : ℝ)) ^ g (n + r n) <
        gaussCDF v (z - 1) + ε := by
      have hgap : 0 < ε - (gaussCDF v (z - 1 + δ / 2) - gaussCDF v (z - 1)) := by linarith
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hlim_hi _ hgap
      filter_upwards [Filter.eventually_ge_atTop N2] with n hn
      have hd := hN2 n hn
      rw [Real.dist_eq, abs_lt] at hd
      linarith
    have hev_all := hev_z'.and (hev_lo.and (hev_hi.and (Filter.eventually_ge_atTop 1)))
    obtain ⟨Nfin, hNfin⟩ := Filter.eventually_atTop.mp hev_all
    refine ⟨Nfin, fun n hn => ?_⟩
    obtain ⟨⟨hzlo, hzhi⟩, hlo, hhi, hn1⟩ := hNfin n hn
    have hgn_pos : 0 < g (n + r n) := hg_pos (n + r n) (by omega)
    have hsq_pos : 0 < √((n + r n : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n + r n))
    have ht_eq : (n : ℝ) * m + z * √(n : ℝ) =
        ((n + r n : ℕ) : ℝ) * m + z' n * √((n + r n : ℕ) : ℝ) := by
      dsimp [z']
      rw [div_mul_cancel₀ _ hsq_pos.ne']
      push_cast
      ring
    have hmono_lo : F (((n + r n : ℕ) : ℝ) * m + (z - 1 - δ / 2) * √((n + r n : ℕ) : ℝ)) ^ g (n + r n) ≤
        F ((n : ℝ) * m + z * √(n : ℝ)) ^ g (n + r n) := by
      rw [ht_eq]
      exact Real.rpow_le_rpow (cdf_nonneg μ1 _)
        (monotone_cdf μ1 (by nlinarith)) hgn_pos.le
    have hmono_hi : F ((n : ℝ) * m + z * √(n : ℝ)) ^ g (n + r n) ≤
        F (((n + r n : ℕ) : ℝ) * m + (z - 1 + δ / 2) * √((n + r n : ℕ) : ℝ)) ^ g (n + r n) := by
      rw [ht_eq]
      exact Real.rpow_le_rpow (cdf_nonneg μ1 _)
        (monotone_cdf μ1 (by nlinarith)) hgn_pos.le
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hratio_g : ∀ z : ℝ,
      Tendsto (fun n : ℕ => g (n + r n) / g n) atTop
        (𝓝 (Real.log (gaussCDF v (z - 1)) / Real.log (gaussCDF v z))) := by
    intro z
    have hpos1 : 0 < gaussCDF v z := gaussCDF_pos v hv_ne z
    have hlt1 : gaussCDF v z < 1 := gaussCDF_lt_one v hv_ne z
    have hpos2 : 0 < gaussCDF v (z - 1) := gaussCDF_pos v hv_ne (z - 1)
    have hlog1_ne : Real.log (gaussCDF v z) ≠ 0 := (Real.log_neg hpos1 hlt1).ne
    have hlim1 : Tendsto (fun n : ℕ => Real.log (F ((n : ℝ) * m + z * √(n : ℝ)) ^ g n))
        atTop (𝓝 (Real.log (gaussCDF v z))) :=
      (Real.continuousAt_log hpos1.ne').tendsto.comp (hclt_cdf z)
    have hlim2 : Tendsto (fun n : ℕ => Real.log (F ((n : ℝ) * m + z * √(n : ℝ)) ^ g (n + r n)))
        atTop (𝓝 (Real.log (gaussCDF v (z - 1)))) :=
      (Real.continuousAt_log hpos2.ne').tendsto.comp (hshift_cdf z)
    have hdiv := hlim2.div hlim1 hlog1_ne
    refine hdiv.congr' ?_
    have hev_pos : ∀ᶠ (n : ℕ) in atTop, 0 < F ((n : ℝ) * m + z * √(n : ℝ)) ^ g n :=
      (hclt_cdf z).eventually (Ioi_mem_nhds hpos1)
    filter_upwards [hev_pos, Filter.eventually_ge_atTop 1] with n hpn hn1
    have hFpos : 0 < F ((n : ℝ) * m + z * √(n : ℝ)) := by
      by_contra hle
      push Not at hle
      have h0 : F ((n : ℝ) * m + z * √(n : ℝ)) = 0 := le_antisymm hle (cdf_nonneg μ1 _)
      rw [h0, Real.zero_rpow (hg_pos n hn1).ne'] at hpn
      exact lt_irrefl 0 hpn
    have hlogF_ne : Real.log (F ((n : ℝ) * m + z * √(n : ℝ))) ≠ 0 :=
      (Real.log_neg hFpos (hF_lt_one _)).ne
    rw [Pi.div_apply, Real.log_rpow hFpos, Real.log_rpow hFpos, mul_div_mul_right _ _ hlogF_ne]
  set L : ℝ := Real.log (gaussCDF v (-1)) / Real.log (gaussCDF v 0)
  have hL : ∀ z : ℝ, gaussCDF v z ^ L = gaussCDF v (z - 1) := by
    intro z
    have heq : Real.log (gaussCDF v (z - 1)) / Real.log (gaussCDF v z) = L := by
      have h0 := hratio_g 0
      rw [zero_sub] at h0
      exact tendsto_nhds_unique (hratio_g z) h0
    have hpos1 : 0 < gaussCDF v z := gaussCDF_pos v hv_ne z
    have hlt1 : gaussCDF v z < 1 := gaussCDF_lt_one v hv_ne z
    have hpos2 : 0 < gaussCDF v (z - 1) := gaussCDF_pos v hv_ne (z - 1)
    have hlog1_ne : Real.log (gaussCDF v z) ≠ 0 := (Real.log_neg hpos1 hlt1).ne
    have hlog_eq : Real.log (gaussCDF v z) * L = Real.log (gaussCDF v (z - 1)) := by
      rw [← heq, mul_div_cancel₀ _ hlog1_ne]
    rw [Real.rpow_def_of_pos hpos1, hlog_eq, Real.exp_log hpos2]
  exact no_power_shift_gaussian v hv_ne L hL

private lemma disproof_core
    (μ : ℝ → Measure ℝ)
    (hprob : ∀ lam : ℝ, 0 < lam → IsProbabilityMeasure (μ lam))
    (hzero : ∀ t : ℝ, t ≤ 0 → cdf (μ 1) t = 0)
    (hsurj : cdf (μ 1) '' Set.Ici 0 = Set.Ico 0 1)
    (hpow : ∀ lam : ℝ, 0 < lam → ∀ t : ℝ, cdf (μ lam) t = (cdf (μ 1) t) ^ lam)
    (hconv : ∀ lam nu : ℝ, 0 < lam → 0 < nu →
      ∃ gam : ℝ, 0 < gam ∧ Measure.conv (μ lam) (μ nu) = μ gam) : False := by
  have : IsProbabilityMeasure (μ 1) := hprob 1 zero_lt_one
  have hF_lt_one : ∀ t, cdf (μ 1) t < 1 := by
    intro t
    by_cases ht : 0 ≤ t
    · have hmem : cdf (μ 1) t ∈ Set.Ico 0 1 := by
        rw [← hsurj]
        exact ⟨t, ht, rfl⟩
      exact hmem.2
    · have : cdf (μ 1) t = 0 := hzero t (le_of_not_ge ht)
      linarith
  obtain ⟨t₀, ht₀_nonneg, ht₀_eq⟩ : ∃ t₀ ∈ Set.Ici (0 : ℝ), cdf (μ 1) t₀ = 1 / 2 := by
    have hmem : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by norm_num
    rw [← hsurj] at hmem
    exact hmem
  have ht₀_pos : 0 < t₀ := by
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ t₀ from ht₀_nonneg) with rfl | h
    · have := hzero 0 le_rfl
      linarith
    · exact h
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => μ 1)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω => ω i
  let S : ℕ → (ℕ → ℝ) → ℝ := fun k ω => ∑ i ∈ Finset.range k, ω i
  have hX_meas : ∀ i, Measurable (X i) := fun i => measurable_pi_apply i
  have hS_meas : ∀ k, Measurable (S k) := fun k =>
    Finset.measurable_sum (Finset.range k) (fun i _ => hX_meas i)
  have hX_map : ∀ i, P.map (X i) = μ 1 := fun i => Measure.infinitePi_map_eval (fun _ : ℕ => μ 1) i
  have hindep : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => μ 1) (X := fun _ x => x) (fun _ => measurable_id)
  have hS_indep_X : ∀ k, IndepFun (S k) (X k) P := fun k => by
    have hSeq : S k = ∑ j ∈ Finset.range k, X j := by ext ω; simp [S, X]
    rw [hSeq]
    exact hindep.indepFun_finsetSum_of_notMem hX_meas (by simp : k ∉ Finset.range k)
  have hg_exists : ∀ k : ℕ, 1 ≤ k → ∃ gam : ℝ, 0 < gam ∧ P.map (S k) = μ gam := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
      · refine ⟨1, zero_lt_one, ?_⟩
        have hS1 : S 1 = X 0 := by ext ω; simp [S, X]
        rw [hS1, hX_map 0]
      · obtain ⟨gam, hgam_pos, hgam_map⟩ := ih hkpos
        obtain ⟨gam', hgam'_pos, hgam'_conv⟩ := hconv gam 1 hgam_pos zero_lt_one
        refine ⟨gam', hgam'_pos, ?_⟩
        have hSsucc : S (k + 1) = fun ω => S k ω + X k ω := by
          ext ω; simp [S, X, Finset.sum_range_succ]
        rw [hSsucc, map_add_eq_conv (hS_meas k) (hX_meas k) (hS_indep_X k),
          hgam_map, hX_map k, hgam'_conv]
  choose g_fn hg_spec using hg_exists
  let g : ℕ → ℝ := fun k => if hk : 1 ≤ k then g_fn k hk else 1
  have hg_pos : ∀ k, 1 ≤ k → 0 < g k := fun k hk => by
    simp only [g, dif_pos hk]
    exact (hg_spec k hk).1
  have hg_map : ∀ k, 1 ≤ k → P.map (S k) = μ (g k) := fun k hk => by
    simp only [g, dif_pos hk]
    exact (hg_spec k hk).2
  have hS_prob_le : ∀ k, 1 ≤ k → ∀ t : ℝ, P.real {ω | S k ω ≤ t} = (cdf (μ 1) t) ^ g k := by
    intro k hk t
    have : IsProbabilityMeasure (μ (g k)) := hprob (g k) (hg_pos k hk)
    have hset : {ω | S k ω ≤ t} = S k ⁻¹' Set.Iic t := rfl
    rw [hset, Measure.real, ← Measure.map_apply (hS_meas k) measurableSet_Iic,
      hg_map k hk, ← Measure.real, ← cdf_eq_real, hpow (g k) (hg_pos k hk) t]
  have hg_super : ∀ M : ℝ, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → M * (k : ℝ) ≤ g k :=
    step1_superlinear (μ 1) g hzero t₀ ht₀_eq hS_prob_le
  have hX0_memLp : MemLp (X 0) 2 P :=
    step2_memLp (μ 1) g hzero hS_prob_le hg_super
  have hX0_int : Integrable (X 0) P :=
    memLp_one_iff_integrable.mp (hX0_memLp.mono_exponent (by norm_num))
  have hX_prob_le : ∀ t, P.real {ω | X 0 ω ≤ t} = cdf (μ 1) t := by
    intro t
    have hset : {ω | X 0 ω ≤ t} = X 0 ⁻¹' Set.Iic t := rfl
    rw [hset, Measure.real, ← Measure.map_apply (hX_meas 0) measurableSet_Iic,
      hX_map 0, ← Measure.real, ← cdf_eq_real]
  have hX_nonneg_ae : ∀ᵐ ω ∂P, 0 ≤ X 0 ω := by
    have hpos : ∀ᵐ ω ∂P, 0 < X 0 ω := by
      rw [ae_iff]
      have hset : {ω | ¬ (0 < X 0 ω)} = X 0 ⁻¹' Set.Iic 0 := by ext ω; simp
      rw [hset, ← Measure.map_apply (hX_meas 0) measurableSet_Iic, hX_map 0,
        ← ofReal_cdf (μ 1) 0, hzero 0 le_rfl, ENNReal.ofReal_zero]
    exact hpos.mono (fun _ h => h.le)
  have hm_pos : 0 < P[X 0] := by
    have hle1 : ∫ _ω in {ω | t₀ < X 0 ω}, t₀ ∂P ≤ ∫ ω in {ω | t₀ < X 0 ω}, X 0 ω ∂P := by
      refine setIntegral_mono_on (integrableOn_const (by simp)) hX0_int.integrableOn
        (measurableSet_lt measurable_const (hX_meas 0)) (fun ω hω => le_of_lt hω)
    have hle2 : ∫ ω in {ω | t₀ < X 0 ω}, X 0 ω ∂P ≤ ∫ ω, X 0 ω ∂P :=
      setIntegral_le_integral hX0_int hX_nonneg_ae
    have hcompl : {ω | t₀ < X 0 ω} = {ω | X 0 ω ≤ t₀}ᶜ := by ext ω; simp
    have hgt : P.real {ω | t₀ < X 0 ω} = 1 / 2 := by
      rw [hcompl, probReal_compl_eq_one_sub (measurableSet_le (hX_meas 0) measurable_const),
        hX_prob_le t₀, ht₀_eq]
      norm_num
    rw [setIntegral_const, smul_eq_mul, hgt] at hle1
    have hpos : 0 < (1 / 2 : ℝ) * t₀ := by positivity
    exact lt_of_lt_of_le hpos (hle1.trans hle2)
  have hvar_ne : Var[X 0; P] ≠ 0 := by
    intro hvar0
    have hae : X 0 =ᵐ[P] fun _ => P[X 0] := ae_eq_integral_of_variance_eq_zero hX0_memLp hvar0
    have hprob1 : P {ω | X 0 ω ≤ P[X 0]} = 1 := by
      rw [← measure_univ (μ := P)]
      exact measure_congr (by
        filter_upwards [hae] with ω hω
        change (X 0 ω ≤ P[X 0]) = True
        simp [hω])
    have hFm : cdf (μ 1) P[X 0] = 1 := by
      rw [← hX_prob_le P[X 0], Measure.real, hprob1, ENNReal.toReal_one]
    exact (hF_lt_one P[X 0]).ne hFm
  exact step3_clt_contradiction (μ 1) g hg_pos hF_lt_one hS_prob_le hX0_memLp hm_pos hvar_ne

end MainDisproof

end MO157791Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157791.main) := by
  rintro ⟨μ, hprob, hzero, hsurj, hpow, hconv⟩
  exact MO157791Proof.disproof_core μ hprob hzero hsurj hpow hconv
