import OMAStatements.S_mo_156860
import Mathlib

/-!
Disproof. Credit: the asker's own answer on MathOverflow 156860 (empirical measures of the
uniform law lie in the convex set of discrete measures, on which `I = +∞`); here the same idea
is carried out in a cleaner dyadic model.

`E = (ℕ × ℕ → ℝ)` with the product topology (Polish). `μ` is the law of
`X(u)_{(m,k)} = 1[u ∈ [k/2^m, (k+1)/2^m)]` for `u` uniform on `[0,1)`.
`Γ = {x ≥ 0 | ∃ N, ∀ m, ∃ k, 1 ≤ N x_{(m,k)}}` is convex and Borel, and contains `X(u)` for
every `u ≥ 0`, so for `n = 1` the probability is `1`. For `x ∈ Γ` and `ℓ = M · proj_{(m,k)}`,
`E exp(ℓ X) ≤ 1 + e^M 2^{-m} ≤ 2` once `2^m ≥ e^M`, so `I x ≥ M/N - 1` for all `M`: `I = +∞`
on `Γ` and the right-hand side is `exp(-∞) = 0 < 1`.
-/

open MeasureTheory OMA.S_mo_156860

namespace OMA.P_mo_156860

/-- The space `ℕ × ℕ → ℝ`, coordinates `(m, k)`. -/
abbrev Sp : Type := ℕ × ℕ → ℝ

/-- Dyadic indicators: `X u (m, k) = 1` iff `u ∈ [k/2^m, (k+1)/2^m)`. -/
noncomputable def X (u : ℝ) : Sp := fun p =>
  Set.indicator (Set.Ico ((p.2 : ℝ) / 2 ^ p.1) (((p.2 : ℝ) + 1) / 2 ^ p.1)) (fun _ => (1 : ℝ)) u

/-- The uniform law on `[0, 1)`. -/
noncomputable def ν : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)

/-- The convex set. -/
def Γ : Set Sp := {x | (∀ p, 0 ≤ x p) ∧ ∃ N : ℕ, ∀ m : ℕ, ∃ k : ℕ, 1 ≤ (N : ℝ) * x (m, k)}

lemma X_measurable : Measurable X :=
  measurable_pi_lambda _ fun _ => measurable_const.indicator measurableSet_Ico

lemma X_of_mem {u : ℝ} {m k : ℕ} (h : u ∈ Set.Ico ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m)) :
    X u (m, k) = 1 :=
  Set.indicator_of_mem h _

lemma X_of_notMem {u : ℝ} {m k : ℕ}
    (h : u ∉ Set.Ico ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m)) : X u (m, k) = 0 :=
  Set.indicator_of_notMem h _

lemma X_nonneg (u : ℝ) (p : ℕ × ℕ) : 0 ≤ X u p :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma ν_univ : ν Set.univ = 1 := by
  rw [ν, Measure.restrict_apply_univ, Real.volume_Ico]
  simp

lemma ν_prob : IsProbabilityMeasure ν := ⟨ν_univ⟩

lemma X_mem (u : ℝ) (hu : 0 ≤ u) : X u ∈ Γ := by
  show (∀ p, 0 ≤ X u p) ∧ ∃ N : ℕ, ∀ m : ℕ, ∃ k : ℕ, 1 ≤ (N : ℝ) * X u (m, k)
  refine ⟨fun p => X_nonneg u p, 1, fun m => ⟨⌊u * 2 ^ m⌋₊, ?_⟩⟩
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  have hk1 : (⌊u * 2 ^ m⌋₊ : ℝ) ≤ u * 2 ^ m := Nat.floor_le (by positivity)
  have hk2 : u * 2 ^ m < (⌊u * 2 ^ m⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmem : u ∈ Set.Ico ((⌊u * 2 ^ m⌋₊ : ℝ) / 2 ^ m) (((⌊u * 2 ^ m⌋₊ : ℝ) + 1) / 2 ^ m) := by
    constructor
    · rw [div_le_iff₀ h2]; exact hk1
    · rw [lt_div_iff₀ h2]; exact hk2
  rw [X_of_mem hmem]
  norm_num

lemma Γ_convex : Convex ℝ Γ := by
  intro x hx y hy a b ha hb hab
  simp only [Γ, Set.mem_setOf_eq] at hx hy ⊢
  obtain ⟨hx0, N, hN⟩ := hx
  obtain ⟨hy0, N', hN'⟩ := hy
  refine ⟨fun p => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx0 p)) (mul_nonneg hb (hy0 p))
  · rcases le_total (1 / 2 : ℝ) a with h | h
    · refine ⟨2 * N, fun m => ?_⟩
      obtain ⟨k, hk⟩ := hN m
      refine ⟨k, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      have hby : 0 ≤ b * y (m, k) := mul_nonneg hb (hy0 _)
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 h) (le_trans zero_le_one hk), mul_nonneg hN0 hby]
    · have h' : 1 / 2 ≤ b := by linarith
      refine ⟨2 * N', fun m => ?_⟩
      obtain ⟨k, hk⟩ := hN' m
      refine ⟨k, ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hN0 : (0 : ℝ) ≤ N' := Nat.cast_nonneg _
      have hax : 0 ≤ a * x (m, k) := mul_nonneg ha (hx0 _)
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 h') (le_trans zero_le_one hk), mul_nonneg hN0 hax]

lemma Γ_meas : MeasurableSet Γ := by
  have h1 : MeasurableSet {x : Sp | ∀ p, 0 ≤ x p} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun p => measurableSet_le measurable_const (measurable_pi_apply p)
  have h2 : MeasurableSet {x : Sp | ∃ N : ℕ, ∀ m : ℕ, ∃ k : ℕ, 1 ≤ (N : ℝ) * x (m, k)} := by
    simp only [Set.setOf_exists, Set.setOf_forall]
    exact MeasurableSet.iUnion fun N => MeasurableSet.iInter fun m => MeasurableSet.iUnion
      fun k => measurableSet_le measurable_const ((measurable_pi_apply (m, k)).const_mul _)
  have hΓ : Γ = {x : Sp | ∀ p, 0 ≤ x p} ∩
      {x : Sp | ∃ N : ℕ, ∀ m : ℕ, ∃ k : ℕ, 1 ≤ (N : ℝ) * x (m, k)} := by
    ext x; exact Iff.rfl
  rw [hΓ]
  exact h1.inter h2

/-- On `Γ` the rate function is `+∞`. -/
lemma rate_top (x : Sp) (hx : x ∈ Γ) : rate (Measure.map X ν) x = ⊤ := by
  obtain ⟨_, N, hN⟩ := hx
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (Real.exp ((N : ℝ) * (|y| + 2))) one_lt_two
  obtain ⟨k, hk⟩ := hN m
  let l : Sp →L[ℝ] ℝ :=
    ((N : ℝ) * (|y| + 2)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ × ℕ => ℝ) (m, k)
  have hl : ∀ z : Sp, l z = (N : ℝ) * (|y| + 2) * z (m, k) := fun z => by simp [l]
  have hA : MeasurableSet (Set.Ico ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m)) := measurableSet_Ico
  have hνA : ENNReal.ofReal (Real.exp ((N : ℝ) * (|y| + 2))) *
      ν (Set.Ico ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m)) ≤ 1 := by
    have hle : ν (Set.Ico ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m)) ≤
        ENNReal.ofReal (((k : ℝ) + 1) / 2 ^ m - (k : ℝ) / 2 ^ m) := by
      rw [ν, Measure.restrict_apply hA, ← Real.volume_Ico]
      exact measure_mono Set.inter_subset_left
    have h2 : (0 : ℝ) < 2 ^ m := by positivity
    have heq : ((k : ℝ) + 1) / 2 ^ m - (k : ℝ) / 2 ^ m = 1 / 2 ^ m := by ring
    calc ENNReal.ofReal (Real.exp ((N : ℝ) * (|y| + 2))) *
          ν (Set.Ico ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m))
        ≤ ENNReal.ofReal (Real.exp ((N : ℝ) * (|y| + 2))) *
          ENNReal.ofReal (((k : ℝ) + 1) / 2 ^ m - (k : ℝ) / 2 ^ m) := by gcongr
      _ = ENNReal.ofReal (Real.exp ((N : ℝ) * (|y| + 2)) *
          (((k : ℝ) + 1) / 2 ^ m - (k : ℝ) / 2 ^ m)) :=
          (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
      _ ≤ 1 := by
          rw [ENNReal.ofReal_le_one, heq, mul_one_div, div_le_one h2]
          exact hm.le
  have hint : ∫⁻ z, ENNReal.ofReal (Real.exp (l z)) ∂(Measure.map X ν) ≤ 2 := by
    calc ∫⁻ z, ENNReal.ofReal (Real.exp (l z)) ∂(Measure.map X ν)
        ≤ ∫⁻ u, ENNReal.ofReal (Real.exp (l (X u))) ∂ν := lintegral_map_le _ _
      _ ≤ ∫⁻ u, (1 + (Set.Ico ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m)).indicator
            (fun _ => ENNReal.ofReal (Real.exp ((N : ℝ) * (|y| + 2)))) u) ∂ν := by
          apply lintegral_mono
          intro u
          beta_reduce
          by_cases hu : u ∈ Set.Ico ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m)
          · rw [hl, X_of_mem hu, Set.indicator_of_mem hu, mul_one]
            exact le_add_self
          · rw [hl, X_of_notMem hu, Set.indicator_of_notMem hu, mul_zero, Real.exp_zero,
              ENNReal.ofReal_one, add_zero]
      _ = ν Set.univ + ENNReal.ofReal (Real.exp ((N : ℝ) * (|y| + 2))) *
            ν (Set.Ico ((k : ℝ) / 2 ^ m) (((k : ℝ) + 1) / 2 ^ m)) := by
          rw [lintegral_add_left (measurable_const : Measurable fun _ : ℝ => (1 : ENNReal)),
            lintegral_const, one_mul, lintegral_indicator_const hA]
      _ ≤ 1 + 1 := add_le_add (le_of_eq ν_univ) hνA
      _ = 2 := one_add_one_eq_two
  have h2e : (2 : ENNReal) ≤ ENNReal.ofReal (Real.exp 1) := by
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp 1])
  have hlog : logMGF (Measure.map X ν) l ≤ 1 := by
    have := ENNReal.log_le_log (hint.trans h2e)
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos 1), Real.log_exp] at this
    unfold logMGF
    exact this.trans_eq EReal.coe_one
  have hlx : |y| + 2 ≤ l x := by
    rw [hl]
    have h0 : 0 ≤ |y| + 2 := by positivity
    calc |y| + 2 = (|y| + 2) * 1 := (mul_one _).symm
      _ ≤ (|y| + 2) * ((N : ℝ) * x (m, k)) := mul_le_mul_of_nonneg_left hk h0
      _ = (N : ℝ) * (|y| + 2) * x (m, k) := by ring
  calc (y : EReal) < ((l x - 1 : ℝ) : EReal) := by
        exact_mod_cast (show y < l x - 1 by linarith [le_abs_self y])
    _ = (l x : EReal) - 1 := by rw [EReal.coe_sub, EReal.coe_one]
    _ ≤ (l x : EReal) - logMGF (Measure.map X ν) l := EReal.sub_le_sub le_rfl hlog
    _ ≤ rate (Measure.map X ν) x := by
        unfold rate
        exact le_iSup_of_le l le_rfl

end OMA.P_mo_156860

open OMA.P_mo_156860 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156860.main) := by
  intro h
  haveI : IsProbabilityMeasure ν := ν_prob
  haveI : IsProbabilityMeasure (Measure.map X ν) :=
    Measure.isProbabilityMeasure_map X_measurable.aemeasurable
  have H := h Sp (Measure.map X ν) Γ Γ_convex Γ_meas 1 one_pos
  have hinf : (⨅ x ∈ Γ, rate (Measure.map X ν) x) = ⊤ :=
    eq_top_iff.2 (le_iInf₂ fun x hx => (rate_top x hx).ge)
  have hsub : Set.pi Set.univ (fun _ : Fin 1 => Γ) ⊆
      {x : Fin 1 → Sp | ((1 : ℕ) : ℝ)⁻¹ • ∑ i, x i ∈ Γ} := by
    intro x hx
    simp only [Set.mem_setOf_eq, Nat.cast_one, inv_one, one_smul, Fin.sum_univ_one]
    exact hx 0 (Set.mem_univ 0)
  have hΓ1 : 1 ≤ Measure.map X ν Γ := by
    rw [Measure.map_apply X_measurable Γ_meas, ν, Measure.restrict_apply (X_measurable Γ_meas)]
    calc (1 : ENNReal) = volume (Set.Ico (0 : ℝ) 1) := by simp [Real.volume_Ico]
      _ ≤ volume (X ⁻¹' Γ ∩ Set.Ico 0 1) := measure_mono fun u hu => ⟨X_mem u hu.1, hu⟩
  have H2 := (measure_mono hsub).trans H
  rw [Measure.pi_pi, Fin.prod_univ_one, hinf] at H2
  have H3 := hΓ1.trans H2
  simp at H3
