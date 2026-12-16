import OMAReductions.R_wpc_lang_trotter_conjecture_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace OMA.R_wpc_lang_trotter_conjecture_R1_H2_R1_H4_R1

open Filter IsDedekindDomain NumberField OMA.S_wpc_lang_trotter_conjecture
open scoped Topology

private lemma set_le_floor_eq (E : WeierstrassCurve ℚ) (r : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    {v ∈ goodPlacesWithTrace E r | (residueSize v : ℝ) ≤ x} =
      {v ∈ goodPlacesWithTrace E r | residueSize v ≤ ⌊x⌋₊} := by
  ext v
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro _
  exact (Nat.le_floor_iff hx).symm

private lemma tendsto_sqrt_ratio :
    Tendsto (fun N : ℕ => Real.sqrt ((N : ℝ) + 1) / Real.sqrt (N : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / (N : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hadd : Tendsto (fun N : ℕ => (1 : ℝ) + 1 / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hinv
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
  have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (((N : ℝ) + 1) / (N : ℝ))) atTop (𝓝 (Real.sqrt 1)) :=
    (Real.continuous_sqrt.tendsto 1).comp h1
  rw [Real.sqrt_one] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N _
  exact Real.sqrt_div (by positivity) (N : ℝ)

private lemma tendsto_log_ratio :
    Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1) / Real.log (N : ℝ)) atTop (𝓝 1) := by
  have hlog_top : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiff : Tendsto (fun N : ℕ => Real.log (((N : ℝ) + 1) / (N : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / (N : ℝ)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_atTop_nhds_zero_nat
      have hadd : Tendsto (fun N : ℕ => (1 : ℝ) + 1 / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hinv
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hN0]
    have hcont : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
    have hcomp := hcont.tendsto.comp h1
    simpa [Real.log_one, Function.comp_def] using hcomp
  have hdiv : Tendsto (fun N : ℕ => Real.log (((N : ℝ) + 1) / (N : ℝ)) / Real.log (N : ℝ))
      atTop (𝓝 0) := hdiff.div_atTop hlog_top
  have hadd : Tendsto (fun N : ℕ => 1 + Real.log (((N : ℝ) + 1) / (N : ℝ)) / Real.log (N : ℝ))
      atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add hdiv
  rw [add_zero] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rw [Real.log_div hN1pos.ne' hNpos.ne']
  field_simp [hlogpos.ne']
  ring

/-- Discrete asymptotic upper bound (sieve bound) for the normalized Frobenius-trace count over
natural-number cutoffs `N : ℕ`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∀ r : ℤ, r ≠ 0 →
    ∀ (coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial))
      (C : ℝ), 0 < C →
      Tendsto (fun n : ℕ => (2 / Real.pi) * traceDensity (coordinates n) r) atTop (𝓝 C) →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ N : ℕ in atTop,
          ({v ∈ goodPlacesWithTrace E r | residueSize v ≤ N}.ncard : ℝ) *
            Real.log (N : ℝ) / Real.sqrt (N : ℝ) ≤ C + ε

/-- Discrete asymptotic lower bound for the normalized Frobenius-trace count over natural-number
cutoffs `N : ℕ`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∀ r : ℤ, r ≠ 0 →
    ∀ (coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial))
      (C : ℝ), 0 < C →
      Tendsto (fun n : ℕ => (2 / Real.pi) * traceDensity (coordinates n) r) atTop (𝓝 C) →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ N : ℕ in atTop,
          C - ε ≤
            ({v ∈ goodPlacesWithTrace E r | residueSize v ≤ N}.ncard : ℝ) *
              Real.log (N : ℝ) / Real.sqrt (N : ℝ)

theorem main : H1 → H2 → OMA.R_wpc_lang_trotter_conjecture_R1_H2_R1.H4 := by
  intro hUp hLow E _ hCM r hr coords C hC hLim
  have hNat : Tendsto (fun N : ℕ =>
      ({v ∈ goodPlacesWithTrace E r | residueSize v ≤ N}.ncard : ℝ) *
        Real.log (N : ℝ) / Real.sqrt (N : ℝ)) atTop (𝓝 C) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hu := hUp E hCM r hr coords C hC hLim (ε / 2) (half_pos hε)
    have hl := hLow E hCM r hr coords C hC hLim (ε / 2) (half_pos hε)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hu.and hl)
    refine ⟨N₀, fun N hN => ?_⟩
    obtain ⟨h1, h2⟩ := hN₀ N hN
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hFloor : Tendsto (fun x : ℝ => ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
  have hBase := hNat.comp hFloor
  have hLogR := tendsto_log_ratio.comp hFloor
  have hSqrtR := tendsto_sqrt_ratio.comp hFloor
  have hUpper : Tendsto (fun x : ℝ =>
      (({v ∈ goodPlacesWithTrace E r | residueSize v ≤ ⌊x⌋₊}.ncard : ℝ) *
        Real.log (⌊x⌋₊ : ℝ) / Real.sqrt (⌊x⌋₊ : ℝ)) *
      (Real.log ((⌊x⌋₊ : ℝ) + 1) / Real.log (⌊x⌋₊ : ℝ))) atTop (𝓝 C) := by
    simpa [mul_one] using hBase.mul hLogR
  have hLower : Tendsto (fun x : ℝ =>
      (({v ∈ goodPlacesWithTrace E r | residueSize v ≤ ⌊x⌋₊}.ncard : ℝ) *
        Real.log (⌊x⌋₊ : ℝ) / Real.sqrt (⌊x⌋₊ : ℝ)) /
      (Real.sqrt ((⌊x⌋₊ : ℝ) + 1) / Real.sqrt (⌊x⌋₊ : ℝ))) atTop (𝓝 C) := by
    have hdiv := hBase.div hSqrtR one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hUpper ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hfl2 : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hx
    have hNpos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊x⌋₊)
    have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hsqrt_pos : 0 < Real.sqrt (⌊x⌋₊ : ℝ) := Real.sqrt_pos.mpr hNpos
    have hsqrt1_pos : 0 < Real.sqrt ((⌊x⌋₊ : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
    have hsqrtx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    have hlog_le : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log hNpos hfl_le
    have hsqrt_le : Real.sqrt x ≤ Real.sqrt ((⌊x⌋₊ : ℝ) + 1) := Real.sqrt_le_sqrt hx_lt.le
    have hcnt_nonneg : 0 ≤ ({v ∈ goodPlacesWithTrace E r | residueSize v ≤ ⌊x⌋₊}.ncard : ℝ) :=
      Nat.cast_nonneg _
    have hlog_nonneg : 0 ≤ Real.log (⌊x⌋₊ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ⌊x⌋₊))
    rw [set_le_floor_eq E r (by linarith)]
    have hsimp : (({v ∈ goodPlacesWithTrace E r | residueSize v ≤ ⌊x⌋₊}.ncard : ℝ) *
        Real.log (⌊x⌋₊ : ℝ) / Real.sqrt (⌊x⌋₊ : ℝ)) /
        (Real.sqrt ((⌊x⌋₊ : ℝ) + 1) / Real.sqrt (⌊x⌋₊ : ℝ)) =
        ({v ∈ goodPlacesWithTrace E r | residueSize v ≤ ⌊x⌋₊}.ncard : ℝ) *
          Real.log (⌊x⌋₊ : ℝ) / Real.sqrt ((⌊x⌋₊ : ℝ) + 1) := by
      field_simp [hsqrt_pos.ne', hsqrt1_pos.ne']
    rw [hsimp]
    calc ({v ∈ goodPlacesWithTrace E r | residueSize v ≤ ⌊x⌋₊}.ncard : ℝ) *
            Real.log (⌊x⌋₊ : ℝ) / Real.sqrt ((⌊x⌋₊ : ℝ) + 1)
        ≤ ({v ∈ goodPlacesWithTrace E r | residueSize v ≤ ⌊x⌋₊}.ncard : ℝ) *
            Real.log (⌊x⌋₊ : ℝ) / Real.sqrt x := by
          exact div_le_div_of_nonneg_left (mul_nonneg hcnt_nonneg hlog_nonneg) hsqrtx_pos hsqrt_le
      _ ≤ ({v ∈ goodPlacesWithTrace E r | residueSize v ≤ ⌊x⌋₊}.ncard : ℝ) *
            Real.log x / Real.sqrt x := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hcnt_nonneg)
            hsqrtx_pos.le
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hfl2 : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr hx
    have hNpos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊x⌋₊)
    have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_lt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hsqrt_pos : 0 < Real.sqrt (⌊x⌋₊ : ℝ) := Real.sqrt_pos.mpr hNpos
    have hsqrtx_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    have hlog_pos : 0 < Real.log (⌊x⌋₊ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊x⌋₊))
    have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hlog_le : Real.log x ≤ Real.log ((⌊x⌋₊ : ℝ) + 1) := Real.log_le_log (by linarith) hx_lt.le
    have hsqrt_le : Real.sqrt (⌊x⌋₊ : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hfl_le
    have hcnt_nonneg : 0 ≤ ({v ∈ goodPlacesWithTrace E r | residueSize v ≤ ⌊x⌋₊}.ncard : ℝ) :=
      Nat.cast_nonneg _
    rw [set_le_floor_eq E r (by linarith)]
    have hsimp : (({v ∈ goodPlacesWithTrace E r | residueSize v ≤ ⌊x⌋₊}.ncard : ℝ) *
        Real.log (⌊x⌋₊ : ℝ) / Real.sqrt (⌊x⌋₊ : ℝ)) *
        (Real.log ((⌊x⌋₊ : ℝ) + 1) / Real.log (⌊x⌋₊ : ℝ)) =
        ({v ∈ goodPlacesWithTrace E r | residueSize v ≤ ⌊x⌋₊}.ncard : ℝ) *
          Real.log ((⌊x⌋₊ : ℝ) + 1) / Real.sqrt (⌊x⌋₊ : ℝ) := by
      field_simp [hsqrt_pos.ne', hlog_pos.ne']
    rw [hsimp]
    calc ({v ∈ goodPlacesWithTrace E r | residueSize v ≤ ⌊x⌋₊}.ncard : ℝ) *
            Real.log x / Real.sqrt x
        ≤ ({v ∈ goodPlacesWithTrace E r | residueSize v ≤ ⌊x⌋₊}.ncard : ℝ) *
            Real.log x / Real.sqrt (⌊x⌋₊ : ℝ) := by
          exact div_le_div_of_nonneg_left (mul_nonneg hcnt_nonneg hlogx_nonneg) hsqrt_pos hsqrt_le
      _ ≤ ({v ∈ goodPlacesWithTrace E r | residueSize v ≤ ⌊x⌋₊}.ncard : ℝ) *
            Real.log ((⌊x⌋₊ : ℝ) + 1) / Real.sqrt (⌊x⌋₊ : ℝ) := by
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le hcnt_nonneg)
            hsqrt_pos.le

end OMA.R_wpc_lang_trotter_conjecture_R1_H2_R1_H4_R1
