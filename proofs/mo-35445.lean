import OMAStatements.S_mo_35445
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

-- Credit: @joce

open OMA.S_mo_35445 Matrix Module Module.End Filter
open scoped Matrix.Norms.Frobenius ENNReal Topology BigOperators

private theorem eigen_iff_hasEigenvalue {n : ℕ} (A : Mat n) (z : ℂ) :
    eigen n A z ↔ Module.End.HasEigenvalue A.toLin' z := by
  constructor
  · rintro ⟨v, ⟨i, hi⟩, hv⟩
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · funext j
      exact hv j
    · intro h
      exact hi (congrFun h i)
  · intro hz
    obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
    rcases Module.End.hasEigenvector_iff.mp hv with ⟨h, hne⟩
    refine ⟨v, ?_, fun i => congrFun (Module.End.mem_eigenspace_iff.mp h) i⟩
    by_contra! hzero
    exact hne (funext hzero)

private theorem eigen_iff_spectrum {n : ℕ} (A : Mat n) (z : ℂ) :
    eigen n A z ↔ z ∈ spectrum ℂ A := by
  rw [eigen_iff_hasEigenvalue, Module.End.hasEigenvalue_iff_mem_spectrum]
  change z ∈ spectrum ℂ (Matrix.toLinAlgEquiv' A) ↔ z ∈ spectrum ℂ A
  rw [AlgEquiv.spectrum_eq]

private theorem rho_attains {n : ℕ} (A : Mat n) (hn : 0 < n) :
    ∃ z, eigen n A z ∧ rho n A = ‖z‖ ∧ ∀ w, eigen n A w → ‖w‖ ≤ ‖z‖ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have ⟨z, hz, hmax⟩ := Set.exists_max_image (spectrum ℂ A) norm A.finite_spectrum
    (spectrum.nonempty A)
  refine ⟨z, (eigen_iff_spectrum A z).mpr hz, ?_,
    fun w hw => hmax w ((eigen_iff_spectrum A w).mp hw)⟩
  apply IsGreatest.csSup_eq
  refine ⟨⟨z, (eigen_iff_spectrum A z).mpr hz, rfl⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hmax u ((eigen_iff_spectrum A u).mp hu)

private theorem spectralRadius_eq {n : ℕ} (A : Mat n) (hn : 0 < n) :
    spectralRadius ℂ A = ENNReal.ofReal (rho n A) := by
  obtain ⟨z, hz, hr, hmax⟩ := rho_attains A hn
  rw [hr, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg z), spectralRadius]
  refine le_antisymm (iSup₂_le fun y hy => ?_) ?_
  · exact ENNReal.coe_le_coe.mpr (hmax y ((eigen_iff_spectrum A y).mpr hy))
  · exact le_iSup_of_le z (le_iSup_of_le ((eigen_iff_spectrum A z).mp hz) le_rfl)

private theorem eigen_norm_le {n : ℕ} (A : Mat n) {z : ℂ} (hz : eigen n A z) : ‖z‖ ≤ ‖A‖ := by
  obtain ⟨v, ⟨i, hi⟩, hv⟩ := hz
  let V := Matrix.replicateCol Unit v
  have hV : V ≠ 0 := by
    intro h
    exact hi (congrFun (congrFun h i) ())
  have hmul : A * V = z • V := by
    ext j u
    exact hv j
  have hm := Matrix.frobenius_norm_mul A V
  rw [hmul, norm_smul] at hm
  exact le_of_mul_le_mul_right hm (norm_pos_iff.mpr hV)

private theorem upper_eq {n : ℕ} (A : Mat n) (k : ℕ) :
    upper n A k = ‖A^k‖ ^ (1/(k : ℝ) : ℝ) := by
  unfold upper
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  norm_num

private theorem upper_bound {n : ℕ} (A : Mat n) (hn : 0 < n) {k : ℕ} (hk : 0 < k) :
    rho n A ≤ upper n A k := by
  obtain ⟨z, hz, hr, _⟩ := rho_attains A hn
  have hpow := ((eigen_iff_hasEigenvalue A z).mp hz).pow k
  rw [← Matrix.toLin'_pow] at hpow
  have hle := eigen_norm_le (A^k) ((eigen_iff_hasEigenvalue (A^k) (z^k)).mpr hpow)
  rw [norm_pow] at hle
  rw [upper_eq, hr, ← Real.pow_rpow_inv_natCast (norm_nonneg z) hk.ne', ← one_div]
  exact Real.rpow_le_rpow (by positivity) hle (by positivity)

private theorem upper_converges {n : ℕ} (A : Mat n) (hn : 0 < n) :
    Tendsto (fun k : ℕ => upper n A (k+1)) atTop (𝓝 (rho n A)) := by
  have he := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A
  rw [spectralRadius_eq A hn] at he
  have ht := (ENNReal.continuousAt_toReal (x := ENNReal.ofReal (rho n A)) ENNReal.ofReal_ne_top).tendsto.comp he
  obtain ⟨z, _, hr, _⟩ := rho_attains A hn
  have hρ : 0 ≤ rho n A := hr ▸ norm_nonneg _
  simp only [Function.comp_def, ENNReal.toReal_ofReal hρ,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] at ht
  simpa only [Function.comp_def, upper_eq] using ht.comp (tendsto_add_atTop_nat 1)

private theorem trace_pow_of_nilpotent_shift {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V]
    (f : Module.End ℂ V) (z : ℂ) (hf : IsNilpotent (f - algebraMap ℂ _ z)) (k : ℕ) :
    LinearMap.trace ℂ V (f^k) = (Module.finrank ℂ V : ℂ) * z^k := by
  induction k with
  | zero => simp [LinearMap.trace_one]
  | succ k ih =>
    rw [pow_succ, Module.End.mul_eq_comp,
      LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent z ((Commute.refl f).pow_left k) hf,
      ih, pow_succ]
    ring

private theorem trace_power_decomposition {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (f : Module.End ℂ V) (k : ℕ) :
    LinearMap.trace ℂ V (f^k) =
      ∑ z : f.Eigenvalues, (Module.finrank ℂ (f.maxGenEigenspace z.val) : ℂ) * z.val^k := by
  classical
  let G := fun z : f.Eigenvalues => f.maxGenEigenspace z.val
  have htop : (⨆ z, G z) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← Module.End.iSup_maxGenEigenspace_eq_top f]
    refine iSup_le fun z => ?_
    by_cases H : f.HasEigenvalue z
    · exact le_iSup G ⟨z, H⟩
    · have hzero : f.maxGenEigenspace z = ⊥ := by
        by_contra hh
        have hh' : f.HasUnifEigenvalue z ⊤ := hh
        exact H (hh'.lt zero_lt_one)
      rw [hzero]
      exact bot_le
  have hind : iSupIndep G := iSupIndep.comp (f.independent_maxGenEigenspace) Subtype.val_injective
  have H := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  let b := fun z => Module.finBasis ℂ (G z)
  let B := H.collectedBasis b
  let preserves (z : f.Eigenvalues) :=
    mapsTo_maxGenEigenspace_of_comm (Commute.refl f) z.val
  let g (z : f.Eigenvalues) : Module.End ℂ (G z) := f.restrict (preserves z)
  have g_apply (z : f.Eigenvalues) (x : G z) : ((g z x : G z) : V) = f x := rfl
  have g_pow_apply (z : f.Eigenvalues) (j : ℕ) (x : G z) :
      ((((g z)^j) x : G z) : V) = (f^j) x := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [pow_succ', Module.End.mul_apply, g_apply, ih]
  have htrace : LinearMap.trace ℂ V (f^k) =
      ∑ z : f.Eigenvalues, LinearMap.trace ℂ (G z) ((g z)^k) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ B]
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro z _
    rw [LinearMap.trace_eq_matrix_trace ℂ (b z)]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]
    apply Finset.sum_congr rfl
    intro i _
    change (H.collectedBasis b).repr ((f^k) ((H.collectedBasis b) ⟨z,i⟩)) ⟨z,i⟩ = _
    rw [DirectSum.IsInternal.collectedBasis_coe, ← g_pow_apply z k (b z i)]
    exact H.collectedBasis_repr_of_mem b (((g z)^k) (b z i)).2
  rw [htrace]
  apply Finset.sum_congr rfl
  intro z _
  refine trace_pow_of_nilpotent_shift (g z) z.val ?_ k
  convert isNilpotent_restrict_maxGenEigenspace_sub_algebraMap f z.val using 1
  ext x
  simp [g_apply, Algebra.algebraMap_eq_smul_one, LinearMap.restrict_apply]

private theorem weight_pos {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (f : Module.End ℂ V) (z : f.Eigenvalues) : 0 < Module.finrank ℂ (f.maxGenEigenspace z.val) := by
  rw [maxGenEigenspace_eq_genEigenspace_finrank]
  have : Nontrivial V := by
    obtain ⟨v, hv⟩ := Module.End.HasEigenvalue.exists_hasEigenvector z.2
    exact nontrivial_of_ne v 0 (Module.End.hasEigenvector_iff.mp hv).2
  exact pos_finrank_genEigenspace_of_hasEigenvalue z.2 (Module.finrank_pos_iff.mpr inferInstance)

private abbrev eigIndex {n : ℕ} (A : Mat n) := Module.End.Eigenvalues A.toLin'

private noncomputable def weight {n : ℕ} (A : Mat n) (z : eigIndex A) : ℕ :=
  Module.finrank ℂ (Module.End.maxGenEigenspace A.toLin' z.val)

private theorem trace_powers {n : ℕ} (A : Mat n) (k : ℕ) :
    (A^k).trace = ∑ z : eigIndex A, (weight A z : ℂ) * z.val^k := by
  rw [← Matrix.trace_toLin'_eq, Matrix.toLin'_pow]
  exact trace_power_decomposition A.toLin' k

private theorem weight_sum {n : ℕ} (A : Mat n) : ∑ z : eigIndex A, weight A z = n := by
  have h := trace_powers A 0
  simp only [pow_zero, mul_one, Matrix.trace_one, Fintype.card_fin] at h
  exact_mod_cast h.symm

private theorem all_eigen_norm_le {n : ℕ} (A : Mat n) (hn : 0 < n) (z : eigIndex A) :
    ‖z.val‖ ≤ rho n A := by
  obtain ⟨z₀, _, hr, hmax⟩ := rho_attains A hn
  exact hr ▸ hmax z.val ((eigen_iff_hasEigenvalue A z.val).mpr z.2)

private theorem lower_bound {n : ℕ} (A : Mat n) (hn : 0 < n) {k : ℕ} (hk : 0 < k) :
    lower n A k ≤ rho n A := by
  obtain ⟨z₀, _, hr, _⟩ := rho_attains A hn
  have hρ : 0 ≤ rho n A := hr ▸ norm_nonneg _
  have htrace : ‖(A^k).trace‖ ≤ (n : ℝ) * (rho n A)^k := by
    rw [trace_powers]
    calc
      _ ≤ ∑ z : eigIndex A, ‖(weight A z : ℂ) * z.val^k‖ := norm_sum_le ..
      _ ≤ ∑ z : eigIndex A, (weight A z : ℝ) * (rho n A)^k := by
        apply Finset.sum_le_sum
        intro z _
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (all_eigen_norm_le A hn z) _) (by positivity)
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, weight_sum]
  have hnk : 0 < (n : ℝ) := by exact_mod_cast hn
  change (‖(A^k).trace‖ / (n : ℝ)) ^ (1/(k : ℝ) : ℝ) ≤ _
  rw [← Real.pow_rpow_inv_natCast hρ hk.ne', ← one_div]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact (div_le_iff₀ hnk).mpr (by simpa only [mul_comm] using htrace)

private theorem tends_geo_mean (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, z^k) atTop
      (𝓝 (if z = 1 then 1 else 0)) := by
  by_cases h : z = 1
  · subst z
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1)).congr'
      (by filter_upwards [eventually_gt_atTop 0] with N hN
          have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
          simp [← Complex.ofReal_natCast, hN'])
  · simp only [if_neg h]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hi : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (2 / ‖z-1‖)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (2 / ‖z-1‖)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hi
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), geom_sum_eq h, norm_div]
    have hp := pow_le_pow_left₀ (norm_nonneg z) hz N
    rw [one_pow, ← norm_pow] at hp
    have hn : ‖z^N - 1‖ ≤ 2 := by
      calc
        _ ≤ ‖z^N‖ + ‖(1 : ℂ)‖ := norm_sub_le ..
        _ ≤ 2 := by rw [norm_one]; linarith
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn (norm_nonneg _)) (by positivity)

private theorem lower_approaches {n : ℕ} (A : Mat n) (hn : 0 < n) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ rho n A - ε < lower n A k := by
  classical
  by_contra! h
  have hlo (k : ℕ) : 0 ≤ lower n A k :=
    Real.rpow_nonneg (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) _
  have hq : 0 ≤ rho n A - ε := (hlo 1).trans (h 1 Nat.one_pos)
  have hρ : 0 < rho n A := by linarith
  obtain ⟨z, hz, hr, _⟩ := rho_attains A hn
  let z₀ : eigIndex A := ⟨z, (eigen_iff_hasEigenvalue A z).mp hz⟩
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (hr ▸ hρ)
  let a := fun k : ℕ => (A^k).trace / z^k
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hdec : Tendsto a atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht : Tendsto (fun k : ℕ => (n : ℝ)*((rho n A - ε) / rho n A)^k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq hρ.le)
        ((div_lt_one hρ).mpr (by linarith))).const_mul (n : ℝ)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards [eventually_gt_atTop 0] with k hk
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    have hle := h k hk
    change (‖(A^k).trace‖/(n : ℝ)) ^ (1/(k : ℝ) : ℝ) ≤ _ at hle
    rw [← Real.pow_rpow_inv_natCast hq hk.ne', ← one_div] at hle
    have hb := (Real.rpow_le_rpow_iff (by positivity) (by positivity) (one_div_pos.mpr hk')).mp hle
    have hb' := (div_le_iff₀ hn').mp hb
    change ‖(A^k).trace / z^k‖ ≤ _
    rw [norm_div, norm_pow, ← hr, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by simpa only [mul_comm] using hb') (pow_nonneg hρ.le _)
  have hav := hdec.cesaro_smul
  have hlim (y : eigIndex A) : Tendsto (fun N : ℕ => (weight A y : ℂ) *
      ((N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, (y.val/z)^k)) atTop
      (𝓝 (if y = z₀ then (weight A z₀ : ℂ) else 0)) := by
    have hnorm : ‖y.val/z‖ ≤ 1 := by
      rw [norm_div, ← hr, div_le_one hρ]
      exact all_eigen_norm_le A hn y
    have heq : y.val/z = 1 ↔ y = z₀ := by
      rw [div_eq_iff hz₀, one_mul]
      constructor
      · exact fun h => Subtype.ext h
      · intro h
        rw [h]
        rfl
    have ht := (tends_geo_mean (y.val/z) hnorm).const_mul (weight A y : ℂ)
    by_cases hy : y = z₀
    · rw [if_pos hy]
      rw [if_pos (heq.mpr hy), mul_one] at ht
      simpa only [hy] using ht
    · have hratio : y.val/z ≠ 1 := fun h => hy (heq.mp h)
      simpa only [if_neg hratio, if_neg hy, mul_zero] using ht
  have hsum := tendsto_finsetSum Finset.univ (fun y _ => hlim y)
  have heq (N : ℕ) : (N : ℝ)⁻¹ • (∑ k ∈ Finset.range N, a k) =
      ∑ y : eigIndex A, (weight A y : ℂ) * ((N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, (y.val/z)^k) := by
    simp only [a, trace_powers, Finset.sum_div, div_pow, mul_div_assoc]
    rw [Finset.sum_comm, Finset.smul_sum]
    simp only [Complex.real_smul, Finset.mul_sum, mul_left_comm]
  simp_rw [heq] at hav
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hsum
  have hzconst : (weight A z₀ : ℂ) = 0 := tendsto_nhds_unique hsum hav
  exact (Nat.ne_of_gt (weight_pos A.toLin' z₀)) (by exact_mod_cast hzconst)

theorem OMA.solution : type_of% @OMA.S_mo_35445.main := by
  intro n A hn
  exact ⟨fun k hk => ⟨lower_bound A hn hk, upper_bound A hn hk⟩,
    upper_converges A hn, fun ε hε => lower_approaches A hn ε hε⟩
