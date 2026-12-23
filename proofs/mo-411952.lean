import OMAStatements.S_mo_411952
import Mathlib

-- Problem: mo-411952
-- Upstream: https://mathoverflow.net/questions/411952
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux411952

open Set Polynomial

theorem key {k L : Type*} [Field k] [NormedField L] [Algebra k L] [Algebra.IsAlgebraic k L]
    (hx : ∃ x : L, x ≠ 0 ∧ ‖x‖ ≠ 1) : ∃ c : k, 1 < ‖algebraMap k L c‖ := by
  by_contra hcon
  push Not at hcon
  have hU : IsUltrametricDist L := by
    apply IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one
    intro n
    have := hcon (n : k)
    rwa [map_natCast] at this
  -- get x with norm > 1
  obtain ⟨x, hx1⟩ : ∃ x : L, 1 < ‖x‖ := by
    obtain ⟨x, hx0, hxn⟩ := hx
    rcases lt_or_gt_of_ne hxn with h | h
    · refine ⟨x⁻¹, ?_⟩
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hx0)).mpr h
    · exact ⟨x, h⟩
  have hint : IsIntegral k x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hmon := minpoly.monic hint
  have hdeg := minpoly.natDegree_pos hint
  have hz := minpoly.aeval k x
  rw [aeval_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree, one_smul] at hz
  set n := (minpoly k x).natDegree with hn
  have hxn : x ^ n = -∑ i ∈ Finset.range n, (minpoly k x).coeff i • x ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hz
  have hx0 : (0:ℝ) ≤ ‖x‖ := norm_nonneg x
  have hbound : ‖∑ i ∈ Finset.range n, (minpoly k x).coeff i • x ^ i‖ ≤ ‖x‖ ^ (n - 1) := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hx0 _)
    intro i hi
    rw [Algebra.smul_def, norm_mul, norm_pow]
    have h1 := hcon ((minpoly k x).coeff i)
    have h2 : ‖x‖ ^ i ≤ ‖x‖ ^ (n - 1) :=
      pow_le_pow_right₀ hx1.le (by have := Finset.mem_range.mp hi; omega)
    calc ‖algebraMap k L ((minpoly k x).coeff i)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ (n - 1) :=
          mul_le_mul h1 h2 (pow_nonneg hx0 _) zero_le_one
      _ = ‖x‖ ^ (n - 1) := one_mul _
  have h3 : ‖x‖ ^ n ≤ ‖x‖ ^ (n - 1) := by
    rw [← norm_pow, hxn, norm_neg]; exact hbound
  have h4 : ‖x‖ ^ (n - 1) < ‖x‖ ^ n := pow_lt_pow_right₀ hx1 (by omega)
  linarith

end OMA.Aux411952

theorem OMA.solution : type_of% @OMA.S_mo_411952.main := by
  intro k L _ _ _ _ K A _ _ bounds
  have hnotle : ¬ K ≤ A → ∃ z ∈ K, z ∉ A := fun h => SetLike.not_le_iff_exists.mp h
  refine ⟨fun hKA => ?_, fun hKA => ⟨fun htriv => ?_, fun hnt => ⟨fun hcl => ?_, fun hcl => ?_⟩⟩⟩
  · ext r
    simp only [bounds, Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · intro h
      obtain ⟨a, -, ha⟩ := h 0 K.zero_mem
      exact (norm_nonneg _).trans ha
    · intro hr z hz
      exact ⟨z, hKA hz, by simpa using hr⟩
  · obtain ⟨z, hzK, hzA⟩ := hnotle hKA
    ext r
    simp only [bounds, Set.mem_ofPred_eq, Set.mem_Ici]
    constructor
    · intro h
      obtain ⟨a, ha, hle⟩ := h z hzK
      have hne : z - a ≠ 0 := fun h0 => hzA (by rw [sub_eq_zero.mp h0]; exact ha)
      rw [htriv _ hne] at hle
      exact hle
    · intro hr w _
      refine ⟨0, A.zero_mem, ?_⟩
      rw [sub_zero]
      by_cases hw : w = 0
      · rw [hw, norm_zero]; linarith
      · rw [htriv w hw]; exact hr
  · obtain ⟨z, hzK, hzA⟩ := hnotle hKA
    ext r
    simp only [bounds, Set.mem_ofPred_eq, Set.mem_Ioi]
    constructor
    · intro h
      by_contra hr
      push Not at hr
      obtain ⟨a, ha, hle⟩ := h z hzK
      have h0 : ‖z - a‖ = 0 := le_antisymm (hle.trans hr) (norm_nonneg _)
      rw [norm_eq_zero, sub_eq_zero] at h0
      exact hzA (h0 ▸ ha)
    · intro hr w hw
      obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.mp (hcl hw) r hr
      refine ⟨b, hb, ?_⟩
      rw [← dist_eq_norm]; exact hd.le
  · rw [Set.not_subset] at hcl
    obtain ⟨z, hzK, hzcl⟩ := hcl
    rw [Metric.mem_closure_iff] at hzcl
    push Not at hzcl
    obtain ⟨ε, hε, hfar⟩ := hzcl
    have : Algebra.IsAlgebraic k L := IsAlgClosure.isAlgebraic
    obtain ⟨c, hc⟩ := OMA.Aux411952.key (k := k) hnt
    ext r
    simp only [bounds, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / ε) hc
    set lam : L := algebraMap k L (c ^ n) with hlam
    have hlamnorm : ‖lam‖ = ‖algebraMap k L c‖ ^ n := by rw [hlam, map_pow, norm_pow]
    have hlampos : 0 < ‖lam‖ := by rw [hlamnorm]; exact pow_pos (by linarith) _
    have hlam0 : lam ≠ 0 := norm_pos_iff.mp hlampos
    obtain ⟨a, ha, hle⟩ := h (lam * z) (K.mul_mem (K.algebraMap_mem _) hzK)
    have hmem : lam⁻¹ * a ∈ A := A.mul_mem (A.inv_mem (A.algebraMap_mem _)) ha
    have h1 := hfar _ hmem
    rw [dist_eq_norm] at h1
    have h2 : lam * z - a = lam * (z - lam⁻¹ * a) := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hlam0, one_mul]
    rw [h2, norm_mul] at hle
    have h3 : r < ‖lam‖ * ε := by
      rw [hlamnorm]; exact (div_lt_iff₀ hε).mp hn
    have h4 : ‖lam‖ * ε ≤ ‖lam‖ * ‖z - lam⁻¹ * a‖ := mul_le_mul_of_nonneg_left h1 hlampos.le
    linarith
