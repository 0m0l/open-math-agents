import OMAStatements.S_mo_287850
import Mathlib

-- Problem: mo-287850
-- Upstream: https://mathoverflow.net/questions/287850
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_287850 Filter Topology
namespace OMA.Aux_mo_287850

variable {R : Type*} [NormedCommRing R]

lemma first (a : R) (x : ℕ → R) : defect a x 0 = a * x 0 := by
  simp [defect, rankOne]
  ring

lemma rest (a : R) (x : ℕ → R) (n : ℕ) (h : n ≠ 0) : defect a x n = x n := by
  simp [defect, rankOne, Pi.single_eq_of_ne h]

lemma inj (a : R) (ha : Function.Injective (a * ·)) : Function.Injective (defect a) := by
  intro x y e
  funext n
  by_cases h : n = 0
  · subst n
    apply ha
    simpa only [first] using congrFun e 0
  · simpa only [rest _ _ n h] using congrFun e n

lemma closed (a : R) (h : IsClosed (Set.range (defect a))) :
    IsClosed (Set.range (a * ·)) := by
  have he : Set.range (a * ·) = (fun r : R => fun _ : ℕ => r) ⁻¹' Set.range (defect a) := by
    ext r
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨fun n => if n = 0 then s else a * s, ?_⟩
      funext n
      by_cases hn : n = 0
      · subst n
        simp [first]
      · simp [rest _ _ n hn, hn]
    · rintro ⟨x, hx⟩
      exact ⟨x 0, (first a x).symm.trans (congrFun hx 0)⟩
  rw [he]
  exact h.preimage (continuous_pi fun _ => continuous_id)

end OMA.Aux_mo_287850
open OMA.Aux_mo_287850

theorem OMA.solution : type_of% @OMA.S_mo_287850.main := by
  intro p hp
  constructor
  · have ht : Tendsto (fun n : ℕ => (p : ℚ_[p]) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
    let b := OnePoint.continuousMapMkNat _ _ ht
    have hn (n : ℕ) : b n ≠ 0 := by
      change (p : ℚ_[p]) ^ n ≠ 0
      exact pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hi : Function.Injective (b * ·) := by
      intro x y e
      exact DFunLike.ext' (OnePoint.denseRange_coe.equalizer x.continuous y.continuous
        (funext fun n => mul_left_cancel₀ (hn n) (DFunLike.congr_fun e (n : OnePoint ℕ))))
    refine ⟨b * b, inj _ (fun x y e => hi (hi (by simpa only [mul_assoc] using e))), ?_⟩
    intro hc
    have hb : b ∈ Set.range ((b * b) * ·) := by
      apply (closed _ hc).mem_of_tendsto
        (show Tendsto (fun k : ℕ => b * b * OnePoint.continuousMapMkNat
          (fun n : ℕ => if n < k then (b n)⁻¹ else 0) 0
          (tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop k] with n h using
            (if_neg (not_lt.mpr h)).symm))) atTop (𝓝 b) from ?_)
      · exact Eventually.of_forall fun k => ⟨_, rfl⟩
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨K, hK⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 ht (ε/2) (by positivity))
      filter_upwards [eventually_ge_atTop K] with k hk
      apply lt_of_le_of_lt _ (half_lt_self hε)
      apply (ContinuousMap.dist_le (by positivity : 0 ≤ ε/2)).2
      intro z
      induction z using OnePoint.rec with
      | infty =>
        change dist (0 * (0 : ℚ_[p]) * 0) 0 ≤ _
        simp
        positivity
      | coe n =>
        change dist (b n * b n * (if n < k then (b n)⁻¹ else 0)) (b n) ≤ _
        split
        · rw [mul_assoc, mul_inv_cancel₀ (hn n), mul_one, dist_self]
          positivity
        · next h =>
          rw [mul_zero, dist_comm]
          exact (hK n (hk.trans (le_of_not_gt h))).le
    obtain ⟨x, hx⟩ := hb
    have he : b * x = 1 := hi (by simpa only [← mul_assoc, mul_one] using hx)
    have hz : (0 : ℚ_[p]) * x OnePoint.infty = 1 := DFunLike.congr_fun he OnePoint.infty
    simp at hz
  · refine ⟨p, inj _ (fun _ _ => mul_left_cancel₀ PadicInt.prime_p.ne_zero), ?_⟩
    intro hs
    obtain ⟨x, hx⟩ := hs (fun _ => 1)
    exact PadicInt.p_nonunit (IsUnit.of_mul_eq_one (x 0) ((first _ x).symm.trans (congrFun hx 0)))
