import OMAStatements.S_mo_448810

/- A nonidentity integer transvection moves the domain off itself a.e.
   On its translate, punctured neighborhoods of a support point carry
   arbitrarily large integrals, while each point sees only finitely many. -/
open MeasureTheory Set OMA.S_mo_448810
open scoped ENNReal Pointwise

namespace HaarDomainCounterexample

open Topology Filter Matrix.SpecialLinearGroup

lemma nondiscrete {d : ℕ} (hd : 2 ≤ d) :
    (𝓝[≠] (1 : G d)).NeBot ∧ ∃ a : Γ d, a ≠ 1 := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let u (t : ℝ) : G d := Matrix.SpecialLinearGroup.transvection hij t
  have ne (t : ℝ) (ht : t ≠ 0) : u t ≠ 1 := by
    intro h
    have he := congrArg (fun x : G d => x.val i j) h
    simp [u, transvection_coe, hij] at he
    exact ht he
  constructor
  · have hc : Continuous u := by
      apply continuous_induced_rng.mpr
      apply continuous_matrix
      intro a b
      change Continuous (fun t : ℝ => ((1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.single i j t) a b)
      simp only [Matrix.add_apply, Matrix.single_apply]
      split <;> fun_prop
    have ht : Tendsto u (𝓝[≠] (0 : ℝ)) (𝓝[≠] (1 : G d)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono (fun t h => ne t h)⟩
      simpa [u] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    exact ht.neBot
  · let g := Matrix.SpecialLinearGroup.transvection hij (1 : ℤ)
    let a : Γ d := ⟨Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g, g, rfl⟩
    refine ⟨a, fun h => ?_⟩
    have he := congrArg (fun x : Γ d => x.val.val i j) h
    change (↑(g.val i j) : ℝ) = (1 : Matrix (Fin d) (Fin d) ℝ) i j at he
    simp [g, transvection_coe, hij] at he

lemma moveDomain {d : ℕ} {μ : Measure (G d)} [μ.IsMulRightInvariant]
    {F : Set (G d)} (h : fundamental d μ F) (hF : μ F = 1)
    (a : Γ d) (ha : a ≠ 1) :
    ∃ T, fundamental d μ T ∧ μ T = 1 ∧ μ (T ∩ F) = 0 := by
  let T := (fun x : G d => x * a.val) '' F
  have he : T = (fun x => x * a.val⁻¹) ⁻¹' F := by
    ext x
    simp [T]
  refine ⟨T, ⟨he.symm ▸ h.1.preimage (measurable_id.mul_const a.val⁻¹), ?_, ?_⟩,
    ?_, ?_⟩
  · filter_upwards [h.2.1] with x hx
    obtain ⟨g,hg⟩ := hx
    exact ⟨g*a, _, hg, by simp [mul_assoc]⟩
  · have ht (g : Γ d) : (fun x => x * g.val) '' T =
        (fun x => x * (a*g).val) '' F := by
      unfold T; rw [image_image]
      simp only [Subgroup.coe_mul, mul_assoc]
    intro b c hbc
    rw [ht, ht]
    exact h.2.2 (mul_right_injective a |>.ne hbc)
  · rw [he, measure_preimage_mul_right, hF]
  · have hh := h.2.2 ha
    simpa [AEDisjoint, T] using hh

lemma spike {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [NullSingletonClass μ]
    (S : Set X) (hS : MeasurableSet S) (h : μ S = 1) :
    ∃ f : X → ℝ≥0∞, Measurable f ∧ (∀ x, f x < ∞) ∧
      (∀ x ∉ S, f x = 0) ∧ (∫⁻ x in S, f x ∂μ) = ∞ := by
  classical
  let ν := μ.restrict S
  have hν : ν univ = 1 := by simp [ν,h]
  obtain ⟨c,hc⟩ := Measure.nonempty_support (μ := ν) (by
    intro hz
    simp [hz] at hν)
  let U (n : ℕ) := Metric.ball c (1 / ((n : ℝ) + 1)) \ {c}
  have hu (n) : MeasurableSet (U n) := measurableSet_ball.diff (measurableSet_singleton c)
  have hp (n) : 0 < ν (U n) := by
    unfold U
    rw [measure_sdiff_null (measure_singleton c)]
    exact (Measure.mem_support_iff_forall c).mp hc _ (Metric.ball_mem_nhds _ (by positivity))
  have hfin (n) : ν (U n) ≠ ∞ :=
    ne_of_lt ((measure_mono (subset_univ _)).trans_lt (by rw [hν]; norm_num))
  let g (n : ℕ) := (U n).indicator (fun _ => (n : ℝ≥0∞) * (ν (U n))⁻¹)
  let f (x : X) := ⨆ n, g n x
  have hm : Measurable f := Measurable.iSup fun n => measurable_const.indicator (hu n)
  have hf (x) : f x < ∞ := by
    have he : ∃ N : ℕ, ∀ n ≥ N, x ∉ U n := by
      by_cases hx : x = c
      · exact ⟨0, fun n _ hn => hn.2 hx⟩
      obtain ⟨N,hN⟩ := exists_nat_one_div_lt (dist_pos.mpr hx)
      refine ⟨N, fun n hn hmem => ?_⟩
      have hl : 1 / ((n : ℝ)+1) ≤ 1 / ((N : ℝ)+1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      exact ((hl.trans_lt hN).not_ge (Metric.mem_ball.mp hmem.1).le)
    obtain ⟨N,hN⟩ := he
    refine lt_of_le_of_lt (b := ∑ n ∈ Finset.range N, g n x) ?_ ?_
    · refine iSup_le fun n => ?_
      by_cases hn : n < N
      · exact Finset.single_le_sum (f := fun k => g k x) (by intros; exact bot_le)
          (Finset.mem_range.mpr hn)
      · rw [show g n x = 0 from indicator_of_notMem (hN n (le_of_not_gt hn)) _]
        exact bot_le
    · refine ENNReal.sum_lt_top.mpr fun n _ => ?_
      simp only [g, indicator]
      split
      · exact ENNReal.mul_lt_top (by simp) (ENNReal.inv_lt_top.mpr (hp n))
      · simp
  refine ⟨S.indicator f, hm.indicator hS, fun x => lt_of_le_of_lt (indicator_le_self S f x) (hf x),
    fun x hx => indicator_of_notMem hx _, ?_⟩
  rw [lintegral_indicator hS, Measure.restrict_restrict hS, inter_self]
  apply top_unique
  rw [← ENNReal.iSup_natCast]
  refine iSup_le fun n => le_trans ?_ (lintegral_mono (μ := ν) (f := g n) (g := f)
    (fun x => le_iSup (fun k => g k x) n))
  unfold g
  rw [lintegral_indicator (hu n), setLIntegral_const, mul_assoc,
    ENNReal.inv_mul_cancel (hp n).ne' (hfin n), mul_one]

end HaarDomainCounterexample

open HaarDomainCounterexample

theorem OMA.solution : type_of% @OMA.S_mo_448810.main := by
  intro d hd μ _ _ F hF hm
  obtain ⟨hbot, a, ha⟩ := nondiscrete hd
  obtain ⟨T,hT,h1,hdis⟩ := moveDomain hF hm a ha
  have he : Topology.IsClosedEmbedding (fun (x : G d) (i j : Fin d) => x.val i j) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val
  have : LocallyCompactSpace (G d) := he.locallyCompactSpace
  have : SecondCountableTopology (G d) := he.isEmbedding.secondCountableTopology
  have : TopologicalSpace.MetrizableSpace (G d) := he.isEmbedding.metrizableSpace
  let _ := TopologicalSpace.metrizableSpaceMetric (G d)
  have hS : μ (T \ F) = 1 := (measure_sdiff_null' hdis).trans h1
  obtain ⟨f,hf,hfin,hz,hi⟩ := spike μ (T \ F) (hT.1.diff hF.1) hS
  refine ⟨T,hT,h1,f,hf,hfin,?_,?_⟩
  · have hzero : (∫⁻ x in F, f x ∂μ) = 0 := by
      rw [← lintegral_indicator hF.1]
      have hi' : F.indicator f = fun _ => 0 := by
        ext x
        by_cases hx : x ∈ F
        · exact (indicator_of_mem hx _).trans (hz x fun hs => hs.2 hx)
        · exact indicator_of_notMem hx _
      rw [hi', lintegral_zero]
    simp [hzero]
  · apply top_unique
    exact hi.ge.trans (lintegral_mono_set sdiff_subset)
