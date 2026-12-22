import OMAStatements.S_mo_164345
import Mathlib

/-!
# Proof for mo-164345: the compact case holds

Source: https://mathoverflow.net/questions/164345
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

Credit: this follows the MathOverflow answer (the only answer, for compact groups): approximate
`E` and its complement from inside by compact sets and push them down to `G/H`, using that the
Haar measure of `G` projects onto a Haar measure of `G/H` (uniqueness of Haar measure on a
compact group).

Steps. `Q` is compact. `map q μ` is a finite left invariant measure on `Q`, so it is a multiple
`c • ν` with `c > 0`, hence `ν ≪ map q μ`. The measure `μ` is inner regular, so `E` and `Eᶜ`
contain σ-compact sets `K`, `L` with `μ (E \ K) = 0` and `μ (Eᶜ \ L) = 0`. Then `A = q '' K` and
`B = q '' L` are σ-compact (hence Borel), `A ⊆ q '' E`, `B` is disjoint from `q '' E` (by
saturation), and `q ⁻¹' (A ∪ B)ᶜ ⊆ (E \ K) ∪ (Eᶜ \ L)` is `μ`-null. So `q '' E =ᵐ A`.
The openness of `q` is not used.
-/

open MeasureTheory Measure Set Filter
open scoped ENNReal NNReal

namespace OMA.P_mo_164345

/-- A null measurable set of a finite inner regular measure contains a countable union of
compact sets of full measure. -/
theorem approx {G : Type} [TopologicalSpace G] [T2Space G] [MeasurableSpace G]
    [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ] [InnerRegularCompactLTTop μ]
    {S : Set G} (hS : NullMeasurableSet S μ) :
    ∃ K : ℕ → Set G, (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ S) ∧ μ (S \ ⋃ n, K n) = 0 := by
  obtain ⟨S0, hS0S, hS0m, hS0eq⟩ := hS.exists_measurable_subset_ae_eq
  have hex : ∀ n : ℕ, ∃ K, K ⊆ S0 ∧ IsCompact K ∧ μ (S0 \ K) < ((n : ℝ≥0∞))⁻¹ := fun n =>
    hS0m.exists_isCompact_sdiff_lt (measure_ne_top μ _) (by simp)
  choose K hKS hKc hKμ using hex
  refine ⟨K, hKc, fun n => (hKS n).trans hS0S, ?_⟩
  have h1 : μ (S \ S0) = 0 := (ae_eq_set.1 hS0eq).2
  have h2 : μ (S0 \ ⋃ n, K n) = 0 := by
    have hle : μ (S0 \ ⋃ n, K n) ≤ 0 :=
      ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun n =>
        (measure_mono (diff_subset_diff_right (subset_iUnion K n))).trans (hKμ n).le
    exact nonpos_iff_eq_zero.1 hle
  refine measure_mono_null ?_ (measure_union_null h1 h2)
  intro x hx
  by_cases hx0 : x ∈ S0
  · exact mem_union_right _ ⟨hx0, hx.2⟩
  · exact mem_union_left _ ⟨hx.1, hx0⟩

/-- The combinatorial core: inner approximations of `E` and `Eᶜ` whose images are measurable
make `q '' E` null measurable for the image measure. -/
theorem key {G Q : Type} [MeasurableSpace G] [MeasurableSpace Q] (μ : Measure G) (q : G → Q)
    (hq : Measurable q) (E : Set G) (hsat : q ⁻¹' (q '' E) = E) (K L : Set G) (A B : Set Q)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hKA : q '' K ⊆ A) (hAE : A ⊆ q '' E)
    (hLB : q '' L ⊆ B) (hBE : B ⊆ q '' Eᶜ) (hK : μ (E \ K) = 0) (hL : μ (Eᶜ \ L) = 0) :
    NullMeasurableSet (q '' E) (Measure.map q μ) := by
  have hBE' : ∀ y ∈ B, y ∉ q '' E := by
    intro y hy hyE
    obtain ⟨x, hx, rfl⟩ := hBE hy
    have hx2 : x ∈ q ⁻¹' (q '' E) := hyE
    rw [hsat] at hx2
    exact absurd hx2 hx
  have hnull : Measure.map q μ (A ∪ B)ᶜ = 0 := by
    rw [map_apply hq (hA.union hB).compl]
    refine measure_mono_null ?_ (measure_union_null hK hL)
    intro x hx
    have hx' : q x ∉ A ∪ B := hx
    by_cases hxE : x ∈ E
    · exact mem_union_left _
        ⟨hxE, fun hxK => hx' (mem_union_left _ (hKA (mem_image_of_mem q hxK)))⟩
    · exact mem_union_right _
        ⟨hxE, fun hxL => hx' (mem_union_right _ (hLB (mem_image_of_mem q hxL)))⟩
  refine hA.nullMeasurableSet.congr ?_
  refine ae_eq_set.2 ⟨by rw [diff_eq_empty.2 hAE, measure_empty], measure_mono_null ?_ hnull⟩
  intro y hy hyAB
  rcases hyAB with h | h
  · exact hy.2 h
  · exact hBE' y h hy.1

end OMA.P_mo_164345

open OMA.P_mo_164345 in
theorem OMA.solution : type_of% @OMA.S_mo_164345.main := by
  intro G _ _ _ _ _ _ _ μ _ Q _ _ _ _ _ _ ν _ q hq hsurj _ E hE hsat
  haveI : CompactSpace Q := Function.Surjective.compactSpace hq hsurj
  haveI : IsHaarMeasure (Measure.map q μ) :=
    isHaarMeasure_map_of_isFiniteMeasure (μ := μ) q hq hsurj
  have hc := isMulInvariant_eq_smul_of_compactSpace (Measure.map q μ) ν
  have hpos := haarScalarFactor_pos_of_isHaarMeasure (Measure.map q μ) ν
  have hac : ν ≪ Measure.map q μ := by
    intro s hs
    rw [hc, coe_nnreal_smul_apply] at hs
    exact (mul_eq_zero.1 hs).resolve_left (ENNReal.coe_ne_zero.2 hpos.ne')
  obtain ⟨K, hKc, hKE, hK⟩ := approx μ hE
  obtain ⟨L, hLc, hLE, hL⟩ := approx μ hE.compl
  refine (key μ q hq.measurable E hsat (⋃ n, K n) (⋃ n, L n) (⋃ n, q '' K n) (⋃ n, q '' L n)
    (MeasurableSet.iUnion fun n => ((hKc n).image hq).measurableSet)
    (MeasurableSet.iUnion fun n => ((hLc n).image hq).measurableSet)
    image_iUnion.subset (iUnion_subset fun n => image_mono (hKE n))
    image_iUnion.subset (iUnion_subset fun n => image_mono (hLE n)) hK hL).mono_ac hac
