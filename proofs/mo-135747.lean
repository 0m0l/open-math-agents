import OMAStatements.S_mo_135747

namespace OMA.P_mo_135747

open OMA.S_mo_135747
open scoped Matrix.Norms.Operator ContDiff
open Filter MeasureTheory Set Topology

local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩

def trivialRep (d : ℕ) : Rep d where
  action := 1
  continuous_action := continuous_const

lemma trivialOne_irreducible : Irreducible (trivialRep 1) := by
  refine ⟨Nat.zero_lt_one, ?_⟩
  intro W _
  by_cases hW : W = ⊥
  · exact Or.inl hW
  · right
    apply Submodule.eq_top_of_finrank_eq
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW
    have hpos : 0 < Module.finrank ℂ W := Module.finrank_pos
    have hle := W.finrank_le
    have hdim : Module.finrank ℂ (Fin 1 → ℂ) = 1 := by simp
    omega

lemma coefficient_trivialRep (d : ℕ) (v w : Fin d → ℂ) (g : G) :
    coefficient (trivialRep d) v w g = ∑ i, star (w i) * v i := by
  change (∑ i, star (w i) * ((1 : Matrix (Fin d) (Fin d) ℂ).mulVec v) i) = _
  rw [Matrix.one_mulVec]

lemma trivialOne_converges :
    FellConverges (fun _ : ℕ => trivialRep 1) (trivialRep 2) := by
  intro v w
  let z : ℂ := ∑ i, star (w i) * v i
  refine ⟨fun _ _ => z, fun _ _ => 1, ?_⟩
  have h : Tendsto (fun _ : ℕ => z) atTop (𝓝 z) := tendsto_const_nhds
  have h₁ : coefficient (trivialRep 1) (fun _ => z) (fun _ => 1) = fun _ => z := by
    funext g
    simp [coefficient_trivialRep]
  have h₂ : coefficient (trivialRep 2) v w = fun _ => z := by
    funext g
    exact coefficient_trivialRep 2 v w g
  simpa only [h₁, h₂] using
    (h.tendstoUniformly_const (α := G)).tendstoLocallyUniformly

lemma exists_test_integral_ne_zero (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ f : G → ℂ, IsTestFunction f ∧ (∫ g, f g ∂μ) ≠ 0 := by
  let val : G → Ambient := Units.val
  have hopen : IsOpenEmbedding val := Units.isOpenEmbedding_val
  have hn : range val ∈ 𝓝 (val 1) :=
    hopen.isOpen_range.mem_nhds (mem_range_self 1)
  obtain ⟨b, hsub, hcompact, hsmooth, hbounds, hone⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) hn
  let r : G → ℝ := b ∘ val
  have hrcompact : HasCompactSupport r := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hopen.isEmbedding.isInducing.isCompact_preimage' hcompact hsub)
    intro g hg
    exact subset_tsupport b hg
  have hrpos : 0 < ∫ g, r g ∂μ :=
    (hsmooth.continuous.comp hopen.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
      hrcompact (fun g => (hbounds (mem_range_self (val g))).1)
      (show r 1 ≠ 0 by simp [r, hone])
  let f : G → ℂ := fun g => (r g : ℂ)
  refine ⟨f, ⟨?_, ?_⟩, ?_⟩
  · exact hrcompact.comp_left (show ((0 : ℝ) : ℂ) = 0 by simp)
  · exact ⟨fun A => (b A : ℂ), (Complex.ofRealCLM.contDiff.comp hsmooth).contDiffOn, fun _ => rfl⟩
  · change (∫ g, (r g : ℂ) ∂μ) ≠ 0
    rw [integral_complex_ofReal]
    exact_mod_cast hrpos.ne'

lemma character_trivialRep (d : ℕ) (μ : Measure G) (f : G → ℂ) :
    character (trivialRep d) μ f = (∫ g, f g ∂μ) * (d : ℂ) := by
  simpa [character, trivialRep, Matrix.trace_one] using
    (integral_mul_const (μ := μ) (d : ℂ) f)

lemma trivialOne_characters_fail (μ : Measure G) [μ.IsHaarMeasure] :
    ¬ CharactersConverge (fun _ : ℕ => trivialRep 1) (trivialRep 2) μ := by
  intro h
  obtain ⟨f, hf, hne⟩ := exists_test_integral_ne_zero μ
  have heq := tendsto_nhds_unique (h f hf)
    (tendsto_const_nhds (x := character (trivialRep 1) μ f)
      (f := (atTop : Filter ℕ)))
  rw [character_trivialRep, character_trivialRep] at heq
  have h21 := mul_left_cancel₀ hne heq
  norm_num at h21

end OMA.P_mo_135747

open OMA.S_mo_135747 OMA.P_mo_135747
open scoped Matrix.Norms.Operator
open MeasureTheory Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_135747.main) := by
  intro h
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have hopen : IsOpenEmbedding (Units.val : G → Ambient) := Units.isOpenEmbedding_val
  have : LocallyCompactSpace Ambient := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  have : LocallyCompactSpace G := hopen.locallyCompactSpace
  obtain ⟨_, h₁, h₂⟩ :=
    h (fun _ : ℕ => trivialRep 1) (trivialRep 2)
      (fun _ => trivialOne_irreducible) (by omega) (Measure.haar : Measure G)
  exact trivialOne_characters_fail Measure.haar (h₂.mp (h₁.mp trivialOne_converges))
