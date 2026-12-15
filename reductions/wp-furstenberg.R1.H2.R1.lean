import OMAReductions.R_wp_furstenberg_R1
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.Dynamics.Ergodic.Extreme

/-! Cofinal pullbacks reduce the atomless branch to mutually singular
measures, while giving strictly invariant representatives of almost
everywhere jointly invariant sets. -/

namespace OMA.R_wp_furstenberg_R1_H2_R1

open MeasureTheory Set Function Filter OMA.S_wp_furstenberg

private theorem invariant_envelope {α : Type*} [MeasurableSpace α]
    {f g : α → α} (hfg : Function.Commute f g) (μ ν : Measure α) [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    (hfν : MeasurePreserving f ν ν) (hgν : MeasurePreserving g ν ν)
    (A : Set α) (hA : MeasurableSet A) :
    ∃ E : Set α, MeasurableSet E ∧ f ⁻¹' E = E ∧ g ⁻¹' E = E ∧
      μ A ≤ μ E ∧ (ν A = 0 → ν E = 0) ∧
      (f ⁻¹' A =ᵐ[μ] A → g ⁻¹' A =ᵐ[μ] A → E =ᵐ[μ] A) := by
  let tail (N : ℕ) : Set α := ⋃ i : ℕ, ⋃ j : ℕ, (f^[N+i] ∘ g^[N+j]) ⁻¹' A
  let E := ⋂ N, tail N
  have htail (N : ℕ) : MeasurableSet (tail N) :=
    MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
      hA.preimage (((hf.iterate (N + i)).comp (hg.iterate (N + j))).measurable)
  have hmE : MeasurableSet E := MeasurableSet.iInter htail
  have hmem (x : α) :
      x ∈ E ↔ ∀ N : ℕ, ∃ i j : ℕ, f^[N+i] (g^[N+j] x) ∈ A := by
    simp only [E, tail, mem_iInter, mem_iUnion, mem_preimage, comp_apply]
  have hF : f ⁻¹' E = E := by
    ext x
    simp only [mem_preimage, hmem]
    constructor
    · intro hx N
      obtain ⟨i, j, hij⟩ := hx N
      refine ⟨i + 1, j, ?_⟩
      rwa [show N + (i + 1) = (N + i).succ by omega, iterate_succ_apply,
        hfg.iterate_right (N + j) x]
    · intro hx N
      obtain ⟨i, j, hij⟩ := hx (N + 1)
      refine ⟨i, j + 1, ?_⟩
      rw [← hfg.iterate_right (N + (j + 1)) x, ← iterate_succ_apply]
      rwa [show (N + i).succ = N + 1 + i by omega,
        show N + (j + 1) = N + 1 + j by omega]
  have hG : g ⁻¹' E = E := by
    ext x
    simp only [mem_preimage, hmem]
    constructor
    · intro hx N
      obtain ⟨i, j, hij⟩ := hx N
      refine ⟨i, j + 1, ?_⟩
      rwa [show N + (j + 1) = (N + j).succ by omega, iterate_succ_apply]
    · intro hx N
      obtain ⟨i, j, hij⟩ := hx (N + 1)
      refine ⟨i + 1, j, ?_⟩
      rw [← iterate_succ_apply]
      rwa [show N + (i + 1) = N + 1 + i by omega,
        show (N + j).succ = N + 1 + j by omega]
  have hanti : Antitone tail := by
    intro N M hNM x hx
    simp only [tail, mem_iUnion, mem_preimage, comp_apply] at hx ⊢
    obtain ⟨i, j, hij⟩ := hx
    refine ⟨M - N + i, M - N + j, ?_⟩
    rwa [show N + (M - N + i) = M + i by omega,
      show N + (M - N + j) = M + j by omega]
  have hlower : μ A ≤ μ E := by
    have hm : μ E = ⨅ N, μ (tail N) :=
      hanti.measure_iInter (fun i ↦ (htail i).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩
    rw [hm]
    apply le_iInf
    intro N
    calc
      μ A = μ ((f^[N+0] ∘ g^[N+0]) ⁻¹' A) :=
        (((hf.iterate _).comp (hg.iterate _)).measure_preimage hA.nullMeasurableSet).symm
      _ ≤ μ (tail N) := measure_mono (by
        intro x hx
        exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨0, hx⟩⟩)
  have hnull (h : ν A = 0) : ν E = 0 := by
    have h0 : ν (tail 0) = 0 := by
      apply measure_iUnion_null
      intro i
      apply measure_iUnion_null
      intro j
      exact (((hfν.iterate _).comp (hgν.iterate _)).measure_preimage hA.nullMeasurableSet).trans h
    exact measure_mono_null (iInter_subset tail 0) h0
  refine ⟨E, hmE, hF, hG, hlower, hnull, ?_⟩
  intro hfa hga
  have hfi (i : ℕ) : f^[i] ⁻¹' A =ᵐ[μ] A := by
    induction i with
    | zero =>
      simp only [iterate_zero, preimage_id]
      exact EventuallyEq.rfl
    | succ i ih =>
      rw [iterate_succ, preimage_comp]
      exact (hf.quasiMeasurePreserving.preimage_ae_eq ih).trans hfa
  have hgi (i : ℕ) : g^[i] ⁻¹' A =ᵐ[μ] A := by
    induction i with
    | zero =>
      simp only [iterate_zero, preimage_id]
      exact EventuallyEq.rfl
    | succ i ih =>
      rw [iterate_succ, preimage_comp]
      exact (hg.quasiMeasurePreserving.preimage_ae_eq ih).trans hga
  have hfgij (i j : ℕ) : (f^[i] ∘ g^[j]) ⁻¹' A =ᵐ[μ] A := by
    rw [preimage_comp]
    exact ((hg.iterate j).quasiMeasurePreserving.preimage_ae_eq (hfi i)).trans (hgi j)
  have hpoint : ∀ᵐ x ∂μ, ∀ i j : ℕ, (f^[i] (g^[j] x) ∈ A) = (x ∈ A) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hfgij i j
  filter_upwards [hpoint] with x hx
  change (x ∈ E) = (x ∈ A)
  apply propext
  rw [hmem]
  constructor
  · intro he
    obtain ⟨i, j, hij⟩ := he 0
    exact (hx (0 + i) (0 + j)).mp hij
  · intro ha N
    exact ⟨0, 0, (hx (N + 0) (N + 0)).mpr ha⟩

/-- Exact joint ergodicity for two commuting invariant maps also tests
sets invariant almost everywhere. -/
theorem ae_joint_of_strict {α : Type*} [MeasurableSpace α]
    {f g : α → α} (hfg : Function.Commute f g) (μ : Measure α) [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    (hjoint : ∀ A : Set α, MeasurableSet A → f ⁻¹' A = A → g ⁻¹' A = A →
      μ A = 0 ∨ μ Aᶜ = 0)
    (A : Set α) (hA : MeasurableSet A) (hfa : f ⁻¹' A =ᵐ[μ] A)
    (hga : g ⁻¹' A =ᵐ[μ] A) : μ A = 0 ∨ μ Aᶜ = 0 := by
  obtain ⟨E, hE, hF, hG, _, _, hrep⟩ := invariant_envelope hfg μ μ hf hg hf hg A hA
  have he := hrep hfa hga
  rcases hjoint E hE hF hG with h | h
  · exact Or.inl ((measure_congr he).symm.trans h)
  · exact Or.inr ((measure_congr he.compl).symm.trans h)

private theorem ac_or_singular {α : Type*} [MeasurableSpace α]
    {f g : α → α} (hfg : Function.Commute f g) (μ ν : Measure α) [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ)
    (hfν : MeasurePreserving f ν ν) (hgν : MeasurePreserving g ν ν)
    (hjoint : ∀ A : Set α, MeasurableSet A → f ⁻¹' A = A → g ⁻¹' A = A →
      μ A = 0 ∨ μ Aᶜ = 0) : μ ≪ ν ∨ μ ⟂ₘ ν := by
  classical
  by_cases hac : μ ≪ ν
  · exact Or.inl hac
  have hex : ∃ A : Set α, MeasurableSet A ∧ ν A = 0 ∧ μ A ≠ 0 := by
    by_contra! h
    exact hac (Measure.AbsolutelyContinuous.mk h)
  obtain ⟨A, hA, hνA, hμA⟩ := hex
  obtain ⟨E, he, hF, hG, hμE, hνE, _⟩ := invariant_envelope hfg μ ν hf hg hfν hgν A hA
  have h : μ Eᶜ = 0 :=
    (hjoint E he hF hG).resolve_left fun hzero ↦ hμA (le_antisymm (hμE.trans_eq hzero) bot_le)
  exact Or.inr (Measure.MutuallySingular.symm ⟨E, he, hνE hνA, h⟩)

/-- In the presence of a jointly ergodic invariant probability measure,
any nonsingular component forces normalized Haar measure. -/
theorem haar_or_singular (μ : Measure Circle1) [IsProbabilityMeasure μ]
    (h₂ : MeasurePreserving (mulBy 2) μ μ) (h₃ : MeasurePreserving (mulBy 3) μ μ)
    (hjoint : ∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A →
      mulBy 3 ⁻¹' A = A → μ A = 0 ∨ μ Aᶜ = 0) :
    μ = volume ∨ μ ⟂ₘ volume := by
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  let : IsProbabilityMeasure (volume : Measure Circle1) :=
    ⟨by simpa only [ENNReal.ofReal_one] using AddCircle.measure_univ (1 : ℝ)⟩
  have e₂ : Ergodic (mulBy 2) (volume : Measure Circle1) := AddCircle.ergodic_nsmul (by decide)
  have e₃ : Ergodic (mulBy 3) (volume : Measure Circle1) := AddCircle.ergodic_nsmul (by decide)
  have hcomm : Function.Commute (mulBy 2) (mulBy 3) := fun x ↦ by
    simp only [mulBy, smul_smul]
    rfl
  rcases ac_or_singular hcomm μ volume h₂ h₃ e₂.toMeasurePreserving e₃.toMeasurePreserving hjoint with
    hac | hsing
  · exact Or.inl (e₂.eq_of_absolutelyContinuous h₂ hac)
  · exact Or.inr hsing

/-- The singular atomless case when at least one map is individually ergodic. -/
def H1 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    (Ergodic (mulBy 2) μ ∨ Ergodic (mulBy 3) μ) →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume → False

/-- The singular atomless case when only the joint action is ergodic. -/
def H2 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    (∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → mulBy 3 ⁻¹' A = A →
      μ A = 0 ∨ μ Aᶜ = 0) →
    ¬ Ergodic (mulBy 2) μ → ¬ Ergodic (mulBy 3) μ →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume → False

theorem main : H1 → H2 → OMA.R_wp_furstenberg_R1.H2 := by
  intro individual joint μ hμ h₂ h₃ hjoint hatomless
  let : IsProbabilityMeasure μ := hμ
  rcases haar_or_singular μ h₂ h₃ hjoint with heq | hs
  · exact heq
  classical
  by_cases h : Ergodic (mulBy 2) μ ∨ Ergodic (mulBy 3) μ
  · exact False.elim (individual μ hμ h₂ h₃ h hatomless hs)
  · exact False.elim (joint μ hμ h₂ h₃ hjoint (fun h₂' ↦ h (Or.inl h₂'))
      (fun h₃' ↦ h (Or.inr h₃')) hatomless hs)

end OMA.R_wp_furstenberg_R1_H2_R1
