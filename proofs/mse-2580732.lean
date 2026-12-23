import OMAStatements.S_mse_2580732
import Mathlib

open MeasureTheory Cardinal Set

lemma liouville_not_countable_aux : ¬ Set.Countable {x : ℝ | Liouville x} := by
  intro hc
  have h2 : (⋂ x ∈ {x : ℝ | Liouville x}, ({x}ᶜ : Set ℝ)) ∈ residual ℝ :=
    (countable_bInter_mem hc).2 fun x _ =>
      residual_of_dense_open isOpen_compl_singleton (dense_compl_singleton x)
  obtain ⟨x, hx1, hx2⟩ :=
    (dense_of_mem_residual (Filter.inter_mem eventually_residual_liouville h2)).nonempty
  simp only [mem_iInter] at hx2
  exact hx2 x hx1 rfl

lemma mk_liouville_aux : #{x : ℝ | Liouville x} = 𝔠 := by
  have hm : MeasurableSet {x : ℝ | Liouville x} := IsGδ.setOfPred_liouville.measurableSet
  have := hm.standardBorel
  have e := PolishSpace.measurableEquivNatBoolOfNotCountable (α := {x : ℝ | Liouville x})
    (by rw [countable_coe_iff]; exact liouville_not_countable_aux)
  rw [Cardinal.mk_congr e.toEquiv]
  simp

theorem OMA.solution : type_of% @OMA.S_mse_2580732.main := by
  intro M _ _ _ _ n hn hM
  obtain ⟨_, hsc, hloc⟩ := hM
  obtain ⟨U, hU, -, φ, hφ, hmeas⟩ := hloc (Classical.arbitrary M)
  let i0 : Fin n := ⟨0, hn⟩
  have hnull : (volume : Measure (Fin n → ℝ)) {x | x i0 ∈ {x : ℝ | Liouville x}} = 0 :=
    Measure.pi_eval_preimage_null (fun _ => volume) volume_setOfPred_liouville
  let c : ℝ → (Fin n → ℝ) := fun a _ => a
  have hc : Function.Injective c := fun a b h => congrFun h i0
  let F : Set {x : ℝ | Liouville x} → Set U := fun A => φ ⁻¹' (c '' (Subtype.val '' A))
  have hFinj : Function.Injective F :=
    (Set.preimage_injective.2 hφ.2).comp
      ((Set.image_injective.2 hc).comp (Set.image_injective.2 Subtype.val_injective))
  have hFm : ∀ A, MeasurableSet (F A) := by
    intro A
    apply hmeas
    apply NullMeasurableSet.of_null
    apply measure_mono_null _ hnull
    rintro _ ⟨_, ⟨a, _, rfl⟩, rfl⟩
    exact a.2
  have hb : (inferInstance : MeasurableSpace U) =
      MeasurableSpace.generateFrom (TopologicalSpace.countableBasis U) := by
    rw [BorelSpace.measurable_eq (α := U)]
    exact borel_eq_generateFrom_of_subbasis
      (TopologicalSpace.isBasis_countableBasis U).eq_generateFrom
  have hcard : #{t : Set U | MeasurableSpace.GenerateMeasurable
      (TopologicalSpace.countableBasis U) t} ≤ 𝔠 :=
    MeasurableSpace.cardinal_measurableSet_le_continuum
      ((TopologicalSpace.countable_countableBasis U).le_aleph0.trans aleph0_le_continuum)
  have hG : ∀ A, MeasurableSpace.GenerateMeasurable (TopologicalSpace.countableBasis U) (F A) := by
    intro A
    exact hb.le (F A) (hFm A)
  let G : Set {x : ℝ | Liouville x} →
      {t : Set U | MeasurableSpace.GenerateMeasurable (TopologicalSpace.countableBasis U) t} :=
    fun A => ⟨F A, hG A⟩
  have hGinj : Function.Injective G := fun A B h => hFinj (congrArg Subtype.val h)
  have h1 : #(Set {x : ℝ | Liouville x}) ≤ 𝔠 := (mk_le_of_injective hGinj).trans hcard
  rw [Cardinal.mk_set, mk_liouville_aux] at h1
  exact absurd h1 (not_le.2 (cantor 𝔠))
