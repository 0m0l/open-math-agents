import OMAReductions.R_mo_508456_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory Set Filter

theorem OMA.solution : OMA.R_mo_508456_R1_H2_R1.H3 := by
  intro S hS hfract hhalf hpos
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let rep : AddCircle (1 : ℝ) → ℝ := fun u ↦
    (AddCircle.measurableEquivIco 1 0 u : ℝ)
  let E : Set (AddCircle (1 : ℝ)) := rep ⁻¹' S
  have measRep : Measurable rep :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable
  have hE : MeasurableSet E := measRep hS
  have repr (a : ℝ) : rep (a : AddCircle (1 : ℝ)) = Int.fract a := by
    have ha : Int.fract a ∈ Ico (0 : ℝ) (0 + 1) :=
      ⟨Int.fract_nonneg _, by simpa using Int.fract_lt_one a⟩
    rw [← AddCircle.coe_fract a]
    exact congrArg Subtype.val (AddCircle.equivIco_coe_eq ha)
  have mem (a : ℝ) : (a : AddCircle (1 : ℝ)) ∈ E ↔ a ∈ S := by
    change rep (a : AddCircle (1 : ℝ)) ∈ S ↔ a ∈ S
    rw [repr]
    exact hfract a
  let q : ℝ → AddCircle (1 : ℝ) := fun a ↦ a
  have pre : q ⁻¹' E = S := Set.ext mem
  have lift (t : ℝ) : MeasurePreserving q (volume.restrict (Ioc t (t + 1))) volume :=
    AddCircle.measurePreserving_mk 1 t
  have hpE : 0 < volume E := by
    have eq := (lift 0).measure_preimage hE.nullMeasurableSet
    rw [pre, Measure.restrict_apply hS, zero_add] at eq
    exact eq ▸ hpos
  have hinv : (fun u : AddCircle (1 : ℝ) ↦ (2 : ℕ) • u) ⁻¹' E ⊆ E := by
    intro u hu
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective u
    have heq : (2 : ℕ) • (a : AddCircle (1 : ℝ)) = ((2 * a : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← AddCircle.coe_nsmul, two_nsmul, two_mul]
    exact (mem a).2 (hhalf a ((mem (2 * a)).1 (heq ▸ hu)))
  have erg : Ergodic (fun u : AddCircle (1 : ℝ) ↦ (2 : ℕ) • u) :=
    AddCircle.ergodic_nsmul (by decide)
  have hfull : ∀ᵐ u : AddCircle (1 : ℝ) ∂volume, u ∈ E := by
    rcases erg.ae_empty_or_univ_of_preimage_ae_le hE.nullMeasurableSet
      (Filter.Eventually.of_forall hinv) with hempty | hall
    · have hz := measure_congr hempty
      simp only [measure_empty] at hz
      exact (hpE.ne' hz).elim
    · exact hall.mono fun u hu ↦ hu.mpr (mem_univ u)
  have hae (z : ℤ) : ∀ᵐ a : ℝ ∂volume.restrict (Ioc (z : ℝ) ((z : ℝ) + 1)), a ∈ S :=
    ((lift (z : ℝ)).quasiMeasurePreserving.ae hfull).mono fun a ha ↦ (mem a).1 ha
  have cover : (⋃ z : ℤ, Ioc (z : ℝ) ((z : ℝ) + 1)) = univ := by
    apply eq_univ_of_forall
    intro a
    refine mem_iUnion.mpr ⟨⌈a⌉ - 1, ?_⟩
    constructor <;> push_cast
    · linarith [Int.ceil_lt_add_one a]
    · linarith [Int.le_ceil a]
  have h := (ae_restrict_iUnion_iff (fun z : ℤ ↦ Ioc (z : ℝ) ((z : ℝ) + 1))
    (fun a ↦ a ∈ S)).2 hae
  simpa only [cover, Measure.restrict_univ] using h
