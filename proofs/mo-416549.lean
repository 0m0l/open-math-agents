import OMAStatements.S_mo_416549
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_416549.main := by
  intro X _ _ _ _ _
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm OnePoint.infty, fun x => ?_⟩
    have hiff : IsOpen ({x} : Set X) ↔ IsOpen ({e x} : Set (OnePoint ℕ)) := by
      rw [← e.isOpen_image, Set.image_singleton]
    have hne : x ≠ e.symm OnePoint.infty ↔ e x ≠ OnePoint.infty := by
      constructor
      · intro h h'; exact h (by rw [← h', e.symm_apply_apply])
      · intro h h'; exact h (by rw [h', e.apply_symm_apply])
    rw [hiff, hne]
    generalize e x = y
    induction y using OnePoint.rec with
    | infty =>
      simp only [ne_eq, not_true_eq_false, iff_false]
      exact not_isOpen_singleton _
    | coe n =>
      simp only [ne_eq, OnePoint.coe_ne_infty, not_false_eq_true, iff_true]
      rw [← Set.image_singleton, OnePoint.isOpen_image_coe]
      exact isOpen_discrete _
  · rintro ⟨p, hp⟩
    have hinf : ({p}ᶜ : Set X).Infinite := Set.infinite_univ.diff (Set.finite_singleton p) |>.mono
      (by intro x hx; exact hx.2)
    haveI : Infinite ({p}ᶜ : Set X) := hinf.to_subtype
    haveI : DiscreteTopology ({p}ᶜ : Set X) := by
      rw [discreteTopology_iff_isOpen_singleton]
      intro y
      have h1 : IsOpen ({y.val} : Set X) := (hp y.val).2 y.2
      have h2 : (Subtype.val ⁻¹' ({y.val} : Set X) : Set ({p}ᶜ : Set X)) = {y} := by
        ext z; simp [Subtype.ext_iff]
      rw [← h2]
      exact h1.preimage continuous_subtype_val
    obtain ⟨hd⟩ := nonempty_denumerable ({p}ᶜ : Set X)
    let g : ℕ ≃ ({p}ᶜ : Set X) := (Denumerable.eqv ({p}ᶜ : Set X)).symm
    let gh : ℕ ≃ₜ ({p}ᶜ : Set X) :=
      { g with continuous_toFun := continuous_of_discreteTopology,
               continuous_invFun := continuous_of_discreteTopology }
    let f : ℕ → X := fun n => (g n).val
    have hf : Topology.IsEmbedding f := Topology.IsEmbedding.subtypeVal.comp gh.isEmbedding
    have hy : Set.range f = {p}ᶜ := by
      ext x
      constructor
      · rintro ⟨n, rfl⟩; exact (g n).2
      · intro hx; exact ⟨g.symm ⟨x, hx⟩, by simp [f]⟩
    exact ⟨(OnePoint.equivOfIsEmbeddingOfRangeEq p f hf hy).symm⟩
