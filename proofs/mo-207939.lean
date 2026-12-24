import OMAStatements.S_mo_207939
import Mathlib

open WeierstrassCurve

namespace OMA_H_S

lemma jc {K : Type*} [Field K] (E E' : WeierstrassCurve K) [E.IsElliptic] [E'.IsElliptic]
    (h : E = E') : E.j = E'.j := by
  subst h; rfl

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_207939.main := by
  intro p _ isoQ isoQp
  classical
  have hc : Cardinal.continuum ≤ Cardinal.mk ℚ_[p] :=
    continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]
  have hinj : Cardinal.mk ℚ_[p] ≤ Cardinal.mk
      { c : Quotient isoQp // ∃ E : WeierstrassCurve ℚ_[p], E.IsElliptic ∧ ⟦E⟧ = c } := by
    refine Cardinal.mk_le_of_injective (f := fun x => ⟨⟦ofJ x⟧, ofJ x, inferInstance, rfl⟩) ?_
    intro x y h
    have h' := Quotient.exact (congrArg Subtype.val h)
    obtain ⟨C, hC⟩ := h'
    have := OMA_H_S.jc _ _ hC
    rw [variableChange_j, ofJ_j, ofJ_j] at this
    exact this.symm
  have hle := hc.trans hinj
  refine ⟨?_, ?_, hle, ?_⟩
  · have : Countable (WeierstrassCurve ℚ) := by
      have : Function.Injective (fun E : WeierstrassCurve ℚ => (E.a₁, E.a₂, E.a₃, E.a₄, E.a₆)) := by
        intro a b h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2, h3, h4, h5⟩ := h
        exact WeierstrassCurve.ext h1 h2 h3 h4 h5
      exact this.countable
    have : Countable (Quotient isoQ) := Quotient.countable
    infer_instance
  · intro h
    have := Cardinal.mk_le_aleph0_iff.mpr h
    exact absurd (hle.trans this) (not_le.mpr Cardinal.aleph0_lt_continuum)
  · have : ∃ x : ℚ_[p], x ∉ Set.range (algebraMap ℚ ℚ_[p]) := by
      by_contra hcon
      push Not at hcon
      have hs : Function.Surjective (algebraMap ℚ ℚ_[p]) := hcon
      have := Cardinal.mk_le_aleph0_iff.mpr hs.countable
      exact absurd (hc.trans this) (not_le.mpr Cardinal.aleph0_lt_continuum)
    obtain ⟨x, hx⟩ := this
    refine ⟨ofJ x, inferInstance, ?_⟩
    rintro E₀ hE ⟨C, hC⟩
    have := OMA_H_S.jc _ _ hC
    rw [variableChange_j, map_j, map_j, ofJ_j] at this
    apply hx
    refine ⟨E₀.j, ?_⟩
    apply (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).injective
    rw [← this, ← RingHom.comp_apply]
    exact RingHom.congr_fun (Subsingleton.elim _ _) _
