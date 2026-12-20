import OMAStatements.S_mo_341794

open OMA.S_mo_341794
open Set
open scoped ComplexConjugate

namespace OMA.P_mo_341794

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

lemma mirrorChart_twice (e : Chart X) : mirrorChart (mirrorChart e) = e := by
  apply OpenPartialHomeomorph.ext
  · intro x
    change conj (conj (e x)) = e x
    simp
  · intro z
    change e.symm (conj (conj z)) = e.symm z
    simp
  · rfl

lemma mirrorCharts_twice (A : Set (Chart X)) : mirrorCharts (mirrorCharts A) = A := by
  ext d
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    simpa only [mirrorChart_twice] using he
  · intro hd
    exact ⟨mirrorChart d, ⟨d, hd, rfl⟩, mirrorChart_twice d⟩

noncomputable def mirrorAtlas (A : ComplexAtlas X) : ComplexAtlas X where
  charts := mirrorCharts A.charts
  covers x := by
    obtain ⟨e, he, hx⟩ := A.covers x
    exact ⟨mirrorChart e, ⟨e, he, rfl⟩, hx⟩
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨d, hd, rfl⟩ z hz
    change DifferentiableAt ℂ (conj ∘ coord e d id ∘ conj) z
    apply differentiableAt_conj_conj_iff.mpr
    exact A.compatible e he d hd (conj z) hz

noncomputable def pullChart (g : Y ≃ₜ X) (e : Chart X) : Chart Y :=
  g.transOpenPartialHomeomorph e

noncomputable def pullAtlas (g : Y ≃ₜ X) (A : ComplexAtlas X) : ComplexAtlas Y where
  charts := pullChart g '' A.charts
  covers y := by
    obtain ⟨e, he, hy⟩ := A.covers (g y)
    exact ⟨pullChart g e, ⟨e, he, rfl⟩, hy⟩
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨d, hd, rfl⟩ z hz
    change z ∈ e.target ∧ g (g.symm (e.symm z)) ∈ d.source at hz
    change DifferentiableAt ℂ (fun w => d (g (g.symm (e.symm w)))) z
    simp only [Homeomorph.apply_symm_apply] at hz ⊢
    exact A.compatible e he d hd z hz

lemma biholomorphic_pullAtlas (g : Y ≃ₜ X) (A : ComplexAtlas X) :
    Biholomorphic A (pullAtlas g A) g.symm := by
  constructor
  · rintro e he _ ⟨d, hd, rfl⟩ z hz
    change z ∈ e.target ∧ g (g.symm (e.symm z)) ∈ d.source at hz
    change DifferentiableAt ℂ (fun w => d (g (g.symm (e.symm w)))) z
    simp only [Homeomorph.apply_symm_apply] at hz ⊢
    exact A.compatible e he d hd z hz
  · rintro _ ⟨e, he, rfl⟩ d hd z hz
    change z ∈ e.target ∧ g (g.symm (e.symm z)) ∈ d.source at hz
    change DifferentiableAt ℂ (fun w => d (g (g.symm (e.symm w)))) z
    simp only [Homeomorph.apply_symm_apply] at hz ⊢
    exact A.compatible e he d hd z hz

lemma realizes_pullAtlas
    (g : Y ≃ₜ X) (B : ComplexAtlas Y) (A : ComplexAtlas X)
    (m : BeltramiDifferential B.charts)
    (hg : SolvesInCharts B.charts A.charts g m) :
    Realizes B (pullAtlas g A) m := by
  rintro e he _ ⟨d, hd, rfl⟩
  exact hg e he d hd

end OMA.P_mo_341794

open OMA.P_mo_341794

theorem OMA.solution : type_of% @OMA.S_mo_341794.main := by
  intro S T _ _ _ _ _ _ _ _ A B f hf
  obtain ⟨m, hm⟩ := hf
  refine ⟨mirrorAtlas B, pullAtlas f.symm A, m, ?_, ?_, f, Homeomorph.refl T, ?_, ?_, ?_⟩
  · exact (mirrorCharts_twice B.charts).symm
  · exact realizes_pullAtlas f.symm (mirrorAtlas B) A m hm
  · exact biholomorphic_pullAtlas f.symm A
  · exact ⟨B.compatible, B.compatible⟩
  · have heq :
        (⟨(f.symm.trans f).trans (Homeomorph.refl T),
          ((f.symm.trans f).trans (Homeomorph.refl T)).continuous⟩ : C(T, T)) =
          ContinuousMap.id T := by
      ext t
      change f (f.symm t) = t
      exact f.apply_symm_apply t
    rw [heq]
