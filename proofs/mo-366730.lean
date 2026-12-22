import OMAStatements.S_mo_366730
import Mathlib

namespace OMA.W3009.M366730

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_366730

noncomputable abbrev Pt : Scheme.{0} := ComplexPoint

noncomputable abbrev S2 : Scheme.{0} := ∐ (fun _ : Bool => Pt)

noncomputable abbrev pr : S2 ⟶ Pt := Sigma.desc (fun _ : Bool => 𝟙 Pt)

noncomputable abbrev ins : Pt ⟶ S2 := Sigma.ι (fun _ : Bool => Pt) true

theorem disproofAux : ¬ (type_of% @OMA.S_mo_366730.main) := by
  intro H
  have locSm : IsZariskiLocalAtSource @Smooth :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  have hi₀ : ins ≫ pr = 𝟙 Pt := by simp
  have hi : IsClosedImmersion ins := isClosedImmersion_of_comp_eq_id pr ins hi₀
  have hsing1 : singularPoints (𝟙 S2) = ∅ := by
    ext s
    simp only [singularPoints, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    show Smooth (pullback.snd (𝟙 S2) (S2.fromSpecResidueField s))
    infer_instance
  have hsing2 : singularPoints ins = ∅ := by
    ext s
    simp only [singularPoints, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    show Smooth (pullback.snd ins (S2.fromSpecResidueField s))
    infer_instance
  have hpr : Smooth pr := IsZariskiLocalAtSource.sigmaDesc (fun _ => inferInstance)
  have hpr' : Smooth (𝟙 S2 ≫ pr) := by rw [Category.id_comp]; exact hpr
  have hins' : Smooth (ins ≫ pr) := by rw [hi₀]; infer_instance
  obtain ⟨E⟩ := H S2 Pt S2 Pt pr ins (𝟙 Pt) (𝟙 S2) ins hi hi₀ ⟨inferInstance, inferInstance⟩
    ⟨inferInstance, inferInstance, hpr'⟩ ⟨inferInstance, inferInstance, hins'⟩
    ⟨Over.isoMk (asIso (pullback.snd (𝟙 S2) ins)) (by simp)⟩
    ⟨Over.isoMk (asIso (pullback.snd ins ins)) (by simp)⟩
    ⟨by rw [hsing1]; exact isClosed_empty, by rw [hsing1]; exact Set.finite_empty⟩
    (by rw [hsing1, hsing2])
    (by intro s hs; rw [hsing1] at hs; exact absurd hs (Set.notMem_empty s))
  have hw : E.hom.left ≫ ins = 𝟙 S2 := by simpa using Over.w E.hom
  have ha : (Sigma.ι (fun _ : Bool => Pt) false ≫ E.hom.left : Pt ⟶ Pt) ≫
      Sigma.ι (fun _ : Bool => Pt) true = 𝟙 Pt ≫ Sigma.ι (fun _ : Bool => Pt) false := by
    rw [Category.assoc]
    erw [hw]
    simp
  have hE : IsEmpty Pt := isEmpty_of_commSq_sigmaι_of_ne (g := fun _ : Bool => Pt) (i := true)
    (j := false) (Z := Pt) (a := (Sigma.ι (fun _ : Bool => Pt) false ≫ E.hom.left : Pt ⟶ Pt))
    (b := 𝟙 Pt) ⟨ha⟩ (by decide)
  obtain ⟨x⟩ := (inferInstance : Nonempty Pt)
  exact hE.elim x

end OMA.W3009.M366730

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366730.main) := OMA.W3009.M366730.disproofAux
