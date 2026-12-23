import OMAStatements.S_mo_334783

namespace OMA.P_mo_334783

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_334783

lemma fiberMap_ι {X Y T : Scheme} (b : Y ⟶ X) (p : X ⟶ T) (t : T) :
    fiberMap b p t ≫ p.fiberι t = (b ≫ p).fiberι t ≫ b := by
  exact pullback.lift_fst _ _ _

lemma fiberMap_residue {X Y T : Scheme} (b : Y ⟶ X) (p : X ⟶ T) (t : T) :
    fiberMap b p t ≫ p.fiberToSpecResidueField t =
      (b ≫ p).fiberToSpecResidueField t := by
  exact pullback.lift_snd _ _ _

lemma fiber_criterion {X Y T : Scheme} (I : X.IdealSheafData) (b : Y ⟶ X)
    (hb : IsBlowup I b) (p : X ⟶ T) (t : T) :
    IsEffectiveCartier ((I.comap b).comap ((b ≫ p).fiberι t)) ↔
      IsBlowup (I.comap (p.fiberι t)) (fiberMap b p t) := by
  have hI : (I.comap (p.fiberι t)).comap (fiberMap b p t) =
      (I.comap b).comap ((b ≫ p).fiberι t) := by
    rw [← Scheme.IdealSheafData.comap_comp, fiberMap_ι, Scheme.IdealSheafData.comap_comp]
  constructor
  · intro hE
    refine ⟨hI.symm ▸ hE, ?_⟩
    intro W g hg
    rw [← Scheme.IdealSheafData.comap_comp] at hg
    obtain ⟨l, hl, unique⟩ := hb.2 W (g ≫ p.fiberι t) hg
    have comm : l ≫ (b ≫ p) = (g ≫ p.fiberToSpecResidueField t) ≫ T.fromSpecResidueField t := by
      rw [← Category.assoc, hl, Category.assoc, Scheme.Hom.fiber_fac, Category.assoc]
    let lift : W ⟶ (b ≫ p).fiber t :=
      pullback.lift l (g ≫ p.fiberToSpecResidueField t) comm
    have lift_ι : lift ≫ (b ≫ p).fiberι t = l := pullback.lift_fst _ _ _
    have lift_residue : lift ≫ (b ≫ p).fiberToSpecResidueField t =
        g ≫ p.fiberToSpecResidueField t := pullback.lift_snd _ _ _
    refine ⟨lift, ?_, ?_⟩
    · refine pullback.hom_ext ?_ ?_
      · change (lift ≫ fiberMap b p t) ≫ p.fiberι t = g ≫ p.fiberι t
        rw [Category.assoc, fiberMap_ι, ← Category.assoc, lift_ι, hl]
      · change (lift ≫ fiberMap b p t) ≫ p.fiberToSpecResidueField t =
          g ≫ p.fiberToSpecResidueField t
        rw [Category.assoc, fiberMap_residue, lift_residue]
    · intro m hm
      refine pullback.hom_ext ?_ ?_
      · change m ≫ (b ≫ p).fiberι t = lift ≫ (b ≫ p).fiberι t
        rw [lift_ι]
        apply unique
        rw [Category.assoc, ← fiberMap_ι, ← Category.assoc, hm]
      · change m ≫ (b ≫ p).fiberToSpecResidueField t =
          lift ≫ (b ≫ p).fiberToSpecResidueField t
        rw [lift_residue, ← fiberMap_residue, ← Category.assoc, hm]
  · intro h
    exact hI ▸ h.1

end OMA.P_mo_334783

theorem OMA.solution : type_of% @OMA.S_mo_334783.main := by
  intro T s hs n I hflat hcodim Y b hb
  dsimp only
  constructor
  · intro h t
    exact (OMA.P_mo_334783.fiber_criterion I b hb _ t).mp (h t)
  · intro h t
    exact (OMA.P_mo_334783.fiber_criterion I b hb _ t).mpr (h t)
