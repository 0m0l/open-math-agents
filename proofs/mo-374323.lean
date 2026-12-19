import OMAStatements.S_mo_374323
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite Simplicial HomotopicalAlgebra
open SSet.modelCategoryQuillen
open OMA.S_mo_374323

universe v

namespace OMA.P_mo_374323

theorem liftsSimplex {B : SSet.{v}} {n : ℕ} (b : Δ[n] ⟶ B) :
    ∃ d : Δ[n] ⟶ decalage B, d ≫ decalageProjection B = b := by
  let x := SSet.yonedaEquiv b
  let y : (decalage B).obj (op ⦋n⦌) := B.σ (0 : Fin (n + 1)) x
  refine ⟨SSet.yonedaEquiv.symm y, ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  change (B.σ (0 : Fin (n + 1)) ≫ B.δ (0 : Fin (n + 2))) x = x
  rw [SimplicialObject.δ_comp_σ_self' B
    (show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl)]
  rfl

end OMA.P_mo_374323

open OMA.P_mo_374323

theorem OMA.solution : type_of% @OMA.S_mo_374323.main := by
  intro X B F f _ hF ⟨e, he⟩
  haveI : SSet.KanComplex F := hF
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro U V j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  constructor
  intro a b sq
  let π := decalageProjection B
  change e.hom ≫ pullback.fst π f = prod.fst at he
  obtain ⟨d, hd⟩ := liftsSimplex b
  change d ≫ π = b at hd
  have ht : ((SSet.horn (n + 1) i).ι ≫ d) ≫ π = a ≫ f := by
    rw [Category.assoc, hd, sq.w]
  let t := pullback.lift ((SSet.horn (n + 1) i).ι ≫ d) a ht
  obtain ⟨c, hc⟩ := SSet.KanComplex.hornFilling (t ≫ e.inv ≫ prod.snd)
  let l := prod.lift d c ≫ e.hom
  have hleft : (SSet.horn (n + 1) i).ι ≫ l = t := by
    apply (cancel_mono e.inv).1
    apply prod.hom_ext
    · simp only [l, Category.assoc, Iso.hom_inv_id_assoc, prod.lift_fst]
      rw [← he, Iso.inv_hom_id_assoc]
      exact (pullback.lift_fst _ _ ht).symm
    · simpa only [l, Category.assoc, Iso.hom_inv_id_assoc, prod.lift_snd] using hc.symm
  have hbase : l ≫ pullback.fst π f = d := by
    simp only [l, Category.assoc, he, prod.lift_fst]
  exact CommSq.HasLift.mk'
    { l := l ≫ pullback.snd π f
      fac_left := by
        rw [← Category.assoc, hleft]
        exact pullback.lift_snd _ _ ht
      fac_right := by
        rw [Category.assoc, ← pullback.condition, ← Category.assoc, hbase, hd] }

