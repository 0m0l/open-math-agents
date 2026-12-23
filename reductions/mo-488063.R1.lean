import OMAStatements.S_mo_488063
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Prod

/- Credit @bigdegenenergy. -/

namespace OMA.R_mo_488063_R1

open CategoryTheory
open OMA.S_mo_488063 (diagramRelations evalWord)

/-- A weakly terminal vertex suffices for finiteness of the presented colimit. -/
def H1 : Prop :=
  ∀ (I : Type) [SmallCategory I] (F : I ⥤ GrpCat.{0})
    (t : I) (_ : ∀ i : I, Nonempty (i ⟶ t)) (_ : Finite (F.obj t)),
    Finite (PresentedGroup (diagramRelations F))

/-- The remaining word problems are those of diagrams without a weakly terminal vertex. -/
def H2 : Prop :=
  ∀ (I : Type) [SmallCategory I] [Finite I]
    (_ : ∀ i j : I, Finite (i ⟶ j)) (F : I ⥤ GrpCat.{0})
    (_ : ∀ i : I, Finite (F.obj i)) (_ : ¬ ∃ t : I, ∀ i : I, Nonempty (i ⟶ t)),
    ∃ (k : ℕ) (numbering : Fin k ≃ (Σ i : I, F.obj i)),
      ComputablePred (fun w : List (Fin k × Bool) =>
        evalWord (fun i => PresentedGroup.of (rels := diagramRelations F) (numbering i)) w =
          (1 : PresentedGroup (diagramRelations F)))

theorem weaklyTerminal_finite : H1 := by
  intro I _ F t ht hfin
  let P := PresentedGroup (diagramRelations F)
  let gen : (Σ i : I, F.obj i) → P := PresentedGroup.of
  have hmul (x y : F.obj t) : gen ⟨t, x⟩ * gen ⟨t, y⟩ = gen ⟨t, x * y⟩ := by
    have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem
      (rels := diagramRelations F) (x := FreeGroup.of ⟨t, x⟩ * FreeGroup.of ⟨t, y⟩)
      (y := FreeGroup.of ⟨t, x * y⟩) (Or.inl ⟨t, x, y, rfl⟩)
    simpa only [map_mul, PresentedGroup.of, gen] using h
  let f : F.obj t →* P :=
    { toFun := fun x => gen ⟨t, x⟩
      map_mul' := fun x y => (hmul x y).symm
      map_one' := by
        have h := hmul 1 1
        rw [one_mul] at h
        exact mul_left_cancel (h.trans (mul_one _).symm) }
  have hgen : Set.range gen ⊆ f.range := by
    rintro _ ⟨⟨i, x⟩, rfl⟩
    obtain ⟨a⟩ := ht i
    refine ⟨F.map a x, ?_⟩
    exact (PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := diagramRelations F)
      (x := FreeGroup.of ⟨i, x⟩) (y := FreeGroup.of ⟨t, F.map a x⟩)
      (Or.inr ⟨i, t, a, x, rfl⟩)).symm
  have htop : (⊤ : Subgroup P) ≤ f.range := by
    rw [← PresentedGroup.closure_range_of (diagramRelations F)]
    exact (Subgroup.closure_le _).mpr hgen
  exact Finite.of_surjective f (MonoidHom.range_eq_top.mp (top_le_iff.mp htop))

private theorem finiteGroup_wordProblem {G : Type} [Group G] [Finite G] {k : ℕ}
    (g : Fin k → G) : ComputablePred (fun w => evalWord g w = 1) := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin G
  let step : (Fin k × Bool) × Fin m → Fin m := fun p =>
    e ((if p.1.2 then g p.1.1 else (g p.1.1)⁻¹) * e.symm p.2)
  let run : List (Fin k × Bool) → Fin m := fun w =>
    w.foldr (fun b s => step (b, s)) (e 1)
  have hstep : Primrec step := Primrec.dom_finite _
  have hrun : Primrec run :=
    Primrec.list_foldr Primrec.id (Primrec.const (e 1)) (hstep.comp Primrec.snd).to₂
  have heval (w : List (Fin k × Bool)) : run w = e (evalWord g w) := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      change step (a, run w) = _
      rw [ih]
      simp [step, evalWord]
  exact (Primrec.eq.comp hrun (Primrec.const (e 1))).computablePred.of_eq fun w => by
    rw [heval, e.apply_eq_iff_eq]

theorem main : H1 → H2 → type_of% @OMA.S_mo_488063.main := by
  intro h₁ h₂ I _ _ harr F hobj
  by_cases ht : ∃ t : I, ∀ i : I, Nonempty (i ⟶ t)
  · obtain ⟨t, ht⟩ := ht
    letI := h₁ I F t ht (hobj t)
    letI (i : I) : Finite (F.obj i) := hobj i
    obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ i : I, F.obj i)
    refine ⟨k, e.symm, ?_⟩
    exact finiteGroup_wordProblem _
  · exact h₂ I harr F hobj ht

end OMA.R_mo_488063_R1
