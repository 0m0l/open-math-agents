import OMAStatements.S_mo_420966

open OMA.S_mo_420966
open CategoryTheory
open scoped DirectSum

theorem OMA.solution : type_of% @OMA.S_mo_420966.main := by
  classical
  intro h
  obtain ⟨L, ⟨adj⟩⟩ := h.exists_leftAdjoint
  let A : Gr := fun _ => ModuleCat.of ℚ ℚ
  let B : Bi := fun _ => ModuleCat.of ℚ ℚ
  let u : ⨁ j : ℤ, (L.obj A) (j, (0 : ℤ) - j) :=
    (adj.unit.app A 0).hom (1 : ℚ)
  obtain ⟨i, hi⟩ := Infinite.exists_notMem_finset u.support
  have hz : u i = 0 := DFinsupp.notMem_support_iff.mp hi
  let f : A ⟶ totalDegree.obj B := fun _ =>
    ModuleCat.ofHom (DirectSum.lof ℚ ℤ (fun _ => ℚ) i)
  let g := (adj.homEquiv A B).symm f
  have hg : adj.unit.app A ≫ totalDegree.map g = f := by
    exact (adj.homEquiv A B).apply_symm_apply f
  have he := congrArg (fun k : A ⟶ totalDegree.obj B => (show (⨁ j : ℤ, ℚ) from (k 0).hom (1 : ℚ)) i) hg
  change (DirectSum.lmap (fun j : ℤ => (g (j, (0 : ℤ) - j)).hom) u) i =
    (DirectSum.lof ℚ ℤ (fun _ => ℚ) i (1 : ℚ)) i at he
  rw [DirectSum.lmap_apply, hz, map_zero, DirectSum.lof_apply] at he
  exact zero_ne_one he
