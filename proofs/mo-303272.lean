import OMAStatements.S_mo_303272
import Mathlib

/-!
The functor sends a multigraph to its Laplacian lattice and a cover `f : G ⟶ H` to the
pullback `x ↦ x ∘ f`. The pullback preserves the lattice: `L_G (y ∘ f) = (L_H y) ∘ f`,
because covers preserve valences and are bijective on neighbor sets. The equivalences
are identities, so the required equation holds by definition.
-/

open CategoryTheory OMA.S_mo_303272 in
theorem OMA.solution : type_of% @OMA.S_mo_303272.main := by
  have hadj : ∀ (K : Multigraph) (u : Fin K.n → ℤ) (w : Fin K.n),
      (adjacency K).mulVec u w
        = ∑ t ∈ Finset.univ.filter (fun t => 0 < K.multiplicity w t), u t := by
    intro K u w
    rw [Finset.sum_filter]
    simp only [Matrix.mulVec, dotProduct, adjacency, Matrix.of_apply, ite_mul, one_mul,
      zero_mul]
  have key : ∀ (G H : Multigraph) (f : Cover G H) (y : Fin H.n → ℤ),
      (laplacian G).mulVec (y ∘ f.1) = ((laplacian H).mulVec y) ∘ f.1 := by
    intro G H f y
    funext v
    simp only [laplacian, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal,
      Function.comp_apply, hadj]
    rw [(f.2 v).1]
    congr 1
    apply Finset.sum_nbij f.1
    · intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (f.2 v).2.mapsTo (Finset.mem_filter.mp hw).2⟩
    · intro a ha b hb hab
      exact (f.2 v).2.injOn (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab
    · intro u hu
      obtain ⟨w, hw, hwu⟩ := (f.2 v).2.surjOn (Finset.mem_filter.mp hu).2
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, hwu⟩
    · intro w _
      rfl
  have hmem : ∀ (G H : Multigraph) (f : Cover G H) (x : Fin H.n → ℤ),
      x ∈ lattice H → x ∘ f.1 ∈ lattice G := by
    intro G H f x hx
    obtain ⟨y, hy⟩ := hx
    refine ⟨y ∘ f.1, ?_⟩
    rw [Matrix.mulVecLin_apply, key, ← hy, Matrix.mulVecLin_apply]
  let pull : ∀ (G H : Multigraph), Cover G H → (lattice H →+ lattice G) :=
    fun G H f =>
      { toFun := fun x => ⟨x.1 ∘ f.1, hmem G H f x.1 x.2⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  refine ⟨{ obj := fun G => AddCommGrpCat.of (ULift (lattice G.unop))
            map := fun {G H} f => AddCommGrpCat.ofHom (AddEquiv.ulift.symm.toAddMonoidHom.comp
              ((pull H.unop G.unop f.unop).comp AddEquiv.ulift.toAddMonoidHom))
            map_id := fun _ => rfl
            map_comp := fun _ _ => rfl },
    fun _ => AddEquiv.ulift, fun _ _ _ _ => rfl⟩
