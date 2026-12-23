import OMAStatements.S_mo_467837

open OMA.S_mo_467837 CategoryTheory

namespace OMA.P_mo_467837

universe u

variable {R : Type u} [Ring R]

lemma unimodular_sublist {s t : List (Vec R)} (hst : s.Sublist t)
    (ht : Unimodular t) : Unimodular s := by
  refine ⟨ht.1.sublist hst, ?_⟩
  intro v hv
  obtain ⟨f, hfv, hf⟩ := ht.2 v (hst.subset hv)
  exact ⟨f, hfv, fun w hw => hf w (hst.subset hw)⟩

lemma family_chainClosed (X : Set (Vec R)) (tail : List (Vec R)) :
    ChainClosed (FrameFamily X tail) := by
  intro s hs t ht hts
  exact ⟨ht, fun v hv => hs.2.1 v (hts.subset hv),
    unimodular_sublist (hts.append_right tail) hs.2.2⟩

lemma unimodular_map (e : Vec R ≃ₗ[Rᵐᵒᵖ] Vec R) {s : List (Vec R)}
    (hs : Unimodular s) : Unimodular (s.map e) := by
  refine ⟨hs.1.map e.injective, ?_⟩
  intro y hy
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
  obtain ⟨f, hfv, hf⟩ := hs.2 v hv
  refine ⟨f.comp e.symm.toLinearMap, by simpa using hfv, ?_⟩
  intro z hz hne
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
  have hwv : w ≠ v := fun h => hne (congrArg e h)
  simpa using hf w hw hwv

lemma family_map (e : Vec R ≃ₗ[Rᵐᵒᵖ] Vec R) {X Y : Set (Vec R)}
    (hXY : ∀ v ∈ X, e v ∈ Y) {s tail : List (Vec R)} (hs : s ∈ FrameFamily X tail) :
    s.map e ∈ FrameFamily Y (tail.map e) := by
  refine ⟨by simpa using hs.1, ?_, ?_⟩
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact hXY v (hs.2.1 v hv)
  · rw [← List.map_append]
    exact unimodular_map e hs.2.2

noncomputable def frameIso (e : Vec R ≃ₗ[Rᵐᵒᵖ] Vec R) {X Y : Set (Vec R)}
    (hXY : ∀ v, e v ∈ Y ↔ v ∈ X) (tail : List (Vec R)) :
    FramePoset X tail ≃o FramePoset Y (tail.map e) := by
  have hYX (v : Vec R) (hv : v ∈ Y) : e.symm v ∈ X :=
    (hXY _).mp (by simpa using hv)
  refine
    { toFun := fun s => ⟨s.val.map e, family_map e (fun v hv => (hXY v).mpr hv) s.property⟩
      invFun := fun s => ⟨s.val.map e.symm, ?_⟩
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }
  · simpa [List.map_map, Function.comp_def] using family_map e.symm hYX s.property
  · intro s
    apply Subtype.ext
    simp [List.map_map, Function.comp_def]
  · intro s
    apply Subtype.ext
    simp [List.map_map, Function.comp_def]
  · intro s t
    change (s.val.map e).Sublist (t.val.map e) ↔ s.val.Sublist t.val
    refine ⟨fun h => ?_, fun h => h.map e⟩
    simpa [List.map_map, Function.comp_def] using h.map e.symm

noncomputable def swapCoordinates (R : Type u) [Ring R] (n : ℕ) : Vec R ≃ₗ[Rᵐᵒᵖ] Vec R :=
  Finsupp.domLCongr (Equiv.swap n (n + 1))

lemma swapCoordinates_apply (n : ℕ) (v : Vec R) (i : ℕ) :
    swapCoordinates R n v i = v (Equiv.swap n (n + 1) i) := by
  change Finsupp.equivMapDomain (Equiv.swap n (n + 1)) v i = _
  simp only [Finsupp.equivMapDomain_apply, Equiv.symm_swap]

lemma swap_mem_doubleSlice (n : ℕ) (δ : Rᵐᵒᵖ) (v : Vec R) :
    swapCoordinates R n v ∈ doubleSlice n δ ↔ v ∈ cut n δ := by
  change (_ = δ ∧ (_ = 0 ∨ _ = 1) ∧ ∀ i, n + 1 < i → _ = 0) ↔
    ((v (n + 1) = δ ∧ ∀ i, n + 1 < i → v i = 0) ∧ (v n = 0 ∨ v n = 1))
  have h (i : ℕ) (hi : n + 1 < i) : Equiv.swap n (n + 1) i = i :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  simp (config := { contextual := true }) only
    [swapCoordinates_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, h]
  tauto

noncomputable def realizationHomeo {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : realization P ≃ₜ realization Q :=
  TopCat.homeoOfIso ((nerveFunctor ⋙ SSet.toTop).mapIso
    (Cat.isoOfEquiv (C := Cat.of P) (D := Cat.of Q) e.equivalence e.left_inv e.right_inv
      (fun x => @Subsingleton.elim _ (Preorder.subsingleton_hom (α := P) x (e.symm (e x))) _ _)
      (fun y => @Subsingleton.elim _ (Preorder.subsingleton_hom (α := Q) (e (e.symm y)) y) _ _)))

lemma connectedThrough_of_homeo {Y Z : TopCat.{u}} (e : Y ≃ₜ Z) {d : ℤ}
    (hZ : ConnectedThrough d Z) : ConnectedThrough d Y := by
  refine ⟨fun hd => (hZ.1 hd).map e.symm, ?_⟩
  intro j hj f
  let g : C(Y, Z) := ⟨e, e.continuous⟩
  let gInv : C(Z, Y) := ⟨e.symm, e.symm.continuous⟩
  have h := (hZ.2 j hj (g.comp f)).comp_right gInv
  have heq : gInv.comp (g.comp f) = f := by
    ext x
    exact e.symm_apply_apply (f x)
  rwa [heq] at h

lemma cut_connected (n : ℕ) (δ : Rᵐᵒᵖ) (tail : List (Vec R)) (d : ℤ)
    (h : ConnectedThrough d
      (realization (FramePoset (doubleSlice n δ) (tail.map (swapCoordinates R n))))) :
    ConnectedThrough d (realization (FramePoset (cut n δ) tail)) :=
  connectedThrough_of_homeo
    (realizationHomeo (frameIso (swapCoordinates R n) (swap_mem_doubleSlice n δ) tail)) h

end OMA.P_mo_467837

open OMA.P_mo_467837 in
theorem OMA.solution : type_of% @OMA.S_mo_467837.main := by
  constructor
  · intro R _ n sdim δ _ d X A B ih
    refine ⟨family_chainClosed A [], ?_, ?_⟩
    · apply cut_connected n δ []
      change ConnectedThrough d (realization (FramePoset B []))
      simpa using ih [] ⟨List.nodup_nil, by simp⟩
    · intro s _
      apply cut_connected n δ s.val
      have hs : Unimodular s.val := by
        simpa using s.property.2.2
      have hm := ih (s.val.map (swapCoordinates R n))
        (unimodular_map (swapCoordinates R n) hs)
      simpa only [List.length_map] using hm
  · intro n k
    unfold inductionSize
    simp
    omega
