import OMAReductions.R_mo_294150_R1

-- Credit: @bigdegenenergy

open Function Set Topology

private abbrev C := AddCircle (1 : ℝ)

private abbrev lattice (n : ℕ) : AddSubgroup (Fin n → ℝ) :=
  AddSubgroup.pi univ (fun _ => AddSubgroup.zmultiples (1 : ℝ))

private abbrev moved {n : ℕ} (e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :=
  (lattice n).map e.toLinearEquiv.toAddEquiv.toAddMonoidHom

/-- Undo the linear change of coordinates and reduce each coordinate modulo one. -/
private noncomputable def torusCoords {n : ℕ}
    (e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
    ((Fin n → ℝ) ⧸ moved e) ≃ₜ (Fin n → C) := by
  let q : (Fin n → ℝ) → ((Fin n → ℝ) ⧸ moved e) := QuotientAddGroup.mk
  let c : ℝ → C := QuotientAddGroup.mk
  let g : (Fin n → ℝ) → (Fin n → C) := (Pi.map fun _ => c) ∘ e.symm
  have heq (x y : Fin n → ℝ) : q x = q y ↔ g x = g y := by
    rw [QuotientAddGroup.eq_iff_sub_mem, funext_iff]
    change x - y ∈ moved e ↔ ∀ i, c (e.symm x i) = c (e.symm y i)
    simp only [c, QuotientAddGroup.eq_iff_sub_mem]
    have hm : x - y ∈ moved e ↔ e.symm (x - y) ∈ lattice n := by
      constructor
      · rintro ⟨v, hv, hv'⟩
        change e v = x - y at hv'
        rwa [← hv', e.symm_apply_apply]
      · intro h
        exact ⟨e.symm (x - y), h, e.apply_symm_apply _⟩
    simp only [hm, AddSubgroup.mem_pi, mem_univ, true_implies, map_sub, Pi.sub_apply]
  let f : ((Fin n → ℝ) ⧸ moved e) → (Fin n → C) :=
    Quotient.lift g (fun x y h => (heq x y).mp (Quotient.sound h))
  have hcomp : f ∘ q = g := rfl
  have hq : IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk _
  have hg : Surjective g :=
    (Surjective.piMap (fun _ => QuotientAddGroup.mk_surjective)).comp e.symm.surjective
  have hf : Bijective f := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := hq.surjective a
      obtain ⟨y, rfl⟩ := hq.surjective b
      exact (heq x y).mpr hab
    · intro a
      obtain ⟨x, hx⟩ := hg a
      exact ⟨q x, hx⟩
  have hc : Continuous f := hq.continuous_iff.mpr (by
    rw [hcomp]
    exact (continuous_pi fun i => QuotientAddGroup.continuous_mk.comp (continuous_apply i)).comp
      e.symm.continuous)
  have ho : IsOpenMap f := by
    have hp : IsOpenMap (Pi.map (fun _ : Fin n => c)) :=
      IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
        (Filter.Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective)
    have hop : IsOpenMap g := hp.comp e.symm.toHomeomorph.isOpenMap
    intro U hU
    rw [← image_preimage_eq U hq.surjective, image_image]
    change IsOpen ((f ∘ q) '' q ⁻¹' U)
    rw [hcomp]
    exact hop _ (hU.preimage hq.continuous)
  exact (Equiv.ofBijective f hf).toHomeomorphOfContinuousOpen hc ho

/-- Separate one coordinate from the remaining product. -/
private noncomputable def splitCoordinate {I : Type} (j : I) :
    (I → C) ≃ₜ C × ({i : I // i ≠ j} → C) := by
  classical
  refine
    { toFun := fun a => (a j, fun i => a i.val)
      invFun := fun p i => if h : i = j then p.1 else p.2 ⟨i, h⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro a
    funext i
    by_cases h : i = j
    · subst i
      simp
    · simp [h]
  · intro p
    apply Prod.ext
    · simp
    · funext i
      simp [i.property]
  · exact (continuous_apply j).prodMk (continuous_pi fun i => continuous_apply i.val)
  · apply continuous_pi
    intro i
    by_cases h : i = j
    · simpa [h] using (continuous_fst : Continuous (Prod.fst : C × _ → C))
    · simpa [h, Function.comp_def] using
        (continuous_apply (⟨i, h⟩ : {i : I // i ≠ j})).comp continuous_snd

theorem OMA.solution : OMA.R_mo_294150_R1.H1 := by
  intro n hn Y _ ⟨base⟩ X _ ⟨e, ⟨total⟩⟩
  let j : Fin n := ⟨0, by omega⟩
  let F := {i : Fin n // i ≠ j} → C
  let E : X ≃ₜ Y × F := (total.trans (torusCoords e)).trans
    ((splitCoordinate j).trans (base.symm.prodCongr (Homeomorph.refl F)))
  let f : X → Y := fun x => (E x).1
  let a : F := fun _ => 0
  refine ⟨f, continuous_fst.comp E.continuous, ?_, F, inferInstance, ?_⟩
  · intro y
    exact ⟨E.symm (y, a), congr_arg Prod.fst (E.apply_symm_apply (y, a))⟩
  · intro y
    let t : Bundle.Trivialization F f :=
      { toOpenPartialHomeomorph := E.toOpenPartialHomeomorph
        baseSet := univ
        open_baseSet := isOpen_univ
        source_eq := by simp
        target_eq := by simp
        proj_toFun := fun _ _ => rfl }
    exact ⟨t, mem_univ y⟩
