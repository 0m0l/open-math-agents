import OMAStatements.S_mo_201313
open OMA.S_mo_201313 TopologicalSpace Set

private theorem edgeOpen : OpenGraph Code Edge := by
  refine ⟨?_, fun x h => h.1 rfl, ?_⟩
  · have side (n : ℕ) : IsOpen {p : Code × Code |
        (p.1 n).1 = true ∧ (p.2 n).2.1 = true} := by
      exact ((isOpen_discrete ({true} : Set Bool)).preimage
        ((continuous_apply n).comp (continuous_fst : Continuous (Prod.fst : Code × Code → Code))).fst).inter
        ((isOpen_discrete ({true} : Set Bool)).preimage
          ((continuous_apply n).comp (continuous_snd : Continuous (Prod.snd : Code × Code → Code))).snd.fst)
    unfold Edge
    simp only [ofPred_and, ofPred_exists, ofPred_or]
    apply (isOpen_ne_fun continuous_fst continuous_snd).inter
    apply isOpen_iUnion
    intro n
    exact (side n).union ((side n).preimage (continuous_snd.prodMk continuous_fst))
  · rintro x y ⟨hne,n,h⟩
    exact ⟨hne.symm,n,h.symm⟩

private theorem represent (X : Type) [TopologicalSpace X] [T1Space X]
    [SecondCountableTopology X] (R : X → X → Prop) (h : OpenGraph X R) :
    ∃ f : X → Code, Function.Injective f ∧ ∀ x y, Edge (f x) (f y) ↔ R x y := by
  classical
  cases isEmpty_or_nonempty X with
  | inl hX => exact ⟨isEmptyElim, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  | inr hX =>
    let B := countableBasis X
    have hb := isBasis_countableBasis X
    have : Countable ↥B := (countable_countableBasis X).to_subtype
    obtain ⟨U,hU,_⟩ := hb.exists_subset_of_mem_open (mem_univ hX.some) isOpen_univ
    have : Nonempty ↥B := ⟨⟨U,hU⟩⟩
    obtain ⟨e,he⟩ := exists_surjective_nat (↥B × ↥B)
    let L := fun n => (e n).1.val
    let M := fun n => (e n).2.val
    let ok := fun n => L n ×ˢ M n ⊆ {p : X × X | R p.1 p.2}
    let f : X → Code := fun x n =>
      (decide (x ∈ L n ∧ ok n), decide (x ∈ M n), decide (x ∈ L n))
    have inj : Function.Injective f := by
      intro x y eq
      by_contra ne
      obtain ⟨W,hw,hx,sub⟩ := hb.exists_subset_of_mem_open
        (show x ∈ ({y} : Set X)ᶜ from ne) isOpen_compl_singleton
      obtain ⟨n,hn⟩ := he (⟨W,hw⟩,⟨W,hw⟩)
      have z := congrArg (fun a : Code => (a n).2.2) eq
      have hy : y ∈ W := by simpa [f,L,hn,hx] using z
      exact sub hy rfl
    refine ⟨f,inj,fun x y => ⟨?_,?_⟩⟩
    · rintro ⟨_,n,hn⟩
      simp only [f,decide_eq_true_eq] at hn
      rcases hn with ⟨⟨hx,g⟩,hy⟩ | ⟨⟨hy,g⟩,hx⟩
      · exact g (show (x,y) ∈ L n ×ˢ M n from ⟨hx,hy⟩)
      · exact h.2.2 y x (g (show (y,x) ∈ L n ×ˢ M n from ⟨hy,hx⟩))
    · intro r
      obtain ⟨_,⟨P,hp,Q,hq,rfl⟩,mem,sub⟩ :=
        (hb.prod hb).exists_subset_of_mem_open (a := (x,y)) r h.1
      obtain ⟨n,hn⟩ := he (⟨P,hp⟩,⟨Q,hq⟩)
      refine ⟨fun eq => h.2.1 y (inj eq ▸ r),n,Or.inl ?_⟩
      simpa only [f,decide_eq_true_eq,ok,L,M,hn] using
        (show (x ∈ P ∧ P ×ˢ Q ⊆ {p : X × X | R p.1 p.2}) ∧ y ∈ Q from
          ⟨⟨mem.1,sub⟩,mem.2⟩)

theorem OMA.solution : type_of% @OMA.S_mo_201313.main := by
  have : MetrizableSpace Code := metrizableSpace_of_t3_secondCountable Code
  refine ⟨edgeOpen,represent,fun I => ⟨?_,fun h => h Code Edge edgeOpen⟩⟩
  intro h X _ _ _ R hr f hf
  obtain ⟨e,he,eq⟩ := represent X R hr
  obtain ⟨g,hg,c,hc⟩ := h (e ∘ f) (he.comp hf)
  exact ⟨g,hg,c,fun i j ne => (eq _ _).symm.trans (hc i j ne)⟩
