import OMAStatements.S_mo_299134

open Set Topology OMA.S_mo_299134

private theorem principal_mem_closure_image {S : Type} [TopologicalSpace S]
    [DiscreteTopology S] (s : Set S) (y : S) :
    stoneCechUnit y ∈ closure (stoneCechUnit '' s) ↔ y ∈ s := by
  change y ∈ stoneCechUnit ⁻¹' closure (stoneCechUnit '' s) ↔ y ∈ s
  rw [← isEmbedding_stoneCechUnit.closure_eq_preimage_closure_image,
    (isClosed_discrete s).closure_eq]

theorem OMA.solution : type_of% @OMA.S_mo_299134.main := by
  constructor
  · intro h
    let : TopologicalSpace Bool := ⊥
    have : DiscreteTopology Bool := ⟨rfl⟩
    let mul (a b : Bool) : Option Bool := if b then some a else none
    have hassoc : associative mul := by
      intro a b c
      cases b <;> cases c <;> rfl
    let op := productRelation mul 1
    have hclosed : closedUnder op univ := by
      intro x hx y hy z hz
      trivial
    have had : adequate op univ := by
      intro F hF
      refine ⟨fun _ => true, mem_univ _, fun x hx => ⟨x, ?_⟩⟩
      intro i
      rfl
    have hco : cofinalDomains op univ univ := by
      intro F hF
      exact ⟨F, hF, fun _ _ hF' => hF'⟩
    have hid : twoSidedIdeal op univ univ :=
      ⟨Subset.rfl, fun _ _ _ _ _ _ => mem_univ _⟩
    have hincl := h Bool 1 mul hassoc univ univ hclosed had hco
      (fun a => mem_univ _) hid had hco
    let y : Fin 1 → Bool := fun _ => false
    have hy : stoneCechUnit y ∈ betaDomains op univ :=
      hincl ⟨y, mem_univ _, rfl⟩
    have hy' := principal_mem_closure_image (rightDomain op y) y |>.mp (hy y (mem_univ _))
    obtain ⟨z, hz⟩ := hy'
    have hz0 := hz (0 : Fin 1)
    change (none : Option Bool) = some (z 0) at hz0
    simp at hz0
  · intro S _ _ mul _ y
    constructor
    · intro hy x
      obtain ⟨z, hz⟩ := (principal_mem_closure_image _ _).mp (hy x (mem_univ _))
      simp [hz]
    · intro hy x _
      apply (principal_mem_closure_image _ _).mpr
      cases hxy : mul x y with
      | none =>
        have hnone := hy x
        simp [hxy] at hnone
      | some z => exact ⟨z, hxy⟩
