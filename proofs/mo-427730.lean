import OMAStatements.S_mo_427730

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

namespace OMA.S_mo_427730

private theorem retractClosed {P : Type} [PartialOrder P] (W : MorphismProperty P) :
    W.IsStableUnderRetracts where
  of_retract {X Y Z T} {f g} h hg := by
    have hx : X = Z := le_antisymm (leOfHom h.i.left) (leOfHom h.r.left)
    have hy : Y = T := le_antisymm (leOfHom h.i.right) (leOfHom h.r.right)
    subst Z
    subst T
    rwa [Subsingleton.elim f g]

private theorem orderHasFiniteLimits (P : Type) [CompleteLattice P] : HasFiniteLimits P where
  out J _ _ := ⟨fun F => by
    let c : Cone F :=
      { pt := ⨅ j, F.obj j
        π := { app := fun j => homOfLE (iInf_le F.obj j)
               naturality := fun _ _ _ => Subsingleton.elim _ _ } }
    exact ⟨⟨c,
      { lift := fun s => homOfLE (le_iInf fun j => leOfHom (s.π.app j))
        fac := fun _ _ => Subsingleton.elim _ _
        uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩⟩⟩

private theorem orderHasFiniteColimits (P : Type) [CompleteLattice P] : HasFiniteColimits P where
  out J _ _ := ⟨fun F => by
    let c : Cocone F :=
      { pt := ⨆ j, F.obj j
        ι := { app := fun j => homOfLE (le_iSup F.obj j)
               naturality := fun _ _ _ => Subsingleton.elim _ _ } }
    exact ⟨⟨c,
      { desc := fun s => homOfLE (iSup_le fun j => leOfHom (s.ι.app j))
        fac := fun _ _ => Subsingleton.elim _ _
        uniq := fun _ _ _ => Subsingleton.elim _ _ }⟩⟩⟩

private theorem liftInOrder {P : Type} [Preorder P] {A B X Y : P}
    (i : A ⟶ B) (p : X ⟶ Y)
    (diagonal : A ≤ X → B ≤ Y → B ≤ X) : HasLiftingProperty i p :=
  ⟨fun {f g} _sq => CommSq.HasLift.mk'
    { l := homOfLE (diagonal (leOfHom f) (leOfHom g))
      fac_left := Subsingleton.elim _ _
      fac_right := Subsingleton.elim _ _ }⟩

-- The fibers of the classifier give the weak equivalences. All arrows are fibrations.
private def orderModel (P : Type) [CompleteLattice P] {β : Type} (q : P → β)
    (diagonal : ∀ {A B X Y : P}, A ≤ B → A ≤ X → X ≤ Y → B ≤ Y →
      (q A = q B → A = B) → q X = q Y → B ≤ X) : ModelCategory P where
  categoryWithFibrations := ⟨fun _ _ _ => True⟩
  categoryWithCofibrations := ⟨fun X Y _ => q X = q Y → X = Y⟩
  categoryWithWeakEquivalences := ⟨fun X Y _ => q X = q Y⟩
  cm1a := orderHasFiniteLimits P
  cm1b := orderHasFiniteColimits P
  cm2 :=
    { comp_mem := fun _ _ h₁ h₂ => h₁.trans h₂
      of_postcomp := fun _ _ h₂ h₁₂ => h₁₂.trans h₂.symm
      of_precomp := fun _ _ h₁ h₁₂ => h₁.symm.trans h₁₂ }
  cm3a := retractClosed _
  cm3b := retractClosed _
  cm3c := retractClosed _
  cm4a i p hi hw _ := by
    have h := hi.mem hw.mem
    exact liftInOrder i p (fun hf _ => h ▸ hf)
  cm4b i p hi _ hw :=
    liftInOrder i p (fun hf hg => diagonal (leOfHom i) hf (leOfHom p) hg hi.mem hw.mem)
  cm5a := ⟨fun {X Y} f => ⟨
    { Z := X
      i := 𝟙 X
      p := f
      hi := ⟨fun _ => rfl, rfl⟩
      hp := trivial }⟩⟩
  cm5b := ⟨fun {X Y} f => by
    by_cases h : q X = q Y
    · exact ⟨{ Z := X, i := 𝟙 X, p := f, hi := fun _ => rfl, hp := ⟨trivial, h⟩ }⟩
    · exact ⟨{ Z := Y, i := f, p := 𝟙 Y, hi := fun h' => (h h').elim, hp := ⟨trivial, rfl⟩ }⟩⟩

noncomputable local instance (n : ℕ) [NeZero n] : CompleteLattice (Fin n) :=
  Fintype.toCompleteLattice (Fin n)

private def weakClass (x : Fin 3) : ℕ := x.val / 2

private noncomputable def sourceModel : ModelCategory (Fin 3) :=
  orderModel (Fin 3) weakClass (by
    intro A B X Y hAB hAX hXY hBY hC hW
    simp only [Fin.le_def, Fin.ext_iff, weakClass] at *
    by_contra h
    have hA := A.isLt
    have hB := B.isLt
    have hX := X.isLt
    have hY := Y.isLt
    have hEq : (A : ℕ) / 2 = (B : ℕ) / 2 := by omega
    have := hC hEq
    omega)

private noncomputable def targetModel : ModelCategory (Fin 2) :=
  orderModel (Fin 2) id (by
    intro A B X Y _ _ _ hBY _ hW
    change X = Y at hW
    exact hW.symm ▸ hBY)

private def roundUp (x : Fin 3) : Fin 2 := if x = 0 then 0 else 1

private def includeEndpoint (y : Fin 2) : Fin 3 := if y = 0 then 0 else 2

private theorem roundUp_le_iff (x : Fin 3) (y : Fin 2) :
    roundUp x ≤ y ↔ x ≤ includeEndpoint y := by
  fin_cases x <;> fin_cases y <;> decide

private theorem roundUp_mono : Monotone roundUp := by
  intro x y h
  exact (roundUp_le_iff x (roundUp y)).mpr (h.trans ((roundUp_le_iff y (roundUp y)).mp le_rfl))

private theorem includeEndpoint_le_iff (x y : Fin 2) :
    includeEndpoint x ≤ includeEndpoint y ↔ x ≤ y := by
  fin_cases x <;> fin_cases y <;> decide

private def leftFunctor : Fin 3 ⥤ Fin 2 := roundUp_mono.functor

private theorem inclusion_mono : Monotone includeEndpoint :=
  fun {x y} h => (includeEndpoint_le_iff x y).mpr h

private def rightFunctor : Fin 2 ⥤ Fin 3 := inclusion_mono.functor

private def roundingAdjunction : leftFunctor ⊣ rightFunctor :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun f => homOfLE ((roundUp_le_iff X Y).mp (leOfHom f))
          invFun := fun f => homOfLE ((roundUp_le_iff X Y).mpr (leOfHom f))
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

private def inclusionFullyFaithful : rightFunctor.FullyFaithful where
  preimage {X Y} f := homOfLE ((includeEndpoint_le_iff X Y).mp (leOfHom f))
  map_preimage _ := Subsingleton.elim _ _
  preimage_map _ := Subsingleton.elim _ _

end OMA.S_mo_427730

open OMA.S_mo_427730

theorem OMA.solution : type_of% @OMA.S_mo_427730.main := by
  refine ⟨Fin 3, Fin 2, Preorder.smallCategory _, Preorder.smallCategory _, sourceModel, targetModel,
    leftFunctor, rightFunctor, ⟨roundingAdjunction⟩, ⟨inclusionFullyFaithful⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y f _
    exact id
  · intro X Y f hf
    change (weakClass X = weakClass Y → X = Y) ∧ weakClass X = weakClass Y at hf
    have hXY := hf.1 hf.2
    exact ⟨id, congrArg roundUp hXY⟩
  · intro X Y f _
    change weakClass (includeEndpoint X) = weakClass (includeEndpoint Y) →
      includeEndpoint X = includeEndpoint Y
    fin_cases X <;> fin_cases Y <;> decide
  · intro X Y f _
    trivial
  · intro X Y f h
    change X = Y at h
    exact congrArg (weakClass ∘ includeEndpoint) h
  · let _ : ModelCategory (Fin 3) := sourceModel
    refine ⟨0, 1, homOfLE (show (0 : Fin 3) ≤ 1 by decide), ?_, ?_, ?_⟩
    · have h : (⊥_ (Fin 3)) = 0 :=
        le_antisymm (leOfHom (initial.to 0)) (Fin.zero_le _)
      change Cofibration (initial.to (0 : Fin 3))
      exact Cofibration.mk (fun _ => h)
    · change True ∧ weakClass 0 = weakClass 1
      exact ⟨trivial, by decide⟩
    · change roundUp 0 ≠ roundUp 1
      decide
