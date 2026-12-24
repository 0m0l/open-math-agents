import OMAStatements.S_mo_426738

open CategoryTheory CategoryTheory.Limits CategoryTheory.ConcreteCategory HomotopicalAlgebra

namespace OMA.S_mo_426738

lemma oma_extend {X A B : SSet} (hX : SSet.modelCategoryQuillen.I.rlp (terminal.from X))
    (i : A ⟶ B) [Mono i] (a : A ⟶ X) : ∃ b : B ⟶ X, i ≫ b = a := by
  rw [← SSet.rlp_monomorphisms] at hX
  have : HasLiftingProperty i (terminal.from X) := hX i (inferInstance : Mono i)
  have sq : CommSq a i (terminal.from X) (terminal.from B) := ⟨by simp⟩
  exact ⟨sq.lift, sq.fac_left⟩

lemma oma_point {X : SSet} (hX : SSet.modelCategoryQuillen.I.rlp (terminal.from X)) :
    Nonempty ((⊤_ SSet) ⟶ X) := by
  obtain ⟨b, _⟩ := oma_extend hX (initial.to (⊤_ SSet)) (initial.to X)
  exact ⟨b⟩

def oma_cofree (d : SimplexCategoryᵒᵖ) : SSet where
  obj j := (j ⟶ d) → Bool
  map f := TypeCat.ofHom (fun a g => a (f ≫ g))
  map_id _ := by ext a g; simp
  map_comp _ _ := by ext a g; simp [Category.assoc]

def oma_label {X : SSet} (d : SimplexCategoryᵒᵖ) (l : X.obj d → Bool) : X ⟶ oma_cofree d where
  app j := TypeCat.ofHom (fun x g => l (X.map g x))
  naturality _ _ f := by
    ext x
    funext g
    change l (X.map g (X.map f x)) = l (X.map (f ≫ g) x)
    simp

lemma oma_label_r (d : SimplexCategoryᵒᵖ) :
    SSet.modelCategoryQuillen.I.rlp (terminal.from (oma_cofree d)) := by
  rw [← SSet.rlp_monomorphisms]
  intro A B i hi
  have : Mono i := hi
  constructor
  intro a b sq
  have hi' : Function.Injective (i.app d) := (mono_iff_injective _).mp
    (inferInstanceAs (Mono ((SSet.evaluation.obj d).map i)))
  let l : A.obj d → Bool := fun x => a.app d x (𝟙 d)
  let m := Function.extend (i.app d) l (fun _ => false)
  refine ⟨⟨oma_label d m, ?_, Subsingleton.elim _ _⟩⟩
  ext j x
  funext g
  have eq := congr_hom (i.naturality g) x
  change i.app d (A.map g x) = B.map g (i.app j x) at eq
  change m (B.map g (i.app j x)) = a.app j x g
  rw [← eq]
  have h := congrFun (congr_hom (a.naturality g) x) (𝟙 d)
  change l (A.map g x) = a.app j x (g ≫ 𝟙 d) at h
  simpa only [m, (hi'.factorsThrough l).extend_apply, Category.comp_id] using h

section
variable [ModelCategory SSet]

lemma oma_triv_mono (hf : ∀ X : SSet, IsFibrant X ↔ SSet.modelCategoryQuillen.I.rlp (terminal.from X))
    {A B : SSet} (i : A ⟶ B) [Cofibration i] [WeakEquivalence i] : Mono i := by
  have : ∀ d, Mono (i.app d) := by
    intro d
    rw [mono_iff_injective]
    intro x y eq
    classical
    by_contra hxy
    let a : A ⟶ oma_cofree d := oma_label d (fun z => if z = x then true else false)
    have : IsFibrant (oma_cofree d) := (hf _).2 (oma_label_r d)
    have sq : CommSq a i (terminal.from (oma_cofree d)) (terminal.from B) := ⟨by simp⟩
    have eq' := congrArg (fun b : A ⟶ oma_cofree d => (b.app d x (𝟙 d), b.app d y (𝟙 d))) sq.fac_left
    change (sq.lift.app d (i.app d x) (𝟙 d), sq.lift.app d (i.app d y) (𝟙 d)) =
      ((if A.map (𝟙 d) x = x then true else false),
       (if A.map (𝟙 d) y = x then true else false)) at eq'
    simp [eq, Ne.symm hxy] at eq'
  exact NatTrans.mono_of_mono_app i

lemma oma_interval (hf : ∀ X : SSet, IsFibrant X ↔ SSet.modelCategoryQuillen.I.rlp (terminal.from X)) :
    ∃ (E : SSet), IsFibrant E ∧ WeakEquivalence (terminal.from E) ∧
    ∃ (j : FunctorToTypes.coprod (⊤_ SSet) (⊤_ SSet) ⟶ E), Mono j := by
  let F := MorphismProperty.factorizationData (trivialCofibrations SSet) (fibrations SSet)
    (initial.to (⊤_ SSet))
  have hF : IsFibrant F.Z := by
    change Fibration (terminal.from F.Z)
    rw [show terminal.from F.Z = F.p from Subsingleton.elim _ _]
    infer_instance
  obtain ⟨s⟩ := oma_point ((hf F.Z).1 hF)
  have ht : trivialCofibrations SSet (initial.to (⊤_ SSet)) :=
    MorphismProperty.of_retract
      ({ i := Arrow.homMk' (𝟙 _) s (Subsingleton.elim _ _)
         r := Arrow.homMk' (𝟙 _) F.p (Subsingleton.elim _ _)
         retract := by
           apply Arrow.hom_ext
           · simp
           · change s ≫ F.p = 𝟙 (⊤_ SSet)
             exact Subsingleton.elim _ _
       } : RetractArrow (initial.to (⊤_ SSet)) F.i) F.hi
  have hin : trivialCofibrations SSet (FunctorToTypes.coprod.inr (F := ⊤_ SSet) (G := ⊤_ SSet)) :=
    MorphismProperty.of_isPushout
      (IsPushout.of_is_coproduct (FunctorToTypes.binaryCoproductColimit (⊤_ SSet) (⊤_ SSet))
        initialIsInitial).flip ht
  let G := MorphismProperty.factorizationData (trivialCofibrations SSet) (fibrations SSet)
    (terminal.from (FunctorToTypes.coprod (⊤_ SSet) (⊤_ SSet)))
  have hG : IsFibrant G.Z := by
    change Fibration (terminal.from G.Z)
    rw [show terminal.from G.Z = G.p from Subsingleton.elim _ _]
    infer_instance
  obtain ⟨_, _⟩ := (mem_trivialCofibrations_iff _).1 hin
  have hp : WeakEquivalence (terminal.from G.Z) :=
    weakEquivalence_of_precomp_of_fac (f := FunctorToTypes.coprod.inr ≫ G.i)
      (fg := 𝟙 (⊤_ SSet)) (Subsingleton.elim _ _)
  exact ⟨G.Z, hG, hp, G.i, oma_triv_mono hf G.i⟩

end

lemma oma_mono_cylinder (X : SSet) {E : SSet} (j : FunctorToTypes.coprod (⊤_ SSet) (⊤_ SSet) ⟶ E)
    [Mono j] : Mono (FunctorToTypes.coprod.desc
      (FunctorToTypes.prod.lift (𝟙 X) (terminal.from X ≫ FunctorToTypes.coprod.inl ≫ j))
      (FunctorToTypes.prod.lift (𝟙 X) (terminal.from X ≫ FunctorToTypes.coprod.inr ≫ j))) := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ ?_
  intro d
  rw [mono_iff_injective]
  have hj : Function.Injective (j.app d) := (mono_iff_injective _).mp
    (inferInstanceAs (Mono ((SSet.evaluation.obj d).map j)))
  rintro (x | x) (y | y) eq
  · exact congrArg Sum.inl (congrArg Prod.fst eq)
  · have h := hj (congrArg Prod.snd eq)
    change Sum.inl ((terminal.from X).app d x) = Sum.inr ((terminal.from X).app d y) at h
    cases h
  · have h := hj (congrArg Prod.snd eq)
    change Sum.inr ((terminal.from X).app d x) = Sum.inl ((terminal.from X).app d y) at h
    cases h
  · exact congrArg Sum.inr (congrArg Prod.fst eq)

section
variable [ModelCategory SSet]

lemma oma_fibrant_weak {E X : SSet} (hE : IsFibrant E) (wE : WeakEquivalence (terminal.from E))
    (j : FunctorToTypes.coprod (⊤_ SSet) (⊤_ SSet) ⟶ E) [Mono j]
    (hX : SSet.modelCategoryQuillen.I.rlp (terminal.from X)) : WeakEquivalence (terminal.from X) := by
  let i₀ := FunctorToTypes.prod.lift (𝟙 X) (terminal.from X ≫ FunctorToTypes.coprod.inl ≫ j)
  let i₁ := FunctorToTypes.prod.lift (𝟙 X) (terminal.from X ≫ FunctorToTypes.coprod.inr ≫ j)
  let i := FunctorToTypes.coprod.desc i₀ i₁
  let p : FunctorToTypes.prod X E ⟶ X := FunctorToTypes.prod.fst
  have : Mono i := oma_mono_cylinder X j
  have wp : WeakEquivalence p := by
    rw [weakEquivalence_iff]
    exact (MorphismProperty.of_isPullback
      (IsPullback.of_is_product (FunctorToTypes.binaryProductLimit X E) terminalIsTerminal).flip
      (mem_trivialFibrations (terminal.from E))).2
  have w₀ : WeakEquivalence i₀ := weakEquivalence_of_postcomp_of_fac (g := p) (fg := 𝟙 X) rfl
  have w₁ : WeakEquivalence i₁ := weakEquivalence_of_postcomp_of_fac (g := p) (fg := 𝟙 X) rfl
  obtain ⟨s⟩ := oma_point hX
  obtain ⟨H, hH⟩ := oma_extend hX i (FunctorToTypes.coprod.desc (𝟙 X) (terminal.from X ≫ s))
  have eq₀ : i₀ ≫ H = 𝟙 X := by
    simpa [i, ← Category.assoc] using congrArg (fun f => FunctorToTypes.coprod.inl ≫ f) hH
  have eq₁ : i₁ ≫ H = terminal.from X ≫ s := by
    simpa [i, ← Category.assoc] using congrArg (fun f => FunctorToTypes.coprod.inr ≫ f) hH
  have wH : WeakEquivalence H := weakEquivalence_of_precomp_of_fac eq₀
  have w : WeakEquivalence (terminal.from X ≫ s) := by rw [← eq₁]; infer_instance
  rw [weakEquivalence_iff] at w ⊢
  exact MorphismProperty.of_retract
    ({ i := Arrow.homMk' (𝟙 _) s (by simp)
       r := Arrow.homMk' (𝟙 _) (terminal.from X) (Subsingleton.elim _ _)
       retract := by
         apply Arrow.hom_ext
         · simp
         · change s ≫ terminal.from X = 𝟙 (⊤_ SSet)
           exact Subsingleton.elim _ _
     } : RetractArrow (terminal.from X) (terminal.from X ≫ s)) w

lemma oma_all_terminal (hf : ∀ X : SSet, IsFibrant X ↔ SSet.modelCategoryQuillen.I.rlp (terminal.from X))
    (X : SSet) : WeakEquivalence (terminal.from X) := by
  obtain ⟨E, hE, hWE, j, hj⟩ := oma_interval hf
  let F := MorphismProperty.factorizationData (trivialCofibrations SSet) (fibrations SSet)
    (terminal.from X)
  have hF : IsFibrant F.Z := by
    change Fibration (terminal.from F.Z)
    rw [show terminal.from F.Z = F.p from Subsingleton.elim _ _]
    infer_instance
  have wF : WeakEquivalence (terminal.from F.Z) := oma_fibrant_weak hE hWE j ((hf _).1 hF)
  rw [← show F.i ≫ terminal.from F.Z = terminal.from X from Subsingleton.elim _ _]
  infer_instance

lemma oma_finish (hf : ∀ X : SSet, IsFibrant X ↔ SSet.modelCategoryQuillen.I.rlp (terminal.from X))
    (X Y : SSet) (f : X ⟶ Y) : WeakEquivalence f := by
  have : WeakEquivalence (terminal.from X) := oma_all_terminal hf X
  have : WeakEquivalence (terminal.from Y) := oma_all_terminal hf Y
  exact weakEquivalence_of_postcomp_of_fac (f := f) (g := terminal.from Y) (fg := terminal.from X)
    (Subsingleton.elim _ _)

end
end OMA.S_mo_426738

theorem OMA.solution : type_of% @OMA.S_mo_426738.main := by
  intro M
  exact @OMA.S_mo_426738.oma_finish M