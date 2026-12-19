import OMAStatements.S_mo_310340


namespace OMA.P_mo_310340

open OMA.S_mo_310340
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty MonoidalCategory Opposite
open scoped MonoidalLeftAction Simplicial

noncomputable section

section Orders

variable {A B : Type} [PartialOrder A] [PartialOrder B]

def orderAdj {l : A →o B} {r : B →o A} (h : GaloisConnection l r) :
    l.toFunctor ⊣ r.toFunctor :=
  Adjunction.mkOfUnitCounit
    { unit := { app := fun x => homOfLE (h.le_u_l x) }
      counit := { app := fun y => homOfLE (h.l_u_le y) } }

lemma orderLift {a b x y : A} (i : a ⟶ b) (p : x ⟶ y)
    (h : a ≤ x → b ≤ y → b ≤ x) : HasLiftingProperty i p := by
  refine ⟨fun {f g} sq => ?_⟩
  exact ⟨⟨⟨homOfLE (h f.le g.le), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩⟩

lemma orderLift_le {a b x y : A} {i : a ⟶ b} {p : x ⟶ y}
    (h : HasLiftingProperty i p) (hf : a ≤ x) (hg : b ≤ y) : b ≤ x := by
  letI := h
  let sq : CommSq (homOfLE hf) i p (homOfLE hg) := ⟨Subsingleton.elim _ _⟩
  exact sq.lift.le

lemma byEndpoints (P : A → A → Prop) :
    MorphismProperty.IsStableUnderRetracts (C := A) (fun X Y _ => P X Y) := by
  constructor
  intro a b x y f g h hg
  have hx : a = x := le_antisymm h.i.left.le h.r.left.le
  have hy : b = y := le_antisymm h.i.right.le h.r.right.le
  simpa only [hx, hy] using hg

end Orders

/-- An inclusion of a lattice with a right adjoint that retracts the inclusion. -/
structure Split (A B : Type) [PartialOrder A] [PartialOrder B] where
  incl : B →o A
  proj : A →o B
  adj : GaloisConnection incl proj
  proj_incl : ∀ b, proj (incl b) = b

section Models

variable {A B : Type} [CompleteLattice A] [CompleteLattice B] (s : Split A B)

def splitCof : MorphismProperty A := fun x y _ => x ⊔ s.incl (s.proj y) = y

abbrev splitWeak : MorphismProperty A := (isomorphisms B).inverseImage s.proj.toFunctor

lemma splitWeak_iff {x y : A} (f : x ⟶ y) : splitWeak s f ↔ s.proj x = s.proj y :=
  PartialOrder.isIso_iff_eq _

lemma split_retract (x : A) : s.incl (s.proj x) ≤ x := s.adj.l_u_le x

lemma split_le {x : A} {b : B} : s.incl b ≤ x ↔ b ≤ s.proj x := s.adj _ _

lemma split_bottom : s.incl ⊥ = (⊥ : A) :=
  le_antisymm ((s.adj _ _).2 bot_le) bot_le

lemma split_proj_bottom : s.proj ⊥ = (⊥ : B) := by
  rw [← split_bottom s, s.proj_incl]

lemma splitCof_lift {a b x y : A} (i : a ⟶ b) (p : x ⟶ y)
    (hi : splitCof s i) (hp : splitWeak s p) : HasLiftingProperty i p := by
  have he := (splitWeak_iff s p).mp hp
  apply orderLift
  intro hf hg
  change a ⊔ s.incl (s.proj b) = b at hi
  rw [← hi]
  exact sup_le hf ((s.adj _ _).2 (he ▸ s.proj.monotone hg))

lemma splitCof_weak_eq {a b : A} (i : a ⟶ b)
    (hi : splitCof s i) (hw : splitWeak s i) : a = b := by
  change a ⊔ s.incl (s.proj b) = b at hi
  rw [← (splitWeak_iff s i).mp hw, sup_eq_left.mpr (split_retract s a)] at hi
  exact hi

lemma splitCof_self (a : A) : splitCof s (𝟙 a) :=
  sup_eq_left.mpr (split_retract s a)

/-- Use the projection to detect weak equivalences. Every morphism is a fibration. -/
abbrev latticeModel : ModelCategory A := by
  letI : HasLimitsOfSize.{0, 0} A :=
    ⟨fun J _ => ⟨fun F => ⟨⟨Preorder.limitConeOfIsGLB F (isGLB_sInf _)⟩⟩⟩⟩
  letI : HasColimitsOfSize.{0, 0} A :=
    ⟨fun J _ => ⟨fun F => ⟨⟨Preorder.colimitCoconeOfIsLUB F (isLUB_sSup _)⟩⟩⟩⟩
  refine
    { categoryWithFibrations := ⟨⊤⟩
      categoryWithCofibrations := ⟨splitCof s⟩
      categoryWithWeakEquivalences := ⟨splitWeak s⟩
      cm1a := inferInstance
      cm1b := inferInstance
      cm2 := inferInstanceAs (splitWeak s).HasTwoOutOfThreeProperty
      cm3a := inferInstanceAs (splitWeak s).IsStableUnderRetracts
      cm3b := byEndpoints (fun _ _ => True)
      cm3c := byEndpoints _
      cm4a := ?_
      cm4b := ?_
      cm5a := ?_
      cm5b := ?_ }
  · intro a b x y i p hi hw hp
    have hab := splitCof_weak_eq s i hi.1 hw.1
    exact orderLift i p (fun h _ => hab ▸ h)
  · intro a b x y i p hi hp hw
    exact splitCof_lift s i p hi.1 hw.1
  · refine ⟨fun {x y} f => ⟨?_⟩⟩
    exact ⟨x, 𝟙 x, f, Subsingleton.elim _ _,
      ⟨splitCof_self s x, (splitWeak_iff s _).2 rfl⟩, trivial⟩
  · refine ⟨fun {x y} f => ⟨?_⟩⟩
    let z := x ⊔ s.incl (s.proj y)
    have hzy : z ≤ y := sup_le f.le (split_retract s y)
    have he : s.proj z = s.proj y :=
      le_antisymm (s.proj.monotone hzy) ((s.adj _ _).1 le_sup_right)
    exact ⟨z, homOfLE le_sup_left, homOfLE hzy, Subsingleton.elim _ _,
      show x ⊔ s.incl (s.proj z) = z by rw [he], ⟨trivial, (splitWeak_iff s _).2 he⟩⟩

lemma cofibrant_lattice (x : A) :
    letI := latticeModel s
    IsCofibrant x ↔ s.incl (s.proj x) = x := by
  letI := latticeModel s
  have h := isCofibrant_iff_of_isInitial (homOfLE (bot_le : (⊥ : A) ≤ x))
    (Preorder.isInitialBot A)
  rw [cofibration_iff] at h
  exact h.trans (by change (⊥ ⊔ s.incl (s.proj x) = x) ↔ _; rw [bot_sup_eq])

lemma generated_lattice : letI := latticeModel s
    GeneratedByCofibrant A (trivialFibrations A) := by
  letI := latticeModel s
  let g (b : B) : (⊥ : A) ⟶ s.incl b := homOfLE bot_le
  refine ⟨B, fun _ => ⊥, s.incl, g,
    fun _ => (cofibrant_lattice s _).2 (by rw [split_proj_bottom, split_bottom]), ?_⟩
  ext x y f
  change (ofHoms g).rlp f ↔ True ∧ splitWeak s f
  rw [true_and, splitWeak_iff]
  constructor
  · intro hf
    refine le_antisymm (s.proj.monotone f.le) ((s.adj _ _).1 ?_)
    exact orderLift_le (hf (g _) (ofHoms.mk _)) bot_le (split_retract s y)
  · intro he a b i hi
    obtain ⟨k⟩ := hi
    exact orderLift _ _ (fun _ hy => (s.adj _ _).2 (he ▸ (s.adj _ _).1 hy))

lemma trivial_generated_lattice : letI := latticeModel s
    GeneratedByCofibrant A (fibrations A) := by
  letI := latticeModel s
  refine ⟨Empty, Empty.elim, Empty.elim, (fun k => k.elim), (fun k => k.elim), ?_⟩
  ext x y f
  change _ ↔ True
  simp only [iff_true]
  intro a b i hi
  cases hi with
  | mk k => exact k.elim

lemma latticeRightProper : letI := latticeModel s
    (weakEquivalences A).IsStableUnderBaseChangeAgainst (fibrations A) := by
  letI := latticeModel s
  constructor
  intro x y f hf
  constructor
  intro t u v h g sq hg
  apply (splitWeak_iff s _).2
  have he := (splitWeak_iff s _).1 hg
  apply le_antisymm (s.proj.monotone h.le)
  apply (s.adj _ _).1
  exact (sq.isLimit.lift (PullbackCone.mk
    (homOfLE ((s.adj _ _).2 (by rw [he]; exact s.proj.monotone f.le)))
    (homOfLE (split_retract s _)) (Subsingleton.elim _ _))).le

end Models

section Presentable

variable (A : Type) [CompleteLattice A] [WellFoundedGT A]

lemma diagram_has_max {J : Type} [SmallCategory J] [IsFiltered J] (F : J ⥤ A) :
    ∃ j, ∀ j', F.obj j' ≤ F.obj j := by
  letI : Nonempty J := IsFiltered.nonempty
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := (wellFounded_gt (α := A)).has_min
    (Set.range F.obj) (Set.range_nonempty _)
  refine ⟨j, fun i => ?_⟩
  let k := IsFiltered.max j i
  have hjk : F.obj j ≤ F.obj k := (F.map (IsFiltered.leftToMax j i)).le
  have hik : F.obj i ≤ F.obj k := (F.map (IsFiltered.rightToMax j i)).le
  apply hik.trans
  by_contra hn
  exact hj _ (Set.mem_range_self k) (lt_of_le_not_ge hjk hn)

lemma latticePresentable : IsLocallyPresentable.{0} A := by
  letI : HasColimitsOfSize.{0, 0} A :=
    ⟨fun J _ => ⟨fun F => ⟨⟨Preorder.colimitCoconeOfIsLUB F (isLUB_sSup _)⟩⟩⟩⟩
  letI := Cardinal.fact_isRegular_aleph0
  refine ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, ?_⟩
  refine
    { exists_generator := ⟨⊤, inferInstance, ?_⟩ }
  constructor
  · intro X _
    constructor
    intro J _ hJ
    letI : IsFiltered J := (isCardinalFiltered_aleph0_iff J).mp hJ
    constructor
    intro F
    constructor
    intro t ht
    refine ⟨Types.FilteredColimit.isColimitOf' _ _ ?_ ?_⟩
    · intro x
      obtain ⟨j, hj⟩ := diagram_has_max A F
      let c := Preorder.coconeOfUpperBound F (show F.obj j ∈ upperBounds (Set.range F.obj)
        from fun _ ⟨i, hi⟩ => hi ▸ hj i)
      exact ⟨j, x ≫ ht.desc c,
        Subsingleton.elim (α := X ⟶ t.pt) _ _⟩
    · intro j x y _
      exact ⟨j, 𝟙 j, Subsingleton.elim (α := X ⟶ F.obj j) _ _⟩
  · intro X
    let J := Discrete PUnit
    letI : IsCardinalFiltered J Cardinal.aleph0 :=
      (isCardinalFiltered_aleph0_iff J).mpr inferInstance
    exact ⟨J, inferInstance, inferInstance, ⟨
      { diag := (Functor.const J).obj X
        ι := (constCocone J X).ι
        isColimit := isColimitConstCocone J X
        prop_diag_obj := fun _ => trivial }⟩⟩

end Presentable

section Simplicial

open scoped Classical

variable (A : Type) [CompleteLattice A]

def discreteTensor (K : SSet.{0}) (x : A) : A :=
  if K.Nonempty then x else ⊥

lemma discreteTensor_map {K T : SSet.{0}} (u : K ⟶ T) {x y : A} (h : x ≤ y) :
    discreteTensor A K x ≤ discreteTensor A T y := by
  by_cases hk : K.Nonempty
  · letI := hk
    simpa [discreteTensor, hk, SSet.nonempty_of_hom u] using h
  · simp [discreteTensor, hk]

lemma tensorNonempty (K T : SSet.{0}) : (K ⊗ T).Nonempty ↔ K.Nonempty ∧ T.Nonempty := by
  change Nonempty (_ × _) ↔ _
  simp

/-- In a thin category the simplicial mapping spaces have at most one point. -/
abbrev latticeAction : MonoidalLeftAction SSet.{0} A where
  actionObj := discreteTensor A
  actionHomLeft u x := homOfLE (discreteTensor_map A u le_rfl)
  actionHomRight K x y f := homOfLE (discreteTensor_map A (𝟙 K) f.le)
  actionAssocIso K T x := eqToIso (by
    by_cases hk : K.Nonempty <;> by_cases ht : T.Nonempty <;>
      simp [discreteTensor, tensorNonempty, hk, ht])
  actionUnitIso x := eqToIso (by
    have h : (𝟙_ SSet.{0}).Nonempty := ⟨PUnit.unit⟩
    simp [discreteTensor, h])

def tensorDual (K : SSet.{0}) : A →o A where
  toFun y := if K.Nonempty then y else ⊤
  monotone' := by
    intro x y h
    by_cases hk : K.Nonempty <;> simp [hk, h]

lemma latticeTensorRight (K : SSet.{0}) : letI := latticeAction A
    (tensorRight A K).IsLeftAdjoint := by
  letI := latticeAction A
  let L := tensorRight A K
  let R := (tensorDual A K).toFunctor
  have h (x y : A) : L.obj x ≤ y ↔ x ≤ R.obj y := by
    change discreteTensor A K x ≤ y ↔ x ≤ (if K.Nonempty then y else ⊤)
    by_cases hk : K.Nonempty <;> simp [discreteTensor, hk]
  refine ⟨R, ⟨Adjunction.mkOfUnitCounit (F := L) (G := R)
    { unit := { app := fun x => homOfLE ((h x (L.obj x)).1 le_rfl) }
      counit := { app := fun y => homOfLE ((h (R.obj y) y).2 le_rfl) } }⟩⟩

def propSSet (p : Prop) : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj (PLift p)

lemma propSSet_hom_subsingleton (K : SSet.{0}) (p : Prop) :
    Subsingleton (K ⟶ propSSet p) := by
  constructor
  intro f g
  ext i x
  exact Subsingleton.elim (α := PLift p) _ _

def latticeMapping (x : A) : A ⥤ SSet.{0} where
  obj y := propSSet (x ≤ y)
  map f :=
    { app := fun _ => ↾fun t => ⟨le_trans t.down f.le⟩
      naturality := fun _ _ _ => by ext t; exact Subsingleton.elim (α := PLift _) _ _ }
  map_id y := (propSSet_hom_subsingleton _ _).elim _ _
  map_comp f g := (propSSet_hom_subsingleton _ _).elim _ _

def mappingHom (K : SSet.{0}) (p : Prop) (h : K.Nonempty → p) : K ⟶ propSSet p where
  app i := ↾fun t => ⟨h ⟨K.map
    (SimplexCategory.const (SimplexCategory.mk 0) i.unop 0).op t⟩⟩
  naturality := fun _ _ _ => by ext t; exact Subsingleton.elim (α := PLift p) _ _

lemma latticeTensorLeft (x : A) : letI := latticeAction A
    (tensorLeft A x).IsLeftAdjoint := by
  letI := latticeAction A
  let L := tensorLeft A x
  let R := latticeMapping A x
  refine ⟨R, ⟨Adjunction.mkOfHomEquiv
    { homEquiv := ?_
      homEquiv_naturality_left_symm := fun _ _ => Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ => (propSSet_hom_subsingleton _ _).elim _ _ }⟩⟩
  intro K y
  refine
    { toFun := fun f => mappingHom K (x ≤ y) (fun hk => by
        have fl : discreteTensor A K x ≤ y := f.le
        simpa [discreteTensor, hk] using fl)
      invFun := fun g => homOfLE (by
        change discreteTensor A K x ≤ y
        by_cases hk : K.Nonempty
        · obtain ⟨k⟩ := hk
          simpa [discreteTensor, show K.Nonempty from ⟨k⟩] using
            (show x ≤ y from (g.app _ k).down)
        · simp [discreteTensor, hk])
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => (propSSet_hom_subsingleton _ _).elim _ _ }

variable {B : Type} [CompleteLattice B] (s : Split A B)

lemma tensorPush_ends {K T : SSet.{0}} {x y : A} (u : K ⟶ T) (f : x ⟶ y) :
    letI := latticeModel s
    letI := latticeAction A
    (pushout (u ⊵ₗ x) (K ⊴ₗ f) : A) =
      discreteTensor A T x ⊔ discreteTensor A K y := by
  letI := latticeModel s
  letI := latticeAction A
  apply le_antisymm
  · exact (pushout.desc (homOfLE le_sup_left) (homOfLE le_sup_right)
      (Subsingleton.elim _ _)).le
  · exact sup_le (pushout.inl _ _).le (pushout.inr _ _).le

lemma latticeSimplicial : letI := latticeModel s
    SimplicialModel A := by
  letI := latticeModel s
  letI := latticeAction A
  have hp {K T : SSet.{0}} {x y : A} (u : K ⟶ T) (f : x ⟶ y)
      (hf : Cofibration f) :
      Cofibration (tensorPush A u f) ∧
        ((WeakEquivalence f ∨ K.Nonempty) → WeakEquivalence (tensorPush A u f)) := by
    have he := tensorPush_ends A s u f
    have hf' : x ⊔ s.incl (s.proj y) = y := hf.1
    constructor
    · constructor
      change _ ⊔ s.incl (s.proj (discreteTensor A T y)) = discreteTensor A T y
      rw [he]
      by_cases ht : T.Nonempty
      · by_cases hk : K.Nonempty
        · simp [discreteTensor, ht, hk, sup_eq_right.mpr f.le,
            sup_eq_left.mpr (split_retract s y)]
        · simpa [discreteTensor, ht, hk] using hf'
      · have hk : ¬ K.Nonempty := fun h => by
          letI := h
          exact ht (SSet.nonempty_of_hom u)
        simp [discreteTensor, ht, hk, split_proj_bottom, split_bottom]
    · intro hw
      constructor
      apply (splitWeak_iff s _).2
      change s.proj _ = s.proj (discreteTensor A T y)
      rw [he]
      by_cases ht : T.Nonempty
      · by_cases hk : K.Nonempty
        · simp [discreteTensor, ht, hk, sup_eq_right.mpr f.le]
        · rcases hw with hw | hn
          · simpa [discreteTensor, ht, hk] using (splitWeak_iff s f).1 hw.1
          · exact (hk hn).elim
      · have hk : ¬ K.Nonempty := fun h => by
          letI := h
          exact ht (SSet.nonempty_of_hom u)
        simp [discreteTensor, ht, hk]
  refine ⟨latticeAction A, latticeTensorRight A, latticeTensorLeft A, ?_, ?_⟩
  · intro x y f hf n
    have h := hp (SSet.boundary n).ι f hf
    exact ⟨h.1, fun hw => h.2 (Or.inl hw)⟩
  · intro x y f hf n i
    have h := hp (SSet.horn (n + 1) i).ι f hf
    obtain ⟨j, hj⟩ := exists_ne i
    have hn := SSet.nonempty_of_hom (SSet.horn.ι i j hj : SSet.stdSimplex.obj
      (SimplexCategory.mk n) ⟶ SSet.horn (n + 1) i)
    exact ⟨h.1.1, (h.2 (Or.inr hn)).1⟩

end Simplicial

/-- On the reverse chain, the two projections round in opposite directions.
The Boolean coordinates give the composite a failure to preserve both joins and meets. -/
abbrev Chain := (WithTop ℕ)ᵒᵈ
abbrev H := Chain × Bool
abbrev First := Chain × Bool × Bool × Bool
abbrev Middle := Chain × Bool × Bool

def liftNat (f : ℕ →o ℕ) : Chain →o Chain :=
  OrderHom.dual ⟨WithTop.map f, (WithTop.monotone_map_iff).2 f.monotone⟩

def doubleN : ℕ →o ℕ := ⟨fun n => 2 * n, by intro a b h; change 2 * a ≤ 2 * b; omega⟩
def floorN : ℕ →o ℕ := ⟨fun n => n / 2, by intro a b h; change a / 2 ≤ b / 2; omega⟩
def ceilN : ℕ →o ℕ := ⟨fun n => (n + 1) / 2, by intro a b h; change (a + 1) / 2 ≤ (b + 1) / 2; omega⟩

def staggerN : ℕ →o ℕ :=
  ⟨fun n => if n = 0 then 0 else 2 * n + 1, by
    intro a b h
    change (if a = 0 then 0 else 2 * a + 1) ≤ (if b = 0 then 0 else 2 * b + 1)
    split <;> split <;> omega⟩

def inverseStaggerN : ℕ →o ℕ :=
  ⟨fun n => (n - 1) / 2, by
    intro a b h
    change (a - 1) / 2 ≤ (b - 1) / 2
    omega⟩

def skipN : ℕ →o ℕ :=
  ⟨fun n => if n = 0 then 0 else n + 1, by
    intro a b h
    change (if a = 0 then 0 else a + 1) ≤ (if b = 0 then 0 else b + 1)
    split <;> split <;> omega⟩

lemma liftNat_gc (l r : ℕ →o ℕ) (h : ∀ x y, r y ≤ x ↔ y ≤ l x) :
    GaloisConnection (liftNat l) (liftNat r) := by
  intro x y
  change OrderDual.ofDual y ≤ WithTop.map l (OrderDual.ofDual x) ↔
    WithTop.map r (OrderDual.ofDual y) ≤ OrderDual.ofDual x
  generalize OrderDual.ofDual x = a
  generalize OrderDual.ofDual y = b
  induction a using WithTop.recTopCoe <;> induction b using WithTop.recTopCoe <;>
    simp [h]

lemma liftNat_comp_eq (f g k : ℕ →o ℕ) (h : ∀ n, f (g n) = k n) (x : Chain) :
    liftNat f (liftNat g x) = liftNat k x := by
  change WithTop.map f (WithTop.map g x) = WithTop.map k x
  induction x using WithTop.recTopCoe <;> simp [h]

lemma liftNat_comp_id (f g : ℕ →o ℕ) (h : ∀ n, f (g n) = n) (x : Chain) :
    liftNat f (liftNat g x) = x :=
  (liftNat_comp_eq f g OrderHom.id h x).trans (show WithTop.map id x = x by
    rw [WithTop.map_id]; rfl)

lemma floor_double (x : Chain) : liftNat floorN (liftNat doubleN x) = x :=
  liftNat_comp_id floorN doubleN (by intro n; change 2 * n / 2 = n; omega) x

lemma ceil_double (x : Chain) : liftNat ceilN (liftNat doubleN x) = x :=
  liftNat_comp_id ceilN doubleN (by intro n; change (2 * n + 1) / 2 = n; omega) x

lemma floor_stagger (x : Chain) : liftNat floorN (liftNat staggerN x) = x :=
  liftNat_comp_id floorN staggerN (by
    intro n; change (if n = 0 then 0 else 2 * n + 1) / 2 = n
    split <;> omega) x

lemma ceil_stagger (x : Chain) : liftNat ceilN (liftNat staggerN x) = liftNat skipN x :=
  liftNat_comp_eq ceilN staggerN skipN (by
    intro n
    change ((if n = 0 then 0 else 2 * n + 1) + 1) / 2 = (if n = 0 then 0 else n + 1)
    split <;> omega) x

lemma skip_injective : Function.Injective (liftNat skipN) := by
  apply WithTop.map_injective
  intro x y
  change (if x = 0 then 0 else x + 1) = (if y = 0 then 0 else y + 1) → x = y
  split <;> split <;> omega

lemma floor_gc : GaloisConnection (liftNat floorN) (liftNat doubleN) :=
  liftNat_gc _ _ (by intro x y; change 2 * y ≤ x ↔ y ≤ x / 2; omega)

lemma ceil_gc : GaloisConnection (liftNat doubleN) (liftNat ceilN) :=
  liftNat_gc _ _ (by intro x y; change (y + 1) / 2 ≤ x ↔ y ≤ 2 * x; omega)

lemma stagger_gc : GaloisConnection (liftNat inverseStaggerN) (liftNat staggerN) :=
  liftNat_gc _ _ (by
    intro x y
    change (if y = 0 then 0 else 2 * y + 1) ≤ x ↔
      y ≤ (x - 1) / 2
    split <;> omega)

lemma bool_and (a b c : Bool) : a ≤ (b && c) ↔ a ≤ b ∧ a ≤ c := by
  cases a <;> cases b <;> cases c <;> decide

lemma bool_or (a b c : Bool) : (a || b) ≤ c ↔ a ≤ c ∧ b ≤ c := by
  cases a <;> cases b <;> cases c <;> decide

def s1 : Split First H where
  incl := ⟨fun x => (x.1, x.2, false, false), by
    intro x y h
    exact ⟨h.1, h.2, le_rfl, le_rfl⟩⟩
  proj := ⟨fun x => (x.1, x.2.1), fun _ _ h => ⟨h.1, h.2.1⟩⟩
  adj := by
    intro x y
    change (x.1 ≤ y.1 ∧ x.2 ≤ y.2.1 ∧ false ≤ y.2.2.1 ∧ false ≤ y.2.2.2) ↔
      (x.1 ≤ y.1 ∧ x.2 ≤ y.2.1)
    simp
  proj_incl _ := rfl

def s2 : Split Middle H where
  incl := ⟨fun x => (liftNat doubleN x.1, x.2, false), by
    intro x y h
    exact ⟨(liftNat doubleN).monotone h.1, h.2, le_rfl⟩⟩
  proj := ⟨fun x => (liftNat ceilN x.1, x.2.1),
    fun _ _ h => ⟨(liftNat ceilN).monotone h.1, h.2.1⟩⟩
  adj := by
    intro x y
    change (liftNat doubleN x.1 ≤ y.1 ∧ x.2 ≤ y.2.1 ∧ false ≤ y.2.2) ↔
      (x.1 ≤ liftNat ceilN y.1 ∧ x.2 ≤ y.2.1)
    simp [ceil_gc x.1 y.1]
  proj_incl x := Prod.ext (ceil_double x.1) rfl

def s3 : Split H H :=
  ⟨OrderHom.id, OrderHom.id, fun _ _ => Iff.rfl, fun _ => rfl⟩

def leftOne : Middle →o First :=
  ⟨fun x => (liftNat inverseStaggerN x.1, x.2.1, x.2.2, x.2.2), by
    intro x y h
    exact ⟨(liftNat inverseStaggerN).monotone h.1, h.2.1, h.2.2, h.2.2⟩⟩

def rightOne : First →o Middle :=
  ⟨fun x => (liftNat staggerN x.1, x.2.1, x.2.2.1 && x.2.2.2), by
    intro x y h
    exact ⟨(liftNat staggerN).monotone h.1, h.2.1, (bool_and _ _ _).2
      ⟨(Bool.and_le_left _ _).trans h.2.2.1, (Bool.and_le_right _ _).trans h.2.2.2⟩⟩⟩

def leftTwo : Middle →o H :=
  ⟨fun x => (liftNat floorN x.1, x.2.1 || x.2.2), by
    intro x y h
    exact ⟨(liftNat floorN).monotone h.1, (bool_or _ _ _).2
      ⟨h.2.1.trans ((bool_or _ _ _).1 le_rfl).1,
        h.2.2.trans ((bool_or _ _ _).1 le_rfl).2⟩⟩⟩

def rightTwo : H →o Middle :=
  ⟨fun x => (liftNat doubleN x.1, x.2, x.2),
    fun _ _ h => ⟨(liftNat doubleN).monotone h.1, h.2, h.2⟩⟩

def afterRightTwo : Middle →o H :=
  ⟨fun x => (liftNat ceilN x.1, x.2.1 && x.2.2), by
    intro x y h
    exact ⟨(liftNat ceilN).monotone h.1, (bool_and _ _ _).2
      ⟨(Bool.and_le_left _ _).trans h.2.1, (Bool.and_le_right _ _).trans h.2.2⟩⟩⟩

lemma one_gc : GaloisConnection leftOne rightOne := by
  intro x y
  change (liftNat inverseStaggerN x.1 ≤ y.1 ∧ x.2.1 ≤ y.2.1 ∧
    x.2.2 ≤ y.2.2.1 ∧ x.2.2 ≤ y.2.2.2) ↔
    (x.1 ≤ liftNat staggerN y.1 ∧ x.2.1 ≤ y.2.1 ∧ x.2.2 ≤ (y.2.2.1 && y.2.2.2))
  rw [stagger_gc x.1 y.1, bool_and]

lemma two_gc : GaloisConnection leftTwo rightTwo := by
  intro x y
  change (liftNat floorN x.1 ≤ y.1 ∧ (x.2.1 || x.2.2) ≤ y.2) ↔
    (x.1 ≤ liftNat doubleN y.1 ∧ x.2.1 ≤ y.2 ∧ x.2.2 ≤ y.2)
  rw [floor_gc x.1 y.1, bool_or]

lemma afterTwo_gc : GaloisConnection rightTwo afterRightTwo := by
  intro x y
  change (liftNat doubleN x.1 ≤ y.1 ∧ x.2 ≤ y.2.1 ∧ x.2 ≤ y.2.2) ↔
    (x.1 ≤ liftNat ceilN y.1 ∧ x.2 ≤ (y.2.1 && y.2.2))
  rw [ceil_gc x.1 y.1, bool_and]

lemma proj_rightOne (x : First) : s2.proj (rightOne x) =
    (liftNat skipN x.1, x.2.1) := Prod.ext (ceil_stagger _) rfl

lemma proj_rightTwo (x : H) : s2.proj (rightTwo x) = x :=
  Prod.ext (ceil_double _) rfl

lemma leftTwo_cof (x : Middle) (h : s2.incl (s2.proj x) = x) :
    leftTwo x = s2.proj x := by
  conv_lhs => rw [← h]
  exact Prod.ext (floor_double _) (by change (x.2.1 || false) = x.2.1; simp)

lemma comp_obj (x : First) :
    leftTwo (rightOne x) = (x.1, x.2.1 || (x.2.2.1 && x.2.2.2)) :=
  Prod.ext (floor_stagger _) rfl

section Counterexample

local instance (priority := high) : SmallCategory First := Preorder.smallCategory First
local instance (priority := high) : SmallCategory Middle := Preorder.smallCategory Middle
local instance (priority := high) : SmallCategory H := Preorder.smallCategory H

local instance : ModelCategory First := latticeModel s1
local instance : ModelCategory Middle := latticeModel s2
local instance : ModelCategory H := latticeModel s3

lemma latticeContext {A B : Type} [CompleteLattice A] [CompleteLattice B]
    [WellFoundedGT A] (s : Split A B) : letI := latticeModel s
    Context A := by
  letI := latticeModel s
  exact ⟨latticePresentable A, generated_lattice s, trivial_generated_lattice s,
    latticeSimplicial A s, fun _ => ⟨trivial⟩, latticeRightProper s⟩

lemma thirdLeftProper :
    (weakEquivalences H).IsStableUnderCobaseChangeAgainst (cofibrations H) := by
  change (isomorphisms H).IsStableUnderCobaseChangeAgainst (cofibrations H)
  infer_instance

def adjOne : leftOne.toFunctor ⊣ rightOne.toFunctor := orderAdj one_gc
def adjTwo : leftTwo.toFunctor ⊣ rightTwo.toFunctor := orderAdj two_gc

lemma one_weak_iff {x y : First} (f : x ⟶ y) :
    WeakEquivalence (rightOne.toFunctor.map f) ↔ WeakEquivalence f := by
  rw [weakEquivalence_iff, weakEquivalence_iff]
  change splitWeak s2 _ ↔ splitWeak s1 _
  rw [splitWeak_iff, splitWeak_iff]
  change s2.proj (rightOne x) = s2.proj (rightOne y) ↔ s1.proj x = s1.proj y
  rw [proj_rightOne, proj_rightOne]
  change ((liftNat skipN x.1, x.2.1) : H) = (liftNat skipN y.1, y.2.1) ↔
    ((x.1, x.2.1) : H) = (y.1, y.2.1)
  constructor
  · intro h
    have hb := congrArg (Prod.snd : H → Bool) h
    exact Prod.ext (skip_injective (congrArg (Prod.fst : H → Chain) h)) hb
  · intro h
    have hb := congrArg (Prod.snd : H → Bool) h
    exact Prod.ext (congrArg (liftNat skipN) (congrArg (Prod.fst : H → Chain) h)) hb

lemma two_weak_iff {x y : H} (f : x ⟶ y) :
    WeakEquivalence (rightTwo.toFunctor.map f) ↔ WeakEquivalence f := by
  rw [weakEquivalence_iff, weakEquivalence_iff]
  change splitWeak s2 _ ↔ splitWeak s3 _
  rw [splitWeak_iff, splitWeak_iff]
  change s2.proj (rightTwo x) = s2.proj (rightTwo y) ↔ x = y
  rw [proj_rightTwo, proj_rightTwo]

lemma oneQuillen : RightQuillen rightOne.toFunctor := by
  refine ⟨?_, ?_⟩
  · intro _ _ _ _
    exact ⟨trivial⟩
  · intro x y f hf
    exact ⟨trivial, ((one_weak_iff f).2 ⟨hf.2⟩).1⟩

lemma twoQuillen : RightQuillen rightTwo.toFunctor := by
  refine ⟨?_, ?_⟩
  · intro _ _ _ _
    exact ⟨trivial⟩
  · intro x y f hf
    exact ⟨trivial, ((two_weak_iff f).2 ⟨hf.2⟩).1⟩

lemma twoEquiv : QuillenCriterion adjTwo := by
  intro x y hx _ f
  rw [weakEquivalence_iff, weakEquivalence_iff]
  change splitWeak s3 _ ↔ splitWeak s2 _
  rw [splitWeak_iff, splitWeak_iff]
  change leftTwo x = y ↔ s2.proj x = s2.proj (rightTwo y)
  rw [proj_rightTwo, leftTwo_cof x ((cofibrant_lattice s2 x).1 hx)]

def composite : First ⥤ H := rightOne.toFunctor ⋙ leftTwo.toFunctor

lemma composite_nonleft : ¬ composite.IsLeftAdjoint := by
  rintro ⟨R, ⟨adj⟩⟩
  have gc : GaloisConnection composite.obj R.obj := fun x y =>
    ⟨fun h => (adj.homEquiv x y (homOfLE h)).le,
      fun h => ((adj.homEquiv x y).symm (homOfLE h)).le⟩
  let n : Chain := OrderDual.toDual (0 : WithTop ℕ)
  let x : First := (n, false, true, false)
  let y : First := (n, false, false, true)
  have he := gc.l_sup (a₁ := x) (a₂ := y)
  change leftTwo (rightOne (x ⊔ y)) = leftTwo (rightOne x) ⊔ leftTwo (rightOne y) at he
  rw [comp_obj, comp_obj, comp_obj] at he
  have hc := congrArg Prod.snd he
  change true = false at hc
  cases hc

lemma composite_nonright : ¬ composite.IsRightAdjoint := by
  rintro ⟨L, ⟨adj⟩⟩
  have gc : GaloisConnection L.obj composite.obj := fun x y =>
    ⟨fun h => (adj.homEquiv x y (homOfLE h)).le,
      fun h => ((adj.homEquiv x y).symm (homOfLE h)).le⟩
  let n : Chain := OrderDual.toDual (0 : WithTop ℕ)
  let x : First := (n, true, false, false)
  let y : First := (n, false, true, true)
  have he := gc.u_inf (b₁ := x) (b₂ := y)
  change leftTwo (rightOne (x ⊓ y)) = leftTwo (rightOne x) ⊓ leftTwo (rightOne y) at he
  rw [comp_obj, comp_obj, comp_obj] at he
  have hc := congrArg Prod.snd he
  change false = true at hc
  cases hc

lemma latticeLocalization {A B : Type} [CompleteLattice A] [CompleteLattice B]
    (s : Split A B) : s.proj.toFunctor.IsLocalization (splitWeak s) := by
  letI : s.incl.toFunctor.Full := ⟨fun {x y} f =>
    ⟨homOfLE ((s.proj_incl x ▸ s.proj_incl y ▸ s.proj.monotone f.le) : x ≤ y),
      Subsingleton.elim _ _⟩⟩
  exact (orderAdj s.adj).isLocalization_rightAdjoint'

lemma composite_induces : InducesEquivalence composite := by
  let Q : First ⥤ First := s1.proj.toFunctor ⋙ s1.incl.toFunctor
  let q : Q ⟶ 𝟭 First := (orderAdj s1.adj).counit
  refine ⟨Q, q, ?_, H, H, inferInstance, inferInstance, s1.proj.toFunctor,
    𝟭 H, CategoryTheory.Equivalence.refl, latticeLocalization s1, latticeLocalization s3, ⟨?_⟩⟩
  · intro x
    have he : s1.proj (Q.obj x) = s1.proj x := s1.proj_incl _
    exact ⟨(cofibrant_lattice s1 _).2 (congrArg s1.incl he),
      ⟨trivial, (splitWeak_iff s1 (q.app x)).2 he⟩⟩
  · refine NatIso.ofComponents (fun x => eqToIso ?_) (by
      intros
      exact Subsingleton.elim _ _)
    change s1.proj x = leftTwo (rightOne (s1.incl (s1.proj x)))
    rw [comp_obj]
    exact Prod.ext rfl (by
      change x.2.1 = (x.2.1 || (false && false))
      cases x.2.1 <;> rfl)

lemma one_not_equiv : ¬ QuillenCriterion adjOne := by
  intro h
  let x : Middle := (OrderDual.toDual ((2 : ℕ) : WithTop ℕ), false, false)
  let y : First := leftOne.toFunctor.obj x
  let f : leftOne.toFunctor.obj x ⟶ y := homOfLE le_rfl
  have hx : IsCofibrant x := (cofibrant_lattice s2 x).2 rfl
  have hy : IsFibrant y := ⟨trivial⟩
  have hf : WeakEquivalence f := ⟨(splitWeak_iff s1 f).2 rfl⟩
  have hg := (h hx hy f).1 hf
  have he := (splitWeak_iff s2 _).1 hg.1
  apply (show (1 : WithTop ℕ) ≠ 0 by decide)
  exact congrArg Prod.fst he

lemma counterexample : ¬ (type_of% @OMA.S_mo_310340.main) := by
  intro h
  exact one_not_equiv
    (h First Middle H (latticeContext s1) (latticeContext s2) (latticeContext s3)
      thirdLeftProper leftOne.toFunctor rightOne.toFunctor leftTwo.toFunctor rightTwo.toFunctor
      adjOne adjTwo oneQuillen twoQuillen twoEquiv ⟨_, ⟨orderAdj afterTwo_gc⟩⟩
      (fun {_ _} f => (one_weak_iff f).1) (fun {_ _} f => (two_weak_iff f).1)
      composite rfl composite_nonleft composite_nonright composite_induces)

end Counterexample

end

end OMA.P_mo_310340

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310340.main) :=
  OMA.P_mo_310340.counterexample
