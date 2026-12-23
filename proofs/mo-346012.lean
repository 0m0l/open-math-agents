import OMAStatements.S_mo_346012

open OMA.S_mo_346012

namespace OMA.P_mo_346012

lemma sigma_eq {A : Type} {B : A → Type} {a b : A} (h : a = b)
    (x : B a) (y : B b) : (h ▸ x = y) ↔ (⟨a, x⟩ : Sigma B) = ⟨b, y⟩ := by
  cases h
  constructor
  · intro e
    cases e
    rfl
  · intro e
    exact eq_of_heq (Sigma.mk.inj e).2

def fibEquiv (M : StrictMonCat) (F : Presheaf M) :
    StrictMonoidalFibLift M F ≃ LaxMonoidalPresheaf M F where
  toFun L :=
    ⟨L.unitElem, fun _ _ => L.tensorObj,
     fun f g x y => L.tensorMor_closed f g rfl rfl,
     fun X Y Z x y z => (sigma_eq (M.tensor_assoc X Y Z) _ _).mpr (L.tensor_assoc_obj X Y Z x y z),
     fun X x => (sigma_eq (M.unit_tensor X) _ _).mpr (L.unit_tensor_obj X x),
     fun X x => (sigma_eq (M.tensor_unit X) _ _).mpr (L.tensor_unit_obj X x)⟩
  invFun L :=
    ⟨L.e, fun {X Y} => L.μ X Y,
     fun f g h k => by erw [← h, ← k]; exact L.μ_nat f g _ _,
     fun X Y Z x y z => (sigma_eq (M.tensor_assoc X Y Z) _ _).mp (L.μ_assoc X Y Z x y z),
     fun X x => (sigma_eq (M.unit_tensor X) _ _).mp (L.μ_left_unit X x),
     fun X x => (sigma_eq (M.tensor_unit X) _ _).mp (L.μ_right_unit X x)⟩
  left_inv L := by cases L; rfl
  right_inv L := by cases L; rfl

def opEquiv (M : StrictMonCat) (F : CoPresheaf M) :
    StrictMonoidalOpFibLift M F ≃ LaxMonoidalCoPresheaf M F where
  toFun L :=
    ⟨L.unitElem, fun _ _ => L.tensorObj,
     fun f g x y => L.tensorMor_closed f g rfl rfl,
     fun X Y Z x y z => (sigma_eq (M.tensor_assoc X Y Z) _ _).mpr (L.tensor_assoc_obj X Y Z x y z),
     fun X x => (sigma_eq (M.unit_tensor X) _ _).mpr (L.unit_tensor_obj X x),
     fun X x => (sigma_eq (M.tensor_unit X) _ _).mpr (L.tensor_unit_obj X x)⟩
  invFun L :=
    ⟨L.e, fun {X Y} => L.μ X Y,
     fun f g h k => by erw [← h, ← k]; exact L.μ_nat f g _ _,
     fun X Y Z x y z => (sigma_eq (M.tensor_assoc X Y Z) _ _).mp (L.μ_assoc X Y Z x y z),
     fun X x => (sigma_eq (M.unit_tensor X) _ _).mp (L.μ_left_unit X x),
     fun X x => (sigma_eq (M.tensor_unit X) _ _).mp (L.μ_right_unit X x)⟩
  left_inv L := by cases L; rfl
  right_inv L := by cases L; rfl

def covMon (C : SmallCat) (F : CoPresheaf (EndMonCat C))
    (L : LaxMonoidalCoPresheaf (EndMonCat C) F) (T : MonadOn C) :
    MonoidData (F.obj T.T) where
  one := F.map T.η L.e
  mul := fun a b => F.map T.m (L.μ T.T T.T a b)
  mul_assoc a b c := by
    have h₁ := L.μ_nat T.m ((EndMonCat C).id T.T) (L.μ T.T T.T a b) c
    have h₂ := L.μ_nat ((EndMonCat C).id T.T) T.m a (L.μ T.T T.T b c)
    rw [F.map_id T.T c] at h₁
    rw [F.map_id T.T a] at h₂
    have ha : L.μ ((EndMonCat C).tensor T.T T.T) T.T (L.μ T.T T.T a b) c =
        L.μ T.T ((EndMonCat C).tensor T.T T.T) a (L.μ T.T T.T b c) := L.μ_assoc T.T T.T T.T a b c
    have ht : (EndMonCat C).comp ((EndMonCat C).tensorMap T.m ((EndMonCat C).id T.T)) T.m =
        (EndMonCat C).comp ((EndMonCat C).tensorMap ((EndMonCat C).id T.T) T.m) T.m := T.assoc
    erw [← h₁, ← F.map_comp, ht, ha, F.map_comp, h₂] <;> rfl
  one_mul a := by
    have h := L.μ_nat T.η ((EndMonCat C).id T.T) L.e a
    rw [F.map_id T.T a] at h
    have ht : (EndMonCat C).comp ((EndMonCat C).tensorMap T.η ((EndMonCat C).id T.T)) T.m = (EndMonCat C).id T.T := T.left_unit
    have hu : L.μ (EndMonCat C).unit T.T L.e a = a := L.μ_left_unit T.T a
    erw [← h, ← F.map_comp, ht, hu, F.map_id] <;> rfl
  mul_one a := by
    have h := L.μ_nat ((EndMonCat C).id T.T) T.η a L.e
    rw [F.map_id T.T a] at h
    have ht : (EndMonCat C).comp ((EndMonCat C).tensorMap ((EndMonCat C).id T.T) T.η) T.m = (EndMonCat C).id T.T := T.right_unit
    have hu : L.μ T.T (EndMonCat C).unit a L.e = a := L.μ_right_unit T.T a
    erw [← h, ← F.map_comp, ht, hu, F.map_id] <;> rfl

def contraMon (C : SmallCat) (F : Presheaf (EndMonCat C))
    (L : LaxMonoidalPresheaf (EndMonCat C) F) (W : ComonadOn C) :
    MonoidData (F.obj W.W) where
  one := F.map W.ε L.e
  mul := fun a b => F.map W.δ (L.μ W.W W.W a b)
  mul_assoc a b c := by
    have h₁ := L.μ_nat W.δ ((EndMonCat C).id W.W) (L.μ W.W W.W a b) c
    have h₂ := L.μ_nat ((EndMonCat C).id W.W) W.δ a (L.μ W.W W.W b c)
    rw [F.map_id W.W c] at h₁
    rw [F.map_id W.W a] at h₂
    have ha : L.μ ((EndMonCat C).tensor W.W W.W) W.W (L.μ W.W W.W a b) c =
        L.μ W.W ((EndMonCat C).tensor W.W W.W) a (L.μ W.W W.W b c) := L.μ_assoc W.W W.W W.W a b c
    have ht : (EndMonCat C).comp W.δ ((EndMonCat C).tensorMap W.δ ((EndMonCat C).id W.W)) =
        (EndMonCat C).comp W.δ ((EndMonCat C).tensorMap ((EndMonCat C).id W.W) W.δ) := W.coassoc
    erw [← h₁, ← F.map_comp, ht, ha, F.map_comp, h₂] <;> rfl
  one_mul a := by
    have h := L.μ_nat W.ε ((EndMonCat C).id W.W) L.e a
    rw [F.map_id W.W a] at h
    have ht : (EndMonCat C).comp W.δ ((EndMonCat C).tensorMap W.ε ((EndMonCat C).id W.W)) = (EndMonCat C).id W.W := W.left_counit
    have hu : L.μ (EndMonCat C).unit W.W L.e a = a := L.μ_left_unit W.W a
    erw [← h, ← F.map_comp, ht, hu, F.map_id] <;> rfl
  mul_one a := by
    have h := L.μ_nat ((EndMonCat C).id W.W) W.ε a L.e
    rw [F.map_id W.W a] at h
    have ht : (EndMonCat C).comp W.δ ((EndMonCat C).tensorMap ((EndMonCat C).id W.W) W.ε) = (EndMonCat C).id W.W := W.right_counit
    have hu : L.μ W.W (EndMonCat C).unit a L.e = a := L.μ_right_unit W.W a
    erw [← h, ← F.map_comp, ht, hu, F.map_id] <;> rfl

def natLax : LaxMonoidalCoPresheaf (EndMonCat arrowCat) natCoPresheaf :=
  ⟨Nat.zero, fun _ _ => Nat.add, fun _ _ _ _ => rfl,
   fun _ _ _ a b c => Nat.add_assoc a b c,
   fun _ a => Nat.zero_add a, fun _ a => Nat.add_zero a⟩

def boolEndo (f : Bool → Bool) : EndoFunctor boolCat :=
  ⟨f, fun g => ⟨congrArg f g.down⟩, fun _ => rfl, fun _ _ => rfl⟩

lemma broken (L : LaxMonoidalPresheaf (EndMonCat boolCat) brokenPresheaf) : False := by
  let N := boolEndo Bool.not
  let Z := boolEndo (fun _ => false)
  have n : brokenPresheaf.obj N := ⟨fun h => Bool.noConfusion h.2⟩
  have z : brokenPresheaf.obj Z := ⟨fun h => Bool.noConfusion h.1⟩
  exact (L.μ N Z n z).down ⟨rfl, rfl⟩

end OMA.P_mo_346012

open OMA.P_mo_346012

theorem OMA.solution : type_of% @OMA.S_mo_346012.main := by
  refine ⟨fun M F => ⟨fibEquiv M F⟩, fun M F => ⟨opEquiv M F⟩,
    fun C F L T => ⟨covMon C F (opEquiv _ _ L) T⟩,
    fun C F L W => ⟨contraMon C F (fibEquiv _ _ L) W⟩, ?_, ?_⟩
  · exact ⟨by exact Bool.noConfusion, by exact Bool.noConfusion, (opEquiv _ _).symm natLax,
      ⟨Nat.zero, Nat.add, Nat.add_assoc, Nat.zero_add, Nat.add_zero⟩, by change (0 : Nat) ≠ 1; decide, by change (2 : Nat) ≠ 1; decide⟩
  · exact ⟨⟨⟨fun h => Bool.noConfusion h.1⟩⟩, fun L => broken (fibEquiv _ _ L), broken⟩
