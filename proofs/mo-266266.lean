import OMAStatements.S_mo_266266

open OMA.S_mo_266266

private def pathToFree {α : Type} :
    {x y : OneObj α} → Quiver.Path x y → FreeMonoid α
  | _, _, .nil => 1
  | _, _, .cons p a => pathToFree p * FreeMonoid.of a

private def listToPath {α : Type} :
    List α → Quiver.Path (OneObj.pt : OneObj α) OneObj.pt
  | [] => Quiver.Path.nil
  | a :: l => (Quiver.Path.nil.cons a).comp (listToPath l)

private lemma pathToFree_comp {α : Type} {x y z : OneObj α}
    (p : Quiver.Path x y) (q : Quiver.Path y z) :
    pathToFree (p.comp q) = pathToFree p * pathToFree q := by
  induction q with
  | nil => simp [pathToFree]
  | cons q a ih =>
    change pathToFree ((p.comp q).cons a) = pathToFree p * (pathToFree q * FreeMonoid.of a)
    simp [pathToFree, ih, mul_assoc]

private lemma listToPath_append {α : Type} (l₁ l₂ : List α) :
    listToPath (l₁ ++ l₂) = (listToPath l₁).comp (listToPath l₂) := by
  induction l₁ with
  | nil => simp [listToPath]
  | cons a l₁ ih =>
    simp [listToPath, ih, Quiver.Path.comp_assoc]

private lemma pathToFree_listToPath {α : Type} (l : List α) :
    pathToFree (listToPath l) = FreeMonoid.ofList l := by
  induction l with
  | nil => simp [pathToFree, listToPath]
  | cons a l ih =>
    rw [listToPath, pathToFree_comp, ih]
    simp [pathToFree, FreeMonoid.ofList_cons]

private lemma listToPath_pathToFree_aux {α : Type} {y : OneObj α}
    (p : Quiver.Path (OneObj.pt : OneObj α) y) :
    ∀ (hy : y = OneObj.pt), listToPath (FreeMonoid.toList (pathToFree p)) = hy ▸ p := by
  induction p with
  | nil => intro _; rfl
  | @cons b c p a ih =>
    rintro rfl
    cases b
    have h := ih rfl
    simp only [pathToFree, FreeMonoid.toList_mul, FreeMonoid.toList_of, listToPath_append, h]
    simp [listToPath]

theorem OMA.solution : type_of% @OMA.S_mo_266266.main := by
  intro α
  refine ⟨{
    toFun := pathToFree
    invFun := fun x => listToPath (FreeMonoid.toList x)
    left_inv := fun p => listToPath_pathToFree_aux p rfl
    right_inv := fun x => by
      rw [pathToFree_listToPath]
      exact FreeMonoid.ofList_toList x
    map_mul' := pathToFree_comp
  }, fun a => by simp [pathToFree]⟩
