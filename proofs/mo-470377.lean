import OMAStatements.S_mo_470377

open OMA.S_mo_470377
open CategoryTheory Simplicial SSet

namespace OMA.P_mo_470377

def rel (n : ℕ) : Setoid (Fin (n+1) → Fin 3) where
  r p q := p = q ∨ (∀ i, p i ≠ 0) ∧ (∀ i, q i ≠ 0)
  iseqv := {
    refl := fun p => Or.inl rfl
    symm := by
      intro p q h
      rcases h with h | ⟨h, k⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨k, h⟩
    trans := by
      intro p q r h k
      rcases h with rfl | ⟨h, hq⟩
      · exact k
      rcases k with rfl | ⟨kq, k⟩
      · exact Or.inr ⟨h, hq⟩
      · exact Or.inr ⟨h, k⟩ }

def q (n : ℕ) (p : Fin (n+1) → Fin 3) : Quotient (rel n) :=
  Quotient.mk _ p

def pull {n m : ℕ} (u : Fin (m+1) → Fin (n+1)) :
    Quotient (rel n) → Quotient (rel m) :=
  Quotient.lift (fun p => q m (p ∘ u)) (by
    intro p r h
    apply Quotient.sound
    rcases h with rfl | ⟨hp, hr⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨fun i => hp (u i), fun i => hr (u i)⟩)

def X : SSet where
  obj a := Quotient (rel a.unop.len)
  map u := ↾pull u.unop.toOrderHom
  map_id a := by
    ext z
    obtain ⟨p, rfl⟩ := Quotient.exists_rep z
    rfl
  map_comp u v := by
    ext z
    obtain ⟨p, rfl⟩ := Quotient.exists_rep z
    rfl

def x : X _⦋0⦌ := q 0 (fun _ => 0)
def y : X _⦋0⦌ := q 0 (fun _ => 1)

def fp : Fin 2 → Fin 3 := fun i => if i = 0 then 0 else 1
def gp : Fin 2 → Fin 3 := fun i => if i = 0 then 0 else 2

def f : Edge x y := Edge.mk (q 1 fp) (by
  change q 0 (fp ∘ (SimplexCategory.δ 1).toOrderHom) = q 0 (fun _ => 0)
  congr 1
  funext i
  fin_cases i
  rfl) (by rfl)
def g : Edge x y := Edge.mk (q 1 gp) (by
  change q 0 (gp ∘ (SimplexCategory.δ 1).toOrderHom) = q 0 (fun _ => 0)
  congr 1
  funext i
  fin_cases i
  rfl) (by
  change q 0 (fun _ => 2) = q 0 (fun _ => 1)
  apply Quotient.sound
  exact Or.inr ⟨by decide, by decide⟩)

lemma left : LeftStep f g := by
  refine ⟨Edge.CompStruct.mk (q 2 (fun i => i)) ?_ ?_ ?_⟩
  · change q 1 (fun i => (SimplexCategory.δ 2).toOrderHom i) = q 1 fp
    congr 1
    funext i
    fin_cases i <;> rfl
  · rw [Edge.id_edge]
    change q 1 (fun i => (SimplexCategory.δ 0).toOrderHom i) = q 1 (fun _ => 1)
    apply Quotient.sound
    exact Or.inr ⟨by decide, by decide⟩
  · change q 1 (fun i => (SimplexCategory.δ 1).toOrderHom i) = q 1 gp
    congr 1
    funext i
    fin_cases i <;> rfl

lemma right_eq {a b : Edge x y} (h : RightStep a b) : a = b := by
  obtain ⟨c⟩ := h
  obtain ⟨p, hp⟩ := Quotient.exists_rep (show Quotient (rel 2) from c.simplex)
  have h₂ := c.d₂
  have h₀ := c.d₀
  have h₁ := c.d₁
  change q 2 p = c.simplex at hp
  rw [← hp, Edge.id_edge] at h₂
  rw [← hp] at h₀ h₁
  change q 1 (p ∘ (SimplexCategory.δ 2).toOrderHom) = q 1 (fun _ => 0) at h₂
  have he := Quotient.exact h₂
  change p ∘ (SimplexCategory.δ 2).toOrderHom = (fun _ => 0) ∨
    (∀ i, (p ∘ (SimplexCategory.δ 2).toOrderHom) i ≠ 0) ∧
    (∀ i : Fin 2, (0 : Fin 3) ≠ 0) at he
  have hab : p 0 = p 1 := by
    rcases he with he | ⟨_, hn⟩
    · have h0 := congrFun he 0
      have h1 := congrFun he 1
      change p 0 = 0 at h0
      change p 1 = 0 at h1
      exact h0.trans h1.symm
    · exact (hn 0 rfl).elim
  apply Edge.ext
  rw [← h₀, ← h₁]
  change q 1 (p ∘ (SimplexCategory.δ 1).toOrderHom) =
    q 1 (p ∘ (SimplexCategory.δ 0).toOrderHom)
  congr 1
  funext i
  fin_cases i
  · exact hab
  · rfl

lemma distinct : f ≠ g := by
  intro h
  have he := Quotient.exact (show q 1 fp = q 1 gp from congrArg Edge.edge h)
  change fp = gp ∨ (∀ i, fp i ≠ 0) ∧ (∀ i, gp i ≠ 0) at he
  rcases he with he | ⟨hn, _⟩
  · have h1 := congrFun he 1
    exact (by decide : fp 1 ≠ gp 1) h1
  · exact hn 0 rfl

lemma right_closure {a b : Edge x y} (h : Relation.EqvGen RightStep a b) : a = b := by
  induction h with
  | rel a b h => exact right_eq h
  | refl a => rfl
  | symm a b h ih => exact ih.symm
  | trans a b c h k ih ik => exact ih.trans ik

end OMA.P_mo_470377

open OMA.P_mo_470377 in
theorem OMA.solution : type_of% @OMA.S_mo_470377.main := by
  refine ⟨X, x, y, f, g, Relation.EqvGen.rel _ _ left, ?_, ?_⟩
  · exact Relation.EqvGen.rel _ _ ⟨g, left, ⟨Edge.CompStruct.idComp g⟩⟩
  · intro h
    exact distinct (right_closure h)
