import OMAStatements.S_mo_362436
import Mathlib.Tactic

open OMA.S_mo_362436

namespace OMA.P_mo_362436

theorem hext {A B : SupLat} {f g : SupHom A B} (h : ∀ x, f.fn x = g.fn x) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      have e : f = g := funext h
      cases e
      rfl

theorem mono {A B : SupLat} (f : SupHom A B) {x y : A.P} (h : A.le x y) :
    B.le (f.fn x) (f.fn y) := by
  have e : A.sSup (fun z => A.le z y) = y :=
    A.le_antisymm (A.sSup_le _ _ fun _ hz => hz) (A.le_sSup _ _ (A.le_refl y))
  rw [← e, f.map_sSup]
  exact B.le_sSup _ _ ⟨x, h, rfl⟩

theorem adj {A B : SupLat} (f : SupHom A B) (x : A.P) (y : B.P) :
    A.le x ((rightAdj f).fn y) ↔ B.le (f.fn x) y := by
  constructor
  · intro h
    apply B.le_trans (mono f h)
    change B.le (f.fn (A.sSup fun z => B.le (f.fn z) y)) y
    rw [f.map_sSup]
    exact B.sSup_le _ _ (by rintro _ ⟨z, hz, rfl⟩; exact hz)
  · exact A.le_sSup (fun z => B.le (f.fn z) y) x

def gcHom {A B : SupLat} (f : A.P → B.P) (g : B.P → A.P)
    (h : ∀ x y, B.le (f x) y ↔ A.le x (g y)) : SupHom A B where
  fn := f
  map_sSup S := by
    apply B.le_antisymm
    · apply (h _ _).2
      apply A.sSup_le
      intro x hx
      exact (h _ _).1 (B.le_sSup _ _ ⟨x, hx, rfl⟩)
    · apply B.sSup_le
      rintro _ ⟨x, hx, rfl⟩
      exact (h _ _).2 (A.le_trans (A.le_sSup _ _ hx) ((h _ _).1 (B.le_refl _)))

theorem adj2 {A B : SupLat} (f : SupHom A B) (x : A.P) :
    (rightAdj (rightAdj f)).fn x = f.fn x := by
  apply B.le_antisymm
  · exact (adj (rightAdj f) _ x).2 ((adj f x _).2 (B.le_refl _))
  · exact (adj f x _).1 ((adj (rightAdj f) _ x).1 (B.le_refl _))

def back {A B : SupLat} (g : SupHom (opSupLat B) (opSupLat A)) : SupHom A B :=
  gcHom (rightAdj g).fn g.fn (fun x y => adj g y x)

theorem adjback {A B : SupLat} (g : SupHom (opSupLat B) (opSupLat A)) :
    rightAdj (back g) = g := by
  apply hext
  intro y
  apply A.le_antisymm
  · exact (adj g y _).1 ((adj (back g) _ y).1 (A.le_refl _))
  · exact (adj (back g) _ y).2 ((adj g y _).2 (A.le_refl _))

def adjEquiv (A B : SupLat) : SupHom A B ≃ SupHom (opSupLat B) (opSupLat A) where
  toFun := rightAdj
  invFun := back
  left_inv f := hext (adj2 f)
  right_inv := adjback

def isoHom {A B : SupLat} (e : A.P ≃ B.P)
    (h : ∀ x y, B.le (e x) (e y) ↔ A.le x y) : SupHom A B :=
  gcHom e e.symm (by intro x y; simpa using h x (e.symm y))

def postIso (A : SupLat) {B C : SupLat} (e : B.P ≃ C.P)
    (h : ∀ x y, C.le (e x) (e y) ↔ B.le x y) : SupHom A B ≃ SupHom A C where
  toFun f := compSupHom (isoHom e h) f
  invFun g := compSupHom (isoHom e.symm (by intro x y; simpa using (h (e.symm x) (e.symm y)).symm)) g
  left_inv f := hext (by intro x; change e.symm (e (f.fn x)) = _; simp)
  right_inv g := hext (by intro x; change e (e.symm (g.fn x)) = _; simp)

def dbl (A : SupLat) : (opSupLat (opSupLat A)).P ≃ A.P := Equiv.refl _

def flipE (A B : SupLat) : SupHom (opSupLat A) B ≃ SupHom (opSupLat B) A :=
  (adjEquiv _ _).trans (postIso _ (dbl A) (fun _ _ => Iff.rfl))

theorem evalMap {A B C : SupLat} (f : SupHom A (ihom B C)) (S : A.P → Prop) (b : B.P) :
    (f.fn (A.sSup S)).fn b = C.sSup (fun z => ∃ x, S x ∧ (f.fn x).fn b = z) := by
  rw [f.map_sSup]
  change C.sSup (fun z => ∃ g : SupHom B C, (∃ x, S x ∧ f.fn x = g) ∧ g.fn b = z) = _
  apply congrArg C.sSup
  funext z
  apply propext
  change (∃ g : SupHom B C, (∃ x, S x ∧ f.fn x = g) ∧ g.fn b = z) ↔ _
  constructor
  · rintro ⟨g, ⟨x, hx, rfl⟩, hz⟩
    exact ⟨x, hx, hz⟩
  · rintro ⟨x, hx, hz⟩
    exact ⟨f.fn x, ⟨x, hx, rfl⟩, hz⟩

def swap {A B C : SupLat} (f : SupHom A (ihom B C)) : SupHom B (ihom A C) where
  fn b := ⟨fun a => (f.fn a).fn b, fun S => evalMap f S b⟩
  map_sSup S := by
    apply hext
    intro a
    change (f.fn a).fn (B.sSup S) = _
    rw [(f.fn a).map_sSup]
    congr 1
    funext z
    apply propext
    change (∃ b, S b ∧ (f.fn a).fn b = z) ↔
      (∃ g : SupHom A C, (∃ b, S b ∧ _ = g) ∧ g.fn a = z)
    constructor
    · rintro ⟨b, hb, hz⟩
      exact ⟨⟨fun a => (f.fn a).fn b, fun T => evalMap f T b⟩, ⟨b, hb, rfl⟩, hz⟩
    · rintro ⟨g, ⟨b, hb, rfl⟩, hz⟩
      exact ⟨b, hb, hz⟩

def swapE (A B C : SupLat) : SupHom A (ihom B C) ≃ SupHom B (ihom A C) :=
  ⟨swap, swap, fun f => hext fun _ => hext fun _ => rfl, fun f => hext fun _ => hext fun _ => rfl⟩

def charHom (A : SupLat) (a : A.P) : SupHom A dualObj where
  fn x := A.le x a
  map_sSup S := by
    apply propext
    change A.le (A.sSup S) a ↔ ∃ p : Prop, (∀ q : Prop, (∃ x, S x ∧ A.le x a = q) → (p → q)) ∧ p
    constructor
    · intro h
      refine ⟨True, ?_, trivial⟩
      rintro _ ⟨x, hx, rfl⟩ _
      exact A.le_trans (A.le_sSup _ _ hx) h
    · rintro ⟨p, hp, ht⟩
      apply A.sSup_le
      intro x hx
      exact hp _ ⟨x, hx, rfl⟩ ht

def charE (A : SupLat) : (opSupLat A).P ≃ (ihom A dualObj).P where
  toFun := charHom A
  invFun f := (rightAdj f).fn True
  left_inv a := by
    apply A.le_antisymm
    · exact (adj (charHom A a) _ True).1 (A.le_refl _) trivial
    · exact (adj (charHom A a) _ True).2 (fun _ => A.le_refl _)
  right_inv f := hext (by
    intro x
    apply propext
    exact (adj f x True).trans ⟨fun h => h trivial, fun h _ => h⟩)

theorem charOrder (A : SupLat) (a b : (opSupLat A).P) :
    (ihom A dualObj).le (charE A a) (charE A b) ↔ (opSupLat A).le a b := by
  change (∀ x, A.le x b → A.le x a) ↔ A.le b a
  exact ⟨fun h => h b (A.le_refl b), fun h _ hx => A.le_trans hx h⟩

theorem adjOrder {A B : SupLat} (f g : SupHom A B) :
    (ihom (opSupLat B) (opSupLat A)).le (rightAdj f) (rightAdj g) ↔ (ihom A B).le f g := by
  constructor
  · intro h x
    exact (adj f x _).1 (A.le_trans ((adj g x _).2 (B.le_refl _)) (h (g.fn x)))
  · intro h y
    exact (adj f _ y).2 (B.le_trans (h _) ((adj g _ y).1 (A.le_refl _)))

theorem adjOrderBack {A B : SupLat} (f g : SupHom (opSupLat B) (opSupLat A)) :
    (ihom A B).le (back f) (back g) ↔ (ihom (opSupLat B) (opSupLat A)).le f g := by
  rw [← adjOrder, adjback, adjback]

theorem setObstruction : ¬ Nonempty SetSelfDuality := by
  rintro ⟨d⟩
  have h : ∀ x y : d.F Unit, x = y := by
    intro x y
    obtain ⟨f, hf⟩ := (d.homEquiv Unit Unit).surjective (fun _ => x)
    obtain ⟨g, hg⟩ := (d.homEquiv Unit Unit).surjective (fun _ => y)
    have e : f = g := funext fun _ => Subsingleton.elim _ _
    exact congrFun (hf.symm.trans (e ▸ hg)) x
  have e : (fun _ : Unit => true) = (fun _ : Unit => false) :=
    (d.homEquiv Unit Bool).injective (funext fun _ => h _ _)
  exact Bool.noConfusion (congrFun e ())

end OMA.P_mo_362436

open OMA.P_mo_362436

theorem OMA.solution : type_of% @OMA.S_mo_362436.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, setObstruction, ?_⟩
  · intro P
    apply hext
    intro x
    exact P.le_antisymm ((adj (idSupHom P) _ x).1 (P.le_refl _)) ((adj (idSupHom P) x x).2 (P.le_refl _))
  · intro P Q R g f
    apply hext
    intro x
    apply P.le_antisymm
    · apply (adj f _ _).2
      apply (adj g _ _).2
      exact (adj (compSupHom g f) _ x).1 (P.le_refl _)
    · apply (adj (compSupHom g f) _ x).2
      exact (adj g _ x).1 ((adj f _ _).1 (P.le_refl _))
  · intro P Q f x
    exact adj2 f x
  · intro P
    refine ⟨isoHom (charE P).symm (by intro x y; simpa using (charOrder P ((charE P).symm x) ((charE P).symm y)).symm),
      isoHom (charE P) (charOrder P), ?_, ?_⟩
    · exact hext (by intro x; change charE P ((charE P).symm x) = x; simp)
    · exact hext (by intro x; change (charE P).symm (charE P x) = x; simp)
  · intro P Q R
    exact ⟨(flipE (ihom P (opSupLat Q)) R).trans ((swapE (opSupLat R) P (opSupLat Q)).trans
      (postIso P (adjEquiv Q R).symm (adjOrderBack (A := Q) (B := R))))⟩
  · refine ⟨propSupLat, False, True, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      exact (Eq.mp h.symm trivial : False)
    · exact False.elim
    · exact fun h => h trivial
    · exact False.elim
    · exact fun h => h trivial
