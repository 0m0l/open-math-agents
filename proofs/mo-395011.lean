import OMAStatements.S_mo_395011
import Mathlib.Tactic

open OMA.S_mo_395011

namespace OMA.P_mo_395011

section General
variable (D : TriangCat)

theorem transfer {S A B : D.Obj} (p : D.Hom A B) (q : D.Hom B A) (hpq : D.comp p q = D.id B)
    (h : ∀ f : D.Hom S A, f = D.zero S A) (g : D.Hom S B) : g = D.zero S B := by
  have e : g = D.comp p (D.comp q g) := by rw [← D.comp_assoc, hpq, D.id_comp]
  rw [e, h (D.comp q g), D.comp_zero]

theorem retract_perp {S X Y : D.Obj} {I : Int → Prop} (s : D.Hom X Y) (r : D.Hom Y X)
    (hrs : D.comp r s = D.id X) (hY : Perp D S I Y) : Perp D S I X := by
  intro i hi f
  refine transfer D (D.shiftMap i r) (D.shiftMap i s) ?_ (hY i hi) f
  rw [← D.shiftMap_comp, hrs, D.shiftMap_id]

theorem zero_of_shift0 {S Y : D.Obj} (h : ∀ f : D.Hom S (D.shift 0 Y), f = D.zero _ _)
    (g : D.Hom S Y) : g = D.zero S Y :=
  transfer D (D.shiftZeroFwd Y) (D.shiftZeroInv Y) (D.shiftZero_right Y) h g

theorem aisle {S X : D.Obj} (hS : IsSilting D S)
    (hX : ∀ Y, Perp D S (fun i => i ≤ 0) Y → ∀ g : D.Hom X Y, g = D.zero X Y) :
    Perp D S (fun i => i > 0) X := by
  obtain ⟨-, -, -, htr⟩ := hS
  obtain ⟨UX, VX, hU, hV, u, v, w, hT⟩ := htr X
  obtain ⟨h, hh⟩ := D.tr_exact_hom hT (D.id X) (by rw [D.comp_id, hX VX hV v])
  exact retract_perp D h u hh hU

theorem part1 (S : D.Obj) (hS : IsSilting D S) : Perp D S (fun i => i > 0) S := by
  apply aisle D hS
  intro Y hY g
  exact zero_of_shift0 D (hY 0 (le_refl _)) g

theorem part3 (S X : D.Obj) :
    (Perp D S (fun i => i > 0) X ∧ Perp D S (fun i => i ≤ 0) (D.shift (-1) X)) ↔
      Perp D S (fun i => i ≠ 0) X := by
  constructor
  · rintro ⟨hU, hV⟩ i (hi : i ≠ 0) f
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + -1 := ⟨i + 1, by omega⟩
      exact transfer D (D.shiftAddFwd j (-1) X) (D.shiftAddInv j (-1) X)
        (D.shiftAdd_right j (-1) X) (hV j (show j ≤ 0 by omega)) f
    · exact hU i hgt f
  · intro h
    refine ⟨fun i (hi : i > 0) f => h i (show i ≠ 0 by omega) f, fun i (hi : i ≤ 0) f => ?_⟩
    exact transfer D (D.shiftAddInv i (-1) X) (D.shiftAddFwd i (-1) X)
      (D.shiftAdd_left i (-1) X) (h (i + -1) (show i + -1 ≠ 0 by omega)) f

theorem inAdd_self (S : D.Obj) : InAdd D S S :=
  ⟨PUnit, D.inl (F := fun _ => S) PUnit.unit, D.desc (fun _ => D.id S), D.desc_inl _ _⟩

theorem coprod_left_orth (S : D.Obj) (hS : IsSilting D S) (I : Type) :
    Perp D S (fun i => i > 0) (D.coprod I (fun _ => S)) := by
  have h1 := part1 D S hS
  have hS' := hS
  obtain ⟨-, -, horth, -⟩ := hS'
  apply aisle D hS
  intro Y hY g
  have hSY : ∀ f : D.Hom S Y, f = D.zero S Y := fun f => horth S Y h1 hY f
  rw [D.desc_unique (fun _ => D.zero S Y) g (fun j => hSY _),
      D.desc_unique (fun _ => D.zero S Y) (D.zero _ Y) (fun j => D.zero_comp _)]

theorem isoL (m n : Int) (h : m + n = 0) : ∃ (e : ∀ X, D.Hom (D.shift m (D.shift n X)) X)
    (e' : ∀ X, D.Hom X (D.shift m (D.shift n X))),
    (∀ X, D.comp (e X) (e' X) = D.id X) ∧ (∀ X, D.comp (e' X) (e X) = D.id _) ∧
    (∀ X Y (f : D.Hom X Y), D.comp (e Y) (D.shiftMap m (D.shiftMap n f)) = D.comp f (e X)) := by
  have Z : ∀ p : Int, p = 0 → ∃ (z : ∀ X, D.Hom (D.shift p X) X) (z' : ∀ X, D.Hom X (D.shift p X)),
      (∀ X, D.comp (z X) (z' X) = D.id X) ∧ (∀ X, D.comp (z' X) (z X) = D.id _) ∧
      (∀ X Y (f : D.Hom X Y), D.comp (z Y) (D.shiftMap p f) = D.comp f (z X)) := by
    rintro p rfl
    exact ⟨D.shiftZeroFwd, D.shiftZeroInv, D.shiftZero_right, D.shiftZero_left,
      fun X Y f => D.shiftZero_nat f⟩
  obtain ⟨z, z', h1, h2, h3⟩ := Z (m + n) h
  refine ⟨fun X => D.comp (z X) (D.shiftAddFwd m n X),
    fun X => D.comp (D.shiftAddInv m n X) (z' X), ?_, ?_, ?_⟩
  · intro X
    dsimp only
    rw [D.comp_assoc, ← D.comp_assoc (D.shiftAddFwd m n X), D.shiftAdd_right, D.id_comp, h1]
  · intro X
    dsimp only
    rw [D.comp_assoc, ← D.comp_assoc (z' X), h2, D.id_comp, D.shiftAdd_left]
  · intro X Y f
    dsimp only
    rw [D.comp_assoc, D.shiftAdd_nat, ← D.comp_assoc, h3, D.comp_assoc]

theorem inv_nat (m n : Int) (e : ∀ X, D.Hom (D.shift m (D.shift n X)) X)
    (e' : ∀ X, D.Hom X (D.shift m (D.shift n X)))
    (h1 : ∀ X, D.comp (e X) (e' X) = D.id X) (h2 : ∀ X, D.comp (e' X) (e X) = D.id _)
    (h3 : ∀ X Y (f : D.Hom X Y), D.comp (e Y) (D.shiftMap m (D.shiftMap n f)) = D.comp f (e X))
    (X Y : D.Obj) (f : D.Hom X Y) :
    D.comp (e' Y) f = D.comp (D.shiftMap m (D.shiftMap n f)) (e' X) := by
  calc D.comp (e' Y) f = D.comp (e' Y) (D.comp (D.comp f (e X)) (e' X)) := by
        rw [D.comp_assoc, h1, D.comp_id]
    _ = D.comp (e' Y) (D.comp (D.comp (e Y) (D.shiftMap m (D.shiftMap n f))) (e' X)) := by
        rw [h3]
    _ = D.comp (D.comp (e' Y) (e Y)) (D.comp (D.shiftMap m (D.shiftMap n f)) (e' X)) := by
        simp only [D.comp_assoc]
    _ = _ := by rw [h2, D.id_comp]

theorem retract_shift (S : D.Obj) (k : Int) (C C' : D.Obj)
    (e : ∀ X, D.Hom (D.shift k (D.shift (-k) X)) X)
    (e' : ∀ X, D.Hom X (D.shift k (D.shift (-k) X)))
    (he1 : ∀ X, D.comp (e X) (e' X) = D.id X)
    (he3 : ∀ X Y (f : D.Hom X Y), D.comp (e Y) (D.shiftMap k (D.shiftMap (-k) f)) = D.comp f (e X))
    (n : ∀ X, D.Hom (D.shift (-k) (D.shift k X)) X)
    (n' : ∀ X, D.Hom X (D.shift (-k) (D.shift k X)))
    (hn2 : ∀ X, D.comp (n' X) (n X) = D.id _)
    (φ : D.Hom C' (D.shift k C)) (ρ : D.Hom C (D.shift (-k) C'))
    (key : D.comp (D.shiftMap (-k) φ) ρ = n' C)
    (hC' : ∀ h : D.Hom S C', h = D.zero S C') (g : D.Hom S (D.shift k C)) : g = D.zero _ _ := by
  have hθ : D.comp φ (D.comp (e C') (D.shiftMap k ρ)) =
      D.comp (e (D.shift k C)) (D.shiftMap k (n' C)) := by
    rw [← D.comp_assoc, ← he3, D.comp_assoc, ← D.shiftMap_comp, key]
  have hθinv : D.comp (D.comp (e (D.shift k C)) (D.shiftMap k (n' C)))
      (D.comp (D.shiftMap k (n C)) (e' (D.shift k C))) = D.id _ := by
    rw [D.comp_assoc, ← D.comp_assoc (D.shiftMap k (n' C)), ← D.shiftMap_comp, hn2,
      D.shiftMap_id, D.id_comp, he1]
  have hg : g = D.comp φ (D.comp (D.comp (e C') (D.shiftMap k ρ))
      (D.comp (D.comp (D.shiftMap k (n C)) (e' (D.shift k C))) g)) := by
    rw [← D.comp_assoc φ, ← D.comp_assoc, hθ, hθinv, D.id_comp]
  rw [hg, hC' (D.comp (D.comp (e C') (D.shiftMap k ρ)) (D.comp (D.comp (D.shiftMap k (n C)) (e' (D.shift k C))) g)), D.comp_zero]

theorem coprod_neg (S : D.Obj) (hc : IsCompactObj D S)
    (hneg : ∀ i : Int, i < 0 → ∀ f : D.Hom S (D.shift i S), f = D.zero S (D.shift i S))
    (I : Type) (k : Int) (hk : k < 0) (g : D.Hom S (D.shift k (D.coprod I (fun _ => S)))) :
    g = D.zero _ _ := by
  obtain ⟨e, e', he1, -, he3⟩ := isoL D k (-k) (by omega)
  obtain ⟨n, n', hn1, hn2, hn3⟩ := isoL D (-k) k (by omega)
  have hn4 := inv_nat D (-k) k n n' hn1 hn2 hn3
  have hC' : ∀ h : D.Hom S (D.coprod I (fun _ => D.shift k S)), h = D.zero _ _ := by
    intro h
    obtain ⟨l, g', hg'⟩ := hc I (fun _ => D.shift k S) h
    obtain ⟨proj, hproj⟩ := D.finCoprod_ext l.length (fun q => (fun _ => D.shift k S) (l.get q))
    have h0 : g' = D.zero _ _ := hproj S g' (fun q => hneg k hk _)
    rw [← hg', h0, D.comp_zero]
  obtain ⟨φ, hφ⟩ : ∃ φ : D.Hom (D.coprod I (fun _ => D.shift k S))
      (D.shift k (D.coprod I (fun _ => S))),
      ∀ j, D.comp φ (D.inl j) = D.shiftMap k (D.inl (F := fun _ => S) j) := ⟨_, D.desc_inl _⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : D.Hom (D.coprod I (fun _ => S))
      (D.shift (-k) (D.coprod I (fun _ => D.shift k S))),
      ∀ j, D.comp ρ (D.inl j) =
        D.comp (D.shiftMap (-k) (D.inl (F := fun _ => D.shift k S) j)) (n' S) :=
    ⟨_, D.desc_inl _⟩
  have key : D.comp (D.shiftMap (-k) φ) ρ = n' _ := by
    have hF : ∀ j : I, D.comp (D.comp (D.shiftMap (-k) φ) ρ) (D.inl j) =
        D.comp (D.shiftMap (-k) (D.shiftMap k (D.inl (F := fun _ => S) j))) (n' S) := by
      intro j
      rw [D.comp_assoc, hρ, ← D.comp_assoc, ← D.shiftMap_comp, hφ]
    rw [D.desc_unique _ _ hF, D.desc_unique _ (n' _) (fun j => hn4 S (D.coprod I fun _ => S) (D.inl (F := fun _ => S) j))]
  exact retract_shift D S k _ _ e e' he1 he3 n n' hn2 φ ρ key hC' g

theorem part2 (S : D.Obj) (hc : IsCompactObj D S) (hS : IsSilting D S) :
    IsTilting D S ↔
      ∀ i : Int, i < 0 → ∀ f : D.Hom S (D.shift i S), f = D.zero S (D.shift i S) := by
  constructor
  · rintro ⟨-, hA⟩ i hi f
    exact hA S (inAdd_self D S) i (ne_of_lt hi) f
  · intro hneg
    refine ⟨hS, ?_⟩
    rintro X ⟨I, s, r, hrs⟩
    apply retract_perp D s r hrs
    intro i (hi : i ≠ 0) g
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact coprod_neg D S hc hneg I i hlt g
    · exact coprod_left_orth D S hS I i hgt g

end General

/-! A concrete model: graded sets with partial maps that may raise the index by one. -/

structure GObj : Type 1 where
  car : Type
  deg : car → Int

def Good {A B : Type} (dA : A → Int) (dB : B → Int) (f : A → Option (B ⊕ B)) : Prop :=
  ∀ a b, (f a = some (Sum.inl b) → dB b = dA a) ∧ (f a = some (Sum.inr b) → dB b = dA a + 1)

def GHom (X Y : GObj) : Type := {f : X.car → Option (Y.car ⊕ Y.car) // Good X.deg Y.deg f}

def Lk {C : Type} : C ⊕ C → Option (C ⊕ C) := Sum.elim (fun c => some (Sum.inr c)) (fun _ => none)

def kont {B C : Type} (g : B → Option (C ⊕ C)) : B ⊕ B → Option (C ⊕ C) :=
  Sum.elim g (fun b => (g b).bind Lk)

def compF {A B C : Type} (g : B → Option (C ⊕ C)) (f : A → Option (B ⊕ B)) :
    A → Option (C ⊕ C) := fun a => (f a).bind (kont g)

theorem compF_assoc {A B C E : Type} (h : C → Option (E ⊕ E)) (g : B → Option (C ⊕ C))
    (f : A → Option (B ⊕ B)) : compF h (compF g f) = compF (compF h g) f := by
  funext a
  show ((f a).bind (kont g)).bind (kont h) = (f a).bind (kont (compF h g))
  rcases f a with _ | (b | b)
  · rfl
  · rfl
  · show ((g b).bind Lk).bind (kont h) = ((g b).bind (kont h)).bind Lk
    rcases g b with _ | (c | c)
    · rfl
    · rfl
    · show none = ((h c).bind Lk).bind Lk
      rcases h c with _ | (e | e) <;> rfl

theorem compF_id_left {A B : Type} (f : A → Option (B ⊕ B)) :
    compF (fun b => some (Sum.inl b)) f = f := by
  funext a
  show (f a).bind (kont _) = f a
  rcases f a with _ | (b | b) <;> rfl

theorem compF_id_right {A B : Type} (g : A → Option (B ⊕ B)) :
    compF g (fun a => some (Sum.inl a)) = g := rfl

theorem compF_zero_left {A B C : Type} (f : A → Option (B ⊕ B)) :
    compF (fun _ => (none : Option (C ⊕ C))) f = fun _ => none := by
  funext a
  show (f a).bind (kont _) = none
  rcases f a with _ | (b | b) <;> rfl

theorem good_comp {A B C : Type} {dA : A → Int} {dB : B → Int} {dC : C → Int}
    {g : B → Option (C ⊕ C)} {f : A → Option (B ⊕ B)} (hg : Good dB dC g) (hf : Good dA dB f) :
    Good dA dC (compF g f) := by
  intro a c
  show ((f a).bind (kont g) = some (Sum.inl c) → dC c = dA a) ∧
    ((f a).bind (kont g) = some (Sum.inr c) → dC c = dA a + 1)
  rcases hfa : f a with _ | (b | b)
  · exact ⟨fun e => (by cases e), fun e => by cases e⟩
  · have hb := (hf a b).1 hfa
    exact ⟨fun e => (by rw [(hg b c).1 e, hb]), fun e => by rw [(hg b c).2 e, hb]⟩
  · have hb := (hf a b).2 hfa
    show ((g b).bind Lk = some (Sum.inl c) → dC c = dA a) ∧
      ((g b).bind Lk = some (Sum.inr c) → dC c = dA a + 1)
    rcases hgb : g b with _ | (c' | c')
    · exact ⟨fun e => (by cases e), fun e => by cases e⟩
    · have hc := (hg b c').1 hgb
      exact ⟨fun e => (by cases e), fun e => by cases e; rw [hc, hb]⟩
    · exact ⟨fun e => (by cases e), fun e => by cases e⟩

theorem good_congr {A B : Type} {dA dA' : A → Int} {dB dB' : B → Int} {f : A → Option (B ⊕ B)}
    (c : Int) (h : Good dA dB f) (hA : ∀ a, dA' a = dA a + c) (hB : ∀ b, dB' b = dB b + c) :
    Good dA' dB' f := by
  intro a b
  constructor
  · intro e; rw [hA, hB, (h a b).1 e]
  · intro e; rw [hA, hB, (h a b).2 e]; omega

theorem good_id {A : Type} (dA : A → Int) : Good dA dA (fun a => some (Sum.inl a)) :=
  fun _ _ => ⟨fun e => (by cases e; rfl), fun e => by cases e⟩

theorem good_zero {A B : Type} (dA : A → Int) (dB : B → Int) :
    Good dA dB (fun _ => (none : Option (B ⊕ B))) :=
  fun _ _ => ⟨fun e => (by cases e), fun e => by cases e⟩

def gid (X : GObj) : GHom X X := Subtype.mk (fun x => some (Sum.inl x)) (good_id X.deg)

def gcomp {X Y Z : GObj} (g : GHom Y Z) (f : GHom X Y) : GHom X Z :=
  Subtype.mk (compF g.1 f.1) (good_comp g.2 f.2)

def gzero (X Y : GObj) : GHom X Y := Subtype.mk (fun _ => none) (good_zero X.deg Y.deg)

def gshift (k : Int) (X : GObj) : GObj := GObj.mk X.car (fun x => X.deg x + 3 * k)

def gshiftMap (k : Int) {X Y : GObj} (f : GHom X Y) : GHom (gshift k X) (gshift k Y) :=
  Subtype.mk f.1 (good_congr (3 * k) f.2 (fun _ => rfl) (fun _ => rfl))

def gcoprod (I : Type) (F : I → GObj) : GObj := GObj.mk (Σ i, (F i).car) (fun p => (F p.1).deg p.2)

def ginl {I : Type} {F : I → GObj} (i : I) : GHom (F i) (gcoprod I F) :=
  Subtype.mk (fun x => some (Sum.inl ⟨i, x⟩))
    (fun _ _ => ⟨fun e => (by cases e; rfl), fun e => by cases e⟩)

def gdesc {I : Type} {F : I → GObj} {Y : GObj} (f : ∀ i, GHom (F i) Y) : GHom (gcoprod I F) Y :=
  Subtype.mk (fun p => (f p.1).1 p.2) (fun p b => (f p.1).2 p.2 b)

def LiftM {X Y Z : GObj} (u : GHom X Y) (v : GHom Y Z) : Prop :=
  ∀ (W : GObj) (g : GHom W Y), gcomp v g = gzero W Z → ∃ h : GHom W X, gcomp u h = g

theorem noc {α : Type} {a : α} {x : Option α} (hx : x = some a) (h : x = none) : False := by
  rw [hx] at h
  cases h

theorem lift_pt {W X Y : GObj} (u : GHom X Y) (k : GHom W Y)
    (H : ∀ w, ∃ o : Option (X.car ⊕ X.car),
      (∀ x, (o = some (Sum.inl x) → X.deg x = W.deg w) ∧
        (o = some (Sum.inr x) → X.deg x = W.deg w + 1)) ∧
      o.bind (kont u.1) = k.1 w) : ∃ h : GHom W X, gcomp u h = k := by
  choose o ho1 ho2 using H
  exact ⟨Subtype.mk o (fun w x => ho1 w x), Subtype.ext (funext ho2)⟩

theorem dc_none {A : Type} (dA : A → Int) (n : Int) :
    ∀ x, ((none : Option (A ⊕ A)) = some (Sum.inl x) → dA x = n) ∧
      ((none : Option (A ⊕ A)) = some (Sum.inr x) → dA x = n + 1) :=
  fun _ => ⟨fun e => (by cases e), fun e => by cases e⟩

theorem dc_inl {A : Type} (dA : A → Int) (n : Int) (z : A) (h : dA z = n) :
    ∀ x, ((some (Sum.inl z) : Option (A ⊕ A)) = some (Sum.inl x) → dA x = n) ∧
      ((some (Sum.inl z) : Option (A ⊕ A)) = some (Sum.inr x) → dA x = n + 1) :=
  fun _ => ⟨fun e => (by cases e; exact h), fun e => by cases e⟩

theorem dc_inr {A : Type} (dA : A → Int) (n : Int) (z : A) (h : dA z = n + 1) :
    ∀ x, ((some (Sum.inr z) : Option (A ⊕ A)) = some (Sum.inl x) → dA x = n) ∧
      ((some (Sum.inr z) : Option (A ⊕ A)) = some (Sum.inr x) → dA x = n + 1) :=
  fun _ => ⟨fun e => (by cases e), fun e => by cases e; exact h⟩

theorem liftShift {X Y Z : GObj} {u : GHom X Y} {v : GHom Y Z} (h : LiftM u v) :
    LiftM (gshiftMap 1 u) (gshiftMap 1 v) := by
  intro W g hg
  let W' : GObj := GObj.mk W.car (fun w => W.deg w - 3)
  let g' : GHom W' Y := Subtype.mk g.1 (good_congr (-3) g.2
    (fun a => by show W.deg a - 3 = W.deg a + -3; omega)
    (fun b => by show Y.deg b = Y.deg b + 3 * 1 + -3; omega))
  have hg' : gcomp v g' = gzero W' Z := Subtype.ext (by have := congrArg Subtype.val hg; exact this)
  obtain ⟨h', hh'⟩ := h W' g' hg'
  refine ⟨Subtype.mk h'.1 (good_congr 3 h'.2 (fun a => by show W.deg a = W.deg a - 3 + 3; omega)
    (fun b => rfl)), Subtype.ext (by have := congrArg Subtype.val hh'; exact this)⟩

def gcone (X Y : GObj) : GObj := GObj.mk (Y.car ⊕ X.car) (Sum.elim Y.deg (fun x => X.deg x + 3 * 1))

def coneG (X Y : GObj) : GHom Y (gcone X Y) :=
  Subtype.mk (fun y => some (Sum.inl (Sum.inl y)))
    (fun _ _ => ⟨fun e => (by cases e; rfl), fun e => by cases e⟩)

def coneH (X Y : GObj) : GHom (gcone X Y) (gshift 1 X) :=
  Subtype.mk (Sum.elim (fun _ => none) (fun x => some (Sum.inl x))) (by
    rintro (y | x) b
    · exact ⟨fun e => (by cases e), fun e => by cases e⟩
    · exact ⟨fun e => (by cases e; rfl), fun e => by cases e⟩)

theorem cone_lift1 {X Y : GObj} (f : GHom X Y) : LiftM f (coneG X Y) := by
  intro W k hk
  refine ⟨gzero W X, ?_⟩
  apply Subtype.ext
  funext w
  have hkw : (k.1 w).bind (kont (coneG X Y).1) = none := congrFun (congrArg Subtype.val hk) w
  rcases hx : k.1 w with _ | (y | y)
  · rfl
  · rw [hx] at hkw; exact (noc rfl hkw).elim
  · rw [hx] at hkw; exact (noc rfl hkw).elim

theorem cone_lift2 (X Y : GObj) : LiftM (coneG X Y) (coneH X Y) := by
  intro W k hk
  apply lift_pt
  intro w
  have hkw : (k.1 w).bind (kont (coneH X Y).1) = none := congrFun (congrArg Subtype.val hk) w
  have hd := k.2 w
  rcases hx : k.1 w with _ | ((y | x) | (y | x))
  · exact ⟨none, dc_none _ _, rfl⟩
  · exact ⟨some (Sum.inl y), dc_inl _ _ _ ((hd _).1 hx), rfl⟩
  · rw [hx] at hkw; exact (noc rfl hkw).elim
  · exact ⟨some (Sum.inr y), dc_inr _ _ _ ((hd _).2 hx), rfl⟩
  · rw [hx] at hkw; exact (noc rfl hkw).elim

theorem cone_lift3 {X Y : GObj} (f : GHom X Y) : LiftM (coneH X Y) (gshiftMap 1 f) := by
  intro W k _
  apply lift_pt
  intro w
  have hd := k.2 w
  rcases hx : k.1 w with _ | (x | x)
  · exact ⟨none, dc_none _ _, rfl⟩
  · exact ⟨some (Sum.inl (Sum.inr x)), dc_inl _ _ _ ((hd _).1 hx), rfl⟩
  · exact ⟨some (Sum.inr (Sum.inr x)), dc_inr _ _ _ ((hd _).2 hx), rfl⟩

theorem gfin_ext (n : Nat) (F : Fin n → GObj) :
    ∃ proj : ∀ k : Fin n, GHom (gcoprod (Fin n) F) (F k),
      ∀ (W : GObj) (f : GHom W (gcoprod (Fin n) F)),
        (∀ k : Fin n, gcomp (proj k) f = gzero W (F k)) → f = gzero W (gcoprod (Fin n) F) := by
  classical
  refine ⟨fun k => Subtype.mk (fun p => if h : p.1 = k then some (Sum.inl (h ▸ p.2)) else none) ?_, ?_⟩
  · rintro ⟨j, x⟩ b
    by_cases h : j = k
    · subst h
      dsimp only
      rw [dif_pos rfl]
      exact ⟨fun e => (by cases e; rfl), fun e => by cases e⟩
    · dsimp only
      rw [dif_neg h]
      exact ⟨fun e => (by cases e), fun e => by cases e⟩
  · intro W f hf
    apply Subtype.ext
    funext w
    rcases hx : f.1 w with _ | (⟨j, x⟩ | ⟨j, x⟩)
    · rfl
    · exfalso
      have := congrFun (congrArg Subtype.val (hf j)) w
      change (f.1 w).bind _ = none at this
      rw [hx] at this
      change (if h : j = j then some (Sum.inl (h ▸ x)) else none) = none at this
      rw [dif_pos rfl] at this
      exact noc rfl this
    · exfalso
      have := congrFun (congrArg Subtype.val (hf j)) w
      change (f.1 w).bind _ = none at this
      rw [hx] at this
      change (Option.bind (if h : j = j then some (Sum.inl (h ▸ x)) else none) Lk) = none at this
      rw [dif_pos rfl] at this
      exact noc rfl this

def GD : TriangCat where
  Obj := GObj
  Hom := GHom
  id := gid
  comp := gcomp
  id_comp f := Subtype.ext (compF_id_left f.1)
  comp_id f := Subtype.ext (compF_id_right f.1)
  comp_assoc h g f := Subtype.ext (compF_assoc h.1 g.1 f.1).symm
  zero := gzero
  comp_zero _ := rfl
  zero_comp f := Subtype.ext (compF_zero_left f.1)
  shift := gshift
  shiftMap k _ _ f := gshiftMap k f
  shiftMap_id _ _ := rfl
  shiftMap_comp _ _ _ _ _ _ := rfl
  shiftMap_zero _ _ _ := rfl
  shiftZeroFwd X := Subtype.mk (fun x => some (Sum.inl x)) (good_congr 0 (good_id X.deg)
    (fun a => by show X.deg a + 3 * 0 = X.deg a + 0; omega) (fun b => by omega))
  shiftZeroInv X := Subtype.mk (fun x => some (Sum.inl x)) (good_congr 0 (good_id X.deg)
    (fun a => by omega) (fun b => by show X.deg b + 3 * 0 = X.deg b + 0; omega))
  shiftZero_left _ := rfl
  shiftZero_right _ := rfl
  shiftZero_nat f := Subtype.ext ((compF_id_left f.1).trans (compF_id_right f.1).symm)
  shiftAddFwd m n X := Subtype.mk (fun x => some (Sum.inl x)) (good_congr (3 * (m + n))
    (good_id X.deg) (fun a => by show X.deg a + 3 * n + 3 * m = X.deg a + 3 * (m + n); omega)
    (fun b => rfl))
  shiftAddInv m n X := Subtype.mk (fun x => some (Sum.inl x)) (good_congr (3 * (m + n))
    (good_id X.deg) (fun a => rfl)
    (fun b => by show X.deg b + 3 * n + 3 * m = X.deg b + 3 * (m + n); omega))
  shiftAdd_left _ _ _ := rfl
  shiftAdd_right _ _ _ := rfl
  shiftAdd_nat _ _ _ _ f := Subtype.ext ((compF_id_left f.1).trans (compF_id_right f.1).symm)
  coprod := gcoprod
  inl i := ginl i
  desc f := gdesc f
  desc_inl _ _ := rfl
  desc_unique f g h := Subtype.ext (funext fun p => congrFun (congrArg Subtype.val (h p.1)) p.2)
  finCoprod_ext := gfin_ext
  DistTriangle X Y Z u v w := LiftM u v ∧ LiftM v w ∧ LiftM w (gshiftMap 1 u)
  tr1_cone {X Y} f := ⟨gcone X Y, coneG X Y, coneH X Y, cone_lift1 f, cone_lift2 X Y, cone_lift3 f⟩
  tr2_rot hT := ⟨hT.2.1, hT.2.2, liftShift hT.1⟩
  tr_exact_hom hT g hg := hT.1 _ g hg

theorem perp_iff (S Y : GObj) (I : Int → Prop) :
    Perp GD S I Y ↔ ∀ i, I i → ∀ s y, Y.deg y + 3 * i ≠ S.deg s ∧ Y.deg y + 3 * i ≠ S.deg s + 1 := by
  classical
  constructor
  · intro h i hi s y
    constructor
    · intro e
      have hf := h i hi (Subtype.mk (fun s' => if s' = s then some (Sum.inl y) else none) (by
        intro a b
        by_cases has : a = s
        · subst has
          dsimp only
          rw [if_pos rfl]
          exact ⟨fun e' => (by cases e'; exact e), fun e' => by cases e'⟩
        · dsimp only
          rw [if_neg has]
          exact ⟨fun e' => (by cases e'), fun e' => by cases e'⟩))
      have := congrFun (congrArg Subtype.val hf) s
      change (if s = s then some (Sum.inl y) else none) = none at this
      rw [if_pos rfl] at this
      exact noc rfl this
    · intro e
      have hf := h i hi (Subtype.mk (fun s' => if s' = s then some (Sum.inr y) else none) (by
        intro a b
        by_cases has : a = s
        · subst has
          dsimp only
          rw [if_pos rfl]
          exact ⟨fun e' => (by cases e'), fun e' => by cases e'; exact e⟩
        · dsimp only
          rw [if_neg has]
          exact ⟨fun e' => (by cases e'), fun e' => by cases e'⟩))
      have := congrFun (congrArg Subtype.val hf) s
      change (if s = s then some (Sum.inr y) else none) = none at this
      rw [if_pos rfl] at this
      exact noc rfl this
  · intro h i hi f
    apply Subtype.ext
    funext s
    rcases hfs : f.1 s with _ | (y | y)
    · rfl
    · exact absurd ((f.2 s y).1 hfs) (h i hi s y).1
    · exact absurd ((f.2 s y).2 hfs) (h i hi s y).2

theorem compact_bool (d : Bool → Int) : IsCompactObj GD (GObj.mk Bool d) := by
  classical
  intro I F f
  by_cases hI : Nonempty I
  · obtain ⟨i0⟩ := hI
    let ι : Bool → I := fun s => ((f.1 s).map (Sum.elim Sigma.fst Sigma.fst)).getD i0
    refine ⟨[ι false, ι true], ?_⟩
    have hk : ∀ s, ∃ k : Fin [ι false, ι true].length, [ι false, ι true].get k = ι s := by
      intro s
      cases s
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, rfl⟩
      · exact ⟨⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩, rfl⟩
    apply lift_pt
    intro s
    obtain ⟨k, hks⟩ := hk s
    have hdeg := f.2 s
    rcases hfs : f.1 s with _ | (⟨i, x⟩ | ⟨i, x⟩)
    · exact ⟨none, dc_none _ _, rfl⟩
    · have hi : ι s = i := by
        show ((f.1 s).map (Sum.elim Sigma.fst Sigma.fst)).getD i0 = i
        rw [hfs]; rfl
      rw [hi] at hks
      subst hks
      exact ⟨some (Sum.inl ⟨k, x⟩), dc_inl _ _ _ ((hdeg _).1 hfs), rfl⟩
    · have hi : ι s = i := by
        show ((f.1 s).map (Sum.elim Sigma.fst Sigma.fst)).getD i0 = i
        rw [hfs]; rfl
      rw [hi] at hks
      subst hks
      exact ⟨some (Sum.inr ⟨k, x⟩), dc_inr _ _ _ ((hdeg _).2 hfs), rfl⟩
  · refine ⟨[], gzero _ _, ?_⟩
    apply Subtype.ext
    funext s
    rcases hfs : f.1 s with _ | (⟨i, x⟩ | ⟨i, x⟩)
    · rfl
    · exact absurd ⟨i⟩ hI
    · exact absurd ⟨i⟩ hI

/-! Model 1: `S = X_0 ⊕ X_4`, silting but not tilting. -/

def S1 : GObj := GObj.mk Bool (fun b => cond b 4 0)

theorem U1_iff (X : GObj) :
    Perp GD S1 (fun i => i > 0) X ↔ ∀ x, X.deg x = 0 ∨ 3 ≤ X.deg x := by
  rw [perp_iff]
  constructor
  · intro h x
    have h3 : X.deg x + 3 * 1 ≠ 4 ∧ X.deg x + 3 * 1 ≠ 4 + 1 := h 1 (by norm_num) true x
    by_cases hd : X.deg x ≤ -1
    · have h1 : X.deg x + 3 * ((2 - X.deg x) / 3) ≠ 0 ∧
          X.deg x + 3 * ((2 - X.deg x) / 3) ≠ 0 + 1 :=
        h ((2 - X.deg x) / 3) (by show (2 - X.deg x) / 3 > 0; omega) false x
      have h2 : X.deg x + 3 * ((2 - X.deg x) / 3 + 1) ≠ 4 ∧
          X.deg x + 3 * ((2 - X.deg x) / 3 + 1) ≠ 4 + 1 :=
        h ((2 - X.deg x) / 3 + 1) (by show (2 - X.deg x) / 3 + 1 > 0; omega) true x
      omega
    · omega
  · intro h i hi s x
    have hx := h x
    have hi' : i > 0 := hi
    cases s
    · show X.deg x + 3 * i ≠ 0 ∧ X.deg x + 3 * i ≠ 0 + 1
      omega
    · show X.deg x + 3 * i ≠ 4 ∧ X.deg x + 3 * i ≠ 4 + 1
      omega

theorem V1_iff (X : GObj) :
    Perp GD S1 (fun i => i ≤ 0) X ↔ ∀ x, X.deg x < 0 ∨ X.deg x = 2 := by
  rw [perp_iff]
  constructor
  · intro h x
    have h0 : X.deg x + 3 * 0 ≠ 0 ∧ X.deg x + 3 * 0 ≠ 0 + 1 := h 0 (le_refl _) false x
    by_cases hd : 3 ≤ X.deg x
    · have h1 : X.deg x + 3 * (-((X.deg x - 3) / 3)) ≠ 4 ∧
          X.deg x + 3 * (-((X.deg x - 3) / 3)) ≠ 4 + 1 :=
        h (-((X.deg x - 3) / 3)) (by show -((X.deg x - 3) / 3) ≤ 0; omega) true x
      have h2 : X.deg x + 3 * (-((X.deg x - 3) / 3) - 1) ≠ 0 ∧
          X.deg x + 3 * (-((X.deg x - 3) / 3) - 1) ≠ 0 + 1 :=
        h (-((X.deg x - 3) / 3) - 1) (by show -((X.deg x - 3) / 3) - 1 ≤ 0; omega) false x
      omega
    · omega
  · intro h i hi s x
    have hx := h x
    have hi' : i ≤ 0 := hi
    cases s
    · show X.deg x + 3 * i ≠ 0 ∧ X.deg x + 3 * i ≠ 0 + 1
      omega
    · show X.deg x + 3 * i ≠ 4 ∧ X.deg x + 3 * i ≠ 4 + 1
      omega

def tU (X : GObj) : GObj :=
  GObj.mk ({x : X.car // X.deg x = 0 ∨ 3 ≤ X.deg x} ⊕ {x : X.car // X.deg x = 1})
    (Sum.elim (fun p => X.deg p.1) (fun _ => 0))

def tV (X : GObj) : GObj :=
  GObj.mk ({x : X.car // X.deg x < 0 ∨ X.deg x = 2} ⊕ {x : X.car // X.deg x = 1})
    (Sum.elim (fun p => X.deg p.1) (fun _ => 2))

def tu (X : GObj) : GHom (tU X) X :=
  Subtype.mk (Sum.elim (fun p => some (Sum.inl p.1)) (fun p => some (Sum.inr p.1))) (by
    rintro (p | p) b
    · exact ⟨fun e => (by cases e; rfl), fun e => by cases e⟩
    · exact ⟨fun e => (by cases e), fun e => by cases e; have := p.2; show X.deg p.1 = 0 + 1; omega⟩)

def tv (X : GObj) : GHom X (tV X) :=
  Subtype.mk (fun x => if h : X.deg x < 0 ∨ X.deg x = 2 then some (Sum.inl (Sum.inl ⟨x, h⟩))
    else if h' : X.deg x = 1 then some (Sum.inr (Sum.inr ⟨x, h'⟩)) else none) (by
    intro x b
    by_cases h : X.deg x < 0 ∨ X.deg x = 2
    · simp only [dif_pos h]
      exact ⟨fun e => (by cases e; rfl), fun e => by cases e⟩
    · simp only [dif_neg h]
      by_cases h' : X.deg x = 1
      · simp only [dif_pos h']
        exact ⟨fun e => (by cases e), fun e => by cases e; show (2:Int) = X.deg x + 1; omega⟩
      · simp only [dif_neg h']
        exact ⟨fun e => (by cases e), fun e => by cases e⟩)

def tw (X : GObj) : GHom (tV X) (gshift 1 (tU X)) :=
  Subtype.mk (Sum.elim (fun _ => none) (fun p => some (Sum.inr (Sum.inr p)))) (by
    rintro (p | p) b
    · exact ⟨fun e => (by cases e), fun e => by cases e⟩
    · exact ⟨fun e => (by cases e), fun e => by cases e; show (0:Int) + 3 * 1 = 2 + 1; norm_num⟩)

theorem tv_pv (X : GObj) (p : {x : X.car // X.deg x < 0 ∨ X.deg x = 2}) :
    (tv X).1 p.1 = some (Sum.inl (Sum.inl p)) := by
  simp only [tv, dif_pos p.2]
  rfl

theorem tv_one (X : GObj) (p : {x : X.car // X.deg x = 1}) :
    (tv X).1 p.1 = some (Sum.inr (Sum.inr p)) := by
  have := p.2
  simp only [tv, dif_neg (show ¬ (X.deg p.1 < 0 ∨ X.deg p.1 = 2) by omega), dif_pos p.2]
  rfl

theorem tv_cases (X : GObj) (x : X.car) :
    (∃ p : {x : X.car // X.deg x < 0 ∨ X.deg x = 2}, p.1 = x) ∨
    (∃ p : {x : X.car // X.deg x = 1}, p.1 = x) ∨ (X.deg x = 0 ∨ 3 ≤ X.deg x) := by
  by_cases h : X.deg x < 0 ∨ X.deg x = 2
  · exact Or.inl ⟨⟨x, h⟩, rfl⟩
  · by_cases h' : X.deg x = 1
    · exact Or.inr (Or.inl ⟨⟨x, h'⟩, rfl⟩)
    · exact Or.inr (Or.inr (by omega))

theorem lift1 (X : GObj) : LiftM (tu X) (tv X) := by
  intro W k hk
  apply lift_pt
  intro w
  have hkw : (k.1 w).bind (kont (tv X).1) = none := congrFun (congrArg Subtype.val hk) w
  have hd := k.2 w
  rcases hx : k.1 w with _ | (x | x)
  · exact ⟨none, dc_none _ _, rfl⟩
  · rw [hx] at hkw
    change (tv X).1 x = none at hkw
    rcases tv_cases X x with ⟨p, rfl⟩ | ⟨p, rfl⟩ | hU
    · rw [tv_pv] at hkw; exact (noc rfl hkw).elim
    · rw [tv_one] at hkw; exact (noc rfl hkw).elim
    · exact ⟨some (Sum.inl (Sum.inl ⟨x, hU⟩)), dc_inl _ _ _ ((hd _).1 hx), rfl⟩
  · rw [hx] at hkw
    change ((tv X).1 x).bind Lk = none at hkw
    rcases tv_cases X x with ⟨p, rfl⟩ | ⟨p, rfl⟩ | hU
    · rw [tv_pv] at hkw; exact (noc rfl hkw).elim
    · have h1 := (hd _).2 hx
      have h2 := p.2
      refine ⟨some (Sum.inl (Sum.inr p)), dc_inl _ _ _ ?_, rfl⟩
      show (0:Int) = W.deg w
      omega
    · exact ⟨some (Sum.inr (Sum.inl ⟨x, hU⟩)), dc_inr _ _ _ ((hd _).2 hx), rfl⟩

theorem lift2 (X : GObj) : LiftM (tv X) (tw X) := by
  intro W k hk
  apply lift_pt
  intro w
  have hkw : (k.1 w).bind (kont (tw X).1) = none := congrFun (congrArg Subtype.val hk) w
  have hd := k.2 w
  rcases hx : k.1 w with _ | ((p | p) | (p | p))
  · exact ⟨none, dc_none _ _, rfl⟩
  · refine ⟨some (Sum.inl p.1), dc_inl _ _ _ ((hd _).1 hx), ?_⟩
    exact tv_pv X p
  · rw [hx] at hkw; exact (noc rfl hkw).elim
  · refine ⟨some (Sum.inr p.1), dc_inr _ _ _ ((hd _).2 hx), ?_⟩
    show ((tv X).1 p.1).bind Lk = _
    rw [tv_pv]; rfl
  · have h1 : (2:Int) = W.deg w + 1 := (hd _).2 hx
    have h2 := p.2
    refine ⟨some (Sum.inl p.1), dc_inl _ _ _ (by omega), ?_⟩
    exact tv_one X p

theorem lift3 (X : GObj) : LiftM (tw X) (gshiftMap 1 (tu X)) := by
  intro W k hk
  apply lift_pt
  intro w
  have hkw : (k.1 w).bind (kont (tu X).1) = none := congrFun (congrArg Subtype.val hk) w
  have hd := k.2 w
  rcases hx : k.1 w with _ | ((p | p) | (p | p))
  · exact ⟨none, dc_none _ _, rfl⟩
  · rw [hx] at hkw; exact (noc rfl hkw).elim
  · rw [hx] at hkw; exact (noc rfl hkw).elim
  · rw [hx] at hkw; exact (noc rfl hkw).elim
  · have h1 : (0:Int) + 3 * 1 = W.deg w + 1 := (hd _).2 hx
    exact ⟨some (Sum.inl (Sum.inr p)), dc_inl _ _ _ (by show (2:Int) = W.deg w; omega), rfl⟩

theorem silting1 : IsSilting GD S1 := by
  unfold IsSilting IsTStructure
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X h
    replace h := (U1_iff _).1 h
    apply (U1_iff _).2
    intro x
    have := h x
    show X.deg x + 3 * 1 = 0 ∨ 3 ≤ X.deg x + 3 * 1
    omega
  · intro Y h
    replace h := (V1_iff _).1 h
    apply (V1_iff _).2
    intro y
    have := h y
    show Y.deg y + 3 * (-1) < 0 ∨ Y.deg y + 3 * (-1) = 2
    omega
  · intro X Y hX hY f
    replace hX := (U1_iff _).1 hX
    replace hY := (V1_iff _).1 hY
    apply Subtype.ext
    funext x
    rcases hfx : f.1 x with _ | (y | y)
    · rfl
    · exfalso
      have h1 := (f.2 x y).1 hfx
      have := hX x
      have := hY y
      omega
    · exfalso
      have h1 := (f.2 x y).2 hfx
      have := hX x
      have := hY y
      omega
  · intro X
    refine ⟨tU X, tV X, ?_, ?_, tu X, tv X, tw X, lift1 X, lift2 X, lift3 X⟩
    · apply (U1_iff _).2
      rintro (p | p)
      · exact p.2
      · exact Or.inl rfl
    · apply (V1_iff _).2
      rintro (p | p)
      · exact p.2
      · exact Or.inr rfl

theorem notTilting1 : ¬ IsTilting GD S1 := by
  rintro ⟨-, hA⟩
  have h := hA S1 (inAdd_self GD S1)
  rw [perp_iff] at h
  have := h (-1) (by norm_num) false true
  exact this.2 (by show (4:Int) + 3 * (-1) = 0 + 1; norm_num)

/-! Model 2: `S = X_0 ⊕ X_1`, tilting. -/

def S2 : GObj := GObj.mk Bool (fun b => cond b 1 0)

theorem S2_deg (s : Bool) : S2.deg s = 0 ∨ S2.deg s = 1 := by
  cases s
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem U2_iff (X : GObj) : Perp GD S2 (fun i => i > 0) X ↔ ∀ x, 0 ≤ X.deg x := by
  rw [perp_iff]
  constructor
  · intro h x
    by_contra hd
    have h1 : X.deg x + 3 * ((2 - X.deg x) / 3) ≠ 0 ∧
        X.deg x + 3 * ((2 - X.deg x) / 3) ≠ 0 + 1 :=
      h ((2 - X.deg x) / 3) (by show (2 - X.deg x) / 3 > 0; omega) false x
    have h2 : X.deg x + 3 * ((2 - X.deg x) / 3) ≠ 1 ∧
        X.deg x + 3 * ((2 - X.deg x) / 3) ≠ 1 + 1 :=
      h ((2 - X.deg x) / 3) (by show (2 - X.deg x) / 3 > 0; omega) true x
    omega
  · intro h i hi s x
    have hx := h x
    have hi' : i > 0 := hi
    have := S2_deg s
    omega

theorem V2_iff (X : GObj) : Perp GD S2 (fun i => i ≤ 0) X ↔ ∀ x, X.deg x < 0 := by
  rw [perp_iff]
  constructor
  · intro h x
    by_contra hd
    have h1 : X.deg x + 3 * (-(X.deg x / 3)) ≠ 0 ∧ X.deg x + 3 * (-(X.deg x / 3)) ≠ 0 + 1 :=
      h (-(X.deg x / 3)) (by show -(X.deg x / 3) ≤ 0; omega) false x
    have h2 : X.deg x + 3 * (-(X.deg x / 3)) ≠ 1 ∧ X.deg x + 3 * (-(X.deg x / 3)) ≠ 1 + 1 :=
      h (-(X.deg x / 3)) (by show -(X.deg x / 3) ≤ 0; omega) true x
    omega
  · intro h i hi s x
    have hx := h x
    have hi' : i ≤ 0 := hi
    have := S2_deg s
    omega

def tU2 (X : GObj) : GObj := GObj.mk {x : X.car // 0 ≤ X.deg x} (fun p => X.deg p.1)

def tV2 (X : GObj) : GObj := GObj.mk {x : X.car // X.deg x < 0} (fun p => X.deg p.1)

def tu2 (X : GObj) : GHom (tU2 X) X :=
  Subtype.mk (fun p => some (Sum.inl p.1)) (fun _ _ => ⟨fun e => (by cases e; rfl), fun e => by cases e⟩)

def tv2 (X : GObj) : GHom X (tV2 X) :=
  Subtype.mk (fun x => if h : X.deg x < 0 then some (Sum.inl ⟨x, h⟩) else none) (by
    intro x b
    by_cases h : X.deg x < 0
    · simp only [dif_pos h]
      exact ⟨fun e => (by cases e; rfl), fun e => by cases e⟩
    · simp only [dif_neg h]
      exact ⟨fun e => (by cases e), fun e => by cases e⟩)

theorem tv2_neg (X : GObj) (p : (tV2 X).car) :
    (tv2 X).1 p.1 = some (Sum.inl p) := by
  simp only [tv2, dif_pos p.2]
  rfl

theorem tv2_nn (X : GObj) (x : X.car) (h : ¬ X.deg x < 0) : (tv2 X).1 x = none := by
  simp only [tv2, dif_neg h]

theorem lift2_1 (X : GObj) : LiftM (tu2 X) (tv2 X) := by
  intro W k hk
  apply lift_pt
  intro w
  have hkw : (k.1 w).bind (kont (tv2 X).1) = none := congrFun (congrArg Subtype.val hk) w
  have hd := k.2 w
  rcases hx : k.1 w with _ | (x | x)
  · exact ⟨none, dc_none _ _, rfl⟩
  · rw [hx] at hkw
    change (tv2 X).1 x = none at hkw
    by_cases h : X.deg x < 0
    · obtain ⟨p, rfl⟩ : ∃ p : {x : X.car // X.deg x < 0}, p.1 = x := ⟨⟨x, h⟩, rfl⟩
      rw [tv2_neg X p] at hkw; exact (noc rfl hkw).elim
    · exact ⟨some (Sum.inl ⟨x, by omega⟩), dc_inl _ _ _ ((hd _).1 hx), rfl⟩
  · rw [hx] at hkw
    change ((tv2 X).1 x).bind Lk = none at hkw
    by_cases h : X.deg x < 0
    · obtain ⟨p, rfl⟩ : ∃ p : {x : X.car // X.deg x < 0}, p.1 = x := ⟨⟨x, h⟩, rfl⟩
      rw [tv2_neg X p] at hkw; exact (noc rfl hkw).elim
    · exact ⟨some (Sum.inr ⟨x, by omega⟩), dc_inr _ _ _ ((hd _).2 hx), rfl⟩

theorem lift2_2 (X : GObj) : LiftM (tv2 X) (gzero (tV2 X) (gshift 1 (tU2 X))) := by
  intro W k _
  apply lift_pt
  intro w
  have hd := k.2 w
  rcases hx : k.1 w with _ | (p | p)
  · exact ⟨none, dc_none _ _, rfl⟩
  · exact ⟨some (Sum.inl p.1), dc_inl _ _ _ ((hd _).1 hx), tv2_neg X p⟩
  · refine ⟨some (Sum.inr p.1), dc_inr _ _ _ ((hd _).2 hx), ?_⟩
    show ((tv2 X).1 p.1).bind Lk = _
    rw [tv2_neg X p]; rfl

theorem lift2_3 (X : GObj) :
    LiftM (gzero (tV2 X) (gshift 1 (tU2 X))) (gshiftMap 1 (tu2 X)) := by
  intro W k hk
  apply lift_pt
  intro w
  have hkw : (k.1 w).bind (kont (tu2 X).1) = none := congrFun (congrArg Subtype.val hk) w
  rcases hx : k.1 w with _ | (p | p)
  · exact ⟨none, dc_none _ _, rfl⟩
  · rw [hx] at hkw; exact (noc rfl hkw).elim
  · rw [hx] at hkw; exact (noc rfl hkw).elim

theorem silting2 : IsSilting GD S2 := by
  unfold IsSilting IsTStructure
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X h
    replace h := (U2_iff _).1 h
    apply (U2_iff _).2
    intro x
    have := h x
    show 0 ≤ X.deg x + 3 * 1
    omega
  · intro Y h
    replace h := (V2_iff _).1 h
    apply (V2_iff _).2
    intro y
    have := h y
    show Y.deg y + 3 * (-1) < 0
    omega
  · intro X Y hX hY f
    replace hX := (U2_iff _).1 hX
    replace hY := (V2_iff _).1 hY
    apply Subtype.ext
    funext x
    rcases hfx : f.1 x with _ | (y | y)
    · rfl
    · exfalso
      have h1 := (f.2 x y).1 hfx
      have := hX x
      have := hY y
      omega
    · exfalso
      have h1 := (f.2 x y).2 hfx
      have := hX x
      have := hY y
      omega
  · intro X
    refine ⟨tU2 X, tV2 X, ?_, ?_, tu2 X, tv2 X, gzero (tV2 X) (gshift 1 (tU2 X)),
      lift2_1 X, lift2_2 X, lift2_3 X⟩
    · apply (U2_iff _).2
      intro p
      exact p.2
    · apply (V2_iff _).2
      intro p
      exact p.2

theorem tilting2 : IsTilting GD S2 := by
  refine (part2 GD S2 (compact_bool _) silting2).2 ?_
  have := (perp_iff S2 S2 (fun i => i < 0)).2 (by
    intro i hi s y
    have hi' : i < 0 := hi
    have := S2_deg s
    have := S2_deg y
    omega)
  exact this

theorem nonzero2 : ∃ f : GD.Hom S2 S2, f ≠ GD.zero S2 S2 := by
  refine ⟨GD.id S2, fun h => ?_⟩
  have := congrFun (congrArg Subtype.val h) false
  exact noc rfl this

end OMA.P_mo_395011

theorem OMA.solution : type_of% @OMA.S_mo_395011.main := by
  refine ⟨fun D S hS => OMA.P_mo_395011.part1 D S hS,
    fun D S hc hS => OMA.P_mo_395011.part2 D S hc hS,
    fun D S _ X => OMA.P_mo_395011.part3 D S X,
    ⟨OMA.P_mo_395011.GD, OMA.P_mo_395011.S1, OMA.P_mo_395011.compact_bool _,
      OMA.P_mo_395011.silting1, OMA.P_mo_395011.notTilting1⟩,
    ⟨OMA.P_mo_395011.GD, OMA.P_mo_395011.S2, OMA.P_mo_395011.compact_bool _,
      OMA.P_mo_395011.silting2, OMA.P_mo_395011.tilting2, OMA.P_mo_395011.nonzero2⟩⟩
