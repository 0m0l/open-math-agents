import Mathlib.Init

/-!
# Formalization of MathOverflow 454496:
# Higher Topos Theory Lemma 5.2.3.1 and Joins of Marked Simplicial Sets

This file formalizes both questions of MathOverflow 454496 from first principles:

- **Part A (HTT Lemma 5.2.3.1 — Descent from `X` to `(K × Δ¹) ⋄ B`)**:
  Let `X = (K × Δ¹) ⨿_{K × Δ¹ × B × {0}} (K × Δ¹ × B × Δ¹)` and let the alternative join be
  `(K × Δ¹) ⋄ B = X ⨿_{K × Δ¹ × B × {1}} B`, with canonical quotient `q : X → (K × Δ¹) ⋄ B`
  and canonical inclusion `ι_B : B → (K × Δ¹) ⋄ B`.
  We formalize:
  1. The exact necessary and sufficient unique descent criterion: a pair `(k̄ : X → M, g : B → M)`
     descends (uniquely) to `k : (K × Δ¹) ⋄ B → M` with `k ∘ q = k̄` and `k ∘ ι_B = g` if and only
     if `k̄ ∘ ι₁ = g ∘ pr_B` on `K × Δ¹ × B × {1}`.
  2. Why Lurie's proof of HTT Lemma 5.2.3.1 is valid: for any subobject `X₀ → X` containing
     `K × Δ¹ × B × {1}` and any partial morphism `k̄₀ : X₀ → M` whose restriction to
     `K × Δ¹ × B × {1}` is induced from `g : B → M`, every extension `k̄ : X → M` of `k̄₀`
     uniquely descends to `k : (K × Δ¹) ⋄ B → M`.
  3. Non-degeneracy: `q : X → (K × Δ¹) ⋄ B` is not an isomorphism in general — there exist
     `K, B, M` and a morphism `X → M` that does not factor through `q`.

- **Part B (Marked Joins and Pushout-Join Stability of Marked Anodyne Morphisms)**:
  We define marked simplicial sets `(X, E_X)`, the marked Joyal join `X⁺ ⋆ Y⁺` (whose marked
  edges are `E_X ⊔ E_Y`), the pushout-join `i ⋆̂ j`, the Lurie HTT Def. 3.1.1.1 class of
  marked anodyne morphisms, and the class of marked cofibrations, and state that for every
  marked anodyne morphism `i` and every marked cofibration `j`, the pushout-join `i ⋆̂ j` is
  marked anodyne.
-/

namespace OMA.S_mo_454496

/-! ## 1. The Simplex Category and Simplicial Sets -/

/-- Order-preserving maps `[m] → [n]` in the simplex category `Δ`. -/
structure SimplexHom (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  monotone : ∀ {i j : Fin (m + 1)}, i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

def SimplexHom.id (n : Nat) : SimplexHom n n where
  toFun := fun i => i
  monotone := fun h => h

def SimplexHom.comp {k m n : Nat} (g : SimplexHom m n) (f : SimplexHom k m) :
    SimplexHom k n where
  toFun := fun i => g.toFun (f.toFun i)
  monotone := fun h => g.monotone (f.monotone h)

/-- A simplicial set, defined contravariantly on the simplex category `Δ`. -/
structure SimplicialSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, SimplexHom m n → obj n → obj m
  map_id : ∀ {n : Nat} (x : obj n), map (SimplexHom.id n) x = x
  map_comp : ∀ {k m n : Nat} (f : SimplexHom k m) (g : SimplexHom m n) (x : obj n),
    map (SimplexHom.comp g f) x = map f (map g x)

/-- Morphism of simplicial sets (natural transformation). -/
structure SSetHom (X Y : SimplicialSet) where
  app : ∀ (n : Nat), X.obj n → Y.obj n
  natural : ∀ {m n : Nat} (f : SimplexHom m n) (x : X.obj n),
    app m (X.map f x) = Y.map f (app n x)

def SSetHom.id (X : SimplicialSet) : SSetHom X X where
  app := fun _ x => x
  natural := fun _ _ => rfl

def SSetHom.comp {X Y Z : SimplicialSet} (g : SSetHom Y Z) (f : SSetHom X Y) :
    SSetHom X Z where
  app := fun n x => g.app n (f.app n x)
  natural := fun α x => by
    rw [f.natural, g.natural]

/-- The standard `n`-simplex `Δⁿ`. -/
def stdSimplex (n : Nat) : SimplicialSet where
  obj := fun m => SimplexHom m n
  map := fun f g => SimplexHom.comp g f
  map_id := fun g => by cases g; rfl
  map_comp := fun _ _ g => by cases g; rfl

/-- Binary Cartesian product `X × Y` of simplicial sets. -/
def ssetProd (X Y : SimplicialSet) : SimplicialSet where
  obj := fun n => X.obj n × Y.obj n
  map := fun f p => (X.map f p.1, Y.map f p.2)
  map_id := fun p => by
    cases p
    simp [X.map_id, Y.map_id]
  map_comp := fun f g p => by
    cases p
    simp [X.map_comp, Y.map_comp]

def ssetProdFst (X Y : SimplicialSet) : SSetHom (ssetProd X Y) X where
  app := fun _ p => p.1
  natural := fun _ _ => rfl

def ssetProdSnd (X Y : SimplicialSet) : SSetHom (ssetProd X Y) Y where
  app := fun _ p => p.2
  natural := fun _ _ => rfl

/-- Constant vertex `0` or `1` in `Δ¹`. -/
def delta1Const (b : Fin 2) (m : Nat) : SimplexHom m 1 where
  toFun := fun _ => b
  monotone := fun _ => Nat.le_refl _

/-! ## 2. Levelwise Pushouts of Simplicial Sets -/

/-- Generating relation for the levelwise pushout `B ⨿_A C`. -/
inductive SSetPushoutRel {A B C : SimplicialSet} (f : SSetHom A B) (g : SSetHom A C)
    (n : Nat) : (B.obj n ⊕ C.obj n) → (B.obj n ⊕ C.obj n) → Prop
  | glue (a : A.obj n) : SSetPushoutRel f g n (Sum.inl (f.app n a)) (Sum.inr (g.app n a))

def ssetPushoutMapAux {A B C : SimplicialSet} (f : SSetHom A B) (g : SSetHom A C)
    {m n : Nat} (α : SimplexHom m n) :
    (B.obj n ⊕ C.obj n) → Quot (SSetPushoutRel f g m)
  | Sum.inl b => Quot.mk _ (Sum.inl (B.map α b))
  | Sum.inr c => Quot.mk _ (Sum.inr (C.map α c))

/-- Levelwise pushout `B ⨿_A C` of simplicial sets along `f : A → B` and `g : A → C`. -/
def ssetPushout {A B C : SimplicialSet} (f : SSetHom A B) (g : SSetHom A C) : SimplicialSet where
  obj := fun n => Quot (SSetPushoutRel f g n)
  map := fun {m n} α =>
    Quot.lift (ssetPushoutMapAux f g α) (by
      intro u v h
      cases h with
      | glue a =>
        simp only [ssetPushoutMapAux, ← f.natural, ← g.natural]
        exact Quot.sound (SSetPushoutRel.glue (A.map α a)))
  map_id := fun x =>
    Quot.inductionOn x (fun s => by
      cases s with
      | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (B.map_id b)
      | inr c => exact congrArg (fun z => Quot.mk _ (Sum.inr z)) (C.map_id c))
  map_comp := fun α β x =>
    Quot.inductionOn x (fun s => by
      cases s with
      | inl b => exact congrArg (fun z => Quot.mk _ (Sum.inl z)) (B.map_comp α β b)
      | inr c => exact congrArg (fun z => Quot.mk _ (Sum.inr z)) (C.map_comp α β c))

def ssetPushoutInl {A B C : SimplicialSet} (f : SSetHom A B) (g : SSetHom A C) :
    SSetHom B (ssetPushout f g) where
  app := fun _ b => Quot.mk _ (Sum.inl b)
  natural := fun _ _ => rfl

def ssetPushoutInr {A B C : SimplicialSet} (f : SSetHom A B) (g : SSetHom A C) :
    SSetHom C (ssetPushout f g) where
  app := fun _ c => Quot.mk _ (Sum.inr c)
  natural := fun _ _ => rfl

/-! ## 3. Part A Objects: Lurie's `X` and the Alternative Join `(K × Δ¹) ⋄ B` -/

/-- Projection `K × Δ¹ × B → K × Δ¹` (representing `K × Δ¹ × B × {0} → K × Δ¹`). -/
def lurieProj0 (K B : SimplicialSet) :
    SSetHom (ssetProd (ssetProd K (stdSimplex 1)) B) (ssetProd K (stdSimplex 1)) :=
  ssetProdFst (ssetProd K (stdSimplex 1)) B

/-- Inclusion `K × Δ¹ × B → K × Δ¹ × B × Δ¹` at the `0`-end of the second `Δ¹`. -/
def lurieIncl0 (K B : SimplicialSet) :
    SSetHom (ssetProd (ssetProd K (stdSimplex 1)) B)
      (ssetProd (ssetProd (ssetProd K (stdSimplex 1)) B) (stdSimplex 1)) where
  app := fun n p => (p, delta1Const ⟨0, by decide⟩ n)
  natural := fun _ _ => rfl

/-- Lurie's pushout `X = (K × Δ¹) ⨿_{K × Δ¹ × B × {0}} (K × Δ¹ × B × Δ¹)`. -/
def lurieX (K B : SimplicialSet) : SimplicialSet :=
  ssetPushout (lurieProj0 K B) (lurieIncl0 K B)

/-- Inclusion `ι₁ : K × Δ¹ × B × {1} → X` into the `1`-end of `K × Δ¹ × B × Δ¹`. -/
def sliceOneIncl (K B : SimplicialSet) :
    SSetHom (ssetProd (ssetProd K (stdSimplex 1)) B) (lurieX K B) where
  app := fun n p => Quot.mk _ (Sum.inr (p, delta1Const ⟨1, by decide⟩ n))
  natural := fun _ _ => rfl

/-- Projection `pr_B : K × Δ¹ × B × {1} → B`. -/
def sliceOneProjB (K B : SimplicialSet) :
    SSetHom (ssetProd (ssetProd K (stdSimplex 1)) B) B :=
  ssetProdSnd (ssetProd K (stdSimplex 1)) B

/-- The alternative join `(K × Δ¹) ⋄ B = X ⨿_{K × Δ¹ × B × {1}} B`. -/
def altJoin (K B : SimplicialSet) : SimplicialSet :=
  ssetPushout (sliceOneIncl K B) (sliceOneProjB K B)

/-- Canonical quotient map `q : X → (K × Δ¹) ⋄ B`. -/
def altJoinQuot (K B : SimplicialSet) : SSetHom (lurieX K B) (altJoin K B) :=
  ssetPushoutInl (sliceOneIncl K B) (sliceOneProjB K B)

/-- Canonical inclusion `B → (K × Δ¹) ⋄ B`. -/
def altJoinInr (K B : SimplicialSet) : SSetHom B (altJoin K B) :=
  ssetPushoutInr (sliceOneIncl K B) (sliceOneProjB K B)

/-! ## 4. Marked Simplicial Sets -/

/-- The unique order-preserving map `[1] → [0]` (degeneracy `s₀`). -/
def deg0Hom : SimplexHom 1 0 where
  toFun := fun _ => ⟨0, by decide⟩
  monotone := fun _ => Nat.le_refl 0

/-- A marked simplicial set `X⁺ = (X, E_X)` where `E_X ⊆ X₁` contains all degenerate edges. -/
structure MarkedSSet where
  toSSet : SimplicialSet
  isMarked : toSSet.obj 1 → Prop
  marked_deg : ∀ (x : toSSet.obj 0), isMarked (toSSet.map deg0Hom x)

/-- Morphism of marked simplicial sets preserving marked edges. -/
structure MarkedHom (X Y : MarkedSSet) where
  toSSetHom : SSetHom X.toSSet Y.toSSet
  map_marked : ∀ {e : X.toSSet.obj 1}, X.isMarked e → Y.isMarked (toSSetHom.app 1 e)

def MarkedHom.id (X : MarkedSSet) : MarkedHom X X where
  toSSetHom := SSetHom.id X.toSSet
  map_marked := fun h => h

def MarkedHom.comp {X Y Z : MarkedSSet} (g : MarkedHom Y Z) (f : MarkedHom X Y) :
    MarkedHom X Z where
  toSSetHom := SSetHom.comp g.toSSetHom f.toSSetHom
  map_marked := fun h => g.map_marked (f.map_marked h)

/-- Flat marking `X♭`: only degenerate edges are marked. -/
def MarkedSSet.flat (X : SimplicialSet) : MarkedSSet where
  toSSet := X
  isMarked := fun e => ∃ x : X.obj 0, X.map deg0Hom x = e
  marked_deg := fun x => ⟨x, rfl⟩

/-- Sharp marking `X♯`: all edges are marked. -/
def MarkedSSet.sharp (X : SimplicialSet) : MarkedSSet where
  toSSet := X
  isMarked := fun _ => True
  marked_deg := fun _ => trivial

/-- Levelwise pushout of marked simplicial sets. -/
def markedPushout {A B C : MarkedSSet} (f : MarkedHom A B) (g : MarkedHom A C) : MarkedSSet where
  toSSet := ssetPushout f.toSSetHom g.toSSetHom
  isMarked := fun e =>
    (∃ b : B.toSSet.obj 1, B.isMarked b ∧
      (ssetPushoutInl f.toSSetHom g.toSSetHom).app 1 b = e) ∨
    (∃ c : C.toSSet.obj 1, C.isMarked c ∧
      (ssetPushoutInr f.toSSetHom g.toSSetHom).app 1 c = e)
  marked_deg := fun x =>
    Quot.inductionOn x (fun s => by
      cases s with
      | inl b => exact Or.inl ⟨B.toSSet.map deg0Hom b, B.marked_deg b, rfl⟩
      | inr c => exact Or.inr ⟨C.toSSet.map deg0Hom c, C.marked_deg c, rfl⟩)

def markedPushoutDesc {A B C Z : MarkedSSet} {f : MarkedHom A B} {g : MarkedHom A C}
    (u : MarkedHom B Z) (v : MarkedHom C Z)
    (hcomm : MarkedHom.comp u f = MarkedHom.comp v g) :
    MarkedHom (markedPushout f g) Z where
  toSSetHom :=
    { app := fun n =>
        Quot.lift (fun s => match s with | Sum.inl b => u.toSSetHom.app n b | Sum.inr c => v.toSSetHom.app n c)
          (by
            intro s₁ s₂ hrel
            cases hrel with
            | glue a => exact congrArg (fun k => k.toSSetHom.app n a) hcomm)
      natural := fun {m n} α x =>
        Quot.inductionOn x (fun s => by
          cases s with
          | inl b => exact u.toSSetHom.natural α b
          | inr c => exact v.toSSetHom.natural α c) }
  map_marked := fun {e} he => by
    rcases he with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
    · exact u.map_marked hb
    · exact v.map_marked hc

/-! ## 5. The Joyal Join `X ⋆ Y` and Marked Join `X⁺ ⋆ Y⁺` -/

/-- Cut point `c' ≤ m + 1` where `(f i).val < c ↔ i.val < c'`. -/
structure CutPoint {m n : Nat} (f : SimplexHom m n) (c : Nat) where
  val : Nat
  le : val ≤ m + 1
  lt_iff : ∀ i : Fin (m + 1), (f.toFun i).val < c ↔ i.val < val

/-- Prefix cut-point computation along `{0, ..., k - 1}`. -/
structure CutPointAux {m n : Nat} (f : SimplexHom m n) (c k : Nat) where
  val : Nat
  le : val ≤ k
  lt_iff : ∀ i : Fin (m + 1), i.val < k → ((f.toFun i).val < c ↔ i.val < val)

def computeCutAux {m n : Nat} (f : SimplexHom m n) (c : Nat) :
    (k : Nat) → k ≤ m + 1 → CutPointAux f c k
  | 0, _ =>
    { val := 0
      le := Nat.le_refl 0
      lt_iff := fun _ hi => by omega }
  | k + 1, hk =>
    let prev := computeCutAux f c k (Nat.le_of_succ_le hk)
    if hfk : (f.toFun ⟨k, hk⟩).val < c then
      { val := prev.val + 1
        le := Nat.succ_le_succ prev.le
        lt_iff := fun i hi => by
          by_cases hlt : i.val < k
          · have hfi : (f.toFun i).val < c :=
              Nat.lt_of_le_of_lt (f.monotone (Nat.le_of_lt hlt)) hfk
            have hik : i.val < prev.val := (prev.lt_iff i hlt).mp hfi
            exact ⟨fun _ => by omega, fun _ => hfi⟩
          · have hik : i.val = k := by omega
            have hfin : i = ⟨k, hk⟩ := Fin.ext hik
            subst hfin
            have hall : prev.val = k := by
              by_cases hk0 : k = 0
              · have hple := prev.le; omega
              · let j : Fin (m + 1) := ⟨k - 1, by omega⟩
                have hj_lt : j.val < k := by dsimp [j]; omega
                have hj_le : j.val ≤ k := by dsimp [j]; omega
                have hprev_lt : (f.toFun j).val < c :=
                  Nat.lt_of_le_of_lt (f.monotone hj_le) hfk
                have hjp : j.val < prev.val := (prev.lt_iff j hj_lt).mp hprev_lt
                dsimp [j] at hjp
                have hple := prev.le
                omega
            exact ⟨fun _ => by omega, fun _ => hfk⟩ }
    else
      { val := prev.val
        le := Nat.le_succ_of_le prev.le
        lt_iff := fun i hi => by
          by_cases hlt : i.val < k
          · exact prev.lt_iff i hlt
          · have hik : i.val = k := by omega
            have hfin : i = ⟨k, hk⟩ := Fin.ext hik
            subst hfin
            have hple := prev.le
            exact ⟨fun h => absurd h hfk, fun h => by omega⟩ }
def computeCut {m n : Nat} (f : SimplexHom m n) (c : Nat) : CutPoint f c :=
  let res := computeCutAux f c (m + 1) (Nat.le_refl _)
  { val := res.val
    le := res.le
    lt_iff := fun i => res.lt_iff i i.isLt }

/-- Restrict `f : [m] → [n]` to the left part `[p'] → [p]` when `f` maps `< p' + 1` into `< p + 1`. -/
def restrictLeft {m n p' p : Nat} (f : SimplexHom m n)
    (h1 : p' + 1 ≤ m + 1)
    (h2 : ∀ i : Fin (m + 1), i.val < p' + 1 → (f.toFun i).val < p + 1) :
    SimplexHom p' p where
  toFun := fun i => ⟨(f.toFun ⟨i.val, Nat.lt_of_lt_of_le i.isLt h1⟩).val,
    h2 ⟨i.val, Nat.lt_of_lt_of_le i.isLt h1⟩ i.isLt⟩
  monotone := fun hij => f.monotone hij

/-- Restrict `f : [m] → [n]` to the right part `[q'] → [q]` when `f` maps `≥ c'` into `≥ c`. -/
def restrictRight {m n c' c q' q : Nat} (f : SimplexHom m n)
    (hm : c' + q' = m) (hn : c + q = n)
    (h2 : ∀ i : Fin (m + 1), c' ≤ i.val → c ≤ (f.toFun i).val) :
    SimplexHom q' q where
  toFun := fun j =>
    let idx : Fin (m + 1) := ⟨c' + j.val, by omega⟩
    have hv := (f.toFun idx).isLt
    have hge := h2 idx (Nat.le_add_right c' j.val)
    ⟨(f.toFun idx).val - c, by omega⟩
  monotone := fun {i j} hij => by
    let idxI : Fin (m + 1) := ⟨c' + i.val, by omega⟩
    let idxJ : Fin (m + 1) := ⟨c' + j.val, by omega⟩
    have hle : idxI.val ≤ idxJ.val := by dsimp [idxI, idxJ]; omega
    exact Nat.sub_le_sub_right (f.monotone hle) c

/-- `n`-simplices of the Joyal join `X ⋆ Y`. -/
inductive JoinSimplex (X Y : SimplicialSet) (n : Nat)
  | left (x : X.obj n)
  | right (y : Y.obj n)
  | mid (p q : Nat) (h : p + q + 1 = n) (x : X.obj p) (y : Y.obj q)

/-- Action of a simplex map `f : [m] → [n]` on `JoinSimplex X Y n`. -/
def joinMap {X Y : SimplicialSet} {m n : Nat} (f : SimplexHom m n) :
    JoinSimplex X Y n → JoinSimplex X Y m
  | JoinSimplex.left x => JoinSimplex.left (X.map f x)
  | JoinSimplex.right y => JoinSimplex.right (Y.map f y)
  | JoinSimplex.mid p q h x y =>
    let cut := computeCut f (p + 1)
    let c' := cut.val
    have hc' : c' ≤ m + 1 := cut.le
    if h0 : c' = 0 then
      JoinSimplex.right (Y.map (restrictRight f (c' := 0) (c := p + 1) (q' := m) (q := q)
        (Nat.zero_add m) (by omega) (fun i _ => by
          by_cases hlt : (f.toFun i).val < p + 1
          · have := (cut.lt_iff i).mp hlt; omega
          · omega)) y)
    else if hm : c' = m + 1 then
      JoinSimplex.left (X.map (restrictLeft f (p' := m) (p := p) (Nat.le_refl _) (fun i _ => by
        exact (cut.lt_iff i).mpr (by omega))) x)
    else
      JoinSimplex.mid (c' - 1) (m - c') (by omega)
        (X.map (restrictLeft f (p' := c' - 1) (p := p) (by omega) (fun i hi => by
          exact (cut.lt_iff i).mpr (by omega))) x)
        (Y.map (restrictRight f (c' := c') (c := p + 1) (q' := m - c') (q := q)
          (by omega) (by omega) (fun i hi => by
            by_cases hlt : (f.toFun i).val < p + 1
            · have := (cut.lt_iff i).mp hlt; omega
            · omega)) y)

/-- The Joyal join `X ⋆ Y` of simplicial sets. -/
def ssetJoin (X Y : SimplicialSet) : SimplicialSet where
  obj := fun n => JoinSimplex X Y n
  map := fun f => joinMap f
  map_id := fun {n} s => by
    have shExt : ∀ {a b : Nat} {u v : SimplexHom a b},
        (∀ i : Fin (a + 1), (u.toFun i).val = (v.toFun i).val) → u = v := by
      intro a b u v h
      cases u; cases v; simp only [SimplexHom.mk.injEq]; funext i; exact Fin.ext (h i)
    have midEq : ∀ {p₁ q₁ p₂ q₂ : Nat} {h₁ : p₁ + q₁ + 1 = n} {h₂ : p₂ + q₂ + 1 = n}
        {x₁ : X.obj p₁} {x₂ : X.obj p₂} {y₁ : Y.obj q₁} {y₂ : Y.obj q₂}
        (hp : p₁ = p₂) (hq : q₁ = q₂),
        hp ▸ x₁ = x₂ → hq ▸ y₁ = y₂ →
        JoinSimplex.mid p₁ q₁ h₁ x₁ y₁ = JoinSimplex.mid p₂ q₂ h₂ x₂ y₂ := by
      intro p₁ q₁ p₂ q₂ h₁ h₂ x₁ x₂ y₁ y₂ hp hq hx hy
      subst hp; subst hq; subst hx; subst hy; rfl
    have castMap : ∀ {Z : SimplicialSet} {a₁ a₂ b : Nat} (ha : a₁ = a₂)
        (α : SimplexHom a₁ b) (β : SimplexHom a₂ b) (z : Z.obj b),
        (∀ i : Fin (a₁ + 1), (α.toFun i).val = (β.toFun ⟨i.val, by omega⟩).val) →
        ha ▸ Z.map α z = Z.map β z := by
      intro Z a₁ a₂ b ha α β z hfun
      subst ha
      exact congrArg (fun u => Z.map u z) (shExt hfun)
    have cutUnique : ∀ {m k : Nat} (f : SimplexHom m k) (c r : Nat), r ≤ m + 1 →
        (∀ i : Fin (m + 1), (f.toFun i).val < c ↔ i.val < r) → (computeCut f c).val = r := by
      intro m k f c r hr h
      have hle := (computeCut f c).le
      by_cases hlt : (computeCut f c).val < r
      · let idx : Fin (m + 1) := ⟨(computeCut f c).val, by omega⟩
        have h1 : (f.toFun idx).val < c := (h idx).mpr hlt
        have h2 : idx.val < (computeCut f c).val := ((computeCut f c).lt_iff idx).mp h1
        dsimp [idx] at h2; omega
      · by_cases hgt : r < (computeCut f c).val
        · let idx : Fin (m + 1) := ⟨r, by omega⟩
          have h1 : (f.toFun idx).val < c := ((computeCut f c).lt_iff idx).mpr hgt
          have h2 : idx.val < r := (h idx).mp h1
          dsimp [idx] at h2; omega
        · omega
    cases s with
    | left x => simp [joinMap, X.map_id]
    | right y => simp [joinMap, Y.map_id]
    | mid p q h x y =>
      simp only [joinMap]
      have hcid : (computeCut (SimplexHom.id n) (p + 1)).val = p + 1 :=
        cutUnique (SimplexHom.id n) (p + 1) (p + 1) (by omega) (fun _ => Iff.rfl)
      have h0 : ¬ (computeCut (SimplexHom.id n) (p + 1)).val = 0 := by omega
      have hm : ¬ (computeCut (SimplexHom.id n) (p + 1)).val = n + 1 := by omega
      rw [dif_neg h0, dif_neg hm]
      refine midEq (hp := by omega) (hq := by omega) ?_ ?_
      · exact (castMap (Z := X) (by omega) (restrictLeft _ _ _) (SimplexHom.id p) x
          (fun _ => rfl)).trans (X.map_id x)
      · exact (castMap (Z := Y) (by omega) (restrictRight _ _ _ _) (SimplexHom.id q) y (fun j => by
          change (computeCut (SimplexHom.id n) (p + 1)).val + j.val - (p + 1) = j.val
          omega)).trans (Y.map_id y)
  map_comp := fun {k m n} f g s => by
    have shExt : ∀ {a b : Nat} {u v : SimplexHom a b},
        (∀ i : Fin (a + 1), (u.toFun i).val = (v.toFun i).val) → u = v := by
      intro a b u v h
      cases u; cases v; simp only [SimplexHom.mk.injEq]; funext i; exact Fin.ext (h i)
    have midEq : ∀ {p₁ q₁ p₂ q₂ : Nat} {h₁ : p₁ + q₁ + 1 = k} {h₂ : p₂ + q₂ + 1 = k}
        {x₁ : X.obj p₁} {x₂ : X.obj p₂} {y₁ : Y.obj q₁} {y₂ : Y.obj q₂}
        (hp : p₁ = p₂) (hq : q₁ = q₂),
        hp ▸ x₁ = x₂ → hq ▸ y₁ = y₂ →
        JoinSimplex.mid p₁ q₁ h₁ x₁ y₁ = JoinSimplex.mid p₂ q₂ h₂ x₂ y₂ := by
      intro p₁ q₁ p₂ q₂ h₁ h₂ x₁ x₂ y₁ y₂ hp hq hx hy
      subst hp; subst hq; subst hx; subst hy; rfl
    have castMap : ∀ {Z : SimplicialSet} {a₁ a₂ b : Nat} (ha : a₁ = a₂)
        (α : SimplexHom a₁ b) (β : SimplexHom a₂ b) (z : Z.obj b),
        (∀ i : Fin (a₁ + 1), (α.toFun i).val = (β.toFun ⟨i.val, by omega⟩).val) →
        ha ▸ Z.map α z = Z.map β z := by
      intro Z a₁ a₂ b ha α β z hfun
      subst ha
      exact congrArg (fun u => Z.map u z) (shExt hfun)
    have cutUnique : ∀ {a b : Nat} (u : SimplexHom a b) (c r : Nat), r ≤ a + 1 →
        (∀ i : Fin (a + 1), (u.toFun i).val < c ↔ i.val < r) → (computeCut u c).val = r := by
      intro a b u c r hr h
      have hle := (computeCut u c).le
      by_cases hlt : (computeCut u c).val < r
      · let idx : Fin (a + 1) := ⟨(computeCut u c).val, by omega⟩
        have h1 : (u.toFun idx).val < c := (h idx).mpr hlt
        have h2 : idx.val < (computeCut u c).val := ((computeCut u c).lt_iff idx).mp h1
        dsimp [idx] at h2; omega
      · by_cases hgt : r < (computeCut u c).val
        · let idx : Fin (a + 1) := ⟨r, by omega⟩
          have h1 : (u.toFun idx).val < c := ((computeCut u c).lt_iff idx).mpr hgt
          have h2 : idx.val < r := (h idx).mp h1
          dsimp [idx] at h2; omega
        · omega
    cases s with
    | left x => simp [joinMap, X.map_comp]
    | right y => simp [joinMap, Y.map_comp]
    | mid p q h x y =>
      simp only [joinMap]
      have hcomp_c : (computeCut (SimplexHom.comp g f) (p + 1)).val =
          (computeCut f (computeCut g (p + 1)).val).val := by
        refine cutUnique (SimplexHom.comp g f) (p + 1) _ (computeCut f _).le ?_
        intro i
        exact Iff.trans ((computeCut g (p + 1)).lt_iff (f.toFun i))
          ((computeCut f (computeCut g (p + 1)).val).lt_iff i)
      have hcg : (computeCut g (p + 1)).val ≤ m + 1 := (computeCut g (p + 1)).le
      have hcf : (computeCut f (computeCut g (p + 1)).val).val ≤ k + 1 :=
        (computeCut f (computeCut g (p + 1)).val).le
      by_cases hg0 : (computeCut g (p + 1)).val = 0
      · have hgf0 : (computeCut (SimplexHom.comp g f) (p + 1)).val = 0 := by
          rw [hcomp_c, hg0]
          exact cutUnique f 0 0 (Nat.zero_le _) (fun _ => by simp)
        rw [dif_pos hgf0, dif_pos hg0]
        simp only [← Y.map_comp]
        exact congrArg JoinSimplex.right (congrArg (fun u => Y.map u y)
          (shExt (fun j => by simp [restrictRight, SimplexHom.comp])))
      · by_cases hgm : (computeCut g (p + 1)).val = m + 1
        · have hgfm : (computeCut (SimplexHom.comp g f) (p + 1)).val = k + 1 := by
            rw [hcomp_c, hgm]
            exact cutUnique f (m + 1) (k + 1) (Nat.le_refl _) (fun i => by
              simp [(f.toFun i).isLt, i.isLt])
          rw [dif_neg (by omega), dif_pos hgfm, dif_neg hg0, dif_pos hgm]
          simp only [← X.map_comp]
          exact congrArg JoinSimplex.left (congrArg (fun u => X.map u x)
            (shExt (fun j => by dsimp [restrictLeft, SimplexHom.comp])))
        · rw [dif_neg hg0, dif_neg hgm]
          dsimp only
          have hsub : (computeCut g (p + 1)).val - 1 + 1 = (computeCut g (p + 1)).val := by omega
          by_cases hfc0 : (computeCut f (computeCut g (p + 1)).val).val = 0
          · have hgf0 : (computeCut (SimplexHom.comp g f) (p + 1)).val = 0 := by rw [hcomp_c, hfc0]
            have hfc0' : (computeCut f ((computeCut g (p + 1)).val - 1 + 1)).val = 0 := by
              rw [hsub, hfc0]
            rw [dif_pos hgf0, dif_pos hfc0']
            simp only [← Y.map_comp]
            refine congrArg JoinSimplex.right (congrArg (fun u => Y.map u y) (shExt (fun j => ?_)))
            dsimp only [restrictRight, SimplexHom.comp]
            have hj0 : (⟨0 + j.val, by omega⟩ : Fin (k + 1)) = j := Fin.ext (Nat.zero_add _)
            have hge : (computeCut g (p + 1)).val ≤ (f.toFun j).val := by
              by_cases hlt : (f.toFun j).val < (computeCut g (p + 1)).val
              · have := ((computeCut f (computeCut g (p + 1)).val).lt_iff j).mp hlt; omega
              · omega
            have hinner : f.toFun ⟨0 + j.val, by omega⟩ =
                ⟨(computeCut g (p + 1)).val +
                  ((f.toFun ⟨0 + j.val, by omega⟩).val - ((computeCut g (p + 1)).val - 1 + 1)),
                  by omega⟩ := by
              apply Fin.ext
              dsimp only
              rw [hj0]
              omega
            exact congrArg (fun u => (g.toFun u).val - (p + 1)) hinner
          · by_cases hfcm : (computeCut f (computeCut g (p + 1)).val).val = k + 1
            · have hgfm : (computeCut (SimplexHom.comp g f) (p + 1)).val = k + 1 := by
                rw [hcomp_c, hfcm]
              have hfcm' : (computeCut f ((computeCut g (p + 1)).val - 1 + 1)).val = k + 1 := by
                rw [hsub, hfcm]
              rw [dif_neg (by omega), dif_pos hgfm, dif_neg (by omega), dif_pos hfcm']
              simp only [← X.map_comp]
              exact congrArg JoinSimplex.left (congrArg (fun u => X.map u x)
                (shExt (fun j => by dsimp [restrictLeft, SimplexHom.comp])))
            · have hce : (computeCut (SimplexHom.comp g f) (p + 1)).val =
                  (computeCut f ((computeCut g (p + 1)).val - 1 + 1)).val := by rw [hcomp_c, hsub]
              have hgf0 : ¬ (computeCut (SimplexHom.comp g f) (p + 1)).val = 0 := by omega
              have hgfm : ¬ (computeCut (SimplexHom.comp g f) (p + 1)).val = k + 1 := by omega
              have hfc0' : ¬ (computeCut f ((computeCut g (p + 1)).val - 1 + 1)).val = 0 := by omega
              have hfcm' : ¬ (computeCut f ((computeCut g (p + 1)).val - 1 + 1)).val = k + 1 := by omega
              rw [dif_neg hgf0, dif_neg hgfm, dif_neg hfc0', dif_neg hfcm']
              simp only [← X.map_comp, ← Y.map_comp]
              refine midEq (hp := by omega) (hq := by omega) ?_ ?_
              · exact castMap (Z := X) (by omega) _ _ x (fun _ => by
                  dsimp [restrictLeft, SimplexHom.comp])
              · refine castMap (Z := Y) (by omega) _ _ y (fun j => ?_)
                dsimp only [restrictRight, SimplexHom.comp]
                let idx : Fin (k + 1) :=
                  ⟨(computeCut (SimplexHom.comp g f) (p + 1)).val + j.val, by omega⟩
                have hge : (computeCut g (p + 1)).val ≤ (f.toFun idx).val := by
                  by_cases hlt : (f.toFun idx).val < (computeCut g (p + 1)).val
                  · have hlt2 := ((computeCut f (computeCut g (p + 1)).val).lt_iff idx).mp hlt
                    dsimp [idx] at hlt2
                    omega
                  · omega
                have harg : (⟨(computeCut f ((computeCut g (p + 1)).val - 1 + 1)).val + j.val,
                    by omega⟩ : Fin (k + 1)) = idx :=
                  Fin.ext (by dsimp [idx]; omega)
                have hinner : (⟨(computeCut g (p + 1)).val +
                    ((f.toFun ⟨(computeCut f ((computeCut g (p + 1)).val - 1 + 1)).val + j.val,
                      by omega⟩).val - ((computeCut g (p + 1)).val - 1 + 1)),
                    by omega⟩ : Fin (m + 1)) = f.toFun idx := by
                  apply Fin.ext
                  dsimp only
                  rw [harg]
                  omega
                exact congrArg (fun u => (g.toFun u).val - (p + 1)) hinner.symm

/-- Functoriality of the Joyal join on morphisms. -/
def ssetJoinMap {A B C D : SimplicialSet} (i : SSetHom A B) (j : SSetHom C D) :
    SSetHom (ssetJoin A C) (ssetJoin B D) where
  app := fun _ s =>
    match s with
    | JoinSimplex.left a => JoinSimplex.left (i.app _ a)
    | JoinSimplex.right c => JoinSimplex.right (j.app _ c)
    | JoinSimplex.mid p q h a c => JoinSimplex.mid p q h (i.app p a) (j.app q c)
  natural := fun {m n} f s => by
    cases s with
    | left a => simp [ssetJoin, joinMap, i.natural]
    | right c => simp [ssetJoin, joinMap, j.natural]
    | mid p q h a c =>
      simp only [ssetJoin, joinMap]
      by_cases h0 : (computeCut f (p + 1)).val = 0
      · rw [dif_pos h0, dif_pos h0]
        exact congrArg JoinSimplex.right (j.natural _ c)
      · by_cases hm : (computeCut f (p + 1)).val = m + 1
        · rw [dif_neg h0, dif_pos hm, dif_neg h0, dif_pos hm]
          exact congrArg JoinSimplex.left (i.natural _ a)
        · rw [dif_neg h0, dif_neg hm, dif_neg h0, dif_neg hm]
          simp only [i.natural, j.natural]

/-- The marked Joyal join `X⁺ ⋆ Y⁺`: marked edges are `E_X ⊔ E_Y` (no join edges marked). -/
def markedJoin (X Y : MarkedSSet) : MarkedSSet where
  toSSet := ssetJoin X.toSSet Y.toSSet
  isMarked := fun s =>
    match s with
    | JoinSimplex.left x => X.isMarked x
    | JoinSimplex.right y => Y.isMarked y
    | JoinSimplex.mid _ _ _ _ _ => False
  marked_deg := fun s => by
    cases s with
    | left x => exact X.marked_deg x
    | right y => exact Y.marked_deg y
    | mid p q h _ _ => omega

/-- Functoriality of the marked join on marked morphisms. -/
def markedJoinMap {A B C D : MarkedSSet} (i : MarkedHom A B) (j : MarkedHom C D) :
    MarkedHom (markedJoin A C) (markedJoin B D) where
  toSSetHom := ssetJoinMap i.toSSetHom j.toSSetHom
  map_marked := fun {s} hs => by
    cases s with
    | left a => exact i.map_marked hs
    | right c => exact j.map_marked hs
    | mid _ _ _ _ _ => exact hs

/-- The pushout-join `i ⋆̂ j : (A⁺ ⋆ D⁺) ⨿_{A⁺ ⋆ C⁺} (B⁺ ⋆ C⁺) → B⁺ ⋆ D⁺`. -/
def pushoutJoin {A B C D : MarkedSSet} (i : MarkedHom A B) (j : MarkedHom C D) :
    MarkedHom
      (markedPushout (markedJoinMap (MarkedHom.id A) j) (markedJoinMap i (MarkedHom.id C)))
      (markedJoin B D) :=
  markedPushoutDesc
    (markedJoinMap i (MarkedHom.id D))
    (markedJoinMap (MarkedHom.id B) j)
    (by
      have hsset : (MarkedHom.comp (markedJoinMap i (MarkedHom.id D))
          (markedJoinMap (MarkedHom.id A) j)).toSSetHom =
        (MarkedHom.comp (markedJoinMap (MarkedHom.id B) j)
          (markedJoinMap i (MarkedHom.id C))).toSSetHom := by
        cases h : (MarkedHom.comp (markedJoinMap i (MarkedHom.id D))
          (markedJoinMap (MarkedHom.id A) j)).toSSetHom
        cases h2 : (MarkedHom.comp (markedJoinMap (MarkedHom.id B) j)
          (markedJoinMap i (MarkedHom.id C))).toSSetHom
        simp only [SSetHom.mk.injEq]
        funext n s
        have ha : (MarkedHom.comp (markedJoinMap i (MarkedHom.id D))
            (markedJoinMap (MarkedHom.id A) j)).toSSetHom.app n s =
          (MarkedHom.comp (markedJoinMap (MarkedHom.id B) j)
            (markedJoinMap i (MarkedHom.id C))).toSSetHom.app n s := by
          cases s <;> rfl
        rw [h, h2] at ha
        exact ha
      cases h1 : MarkedHom.comp (markedJoinMap i (MarkedHom.id D))
        (markedJoinMap (MarkedHom.id A) j)
      cases h2 : MarkedHom.comp (markedJoinMap (MarkedHom.id B) j)
        (markedJoinMap i (MarkedHom.id C))
      rw [h1, h2] at hsset
      cases hsset
      rfl)

/-! ## 6. Boundaries, Horns, Kan Complexes, Marked Anodyne Morphisms, and Marked Cofibrations -/

/-- A simplex `α : [r] → [n]` lies in the boundary `∂Δⁿ` iff it is not surjective. -/
def inBoundary (n : Nat) {r : Nat} (α : SimplexHom r n) : Prop :=
  ∃ v : Fin (n + 1), ∀ i : Fin (r + 1), α.toFun i ≠ v

/-- The boundary `∂Δⁿ` of the standard `n`-simplex. -/
def boundarySimplex (n : Nat) : SimplicialSet where
  obj := fun r => { α : SimplexHom r n // inBoundary n α }
  map := fun f α => ⟨SimplexHom.comp α.1 f, by
    rcases α.2 with ⟨v, hv⟩
    exact ⟨v, fun i => hv (f.toFun i)⟩⟩
  map_id := fun α => by cases α with | mk a ha => cases a; rfl
  map_comp := fun _ _ α => by cases α with | mk a ha => cases a; rfl

/-- Inclusion `∂Δⁿ ↪ Δⁿ`. -/
def boundaryIncl (n : Nat) : SSetHom (boundarySimplex n) (stdSimplex n) where
  app := fun _ α => α.1
  natural := fun _ _ => rfl

/-- A simplex `α : [r] → [n]` lies in the horn `Λⁿ_k` iff it misses some vertex `v ≠ k`. -/
def inHorn (n : Nat) (k : Fin (n + 1)) {r : Nat} (α : SimplexHom r n) : Prop :=
  ∃ v : Fin (n + 1), v ≠ k ∧ ∀ i : Fin (r + 1), α.toFun i ≠ v

/-- The horn `Λⁿ_k` of the standard `n`-simplex. -/
def hornSimplex (n : Nat) (k : Fin (n + 1)) : SimplicialSet where
  obj := fun r => { α : SimplexHom r n // inHorn n k α }
  map := fun f α => ⟨SimplexHom.comp α.1 f, by
    rcases α.2 with ⟨v, hvk, hv⟩
    exact ⟨v, hvk, fun i => hv (f.toFun i)⟩⟩
  map_id := fun α => by cases α with | mk a ha => cases a; rfl
  map_comp := fun _ _ α => by cases α with | mk a ha => cases a; rfl

/-- Inclusion `Λⁿ_k ↪ Δⁿ`. -/
def hornIncl (n : Nat) (k : Fin (n + 1)) : SSetHom (hornSimplex n k) (stdSimplex n) where
  app := fun _ α => α.1
  natural := fun _ _ => rfl

/-- Left lifting property for morphisms of simplicial sets. -/
def SSetHasLLP {A B E S : SimplicialSet} (i : SSetHom A B) (p : SSetHom E S) : Prop :=
  ∀ (u : SSetHom A E) (v : SSetHom B S),
    SSetHom.comp p u = SSetHom.comp v i →
    ∃ h : SSetHom B E, SSetHom.comp h i = u ∧ SSetHom.comp p h = v

/-- Terminal simplicial set `Δ⁰`. -/
def ptSSet : SimplicialSet := stdSimplex 0

/-- Unique map `X → Δ⁰`. -/
def toPtSSet (X : SimplicialSet) : SSetHom X ptSSet where
  app := fun _ _ => ⟨fun _ => ⟨0, by decide⟩, fun _ => Nat.le_refl 0⟩
  natural := fun _ _ => rfl

/-- A simplicial set `K` is a Kan complex iff `K → Δ⁰` has the RLP against all horns `Λⁿ_k ↪ Δⁿ`. -/
def IsKanComplex (K : SimplicialSet) : Prop :=
  ∀ (n : Nat) (_ : 1 ≤ n) (k : Fin (n + 1)), SSetHasLLP (hornIncl n k) (toPtSSet K)

/-- The edge `0 → 1` in `Δⁿ` (for `n ≥ 1`). -/
def edge01 (n : Nat) (hn : 1 ≤ n) : SimplexHom 1 n where
  toFun := fun i => ⟨i.val, by omega⟩
  monotone := fun h => h

/-- The edge `a → b` in `Δ²` (for `a ≤ b ≤ 2`). -/
def delta2Edge (a b : Fin 3) (hab : a.val ≤ b.val) : SimplexHom 1 2 where
  toFun := fun i => if i.val = 0 then a else b
  monotone := fun {i j} hij => by
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp [hi, hj]
    · exact hab
    · omega

/-- Marked `Δⁿ` with degenerate edges and the single edge `01` marked (`n ≥ 1`). -/
def deltaMarked01 (n : Nat) (hn : 1 ≤ n) : MarkedSSet where
  toSSet := stdSimplex n
  isMarked := fun e => (∃ x : (stdSimplex n).obj 0, (stdSimplex n).map deg0Hom x = e) ∨ e = edge01 n hn
  marked_deg := fun x => Or.inl ⟨x, rfl⟩

/-- Marked left horn `Λⁿ_0` with degenerate edges and `01` (when `n ≥ 2`) marked. -/
def horn0Marked01 (n : Nat) (hn : 1 ≤ n) : MarkedSSet where
  toSSet := hornSimplex n ⟨0, Nat.zero_lt_succ n⟩
  isMarked := fun e =>
    (∃ x : (hornSimplex n ⟨0, Nat.zero_lt_succ n⟩).obj 0,
      (hornSimplex n ⟨0, Nat.zero_lt_succ n⟩).map deg0Hom x = e) ∨ e.1 = edge01 n hn
  marked_deg := fun x => Or.inl ⟨x, rfl⟩

/-- Generator (2) of Lurie HTT 3.1.1.1: `(Λⁿ_0, {01}) ↪ (Δⁿ, {01})` for `n ≥ 1`. -/
def markedLeftHornIncl (n : Nat) (hn : 1 ≤ n) :
    MarkedHom (horn0Marked01 n hn) (deltaMarked01 n hn) where
  toSSetHom := hornIncl n ⟨0, Nat.zero_lt_succ n⟩
  map_marked := fun {e} he => by
    rcases he with ⟨x, rfl⟩ | h01
    · exact Or.inl ⟨x.1, rfl⟩
    · exact Or.inr h01

/-- Marked `Δ²` with degenerate edges and edges `01`, `12` marked. -/
def delta2TwoOfThree : MarkedSSet where
  toSSet := stdSimplex 2
  isMarked := fun e =>
    (∃ x : (stdSimplex 2).obj 0, (stdSimplex 2).map deg0Hom x = e) ∨
    e = delta2Edge ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) ∨
    e = delta2Edge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide)
  marked_deg := fun x => Or.inl ⟨x, rfl⟩

/-- Generator (3) of Lurie HTT 3.1.1.1: `(Δ², {01, 12}) ↪ (Δ²)♯`. -/
def twoOfThreeIncl : MarkedHom delta2TwoOfThree (MarkedSSet.sharp (stdSimplex 2)) where
  toSSetHom := SSetHom.id (stdSimplex 2)
  map_marked := fun _ => trivial

/-- Generator (4) of Lurie HTT 3.1.1.1: `K♭ ↪ K♯` for a Kan complex `K`. -/
def flatToSharp (K : SimplicialSet) : MarkedHom (MarkedSSet.flat K) (MarkedSSet.sharp K) where
  toSSetHom := SSetHom.id K
  map_marked := fun _ => trivial

/-- Flat map induced by a morphism of simplicial sets. -/
def MarkedHom.flatMap {X Y : SimplicialSet} (f : SSetHom X Y) :
    MarkedHom (MarkedSSet.flat X) (MarkedSSet.flat Y) where
  toSSetHom := f
  map_marked := fun {e} he => by
    rcases he with ⟨x, rfl⟩
    exact ⟨f.app 0 x, (f.natural deg0Hom x).symm⟩

/-- Left lifting property in `MarkedSSet`. -/
def MarkedHasLLP {A B E S : MarkedSSet} (i : MarkedHom A B) (p : MarkedHom E S) : Prop :=
  ∀ (u : MarkedHom A E) (v : MarkedHom B S),
    MarkedHom.comp p u = MarkedHom.comp v i →
    ∃ h : MarkedHom B E, MarkedHom.comp h i = u ∧ MarkedHom.comp p h = v

/-- Right lifting property against all four classes of Lurie HTT Def. 3.1.1.1 marked anodyne
generators:
1. Inner horns `(Λⁿ_k)♭ ↪ (Δⁿ)♭` (`0 < k < n`);
2. Marked left horns `(Λⁿ_0, {01}) ↪ (Δⁿ, {01})` (`n ≥ 1`);
3. 2-out-of-3 marking `(Δ², {01, 12}) ↪ (Δ²)♯`;
4. Kan complex marking `K♭ ↪ K♯` for every Kan complex `K`. -/
def HasRLPMarkedAnodyneGen {E S : MarkedSSet} (p : MarkedHom E S) : Prop :=
  (∀ (n : Nat) (k : Fin (n + 1)), 0 < k.val → k.val < n →
    MarkedHasLLP (MarkedHom.flatMap (hornIncl n k)) p) ∧
  (∀ (n : Nat) (hn : 1 ≤ n), MarkedHasLLP (markedLeftHornIncl n hn) p) ∧
  MarkedHasLLP twoOfThreeIncl p ∧
  (∀ (K : SimplicialSet), IsKanComplex K → MarkedHasLLP (flatToSharp K) p)

/-- A morphism `i : A⁺ → B⁺` of marked simplicial sets is **marked anodyne** (Lurie HTT 3.1.1.1)
if it lies in the weakly saturated class generated by the four generator families, i.e.,
has the left lifting property against every morphism with the RLP against those generators. -/
def IsMarkedAnodyne {A B : MarkedSSet} (i : MarkedHom A B) : Prop :=
  ∀ (E S : MarkedSSet) (p : MarkedHom E S), HasRLPMarkedAnodyneGen p → MarkedHasLLP i p

/-- Right lifting property against the generating cofibrations of `MarkedSSet`:
1. Flat boundary inclusions `(∂Δᵐ)♭ ↪ (Δᵐ)♭` (`m ≥ 0`);
2. Edge marking inclusion `(Δ¹)♭ ↪ (Δ¹)♯`. -/
def HasRLPMarkedCofibGen {E S : MarkedSSet} (p : MarkedHom E S) : Prop :=
  (∀ (m : Nat), MarkedHasLLP (MarkedHom.flatMap (boundaryIncl m)) p) ∧
  MarkedHasLLP (flatToSharp (stdSimplex 1)) p

/-- A morphism `j : C⁺ → D⁺` of marked simplicial sets is a **marked cofibration** if it lies
in the weakly saturated class generated by `{(∂Δᵐ)♭ ↪ (Δᵐ)♭}` and `{(Δ¹)♭ ↪ (Δ¹)♯}`. -/
def IsMarkedCofibration {C D : MarkedSSet} (j : MarkedHom C D) : Prop :=
  ∀ (E S : MarkedSSet) (p : MarkedHom E S), HasRLPMarkedCofibGen p → MarkedHasLLP j p

/-! ## 7. Main Theorem (MathOverflow 454496: Parts A & B) -/

theorem main :
    -- Part A1: Exact necessary and sufficient unique descent criterion from X to (K × Δ¹) ⋄ B
    (∀ (K B M : SimplicialSet) (kbar : SSetHom (lurieX K B) M) (g : SSetHom B M),
      (∃ k : SSetHom (altJoin K B) M,
        (SSetHom.comp k (altJoinQuot K B) = kbar ∧ SSetHom.comp k (altJoinInr K B) = g) ∧
        ∀ k' : SSetHom (altJoin K B) M,
          (SSetHom.comp k' (altJoinQuot K B) = kbar ∧ SSetHom.comp k' (altJoinInr K B) = g) → k' = k) ↔
      SSetHom.comp kbar (sliceOneIncl K B) = SSetHom.comp g (sliceOneProjB K B)) ∧
    -- Part A2: Validity of Lurie HTT Lemma 5.2.3.1 (any extension of k̄₀ on X₀ ⊇ K × Δ¹ × B × {1} descends)
    (∀ (K B X₀ M : SimplicialSet)
        (j₀ : SSetHom X₀ (lurieX K B))
        (ι₁_tilde : SSetHom (ssetProd (ssetProd K (stdSimplex 1)) B) X₀)
        (_ : SSetHom.comp j₀ ι₁_tilde = sliceOneIncl K B)
        (kbar₀ : SSetHom X₀ M)
        (g : SSetHom B M)
        (_ : SSetHom.comp kbar₀ ι₁_tilde = SSetHom.comp g (sliceOneProjB K B))
        (kbar : SSetHom (lurieX K B) M)
        (_ : SSetHom.comp kbar j₀ = kbar₀),
      ∃ k : SSetHom (altJoin K B) M,
        (SSetHom.comp k (altJoinQuot K B) = kbar ∧ SSetHom.comp k (altJoinInr K B) = g) ∧
        ∀ k' : SSetHom (altJoin K B) M,
          (SSetHom.comp k' (altJoinQuot K B) = kbar ∧ SSetHom.comp k' (altJoinInr K B) = g) → k' = k) ∧
    -- Part A3: Non-degeneracy — X is genuinely different from (K × Δ¹) ⋄ B
    (∃ (K B M : SimplicialSet) (f : SSetHom (lurieX K B) M),
      ¬ ∃ k : SSetHom (altJoin K B) M, SSetHom.comp k (altJoinQuot K B) = f) ∧
    -- Part B (B1 & B2): Pushout-join of any marked anodyne morphism and any marked cofibration
    -- under the marked Joyal join X⁺ ⋆ Y⁺ is marked anodyne
    (∀ (A B C D : MarkedSSet) (i : MarkedHom A B) (j : MarkedHom C D),
      IsMarkedAnodyne i → IsMarkedCofibration j → IsMarkedAnodyne (pushoutJoin i j)) := by
  sorry

end OMA.S_mo_454496
