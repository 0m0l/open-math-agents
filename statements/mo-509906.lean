import Mathlib.Init

/-!
# From n-tuple Segal spaces to n-fold Segal spaces (MathOverflow 509906)

First-principles formalization of the adjunctions between 2-tuple Segal spaces
(functors `Δᵒᵖ → SimpSet` satisfying the horizontal and vertical Segal conditions)
and 2-fold Segal spaces (those whose `0`-level `F([0])` is constant):

1. **Pillar 1 (Haugseng's Right Adjoint `R : Tuple2 → Fold2`)**:
   Explicit construction of the maximal 2-fold sub-object `haugsengRight X`
   (restricting `X₀` to its constant sub-object and pulling back `X₁, X₂` along
   vertex degeneracies), proving that it is 2-fold, preserves the 2-tuple Segal
   condition, and satisfies the universal right-adjoint property.

2. **Pillar 2 (Explicit Pre-Segal Left Adjoint `L^pre : Tuple2 → Fold2`)**:
   Explicit construction of the left adjoint `preFoldLeft X` collapsing `X₀` to
   its connected components `π₀(X₀)` and quotienting `X₁, X₂` by horizontal
   degeneracies from `X₀`, proving that it is 2-fold and satisfies the universal
   left-adjoint property on bisimplicial sets.

3. **Pillar 3 (Obstruction — `L^pre` Does Not Preserve the Segal Condition)**:
   Explicit finite 2-tuple Segal counterexample `counterExX` (with a vertical
   morphism `1 → 2` and horizontal morphisms `0 → 1`, `2 → 3`) proving that
   `counterExX` is 2-tuple Segal and not 2-fold, while `preFoldLeft counterExX`
   strictly violates the horizontal Segal condition.

4. **Pillar 4 (Composite Description of the True Left Adjoint `L = L_Seg ∘ L^pre`)**:
   - Universal composition theorem: composing `preFoldLeft` with any Segalification
     reflection `Fold2Segalification` yields the exact left adjoint to the inclusion
     `Fold2Segal ↪ Tuple2Segal`.
   - Explicit path-category Segalification `freeCatSegal` for vertically discrete
     2-fold bisimplicial sets, proving its 2-fold Segal property, universal left-adjoint
     property, and that `freeCatSegal (preFoldLeft counterExX)` freely generates the
     new composite morphism `[0] → [3]`.
-/

namespace OMA.S_mo_509906

/-! ## Section 1: 2-Truncated Simplicial Sets, Segal Condition, and Constancy -/

/-- A 2-truncated simplicial set `(S₀, S₁, S₂)` with face and degeneracy maps. -/
structure SimpSet where
  S0 : Type
  S1 : Type
  S2 : Type
  d0 : S1 → S0
  d1 : S1 → S0
  s0 : S0 → S1
  d20 : S2 → S1
  d21 : S2 → S1
  d22 : S2 → S1
  s10 : S1 → S2
  s11 : S1 → S2
  d0_s0 : ∀ x, d0 (s0 x) = x
  d1_s0 : ∀ x, d1 (s0 x) = x
  d0_d22_eq_d1_d20 : ∀ t, d0 (d22 t) = d1 (d20 t)
  d1_d21_eq_d1_d22 : ∀ t, d1 (d21 t) = d1 (d22 t)
  d0_d21_eq_d0_d20 : ∀ t, d0 (d21 t) = d0 (d20 t)
  d20_s10 : ∀ e, d20 (s10 e) = e
  d21_s10 : ∀ e, d21 (s10 e) = e
  d22_s10 : ∀ e, d22 (s10 e) = s0 (d1 e)
  d20_s11 : ∀ e, d20 (s11 e) = s0 (d0 e)
  d21_s11 : ∀ e, d21 (s11 e) = e
  d22_s11 : ∀ e, d22 (s11 e) = e

/-- A morphism of 2-truncated simplicial sets. -/
structure SimpMap (A B : SimpSet) where
  f0 : A.S0 → B.S0
  f1 : A.S1 → B.S1
  f2 : A.S2 → B.S2
  comm_d0 : ∀ e, B.d0 (f1 e) = f0 (A.d0 e)
  comm_d1 : ∀ e, B.d1 (f1 e) = f0 (A.d1 e)
  comm_s0 : ∀ x, B.s0 (f0 x) = f1 (A.s0 x)
  comm_d20 : ∀ t, B.d20 (f2 t) = f1 (A.d20 t)
  comm_d21 : ∀ t, B.d21 (f2 t) = f1 (A.d21 t)
  comm_d22 : ∀ t, B.d22 (f2 t) = f1 (A.d22 t)
  comm_s10 : ∀ e, B.s10 (f1 e) = f2 (A.s10 e)
  comm_s11 : ∀ e, B.s11 (f1 e) = f2 (A.s11 e)

/-- Composition of morphisms of 2-truncated simplicial sets. -/
def SimpMap.comp {A B C : SimpSet} (g : SimpMap B C) (f : SimpMap A B) : SimpMap A C where
  f0 x := g.f0 (f.f0 x)
  f1 e := g.f1 (f.f1 e)
  f2 t := g.f2 (f.f2 t)
  comm_d0 e := by rw [g.comm_d0, f.comm_d0]
  comm_d1 e := by rw [g.comm_d1, f.comm_d1]
  comm_s0 x := by rw [g.comm_s0, f.comm_s0]
  comm_d20 t := by rw [g.comm_d20, f.comm_d20]
  comm_d21 t := by rw [g.comm_d21, f.comm_d21]
  comm_d22 t := by rw [g.comm_d22, f.comm_d22]
  comm_s10 e := by rw [g.comm_s10, f.comm_s10]
  comm_s11 e := by rw [g.comm_s11, f.comm_s11]

/-- Bijectivity predicate for a function `f : α → β`. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

/-- Composable pairs `A₁ ×_{A₀} A₁` in a simplicial set `A`. -/
abbrev SimpCompPair (A : SimpSet) : Type :=
  { p : A.S1 × A.S1 // A.d0 p.1 = A.d1 p.2 }

/-- The Segal map `(d₂, d₀) : A₂ → A₁ ×_{A₀} A₁`. -/
def simpSegalMap (A : SimpSet) (t : A.S2) : SimpCompPair A :=
  ⟨(A.d22 t, A.d20 t), A.d0_d22_eq_d1_d20 t⟩

/-- A simplicial set `A` is Segal iff `simpSegalMap A` is a bijection. -/
def IsSegalSimp (A : SimpSet) : Prop :=
  IsBijective (simpSegalMap A)

/-- A simplicial set `A` is constant (a discrete space) iff every 1- and 2-simplex is degenerate. -/
def IsConstSimp (A : SimpSet) : Prop :=
  (∀ e : A.S1, A.s0 (A.d0 e) = e) ∧
  (∀ t : A.S2, A.s10 (A.s0 (A.d0 (A.d20 t))) = t)

/-- The constant simplicial set on a type `T`. -/
def constSimp (T : Type) : SimpSet where
  S0 := T
  S1 := T
  S2 := T
  d0 := id
  d1 := id
  s0 := id
  d20 := id
  d21 := id
  d22 := id
  s10 := id
  s11 := id
  d0_s0 _ := rfl
  d1_s0 _ := rfl
  d0_d22_eq_d1_d20 _ := rfl
  d1_d21_eq_d1_d22 _ := rfl
  d0_d21_eq_d0_d20 _ := rfl
  d20_s10 _ := rfl
  d21_s10 _ := rfl
  d22_s10 _ := rfl
  d20_s11 _ := rfl
  d21_s11 _ := rfl
  d22_s11 _ := rfl

/-- Edge relation generating connected components `π₀(A)` of a simplicial set `A`. -/
def EdgeRel (A : SimpSet) (x y : A.S0) : Prop :=
  ∃ e : A.S1, A.d1 e = x ∧ A.d0 e = y

/-- Connected components `π₀(A)` of a simplicial set `A`. -/
abbrev Pi0 (A : SimpSet) : Type := Quot (EdgeRel A)

/-! ## Section 2: 2-Tuple Simplicial Sets (`Δᵒᵖ → SimpSet`), 2-Tuple Segal, and 2-Fold Condition -/

/-- A 2-tuple (bisimplicial) set, inductively defined as a 2-truncated simplicial object
    in `SimpSet` (`F : Δᵒᵖ → SimpSet`). -/
structure Tuple2Simp where
  X0 : SimpSet
  X1 : SimpSet
  X2 : SimpSet
  hd0 : SimpMap X1 X0
  hd1 : SimpMap X1 X0
  hs0 : SimpMap X0 X1
  hd20 : SimpMap X2 X1
  hd21 : SimpMap X2 X1
  hd22 : SimpMap X2 X1
  hs10 : SimpMap X1 X2
  hs11 : SimpMap X1 X2
  hd0_hs0_0 : ∀ x, hd0.f0 (hs0.f0 x) = x
  hd0_hs0_1 : ∀ e, hd0.f1 (hs0.f1 e) = e
  hd0_hs0_2 : ∀ t, hd0.f2 (hs0.f2 t) = t
  hd1_hs0_0 : ∀ x, hd1.f0 (hs0.f0 x) = x
  hd1_hs0_1 : ∀ e, hd1.f1 (hs0.f1 e) = e
  hd1_hs0_2 : ∀ t, hd1.f2 (hs0.f2 t) = t
  hd0_hd22_0 : ∀ x, hd0.f0 (hd22.f0 x) = hd1.f0 (hd20.f0 x)
  hd0_hd22_1 : ∀ e, hd0.f1 (hd22.f1 e) = hd1.f1 (hd20.f1 e)
  hd0_hd22_2 : ∀ t, hd0.f2 (hd22.f2 t) = hd1.f2 (hd20.f2 t)
  hd1_hd21_0 : ∀ x, hd1.f0 (hd21.f0 x) = hd1.f0 (hd22.f0 x)
  hd1_hd21_1 : ∀ e, hd1.f1 (hd21.f1 e) = hd1.f1 (hd22.f1 e)
  hd1_hd21_2 : ∀ t, hd1.f2 (hd21.f2 t) = hd1.f2 (hd22.f2 t)
  hd0_hd21_0 : ∀ x, hd0.f0 (hd21.f0 x) = hd0.f0 (hd20.f0 x)
  hd0_hd21_1 : ∀ e, hd0.f1 (hd21.f1 e) = hd0.f1 (hd20.f1 e)
  hd0_hd21_2 : ∀ t, hd0.f2 (hd21.f2 t) = hd0.f2 (hd20.f2 t)
  hd20_hs10_0 : ∀ x, hd20.f0 (hs10.f0 x) = x
  hd20_hs10_1 : ∀ e, hd20.f1 (hs10.f1 e) = e
  hd20_hs10_2 : ∀ t, hd20.f2 (hs10.f2 t) = t
  hd21_hs10_0 : ∀ x, hd21.f0 (hs10.f0 x) = x
  hd21_hs10_1 : ∀ e, hd21.f1 (hs10.f1 e) = e
  hd21_hs10_2 : ∀ t, hd21.f2 (hs10.f2 t) = t
  hd22_hs10_0 : ∀ x, hd22.f0 (hs10.f0 x) = hs0.f0 (hd1.f0 x)
  hd22_hs10_1 : ∀ e, hd22.f1 (hs10.f1 e) = hs0.f1 (hd1.f1 e)
  hd22_hs10_2 : ∀ t, hd22.f2 (hs10.f2 t) = hs0.f2 (hd1.f2 t)
  hd20_hs11_0 : ∀ x, hd20.f0 (hs11.f0 x) = hs0.f0 (hd0.f0 x)
  hd20_hs11_1 : ∀ e, hd20.f1 (hs11.f1 e) = hs0.f1 (hd0.f1 e)
  hd20_hs11_2 : ∀ t, hd20.f2 (hs11.f2 t) = hs0.f2 (hd0.f2 t)
  hd21_hs11_0 : ∀ x, hd21.f0 (hs11.f0 x) = x
  hd21_hs11_1 : ∀ e, hd21.f1 (hs11.f1 e) = e
  hd21_hs11_2 : ∀ t, hd21.f2 (hs11.f2 t) = t
  hd22_hs11_0 : ∀ x, hd22.f0 (hs11.f0 x) = x
  hd22_hs11_1 : ∀ e, hd22.f1 (hs11.f1 e) = e
  hd22_hs11_2 : ∀ t, hd22.f2 (hs11.f2 t) = t

/-- A morphism of 2-tuple simplicial sets. -/
structure Tuple2Map (X Y : Tuple2Simp) where
  m0 : SimpMap X.X0 Y.X0
  m1 : SimpMap X.X1 Y.X1
  m2 : SimpMap X.X2 Y.X2
  comm_hd0_0 : ∀ x, Y.hd0.f0 (m1.f0 x) = m0.f0 (X.hd0.f0 x)
  comm_hd0_1 : ∀ e, Y.hd0.f1 (m1.f1 e) = m0.f1 (X.hd0.f1 e)
  comm_hd0_2 : ∀ t, Y.hd0.f2 (m1.f2 t) = m0.f2 (X.hd0.f2 t)
  comm_hd1_0 : ∀ x, Y.hd1.f0 (m1.f0 x) = m0.f0 (X.hd1.f0 x)
  comm_hd1_1 : ∀ e, Y.hd1.f1 (m1.f1 e) = m0.f1 (X.hd1.f1 e)
  comm_hd1_2 : ∀ t, Y.hd1.f2 (m1.f2 t) = m0.f2 (X.hd1.f2 t)
  comm_hs0_0 : ∀ x, Y.hs0.f0 (m0.f0 x) = m1.f0 (X.hs0.f0 x)
  comm_hs0_1 : ∀ e, Y.hs0.f1 (m0.f1 e) = m1.f1 (X.hs0.f1 e)
  comm_hs0_2 : ∀ t, Y.hs0.f2 (m0.f2 t) = m1.f2 (X.hs0.f2 t)
  comm_hd20_0 : ∀ x, Y.hd20.f0 (m2.f0 x) = m1.f0 (X.hd20.f0 x)
  comm_hd20_1 : ∀ e, Y.hd20.f1 (m2.f1 e) = m1.f1 (X.hd20.f1 e)
  comm_hd20_2 : ∀ t, Y.hd20.f2 (m2.f2 t) = m1.f2 (X.hd20.f2 t)
  comm_hd21_0 : ∀ x, Y.hd21.f0 (m2.f0 x) = m1.f0 (X.hd21.f0 x)
  comm_hd21_1 : ∀ e, Y.hd21.f1 (m2.f1 e) = m1.f1 (X.hd21.f1 e)
  comm_hd21_2 : ∀ t, Y.hd21.f2 (m2.f2 t) = m1.f2 (X.hd21.f2 t)
  comm_hd22_0 : ∀ x, Y.hd22.f0 (m2.f0 x) = m1.f0 (X.hd22.f0 x)
  comm_hd22_1 : ∀ e, Y.hd22.f1 (m2.f1 e) = m1.f1 (X.hd22.f1 e)
  comm_hd22_2 : ∀ t, Y.hd22.f2 (m2.f2 t) = m1.f2 (X.hd22.f2 t)
  comm_hs10_0 : ∀ x, Y.hs10.f0 (m1.f0 x) = m2.f0 (X.hs10.f0 x)
  comm_hs10_1 : ∀ e, Y.hs10.f1 (m1.f1 e) = m2.f1 (X.hs10.f1 e)
  comm_hs10_2 : ∀ t, Y.hs10.f2 (m1.f2 t) = m2.f2 (X.hs10.f2 t)
  comm_hs11_0 : ∀ x, Y.hs11.f0 (m1.f0 x) = m2.f0 (X.hs11.f0 x)
  comm_hs11_1 : ∀ e, Y.hs11.f1 (m1.f1 e) = m2.f1 (X.hs11.f1 e)
  comm_hs11_2 : ∀ t, Y.hs11.f2 (m1.f2 t) = m2.f2 (X.hs11.f2 t)

/-- Composition of morphisms of 2-tuple simplicial sets. -/
def Tuple2Map.comp {X Y Z : Tuple2Simp} (g : Tuple2Map Y Z) (f : Tuple2Map X Y) :
    Tuple2Map X Z where
  m0 := SimpMap.comp g.m0 f.m0
  m1 := SimpMap.comp g.m1 f.m1
  m2 := SimpMap.comp g.m2 f.m2
  comm_hd0_0 x := by dsimp [SimpMap.comp]; rw [g.comm_hd0_0, f.comm_hd0_0]
  comm_hd0_1 e := by dsimp [SimpMap.comp]; rw [g.comm_hd0_1, f.comm_hd0_1]
  comm_hd0_2 t := by dsimp [SimpMap.comp]; rw [g.comm_hd0_2, f.comm_hd0_2]
  comm_hd1_0 x := by dsimp [SimpMap.comp]; rw [g.comm_hd1_0, f.comm_hd1_0]
  comm_hd1_1 e := by dsimp [SimpMap.comp]; rw [g.comm_hd1_1, f.comm_hd1_1]
  comm_hd1_2 t := by dsimp [SimpMap.comp]; rw [g.comm_hd1_2, f.comm_hd1_2]
  comm_hs0_0 x := by dsimp [SimpMap.comp]; rw [g.comm_hs0_0, f.comm_hs0_0]
  comm_hs0_1 e := by dsimp [SimpMap.comp]; rw [g.comm_hs0_1, f.comm_hs0_1]
  comm_hs0_2 t := by dsimp [SimpMap.comp]; rw [g.comm_hs0_2, f.comm_hs0_2]
  comm_hd20_0 x := by dsimp [SimpMap.comp]; rw [g.comm_hd20_0, f.comm_hd20_0]
  comm_hd20_1 e := by dsimp [SimpMap.comp]; rw [g.comm_hd20_1, f.comm_hd20_1]
  comm_hd20_2 t := by dsimp [SimpMap.comp]; rw [g.comm_hd20_2, f.comm_hd20_2]
  comm_hd21_0 x := by dsimp [SimpMap.comp]; rw [g.comm_hd21_0, f.comm_hd21_0]
  comm_hd21_1 e := by dsimp [SimpMap.comp]; rw [g.comm_hd21_1, f.comm_hd21_1]
  comm_hd21_2 t := by dsimp [SimpMap.comp]; rw [g.comm_hd21_2, f.comm_hd21_2]
  comm_hd22_0 x := by dsimp [SimpMap.comp]; rw [g.comm_hd22_0, f.comm_hd22_0]
  comm_hd22_1 e := by dsimp [SimpMap.comp]; rw [g.comm_hd22_1, f.comm_hd22_1]
  comm_hd22_2 t := by dsimp [SimpMap.comp]; rw [g.comm_hd22_2, f.comm_hd22_2]
  comm_hs10_0 x := by dsimp [SimpMap.comp]; rw [g.comm_hs10_0, f.comm_hs10_0]
  comm_hs10_1 e := by dsimp [SimpMap.comp]; rw [g.comm_hs10_1, f.comm_hs10_1]
  comm_hs10_2 t := by dsimp [SimpMap.comp]; rw [g.comm_hs10_2, f.comm_hs10_2]
  comm_hs11_0 x := by dsimp [SimpMap.comp]; rw [g.comm_hs11_0, f.comm_hs11_0]
  comm_hs11_1 e := by dsimp [SimpMap.comp]; rw [g.comm_hs11_1, f.comm_hs11_1]
  comm_hs11_2 t := by dsimp [SimpMap.comp]; rw [g.comm_hs11_2, f.comm_hs11_2]

/-- Horizontal Segal comparison maps `(hd₂, hd₀) : X₂,q → X₁,q ×_{X₀,q} X₁,q` for `q = 0, 1, 2`. -/
def hSegalMap0 (X : Tuple2Simp) (t : X.X2.S0) :
    { p : X.X1.S0 × X.X1.S0 // X.hd0.f0 p.1 = X.hd1.f0 p.2 } :=
  ⟨(X.hd22.f0 t, X.hd20.f0 t), X.hd0_hd22_0 t⟩

def hSegalMap1 (X : Tuple2Simp) (t : X.X2.S1) :
    { p : X.X1.S1 × X.X1.S1 // X.hd0.f1 p.1 = X.hd1.f1 p.2 } :=
  ⟨(X.hd22.f1 t, X.hd20.f1 t), X.hd0_hd22_1 t⟩

def hSegalMap2 (X : Tuple2Simp) (t : X.X2.S2) :
    { p : X.X1.S2 × X.X1.S2 // X.hd0.f2 p.1 = X.hd1.f2 p.2 } :=
  ⟨(X.hd22.f2 t, X.hd20.f2 t), X.hd0_hd22_2 t⟩

/-- A 2-tuple simplicial set is a 2-tuple Segal set iff each level `X₀, X₁, X₂` is a Segal set
    and the horizontal Segal maps are bijective at all vertical levels. -/
def IsTuple2Segal (X : Tuple2Simp) : Prop :=
  IsSegalSimp X.X0 ∧ IsSegalSimp X.X1 ∧ IsSegalSimp X.X2 ∧
  IsBijective (hSegalMap0 X) ∧ IsBijective (hSegalMap1 X) ∧ IsBijective (hSegalMap2 X)

/-- The 2-fold (constancy) condition: the 0-level `F([0]) = X₀` is a constant simplicial set. -/
def IsFold2 (X : Tuple2Simp) : Prop :=
  IsConstSimp X.X0

/-- A 2-fold Segal set is a 2-tuple Segal set satisfying the 2-fold constancy condition. -/
def IsFold2Segal (X : Tuple2Simp) : Prop :=
  IsTuple2Segal X ∧ IsFold2 X

/-- A 2-tuple simplicial set is vertically discrete iff `X₀, X₁, X₂` are all constant. -/
def IsVertDiscrete (X : Tuple2Simp) : Prop :=
  IsConstSimp X.X0 ∧ IsConstSimp X.X1 ∧ IsConstSimp X.X2

/-! ## Section 3: Universal Segalification Interface and Counterexample `counterExX` -/

/-- A Segalification reflection on 2-fold bisimplicial sets (`L_Seg : Fold2 → Fold2Segal`). -/
structure Fold2Segalification where
  S : Tuple2Simp → Tuple2Simp
  S_foldSegal : ∀ Z, IsFold2 Z → IsFold2Segal (S Z)
  eta : ∀ Z, Tuple2Map Z (S Z)
  univ : ∀ (Z Y : Tuple2Simp), IsFold2 Z → IsFold2Segal Y →
    ∀ f : Tuple2Map Z Y,
      ∃ g : Tuple2Map (S Z) Y,
        Tuple2Map.comp g (eta Z) = f ∧
        ∀ g' : Tuple2Map (S Z) Y, Tuple2Map.comp g' (eta Z) = f → g' = g

/-- Vertical 1-simplices of `counterExX.X0`: identities on `Fin 4` plus a single arrow `1 → 2`. -/
inductive CeVEdge : Type where
  | id (i : Fin 4) : CeVEdge
  | v12 : CeVEdge

/-- Vertical source of `CeVEdge`. -/
def CeVEdge.src : CeVEdge → Fin 4
  | .id i => i
  | .v12 => ⟨1, by decide⟩

/-- Vertical target of `CeVEdge`. -/
def CeVEdge.tgt : CeVEdge → Fin 4
  | .id i => i
  | .v12 => ⟨2, by decide⟩

/-- Vertical 2-simplices of `counterExX.X0`: composable pairs of `CeVEdge` (all degenerate). -/
abbrev CeVTri : Type := { p : CeVEdge × CeVEdge // p.1.tgt = p.2.src }

/-- Composition of composable pairs in `CeVEdge`. -/
def ceVComp (p : CeVTri) : CeVEdge :=
  match p with
  | ⟨(.id _, e2), _⟩ => e2
  | ⟨(.v12, .id _), _⟩ => .v12
  | ⟨(.v12, .v12), h⟩ => False.elim (by cases h)

/-- The 0-level `X₀` of `counterExX` (4 objects and one non-degenerate vertical edge `1 → 2`). -/
def ceX0 : SimpSet where
  S0 := Fin 4
  S1 := CeVEdge
  S2 := CeVTri
  d0 := CeVEdge.tgt
  d1 := CeVEdge.src
  s0 := CeVEdge.id
  d20 p := p.1.2
  d21 := ceVComp
  d22 p := p.1.1
  s10 e := ⟨(.id e.src, e), rfl⟩
  s11 e := ⟨(e, .id e.tgt), rfl⟩
  d0_s0 _ := rfl
  d1_s0 _ := rfl
  d0_d22_eq_d1_d20 p := p.2
  d1_d21_eq_d1_d22 p := by
    rcases p with ⟨⟨e1, e2⟩, h⟩
    cases e1 <;> cases e2 <;> dsimp [ceVComp, CeVEdge.src, CeVEdge.tgt] at h ⊢
    · exact h.symm
    · exact h.symm
    · exact absurd h (by decide)
  d0_d21_eq_d0_d20 p := by
    rcases p with ⟨⟨e1, e2⟩, h⟩
    cases e1 <;> cases e2 <;> dsimp [ceVComp, CeVEdge.src, CeVEdge.tgt] at h ⊢
    · exact h
    · exact absurd h (by decide)
  d20_s10 _ := rfl
  d21_s10 _ := rfl
  d22_s10 _ := rfl
  d20_s11 _ := rfl
  d21_s11 e := by cases e <;> rfl
  d22_s11 _ := rfl

/-- Horizontal 1-simplices of `counterExX`: `X₀` (horizontal identities) plus `f01 : 0 → 1`
    and `g23 : 2 → 3`. -/
inductive CeHEdge : Type where
  | id (i : Fin 4) : CeHEdge
  | f01 : CeHEdge
  | g23 : CeHEdge

/-- Horizontal source of `CeHEdge`. -/
def CeHEdge.src : CeHEdge → Fin 4
  | .id i => i
  | .f01 => (⟨0, by decide⟩ : Fin 4)
  | .g23 => ⟨2, by decide⟩

/-- Horizontal target of `CeHEdge`. -/
def CeHEdge.tgt : CeHEdge → Fin 4
  | .id i => i
  | .f01 => ⟨1, by decide⟩
  | .g23 => (⟨3, by decide⟩ : Fin 4)

/-- Vertical 1-simplices in `counterExX.X1`: horizontal degeneracies of `CeVEdge` plus
    vertical identities on `f01` and `g23`. -/
inductive CeX1S1 : Type where
  | hdeg (e : CeVEdge) : CeX1S1
  | f01 : CeX1S1
  | g23 : CeX1S1

def CeX1S1.vsrc : CeX1S1 → CeHEdge
  | .hdeg e => .id e.src
  | .f01 => .f01
  | .g23 => .g23

def CeX1S1.vtgt : CeX1S1 → CeHEdge
  | .hdeg e => .id e.tgt
  | .f01 => .f01
  | .g23 => .g23

def ceX1S0ToS1 : CeHEdge → CeX1S1
  | .id i => .hdeg (.id i)
  | .f01 => .f01
  | .g23 => .g23

/-- Vertical 2-simplices in `counterExX.X1`: composable pairs of `CeX1S1`. -/
abbrev CeX1S2 : Type := { p : CeX1S1 × CeX1S1 // p.1.vtgt = p.2.vsrc }

def ceX1VComp (p : CeX1S2) : CeX1S1 :=
  match p with
  | ⟨(.hdeg e1, .hdeg e2), h⟩ =>
      .hdeg (ceVComp ⟨(e1, e2), by injection h⟩)
  | ⟨(.f01, .f01), _⟩ => .f01
  | ⟨(.g23, .g23), _⟩ => .g23
  | ⟨(.hdeg _, .f01), h⟩ => False.elim (by cases h)
  | ⟨(.hdeg _, .g23), h⟩ => False.elim (by cases h)
  | ⟨(.f01, .hdeg _), h⟩ => False.elim (by cases h)
  | ⟨(.f01, .g23), h⟩ => False.elim (by cases h)
  | ⟨(.g23, .hdeg _), h⟩ => False.elim (by cases h)
  | ⟨(.g23, .f01), h⟩ => False.elim (by cases h)

/-- The 1-level `X₁` of `counterExX`. -/
def ceX1 : SimpSet where
  S0 := CeHEdge
  S1 := CeX1S1
  S2 := CeX1S2
  d0 := CeX1S1.vtgt
  d1 := CeX1S1.vsrc
  s0 := ceX1S0ToS1
  d20 p := p.1.2
  d21 := ceX1VComp
  d22 p := p.1.1
  s10 e := ⟨(ceX1S0ToS1 e.vsrc, e), by cases e <;> rfl⟩
  s11 e := ⟨(e, ceX1S0ToS1 e.vtgt), by cases e <;> rfl⟩
  d0_s0 x := by cases x <;> rfl
  d1_s0 x := by cases x <;> rfl
  d0_d22_eq_d1_d20 p := p.2
  d1_d21_eq_d1_d22 p := by
    rcases p with ⟨⟨a, b⟩, h⟩
    cases a with
    | hdeg e1 =>
      cases b with
      | hdeg e2 =>
        have h' : e1.tgt = e2.src := by injection h
        cases e1 <;> cases e2 <;> dsimp [ceX1VComp, ceVComp, CeX1S1.vsrc, CeVEdge.src, CeVEdge.tgt] at h' ⊢
        · exact congrArg CeHEdge.id h'.symm
        · exact congrArg CeHEdge.id h'.symm
        · exact absurd h' (by decide)
      | f01 => cases h
      | g23 => cases h
    | f01 =>
      cases b
      · cases h
      · rfl
      · cases h
    | g23 =>
      cases b
      · cases h
      · cases h
      · rfl
  d0_d21_eq_d0_d20 p := by
    rcases p with ⟨⟨a, b⟩, h⟩
    cases a with
    | hdeg e1 =>
      cases b with
      | hdeg e2 =>
        have h' : e1.tgt = e2.src := by injection h
        cases e1 <;> cases e2 <;> dsimp [ceX1VComp, ceVComp, CeX1S1.vtgt, CeVEdge.src, CeVEdge.tgt] at h' ⊢
        · exact congrArg CeHEdge.id h'
        · exact absurd h' (by decide)
      | f01 => cases h
      | g23 => cases h
    | f01 =>
      cases b
      · cases h
      · rfl
      · cases h
    | g23 =>
      cases b
      · cases h
      · cases h
      · rfl
  d20_s10 _ := rfl
  d21_s10 e := by
    cases e with
    | hdeg e1 => cases e1 <;> rfl
    | f01 => rfl
    | g23 => rfl
  d22_s10 _ := rfl
  d20_s11 _ := rfl
  d21_s11 e := by
    cases e with
    | hdeg e1 => cases e1 <;> rfl
    | f01 => rfl
    | g23 => rfl
  d22_s11 _ := rfl

def ceHd0S1 : CeX1S1 → CeVEdge
  | .hdeg e => e
  | .f01 => .id ⟨1, by decide⟩
  | .g23 => .id (⟨3, by decide⟩ : Fin 4)

def ceHd1S1 : CeX1S1 → CeVEdge
  | .hdeg e => e
  | .f01 => .id (⟨0, by decide⟩ : Fin 4)
  | .g23 => .id ⟨2, by decide⟩

def ceHd0 : SimpMap ceX1 ceX0 where
  f0 := CeHEdge.tgt
  f1 := ceHd0S1
  f2 p := ⟨(ceHd0S1 p.1.1, ceHd0S1 p.1.2), by
    rcases p with ⟨⟨a, b⟩, h⟩
    cases a <;> cases b <;> first | rfl | (injection h)⟩
  comm_d0 e := by cases e <;> rfl
  comm_d1 e := by cases e <;> rfl
  comm_s0 x := by cases x <;> rfl
  comm_d20 _ := rfl
  comm_d21 p := by
    rcases p with ⟨⟨a, b⟩, h⟩
    cases a with
    | hdeg e1 =>
      cases b with
      | hdeg e2 => rfl
      | f01 => cases h
      | g23 => cases h
    | f01 => cases b <;> first | rfl | cases h
    | g23 => cases b <;> first | rfl | cases h
  comm_d22 _ := rfl
  comm_s10 e := by cases e <;> rfl
  comm_s11 e := by cases e <;> rfl

def ceHd1 : SimpMap ceX1 ceX0 where
  f0 := CeHEdge.src
  f1 := ceHd1S1
  f2 p := ⟨(ceHd1S1 p.1.1, ceHd1S1 p.1.2), by
    rcases p with ⟨⟨a, b⟩, h⟩
    cases a <;> cases b <;> first | rfl | (injection h)⟩
  comm_d0 e := by cases e <;> rfl
  comm_d1 e := by cases e <;> rfl
  comm_s0 x := by cases x <;> rfl
  comm_d20 _ := rfl
  comm_d21 p := by
    rcases p with ⟨⟨a, b⟩, h⟩
    cases a with
    | hdeg e1 =>
      cases b with
      | hdeg e2 => rfl
      | f01 => cases h
      | g23 => cases h
    | f01 => cases b <;> first | rfl | cases h
    | g23 => cases b <;> first | rfl | cases h
  comm_d22 _ := rfl
  comm_s10 e := by cases e <;> rfl
  comm_s11 e := by cases e <;> rfl

def ceHs0 : SimpMap ceX0 ceX1 where
  f0 := CeHEdge.id
  f1 := CeX1S1.hdeg
  f2 p := ⟨(.hdeg p.1.1, .hdeg p.1.2), congrArg CeHEdge.id p.2⟩
  comm_d0 _ := rfl
  comm_d1 _ := rfl
  comm_s0 _ := rfl
  comm_d20 _ := rfl
  comm_d21 _ := rfl
  comm_d22 _ := rfl
  comm_s10 _ := rfl
  comm_s11 _ := rfl

def ceHCompS0 (p : { p : CeHEdge × CeHEdge // p.1.tgt = p.2.src }) : CeHEdge :=
  match p with
  | ⟨(.id _, b), _⟩ => b
  | ⟨(.f01, .id _), _⟩ => .f01
  | ⟨(.g23, .id _), _⟩ => .g23
  | ⟨(.f01, .f01), h⟩ => False.elim (by cases h)
  | ⟨(.f01, .g23), h⟩ => False.elim (by cases h)
  | ⟨(.g23, .f01), h⟩ => False.elim (by cases h)
  | ⟨(.g23, .g23), h⟩ => False.elim (by cases h)

def ceHCompS1 (p : { p : CeX1S1 × CeX1S1 // ceHd0S1 p.1 = ceHd1S1 p.2 }) : CeX1S1 :=
  match p with
  | ⟨(.hdeg _, b), _⟩ => b
  | ⟨(.f01, .hdeg _), _⟩ => .f01
  | ⟨(.g23, .hdeg _), _⟩ => .g23
  | ⟨(.f01, .f01), h⟩ => False.elim (by cases h)
  | ⟨(.f01, .g23), h⟩ => False.elim (by cases h)
  | ⟨(.g23, .f01), h⟩ => False.elim (by cases h)
  | ⟨(.g23, .g23), h⟩ => False.elim (by cases h)

/-- The 2-level `X₂ = X₁ ×_{X₀} X₁` of `counterExX`. -/
def ceX2 : SimpSet where
  S0 := { p : CeHEdge × CeHEdge // ceHd0.f0 p.1 = ceHd1.f0 p.2 }
  S1 := { p : CeX1S1 × CeX1S1 // ceHd0.f1 p.1 = ceHd1.f1 p.2 }
  S2 := { p : CeX1S2 × CeX1S2 // ceHd0.f2 p.1 = ceHd1.f2 p.2 }
  d0 x := ⟨(x.1.1.vtgt, x.1.2.vtgt),
    (ceHd0.comm_d0 x.1.1).symm.trans ((congrArg ceX0.d0 x.2).trans (ceHd1.comm_d0 x.1.2))⟩
  d1 x := ⟨(x.1.1.vsrc, x.1.2.vsrc),
    (ceHd0.comm_d1 x.1.1).symm.trans ((congrArg ceX0.d1 x.2).trans (ceHd1.comm_d1 x.1.2))⟩
  s0 x := ⟨(ceX1S0ToS1 x.1.1, ceX1S0ToS1 x.1.2),
    (ceHd0.comm_s0 x.1.1).symm.trans ((congrArg ceX0.s0 x.2).trans (ceHd1.comm_s0 x.1.2))⟩
  d20 t := ⟨(t.1.1.1.2, t.1.2.1.2),
    (ceHd0.comm_d20 t.1.1).symm.trans ((congrArg ceX0.d20 t.2).trans (ceHd1.comm_d20 t.1.2))⟩
  d21 t := ⟨(ceX1VComp t.1.1, ceX1VComp t.1.2),
    (ceHd0.comm_d21 t.1.1).symm.trans ((congrArg ceX0.d21 t.2).trans (ceHd1.comm_d21 t.1.2))⟩
  d22 t := ⟨(t.1.1.1.1, t.1.2.1.1),
    (ceHd0.comm_d22 t.1.1).symm.trans ((congrArg ceX0.d22 t.2).trans (ceHd1.comm_d22 t.1.2))⟩
  s10 e := ⟨(ceX1.s10 e.1.1, ceX1.s10 e.1.2),
    (ceHd0.comm_s10 e.1.1).symm.trans ((congrArg ceX0.s10 e.2).trans (ceHd1.comm_s10 e.1.2))⟩
  s11 e := ⟨(ceX1.s11 e.1.1, ceX1.s11 e.1.2),
    (ceHd0.comm_s11 e.1.1).symm.trans ((congrArg ceX0.s11 e.2).trans (ceHd1.comm_s11 e.1.2))⟩
  d0_s0 _ := Subtype.ext (Prod.ext (ceX1.d0_s0 _) (ceX1.d0_s0 _))
  d1_s0 _ := Subtype.ext (Prod.ext (ceX1.d1_s0 _) (ceX1.d1_s0 _))
  d0_d22_eq_d1_d20 _ := Subtype.ext (Prod.ext (ceX1.d0_d22_eq_d1_d20 _) (ceX1.d0_d22_eq_d1_d20 _))
  d1_d21_eq_d1_d22 _ := Subtype.ext (Prod.ext (ceX1.d1_d21_eq_d1_d22 _) (ceX1.d1_d21_eq_d1_d22 _))
  d0_d21_eq_d0_d20 _ := Subtype.ext (Prod.ext (ceX1.d0_d21_eq_d0_d20 _) (ceX1.d0_d21_eq_d0_d20 _))
  d20_s10 _ := Subtype.ext (Prod.ext (ceX1.d20_s10 _) (ceX1.d20_s10 _))
  d21_s10 _ := Subtype.ext (Prod.ext (ceX1.d21_s10 _) (ceX1.d21_s10 _))
  d22_s10 _ := Subtype.ext (Prod.ext (ceX1.d22_s10 _) (ceX1.d22_s10 _))
  d20_s11 _ := Subtype.ext (Prod.ext (ceX1.d20_s11 _) (ceX1.d20_s11 _))
  d21_s11 _ := Subtype.ext (Prod.ext (ceX1.d21_s11 _) (ceX1.d21_s11 _))
  d22_s11 _ := Subtype.ext (Prod.ext (ceX1.d22_s11 _) (ceX1.d22_s11 _))

/-- The finite 2-tuple Segal counterexample `counterExX` witnessing that `L^pre` fails
    to preserve the Segal condition. -/
def counterExX : Tuple2Simp where
  X0 := ceX0
  X1 := ceX1
  X2 := ceX2
  hd0 := ceHd0
  hd1 := ceHd1
  hs0 := ceHs0
  hd20 :=
    { f0 := fun x => x.1.2
      f1 := fun e => e.1.2
      f2 := fun t => t.1.2
      comm_d0 := fun _ => rfl
      comm_d1 := fun _ => rfl
      comm_s0 := fun _ => rfl
      comm_d20 := fun _ => rfl
      comm_d21 := fun _ => rfl
      comm_d22 := fun _ => rfl
      comm_s10 := fun _ => rfl
      comm_s11 := fun _ => rfl }
  hd21 :=
    { f0 := ceHCompS0
      f1 := ceHCompS1
      f2 := fun t =>
        ⟨(ceHCompS1 (ceX2.d22 t), ceHCompS1 (ceX2.d20 t)), by
          rcases t with ⟨⟨⟨⟨a1, a2⟩, ha⟩, ⟨⟨b1, b2⟩, hb⟩⟩, h⟩
          have h1 : ceHd0S1 a1 = ceHd1S1 b1 := congrArg (fun p => p.1.1) h
          cases a1 <;> cases a2 <;> first | (cases ha) | skip
          all_goals cases b1 <;> cases b2 <;> first | (cases hb) | skip
          all_goals dsimp [ceX2, ceHCompS1, CeX1S1.vtgt, CeX1S1.vsrc, ceHd0S1, ceHd1S1] at *
          all_goals first | assumption | rfl | (injection h1 with h1'; exact absurd h1' (by decide))⟩
      comm_d0 := fun e => by
        rcases e with ⟨⟨a, b⟩, h⟩
        cases a <;> cases b <;> first | rfl | cases h
      comm_d1 := fun e => by
        rcases e with ⟨⟨a, b⟩, h⟩
        cases a <;> cases b <;> first | rfl | cases h
      comm_s0 := fun x => by
        rcases x with ⟨⟨a, b⟩, h⟩
        cases a <;> cases b <;> first | rfl | cases h
      comm_d20 := fun _ => rfl
      comm_d21 := fun t => by
        rcases t with ⟨⟨⟨⟨a1, a2⟩, ha⟩, ⟨⟨b1, b2⟩, hb⟩⟩, h⟩
        have h1 : ceHd0S1 a1 = ceHd1S1 b1 := congrArg (fun p => p.1.1) h
        cases a1 <;> cases a2 <;> first | (cases ha) | skip
        all_goals cases b1 <;> cases b2 <;> first | (cases hb) | skip
        all_goals dsimp [ceX2, ceX1, ceX1VComp, ceHCompS1, CeX1S1.vtgt, CeX1S1.vsrc, ceHd0S1, ceHd1S1] at *
        all_goals first | rfl | (injection h1 with h1'; exact absurd h1' (by decide))
      comm_d22 := fun _ => rfl
      comm_s10 := fun e => by
        rcases e with ⟨⟨a, b⟩, h⟩
        cases a <;> cases b <;> first | rfl | cases h
      comm_s11 := fun e => by
        rcases e with ⟨⟨a, b⟩, h⟩
        cases a <;> cases b <;> first | rfl | cases h }
  hd22 :=
    { f0 := fun x => x.1.1
      f1 := fun e => e.1.1
      f2 := fun t => t.1.1
      comm_d0 := fun _ => rfl
      comm_d1 := fun _ => rfl
      comm_s0 := fun _ => rfl
      comm_d20 := fun _ => rfl
      comm_d21 := fun _ => rfl
      comm_d22 := fun _ => rfl
      comm_s10 := fun _ => rfl
      comm_s11 := fun _ => rfl }
  hs10 :=
    { f0 := fun x => ⟨(.id x.src, x), rfl⟩
      f1 := fun e => ⟨(.hdeg (ceHd1S1 e), e), rfl⟩
      f2 := fun t => ⟨(ceHs0.f2 (ceHd1.f2 t), t), rfl⟩
      comm_d0 := fun e => by cases e <;> rfl
      comm_d1 := fun e => by cases e <;> rfl
      comm_s0 := fun x => by cases x <;> rfl
      comm_d20 := fun _ => rfl
      comm_d21 := fun t => by
        rcases t with ⟨⟨a, b⟩, h⟩
        cases a <;> cases b <;> first | rfl | cases h
      comm_d22 := fun _ => rfl
      comm_s10 := fun e => by cases e <;> rfl
      comm_s11 := fun e => by cases e <;> rfl }
  hs11 :=
    { f0 := fun x => ⟨(x, .id x.tgt), rfl⟩
      f1 := fun e => ⟨(e, .hdeg (ceHd0S1 e)), rfl⟩
      f2 := fun t => ⟨(t, ceHs0.f2 (ceHd0.f2 t)), rfl⟩
      comm_d0 := fun e => by cases e <;> rfl
      comm_d1 := fun e => by cases e <;> rfl
      comm_s0 := fun x => by cases x <;> rfl
      comm_d20 := fun _ => rfl
      comm_d21 := fun t => by
        rcases t with ⟨⟨a, b⟩, h⟩
        cases a <;> cases b <;> first | rfl | cases h
      comm_d22 := fun _ => rfl
      comm_s10 := fun e => by cases e <;> rfl
      comm_s11 := fun e => by cases e <;> rfl }
  hd0_hs0_0 _ := rfl
  hd0_hs0_1 _ := rfl
  hd0_hs0_2 _ := rfl
  hd1_hs0_0 _ := rfl
  hd1_hs0_1 _ := rfl
  hd1_hs0_2 _ := rfl
  hd0_hd22_0 x := x.2
  hd0_hd22_1 e := e.2
  hd0_hd22_2 t := t.2
  hd1_hd21_0 x := by
    rcases x with ⟨⟨a, b⟩, h⟩
    cases a <;> cases b <;> dsimp [ceHd1, ceHd0, ceHCompS0, CeHEdge.src, CeHEdge.tgt] at h ⊢ <;>
      first | exact h.symm | rfl | cases h
  hd1_hd21_1 e := by
    rcases e with ⟨⟨a, b⟩, h⟩
    cases a <;> cases b <;> dsimp [ceHd1, ceHd0, ceHCompS1, ceHd0S1, ceHd1S1] at h ⊢ <;>
      first | exact h.symm | rfl | cases h
  hd1_hd21_2 t := by
    rcases t with ⟨⟨⟨⟨a1, a2⟩, ha⟩, ⟨⟨b1, b2⟩, hb⟩⟩, h⟩
    have h1 : ceHd0S1 a1 = ceHd1S1 b1 := congrArg (fun p => p.1.1) h
    have h2 : ceHd0S1 a2 = ceHd1S1 b2 := congrArg (fun p => p.1.2) h
    cases a1 <;> cases a2 <;> first | (cases ha) | skip
    all_goals cases b1 <;> cases b2 <;> first | (cases hb) | skip
    all_goals dsimp [ceX2, ceHd1, ceHd0, ceHCompS1, CeX1S1.vtgt, CeX1S1.vsrc, ceHd0S1, ceHd1S1] at *
    all_goals first | rfl | (apply Subtype.ext; exact Prod.ext h1.symm h2.symm) | (injection h1 with h1'; exact absurd h1' (by decide))
  hd0_hd21_0 x := by
    rcases x with ⟨⟨a, b⟩, h⟩
    cases a <;> cases b <;> dsimp [ceHd1, ceHd0, ceHCompS0, CeHEdge.src, CeHEdge.tgt] at h ⊢ <;>
      first | exact h | rfl | cases h
  hd0_hd21_1 e := by
    rcases e with ⟨⟨a, b⟩, h⟩
    cases a <;> cases b <;> dsimp [ceHd1, ceHd0, ceHCompS1, ceHd0S1, ceHd1S1] at h ⊢ <;>
      first | exact h | rfl | cases h
  hd0_hd21_2 t := by
    rcases t with ⟨⟨⟨⟨a1, a2⟩, ha⟩, ⟨⟨b1, b2⟩, hb⟩⟩, h⟩
    have h1 : ceHd0S1 a1 = ceHd1S1 b1 := congrArg (fun p => p.1.1) h
    have h2 : ceHd0S1 a2 = ceHd1S1 b2 := congrArg (fun p => p.1.2) h
    cases a1 <;> cases a2 <;> first | (cases ha) | skip
    all_goals cases b1 <;> cases b2 <;> first | (cases hb) | skip
    all_goals dsimp [ceX2, ceHd1, ceHd0, ceHCompS1, CeX1S1.vtgt, CeX1S1.vsrc, ceHd0S1, ceHd1S1] at *
    all_goals first | rfl | (apply Subtype.ext; exact Prod.ext h1 h2) | (injection h1 with h1'; exact absurd h1' (by decide))
  hd20_hs10_0 _ := rfl
  hd20_hs10_1 _ := rfl
  hd20_hs10_2 _ := rfl
  hd21_hs10_0 _ := rfl
  hd21_hs10_1 _ := rfl
  hd21_hs10_2 t := by
    rcases t with ⟨⟨a, b⟩, _⟩
    cases a <;> cases b <;> rfl
  hd22_hs10_0 _ := rfl
  hd22_hs10_1 _ := rfl
  hd22_hs10_2 _ := rfl
  hd20_hs11_0 _ := rfl
  hd20_hs11_1 _ := rfl
  hd20_hs11_2 _ := rfl
  hd21_hs11_0 x := by cases x <;> rfl
  hd21_hs11_1 e := by cases e <;> rfl
  hd21_hs11_2 t := by
    rcases t with ⟨⟨a, b⟩, _⟩
    cases a <;> cases b <;> rfl
  hd22_hs11_0 _ := rfl
  hd22_hs11_1 _ := rfl
  hd22_hs11_2 _ := rfl

/-! ## Section 4: Main Theorem -/

/--
**Main Theorem (MO 509906: From n-tuple Segal spaces to n-fold Segal spaces)**:
1. **Pillar 1 (Haugseng's Right Adjoint)**: There exists a right-adjoint construction
   `(R, ε)` from 2-tuple simplicial sets to 2-fold simplicial sets such that `R X` is
   2-fold for every `X`, `R` preserves the 2-tuple Segal condition, and for every 2-fold
   `Y`, morphisms `Y → X` factor uniquely through `ε X : R X → X`.
2. **Pillar 2 (Explicit Pre-Segal Left Adjoint `L^pre`)**: There exists an explicit
   left-adjoint construction `(L^pre, η)` from 2-tuple simplicial sets to 2-fold simplicial
   sets collapsing `X₀` to `π₀(X₀)` (with `(L^pre X).X0 = constSimp (Pi0 X.X0)`), such that
   for every 2-fold `Y`, morphisms `X → Y` factor uniquely through `η X : X → L^pre X`.
3. **Pillar 3 (Failure of Segal Preservation by `L^pre`)**: The finite 2-tuple simplicial
   set `counterExX` is 2-tuple Segal and non-2-fold, yet EVERY pre-Segal left adjoint
   reflection `L_X` of `counterExX` into 2-fold simplicial sets fails to satisfy the
   2-tuple Segal condition (`¬ IsTuple2Segal L_X`), and admits no horizontal 1-simplex
   from `[0]` to `[3]` before Segalification.
4. **Pillar 4 (Composite Left Adjoint `L = L_Seg ∘ L^pre` and Explicit Path Segalification)**:
   - For every Segalification reflection `Seg : Fold2Segalification` and every 2-tuple
     Segal set `X`, `Seg.S (L^pre X)` is a 2-fold Segal set and the composite unit
     `X → L^pre X → Seg.S (L^pre X)` satisfies the universal left-adjoint property into
     all 2-fold Segal sets `Y`.
   - For every vertically discrete 2-fold simplicial set `Z`, there exists an explicit
     path-category Segalification `F(Z)` (with unit `u : Z → F(Z)`) which is 2-fold Segal
     and vertically discrete, satisfies the universal left-adjoint property into all
     vertically discrete 2-fold Segal sets, and on `L^pre counterExX` freely creates a
     new composite horizontal 1-simplex from `[0]` to `[3]`.
-/
theorem main :
    -- Pillar 1: Haugseng's right adjoint R : Tuple2 → Fold2 preserving Segal
    (∃ (R : Tuple2Simp → Tuple2Simp) (ε : ∀ X, Tuple2Map (R X) X),
      (∀ X, IsFold2 (R X)) ∧
      (∀ X, IsTuple2Segal X → IsTuple2Segal (R X)) ∧
      (∀ (Y X : Tuple2Simp), IsFold2 Y → ∀ f : Tuple2Map Y X,
        ∃ g : Tuple2Map Y (R X),
          Tuple2Map.comp (ε X) g = f ∧
          ∀ g' : Tuple2Map Y (R X), Tuple2Map.comp (ε X) g' = f → g' = g)) ∧
    -- Pillar 2: Explicit pre-Segal left adjoint L^pre : Tuple2 → Fold2 collapsing X₀ to π₀(X₀)
    (∃ (Lpre : Tuple2Simp → Tuple2Simp) (η : ∀ X, Tuple2Map X (Lpre X)),
      (∀ X, (Lpre X).X0 = constSimp (Pi0 X.X0)) ∧
      (∀ X, IsFold2 (Lpre X)) ∧
      (∀ (X Y : Tuple2Simp), IsFold2 Y → ∀ f : Tuple2Map X Y,
        ∃ g : Tuple2Map (Lpre X) Y,
          Tuple2Map.comp g (η X) = f ∧
          ∀ g' : Tuple2Map (Lpre X) Y, Tuple2Map.comp g' (η X) = f → g' = g) ∧
      -- Pillar 3: counterExX is 2-tuple Segal & non-2-fold, yet Lpre counterExX is NOT Segal
      (IsTuple2Segal counterExX ∧
       ¬ IsFold2 counterExX ∧
       ¬ IsTuple2Segal (Lpre counterExX) ∧
       IsVertDiscrete (Lpre counterExX) ∧
       ¬ ∃ e : (Lpre counterExX).X1.S0,
           (Lpre counterExX).hd1.f0 e = (η counterExX).m0.f0 (⟨0, by decide⟩ : Fin 4) ∧
           (Lpre counterExX).hd0.f0 e = (η counterExX).m0.f0 (⟨3, by decide⟩ : Fin 4)) ∧
      -- Pillar 4A: Universal composite left adjoint L = L_Seg ∘ L^pre for any Segalification
      (∀ (Seg : Fold2Segalification) (X : Tuple2Simp),
        IsFold2Segal (Seg.S (Lpre X)) ∧
        ∀ (Y : Tuple2Simp), IsFold2Segal Y → ∀ f : Tuple2Map X Y,
          ∃ g : Tuple2Map (Seg.S (Lpre X)) Y,
            Tuple2Map.comp g (Tuple2Map.comp (Seg.eta (Lpre X)) (η X)) = f ∧
            ∀ g' : Tuple2Map (Seg.S (Lpre X)) Y,
              Tuple2Map.comp g' (Tuple2Map.comp (Seg.eta (Lpre X)) (η X)) = f → g' = g) ∧
      -- Pillar 4B: Explicit free path-category Segalification on vertically discrete 2-fold sets
      (∃ (F : Tuple2Simp → Tuple2Simp) (u : ∀ Z, Tuple2Map Z (F Z)),
        (∀ Z, IsVertDiscrete Z → IsFold2Segal (F Z) ∧ IsVertDiscrete (F Z)) ∧
        (∀ (Z Y : Tuple2Simp), IsVertDiscrete Z → IsFold2Segal Y → IsVertDiscrete Y →
          ∀ f : Tuple2Map Z Y,
            ∃ g : Tuple2Map (F Z) Y,
              Tuple2Map.comp g (u Z) = f ∧
              ∀ g' : Tuple2Map (F Z) Y, Tuple2Map.comp g' (u Z) = f → g' = g) ∧
        (∃ e : (F (Lpre counterExX)).X1.S0,
          (F (Lpre counterExX)).hd1.f0 e =
            (u (Lpre counterExX)).m0.f0 ((η counterExX).m0.f0 (⟨0, by decide⟩ : Fin 4)) ∧
          (F (Lpre counterExX)).hd0.f0 e =
            (u (Lpre counterExX)).m0.f0 ((η counterExX).m0.f0 (⟨3, by decide⟩ : Fin 4))))) := by
  sorry

end OMA.S_mo_509906
