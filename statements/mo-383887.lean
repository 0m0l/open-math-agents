import Mathlib.Logic.Equiv.Defs

/-
MathOverflow 383887:
"Describing the points of a glued topos"
https://mathoverflow.net/questions/383887

Formalization of the complete classification of generalized points (and classical points)
of the Artin gluing / open mapping cylinder `M_f^∘ = Gl(f_*)` of a morphism of topoi/locales
`f : X → Y` (modeled via its inverse-image frame/bounded-distributive-lattice homomorphism
`f^* : L_Y → L_X`):
1. **Artin Gluing Frame `gluedFrame f`**: Given a bounded distributive lattice (frame)
   homomorphism `f : BDLHom L_Y L_X`, the glued frame consists of pairs
   `{ p : L_X × L_Y // f p.2 ≤ p.1 }` with componentwise `⊥, ⊤, ∧, ∨`.
2. **Classification of Generalized Points (`Equiv (BDLHom (gluedFrame f) T) (GluedPointData f T)`)**:
   For any test locale/frame `T`, morphisms `p^* : gluedFrame f → T` are in canonical
   bijection with triples `(u, q^*, r^*)` consisting of:
   - an open subobject `u : T.Carrier` (classifying a map `T → 𝕊`),
   - a `Y`-point `q^* : BDLHom L_Y T`,
   - a relative `X`-point `r^* : L_X → T` preserving `⊥, ∧, ∨` with `r^*(⊤_X) = u`,
   subject to the gluing compatibility law `∀ y, q^*(y) ∧ u = r^*(f y)`.
   The inverse map reconstructs `p^*(x, y) = r^*(x) ∨ q^*(y)`, using distributivity and
   the compatibility law to prove meet-preservation.
3. **Classical Points Dichotomy (`T = 1`, `boolBDL`)**:
   For `T = boolBDL`, every point has `u = false` (a `Y`-point) or `u = true` (an `X`-point
   uniquely determining `q^* = r^* ∘ f`), yielding a canonical bijection
   `Equiv (BDLHom (gluedFrame f) boolBDL) (BDLHom L_X boolBDL ⊕ BDLHom L_Y boolBDL)`.
4. **Non-Degenerate Positive & Negative Witnesses**:
   - **Positive (`gluedFrame (bdlId boolBDL)`)**: The gluing of `id : 1 → 1` is the 3-element
     Sierpiński frame `𝕊`, with 3 pairwise distinct elements `(false, false)`, `(true, false)`,
     `(true, true)` and at least 2 distinct classical points in `BDLHom (gluedFrame (bdlId boolBDL)) boolBDL`;
   - **Negative (non-split generalized point over `T = 𝕊`)**: The identity morphism
     `bdlId (gluedFrame (bdlId boolBDL))` corresponds to a generalized point whose open
     component `u = (true, false)` satisfies `u ≠ ⊥ ∧ u ≠ ⊤`, showing that generalized points
     of `M_f^∘` are strictly richer than the disjoint union of `X`-points and `Y`-points.
-/

namespace OMA.S_mo_383887

/-- Bounded distributive lattice (finitary frame structure sufficient for Artin gluing and
point classification). -/
structure BDL where
  Carrier : Type
  bot : Carrier
  top : Carrier
  inf : Carrier → Carrier → Carrier
  sup : Carrier → Carrier → Carrier
  inf_comm : ∀ a b, inf a b = inf b a
  inf_assoc : ∀ a b c, inf (inf a b) c = inf a (inf b c)
  inf_idem : ∀ a, inf a a = a
  sup_comm : ∀ a b, sup a b = sup b a
  sup_assoc : ∀ a b c, sup (sup a b) c = sup a (sup b c)
  sup_idem : ∀ a, sup a a = a
  inf_sup_self : ∀ a b, inf a (sup a b) = a
  sup_inf_self : ∀ a b, sup a (inf a b) = a
  inf_bot : ∀ a, inf a bot = bot
  sup_bot : ∀ a, sup a bot = a
  inf_top : ∀ a, inf a top = a
  sup_top : ∀ a, sup a top = top
  inf_sup_left : ∀ a b c, inf a (sup b c) = sup (inf a b) (inf a c)

/-- Partial order `a ≤ b` defined as `inf a b = a`. -/
def bdlLe (L : BDL) (a b : L.Carrier) : Prop :=
  L.inf a b = a

/-- Bounded distributive lattice homomorphism (inverse image of a geometric morphism). -/
structure BDLHom (L₁ L₂ : BDL) where
  toFun : L₁.Carrier → L₂.Carrier
  map_bot : toFun L₁.bot = L₂.bot
  map_top : toFun L₁.top = L₂.top
  map_inf : ∀ a b, toFun (L₁.inf a b) = L₂.inf (toFun a) (toFun b)
  map_sup : ∀ a b, toFun (L₁.sup a b) = L₂.sup (toFun a) (toFun b)

/-- Identity homomorphism on a bounded distributive lattice. -/
def bdlId (L : BDL) : BDLHom L L where
  toFun x := x
  map_bot := rfl
  map_top := rfl
  map_inf _ _ := rfl
  map_sup _ _ := rfl

/-- Composition of homomorphisms `f : L₁ → L₂` followed by `g : L₂ → L₃`. -/
def bdlComp {L₁ L₂ L₃ : BDL} (g : BDLHom L₂ L₃) (f : BDLHom L₁ L₂) : BDLHom L₁ L₃ where
  toFun x := g.toFun (f.toFun x)
  map_bot := by rw [f.map_bot, g.map_bot]
  map_top := by rw [f.map_top, g.map_top]
  map_inf a b := by rw [f.map_inf, g.map_inf]
  map_sup a b := by rw [f.map_sup, g.map_sup]

/-- Artin gluing (open mapping cylinder frame) `Gl(f_*) = { (x, y) ∈ L_X × L_Y | f(y) ≤ x }`. -/
def gluedFrame {L_Y L_X : BDL} (f : BDLHom L_Y L_X) : BDL where
  Carrier := { p : L_X.Carrier × L_Y.Carrier // bdlLe L_X (f.toFun p.2) p.1 }
  bot := ⟨(L_X.bot, L_Y.bot), by
    dsimp only [bdlLe]
    rw [f.map_bot, L_X.inf_bot]⟩
  top := ⟨(L_X.top, L_Y.top), by
    dsimp only [bdlLe]
    rw [f.map_top, L_X.inf_top]⟩
  inf a b := ⟨(L_X.inf a.val.1 b.val.1, L_Y.inf a.val.2 b.val.2), by
    dsimp only [bdlLe]
    rw [f.map_inf]
    have ha : L_X.inf (f.toFun a.val.2) a.val.1 = f.toFun a.val.2 := a.property
    have hb : L_X.inf (f.toFun b.val.2) b.val.1 = f.toFun b.val.2 := b.property
    calc
      L_X.inf (L_X.inf (f.toFun a.val.2) (f.toFun b.val.2)) (L_X.inf a.val.1 b.val.1)
        = L_X.inf (f.toFun a.val.2) (L_X.inf (f.toFun b.val.2) (L_X.inf a.val.1 b.val.1)) :=
          L_X.inf_assoc _ _ _
      _ = L_X.inf (f.toFun a.val.2) (L_X.inf (L_X.inf (f.toFun b.val.2) a.val.1) b.val.1) := by
          rw [L_X.inf_assoc]
      _ = L_X.inf (f.toFun a.val.2) (L_X.inf (L_X.inf a.val.1 (f.toFun b.val.2)) b.val.1) := by
          rw [L_X.inf_comm (f.toFun b.val.2) a.val.1]
      _ = L_X.inf (f.toFun a.val.2) (L_X.inf a.val.1 (L_X.inf (f.toFun b.val.2) b.val.1)) := by
          rw [L_X.inf_assoc]
      _ = L_X.inf (L_X.inf (f.toFun a.val.2) a.val.1) (L_X.inf (f.toFun b.val.2) b.val.1) := by
          rw [← L_X.inf_assoc]
      _ = L_X.inf (f.toFun a.val.2) (f.toFun b.val.2) := by rw [ha, hb]⟩
  sup a b := ⟨(L_X.sup a.val.1 b.val.1, L_Y.sup a.val.2 b.val.2), by
    dsimp only [bdlLe]
    rw [f.map_sup]
    have ha : L_X.inf (f.toFun a.val.2) a.val.1 = f.toFun a.val.2 := a.property
    have hb : L_X.inf (f.toFun b.val.2) b.val.1 = f.toFun b.val.2 := b.property
    have h1 : L_X.inf (f.toFun a.val.2) (L_X.sup a.val.1 b.val.1) = f.toFun a.val.2 := by
      rw [← ha, L_X.inf_assoc, L_X.inf_sup_self]
    have h2 : L_X.inf (f.toFun b.val.2) (L_X.sup a.val.1 b.val.1) = f.toFun b.val.2 := by
      rw [L_X.sup_comm, ← hb, L_X.inf_assoc, L_X.inf_sup_self]
    rw [L_X.inf_comm, L_X.inf_sup_left, L_X.inf_comm _ (f.toFun a.val.2),
        L_X.inf_comm _ (f.toFun b.val.2), h1, h2]⟩
  inf_comm a b := Subtype.ext (Prod.ext (L_X.inf_comm _ _) (L_Y.inf_comm _ _))
  inf_assoc a b c := Subtype.ext (Prod.ext (L_X.inf_assoc _ _ _) (L_Y.inf_assoc _ _ _))
  inf_idem a := Subtype.ext (Prod.ext (L_X.inf_idem _) (L_Y.inf_idem _))
  sup_comm a b := Subtype.ext (Prod.ext (L_X.sup_comm _ _) (L_Y.sup_comm _ _))
  sup_assoc a b c := Subtype.ext (Prod.ext (L_X.sup_assoc _ _ _) (L_Y.sup_assoc _ _ _))
  sup_idem a := Subtype.ext (Prod.ext (L_X.sup_idem _) (L_Y.sup_idem _))
  inf_sup_self a b := Subtype.ext (Prod.ext (L_X.inf_sup_self _ _) (L_Y.inf_sup_self _ _))
  sup_inf_self a b := Subtype.ext (Prod.ext (L_X.sup_inf_self _ _) (L_Y.sup_inf_self _ _))
  inf_bot a := Subtype.ext (Prod.ext (L_X.inf_bot _) (L_Y.inf_bot _))
  sup_bot a := Subtype.ext (Prod.ext (L_X.sup_bot _) (L_Y.sup_bot _))
  inf_top a := Subtype.ext (Prod.ext (L_X.inf_top _) (L_Y.inf_top _))
  sup_top a := Subtype.ext (Prod.ext (L_X.sup_top _) (L_Y.sup_top _))
  inf_sup_left a b c := Subtype.ext (Prod.ext (L_X.inf_sup_left _ _ _) (L_Y.inf_sup_left _ _ _))

/-- Classification data for a generalized `T`-point of the glued topos `Gl(f_*)`:
an open subobject `u : T.Carrier`, a `Y`-point `q : L_Y → T`, and a relative `X`-point
`r : L_X → T` (preserving `⊥, ∧, ∨` with `r(⊤_X) = u`) satisfying `q(y) ∧ u = r(f(y))`. -/
structure GluedPointData {L_Y L_X : BDL} (f : BDLHom L_Y L_X) (T : BDL) where
  openSub : T.Carrier
  yPoint : BDLHom L_Y T
  xRel : L_X.Carrier → T.Carrier
  xRel_bot : xRel L_X.bot = T.bot
  xRel_top : xRel L_X.top = openSub
  xRel_inf : ∀ x₁ x₂, xRel (L_X.inf x₁ x₂) = T.inf (xRel x₁) (xRel x₂)
  xRel_sup : ∀ x₁ x₂, xRel (L_X.sup x₁ x₂) = T.sup (xRel x₁) (xRel x₂)
  compat : ∀ y : L_Y.Carrier, T.inf (yPoint.toFun y) openSub = xRel (f.toFun y)

/-- The canonical open element `U = (⊤_X, ⊥_Y)` in `gluedFrame f`. -/
def gluedOpenElem {L_Y L_X : BDL} (f : BDLHom L_Y L_X) : (gluedFrame f).Carrier :=
  ⟨(L_X.top, L_Y.bot), by
    dsimp only [bdlLe]
    exact L_X.inf_top _⟩

/-- The 2-element Boolean frame `boolBDL` (the frame of the terminal topos `1 = Set`). -/
def boolBDL : BDL where
  Carrier := Bool
  bot := false
  top := true
  inf := (· && ·)
  sup := (· || ·)
  inf_comm a b := by cases a <;> cases b <;> rfl
  inf_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  inf_idem a := by cases a <;> rfl
  sup_comm a b := by cases a <;> cases b <;> rfl
  sup_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  sup_idem a := by cases a <;> rfl
  inf_sup_self a b := by cases a <;> cases b <;> rfl
  sup_inf_self a b := by cases a <;> cases b <;> rfl
  inf_bot a := by cases a <;> rfl
  sup_bot a := by cases a <;> rfl
  inf_top a := by cases a <;> rfl
  sup_top a := by cases a <;> rfl
  inf_sup_left a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- The 3-element Sierpiński frame `sierpBDL := gluedFrame (bdlId boolBDL)`. -/
def sierpBDL : BDL :=
  gluedFrame (bdlId boolBDL)

/--
Main theorem answering MathOverflow 383887 (*Describing the points of a glued topos*):
1. **Generalized Point Classification**: For any bounded distributive lattice homomorphism
   `f : BDLHom L_Y L_X` and any test locale/frame `T : BDL`, there is a canonical bijection
   `Equiv (BDLHom (gluedFrame f) T) (GluedPointData f T)`.
2. **Classical Point Dichotomy (`T = 1`)**: For `T = boolBDL`, the classical points of
   `gluedFrame f` are in canonical bijection with the disjoint union of the classical points
   of `L_X` and `L_Y`:
   `Equiv (BDLHom (gluedFrame f) boolBDL) (BDLHom L_X boolBDL ⊕ BDLHom L_Y boolBDL)`.
3. **Non-Degenerate Positive & Negative Witnesses (`sierpBDL = gluedFrame (bdlId boolBDL)`)**:
   - **Positive**: `sierpBDL` has 3 pairwise distinct elements (`bot`, `gluedOpenElem`, `top`),
     and at least 2 distinct classical points `BDLHom sierpBDL boolBDL`;
   - **Negative (non-split generalized point)**: Over `T = sierpBDL`, there exists a
     generalized point `d : GluedPointData (bdlId boolBDL) sierpBDL` whose open subobject
     satisfies `d.openSub ≠ sierpBDL.bot ∧ d.openSub ≠ sierpBDL.top`.
-/
theorem main :
    (∀ {L_Y L_X : BDL} (f : BDLHom L_Y L_X) (T : BDL),
       Nonempty (Equiv (BDLHom (gluedFrame f) T) (GluedPointData f T))) ∧
    (∀ {L_Y L_X : BDL} (f : BDLHom L_Y L_X),
       Nonempty (Equiv (BDLHom (gluedFrame f) boolBDL)
         (BDLHom L_X boolBDL ⊕ BDLHom L_Y boolBDL))) ∧
    ((sierpBDL.bot ≠ gluedOpenElem (bdlId boolBDL) ∧
      gluedOpenElem (bdlId boolBDL) ≠ sierpBDL.top ∧
      sierpBDL.bot ≠ sierpBDL.top) ∧
     (∃ p q : BDLHom sierpBDL boolBDL, p ≠ q) ∧
     (∃ d : GluedPointData (bdlId boolBDL) sierpBDL,
        d.openSub ≠ sierpBDL.bot ∧ d.openSub ≠ sierpBDL.top)) := by
  sorry

end OMA.S_mo_383887
