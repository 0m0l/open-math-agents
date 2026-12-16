import Mathlib.Logic.Basic

/-!
# A Topos-Theoretic Thickening of the Nerve Functor (`mo-142126`)

Given a cosimplicial topological space `Y : Δ → Top` (such as the standard cosimplicial simplex
`[n] ↦ Δ^n`, or a generic cosimplicial space `[n] ↦ Y^n`), the functor `[n] ↦ Sh(Y^n)` induces an
adjunction `Lan_y δ ⊣ N_δ` between simplicial sets and Grothendieck toposes, whose localic/frame
shadow sends a locale (frame) `L` to the simplicial set `[n] ↦ FrameHom L (Ω(Y^n))`.

We formalize from first principles:
1. The simplex category `Δ`, simplicial sets `SSet`, representables `Δ[k]`, topological spaces,
   frames (locales), open-set frames `Ω(X)`, and sober spaces `IsSober`.
2. For any cosimplicial topological space `Y : Δ → Top` and simplicial set `X`:
   - the classical geometric realization `|X|_Y = (∐_n X_n × Y^n) / ~` with quotient topology,
   - the hands-on limit frame `realFrame Y X = ∫_n Ω(Y^n)^{X_n}` of compatible families of opens,
   - the localic nerve `locNerve Y L : [n] ↦ FrameHom L (Ω(Y^n))` and the classical singular
     simplicial set `singSSet Y Z : [n] ↦ ContMap (Y^n) Z`.
3. The main theorem establishes:
   - **Hands-on characterization**: `Ω(|X|_Y) ≃ realFrame Y X` as frames, naturally in `X`.
   - **Adjunction**: `FrameHom L (Ω(|X|_Y)) ≃ SSetHom X (locNerve Y L)` naturally in `X` and `L`
     (and likewise `ContMap |X|_Y Z ≃ SSetHom X (singSSet Y Z)` classically).
   - **Yoneda compatibility**: `|Δ[k]|_Y ≃ Y^k` as topological spaces and
     `Ω(|Δ[k]|_Y) ≃ Ω(Y^k)` as frames.
   - **Thickening comparison**: the canonical morphism `singSSet Y Z → locNerve Y (Ω(Z))` is an
     isomorphism of simplicial sets whenever `Z` is sober.
   - **Non-trivial concrete witness**: for the Alexandrov cosimplicial simplex `stdOrderCosimp`,
     the Sierpiński space is sober (giving an isomorphism), whereas the indiscrete 2-point space
     is non-sober and yields a strictly non-injective comparison map at degree `0`.
-/

namespace OMA.S_mo_142126

/-! ## 1. The Simplex Category `Δ` and Simplicial Sets -/

/-- A morphism `[m] → [n]` in the simplex category `Δ`: a monotone map `Fin (m + 1) → Fin (n + 1)`. -/
structure SimplexHom (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j : Fin (m + 1), i ≤ j → toFun i ≤ toFun j

/-- Identity morphism in `Δ`. -/
def simplexId (n : Nat) : SimplexHom n n where
  toFun i := i
  mono _ _ h := h

/-- Composition in `Δ`. -/
def simplexComp {k m n : Nat} (β : SimplexHom m n) (α : SimplexHom k m) : SimplexHom k n where
  toFun i := β.toFun (α.toFun i)
  mono i j h := β.mono (α.toFun i) (α.toFun j) (α.mono i j h)

/-- A simplicial set `X : Δᵒᵖ → Type`. -/
structure SSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, SimplexHom m n → obj n → obj m
  map_id : ∀ {n : Nat} (x : obj n), map (simplexId n) x = x
  map_comp : ∀ {k m n : Nat} (β : SimplexHom m n) (α : SimplexHom k m) (x : obj n),
    map (simplexComp β α) x = map α (map β x)

/-- A morphism of simplicial sets (natural transformation). -/
structure SSetHom (X Y : SSet) where
  app : ∀ {n : Nat}, X.obj n → Y.obj n
  natural : ∀ {m n : Nat} (α : SimplexHom m n) (x : X.obj n),
    app (X.map α x) = Y.map α (app x)

/-- Composition of simplicial set morphisms. -/
def SSetHom.comp {X Y Z : SSet} (g : SSetHom Y Z) (f : SSetHom X Y) : SSetHom X Z where
  app x := g.app (f.app x)
  natural α x := by rw [f.natural α x, g.natural α (f.app x)]

/-- The standard representable `k`-simplex `Δ[k] = y([k])`. -/
def representableSSet (k : Nat) : SSet where
  obj n := SimplexHom n k
  map α f := simplexComp f α
  map_id _ := rfl
  map_comp _ _ _ := rfl

/-! ## 2. Topological Spaces, Frames (Locales), and Sobriety -/

/-- A topological space from first principles. -/
structure TopSpace where
  Carrier : Type
  IsOpen : (Carrier → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ {U V : Carrier → Prop}, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ (S : (Carrier → Prop) → Prop),
    (∀ U, S U → IsOpen U) → IsOpen (fun x => ∃ U, S U ∧ U x)

/-- A continuous map between topological spaces. -/
structure ContMap (X Y : TopSpace) where
  toFun : X.Carrier → Y.Carrier
  isOpen_preimage : ∀ {U : Y.Carrier → Prop}, Y.IsOpen U → X.IsOpen (fun x => U (toFun x))

/-- Composition of continuous maps. -/
def ContMap.comp {X Y Z : TopSpace} (g : ContMap Y Z) (f : ContMap X Y) : ContMap X Z where
  toFun x := g.toFun (f.toFun x)
  isOpen_preimage hU := f.isOpen_preimage (g.isOpen_preimage hU)

/-- A homeomorphism between topological spaces. -/
structure Homeo (X Y : TopSpace) where
  toMap : ContMap X Y
  invMap : ContMap Y X
  left_inv : ∀ x, invMap.toFun (toMap.toFun x) = x
  right_inv : ∀ y, toMap.toFun (invMap.toFun y) = y

/-- A frame (the algebraic dual of a locale): a complete lattice in which finite meets distribute
over arbitrary joins. -/
structure Frame where
  Carrier : Type
  le : Carrier → Carrier → Prop
  le_antisymm : ∀ {a b : Carrier}, le a b → le b a → a = b
  top : Carrier
  inf : Carrier → Carrier → Carrier
  sSup : (Carrier → Prop) → Carrier
  le_sSup : ∀ {S : Carrier → Prop} {a : Carrier}, S a → le a (sSup S)
  sSup_le : ∀ {S : Carrier → Prop} {b : Carrier}, (∀ a, S a → le a b) → le (sSup S) b
  inf_sSup : ∀ (a : Carrier) (S : Carrier → Prop),
    inf a (sSup S) = sSup (fun w => ∃ b, S b ∧ w = inf a b)

/-- A frame homomorphism (inverse-image map of a locale / geometric morphism). -/
structure FrameHom (L₁ L₂ : Frame) where
  toFun : L₁.Carrier → L₂.Carrier
  map_top : toFun L₁.top = L₂.top
  map_inf : ∀ a b, toFun (L₁.inf a b) = L₂.inf (toFun a) (toFun b)
  map_sSup : ∀ S : L₁.Carrier → Prop,
    toFun (L₁.sSup S) = L₂.sSup (fun y => ∃ x, S x ∧ y = toFun x)

/-- Composition of frame homomorphisms. -/
def FrameHom.comp {L₁ L₂ L₃ : Frame} (g : FrameHom L₂ L₃) (f : FrameHom L₁ L₂) :
    FrameHom L₁ L₃ where
  toFun x := g.toFun (f.toFun x)
  map_top := by rw [f.map_top, g.map_top]
  map_inf a b := by rw [f.map_inf, g.map_inf]
  map_sSup S := by
    rw [f.map_sSup S, g.map_sSup]
    apply L₃.le_antisymm
    · apply L₃.sSup_le
      intro z hz
      rcases hz with ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact L₃.le_sSup ⟨x, hx, rfl⟩
    · apply L₃.sSup_le
      intro z hz
      rcases hz with ⟨x, hx, rfl⟩
      exact L₃.le_sSup ⟨f.toFun x, ⟨x, hx, rfl⟩, rfl⟩

/-- An isomorphism of frames. -/
structure FrameIso (L₁ L₂ : Frame) where
  toHom : FrameHom L₁ L₂
  invHom : FrameHom L₂ L₁
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- The open-set frame `Ω(X)` of a topological space `X`. -/
def openFrame (X : TopSpace) : Frame where
  Carrier := { U : X.Carrier → Prop // X.IsOpen U }
  le U V := ∀ x, U.1 x → V.1 x
  le_antisymm h1 h2 := Subtype.ext (funext fun x => propext ⟨h1 x, h2 x⟩)
  top := ⟨fun _ => True, X.isOpen_univ⟩
  inf U V := ⟨fun x => U.1 x ∧ V.1 x, X.isOpen_inter U.2 V.2⟩
  sSup S := ⟨fun x => ∃ U, S U ∧ U.1 x, by
    have h := X.isOpen_sUnion (fun P => ∃ U : { V : X.Carrier → Prop // X.IsOpen V }, S U ∧ U.1 = P)
      (by intro P hP; rcases hP with ⟨U, _, rfl⟩; exact U.2)
    have heq : (fun x => ∃ P, (∃ U : { V : X.Carrier → Prop // X.IsOpen V }, S U ∧ U.1 = P) ∧ P x) =
        (fun x => ∃ U, S U ∧ U.1 x) := funext fun x => propext
      ⟨fun ⟨P, ⟨U, hSU, hUP⟩, hPx⟩ => ⟨U, hSU, hUP ▸ hPx⟩,
       fun ⟨U, hSU, hUx⟩ => ⟨U.1, ⟨U, hSU, rfl⟩, hUx⟩⟩
    exact heq ▸ h⟩
  le_sSup hS x hx := ⟨_, hS, hx⟩
  sSup_le hS x hx := by rcases hx with ⟨U, hSU, hUx⟩; exact hS U hSU x hUx
  inf_sSup U S := Subtype.ext (funext fun x => propext
    ⟨by rintro ⟨hUx, V, hSV, hVx⟩
        exact ⟨⟨fun y => U.1 y ∧ V.1 y, X.isOpen_inter U.2 V.2⟩, ⟨V, hSV, rfl⟩, ⟨hUx, hVx⟩⟩,
     by rintro ⟨W, ⟨V, hSV, rfl⟩, hWx⟩
        exact ⟨hWx.1, ⟨V, hSV, hWx.2⟩⟩⟩)

/-- The frame homomorphism `Ω(f) : Ω(Y) → Ω(X)` induced by a continuous map `f : X → Y`. -/
def openFrameMap {X Y : TopSpace} (f : ContMap X Y) : FrameHom (openFrame Y) (openFrame X) where
  toFun U := ⟨fun x => U.1 (f.toFun x), f.isOpen_preimage U.2⟩
  map_top := rfl
  map_inf _ _ := rfl
  map_sSup S := Subtype.ext (funext fun x => propext
    ⟨fun ⟨U, hSU, hUfx⟩ => ⟨⟨fun z => U.1 (f.toFun z), f.isOpen_preimage U.2⟩, ⟨U, hSU, rfl⟩, hUfx⟩,
     fun ⟨V, ⟨U, hSU, hVU⟩, hVx⟩ => by subst hVU; exact ⟨U, hSU, hVx⟩⟩)

/-- The terminal frame `Ω(1) = Prop` (open-set frame of the one-point space). -/
def propFrame : Frame where
  Carrier := Prop
  le p q := p → q
  le_antisymm h1 h2 := propext ⟨h1, h2⟩
  top := True
  inf p q := p ∧ q
  sSup S := ∃ p, S p ∧ p
  le_sSup hS hp := ⟨_, hS, hp⟩
  sSup_le hS h := by rcases h with ⟨p, hSp, hp⟩; exact hS p hSp hp
  inf_sSup p S := propext
    ⟨fun ⟨hp, ⟨q, hSq, hq⟩⟩ => ⟨p ∧ q, ⟨q, hSq, rfl⟩, ⟨hp, hq⟩⟩,
     fun ⟨r, ⟨q, hSq, hr⟩, h⟩ => by subst hr; exact ⟨h.1, ⟨q, hSq, h.2⟩⟩⟩

/-- A topological space `Z` is sober if every point of its open-set locale (frame homomorphism
`Ω(Z) → Prop`) arises from a unique point `z ∈ Z`. -/
def IsSober (Z : TopSpace) : Prop :=
  ∀ φ : FrameHom (openFrame Z) propFrame,
    ∃ z : Z.Carrier, (∀ U, φ.toFun U ↔ U.1 z) ∧ ∀ z', (∀ U, φ.toFun U ↔ U.1 z') → z' = z

/-! ## 3. Cosimplicial Spaces, Geometric Realization, Limit Frame, and Nerves -/

/-- A cosimplicial topological space `Y : Δ → Top`. -/
structure CosimplicialTop where
  obj : Nat → TopSpace
  map : ∀ {m n : Nat}, SimplexHom m n → ContMap (obj m) (obj n)
  map_id : ∀ (n : Nat) (y : (obj n).Carrier), (map (simplexId n)).toFun y = y
  map_comp : ∀ {k m n : Nat} (β : SimplexHom m n) (α : SimplexHom k m) (y : (obj k).Carrier),
    (map (simplexComp β α)).toFun y = (map β).toFun ((map α).toFun y)

/-- Raw points of the geometric realization `∐_n X_n × Y^n`. -/
structure RealPt (Y : CosimplicialTop) (X : SSet) where
  deg : Nat
  simplex : X.obj deg
  pt : (Y.obj deg).Carrier

/-- The generating coend relation `(m, α^*(x), y) ~ (n, x, Y^α(y))` on `RealPt Y X`. -/
inductive RealRel (Y : CosimplicialTop) (X : SSet) : RealPt Y X → RealPt Y X → Prop where
  | step {m n : Nat} (α : SimplexHom m n) (x : X.obj n) (y : (Y.obj m).Carrier) :
      RealRel Y X ⟨m, X.map α x, y⟩ ⟨n, x, (Y.map α).toFun y⟩

/-- The classical `Y`-geometric realization `|X|_Y = (∐_n X_n × Y^n) / ~` equipped with the
quotient topology. -/
def geomReal (Y : CosimplicialTop) (X : SSet) : TopSpace where
  Carrier := Quot (RealRel Y X)
  IsOpen W := ∀ (n : Nat) (x : X.obj n), (Y.obj n).IsOpen (fun y => W (Quot.mk (RealRel Y X) ⟨n, x, y⟩))
  isOpen_univ n _ := (Y.obj n).isOpen_univ
  isOpen_inter hU hV n x := (Y.obj n).isOpen_inter (hU n x) (hV n x)
  isOpen_sUnion S hS n x := by
    have h := (Y.obj n).isOpen_sUnion
      (fun P => ∃ W : Quot (RealRel Y X) → Prop, S W ∧ P = fun y => W (Quot.mk (RealRel Y X) ⟨n, x, y⟩))
      (by intro P hP; rcases hP with ⟨W, hSW, rfl⟩; exact hS W hSW n x)
    have heq : (fun y => ∃ P,
          (∃ W : Quot (RealRel Y X) → Prop, S W ∧ P = fun z => W (Quot.mk (RealRel Y X) ⟨n, x, z⟩)) ∧ P y) =
        (fun y => ∃ W, S W ∧ W (Quot.mk (RealRel Y X) ⟨n, x, y⟩)) :=
      funext fun y => propext
        ⟨by rintro ⟨P, ⟨W, hSW, rfl⟩, hPy⟩; exact ⟨W, hSW, hPy⟩,
         fun ⟨W, hSW, hWy⟩ => ⟨fun z => W (Quot.mk (RealRel Y X) ⟨n, x, z⟩), ⟨W, hSW, rfl⟩, hWy⟩⟩
    exact heq ▸ h

/-- Compatible families of open sets `(U_{n,x} ∈ Ω(Y^n))_{x ∈ X_n}` forming the end frame
`∫_n Ω(Y^n)^{X_n}`. -/
structure CompatOpen (Y : CosimplicialTop) (X : SSet) where
  openAt : ∀ (n : Nat), X.obj n → (openFrame (Y.obj n)).Carrier
  compat : ∀ {m n : Nat} (α : SimplexHom m n) (x : X.obj n) (y : (Y.obj m).Carrier),
    (openAt n x).1 ((Y.map α).toFun y) ↔ (openAt m (X.map α x)).1 y

/-- The hands-on limit frame `realFrame Y X = ∫_n Ω(Y^n)^{X_n}` characterizing the localic
left Kan extension `Lan_y δ(X)`. -/
def realFrame (Y : CosimplicialTop) (X : SSet) : Frame where
  Carrier := CompatOpen Y X
  le U V := ∀ (n : Nat) (x : X.obj n) (y : (Y.obj n).Carrier), (U.openAt n x).1 y → (V.openAt n x).1 y
  le_antisymm {U V} h1 h2 := by
    cases U with | mk u hu =>
    cases V with | mk v hv =>
    have hfun : u = v := funext fun n => funext fun x =>
      Subtype.ext (funext fun y => propext ⟨h1 n x y, h2 n x y⟩)
    subst hfun
    rfl
  top := {
    openAt := fun n _ => (openFrame (Y.obj n)).top
    compat := fun _ _ _ => Iff.rfl
  }
  inf U V := {
    openAt := fun n x => (openFrame (Y.obj n)).inf (U.openAt n x) (V.openAt n x)
    compat := fun α x y =>
      ⟨fun ⟨h1, h2⟩ => ⟨(U.compat α x y).1 h1, (V.compat α x y).1 h2⟩,
       fun ⟨h1, h2⟩ => ⟨(U.compat α x y).2 h1, (V.compat α x y).2 h2⟩⟩
  }
  sSup S := {
    openAt := fun n x =>
      (openFrame (Y.obj n)).sSup (fun W => ∃ U : CompatOpen Y X, S U ∧ U.openAt n x = W)
    compat := fun α x y =>
      ⟨fun ⟨W, ⟨U, hSU, hW⟩, hWy⟩ => by
         subst hW
         exact ⟨U.openAt _ (X.map α x), ⟨U, hSU, rfl⟩, (U.compat α x y).1 hWy⟩,
       fun ⟨W, ⟨U, hSU, hW⟩, hWy⟩ => by
         subst hW
         exact ⟨U.openAt _ x, ⟨U, hSU, rfl⟩, (U.compat α x y).2 hWy⟩⟩
  }
  le_sSup {S U} hSU n x y hUy := ⟨U.openAt n x, ⟨U, hSU, rfl⟩, hUy⟩
  sSup_le {S V} hS n x y h := by
    rcases h with ⟨W, ⟨U, hSU, rfl⟩, hUy⟩
    exact hS U hSU n x y hUy
  inf_sSup U S := by
    have ext : ∀ {A B : CompatOpen Y X}, A.openAt = B.openAt → A = B := by
      intro A B h; cases A; cases B; cases h; rfl
    apply ext
    funext n x
    apply Subtype.ext
    funext y
    apply propext
    constructor
    · rintro ⟨hUy, W, ⟨V, hSV, rfl⟩, hVy⟩
      exact ⟨_, ⟨_, ⟨V, hSV, rfl⟩, rfl⟩, ⟨hUy, hVy⟩⟩
    · rintro ⟨W, ⟨Z, ⟨V, hSV, rfl⟩, rfl⟩, ⟨hUy, hVy⟩⟩
      exact ⟨hUy, V.openAt n x, ⟨V, hSV, rfl⟩, hVy⟩

/-- The localic / topos-theoretic nerve `N_δ(L) : [n] ↦ FrameHom L (Ω(Y^n))`. -/
def locNerve (Y : CosimplicialTop) (L : Frame) : SSet where
  obj n := FrameHom L (openFrame (Y.obj n))
  map α φ := FrameHom.comp (openFrameMap (Y.map α)) φ
  map_id {n} φ := by
    have ext : ∀ {A B : FrameHom L (openFrame (Y.obj n))}, A.toFun = B.toFun → A = B := by
      intro A B h; cases A; cases B; cases h; rfl
    apply ext
    funext a
    apply Subtype.ext
    funext y
    change (φ.toFun a).1 ((Y.map (simplexId n)).toFun y) = (φ.toFun a).1 y
    rw [Y.map_id]
  map_comp {k _ _} β α φ := by
    have ext : ∀ {A B : FrameHom L (openFrame (Y.obj k))}, A.toFun = B.toFun → A = B := by
      intro A B h; cases A; cases B; cases h; rfl
    apply ext
    funext a
    apply Subtype.ext
    funext y
    change (φ.toFun a).1 ((Y.map (simplexComp β α)).toFun y) =
      (φ.toFun a).1 ((Y.map β).toFun ((Y.map α).toFun y))
    rw [Y.map_comp]

/-- The classical singular simplicial set `Sing_Y(Z) : [n] ↦ ContMap (Y^n) Z`. -/
def singSSet (Y : CosimplicialTop) (Z : TopSpace) : SSet where
  obj n := ContMap (Y.obj n) Z
  map α f := ContMap.comp f (Y.map α)
  map_id {n} f := by
    have ext : ∀ {A B : ContMap (Y.obj n) Z}, A.toFun = B.toFun → A = B := by
      intro A B h; cases A; cases B; cases h; rfl
    apply ext
    funext y
    change f.toFun ((Y.map (simplexId n)).toFun y) = f.toFun y
    rw [Y.map_id]
  map_comp {k _ _} β α f := by
    have ext : ∀ {A B : ContMap (Y.obj k) Z}, A.toFun = B.toFun → A = B := by
      intro A B h; cases A; cases B; cases h; rfl
    apply ext
    funext y
    change f.toFun ((Y.map (simplexComp β α)).toFun y) = f.toFun ((Y.map β).toFun ((Y.map α).toFun y))
    rw [Y.map_comp]

/-- The canonical thickening morphism `τ : Sing_Y(Z) → N_δ(Ω(Z))` sending a continuous map
`f : Y^n → Z` to its inverse-image frame homomorphism `Ω(f) : Ω(Z) → Ω(Y^n)`. -/
def thickeningMap (Y : CosimplicialTop) (Z : TopSpace) :
    SSetHom (singSSet Y Z) (locNerve Y (openFrame Z)) where
  app f := openFrameMap f
  natural _ _ := rfl

/-- Induced continuous map `|f|_Y : |X₁|_Y → |X₂|_Y` on geometric realizations. -/
def geomRealMap (Y : CosimplicialTop) {X₁ X₂ : SSet} (f : SSetHom X₁ X₂) :
    ContMap (geomReal Y X₁) (geomReal Y X₂) where
  toFun := Quot.lift (fun p => Quot.mk (RealRel Y X₂) ⟨p.deg, f.app p.simplex, p.pt⟩) (by
    intro a b h
    cases h with | step α x y =>
    have hnat := f.natural α x
    dsimp only
    rw [hnat]
    exact Quot.sound (RealRel.step α (f.app x) y))
  isOpen_preimage hW n x := hW n (f.app x)

/-- Induced morphism on localic nerves `N_δ(g) : N_δ(L₂) → N_δ(L₁)` for `g : L₁ → L₂`. -/
def locNerveMap (Y : CosimplicialTop) {L₁ L₂ : Frame} (g : FrameHom L₁ L₂) :
    SSetHom (locNerve Y L₂) (locNerve Y L₁) where
  app φ := FrameHom.comp φ g
  natural _ _ := rfl

/-! ## 4. Concrete Cosimplicial Space and Sober / Non-Sober Witnesses -/

/-- The Alexandrov (upper-set) topology on `Fin (n + 1)`: the finite combinatorial `n`-simplex. -/
def alexandrovSimplex (n : Nat) : TopSpace where
  Carrier := Fin (n + 1)
  IsOpen U := ∀ i j : Fin (n + 1), i ≤ j → U i → U j
  isOpen_univ _ _ _ _ := trivial
  isOpen_inter hU hV i j hij h := ⟨hU i j hij h.1, hV i j hij h.2⟩
  isOpen_sUnion S hS i j hij h := by
    rcases h with ⟨U, hSU, hUi⟩
    exact ⟨U, hSU, hS U hSU i j hij hUi⟩

/-- The Alexandrov cosimplicial simplex `[n] ↦ alexandrovSimplex n`. -/
def stdOrderCosimp : CosimplicialTop where
  obj := alexandrovSimplex
  map α := {
    toFun := α.toFun
    isOpen_preimage := fun hU i j hij h => hU (α.toFun i) (α.toFun j) (α.mono i j hij) h
  }
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

/-- The indiscrete 2-point space on `Bool` (non-sober witness). -/
def indiscreteBool : TopSpace where
  Carrier := Bool
  IsOpen U := U false ↔ U true
  isOpen_univ := Iff.rfl
  isOpen_inter hU hV := ⟨fun ⟨h1, h2⟩ => ⟨hU.1 h1, hV.1 h2⟩, fun ⟨h1, h2⟩ => ⟨hU.2 h1, hV.2 h2⟩⟩
  isOpen_sUnion _ hS :=
    ⟨fun ⟨U, hSU, hUf⟩ => ⟨U, hSU, (hS U hSU).1 hUf⟩,
     fun ⟨U, hSU, hUt⟩ => ⟨U, hSU, (hS U hSU).2 hUt⟩⟩

/-! ## 5. Main Theorem -/

/-- Complete characterization of the topos/localic nerve thickening `Lan_y δ ⊣ N_δ` for a
generic cosimplicial topological space `Y : Δ → Top`:
1. **Hands-on frame characterization**: `Ω(|X|_Y) ≃ realFrame Y X = ∫_n Ω(Y^n)^{X_n}`.
2. **Localic adjunction**: `FrameHom L (Ω(|X|_Y)) ≃ SSetHom X (locNerve Y L)` naturally in `X` and `L`.
3. **Classical adjunction**: `ContMap |X|_Y Z ≃ SSetHom X (singSSet Y Z)`.
4. **Yoneda compatibility**: `|Δ[k]|_Y ≃ Y^k` as spaces and `Ω(|Δ[k]|_Y) ≃ Ω(Y^k)` as frames.
5. **Sober comparison**: for every sober space `Z`, `thickeningMap Y Z : Sing_Y(Z) → N_δ(Ω(Z))`
   is an isomorphism of simplicial sets (levelwise bijective).
6. **Non-trivial concrete witness**: for `stdOrderCosimp`, the Sierpiński space
   `alexandrovSimplex 1` is sober (so `thickeningMap` is bijective), while `indiscreteBool` is
   not sober and `thickeningMap stdOrderCosimp indiscreteBool` fails to be injective at degree `0`. -/
theorem main :
    (∀ (Y : CosimplicialTop) (X : SSet), Nonempty (FrameIso (openFrame (geomReal Y X)) (realFrame Y X))) ∧
    (∀ (Y : CosimplicialTop),
      ∃ (toNerve : ∀ (X : SSet) (L : Frame), FrameHom L (openFrame (geomReal Y X)) → SSetHom X (locNerve Y L))
        (fromNerve : ∀ (X : SSet) (L : Frame), SSetHom X (locNerve Y L) → FrameHom L (openFrame (geomReal Y X))),
        (∀ X L φ, fromNerve X L (toNerve X L φ) = φ) ∧
        (∀ X L ψ, toNerve X L (fromNerve X L ψ) = ψ) ∧
        (∀ {X₁ X₂ : SSet} (f : SSetHom X₁ X₂) (L : Frame) (φ : FrameHom L (openFrame (geomReal Y X₂))),
          toNerve X₁ L (FrameHom.comp (openFrameMap (geomRealMap Y f)) φ) =
            SSetHom.comp (toNerve X₂ L φ) f) ∧
        (∀ (X : SSet) {L₁ L₂ : Frame} (g : FrameHom L₁ L₂) (φ : FrameHom L₂ (openFrame (geomReal Y X))),
          toNerve X L₁ (FrameHom.comp φ g) =
            SSetHom.comp (locNerveMap Y g) (toNerve X L₂ φ))) ∧
    (∀ (Y : CosimplicialTop) (X : SSet) (Z : TopSpace),
      ∃ (toSing : ContMap (geomReal Y X) Z → SSetHom X (singSSet Y Z))
        (fromSing : SSetHom X (singSSet Y Z) → ContMap (geomReal Y X) Z),
        (∀ f, fromSing (toSing f) = f) ∧ (∀ g, toSing (fromSing g) = g)) ∧
    (∀ (Y : CosimplicialTop) (k : Nat),
      Nonempty (Homeo (geomReal Y (representableSSet k)) (Y.obj k)) ∧
      Nonempty (FrameIso (openFrame (geomReal Y (representableSSet k))) (openFrame (Y.obj k)))) ∧
    (∀ (Y : CosimplicialTop) (Z : TopSpace), IsSober Z →
      ∀ (n : Nat),
        (∀ f₁ f₂ : (singSSet Y Z).obj n,
          (thickeningMap Y Z).app f₁ = (thickeningMap Y Z).app f₂ → f₁ = f₂) ∧
        (∀ φ : (locNerve Y (openFrame Z)).obj n,
          ∃ f : (singSSet Y Z).obj n, (thickeningMap Y Z).app f = φ)) ∧
    (IsSober (alexandrovSimplex 1) ∧
      ¬ IsSober indiscreteBool ∧
      ∃ f₁ f₂ : (singSSet stdOrderCosimp indiscreteBool).obj 0,
        f₁ ≠ f₂ ∧
        (thickeningMap stdOrderCosimp indiscreteBool).app f₁ =
          (thickeningMap stdOrderCosimp indiscreteBool).app f₂) := by
  sorry

end OMA.S_mo_142126
