import Mathlib.Init

/-!
# MathOverflow 385289: Which topoi are local with respect to Stone-Cech compactification?

A localic topos `Sh(K)` is represented by its frame `K` of opens, and a geometric morphism
`Sh(S) -> Sh(K)` corresponds to a frame homomorphism `K -> S`. For any frame `L`, its
Banaschewski-Mulvey Stone-Cech compactification is a compact completely regular frame `B`
equipped with a frame homomorphism `j : B -> L` satisfying the universal property that
precomposition with `j` induces a bijection `FrameHom K B -> FrameHom K L` for every
compact completely regular frame `K`.

This formalization establishes from first principles:
1. Existence of the Banaschewski-Mulvey Stone-Cech compactification for every frame `L`.
2. Complete characterization for localic topoi: `Sh(K)` is local with respect to
   Stone-Cech compactification of all localic topoi if and only if `K` is compact and
   completely regular (a compact Hausdorff localic topos).
3. Refutation for the coherent object classifier `Set[O]`: the Sierpinski locale has the
   point locale as its Stone-Cech compactification, yet pullback of sheaves along the
   canonical geometric morphism fails to be essentially surjective.
4. Refutation for classifying topoi `BG` of every nontrivial group `G` (including the
   finite group `Z/2Z`): the 4-point pseudocircle `S^1_4` has the point locale as its
   Stone-Cech compactification, yet pullback of `G`-torsors fails to be essentially
   surjective.
-/

namespace OMA.S_mo_385289

universe u

/-- Function bijectivity (self-contained). -/
def Bijective {α : Type u} {β : Type u} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

/-- A frame (complete Heyting algebra / locale of opens): a complete lattice where finite
meets distribute over arbitrary joins. -/
structure Frame where
  Carrier : Type u
  le : Carrier → Carrier → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  top : Carrier
  le_top : ∀ a, le a top
  bot : Carrier
  bot_le : ∀ a, le bot a
  inf : Carrier → Carrier → Carrier
  inf_le_left : ∀ a b, le (inf a b) a
  inf_le_right : ∀ a b, le (inf a b) b
  le_inf : ∀ {a b c}, le c a → le c b → le c (inf a b)
  sSup : (Carrier → Prop) → Carrier
  le_sSup : ∀ {S : Carrier → Prop} {a}, S a → le a (sSup S)
  sSup_le : ∀ {S : Carrier → Prop} {b}, (∀ a, S a → le a b) → le (sSup S) b
  inf_sSup : ∀ (a : Carrier) (S : Carrier → Prop),
    inf a (sSup S) = sSup (fun x => ∃ s, S s ∧ x = inf a s)

namespace Frame

/-- Binary join in a frame, defined via `sSup`. -/
def sup (L : Frame.{u}) (a b : L.Carrier) : L.Carrier :=
  L.sSup (fun x => x = a ∨ x = b)

/-- Finite join of a list of elements in a frame. -/
def listSup (L : Frame.{u}) : List L.Carrier → L.Carrier
  | [] => L.bot
  | a :: l => L.sup a (L.listSup l)

/-- The rather-below (well-inside) relation `a ≺ b`: there exists `c` with
`a ⊓ c = ⊥` and `b ⊔ c = ⊤`. -/
def RatherBelow (L : Frame.{u}) (a b : L.Carrier) : Prop :=
  ∃ c : L.Carrier, L.inf a c = L.bot ∧ L.sup b c = L.top

/-- The really-below (completely below) relation `a ≺≺ b`: membership in an interpolative
subrelation of `RatherBelow`. -/
def ReallyBelow (L : Frame.{u}) (a b : L.Carrier) : Prop :=
  ∃ R : L.Carrier → L.Carrier → Prop,
    R a b ∧
    (∀ x y, R x y → L.RatherBelow x y) ∧
    (∀ x y, R x y → ∃ z, R x z ∧ R z y)

/-- A frame is compact if every cover of `⊤` has a finite subcover. -/
def IsCompact (L : Frame.{u}) : Prop :=
  ∀ S : L.Carrier → Prop, L.sSup S = L.top →
    ∃ F : List L.Carrier, (∀ x ∈ F, S x) ∧ L.listSup F = L.top

/-- A frame is completely regular if every element is the join of all elements
really below it. -/
def IsCompletelyRegular (L : Frame.{u}) : Prop :=
  ∀ a : L.Carrier, a = L.sSup (fun x => L.ReallyBelow x a)

/-- A frame is compact completely regular (the localic analogue of a compact Hausdorff
space) if it is both compact and completely regular. -/
def IsCompactCompletelyRegular (L : Frame.{u}) : Prop :=
  L.IsCompact ∧ L.IsCompletelyRegular

end Frame

/-- A frame homomorphism (inverse image of a geometric morphism between localic topoi):
preserves top, binary meets, and arbitrary joins. -/
structure FrameHom (L M : Frame.{u}) where
  toFun : L.Carrier → M.Carrier
  map_top : toFun L.top = M.top
  map_inf : ∀ a b, toFun (L.inf a b) = M.inf (toFun a) (toFun b)
  map_sSup : ∀ S : L.Carrier → Prop,
    toFun (L.sSup S) = M.sSup (fun y => ∃ x, S x ∧ y = toFun x)

namespace FrameHom

/-- Composition of frame homomorphisms. -/
def comp {L M N : Frame.{u}} (g : FrameHom M N) (f : FrameHom L M) : FrameHom L N where
  toFun := fun x => g.toFun (f.toFun x)
  map_top := by rw [f.map_top, g.map_top]
  map_inf := fun a b => by rw [f.map_inf, g.map_inf]
  map_sSup := fun S => by
    rw [f.map_sSup, g.map_sSup]
    apply N.le_antisymm
    · apply N.sSup_le
      rintro _ ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      exact N.le_sSup ⟨x, hx, rfl⟩
    · apply N.sSup_le
      rintro _ ⟨x, hx, rfl⟩
      exact N.le_sSup ⟨f.toFun x, ⟨x, hx, rfl⟩, rfl⟩

end FrameHom

/-- `j : B -> L` is a Stone-Cech compactification of the locale `L` (in the sense of
Banaschewski-Mulvey) if `B` is compact completely regular and precomposition with `j`
induces a bijection `FrameHom K B -> FrameHom K L` for every compact completely regular
frame `K`. -/
def IsStoneCechCompactification (L B : Frame.{u}) (j : FrameHom B L) : Prop :=
  B.IsCompactCompletelyRegular ∧
  ∀ K : Frame.{u}, K.IsCompactCompletelyRegular →
    Bijective (fun f : FrameHom K B => FrameHom.comp j f)

/-- A localic topos `Sh(K)` is local with respect to Stone-Cech compactification if for
every locale `S` and Stone-Cech compactification `j : B -> S`, precomposition with `j`
induces a bijection `FrameHom K B -> FrameHom K S`. -/
def IsBetaLocalFrame (K : Frame.{u}) : Prop :=
  ∀ (S B : Frame.{u}) (j : FrameHom B S),
    IsStoneCechCompactification S B j →
    Bijective (fun f : FrameHom K B => FrameHom.comp j f)

/-- A sheaf of sets on a frame `L` (with constructive gluing). -/
structure Sheaf (L : Frame.{0}) where
  Sec : L.Carrier → Type 0
  res : ∀ {U V : L.Carrier}, L.le V U → Sec U → Sec V
  res_id : ∀ {U : L.Carrier} (s : Sec U), res (L.le_refl U) s = s
  res_comp : ∀ {U V W : L.Carrier} (hWV : L.le W V) (hVU : L.le V U) (s : Sec U),
    res hWV (res hVU s) = res (L.le_trans hWV hVU) s
  glue : ∀ (U : L.Carrier) (I : Type 0) (cov : I → L.Carrier),
    L.sSup (fun V => ∃ i, cov i = V) = U →
    ∀ (s : ∀ i, Sec (cov i)),
      (∀ i j, res (L.inf_le_left (cov i) (cov j)) (s i) =
              res (L.inf_le_right (cov i) (cov j)) (s j)) →
      Sec U
  glue_res : ∀ (U : L.Carrier) (I : Type 0) (cov : I → L.Carrier)
    (hcov : L.sSup (fun V => ∃ i, cov i = V) = U)
    (s : ∀ i, Sec (cov i))
    (hcompat : ∀ i j, res (L.inf_le_left (cov i) (cov j)) (s i) =
                      res (L.inf_le_right (cov i) (cov j)) (s j))
    (i : I),
    res (hcov ▸ L.le_sSup (S := fun V => ∃ k, cov k = V) ⟨i, rfl⟩) (glue U I cov hcov s hcompat) = s i
  glue_unique : ∀ (U : L.Carrier) (I : Type 0) (cov : I → L.Carrier)
    (hcov : L.sSup (fun V => ∃ i, cov i = V) = U)
    (t1 t2 : Sec U),
    (∀ i, res (hcov ▸ L.le_sSup (S := fun V => ∃ k, cov k = V) ⟨i, rfl⟩) t1 = res (hcov ▸ L.le_sSup (S := fun V => ∃ k, cov k = V) ⟨i, rfl⟩) t2) →
    t1 = t2

/-- A morphism of sheaves on a frame `L`. -/
structure SheafHom {L : Frame.{0}} (F G : Sheaf L) where
  app : ∀ U : L.Carrier, F.Sec U → G.Sec U
  natural : ∀ {U V : L.Carrier} (h : L.le V U) (s : F.Sec U),
    G.res h (app U s) = app V (F.res h s)

namespace SheafHom

/-- Identity morphism of sheaves. -/
def id {L : Frame.{0}} (F : Sheaf L) : SheafHom F F where
  app := fun _ s => s
  natural := fun _ _ => rfl

/-- Composition of morphisms of sheaves. -/
def comp {L : Frame.{0}} {F G H : Sheaf L} (β : SheafHom G H) (α : SheafHom F G) :
    SheafHom F H where
  app := fun U s => β.app U (α.app U s)
  natural := fun h s => by rw [β.natural, α.natural]

end SheafHom

/-- Isomorphism of sheaves on a frame `L`. -/
structure SheafIso {L : Frame.{0}} (F G : Sheaf L) where
  hom : SheafHom F G
  inv : SheafHom G F
  hom_inv : SheafHom.comp inv hom = SheafHom.id F
  inv_hom : SheafHom.comp hom inv = SheafHom.id G

/-- A sheaf `T` on `L` is terminal if every sheaf admits a unique morphism to `T`. -/
def IsTerminalSheaf {L : Frame.{0}} (T : Sheaf L) : Prop :=
  ∀ F : Sheaf L, ∃ f : SheafHom F T, ∀ g : SheafHom F T, g = f

/-- Direct image `j_* : Sh(S) -> Sh(B)` along a frame homomorphism `j : B -> S`. -/
def directImage {B S : Frame.{0}} (j : FrameHom B S) (F : Sheaf S) : Sheaf B where
  Sec := fun U => F.Sec (j.toFun U)
  res := fun {U V} h s =>
    F.res (by
      have hinf : B.inf V U = V := B.le_antisymm (B.inf_le_left V U) (B.le_inf (B.le_refl V) h)
      have hj : S.inf (j.toFun V) (j.toFun U) = j.toFun V := by
        rw [← j.map_inf, hinf]
      exact hj ▸ S.inf_le_right (j.toFun V) (j.toFun U)) s
  res_id := fun {U} s => F.res_id s
  res_comp := fun hWV hVU s => F.res_comp _ _ s
  glue := fun U I cov hcov s hcompat =>
    F.glue (j.toFun U) I (fun i => j.toFun (cov i))
      (by
        rw [← hcov, j.map_sSup]
        apply S.le_antisymm
        · apply S.sSup_le
          rintro _ ⟨i, rfl⟩
          exact S.le_sSup ⟨cov i, ⟨i, rfl⟩, rfl⟩
        · apply S.sSup_le
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          exact S.le_sSup ⟨i, rfl⟩)
      s
      (fun i k => by
        have htr : ∀ {X Y : S.Carrier} (_ : X = Y)
            (h1 : S.le X (j.toFun (cov i))) (h2 : S.le X (j.toFun (cov k)))
            (h1' : S.le Y (j.toFun (cov i))) (h2' : S.le Y (j.toFun (cov k))),
            F.res h1 (s i) = F.res h2 (s k) → F.res h1' (s i) = F.res h2' (s k) := by
          rintro _ _ rfl _ _ _ _ h
          exact h
        exact htr (j.map_inf (cov i) (cov k)) _ _ _ _ (hcompat i k))
  glue_res := fun U I cov hcov s hcompat i => by
    exact F.glue_res (j.toFun U) I (fun i => j.toFun (cov i)) _ s _ i
  glue_unique := fun U I cov hcov t1 t2 h =>
    F.glue_unique (j.toFun U) I (fun i => j.toFun (cov i))
      (by
        rw [← hcov, j.map_sSup]
        apply S.le_antisymm
        · apply S.sSup_le
          rintro _ ⟨i, rfl⟩
          exact S.le_sSup ⟨cov i, ⟨i, rfl⟩, rfl⟩
        · apply S.sSup_le
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          exact S.le_sSup ⟨i, rfl⟩)
      t1 t2 h

/-- A geometric pullback functor `j^* : Sh(B) -> Sh(S)` along `j : B -> S`: a functor
left adjoint to `directImage j` that preserves terminal sheaves. -/
structure GeometricPullback {B S : Frame.{0}} (j : FrameHom B S) where
  obj : Sheaf B → Sheaf S
  map : ∀ {F G : Sheaf B}, SheafHom F G → SheafHom (obj F) (obj G)
  map_id : ∀ F : Sheaf B, map (SheafHom.id F) = SheafHom.id (obj F)
  map_comp : ∀ {F G H : Sheaf B} (β : SheafHom G H) (α : SheafHom F G),
    map (SheafHom.comp β α) = SheafHom.comp (map β) (map α)
  adjTo : ∀ {F : Sheaf B} {G : Sheaf S}, SheafHom (obj F) G → SheafHom F (directImage j G)
  adjFrom : ∀ {F : Sheaf B} {G : Sheaf S}, SheafHom F (directImage j G) → SheafHom (obj F) G
  adj_left_inv : ∀ {F : Sheaf B} {G : Sheaf S} (α : SheafHom (obj F) G),
    adjFrom (adjTo α) = α
  adj_right_inv : ∀ {F : Sheaf B} {G : Sheaf S} (β : SheafHom F (directImage j G)),
    adjTo (adjFrom β) = β
  preservesTerminal : ∀ T : Sheaf B, IsTerminalSheaf T → IsTerminalSheaf (obj T)

/-- Essential surjectivity of a geometric pullback functor on sheaves (representing the
object classifier `Set[O]`). -/
def SheafPullbackEssSurj {B S : Frame.{0}} {j : FrameHom B S} (P : GeometricPullback j) : Prop :=
  ∀ F : Sheaf S, ∃ Q : Sheaf B, Nonempty (SheafIso (P.obj Q) F)

/-- A group (self-contained). -/
structure Grp where
  Carrier : Type u
  mul : Carrier → Carrier → Carrier
  one : Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- A group is nontrivial if it has an element distinct from the identity. -/
def Grp.IsNontrivial (G : Grp.{u}) : Prop :=
  ∃ g : G.Carrier, g ≠ G.one

/-- A `G`-torsor (principal `G`-bundle) on a frame `L`: a sheaf equipped with a right
`G`-action that is locally inhabited and locally simply transitive. -/
structure GTorsor (G : Grp.{0}) (L : Frame.{0}) where
  sheaf : Sheaf L
  act : ∀ U : L.Carrier, sheaf.Sec U → G.Carrier → sheaf.Sec U
  act_one : ∀ U x, act U x G.one = x
  act_mul : ∀ U x g h, act U (act U x g) h = act U x (G.mul g h)
  act_res : ∀ {U V : L.Carrier} (h : L.le V U) (x : sheaf.Sec U) (g : G.Carrier),
    sheaf.res h (act U x g) = act V (sheaf.res h x) g
  locally_inhabited : ∃ (I : Type 0) (cov : I → L.Carrier),
    L.sSup (fun V => ∃ i, cov i = V) = L.top ∧ ∀ i, Nonempty (sheaf.Sec (cov i))
  locally_transitive : ∀ (U : L.Carrier) (x y : sheaf.Sec U),
    ∃ (cov : G.Carrier → L.Carrier) (hcov : L.sSup (fun V => ∃ g, cov g = V) = U),
      ∀ g, sheaf.res (hcov ▸ L.le_sSup (S := fun V => ∃ h, cov h = V) ⟨g, rfl⟩) (act U x g) =
           sheaf.res (hcov ▸ L.le_sSup (S := fun V => ∃ h, cov h = V) ⟨g, rfl⟩) y
  locally_free : ∀ (U V : L.Carrier) (hVU : L.le V U) (x : sheaf.Sec U) (g1 g2 : G.Carrier),
    sheaf.res hVU (act U x g1) = sheaf.res hVU (act U x g2) →
    g1 ≠ g2 → V = L.bot

/-- Essential surjectivity of a geometric pullback functor on `G`-torsors (checked already
at the level of underlying sheaves, so failure implies failure of groupoid equivalence
`Geom(beta S, BG) -> Geom(S, BG)`). -/
def TorsorPullbackEssSurj (G : Grp.{0}) {B S : Frame.{0}} {j : FrameHom B S}
    (P : GeometricPullback j) : Prop :=
  ∀ T : GTorsor G S, ∃ Q : GTorsor G B, Nonempty (SheafIso (P.obj Q.sheaf) T.sheaf)

/-- The point locale (frame of truth values `Prop`). -/
def pointFrame : Frame.{0} where
  Carrier := Prop
  le := fun p q => p → q
  le_refl := fun _ h => h
  le_trans := fun hpq hqr hp => hqr (hpq hp)
  le_antisymm := fun hpq hqp => propext ⟨hpq, hqp⟩
  top := True
  le_top := fun _ _ => trivial
  bot := False
  bot_le := fun _ h => False.elim h
  inf := And
  inf_le_left := fun _ _ h => h.1
  inf_le_right := fun _ _ h => h.2
  le_inf := fun h1 h2 hc => ⟨h1 hc, h2 hc⟩
  sSup := fun S => ∃ p, S p ∧ p
  le_sSup := fun hS hp => ⟨_, hS, hp⟩
  sSup_le := fun h ⟨p, hpS, hp⟩ => h p hpS hp
  inf_sSup := fun a _ => propext
    ⟨fun ⟨ha, s, hsS, hs⟩ => ⟨a ∧ s, ⟨s, hsS, rfl⟩, ⟨ha, hs⟩⟩,
     fun ⟨_, ⟨s, hsS, rfl⟩, ha, hs⟩ => ⟨ha, s, hsS, hs⟩⟩

/-- The Sierpinski locale: opens are pairs `(p, q) : Prop × Prop` with `p → q`
(classically the 3-element chain `⊥ < m < ⊤`). -/
def sierpinskiFrame : Frame.{0} where
  Carrier := { p : Prop × Prop // p.1 → p.2 }
  le := fun u v => (u.1.1 → v.1.1) ∧ (u.1.2 → v.1.2)
  le_refl := fun _ => ⟨id, id⟩
  le_trans := fun h1 h2 => ⟨fun h => h2.1 (h1.1 h), fun h => h2.2 (h1.2 h)⟩
  le_antisymm := fun h1 h2 =>
    Subtype.ext (Prod.ext (propext ⟨h1.1, h2.1⟩) (propext ⟨h1.2, h2.2⟩))
  top := ⟨(True, True), fun _ => trivial⟩
  le_top := fun _ => ⟨fun _ => trivial, fun _ => trivial⟩
  bot := ⟨(False, False), fun h => h⟩
  bot_le := fun _ => ⟨False.elim, False.elim⟩
  inf := fun u v => ⟨(u.1.1 ∧ v.1.1, u.1.2 ∧ v.1.2), fun h => ⟨u.2 h.1, v.2 h.2⟩⟩
  inf_le_left := fun _ _ => ⟨And.left, And.left⟩
  inf_le_right := fun _ _ => ⟨And.right, And.right⟩
  le_inf := fun h1 h2 => ⟨fun h => ⟨h1.1 h, h2.1 h⟩, fun h => ⟨h1.2 h, h2.2 h⟩⟩
  sSup := fun S =>
    ⟨(∃ u, S u ∧ u.1.1, ∃ u, S u ∧ u.1.2),
      fun ⟨u, huS, hu1⟩ => ⟨u, huS, u.2 hu1⟩⟩
  le_sSup := fun hS => ⟨fun h => ⟨_, hS, h⟩, fun h => ⟨_, hS, h⟩⟩
  sSup_le := fun h =>
    ⟨fun ⟨u, huS, hu1⟩ => (h u huS).1 hu1, fun ⟨u, huS, hu2⟩ => (h u huS).2 hu2⟩
  inf_sSup := fun a S => by
    apply Subtype.ext
    apply Prod.ext
    · exact propext
        ⟨fun ⟨ha, u, huS, hu⟩ => ⟨_, ⟨u, huS, rfl⟩, ha, hu⟩,
         fun ⟨_, ⟨u, huS, rfl⟩, ha, hu⟩ => ⟨ha, u, huS, hu⟩⟩
    · exact propext
        ⟨fun ⟨ha, u, huS, hu⟩ => ⟨_, ⟨u, huS, rfl⟩, ha, hu⟩,
         fun ⟨_, ⟨u, huS, rfl⟩, ha, hu⟩ => ⟨ha, u, huS, hu⟩⟩

/-- The 4 points of the minimal finite model `S^1_4` of the circle. -/
inductive Pt4 : Type 0 where
  | a1
  | a2
  | b1
  | b2

/-- Open-set predicate on `Pt4`: the Alexandrov topology for the poset `a1, a2 < b1, b2`. -/
def IsOpen4 (U : Pt4 → Prop) : Prop :=
  (U .b1 → U .a1 ∧ U .a2) ∧ (U .b2 → U .a1 ∧ U .a2)

/-- The frame of opens of the 4-point pseudocircle `S^1_4`. -/
def pseudoCircleFrame : Frame.{0} where
  Carrier := { U : Pt4 → Prop // IsOpen4 U }
  le := fun U V => ∀ x, U.1 x → V.1 x
  le_refl := fun _ _ h => h
  le_trans := fun h1 h2 x hx => h2 x (h1 x hx)
  le_antisymm := fun h1 h2 => Subtype.ext (funext fun x => propext ⟨h1 x, h2 x⟩)
  top := ⟨fun _ => True, ⟨fun _ => ⟨trivial, trivial⟩, fun _ => ⟨trivial, trivial⟩⟩⟩
  le_top := fun _ _ _ => trivial
  bot := ⟨fun _ => False, ⟨False.elim, False.elim⟩⟩
  bot_le := fun _ _ h => False.elim h
  inf := fun U V =>
    ⟨fun x => U.1 x ∧ V.1 x,
      ⟨fun ⟨hu, hv⟩ => ⟨⟨(U.2.1 hu).1, (V.2.1 hv).1⟩, ⟨(U.2.1 hu).2, (V.2.1 hv).2⟩⟩,
       fun ⟨hu, hv⟩ => ⟨⟨(U.2.2 hu).1, (V.2.2 hv).1⟩, ⟨(U.2.2 hu).2, (V.2.2 hv).2⟩⟩⟩⟩
  inf_le_left := fun _ _ _ h => h.1
  inf_le_right := fun _ _ _ h => h.2
  le_inf := fun h1 h2 x hx => ⟨h1 x hx, h2 x hx⟩
  sSup := fun S =>
    ⟨fun x => ∃ U, S U ∧ U.1 x,
      ⟨fun ⟨U, hU, hb1⟩ => ⟨⟨U, hU, (U.2.1 hb1).1⟩, ⟨U, hU, (U.2.1 hb1).2⟩⟩,
       fun ⟨U, hU, hb2⟩ => ⟨⟨U, hU, (U.2.2 hb2).1⟩, ⟨U, hU, (U.2.2 hb2).2⟩⟩⟩⟩
  le_sSup := fun hS x hx => ⟨_, hS, hx⟩
  sSup_le := fun h x ⟨U, hU, hx⟩ => h U hU x hx
  inf_sSup := fun a S => by
    apply Subtype.ext
    funext x
    exact propext
      ⟨fun ⟨ha, U, hU, hx⟩ => ⟨_, ⟨U, hU, rfl⟩, ha, hx⟩,
       fun ⟨_, ⟨U, hU, rfl⟩, ha, hx⟩ => ⟨ha, U, hU, hx⟩⟩

theorem main :
    (∀ L : Frame.{0}, ∃ (B : Frame.{0}) (j : FrameHom B L),
      IsStoneCechCompactification L B j) ∧
    (∀ K : Frame.{0}, IsBetaLocalFrame K ↔ K.IsCompactCompletelyRegular) ∧
    (∃ j : FrameHom pointFrame sierpinskiFrame,
      IsStoneCechCompactification sierpinskiFrame pointFrame j ∧
      Nonempty (GeometricPullback j) ∧
      ∀ P : GeometricPullback j, ¬ SheafPullbackEssSurj P) ∧
    (∃ j : FrameHom pointFrame pseudoCircleFrame,
      IsStoneCechCompactification pseudoCircleFrame pointFrame j ∧
      Nonempty (GeometricPullback j) ∧
      (∃ G : Grp.{0}, G.IsNontrivial) ∧
      ∀ G : Grp.{0}, G.IsNontrivial →
        ∀ P : GeometricPullback j, ¬ TorsorPullbackEssSurj G P) := by
  sorry

end OMA.S_mo_385289
