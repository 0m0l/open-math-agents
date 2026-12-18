import Mathlib.Logic.Equiv.Defs

/-
MathOverflow 292397:
"Long exact sequence of Quillen derived functors"
https://mathoverflow.net/questions/292397

Formalization of the derived-functor exactness theory for a left Quillen / left derived
functor `F : A → B` from a (possibly unstable) model homotopy category `A` to a stable
homotopy category `B` (e.g. `Ch_≥0` via Dold–Kan):
1. **Cofiber sequences → full long exact sequence**: `F` sends every cofiber sequence
   `X → Y → Z` in `A` to a distinguished cofiber triangle in `B`, yielding a full long
   exact sequence on `π_*`.
2. **Stable domain → fiber sequences also yield a full LES**: If `A` is stable (every
   fiber sequence is a cofiber sequence), then every fiber sequence in `A` yields a full
   long exact sequence on `π_*(F(-))`.
3. **Unstable domain — Blakers–Massey / connectivity truncated LES**: For a fiber sequence
   `X → Y → Z` with cofiber factorization `X → Y → Q` and comparison map `q : Q → Z`, if
   `π_n(F(q))` is an isomorphism for all `n < k`, then `π_*(F(X)) → π_*(F(Y)) → π_*(F(Z))`
   fits into a truncated long exact sequence through degree `< k`; if `π_n(F(q))` is an
   isomorphism for all `n`, the full LES holds.
4. **Constructive Five-Lemma converse (exact obstruction criterion)**: Conversely, if a
   fiber sequence admits connecting maps `δ_n : π_{n+1}(F(Z)) → π_n(F(X))` compatible with
   the cofiber connecting maps and making the fiber sequence exact, then `π_{n+1}(F(q))`
   must be bijective for all `n ∈ ℕ`.
5. **Non-degenerate positive & negative witnesses (`ΩS² → * → S²` under `H̃_*(-; 𝔽₂)`)**:
   - In an explicit unstable homotopy model containing the loop-path fiber sequence
     `ΩS² → * → S²` with cofiber `ΣΩS²` and comparison map `q : ΣΩS² → S²`, `q` is
     an isomorphism on `π_0, π_1, π_2` (so exactness holds in degrees `< 3`), `π_3(q)`
     is NOT an isomorphism, and **no** homomorphism `δ : π_3(S²) → π_2(ΩS²)` can make
     `π_3(S²) → π_2(ΩS²) → π_2(*)` exact.
   - In the stable model `StableF2Model`, fiber and cofiber sequences coincide and the
     identity left derived functor preserves full long exact sequences.
-/

namespace OMA.S_mo_292397

/-- A constructive abelian group. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero

/-- Homomorphism of abelian groups. -/
structure AbHom (G H : AbGroup) where
  toFun : G.Carrier → H.Carrier
  map_zero : toFun G.zero = H.zero
  map_add : ∀ a b, toFun (G.add a b) = H.add (toFun a) (toFun b)

/-- Identity homomorphism. -/
def AbHom.id (G : AbGroup) : AbHom G G where
  toFun x := x
  map_zero := rfl
  map_add _ _ := rfl

/-- Composition of abelian group homomorphisms. -/
def AbHom.comp {G H K : AbGroup} (g : AbHom H K) (f : AbHom G H) : AbHom G K where
  toFun x := g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add a b := by rw [f.map_add, g.map_add]

/-- Zero homomorphism. -/
def AbHom.zero (G H : AbGroup) : AbHom G H where
  toFun _ := H.zero
  map_zero := rfl
  map_add _ _ := (H.zero_add H.zero).symm

/-- Exactness of `G →[f] H →[g] K` at `H`: `im(f) = ker(g)`. -/
def IsExactAt {G H K : AbGroup} (f : AbHom G H) (g : AbHom H K) : Prop :=
  (∀ x : G.Carrier, g.toFun (f.toFun x) = K.zero) ∧
  (∀ y : H.Carrier, g.toFun y = K.zero → ∃ x : G.Carrier, f.toFun x = y)

/-- Bijective abelian group homomorphism (used in the constructive Five-Lemma converse). -/
def IsBijectiveAbHom {G H : AbGroup} (f : AbHom G H) : Prop :=
  (∀ x y : G.Carrier, f.toFun x = f.toFun y → x = y) ∧
  (∀ y : H.Carrier, ∃ x : G.Carrier, f.toFun x = y)

/-- Constructive abelian group isomorphism (admits a two-sided inverse homomorphism). -/
def IsAbIso {G H : AbGroup} (f : AbHom G H) : Prop :=
  ∃ g : AbHom H G, (∀ x : G.Carrier, g.toFun (f.toFun x) = x) ∧
                   (∀ y : H.Carrier, f.toFun (g.toFun y) = y)

/-- A stable homotopy category `B` equipped with distinguished cofiber triangles and
a homological homotopy-group functor `π_* : B → Ab^ℕ` with exact connecting maps. -/
structure StableHomotopyCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  zeroHom : ∀ X Y, Hom X Y
  IsCofiberTriangle : ∀ {X Y Z}, Hom X Y → Hom Y Z → Prop
  pi : Nat → Obj → AbGroup
  piMap : ∀ (n : Nat) {X Y}, Hom X Y → AbHom (pi n X) (pi n Y)
  piMap_id : ∀ n X x, (piMap n (id X)).toFun x = x
  piMap_comp : ∀ n {X Y Z} (g : Hom Y Z) (f : Hom X Y) x,
    (piMap n (comp g f)).toFun x = (piMap n g).toFun ((piMap n f).toFun x)
  piMap_zero : ∀ n X Y x, (piMap n (zeroHom X Y)).toFun x = (pi n Y).zero
  bdry : ∀ (n : Nat) {X Y Z} {f : Hom X Y} {g : Hom Y Z},
    IsCofiberTriangle f g → AbHom (pi (n + 1) Z) (pi n X)
  exact_at_Y : ∀ (n : Nat) {X Y Z} {f : Hom X Y} {g : Hom Y Z}
    (_ : IsCofiberTriangle f g),
    IsExactAt (piMap n f) (piMap n g)
  exact_at_Z : ∀ (n : Nat) {X Y Z} {f : Hom X Y} {g : Hom Y Z}
    (ht : IsCofiberTriangle f g),
    IsExactAt (piMap (n + 1) g) (bdry n ht)
  exact_at_X : ∀ (n : Nat) {X Y Z} {f : Hom X Y} {g : Hom Y Z}
    (ht : IsCofiberTriangle f g),
    IsExactAt (bdry n ht) (piMap n f)
  pi0_epi : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z}
    (_ : IsCofiberTriangle f g),
    ∀ z : (pi 0 Z).Carrier, ∃ y : (pi 0 Y).Carrier, (piMap 0 g).toFun y = z

/-- A (possibly unstable) model homotopy category `A` with cofiber sequences, fiber
sequences, and the canonical cofiber-comparison factorization for every fiber sequence. -/
structure ModelHomotopyCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  zeroHom : ∀ X Y, Hom X Y
  IsCofiberSeq : ∀ {X Y Z}, Hom X Y → Hom Y Z → Prop
  IsFiberSeq : ∀ {X Y Z}, Hom X Y → Hom Y Z → Prop
  fiber_cofib_factor : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z},
    IsFiberSeq f g →
    ∃ (Q : Obj) (p : Hom Y Q) (q : Hom Q Z),
      IsCofiberSeq f p ∧ comp q p = g

/-- A model homotopy category is stable if every fiber sequence is a cofiber sequence. -/
def IsStableModel (A : ModelHomotopyCat) : Prop :=
  ∀ {X Y Z} {f : A.Hom X Y} {g : A.Hom Y Z}, A.IsFiberSeq f g → A.IsCofiberSeq f g

/-- A left derived functor `F : A → B` from a model homotopy category to a stable homotopy
category preserves composition, identities, and cofiber sequences. -/
structure LeftDerivedFunctor (A : ModelHomotopyCat) (B : StableHomotopyCat) where
  obj : A.Obj → B.Obj
  map : ∀ {X Y}, A.Hom X Y → B.Hom (obj X) (obj Y)
  map_id : ∀ X, map (A.id X) = B.id (obj X)
  map_comp : ∀ {X Y Z} (g : A.Hom Y Z) (f : A.Hom X Y),
    map (A.comp g f) = B.comp (map g) (map f)
  map_cofiber : ∀ {X Y Z} {f : A.Hom X Y} {g : A.Hom Y Z},
    A.IsCofiberSeq f g → B.IsCofiberTriangle (map f) (map g)

/-- Full long exact sequence on `π_*` for a pair `f : X → Y`, `g : Y → Z` in `B`. -/
def HasFullLES (B : StableHomotopyCat) {X Y Z : B.Obj}
    (f : B.Hom X Y) (g : B.Hom Y Z) : Prop :=
  (∀ n, IsExactAt (B.piMap n f) (B.piMap n g)) ∧
  (∀ n, ∃ δ : AbHom (B.pi (n + 1) Z) (B.pi n X),
    IsExactAt (B.piMap (n + 1) g) δ ∧
    IsExactAt δ (B.piMap n f)) ∧
  (∀ z : (B.pi 0 Z).Carrier, ∃ y : (B.pi 0 Y).Carrier, (B.piMap 0 g).toFun y = z)

/-- Truncated long exact sequence through degrees `< k` (Blakers–Massey range). -/
def HasTruncatedLES (B : StableHomotopyCat) {X Y Z : B.Obj}
    (f : B.Hom X Y) (g : B.Hom Y Z) (k : Nat) : Prop :=
  (∀ n, n < k → IsExactAt (B.piMap n f) (B.piMap n g)) ∧
  (∀ n, n + 1 < k →
    ∃ δ : AbHom (B.pi (n + 1) Z) (B.pi n X),
      IsExactAt (B.piMap (n + 1) g) δ ∧
      IsExactAt δ (B.piMap n f))

/-! ### Concrete Model: `ℕ`-graded `𝔽₂`-modules (`GradedF2Stable`) and `ΩS² → * → S²` -/

/-- An `ℕ`-graded `𝔽₂`-vector space (at most 1-dimensional in each degree, modeling
`H̃_*(-; 𝔽₂)` of `ΩS²`, `*`, `S²`, `ΣΩS²`). -/
def GradedF2Obj : Type := Nat → Bool

/-- Degreewise `𝔽₂`-linear map on `GradedF2Obj`. -/
structure GradedF2Hom (X Y : GradedF2Obj) where
  fn : Nat → Bool
  valid : ∀ n, fn n = true → X n = true ∧ Y n = true

/-- Degree-`n` abelian group of `X : GradedF2Obj` (uniform subtype of `𝔽₂`: `{b // b = true → X n = true}`). -/
def gradedPi (n : Nat) (X : GradedF2Obj) : AbGroup where
  Carrier := { b : Bool // b = true → X n = true }
  zero := ⟨false, fun h => by cases h⟩
  add a b := ⟨xor a.1 b.1, fun h => by
    cases ha : a.1 with
    | false =>
      rw [ha] at h
      cases hb : b.1 with
      | false => rw [hb] at h; cases h
      | true => exact b.2 hb
    | true => exact a.2 ha⟩
  neg a := a
  add_assoc a b c := Subtype.ext (by dsimp only; cases a.1 <;> cases b.1 <;> cases c.1 <;> rfl)
  add_comm a b := Subtype.ext (by dsimp only; cases a.1 <;> cases b.1 <;> rfl)
  zero_add a := Subtype.ext (by dsimp only; cases a.1 <;> rfl)
  add_neg a := Subtype.ext (by dsimp only; cases a.1 <;> rfl)

/-- Degree-`n` induced map on `gradedPi`. -/
def gradedPiMap (n : Nat) {X Y : GradedF2Obj} (f : GradedF2Hom X Y) :
    AbHom (gradedPi n X) (gradedPi n Y) where
  toFun a := ⟨a.1 && f.fn n, fun h => by
    cases ha : a.1 with
    | false => rw [ha] at h; cases h
    | true =>
      rw [ha] at h
      exact (f.valid n h).2⟩
  map_zero := Subtype.ext rfl
  map_add a b := Subtype.ext (by dsimp only [gradedPi]; cases a.1 <;> cases b.1 <;> cases f.fn n <;> rfl)

/-- Degreewise exact cofiber triangle predicate on `GradedF2Obj` (models distinguished
triangles `X →[f] Y →[g] Z →[∂] ΣX` in `D(𝔽₂)`). -/
def GradedF2Cofiber {X Y Z : GradedF2Obj} (f : GradedF2Hom X Y) (g : GradedF2Hom Y Z) : Prop :=
  (∀ n, (f.fn n && g.fn n) = false) ∧
  (∀ n, Y n = true → f.fn n = false → g.fn n = true) ∧
  (∀ n, Z (n + 1) = true → g.fn (n + 1) = false → X n = true ∧ f.fn n = false) ∧
  (∀ n, X n = true → f.fn n = false → Z (n + 1) = true ∧ g.fn (n + 1) = false) ∧
  (Z 0 = true → g.fn 0 = true)

/-- Connecting homomorphism `∂_n : π_{n+1}(Z) → π_n(X)` for a `GradedF2Cofiber` triangle. -/
def gradedBdry (n : Nat) {X Y Z : GradedF2Obj} {f : GradedF2Hom X Y} {g : GradedF2Hom Y Z}
    (ht : GradedF2Cofiber f g) : AbHom (gradedPi (n + 1) Z) (gradedPi n X) where
  toFun a := ⟨a.1 && !g.fn (n + 1), fun h => by
    cases ha : a.1 with
    | false => rw [ha] at h; cases h
    | true =>
      rw [ha] at h
      have hgn : g.fn (n + 1) = false := by
        cases hg : g.fn (n + 1) with
        | false => rfl
        | true => rw [hg] at h; cases h
      exact (ht.2.2.1 n (a.2 ha) hgn).1⟩
  map_zero := Subtype.ext rfl
  map_add a b := Subtype.ext (by dsimp only [gradedPi]; cases a.1 <;> cases b.1 <;> cases g.fn (n + 1) <;> rfl)

/-- The stable homotopy category `GradedF2Stable` of `ℕ`-graded `𝔽₂`-modules. -/
def GradedF2Stable : StableHomotopyCat where
  Obj := GradedF2Obj
  Hom := GradedF2Hom
  id X := ⟨X, fun _ h => ⟨h, h⟩⟩
  comp g f :=
    ⟨fun n => f.fn n && g.fn n, fun n hn => by
      have hf : f.fn n = true := by
        cases h1 : f.fn n with
        | true => rfl
        | false => rw [h1] at hn; cases hn
      have hg : g.fn n = true := by
        cases h2 : g.fn n with
        | true => rfl
        | false => rw [hf, h2] at hn; cases hn
      exact ⟨(f.valid n hf).1, (g.valid n hg).2⟩⟩
  zeroHom _ _ := ⟨fun _ => false, fun _ h => by cases h⟩
  IsCofiberTriangle f g := GradedF2Cofiber f g
  pi := gradedPi
  piMap := gradedPiMap
  piMap_id n X x := Subtype.ext (by
    dsimp only [gradedPiMap]
    cases hx : x.1 with
    | false => rfl
    | true => exact x.2 hx)
  piMap_comp n {X Y Z} g f x := Subtype.ext (by
    dsimp only [gradedPiMap]
    cases x.1 <;> cases f.fn n <;> cases g.fn n <;> rfl)
  piMap_zero n X Y x := Subtype.ext (by
    dsimp only [gradedPiMap, gradedPi]
    cases x.1 <;> rfl)
  bdry := gradedBdry
  exact_at_Y n {X Y Z} {f g} ht := by
    constructor
    · intro x
      apply Subtype.ext
      have hfg := ht.1 n
      dsimp only [gradedPiMap, gradedPi]
      cases x.1 with
      | false => rfl
      | true => exact hfg
    · intro y hy0
      cases hy : y.1 with
      | false =>
        refine ⟨⟨false, fun h => by cases h⟩, Subtype.ext ?_⟩
        exact hy.symm
      | true =>
        have hgn : g.fn n = false := by
          have hval : (y.1 && g.fn n) = false := congrArg Subtype.val hy0
          rw [hy] at hval
          exact hval
        have hfn : f.fn n = true := by
          cases hf : f.fn n with
          | true => rfl
          | false =>
            have hg1 := ht.2.1 n (y.2 hy) hf
            rw [hgn] at hg1; cases hg1
        refine ⟨⟨true, fun _ => (f.valid n hfn).1⟩, Subtype.ext ?_⟩
        dsimp only [gradedPiMap]
        rw [hfn, hy]; rfl
  exact_at_Z n {X Y Z} {f g} ht := by
    constructor
    · intro y
      apply Subtype.ext
      dsimp only [gradedPiMap, gradedBdry, gradedPi]
      cases y.1 <;> cases g.fn (n + 1) <;> rfl
    · intro z hz0
      cases hz : z.1 with
      | false =>
        refine ⟨⟨false, fun h => by cases h⟩, Subtype.ext ?_⟩
        exact hz.symm
      | true =>
        have hgn : g.fn (n + 1) = true := by
          have hval : (z.1 && !g.fn (n + 1)) = false := congrArg Subtype.val hz0
          rw [hz] at hval
          cases hg : g.fn (n + 1) with
          | true => rfl
          | false => rw [hg] at hval; cases hval
        refine ⟨⟨true, fun _ => (g.valid (n + 1) hgn).1⟩, Subtype.ext ?_⟩
        dsimp only [gradedPiMap]
        rw [hgn, hz]; rfl
  exact_at_X n {X Y Z} {f g} ht := by
    constructor
    · intro z
      apply Subtype.ext
      dsimp only [gradedPiMap, gradedBdry, gradedPi]
      cases hz : z.1 with
      | false => rfl
      | true =>
        cases hg : g.fn (n + 1) with
        | true => rfl
        | false =>
          have hfn := (ht.2.2.1 n (z.2 hz) hg).2
          rw [hfn]; rfl
    · intro x hx0
      cases hx : x.1 with
      | false =>
        refine ⟨⟨false, fun h => by cases h⟩, Subtype.ext ?_⟩
        exact hx.symm
      | true =>
        have hfn : f.fn n = false := by
          have hval : (x.1 && f.fn n) = false := congrArg Subtype.val hx0
          rw [hx] at hval
          exact hval
        have hzg := ht.2.2.2.1 n (x.2 hx) hfn
        refine ⟨⟨true, fun _ => hzg.1⟩, Subtype.ext ?_⟩
        dsimp only [gradedBdry]
        rw [hzg.2, hx]; rfl
  pi0_epi {X Y Z} {f g} ht z := by
    cases hz : z.1 with
    | false =>
      refine ⟨⟨false, fun h => by cases h⟩, Subtype.ext ?_⟩
      exact hz.symm
    | true =>
      have hg0 : g.fn 0 = true := ht.2.2.2.2 (z.2 hz)
      refine ⟨⟨true, fun _ => (g.valid 0 hg0).1⟩, Subtype.ext ?_⟩
      dsimp only [gradedPiMap]
      rw [hg0, hz]; rfl

/-- Reduced homology of `ΩS²`: `𝔽₂` in every degree `n ≥ 1`, `0` in degree `0`. -/
def omegaS2Obj : GradedF2Obj := fun n => decide (n ≥ 1)

/-- Reduced homology of the contractible point `*`: `0` in all degrees. -/
def ptObj : GradedF2Obj := fun _ => false

/-- Reduced homology of `S²`: `𝔽₂` in degree `2`, `0` elsewhere. -/
def s2Obj : GradedF2Obj := fun n => decide (n = 2)

/-- Reduced homology of `ΣΩS²`: `𝔽₂` in every degree `n ≥ 2`, `0` in degrees `0, 1`. -/
def suspOmegaS2Obj : GradedF2Obj := fun n => decide (n ≥ 2)

/-- Zero map `ΩS² → *`. -/
def mapOmegaToPt : GradedF2Hom omegaS2Obj ptObj := GradedF2Stable.zeroHom omegaS2Obj ptObj

/-- Zero map `* → S²`. -/
def mapPtToS2 : GradedF2Hom ptObj s2Obj := GradedF2Stable.zeroHom ptObj s2Obj

/-- Zero map `* → ΣΩS²` (cofiber of `ΩS² → *`). -/
def mapPtToSusp : GradedF2Hom ptObj suspOmegaS2Obj := GradedF2Stable.zeroHom ptObj suspOmegaS2Obj

/-- Comparison map `q : ΣΩS² → S²` (identity in degree `2`, `0` elsewhere). -/
def mapSuspToS2 : GradedF2Hom suspOmegaS2Obj s2Obj where
  fn n := decide (n = 2)
  valid n hn := by
    have h2 : n = 2 := of_decide_eq_true hn
    subst h2
    exact ⟨rfl, rfl⟩

/-- Unstable model homotopy category on `GradedF2Obj` whose cofiber sequences are
`GradedF2Cofiber` and whose fiber sequences include both all cofiber sequences AND
the unstable loop-path fiber sequence `ΩS² → * → S²`. -/
def UnstableLoopModel : ModelHomotopyCat where
  Obj := GradedF2Obj
  Hom := GradedF2Hom
  id := GradedF2Stable.id
  comp := GradedF2Stable.comp
  zeroHom := GradedF2Stable.zeroHom
  IsCofiberSeq f g := GradedF2Cofiber f g
  IsFiberSeq {X Y Z} f g :=
    GradedF2Cofiber f g ∨
    (∃ (_ : X = omegaS2Obj) (_ : Y = ptObj) (_ : Z = s2Obj),
      (∀ n, f.fn n = false) ∧ (∀ n, g.fn n = false))
  fiber_cofib_factor {X Y Z} {f g} hfib := by
    cases hfib with
    | inl hcof =>
      refine ⟨Z, g, GradedF2Stable.id Z, hcof, ?_⟩
      cases g with
      | mk fn valid =>
        simp only [GradedF2Stable, GradedF2Hom.mk.injEq]
        funext n
        cases h : fn n with
        | false => rfl
        | true => exact (valid n h).2
    | inr hloop =>
      rcases hloop with ⟨rfl, rfl, rfl, hf0, hg0⟩
      refine ⟨suspOmegaS2Obj, mapPtToSusp, mapSuspToS2, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro n; simp [hf0 n]
        · intro n hpt; cases hpt
        · intro n hz _
          have hge : n + 1 ≥ 2 := of_decide_eq_true hz
          have hge1 : n ≥ 1 := Nat.le_of_succ_le_succ hge
          exact ⟨decide_eq_true hge1, hf0 n⟩
        · intro n hx _
          have hge1 : n ≥ 1 := of_decide_eq_true hx
          have hge2 : n + 1 ≥ 2 := Nat.succ_le_succ hge1
          exact ⟨decide_eq_true hge2, rfl⟩
        · intro hz; cases hz
      · cases g with
        | mk fn valid =>
          simp only [GradedF2Stable, mapPtToSusp, GradedF2Hom.mk.injEq]
          funext n
          exact (hg0 n).symm

/-- Stable model homotopy category on `GradedF2Obj` (fiber sequences = cofiber sequences). -/
def StableF2Model : ModelHomotopyCat where
  Obj := GradedF2Obj
  Hom := GradedF2Hom
  id := GradedF2Stable.id
  comp := GradedF2Stable.comp
  zeroHom := GradedF2Stable.zeroHom
  IsCofiberSeq f g := GradedF2Cofiber f g
  IsFiberSeq f g := GradedF2Cofiber f g
  fiber_cofib_factor {X Y Z} {f g} hcof := by
    refine ⟨Z, g, GradedF2Stable.id Z, hcof, ?_⟩
    cases g with
    | mk fn valid =>
      simp only [GradedF2Stable, GradedF2Hom.mk.injEq]
      funext n
      cases h : fn n with
      | false => rfl
      | true => exact (valid n h).2

/-- Left derived functor `H̃_*(-; 𝔽₂) : UnstableLoopModel → GradedF2Stable`. -/
def homologyLeftDerived : LeftDerivedFunctor UnstableLoopModel GradedF2Stable where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_cofiber h := h

/-- Identity left derived functor `StableF2Model → GradedF2Stable`. -/
def stableIdDerived : LeftDerivedFunctor StableF2Model GradedF2Stable where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_cofiber h := h

/--
Main theorem answering MathOverflow 292397:
1. **Cofiber sequences → full LES**: Any `LeftDerivedFunctor F : A → B` sends every cofiber
   sequence in `A` to a full long exact sequence in `π_*` on `B`.
2. **Stable domain → fiber sequences also yield full LES**: If `IsStableModel A`, then `F`
   sends every fiber sequence in `A` to a full long exact sequence in `π_*`.
3. **Unstable domain — Blakers–Massey truncated & full LES**: For any fiber sequence
   `X →[f] Y →[g] Z` in `A` with cofiber factorization `X →[f] Y →[p] Q`, `q : Q → Z`
   (`q ∘ p = g`):
   - if `π_n(F(q))` is an isomorphism for all `n < k`, then `F(X) → F(Y) → F(Z)` satisfies
     `HasTruncatedLES B (F.map f) (F.map g) k`;
   - if `π_n(F(q))` is an isomorphism for all `n`, then `HasFullLES B (F.map f) (F.map g)`.
4. **Constructive Five-Lemma converse**: If `F(X) → F(Y) → F(Z)` admits connecting maps
   `δ_n : π_{n+1}(F(Z)) → π_n(F(X))` compatible with the cofiber connecting maps
   (`δ_n ∘ π_{n+1}(F(q)) = ∂_n`) and making the fiber sequence exact at `X`, `Y`, `Z`, then
   `π_{n+1}(F(q))` is bijective for all `n ∈ ℕ`.
5. **Non-degenerate witnesses**:
   - Positive stable witness: `IsStableModel StableF2Model` and `stableIdDerived` sends
     every fiber sequence to a full LES.
   - Negative unstable witness (`ΩS² → * → S²`): `UnstableLoopModel.IsFiberSeq mapOmegaToPt mapPtToS2`,
     the comparison map `mapSuspToS2 : ΣΩS² → S²` is an isomorphism on `π_0, π_1, π_2`
     (so `HasTruncatedLES GradedF2Stable mapOmegaToPt mapPtToS2 3` holds), `π_3(mapSuspToS2)`
     is NOT an isomorphism, and **no** homomorphism `δ : π_3(S²) → π_2(ΩS²)` can make
     `π_3(S²) →[δ] π_2(ΩS²) →[π_2(mapOmegaToPt)] π_2(*)` exact!
-/
theorem main :
    (∀ (A : ModelHomotopyCat) (B : StableHomotopyCat) (F : LeftDerivedFunctor A B)
       {X Y Z : A.Obj} (f : A.Hom X Y) (g : A.Hom Y Z),
       A.IsCofiberSeq f g → HasFullLES B (F.map f) (F.map g)) ∧
    (∀ (A : ModelHomotopyCat) (B : StableHomotopyCat) (F : LeftDerivedFunctor A B),
       IsStableModel A →
       ∀ {X Y Z : A.Obj} (f : A.Hom X Y) (g : A.Hom Y Z),
         A.IsFiberSeq f g → HasFullLES B (F.map f) (F.map g)) ∧
    (∀ (A : ModelHomotopyCat) (B : StableHomotopyCat) (F : LeftDerivedFunctor A B)
       {X Y Z Q : A.Obj} (f : A.Hom X Y) (g : A.Hom Y Z)
       (p : A.Hom Y Q) (q : A.Hom Q Z) (k : Nat),
       A.IsCofiberSeq f p → A.comp q p = g →
       ((∀ n, n < k → IsAbIso (B.piMap n (F.map q))) →
         HasTruncatedLES B (F.map f) (F.map g) k) ∧
       ((∀ n, IsAbIso (B.piMap n (F.map q))) →
         HasFullLES B (F.map f) (F.map g))) ∧
    (∀ (A : ModelHomotopyCat) (B : StableHomotopyCat) (F : LeftDerivedFunctor A B)
       {X Y Z Q : A.Obj} (f : A.Hom X Y) (g : A.Hom Y Z)
       (p : A.Hom Y Q) (q : A.Hom Q Z) (hp : A.IsCofiberSeq f p),
       A.comp q p = g →
       ∀ (δ : ∀ n : Nat, AbHom (B.pi (n + 1) (F.obj Z)) (B.pi n (F.obj X))),
         (∀ n x, (δ n).toFun ((B.piMap (n + 1) (F.map q)).toFun x) =
                 (B.bdry n (F.map_cofiber hp)).toFun x) →
         (∀ n, IsExactAt (B.piMap n (F.map f)) (B.piMap n (F.map g))) →
         (∀ n, IsExactAt (B.piMap (n + 1) (F.map g)) (δ n)) →
         (∀ n, IsExactAt (δ n) (B.piMap n (F.map f))) →
         (∀ n, IsBijectiveAbHom (B.piMap (n + 1) (F.map q)))) ∧
    (IsStableModel StableF2Model ∧
     UnstableLoopModel.IsFiberSeq mapOmegaToPt mapPtToS2 ∧
     (∀ n, n < 3 → IsAbIso (GradedF2Stable.piMap n (homologyLeftDerived.map mapSuspToS2))) ∧
     HasTruncatedLES GradedF2Stable
       (homologyLeftDerived.map mapOmegaToPt) (homologyLeftDerived.map mapPtToS2) 3 ∧
     (¬ IsAbIso (GradedF2Stable.piMap 3 (homologyLeftDerived.map mapSuspToS2))) ∧
     (∀ δ : AbHom (GradedF2Stable.pi 3 s2Obj) (GradedF2Stable.pi 2 omegaS2Obj),
       ¬ IsExactAt δ (GradedF2Stable.piMap 2 (homologyLeftDerived.map mapOmegaToPt)))) := by
  sorry

end OMA.S_mo_292397
