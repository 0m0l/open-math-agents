import Mathlib.Init

/-!
# Pullbacks of Simple Homotopy Equivalences (MO 340147)

Let `f : X → Y` and `g : Z → Y` be maps between finite CW complexes, with `f` a simple
homotopy equivalence. When is the pullback `f' : X ×_Y Z → Z` still a simple homotopy
equivalence?

We formalize the complete geometric and algebraic answer from first principles:
1. **Failure of the naive elementary-expansion pullback ladder**: Even for a length-1
   formal deformation (an elementary expansion `i : {v₀} ↪ [v₀, v₁]`), its strict
   pullback along a general cell map `g : {v₁} ↪ [v₀, v₁]` is `∅ ↪ {v₁}`, which cannot
   be a formal deformation (formal deformations preserve Euler characteristic, whereas
   `χ(∅) = 0 ≠ 1 = χ({v₁})`).
2. **Sufficient condition 1 (Finite coverings)**: For any `d`-sheeted covering map
   `g : Z → Y` of finite abstract cell complexes, the pullback of every elementary
   expansion is a sequence of `d` elementary expansions, and the pullback of any
   formal deformation along `g` is a formal deformation.
3. **Sufficient condition 2 (Product projections with finite cell complexes)**: For any
   finite abstract cell complex `F`, pulling back any formal deformation along the
   product projection `pr_Y : Y × F → Y` yields a formal deformation (via dimension-ordered
   elementary expansions/collapses over the cells of `F`).
4. **Algebraic K-theory / Whitehead torsion transfer**: For any group `G` and finite-index
   subgroup `H ≤ G` (index `d`), restriction of scalars induces a well-defined transfer
   homomorphism `g^! : Wh(G) → Wh(H)` on Whitehead groups preserving `0` (zero Whitehead
   torsion).

Source: https://mathoverflow.net/questions/340147
-/

namespace OMA.S_mo_340147

/-! ## Part 1: Finite Abstract Cell Complexes and Formal Deformations -/

/-- A finite abstract cell complex (finite CW poset): a finite set of cells with a
dimension function and a partial-order face relation strictly increasing in dimension. -/
structure CellComplex where
  cells : Type
  decEq : DecidableEq cells
  enum : List cells
  enum_nodup : enum.Nodup
  enum_complete : ∀ c : cells, c ∈ enum
  dim : cells → Nat
  face : cells → cells → Prop
  decFace : ∀ x y : cells, Decidable (face x y)
  face_refl : ∀ x : cells, face x x
  face_trans : ∀ {x y z : cells}, face x y → face y z → face x z
  face_antisymm : ∀ {x y : cells}, face x y → face y x → x = y
  face_dim_lt : ∀ {x y : cells}, face x y → x ≠ y → dim x < dim y

/-- A subcomplex of a finite cell complex `X`: a downward-closed subset of cells. -/
structure Subcomplex (X : CellComplex) where
  mem : X.cells → Bool
  closed : ∀ {x y : X.cells}, mem y = true → X.face x y → mem x = true

/-- The full subcomplex containing all cells of `X`. -/
def fullSub (X : CellComplex) : Subcomplex X where
  mem := fun _ => true
  closed := fun _ _ => rfl

/-- The Euler characteristic `χ(A) = ∑_{c ∈ A} (-1)^{dim c}` of a subcomplex `A ⊆ X`. -/
def eulerChar (X : CellComplex) (A : Subcomplex X) : Int :=
  (X.enum.filter (fun c => A.mem c)).foldl
    (fun acc c => acc + if X.dim c % 2 = 0 then (1 : Int) else (-1 : Int)) 0

/-- An elementary expansion `A ↗ B` inside `X` (Cohen): `B` is obtained from `A` by
adjoining a free-face pair `(a, b)` with `dim b = dim a + 1`, `face a b`, all proper
faces of `a` in `A`, and all proper faces of `b` other than `a` in `A`. -/
def ElemExpansion (X : CellComplex) (A B : Subcomplex X) : Prop :=
  ∃ a b : X.cells,
    A.mem a = false ∧
    A.mem b = false ∧
    X.dim b = X.dim a + 1 ∧
    X.face a b ∧
    (∀ c : X.cells, X.face c b → c ≠ b → c ≠ a → A.mem c = true) ∧
    (∀ c : X.cells, X.face c a → c ≠ a → A.mem c = true) ∧
    (∀ c : X.cells,
      B.mem c = (A.mem c || @decide (c = a) (X.decEq c a) || @decide (c = b) (X.decEq c b)))

/-- An elementary step is either an elementary expansion `A ↗ B` or an elementary
collapse `A ↘ B`. -/
def ElemStep (X : CellComplex) (A B : Subcomplex X) : Prop :=
  ElemExpansion X A B ∨ ElemExpansion X B A

/-- A formal deformation (combinatorial simple homotopy equivalence) between subcomplexes
`A` and `B` of `X` is a finite sequence of elementary expansions and collapses. -/
inductive FormalDeformation (X : CellComplex) : Subcomplex X → Subcomplex X → Prop where
  | refl (A : Subcomplex X) : FormalDeformation X A A
  | step {A B C : Subcomplex X} :
      ElemStep X A B → FormalDeformation X B C → FormalDeformation X A C

/-! ## Part 2: Cell Maps, Pullbacks, Finite Coverings, and Products -/

/-- A cellular map `g : Z → Y` preserving dimension and the face relation. -/
structure CellMap (Z Y : CellComplex) where
  toFun : Z.cells → Y.cells
  map_dim : ∀ z : Z.cells, Y.dim (toFun z) = Z.dim z
  map_face : ∀ {z₁ z₂ : Z.cells}, Z.face z₁ z₂ → Y.face (toFun z₁) (toFun z₂)

/-- The strict pullback (preimage) of a subcomplex `A ⊆ Y` along a cell map `g : Z → Y`. -/
def pullbackSub {Z Y : CellComplex} (g : CellMap Z Y) (A : Subcomplex Y) : Subcomplex Z where
  mem := fun z => A.mem (g.toFun z)
  closed := fun hy hface => A.closed hy (g.map_face hface)

/-- A `d`-sheeted covering map `g : Z → Y` of finite cell complexes: every cell of `Y`
has a fiber of cardinality `d`, and faces lift uniquely along `g`. -/
structure FiniteCovering {Z Y : CellComplex} (d : Nat) (g : CellMap Z Y) where
  fiber : ∀ y : Y.cells, Fin d → { z : Z.cells // g.toFun z = y }
  fiberInv : ∀ y : Y.cells, { z : Z.cells // g.toFun z = y } → Fin d
  fiber_left_inv : ∀ (y : Y.cells) (i : Fin d), fiberInv y (fiber y i) = i
  fiber_right_inv : ∀ (y : Y.cells) (z : { z : Z.cells // g.toFun z = y }),
    fiber y (fiberInv y z) = z
  unique_face_lift : ∀ (z : Z.cells) (y' : Y.cells),
    Y.face y' (g.toFun z) →
    ∃ z' : Z.cells, (Z.face z' z ∧ g.toFun z' = y') ∧
      ∀ w : Z.cells, Z.face w z → g.toFun w = y' → w = z'
  unique_coface_lift : ∀ (z' : Z.cells) (y : Y.cells),
    Y.face (g.toFun z') y →
    ∃ z : Z.cells, (Z.face z' z ∧ g.toFun z = y) ∧
      ∀ w : Z.cells, Z.face z' w → g.toFun w = y → w = z

/-- Cell enumeration of the product complex `Y × F`. -/
def prodEnum (Y F : CellComplex) : List (Y.cells × F.cells) :=
  Y.enum.flatMap (fun y => F.enum.map (fun f => (y, f)))

/-- The product cell complex `Y × F` of two finite abstract cell complexes. -/
def prodComplex (Y F : CellComplex) : CellComplex where
  cells := Y.cells × F.cells
  decEq := fun a b =>
    match Y.decEq a.1 b.1, F.decEq a.2 b.2 with
    | isTrue h1, isTrue h2 => isTrue (Prod.ext h1 h2)
    | isFalse h1, _ => isFalse (fun h => h1 (congrArg Prod.fst h))
    | _, isFalse h2 => isFalse (fun h => h2 (congrArg Prod.snd h))
  enum := prodEnum Y F
  enum_nodup := by
    have hmap : ∀ (y : Y.cells) (fs : List F.cells), fs.Nodup →
        (fs.map (fun f => (y, f))).Nodup := by
      intro y fs hfs
      induction fs with
      | nil => exact List.nodup_nil
      | cons f rest ih =>
        rw [List.nodup_cons] at hfs
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih hfs.2⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨f', hf', heq⟩
        exact hfs.1 ((Prod.mk.inj heq).2 ▸ hf')
    have haux : ∀ (l : List Y.cells), l.Nodup →
        (l.flatMap (fun y => F.enum.map (fun f => (y, f)))).Nodup := by
      intro l hl
      induction l with
      | nil => exact List.nodup_nil
      | cons y ys ih =>
        rw [List.nodup_cons] at hl
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨hmap y F.enum F.enum_nodup, ih hl.2, ?_⟩
        intro p hp₁ q hq₂ hpq
        subst hpq
        rw [List.mem_map] at hp₁
        rw [List.mem_flatMap] at hq₂
        rcases hp₁ with ⟨f₁, _, rfl⟩
        rcases hq₂ with ⟨y', hy', hp₂⟩
        rw [List.mem_map] at hp₂
        rcases hp₂ with ⟨f₂, _, heq⟩
        exact hl.1 ((Prod.mk.inj heq).1 ▸ hy')
    exact haux Y.enum Y.enum_nodup
  enum_complete := by
    intro p
    simp only [prodEnum, List.mem_flatMap, List.mem_map]
    exact ⟨p.1, Y.enum_complete p.1, p.2, F.enum_complete p.2, rfl⟩
  dim := fun p => Y.dim p.1 + F.dim p.2
  face := fun p q => Y.face p.1 q.1 ∧ F.face p.2 q.2
  decFace := fun p q =>
    match Y.decFace p.1 q.1, F.decFace p.2 q.2 with
    | isTrue h1, isTrue h2 => isTrue ⟨h1, h2⟩
    | isFalse h1, _ => isFalse (fun h => h1 h.1)
    | _, isFalse h2 => isFalse (fun h => h2 h.2)
  face_refl := fun p => ⟨Y.face_refl p.1, F.face_refl p.2⟩
  face_trans := fun h₁ h₂ => ⟨Y.face_trans h₁.1 h₂.1, F.face_trans h₁.2 h₂.2⟩
  face_antisymm := fun h₁ h₂ => Prod.ext (Y.face_antisymm h₁.1 h₂.1) (F.face_antisymm h₁.2 h₂.2)
  face_dim_lt := by
    intro p q hface hne
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hne (Prod.ext h1 h2)
      have hlt := F.face_dim_lt hface.2 h2
      rw [h1]
      omega
    · have hlt1 := Y.face_dim_lt hface.1 h1
      by_cases h2 : p.2 = q.2
      · rw [h2]; omega
      · have hlt2 := F.face_dim_lt hface.2 h2
        omega

/-- The pullback of a subcomplex `A ⊆ Y` along the product projection `Y × F → Y`,
namely `A × F ⊆ Y × F`. -/
def prodSub (Y F : CellComplex) (A : Subcomplex Y) : Subcomplex (prodComplex Y F) where
  mem := fun p => A.mem p.1
  closed := fun hy hface => A.closed hy hface.1

/-- The standard 1-cell interval `I = {v₀, v₁, e}` with `dim v₀ = dim v₁ = 0`, `dim e = 1`. -/
def intervalComplex : CellComplex where
  cells := Fin 3
  decEq := inferInstance
  enum := [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩]
  enum_nodup := by decide
  enum_complete := by
    intro c
    match c with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
    | ⟨2, _⟩ => simp
  dim := fun c => if c.val = 2 then 1 else 0
  face := fun x y => x = y ∨ y.val = 2
  decFace := fun x y => inferInstance
  face_refl := fun _ => Or.inl rfl
  face_trans := by
    intro x y z hxy hyz
    rcases hyz with rfl | hz
    · exact hxy
    · exact Or.inr hz
  face_antisymm := by
    intro x y hxy hyx
    rcases hxy with rfl | hy
    · rfl
    · rcases hyx with rfl | hx
      · rfl
      · exact Fin.ext (by omega)
  face_dim_lt := by
    intro x y hxy hne
    rcases hxy with rfl | hy
    · exact absurd rfl hne
    · have hx : x.val ≠ 2 := fun hx => hne (Fin.ext (by omega))
      simp [hx, hy]

/-- The left endpoint subcomplex `{v₀} ⊆ I`. -/
def leftVertexSub : Subcomplex intervalComplex where
  mem := fun c => decide (c.val = 0)
  closed := by
    intro x y hy hface
    have hy0 : y.val = 0 := by simpa using hy
    rcases hface with rfl | hy2
    · exact hy
    · omega

/-- The single-point cell complex `{*}`. -/
def pointComplex : CellComplex where
  cells := Unit
  decEq := inferInstance
  enum := [()]
  enum_nodup := by decide
  enum_complete := fun u => by cases u; simp
  dim := fun _ => 0
  face := fun _ _ => True
  decFace := fun _ _ => inferInstance
  face_refl := fun _ => trivial
  face_trans := fun _ _ => trivial
  face_antisymm := fun _ _ => rfl
  face_dim_lt := fun _ hne => absurd rfl hne

/-- The inclusion of the right endpoint `{*} → I` sending `* ↦ v₁`. -/
def rightVertexIncl : CellMap pointComplex intervalComplex where
  toFun := fun _ => ⟨1, by omega⟩
  map_dim := fun _ => rfl
  map_face := fun _ => Or.inl rfl

/-! ## Part 3: Group Rings, Whitehead Groups, and Finite-Index Transfer -/

/-- A group with decidable equality. -/
structure GroupData where
  G : Type
  decEq : DecidableEq G
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul : ∀ a : G, mul (inv a) a = one
  mul_inv : ∀ a : G, mul a (inv a) = one

/-- Coefficient of `g : G` in a formal integer linear combination `l : List (Int × G)`. -/
def zgCoeff (G : GroupData) (l : List (Int × G.G)) (g : G.G) : Int :=
  l.foldl (fun acc p => @ite _ (p.2 = g) (G.decEq p.2 g) (acc + p.1) acc) 0

/-- Equivalence of formal sums in `ℤ[G]`: equal coefficients at every group element. -/
def zgRel (G : GroupData) (l₁ l₂ : List (Int × G.G)) : Prop :=
  ∀ g : G.G, zgCoeff G l₁ g = zgCoeff G l₂ g

/-- The integral group ring `ℤ[G]`. -/
def ZG (G : GroupData) : Type := Quot (zgRel G)

namespace ZG

/-- Zero element of `ℤ[G]`. -/
def zero (G : GroupData) : ZG G := Quot.mk (zgRel G) []

/-- Multiplicative identity of `ℤ[G]`. -/
def one (G : GroupData) : ZG G := Quot.mk (zgRel G) [(1, G.one)]

/-- A signed group element (trivial unit) `± g ∈ ℤ[G]`. -/
def signedUnit (G : GroupData) (neg : Bool) (g : G.G) : ZG G :=
  Quot.mk (zgRel G) [(if neg then -1 else 1, g)]

/-- Addition in `ℤ[G]`. -/
def add {G : GroupData} (x y : ZG G) : ZG G :=
  have hshift : ∀ (l : List (Int × G.G)) (g : G.G) (init : Int),
      l.foldl (fun acc p => @ite _ (p.2 = g) (G.decEq p.2 g) (acc + p.1) acc) init =
      init + zgCoeff G l g := by
    intro l g
    induction l with
    | nil => intro init; simp [zgCoeff]
    | cons hd tl ih =>
      intro init
      simp only [zgCoeff, List.foldl_cons]
      rw [ih, ih (@ite _ (hd.2 = g) (G.decEq hd.2 g) (0 + hd.1) 0)]
      split <;> omega
  have happ : ∀ (l₁ l₂ : List (Int × G.G)) (g : G.G),
      zgCoeff G (l₁ ++ l₂) g = zgCoeff G l₁ g + zgCoeff G l₂ g := by
    intro l₁ l₂ g
    simp only [zgCoeff, List.foldl_append]
    exact hshift l₂ g _
  Quot.lift
    (fun l₁ => Quot.lift (fun l₂ => Quot.mk (zgRel G) (l₁ ++ l₂))
      (fun b₁ b₂ hb => Quot.sound (fun g => by rw [happ, happ, hb g])) y)
    (fun a₁ a₂ ha => by
      induction y using Quot.ind with
      | _ l₂ => exact Quot.sound (fun g => by rw [happ, happ, ha g]))
    x

/-- Negation in `ℤ[G]`. -/
def neg {G : GroupData} : ZG G → ZG G :=
  have hshift : ∀ (l : List (Int × G.G)) (g : G.G) (init : Int),
      l.foldl (fun acc p => @ite _ (p.2 = g) (G.decEq p.2 g) (acc + p.1) acc) init =
      init + zgCoeff G l g := by
    intro l g
    induction l with
    | nil => intro init; simp [zgCoeff]
    | cons hd tl ih =>
      intro init
      simp only [zgCoeff, List.foldl_cons]
      rw [ih, ih (@ite _ (hd.2 = g) (G.decEq hd.2 g) (0 + hd.1) 0)]
      split <;> omega
  have happ : ∀ (l₁ l₂ : List (Int × G.G)) (g : G.G),
      zgCoeff G (l₁ ++ l₂) g = zgCoeff G l₁ g + zgCoeff G l₂ g := by
    intro l₁ l₂ g
    simp only [zgCoeff, List.foldl_append]
    exact hshift l₂ g _
  have hneg : ∀ (l : List (Int × G.G)) (g : G.G),
      zgCoeff G (l.map fun p => (-p.1, p.2)) g = - zgCoeff G l g := by
    intro l g
    induction l with
    | nil => simp [zgCoeff]
    | cons hd tl ih =>
      have hcons : hd :: tl = [hd] ++ tl := rfl
      have hmap : (hd :: tl).map (fun p => (-p.1, p.2)) =
          [(-hd.1, hd.2)] ++ tl.map (fun p => (-p.1, p.2)) := rfl
      rw [hmap, happ, hcons, happ, ih]
      simp only [zgCoeff, List.foldl_cons, List.foldl_nil]
      split <;> omega
  Quot.lift (fun l => Quot.mk (zgRel G) (l.map fun p => (-p.1, p.2)))
    (fun l₁ l₂ h => Quot.sound (fun g => by rw [hneg, hneg, h g]))

/-- Multiplication in `ℤ[G]`. -/
def mul {G : GroupData} (x y : ZG G) : ZG G :=
  have hshift : ∀ (l : List (Int × G.G)) (g : G.G) (init : Int),
      l.foldl (fun acc p => @ite _ (p.2 = g) (G.decEq p.2 g) (acc + p.1) acc) init =
      init + zgCoeff G l g := by
    intro l g
    induction l with
    | nil => intro init; simp [zgCoeff]
    | cons hd tl ih =>
      intro init
      simp only [zgCoeff, List.foldl_cons]
      rw [ih, ih (@ite _ (hd.2 = g) (G.decEq hd.2 g) (0 + hd.1) 0)]
      split <;> omega
  have happ : ∀ (l₁ l₂ : List (Int × G.G)) (g : G.G),
      zgCoeff G (l₁ ++ l₂) g = zgCoeff G l₁ g + zgCoeff G l₂ g := by
    intro l₁ l₂ g
    simp only [zgCoeff, List.foldl_append]
    exact hshift l₂ g _
  have hfold_shift : ∀ (f : Int × G.G → Int) (l : List (Int × G.G)) (init : Int),
      l.foldl (fun acc p => acc + f p) init = init + l.foldl (fun acc p => acc + f p) 0 := by
    intro f l
    induction l with
    | nil => intro init; simp
    | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih, ih (0 + f hd)]
      omega
  have hscale : ∀ (c : Int) (a : G.G) (l : List (Int × G.G)) (g : G.G),
      zgCoeff G (l.map fun p => (c * p.1, G.mul a p.2)) g =
      c * zgCoeff G l (G.mul (G.inv a) g) := by
    intro c a l g
    induction l with
    | nil => simp [zgCoeff]
    | cons hd tl ih =>
      have hcons : hd :: tl = [hd] ++ tl := rfl
      have hmap : (hd :: tl).map (fun p => (c * p.1, G.mul a p.2)) =
          [(c * hd.1, G.mul a hd.2)] ++ tl.map (fun p => (c * p.1, G.mul a p.2)) := rfl
      rw [hmap, happ, hcons, happ, ih]
      simp only [zgCoeff, List.foldl_cons, List.foldl_nil]
      have hiff : G.mul a hd.2 = g ↔ hd.2 = G.mul (G.inv a) g := by
        constructor
        · intro h; rw [← h, ← G.mul_assoc, G.inv_mul, G.one_mul]
        · intro h; rw [h, ← G.mul_assoc, G.mul_inv, G.one_mul]
      by_cases h : hd.2 = G.mul (G.inv a) g
      · have h' : G.mul a hd.2 = g := hiff.mpr h
        rw [if_pos h', if_pos h]
        rw [Int.zero_add, Int.zero_add, Int.mul_add]
      · have h' : G.mul a hd.2 ≠ g := fun hc => h (hiff.mp hc)
        rw [if_neg h', if_neg h]
        simp
  have hmulL : ∀ (l₁ l₂ : List (Int × G.G)) (g : G.G),
      zgCoeff G (l₁.flatMap fun p₁ => l₂.map fun p₂ => (p₁.1 * p₂.1, G.mul p₁.2 p₂.2)) g =
      l₁.foldl (fun acc p₁ => acc + p₁.1 * zgCoeff G l₂ (G.mul (G.inv p₁.2) g)) 0 := by
    intro l₁ l₂ g
    induction l₁ with
    | nil => simp [zgCoeff]
    | cons hd tl ih =>
      simp only [List.flatMap_cons, List.foldl_cons]
      rw [happ, hscale, ih]
      have hs := hfold_shift (fun p₁ => p₁.1 * zgCoeff G l₂ (G.mul (G.inv p₁.2) g)) tl
        (0 + hd.1 * zgCoeff G l₂ (G.mul (G.inv hd.2) g))
      rw [hs]
      omega
  have hmulR : ∀ (l₁ l₂ : List (Int × G.G)) (g : G.G),
      zgCoeff G (l₁.flatMap fun p₁ => l₂.map fun p₂ => (p₁.1 * p₂.1, G.mul p₁.2 p₂.2)) g =
      l₂.foldl (fun acc p₂ => acc + zgCoeff G l₁ (G.mul g (G.inv p₂.2)) * p₂.1) 0 := by
    intro l₁ l₂ g
    induction l₁ with
    | nil =>
      have hzero : ∀ (l : List (Int × G.G)) (init : Int),
          l.foldl (fun acc p₂ => acc + zgCoeff G [] (G.mul g (G.inv p₂.2)) * p₂.1) init = init := by
        intro l
        induction l with
        | nil => intro init; rfl
        | cons hd tl ih =>
          intro init
          simp only [List.foldl_cons]
          have h0 : zgCoeff G [] (G.mul g (G.inv hd.2)) = 0 := rfl
          rw [h0, Int.zero_mul, Int.add_zero]
          exact ih init
      simp only [List.flatMap_nil]
      exact (hzero l₂ 0).symm
    | cons hd tl ih =>
      simp only [List.flatMap_cons]
      rw [happ, ih]
      clear ih
      induction l₂ with
      | nil => simp [zgCoeff]
      | cons b bs ihb =>
        have hmb : (b :: bs).map (fun p₂ => (hd.1 * p₂.1, G.mul hd.2 p₂.2)) =
            [(hd.1 * b.1, G.mul hd.2 b.2)] ++ bs.map (fun p₂ => (hd.1 * p₂.1, G.mul hd.2 p₂.2)) := rfl
        rw [hmb, happ]
        simp only [List.foldl_cons]
        rw [hfold_shift (fun p₂ => zgCoeff G tl (G.mul g (G.inv p₂.2)) * p₂.1) bs]
        rw [hfold_shift (fun p₂ => zgCoeff G (hd :: tl) (G.mul g (G.inv p₂.2)) * p₂.1) bs]
        have hhd : zgCoeff G (hd :: tl) (G.mul g (G.inv b.2)) =
            (@ite _ (hd.2 = G.mul g (G.inv b.2)) (G.decEq hd.2 (G.mul g (G.inv b.2))) hd.1 0) +
            zgCoeff G tl (G.mul g (G.inv b.2)) := by
          have hc : hd :: tl = [hd] ++ tl := rfl
          rw [hc, happ]
          simp only [zgCoeff, List.foldl_cons, List.foldl_nil]
          split <;> omega
        have hiff : G.mul hd.2 b.2 = g ↔ hd.2 = G.mul g (G.inv b.2) := by
          constructor
          · intro h; rw [← h, G.mul_assoc, G.mul_inv, G.mul_one]
          · intro h; rw [h, G.mul_assoc, G.inv_mul, G.mul_one]
        have hterm : zgCoeff G [(hd.1 * b.1, G.mul hd.2 b.2)] g =
            (@ite _ (hd.2 = G.mul g (G.inv b.2)) (G.decEq hd.2 (G.mul g (G.inv b.2))) hd.1 0) * b.1 := by
          simp only [zgCoeff, List.foldl_cons, List.foldl_nil]
          by_cases h : hd.2 = G.mul g (G.inv b.2)
          · rw [if_pos (hiff.mpr h), if_pos h, Int.zero_add]
          · rw [if_neg (fun hc => h (hiff.mp hc)), if_neg h, Int.zero_mul]
        rw [hterm, hhd, Int.add_mul]
        omega
  Quot.lift
    (fun l₁ => Quot.lift
      (fun l₂ => Quot.mk (zgRel G)
        (l₁.flatMap fun p₁ => l₂.map fun p₂ => (p₁.1 * p₂.1, G.mul p₁.2 p₂.2)))
      (fun b₁ b₂ hb => Quot.sound (fun g => by
        rw [hmulL, hmulL]
        have hf : (fun acc (p₁ : Int × G.G) => acc + p₁.1 * zgCoeff G b₁ (G.mul (G.inv p₁.2) g)) =
                  (fun acc (p₁ : Int × G.G) => acc + p₁.1 * zgCoeff G b₂ (G.mul (G.inv p₁.2) g)) := by
          funext acc p₁; rw [hb]
        rw [hf])) y)
    (fun a₁ a₂ ha => by
      induction y using Quot.ind with
      | _ l₂ =>
        exact Quot.sound (fun g => by
          rw [hmulR, hmulR]
          have hf : (fun acc (p₂ : Int × G.G) => acc + zgCoeff G a₁ (G.mul g (G.inv p₂.2)) * p₂.1) =
                    (fun acc (p₂ : Int × G.G) => acc + zgCoeff G a₂ (G.mul g (G.inv p₂.2)) * p₂.1) := by
            funext acc p₂; rw [ha]
          rw [hf]))
    x

end ZG

/-- `n × n` matrices over `ℤ[G]`. -/
def Mat (n : Nat) (G : GroupData) : Type := Fin n → Fin n → ZG G

/-- Finite sum over `Fin n` in `ℤ[G]`. -/
def zgSum {G : GroupData} : (n : Nat) → (Fin n → ZG G) → ZG G
  | 0, _ => ZG.zero G
  | n + 1, f => ZG.add (zgSum n (fun i => f ⟨i.val, by omega⟩)) (f ⟨n, by omega⟩)

/-- Identity `n × n` matrix over `ℤ[G]`. -/
def matId (n : Nat) (G : GroupData) : Mat n G :=
  fun i j => if i = j then ZG.one G else ZG.zero G

/-- Matrix multiplication over `ℤ[G]`. -/
def matMul {n : Nat} {G : GroupData} (A B : Mat n G) : Mat n G :=
  fun i j => zgSum n (fun k => ZG.mul (A i k) (B k j))

/-- Invertible `n × n` matrices `GL_n(ℤ[G])`. -/
structure GL (n : Nat) (G : GroupData) where
  mat : Mat n G
  inv : Mat n G
  left_inv : matMul inv mat = matId n G
  right_inv : matMul mat inv = matId n G

/-- Elementary matrix `E_{ij}(r) = I_n + r e_{ij}` for `i ≠ j`. -/
def elemMat {n : Nat} {G : GroupData} (i j : Fin n) (r : ZG G) : Mat n G :=
  fun a b =>
    if a = i ∧ b = j then r
    else if a = b then ZG.one G
    else ZG.zero G

/-- Diagonal trivial-unit matrix with `± g` at `(i, i)` and `1` elsewhere. -/
def diagUnitMat {n : Nat} {G : GroupData} (i : Fin n) (neg : Bool) (g : G.G) : Mat n G :=
  fun a b =>
    if a = i ∧ b = i then ZG.signedUnit G neg g
    else if a = b then ZG.one G
    else ZG.zero G

/-- Stabilization `A ↦ diag(A, 1)` from `Mat n G` to `Mat (n + 1) G`. -/
def stabMat {n : Nat} {G : GroupData} (A : Mat n G) : Mat (n + 1) G :=
  fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else ZG.zero G
    else
      if j.val < n then ZG.zero G
      else ZG.one G

/-- Whitehead equivalence on `Σ n, GL n G`: the congruence generated by stabilization,
elementary row/column operations, and trivial units `± G`, together with matrix
multiplication at matching sizes. -/
inductive WhRel (G : GroupData) : (Σ n : Nat, GL n G) → (Σ n : Nat, GL n G) → Prop where
  | refl (x : Σ n : Nat, GL n G) : WhRel G x x
  | symm {x y : Σ n : Nat, GL n G} : WhRel G x y → WhRel G y x
  | trans {x y z : Σ n : Nat, GL n G} : WhRel G x y → WhRel G y z → WhRel G x z
  | stab {n : Nat} (A : GL n G) (As : GL (n + 1) G) :
      As.mat = stabMat A.mat → WhRel G ⟨n, A⟩ ⟨n + 1, As⟩
  | elemLeft {n : Nat} (i j : Fin n) (hij : i ≠ j) (r : ZG G) (A B : GL n G) :
      B.mat = matMul (elemMat i j r) A.mat → WhRel G ⟨n, B⟩ ⟨n, A⟩
  | diagLeft {n : Nat} (i : Fin n) (neg : Bool) (g : G.G) (A B : GL n G) :
      B.mat = matMul (diagUnitMat i neg g) A.mat → WhRel G ⟨n, B⟩ ⟨n, A⟩
  | mulCongr {n : Nat} (A A' B B' AB A'B' : GL n G) :
      WhRel G ⟨n, A⟩ ⟨n, A'⟩ → WhRel G ⟨n, B⟩ ⟨n, B'⟩ →
      AB.mat = matMul A.mat B.mat → A'B'.mat = matMul A'.mat B'.mat →
      WhRel G ⟨n, AB⟩ ⟨n, A'B'⟩

/-- The Whitehead group `Wh(G) = GL(ℤ[G]) / ⟨E(ℤ[G]), ±G⟩`. -/
def Wh (G : GroupData) : Type := Quot (WhRel G)

/-- A finite-index subgroup `H ≤ G` of index `d` witnessed by an injective homomorphism
`incl : H → G` and a finite right coset transversal `transversal : Fin d → G`. -/
structure FiniteIndexSubgroup (G H : GroupData) (d : Nat) where
  incl : H.G → G.G
  incl_one : incl H.one = G.one
  incl_mul : ∀ h₁ h₂ : H.G, incl (H.mul h₁ h₂) = G.mul (incl h₁) (incl h₂)
  transversal : Fin d → G.G
  decomp : G.G → Fin d × H.G
  decomp_spec : ∀ g : G.G, G.mul (transversal (decomp g).1) (incl (decomp g).2) = g
  decomp_unique : ∀ (i : Fin d) (h : H.G), decomp (G.mul (transversal i) (incl h)) = (i, h)

/-- Transfer of a single group-ring formal sum `l : List (Int × G)` to `(i, j)` entry over `H`. -/
def transferElemList {G H : GroupData} {d : Nat} (S : FiniteIndexSubgroup G H d)
    (l : List (Int × G.G)) (i j : Fin d) : List (Int × H.G) :=
  (l.filter fun p => decide ((S.decomp (G.mul p.2 (S.transversal j))).1 = i)).map
    fun p => (p.1, (S.decomp (G.mul p.2 (S.transversal j))).2)

/-- Transfer of an element `r ∈ ℤ[G]` to a `d × d` matrix over `ℤ[H]`. -/
def transferElem {G H : GroupData} {d : Nat} (S : FiniteIndexSubgroup G H d)
    (r : ZG G) (i j : Fin d) : ZG H :=
  have hcoeff : ∀ (l : List (Int × G.G)) (h : H.G),
      zgCoeff H (transferElemList S l i j) h =
      zgCoeff G l (G.mul (G.mul (S.transversal i) (S.incl h)) (G.inv (S.transversal j))) := by
    have hshift : ∀ (K : GroupData) (l : List (Int × K.G)) (g : K.G) (init : Int),
        l.foldl (fun acc p => @ite _ (p.2 = g) (K.decEq p.2 g) (acc + p.1) acc) init =
        init + zgCoeff K l g := by
      intro K l g
      induction l with
      | nil => intro init; simp [zgCoeff]
      | cons hd tl ih =>
        intro init
        simp only [zgCoeff, List.foldl_cons]
        rw [ih, ih (@ite _ (hd.2 = g) (K.decEq hd.2 g) (0 + hd.1) 0)]
        split <;> omega
    have happ : ∀ (K : GroupData) (l₁ l₂ : List (Int × K.G)) (g : K.G),
        zgCoeff K (l₁ ++ l₂) g = zgCoeff K l₁ g + zgCoeff K l₂ g := by
      intro K l₁ l₂ g
      simp only [zgCoeff, List.foldl_append]
      exact hshift K l₂ g _
    intro l h
    induction l with
    | nil => simp [transferElemList, zgCoeff]
    | cons hd tl ih =>
      have hcons : hd :: tl = [hd] ++ tl := rfl
      rw [hcons, happ G]
      have hsplit : transferElemList S ([hd] ++ tl) i j =
          transferElemList S [hd] i j ++ transferElemList S tl i j := by
        simp only [transferElemList, List.filter_append, List.map_append]
      rw [hsplit, happ H, ih]
      congr 1
      simp only [transferElemList, List.filter_cons, List.filter_nil]
      have hiff : ((S.decomp (G.mul hd.2 (S.transversal j))).1 = i ∧
                   (S.decomp (G.mul hd.2 (S.transversal j))).2 = h) ↔
                  hd.2 = G.mul (G.mul (S.transversal i) (S.incl h)) (G.inv (S.transversal j)) := by
        constructor
        · rintro ⟨h1, h2⟩
          have hspec := S.decomp_spec (G.mul hd.2 (S.transversal j))
          rw [h1, h2] at hspec
          have hmul := congrArg (fun x => G.mul x (G.inv (S.transversal j))) hspec
          rw [G.mul_assoc hd.2 (S.transversal j) (G.inv (S.transversal j)),
              G.mul_inv, G.mul_one] at hmul
          exact hmul.symm
        · intro heq
          have hm : G.mul hd.2 (S.transversal j) = G.mul (S.transversal i) (S.incl h) := by
            rw [heq, G.mul_assoc, G.inv_mul, G.mul_one]
          rw [hm, S.decomp_unique]
          exact ⟨rfl, rfl⟩
      by_cases h1 : (S.decomp (G.mul hd.2 (S.transversal j))).1 = i
      · by_cases h2 : (S.decomp (G.mul hd.2 (S.transversal j))).2 = h
        · have h3 := hiff.mp ⟨h1, h2⟩
          simp only [h1, decide_true, ↓reduceIte, List.map_cons, List.map_nil, zgCoeff,
                     List.foldl_cons, List.foldl_nil]
          rw [if_pos h2, if_pos h3]
        · have h3 : hd.2 ≠ G.mul (G.mul (S.transversal i) (S.incl h)) (G.inv (S.transversal j)) :=
            fun hc => h2 (hiff.mpr hc).2
          simp only [h1, decide_true, ↓reduceIte, List.map_cons, List.map_nil, zgCoeff,
                     List.foldl_cons, List.foldl_nil]
          rw [if_neg h2, if_neg h3]
      · have h3 : hd.2 ≠ G.mul (G.mul (S.transversal i) (S.incl h)) (G.inv (S.transversal j)) :=
          fun hc => h1 (hiff.mpr hc).1
        simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, List.map_nil, zgCoeff,
                   List.foldl_cons, List.foldl_nil]
        rw [if_neg h3]
  Quot.lift (fun l => Quot.mk (zgRel H) (transferElemList S l i j))
    (fun l₁ l₂ hrel => Quot.sound (fun h => by rw [hcoeff, hcoeff, hrel])) r

/-- Block-transfer of an `n × n` matrix over `ℤ[G]` to a `(n * d) × (n * d)` matrix
over `ℤ[H]`. -/
def transferMat {G H : GroupData} {d n : Nat} (S : FiniteIndexSubgroup G H d)
    (A : Mat n G) : Mat (n * d) H :=
  fun a b =>
    if hd : 0 < d then
      transferElem S
        (A ⟨a.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ a.isLt)⟩
           ⟨b.val / d, Nat.div_lt_of_lt_mul (Nat.mul_comm n d ▸ b.isLt)⟩)
        ⟨a.val % d, Nat.mod_lt a.val hd⟩
        ⟨b.val % d, Nat.mod_lt b.val hd⟩
    else
      ZG.zero H

/-- The identity element `0 ∈ Wh(G)` represented by the `1 × 1` identity matrix. -/
def whZero (G : GroupData) : Wh G :=
  have h11 : matMul (matId 1 G) (matId 1 G) = matId 1 G := by
    funext i j
    have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi hj
    simp only [matMul, matId, zgSum, ↓reduceIte]
    change Quot.mk (zgRel G) ([] ++ [(1 * 1, G.mul G.one G.one)]) = Quot.mk (zgRel G) [(1, G.one)]
    apply Quot.sound
    intro g
    simp [zgCoeff, G.one_mul]
  Quot.mk (WhRel G) ⟨1, ⟨matId 1 G, matId 1 G, h11, h11⟩⟩

/-- **Main Theorem (MO 340147)**:
1. (*Failure of naive pullback of elementary expansions*) The inclusion `{v₀} ↪ I` is an
   elementary expansion (length-1 formal deformation), yet its strict pullback along
   `g : {*} ↪ I` (`* ↦ v₁`) is `∅ ↪ {*}`, which is not a formal deformation (because every
   formal deformation preserves Euler characteristic, and `χ(∅) = 0 ≠ 1 = χ({*})`).
2. (*Sufficient condition 1: Finite coverings*) For any `d`-sheeted covering `g : Z → Y` of
   finite cell complexes, the pullback of any formal deformation in `Y` is a formal
   deformation in `Z`.
3. (*Sufficient condition 2: Product projections*) For any finite cell complex `F`, the
   pullback of any formal deformation in `Y` along `Y × F → Y` is a formal deformation
   in `Y × F`.
4. (*Algebraic K-theory / Whitehead torsion transfer*) For any group `G` and finite-index
   subgroup `H ≤ G` of index `d`, block-transfer `A ↦ transferMat S A` descends to a
   well-defined map `g^! : Wh(G) → Wh(H)` that is multiplicative on matching-size `GL_n`
   blocks and preserves trivial Whitehead torsion (`g^!(0) = 0`). -/
theorem main :
    (∀ (X : CellComplex) (A B : Subcomplex X),
      FormalDeformation X A B → eulerChar X A = eulerChar X B) ∧
    (ElemExpansion intervalComplex leftVertexSub (fullSub intervalComplex) ∧
      ¬ FormalDeformation pointComplex
          (pullbackSub rightVertexIncl leftVertexSub)
          (pullbackSub rightVertexIncl (fullSub intervalComplex))) ∧
    (∀ {Z Y : CellComplex} {d : Nat} {g : CellMap Z Y},
      FiniteCovering d g →
      ∀ (A B : Subcomplex Y),
        FormalDeformation Y A B →
        FormalDeformation Z (pullbackSub g A) (pullbackSub g B)) ∧
    (∀ (Y F : CellComplex) (A B : Subcomplex Y),
      FormalDeformation Y A B →
      FormalDeformation (prodComplex Y F) (prodSub Y F A) (prodSub Y F B)) ∧
    (∀ {G H : GroupData} {d : Nat} (S : FiniteIndexSubgroup G H d),
      ∃ tr : Wh G → Wh H,
        tr (whZero G) = whZero H ∧
        (∀ (n : Nat) (A : GL n G) (At : GL (n * d) H),
          At.mat = transferMat S A.mat →
          tr (Quot.mk (WhRel G) ⟨n, A⟩) = Quot.mk (WhRel H) ⟨n * d, At⟩) ∧
        (∀ (n : Nat) (A B AB : GL n G) (At Bt ABt : GL (n * d) H),
          AB.mat = matMul A.mat B.mat →
          At.mat = transferMat S A.mat →
          Bt.mat = transferMat S B.mat →
          ABt.mat = matMul At.mat Bt.mat →
          tr (Quot.mk (WhRel G) ⟨n, AB⟩) = Quot.mk (WhRel H) ⟨n * d, ABt⟩)) := by
  sorry

end OMA.S_mo_340147
