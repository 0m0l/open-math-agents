import Mathlib.Logic.Equiv.Defs

/-
MathOverflow 210752:
"Does it require Reedy fibrancy when we want the totalization to be weakly equivalent
to the homotopy limit?"
https://mathoverflow.net/questions/210752

Formalization of the exact answer (**Yes — Reedy fibrancy IS required**, and its omission
in Hirschhorn's *Model Categories and Their Localizations*, Theorem 19.8.4(2), cannot be
dropped):
1. **Sufficiency (Hirschhorn 19.8.4(2) with Reedy fibrancy)**: In any Reedy-framed
   cosimplicial model structure `(Δ, M)` where `Tot` is right Quillen (Ken Brown's lemma:
   `Tot` preserves levelwise weak equivalences between Reedy fibrant objects), if a
   cosimplicial object `X` is Reedy fibrant then the canonical comparison map
   `totToHolim X : Tot X → holim X` is a weak equivalence in `M`.
2. **Exact obstruction criterion**: For *any* cosimplicial object `X` (not necessarily Reedy
   fibrant) and any levelwise weak equivalence `f : X → Y` into a Reedy fibrant object `Y`,
   `Tot(f)` is a weak equivalence if and only if `totToHolim X : Tot X → holim X` is a weak
   equivalence.
3. **Exact duality with Hirschhorn 19.8.4(1)**: Passing to the opposite model category
   `dualToCosimp S` transforms any Reedy-framed simplicial model structure `S` (with Reedy
   cofibrancy, geometric realization `Real`, and `hocolim`) into a Reedy-framed cosimplicial
   model structure, recovering Part (1): if `X` is Reedy cofibrant then
   `hocolimToReal X : hocolim X → Real X` is a weak equivalence.
4. **Necessity / Non-degenerate counterexample (Reedy fibrancy CANNOT be dropped)**:
   In the concrete Reedy-framed cosimplicial model `ZigZagCosimpModel` of 1-truncated
   cosimplicial reflexive graphs (weak equivalences = `π_0`-bijections, Reedy fibrancy =
   unique vertical path lifting of the matching map `s^0 : X^1 → X^0`):
   - **Positive witness (`constPtCosimp`)**: the constant cosimplicial point is Reedy fibrant
     and `totToHolim constPtCosimp` is a weak equivalence.
   - **Negative witness (`treeZigZagCosimp`)**: `X^0 = Δ^1` (contractible) and `X^1` is the
     3-edge contractible tree `1_L ← 0_L → 1_R ← 0_R` with `d^0, d^1 : Δ^1 → X^1` the two
     arms and `s^0 : X^1 → Δ^1` the fold map. Every level is contractible (`π_0 = *`, so
     `holim` is non-empty and contractible), yet `treeZigZagCosimp` is NOT Reedy fibrant,
     `Tot(treeZigZagCosimp)` is **empty**, and `totToHolim treeZigZagCosimp` is **NOT** a
     weak equivalence!
-/

namespace OMA.S_mo_210752

/-- A category with weak equivalences satisfying identity, composition, and 2-out-of-3. -/
structure WeakEquivCat where
  Obj : Type 1
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  IsWeakEquiv : ∀ {X Y}, Hom X Y → Prop
  weq_id : ∀ X, IsWeakEquiv (id X)
  weq_comp : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z},
    IsWeakEquiv f → IsWeakEquiv g → IsWeakEquiv (comp g f)
  weq_of_comp_left : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z},
    IsWeakEquiv g → IsWeakEquiv (comp g f) → IsWeakEquiv f
  weq_of_comp_right : ∀ {X Y Z} {f : Hom X Y} {g : Hom Y Z},
    IsWeakEquiv f → IsWeakEquiv (comp g f) → IsWeakEquiv g

/-- Opposite category with weak equivalences (reverses morphisms, preserves 2-out-of-3). -/
def WeakEquivCat.opp (M : WeakEquivCat) : WeakEquivCat where
  Obj := M.Obj
  Hom X Y := M.Hom Y X
  id := M.id
  comp g f := M.comp f g
  id_comp f := M.comp_id f
  comp_id f := M.id_comp f
  comp_assoc h g f := (M.comp_assoc f g h).symm
  IsWeakEquiv f := M.IsWeakEquiv f
  weq_id := M.weq_id
  weq_comp hf hg := M.weq_comp hg hf
  weq_of_comp_left hg hgf := M.weq_of_comp_right hg hgf
  weq_of_comp_right hf hgf := M.weq_of_comp_left hf hgf

/-- A Reedy-framed cosimplicial model structure `(Δ, M)` with totalization `Tot`,
functorial Reedy fibrant replacement `fibrantRepl`, `holim := Tot ∘ fibrantRepl`,
and Ken Brown's lemma (`Tot` preserves levelwise weak equivalences between Reedy fibrant
cosimplicial objects). -/
structure ReedyFramedCosimplicialModel where
  base : WeakEquivCat
  CosimpObj : Type 1
  CosimpHom : CosimpObj → CosimpObj → Type
  cid : ∀ X, CosimpHom X X
  ccomp : ∀ {X Y Z}, CosimpHom Y Z → CosimpHom X Y → CosimpHom X Z
  IsLevelwiseWeq : ∀ {X Y}, CosimpHom X Y → Prop
  lweq_id : ∀ X, IsLevelwiseWeq (cid X)
  lweq_comp : ∀ {X Y Z} {f : CosimpHom X Y} {g : CosimpHom Y Z},
    IsLevelwiseWeq f → IsLevelwiseWeq g → IsLevelwiseWeq (ccomp g f)
  lweq_of_comp_right : ∀ {X Y Z} {f : CosimpHom X Y} {g : CosimpHom Y Z},
    IsLevelwiseWeq f → IsLevelwiseWeq (ccomp g f) → IsLevelwiseWeq g
  IsReedyFibrant : CosimpObj → Prop
  fibrantRepl : CosimpObj → CosimpObj
  fibrantRepl_isReedyFibrant : ∀ X, IsReedyFibrant (fibrantRepl X)
  fibrantReplMap : ∀ X, CosimpHom X (fibrantRepl X)
  fibrantReplMap_weq : ∀ X, IsLevelwiseWeq (fibrantReplMap X)
  fibrantReplFun : ∀ {X Y}, CosimpHom X Y → CosimpHom (fibrantRepl X) (fibrantRepl Y)
  fibrantRepl_nat : ∀ {X Y} (f : CosimpHom X Y),
    ccomp (fibrantReplMap Y) f = ccomp (fibrantReplFun f) (fibrantReplMap X)
  Tot : CosimpObj → base.Obj
  TotMap : ∀ {X Y}, CosimpHom X Y → base.Hom (Tot X) (Tot Y)
  TotMap_id : ∀ X, TotMap (cid X) = base.id (Tot X)
  TotMap_comp : ∀ {X Y Z} (g : CosimpHom Y Z) (f : CosimpHom X Y),
    TotMap (ccomp g f) = base.comp (TotMap g) (TotMap f)
  Tot_ken_brown : ∀ {X Y} (f : CosimpHom X Y),
    IsReedyFibrant X → IsReedyFibrant Y → IsLevelwiseWeq f →
    base.IsWeakEquiv (TotMap f)

/-- Homotopy limit of a cosimplicial object `X` defined as the right derived functor
`holim X := Tot (fibrantRepl X)`. -/
def ReedyFramedCosimplicialModel.holim (R : ReedyFramedCosimplicialModel)
    (X : R.CosimpObj) : R.base.Obj :=
  R.Tot (R.fibrantRepl X)

/-- Canonical comparison map `Tot X → holim X` induced by the Reedy fibrant replacement. -/
def ReedyFramedCosimplicialModel.totToHolim (R : ReedyFramedCosimplicialModel)
    (X : R.CosimpObj) : R.base.Hom (R.Tot X) (R.holim X) :=
  R.TotMap (R.fibrantReplMap X)

/-- Dual structure: a Reedy-framed simplicial model structure `(Δ^op, M)` with geometric
realization `Real`, functorial Reedy cofibrant replacement `cofibrantRepl`, and
`hocolim := Real ∘ cofibrantRepl` (Hirschhorn Theorem 19.8.4(1)). -/
structure ReedyFramedSimplicialModel where
  base : WeakEquivCat
  SimpObj : Type 1
  SimpHom : SimpObj → SimpObj → Type
  sid : ∀ X, SimpHom X X
  scomp : ∀ {X Y Z}, SimpHom Y Z → SimpHom X Y → SimpHom X Z
  IsLevelwiseWeq : ∀ {X Y}, SimpHom X Y → Prop
  lweq_id : ∀ X, IsLevelwiseWeq (sid X)
  lweq_comp : ∀ {X Y Z} {f : SimpHom X Y} {g : SimpHom Y Z},
    IsLevelwiseWeq f → IsLevelwiseWeq g → IsLevelwiseWeq (scomp g f)
  lweq_of_comp_left : ∀ {X Y Z} {f : SimpHom X Y} {g : SimpHom Y Z},
    IsLevelwiseWeq g → IsLevelwiseWeq (scomp g f) → IsLevelwiseWeq f
  IsReedyCofibrant : SimpObj → Prop
  cofibrantRepl : SimpObj → SimpObj
  cofibrantRepl_isReedyCofibrant : ∀ X, IsReedyCofibrant (cofibrantRepl X)
  cofibrantReplMap : ∀ X, SimpHom (cofibrantRepl X) X
  cofibrantReplMap_weq : ∀ X, IsLevelwiseWeq (cofibrantReplMap X)
  cofibrantReplFun : ∀ {X Y}, SimpHom X Y → SimpHom (cofibrantRepl X) (cofibrantRepl Y)
  cofibrantRepl_nat : ∀ {X Y} (f : SimpHom X Y),
    scomp f (cofibrantReplMap X) = scomp (cofibrantReplMap Y) (cofibrantReplFun f)
  Real : SimpObj → base.Obj
  RealMap : ∀ {X Y}, SimpHom X Y → base.Hom (Real X) (Real Y)
  RealMap_id : ∀ X, RealMap (sid X) = base.id (Real X)
  RealMap_comp : ∀ {X Y Z} (g : SimpHom Y Z) (f : SimpHom X Y),
    RealMap (scomp g f) = base.comp (RealMap g) (RealMap f)
  Real_ken_brown : ∀ {X Y} (f : SimpHom X Y),
    IsReedyCofibrant X → IsReedyCofibrant Y → IsLevelwiseWeq f →
    base.IsWeakEquiv (RealMap f)

/-- Homotopy colimit `hocolim X := Real (cofibrantRepl X)`. -/
def ReedyFramedSimplicialModel.hocolim (S : ReedyFramedSimplicialModel)
    (X : S.SimpObj) : S.base.Obj :=
  S.Real (S.cofibrantRepl X)

/-- Canonical comparison map `hocolim X → Real X`. -/
def ReedyFramedSimplicialModel.hocolimToReal (S : ReedyFramedSimplicialModel)
    (X : S.SimpObj) : S.base.Hom (S.hocolim X) (S.Real X) :=
  S.RealMap (S.cofibrantReplMap X)

/-- Exact categorical duality turning a Reedy-framed simplicial model `S` into a
Reedy-framed cosimplicial model on `S.base.opp`. -/
def dualToCosimp (S : ReedyFramedSimplicialModel) : ReedyFramedCosimplicialModel where
  base := S.base.opp
  CosimpObj := S.SimpObj
  CosimpHom X Y := S.SimpHom Y X
  cid := S.sid
  ccomp g f := S.scomp f g
  IsLevelwiseWeq f := S.IsLevelwiseWeq f
  lweq_id := S.lweq_id
  lweq_comp hf hg := S.lweq_comp hg hf
  lweq_of_comp_right hf hgf := S.lweq_of_comp_left hf hgf
  IsReedyFibrant := S.IsReedyCofibrant
  fibrantRepl := S.cofibrantRepl
  fibrantRepl_isReedyFibrant := S.cofibrantRepl_isReedyCofibrant
  fibrantReplMap := S.cofibrantReplMap
  fibrantReplMap_weq := S.cofibrantReplMap_weq
  fibrantReplFun f := S.cofibrantReplFun f
  fibrantRepl_nat f := S.cofibrantRepl_nat f
  Tot := S.Real
  TotMap f := S.RealMap f
  TotMap_id := S.RealMap_id
  TotMap_comp g f := S.RealMap_comp f g
  Tot_ken_brown f hx hy hf := S.Real_ken_brown f hy hx hf

/-! ### Concrete Model & Non-Degenerate Counterexample (`ZigZagCosimpModel`) -/

/-- A reflexive directed graph (1-truncated simplicial set). -/
structure ReflGraph where
  V : Type
  E : Type
  src : E → V
  tgt : E → V
  refl : V → E
  src_refl : ∀ v, src (refl v) = v
  tgt_refl : ∀ v, tgt (refl v) = v

/-- Morphism of reflexive directed graphs. -/
structure ReflGraphHom (G H : ReflGraph) where
  mapV : G.V → H.V
  mapE : G.E → H.E
  map_src : ∀ e, H.src (mapE e) = mapV (G.src e)
  map_tgt : ∀ e, H.tgt (mapE e) = mapV (G.tgt e)
  map_refl : ∀ v, mapE (G.refl v) = H.refl (mapV v)

/-- Identity graph morphism. -/
def ReflGraphHom.id (G : ReflGraph) : ReflGraphHom G G where
  mapV v := v
  mapE e := e
  map_src _ := rfl
  map_tgt _ := rfl
  map_refl _ := rfl

/-- Composition of graph morphisms. -/
def ReflGraphHom.comp {G H K : ReflGraph} (g : ReflGraphHom H K) (f : ReflGraphHom G H) :
    ReflGraphHom G K where
  mapV v := g.mapV (f.mapV v)
  mapE e := g.mapE (f.mapE e)
  map_src e := by rw [g.map_src, f.map_src]
  map_tgt e := by rw [g.map_tgt, f.map_tgt]
  map_refl v := by rw [f.map_refl, g.map_refl]

/-- Undirected adjacency relation on vertices of a `ReflGraph`. -/
def GraphAdj (G : ReflGraph) (u v : G.V) : Prop :=
  ∃ e : G.E, G.src e = u ∧ G.tgt e = v

/-- Set of connected components `π_0(G)` constructed via `Quot`. -/
def pi0 (G : ReflGraph) : Type := Quot (GraphAdj G)

/-- Induced map `π_0(f) : π_0(G) → π_0(H)`. -/
def pi0Map {G H : ReflGraph} (f : ReflGraphHom G H) : pi0 G → pi0 H :=
  Quot.lift (fun v => Quot.mk (GraphAdj H) (f.mapV v)) fun _ _ ⟨e, hs, ht⟩ =>
    Quot.sound ⟨f.mapE e, by rw [f.map_src, hs], by rw [f.map_tgt, ht]⟩

/-- Constructive bijection predicate. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) ∧ (∀ b, ∃ a, f a = b)

/-- `ReflGraph` equipped with `π_0`-bijections as weak equivalences. -/
def ReflGraphModel : WeakEquivCat where
  Obj := ReflGraph
  Hom := ReflGraphHom
  id := ReflGraphHom.id
  comp := ReflGraphHom.comp
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  IsWeakEquiv f := IsBijective (pi0Map f)
  weq_id G := by
    have hfun : ∀ x : pi0 G, pi0Map (ReflGraphHom.id G) x = x :=
      Quot.ind (fun _ => rfl)
    exact ⟨fun a₁ a₂ h => by rw [hfun, hfun] at h; exact h,
           fun b => ⟨b, hfun b⟩⟩
  weq_comp {G H K} {f g} hf hg := by
    have hcomp : ∀ x : pi0 G, pi0Map (ReflGraphHom.comp g f) x = pi0Map g (pi0Map f x) :=
      Quot.ind (fun _ => rfl)
    constructor
    · intro a₁ a₂ h
      rw [hcomp, hcomp] at h
      exact hf.1 a₁ a₂ (hg.1 _ _ h)
    · intro c
      rcases hg.2 c with ⟨b, hb⟩
      rcases hf.2 b with ⟨a, ha⟩
      exact ⟨a, by rw [hcomp, ha, hb]⟩
  weq_of_comp_left {G H K} {f g} hg hgf := by
    have hcomp : ∀ x : pi0 G, pi0Map (ReflGraphHom.comp g f) x = pi0Map g (pi0Map f x) :=
      Quot.ind (fun _ => rfl)
    constructor
    · intro a₁ a₂ h
      exact hgf.1 a₁ a₂ (by rw [hcomp, hcomp, h])
    · intro b
      rcases hgf.2 (pi0Map g b) with ⟨a, ha⟩
      rw [hcomp] at ha
      exact ⟨a, hg.1 _ _ ha⟩
  weq_of_comp_right {G H K} {f g} hf hgf := by
    have hcomp : ∀ x : pi0 G, pi0Map (ReflGraphHom.comp g f) x = pi0Map g (pi0Map f x) :=
      Quot.ind (fun _ => rfl)
    constructor
    · intro b₁ b₂ h
      rcases hf.2 b₁ with ⟨a₁, ha₁⟩
      rcases hf.2 b₂ with ⟨a₂, ha₂⟩
      have heq : pi0Map (ReflGraphHom.comp g f) a₁ = pi0Map (ReflGraphHom.comp g f) a₂ := by
        rw [hcomp, hcomp, ha₁, ha₂, h]
      have ha : a₁ = a₂ := hgf.1 a₁ a₂ heq
      rw [← ha₁, ← ha₂, ha]
    · intro c
      rcases hgf.2 c with ⟨a, ha⟩
      rw [hcomp] at ha
      exact ⟨pi0Map f a, ha⟩

/-- A 1-truncated cosimplicial reflexive graph `(X^0 ⇉ X^1, s^0)` with `s^0 ∘ d^0 = id`,
`s^0 ∘ d^1 = id`, and `s^0` a `π_0`-bijection. -/
structure Cosimp1Graph where
  X0 : ReflGraph
  X1 : ReflGraph
  d0 : ReflGraphHom X0 X1
  d1 : ReflGraphHom X0 X1
  s0 : ReflGraphHom X1 X0
  s0_d0 : ReflGraphHom.comp s0 d0 = ReflGraphHom.id X0
  s0_d1 : ReflGraphHom.comp s0 d1 = ReflGraphHom.id X0
  s0_weq : ReflGraphModel.IsWeakEquiv s0

/-- Morphism of 1-truncated cosimplicial reflexive graphs. -/
structure Cosimp1Hom (X Y : Cosimp1Graph) where
  f0 : ReflGraphHom X.X0 Y.X0
  f1 : ReflGraphHom X.X1 Y.X1
  comm_d0 : ReflGraphHom.comp f1 X.d0 = ReflGraphHom.comp Y.d0 f0
  comm_d1 : ReflGraphHom.comp f1 X.d1 = ReflGraphHom.comp Y.d1 f0
  comm_s0 : ReflGraphHom.comp Y.s0 f1 = ReflGraphHom.comp f0 X.s0

/-- Identity cosimplicial morphism. -/
def Cosimp1Hom.id (X : Cosimp1Graph) : Cosimp1Hom X X where
  f0 := ReflGraphHom.id X.X0
  f1 := ReflGraphHom.id X.X1
  comm_d0 := rfl
  comm_d1 := rfl
  comm_s0 := rfl

/-- Composition of cosimplicial morphisms. -/
def Cosimp1Hom.comp {X Y Z : Cosimp1Graph} (g : Cosimp1Hom Y Z) (f : Cosimp1Hom X Y) :
    Cosimp1Hom X Z where
  f0 := ReflGraphHom.comp g.f0 f.f0
  f1 := ReflGraphHom.comp g.f1 f.f1
  comm_d0 := by
    change ReflGraphHom.comp g.f1 (ReflGraphHom.comp f.f1 X.d0) = _
    rw [f.comm_d0]
    change ReflGraphHom.comp (ReflGraphHom.comp g.f1 Y.d0) f.f0 = _
    rw [g.comm_d0]
    rfl
  comm_d1 := by
    change ReflGraphHom.comp g.f1 (ReflGraphHom.comp f.f1 X.d1) = _
    rw [f.comm_d1]
    change ReflGraphHom.comp (ReflGraphHom.comp g.f1 Y.d1) f.f0 = _
    rw [g.comm_d1]
    rfl
  comm_s0 := by
    change ReflGraphHom.comp (ReflGraphHom.comp Z.s0 g.f1) f.f1 = _
    rw [g.comm_s0]
    change ReflGraphHom.comp g.f0 (ReflGraphHom.comp Y.s0 f.f1) = _
    rw [f.comm_s0]
    rfl

/-- Constant cosimplicial graph `const(G)` (`X^0 = X^1 = G`, `d^0 = d^1 = s^0 = id`). -/
def constCosimp1 (G : ReflGraph) : Cosimp1Graph where
  X0 := G
  X1 := G
  d0 := ReflGraphHom.id G
  d1 := ReflGraphHom.id G
  s0 := ReflGraphHom.id G
  s0_d0 := rfl
  s0_d1 := rfl
  s0_weq := ReflGraphModel.weq_id G

/-- Reedy fibrancy of a 1-truncated cosimplicial graph: unique vertical path lifting
along the matching map `s^0 : X^1 → X^0 = M^1 X`. -/
def IsReedyFibrant1 (X : Cosimp1Graph) : Prop :=
  ∀ x0 : X.X0.V,
    (∃ γ : X.X1.E, X.X1.src γ = X.d0.mapV x0 ∧ X.X1.tgt γ = X.d1.mapV x0 ∧
      X.s0.mapE γ = X.X0.refl x0) ∧
    (∀ γ₁ γ₂ : X.X1.E,
      (X.X1.src γ₁ = X.d0.mapV x0 ∧ X.X1.tgt γ₁ = X.d1.mapV x0 ∧ X.s0.mapE γ₁ = X.X0.refl x0) →
      (X.X1.src γ₂ = X.d0.mapV x0 ∧ X.X1.tgt γ₂ = X.d1.mapV x0 ∧ X.s0.mapE γ₂ = X.X0.refl x0) →
      γ₁ = γ₂)

/-- Vertex of `Tot_1(X) = Hom(sk_1 Δ^•, X)`: a pair `(x_0, γ)` with `γ : d^0(x_0) → d^1(x_0)`
lying over `refl(x_0)` along `s^0`. -/
structure Tot1Vert (X : Cosimp1Graph) where
  x0 : X.X0.V
  γ : X.X1.E
  hsrc : X.X1.src γ = X.d0.mapV x0
  htgt : X.X1.tgt γ = X.d1.mapV x0
  hs0 : X.s0.mapE γ = X.X0.refl x0

/-- Edge of `Tot_1(X)` between two totalization vertices `(x0, γ)` and `(x0', γ')`:
an edge `e : x0 → x0'` in `X^0` (equipped with endpoints in `Tot1Vert X`). -/
structure Tot1Edge (X : Cosimp1Graph) where
  u : Tot1Vert X
  v : Tot1Vert X
  e : X.X0.E
  hesrc : X.X0.src e = u.x0
  hetgt : X.X0.tgt e = v.x0

/-- Totalization graph `Tot_1(X)`. -/
def tot1Graph (X : Cosimp1Graph) : ReflGraph where
  V := Tot1Vert X
  E := Tot1Edge X
  src := Tot1Edge.u
  tgt := Tot1Edge.v
  refl u := ⟨u, u, X.X0.refl u.x0, X.X0.src_refl u.x0, X.X0.tgt_refl u.x0⟩
  src_refl _ := rfl
  tgt_refl _ := rfl

/-- Induced map `Tot_1(f) : Tot_1(X) → Tot_1(Y)`. -/
def tot1Map {X Y : Cosimp1Graph} (f : Cosimp1Hom X Y) :
    ReflGraphHom (tot1Graph X) (tot1Graph Y) where
  mapV u :=
    { x0 := f.f0.mapV u.x0
      γ := f.f1.mapE u.γ
      hsrc := by
        rw [f.f1.map_src, u.hsrc]
        have h := congrArg (fun φ : ReflGraphHom X.X0 Y.X1 => φ.mapV u.x0) f.comm_d0
        exact h
      htgt := by
        rw [f.f1.map_tgt, u.htgt]
        have h := congrArg (fun φ : ReflGraphHom X.X0 Y.X1 => φ.mapV u.x0) f.comm_d1
        exact h
      hs0 := by
        have h := congrArg (fun φ : ReflGraphHom X.X1 Y.X0 => φ.mapE u.γ) f.comm_s0
        change (ReflGraphHom.comp Y.s0 f.f1).mapE u.γ = _
        rw [h]
        change f.f0.mapE (X.s0.mapE u.γ) = _
        rw [u.hs0, f.f0.map_refl] }
  mapE ed :=
    { u :=
        { x0 := f.f0.mapV ed.u.x0
          γ := f.f1.mapE ed.u.γ
          hsrc := by
            rw [f.f1.map_src, ed.u.hsrc]
            exact congrArg (fun φ : ReflGraphHom X.X0 Y.X1 => φ.mapV ed.u.x0) f.comm_d0
          htgt := by
            rw [f.f1.map_tgt, ed.u.htgt]
            exact congrArg (fun φ : ReflGraphHom X.X0 Y.X1 => φ.mapV ed.u.x0) f.comm_d1
          hs0 := by
            have h := congrArg (fun φ : ReflGraphHom X.X1 Y.X0 => φ.mapE ed.u.γ) f.comm_s0
            change (ReflGraphHom.comp Y.s0 f.f1).mapE ed.u.γ = _
            rw [h]
            change f.f0.mapE (X.s0.mapE ed.u.γ) = _
            rw [ed.u.hs0, f.f0.map_refl] }
      v :=
        { x0 := f.f0.mapV ed.v.x0
          γ := f.f1.mapE ed.v.γ
          hsrc := by
            rw [f.f1.map_src, ed.v.hsrc]
            exact congrArg (fun φ : ReflGraphHom X.X0 Y.X1 => φ.mapV ed.v.x0) f.comm_d0
          htgt := by
            rw [f.f1.map_tgt, ed.v.htgt]
            exact congrArg (fun φ : ReflGraphHom X.X0 Y.X1 => φ.mapV ed.v.x0) f.comm_d1
          hs0 := by
            have h := congrArg (fun φ : ReflGraphHom X.X1 Y.X0 => φ.mapE ed.v.γ) f.comm_s0
            change (ReflGraphHom.comp Y.s0 f.f1).mapE ed.v.γ = _
            rw [h]
            change f.f0.mapE (X.s0.mapE ed.v.γ) = _
            rw [ed.v.hs0, f.f0.map_refl] }
      e := f.f0.mapE ed.e
      hesrc := by rw [f.f0.map_src, ed.hesrc]
      hetgt := by rw [f.f0.map_tgt, ed.hetgt] }
  map_src _ := rfl
  map_tgt _ := rfl
  map_refl u := by
    dsimp only [tot1Graph]
    congr 1
    exact f.f0.map_refl u.x0

/-- Projection `Tot_1(X) → X^0`. -/
def tot1Proj (X : Cosimp1Graph) : ReflGraphHom (tot1Graph X) X.X0 where
  mapV u := u.x0
  mapE ed := ed.e
  map_src ed := ed.hesrc
  map_tgt ed := ed.hetgt
  map_refl _ := rfl

/-- The concrete Reedy-framed cosimplicial model `ZigZagCosimpModel`. -/
def ZigZagCosimpModel : ReedyFramedCosimplicialModel where
  base := ReflGraphModel
  CosimpObj := Cosimp1Graph
  CosimpHom := Cosimp1Hom
  cid := Cosimp1Hom.id
  ccomp := Cosimp1Hom.comp
  IsLevelwiseWeq f := ReflGraphModel.IsWeakEquiv f.f0 ∧ ReflGraphModel.IsWeakEquiv f.f1
  lweq_id X := ⟨ReflGraphModel.weq_id X.X0, ReflGraphModel.weq_id X.X1⟩
  lweq_comp hf hg := ⟨ReflGraphModel.weq_comp hf.1 hg.1, ReflGraphModel.weq_comp hf.2 hg.2⟩
  lweq_of_comp_right hf hgf :=
    ⟨ReflGraphModel.weq_of_comp_right hf.1 hgf.1, ReflGraphModel.weq_of_comp_right hf.2 hgf.2⟩
  IsReedyFibrant := IsReedyFibrant1
  fibrantRepl X := constCosimp1 X.X0
  fibrantRepl_isReedyFibrant X x0 :=
    ⟨⟨X.X0.refl x0, X.X0.src_refl x0, X.X0.tgt_refl x0, rfl⟩,
     fun _ _ h₁ h₂ => h₁.2.2.trans h₂.2.2.symm⟩
  fibrantReplMap X :=
    { f0 := ReflGraphHom.id X.X0
      f1 := X.s0
      comm_d0 := X.s0_d0
      comm_d1 := X.s0_d1
      comm_s0 := rfl }
  fibrantReplMap_weq X := ⟨ReflGraphModel.weq_id X.X0, X.s0_weq⟩
  fibrantReplFun f :=
    { f0 := f.f0
      f1 := f.f0
      comm_d0 := rfl
      comm_d1 := rfl
      comm_s0 := rfl }
  fibrantRepl_nat f := by
    cases f with
    | mk f0 f1 cd0 cd1 cs0 =>
      dsimp only [Cosimp1Hom.comp]
      congr 1
  Tot := tot1Graph
  TotMap := tot1Map
  TotMap_id _ := rfl
  TotMap_comp _ _ := rfl
  Tot_ken_brown {X Y} f hX hY hf := by
    have hproj : ∀ (Z : Cosimp1Graph), IsReedyFibrant1 Z →
        ReflGraphModel.IsWeakEquiv (tot1Proj Z) := by
      intro Z hZ
      constructor
      · intro a₁ a₂
        induction a₁ using Quot.ind with | _ u₁ =>
        induction a₂ using Quot.ind with | _ u₂ =>
        intro hq
        let P : Z.X0.V → Prop := fun x =>
          ∀ u : Tot1Vert Z, u.x0 = x →
            Quot.mk (GraphAdj (tot1Graph Z)) u = Quot.mk (GraphAdj (tot1Graph Z)) u₁
        have hP : ∀ x y : Z.X0.V, GraphAdj Z.X0 x y → P x = P y := by
          intro x y ⟨e, hs, ht⟩
          apply propext
          constructor
          · intro hx v hv
            rcases (hZ x).1 with ⟨γ, hsr, htg, hs0⟩
            let u : Tot1Vert Z := ⟨x, γ, hsr, htg, hs0⟩
            have huv : Quot.mk (GraphAdj (tot1Graph Z)) u = Quot.mk (GraphAdj (tot1Graph Z)) v :=
              Quot.sound ⟨⟨u, v, e, hs, ht.trans hv.symm⟩, rfl, rfl⟩
            exact huv.symm.trans (hx u rfl)
          · intro hy u hu
            rcases (hZ y).1 with ⟨γ, hsr, htg, hs0⟩
            let v : Tot1Vert Z := ⟨y, γ, hsr, htg, hs0⟩
            have huv : Quot.mk (GraphAdj (tot1Graph Z)) u = Quot.mk (GraphAdj (tot1Graph Z)) v :=
              Quot.sound ⟨⟨u, v, e, hs.trans hu.symm, ht⟩, rfl, rfl⟩
            exact huv.trans (hy v rfl)
        let P' : pi0 Z.X0 → Prop := Quot.lift P hP
        have hu1 : P' (pi0Map (tot1Proj Z) (Quot.mk (GraphAdj (tot1Graph Z)) u₁)) := by
          intro u hu
          have heq : u = u₁ := by
            cases u with
            | mk x0 γ hs ht hs0 =>
              cases u₁ with
              | mk x0' γ' hs' ht' hs0' =>
                dsimp only at hu
                subst hu
                have hγ := (hZ x0).2 γ γ' ⟨hs, ht, hs0⟩ ⟨hs', ht', hs0'⟩
                subst hγ
                rfl
          rw [heq]
        rw [hq] at hu1
        exact (hu1 u₂ rfl).symm
      · intro b
        induction b using Quot.ind with | _ x =>
        rcases (hZ x).1 with ⟨γ, hs, ht, hs0⟩
        exact ⟨Quot.mk (GraphAdj (tot1Graph Z)) ⟨x, γ, hs, ht, hs0⟩, rfl⟩
    have hnat : ReflGraphHom.comp (tot1Proj Y) (tot1Map f) =
        ReflGraphHom.comp f.f0 (tot1Proj X) := rfl
    have h1 : ReflGraphModel.IsWeakEquiv (ReflGraphHom.comp f.f0 (tot1Proj X)) :=
      ReflGraphModel.weq_comp (hproj X hX) hf.1
    rw [← hnat] at h1
    exact ReflGraphModel.weq_of_comp_left (hproj Y hY) h1

/-- Single-vertex contractible graph `*`. -/
def ptGraph : ReflGraph where
  V := Unit
  E := Unit
  src _ := ()
  tgt _ := ()
  refl _ := ()
  src_refl _ := rfl
  tgt_refl _ := rfl

/-- Constant cosimplicial point `const(*)` (positive Reedy-fibrant witness). -/
def constPtCosimp : Cosimp1Graph := constCosimp1 ptGraph

/-- Edges of the 1-simplex `Δ^1` (`0 → 1` plus reflexive edges). -/
inductive Delta1Edge : Type
  | refl0
  | refl1
  | e01

/-- The 1-simplex reflexive graph `Δ^1` (contractible). -/
def delta1Graph : ReflGraph where
  V := Bool
  E := Delta1Edge
  src e := match e with
    | .refl0 => false
    | .refl1 => true
    | .e01 => false
  tgt e := match e with
    | .refl0 => false
    | .refl1 => true
    | .e01 => true
  refl v := match v with
    | false => .refl0
    | true => .refl1
  src_refl v := by cases v <;> rfl
  tgt_refl v := by cases v <;> rfl

/-- Vertices of the 3-edge zig-zag tree `1_L ← 0_L → 1_R ← 0_R`. -/
inductive TreeVert : Type
  | v0L
  | v1L
  | v0R
  | v1R

/-- Edges of the 3-edge zig-zag tree `1_L ← 0_L → 1_R ← 0_R` (reflexive + 3 directed edges). -/
inductive TreeEdge : Type
  | refl0L
  | refl1L
  | refl0R
  | refl1R
  | eL
  | eR
  | eBridge

/-- The 3-edge zig-zag tree reflexive graph `X^1` (contractible!). -/
def treeGraph : ReflGraph where
  V := TreeVert
  E := TreeEdge
  src e := match e with
    | .refl0L => .v0L
    | .refl1L => .v1L
    | .refl0R => .v0R
    | .refl1R => .v1R
    | .eL => .v0L
    | .eR => .v0R
    | .eBridge => .v0L
  tgt e := match e with
    | .refl0L => .v0L
    | .refl1L => .v1L
    | .refl0R => .v0R
    | .refl1R => .v1R
    | .eL => .v1L
    | .eR => .v1R
    | .eBridge => .v1R
  refl v := match v with
    | .v0L => .refl0L
    | .v1L => .refl1L
    | .v0R => .refl0R
    | .v1R => .refl1R
  src_refl v := by cases v <;> rfl
  tgt_refl v := by cases v <;> rfl

/-- Left coface `d^0 : Δ^1 → X^1`. -/
def treeD0 : ReflGraphHom delta1Graph treeGraph where
  mapV v := match v with | false => .v0L | true => .v1L
  mapE e := match e with | .refl0 => .refl0L | .refl1 => .refl1L | .e01 => .eL
  map_src e := by cases e <;> rfl
  map_tgt e := by cases e <;> rfl
  map_refl v := by cases v <;> rfl

/-- Right coface `d^1 : Δ^1 → X^1`. -/
def treeD1 : ReflGraphHom delta1Graph treeGraph where
  mapV v := match v with | false => .v0R | true => .v1R
  mapE e := match e with | .refl0 => .refl0R | .refl1 => .refl1R | .e01 => .eR
  map_src e := by cases e <;> rfl
  map_tgt e := by cases e <;> rfl
  map_refl v := by cases v <;> rfl

/-- Codegeneracy (fold map) `s^0 : X^1 → Δ^1`. -/
def treeS0 : ReflGraphHom treeGraph delta1Graph where
  mapV v := match v with | .v0L => false | .v1L => true | .v0R => false | .v1R => true
  mapE e := match e with
    | .refl0L => .refl0
    | .refl1L => .refl1
    | .refl0R => .refl0
    | .refl1R => .refl1
    | .eL => .e01
    | .eR => .e01
    | .eBridge => .e01
  map_src e := by cases e <;> rfl
  map_tgt e := by cases e <;> rfl
  map_refl v := by cases v <;> rfl

/-- The non-Reedy-fibrant cosimplicial counterexample `treeZigZagCosimp` (`Δ^1 ⇉ X^1`):
both levels are contractible (`π_0 = *`), yet `Tot = ∅` while `holim ≃ *`! -/
def treeZigZagCosimp : Cosimp1Graph where
  X0 := delta1Graph
  X1 := treeGraph
  d0 := treeD0
  d1 := treeD1
  s0 := treeS0
  s0_d0 := by
    simp only [ReflGraphHom.comp, ReflGraphHom.id, ReflGraphHom.mk.injEq]
    exact ⟨funext fun v => by cases v <;> rfl, funext fun e => by cases e <;> rfl⟩
  s0_d1 := by
    simp only [ReflGraphHom.comp, ReflGraphHom.id, ReflGraphHom.mk.injEq]
    exact ⟨funext fun v => by cases v <;> rfl, funext fun e => by cases e <;> rfl⟩
  s0_weq := by
    have htree : ∀ a b : pi0 treeGraph, a = b := by
      have h0L_1L : Quot.mk (GraphAdj treeGraph) .v0L = Quot.mk (GraphAdj treeGraph) .v1L :=
        Quot.sound ⟨.eL, rfl, rfl⟩
      have h0L_1R : Quot.mk (GraphAdj treeGraph) .v0L = Quot.mk (GraphAdj treeGraph) .v1R :=
        Quot.sound ⟨.eBridge, rfl, rfl⟩
      have h0R_1R : Quot.mk (GraphAdj treeGraph) .v0R = Quot.mk (GraphAdj treeGraph) .v1R :=
        Quot.sound ⟨.eR, rfl, rfl⟩
      have hall : ∀ v : TreeVert,
          Quot.mk (GraphAdj treeGraph) v = Quot.mk (GraphAdj treeGraph) .v0L := by
        intro v
        cases v with
        | v0L => rfl
        | v1L => exact h0L_1L.symm
        | v0R => exact h0R_1R.trans h0L_1R.symm
        | v1R => exact h0L_1R.symm
      intro a b
      induction a using Quot.ind with | _ u =>
      induction b using Quot.ind with | _ v =>
      exact (hall u).trans (hall v).symm
    have hdelta : ∀ b : pi0 delta1Graph,
        b = Quot.mk (GraphAdj delta1Graph) false := by
      have h01 : Quot.mk (GraphAdj delta1Graph) false = Quot.mk (GraphAdj delta1Graph) true :=
        Quot.sound ⟨.e01, rfl, rfl⟩
      intro b
      induction b using Quot.ind with | _ v =>
      cases v with
      | false => rfl
      | true => exact h01.symm
    exact ⟨fun a₁ a₂ _ => htree a₁ a₂,
           fun b => ⟨Quot.mk (GraphAdj treeGraph) .v0L, (hdelta b).symm⟩⟩

/--
Main theorem answering MathOverflow 210752 (*Does it require Reedy fibrancy when we want
the totalization to be weakly equivalent to the homotopy limit?*):
1. **Sufficiency (Hirschhorn 19.8.4(2) with Reedy fibrancy)**: For any Reedy-framed
   cosimplicial model `R` and any Reedy fibrant `X`, `totToHolim X : Tot X → holim X` is a
   weak equivalence.
2. **Exact obstruction criterion**: For any `X` and any levelwise weak equivalence
   `f : X → Y` into a Reedy fibrant `Y`, `Tot(f)` is a weak equivalence iff `totToHolim X`
   is a weak equivalence.
3. **Exact duality with Hirschhorn 19.8.4(1)**: For any Reedy-framed simplicial model `S`
   and any Reedy cofibrant `X`, `hocolimToReal X : hocolim X → Real X` is a weak equivalence.
4. **Necessity — Non-degenerate positive & negative witnesses (`ZigZagCosimpModel`)**:
   - `constPtCosimp` is Reedy fibrant and `totToHolim constPtCosimp` is a weak equivalence;
   - `treeZigZagCosimp` is levelwise weakly equivalent to `constPtCosimp`, is NOT Reedy
     fibrant, has **empty** totalization (`Tot(treeZigZagCosimp).V → False`) and **non-empty**
     homotopy limit (`∃ _ : (holim treeZigZagCosimp).V, True`), so `totToHolim` is **NOT**
     a weak equivalence!
-/
theorem main :
    (∀ (R : ReedyFramedCosimplicialModel) (X : R.CosimpObj),
       R.IsReedyFibrant X → R.base.IsWeakEquiv (R.totToHolim X)) ∧
    (∀ (R : ReedyFramedCosimplicialModel) (X Y : R.CosimpObj) (f : R.CosimpHom X Y),
       R.IsReedyFibrant Y → R.IsLevelwiseWeq f →
       (R.base.IsWeakEquiv (R.TotMap f) ↔ R.base.IsWeakEquiv (R.totToHolim X))) ∧
    (∀ (S : ReedyFramedSimplicialModel) (X : S.SimpObj),
       S.IsReedyCofibrant X → S.base.IsWeakEquiv (S.hocolimToReal X)) ∧
    (ZigZagCosimpModel.IsReedyFibrant constPtCosimp ∧
     ZigZagCosimpModel.base.IsWeakEquiv (ZigZagCosimpModel.totToHolim constPtCosimp) ∧
     (∃ f : ZigZagCosimpModel.CosimpHom treeZigZagCosimp constPtCosimp,
       ZigZagCosimpModel.IsLevelwiseWeq f) ∧
     ¬ ZigZagCosimpModel.IsReedyFibrant treeZigZagCosimp ∧
     (∀ t : (ZigZagCosimpModel.Tot treeZigZagCosimp).V, False) ∧
     (∃ _ : (ZigZagCosimpModel.holim treeZigZagCosimp).V, True) ∧
     ¬ ZigZagCosimpModel.base.IsWeakEquiv (ZigZagCosimpModel.totToHolim treeZigZagCosimp)) := by
  sorry

end OMA.S_mo_210752
