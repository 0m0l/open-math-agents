import OMAStatements.S_mo_450693
namespace OMA.S_mo_450693
namespace D234

theorem sh_ext {m n : Nat} {f g : SimplexHom m n} (h : ∀ i, (f.toFun i).val = (g.toFun i).val) : f = g := by
  cases f with | mk f fm => cases g with | mk g gm =>
  have : f = g := funext fun i => Fin.ext (h i)
  subst this; rfl

theorem smap_ext {X Y : SSet} {f g : SSetMap X Y} (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  cases f with | mk f fn => cases g with | mk g gn =>
  have : f = g := funext fun n => funext fun x => h n x
  subst this; rfl

/-! ## Part 5 -/

inductive SHom : Bool → Bool → Type where
  | idh (b : Bool) : SHom b b
  | par (i : Fin 2) : SHom false true

def scomp : {x y z : Bool} → SHom y z → SHom x y → SHom x z
  | _, _, _, .idh _, f => f
  | _, _, _, .par i, .idh _ => .par i

def SpanC : Cat.{0} where
  Obj := Bool
  Hom := SHom
  id := SHom.idh
  comp := scomp
  id_comp := fun _ => rfl
  comp_id := fun f => by cases f <;> rfl
  assoc := fun h g f => by cases h <;> cases g <;> cases f <;> rfl

def vert (i : Fin 2) : SSetMap (stdSimplex 0) (stdSimplex 1) where
  app := fun _ _ => ⟨fun _ => i, fun _ => Nat.le_refl _⟩
  naturality := fun _ _ => rfl

def toPt (k : Nat) : SSetMap (stdSimplex k) (stdSimplex 0) where
  app := fun _ _ => ⟨fun _ => 0, fun _ => Nat.le_refl _⟩
  naturality := fun _ _ => rfl

def Yobj : Bool → SSet
  | false => stdSimplex 0
  | true => stdSimplex 1

def Ymap : {x y : Bool} → SHom x y → SSetMap (Yobj x) (Yobj y)
  | _, _, .idh b => SSetCat.id (Yobj b)
  | _, _, .par i => vert i

def YF : Functor SpanC SSetCat where
  obj := Yobj
  map := Ymap
  map_id := fun _ => rfl
  map_comp := fun g f => by cases g <;> cases f <;> rfl

def XF : Functor SpanC SSetCat where
  obj := fun _ => stdSimplex 0
  map := fun _ => SSetCat.id _
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

def pApp : (b : Bool) → SSetMap (Yobj b) (stdSimplex 0)
  | false => SSetCat.id _
  | true => toPt 1

theorem pt_eq {n : Nat} (a b : SimplexHom n 0) : a = b :=
  sh_ext fun i => by have := (a.toFun i).isLt; have := (b.toFun i).isLt; omega

def pN : NatTrans YF XF where
  app := pApp
  naturality := fun f => by
    apply smap_ext; intro n x; exact pt_eq _ _

def projH (X : SSet) : SSetMap (ssetProd X (stdSimplex 1)) X where
  app := fun _ p => p.1
  naturality := fun _ _ => rfl

theorem homot_id (X : SSet) : SimplicialHomotopic (SSetCat.comp (SSetCat.id X) (SSetCat.id X)) (SSetCat.id X) :=
  ⟨projH X, rfl, rfl⟩

def minH : SSetMap (ssetProd (stdSimplex 1) (stdSimplex 1)) (stdSimplex 1) where
  app := fun _ p => ⟨fun k => ⟨min (p.1.toFun k).val (p.2.toFun k).val, by have := (p.1.toFun k).isLt; omega⟩,
    fun h => by have := p.1.mono h; have := p.2.mono h; show min _ _ ≤ min _ _; omega⟩
  naturality := fun _ _ => rfl

theorem levelwise (b : Bool) : IsSimplicialHomotopyEquiv (pN.app b) := by
  cases b
  · exact ⟨SSetCat.id _, homot_id _, homot_id _⟩
  · refine ⟨vert 0, ⟨minH, ?_, ?_⟩, ⟨projH _, ?_, ?_⟩⟩
    · apply smap_ext; intro n x; apply sh_ext; intro i
      show min _ 0 = 0; omega
    · apply smap_ext; intro n x; apply sh_ext; intro i
      show min (x.toFun i).val 1 = (x.toFun i).val; have := (x.toFun i).isLt; omega
    · apply smap_ext; intro n x; exact pt_eq _ _
    · apply smap_ext; intro n x; exact pt_eq _ _

abbrev CY := ssetColim YF
abbrev CX := ssetColim XF

def wfun : (Σ b : SpanC.Obj, (YF.obj b).obj 1) → Int
  | ⟨false, _⟩ => 0
  | ⟨true, σ⟩ => ((σ.toFun 1).val : Int) - ((σ.toFun 0).val : Int)

def wind : CY.obj 1 → Int :=
  Quot.lift wfun (by
    rintro ⟨a, x⟩ ⟨b, y⟩ ⟨σ, hσ⟩
    cases σ with
    | idh b => cases hσ; rfl
    | par i => cases hσ; show (0 : Int) = (i.val : Int) - (i.val : Int); omega)

def dlt (k : Nat) (hk : k ≤ 2) : SimplexHom 1 2 :=
  ⟨fun i => if i.val = 0 then (if k = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩)
    else (if k = 2 then ⟨1, by omega⟩ else ⟨2, by omega⟩),
   fun {i j} h => by
    have := i.isLt; have := j.isLt
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;> simp only [hi, hj, if_true, if_false] <;>
      (try split) <;> (try split) <;> simp_all <;> omega⟩

theorem cocycle (z : CY.obj 2) :
    wind (CY.map (dlt 0 (by omega)) z) - wind (CY.map (dlt 1 (by omega)) z) + wind (CY.map (dlt 2 (by omega)) z) = 0 := by
  induction z using Quot.ind with | _ s =>
  obtain ⟨b, τ⟩ := s
  cases b
  · rfl
  · show wfun ⟨true, simplexComp τ (dlt 0 _)⟩ - wfun ⟨true, simplexComp τ (dlt 1 _)⟩ + wfun ⟨true, simplexComp τ (dlt 2 _)⟩ = 0
    simp only [wfun, simplexComp, dlt]
    have h01 := τ.mono (i := 0) (j := 1) (by decide)
    have h12 := τ.mono (i := 1) (j := 2) (by decide)
    simp
    omega

theorem degen (c : SimplexHom 1 0) (v : CY.obj 0) : wind (CY.map c v) = 0 := by
  induction v using Quot.ind with | _ s =>
  obtain ⟨b, τ⟩ := s
  cases b
  · rfl
  · show ((τ.toFun (c.toFun 1)).val : Int) - ((τ.toFun (c.toFun 0)).val : Int) = 0
    have h0 : c.toFun 1 = c.toFun 0 := Fin.ext (by have := (c.toFun 1).isLt; have := (c.toFun 0).isLt; omega)
    rw [h0]; omega

def eLoop : CY.obj 1 := Quot.mk _ ⟨true, simplexId 1⟩

theorem part5 : ∃ (Span : Cat.{0}) (X Y : Functor Span SSetCat) (p : NatTrans Y X),
       (∀ α : Span.Obj, IsSimplicialHomotopyEquiv (p.app α)) ∧
       ¬ IsSimplicialHomotopyEquiv (ssetColimMap p) := by
  refine ⟨SpanC, XF, YF, pN, levelwise, ?_⟩
  rintro ⟨g, ⟨H, h0, h1⟩, _⟩
  let P := ssetProd CY (stdSimplex 1)
  let th1 : SimplexHom 2 1 := ⟨fun i => if i.val = 0 then 0 else 1, fun {i j} h => by
    show (if i.val = 0 then (0 : Fin 2) else 1).val ≤ (if j.val = 0 then (0 : Fin 2) else 1).val
    split <;> split <;> simp_all <;> omega⟩
  let th2 : SimplexHom 2 1 := ⟨fun i => if i.val = 2 then 1 else 0, fun {i j} h => by
    show (if i.val = 2 then (1 : Fin 2) else 0).val ≤ (if j.val = 2 then (1 : Fin 2) else 0).val
    have := j.isLt
    split <;> split <;> simp_all <;> omega⟩
  let T1 : P.obj 2 := (CY.map th1 eLoop, th2)
  let T2 : P.obj 2 := (CY.map th2 eLoop, th1)
  have hc1 := cocycle (H.app 2 T1)
  have hc2 := cocycle (H.app 2 T2)
  rw [← H.naturality, ← H.naturality, ← H.naturality] at hc1 hc2
  -- identify the faces
  have face : ∀ (th : SimplexHom 2 1) (ph : SimplexHom 2 1) (k : Nat) (hk : k ≤ 2),
      P.map (dlt k hk) (CY.map th eLoop, ph) = (CY.map (simplexComp th (dlt k hk)) eLoop, simplexComp ph (dlt k hk)) := by
    intro th ph k hk
    show (CY.map (dlt k hk) (CY.map th eLoop), simplexComp ph (dlt k hk)) = _
    rw [← CY.map_comp]
  rw [face, face, face] at hc1 hc2
  let k0 : SimplexHom 1 1 := ⟨fun _ => 0, fun _ => Nat.le_refl _⟩
  let k1 : SimplexHom 1 1 := ⟨fun _ => 1, fun _ => Nat.le_refl _⟩
  have e10 : simplexComp th1 (dlt 0 (by omega)) = k1 := sh_ext (fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
  have e11 : simplexComp th1 (dlt 1 (by omega)) = simplexId 1 := sh_ext (fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
  have e12 : simplexComp th1 (dlt 2 (by omega)) = simplexId 1 := sh_ext (fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
  have f10 : simplexComp th2 (dlt 0 (by omega)) = simplexId 1 := sh_ext (fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
  have f11 : simplexComp th2 (dlt 1 (by omega)) = simplexId 1 := sh_ext (fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
  have f12 : simplexComp th2 (dlt 2 (by omega)) = k0 := sh_ext (fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl)
  simp only [e10, e11, e12, f10, f11, f12, CY.map_id] at hc1 hc2
  have cst : ∀ (a : SimplexHom 1 1), (∀ i, (a.toFun i).val = (a.toFun 0).val) →
      CY.map a eLoop = Quot.mk _ ⟨false, (toPt 1).app 1 (simplexId 1)⟩ := by
    intro a ha
    apply Eq.symm; apply Quot.sound
    refine ⟨SHom.par (a.toFun 0), ?_⟩
    apply sh_ext; intro i
    show (a.toFun 0).val = (a.toFun i).val
    rw [ha i]
  rw [cst k1 (fun i => rfl)] at hc1
  rw [cst k0 (fun i => rfl)] at hc2
  have hc0 : H.app 1 (@Prod.mk (CY.obj 1) (SimplexHom 1 1) eLoop k0) = g.app 1 ((ssetColimMap pN).app 1 eLoop) :=
    congrArg (fun k : SSetMap CY CY => k.app 1 eLoop) h0
  have hk1 : H.app 1 (@Prod.mk (CY.obj 1) (SimplexHom 1 1) eLoop k1) = eLoop :=
    congrArg (fun k : SSetMap CY CY => k.app 1 eLoop) h1
  simp only [hc0] at hc1
  simp only [hk1] at hc2
  have w1 : wind eLoop = 1 := rfl
  -- degenerate image
  let dd : SimplexHom 0 1 := ⟨fun _ => 0, fun _ => Nat.le_refl _⟩
  let cc : SimplexHom 1 0 := ⟨fun _ => 0, fun _ => Nat.le_refl _⟩
  have hy : ∀ y : CX.obj 1, CX.map cc (CX.map dd y) = y := by
    intro y
    induction y using Quot.ind with | _ s =>
    obtain ⟨b, ρ⟩ := s
    exact congrArg (fun r => Quot.mk (ColimGen XF 1) ⟨b, r⟩) (pt_eq _ _)
  have w0 : wind (g.app 1 ((ssetColimMap pN).app 1 eLoop)) = 0 := by
    rw [← hy ((ssetColimMap pN).app 1 eLoop), g.naturality]
    exact degen cc _
  rw [w0] at hc1
  rw [w1] at hc2
  omega

end D234
end OMA.S_mo_450693
namespace OMA.S_mo_450693
namespace D234

/-! ## Part 4 -/

def cv (b : Fin 2) : SimplexHom 0 1 := ⟨fun _ => b, fun _ => Nat.le_refl _⟩

theorem homotopic_pi0 {X Y : SSet} {f g : SSetMap X Y} (h : SimplicialHomotopic f g) (a : Pi0 X) :
    pi0Map f a = pi0Map g a := by
  obtain ⟨H, h0, h1⟩ := h
  induction a using Quot.ind with | _ x =>
  apply Quot.sound
  let e : (ssetProd X (stdSimplex 1)).obj 1 := (X.map (⟨fun _ => 0, fun _ => Nat.le_refl _⟩ : SimplexHom 1 0) x, simplexId 1)
  refine ⟨H.app 1 e, ?_, ?_⟩
  · rw [← H.naturality, ← h0]
    show H.app 0 (X.map _ (X.map _ x), _) = H.app 0 (x, _)
    rw [← X.map_comp]
    have : simplexComp (⟨fun _ => 0, fun _ => Nat.le_refl _⟩ : SimplexHom 1 0) ⟨fun _ => ⟨0, Nat.zero_lt_succ 1⟩, fun _ => Nat.le_refl _⟩ = simplexId 0 :=
      sh_ext fun i => by have := i.isLt; show 0 = i.val; omega
    rw [this, X.map_id]; rfl
  · rw [← H.naturality, ← h1]
    show H.app 0 (X.map _ (X.map _ x), _) = H.app 0 (x, _)
    rw [← X.map_comp]
    have : simplexComp (⟨fun _ => 0, fun _ => Nat.le_refl _⟩ : SimplexHom 1 0) ⟨fun _ => ⟨1, Nat.lt_succ_self 1⟩, fun _ => Nat.le_refl _⟩ = simplexId 0 :=
      sh_ext fun i => by have := i.isLt; show 0 = i.val; omega
    rw [this, X.map_id]; rfl

theorem pi0_comp {X Y Z : SSet} (g : SSetMap Y Z) (f : SSetMap X Y) (a : Pi0 X) :
    pi0Map (SSetCat.comp g f) a = pi0Map g (pi0Map f a) := by
  induction a using Quot.ind; rfl

theorem pi0_id {X : SSet} (a : Pi0 X) : pi0Map (SSetCat.id X) a = a := by
  induction a using Quot.ind; rfl

theorem he_pi0 {X Y : SSet} (f : SSetMap X Y) (h : IsSimplicialHomotopyEquiv f) : IsPi0Equiv f := by
  obtain ⟨g, h1, h2⟩ := h
  refine ⟨fun a b e => ?_, fun b => ⟨pi0Map g b, ?_⟩⟩
  · have ea := homotopic_pi0 h1 a
    have eb := homotopic_pi0 h1 b
    rw [pi0_comp, pi0_id] at ea eb
    rw [← ea, ← eb, e]
  · have := homotopic_pi0 h2 b
    rw [pi0_comp, pi0_id] at this
    exact this

/-- constant nerve simplex -/
def cnS {D : Cat.{0}} (o : D.Obj) (n : Nat) : NerveSimplex D n where
  obj := fun _ => o
  arr := fun _ => D.id o
  arr_id := fun _ => rfl
  arr_comp := fun _ _ => D.id_comp _

def eObj {D : Cat.{0}} (a b : D.Obj) : Fin 2 → D.Obj
  | ⟨0, _⟩ => a
  | ⟨_ + 1, _⟩ => b

def eArr {D : Cat.{0}} {a b : D.Obj} (f : D.Hom a b) : {i j : Fin 2} → i.val ≤ j.val → D.Hom (eObj a b i) (eObj a b j)
  | ⟨0, _⟩, ⟨0, _⟩, _ => D.id a
  | ⟨0, _⟩, ⟨_ + 1, _⟩, _ => f
  | ⟨_ + 1, _⟩, ⟨0, _⟩, h => absurd h (Nat.not_succ_le_zero _)
  | ⟨_ + 1, _⟩, ⟨_ + 1, _⟩, _ => D.id b

def edgeS {D : Cat.{0}} {a b : D.Obj} (f : D.Hom a b) : NerveSimplex D 1 where
  obj := eObj a b
  arr := eArr f
  arr_id := fun i => by
    rcases i with ⟨_ | _, _⟩ <;> rfl
  arr_comp := fun {i j k} hij hjk => by
    rcases i with ⟨_ | i, hi⟩ <;> rcases j with ⟨_ | j, hj⟩ <;> rcases k with ⟨_ | k, hk⟩
    all_goals first | exact D.id_comp _ | exact D.comp_id _ | (exfalso; simp at hij hjk <;> omega)

theorem nerve0_ext {D : Cat.{0}} (σ τ : NerveSimplex D 0) (h : σ.obj 0 = τ.obj 0) : σ = τ := by
  cases σ with | mk so sa si sc => cases τ with | mk to ta ti tc =>
  have ho : so = to := funext fun i => by
    have : i = 0 := Fin.ext (by have := i.isLt; show i.val = 0; omega)
    subst this; exact h
  subst ho
  have ha : @sa = @ta := by
    funext i j hij
    have hi : i = 0 := Fin.ext (by have := i.isLt; show i.val = 0; omega)
    have hj : j = 0 := Fin.ext (by have := j.isLt; show j.val = 0; omega)
    subst hi; subst hj
    exact (si 0).trans (ti 0).symm
  subst ha; rfl

section pi0h
variable {C : Cat.{0}}

def CPRel (X : Functor C SSetCat) (a b : Σ α : C.Obj, Pi0 (X.obj α)) : Prop :=
  ∃ σ : C.Hom a.1 b.1, pi0Map (X.map σ) a.2 = b.2

def CP (X : Functor C SSetCat) : Type := Quot (CPRel X)

def cpMk (X : Functor C SSetCat) (α : C.Obj) (u : Pi0 (X.obj α)) : CP X := Quot.mk _ ⟨α, u⟩

def Phi0 (X : Functor C SSetCat) : (hirschhornHocolim X).obj 0 → CP X :=
  Quot.lift (fun s => cpMk X s.1 (Quot.mk _ s.2.1)) (by
    rintro ⟨a, xa, ta⟩ ⟨b, xb, tb⟩ ⟨σ, hx, _⟩
    apply Eq.symm; apply Quot.sound
    refine ⟨σ, ?_⟩
    show Quot.mk _ ((X.map σ).app 0 xb) = Quot.mk _ xa
    rw [← hx])

def Phi (X : Functor C SSetCat) : Pi0 (hirschhornHocolim X) → CP X :=
  Quot.lift (Phi0 X) (by
    rintro u v ⟨e, h0, h1⟩
    subst h0; subst h1
    induction e using Quot.ind with | _ s =>
    obtain ⟨α, x, τ⟩ := s
    exact congrArg (cpMk X α) (Quot.sound ⟨x, rfl, rfl⟩))

def vtx (α : C.Obj) : NerveSimplex (opCat (UnderCat C α)) 0 := cnS (D := opCat (UnderCat C α)) (⟨α, C.id α⟩ : Σ β : C.Obj, C.Hom α β) 0

def iota (X : Functor C SSetCat) (α : C.Obj) (x : (X.obj α).obj 0) : Pi0 (hirschhornHocolim X) :=
  Quot.mk _ (Quot.mk _ ⟨α, x, vtx α⟩)

/-- moving the nerve vertex along an edge -/
theorem move (X : Functor C SSetCat) (α : C.Obj) (x : (X.obj α).obj 0)
    (o₀ o₁ : (opCat (UnderCat C α)).Obj) (f : (opCat (UnderCat C α)).Hom o₀ o₁) :
    (Quot.mk _ (Quot.mk _ ⟨α, x, cnS o₀ 0⟩) : Pi0 (hirschhornHocolim X)) =
      Quot.mk _ (Quot.mk _ ⟨α, x, cnS o₁ 0⟩) := by
  apply Quot.sound
  refine ⟨(Quot.mk (HirschhornRel X 1) ⟨α, (X.obj α).map (⟨fun _ => 0, fun _ => Nat.le_refl _⟩ : SimplexHom 1 0) x, edgeS f⟩ : (hirschhornHocolim X).obj 1), ?_, ?_⟩
  · have hx : (X.obj α).map (⟨fun _ => ⟨0, Nat.zero_lt_succ 1⟩, fun _ => Nat.le_refl _⟩ : SimplexHom 0 1)
        ((X.obj α).map (⟨fun _ => 0, fun _ => Nat.le_refl _⟩ : SimplexHom 1 0) x) = x := by
      rw [← (X.obj α).map_comp]
      have : simplexComp (⟨fun _ => 0, fun _ => Nat.le_refl _⟩ : SimplexHom 1 0) ⟨fun _ => ⟨0, Nat.zero_lt_succ 1⟩, fun _ => Nat.le_refl _⟩ = simplexId 0 :=
        sh_ext fun i => by have := i.isLt; show 0 = i.val; omega
      rw [this, (X.obj α).map_id]
    show Quot.mk (HirschhornRel X 0) (⟨α, (X.obj α).map _ ((X.obj α).map _ x), nerveSimplexMap _ (edgeS f)⟩ :
      Σ β : C.Obj, (X.obj β).obj 0 × NerveSimplex (opCat (UnderCat C β)) 0) = _
    rw [hx, nerve0_ext (nerveSimplexMap _ (edgeS f)) (cnS o₀ 0) rfl]
  · have hx : (X.obj α).map (⟨fun _ => ⟨1, Nat.lt_succ_self 1⟩, fun _ => Nat.le_refl _⟩ : SimplexHom 0 1)
        ((X.obj α).map (⟨fun _ => 0, fun _ => Nat.le_refl _⟩ : SimplexHom 1 0) x) = x := by
      rw [← (X.obj α).map_comp]
      have : simplexComp (⟨fun _ => 0, fun _ => Nat.le_refl _⟩ : SimplexHom 1 0) ⟨fun _ => ⟨1, Nat.lt_succ_self 1⟩, fun _ => Nat.le_refl _⟩ = simplexId 0 :=
        sh_ext fun i => by have := i.isLt; show 0 = i.val; omega
      rw [this, (X.obj α).map_id]
    show Quot.mk (HirschhornRel X 0) (⟨α, (X.obj α).map _ ((X.obj α).map _ x), nerveSimplexMap _ (edgeS f)⟩ :
      Σ β : C.Obj, (X.obj β).obj 0 × NerveSimplex (opCat (UnderCat C β)) 0) = _
    rw [hx, nerve0_ext (nerveSimplexMap _ (edgeS f)) (cnS o₁ 0) rfl]

def Psi (X : Functor C SSetCat) : CP X → Pi0 (hirschhornHocolim X) :=
  Quot.lift (fun a => Quot.lift (iota X a.1) (by
      rintro x y ⟨e, h0, h1⟩
      subst h0; subst h1
      apply Quot.sound
      refine ⟨(Quot.mk (HirschhornRel X 1) ⟨a.1, e, cnS (D := opCat (UnderCat C a.1)) (⟨a.1, C.id a.1⟩ : Σ β : C.Obj, C.Hom a.1 β) 1⟩ : (hirschhornHocolim X).obj 1), rfl, rfl⟩) a.2) (by
    rintro ⟨α, u⟩ ⟨β, v⟩ ⟨σ, hσ⟩
    simp only [] at σ hσ ⊢
    rw [← hσ]
    induction u using Quot.ind with | _ x =>
    show iota X α x = iota X β ((X.map σ).app 0 x)
    have h1 : iota X β ((X.map σ).app 0 x) =
        Quot.mk _ (Quot.mk _ ⟨α, x, underOpPrecompSimplex σ (vtx β)⟩) :=
      congrArg (Quot.mk _) (Quot.sound ⟨σ, rfl, rfl⟩)
    rw [h1]
    have h2 : underOpPrecompSimplex σ (vtx β) = cnS (D := opCat (UnderCat C α)) (⟨β, C.comp (C.id β) σ⟩ : Σ γ : C.Obj, C.Hom α γ) 0 := nerve0_ext _ _ rfl
    rw [h2]
    exact (move X α x _ _ ⟨σ, by show C.comp σ (C.id α) = C.comp (C.id β) σ; rw [C.comp_id, C.id_comp]⟩).symm)

theorem psi_phi (X : Functor C SSetCat) (a : Pi0 (hirschhornHocolim X)) : Psi X (Phi X a) = a := by
  induction a using Quot.ind with | _ v =>
  induction v using Quot.ind with | _ s =>
  obtain ⟨α, x, τ⟩ := s
  show iota X α x = _
  have : τ = cnS (τ.obj 0) 0 := nerve0_ext _ _ rfl
  rw [this]
  exact (move X α x _ _ ⟨(τ.obj 0).2, C.comp_id _⟩).symm

theorem pi0_nat {X Y : Functor C SSetCat} (η : NatTrans X Y) {α β : C.Obj} (σ : C.Hom α β) (w : Pi0 (X.obj α)) :
    pi0Map (η.app β) (pi0Map (X.map σ) w) = pi0Map (Y.map σ) (pi0Map (η.app α) w) := by
  induction w using Quot.ind with | _ x =>
  exact congrArg (Quot.mk _) (congrArg (fun k : SSetMap _ _ => k.app 0 x) (η.naturality σ)).symm

def cpMap {X Y : Functor C SSetCat} (η : NatTrans X Y) : CP X → CP Y :=
  Quot.lift (fun a => cpMk Y a.1 (pi0Map (η.app a.1) a.2)) (by
    rintro ⟨α, u⟩ ⟨β, v⟩ ⟨σ, hσ⟩
    simp only [] at σ hσ ⊢
    rw [← hσ]
    apply Quot.sound
    refine ⟨σ, ?_⟩
    exact (pi0_nat η σ u).symm)

theorem phi_nat {X Y : Functor C SSetCat} (η : NatTrans X Y) (a : Pi0 (hirschhornHocolim X)) :
    Phi Y (pi0Map (hirschhornHocolimMap η) a) = cpMap η (Phi X a) := by
  induction a using Quot.ind with | _ v =>
  induction v using Quot.ind with | _ s =>
  rfl

theorem part4core (X Y : Functor C SSetCat) (η : NatTrans X Y) (hη : ∀ α, IsPi0Equiv (η.app α)) :
    IsPi0Equiv (hirschhornHocolimMap η) := by
  -- inverse on CP
  have inv : ∀ α, ∀ v : Pi0 (Y.obj α), ∃ u, pi0Map (η.app α) u = v := fun α v => (hη α).2 v
  let iv : ∀ α, Pi0 (Y.obj α) → Pi0 (X.obj α) := fun α v => Classical.choose (inv α v)
  have hiv : ∀ α v, pi0Map (η.app α) (iv α v) = v := fun α v => Classical.choose_spec (inv α v)
  let r : CP Y → CP X := Quot.lift (fun a => cpMk X a.1 (iv a.1 a.2)) (by
    rintro ⟨α, u⟩ ⟨β, v⟩ ⟨σ, hσ⟩
    simp only [] at σ hσ ⊢
    rw [← hσ]
    apply Quot.sound
    refine ⟨σ, ?_⟩
    apply (hη β).1
    show pi0Map (η.app β) (pi0Map (X.map σ) (iv α u)) = pi0Map (η.app β) (iv β (pi0Map (Y.map σ) u))
    rw [hiv, pi0_nat, hiv])
  have rc : ∀ c, r (cpMap η c) = c := by
    intro c
    induction c using Quot.ind with | _ a =>
    obtain ⟨α, u⟩ := a
    show cpMk X α (iv α (pi0Map (η.app α) u)) = cpMk X α u
    congr 1
    exact (hη α).1 _ _ (hiv α _)
  have cr : ∀ c, cpMap η (r c) = c := by
    intro c
    induction c using Quot.ind with | _ a =>
    obtain ⟨α, u⟩ := a
    show cpMk Y α (pi0Map (η.app α) (iv α u)) = cpMk Y α u
    rw [hiv]
  have phiX : ∀ a b, Phi X a = Phi X b → a = b := fun a b h => by
    rw [← psi_phi X a, ← psi_phi X b, h]
  have phiY : ∀ a b, Phi Y a = Phi Y b → a = b := fun a b h => by
    rw [← psi_phi Y a, ← psi_phi Y b, h]
  refine ⟨fun a b h => ?_, fun b => ?_⟩
  · apply phiX
    have := congrArg (Phi Y) h
    rw [phi_nat, phi_nat] at this
    rw [← rc (Phi X a), this, rc]
  · refine ⟨Psi X (r (Phi Y b)), phiY _ _ ?_⟩
    show Phi Y (pi0Map (hirschhornHocolimMap η) _) = _
    rw [phi_nat]
    have : Phi X (Psi X (r (Phi Y b))) = r (Phi Y b) := by
      generalize r (Phi Y b) = c
      induction c using Quot.ind with | _ a =>
      obtain ⟨α, u⟩ := a
      induction u using Quot.ind
      rfl
    rw [this, cr]

end pi0h

theorem part4b (C : Cat.{0}) : IsHomotopical (LevelwiseHomotopical C IsPi0Equiv Pi0HomotopicalSSet.W_id Pi0HomotopicalSSet.W_comp)
    Pi0HomotopicalSSet (hirschhornHocolimFunctor C) :=
  fun {X Y} η hη => part4core X Y η hη

theorem part4 : ((∀ {X Y : SSet} (f : SSetMap X Y), IsSimplicialHomotopyEquiv f → Pi0HomotopicalSSet.W f) ∧
     ∀ (C : Cat.{0}),
       IsHomotopical (LevelwiseHomotopical C IsPi0Equiv Pi0HomotopicalSSet.W_id Pi0HomotopicalSSet.W_comp)
         Pi0HomotopicalSSet
         (hirschhornHocolimFunctor C)) :=
  ⟨fun f h => he_pi0 f h, part4b⟩

end D234
end OMA.S_mo_450693
namespace OMA.S_mo_450693
namespace D234

universe u₁ u₂ u₃

theorem nt_ext {C : Cat.{u₁}} {D : Cat.{u₂}} {F G : Functor C D} {a b : NatTrans F G}
    (h : ∀ X, a.app X = b.app X) : a = b := by
  cases a with | mk a an => cases b with | mk b bn =>
  have : a = b := funext h
  subst this; rfl

section isoH
variable {H : Cat.{u₃}}

noncomputable def iinv {X Y : H.Obj} {f : H.Hom X Y} (h : IsIso H f) : H.Hom Y X := Classical.choose h

theorem iinv_comp {X Y : H.Obj} {f : H.Hom X Y} (h : IsIso H f) : H.comp (iinv h) f = H.id X :=
  (Classical.choose_spec h).1
theorem comp_iinv {X Y : H.Obj} {f : H.Hom X Y} (h : IsIso H f) : H.comp f (iinv h) = H.id Y :=
  (Classical.choose_spec h).2

theorem cancel_r {X Y Z : H.Obj} {f : H.Hom X Y} (h : IsIso H f) {a b : H.Hom Y Z}
    (e : H.comp a f = H.comp b f) : a = b := by
  have := congrArg (fun k => H.comp k (iinv h)) e
  simp only [H.assoc, comp_iinv, H.comp_id] at this
  exact this

theorem cancel_l {X Y Z : H.Obj} {f : H.Hom Y Z} (h : IsIso H f) {a b : H.Hom X Y}
    (e : H.comp f a = H.comp f b) : a = b := by
  have := congrArg (fun k => H.comp (iinv h) k) e
  simp only [← H.assoc, iinv_comp, H.id_comp] at this
  exact this

end isoH

/-! ## Part 1 -/
section p1
variable (C : HomotopicalCat.{u₁}) (D : HomotopicalCat.{u₂}) (F : Functor C.cat D.cat)
  {H : Cat.{u₃}} (γD : Functor D.cat H)

theorem map_comp' {A : Cat.{u₁}} {B : Cat.{u₂}} (G : Functor A B) {X Y Z : A.Obj} (g : A.Hom Y Z) (f : A.Hom X Y) :
    G.map (A.comp g f) = B.comp (G.map g) (G.map f) := G.map_comp g f

theorem swap_iso {A A' B B' : H.Obj} {u : H.Hom A' A} {v : H.Hom B' B} (hu : IsIso H u) (hv : IsIso H v)
    {h : H.Hom A B} {k : H.Hom A' B'} (e : H.comp h u = H.comp v k) :
    H.comp (iinv hv) h = H.comp k (iinv hu) := by
  calc H.comp (iinv hv) h = H.comp (iinv hv) (H.comp h (H.comp u (iinv hu))) := by rw [comp_iinv, H.comp_id]
    _ = H.comp (iinv hv) (H.comp (H.comp v k) (iinv hu)) := by rw [← H.assoc h, e]
    _ = H.comp k (iinv hu) := by rw [H.assoc v, ← H.assoc (iinv hv), iinv_comp, H.id_comp]

theorem gf_comp {A : Cat.{u₁}} {B : Cat.{u₂}} (F : Functor A B) (γ : Functor B H) {X Y Z : A.Obj}
    (a : A.Hom Y Z) (b : A.Hom X Y) : γ.map (F.map (A.comp a b)) = H.comp (γ.map (F.map a)) (γ.map (F.map b)) := by
  rw [F.map_comp, γ.map_comp]

theorem gfq_comp {A : Cat.{u₁}} {B : Cat.{u₂}} (Q : Functor A A) (F : Functor A B) (γ : Functor B H) {X Y Z : A.Obj}
    (a : A.Hom Y Z) (b : A.Hom X Y) :
    γ.map (F.map (Q.map (A.comp a b))) = H.comp (γ.map (F.map (Q.map a))) (γ.map (F.map (Q.map b))) := by
  rw [Q.map_comp, F.map_comp, γ.map_comp]

theorem assoc3 {A B C' E Z : H.Obj} (a : H.Hom E Z) (b : H.Hom C' E) (c : H.Hom B C') (d : H.Hom A B) :
    H.comp (H.comp a (H.comp b c)) d = H.comp a (H.comp b (H.comp c d)) := by
  rw [H.assoc, H.assoc]

theorem deformation (hγ : InvertsW D γD) (defm : LeftDeformation C D F) :
    IsTotalLeftDerived C D F γD (fcomp γD (fcomp F defm.Q))
      (whiskerLeft γD (whiskerLeft F defm.q)) := by
  obtain ⟨Q, q, q_W, F_Q_W, F_qQ_W⟩ := defm
  let qa : ∀ X, C.cat.Hom (Q.obj X) X := fun X => q.app X
  have hε : ∀ X, IsIso H (γD.map (F.map (qa (Q.obj X)))) := fun X => hγ _ (F_qQ_W X)
  refine ⟨fun f hf => hγ _ (F_Q_W f hf), ?_⟩
  intro G hG α
  have hGq : ∀ X, IsIso H (G.map (qa X)) := fun X => hG _ (q_W X)
  let ap : ∀ X, H.Hom (G.obj X) (γD.obj (F.obj X)) := fun X => α.app X
  let th : ∀ X, H.Hom (G.obj X) (γD.obj (F.obj (Q.obj X))) := fun X =>
    H.comp (γD.map (F.map (Q.map (qa X)))) (H.comp (iinv (hε X)) (H.comp (ap (Q.obj X)) (iinv (hGq X))))
  have char : ∀ θ' : NatTrans G (fcomp γD (fcomp F Q)),
      vcomp (whiskerLeft γD (whiskerLeft F q)) θ' = α → ∀ X, θ'.app X = th X := by
    intro θ' hθ X
    let tp : ∀ X, H.Hom (G.obj X) (γD.obj (F.obj (Q.obj X))) := fun X => θ'.app X
    show tp X = th X
    have h1 : H.comp (γD.map (F.map (Q.map (qa X)))) (tp (Q.obj X)) =
        H.comp (tp X) (G.map (qa X)) := θ'.naturality (qa X)
    have h2 : H.comp (γD.map (F.map (qa (Q.obj X)))) (tp (Q.obj X)) = ap (Q.obj X) :=
      congrArg (fun k => NatTrans.app k (Q.obj X)) hθ
    have h3 : tp (Q.obj X) = H.comp (iinv (hε X)) (ap (Q.obj X)) :=
      calc tp (Q.obj X) = H.comp (H.id _) (tp (Q.obj X)) := (H.id_comp _).symm
        _ = H.comp (H.comp (iinv (hε X)) (γD.map (F.map (qa (Q.obj X))))) (tp (Q.obj X)) :=
            congrArg (fun k => H.comp k (tp (Q.obj X))) (iinv_comp (hε X)).symm
        _ = H.comp (iinv (hε X)) (H.comp (γD.map (F.map (qa (Q.obj X)))) (tp (Q.obj X))) := H.assoc _ _ _
        _ = H.comp (iinv (hε X)) (ap (Q.obj X)) := congrArg (H.comp (iinv (hε X))) h2
    calc tp X = H.comp (tp X) (H.id _) := (H.comp_id _).symm
      _ = H.comp (tp X) (H.comp (G.map (qa X)) (iinv (hGq X))) :=
          congrArg (H.comp (tp X)) (comp_iinv (hGq X)).symm
      _ = H.comp (H.comp (tp X) (G.map (qa X))) (iinv (hGq X)) := (H.assoc _ _ _).symm
      _ = H.comp (H.comp (γD.map (F.map (Q.map (qa X)))) (tp (Q.obj X))) (iinv (hGq X)) :=
          congrArg (fun k => H.comp k (iinv (hGq X))) h1.symm
      _ = H.comp (H.comp (γD.map (F.map (Q.map (qa X)))) (H.comp (iinv (hε X)) (ap (Q.obj X)))) (iinv (hGq X)) :=
          congrArg (fun k => H.comp (H.comp (γD.map (F.map (Q.map (qa X)))) k) (iinv (hGq X))) h3
      _ = th X := assoc3 _ _ _ _
  have thnat : ∀ {X Y : C.cat.Obj} (f : C.cat.Hom X Y),
      H.comp (γD.map (F.map (Q.map f))) (th X) = H.comp (th Y) (G.map f) := by
    intro X Y f
    have qn : C.cat.comp f (qa X) = C.cat.comp (qa Y) (Q.map f) := q.naturality f
    have a1 : H.comp (iinv (hGq Y)) (G.map f) = H.comp (G.map (Q.map f)) (iinv (hGq X)) := by
      apply swap_iso
      exact (G.map_comp _ _).symm.trans ((congrArg G.map qn).trans (G.map_comp _ _))
    have a2 : H.comp (ap (Q.obj Y)) (G.map (Q.map f)) =
        H.comp (γD.map (F.map (Q.map f))) (ap (Q.obj X)) := (α.naturality (Q.map f)).symm
    have a3 : H.comp (iinv (hε Y)) (γD.map (F.map (Q.map f))) =
        H.comp (γD.map (F.map (Q.map (Q.map f)))) (iinv (hε X)) := by
      apply swap_iso
      have qn2 : C.cat.comp (Q.map f) (qa (Q.obj X)) = C.cat.comp (qa (Q.obj Y)) (Q.map (Q.map f)) :=
        q.naturality (Q.map f)
      exact (gf_comp F γD _ _).symm.trans ((congrArg (fun k => γD.map (F.map k)) qn2).trans (gf_comp F γD _ _))
    have a4 : H.comp (γD.map (F.map (Q.map (qa Y)))) (γD.map (F.map (Q.map (Q.map f)))) =
        H.comp (γD.map (F.map (Q.map f))) (γD.map (F.map (Q.map (qa X)))) := by
      exact ((gfq_comp Q F γD _ _).symm.trans ((congrArg (fun k => γD.map (F.map (Q.map k))) qn).trans
        (gfq_comp Q F γD _ _))).symm
    calc (H.comp (γD.map (F.map (Q.map f))) (th X) : H.Hom (G.obj X) (γD.obj (F.obj (Q.obj Y))))
        = H.comp (γD.map (F.map (Q.map f))) (H.comp (γD.map (F.map (Q.map (qa X))))
            (H.comp (iinv (hε X)) (H.comp (ap (Q.obj X)) (iinv (hGq X))))) := rfl
      _ = H.comp (H.comp (γD.map (F.map (Q.map f))) (γD.map (F.map (Q.map (qa X)))))
            (H.comp (iinv (hε X)) (H.comp (ap (Q.obj X)) (iinv (hGq X)))) := (H.assoc _ _ _).symm
      _ = H.comp (H.comp (γD.map (F.map (Q.map (qa Y)))) (γD.map (F.map (Q.map (Q.map f)))))
            (H.comp (iinv (hε X)) (H.comp (ap (Q.obj X)) (iinv (hGq X)))) :=
          congrArg (fun k => H.comp k _) a4.symm
      _ = H.comp (γD.map (F.map (Q.map (qa Y)))) (H.comp (H.comp (γD.map (F.map (Q.map (Q.map f)))) (iinv (hε X)))
            (H.comp (ap (Q.obj X)) (iinv (hGq X)))) := by simp only [H.assoc]
      _ = H.comp (γD.map (F.map (Q.map (qa Y)))) (H.comp (H.comp (iinv (hε Y)) (γD.map (F.map (Q.map f))))
            (H.comp (ap (Q.obj X)) (iinv (hGq X)))) :=
          congrArg (fun k => H.comp _ (H.comp k _)) a3.symm
      _ = H.comp (γD.map (F.map (Q.map (qa Y)))) (H.comp (iinv (hε Y))
            (H.comp (H.comp (γD.map (F.map (Q.map f))) (ap (Q.obj X))) (iinv (hGq X)))) := by
          simp only [H.assoc]
      _ = H.comp (γD.map (F.map (Q.map (qa Y)))) (H.comp (iinv (hε Y))
            (H.comp (H.comp (ap (Q.obj Y)) (G.map (Q.map f))) (iinv (hGq X)))) :=
          congrArg (fun k => H.comp _ (H.comp _ (H.comp k _))) a2.symm
      _ = H.comp (γD.map (F.map (Q.map (qa Y)))) (H.comp (iinv (hε Y))
            (H.comp (ap (Q.obj Y)) (H.comp (G.map (Q.map f)) (iinv (hGq X))))) := by rw [H.assoc]
      _ = H.comp (γD.map (F.map (Q.map (qa Y)))) (H.comp (iinv (hε Y))
            (H.comp (ap (Q.obj Y)) (H.comp (iinv (hGq Y)) (G.map f)))) :=
          congrArg (fun k => H.comp _ (H.comp _ (H.comp _ k))) a1.symm
      _ = H.comp (th Y) (G.map f) := by
          show _ = H.comp (H.comp (γD.map (F.map (Q.map (qa Y)))) (H.comp (iinv (hε Y))
            (H.comp (ap (Q.obj Y)) (iinv (hGq Y))))) (G.map f)
          simp only [H.assoc]
  let θ : NatTrans G (fcomp γD (fcomp F Q)) := ⟨th, fun f => thnat f⟩
  refine ⟨θ, ?_, fun θ' h => nt_ext (fun X => char θ' h X)⟩
  apply nt_ext; intro X
  have b1 : H.comp (γD.map (F.map (qa X))) (γD.map (F.map (Q.map (qa X)))) =
      H.comp (γD.map (F.map (qa X))) (γD.map (F.map (qa (Q.obj X)))) := by
    have qn3 : C.cat.comp (qa X) (qa (Q.obj X)) = C.cat.comp (qa X) (Q.map (qa X)) :=
      q.naturality (q.app X)
    exact ((gf_comp F γD _ _).symm.trans ((congrArg (fun k => γD.map (F.map k)) qn3).trans (gf_comp F γD _ _))).symm
  have b2 : H.comp (γD.map (F.map (qa X))) (ap (Q.obj X)) = H.comp (ap X) (G.map (qa X)) :=
    α.naturality (qa X)
  calc (H.comp (γD.map (F.map (qa X))) (th X) : H.Hom (G.obj X) (γD.obj (F.obj X)))
      = H.comp (H.comp (γD.map (F.map (qa X))) (γD.map (F.map (Q.map (qa X)))))
          (H.comp (iinv (hε X)) (H.comp (ap (Q.obj X)) (iinv (hGq X)))) := (H.assoc _ _ _).symm
    _ = H.comp (H.comp (γD.map (F.map (qa X))) (γD.map (F.map (qa (Q.obj X)))))
          (H.comp (iinv (hε X)) (H.comp (ap (Q.obj X)) (iinv (hGq X)))) := congrArg (fun k => H.comp k _) b1
    _ = H.comp (γD.map (F.map (qa X))) (H.comp (H.comp (γD.map (F.map (qa (Q.obj X)))) (iinv (hε X)))
          (H.comp (ap (Q.obj X)) (iinv (hGq X)))) := by simp only [H.assoc]
    _ = H.comp (γD.map (F.map (qa X))) (H.comp (H.id _) (H.comp (ap (Q.obj X)) (iinv (hGq X)))) :=
          congrArg (fun k => H.comp _ (H.comp k _)) (comp_iinv (hε X))
    _ = H.comp (H.comp (γD.map (F.map (qa X))) (ap (Q.obj X))) (iinv (hGq X)) := by
          rw [H.id_comp, H.assoc]
    _ = H.comp (H.comp (ap X) (G.map (qa X))) (iinv (hGq X)) := congrArg (fun k => H.comp k _) b2
    _ = ap X := by rw [H.assoc, comp_iinv, H.comp_id]

theorem tld_unique (L₁ L₂ : Functor C.cat H) (ε₁ : NatTrans L₁ (fcomp γD F))
    (ε₂ : NatTrans L₂ (fcomp γD F)) (h₁ : IsTotalLeftDerived C D F γD L₁ ε₁)
    (h₂ : IsTotalLeftDerived C D F γD L₂ ε₂) : Nonempty (NatIso L₁ L₂) := by
  obtain ⟨a, ha, _⟩ := h₂.2 L₁ h₁.1 ε₁
  obtain ⟨b, hb, _⟩ := h₁.2 L₂ h₂.1 ε₂
  obtain ⟨c, _, hc⟩ := h₁.2 L₁ h₁.1 ε₁
  obtain ⟨d, _, hd⟩ := h₂.2 L₂ h₂.1 ε₂
  let idT : ∀ (L : Functor C.cat H), NatTrans L L := fun L => ⟨fun X => H.id _, fun f => by rw [H.id_comp, H.comp_id]⟩
  have e1 : vcomp b a = c := hc _ (by
    apply nt_ext; intro X
    show H.comp (ε₁.app X) (H.comp (b.app X) (a.app X)) = ε₁.app X
    rw [← H.assoc]
    have := congrArg (fun k => NatTrans.app k X) hb
    have h2 := congrArg (fun k => NatTrans.app k X) ha
    simp only [vcomp] at this h2
    rw [this, h2])
  have e2 : idT L₁ = c := hc _ (by apply nt_ext; intro X; exact H.comp_id _)
  have e3 : vcomp a b = d := hd _ (by
    apply nt_ext; intro X
    show H.comp (ε₂.app X) (H.comp (a.app X) (b.app X)) = ε₂.app X
    rw [← H.assoc]
    have := congrArg (fun k => NatTrans.app k X) ha
    have h2 := congrArg (fun k => NatTrans.app k X) hb
    simp only [vcomp] at this h2
    rw [this, h2])
  have e4 : idT L₂ = d := hd _ (by apply nt_ext; intro X; exact H.comp_id _)
  exact ⟨⟨a, b, fun X => congrArg (fun k => NatTrans.app k X) (e1.trans e2.symm),
    fun X => congrArg (fun k => NatTrans.app k X) (e3.trans e4.symm)⟩⟩

end p1

theorem part1 :
    (∀ (C : HomotopicalCat.{1}) (D : HomotopicalCat.{1})
       (F : Functor C.cat D.cat) (H : Cat.{1}) (γD : Functor D.cat H),
       InvertsW D γD →
       (∀ (defm : LeftDeformation C D F),
         IsTotalLeftDerived C D F γD (fcomp γD (fcomp F defm.Q))
           (whiskerLeft γD (whiskerLeft F defm.q))) ∧
       (∀ (L₁ L₂ : Functor C.cat H) (ε₁ : NatTrans L₁ (fcomp γD F))
          (ε₂ : NatTrans L₂ (fcomp γD F)),
          IsTotalLeftDerived C D F γD L₁ ε₁ →
          IsTotalLeftDerived C D F γD L₂ ε₂ →
          Nonempty (NatIso L₁ L₂))) :=
  fun C D F H γD hγ => ⟨fun defm => deformation C D F γD hγ defm,
    fun L₁ L₂ ε₁ ε₂ h₁ h₂ => tld_unique C D F γD L₁ L₂ ε₁ ε₂ h₁ h₂⟩

end D234
end OMA.S_mo_450693
namespace OMA.S_mo_450693
namespace D234

/-! ## Part 2b: the bar augmentation is a simplicial homotopy equivalence -/

theorem nerve_ext' {D : Cat.{0}} {n : Nat} (σ τ : NerveSimplex D n) (ho : ∀ i, σ.obj i = τ.obj i)
    (ha : ∀ (i j : Fin (n + 1)) (h : i.val ≤ j.val), HEq (σ.arr h) (τ.arr h)) : σ = τ := by
  cases σ with | mk so sa si sc => cases τ with | mk to ta ti tc =>
  have : so = to := funext ho
  subst this
  have : @sa = @ta := by
    funext i j h
    exact eq_of_heq (ha i j h)
  subst this; rfl

section bar
variable {C : Cat.{0}} (X : Functor C SSetCat) (β : C.Obj)

theorem bar_ext {n : Nat} {s₁ s₂ : BarSimplex X β n} (hN : s₁.nerve = s₂.nerve)
    (hT : HEq s₁.target s₂.target) (hV : HEq s₁.val s₂.val) : s₁ = s₂ := by
  cases s₁ with | mk n1 t1 v1 => cases s₂ with | mk n2 t2 v2 =>
  cases hN
  cases hT
  cases hV
  rfl

def secM : SSetMap (X.obj β) (barObj X β) where
  app := fun n x => ⟨cnS (D := opCat C) β n, C.id β, x⟩
  naturality := fun {m n} θ x => by
    apply bar_ext
    · rfl
    · exact heq_of_eq (C.id_comp _).symm
    · apply heq_of_eq
      show (X.obj β).map θ x = (X.obj β).map θ ((X.map (C.id β)).app n x)
      rw [X.map_id]; rfl

theorem aug_sec : SSetCat.comp (barAugApp X β) (secM X β) = SSetCat.id (X.obj β) := by
  apply smap_ext; intro n x
  show (X.map (C.comp (C.id β) (C.id β))).app n x = x
  rw [C.id_comp, X.map_id]; rfl

/-- splice data -/
def spA {ci cj : C.Obj} (zi zj : Bool) (hz : zj = true → zi = true) (cij : C.Hom cj ci) (tj : C.Hom cj β) :
    C.Hom (cond zj β cj) (cond zi β ci) :=
  match zi, zj, hz with
  | true, true, _ => C.id β
  | true, false, _ => tj
  | false, false, _ => cij
  | false, true, hz => absurd (hz rfl) (by decide)

def spT {c0 : C.Obj} (z0 : Bool) (t : C.Hom c0 β) : C.Hom (cond z0 β c0) β :=
  match z0 with
  | true => C.id β
  | false => t

def spV {cn : C.Obj} {n : Nat} (zn : Bool) (tn : C.Hom cn β) (x : (X.obj cn).obj n) : (X.obj (cond zn β cn)).obj n :=
  match zn with
  | true => (X.map tn).app n x
  | false => x

def zf {n : Nat} (φ : SimplexHom n 1) (i : Fin (n + 1)) : Bool := (φ.toFun i).val == 0

theorem zf_mono {n : Nat} (φ : SimplexHom n 1) {i j : Fin (n + 1)} (h : i.val ≤ j.val) :
    zf φ j = true → zf φ i = true := by
  unfold zf
  intro hj
  have := φ.mono h
  simp only [beq_iff_eq] at hj ⊢
  omega

def f0 (n : Nat) : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
def fl (n : Nat) : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩

/-- the spliced nerve -/
def spN {n : Nat} (s : BarSimplex X β n) (φ : SimplexHom n 1) : NerveSimplex (opCat C) n where
  obj := fun i => cond (zf φ i) β (s.nerve.obj i)
  arr := fun {i j} h => spA β (zf φ i) (zf φ j) (zf_mono φ h) (s.nerve.arr h)
    (C.comp s.target (s.nerve.arr (i := f0 n) (j := j) (Nat.zero_le _)))
  arr_id := fun i => by
    show spA β (zf φ i) (zf φ i) _ _ _ = C.id _
    generalize zf_mono φ (Nat.le_refl i.val) = hz
    revert hz
    cases zf φ i
    · intro hz; exact s.nerve.arr_id i
    · intro hz; rfl
  arr_comp := fun {i j k} hij hjk => by
    show C.comp (spA β (zf φ i) (zf φ j) _ _ _) (spA β (zf φ j) (zf φ k) _ _ _) = spA β (zf φ i) (zf φ k) _ _ _
    generalize zf_mono φ hij = h1
    generalize zf_mono φ hjk = h2
    generalize zf_mono φ (Nat.le_trans hij hjk) = h3
    revert h1 h2 h3
    cases zf φ i <;> cases zf φ j <;> cases zf φ k <;> intro h1 h2 h3
    · exact s.nerve.arr_comp hij hjk
    · exact absurd (h2 rfl) (by decide)
    · exact absurd (h1 rfl) (by decide)
    · exact absurd (h1 rfl) (by decide)
    · show C.comp (C.comp s.target (s.nerve.arr _)) (s.nerve.arr hjk) = C.comp s.target (s.nerve.arr _)
      exact (C.assoc _ _ _).trans (congrArg (C.comp s.target) (s.nerve.arr_comp (i := f0 n) (Nat.zero_le _) hjk))
    · exact absurd (h2 rfl) (by decide)
    · exact C.id_comp _
    · exact C.id_comp _

def spS {n : Nat} (s : BarSimplex X β n) (φ : SimplexHom n 1) : BarSimplex X β n where
  nerve := spN X β s φ
  target := spT β (zf φ (f0 n)) s.target
  val := spV X β (zf φ (fl n)) (C.comp s.target (s.nerve.arr (i := f0 n) (j := fl n) (Nat.zero_le _))) s.val

end bar


section bar2
variable {C : Cat.{0}} (X : Functor C SSetCat) (β : C.Obj)

theorem xcomp {a b c : C.Obj} (g : C.Hom b c) (h : C.Hom a b) {n : Nat} (y : (X.obj a).obj n) :
    (X.map g).app n ((X.map h).app n y) = (X.map (C.comp g h)).app n y := by
  rw [X.map_comp]; rfl

theorem xid {a : C.Obj} {n : Nat} (y : (X.obj a).obj n) : (X.map (C.id a)).app n y = y := by
  rw [X.map_id]; rfl

def HM : SSetMap (ssetProd (barObj X β) (stdSimplex 1)) (barObj X β) where
  app := fun n p => spS X β p.1 p.2
  naturality := fun {m n} θ p => by
    obtain ⟨s, φ⟩ := p
    obtain ⟨c, t, x⟩ := s
    apply bar_ext
    · apply nerve_ext'
      · intro i; rfl
      intro i j h
      apply heq_of_eq
      show spA β (zf φ (θ.toFun i)) (zf φ (θ.toFun j)) _ (c.arr (θ.mono h))
          (C.comp (C.comp t (c.arr (i := f0 n) (j := θ.toFun (f0 m)) (Nat.zero_le _))) (c.arr (θ.mono (i := f0 m) (j := j) (Nat.zero_le _)))) =
        spA β (zf φ (θ.toFun i)) (zf φ (θ.toFun j)) _ (c.arr (θ.mono h)) (C.comp t (c.arr (i := f0 n) (j := θ.toFun j) (Nat.zero_le _)))
      congr 1
      exact (C.assoc _ _ _).trans (congrArg (C.comp t) (c.arr_comp _ _))
    · apply heq_of_eq
      show spT β (zf φ (θ.toFun (f0 m))) (C.comp t (c.arr (i := f0 n) (j := θ.toFun (f0 m)) (Nat.zero_le _))) =
        C.comp (spT β (zf φ (f0 n)) t) (spA β (zf φ (f0 n)) (zf φ (θ.toFun (f0 m))) (zf_mono φ (Nat.zero_le _))
          (c.arr (i := f0 n) (j := θ.toFun (f0 m)) (Nat.zero_le _)) (C.comp t (c.arr (i := f0 n) (j := θ.toFun (f0 m)) (Nat.zero_le _))))
      generalize zf_mono φ (i := f0 n) (j := θ.toFun (f0 m)) (Nat.zero_le _) = hz
      revert hz
      cases zf φ (f0 n) <;> cases zf φ (θ.toFun (f0 m)) <;> intro hz
      · rfl
      · exact absurd (hz rfl) (by decide)
      · exact (C.id_comp _).symm
      · exact (C.id_comp _).symm
    · apply heq_of_eq
      have key : C.comp (C.comp (C.comp t (c.arr (i := f0 n) (j := θ.toFun (f0 m)) (Nat.zero_le _)))
            (c.arr (θ.mono (i := f0 m) (j := fl m) (Nat.zero_le _))))
            (c.arr (i := θ.toFun (fl m)) (j := fl n) (Nat.le_of_lt_succ (θ.toFun (fl m)).isLt)) =
          C.comp t (c.arr (i := f0 n) (j := fl n) (Nat.zero_le _)) := by
        exact (C.assoc _ _ _).trans ((C.assoc _ _ _).trans (congrArg (C.comp t)
          ((congrArg (C.comp _) (c.arr_comp _ _)).trans (c.arr_comp _ _))))
      show spV X β (zf φ (θ.toFun (fl m)))
          (C.comp (C.comp t (c.arr (i := f0 n) (j := θ.toFun (f0 m)) (Nat.zero_le _))) (c.arr (θ.mono (i := f0 m) (j := fl m) (Nat.zero_le _))))
          ((X.obj (c.obj (θ.toFun (fl m)))).map θ ((X.map (c.arr (i := θ.toFun (fl m)) (j := fl n) (Nat.le_of_lt_succ (θ.toFun (fl m)).isLt))).app n x)) =
        (X.obj (cond (zf φ (θ.toFun (fl m))) β (c.obj (θ.toFun (fl m))))).map θ
          ((X.map (spA β (zf φ (θ.toFun (fl m))) (zf φ (fl n)) (zf_mono φ (Nat.le_of_lt_succ (θ.toFun (fl m)).isLt))
            (c.arr (i := θ.toFun (fl m)) (j := fl n) (Nat.le_of_lt_succ (θ.toFun (fl m)).isLt))
            (C.comp t (c.arr (i := f0 n) (j := fl n) (Nat.zero_le _))))).app n
            (spV X β (zf φ (fl n)) (C.comp t (c.arr (i := f0 n) (j := fl n) (Nat.zero_le _))) x))
      generalize zf_mono φ (i := θ.toFun (fl m)) (j := fl n) (Nat.le_of_lt_succ (θ.toFun (fl m)).isLt) = hz
      revert hz key
      cases zf φ (θ.toFun (fl m)) <;> cases zf φ (fl n) <;> intro key hz
      · rfl
      · exact absurd (hz rfl) (by decide)
      · exact ((X.map _).naturality θ _).trans (congrArg ((X.obj β).map θ)
          ((xcomp X _ _ _).trans (congrArg (fun g => (X.map g).app n x) key)))
      · exact ((X.map _).naturality θ _).trans (congrArg ((X.obj β).map θ)
          (((xcomp X _ _ _).trans (congrArg (fun g => (X.map g).app n x) key)).trans (xid X _).symm))

theorem barAug_he : IsSimplicialHomotopyEquiv (barAugApp X β) := by
  refine ⟨secM X β, ⟨HM X β, ?_, ?_⟩, ?_⟩
  · apply smap_ext; intro n s
    rfl
  · apply smap_ext; intro n s
    rfl
  · rw [aug_sec]; exact homot_id _

end bar2

end D234
end OMA.S_mo_450693
namespace OMA.S_mo_450693
namespace D234

/-! ## Part 2a: colim of the bar replacement is Hirschhorn's coequalizer -/

section iso
variable {C : Cat.{0}}

def mkUN {a : C.Obj} {n : Nat} (o : Fin (n + 1) → C.Obj) (f : ∀ i, C.Hom a (o i))
    (A : ∀ {i j : Fin (n + 1)}, i.val ≤ j.val → C.Hom (o j) (o i))
    (hA : ∀ {i j : Fin (n + 1)} (h : i.val ≤ j.val), C.comp (A h) (f j) = f i)
    (hid : ∀ i : Fin (n + 1), A (Nat.le_refl i.val) = C.id (o i))
    (hc : ∀ {i j k : Fin (n + 1)} (hij : i.val ≤ j.val) (hjk : j.val ≤ k.val),
      C.comp (A hij) (A hjk) = A (Nat.le_trans hij hjk)) :
    NerveSimplex (opCat (UnderCat C a)) n where
  obj := fun i => ⟨o i, f i⟩
  arr := fun h => ⟨A h, hA h⟩
  arr_id := fun i => Subtype.ext (hid i)
  arr_comp := fun hij hjk => Subtype.ext (hc hij hjk)

theorem mkUN_congr {a : C.Obj} {n : Nat} (o : Fin (n + 1) → C.Obj) (f g : ∀ i, C.Hom a (o i))
    (A : ∀ {i j : Fin (n + 1)}, i.val ≤ j.val → C.Hom (o j) (o i))
    (hA : ∀ {i j : Fin (n + 1)} (h : i.val ≤ j.val), C.comp (A h) (f j) = f i)
    (hA' : ∀ {i j : Fin (n + 1)} (h : i.val ≤ j.val), C.comp (A h) (g j) = g i)
    (hid : ∀ i : Fin (n + 1), A (Nat.le_refl i.val) = C.id (o i))
    (hc : ∀ {i j k : Fin (n + 1)} (hij : i.val ≤ j.val) (hjk : j.val ≤ k.val),
      C.comp (A hij) (A hjk) = A (Nat.le_trans hij hjk))
    (hfg : ∀ i, f i = g i) : mkUN o f A hA hid hc = mkUN o g A hA' hid hc := by
  have : f = g := funext hfg
  subst this; rfl

/-- the under-nerve of a chain, based at its last vertex -/
def ucN {n : Nat} (c : NerveSimplex (opCat C) n) : NerveSimplex (opCat (UnderCat C (c.obj (fl n)))) n :=
  mkUN c.obj (fun i => c.arr (i := i) (j := fl n) (Nat.le_of_lt_succ i.isLt)) (fun h => c.arr h)
    (fun h => c.arr_comp h _) (fun i => c.arr_id i) (fun hij hjk => c.arr_comp hij hjk)

theorem un_ext {a : C.Obj} {n : Nat} (σ τ : NerveSimplex (opCat (UnderCat C a)) n)
    (h1 : ∀ i, (σ.obj i).1 = (τ.obj i).1) (h2 : ∀ i, HEq (σ.obj i).2 (τ.obj i).2)
    (h3 : ∀ (i j : Fin (n + 1)) (h : i.val ≤ j.val), HEq (σ.arr h).1 (τ.arr h).1) : σ = τ := by
  cases σ with | mk so sa si sc => cases τ with | mk to ta ti tc =>
  have : so = to := funext fun i => Sigma.ext (h1 i) (h2 i)
  subst this
  have : @sa = @ta := by
    funext i j h
    exact Subtype.ext (eq_of_heq (h3 i j h))
  subst this; rfl

variable (X : Functor C SSetCat)

def phiF (n : Nat) (s : Σ β : C.Obj, BarSimplex X β n) : (hirschhornHocolim X).obj n :=
  Quot.mk _ ⟨s.2.nerve.obj (fl n), s.2.val, ucN s.2.nerve⟩

def phiM : SSetMap (ssetColim (barReplacement X)) (hirschhornHocolim X) where
  app := fun n => Quot.lift (phiF X n) (by
    rintro ⟨a, s⟩ ⟨b, s'⟩ ⟨σ, hσ⟩
    change (barObjMap X σ).app n s = s' at hσ
    rw [← hσ]; rfl)
  naturality := fun {m n} θ q => by
    induction q using Quot.ind with | _ s =>
    obtain ⟨β, c, t, x⟩ := s
    show phiF X m ⟨β, (barObj X β).map θ ⟨c, t, x⟩⟩ = (hirschhornHocolim X).map θ (phiF X n ⟨β, ⟨c, t, x⟩⟩)
    apply Quot.sound
    refine ⟨c.arr (i := θ.toFun (fl m)) (j := fl n) (Nat.le_of_lt_succ (θ.toFun (fl m)).isLt), ?_, ?_⟩
    · exact ((X.map _).naturality θ x).symm
    · apply un_ext
      · intro i; rfl
      · intro i; exact heq_of_eq (c.arr_comp _ _).symm
      · intro i j h; rfl

def psiF (n : Nat) (s : Σ α : C.Obj, (X.obj α).obj n × NerveSimplex (opCat (UnderCat C α)) n) :
    (ssetColim (barReplacement X)).obj n :=
  Quot.mk _ ⟨(s.2.2.obj (f0 n)).1,
    ⟨⟨fun i => (s.2.2.obj i).1, fun h => (s.2.2.arr h).1, fun i => congrArg Subtype.val (s.2.2.arr_id i),
      fun hij hjk => congrArg Subtype.val (s.2.2.arr_comp hij hjk)⟩,
     C.id _, (X.map (s.2.2.obj (fl n)).2).app n s.2.1⟩⟩

theorem xcomp' {a b c : C.Obj} (g : C.Hom b c) (h : C.Hom a b) {n : Nat} (y : (X.obj a).obj n) :
    (X.map g).app n ((X.map h).app n y) = (X.map (C.comp g h)).app n y := by
  rw [X.map_comp]; rfl

def psiM : SSetMap (hirschhornHocolim X) (ssetColim (barReplacement X)) where
  app := fun n => Quot.lift (psiF X n) (by
    rintro ⟨a, x, τ⟩ ⟨b, y, τ'⟩ ⟨σ, hx, hτ⟩
    simp only [] at σ hx hτ
    subst hx; subst hτ
    show Quot.mk _ _ = Quot.mk _ _
    congr 2
    apply bar_ext
    · rfl
    · rfl
    · exact heq_of_eq ((xcomp' X _ _ _))
    )
  naturality := fun {m n} θ q => by
    induction q using Quot.ind with | _ s =>
    obtain ⟨α, x, τ⟩ := s
    apply Quot.sound
    refine ⟨(τ.arr (i := f0 n) (j := θ.toFun (f0 m)) (Nat.zero_le _)).1, ?_⟩
    apply bar_ext
    · rfl
    · exact heq_of_eq ((C.comp_id _).trans (C.id_comp _).symm)
    · apply heq_of_eq
      exact ((X.map _).naturality θ x).trans (congrArg ((X.obj _).map θ)
        ((congrArg (fun g => (X.map g).app n x) (τ.arr (i := θ.toFun (fl m)) (j := fl n) (Nat.le_of_lt_succ (θ.toFun (fl m)).isLt)).2.symm).trans
          (xcomp' X _ _ x).symm))

theorem phi_psi : SSetCat.comp (phiM X) (psiM X) = SSetCat.id (hirschhornHocolim X) := by
  apply smap_ext; intro n q
  induction q using Quot.ind with | _ s =>
  obtain ⟨α, x, τ⟩ := s
  apply Quot.sound
  refine ⟨(τ.obj (fl n)).2, rfl, ?_⟩
  apply un_ext
  · intro i; rfl
  · intro i; exact heq_of_eq ((τ.arr (i := i) (j := fl n) (Nat.le_of_lt_succ i.isLt)).2).symm
  · intro i j h; rfl

theorem psi_phi' : SSetCat.comp (psiM X) (phiM X) = SSetCat.id (ssetColim (barReplacement X)) := by
  apply smap_ext; intro n q
  induction q using Quot.ind with | _ s =>
  obtain ⟨β, c, t, x⟩ := s
  apply Quot.sound
  refine ⟨t, ?_⟩
  apply bar_ext
  · rfl
  · exact heq_of_eq (C.comp_id t)
  · apply heq_of_eq
    show (X.map (c.arr (i := fl n) (j := fl n) _)).app n x = x
    rw [c.arr_id]; exact xid X x

theorem part2 : ∀ (C : Cat.{0}) (X : Functor C SSetCat),
       Nonempty (Iso SSetCat (ssetColim (barReplacement X)) (hirschhornHocolim X)) ∧
       ∀ β : C.Obj, IsSimplicialHomotopyEquiv ((barAug X).app β) :=
  fun _ X => ⟨⟨⟨phiM X, psiM X, psi_phi' X, phi_psi X⟩⟩, fun β => barAug_he X β⟩

end iso

end D234
end OMA.S_mo_450693
namespace OMA.S_mo_450693
namespace D234

/-! ## Part 3 preparations: generic splice of two chains -/

def gspA {D : Cat.{0}} {Bi Bj Ci Cj : D.Obj} (zi zj : Bool) (hz : zj = true → zi = true)
    (bij : D.Hom Bj Bi) (mix : D.Hom Cj Bi) (cij : D.Hom Cj Ci) : D.Hom (cond zj Bj Cj) (cond zi Bi Ci) :=
  match zi, zj, hz with
  | true, true, _ => bij
  | true, false, _ => mix
  | false, false, _ => cij
  | false, true, hz => absurd (hz rfl) (by decide)

theorem zfm {n : Nat} (φ : SimplexHom n 1) (i j : Fin (n + 1)) (h : i.val ≤ j.val) :
    zf φ j = true → zf φ i = true := zf_mono φ h

theorem asc4 {C : Cat.{0}} {A B0 B1 B2 B3 E : C.Obj} (τ2 : C.Hom A E) (t : C.Hom B0 A) (a : C.Hom B1 B0)
    (b : C.Hom B2 B1) (σ : C.Hom B3 B2) (c03 : C.Hom B3 B0) (h : C.comp a (C.comp b σ) = c03) :
    C.comp τ2 (C.comp t c03) = C.comp (C.comp τ2 (C.comp (C.comp t a) b)) σ := by
  rw [← h]; simp only [C.assoc]

theorem asc3 {C : Cat.{0}} {A B0 B1 B2 E : C.Obj} (τ2 : C.Hom A E) (t : C.Hom B0 A) (a : C.Hom B1 B0)
    (b : C.Hom B2 B1) (c02 : C.Hom B2 B0) (h : C.comp a b = c02) :
    C.comp τ2 (C.comp t c02) = C.comp τ2 (C.comp (C.comp t a) b) := by
  rw [← h, C.assoc]

theorem asc3' {C : Cat.{0}} {A A' B E W : C.Obj} (τ2 : C.Hom A' E) (ρ : C.Hom A A') (t : C.Hom B A)
    (u : C.Hom W B) : C.comp τ2 (C.comp (C.comp ρ t) u) = C.comp (C.comp τ2 ρ) (C.comp t u) := by
  simp only [C.assoc]

def spl {D : Cat.{0}} {n : Nat} (z : Fin (n + 1) → Bool)
    (hz : ∀ (i j : Fin (n + 1)), i.val ≤ j.val → z j = true → z i = true)
    (bN cN : NerveSimplex (opCat D) n)
    (mix : ∀ {i j : Fin (n + 1)}, i.val ≤ j.val → D.Hom (cN.obj j) (bN.obj i))
    (ml : ∀ {i j k : Fin (n + 1)} (hij : i.val ≤ j.val) (hjk : j.val ≤ k.val),
      D.comp (bN.arr hij) (mix hjk) = mix (Nat.le_trans hij hjk))
    (mr : ∀ {i j k : Fin (n + 1)} (hij : i.val ≤ j.val) (hjk : j.val ≤ k.val),
      D.comp (mix hij) (cN.arr hjk) = mix (Nat.le_trans hij hjk)) : NerveSimplex (opCat D) n where
  obj := fun i => cond (z i) (bN.obj i) (cN.obj i)
  arr := fun {i j} h => gspA (z i) (z j) (hz i j h) (bN.arr h) (mix h) (cN.arr h)
  arr_id := fun i => by
    show gspA (z i) (z i) _ _ _ _ = D.id _
    generalize hz i i (Nat.le_refl i.val) = h
    revert h
    cases z i
    · intro h; exact cN.arr_id i
    · intro h; exact bN.arr_id i
  arr_comp := fun {i j k} hij hjk => by
    show D.comp (gspA (z i) (z j) _ _ _ _) (gspA (z j) (z k) _ _ _ _) = gspA (z i) (z k) _ _ _ _
    generalize hz i j hij = h1
    generalize hz j k hjk = h2
    generalize hz i k (Nat.le_trans hij hjk) = h3
    revert h1 h2 h3
    cases z i <;> cases z j <;> cases z k <;> intro h1 h2 h3
    · exact cN.arr_comp hij hjk
    · exact absurd (h2 rfl) (by decide)
    · exact absurd (h1 rfl) (by decide)
    · exact absurd (h1 rfl) (by decide)
    · exact mr hij hjk
    · exact absurd (h2 rfl) (by decide)
    · exact ml hij hjk
    · exact bN.arr_comp hij hjk


section hh
variable {C : Cat.{0}} (X : Functor C SSetCat)

def mixU {α : C.Obj} {n : Nat} (c : NerveSimplex (opCat C) n) (t : C.Hom (c.obj (f0 n)) α)
    (τ : NerveSimplex (opCat (UnderCat C α)) n) {i j : Fin (n + 1)} (_h : i.val ≤ j.val) :
    (UnderCat C (c.obj (fl n))).Hom ((ucN c).obj j)
      ((underOpPrecompSimplex (C.comp t (c.arr (i := f0 n) (j := fl n) (Nat.zero_le _))) τ).obj i) :=
  ⟨C.comp (τ.obj i).2 (C.comp t (c.arr (i := f0 n) (j := j) (Nat.zero_le _))),
    (C.assoc _ _ _).trans (congrArg (C.comp _) ((C.assoc _ _ _).trans (congrArg (C.comp t) (c.arr_comp _ _))))⟩

def hspl {α : C.Obj} {n : Nat} (c : NerveSimplex (opCat C) n) (t : C.Hom (c.obj (f0 n)) α)
    (τ : NerveSimplex (opCat (UnderCat C α)) n) (φ : SimplexHom n 1) :
    NerveSimplex (opCat (UnderCat C (c.obj (fl n)))) n :=
  spl (zf φ) (zfm φ) (underOpPrecompSimplex (C.comp t (c.arr (i := f0 n) (j := fl n) (Nat.zero_le _))) τ)
    (ucN c) (mixU c t τ)
    (fun hij hjk => Subtype.ext ((C.assoc _ _ _).symm.trans (congrArg (fun g => C.comp g _) (τ.arr hij).2)))
    (fun hij hjk => Subtype.ext ((C.assoc _ _ _).trans (congrArg (C.comp _) ((C.assoc _ _ _).trans
      (congrArg (C.comp t) (c.arr_comp _ _))))))

def HhF (n : Nat) (s : Σ α : C.Obj, ((barReplacement X).obj α).obj n × NerveSimplex (opCat (UnderCat C α)) n)
    (φ : SimplexHom n 1) : (hirschhornHocolim X).obj n :=
  Quot.mk _ ⟨s.2.1.nerve.obj (fl n), s.2.1.val, hspl s.2.1.nerve s.2.1.target s.2.2 φ⟩

theorem hspl_resp {α α' : C.Obj} {n : Nat} (c : NerveSimplex (opCat C) n) (t : C.Hom (c.obj (f0 n)) α)
    (ρ : C.Hom α α') (τ : NerveSimplex (opCat (UnderCat C α')) n) (φ : SimplexHom n 1) :
    hspl c (C.comp ρ t) τ φ = hspl c t (underOpPrecompSimplex ρ τ) φ := by
  apply un_ext
  · intro i
    show (cond (zf φ i) (_ : Σ β : C.Obj, C.Hom (c.obj (fl n)) β) _).1 = (cond (zf φ i) (_ : Σ β : C.Obj, C.Hom (c.obj (fl n)) β) _).1
    cases zf φ i <;> rfl
  · intro i
    show HEq (cond (zf φ i) (_ : Σ β : C.Obj, C.Hom (c.obj (fl n)) β) _).2 (cond (zf φ i) (_ : Σ β : C.Obj, C.Hom (c.obj (fl n)) β) _).2
    cases zf φ i
    · exact HEq.rfl
    · exact heq_of_eq ((congrArg (C.comp _) (C.assoc _ _ _)).trans (C.assoc _ _ _).symm)
  · intro i j h
    show HEq (gspA (D := UnderCat C (c.obj (fl n))) (zf φ i) (zf φ j) _ _ _ _).1 (gspA (D := UnderCat C (c.obj (fl n))) (zf φ i) (zf φ j) _ _ _ _).1
    generalize zfm φ i j h = hz
    revert hz
    cases zf φ i <;> cases zf φ j <;> intro hz
    · exact HEq.rfl
    · exact absurd (hz rfl) (by decide)
    · exact heq_of_eq (asc3' _ _ _ _)
    · exact HEq.rfl

theorem hspl_nat {α : C.Obj} {m n : Nat} (θ : SimplexHom m n) (c : NerveSimplex (opCat C) n)
    (t : C.Hom (c.obj (f0 n)) α) (τ : NerveSimplex (opCat (UnderCat C α)) n) (φ : SimplexHom n 1) :
    nerveSimplexMap θ (hspl c t τ φ) =
      underOpPrecompSimplex (C := C) (α := c.obj (fl n)) (α' := c.obj (θ.toFun (fl m)))
        (c.arr (i := θ.toFun (fl m)) (j := fl n) (Nat.le_of_lt_succ (θ.toFun (fl m)).isLt))
        (hspl (nerveSimplexMap θ c) (C.comp t (c.arr (i := f0 n) (j := θ.toFun (f0 m)) (Nat.zero_le _)))
          (nerveSimplexMap θ τ) (simplexComp φ θ)) := by
  have arrc : ∀ {i j k : Fin (n + 1)} (hij : i.val ≤ j.val) (hjk : j.val ≤ k.val),
      C.comp (c.arr hij) (c.arr hjk) = c.arr (Nat.le_trans hij hjk) := fun hij hjk => c.arr_comp hij hjk
  apply un_ext
  · intro i
    show (cond (zf φ (θ.toFun i)) (_ : Σ β : C.Obj, C.Hom (c.obj (fl n)) β) _).1 = (cond (zf φ (θ.toFun i)) (_ : Σ β : C.Obj, C.Hom (c.obj (θ.toFun (fl m))) β) _).1
    cases zf φ (θ.toFun i) <;> rfl
  · intro i
    show HEq (cond (zf φ (θ.toFun i)) (_ : Σ β : C.Obj, C.Hom (c.obj (fl n)) β) _).2 (C.comp (cond (zf φ (θ.toFun i)) (_ : Σ β : C.Obj, C.Hom (c.obj (θ.toFun (fl m))) β) _).2 _)
    cases zf φ (θ.toFun i)
    · exact heq_of_eq (arrc _ _).symm
    · exact heq_of_eq (asc4 _ _ _ _ _ _ ((congrArg (C.comp _) (arrc _ _)).trans (arrc _ _)))
  · intro i j h
    show HEq (gspA (D := UnderCat C (c.obj (fl n))) (zf φ (θ.toFun i)) (zf φ (θ.toFun j)) (zfm φ (θ.toFun i) (θ.toFun j) (θ.mono h)) _ _ _).1
      (gspA (D := UnderCat C (c.obj (θ.toFun (fl m)))) (zf φ (θ.toFun i)) (zf φ (θ.toFun j)) (zfm φ (θ.toFun i) (θ.toFun j) (θ.mono h)) _ _ _).1
    generalize zfm φ (θ.toFun i) (θ.toFun j) (θ.mono h) = hz
    revert hz
    cases zf φ (θ.toFun i) <;> cases zf φ (θ.toFun j) <;> intro hz
    · exact HEq.rfl
    · exact absurd (hz rfl) (by decide)
    · exact heq_of_eq (asc3 _ _ _ _ _ (arrc _ _))
    · exact HEq.rfl

def HM3 : SSetMap (ssetProd (hirschhornHocolim (barReplacement X)) (stdSimplex 1)) (hirschhornHocolim X) where
  app := fun n p => Quot.lift (fun s => HhF X n s p.2) (by
    rintro ⟨a, y, τ⟩ ⟨b, y', τ'⟩ ⟨ρ, hy, hτ⟩
    change y = (barObjMap X ρ).app n y' at hy
    change τ' = underOpPrecompSimplex ρ τ at hτ
    rw [hy, hτ]
    obtain ⟨c, t, x⟩ := y'
    exact congrArg (fun N => (Quot.mk (HirschhornRel X n) ⟨c.obj (fl n), x, N⟩ : (hirschhornHocolim X).obj n))
      (hspl_resp c t ρ τ p.2)) p.1
  naturality := fun {m n} θ p => by
    obtain ⟨q, φ⟩ := p
    induction q using Quot.ind with | _ s =>
    obtain ⟨α, ⟨c, t, x⟩, τ⟩ := s
    apply Quot.sound
    refine ⟨c.arr (i := θ.toFun (fl m)) (j := fl n) (Nat.le_of_lt_succ (θ.toFun (fl m)).isLt), ?_, ?_⟩
    · exact ((X.map _).naturality θ x).symm
    · exact hspl_nat θ c t τ φ

theorem HM3_0 : SSetCat.comp (HM3 X) (prodEndpoint _ ⟨0, Nat.zero_lt_succ 1⟩) = hirschhornHocolimMap (barAug X) := by
  apply smap_ext; intro n q
  induction q using Quot.ind with | _ s =>
  obtain ⟨α, ⟨c, t, x⟩, τ⟩ := s
  exact (Quot.sound ⟨C.comp t (c.arr (i := f0 n) (j := fl n) (Nat.zero_le _)), rfl, rfl⟩).symm

theorem HM3_1 : SSetCat.comp (HM3 X) (prodEndpoint _ ⟨1, Nat.lt_succ_self 1⟩) =
    SSetCat.comp (phiM X) (hirschhornToColim (barReplacement X)) := by
  apply smap_ext; intro n q
  induction q using Quot.ind with | _ s =>
  rfl

end hh

end D234
end OMA.S_mo_450693
namespace OMA.S_mo_450693
namespace D234

/-! ## Part 3 -/

section p3
variable {C : Cat.{0}}

def barQ {X Y : Functor C SSetCat} (η : NatTrans X Y) (β : C.Obj) : SSetMap (barObj X β) (barObj Y β) where
  app := fun n s => ⟨s.nerve, s.target, (η.app (s.nerve.obj (fl n))).app n s.val⟩
  naturality := fun {m n} θ s => by
    apply bar_ext
    · rfl
    · rfl
    · apply heq_of_eq
      exact ((η.app _).naturality θ _).trans (congrArg ((Y.obj _).map θ)
        (congrArg (fun k : SSetMap _ _ => k.app n s.val) (η.naturality _).symm))

def Qmap {X Y : Functor C SSetCat} (η : NatTrans X Y) : NatTrans (barReplacement X) (barReplacement Y) where
  app := barQ η
  naturality := fun f => by apply smap_ext; intro n s; rfl

theorem F1 {X Y : Functor C SSetCat} (η : NatTrans X Y) :
    vcomp η (barAug X) = vcomp (barAug Y) (Qmap η) := by
  apply nt_ext; intro β
  apply smap_ext; intro n s
  exact congrArg (fun k : SSetMap _ _ => k.app n s.val) (η.naturality _).symm

theorem F2 {X Y : Functor C SSetCat} (η : NatTrans X Y) :
    SSetCat.comp (hirschhornHocolimMap η) (phiM X) = SSetCat.comp (phiM Y) (ssetColimMap (Qmap η)) := by
  apply smap_ext; intro n q
  induction q using Quot.ind with | _ s =>
  rfl

theorem F3 (X : Functor C SSetCat) :
    SSetCat.comp (hirschhornToColim X) (phiM X) = ssetColimMap (barAug X) := by
  apply smap_ext; intro n q
  induction q using Quot.ind with | _ s =>
  obtain ⟨β, c, t, x⟩ := s
  exact Quot.sound ⟨C.comp t (c.arr (i := f0 n) (j := fl n) (Nat.zero_le _)), rfl⟩

def minH2 (A : SSet) : SSetMap (ssetProd (ssetProd A (stdSimplex 1)) (stdSimplex 1)) (ssetProd A (stdSimplex 1)) where
  app := fun n p => (p.1.1, minH.app n (p.1.2, p.2))
  naturality := fun _ _ => rfl

theorem proj_he (A : SSet) : IsSimplicialHomotopyEquiv (projH A) := by
  refine ⟨prodEndpoint A ⟨0, Nat.zero_lt_succ 1⟩, ⟨minH2 A, ?_, ?_⟩, ⟨projH A, ?_, ?_⟩⟩
  · apply smap_ext; intro n p
    apply Prod.ext
    · rfl
    · apply sh_ext; intro i
      show min _ 0 = 0; omega
  · apply smap_ext; intro n p
    apply Prod.ext
    · rfl
    · apply sh_ext; intro i
      show min (p.2.toFun i).val 1 = (p.2.toFun i).val; have := (p.2.toFun i).isLt; omega
  · apply smap_ext; intro n p; rfl
  · apply smap_ext; intro n p; rfl

theorem gamma_homot (W : ∀ {X Y : SSet}, SSetMap X Y → Prop)
    (W_id : ∀ X : SSet, W (SSetCat.id X))
    (W_comp : ∀ {X Y Z : SSet} {g : SSetMap Y Z} {f : SSetMap X Y}, W g → W f → W (SSetCat.comp g f))
    {H : Cat.{1}} (γ : Functor SSetCat H)
    (hW : ∀ {X Y : SSet} (f : SSetMap X Y), IsSimplicialHomotopyEquiv f → W f)
    (hγ : InvertsW (SSetHomotopical W W_id W_comp) γ)
    {A B : SSet} {f g : SSetMap A B} (h : SimplicialHomotopic f g) : γ.map f = γ.map g := by
  obtain ⟨Hm, h0, h1⟩ := h
  have hp : IsIso H (γ.map (projH A)) := hγ _ (hW _ (proj_he A))
  have e0 : H.comp (γ.map (projH A)) (γ.map (prodEndpoint A ⟨0, Nat.zero_lt_succ 1⟩)) = H.id _ :=
    (γ.map_comp _ _).symm.trans (γ.map_id A)
  have e1 : H.comp (γ.map (projH A)) (γ.map (prodEndpoint A ⟨1, Nat.lt_succ_self 1⟩)) = H.id _ :=
    (γ.map_comp _ _).symm.trans (γ.map_id A)
  have ii : γ.map (prodEndpoint A ⟨0, Nat.zero_lt_succ 1⟩) = γ.map (prodEndpoint A ⟨1, Nat.lt_succ_self 1⟩) :=
    cancel_l hp (e0.trans e1.symm)
  exact ((congrArg γ.map h0).symm.trans (γ.map_comp _ _)).trans ((congrArg (H.comp (γ.map Hm)) ii).trans
    ((γ.map_comp _ _).symm.trans (congrArg γ.map h1)))

theorem part3 :
    ∀ (C : Cat.{0})
       (W : ∀ {X Y : SSet}, SSetMap X Y → Prop)
       (W_id : ∀ X : SSet, W (SSetCat.id X))
       (W_comp : ∀ {X Y Z : SSet} {g : SSetMap Y Z} {f : SSetMap X Y},
         W g → W f → W (SSetCat.comp g f))
       (H : Cat.{1}) (γ : Functor SSetCat H),
       (∀ {X Y : SSet} (f : SSetMap X Y), IsSimplicialHomotopyEquiv f → W f) →
       IsHomotopical (LevelwiseHomotopical C W W_id W_comp) (SSetHomotopical W W_id W_comp)
         (hirschhornHocolimFunctor C) →
       InvertsW (SSetHomotopical W W_id W_comp) γ →
       IsTotalLeftDerived (LevelwiseHomotopical C W W_id W_comp) (SSetHomotopical W W_id W_comp)
         (ssetColimFunctor C) γ
         (fcomp γ (hirschhornHocolimFunctor C))
         (whiskerLeft γ (hirschhornToColimNat C)) := by
  intro C W W_id W_comp H γ hW hhom hγ
  refine ⟨fun η hη => hγ _ (hhom η hη), ?_⟩
  intro G hG α
  have hGq : ∀ X : Functor C SSetCat, IsIso H (G.map (barAug X)) :=
    fun X => hG (barAug X) (fun β => hW _ (barAug_he X β))
  let ap : ∀ X : Functor C SSetCat, H.Hom (G.obj X) (γ.obj (ssetColim X)) := fun X => α.app X
  let th : ∀ X : Functor C SSetCat, H.Hom (G.obj X) (γ.obj (hirschhornHocolim X)) := fun X =>
    H.comp (γ.map (phiM X)) (H.comp (ap (barReplacement X)) (iinv (hGq X)))
  have F4 : ∀ X : Functor C SSetCat, γ.map (hirschhornHocolimMap (barAug X)) =
      H.comp (γ.map (phiM X)) (γ.map (hirschhornToColim (barReplacement X))) := fun X =>
    (gamma_homot W W_id W_comp γ hW hγ ⟨HM3 X, HM3_0 X, HM3_1 X⟩).trans (γ.map_comp _ _)
  have anat : ∀ {X Y : Functor C SSetCat} (η : NatTrans X Y),
      H.comp (γ.map (ssetColimMap η)) (ap X) = H.comp (ap Y) (G.map η) := fun η => α.naturality η
  have char : ∀ θ' : NatTrans G (fcomp γ (hirschhornHocolimFunctor C)),
      vcomp (whiskerLeft γ (hirschhornToColimNat C)) θ' = α → ∀ X, θ'.app X = th X := by
    intro θ' hθ X
    let tp : ∀ X : Functor C SSetCat, H.Hom (G.obj X) (γ.obj (hirschhornHocolim X)) := fun X => θ'.app X
    show tp X = th X
    have h1 : H.comp (γ.map (hirschhornHocolimMap (barAug X))) (tp (barReplacement X)) =
        H.comp (tp X) (G.map (barAug X)) := θ'.naturality (barAug X)
    have h2 : H.comp (γ.map (hirschhornToColim (barReplacement X))) (tp (barReplacement X)) =
        ap (barReplacement X) := congrArg (fun k => NatTrans.app k (barReplacement X)) hθ
    calc tp X = H.comp (tp X) (H.id _) := (H.comp_id _).symm
      _ = H.comp (tp X) (H.comp (G.map (barAug X)) (iinv (hGq X))) :=
          congrArg (H.comp (tp X)) (comp_iinv (hGq X)).symm
      _ = H.comp (H.comp (tp X) (G.map (barAug X))) (iinv (hGq X)) := (H.assoc _ _ _).symm
      _ = H.comp (H.comp (γ.map (hirschhornHocolimMap (barAug X))) (tp (barReplacement X))) (iinv (hGq X)) :=
          congrArg (fun k => H.comp k (iinv (hGq X))) h1.symm
      _ = H.comp (H.comp (H.comp (γ.map (phiM X)) (γ.map (hirschhornToColim (barReplacement X))))
            (tp (barReplacement X))) (iinv (hGq X)) :=
          congrArg (fun k => H.comp (H.comp k (tp (barReplacement X))) (iinv (hGq X))) (F4 X)
      _ = H.comp (H.comp (γ.map (phiM X)) (H.comp (γ.map (hirschhornToColim (barReplacement X)))
            (tp (barReplacement X)))) (iinv (hGq X)) :=
          congrArg (fun k => H.comp k (iinv (hGq X))) (H.assoc _ _ _)
      _ = H.comp (H.comp (γ.map (phiM X)) (ap (barReplacement X))) (iinv (hGq X)) :=
          congrArg (fun k => H.comp (H.comp (γ.map (phiM X)) k) (iinv (hGq X))) h2
      _ = th X := H.assoc _ _ _
  have thnat : ∀ {X Y : Functor C SSetCat} (η : NatTrans X Y),
      H.comp (γ.map (hirschhornHocolimMap η)) (th X) = H.comp (th Y) (G.map η) := by
    intro X Y η
    have f2 : H.comp (γ.map (hirschhornHocolimMap η)) (γ.map (phiM X)) =
        H.comp (γ.map (phiM Y)) (γ.map (ssetColimMap (Qmap η))) :=
      (γ.map_comp _ _).symm.trans ((congrArg γ.map (F2 η)).trans (γ.map_comp _ _))
    have sw : H.comp (iinv (hGq Y)) (G.map η) = H.comp (G.map (Qmap η)) (iinv (hGq X)) := by
      apply swap_iso
      exact (G.map_comp _ _).symm.trans ((congrArg G.map (F1 η)).trans (G.map_comp _ _))
    calc H.comp (γ.map (hirschhornHocolimMap η)) (th X)
        = H.comp (H.comp (γ.map (hirschhornHocolimMap η)) (γ.map (phiM X)))
            (H.comp (ap (barReplacement X)) (iinv (hGq X))) := (H.assoc _ _ _).symm
      _ = H.comp (H.comp (γ.map (phiM Y)) (γ.map (ssetColimMap (Qmap η))))
            (H.comp (ap (barReplacement X)) (iinv (hGq X))) := congrArg (fun k => H.comp k _) f2
      _ = H.comp (γ.map (phiM Y)) (H.comp (H.comp (γ.map (ssetColimMap (Qmap η))) (ap (barReplacement X)))
            (iinv (hGq X))) := by rw [H.assoc, H.assoc]
      _ = H.comp (γ.map (phiM Y)) (H.comp (H.comp (ap (barReplacement Y)) (G.map (Qmap η)))
            (iinv (hGq X))) := congrArg (fun k => H.comp _ (H.comp k _)) (anat (Qmap η))
      _ = H.comp (γ.map (phiM Y)) (H.comp (ap (barReplacement Y)) (H.comp (G.map (Qmap η)) (iinv (hGq X)))) := by
          rw [H.assoc]
      _ = H.comp (γ.map (phiM Y)) (H.comp (ap (barReplacement Y)) (H.comp (iinv (hGq Y)) (G.map η))) :=
          congrArg (fun k => H.comp _ (H.comp _ k)) sw.symm
      _ = H.comp (th Y) (G.map η) := by
          show _ = H.comp (H.comp (γ.map (phiM Y)) (H.comp (ap (barReplacement Y)) (iinv (hGq Y)))) (G.map η)
          simp only [H.assoc]
  let θ : NatTrans G (fcomp γ (hirschhornHocolimFunctor C)) := ⟨th, fun η => thnat η⟩
  refine ⟨θ, ?_, fun θ' h => nt_ext (fun X => char θ' h X)⟩
  apply nt_ext; intro X
  have f3 : H.comp (γ.map (hirschhornToColim X)) (γ.map (phiM X)) = γ.map (ssetColimMap (barAug X)) :=
    (γ.map_comp _ _).symm.trans (congrArg γ.map (F3 X))
  show H.comp (γ.map (hirschhornToColim X)) (th X) = ap X
  calc H.comp (γ.map (hirschhornToColim X)) (th X)
      = H.comp (H.comp (γ.map (hirschhornToColim X)) (γ.map (phiM X)))
          (H.comp (ap (barReplacement X)) (iinv (hGq X))) := (H.assoc _ _ _).symm
    _ = H.comp (γ.map (ssetColimMap (barAug X))) (H.comp (ap (barReplacement X)) (iinv (hGq X))) :=
          congrArg (fun k => H.comp k _) f3
    _ = H.comp (H.comp (γ.map (ssetColimMap (barAug X))) (ap (barReplacement X))) (iinv (hGq X)) :=
          (H.assoc _ _ _).symm
    _ = H.comp (H.comp (ap X) (G.map (barAug X))) (iinv (hGq X)) := congrArg (fun k => H.comp k _) (anat (barAug X))
    _ = ap X := by rw [H.assoc, comp_iinv, H.comp_id]

end p3

end D234
end OMA.S_mo_450693

theorem OMA.solution : type_of% @OMA.S_mo_450693.main :=
  ⟨OMA.S_mo_450693.D234.part1, OMA.S_mo_450693.D234.part2, OMA.S_mo_450693.D234.part3,
   OMA.S_mo_450693.D234.part4, OMA.S_mo_450693.D234.part5⟩
