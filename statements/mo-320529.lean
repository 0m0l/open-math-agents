import Mathlib.Init

/-!
# Homotopy Colimit Description of Stacks via Čech Nerves (MathOverflow 320529)

First-principles formalization answering MathOverflow 320529 in the affirmative:
for an atlas `p : X → F` of a stack `F`, `F` is the homotopy colimit of its Čech
nerve `... ⇉ X ×_F X ⇉ X`, and this reduces to the representable/scheme case via
base change.

1. **Pillar 1 (Simplicial Čech Nerve & Extra Degeneracy)**:
   For any map `p : X → F`, the Čech nerve `CechObj p n` with face maps `cechFace`
   and degeneracy maps `cechDegen` satisfies the simplicial identities, and whenever
   `p` admits a section `s : F → X`, it carries an explicit extra degeneracy
   `h_n : CechObj p n → CechObj p (n + 1)` giving a simplicial contracting homotopy
   onto `const(F)`.
2. **Pillar 2 (Base-Change Reduction to Representables / Scheme Case)**:
   For any `p : X → F` and any `u : U → F`, the fiber product `CechObj p n ×_F U`
   is canonically isomorphic (commuting with all face and degeneracy maps) to the
   Čech nerve `CechObj (pullbackProj p u) n` of the pulled-back cover `X ×_F U → U`.
3. **Pillar 3 (Homotopy Colimit Universal Property in `Grpd`)**:
   For any essentially surjective atlas `p : X → F` of groupoids and any target
   groupoid `G`, restriction `Fun(F, G) → Desc(Č^h(p), G)` along the 2-truncated
   homotopy Čech nerve `X ×_F^h X ×_F^h X ⇉ X ×_F^h X ⇉ X` is an equivalence of
   groupoids, with explicit quasi-inverse `reconstruct` and natural isomorphisms.
4. **Pillar 4 (Concrete Classifying Stack `BG = [pt / G]` Bar-Construction Witness)**:
   For any group `G` and the canonical atlas `pt → BG`, descent data into any
   groupoid `H` correspond to group actions `G → Aut_H(h₀)` and strictly recover
   `Fun(BG, H)` via `reconstruct`.
-/

namespace OMA.S_mo_320529

/-! ## Section 1: Simplicial Index Maps and the Čech Nerve -/

/-- Face index insertion `δ_i : Fin (n + 1) → Fin (n + 2)` skipping `i`. -/
def faceIdx {n : Nat} (i : Fin (n + 2)) (k : Fin (n + 1)) : Fin (n + 2) :=
  if k.val < i.val then
    ⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self (n + 1))⟩
  else
    ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

/-- Degeneracy index projection `σ_i : Fin (n + 2) → Fin (n + 1)` collapsing `i` and `i + 1`. -/
def degenIdx {n : Nat} (i : Fin (n + 1)) (k : Fin (n + 2)) : Fin (n + 1) :=
  if h : k.val ≤ i.val then
    ⟨k.val, Nat.lt_of_le_of_lt h i.isLt⟩
  else
    ⟨k.val - 1, by
      have hk : k.val < n + 2 := k.isLt
      have hgt : i.val < k.val := Nat.lt_of_not_ge h
      omega⟩

/-- The `n`-simplices `(X ×_F ... ×_F X)` (`n + 1` factors) of the Čech nerve of `p : X → F`. -/
def CechObj {X F : Type} (p : X → F) (n : Nat) : Type :=
  { v : Fin (n + 1) → X // ∀ i j : Fin (n + 1), p (v i) = p (v j) }

/-- Face map `d_i : CechObj p (n + 1) → CechObj p n`. -/
def cechFace {X F : Type} {p : X → F} {n : Nat} (i : Fin (n + 2))
    (v : CechObj p (n + 1)) : CechObj p n :=
  ⟨fun k => v.val (faceIdx i k), fun a b => v.property (faceIdx i a) (faceIdx i b)⟩

/-- Degeneracy map `s_i : CechObj p n → CechObj p (n + 1)`. -/
def cechDegen {X F : Type} {p : X → F} {n : Nat} (i : Fin (n + 1))
    (v : CechObj p n) : CechObj p (n + 1) :=
  ⟨fun k => v.val (degenIdx i k), fun a b => v.property (degenIdx i a) (degenIdx i b)⟩

/-- Augmentation `π_n : CechObj p n → F` evaluating `p` on the 0-th coordinate. -/
def cechAug {X F : Type} {p : X → F} {n : Nat} (v : CechObj p n) : F :=
  p (v.val ⟨0, Nat.zero_lt_succ n⟩)

/-- Fiber product `X ×_F U` of `p : X → F` along `u : U → F`. -/
def Pullback {X U F : Type} (p : X → F) (u : U → F) : Type :=
  { xu : X × U // p xu.1 = u xu.2 }

/-- Second projection `p_U : X ×_F U → U`. -/
def pullbackProj {X U F : Type} (p : X → F) (u : U → F) : Pullback p u → U :=
  fun xu => xu.val.2

/-! ## Section 2: Groupoids, Homotopy Čech Nerve, and Descent Data -/

/-- A first-principles groupoid. -/
structure Grpd where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  inv : ∀ {x y : Obj}, Hom x y → Hom y x
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)
  inv_comp : ∀ {x y : Obj} (f : Hom x y), comp (inv f) f = id x
  comp_inv : ∀ {x y : Obj} (f : Hom x y), comp f (inv f) = id y

/-- A functor between groupoids. -/
structure GrpdFun (X Y : Grpd) where
  onObj : X.Obj → Y.Obj
  onHom : ∀ {x y : X.Obj}, X.Hom x y → Y.Hom (onObj x) (onObj y)
  map_id : ∀ x : X.Obj, onHom (X.id x) = Y.id (onObj x)
  map_comp : ∀ {x y z : X.Obj} (g : X.Hom y z) (f : X.Hom x y),
    onHom (X.comp g f) = Y.comp (onHom g) (onHom f)

/-- A natural isomorphism between two groupoid functors. -/
structure GrpdNatIso {X Y : Grpd} (F G : GrpdFun X Y) where
  app : ∀ x : X.Obj, Y.Hom (F.onObj x) (G.onObj x)
  nat : ∀ {x y : X.Obj} (f : X.Hom x y),
    Y.comp (G.onHom f) (app x) = Y.comp (app y) (F.onHom f)

/-- Constructive essential surjectivity (an atlas chart witness) for `p : X → F`. -/
structure EssSurj {X F : Grpd} (p : GrpdFun X F) where
  liftObj : F.Obj → X.Obj
  liftIso : ∀ y : F.Obj, F.Hom (p.onObj (liftObj y)) y

/-- Descent data along the 2-truncated homotopy Čech nerve of `p : X → F` into `G`. -/
structure DescentData {X F : Grpd} (p : GrpdFun X F) (G : Grpd) where
  funX : GrpdFun X G
  glue : ∀ (x0 x1 : X.Obj), F.Hom (p.onObj x0) (p.onObj x1) →
    G.Hom (funX.onObj x0) (funX.onObj x1)
  glue_nat : ∀ {x0 x0' x1 x1' : X.Obj}
    (f0 : X.Hom x0 x0') (f1 : X.Hom x1 x1')
    (γ : F.Hom (p.onObj x0) (p.onObj x1)) (γ' : F.Hom (p.onObj x0') (p.onObj x1')),
    F.comp γ' (p.onHom f0) = F.comp (p.onHom f1) γ →
    G.comp (glue x0' x1' γ') (funX.onHom f0) = G.comp (funX.onHom f1) (glue x0 x1 γ)
  glue_id : ∀ x : X.Obj, glue x x (F.id (p.onObj x)) = G.id (funX.onObj x)
  glue_comp : ∀ (x0 x1 x2 : X.Obj)
    (γ01 : F.Hom (p.onObj x0) (p.onObj x1)) (γ12 : F.Hom (p.onObj x1) (p.onObj x2)),
    glue x0 x2 (F.comp γ12 γ01) = G.comp (glue x1 x2 γ12) (glue x0 x1 γ01)

/-- Isomorphism of descent data along the homotopy Čech nerve of `p : X → F`. -/
structure DescentIso {X F G : Grpd} {p : GrpdFun X F} (D1 D2 : DescentData p G) where
  app : ∀ x : X.Obj, G.Hom (D1.funX.onObj x) (D2.funX.onObj x)
  natX : ∀ {x x' : X.Obj} (f : X.Hom x x'),
    G.comp (D2.funX.onHom f) (app x) = G.comp (app x') (D1.funX.onHom f)
  compat_glue : ∀ (x0 x1 : X.Obj) (γ : F.Hom (p.onObj x0) (p.onObj x1)),
    G.comp (D2.glue x0 x1 γ) (app x0) = G.comp (app x1) (D1.glue x0 x1 γ)

/-- Canonical restriction `Fun(F, G) → Desc(Č^h(p), G)` along `p : X → F`. -/
def restrictToDescent {X F G : Grpd} (p : GrpdFun X F) (Φ : GrpdFun F G) : DescentData p G where
  funX :=
    { onObj := fun x => Φ.onObj (p.onObj x)
      onHom := fun f => Φ.onHom (p.onHom f)
      map_id := fun x => by rw [p.map_id, Φ.map_id]
      map_comp := fun g f => by rw [p.map_comp, Φ.map_comp] }
  glue := fun _ _ γ => Φ.onHom γ
  glue_nat := fun f0 f1 γ γ' hsq => by
    rw [← Φ.map_comp, hsq, Φ.map_comp]
  glue_id := fun x => Φ.map_id (p.onObj x)
  glue_comp := fun _ _ _ γ01 γ12 => Φ.map_comp γ12 γ01

/-! ## Section 3: Concrete Classifying Stack `BG = [pt / G]` -/

/-- A first-principles group. -/
structure GroupData where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  one_mul : ∀ g, mul one g = g
  mul_one : ∀ g, mul g one = g
  mul_assoc : ∀ g h k, mul (mul g h) k = mul g (mul h k)
  inv_mul : ∀ g, mul (inv g) g = one
  mul_inv : ∀ g, mul g (inv g) = one

/-- The point groupoid `pt`. -/
def ptGrpd : Grpd where
  Obj := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  inv := fun _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  inv_comp := fun _ => rfl
  comp_inv := fun _ => rfl

/-- The delooping (classifying stack) groupoid `BG`. -/
def deloopGrpd (G : GroupData) : Grpd where
  Obj := Unit
  Hom := fun _ _ => G.Carrier
  id := fun _ => G.one
  comp := fun g f => G.mul g f
  inv := fun g => G.inv g
  id_comp := G.one_mul
  comp_id := G.mul_one
  comp_assoc := G.mul_assoc
  inv_comp := G.inv_mul
  comp_inv := G.mul_inv

/-- The canonical atlas `pt → BG`. -/
def ptAtlas (G : GroupData) : GrpdFun ptGrpd (deloopGrpd G) where
  onObj := fun _ => ()
  onHom := fun _ => G.one
  map_id := fun _ => rfl
  map_comp := fun _ _ => (G.one_mul G.one).symm

/-! ## Section 4: Main Theorem -/

/--
Main theorem for MathOverflow 320529:
1. **Simplicial Čech Nerve & Contracting Extra Degeneracy**: For any `p : X → F`,
   `cechFace` satisfies the simplicial face identity, and whenever `p` admits a section
   `s : F → X`, there is an explicit extra degeneracy `h_n : CechObj p n → CechObj p (n + 1)`
   contracting `CechObj p` onto `s(F)`.
2. **Base-Change Reduction to Representables**: For any `p : X → F` and `u : U → F`,
   pullback along `u` commutes with the Čech nerve up to a canonical simplicial isomorphism
   `CechObj p n ×_F U ≅ CechObj (pullbackProj p u) n`.
3. **Homotopy Colimit Universal Property in `Grpd`**: For any essentially surjective
   atlas `p : X → F` of groupoids and any target groupoid `G`, restriction
   `Fun(F, G) → Desc(Č^h(p), G)` is an equivalence of groupoids.
4. **Classifying Stack `BG = [pt / G]` Bar-Construction Witness**: For any group `G`,
   `pt → BG` is an essentially surjective atlas and descent data along `pt → BG` into
   any groupoid `H` strictly reconstruct `Fun(BG, H)` from the `G`-action on `D.funX.onObj ()`.
-/
theorem main :
    (∀ (X F : Type) (p : X → F),
      (∀ (n : Nat) (i j : Fin (n + 2)) (hij : i.val ≤ j.val)
          (v : CechObj p (n + 2)),
        cechFace i (cechFace ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ v) =
          cechFace j (cechFace ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self _)⟩ v)) ∧
      (∀ (s : F → X), (∀ y : F, p (s y) = y) →
        ∃ h : ∀ n : Nat, CechObj p n → CechObj p (n + 1),
          (∀ (n : Nat) (v : CechObj p n), cechFace ⟨0, Nat.zero_lt_succ (n + 1)⟩ (h n v) = v) ∧
          (∀ (n : Nat) (i : Fin (n + 2)) (v : CechObj p (n + 1)),
            cechFace ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (h (n + 1) v) = h n (cechFace i v)) ∧
          (∀ (n : Nat) (i : Fin (n + 1)) (v : CechObj p n),
            cechDegen ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (h n v) = h (n + 1) (cechDegen i v)) ∧
          (∀ (v : CechObj p 0),
            (cechFace ⟨1, by decide⟩ (h 0 v)).val ⟨0, by decide⟩ = s (cechAug v)))) ∧
    (∀ (X U F : Type) (p : X → F) (u : U → F),
      ∃ (toPB : ∀ n : Nat, Pullback (cechAug (p := p) (n := n)) u → CechObj (pullbackProj p u) n)
        (fromPB : ∀ n : Nat, CechObj (pullbackProj p u) n → Pullback (cechAug (p := p) (n := n)) u),
        (∀ n z, fromPB n (toPB n z) = z) ∧
        (∀ n w, toPB n (fromPB n w) = w) ∧
        (∀ n (i : Fin (n + 2)) (z : Pullback (cechAug (p := p) (n := n + 1)) u),
          cechFace i (toPB (n + 1) z) =
            toPB n ⟨(cechFace i z.val.1, z.val.2),
              (z.val.1.property (faceIdx i ⟨0, Nat.zero_lt_succ n⟩) ⟨0, Nat.zero_lt_succ (n + 1)⟩).trans z.property⟩) ∧
        (∀ n (i : Fin (n + 1)) (z : Pullback (cechAug (p := p) (n := n)) u),
          cechDegen i (toPB n z) =
            toPB (n + 1) ⟨(cechDegen i z.val.1, z.val.2),
              (z.val.1.property (degenIdx i ⟨0, Nat.zero_lt_succ (n + 1)⟩) ⟨0, Nat.zero_lt_succ n⟩).trans z.property⟩)) ∧
    (∀ (X F G : Grpd) (p : GrpdFun X F), EssSurj p →
      ∃ reconstruct : DescentData p G → GrpdFun F G,
        (∀ Φ : GrpdFun F G, Nonempty (GrpdNatIso (reconstruct (restrictToDescent p Φ)) Φ)) ∧
        (∀ D : DescentData p G, Nonempty (DescentIso (restrictToDescent p (reconstruct D)) D))) ∧
    (∀ (G : GroupData) (H : Grpd),
      Nonempty (EssSurj (ptAtlas G)) ∧
      (∀ D : DescentData (ptAtlas G) H,
        D.glue () () G.one = H.id (D.funX.onObj ()) ∧
        (∀ g1 g2 : G.Carrier,
          D.glue () () (G.mul g2 g1) = H.comp (D.glue () () g2) (D.glue () () g1)) ∧
        ∃ (Φ : GrpdFun (deloopGrpd G) H) (hobj : Φ.onObj () = D.funX.onObj ()),
          (∀ g : G.Carrier,
            Eq.rec (motive := fun y _ => H.Hom y y) (Φ.onHom (x := ()) (y := ()) g) hobj =
              D.glue () () g) ∧
          Nonempty (DescentIso (restrictToDescent (ptAtlas G) Φ) D))) := by
  sorry

end OMA.S_mo_320529
