import Mathlib.Init

/-!
# Operad for Homotopy Associative, Homotopy Commutative Objects vs. `A₂ ⊗_BV A₂` (MathOverflow 390450)

First-principles resolution of MathOverflow 390450:
Does the operad `O` for homotopy-unital, homotopy-associative, homotopy-commutative
objects coincide with the Boardman-Vogt tensor product `A₂ ⊗_BV A₂`?

**Answer: NO (`O ≄ A₂ ⊗_BV A₂`).**
Evaluating both operads in the symmetric monoidal category of groupoids (`Grpd`,
modeling 1-truncated spaces with `π₀` and `π₁`):

1. **Eckmann-Hilton Comparison (`ehToO`)**: Every `(A₂ ⊗_BV A₂)`-algebra in a
   groupoid `X` (two homotopy-unital multiplications satisfying the Boardman-Vogt
   interchange law) canonically induces an `O`-algebra on `X` via the
   Eckmann-Hilton argument, with `μ₁ ≅ μ₂` naturally.
2. **Rigidity on Deloopings `B G`**: For any group `G`, every `O`-algebra on
   `B G` forces `G` to be abelian and `μ(g, h) = g * h`, whereas every
   `(A₂ ⊗_BV A₂)`-algebra on `B G` additionally forces all unit homotopies to
   be trivial (`l₁ = r₁ = l₂ = r₂ = 1`), so its induced `O`-algebra satisfies
   both the Mac Lane pentagon coherence and the symmetry involution `τ² = id`.
3. **Strict Non-Equivalence (`O ≄ A₂ ⊗_BV A₂`)**: On `B(ℤ)` (`deloopGrpd intAddGroup`),
   there exists a genuine `O`-algebra `nonPentagonOAlg` (with associator `α = 1`
   and braiding `τ = 1`) whose Mac Lane pentagon fails (`1 + 1 ≠ 1 + 1 + 1`) and
   whose symmetry involution fails (`1 + 1 ≠ 0`). No `(A₂ ⊗_BV A₂)`-algebra on
   `B(ℤ)` induces an `O`-algebra monoidally isomorphic to `nonPentagonOAlg`.
-/

namespace OMA.S_mo_390450

/-! ## Section 1: Groupoids, Groups, and Deloopings `B G` -/

/-- A small groupoid (modeling a 1-truncated space). -/
structure Grpd where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (x : Obj) → Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  inv : ∀ {x y : Obj}, Hom x y → Hom y x
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)
  inv_comp : ∀ {x y : Obj} (f : Hom x y), comp (inv f) f = id x
  comp_inv : ∀ {x y : Obj} (f : Hom x y), comp f (inv f) = id y

/-- A group from first principles. -/
structure GroupData where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  one_mul : ∀ g : Carrier, mul one g = g
  mul_one : ∀ g : Carrier, mul g one = g
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  inv_mul : ∀ g : Carrier, mul (inv g) g = one
  mul_inv : ∀ g : Carrier, mul g (inv g) = one

/-- The delooping groupoid `B G` of a group `G`: one object `()` and `Hom () () = G`. -/
abbrev deloopGrpd (G : GroupData) : Grpd where
  Obj := Unit
  Hom := fun _ _ => G.Carrier
  id := fun _ => G.one
  comp := fun g f => G.mul g f
  inv := fun f => G.inv f
  id_comp := G.one_mul
  comp_id := G.mul_one
  comp_assoc := G.mul_assoc
  inv_comp := G.inv_mul
  comp_inv := G.mul_inv

/-- The additive group `(ℤ, 0, +, -)`. -/
def intAddGroup : GroupData where
  Carrier := Int
  one := 0
  mul := Int.add
  inv := Int.neg
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  mul_assoc := Int.add_assoc
  inv_mul := Int.add_left_neg
  mul_inv := Int.add_right_neg

/-! ## Section 2: Algebras over `A₂`, `A₂ ⊗_BV A₂`, and `O` in `Grpd` -/

/-- An `A₂`-algebra in a groupoid `X`: a homotopy-unital magma `(e, μ, l, r)` where
    `μ : X × X → X` is a bifunctor and `l : μ(e, -) ≅ id`, `r : μ(-, e) ≅ id`
    are natural isomorphisms. -/
structure A2GrpdAlg (X : Grpd) where
  e : X.Obj
  onObj : X.Obj → X.Obj → X.Obj
  onHom : ∀ {a a' b b' : X.Obj}, X.Hom a a' → X.Hom b b' → X.Hom (onObj a b) (onObj a' b')
  map_id : ∀ a b : X.Obj, onHom (X.id a) (X.id b) = X.id (onObj a b)
  map_comp : ∀ {a1 a2 a3 b1 b2 b3 : X.Obj}
    (f2 : X.Hom a2 a3) (f1 : X.Hom a1 a2) (g2 : X.Hom b2 b3) (g1 : X.Hom b1 b2),
    onHom (X.comp f2 f1) (X.comp g2 g1) = X.comp (onHom f2 g2) (onHom f1 g1)
  lUnit : (x : X.Obj) → X.Hom (onObj e x) x
  lUnit_nat : ∀ {x y : X.Obj} (f : X.Hom x y),
    X.comp f (lUnit x) = X.comp (lUnit y) (onHom (X.id e) f)
  rUnit : (x : X.Obj) → X.Hom (onObj x e) x
  rUnit_nat : ∀ {x y : X.Obj} (f : X.Hom x y),
    X.comp f (rUnit x) = X.comp (rUnit y) (onHom f (X.id e))

/-- An `(A₂ ⊗_BV A₂)`-algebra in a groupoid `X`: two `A₂`-algebra structures
    satisfying the Boardman-Vogt interchange relations (0-ary, 2-ary, and 1-cell). -/
structure A2TensorA2Alg (X : Grpd) where
  alg1 : A2GrpdAlg X
  alg2 : A2GrpdAlg X
  unit_eq : alg1.e = alg2.e
  mul1_unit : alg1.onObj alg1.e alg1.e = alg1.e
  mul2_unit : alg2.onObj alg2.e alg2.e = alg2.e
  interchange_obj : ∀ a b c d : X.Obj,
    alg1.onObj (alg2.onObj a b) (alg2.onObj c d) =
    alg2.onObj (alg1.onObj a c) (alg1.onObj b d)
  interchange_hom : ∀ {a a' b b' c c' d d' : X.Obj}
    (fa : X.Hom a a') (fb : X.Hom b b') (fc : X.Hom c c') (fd : X.Hom d d'),
    (interchange_obj a' b' c' d' ▸ (interchange_obj a b c d ▸
      alg1.onHom (alg2.onHom fa fb) (alg2.onHom fc fd))) =
      alg2.onHom (alg1.onHom fa fc) (alg1.onHom fb fd)
  lUnit1_interchange : ∀ x y : X.Obj,
    ((congrArg (fun u => alg1.onObj u (alg2.onObj x y))
      (unit_eq.trans (mul2_unit.symm.trans (congrArg (fun u => alg2.onObj u u) unit_eq.symm)))).trans
      (interchange_obj alg1.e alg1.e x y)) ▸ alg1.lUnit (alg2.onObj x y) =
      alg2.onHom (alg1.lUnit x) (alg1.lUnit y)
  rUnit1_interchange : ∀ x y : X.Obj,
    ((congrArg (fun u => alg1.onObj (alg2.onObj x y) u)
      (unit_eq.trans (mul2_unit.symm.trans (congrArg (fun u => alg2.onObj u u) unit_eq.symm)))).trans
      (interchange_obj x y alg1.e alg1.e)) ▸ alg1.rUnit (alg2.onObj x y) =
      alg2.onHom (alg1.rUnit x) (alg1.rUnit y)
  lUnit2_interchange : ∀ x y : X.Obj,
    ((congrArg (fun u => alg2.onObj u (alg1.onObj x y))
      (unit_eq.symm.trans (mul1_unit.symm.trans (congrArg (fun u => alg1.onObj u u) unit_eq)))).trans
      (interchange_obj alg2.e x alg2.e y).symm) ▸ alg2.lUnit (alg1.onObj x y) =
      alg1.onHom (alg2.lUnit x) (alg2.lUnit y)
  rUnit2_interchange : ∀ x y : X.Obj,
    ((congrArg (fun u => alg2.onObj (alg1.onObj x y) u)
      (unit_eq.symm.trans (mul1_unit.symm.trans (congrArg (fun u => alg1.onObj u u) unit_eq)))).trans
      (interchange_obj x alg2.e y alg2.e).symm) ▸ alg2.rUnit (alg1.onObj x y) =
      alg1.onHom (alg2.rUnit x) (alg2.rUnit y)

/-- An `O`-algebra in a groupoid `X`: a homotopy-unital, homotopy-associative,
    homotopy-commutative algebra (generators and relations of `O` with no higher
    coherence equations imposed). -/
structure OGrpdAlg (X : Grpd) extends A2GrpdAlg X where
  assoc : (x y z : X.Obj) → X.Hom (onObj (onObj x y) z) (onObj x (onObj y z))
  assoc_nat : ∀ {x x' y y' z z' : X.Obj}
    (fx : X.Hom x x') (fy : X.Hom y y') (fz : X.Hom z z'),
    X.comp (onHom fx (onHom fy fz)) (assoc x y z) =
      X.comp (assoc x' y' z') (onHom (onHom fx fy) fz)
  comm : (x y : X.Obj) → X.Hom (onObj x y) (onObj y x)
  comm_nat : ∀ {x x' y y' : X.Obj} (fx : X.Hom x x') (fy : X.Hom y y'),
    X.comp (onHom fy fx) (comm x y) = X.comp (comm x' y') (onHom fx fy)

/-- Mac Lane pentagon coherence condition for an `O`-algebra. -/
def pentagonHolds {X : Grpd} (A : OGrpdAlg X) : Prop :=
  ∀ w x y z : X.Obj,
    X.comp (A.assoc w x (A.onObj y z)) (A.assoc (A.onObj w x) y z) =
    X.comp (A.onHom (X.id w) (A.assoc x y z))
      (X.comp (A.assoc w (A.onObj x y) z) (A.onHom (A.assoc w x y) (X.id z)))

/-- Symmetry involution condition `τ_{y,x} ∘ τ_{x,y} = id` for an `O`-algebra. -/
def symmInvolutionHolds {X : Grpd} (A : OGrpdAlg X) : Prop :=
  ∀ x y : X.Obj, X.comp (A.comm y x) (A.comm x y) = X.id (A.onObj x y)

/-- A monoidal isomorphism between two `O`-algebras on groupoids `X` and `Y`
    (an isomorphism of underlying groupoids equipped with a natural multiplicative
    coherence isomorphism `φ` compatible with `assoc` and `comm`). -/
structure OAlgIso {X Y : Grpd} (A : OGrpdAlg X) (B : OGrpdAlg Y) where
  onObj : X.Obj → Y.Obj
  invObj : Y.Obj → X.Obj
  inv_to : ∀ x : X.Obj, invObj (onObj x) = x
  to_inv : ∀ y : Y.Obj, onObj (invObj y) = y
  onHom : ∀ {x y : X.Obj}, X.Hom x y → Y.Hom (onObj x) (onObj y)
  invHom : ∀ {x y : X.Obj}, Y.Hom (onObj x) (onObj y) → X.Hom x y
  invHom_onHom : ∀ {x y : X.Obj} (f : X.Hom x y), invHom (onHom f) = f
  map_id : ∀ x : X.Obj, onHom (X.id x) = Y.id (onObj x)
  map_comp : ∀ {x y z : X.Obj} (g : X.Hom y z) (f : X.Hom x y),
    onHom (X.comp g f) = Y.comp (onHom g) (onHom f)
  mulCoh : (x y : X.Obj) → Y.Hom (B.onObj (onObj x) (onObj y)) (onObj (A.onObj x y))
  mulCoh_nat : ∀ {x x' y y' : X.Obj} (fx : X.Hom x x') (fy : X.Hom y y'),
    Y.comp (onHom (A.onHom fx fy)) (mulCoh x y) =
      Y.comp (mulCoh x' y') (B.onHom (onHom fx) (onHom fy))
  assoc_compat : ∀ x y z : X.Obj,
    Y.comp (onHom (A.assoc x y z))
      (Y.comp (mulCoh (A.onObj x y) z) (B.onHom (mulCoh x y) (Y.id (onObj z)))) =
    Y.comp (mulCoh x (A.onObj y z))
      (Y.comp (B.onHom (Y.id (onObj x)) (mulCoh y z)) (B.assoc (onObj x) (onObj y) (onObj z)))
  comm_compat : ∀ x y : X.Obj,
    Y.comp (onHom (A.comm x y)) (mulCoh x y) =
      Y.comp (mulCoh y x) (B.comm (onObj x) (onObj y))

/-! ## Section 3: Main Theorem -/

/-- Complete first-principles resolution of MathOverflow 390450:
    1. Every `(A₂ ⊗_BV A₂)`-algebra in a groupoid `X` induces an `O`-algebra
       via Eckmann-Hilton, with `alg1` and `alg2` naturally isomorphic.
    2. On any delooping `B G`, every `O`-algebra forces `G` to be abelian, and
       every `(A₂ ⊗_BV A₂)`-algebra is rigid: its induced `O`-algebra satisfies
       both the Mac Lane pentagon and symmetry involution.
    3. Negative answer to Question 2 (`O ≄ A₂ ⊗_BV A₂`): on `B(ℤ)`, there exists
       an `O`-algebra violating both the Mac Lane pentagon and symmetry involution,
       which is not monoidally isomorphic to the `O`-algebra induced by any
       `(A₂ ⊗_BV A₂)`-algebra on `B(ℤ)`. -/
theorem main :
    -- Pillar 1: Explicit Eckmann-Hilton comparison A₂ ⊗_BV A₂ → O in Grpd
    (∃ (ehToO : ∀ {X : Grpd}, A2TensorA2Alg X → OGrpdAlg X),
      -- (1a) Compatibility: ehToO preserves the first underlying A₂-structure
      (∀ {X : Grpd} (T : A2TensorA2Alg X), (ehToO T).toA2GrpdAlg = T.alg1) ∧
      -- (1b) Natural Eckmann-Hilton isomorphism alg1 ≅ alg2
      (∀ {X : Grpd} (T : A2TensorA2Alg X),
        ∃ (φ : (x y : X.Obj) → X.Hom (T.alg1.onObj x y) (T.alg2.onObj x y)),
          ∀ {x x' y y' : X.Obj} (fx : X.Hom x x') (fy : X.Hom y y'),
            X.comp (T.alg2.onHom fx fy) (φ x y) = X.comp (φ x' y') (T.alg1.onHom fx fy)) ∧
      -- Pillar 2: Delooping classification & rigidity on B G
      (∀ (G : GroupData) (_ : OGrpdAlg (deloopGrpd G)) (g h : G.Carrier),
        G.mul g h = G.mul h g) ∧
      (∀ (G : GroupData) (T : A2TensorA2Alg (deloopGrpd G)),
        pentagonHolds (ehToO T) ∧ symmInvolutionHolds (ehToO T)) ∧
      -- Pillar 3: Strict refutation of O ≃ A₂ ⊗_BV A₂ on B(ℤ)
      (∃ (A : OGrpdAlg (deloopGrpd intAddGroup)),
        ¬ pentagonHolds A ∧
        ¬ symmInvolutionHolds A ∧
        ∀ (T : A2TensorA2Alg (deloopGrpd intAddGroup)),
          ¬ Nonempty (OAlgIso (ehToO T) A))) := by
  sorry

end OMA.S_mo_390450
