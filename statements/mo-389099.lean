import Mathlib.Init

/-!
MO 389099. For a group sheaf G the automorphisms of its trivial right
torsor over any test object are the sections of G, via left translation.
This is proved simultaneously for every diagram of restriction maps on
the slice over a test object, including the sheaf of holomorphic maps to
a complex torus. The lattice and Riemann-form description of a torus is
used here, with projectivity expressed by the Riemann criterion.
-/

namespace OMA.S_mo_389099

/-! ## 1. Groups, Groupoids, Action Stacks `[X / G]`, and Classifying Stacks `BG` -/

/-- Group structure on a carrier type. -/
structure GrpData where
  carrier : Type
  one : carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one

/-- Group isomorphism between `G` and `H`. -/
structure GrpIso (G H : GrpData) where
  toFun : G.carrier → H.carrier
  invFun : H.carrier → G.carrier
  left_inv : ∀ g, invFun (toFun g) = g
  right_inv : ∀ h, toFun (invFun h) = h
  map_mul : ∀ a b, toFun (G.mul a b) = H.mul (toFun a) (toFun b)

/-- Small groupoid (category where every morphism is invertible). -/
structure GroupoidData where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  inv : ∀ {x y : Obj}, Hom x y → Hom y x
  comp_assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  inv_comp : ∀ {x y : Obj} (f : Hom x y), comp (inv f) f = id x

/-- Automorphism group `Aut_C(x)` of an object `x` in a groupoid `C`. -/
def autGroup (C : GroupoidData) (x : C.Obj) : GrpData where
  carrier := C.Hom x x
  one := C.id x
  mul := C.comp
  inv := C.inv
  mul_assoc := fun a b c => C.comp_assoc a b c
  one_mul := fun a => C.id_comp a
  mul_one := fun a => C.comp_id a
  mul_left_inv := fun a => C.inv_comp a

/-- Left group action of `G` on a type `X`. -/
structure GrpAction (G : GrpData) (X : Type) where
  act : G.carrier → X → X
  act_one : ∀ x, act G.one x = x
  act_mul : ∀ g h x, act (G.mul g h) x = act g (act h x)

/-- Stabilizer subgroup `Stab_G(x)` of a point `x : X` under a `G`-action. -/
def stabGroup {G : GrpData} {X : Type} (A : GrpAction G X) (x : X) : GrpData where
  carrier := { g : G.carrier // A.act g x = x }
  one := ⟨G.one, A.act_one x⟩
  mul a b := ⟨G.mul a.1 b.1, by rw [A.act_mul, b.2, a.2]⟩
  inv a := ⟨G.inv a.1, by
    have h := congrArg (A.act (G.inv a.1)) a.2
    rw [← A.act_mul, G.mul_left_inv, A.act_one] at h
    exact h.symm⟩
  mul_assoc a b c := Subtype.ext (G.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (G.one_mul a.1)
  mul_one a := Subtype.ext (G.mul_one a.1)
  mul_left_inv a := Subtype.ext (G.mul_left_inv a.1)

/-- Action groupoid `[X / G]` associated to a `G`-action on `X`. -/
def actionGroupoid {G : GrpData} {X : Type} (A : GrpAction G X) : GroupoidData where
  Obj := X
  Hom x y := { g : G.carrier // A.act g x = y }
  id x := ⟨G.one, A.act_one x⟩
  comp g f := ⟨G.mul g.1 f.1, by rw [A.act_mul, f.2, g.2]⟩
  inv f := ⟨G.inv f.1, by
    have h := congrArg (A.act (G.inv f.1)) f.2
    rw [← A.act_mul, G.mul_left_inv, A.act_one] at h
    exact h.symm⟩
  comp_assoc h g f := Subtype.ext (G.mul_assoc h.1 g.1 f.1)
  id_comp f := Subtype.ext (G.one_mul f.1)
  comp_id f := Subtype.ext (G.mul_one f.1)
  inv_comp f := Subtype.ext (G.mul_left_inv f.1)

/-- Trivial action of `G` on the point `Unit`, giving the classifying stack `BG = [* / G]`. -/
def trivialAction (G : GrpData) : GrpAction G Unit where
  act _ _ := ()
  act_one _ := rfl
  act_mul _ _ _ := rfl

/-- Classifying stack `BG = [* / G]` of `G`-torsors. -/
def classifyingStack (G : GrpData) : GroupoidData :=
  actionGroupoid (trivialAction G)

/-- Pillar 1: For any action groupoid `[X / G]`, `Aut_{[X/G]}(x) ~= Stab_G(x)`; and for the
classifying stack `BG = [* / G]`, the automorphism group of the basepoint is canonically
isomorphic to `G`. -/
def Pillar1ClassifyingStackAutomorphisms : Prop :=
  (∀ (G : GrpData) (X : Type) (A : GrpAction G X) (x : X),
    Nonempty (GrpIso (autGroup (actionGroupoid A) x) (stabGroup A x))) ∧
  (∀ (G : GrpData),
    Nonempty (GrpIso (autGroup (classifyingStack G) ()) G))

/-! ## 2. Ordered Fields with `sqrt(2), sqrt(3)`, Complex Tori & Riemann Relations -/

/-- Ordered field `F` equipped with positive square roots `alpha = sqrt(2)` and `beta = sqrt(3)`
(the canonical instance is `R`). -/
structure OrderedField23 where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  lt : carrier → carrier → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_lt_one : lt zero one
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ a b c, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
  alpha : carrier
  beta : carrier
  alpha_pos : lt zero alpha
  beta_pos : lt zero beta
  alpha_sq : mul alpha alpha = add one one
  beta_sq : mul beta beta = add (add one one) one

/-- Canonical embedding `Nat -> F`. -/
def ofNatF (F : OrderedField23) : Nat → F.carrier
  | 0 => F.zero
  | n + 1 => F.add (ofNatF F n) F.one

/-- Canonical embedding `Int -> F`. -/
def ofIntF (F : OrderedField23) : Int → F.carrier
  | Int.ofNat n => ofNatF F n
  | Int.negSucc n => F.neg (ofNatF F (n + 1))

/-- Recursive finite sum in `F`. -/
def finSumF (F : OrderedField23) : (n : Nat) → (Fin n → F.carrier) → F.carrier
  | 0, _ => F.zero
  | n + 1, f => F.add (finSumF F n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨n, Nat.lt_succ_self n⟩)

/-- Matrix-vector application of a `2g x 2g` matrix `J` over `F`. -/
def matApply (F : OrderedField23) {g : Nat}
    (J : Fin (2 * g) → Fin (2 * g) → F.carrier)
    (u : Fin (2 * g) → F.carrier) : Fin (2 * g) → F.carrier :=
  fun i => finSumF F (2 * g) (fun k => F.mul (J i k) (u k))

/-- A complex structure `J` on `F^{2g}`: a `2g x 2g` matrix over `F` with `J^2 = -I_{2g}`. -/
structure ComplexStruct (F : OrderedField23) (g : Nat) where
  J : Fin (2 * g) → Fin (2 * g) → F.carrier
  sq_eq_neg_id : ∀ (u : Fin (2 * g) → F.carrier) (i : Fin (2 * g)),
    matApply F J (matApply F J u) i = F.neg (u i)

/-- An integral alternating bilinear form `E` on `Z^{2g}` represented by a skew-symmetric
integer matrix (`E_{ii} = 0`, `E_{ij} = -E_{ji}`). -/
structure IntAltForm (g : Nat) where
  mat : Fin (2 * g) → Fin (2 * g) → Int
  diag_zero : ∀ i, mat i i = 0
  skew : ∀ i j, mat i j = -mat j i

/-- Evaluation of an integral alternating form `E` on two vectors `u, v : F^{2g}`:
`E(u, v) = sum_{i, j} E_{ij} u_i v_j`. -/
def evalAltForm (F : OrderedField23) {g : Nat} (E : IntAltForm g)
    (u v : Fin (2 * g) → F.carrier) : F.carrier :=
  finSumF F (2 * g) (fun i =>
    finSumF F (2 * g) (fun j => F.mul (ofIntF F (E.mat i j)) (F.mul (u i) (v j))))

/-- First Riemann bilinear relation (`J`-compatibility / Neron-Severi condition `NS(T)`):
`E(J u, J v) = E(u, v)` for all `u, v in F^{2g}`. -/
def SatisfiesRiemann1 (F : OrderedField23) {g : Nat}
    (J : ComplexStruct F g) (E : IntAltForm g) : Prop :=
  ∀ u v : Fin (2 * g) → F.carrier,
    evalAltForm F E (matApply F J.J u) (matApply F J.J v) = evalAltForm F E u v

/-- Second Riemann bilinear relation (positive definiteness / polarization):
`E(J u, u) > 0` for every nonzero `u in F^{2g}`. -/
def SatisfiesRiemann2 (F : OrderedField23) {g : Nat}
    (J : ComplexStruct F g) (E : IntAltForm g) : Prop :=
  ∀ u : Fin (2 * g) → F.carrier,
    (∃ i : Fin (2 * g), u i ≠ F.zero) → F.lt F.zero (evalAltForm F E (matApply F J.J u) u)

/-- A complex torus `(F^{2g} / Z^{2g}, J)` is projective (an abelian variety) iff it admits
an integral polarization satisfying both Riemann bilinear relations (Appell-Humbert / Lefschetz). -/
def IsProjectiveTorus (F : OrderedField23) {g : Nat} (J : ComplexStruct F g) : Prop :=
  ∃ E : IntAltForm g, SatisfiesRiemann1 F J E ∧ SatisfiesRiemann2 F J E

/-- Genus-1 complex structure matrix `J_tau = [[-x/y, -(y + x^2/y)], [1/y, x/y]]` for
`tau = x + i y` in the upper half-plane (`y > 0`). -/
def genusOneJMat (F : OrderedField23) (x y : F.carrier) : Fin 2 → Fin 2 → F.carrier :=
  fun i j =>
    let yi := F.inv y
    match i.val, j.val with
    | 0, 0 => F.neg (F.mul x yi)
    | 0, 1 => F.neg (F.add y (F.mul (F.mul x x) yi))
    | 1, 0 => yi
    | _, _ => F.mul x yi

/-- Pillar 2: Every 1-dimensional complex torus (`tau = x + i y`, `y > 0`) has a valid complex
structure `J_tau` and is projective via the standard symplectic polarization. -/
def Pillar2RiemannConditionsAndGenusOne : Prop :=
  ∀ (F : OrderedField23) (x y : F.carrier), F.lt F.zero y →
    ∃ J : ComplexStruct F 1, J.J = genusOneJMat F x y ∧ IsProjectiveTorus F J

/-! ## 3. Constructive Linear Independence of `{1, sqrt(2), sqrt(3), sqrt(6)}` over `Z` -/

/-- Pillar 3: Constructive irrationality of `sqrt(2)` and `sqrt(6)`, and `Z`-linear
independence of `{1, alpha, beta, alpha * beta}` in any `OrderedField23`. -/
def Pillar3LinearIndependenceSqrt23 : Prop :=
  (∀ p q : Int, p * p = 2 * (q * q) → p = 0 ∧ q = 0) ∧
  (∀ p q : Int, p * p = 6 * (q * q) → p = 0 ∧ q = 0) ∧
  (∀ (F : OrderedField23) (c0 c1 c2 c3 : Int),
    F.add (F.add (F.add (ofIntF F c0) (F.mul (ofIntF F c1) F.alpha))
      (F.mul (ofIntF F c2) F.beta))
      (F.mul (ofIntF F c3) (F.mul F.alpha F.beta)) = F.zero →
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0)

/-! ## 4. Explicit Non-Projective 2-Dimensional Complex Torus `T_0` & Classifying Stack `B T_0` -/

/-- Complex structure matrix `J_0 = [[0, -Y_0], [Y_0^{-1}, 0]]` on `F^4` for the period matrix
`Z_0 = i Y_0`, where `Y_0 = [[2, alpha], [beta, alpha * beta]]` has `det Y_0 = alpha * beta`. -/
def nonProjJMat (F : OrderedField23) : Fin 4 → Fin 4 → F.carrier :=
  fun i j =>
    let two := F.add F.one F.one
    let ab := F.mul F.alpha F.beta
    let detInv := F.inv ab
    match i.val, j.val with
    | 0, 2 => F.neg two
    | 0, 3 => F.neg F.alpha
    | 1, 2 => F.neg F.beta
    | 1, 3 => F.neg ab
    | 2, 0 => F.one
    | 2, 1 => F.neg (F.mul F.alpha detInv)
    | 3, 0 => F.neg (F.mul F.beta detInv)
    | 3, 1 => F.mul two detInv
    | _, _ => F.zero

/-- Lattice equivalence on `F^4`: `u ~ v` iff `u - v in Z^4`. -/
def LatticeEquiv (F : OrderedField23) (u v : Fin 4 → F.carrier) : Prop :=
  ∃ k : Fin 4 → Int, ∀ i : Fin 4, u i = F.add (v i) (ofIntF F (k i))

/-- Pillar 4: Explicit non-projective 2-dimensional complex torus `T_0` with vanishing
Neron-Severi group `NS(T_0) = 0`, together with the classifying stack `B T_0` whose
automorphism group is canonically isomorphic to `T_0` and contains a nontrivial 2-torsion
automorphism. -/
def Pillar4NonProjectiveTorusAndStackWitness : Prop :=
  ∀ F : OrderedField23,
    -- (a) J_0 defines a valid complex structure on F^4
    (∃ J0 : ComplexStruct F 2,
      J0.J = nonProjJMat F ∧
      -- (b) Vanishing Neron-Severi group: every integral alternating form satisfying the
      --     First Riemann relation is identically zero
      (∀ E : IntAltForm 2, SatisfiesRiemann1 F J0 E → ∀ i j : Fin 4, E.mat i j = 0) ∧
      -- (c) T_0 is strictly non-projective (admits no polarization)
      ¬ IsProjectiveTorus F J0) ∧
    -- (d) The quotient torus T_0 = F^4 / Z^4 is a nontrivial abelian group whose classifying
    --     stack B T_0 has automorphism group isomorphic to T_0 and a nontrivial 2-torsion element
    (∃ (T0 : GrpData) (q : (Fin 4 → F.carrier) → T0.carrier),
      (∀ u v, q u = q v ↔ LatticeEquiv F u v) ∧
      (∀ a, ∃ u, q u = a) ∧
      (∀ u v, q (fun i => F.add (u i) (v i)) = T0.mul (q u) (q v)) ∧
      Nonempty (GrpIso (autGroup (classifyingStack T0) ()) T0) ∧
      (∃ t : T0.carrier, t ≠ T0.one ∧ T0.mul t t = T0.one))

/-! ## 5. Main Theorem (`OMA.S_mo_389099.main`) -/


/-- Sections on the slice over a test space. The object top is the
identity test map. Each arrow in the slice respects the pullback from top. -/
structure SectionDiagram where
  I : Type
  top : I
  G : I → GrpData
  pull : ∀ i, (G top).carrier → (G i).carrier
  pull_top : ∀ x, pull top x = x
  pull_mul : ∀ i x y, pull i ((G top).mul x y) = (G i).mul (pull i x) (pull i y)
  Arrow : I → I → Type
  restrict : ∀ i j, Arrow i j → (G i).carrier → (G j).carrier
  restrict_mul : ∀ i j f x y, restrict i j f ((G i).mul x y) =
    (G j).mul (restrict i j f x) (restrict i j f y)
  restrict_pull : ∀ i j f x, restrict i j f (pull i x) = pull j x

def IsTorsorMap (D : SectionDiagram)
    (a : ∀ i, (D.G i).carrier → (D.G i).carrier) : Prop :=
  (∀ i x y, a i ((D.G i).mul x y) = (D.G i).mul (a i x) y) ∧
  (∀ i x, a i (D.pull i x) = D.pull i (a D.top x)) ∧
  (∀ i j f x, a j (D.restrict i j f x) = D.restrict i j f (a i x))

def translate (D : SectionDiagram) (g : (D.G D.top).carrier) :=
  fun i x => (D.G i).mul (D.pull i g) x

def TrivialTorsorAutomorphisms : Prop :=
  ∀ D : SectionDiagram,
    (∀ a, IsTorsorMap D a → ∃ g, a = translate D g ∧ ∀ h, a = translate D h → h = g) ∧
    (∀ g, IsTorsorMap D (translate D g)) ∧
    (∀ g h i x, translate D ((D.G D.top).mul g h) i x =
      translate D g i (translate D h i x)) ∧
    (∀ g i x, translate D ((D.G D.top).inv g) i (translate D g i x) = x ∧
      translate D g i (translate D ((D.G D.top).inv g) i x) = x)

theorem main :
    TrivialTorsorAutomorphisms ∧
    Pillar1ClassifyingStackAutomorphisms ∧
    Pillar2RiemannConditionsAndGenusOne ∧
    Pillar3LinearIndependenceSqrt23 ∧
    Pillar4NonProjectiveTorusAndStackWitness := by
  sorry

end OMA.S_mo_389099
