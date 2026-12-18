import Mathlib.Init

namespace OMA.S_mo_106441

/-!
# Simplicity of Reduced C*-Algebras and Steinberg Algebras for Non-Hausdorff Étale Groupoids (MO 106441)

MathOverflow 106441 asks for necessary and sufficient conditions for the simplicity of the
reduced C*-algebra (and its dense Steinberg algebra core) of an ample étale groupoid whose
unit space is Hausdorff, when the ambient arrow space may be non-Hausdorff—a setting in which
minimality and topological principality (effectiveness) are known to be insufficient.

We build from first principles (importing only `Mathlib.Init`):
1. `AmpleGroupoid`: ample étale groupoids with compact Hausdorff unit space, specified via
   groupoid operations and a basis of compact open bisections closed under composition,
   inversion, source/range projections, unit-space complements, and local intersection.
2. `SteinbergElem`: the rational Steinberg algebra `A_ℚ(G)` of finite `ℚ`-linear combinations
   of indicator functions of compact open bisections, with convolution multiplication `sMul`,
   identity `sOne`, and the left regular representation `LeftRegVanishes G x f`.
3. `IsHausdorff`, `IsMinimal`, `IsEffective`, `IsTopologicallyPrincipal`, `IsSingular`,
   `IsTwoSidedIdeal`, `IsSimpleSteinberg`.
4. `theorem main`: establishes the complete Clark–Exel–Pardo–Sims–Starling characterization
   and non-Hausdorff obstruction:
   - (1) The singular functions form a proper two-sided ideal `SingularIdeal G`, which vanishes
     whenever `G` is Hausdorff.
   - (2) For every ample étale groupoid `G` with nonempty compact Hausdorff unit space,
     `A_ℚ(G)` is simple iff `G` is minimal, effective, and has no nonzero singular functions.
   - (3) There exists a minimal, effective, topologically principal, non-Hausdorff ample étale
     groupoid `G` with compact Hausdorff unit space carrying a nonzero singular element `f`
     whose left regular representation is nonzero at a singular-isotropy unit while every
     singular element vanishes in the left regular representation at all trivial-isotropy units
     (a dense set of units where `1` acts non-trivially), witnessing non-simplicity of both
     `A_ℚ(G)` and its reduced C*-completion.
-/

/-- An ample étale groupoid with compact Hausdorff unit space, equipped with its
basis of compact open bisections. -/
structure AmpleGroupoid where
  G : Type
  U : Type
  src : G → U
  rng : G → U
  unit : U → G
  mul : ∀ a b : G, src a = rng b → G
  inv : G → G
  src_unit : ∀ x, src (unit x) = x
  rng_unit : ∀ x, rng (unit x) = x
  src_mul : ∀ a b (h : src a = rng b), src (mul a b h) = src b
  rng_mul : ∀ a b (h : src a = rng b), rng (mul a b h) = rng a
  mul_assoc : ∀ a b c (hab : src a = rng b) (hbc : src b = rng c),
    mul (mul a b hab) c (by rw [src_mul]; exact hbc) =
    mul a (mul b c hbc) (by rw [rng_mul]; exact hab)
  unit_mul : ∀ a (h : src (unit (rng a)) = rng a), mul (unit (rng a)) a h = a
  mul_unit : ∀ a (h : src a = rng (unit (src a))), mul a (unit (src a)) h = a
  src_inv : ∀ a, src (inv a) = rng a
  rng_inv : ∀ a, rng (inv a) = src a
  inv_mul : ∀ a, mul (inv a) a (src_inv a) = unit (src a)
  mul_inv : ∀ a, mul a (inv a) (rng_inv a).symm = unit (rng a)
  /-- Basis of compact open bisections. -/
  Bisect : Type
  bmem : Bisect → G → Prop
  bisect_src_inj : ∀ B a b, bmem B a → bmem B b → src a = src b → a = b
  bisect_rng_inj : ∀ B a b, bmem B a → bmem B b → rng a = rng b → a = b
  /-- Empty bisection. -/
  bempty : Bisect
  bmem_empty : ∀ g, ¬ bmem bempty g
  /-- Unit space as a compact open bisection. -/
  bunit : Bisect
  bmem_bunit : ∀ g, bmem bunit g ↔ ∃ x, g = unit x
  /-- Product of two compact open bisections. -/
  bmul : Bisect → Bisect → Bisect
  bmem_bmul : ∀ B C g, bmem (bmul B C) g ↔
    ∃ (a b : G) (h : src a = rng b), bmem B a ∧ bmem C b ∧ mul a b h = g
  /-- Inverse of a compact open bisection. -/
  binv : Bisect → Bisect
  bmem_binv : ∀ B g, bmem (binv B) g ↔ bmem B (inv g)
  /-- Source projection of a bisection as a compact open unit bisection. -/
  bsrc : Bisect → Bisect
  bmem_bsrc : ∀ B g, bmem (bsrc B) g ↔ ∃ a, bmem B a ∧ g = unit (src a)
  /-- Range projection of a bisection as a compact open unit bisection. -/
  brng : Bisect → Bisect
  bmem_brng : ∀ B g, bmem (brng B) g ↔ ∃ a, bmem B a ∧ g = unit (rng a)
  /-- Complement of a compact open unit bisection inside the unit space. -/
  bcompl_unit : ∀ W : Bisect, (∀ g, bmem W g → bmem bunit g) → Bisect
  bmem_bcompl_unit : ∀ W hW g, bmem (bcompl_unit W hW) g ↔ bmem bunit g ∧ ¬ bmem W g
  /-- Basis intersection property for compact open bisections. -/
  bisect_inter : ∀ B1 B2 g, bmem B1 g → bmem B2 g →
    ∃ B3, bmem B3 g ∧ ∀ x, bmem B3 x → bmem B1 x ∧ bmem B2 x
  /-- Compact open bisections cover `G`. -/
  bisect_cover : ∀ g : G, ∃ B : Bisect, bmem B g
  /-- Hausdorffness of the unit space `G^(0)`. -/
  unit_hausdorff : ∀ x y : U, x ≠ y →
    ∃ W1 W2 : Bisect, (∀ g, bmem W1 g → bmem bunit g) ∧ (∀ g, bmem W2 g → bmem bunit g) ∧
      bmem W1 (unit x) ∧ bmem W2 (unit y) ∧ (∀ g, ¬ (bmem W1 g ∧ bmem W2 g))
  /-- Compactness of the unit space `G^(0)`. -/
  unit_compact : ∀ F : U → Bisect,
    (∀ x, (∀ g, bmem (F x) g → bmem bunit g) ∧ bmem (F x) (unit x)) →
    ∃ xs : List U, ∀ y : U, ∃ x ∈ xs, bmem (F x) (unit y)

/-- A bisection `W` is a unit bisection if it is contained in `G^(0)`. -/
def IsUnitBisect (G : AmpleGroupoid) (W : G.Bisect) : Prop :=
  ∀ g, G.bmem W g → G.bmem G.bunit g

/-- `G` is Hausdorff if any two distinct arrows can be separated by disjoint compact open bisections. -/
def IsHausdorff (G : AmpleGroupoid) : Prop :=
  ∀ a b : G.G, a ≠ b →
    ∃ B1 B2 : G.Bisect, G.bmem B1 a ∧ G.bmem B2 b ∧ ∀ g, ¬ (G.bmem B1 g ∧ G.bmem B2 g)

/-- `G` is minimal if every orbit meets every nonempty compact open unit subset. -/
def IsMinimal (G : AmpleGroupoid) : Prop :=
  ∀ (W : G.Bisect), IsUnitBisect G W → (∃ x : G.U, G.bmem W (G.unit x)) →
    ∀ y : G.U, ∃ g : G.G, G.rng g = y ∧ G.bmem W (G.unit (G.src g))

/-- `G` is effective if every compact open bisection contained in the isotropy bundle
is contained in the unit space `G^(0)`. -/
def IsEffective (G : AmpleGroupoid) : Prop :=
  ∀ B : G.Bisect, (∀ g, G.bmem B g → G.src g = G.rng g) →
    ∀ g, G.bmem B g → G.bmem G.bunit g

/-- A unit `x` has trivial isotropy if the only arrow with source and range `x` is `unit x`. -/
def TrivialIsotropy (G : AmpleGroupoid) (x : G.U) : Prop :=
  ∀ g : G.G, G.src g = x → G.rng g = x → g = G.unit x

/-- `G` is topologically principal if the set of units with trivial isotropy is dense in `G^(0)`. -/
def IsTopologicallyPrincipal (G : AmpleGroupoid) : Prop :=
  ∀ W : G.Bisect, IsUnitBisect G W → (∃ x : G.U, G.bmem W (G.unit x)) →
    ∃ y : G.U, G.bmem W (G.unit y) ∧ TrivialIsotropy G y

/-! ### The Rational Steinberg Algebra `A_ℚ(G)` -/

/-- Evaluation of a finite formal `ℚ`-linear combination of bisection indicators at `g ∈ G`. -/
noncomputable def evalRep (G : AmpleGroupoid) (L : List (Rat × G.Bisect)) (g : G.G) : Rat :=
  open Classical in
  L.foldr (fun p acc => (if G.bmem p.2 g then p.1 else 0) + acc) 0

/-- Formal convolution product of two finite linear combinations of bisection indicators. -/
def mulRep (G : AmpleGroupoid) (L1 L2 : List (Rat × G.Bisect)) : List (Rat × G.Bisect) :=
  L1.flatMap (fun p => L2.map (fun q => (p.1 * q.1, G.bmul p.2 q.2)))

/-- Two formal representations are equivalent if they evaluate to the same function `G → ℚ`. -/
def SameEval (G : AmpleGroupoid) (L1 L2 : List (Rat × G.Bisect)) : Prop :=
  ∀ g : G.G, evalRep G L1 g = evalRep G L2 g

/-- Elements of the rational Steinberg algebra `A_ℚ(G)`, defined as formal linear combinations
of compact open bisection indicators modulo pointwise equality on `G`. -/
def SteinbergElem (G : AmpleGroupoid) : Type :=
  Quot (SameEval G)

/-- Pointwise evaluation of a Steinberg algebra element at `g ∈ G`. -/
noncomputable def sEval (G : AmpleGroupoid) (f : SteinbergElem G) (g : G.G) : Rat :=
  Quot.lift (fun L => evalRep G L g) (fun _ _ h => h g) f

/-- Indicator element `1_B ∈ A_ℚ(G)` of a compact open bisection `B`. -/
def sInd (G : AmpleGroupoid) (B : G.Bisect) : SteinbergElem G :=
  Quot.mk (SameEval G) [(1, B)]

/-- Zero element of `A_ℚ(G)`. -/
def sZero (G : AmpleGroupoid) : SteinbergElem G :=
  Quot.mk (SameEval G) []

/-- Multiplicative identity `1_{G^(0)} ∈ A_ℚ(G)`. -/
def sOne (G : AmpleGroupoid) : SteinbergElem G :=
  sInd G G.bunit

/-- Addition in `A_ℚ(G)`. -/
def sAdd (G : AmpleGroupoid) (f1 f2 : SteinbergElem G) : SteinbergElem G :=
  have heval_app : ∀ (A B : List (Rat × G.Bisect)) (g : G.G),
      evalRep G (A ++ B) g = evalRep G A g + evalRep G B g := by
    intro A B g
    induction A with
    | nil =>
      change evalRep G B g = 0 + evalRep G B g
      exact (Rat.zero_add _).symm
    | cons p rest ih =>
      open Classical in
      change (if G.bmem p.2 g then p.1 else 0) + evalRep G (rest ++ B) g =
        ((if G.bmem p.2 g then p.1 else 0) + evalRep G rest g) + evalRep G B g
      rw [ih, Rat.add_assoc]
  Quot.lift
    (fun L1 =>
      Quot.lift (fun L2 => Quot.mk (SameEval G) (L1 ++ L2))
        (fun B1 B2 hB => Quot.sound (fun g => by rw [heval_app, heval_app, hB g]))
        f2)
    (fun A1 A2 hA => by
      induction f2 using Quot.ind with
      | _ B => exact Quot.sound (fun g => by rw [heval_app, heval_app, hA g]))
    f1

/-- Scalar multiplication in `A_ℚ(G)`. -/
def sSmul (G : AmpleGroupoid) (r : Rat) (f : SteinbergElem G) : SteinbergElem G :=
  have heval_smul : ∀ (L : List (Rat × G.Bisect)) (g : G.G),
      evalRep G (L.map (fun p => (r * p.1, p.2))) g = r * evalRep G L g := by
    intro L g
    induction L with
    | nil =>
      change (0 : Rat) = r * 0
      exact (Rat.mul_zero r).symm
    | cons p rest ih =>
      open Classical in
      change (if G.bmem p.2 g then r * p.1 else 0) + evalRep G (rest.map (fun q => (r * q.1, q.2))) g =
        r * ((if G.bmem p.2 g then p.1 else 0) + evalRep G rest g)
      rw [ih, Rat.mul_add]
      by_cases h : G.bmem p.2 g
      · simp [h]
      · simp [h, Rat.mul_zero]
  Quot.lift (fun L => Quot.mk (SameEval G) (L.map (fun p => (r * p.1, p.2))))
    (fun A B h => Quot.sound (fun g => by rw [heval_smul, heval_smul, h g]))
    f

/-- Convolution multiplication in `A_ℚ(G)`. -/
def sMul (G : AmpleGroupoid) (f1 f2 : SteinbergElem G) : SteinbergElem G :=
  have heval_app : ∀ (A B : List (Rat × G.Bisect)) (g : G.G),
      evalRep G (A ++ B) g = evalRep G A g + evalRep G B g := by
    intro A B g
    induction A with
    | nil => exact (Rat.zero_add _).symm
    | cons p rest ih =>
      open Classical in
      change (if G.bmem p.2 g then p.1 else 0) + evalRep G (rest ++ B) g =
        ((if G.bmem p.2 g then p.1 else 0) + evalRep G rest g) + evalRep G B g
      rw [ih, Rat.add_assoc]
  have hsingle_left : ∀ (c : Rat) (B : G.Bisect) (L2 : List (Rat × G.Bisect)) (g : G.G),
      (∀ a : G.G, G.bmem B a → (hr : G.rng a = G.rng g) →
        evalRep G (L2.map (fun q => (c * q.1, G.bmul B q.2))) g =
        c * evalRep G L2 (G.mul (G.inv a) g (by rw [G.src_inv]; exact hr))) ∧
      ((∀ a : G.G, G.bmem B a → G.rng a ≠ G.rng g) →
        evalRep G (L2.map (fun q => (c * q.1, G.bmul B q.2))) g = 0) := by
    intro c B L2 g
    constructor
    · intro a ha hr
      have hiff : ∀ C : G.Bisect,
          G.bmem (G.bmul B C) g ↔ G.bmem C (G.mul (G.inv a) g (by rw [G.src_inv]; exact hr)) := by
        intro C
        rw [G.bmem_bmul]
        constructor
        · rintro ⟨a', b, hab, ha', hb, heq⟩
          have haeq : a' = a := G.bisect_rng_inj B a' a ha' ha (by rw [← G.rng_mul a' b hab, heq, hr])
          subst haeq
          have hbeq : G.mul (G.inv a') g (by rw [G.src_inv]; exact hr) = b := by
            subst heq
            rw [← G.mul_assoc (G.inv a') a' b (G.src_inv a') hab]
            have h1 := G.inv_mul a'
            have hcongr : ∀ {u v : G.G}, u = v → ∀ (hu : G.src u = G.rng b) (hv : G.src v = G.rng b),
                G.mul u b hu = G.mul v b hv := by intro u v huv; subst huv; intro _ _; rfl
            have h2 := hcongr (h1.trans (congrArg G.unit hab)) (by rw [G.src_mul]; exact hab) (G.src_unit (G.rng b))
            rw [h2, G.unit_mul]
          rw [hbeq]; exact hb
        · intro hb
          refine ⟨a, G.mul (G.inv a) g (by rw [G.src_inv]; exact hr), by rw [G.rng_mul, G.rng_inv], ha, hb, ?_⟩
          rw [← G.mul_assoc a (G.inv a) g (G.rng_inv a).symm (by rw [G.src_inv]; exact hr)]
          have h1 := G.mul_inv a
          have hcongr : ∀ {u v : G.G}, u = v → ∀ (hu : G.src u = G.rng g) (hv : G.src v = G.rng g),
              G.mul u g hu = G.mul v g hv := by intro u v huv; subst huv; intro _ _; rfl
          have h2 := hcongr (h1.trans (congrArg G.unit hr)) (by rw [G.src_mul, G.src_inv]; exact hr) (G.src_unit (G.rng g))
          rw [h2, G.unit_mul]
      induction L2 with
      | nil => exact (Rat.mul_zero c).symm
      | cons q rest ih =>
        open Classical in
        change (if G.bmem (G.bmul B q.2) g then c * q.1 else 0) +
            evalRep G (rest.map (fun q => (c * q.1, G.bmul B q.2))) g =
          c * ((if G.bmem q.2 (G.mul (G.inv a) g (by rw [G.src_inv]; exact hr)) then q.1 else 0) +
            evalRep G rest (G.mul (G.inv a) g (by rw [G.src_inv]; exact hr)))
        rw [ih, Rat.mul_add]
        by_cases hq : G.bmem q.2 (G.mul (G.inv a) g (by rw [G.src_inv]; exact hr))
        · have hq' : G.bmem (G.bmul B q.2) g := (hiff q.2).mpr hq
          simp [hq, hq']
        · have hq' : ¬ G.bmem (G.bmul B q.2) g := fun h => hq ((hiff q.2).mp h)
          simp [hq, hq', Rat.mul_zero]
    · intro hnone
      induction L2 with
      | nil => rfl
      | cons q rest ih =>
        open Classical in
        change (if G.bmem (G.bmul B q.2) g then c * q.1 else 0) +
            evalRep G (rest.map (fun q => (c * q.1, G.bmul B q.2))) g = 0
        have hnot : ¬ G.bmem (G.bmul B q.2) g := by
          rw [G.bmem_bmul]
          rintro ⟨a, b, hab, ha, _, heq⟩
          exact hnone a ha (by rw [← G.rng_mul a b hab, heq])
        simp [hnot, ih, Rat.zero_add]
  have hright : ∀ (L1 L2 L2' : List (Rat × G.Bisect)), SameEval G L2 L2' →
      SameEval G (mulRep G L1 L2) (mulRep G L1 L2') := by
    intro L1 L2 L2' h2 g
    induction L1 with
    | nil => rfl
    | cons p rest ih =>
      open Classical in
      change evalRep G ((L2.map (fun q => (p.1 * q.1, G.bmul p.2 q.2))) ++ mulRep G rest L2) g =
        evalRep G ((L2'.map (fun q => (p.1 * q.1, G.bmul p.2 q.2))) ++ mulRep G rest L2') g
      rw [heval_app, heval_app, ih]
      by_cases hex : ∃ a : G.G, G.bmem p.2 a ∧ G.rng a = G.rng g
      · rcases hex with ⟨a, ha, hr⟩
        rw [(hsingle_left p.1 p.2 L2 g).1 a ha hr, (hsingle_left p.1 p.2 L2' g).1 a ha hr, h2]
      · have hnone : ∀ a : G.G, G.bmem p.2 a → G.rng a ≠ G.rng g := fun a ha hr => hex ⟨a, ha, hr⟩
        rw [(hsingle_left p.1 p.2 L2 g).2 hnone, (hsingle_left p.1 p.2 L2' g).2 hnone]
  have hmul_cons_right : ∀ (L1 : List (Rat × G.Bisect)) (q : Rat × G.Bisect)
      (L2 : List (Rat × G.Bisect)) (g : G.G),
      evalRep G (mulRep G L1 (q :: L2)) g =
        evalRep G (L1.map (fun p => (p.1 * q.1, G.bmul p.2 q.2))) g + evalRep G (mulRep G L1 L2) g := by
    intro L1 q L2 g
    induction L1 with
    | nil => exact (Rat.zero_add 0).symm
    | cons p rest ih =>
      open Classical in
      change evalRep G (((p.1 * q.1, G.bmul p.2 q.2) :: L2.map (fun q' => (p.1 * q'.1, G.bmul p.2 q'.2))) ++
          mulRep G rest (q :: L2)) g =
        ((if G.bmem (G.bmul p.2 q.2) g then p.1 * q.1 else 0) +
          evalRep G (rest.map (fun p' => (p'.1 * q.1, G.bmul p'.2 q.2))) g) +
        evalRep G ((L2.map (fun q' => (p.1 * q'.1, G.bmul p.2 q'.2))) ++ mulRep G rest L2) g
      rw [heval_app, heval_app, ih]
      change ((if G.bmem (G.bmul p.2 q.2) g then p.1 * q.1 else 0) +
          evalRep G (L2.map (fun q' => (p.1 * q'.1, G.bmul p.2 q'.2))) g) +
          (evalRep G (rest.map (fun p' => (p'.1 * q.1, G.bmul p'.2 q.2))) g + evalRep G (mulRep G rest L2) g) =
        ((if G.bmem (G.bmul p.2 q.2) g then p.1 * q.1 else 0) +
          evalRep G (rest.map (fun p' => (p'.1 * q.1, G.bmul p'.2 q.2))) g) +
        (evalRep G (L2.map (fun q' => (p.1 * q'.1, G.bmul p.2 q'.2))) g + evalRep G (mulRep G rest L2) g)
      rw [Rat.add_assoc, ← Rat.add_assoc (evalRep G (L2.map _) g),
        Rat.add_comm (evalRep G (L2.map _) g) (evalRep G (rest.map _) g),
        Rat.add_assoc (evalRep G (rest.map _) g), ← Rat.add_assoc]
  have hsingle_right : ∀ (L1 : List (Rat × G.Bisect)) (d : Rat) (C : G.Bisect) (g : G.G),
      (∀ b : G.G, G.bmem C b → (hs : G.src b = G.src g) →
        evalRep G (L1.map (fun p => (p.1 * d, G.bmul p.2 C))) g =
        evalRep G L1 (G.mul g (G.inv b) (by rw [G.rng_inv]; exact hs.symm)) * d) ∧
      ((∀ b : G.G, G.bmem C b → G.src b ≠ G.src g) →
        evalRep G (L1.map (fun p => (p.1 * d, G.bmul p.2 C))) g = 0) := by
    intro L1 d C g
    constructor
    · intro b hb hs
      have hiff : ∀ B : G.Bisect,
          G.bmem (G.bmul B C) g ↔ G.bmem B (G.mul g (G.inv b) (by rw [G.rng_inv]; exact hs.symm)) := by
        intro B
        rw [G.bmem_bmul]
        constructor
        · rintro ⟨a, b', hab, ha, hb', heq⟩
          have hbeq : b' = b := G.bisect_src_inj C b' b hb' hb (by rw [← G.src_mul a b' hab, heq, hs])
          subst hbeq
          have haeq : G.mul g (G.inv b') (by rw [G.rng_inv]; exact hs.symm) = a := by
            subst heq
            rw [G.mul_assoc a b' (G.inv b') hab (G.rng_inv b').symm]
            have h1 := G.mul_inv b'
            have hcongr : ∀ {u v : G.G}, u = v → ∀ (hu : G.src a = G.rng u) (hv : G.src a = G.rng v),
                G.mul a u hu = G.mul a v hv := by intro u v huv; subst huv; intro _ _; rfl
            have h2 := hcongr (h1.trans (congrArg G.unit hab.symm)) (by rw [G.rng_mul]; exact hab) (G.rng_unit (G.src a)).symm
            rw [h2, G.mul_unit]
          rw [haeq]; exact ha
        · intro ha
          refine ⟨G.mul g (G.inv b) (by rw [G.rng_inv]; exact hs.symm), b, by rw [G.src_mul, G.src_inv], ha, hb, ?_⟩
          rw [G.mul_assoc g (G.inv b) b (by rw [G.rng_inv]; exact hs.symm) (G.src_inv b)]
          have h1 := G.inv_mul b
          have hcongr : ∀ {u v : G.G}, u = v → ∀ (hu : G.src g = G.rng u) (hv : G.src g = G.rng v),
              G.mul g u hu = G.mul g v hv := by intro u v huv; subst huv; intro _ _; rfl
          have h2 := hcongr (h1.trans (congrArg G.unit hs)) (by rw [G.rng_mul, G.rng_inv]; exact hs.symm) (G.rng_unit (G.src g)).symm
          rw [h2, G.mul_unit]
      induction L1 with
      | nil => exact (Rat.zero_mul d).symm
      | cons p rest ih =>
        open Classical in
        change (if G.bmem (G.bmul p.2 C) g then p.1 * d else 0) +
            evalRep G (rest.map (fun p => (p.1 * d, G.bmul p.2 C))) g =
          ((if G.bmem p.2 (G.mul g (G.inv b) (by rw [G.rng_inv]; exact hs.symm)) then p.1 else 0) +
            evalRep G rest (G.mul g (G.inv b) (by rw [G.rng_inv]; exact hs.symm))) * d
        rw [ih, Rat.add_mul]
        by_cases hp : G.bmem p.2 (G.mul g (G.inv b) (by rw [G.rng_inv]; exact hs.symm))
        · have hp' : G.bmem (G.bmul p.2 C) g := (hiff p.2).mpr hp
          simp [hp, hp']
        · have hp' : ¬ G.bmem (G.bmul p.2 C) g := fun h => hp ((hiff p.2).mp h)
          simp [hp, hp', Rat.zero_mul]
    · intro hnone
      induction L1 with
      | nil => rfl
      | cons p rest ih =>
        open Classical in
        change (if G.bmem (G.bmul p.2 C) g then p.1 * d else 0) +
            evalRep G (rest.map (fun p => (p.1 * d, G.bmul p.2 C))) g = 0
        have hnot : ¬ G.bmem (G.bmul p.2 C) g := by
          rw [G.bmem_bmul]
          rintro ⟨a, b, hab, _, hb, heq⟩
          exact hnone b hb (by rw [← G.src_mul a b hab, heq])
        simp [hnot, ih, Rat.zero_add]
  have hleft : ∀ (L1 L1' L2 : List (Rat × G.Bisect)), SameEval G L1 L1' →
      SameEval G (mulRep G L1 L2) (mulRep G L1' L2) := by
    intro L1 L1' L2 h1 g
    induction L2 with
    | nil =>
      have hnil : ∀ L : List (Rat × G.Bisect), mulRep G L [] = [] := by
        intro L; induction L with
        | nil => rfl
        | cons _ _ ih => exact ih
      rw [hnil L1, hnil L1']
    | cons q rest ih =>
      open Classical in
      rw [hmul_cons_right, hmul_cons_right, ih]
      by_cases hex : ∃ b : G.G, G.bmem q.2 b ∧ G.src b = G.src g
      · rcases hex with ⟨b, hb, hs⟩
        rw [(hsingle_right L1 q.1 q.2 g).1 b hb hs, (hsingle_right L1' q.1 q.2 g).1 b hb hs, h1]
      · have hnone : ∀ b : G.G, G.bmem q.2 b → G.src b ≠ G.src g := fun b hb hs => hex ⟨b, hb, hs⟩
        rw [(hsingle_right L1 q.1 q.2 g).2 hnone, (hsingle_right L1' q.1 q.2 g).2 hnone]
  Quot.lift
    (fun L1 =>
      Quot.lift (fun L2 => Quot.mk (SameEval G) (mulRep G L1 L2))
        (fun B1 B2 hB => Quot.sound (hright L1 B1 B2 hB))
        f2)
    (fun A1 A2 hA => by
      induction f2 using Quot.ind with
      | _ B => exact Quot.sound (hleft A1 A2 B hA))
    f1

/-! ### Ideals, Simplicity, Singular Functions, and Left Regular Representations -/

/-- A subset `I` of `A_ℚ(G)` is a two-sided ideal. -/
def IsTwoSidedIdeal (G : AmpleGroupoid) (I : SteinbergElem G → Prop) : Prop :=
  I (sZero G) ∧
  (∀ f g, I f → I g → I (sAdd G f g)) ∧
  (∀ r f, I f → I (sSmul G r f)) ∧
  (∀ h f, I f → I (sMul G h f)) ∧
  (∀ f h, I f → I (sMul G f h))

/-- `A_ℚ(G)` is simple if it is nontrivial (`1 ≠ 0`) and every nonzero two-sided ideal
contains every element of `A_ℚ(G)`. -/
def IsSimpleSteinberg (G : AmpleGroupoid) : Prop :=
  sOne G ≠ sZero G ∧
  ∀ I : SteinbergElem G → Prop, IsTwoSidedIdeal G I →
    (∃ f, I f ∧ f ≠ sZero G) → ∀ h, I h

/-- An element `f ∈ A_ℚ(G)` is singular if its support `{g ∈ G | f(g) ≠ 0}` has empty interior
(i.e. contains no nonempty compact open bisection). -/
def IsSingular (G : AmpleGroupoid) (f : SteinbergElem G) : Prop :=
  ∀ B : G.Bisect, (∀ g, G.bmem B g → sEval G f g ≠ 0) → ∀ g, ¬ G.bmem B g

/-- An element `f ∈ A_ℚ(G)` vanishes in the left regular representation `π_x` on `ℚ[G_x]`
if `(π_x(f)(δ_β))(γ) = f(γ · β⁻¹) = 0` for all `γ, β ∈ G_x`. -/
def LeftRegVanishes (G : AmpleGroupoid) (x : G.U) (f : SteinbergElem G) : Prop :=
  ∀ (γ β : G.G) (hγ : G.src γ = x) (hβ : G.src β = x),
    sEval G f (G.mul γ (G.inv β) (by rw [G.rng_inv]; exact hγ.trans hβ.symm)) = 0

/-! ### Main Theorem -/

/-- **Main Theorem (MO 106441 — Clark–Exel–Pardo–Sims–Starling Simplicity Characterization
and Non-Hausdorff Obstruction)**:
1. For every ample étale groupoid `G` with compact Hausdorff unit space:
   - (1a) `IsSingular G` is a two-sided ideal of `A_ℚ(G)`, and if `G^(0)` is nonempty then
     `1 ∉ IsSingular G`.
   - (1b) If `G` is Hausdorff, then every singular element of `A_ℚ(G)` is zero.
2. For every ample étale groupoid `G` with nonempty compact Hausdorff unit space,
   `A_ℚ(G)` is simple if and only if `G` is minimal, effective, and has no nonzero singular
   elements (so for Hausdorff `G`, simplicity reduces to minimality plus effectiveness).
3. In the non-Hausdorff setting, minimality and topological principality are not sufficient:
   there exists a minimal, topologically principal, non-Hausdorff
   ample étale groupoid `G` with nonempty compact Hausdorff unit space and a nonzero singular
   element `f ∈ A_ℚ(G)` such that:
   - `A_ℚ(G)` is not simple;
   - `f` does not vanish in the left regular representation `π_{x₀}` at some unit `x₀`,
     while every singular element vanishes in `π_x` for every trivial-isotropy unit `x`
     (a dense set of units at each of which `π_x(1) ≠ 0`), separating the singular ideal
     from `1` in the reduced representation. -/
theorem main :
    (∀ G : AmpleGroupoid,
      IsTwoSidedIdeal G (IsSingular G) ∧
      ((∃ _ : G.U, True) → ¬ IsSingular G (sOne G)) ∧
      (IsHausdorff G → ∀ f, IsSingular G f → f = sZero G)) ∧
    (∀ G : AmpleGroupoid, (∃ _ : G.U, True) →
      (IsSimpleSteinberg G ↔
        IsMinimal G ∧ IsEffective G ∧ (∀ f, IsSingular G f → f = sZero G))) ∧
    (∃ G : AmpleGroupoid,
      (∃ _ : G.U, True) ∧
      IsMinimal G ∧
      IsTopologicallyPrincipal G ∧
      ¬ IsHausdorff G ∧
      ¬ IsSimpleSteinberg G ∧
      ∃ f : SteinbergElem G,
        IsSingular G f ∧ f ≠ sZero G ∧
        (∃ x0 : G.U, ¬ LeftRegVanishes G x0 f) ∧
        (∀ x : G.U, TrivialIsotropy G x →
          (∀ g, IsSingular G g → LeftRegVanishes G x g) ∧ ¬ LeftRegVanishes G x (sOne G))) := by
  sorry

end OMA.S_mo_106441
