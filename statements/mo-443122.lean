import Mathlib.GroupTheory.FreeAbelianGroup

/-!
# Eilenberg–MacLane Model of `H⁴(K(A, 2); B)` and Quadratic Refinements of Whitehead Brackets

We formalize the algebraic model of cohomology classes in `H⁴(K(A, 2); B) ≅ H³_ab(A; B)`
for abelian groups `A, B` (MathOverflow 443122):
1. `QuadMap A B`: quadratic maps `q : A → B` (`q(-x) = q(x)` with bi-additive cross-effect
   `b_q(x, y) = q(x + y) - q(x) - q(y)`).
2. `WhiteheadGamma A`: Whitehead's universal quadratic functor `Γ(A)`, satisfying the
   universal property `(Γ(A) →+ B) ≃+ QuadMap A B`.
3. `AbelianH3 A B`: Eilenberg–MacLane's abelian 3-cohomology `H³_ab(A; B)` of abelian
   3-cocycles `(h, c)` modulo abelian 3-coboundaries `(δf, βf)`.
4. The trace homomorphism `tr : AbelianH3 A B →+ QuadMap A B` sending `[(h, c)]` to the
   quadratic refinement `x ↦ c(x, x)` of the symmetric Whitehead bracket
   `(x, y) ↦ c(x, y) + c(y, x)`, which is surjective on every free abelian group
   `FreeAbelianGroup I`.
-/

namespace OMA.S_mo_443122

/-- A quadratic map `q : A → B` between abelian groups: `q(-x) = q(x)` and its cross-effect
`b_q(x, y) = q(x + y) - q(x) - q(y)` is bi-additive. -/
structure QuadMap (A B : Type*) [AddCommGroup A] [AddCommGroup B] where
  toFun : A → B
  map_neg' : ∀ x : A, toFun (-x) = toFun x
  cross_add_left' : ∀ x y z : A,
    toFun (x + y + z) - toFun (x + y) - toFun z =
      (toFun (x + z) - toFun x - toFun z) + (toFun (y + z) - toFun y - toFun z)

instance {A B : Type*} [AddCommGroup A] [AddCommGroup B] : AddCommGroup (QuadMap A B) where
  zero :=
    { toFun := fun _ ↦ 0
      map_neg' := fun _ ↦ rfl
      cross_add_left' := fun _ _ _ ↦ by simp }
  add p q :=
    { toFun := fun x ↦ p.toFun x + q.toFun x
      map_neg' := fun x ↦ by rw [p.map_neg', q.map_neg']
      cross_add_left' := fun x y z ↦ by
        have hp := p.cross_add_left' x y z
        have hq := q.cross_add_left' x y z
        have h1 : (p.toFun (x + y + z) + q.toFun (x + y + z)) -
              (p.toFun (x + y) + q.toFun (x + y)) - (p.toFun z + q.toFun z) =
            (p.toFun (x + y + z) - p.toFun (x + y) - p.toFun z) +
              (q.toFun (x + y + z) - q.toFun (x + y) - q.toFun z) := by
          simp only [sub_eq_add_neg, neg_add, add_assoc]
          ac_rfl
        have h2 : ((p.toFun (x + z) + q.toFun (x + z)) - (p.toFun x + q.toFun x) -
              (p.toFun z + q.toFun z)) +
              ((p.toFun (y + z) + q.toFun (y + z)) - (p.toFun y + q.toFun y) -
              (p.toFun z + q.toFun z)) =
            ((p.toFun (x + z) - p.toFun x - p.toFun z) +
              (p.toFun (y + z) - p.toFun y - p.toFun z)) +
            ((q.toFun (x + z) - q.toFun x - q.toFun z) +
              (q.toFun (y + z) - q.toFun y - q.toFun z)) := by
          simp only [sub_eq_add_neg, neg_add, add_assoc]
          ac_rfl
        rw [h1, h2, hp, hq] }
  neg p :=
    { toFun := fun x ↦ -p.toFun x
      map_neg' := fun x ↦ by rw [p.map_neg']
      cross_add_left' := fun x y z ↦ by
        have hp := p.cross_add_left' x y z
        have h1 : -p.toFun (x + y + z) - -p.toFun (x + y) - -p.toFun z =
            -(p.toFun (x + y + z) - p.toFun (x + y) - p.toFun z) := by
          simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
        have h2 : (-p.toFun (x + z) - -p.toFun x - -p.toFun z) +
              (-p.toFun (y + z) - -p.toFun y - -p.toFun z) =
            -((p.toFun (x + z) - p.toFun x - p.toFun z) +
              (p.toFun (y + z) - p.toFun y - p.toFun z)) := by
          simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
        rw [h1, h2, hp] }
  add_assoc a b c := by
    cases a; cases b; cases c
    rw [QuadMap.mk.injEq]
    funext x; exact add_assoc _ _ _
  zero_add a := by
    cases a
    rw [QuadMap.mk.injEq]
    funext x; exact zero_add _
  add_zero a := by
    cases a
    rw [QuadMap.mk.injEq]
    funext x; exact add_zero _
  nsmul n p :=
    { toFun := fun x ↦ n • p.toFun x
      map_neg' := fun x ↦ by rw [p.map_neg']
      cross_add_left' := fun x y z ↦ by
        rw [← smul_sub, ← smul_sub, ← smul_sub, ← smul_sub, ← smul_sub, ← smul_sub,
          ← smul_add, p.cross_add_left'] }
  nsmul_zero a := by
    cases a
    rw [QuadMap.mk.injEq]
    funext x; exact zero_nsmul _
  nsmul_succ n a := by
    cases a
    rw [QuadMap.mk.injEq]
    funext x; exact AddMonoid.nsmul_succ n _
  zsmul n p :=
    { toFun := fun x ↦ n • p.toFun x
      map_neg' := fun x ↦ by rw [p.map_neg']
      cross_add_left' := fun x y z ↦ by
        rw [← smul_sub, ← smul_sub, ← smul_sub, ← smul_sub, ← smul_sub, ← smul_sub,
          ← smul_add, p.cross_add_left'] }
  zsmul_zero' a := by
    cases a
    rw [QuadMap.mk.injEq]
    funext x; exact SubNegMonoid.zsmul_zero' _
  zsmul_succ' n a := by
    cases a
    rw [QuadMap.mk.injEq]
    funext x; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by
    cases a
    rw [QuadMap.mk.injEq]
    funext x; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by
    cases a
    rw [QuadMap.mk.injEq]
    funext x; exact neg_add_cancel _
  add_comm a b := by
    cases a; cases b
    rw [QuadMap.mk.injEq]
    funext x; exact add_comm _ _

/-- The subgroup of quadratic relations in `FreeAbelianGroup A` defining Whitehead's
universal quadratic functor `Γ(A)`. -/
def whiteheadRel (A : Type*) [AddCommGroup A] : AddSubgroup (FreeAbelianGroup A) :=
  AddSubgroup.closure
    ({g : FreeAbelianGroup A | ∃ x : A, g = FreeAbelianGroup.of (-x) - FreeAbelianGroup.of x} ∪
     {g : FreeAbelianGroup A | ∃ x y z : A,
       g = FreeAbelianGroup.of (x + y + z) - FreeAbelianGroup.of (x + y) -
           FreeAbelianGroup.of (x + z) - FreeAbelianGroup.of (y + z) +
           FreeAbelianGroup.of x + FreeAbelianGroup.of y + FreeAbelianGroup.of z})

/-- Whitehead's universal quadratic functor `Γ(A) = FreeAbelianGroup A ⧸ whiteheadRel A`. -/
abbrev WhiteheadGamma (A : Type*) [AddCommGroup A] : Type _ :=
  FreeAbelianGroup A ⧸ whiteheadRel A

/-- The canonical universal quadratic generator map `γ : A → Γ(A)`. -/
def whiteheadMk {A : Type*} [AddCommGroup A] (x : A) : WhiteheadGamma A :=
  QuotientAddGroup.mk (FreeAbelianGroup.of x)

/-- An Eilenberg–MacLane abelian 3-cocycle `(h, c)` of `A` with coefficients in `B`,
representing a cohomology class in `H⁴(K(A, 2); B) ≅ H³_ab(A; B)`. -/
structure AbelianThreeCocycle (A B : Type*) [AddCommGroup A] [AddCommGroup B] where
  h : A → A → A → B
  c : A → A → B
  cocycle : ∀ x y z w : A,
    h y z w - h (x + y) z w + h x (y + z) w - h x y (z + w) + h x y z = 0
  hex₁ : ∀ x y z : A,
    h x y z - h x z y + h z x y + c (x + y) z - c x z - c y z = 0
  hex₂ : ∀ x y z : A,
    h x y z - h y x z + h y z x = c x (y + z) - c x y - c x z

instance {A B : Type*} [AddCommGroup A] [AddCommGroup B] :
    AddCommGroup (AbelianThreeCocycle A B) where
  zero :=
    { h := fun _ _ _ ↦ 0
      c := fun _ _ ↦ 0
      cocycle := fun _ _ _ _ ↦ by simp
      hex₁ := fun _ _ _ ↦ by simp
      hex₂ := fun _ _ _ ↦ by simp }
  add u v :=
    { h := fun x y z ↦ u.h x y z + v.h x y z
      c := fun x y ↦ u.c x y + v.c x y
      cocycle := fun x y z w ↦ by
        have h1 : (u.h y z w + v.h y z w) - (u.h (x + y) z w + v.h (x + y) z w) +
              (u.h x (y + z) w + v.h x (y + z) w) - (u.h x y (z + w) + v.h x y (z + w)) +
              (u.h x y z + v.h x y z) =
            (u.h y z w - u.h (x + y) z w + u.h x (y + z) w - u.h x y (z + w) + u.h x y z) +
              (v.h y z w - v.h (x + y) z w + v.h x (y + z) w - v.h x y (z + w) + v.h x y z) := by
          simp only [sub_eq_add_neg, neg_add, add_assoc]
          ac_rfl
        rw [h1, u.cocycle, v.cocycle, add_zero]
      hex₁ := fun x y z ↦ by
        have h1 : (u.h x y z + v.h x y z) - (u.h x z y + v.h x z y) + (u.h z x y + v.h z x y) +
              (u.c (x + y) z + v.c (x + y) z) - (u.c x z + v.c x z) - (u.c y z + v.c y z) =
            (u.h x y z - u.h x z y + u.h z x y + u.c (x + y) z - u.c x z - u.c y z) +
              (v.h x y z - v.h x z y + v.h z x y + v.c (x + y) z - v.c x z - v.c y z) := by
          simp only [sub_eq_add_neg, neg_add, add_assoc]
          ac_rfl
        rw [h1, u.hex₁, v.hex₁, add_zero]
      hex₂ := fun x y z ↦ by
        have h1 : (u.h x y z + v.h x y z) - (u.h y x z + v.h y x z) + (u.h y z x + v.h y z x) =
            (u.h x y z - u.h y x z + u.h y z x) + (v.h x y z - v.h y x z + v.h y z x) := by
          simp only [sub_eq_add_neg, neg_add, add_assoc]
          ac_rfl
        have h2 : (u.c x (y + z) + v.c x (y + z)) - (u.c x y + v.c x y) - (u.c x z + v.c x z) =
            (u.c x (y + z) - u.c x y - u.c x z) + (v.c x (y + z) - v.c x y - v.c x z) := by
          simp only [sub_eq_add_neg, neg_add, add_assoc]
          ac_rfl
        rw [h1, h2, u.hex₂, v.hex₂] }
  neg u :=
    { h := fun x y z ↦ -u.h x y z
      c := fun x y ↦ -u.c x y
      cocycle := fun x y z w ↦ by
        have h1 : -u.h y z w - -u.h (x + y) z w + -u.h x (y + z) w - -u.h x y (z + w) + -u.h x y z =
            -(u.h y z w - u.h (x + y) z w + u.h x (y + z) w - u.h x y (z + w) + u.h x y z) := by
          simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
        rw [h1, u.cocycle, neg_zero]
      hex₁ := fun x y z ↦ by
        have h1 : -u.h x y z - -u.h x z y + -u.h z x y + -u.c (x + y) z - -u.c x z - -u.c y z =
            -(u.h x y z - u.h x z y + u.h z x y + u.c (x + y) z - u.c x z - u.c y z) := by
          simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
        rw [h1, u.hex₁, neg_zero]
      hex₂ := fun x y z ↦ by
        have h1 : -u.h x y z - -u.h y x z + -u.h y z x = -(u.h x y z - u.h y x z + u.h y z x) := by
          simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
        have h2 : -u.c x (y + z) - -u.c x y - -u.c x z = -(u.c x (y + z) - u.c x y - u.c x z) := by
          simp only [sub_eq_add_neg, neg_add, neg_neg, add_assoc]
        rw [h1, h2, u.hex₂] }
  add_assoc a b c := by
    cases a; cases b; cases c
    rw [AbelianThreeCocycle.mk.injEq]
    constructor
    · funext x y z; exact add_assoc _ _ _
    · funext x y; exact add_assoc _ _ _
  zero_add a := by
    cases a
    rw [AbelianThreeCocycle.mk.injEq]
    constructor
    · funext x y z; exact zero_add _
    · funext x y; exact zero_add _
  add_zero a := by
    cases a
    rw [AbelianThreeCocycle.mk.injEq]
    constructor
    · funext x y z; exact add_zero _
    · funext x y; exact add_zero _
  nsmul n u :=
    { h := fun x y z ↦ n • u.h x y z
      c := fun x y ↦ n • u.c x y
      cocycle := fun x y z w ↦ by
        rw [← smul_sub, ← smul_add, ← smul_sub, ← smul_add, u.cocycle, smul_zero]
      hex₁ := fun x y z ↦ by
        rw [← smul_sub, ← smul_add, ← smul_add, ← smul_sub, ← smul_sub, u.hex₁, smul_zero]
      hex₂ := fun x y z ↦ by
        rw [← smul_sub, ← smul_add, ← smul_sub, ← smul_sub, u.hex₂] }
  nsmul_zero a := by
    cases a
    rw [AbelianThreeCocycle.mk.injEq]
    constructor
    · funext x y z; exact zero_nsmul _
    · funext x y; exact zero_nsmul _
  nsmul_succ n a := by
    cases a
    rw [AbelianThreeCocycle.mk.injEq]
    constructor
    · funext x y z; exact AddMonoid.nsmul_succ n _
    · funext x y; exact AddMonoid.nsmul_succ n _
  zsmul n u :=
    { h := fun x y z ↦ n • u.h x y z
      c := fun x y ↦ n • u.c x y
      cocycle := fun x y z w ↦ by
        rw [← smul_sub, ← smul_add, ← smul_sub, ← smul_add, u.cocycle, smul_zero]
      hex₁ := fun x y z ↦ by
        rw [← smul_sub, ← smul_add, ← smul_add, ← smul_sub, ← smul_sub, u.hex₁, smul_zero]
      hex₂ := fun x y z ↦ by
        rw [← smul_sub, ← smul_add, ← smul_sub, ← smul_sub, u.hex₂] }
  zsmul_zero' a := by
    cases a
    rw [AbelianThreeCocycle.mk.injEq]
    constructor
    · funext x y z; exact SubNegMonoid.zsmul_zero' _
    · funext x y; exact SubNegMonoid.zsmul_zero' _
  zsmul_succ' n a := by
    cases a
    rw [AbelianThreeCocycle.mk.injEq]
    constructor
    · funext x y z; exact SubNegMonoid.zsmul_succ' n _
    · funext x y; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by
    cases a
    rw [AbelianThreeCocycle.mk.injEq]
    constructor
    · funext x y z; exact SubNegMonoid.zsmul_neg' n _
    · funext x y; exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by
    cases a
    rw [AbelianThreeCocycle.mk.injEq]
    constructor
    · funext x y z; exact neg_add_cancel _
    · funext x y; exact neg_add_cancel _
  add_comm a b := by
    cases a; cases b
    rw [AbelianThreeCocycle.mk.injEq]
    constructor
    · funext x y z; exact add_comm _ _
    · funext x y; exact add_comm _ _

/-- The abelian 3-coboundary `d(f) = (δf, βf)` of a 2-cochain `f : A → A → B`. -/
def coboundary {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A → A → B) :
    AbelianThreeCocycle A B where
  h x y z := f y z - f (x + y) z + f x (y + z) - f x y
  c x y := f x y - f y x
  cocycle x y z w := by
    rw [add_assoc x y z, add_assoc y z w]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have hc :
        (f z w + -f (y + z) w + f y (z + w) + -f y z) +
          (-f z w + f (x + (y + z)) w + -f (x + y) (z + w) + f (x + y) z) +
          (f (y + z) w + -f (x + (y + z)) w + f x (y + (z + w)) + -f x (y + z)) +
          (-f y (z + w) + f (x + y) (z + w) + -f x (y + (z + w)) + f x y) +
          (f y z + -f (x + y) z + f x (y + z) + -f x y) =
        (f z w + -f z w) + (-f (y + z) w + f (y + z) w) +
          (f y (z + w) + -f y (z + w)) + (-f y z + f y z) +
          (f (x + (y + z)) w + -f (x + (y + z)) w) +
          (-f (x + y) (z + w) + f (x + y) (z + w)) +
          (f (x + y) z + -f (x + y) z) +
          (f x (y + (z + w)) + -f x (y + (z + w))) +
          (-f x (y + z) + f x (y + z)) + (f x y + -f x y) := by
      ac_rfl
    rw [hc]
    simp
  hex₁ x y z := by
    rw [add_comm z x, add_comm z y]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have hc :
        (f y z + -f (x + y) z + f x (y + z) + -f x y) +
          (-f z y + f (x + z) y + -f x (y + z) + f x z) +
          (f x y + -f (x + z) y + f z (x + y) + -f z x) +
          (f (x + y) z + -f z (x + y)) + (-f x z + f z x) + (-f y z + f z y) =
        (f y z + -f y z) + (-f (x + y) z + f (x + y) z) +
          (f x (y + z) + -f x (y + z)) + (-f x y + f x y) +
          (-f z y + f z y) + (f (x + z) y + -f (x + z) y) +
          (f x z + -f x z) + (f z (x + y) + -f z (x + y)) + (-f z x + f z x) := by
      ac_rfl
    rw [hc]
    simp
  hex₂ x y z := by
    rw [add_comm y x, add_comm z x]
    simp only [sub_eq_add_neg, neg_add, neg_neg]
    have hc :
        (f y z + -f (x + y) z + f x (y + z) + -f x y) +
          (-f x z + f (x + y) z + -f y (x + z) + f y x) +
          (f z x + -f (y + z) x + f y (x + z) + -f y z) =
        (f y z + -f y z) + (-f (x + y) z + f (x + y) z) +
          (-f y (x + z) + f y (x + z)) +
          ((f x (y + z) + -f (y + z) x) + (-f x y + f y x) + (-f x z + f z x)) := by
      ac_rfl
    rw [hc]
    simp

/-- The subgroup of abelian 3-coboundaries inside `AbelianThreeCocycle A B`. -/
def AbelianThreeCoboundary (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    AddSubgroup (AbelianThreeCocycle A B) where
  carrier := Set.range (coboundary (A := A) (B := B))
  zero_mem' := ⟨fun _ _ ↦ 0, by
    rw [coboundary]
    change AbelianThreeCocycle.mk _ _ _ _ _ = AbelianThreeCocycle.mk _ _ _ _ _
    rw [AbelianThreeCocycle.mk.injEq]
    constructor
    · funext x y z; simp
    · funext x y; simp⟩
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    refine ⟨fun x y ↦ f x y + g x y, ?_⟩
    rw [coboundary]
    change AbelianThreeCocycle.mk _ _ _ _ _ = AbelianThreeCocycle.mk _ _ _ _ _
    rw [AbelianThreeCocycle.mk.injEq]
    constructor
    · funext x y z
      simp only [coboundary, sub_eq_add_neg, neg_add, add_assoc]
      ac_rfl
    · funext x y
      simp only [coboundary, sub_eq_add_neg, neg_add, add_assoc]
      ac_rfl
  neg_mem' := by
    rintro _ ⟨f, rfl⟩
    refine ⟨fun x y ↦ -f x y, ?_⟩
    rw [coboundary]
    change AbelianThreeCocycle.mk _ _ _ _ _ = AbelianThreeCocycle.mk _ _ _ _ _
    rw [AbelianThreeCocycle.mk.injEq]
    constructor
    · funext x y z
      simp only [coboundary, sub_eq_add_neg, neg_add, neg_neg, add_assoc]
    · funext x y
      simp only [coboundary, sub_eq_add_neg, neg_add, neg_neg, add_assoc]

/-- Eilenberg–MacLane's abelian 3-cohomology group `H³_ab(A; B) ≅ H⁴(K(A, 2); B)`. -/
abbrev AbelianH3 (A B : Type*) [AddCommGroup A] [AddCommGroup B] : Type _ :=
  AbelianThreeCocycle A B ⧸ AbelianThreeCoboundary A B

/-- Algebraic model of `H⁴(K(A, 2); B)`:
1. Whitehead's universal quadratic functor satisfies `(Γ(A) →+ B) ≃+ QuadMap A B`.
2. The trace homomorphism `tr : H³_ab(A; B) →+ QuadMap A B` sends each abelian 3-cocycle
   class `[(h, c)]` to the quadratic refinement `x ↦ c(x, x)` of the symmetric Whitehead
   bracket `(x, y) ↦ c(x, y) + c(y, x)`.
3. For every free abelian group `FreeAbelianGroup I`, this trace homomorphism is surjective. -/
theorem main :
    (∀ (A B : Type*) [AddCommGroup A] [AddCommGroup B],
      ∃ (e : (WhiteheadGamma A →+ B) ≃+ QuadMap A B),
        ∀ (φ : WhiteheadGamma A →+ B) (x : A), (e φ).toFun x = φ (whiteheadMk x)) ∧
    (∀ (A B : Type*) [AddCommGroup A] [AddCommGroup B],
      ∃ (tr : AbelianH3 A B →+ QuadMap A B),
        (∀ (z : AbelianThreeCocycle A B) (x : A),
          (tr (QuotientAddGroup.mk z)).toFun x = z.c x x) ∧
        (∀ (z : AbelianThreeCocycle A B) (x y : A),
          (tr (QuotientAddGroup.mk z)).toFun (x + y) -
            (tr (QuotientAddGroup.mk z)).toFun x -
            (tr (QuotientAddGroup.mk z)).toFun y = z.c x y + z.c y x)) ∧
    (∀ (I B : Type*) [AddCommGroup B],
      ∀ (q : QuadMap (FreeAbelianGroup I) B),
        ∃ (z : AbelianThreeCocycle (FreeAbelianGroup I) B),
          ∀ x : FreeAbelianGroup I, z.c x x = q.toFun x) := by
  sorry

end OMA.S_mo_443122
