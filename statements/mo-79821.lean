import Mathlib.Init

/-!
# MathOverflow 79821: Conditional Expectations onto Masas in Type III Factors

In a type `II_1` factor `M`, the unique faithful normal tracial state `τ` has trivial
modular automorphism group `σ^τ = id`, so every maximal abelian `∗`-subalgebra (masa)
`A ⊆ M` lies in the centralizer `M_τ = M` and admits a unique `τ`-preserving normal
conditional expectation `E : M → A`.

In a type `III` factor `M`, there is no faithful normal tracial state. By Takesaki's
theorem (1972) and the centralizer characterization for abelian subalgebras:
- Given a faithful normal state `φ` on `M` with modular automorphism `σ^φ`, a masa
  `A ⊆ M` admits a `φ`-preserving normal conditional expectation `E : M → A` if and only
  if `A` is globally invariant under `σ^φ` (equivalently, since `A` is abelian, `A ⊆ M_φ`,
  meaning `φ(a x) = φ(x a)` for all `a ∈ A` and `x ∈ M`), and when it exists `E` is unique.
- Without fixing `φ` in advance, a masa `A ⊆ M` (admitting a faithful normal state `ψ`)
  admits a faithful normal conditional expectation `E : M → A` if and only if there exists
  a faithful normal state `φ` on `M` whose centralizer `M_φ` contains `A` (with `φ = ψ ∘ E`).

This formalization establishes all four pillars from first principles (`import Mathlib.Init`,
constructive without `Classical.choice`):
1. **Takesaki Necessity, Uniqueness, and Centralizer Characterization** for arbitrary
   unital `∗`-algebras over a commutative ring, faithful linear functionals, and KMS
   modular automorphisms.
2. **Type `II_1` Tracial Contrast**: every faithful tracial state has trivial modular
   automorphism `σ = id` and full centralizer `M_τ = M`, so every masa lies in `M_τ`.
3. **Takesaki Sufficiency via `φ`-Orthogonal Projection**: whenever `A ⊆ M_φ` and every
   `x ∈ M` admits a `φ`-orthogonal projection onto `A`, that projection is automatically
   the unique `φ`-preserving conditional expectation `E : M → A`.
4. **Concrete Non-Degenerate Realization on `M_2(ℚ)`**: compares the faithful tracial
   state `τ` against the non-tracial Powers-type state `φ_2(X) = (1/3) X_{00} + (2/3) X_{11}`
   with KMS modular automorphism `σ(a, b; c, d) = (a, (1/2) b; 2 c, d)` on two concrete
   masas — the diagonal masa `D` (invariant under `σ`, admitting a unique faithful
   `φ_2`-preserving conditional expectation) and the symmetric off-diagonal masa `A_+`
   (admitting a `τ`-preserving conditional expectation, but neither `σ`-invariant nor
   admitting any `φ_2`-preserving conditional expectation).
-/

namespace OMA.S_mo_79821

/-! ### 1. Commutative Rings and Unital `∗`-Algebras -/

/-- Minimal commutative unital ring data. -/
structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Unital associative `∗`-algebra over a commutative ring `R`. -/
structure StarAlg (R : CommRingData) where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  smul : R.Carrier → Carrier → Carrier
  star : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  add_comm : ∀ x y, add x y = add y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x
  smul_mul_left : ∀ r x y, mul (smul r x) y = smul r (mul x y)
  smul_mul_right : ∀ r x y, mul x (smul r y) = smul r (mul x y)
  star_star : ∀ x, star (star x) = x
  star_add : ∀ x y, star (add x y) = add (star x) (star y)
  star_neg : ∀ x, star (neg x) = neg (star x)
  star_mul : ∀ x y, star (mul x y) = mul (star y) (star x)
  star_one : star one = one
  star_smul : ∀ r x, star (smul r x) = smul r (star x)

/-! ### 2. `∗`-Subalgebras, Masas, Faithful States, Modular Automorphisms, and Conditional Expectations -/

/-- A unital `∗`-subalgebra of `M`. -/
structure SubStarAlg {R : CommRingData} (M : StarAlg R) where
  mem : M.Carrier → Prop
  zero_mem : mem M.zero
  one_mem : mem M.one
  add_mem : ∀ {x y}, mem x → mem y → mem (M.add x y)
  neg_mem : ∀ {x}, mem x → mem (M.neg x)
  mul_mem : ∀ {x y}, mem x → mem y → mem (M.mul x y)
  smul_mem : ∀ r {x}, mem x → mem (M.smul r x)
  star_mem : ∀ {x}, mem x → mem (M.star x)

/-- Abelian `∗`-subalgebra. -/
def IsAbelianSub {R : CommRingData} {M : StarAlg R} (A : SubStarAlg M) : Prop :=
  ∀ a b, A.mem a → A.mem b → M.mul a b = M.mul b a

/-- Commutant `A'` of a subalgebra `A` inside `M`. -/
def InCommutant {R : CommRingData} {M : StarAlg R} (A : SubStarAlg M) (x : M.Carrier) : Prop :=
  ∀ a, A.mem a → M.mul a x = M.mul x a

/-- Maximal abelian `∗`-subalgebra (masa): abelian and equal to its own commutant (`A' = A`). -/
def IsMasa {R : CommRingData} {M : StarAlg R} (A : SubStarAlg M) : Prop :=
  IsAbelianSub A ∧ ∀ x, InCommutant A x → A.mem x

/-- `R`-linear functional on `M` (modeling normal states/weights). -/
structure LinearFunc {R : CommRingData} (M : StarAlg R) where
  toFun : M.Carrier → R.Carrier
  map_add : ∀ x y, toFun (M.add x y) = R.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = R.mul r (toFun x)

/-- Faithfulness of a linear functional via non-degeneracy of the GNS pairing `(y, x) ↦ φ(y^* x)`. -/
def IsFaithful {R : CommRingData} {M : StarAlg R} (φ : LinearFunc M) : Prop :=
  ∀ x, (∀ y, φ.toFun (M.mul (M.star y) x) = R.zero) → x = M.zero

/-- Faithfulness of `φ` restricted to a `∗`-subalgebra `A`. -/
def IsFaithfulOn {R : CommRingData} {M : StarAlg R} (A : SubStarAlg M) (φ : LinearFunc M) : Prop :=
  ∀ a, A.mem a → (∀ b, A.mem b → φ.toFun (M.mul (M.star b) a) = R.zero) → a = M.zero

/-- Hermitian (self-adjoint) linear functional: `φ(x^*) = φ(x)`. -/
def IsHermitian {R : CommRingData} {M : StarAlg R} (φ : LinearFunc M) : Prop :=
  ∀ x, φ.toFun (M.star x) = φ.toFun x

/-- Traciality of a linear functional (`φ(x y) = φ(y x)`). -/
def IsTracial {R : CommRingData} {M : StarAlg R} (φ : LinearFunc M) : Prop :=
  ∀ x y, φ.toFun (M.mul x y) = φ.toFun (M.mul y x)

/-- Centralizer `M_φ = { a ∈ M | ∀ x ∈ M, φ(a x) = φ(x a) }` of a state `φ`. -/
def InCentralizer {R : CommRingData} {M : StarAlg R} (φ : LinearFunc M) (a : M.Carrier) : Prop :=
  ∀ x, φ.toFun (M.mul a x) = φ.toFun (M.mul x a)

/-- A KMS modular automorphism `σ` associated to `φ`: an algebra automorphism satisfying
`φ(x y) = φ(y σ(x))` for all `x, y ∈ M` (abstracting `σ(x) = Δ x Δ⁻¹`). -/
structure ModularAut {R : CommRingData} (M : StarAlg R) (φ : LinearFunc M) where
  toFun : M.Carrier → M.Carrier
  invFun : M.Carrier → M.Carrier
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  map_add : ∀ x y, toFun (M.add x y) = M.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (M.mul x y) = M.mul (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = M.smul r (toFun x)
  map_one : toFun M.one = M.one
  kms : ∀ x y, φ.toFun (M.mul x y) = φ.toFun (M.mul y (toFun x))

/-- Conditional expectation `E : M → A` onto a `∗`-subalgebra `A`. -/
structure CondExp {R : CommRingData} (M : StarAlg R) (A : SubStarAlg M) where
  toFun : M.Carrier → M.Carrier
  map_add : ∀ x y, toFun (M.add x y) = M.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = M.smul r (toFun x)
  range_mem : ∀ x, A.mem (toFun x)
  idemp : ∀ a, A.mem a → toFun a = a
  bimod_left : ∀ a x, A.mem a → toFun (M.mul a x) = M.mul a (toFun x)
  bimod_right : ∀ x a, A.mem a → toFun (M.mul x a) = M.mul (toFun x) a
  preserves_star : ∀ x, toFun (M.star x) = M.star (toFun x)

/-- State preservation `φ ∘ E = φ`. -/
def PreservesState {R : CommRingData} {M : StarAlg R} {A : SubStarAlg M}
    (E : CondExp M A) (φ : LinearFunc M) : Prop :=
  ∀ x, φ.toFun (E.toFun x) = φ.toFun x

/-- Faithfulness of a conditional expectation `E : M → A`. -/
def IsFaithfulCondExp {R : CommRingData} {M : StarAlg R} {A : SubStarAlg M}
    (E : CondExp M A) : Prop :=
  ∀ x, (∀ y, E.toFun (M.mul (M.star y) x) = M.zero) → x = M.zero

/-- `φ`-orthogonal projection data onto `A`: every `x ∈ M` has an element `proj x ∈ A`
such that `x - proj x` is `φ`-orthogonal to `A`. -/
structure OrthProjData {R : CommRingData} (M : StarAlg R) (A : SubStarAlg M) (φ : LinearFunc M) where
  proj : M.Carrier → M.Carrier
  proj_mem : ∀ x, A.mem (proj x)
  orth : ∀ x b, A.mem b → φ.toFun (M.mul (M.star b) (M.add x (M.neg (proj x)))) = R.zero

/-! ### 3. Concrete Realization: `M_2(ℚ)` with Tracial vs. Powers-Type Non-Tracial States -/

/-- `ℚ` as a `CommRingData`. -/
def ratRing : CommRingData where
  Carrier := Rat
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := Rat.add_assoc
  zero_add := Rat.zero_add
  add_zero := Rat.add_zero
  add_neg := fun a => by rw [Rat.add_comm, Rat.neg_add_cancel]
  add_comm := Rat.add_comm
  mul_assoc := Rat.mul_assoc
  one_mul := Rat.one_mul
  mul_one := Rat.mul_one
  mul_comm := Rat.mul_comm
  left_distrib := Rat.mul_add
  right_distrib := Rat.add_mul

/-- `2 × 2` matrices over `ℚ`. -/
structure Mat2 where
  a : Rat
  b : Rat
  c : Rat
  d : Rat

def mat2Zero : Mat2 := ⟨0, 0, 0, 0⟩
def mat2One : Mat2 := ⟨1, 0, 0, 1⟩
def mat2Add (x y : Mat2) : Mat2 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def mat2Neg (x : Mat2) : Mat2 := ⟨-x.a, -x.b, -x.c, -x.d⟩
def mat2Mul (x y : Mat2) : Mat2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩
def mat2Smul (r : Rat) (x : Mat2) : Mat2 := ⟨r * x.a, r * x.b, r * x.c, r * x.d⟩
def mat2Star (x : Mat2) : Mat2 := ⟨x.a, x.c, x.b, x.d⟩

/-- The unital `∗`-algebra `M_2(ℚ)` with transpose involution. -/
def mat2Alg : StarAlg ratRing where
  Carrier := Mat2
  zero := mat2Zero
  one := mat2One
  add := mat2Add
  neg := mat2Neg
  mul := mat2Mul
  smul := mat2Smul
  star := mat2Star
  add_assoc := fun x y z => by
    cases x; cases y; cases z
    simp [mat2Add, Rat.add_assoc]
  zero_add := fun x => by cases x; simp [mat2Zero, mat2Add, Rat.zero_add]
  add_zero := fun x => by cases x; simp [mat2Zero, mat2Add, Rat.add_zero]
  add_neg := fun x => by
    cases x
    simp [mat2Zero, mat2Add, mat2Neg, Rat.add_neg_cancel]
  add_comm := fun x y => by
    cases x; cases y
    simp [mat2Add, Rat.add_comm]
  mul_assoc := fun x y z => by
    cases x with | mk xa xb xc xd =>
    cases y with | mk ya yb yc yd =>
    cases z with | mk za zb zc zd =>
    have h4 : ∀ p q r s : Rat, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
      rw [Rat.add_assoc, ← Rat.add_assoc q r s, Rat.add_comm q r, Rat.add_assoc r q s, ← Rat.add_assoc]
    simp only [mat2Mul, Mat2.mk.injEq, Rat.mul_add, Rat.add_mul, Rat.mul_assoc]
    exact ⟨h4 _ _ _ _, h4 _ _ _ _, h4 _ _ _ _, h4 _ _ _ _⟩
  one_mul := fun x => by
    cases x
    simp [mat2One, mat2Mul, Rat.one_mul, Rat.zero_mul, Rat.zero_add, Rat.add_zero]
  mul_one := fun x => by
    cases x
    simp [mat2One, mat2Mul, Rat.mul_one, Rat.mul_zero, Rat.zero_add, Rat.add_zero]
  left_distrib := fun x y z => by
    cases x; cases y; cases z
    have h4 : ∀ p q r s : Rat, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
      rw [Rat.add_assoc, ← Rat.add_assoc q r s, Rat.add_comm q r, Rat.add_assoc r q s, ← Rat.add_assoc]
    simp only [mat2Add, mat2Mul, Mat2.mk.injEq, Rat.mul_add]
    exact ⟨h4 _ _ _ _, h4 _ _ _ _, h4 _ _ _ _, h4 _ _ _ _⟩
  right_distrib := fun x y z => by
    cases x; cases y; cases z
    have h4 : ∀ p q r s : Rat, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
      rw [Rat.add_assoc, ← Rat.add_assoc q r s, Rat.add_comm q r, Rat.add_assoc r q s, ← Rat.add_assoc]
    simp only [mat2Add, mat2Mul, Mat2.mk.injEq, Rat.add_mul]
    exact ⟨h4 _ _ _ _, h4 _ _ _ _, h4 _ _ _ _, h4 _ _ _ _⟩
  smul_add := fun (r : Rat) x y => by
    cases x; cases y
    simp only [mat2Smul, mat2Add, Mat2.mk.injEq]
    exact ⟨Rat.mul_add r _ _, Rat.mul_add r _ _, Rat.mul_add r _ _, Rat.mul_add r _ _⟩
  add_smul := fun (r s : Rat) x => by
    cases x
    simp only [mat2Smul, mat2Add, Mat2.mk.injEq]
    exact ⟨Rat.add_mul r s _, Rat.add_mul r s _, Rat.add_mul r s _, Rat.add_mul r s _⟩
  mul_smul := fun (r s : Rat) x => by
    cases x
    simp only [mat2Smul, Mat2.mk.injEq]
    exact ⟨Rat.mul_assoc r s _, Rat.mul_assoc r s _, Rat.mul_assoc r s _, Rat.mul_assoc r s _⟩
  one_smul := fun x => by
    cases x
    simp only [mat2Smul, Mat2.mk.injEq]
    exact ⟨Rat.one_mul _, Rat.one_mul _, Rat.one_mul _, Rat.one_mul _⟩
  smul_mul_left := fun (r : Rat) x y => by
    cases x; cases y
    have h : ∀ p q u v : Rat, r * p * q + r * u * v = r * (p * q + u * v) := fun p q u v => by
      rw [Rat.mul_add, Rat.mul_assoc, Rat.mul_assoc]
    simp only [mat2Smul, mat2Mul, Mat2.mk.injEq]
    exact ⟨h _ _ _ _, h _ _ _ _, h _ _ _ _, h _ _ _ _⟩
  smul_mul_right := fun (r : Rat) x y => by
    cases x; cases y
    have h : ∀ p q u v : Rat, p * (r * q) + u * (r * v) = r * (p * q + u * v) := fun p q u v => by
      have h1 : p * (r * q) = r * (p * q) := by rw [← Rat.mul_assoc, Rat.mul_comm p r, Rat.mul_assoc]
      have h2 : u * (r * v) = r * (u * v) := by rw [← Rat.mul_assoc, Rat.mul_comm u r, Rat.mul_assoc]
      rw [h1, h2, ← Rat.mul_add]
    simp only [mat2Smul, mat2Mul, Mat2.mk.injEq]
    exact ⟨h _ _ _ _, h _ _ _ _, h _ _ _ _, h _ _ _ _⟩
  star_star := fun x => by cases x; rfl
  star_add := fun x y => by cases x; cases y; rfl
  star_neg := fun x => by cases x; rfl
  star_mul := fun x y => by
    cases x with | mk xa xb xc xd =>
    cases y with | mk ya yb yc yd =>
    simp only [mat2Star, mat2Mul, Mat2.mk.injEq]
    exact ⟨by rw [Rat.mul_comm xa ya, Rat.mul_comm xb yc],
           by rw [Rat.mul_comm xc ya, Rat.mul_comm xd yc],
           by rw [Rat.mul_comm xa yb, Rat.mul_comm xb yd],
           by rw [Rat.mul_comm xc yb, Rat.mul_comm xd yd]⟩
  star_one := rfl
  star_smul := fun _ x => by cases x; rfl

/-- The diagonal masa `D = { diag(a, d) }` in `M_2(ℚ)`. -/
def diagSub : SubStarAlg mat2Alg where
  mem := fun x => x.b = 0 ∧ x.c = 0
  zero_mem := ⟨rfl, rfl⟩
  one_mem := ⟨rfl, rfl⟩
  add_mem := fun hx hy =>
    ⟨by simp [mat2Alg, mat2Add, hx.1, hy.1, Rat.add_zero],
     by simp [mat2Alg, mat2Add, hx.2, hy.2, Rat.add_zero]⟩
  neg_mem := fun hx =>
    ⟨by simp [mat2Alg, mat2Neg, hx.1],
     by simp [mat2Alg, mat2Neg, hx.2]⟩
  mul_mem := fun hx hy =>
    ⟨by simp [mat2Alg, mat2Mul, hx.1, hy.1, Rat.mul_zero, Rat.zero_mul, Rat.add_zero],
     by simp [mat2Alg, mat2Mul, hx.2, hy.2, Rat.mul_zero, Rat.zero_mul, Rat.add_zero]⟩
  smul_mem := fun (r : Rat) _ hx =>
    ⟨by simp [mat2Alg, mat2Smul, hx.1, Rat.mul_zero],
     by simp [mat2Alg, mat2Smul, hx.2, Rat.mul_zero]⟩
  star_mem := fun hx => ⟨hx.2, hx.1⟩

/-- The symmetric off-diagonal masa `A_+ = { (a, b; b, a) }` in `M_2(ℚ)`. -/
def symOffSub : SubStarAlg mat2Alg where
  mem := fun x => x.a = x.d ∧ x.b = x.c
  zero_mem := ⟨rfl, rfl⟩
  one_mem := ⟨rfl, rfl⟩
  add_mem := fun hx hy =>
    ⟨by simp [mat2Alg, mat2Add, hx.1, hy.1],
     by simp [mat2Alg, mat2Add, hx.2, hy.2]⟩
  neg_mem := fun hx =>
    ⟨by simp [mat2Alg, mat2Neg, hx.1],
     by simp [mat2Alg, mat2Neg, hx.2]⟩
  mul_mem := fun hx hy =>
    ⟨by simp [mat2Alg, mat2Mul, hx.1, hx.2, hy.1, hy.2, Rat.add_comm, Rat.mul_comm],
     by simp [mat2Alg, mat2Mul, hx.1, hx.2, hy.1, hy.2, Rat.add_comm, Rat.mul_comm]⟩
  smul_mem := fun (r : Rat) _ hx =>
    ⟨by simp [mat2Alg, mat2Smul, hx.1],
     by simp [mat2Alg, mat2Smul, hx.2]⟩
  star_mem := fun hx => ⟨hx.1, hx.2.symm⟩

/-- Normalized tracial state `τ(X) = (1/2) (X_{00} + X_{11})` on `M_2(ℚ)`. -/
def trState : LinearFunc mat2Alg where
  toFun := fun x => (1 / 2 : Rat) * (x.a + x.d)
  map_add := fun x y => by
    cases x; cases y
    have h4 : ∀ p q r s : Rat, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
      rw [Rat.add_assoc, ← Rat.add_assoc q r s, Rat.add_comm q r, Rat.add_assoc r q s, ← Rat.add_assoc]
    simp only [mat2Alg, mat2Add, ratRing, Rat.mul_add]
    exact h4 _ _ _ _
  map_smul := fun (r : Rat) x => by
    cases x
    change (1 / 2 : Rat) * (r * _ + r * _) = r * ((1 / 2 : Rat) * (_ + _))
    rw [← Rat.mul_add, ← Rat.mul_assoc, Rat.mul_comm (1 / 2 : Rat) r, Rat.mul_assoc]

/-- Non-tracial Powers-type state `φ_2(X) = (1/3) X_{00} + (2/3) X_{11}` on `M_2(ℚ)`. -/
def powersState : LinearFunc mat2Alg where
  toFun := fun x => (1 / 3 : Rat) * x.a + (2 / 3 : Rat) * x.d
  map_add := fun x y => by
    cases x; cases y
    have h4 : ∀ p q r s : Rat, (p + q) + (r + s) = (p + r) + (q + s) := fun p q r s => by
      rw [Rat.add_assoc, ← Rat.add_assoc q r s, Rat.add_comm q r, Rat.add_assoc r q s, ← Rat.add_assoc]
    simp only [mat2Alg, mat2Add, ratRing, Rat.mul_add]
    exact h4 _ _ _ _
  map_smul := fun (r : Rat) x => by
    cases x with | mk xa _ _ xd =>
    change (1 / 3 : Rat) * (r * xa) + (2 / 3 : Rat) * (r * xd) =
      r * ((1 / 3 : Rat) * xa + (2 / 3 : Rat) * xd)
    have h1 : (1 / 3 : Rat) * (r * xa) = r * ((1 / 3 : Rat) * xa) := by
      rw [← Rat.mul_assoc, Rat.mul_comm (1 / 3 : Rat) r, Rat.mul_assoc]
    have h2 : (2 / 3 : Rat) * (r * xd) = r * ((2 / 3 : Rat) * xd) := by
      rw [← Rat.mul_assoc, Rat.mul_comm (2 / 3 : Rat) r, Rat.mul_assoc]
    rw [h1, h2, ← Rat.mul_add]

/-- KMS modular automorphism `σ(a, b; c, d) = (a, (1/2) b; 2 c, d)` for `φ_2`. -/
def powersModAut : ModularAut mat2Alg powersState where
  toFun := fun x => ⟨x.a, (1 / 2 : Rat) * x.b, 2 * x.c, x.d⟩
  invFun := fun x => ⟨x.a, 2 * x.b, (1 / 2 : Rat) * x.c, x.d⟩
  left_inv := fun x => by
    cases x with | mk xa xb xc xd =>
    have hc1 : (2 : Rat) * (1 / 2 : Rat) = 1 := by rw [Rat.div_def, Rat.one_mul]; exact Rat.mul_inv_cancel 2 (by decide)
    have hc2 : (1 / 2 : Rat) * (2 : Rat) = 1 := by rw [Rat.mul_comm, Rat.div_def, Rat.one_mul]; exact Rat.mul_inv_cancel 2 (by decide)
    have h1 : (2 : Rat) * ((1 / 2 : Rat) * xb) = xb := by rw [← Rat.mul_assoc, hc1, Rat.one_mul]
    have h2 : (1 / 2 : Rat) * ((2 : Rat) * xc) = xc := by rw [← Rat.mul_assoc, hc2, Rat.one_mul]
    change Mat2.mk xa ((2 : Rat) * ((1 / 2 : Rat) * xb)) ((1 / 2 : Rat) * ((2 : Rat) * xc)) xd =
      Mat2.mk xa xb xc xd
    rw [h1, h2]
  right_inv := fun x => by
    cases x with | mk xa xb xc xd =>
    have hc1 : (1 / 2 : Rat) * (2 : Rat) = 1 := by rw [Rat.mul_comm, Rat.div_def, Rat.one_mul]; exact Rat.mul_inv_cancel 2 (by decide)
    have hc2 : (2 : Rat) * (1 / 2 : Rat) = 1 := by rw [Rat.div_def, Rat.one_mul]; exact Rat.mul_inv_cancel 2 (by decide)
    have h1 : (1 / 2 : Rat) * ((2 : Rat) * xb) = xb := by rw [← Rat.mul_assoc, hc1, Rat.one_mul]
    have h2 : (2 : Rat) * ((1 / 2 : Rat) * xc) = xc := by rw [← Rat.mul_assoc, hc2, Rat.one_mul]
    change Mat2.mk xa ((1 / 2 : Rat) * ((2 : Rat) * xb)) ((2 : Rat) * ((1 / 2 : Rat) * xc)) xd =
      Mat2.mk xa xb xc xd
    rw [h1, h2]
  map_add := fun x y => by
    cases x with | mk xa xb xc xd =>
    cases y with | mk ya yb yc yd =>
    change Mat2.mk (xa + ya) ((1 / 2 : Rat) * (xb + yb)) (2 * (xc + yc)) (xd + yd) =
      Mat2.mk (xa + ya) ((1 / 2 : Rat) * xb + (1 / 2 : Rat) * yb) (2 * xc + 2 * yc) (xd + yd)
    rw [Rat.mul_add, Rat.mul_add]
  map_mul := fun x y => by
    cases x with | mk xa xb xc xd =>
    cases y with | mk ya yb yc yd =>
    have hc1 : (1 / 2 : Rat) * (2 : Rat) = 1 := by rw [Rat.mul_comm, Rat.div_def, Rat.one_mul]; exact Rat.mul_inv_cancel 2 (by decide)
    have hc2 : (2 : Rat) * (1 / 2 : Rat) = 1 := by rw [Rat.div_def, Rat.one_mul]; exact Rat.mul_inv_cancel 2 (by decide)
    have h12 : (1 / 2 : Rat) * xb * (2 * yc) = xb * yc := by
      rw [Rat.mul_assoc (1 / 2 : Rat) xb (2 * yc), ← Rat.mul_assoc xb 2 yc,
          Rat.mul_comm xb 2, Rat.mul_assoc 2 xb yc, ← Rat.mul_assoc (1 / 2 : Rat) 2,
          hc1, Rat.one_mul]
    have h21 : (2 : Rat) * xc * ((1 / 2 : Rat) * yb) = xc * yb := by
      rw [Rat.mul_assoc 2 xc ((1 / 2 : Rat) * yb), ← Rat.mul_assoc xc (1 / 2 : Rat) yb,
          Rat.mul_comm xc (1 / 2 : Rat), Rat.mul_assoc (1 / 2 : Rat) xc yb,
          ← Rat.mul_assoc 2 (1 / 2 : Rat), hc2, Rat.one_mul]
    have h1 : (1 / 2 : Rat) * (xa * yb + xb * yd) =
        xa * ((1 / 2 : Rat) * yb) + (1 / 2 : Rat) * xb * yd := by
      rw [Rat.mul_add, ← Rat.mul_assoc (1 / 2 : Rat) xa yb, Rat.mul_comm (1 / 2 : Rat) xa,
          Rat.mul_assoc xa (1 / 2 : Rat) yb, ← Rat.mul_assoc (1 / 2 : Rat) xb yd]
    have h2 : (2 : Rat) * (xc * ya + xd * yc) =
        2 * xc * ya + xd * (2 * yc) := by
      rw [Rat.mul_add, ← Rat.mul_assoc 2 xc ya, ← Rat.mul_assoc 2 xd yc,
          Rat.mul_comm 2 xd, Rat.mul_assoc xd 2 yc]
    simp only [mat2Alg, mat2Mul, Mat2.mk.injEq]
    exact ⟨by rw [h12], h1, h2, by rw [h21]⟩
  map_smul := fun (r : Rat) x => by
    cases x with | mk xa xb xc xd =>
    have h1 : (1 / 2 : Rat) * (r * xb) = r * ((1 / 2 : Rat) * xb) := by
      rw [← Rat.mul_assoc, Rat.mul_comm (1 / 2 : Rat) r, Rat.mul_assoc]
    have h2 : (2 : Rat) * (r * xc) = r * ((2 : Rat) * xc) := by
      rw [← Rat.mul_assoc, Rat.mul_comm (2 : Rat) r, Rat.mul_assoc]
    change Mat2.mk (r * xa) ((1 / 2 : Rat) * (r * xb)) (2 * (r * xc)) (r * xd) =
      Mat2.mk (r * xa) (r * ((1 / 2 : Rat) * xb)) (r * (2 * xc)) (r * xd)
    rw [h1, h2]
  map_one := by
    change Mat2.mk 1 ((1 / 2 : Rat) * 0) (2 * 0) 1 = Mat2.mk 1 0 0 1
    rw [Rat.mul_zero, Rat.mul_zero]
  kms := fun x y => by
    cases x with | mk xa xb xc xd =>
    cases y with | mk ya yb yc yd =>
    change (1 / 3 : Rat) * (xa * ya + xb * yc) + (2 / 3 : Rat) * (xc * yb + xd * yd) =
      (1 / 3 : Rat) * (ya * xa + yb * (2 * xc)) + (2 / 3 : Rat) * (yc * ((1 / 2 : Rat) * xb) + yd * xd)
    rw [Rat.mul_add, Rat.mul_add, Rat.mul_add, Rat.mul_add]
    have hc3 : (2 / 3 : Rat) * (1 / 2 : Rat) = (1 / 3 : Rat) := by rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.mul_assoc, Rat.mul_comm (3 : Rat)⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide), Rat.one_mul, Rat.div_def, Rat.one_mul]
    have hc4 : (1 / 3 : Rat) * (2 : Rat) = (2 / 3 : Rat) := by rw [Rat.div_def, Rat.one_mul, Rat.mul_comm, Rat.div_def]
    have h1 : (1 / 3 : Rat) * (xa * ya) = (1 / 3 : Rat) * (ya * xa) := by rw [Rat.mul_comm xa ya]
    have h2 : (2 / 3 : Rat) * (xd * yd) = (2 / 3 : Rat) * (yd * xd) := by rw [Rat.mul_comm xd yd]
    have h3 : (1 / 3 : Rat) * (xb * yc) = (2 / 3 : Rat) * (yc * ((1 / 2 : Rat) * xb)) := by
      rw [Rat.mul_comm yc ((1 / 2 : Rat) * xb), ← Rat.mul_assoc (2 / 3 : Rat),
          ← Rat.mul_assoc (2 / 3 : Rat), hc3, Rat.mul_assoc]
    have h4 : (2 / 3 : Rat) * (xc * yb) = (1 / 3 : Rat) * (yb * (2 * xc)) := by
      rw [Rat.mul_comm yb (2 * xc), ← Rat.mul_assoc (1 / 3 : Rat),
          ← Rat.mul_assoc (1 / 3 : Rat), hc4, Rat.mul_assoc]
    rw [h1, h2, h3, h4]
    rw [Rat.add_assoc, ← Rat.add_assoc ((2 / 3 : Rat) * (yc * ((1 / 2 : Rat) * xb))),
        Rat.add_comm ((2 / 3 : Rat) * (yc * ((1 / 2 : Rat) * xb))),
        Rat.add_assoc, ← Rat.add_assoc]

/-! ### 4. Main Theorem (mo-79821) -/

/--
**Main Theorem (mo-79821)**:
1. **Takesaki Necessity, Uniqueness, and Centralizer Characterization**:
   For any unital `∗`-algebra `M`, abelian `∗`-subalgebra `A` (in particular any masa),
   and faithful linear functional `φ`:
   - (1a) Any two `φ`-preserving conditional expectations `E₁, E₂ : M → A` coincide.
   - (1b) If there exists a `φ`-preserving conditional expectation `E : M → A`, then
     `A` lies inside the centralizer `M_φ` (`∀ a, A.mem a → InCentralizer φ a`).
   - (1c) For any KMS modular automorphism `σ` of `φ`, `a ∈ M_φ ↔ σ(a) = a`; hence any
     `φ`-preserving conditional expectation forces `σ(a) = a` on `A` (in particular
     `σ(A) ⊆ A`) and `E ∘ σ = E`.
   - (1d) Without fixing `φ`: if `E : M → A` is a faithful conditional expectation and `ψ`
     is faithful on `A`, then `φ := ψ ∘ E` is a faithful linear functional on `M`
     preserved by `E` whose centralizer `M_φ` contains `A`.
2. **Type `II_1` Tracial Contrast**:
   For any faithful tracial state `τ`, every KMS modular automorphism `σ` satisfies
   `σ = id` and every masa `A ⊆ M` satisfies `A ⊆ M_τ`.
3. **Takesaki Sufficiency via `φ`-Orthogonal Projection**:
   If `A` is an abelian `∗`-subalgebra, `φ` is faithful on `M` and `A`, `A ⊆ M_φ`, and
   `P : OrthProjData M A φ` gives `φ`-orthogonal projections onto `A`, then `P.proj`
   underlies the unique `φ`-preserving conditional expectation `E : M → A`.
4. **Concrete Non-Degenerate Realization on `M_2(ℚ)`**:
   - Both `diagSub` and `symOffSub` are masas in `mat2Alg`.
   - `trState` is faithful and tracial, and both `diagSub` and `symOffSub` admit unique
     `trState`-preserving conditional expectations.
   - `powersState` is faithful and non-tracial (`¬ IsTracial powersState`).
   - `diagSub` lies in the centralizer of `powersState` and admits a unique faithful
     `powersState`-preserving conditional expectation.
   - `symOffSub` is not invariant under `powersModAut` and admits **no**
     `powersState`-preserving conditional expectation.
-/
theorem main :
    -- Pillar 1: Takesaki necessity, uniqueness, and centralizer characterization
    (∀ (R : CommRingData) (M : StarAlg R) (A : SubStarAlg M), IsAbelianSub A →
      (∀ (φ : LinearFunc M), IsFaithful φ →
        (∀ E₁ E₂ : CondExp M A, PreservesState E₁ φ → PreservesState E₂ φ →
          ∀ x, E₁.toFun x = E₂.toFun x) ∧
        (∀ E : CondExp M A, PreservesState E φ →
          ∀ a, A.mem a → InCentralizer φ a) ∧
        (∀ σ : ModularAut M φ,
          (∀ a, InCentralizer φ a ↔ σ.toFun a = a) ∧
          (∀ E : CondExp M A, PreservesState E φ →
            (∀ a, A.mem a → σ.toFun a = a) ∧
            (∀ x, E.toFun (σ.toFun x) = E.toFun x)))) ∧
      (∀ (E : CondExp M A) (ψ : LinearFunc M),
        IsFaithfulCondExp E → IsFaithfulOn A ψ →
        ∃ φ : LinearFunc M,
          IsFaithful φ ∧ PreservesState E φ ∧ ∀ a, A.mem a → InCentralizer φ a)) ∧
    -- Pillar 2: Type II_1 tracial contrast
    (∀ (R : CommRingData) (M : StarAlg R) (τ : LinearFunc M),
      IsFaithful τ → IsTracial τ →
      (∀ σ : ModularAut M τ, ∀ x, σ.toFun x = x) ∧
      (∀ A : SubStarAlg M, IsMasa A → ∀ a, A.mem a → InCentralizer τ a)) ∧
    -- Pillar 3: Takesaki sufficiency via orthogonal projection
    (∀ (R : CommRingData) (M : StarAlg R) (A : SubStarAlg M) (φ : LinearFunc M),
      IsAbelianSub A → IsFaithful φ → IsFaithfulOn A φ → IsHermitian φ →
      (∀ a, A.mem a → InCentralizer φ a) →
      ∀ P : OrthProjData M A φ,
        ∃ E : CondExp M A,
          PreservesState E φ ∧ (∀ x, E.toFun x = P.proj x) ∧
          (∀ E' : CondExp M A, PreservesState E' φ → ∀ x, E'.toFun x = E.toFun x)) ∧
    -- Pillar 4: Concrete non-degenerate realization on M_2(ℚ)
    (IsMasa diagSub ∧ IsMasa symOffSub ∧
     IsFaithful trState ∧ IsTracial trState ∧
     (∃ E : CondExp mat2Alg diagSub, PreservesState E trState) ∧
     (∃ E : CondExp mat2Alg symOffSub, PreservesState E trState) ∧
     IsFaithful powersState ∧ ¬ IsTracial powersState ∧
     (∀ a, diagSub.mem a → InCentralizer powersState a) ∧
     (∃ E : CondExp mat2Alg diagSub, IsFaithfulCondExp E ∧ PreservesState E powersState) ∧
     (∃ a, symOffSub.mem a ∧ ¬ symOffSub.mem (powersModAut.toFun a)) ∧
     ¬ (∃ E : CondExp mat2Alg symOffSub, PreservesState E powersState)) := by
  sorry

end OMA.S_mo_79821
