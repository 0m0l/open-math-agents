import Mathlib.Algebra.Group.Defs

/-!
# Fundamental Theorem of Toric Geometry: Fans, Saturation, and GL(n, ℤ)-Equivalence (mo-259352)

We formalize from first principles the core algebraic-combinatorial content of the
fundamental theorem of toric geometry across all dimensions `n` (specializing to `n = 2`
and `n = 1` for concrete examples):

1. **Normality / Saturation Obstruction (Question 1)**:
   For any rational polyhedral cone `σ` in the cocharacter lattice `N = ℤ^n`, its dual
   character monoid `S_σ = σ^∨ ∩ M` (`M = ℤ^n`) is always a saturated submonoid of `ℤ^n`
   (`0 ∈ S_σ`, closed under addition, and `d • m ∈ S_σ` with `d > 0` implies `m ∈ S_σ`).
   In contrast, the cuspidal cubic `Spec k[t^2, t^3]` has character monoid
   `S_cusp = {m ∈ ℤ | m = 0 ∨ 2 ≤ m}`, which is a submonoid generating `ℤ` (hence gives
   a non-normal toric curve with dense `𝔾_m`-orbit) but is not saturated and cannot arise
   as `σ^∨ ∩ ℤ` for any rational cone `σ`. Thus only normal separated toric varieties come
   from fans.

2. **Exact `GL(n, ℤ)`-Duality & Fan Equivalence in All Dimensions (Questions 2 & 3)**:
   Modeling `GL(n, ℤ)` via invertible integer matrices `(A, B)` with `A B = I_n = B A`
   and the canonical pairing `⟨m, v⟩ = ∑_i m_i v_i`, we establish the exact equivalence
   between:
   * `FanEquivGL n F₁ F₂`: there exists `A ∈ GL(n, ℤ)` mapping the fan `F₁` bijectively
     onto `F₂` (up to cone equality via dual monoids), and
   * `ToricIsoData n F₁ F₂`: there exists a character-lattice automorphism `B ∈ GL(n, ℤ)`
     (inducing a torus isomorphism `T₁ ≅ T₂`) that identifies the affine toric chart
     monoids `{S_σ}` of `F₁` and `F₂`.
   Moreover, `FanEquivGL n` is an equivalence relation on fans in `ℤ^n`.

3. **Concrete 2-Dimensional Toric Surfaces**:
   For the standard fans of `ℙ²` (3 maximal cones) and `ℙ¹ × ℙ¹` (4 maximal cones) in `ℤ²`,
   applying a unimodular shear in `GL(2, ℤ)` preserves toric isomorphism, while `ℙ²` and
   `ℙ¹ × ℙ¹` are provably non-isomorphic (`¬ FanEquivGL 2 fanP2 fanP1xP1`).
-/

namespace OMA.S_mo_259352

/-- Recursive integer sum over `Fin n`. -/
def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumFin k (fun i => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩

/-- Lattice vector in `ℤ^n` (used for both cocharacter lattice `N` and character lattice `M`). -/
abbrev LatticeVec (n : Nat) := Fin n → Int

/-- Canonical bilinear pairing `⟨m, v⟩ = ∑_{i} m_i v_i` between `M = ℤ^n` and `N = ℤ^n`. -/
def pairing (n : Nat) (m v : LatticeVec n) : Int :=
  sumFin n (fun i => m i * v i)

/-- Integer `n × n` matrix. -/
abbrev IntMat (n : Nat) := Fin n → Fin n → Int

/-- The `n × n` identity matrix. -/
def idMat (n : Nat) : IntMat n :=
  fun i j => if i = j then 1 else 0

/-- Matrix-vector multiplication `A v`. -/
def matVec {n : Nat} (A : IntMat n) (v : LatticeVec n) : LatticeVec n :=
  fun i => sumFin n (fun j => A i j * v j)

/-- Matrix multiplication `A * B`. -/
def matMul {n : Nat} (A B : IntMat n) : IntMat n :=
  fun i k => sumFin n (fun j => A i j * B j k)

/-- An element of `GL(n, ℤ)`: an integer matrix `mat` with an explicit two-sided
integer matrix inverse `inv`. -/
structure GLnZ (n : Nat) where
  mat : IntMat n
  inv : IntMat n
  mul_inv : matMul mat inv = idMat n
  inv_mul : matMul inv mat = idMat n

/-- A rational polyhedral cone in `N = ℤ^n`, specified by a finite list of lattice rays. -/
structure RationalCone (n : Nat) where
  rays : List (LatticeVec n)

/-- Membership in the dual-cone character monoid `S_σ = σ^∨ ∩ ℤ^n`. -/
def InDualMonoid (n : Nat) (σ : RationalCone n) (m : LatticeVec n) : Prop :=
  ∀ v ∈ σ.rays, 0 ≤ pairing n m v

/-- Two rational cones define the same affine normal toric variety iff they have the
same dual-cone monoid `σ₁^∨ ∩ ℤ^n = σ₂^∨ ∩ ℤ^n`. -/
def SameCone (n : Nat) (σ₁ σ₂ : RationalCone n) : Prop :=
  ∀ m : LatticeVec n, InDualMonoid n σ₁ m ↔ InDualMonoid n σ₂ m

/-- Image of a rational cone `σ` under `A ∈ GL(n, ℤ)`. -/
def mapCone {n : Nat} (A : GLnZ n) (σ : RationalCone n) : RationalCone n where
  rays := σ.rays.map (matVec A.mat)

/-- A fan in `N = ℤ^n`, represented by its finite list of rational polyhedral cones. -/
abbrev Fan (n : Nat) := List (RationalCone n)

/-- Two fans `F₁, F₂` in `ℤ^n` are `GL(n, ℤ)`-equivalent iff some `A ∈ GL(n, ℤ)` maps
the cones of `F₁` onto those of `F₂` (up to `SameCone`). -/
def FanEquivGL (n : Nat) (F₁ F₂ : Fan n) : Prop :=
  ∃ A : GLnZ n,
    (∀ σ₁ ∈ F₁, ∃ σ₂ ∈ F₂, SameCone n (mapCone A σ₁) σ₂) ∧
    (∀ σ₂ ∈ F₂, ∃ σ₁ ∈ F₁, SameCone n (mapCone A σ₁) σ₂)

/-- Equivariant toric isomorphism data between the normal toric varieties of `F₁` and `F₂`:
a character-lattice automorphism `B ∈ GL(n, ℤ)` (inducing an isomorphism of dense tori
`T₁ ≅ T₂`) identifying the affine chart monoids `S_σ` of `F₁` and `F₂`. -/
def ToricIsoData (n : Nat) (F₁ F₂ : Fan n) : Prop :=
  ∃ B : GLnZ n,
    (∀ σ₁ ∈ F₁, ∃ σ₂ ∈ F₂, ∀ m : LatticeVec n,
      InDualMonoid n σ₂ m ↔ InDualMonoid n σ₁ (matVec B.mat m)) ∧
    (∀ σ₂ ∈ F₂, ∃ σ₁ ∈ F₁, ∀ m : LatticeVec n,
      InDualMonoid n σ₂ m ↔ InDualMonoid n σ₁ (matVec B.mat m))

/-- Saturation of a subset `S ⊆ ℤ^n`: if a positive integer multiple `d • m` lies in `S`,
then `m` lies in `S`. -/
def IsSaturated (n : Nat) (S : LatticeVec n → Prop) : Prop :=
  ∀ (d : Nat) (m : LatticeVec n), 0 < d → S (fun i => (d : Int) * m i) → S m

/-- Submonoid closure of a subset `S ⊆ ℤ^n`. -/
def IsSubmonoid (n : Nat) (S : LatticeVec n → Prop) : Prop :=
  S (fun _ => 0) ∧ ∀ u v : LatticeVec n, S u → S v → S (fun i => u i + v i)

/-- Character monoid `S_cusp = {0, 2, 3, 4, …} ⊂ ℤ` of the non-normal cuspidal cubic
`Spec k[t^2, t^3]` (with dense `𝔾_m`-orbit). -/
def cuspidalMonoid (m : LatticeVec 1) : Prop :=
  m ⟨0, by omega⟩ = 0 ∨ 2 ≤ m ⟨0, by omega⟩

/-- Helper to construct a 2D lattice vector `(x, y) ∈ ℤ²`. -/
def vec2 (x y : Int) : LatticeVec 2 :=
  fun i => if i.val = 0 then x else y

/-- The standard fan of `ℙ²` in `ℤ²` (its 3 maximal 2-dimensional cones). -/
def fanP2 : Fan 2 :=
  [ ⟨[vec2 1 0, vec2 0 1]⟩,
    ⟨[vec2 0 1, vec2 (-1) (-1)]⟩,
    ⟨[vec2 (-1) (-1), vec2 1 0]⟩ ]

/-- The standard fan of `ℙ¹ × ℙ¹` in `ℤ²` (its 4 maximal quadrant cones). -/
def fanP1xP1 : Fan 2 :=
  [ ⟨[vec2 1 0, vec2 0 1]⟩,
    ⟨[vec2 (-1) 0, vec2 0 1]⟩,
    ⟨[vec2 (-1) 0, vec2 0 (-1)]⟩,
    ⟨[vec2 1 0, vec2 0 (-1)]⟩ ]

/-- Unimodular shear matrix `[[1, 1], [0, 1]] ∈ GL(2, ℤ)`. -/
def shearMat2 : IntMat 2 :=
  fun i j => if i.val = 0 then 1 else if j.val = 1 then 1 else 0

/-- The sheared fan of `ℙ²` obtained by applying `[[1, 1], [0, 1]]` to `fanP2`. -/
def fanP2Sheared : Fan 2 :=
  fanP2.map (fun σ => ⟨σ.rays.map (matVec shearMat2)⟩)

/-- Fundamental theorem of toric geometry:
1. Every dual-cone monoid `S_σ = σ^∨ ∩ ℤ^n` is a saturated submonoid of `ℤ^n`.
2. The cuspidal cubic monoid `S_cusp = ⟨2, 3⟩ ⊂ ℤ` is a submonoid generating `ℤ`
   (as `3 - 2 = 1`), yet is not saturated and cannot equal `S_σ` for any cone `σ`
   (showing non-normal toric varieties do not come from fans).
3. For every dimension `n` and all fans `F₁, F₂` in `ℤ^n`, equivariant toric isomorphism
   `ToricIsoData n F₁ F₂` holds if and only if `FanEquivGL n F₁ F₂` holds.
4. `FanEquivGL n` is an equivalence relation on fans in `ℤ^n`.
5. In dimension `2`, `fanP2` is `GL(2, ℤ)`-equivalent (and torically isomorphic) to
   `fanP2Sheared`, whereas `fanP2` and `fanP1xP1` are neither `GL(2, ℤ)`-equivalent nor
   torically isomorphic. -/
theorem main :
    (∀ (n : Nat) (σ : RationalCone n),
      IsSubmonoid n (InDualMonoid n σ) ∧ IsSaturated n (InDualMonoid n σ)) ∧
    (IsSubmonoid 1 cuspidalMonoid ∧
      (∃ u v : LatticeVec 1, cuspidalMonoid u ∧ cuspidalMonoid v ∧
        u ⟨0, by omega⟩ - v ⟨0, by omega⟩ = 1) ∧
      ¬ IsSaturated 1 cuspidalMonoid ∧
      ∀ σ : RationalCone 1, ¬ (∀ m : LatticeVec 1, cuspidalMonoid m ↔ InDualMonoid 1 σ m)) ∧
    (∀ (n : Nat) (F₁ F₂ : Fan n),
      ToricIsoData n F₁ F₂ ↔ FanEquivGL n F₁ F₂) ∧
    (∀ (n : Nat),
      (∀ F : Fan n, FanEquivGL n F F) ∧
      (∀ F₁ F₂ : Fan n, FanEquivGL n F₁ F₂ → FanEquivGL n F₂ F₁) ∧
      (∀ F₁ F₂ F₃ : Fan n, FanEquivGL n F₁ F₂ → FanEquivGL n F₂ F₃ → FanEquivGL n F₁ F₃)) ∧
    (FanEquivGL 2 fanP2 fanP2Sheared ∧ ToricIsoData 2 fanP2 fanP2Sheared) ∧
    (¬ FanEquivGL 2 fanP2 fanP1xP1 ∧ ¬ ToricIsoData 2 fanP2 fanP1xP1) := by
  sorry

end OMA.S_mo_259352
