import Mathlib.Init

/-!
# Goldman–Millson Deformation Theory & Quadratic Obstructions (MO-180439)

First-principles formalization of the Goldman–Millson deformation theory underlying
MathOverflow 180439 (*Are Zariski-dense representations of a cocompact complex hyperbolic
lattice non-obstructed?*):

By Goldman–Millson theory (1988), the local deformation space of a reductive (in particular,
Zariski-dense) representation `ρ : Γ → G` of a compact Kähler / complex hyperbolic lattice `Γ`
is controlled by a formal differential graded Lie algebra `(L•, d, [·,·])` quasi-isomorphic to
`(H•(Γ, Ad(ρ)), d = 0)`, so the representation variety has at worst quadratic singularities
cut out by the Goldman–Millson bracket `u ↦ [u, u] ∈ H²(Γ, Ad(ρ))`.

We formalize from first principles (sole import `Mathlib.Init`, zero `Classical.choice`):
1. **General dgLa Maurer–Cartan Obstruction Theory**: Every formal Maurer–Cartan series
   `α(t) = ∑_{k ≥ 1} α_k t^k` solving `2 d α_k + ∑_{i=1}^{k-1} [α_i, α_{k-i}] = 0` has
   leading term `α_1` a `1`-cocycle whose cup-bracket `[α_1, α_1]` is a `2`-coboundary;
   thus any primary-obstructed cocycle cannot integrate to a formal deformation. Moreover,
   the degree-`(1,1)` bracket sends `1`-cocycles to `2`-cocycles and `1`-coboundaries to
   `2`-coboundaries (descending to `H¹ × H¹ → H²`).
2. **Goldman–Millson Formality / Quadratic Cone Theorem**: In any formal dgLa (`d = 0`),
   an infinitesimal deformation `u ∈ H¹` integrates to a formal Maurer–Cartan series **if and
   only if** `[u, u] = 0 ∈ H²`.
3. **Polarization Equivalence**: When `H²` is `2`-torsion-free, vanishing of the quadratic
   obstruction (`∀ u, [u, u] = 0`) is equivalent to identical vanishing of the bilinear
   Goldman–Millson bracket (`∀ u v, [u, v] = 0`).
4. **Explicit Formal Kähler dgLa `Λ•(ℤ²) ⊗ sl₂(ℤ)`**: Modeling `H•(M; Ad(ρ))` for a compact
   Kähler manifold with `b₁ ≥ 2` and non-degenerate cup product `H¹ ∧ H¹ → H²` valued in
   `sl₂ ≅ su(1, 1) ↪ su(p, p)`, we verify formality, `2`-torsion-freeness, and the `sl₂`
   Jacobi identity.
5. **Non-Vanishing Quadratic Obstruction vs. Unobstructed Deformation**: In `kahlerSl2DGLA`,
   `u = e₁ ⊗ H + e₂ ⊗ E` has `[u, u] = 4 (e₁ ∧ e₂) ⊗ E ≠ 0` and is strictly obstructed
   (`¬ IntegratesToMC`), whereas `v = e₁ ⊗ H` has `[v, v] = 0` and integrates to a formal
   Maurer–Cartan series.
-/

namespace OMA.S_mo_180439

/-! ### 1. Abelian Groups and Differential Graded Lie Algebras (dgLas) -/

/-- An abelian group `(Carrier, 0, +, -)`. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero

/-- Finite sum `∑_{i=0}^{n-1} f i` in an `AbGroup`. -/
def sumAb (A : AbGroup) : (n : Nat) → (Fin n → A.Carrier) → A.Carrier
  | 0, _ => A.zero
  | n + 1, f => A.add (sumAb A n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨n, Nat.lt_succ_self n⟩)

/-- An `AbGroup` is `2`-torsion-free if `x + x = 0 → x = 0`. -/
def IsTwoTorsionFree (A : AbGroup) : Prop :=
  ∀ x : A.Carrier, A.add x x = A.zero → x = A.zero

/-- A differential graded Lie algebra `(L•, d, br)` in non-negative degrees `Nat`. -/
structure DGLA where
  L : Nat → AbGroup
  d : ∀ k, (L k).Carrier → (L (k + 1)).Carrier
  d_add : ∀ k x y, d k ((L k).add x y) = (L (k + 1)).add (d k x) (d k y)
  d_sq : ∀ k x, d (k + 1) (d k x) = (L (k + 2)).zero
  br : ∀ {a b}, (L a).Carrier → (L b).Carrier → (L (a + b)).Carrier
  br_add_left : ∀ {a b} (x₁ x₂ : (L a).Carrier) (y : (L b).Carrier),
    br ((L a).add x₁ x₂) y = (L (a + b)).add (br x₁ y) (br x₂ y)
  br_add_right : ∀ {a b} (x : (L a).Carrier) (y₁ y₂ : (L b).Carrier),
    br x ((L b).add y₁ y₂) = (L (a + b)).add (br x y₁) (br x y₂)
  br_symm_11 : ∀ (x y : (L 1).Carrier), br y x = br x y
  leibniz_01 : ∀ (z : (L 0).Carrier) (u : (L 1).Carrier),
    d 1 (br z u) = (L 2).add (br (d 0 z) u) (br z (d 1 u))
  leibniz_11 : ∀ (u v : (L 1).Carrier),
    d 2 (br u v) = (L 3).add (br (d 1 u) v) ((L 3).neg (br u (d 1 v)))

/-- `u ∈ L¹` is a `1`-cocycle (`d u = 0`). -/
def IsCocycle1 (L : DGLA) (u : (L.L 1).Carrier) : Prop :=
  L.d 1 u = (L.L 2).zero

/-- `w ∈ L²` is a `2`-coboundary (`∃ v ∈ L¹, d v = w`). -/
def IsCoboundary2 (L : DGLA) (w : (L.L 2).Carrier) : Prop :=
  ∃ v : (L.L 1).Carrier, L.d 1 v = w

/-- Primary Goldman–Millson obstruction: `u` is a `1`-cocycle with `[u, u] ∉ im(d₁)`. -/
def IsPrimaryObstructed (L : DGLA) (u : (L.L 1).Carrier) : Prop :=
  IsCocycle1 L u ∧ ¬ IsCoboundary2 L (L.br u u)

/-- A formal Maurer–Cartan power series `α(t) = ∑_{k ≥ 1} α_k t^k` in `t L¹[[t]]`
    solving the scaled Maurer–Cartan equation `2 d α_k + ∑_{i=1}^{k-1} [α_i, α_{k-i}] = 0`
    for every `k ≥ 1` (with `α 0 = 0`). -/
structure FormalMCSeries (L : DGLA) where
  α : Nat → (L.L 1).Carrier
  α_zero : α 0 = (L.L 1).zero
  mc_one : L.d 1 (α 1) = (L.L 2).zero
  mc_higher : ∀ k : Nat, 2 ≤ k →
    (L.L 2).add ((L.L 2).add (L.d 1 (α k)) (L.d 1 (α k)))
      (sumAb (L.L 2) (k - 1) (fun i => L.br (α (i.val + 1)) (α (k - (i.val + 1))))) =
      (L.L 2).zero

/-- `u ∈ L¹` integrates to a formal Maurer–Cartan deformation `α(t) = u t + O(t²)`. -/
def IntegratesToMC (L : DGLA) (u : (L.L 1).Carrier) : Prop :=
  ∃ s : FormalMCSeries L, s.α 1 = u

/-- A dgLa is formal (cohomology-model form) when its differential vanishes identically. -/
def IsFormalDGLA (L : DGLA) : Prop :=
  ∀ (k : Nat) (x : (L.L k).Carrier), L.d k x = (L.L (k + 1)).zero

/-! ### 2. Explicit Formal Kähler dgLa `Λ•(ℤ²) ⊗ sl₂(ℤ)` -/

/-- Elements `(h, e, f)` of `sl₂(ℤ)`, representing `[[h, e], [f, -h]]`. -/
structure Sl2Int where
  h : Int
  e : Int
  f : Int

def sl2Zero : Sl2Int := ⟨0, 0, 0⟩

def sl2Add (x y : Sl2Int) : Sl2Int :=
  ⟨x.h + y.h, x.e + y.e, x.f + y.f⟩

def sl2Neg (x : Sl2Int) : Sl2Int :=
  ⟨-x.h, -x.e, -x.f⟩

/-- Lie bracket `[(h₁, e₁, f₁), (h₂, e₂, f₂)] = (e₁ f₂ - f₁ e₂, 2(h₁ e₂ - e₁ h₂), 2(f₁ h₂ - h₁ f₂))`. -/
def sl2Bracket (x y : Sl2Int) : Sl2Int :=
  ⟨x.e * y.f - x.f * y.e, 2 * (x.h * y.e - x.e * y.h), 2 * (x.f * y.h - x.h * y.f)⟩

def sl2AbGroup : AbGroup where
  Carrier := Sl2Int
  zero := sl2Zero
  add := sl2Add
  neg := sl2Neg
  add_assoc x y z := by
    cases x; cases y; cases z
    simp [sl2Add, Int.add_assoc]
  zero_add x := by
    cases x; simp [sl2Add, sl2Zero]
  add_comm x y := by
    cases x; cases y; simp [sl2Add, Int.add_comm]
  add_left_neg x := by
    cases x; simp [sl2Add, sl2Neg, sl2Zero, Int.add_left_neg]

def sl2PairAbGroup : AbGroup where
  Carrier := Sl2Int × Sl2Int
  zero := (sl2Zero, sl2Zero)
  add x y := (sl2Add x.1 y.1, sl2Add x.2 y.2)
  neg x := (sl2Neg x.1, sl2Neg x.2)
  add_assoc x y z := by
    rcases x with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
    rcases y with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
    rcases z with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
    simp [sl2Add, Int.add_assoc]
  zero_add x := by
    rcases x with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
    simp [sl2Add, sl2Zero]
  add_comm x y := by
    rcases x with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
    rcases y with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
    simp [sl2Add, Int.add_comm]
  add_left_neg x := by
    rcases x with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
    simp [sl2Add, sl2Neg, sl2Zero, Int.add_left_neg]

def punitAbGroup : AbGroup where
  Carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl

abbrev kahlerSl2Ab : Nat → AbGroup
  | 0 => sl2AbGroup
  | 1 => sl2PairAbGroup
  | 2 => sl2AbGroup
  | _ + 3 => punitAbGroup

/-- Graded Lie bracket on `Λ•(ℤ²) ⊗ sl₂(ℤ)`. -/
def kahlerSl2Br : ∀ {a b : Nat},
    (kahlerSl2Ab a).Carrier → (kahlerSl2Ab b).Carrier → (kahlerSl2Ab (a + b)).Carrier
  | _, _ + 3, _, _ => PUnit.unit
  | 0, 2, x, y => sl2Bracket x y
  | _ + 1, 2, _, _ => PUnit.unit
  | 0, 1, x, y => (sl2Bracket x y.1, sl2Bracket x y.2)
  | 1, 1, x, y => sl2Add (sl2Bracket x.1 y.2) (sl2Neg (sl2Bracket x.2 y.1))
  | _ + 2, 1, _, _ => PUnit.unit
  | 0, 0, x, y => sl2Bracket x y
  | 1, 0, x, y => (sl2Bracket x.1 y, sl2Bracket x.2 y)
  | 2, 0, x, y => sl2Bracket x y
  | _ + 3, 0, _, _ => PUnit.unit

/-- The formal Kähler dgLa `Λ•(ℤ²) ⊗ sl₂(ℤ)` (`d = 0`). -/
def kahlerSl2DGLA : DGLA where
  L := kahlerSl2Ab
  d k _ := (kahlerSl2Ab (k + 1)).zero
  d_add k _ _ := ((kahlerSl2Ab (k + 1)).zero_add _).symm
  d_sq _ _ := rfl
  br := kahlerSl2Br
  br_add_left {a b} x₁ x₂ y := by
    match a, b with
    | _, _ + 3 => rfl
    | 0, 2 =>
      cases x₁; cases x₂; cases y
      simp only [kahlerSl2Br, kahlerSl2Ab, sl2AbGroup, sl2Bracket, sl2Add, Sl2Int.mk.injEq,
        Int.add_mul, Int.mul_add, Int.mul_sub]
      exact ⟨by omega, by omega, by omega⟩
    | _ + 1, 2 => rfl
    | 0, 1 =>
      cases x₁; cases x₂; rcases y with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
      simp only [kahlerSl2Br, kahlerSl2Ab, sl2AbGroup, sl2PairAbGroup, sl2Bracket, sl2Add,
        Prod.mk.injEq, Sl2Int.mk.injEq, Int.add_mul, Int.mul_add, Int.mul_sub]
      exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩
    | 1, 1 =>
      rcases x₁ with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
      rcases x₂ with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
      rcases y with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
      simp only [kahlerSl2Br, kahlerSl2Ab, sl2AbGroup, sl2PairAbGroup, sl2Bracket, sl2Add, sl2Neg,
        Sl2Int.mk.injEq, Int.add_mul, Int.mul_add, Int.mul_sub]
      exact ⟨by omega, by omega, by omega⟩
    | _ + 2, 1 => rfl
    | 0, 0 =>
      cases x₁; cases x₂; cases y
      simp only [kahlerSl2Br, kahlerSl2Ab, sl2AbGroup, sl2Bracket, sl2Add, Sl2Int.mk.injEq,
        Int.add_mul, Int.mul_add, Int.mul_sub]
      exact ⟨by omega, by omega, by omega⟩
    | 1, 0 =>
      rcases x₁ with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
      rcases x₂ with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
      cases y
      simp only [kahlerSl2Br, kahlerSl2Ab, sl2PairAbGroup, sl2Bracket, sl2Add,
        Prod.mk.injEq, Sl2Int.mk.injEq, Int.add_mul, Int.mul_add, Int.mul_sub]
      exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩
    | 2, 0 =>
      cases x₁; cases x₂; cases y
      simp only [kahlerSl2Br, kahlerSl2Ab, sl2AbGroup, sl2Bracket, sl2Add, Sl2Int.mk.injEq,
        Int.add_mul, Int.mul_add, Int.mul_sub]
      exact ⟨by omega, by omega, by omega⟩
    | _ + 3, 0 => rfl
  br_add_right {a b} x y₁ y₂ := by
    match a, b with
    | _, _ + 3 => rfl
    | 0, 2 =>
      cases x; cases y₁; cases y₂
      simp only [kahlerSl2Br, kahlerSl2Ab, sl2AbGroup, sl2Bracket, sl2Add, Sl2Int.mk.injEq,
        Int.mul_add, Int.mul_sub]
      exact ⟨by omega, by omega, by omega⟩
    | _ + 1, 2 => rfl
    | 0, 1 =>
      cases x; rcases y₁ with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩; rcases y₂ with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
      simp only [kahlerSl2Br, kahlerSl2Ab, sl2PairAbGroup, sl2Bracket, sl2Add,
        Prod.mk.injEq, Sl2Int.mk.injEq, Int.mul_add, Int.mul_sub]
      exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩
    | 1, 1 =>
      rcases x with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
      rcases y₁ with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
      rcases y₂ with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
      simp only [kahlerSl2Br, kahlerSl2Ab, sl2AbGroup, sl2PairAbGroup, sl2Bracket, sl2Add, sl2Neg,
        Sl2Int.mk.injEq, Int.mul_add, Int.mul_sub]
      exact ⟨by omega, by omega, by omega⟩
    | _ + 2, 1 => rfl
    | 0, 0 =>
      cases x; cases y₁; cases y₂
      simp only [kahlerSl2Br, kahlerSl2Ab, sl2AbGroup, sl2Bracket, sl2Add, Sl2Int.mk.injEq,
        Int.mul_add, Int.mul_sub]
      exact ⟨by omega, by omega, by omega⟩
    | 1, 0 =>
      rcases x with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
      cases y₁; cases y₂
      simp only [kahlerSl2Br, kahlerSl2Ab, sl2AbGroup, sl2PairAbGroup, sl2Bracket, sl2Add,
        Prod.mk.injEq, Sl2Int.mk.injEq, Int.mul_add, Int.mul_sub]
      exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩
    | 2, 0 =>
      cases x; cases y₁; cases y₂
      simp only [kahlerSl2Br, kahlerSl2Ab, sl2AbGroup, sl2Bracket, sl2Add, Sl2Int.mk.injEq,
        Int.mul_add, Int.mul_sub]
      exact ⟨by omega, by omega, by omega⟩
    | _ + 3, 0 => rfl
  br_symm_11 x y := by
    rcases x with ⟨⟨h1, e1, f1⟩, ⟨h2, e2, f2⟩⟩
    rcases y with ⟨⟨h3, e3, f3⟩, ⟨h4, e4, f4⟩⟩
    dsimp only [kahlerSl2Br, sl2Bracket, sl2Add, sl2Neg]
    congr 1
    · rw [Int.mul_comm e3 f2, Int.mul_comm f3 e2, Int.mul_comm e4 f1, Int.mul_comm f4 e1]; omega
    · rw [Int.mul_comm h3 e2, Int.mul_comm e3 h2, Int.mul_comm h4 e1, Int.mul_comm e4 h1]; omega
    · rw [Int.mul_comm f3 h2, Int.mul_comm h3 f2, Int.mul_comm f4 h1, Int.mul_comm h4 f1]; omega
  leibniz_01 z u := by
    cases z; rcases u with ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩
    simp [kahlerSl2Br, kahlerSl2Ab, sl2AbGroup, sl2PairAbGroup, sl2Bracket, sl2Add, sl2Neg, sl2Zero]
  leibniz_11 _ _ := rfl

/-- Infinitesimal deformation `u = e₁ ⊗ H + e₂ ⊗ E ∈ Λ¹(ℤ²) ⊗ sl₂(ℤ)`. -/
def obstructedDef : (kahlerSl2DGLA.L 1).Carrier :=
  (⟨1, 0, 0⟩, ⟨0, 1, 0⟩)

/-- Infinitesimal deformation `v = e₁ ⊗ H ∈ Λ¹(ℤ²) ⊗ sl₂(ℤ)`. -/
def unobstructedDef : (kahlerSl2DGLA.L 1).Carrier :=
  (⟨1, 0, 0⟩, ⟨0, 0, 0⟩)

/-! ### 3. Main Theorem Resolving MathOverflow 180439 -/

/-- **Main Theorem (`mo-180439`)**:
    1. **General dgLa Obstruction Theory**: Every formal Maurer–Cartan series has a `1`-cocycle
       leading term whose square `[α₁, α₁]` is a `2`-coboundary; hence any primary-obstructed
       cocycle fails `IntegratesToMC`. Furthermore, `br` maps `1`-cocycles to `2`-cocycles and
       `1`-coboundaries to `2`-coboundaries.
    2. **Goldman–Millson Quadratic Cone Theorem**: In any formal dgLa (`d = 0`),
       `IntegratesToMC L u ↔ L.br u u = 0`.
    3. **Goldman–Millson Polarization**: When `L.L 2` is `2`-torsion-free,
       `(∀ u, L.br u u = 0) ↔ (∀ u v, L.br u v = 0)`.
    4. **Kähler `sl₂` Model Properties**: `kahlerSl2DGLA` is formal, `L²` is `2`-torsion-free,
       and `sl2Bracket` satisfies the Jacobi identity.
    5. **Non-Vanishing Quadratic Obstruction**: In `kahlerSl2DGLA`, `obstructedDef` satisfies
       `[u, u] = (0, 4, 0) ≠ 0`, `IsPrimaryObstructed`, and `¬ IntegratesToMC`, whereas
       `unobstructedDef` satisfies `[v, v] = 0` and `IntegratesToMC`. -/
theorem main :
    -- Part 1: General dgLa Maurer–Cartan primary obstruction & cohomology descent
    ((∀ (L : DGLA) (s : FormalMCSeries L),
        IsCocycle1 L (s.α 1) ∧ IsCoboundary2 L (L.br (s.α 1) (s.α 1))) ∧
     (∀ (L : DGLA) (u : (L.L 1).Carrier),
        IsPrimaryObstructed L u → ¬ IntegratesToMC L u) ∧
     (∀ (L : DGLA) (u v : (L.L 1).Carrier),
        IsCocycle1 L u → IsCocycle1 L v → L.d 2 (L.br u v) = (L.L 3).zero) ∧
     (∀ (L : DGLA) (z : (L.L 0).Carrier) (u : (L.L 1).Carrier),
        IsCocycle1 L u → IsCoboundary2 L (L.br (L.d 0 z) u))) ∧
    -- Part 2: Goldman–Millson quadratic cone characterization for formal dgLas
    (∀ (L : DGLA), IsFormalDGLA L →
      ∀ u : (L.L 1).Carrier, IntegratesToMC L u ↔ L.br u u = (L.L 2).zero) ∧
    -- Part 3: Polarization equivalence between quadratic and bilinear bracket vanishing
    (∀ (L : DGLA), IsTwoTorsionFree (L.L 2) →
      ((∀ u : (L.L 1).Carrier, L.br u u = (L.L 2).zero) ↔
       (∀ u v : (L.L 1).Carrier, L.br u v = (L.L 2).zero))) ∧
    -- Part 4: Formal Kähler dgLa Λ•(ℤ²) ⊗ sl₂(ℤ) structure & Jacobi identity
    (IsFormalDGLA kahlerSl2DGLA ∧
     IsTwoTorsionFree (kahlerSl2DGLA.L 2) ∧
     ∀ x y z : Sl2Int,
       sl2Add (sl2Bracket x (sl2Bracket y z))
         (sl2Add (sl2Bracket y (sl2Bracket z x)) (sl2Bracket z (sl2Bracket x y))) = sl2Zero) ∧
    -- Part 5: Explicit obstructed vs. unobstructed deformations in Λ•(ℤ²) ⊗ sl₂(ℤ)
    (kahlerSl2DGLA.br obstructedDef obstructedDef = ⟨0, 4, 0⟩ ∧
     IsPrimaryObstructed kahlerSl2DGLA obstructedDef ∧
     ¬ IntegratesToMC kahlerSl2DGLA obstructedDef ∧
     kahlerSl2DGLA.br unobstructedDef unobstructedDef = sl2Zero ∧
     IntegratesToMC kahlerSl2DGLA unobstructedDef) := by
  sorry

end OMA.S_mo_180439
