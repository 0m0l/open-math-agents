import Mathlib.Algebra.Field.Defs

/-!
# MathOverflow 245414: Non-generic intersections of Schubert varieties

Formalizes the structural theory of non-generic (excess) triple translate intersections
`g₁ X₁ ∩ g₂ X₂ ∩ g₃ X₃` of Schubert varieties in a flag variety `G/P` when the generic
intersection is empty, together with the incidence-variety description of the non-empty
locus `G³ \ U` and a concrete multi-dimensional stratification in `ℙ²(K)` over any field `K`:

1. **(G_diag, B³)-bi-invariance and diagonal reduction of `G³ \ U`**:
   For `B`-stable varieties `X₁, X₂, X₃ ⊆ G/P`, the triple intersection transforms
   equivariantly under left diagonal `G`-translation and right `B³`-action, so the
   non-empty locus is `(G_diag, B³)`-bi-invariant and reduces to double translates.
2. **Incidence-variety parametrization and universal non-emptiness**:
   The non-empty locus `{(g₁, g₂, g₃) ∈ G³ | g₁ X₁ ∩ g₂ X₂ ∩ g₃ X₃ ≠ ∅}` coincides
   exactly with the image of the incidence map `(x, y₁, y₂, y₃) ↦ (x y₁⁻¹, x y₂⁻¹, x y₃⁻¹)`
   from `G × X̃₁ × X̃₂ × X̃₃`, and is always non-empty whenever `X₁, X₂, X₃` are non-empty.
3. **Bruhat-cell stratification of non-generic intersections**:
   Every point of `g₁ X_{w₁}^P ∩ g₂ X_{w₂}^P ∩ g₃ X_{w₃}^P` belongs to a unique triple
   Bruhat-cell intersection `g₁ C_{v₁}^P ∩ g₂ C_{v₂}^P ∩ g₃ C_{v₃}^P` with `vᵢ ≤ wᵢ`.
4. **Concrete realization in `ℙ²(K) = GL₃(K)/P` over any field `K`**:
   For three translates of the codimension-1 Schubert line `L = {[x : y : 0]} ⊆ ℙ²(K)`
   (expected codimension `3 > 2 = dim ℙ²(K)`), there exist triples `(g₁, g₂, g₃) ∈ GL₃(K)³`
   yielding (a) an empty generic intersection, (b) a non-generic 0-dimensional singleton
   intersection, and (c) a non-generic 1-dimensional full-line intersection containing
   two distinct points.
-/

namespace OMA.S_mo_245414

/-- A subgroup of a group `G`, packaged constructively. -/
structure SubgroupData (G : Type*) [Group G] where
  mem : G → Prop
  one_mem : mem 1
  mul_mem : ∀ {a b}, mem a → mem b → mem (a * b)
  inv_mem : ∀ {a}, mem a → mem a⁻¹

/-- Left-coset equivalence modulo a subgroup `P ⊆ G`. -/
def SameCoset {G : Type*} [Group G] (P : SubgroupData G) (g h : G) : Prop :=
  P.mem (g⁻¹ * h)

/-- The homogeneous space `G/P` of left cosets. -/
def CosetSpace {G : Type*} [Group G] (P : SubgroupData G) : Type _ :=
  Quot (SameCoset P)

/-- Quotient projection `G → G/P`. -/
def qCoset {G : Type*} [Group G] (P : SubgroupData G) (g : G) : CosetSpace P :=
  Quot.mk (SameCoset P) g

/-- Left translation action of `G` on `G/P`. -/
def lAct {G : Type*} [Group G] {P : SubgroupData G} (g : G) :
    CosetSpace P → CosetSpace P :=
  Quot.lift (fun h => qCoset P (g * h)) fun h1 h2 hrel => by
    apply Quot.sound
    show P.mem ((g * h1)⁻¹ * (g * h2))
    rw [mul_inv_rev, mul_assoc, ← mul_assoc g⁻¹ g h2, inv_mul_cancel, one_mul]
    exact hrel

/-- A subset `X ⊆ G/P` is `B`-stable if `b · x ∈ X` for all `b ∈ B` and `x ∈ X`. -/
def BStable {G : Type*} [Group G] (B P : SubgroupData G)
    (X : CosetSpace P → Prop) : Prop :=
  ∀ b, B.mem b → ∀ x, X x → X (lAct b x)

/-- Membership in the triple translate intersection `g₁ X₁ ∩ g₂ X₂ ∩ g₃ X₃`. -/
def TripleInter {G : Type*} [Group G] {P : SubgroupData G}
    (X1 X2 X3 : CosetSpace P → Prop) (g1 g2 g3 : G) (x : CosetSpace P) : Prop :=
  X1 (lAct g1⁻¹ x) ∧ X2 (lAct g2⁻¹ x) ∧ X3 (lAct g3⁻¹ x)

/-- The non-empty locus `{(g₁, g₂, g₃) ∈ G³ | g₁ X₁ ∩ g₂ X₂ ∩ g₃ X₃ ≠ ∅}`. -/
def NonEmptyLocus {G : Type*} [Group G] {P : SubgroupData G}
    (X1 X2 X3 : CosetSpace P → Prop) (g1 g2 g3 : G) : Prop :=
  ∃ x : CosetSpace P, TripleInter X1 X2 X3 g1 g2 g3 x

/-- The incidence-variety image `{(x y₁⁻¹, x y₂⁻¹, x y₃⁻¹) | x ∈ G, yᵢ ∈ X̃ᵢ}`. -/
def IncidenceImage {G : Type*} [Group G] {P : SubgroupData G}
    (X1 X2 X3 : CosetSpace P → Prop) (g1 g2 g3 : G) : Prop :=
  ∃ x y1 y2 y3 : G,
    X1 (qCoset P y1) ∧ X2 (qCoset P y2) ∧ X3 (qCoset P y3) ∧
    g1 = x * y1⁻¹ ∧ g2 = x * y2⁻¹ ∧ g3 = x * y3⁻¹

/-- Bruhat-cell decomposition on `G/P` indexed by a poset `W`. -/
structure BruhatDecomp {G : Type*} [Group G] (P : SubgroupData G) (W : Type*) where
  le : W → W → Prop
  cell : W → CosetSpace P → Prop
  cell_disjoint : ∀ {v1 v2 x}, cell v1 x → cell v2 x → v1 = v2

/-- The Schubert variety `X_w^P = ⋃_{v ≤ w} C_v^P` associated to `w ∈ W`. -/
def schubertVar {G : Type*} [Group G] {P : SubgroupData G} {W : Type*}
    (D : BruhatDecomp P W) (w : W) (x : CosetSpace P) : Prop :=
  ∃ v : W, D.le v w ∧ D.cell v x

/-- Nonzero vectors in `K³`. -/
abbrev NonzeroVec3 (K : Type*) [Field K] : Type _ :=
  { v : K × K × K // v ≠ (0, 0, 0) }

/-- Projective scaling equivalence on `K³ \ {0}`. -/
def ProjEq {K : Type*} [Field K] (u v : NonzeroVec3 K) : Prop :=
  ∃ c : K, c ≠ 0 ∧ v.1.1 = c * u.1.1 ∧ v.1.2.1 = c * u.1.2.1 ∧ v.1.2.2 = c * u.1.2.2

/-- The projective plane `ℙ²(K) = (K³ \ {0}) / Kˣ`. -/
def ProjPlane (K : Type*) [Field K] : Type _ :=
  Quot (@ProjEq K _)

/-- Quotient projection `K³ \ {0} → ℙ²(K)`. -/
def mkP2 {K : Type*} [Field K] (v : NonzeroVec3 K) : ProjPlane K :=
  Quot.mk (@ProjEq K _) v

/-- Linear automorphisms `GL₃(K)` acting on `K³`. -/
structure GL3 (K : Type*) [Field K] where
  toFun : K × K × K → K × K × K
  invFun : K × K × K → K × K × K
  left_inv : ∀ v, invFun (toFun v) = v
  right_inv : ∀ v, toFun (invFun v) = v
  map_zero : toFun (0, 0, 0) = (0, 0, 0)
  map_smul : ∀ c v, toFun (c * v.1, c * v.2.1, c * v.2.2) =
    (c * (toFun v).1, c * (toFun v).2.1, c * (toFun v).2.2)
  map_add : ∀ u v, toFun (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2) =
    ((toFun u).1 + (toFun v).1, (toFun u).2.1 + (toFun v).2.1, (toFun u).2.2 + (toFun v).2.2)

/-- Induced projective action of `GL₃(K)` on `ℙ²(K)` (via `g.invFun` for `g⁻¹ · p`). -/
def actP2Inv {K : Type*} [Field K] (g : GL3 K) : ProjPlane K → ProjPlane K :=
  Quot.lift
    (fun v => mkP2 ⟨g.invFun v.1, fun h0 => v.2 (by
      calc
        v.1 = g.toFun (g.invFun v.1) := (g.right_inv v.1).symm
        _ = g.toFun (0, 0, 0) := by rw [h0]
        _ = (0, 0, 0) := g.map_zero)⟩)
    (fun u v ⟨c, hc, h1, h2, h3⟩ => by
      apply Quot.sound
      have hv : v.1 = (c * u.1.1, c * u.1.2.1, c * u.1.2.2) := by
        rcases v with ⟨⟨x, y, z⟩, _⟩
        exact Prod.ext h1 (Prod.ext h2 h3)
      have hsm : g.invFun v.1 =
          (c * (g.invFun u.1).1, c * (g.invFun u.1).2.1, c * (g.invFun u.1).2.2) := by
        calc
          g.invFun v.1 = g.invFun (c * u.1.1, c * u.1.2.1, c * u.1.2.2) := by rw [hv]
          _ = g.invFun (c * (g.toFun (g.invFun u.1)).1, c * (g.toFun (g.invFun u.1)).2.1,
                c * (g.toFun (g.invFun u.1)).2.2) := by rw [g.right_inv]
          _ = g.invFun (g.toFun (c * (g.invFun u.1).1, c * (g.invFun u.1).2.1,
                c * (g.invFun u.1).2.2)) := by rw [g.map_smul]
          _ = (c * (g.invFun u.1).1, c * (g.invFun u.1).2.1, c * (g.invFun u.1).2.2) := g.left_inv _
      exact ⟨c, hc, congrArg Prod.fst hsm, congrArg (fun t => t.2.1) hsm,
        congrArg (fun t => t.2.2) hsm⟩)

/-- The codimension-1 Schubert line `L = {[x : y : 0]} ⊆ ℙ²(K)`. -/
def schubertLine (K : Type*) [Field K] : ProjPlane K → Prop :=
  Quot.lift (fun v => v.1.2.2 = 0) fun u v ⟨c, hc, _, _, h3⟩ =>
    propext ⟨fun hu => by rw [h3, hu, mul_zero], fun hv => by
      have hmul : c * u.1.2.2 = 0 := by rw [← h3, hv]
      have hmul' : c⁻¹ * (c * u.1.2.2) = c⁻¹ * 0 := congrArg (fun t => c⁻¹ * t) hmul
      rw [← mul_assoc, mul_comm c⁻¹ c, Field.mul_inv_cancel c hc, one_mul, mul_zero] at hmul'
      exact hmul'⟩

/-- Triple translate intersection `g₁ L ∩ g₂ L ∩ g₃ L` in `ℙ²(K)`. -/
def lineTripleInter {K : Type*} [Field K] (g1 g2 g3 : GL3 K) (p : ProjPlane K) : Prop :=
  schubertLine K (actP2Inv g1 p) ∧ schubertLine K (actP2Inv g2 p) ∧ schubertLine K (actP2Inv g3 p)

/-- Main theorem for MathOverflow 245414: structure of non-generic triple Schubert
intersections and their non-empty locus `G³ \ U`. -/
theorem main :
    -- (1) (G_diag, B³)-bi-invariance and diagonal reduction
    (∀ {G : Type} [Group G] (B P : SubgroupData G)
      (X1 X2 X3 : CosetSpace P → Prop),
      BStable B P X1 → BStable B P X2 → BStable B P X3 →
      ∀ g1 g2 g3 h b1 b2 b3 : G,
        B.mem b1 → B.mem b2 → B.mem b3 →
        (∀ x : CosetSpace P,
          TripleInter X1 X2 X3 (h * g1 * b1) (h * g2 * b2) (h * g3 * b3) (lAct h x) ↔
            TripleInter X1 X2 X3 g1 g2 g3 x) ∧
        (NonEmptyLocus X1 X2 X3 (h * g1 * b1) (h * g2 * b2) (h * g3 * b3) ↔
          NonEmptyLocus X1 X2 X3 g1 g2 g3) ∧
        (NonEmptyLocus X1 X2 X3 g1 g2 g3 ↔
          NonEmptyLocus X1 X2 X3 1 (g1⁻¹ * g2) (g1⁻¹ * g3))) ∧
    -- (2) Exact incidence-variety parametrization and universal non-emptiness
    (∀ {G : Type} [Group G] (P : SubgroupData G)
      (X1 X2 X3 : CosetSpace P → Prop),
      (∀ g1 g2 g3 : G,
        NonEmptyLocus X1 X2 X3 g1 g2 g3 ↔ IncidenceImage X1 X2 X3 g1 g2 g3) ∧
      ((∃ x1, X1 x1) → (∃ x2, X2 x2) → (∃ x3, X3 x3) →
        ∃ g1 g2 g3 : G, NonEmptyLocus X1 X2 X3 g1 g2 g3)) ∧
    -- (3) Unique Bruhat-cell stratification of any triple Schubert intersection
    (∀ {G W : Type} [Group G] (P : SubgroupData G) (D : BruhatDecomp P W)
      (w1 w2 w3 : W) (g1 g2 g3 : G) (x : CosetSpace P),
      TripleInter (schubertVar D w1) (schubertVar D w2) (schubertVar D w3) g1 g2 g3 x →
      ∃ v1 v2 v3 : W,
        D.le v1 w1 ∧ D.le v2 w2 ∧ D.le v3 w3 ∧
        TripleInter (D.cell v1) (D.cell v2) (D.cell v3) g1 g2 g3 x ∧
        ∀ u1 u2 u3 : W,
          TripleInter (D.cell u1) (D.cell u2) (D.cell u3) g1 g2 g3 x →
          u1 = v1 ∧ u2 = v2 ∧ u3 = v3) ∧
    -- (4) Concrete multi-dimensional non-generic stratification in ℙ²(K) over any field K
    (∀ (K : Type) [Field K],
      (∃ g1 g2 g3 : GL3 K, ∀ p : ProjPlane K, ¬ lineTripleInter g1 g2 g3 p) ∧
      (∃ g1 g2 g3 : GL3 K, ∃ p0 : ProjPlane K,
        lineTripleInter g1 g2 g3 p0 ∧ ∀ p : ProjPlane K, lineTripleInter g1 g2 g3 p → p = p0) ∧
      (∃ g1 g2 g3 : GL3 K, ∃ p1 p2 : ProjPlane K,
        p1 ≠ p2 ∧ lineTripleInter g1 g2 g3 p1 ∧ lineTripleInter g1 g2 g3 p2 ∧
        ∀ p : ProjPlane K, lineTripleInter g1 g2 g3 p ↔ schubertLine K p)) := by
  sorry

end OMA.S_mo_245414
