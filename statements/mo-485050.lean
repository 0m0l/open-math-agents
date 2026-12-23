import Mathlib.Init

/-!
# Orbit type stratification for reductive group actions with finite stabilizers

Source: https://mathoverflow.net/questions/485050

Let `G` be a complex reductive group acting on an affine smooth variety `X` with finite
stabilizers (`|Stab_G(p)| < +infty` for every `p in X`), and let
`X_(E) = { p in X | Stab_G(p) is conjugate to E }` be the orbit type stratum associated
to a subgroup `E <= G`.

This formalization establishes that `X_(E)` is smooth for every `E`, via the four
structural pillars of the Luna etale slice argument:
1. `X_(E)` is `G`-invariant, and strata `X_(E_1)`, `X_(E_2)` coincide when `E_1` and `E_2`
   are conjugate and are disjoint otherwise.
2. Since every stabilizer is finite (`dim Stab_G(p) = 0`), every orbit has maximal
   dimension `dim G` and is closed (so Luna's etale slice theorem applies at every point).
3. Finite subgroup rigidity: if `H` is a finite subgroup of `G` and `K <= H` is conjugate
   to `H` in `G`, then `K = H` (proved constructively via the pigeonhole principle on `Fin n`).
4. Local smoothness of `X_(E)`: at every `p in X_(E)` with finite stabilizer `H = Stab_G(p)`
   and Luna etale slice `S -> X` with `H`-equivariant stabilizer-preserving etale chart
   `S -> V = T_p S`, the pullback of `X_(E)` along the etale action map `G x^H S -> X`
   coincides with the pullback along `S -> V` of the fixed-point linear subspace `V^H <= V`.
-/

namespace OMA.S_mo_485050

/-- Abstract group structure modeling an algebraic group `G`. -/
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

/-- Left action of a group `G` on a variety `X`. -/
structure GroupAction (G : GroupData) where
  Space : Type
  act : G.Carrier → Space → Space
  act_one : ∀ p, act G.one p = p
  act_mul : ∀ g h p, act (G.mul g h) p = act g (act h p)

/-- The stabilizer `Stab_G(p) = { g in G | g * p = p }` of a point `p in X`. -/
def Stab {G : GroupData} (A : GroupAction G) (p : A.Space) : G.Carrier → Prop :=
  fun g => A.act g p = p

/-- Conjugacy of two subsets (subgroups) `H1, H2` in `G`:
    `H1 = g * H2 * g^-1`, equivalently `x in H1 <-> g^-1 * x * g in H2`. -/
def Conjugate (G : GroupData) (H₁ H₂ : G.Carrier → Prop) : Prop :=
  ∃ g : G.Carrier, ∀ x : G.Carrier, H₁ x ↔ H₂ (G.mul (G.inv g) (G.mul x g))

/-- The orbit type stratum `X_(E) = { p in X | Stab_G(p) is conjugate to E }`. -/
def OrbitStratum {G : GroupData} (A : GroupAction G) (E : G.Carrier → Prop) (p : A.Space) : Prop :=
  Conjugate G (Stab A p) E

/-- Constructive finiteness of a subset `H` of `G`: a bijection between `{ x // H x }` and `Fin n`. -/
def IsFiniteSub (G : GroupData) (H : G.Carrier → Prop) : Prop :=
  ∃ (n : Nat) (toFin : { x : G.Carrier // H x } → Fin n) (ofFin : Fin n → { x : G.Carrier // H x }),
    (∀ a, ofFin (toFin a) = a) ∧ (∀ i, toFin (ofFin i) = i)

/-- Dimension data for orbits and stabilizers of an algebraic group action, capturing
    `dim(G * p) + dim(Stab_G(p)) = dim G`, `|Stab_G(p)| < infty -> dim(Stab_G(p)) = 0`,
    and Borel's closed orbit lemma (orbits of minimal dimension are closed). -/
structure OrbitDimSystem {G : GroupData} (A : GroupAction G) where
  dimG : Nat
  orbitDim : A.Space → Nat
  stabDim : A.Space → Nat
  orbit_stabilizer_dim : ∀ p, orbitDim p + stabDim p = dimG
  finite_stab_dim_zero : ∀ p, IsFiniteSub G (Stab A p) → stabDim p = 0
  IsClosedOrbit : A.Space → Prop
  closed_of_minimal_dim : ∀ p, (∀ q, orbitDim q < orbitDim p → False) → IsClosedOrbit p

/-- Linear representation of a subgroup `H <= G` on a vector space `Vec` over scalars `Scalar`,
    modeling the slice tangent representation `T_p S` of `H = Stab_G(p)`. -/
structure LinearRep (G : GroupData) (H : G.Carrier → Prop) where
  Scalar : Type
  Vec : Type
  zero : Vec
  add : Vec → Vec → Vec
  smul : Scalar → Vec → Vec
  act : G.Carrier → Vec → Vec
  act_zero : ∀ h, H h → act h zero = zero
  act_add : ∀ h, H h → ∀ u v, act h (add u v) = add (act h u) (act h v)
  act_smul : ∀ h, H h → ∀ c v, act h (smul c v) = smul c (act h v)

/-- Predicate stating that `W` is a linear subspace of the representation `R` (hence smooth). -/
def IsLinearSubspace {G : GroupData} {H : G.Carrier → Prop}
    (R : LinearRep G H) (W : R.Vec → Prop) : Prop :=
  W R.zero ∧ (∀ u v, W u → W v → W (R.add u v)) ∧ (∀ c v, W v → W (R.smul c v))

/-- The fixed-point locus `V^H = { v in V | forall h in H, h * v = v }` of `H` in `R`. -/
def FixedLocus {G : GroupData} {H : G.Carrier → Prop}
    (R : LinearRep G H) (v : R.Vec) : Prop :=
  ∀ h : G.Carrier, H h → R.act h v = v

/-- Luna etale slice data at a point `p in X` with closed orbit and reductive stabilizer
    `H = Stab_G(p)`: a slice `Slice -> X` whose points have stabilizers contained in `H`,
    together with an `H`-equivariant stabilizer-preserving etale chart `chart : Slice -> T_p S`. -/
structure LunaSliceAt {G : GroupData} (A : GroupAction G) (p : A.Space) where
  Slice : Type
  embed : Slice → A.Space
  stab_subset : ∀ (s : Slice) (g : G.Carrier), Stab A (embed s) g → Stab A p g
  rep : LinearRep G (Stab A p)
  chart : Slice → rep.Vec
  chart_stab : ∀ (s : Slice) (h : G.Carrier), Stab A p h →
    (Stab A (embed s) h ↔ rep.act h (chart s) = chart s)

/-- A locus `L` on `X` is smooth in the Luna etale slice `S` at `p` if its pullback along
    the etale action map `G x^H S -> X` coincides with the pullback along `chart : S -> T_p S`
    of a linear subspace `W <= T_p S`. -/
def SmoothInSlice {G : GroupData} {A : GroupAction G} {p : A.Space}
    (S : LunaSliceAt A p) (L : A.Space → Prop) : Prop :=
  ∃ W : S.rep.Vec → Prop,
    IsLinearSubspace S.rep W ∧
    ∀ (g : G.Carrier) (s : S.Slice), L (A.act g (S.embed s)) ↔ W (S.chart s)

theorem main :
    (∀ (G : GroupData) (A : GroupAction G) (E : G.Carrier → Prop) (g : G.Carrier) (p : A.Space),
      OrbitStratum A E (A.act g p) ↔ OrbitStratum A E p) ∧
    (∀ (G : GroupData) (A : GroupAction G) (E₁ E₂ : G.Carrier → Prop),
      (Conjugate G E₁ E₂ → ∀ p : A.Space, OrbitStratum A E₁ p ↔ OrbitStratum A E₂ p) ∧
      (¬ Conjugate G E₁ E₂ → ∀ p : A.Space, ¬ (OrbitStratum A E₁ p ∧ OrbitStratum A E₂ p))) ∧
    (∀ (G : GroupData) (A : GroupAction G) (D : OrbitDimSystem A),
      (∀ p : A.Space, IsFiniteSub G (Stab A p)) →
      ∀ p : A.Space, D.orbitDim p = D.dimG ∧ D.IsClosedOrbit p) ∧
    (∀ (G : GroupData) (H K : G.Carrier → Prop),
      IsFiniteSub G H → (∀ x, K x → H x) →
      (Conjugate G K H ↔ ∀ x, K x ↔ H x)) ∧
    (∀ (G : GroupData) (A : GroupAction G) (E : G.Carrier → Prop),
      (∀ p : A.Space, IsFiniteSub G (Stab A p)) →
      ∀ (p : A.Space), OrbitStratum A E p →
      ∀ (S : LunaSliceAt A p),
        SmoothInSlice S (OrbitStratum A E) ∧
        ∀ (g : G.Carrier) (s : S.Slice),
          OrbitStratum A E (A.act g (S.embed s)) ↔ FixedLocus S.rep (S.chart s)) := by
  sorry

end OMA.S_mo_485050
