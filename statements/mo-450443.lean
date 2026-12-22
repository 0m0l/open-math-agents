import Mathlib.Init

/-!
# MO-450443: Universal Bundles for Monoids versus Groups (Dold–Lashof vs. Milnor)

Formalizes from first principles (pure `Mathlib.Init`, zero `Classical.choice`) the general
`n`-stage comparison between the Dold–Lashof bar construction `E_n^{DL}(M)` for a monoid `M`
and Milnor's homogeneous join construction `E_n^{Milnor}(G)` when `M = G` is a group:

1. **Pillar 1 (`Pillar1SimplicialStructuresAndEquivariance`)**:
   Constructs for every monoid `M` and every stage `n : Nat` both the Dold–Lashof bar
   `n`-simplices `(m_0, ..., m_n) ∈ M^{n+1}` (with right `M`-action on the last entry and bar
   face/degeneracy maps `dlFace`, `dlDegen`) and the Milnor join `n`-simplices
   `(x_0, ..., x_n) ∈ M^{n+1}` (with diagonal right `M`-action and homogeneous face/degeneracy
   maps `milnorFace`, `milnorDegen`), proving the simplicial face identities
   `d_i ∘ d_j = d_{j-1} ∘ d_i` (`i < j`), the face-degeneracy cancellation identities
   `d_i ∘ s_i = id` and `d_{i+1} ∘ s_i = id`, and right `M`-equivariance of all face and
   degeneracy maps.

2. **Pillar 2 (`Pillar2GeneralNStageComparisonFormula`)**:
   Defines the explicit general `n`-stage comparison map `Φ_n = dlToMilnor M n : M^{n+1} → M^{n+1}`
   via suffix products `(Φ_n(m))_k = m_k · m_{k+1} · ... · m_n`, and proves for every monoid `M`
   and every `n : Nat` that `Φ_n` is:
   - right `M`-equivariant (`Φ_n(m · h) = Φ_n(m) · h`);
   - a simplicial morphism commuting with ALL face maps `d_i` (`0 ≤ i ≤ n + 1`) and ALL
     degeneracy maps `s_i` (`0 ≤ i ≤ n`);
   - an exact generalization of Dold–Lashof's stage-1 shear `(m_0, m_1) ↦ (m_0 m_1, m_1)`.

3. **Pillar 3 (`Pillar3GroupInverseAndBaseOrbitIdentification`)**:
   When `M = G` is a group, defines the explicit `n`-stage inverse `Ψ_n = milnorToDL G n`
   by consecutive ratios `(Ψ_n(x))_k = x_k x_{k+1}^{-1}` (`k < n`) and `(Ψ_n(x))_n = x_n`,
   proving for all `n : Nat` that `Φ_n` and `Ψ_n` are two-sided inverses, `Ψ_n` is right
   `G`-equivariant, and the base projection `p_n^{DL}(g_0, ..., g_n) = (g_0, ..., g_{n-1})`
   identifies two Milnor tuples `x, y ∈ G^{n+1}` as lying in the same right `G`-orbit if and
   only if they have identical consecutive ratios `x_k x_{k+1}^{-1} = y_k y_{k+1}^{-1}` (`k < n`).

4. **Pillar 4 (`Pillar4MonoidVsGroupDichotomy`)**:
   Proves the sharp monoid-vs-group dichotomy:
   - For ANY monoid `M`, surjectivity of the stage-1 comparison `Φ_1 : M² → M²` is equivalent
     to `M` being a group (every element having a two-sided inverse), which in turn is
     equivalent to `Φ_n` being bijective for ALL `n : Nat`.
   - Exhibits two concrete non-group monoid witnesses: `(Nat, +, 0)` where `Φ_1` is injective
     yet not surjective (missing `(0, 1)`), and `(Nat, *, 1)` where `Φ_1` fails both
     injectivity and surjectivity.
-/

namespace OMA.S_mo_450443

/-- Self-contained monoid structure. -/
structure MonoidOps where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a

/-- Self-contained group structure extending a monoid. -/
structure GroupOps where
  toMonoid : MonoidOps
  inv : toMonoid.Carrier → toMonoid.Carrier
  mul_left_inv : ∀ a, toMonoid.mul (inv a) a = toMonoid.one
  mul_right_inv : ∀ a, toMonoid.mul a (inv a) = toMonoid.one

/-- Right `M`-action on Dold–Lashof bar `n`-simplices: multiplies the last coordinate. -/
def dlAct (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) (h : M.Carrier) :
    Fin (n + 1) → M.Carrier :=
  fun k => if k.val = n then M.mul (f k) h else f k

/-- Diagonal right `M`-action on Milnor join `n`-simplices. -/
def milnorAct (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) (h : M.Carrier) :
    Fin (n + 1) → M.Carrier :=
  fun k => M.mul (f k) h

/-- Dold–Lashof bar face map `d_i : M^{n+2} → M^{n+1}` (`0 ≤ i ≤ n + 1`):
    `d_0` drops `m_0`, and `d_i` (`i ≥ 1`) multiplies adjacent entries `m_{i-1} · m_i`. -/
def dlFace (M : MonoidOps) (n : Nat) (i : Fin (n + 2)) (f : Fin (n + 2) → M.Carrier) :
    Fin (n + 1) → M.Carrier :=
  fun k =>
    if h1 : k.val + 1 < i.val then
      f ⟨k.val, by omega⟩
    else if h2 : k.val + 1 = i.val then
      M.mul (f ⟨k.val, by omega⟩) (f ⟨k.val + 1, by omega⟩)
    else
      f ⟨k.val + 1, by omega⟩

/-- Milnor homogeneous face map `d_i : M^{n+2} → M^{n+1}`: deletes coordinate `i`. -/
def milnorFace (M : MonoidOps) (n : Nat) (i : Fin (n + 2)) (f : Fin (n + 2) → M.Carrier) :
    Fin (n + 1) → M.Carrier :=
  fun k =>
    if h : k.val < i.val then
      f ⟨k.val, by omega⟩
    else
      f ⟨k.val + 1, by omega⟩

/-- Dold–Lashof bar degeneracy map `s_i : M^{n+1} → M^{n+2}`: inserts `1` at position `i`. -/
def dlDegen (M : MonoidOps) (n : Nat) (i : Fin (n + 1)) (f : Fin (n + 1) → M.Carrier) :
    Fin (n + 2) → M.Carrier :=
  fun k =>
    if h1 : k.val < i.val then
      f ⟨k.val, by omega⟩
    else if h2 : k.val = i.val then
      M.one
    else
      f ⟨k.val - 1, by omega⟩

/-- Milnor homogeneous degeneracy map `s_i : M^{n+1} → M^{n+2}`: duplicates coordinate `i`. -/
def milnorDegen (M : MonoidOps) (n : Nat) (i : Fin (n + 1)) (f : Fin (n + 1) → M.Carrier) :
    Fin (n + 2) → M.Carrier :=
  fun k =>
    if h : k.val ≤ i.val then
      f ⟨k.val, by omega⟩
    else
      f ⟨k.val - 1, by omega⟩

/-- Recursive suffix product `f(n - d) · f(n - d + 1) · ... · f(n)` in a monoid `M`. -/
def suffixProdAux (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) :
    (d : Nat) → d ≤ n → M.Carrier
  | 0, _ => f ⟨n, Nat.lt_succ_self n⟩
  | d + 1, hd =>
    M.mul (f ⟨n - (d + 1), by omega⟩) (suffixProdAux M n f d (by omega))

/-- The general `n`-stage Dold–Lashof to Milnor comparison map `Φ_n : M^{n+1} → M^{n+1}`:
    `(Φ_n(f))_k = f_k · f_{k+1} · ... · f_n`. -/
def dlToMilnor (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) :
    Fin (n + 1) → M.Carrier :=
  fun k => suffixProdAux M n f (n - k.val) (by omega)

/-- The general `n`-stage Milnor to Dold–Lashof inverse map `Ψ_n : G^{n+1} → G^{n+1}` for a group:
    `(Ψ_n(x))_k = x_k · x_{k+1}^{-1}` for `k < n`, and `(Ψ_n(x))_n = x_n`. -/
def milnorToDL (G : GroupOps) (n : Nat) (x : Fin (n + 1) → G.toMonoid.Carrier) :
    Fin (n + 1) → G.toMonoid.Carrier :=
  fun k =>
    if h : k.val < n then
      G.toMonoid.mul (x k) (G.inv (x ⟨k.val + 1, by omega⟩))
    else
      x k

/-- The classifying base projection `p_n^{DL} : E_n^{DL}(M) → B_n^{DL}(M) = M^n`
    dropping the right fiber coordinate `m_n`. -/
def dlBaseProj (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) :
    Fin n → M.Carrier :=
  fun k => f ⟨k.val, by omega⟩

-- ============================================================================
-- Section 1: Pillar 1 — Simplicial Identities & Right M-Equivariance
-- ============================================================================

/-- Pillar 1: For every monoid `M` and every `n : Nat`, both the Dold–Lashof bar construction
    and the Milnor join construction satisfy:
    (1) the simplicial face identities `d_i ∘ d_j = d_{j-1} ∘ d_i` for `i < j`;
    (2) the simplicial face-degeneracy identities `d_i ∘ s_i = id` and `d_{i+1} ∘ s_i = id`;
    (3) right `M`-action laws (`f · 1 = f`, `(f · h1) · h2 = f · (h1 h2)`) and right
        `M`-equivariance of all face and degeneracy maps. -/
def Pillar1SimplicialStructuresAndEquivariance : Prop :=
  (∀ (M : MonoidOps) (n : Nat) (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : i.val < j.val)
      (f : Fin (n + 3) → M.Carrier),
    dlFace M n i (dlFace M (n + 1) j f) =
      dlFace M n ⟨j.val - 1, by omega⟩ (dlFace M (n + 1) ⟨i.val, by omega⟩ f) ∧
    milnorFace M n i (milnorFace M (n + 1) j f) =
      milnorFace M n ⟨j.val - 1, by omega⟩ (milnorFace M (n + 1) ⟨i.val, by omega⟩ f)) ∧
  (∀ (M : MonoidOps) (n : Nat) (i : Fin (n + 1)) (f : Fin (n + 1) → M.Carrier),
    dlFace M n ⟨i.val, by omega⟩ (dlDegen M n i f) = f ∧
    dlFace M n ⟨i.val + 1, by omega⟩ (dlDegen M n i f) = f ∧
    milnorFace M n ⟨i.val, by omega⟩ (milnorDegen M n i f) = f ∧
    milnorFace M n ⟨i.val + 1, by omega⟩ (milnorDegen M n i f) = f) ∧
  (∀ (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) (h1 h2 : M.Carrier),
    dlAct M n f M.one = f ∧
    dlAct M n (dlAct M n f h1) h2 = dlAct M n f (M.mul h1 h2) ∧
    milnorAct M n f M.one = f ∧
    milnorAct M n (milnorAct M n f h1) h2 = milnorAct M n f (M.mul h1 h2)) ∧
  (∀ (M : MonoidOps) (n : Nat) (i : Fin (n + 2)) (f : Fin (n + 2) → M.Carrier) (h : M.Carrier),
    dlFace M n i (dlAct M (n + 1) f h) = dlAct M n (dlFace M n i f) h ∧
    milnorFace M n i (milnorAct M (n + 1) f h) = milnorAct M n (milnorFace M n i f) h) ∧
  (∀ (M : MonoidOps) (n : Nat) (i : Fin (n + 1)) (f : Fin (n + 1) → M.Carrier) (h : M.Carrier),
    dlDegen M n i (dlAct M n f h) = dlAct M (n + 1) (dlDegen M n i f) h ∧
    milnorDegen M n i (milnorAct M n f h) = milnorAct M (n + 1) (milnorDegen M n i f) h)

-- ============================================================================
-- Section 2: Pillar 2 — General n-Stage Comparison Formula Φ_n
-- ============================================================================

/-- Pillar 2: For every monoid `M` and every stage `n : Nat`, the suffix-product map
    `Φ_n = dlToMilnor M n : E_n^{DL}(M) → E_n^{Milnor}(M)`:
    (1) is right `M`-equivariant: `Φ_n(dlAct f h) = milnorAct (Φ_n f) h`;
    (2) commutes with all face maps: `Φ_n(dlFace i f) = milnorFace i (Φ_{n+1} f)`;
    (3) commutes with all degeneracy maps: `Φ_{n+1}(dlDegen i f) = milnorDegen i (Φ_n f)`;
    (4) recovers Dold–Lashof's stage-1 shear formula `(m_0, m_1) ↦ (m_0 · m_1, m_1)` at `n = 1`. -/
def Pillar2GeneralNStageComparisonFormula : Prop :=
  (∀ (M : MonoidOps) (n : Nat) (f : Fin (n + 1) → M.Carrier) (h : M.Carrier),
    dlToMilnor M n (dlAct M n f h) = milnorAct M n (dlToMilnor M n f) h) ∧
  (∀ (M : MonoidOps) (n : Nat) (i : Fin (n + 2)) (f : Fin (n + 2) → M.Carrier),
    dlToMilnor M n (dlFace M n i f) = milnorFace M n i (dlToMilnor M (n + 1) f)) ∧
  (∀ (M : MonoidOps) (n : Nat) (i : Fin (n + 1)) (f : Fin (n + 1) → M.Carrier),
    dlToMilnor M (n + 1) (dlDegen M n i f) = milnorDegen M n i (dlToMilnor M n f)) ∧
  (∀ (M : MonoidOps) (f : Fin 2 → M.Carrier),
    dlToMilnor M 1 f ⟨0, by decide⟩ = M.mul (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) ∧
    dlToMilnor M 1 f ⟨1, by decide⟩ = f ⟨1, by decide⟩)

-- ============================================================================
-- Section 3: Pillar 3 — Group Isomorphism & Base Orbit Identification
-- ============================================================================

/-- Pillar 3: When `M = G` is a group, for every stage `n : Nat`:
    (1) `Φ_n = dlToMilnor G.toMonoid n` and `Ψ_n = milnorToDL G n` are exact two-sided inverses;
    (2) `Ψ_n` is right `G`-equivariant: `Ψ_n(milnorAct x h) = dlAct (Ψ_n x) h`;
    (3) `Ψ_n` is a simplicial morphism commuting with all face and degeneracy maps;
    (4) Base orbit characterization: two Milnor `n`-simplices `x, y : Fin (n + 1) → G` lie in
        the same right `G`-orbit (`∃ h, milnorAct x h = y`) if and only if they have the same
        base projection under `p_n^{DL} ∘ Ψ_n` (i.e., identical consecutive ratios
        `x_k x_{k+1}^{-1} = y_k y_{k+1}^{-1}` for all `k < n`). -/
def Pillar3GroupInverseAndBaseOrbitIdentification : Prop :=
  (∀ (G : GroupOps) (n : Nat) (f : Fin (n + 1) → G.toMonoid.Carrier),
    milnorToDL G n (dlToMilnor G.toMonoid n f) = f) ∧
  (∀ (G : GroupOps) (n : Nat) (x : Fin (n + 1) → G.toMonoid.Carrier),
    dlToMilnor G.toMonoid n (milnorToDL G n x) = x) ∧
  (∀ (G : GroupOps) (n : Nat) (x : Fin (n + 1) → G.toMonoid.Carrier) (h : G.toMonoid.Carrier),
    milnorToDL G n (milnorAct G.toMonoid n x h) = dlAct G.toMonoid n (milnorToDL G n x) h) ∧
  (∀ (G : GroupOps) (n : Nat) (i : Fin (n + 2)) (x : Fin (n + 2) → G.toMonoid.Carrier),
    milnorToDL G n (milnorFace G.toMonoid n i x) = dlFace G.toMonoid n i (milnorToDL G (n + 1) x)) ∧
  (∀ (G : GroupOps) (n : Nat) (x y : Fin (n + 1) → G.toMonoid.Carrier),
    (∃ h : G.toMonoid.Carrier, milnorAct G.toMonoid n x h = y) ↔
    dlBaseProj G.toMonoid n (milnorToDL G n x) = dlBaseProj G.toMonoid n (milnorToDL G n y))

-- ============================================================================
-- Section 4: Pillar 4 — Sharp Monoid-vs-Group Dichotomy & Concrete Witnesses
-- ============================================================================

/-- Additive monoid `(Nat, +, 0)`. -/
def natAddMonoid : MonoidOps where
  Carrier := Nat
  one := 0
  mul := Nat.add
  mul_assoc := Nat.add_assoc
  one_mul := Nat.zero_add
  mul_one := Nat.add_zero

/-- Multiplicative monoid `(Nat, *, 1)`. -/
def natMulMonoid : MonoidOps where
  Carrier := Nat
  one := 1
  mul := Nat.mul
  mul_assoc := Nat.mul_assoc
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one

/-- Pillar 4:
    (1) **Exact Monoid-vs-Group Characterization**: For ANY monoid `M`, the following are
        equivalent:
        (a) Stage-1 comparison `Φ_1 = dlToMilnor M 1` is surjective;
        (b) Every element of `M` has a two-sided inverse (`∀ a, ∃ b, b·a = 1 ∧ a·b = 1`);
        (c) `Φ_n = dlToMilnor M n` is bijective (both injective and surjective) for ALL `n : Nat`.
    (2) **Cancellative Non-Group Witness `(Nat, +, 0)`**: `Φ_1` is injective on `(Nat, +, 0)`
        yet fails to be surjective (no `f : Fin 2 → Nat` maps to `(0, 1)`).
    (3) **Non-Cancellative Non-Group Witness `(Nat, *, 1)`**: `Φ_1` fails BOTH injectivity
        (maps `(0, 0)` and `(1, 0)` to the same tuple `(0, 0)`) AND surjectivity (misses `(1, 0)`). -/
def Pillar4MonoidVsGroupDichotomy : Prop :=
  (∀ M : MonoidOps,
    ((∀ y : Fin 2 → M.Carrier, ∃ f : Fin 2 → M.Carrier, dlToMilnor M 1 f = y) ↔
     (∀ a : M.Carrier, ∃ b : M.Carrier, M.mul b a = M.one ∧ M.mul a b = M.one)) ∧
    ((∀ a : M.Carrier, ∃ b : M.Carrier, M.mul b a = M.one ∧ M.mul a b = M.one) ↔
     (∀ (n : Nat),
       (∀ f g : Fin (n + 1) → M.Carrier, dlToMilnor M n f = dlToMilnor M n g → f = g) ∧
       (∀ y : Fin (n + 1) → M.Carrier, ∃ f : Fin (n + 1) → M.Carrier, dlToMilnor M n f = y)))) ∧
  ((∀ f g : Fin 2 → Nat, dlToMilnor natAddMonoid 1 f = dlToMilnor natAddMonoid 1 g → f = g) ∧
   (∃ y : Fin 2 → Nat, ∀ f : Fin 2 → Nat, dlToMilnor natAddMonoid 1 f ≠ y)) ∧
  ((∃ f g : Fin 2 → Nat, f ≠ g ∧ dlToMilnor natMulMonoid 1 f = dlToMilnor natMulMonoid 1 g) ∧
   (∃ y : Fin 2 → Nat, ∀ f : Fin 2 → Nat, dlToMilnor natMulMonoid 1 f ≠ y))

-- ============================================================================
-- Main Theorem
-- ============================================================================

theorem main :
    Pillar1SimplicialStructuresAndEquivariance ∧
    Pillar2GeneralNStageComparisonFormula ∧
    Pillar3GroupInverseAndBaseOrbitIdentification ∧
    Pillar4MonoidVsGroupDichotomy := by
  sorry

end OMA.S_mo_450443
