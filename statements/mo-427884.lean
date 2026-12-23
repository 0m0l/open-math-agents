import Mathlib.Init

/-!
# mo-427884: Universes from sets of logical relations

Formalization of the definitions and core structural, computability, hierarchy,
and affine-plane collinearity results for the logical-relation universes
`Univ(R)` and `Univ(R)_{n1, n2}`:

1. **General closure & irreducibility theory**: For any relation system `R` on
   an index set `I` and structure `L`, every simplification `d` of `c` is
   entailed by `c` and contained in the maximal simplification `maxSimp R c`;
   every singleton `{r}` belongs to `Univ(R)`; and any interesting configuration
   `c` with witness `r` is minimal in the sense that every proper subset
   `c' ⊊ c` entailing `{r}` is already equivalent to `c`.
2. **Exact finite simplification & constructive computability**: For any finite
   relation system `FinRelSystem N I L`, simplification coincides exactly with
   containment in `maxSimp` (both for `FinConf N` and via `maskConf` in
   `RelSystem`), and any sound-and-complete entailment decider yields
   constructive sound-and-complete deciders for `FinIsInteresting` and
   `FinUnivHier` at all `n1, n2 ≥ 1`.
3. **Inductive hierarchy monotonicity, collapse & exhaustion**: For all
   `n1 ≥ 1` and `t ≥ 1`, `UnivHier R n1 t ⊆ UnivHier R n1 (t + 1) ⊆ Univ R`;
   at `n1 = 1` the hierarchy collapses (`UnivHier R 1 t = UnivHier R 1 1`);
   and for finite `R` of size `N`, `n1 ≥ N` already recovers all of `Univ R`
   at stage `1`.
4. **Affine-plane collinearity geometry over `Int × Int`**:
   - For the 4-point collinearity-transitivity system `GeoColSystem`
     (`x₀ ≠ x₁`, `col(x₀, x₁, x₂)`, `col(x₀, x₁, x₃)`, `col(x₀, x₂, x₃)`),
     the 3-relation premise `geoPremise` entails `col(x₀, x₂, x₃)`, lies in
     `Univ GeoColSystem`, lies in `UnivHier GeoColSystem 3 1`, yet fails to
     lie in `UnivHier GeoColSystem 2 t` for EVERY `t ≥ 1` (strict
     incompleteness of the inductive approximation).
   - For the full 3-point collinearity system `Col3System` on all `27` triples
     of `Fin 3`, entailment, `FinIsInteresting`, and `FinUnivHier` are
     explicitly and unconditionally decidable without an oracle.
-/

namespace OMA.S_mo_427884

/-- A system of `I`-indexed relations over a universe `L`. -/
structure RelSystem (I L : Type) where
  Rel : Type
  holds : Rel → (I → L) → Prop

/-- Definition 1: An `R`-configuration is a subset of `R`. -/
def Conf {I L : Type} (R : RelSystem I L) : Type :=
  R.Rel → Prop

/-- Singleton configuration `{r}`. -/
def singleton {I L : Type} {R : RelSystem I L} (r : R.Rel) : Conf R :=
  fun r' => r' = r

/-- Strict subset relation `c' ⊊ c` on configurations. -/
def ProperSub {I L : Type} {R : RelSystem I L} (c' c : Conf R) : Prop :=
  (∀ r, c' r → c r) ∧ ∃ r0, c r0 ∧ ¬ c' r0

/-- Definition 2: Logical entailment `c ⇒ d` over all `I`-tuples in `L`. -/
def Entails {I L : Type} (R : RelSystem I L) (c d : Conf R) : Prop :=
  ∀ x : I → L, (∀ r, c r → R.holds r x) → ∀ r', d r' → R.holds r' x

/-- Logical equivalence `c ⇔ d`. -/
def Equiv {I L : Type} (R : RelSystem I L) (c d : Conf R) : Prop :=
  Entails R c d ∧ Entails R d c

/-- Definition 3: `d` is a simplification of `c` if `d = ⋃_{i < l} d_i` for
    proper subconfigurations `c_i ⊊ c` with `c_i ⇒ d_i`. -/
def IsSimp {I L : Type} (R : RelSystem I L) (c d : Conf R) : Prop :=
  ∃ (l : Nat) (cs ds : Fin l → Conf R),
    (∀ i, ProperSub (cs i) c) ∧
    (∀ i, Entails R (cs i) (ds i)) ∧
    (∀ r, d r ↔ ∃ i, ds i r)

/-- Maximal simplification `⋃_{c' ⊊ c} cl(c')` of a configuration `c`. -/
def maxSimp {I L : Type} (R : RelSystem I L) (c : Conf R) : Conf R :=
  fun r => ∃ c' : Conf R, ProperSub c' c ∧ Entails R c' (singleton r)

/-- Definition 4: `c` is interesting (`c ∈ Univ(R)`) if there exists `r ∈ R`
    with `c ⇒ {r}` such that every simplification `d` of `c` entailing `{r}`
    is equivalent to `c`. -/
def IsInteresting {I L : Type} (R : RelSystem I L) (c : Conf R) : Prop :=
  ∃ r : R.Rel,
    Entails R c (singleton r) ∧
    ∀ d : Conf R, IsSimp R c d → Entails R d (singleton r) → Equiv R d c

/-- A configuration has cardinality at most `n` if it is covered by a family of
    `k ≤ n` elements. -/
def HasCardLe {I L : Type} {R : RelSystem I L} (c : Conf R) (n : Nat) : Prop :=
  ∃ (k : Nat) (f : Fin k → R.Rel), k ≤ n ∧ ∀ r, c r → ∃ i : Fin k, f i = r

/-- Definition 5: The inductive hierarchy `Univ(R)_{n1, n2}` of interesting
    configurations built from size `≤ n1` interesting configurations by unions
    of at most `n1` configurations at each stage. -/
def UnivHier {I L : Type} (R : RelSystem I L) (n1 : Nat) : Nat → Conf R → Prop
  | 0, _ => False
  | 1, c => HasCardLe c n1 ∧ IsInteresting R c
  | t + 2, c =>
      (∃ (m : Nat) (cs : Fin m → Conf R),
        1 ≤ m ∧ m ≤ n1 ∧
        (∀ i, UnivHier R n1 (t + 1) (cs i)) ∧
        (∀ r, c r ↔ ∃ i, cs i r)) ∧
      IsInteresting R c

/-- A finite relation system indexed by `Fin N`. -/
structure FinRelSystem (N : Nat) (I L : Type) where
  holds : Fin N → (I → L) → Prop

/-- Coercion from a finite relation system to a general `RelSystem`. -/
def FinRelSystem.toRelSystem {N : Nat} {I L : Type}
    (R : FinRelSystem N I L) : RelSystem I L where
  Rel := Fin N
  holds := R.holds

/-- Computable finite configuration on `Fin N` as a boolean indicator. -/
def FinConf (N : Nat) : Type :=
  Fin N → Bool

/-- View a boolean indicator `FinConf N` as a `Prop`-valued `Conf`. -/
def maskConf {N : Nat} {I L : Type} {R : FinRelSystem N I L}
    (c : FinConf N) : Conf R.toRelSystem :=
  fun r => c r = true

/-- Finite singleton indicator `{r}`. -/
def finSingleton {N : Nat} (r : Fin N) : FinConf N :=
  fun r' => decide (r' = r)

/-- Strict subset on `FinConf N`. -/
def FinProperSub {N : Nat} (c' c : FinConf N) : Prop :=
  (∀ r, c' r = true → c r = true) ∧ ∃ r0, c r0 = true ∧ c' r0 = false

/-- Entailment on `FinConf N`. -/
def FinEntails {N : Nat} {I L : Type} (R : FinRelSystem N I L)
    (c d : FinConf N) : Prop :=
  Entails R.toRelSystem (maskConf c) (maskConf d)

/-- Equivalence on `FinConf N`. -/
def FinEquiv {N : Nat} {I L : Type} (R : FinRelSystem N I L)
    (c d : FinConf N) : Prop :=
  FinEntails R c d ∧ FinEntails R d c

/-- Simplification on `FinConf N` (Definition 3 over finite subsets). -/
def FinIsSimp {N : Nat} {I L : Type} (R : FinRelSystem N I L)
    (c d : FinConf N) : Prop :=
  ∃ (l : Nat) (cs ds : Fin l → FinConf N),
    (∀ i, FinProperSub (cs i) c) ∧
    (∀ i, FinEntails R (cs i) (ds i)) ∧
    (∀ r, d r = true ↔ ∃ i, ds i r = true)

/-- Interestingness on `FinConf N` (Definition 4 over finite subsets). -/
def FinIsInteresting {N : Nat} {I L : Type} (R : FinRelSystem N I L)
    (c : FinConf N) : Prop :=
  ∃ r : Fin N,
    FinEntails R c (finSingleton r) ∧
    ∀ d : FinConf N, FinIsSimp R c d → FinEntails R d (finSingleton r) → FinEquiv R d c

/-- Exact element count of a `FinConf N`. -/
def finCard {N : Nat} (c : FinConf N) : Nat :=
  (List.finRange N).countP (fun r => c r)

/-- Inductive hierarchy `Univ(R)_{n1, n2}` on `FinConf N` (Definition 5). -/
def FinUnivHier {N : Nat} {I L : Type} (R : FinRelSystem N I L)
    (n1 : Nat) : Nat → FinConf N → Prop
  | 0, _ => False
  | 1, c => finCard c ≤ n1 ∧ FinIsInteresting R c
  | t + 2, c =>
      (∃ (m : Nat) (cs : Fin m → FinConf N),
        1 ≤ m ∧ m ≤ n1 ∧
        (∀ i, FinUnivHier R n1 (t + 1) (cs i)) ∧
        (∀ r, c r = true ↔ ∃ i, cs i r = true)) ∧
      FinIsInteresting R c

/-- Collinearity of three points in the affine plane `Int × Int`. -/
def colPoints (p q r : Int × Int) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)

/-- Concrete 4-point affine-plane collinearity-transitivity relation system:
    `r0`: `x0 ≠ x1`, `r1`: `col(x0, x1, x2)`, `r2`: `col(x0, x1, x3)`,
    `r3`: `col(x0, x2, x3)`. -/
def GeoColSystem : FinRelSystem 4 (Fin 4) (Int × Int) where
  holds r x :=
    match r.val with
    | 0 => x ⟨0, by decide⟩ ≠ x ⟨1, by decide⟩
    | 1 => colPoints (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨2, by decide⟩)
    | 2 => colPoints (x ⟨0, by decide⟩) (x ⟨1, by decide⟩) (x ⟨3, by decide⟩)
    | _ => colPoints (x ⟨0, by decide⟩) (x ⟨2, by decide⟩) (x ⟨3, by decide⟩)

/-- The 3-relation premise `{r0, r1, r2}` in `GeoColSystem`. -/
def geoPremise : Conf GeoColSystem.toRelSystem :=
  fun r => r.val < 3

/-- The conclusion relation `r3 = col(x0, x2, x3)` in `GeoColSystem`. -/
def geoConclusion : Fin 4 :=
  ⟨3, by decide⟩

/-- Full 3-point affine-plane collinearity system on all `27` ordered triples
    of `Fin 3` over `Int × Int`. -/
def Col3System : FinRelSystem 27 (Fin 3) (Int × Int) where
  holds k x :=
    let i : Fin 3 := if h : k.val / 9 < 3 then ⟨k.val / 9, h⟩ else ⟨0, by decide⟩
    let j : Fin 3 := if h : (k.val / 3) % 3 < 3 then ⟨(k.val / 3) % 3, h⟩ else ⟨0, by decide⟩
    let m : Fin 3 := if h : k.val % 3 < 3 then ⟨k.val % 3, h⟩ else ⟨0, by decide⟩
    colPoints (x i) (x j) (x m)

/-- Main theorem for `mo-427884` (*Universes from sets of logical relations*):
    1. General closure-operator characterization of simplifications, singleton
       universality, and minimality of interesting configurations.
    2. Exact finite simplification bridge and constructive computability of
       `FinIsInteresting` and `FinUnivHier` from any entailment decider.
    3. Monotonicity, `n1 = 1` collapse, and `n1 ≥ N` exhaustion of `UnivHier`.
    4. Affine-plane collinearity realization: `geoPremise ∈ Univ(GeoColSystem)`
       with strict incompleteness `geoPremise ∉ UnivHier GeoColSystem 2 t` for
       all `t ≥ 1` (sharp threshold at `n1 = 3`), plus unconditional
       computability of `Col3System`. -/
theorem main :
    -- Part 1: General structural theory of simplifications and Univ(R)
    (∀ (I L : Type) (R : RelSystem I L),
      (∀ c d, IsSimp R c d → Entails R c d ∧ ∀ r, d r → maxSimp R c r) ∧
      (∀ r : R.Rel, IsInteresting R (singleton r)) ∧
      (∀ c r, Entails R c (singleton r) →
        (∀ d, IsSimp R c d → Entails R d (singleton r) → Equiv R d c) →
        ∀ c', ProperSub c' c → Entails R c' (singleton r) → Equiv R c' c)) ∧
    -- Part 2: Finite simplification equivalence and constructive decidability
    (∀ (N : Nat) (I L : Type) (R : FinRelSystem N I L),
      (∀ c d : FinConf N,
        IsSimp R.toRelSystem (maskConf c) (maskConf d) ↔ FinIsSimp R c d) ∧
      (∀ decEnt : FinConf N → FinConf N → Bool,
        (∀ a b, decEnt a b = true ↔ FinEntails R a b) →
        (∃ decInt : FinConf N → Bool,
          ∀ c, decInt c = true ↔ FinIsInteresting R c) ∧
        (∀ n1 n2, 1 ≤ n1 → 1 ≤ n2 →
          ∃ decH : FinConf N → Bool,
            ∀ c, decH c = true ↔ FinUnivHier R n1 n2 c))) ∧
    -- Part 3: Inductive hierarchy monotonicity, collapse, and exhaustion
    ((∀ (I L : Type) (R : RelSystem I L) (n1 t : Nat) (c : Conf R),
        1 ≤ n1 → 1 ≤ t → UnivHier R n1 t c →
          UnivHier R n1 (t + 1) c ∧ IsInteresting R c) ∧
     (∀ (I L : Type) (R : RelSystem I L) (t : Nat) (c : Conf R),
        1 ≤ t → (UnivHier R 1 t c ↔ UnivHier R 1 1 c)) ∧
     (∀ (N : Nat) (I L : Type) (R : FinRelSystem N I L) (n1 : Nat)
        (c : Conf R.toRelSystem),
        N ≤ n1 → (UnivHier R.toRelSystem n1 1 c ↔ IsInteresting R.toRelSystem c))) ∧
    -- Part 4: Affine-plane collinearity geometry over Int × Int
    ((Entails GeoColSystem.toRelSystem geoPremise (singleton geoConclusion) ∧
      IsInteresting GeoColSystem.toRelSystem geoPremise ∧
      UnivHier GeoColSystem.toRelSystem 3 1 geoPremise ∧
      ∀ t, 1 ≤ t → ¬ UnivHier GeoColSystem.toRelSystem 2 t geoPremise) ∧
     (∃ decEnt : FinConf 27 → FinConf 27 → Bool,
        ∀ a b, decEnt a b = true ↔ FinEntails Col3System a b) ∧
     (∃ decInt : FinConf 27 → Bool,
        ∀ c, decInt c = true ↔ FinIsInteresting Col3System c) ∧
     (∀ n1 n2, 1 ≤ n1 → 1 ≤ n2 →
        ∃ decH : FinConf 27 → Bool,
          ∀ c, decH c = true ↔ FinUnivHier Col3System n1 n2 c)) := by
  sorry

end OMA.S_mo_427884
