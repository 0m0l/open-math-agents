import Mathlib.Init

/-!
# MathOverflow 134101: Existence of a Regular Subposet Absorbed by a Collapsing Poset

This file formalizes the core forcing-theoretic structure behind MathOverflow 134101:
regular open algebras `r.o.(P)`, regular embeddings `Q -> r.o.(P)` (subforcing
absorption), forcing projections, chain-condition obstructions, Levy collapse
absorption `Col(ω, D)`, and finite-support product subforcings (generalizing
`Col(ω, <δ)`).

From first principles (using only `Mathlib.Init`), we define:
1. Forcing posets `ForcingPoset`, compatibility, indexed and predicate antichains,
   dense subsets, regular open algebras `RO P` / `ROPos P`, regular embeddings
   `RegularEmbedding`, dense embeddings `DenseEmbedding`, and forcing projections
   `ForcingProjection`.
2. The countable-domain Levy collapse `ColOmega D` (finite partial functions
   `ω ⇀ D`), the dense sequence poset `SeqPoset D`, and finite-support products
   `FinSuppProd Q` of arbitrary families of forcing posets.
3. Four main results bundled in `main`:
   - **Part 1 (Regular Open Algebra & Absorption Infrastructure)**:
     (a) Every forcing poset `P` admits a canonical dense regular embedding into
         `ROPos P`;
     (b) Every forcing projection `π : P → Q` induces a regular embedding
         `Q → ROPos P`;
     (c) Every dense embedding `d : D → P` induces a regular embedding
         `ROPos D → ROPos P` (and composition with a regular embedding into
         `ROPos D` yields a regular embedding into `ROPos P`);
     (d) Regular embeddings preserve chain conditions (`HasCC P K → HasCC Q K`).
   - **Part 2 (Kripke-Levy Absorption Theorem)**:
     For any forcing poset `Q` and any type `D` surjecting onto `Q`, `Q` is
     absorbed by `ColOmega D` (there exists a regular embedding
     `Q → ROPos (ColOmega D)`). Moreover, `ColOmega D` has dense sets forcing a
     total surjection `ω ↠ D` and admits an explicit `D`-indexed antichain.
   - **Part 3 (Finite-Support Product / `Col(ω, <δ)` Absorption)**:
     For any indexed family of forcing posets `Q : I → ForcingPoset`, the
     finite-support product `FinSuppProd Q` admits a forcing projection onto
     (hence regularly absorbs) every factor `Q i`; and whenever `D` surjects onto
     `FinSuppProd Q`, the entire product is absorbed by `ColOmega D`.
   - **Part 4 (Chain-Condition Obstruction & Concrete Separation)**:
     `ColOmega Bool` is absorbed by `ColOmega (Nat → Bool)`, whereas
     `ColOmega (Nat → Bool)` cannot be absorbed by `ColOmega Bool` (proved via
     the c.c.c. obstruction and Cantor diagonalization).
-/

namespace OMA.S_mo_134101

/-! ## 1. Forcing Posets, Antichains, and Regular Open Algebras -/

/-- A forcing poset `(P, ≤, 1)` where `p ≤ q` means `p` extends (is stronger than) `q`. -/
structure ForcingPoset where
  P : Type
  le : P → P → Prop
  le_refl : ∀ p : P, le p p
  le_trans : ∀ {p q r : P}, le p q → le q r → le p r
  top : P
  le_top : ∀ p : P, le p top

/-- Two conditions are compatible if they have a common extension. -/
def Compat (ℙ : ForcingPoset) (p q : ℙ.P) : Prop :=
  ∃ r : ℙ.P, ℙ.le r p ∧ ℙ.le r q

/-- Two conditions are incompatible (`p ⊥ q`) if they have no common extension. -/
def Incompat (ℙ : ForcingPoset) (p q : ℙ.P) : Prop :=
  ¬ Compat ℙ p q

/-- An antichain in `ℙ` is a set of pairwise incompatible conditions. -/
def IsAntichain (ℙ : ForcingPoset) (A : ℙ.P → Prop) : Prop :=
  ∀ p q : ℙ.P, A p → A q → p ≠ q → Incompat ℙ p q

/-- A maximal antichain in `ℙ` is an antichain compatible with every condition. -/
def IsMaxAntichain (ℙ : ForcingPoset) (A : ℙ.P → Prop) : Prop :=
  IsAntichain ℙ A ∧ ∀ p : ℙ.P, ∃ a : ℙ.P, A a ∧ Compat ℙ p a

/-- A `K`-indexed antichain in `ℙ`. -/
def IsIndexedAntichain (ℙ : ForcingPoset) {K : Type} (f : K → ℙ.P) : Prop :=
  ∀ i j : K, i ≠ j → Incompat ℙ (f i) (f j)

/-- `ℙ` satisfies the `K`-chain condition if it admits no `K`-indexed antichain. -/
def HasCC (ℙ : ForcingPoset) (K : Type) : Prop :=
  ¬ ∃ f : K → ℙ.P, IsIndexedAntichain ℙ f

/-- A subset `D` of `ℙ` is dense if every condition has an extension in `D`. -/
def IsDense (ℙ : ForcingPoset) (D : ℙ.P → Prop) : Prop :=
  ∀ p : ℙ.P, ∃ q : ℙ.P, ℙ.le q p ∧ D q

/-- A subset `U` of `ℙ` is downward closed (open in the forcing topology). -/
def DownClosed (ℙ : ForcingPoset) (U : ℙ.P → Prop) : Prop :=
  ∀ p q : ℙ.P, ℙ.le p q → U q → U p

/-- The regularization `int(cl(U))` of a subset `U ⊆ ℙ`: `p ∈ Reg U` iff `U` is
dense below `p`. -/
def Reg (ℙ : ForcingPoset) (U : ℙ.P → Prop) : ℙ.P → Prop :=
  fun p => ∀ q : ℙ.P, ℙ.le q p → ∃ r : ℙ.P, ℙ.le r q ∧ U r

/-- A subset `U ⊆ ℙ` is regular open iff it is downward closed and equals its
regularization. -/
def IsRegOpen (ℙ : ForcingPoset) (U : ℙ.P → Prop) : Prop :=
  DownClosed ℙ U ∧ ∀ p : ℙ.P, Reg ℙ U p → U p

/-- Nonzero elements of the regular open algebra `r.o.(ℙ)` as a forcing poset
ordered by inclusion. -/
def ROPos (ℙ : ForcingPoset) : ForcingPoset where
  P := { U : ℙ.P → Prop // IsRegOpen ℙ U ∧ ∃ p : ℙ.P, U p }
  le := fun U V => ∀ p : ℙ.P, U.val p → V.val p
  le_refl := fun _ _ h => h
  le_trans := fun h1 h2 p hu => h2 p (h1 p hu)
  top := ⟨fun _ => True,
    ⟨⟨fun _ _ _ _ => trivial, fun _ _ => trivial⟩, ⟨ℙ.top, trivial⟩⟩⟩
  le_top := fun _ _ _ => trivial

/-- A regular (complete) embedding `e : ℚ → ℙ` of forcing posets: preserves `≤`,
preserves incompatibility, and sends every maximal antichain of `ℚ` to a subset
with dense downward compatibility in `ℙ` (equivalently, preserves maximal antichains). -/
structure RegularEmbedding (ℚ ℙ : ForcingPoset) where
  toFun : ℚ.P → ℙ.P
  mono : ∀ {q₁ q₂ : ℚ.P}, ℚ.le q₁ q₂ → ℙ.le (toFun q₁) (toFun q₂)
  incompat : ∀ {q₁ q₂ : ℚ.P}, Incompat ℚ q₁ q₂ → Incompat ℙ (toFun q₁) (toFun q₂)
  maxAntichain : ∀ (A : ℚ.P → Prop), IsMaxAntichain ℚ A →
    ∀ p : ℙ.P, ∃ a : ℚ.P, A a ∧ Compat ℙ p (toFun a)

/-- `ℚ` is absorbed by `ℙ` as a subforcing iff there is a regular embedding
`ℚ → r.o.(ℙ)`. -/
def AbsorbedBy (ℚ ℙ : ForcingPoset) : Prop :=
  Nonempty (RegularEmbedding ℚ (ROPos ℙ))

/-- A dense embedding `d : 𝔻 → ℙ`: order-preserving, reflects compatibility, and
has dense image in `ℙ`. -/
structure DenseEmbedding (𝔻 ℙ : ForcingPoset) where
  toFun : 𝔻.P → ℙ.P
  mono : ∀ {a b : 𝔻.P}, 𝔻.le a b → ℙ.le (toFun a) (toFun b)
  compat_reflect : ∀ {a b : 𝔻.P}, Compat ℙ (toFun a) (toFun b) → Compat 𝔻 a b
  dense : ∀ p : ℙ.P, ∃ a : 𝔻.P, ℙ.le (toFun a) p

/-- A forcing projection `π : ℙ → ℚ`: order-preserving, preserves `top`, and
every strengthening `q ≤ π(p)` lifts to a strengthening `p' ≤ p` with `π(p') ≤ q`. -/
structure ForcingProjection (ℙ ℚ : ForcingPoset) where
  toFun : ℙ.P → ℚ.P
  mono : ∀ {p₁ p₂ : ℙ.P}, ℙ.le p₁ p₂ → ℚ.le (toFun p₁) (toFun p₂)
  map_top : toFun ℙ.top = ℚ.top
  lift : ∀ (p : ℙ.P) (q : ℚ.P), ℚ.le q (toFun p) →
    ∃ p' : ℙ.P, ℙ.le p' p ∧ ℚ.le (toFun p') q

/-! ## 2. Levy Collapse `Col(ω, D)` and Finite-Support Products -/

/-- A condition in the countable-domain Levy collapse `Col(ω, D)`: a partial
function `ℕ ⇀ D` with finite support. -/
structure ColCond (D : Type) where
  fn : Nat → Option D
  finite : ∃ B : Nat, ∀ n : Nat, B ≤ n → fn n = none

/-- The Levy collapse forcing poset `Col(ω, D)` ordered by reverse extension. -/
def ColOmega (D : Type) : ForcingPoset where
  P := ColCond D
  le := fun p q => ∀ (n : Nat) (d : D), q.fn n = some d → p.fn n = some d
  le_refl := fun _ _ _ h => h
  le_trans := fun h1 h2 n d h => h1 n d (h2 n d h)
  top := ⟨fun _ => none, ⟨0, fun _ _ => rfl⟩⟩
  le_top := fun _ _ _ h => nomatch h

/-- A condition in the finite-support product `∏^{fin}_{i : I} Q_i`. -/
structure ProdCond {I : Type} (Q : I → ForcingPoset) where
  coord : (i : I) → (Q i).P
  finite : ∃ supp : List I, ∀ i : I, i ∉ supp → coord i = (Q i).top

/-- The finite-support product of an indexed family of forcing posets (generalizing
the Levy collapse `Col(ω, <δ)` as the finite-support product of `Col(ω, α)`). -/
def FinSuppProd {I : Type} (Q : I → ForcingPoset) : ForcingPoset where
  P := ProdCond Q
  le := fun p q => ∀ i : I, (Q i).le (p.coord i) (q.coord i)
  le_refl := fun p i => (Q i).le_refl (p.coord i)
  le_trans := fun h1 h2 i => (Q i).le_trans (h1 i) (h2 i)
  top := ⟨fun i => (Q i).top, ⟨[], fun _ _ => rfl⟩⟩
  le_top := fun p i => (Q i).le_top (p.coord i)

/-! ## 3. Main Theorem -/

/-- Main theorem for MathOverflow 134101:
1. **Regular Open Algebra & Absorption Infrastructure**:
   (a) Canonical dense regular embedding `ℙ → r.o.(ℙ)`;
   (b) Every forcing projection `ℙ → ℚ` induces an absorption `AbsorbedBy ℚ ℙ`;
   (c) Dense embeddings transfer absorption (`AbsorbedBy ℚ 𝔻 → DenseEmbedding 𝔻 ℙ → AbsorbedBy ℚ ℙ`);
   (d) Absorption preserves chain conditions (`AbsorbedBy ℚ ℙ → HasCC ℙ K → HasCC ℚ K`).
2. **Kripke-Levy Absorption Theorem**:
   If `D` surjects onto `ℚ.P`, then `ℚ` is absorbed by `Col(ω, D)`; moreover,
   `Col(ω, D)` forces a total surjection `ω ↠ D` (dense domain and range sets)
   and admits a `D`-indexed antichain.
3. **Finite-Support Product Absorption**:
   Every factor `Q i` is absorbed by `FinSuppProd Q`, and if `D` surjects onto
   `(FinSuppProd Q).P`, then `FinSuppProd Q` is absorbed by `Col(ω, D)`.
4. **Chain-Condition Obstruction & Concrete Separation**:
   `Col(ω, Bool)` is absorbed by `Col(ω, ℕ → Bool)`, whereas `Col(ω, ℕ → Bool)`
   is not absorbed by `Col(ω, Bool)`. -/
theorem main :
    -- Part 1: Regular open algebra and absorption infrastructure
    ((∀ ℙ : ForcingPoset, AbsorbedBy ℙ ℙ) ∧
     (∀ ℙ ℚ : ForcingPoset, Nonempty (ForcingProjection ℙ ℚ) → AbsorbedBy ℚ ℙ) ∧
     (∀ ℚ 𝔻 ℙ : ForcingPoset,
        AbsorbedBy ℚ 𝔻 → Nonempty (DenseEmbedding 𝔻 ℙ) → AbsorbedBy ℚ ℙ) ∧
     (∀ (ℚ ℙ : ForcingPoset) (K : Type),
        AbsorbedBy ℚ ℙ → HasCC ℙ K → HasCC ℚ K)) ∧
    -- Part 2: Kripke-Levy absorption theorem and collapse properties of Col(ω, D)
    ((∀ (ℚ : ForcingPoset) (D : Type) (φ : D → ℚ.P),
        (∀ q : ℚ.P, ∃ d : D, φ d = q) → AbsorbedBy ℚ (ColOmega D)) ∧
     (∀ (D : Type) (d : D), IsDense (ColOmega D) (fun (p : ColCond D) => ∃ n : Nat, p.fn n = some d)) ∧
     (∀ (D : Type), Nonempty D → ∀ n : Nat,
        IsDense (ColOmega D) (fun (p : ColCond D) => ∃ d : D, p.fn n = some d)) ∧
     (∀ D : Type, ∃ f : D → (ColOmega D).P, IsIndexedAntichain (ColOmega D) f)) ∧
    -- Part 3: Finite-support product subforcing absorption
    ((∀ (I : Type) (Q : I → ForcingPoset) (i : I),
        AbsorbedBy (Q i) (FinSuppProd Q)) ∧
     (∀ (I : Type) (Q : I → ForcingPoset) (D : Type) (φ : D → (FinSuppProd Q).P),
        (∀ p : (FinSuppProd Q).P, ∃ d : D, φ d = p) →
          AbsorbedBy (FinSuppProd Q) (ColOmega D))) ∧
    -- Part 4: Concrete separation via c.c.c. obstruction and Cantor's theorem
    (AbsorbedBy (ColOmega Bool) (ColOmega (Nat → Bool)) ∧
     ¬ AbsorbedBy (ColOmega (Nat → Bool)) (ColOmega Bool)) := by
  sorry

end OMA.S_mo_134101
