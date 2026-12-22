import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Data.Finset.Max

/-!
# MathOverflow 433156: Order Type of Minimal Top Ordinals of Finite Lan-Models in ω₁

Fix `n : ℕ` and let `Lan = {R_0, R_1, ..., R_n}` be a first-order language of binary relation
symbols. Let `M` be a `Lan`-model with underlying set `ω₁`, where `α R_0 β` iff `α < β` and
`R_1, ..., R_n` are arbitrary binary relations on `ω₁` (in the intended model,
`α R_i β ↔ L_α ≺_{Σ_i} L_β`).

Define `S ⊆ ω₁` as the set of ordinals `α < ω₁` such that there exists a non-empty finite
`Lan`-model `A` totally ordered by `R_0`, and `α` is the least ordinal for which there exists a
`Lan`-monomorphism `A → M` sending the `R_0`-largest element of `A` to `α`.

This file formalizes:
1. Universal countability, strict `< ω₁` order-type bound, and boundedness below `ω₁` for EVERY
   `Lan`-model `M` on `ω₁` (under both strong `Lan`-embeddings and injective `Lan`-homomorphisms),
   refuting the naive claim that `otype(S) = ω₁`.
2. Finite-level stratification `S = ⋃_{k ≥ 1} S_k` where each `S_k` (ordinals witnessed by models
   of cardinality `≤ k`) is finite.
3. Lower bounds on `otype(S)`: under finite-level triviality of `R_1, ..., R_n`, every finite
   ordinal lies in `S` so `ω ≤ otype(S)`; under a non-trivial resemblance witness `a < b` with
   `a R_1 b`, `ω + 1 ≤ otype(S)`.
4. A concrete non-degenerate `Lan`-model `M₀` on `ω₁` (`n = 1`) modeling reflexive transitive
   resemblance above `ω`, where `ω + ω ≤ otype(S) < ω₁` and every `m : ℕ` as well as every
   `ω + (m + 1)` belongs to `S` while `ω ∉ S`.
-/

namespace OMA.S_mo_433156

/-- The first uncountable ordinal `ω₁ = (ℵ₁).ord`. -/
noncomputable abbrev Omega1 : Ordinal.{0} := (Cardinal.aleph.{0} 1).ord

/-- The underlying domain `{α : Ordinal // α < ω₁}` of a `Lan`-model on `ω₁`. -/
abbrev Omega1Dom : Type 1 := {α : Ordinal.{0} // α < Omega1}

/-- A `Lan`-model on `ω₁` where `R_0` is `<` and `rel i` interprets `R_{i+1}` (`i : Fin n`). -/
structure LanModel (n : ℕ) where
  rel : Fin n → Omega1Dom → Omega1Dom → Prop

/-- A non-empty finite `Lan`-model totally ordered by `R_0` (represented by `LinearOrder`). -/
structure FinLanModel (n : ℕ) where
  Carrier : Type
  fintype : Fintype Carrier
  nonempty : Nonempty Carrier
  linOrder : LinearOrder Carrier
  rel : Fin n → Carrier → Carrier → Prop

/-- The unique `R_0`-largest element of a non-empty finite `Lan`-model. -/
noncomputable def FinLanModel.top {n : ℕ} (A : FinLanModel n) : A.Carrier :=
  letI := A.fintype
  letI := A.nonempty
  letI := A.linOrder
  Finset.univ.max' Finset.univ_nonempty

/-- A strong `Lan`-embedding `f : A → M` (strictly increasing for `R_0 = (<)` and preserving
    and reflecting all `R_1, ..., R_n`). -/
def IsLanEmbedding {n : ℕ} (M : LanModel n) (A : FinLanModel n)
    (f : A.Carrier → Omega1Dom) : Prop :=
  letI := A.linOrder
  StrictMono f ∧ ∀ (i : Fin n) (x y : A.Carrier), A.rel i x y ↔ M.rel i (f x) (f y)

/-- An injective `Lan`-homomorphism `f : A → M` (strictly increasing for `R_0 = (<)` and
    preserving all `R_1, ..., R_n`). -/
def IsLanHomMono {n : ℕ} (M : LanModel n) (A : FinLanModel n)
    (f : A.Carrier → Omega1Dom) : Prop :=
  letI := A.linOrder
  StrictMono f ∧ ∀ (i : Fin n) (x y : A.Carrier), A.rel i x y → M.rel i (f x) (f y)

/-- The set of ordinals `α < ω₁` that occur as the image of `A.top` under some `Lan`-embedding. -/
def embTopValues {n : ℕ} (M : LanModel n) (A : FinLanModel n) : Set Ordinal.{0} :=
  {γ : Ordinal.{0} | ∃ (f : A.Carrier → Omega1Dom), IsLanEmbedding M A f ∧ (f A.top).1 = γ}

/-- The set of ordinals `α < ω₁` that occur as the image of `A.top` under some injective
    `Lan`-homomorphism. -/
def homTopValues {n : ℕ} (M : LanModel n) (A : FinLanModel n) : Set Ordinal.{0} :=
  {γ : Ordinal.{0} | ∃ (f : A.Carrier → Omega1Dom), IsLanHomMono M A f ∧ (f A.top).1 = γ}

/-- The set `S ⊆ ω₁` of least realizable top ordinals over all finite `Lan`-models (using
    strong `Lan`-embeddings). -/
def minimalTopSetEmb {n : ℕ} (M : LanModel n) : Set Ordinal.{0} :=
  {α : Ordinal.{0} | ∃ A : FinLanModel n, IsLeast (embTopValues M A) α}

/-- The set `S ⊆ ω₁` of least realizable top ordinals over all finite `Lan`-models (using
    injective `Lan`-homomorphisms). -/
def minimalTopSetHom {n : ℕ} (M : LanModel n) : Set Ordinal.{0} :=
  {α : Ordinal.{0} | ∃ A : FinLanModel n, IsLeast (homTopValues M A) α}

/-- The `k`-th finite-cardinality stratum of `minimalTopSetEmb M`: ordinals witnessed by finite
    `Lan`-models of cardinality at most `k`. -/
def minimalTopStratumEmb {n : ℕ} (M : LanModel n) (k : ℕ) : Set Ordinal.{0} :=
  {α : Ordinal.{0} | ∃ A : FinLanModel n, @Fintype.card A.Carrier A.fintype ≤ k ∧
    IsLeast (embTopValues M A) α}

/-- The order type of a subset `S ⊆ Ordinal.{0}` under the induced well-order `<`. -/
noncomputable def ordSetType (S : Set Ordinal.{0}) : Ordinal.{1} :=
  Ordinal.type ((· < ·) : S → S → Prop)

/-- Complete formalization of MathOverflow 433156 on the order type of `S ⊆ ω₁`:
    1. For every `n : ℕ` and every `Lan`-model `M` on `ω₁`, both `minimalTopSetEmb M` and
       `minimalTopSetHom M` are countable, have order type strictly less than `ω₁`, and are
       strictly bounded below `ω₁`.
    2. Finite-level stratification: every stratum `minimalTopStratumEmb M k` is finite, and
       `minimalTopSetEmb M = ⋃ k, minimalTopStratumEmb M k`.
    3. Lower bounds: under finite-level triviality of `R_1, ..., R_n`, every finite ordinal lies
       in `minimalTopSetEmb M` and `ω ≤ otype(S)`; if additionally `n ≥ 1` and `M` has a
       non-trivial `R_1`-resemblance witness `a < b` (with `R_i` reflexive and `≤`-bounded),
       then `ω + 1 ≤ otype(S)`.
    4. Concrete non-degenerate `Lan`-model `M₀` on `ω₁` (`n = 1`): every finite ordinal `m` and
       every `ω + (m + 1)` belongs to `minimalTopSetEmb M₀`, `ω ∉ minimalTopSetEmb M₀`, and
       `ω + ω ≤ otype(minimalTopSetEmb M₀) < ω₁`. -/
theorem main :
    -- Part 1: Universal countability, strict `< ω₁` order type, and boundedness below `ω₁`
    (∀ (n : ℕ) (M : LanModel n),
      (minimalTopSetEmb M).Countable ∧
      ordSetType (minimalTopSetEmb M) < Ordinal.lift.{1, 0} Omega1 ∧
      (∃ β : Ordinal.{0}, β < Omega1 ∧ ∀ α ∈ minimalTopSetEmb M, α < β) ∧
      (minimalTopSetHom M).Countable ∧
      ordSetType (minimalTopSetHom M) < Ordinal.lift.{1, 0} Omega1 ∧
      (∃ β : Ordinal.{0}, β < Omega1 ∧ ∀ α ∈ minimalTopSetHom M, α < β)) ∧
    -- Part 2: Finite-level stratification by model cardinality
    (∀ (n : ℕ) (M : LanModel n),
      (∀ k : ℕ, (minimalTopStratumEmb M k).Finite) ∧
      minimalTopSetEmb M = ⋃ k : ℕ, minimalTopStratumEmb M k) ∧
    -- Part 3: Lower bounds `ω ≤ otype(S)` and resemblance jump `ω + 1 ≤ otype(S)`
    (∀ (n : ℕ) (M : LanModel n),
      (∀ (i : Fin n) (a b : Omega1Dom), a.1 < Ordinal.omega0 → b.1 < Ordinal.omega0 →
        (M.rel i a b ↔ a = b)) →
      (∀ m : ℕ, (m : Ordinal.{0}) ∈ minimalTopSetEmb M) ∧
      Ordinal.omega0.{1} ≤ ordSetType (minimalTopSetEmb M) ∧
      (∀ (hn : 0 < n),
        (∀ (i : Fin n) (a b : Omega1Dom), M.rel i a b → a.1 ≤ b.1) →
        (∀ (i : Fin n) (a : Omega1Dom), M.rel i a a) →
        (∃ a b : Omega1Dom, a.1 < b.1 ∧ M.rel ⟨0, hn⟩ a b) →
        Ordinal.omega0.{1} + 1 ≤ ordSetType (minimalTopSetEmb M))) ∧
    -- Part 4: Concrete non-degenerate `LanModel 1` on `ω₁` with `ω + ω ≤ otype(S) < ω₁`
    (∃ M₀ : LanModel 1,
      (∀ m : ℕ, (m : Ordinal.{0}) ∈ minimalTopSetEmb M₀) ∧
      (Ordinal.omega0.{0} ∉ minimalTopSetEmb M₀) ∧
      (∀ m : ℕ, Ordinal.omega0.{0} + ((m + 1 : ℕ) : Ordinal.{0}) ∈ minimalTopSetEmb M₀) ∧
      Ordinal.omega0.{1} + Ordinal.omega0.{1} ≤ ordSetType (minimalTopSetEmb M₀) ∧
      ordSetType (minimalTopSetEmb M₀) < Ordinal.lift.{1, 0} Omega1) := by
  sorry

end OMA.S_mo_433156
