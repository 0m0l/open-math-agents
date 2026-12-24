import Mathlib

/-!
# Order-Type Equivalence, Interval Partition, and Set Version of the Jump Free Theorem

Source: https://arxiv.org/abs/2404.00468
Claims formalized:
- Definition 2.2 (`def:ordtypeqv`) and the remark immediately following it:
  order-type equivalence `ot` is an equivalence relation on `ℕ^k`, and the number of
  equivalence classes is bounded by `k^k` (and strictly less than `k^k` for `k ≥ 2`).
- Definitions 2.3–2.6 (`def:fldreflfncs`, `def:tk`, `def:fulljump`, `def:regreg`) and
  Definitions 3.1–3.2 (`def:fncblocks`, `def:collections of sets`):
  the three intervals `I₀ = [0, min E)`, `I₁ = [min E, min x)`, `I₂ = [min x, ∞)`
  partition `ℕ` for every `x ∈ E^k` (nonempty finite `E ⊆ ℕ`, `k ≥ 1`), and if `f` is
  regressively regular over `E^k` then `f(x) ∉ I₁(x)` for every `x ∈ E^k`.
- Theorem 3.3 (`thm:polyprop`, Jump Free Theorem Set Version):
  assuming Friedman's Jump Free Theorem (`thm:jumpfree`) for a full, jump-free family
  `S ⊆ T(k)` (`k ≥ 2`, `p ≥ 2`), there exist `(D, f) ∈ S` and `E ⊆ ℕ` with `|E| = p`
  and `E^k ⊆ D` such that `F(f̂) = H(f̂)` for any bijections `γ₀, γ₁, γ₂ : ℕ ≃ ℤ`.

Conventions mapped to Mathlib:
- `ℕ^k` is `Fin k → ℕ`; finite domains `D` are `Finset (Fin k → ℕ)`; `E^k` is
  `Fintype.piFinset (fun _ : Fin k => E)`.
- `min(x)` and `max(x)` on `Fin k → ℕ` (`k ≥ 1`) are `Finset.univ.inf'` and
  `Finset.univ.sup'` over `x` mapped on `Finset.univ`.
- In Definition 3.2, the paper writes `image(f̂) ∩ I_i^k = {f̂(x) | x ∈ I_i^k}` where
  `I_i^k` depends on `x`; we formalize this pointwise as
  `{n : ℕ | ∃ x ∈ cubePow E, f x = n ∧ n ∈ I_i(x)}`.

Not stated:
- Theorem 2.7 (`thm:jumpfree`), which the paper states is independent of ZFC and
  proved using large cardinals, is taken as an explicit hypothesis rather than proved.
- Corollary 3.4 (`cor:subsum`, polynomial-time subset-sum complexity equivalence) is
  not stated.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2404_00468

def orderEquiv {k : ℕ} (x y : Fin k → ℕ) : Prop :=
  (∀ i j : Fin k, x i < x j ↔ y i < y j) ∧ (∀ i j : Fin k, x i = x j ↔ y i = y j)

def otSetoid (k : ℕ) : Setoid (Fin k → ℕ) where
  r := orderEquiv
  iseqv :=
    { refl := fun _ => ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
      symm := fun h => ⟨fun i j => (h.1 i j).symm, fun i j => (h.2 i j).symm⟩
      trans := fun h1 h2 => ⟨fun i j => (h1.1 i j).trans (h2.1 i j),
        fun i j => (h1.2 i j).trans (h2.2 i j)⟩ }

def cubePow {k : ℕ} (E : Finset ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset (fun _ : Fin k => E)

def fieldOf {k : ℕ} (D : Finset (Fin k → ℕ)) : Set ℕ :=
  {n : ℕ | ∃ x ∈ D, ∃ i : Fin k, x i = n}

def IsReflexive {k : ℕ} (D : Finset (Fin k → ℕ)) (f : (Fin k → ℕ) → ℕ) : Prop :=
  ∀ x ∈ D, f x ∈ fieldOf D

def tupleMin {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℕ) : ℕ :=
  (Finset.univ.image x).min' (by
    exact Finset.Nonempty.image ⟨⟨0, hk⟩, Finset.mem_univ _⟩ x)

def tupleMax {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℕ) : ℕ :=
  (Finset.univ.image x).max' (by
    exact Finset.Nonempty.image ⟨⟨0, hk⟩, Finset.mem_univ _⟩ x)

abbrev Family (k : ℕ) := Set (Finset (Fin k → ℕ) × ((Fin k → ℕ) → ℕ))

def InTk (k : ℕ) (S : Family k) : Prop :=
  ∀ p ∈ S, IsReflexive p.1 p.2

def IsFull (k : ℕ) (S : Family k) : Prop :=
  ∀ D : Finset (Fin k → ℕ), ∃ f : (Fin k → ℕ) → ℕ, (D, f) ∈ S

def IsJumpFree {k : ℕ} (hk : 1 ≤ k) (S : Family k) : Prop :=
  ∀ A B : Finset (Fin k → ℕ), ∀ fA fB : (Fin k → ℕ) → ℕ, ∀ x : Fin k → ℕ,
    (A, fA) ∈ S → (B, fB) ∈ S → x ∈ A → x ∈ B →
    (∀ z ∈ A, tupleMax hk z < tupleMax hk x → z ∈ B) →
    (∀ y ∈ A, tupleMax hk y < tupleMax hk x → fA y = fB y) →
    fB x ≤ fA x

def IsRegressivelyRegular {k : ℕ} (hk : 1 ≤ k) (D : Finset (Fin k → ℕ))
    (f : (Fin k → ℕ) → ℕ) (E : Finset ℕ) (hE : E.Nonempty) : Prop :=
  cubePow E ⊆ D ∧
  ∀ x ∈ cubePow E,
    (∀ a ∈ cubePow E, ∀ b ∈ cubePow E,
      orderEquiv a x → orderEquiv b x → f a = f b ∧ f a < E.min' hE) ∨
    (∀ a ∈ cubePow E, orderEquiv a x → tupleMin hk a ≤ f a)

def I0 (E : Finset ℕ) (hE : E.Nonempty) : Set ℕ :=
  {n : ℕ | n < E.min' hE}

def I1 {k : ℕ} (hk : 1 ≤ k) (E : Finset ℕ) (hE : E.Nonempty) (x : Fin k → ℕ) : Set ℕ :=
  {n : ℕ | E.min' hE ≤ n ∧ n < tupleMin hk x}

def I2 {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℕ) : Set ℕ :=
  {n : ℕ | tupleMin hk x ≤ n}

def hitI0 {k : ℕ} (E : Finset ℕ) (hE : E.Nonempty) (f : (Fin k → ℕ) → ℕ) : Set ℕ :=
  {n : ℕ | ∃ x ∈ cubePow E, f x = n ∧ n ∈ I0 E hE}

def hitI1 {k : ℕ} (hk : 1 ≤ k) (E : Finset ℕ) (hE : E.Nonempty) (f : (Fin k → ℕ) → ℕ) : Set ℕ :=
  {n : ℕ | ∃ x ∈ cubePow E, f x = n ∧ n ∈ I1 hk E hE x}

def hitI2 {k : ℕ} (hk : 1 ≤ k) (E : Finset ℕ) (f : (Fin k → ℕ) → ℕ) : Set ℕ :=
  {n : ℕ | ∃ x ∈ cubePow E, f x = n ∧ n ∈ I2 hk x}

def Fset {k : ℕ} (hk : 1 ≤ k) (g0 g1 g2 : ℕ ≃ ℤ)
    (E : Finset ℕ) (hE : E.Nonempty) (f : (Fin k → ℕ) → ℕ) : Set ℤ :=
  g0 '' hitI0 E hE f ∪ g1 '' hitI1 hk E hE f ∪ g2 '' hitI2 hk E f

def Hset {k : ℕ} (hk : 1 ≤ k) (g0 g2 : ℕ ≃ ℤ)
    (E : Finset ℕ) (hE : E.Nonempty) (f : (Fin k → ℕ) → ℕ) : Set ℤ :=
  g0 '' hitI0 E hE f ∪ g2 '' hitI2 hk E f

def MainClaim : Prop :=
  (∀ k : ℕ, Finite (Quotient (otSetoid k)) ∧ Nat.card (Quotient (otSetoid k)) ≤ k ^ k) ∧
  (∀ k : ℕ, 2 ≤ k → Nat.card (Quotient (otSetoid k)) < k ^ k) ∧
  (∀ (k : ℕ) (hk : 1 ≤ k) (E : Finset ℕ) (hE : E.Nonempty) (x : Fin k → ℕ),
    x ∈ cubePow E →
    Disjoint (I0 E hE) (I1 hk E hE x) ∧
    Disjoint (I0 E hE) (I2 hk x) ∧
    Disjoint (I1 hk E hE x) (I2 hk x) ∧
    I0 E hE ∪ I1 hk E hE x ∪ I2 hk x = Set.univ) ∧
  (∀ (k : ℕ) (hk : 1 ≤ k) (D : Finset (Fin k → ℕ)) (f : (Fin k → ℕ) → ℕ)
    (E : Finset ℕ) (hE : E.Nonempty),
    IsRegressivelyRegular hk D f E hE →
    ∀ x ∈ cubePow E, f x ∉ I1 hk E hE x) ∧
  (∀ (k : ℕ) (hk : 2 ≤ k) (p : ℕ), 2 ≤ p →
    ∀ (S : Family k), InTk k S → IsFull k S → IsJumpFree (by omega : 1 ≤ k) S →
    (∃ (D : Finset (Fin k → ℕ)) (f : (Fin k → ℕ) → ℕ) (E : Finset ℕ) (hE : E.Nonempty),
      (D, f) ∈ S ∧ E.card = p ∧ IsRegressivelyRegular (by omega : 1 ≤ k) D f E hE) →
    ∀ (g0 g1 g2 : ℕ ≃ ℤ),
    ∃ (D : Finset (Fin k → ℕ)) (f : (Fin k → ℕ) → ℕ) (E : Finset ℕ) (hE : E.Nonempty),
      (D, f) ∈ S ∧ E.card = p ∧ cubePow E ⊆ D ∧
      Fset (by omega : 1 ≤ k) g0 g1 g2 E hE f = Hset (by omega : 1 ≤ k) g0 g2 E hE f)

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2404_00468
