import Mathlib

/-!
# Braided monoidal tangle functors and Khovanov homology: the Kauffman-bracket R-matrix relations

Source: https://mathoverflow.net/questions/358875
Question (quoted): "For example in the Reshetekhin and Turaev set up, they have a braided monoidal functor from
tangles to $Rep(U_q(sl_2))$. Sending points/tangles to representations/intertwiners ... Are there any examples of
tangle invariants coming from a braided monoidal functor but give something on the level of khovanov homology
(or something that "decategorifies" to the Jones Polynomial)?"

Proved here: over any field `K` with `A ≠ 0`, put `V = K²` (basis indexed by `Fin 2`), the cup
`cup = A·e₀⊗e₁ − A⁻¹·e₁⊗e₀`, the cap `cap(e₀⊗e₁) = −A`, `cap(e₁⊗e₀) = A⁻¹` (other basis pairs ↦ 0),
the Temperley–Lieb element `e = cup ∘ cap` on `V ⊗ V`, the crossing `R = A·1 + A⁻¹·e` and
`R' = A⁻¹·1 + A·e`. Then
(1) both zigzag (snake) identities hold;
(2) a closed loop evaluates to `cap ∘ cup = −A² − A⁻²`;
(3) Reidemeister II: `R * R' = 1` and `R' * R = 1`;
(4) Reidemeister III: the Yang–Baxter equation `R₁₂ R₂₃ R₁₂ = R₂₃ R₁₂ R₂₃` on `V ⊗ V ⊗ V`;
(5) sliding a strand through a cap: `(1 ⊗ cap)(R ⊗ 1) = (cap ⊗ 1)(1 ⊗ R')` as maps `V⊗V⊗V → V`;
(6) Reidemeister I up to framing: closing one strand of `R` (resp. `R'`) with a cup and a cap gives
    `−A³ · 1` (resp. `−A⁻³ · 1`) on `V`.
Relation to the question: a model case of the decategorified setting the post cites — the Kauffman-bracket
(Temperley–Lieb) version of the Reshetikhin–Turaev assignment for the vector representation of `U_q(sl₂)`
(up to sign conventions, `q = −A^{±2}`), checked on generators: (1)–(6) are some of the local relations a braided
(framed) tangle functor must satisfy (only one orientation of the strand-through-cap move is checked), and `−A³`
is the framing factor removed in passing from the bracket to the Jones polynomial. It is background for the
question, not an answer to it.
Not settled here: the question itself (whether Khovanov's functor-valued tangle invariants, or some other
categorification of the Jones polynomial, come from a braided monoidal 2-functor); the comment on the post says
the answer is "not a braided monoidal functor", with the 2-categorical version open. We also do not prove that
these relations present the tangle category, nor the link with `U_q(sl₂)`.
Modelling choices: linear maps are matrices; `V ⊗ V` is indexed by `Fin 2 × Fin 2` and `V ⊗ V ⊗ V` by
`Fin 2 × (Fin 2 × Fin 2)`; `X ⊗ 1` and `1 ⊗ X` are written out entrywise (`tensL`, `tensR`); matrices act on
column vectors, so a composite `f ∘ g` is the product `f * g`. Field coefficients with `A ≠ 0` stand in for
Laurent polynomials `ℤ[A, A⁻¹]` (e.g. take `K = ℚ(A)`).
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_358875

/-- Coefficients of the cup `K → V ⊗ V`: `cup = A·e₀⊗e₁ − A⁻¹·e₁⊗e₀`. -/
def cup {K : Type*} [Field K] (A : K) (a b : Fin 2) : K :=
  if a = 0 ∧ b = 1 then A else if a = 1 ∧ b = 0 then -A⁻¹ else 0

/-- Values of the cap `V ⊗ V → K` on basis vectors: `cap(e₀⊗e₁) = −A`, `cap(e₁⊗e₀) = A⁻¹`. -/
def cap {K : Type*} [Field K] (A : K) (a b : Fin 2) : K :=
  if a = 0 ∧ b = 1 then -A else if a = 1 ∧ b = 0 then A⁻¹ else 0

/-- The Temperley–Lieb element `e = cup ∘ cap` on `V ⊗ V`. -/
def tl {K : Type*} [Field K] (A : K) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  fun p q => cup A p.1 p.2 * cap A q.1 q.2

/-- The positive crossing (Kauffman bracket): `R = A·1 + A⁻¹·e`. -/
def crossing {K : Type*} [Field K] (A : K) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  A • 1 + A⁻¹ • tl A

/-- The negative crossing: `R' = A⁻¹·1 + A·e`. -/
def crossingInv {K : Type*} [Field K] (A : K) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K :=
  A⁻¹ • 1 + A • tl A

/-- `X ⊗ 1` on `V ⊗ V ⊗ V` (acting on the first two factors). -/
def tensL {K : Type*} [Field K] (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) :
    Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) K :=
  fun p q => X (p.1, p.2.1) (q.1, q.2.1) * (1 : Matrix (Fin 2) (Fin 2) K) p.2.2 q.2.2

/-- `1 ⊗ X` on `V ⊗ V ⊗ V` (acting on the last two factors). -/
def tensR {K : Type*} [Field K] (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) :
    Matrix (Fin 2 × (Fin 2 × Fin 2)) (Fin 2 × (Fin 2 × Fin 2)) K :=
  fun p q => (1 : Matrix (Fin 2) (Fin 2) K) p.1 q.1 * X p.2 q.2

/-- `1 ⊗ cap : V ⊗ V ⊗ V → V`. -/
def capRight {K : Type*} [Field K] (A : K) : Matrix (Fin 2) (Fin 2 × (Fin 2 × Fin 2)) K :=
  fun y q => (1 : Matrix (Fin 2) (Fin 2) K) y q.1 * cap A q.2.1 q.2.2

/-- `cap ⊗ 1 : V ⊗ V ⊗ V → V`. -/
def capLeft {K : Type*} [Field K] (A : K) : Matrix (Fin 2) (Fin 2 × (Fin 2 × Fin 2)) K :=
  fun y q => cap A q.1 q.2.1 * (1 : Matrix (Fin 2) (Fin 2) K) q.2.2 y

/-- Closing the second strand of a crossing `X`: `(1 ⊗ cap) ∘ (X ⊗ 1) ∘ (1 ⊗ cup) : V → V`. -/
def closeRight {K : Type*} [Field K] (A : K) (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) :
    Matrix (Fin 2) (Fin 2) K :=
  fun y x => ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, X (y, c) (x, a) * cup A a b * cap A c b

theorem main : ∀ (K : Type) [Field K] (A : K), A ≠ 0 →
    -- (1) zigzag identities
    (∀ x y : Fin 2, ∑ a : Fin 2, cap A x a * cup A a y = (1 : Matrix (Fin 2) (Fin 2) K) x y) ∧
    (∀ x y : Fin 2, ∑ a : Fin 2, cup A y a * cap A a x = (1 : Matrix (Fin 2) (Fin 2) K) x y) ∧
    -- (2) loop value
    (∑ a : Fin 2, ∑ b : Fin 2, cap A a b * cup A a b = -A ^ 2 - A⁻¹ ^ 2) ∧
    -- (3) Reidemeister II
    crossing A * crossingInv A = 1 ∧ crossingInv A * crossing A = 1 ∧
    -- (4) Reidemeister III (Yang–Baxter)
    tensL (crossing A) * tensR (crossing A) * tensL (crossing A) =
      tensR (crossing A) * tensL (crossing A) * tensR (crossing A) ∧
    -- (5) a strand passes through a cap
    capRight A * tensL (crossing A) = capLeft A * tensR (crossingInv A) ∧
    -- (6) Reidemeister I up to the framing factor
    closeRight A (crossing A) = (-A ^ 3) • (1 : Matrix (Fin 2) (Fin 2) K) ∧
    closeRight A (crossingInv A) = (-A⁻¹ ^ 3) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  sorry

end OMA.S_mo_358875
