import Mathlib

/-!
# Limit points of Carlson's patterns of resemblance relation `≤_1`

Source: https://mathoverflow.net/questions/487352 (community answer by CalculatorFeline,
score 2, referencing T. J. Carlson, "Elementary patterns of resemblance",
Ann. Pure Appl. Logic 108 (2001), remark before Lemma 5.8).

In Carlson's patterns of resemblance over `(Ord, 0, +, ≤, ≤_1)`, the answer considers
the class `C = { α | ∀ β ≥ α, α ≤_1 β }` and its limit points `C'`, and proves:
1. Order-theoretic properties of `≤_1` (defined by well-founded recursion on the right
   argument using quantifier-free `Σ_1` pattern formulas with no negative occurrences
   of `≤_1`, matching the reduction in the answer via Carlson 2001, Remark before
   Lemma 5.8): reflexivity, `α ≤_1 β → α ≤ β`, transitivity, convexity
   (`α ≤_1 γ → α ≤ β → β ≤ γ → α ≤_1 β`), and additive indecomposability of every
   nonzero `α` strictly below some `β` with `α ≤_1 β` (when `β` is additively principal).
2. Main reflection theorem (paragraph 1 of the answer): if `α : Ordinal.{u}` is a
   nonzero limit of ordinals `β < α` satisfying `β ≤_1 α`, then `α` is additively
   principal and `α ≤_1 δ` holds for every ordinal `δ ≥ α` (in particular `α ∈ C`,
   and since `β ≤_1 α ≤_1 δ` implies `β ∈ C`, `α` is also a limit point `α ∈ C'`).
3. Hull closure lemmas (paragraph 3 of the answer): if a subset `H` of ordinals is
   `Σ_1`-elementary in `(Ord, 0, +, ≤, ≤_1)` (every positive-`Σ_1` formula with
   parameters in `H` satisfiable in some ordinal is satisfied in `H`), then `0 ∈ H`,
   and for every `α ∈ H`, if there exists `β ∈ H` with `α < β` and `β ∈ C`, then the
   least element of `C` above `α` belongs to `H`.

Not formalized: the equivalence between positive-`Σ_1` and full-`Σ_1` elementarity
(cited in the answer from Carlson 2001, Remark before Lemma 5.8), indiscernibility of
`C'`, or the isominimal-pattern proof that every `α ∉ C` lies in the hull of `C'`.

Credit: @yhay81
-/

namespace OMA.S_mo_487352

universe u

/-- Positive-in-`≤_1` atomic pattern formulas on `m` ordinal variables, in the language
`(0, +, ≤, ≤_1)` (negative occurrences of `≤_1` are excluded). -/
inductive PatternAtom (m : ℕ) : Type
  | eqZero (i : Fin m)
  | neZero (i : Fin m)
  | eqAdd (i j k : Fin m)
  | neAdd (i j k : Fin m)
  | le (i j : Fin m)
  | lt (i j : Fin m)
  | le1 (i j : Fin m)

/-- Positive-in-`≤_1` quantifier-free formulas (disjunctions and conjunctions of atoms). -/
inductive PosQF (m : ℕ) : Type
  | top
  | bot
  | atom (a : PatternAtom m)
  | and (φ ψ : PosQF m)
  | or (φ ψ : PosQF m)

/-- Evaluate an atomic pattern formula relative to an interpretation `r` of `≤_1`. -/
def evalAtom {m : ℕ} (r : Ordinal.{u} → Ordinal.{u} → Prop) (v : Fin m → Ordinal.{u}) :
    PatternAtom m → Prop
  | .eqZero i => v i = 0
  | .neZero i => v i ≠ 0
  | .eqAdd i j k => v i = v j + v k
  | .neAdd i j k => v i ≠ v j + v k
  | .le i j => v i ≤ v j
  | .lt i j => v i < v j
  | .le1 i j => r (v i) (v j)

/-- Evaluate a positive-in-`≤_1` quantifier-free formula relative to `r`. -/
def evalQF {m : ℕ} (r : Ordinal.{u} → Ordinal.{u} → Prop) (v : Fin m → Ordinal.{u}) :
    PosQF m → Prop
  | .top => True
  | .bot => False
  | .atom a => evalAtom r v a
  | .and φ ψ => evalQF r v φ ∧ evalQF r v ψ
  | .or φ ψ => evalQF r v φ ∨ evalQF r v ψ

/-- Concatenate parameter tuple `p : Fin n → Ordinal.{u}` and witness tuple
`w : Fin k → Ordinal.{u}` into a single assignment `Fin (n + k) → Ordinal.{u}`. -/
def envAppend {n k : ℕ} (p : Fin n → Ordinal.{u}) (w : Fin k → Ordinal.{u}) :
    Fin (n + k) → Ordinal.{u} :=
  fun i =>
    match finSumFinEquiv.symm i with
    | Sum.inl a => p a
    | Sum.inr b => w b

/-- Carlson's `≤_1` relation on `Ordinal.{u}` defined by well-founded recursion on the
right argument `β`: `α ≤_1 β` iff `α ≤ β` and every positive-in-`≤_1` `Σ_1` formula with
parameters `< α` witnessed below `β` is already witnessed below `α` (using the strictly
smaller relation `≤_1` on pairs with right argument `< β`). -/
noncomputable def le1 : Ordinal.{u} → Ordinal.{u} → Prop :=
  fun α β =>
    WellFounded.fix (C := fun _ => Ordinal.{u} → Prop)
      (InvImage.wf (fun x : Ordinal.{u} => x) wellFounded_lt)
      (fun b rec a =>
        a ≤ b ∧
        ∀ (n k : ℕ) (φ : PosQF (n + k)) (p : Fin n → Ordinal.{u}),
          (∀ i, p i < a) →
          (∃ w : Fin k → Ordinal.{u},
            (∀ j, w j < b) ∧
            evalQF (fun x y => if hy : y < b then rec y hy x else False) (envAppend p w) φ) →
          (∃ w' : Fin k → Ordinal.{u},
            (∀ j, w' j < a) ∧
            evalQF (fun x y => if hy : y < b then rec y hy x else False) (envAppend p w') φ))
      β α

/-- The class `C = { α | ∀ β ≥ α, α ≤_1 β }`. -/
def classC : Set Ordinal.{u} :=
  { α | ∀ β : Ordinal.{u}, α ≤ β → le1 α β }

/-- The class `C'` of limit points of `C`. -/
def classC' : Set Ordinal.{u} :=
  { α | 0 < α ∧ ∀ p : Ordinal.{u}, p < α → ∃ β ∈ classC, p < β ∧ β < α }

/-- Positive-`Σ_1` elementarity of a subset `H ⊆ Ordinal.{u}` in `(Ord, 0, +, ≤, ≤_1)`. -/
def IsPosSigma1Elem (H : Set Ordinal.{u}) : Prop :=
  ∀ (n k : ℕ) (φ : PosQF (n + k)) (p : Fin n → Ordinal.{u}),
    (∀ i, p i ∈ H) →
    (∃ w : Fin k → Ordinal.{u}, evalQF le1 (envAppend p w) φ) →
    (∃ w' : Fin k → Ordinal.{u}, (∀ j, w' j ∈ H) ∧ evalQF le1 (envAppend p w') φ)

/-- Bundled statement of the order-theoretic properties of `le1`, the reflection theorem
for limits of `β ≤_1 α`, and the hull closure lemmas from MO 487352. -/
def MainClaim : Prop :=
  (∀ α : Ordinal.{u}, le1 α α) ∧
  (∀ α β : Ordinal.{u}, le1 α β → α ≤ β) ∧
  (∀ α β γ : Ordinal.{u}, le1 α γ → α ≤ β → β ≤ γ → le1 α β) ∧
  (∀ α β γ : Ordinal.{u}, le1 α β → le1 β γ → le1 α γ) ∧
  (∀ α β : Ordinal.{u}, α < β → le1 α β →
    (∀ x y : Ordinal.{u}, x < β → y < β → x + y < β) →
    ∀ x y : Ordinal.{u}, x < α → y < α → x + y < α) ∧
  (∀ α : Ordinal.{u}, 0 < α →
    (∀ p : Ordinal.{u}, p < α → ∃ β : Ordinal.{u}, p < β ∧ β < α ∧ le1 β α) →
    (∀ x y : Ordinal.{u}, x < α → y < α → x + y < α) ∧
    (∀ δ : Ordinal.{u}, α ≤ δ → le1 α δ) ∧
    α ∈ classC ∧
    α ∈ classC') ∧
  (∀ H : Set Ordinal.{u}, IsPosSigma1Elem H →
    (0 : Ordinal.{u}) ∈ H ∧
    ∀ α β : Ordinal.{u}, α ∈ H → β ∈ H → α < β → β ∈ classC →
      ∃ γ ∈ classC, α < γ ∧ γ ∈ H ∧ ∀ δ ∈ classC, α < δ → γ ≤ δ)

theorem main : MainClaim := by sorry

end OMA.S_mo_487352
