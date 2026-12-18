import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# MathOverflow 323241: Partial Well-Ordering of Ordinal-Denoting Formulas

Given a theory `T` (having a transitive/standard model `M`), consider the set `O_T` of formulas
`φ(α)` that provably in `T` denote a unique ordinal, ordered by
`[φ]_T < [ψ]_T` iff `T` proves that the ordinal denoted by `φ` is strictly less than that of `ψ`.

This file formalizes the core structural theorems about `(O_T, <_T)` and its rank function
`ord([φ]_T) = sup { ord([ψ]_T) + 1 : [ψ]_T < [φ]_T }`:
1. Strict partial order, well-foundedness, recursive rank equation, standard-model bound
   `ord([φ]_T) ≤ val_M(φ)`, downward closure of the rank spectrum, universality over ordinal
   notation systems, and interpretability/equiconsistency monotonicity and invariance.
2. Countability bound (`ord([φ]_T) < ω₁` and `sup_φ (ord([φ]_T) + 1) < ω₁` for countable
   languages, even when `val_M(φ)` is uncountable) and fundamental-sequence limit/overshoot rank.
3. The `Σ₁`-spectrum incompleteness obstruction (Rathjen-Möllerfeld / Rucker critique):
   for any initial segment `β` of ordinals defined in `O_T` exceeding the rank bound of
   `(O_T, <_T)` (in particular any uncountable initial segment for a countable theory `T`),
   provable comparison `<_T` cannot agree with true ordinal `<` on the defining formulas.
4. A concrete countable instantiation `T₀` with standard numerals (`rank = n`), a fundamental
   sequence converging to `ω` (`rank = ω`), and a formula denoting the uncountable ordinal `ω₁`
   whose rank is the countable ordinal `ω + 1`, together with an explicit unprovable true inequality.
-/

namespace OMA.S_mo_323241

/-- A theory `T` with a standard/transitive model interpreting ordinal-denoting formulas `Form`
    into `Ordinal`, equipped with its provable strict comparison relation `provLt`. -/
structure OrdinalTheory where
  /-- The type of formulas `φ` that provably in `T` denote a unique ordinal (`O_T`). -/
  Form : Type
  /-- Provable strict comparison `[φ]_T <_T [ψ]_T`. -/
  provLt : Form → Form → Prop
  /-- Transitivity of provable strict comparison in `T`. -/
  trans : ∀ {φ ψ χ : Form}, provLt φ ψ → provLt ψ χ → provLt φ χ
  /-- The true ordinal denoted by `φ` in a fixed standard/transitive model of `T`. -/
  val : Form → Ordinal
  /-- Soundness of `T` with respect to the standard model. -/
  sound : ∀ {φ ψ : Form}, provLt φ ψ → val φ < val ψ

/-- The well-founded rank `ord([φ]_T) = sup { ord([ψ]_T) + 1 : [ψ]_T <_T [φ]_T }`
    of an ordinal-denoting formula `φ` under `T.provLt`. -/
noncomputable def ordRank (T : OrdinalTheory) (φ : T.Form) : Ordinal :=
  (((InvImage.wf T.val wellFounded_lt).mono (fun _ _ h => T.sound h)).apply φ).rank

/-- An order-preserving interpretation of ordinal-denoting formulas from `T₁` into `T₂`. -/
def IsOrderPreservingInterp (T₁ T₂ : OrdinalTheory) (F : T₁.Form → T₂.Form) : Prop :=
  ∀ φ ψ : T₁.Form, T₁.provLt φ ψ → T₂.provLt (F φ) (F ψ)

/-- An interpretation `F : T₁.Form → T₂.Form` that preserves `provLt` and whose image is
    downward-closed under `T₂.provLt` (modeling equiconsistent / inner-model correspondences). -/
def IsInitialInterp (T₁ T₂ : OrdinalTheory) (F : T₁.Form → T₂.Form) : Prop :=
  IsOrderPreservingInterp T₁ T₂ F ∧
    ∀ (φ : T₁.Form) (ψ₂ : T₂.Form), T₂.provLt ψ₂ (F φ) →
      ∃ ψ₁ : T₁.Form, T₁.provLt ψ₁ φ ∧ F ψ₁ = ψ₂

/-- Every ordinal strictly below `β` is represented by a formula in `T` (as in an initial-segment
    `Σ₁`-spectrum `spec_{Σ₁}(T)`). -/
def HasDefsBelow (T : OrdinalTheory) (β : Ordinal) (rep : {α : Ordinal // α < β} → T.Form) :
    Prop :=
  ∀ α : {α : Ordinal // α < β}, T.val (rep α) = α.1

/-- Complete formalization of the partial well-ordering `(O_T, <_T)` of ordinal-denoting formulas
    and its rank function `ordRank` (MathOverflow 323241):
    1. Strict partial order, well-foundedness, recursive rank equation, monotonicity, standard-model
       upper bound, downward closure of rank values, universality over well-founded ordinal
       notation systems, and interpretability/equiconsistency rank invariance.
    2. Countability bound (`< ω₁`) for countable theories (including supremum over all formulas),
       plus fundamental-sequence lower bound and exact limit rank characterization.
    3. `Σ₁`-spectrum incompleteness obstruction (Rathjen-Möllerfeld / Rucker critique):
       provable comparison `<_T` cannot agree with true ordinal `<` on any initial segment
       exceeding the rank bound (and in particular on any uncountable initial segment for a
       countable theory), nor below any single ordinal whose rank strictly undershoots its value.
    4. Concrete countable instantiation `T₀` realizing finite numerals, exact limit `ω`, an
       uncountable denotation `ω₁` with countable rank `ω + 1 < ω₁`, and an explicit pair of
       formulas with `val φ < val ψ` yet `¬ provLt φ ψ`. -/
theorem main :
    -- Part 1: Strict partial order, well-foundedness, rank properties, universality, interpretability
    (∀ T : OrdinalTheory,
      (∀ φ : T.Form, ¬ T.provLt φ φ) ∧
      (∀ φ ψ : T.Form, T.provLt φ ψ → ¬ T.provLt ψ φ) ∧
      WellFounded T.provLt ∧
      (∀ φ : T.Form,
        ordRank T φ = ⨆ ψ : {ψ : T.Form // T.provLt ψ φ}, Order.succ (ordRank T ψ.1)) ∧
      (∀ φ ψ : T.Form, T.provLt ψ φ → ordRank T ψ < ordRank T φ) ∧
      (∀ φ : T.Form, ordRank T φ ≤ T.val φ) ∧
      (∀ (φ : T.Form) (α : Ordinal), α ≤ ordRank T φ → ∃ ψ : T.Form, ordRank T ψ = α) ∧
      (∀ (N : Type) (r : N → N → Prop) (hwf : WellFounded r) (ι : N → T.Form),
        (∀ a b : N, r a b → T.provLt (ι a) (ι b)) →
        ∀ a : N, (hwf.apply a).rank ≤ ordRank T (ι a))) ∧
    (∀ (T₁ T₂ : OrdinalTheory) (F : T₁.Form → T₂.Form),
      (IsOrderPreservingInterp T₁ T₂ F → ∀ φ : T₁.Form, ordRank T₁ φ ≤ ordRank T₂ (F φ)) ∧
      (IsInitialInterp T₁ T₂ F → ∀ φ : T₁.Form, ordRank T₁ φ = ordRank T₂ (F φ))) ∧
    -- Part 2: Countability bound and fundamental-sequence limit/overshoot theorem
    (∀ (T : OrdinalTheory), Countable T.Form →
      (∀ φ : T.Form, ordRank T φ < (Cardinal.aleph 1).ord) ∧
      (⨆ φ : T.Form, Order.succ (ordRank T φ)) < (Cardinal.aleph 1).ord) ∧
    (∀ (T : OrdinalTheory) (s : ℕ → T.Form) (φ : T.Form),
      (∀ n : ℕ, T.provLt (s n) (s (n + 1))) →
      (∀ n : ℕ, T.provLt (s n) φ) →
      (⨆ n : ℕ, Order.succ (ordRank T (s n))) ≤ ordRank T φ ∧
      ((∀ ψ : T.Form, T.provLt ψ φ → ∃ n : ℕ, T.provLt ψ (s n)) →
        ordRank T φ = ⨆ n : ℕ, ordRank T (s n))) ∧
    -- Part 3: Sigma_1-spectrum incompleteness obstruction (Rathjen-Möllerfeld / Rucker)
    (∀ (T : OrdinalTheory) (β : Ordinal) (rep : {α : Ordinal // α < β} → T.Form),
      HasDefsBelow T β rep →
      ((∀ α₁ α₂ : {α : Ordinal // α < β}, α₁.1 < α₂.1 → T.provLt (rep α₁) (rep α₂)) →
        (∀ α : {α : Ordinal // α < β}, ordRank T (rep α) = α.1) ∧
        β ≤ ⨆ φ : T.Form, Order.succ (ordRank T φ)) ∧
      ((⨆ φ : T.Form, Order.succ (ordRank T φ)) < β →
        ∃ α₁ α₂ : {α : Ordinal // α < β},
          T.val (rep α₁) < T.val (rep α₂) ∧ ¬ T.provLt (rep α₁) (rep α₂)) ∧
      (Countable T.Form → (Cardinal.aleph 1).ord ≤ β →
        ∃ α₁ α₂ : {α : Ordinal // α < β},
          T.val (rep α₁) < T.val (rep α₂) ∧ ¬ T.provLt (rep α₁) (rep α₂)) ∧
      (∀ α : {α : Ordinal // α < β}, ordRank T (rep α) < α.1 →
        ∃ γ₁ γ₂ : {γ : Ordinal // γ < β},
          γ₁.1 < γ₂.1 ∧ γ₂.1 ≤ α.1 ∧
          T.val (rep γ₁) < T.val (rep γ₂) ∧ ¬ T.provLt (rep γ₁) (rep γ₂))) ∧
    -- Part 4: Concrete countable instantiation with uncountable denotation ω₁
    (∃ (T₀ : OrdinalTheory) (num : ℕ → T₀.Form) (fOmega fOmega1 : T₀.Form),
      Countable T₀.Form ∧
      (∀ n : ℕ, T₀.val (num n) = (n : Ordinal) ∧ ordRank T₀ (num n) = (n : Ordinal)) ∧
      T₀.val fOmega = Ordinal.omega0 ∧
      ordRank T₀ fOmega = Ordinal.omega0 ∧
      T₀.val fOmega1 = (Cardinal.aleph 1).ord ∧
      ordRank T₀ fOmega1 = Ordinal.omega0 + 1 ∧
      ordRank T₀ fOmega1 < (Cardinal.aleph 1).ord ∧
      ∃ φ ψ : T₀.Form, T₀.val φ < T₀.val ψ ∧ ¬ T₀.provLt φ ψ) := by
  sorry

end OMA.S_mo_323241
