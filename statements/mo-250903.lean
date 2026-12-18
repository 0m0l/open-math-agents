import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_250903

/-!
# New Foundations (NF), Simple Type Theory (TST), and HoTT Universe Obstruction

Formalization of MathOverflow 250903:
*Is there any model of NF (New Foundations) on HoTT (homotopy type theory)?*

We formalize:
1. Syntactic first-order set theory (`SetForm`) with de Bruijn variables,
   stratification (`IsStratified`), canonical evaluation (`evalSetForm`), and
   models of Quine's New Foundations (`NFModel`: Extensionality + Stratified
   Comprehension).
2. Russell's Simple Type Theory (`TSTModel` with typed universes `T : Nat -> Type`,
   typed membership `mem n : T n -> T (n + 1) -> Prop`, Extensionality, and
   Stratified Typed Comprehension) and Typical Ambiguity (`ShiftedTSTModel`,
   equipped with membership-preserving type-shift equivalences `T n ≃ T (n + 1)`).
3. Specker's Typical Ambiguity Equivalence: every `ShiftedTSTModel` canonically
   induces an `NFModel` on `T 0` via `x ∈_NF y ↔ mem 0 x (shift 0 y)`, and
   conversely every `NFModel` canonically induces a `ShiftedTSTModel`.
4. The HoTT / naive `Set_{U_n}` powerset obstruction: the naive cumulative
   powerset hierarchy `(powersetType X, powersetMem X)` (`T 0 = X`,
   `T (n + 1) = T n -> Prop`) satisfies TST Extensionality and Stratified
   Comprehension, yet Cantor's theorem forbids any surjection
   `T n -> T (n + 1)` (hence no type shift `T n ≃ T (n + 1)` can exist).
5. Concrete non-degenerate positive and negative witnesses:
   - `russellForm` (`¬ (v₀ ∈ v₀)`) is unstratifiable;
   - `univForm` (`v₀ = v₀`) and `pairMemForm` (`v₀ ∈ v₁`) are stratifiable;
   - `powersetType Bool` has distinct empty and universal sets at level 1 and
     no level-0 shift equivalence.
-/

/-- Syntactic first-order formulas in the language of set theory `{=, ∈}`
    with de Bruijn indices. -/
inductive SetForm : Type where
  | eq : Nat → Nat → SetForm
  | mem : Nat → Nat → SetForm
  | bot : SetForm
  | imp : SetForm → SetForm → SetForm
  | all : SetForm → SetForm

/-- Prepend a type level `t` for de Bruijn index `0`, shifting outer indices. -/
def pushLevel (t : Nat) (σ : Nat → Nat) : Nat → Nat
  | 0 => t
  | k + 1 => σ k

/-- Prepend a value `x : M` for de Bruijn index `0`, shifting outer values. -/
def pushEnv {M : Type} (x : M) (ρ : Nat → M) : Nat → M
  | 0 => x
  | k + 1 => ρ k

/-- Stratification predicate for a syntactic formula `SetForm` under a
    level assignment `σ : Nat → Nat`. -/
def IsStratified (σ : Nat → Nat) : SetForm → Prop
  | .eq i j => σ i = σ j
  | .mem i j => σ i + 1 = σ j
  | .bot => True
  | .imp φ ψ => IsStratified σ φ ∧ IsStratified σ ψ
  | .all φ => ∃ t : Nat, IsStratified (pushLevel t σ) φ

/-- Canonical untyped first-order semantics of `SetForm` in `(M, mem)`. -/
def evalSetForm (M : Type) (mem : M → M → Prop) :
    SetForm → (Nat → M) → Prop
  | .eq i j, ρ => ρ i = ρ j
  | .mem i j, ρ => mem (ρ i) (ρ j)
  | .bot, _ => False
  | .imp φ ψ, ρ => evalSetForm M mem φ ρ → evalSetForm M mem ψ ρ
  | .all φ, ρ => ∀ x : M, evalSetForm M mem φ (pushEnv x ρ)

/-- A model of Quine's New Foundations (NF): Extensionality plus Stratified
    Comprehension for all syntactic `SetForm` formulas. -/
structure NFModel where
  M : Type
  mem : M → M → Prop
  ext : ∀ x y : M, (∀ z : M, mem z x ↔ mem z y) → x = y
  stratComp : ∀ (φ : SetForm) (σ : Nat → Nat) (ρ : Nat → M),
    IsStratified σ φ →
    ∃ A : M, ∀ x : M, mem x A ↔ evalSetForm M mem φ (pushEnv x ρ)

/-- Prepend a typed value `x : T t` to a dependent typed environment. -/
def pushTypedEnv (T : Nat → Type) (t : Nat) (σ : Nat → Nat)
    (ρ : ∀ k, T (σ k)) (x : T t) : ∀ k, T (pushLevel t σ k)
  | 0 => x
  | k + 1 => ρ k

/-- Replace index `0` in a dependent typed environment with `z : T (σ 0)`. -/
def replaceEnv0 (T : Nat → Type) (σ : Nat → Nat) (ρ : ∀ k, T (σ k))
    (z : T (σ 0)) : ∀ k, T (σ k)
  | 0 => z
  | k + 1 => ρ (k + 1)

/-- Canonical typed first-order semantics of a stratified `SetForm` in a
    typed hierarchy `(T, mem)`. -/
def evalTST (T : Nat → Type) (mem : ∀ n : Nat, T n → T (n + 1) → Prop) :
    ∀ (φ : SetForm) (σ : Nat → Nat), IsStratified σ φ → (∀ k, T (σ k)) → Prop
  | .eq i j, _, h, ρ => h ▸ ρ i = ρ j
  | .mem i j, σ, h, ρ => mem (σ i) (ρ i) (h ▸ ρ j)
  | .bot, _, _, _ => False
  | .imp φ ψ, σ, h, ρ => evalTST T mem φ σ h.1 ρ → evalTST T mem ψ σ h.2 ρ
  | .all φ, σ, _, ρ =>
      ∀ (t : Nat) (ht : IsStratified (pushLevel t σ) φ) (x : T t),
        evalTST T mem φ (pushLevel t σ) ht (pushTypedEnv T t σ ρ x)

/-- A model of Russell's Simple Type Theory (TST): typed universes `T n`,
    typed membership `mem n : T n → T (n + 1) → Prop`, extensionality at
    each level, and comprehension for all stratified syntactic formulas. -/
structure TSTModel where
  T : Nat → Type
  mem : ∀ n : Nat, T n → T (n + 1) → Prop
  ext : ∀ n : Nat, ∀ x y : T (n + 1),
    (∀ z : T n, mem n z x ↔ mem n z y) → x = y
  comp : ∀ (φ : SetForm) (σ : Nat → Nat) (h : IsStratified σ φ)
    (ρ : ∀ k, T (σ k)),
    ∃ A : T (σ 0 + 1), ∀ z : T (σ 0),
      mem (σ 0) z A ↔ evalTST T mem φ σ h (replaceEnv0 T σ ρ z)

/-- A model of TST satisfying Typical Ambiguity: equipped with a family of
    membership-preserving type-shift equivalences `shift n : T n ≃ T (n + 1)`. -/
structure ShiftedTSTModel extends TSTModel where
  shift : ∀ n : Nat, T n ≃ T (n + 1)
  shift_mem : ∀ n : Nat, ∀ x : T n, ∀ y : T (n + 1),
    mem n x y ↔ mem (n + 1) (shift n x) (shift (n + 1) y)

/-- The naive HoTT / cumulative powerset hierarchy `Set_{U_n}` starting from `X`. -/
def powersetType (X : Type) : Nat → Type
  | 0 => X
  | n + 1 => powersetType X n → Prop

/-- Membership in the naive cumulative powerset hierarchy. -/
def powersetMem (X : Type) : ∀ n : Nat, powersetType X n → powersetType X (n + 1) → Prop
  | _, x, y => y x

/-- Concrete syntactic formulas for witness checks:
    Russell's formula `¬ (v₀ ∈ v₀)`, universal `v₀ = v₀`, and `v₀ ∈ v₁`. -/
def russellForm : SetForm := .imp (.mem 0 0) .bot
def univForm : SetForm := .eq 0 0
def pairMemForm : SetForm := .mem 0 1

/-- Main theorem covering all four parts of MathOverflow 250903:
    1. Specker's Typical Ambiguity (Forward): any `ShiftedTSTModel` canonically
       yields an `NFModel` on `T 0` whose membership is `S.mem 0 x (S.shift 0 y)`,
       preserving evaluation of every stratified `SetForm`.
    2. Specker's Typical Ambiguity (Converse): any `NFModel` canonically yields
       a `ShiftedTSTModel` with constant carrier `N.M` and `Equiv.refl N.M`.
    3. HoTT / Naive `Set_{U_n}` Powerset Obstruction: for any `X : Type`,
       `(powersetType X, powersetMem X)` satisfies TST Extensionality and
       Stratified Comprehension, yet Cantor's theorem forbids any surjection
       `powersetType X n → powersetType X (n + 1)` (hence no `Equiv` shift).
    4. Non-Degenerate Positive & Negative Witnesses:
       - `russellForm` is unstratifiable (`¬ ∃ σ, IsStratified σ russellForm`);
       - `univForm` and `pairMemForm` are stratifiable;
       - `powersetType Bool` has distinct empty and universal sets at level 1
         and no level-0 shift equivalence. -/
theorem main :
    (∀ S : ShiftedTSTModel, ∃ (N : NFModel) (hM : N.M = S.T 0),
      (∀ x y : S.T 0, N.mem (hM.symm ▸ x) (hM.symm ▸ y) ↔ S.mem 0 x (S.shift 0 y)) ∧
      (∀ (φ : SetForm) (σ : Nat → Nat) (ρ : Nat → S.T 0),
        IsStratified σ φ →
        ∃ A : S.T 0, ∀ x : S.T 0,
          S.mem 0 x (S.shift 0 A) ↔
            evalSetForm (S.T 0) (fun u v => S.mem 0 u (S.shift 0 v)) φ (pushEnv x ρ))) ∧
    (∀ N : NFModel, ∃ (S : ShiftedTSTModel) (hT : ∀ n : Nat, S.T n = N.M),
      (∀ n : Nat, ∀ x y : N.M,
        S.mem n ((hT n).symm ▸ x) ((hT (n + 1)).symm ▸ y) ↔ N.mem x y)) ∧
    (∀ X : Type,
      (∀ n : Nat, ∀ x y : powersetType X (n + 1),
        (∀ z : powersetType X n, powersetMem X n z x ↔ powersetMem X n z y) → x = y) ∧
      (∀ (φ : SetForm) (σ : Nat → Nat) (h : IsStratified σ φ)
        (ρ : ∀ k, powersetType X (σ k)),
        ∃ A : powersetType X (σ 0 + 1), ∀ z : powersetType X (σ 0),
          powersetMem X (σ 0) z A ↔
            evalTST (powersetType X) (powersetMem X) φ σ h
              (replaceEnv0 (powersetType X) σ ρ z)) ∧
      (∀ n : Nat, ∀ f : powersetType X n → powersetType X (n + 1),
        ¬ Function.Surjective f) ∧
      (∀ n : Nat, IsEmpty (powersetType X n ≃ powersetType X (n + 1)))) ∧
    ((¬ ∃ σ : Nat → Nat, IsStratified σ russellForm) ∧
     IsStratified (fun _ => 0) univForm ∧
     IsStratified (fun k => if k = 0 then 0 else 1) pairMemForm ∧
     (∃ emptySet univSet : powersetType Bool 1,
       emptySet ≠ univSet ∧
       (∀ x : Bool, ¬ powersetMem Bool 0 x emptySet) ∧
       (∀ x : Bool, powersetMem Bool 0 x univSet)) ∧
     IsEmpty (powersetType Bool 0 ≃ powersetType Bool 1)) := by
  sorry

end OMA.S_mo_250903
