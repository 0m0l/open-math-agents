import Mathlib.Logic.Basic

/-!
# MathOverflow 337943: Absolute Formulas of Arbitrarily High Levy Complexity

Formalization of Levy absoluteness and the construction of formulas of arbitrarily high
Levy complexity $\Delta_{n+1}^T$ that are nevertheless absolute between all transitive
$\in$-models of a set theory $T$ (e.g., $\mathsf{ZF}$).

We formalize from first principles:
1. First-order set-theoretic syntax (`SetForm`) with de Bruijn variables, membership,
   equality, propositional connectives, bounded quantifiers (`bEx`, `bAll`), and unbounded
   quantifiers (`ex`, `all`).
2. Nonempty $\in$-structures (`SetModel`), Tarski satisfaction (`Sat`), transitive
   $\in$-submodels (`TransSubmodel`), and upward / downward / full absoluteness
   (`UpwardAbsolute`, `DownwardAbsolute`, `Absolute`).
3. The syntactic Levy hierarchy (`IsLevy : Bool → Nat → SetForm → Prop`, where `true` is
   $\Sigma_n$, `false` is $\Pi_n$, and $n = 0$ is $\Delta_0$) and semantic $\Delta_n^T$
   classification (`IsDelta T n φ`) over any first-order theory `T`.
4. Existence of a universal $\Sigma_n$ formula in a model (`IsUniversalSigma M n U`),
   modeling the standard $\Sigma_n$ truth predicate in models of $\mathsf{ZF}$.

Main theorem (`main`):
1. **Levy Absoluteness (Baseline)**: For any transitive $\in$-submodel `M ⊆ N`:
   - Every $\Delta_0$ formula (`IsLevy true 0` / `IsLevy false 0`) is absolute between `M` and `N`.
   - Every $\Sigma_1$ formula (`IsLevy true 1`) is upward absolute from `M` to `N`.
   - Every $\Pi_1$ formula (`IsLevy false 1`) is downward absolute from `N` to `M`.
   - Every $\Delta_1^T$ formula is absolute between any transitive $\in$-models `M ⊆ N` of `T`.
2. **Absolute High-Complexity $\Delta_{n+1}^T$ Formulas (Main Construction)**:
   For any theory `T`, any `n : Nat`, any $\Delta_1^T$ formula `σ` that is uniformly false in
   every transitive $\in$-model of `T` (such as $\neg\mathrm{Con}(\mathsf{ZF})$ in $\mathsf{ZF}$),
   and any model `M₀` of `T ∪ {σ}` admitting a universal $\Sigma_n$ formula `U`:
   there exists a formula `φ` (explicitly `σ ∧ (diag₀ U ∧ ¬ diag₁ U)`) such that:
   - `φ` is $\Delta_{n+1}^T$ (`IsDelta T (n + 1) φ`),
   - `φ` is NOT equivalent over `T` to any $\Sigma_n$ formula,
   - `φ` is NOT equivalent over `T` to any $\Pi_n$ formula,
   - `φ` is absolute between ALL transitive $\in$-models `M ⊆ N` of `T`.
-/

namespace OMA.S_mo_337943

/-- First-order formulas in the language of set theory `{∈, =}` with de Bruijn indices
    and explicit bounded quantifiers (`bEx`, `bAll`). -/
inductive SetForm : Type where
  | eq : Nat → Nat → SetForm
  | mem : Nat → Nat → SetForm
  | bot : SetForm
  | top : SetForm
  | neg : SetForm → SetForm
  | and : SetForm → SetForm → SetForm
  | bEx : Nat → SetForm → SetForm
  | bAll : Nat → SetForm → SetForm
  | ex : SetForm → SetForm
  | all : SetForm → SetForm

/-- A nonempty `∈`-structure (first-order model of the language of set theory). -/
structure SetModel where
  Dom : Type
  mem : Dom → Dom → Prop
  nonempty : Nonempty Dom

/-- Extend a variable assignment by binding variable `0` to `x`. -/
def consEnv {D : Type} (x : D) (env : Nat → D) : Nat → D
  | 0 => x
  | n + 1 => env n

/-- Variable assignment setting variable `0` to `a`, variable `1` to `b`, and all others to `b`. -/
def env2 {D : Type} (a b : D) : Nat → D :=
  consEnv a (fun _ => b)

/-- Tarski satisfaction `M ⊨ φ[env]` for set-theoretic formulas. -/
def Sat (M : SetModel) : SetForm → (Nat → M.Dom) → Prop
  | SetForm.eq i j, env => env i = env j
  | SetForm.mem i j, env => M.mem (env i) (env j)
  | SetForm.bot, _ => False
  | SetForm.top, _ => True
  | SetForm.neg φ, env => ¬ Sat M φ env
  | SetForm.and φ ψ, env => Sat M φ env ∧ Sat M ψ env
  | SetForm.bEx k φ, env => ∃ x : M.Dom, M.mem x (env k) ∧ Sat M φ (consEnv x env)
  | SetForm.bAll k φ, env => ∀ x : M.Dom, M.mem x (env k) → Sat M φ (consEnv x env)
  | SetForm.ex φ, env => ∃ x : M.Dom, Sat M φ (consEnv x env)
  | SetForm.all φ, env => ∀ x : M.Dom, Sat M φ (consEnv x env)

/-- A transitive `∈`-submodel embedding `M ⊆ N`: injective, `∈`-preserving and reflecting,
    and downward closed under `∈_N`. -/
structure TransSubmodel (M N : SetModel) where
  embed : M.Dom → N.Dom
  injective : ∀ {x y : M.Dom}, embed x = embed y → x = y
  mem_iff : ∀ {x y : M.Dom}, M.mem x y ↔ N.mem (embed x) (embed y)
  transitive : ∀ {x : M.Dom} {y : N.Dom}, N.mem y (embed x) → ∃ z : M.Dom, embed z = y

/-- Upward absoluteness of `φ` along a transitive submodel `e : M ⊆ N`. -/
abbrev UpwardAbsolute {M N : SetModel} (e : TransSubmodel M N) (φ : SetForm) : Prop :=
  ∀ env : Nat → M.Dom, Sat M φ env → Sat N φ (fun i => e.embed (env i))

/-- Downward absoluteness of `φ` along a transitive submodel `e : M ⊆ N`. -/
abbrev DownwardAbsolute {M N : SetModel} (e : TransSubmodel M N) (φ : SetForm) : Prop :=
  ∀ env : Nat → M.Dom, Sat N φ (fun i => e.embed (env i)) → Sat M φ env

/-- Full absoluteness of `φ` along a transitive submodel `e : M ⊆ N`. -/
abbrev Absolute {M N : SetModel} (e : TransSubmodel M N) (φ : SetForm) : Prop :=
  ∀ env : Nat → M.Dom, Sat M φ env ↔ Sat N φ (fun i => e.embed (env i))

/-- Syntactic Levy hierarchy: `IsLevy true n` is `Σ_n`, `IsLevy false n` is `Π_n`,
    and `n = 0` is `Δ_0` (bounded formulas). -/
inductive IsLevy : Bool → Nat → SetForm → Prop where
  | eq (b : Bool) (n i j : Nat) : IsLevy b n (SetForm.eq i j)
  | mem (b : Bool) (n i j : Nat) : IsLevy b n (SetForm.mem i j)
  | bot (b : Bool) (n : Nat) : IsLevy b n SetForm.bot
  | top (b : Bool) (n : Nat) : IsLevy b n SetForm.top
  | neg_flip {b : Bool} {n : Nat} {φ : SetForm} :
      IsLevy (!b) n φ → IsLevy b n (SetForm.neg φ)
  | and {b : Bool} {n : Nat} {φ ψ : SetForm} :
      IsLevy b n φ → IsLevy b n ψ → IsLevy b n (SetForm.and φ ψ)
  | bEx {b : Bool} {n : Nat} (k : Nat) {φ : SetForm} :
      IsLevy b n φ → IsLevy b n (SetForm.bEx k φ)
  | bAll {b : Bool} {n : Nat} (k : Nat) {φ : SetForm} :
      IsLevy b n φ → IsLevy b n (SetForm.bAll k φ)
  | lift {b b' : Bool} {n : Nat} {φ : SetForm} :
      IsLevy b' n φ → IsLevy b (n + 1) φ
  | ex {n : Nat} {φ : SetForm} :
      IsLevy true (n + 1) φ → IsLevy true (n + 1) (SetForm.ex φ)
  | all {n : Nat} {φ : SetForm} :
      IsLevy false (n + 1) φ → IsLevy false (n + 1) (SetForm.all φ)

/-- A model `M` satisfies a first-order theory `T` (a set of formulas valid under all assignments). -/
abbrev Models (T : SetForm → Prop) (M : SetModel) : Prop :=
  ∀ σ : SetForm, T σ → ∀ env : Nat → M.Dom, Sat M σ env

/-- Semantic equivalence of two formulas over all models of `T`. -/
abbrev EquivOver (T : SetForm → Prop) (φ ψ : SetForm) : Prop :=
  ∀ (M : SetModel), Models T M → ∀ env : Nat → M.Dom, Sat M φ env ↔ Sat M ψ env

/-- `φ` is `Δ_n^T` if it is equivalent over `T` to both a `Σ_n` formula and a `Π_n` formula. -/
abbrev IsDelta (T : SetForm → Prop) (n : Nat) (φ : SetForm) : Prop :=
  (∃ ψ : SetForm, IsLevy true n ψ ∧ EquivOver T φ ψ) ∧
  (∃ χ : SetForm, IsLevy false n χ ∧ EquivOver T φ χ)

/-- `U` is a universal `Σ_n` formula in a model `M` if `U` is `Σ_n` and every `Σ_n` formula
    with one free variable and one parameter `p ∈ M` is coded by some `e ∈ M`. -/
abbrev IsUniversalSigma (M : SetModel) (n : Nat) (U : SetForm) : Prop :=
  IsLevy true n U ∧
  ∀ (ψ : SetForm), IsLevy true n ψ →
    ∀ p : M.Dom, ∃ e : M.Dom, ∀ x : M.Dom, Sat M U (env2 e x) ↔ Sat M ψ (env2 x p)

/-- **Main Theorem (MathOverflow 337943)**:
    1. **Levy Absoluteness**: For every transitive `∈`-submodel `e : M ⊆ N`:
       - every `Δ_0` formula (`IsLevy b 0`) is absolute along `e`,
       - every `Σ_1` formula (`IsLevy true 1`) is upward absolute along `e`,
       - every `Π_1` formula (`IsLevy false 1`) is downward absolute along `e`,
       - every `Δ_1^T` formula is absolute between transitive `∈`-models `M ⊆ N` of `T`.
    2. **Absolute High-Complexity `Δ_{n+1}^T` Formulas**:
       For every theory `T`, every `n : Nat`, every `Δ_1^T` formula `σ` uniformly false in
       every model of `T` participating in a transitive `∈`-model class `TransClass : SetModel → Prop`,
       and every model `M₀` of `T` satisfying `σ` (under all assignments) that admits a
       universal `Σ_n` formula `U`:
       there exists a formula `φ : SetForm` such that:
       - `φ` is `Δ_{n+1}^T`,
       - `φ` is NOT equivalent over `T` to any `Σ_n` formula,
       - `φ` is NOT equivalent over `T` to any `Π_n` formula,
       - `φ` is absolute between ALL `M, N` in `TransClass` satisfying `T` with `M ⊆ N`. -/
theorem main :
    (∀ (M N : SetModel) (e : TransSubmodel M N),
      (∀ (b : Bool) (φ : SetForm), IsLevy b 0 φ → Absolute e φ) ∧
      (∀ φ : SetForm, IsLevy true 1 φ → UpwardAbsolute e φ) ∧
      (∀ φ : SetForm, IsLevy false 1 φ → DownwardAbsolute e φ) ∧
      (∀ (T : SetForm → Prop) (φ : SetForm),
        Models T M → Models T N → IsDelta T 1 φ → Absolute e φ)) ∧
    (∀ (T : SetForm → Prop) (TransClass : SetModel → Prop) (n : Nat)
       (σ : SetForm) (M₀ : SetModel) (U : SetForm),
      IsDelta T 1 σ →
      (∀ M : SetModel, TransClass M → Models T M → ∀ env : Nat → M.Dom, ¬ Sat M σ env) →
      Models T M₀ →
      (∀ env : Nat → M₀.Dom, Sat M₀ σ env) →
      IsUniversalSigma M₀ n U →
      ∃ φ : SetForm,
        IsDelta T (n + 1) φ ∧
        (¬ ∃ ψ : SetForm, IsLevy true n ψ ∧ EquivOver T φ ψ) ∧
        (¬ ∃ χ : SetForm, IsLevy false n χ ∧ EquivOver T φ χ) ∧
        (∀ (M N : SetModel) (e : TransSubmodel M N),
          TransClass M → TransClass N → Models T M → Models T N → Absolute e φ)) := by
  sorry

end OMA.S_mo_337943
