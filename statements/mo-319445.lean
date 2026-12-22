import Mathlib.Init

/-!
# MathOverflow 319445: $\alpha$-Mahlo vs. Weakly Compact ($\Pi^1_1$-Indescribable) Cardinals

This file formalizes the first-principles large-cardinal hierarchy comparing
$\alpha$-Mahlo cardinals, greatly Mahlo normal filters, and $\Pi^1_1$-indescribable
(weakly compact) cardinals, addressing MathOverflow 319445:

> What is the consistency strength of existence of a $(\kappa^{++})^L$-Mahlo
> cardinal $\kappa$? How does the strength compare to weakly compact cardinals
> (and other levels of indescribability)?

From first principles (using only `Mathlib.Init`), we define:
1. Uncountable regular cardinals (`UncountableRegular`) as complete well-ordered
   initial segments of cofinality $> \omega$ closed under bounded functions;
2. Limit ordinals (`IsLimit`), regular cardinals below $\kappa$ (`IsReg`), clubs
   (`IsClub`, `IsClubIn`), stationary sets (`IsStationary`, `IsStationaryIn`),
   diagonal intersections (`DiagInter`), the Mahlo operation (`mahloOp`),
   finite Mahlo iterates (`mahloIter`), and greatly Mahlo normal filters
   (`IsGreatlyMahloFilter`, transfinite Mahlo towers over arbitrary well-orders);
3. Exact first-order syntax (`FOFormula`) over `{<, =, U₁, U₂, R}` with semantics
   on $\kappa$ (`EvalFO`) and on initial segments $\lambda < \kappa$ (`EvalFOIn`),
   and $\Pi^1_1$-indescribability (`IsPi11Indescribable`, `IsPi11IndescribableIn`).

The main theorem `main` establishes:
1. **Club Filter & Diagonal Intersection**: On every uncountable regular cardinal,
   clubs are closed under binary and diagonal intersections;
2. **$\Pi^1_1$-Indescribability Implies Mahlo & Stationary Reflection**: Every
   $\Pi^1_1$-indescribable cardinal is Mahlo and closed under the Mahlo operation
   (if $S$ is stationary, then `mahloOp K S` is stationary);
3. **Finite & Hyper-Mahlo ($\kappa$-Mahlo) Hierarchy**: Every $\Pi^1_1$-indescribable
   cardinal is $n$-Mahlo for all $n \in \mathbb{N}$ and closed under diagonal
   intersections of Mahlo reflections of any $\kappa$-sequence of stationary sets;
4. **Greatly Mahlo Filter & Transfinite $\alpha$-Mahlo Towers**: For any greatly
   Mahlo normal filter $F$ and any well-order $O$, every transfinite tower built
   by Mahlo successor steps and diagonal-intersection limit steps lies in $F$
   and consists of stationary sets;
5. **Strict Separation Above Every Finite Mahlo Level**: Below any
   $\Pi^1_1$-indescribable cardinal $\kappa$ and for every $n \in \mathbb{N}$,
   there exists an $(n+1)$-Mahlo cardinal $\lambda_0 < \kappa$ that is NOT
   $\Pi^1_1$-indescribable;
6. **Constructive Non-Vacuity**: `Nonempty UncountableRegular` holds via $\omega_1$.
-/

namespace OMA.S_mo_319445

/-- An uncountable regular cardinal $\kappa$ modeled as a complete well-order
with no maximum, cofinality $> \omega$, and regularity for bounded functions. -/
structure UncountableRegular where
  Idx : Type
  lt : Idx → Idx → Prop
  zero : Idx
  lt_irrefl : ∀ α, ¬ lt α α
  lt_trans : ∀ {α β γ}, lt α β → lt β γ → lt α γ
  lt_trichotomous : ∀ α β, lt α β ∨ α = β ∨ lt β α
  wf : WellFounded lt
  zero_le : ∀ α, α = zero ∨ lt zero α
  no_max : ∀ α, ∃ β, lt α β
  has_sup : ∀ (P : Idx → Prop), (∃ x, P x) → (∃ b, ∀ x, P x → lt x b) →
    ∃ s, (∀ x, P x → lt x s ∨ x = s) ∧ ∀ u, (∀ x, P x → lt x u ∨ x = u) → lt s u ∨ s = u
  omega_bounded : ∀ f : Nat → Idx, ∃ b, ∀ n, lt (f n) b
  regular : ∀ (δ : Idx) (f : Idx → Idx), ∃ b, ∀ γ, lt γ δ → lt (f γ) b

/-- Limit ordinal below `K`: strictly above `zero` and without immediate predecessor. -/
def IsLimit (K : UncountableRegular) (lam : K.Idx) : Prop :=
  K.lt K.zero lam ∧ ∀ α, K.lt α lam → ∃ β, K.lt α β ∧ K.lt β lam

/-- Regular cardinal below `K`: a limit ordinal `lam` closed under `< lam`-bounded functions. -/
def IsReg (K : UncountableRegular) (lam : K.Idx) : Prop :=
  IsLimit K lam ∧
    ∀ (δ : K.Idx), K.lt δ lam →
      ∀ (f : K.Idx → K.Idx), (∀ γ, K.lt γ δ → K.lt (f γ) lam) →
        ∃ b, K.lt b lam ∧ ∀ γ, K.lt γ δ → K.lt (f γ) b

/-- Unbounded subset of `K`. -/
def IsUnbounded (K : UncountableRegular) (C : K.Idx → Prop) : Prop :=
  ∀ α, ∃ β, K.lt α β ∧ C β

/-- Closed subset of `K` at all limit points. -/
def IsClosed (K : UncountableRegular) (C : K.Idx → Prop) : Prop :=
  ∀ lam, IsLimit K lam → (∀ α, K.lt α lam → ∃ β, K.lt α β ∧ K.lt β lam ∧ C β) → C lam

/-- Club (closed unbounded) subset of `K`. -/
def IsClub (K : UncountableRegular) (C : K.Idx → Prop) : Prop :=
  IsUnbounded K C ∧ IsClosed K C

/-- Stationary subset of `K`: intersects every club. -/
def IsStationary (K : UncountableRegular) (S : K.Idx → Prop) : Prop :=
  ∀ C, IsClub K C → ∃ α, C α ∧ S α

/-- Club subset of an initial segment `lam < K`. -/
def IsClubIn (K : UncountableRegular) (lam : K.Idx) (C : K.Idx → Prop) : Prop :=
  (∀ α, K.lt α lam → ∃ β, K.lt α β ∧ K.lt β lam ∧ C β) ∧
  (∀ μ, K.lt μ lam → IsLimit K μ →
    (∀ α, K.lt α μ → ∃ β, K.lt α β ∧ K.lt β μ ∧ C β) → C μ)

/-- Stationary subset of an initial segment `lam < K`. -/
def IsStationaryIn (K : UncountableRegular) (lam : K.Idx) (S : K.Idx → Prop) : Prop :=
  ∀ C, IsClubIn K lam C → ∃ α, K.lt α lam ∧ C α ∧ S α

/-- Diagonal intersection $\Delta_{\alpha < \kappa} A_\alpha$. -/
def DiagInter (K : UncountableRegular) (A : K.Idx → K.Idx → Prop) : K.Idx → Prop :=
  fun β => ∀ α, K.lt α β → A α β

/-- The Mahlo operation $M(S) = \{ \lambda < \kappa \mid \lambda \text{ regular and } S \cap \lambda \text{ stationary in } \lambda \}$. -/
def mahloOp (K : UncountableRegular) (S : K.Idx → Prop) : K.Idx → Prop :=
  fun lam => IsReg K lam ∧ IsStationaryIn K lam S

/-- Finite iterates of the Mahlo operation: `mahloIter K 0 S = S`, `mahloIter K (n+1) S = mahloOp K (mahloIter K n S)`. -/
def mahloIter (K : UncountableRegular) : Nat → (K.Idx → Prop) → (K.Idx → Prop)
  | 0, S => S
  | n + 1, S => mahloOp K (mahloIter K n S)

/-- A normal filter on `K` that is greatly Mahlo: proper, upward closed, closed under
binary and diagonal intersections, contains all clubs and `IsReg K`, and closed under `mahloOp K`. -/
structure IsGreatlyMahloFilter (K : UncountableRegular) (F : (K.Idx → Prop) → Prop) : Prop where
  nonempty : ∀ A, F A → ∃ α, A α
  upward : ∀ A B, F A → (∀ α, A α → B α) → F B
  inter_mem : ∀ A B, F A → F B → F (fun α => A α ∧ B α)
  club_mem : ∀ C, IsClub K C → F C
  diagInter_mem : ∀ A : K.Idx → K.Idx → Prop, (∀ α, F (A α)) → F (DiagInter K A)
  reg_mem : F (IsReg K)
  mahlo_mem : ∀ S, F S → F (mahloOp K S)

/-- An abstract well-order indexing transfinite Mahlo hierarchies (including ordinals $\ge \kappa$). -/
structure OrdIndex where
  A : Type
  lt : A → A → Prop
  wf : WellFounded lt

/-- A transfinite Mahlo tower over `O` starting from `IsReg K` where every level `a`
either is `IsReg K`, is a Mahlo reflection `mahloOp K (M b)` of a predecessor `b < a`,
or is a diagonal intersection `DiagInter K (fun ξ => M (f ξ))` of predecessors `f ξ < a`. -/
def IsMahloTower (K : UncountableRegular) (O : OrdIndex) (M : O.A → K.Idx → Prop) : Prop :=
  ∀ a : O.A,
    (∀ lam, IsReg K lam → M a lam) ∨
    (∃ b, O.lt b a ∧ ∀ lam, mahloOp K (M b) lam → M a lam) ∨
    (∃ f : K.Idx → O.A, (∀ ξ, O.lt (f ξ) a) ∧ ∀ lam, DiagInter K (fun ξ => M (f ξ)) lam → M a lam)

/-- First-order formulas over the language `{<, =, U₁, U₂, R}` with unary parameter `U₁`,
binary parameter `U₂`, and binary second-order variable `R`. -/
inductive FOFormula : Type where
  | bot : FOFormula
  | lt : Nat → Nat → FOFormula
  | eq : Nat → Nat → FOFormula
  | u1 : Nat → FOFormula
  | u2 : Nat → Nat → FOFormula
  | r2 : Nat → Nat → FOFormula
  | imp : FOFormula → FOFormula → FOFormula
  | all : Nat → FOFormula → FOFormula

/-- Update a variable assignment at index `i`. -/
def envUpdate {X : Type} (env : Nat → X) (i : Nat) (v : X) : Nat → X :=
  fun j => if j = i then v else env j

/-- First-order satisfaction on the full cardinal `K`. -/
def EvalFO (K : UncountableRegular) (U1 : K.Idx → Prop) (U2 : K.Idx → K.Idx → Prop)
    (R : K.Idx → K.Idx → Prop) : FOFormula → (Nat → K.Idx) → Prop
  | .bot, _ => False
  | .lt i j, env => K.lt (env i) (env j)
  | .eq i j, env => env i = env j
  | .u1 i, env => U1 (env i)
  | .u2 i j, env => U2 (env i) (env j)
  | .r2 i j, env => R (env i) (env j)
  | .imp φ ψ, env => EvalFO K U1 U2 R φ env → EvalFO K U1 U2 R ψ env
  | .all i φ, env => ∀ x : K.Idx, EvalFO K U1 U2 R φ (envUpdate env i x)

/-- First-order satisfaction restricted to an initial segment `lam < K`. -/
def EvalFOIn (K : UncountableRegular) (lam : K.Idx) (U1 : K.Idx → Prop) (U2 : K.Idx → K.Idx → Prop)
    (R : K.Idx → K.Idx → Prop) : FOFormula → (Nat → K.Idx) → Prop
  | .bot, _ => False
  | .lt i j, env => K.lt (env i) (env j)
  | .eq i j, env => env i = env j
  | .u1 i, env => U1 (env i)
  | .u2 i j, env => U2 (env i) (env j)
  | .r2 i j, env => R (env i) (env j)
  | .imp φ ψ, env => EvalFOIn K lam U1 U2 R φ env → EvalFOIn K lam U1 U2 R ψ env
  | .all i φ, env => ∀ x : K.Idx, K.lt x lam → EvalFOIn K lam U1 U2 R φ (envUpdate env i x)

/-- $\Pi^1_1$-indescribability (weak compactness) of `K`: every $\Pi^1_1$ sentence
holding in `(K, <, U₁, U₂)` reflects to some initial segment `lam < K`. -/
def IsPi11Indescribable (K : UncountableRegular) : Prop :=
  ∀ (φ : FOFormula) (U1 : K.Idx → Prop) (U2 : K.Idx → K.Idx → Prop),
    (∀ R : K.Idx → K.Idx → Prop, EvalFO K U1 U2 R φ (fun _ => K.zero)) →
    ∃ lam : K.Idx, K.lt K.zero lam ∧
      ∀ R : K.Idx → K.Idx → Prop, EvalFOIn K lam U1 U2 R φ (fun _ => K.zero)

/-- $\Pi^1_1$-indescribability of an initial segment `lam < K`. -/
def IsPi11IndescribableIn (K : UncountableRegular) (lam : K.Idx) : Prop :=
  ∀ (φ : FOFormula) (U1 : K.Idx → Prop) (U2 : K.Idx → K.Idx → Prop),
    (∀ R : K.Idx → K.Idx → Prop, EvalFOIn K lam U1 U2 R φ (fun _ => K.zero)) →
    ∃ μ : K.Idx, K.lt K.zero μ ∧ K.lt μ lam ∧
      ∀ R : K.Idx → K.Idx → Prop, EvalFOIn K μ U1 U2 R φ (fun _ => K.zero)

/-- Main theorem for MO-319445 ($\alpha$-Mahlo vs. weakly compact / $\Pi^1_1$-indescribable cardinals):
1. **Club Filter & Diagonal Intersection**: On every uncountable regular cardinal `K`,
   clubs are closed under binary intersection and diagonal intersection `DiagInter`.
2. **$\Pi^1_1$-Indescribability Implies Mahlo & Stationary Reflection**: Every
   $\Pi^1_1$-indescribable cardinal `K` is Mahlo (`IsStationary K (IsReg K)`) and
   for every stationary `S`, `mahloOp K S` is stationary.
3. **Finite & Hyper-Mahlo ($\kappa$-Mahlo) Hierarchy**: Every $\Pi^1_1$-indescribable
   cardinal `K` satisfies `IsStationary K (mahloIter K n (IsReg K))` for all `n : Nat`,
   and `IsStationary K (DiagInter K (fun α => mahloOp K (A α)))` for every
   $\kappa$-sequence `A` of stationary sets.
4. **Greatly Mahlo Filter & Transfinite $\alpha$-Mahlo Towers**: For any greatly Mahlo
   normal filter `F` and any transfinite Mahlo tower `M` over an arbitrary well-order `O`,
   every level `M a` lies in `F` and is stationary in `K`.
5. **Strict Separation Above Every Finite Mahlo Level**: Below any $\Pi^1_1$-indescribable
   cardinal `K` and for every `n : Nat`, there exists `lam0 : K.Idx` which is
   `(n + 1)`-Mahlo (`mahloIter K (n + 1) (IsReg K) lam0`) yet NOT $\Pi^1_1$-indescribable
   (`¬ IsPi11IndescribableIn K lam0`).
6. **Constructive Non-Vacuity**: `Nonempty UncountableRegular` holds via $\omega_1$. -/
theorem main :
    (∀ (K : UncountableRegular),
       (∀ C₁ C₂, IsClub K C₁ → IsClub K C₂ → IsClub K (fun x => C₁ x ∧ C₂ x)) ∧
       (∀ A : K.Idx → K.Idx → Prop, (∀ α, IsClub K (A α)) → IsClub K (DiagInter K A))) ∧
    (∀ (K : UncountableRegular), IsPi11Indescribable K →
       IsStationary K (IsReg K) ∧
       ∀ S, IsStationary K S → IsStationary K (mahloOp K S)) ∧
    (∀ (K : UncountableRegular), IsPi11Indescribable K →
       (∀ n : Nat, IsStationary K (mahloIter K n (IsReg K))) ∧
       (∀ A : K.Idx → K.Idx → Prop, (∀ α, IsStationary K (A α)) →
         IsStationary K (DiagInter K (fun α => mahloOp K (A α))))) ∧
    (∀ (K : UncountableRegular) (F : (K.Idx → Prop) → Prop),
       IsGreatlyMahloFilter K F →
       ∀ (O : OrdIndex) (M : O.A → K.Idx → Prop),
         IsMahloTower K O M → ∀ a : O.A, F (M a) ∧ IsStationary K (M a)) ∧
    (∀ (K : UncountableRegular), IsPi11Indescribable K →
       ∀ n : Nat, ∃ lam0 : K.Idx,
         mahloIter K (n + 1) (IsReg K) lam0 ∧ ¬ IsPi11IndescribableIn K lam0) ∧
    Nonempty UncountableRegular := by
  sorry

end OMA.S_mo_319445
