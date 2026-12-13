import Mathlib.Logic.Equiv.Defs

/-!
# `mo-284899` — Intersection of iterated powerset in NFU

Formalization of MathOverflow 284899
(<https://mathoverflow.net/questions/284899>):
In NFU (New Foundations with Urelements), we investigate the existence of the
iterated powerset intersection $\bigcap_{n \in \mathbb{N}} \mathcal{P}^n(x)$:

1. **Stratification Obstruction**: Under NFU stratification rules ($t(u) + 1 = t(v)$
   for $u \in v$, so $t(\mathcal{P}^n(x)) = t(x) + n$), no stratification can assign
   types to $y \in \mathcal{P}^{n_1}(x) \wedge y \in \mathcal{P}^{n_2}(x)$ for
   $n_1 \neq n_2$; hence stratified comprehension cannot directly form
   $\bigcap_{n \in \mathbb{N}} \mathcal{P}^n(x)$.
2. **Decreasing Chain & Greatest Fixed Point of Pure Sets**: In any NFU-powerset
   structure `NFUModel` (weak extensionality, urelements with no members, universal
   set $V$, exact powerset $\mathcal{P}$ on sets, binary intersection/union), for any
   powerset-closed set $x$ (i.e., $\mathcal{P}(x) \subseteq x$, in particular $x = V$), the sequence $\mathcal{P}^n(x)$ is
   decreasing, and the intersection class $\operatorname{Pure}(y) := \forall n,\, y \in \mathcal{P}^n(V)$
   is the greatest fixed point of $X \mapsto \{y \mid \operatorname{Set}(y) \wedge \forall z \in y,\, z \in X\}$.
3. **Pure Extensional Subuniverse & Cantor Infinity Obstruction**:
   - Whenever $W = \bigcap_{n \in \mathbb{N}} \mathcal{P}^n(V)$ exists as a set in $M$,
     we have $W \in W$, $\mathcal{P}(W) = W$, and the subuniverse $\{y \mid y \in W\}$
     is a pure extensional universe (full extensionality, universal set $W$, exact powerset).
   - No finite type `Fin n` can admit a surjection onto all its Boolean subsets (Cantor
     diagonalization), explaining why a full-powerset pure extensional subuniverse cannot
     be finite (contrasting with NFU's compatibility with finite universes).
4. **Independence via Non-Degenerate Positive and Negative Models**:
   - `pureInterModel` is a non-degenerate `NFUModel` with urelements and a strictly
     decreasing infinite chain $V \supsetneq \mathcal{P}(V) \supsetneq \mathcal{P}^2(V) \supsetneq \cdots$
     in which $\bigcap_{n \in \mathbb{N}} \mathcal{P}^n(x)$ exists as a set for every set $x$.
   - `noIterInterModel` is a non-degenerate `NFUModel` with urelements and a strictly
     decreasing infinite chain $V \supsetneq \mathcal{P}(V) \supsetneq \mathcal{P}^2(V) \supsetneq \cdots$
     in which $\bigcap_{n \in \mathbb{N}} \mathcal{P}^n(x)$ fails to exist as a set for every set $x$
     (in particular for $x = V$).
-/

namespace OMA.S_mo_284899

/-- Stratification constraints for a membership assertion `y ∈ P^n(x)`:
assigning integer type levels `t_y, t_x` requires `t_y + 1 = t_x + n`. -/
def IterMemStratified (t_y t_x : Int) (n : Nat) : Prop :=
  t_y + 1 = t_x + (n : Int)

/-- An NFU-powerset universe with urelements, weak extensionality, universal set `V`,
exact powerset `pow` on sets, and binary set intersection/union. -/
structure NFUModel where
  U : Type
  mem : U → U → Prop
  isSet : U → Prop
  /-- Urelements have no members. -/
  urelem_empty : ∀ u, ¬ isSet u → ∀ z, ¬ mem z u
  /-- Weak extensionality (extensionality for sets). -/
  ext : ∀ x y, isSet x → isSet y → (∀ z, mem z x ↔ mem z y) → x = y
  /-- Universal set `V`. -/
  V : U
  V_isSet : isSet V
  V_mem : ∀ z, mem z V
  /-- Powerset operator on sets. -/
  pow : U → U
  pow_isSet : ∀ x, isSet x → isSet (pow x)
  pow_mem : ∀ x, isSet x → ∀ y, mem y (pow x) ↔ isSet y ∧ ∀ z, mem z y → mem z x
  /-- Binary intersection on sets. -/
  inter : U → U → U
  inter_isSet : ∀ x y, isSet x → isSet y → isSet (inter x y)
  inter_mem : ∀ x y, isSet x → isSet y → ∀ z, mem z (inter x y) ↔ mem z x ∧ mem z y
  /-- Binary union on sets. -/
  union : U → U → U
  union_isSet : ∀ x y, isSet x → isSet y → isSet (union x y)
  union_mem : ∀ x y, isSet x → isSet y → ∀ z, mem z (union x y) ↔ mem z x ∨ mem z y

/-- Inclusion `x ⊆ y` in `M`. -/
def Subset (M : NFUModel) (x y : M.U) : Prop :=
  ∀ z, M.mem z x → M.mem z y

/-- Strict inclusion `x ⊂ y` in `M`. -/
def StrictSubset (M : NFUModel) (x y : M.U) : Prop :=
  Subset M x y ∧ ∃ z, M.mem z y ∧ ¬ M.mem z x

/-- Iterated powerset `P^n(x)` in `M`. -/
def iterP (M : NFUModel) : Nat → M.U → M.U
  | 0, x => x
  | n + 1, x => M.pow (iterP M n x)

/-- Membership in the external intersection class `⋂_{n ∈ ℕ} P^n(x)`. -/
def InIterPInter (M : NFUModel) (x y : M.U) : Prop :=
  ∀ n : Nat, M.mem y (iterP M n x)

/-- Hereditarily pure sets: `y ∈ ⋂_{n ∈ ℕ} P^n(V)`. -/
def IsPure (M : NFUModel) (y : M.U) : Prop :=
  InIterPInter M M.V y

/-- Existence of the intersection `⋂_{n ∈ ℕ} P^n(x)` as a set inside `M`. -/
def HasIterPInter (M : NFUModel) (x : M.U) : Prop :=
  ∃ w : M.U, M.isSet w ∧ ∀ y : M.U, M.mem y w ↔ InIterPInter M x y

/-- A pure extensional universe (full extensionality, universal set, exact powerset). -/
structure PureExtModel where
  U : Type
  mem : U → U → Prop
  ext : ∀ x y, (∀ z, mem z x ↔ mem z y) → x = y
  V : U
  V_mem : ∀ z, mem z V
  pow : U → U
  pow_mem : ∀ x y, mem y (pow x) ↔ ∀ z, mem z y → mem z x

/-- Carrier for the positive witness `pureInterModel`: an urelement, an infinite chain
`level k = P^k(V)`, and the pure Quine-atom fixed point `pureTop = ⋂_n P^n(V)`. -/
inductive PureChainU : Type where
  | urelem : PureChainU
  | level : Nat → PureChainU
  | pureTop : PureChainU

def pureChainMem : PureChainU → PureChainU → Prop
  | _, .urelem => False
  | .urelem, .level k => k = 0
  | .level m, .level k => k ≤ m + 1
  | .pureTop, .level _ => True
  | .pureTop, .pureTop => True
  | .urelem, .pureTop => False
  | .level _, .pureTop => False

def pureChainIsSet : PureChainU → Prop
  | .urelem => False
  | .level _ => True
  | .pureTop => True

def pureChainPow : PureChainU → PureChainU
  | .urelem => .urelem
  | .level k => .level (k + 1)
  | .pureTop => .pureTop

def pureChainInter : PureChainU → PureChainU → PureChainU
  | .level m, .level k => .level (Nat.max m k)
  | .pureTop, _ => .pureTop
  | _, .pureTop => .pureTop
  | .urelem, _ => .urelem
  | _, .urelem => .urelem

def pureChainUnion : PureChainU → PureChainU → PureChainU
  | .level m, .level k => .level (Nat.min m k)
  | .pureTop, x => x
  | x, .pureTop => x
  | .urelem, x => x
  | x, .urelem => x

/-- Positive non-degenerate witness: an `NFUModel` with urelements and strictly decreasing
`P^n(V)` in which `⋂_{n ∈ ℕ} P^n(x)` exists as a set for every set `x`. -/
def pureInterModel : NFUModel where
  U := PureChainU
  mem := pureChainMem
  isSet := pureChainIsSet
  urelem_empty := fun u hu z => by cases u with
    | urelem => exact fun h => h
    | level _ => exact absurd trivial hu
    | pureTop => exact absurd trivial hu
  ext := fun x y hx hy h => by
    cases x with
    | urelem => exact absurd hx (fun hf => hf)
    | pureTop =>
        cases y with
        | urelem => exact absurd hy (fun hf => hf)
        | pureTop => rfl
        | level k =>
            have hk : pureChainMem (.level k) (.level k) := Nat.le_succ k
            exact False.elim ((h (.level k)).mpr hk)
    | level m =>
        cases y with
        | urelem => exact absurd hy (fun hf => hf)
        | pureTop =>
            have hm : pureChainMem (.level m) (.level m) := Nat.le_succ m
            exact False.elim ((h (.level m)).mp hm)
        | level k =>
            congr 1
            cases m with
            | zero =>
                cases k with
                | zero => rfl
                | succ k =>
                    have h0 : pureChainMem .urelem (.level 0) := rfl
                    have hk := (h .urelem).mp h0
                    exact absurd hk (Nat.succ_ne_zero k)
            | succ m =>
                cases k with
                | zero =>
                    have h0 : pureChainMem .urelem (.level 0) := rfl
                    have hm := (h .urelem).mpr h0
                    exact absurd hm (Nat.succ_ne_zero m)
                | succ k =>
                    have h1 : k + 1 ≤ m + 1 := (h (.level m)).mp (Nat.le_refl _)
                    have h2 : m + 1 ≤ k + 1 := (h (.level k)).mpr (Nat.le_refl _)
                    exact Nat.le_antisymm h2 h1
  V := .level 0
  V_isSet := trivial
  V_mem := fun z => by cases z with
    | urelem => rfl
    | level _ => exact Nat.zero_le _
    | pureTop => trivial
  pow := pureChainPow
  pow_isSet := fun x hx => by cases x with
    | urelem => exact absurd hx (fun hf => hf)
    | level _ => trivial
    | pureTop => trivial
  pow_mem := fun x hx y => by
    cases x with
    | urelem => exact absurd hx (fun hf => hf)
    | pureTop =>
        cases y with
        | urelem =>
            constructor
            · exact False.elim
            · intro ⟨hf, _⟩; exact False.elim hf
        | pureTop =>
            constructor
            · intro _; refine ⟨trivial, fun z hz => hz⟩
            · intro _; trivial
        | level m =>
            constructor
            · exact False.elim
            · intro ⟨_, hsub⟩
              exact hsub (.level m) (Nat.le_succ m)
    | level k =>
        cases y with
        | urelem =>
            constructor
            · intro h; exact absurd h (Nat.succ_ne_zero k)
            · intro ⟨hf, _⟩; exact False.elim hf
        | pureTop =>
            constructor
            · intro _; refine ⟨trivial, fun z hz => ?_⟩
              cases z with
              | urelem => exact False.elim hz
              | level _ => exact False.elim hz
              | pureTop => trivial
            · intro _; trivial
        | level m =>
            constructor
            · intro hle
              refine ⟨trivial, fun z hz => ?_⟩
              cases z with
              | urelem =>
                  have hm0 : m = 0 := hz
                  subst hm0
                  have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hle)
                  exact hk0
              | pureTop => trivial
              | level j =>
                  exact Nat.le_trans (Nat.le_of_succ_le_succ hle) hz
            · intro ⟨_, hsub⟩
              cases m with
              | zero =>
                  have hk0 : k = 0 := hsub .urelem rfl
                  subst hk0
                  exact Nat.le_refl 1
              | succ m =>
                  have hkm : k ≤ m + 1 := hsub (.level m) (Nat.le_refl _)
                  exact Nat.succ_le_succ hkm
  inter := pureChainInter
  inter_isSet := fun x y hx hy => by
    cases x with
    | urelem => exact False.elim hx
    | level _ => cases y with | urelem => exact False.elim hy | level _ => trivial | pureTop => trivial
    | pureTop => cases y with | urelem => exact False.elim hy | level _ => trivial | pureTop => trivial
  inter_mem := fun x y hx hy z => by
    cases x with
    | urelem => exact absurd hx (fun hf => hf)
    | pureTop =>
        cases y with
        | urelem => exact absurd hy (fun hf => hf)
        | pureTop => exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩
        | level k =>
            cases z <;> simp [pureChainInter, pureChainMem]
    | level m =>
        cases y with
        | urelem => exact absurd hy (fun hf => hf)
        | pureTop =>
            cases z <;> simp [pureChainInter, pureChainMem]
        | level k =>
            cases z with
            | urelem =>
                change Nat.max m k = 0 ↔ m = 0 ∧ k = 0
                simp only [Nat.max_def]; split <;> constructor <;> intro h <;> first | exact ⟨by omega, by omega⟩ | omega
            | pureTop => exact ⟨fun _ => ⟨trivial, trivial⟩, fun _ => trivial⟩
            | level j =>
                change Nat.max m k ≤ j + 1 ↔ m ≤ j + 1 ∧ k ≤ j + 1
                exact Nat.max_le
  union := pureChainUnion
  union_isSet := fun x y hx hy => by
    cases x with
    | urelem => exact False.elim hx
    | level _ => cases y with | urelem => exact False.elim hy | level _ => trivial | pureTop => trivial
    | pureTop => cases y with | urelem => exact False.elim hy | level _ => trivial | pureTop => trivial
  union_mem := fun x y hx hy z => by
    cases x with
    | urelem => exact absurd hx (fun hf => hf)
    | pureTop =>
        cases y with
        | urelem => exact absurd hy (fun hf => hf)
        | pureTop => exact ⟨Or.inl, fun h => h.elim id id⟩
        | level k =>
            cases z <;> simp [pureChainUnion, pureChainMem]
    | level m =>
        cases y with
        | urelem => exact absurd hy (fun hf => hf)
        | pureTop =>
            cases z <;> simp [pureChainUnion, pureChainMem]
        | level k =>
            cases z with
            | urelem =>
                change Nat.min m k = 0 ↔ m = 0 ∨ k = 0
                simp only [Nat.min_def]; split <;> constructor <;> intro h <;> first | exact Or.inl h | exact Or.inr h | (rcases h with rfl | rfl <;> omega)
            | pureTop => exact ⟨fun _ => Or.inl trivial, fun _ => trivial⟩
            | level j =>
                change Nat.min m k ≤ j + 1 ↔ m ≤ j + 1 ∨ k ≤ j + 1
                simp only [Nat.min_def]; split <;> constructor <;> intro h <;> first | exact Or.inl h | exact Or.inr h | (rcases h with h | h <;> omega)

/-- Carrier for the negative witness `noIterInterModel`: an urelement plus an infinite
decreasing powerset chain `some k = P^k(V)` with no intersection set. -/
def noIterMem : Option Nat → Option Nat → Prop
  | _, none => False
  | none, some k => k = 0
  | some m, some k => k ≤ m + 1

def noIterIsSet : Option Nat → Prop
  | none => False
  | some _ => True

def noIterPow : Option Nat → Option Nat
  | none => none
  | some k => some (k + 1)

def noIterInter : Option Nat → Option Nat → Option Nat
  | some m, some k => some (Nat.max m k)
  | _, _ => none

def noIterUnion : Option Nat → Option Nat → Option Nat
  | some m, some k => some (Nat.min m k)
  | _, _ => none

/-- Negative non-degenerate witness: an `NFUModel` with urelements and strictly decreasing
`P^n(V)` in which `⋂_{n ∈ ℕ} P^n(x)` fails to exist as a set for every set `x`. -/
def noIterInterModel : NFUModel where
  U := Option Nat
  mem := noIterMem
  isSet := noIterIsSet
  urelem_empty := fun u hu z => by cases u with
    | none => exact fun h => h
    | some _ => exact absurd trivial hu
  ext := fun x y hx hy h => by
    cases x with
    | none => exact absurd hx (fun hf => hf)
    | some m =>
        cases y with
        | none => exact absurd hy (fun hf => hf)
        | some k =>
            congr 1
            cases m with
            | zero =>
                cases k with
                | zero => rfl
                | succ k => exact absurd ((h none).mp rfl) (Nat.succ_ne_zero k)
            | succ m =>
                cases k with
                | zero => exact absurd ((h none).mpr rfl) (Nat.succ_ne_zero m)
                | succ k =>
                    have h1 : k + 1 ≤ m + 1 := (h (some m)).mp (Nat.le_refl _)
                    have h2 : m + 1 ≤ k + 1 := (h (some k)).mpr (Nat.le_refl _)
                    exact Nat.le_antisymm h2 h1
  V := some 0
  V_isSet := trivial
  V_mem := fun z => by cases z with
    | none => rfl
    | some _ => exact Nat.zero_le _
  pow := noIterPow
  pow_isSet := fun x hx => by cases x with
    | none => exact absurd hx (fun hf => hf)
    | some _ => trivial
  pow_mem := fun x hx y => by
    cases x with
    | none => exact absurd hx (fun hf => hf)
    | some k =>
        cases y with
        | none =>
            constructor
            · intro h; exact absurd h (Nat.succ_ne_zero k)
            · intro ⟨hf, _⟩; exact False.elim hf
        | some m =>
            constructor
            · intro hle
              refine ⟨trivial, fun z hz => ?_⟩
              cases z with
              | none =>
                  have hm0 : m = 0 := hz
                  subst hm0
                  exact Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hle)
              | some j =>
                  exact Nat.le_trans (Nat.le_of_succ_le_succ hle) hz
            · intro ⟨_, hsub⟩
              cases m with
              | zero =>
                  have hk0 : k = 0 := hsub none rfl
                  subst hk0
                  exact Nat.le_refl 1
              | succ m =>
                  exact Nat.succ_le_succ (hsub (some m) (Nat.le_refl _))
  inter := noIterInter
  inter_isSet := fun x y hx hy => by
    cases x with
    | none => exact False.elim hx
    | some _ => cases y with | none => exact False.elim hy | some _ => trivial
  inter_mem := fun x y hx hy z => by
    cases x with
    | none => exact absurd hx (fun hf => hf)
    | some m =>
        cases y with
        | none => exact absurd hy (fun hf => hf)
        | some k =>
            cases z with
            | none => change Nat.max m k = 0 ↔ m = 0 ∧ k = 0; simp only [Nat.max_def]; split <;> constructor <;> intro h <;> first | exact ⟨by omega, by omega⟩ | omega
            | some j => change Nat.max m k ≤ j + 1 ↔ m ≤ j + 1 ∧ k ≤ j + 1; exact Nat.max_le
  union := noIterUnion
  union_isSet := fun x y hx hy => by
    cases x with
    | none => exact False.elim hx
    | some _ => cases y with | none => exact False.elim hy | some _ => trivial
  union_mem := fun x y hx hy z => by
    cases x with
    | none => exact absurd hx (fun hf => hf)
    | some m =>
        cases y with
        | none => exact absurd hy (fun hf => hf)
        | some k =>
            cases z with
            | none => change Nat.min m k = 0 ↔ m = 0 ∨ k = 0; simp only [Nat.min_def]; split <;> constructor <;> intro h <;> first | exact Or.inl h | exact Or.inr h | (rcases h with rfl | rfl <;> omega)
            | some j => change Nat.min m k ≤ j + 1 ↔ m ≤ j + 1 ∨ k ≤ j + 1; simp only [Nat.min_def]; split <;> constructor <;> intro h <;> first | exact Or.inl h | exact Or.inr h | (rcases h with h | h <;> omega)

/-- Main theorem for `mo-284899`: stratification obstruction, coinductive pure-set
characterization, pure extensional subuniverse & Cantor infinity obstruction, and
independence of `⋂_{n ∈ ℕ} P^n(x)` from the NFU-powerset axioms. -/
theorem main :
    /- 1. Stratification obstruction: no stratification satisfies `y ∈ P^{n₁}(x)` and `y ∈ P^{n₂}(x)`
          for distinct `n₁ ≠ n₂` -/
    (∀ (n₁ n₂ : Nat), n₁ ≠ n₂ →
      ¬ ∃ t_y t_x : Int, IterMemStratified t_y t_x n₁ ∧ IterMemStratified t_y t_x n₂) ∧
    /- 2. Decreasing chain & coinductive greatest-fixed-point characterization of `IsPure` -/
    (∀ (M : NFUModel),
      (∀ x : M.U, M.isSet x → Subset M (M.pow x) x →
        ∀ n : Nat, Subset M (iterP M (n + 1) x) (iterP M n x)) ∧
      (∀ n : Nat, Subset M (iterP M (n + 1) M.V) (iterP M n M.V)) ∧
      (∀ y : M.U, IsPure M y ↔ M.isSet y ∧ ∀ z : M.U, M.mem z y → IsPure M z) ∧
      (∀ Q : M.U → Prop, (∀ y, Q y → M.isSet y ∧ ∀ z, M.mem z y → Q z) →
        ∀ y, Q y → IsPure M y)) ∧
    /- 3. Existence of `W = ⋂_n P^n(V)` yields a pure extensional subuniverse with `W ∈ W`, `P(W) = W`,
          and Cantor's theorem rules out any finite full-powerset surjection -/
    ((∀ (M : NFUModel) (W : M.U),
      M.isSet W → (∀ y : M.U, M.mem y W ↔ IsPure M y) →
        M.mem W W ∧ M.pow W = W ∧
        ∃ (P : PureExtModel) (e : P.U ≃ { y : M.U // M.mem y W }),
          (∀ a b : P.U, P.mem a b ↔ M.mem (e a).val (e b).val) ∧
          (e P.V).val = W ∧
          (∀ a : P.U, (e (P.pow a)).val = M.pow (e a).val)) ∧
     (∀ (n : Nat) (f : Fin n → (Fin n → Bool)),
        ∃ S : Fin n → Bool, ∀ x : Fin n, f x ≠ S)) ∧
    /- 4. Positive witness (`pureInterModel`): has urelements, strictly decreasing `P^n(V)`,
          and `⋂_n P^n(x)` exists as a set for every set `x` -/
    ((∃ u : pureInterModel.U, ¬ pureInterModel.isSet u) ∧
      (∀ n : Nat, StrictSubset pureInterModel
        (iterP pureInterModel (n + 1) pureInterModel.V)
        (iterP pureInterModel n pureInterModel.V)) ∧
      (∀ x : pureInterModel.U, pureInterModel.isSet x → HasIterPInter pureInterModel x) ∧
      (pureInterModel.mem PureChainU.pureTop PureChainU.pureTop ∧
        pureInterModel.pow PureChainU.pureTop = PureChainU.pureTop)) ∧
    /- 5. Negative witness (`noIterInterModel`): has urelements, strictly decreasing `P^n(V)`,
          and `⋂_n P^n(x)` fails to exist as a set for every set `x` (including `V`) -/
    ((∃ u : noIterInterModel.U, ¬ noIterInterModel.isSet u) ∧
      (∀ n : Nat, StrictSubset noIterInterModel
        (iterP noIterInterModel (n + 1) noIterInterModel.V)
        (iterP noIterInterModel n noIterInterModel.V)) ∧
      (∀ x : noIterInterModel.U, noIterInterModel.isSet x → ¬ HasIterPInter noIterInterModel x) ∧
      ¬ HasIterPInter noIterInterModel noIterInterModel.V) := by
  sorry

end OMA.S_mo_284899
