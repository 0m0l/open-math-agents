import Mathlib.Init

/-!
# Statement for `mo-281548`: The Finite Axiomatizability of `KP` Revisited

We formalize Kripke–Platek set theory without Infinity (`KPModel`: Extensionality,
Empty Set, Pairing, Union, syntactic `Δ₀`-Separation, syntactic `Δ₀`-Collection,
and `∈`-Foundation/Induction) over a genuine first-order set-theoretic syntax
`SetForm` in `{∈, =}`, and establish the four core questions and structural
dichotomy of `mo-281548`:

1. **Q2 (Finite Power Sets)**: In every model of `KP`, every finite set has a
   power set, and that power set is finite.
2. **Rank Existence & Q4 (Finite Rank Implies Finite)**: Every set in a `KP`
   model has a von Neumann ordinal rank; every set whose rank is a finite
   ordinal is finite.
3. **Q3 (Infinite Set Implies `ω` Exists)**: In any model of `KP`, if an
   infinite set exists, then the set `ω` of all finite ordinals exists.
4. **Dichotomy (`KP` vs `KPI`)**: Every model of `KP` either consists solely of
   finite sets or satisfies `KPI` (`ω` exists).
5. **Q1 (`Δ₁^KP`-Definability of Finiteness)**: Both finiteness and infinitude
   are defined by explicit syntactic `Σ₁` formulas (`finForm` and `infForm`)
   uniformly across all models of `KP`.
6. **Non-Degeneracy & Independence of Infinity**: Every `KP` model contains an
   injective embedding of all standard finite ordinals, and both sides of the
   `KP`/`KPI` dichotomy are realized by concrete `KP` models (Ackermann's `HF`
   and hereditarily countable sets `HSet`).
-/

namespace OMA.S_mo_281548

/-- First-order formulas in the language of set theory `{∈, =}` with de Bruijn indices.
    In `ball b φ` and `bex b φ`, the bounding variable `b` is evaluated in the outer
    environment before extending the environment with the bound variable at index `0`. -/
inductive SetForm : Type
  | mem (i j : Nat) : SetForm
  | eq (i j : Nat) : SetForm
  | bot : SetForm
  | imp (φ ψ : SetForm) : SetForm
  | and (φ ψ : SetForm) : SetForm
  | or (φ ψ : SetForm) : SetForm
  | ball (bound : Nat) (φ : SetForm) : SetForm
  | bex (bound : Nat) (φ : SetForm) : SetForm
  | all (φ : SetForm) : SetForm
  | ex (φ : SetForm) : SetForm

/-- Extend a variable assignment `ρ` by binding index `0` to `a`. -/
def extEnv {α : Type} (ρ : Nat → α) (a : α) : Nat → α
  | 0 => a
  | i + 1 => ρ i

/-- Tarski satisfaction for `SetForm` in a structure `(α, mem)`. -/
def SatSet {α : Type} (mem : α → α → Prop) (ρ : Nat → α) : SetForm → Prop
  | .mem i j => mem (ρ i) (ρ j)
  | .eq i j => ρ i = ρ j
  | .bot => False
  | .imp φ ψ => SatSet mem ρ φ → SatSet mem ρ ψ
  | .and φ ψ => SatSet mem ρ φ ∧ SatSet mem ρ ψ
  | .or φ ψ => SatSet mem ρ φ ∨ SatSet mem ρ ψ
  | .ball b φ => ∀ x : α, mem x (ρ b) → SatSet mem (extEnv ρ x) φ
  | .bex b φ => ∃ x : α, mem x (ρ b) ∧ SatSet mem (extEnv ρ x) φ
  | .all φ => ∀ x : α, SatSet mem (extEnv ρ x) φ
  | .ex φ => ∃ x : α, SatSet mem (extEnv ρ x) φ

/-- Syntactic `Δ₀` (bounded-quantifier) formulas of set theory. -/
def IsDelta0 : SetForm → Prop
  | .mem _ _ => True
  | .eq _ _ => True
  | .bot => True
  | .imp φ ψ => IsDelta0 φ ∧ IsDelta0 ψ
  | .and φ ψ => IsDelta0 φ ∧ IsDelta0 ψ
  | .or φ ψ => IsDelta0 φ ∧ IsDelta0 ψ
  | .ball _ φ => IsDelta0 φ
  | .bex _ φ => IsDelta0 φ
  | .all _ => False
  | .ex _ => False

/-- Syntactic `Σ₁` formulas: an existential prefix over a `Δ₀` matrix. -/
def IsSigma1 : SetForm → Prop
  | .ex φ => IsSigma1 φ
  | φ => IsDelta0 φ

/-- A model of Kripke–Platek set theory without the Axiom of Infinity (`KP`):
    Extensionality, Empty Set, Pairing, Union, syntactic `Δ₀`-Separation,
    syntactic `Δ₀`-Collection, and `∈`-Foundation (`WellFounded mem`). -/
structure KPModel where
  Carrier : Type
  mem : Carrier → Carrier → Prop
  ext : ∀ x y : Carrier, (∀ z : Carrier, mem z x ↔ mem z y) → x = y
  empty_ax : ∃ e : Carrier, ∀ z : Carrier, ¬ mem z e
  pair_ax : ∀ a b : Carrier, ∃ p : Carrier, ∀ z : Carrier, mem z p ↔ z = a ∨ z = b
  union_ax : ∀ a : Carrier, ∃ u : Carrier, ∀ z : Carrier, mem z u ↔ ∃ y : Carrier, mem y a ∧ mem z y
  delta0_sep : ∀ (φ : SetForm), IsDelta0 φ → ∀ (a : Carrier) (ρ : Nat → Carrier),
    ∃ s : Carrier, ∀ z : Carrier, mem z s ↔ mem z a ∧ SatSet mem (extEnv ρ z) φ
  delta0_coll : ∀ (φ : SetForm), IsDelta0 φ → ∀ (a : Carrier) (ρ : Nat → Carrier),
    (∀ x : Carrier, mem x a → ∃ y : Carrier, SatSet mem (extEnv (extEnv ρ x) y) φ) →
    ∃ b : Carrier, ∀ x : Carrier, mem x a → ∃ y : Carrier, mem y b ∧ SatSet mem (extEnv (extEnv ρ x) y) φ
  wf : WellFounded mem

/-! ### Semantic Set-Theoretic Concepts Inside Any `KPModel` -/

/-- `x` is the empty set in `M`. -/
def IsEmpty (M : KPModel) (x : M.Carrier) : Prop :=
  ∀ z : M.Carrier, ¬ M.mem z x

/-- `s` is the singleton `{a}` in `M`. -/
def IsSing (M : KPModel) (s a : M.Carrier) : Prop :=
  ∀ z : M.Carrier, M.mem z s ↔ z = a

/-- `p` is the unordered pair `{a, b}` in `M`. -/
def IsPair (M : KPModel) (p a b : M.Carrier) : Prop :=
  ∀ z : M.Carrier, M.mem z p ↔ z = a ∨ z = b

/-- `p` is the Kuratowski ordered pair `(a, b) = {{a}, {a, b}}` in `M`. -/
def IsKPair (M : KPModel) (p a b : M.Carrier) : Prop :=
  ∃ s q : M.Carrier, IsSing M s a ∧ IsPair M q a b ∧ IsPair M p s q

/-- `x ⊆ y` in `M`. -/
def IsSub (M : KPModel) (x y : M.Carrier) : Prop :=
  ∀ z : M.Carrier, M.mem z x → M.mem z y

/-- `p` is the full power set `𝒫(x)` in `M`. -/
def IsPowerSet (M : KPModel) (x p : M.Carrier) : Prop :=
  ∀ y : M.Carrier, M.mem y p ↔ IsSub M y x

/-- `f` is an injective function from `a` into `b` in `M` (as a set of Kuratowski pairs). -/
def IsInj (M : KPModel) (f a b : M.Carrier) : Prop :=
  (∀ p : M.Carrier, M.mem p f → ∃ x y : M.Carrier, M.mem x a ∧ M.mem y b ∧ IsKPair M p x y)
  ∧ (∀ x : M.Carrier, M.mem x a → ∃ y p : M.Carrier, M.mem y b ∧ M.mem p f ∧ IsKPair M p x y)
  ∧ (∀ x y₁ y₂ p₁ p₂ : M.Carrier, M.mem x a → M.mem y₁ b → M.mem y₂ b →
      M.mem p₁ f → M.mem p₂ f → IsKPair M p₁ x y₁ → IsKPair M p₂ x y₂ → y₁ = y₂)
  ∧ (∀ x₁ x₂ y p₁ p₂ : M.Carrier, M.mem x₁ a → M.mem x₂ a → M.mem y b →
      M.mem p₁ f → M.mem p₂ f → IsKPair M p₁ x₁ y → IsKPair M p₂ x₂ y → x₁ = x₂)

/-- `f` is a bijection from `a` onto `b` in `M`. -/
def IsBij (M : KPModel) (f a b : M.Carrier) : Prop :=
  IsInj M f a b
  ∧ (∀ y : M.Carrier, M.mem y b → ∃ x p : M.Carrier, M.mem x a ∧ M.mem p f ∧ IsKPair M p x y)

/-- `x` is a transitive set in `M`. -/
def IsTrans (M : KPModel) (x : M.Carrier) : Prop :=
  ∀ y z : M.Carrier, M.mem y x → M.mem z y → M.mem z x

/-- `x` is a von Neumann ordinal in `M` (transitive set of transitive sets). -/
def IsOrd (M : KPModel) (x : M.Carrier) : Prop :=
  IsTrans M x ∧ ∀ y : M.Carrier, M.mem y x → IsTrans M y

/-- `m` is the ordinal successor `n ∪ {n}` of `n` in `M`. -/
def IsSuccOf (M : KPModel) (m n : M.Carrier) : Prop :=
  ∀ z : M.Carrier, M.mem z m ↔ M.mem z n ∨ z = n

/-- `y` is a successor set in `M`. -/
def IsSucc (M : KPModel) (y : M.Carrier) : Prop :=
  ∃ z : M.Carrier, M.mem z y ∧ IsSuccOf M y z

/-- `n` is a finite ordinal (`n ∈ ω`): an ordinal such that `n` and all its
    members are `0` or successor ordinals (matching `mo-281548`). -/
def IsFinOrd (M : KPModel) (n : M.Carrier) : Prop :=
  IsOrd M n ∧ (IsEmpty M n ∨ IsSucc M n) ∧
    ∀ m : M.Carrier, M.mem m n → IsEmpty M m ∨ IsSucc M m

/-- `w` is the set `ω` of all finite ordinals in `M`. -/
def IsOmega (M : KPModel) (w : M.Carrier) : Prop :=
  ∀ z : M.Carrier, M.mem z w ↔ IsFinOrd M z

/-- `x` is finite in `M`: there is a finite ordinal `n` and a bijection `f : n ≃ x`. -/
def IsFinite (M : KPModel) (x : M.Carrier) : Prop :=
  ∃ n f : M.Carrier, IsFinOrd M n ∧ IsBij M f n x

/-- `h` is the von Neumann rank function on a transitive set `t` in `M`:
    each element `z ∈ t` is mapped to an ordinal `β` satisfying
    `δ ∈ β ↔ ∃ w ∈ z, ∃ γ, (w, γ) ∈ h ∧ (δ ∈ γ ∨ δ = γ)`. -/
def IsRankFunc (M : KPModel) (h t : M.Carrier) : Prop :=
  IsTrans M t
  ∧ (∀ p : M.Carrier, M.mem p h → ∃ z β : M.Carrier, M.mem z t ∧ IsOrd M β ∧ IsKPair M p z β)
  ∧ (∀ z : M.Carrier, M.mem z t → ∃ β p : M.Carrier, IsOrd M β ∧ M.mem p h ∧ IsKPair M p z β)
  ∧ (∀ z β₁ β₂ p₁ p₂ : M.Carrier, M.mem p₁ h → M.mem p₂ h →
      IsKPair M p₁ z β₁ → IsKPair M p₂ z β₂ → β₁ = β₂)
  ∧ (∀ z β p : M.Carrier, M.mem p h → IsKPair M p z β →
      ∀ δ : M.Carrier, M.mem δ β ↔
        ∃ w γ q : M.Carrier, M.mem w z ∧ M.mem q h ∧ IsKPair M q w γ ∧ (M.mem δ γ ∨ δ = γ))

/-- `α` is the von Neumann rank of `x` in `M`, witnessed by a rank function on a
    transitive set `t ∋ x`. -/
def IsRank (M : KPModel) (x α : M.Carrier) : Prop :=
  ∃ t h p : M.Carrier, M.mem x t ∧ IsRankFunc M h t ∧ M.mem p h ∧ IsKPair M p x α

/-! ### Explicit Syntactic `Σ₁` Formulas for Finiteness and Infinitude (`Q1`) -/

/-- `Δ₀` formula expressing `v_x = ∅`. -/
def fEmpty (x : Nat) : SetForm :=
  .ball x .bot

/-- `Δ₀` formula expressing `v_s = {v_a}`. -/
def fSing (s a : Nat) : SetForm :=
  .and (.mem a s) (.ball s (.eq 0 (a + 1)))

/-- `Δ₀` formula expressing `v_p = {v_a, v_b}`. -/
def fPair (p a b : Nat) : SetForm :=
  .and (.mem a p) (.and (.mem b p) (.ball p (.or (.eq 0 (a + 1)) (.eq 0 (b + 1)))))

/-- `Δ₀` formula expressing `v_p = (v_a, v_b)` (Kuratowski pair). -/
def fKPair (p a b : Nat) : SetForm :=
  .bex p (.bex (p + 1)
    (.and (fSing 1 (a + 2))
      (.and (fPair 0 (a + 2) (b + 2)) (fPair (p + 2) 1 0))))

/-- `Δ₀` formula expressing that `v_f` is an injection from `v_a` into `v_b`. -/
def fInj (f a b : Nat) : SetForm :=
  .and (.ball f (.bex (a + 1) (.bex (b + 2) (fKPair 2 1 0))))
    (.and (.ball a (.bex (b + 1) (.bex (f + 2) (fKPair 0 2 1))))
      (.and
        (.ball a (.ball (b + 1) (.ball (b + 2)
          (.imp (.and (.bex (f + 3) (fKPair 0 3 2)) (.bex (f + 3) (fKPair 0 3 1)))
            (.eq 1 0)))))
        (.ball a (.ball (a + 1) (.ball (b + 2)
          (.imp (.and (.bex (f + 3) (fKPair 0 3 1)) (.bex (f + 3) (fKPair 0 2 1)))
            (.eq 2 1)))))))

/-- `Δ₀` formula expressing that `v_f` is a bijection from `v_a` onto `v_b`. -/
def fBij (f a b : Nat) : SetForm :=
  .and (fInj f a b) (.ball b (.bex (a + 1) (.bex (f + 2) (fKPair 0 1 2))))

/-- `Δ₀` formula expressing that `v_x` is transitive. -/
def fTrans (x : Nat) : SetForm :=
  .ball x (.ball 0 (.mem 0 (x + 2)))

/-- `Δ₀` formula expressing that `v_x` is a von Neumann ordinal. -/
def fOrd (x : Nat) : SetForm :=
  .and (fTrans x) (.ball x (fTrans 0))

/-- `Δ₀` formula expressing `v_m = v_n ∪ {v_n}`. -/
def fSuccOf (m n : Nat) : SetForm :=
  .and (.mem n m)
    (.and (.ball n (.mem 0 (m + 1)))
      (.ball m (.or (.mem 0 (n + 1)) (.eq 0 (n + 1)))))

/-- `Δ₀` formula expressing that `v_y` is a successor set. -/
def fSucc (y : Nat) : SetForm :=
  .bex y (fSuccOf (y + 1) 0)

/-- `Δ₀` formula expressing that `v_n` is a finite ordinal. -/
def fFinOrd (n : Nat) : SetForm :=
  .and (fOrd n)
    (.and (.or (fEmpty n) (fSucc n))
      (.ball n (.or (fEmpty 0) (fSucc 0))))

/-- `Δ₀` formula expressing that `v_w` is `ω`. -/
def fOmega (w : Nat) : SetForm :=
  .and (.bex w (fEmpty 0))
    (.and (.ball w (fFinOrd 0))
      (.ball w (.bex (w + 1) (fSuccOf 0 1))))

/-- Syntactic `Σ₁` formula defining "`v₀` is finite" in `KP`. -/
def finForm : SetForm :=
  .ex (.ex (.and (fFinOrd 1) (fBij 0 1 2)))

/-- Syntactic `Σ₁` formula defining "`v₀` is infinite" in `KP` (via `ω` and `Σ₁`-Collection). -/
def infForm : SetForm :=
  .ex (.ex (.and (fOmega 1) (.ball 1 (.bex 1 (fInj 0 1 4)))))

/-- Main theorem resolving Questions 1–4 and the `KP`/`KPI` dichotomy of `mo-281548`. -/
theorem main :
    -- 1. Q2: For every finite set `x` in any `KP` model, `𝒫(x)` exists and is finite
    (∀ (M : KPModel) (x : M.Carrier), IsFinite M x → ∃ p : M.Carrier, IsPowerSet M x p ∧ IsFinite M p)
    -- 2. Every set in any `KP` model has a von Neumann ordinal rank
    ∧ (∀ (M : KPModel) (x : M.Carrier), ∃ α : M.Carrier, IsRank M x α)
    -- 3. Q4: Every set of finite rank in any `KP` model is finite
    ∧ (∀ (M : KPModel) (x α : M.Carrier), IsRank M x α → IsFinOrd M α → IsFinite M x)
    -- 4. Q3: If an infinite set exists in a `KP` model, then `ω` exists
    ∧ (∀ (M : KPModel), (∃ x : M.Carrier, ¬ IsFinite M x) → ∃ w : M.Carrier, IsOmega M w)
    -- 5. KP / KPI Dichotomy: every `KP` model either has only finite sets or contains `ω`
    ∧ (∀ (M : KPModel), (∀ x : M.Carrier, IsFinite M x) ∨ (∃ w : M.Carrier, IsOmega M w))
    -- 6. Q1: Finiteness is syntactically `Δ₁^KP` (`finForm` and `infForm` are both `Σ₁`)
    ∧ (IsSigma1 finForm ∧ IsSigma1 infForm
        ∧ ∀ (M : KPModel) (x : M.Carrier),
            (SatSet M.mem (fun _ => x) finForm ↔ IsFinite M x)
            ∧ (SatSet M.mem (fun _ => x) infForm ↔ ¬ IsFinite M x))
    -- 7. Non-degeneracy: every `KP` model contains an injective copy of all standard finite ordinals
    ∧ (∀ (M : KPModel), ∃ emb : Nat → M.Carrier,
        (∀ i j : Nat, i ≠ j → emb i ≠ emb j) ∧ (∀ n : Nat, IsFinOrd M (emb n)))
    -- 8. Independence of Infinity: concrete `KP` models realize both `KP + ¬Inf` and `KPI`
    ∧ (∃ M : KPModel, (∀ x : M.Carrier, IsFinite M x) ∧ ¬ ∃ w : M.Carrier, IsOmega M w)
    ∧ (∃ M : KPModel, (∃ w : M.Carrier, IsOmega M w) ∧ (∃ x : M.Carrier, ¬ IsFinite M x)) := by
  sorry

end OMA.S_mo_281548
