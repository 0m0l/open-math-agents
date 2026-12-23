import Mathlib.Init

/-!
# Zero-sharp and sets of indiscernibles (MathOverflow 377207)

Silver showed that the existence of an uncountable set of order indiscernibles
in the constructible universe is equivalent to the existence of `0#`. This file
formalizes why the uncountability condition is essential and why a countable set
of order indiscernibles does not suffice to obtain the Ehrenfeucht-Mostowski
blueprint defining `0#`:

1. **Silver's Uncountability Criterion for EM Well-Foundedness**:
   For every first-order language `L`, every consistent Ehrenfeucht-Mostowski
   blueprint `B`, and every uncountable well-order `I` (into which every
   countable well-order strictly embeds, i.e., order type ≥ ω₁), if the
   Ehrenfeucht-Mostowski model `H(B, I)` is well-founded (`WellFounded (emLt B I)`),
   then `H(B, J)` is well-founded for *every* well-order `J`.
2. **Failure of Countable Well-Foundedness & Remarkability**:
   There exists a concrete first-order language `L₀`, a consistent EM-blueprint
   `B₀`, and a binary term `t₀` such that:
   - `H(B₀, ω)` over the countable well-order `ω` is well-founded;
   - `H(B₀, ω + 1)` over `ω + 1` is ill-founded;
   - `H(B₀, I)` is ill-founded for every uncountable well-order `I`;
   - `t₀(γ, δ) < γ` holds for all `γ < δ` in `ω`, yet `t₀(γ, δ₁) ≠ t₀(γ, δ₂)`
     in `H(B₀, ω)` for all `γ < δ₁ < δ₂` in `ω` (failure of Silver remarkability).
3. **Silver's Remarkability Theorem for Uncountable Indiscernibles**:
   In any structure with an order-indiscernible sequence `ι : I → M.Dom` having
   a point `γ₀ ∈ I` with countably many predecessors in `M` and uncountably many
   indiscernibles above `γ₀` (as in `L_{ω₁}`), every binary term `t(γ, δ)`
   bounded below `γ` must stabilize: `t(γ, δ₁) = t(γ, δ₂)` for all `γ < δ₁ < δ₂`.
-/

namespace OMA.S_mo_377207

/-- A strict linear order. -/
structure LinOrd where
  Carrier : Type
  lt : Carrier → Carrier → Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ {x y z}, lt x y → lt y z → lt x z
  trichot : ∀ x y, lt x y ∨ x = y ∨ lt y x

/-- A strictly order-preserving embedding between linear orders. -/
structure StrictMonoEmbed (A B : LinOrd) where
  toFun : A.Carrier → B.Carrier
  map_lt : ∀ {x y}, A.lt x y → B.lt (toFun x) (toFun y)

/-- A type is countable if it injects into `Nat`. -/
def IsCountable (α : Type) : Prop :=
  ∃ f : α → Nat, ∀ x y, f x = f y → x = y

/-- A linear order is a well-order if its strict order is well-founded. -/
def IsWellOrder (A : LinOrd) : Prop :=
  WellFounded A.lt

/-- An uncountable well-order: a well-order into which every countable
    well-order strictly embeds (characterizing order types ≥ ω₁). -/
def IsUncountableWellOrder (I : LinOrd) : Prop :=
  IsWellOrder I ∧
    ∀ (S : LinOrd), IsWellOrder S → IsCountable S.Carrier →
      Nonempty (StrictMonoEmbed S I)

/-- The countable well-order `ω = (Nat, <)`. -/
def NatOrder : LinOrd where
  Carrier := Nat
  lt := (· < ·)
  irrefl := Nat.lt_irrefl
  trans := Nat.lt_trans
  trichot := Nat.lt_trichotomy

/-- Strict order on `Option Nat` representing `ω + 1`, with `none` at the top. -/
def omegaPlusOneLt : Option Nat → Option Nat → Prop
  | some m, some n => m < n
  | some _, none => True
  | none, _ => False

/-- The countable well-order `ω + 1`. -/
def OmegaPlusOne : LinOrd where
  Carrier := Option Nat
  lt := omegaPlusOneLt
  irrefl := by
    intro x
    cases x with
    | none => exact fun h => h
    | some n => exact Nat.lt_irrefl n
  trans := by
    intro x y z hxy hyz
    match x, y, z with
    | none, _, _ => exact False.elim hxy
    | some _, none, _ => exact False.elim hyz
    | some _, some _, none => trivial
    | some _, some _, some _ => exact Nat.lt_trans hxy hyz
  trichot := by
    intro x y
    cases x with
    | none =>
      cases y with
      | none => exact Or.inr (Or.inl rfl)
      | some _ => exact Or.inr (Or.inr trivial)
    | some m =>
      cases y with
      | none => exact Or.inl trivial
      | some n =>
        rcases Nat.lt_trichotomy m n with h | rfl | h
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)

/-- A first-order language with a distinguished binary order relation `ltRel`. -/
structure FOLang where
  Func : Nat → Type
  Rel : Nat → Type
  ltRel : Rel 2

/-- First-order terms in `n` free variables over `L`. -/
inductive Term (L : FOLang) (n : Nat) : Type where
  | var : Fin n → Term L n
  | app : {k : Nat} → L.Func k → (Fin k → Term L n) → Term L n

/-- Variable renaming along `σ : Fin n → Fin m`. -/
def renameTerm {L : FOLang} {n m : Nat} (σ : Fin n → Fin m) : Term L n → Term L m
  | .var i => .var (σ i)
  | .app f args => .app f (fun j => renameTerm σ (args j))

/-- First-order formulas in `n` free variables over `L`. -/
inductive Formula (L : FOLang) : Nat → Type where
  | eq  : {n : Nat} → Term L n → Term L n → Formula L n
  | rel : {n k : Nat} → L.Rel k → (Fin k → Term L n) → Formula L n
  | bot : {n : Nat} → Formula L n
  | imp : {n : Nat} → Formula L n → Formula L n → Formula L n
  | all : {n : Nat} → Formula L (n + 1) → Formula L n

/-- An `L`-structure. -/
structure Structure (L : FOLang) where
  Dom : Type
  interpFunc : {k : Nat} → L.Func k → (Fin k → Dom) → Dom
  interpRel : {k : Nat} → L.Rel k → (Fin k → Dom) → Prop

/-- Prepending a new variable binding to an environment. -/
def consEnv {α : Type} {n : Nat} (x : α) (env : Fin n → α) : Fin (n + 1) → α :=
  fun i =>
    if h : i.val = 0 then x
    else env ⟨i.val - 1, by omega⟩

/-- Evaluation of a term in an `L`-structure. -/
def evalTerm {L : FOLang} (M : Structure L) {n : Nat} (env : Fin n → M.Dom) :
    Term L n → M.Dom
  | .var i => env i
  | .app f args => M.interpFunc f (fun j => evalTerm M env (args j))

/-- Tarski satisfaction for first-order formulas. -/
def Satisfies {L : FOLang} (M : Structure L) :
    {n : Nat} → (Fin n → M.Dom) → Formula L n → Prop
  | _, env, .eq t₁ t₂ => evalTerm M env t₁ = evalTerm M env t₂
  | _, env, .rel r args => M.interpRel r (fun j => evalTerm M env (args j))
  | _, _, .bot => False
  | _, env, .imp φ ψ => Satisfies M env φ → Satisfies M env ψ
  | _, env, .all φ => ∀ x : M.Dom, Satisfies M (consEnv x env) φ

/-- A finite tuple `a : Fin n → I.Carrier` is strictly increasing in `I`. -/
def IsStrictInc (I : LinOrd) {n : Nat} (a : Fin n → I.Carrier) : Prop :=
  ∀ i j : Fin n, i.val < j.val → I.lt (a i) (a j)

/-- The distinguished binary order relation `<` of an `L`-structure. -/
def structLt {L : FOLang} (M : Structure L) (x y : M.Dom) : Prop :=
  M.interpRel L.ltRel (fun i => if i.val = 0 then x else y)

/-- A map `ι : I.Carrier → M.Dom` is a set of full first-order order
    indiscernibles in `M`. -/
def IsOrderIndiscernibles {L : FOLang} (M : Structure L) (I : LinOrd)
    (ι : I.Carrier → M.Dom) : Prop :=
  (∀ x y, I.lt x y → structLt M (ι x) (ι y)) ∧
  (∀ (n : Nat) (φ : Formula L n) (a b : Fin n → I.Carrier),
    IsStrictInc I a → IsStrictInc I b →
    (Satisfies M (fun i => ι (a i)) φ ↔ Satisfies M (fun i => ι (b i)) φ))

/-- A consistent Ehrenfeucht-Mostowski blueprint over `L`, witnessed by an
    infinite sequence of order indiscernibles in a structure. -/
structure EMBlueprint (L : FOLang) where
  witness : Structure L
  indOrd : LinOrd
  seq : Nat → indOrd.Carrier
  seq_strict : ∀ i j : Nat, i < j → indOrd.lt (seq i) (seq j)
  indMap : indOrd.Carrier → witness.Dom
  isIndisc : IsOrderIndiscernibles witness indOrd indMap

/-- The complete theory of increasing `n`-tuples of indiscernibles determined
    by an EM-blueprint `B`. -/
def EMBlueprint.holds {L : FOLang} (B : EMBlueprint L) (n : Nat)
    (φ : Formula L n) : Prop :=
  Satisfies B.witness (fun i : Fin n => B.indMap (B.seq i.val)) φ

/-- A formal Skolem-hull element in the Ehrenfeucht-Mostowski model `H(B, I)`,
    represented by a term `t : Term L n` applied to a strictly increasing tuple
    of indiscernibles from `I`. -/
structure PreElem (L : FOLang) (I : LinOrd) where
  n : Nat
  term : Term L n
  tuple : Fin n → I.Carrier
  hinc : IsStrictInc I tuple

/-- Equality of elements in `H(B, I)` determined by the EM-blueprint `B`. -/
def emEqv {L : FOLang} (B : EMBlueprint L) (I : LinOrd)
    (p₁ p₂ : PreElem L I) : Prop :=
  ∃ (m : Nat) (c : Fin m → I.Carrier) (_ : IsStrictInc I c)
    (σ₁ : Fin p₁.n → Fin m) (σ₂ : Fin p₂.n → Fin m),
    (∀ i, c (σ₁ i) = p₁.tuple i) ∧
    (∀ j, c (σ₂ j) = p₂.tuple j) ∧
    B.holds m (.eq (renameTerm σ₁ p₁.term) (renameTerm σ₂ p₂.term))

/-- Strict order `<` on `H(B, I)` determined by the EM-blueprint `B`. -/
def emLt {L : FOLang} (B : EMBlueprint L) (I : LinOrd)
    (p₁ p₂ : PreElem L I) : Prop :=
  ∃ (m : Nat) (c : Fin m → I.Carrier) (_ : IsStrictInc I c)
    (σ₁ : Fin p₁.n → Fin m) (σ₂ : Fin p₂.n → Fin m),
    (∀ i, c (σ₁ i) = p₁.tuple i) ∧
    (∀ j, c (σ₂ j) = p₂.tuple j) ∧
    B.holds m (.rel L.ltRel (fun k =>
      if k.val = 0 then renameTerm σ₁ p₁.term else renameTerm σ₂ p₂.term))

/-- Canonical indiscernible generator `x ∈ I` inside `H(B, I)`. -/
def emIndisc (L : FOLang) (I : LinOrd) (x : I.Carrier) : PreElem L I :=
  ⟨1, .var ⟨0, by omega⟩, fun _ => x, fun i j hij => by omega⟩

/-- Binary Skolem term `t(γ, δ)` evaluated on an increasing pair `γ < δ` in `I`. -/
def emEval2 {L : FOLang} (I : LinOrd) (t : Term L 2)
    (γ δ : I.Carrier) (h : I.lt γ δ) : PreElem L I :=
  ⟨2, t, fun i => if i.val = 0 then γ else δ, by
    intro i j hij
    have hi : i.val = 0 := by omega
    have hj : j.val = 1 := by omega
    simp [hi, hj, h]⟩

/-- **Main Theorem (MathOverflow 377207 — Zero-sharp and sets of indiscernibles)**:
    Why uncountability of the set of indiscernibles is necessary to obtain the
    EM-blueprint defining `0#`, and why countable indiscernibles fail both
    universal well-foundedness and Silver remarkability. -/
theorem main :
    (∀ (L : FOLang) (B : EMBlueprint L) (I : LinOrd),
      IsUncountableWellOrder I →
      WellFounded (emLt B I) →
      ∀ (J : LinOrd), IsWellOrder J → WellFounded (emLt B J)) ∧
    (∃ (L₀ : FOLang) (B₀ : EMBlueprint L₀) (t₀ : Term L₀ 2),
      WellFounded (emLt B₀ NatOrder) ∧
      ¬ WellFounded (emLt B₀ OmegaPlusOne) ∧
      (∀ (I : LinOrd), IsUncountableWellOrder I → ¬ WellFounded (emLt B₀ I)) ∧
      (∀ (γ δ : Nat) (h : NatOrder.lt γ δ),
        emLt B₀ NatOrder (emEval2 NatOrder t₀ γ δ h) (emIndisc L₀ NatOrder γ)) ∧
      (∀ (γ δ₁ δ₂ : Nat) (h₁ : NatOrder.lt γ δ₁) (h₂ : NatOrder.lt γ δ₂),
        NatOrder.lt δ₁ δ₂ →
        ¬ emEqv B₀ NatOrder (emEval2 NatOrder t₀ γ δ₁ h₁) (emEval2 NatOrder t₀ γ δ₂ h₂))) ∧
    (∀ (L : FOLang) (M : Structure L) (I : LinOrd) (ι : I.Carrier → M.Dom),
      IsOrderIndiscernibles M I ι →
      (∃ γ₀ : I.Carrier,
        IsCountable { x : M.Dom // structLt M x (ι γ₀) } ∧
        ¬ IsCountable { δ : I.Carrier // I.lt γ₀ δ }) →
      ∀ (t : Term L 2),
        (∀ γ δ, I.lt γ δ →
          structLt M (evalTerm M (fun i => if i.val = 0 then ι γ else ι δ) t) (ι γ)) →
        ∀ γ δ₁ δ₂, I.lt γ δ₁ → I.lt δ₁ δ₂ →
          evalTerm M (fun i => if i.val = 0 then ι γ else ι δ₁) t =
          evalTerm M (fun i => if i.val = 0 then ι γ else ι δ₂) t) := by
  sorry

end OMA.S_mo_377207
