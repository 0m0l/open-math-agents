import Mathlib.Logic.Equiv.Defs

/-!
# Problem mo-296211: The Curry–Howard Isomorphism and models for an intuitionistic modal logic and its bimodal translation

Formalization of Propositional Lax Logic (PLL, Fairtlough–Mendler 1997), its Curry–Howard
computational semantics via strong monads (Moggi 1991), its bimodal S4 Gödel translation
`(-)^g` (`(◯M)^g = □_i ◇_m M^g` with fallible worlds), its algebraic Heyting–nucleus
semantics, and the classical-vs-intuitionistic modal collapse dichotomy:
- `(1a)` Proof-theoretic equivalence between Fairtlough–Mendler's Lax axioms
  (`◯R`, `◯M`, `◯S`, `◯-Mono`) and Moggi's monadic `return`/`bind` calculus;
- `(1b)` Curry–Howard computational soundness in every `StrongMonad` on `Type 0`;
- `(1c)` Soundness of the bimodal S4 Gödel translation `bimodalEval` on every
  `BimodalFrame` (`R_m ⊆ R_i` with hereditary fallible worlds);
- `(1d)` Algebraic soundness in every `LaxHeyting` (Heyting algebra with Lawvere–Tierney
  nucleus) plus the Classical Modal Collapse Theorem (Boolean + `j(⊥) ≤ ⊥` forces `j = id`);
- `(2a)` Explicit 2-world bimodal S4 frame witness separating PLL from modal collapse
  (`¬ ⊢ ◯P ⊃ P`) and from consistency of lax falsity (`¬ ⊢ ¬◯⊥`);
- `(2b)` Explicit 3-element Heyting chain witness with double-negation nucleus proving
  that `j(⊥) = ⊥` with `j ≠ id` and that even `¬◯⊥ ⊬ ◯P ⊃ P` in intuitionistic PLL.
-/

namespace OMA.S_mo_296211

/-! ### Section 1: Syntax and Dual Proof Systems of Propositional Lax Logic -/

/-- Formulas of Propositional Lax Logic (PLL). -/
inductive LaxForm : Type 0 where
  | bot : LaxForm
  | var : Nat → LaxForm
  | and : LaxForm → LaxForm → LaxForm
  | or : LaxForm → LaxForm → LaxForm
  | imp : LaxForm → LaxForm → LaxForm
  | lax : LaxForm → LaxForm
  deriving DecidableEq

/-- Fairtlough–Mendler natural deduction for Propositional Lax Logic (`◯R`, `◯M`, `◯S`, `◯-Mono`). -/
inductive LaxProv : List LaxForm → LaxForm → Prop where
  | ax {Γ A} : A ∈ Γ → LaxProv Γ A
  | botE {Γ A} : LaxProv Γ LaxForm.bot → LaxProv Γ A
  | andI {Γ A B} : LaxProv Γ A → LaxProv Γ B → LaxProv Γ (LaxForm.and A B)
  | andEL {Γ A B} : LaxProv Γ (LaxForm.and A B) → LaxProv Γ A
  | andER {Γ A B} : LaxProv Γ (LaxForm.and A B) → LaxProv Γ B
  | orIL {Γ A B} : LaxProv Γ A → LaxProv Γ (LaxForm.or A B)
  | orIR {Γ A B} : LaxProv Γ B → LaxProv Γ (LaxForm.or A B)
  | orE {Γ A B C} : LaxProv Γ (LaxForm.or A B) →
      LaxProv (A :: Γ) C → LaxProv (B :: Γ) C → LaxProv Γ C
  | impI {Γ A B} : LaxProv (A :: Γ) B → LaxProv Γ (LaxForm.imp A B)
  | impE {Γ A B} : LaxProv Γ (LaxForm.imp A B) → LaxProv Γ A → LaxProv Γ B
  | laxR {Γ A} : LaxProv Γ A → LaxProv Γ (LaxForm.lax A)
  | laxM {Γ A} : LaxProv Γ (LaxForm.lax (LaxForm.lax A)) → LaxProv Γ (LaxForm.lax A)
  | laxS {Γ A B} : LaxProv Γ (LaxForm.and (LaxForm.lax A) (LaxForm.lax B)) →
      LaxProv Γ (LaxForm.lax (LaxForm.and A B))
  | laxMono {Γ A B} : LaxProv [A] B → LaxProv Γ (LaxForm.lax A) → LaxProv Γ (LaxForm.lax B)

/-- Moggi's computational monadic natural deduction (`return` + `bind`). -/
inductive BindProv : List LaxForm → LaxForm → Prop where
  | ax {Γ A} : A ∈ Γ → BindProv Γ A
  | botE {Γ A} : BindProv Γ LaxForm.bot → BindProv Γ A
  | andI {Γ A B} : BindProv Γ A → BindProv Γ B → BindProv Γ (LaxForm.and A B)
  | andEL {Γ A B} : BindProv Γ (LaxForm.and A B) → BindProv Γ A
  | andER {Γ A B} : BindProv Γ (LaxForm.and A B) → BindProv Γ B
  | orIL {Γ A B} : BindProv Γ A → BindProv Γ (LaxForm.or A B)
  | orIR {Γ A B} : BindProv Γ B → BindProv Γ (LaxForm.or A B)
  | orE {Γ A B C} : BindProv Γ (LaxForm.or A B) →
      BindProv (A :: Γ) C → BindProv (B :: Γ) C → BindProv Γ C
  | impI {Γ A B} : BindProv (A :: Γ) B → BindProv Γ (LaxForm.imp A B)
  | impE {Γ A B} : BindProv Γ (LaxForm.imp A B) → BindProv Γ A → BindProv Γ B
  | ret {Γ A} : BindProv Γ A → BindProv Γ (LaxForm.lax A)
  | bind {Γ A B} : BindProv Γ (LaxForm.lax A) → BindProv (A :: Γ) (LaxForm.lax B) →
      BindProv Γ (LaxForm.lax B)

/-! ### Section 2: Curry–Howard Computational Semantics (Strong Monads on `Type 0`) -/

/-- A strong monad on `Type 0` (the Curry–Howard computational model of Lax Logic). -/
structure StrongMonad where
  T : Type 0 → Type 0
  ret : {α : Type 0} → α → T α
  bind : {α β : Type 0} → T α → (α → T β) → T β
  left_id : ∀ {α β : Type 0} (a : α) (f : α → T β), bind (ret a) f = f a
  right_id : ∀ {α : Type 0} (m : T α), bind m ret = m
  assoc : ∀ {α β γ : Type 0} (m : T α) (f : α → T β) (g : β → T γ),
    bind (bind m f) g = bind m (fun a => bind (f a) g)

/-- Curry–Howard type interpretation of a PLL formula in a `StrongMonad`. -/
def evalForm (M : StrongMonad) (ρ : Nat → Type 0) : LaxForm → Type 0
  | LaxForm.bot => Empty
  | LaxForm.var n => ρ n
  | LaxForm.and A B => evalForm M ρ A × evalForm M ρ B
  | LaxForm.or A B => Sum (evalForm M ρ A) (evalForm M ρ B)
  | LaxForm.imp A B => evalForm M ρ A → evalForm M ρ B
  | LaxForm.lax A => M.T (evalForm M ρ A)

/-- Curry–Howard type interpretation of a context as a nested product. -/
def evalCtx (M : StrongMonad) (ρ : Nat → Type 0) : List LaxForm → Type 0
  | [] => PUnit
  | A :: Γ => evalForm M ρ A × evalCtx M ρ Γ

/-! ### Section 3: Bimodal S4 Gödel Translation `(-)^g` (Fairtlough–Mendler 1997) -/

/-- A bimodal S4 Kripke frame `(W, R_i, R_m, F)` with intuitionistic preorder `R_i`,
modal preorder `R_m ⊆ R_i`, and `R_i`-hereditary set of fallible worlds `F`. -/
structure BimodalFrame where
  W : Type 0
  ri : W → W → Prop
  rm : W → W → Prop
  ri_refl : ∀ w, ri w w
  ri_trans : ∀ w u v, ri w u → ri u v → ri w v
  rm_refl : ∀ w, rm w w
  rm_trans : ∀ w u v, rm w u → rm u v → rm w v
  rm_sub_ri : ∀ w u, rm w u → ri w u
  fallible : W → Prop
  fallible_hered : ∀ w u, ri w u → fallible w → fallible u

/-- Fairtlough–Mendler's bimodal S4 Gödel translation `A^g` evaluated in a `BimodalFrame`:
- `⊥^g = □_i f`
- `p^g = □_i (p ∨ f)`
- `(A ∧ B)^g = A^g ∧ B^g`, `(A ∨ B)^g = A^g ∨ B^g`
- `(A ⊃ B)^g = □_i (A^g → B^g)`
- `(◯A)^g = □_i ◇_m A^g`. -/
def bimodalEval (Fr : BimodalFrame) (V : Nat → Fr.W → Prop) : LaxForm → Fr.W → Prop
  | LaxForm.bot, w => ∀ w', Fr.ri w w' → Fr.fallible w'
  | LaxForm.var n, w => ∀ w', Fr.ri w w' → V n w' ∨ Fr.fallible w'
  | LaxForm.and A B, w => bimodalEval Fr V A w ∧ bimodalEval Fr V B w
  | LaxForm.or A B, w => bimodalEval Fr V A w ∨ bimodalEval Fr V B w
  | LaxForm.imp A B, w => ∀ w', Fr.ri w w' → bimodalEval Fr V A w' → bimodalEval Fr V B w'
  | LaxForm.lax A, w => ∀ w', Fr.ri w w' → ∃ u, Fr.rm w' u ∧ bimodalEval Fr V A u

/-! ### Section 4: Algebraic Semantics (Heyting Algebras with Lawvere–Tierney Nucleus) -/

/-- A Heyting algebra equipped with a Lawvere–Tierney nucleus `nuc` modeling `◯`. -/
structure LaxHeyting where
  Carrier : Type 0
  le : Carrier → Carrier → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  bot : Carrier
  top : Carrier
  bot_le : ∀ a, le bot a
  le_top : ∀ a, le a top
  meet : Carrier → Carrier → Carrier
  meet_le_left : ∀ a b, le (meet a b) a
  meet_le_right : ∀ a b, le (meet a b) b
  le_meet : ∀ c a b, le c a → le c b → le c (meet a b)
  join : Carrier → Carrier → Carrier
  le_join_left : ∀ a b, le a (join a b)
  le_join_right : ∀ a b, le b (join a b)
  join_le : ∀ a b c, le a c → le b c → le (join a b) c
  imp : Carrier → Carrier → Carrier
  imp_adj : ∀ c a b, le (meet c a) b ↔ le c (imp a b)
  nuc : Carrier → Carrier
  nuc_infl : ∀ a, le a (nuc a)
  nuc_idem : ∀ a, le (nuc (nuc a)) (nuc a)
  nuc_meet : ∀ a b, le (meet (nuc a) (nuc b)) (nuc (meet a b))
  nuc_mono : ∀ a b, le a b → le (nuc a) (nuc b)

/-- Valuation of PLL formulas in a `LaxHeyting` algebra. -/
def heytingEval (H : LaxHeyting) (ρ : Nat → H.Carrier) : LaxForm → H.Carrier
  | LaxForm.bot => H.bot
  | LaxForm.var n => ρ n
  | LaxForm.and A B => H.meet (heytingEval H ρ A) (heytingEval H ρ B)
  | LaxForm.or A B => H.join (heytingEval H ρ A) (heytingEval H ρ B)
  | LaxForm.imp A B => H.imp (heytingEval H ρ A) (heytingEval H ρ B)
  | LaxForm.lax A => H.nuc (heytingEval H ρ A)

/-- A `LaxHeyting` algebra is Boolean (classical) if every element satisfies excluded middle. -/
def IsBoolean (H : LaxHeyting) : Prop :=
  ∀ a : H.Carrier, H.le H.top (H.join a (H.imp a H.bot))

/-! ### Section 5: Concrete Witnesses -/

/-- 2-world bimodal S4 frame (`false` non-fallible, `true` fallible, `R_i = R_m = (≤)`). -/
def twoWorldFrame : BimodalFrame where
  W := Bool
  ri w u := w = false ∨ u = true
  rm w u := w = false ∨ u = true
  ri_refl w := by cases w <;> simp
  ri_trans w u v h1 h2 := by cases w <;> cases u <;> cases v <;> simp_all
  rm_refl w := by cases w <;> simp
  rm_trans w u v h1 h2 := by cases w <;> cases u <;> cases v <;> simp_all
  rm_sub_ri _ _ h := h
  fallible w := w = true
  fallible_hered w u h hw := by cases w <;> cases u <;> simp_all

/-- The 3-element chain `0 < 1 < 2`. -/
inductive Three : Type 0 where
  | zero : Three
  | mid : Three
  | one : Three
  deriving DecidableEq

/-- Order on `Three`: `zero ≤ mid ≤ one`. -/
def threeLe : Three → Three → Prop
  | Three.zero, _ => True
  | Three.mid, Three.zero => False
  | Three.mid, _ => True
  | Three.one, Three.one => True
  | Three.one, _ => False

/-- Meet (min) on `Three`. -/
def threeMeet : Three → Three → Three
  | Three.zero, _ => Three.zero
  | _, Three.zero => Three.zero
  | Three.mid, _ => Three.mid
  | _, Three.mid => Three.mid
  | Three.one, Three.one => Three.one

/-- Join (max) on `Three`. -/
def threeJoin : Three → Three → Three
  | Three.one, _ => Three.one
  | _, Three.one => Three.one
  | Three.mid, _ => Three.mid
  | _, Three.mid => Three.mid
  | Three.zero, Three.zero => Three.zero

/-- Heyting implication on `Three`. -/
def threeImp : Three → Three → Three
  | Three.zero, _ => Three.one
  | Three.mid, Three.zero => Three.zero
  | Three.mid, _ => Three.one
  | Three.one, b => b

/-- Double-negation nucleus `j(x) = ¬¬x` on `Three`: `zero ↦ zero`, `mid ↦ one`, `one ↦ one`. -/
def threeNuc : Three → Three
  | Three.zero => Three.zero
  | Three.mid => Three.one
  | Three.one => Three.one

/-- The 3-element Heyting chain equipped with the double-negation nucleus. -/
def threeChainHeyting : LaxHeyting where
  Carrier := Three
  le := threeLe
  le_refl a := by cases a <;> trivial
  le_trans a b c h1 h2 := by cases a <;> cases b <;> cases c <;> simp_all [threeLe]
  le_antisymm a b h1 h2 := by cases a <;> cases b <;> simp_all [threeLe]
  bot := Three.zero
  top := Three.one
  bot_le a := by cases a <;> trivial
  le_top a := by cases a <;> trivial
  meet := threeMeet
  meet_le_left a b := by cases a <;> cases b <;> trivial
  meet_le_right a b := by cases a <;> cases b <;> trivial
  le_meet c a b h1 h2 := by cases c <;> cases a <;> cases b <;> simp_all [threeLe, threeMeet]
  join := threeJoin
  le_join_left a b := by cases a <;> cases b <;> trivial
  le_join_right a b := by cases a <;> cases b <;> trivial
  join_le a b c h1 h2 := by cases a <;> cases b <;> cases c <;> simp_all [threeLe, threeJoin]
  imp := threeImp
  imp_adj c a b := by cases c <;> cases a <;> cases b <;> simp [threeLe, threeMeet, threeImp]
  nuc := threeNuc
  nuc_infl a := by cases a <;> trivial
  nuc_idem a := by cases a <;> trivial
  nuc_meet a b := by cases a <;> cases b <;> trivial
  nuc_mono a b h := by cases a <;> cases b <;> simp_all [threeLe, threeNuc]

/-! ### Section 6: Main Theorem Statement -/

/-- Main theorem for `mo-296211`:
- `(1a)` Equivalence of Fairtlough–Mendler Lax Logic (`LaxProv`) and Moggi's monadic
  `return`/`bind` calculus (`BindProv`);
- `(1b)` Curry–Howard computational soundness in every `StrongMonad` on `Type 0`;
- `(1c)` Soundness of the bimodal S4 Gödel translation `bimodalEval` on every `BimodalFrame`;
- `(1d)` Algebraic soundness in every `LaxHeyting` algebra, plus the Classical Modal Collapse
  Theorem (Boolean + `j(⊥) ≤ ⊥` forces `j = id`);
- `(2a)` Non-collapse & fallible-world independence witnessed by `twoWorldFrame`:
  `¬ LaxProv [] (◯p₀ ⊃ p₀)` and `¬ LaxProv [] (◯⊥ ⊃ ⊥)`;
- `(2b)` Intuitionistic non-collapse even under `¬◯⊥` witnessed by `threeChainHeyting`:
  `j(⊥) ≤ ⊥`, `∃ a, j(a) ≠ a`, and `¬ LaxProv [◯⊥ ⊃ ⊥] (◯p₀ ⊃ p₀)`. -/
theorem main :
    -- (1a) Proof-theoretic equivalence of Fairtlough–Mendler Lax Logic and Moggi's bind calculus
    (∀ (Γ : List LaxForm) (A : LaxForm), LaxProv Γ A ↔ BindProv Γ A) ∧
    -- (1b) Curry–Howard computational soundness in every strong monad on Type 0
    (∀ (M : StrongMonad) (ρ : Nat → Type 0) (Γ : List LaxForm) (A : LaxForm),
      LaxProv Γ A → Nonempty (evalCtx M ρ Γ → evalForm M ρ A)) ∧
    -- (1c) Soundness of the bimodal S4 Gödel translation on every BimodalFrame
    (∀ (Fr : BimodalFrame) (V : Nat → Fr.W → Prop) (Γ : List LaxForm) (A : LaxForm),
      LaxProv Γ A →
      ∀ w : Fr.W, (∀ B ∈ Γ, bimodalEval Fr V B w) → bimodalEval Fr V A w) ∧
    -- (1d) Algebraic Heyting–nucleus soundness & Classical Modal Collapse Theorem
    ((∀ (H : LaxHeyting) (ρ : Nat → H.Carrier) (A : LaxForm),
        LaxProv [] A → H.le H.top (heytingEval H ρ A)) ∧
     (∀ H : LaxHeyting, IsBoolean H → H.le (H.nuc H.bot) H.bot →
        ∀ a : H.Carrier, H.nuc a = a)) ∧
    -- (2a) Non-collapse and fallible-world independence in PLL
    (¬ LaxProv [] (LaxForm.imp (LaxForm.lax (LaxForm.var 0)) (LaxForm.var 0)) ∧
     ¬ LaxProv [] (LaxForm.imp (LaxForm.lax LaxForm.bot) LaxForm.bot)) ∧
    -- (2b) Intuitionistic non-collapse even with ¬◯⊥ (3-element Heyting chain witness)
    (threeChainHeyting.le (threeChainHeyting.nuc threeChainHeyting.bot) threeChainHeyting.bot ∧
     (∃ a : threeChainHeyting.Carrier, threeChainHeyting.nuc a ≠ a) ∧
     ¬ LaxProv [LaxForm.imp (LaxForm.lax LaxForm.bot) LaxForm.bot]
         (LaxForm.imp (LaxForm.lax (LaxForm.var 0)) (LaxForm.var 0))) := by
  sorry

end OMA.S_mo_296211
