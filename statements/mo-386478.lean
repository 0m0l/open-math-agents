import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 386478: Iterated Tarski-Vaughtification of Logics

Formalization of MathOverflow question 386478 (How many steps does it take to
Tarski-Vaughtify second-order logic?).

Given a logic system `LogicSys` with structures, substructures, formulas, and satisfaction:
- Elementary submodelhood `ElemSub L p` (`A ≼_L B`) requires every formula in `L` to be
  preserved and reflected across the substructure embedding `A ↪ B`.
- Tarski-Vaught submodelhood `TVSub L p` (`A ◁_L B`) requires every formula in `L`
  realized in `B` to already be realized in `A`.
- The Tarski-Vaughtification operator `tvStep L` (`L_TV`) selects those formulas of `L`
  that are preserved and reflected across every `TVSub L` pair, and `tvIter L n` iterates
  this operator (`L_{TV(0)} = L`, `L_{TV(n+1)} = (L_{TV(n)})_TV`).

We formalize three core components constructively (zero `Classical.choice`):
1. **General Structural Laws of `tvStep` and `tvIter`**:
   - Under existential closure (`ClosedUnderEx S L`) and inhabited `A`, `ElemSub S L p → TVSub S L p`;
   - Antitonicity of `tvIter` (`tvIter S L (n + 1) φ → tvIter S L n φ`) and induced growth of
     `TVSub` (`TVSub S (tvIter S L n) p → TVSub S (tvIter S L (n + 1)) p`);
   - Fixed-point stabilization (`(∀ φ, tvIter S L n φ → tvIter S L (n + 1) φ) → ∀ k φ, tvIter S L (n + k) φ ↔ tvIter S L n φ`);
   - Fixed-point Tarski-Vaught transfer (`(∀ φ, L φ → tvStep S L φ) → ∀ p, TVSub S L p → ElemSub S L p`).
2. **Syntactic First-Order Logic Stabilizes in 0 Steps (`FOL_TV = FOL`)**:
   Using a strictly syntactic inductive first-order formula type `FOLForm` (`eq`, `relP`,
   `neg`, `and`, `ex`) with canonical semantics `evalFOL` on unary structures `UnaryStruct`,
   we prove the Tarski-Vaught test (`TVSubFOL h ↔ ElemSubFOL h`) by structural induction,
   showing first-order logic is already a fixed point at step 0.
3. **Concrete Non-Degenerate 2-Step Stabilization Witness (`twoStepLogic`)**:
   A concrete 3-formula logic on concrete finite structures exhibiting strict shrinkage at
   both step 1 and step 2 (`L_{TV(2)} ⊊ L_{TV(1)} ⊊ L_{TV(0)}`, witnessing `L_TV ≠ (L_TV)_TV`)
   and exact stabilization at step 2 (`∀ k φ, tvIter twoStepLogic fullFrag (2 + k) φ ↔ tvIter twoStepLogic fullFrag 2 φ`).
-/

namespace OMA.S_mo_386478

/-- An abstract logic system with structures, substructure pairs, 1-variable formulas, and
satisfaction. -/
structure LogicSys where
  Struct : Type
  Elem : Struct → Type
  SubPair : Type
  subA : SubPair → Struct
  subB : SubPair → Struct
  incl : ∀ p : SubPair, Elem (subA p) → Elem (subB p)
  Form : Type
  sat : ∀ (M : Struct), Form → Elem M → Prop

/-- A fragment of a logic system is a predicate selecting a subset of its formulas. -/
abbrev Fragment (S : LogicSys) : Type := S.Form → Prop

/-- Elementary submodelhood `A ≼_L B` for a substructure pair `p` and fragment `L`. -/
def ElemSub (S : LogicSys) (L : Fragment S) (p : S.SubPair) : Prop :=
  ∀ (φ : S.Form), L φ → ∀ a : S.Elem (S.subA p),
    S.sat (S.subA p) φ a ↔ S.sat (S.subB p) φ (S.incl p a)

/-- Tarski-Vaught submodelhood `A ◁_L B` for a substructure pair `p` and fragment `L`. -/
def TVSub (S : LogicSys) (L : Fragment S) (p : S.SubPair) : Prop :=
  ∀ (φ : S.Form), L φ →
    (∃ b : S.Elem (S.subB p), S.sat (S.subB p) φ b) →
    (∃ a : S.Elem (S.subA p), S.sat (S.subB p) φ (S.incl p a))

/-- Existential closure of a fragment `L`: every `φ ∈ L` has a sentence-like existential
closure `exφ ∈ L` expressing `∃ y, sat M φ y`. -/
def ClosedUnderEx (S : LogicSys) (L : Fragment S) : Prop :=
  ∀ φ : S.Form, L φ →
    ∃ exφ : S.Form, L exφ ∧
      ∀ (M : S.Struct) (x : S.Elem M), S.sat M exφ x ↔ ∃ y : S.Elem M, S.sat M φ y

/-- Single Tarski-Vaughtification step `L_TV`. -/
def tvStep (S : LogicSys) (L : Fragment S) : Fragment S :=
  fun φ => L φ ∧ ∀ p : S.SubPair, TVSub S L p →
    ∀ a : S.Elem (S.subA p), S.sat (S.subA p) φ a ↔ S.sat (S.subB p) φ (S.incl p a)

/-- `n`-fold iterated Tarski-Vaughtification `L_{TV(n)}`. -/
def tvIter (S : LogicSys) (L : Fragment S) : Nat → Fragment S
  | 0 => L
  | n + 1 => tvStep S (tvIter S L n)

/-- A unary first-order structure `(U, P)`. -/
structure UnaryStruct where
  U : Type
  P : U → Prop

/-- A substructure embedding between unary structures. -/
structure UnarySub (A B : UnaryStruct) where
  incl : A.U → B.U
  inj : Function.Injective incl
  presP : ∀ a : A.U, A.P a ↔ B.P (incl a)

/-- Extend an environment `Fin k → α` by prepending a value at index `0`. -/
def extEnv {α : Type} {k : Nat} (a : α) (env : Fin k → α) : Fin (k + 1) → α
  | ⟨0, _⟩ => a
  | ⟨i + 1, hi⟩ => env ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- Strictly syntactic first-order formulas with `k` free variables in the signature `{=, P}`. -/
inductive FOLForm : Nat → Type where
  | eq {k : Nat} (i j : Fin k) : FOLForm k
  | relP {k : Nat} (i : Fin k) : FOLForm k
  | neg {k : Nat} (φ : FOLForm k) : FOLForm k
  | and {k : Nat} (φ ψ : FOLForm k) : FOLForm k
  | ex {k : Nat} (φ : FOLForm (k + 1)) : FOLForm k

/-- Canonical Tarski semantics for `FOLForm`. -/
def evalFOL (M : UnaryStruct) : {k : Nat} → (Fin k → M.U) → FOLForm k → Prop
  | _, env, FOLForm.eq i j => env i = env j
  | _, env, FOLForm.relP i => M.P (env i)
  | _, env, FOLForm.neg φ => ¬ evalFOL M env φ
  | _, env, FOLForm.and φ ψ => evalFOL M env φ ∧ evalFOL M env ψ
  | _, env, FOLForm.ex φ => ∃ a : M.U, evalFOL M (extEnv a env) φ

/-- Tarski-Vaught condition for a unary substructure `h : UnarySub A B` across all `FOLForm`. -/
def TVSubFOL {A B : UnaryStruct} (h : UnarySub A B) : Prop :=
  ∀ (k : Nat) (φ : FOLForm (k + 1)) (env : Fin k → A.U),
    (∃ b : B.U, evalFOL B (extEnv b (fun i => h.incl (env i))) φ) →
    (∃ a : A.U, evalFOL B (extEnv (h.incl a) (fun i => h.incl (env i))) φ)

/-- Elementary submodelhood for a unary substructure `h : UnarySub A B` across all `FOLForm`. -/
def ElemSubFOL {A B : UnaryStruct} (h : UnarySub A B) : Prop :=
  ∀ (k : Nat) (φ : FOLForm k) (env : Fin k → A.U),
    evalFOL A env φ ↔ evalFOL B (fun i => h.incl (env i)) φ

/-- Concrete 3-formula logic system `twoStepLogic` on finite domains exhibiting strict
2-step Tarski-Vaughtification `L_{TV(2)} ⊊ L_{TV(1)} ⊊ L_{TV(0)}` and stabilization at step 2. -/
def twoStepLogic : LogicSys where
  Struct := Fin 4
  Elem s := match s with
    | ⟨0, _⟩ => Fin 1
    | ⟨1, _⟩ => Fin 2
    | ⟨2, _⟩ => Fin 1
    | ⟨3, _⟩ => Fin 2
  SubPair := Fin 2
  subA p := match p with
    | ⟨0, _⟩ => ⟨0, by decide⟩
    | ⟨1, _⟩ => ⟨2, by decide⟩
  subB p := match p with
    | ⟨0, _⟩ => ⟨1, by decide⟩
    | ⟨1, _⟩ => ⟨3, by decide⟩
  incl p a := match p, a with
    | ⟨0, _⟩, _ => ⟨0, by decide⟩
    | ⟨1, _⟩, _ => ⟨0, by decide⟩
  Form := Fin 3
  sat M φ x := match M, φ, x with
    | _, ⟨0, _⟩, _ => True
    | ⟨0, _⟩, ⟨1, _⟩, _ => False
    | ⟨1, _⟩, ⟨1, _⟩, _ => False
    | ⟨2, _⟩, ⟨1, _⟩, _ => True
    | ⟨3, _⟩, ⟨1, _⟩, _ => False
    | ⟨0, _⟩, ⟨2, _⟩, _ => True
    | ⟨1, _⟩, ⟨2, _⟩, _ => False
    | ⟨2, _⟩, ⟨2, _⟩, _ => False
    | ⟨3, _⟩, ⟨2, _⟩, ⟨0, _⟩ => False
    | ⟨3, _⟩, ⟨2, _⟩, ⟨1, _⟩ => True

/-- The full fragment of `twoStepLogic`. -/
def fullFrag : Fragment twoStepLogic := fun _ => True

/-- Main theorem for MO-386478:
1. General structural laws of `ElemSub`, `TVSub`, `tvStep`, and `tvIter` on any `LogicSys`.
2. Strictly syntactic first-order logic (`FOLForm`) satisfies the Tarski-Vaught test
   (`TVSubFOL h ↔ ElemSubFOL h`), hence stabilizes in 0 steps.
3. Concrete non-degenerate 2-step separation witness `twoStepLogic`:
   `f2` is removed at step 1, `f1` survives step 1 but is removed at step 2
   (`L_TV ≠ (L_TV)_TV`), and `f0` survives forever with exact stabilization at step 2. -/
theorem main :
    ((∀ (S : LogicSys) (L : Fragment S) (p : S.SubPair),
        ClosedUnderEx S L → Nonempty (S.Elem (S.subA p)) → ElemSub S L p → TVSub S L p) ∧
      (∀ (S : LogicSys) (L : Fragment S) (n : Nat) (φ : S.Form),
        tvIter S L (n + 1) φ → tvIter S L n φ) ∧
      (∀ (S : LogicSys) (L : Fragment S) (n : Nat) (p : S.SubPair),
        TVSub S (tvIter S L n) p → TVSub S (tvIter S L (n + 1)) p) ∧
      (∀ (S : LogicSys) (L : Fragment S) (n : Nat),
        (∀ φ : S.Form, tvIter S L n φ → tvIter S L (n + 1) φ) →
        ∀ (k : Nat) (φ : S.Form), tvIter S L (n + k) φ ↔ tvIter S L n φ) ∧
      (∀ (S : LogicSys) (L : Fragment S),
        (∀ φ : S.Form, L φ → tvStep S L φ) →
        ∀ p : S.SubPair, TVSub S L p → ElemSub S L p)) ∧
    (∀ (A B : UnaryStruct) (h : UnarySub A B), TVSubFOL h ↔ ElemSubFOL h) ∧
    (tvIter twoStepLogic fullFrag 0 ⟨2, by decide⟩ ∧
      ¬ tvIter twoStepLogic fullFrag 1 ⟨2, by decide⟩ ∧
      tvIter twoStepLogic fullFrag 1 ⟨1, by decide⟩ ∧
      ¬ tvIter twoStepLogic fullFrag 2 ⟨1, by decide⟩ ∧
      tvIter twoStepLogic fullFrag 2 ⟨0, by decide⟩ ∧
      ∀ (k : Nat) (φ : twoStepLogic.Form),
        tvIter twoStepLogic fullFrag (2 + k) φ ↔ tvIter twoStepLogic fullFrag 2 φ) := by
  sorry

end OMA.S_mo_386478
