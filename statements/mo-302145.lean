import Mathlib

/-!
# Is the quantifier-free fragment of Robinson arithmetic essentially undecidable?

Source: https://mathoverflow.net/questions/302145
Credit: @bufoproover

Is every theory that interprets the quantifier-free fragment of Q undecidable as well?

Here the fragment means the first-order theory axiomatized by all universal
consequences of Q, including quantifier-free sentences as universal sentences
with an empty prefix. The question is about deciding all theorems of an
interpreting theory, not just deciding its universal theorems.

Q is in the single-sorted language with equality, zero, successor, addition,
and multiplication, with no order symbol. Its seven axioms are the universal
closures of S(x) ≠ 0, S(x) = S(y) → x = y, x ≠ 0 → ∃ y, x = S(y),
x + 0 = x, x + S(y) = S(x + y), x * 0 = 0, and
x * S(y) = (x * y) + x. Bound variable levels start at zero, with the
outermost binder first.

The quantifier over interpreting theories ranges over consistent first-order
theories in effective signatures, with no separate enumerability assumption
on their axioms. Function and relation names are natural numbers in separate
namespaces, with computable arity tables; an absent entry denotes no symbol.
An interpretation uses parameter-free formulas for a domain of tuples of
some positive finite length, equality on that domain, and the graphs of the
arithmetic functions. The last tuple in a function graph is the output.
In each model of the interpreting theory, the resulting quotient must model
the fragment. The sentence translation is computable on codes and preserves
truth in these interpreted models.

Theoremhood means consequence in all nonempty models, equivalently provability
in first-order logic. Decidability means computability of the predicate of
being a code of a theorem, with numbers that do not code sentences rejected.
The statement gives the affirmative answer.
-/

namespace OMA.S_mo_302145

open FirstOrder.Language

abbrev codedLanguage (F R : ℕ → Option ℕ) : FirstOrder.Language.{0, 0} where
  Functions n := {k : ℕ // F k = some n}
  Relations n := {k : ℕ // R k = some n}

def qArity : ℕ → Option ℕ
  | 0 => some 0
  | 1 => some 1
  | 2 => some 2
  | 3 => some 2
  | _ => none

abbrev qLang : FirstOrder.Language.{0, 0} :=
  codedLanguage qArity (fun _ => none)

def qZero {α : Type} : qLang.Term α :=
  Term.func (⟨0, rfl⟩ : qLang.Functions 0) Fin.elim0

def qSucc {α : Type} (x : qLang.Term α) : qLang.Term α :=
  Term.func (⟨1, rfl⟩ : qLang.Functions 1) ![x]

def qAdd {α : Type} (x y : qLang.Term α) : qLang.Term α :=
  Term.func (⟨2, rfl⟩ : qLang.Functions 2) ![x, y]

def qMul {α : Type} (x y : qLang.Term α) : qLang.Term α :=
  Term.func (⟨3, rfl⟩ : qLang.Functions 2) ![x, y]

def qAxioms : qLang.Theory :=
  let x : qLang.Term (Empty ⊕ Fin 1) := Term.var (Sum.inr 0)
  let u : qLang.Term (Empty ⊕ Fin 2) := Term.var (Sum.inr 0)
  let v : qLang.Term (Empty ⊕ Fin 2) := Term.var (Sum.inr 1)
  { ((qSucc x).bdEqual qZero).not.all,
    (((qSucc u).bdEqual (qSucc v)).imp (u.bdEqual v)).all.all,
    ((x.bdEqual qZero).not.imp (u.bdEqual (qSucc v)).ex).all,
    ((qAdd x qZero).bdEqual x).all,
    ((qAdd u (qSucc v)).bdEqual (qSucc (qAdd u v))).all.all,
    ((qMul x qZero).bdEqual qZero).all,
    ((qMul u (qSucc v)).bdEqual (qAdd (qMul u v) u)).all.all }

def qUniversal : qLang.Theory :=
  {φ | BoundedFormula.IsUniversal φ ∧ qAxioms.ModelsBoundedFormula φ}

def termCode {F R : ℕ → Option ℕ} {n : ℕ}
    (t : (codedLanguage F R).Term (Empty ⊕ Fin n)) : ℕ :=
  Encodable.encode (t.listEncode.map fun
    | .inl (.inl e) => Empty.elim e
    | .inl (.inr i) => Nat.pair 0 i.val
    | .inr ⟨a, f⟩ => Nat.pair 1 (Nat.pair a f.val))

def formulaCode {F R : ℕ → Option ℕ} :
    {n : ℕ} → (codedLanguage F R).BoundedFormula Empty n → ℕ
  | _, .falsum => Nat.pair 0 0
  | _, .equal t u =>
      Nat.pair 1 (Nat.pair (termCode (F := F) (R := R) t) (termCode (F := F) (R := R) u))
  | _, .rel r ts =>
      Nat.pair 2 (Nat.pair r.val
        (Encodable.encode (List.ofFn fun i => termCode (F := F) (R := R) (ts i))))
  | _, .imp φ ψ => Nat.pair 3 (Nat.pair (formulaCode φ) (formulaCode ψ))
  | _, .all φ => Nat.pair 4 (formulaCode φ)
termination_by structural n φ => φ

def interpretsQUniversal {F R : ℕ → Option ℕ} (T : (codedLanguage F R).Theory) : Prop :=
  let L := codedLanguage F R
  ∃ (d : ℕ) (dom : L.Formula (Fin d)) (eqv : L.Formula (Fin 2 × Fin d))
    (graphs : ∀ n, qLang.Functions n → L.Formula (Fin (n + 1) × Fin d))
    (translate : qLang.Sentence → L.Sentence),
    0 < d ∧
    (∃ c : ℕ → ℕ, Computable c ∧ ∀ φ : qLang.Sentence,
      c (formulaCode (F := qArity) (R := fun _ => none) φ) =
        formulaCode (F := F) (R := R) (translate φ)) ∧
    ∀ M : Theory.ModelType.{0, 0, 0} T,
      let D := {a : Fin d → M.Carrier // dom.Realize a}
      ∃ (N : Theory.ModelType.{0, 0, 0} qUniversal) (proj : D → N.Carrier),
        Function.Surjective proj ∧
        (∀ a b : D,
          eqv.Realize (fun i => ((![a, b] : Fin 2 → D) i.1).val i.2) ↔
            proj a = proj b) ∧
        (∀ (n : ℕ) (f : qLang.Functions n) (a : Fin n → D) (b : D),
          let args : Fin (n + 1) → D := Fin.snoc a b
          (graphs n f).Realize (fun i => (args i.1).val i.2) ↔
            proj b = Structure.funMap (L := qLang) f (fun i => proj (a i))) ∧
        (∀ φ : qLang.Sentence, φ.Realize N.Carrier ↔ (translate φ).Realize M.Carrier)

def decidableTheoremhood {F R : ℕ → Option ℕ} (T : (codedLanguage F R).Theory) : Prop :=
  ComputablePred (fun k : ℕ =>
    ∃ φ : (codedLanguage F R).Sentence,
      formulaCode (F := F) (R := R) φ = k ∧ T.ModelsBoundedFormula φ)

theorem main :
    ∀ (F R : ℕ → Option ℕ), Computable F → Computable R →
      ∀ T : (codedLanguage F R).Theory, T.IsSatisfiable →
        interpretsQUniversal (F := F) (R := R) T →
          ¬ decidableTheoremhood (F := F) (R := R) T := by
  sorry

end OMA.S_mo_302145
