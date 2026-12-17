import Mathlib.ModelTheory.Semantics
import Mathlib.Data.Complex.Basic

/-!
# Definability on the natural powers of two in the complex field

MathOverflow question by Noah Schweber. <https://mathoverflow.net/questions/484017>

The two operation symbols are ternary relation symbols for the graphs of addition
and multiplication. Equality is built into first-order logic. The induced structure
restricts both graphs to triples of nonnegative integer powers of two. The ambient
structure has one additional unary relation for that set. Definability is by a
parameter-free first-order formula of finite arity. The ambient formula is evaluated
on tuples of powers of two, with quantifiers over the complex numbers. In the induced
structure, both free variables and quantified variables range over the powers of two.
-/

namespace OMA.S_mo_484017

open FirstOrder

inductive ArithmeticRelation : ℕ → Type
  | add : ArithmeticRelation 3
  | mul : ArithmeticRelation 3

inductive ExpandedRelation : ℕ → Type
  | arithmetic {n : ℕ} : ArithmeticRelation n → ExpandedRelation n
  | powers : ExpandedRelation 1

def arithmeticLanguage : Language := ⟨fun _ => Empty, ArithmeticRelation⟩

def expandedLanguage : Language := ⟨fun _ => Empty, ExpandedRelation⟩

def powersOfTwo : Set ℂ := Set.range fun n : ℕ => (2 : ℂ) ^ n

def arithmeticGraph : {n : ℕ} → ArithmeticRelation n → (Fin n → ℂ) → Prop
  | _, .add, v => v 0 + v 1 = v 2
  | _, .mul, v => v 0 * v 1 = v 2

instance : arithmeticLanguage.Structure powersOfTwo where
  funMap f := nomatch f
  RelMap r v := arithmeticGraph r fun i => (v i : ℂ)

instance : expandedLanguage.Structure ℂ where
  funMap f := nomatch f
  RelMap
    | .arithmetic r, v => arithmeticGraph r v
    | .powers, v => v 0 ∈ powersOfTwo

theorem main :
    ∃ (n : ℕ) (φ : expandedLanguage.Formula (Fin n)),
      ¬ ∃ ψ : arithmeticLanguage.Formula (Fin n),
        ∀ v : Fin n → powersOfTwo,
          φ.Realize (fun i => (v i : ℂ)) ↔ ψ.Realize v := by
  sorry

end OMA.S_mo_484017
