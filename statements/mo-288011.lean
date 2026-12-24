import Mathlib

/-!
# Can I show in this theory that every ill-founded set is equipollent to some well-founded set?

Source https://mathoverflow.net/questions/288011
Asked by Rupert. Formalization credit @evnsnclr.

Rupert asks whether Zermelo set theory with Foundation omitted proves that every ill-founded
set has a bijection to a well-founded set. We express provability by first-order entailment,
using the soundness and completeness theorem. The question's reference to Z supplies
Extensionality, Empty Set, Pairing, Union, Power Set, Infinity and full Separation.
Asaf Karagila's comment confirms that Choice is absent and that Replacement is beyond Z.

For the question's well-founded sets over Z without Foundation, we use Mathias's
class W₀ in §1 of The Strength of Mac Lane Set Theory
(https://doi.org/10.1016/S0168-0072(00)00031-2). An object is well-founded when
it belongs to an internal transitive set whose every nonempty internal subset has
a membership-minimal element. Ill-founded means outside this class. This convention
agrees with Kunen's WF in the theory with Replacement used in Pedro Sánchez Terraf's
comment at https://mathoverflow.net/questions/288011#comment724617_288011.
Equipollence in the question means that a bijection exists in the model. Its graph is
coded by Kuratowski ordered pairs.

I evaluated the well-foundedness formula on a 10-object finite membership structure
and compared it with forward membership reachability and cycle checks. It accepted
the empty set, two iterated singletons and the ordinal two. It rejected a Quine atom,
sets above that atom, and an acyclic set with no transitive container. The previous
test accepted that last set. In the 16-object graph check, the bijection formula accepted
explicit graphs of sizes zero, one and two. It rejected graphs with a repeated output,
an entry that was not an ordered pair or a missing input.
-/

namespace OMA.S_mo_288011

open FirstOrder
open scoped FirstOrder

inductive MembershipSymbol : ℕ → Type
  | mem : MembershipSymbol 2

def setLanguage : Language :=
  ⟨fun _ => Empty, MembershipSymbol⟩

abbrev FormulaIn (n : ℕ) := setLanguage.BoundedFormula Empty n

-- In each scope, bound variables are indexed in order of introduction.
def member {n : ℕ} (x y : Fin n) : FormulaIn n :=
  Language.Relations.boundedFormula₂ (L := setLanguage) MembershipSymbol.mem
    (.var (.inr x)) (.var (.inr y))

def equal {n : ℕ} (x y : Fin n) : FormulaIn n :=
  .equal (.var (.inr x)) (.var (.inr y))

def subset {n : ℕ} (a b : Fin n) : FormulaIn n :=
  ((member (Fin.last n) a.castSucc).imp (member (Fin.last n) b.castSucc)).all

def isEmpty {n : ℕ} (a : Fin n) : FormulaIn n :=
  ((member (Fin.last n) a.castSucc).not).all

def unorderedPair {n : ℕ} (p a b : Fin n) : FormulaIn n :=
  let z := Fin.last n
  ((member z p.castSucc).iff (equal z a.castSucc ⊔ equal z b.castSucc)).all

def successor {n : ℕ} (b a : Fin n) : FormulaIn n :=
  let z := Fin.last n
  ((member z b.castSucc).iff (member z a.castSucc ⊔ equal z a.castSucc)).all

def extensionality : setLanguage.Sentence :=
  (((member 2 0).iff (member 2 1)).all.imp (equal 0 1)).all.all

def emptySet : setLanguage.Sentence :=
  (isEmpty 0).ex

def pairing : setLanguage.Sentence :=
  (unorderedPair 2 0 1).ex.all.all

-- The variables are a, its union u, an element z, and a member b of a.
def union : setLanguage.Sentence :=
  ((member 2 1).iff ((member 3 0 ⊓ member 2 3).ex)).all.ex.all

def powerSet : setLanguage.Sentence :=
  ((member 2 1).iff (subset 2 0)).all.ex.all

def infinity : setLanguage.Sentence :=
  ((member 1 0 ⊓ isEmpty 1).ex ⊓
    ((member 1 0).imp (member 2 0 ⊓ successor 2 1).ex).all).ex

def separation (n : ℕ) (φ : setLanguage.Formula (Fin (n + 1))) : setLanguage.Sentence :=
  -- The n parameters are followed by the source set, the subset, and the element tested.
  let a := (Fin.last n).castAdd 2
  let b := (Fin.last (n + 1)).castSucc
  let z := Fin.last (n + 2)
  let test : FormulaIn (n + 3) :=
    Language.BoundedFormula.relabel (k := 0)
      (Sum.inr ∘ Fin.snoc (fun i : Fin n => i.castAdd 3) z) φ
  ((member z b).iff (member z a ⊓ test)).all.ex.all.alls

def zermeloWithoutFoundation : setLanguage.Theory :=
  {σ | σ = extensionality ∨ σ = emptySet ∨ σ = pairing ∨ σ = union ∨
    σ = powerSet ∨ σ = infinity ∨
      ∃ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 1))), σ = separation n φ}

def hasMinimalMember {n : ℕ} (s : Fin n) : FormulaIn n :=
  let m := Fin.last n
  let z := Fin.last (n + 1)
  (member m s.castSucc ⊓
    ((member z s.castSucc.castSucc).imp (member z m.castSucc).not).all).ex

def wellFoundedSet {n : ℕ} (a : Fin n) : FormulaIn n :=
  let t := Fin.last n
  let s := Fin.last (n + 1)
  (member a.castSucc t ⊓
    ((member s t.castSucc).imp (subset s t.castSucc)).all ⊓
    ((subset s t.castSucc ⊓ (isEmpty s).not).imp (hasMinimalMember s)).all).ex

def orderedPair {n : ℕ} (p a b : Fin n) : FormulaIn n :=
  let s := (Fin.last n).castSucc
  let t := Fin.last (n + 1)
  let a' := a.castSucc.castSucc
  (unorderedPair s a' a' ⊓ unorderedPair t a' b.castSucc.castSucc ⊓
    unorderedPair p.castSucc.castSucc s t).ex.ex

def graphValue {n : ℕ} (f a b : Fin n) : FormulaIn n :=
  let p := Fin.last n
  (member p f.castSucc ⊓ orderedPair p a.castSucc b.castSucc).ex

-- The initial variables are the source a, target b and graph f.
def bijection : FormulaIn 3 :=
  ((member 3 2).imp ((member 4 0 ⊓ member 5 1 ⊓ orderedPair 3 4 5).ex.ex)).all ⊓
  ((member 3 0).imp
    (member 4 1 ⊓ graphValue 2 3 4 ⊓ ((graphValue 2 3 5).imp (equal 5 4)).all).ex).all ⊓
  ((member 3 1).imp
    (member 4 0 ⊓ graphValue 2 4 3 ⊓ ((graphValue 2 5 3).imp (equal 5 4)).all).ex).all

def everyIllFoundedSetHasWellFoundedCopy : setLanguage.Sentence :=
  ((wellFoundedSet 0).not.imp (wellFoundedSet 1 ⊓ bijection.ex).ex).all

theorem main : zermeloWithoutFoundation ⊨ᵇ everyIllFoundedSetHasWellFoundedCopy := by
  sorry

end OMA.S_mo_288011
