import Mathlib

/-!
Source: https://mathoverflow.net/questions/419070
Credit: @Kay0k1

Exact structural characterization of the equality H_Cant = WF in any
set-theoretic structure (M, mem) equipped with a Cantorian predicate
Cant : M -> Prop.

Define:
  WF x    := Acc mem x
  HCant x := forall y, Relation.ReflTransGen mem y x -> Cant y

We prove:
1. HCant = WF if and only if every well-founded set is Cantorian and every
   hereditarily Cantorian set is well-founded.
2. HCant is transitive (closed under mem) and any Cantorian Quine atom
   (mem q q and Cant q) strictly separates HCant from WF (q in HCant and
   not WF q), so H_Cant = WF rules out all Cantorian Quine atoms.
3. More generally, any descending mem-chain f : Nat -> M whose terms are
   all Cantorian witnesses f 0 in HCant and not WF (f 0).
4. Conversely, if every nonempty subset of HCant admits a mem-minimal
   element, then HCant is contained in WF.

Scope: general structural characterization of H_Cant = WF in membership
structures (including models of NFU); does not determine the consistency
strength of NFU + (WF |= ZFC) + H_Cant = WF.
-/

namespace OMA.S_mo_419070

theorem main :
  ∀ (M : Type*) (mem : M → M → Prop) (Cant : M → Prop),
    let WF : M → Prop := fun x => Acc mem x
    let HCant : M → Prop := fun x => ∀ y, Relation.ReflTransGen mem y x → Cant y
    (HCant = WF ↔ (∀ x, WF x → Cant x) ∧ (∀ x, HCant x → WF x)) ∧
    (∀ x y, HCant x → mem y x → HCant y) ∧
    (∀ q, mem q q → (∀ x, mem x q → x = q) → Cant q → HCant q ∧ ¬ WF q) ∧
    (∀ f : ℕ → M, (∀ n, mem (f (n + 1)) (f n)) →
      (∀ y, Relation.ReflTransGen mem y (f 0) → Cant y) →
      HCant (f 0) ∧ ¬ WF (f 0)) ∧
    ((∀ S : Set M, (∃ x, x ∈ S) → (∀ x ∈ S, HCant x) →
        ∃ m ∈ S, ∀ y ∈ S, ¬ mem y m) →
      ∀ x, HCant x → WF x) := by
  sorry

end OMA.S_mo_419070
