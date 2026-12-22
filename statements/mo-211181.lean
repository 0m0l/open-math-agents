import Mathlib
/-! # Nice model theoretic properties of a theory after adding predicates
https://mathoverflow.net/questions/211181

Relational first-order syntax with de Bruijn variables. Stability of the complete
 theory of a structure is expressed by absence of arbitrarily long finite ladders
 for each partitioned formula (equivalent by compactness). -/
namespace OMA.S_mo_211181
inductive F (R : Nat → Type) : Nat → Type where
 | eq {n} : Fin n → Fin n → F R n
 | rel {n k} : R k → (Fin k → Fin n) → F R n
 | neg {n} : F R n → F R n
 | conj {n} : F R n → F R n → F R n
 | ex {n} : F R (n+1) → F R n

def Sat {R : Nat → Type} {M : Type} (I : ∀ k, R k → (Fin k → M) → Prop) : ∀ {n}, F R n → (Fin n → M) → Prop
 | _, .eq i j, v => v i = v j
 | _, .rel r f, v => I _ r (v ∘ f)
 | _, .neg p, v => ¬ Sat I p v
 | _, .conj p q, v => Sat I p v ∧ Sat I q v
 | _, .ex p, v => ∃ x, Sat I p (Fin.cons x v)

def Stable {R : Nat → Type} {M : Type} (I : ∀ k, R k → (Fin k → M) → Prop) :=
 ∀ a b (p : F R (a+b)), ∃ k : Nat, ¬ ∃ (x : Fin k → Fin a → M) (y : Fin k → Fin b → M), ∀ i j, Sat I p (Fin.append (x i) (y j)) ↔ i < j

inductive Plus (R : Nat → Type) : Nat → Type where
 | old {k} : R k → Plus R k
 | pred : Plus R 1

def expand {R : Nat → Type} {M : Type} (I : ∀ k, R k → (Fin k → M) → Prop) (P : M → Prop) : ∀ k, Plus R k → (Fin k → M) → Prop
 | _, .old r, v => I _ r v
 | _, .pred, v => P (v 0)

/-- A parameter-free definable interpretation preserves stability, with no
 restriction on the defining formula's quantifiers. -/
theorem main : ∀ (R : Nat → Type) (M : Type) [Nonempty M] (I : ∀ k, R k → (Fin k → M) → Prop) (P : M → Prop), (∃ d : F R 1, ∀ x, P x ↔ Sat I d (fun _ => x)) → Stable I → Stable (expand I P) := by sorry
end OMA.S_mo_211181
