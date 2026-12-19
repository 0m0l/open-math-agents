import Mathlib

/-!
Source: https://mathoverflow.net/questions/426476

In New Foundations with urelements, suppose that for every infinite set (A)
there is a bijection between (A \times \{*\}) and (A \times A).
Then every set can be well-ordered (Zermelo's well-ordering theorem).

All sets, graph codes, and subsets tested for least elements are internal to
the NFU model. Finite means membership in every inductive family of sets,
starting with the empty set and closed under adjoining one object. This is
the internal finite-set induction definition of finiteness. The Cartesian
products use Kuratowski pairs on both sides, with the same type offset.
Singletons and pairs are definitional expansions of the NFU language.
-/

namespace OMA.S_mo_426476
universe u
variable {M : Type u}

structure Language (M : Type u) where
  mem : M → M → Prop
  isSet : M → Prop
  singleton : M → M
  pair : M → M → M

def Env (M : Type u) : List ℕ → Type u
  | [] => PUnit
  | _ :: Γ => M × Env M Γ

inductive Term (L : Language M) : (Γ : List ℕ) → ℕ → (Env M Γ → M) → Prop
  | param {Γ n} (a : M) : Term L Γ n (fun _ => a)
  | head {Γ n} : Term L (n :: Γ) n (fun e => e.1)
  | tail {Γ n k f} : Term L Γ n f → Term L (k :: Γ) n (fun e => f e.2)
  | singleton {Γ n f} : Term L Γ n f →
      Term L Γ (n + 1) (fun e => L.singleton (f e))
  | pair {Γ n f g} : Term L Γ n f → Term L Γ n g →
      Term L Γ (n + 2) (fun e => L.pair (f e) (g e))

inductive Strat (L : Language M) : (Γ : List ℕ) → (Env M Γ → Prop) → Prop
  | falsum {Γ} : Strat L Γ (fun _ => False)
  | eq {Γ n f g} : Term L Γ n f → Term L Γ n g → Strat L Γ (fun e => f e = g e)
  | mem {Γ n f g} : Term L Γ n f → Term L Γ (n + 1) g →
      Strat L Γ (fun e => L.mem (f e) (g e))
  | isSet {Γ n f} : Term L Γ n f → Strat L Γ (fun e => L.isSet (f e))
  | neg {Γ p} : Strat L Γ p → Strat L Γ (fun e => ¬ p e)
  | and {Γ p q} : Strat L Γ p → Strat L Γ q → Strat L Γ (fun e => p e ∧ q e)
  | or {Γ p q} : Strat L Γ p → Strat L Γ q → Strat L Γ (fun e => p e ∨ q e)
  | imp {Γ p q} : Strat L Γ p → Strat L Γ q → Strat L Γ (fun e => p e → q e)
  | iff {Γ p q} : Strat L Γ p → Strat L Γ q → Strat L Γ (fun e => p e ↔ q e)
  | all {Γ n} {p : M → Env M Γ → Prop} :
      Strat L (n :: Γ) (fun e => p e.1 e.2) → Strat L Γ (fun e => ∀ a, p a e)
  | ex {Γ n} {p : M → Env M Γ → Prop} :
      Strat L (n :: Γ) (fun e => p e.1 e.2) → Strat L Γ (fun e => ∃ a, p a e)

structure NFU (M : Type u) extends Language M where
  member_set : ∀ {a b}, mem a b → isSet b
  ext : ∀ {a b}, isSet a → isSet b → (∀ x, mem x a ↔ mem x b) → a = b
  singleton_set : ∀ a, isSet (singleton a)
  singleton_mem : ∀ a b, mem b (singleton a) ↔ b = a
  pair_set : ∀ a b, isSet (pair a b)
  pair_mem : ∀ a b c, mem c (pair a b) ↔
    c = singleton a ∨ (isSet c ∧ ∀ x, mem x c ↔ x = a ∨ x = b)
  comprehension : ∀ (n : ℕ) (p : M → Prop),
    Strat toLanguage [n] (fun e => p e.1) →
    ∃ s, isSet s ∧ ∀ x, mem x s ↔ p x

variable {M : Type u} (L : Language M)

def Rel (r a b : M) : Prop := L.mem (L.pair a b) r

def Dom (r a : M) : Prop := Rel L r a a

def Lt (r a b : M) : Prop := Rel L r a b ∧ a ≠ b

def Well (r : M) : Prop :=
  (∀ x y, Rel L r x y → Dom L r x ∧ Dom L r y) ∧
  (∀ x y z, Rel L r x y → Rel L r y z → Rel L r x z) ∧
  (∀ x y, Rel L r x y → Rel L r y x → x = y) ∧
  (∀ x y, Dom L r x → Dom L r y → Rel L r x y ∨ Rel L r y x) ∧
  (∀ s, (∃ x, L.mem x s ∧ Dom L r x) →
    ∃ x, L.mem x s ∧ Dom L r x ∧ ∀ y, L.mem y s → Dom L r y → Rel L r x y)

def EmptySet (a : M) : Prop := L.isSet a ∧ ∀ x, ¬ L.mem x a

def Adjoin (a x b : M) : Prop := L.isSet b ∧ ∀ y, L.mem y b ↔ L.mem y a ∨ y = x

def FiniteSet (a : M) : Prop :=
  ∀ s, (∀ b, EmptySet L b → L.mem b s) →
    (∀ b x c, L.mem b s → Adjoin L b x c → L.mem c s) → L.mem a s

def Bijection (f : M) (A B : M → Prop) : Prop :=
  (∀ x y, Rel L f x y → A x ∧ B y) ∧
  (∀ x, A x → ∃ y, B y ∧ Rel L f x y) ∧
  (∀ y, B y → ∃ x, A x ∧ Rel L f x y) ∧
  (∀ x y z, Rel L f x y → Rel L f x z → y = z) ∧
  (∀ x y z, Rel L f x z → Rel L f y z → x = y)

def Squaring : Prop :=
  ∀ a, L.isSet a → ¬ FiniteSet L a → ∀ star, ∃ f, L.isSet f ∧
    Bijection L f
      (fun p => ∃ x, L.mem x a ∧ p = L.pair x star)
      (fun p => ∃ x y, L.mem x a ∧ L.mem y a ∧ p = L.pair x y)

def WellOrderable (a : M) : Prop :=
  ∃ r, L.isSet r ∧ Well L r ∧ ∀ x, Dom L r x ↔ L.mem x a

theorem main : ∀ {M : Type u} (N : NFU M),
    Squaring N.toLanguage → ∀ a, N.isSet a → WellOrderable N.toLanguage a := by
  sorry

end OMA.S_mo_426476
