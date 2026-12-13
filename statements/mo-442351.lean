import Mathlib

/-!
# A contractible finite nerve without a décalage section
Source: https://mathoverflow.net/questions/442351
Credit: @kent234535

The nerve of the four-element zigzag 0 < 1 > 2 < 3 is finite in each
degree, with its discrete profinite topology. Chain n is its set of
n-simplices, and res implements the simplicial operators. The décalage
uses lifted, initial-vertex-preserving operators. All degreewise maps
below are continuous since the sets are finite discrete.
The zigzag of simplicial homotopies gives a homotopy equivalence with
the point, hence a weak equivalence in Quick's theory. The product
section in the question would in particular give a tail section after
choosing any fixed initial vertex, so the failure already for a tail
section refutes both proposed tests.
-/

namespace OMA.S_mo_442351

abbrev Vertex := Fin 4

abbrev ZigzagLE (a b : Vertex) : Prop :=
  a = b ∨ (a = 0 ∧ b = 1) ∨ (a = 2 ∧ (b = 1 ∨ b = 3))

def Chain (n : ℕ) :=
  { f : Fin (n + 1) → Vertex // ∀ i j, i ≤ j → ZigzagLE (f i) (f j) }

def res {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1))
    (x : Chain n) : Chain m :=
  ⟨x.val ∘ θ, fun _ _ h => x.property _ _ (θ.monotone h)⟩

def lift {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) :
    Fin (m + 2) →o Fin (n + 2) where
  toFun := Fin.cases 0 (fun i => (θ i).succ)
  monotone' := by
    intro i j hij
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j => simpa using θ.monotone (show i ≤ j by simpa using hij)

def tail {n : ℕ} (x : Chain (n + 1)) : Chain n :=
  ⟨fun i => x.val i.succ, fun i j hij => x.property _ _ (by simpa using hij)⟩

def SequenceMap (F : (n : ℕ) → Chain n → Chain n) : Prop :=
  ∀ (m n : ℕ) (θ : Fin (m + 1) →o Fin (n + 1)) (x : Chain n),
    res θ (F n x) = F m (res θ x)

def HasHomotopy (F G : (n : ℕ) → Chain n → Chain n) : Prop :=
  ∃ H : (n : ℕ) → Chain n → (Fin (n + 1) →o Fin 2) → Chain n,
    (∀ (m n : ℕ) (θ : Fin (m + 1) →o Fin (n + 1))
        (x : Chain n) (s : Fin (n + 1) →o Fin 2),
      res θ (H n x s) = H m (res θ x) (s.comp θ)) ∧
    (∀ n x, H n x (OrderHom.const _ 0) = F n x) ∧
    (∀ n x, H n x (OrderHom.const _ 1) = G n x)

def collapse (n : ℕ) (_ : Chain n) : Chain n :=
  ⟨fun _ => 3, fun _ _ _ => Or.inl rfl⟩

def HasTailSection : Prop :=
  ∃ S : (n : ℕ) → Chain n → Chain (n + 1),
    (∀ n x, tail (S n x) = x) ∧
    (∀ (m n : ℕ) (θ : Fin (m + 1) →o Fin (n + 1)) (x : Chain n),
      res (lift θ) (S n x) = S m (res θ x))

theorem main :
    (∃ F G : (n : ℕ) → Chain n → Chain n,
      SequenceMap F ∧ SequenceMap G ∧
      HasHomotopy (fun _ x => x) F ∧ HasHomotopy G F ∧
      HasHomotopy G collapse) ∧ ¬ HasTailSection := by
  sorry

end OMA.S_mo_442351
